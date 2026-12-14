import OMAStatements.S_oeis_a322099

/-!
# A zero-weight Hamiltonian path for every n ≥ 8

Write the weight of x → y as 1 / (x² - y²). Splitting it into
1 / ((x - y) (x + y)) gives families of edges that remain balanced
under every common translation. We use these families in the following
construction.

* SmallSlim handles 8 through 4139 by finite certificates. A chain
  can be grown by three cuts, and disjoint four-vertex switches vary
  its weight without changing its ends.
* Write n = b + 2940 + 3360 T, with 1200 ≤ b < 4560. The upper
  forest consists of 420 columns of five tracks each, with a cap
  joining them into 1050 paths. Each layer preserves the total
  zero weight. The free ends depend on T only modulo 2.
* Contract joins those paths and 420 leftover individual points
  by another balanced family. It leaves 197 or 181 paths.
* A common chain for 1 through b is grown by the same three-cut rule.
  Its 289 switches adjust the rational weight over a certified
  interval. A greedy decoder reconstructs each of the 3360 × 2
  orders for joining this chain with the contracted forest.
  The kernel checks coverage, exact divisibility and the required
  weight bounds; the decoder itself need not be trusted.
* Bridge concatenates the paths, and Official orients their endpoints
  and changes the list representation to the given permutation type.
-/

/- Base -/
section

namespace Sun

def wt (a b : ℕ) : ℚ := 1 / ((a : ℚ) ^ 2 - (b : ℚ) ^ 2)

def cost : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: l => wt a b + cost (b :: l)

def ends (p : List ℕ) : ℕ × ℕ := (p.headD 0, p.getLastD 0)

def total (ps : List (List ℕ)) : ℚ := (ps.map cost).sum

def links : List (ℕ × ℕ) → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: l => wt a.2 b.1 + links (b :: l)

def low (b : ℕ) : List ℕ := List.range' 1 b ++ List.range' (b+421) 420

def Good (n : ℕ) : Prop := ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ cost l = 0

def Up (b T : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∃ ps : List (List ℕ), (∀ p ∈ ps, p ≠ []) ∧
    (low b ++ ps.flatten).Perm (List.range' 1 (b+2940+3360*T)) ∧
    (ps.map ends).Perm (P.map (fun xy => (b+xy.1,b+xy.2))) ∧ total ps = 0

def Down (b : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∃ l : List (ℕ × ℕ), l.Perm ((low b).map (fun x => (x,x)) ++
    P.map (fun xy => (b+xy.1,b+xy.2))) ∧ links l = 0

end Sun

end

/- Weights -/
section

namespace Sun

def sweight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w::ws, m => w * (m%2) + sweight ws (m/2)

def ones (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + b * ones b n

def scatter (k mask : ℕ) : ℕ :=
  (mask * ones (2^k) k) &&& ones (2^(k+1)) k

def packFrom (k : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, w::ws => w * (2^(k+1))^(k-i) + packFrom k (i+1) ws

def weightTable (k : ℕ) (ws : List ℕ) : ℕ := packFrom k 0 ws

def fastWeight (k table mask : ℕ) : ℕ :=
  (table * scatter k mask / (2^(k+1))^k) % (2^(k+1))

end Sun

end

/- Subset -/
section

namespace Sun.Subset

def fillBits (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | w::ws =>
    let b := fillBits m ws
    if m = 0 then b ||| (b <<< w)
    else
      let t := w % m
      ((b ||| (b <<< t)) ||| (b >>> (m-t))) &&& ((1 <<< m)-1)

def full (m : ℕ) (ws : List ℕ) : Bool := fillBits m ws == (1 <<< m)-1

def segment (a b : ℕ) (ws : List ℕ) : Bool :=
  (((fillBits 0 ws) >>> a) &&& ((1 <<< (b+1-a))-1)) == (1 <<< (b+1-a))-1

end Sun.Subset

namespace Sun.Subset

def represented (ws : List ℕ) (z : ℕ) := ∃ mask, sweight ws mask = z

def Covers (ws : List ℕ) (a b : ℕ) :=
  ∀ z, a ≤ z → z ≤ b → represented ws z

theorem skip (w : ℕ) {ws : List ℕ} {z : ℕ} (h : represented ws z) : represented (w::ws) z := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨2*m, by rw [sweight, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide), mul_zero, zero_add]⟩

theorem take (w : ℕ) {ws : List ℕ} {z : ℕ} (h : represented ws z) :
    represented (w::ws) (w+z) := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨1+2*m, by rw [sweight, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (by decide : 1<2), Nat.mod_eq_of_lt (by decide : 1<2), mul_one, zero_add]⟩

theorem bound {ws : List ℕ} {z : ℕ} (h : represented ws z) : z ≤ ws.sum := by
  obtain ⟨mask,rfl⟩ := h
  induction ws generalizing mask with
  | nil => simp [sweight]
  | cons w ws ih =>
    rw [sweight, List.sum_cons]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left w (show mask%2 ≤ 1 by omega)) (ih _)

theorem join {ws ys : List ℕ} {x y : ℕ} (h : represented ws x) (g : represented ys y) (m : ℕ) :
    represented ((ws.map (m * ·)) ++ ys) (m*x + y) := by
  obtain ⟨mask,rfl⟩ := h
  induction ws generalizing mask with
  | nil => simpa [sweight] using g
  | cons w ws ih =>
    simp only [sweight, List.map_cons, List.cons_append, mul_add]
    rcases show mask%2=0 ∨ mask%2=1 by omega with he|he
    · rw [he, mul_zero, mul_zero, zero_add]
      exact skip _ (ih _)
    · rw [he, mul_one, add_assoc]
      exact take _ (ih _)

theorem fill_spec (m : ℕ) (ws : List ℕ) (i : ℕ) (h : (fillBits m ws).testBit i = true) :
    ∃ z, represented ws z ∧ z%m = i%m := by
  induction ws generalizing i with
  | nil =>
    have h0 : i = 0 := by
      rw [fillBits, ← pow_zero (2:ℕ), Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.symm
    subst i
    exact ⟨0,⟨0,rfl⟩,rfl⟩
  | cons w ws ih =>
    by_cases hm : m=0
    · subst m
      simp only [fillBits, if_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h|⟨hl,h⟩
      · obtain ⟨z,hz,he⟩ := ih i h
        exact ⟨z, skip w hz, he⟩
      · obtain ⟨z,hz,he⟩ := ih (i-w) h
        exact ⟨w+z,take w hz,by simp only [Nat.mod_zero] at *; omega⟩
    · simp only [fillBits, if_neg hm, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or,
        Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, decide_eq_true_eq] at h
      rcases h.1 with (h|⟨hl,h⟩)|h
      · obtain ⟨z,hz,he⟩ := ih i h
        exact ⟨z,skip w hz,he⟩
      · obtain ⟨z,hz,he⟩ := ih _ h
        refine ⟨w+z,take w hz,?_⟩
        rw [Nat.add_mod, he, Nat.add_mod_mod, Nat.add_sub_of_le hl]
      · obtain ⟨z,hz,he⟩ := ih _ h
        have hle : w%m ≤ m := (Nat.mod_lt _ (by omega : 0 < m)).le
        refine ⟨w+z,take w hz,?_⟩
        rw [Nat.add_mod, he, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le hle,
          Nat.add_mod_left]

theorem base_cover {a b : ℕ} {ws : List ℕ} (h : segment a b ws = true) : Covers ws a b := by
  simp only [segment, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at h
  intro z ha hb
  have ht := congrArg (fun t => Nat.testBit t (z-a)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.add_sub_of_le ha, decide_eq_true (show z-a < b+1-a by omega), Bool.and_true] at ht
  obtain ⟨x,hx,he⟩ := fill_spec 0 ws z ht
  simp only [Nat.mod_zero] at he
  exact he ▸ hx

theorem extend_cover {m a b : ℕ} {ws ys : List ℕ} (hm : 0 < m) (hc : Covers ws a b)
    (h : full m ys = true) :
    Covers ((ws.map (m * ·)) ++ ys) (m*a+ys.sum) (m*b) := by
  intro z hlo hhi
  have ht : (fillBits m ys).testBit (z%m) = true := by
    simp only [full, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at h
    rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt _ hm)]
  obtain ⟨y,hy,he⟩ := fill_spec m ys (z%m) ht
  rw [Nat.mod_mod] at he
  have hy' := bound hy
  let x := z/m - y/m
  have hxy : m*x+y = z := by
    unfold x
    rw [Nat.mul_sub]
    have hz := Nat.mod_add_div z m
    have hv := Nat.mod_add_div y m
    omega
  have h1 : a ≤ x := Nat.le_of_mul_le_mul_left (show m*a ≤ m*x by omega) hm
  have h2 : x ≤ b := Nat.le_of_mul_le_mul_left (show m*x ≤ m*b by omega) hm
  rw [← hxy]
  exact join (hc x h1 h2) hy m

inductive Layers where
  | base (a b : ℕ) (ws : List ℕ)
  | add (m : ℕ) (ys : List ℕ) (rest : Layers)

def Layers.lo : Layers → ℕ
  | .base a _ _ => a
  | .add m ys rest => m*rest.lo + ys.sum

def Layers.hi : Layers → ℕ
  | .base _ b _ => b
  | .add m _ rest => m*rest.hi

def Layers.weights : Layers → List ℕ
  | .base _ _ ws => ws
  | .add m ys rest => rest.weights.map (m * ·) ++ ys

def Layers.check : Layers → Bool
  | .base a b ws => segment a b ws
  | .add m ys rest => (0 < m : Bool) && full m ys && rest.check

theorem Layers.spec (q : Layers) (h : q.check = true) : Covers q.weights q.lo q.hi := by
  induction q with
  | base a b ws => exact base_cover h
  | add m ys rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact extend_cover h.1.1 (ih h.2) h.1.2

end Sun.Subset
end

/- Switch -/
section

namespace Sun

structure Switch where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  w : ℕ
  deriving DecidableEq, Repr

def Switch.val (s : Switch) : ℚ :=
  wt s.a s.b + wt s.b s.c + wt s.c s.d

def Switch.valid (D : ℕ) (s : Switch) : Prop :=
  wt s.a s.c + wt s.c s.b + wt s.b s.d = s.val + (s.w : ℚ) / D

def Switch.diag (s : Switch) : List (ℕ × ℕ) :=
  [(s.a,s.a), (s.b,s.b), (s.c,s.c), (s.d,s.d)]

def Switch.pick (s : Switch) (mask : ℕ) : List (ℕ × ℕ) :=
  if mask % 2 = 0 then s.diag else
    [(s.a,s.a), (s.c,s.c), (s.b,s.b), (s.d,s.d)]

theorem Switch.pick_perm (s : Switch) (m : ℕ) : (s.pick m).Perm s.diag := by
  unfold pick
  split
  · exact .refl _
  · exact List.Perm.cons _ (.swap _ _ _)

theorem switch_links (u v : List (ℕ × ℕ)) (a b c d : ℕ) :
    links (u ++ (a,a) :: (b,b) :: (c,c) :: (d,d) :: v) =
    links (u ++ (a,d) :: v) + (wt a b + wt b c + wt c d) := by
  induction u with
  | nil => cases v <;> simp [links] <;> abel
  | cons x xs ih =>
    cases xs with
    | nil => cases v <;> simp [links] <;> abel
    | cons y ys =>
      simp only [List.cons_append, links] at ih ⊢
      rw [ih]
      abel

theorem Switch.pick_links (D : ℕ) (s : Switch) (m : ℕ)
    (h : Switch.valid D s) (u v : List (ℕ × ℕ)) :
    links (u ++ (s.pick m ++ v)) =
    links (u ++ (s.a,s.d) :: v) + s.val + ((s.w * (m % 2) : ℕ) : ℚ) / D := by
  unfold pick
  split
  next hm =>
    simp only [diag, List.cons_append, List.nil_append, switch_links, hm, mul_zero,
      Nat.cast_zero, zero_div, add_zero]
    rfl
  next hm =>
    have hm' : m % 2 = 1 := by omega
    simp only [List.cons_append, List.nil_append, switch_links, hm', mul_one,
      show wt s.a s.c + wt s.c s.b + wt s.b s.d = _ from h, add_assoc]

theorem applySwitch (D : ℕ) (V : List (ℕ × ℕ)) (fs : List Switch) (mask : ℕ)
    (hs : ∀ s ∈ fs, Switch.valid D s) (p : List (ℕ × ℕ))
    (hp : p.Perm ((fs.map fun s => (s.a,s.d)) ++ V))
    (hz : links p + (fs.map Switch.val).sum + (sweight (fs.map Switch.w) mask : ℚ) / D = 0) :
    ∃ l : List (ℕ × ℕ),
      l.Perm ((fs.flatMap fun s => [(s.a,s.a),(s.b,s.b),(s.c,s.c),(s.d,s.d)]) ++ V) ∧
      links l = 0 := by
  change ∃ l, List.Perm l (fs.flatMap Switch.diag ++ V) ∧ links l = 0
  induction fs generalizing V mask p with
  | nil =>
    exact ⟨p, by simpa using hp, by simpa [sweight] using hz⟩
  | cons s fs ih =>
    have hs₀ := hs s (by simp)
    have hs₁ : ∀ r ∈ fs, Switch.valid D r := fun r hr => hs r (by simp [hr])
    have hm : (s.a,s.d) ∈ p := hp.mem_iff.mpr (by simp)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hm
    have hrest : (u ++ v).Perm ((fs.map fun r => (r.a,r.d)) ++ V) :=
      (List.perm_middle.symm.trans hp).cons_inv
    have hperm : (u ++ (s.pick mask ++ v)).Perm
        ((fs.map fun r => (r.a,r.d)) ++ (s.pick mask ++ V)) :=
      (List.perm_append_comm_assoc _ _ _).trans
        ((hrest.append_left _).trans (List.perm_append_comm_assoc _ _ _))
    have hz' : links (u ++ (s.pick mask ++ v)) + (fs.map Switch.val).sum +
        (sweight (fs.map Switch.w) (mask/2) : ℚ) / D = 0 := by
      rw [Switch.pick_links D s mask hs₀]
      simp only [List.map_cons, List.sum_cons, sweight, Nat.cast_add, add_div] at hz
      exact Eq.trans (by abel) hz
    obtain ⟨q, hq, hqz⟩ := ih _ _ hs₁ _ hperm hz'
    refine ⟨q, ?_, hqz⟩
    rw [List.flatMap_cons, List.append_assoc]
    exact hq.trans ((List.perm_append_comm_assoc _ _ _).trans
      ((s.pick_perm mask).append_right _))

end Sun
end

/- SmallSlim -/
section


/- Finite witnesses. The smallest cases have a direct base-256 encoding.
   Higher cases use two paths of four-letter switches and singleton labels.
   At each step the path A B C D is changed to A [n+1] C B D. The four
   pieces are kept nonempty; checking the three retired and four new edges
   therefore suffices to update the weight. The packed data carries only
   the three cut locations. Subset sums supply all correction choices. No search occurs in this proof. -/
namespace Sun.Low

def bitset : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bitset xs

theorem bitset_spec (xs : List ℕ) (i : ℕ) : (bitset xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitset]
  | cons x xs ih => simp only [bitset, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]; rw [eq_comm (a:=x)]

theorem bitset_perm (xs : List ℕ) (n : ℕ) (hl : xs.length = n)
    (hb : (bitset xs ||| 1) = 2^(n+1)-1) : xs.Perm (List.range' 1 n) := by
  have hs : List.range' 1 n ⊆ xs := by
    intro x hx
    have h1 : x ≠ 0 := by simp only [List.mem_range'] at hx; omega
    have h2 : x < n+1 := by simp only [List.mem_range'] at hx; omega
    apply (bitset_spec _ _).mp
    have hxx := Nat.testBit_two_pow_sub_one (n+1) x
    rw [← hb] at hxx
    have h0 : (1 : ℕ).testBit x = false := by simpa only [pow_zero] using Nat.testBit_two_pow_of_ne (Ne.symm h1)
    simpa [Nat.testBit_or, h0, h2] using hxx
  exact (((List.nodup_range' 1 (by decide)).subperm hs).perm_of_length_le (by simp [hl])).symm

def delta (a b : ℕ) := a*a - b*b + (b*b - a*a)

def valid (D a b : ℕ) : Bool := D % delta a b == 0

def tariff (D a b : ℕ) : ℕ :=
  if b ≤ a then D + D/(a*a-b*b) else D - D/(b*b-a*a)

theorem tariff_spec {D a b : ℕ} (hD : D ≠ 0) (h : valid D a b = true) :
    (tariff D a b : ℚ) = D + D * wt a b := by
  simp only [valid, beq_iff_eq] at h
  have hh : D / delta a b * delta a b = D := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  have hn : delta a b ≠ 0 := by intro hx; rw [hx, mul_zero] at hh; exact hD hh.symm
  have hq : ((D / delta a b : ℕ) : ℚ) = (D : ℚ) / delta a b := by
    apply (eq_div_iff (by exact_mod_cast hn)).mpr
    exact_mod_cast hh
  unfold wt tariff
  split
  next hab =>
    have hle := Nat.mul_le_mul hab hab
    simp only [delta, Nat.sub_eq_zero_of_le hle, add_zero] at hq hn
    rw [Nat.cast_add, hq, Nat.cast_sub hle]
    push_cast
    rw [sq, sq, ← mul_div_assoc, mul_one]
  next hab =>
    have hle := Nat.mul_le_mul (le_of_not_ge hab) (le_of_not_ge hab)
    simp only [delta, Nat.sub_eq_zero_of_le hle, zero_add] at hq hn
    rw [Nat.cast_sub (Nat.div_le_self _ _), hq, Nat.cast_sub hle]
    push_cast
    rw [sq, sq, ← mul_div_assoc, mul_one, ← neg_sub ((b:ℚ)*b), div_neg, sub_eq_add_neg]

def goodEdges (D : ℕ) : List ℕ → Bool
  | a :: b :: tail => valid D a b && goodEdges D (b :: tail)
  | _ => true

def charges (D : ℕ) : List ℕ → ℕ
  | a :: b :: tail => tariff D a b + charges D (b :: tail)
  | _ => D

theorem charges_spec {D : ℕ} (hD : D ≠ 0) (xs : List ℕ) (hx : xs ≠ [])
    (h : goodEdges D xs = true) :
    (charges D xs : ℚ) = (xs.length : ℚ) * D + D * cost xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [charges, cost]
    | cons b xs =>
      simp only [goodEdges, Bool.and_eq_true] at h
      rw [charges, Nat.cast_add, tariff_spec hD h.1, ih (by simp) h.2, cost]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

def digits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, v => v % base :: digits base n (v / base)

theorem digits_length (B n v : ℕ) : (digits B n v).length = n := by
  induction n generalizing v <;> simp_all [digits]

def tinyD : ℕ := 3632428800

def tinyTest (n v : ℕ) : Bool :=
  let p := digits 256 n v
  ((bitset p ||| 1) == 2^(n+1)-1) && goodEdges tinyD p && (charges tinyD p == n*tinyD)

theorem tiny_spec (n v : ℕ) (hn : 0 < n) (h : tinyTest n v = true) : Good n := by
  simp only [tinyTest, Bool.and_eq_true, beq_iff_eq] at h
  have hl := digits_length 256 n v
  have hD : tinyD ≠ 0 := by decide
  refine ⟨_, bitset_perm _ _ hl h.1.1, ?_⟩
  have he := charges_spec hD _ (List.ne_nil_of_length_pos (by rw [hl]; exact hn)) h.1.2
  rw [hl, h.2, Nat.cast_mul] at he
  exact (mul_eq_zero.mp (add_left_cancel (show (n : ℚ) * tinyD +
    (tinyD:ℚ) * cost (digits 256 n v) = (n : ℚ) * tinyD + 0 by rw [← he, add_zero]))).resolve_left
      (by exact_mod_cast hD)

def batch : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x::xs => tinyTest a x && batch (a+1) xs

theorem batch_spec (a : ℕ) (xs : List ℕ) (h : batch a xs = true)
    (n : ℕ) (hp : 0 < n) (ha : a ≤ n) (hb : n < a + xs.length) : Good n := by
  induction xs generalizing a with
  | nil => simp at hb; omega
  | cons v xs ih =>
    simp only [batch, Bool.and_eq_true] at h
    simp only [List.length_cons] at hb
    by_cases hna : n = a
    · exact hna.symm ▸ tiny_spec a v (by omega) h.1
    · exact ih _ h.2 (by omega) (by omega)

end Sun.Low

namespace Sun.Low

abbrev Pt := ℕ × ℕ
abbrev P := List Pt

def W : ℕ := 8192
def B : ℕ := 67108864
def code (x : Pt) : ℕ := x.1 + W * x.2
def packed : P → ℕ
  | [] => 0
  | x::xs => code x + B * packed xs

def smallFields (p : P) := ∀ x ∈ p, x.1 < W ∧ x.2 < W

theorem packed_append (p q : P) :
    packed (p ++ q) = packed p + B^p.length * packed q := by
  induction p with
  | nil => simp [packed]
  | cons x p ih =>
    rw [List.cons_append, packed, packed, ih, List.length_cons, pow_succ]; ring

theorem code_lt (x : Pt) (h : x.1 < W ∧ x.2 < W) : code x < B := by
  unfold code W B
  unfold W at h
  omega

theorem packed_lt {p : P} (h : smallFields p) : packed p < B^p.length := by
  induction p with
  | nil => simp [packed]
  | cons x p ih =>
    have hx := code_lt x (h x (by simp))
    specialize ih (fun y hy => h y (by simp [hy]))
    rw [packed, List.length_cons, pow_succ']
    exact (Nat.add_lt_add_right hx _).trans_le
      (by rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih)

theorem restrict_left {p q : P} (h : smallFields (p++q)) : smallFields p :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem restrict_right {p q : P} (h : smallFields (p++q)) : smallFields q :=
  fun x hx => h x (List.mem_append_right _ hx)

def cut (i z : ℕ) : ℕ × ℕ := (z % B^i, z / B^i)

theorem cut_spec {p : P} (h : smallFields p) (q : P) :
    cut p.length (packed (p++q)) = (packed p, packed q) := by
  have ht := packed_lt h
  rw [cut, packed_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_left _ _ (by unfold B; positivity), Nat.div_eq_of_lt ht, zero_add]

def first (z : ℕ) := z % W
def last (i z : ℕ) := z / B^(i-1) / W

theorem first_spec {p : P} (h : smallFields p) (h₁ : p ≠ []) :
    first (packed p) = (p.headD (0,0)).1 := by
  cases p with
  | nil => contradiction
  | cons x xs =>
    have hx := (h x (by simp)).1
    change (x.1 + W * x.2 + W * W * packed xs) % W = x.1
    rw [mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem last_spec {p : P} (h : smallFields p) (h₁ : p ≠ []) :
    last p.length (packed p) = (p.getLastD (0,0)).2 := by
  let x := p.getLast h₁
  let t := p.dropLast
  have he : t ++ [x] = p := List.dropLast_concat_getLast h₁
  rw [← he] at h ⊢
  have ht := packed_lt (restrict_left h)
  have hx := (h x (by simp)).1
  rw [last, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      packed_append, Nat.add_mul_div_left _ _ (by unfold B; positivity), Nat.div_eq_of_lt ht,
      zero_add, packed, packed, mul_zero, add_zero, code, Nat.add_mul_div_left _ _ (by decide : 0<W),
      Nat.div_eq_of_lt hx, zero_add, List.getLastD_concat]

def pieces (z i j k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, t) := cut i z
  let (b, u) := cut (j-i) t
  let (c, d) := cut (k-j) u
  (a,b,c,d)

theorem pieces_spec (a b c d : P) (h : smallFields (a++(b++(c++d)))) :
    pieces (packed (a++(b++(c++d)))) a.length (a.length+b.length) (a.length+b.length+c.length)
      = (packed a, packed b, packed c, packed d) := by
  simp only [pieces, Nat.add_sub_cancel_left, cut_spec (restrict_left h),
    cut_spec (restrict_left (restrict_right h)),
    cut_spec (restrict_left (restrict_right (restrict_right h)))]

def changeCode (z n i j k : ℕ) : ℕ :=
  let (a,b,c,d) := pieces z i j k
  a + B^i * (code (n,n) + B * (c + B^(k-j) * (b + B^(j-i) * d)))

def rearr (a b c d : P) (n : ℕ) := a ++ ((n,n) :: (c ++ (b ++ d)))

theorem changeCode_spec (a b c d : P) (n : ℕ) (h : smallFields (a++(b++(c++d)))) :
    changeCode (packed (a++(b++(c++d)))) n a.length (a.length+b.length)
      (a.length+b.length+c.length) = packed (rearr a b c d n) := by
  simp only [changeCode, pieces_spec a b c d h, Nat.add_sub_cancel_left]
  simp only [rearr, packed_append, packed]

theorem rearr_perm (a b c d : P) (n : ℕ) :
    (rearr a b c d n).Perm ((n,n) :: (a++(b++(c++d)))) := by
  exact List.perm_middle.trans ((List.perm_append_comm_assoc c b d).append_left a |>.cons _)

theorem links_append {p q : P} (hp : p ≠ []) (hq : q ≠ []) :
    links (p ++ q) = links p + wt (p.getLastD (0,0)).2 (q.headD (0,0)).1 + links q := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => cases q with
      | nil => contradiction
      | cons b q => simp [links]
    | cons b p =>
      have he : (a :: b :: p).getLastD (0,0) = (b :: p).getLastD (0,0) := by
        simp only [List.getLastD_cons]
      simp only [List.cons_append, links, he]
      rw [← List.cons_append, ih (by simp)]
      abel

theorem rearr_cost (a b c d : P) (n : ℕ) (ha : a ≠ []) (hb : b ≠ [])
    (hc : c ≠ []) (hd : d ≠ []) :
    links (rearr a b c d n)
      + wt (a.getLastD (0,0)).2 (b.headD (0,0)).1
      + wt (b.getLastD (0,0)).2 (c.headD (0,0)).1
      + wt (c.getLastD (0,0)).2 (d.headD (0,0)).1 =
    links (a++(b++(c++d)))
      + wt (a.getLastD (0,0)).2 n
      + wt n (c.headD (0,0)).1
      + wt (c.getLastD (0,0)).2 (b.headD (0,0)).1
      + wt (b.getLastD (0,0)).2 (d.headD (0,0)).1 := by
  change links (a ++ ([(n,n)] ++ (c ++ (b ++ d)))) + _ + _ + _ = _
  rw [links_append ha (by simp), links_append (by simp) (by simp [hc]),
      links_append hc (by simp [hb]), links_append hb hd,
      links_append ha (by simp [hb]), links_append hb (by simp [hc]), links_append hc hd]
  cases b <;> cases c <;> first | contradiction | simp only [List.cons_append, List.headD_cons,
      List.getLastD_cons, List.getLastD_nil, links, List.nil_append]; abel

end Sun.Low

namespace Sun.Low

def edgeTest (D old new a b c d e f x : ℕ) : Bool :=
  valid D a b && valid D c d && valid D e f &&
  valid D a x && valid D x d && valid D e b && valid D c f &&
  (new + tariff D a x + tariff D x d + tariff D e b + tariff D c f ==
    old + tariff D a b + tariff D c d + tariff D e f + D)

theorem edgeTest_spec {D old new a b c d e f x : ℕ} (hD : D ≠ 0)
    (h : edgeTest D old new a b c d e f x = true) :
    (new:ℚ) + D * (wt a x + wt x d + wt e b + wt c f) =
       old + D * (wt a b + wt c d + wt e f) := by
  simp only [edgeTest, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,he⟩ := h
  have hq := congrArg (fun y : ℕ => (y:ℚ)) he
  simp only [Nat.cast_add, tariff_spec hD h1, tariff_spec hD h2, tariff_spec hD h3,
    tariff_spec hD h4, tariff_spec hD h5, tariff_spec hD h6, tariff_spec hD h7] at hq
  linarith only [hq]

def checkCut (D old new z i j k x : ℕ) : Bool :=
  let (a,b,c,d) := pieces z i j k
  edgeTest D old new (last i a) (first b) (last (j-i) b) (first c)
      (last (k-j) c) (first d) x

def paid (D v : ℕ) (base : ℚ) (p : P) := (D:ℚ) * (links p + base) + v = 0

theorem checkCut_spec {D old new x : ℕ} {base : ℚ} (hD : D ≠ 0)
    (a b c d : P) (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) (hd : d ≠ [])
    (hs : smallFields (a++(b++(c++d)))) (hp : paid D old base (a++(b++(c++d))))
    (h : checkCut D old new (packed (a++(b++(c++d)))) a.length (a.length+b.length)
      (a.length+b.length+c.length) x = true) : paid D new base (rearr a b c d x) := by
  have sa := restrict_left hs
  have sb := restrict_left (restrict_right hs)
  have sc := restrict_left (restrict_right (restrict_right hs))
  have sd := restrict_right (restrict_right (restrict_right hs))
  simp only [checkCut, pieces_spec _ _ _ _ hs, Nat.add_sub_cancel_left,
    last_spec sa ha, last_spec sb hb, last_spec sc hc,
    first_spec sb hb, first_spec sc hc, first_spec sd hd] at h
  have he := edgeTest_spec hD h
  have hq := congrArg (fun y => (D:ℚ)*y) (rearr_cost a b c d x ha hb hc hd)
  unfold paid at *
  linarith only [he,hq,hp]

theorem split3 (p : P) (i j k : ℕ) (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hk : k < p.length) :
    ∃ a b c d : P, p = a++(b++(c++d)) ∧ a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
      i = a.length ∧ j = a.length+b.length ∧ k = a.length+b.length+c.length := by
  let a := p.take i
  let t := p.drop i
  let b := t.take (j-i)
  let u := t.drop (j-i)
  let c := u.take (k-j)
  let d := u.drop (k-j)
  have ha : a.length = i := by simp [a]; omega
  have hb : b.length = j-i := by simp [b,t]; omega
  have hc : c.length = k-j := by simp [c,u,t]; omega
  have hd : d.length = p.length-k := by simp [d,u,t]; omega
  refine ⟨a,b,c,d,?_,List.ne_nil_of_length_pos (by omega),List.ne_nil_of_length_pos (by omega),
      List.ne_nil_of_length_pos (by omega),List.ne_nil_of_length_pos (by omega),by omega,by omega,by omega⟩
  simp only [a,b,c,d,t,u,List.take_append_drop]

def legal (m i j k : ℕ) : Bool := decide (0 < i ∧ i < j ∧ j < k ∧ k < m)

theorem change_spec {D old new x z i j k : ℕ} {base : ℚ} {p : P}
    (hD : D ≠ 0) (hx : x < W)
    (he : z = packed p) (hs : smallFields p) (hp : paid D old base p)
    (hL : legal p.length i j k = true) (h : checkCut D old new z i j k x = true) :
    ∃ q : P, q.Perm ((x,x)::p) ∧ changeCode z x i j k = packed q ∧
      smallFields q ∧ paid D new base q := by
  simp only [legal, decide_eq_true_eq] at hL
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd,rfl,rfl,rfl⟩ :=
    split3 p i j k hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
  subst z
  have hperm := rearr_perm a b c d x
  refine ⟨_,hperm,changeCode_spec _ _ _ _ _ hs,?_,
    checkCut_spec hD _ _ _ _ ha hb hc hd hs hp h⟩
  intro y hy
  rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with hxy|h'
  · rw [hxy]; exact ⟨hx,hx⟩
  · exact hs y h'

end Sun.Low
namespace Sun.Low

def nextFee (D old z i j k x : ℕ) : ℕ :=
  let (a,b,c,d) := pieces z i j k
  let u := last i a
  let v := first b
  let s := last (j-i) b
  let t := first c
  let r := last (k-j) c
  let q := first d
  old + tariff D u v + tariff D s t + tariff D r q + D -
    (tariff D u x + tariff D x t + tariff D r v + tariff D s q)

def run (D lo hi : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | v::vs, n, m, z, old =>
    let i := v % 4096
    let j := v / 4096 % 4096
    let h := v / 16777216 % 4096
    let new := nextFee D old z i j h (n+1)
    (lo ≤ new ∧ new ≤ hi : Bool) && legal m i j h &&
      checkCut D old new z i j h (n+1) &&
      run D lo hi vs (n+1) (m+1) (changeCode z (n+1) i j h) new

end Sun.Low
namespace Sun.Low

def labels (s : Switch) : List ℕ := [s.a, s.b, s.c, s.d]
def ports (ss : List Switch) : P := ss.map fun s => (s.a,s.d)
def singles (xs : List ℕ) : P := xs.map fun x => (x,x)
def baseSum (ss : List Switch) := (ss.map Switch.val).sum
def ws (ss : List Switch) := ss.map Switch.w

def bill (D a b c d : ℕ) :=
  tariff D a b + tariff D b c + tariff D c d

def blockTest (D : ℕ) (s : Switch) : Bool :=
  valid D s.a s.b && valid D s.b s.c && valid D s.c s.d &&
  valid D s.a s.c && valid D s.c s.b && valid D s.b s.d &&
  (bill D s.a s.c s.b s.d == bill D s.a s.b s.c s.d + s.w)

theorem block_spec {D : ℕ} (hD : D ≠ 0) {s : Switch}
    (h : blockTest D s = true) :
    Switch.valid D s ∧ (bill D s.a s.b s.c s.d : ℚ) = 3*D + D * s.val := by
  simp only [blockTest, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,he⟩ := h
  have hq := congrArg (fun y : ℕ => (y:ℚ)) he
  simp only [bill, Nat.cast_add, tariff_spec hD h1, tariff_spec hD h2, tariff_spec hD h3,
    tariff_spec hD h4, tariff_spec hD h5, tariff_spec hD h6] at hq
  constructor
  · unfold Switch.valid Switch.val
    have h0 : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    field_simp
    linarith only [hq]
  · simp only [bill, Nat.cast_add, tariff_spec hD h1, tariff_spec hD h2, tariff_spec hD h3,
      Switch.val]; ring

def fixedBill (D : ℕ) (ss : List Switch) := (ss.map fun s => bill D s.a s.b s.c s.d).sum

theorem fixedBill_spec {D : ℕ} (hD : D ≠ 0) (ss : List Switch)
    (hs : ∀ s ∈ ss, blockTest D s = true) :
    (fixedBill D ss : ℚ) = 3 * ss.length * D + D * baseSum ss := by
  induction ss with
  | nil => simp [fixedBill, baseSum]
  | cons s ss ih =>
    specialize ih (fun r hr => hs r (by simp [hr]))
    change ((bill D s.a s.b s.c s.d + fixedBill D ss : ℕ) : ℚ) =
      3 * ((s::ss).length : ℚ) * D + D * (s.val + baseSum ss)
    rw [Nat.cast_add, ih, (block_spec hD (hs s (by simp))).2, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

def smooth (D : ℕ) : P → Bool
  | a :: b :: tail => valid D a.2 b.1 && smooth D (b :: tail)
  | _ => true

def linkBill (D : ℕ) : P → ℕ
  | a :: b :: tail => tariff D a.2 b.1 + linkBill D (b :: tail)
  | _ => D

theorem linkBill_spec {D : ℕ} (hD : D ≠ 0) (p : P) (hp : p ≠ [])
    (h : smooth D p = true) :
    (linkBill D p : ℚ) = (p.length : ℚ) * D + D * links p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simp [linkBill, links]
    | cons b p =>
      simp only [smooth, Bool.and_eq_true] at h
      rw [linkBill, Nat.cast_add, tariff_spec hD h.1, ih (by simp) h.2, links]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

def startTest (D v : ℕ) (ss : List Switch) (p : P) : Bool :=
  ss.all (blockTest D) && (0 < p.length : Bool) && smooth D p &&
  (linkBill D p + fixedBill D ss + v == (p.length + 3*ss.length)*D)

theorem start_spec {D v : ℕ} {ss : List Switch} {p : P} (hD : D ≠ 0)
    (h : startTest D v ss p = true) :
    (∀ s ∈ ss, Switch.valid D s) ∧ paid D v (baseSum ss) p := by
  simp only [startTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,he⟩ := h
  have hq := congrArg (fun y : ℕ => (y:ℚ)) he
  simp only [Nat.cast_add, linkBill_spec hD p (List.ne_nil_of_length_pos h2) h3,
    fixedBill_spec hD ss h1, Nat.cast_mul, Nat.cast_ofNat] at hq
  refine ⟨fun s hs => (block_spec hD (h1 s hs)).1,?_⟩
  unfold paid
  linarith only [hq]

theorem singles_cost (xs : List ℕ) : links (singles xs) = cost xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      change wt a b + links (singles (b::xs)) = wt a b + cost (b::xs)
      rw [ih]

theorem flat_singles (ss : List Switch) :
    singles (ss.flatMap labels) = ss.flatMap Switch.diag := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change singles (labels s ++ ss.flatMap labels) = Switch.diag s ++ ss.flatMap Switch.diag
    rw [← ih]
    simp [singles, labels, Switch.diag]

def spine (ss : List Switch) (n : ℕ) (p : P) : Prop :=
  ∃ V : List ℕ, p.Perm (ports ss ++ singles V) ∧
     (ss.flatMap labels ++ V).Perm (List.range' 1 n)

theorem spine_step {ss : List Switch} {p q : P} {n : ℕ}
    (h : spine ss n p) (hp : q.Perm ((n+1,n+1)::p)) : spine ss (n+1) q := by
  obtain ⟨V,hp0,hp1⟩ := h
  refine ⟨V ++ [n+1], ?_, ?_⟩
  · have he : singles (V ++ [n+1]) = singles V ++ [(n+1,n+1)] := by simp [singles]
    rw [he, ← List.append_assoc]
    exact hp.trans ((List.perm_append_comm (l₁:=[(n+1,n+1)]) (l₂:=p)).trans
       (hp0.append_right _))
  · rw [← List.append_assoc, List.range'_concat, one_mul, Nat.add_comm 1 n]
    exact hp1.append_right _

theorem good_from_spine {ss : List Switch} {p : P} {n D mask : ℕ}
    (hD : D ≠ 0) (hs : ∀ s ∈ ss, Switch.valid D s)
    (hv : spine ss n p) (h : paid D (sweight (ws ss) mask) (baseSum ss) p) : Good n := by
  obtain ⟨V,hp0,hp1⟩ := hv
  have hz : links p + baseSum ss + (sweight (ws ss) mask : ℚ) / D = 0 := by
    have h0 : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    unfold paid at h
    field_simp; linarith only [h]
  obtain ⟨l,hl,hz'⟩ := applySwitch D (singles V) ss mask hs p hp0 hz
  have he : singles (ss.flatMap labels ++ V) = ss.flatMap Switch.diag ++ singles V := by
    rw [← flat_singles]; simp [singles]
  change l.Perm (ss.flatMap Switch.diag ++ singles V) at hl
  rw [← he] at hl
  have hp : l.Perm (singles (List.range' 1 n)) := hl.trans (hp1.map _)
  obtain ⟨q, rfl, hq⟩ := (congrFun (congrFun
    (List.eq_map_comp_perm (fun x : ℕ => (x,x))).symm l) (List.range' 1 n)).mp hp
  exact ⟨q, hq, (singles_cost q).symm.trans hz'⟩

end Sun.Low
namespace Sun.Low

theorem run_spec {D low high fee : ℕ} {ss : List Switch} {p : P} {n i : ℕ} {vs : List ℕ}
    (hD : D ≠ 0) (hs : ∀ s ∈ ss, Switch.valid D s)
    (hw : Subset.Covers (ws ss) low high) (hm : low ≤ fee ∧ fee ≤ high)
    (hf : smallFields p) (hv : spine ss n p)
    (hp : paid D fee (baseSum ss) p)
    (ht : n + vs.length < W)
    (hr : run D low high vs n p.length (packed p)
      fee = true)
    (hi : n ≤ i) (hi' : i ≤ n + vs.length) : Good i := by
  induction vs generalizing n p fee with
  | nil =>
    obtain ⟨mask,rfl⟩ := hw fee hm.1 hm.2
    have hni : i = n := by simp at hi'; omega
    rw [hni]
    exact good_from_spine hD hs hv hp
  | cons v vs ih =>
    by_cases hni : i = n
    · obtain ⟨mask,rfl⟩ := hw fee hm.1 hm.2
      rw [hni]
      exact good_from_spine hD hs hv hp
    simp only [List.length_cons] at hi' ht
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hm',hL⟩,hc⟩,hr⟩ := hr
    obtain ⟨q,hq,he,hf',hp'⟩ :=
      change_spec hD (by omega : n+1 < W) rfl hf hp hL hc
    have hlen : q.length = p.length+1 := hq.length_eq
    rw [he, ← hlen] at hr
    exact ih hm' hf' (spine_step hv hq) hp' (by omega) hr (by omega) (by omega)

def beginTest (n D v : ℕ) (q : Subset.Layers) (ss : List Switch) (V : List ℕ) (p : P) (vs : List ℕ) :
    Bool :=
  let X := ss.flatMap labels ++ V
  let Y := ports ss ++ singles V
  (D != 0) && (ws ss == q.weights) && q.check &&
  (q.lo ≤ v ∧ v ≤ q.hi : Bool) && (n + vs.length < W : Bool) &&
  (X.length == n) && ((bitset X ||| 1) == 2^(n+1)-1) &&
  (Y.length == p.length) && p.isSubperm Y &&
  p.all (fun x => decide (x.1 < W ∧ x.2 < W)) &&
  startTest D v ss p && run D q.lo q.hi vs n p.length (packed p) v

theorem begin_spec (n D v : ℕ) (q : Subset.Layers) (ss : List Switch) (V : List ℕ) (p : P) (vs : List ℕ)
    (h : beginTest n D v q ss V p vs = true)
    (i : ℕ) (hi : n ≤ i) (hi' : i ≤ n + vs.length) : Good i := by
  simp only [beginTest, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,
    List.isSubperm_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD,hq⟩,hw⟩,hm⟩,ht⟩,h1⟩,h2⟩,h3⟩,h4⟩,hf⟩,h5⟩,hr⟩ := h
  obtain ⟨hs,hp⟩ := start_spec hD h5
  have hv : spine ss n p :=
    ⟨V, h4.perm_of_length_le h3.le, bitset_perm _ _ h1 h2⟩
  have hc : Subset.Covers (ws ss) q.lo q.hi := by rw [hq]; exact q.spec hw
  exact run_spec hD hs hc hm hf hv hp ht hr hi hi'

end Sun.Low

namespace Sun.Low
def smallData : List ℕ := [
0x0806010307020504,
0x080609030104050207,
0x0a080402030705010906,
0x0b0705090604030102080a,
0x0c08040a020601090703050b,
0x0d01050906080a0b040307020c,
0x0e04050703020c0906080a0b010d,
0x0f0d0502080c09060103070b0a040e,
0x100e06080c090305040a02070b010d0f,
0x110d0f010b030709050406020c080a0e10,
0x120c0806010502100e040a0b0d0f09030711,
0x13090f0d0705020c100e040601080a0b110312,
0x14100e040a0b0705010608020c1203110d0f0913,
0x15130106040e10020c12110d0f090305070b0a0814,
0x1614100e04060103020c121107080a0b090f0d051315,
0x17070106040b03051315090f0d11120c0814100e0a0216,
0x18120c02070b0a080d0f0915131103050106040e10141617,
0x1911171315090f0d1614080a0b070106040e100c0205031218,
0x1a100c0814160e060418120a020517070d0f01131509030b1119,
0x1b0f0d0801060e0a0b1119171614100418120c020503070915131a,
0x1c080701060e0a020c0915131a10141612180405030b1911170d0f1b,
0x1d0b1315090c1218040305171911070d1b0f01060e1a101416020a081c,
0x1e0c02070106031218151305090f1b0d171614081c1a100e040a0b11191d,
0x1f191d1b0d07010b131a1c080a11120302040e101416170509150f06180c1e,
0x201c0814161707031b0f0d05020418100c121e1a0a0e060111190b1509131d1f,
0x211e0c1218150f0905171614100e0d1b1d1f1911070b0a040608020301131a1c20,
0x221a1e120a0e16141018201c0807191713011d1f110f1b150b0d05030406020c0921,
0x231305070309210f1b151804021a1c201f191711120a0e061e0c10141608010b0d1d22,
0x24060e16201c1a1e0c1218150f030d010802070905040a0b11191f17211b1d2214101323,
0x25231317111f201c0801050210040a0e1a1e21090c1218151b0f0d1614221d190b07030624,
0x26160e2224060f150b0d1707050111191f04141c1a02101820080a120c1e21030913231d1b25,
0x271f17252313151b0d11191d2224180c120a0e1602070b05010f032109061e1a1c081410042026,
0x281014160801050307020a11191d1b15132325171f0b040e0d0f090c182406221a1c2026121e2127,
0x291d010719172523130d0b05090c031527211b0f111f0418100e1614080a0226121e0624221a1c2028,
0x2a1e0c211b0f09060a1a1c08141028201f27150302040507172523130d0e16262224181211190b011d29,
0x2b1b1518242214102820260a02081c1a0e160d0f0601041f191d2927030b0705132325111709211e0c122a,
0x2c281014081c1a1e2a262004020c1824220e0d1606120a0b191d1f29272117050701090f151b03111323252b,
0x2d27211709132325110701292b1b0d050b191d1f040e0a02121e2a2616060f15030c18242214081c2028101a2c,
0x2e2c28201c08021014222418040b150f1b1d2b290d03210c1e2a2612161a0a0e06011f191705132325110709272d,
0x2f2b1d1b0f032d27290d080216142224062a1e0c2109150b1917252313050711011f040a261218100e1a1c20282c2e,
0x302a1e1a1c200410282c2e0a2612160e020c1824062214080d0f0915272d031b21170705011d191f292b0b111323252f,
0x31292b2f252313111202050d1b1d191f272d030b040a081c1a2e220e1614102c2820262a1e0c18150f2117090701062430,
0x321614222e2c1a1c2028100e04180624302a1e0c122602080a110b2b1d19172f25231309211b150f01050d07032d27291f31,
0x33150f09272d030504183024060e1a1c20282c2e221408100c020a0b19112523130107170d291f312f2b1d1b211e122a261632,
0x34262e1a1c20282c10040b2b1d19172f31290d08142232160e0624302a1e120a0205032d27180c21252313111f0107090f1b1533,
0x352b0b03211b25231305021e2a120e160d0830240c18272d3315090f0601040a1117072f31291d191f2028102c1a1c1422322e2634,
0x36060a020e04181014081c1a2e2c2820342616322224302a120c1e21331323252b2f31290d1b0f15032d271f011d19170509070b1135,
0x3735342616322214100c0305040601070d1d29312f2b0b1f191113232517090f1b211e1a1c0820282c2e0a0e02122a30241815272d3336,
0x3810282c2e2634201c08141632221a1e360602041f1d29312f17190701050309210c122a30241815272d331323252b0b0a0e0d1b0f113537,
0x3927261c102c2820040e1a16120f031b21171f2325332d2b352e0a06181402053132222408132f34191d07110d2937010b09150c302a1e3638,
0x3a32161422243018201f312f2b0d07081c1a0e0a120c060204010b1917210f1503112523130509272d33361e2a262e2c281038343537291d1b39,
0x3b1f312f252313153321390f1b2b1d1911353729272d030d0e04180c302422321614103834262a06121e361a1c0820282c2e0a0b0109071705023a,
0x3c180c211b15332d030f090b132325050717191d2b2f312927393735343810282c2e1a1e363a32221614081c2004010624302a12260a020e0d111f3b,
0x3d1d19171f3b31293735343810282c2e221416323a361e1a1c20040e0a262a30240609032d272133151b390f010b2b2f07020c080d052523131112183c,
0x3e3a321620282c240c3c18302a1206081c14103834353b0507191d23252b1b0d29311f0b092133361e020e221a2e260a040137390f15272d03112f17133d,
0x3f21271812032d33090f391b2b0d072f3d3b311f293735252313150b1d1917110a2e2c2820040e1038343c0c1c08010502061a1e362a30241416323a26223e,
0x40383420282c2e263a36060205130b1917070d2b1d23252f3d3b35370129311f110a041008302a121e1a0e163e322224141c0c3c1815332d031b0f392709213f,
0x412f313b353701292b2523131d3d332d271f17111907050b15030d0820281038343c1824302a361a220e020a262e2c04141c0c06090f1b393f211e1216323a3e40,
0x423c1824060f032d27151b1d2937010b0933363a16201c1a1e2a30393f210c1211072f2b353438403e322226020e040a2e2c281014080d0513232517191f313b3d41,
0x43350b0d03213f39370107191f3b31292b25231305023a36332d2709151b0f11172f413d1d22260a0608403e322e0e1216201c1a2c281038343c0c04142418302a1e42,
0x4428100e02262e3e1614081c1a2c40383420040b05071917110a122a3024183c42363a3222060c1e213f3937291f313b3d412f2b1d0d010f031b15272d33091323253543,
0x451b0309213f390f150b051323252b2f413d1d0d1614100c080a040e0624302a1e12423c18201c1a02071711191f013735433b3129272d33363a323e2e22263438402c2844,
0x46260a1a2c24141c2018150f013735433b312f413d13231d1b0d0e121e423c34442810384008041f190702222e323e163a362a06090c30393f2127292b250517110b032d3345,
0x4737290d01041014243008403834351107090517252b1b45332d27213f390f1513231d222e1a1c2c44282018120e020c3c421e2a360603433b3d412f311f190b0a163e323a2646,
0x48443a02072f2b25052337414632222927150b031b45393f211e0f1914081c2028101a01311f1d0d1117090c120a262a302406362e3e160e0418423c2d33133d3b433534382c4047,
0x49251a13100b0e1622382c2e361e21030d431135393f45150c0a142305193426201c1b17020701293b313d2733302a120f091f0428463237471d2b2f412d3c42182406083a3e404448,
0x4a46262a30484428201c14242c040b112f413d3b311f213f3937292b35343c42120e16083e4038100c1e360622322e0a1a3a0207010f09332d2718151323250517191d0d43031b454749,
0x4b2d23374729272440382c133d410528100c081432460a2e3e26161a1c201206010b1149430d252f2b353b31333642183c1e0f393f212a3a444830340207030915451b1d19171f040e224a,
0x4c011536424a34301b273d4137393f45473132463e3a1e28140f120725351f0d17210918041a333b49432b2f032d3c480c08161c262e2a02102c382220444024060e0a190b1d29131105234b,
0x4d0d081c201614223e322e0e0a023a362a0624183c0c4830393f21171f3b43493537474038344428102c1a1e424a4626121107030913231d3d412f31292b25050b19272d334b451b150f01044c,
0x4e3e3a322e0e221408070d161202050901132325110a26464a421e361a1c2c4448302a0618244c403810282004343c0c030f213f39454b332d271f1d3d412f17190b151b2b29313b35374749434d,
0x4f413d1d013729474038343c181028201c0830480c2414044c442c1a0a0e2e3e161719072f2b0d4d4349353b311f272d334b451b393f21030f09150b1125231305020622323a26464a421e362a124e,
0x503c424a4c40382c2e223246414b45473723250d133d3b310109150b0e022634352f2b1b302a4e480c081c1a10141907032d3336060f05281e0a0420443a3e1612182427393f2111434d49171f291d4f,
0x511f112505232d3c1e32464a4c403e4e480c020a12030f0917494d433b29312f213f392b070147373534262a06184236332715130d0e1a2c3810081c20042e2224301b454b414f3d1d0b1914163a442850,
0x523a362e423c5028323e262523192d031149474f1d3d2f2b1b45152724302a4e48442034353b0b13334b41464a4c402c38100e02070d434d17213f3937011a1c16080c1e0a0418120622140f050929311f51,
0x534d49433b3d1d4f47010f2d33312f3503072b290d25171b30393f211e060e1018122034382c1a0a464a4c40242214081c16263e4e2a3a32372319110b09152751454b4105131f042e36423c502844480c0252,
0x54421827243034382c2e22100c02070d2b1d1b15334b1e06363a521a1c160e0a323e26122028503c2d23370f1408041f293b31011305190b3d41464a4c40474f5145393f212a4e484443352f2511030917494d53,
0x5532462825352e263e3a1e24300f0137232d033f2f4105313d4f1d07494d432b204402344a4c38220a121a130b0e102c401419503c48521c1b534729275145333b041f170d164e061815094b392a2111080c364254,
0x562e1a2c2844483c4206012b0b1038201814404c4e0c363a1e24081c52534d43413d2f3f451b051719032d15333054514f4b392731323e464a5034262a0212160e220a1107043b4925210f1d1f090d13233537472955,
0x57031b1c1a28444038204c4e423c48523e464a2634500804102c2e2a12060f110b07090d394b331d293701152d27474925053d4f4117213f4555534d432b353b5154300c0a0e163a361e242232312f1913231f18140256,
0x5834504a463e3a52564f4b39213f030c1206081c1b0f33130e1614182445552901072f3132221a1e2a26272d1517412b251d191f23353747534d4349515430483c422e4044020d0b09053d3b040a11102c28204c38364e57,
0x594f2f2b41170708140216201f3b1d3d1026521c1135252313094b332d030c1806241e2a393f2127151b0504282c2e404c38363a4a463e49575154304e423c4844561a0e223231470137294555534d430d0f120a0b19345058,
0x5a323a44434d491127241e3c484e0c0a2e2a02040622263458573f4547311f0b05555019144056521c102c1a25284641373523132f031218424a0e293b1d533d4f4b090d392b2d151b210f3054513336384c2017163e08070159,
0x5b2901071d1536334555535256443a0209212f3f572d434d4947374117050f30122a2e182440141006221a04202b1b030c0a0e132c383458263e16081c484e4c4a4254513b311f351125230d394b4f593d270b19503c1e2846325a,
0x5c5850083420282c40384c4e2224453f211e2a5a5644020507041a0e3a32161418151b111c52481026120a2e3e464a423c2731473735231f3b25333606032d434d5355292b0b192f41175957495154300c09010f1d3d4f4b390d135b,
0x5d5226200c481c163e252f35231f2e2c28464137190b135b593d10221a18060f094b392b2d3c505553430d02564f47013105325a4e2a21031b1d0708140a041211174d493b29275154424a0e24453f575834384c40443a1e361533305c,
0x5e52483c4236384c402c28443a564f413d1333275703190b1d1a2e222026320618120f210c152d2b534d43492511170507040a0e1e2a5a4e3e464a5034585c3054513b312f3f452408101c1b39353729555b5947011f230d161402094b5d,
0x5f4907190b0a0129555b131a02141612060f1d22322652534d432d334b5d574e363a1e0c101c204c3840473d313b2505091824083450585c3e464a423c4844282c2e565a2a3054514f59412b1b030d17112715453f2f21393735231f040e5e,
0x605442122a3a44484e5a1e0c30085c583438404c4a1a2c28503c2d23131f312f0709035d4b0f21250d161c20263e5256595b3b3d4f4729011119171b1d0b1014220624181545512733362e5e0e0205040a463255534d4349573f392b3537415f,
0x615c58504a463e2e2c1a1c102820384c4008141632060c172b2d151812260a043b5f5e0e02094f4b45391b534d433537014729555b130b19343a445652483c27215d331d3d31051125231f0d07495759412f3f030f515430242236424e5a2a1e60,
0x620a50555b132c1a224c3834083e494d432b531b5d521c1617151d0b3b35230d09182e40241e4b4f1f2901061005040e3a02072f414628145a3237393f45030f192d3c484e366054424a5e5f515759564420122a300c212731333d47112526585c61,
0x63453f212f3438361e240803131907040e5e322214020601595b55534d43414f3d31050d231f1d2528443a1617204c4e57271b5d4b332d15090c30486054510f3937294711352b615c58504a463e495f3b0b102c40183c42121a1c52565a2a262e0a62,
0x6450283a44486054383402044c4008145c5820161c62464121393f4d5b594f51454729224a421e5a322e3e2625131f1d3d3b354353612b1b304e061a52565e5f554b5d57491927242c362a15032d3c0c18100e120a0509332f170d0b07110f3723310163,
0x65634515333b5f5e4a4c4e625226204335371934585055531d040e3a56402c3822295b593d474f515460362e1f0d1b062724305c612b2f3f210f394b5d572d3c4218100b0531322844481c11120c03081602145a2a1e0a010907494d172523131a3e464164,
0x6662523a2a4e5a32460a0212263e2e425460361e3c2d2337471d221a2c286450585c612b070d29312f352511195f410555534d494344480c030f09060104182427573f213363454b5d39303438404c4a5e56595b3b3d4f511f171b15131014081c20160e0b65,
0x67615311100b1d0f4b5a14404c4a0e061e211b1c08164e0c03091804122044483c4254305c3e46323a525d3363651f0d172b295b593d050701474f5602265e5f5157583419412f3f392a2e2c1a282513232d0a626450553735494d433b31271545242238366066,
0x685e564f615c5826521c10221614280407020519234b5a4e57434d493b3d413747535d480c08131a2e4a4c402c383642181220443a34506459171f1d0f1b305460241e66620a2d3c32463e252b0d0e0b0906453f392a211101152731295b555f5133636535032f67,
0x693c505537473d3b434d491135614f1f20224a2e2c13032117672f3f391b2b07253363650b041d0f1545240e065e5f5154601e1a28464164626642360c08140d01595b2931323a0209101c4844405652535d4b5a4e163e5c302a18120a1905232d5727265834384c68,
0x6a68043b5f6725231f0d61531d13590137555b292440565e060921032f3a4402074951573f45392a301b2731474f3d412b2d15180c080e0a626428054b0f141026585c3e46323c425460363363650b1911174d433534504a2e2c384c22201c1612664e5a1e1a52485d69,
0x6b5d393f57031b21090b3d33151311072b615c58201c1614190a020e561a1e4b690f060c484e5a32464137230517672f25353b5b594f472931011d0d43494d53555f5e2e2c40684c4a656345511f04083e3a36605442183024272d3c506428445262662a1226343810226a,
0x6c6662523e080a464a65634515183c50642805231325262a3034382c10040137415f191d1f514f2f2b071112425460480c09215d393f574947404c686a5e560e023a4420585c6167171b0d032d0f694b1e362e1a1c1614222931333d595b3b0b2724064e5a3255534d43356b,
0x6d5b59560e040a262e3e32464a4c684038102c286450585c61676b3534201c1606121e5a4e2a302427393f575d4b690f0d2b070b0915180c48443a366054423c2d191408111f17252337555f5e6a22293b656345514f47494d43531d1b212f3133133d41050203011a5262666c,
0x6e465a1e0c15174341595644285f515460483c424e6266123e222e5e060f190308302a6c5c61352325130b65635d393732160a205850343a36384c642c043b1d2b012947531b1c1440686a4a0e025226101a1824455b556b67494d0d053d271f4f4b69573f2f2109071131332d6d,
0x6f6345472924060f515f49676b6d01373523251d070531323a4a5e5644282c1a22140d615c585034192f3f394b4f3d41170c032d575964620a0e101c111f0b653b0420384c686a463e4e5a2a2e4008305460666c18121e215d692709135b55534d432b1b153336423c48522616026e,
0x706c2a215d57393f2f35234b5a14323747404c22382c1011494d430d1d0b135b6b67251759412d191f3b31292b070315016d65615c5826021a52531b0f693c4254515f554563333d0528466e6a685e4a2e18040a6264503420443a1e6660360c094f560e081c484e163e30120624276f,
0x71555b13094b4f413d050d615c5850343a4a463e12060a11013735231f0b150c212f19033f45636f0f3927695d483c422e2c28256b6d653b1d3330546024293132160e080420384c6840474951572d2b1b1c26221410186c662a1e361a6a6e0207675f5e52534d43175964624e5a564470,
0x726024295b55052844706c6662646e46412f2b2d4b233543575d69270642545133151d3b0b09101422384c4a5e6a6804070f12181f132c2e364e2a301b53523a1e5a3237474f3d3101110d0c0321174d495f67256b6d5956403e1a0e0816020a19503c481c202634585c6165636f45393f71,
0x7365615c58503426320608141827695d031211192937350d1b05070b2b1d13232549572d434d53555b45636f71676b6d596462525e4a463e1a1c2038220a0e040147313b5f514f4b393f210f333d2f411716026e6a68706c661e36423c481028443a565a2a4e4c402c2e1f09150c3024605472,
0x7468323a16140806120a26026e6a463e5c58201c5262645941171903151b1d1a1e242236424e5a565e0e0d2b2d57514925233537473d3372605430480c1011311f2e4a5034384c402c2844706c662a39213f45636f0f016d6561716b5b5529132f4f094b5d69273c18040b0507675f3b434d5373,
0x7572423c48521c260a122a026e6a464a5034191f23132955716165353701474957390f060408030d0509071131321620585c3e401422241e36384c685e0e3a44706c66605430180c100b152d2b25282c2e1a565a4e6264595b6b2f3f2117675f3b5127695d1b1d3d534d43414f4b3345636f6d7374,
0x763a3e32314737393f212f4f412b010b04281a220605071913290e5e521c11171f2335656d737468401416080c0a2634204c38102c2e026e6a464a50585c61716f63454b090d1b150f12183c42361e2a666c7044565a4e62645957032d333d1d2549434d53555b6b675f3b5127695d48602430547275,
0x77695727514f593d0b1143493534382c4068704d5b2319735f1f29474c161a131702120c060e071c2018100921412f61710d08145c6c585064283a44526b67050a326e72563633456f243048605415310163653b6d74042e5e4a226a5a1e423c2d031b252b1d5355370f4b755d393f2a264662664e3e76,
0x785a4b690f515f73746860241e36424e62645034382c2825130d2319373565634555534d4957433b5b6d594731292f3a322611016f725430392b615c6a221d1f2e04123e76716b6775213f0327180608404c4a666c2a026e46412d3c480c0a14161c1a525d333d05100e5e5644705820171b150b07094f77,
0x79596462767155534d4344706c666054510f391b1d2523352e4a50342f213f03071719135b6b6d01152d2b61774f413d334b09050d142232313b0b111f657374684c38363a1e1a040e026e6a463e495f677572424e575d69273c18402c28305c58201c102616080c48525e565a2a120a062429374745636f78,
0x7a434d53555b6b712f3f2117191135372901060905257567070f1d1f230d14403e464a5e5f51494731323a52260a0b2b413d3b656d7374684c22161a2e2c2844706c667662645913101c1b3945636f783048605472423c27695d4b333638203450585c6a6e020e1e24080c12180403152d574e2a5a564f617779,
0x7b6c7058345008767161676b75211e60725451572729313d412d335d393f030b054b5a2a66120c201f654f7779595b6d3b040e0a191d224e786f634524404c38101101072f252b0d13091536424a3a3e4632687473693c180602562e1a2c2814233543445262646e6a5c53555f5e261c48301b0f3747494d17167a,
0x7c100b01150f113129555b1303572d2b614f1f19071725053d7374684c38402c1a026e6a463e494737393f45636f784e5a2a12043b35230d090c18240632161408207a62645941434d531d1b1c52562e5e5f51547260483c424a22363a1e0e0a263450585c302844706c6676712f6b6d6577796775332127695d4b7b,
0x7d1d0d231317415964627a763a521c1b39210f121119070137352e181f657779675f51546066033f2f4f565e323e464a50585c6a6e020642721e2a5a4e577b6c706874736d434d536171555b6b752505094b3345636f783024224c3834080a042844483c27695d3d3147493b0b152d2b290e1626200c361a2c4014107c,
0x7e060c212a1e3a44481c20042e2c285f3b313d0b6577794f1d532b256b5b6d59645034085c58265e5652763e466e6a68325a140a05737410020712301b1119232d3c786f6333512715132f3f57397b66627a4e16224c3836607c4a0e1a725442186c7071610d034555374740242901174d43414b091f354967755d690f7d,
0x7f7d1d0f515472363a521c1b05172b414f4b332d5727695d21090b040e1e2a2e356b5b5571767a6264597977656d010816224e5a5644706c7b75675f3b311f19110a2632684c2038402c28250749434d53615c5850342f2945636f7830483c421266033f3937473d73745e4a463e1a6a6e02140d2313151824607c100c067e,
0x80480c4e5a786f727e062a3a56524428646e6a222034260a32464a7c6024404c38364254305c58706c181f0d2b434d49514f4b395d75211e120f05415f5e74684737557d231402091767617779595b6d011d2945636573693c50080e163e256b767a62667b03573f712f07192d15130b041a1c102c2e35111b2731333b3d537f,
0x816f45637d552d273d41646e627a221f230507675c0870562c1a33212f493501150f09032a6c302b3834502840766b5b6d3b20040a0e3a48527e7254061b0d0b43117f3e4e5a42180c107c4a26746832141325757b39535d6973655e513137174d4f59795f191d472e02364c6a463c12661e6024784b4458573f29776171161c80,
0x822e3e767a0a0b2b413d4f4b7b35111c1a1614107c805c61716b6d737468706c1809213336384c402c280412423c48443a2f070d085058201759646252262a664e5a565e5f515460241e0e13050137477f7d1d534d432d150c026e6a464a34191f23253b657779674957393f031b0f30786f63455b5529313222067e72755d692781,
0x837977615c807c6024080c212f3f031311495154727e061e3638204c6874733d5d6927151b2b0d39353b650b094b4f4117070f332d574e423c4844706c662a5a56521c260a0129374731325e5f67717f7d1d193458504a466a6e0214222e403e763a161a0e0412181f232505102c2830786f6345817b756b6d434d53555b5964627a82,
0x847864414b693c4254603633727e060e04035d533d737d555f3b31320a464a7c802850587044202b434d497f615c6a6e825a562e1a253e1614233537471d076771766b757b6c182a1202080c0d292f193466627a5e68402c384c224e3048523a1e244563650b111c26278151572d0f393f211b156f0105135b59794f771f170910746d83,
0x85835964627a82565a2a2e0a0c18150f090b05171911102c40142220160d617779675f4935231f313d2f07253b0401067e7233756b717666123e464a0e1e2429555b130850585c807c605451575d6927810345636f6d6573745e32686a6e021a36423c48302844706c7b4b4f412b2d434d531d7d7f4737393f211b1c26523a34384c4e7884,
0x86827a7671555b5964620a067e7254513b2549572d334b4f615c3084784e3e402c2844565a2a664a466a6e020e04181416204c38100c085058807c601e3642121a22323a34352e261c52483c27695d756b6d83797765733d1d7d7f4731050719110b03817b6c7068745e5f67170d534d43412f3f210f6f6345242913231f09150137391b2b85,
0x87817b7533514f413d3b3537292b85836d6b5b55534d432d1527695d4b091f230d1416222e423c4844706c667671675f49570345636f7884302a261c1b210f014731325e687473657779596462523a0e04204c4e5a56026e6a464a50585c61393f2f251d7d7f11123e401824080c170705130b193438361e1a2c1028807c6054727e060a7a8286,
0x885064624e4c6832288048443a568286402429712f6725117f7d73745e7a760834382c13090b2b170541597977615c3e26101a16121e662a5a4b4f515758706c7b755d3363651f041d0d07016f458103150f14220a0e026e466a727e061b53473d313b5b6d8385434d495f5537393f2127693c7884300c362e4a7c60544218201c526b35232d1987,
0x89736d6b2521272d0f6f63651f0917072b85837977617f7d234b555b454737392a3a2f3d3b353402067e7254308478646e1e282c38226a5c58500824404c4e5a140d1b1c2616121a36607c8067755d0315331d1301290e0b053111534d4341463e49515f190a7a5e3282862e4a423c6987817b6c666276713f57594f5652480c181074687044200488,
0x8a7e060513292b0712161c20224a7c805c58572d3c425460362e263e76627a828688745e56402c384c68471d19553723140f032133311f0d1153523a1e24453f717f1b1518090b276987817b755d6b5b6d65636f01080e10040a3228645034666c7044480c4e5a7884302a394b4f593d737d5f513b43352f41466e6a721a02174d492567617779838589,
0x8b8886827a627652481c164e5a3231334b232d2b393084783c5064414f3d27240e4a4c68745e2689855361777983595b6b6d3b3565737d7f1b15032f210f090507016f6345553719290d174d43573f71675f28466e6a3e3a080c1014022a2e56725442181a220a1e667b6c704440471d0b1149518187695d7525132c3836607c805c5834201f0412067e8a,
0x8c827a620a08010b3d5983794f0933273c1e87694b0f195f5154607c80676b767129223615135b6d6f63651f77610d1d042844706c7b755d480c1220343a5256728a7e062445810307171126101c160e1a022a393f2f2b855389737d37352e4a50646e46412d57585c6a5e746847313b434d497f1b21253e3084785a32550523141842664e4c382c4086888b,
0x8d636577794f613909102c384c687473698781511f13174d497f7d5f5e7a6276526b6d5b5529471d53432d234b5d756771706c667b35252b2016221440560e04072f4137323a3e6a6e46281a1c110b053d3b3101596f453f575834190327330f211b150c3084783c4844020d085c807c4a50640a2e86888b8385892612067e8a723660544218241e2a4e5a828c,
0x8e807c1038224c686a5c58344a508c825644706c7b8187695d6b75211b0f3961351f1929717f11010a142830847864414f657779672f3d05090b0703151d8b3b31474008026e463e76627a4e060c201c483c2d232517595b55377d7389573f45515f494d53852b430d13836d745e528a7e726f63332726323a361a2c2e182a5a4b1e66425460240e16120488868d,
0x8f7f897374888b55295b6d014745330f392a3a0e1a163e5c807c60817b6c664254511f2e364e06241e87695d526b7608202805323c2d4b237d37191149251d6a466e64627a0a1207675f41597977612b8583132c38343084785a5644404c2286828c504a5e6870585703350d1b534d433b650b15170c0214180410481c2627312f3d4f098d636f713f2175727e8a8e,
0x9088040e4a7c808e7a5e5f412d578911053133252f291987817b8d86561a020d174d493b51547275676b6d74684c38361e282c1013031b1d8b7d37555b597983852b615c308478646e828c50587044486024226a460a2e3e32163a34261c526276666c2a120701084014234b5a4e423c1827067e8a5d390f697353473d0b09156f456365774f1f3543200c213f717f8f,
0x918f49518187693c32555b6b1309212a6c667b657779838589268a7e0616140d2b224e481c523e1211314745638d39353b8b8874687044282c2e565a1e3a3438360c201f170708040b10026e64620a466a1a1d3d4119050f1b031527240e292f3f576f6d594f4b2325755d337254607c808e7a767167617f7d37014c4086828c50585c534d432d735f5e4a421830847890,
0x92864044706c2a02160d230509291d1a1c4810228e62646e466a5c807c4a5e0e0a145a56828c50555f737d374117434d533d5d4b7b03074947278187190b13112658343a080c20180401311f2e36423c690f120645241e6660727e8a526b3565638d392b2d151b217567252f3f576f716177794f595b6d3b33515430847890382c28323e767a4e4c6874888b8385897f8f91,
0x9303151b39574e666252535c3e6a6e023a0e0d05323147291f654f56402e2c389078843054515f2814232d0f69273d0b107c805870685e2622240811122a6c1804888b3b251783131a1c167a828c506459797761713f215d33757b8145638d090c0a1987918f494d4344486036726f0137554b5a1e3c42067e8a8e852b3534204c4a46412f67071d7d7f8973746d5b6b768692,
0x947f8f9187693c7884300f060410110d352f213325281422291d3d313b494d432d41464a3458508c826e64628e7a76666c7044565a4e488a7e72425460817b573f716f01131a1612070b090305020a0c17204c686a927c80888b7d37323e525e0e083a36151b1c268973746d83852b535c6165638d392a1890382c40862e1f27241e19234b5d6b5b594745555f514f7779677593,
0x9579838b555f617153431f0b0a02342016080d0e15694b87916450746d6b757b031b456f8d9385072b2901045e42064e480c09052844807c101a13172f2125352d336068708c827a4a566e727e543877312337393f4d5b65635d67594f1d477d73190f145c4c40242c1c2a1211498f7f76868890183c1e362e323e3a526246413d3b27815157895826226a5a7830846c668a8e9294,
0x965a4e2a8a664236333d413739458d930335110f1e6e468c64740434267a820a503c787d554b2d735f19271890886d6563615c538589586c8494928e5262766a863e08101a131f29170d433b0509213f5751816f717f8f918769234d70381c0c3024547e0e5e2e32161422061220283a020701474f5956726068402c7c8048444c4a497b755d676b251b151d0b2b2f315b7779838b95,
0x97898f7f949531292f61352b434967710d020c207a5e523a34508c8286766b6d5b558b8890788430121622927c4a1a01174d535d573f212513333b3d0b09054b9187816054515f412d237d7374684c3836060e042e18102c402445156f6365777983858e624e3e6a466e6459564f1f1d070f1b398d93757b03111c080a26585c802844706c2a6642727e8a483c6927473719145a321e96,
0x989495797765638d93756780587071767a0a20180c4e6642122a6c7b573f2f174d537374685e4a3a34020e16085c617f473d132c40384c2224067e721a6a6e46415f1911311f293b4925261c107c9286828c503c965a32140f4b0523918f898a8e852b0b041d332d436d8359564f5154604844526264281e362e3e30847890888b7d37010d07030939356b5b55456f151b5d212769878197,
0x999333510f050d16067e8a898f9187694b5a2a6c7b35112567797765737468947f615c08031501070b2b224c382c1a0e135917435727212f3f395d1b458d636f8197190a2d3c4212261c1009183084789088807c924a3a32284456867662669646414f3d1d7d372314402e828c50646e1e24605472756b7170583420041f31958b3b5b6d8385534d494729555f5e6a3e52480c364e7a8e0298,
0x9a927c97777959573f455b6b35030f6f1509390d140216060c8a7e7275335d4b5a561a4a343a361e24183c6987817b6c709894958385898f91237d733d1048444341469612070b131d0137558b3b2517051b7f473132282c402e220e0804685e263e52628e805c58508c827a0a646e6a86767167614f1f51546066424e4c38201c11534d495f192d27292b2f212a3084789088746d65638d9399,
0x9b99938d09101c16141820382c404c4e7a8e8067756b5b6d7468706c7b573f716f636535612f3d59646276866a5c58342622363a44488a7e060e293147534d497f7d732d432b414b5d523e1a13010a111702565a9666605472333084789088508c826e464a5e2e423c32558b8385898f91989495794f515f28253b1d040b193723051b030807122a390d0f150c211e2445818769271f77977c929a,
0x9c90384047117f8f9198706c66031b2b224c4e627a763e46963c480c18150b010921174d43353b651f515789858e3a562e9a926a6e6478843054607c4a42361a041d4f3d132f3f7167492505231937412d0f12070d160e24067e8a723393756b5d5244201c102c28323129276f638d455b596d7468949583797797817b4b5a1e87697353615c8058340814020a508c8286888b557d5f5e262a39999b,
0x9d434d17596f81876927473d3b65638d8b7d23140d16084018101a1315090b07191d4f560e2286767a20040a065e4a42120305020c8a7e7254511f2931959498918f49675f0f3084783c2d7353897f71615c6a462844706c7b57999b412f256b35111b5d759333213f392a6634508c826e6462521c484e4c68746d837977977c929a2e2c38366024455b554b5a961e3a8e852b0137323e26588088909c,
0x9e96466e64597977979594989c6054727e8a8e22162004888676627a4e9993752521035d526b5b45817b4b050b01471d1f4f65638d3937412b534d4967612f170c124218907884304810117f1b1c1a33510f09070d23918f89262a6c664a4c3836066a5e7468704456828c50583419145a323c2d0a023a080e241e876927313d739b7d8b3b352e9a927c805c3e402c285f552913156f6d838543573f719d,
0x9f9c90183c1e3a8e7a4e163e402c28466e0244481c204c22383458706c2a5a7884305460240e0b1f77612f319579836d657b6676626459131536067e8a898f9d713f03051108107c805c6a6832265e525d7567250d0c5743859b2b07041a564f3d3393996f63451b3921098d8b7d0f694b555f19737488862e9a924a9781879198947f4951272d41374701174d531d3b295b6b3523140a508c82967242129e,
0xa0949802524844434d53615c58706c180c102c28043b0b03053231474911195f55508c82965a565e7a763e16201c1b0d072b859b99933321276f0f14404c3822295b6b6d838b88746860817b756779953d2f131d4f4159640a628e807c929a2e2625232d73693c420645638d866a6e464a3a9e121e663408240e1a361509171f0137356577979d8f898a7e725451573f717f7d91874b5d392a4e308478909c9f,
0xa18b83859b9993757b57897f473132557d233729713f456365615c58706c18142844201c2622241e8769272d437a76524880675f73534d498f91989c9f8d392a065e5640866a1a130b102c2e9a924a7c6081979d9e8e620a111b15335d4b5a96828c503c42727e8a6634350312160d0704889038363a020e083e466e6478843054513b5b6b6d74684c4e0c1721094f41596f010f05252b1d3d2f191f77799594a0,
0xa24e423c500a96828c464a5e56596b675d75210c48807c7947010b35035751456f8d999315180604205889978f9d9e7a667b1b2b2937558b8395332d27393078a09b736d6563612f91415f194943444c24542a3f69879f811f171a134f3d3b3177855b4d0709054b0f141626341c38406870717f7d2325110810283a8a9c908874646e8e52763e0d1d535c6c8494982c2e0e627e7260361e1202226a5a3292869aa1,
0xa3918719131d3b3d5d693c32466a868d93999ba0144044523e261c1b45636577798385434d53898f9d9e96828c5028254947684c4a664254727e8a48308478646e1e3a36151860242909064e5a4b4f5181977c929a2e220a016d6f0f7d5f73745e0e565941373534028e627a1620170d080c120307111f232d337567805c58573f397b6c2a212f2b0b279f9c987071617f9495310510041a2c389088a18b555b6b76a2,
0xa490181f041d1a4a5e0624607c8048525d9f9c98706c7b8197957977615c5820261c1622363363656d5b6b713f039d8f897f94a09b999375256707126662767a0a0c4e5a2a39576f594f4b4119737d23055553434d493b5f5154423c3214282c2e9a92a28a7e72563a3e6a46969e8e85831721270901084044026e1e0e103d134529314737352f34384c687488a18b8d86828c50647884301b152d2b0d0b110f698791a3,
0xa5969e9d8f89858e807c929a2e8688a18b3b5f73693c18243084785a4b231416221a0e0b07050a828c504a9765638d7b3935434d49473d4f777983959f5d6ba391878151453f57585c61672f295b591715032d412b9ba0949844706c2a210c12207a626634191125131d010f7d3755717f531b0d09020428646e6a685e56404c382c10746d6f271f31337593994e361e3a081c48522632463e76a28a7e06425472609c90a4,
0xa6a4909c9891a30d0c484e163e494d437a2044404c687473694b878160543084785a828c503c32312724182a6c7071677593999ba0947f7d555b596d6b5226343a0e564f4737413d3315030876a2661e067e8a5d53111f7779838ba18886929a2e04120a62646e46281402090b016f8d9f9505132c101c1a72969e9d8f89858e807c974a42363822292f252117070f1b1d2b616563453f397b353b5157585c6a5e5f19232da5,
0xa7a36b13100c48525d3331473d594f090b0e29453f575154308478646276a28a7e0642666081979d8f897f71706c7b03085c58343a449894a01422200a043b5f677593999b7d7369879123356153434d49070d161c1b21111f18122a398d8688a18b83858e807c929a2e2c384c405672364e7a9e963c27241e2805192f2b1d251a3e26021741466e6a68745e4a508c825a4ba52d15010f3732555b6d6f63657779959f9c90a4a6,
0xa884785a14239187816054727593032f3f71706c182a0204103d53523a32160d0c15012b1d3b5f6761397b66a2763e466e64627a9e9d974a4c382c28444056828c5019550531290e0b6577794f47370f071296a52d0a081c11136b5b6d43351f20265e067e8a485d2125333034585c6a687473694b4159574e996f634524221a1e3c42362e9a927c808e85898f7f1b174d495127099f8d8688a18b7d9ba0949583a6a4909c98a3a7,
0xa9a18b88a4909c9f090c305c583426110519736987816036151329453f2f3a52763e16120335232da5963c484e2a6c7044201c10043b1f7779959765638d6f6d5b559b9993757b393732a09498917d0f074947313d531b27575983a6224c382c2e9a928640565e74686a6e46414f1d0b0e0a021a285f51337254424a7c808e7a9e9d6ba3a76167174d4385898f7f710d081418241e4b5d21252b01067e8aa2666264508c825a7884a8,
0xaa6e644137237d9b5532a0783c2da596464a0e0a7a9e8e62521a2e9a926a224c382c40140f1e5a4e99938d636f81977c805c612b178385436d73198769271536a6a4909c9f09054b918f494d53477f89265834508c828676a2a884302a39a7a3252820041f29240616080c03666c186054514f565e5f676b9d717068949844020701135b3b657b755d3d9531332111352f3a3e1242727e8a481c107488a18b1d0b0d1b453f57597977a9,
0xaba5965a5659646e463e2e9a924a66424ea2a884783c6987914137477f897365776167757b6c70684c382c283214160612202b2d151b27181f237d55508c820a628e9e9d8f494d538583794f2f293101131d6a1a250719033534305c58570c02050488a4909c9f5d4b393f212a1e0f111c268a7e7254515f3b6d5b4581603633090b3d10745e7a43170d0e082440443a5248807c97958ba1a9a7a39894a09b99938d636f716b768622a6aa,
0xac9e3a1e21253e161c1b152729473d738985535c58573f2f3534664254721a52562e9a92868d636577794f6171706c7b4b239187695d9f95979d8f7f7d9b41462814402c384c4a7c808ea6a4909c18090c067e8a483c785a828c50192d0a207a6276a2a88430246081511f310532265e746894a0aa646e6aa9a70d030717024498a36b6d838ba188043b0b11434d495f677593996f595b554533364e2a3937012b22100e08131d0f1296a5ab,
0xad6b25071d535519230595794f5652aa6e46282c383660544266a2a8847864627a8ea6a4909c9894a09b7d5f67172103272d4b098d63657761719d9e96a5ab9f5d1b15135b6d010f397b815133314737353b8b8385897f8f494d430d0b110a02164e302a6c7044200c121a1c08763e40240e3a2f34508c825a1e87697374685e6a72759399573f456f593d4191a3a7a9a188862e9a927c974a4c222b291f04183c488a7e0610143226585c80ac,
0xae7e8a5d1b1c52263e4696a57b6c7058573f032109021783a6361e3a2a390d615c6a68746d5b3b35110f141890a438201204285f7d7f716b76a2a884786f597977979d9e7a5e32224c4a7c929a2e2c13150b05312f4f1d1f010a828c503c2d434d53897365638d9f9594989c607254303408161a103d412b858e80ac88864047372945240e060c4844565a4b335181ab2769871923918f490725677593994e426662646eaaa09b558ba1a9a7a3ad,
0xaf9b557d736987919894684c382c135b6b76627a5e6aa9a7615c58576f99937572362229713f4581aba5963c1e241814a0aa646e463228041a10746d3b330f07094f56828c501911494d4335031b0d25a3ad2f675f511f0b0e161705020c151d0159413d3195797765638d9f272d2b20120a2e9a92979d9eac807c4a343a083e408688a18b83a6a4909c6066a2a884305442067e8a8e8553898f7f4737234b397b6c7044481c26525d212a4e785aae,
0xb0ae9c90a4382c1026121a33636f81034524273c96a5ab9f95797761656d5b59573f2f292b398d8b83858ea6224c4a0e16201c526b76627a828c5034585c6a6e462864aaa094685e5f7d0f211b7f8f898a7e061e3672607c80ac9e3a3237352567493e304e2a02564f09131da9a18874736987919844485d53551997929a2e8640471107040b0523145a7884a8a2666c70719dada3a70d1f5154421815174d433b3d3101080c0a2d4b7b7593999b41af,
0xb1af9b999375253e323a3606101c164e2a12040b1f656345555b6d735f7d918f7f110a6428051987690f39374159471d131a0e026eaaa68e62666c7ba5ab9f9c183c4254726f573f710d14080c031b2b07098d86767a20587098805c61a7a3ad9d6b671715335181604844433b494d53858379958ba1a9774f3d312f35232d27215d522689977c929a2e4a5e7488ac9e96466a6894a07890a4382c4056828c50343084a8a28a7eae5a4b1e242901224cb0,
0xb2ac9e9d03816f727e8aa2a8847864414f1d191f2305133d47290e026eaaa094687488a1a9a7a3ad6b5b5917162658805c080420121a4a4696666054423c2d0f066a224cb0ae86828c5055534d493e320a62767a43110b100c0d09153331958b3b35370107256779836d7389977c929a2e5e565a1e4ba5ab9f27514524402c28141830343836a6a4909c9844706c7b75211b1c52484e2a3a8e852b393f2f71617765638d93999baf5f7d7f8f9187695d57b1,
0xb3979d8f89858e807c4a0e0a22101a3e46285faf9b7d37474513239187817b4b69733d959faba52d151b535c5834020c212533313b51273c7884a8a276627a20042e9a928688a18ba9a7a3adb19993755d523a08141812161c488a7e0624290d0109070b05174d43449894a032265e56402c384cb0ae5a1e2a4e364254726f8d6365351f77794f61676b6d74686a6eaa64412b2f3f035739300f1d1911497f71706c66609c90a4a683595b55508c82969eacb2,
0xb4969e9dada33523053d0b07126634585c53477f8f898543414b5d9f95311f09032f6b6d5b557d8ba1a9a77176627ab2ac88041013250d1b152724303e080c481c265256023a44706c2a1e0f37191d011a2e9a92974a4cb0ae9c90a4382c4014184254607c808ea68379776563458d8622290e067e8aa2a884785a4e16202b393f57513b3336726a6e46285faf9b9993757b816f594f6167494d17b121110a828c5064aaa0949891876973745e68323c2da5abb3,
0xb5474f91876973745e325a828c50588088a18b7d1d1329011f0d054b335d7525117f713f5739450381abb3ada3a7a977979579595b6b525672607c929a2e0a0b276f7884a8a28a7eaeb04c382c2804083e4967612b171b150c302a18240602b2ac9e9d8f89261c103d312f195f3b515442361e3a7662666c7b35344a466eaa6441af9b55372314a094987044207a8e8583a6a4909c9fb121090f07121a160e228640686a5c534d436d65638d93994e483c2da596b4,
0xb6b2ac9e96b42844521c110813151b211716145a1e3a34352f67808e85898f9db3aba52d0f302a1226585c61a771706c66607c97929a2e4a65771f2337190b0905070104200c3633638d8b1d0d25a3918769735faf9b7d55320a02100e24181a22a683794f56828c503c4254727593996f6d5b29453f03279fb1ad6b76627a5e74684cb0ae067e8aa2a884784e485d4b392b41463e6aa9a18886402c38a4909c9894a0aa6e6459577b8151494d433b31953d537f47b5,
0xb7759399b1ada3a7a9a188746894a0aa6e647884a8a276627a828c503c182408111022201f3b0b192d23352f2567807c605442067e8a0c481c1a02030131292b4146320a0428b496a5abb3b57f71706c7b4b5a141612265e4a0e0d070905174d4385898f49514581979579774f56596f6d5b557d9baf5f0f211b1527573f3937473d132c2e9a926a723638a4909c9891871e2a303e4086aeb04c4e6634585c61531d33636573695d9f8d8b83a68e3a44526b9d9eacb2b6,
0xb8a6a4909c98947f47012b295505959f09394b4f79771f135b6b67755d535c3e76a2a884786f8d7b666c7044484e7a62646eaaa0325a828c504a7c97929a2e56596d838b7d9baf5f5181456365610d0f1517190311072f3a9e96b4284641372391871e2a211b305460240e08041022382c1a1c16202652b6b2ac808e85898a7e0618423672333d737488a1a9b5b3aba52d3c6927313b0b0a120c02144086aeb04c685e6a1d25a3a7713f57583435434d498f9dadb19993b7,
0xb9af9b7d91871e5a14a0aa6e4628b496a5abb35b6d43353b3d73657779838b1d151b300f693c32312724080256828c5064627a20161c2689858e807c10040e3a3e402c384cb0ae86929a2e3633638d392b29221a18122a4e0c485d9fb1ada39844706c7b816f7884a8a28a7e065e4a979505412d4b4f610da7a9a1887468947fb5475311212f072575726a5c5834191f09010a0b0393b7995759174d498f9d9eacb2b652766b13233755453f71675f51544266609c90a4a6b8,
0xbaa4909c989468745e6a2226325aaeb04c20160e0401070876a2a88478640a62666c704452b6b2ac807cb8a68e852b1d132f3a9e7a4e0c1503067e8a898f9dadb19993b7a7a3917d73054b5d481c1a250d0f30544236601e28b49612110b091f192924182a211b273147537fb5a9a18886929a2e402c38344a97b35b6b71555f67757256021014233735656333513b494d1741af9ba0aa6e463e5c5857393f456f596d432da5ab9f953d4f617779838b8d7b8187693c508c82b9,
0xbbad2f6b5b6d434d495f5e6804887473050b11072521171f1d012955713f4524186c704452b6b27a8e8a7e061226202286402c384cb0ae9c6066425451276987917d7fb5b39d8f89852b2da5ab816f7884a8a276626441371914160d231303151b1c483c32313b35a3a76139099fb1999bafb9828c50343a3e466eaaa09498020a085c58577b8d633336726aa9a18b8395794f776597929a2e4a0e56593d47535d4b5a4e2a300c1e0fb793756780ac9e96b4281a107cb8a6a490ba,
0xbcaca4746d736597958b292719b9af231d1f17118f89575145150f1428323a362c246f8d635d333d134f4191879f817b756b5967615f5e4a7a828c1c085c686a9294846c585088909cb464aa6e56a6b8b0aea24e763e8622423c2da5abb3b5a947404c7c1038547e0e0a061a524480988e8a662a1e0c252b3937010b09054b559ba0787d7f494303352f073f6993a870620204342e2612b29e9d3b5b31a19ab6465a96ba726048301820161b21b1b799a7710d4d5385777983a3adbb,
0xbda17797a9a7b7998d3331afb95f5e563d0b27ba7252766a6860483039292b615385bbadb19f874b5537412f917d736d655b62468c70586c5c4c7c7983958bb5b3aba59ba0785a3282968a667a4a1820042e1a86929ab6a88494982c36062a26b29e8e8044433b3525a39d898f497f71675d6b757b1b210f69931545636f81514f5947403834a488909cb46474503c2d23074d3f5703120e7eaeb0b8102224140a1e283aa6aa6e020c0d1705191f1d1309011108163ea24e42541cacbc,
0xbeaa6e64b49c8a9690886d65638d99a77f615c68403ea2aeba27242c2e9a7e726048301b3929221014040c1206454b55329294bcaca4344480988e3a281e213f4d531d4f3d415fb9af8c829e9d8f494a4cb0b8a65659477d739ba078846c588997a977859369879fb1b76f81abb3b58b83a3adbb6b755d57511f20160a081c387071677995912f02521a7c74503c1819370f1533313b4335110105030b0917130d2b07b646620e5e667ba52d232526b27a76866a5a4e42362aa8545ba1bd,
0xbfbbada3838b292b2f020a04686a6e827a764e12427260484b2d1937395d636f8d45512781aba59ba0785a3228201c8c464105550d130b656d6b6771617f7d91afb95f73b3b5a99795797c80982c2e0e3133361e3c50586c84945c531d2369879f9cb464748840240616141009030f01474f3d59565e4a4cb0b8a68622928e523ea28a662ab60715bda15b3b358f89573f9399a7b7b1757b494d85773854a870629a7eaeba9690180c25111f439d9eb2263a4434a4acbc08301b21171aaabe,
0xc06c84a2aeba42726eaabebcaca4889096668a0c0d1676629a7e0e311f3b5b5967a7b7b1755d334b2d0f141d2b293719181022064e45151b03070b132523050927399993bda19f87914121171a7c7995833d56a6b8b04c4448609cb4647450585c680402526b352f110a464a7a5e6a86928e80989430081c8c82325a1e2ab6a85424403e269eb21220283a362c2e343c78a09b7d555385773870717f8f8997a9b58b8d6f81a5ab7b57514f47016163656db3735fb9af693f4d49439da3adbbbf,
0xc1b9af8c465aa28a96909c726f717f8f97895826b2b62aa830322e221620183c50886d6b672f4f59798395917d558b9ba0a4ac98807c7464b487757b93151d3d565e424a1a026e6a68701c35345c53854d3f512d332721252b0705190b1041615f1f13b5a97738313b6563bdaba5818d45475b2337391b173a8e524e767a9e8273b311030c44434957694b5db1b799a79da3adbbbf9fa101060e0408bc948454242c28140a1e0f09290d3e404cb0b8a6aabe86929a627e36486078aeba66126cc0,
0xc256b8b0ae727e9aa1bd93151b252b291d224a1a2e2c242721414f596b755d638d8b833d332d23466252767a826e6a5e66ba965a1e3c6cc0a884a28a2ab6b2ac1c34588997a9b5b3aba54b559ba0787d736d655f617167051937474c685c94928e9880480c4420120e16022f110f09037b816f51423660545b7738704d53433b9da3ad1749358f7fa799b7b19fbfbb8507313f395769879195797c10130b269e3aa68688a474502814320aaabebc08403e0d011f0406454e3018909cb4648cafb9c1,
0xc363010b263a1a7c4c16080a12180c1e96ba668a726e02526b59794f5181a5ab7b75b1adbbbf9f87918f89497f716fb799a7a9b5b36d65979583a39dc1b9af5f5e2e3e4e065a78a09b8b55322240477d73828c70621c0e10041424301b454b6977854d43033534204428053b5ba1bd938d33133d25232d1911211f291709150f0d1d532b37beaa64b43c5074a488909c604880586cc0a82a364254382c988e9eb2b646412f07313f3927575d67615c68b0b8564a6a929a7eaea28494bcac7a7686a6c2,
0xc48c829ea6c2b8b0ae7e627068604844202850584a4947596b6d73b3b5a99789855b77794f53557d7fa79d8fc1b9af3129174d3fbdab512d23466e8e521a22242c1c342e747c80989492b21216767a7b573c4b4110141d4542965a6a86beaa64b49c8a3a321e4ea284392109133d338d6f690f78a09ba5819fbfbbada3a19ab6a8c0185438403e26252b3701045e0e022f67710d0b195f6563615c4c563672ba271f838b959187991b152a666c9088a4acbc08300c060a053b3543110703935d75b1b7c3,
0xc5c37d9ba07884a8c06c66ba726e561a10180603073f57699399a7b7b12127514f413d3b0b0420283a3e2e4222140a829690886d655b8589978f7f617167596b755d4ba5ab7b816f0f1973b3b5a977a1bd15458d63010811431f290d0e7e2a1e12267a764e52621c16020c09174d312f2b3534a4acbcbeaaa6866a5a32304844809894928e8aa2aeb0b8c25e4a49471d535c684c7c7983958b5505132337391b25a3adbbbf9f8791afb95fc19d9eb2b69a468c64745058703840242c3660332d3cb49c54c4,
0xc6c25e0e16204448601827baaeb0b8100b3b4353557d78a09b73828cc4b6a8c06c84a24e421e96908874a4342e1a56523e86928e9e9dc1b9af6977a1bd93855b4d3f212a264a7a668a9cb4646e72362c24300c12b2acbcbeaaa63a0217adb1b73999a7717f76627e9a46231c5438705889978f354957035d675909066a5a3228140a503c2da581511f29312f610107151d224068044c7c8098945c2b1b0d0811134f7947a9b5b3ab7b754b8791958b8d9fbfbb6b6d655f1941370f0525a3833d33456f63c3c5,
0xc7b3b5c5c37d47a9978f89857738466e6a5a78a09ba54b455181ab7b755d67595b2305414f79833d3b1f310137558b9591879fbfbbadb121251713332d19140a040c0210223e0d1103352f070e064e422e32161c08406870717fa7b7998d6f636573829e8e8a72361a7c4c4420283a2a12260b1d2927090f151b393f6957494d629a7e546048805850746d88a4345c2b6ba39d4353615fc1b9afa1bd93a8c066ba961e3c6c84a2aeb0b8a6aabebcac7ab2b6c48c64b49c901830242c989492867652564a5ec2c6,
0xc8a0785a32beaa642c38408850283a36566e829eb2b6625b4d43494a7aacbc94988e805820083e764e425ec2a6b8b0ae727e9a866a9222262e34a47404181013251117211b0f1554c48c460a1e2a30240c02061266c68aa284a8c06c3cb49c9096ba27291d0d0b0509072f413d59474f797c4c44521a16145c2b352d73656d6b677153617fa7b7998d633395838b9b555f19b9c18f917dc3c5b5a977978985bbbf9f87694b486068701c0e313f93bda1af2337011f3b9da3adb1755d035739456f51817ba5abb3c7,
0xc9bfbbadb19f8127396fb757519096ba66c0a8b6c48cafb95f5ec2c6026e4662767f7d558bb5c5c34b5d751b09053b65739ba5abb3c7c19d431f833d2f250c03120e1c20820a5064b43c78aeb0945c6c848a1e0f061521339597778553612b356d74040b192d8799a27e9aa1bd638d933f6923070d1101131a2e3e3a1749898f914137325a36729c2c386a9286beaaa6b8564c167a7b4547a9a76771314d5b5424141d29281018606870584a22422a304e48443426b29e8e52a36b594f797c8098acbc084088a4a0c8,
0xcabebc9498808e8a9cb4646eaaa656596b677170686a5a9690182034a4887450c8c06c58898f9d9e82736d6597a9a77f7d555f5e7a7b75b1b79939451d2292869a7e54a8b6c48c1cacb212423c2d352b3729313f4d5b23131527332f0702060e0b3d4f516f635d57697785535c61010fc3c5b5b3c7c1b9190a262521171b3024400814323e76161a1e283a526266c6c2b8b04c041f110d433b05090393bda1af91874b4146382c44486072baaea24e2a362e4a4947797c100c8478a09ba5ab819f8d8b9583a3adbbbfc9,
0xcbafb95fc19d9e2620040a143cb464281e028e80982c1c0e2e3e52565ec2b8b0aeba424e0612b2ac7a826e723660484b755d393f07118f35497f766a4a468cc4387062b6a82a7e9a9286a6aa1a3a161b0f19412f676171532b37559ba0c8c06c5850747c100b01638d6f51451d2931a1bd159399a7b7b1ada325235b549c9018244c4434a4886d6bbbbf4f590913838b95978985777947a9b5c5c37d918769577b819fc9c7b3aba52d73653b3d3327030d05174d431f210c085c6840223230785a9666c68aa28494bcbeca,
0xccbc08103831335d030d01052325260b099f87917d55321e282044480c047450c8a07884a2aeb04c7c8098949286a6b8c2c6cabe370f19413d2f4f5947406860727e2a5415070e0aaa64b49c9088a4ac1c1a060217677977858957394551816f7153615c2b356b757b497f8f11433b2724143c96825e2e2c1383959765c7c9bfbba3adb1b799a7a9b5b3aba52d4b693f4d62708cc49ab6a8c06c583430184a226a5a466e8e5256363a8a66ba42124e763e167ab29e9dc1b9af5f1f211b1d298b9b736d5ba1bd938d63c3c5cb,
0xcdbbbfc9c7b3ab150f050d2517090c031b30246f819f8791958b83a3adb1212f0222928e98945c4c403e52621c70686048807c794f130b115127292b07191d1f01638d99b7a7717f7d9ba5c3c5b5a9978f8985cbafb9c19d9eb2b6a8c06c58202814a0c85064b43c7884a2aeb0b8103877a1bd9369235b544218909c8a2a0e124e76868874042c1a167a264a653b313f573945473735497b756b6d732d333d5956a6aa6e6a5a1e0a968232becac6c25e66ba727e9a2e34a4acbc0806363a44434d5361675d4b555f41468cc4cc,
0xce5e0405010d0f6f2406122a150e313f6957899d9e82736d88a47450c8a09ba5c37d7830341c1a2e22141d298b8379590910131716028e5256c2b8b0ae72ba9690182026586cc066c68aa284cc9cb4646e6a764e5a463877a1bd938d45332f4f511125a36b757b7ab2acbc0807030b190a1e0c4860362c404c7c809894cabeaaa686929a7e543c424a65635d67615c6870a8b6c48cafb9c15f1f433b3d41919597c7c9bf9f874b553228443a3e625b85532b3747a9a7717f498f352d234dcbc5b5b3ab8127211b3999b7b1adbbcd,
0xcfc19da32505231301374191af8cc4cc84a24e060f141c547e9aa15b594fbfc9c7b3ab15bd933f5751458d63654a4c4047a9b58b9579833d563a160d293b434dcb8589491135032d4b33603672aeba6612262e0e2aa8b6b2aca47488901820586cc0c8a0787d9b55531d0b6d735fb919172f022224273999a7b7b1adcdbb6b67716f819f876977978f7f61c5c3a5968ac6ca94982c4448807c1a10090c9cb43c500aaabebc08041f31072b5c34301b215d757b7a829e8e9286a6c2b8b0687038466276523e325a6a6e64281e425ece,
0xd0b8b0685c6c664e52444880988e9eb2aca4747c79775b8507b62a12022f2b53554b451b030c083094bcbecac6c2ce5e044c4a2658342e1a56a6aa6e64b43c1e0642baaea284ccc49a9232162028500a0e7e726f0f0111514f59091018609c8a9690886d65735f19373921250d434d232da5c3636171a7a997c7c1b9afcbc5b5b3ab817b756b5d67053b3d41cdadb1b7998d93bda19f8791958b83131f313f69150b358f7f491729471d141c708c827a7662463854a8c0c8a09b7d785a6a22863e3a362c40242733c9bfbba39d8957cf,
0xd1bfc9c7b36d3b352d4b757b575d6bbbcdada3250d553230242c281e0f15bda19a7e5460480c3c50c8c06c585c949286889096826e724251456f715343444c47a9a7b7b12139998d9385cbc5b58b839597899dc1cf8f497f7d37231c2a120636332f91879f09011f81aba5c363612b1b03110b0e31291d134f413d59563a26468c70a884785a6a76523e4ea28ac6cabebcaca4747c1a0205677917074d3f69afb95f19271820084022160a0468b0aebacec25e2e3438775b62667a4a65739ba01410b8a6aa64b49cccc4b6b29e8e8098d0,
0xd2963c7884a28ac6ca160e56c2cebaae7e627686a6aabe377d55531d1b172111352d73825e6a5a460a124e3e22021e4b05010840387068b0b8d0988048601820342e04061a10283a3214191f433b0b13833d4f595b54a8c0c8a09b8b9597a9a7b7998d9f8791415fb9af69575127090f0d0715bda19a928e6e725244945c2b6ba39d8985bbcdadb1755d636171672f25234dcb93030c1c8cc4ccbcaca47450586c667a9e26b2b62a30246f81a5c3c5b5b3ab7b497f8fcfc1c7656d88909cb4642c36424a4c7c7977313f3929474533c9bfd1,
0xd3d1a97738c49ab6a8547e2a4e06020c25a3adcd4191879f21335d75b1b799a77f71535537354947595ba1bd1593690fc3a52d4b488098d0b8b0aea284cc24223e86926a6e8e8a9cb43c14101890886db3737d9ba0c8c06c66c6ca94443a361a01291f17050903577bab8127393f31234d708c1c070d433b9d9eb2aca434040a12164c4a7a82321e4251456f8d63655f190b134fbfc9c7978985bb6b2b5c612f677995838bb5c5cbafb9c1cf8f112028642c7c745058262e5ecec2a6aabebc0840686072ba965a78301b1d3d565276620e46d2,
0xd4bcd0646e02521c200a827a62761622243426061e87914b5a565e7eaeb0b8c2ceb3c797190fc37d3741cdbfd1a9a7a30d25bbad9d6b75215d69577bcf8fc1cb958ba19fc9813f2f3d3351494d534745150b0703117f71675f614f590109392bc5b5aba59ba094cac68a8973051b272d6d7488a44c3890ba363a2a66124e0c1743353b1d29311f23135b55508c7c80acb2b6aaa6869a928e8583797765636f78d2969e3e6a5c5870984068104860a8a2be32464a0e2e2c9cb43cc0cc846c44281a7242543018040814c4c8b9afb199b7938dbdd3,
0xd5cfc15fb9afa1bd934dcbc5b5d3d1bfc9c7976573b36d0b3b3d414f79775b625244945c6c664eaebacec25e42543810222e3e26020c121e2a7ed2690f14040163c3a581ab150e160d17adcdbb25051309596b35430306458d99b7a7a9474cb0b8a6868890960a323723078589494a561a1c084024276f51118f912f211b392b298b9583a39d9e828cc49a465a78a09b7d554b879fb1757b7a767f716761531d191f313f575d332d3c34a47464b49c6036726eaabecac68aa284ccbcacb2b6a8c0c8505870686a928e3a2820183048807c2c98d0d4,
0xd6ba363a2a305c6a766264b49c6cc0a884ccc4c8a078d2965a828c50284641593d83a6aab6b27a9eaca490382c7c4a65638dbdd3d1bfc2cac68a7e726e1e213f2f3147794f77979da3256761a7b793333b435799b19f817b391b05323e12201c1a565e7468947f715545515fb9af9b85bbad6b5b1308343c14402e26272da5abb5b3cebea2929a86ae1842542460660307114989c1cf8f9187c9c30f156f6dc7010b040e293723190a0610485d6973cd7d8b95cbc52b534d17164e228ed09870588088a1a91d1f350d025244d4b8b04cbc0c094b75d5,
0xd7cdadbb85c5cbc1cfd593b70fc38719143c5034264a565ece92a266969e8e524880585c301b1cacb2022a366054424e6276bebcd098a30d1f1783797765638dbdd3d1bfa9a18bb5b3c7c9819f27182e9a8688403e32167a826e726ac2a63ad4444c2028106870713f2f132c24220e067eaeb0b87c8c64b49c6c7b57695d333d596d74a43890bad21e5a4b756b25233747534d49675f514f41460a2da59b73899795ab150c8ac6ca9484a8c0ccc4c8b9afb121093999a76135439d8f917d7f11121a1d2b0b0304010807053b31295b55456f78a0aab6d6,
0xd85442666c7098d0bcd444481cac5c6a3e627a26b6b22e2c403890bad2784e3660b8b04c7c8c50588067757b353747b57f534d4989733d3b33c987693cccc4c8b9af914f514539212a3a76beceb3aba5c37d9ba0685ed6a434301b150b090216141022929a8688a18b1d292406ae7e726f8197c701113195cbc52b25bbbfc2a68e858379596d2d279f9cb49646414320180c8494cac68aa2a8c0c18fcfd59399b7b15717130d05281e5a3252aa6e647404120e561a4a65771f5f555b6b5d638dbdd3d1a9a7612f713f030f4b231907080a829e9da3adcdd7,
0xd9d7cdadb39da3bb85434d5389739b7d2314444c645088a18bd3bd8d63650b101a0e24183c741c947f8fcfd57ba52d4b553741af91b9c1cbc5b5ab95837977615c6a5e68402e3e3054424a564fbfd1a997c7c9c3871e122a667a6276a24e999375723638201749473d3b6d59132c04ac9e96b42805251b2b1d016fb1b7a70d716b5b453f2139351f5f672f2931110708d098705880480c8478d2bad6ce929a865a4632160a192715030f695751819f5d33090602b2b62622a6c2cac68a7eaeb0b860a8c06c9c90a4343a528e6e828c7cd4bcbeaaa0c8c4ccd8,
0xdacac68a4844145a96820a0418090fb79993d5cf8f9d9e3e49670708d06441011a1c747c8c50bebc4cb0ae7e7212032d151d130b27061b114335a325755d4b230502b2aca4a6aa6e46322e26b6d6cec26a68a0c8c4ccd8545c61534d0da7b99198948478d2ba9038402c28b49c60b8d43a3424304e525e4a22869a92a2a8c06c2a66766b5b653b5fafb1211f2931473d100c202b1757693c1e4236560e167a628e85c5c79781c987193755c37d7f89c1cb9579774f516f59836db3b5ab9fbfbbad2f3f71705880888ba1a9d1d3bd8d336345397ba59b73cdd7d9,
0xdb33603648802f9195838b55532b3534269e8eb6b2929a8688747c7977315b653b3d564a5e8232224068b0b8d098ac7a767fa7b799932a3094bcd4444349172928145c4c47594f415faf8c46237d37395d7bd5cfc1b91918103854c4cc9c90d824272d87b43c4b458d81513f5789854d0705030f1b756b6d0b1d15060c1e96d269a5abbda19fbfc9b12109131f0111201c083e160d0e6266ba42ae785a6a6e642c25bbada39d8f97a9d1d3b5c5c3636167716f727ea2c6c2a6aabecacbd9d7cdc8505870a8c06c848a3a524e1202040a1a2ecec7b3739ba0a4d6da,
0xdcd4d00804208232559ba014191d4f4779838b9597a9a79d8958802f3d595b3b656d358f497fc5b5d3d16f51631b1612060f392b37bebc9498aca48890d8b0b8102829314d3f575d4b415f732d23697785937b7acac6c2a6aa9ab6dad6cebaaea28a8e9eb292221a1c0c25112115bda10109034353615c684c4a563a443438c48c70710d3e402c7c742e42181e3c960a26465a7860cc84302a7ed2a8542436484e76866a6e6450c8cdbba3ad17131f81a5abb3c7c9bf9fb1b79987b49c7252620e5e66c06c756b670502070b2745338dc37d91d7d9cbafb9c1cfd5db,
0xddd3d1bfc9c7b3b5c5cbcada6a9286beaa0a2625212a8a8494bcd4d0982c2810b8a6564a2202045e4218155b773840474cb0d8cc9c72361e5a468cafa1d9074d0d11511f0b19141d1b3f93bd7e9ac4b6623e3a9eb2d6a4ac7a76528e802f171309594f797c7488906c754b87b43c3435497b450f05030c060801636f81aba5c3b7a77f615c5850646e3282201c0e12161a2ecec2c6a29939292b37413d839597a99ba07896d2a8706860333171538589bb6b675db1ada39d3b6d65737d558b8d9fdbd557cf8f91d7cdc8c06630245469232d27baae4e4844435fc1b9dc,
0xde4e76dad6cec7b3b58b8395918fcfc15fb9afa1d9d7cdada3bb6b5250c8dc8c4641100e040b3d132c64b48775b1b76f9fdbd5a5694b559b736d659777a9d1bf4f5909010528442034a4ac9894bcd4d0b8c2a6aa9a7ed2965a0615bdab7b03183c57818d33c95d6761c57fa79993a83039840c60729c90d8241b3f4d7038312f114349899d9eb22602229232becacb85532b1d45474088866a6e8eb62a42aeccc4545b6266bac06c4880585c68b04c4a561a171612a28ac6363a3e080a827a5e2e747c7929377d78a014192d27211e0fc363511f3b3525231c070d71d3dd,
0xdfd9d76987c9c7dd9dadcd7d1d07174d438379774f2f6ba3a7a9d1bfbb859bc5cb9531321676dad6b6261220343a0e56402c0401066a5c617fb5ab9f213f710d0c84783c48806749898f919802081022389088a18bd3bd8d93994ed2ba422ece5e747cb8b04c640a1103c35529456365733d532b41afb9c1cf7b35374759135bb36d6f0f15dbb15758504a1a466eaa8a8ea6a4ac9e7ab2c8c4ccc0a8a26660362a5a1ebebcd0d4dc8c82869a929781271b39b7d5755d4b333b5154d83018241419232da596b4285f1f090b05253e62521c94a06870446c9cae7e72c2cac6de,
0xe0d8543c1ed2784ede026e642c2408032d575850c8c4cc8494a0aab6d6ce929a2e3e76627a8e8048609cb496baa4a63a320a010b273111350d43170c44144086828cdcd4d098706c66c68a2a5a067eaeb2dacac2b8b0684c7c748890383672424a466a5cac9e120f1b7b752528041d07191f210915333b3d052313b35b29979ddddb8385bbbfa9d1d3bd8d8ba19fabb595cbc1c0a8a2bebcc52b220e101a16201830341c525d636577796759565e26898fcf39375545477f7161534d495f7dc3a59b9993d5b7a7a3ad6b6dc7c98791b9afb16f51813f2f414f4b6973cdd7d9df,
0xe1dfd9d7cd7d9b99a7719d6badb1171955c387c9dbddb3c797777995cbc5bcbea2a8c0c1b9af91a3bb8589736927211e2a39b793d5cf8f1143353b3d3132825a463e6a5c5460363840242c285f514fbfa1a9d1d3bd8d63654a3a44565e524e4c68743c342022427275256761534d0d09101c48301b1d8b8890a4ac807c8cdcd4d098706c9c9f5d4b2d2b292f3f0315331a869a920e0b1f180c085064b496d2bad6ce2e041266620a0523135941370f14c4c8a09484786f57582616767ab29e8e026eaab6dacac6de8a7eaeb0b8c2a6836d5b45817ba5abb57f4749070106ccd8e0,
0xe2e0c48cdcdd9d4303213f4d70716f72bac066c68a2a1e4251812709292814a0c850646eaabeca949232221d4f5361dfd1bfbbcdd79187b49c9fb1c9c7ce5e6adad6b2262008bcaca43444d4d0b8c2a69e8273b3abbd638dc3a59ba9a77f8f97957959672f80988eb6a8d2de4eae7e6252563d656d88747c100207d98589585c4c161c23afcbc5b5d38b83132c250c30486c90963c7884a25a464a7a76869a2e1a0a1206014749577b9369773831a15b5415332d1941377d550d0e041824ccd8b068403e3a36605d6ba3ad17050b3b1f5fb9c1cfd5db454b751b99b7392b35110fe1,
0xe3cdadbba30d07392a664e224c010525677995cbc1b91f3b1d1317193404746ddddbc987c3e1694b7593b7b19faba59b99c5c7593d3147295b452454726f638dbdd38bb57f898f91af414632145c6a5e424a97a9a1bfd1dfd9d7377d73532b2f3a366081037bcfd5573f71a76177650b111c1b152d2335494d4344d4dcc8c4cc84a8a23e1a022616120e2e9a864068a0aa8a52627a76927c8c50bebc949870582008d08e8583a6b8b0ae9cb4282c38104880ac9e9db3cec2cac6dedab2b6d6a4ba9088e0d8300f3327215d6b555f514f56820a1e6e640c09186cc03c78d2965a067ee2,
0xe4c0a8a2768688a1bfd1a997c7dddbc9099f211b5352aabe929a2e0298706c84cc9cb43c2d0a64784ed2ba90a4a6838b8dbdd3a7b79399b16f634506181a131f777995abb547594f3d2757494d436d65615f513b334b2337410507124266627a26205880ac1c947f7d73747c8cdcc8c41416ca3e5c30d8e0e2ced6b6b2dadec68a48443a5636224a0e0da39db35b5550083438100c15033f2fadbb25352b9ba5c3e10f695d6b75d5cf8fc1cbc585891131011d0b0454241e969e8ed0bcd4b8c26a5e7eaeb04c402c28466e726068a032825a2a397b818791afb91929176771dfd9d7cde3,
0xe5dddbc9c76d6f514f77794749e3cdbfd1d3bd8d6345397b35030901151b27217525050b11131d290e0d4d532b072f678058709891a36b5b657369871e6e323a2a8aa2929a86825a466a7662528e9eb2ac5c0824181028201c340217195550becee2e0d8549c6c8494a09ba5c30fe1d7d9dfadbb8583a6aa64b49612727eaeb06874a44c389078d2ba667a4e48303393d5cfc189260a06360cbcd0d4dc8c7cb8c25659573f8160a8c0ccc4c8b9afb199b7a771615f7d37414b5d3d313b1f2314163e402e221a4a9795cbc5b57f8f9db3ab9fa1a98b88042c44432d3c425ed6b6dacac6dee4,
0xe6d24e999bafb1adcd7d555b6b5d3d0b2b85bba391b9c1cfd5b7a7a9bfa18bb5b3c76ddde3494d17010906cc68a014c4c8dc8c50587098d0d4b8b04c38a474043b430393756761712f3133302a661e0c213f819faba57b6c5c3402564a42ba907884a8c03c690f1b1d0d16261c5253732d19138379472757596f15363a767a620a08242945dbc987c3e1d7d9dfd1d3bd8d6365351f233732be929a86aea23e220e1ac26a6eaaa68e807c6048102c2ecee2d6b6dacac68adee4acb2825e7e7212189cb4642820444088e0d854515f410595cbc5bc947f8f89112507394b5a46969e9d97774fe5,
0xe7db83a6565a326e46282c3820440c150b0e10186c5c4c4a22866a5e2e9a92a276becec2bfd1dfd9d7cde3ddb3aba5c3031b1d5311260a7a6266427233c99fa1a9b58b3b313d474008062724455b290905072f67a7999b85bbad1317016f638dbdd3e57977657b75252b0d0252aaa09495cbc5c76d737d918769e10f3735434d493ecac68a8e9e9d8fc1897f614f5957b1b793d5cf393f71705850554b1e191464b49c54d8e0e27eaeb06874a48880ac041a1c1612963c34e4dedad6b6b2828cdcc8c4ccc0a884304e2a211f232d41afb95f5181977cb860485d6ba398d0bcd43a36ba9078d2e6,
0xe8e6d2ba72969e1211352b0b131f09393f2f07174d43531d7dc3e1695d576fb19f8187c9c7b3adcd414b45150c84a8c0cc9cb43c481cace4d4dc8c64789038a4747c929a86dacac6de4eae7e8a66345088e0d854603642182e26d6b6b2826eaae2cebea23e3a161ac2a6b8b0684c5c8058200a01062a5a14c4c8a09b99b7a96a4a46283024299777616779595b6d732da5abb547273d3b33313222021e2175d593039d71555fafb91937239198a3a70d1b0f5149e3ddd3bd8d63654fe595cbc585bb256b7662525e7a8ed0bc947f8f89c1cf7b6c7044560e042c40081005d7d9dfd1bfa18b83dbe7,
0xe9d9074d23372b6bbbadb19fa177381018605d4bdbe59579593d65978919b9af91d7cd412f4f5385cbc5c38d6f0fe1d890886d0b03330951421e0c4880988e6eaabee6ca9492863e260a32222e365a788439573f15315b47a9a79dc18fcfd5a581ab7b7a9eb2e3433bdddcc8a0a4d6ce5e5f1f290161dfd1bfc9c7b3b5d3716717051311202850586c758769547ea2120e9ae0c4b66266c60206304e4563bde79399b7211b1d0d16da6a4a497f76521ae2a6b8c25672aeb04c7c74041408d0d4443a8a96bac0a82a46d2dee4acbccc9c2c64b43c2d27244068708c82739b7d558b83a325351c345ce8,
0xeae4c0ccd8b0685c08072bc5c3e1d705100b3d13099fabb5a91d25675f65738957596d3b514254152d032fadbba36b767f7d78d27eaeba96b4726f63458d99b1b7a70d0e2922140f393f93752141cdbf4f1f190a01041a33c9874ba5817b6c7058204c4e0c1743dddcc8b27a5e74d6a48890189c606612029880ac9e26160624304852534737bebce8e632aa64d0d4b87c97c7b39d8fc1cfd5e3493ecadab61c1b11356171dfd1d3bda19ac4e0e2cec2c6de8a5d69273c1e6e56866a462a5a822e34386285d95b558b9ba09492a284a88c504a3a2844402c368ea683dbe77779e59531cb4d23afb991e9,
0xebcdbbbf67797770686072b42832be37419b555b237d91d7d9e9a3252139a77fb54711352e9ae0a1317eb6dae8bcd0d43a4452565a6a8b1d4fe595cb1c1b27513b43201f198781a52d735389c18f49072f3f033450647884a28a662adec6ca9e8880ac7ab226123e5c586cc0ccd8b04c1614402c1a3375b1ad17095957cfb98296909c9fab7b4b483c18242971610108300c15e7bdc438368e029894a0c8dcdddb45136b5d3d050fe169af5f650b2b0d0e045e74d6a4bace4a4254a88c46d2e60a1e6eaae2a6c2b87c1006ae8692224e76624d85836d6fb79399c5c7b39d97c9c3638dd3d1a9dfe3d5e4ea
]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem tinyOK : batch 8 smallData = true := by decide +kernel
end Sun.Low


namespace Sun.Low.Mid
def q : Subset.Layers := .add 31744440 [36071207586, 116521591428, 29576749197, 237540061360, 63516306980, 50321494402, 68562547911, 258198503607, 32242779243, 83656895337, 35422821550, 65411396019, 89773989525, 26272560033, 24012553221, 11324510775, 93958516960, 82563122835, 57188071575, 36142698636, 36629319744, 59112469872, 40493661453, 96887581635, 8543167296, 28159903260, 50595442128, 371065681476, 50116730400] (.base 193725 811061 [104625, 83670, 109950, 36021, 61000, 47769, 65325, 22587, 54050, 121605, 12884, 10949, 46707, 8469, 10434, 6099, 5494, 122790, 9779, 5530, 8750, 9305, 1380, 38002, 1612])
def bank : List Switch := [⟨11,19,21,23,3321262035000⟩,
⟨72,12,16,8,2656057294800⟩,
⟨27,15,17,7,3490301178000⟩,
⟨24,26,46,74,1143466473240⟩,
⟨59,29,31,25,1936410840000⟩,
⟨36,39,41,71,1516400154360⟩,
⟨18,22,2,20,2073705543000⟩,
⟨82,83,93,61,717011666280⟩,
⟨38,32,34,76,1715786982000⟩,
⟨6,10,14,4,3860282626200⟩,
⟨62,50,58,30,408995364960⟩,
⟨51,54,114,186,347569873560⟩,
⟨53,35,37,5,1482687559080⟩,
⟨199,109,89,91,268843662360⟩,
⟨106,94,104,116,331221486960⟩,
⟨181,171,179,129,193609339560⟩,
⟨150,90,130,86,174403953360⟩,
⟨3,9,13,1,3897899787600⟩,
⟨87,57,63,33,310428878760⟩,
⟨122,78,98,102,175546753200⟩,
⟨79,97,101,119,277763850000⟩,
⟨117,103,107,113,295382014200⟩,
⟨162,118,146,190,43807327200⟩,
⟨67,43,45,65,1206352208880⟩,
⟨137,143,127,73,51172037280⟩,
⟨96,159,216,225,36071207586⟩,
⟨111,85,105,235,116521591428⟩,
⟨123,133,42,167,29576749197⟩,
⟨95,75,81,189,237540061360⟩,
⟨201,207,198,218,63516306980⟩,
⟨144,180,220,172,50321494402⟩,
⟨28,164,140,160,68562547911⟩,
⟨68,84,124,126,258198503607⟩,
⟨92,100,155,145,32242779243⟩,
⟨55,205,40,120,83656895337⟩,
⟨64,183,48,195,35422821550⟩,
⟨70,80,56,232,65411396019⟩,
⟨194,222,66,219,89773989525⟩,
⟨110,210,230,154,26272560033⟩,
⟨44,152,108,142,24012553221⟩,
⟨184,196,168,212,11324510775⟩,
⟨69,231,174,177,93958516960⟩,
⟨206,178,202,227,82563122835⟩,
⟨135,173,121,139,57188071575⟩,
⟨148,156,99,224,36142698636⟩,
⟨47,203,217,49,36629319744⟩,
⟨176,149,166,226,59112469872⟩,
⟨132,60,115,200,40493661453⟩,
⟨112,131,163,125,96887581635⟩,
⟨161,213,147,228,8543167296⟩,
⟨128,138,236,214,28159903260⟩,
⟨175,215,165,185,50595442128⟩,
⟨188,197,187,193,371065681476⟩,
⟨169,209,223,233,50116730400⟩]
def pool : List ℕ := [52,77,88,134,136,141,151,153,157,158,170,182,191,192,204,208,211,221,229,234]
def startPath : P := [(221,221),(211,211),(169,233),(208,208),(184,212),(229,229),(77,77),(157,157),(123,167),(175,185),(199,91),(96,225),(234,234),(206,227),(191,191),(194,219),(117,113),(153,153),(141,141),(51,186),(204,204),(176,226),(192,192),(132,200),(151,151),(201,218),(162,190),(110,154),(182,182),(158,158),(148,224),(112,125),(181,129),(87,33),(111,235),(170,170),(150,86),(122,102),(69,177),(135,139),(161,228),(188,193),(67,65),(95,189),(134,134),(136,136),(144,172),(128,214),(106,116),(82,61),(44,142),(38,76),(64,195),(3,1),(79,119),(137,73),(53,5),(59,25),(70,232),(11,23),(55,120),(88,88),(92,145),(47,49),(28,160),(27,7),(18,20),(52,52),(68,126),(24,74),(62,30),(72,8),(6,4),(36,71)]
def script : List ℕ := (List.flatMap (digits (2^36) 64) [
0x6d03d03a05f03501b08604302107c02200607503b03507e07c01c07805405207004d03a06605202707406f01207d06502207804a03e06505102504702500c06703001e04104002a06a05a04c07705303206b03701806703c03b06805003c01f01d01b07206d06106601400905d05104505a04403b05801c01005c04100904b04103505404f00f04d03e03806804701504702701f04d01901003d03c02a05703b01405004b04600e00600504d04402505202900b05901a01105e03c01904701300905704e02604303901502001b00804904102903800e00302e02001702d02500205603f03e03101100f03b02601801800600503a01601104904204002d02702204603102a04d04101a03803402802e00900804401300604203b027027020010,
0x9703801b09304d03209c06305b09e02500f0bf0270150a60a002408b02401f09e07c02209808a01e0b608603509605903606004303d0b80a408608303e0220b207d01703b02201d07907706c0790590360a40650100ac09b0120aa0920140b009c0250a806e01805a05700e09006502d08908200d06705603508701f00a09d0430110a606502908106c06b0980740540a708905309c09a04a09507503c09e07a02f07a07506207707206307c07b04a08504c01a04d03501004c04900507d06005609001900e09b04d03308c01b01607505501408808606605304301008005702e07b06c06b06105603d07206604908d07e06408c07506f08802900d06c05e05804a02000407907402a04d03903507f07c05606204102707205f04206d06103d] ++ digits (2^36) 55 0xca0c108c0710320180e808907a0d806704c09508b0200e90ba0a009407400e0e004601d0a307b0750c80b608d06303c0300f103901208207e01306102c00506404a0450d70bd05d0de08a0160ee07f0290aa0580250e204503d0d309d05f0b604403b0e80a90150c10c00bf0b207605b0d30a60220e20d60c90e106e03a0c40a10430ac09d0210da06904a0c805c03a0cd0a50430ac02a0070cd0870460b708b02f0930330240b902801c0d20a906f06b0550110d007105906705201d03f0260170b20780380af0a50470790540370b209700108f02900e07203602d0b509a03608203a01608e0220090b506f0080bd0a60530b8032016)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
theorem ok : beginTest 236 105594705216000 13959933310444 q bank pool startPath script = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem cover (n : ℕ) (h : 236 ≤ n) (h' : n ≤ 419) : Good n := by
  have hs : 236 + script.length = 419 := by decide +kernel
  exact begin_spec _ _ _ _ _ _ _ _ ok n h (hs.symm ▸ h')

end Sun.Low.Mid


namespace Sun.Low.Hi
def q : Subset.Layers := .add 31 [213191273021328, 457452469200636, 926639339125500, 250411754631870, 585655228273500, 507223442091600] (.add 29 [2222862410664, 31832092363400, 20041038435600, 637820525232, 3680988615900, 2906094272900] (.add 23 [162848485800, 159480983025, 1384840374372, 21781312560, 140769023976] (.add 31744440 [40597809543, 9540436288, 13668009060, 12418487586, 18355861195, 12074998195, 186945367397, 23752134711, 12330147159, 2703764608, 17722327945, 21480725024, 38162721267, 38688478144, 79442668268, 9081681147, 7904330361, 22104477747, 1405580121, 12495788000, 103600877600, 61545083841, 17737043888, 12158405225, 56014531136, 6075306099, 9953696925, 18458396856, 40348430192, 26099159360] (.base 193725 811061 [104625, 83670, 109950, 36021, 61000, 47769, 65325, 22587, 54050, 121605, 12884, 10949, 46707, 8469, 10434, 6099, 5494, 122790, 9779, 5530, 8750, 9305, 1380, 38002, 1612]))))
def bank : List Switch := [⟨11,19,21,23,68673735097695000⟩,
⟨72,12,16,8,54919296684579600⟩,
⟨27,15,17,7,72168957457506000⟩,
⟨24,26,46,74,23643456267183480⟩,
⟨59,29,31,25,40039166938680000⟩,
⟨36,39,41,71,31354605991701720⟩,
⟨18,22,2,20,42878009512611000⟩,
⟨82,83,93,61,14825650223671560⟩,
⟨38,32,34,76,35477327426814000⟩,
⟨6,10,14,4,79819063861937400⟩,
⟨62,50,58,30,8456797161277920⟩,
⟨51,54,114,186,7186702275600120⟩,
⟨53,35,37,5,30657530659097160⟩,
⟨199,109,89,91,5558880406617720⟩,
⟨106,94,104,116,6848666685871920⟩,
⟨181,171,179,129,4003260314082120⟩,
⟨150,90,130,86,3606150543624720⟩,
⟨3,9,13,1,80596873908205200⟩,
⟨87,57,63,33,6418737926120520⟩,
⟨122,78,98,102,3629780215916400⟩,
⟨79,97,101,119,5743323126450000⟩,
⟨117,103,107,113,6107613907613400⟩,
⟨162,118,146,190,905804104514400⟩,
⟨67,43,45,65,24943744623011760⟩,
⟨137,143,127,73,1058084214838560⟩,
⟨120,420,108,284,839440907920611⟩,
⟨99,135,405,355,197267601126976⟩,
⟨308,342,252,318,282613423333620⟩,
⟨192,159,216,225,256777067815722⟩,
⟨140,180,276,144,379544141929015⟩,
⟨111,195,375,393,249674737678015⟩,
⟨115,141,145,345,3865469361667769⟩,
⟨212,256,332,244,491122889419347⟩,
⟨40,352,376,124,254950452806643⟩,
⟨234,414,336,378,55905740799616⟩,
⟨270,300,324,380,366444574918765⟩,
⟨261,363,387,397,444156951321248⟩,
⟨230,280,290,350,789090587637759⟩,
⟨174,60,96,390,799961662583488⟩,
⟨348,128,138,362,1642636051777436⟩,
⟨134,170,100,220,187781921076519⟩,
⟨92,194,356,394,163437838874397⟩,
⟨373,377,407,391,457054286374719⟩,
⟨226,294,154,346,29063180161917⟩,
⟨131,243,175,189,258375408476000⟩,
⟨228,258,262,232,2142155346135200⟩,
⟨95,161,70,151,1272567698580357⟩,
⟨49,105,201,285,366748856472176⟩,
⟨292,412,268,317,251399344837325⟩,
⟨153,315,147,385,1158212460299072⟩,
⟨257,282,218,358,125619104209023⟩,
⟨136,168,84,372,205812591318225⟩,
⟨187,47,149,203,381664271791512⟩,
⟨235,240,165,321,834284491079984⟩,
⟨219,249,351,237,539652318086720⟩,
⟨236,316,44,260,146400788734200⟩,
⟨88,388,164,188,143373403739475⟩,
⟨42,156,167,281,1244971496560428⟩,
⟨193,382,239,359,19581399991440⟩,
⟨233,415,365,383,126551352554424⟩,
⟨215,265,85,410,68908734730584⟩,
⟨64,81,183,297,986794863265400⟩,
⟨271,279,329,367,621272191503600⟩,
⟨55,185,395,305,19772436282192⟩,
⟨241,386,139,286,114110647092900⟩,
⟨75,411,273,303,90088922459900⟩,
⟨110,200,310,340,213191273021328⟩,
⟨202,278,298,322,457452469200636⟩,
⟨158,166,242,366,926639339125500⟩,
⟨238,370,210,312,250411754631870⟩,
⟨289,251,269,307,585655228273500⟩,
⟨311,371,301,343,507223442091600⟩]
def pool : List ℕ := [28,48,52,56,66,68,69,77,80,112,121,123,125,126,132,133,142,148,152,155,157,160,163,169,172,173,176,177,178,182,184,191,196,197,198,204,205,206,207,208,209,211,213,214,217,221,222,223,224,227,229,231,245,246,247,248,250,253,254,255,259,263,264,266,267,272,274,275,277,283,287,288,291,293,295,296,299,302,304,306,309,313,314,319,320,323,325,326,327,328,330,331,333,334,335,337,338,339,341,344,347,349,353,354,357,360,361,364,368,369,374,379,381,384,389,392,396,398,399,400,401,402,403,404,406,408,409,413,416,417,418,419]
def startPath : P := [(418,418),(364,364),(396,396),(416,416),(368,368),(361,361),(374,374),(409,409),(319,319),(221,221),(275,275),(247,247),(253,253),(323,323),(325,325),(357,357),(403,403),(413,413),(341,341),(373,391),(392,392),(408,408),(348,362),(379,379),(419,419),(406,406),(400,400),(110,340),(304,304),(389,389),(311,343),(401,401),(404,404),(261,397),(299,299),(271,367),(398,398),(92,394),(233,383),(399,399),(264,264),(384,384),(330,330),(337,337),(209,209),(349,349),(344,344),(338,338),(327,327),(369,369),(153,385),(266,266),(306,306),(331,331),(289,307),(99,355),(320,320),(136,372),(353,353),(417,417),(402,402),(270,380),(334,334),(314,314),(176,176),(169,169),(121,121),(257,358),(326,326),(241,286),(381,381),(360,360),(234,378),(238,312),(288,288),(333,333),(347,347),(193,359),(226,346),(230,350),(354,354),(174,390),(292,317),(313,313),(308,318),(291,291),(215,410),(255,255),(295,295),(272,272),(267,267),(293,293),(55,305),(115,345),(339,339),(231,231),(309,309),(111,393),(335,335),(328,328),(302,302),(296,296),(274,274),(254,254),(250,250),(158,366),(184,184),(224,224),(235,321),(211,211),(207,207),(192,225),(204,204),(236,260),(202,322),(198,198),(182,182),(49,285),(208,208),(206,206),(287,287),(283,283),(217,217),(259,259),(205,205),(263,263),(155,155),(187,203),(197,197),(245,245),(223,223),(125,125),(95,151),(199,91),(277,277),(229,229),(191,191),(133,133),(75,303),(177,177),(219,237),(42,281),(213,213),(246,246),(162,190),(120,284),(222,222),(51,186),(214,214),(227,227),(181,129),(79,119),(157,157),(77,77),(248,248),(228,232),(142,142),(173,173),(117,113),(212,244),(196,196),(178,178),(163,163),(131,189),(134,220),(152,152),(112,112),(64,297),(123,123),(132,132),(172,172),(88,188),(137,73),(87,33),(67,65),(3,1),(69,69),(11,23),(27,7),(59,25),(53,5),(82,61),(126,126),(66,66),(150,86),(122,102),(38,76),(140,144),(160,160),(106,116),(36,71),(62,30),(24,74),(80,80),(18,20),(6,4),(40,124),(56,56),(28,28),(68,68),(48,48),(72,8),(148,148),(52,52)]
def script : List ℕ := (List.flatMap (digits (2^36) 64) [
0x10a09c0640a809401a0e70c301309e09c0570d30a20340d10b801008c0540180ba07705f07e07002a0d70ae03b0eb07902b0a006b0110fd0f809d0cc0a50530c30a006005c0330080ef0d301b05702a0280ec0ca0060f60aa0820360300250dc0db0cd0f30720230aa0a608b0b80290130d10c105d0b30840370a00800010a405d03a0c70b300e0e905a00509308203309907e07507f0560410a305b03e04e0130070c00aa0640b808b02a0a602a00f0ca0510140c401e0110b70510330b108907d0c608500b0c80630470b90750500d90a90260c809107c08d03b0260cb0ba0640850770400c50b40a608f0750140ce0ca0770640460260bf09d0090ca0b803a0b609f01407103101e0ae04400c07e0320290a50350030bc0ab09206505102f,
0x1221140e31260a003808707505513610d04412e07e0541110e304110706e0050de0c30b706f05304a13207d00e10e0d40b213704a02b12606c0041110c90561281250d513601b01a0e20a10200a007404e0ea0df0550cc0360350ec0e409b11f0f60110a608f07804700f00e1290f605a0d006600b05401f0121200f20a312e10808810207c0260e60d009f0af0550030cd0340331090d50650fe09306f0f20b20a508d05202f0e50d607b0c503100b1130ea0b20d00b809404603902c1000a904b0f50af08511304703807303502d0b00320200bb0a10591100ed0101070d80c210508808106e05504f09807806806905404c0b80ad0250a00090080fc0d303d0ac04a0370c007d05102d01f00d0d602600b10a0e50b30b901e01d0e8084061,
0x15414b10d17b15a0a41070aa08216810406416e15c09d0c509006312d09e03608402000815505c01a1731220ba10f0bf09f15114107914b0f40c016c16b12214b0e305e17a17016a1550ba09e14413e0ea17415f1140e504a0021140de0a711110e0481180d90bb1360ed0ab1330e40a308001c0161630f609e1681370db11306600c1600b304d0f40e20db1360460300d604704116810402f08103c01812b0ed04d15f15300b15b07e03e0b006b00d11010603707003f02315202c0041290bf0a015e06d00d14809c0051030f60bf14d07a01d0e00ad0841040dc08f12705603f0ad03901115006c05d12b0f506814e09101b0eb0bc06a13509308514c14306511609b03a0d40cb0570f10de0980d709106d0bc0b00980e80bc0550db0c802f,
0x19d10f05e1b311107519d18d1500d408d08c19314b1081930a108b18c13005210b10106a1b61370cf15610603b1521450b915613d01710a0cd0b618e11d02009d07f0361b70de09f19717c15a1390f10631ac0a405c0f807206311706000516a10a0341720c106e1a018a00618e1710eb1531010231a80d60d20ae03f0041771400c01771590b118515b04917713011f03703400e1a511a0560ef0d304716109c07b17009206b0aa02200f10406306210f0bf06015212100e16b08f04818c11e11619c18205513b13806310b02800316e0a805b1611290801941900bf11e1180531830e301b19504a00416c0eb09a16215914111006a01c0ed0bb09b17b1360e60fb0d209a17413c0751341320891740cc09c1070b904313c0a5023084070047,
0x1720c00181f51c21651ba14505c18516808318e0880241ae1050e51e91600bf1860f90b819210e03f16b1000911ff1f90b316e13611a15310a0c21460d802c19a16303a1960d201c1de1a502b1e215d15309807f0740bc02b0130f803f02905f02501214e1050ee1c10e50471ab1310bb1630d209b1d41640f01481340c816a0e20550ea0c80881321020710ef0d506b10206c0391d610802b1d908c07c1470d70c015912b01f1c60ee0af1d71b514612f0ea0ae18a0b00a01831720c51db08805d1ab0a10391da16715117a1680ce1d10e70621d209b02a0f90be09d16d0c708b1481140b91390cd08a1661490521451360aa1a01451410cc07c06f18017d0d31aa0c604d1c61b617a19d1870051200f004e1990ad03f1a70db07b1b419c0c7,
0x23f19e13c1d007f0322311ee03c1851310451720d40a71e414101f09408b0061500f005e1de1040301d614d0ea20104702e1be1210c92151eb0aa21112a0720b207402d13b02402016c0d10cf14108a00d20d09208b0ab0950321d919401b0a607f02f16a08606121809a04b0d402001921c0a802a2081c315e21e08f03c11009d02822c1bb0921dd0e10501c40ef06c1d719c13020f1f718a20108b0101e80d40671950af08f1690750172190b00811e912c03e21a0d70c611007006d16d16708b16f1551200fd0bb0082040f009a17712e0451b909b04c1d813a06713f1230b016b0a301a1e01980671e71550e11d41cb09119f1300c22000f10b91a518102d1050ba0b310a05602b1d81461061600ae0521cf1830c916708c05b194119080,
0x2551800be2091170522230890190e50d50051f11460ed2821860ad2251a217f2441180d621a16508f2281f11c920c09c0080f10ab04321815d02b26e0f40a71b40b702e2341ab10521a15c14e1771610b61f01690021e10b905120e13a0062552361b52081f719b18409b0282350a40301b416d09c1180aa0751340a702313a11004b2611920220f00550331f610600923918713e1a213a0b221317f09315b10e05721810b0d423e19a10c1fd1e21081eb10504a2250fb05116a14b01d2391260f01ff18f0a615d14900113512b1021741220841ab06702d1d915907a1c912d0d023514f0112532200021740eb0d618409d08721f11d0e123811c01218109b06e21e17b00f2361ce1642240790701aa1510f01e714c09c1de07a06a0b6039038,
0x1f71a606c2720f20bc1a104000725015814c26d2440fc20117712e2901d108b27c1e00ae2bc0340021e917911d2232061ca2b90b604c1cf14506c2591310c325a24a0372a618416e2081c20172a11d40dd20d1ea0a12ab0a30a019410c08f28c2502472761fe09a2a52731e82671900e029b19204021417f10f1ab0c90bf23a11306f10d0940781ad15309f21918b03620f1ef14729d24f1fd2841f718626507f0482460e40152340dc08019f11910b22d17416c25821a0c722f08a01816d14005e1ea1dd0a519a1610e707c0730281c21020c51bb10a0eb23619c0dc1fd11b0231860b300824d1d212826c1d91c61cc07501914714100f1f81a903c0ba07d01928f1971832211861542641be1931ed09803f27821316421c1d915a2781fe08a,
0x2c521400b2010db01d2492420052c424d1511130fd0f514314213525d1a606e2412150f92870d70ac2da16a0a719e19818f24c0b60ad26a0f405514013511c23d14703529524b1e91f61ef05f2d32b417528019113f19015d03c1fd1990c52c722610d1d31770972e010001925620f1f32661a902729b22210a09305d04e22f1580a81960a40262870f005d2ab1790d21a01710592ad1d00911e21860012be2490f01a31400f629c0e405c2a80b50481271080aa21116f16822519a11e1ce0e40382b62511f826611f0a915613710b27720b14621311b08d23811307f1d11030552671770d42bd16c0da29c1c410b27c27422a0e70730702c314e0fe2cc17d11928b17e0e62cb0f70dd1e00ba01510a0c701e1d60cb0bb25e17104626b1d6014,
0x2a01c702e2ae1e60362cd2ac1922d22b626827208e0171050e109720c1d314f2c21ea08922f1471460e10590581891191092fa0b707827205700f2fc2771a320813810023f1a419527f20007e2c21700862c024b0572d21bb0772ac0d40ac26222e0822e923d08a20b1440582531840d422013a0742ac1800231e91380c32b209007f32b2fa26f3032c91c41a909303e3102e800f2b72401982b928f2121fe1e91033002c11e42d225318c1120880052c814f0a628502800f25521e1552612381f72db28826e3012bb0de19c0c30073092190d212a0c209430c24a0291bd1930732f62450d718e07302919518b1001ef0f80d728725822030d10301730a1740ac29e26a1093002dd2b11ea13c0a31e71c212a27324f1d32e322c1b12ad262138,
0x2351250bc21e09306634e1fa16b0c905803c36a20d20c1a006003031c08c03029125806e17e12b08810e0a20272eb0d30a937831117a36d0d20c12ee08806c34728316934227615f2632381991d413208a1b10ea0cb2c31c40af2c21f81432b719d1702181110232e626f2233531d000831d1ac04b3432cc01d2792540111221070c42311bb0a93091c419e2b529015f25e1100c12021c91341f01ef15b20009207030d2782392c916b03320c0df0db2d313905f2ed2bd0883251810ec1e907004b1b20b406835b3161d323722e11e2e71d21212df2b822b27b15b13326008403129014c1091c602601e3191c217a23a09303b24022a0382501771712b528e07527a0fb03427b2601251ce0a208a30a1f20ca13f0310132b226302b2f729418b,
0x3a528e0093270620413bc33e14236619f03138b0e90a737e2381613a221f15b36d17803635b3462fe2a322e1f32501dc1913a022807935d2ec22d31b2b81dd2c215c15434707a00926107f04a1ce07901939c3022292e120604834b2ce2652de1340ea30705b00231d1ab15a38c2ec2052db2ad2741350e400635a2c70fa25222b0a93621be17c29713500c3451ae0923a413e08931e0da0b739019300937130d19d3a42160eb3272bb02221414201124b0b704f2d31f313130c18c0fd32c3101c51560950412442422362f826e1f034f31617c2a01f813e34329f21326e15405220d1090b73791a60ad27f2460512670b108209f08f08535c2910c735f20c0b825d2090cb19c1960c02e21580b137c0b607d1d017109c1c817911f2781fc1ee,
0x2481ed04b3eb3712391200c209f39726415b36f2a31633ab27a1d73ce2e81853502ee05923921d0283f629512a36827f1090f30d40383f409700625e0bd0522300db0b239c2ca0833c90330272961c90052ea2850ef2c02890b22ed2c90be3ec2c215c3b717c12b18b0d302832a25723e39818114237f17e0322381e012d2c71b71792021ba14131825c09325615f14b3852ad10416006f0173d41951211ff1b11a132c1240ee30625204036d20d0412b111e0be31820f12c3af2e225031b26124b2ba23715535524f1643733672892fa2ed1fd25c1e20e63713022d43d614b0d91ff18716c2c01ed0892561100eb2a82760bb2d21420b822f1c303423d1410b818017610e2ea2550b33ce0ed0b229a0a80811c814a01b36d33f0bf3b1117027,
0x4023d43452460b503240136a13a36035c3193fe0ba00628b0c70692931770d832316b1622f51e408e2a226b16042333e1c73fd3220d83952ed00630c2380ac3e823107e2ef25b1e933726f0fb30f1ad05540c2330760f20de0db18a0b10a52dc2201e13c52870c937d24807c42432e12d34e2950513022920fe21f13808a27f14f0054183f60893fb1a313111b0f40e23e73a52833cd2851491c518b0d33eb0c30144251d01c92b622b1671891820721ed1dc1b74183cb09d3e41470de1ad1230712241c110218a15e12239e2e517e1220bc04b2ec2e71283b72971642e31781603d52ba26331121a06b2cc0830042ac1190d435d33922b4053940862551b30f63c82e706c3b636d0941e013e0721771320dd3d52b00a739316a10529c24604f,
0x4604481912ad1bd0bb29d21c0922bf0e50bf21a1490ac4572d50a836a23a1b437312a0f435b30b2a734e2a900e2b517402e1560d60733ed0cb0783f61cf0db28f0b60363f51b01173fb26517a3302d225b2ab1f61693a410709d3d425d07625806c0173ea3522d933324f2164420d50913d90cb0842eb10f0e543a25102225621105a44a3721074303290a611010f0023150b409e3b92390642001b200145f2ee26b1d21910ff3042fa1cd44c3f936f1eb1430823d925a2012dd21614f2831f007a2061e00293a82d30f13c72cb1fb23412f08d3282020fa43939730840231e25a28101800c4212871fe26013c1133f737d3723691b70b43fd1d60263e536532e3ca13c0c92101fc0183ce37e0833fe2ee1cf38435f25c3ce3cc37e2e02db193,
0x3fc2a50dc2c12bf24945d3a21e04ba15604c47329d11516a1670bc3e43270384a83d11d44c11ed0e63e31d61ab38c2ad0a336319e06141024015749321b04b33e16e0194bb3c508446240505247b37a3673ec16a00218c0ce0b93df2fe2be29923312d4b035f2ac2d51d506e4753d634238f18f04739808b0591fd1d707e48047b27748932c2e742a1c50344893e735c4421de17948a1ef0a629c23a1ef4a23340d74884671864763a00e32fa21001c3c42782233c038407945b0de0db16d0b901b3753462164232a82a028024505d4761e601a22f1160863af3a00414123b809336b2cf1fa33e2e31ea1f01c91c11721500264683ec1374013713353c128c2871c608708546245d2b236618a0c54732aa2661b818916f37f2320462c01b40a5,
0x4dd39a2512a010e0c94171b80aa32c09008d47c46b3ad3f32f71184962f00ea1a70730143c23313302eb0c90ad3e735c1b92501fa14e2651ae07c18d1441034b13750eb4472841b245f3a70f03be2862744954853943392070e14cb28505d33922a1024d24ad2b33472b514c4292d409a4211a512d16013705c41436f30c1d60b908d49539134a4c929621b3562d41c64da4423fc4d149807e2f310805d4c30740354683f21152df13a00643527c0123ec37525024b0da0434de3dd0a44242fc16f3f33ba34c3cd3762703fd2d50fe4574280ac2c22c002e3a02651564933770b72c222b0a035d2f621b49342f14414e0fe0f24114041154403e621f46717d0662301e905c4343230de34f1790a93a61ef1913e82f829e3f020e0943f11f11ef,
0x4da12103b4af40e34a3d922221e2c420619f4764593524bc32205f38328d1512fd2c123e4cd1950fc40e16d0d544032b32a4b91a605013a0f00544f725812553c4a83834f04b01c94e22ff1774571840964fd4252f217c1700d54dc2b90dd51743a0d04492011c729126a26931317810145f4303da4a543d0a32951d619e50f4931213f811401443437011922d1711004382e900e36623e0bb4653a80f64ea22b1e83f43ba3435013be01738f31723334329b1202f217408c4dc3961073242101a03fc1dd03650d1f11d23ba3530b74fe3062854e84c12544f329604d15609a0323d53af15e4f238210e46c18712324421d1d833628a2274b53e12ba39f1790d74212fd1ae24916813c33f15c10a4d741434d43b3c02621ae1311163a83a7371,
0x4ef41830351e4f025b44608b03537d3192194732f222c3881c80b44061670cf2dd27d23753e4db20633e31b0923673042c72b619405b50419d16e5511d912f3d83c62203f63d10344f123e19b2b21b30fe2241d60d847e1801173681ca1c82040f301456222b1d01a01410854b93e91a54a330113144c0af0344561350da38f2fc29f4961030c64b93b503845530e2a23e23961f04b148b24347032705841d1d900b3f731f2645464ef23a4e12b208e51449a3cc2552412285394443c23fe24b0d353245e0d75184631693480af0655333bd0a32e206e0134543ed2a653b3f538650d21d0a21ef16901827525f0671dc1a118c3621c10555171f60363b934c0f944a3ff29540c3a92d62e320e0fa4303742922ca22308e48643022553a25b1aa,
0x5c44e815d5a631d1a01630c00a050748834e5c14e631b4ce44501c4622f10024cf49e3793a23372862f228913542029610536f3061c95691810ec4512300ae51d32e06358e5405164f54d40ec5094eb1be4c048d2854793f20394aa3cc20b4bf2ca0793621650a84e84372be3610a107b49937616c4bb2a712350938d2cf4d43b91964402961fc4db3f41e559f21916d4cb3c10c95a258f0204fe39f11736d3260e656234002a4de28909d57c11503955f21c0914ff3580fa34c1fb14155f4e34bd3a50f00124f749b3b253a3b914147544b11a3701490310f70690423b439d20144040e2e43f33e602d5094a731e3d924d13a24e1ee14742214605945a36a2874ef4892f338c1ff0944cb4652ba49a3180f336422a2254df49f2bf34b10601d,
0x60035e1e34e534724d08f03403144a41211a4d13b335553a4c219848c38604f58f46509252c4fc0a01810610065f52cd27f5d121f1f230c2960c55be17216c3cb2e62ad4fd39b3765aa2af24e5bb56f1205773d41eb4d643424540727b00943425d0ff4423c92852130dd0b03472732424fa2c20df49313e04644341c1db5504402c22f925701325f02400a26307d06d1c81090253ca1cb0a45414d04024984833a85002eb0304293d704f56a2ab1a751c5032e357a43136850f06a04e5172d60fe54250a0f85c126902d58354c3f420818609448d47c2355c81571364543542af5d616b0d84a536d19e5a828a0ea57731230f58835514a20817c15b5a050223d2941d616c11506903b57b5725105cb56d3fa5024b235244b2c021c5aa1a30e7,
0x42b1b407656634317a5cd33a1263c212d02244b15708b23f0ba02354b3040946415514e554807a07461e3d332360a56a27a3de3c331a4b522c0686331dc0555a357652935126314c2c82c223f56e1b014e3a234815f5d45a94b64ba2bb2b93ea3e736a58a2f22494890d80325cf5144555ae59713d3df39220858b4902ba5aa59e2f45f03870774bc3ec2f05654e84824931190672091aa06b47e21e11e2e120805f4ee4231533fa22c0d357e56f4a32ae1b10da3bc3931495cc2fb12025f1d011251211005c5f34b219b4dc48f14353e4513985424aa0924a526521c46e19305b5a94543042f528c04944905a02c51e2d717354b1740b950121400946610401352d12c00a3b92ec2da4040cb00851b18e12a4882260555b15ab5121ae056007,
0x5cf5372a96306173e76425a03436175e825032c2420ac22006a05461e53208d5803ec14953d44535960c5cd46a65f58c4fc56d55f3ff5cb1d70084692eb16b6144832dc4462c02822c42b108362b2db2134743692f42b121604b64551502747c31a1da4941f403957a09200e3a524f1dc2a12501b55172b71444572d10134f329b25e1ac0450403111fd1495fe31f15355836115d42f32529365048827252846912d3f21e10ea36313103456e1370d055f3480ff54c30c23c6425e633659649a0ef4de25c0303962171db45e45c16b4ef36425142e1340996524b44a207e05f0184ac30220b5b24db47c51c3fb06247943526035d1d118e46541e2f35174e920a5e43fe0ab23f14003a56355d1042790c60915e612e0bc6403532a440d3d824f,
0x55725f11e6bf5001902191cb18554046929a49e48700f6554f21bb3471390554de26e1813a333a31f53a2062024a221d21c3fc36232b64836f15865348a20b6244271bf6b849f2e363a41a28868459d3853532d30ec4e94700864f92cb2235074bb0cf2731e311d5ec36f0e34d943e05b42f15402b2b52601083d43b60d055b16910b1e01aa1555535172ff3be2f52914073d12371f41c60ca5d113e0db68e4e03a74b719c00f5cd52c22166e4bb0485fb44d0545ba3d51e023600f0096623380a467657245c67f4fd36e4773d71525044d90bd54c4053f666138236a3b41420845e726313a5a934220054d42f2094963892e946d44f21261332d1de61452f16d65019d0f738c13f13868547c3f054b15f05f53d50537f5fc2f72a746a31706e,
0x6483591846400b20476ec21d15966751826850345d1e52160f30951f70f404a54a51d5185894ef00462755c18062a5a04df66046b09c4ad21a0635cf53e3c92be21516e62328523660a3021603e82e823f4fd47542855a4b52e465036330f6a941137e28f2422333352651595bf1591173212671554db46831462d5620665b153f36c48539b00b66662f1a16072e31c452945b0866e25f81d269968026661640922f50049c2c66d36cc19c3c03632366bf56508c28a17b11b5c94602716832390da44e41a36e3c62370b65e93132555b74cc0504d538b2325fd1a81105365024f25b936f2c06275de52660a4823913873782c45f74f04716145e02595f71850c75342c904d5e538908c5311f70a44b243c02a48d41122d5df51e0614e92c1044,
0x2441f51e72db1e91b457f24414d2ef1410c657d2602036cb2470504ca3fd04271767f4706571d206c3641cb0de6014802c35c156437969d18302164639807d4fa48314a11008e07046a3040205692f30ba5371cb1c042b41b3406e057c1b940434219a5ec42328f62d2e00c14963f61844e315b10044836c2ea6b140e39d61b5fc2c73c10cf0aa6553ba0c15d34dc0cd57e2030f764e5f11105f74662f24cb47428467534700571261a5d929c2220a65a251d47161152c5073842aa2876b86893303e21530965d710502961d6044164462d721a4ae4a63446dc58e2ad6084e003d65a4684344953af15c7013720664232251a663b5cd14a5f533b11c4aa25e08c5c30850756285fb39655b42f31d5823242e76f36ca16567162409a6a64493be,
0x61f47e4467083872de4df4ab3ac65563b0bf5154412627542521397435e638240135b18d73c5a21cd75063d39d5db2be0b964e4ab2df4bb49e28271c41c3d44f736708265e5731a05dd54e52747e26616f55c3381b066f22308148a21117757111204a5ad53c4eb4702211e243b0a40934190f50ec69c4f613a6644cc34f70f63a6127494a21785cf4e644d4f52e005e68234107133e22c0e66c424816b3bb39e2515ea5b920e68d1e300e31427424628419717b6a065204a30312204f6a52e716250f4bc17756e14702352f18516273b0aa06f4f134d12973414e0946dd52a0ef72370b18771765c37e6f83832fc6c633a31e30507a07667035229967436b19d71d2d414356d15407e67c6761327173ed2ef34830e1f753822903872c44b3a6,
0x6763f237138c2e601c7735750037523e50956183c71ce5194b83d467f3b224f58a26b1264cb3681732750900396b53282597882f323f7b679d39e77974d3267a623c0045f447a1346cd38429f46e3a018f7b673b4ae5751ff19765a4381225bc3fd37464943f24757441c4163112ba16f7672ae10d6320bf0927586bc67135526f00660a4191023c427800177974b1d95da1141094794561317643460e96de30a1522fc13b0ab71d64961a72962e3e255b0ff06064e18e13078f66f5ec44f0c703e7726561d174171e7182aa28f0b86ad3c43be4dd30c23a6053c01946f94b50fa56d3ea02363d2170b75753810656ce5b30df6835ee3ad6095bd4a15e748738a44924708877a1e219f5803bb06d47e2210976cf6942b53522351e24d134e010,
0x70269164850b5084982bf2191c97230f60285084240836a964b47f46803202143d3122d04083cc2296cd4cc3ac6b357b5247f062e5737fb7274be3952a304f3d42e11815630e304d67c4a037675e5534c766d5e92fe47526503d7124d919569a54b46123c0f107b38216100d48d30809267b52d2b65ee0cd01c61e5fa4ae6a628c1c531229a16f17d0ce07b7b46bc2d545f36231147c43f40b45d3ca1805102cf25972068350519c1650327bc7846c562936831f7c37ab2c47dd6a23815b955e3ec6bc2a023c2830cf04875b38a32e79d0b805f4db46c3d375e48520657b3c606655c4040446b961b2e378c75d47469e51d15268643e11054426a1d465b3f412f72836f0ca5e53aa2554023ea1dc78e7046844b331807f5be542383141105011,
0x83932c2b66164ce18c4f933712660759d2067574b028a5dd5782177586c11ed3dc29b0196973ff39b7096510225753663395a057c3a672c1b217866f66124a56c4231df7fb1bc0a971b5d53026cb3170665e133f3145613b639b5874820883db3cb0f077059d48c60f5f532c7b93b51bf7556c24cb4352631a235d17d03820f20a1bb77062d46781d63f2ff46824916666b2430b158942f0fe6945c906e62f3883314a83ee02761c37d28d63e49f2055a61310ec5b24760fe6b658307d7c174f6c17146e509a62460e37e7845a03be7c31d214a67b51c4118025a34a747b21001e3742f31097eb6435466ea6ab30e5512221cc6ae4f32f96544440637f77d80ad75d6a223c7b870e5c37d435d1247b669156f6073e71884384090b45cd51a50b,
0x5150f40407e55811417722c806e43223706441d40631e7d636b30f80b4d01bb5c930119778a65a03f81b41440362e30c01271312c03384c75d2d07fe56a3294912c91923cd3000336e41b304180e5942832ff08b05a44726723527f21a1745ff5b34977f06254cd1550a607b58c26917e31d2b407a7124e53de61522b1e833a15f07e76e76063a20312f0526c948944686545d3834d04a52137f341c32448c09a02a69b5e83184c82ff2317ff78558d41e1b80441f401000c62312804d2d72561854ae2fb00b1b90db01d3352ac07c67d5a44315d04b91c83b633d02357c53b4968516893c76a64241c48417c870c3440bc0363e223e23a4cc32c2e35714900c86d208105d71b6493447bd67419066c24b1df6543cc2507c74c53d77ee4361ab,
0x6990510055af2b71486e33d103584f33b07683b7ec16466661c3ba2ac09803481e7aa6905ad5282ca6542f80276822390475cd4c324218f1221200ca0b90886392e60a842922605b6a554b25d71d57b4818286d91cc5be4521fb7912c01af6c96c869967c6033b56503b33377663192ee44f1e60b14944550356ed0f20c372c60236763d4b618b83766630158e5330224dc1b407484e8046e64a822e0c855919d0e55522d51647a722306653925c03657b55428a81a6fd68e7c52e42737054820734972702646282e105244043a2155051831215fa4980518705c40a47fc46418075e39c03a69856b1f677a72f45e72a3cb1f386f82b53c6df4f624352d1880d917d1040505af3421d64673eb3d886f6b968f7992fa15e7a70fe08143a37d1c9,
0x84712f0cf68e5910bb9078ad5997817722d77e91ea1aa69a2691d88e746114e4bf19d1337d36865d653b4ab0d67dd4d52155223bb26a8b643c35c45c2071515c82200d865a5d35755ce1a307c4993132a562b44329129a1d717a3953711bb71958b06446e37a18559d20f05e83f7742286ed5d31d96af6010ae7611b70b13cb1781693a20c308b67920e15e85b66739483c47514b6853fa11033f30f2588417e929583061861786c5745738247e467382577d3e07ea5262ea18417d0257837280e15ab4b42e763660c31e7875ba3bf56b47c23a73134d34c65657519e53d43200f5a051e3bb5c14b30ad60956e39570930a2ea64753e3037346330354fe3ae2d37837046293c53901034f03801cb5d631725f7ac6a11d171e3b40f77e539326d,
0x7ec3ff3bf6e96e843994414308189d3ed1153822ce0257e51c508872c2ee0a09146430b476a30b23193792670889979559173f2120823390fe02986c3f12e68bd2ee0838da2d01be5ca2781f56eb6e919f6875d83179108a00c450230202470d5eb2aa26c15712a6ed3af2e193268460c7851d40128ef2511925a23c516670e5c304d51d0f90f185f3d715f7166640308e26522d58288026d95a836a19890d14a0a659d3e10704bd28908a74f50b0138365570937d91590447b96740268607cf6d055328006788c36c24c80459c2217434031e85fa47c01671b2dc10589c5521e27d876c43563e31421885b1e61cb6be66f34789f3b52a42f62240313a33650fe8ff5533136e035913e8705aa04e6064624166814413ec7b22b82457883cb0e4,
0x9007003045e42e60fc9480ff00a9001a70bf8dd8115bc57e4ed4075d63c528626d26006568561639161d46f3736e13810056862b41428dc4490b58107b53cc5b543f42b8ab1930d960b2b711c8b17d26a245343b43a87362a25d7bd58c35b96e6ea2ca41436a34766b4122408364e50aa4583f72fc74470421f8fb8421334ac4521106d95c64a571b5660429257426474843eb2359477613c99337056388f08207357fa3e235d87a75373f4cc4c42d03f93260a15fa4250788951090117633591615a451f23851d39b3217966a54b38b568b4877606334277716e924759834930574372640c5ac36122789a7766ed6a437d3178fc88b4cb7375ab08d5103e92a86530eb0864323300213e63530b844930b2f572a6224357e170d6f86005cc431,
0x9455c64bc7ca6ae3808c03571d89a661548798f9493264601191189826531828a86c35d865252c2cd7db2a90aa7b953c2568ce16410568452f46950748d4389a66f926994c5e61f27a14f93ed6e16d011e7c23621e783275b07759556a32f8a483603974f2780ae90259925c6e553149d4dd40018682368c07f8803f20f06624be0065385281288d675037193c4be10c76e50c09376366224c60d4ad2559865d20d587784408f8ec67f5037d435409094c7fd26a5c734e0e38647965d57195482ac5f652144868e5d550f5ea5a63d29127d002e5f546d0d296992756c7944b01d58e55a20928327e073f6d63493057b23c238a95787023694902501f8c187d4d589e51701e93d7eb32288e4ca1088e74dd23a59556b19c77a6b73296e65774bb,
0x4951c10a18ec8dc17473a4240867313c911f76a4e945c5ab48f4177933ad3577ba26c1cb7df34c0fc99368c07e9ca8ae6198c17be2f770644728c83b76276185037801b5da25011d9716f22aa8a67b13d84d70a201a7fb6421848726f135758b26206f43117c0d44d42920369c643d1166a823408079d5730c446b3bf1066094d10c595a7f255698385e1297c474b7319097201f796a7572e856a40b26496f8180e76515bc58c5d14093979508cb1a788e1870048f34c53b375b4262686881d60a290e8f258d9957e86899446d92e16ff5441fb6e16820676e154a47673438a1ea9cf83e1de7a879d1646044f74388e978a63b8f944811b8c455f06868455845d96c6922f094a80d1275df4581c457251f4e085c63d1718951d010287568c51e,
0x8b466709f8b556d0058d25db26f8b670547689c4d50569c090f3537a74a2225a1e72a12a4011f80217386513e76be17315b9a95cf16aa2f4cc00583b36a22f40b3253049a988268588426022c8f757e22e9f560d47551d40029d7a3548198a1492e5cf6df2e612b75f47631791025b15794b5181c89852ed2ad390290259a0a7b31699c35690d42441ab11d8ef53048ca079a073da1f8d567e4c23f62fb40d3a52466b868b6417286332d473b4fd29c9df7b05d084b1e212d67c6721bc6da67231e59d2fa22c8d61841585ec46821e7196a24ff93869a62d9d28ae1b446c37022e8515f91c965e2031a743f23b1b724e0d101360118813565e31a0b682e3db2039426194859ff2cb0679788f44364283e43ab85468533852c2dc00c6b31a20b9,
0x9eb67543d98365213a9c97d82ee5f919b1503302fe252a7d8671db8e83cc267a8076352aa408ed1c69117cf5467f172217f97e8ea47b82665f4708287e67984f23eb15c91383e61ea6da343937016ef0659af7f67777266d85bc65c1c01449f55e65bd9f89901c76e56380359e72821ef5344bf0825781fe14c6d232d1275e424b1fc9349234574a52a41389367e537ca4c7cb4627176b32b09fd04703c96a6f561b8361940e97f34412e058240410a9dd3f401d79152551e85b8394509c266039859c48937e91d7f602e5e936b28f6194ea21c16412506ea0b5450c872d1fd0203621430de8715b055b8207e96c89c450f0c98ef3330264432240d647c2c913586d54b5009f62ae12c4ad1e81e46b16a35ee9458432559799353bb7de0ae075,
0xa2d6af5ed9122790865d435427a6c85bf0db6e450334d95d8c28599563ed11898f8da50caa85d00e890b87972c9ea9b738b6d462d5068af5f449d95d8443bb7c75084f3a868487014b544f2485f85672d51a816a0b799459313e80d5ae548a2321020b7ed7b660c78b4bc0cf8d04e81879706732018536d839f9c994f0b1a2fa12458956889541a8418708c3692c71418b78b58b448042c04153d4d33428372dd2c9a5656a52f6ff4b33d4a3667c1f58e91940cba246e418ca749680687ca6f60038a83cf3188c679450497881a7b597e87286c5cc4263669ad61f1889316313d476b4aa49c6832c812c5254dc1656a96240617446fc1359f656d28e50119402871f3c20e766730201b7443bf24d9948b872e78873b39f73268a37a95e61a175,
0x9a969a20583561060e99a61d3048c18a447da4d71e26460b5f55d57ae54b36986e45d1e672767157cac98913da7a848e47436733809a5ea51b3af5ef5d801450c3ef1449564022104f04dc2745820b20356462731678c62d30ad45832e2218c81a90ac10f05e0185484e24caa522bb21c4744082fc86d6f241f7da3461e580e6a637264a32b2e996257b0667d46e95fb8237b62df6f962b3f8a5d61d5d595d6b75a18c18021fe68a3983315152f22d39bc3fb21a4d42351e48396d745e77c5fb1975bc4510ea9518f166d66f663412a0749f2bdad6a485ca82369c1ac8a648b1bf96b7612a49fe7a36f555453151b68b54a41da498ba44a4f443f1289862c70af6bb2cb1a986e5b310070350a4c88347d37a9a0495b5137e87591d17613df2b5,
0x56321113c7de3c71998fa4b74718d88405003f62230f6b3b6990bab3d5553abad644238555b4190cfa5971d4d79954d8380a939835a65e838d1b274e44a4185034ba3e3a61506284a223990d861a5542a63ae3a72065945930509f791c5beb306aa0f8a197c07328086cb5fa43830f019afa59d20a6104bf40ba2c2a21e743c17812f9b244022e63526410faa06bf2338f021301887071d702935649154af835a11fb041ed1eaaf6a0c93692a5e12f59ed63a4a595e87b16987557a41e8ab5cd30d8cd47536087f70c59e9b43cc1956904ad4763ca30005ba9d0560416123ba18fab2950855b034d315faa93720acaed5c4244a5f3311ef9248e54ff9e79d63fdacc8c370a7c136b2e72f311701796147a24552640209b4112092068ff6c6468,
0x5144db3e7781713697b0dac68f294725c0ad75e5092479689666069246ad5506e162935b83d4fa41fa859352dda634d44d072d1d51339f96534d79b169e3f990c7db3e69217461598a15cd4108c07550d9b1831412d7ae4640c3adca597f79fe6e503b7da40e30aa3672546d5a05473ae5ad2ae26b7b94a00c980f73e249b6b8110f7ad39332e585d5c706f6804d700d9c12341ae4c43f106daa695826586877f37c54747822199660122d82757755a99993b3e865932030dadb6fe6709693101ba9370de0298c278f4c67344d44ac88c2d907c68a5954aa8025c50369986ca19b75358834090572d3308ea8a704d9b986856967622c04466b4a2188a7d50c14ca9a5a800c9987cb4237c01a90c75552312148f35295138513a70385ca5ae397,
0x6bf38810b5ea37e14b85a6544d1afd4f917f9607131b834820b15f86940e054afda0a3766025ce2bd70a6f04df87c4260739241e808eba45174ce78a6202908ca2ce15ca4d51a0877194060f38aa67b5ef90f16b09e67c25d0c39aa0ea06d77348a35fb847341029283df3b17ef7d94d5b3aa74284b8b669605a11284214a8aa879e7b7c7cc32ea355ae2243b937c262b789ae5b2b1b85a2d59338af781aca8bb12478275849a82b5a44dd7d7609078b0563e0166043c5385a2d4c603ba964270a4a7c75755568664643d6d454a5137bc56f204b5043429b9c72f2028a183ca1673140bd0b28077e143b9cb8951f05f24383ba90a4d90cf7d728221d5a350a0c684356f3a6897694449ad89b743965229a27f5e419504c9f36d82da9d541637b,
0xab344a31a9317bc6269bb7b944d69e595014af60d6006aef9056ee86d3192e3acc88c4acb4a39e1ed8361d409d8e069e223bc61b50caba7a7a7d68194123d99784f61ffbc799a0bea524d41d6b7663f4ac70f12a050aec9c846f8485f82efb39b3887852e1d902490c645544b2190a138be055b0e391e5d622f96d4ec22b6d16b132199498a6f8ad887e57e5f92ec163a6c96637f4ff40a3c1a132f913394c3f538fb489587405565064aa90d360346a557256bab4d74316e8122ef0a88af46d222b5d5a64dcbceaab2b474f5da30d93b68d0329c07b537566d5d24158ba63c41a6ea641055a9436c089bb388c10d73b67441bb785544cdb145394255af53e1109a65e25958e93781e57a168e51d7cb32327fb8265d2d22251a418899362d125,
0xad45e5463b7c39d1d01f71090b4c0d93a80e7e2525297aa12941159f849201ac014c335d75c5b53c55c554e2e7a0c4001ec97b7914fdb1aa325cca4940f0b2bef9158dd7595e81cb8c57591807344af456a528c98313151a70b1a707025daa8089977f4a52610aba9965b5f6a464b61f85073b72f3a9d3e62397d868a0eb7e164c0357a45e43078ed486198a0f9a68f27af549506bc23c52cfb5f9e06836da55549db104940e5bc23ce15fb327cb6e4ad58da82db0280d181c017ef3ba8c96193c8bb54e13fd9cf34816c9735a5581bcb72500f8997bb0c356e1ca1388702480f29cd9be7978771b012e8c159e03b95660f04fbdf2a617ca5966532981838700c71b6a6426a4c99c14e53952d4f9b7db4f4cf96f8885b86f232f02d96d79d1dc,
0xbc961412a14a13106e90b2f41048af837677bd79fd14e99f5ce1c6c61b938eb8603482ff98737d0cf3290d20087267060cd91e6983c0a4f844431b0b90165ea9e8b7049b5ba0446789968335658a3a22b1a166c95d391758953e82479424526b2190b3c1bbe58183963930cf7bb341109aed29408ea538457bd50318c036a3d99104548a09107c8f438e00381377671093a8d430e51f07f0539114620f18725551e58e75572d3c21bd896575750f1feb178b55d2a025f50521800b7065ac7abe8ed35634b31182241719dc5b83d221bc4a19615a100bf02ec474201e77155fe5da8f31b9013a6b650102b3c1151068c650011daea2c605ead9899521adca705d382a6292ed41421a0886e16e017865119f142a776022d0bdfb2a49abe5303212,
0xc9ebaf0e1abb83362895580424d9668017e2acf65562c92d2612578c782954b6a65e532060046c2b2a4c61a0d04aa4a21c68014f72e14db26c259a8d32f23d71169f485b1618f02ea624212bb9c08fd3f6902572571b02b01854bf82b513b8f88bb1539f570f616be29a5530bfd885672c4a53a1f0c555084cf95b898115c4c60a46728b13211cbf2be603c4703eb35eb4799c3c4c04bd18b2c3a5654c83853812ca65362008865552319236926623dc6d54d027a2a68a115a449e076a9027626b990d2b6040bc22071f6a1f89d131a5156c15baf33ac174bc5792076c3c5b64279b33cb00466d66a57fb9c71311b81d3a418a9397b04377fb54e1918ac6454ff7d16ff46cb85a4913075b37e2dba2ba045a9bd56ec45aa233e6076b074b41a9,
0x82c70648ba855ab09c9e16e3303c292891b8c2ca711b761237c248c7abd6200b47b2751960c60206a8f24f42308d64d813eb308db60a58030a1b26155f9075c6ebd9bd88fb8b95e161852223cc32b4f268cecc8141cc1d5ca555b2c94e2c59bb5eb3f58e150a4e4caa97069cc98827485c8d4cc243c31333332c4379c0e7c78b7942e70727000b9c57850bccdab59180b294f602688850a2a4b9944e3629388281c76463e5311ad368b1f0c6b7270046ff38f109c6f90027a7694862b87a62eb24062451311909f067013af65391dcbd47f9555b0a5f63135bd0fd066be18e989bc389ca59b86b6f03e2befa3705641535328042931608598a660408a8151a02cc87a82419bf7aa01d47526e25f496c8bf80797d2c704596c5d01e888d80b62b,
0xb548722b3a4c9432dec76659305a0e9a958690873d44fd26996729bfeabf572b6d92a8e6c959eb1fba909250a38e842817ca6a9ef3a5772345169bd586b33bb70b0338587f2030b8b5db4e37334a29910ca780bf004bd249c0cf7b331c10d99f7f5221b9864c2e7b5282a01c9e78f2164cc4b9d227b5fb0e6f76f66d04bbb4ead1853ac28a34e96af48c0fcd199615428537745c6a2f7e415fce92a02109976b601b7b9733172b4c3f5361b997f95f5aee89e271a9a533397c38a0c636a956135a2cdacc5a8faff4e311f9df78364c9828d45f286a395039c49c4802e7683212184af20303bb755a1401a5ca1421b9eb4e403652a3c828f80150815783a65d364af57b615585f7a962a9e04b70bac5a9f43fe90a39e14ec249d684ab1a7c8059,
0xaf67900938576af5a4c5f1b50c1b3182072dcc2c3b879d39ce5bc87b027125fab81680659cd8d369099281676ea7c7ed2a1a6c4cb091d4fc733799cc5ba442b599bf716c9d8644d38ac6a926cacc7eb250aac87321bce7c6e3ed85d51708ab278644bdbcabb435ac63a292e281854914b18f181079ad73f8057bb7ab653cb4530920cbcd3f52834a72ef215b48668096b243a423eb966f7439b109803aab0572226fb5f9f50f6d077e76d8b4e824024acf984795b393d606d4b548443292356b2122f10dc02c8ec6ca3fcb787f879890670d184ccc8d647e7631610efa3e47e306a512211eb7713cf3808d45aa065c9f9b599c93d67d1407a44e30bec39b0e2f28c139b25ec14b699fd9a34dd19fd4858f540c3ea16081372347004a2d95e64e,
0x50f2c829e93b86901bc4666157849e49a25e75435d1a66a5472470abc8e121aa6805e05196d7646a7d4e947041cfa9b30e7cc05604a6aba75543d94b7ef4c38c61b7125781780150d3f9ac2f58eb6a239c74f4fd16abea8cd115d84992206d99d5e582b7ca273839a088e0775e749f26990f5fd41968e25616c7f15af2efce29f6244c02a23487ca28855244312bf18e40933a1989d198d4f3d3cc516b1c8b8f57d38702cd07990023518eb769988eaa655434f4cd37db197c9ea3f776b873b701fb618cc821b8536701e9c830a13c7021db033d0790135b7e67a874db2b9a408391637930cafb7365f188b740586b87a680aab843f91869f5521160a378b01d376c6a71f2aad8e80f2b8f8aa12fad783152590487b55ec17b887e434233824a,
0xdad94093fb2a7e94eb4fb4c712ec01ba16eccefbe14abd41a78060c78b1e358d8997c04d9201ee1d092f6a730ed9ab7480c73631f10fd621930d052939937cc9f7014135c849e244c092b106fc3a26f04cd0bcc44d7b65b1f558c7116e00967a61b211c553fe0c6b3264c4d555743531cba9b21145be14671d3a074640fa3e22e5088dca61e41f50a3861f7bbc7f74cc6c053c4ab9142870b08a584c49b90c67d01cd0b85f2e8d3a8ed5d6b1d6f3574ced7164fd63a55b0eda577a726ec81aa4a4fd47ab74f279f5e9191ab14a22558a669f233bf7a2721077b3a934aa2d5dc2416632211066925b3214dadcc949284b7a552dd74b32679d0bc131555504262a77486eb3376d546a444d7fc3557da737ef5e1aab416175dc94bc0ffae474e3eb,
0xe48e2e1c262647301461633018ed92580159c5fb5f70a8a381605bb1694333870e21c2109d641a312b6f7fe23bd4ec209c2dfb60410bb32b305f73600cc099b7594e66d3d70a6065c2d88001396f6fd6359b8508144bc34d83c2e05d048574ec479275e0f307012b667dd30597f17a0c27fa709151d2d65b3e2e1d69629537218803b80842f292b867674f0c4739f2b4d81ba9383b845bc217ab3a4e4c1dd807a017e07a220f58a259622bcbe831195de66bb2b4b4f229112b6fb470c5a598f72d2a5797e6a7c3dc2c2f7af6a8a6ccae8a5b042ad29620c0d117fd4509a29143a9c3fad13fd78651d46cb476af576a2f9ae34a93b83d1eee108fe2b69e76545cd83f25e244bdb53e15cb5c6a907e5770e504864b304203b58907856b662301df,
0xe2188b410c36906690db6cd09699c26c5457db7cc41d76801ef032c078c43b7e675b65ad88875406fc62c4253dd1f531314bc256004849415e064db236503c92d611134b605b72708db6116037a13fc23cdbfac28607076743346041e60d5a2349746d78c3b4062ba485b169ad43c805cd60c189956cf31c28abdf8bb61d9ca7500436a55e347de478614adbd9bd14fcc6ec3772ad5f199132cee7830ed7186e33fac62a199a80f709a060621413005bc523a209e23d31207bd75f91a7b9da0c876dd2aa319cabc95c5c77e77563bda714ed4b4b27a8c8296a453b4f398e13901083632a19da77273143af56cf2c7d77cdc9959138b63bcc1dafe348de3c53ace75e199149cd4aa7582bcba447a6ca180b38fe35c86bcdc31a905e1db06a2329,
0xaf483e3f1e15b755be6943c20949f07600b281a72012eea4e407a1d76cf6b70af9a904e270f2a617cb707763b82572291b6ca07dc5038095e02e0ba84c904e6b144f05299f5ac0d2e554763d8e51c4baa0bd6b5236ece65d00b3bef45a202a8d6a548cb20a381198b48413f3cd3737518cd185b52ccc0a9e6b192989c63ae48b6a007af43101bf8f787b81671f5b62d6dae743092ab67ef3ed9ca1c4074d9a562057e422311a0b8ba1009fb6d7321f4d98c8e45bc6e7360438487375eda656a529acfbc64262b2843b42ddb8a9001aa0838f067e1f44b42ad896b05ecded9a5644e50b3f485da9d868cc97b82a6e17e17c02eac009e335ec4167d4a9af0ae4966e005230e5c844a50667e8378020c0d78606dd2b4d3095ab47ff07edaf81c006,
0xd76cb7aec64e5dc297d4a96c3b2e7cbba669e128c900ace0cd210879c5250e0b08610059e627b6459e08713316d81aecac9d889cf561dd284b59dd404300415e15a03c674c66b453c7b96869faa98d66529687eb56fb30af8214da98fc0cfd1ec5b58bcd57f5348d4a701639d5fb469f6bcf4481aa6f968412bd4f4123f7cb9aef8eec198b100fe4a3b126bdf56b01ca9ff9826ad9f67cd13ae2cb9879fc3c4f84efe045ce4ade495bc3e8be7a4c205c362af1abb0c8ac12f46434830a70d575017ece540441e7355c0e4e17d09b7b6ef6a15d27154a13da8a554e2c6b20a7d9a6e5277941fdc1cb265eed1783323d36b4c14f8236a136edd095d04fc98b6b9552b12351b0d3da85725ce56e604fc238b260ce24d64434e469cd2fcba3ab7a0f,
0xdb26a757db637bd69d985445291c5e9c04bb75c6ef40449734822de83dc598698883279fc3b463355ef8e2e930eb2527239ac935f176b889fa32fe95881129d939467a9d52d42863d7db794d3b78b4f047df19d13089225a0485e20c9f6a493e57714ce42bde07b9053020e189949e1dfce16383938fa63c30e75027b27a51b50c124de7272117dc7bc23339897a703fc157da244db1b363c8ea437115bbaf79329cb59769305d7ab78acc99c81246acb15cf1e6e9a37a329e509981b2d4bc92a06a71987957be683762bc527e96118966ee4c7b345e20a2eff6eb310dd7cf84d7a4175f5acc0697108bd5692a894bf49ec51ca4d9a13b2d077db240ca070941cd3e8757b3bf37b95cdde5b033cc7784b32a0e86e0b5496202bf28eb948ad1a0] ++ digits (2^36) 7 0xca0a729e6dbec8f77787447c1d4e41cfe08f9f250d4b8b8f6cd187d7029b132)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
theorem ok : beginTest 420 2183381719751232000 336127793180700184 q bank pool startPath script = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem cover (n : ℕ) (h : 420 ≤ n) (h' : n ≤ 4139) : Good n := by
  have hs : 420 + script.length = 4139 := by decide +kernel
  exact begin_spec _ _ _ _ _ _ _ _ ok n h (hs.symm ▸ h')

end Sun.Low.Hi

namespace Sun

theorem small (n : ℕ) (hn : 8 ≤ n) (hn' : n < 4140) : Good n := by
  by_cases h : n < 236
  · exact Low.batch_spec _ _ Low.tinyOK n (by omega) hn
      (by rw [show Low.smallData.length = 228 by decide +kernel]; omega)
  by_cases h' : n < 420
  · exact Low.Mid.cover n (by omega) (by omega)
  · exact Low.Hi.cover n (by omega) (by omega)

end Sun
end

/- Bridge -/
section

namespace Sun

theorem wt_flip (a b : ℕ) : wt b a = -wt a b := by
  unfold wt
  rw [← neg_sub ((a : ℚ)^2) ((b : ℚ)^2), div_neg]

theorem cost_append {p q : List ℕ} (hp : p ≠ []) (hq : q ≠ []) :
    cost (p ++ q) = cost p + wt (p.getLastD 0) (q.headD 0) + cost q := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => contradiction
      | cons b q => simp [cost]
    | cons b p =>
      have he : (a :: b :: p).getLastD 0 = (b :: p).getLastD 0 := by
        simp only [List.getLastD_cons]
      simp only [List.cons_append, cost, he]
      rw [← List.cons_append, ih (by simp)]
      abel

theorem cost_reverse (p : List ℕ) : cost p.reverse = -cost p := by
  induction p with
  | nil => simp [cost]
  | cons a p ih =>
    cases p with
    | nil => simp [cost]
    | cons b p =>
      rw [List.reverse_cons, cost_append (by simp) (by simp), ih]
      simp only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.head?_cons,
        Option.getD_some, List.headD_cons, cost]
      rw [wt_flip a b]
      abel

theorem cost_flatten (ps : List (List ℕ)) (h : ∀ p ∈ ps, p ≠ []) :
    cost ps.flatten = total ps + links (ps.map ends) := by
  induction ps with
  | nil => simp [cost, total, links]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs : ∀ q ∈ ps, q ≠ [] := fun q hq => h q (by simp [hq])
    specialize ih hs
    cases ps with
    | nil => simp [total, links]
    | cons q qs =>
      have hq := hs q (by simp)
      have hne : (q :: qs).flatten ≠ [] := by
        rw [List.flatten_cons]
        cases q <;> simp_all
      have he : (q :: qs).flatten.headD 0 = q.headD 0 := by
        rw [List.flatten_cons]
        cases q <;> simp_all
      rw [List.flatten_cons, cost_append hp hne, he, ih]
      simp only [total, List.map_cons, List.sum_cons, links, ends]
      abel

def singles (xs : List ℕ) : List (List ℕ) := xs.map (fun x => [x])

theorem singles_flatten (xs : List ℕ) : (singles xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [singles] at ih ⊢; exact ih

theorem singles_ends (xs : List ℕ) :
    (singles xs).map ends = xs.map (fun x => (x,x)) := by
  rw [singles, List.map_map]
  rfl

theorem singles_total (xs : List ℕ) : total (singles xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cost [x] + total (singles xs) = 0
    simp [cost, ih]

theorem join_segments (ps : List (List ℕ)) (l : List (ℕ × ℕ))
    (hne : ∀ p ∈ ps, p ≠ []) (hperm : l.Perm (ps.map ends)) :
    ∃ q : List ℕ, q.Perm ps.flatten ∧ cost q = total ps + links l := by
  have lifted : ∃ qs : List (List ℕ), l = qs.map ends ∧ qs.Perm ps :=
    (congrFun (congrFun (List.eq_map_comp_perm ends).symm l) ps).mp hperm
  obtain ⟨qs, rfl, h⟩ := lifted
  have hz : total qs = total ps := (h.map cost).sum_eq
  exact ⟨qs.flatten, h.flatten, (cost_flatten qs (fun p hp => hne p (h.mem_iff.mp hp))).trans
    (congrArg (fun x => x + links (qs.map ends)) hz)⟩

theorem combine {b T : ℕ} {P : List (ℕ × ℕ)} (up : Up b T P) (down : Down b P) :
    Good (b+2940+3360*T) := by
  obtain ⟨ps, hp, hcover, hports, hsum⟩ := up
  obtain ⟨l, hl, hzero⟩ := down
  have hne : ∀ p ∈ singles (low b) ++ ps, p ≠ [] := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      simp
    · exact hp p h
  have hperm : l.Perm ((singles (low b) ++ ps).map ends) := by
    rw [List.map_append, singles_ends]
    exact hl.trans ((List.Perm.refl _).append hports.symm)
  obtain ⟨q, hq, hcost⟩ := join_segments _ _ hne hperm
  rw [List.flatten_append, singles_flatten] at hq
  refine ⟨q, hq.trans hcover, ?_⟩
  rw [hcost, hzero, add_zero, total, List.map_append, List.sum_append]
  exact (congrArg₂ (· + ·) (singles_total (low b)) hsum).trans (add_zero 0)

theorem assemble (ports : ℕ → List (ℕ × ℕ))
    (small : ∀ n : ℕ, 8 ≤ n → n < 4140 → Good n)
    (upper : ∀ b T : ℕ, Up b T (ports (T%2)))
    (lower : ∀ b t : ℕ, 1200 ≤ b → b < 4560 → t < 2 → Down b (ports t))
    (n : ℕ) (hn : 7 < n) : Good n := by
  by_cases hn' : n < 4140
  · exact small n hn hn'
  let b := 1200 + (n-4140) % 3360
  let T := (n-4140) / 3360
  have hb : 1200 ≤ b := by unfold b; omega
  have hb' : b < 4560 := by unfold b; omega
  have he : n = b+2940+3360*T := by
    have := Nat.mod_add_div (n-4140) 3360
    unfold b T
    omega
  rw [he]
  exact combine (upper b T) (lower b (T%2) hb hb' (Nat.mod_lt _ (by decide)))

end Sun

end

/- Ports -/
section

namespace Sun
namespace Crown

/-- Reflection of the ten balanced midpoint matchings used on the top. -/
def matching : List (ℕ × ℕ) :=
  [(48, 58), (63, 43), (68, 38), (83, 23)] ++
  [(35, 25), (20, 40), (15, 45), (0, 60)] ++
  [(42, 62), (67, 37), (32, 72), (73, 31), (80, 24)] ++
  [(41, 21), (16, 46), (51, 11), (10, 52), (3, 59)] ++
  [(34, 50), (56, 28), (77, 7), (82, 2)] ++
  [(49, 33), (27, 55), (6, 76), (1, 81)] ++
  [(70, 74), (75, 69), (78, 66)] ++
  [(13, 9), (8, 14), (5, 17)] ++
  [(57, 61), (64, 54), (65, 53), (71, 47), (79, 39)] ++
  [(26, 22), (19, 29), (18, 30), (12, 36), (4, 44)]

/-- A coordinate encodes a row and one of the two columns of a matching pair. -/
abbrev Key := ℕ × Bool
abbrev Tile := Key × List Key × Key

/-- A top connector: two track indices and the intervening vertices, if any. -/
def tiles : List Tile :=
  [((34, true), [], (34, false)),
   ((33, false), [], (33, true)),
   ((32, true), [], (32, false)),
   ((30, true), [], (30, false)),
   ((24, true), [], (24, false)),
   ((23, false), [(27, false), (27, true)], (23, true)),
   ((22, true), [(28, true), (28, false)], (22, false)),
   ((21, false), [(25, false), (25, true)], (21, true)),
   ((20, true), [(26, true), (26, false)], (20, false)),
   ((18, false), [], (18, true)),
   ((17, true), [(29, true), (29, false)], (17, false)),
   ((16, false), [], (16, true)),
   ((15, true), [], (15, false)),
   ((14, true), [], (14, false)),
   ((13, false), [], (13, true)),
   ((12, true), [], (12, false)),
   ((11, false), [], (11, true)),
   ((10, true), [], (10, false)),
   ((4, true), [], (4, false)),
   ((3, false), [], (3, true)),
   ((2, true), [], (2, false)),
   ((1, false), [], (1, true)),
   ((0, true), [], (0, false)),
   ((31, false), [], (19, false)),
   ((19, true), [], (31, true))]

def col (p : ℕ × ℕ) (x : Key) : ℕ :=
  84 * (x.1 % 5) + (if x.2 then p.2 else p.1)

def rot (t k : ℕ) : ℕ :=
  if t = 0 ∨ k = 3 then k else if k < 4 then k + 4 else k - 4

def label (t : ℕ) (p : ℕ × ℕ) (x : Key) : ℕ :=
  1 + col p x + 420 * rot t (x.1 / 5)
end Crown

def ports (t : ℕ) : List (ℕ × ℕ) :=
  Crown.matching.flatMap fun p => Crown.tiles.map fun q =>
    (Crown.label t p q.1, Crown.label t p q.2.2)

end Sun

end

/- CrownAtoms -/
section

namespace Sun.Crown

def balanced (r : List (ℕ × ℕ)) : Prop :=
  ∀ b d : ℕ, (r.map fun p => wt (b + d*p.1) (b + d*p.2)).sum = 0

theorem atom {r : List (ℕ × ℕ)} (s : ℕ)
    (hs : ∀ p ∈ r, p.1 + p.2 = s)
    (hz : (r.map fun p => (1:ℚ) / ((p.1:ℚ)-p.2)).sum = 0) :
    balanced r := by
  intro b d
  let c := 1 / ((d:ℚ) * (2*b + (d:ℚ)*s))
  have he : (r.map fun p => wt (b + d*p.1) (b + d*p.2)) =
      r.map (fun p => (1:ℚ) / ((p.1:ℚ)-p.2) * c) := by
    apply List.map_congr_left
    intro p hp
    specialize hs p hp
    unfold wt c
    rw [div_mul_div_comm, one_mul, ← hs]
    push_cast
    congr 1
    ring
  rw [he, List.sum_map_mul_right, hz, zero_mul]

theorem balanced_append {r s : List (ℕ × ℕ)} (hr : balanced r) (hs : balanced s) :
    balanced (r ++ s) := by
  intro b d
  rw [List.map_append, List.sum_append, hr b d, hs b d, add_zero]

theorem matching_zero : balanced matching := by
  simp only [matching, List.append_assoc]
  refine balanced_append (atom 106 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 60 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 104 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 62 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 84 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 82 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 144 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 22 (by decide) (by norm_num)) ?_
  refine balanced_append (atom 118 (by decide) (by norm_num)) ?_
  exact atom 48 (by decide) (by norm_num)

theorem rise₁ : balanced [(7, 9), (10, 6), (11, 5), (14, 2)] :=
  atom 16 (by decide) (by norm_num)

theorem rise₂ : balanced [(5, 7), (8, 4), (9, 3), (12, 0)] :=
  atom 12 (by decide) (by norm_num)

theorem top₁ : balanced [(21, 25), (26, 20), (29, 17)] :=
  atom 46 (by decide) (by norm_num)

theorem top₂ : balanced [(23, 27), (28, 22), (31, 19)] :=
  atom 50 (by decide) (by norm_num)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem matching_full : (matching.flatMap fun p => [p.1,p.2]).Perm (List.range 84) := by
  decide

end Sun.Crown

end

/- CrownRail -/
section

namespace Sun.Crown

variable {α β γ : Type}

theorem split_flat (l : List α) (f g : α → List β) :
    (l.flatMap (fun x => f x ++ g x)).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)

theorem commute_flat (l : List α) (r : List β) (f : α → β → List γ) :
    (l.flatMap (fun x => r.flatMap (f x))).Perm
      (r.flatMap (fun y => l.flatMap (fun x => f x y))) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (split_flat _ _ _).symm

theorem sum_flat (l : List α) (g : α → List β) (f : β → ℚ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  rw [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  rfl

theorem sum_neg_map (l : List α) (g : α → ℚ) :
    (l.map fun x => -g x).sum = -(l.map g).sum := by
  rw [List.sum_neg, List.map_map]
  rfl

theorem head_append {p : List ℕ} (hp : p ≠ []) (q : List ℕ) :
    (p ++ q).headD 0 = p.headD 0 := by
  cases p with
  | nil => contradiction
  | cons => rfl

theorem last_append (p : List ℕ) {q : List ℕ} (hq : q ≠ []) :
    (p ++ q).getLastD 0 = q.getLastD 0 := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_append]
  cases h : q.getLast? with
  | none => exact (hq (List.getLast?_eq_none_iff.mp h)).elim
  | some _ => rfl

theorem head_rev (p : List ℕ) : p.reverse.headD 0 = p.getLastD 0 := by
  rw [List.headD_eq_head?, List.getLastD_eq_getLast?, List.head?_reverse]

theorem last_rev (p : List ℕ) : p.reverse.getLastD 0 = p.headD 0 := by
  rw [List.headD_eq_head?, List.getLastD_eq_getLast?, List.getLast?_reverse]

theorem add_path {p q : List ℕ} (hp : p ≠ []) (hq : q ≠ []) :
    cost (p ++ q) = cost p + cost (p.getLastD 0 :: q) := by
  rw [cost_append hp hq, add_assoc]
  cases q with
  | nil => contradiction
  | cons => rfl

/-- Five tracks per column. Physical labels are x + 420*k. -/
def rows : List ℕ := [0,2,3,4,6]

def extra (t k : ℕ) : List ℕ :=
  if k = 3 then [5,7,9,3] else [rot ((t+1)%2) k]

def step (t k : ℕ) : List ℕ := (8 + rot (t%2) k) :: extra t k

def addr (x k : ℕ) := x + 420*k

def rail (x : ℕ) : ℕ → ℕ → List ℕ
  | 0, k => [addr x k]
  | t+1, k => rail (x+3360) t k ++ (extra t k).map (addr x)

theorem rail_nonempty (x t k : ℕ) : rail x t k ≠ [] := by
  induction t generalizing x with
  | zero => simp [rail]
  | succ t ih => exact List.append_ne_nil_of_left_ne_nil (ih _) _

theorem rail_head (x t k : ℕ) : (rail x t k).headD 0 = addr (x+3360*t) k := by
  induction t generalizing x with
  | zero => simp [rail]
  | succ t ih =>
    rw [rail, head_append (rail_nonempty _ _ _), ih]
    unfold addr
    omega

theorem extra_nonempty (x t k : ℕ) : (extra t k).map (addr x) ≠ [] := by
  unfold extra
  split <;> simp

theorem rail_last (x t k : ℕ) : (rail x t k).getLastD 0 = addr x (rot (t%2) k) := by
  cases t with
  | zero => simp [rail, rot]
  | succ t =>
    rw [rail, last_append _ (extra_nonempty _ _ _)]
    by_cases hk : k=3
    · subst k
      simp [extra, rot]
    · simp [extra, hk]

theorem step_perm (t : ℕ) : (rows.map (step t)).Perm
    [[8,4],[10,6],[11,5,7,9,3],[12,0],[14,2]] := by
  have h : (t%2=0 ∧ (t+1)%2=1) ∨ (t%2=1 ∧ (t+1)%2=0) := by omega
  unfold step extra
  rcases h with ⟨h,g⟩ | ⟨h,g⟩ <;> rw [h,g] <;> decide

theorem extra_perm (t : ℕ) : (rows.flatMap (extra t)).Perm [0,2,3,4,5,6,7,9] := by
  have h := (step_perm t).flatMap_right List.tail
  rw [List.flatMap_map] at h
  refine h.trans ?_
  decide

def arcs {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: l => (a,b) :: arcs (b :: l)

def edge (f : α → ℕ) (e : α × α) := wt (f e.1) (f e.2)

theorem arcs_cost (f : α → ℕ) (l : List α) :
    cost (l.map f) = ((arcs l).map (edge f)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.map_cons, List.map_cons, cost, arcs, List.map_cons, List.sum_cons]
      rw [List.map_cons] at ih
      rw [ih]
      rfl

theorem step_zero (x t : ℕ) :
    (rows.map fun k => cost ((step t k).map (addr x))).sum = 0 := by
  have h : ((rows.map (step t)).flatMap arcs).Perm
      ([(7,9),(10,6),(11,5),(14,2)] ++ [(5,7),(8,4),(9,3),(12,0)]) := by
    refine ((step_perm t).flatMap_right arcs).trans ?_
    decide
  have he := (h.map (edge (addr x))).sum_eq
  rw [sum_flat, List.map_map] at he
  simp only [arcs_cost]
  refine he.trans ?_
  exact balanced_append rise₁ rise₂ x 420

theorem rail_zero (x t : ℕ) :
    (rows.map fun k => cost (rail x t k)).sum = 0 := by
  induction t generalizing x with
  | zero => simp [rail, cost]
  | succ t ih =>
    have aux (k : ℕ) :
        cost (rail x (t+1) k) =
        cost (rail (x+3360) t k) + cost ((step t k).map (addr x)) := by
      rw [rail, add_path (rail_nonempty _ _ _) (extra_nonempty _ _ _), rail_last,
        step, List.map_cons]
      have h : addr (x+3360) (rot (t%2) k) = addr x (8 + rot (t%2) k) := by
        unfold addr
        omega
      rw [h]
    simp only [aux, List.sum_map_add, ih, step_zero, add_zero]


def blocks (t : ℕ) := 0 :: List.range' 2 (5+8*t)

theorem blocks_step (t : ℕ) :
    ([0,2,3,4,5,6,7,9] ++ (blocks t).map (8+·)).Perm (blocks (t+1)) := by
  have he : 5+8*(t+1) = 8+(5+8*t) := by omega
  unfold blocks
  rw [List.map_cons, List.map_add_range', he,
    ← List.range'_append_1 (s := 2) (m := 8) (n := 5+8*t)]
  have h : ([0,2,3,4,5,6,7,9,8] : List ℕ).Perm (0 :: List.range' 2 8) := by decide
  exact h.append_right (List.range' 10 (5+8*t))

def crown (x t : ℕ) :=
  rows.flatMap (rail x t) ++ [addr (x + 3360*t) 5]

theorem crown_full (x t : ℕ) : (crown x t).Perm ((blocks t).map (addr x)) := by
  induction t generalizing x with
  | zero =>
    have h : (rows ++ [5]).Perm (blocks 0) := by decide
    simp only [crown, Nat.mul_zero, Nat.add_zero]
    exact h.map (addr x)
  | succ t ih =>
    have he : (rows.flatMap (fun k => (extra t k).map (addr x))).Perm
        ([0,2,3,4,5,6,7,9].map (addr x)) := by
      rw [← List.map_flatMap]
      exact (extra_perm t).map _
    have hi : (crown (x+3360) t).Perm (((blocks t).map (8+·)).map (addr x)) := by
      rw [List.map_map]
      have h : addr x ∘ (8+·) = addr (x+3360) := by
        funext k
        simp only [Function.comp, addr]
        omega
      rw [h]
      exact ih _
    have hc : (crown x (t+1)).Perm
        ((rows.flatMap (fun k => (extra t k).map (addr x))) ++ crown (x+3360) t) := by
      unfold crown
      have h : x+3360*(t+1) = x+3360+3360*t := by omega
      rw [h]
      have g : rail x (t+1) =
          fun k => rail (x+3360) t k ++ (extra t k).map (addr x) := by
        funext k
        rw [rail]
      rw [g]
      refine ((split_flat _ _ _).append_right _).trans ?_
      rw [List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    refine (hc.trans (he.append hi)).trans ?_
    rw [← List.map_append]
    exact (blocks_step t).map _

end Sun.Crown

end

/- CrownTiles -/
section

namespace Sun.Crown

def pick (p : ℕ × ℕ) (c : Bool) := if c then p.2 else p.1

def high (b t : ℕ) (p : ℕ × ℕ) (x : Key) :=
  (b+1+3360*t+84*x.1) + pick p x.2

def strand (b t : ℕ) (p : ℕ × ℕ) (x : Key) :=
  rail (b+1+col p x) t (x.1 / 5)

theorem strand_nonempty (b t : ℕ) (p : ℕ × ℕ) (x : Key) : strand b t p x ≠ [] :=
  rail_nonempty _ _ _

theorem strand_head (b t : ℕ) (p : ℕ × ℕ) (x : Key) :
    (strand b t p x).headD 0 = high b t p x := by
  rw [strand, rail_head]
  unfold addr high col pick
  omega

theorem strand_last (b t : ℕ) (p : ℕ × ℕ) (x : Key) :
    (strand b t p x).getLastD 0 = b + label (t%2) p x := by
  rw [strand, rail_last]
  unfold addr label
  omega

def chain (b t : ℕ) (p : ℕ × ℕ) (q : Tile) :=
  (strand b t p q.1).reverse ++ q.2.1.map (high b t p) ++ strand b t p q.2.2

theorem chain_nonempty (b t : ℕ) (p : ℕ × ℕ) (q : Tile) : chain b t p q ≠ [] := by
  simp [chain, strand_nonempty]

theorem chain_ends (b t : ℕ) (p : ℕ × ℕ) (q : Tile) :
    ends (chain b t p q) = (b + label (t%2) p q.1, b + label (t%2) p q.2.2) := by
  have h : (strand b t p q.1).reverse ≠ [] := by simp [strand_nonempty]
  unfold ends chain
  rw [last_append _ (strand_nonempty _ _ _ _), List.append_assoc, head_append h,
    head_rev, strand_last, strand_last]

theorem span_cost {p q : List ℕ} (m : List ℕ) (hp : p ≠ []) (hq : q ≠ []) :
    cost (p ++ m ++ q) =
    cost p + cost (p.getLastD 0 :: (m ++ [q.headD 0])) + cost q := by
  have he : p ++ m ≠ [] := List.append_ne_nil_of_left_ne_nil hp _
  have hv := cost_append he (show [q.headD 0] ≠ [] by simp)
  rw [List.append_assoc, add_path hp (by simp)] at hv
  rw [cost_append he hq, hv]
  simp [cost]

def connector (q : Tile) : List Key := q.1 :: (q.2.1 ++ [q.2.2])

theorem chain_cost (b t : ℕ) (p : ℕ × ℕ) (q : Tile) :
    cost (chain b t p q) =
      -cost (strand b t p q.1) + cost ((connector q).map (high b t p)) +
        cost (strand b t p q.2.2) := by
  have h : (strand b t p q.1).reverse ≠ [] := by simp [strand_nonempty]
  unfold chain connector
  rw [span_cost _ h (strand_nonempty _ _ _ _), cost_reverse, last_rev, strand_head,
    strand_head, List.map_cons, List.map_append, List.map_singleton]

/-- Each column has a single orientation for all five tracks. -/
def leftBit (i : ℕ) : Bool := i % 2 == 0

def names (f : ℕ → Bool) :=
  (List.range 5).flatMap (fun i => rows.map (fun k => (5*k+i, f i)))

theorem tile_left : (tiles.map Prod.fst).Perm (names leftBit) := by decide

theorem tile_right :
    (tiles.map (fun q => q.2.2)).Perm (names (fun i => !(leftBit i))) := by decide

theorem first_track (b t : ℕ) (p : ℕ × ℕ) (i : ℕ) (hi : i < 5) (c : Bool) (k : ℕ) :
    strand b t p (5*k+i,c) = rail (b+1+(84*i + pick p c)) t k := by
  have h : (5*k+i) % 5 = i := by omega
  have g : (5*k+i) / 5 = k := by omega
  simp only [strand, col, h, g, pick]

theorem names_zero (b t : ℕ) (p : ℕ × ℕ) (f : ℕ → Bool) :
    ((names f).map fun x => cost (strand b t p x)).sum = 0 := by
  rw [names, sum_flat]
  refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) List.sum_map_zero
  intro i hi
  simp only [List.map_map, Function.comp_def, first_track b t p i (List.mem_range.mp hi)]
  exact rail_zero _ _

theorem packet_cost (b t : ℕ) (p : ℕ × ℕ) :
    ((tiles.map (chain b t p)).map cost).sum =
    (tiles.map fun q => cost ((connector q).map (high b t p))).sum := by
  have hl := (tile_left.map (fun x => cost (strand b t p x))).sum_eq
  have hr := (tile_right.map (fun x => cost (strand b t p x))).sum_eq
  simp only [List.map_map, Function.comp_def, names_zero] at hl hr
  simp only [List.map_map, Function.comp_def, chain_cost, List.sum_map_add, sum_neg_map,
    hl, hr, neg_zero, zero_add, add_zero]

end Sun.Crown

end

/- CrownCost -/
section

namespace Sun.Crown

def horiz : List Key :=
  [(34, true), (33, false), (32, true), (30, true), (24, true), (27, false), (28, true), (25, false), (26, true), (18, false), (29, true), (16, false), (15, true), (14, true), (13, false), (12, true), (11, false), (10, true), (4, true), (3, false), (2, true), (1, false), (0, true)]

def vertical : List (ℕ × ℕ) :=
  [(21,25),(26,20),(29,17)] ++ [(23,27),(28,22),(31,19)]

def across (x : Key) : Key × Key := (x,(x.1,!x.2))
def upEdge (p : ℕ × ℕ) : Key × Key := ((p.1,false),(p.2,false))
def dnEdge (p : ℕ × ℕ) : Key × Key := ((p.2,true),(p.1,true))

set_option maxHeartbeats 1100000 in
theorem edge_partition :
    (tiles.flatMap (fun q => arcs (connector q))).Perm
      (horiz.map across ++ vertical.map upEdge ++ vertical.map dnEdge) := by decide

theorem upper_zero (b t : ℕ) (p : ℕ × ℕ) :
    ((vertical.map upEdge).map (edge (high b t p))).sum = 0 := by
  have h : edge (high b t p) ∘ upEdge = edge (fun k => b+1+3360*t+p.1+84*k) := by
    funext e
    simp only [Function.comp, edge, upEdge, high, pick, Bool.false_eq_true, if_false]
    congr 1 <;> omega
  rw [List.map_map, h]
  exact balanced_append top₁ top₂ _ _

theorem lower_zero (b t : ℕ) (p : ℕ × ℕ) :
    ((vertical.map dnEdge).map (edge (high b t p))).sum = 0 := by
  have h : edge (high b t p) ∘ dnEdge =
      fun e => -edge (fun k => b+1+3360*t+p.2+84*k) e := by
    funext e
    simp only [Function.comp, edge, dnEdge, high, pick, if_true]
    rw [wt_flip]
    congr 2 <;> omega
  rw [List.map_map, h, sum_neg_map, neg_eq_zero]
  exact balanced_append top₁ top₂ _ _

theorem packet_horizontal (b t : ℕ) (p : ℕ × ℕ) :
    ((tiles.map (chain b t p)).map cost).sum =
    (horiz.map fun x => edge (high b t p) (across x)).sum := by
  have h := (edge_partition.map (edge (high b t p))).sum_eq
  rw [sum_flat, List.map_append, List.map_append, List.sum_append, List.sum_append,
    upper_zero, lower_zero, add_zero, add_zero, List.map_map] at h
  rw [packet_cost]
  simp only [arcs_cost]
  exact h

theorem row_zero (b t : ℕ) (x : Key) :
    (matching.map fun p => edge (high b t p) (across x)).sum = 0 := by
  have h := matching_zero (b+1+3360*t+84*x.1) 1
  simp only [one_mul] at h
  obtain ⟨y,c⟩ := x
  cases c with
  | false => exact h
  | true =>
    have he (p : ℕ × ℕ) :
        edge (high b t p) (across (y,true)) =
        -wt (b+1+3360*t+84*y+p.1) (b+1+3360*t+84*y+p.2) :=
      wt_flip _ _
    simp only [he, sum_neg_map, neg_eq_zero]
    exact h

def forest (b t : ℕ) := matching.flatMap fun p => tiles.map (chain b t p)

theorem forest_zero (b t : ℕ) : total (forest b t) = 0 := by
  rw [total, forest, sum_flat]
  simp only [packet_horizontal]
  have aux (xs : List Key) :
      (matching.map fun p => (xs.map fun x => edge (high b t p) (across x)).sum).sum = 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.sum_map_add, row_zero, ih, add_zero]
  exact aux _

end Sun.Crown

end

/- CrownCover -/
section

namespace Sun.Crown

variable {α β γ : Type}

def piece (b t : ℕ) (p : ℕ × ℕ) (x : Key) :=
  if x.1 / 5 = 5 then [high b t p x] else strand b t p x

theorem shape : ∀ q ∈ tiles, q.1.1 / 5 ≠ 5 ∧ q.2.2.1 / 5 ≠ 5 ∧
    ∀ x ∈ q.2.1, x.1 / 5 = 5 := by decide

theorem tile_cover (b t : ℕ) (p : ℕ × ℕ) (q : Tile) (hq : q ∈ tiles) :
    (chain b t p q).Perm ((connector q).flatMap (piece b t p)) := by
  obtain ⟨hl,hr,hm⟩ := shape q hq
  have hm' : q.2.1.flatMap (piece b t p) = q.2.1.map (high b t p) := by
    rw [List.flatMap_def]
    have h : q.2.1.map (piece b t p) = (q.2.1.map (high b t p)).map (fun x => [x]) := by
      rw [List.map_map]
      exact List.map_congr_left (fun x hx => if_pos (hm x hx))
    rw [h, ← List.flatMap_def, List.flatMap_singleton']
  rw [chain, connector, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton,
    hm', List.append_assoc, piece, piece, if_neg hl, if_neg hr]
  exact (List.reverse_perm _).append_right _

def slots (i : ℕ) (c : Bool) : List Key :=
  rows.map (fun k => (5*k+i,c)) ++ [(25+i,c)]

set_option maxHeartbeats 1200000 in
theorem slots_full : (tiles.flatMap connector).Perm
    ([false,true].flatMap fun c => (List.range 5).flatMap fun i => slots i c) := by decide

def column (b t s : ℕ) := (blocks t).map (addr (b+1+s))

theorem slots_cover (b t : ℕ) (p : ℕ × ℕ) (c : Bool) (i : ℕ) (hi : i < 5) :
    ((slots i c).flatMap (piece b t p)).Perm (column b t (84*i + pick p c)) := by
  have ha : (rows.map fun k => (5*k+i,c)).flatMap (piece b t p) =
      rows.flatMap (rail (b+1+(84*i + pick p c)) t) := by
    rw [List.flatMap_map, List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro k hk
    have hn : (5*k+i)/5 ≠ 5 := by
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    simp only [piece, hn, if_false, first_track b t p i hi]
  have hb : piece b t p (25+i,c) = [addr (b+1+(84*i + pick p c) + 3360*t) 5] := by
    have hh : (25+i)/5 = 5 := by omega
    simp only [piece, hh, if_true, high, addr, List.cons.injEq, and_true]
    omega
  rw [slots, List.flatMap_append, List.flatMap_singleton, ha, hb]
  exact crown_full _ _

def bundle (b t j : ℕ) :=
  (List.range 5).flatMap (fun i => column b t (84*i+j))

theorem packet_cover (b t : ℕ) (p : ℕ × ℕ) :
    (tiles.map (chain b t p)).flatten.Perm ([p.1,p.2].flatMap (bundle b t)) := by
  rw [← List.flatMap_def]
  have h := List.Perm.flatMap_left tiles (tile_cover b t p)
  rw [← List.flatMap_assoc] at h
  refine (h.trans (slots_full.flatMap_right (piece b t p))).trans ?_
  have he : [p.1,p.2] = [false,true].map (pick p) := rfl
  rw [he, List.flatMap_map, List.flatMap_assoc]
  apply List.Perm.flatMap_left
  intro c _
  rw [List.flatMap_assoc]
  exact List.Perm.flatMap_left _ (fun i hi => slots_cover _ _ _ _ i (List.mem_range.mp hi))

theorem flat_flatten (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap (fun a => (f a).flatten) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatten_append, ih, List.flatMap_cons]

theorem grid (k n : ℕ) :
    (List.range n).flatMap (fun i => (List.range k).map (fun j => k*i+j)) =
      List.range (k*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.mul_succ, List.range_add]

theorem forest_cover (b t : ℕ) :
    (forest b t).flatten.Perm ((List.range 420).flatMap (column b t)) := by
  rw [forest, flat_flatten]
  have h := List.Perm.flatMap_left matching (fun p _ => packet_cover b t p)
  rw [← List.flatMap_assoc] at h
  refine (h.trans (matching_full.flatMap_right _)).trans ?_
  unfold bundle
  have hf := commute_flat (List.range 84) (List.range 5)
    (fun j i => column b t (84*i+j))
  refine hf.trans ?_
  rw [← grid 84 5, List.flatMap_assoc]
  apply List.Perm.flatMap_left
  intro i _
  rw [List.flatMap_map]

end Sun.Crown

end

/- Upper -/
section

namespace Sun
namespace Crown

variable {α β γ : Type}

theorem flat_single (l : List α) (f : α → β) :
    (l.flatMap fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem commute_map (l : List α) (r : List β) (f : α → β → γ) :
    (l.flatMap (fun x => r.map (f x))).Perm
      (r.flatMap (fun y => l.map (fun x => f x y))) := by
  have h := commute_flat l r (fun x y => [f x y])
  simp only [flat_single] at h
  exact h

def slice (b k : ℕ) := (List.range 420).map (fun s => addr (b+1+s) k)

theorem slice_eq (b k : ℕ) : slice b k = List.range' (b+1+420*k) 420 := by
  rw [slice, List.range'_eq_map_range]
  apply List.map_congr_left
  intro s _
  unfold addr
  omega

theorem slices (b s n : ℕ) : (List.range' s n).flatMap (slice b) =
    List.range' (b+1+420*s) (420*n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, slice_eq, ih]
    have h : b+1+420*(s+1) = b+1+420*s+420 := by omega
    rw [h, List.range'_append_1, Nat.mul_succ, Nat.add_comm (420*n) 420]

theorem all_blocks (t : ℕ) : (1 :: blocks t).Perm (List.range' 0 (7+8*t)) := by
  rw [show 7+8*t = (5+8*t+1)+1 from by omega, List.range'_succ, List.range'_succ]
  exact List.Perm.swap _ _ _

theorem whole (b t : ℕ) :
    (low b ++ (forest b t).flatten).Perm (List.range' 1 (b+2940+3360*t)) := by
  have hf := (forest_cover b t).trans (commute_map (List.range 420) (blocks t)
    (fun s k => addr (b+1+s) k))
  have he : List.range' (b+421) 420 = slice b 1 := by
    rw [slice_eq, show b+1+420*1 = b+421 from by omega]
  rw [low, List.append_assoc, he]
  have hp := ((hf.append_left (slice b 1)).trans ((all_blocks t).flatMap_right (slice b)))
  rw [slices, show b+1+420*0 = 1+b from by omega] at hp
  refine (hp.append_left (List.range' 1 b)).trans ?_
  rw [List.range'_append_1, show b+420*(7+8*t)=b+2940+3360*t from by omega]

theorem forest_nonempty (b t : ℕ) : ∀ p ∈ forest b t, p ≠ [] := by
  intro p hp
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
  exact chain_nonempty _ _ _ _

theorem forest_ends (b t : ℕ) :
    (forest b t).map ends = (ports (t%2)).map (fun xy => (b+xy.1,b+xy.2)) := by
  simp only [forest, ports, List.map_flatMap, List.map_map, Function.comp_def, chain_ends]

end Crown

/-- The 420 columns each admit any number of complete layers. -/
theorem upper (b T : ℕ) : Up b T (ports (T%2)) := by
  exact ⟨Crown.forest b T, Crown.forest_nonempty b T, Crown.whole b T,
    List.Perm.of_eq (Crown.forest_ends b T), Crown.forest_zero b T⟩

end Sun

end

/- Official -/
section

namespace Sun
open OMA.S_oeis_a322099

theorem sum_cost (l : List ℕ) (f : ℕ → ℕ) (hf : ∀ i (hi : i < l.length), f i = l[i]) :
    (∑ i ∈ Finset.range (l.length-1), wt (f i) (f (i+1))) = cost l := by
  induction l generalizing f with
  | nil => simp [cost]
  | cons a l ih =>
    cases l with
    | nil => simp [cost]
    | cons b l =>
      have hf' : ∀ i (hi : i < (b::l).length), f (i+1) = (b :: l)[i] :=
        fun i hi => (hf (i+1) (by simpa using hi)).trans (List.getElem_cons_succ ..)
      have h := ih (fun i => f (i+1)) hf'
      have h0 : f 0 = a := hf 0 (by simp)
      have h1 : f 1 = b := hf' 0 (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at h ⊢
      rw [Finset.sum_range_succ', h, h0, h1, add_comm, cost]

theorem orient {n : ℕ} (hn : 7 < n) (good : Good n) :
    ∃ l : List ℕ, ∃ hl : l.length = n, l.Perm (List.range' 1 n) ∧ cost l = 0 ∧
      l[0]'(by omega) < l[n-1]'(by omega) := by
  obtain ⟨l, hp, hz⟩ := good
  have hl : l.length = n := by simpa using hp.length_eq
  have hd : l.Nodup := hp.symm.nodup (List.nodup_range' 1)
  have hne : l[0]'(by omega) ≠ l[n-1]'(by omega) := by
    intro h
    have he : (⟨0, by omega⟩ : Fin l.length) = ⟨n-1, by omega⟩ :=
      hd.get_inj_iff.mp h
    have := congrArg Fin.val he
    simp only at this
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨l, hl, hp, hz, h⟩
  · refine ⟨l.reverse, by simpa, l.reverse_perm.trans hp, by rw [cost_reverse, hz, neg_zero], ?_⟩
    rw [List.getElem_reverse, List.getElem_reverse]
    simpa only [hl, Nat.sub_zero, Nat.sub_self] using h

theorem to_official {n : ℕ} (hn : 7 < n) (good : Good n) :
    ∃ f : Equiv.Perm (Fin n), value f 0 < value f (n-1) ∧
      (∑ k ∈ Finset.range (n-1), wt (value f k) (value f (k+1))) = 0 := by
  obtain ⟨l, hl, hp, hz, hlt⟩ := orient hn good
  have hb (i : Fin n) : 1 ≤ l[i.val]'(by omega) ∧ l[i.val]'(by omega) ≤ n := by
    obtain ⟨j, hj, he⟩ := List.mem_range'.mp (hp.mem_iff.mp
      (List.getElem_mem (l := l) (n := i.val) (by omega)))
    rw [one_mul] at he
    omega
  let g (i : Fin n) : Fin n := ⟨l[i.val]'(by omega) - 1, by have := hb i; omega⟩
  have hg (i : Fin n) : (g i).val + 1 = l[i.val]'(by omega) :=
    Nat.sub_add_cancel (hb i).1
  have hd : l.Nodup := hp.symm.nodup (List.nodup_range' 1)
  have hi : Function.Injective g := by
    intro i j he
    have eq : l[i.val]'(by omega) = l[j.val]'(by omega) := by
      rw [← hg i, ← hg j, he]
    have h : (⟨i.val, by omega⟩ : Fin l.length) = ⟨j.val, by omega⟩ := hd.get_inj_iff.mp eq
    exact Fin.ext (congrArg (@Fin.val l.length) h)
  let f : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨hi, Finite.surjective_of_injective hi⟩
  have hval (i : ℕ) (hi : i < l.length) : value f i = l[i] := by
    rw [value, dif_pos (by omega)]
    exact hg ⟨i, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · rw [hval _ (by omega), hval _ (by omega)]
    exact hlt
  · have hsum := (sum_cost l (value f) hval).trans hz
    rwa [hl] at hsum

theorem consequence (ports : ℕ → List (ℕ × ℕ))
    (small : ∀ n : ℕ, 8 ≤ n → n < 4140 → Good n)
    (upper : ∀ b T : ℕ, Up b T (ports (T%2)))
    (lower : ∀ b t : ℕ, 1200 ≤ b → b < 4560 → t < 2 → Down b (ports t)) :
    type_of% @OMA.S_oeis_a322099.main := by
  intro n hn
  exact to_official hn (assemble ports small upper lower n hn)

end Sun

end

/- Connect -/
section

namespace Sun.Bottom

def Connections (b : ℕ) (parts : List (ℕ × ℕ)) : Prop :=
  ∃ p : List (ℕ × ℕ), p.Perm (((List.range' 1 b).map fun x => (x,x)) ++
    (parts.map fun xy => (b + xy.1,b + xy.2))) ∧ links p = 0

end Sun.Bottom
end

/- Lower -/
section

namespace Sun.Bottom
open Sun.Low

def nthPair (v i : ℕ) : Pt :=
  let z := v / B^(i-1) % B
  (z % W, z / W)

theorem nthPair_map (p : P) (h : smallFields p) :
    (List.range' 1 p.length).map (nthPair (packed p)) = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hx := h x (by simp)
    have he : code x < B := code_lt _ hx
    specialize ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, List.range'_succ, List.map_cons,
       ← List.map_add_range' (a := 1) 1 p.length 1, List.map_map]
    congr 1
    · rw [nthPair, Nat.sub_self, pow_zero, Nat.div_one, packed,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he, code, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx.1, Nat.add_mul_div_left _ _ (by decide : 0 < W),
        Nat.div_eq_of_lt hx.1, zero_add]
    · refine Eq.trans (List.map_congr_left ?_) ih
      intro i hi
      have hpos : 1 ≤ i := by simp only [List.mem_range'] at hi; omega
      simp only [Function.comp_apply, nthPair, Nat.add_sub_cancel_left]
      have hp : B^i = B * B^(i-1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hp, ← Nat.div_div_eq_div_mul, packed,
          Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt he, zero_add]

def fixedCheck (n D : ℕ) (q : Subset.Layers) (ss : List Switch) (pool : List ℕ) : Bool :=
  let X := ss.flatMap labels ++ pool
  (D != 0) && (ws ss == q.weights) && q.check &&
  (X.length == n) && ((bitset X ||| 1) == 2^(n+1)-1)

def extra (n b : ℕ) (pool : List ℕ) := pool ++ List.range' (1+n) (b-n)

def shift (b : ℕ) (parts : P) := parts.map fun xy => (b + xy.1,b + xy.2)

def family (n b : ℕ) (ss : List Switch) (pool : List ℕ) (parts : P) :=
  Low.ports ss ++ (Low.singles (extra n b pool) ++ shift b parts)

def reading (y : P) (v : ℕ) := (digits 512 y.length v).map (nthPair (packed y))

def price (D : ℕ) (ss : List Switch) (p : P) :=
  (p.length+3*ss.length)*D - (linkBill D p + fixedBill D ss)

def checkOrder (D lo hi : ℕ) (ss : List Switch) (y : P) (v : ℕ) : Bool :=
  let p := reading y v
  let fee := price D ss p
  ((bitset (digits 512 y.length v) ||| 1) == 2^(y.length+1)-1) &&
  y.all (fun x => decide (x.1 < W ∧ x.2 < W)) &&
  (lo ≤ fee ∧ fee ≤ hi : Bool) && startTest D fee ss p

theorem checkOrder_spec {D lo hi v : ℕ} {ss : List Switch} {rest : P}
    (hD : D ≠ 0) (hw : Subset.Covers (ws ss) lo hi)
    (h : checkOrder D lo hi ss (Low.ports ss ++ rest) v = true) :
    ∃ p, List.Perm p (ss.flatMap Switch.diag ++ rest) ∧ links p = 0 := by
  let y := Low.ports ss ++ rest
  let p := reading y v
  simp only [checkOrder, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hbit,hsmall⟩,hr⟩,ht⟩ := h
  have hp : p.Perm y := by
    unfold p reading
    have hh := (bitset_perm _ _ (digits_length 512 _ v) hbit).map (nthPair (packed y))
    rw [nthPair_map y hsmall] at hh
    exact hh
  obtain ⟨mask,hmask⟩ := hw _ hr.1 hr.2
  obtain ⟨hs,hpaid⟩ := start_spec hD ht
  have hz : links p + baseSum ss + (sweight (ws ss) mask : ℚ) / D = 0 := by
    rw [hmask]
    have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    change (D : ℚ) * (links p + baseSum ss) + price D ss p = 0 at hpaid
    field_simp
    linarith only [hpaid]
  exact applySwitch D rest ss mask hs p hp hz

def checkMany (D lo hi n : ℕ) (ss : List Switch) (pool : List ℕ) (parts : P) :
    ℕ → List ℕ → Bool
  | _, [] => true
  | b, w::ws =>
    checkOrder D lo hi ss (family n b ss pool parts) w &&
    checkMany D lo hi n ss pool parts (b+1) ws

theorem checkMany_spec {D n b : ℕ} {q : Subset.Layers} {ss : List Switch}
    {pool : List ℕ} {parts : P} {words : List ℕ}
    (h₀ : fixedCheck n D q ss pool = true)
    (h : checkMany D q.lo q.hi n ss pool parts b words = true)
    {i : ℕ} (hn : n ≤ b) (hi : b ≤ i) (hi' : i < b + words.length) :
    Connections i parts := by
  induction words generalizing b with
  | nil => simp at hi'; omega
  | cons w words ih =>
    simp only [checkMany, Bool.and_eq_true] at h
    rw [List.length_cons] at hi'
    by_cases he : i = b
    · subst i
      simp only [fixedCheck, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h₀
      obtain ⟨⟨⟨⟨hD,hq⟩,hc⟩,hl⟩,hbit⟩ := h₀
      have hw : Subset.Covers (ws ss) q.lo q.hi := by rw [hq]; exact q.spec hc
      obtain ⟨p,hp,hz⟩ := checkOrder_spec hD hw h.1
      refine ⟨p,?_,hz⟩
      have hinit := bitset_perm _ _ hl hbit
      have hperm : (ss.flatMap labels ++ extra n b pool).Perm (List.range' 1 b) := by
        rw [extra, ← List.append_assoc]
        have hh := hinit.append_right (List.range' (1+n) (b-n))
        rw [List.range'_append_1, Nat.add_sub_of_le hn] at hh
        exact hh
      have hm : (ss.flatMap Switch.diag ++ Low.singles (extra n b pool)).Perm
          (Low.singles (List.range' 1 b)) := by
        rw [← flat_singles]
        unfold Low.singles
        rw [← List.map_append]
        exact hperm.map _
      rw [← List.append_assoc] at hp
      exact hp.trans (hm.append_right _)
    · exact ih h.2 (by omega) (by omega) (by omega)

end Sun.Bottom
end

/- Super -/
section

namespace Sun.Bottom
open Sun.Low

def endsOf (p : P) : Pt := ((p.headD (0,0)).1, (p.getLastD (0,0)).2)

theorem one_insertion (p u v : P) (hp : p ≠ []) :
    links (u ++ (p ++ v)) = links p + links (u ++ endsOf p :: v) := by
  have aux : links (p ++ v) = links p + links (endsOf p :: v) := by
    cases v with
    | nil => simp [links]
    | cons y v =>
      rw [Low.links_append hp (by simp), links]
      simp only [endsOf, List.headD_cons]
      abel
  by_cases hu : u = []
  · simpa [hu]
  have hn : p ++ v ≠ [] := by simp [hp]
  have he : ((p ++ v).headD (0,0)).1 = (endsOf p).1 := by
    cases p with
    | nil => contradiction
    | cons x p => rfl
  rw [Low.links_append hu hn, Low.links_append hu (by simp), aux, he, List.headD_cons]
  abel

theorem insert_spine {p rest q : P} (hp : p ≠ []) (hq : q.Perm (endsOf p :: rest)) :
    ∃ u, List.Perm u (p ++ rest) ∧ links u = links p + links q := by
  have hm : endsOf p ∈ q := hq.mem_iff.mpr (by simp)
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
  have hrest : (u ++ v).Perm rest := (List.perm_middle.symm.trans hq).cons_inv
  exact ⟨_, (List.perm_append_comm_assoc u p v).trans (hrest.append_left p), one_insertion p u v hp⟩

def fringe (n r : ℕ) (parts : P) :=
  Low.singles (List.range' (1+n) r) ++ shift (n+r) parts

def orderTest (D lo hi old radix : ℕ) (Y : P) (v : ℕ) : Bool :=
  let ord := digits radix Y.length v
  let p := ord.map (nthPair (packed Y))
  let new := old + Y.length*D - linkBill D p
  ((bitset ord ||| 1) == 2^(Y.length+1)-1) &&
  Y.all (fun x => decide (x.1 < W ∧ x.2 < W)) && smooth D p &&
  (lo ≤ new ∧ new ≤ hi : Bool) && (linkBill D p + new == old + Y.length*D)

theorem orderTest_spec {D lo hi old radix v : ℕ} {Y : P}
    (hD : D ≠ 0) (hY : Y ≠ []) (h : orderTest D lo hi old radix Y v = true) :
    ∃ p : P, p.Perm Y ∧ ∃ new : ℕ, lo ≤ new ∧ new ≤ hi ∧
      (D : ℚ) * links p + new = old := by
  let p := (digits radix Y.length v).map (nthPair (packed Y))
  simp only [orderTest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hbit,hsmall⟩,hs⟩,hr⟩,ht⟩ := h
  have hp : p.Perm Y := by
    have hh := (bitset_perm _ _ (digits_length radix _ v) hbit).map (nthPair (packed Y))
    rw [nthPair_map Y hsmall] at hh
    exact hh
  have hne : p ≠ [] := by intro hx; rw [hx] at hp; exact hY (by simpa using hp)
  let fee := old + Y.length*D - linkBill D p
  refine ⟨p,hp,fee,hr.1,hr.2,?_⟩
  change linkBill D p + fee = old + Y.length*D at ht
  have hq := congrArg (fun x : ℕ => (x:ℚ)) ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, linkBill_spec hD p hne hs, hp.length_eq] at hq
  linarith only [hq]

theorem topup {D lo hi fee n r radix v : ℕ} {ss : List Switch} {p parts : P}
    (hD : D ≠ 0) (hs : ∀ s ∈ ss, Switch.valid D s)
    (hw : Subset.Covers (ws ss) lo hi)
    (hv : spine ss n p) (hp : paid D fee (baseSum ss) p) (hne : p ≠ [])
    (ht : orderTest D lo hi fee radix (endsOf p :: fringe n r parts) v = true) :
    Connections (n+r) parts := by
  obtain ⟨q,hq,new,hlo,hhi,he⟩ := orderTest_spec hD (by simp) ht
  obtain ⟨z,hz,hlink⟩ := insert_spine hne hq
  obtain ⟨mask,hm⟩ := hw new hlo hhi
  have hw' : links z + baseSum ss + (sweight (ws ss) mask : ℚ) / D = 0 := by
    rw [hm, hlink]
    unfold paid at hp
    have h0 : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    field_simp
    linarith only [hp,he]
  obtain ⟨V, hv, h₀⟩ := hv
  have hz' : z.Perm (Low.ports ss ++ (Low.singles V ++ fringe n r parts)) := by
    rw [← List.append_assoc]
    exact hz.trans (hv.append_right _)
  obtain ⟨l,hl,hzero⟩ := applySwitch D _ ss mask hs z hz' hw'
  refine ⟨l, ?_, hzero⟩
  change l.Perm (ss.flatMap Switch.diag ++ (Low.singles V ++ fringe n r parts)) at hl
  rw [← flat_singles, fringe, ← List.append_assoc, ← List.append_assoc] at hl
  unfold Low.singles at hl
  rw [← List.map_append, ← List.map_append] at hl
  have h₁ := h₀.append_right (List.range' (1+n) r)
  rw [List.range'_append_1] at h₁
  exact hl.trans ((h₁.map _).append_right _)

def plan (D lo hi r radix : ℕ) (parts : P) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | (v,a)::as, n, m, z, fee =>
    let i := a % 4096
    let j := a / 4096 % 4096
    let k := a / 16777216 % 4096
    let new := nextFee D fee z i j k (n+1)
    orderTest D lo hi fee radix ((first z,last m z) :: fringe n r parts) v &&
      legal m i j k && checkCut D fee new z i j k (n+1) &&
      plan D lo hi r radix parts as (n+1) (m+1) (changeCode z (n+1) i j k) new

theorem plan_spec {D lo hi n r radix fee : ℕ} {ss : List Switch}
    {p parts : P} {rows : List (ℕ × ℕ)}
    (hD : D ≠ 0) (hs : ∀ s ∈ ss, Switch.valid D s)
    (hw : Subset.Covers (ws ss) lo hi) (ht : n + rows.length < W)
    (hf : smallFields p) (hv : spine ss n p) (hp : paid D fee (baseSum ss) p)
    (hr : plan D lo hi r radix parts rows n p.length (packed p) fee = true)
    {i : ℕ} (hi : n+r ≤ i) (hi' : i < n+r+rows.length) :
    Connections i parts := by
  induction rows generalizing p n fee with
  | nil => simp at hi'; omega
  | cons a rows ih =>
    obtain ⟨v,c⟩ := a
    simp only [List.length_cons] at hi' ht
    simp only [plan, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨hord,hleg⟩,hcut⟩,hr⟩ := hr
    by_cases hn : i = n+r
    · subst i
      have hne : p ≠ [] := by
        simp only [legal, decide_eq_true_eq] at hleg
        intro hx; rw [hx, List.length_nil] at hleg; omega
      rw [first_spec hf hne, last_spec hf hne] at hord
      exact topup hD hs hw hv hp hne hord
    obtain ⟨q,hq,hpack,hf',hp'⟩ :=
      change_spec hD (by omega : n+1 < W) rfl hf hp hleg hcut
    have hlen : q.length = p.length+1 := hq.length_eq
    rw [hpack, ← hlen] at hr
    exact ih (by omega) hf' (spine_step hv hq) hp' hr (by omega) (by omega)

theorem launch {D n v r radix : ℕ} {ss : List Switch} {pool : List ℕ} {p parts : P}
    {q : Subset.Layers} {rows : List (ℕ × ℕ)}
    (h : beginTest n D v q ss pool p [] = true)
    (ht : n + rows.length < W)
    (hr : plan D q.lo q.hi r radix parts rows n p.length (packed p) v = true)
    {i : ℕ} (hi : n+r ≤ i) (hi' : i < n+r+rows.length) :
    Connections i parts := by
  simp only [beginTest, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,
    List.isSubperm_iff, List.all_eq_true, run, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD,hq⟩,hw⟩,_⟩,_⟩,h1⟩,h2⟩,h3⟩,h4⟩,hf⟩,h5⟩ := h
  obtain ⟨hs,hp⟩ := start_spec hD h5
  have hv : spine ss n p :=
    ⟨pool,h4.perm_of_length_le h3.le,bitset_perm _ _ h1 h2⟩
  have hc : Subset.Covers (ws ss) q.lo q.hi := by rw [hq]; exact q.spec hw
  exact plan_spec hD hs hc ht hf hv hp hr hi hi'

end Sun.Bottom
end

/- ContractProof -/
section

namespace Sun.Contract

open Sun.Low Sun.Bottom Sun.Crown

def splitArcs : P → P
  | [] => []
  | [_] => []
  | p :: q :: r => (p.2,q.1) :: splitArcs (q :: r)

def relabel (b : ℕ) (p : Pt) := (b+p.1, b+p.2)

theorem split_cost (b : ℕ) (p : P) :
    links (shift b p) = ((splitArcs p).map (fun e => wt (b+e.1) (b+e.2))).sum := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons c p =>
      change wt (b+a.2) (b+c.1) + links (shift b (c :: p)) =
        wt (b+a.2) (b+c.1) + ((splitArcs (c :: p)).map _).sum
      rw [ih]

theorem shift_ends (b : ℕ) (p : P) (hp : p ≠ []) :
    endsOf (shift b p) = relabel b (endsOf p) := by
  unfold endsOf shift
  simp only [List.getLastD_eq_getLast?, List.getLast?_map, List.headD_eq_head?, List.head?_map]
  cases h : p.getLast? with
  | none => exact (hp (List.getLast?_eq_none_iff.mp h)).elim
  | some _ =>
    cases p with
    | nil => contradiction
    | cons => rfl

theorem merge (ps : List P) (rest p : P) (hne : ∀ q ∈ ps, q ≠ [])
    (hp : p.Perm (ps.map endsOf ++ rest)) :
    ∃ l : P, l.Perm (ps.flatten ++ rest) ∧ links l = (ps.map links).sum + links p := by
  induction ps generalizing rest p with
  | nil => exact ⟨p,hp,by simp⟩
  | cons q qs ih =>
    have he := hne q (by simp)
    rw [List.map_cons, List.cons_append] at hp
    obtain ⟨u,hu,hlu⟩ := insert_spine he hp
    have hv := hu.trans (List.perm_append_comm_assoc _ _ _)
    obtain ⟨l,hl,hll⟩ := ih _ _ (fun w hw => hne w (by simp [hw])) hv
    refine ⟨l, ?_, ?_⟩
    · rw [List.flatten_cons, List.append_assoc]
      exact hl.trans (List.perm_append_comm_assoc _ _ _)
    · rw [hll, hlu, List.map_cons, List.sum_cons]
      abel

def orderOK (v : P) (S : List (List ℕ)) : Bool :=
  let q := S.flatten
  (q.length == v.length) && ((bitset q ||| 1) == 2^(v.length+1)-1) &&
    v.all (fun p => decide (p.1 < W ∧ p.2 < W))

def reorder (v : P) (S : List (List ℕ)) : List P :=
  S.map (List.map (nthPair (packed v)))

theorem reorder_spec (v : P) (S : List (List ℕ)) (h : orderOK v S = true) :
    (reorder v S).flatten.Perm v := by
  simp only [orderOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have hp := (bitset_perm _ _ h.1.1 h.1.2).map (nthPair (packed v))
  rw [List.map_flatten, nthPair_map v h.2] at hp
  exact hp

def okGap (D a b : ℕ) : Bool := decide (a ≤ b) || (D % (a-b) == 0)

def toll (D : ℕ) (e : Pt) := D / (e.1-e.2)

def checkGroup (D : ℕ) (g : P) : Bool :=
  let s := (g.headD (0,0)).1 + (g.headD (0,0)).2
  g.all (fun p => (p.1+p.2 == s) && okGap D p.1 p.2 && okGap D p.2 p.1) &&
  ((g.map (toll D)).sum == (g.map fun e => toll D e.swap).sum)

theorem quota (D a b : ℕ) (h : b < a) (hc : okGap D a b = true) :
    (D:ℚ) * (1 / ((a:ℚ)-b)) = ((D / (a-b) : ℕ) : ℚ) := by
  have hh : D % (a-b) = 0 := by simpa [okGap, Nat.not_le_of_gt h] using hc
  have ha : (a:ℚ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  rw [← mul_div_assoc, mul_one, div_eq_iff ha, ← Nat.cast_sub h.le,
    ← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hh)]

theorem price_gap (D : ℕ) (p : Pt)
    (h₁ : okGap D p.1 p.2 = true) (h₂ : okGap D p.2 p.1 = true) :
    (D:ℚ) * (1 / ((p.1:ℚ)-p.2)) = (toll D p : ℚ) - (toll D p.swap : ℚ) := by
  obtain ⟨a,b⟩ := p
  simp only [toll, Prod.swap] at *
  rcases lt_trichotomy b a with h | h | h
  · rw [quota D a b h h₁, Nat.sub_eq_zero_of_le h.le, Nat.div_zero, Nat.cast_zero, sub_zero]
  · subst a
    simp
  · rw [← neg_sub (b:ℚ) (a:ℚ), div_neg, mul_neg, quota D b a h h₂,
      Nat.sub_eq_zero_of_le h.le, Nat.div_zero, Nat.cast_zero, zero_sub]

theorem zero_group (D : ℕ) (hD : D ≠ 0) (g : P) (h : checkGroup D g = true) :
    balanced g := by
  simp only [checkGroup, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine atom _ (fun p hp => (h.1 p hp).1.1) ?_
  have aux (l : P) (hl : ∀ e ∈ l, e ∈ g) :
      (D:ℚ) * (l.map fun p => (1:ℚ)/((p.1:ℚ)-p.2)).sum =
      ((l.map (toll D)).sum : ℚ) - ((l.map fun e => toll D e.swap).sum : ℚ) := by
    induction l with
    | nil => simp
    | cons e es ih =>
      have he := h.1 e (hl e (by simp))
      specialize ih (fun x hx => hl x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, mul_add, price_gap D e he.1.2 he.2, ih, Nat.cast_add]
      abel
  have hzero := aux g (fun _ h => h)
  rw [h.2, sub_self] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hD)

def check (v target : P) (paths groups : List (List ℕ)) (D : ℕ) : Bool :=
  let ps := reorder v paths
  let E := ps.flatMap splitArcs
  (D != 0) && orderOK v paths && ps.all (fun p => !p.isEmpty) &&
    (ps.map endsOf == target) && orderOK E groups &&
      (reorder E groups).all (checkGroup D)

theorem expand {v target : P} {paths groups : List (List ℕ)} {D : ℕ}
    (h : check v target paths groups D = true) (b : ℕ)
    (hc : Connections b target) : Connections b v := by
  let ps := reorder v paths
  let E := ps.flatMap splitArcs
  let f (p : Pt) := wt (b+p.1) (b+p.2)
  simp only [check, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨hD,hpath⟩,hne⟩,hend⟩,hgroup⟩,hzero⟩ := h
  have hg (g : P) (hg : g ∈ reorder E groups) : (g.map f).sum = 0 := by
    have hh := zero_group D hD g (hzero g hg) b 1
    simpa only [one_mul] using hh
  have hz : (E.map f).sum = 0 := by
    rw [← ((reorder_spec E groups hgroup).map f).sum_eq, List.map_flatten,
      List.sum_flatten, List.map_map]
    exact (congrArg List.sum (List.map_congr_left hg)).trans List.sum_map_zero
  have hsum : ((ps.map (shift b)).map links).sum = 0 := by
    rw [List.map_map]
    change ((ps.map fun q => links (shift b q))).sum = 0
    simp only [split_cost]
    rw [← sum_flat]
    exact hz
  have hp : (ps.map (shift b)).map endsOf = shift b target := by
    rw [← hend, List.map_map, shift, List.map_map]
    apply List.map_congr_left
    exact fun p hq => shift_ends b p (hne p hq)
  obtain ⟨p,hp₁,hp₂⟩ := hc
  have hm : p.Perm ((ps.map (shift b)).map endsOf ++
      (List.range' 1 b).map (fun x => (x,x))) := by
    rw [hp]
    exact hp₁.trans List.perm_append_comm
  have hn : ∀ q ∈ ps.map (shift b), q ≠ [] := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    simp [shift, hne p hp]
  obtain ⟨l,hl,hlz⟩ := merge _ _ _ hn hm
  have hv : (ps.map (shift b)).flatten.Perm (shift b v) := by
    have hx := (reorder_spec _ _ hpath).map (relabel b)
    rw [List.map_flatten] at hx
    exact hx
  refine ⟨l, (hl.trans (hv.append_right _)).trans List.perm_append_comm, ?_⟩
  rw [hlz, hsum, hp₂, add_zero]

end Sun.Contract

end

/- Contract -/
section

namespace Sun
namespace Contract

def initial (t : ℕ) :=
  (List.range' 421 420).map (fun x => (x,x)) ++ Sun.ports t

def final0 : List (ℕ × ℕ) := [(86,576),(104,450),(133,2569),(207,237),(209,1359),(213,689),(223,233),(229,2889),(231,2671),(253,845),(265,87),(268,2764),(271,283),(294,508),(302,642),(320,2860),(324,2044),(335,1273),(360,1256),(365,1269),(370,746),(374,488),(389,483),(396,340),(403,2707),(406,1444),(422,422),(435,1737),(436,1058),(438,636),(443,1159),(447,1267),(455,2663),(461,325),(462,626),(470,2746),(472,534),(474,480),(477,739),(485,1329),(492,50),(513,851),(520,1152),(525,2645),(531,691),(539,1849),(560,536),(561,1995),(569,857),(585,859),(596,1966),(601,2099),(611,71),(625,949),(638,2826),(639,1013),(648,648),(651,1549),(669,777),(670,680),(672,890),(675,675),(684,2598),(688,2014),(706,410),(708,1324),(710,650),(726,1234),(729,2869),(733,805),(736,1978),(737,303),(747,599),(761,2051),(764,2834),(765,821),(767,533),(771,1241),(782,434),(783,2883),(794,1400),(795,661),(796,592),(810,210),(811,349),(815,1461),(817,787),(823,705),(825,607),(827,567),(834,1084),(836,836),(839,1095),(864,924),(866,350),(869,1639),(870,1602),(901,1009),(922,482),(940,970),(951,1),(995,147),(1000,1252),(1018,2084),(1030,1582),(1031,801),(1032,1092),(1040,1504),(1049,573),(1055,1277),(1064,1794),(1093,2813),(1097,2585),(1113,1789),(1161,2643),(1166,1804),(1202,678),(1217,1197),(1220,1610),(1232,1154),(1243,2657),(1282,468),(1285,1279),(1286,816),(1289,1317),(1292,1624),(1308,1352),(1316,1288),(1349,1979),(1393,1403),(1401,763),(1425,121),(1436,496),(1460,2592),(1469,345),(1505,1589),(1514,1594),(1528,954),(1529,987),(1562,430),(1564,704),(1618,2626),(1620,144),(1622,2782),(1652,2738),(1658,364),(1692,394),(1733,1691),(1768,584),(1828,804),(1882,1110),(1952,748),(1960,1456),(1990,1600),(2001,217),(2004,1136),(2038,432),(2039,135),(2048,2094),(2056,1192),(2076,1922),(2086,416),(2530,1566),(2535,629),(2545,1439),(2564,2784),(2571,503),(2582,730),(2590,550),(2597,1631),(2613,673),(2621,225),(2646,1276),(2656,1340),(2661,1259),(2662,898),(2669,909),(2675,873),(2676,844),(2683,509),(2685,1575),(2696,2766),(2706,1074),(2713,835),(2718,218),(2735,2775),(2743,2753),(2773,1679),(2779,1831),(2800,1552),(2805,1687),(2851,2629),(2859,587),(2864,544),(2886,2876),(2897,299),(2903,2873)]

def routes0 : List (List ℕ) := [[1067,941,156],
[1392,30],
[442,822,622,1171,1422,409,424],
[491],
[566,1449,225,722,1396,1246,161,29,245,85,674,21,117,47,427,734,478,1181,605,1182],
[1466,1253,1133,552,1262,1353,434,727,365,269],
[1266],
[616,673,671],
[641,789,1076,632,1255,1145],
[615,736,731,1463],
[1440,233,781,952,955,1078,1360,878,303,949,967],
[590,586,380,516,360,537,1054,755,1232,577,995,1098],
[1415],
[765,525,820,817,497,498,1197,922,1048,1065,84,499,798,848,184,88],
[990,1240,182,302,456,1385,150,935,110,38,1214,188,1372,1274,162,74,40,814,94,523,866,720,469,535,410,58,663,945,1390,928,662,222],
[665,122,166,1150,210,1289,402,542,521,846],
[1315,802,807,579,1314,1307,312,236,36,234,1170,646,468,455,1151,1233,768,1288,1104,1309,1000],
[965,261,173,1433],
[514,858,404,1334],
[914,49,1027,634,635,1183],
[989,933,370,1066,326],
[664,934,1002,754,1386,1302,96,68],
[839,63],
[864],
[1139,1365,795,11,91,1398],
[1114,196,280,394,314,104,461,148,594,502,1013,582,1275,1220,1291,1287,1167,1383,987,1113,578,1056,170,939,760,226,1389,1394,1227,581],
[2],
[15,645,694,1177,1175,554,678,684,695,689,824,893,1431,1428,1462,1470,213,293,841,837,904],
[16,1115,763,501,465,1016,142,986],
[18,56,216],
[23,1135],
[27,970,474,349,1137,1130,1033],
[35,445],
[41,73,480,1268,1423,490,151,211,101,440,690],
[42,106,206],
[50,320,647,1223],
[52,1158,541,408,108,276,330,364,112,358,318,66,114],
[54,1391,1344,709,1102,1331,938,138,1046,1199,1290,120,60],
[57,17,1349,889,882,1179,550,639,964,319],
[65,906,265,369,825,1370,45,614,1464,51,475,1086,155,337,1438,97,483],
[72,92,212,993],
[93,740,838],
[100,865,144,849,860],
[105,617,437,115,1414,33,1038,1251,1435,428,413,361,1437,679,1403,1354,1084,570],
[111,1089,844,221,53,834,311,871,271],
[119,436,1443,325,741,273,1187,1191,742,836,881,726,682,602],
[140,704,406,116],
[141,564,333,297,683,626],
[149,568,1247,87,195,59,788],
[165,123,223,1413],
[176,146,26,1060,1345,1118,983,1230,976],
[181,291,950],
[191,425,1193,1406,1254,1436,335,1093],
[205,737],
[218,1272],
[219,1461],
[228],
[231,629,1184,1430],
[249,357],
[250,1374,260],
[252,132,174,988],
[255],
[264,44,128,924],
[268,1305,508,504,809,1152,98,248,272,655,660,529,507,518,1018,1017,530,1051],
[286,186,714],
[288,204,78,158,764,1216,540,1221,1166,1053,1237,134,539,796,446,1154,658,292,262,82,190,715,458],
[290,230],
[306,1292,1234],
[309,399,71,127,628,636,379,1040,430,1126,1131,953,963,125,13,1421],
[313,289,217,385],
[316,576],
[317,1358,1095,1071,890],
[327,99,179],
[341,203,143,1417,421,1429,1427,435,826,1455,633,1420,295,75,1411,1250,1363,875],
[344,992,748,1222],
[345,1459,401],
[347,842,113],
[351,1259],
[362,666,14],
[363,331,169,1424,133,19,621,821,823,1346],
[374,668,454,857,854,851,1007],
[375,299,1081,95,235,1412,1263,562,241],
[376,818,812,803,515,496,300,336,6,517,334,202,242,591,172],
[390,944,1218,1271,22,759,1204,1217,1211,126,90,1284,1379,1160,1228,1155,766],
[391,121,201,69,239,1439],
[395,563,898,1369,638,479,884,439,129,681],
[397,367],
[403,1176,631,1410,199,1090,1138,259,1083,835,743,321,285],
[405,492,958,1080,1035,301,175,131,67,187],
[407,1186,555,1267,159,387,7,183,1077,609,1195,489,729,1446,899,1444,608,792,1075,885,1402,1256,1252,1434,103,1074,371,887,828,305,215,147],
[414,214,1111],
[416],
[419,107,355,279,39,968,960],
[513],
[538,859,200,1338,752,1200,1202,757,64,154,46,588,1164],
[913,243,1188,1192,886,1355,876,888,553,612,738,1190,873,1173,237,1265,1092,1347,1123,644],
[1388,220,806,1103,982,1168,342,102,366,398,1295,1215,1219],
[613,604,606,611],
[1063,62],
[587],
[1362,383,1072,774,693,393,1432,1404,618],
[1087,423,623,642],
[1112,1050,168,324,244,936,1109],
[1161,1157,650],
[761,270,1395,1294,1313,510,500,532,304,815,810,519,1282,503,1105],
[1361,1367,880,3,381],
[511],
[711,1106],
[561,1454,900,1036,153],
[786,778,783],
[1011,232,1010,653,536,1378],
[610,1445,109,915,197,558,910,833,1418,1397,1419,676,686,9,207,1129,1132,426,1368,1088,687,675,81,1465,547],
[1460,481,1045,918,494,557,1041,1249],
[560,389,1467,438,1453,1257,775,830,909,551,957,954,433,1028,1039,31,229,1407,728],
[485,903,487,625,1399,1044,1409,177,257,1125,495],
[710,1328],
[534,418,258],
[559],
[459,528,1241,1169],
[1009,1327,254,1212,378,1235],
[1134,1351,607,1405,1401,620,598,601,373,1468,1023,840,791,5,845],
[758,1229,1058,1236,1377,1381,1320,1296,48],
[733,1037,1034,1408],
[533,396],
[908],
[708,1062,451,192,868,340,1324,20,1323,698,697,1047,1068,194,350,661,651,1231,589,346,575,1120,1064,572,256,4,1321,1340,1329,457,463,1004,856,420,505,1343,1019],
[1308,852,811,978,932],
[1008],
[1457,1452,784,482,1091,1082,1026,776],
[432],
[907,193,343],
[732,901,275,1451,1458,779,77,1469,912,725,1442],
[931,527,870,544,512,716,652,656,927,1276,1201,1101,1061,386,76],
[706,713,524,1318,1299],
[556,1426,1032,843,1359,643,1348,777,227,962,171,1189],
[1031,877,1079,477,685,677,1456,735,599,157,596,1143,1030],
[1055],
[580,1070,1116,8,1382,294,1375,1387],
[780,61,281,353,431,680,1180,627,637],
[980,1306,816,1146,10],
[805,284],
[770],
[520,861,867],
[545,1393,1057,1159,1148,1147],
[1020,392,450,749,1273,573,973],
[1245,998,847,522,338,298,332,152,996,571,1014],
[804,984,452,667,707,1003,1207,282,1213,1283,930,705,712,1317,1322,1119,1107,762,352,1239],
[829],
[853,526,1205,701,1337,388,164],
[453,862,751,531,813,384],
[977,985,543,160,585,1108,1300,1210],
[1376,1278,1297,240,328],
[1001,1006],
[1226,356,999,467,869],
[476,961,1127,956,1352,135,493,721,37,307,247,739,137,185,441],
[1301,1281,1310,1303,1209,767,1384,464,118,308,659,348,1311,180,372,808,460],
[750,274,592,974,1165,12],
[1350,1258,329,1441,422,251,1366,471,1172,1073,548,892],
[700,717,400,1341,925],
[1325,1335,584],
[850,34,1242,246,198,1163,1279,1162,1069,1153,1326,1012,296,224,80,940,994,266,975,855,657,703,1332,702],
[1100,412,382,1206,1052,595,648,448,1298,971,593,1339],
[1149,1293,1110,756,926,470,943,1208,1280],
[1174,209],
[724,1450,831],
[449,574,136,447,797],
[874,793,772,443,1042,1021,1121,83],
[1224,238,310],
[1099,70,670,699,1243,86,130],
[1024,894],
[1194,1025,253],
[794,567,619,1260,1142,691,917,782,411,484,827,920,549,569,902,486,916],
[769,1277,583],
[819,1005,1225,981,654,1380,1312,1333],
[919,1185,895,891,43,1140,25,832,1178,883,959],
[1244,801,506,1156,942,669,1336,1203,979,1238],
[1269,905,429,79,339,1364,879,1085,488],
[1094,688],
[1319,800,24,799,1316,1015,208,1304,509,863],
[1144,1136,1356,603,189,89],
[744,1357,323,640,624,1124,163,55,145,377,417,1043,267,287,315,473,444,951,1141,283,1416,630],
[923],
[1198,747,1049,278,1286],
[723,472,966,359,415],
[1373,1097,991],
[773,947],
[1248],
[597,1447,692,896,565,969],
[1022,785,1128],
[997,32,1342,462,929,1285,753,1059,1330],
[672,787,263,1400,1261,1425,1029],
[1122,277,1,600,745],
[946,167],
[921,1196,972,746,696,719,718,649,368,178,322,354,937,466,1117,1096,28,124],
[1371],
[546,897,948,872,1448,911,730,1270,139,1264,790],
[771]]

def bundles0 : List (List ℕ) := [[699,281,1044],
[1260,1126,1088],
[86,953,668],
[823,501,1251],
[780,987,820],
[622,813,520],
[308,529,440],
[446,223,1192],
[824,1266,502],
[1074,43,970],
[249,245,988],
[656,31,102],
[591,693,521],
[163,1078,912],
[167,1037,1200],
[786,62,541],
[764,838,935],
[420,1180,1050],
[396,367,197],
[1098,995,595],
[48,121,636],
[303,1068,1259],
[1173,1130,231],
[802,1234,1219],
[651,1046,76,74],
[617,886,725],
[238,99,1040],
[847,164,283],
[713,990,413],
[399,1096,782],
[487,861,704],
[692,148,918],
[630,1195,448],
[1163,928,679],
[1077,138,956],
[1083,554,96],
[215,453,672],
[1267,1218,808],
[616,362,937],
[686,973,403],
[1129,510,600],
[385,89,532],
[642,1238,1123],
[1213,196,676],
[466,1188,1170],
[737,190,831],
[213,753,1271],
[166,1069,382],
[366,1015,548],
[458,217,45],
[565,253,1209],
[528,1058,659],
[305,275,673],
[154,723,1007],
[791,451,837],
[290,1141,670],
[21,455,574],
[577,220,376],
[256,109,1095],
[660,108,1021],
[943,794,471],
[842,961,821],
[614,1059,378],
[874,1138,1062],
[244,613,633],
[1189,400,79],
[405,439,1067,612],
[1272,94,1207],
[476,372,664],
[1179,225,799],
[68,1211,273],
[430,500,123,1247],
[843,398,349],
[1039,239,801],
[415,374,1022],
[507,792,310],
[182,933,1168],
[568,513,913],
[1005,863,499],
[408,716,1036],
[302,165,22],
[1159,27,1009],
[411,1107,412],
[772,369,726],
[721,484,750],
[1157,1245,8],
[432,867,122],
[228,277,1199],
[149,433,921],
[6,1264,1045],
[1140,1270,179],
[422,649,620],
[26,700,56],
[749,1026,286],
[457,1202,459],
[957,319,210],
[1201,434,1012],
[1132,180,954],
[392,257,120],
[341,516,857],
[619,285,637],
[738,1113,209],
[33,999,57],
[1155,25,741],
[882,881,626],
[192,655,819],
[113,562,1161],
[1183,965,124],
[483,279,1222],
[712,958,607],
[566,340,736],
[892,143,839],
[551,61,255],
[229,131,969],
[243,1043,489],
[1184,610,748],
[920,278,198],
[172,1013,1051],
[926,967,869],
[52,603,478],
[461,193,781],
[115,1016,503],
[555,590,295],
[75,949,1103,5],
[845,1143,423],
[717,181,1048],
[710,159,438],
[777,979,135],
[1167,1144,1228],
[783,884,424],
[221,1152,818],
[688,90,147],
[142,715,1225],
[635,900,313],
[129,1114,112],
[300,316,371],
[153,1054,445],
[1165,865,1253],
[214,375,745],
[152,474,1108],
[639,1099,1042],
[985,689,69],
[137,475,15],
[435,1011,222],
[903,904,334],
[597,1133,1115],
[814,924,133],
[325,206,12],
[388,407,744],
[925,929,242],
[778,355,560],
[35,1239,910],
[494,259,480],
[1255,587,575],
[66,789,932],
[24,481,19],
[468,364,404],
[891,42,1010],
[419,98,187],
[543,711,1105],
[756,1235,797],
[84,247,1056],
[1,343,1127],
[1063,701,1254],
[667,345,1244],
[536,1232,663],
[333,722,168],
[53,983,650],
[946,646,727],
[1030,981,410],
[1124,1148,10],
[875,105,80],
[47,386,151],
[746,759,470],
[854,866,216],
[641,118,936],
[202,690,944],
[793,652,671],
[1014,416,648],
[653,624,212],
[178,535,136],
[948,1265,971],
[191,1121,1001],
[383,91,747],
[1248,1249,13],
[834,1120,909],
[680,291,835],
[261,443,1125],
[812,1156,1055],
[916,265,817],
[519,1033,71],
[292,150,526],
[724,570,1187],
[356,1053,840],
[1250,955,14,1109],
[1093,728,251],
[757,993,1224],
[1024,352,339],
[578,146,449],
[846,406,1052],
[1060,816,1089],
[1061,460,1035],
[545,880,1000],
[46,968,611],
[93,294,1057],
[556,784,1104],
[199,51,1246],
[162,919,775],
[7,1086,39],
[1205,70,522],
[544,1065,915],
[59,1028,128],
[379,733,1194],
[859,1038,233],
[110,898,1176],
[807,972,318],
[270,1181,41],
[327,267,111],
[1092,694,996],
[588,567,1090],
[669,609,280],
[561,661,227],
[788,601,464],
[1186,1076,391],
[773,917,504],
[1018,1269,752],
[126,760,169],
[871,20,593],
[876,844,890],
[604,1158,809],
[964,634,539],
[1162,63,849],
[1185,1145,55],
[246,2,572],
[638,870,211],
[1229,989,826],
[1084,81,1047,945],
[428,85,158],
[205,282,677],
[509,174,365],
[1196,631,157],
[740,226,338],
[1273,493,490],
[984,687,9],
[252,486,1220],
[800,311,357],
[160,709,1097],
[678,1085,822,940],
[512,18,571],
[421,3,1117],
[527,862,441],
[785,114,1160],
[883,860,1226],
[284,293,586],
[803,761,1261],
[417,682,298],
[605,1240,836],
[1027,765,841],
[706,1174,350],
[855,829,397],
[515,514,643],
[1025,465,895],
[360,418,342],
[332,585,1252],
[393,580,702],
[1190,237,594],
[1150,469,304],
[905,769,1223],
[1147,707,896],
[1006,879,608],
[1197,351,599],
[1221,1214,463],
[87,868,872],
[885,828,301],
[1017,754,1203],
[856,908,681],
[322,974,1122],
[1243,832,312],
[592,106,1178],
[161,472,553],
[623,1153,104],
[805,482,77],
[83,436,1230],
[402,729,497],
[1175,184,934],
[1227,1003,1215],
[1081,508,534],
[994,976,698],
[1020,1004,645],
[598,477,38],
[550,395,877],
[1182,767,72],
[40,525,1008],
[982,1072,1002],
[582,361,337],
[1082,203,531],
[264,276,119],
[32,289,358],
[268,296,97],
[373,755,950],
[978,1142,1242],
[156,49,878],
[50,125,82],
[1263,498,60],
[387,54,1070],
[444,581,1191],
[452,907,647],
[437,144,140],
[34,602,329],
[297,155,858],
[1258,381,537],
[321,1217,230],
[902,347,359],
[523,951,271],
[927,563,1110],
[1100,1193,771],
[615,606,546],
[742,88,889],
[67,1135,911],
[479,250,894],
[952,354,730],
[708,776,1268],
[547,632,58],
[1079,1198,299],
[331,17,219],
[37,288,1128],
[1080,330,1049],
[564,235,665],
[208,1172,1106],
[549,132,353],
[336,558,240],
[1166,44,171],
[763,1151,1034],
[922,524,644],
[1032,991,662],
[426,833,485],
[1112,130,657],
[811,189,762],
[853,766,390],
[947,1204,596],
[1237,899,703],
[488,491,29],
[1075,1139,1212],
[540,1118,731],
[317,274,185],
[462,326,798],
[1146,810,224],
[718,768,795],
[409,506,309],
[743,666,719],
[569,511,735],
[695,201,1171],
[830,183,888],
[269,734,1102],
[1256,495,139],
[473,815,1041],
[1257,262,779],
[674,287,1206],
[141,864,1116],
[175,442,195],
[323,36,370],
[170,328,901],
[177,1023,848],
[363,116,538],
[584,691,739],
[1064,1241,1236],
[557,1019,1177],
[248,92,492],
[394,454,254],
[236,966,533],
[683,997,697],
[414,998,941],
[770,897,431],
[675,505,1101],
[654,127,377],
[873,200,1262],
[1154,962,11],
[696,751,518],
[307,530,658],
[1164,324,272],
[467,827,188],
[232,1134,1119],
[975,306,344],
[207,906,931],
[685,804,1071],
[806,348,456],
[977,346,384],
[774,145,1137],
[30,1131,496],
[315,100,517],
[938,1091,117],
[16,589,1216],
[28,576,4],
[1031,963,959],
[552,986,1066],
[78,720,796],
[887,732,23],
[583,447,629],
[628,850,429],
[542,401,103],
[380,625,241],
[851,942,266],
[1233,1136,1087],
[73,1210,134],
[450,1073,335],
[1231,320,1094],
[627,204,939],
[852,640,1149],
[914,64,1111],
[790,65,825],
[758,992,95],
[107,787,425],
[684,1029,930],
[427,368,960],
[923,618,893],
[101,314,1208],
[176,1169,621],
[559,194,218],
[980,234,714],
[263,705,186],
[173,579,260],
[573,258,389]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem checked0 : check (initial 0) final0 routes0 bundles0 24148706049908107789506064839287092220256000 = true := by
  decide +kernel

def final1 : List (ℕ × ℕ) := [(61,819),(82,1850),(88,846),(90,696),(98,1916),(101,1255),(148,166),(164,124),(171,637),(197,349),(215,185),(259,1041),(263,1597),(273,2527),(310,2810),(324,58),(328,686),(332,2766),(361,2663),(376,2014),(384,218),(391,983),(392,2674),(421,2759),(429,1566),(431,431),(435,1527),(449,791),(453,1587),(454,2002),(460,792),(467,2723),(472,122),(473,1979),(477,1261),(478,1102),(487,835),(494,1598),(499,499),(500,550),(507,595),(510,890),(529,1079),(537,2797),(546,538),(551,337),(556,2044),(558,626),(569,689),(582,444),(599,817),(603,2671),(635,137),(641,2555),(652,624),(664,664),(666,834),(681,469),(682,946),(685,685),(688,612),(695,1155),(697,2021),(698,262),(702,1758),(708,914),(719,1051),(724,740),(731,2819),(735,441),(738,718),(739,345),(742,1336),(746,746),(751,1165),(754,706),(756,1318),(757,1713),(760,924),(773,1293),(787,1477),(796,1994),(805,1825),(806,1178),(813,419),(832,1378),(880,2090),(895,1701),(917,350),(928,14),(929,725),(935,1553),(937,2619),(974,438),(1032,1660),(1033,109),(1037,1497),(1049,909),(1099,1779),(1113,711),(1119,1603),(1150,2074),(1157,1573),(1158,404),(1163,687),(1166,428),(1173,1793),(1202,1212),(1214,1506),(1229,1861),(1232,2704),(1251,485),(1285,113),(1294,1574),(1301,831),(1304,1324),(1314,714),(1355,1461),(1357,2877),(1402,1798),(1409,1399),(1415,1419),(1416,828),(1427,767),(1428,536),(1457,1677),(1479,699),(1528,616),(1562,246),(1593,2862),(1599,565),(1626,1668),(1627,955),(1635,627),(1637,713),(1647,1969),(1650,468),(1657,83),(1690,1126),(1692,534),(1695,175),(1714,2754),(1725,17),(1755,709),(1780,2826),(1783,481),(1842,1470),(1895,1445),(1965,1613),(1968,566),(2000,528),(2004,4),(2042,84),(2045,2775),(2054,548),(2535,1123),(2566,1552),(2587,759),(2602,2030),(2637,779),(2639,233),(2646,1638),(2656,2020),(2698,1686),(2703,239),(2710,2708),(2714,2724),(2717,531),(2728,1352),(2735,2705),(2741,1196),(2750,2738),(2758,1296),(2765,2695),(2770,1864),(2781,1385),(2807,2771),(2837,775),(2850,2780),(2881,135),(2886,2876)]

def routes1 : List (List ℕ) := [[604,912,554,399],
[1054,1057,1066],
[853,1199],
[1203,511,662,529,814,467,990,1231,250,995,923,819,1005,356,396,198,390,1059,218,14,110,976,1096,256,855,542,933,1293,1169,658,1376,168,861,537,1379,997,668,457,392,1344,716,272,655,1206,747,531,1333,276],
[1153,1288,60,270,583,406,1051,234,666],
[778,281,782,1121],
[453,712,1053],
[1328],
[952,880,615,1431,1140,1248,301,217],
[902,333,249,99,1351,107,167,1076,484,153,1425],
[777],
[1026,125,1174,893,1356,742,673],
[826,424,614,567,619],
[551,838,95,155,771,831,1078,1360,962,1038],
[1226,1234,760,1160,579,999,28,100,1009,460,660],
[1301,518,1308,368,384,846,991,922,929,944,402,1287,166,1159,1229],
[1101,202,1225,374,364,180,70,266],
[1326,1345,1380,1373,809,388,1332,124,925,154,750,42,763,1201,1212,584,936],
[725,165,737,602,601,437],
[1325,1110,759,1102,1152,1065],
[1300,120,544,1390,977],
[1250,157,89,913,638,1125,1263,788,1029,1191,678,688,27,493,1253,621,295,35,445],
[1000,104,20,1112],
[1,1176,1086],
[9,193,739,1043,840,905,1089,1419,640,645,639,780,1040,874,1035,934,1196,1216,1280],
[11],
[15,918,1465,1180],
[29,239,775,1435,963,1354,491,480,890,629,199,1122,1131,1091,381,371],
[33,1083,1195,1142,872,1416,430,1408,1418,680,677,1075,837,736,485,1353,135,3,956,31,444,965,1080],
[34,758,749,751,142,366,707,1018,1115],
[40,1331,224,252,372],
[47,101,41,494,476,201,405,255,23,1350,561,886],
[52,76,164,380,1322,264,4,1163,62,1388,534,1303,708,242,346,1207,1068,653],
[53,205,721,1455,633,1145,403,1030,790],
[57,596,608],
[58,1242,926,1020,1017,998,807,1305,516,1383,532,541,506,517,1147],
[67,873,1143,1132,415],
[74,710,711,525,863,800,572,1148,924,545,801,78,849,454,987,752,1241,1069],
[79],
[80,284,130],
[87,147,127,1126,75,225,175],
[90,974],
[109,25,1073],
[117,726,181,97,686,735],
[126,16,118],
[131,600],
[136,1320,328,1224,1217,1014],
[138,1279,206],
[149,13,269],
[162,360,594,400,1007,1343,496,1219,1316,1297,160,24],
[179,825,243,483,237,45,475,743,682,675,732,689,795,439,85,161,426,1413,7,1362,1087,1084,637,625,438,552,562,685,1178,1402,397],
[183,63,1137],
[215,247,828],
[221,37,1427,440,892,879,436,609,5,137,550,105,39,888],
[232,515,503,1290,856,420,204],
[244],
[246,414],
[261,1182,1449,606,49],
[262,106,770],
[265],
[268,870,847,92,2,352,192],
[275,379,622],
[277,549,1464],
[278,538,928,302,1277,38,575,184,240,706,717,455,216,84,510,1311,535,1377,798,1117,589,1304,1310,975,937,754,757,358,6,1151],
[282,1391,943],
[288,228,699],
[299,624,643,1129,1359,1134,628,473,676,964,894,883,1399,598,623],
[304,796,1276,1281,648,320],
[311,151,959,785],
[315,21],
[318,46,573,220,298],
[319,1411,1088,1175],
[322,576,746,1116,1220,1273,66,753,1099,1108],
[326],
[331,1032,672],
[334,226,82,10,170,230,330,258,286],
[336,416,1008,667,1233],
[337,325,693],
[340,1321,1329,858,851,867,806,499],
[353,683],
[367,431],
[376,316,590,1070,310,1240],
[385,617],
[386,1156,1167,1274,1046],
[393,129,950],
[412,1244,982],
[1324,766,1282,1215,470,714],
[1249,568],
[1024,1428,1434,613,1459,1335,1327,939,1214,348,464,817,1202,1289,1150],
[869,212,332,704,1002,236,1154],
[1469,565,745,253,223,727,305],
[844,477,435,1261,829,383,1090,618,919,1190,793,783,419,1348,335,203,822,443,1269,896,1452,841,875,626,1406,1268,1423,842,830,642,555],
[1444,1433,1445,1265,876,1187],
[994,465,1055,1064,451,1011,461,651,178,338,86,30,1275,18],
[498,469],
[723,728],
[898,93,185,556,492,481],
[548,1267,139,123,474],
[1022,966,1369,1189,1173,694,566,482,1192],
[547,1041,1141,1368,967,1458,287,953,291],
[1347,263,1414,1039,1044],
[1222,1239],
[1247,1246,605],
[1272,222,650],
[1072,267],
[697,945,32,200,140,698,1049,705,8],
[722,917],
[521],
[646,1006,805,1341,649,931],
[821,1366,1074,489,1422,1441],
[996,148,587,1104,973,1245,1003,1010,1004,1097,1120,274,586],
[1071,632,1470,1430,65],
[733,692,1446,1453,321,1461,1462,903],
[983,1230],
[558,363,958,283,1139,1349,177,411],
[458],
[1283,930,657,1208,370,1227,186,54,294],
[832,845,442,695,607,839,423,1437,1352,955,1454,257,173,241,1123,115,681],
[1432,361,899,1443,674,679,1448,1363,559],
[1232,992],
[1257],
[1082],
[1307,1314,408],
[957,641,1355,235,347],
[507,188,208,1339,1394,116],
[906,1179,488,744],
[881,1171,391,1264,1025,1037,119,71,1358,773,792,1094,882,631,43,197,1451,1172,327,375,279],
[580,1050,44,98,50,350,158,182,1162,1113,463,1013,1001,296,859,1235,659,449,196],
[980,574,767,1100,172,68,718,656,522,56,1334,927],
[730,1270,1404,1135,1209],
[970,231,627,1124,1361,1079,833,1130,1033,227,1396,891,413,145],
[1395,1389,505,1165,1319],
[1420],
[495,441,1442,490,1095,1365,908,303,51,207],
[570,1447,297,1463,774,245,169,684,189,69,121,141,273,83,1266,293],
[895,471,1440],
[1295,48],
[620,616,772,251,211,1405,954],
[1168,1098,1342,971,1392,1198,972],
[818,122,152,12,862,1211,1200,312,808,1146,1166,1157,578,988,1238,1228,398,1204,1284,1278,1271,342,114],
[1193,901,113,740,1183,417,1424,377,1027],
[993,448,519,528,1237,1302,509,300,1223,1067,1221,797,404,156,501,1312,1385,1210,1286],
[1468,229,671,369,159,1177,569,1081,947,285,259,1259,213,472,479,1370,789,968,1457,1466,1194,1045,889,599,916,1255,731,195,784,1034,1410,1128,1415,776,1400,1407,729,351,1184,877,407,969,779],
[1093,564,357,345,907,17,77,1251,289],
[592,1114,1119,1170,577,1060,314,378,210,306,1109,585,1285],
[1417,1421,1426,389,349,546,387,219,871,1042,422,1456,843,433,61],
[942,1291,941,593,1015,260,1378,354,571,1105,715,450,938,1062,979,756],
[791,143,91,171,949,1256,432,1144,1258,329,823,395,1398,271,1401,1412,603,611,904,900,133,824,429,834,427,1438,1429,610,1460,636,1127,1346,103,19,73,55,191,59,951,946,1031,1092,1181,1439,409,691,781],
[690,1021,1364,597,920,1467,897,233,909,794],
[540,248,176,254,1197,765,1106,1158,670,146],
[665,1155,1052,523,36,108],
[1315,848,854],
[539,820,804,815,799,112,1338,504],
[914,1023,1136,1409,635,960],
[664,468,921,1016,595,1118,1306,520,128],
[1188,209,187,1397],
[588,64,292,1019,447,720,144,526,290,940,456,868,1047,1056,1374,1340,1323,1381,530,543,865,1330],
[1138,163,948,1367,421,428,434,738,478,1357,323,339],
[1063,1149,978,764,238,748,866,768,1164],
[687,1403,343,359],
[887,634,884,1028,401,1262,1252],
[762,497,466,696,1393,1107,1205,1296,1317,852,857,816,446,500,811,1103,989,769],
[812,802,524,418,647,362,652,26,96,1313,669,410,703,864],
[1161,985,661,860,810,1372,1218],
[1186,487,1077],
[761,1386],
[536],
[911,910,787,425,313,741,553,612,1254,1436,111],
[1336,502,1309,308,88,280,1382,72,932],
[786],
[836,835,709,713,663,654,1213,102,581,508,1318,719,701,1387,1375,134,394,1058,1243,1048,527,174,981,1371],
[1236,803,1299,513,22,94,214,986],
[1111,1337,512,813,1012,452,132,324,1298,514,850,462,700,194,344,582,382,984,459,702,533],
[1036],
[1061,190,150,1294,1292,755,591],
[1185,560,1085,486,81,630,557],
[885,644,1133,724,563,1450,961],
[1260,307,355],
[935],
[734,317,365,373,309,915,341,827,878],
[1384]]

def bundles1 : List (List ℕ) := [[167,794,793,1244],
[458,566,1189],
[600,42,94],
[472,578,739],
[690,828,1141],
[371,241,567],
[1234,1118,758],
[18,813,687],
[162,1126,1181],
[969,896,441],
[584,345,1149],
[45,490,272],
[182,141,325],
[1108,497,431],
[924,1227,892],
[589,803,1],
[265,785,78],
[17,843,63],
[142,369,1183],
[547,624,1003],
[259,984,884],
[93,658,1200],
[239,164,74],
[1179,1044,1025],
[420,48,562],
[1032,860,601],
[608,1086,1172],
[1256,947,417],
[1284,130,986],
[35,1074,1224],
[858,364,754],
[1248,894,528],
[990,1210,407],
[346,411,1152],
[1160,718,126],
[593,282,159],
[912,1071,1180],
[635,647,410],
[618,1054,1153],
[263,422,1011],
[987,372,260],
[1130,227,234],
[751,616,460],
[470,979,625],
[1018,1016,856],
[612,613,1026],
[1264,507,734],
[744,1198,1217],
[87,994,400],
[521,116,20,222],
[989,262,1042],
[660,274,768],
[75,755,640],
[774,587,65],
[341,37,705],
[481,166,583],
[898,661,103],
[1063,1143,1034],
[1259,1150,476,949],
[1171,276,1279],
[1283,1285,847],
[927,1101,1168],
[489,321,61],
[1275,289,154],
[922,426,177],
[726,564,708],
[449,610,811],
[961,1022,284],
[544,416,54],
[112,1188,1269,982],
[510,312,603],
[599,944,326],
[829,324,780],
[127,442,556],
[720,1233,1272],
[548,290,582],
[91,168,951],
[773,679,585],
[875,805,398],
[308,861,1028],
[1075,340,1261],
[1158,363,1204],
[943,316,917],
[783,435,1135],
[1006,197,976],
[703,649,1132],
[471,801,530],
[466,90,1078],
[696,1142,935],
[998,650,1091],
[1021,863,967],
[881,294,526],
[305,839,124],
[789,249,4],
[1222,1056,174],
[161,1079,761],
[665,970,509],
[457,199,1169],
[545,246,163],
[483,966,176],
[467,443,355],
[1099,221,688],
[343,633,689],
[588,1145,23],
[96,132,1048],
[1187,920,453,1186],
[264,1197,819],
[1064,771,605],
[309,487,866],
[899,534,418],
[21,1015,1050],
[27,722,62],
[98,928,2],
[1000,538,1206],
[1024,1105,955],
[854,331,631],
[1072,70,125],
[831,192,797],
[1191,877,235],
[606,311,1127],
[1273,301,692],
[89,834,815],
[368,1254,796],
[271,654,674],
[68,1076,24],
[1073,287,1036],
[1019,230,169],
[535,873,615],
[1013,332,879],
[330,495,1231],
[224,482,501],
[825,1211,213],
[1123,49,455],
[438,1278,237],
[673,1012,569],
[451,336,41],
[723,778,121],
[945,832,1277],
[1096,868,1008],
[131,270,822],
[637,1055,152],
[539,738,245],
[43,648,1205],
[636,1052,151],
[358,546,479],
[1212,101,1214],
[1057,5,1241],
[84,779,655],
[395,558,1133],
[361,450,804],
[837,617,958],
[711,712,216],
[1136,181,375],
[231,1124,439],
[1128,810,99],
[380,619,1258],
[286,377,232],
[196,55,391],
[786,258,1288],
[414,1080,1236],
[664,223,488],
[753,220,492],
[436,179,777],
[283,524,315],
[1020,634,602],
[314,1185,148],
[256,421,715],
[218,996,474],
[504,1060,157],
[790,1263,670],
[185,1178,735],
[749,883,769],
[536,977,28],
[759,876,621],
[659,563,202],
[255,579,108],
[1286,440,1029],
[119,942,462],
[678,1115,846],
[33,653,891],
[158,153,1030],
[423,701,1199],
[484,914,140],
[1162,366,959],
[183,26,888],
[381,1238,1196],
[964,394,7],
[595,910,733],
[1193,622,267,1242],
[911,329,732],
[560,201,816,1213],
[233,508,354],
[824,717,890],
[1116,1100,1203],
[827,730,1035],
[598,299,693],
[781,826,240],
[77,1232,656],
[228,1267,697],
[695,1230,795],
[972,1088,266],
[117,840,1163],
[1220,676,667],
[683,386,1041],
[29,253,134],
[1176,486,297],
[413,384,818],
[1112,574,957],
[139,570,953],
[1243,39,211],
[978,22,464],
[776,1017,1192],
[118,71,477],
[855,1107,694],
[554,275,1253],
[669,25,1082],
[836,92,1155],
[950,1092,409],
[541,382,1037],
[512,1122,897],
[1247,1002,572],
[592,1229,145],
[1009,102,792,1245],
[916,261,107],
[710,1209,10],
[505,292,1065],
[373,357,926],
[651,190,820],
[770,852,960],
[859,684,461],
[454,1040,149],
[525,1137,1281],
[16,645,173],
[571,434,668],
[244,215,948],
[304,719,40],
[995,870,936],
[533,429,480],
[473,1067,212],
[1257,30,1184],
[208,273,120],
[1276,250,1170],
[867,298,906],
[1004,280,1223],
[485,904,459],
[714,392,475],
[680,19,1007],
[1046,268,109],
[32,681,387],
[320,594,172],
[787,257,1113],
[1114,1027,1010],
[522,254,760],
[11,971,137],
[34,537,885],
[663,1161,1134],
[968,432,412],
[1157,1250,908],
[1005,1109,1146],
[465,428,205],
[206,591,1282],
[516,128,721],
[50,51,762],
[53,740,1085],
[160,348,1084],
[677,946,1106],
[1023,844,666],
[1102,318,503],
[1098,646,849],
[88,551,1262],
[518,513,956],
[1174,900,293],
[886,170,1215],
[300,802,360],
[641,1121,561],
[1062,1287,66],
[251,938,812],
[611,307,452],
[862,614,975],
[156,111,981],
[1031,83,745],
[851,842,985],
[72,933,378],
[1094,798,1093],
[965,1148,782],
[1120,317,1246],
[903,225,408],
[675,833,396],
[609,448,313],
[700,1182,767],
[553,194,931],
[352,1001,9],
[841,433,478],
[869,685,557],
[243,1083,909],
[808,543,791],
[419,729,706],
[671,1167,36],
[203,1081,278],
[1240,514,974],
[370,502,814],
[993,809,1089],
[399,1047,746],
[404,238,217],
[698,64,463],
[527,756,784],
[743,47,171],
[639,853,1014],
[339,347,581],
[540,887,1201],
[766,1154,1235],
[1195,277,559],
[356,150,6],
[359,350,367],
[1221,114,623],
[226,838,100],
[830,175,1225],
[388,707,500],
[764,219,188],
[765,57,1219],
[882,644,1218],
[930,520,338],
[1045,515,143],
[1249,929,905],
[1194,1270,390],
[1061,1117,393],
[630,430,531],
[940,713,1038],
[133,494,247],
[252,937,138],
[973,941,344],
[725,775,95],
[248,580,889],
[13,750,1237],
[498,73,1131],
[204,302,110],
[963,1095,800],
[772,728,291],
[627,1239,445],
[699,549,878],
[1097,1090,1103],
[60,1177,1139],
[56,180,934],
[901,742,351],
[1053,939,845],
[1226,80,1033],
[424,542,568],
[596,1255,178],
[988,880,113],
[662,913,638],
[737,848,322],
[1268,105,919],
[334,342,1147],
[1159,362,184],
[652,1144,1280],
[983,1156,1252],
[519,281,716],
[597,1043,962],
[136,86,468],
[446,1068,626],
[198,207,850],
[365,214,82],
[323,925,402],
[469,46,747],
[915,85,529],
[1190,871,146],
[1039,236,389],
[1119,15,295],
[657,97,67],
[306,552,38],
[427,1208,456],
[727,1265,123],
[69,379,499],
[607,550,1202],
[337,517,788],
[165,383,1173],
[757,1104,1207],
[44,349,807],
[1175,923,895],
[444,144,3],
[1049,335,586],
[52,1051,1110],
[523,1166,1260],
[555,857,1216],
[752,1058,1271],
[195,643,200],
[425,921,620],
[629,628,374],
[999,1125,980],
[12,406,1274],
[1069,736,704],
[187,209,902],
[437,817,632],
[115,447,328],
[31,1266,1138],
[532,1165,155],
[58,511,952],
[1228,14,296],
[799,104,493],
[8,918,748],
[576,191,932],
[303,1059,81],
[835,997,731],
[193,415,186],
[991,992,1151],
[353,189,1066],
[590,577,763],
[229,823,385],
[376,702,210],
[565,327,106],
[310,682,821],
[288,709,147],
[1129,642,907],
[741,865,405],
[954,604,575],
[135,122,1251],
[1289,397,573],
[1087,242,279],
[319,872,1140],
[1111,496,1164],
[1070,686,1077],
[269,806,59],
[506,672,893],
[285,403,691],
[76,724,129],
[333,874,79],
[401,864,491]]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem checked1 : check (initial 1) final1 routes1 bundles1 16909608003931734085458020869345459208210349019434336000 = true := by
  decide +kernel

end Contract

def contracted (t : ℕ) :=
  if t = 0 then Contract.final0 else Contract.final1

theorem uncontract (b t : ℕ) (ht : t < 2)
    (hc : Bottom.Connections b (contracted t)) : Down b (ports t) := by
  have hi : Bottom.Connections b (Contract.initial t) := by
    rcases (show t = 0 ∨ t = 1 from by omega) with h|h
    · subst t
      exact Contract.expand Contract.checked0 b hc
    · subst t
      exact Contract.expand Contract.checked1 b hc
  obtain ⟨p,hp,hz⟩ := hi
  refine ⟨p, ?_, hz⟩
  have he : List.range' (b+421) 420 =
      (List.range' 421 420).map (fun x => b + x) := by
    rw [List.map_add_range']
  rw [low, he, List.map_append, List.append_assoc, List.map_map]
  rw [Contract.initial, List.map_append, List.map_map] at hp
  exact hp

end Sun
end

/- Stem -/
section

namespace Sun.Bottom
open Sun.Low

def Step (D lo hi old : ℕ) (Y : P) :=
  ∃ p : P, p.Perm Y ∧ ∃ new : ℕ, lo ≤ new ∧ new ≤ hi ∧
    (D : ℚ) * links p + new = old

structure Stem (D n₀ N α β a b : ℕ) (ss : List Switch) (q : Subset.Layers) : Prop where
  nz : D ≠ 0
  valid : ∀ s ∈ ss, Switch.valid D s
  cov : Subset.Covers (ws ss) q.lo q.hi
  ok : b - a ≤ q.hi
  take : ∀ n, n₀ ≤ n → n ≤ N → ∃ p fee, spine ss n p ∧ paid D fee (baseSum ss) p ∧
    p ≠ [] ∧ endsOf p = (α,β) ∧ a ≤ fee ∧ fee ≤ b

theorem stitch {D n₀ N α β a b : ℕ} {ss : List Switch} {q : Subset.Layers}
    {parts : P} {n : ℕ}
    (h : Stem D n₀ N α β a b ss q)
    (hl : n₀ ≤ n) (hr : n ≤ N)
    (ht : Step D q.lo (q.hi - (b-a)) a ((α,β) :: shift n parts)) :
    Connections n parts := by
  obtain ⟨p,fee,hv,hp,hne,he,ha,hb⟩ := h.take n hl hr
  obtain ⟨u,hu,new,hlo,hhi,hlink⟩ := ht
  rw [← he] at hu
  obtain ⟨z,hz,hzlink⟩ := insert_spine hne hu
  have hm := h.ok
  obtain ⟨mask,hmask⟩ := h.cov (new+(fee-a)) (by omega) (by omega)
  have hw' : links z + baseSum ss + (sweight (ws ss) mask : ℚ) / D = 0 := by
    rw [hmask, hzlink, Nat.cast_add, Nat.cast_sub ha]
    unfold paid at hp
    have h0 : (D:ℚ) ≠ 0 := by exact_mod_cast h.nz
    field_simp
    linarith only [hp,hlink]
  obtain ⟨V, hv, h₀⟩ := hv
  have hz' : z.Perm (Low.ports ss ++ (Low.singles V ++ shift n parts)) := by
    rw [← List.append_assoc]
    exact hz.trans (hv.append_right _)
  obtain ⟨l,hl,hzero⟩ := applySwitch D _ ss mask h.valid z hz' hw'
  refine ⟨l, ?_, hzero⟩
  change l.Perm (ss.flatMap Switch.diag ++ (Low.singles V ++ shift n parts)) at hl
  rw [← flat_singles, ← List.append_assoc] at hl
  unfold Low.singles at hl
  rw [← List.map_append] at hl
  exact hl.trans ((h₀.map _).append_right _)

def travel (D lo hi α β : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, m, z, _ => (0 < m : Bool) && (first z == α) && (last m z == β)
  | v::vs, n, m, z, old =>
    let i := v % 4096
    let j := v / 4096 % 4096
    let k := v / 16777216 % 4096
    let new := nextFee D old z i j k (n+1)
    (first z == α) && (last m z == β) &&
      (lo ≤ new ∧ new ≤ hi : Bool) && legal m i j k &&
      checkCut D old new z i j k (n+1) &&
      travel D lo hi α β vs (n+1) (m+1) (changeCode z (n+1) i j k) new

theorem travel_spec {D a b α β fee : ℕ} {ss : List Switch} {p : P} {n t : ℕ} {vs : List ℕ}
    (hD : D ≠ 0) (hm : a ≤ fee ∧ fee ≤ b)
    (hf : smallFields p) (hv : spine ss n p)
    (hp : paid D fee (baseSum ss) p)
    (ht : n + vs.length < W)
    (hr : travel D a b α β vs n p.length (packed p) fee = true)
    (hi : n ≤ t) (hi' : t ≤ n + vs.length) :
    ∃ p fee, spine ss t p ∧ paid D fee (baseSum ss) p ∧
      p ≠ [] ∧ endsOf p = (α,β) ∧ a ≤ fee ∧ fee ≤ b := by
  induction vs generalizing n p fee with
  | nil =>
    simp only [travel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    have hne := List.ne_nil_of_length_pos hr.1.1
    have hni : t = n := by simp at hi'; omega
    subst t
    rw [first_spec hf hne, last_spec hf hne] at hr
    exact ⟨p,fee,hv,hp,hne, Prod.ext hr.1.2 hr.2,hm⟩
  | cons v vs ih =>
    simp only [List.length_cons] at hi' ht
    simp only [travel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨haa,hbb⟩,hm'⟩,hL⟩,hc⟩,hr⟩ := hr
    by_cases hni : t = n
    · subst t
      have hne : p ≠ [] := by
        simp only [legal, decide_eq_true_eq] at hL
        intro hx; rw [hx, List.length_nil] at hL; omega
      rw [first_spec hf hne] at haa
      rw [last_spec hf hne] at hbb
      exact ⟨p,fee,hv,hp,hne, Prod.ext haa hbb, hm⟩
    obtain ⟨u,hu,he,hf',hp'⟩ :=
      change_spec hD (by omega : n+1 < W) rfl hf hp hL hc
    have hlen : u.length = p.length+1 := hu.length_eq
    rw [he, ← hlen] at hr
    exact ih hm' hf' (spine_step hv hu) hp' (by omega) hr (by omega) (by omega)

def baseSpine (ss : List Switch) (pool : List ℕ) :=
  Low.ports ss ++ Low.singles pool

def initial (ss : List Switch) (pool : List ℕ) (v : ℕ) : P :=
  let y := baseSpine ss pool
  (digits W y.length v).map (nthPair (packed y))

def rootTest (n D fee a b : ℕ) (q : Subset.Layers) (ss : List Switch)
    (pool : List ℕ) (v : ℕ) : Bool :=
  let y := baseSpine ss pool
  fixedCheck n D q ss pool && (b-a ≤ q.hi : Bool) &&
  (a ≤ fee ∧ fee ≤ b : Bool) &&
  ((bitset (digits W y.length v) ||| 1) == 2^(y.length+1)-1) &&
  y.all (fun x => decide (x.1 < W ∧ x.2 < W)) &&
  startTest D fee ss (initial ss pool v)

theorem plant {D n α β a b fee v : ℕ} {ss : List Switch} {q : Subset.Layers}
    {pool vs : List ℕ}
    (h : rootTest n D fee a b q ss pool v = true)
    (ht : n + vs.length < W)
    (hr : travel D a b α β vs n (initial ss pool v).length
      (packed (initial ss pool v)) fee = true) :
    Stem D n (n+vs.length) α β a b ss q := by
  let y := baseSpine ss pool
  let p := initial ss pool v
  simp only [rootTest, fixedCheck, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hD,hq⟩,hw⟩,h1⟩,h2⟩,hok⟩,hm⟩,hbit⟩,hsmall⟩,h5⟩ := h
  obtain ⟨hs,hp⟩ := start_spec hD h5
  have hy : p.Perm y := by
    have hh := (bitset_perm _ _ (digits_length W _ v) hbit).map (nthPair (packed y))
    rw [nthPair_map y hsmall] at hh
    exact hh
  have hv : spine ss n p := ⟨pool,hy,bitset_perm _ _ h1 h2⟩
  have hf : smallFields p := fun x hx => hsmall x (hy.mem_iff.mp hx)
  have hc : Subset.Covers (ws ss) q.lo q.hi := by rw [hq]; exact q.spec hw
  exact ⟨hD,hs,hc,hok,fun i hi hi' => travel_spec hD hm hf hv hp ht hr hi hi'⟩

end Sun.Bottom

end

/- Large149 -/
section

namespace Sun.Large
open Sun.Low Sun.Bottom

def D : ℕ := 162607384392106357602788337639137869008450533866912996018792794240000
def q : Subset.Layers := (.add 149 [2365595399858474089885314073179966414693288771417028785652094640, 2628850970332380957327403215843378269569770160681933689700865400, 7482082640564780737863067114811579955654831533540370571072865250, 7949690516656017131232122027866787863175384641181413279218874000, 142406862257547391445925644649681620817718792024182812893269631200, 8153988505340461526459657722240002003431342384653369515013314240, 1498398695234984021143201887774573243182739784271670078941230200, 10340990494530772665032065996103579379408684709518624551841499200, 1886613621792996040255966427474982005546091802776715017732704520] (.add 139 [25079677061547991121949700151804945723168297299251677295120000, 31355406494907723171075745602081981831500602429261537538760960, 89387305672006005487627916783397344249771517458243432856787200, 19486467041909625675360409943097257151583525975833669104501250, 20106048217287816944066994781850548097661486046731616299138240, 33618646399258043306143501225378409267517349221650305322830000, 16139112293456444941003038000059436202239959697112633558112544, 6010602129661508936851071549568036046137501040456890149846000] (.add 137 [586399891649061986666721455830794284044920096309724682320320, 181271435286391657053622936507792602053591193194555950406316, 93845465383898464798685354275090356520528436808694869664800, 8179894396876306293415996938241380842034967445127942236283840, 4781705951440469225433969592531486286804677745987878169856000, 65857033300865152082059515138207306217788327722011497919500, 110613284693625986374828270080404110209479258490225684902700, 149439775338651031948353608228239711752775555125484057298400] (.add 131 [1437671237869680333420815680568980200169986444569752983195, 740838911970538953247924244908035036759947825088139776000, 207610737136060002750616103229784600609506297628652371500, 5312570161272246043969335271898858796866328119208870216000, 2359069509718837965974076942043828734155814150006296622000, 1329301509983266426692890001156023479013705100812974971360, 27201920838658173216856146648773538681875296574661107432000, 1311563918046606200028938621373654896984128830204367987200] (.add 127 [23371336291427967599280629643847395406735326253803060600, 6043037326750733916656221538138564840293360545808297920, 117523306794480164409961070933682649156344320967156799050, 58280514897172879438742497128132785215497670165299624000, 1331090475065802586153380927660501224743377457661543250, 22281667464043486331327671501883960480118277070022789600, 12805627360013883087338986120855409508772062660014691600, 253416642798235785516420504095328880472540431557679120320] (.add 113 [64466193971253540105688326669996308576727901805959200, 96483061960193976786839423531938386410479947639438000, 13218264250014950803624773945966299945481425260144320, 93456039616934592664219166893178162535981593744460000, 92947869594148288258783753059452620371507555769926000, 251581222156475127398240658142134039322206445172760000, 66633126468551700760876028202775801415863532002693500, 20953952389313136088033631128390419174534801154628250] (.add 109 [1552302045869148941084150410634855854423746043365300, 347133927119799695815307416822136106397725760088400, 1052830325114200596676668850097385744781568815966500, 407757551611028230306641937669719724219555228809600, 1392538747082878300104538303683203288377230993336000, 719900630915268829062109751495574298493690498760000, 472789045503244755663273181960807179071334971536875, 677594085862070413431122772551436202242798283455000] (.add 107 [8050138384032136743011064509212774309844218563000, 3224445536377615392046529882231884687904001030000, 4460404091946794661749068401640111478003463054000, 52376330841820655539031024697584882353950243565050, 6919707998545674797235385056640116210247595640000, 3763277365678728412755832977793965285823314620400, 3561323297938774822308503853451096351984215934200, 4771260738209630588544690018047555770986627754800] (.add 103 [722273542832188639868694004069566434326305780750, 16684173252014889308064580413279999908662258575, 18855566293757865289244847531210882480686828640, 19682529013991438915718423152733144727404216000, 28982768929289706075921908873803923708429471744, 22967080258670444243513866981475445078011184000, 31131276716667019275938315253221030506577373000, 25280032036880590630301625848074143015799716000] (.add 101 [957777720033395942111308031287585926976101600, 114960738019806127894519972769384756795409000, 2300031092696491526963711279898349993695112800, 2085995236364929184384250501056899374125934000, 463329125779523049148570631609456500404539625, 323792005368563885767803093050255915308366500, 118561568279585483272770666922900013388823200, 15194228044044356461457730102236386182290183250] (.add 97 [33070102108526025480595764929170726373895900, 13544371232953032645253088390969185292694000, 3046563935782384820302497007673960066770000, 4532055609312723316374148278787046384666760, 1015772303356691427023699400146308863923400, 2871688435833210948459903086017765106170500, 3090622845715599236154396942354145289060220, 21022329484921629713702784455404284038233600] (.add 89 [41305989149968715807964393514404440304000, 69985209696678633140400049220687739840000, 35476695537379483955738877386176376880000, 21943581815117648307705605113436885040000, 22122247511522051777207452233220743758130, 16167324356269837037152114589689255881975, 50757751862277737007755395425592461924000] (.add 83 [380006942671220796607265878676343555600, 786256531729592930217724767966402975900, 496307689273737019493767345280507581500, 173661853679996879251151440585950708000, 231231776870809780408761098878870422750, 780871272963373341119754946936706131800, 1336407911858711374596640848118738104000, 160808275315216628149093281263708082400] (.add 79 [11482694772766728227941208396875293600, 5839047408914319826577354116868494740, 4305082539457921324622365296446796800, 3147479205495807450521407389226992000, 4016319249032814620662573421523910000, 10950095527171709547713839828874478360, 7636236180349813787285016870050863200] (.add 73 [21987579253917759018158319241143600, 96462542900993329004418692753535000, 122457642625053353069703135670976190, 58225251186165906478204008811371000, 1657631154101203074081484409632494075, 3118232793288511320971830173924431400, 48925125595339143791421614414080500] (.add 71 [1385475121960301696664600192933000, 1682724279012180349370028087884400, 1413198542059258289976632809818000, 739517378361422737091043760006275, 872177513433261514648761295303600, 922656906822873683392965187654500, 485641079604346670473969142319600] (.add 67 [6655692744919787238247142565000, 36773007577544951107176555774000, 47379928943152966781607287301000, 13162954438371931676918782522560, 6469891864297188351405234024600, 17821301206787262204762260101275, 5196040812864217362747556086000] (.add 2 [381658000271902255814237325] (.add 2 [15522845571102979916704822925] (.add 3 [3714991056004205562000290875, 3053291891925674854110059950] (.add 5 [254886823388305310994104313, 1794229770209779999640929099, 3088061873700199056796511376] (.add 7 [333226505716427855055900662, 272127800244205190757089475, 589790275613095168915651920] (.add 13 [12676054510913944012702950, 66068508525595220177926800, 177614585377424235397864320, 88756793280209274778596555] (.add 61 [2477652255254977011689346, 4983067161546440014991124, 5633040178722160275271200, 3957644543072965351969824, 1569864070593534810495060, 6504634909952054172136917, 1787211856978018469293680] (.add 59 [16707018960929017535364, 93446244001579510212912, 38407126101460533104688, 41796065426486897371230, 57678279756187042783215, 121404523946256105801840, 28352193054985247618520] (.add 53 [1673572527827829790205, 610024288068960291450, 1346317653740763576600, 1148442483509927997600, 3255453420533373549600, 13129836465132257399100, 1575587883787322034630] (.add 47 [6872723622178196400, 28307503308369735450, 2099767059503746710, 13012114861385887104, 11723669261849491375, 211277239865303169600, 2439910783169198570] (.add 43 [46315029893212080, 409168794364145064, 62286545572651400, 652108522183408125, 1241370387796319550, 1603001229931048000] (.add 41 [1691072716501350, 16784181162638175, 16437545861937200, 1011055966037040, 497176220430120, 6173089605575550] (.add 37 [209309383708425, 276342701453577, 250318047615570, 132871335074478, 819973354377744, 469211353942320] (.add 31 [6109771011696, 12855970495368, 2140146221675, 4692612307500, 17740185563760] (.add 29 [46522403400, 159406740504, 98963070122, 439743464160, 262931597775, 455700140896] (.add 23 [31493792, 6454394100, 11589447870, 27491109360, 11127750690] (.add 3 [397845910, 74562400] (.add 2 [85115745] (.add 19 [91420560, 36734280, 2178275, 208314702, 93496260] (.add 17 [1047375, 5839575, 6145062, 3890600, 1777050] (.add 11 [186875, 218862, 242190, 24696] (.add 2 [23695] (.add 3 [8834, 6650] (.add 5 [4004, 4858, 2814] (.add 7 [1034, 3, 1800] (.add 13 [57, 300, 504, 32] (.base 3223 1045159 [104625, 83670, 109950, 36021, 61000, 47769, 65325, 22587, 54050, 121605, 12884, 10949, 46707, 8469, 10434, 6429, 6099, 5490, 5494, 122790, 9779, 5530, 3909, 8750, 1906, 2249, 2472, 2027, 1837, 2333, 1345, 1373, 9305, 1478, 1400, 786, 1380, 573, 1112, 642, 785, 355, 704, 1565, 18, 38002, 440, 238, 1710, 1612, 420]))))))))))))))))))))))))))))))))))))))))))))
def bank : List Switch :=
  List.zipWith (fun z w => ⟨z%2048, z/2048%2048, z/4194304%2048, z/8589934592, w⟩)
    (digits (2^44) 289 0x6509289a2fc53ea450bb19568c8cb20fd6be4a04b95d5c2c3118a3043e75d809f521ebc0dc198708a69073062e0460e8ae9644ba82c1ba4ce76c62b6b05e6c893a1e34e90950a63734a950d1a3454b015731a65eb74e3aff4fedb18c2de664c751ead32f6a883f2c2694c94d62cc562674cc93f40e4a47d8f95742ece69832da44ccd2713dc4f0fd28e73cb8de23422b2cfcae2ca65c4e9b09b36fec71c592b35246c78b8a15e90da4ac96427ec8bb0f6dcac137346690d1d24a7d4827652c0b062ac1479b4042cb7cb131e3b0728d7b373fa7e57ea255f06dc5cb5162ca29363c05088f18817e6d2be60bb2c698d0576b6751a4d8473fa180110f8bbf4f44b578be55fcb69394096dace4f339249a84c662e46b4968c02b871e7715b200718acda1b387fab4525b775585d08d3ab63ea54ddc250589304c41c7b0bdcdb32968abec99bb95aa920b93624748753e045554871093a46bcbb836330750c010236f5d8b59823d361aa0472bb54025c51fba186a9e4c6c7166a9ecd6c2b7e0b88a339980caa0af3e77f0cf8644225b6b51673941a09506a45a69cf7957c0e7e6cf539b9164c768a748217025514c7736a8bce1c7f926c9c64c995729dd22c61396654b9b0b7ee281429307eaeecbaca5678439bf3ee740cd90c36a704900c54286f49591b49e52ec494ec525368cdcbb6384cd506c418754a58cb440794a1ca63737f6844b4ca37968e4f9c3f520898aa37091641dcfb57836ab541ad275ad9162b8589caf0e746992cc28df45e8cc698793968686108a46a7a0e70ca47a81e94cffc756e84101c3b06a6f352fbeb882da1163d76fa8d4bfc979446706e4515cab2d16bef8247485749b6b6150bc05c9102016408a8a6b352ac9583c780c63347d89c11045895ac5c73c398f0f0973472920e21903da9507f8ab3ba8487005235091e778bb2f273a6094f28613a7b0b44a44c05b16249f41ebad28baf86ecb4c4bbd74aa51114109183d84e43e88c7d8da227928998a24a0886479eea230c061a344384ca69606c7b8f8391eda2883ed36419772f4829e338d7a898a3a0d28dc0a9999e31d07f255464342aee1dbcf84247dc01f038b1b5c0a152ca9da0ebc82a69aa35bf64d0569f24734d67adb2bdf3c4b5e22b9b186b0632be33be381de4553c861df4c198de732172448fc35deb24f6b2b0dd89ea4480d1be4638067121d10c29ea7244c1370c815df1668ba649f02821084e1da3903a667d04bc17d4481a59bf9140f1f41d680e415c49e148c4b1e645f31eb724c4448b8bd20a3584bb0b5d93836289424201c8548c9d32f61c29b650c052106c2003d23eeaf653c494c877563bae93a3d551a0379ca62101908f27a611a8b8ce8de489c8890972439d5121158e33e64e865e0246c31c7b614c010c6b66253e18a01e1b01d44706821847610ac2613bb8168e622dbe290b180991ae20c269ab3729385f22a208878561ee20c476d4a46c4f9024f5d4ab792467a1925e35095ddbb791cc795c733a3e8311844ac2fac0e26bc978679df89455ce405ecca92c6119db3fe7f91c0f407c404471a23f459e59d5499b95c4aa0b2063a0401d640c9604fa162883730bc9dc598fa53605a0d118b1a5341a37ac4e19bd1604692262d06490211a4804b2705b8bd527282e18bf90e055d6c29261d108b549a3161cd8dbc53781457441191d0d8d127e82ae9c1b9ef8aea2657879436555bdc0a7fe94a3104290c8ba012b2744529b31c20d28ae23bed49c489953f295626d79a2110e475c9b75746e561ec4b5dea9c1894948e72598bb34d2f1ce7909532a3d83b116569d59da5b5f47c9bc03016c2c86d0de0921fc478892b632c608f73545b8930ea2483e0970940820b4158432c25bcc9985232434819232624849b8ef2824d4af86f24a544a19b114a12c7f8f0214298890fe2d63b48590217c2483b0a228e4bc5889f1843b86509e1aa24c5b8990e21ac338752205088b15222a4443d8cf19a2b4718df0c82a8370fa1a22fc548a10aa1f42f8eb19c3886b0ec14e28c748910ee1943084f29636c418dd0cc1882707a0420fc1c857002034048030ac2082d09617a34c4688b1022cc558b5110218200f40e81a02f06a0b6164368c700a094118351741c81b03303c0e81903e008038050060980881002607a174298520280080b01208e0a41382403207c0e83b0940b80d01800e0440781b0100400604802e0540980b) q.weights
def pool : List ℕ := [40, 77, 80, 168, 172, 188, 198, 217, 252, 320, 328, 336, 352, 377, 385, 392, 401, 427, 504, 528, 532, 537, 574, 609, 623, 632, 640, 652, 659, 672, 676, 678, 683, 693, 702, 703, 736, 757, 847, 853, 860, 861, 886, 903]
def a : ℕ := 16260738439210635760278833763913786900845053386691299601879279424000
def b : ℕ := 32521476878421271520557667527827573801690106773382599203758558848000
def L : ℕ := 1671161541671997352658089114465331032776650057728072136133796200769
def H : ℕ := 34830703138431706894174225452832153465618135503943897610123323400400
def v : ℕ := 26391514558170579613611971911414144844681897825496050041423090899156
def ord₀ : ℕ := 0x12e08f81580c80d707a82981f603c00c02481460df02405181fc03a095813802a006066821424a0ba070011415410002a83dc0f205e02100dc1d40bd00f014427203d09e03d80660c8073833c0d402408400440b404403d81a409212604c01642840d300a016c03404a08102900f006805a051c24001d01584c826e06e03084340ea0e200b040405e0d803e025018e0ca02a023017208e06102040f413409a80c015c057037834028200204884241980bb07182541a40a9063022405808b059833801208804d813408203208f02e00fc0ed0a604401580e1045013c21c04600b84fc1de0da09e84bc0c008f028001c1fa0f803604742220ee04f81b428808205e01981d0121038004820811b01f00a41e20ec05083e405012a043049c0e2074092052026206b05a81941f40eb05684181bc117094819c26c02204983a42280dd00f832410003909c039427c07304682641a204002c009c0e409707a02fc2800e4005021020a09c02e030016212d05580ec1cc0b2096018c2060380a281fc2860b6057809821401b00804301960c309800d422c0c5051045424609a005844c03814d06b02dc1e400402e83540ee020007010c13a0be0290468046019006801423214900780fc2960f005280d000600c053843c1e613a000802013c096016830405c04705401880260a001280841200c404382c005407606e05281f813308e00d822405f029835009812801883fc21611806d81f41b204b083820c276122

def moves : List ℕ :=
  (((List.flatMap (digits (2^17) 64) [
0x247285208a8c23ce412509230c30c228a41e608718469481c830e3085208188218a20a418818461042c6216408b208314425030a418d28869062cc40e208c2903904248210408f208a1422ca11c728941850c424c140b0892904a0428831c308839828c220621c510941c398a2883128104188410428a406208a38851421c62104190288b0c228a1,
0x125087314590420e30a308f2088104208210520731438c220a30a3084188d0c4206110308c49428c2146114940520c20c438c516208e18849040c411e308520c49044cc51a711739060c2288214310629041ca2c8306208f48830c22d011482851045a8425050e60862882906106218308730831480c41103087188c0821c832c310720c31483c41,
0x831061883102608224310920c914818620c408620841c21861142087184490410621a510731450c22cc41a930520ca90218a41cd18d29078c224621c410f104714835070e508720c314420e3149288208188218a4062089184708214831e510f31439441cc518310a3943144148312408629018821482062087184c8c428e212708d490598248a3,
0x8308e61c18821c6224e51550450c239ac169386288290628620c208731020c41ca20a409440c68c41483146110304408239a510208720c20c218821631082083906148308310839851c420c30c408720c788228611220a510441cc35020a308a208594238c212418720c61c824e218418a284628e1c8310509029058c418a416518629079c41482,
0x10208d594720620e40c510a38c3102188216308838828c2106208310b18841462c8314418620830c428830a408418891463c410a418b20c79ca24a438910d3943942184114819c208414454c322418d28881c8208118409271c59481c6210520918441cc1c830c410b4902904288212408838c29061c8110308418820c4144114208a20850c43504,
0xc510a31090c41ca20620903106a0820610e311a308390428e51c72124149082208226418e29060c2244110310920cac1828c410408a104414220e51ee1113048ac8684130510b39471443106245189390510414830c208b38c498a386116508628829062d44205105184394639240c310820820c424c51c208b188390428c40e408d30818823566,
0x12410728c20c41c82107207208f98824a306209f184414834a320720a204390648c41ed58b49889841ca23c520c41441427ca218a39020831483c832020862083148308214720b314498638a118a08828831481cc5123085208698431070c509038c89483ca20a308918870c234c316610a4945182106246409152482c830e606208d3888ac82861,
0xa408838c398a48a2083089394188244e41e610928870c49cc5244095184290680e20e3094208a9cc44820c510c5083904514114508941c31483881245187308814620e52c5088388590639660a4186204614640c3228088288418630621c20872084148288118208d290498a10620c308d288520a34a406208718469c420a412208929039426c62,
0x1641a5290b20a5462188395208594624410620953909104550716310e188410234830a308c40c398a2cc41e710d38820c440c50a411c39839044d891240872883148106110310620839420c4124208e188918a5d2722208e4046a0444c40a419d384188218a41c7109188494828e516818810439882cc20c308b188314820c214310718429063082,
0x1e309169420c428c516710c1888a0a30820e4108290918424831e6114288c98414831cd30b388188228e40a208d418418431252a208a104610634c432d48f20899427d8524408838c7a8a2d220e5189184818a1c830a2095188394444e31683073149a4c29261a831751c28c238410c520520c314218820a308520c20c420e60e208310458821483,
0x309108304718a44e30620862082906310622308d484a984248312419b39091c41cc41a7115488c0c21cc128d18728c31483ce326b40730829041862083114614390228c318410c20859480c4112721729051041c612030911888106356810408b38831022c621271934191a0640c31e610720881ca34e40c408418488c2208214520820841c85083,
0x1e828820850c225071451873085a4a386116628520c388229220c4117308790654a3125104188824618611e308928c290620a320309741c81cc20c30e508628c490224a42c208a4148a083ce610508d18492d0246212508c308518818612062073143904186114208520c290641cc18610e30891861cc20c508520c188259282c6106188398684c2,
0x12408920861482cc510308c398610450c30e408b31041043cc30a208830c28c2106216310b184394230621e208a418590624e516621528c5a4844a210410b28cc104148314208418881045ce110720618431482cc110708629080c26c620e518731431484c6216308f498398a3483062088208290624621a3088104398a1ca218a40920890c41ca3,
0xa41041841882106210208920879023c8208310418879044cc406208e310825039021a608c29069cc0c411a930c204390638a41630903102906512756309759c714674e236628c18861463ce50a209141c31042903365090288a1880c4112820e41840c22c622261195207102486212518931441c818a20c4088288418640c5164109184794448e6,
0x20708a20c624e2d22247284188a9061c620e508c38c31442d073a310b4908a465d8610410839919065ce518308b188590634a21893891884a0e38611eb39e39861021ca312610f40909c62ca3186210598a0c43d2820208c10439062cc5148208188310418620c5187188310230a21e618e384398a3041143091414498a2507202084184398a2c82,
0x1a620a184514835070c409438c78c460c422838a10459043c8314311b490718278a4164111398690420a23c731439440c240e30a308e30c7988290516209b290510630a216a1925188bc84d48083110204314238e114608718878c21c82148089414a8c41cc50e6106290188214823a308d5241882492836c092410690410610a308f388a1c46061,
0x18410c2905a902d030a308d40860823c830c209731059c668e62a410e3905988306222a39e3988186288230d612290aace1ca314820520420c43c62183089414e0c42d251e4112418314241a31a510c184aa4a1cc31850904a081ca50a20c510520c49842ce414508c28c51c41c6210519540c30c420a20a308a28820c418820a418418861cc1ca2,
0xe610731089c44507229404188a18440c33a728f290628e314818408d20468c42d0712508728489ca24e20e410c20c4a0e20410c208830818823cc41c510d20cea4e3ce21a409e30c30c231230e511840c520c34a2142086288390620621ac286290908220a212618618460c41ca20c308520ca28c286114208829030c424e324310f288994624e4,
0x1831073144904306248520e38c38c20c4110208f5086904356842520728c91c848c50a408418838c245630e508f2085104250529158b51028822c6210510f40c49864c811ab410520398618a42a208520c494424a30e629228820c420a206208c2084186384114908718888c440c11c620a284628c44c306209a188308234c436a29341c29026547,
0xe309040c718829020c209220c79841c82145206104390428e222720728c2906148310720918820c439421ac58c105014659231c419220c40c2206214308a18841443c4116928b314c2c418a12cb10829109cc3c83344093498510229271cd6083988148188214408d598b148358b12621651461441c610620922908a4e34a218209652020c45549,
0x83118188714420c116411b288520454c2303091388d0c279c71c8197508bc08352538728d598710630610e4188310710229282ab107310314620a228810f20459cc312230209820c69c2446218310838c51c265251050911888a0838a110208731490c450411a620b41870c4450512410728c514230c216308939449841cc30e620829028c270a2,
0x1c310e524694890e21a5199388594828831893881884a0c346214728c20489c610620c408b51cd1c618a3062090524188229281aa08828c3102148316408629068c244c20a4187308890638611641942087882250714418839892d430820c3112188398a290612608418839061cc518408f28841cc5123144190188ebd640c336a40b208620c1cc4,
0xa308520c20c4546218510a49cd10241283c30901843986350314909839888c2106210311e20c71ca3d272cf19d20c520a48a2146110188290614821460906ac994418a40a408d3049ca229252ea40e3084144550320918a28c39021c820a410418840c41c410e2088188598828c32640902909290a18b26508a204618a4d220c4104188ea4c3883,
0x18621318472c41cc208310418878c41c8324419320c590620a222a308310394654c426608e184d1481062186283104398418621071a2288490241ab20e211384b1cc14610e209f48c69042d2348608620830c441041a408e41c79c8516618711540c41c21c620e620520c5882106222710f490814618a4182089310390418a416619241460c44506,
0x32308b414820430a428418c104c082250506208e284994818a41c838520c41cc186114512630c38c44462144087314690445441c311b5a4828639051c8312490b9045c621a509d514908250811a520c398620e28a3106091208b1442cc30831083986882290516818e491210479aa2ca1935146a0438830a308b204398654a10e508820841061c62,
0x22510e208798a38a428409f41869843d2612521451061041882103111290690410620c310728c51c24d040c311338c414844e21e7089290314414831c410418441cc14411e4115188388259a41c311030c41ca65461672062901882952818408938c314834831a410c51861443c8212608839031463841327214188c18a786248728c490ea462483,
0x16410731481c430c518408a41a31480c41403089208490420831a418938c628420c40e610b41049c248e51431164182906554216818d398b34e60c320208920c998a59a414911b49cea0828e20e31083102906188110409a490720c4883182093188510468a4127088188498694e510610710560c220e538808a2846184106212311031062461861,
0x24828728c30c230821a8389311198844612c9186208b986688212830731482884d2816311149c7a0691061ac4093886a8c1ca106209e6104104106216730310449442ce40a4084188494638c21a808920c520a28a31c309c4a098c23ca22a510d10471044ca22a520820901486d66163091188618820e622919038839441c8314310e28c39461cc5,
0xa208a208b08220830e610920c30821c820e4106204814645a91c838a41058c224c50e408618892065128106206291320428a41c311f2884904208114508a30cd18a106222e69230d210439260a40a239919466c821cc296384890675c728b193394c08238c516208c59048c445070c4113288718850e60a408838c188218a41c610730861442083,
0xa408a30c6984486208310a40c39021c830c310e204398a2c411c519a2885182348224418b28c520438823ca38820429064e0242b48b104994620e60c50921046988106212308941c290628c20a410520c88c42c6214308c290818a61232c209028c59ca38c21c9217408bb10290322828b208ab0e30e120408b48c38c424a44e310a3147a4e18a4,
0x40208c48c81462cc232820d284a2503d4914508c51862504862166087184898a65a820628d514f9ca148312208c188d9c428a30a419f41c79c410621640a210449c6286218718c494290631482a61041885a4649412a721241048c21ca322509c51c5a8a148312310831079043082224113188814834824e818d48c394440e552d48e31489023041,
0xc410a28ce9c82504345188390b0c444622e51073082902412112308730441441c831ec2841886a0266ce33388941c41c21c620a4110388398a3ca316310d3946986308212710818460c46ce53e711230859861c620e40872087188586218720b20cd1048d493a709b104398a24610c310728db8c25ce426d28c49ce1c22cc520418f48882ce5081,
0x1e810d58c418228e41a20915145a4e48c40c209840c6988316318a11b5208a88458710408f18451cc412814728520c90c2808314728f58849481481126188394da4a148316308418850c424411c719e290724e24820c30862905184106216710c30c498640e518408c418cb1441041020a6410520654c40c209a3909b4830c114828c30c38c228c3,
0x18709a2887b06250720b40b3087102392734418731440c445060e6211508290624a20a309128820c40c410c520d104b20a80823660a520852062482288322514ba081cc51660883948182246210508718868c420e60e619a40c90c458e328919a3985a4635281a930a498488228a412819a284994485c510308a39478c21cc53a8310204b28458a3,
0xe608b18452043c812e9203104b18820e61a4087188c9ca20a3126189310414634c218419d798925040c50c510d310a186496a24c10a408da0c5c831c410a28869c835250a410d52038c43d4908310b5247a0630c514308b41d59c64ce42c310e208c8c254a22093114146a42408320b30f38a214830a30a2091288b2ca4d0218621f7b482cc3841,
0x10419731048c424a31cb3925a0390214831c310a290d1c444e21c838620471041c833a4188208c146286150a18731499c6648322209241521865d061a81905a45a0480c228711bac4624260412cd28c410ab8440c20e208920c28c24d891a508c414a10620c32430914885a84148212310b28d098a69e21050871889a0250e5224089104d20444a4,
0xe50a728c5a4c60a140511141c8a8c2d4710408d28420c42c82183109208290610621693376085248488114711749d11c820c20e310b310824c48a3223116398a1447e081a309d520c3cc312624508e408314424a31a418928859c8288106209e4a079cc2cc4263091388698830c3262089284a28a68831e408310471041cc218311031049044882,
0x10410f18859c6288212508920cba4a2ce22eb48b20cf9042082265192208624c30e126940d20449ca34c436308f1886102486144c20720c618618812ee40f390cac63125062088310910420e62c309a520d4a01cc520810928c508220a4107307314c106208224d209288d1063ca444b18b41890c224c52230957b8524270c418310418871844c62,
0x30b38730439043904144106188414624610e5113188410424e110621a28c728824e51070a271461821c6216a49738838c43cc43cc50b38cc94214831872123106ac22041169311310698860622e72092045984346214608e410e28c34e3162095188998674c426411249c5a9220e122a4862904a065d052a50872087a8a18a420a39620c49463462,
0x28508839504063d253e941e41c31486c620a418d520414428e33e61153102906492622b20839871c420a30c40862085184486234308a288730a7ce42e808c5105a0224a2125196188f20c3082208311104625028c446208f30c41cc4c8210730830c20c430822a309a31462c43d0622d199a10bb4c2d4910731a40cb38c4ce428608e4147a0228c1,
0x1e508f28c810439870a418e51c314460a4286108390b9822c6210509639478c23ce51aa106290fb1285894c5211204c8c238c408310b1888106552548c1926a499843d271cc48b39850c420c32c52174146904184130918b48ca1c4b50444b289418830234a222b40610472d218821cc507184c35431230c520a20c520418820c410520c31482062,
0x20810a4106a4c60e31cc408398990240e31a7211388314868830e208810438822082165187314e14434e61c31202904a0e684112610a20c51484d064251b6688f1c820e410728a1845a4e20a30e610b4148a8c20c406208938492443d822c3119390db064ce40c408b49c7b4620e60e308d10459c64082146098398390420c4126195314e14420c4,
0x2ef394290494284e427220a414720e10620c30841887b1618a336d10d2085186346220d30c18471465d2312510c40c7a0c1c621c41903147b161c61326106188314834a32c608f4994b5025040620862043104148314308e188f9c288e418310a488614484821a408d208c30648c522f10d494c98a3c411a419441c41844e035a6191690494220e3,
0x24408f20c414614832c7312518410420a43461125149907250528512028c5a486c6236809020900c440620c52176acaa8624c11e308a314b0c22d2730209541c82d21c831ea48f410c9885d440e4107208894420812c41965a849043d0624520830c51ca616322b3841887144358b2430997a0788224c406209f594614851261c408518439041483,
0x4e30964a099443d272061a13989a0831061c6117310714210621e508a308928628e316620e28ca8c454e40a209659851041ca210729920469ca31071e208d20851c678e23051995a059042cc11641061884186354610708730c314824e30e612752478c428e444810e390288228e61c410e18862042d4828508f5186b0c28c222411720c410484c5,
0xe61062909144288212808f510b31420e60e610c30cb18820c20c4094288518420a40c410629029062c4114310b4904146284140408839050c46c831ac588310518258831a620a39420c210620620a7284e2485d831a608839079ca7cc130409c188720e49c61a209f31041844503207288188790278623a30974988b502c821ea42420c70c49267,
0x16939462504a045271cb408394a2064506105096208c20c20e52e520b41871426c62203117314808238e21a920f58cd1cc386234e2912092a0a35813e718c20c49ca3d251c809b20958821483224191290b3c4398618a2194a0b94810623c728618849042ce61e208a3146ace18a42ac11a188998449e622d198398418864c456411c62c4a085d46,
0x185210288525050c50e411f208820e40a11241223985a0a58a124a1253944104312464510718831022862548095290931630c31a7227288918a75ab42610a3983986410512408941c7244798b16310c494ca8499472030d840c61ca7d4218418c388690234822ea496204a8c45d861c408d310d2d238e652e08f58cbad018822293a720511825a70,
0x16a20930c41481cc534c11b490f202550314309151420c410620e6289308998450e6265098290714448a214410b30450c418a426728628c48822507383104188290238e622b40a18420c42cc216408e621e2ca28a2204198288a944706236c2851049b12106248311258c398640a31a629151c8a0a20a312509f20861863ce612311b20851c82923,
0xe309e808714631680e4189410398698a22a710d62858c448622a518c208e1860c412e6221588628a49242670951886a8671023083969acba0c506216a19d2911ac430a222621930a60c4dd8a4aa4882847144910234e0aa4a139043124167317934624a14833aa0b9288c24c1cc10c4123204594448a450940f69c731444e52e40905989a929082,
0x164116390a2086cc40a209041c49c448c216310928c69483c8224510c20c7250550228908c394a8c42924289425734e0c289432481974903148352549759859859c4a26f14408830c49860c4122a28f390aa82a9a74c30c130841841c8326c4862084986188224e60e310514620e622820b5185a82148316408731079021ca132810a40cc18a5d28,
0x1862862085a0e14412041933888ac454a312722341c20c41cc1145189390a0c438a31cd406288f9033883144187314618a416118409e39859883c6216939550490c4106208310618893885d030a409039820c460a338820e6b0a18258a322309020c9b1290a228608828cc98472870a4113498ca46250650311859459445cc40c4089388c24c4061,
0x1d5209106692724f12b394f24c18a4127089310614295240e309330c79460c411c620730882d24a252e31165a8510628e218628a3051b4634c510521151469ca2928]).take 3359).map fun u =>
    u%32 + u/32%32*4096 + u/1024*16777216)

theorem lo_eq : q.lo = L := by decide +kernel
theorem hi_eq : q.hi - (b-a) = H := by decide +kernel
theorem nz : D ≠ 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem ok₀ : rootTest 1200 D v a b q bank pool ord₀ = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem ok₁ : travel D a b 40 352 moves 1200 (initial bank pool ord₀).length
    (packed (initial bank pool ord₀)) v = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem stem : Stem D 1200 4559 40 352 a b bank q := by
  have hm : 1200 + moves.length = 4559 := by decide +kernel
  have hw : 1200 + moves.length < W := by rw [hm]; decide
  have hs := plant ok₀ hw ok₁
  rw [hm] at hs
  exact hs

theorem endgame {n : ℕ} {parts : P} (hl : 1200 ≤ n) (hr : n ≤ 4559)
    (ht : Step D L H a ((40,352) :: shift n parts)) :
    Connections n parts := by
  rw [← lo_eq, ← hi_eq] at ht
  exact stitch stem hl hr ht

end Sun.Large
end

/- Rapid149 -/
section

namespace Sun.Large
open Sun.Low Sun.Bottom

/- Each live start x is marked at bit 2941-x. After masking out impossible
   sums and differences we take a lowest live bit. A sparse list of exceptions
   specifies how many candidates to skip. The two sieves and search policy
   are only decoders: both exact divisibility and the whole permutation are
   checked independently below. -/
def gtag (x : Pt) := (1 <<< (2941-x.1)) % 2957

def glookup (tab key : ℕ) : Pt :=
  let w := Nat.mod (Nat.shiftRight tab (Nat.mul 24 key)) 16777216
  (Nat.mod w 4096, Nat.shiftRight w 12)

def gtable : P → ℕ
| [] => 0
| x::xs => ((x.1 + 4096*x.2) <<< (24*gtag x)) ||| gtable xs

def gcheck (parts : P) (tab : ℕ) : Bool :=
  let ks := parts.map gtag
  decide ks.Nodup && (ks.map (glookup tab) == parts)

def ginitial (parts : P) := bitset (parts.map fun p => 2941-p.1)

def gskip : ℕ → ℕ → ℕ
| 0, r => r
| k+1, r => gskip k (Nat.land r (Nat.sub r 1))

def ggood (p q : ℕ) : Bool :=
  let x := Nat.mul p p
  let y := Nat.mul q q
  Nat.beq (Nat.mod D (Nat.add (Nat.sub x y) (Nat.sub y x))) 0

def gprice (p q : ℕ) : ℕ :=
  let x := Nat.mul p p
  let y := Nat.mul q q
  if q ≤ p then Nat.add D (Nat.div D (Nat.sub x y))
  else Nat.sub D (Nat.div D (Nat.sub y x))

def gpick (n prev tab : ℕ) : ℕ → ℕ → ℕ
| 0, _ => 0
| t+1, bits =>
  let tail := Nat.land bits (Nat.sub bits 1)
  let key := Nat.mod (Nat.sub bits tail) 2957
  bif ggood prev (Nat.add n (glookup tab key).1) then key else gpick n prev tab t tail

def gsum : ℕ := 0xfffffffffffffffffffffffffffffffffffffdf7ddf7d7fd75ffdffdd77d7fdf7df5f75f77fbdd37fbdb7f97793df7d9b7b37f7fd3fd7ddb73359df9bd5fd1f7bd5b7f31dfb79b571f9d756df35bad3f5de7d3e7375dcb97b7e18df3ddbd536b47bf47a7bd55b5d5d90f77591ff159edbf0dad3b6353dd4b65db397d53ab5797ed79394d15f7a789d355e795cb6d33352bd54bf39d1b16d37d85b3ef64598ff59353549fd12d5e3f0d9d3953d067693765bdd621e0d3d70d73596759b1af9ccdb8b745551a9d46b74d539191e73bf931d16b20771f97394981775f2133e35cd145578af1ecd12d4f360d318f71519a4f9e13d365adc937511925c4cf1995e91656f1b76b0d69107929995f35e417604b538591997417e3b1d2479e512f05a73b044579b192cd552dcb71a14d2b9e71871551e099c5275cf53c3211494add55b1490f1b851b324977f123845311f4a75522db49590f41b1a773089e1f14e10d1d1c9b6553d11426a9d4a051a773bd80d395059343143d9963cf09c455497a705b65c24517923113b321ce4bd11214c5bd90793185cb294301743d2dcd55432d895ba1146526023d15ab754195af41986140833f3d11570c230d27d40fb15ad3811a1b191568e45509d6d251212cd130d58d3ca2d98781605d170133036b64b0756154890f710f1619c4f15249a515b3098bc104335812d2df8143413976418b9611145529651d344588791eeb0300954b84e1436393552d115c18a915b4a012e5318d6211690363411598891d5e25cd895906129561d41123865f281344b507c522b290b1954b4d09610650f1113b0c7152e59d014c21907906476354158b603581331123fc8049c1d219ac979150d513255807048b2912c1124cf17911134d29384b0ad703454213a145270690c917377d01840540b819278109571a44b519b30404714d104bb943087db82165834435158508c2c15623dd01905c810ad189d1a170434d96919307710123320e1446497312cc80390964151f05c5516282712d6b1100b9498510850b3285d1c961340550752249503a11393043b5ce1508114c1c19d8269011219d4b068729012f450586215854b0c7db0101862138521147534b88b54327814019506f04c1b0050a0b1d108d790c51705111b1120584d160c111ed64810b3094b1a4340884055b2113cc451533108349116c5530a14b489e091220c207057505d301a1913722580e2502d3041551988255e5031944f10560a1a3440b4509c30931164854b8313108495b14f1041181a481067a5b2125005111c8590552442cf1414897c2039c0a1151811f2221852f082516c5141845a2b5111c03119042498a773d21005581160941f0185503330490c964998191c50d2061424578090a3007259140238c5984715540a138253229854b159412014847c9142181239091338ccb149109d107103013684017490954566780a5000241111a45ca125423120d148d610d19192c71018311d201c06c6183916d104422810656190521e0d91484292196c12a0514271029a11943404061a15199d6041b505140499341203e0104c19934235b100b81240dc21411550c422185923a45b10215521b048445244108cf214113184db05128419401821c3920d58901818565225a1503192454334151280118d026214128976128141095b6051190013148453c0a2d13c2810505090324855dd8400a92415083512c2b41c4504317410911a251312307061399688015803840c5846103845881010e10d275811d4321830b05905104608560104520ee5b1508053813100ca1054e21b031241d00964b00d241811505151579000342188819100a65c28149243dc081024931952144121a65110963450502128810372912530308104545c390af80401551654804013411c82518180519a119c09300c252245801119404255953a003610893506081086453216041592144211d809285327141344901412700953d03080906870d068054a190121c90611585830458506002054102cb14900319037f00115a111301b40c40a4958104711c4503212280c549184160992900621120478d264013510150c1940b05122091310835118c24126b330005cc0109056105089205c591585c01112842a92110580150814b59608c144102a30304a9415112c5009c42172441200304d59211821348348609114019104580f01551c50289a0096034a4030748190c810932151905304540e245111085843740011a8021cb1100345520b050a1e5000a110866804501d103a0625115e1085211011582130109294d81090608314018512916807003010956511612680380452502c13047814612051020e8c8108831114504a10325505098118111858d2100680512c909833450191b070044219047104069740041818c2c20d08e2015803195312011510d0209460b4101271584a41340085e84110024d18700180111b32941424004911154110a258941301257010011140a4482c4073018024592130849580500690f812914104091104568072905a1004a9041314d0310d50908302301c009649240210894154e11650c0124112a0033012383506011e92011110610122e50d501180910c0c11552040825c9d000e421031901c28109550c26040140190c55026024910114d2918130a142181144064511a32103d20005030b410218a41049c0441d9505510421880011196081031428411081dd02214833110025072700304908d04994b24141408163095011205186201421b20410131540884922448508021584110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def gdiff : ℕ := 0x5127c42500905351a543289948390a05551c43346388051349c018a1203d44850c0961471303324d261241998154301f0520d10354010979dca3248413118071115a8b44305146d14821e9430889f1031510a0738087d225051e6844954134271114014909b4bcc1024b0310411e51b5242119183a5424d11921872145a0458b0a0d411e4531814f548233155041968148e03489d9130b0197415d41c086089120f225a50a19546d11258211995144679109b5404220584b1a5219a1024d6f11060d164340911b11141d14613d621171a0a1401b0641ec15300503c9855a23a595c510943908c30101b7c61a543508c34145e90129c2c1a573091012c837307065102150e75b84193910b81524895c1540590d27174299a1421143253a0111ad691c828d154741f1504d21380266919d24c450e09989011dc19312d365841d0b172316a1027413017788d506862143515845834d083b7c21853ba411651c40419b315a44b1d52103c9303a054043017dd9d12612c1c9450b90854581d6a1a439296591113d1e6491069129a241c0354991561513d26b30970724027f89119903580da350558dc4c13c13086501734e951c61b9111e14c10d2165a5531a129a8947c15a459029f4c38910570d5290c135236748f571223351058d812d108d63194e900a5b512a3075116955938d850e43a5520181aef13c234459714d29545110d3a304dd39058503f6969035984107a3219b514b24951e4730d1e11de122550d5c1a4dad819901d1740d03c3368a796356191669091496d721544e2d5131b0b10396b51be057c9618861d51179f982050c3305eb53055dab517880c94c510bb5236985556769785d018529a743193c137b46509117a4e7099b911893d144874db41cbd25544721e78d3378518593415396037b9dcb140a572ac85117954db27171610e51f0f2219dcb1b05e13525b68955ca5f119443891fdd2499b143b1e1251b5576a5251098795e75c947320f1551c31cf3a9650b1da7695566931b3d4441b9cb41e914f3c4971b8fd05d33134395a40dd04f59f533293c112d61addb1ed4d12f5331e647493115d9276b4d9790f3e4b3151de31960d9e569166f1ea3d54516758f9909f5dd032539d3f1dc09ad17193fb9cf13139565dac572b15545da3b6673eb1b35cd359d61d7960f08d77b4dd92dcc1795397361f8f56917f25595935fe3344def9b437d96d1b1739fa557a959996da753cf559723cbdf5165393d6fd3d5ab957d39b74da577958db96b61fb6f351ff135dde137575b557bcbc5fbc5ad957b779f630fdbd3a775d9cf97cf75f96bb59f6d5d73f1d5b3dbf719fdb57bdf17f57b3f73599db77d7f97fdfd9bdb37df793dd3fdb7bfd977bfddf5df5f7df7fd7dd77ff7ff5d7fd7df77df7ffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffdf7ddf7d7fd75ffdffdd77d7fdf7df5f75f77fbdd37fbdb7f97793df7d9b7b37f7fd3fd7ddb73359df9bd5fd1f7bd5b7f31dfb79b571f9d756df35bad3f5de7d3e7375dcb97b7e18df3ddbd536b47bf47a7bd55b5d5d90f77591ff159edbf0dad3b6353dd4b65db397d53ab5797ed79394d15f7a789d355e795cb6d33352bd54bf39d1b16d37d85b3ef64598ff59353549fd12d5e3f0d9d3953d067693765bdd621e0d3d70d73596759b1af9ccdb8b745551a9d46b74d539191e73bf931d16b20771f97394981775f2133e35cd145578af1ecd12d4f360d318f71519a4f9e13d365adc937511925c4cf1995e91656f1b76b0d69107929995f35e417604b538591997417e3b1d2479e512f05a73b044579b192cd552dcb71a14d2b9e71871551e099c5275cf53c3211494add55b1490f1b851b324977f123845311f4a75522db49590f41b1a773089e1f14e10d1d1c9b6553d11426a9d4a051a773bd80d395059343143d9963cf09c455497a705b65c24517923113b321ce4bd11214c5bd90793185cb294301743d2dcd55432d895ba1146526023d15ab754195af41986140833f3d11570c230d27d40fb15ad3811a1b191568e45509d6d251212cd130d58d3ca2d98781605d170133036b64b0756154890f710f1619c4f15249a515b3098bc104335812d2df8143413976418b9611145529651d344588791eeb0300954b84e1436393552d115c18a915b4a012e5318d6211690363411598891d5e25cd895906129561d41123865f281344b507c522b290b1954b4d09610650f1113b0c7152e59d014c21907906476354158b603581331123fc8049c1d219ac979150d513255807048b2912c1124cf17911134d29384b0ad703454213a145270690c917377d01840540b819278109571a44b519b30404714d104bb943087db82165834435158508c2c15623dd01905c810ad189d1a170434d96919307710123320e1446497312cc80390964151f05c5516282712d6b1100b9498510850b3285d1c961340550752249503a11393043b5ce1508114c1c19d8269011219d4b068729012f450586215854b0c7db0101862138521147534b88b54327814019506f04c1b0050a0b1d108d790c51705111b1120584d160c111ed64810b3094b1a4340884055b2113cc451533108349116c5530a14b489e091220c207057505d301a1913722580e2502d3041551988255e5031944f10560a1a3440b4509c30931164854b8313108495b14f1041181a481067a5b2125005111c8590552442cf1414897c2039c0a1151811f2221852f082516c5141845a2b5111c03119042498a773d21005581160941f0185503330490c964998191c50d2061424578090a3007259140238c5984715540a138253229854b159412014847c914

def greq (n prev tab k v r : ℕ) :=
  let raw := Nat.land (Nat.land r (Nat.shiftRight gsum (Nat.sub (Nat.sub 17059 n) prev)))
    (Nat.shiftRight gdiff (Nat.sub (Nat.add 5251 prev) n))
  let bits := bif Nat.beq (Nat.mod v 256) k
    then gskip (Nat.succ (Nat.mod (Nat.shiftRight v 8) 8)) raw else raw
  gpick n prev tab 9 bits

def gtail (k v : ℕ) := bif Nat.beq (Nat.mod v 256) k then Nat.shiftRight v 11 else v

def gwalk (n tab target lim : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
| 0, _, _, _, seen, cost =>
  (seen == target) && decide (cost + L ≤ lim ∧ lim ≤ cost + H)
| k+1, v, prev, r, seen, cost =>
  let i := greq n prev tab (Nat.succ k) v r
  let x := glookup tab i
  ggood prev (Nat.add n x.1) &&
    gwalk n tab target lim k (gtail (Nat.succ k) v) (Nat.add n x.2)
      (Nat.sub r (Nat.shiftLeft 1 (Nat.sub 2941 x.1)))
      (Nat.lor seen (Nat.shiftLeft 1 i)) (Nat.add cost (gprice prev (Nat.add n x.1)))

theorem gwalk_spec {n tab target lim k v prev r seen cost : ℕ}
    (h : gwalk n tab target lim k v prev r seen cost = true) (α : ℕ) :
    ∃ ord : List ℕ, ord.length = k ∧ (seen ||| bitset ord) = target ∧
      ∃ z : ℕ, L ≤ z ∧ z ≤ H ∧
        (D:ℚ) * links ((α,prev) :: shift n (ord.map (glookup tab))) +
          cost + (k:ℚ) * D + z = lim := by
  induction k generalizing α v prev r seen cost with
  | zero =>
    simp only [gwalk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨[], rfl, by rw [bitset, Nat.or_zero, h.1], lim-cost, by omega, by omega, ?_⟩
    have hc : cost ≤ lim := by omega
    simp [shift, links, Nat.cast_sub hc]
  | succ k ih =>
    let i := greq n prev tab (k+1) v r
    let x := glookup tab i
    simp only [gwalk, Bool.and_eq_true] at h
    have hv : valid D prev (n+x.1) = true := by
      rw [valid, Nat.beq_eq_true_eq]
      exact Nat.eq_of_beq_eq_true h.1
    have he := tariff_spec stem.nz hv
    obtain ⟨ord,hlen,hm,z,hl,hu,hz⟩ := ih h.2 (n+x.1)
    refine ⟨i::ord, by simp [hlen], ?_, z, hl, hu, ?_⟩
    · rw [bitset, ← Nat.or_assoc, ← Nat.one_shiftLeft]
      exact hm
    · change (D:ℚ) * links ((n+x.1, n+x.2) :: shift n (ord.map (glookup tab))) +
          ((cost + tariff D prev (n+x.1) : ℕ) : ℚ) + (k:ℚ) * D + z = lim at hz
      change (tariff D prev (n+x.1) : ℚ) = D + D * wt prev (n+x.1) at he
      change (D:ℚ) * links ((α,prev) :: (n+x.1,n+x.2) :: shift n (ord.map (glookup tab))) +
          cost + ((k+1:ℕ):ℚ) * D + z = lim
      rw [Nat.cast_add, he] at hz
      rw [links, Nat.cast_succ]
      rw [← hz]
      ring

def gtest (parts : P) (tab n v : ℕ) : Bool :=
  gwalk n tab (bitset (parts.map gtag)) (a+parts.length*D)
    parts.length v 352 (ginitial parts) 0 0

theorem gtest_spec {parts : P} {tab n v : ℕ}
    (hc : gcheck parts tab = true) (h : gtest parts tab n v = true) :
    Step D L H a ((40,352) :: shift n parts) := by
  simp only [gcheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨ord,hlen,hm,z,hl,hu,hz⟩ := gwalk_spec h 40
  rw [Nat.zero_or] at hm
  have hsub : parts.map gtag ⊆ ord := by
    intro x hx
    exact (bitset_spec _ _).mp (hm.symm ▸ ((bitset_spec _ _).mpr hx) : (bitset ord).testBit x = true)
  have hp := (hc.1.subperm hsub).perm_of_length_le (by simp [hlen])
  have hp' := hp.symm.map (glookup tab)
  rw [hc.2] at hp'
  refine ⟨_, List.Perm.cons _ (hp'.map (fun p => (n+p.1,n+p.2))), z, hl, hu, ?_⟩
  rw [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_mul] at hz
  rw [add_right_comm] at hz
  exact add_right_cancel hz


def gtab0 := gtable (contracted 0)
def gtab1 := gtable (contracted 1)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem gchecked0 : gcheck (contracted 0) gtab0 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem gchecked1 : gcheck (contracted 1) gtab1 = true := by decide +kernel

def grecords : ℕ → ℕ → List ℕ → Bool
| 0, _, _ => true
| k+1, n, x::y::vs =>
  gtest (contracted 0) gtab0 n x && gtest (contracted 1) gtab1 n y &&
    grecords k (n+1) vs
| _+1, _, _ => false

def GBlock (u v : ℕ) :=
  ∀ n t, u ≤ n → n < v → t < 2 → Step D L H a ((40,352) :: shift n (contracted t))

theorem gchain {u v w : ℕ} (h : GBlock u v) (g : GBlock v w) : GBlock u w := by
  intro n t hu hw ht
  by_cases h' : n < v
  · exact h n t hu h' ht
  · exact g n t (by omega) hw ht

theorem gblock {u k : ℕ} {vs : List ℕ}
    (h : grecords k u vs = true) : GBlock u (u+k) := by
  intro n t hn hm ht
  induction k generalizing u vs with
  | zero => omega
  | succ k ih =>
    cases vs with
    | nil => simp [grecords] at h
    | cons x vs =>
      cases vs with
      | nil => simp [grecords] at h
      | cons y vs =>
        simp only [grecords, Bool.and_eq_true] at h
        by_cases hx : n = u
        · subst n
          rcases (show t = 0 ∨ t = 1 from by omega) with h'|h'
          · subst t; exact gtest_spec gchecked0 h.1.1
          · subst t; exact gtest_spec gchecked1 h.1.2
        · exact ih (u := u+1) (vs := vs) h.2 (by omega) (by omega)

end Sun.Large
end

/- RapidData -/
section

namespace Sun.Large

def g1200 : List ℕ := [0x100280620e0258520c,0x30084180490b,2,0,0x180400a4248580f,0x10440c01c8480a,0x340a4240610d,0x882907,
0x81c0520b,0x1803809,0x1002806,5,0x20391e,0x300a81c0600e,0x40c02807,0x2080200510b,
0x100300e0208480a,0x200600e0280580c81a03807810,0x420e4298580d,0x10290701002808812,0x4a0c,0xc0210600e0200480f,0x1883809,0x150430e,
0xac1c0410901402d06811,0x841c0400a,0xc0200721202806c0f,0xc030072120288680e,0x4198500f,0x1070104240520e,0xd0390b,0xc140300a,
0x10400c8248500c,0x2080180400b,0xc029060108250500d,0x80140380c,0x81906,0x8018050100250620d,0x3909,0x80180461643007010]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1200 : grecords 20 1200 g1200 = true := by decide +kernel

def g1220 : List ℕ := [0x1907,0,0x2807,0x601803a0801603c08211,0x420a0180480b,0x40841c0510f,0x20e42104b0d,0x3008,
0x520c41d0500b,0x60158420961402c06419,0xc029072100240580d,0x280600e0200490a,0x320c4210500b,0x140500d,0x103,0x84180400b,
0x461403407410,0x20e0200580e,0x1003c10,0,0x80140440d,0x420a01c8490f,0x1805,0x60108480b61803487011,
0,0x420c41c8410e,0x440c0390821603408011,0x1007,0x3107,0x1106,0,0x2809,
0x102906,0x70120280600d,0x2064100500b,0x8300c,0,0x41d85c12,0x81a04b0a,0xc04009]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1220 : grecords 20 1220 g1220 = true := by decide +kernel

def g1240 : List ℕ := [0x501002d86a0e,0x100300a8180390801242805815,0x2907,0x82807,0x280600e4240610d21c04088812,0x3309,0x72100248500d,0x206,
0x83007,0x1807,0x10f,0x40108390801202905a0d,0xe8280600f,0x20641103008,0xc82807010c368730f,2,
0x140300921483007810,0x440c8248500d,0x78100240682b,0x41405110,0x180b,0x1403008,0xc03307214c2c0700f,0x280921442c0700f,
0x2108,0x180600e0208480b,0x440e0200480e,0x2908,0xc1c04a0c,0x440c0200480a41603006912,0x150480c,0x10032088208500b02404c0b018,
0x81807,0x220801403210,0x490b,0x2907,0x641202c8600f,0x4108410a,0x30080208500f,0x1907]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1240 : grecords 20 1240 g1240 = true := by decide +kernel

def g1260 : List ℕ := [0x401442c0700f,0x8190400b,5,0x1908,0x100300701442c8610e,0x200a,0x200600e4208520b,0x280701402e06010,
0x300a0190500b,0xa01c05015,0xc0380841203507911,0x100500c8248500b,7,0x40250510d,0x440b,0xa0188380b,
0x30104240580c,2,0,0x1004,0x802006,0x500e8210510b21883407911,0,0x839084120298580c,
0x3109,0xe02004a0b,0x82807,0x180400e02606a0e,0x802809,0x641003007,0x883007,0x80280600e0200580c61a43808011,
0x1503009,0x407,0x64180480a,0x1c0620f,0x802106,0x10500e4298580c,0x20104288620d,0xa42805c0d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1260 : grecords 20 1260 g1260 = true := by decide +kernel

def g1280 : List ℕ := [0x82907,3,0x10600e4318710f,0x1084c0f,0x88210580c01a0480b818,0x21003086812,0x1d0410b,0x1403808,
3,0x38086120280600d,0x4084298580e,0x20601404009,0x20c82004910,0x20641c84b0b,0x103b09,0x1807,
0x64140620d21c03c08912,0x1502c8600d,0x208480a02004809914,0x2a0d,0x540c41c84010,0x1c0400d,0x440a81c0400b,0x1808,
0x83909,0x105010c2c06013,0x106,0x4010028064100280590c,0x60140310701042c87810,0x300741202c0660d01e04c0a016,0xc0380b,0x1407015,
0x2060100390a,0x118590c,0x8430921443006d10,0x802106,0x4110510b,6,0x1807011,0x40c839080120280600d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1280 : grecords 20 1280 g1280 = true := by decide +kernel

def g1300 : List ℕ := [0x1403007,0xc84009,0x10480a,0x300a02405815,0x400a01c04a0b,0x20500c4200490b41843408018,0xc03008,0x20440e0208480b,
0x88200500b,0x4208690e,0x180420e4240500b,0x814830072108368700f,0x3109,0x401482c0600e02204809814,0x300c41c05b15,0x200540c0208520d,
0x10300e0218500e,0x19052104300a019,4,0x100a,0xe0200500e,0x41c0490a,0x320e,0x4010828064108240580d,
0x8500c,0x72108280580c,0x621202d8b418,0x200801483808418034080170360700f020,0x510b,0x41403808014034078100228500b017,0x2908,0,
0x5010c3006813,0x2009,0x82a10,0xc01c8510b,0x381604208813,0x290640e0200500b,0x108,0x1104b0d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1300 : grecords 20 1300 g1300 = true := by decide +kernel

def g1320 : List ℕ := [0x1004,0x400e4208520b01883487017,0x500c01c04a0d,0x10440c0250500d01c03c090130280540c01923406c0e01f,0x41c0400c,0xc0310d,0x105911,0x28080120288600d,
0xc1804209,0xa0200490a61603007012,0x20060148500b,0x103b0a,0x320c0208480b,0x30104360a11a,0x80e02004815,0xc028070104288610e,
0x102009,0x6414030072100240500b,0x520c0200480a,0x300801c04810,0x400e0208580c,0x1212,0x200600e0200500d,0x500c01e05114,
0x8200590d,0x200c01c0400a,0x100600e4290580e,0x140410a,0x400a8180400b,0x1003107,0x41003908,0x30f,
0x106,0x1483007010c2405a0c,0x400c0200901a04008816,0xf,0x2806,0x180400921442c8610f,0xa01c0500b,0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1320 : grecords 20 1320 g1320 = true := by decide +kernel

def g1340 : List ℕ := [0x180501403807810,0x100400e0208761b,0,0x50160300680e,0x248690e,0x110,0x208,0x10330921683006813,
0x2080188380b,0x200c42507011,0x2a0601102808814,0x320a8180390a01c0440901d,5,0,0x8320d,8,
0x40841403013,0x480b,0x1803808,0x1483108,0x84140380b01803407010,0x2e1b,0x100490a,5,
0x80180a,0x60100320901402d09815,0x300a01803a08,0x40c028062110280590e,0x100480b,0x105,0xc84109,0x3809,
0x801442c06811,0x721643988014,0x1003809,0x6414030070104240510b,0x10300e0250500c,0x290600e4200490b,0x2206,0x20e0200490c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1340 : grecords 20 1340 g1340 = true := by decide +kernel

def g1360 : List ℕ := [0x210b,0x10500e0200480d02284889815,0x20d,0x44180490b,0x110410901483086a0e,0x1483007,4,0x22080140300721002406010,
0x83009,0x2108,0x4140400d,0x100400a41803a09,0xc02106,0x1002908,0x81804009,0x100420a01c0480e,
0x180390801603006811,0x601c8490c,0x108,0x407,6,0x8280620e42886214,0x1004,0x4188380801203c08816,
0x41883810,0xa0198480a0160300680e,0x60140390d,0x100290c,0x88140380801242805a0d,0x841804214,8,0x200e03006815,
0x2405a0c,0x390e,0x520ec2806012,0x601484810,0x50104240500c,0x22060140310701042c86811,0x320e42405315,0x1103008415038080124280580d01c83c08114]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1360 : grecords 20 1360 g1360 = true := by decide +kernel

def g1380 : List ℕ := [0x320a0180500d,0x500e0208480a,0x42907010,0x200a4180660e,3,0x20c01c04309,0x802105,0x410039096160308700f,
0x82005,0x140380a,0x148300c,0x290600e83007813,0x62108240580e,0x2807,0x1c0400c,0x14032070100248580c,
0x1c0510b,0x82005,0x8280620e4280580d,0,0x2a0d,0x801805115,0x108400b,0xc02106,
0x40c0300a,0x81403007416c3408111,0x41c0410b,0xa41e0480b21843889013,0x1002909,0x803009,0x20a01c04209,0x8520d,
7,0x188410d,0x100300a01d0400a,0x102006,0x200620e0250610e,0x80200580e0258520b018034078100240500b81c,0xa01803a09,0x180640e02104811]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1380 : grecords 20 1380 g1380 = true := by decide +kernel

def g1400 : List ℕ := [0x2c8700f,0x100500c41c0440941442d0680f,0xc0218480b,0x300e82805913,0x1002808,9,0x100280701203107010,0x200801242805a0d,
0x400a01d0480a,0x414831074160300680e,0x400d83b0821203006811,0x621002406a11,0x300801202d0600d,0x4150480b,0xc0310801203108011,0x10280640e0200480e,
0x1984309,0x400d05014,0x20080200600e,0x420e0208500b,0xc02906,0x41102806012c280a01f,0x401d0580c,0xa01803908,
0x2060140480b81803507810,0x20a0240500c,0x80240600e,0x701202a0580c,0x500c0200680e,0xa01643006911,0x88390a4184340700f,0x180601002405010,
0,0x100310821242807813,0x80190501244009016,0x80190420a,0xa8190410f,0x801804009,0x106,0x82008]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1400 : grecords 20 1400 g1400 = true := by decide +kernel

def g1420 : List ℕ := [0x64180450b21803c08813,0x601402c07010,0x190600e02806a11,0xc03008,0x200a4288600d,0x20088188410921803407011,0x30080208500e,4,
0x380d,0xc02806,0xc0320c,0x1208312,0x84009,0x8470c,0x44188390d02284c0a81c,0x280841243107012,
0x802b0e,0x83007,0x90320f,0x81c8500e,0xc0490a4160308700f,0x32100240500b21e0478a016,0x81804,0x102b0b,
0,0x601083a0d,0x320c0200590c,0x188380a,0x64148410a,0x4180430a4160300690e02004c0a11d,0x19050104258520b,0x4140400901603007012,
0x400a01803808,0x200c0200480a01603007012,0x1c84009,0x882807,0xc03108,0x83b0a,0x83908,0x60158390901603007013]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1420 : grecords 20 1420 g1420 = true := by decide +kernel

def g1440 : List ℕ := [0x88510b,0xb01c84009,0xe42004a0b,0x20a4188510b2180358700f,4,0x180440a41c04309,0x104a13,0x1103009,
0x10b,0x40c01e8510c,0x10621a,0xc8290801203006812,0x401d0580e,0x60250610f,0x1072100280580c,0x200cc2405a10,
0x400c01c04009,0x1003007,0x83808,0xc04c0b,0xa01c84109,0x83a080124280600d,0x2906,0x60148580c,
0x2108248600d,0x8140410e,0x1030084120288600f,0x10088124298590c,0xe02007811,0x84140390901482c87810,0x20701002485111,0xc8400a01c03c0d01c,
0x1083a0a,0x2008,0x1060104258500b,0x2c08012028058110264508d81c,0x400c0280f,0x600e42105a0d,0x190601002c0600f,0xe0218490a01843407813]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1440 : grecords 20 1440 g1440 = true := by decide +kernel

def g1460 : List ℕ := [0x100300a8240500e,0,0x4288630d,0xc0380801603008011,0xe4240500b,0x108,0x190400ac240520b,0x100301002e0700f0240600e023,
0x81403008,0x3007010c240500b01803408014,0x108,0x600e4240540b,0xe0240520c,0x60140480a21803407a11,0x801404011,0x301342885c0d,
0x208,0x280600e02004b0b01a0450c11b,0x20080240600d,0x200c01c8500b,0x20801c8600e,0x831070104240510b,0,0x1884113,
0x200500e4210700f,0x8300c,0x40200500b,0x41404009,0x8418038080134280a817,0x20801c84313,0x2c0680f,9,
0,0x8490d,0x1810,0x8390e,0x150400a,0x100290701202c8600e,0xc02009,0x107]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1460 : grecords 20 1460 g1460 = true := by decide +kernel

def g1480 : List ℕ := [0x18050140300680e,0x520e0240500b,0,0x104109,0x1005,0x2007,0x2007,0x100280701243409819,
0x20721002407910,0x31072120280680e,0,0x18064128288590d,0x210501002e8610d,0x1004109,0x1082120280580c,0x1002908,
0x480b,0x29070104240580d01c8400a019,0x10300c01c0400a,0x2005e0c,4,0x400c83909,0x48148600e,0x1a09,
0x300c0260510b,0xc0220621002886c0e,0x402005a0c01b03808011,0x80150300c,0xa01803809,0x100a21883407315,0,0x100248510c,
0x420c42405314,0,0x106,0x641483008,0x10390b,0x1005810,0x41403a0a,0x188400b01803507812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1480 : grecords 20 1480 g1480 = true := by decide +kernel

def g1500 : List ℕ := [0x40c03809,0x200520e02c0600e,9,0x8320d,0x30164300680f,0x180500c02c07c11,0x801c8400e,0x801803a10,
0x20c01c8400901403006810,0xc02108,0x240580c,0,0x401d8520b,0x20a01c0480c,0x180400e4248610f,0x18072100258500b,
0x290600e02006011,2,0x20701803887810,0x8210641403407813,0x1074124290600e,0x8230600e8258580d,0x210941603407210,0x100300c82084b0a61a03887816,
0x148310721804009013,0x500e0200490a2164348701c,0x180600e4200680f,0x200500cc280600e,0xc02108,0x601002809,0x64240620d,0x29060128288580d,
0x80180380d01c03c08011,0x1808,0xa0200480c,0x20e42c06218,6,0x180421002d06014,0x2305,0x221202c86011]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1500 : grecords 20 1500 g1500 = true := by decide +kernel

def g1520 : List ℕ := [0x8280b,0x100500c01c840092144300680f,0x200500e4208500b01803407015,0x2808,0x3808,0x180500e4208480b,0x70240530b,0x100400c4290710f,
0x4180400a,0x300a4280600d,0x1206,0x220c0240610f,0x41405215,0x1807,9,0x40180380a2174300680f,
0x74160360740f,0x40c02185018,0x42100248500c,0x120701043006810,0xa0280580e,0x20a01c0580c,0x4148300b,0x40140390a,
0x441404009,0x2060148390e,0xa104240520c,0x10480b,0x400c01d0400a,0xc82006,0x420a,0x100280620e0200600f,
0x40148390f,0x10500c41d0490a01c05c0cc1e,0x10540c4280700f,0x10a,0x188480b41ac3987813,0x6014032070100280600e,0x107,0x240510b01e0448901402c05c0d81c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1520 : grecords 20 1520 g1520 = true := by decide +kernel

def g1540 : List ℕ := [0x390b,0x802809,0x882907,0x4100400a,0x2887012,0xa01803b0c,0x30070160300690e02044c0a015,0x640e0258550c,
0x1c0470f,0x300881c84c0b,0x1038082120280600e,0x100300801883a09,0x100320b,0x300e82c0600e,0x1807,0x200521082d87113,
0x190801242d07310,0x200500e0240580d,0x60100280621803b08011,0x80148380b,0x801808,0x6014030070110280680f0200500b91c,0x10400c01c8600d,0x2084140400a016c3007110,
9,0x8180560c02c0680e,0,0x1c0480d,0xa0280580e,0xc8210660e02405013,0x100390801203408011,0x180390c,
0x109,3,0xb8360700f,0x3408,0x200801202c8600d,0x20a0180410b,0x400a0288640d,0xa01c0400a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1540 : grecords 20 1540 g1540 = true := by decide +kernel

def g1560 : List ℕ := [0x8290701403808812,0x80140300821402c0610d,0x841403808,0x520c01c04d13,0x721202c0600f,0x3007,0x400a01803808,0xe4250500d,
0x1484009,0xa01c0400a41603c09a17,0x108280701603507810,0x4260500b,0x1106,4,9,0xc03207012029069102220480a818,
0x603487210,0x80168410f,0x20600d,0x500c41c0580e,0x4109,0xc02807,0x8200520c01d05010,0x400c4200580d,
0xa4240550b,0x82909017c580d01e,0xa0180490b,0x4180580f,0x109,0x41985b0c41c03c88211,9,0x60150390a,
0x3007,0,0x300e02c0610d,0x290620e4300680e,0xa41d0400a,0x180521002405010,0x210521282885a0e,0x1003809]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1560 : grecords 20 1560 g1560 = true := by decide +kernel

def g1580 : List ℕ := [0xb41a03d0981402a0600c825,0x200801203007910,0x40100310a,0x8400b01a03807810,0x501042505413,0x30104248680f,0xc0490b,0x418838082120280580d,
0x8320b,0x4180440d,0x108410c,0xd0380801282c08111,0x41c0480b,0x200a01c0420b,8,0x200a0160308710f,
0x300a0208520c,0x200d,0x320e42806213,0x3008,0x4208480c,0x84148590e,0x60140480a,0xa0188400a,
0x10440e0200500e,0x1084b0d,0x1a0601643086a12,0x340a81c840090150340700f,3,0x107214c2c8600e,0x83007,0x108480e,
0x820080130288610e,0x20802d06013,0xa41c8480f,0x3808,0x80400b,0x1c84915,0x8140300821402d0600d,0x220841c04a0b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1580 : grecords 20 1580 g1580 = true := by decide +kernel

def g1600 : List ℕ := [0x2107,0x103d0901803408d12,0x20642c0620e,0x541402e06e22,0x600e02886013,0x1404109,0x681883c0a,0x2080248630d,
0x601883809,0x44100240580c,0xe0200480e,0x310a,0x20080140610d,0x3208,0x4188380821282c0690f,0x10c,
0x1083208,0x107,0x248510b,4,7,6,0xc0320f,0x28060104288580c,
0x1005,0x501002b06a0f,0x31092170318680f,0x4180400921a0400881402c06c0e91f,0x14831070100280580f,0xe0218480a,0x60108400d,0x60140300c,
0x400d0280701002c06811,0x8320a01603007014,5,0x1a06,0x1c0420a,0x190490b,3,0x400a2164300721a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1600 : grecords 20 1600 g1600 = true := by decide +kernel

def g1620 : List ℕ := [0x1907,0x3b0921603487013,0x100300801402c0610d,7,0x20a8240500e,0x401c0451b,0x4810,0x18052164310690e,
0x42120280680f,0x40e42004a0a4184400b81b,0x2909,0x200520f,0x42164348700f,0x120280610f,0x84a0b21883b08915,0x6010828074120288580c,
0x2009,0x1a08,0x1907,0,0x2105,0x10830070108280600e,0x442c8680f,0x148310841402c8620d,
0x8280701002405e15,0x2008,0x4110280c,0x2908,0x8180480a,0x220a,6,0x220841c05812,
0x210500d01e04008812,0xa4188400a,0x490b,0x500c01c0580f,0x230a,0x8829082120280690e,0,7]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1620 : grecords 20 1620 g1620 = true := by decide +kernel

def g1640 : List ℕ := [0x1c0400c,0x601805910,0xc0380821402c8600e,0x803008,0xa0188400a,0x4168580d,0x41c0580c,0x1583b0a01c04009013,
0x500e02c8690e,0x1a0a,0x621643008012,0x2006,0x2808,0x198400921442c0a015,0x60148500e,0x81808414c2c068120260540b017,
0x3007,0x620e42189214,0x2307,2,0x10500e42006714,0x2008,0x20c,0x300e,
0x620e0240540b2184340710f,0x2207,6,0x84150310841202c8610e01e4400b017,0x31088120290590d,0x580c,0xa,0x10400a01c0480d,
0x10600e4240580c,0xa0180380821403006a0e,0x1983a08,0x100290a,0x601903a0a,0x2106,0x200c8218480a41603587813,0x400a0180380821403888013]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1640 : grecords 20 1640 g1640 = true := by decide +kernel

def g1660 : List ℕ := [3,0x100310f,0x100410f,0x420e82407810,0x8480a0164300690e,0x1805,0x300e4210500b,0x180520f0200490a01643087914,
0x490a,6,0x40c8480b,0x802906,0xc8280701002405b0c,0x801c8400b,0x6018038080120280600d,0x180500c01c0410a,
0x61042d0680f,0x200641403007,0x190500c01c8490a,0x4108380841242805811,0x140580e,0x8400b,0x601003109,0x6814030070124290580c,
0x3808,0xa,0x300a41c0530c,0xd0540b,0x41803a0c,0x2809,0x290701282d8600d,0x380d,
0,0x84280580c,0x83107,0x100300c01c0420901482c0600e01e0440b320,0x1d0500c,0x290821202c8701e,0x188420a,0x140490a01643006917]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1660 : grecords 20 1660 g1660 = true := by decide +kernel

def g1680 : List ℕ := [0x400a0200610e,0x20a0240510b41803408026,0x68188580f,0x100300721082806011,0x2006c1c04109,0x841c0580c,0x20a0290630d,0x8c250500c,
0x620e4240500d,0x180401403007011,0x100480d,0x30080180480a01604409814,0x4c17,0x300801d07412,0x200501083407812,0x30084208540d,
0x84b0a,0x300761042506012,0x1807,0x20080148380c,0x190541683086814,0x300881483a0c,0x4150320b,0x420c01c0440a4160318700f0200440a817,
0x440e0208520b,0x18590c,0x180600e0200480a,0x18480b,0x802108,0x190500b,0x1005,0x300c01c04009,
0x2908,0x380a,5,0x1803908,0x600e02004d0b,0x105,0x1c0510c,0x410a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1680 : grecords 20 1680 g1680 = true := by decide +kernel

def g1700 : List ℕ := [0x20084188380801303407910,0x3a0b,0x210641202886011,0x80190641403407810,0x100480a2160340710f2208440c01b,0x2006,0x4140300701643106a0e,0x2809,
0x180520e82008011,0x901443106a13,0x4104240580f0220480a21e,0x76104288680f,0x8248500f,0xc02807,0x310a,5,
0x500e82c0600d,0x300a4180380801402c8610f,0x10421042485810,0x421202c0600e,0x80420e,0x60240510c21c44108813,0x41803909,0x30072104258500b,
0x100320e8248500b,0x100500c0200480b,0x1503007,0xc8410b,0x41483a0a,0x841c8400b,0xc02809,0x30721082985c0e,
0x440c01c85911,0x8380861202885b0c61a83807810,0x1403007,0x8220a,0xc0200500b41a03e8a716,0x1484a0a,0xc0200480a,0x300c01c0610e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1700 : grecords 20 1700 g1700 = true := by decide +kernel

def g1720 : List ℕ := [0x100500b,0x10390821403006a0e01e0420881e,0x88180590e,0x100500e0258680f,0x8390f,0x1483810,0x190500ec2a88111,0x10034104240520c,
0x100380a,0x3a13,0x441c8490e,0x81a08,0x601003808014,0x30070100288580e,0x105,0xd8280600ec200580d21c03c08013,
0x100380e,0x2008014030080140300710f22004409814,9,0x4248630d,0x200c42407213,0x190841443487a14,0x420c01c04414,0x300a01903909216c3007912,
0x41094180440b81a,0x1104815c300981402a,0x500c8288580d,0x4148450f,0x841483809,0x8410c,0x100f,0x4080148420d,
0x400a0240520b,0x601403209,0x31080124280580c,0x20680e,0x1803908,0x30104240500d,0x18060100240500c01a03887a11,0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1720 : grecords 20 1720 g1720 = true := by decide +kernel

def g1740 : List ℕ := [0x40148310d,0x83808,0x480a,0xc0200580d,5,0x420a42c8610d,0x8380801202985914,0x601c8440a,
0x88280b,0xd,0x500c41c04009,0x260510b41803407012,0x2006,0x50100240590c,0x4110480a,0x1082a0701143006b0e,
0x208580c01a03808812,0x84208500c,0x80e02106016,0x82808,0x40e4200480a,0x280660e02c86011,0x200681483b0f,0,
0x400941402c87110,0x110400a02886813,0x481c0400a,0x420c0240500b,0x500c01d0400a,0x803109,0x8410a,0x401c8490f,
0x103009,0x10500e0280600d,0x600e0200500b,0x600e0280580d,0x40140320b,0x180400e0200490b,0xa,0x500c01c8480a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1740 : grecords 20 1740 g1740 = true := by decide +kernel

def g1760 : List ℕ := [0xc0208510b,0x601002a0700f420c440981d,0x10030080148480a,0x190500c0218620d,0x110,0xec280580c,0x10520e4248511d,0xc8210521202805b0d,
0x1c8410b,0x14031090140308680e,0x29062100288580f,0x100290721402c0600d,0x80180c,0x520e0200490c01a03808011,0x400b41c03d08513,0x380801402c0630d,
0x20e4280610d,0x1806,0x8300701202887810,0x2088198400b,0x2009,0x10400a4210480c61c0440901e,0x1803909,0x8180500c8210500b41803c08817,
0x1483b08,0x103008,0x4312,0x40150510b0180440a81a,0x1b0600e02c0720f,0x10300d,0x500e02d06c1b,0x310b,
0x108290601002405b0c,0x60100480c,0x1009,0x2107,0xa01883c0b,0x18490b,0x300a02404c0b017,0x180390801402c06010]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1760 : grecords 20 1760 g1760 = true := by decide +kernel

def g1780 : List ℕ := [0x60100280901603808012,0x280b,0x100380801282c0640d,0x100300e0200480a41603008011,0xc0240510b,0x2005,0x158300881a03807811,0x8190a,
0x40348700f,4,0x411,0xc0300701042805813,0x81c04009,0xc0200500b,0x400e8218480b,0x10500e0208500d,
0xa01c0510b,0x4140380b,0x340a,0xa4180380801242a8590c,0x10420e0240500c,0x300901643006810,0x1006,0x20160300680f,
0x1c04b14,0xc01d8480c,0x210500c01c0400f0240500a81a,0x641803808,0x60248510c,0x1060100300700f,0x681c04409,0x400b03006d10,
0x400c8480f,0x400c41c8410a,0x200a4188390e,0x200e0210520b,0x10300a82885813,0x210600e0200580c,0x1083009,0x200490a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1780 : grecords 20 1780 g1780 = true := by decide +kernel

def g1800 : List ℕ := [0x250500d,0x300881c0410b,0x300e03186910,0x180e,0x1083c09,0x209,0x80280621002805a0c,0x100520e0240580c,
0x280b,0xc8310701002407110,0x4188410c,0x40240600e,0x1c85914,0x84b0f,0x8c1c04009,8,
0x400a41c0420b,0x290921482d0600d,0x401002485815,0x1804210c2a0600e,3,0xe0280580c,0x1003908,0x400a01d04a0a,
0x140400a,0x2808814,0x200601002b0a,0xc0208580d,0x2806912,0x80180801203107011,8,0x310b,
0x32088198480c,0x500c41c8480d,0x1b070120280590c,0x30082180380a81b,0x400c0210500c,0x188480c,0x180480c,0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1800 : grecords 20 1800 g1800 = true := by decide +kernel

def g1820 : List ℕ := [0x400a0248510c,0x601c06012,0x1007212c2c0680e,0x8480c,0x1402c0660d,0x801504209014c2c8680e,0x20a01884009,0x500c81c84b0a21803507010,
0,0x44148390a,0x801a0c,0xc82a07,0x200501402c07013,0x110380b,0x4210,0xc030072104240500c,
0x100280621443407c10,0x10400c01d0420a01603408013,0x220a81c0400c,0x64100280600e02d86010,0x280600e02806120,0x60208490c,0x84140300b,0x820060104280590c01a84008912,
0x50104240500c21a03807911,0x4100410c,0xc83808,0x401403a0b,0x410032082124280620d,0x801202d06110,0x1883808,0x20050100300700f,
6,0x80148500b,0xa41d04a0b21843887810,0x8300721082505a0c,0x200a41c0400921403006811,0x88290c,0x4258500c,0x60148330e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1820 : grecords 20 1820 g1820 = true := by decide +kernel

def g1840 : List ℕ := [0x1584009,0x180620e0200480d,0x1d84211,0xa0200611c,0x841884113,0x4240550d,0xa0208540f,0x82809014c3489014,
0x4009,0x1403007,0x1907,0x3910,0x300c02084a0e,0x1007210c280590e,0x18060100240580f,0x40140310b,
0x10480a,0x4148380941402c0610d21c43c080130280540e02004408c12828,0,0x8300701282d0610d,0x802008,0x280801442c0680e,0x40a0218500b,0x8180440e0200500c,
0,0x200e4288590c21a038079100220540c026,0x180380c,0x14831070100240580c220048098150300648e01e,0x4148500c,0xa8480a,0x200500c0200520b,0x1404009,
0x500c4200500d,0x2006,0x80390e,0x1106,0xe82985d16,0x500c42006011,0xc41c0490b,0x80310721002c8d821]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1840 : grecords 20 1840 g1840 = true := by decide +kernel

def g1860 : List ℕ := [0x2b0e,0x500c02906112,0x441803808,0x10c240500b01803407110,0x150400901542c8720f02284c0a018,0x110600e4240500b01c03f0f023,0x40a4180380881402c0700f,0x10030094160340700f,
0x22084180390921403408111,0xa0180500b,0x210500c0200600e,0x1403207212c3c0ab16,0x8420a,0x20621603407011,0xb01c43c88822,0x480a,
0x148410b,0x310d,0xa0250590c,0x200500e4280701c,0x1c8490a,0x10490e,0x41603007014,0xa,
0xc81d04a0b,0x20a0180380c,0x200c,0x500e0280580d01c04009818,0x1083207,0x1205,4,0x801503408,
0x1503108,0x3008,0x41c04209,0x500b21a03809816,0x80250500f,0x40188380d,0xe4258510c,0x4010031070104248520b01883c08812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1860 : grecords 20 1860 g1860 = true := by decide +kernel

def g1880 : List ℕ := [0x60248510c21a03888113,0x500c42408814,0x240590c,0x20084188480c,0x140380d,0x60148480b,0x40c8420b,0x1082907,
0x10c2886a0e,0x340e,0x320c01c8400c,0x148530b21803408011,0x80140380a0184360700f,0,0x8180620e0240580d,0x185810,
0x20088140300761082d06814,0x180500e0280590c,0xe82205c13,0x200520e02005318,0x4010029070100248500c,0x300a01d04a0d,0x180901643009013,0x31082120280620e,
0,0x90280620e02084a0b,0x8380f,6,0x40a41803a0901603407012,0x11050104300680f,0x601c0410c,0x120420c41c8400c01c04089215,
0x500e82c88212,0x280620e8248500c,0xd43086a0e,0x501002405b0d41c44008812,0x200600e,0x60100308710f,0xa0200500e,0x442805a18]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1880 : grecords 20 1880 g1880 = true := by decide +kernel

def g1900 : List ℕ := [0x2005,0x81c0480c,0x1106,0xc04a0e,0x1905,0x200640e42d0610e,0x103107,0x108400a,
0x100300a01c04411,0x400c02007,0x400901402c8600d01c43c08024,0x2080148380a,0x801c0400a01603807810,0x110f,0x88200b,0x30080148310701282c8b818,
0x6b13,0x2006,0x81c0400b01ac3c08a28,0x801d0480b,0x4100280801402e86811,0x80180400b,0x40c01c07a11,0x10400a,
0x330a2168320680f,0xa01c8490b21a43889013,0x100280601002405010,0x2a08,0x500e42806011,0x8210b,0x19064104258580d,0x81c8410a01643007810,
0x83b0d,4,0xc8310a4164310700f,0x8021060100248500e,0x280a41603407c12,0x220a41c8420a21643007815,0x801c0400b,0x6010028060108340700f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1900 : grecords 20 1900 g1900 = true := by decide +kernel

def g1920 : List ℕ := [0x60100290761002c07014,0x290801203106814,0x82106,0x1083109,0x80290901442d0600e,0x10030080180580d,0x400a01803811,0x10500c41c0410a218c3408012,
0x883909,0x60110400901402d0600d,0x100280741242e0710f,0x10440e4248580c,0xc83908,0x4010029062190340700f02004409814,0x400c01e0400901402c0700f,0x41102a070138340700f0274540d81e,
0x1c0400c01a43887810,6,0x52128280680e,0x10480a01603807912,0x180400c02084c0a,0xd0280801683987812,0x400c0200901643887810,0x340c0290580c61a03807811,
0x220c,0x380a016c3006e11,0x400a4180380901402c07810,0x450c,0x4b0e,0x40148390a,0x80200480b,0x600e02005811,
0x5d0e,0x1c84009014034088130280680e020,0x188650d,0x8180500c01d8480a,0x3909,0x501002486817,0x18520e,0x220602004911]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1920 : grecords 20 1920 g1920 = true := by decide +kernel

def g1940 : List ℕ := [0,0x90390a,0x280600e0248500b,0xc0220500e02085a0c,0x20a42084a0a,0x200690f,0x1006014,0x1242c07412,
0x881883a0a01803407112,0x400a0180380821203407010,0xa0188430f,0x820070100290580c,0x80180440a01c0410a0160318700f,0xc01c8600d,0x601683086810,0x1083007,
0x480e,0x1d0410c,0xc0380801302c0600d,0x20901a03807814,0x1083b0e,0x839082144300a016,0x81804016,0x3107,
0x180400a0180380921603008015,0x1c8480a,0x10401242c0680e01e040888120280588b822,0xc1803909214c3086910,0x4100420f,0x148620d,0x1003a0901803407010,5,
0x40c83009,0x2a072110240500b41804809814,0x300c0240500c,0x2207,0x3809,0x200ac1d0480b,0,0x64240600d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1940 : grecords 20 1940 g1940 = true := by decide +kernel

def g1960 : List ℕ := [0x100620e4210490a01a03808812,0xa0200590e,0x28060120280580c,0x4190480a41603006a0e02a8580c81f,0x801804009,0x188420e,0x100300b,0x40c029062124288600de220540b81a,
0xe02488224,0xc41c8400d,0x83007,0,0x80380921c04009014,0x802086a13,0x140480b,0x320801403908016034870100260540c81a,
0x6414030076120280580c21c04c0a016,0x2105a1803407220,0x10621202885b0e,0x300a0188500b01a03807810,0x180400a01c0490a,0x110a,0x300a41c0400f,0xc0200821683007c12,
0xa01c0400a,0x180721202c0631f,0x190a01803789a14,0x11062104240510b,0x32080150300b01803408012,0x1d0410e,0x681c8490a,0x839082160300680f,
0x2486a12,0x150490b,0x2107010c240520b,0x40e8240500b,0x88500c,0x180801243006d13,0x43006f10,0x300801c0580c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1960 : grecords 20 1960 g1960 = true := by decide +kernel

def g1980 : List ℕ := [0x180420b01803d08013,0x11034092140328a818,0x2c06b11,0x320c02004812,0x41404b0c01c43c08012,0x320c,0x40e02004a0a,0x240640d,
0x802d06211,0x1002b07,0x300ac200641b,0xc0220601203187013,0x1484109,0x400e82007811,0x2004a11,0x641403808,
0x400a0188480b,0xe8280580e,0x10500e42005811,0x1807,0x2807,0x8480b,0x828082128280580c,0x300b,
0x8400a01683407913,0x190520e02184a0a21604188812,0x310a,0x108310841402c0600d,0x10300e0208520d,0x80280801202c8701402a45c0c019,0x19080128290580c,6,
0x3008c1d0520c01c03c08812,0x1183a09,0xc8320901443a07c12,0x1806,0x1084160300680e,0x180400c,0x801c0440a,0x20a0200480d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check1980 : grecords 20 1980 g1980 = true := by decide +kernel

def g2000 : List ℕ := [0x40c828082128290580c,0x18062124340a816,0x10400f,0x83a0a,0x801404009,0x100561402c86010,8,0x20c01c0490c,
0x2207,0x1c0500e,0xe0280600d,0x60280590c,0x400c03107,0x380c,0x300b,0x941443086a0e81e44009015,
0x20d,0x60124290580c,0x641c0500e,0x841c0410901402c0620e,0x44148380b,0x4180510e,0x83a08,0x100400a01d8400a,
0xe0280590c,0x1a0600e4208480d,0x801483008913,0x31082124280590e,0x100300a01c0490c,0xa41c07210,0x601c0500e,0x8280821883487818,
0x10600e0210520e,0x2808,0x10500e0240500b,0x360a01c0410c,0x1002907,0x41403207,0x200601484212,0x10030100308680e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2000 : grecords 20 2000 g2000 = true := by decide +kernel

def g2020 : List ℕ := [0x601c8590c,0x410028070104250500d,0x200c8280680e,0xa01883814,0x83007,0x1809,0x30128288580f,0x84009,
0x4280690f,0x401002809014c2c0600d,0x1c84a0b,0x100510e,0x220c01c0400901603008013,0x2086110,0x2806,0x401003809,
0x1403808,0xc0210621282a0710f,0x208480b,0x801403216,0x88480c,0x72144308680e,0x30088200490a,0x1b0500e4280700f,
0x1070100240540c220c4489031,0x1804b0c,0x2080140310701002806013,0xc83008412c280580c41c83c09014,0xc03009,0x2a0801202c8680f,0x440e82805b0c,0x400a01804b0a21603807812,
0xc01c8400b,0x642085c0d41c03c08112,0x520e4200500b,0x80188410921442c06111,0x4309,0x8300a,8,0x40148380901403006810]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2020 : grecords 20 2020 g2020 = true := by decide +kernel

def g2040 : List ℕ := [0x184009,0x100280a01643407613,0x41403008,0x420a4200580c01ac3d08014,0x1807,0x1a070104240500b,0xa02487915,0x400c0240500c,
0xc0290921482c8690e,0x3008,2,0x240510b,0x4218520f,0x4140300a,0x80180380801483407810,0x100280601202c86810,
0x10029080120280620d0224500a816,0x400e0240500b,0x8019038080124288580d,0x108,0x4108280e,0x180501042405c0f,0x1507011,0x441484b0e,
0x200a42885a0d,0x1a0d,0xa0180380821442c8600d,0x106,0x20a,0x8390c,0x4108290640e,0x721403407410,
0,0x200e4250500b,0x10,0x64180410b,0x12,0x500c01c04817,0x2082160308680e,0x2007]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2040 : grecords 20 2040 g2040 = true := by decide +kernel

def g2060 : List ℕ := [0x1c0410921803407011,0x8400b21843407811,8,0x881c0520e,0x80180380b,0x661202c8610d,0x29062100280580c01a03987810,0x142c0600d01c43c88015,
0x180400a,0x1004812,0x82007,0x2108250620f,0x10440e8280691e,0x2207010c290580c4220500a917,0x420c02005c0d,0x601c0400c,
0x3060120280580d,0x20a0190590c,0x1403809,0x400a4280580c,0x20c01d0400a01603007011,0x601403086818,0x401442c06810,0xa01903e0d,
0x420a0190390821803487110,0x8300a,0x60184340700f,0xc02209,0x300a0180400e,0x2206010c2406018,0x100440e0200500e,0x500cc2406015,
0x1c8510c,0xc8410c,0x18080160340700f,0xa4288630e0224480a017,0x41002c06010,0x10430f,7,0x100530f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2060 : grecords 20 2060 g2060 = true := by decide +kernel

def g2080 : List ℕ := [0x250520c,0x180400c0240680f,0x1043407a11,0x601003007,5,0x1805010424070110240500a816,0x2b08,0x100380e0200480a016,
0x2008,0x400a01883908016c3006a0e,0x220a01884816,0x190430b,0x200520c,0x6014030070100280600e,0x100300c02009013,0x20e0210490d01c84409613,
0x41803808,0x820070100240a816,0x200601202c0600f,0x4190480d,0x1910,0x82006,0x60110400921482c0610d,0x500c01c0580c,
0x12,0x8290701042c0620d,0x400a01d0500b,0x642107010,0x10b,0x400c42d0680e,0x500c0248690e,0x70104298620d01c04489115,
0x104240580d,0x280a,0x420e0310680f,0xc01d0400901403c0991b,0x2080180490d,0x8280a,0x3a0a,0x80180380901443408219]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2080 : grecords 20 2080 g2080 = true := by decide +kernel

def g2100 : List ℕ := [0xc0600f62004409016,0x20a01c04c0b01803408012,6,0x8380f,0x84240510b,0,0x198380901c0400a81e,0x8210661603487810,
0x330e,0x180380821402d07010,0x110a,0x148400a,0x400a01c0480a,0x290821402c8610d21c03c89013,0x500c0300680f,0x60180500c,
0x801886811,0x3064100240510e,0x40e0208600f,0xc1804009,0x801e04010,0x14030080124288580c,0x80300b,0x400a0228480b,
0x70120340700f,0x1003007,0x300a41803a0801603587811,0x100300a,0x3908,0x390f,0x84248500c,0x10062104298600e,
0,8,0xc03007,0x40c82806,0x41002d08812,0x180500e42985814,0x8300701202c87a10,0x120901402c06211]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2100 : grecords 20 2100 g2100 = true := by decide +kernel

def g2120 : List ℕ := [0xc83208,0x400c0200601402c87017,0x150490f,0x21202906812,0x500cc2c0600d,0x42d8600e,0x40c02007010,0x108480a,
0x803908,0x1002a062100280580d01c0480a816,0xa01d0430c,0xc03109,0xa0210510b,0xa0180380a,0x1002809,0x40ac250600d,
0x40c029072104240500c,0x8300721402c06811,0x2080208500c,0x500c4200480aa1603007114,0x401503007,0x3008,0x3808,0x190600e4208600d,
0x8188490a,0x8390d,0x400e0208600e,0xd8590c42004409019,0x180420a,0x2006018041092180368700f0280550b81e,0,0x30080150480c21a04409018,
0x10510c,0x280600e0200500c,0x3007,0x600e4208480a01843407310,0x1804510,0x602006013,0x280f,0x1804309014c2c0610d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2120 : grecords 20 2120 g2120 = true := by decide +kernel

def g2140 : List ℕ := [0x380a,0x2308,0x140400a,0x100380a21603407810,0x8188420a,0x520b,0x110500d4200490a01a0540d81f,0x380c,
0x601003008,0x20801403a08c1683086b0e41e44008912,0x806b0f,0x1a070104240520b,3,0xa4250500ba180350791b,0x100500c42084a0e61e04008914,0x207,
0x4140590c,0x421282e07a15,0x1803a08,0x8180721402c0680e,5,0x601405810,0x41483107,0xc8240580c,
0x300841402c07010,0x8320981cc3d88813,0xa018838082200440ae16,9,0x300c0250520b21843408011,0x70104240500e,0x88180400a,0x40c02104810,
0x41586a10,0xc8280661002405910,0x200501002405515,0x40c01c0510e,0x100420a,0x190500b,0x20060150380a0160358700f,0x180410921402c0690e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2140 : grecords 20 2140 g2140 = true := by decide +kernel

def g2160 : List ℕ := [0xa,0x500c8248580c,0x20060100240500b01803807812,0x110400a019040090148300680e,0x107,0x14838080160340700f02004c0a018,0x400a01c8610e,0x100501202886810,
0x2806012c3007910,0x3313,0xc0200580e,0x8190921442c06019,0x20841406910,0x120620f,0xc02113,0x30088150390d,
0x148380a,0x300c01c0400b,0x140320b,0xe4288580c,0x300a4188490a01643488011,0x1c0400941883887810,0x2c06210,0x2006,
0x300a01d0590d,0x1984c0a,0x180621242d06616,0x1050108280610d,0x33070164300680f0200480a61a,0x8288580e,0x88400901402c8600d,0x190500c,
0x641804009,0x84b0b2180340700f,0x8280620e0200480a01a83887816,0x4209,0x481403808,0x280761402c06c12,0x8200520e0208480a,0x21002885812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2160 : grecords 20 2160 g2160 = true := by decide +kernel

def g2180 : List ℕ := [0x1809,5,3,0x20c02c0720f,0x200701002906f0f02044409013,0x210540e4310700f4220500b018,0x80300a01643807b12,0x601005120,
0x84220580c,0x82a06,0x805211,0x82008014c2e07011,0x320c41c05a0c,0x81c12,0x803311,0x842c8630d,
0x803007,0x10200480d,0x520c81c04009,0x100390801202805b0c,0x520c0240500c,0x801202c0600e,0x54120280580f,6,
0x4100288690e,0x180821483407811,0x40100280921403407013,0x80280a,0x100300801202d0600d,0x1083107,0x40c03007,0x520e0200520b0180348710f,
0x180500e0208680f,0x1906,0,0x82009,0x441084109,0x8400901403006810,0x1042405015,0x80120280600e02004809923]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2180 : grecords 20 2180 g2180 = true := by decide +kernel

def g2200 : List ℕ := [0x200701282c06010,0x80208480a41603487012,0x2008,0x140380901603008015,0,0x3007,0x44190620e,0x180620e83407810,
0x1403108,0x100280821843807812,0x1103007,0x1483009,0x4188480d,0x841243006b0e,0xc0290901603088111,0x20a0200600d01c43c08812,
0x10320c01c05e17,0x1404109,0x310b,0xa01883b0c,0x60108480a41603007813,0x10420e,0x10a,0x8400d,
0x10b21e04008913,0x20400a4188380821603006815,0x100280701042c0600e,0x30080158590c,0x6c2408019,0x8220c,0x300e02405b0f,0x8200500c42806012,
0x40280580e,0xa4180390801242906a0e01e44009114,0x148380901442c0700f0200440b019,0x4124290580c,0x210c2885a0c,0x140300730f,0x200701403006810,0x2100248610d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2200 : grecords 20 2200 g2200 = true := by decide +kernel

def g2220 : List ℕ := [0x414030072104288600d,0x621442c06010,0xa,0x8280601b,0x8180380801202c0600f,0x82084a0e,0x103a080120280590d,0x70120280590d,
0x60180380821403887812,0x8600d,0x64190500e,0x190520b,0x500c0240580c,0x188590c,0x100300801c8400a,0x200841c0420b,
0x620e8280580c,0x41403007,0x601042506a0e,0x180381202805c0d01c,0x150310f,0x1403209018834078112260500a818,0x90420a61603408011,0x10301002405814,
7,0x200480a41643107811,0x400e0200480c,0x401002c0680e01e04009a19,0x8180420a0200480b,0x220a41c0400b,0x320a4180580d,0x10a,
0x500e43086a0f,0x10500e42487c16,0x40e02084a0b21a438078110240500a818,0x2005912,0x601883808412030068120260540d8210480941302f,0x100340c4218610d01c8400a01a,0x1002c0b,0x8390901403887811]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2220 : grecords 20 2220 g2220 = true := by decide +kernel

def g2240 : List ℕ := [0x68180380801803507115,0xc0250590c,0x400c03007,0x20060100490f,0x60c02c0680e01e44089115,0x41404009,0xc1505810,0x100500c41c0490c,
0x741403106b0e,0x500c02806313,0x300c4210580f,0x108490c,0x200480a01643107012,0x8380d0224680d81c,0x721242986011,7,
0x60148380d01c03c08013,0x2a0921683408011,0x8240c,0xc42005b0d,0x420a,0x280621083006910,0x140420a,0x10400e0200480a,
0xc8430a,0x72180340771c,0x200500c01c0590d,0x420c01d0580d,0x40a4190390801442c07c12,0x200601d8410b,0x105,0x102805a0c,
0x28060160310690f,0x620e4200480a2160318680f,0x520c41d0400a2164400a031,0x1403109214c3006815,0x18050108240580e,5,0x300a01c0400d,0x100248500b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2240 : grecords 20 2240 g2240 = true := by decide +kernel

def g2260 : List ℕ := [0xc0230701603009916,0x30070108250620e,0x200c44008d12,0x210801202885811,0xc8400b,0x2094150300690e,0x390a,0xc0290600d,
8,0xa01c8500f82004409914,0x602004a0c,0x80180410c41e44009819,0x4009,0x400c0250580d,0x801d0580e,0,
0x2005,0xc01c84a0e22004589013,0x20062104258580c01c03c0b019,0x10300a01c8400a41603006810,0x4140600f,6,7,0x4110400941403488011,
0x2907d11,0x1070100240530b,0xa01c0480e,0x1006,0x20084198600f,0x1403009,0xe4248590e,0x21060104248590d,
0x200801c0590f,0x40200500c,0x10901402c0600d,0x200c,0xa01c04a0c01c44089113,4,0x8190380e,0x180721003807810]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2260 : grecords 20 2260 g2260 = true := by decide +kernel

def g2280 : List ℕ := [0x1808,0xc01c8400b01803807816,0x6018838090164300700f,0x821070108240630d,0x10520e02405d0c41c83c0a015,0x401803407816,0x10600e8200510b21803c09015,0x8200941402c06012,
0x41984a0c,0x10025878110264540b018,0x180410d01c03c08013,0x10600e42005114,0x400a01809015,0x1803909,0x80200480a01903808112,0x400e4240500e,
0x60140400a,0xc84313,0x140380801203888812,0xc4240640f,0x107,0x100620e0250680e0200480b819,0x180400a43007810,0x10300802405811,
0x100320a81c05212,0x420e8248600d01e0408a220,0x28062160300700f,0x400d0380e,0x8200721483807812,0x8030084120288700f42044c0a916,0x180421402c07016,0x1083309014c3807810,
0xc01c8580d,0x2408,0x180600e4200510b01b83887912,0x40188400c,0x500c81c0400b21803407c12,0x1483009016030088120280580c01a,0x120420e0280580d,0x40c03008]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2280 : grecords 20 2280 g2280 = true := by decide +kernel

def g2300 : List ℕ := [0x188480b,0x280c,0x68180400a,0x20080250500b,0x61a43d08012,0x200540c01c04814,0x20600e0218480c61a03c08218,0x41904b10,
0x490a21803507115,0x100280701a03c08412,0x100280600e02004b0b0180540b019,0x100300680f,0x44110490d,0x208014031072100240510b41a43807815,0x680f,0x1404009,
0x2008,0x66100288600f,0x300c0200490c,0x100601003808112,0x18052100280580d,0x190520c0208620e,0x180c,0x210c3407b10,
0x802a080144308680e,0x104,0xa0180420c,0x82128288600d,0xa01c04910,0x401c0600d,0x10701403006a10,0x4014830070120308b01b,
0x2009,0x1404009216c308690f,0x4240580c,0x1403007,0x10721202805811,0xc0280590c01c43c08620,0x210701242807110,0x400cc2507312]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2300 : grecords 20 2300 g2300 = true := by decide +kernel

def g2320 : List ℕ := [0x601703809114,0x8108290c,0x40c01c0490a,0x200600e02c8610d,0x4100300a2160310680e21e04c0a116,0x390821202905810,0x20a0188400921402c06011,0x8300701042a07423,
0x248500b61803807812,0x20084250590c41a03809015,0xc02809,0x2084198490a0168300680f,0x1040120280590f,0x420e0208480e0200488b818,0x80180601002885910,0x3808,
0x290601003088b12,0x2005,6,0xc41c0480d,0x841c0500c21a43808119,0x1072124280580f,0x480e,0x10801202906a0e,
0,0xa02006215,0x1403808,0x1002806,0x4109,0x440c8480b,0x10042104240600d,0x21042805b13,
7,0x8480b,7,0xc02a0741643087817,0x1082807413,0x601403008,0x4190480a,0x1c0510c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2320 : grecords 20 2320 g2320 = true := by decide +kernel

def g2340 : List ℕ := [0x1003909,0x280841243006a0f,0x801383808011,0x601c84a0e01e44489a19,0x72104240510b,0x1c0490a21c44909816,0x21003407910,0x88200500e42c0660f,
0x200500cc3007813,0x640e42004a0a,0x106,0xc02808,0x1c8580d,0x801c0490a016c300680f,0x21603487813,0x1031070100248500c,
0x380f,0x31096184348700f,0x520c01c05c0d,0x81c8410a21a83c09016,0x80140400c,0x8258610d,0x64100300d,0,
0x480b,0xa01804009,0xc82a07,0x108,0x80190601302c09a16,0x31070104310680f,0x41883808,0x8480c,
0x1006,0x60108380a01643487e14,0x29084168340700f,0x601083009,0x30080124280580e,0x10050120280580d,0x490d,0x10420e4248580e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2340 : grecords 20 2340 g2340 = true := by decide +kernel

def g2360 : List ℕ := [0x4200490a01883807810,0x4120280580d01e04089013,0x641806419,0xa01d06c0f,0x8820050120280580c,0x400a42006810,0x601002486211,0x300c42006216,
0x400a0288580c,0x490b,0x82085918,0x80180521202905912,0x10741502c8600d,0x1072120280590d41c83c09814,0x80240590e,0x148480b,
0x802185811,0xc428060100260500a81c,7,0x701603006811,0x801805810,0x20c0208531d,0xc828064104248500b,0x60220580e,
0x81807,0x3908,0x84180400a,0x52108280590d,0x100300a01c8410901603007810,0x841c0400b,0xc0288680e,0x1403107012c28088120280580b81a,
0xa42004a0b21a83808a14,0x380a,0x420a0180390801402c0680e,0x4200480a,0x10501042488812,0x8220901a03807b12,0x4180400901482c8610f,0x600e42c06010]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2360 : grecords 20 2360 g2360 = true := by decide +kernel

def g2380 : List ℕ := [0,0x40c83a09,0x80180701002405a0c,0x500c0208480b,0x20a0210480c,0x801d0400961803607122,0x20a0188390e,0x80190520c8210590c01a03807812,
0x28072100240580e,0x280d,0x40318700f,0x80148310901402c8610e,0x100320801442c07814,0x20e0280600e,0x8390941643488012,0x30080200600f02284c8a018,
0x440c0280580c,0x200601042487111,0x104240500e,0xd03009,0x10300e8210480c01c03c08815,0x6c2c86a1a,0x1a08,0x1405b0d,
0x19060104248580c,0x401002406b0e,0xc03d0a,0x400c820064108288600f,0x102805813,0x10500c01c8410c,0x380a0180340710f,0x18590c,
0x420c01d0410a,0x10600e0200500b,0x4200500c,0x84148460e,0x100420901442c0600e,0x20a41d0480a,0xa01c8480f,7]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2380 : grecords 20 2380 g2380 = true := by decide +kernel

def g2400 : List ℕ := [5,0x300b01a83c08413,0x20c01c0420961803d08814,0x280b,0x81807,0x64180348720f,0x1003008,0x10400a01803909,
0x902b082124280580f22004489113,6,0x64100280600e02004a11,0x300841803c0a01803807912,0x10300801403008516,0x1083109,7,0xc188380a81603086d14,
0x60140300721003006a0e01e44008e1f,0xa01c0420901883807811,0x150480c,0x500e0288590d,0x280702c0740f022,0x441003109,0x300e0200490c,0x40100290b,
0x280801203807b13,0x1d0420d,0x180590c,0x180400c0280610d,0x320c0210520e,6,0x18050108240600e02004509916,0x100280600e4290620d,
0x1042805b14,0x1c0580e,0x401c8590c,0xa02c87812,0x18580c41a03887d17,0x401c04a0a016030068110240500b81d,0x280741202c07113,0x400a0180380f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2400 : grecords 20 2400 g2400 = true := by decide +kernel

def g2420 : List ℕ := [0x701282c0610f,0x109,0x64148490a,0x400b,0x300e4248720f02405c0d01b0380780fb24,0x1884109,0x60240510b01803808013,0x188410901443409013,
0xb,0x828060100240540b,0x1483808,0x601c0480c,0x8208700f,0x1c0410a01603007012,0x400c4280610d,0x601c0490d,
0x2806010c3507111,0xc0200500e03c88919,0x200601c04009,0x38094220540d81e,0x320a01c8480a,0xc41c840090140308680e0224480a115,5,0x410029070100280580e,
0x401805110,0x41c8480c,0x140a,0x841c0400901643006817,0x40c0200621242d8600e01e04009015,0x10030094140308700f,0x14838082138280580f,0x7014c3106a0e,
0x20a4180390921a03808117,0xc8410a01a03c09014,0x84422,0x2080248600d,0x20060104250600d,0x8180a,0x2080140580c,0x140400a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2420 : grecords 20 2420 g2420 = true := by decide +kernel

def g2440 : List ℕ := [0x109,0x300801443007010,0x400e0248510b,0x8180400e0290781022204c0a8170300680f021,0x40100380b,0x82d13,0x8180410c,0x802b090150300680f,
0x2108,0x4148310901804108e14,0xa01c0440c,0x100721282a05817,0x2080200490c,0x210a,0x208480a,0x1807,
0xa0188380821202c0600d,0x10420c4240520f,0x200c02507113,0xc8500e4200448c12a,0x1083808212c280580d01c03c08914,0xe02005114,0x40188500f,0x10500e4280600d,
0x200500c4240500b,0x10d,0x320901443807912,0x400b01e44008d19,0x110620e0200580c01a43808011,0x20a4180380801202c06810,0x188510b,0x401c0490b01a04889a15,
0x4140410a,0x30080180380a4168348710f02204809814,0x1807010c290580d,8,0x400a01643006910,0xc01d0480c,0x180701202885812,0x640e02885a0c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2440 : grecords 20 2440 g2440 = true := by decide +kernel

def g2460 : List ℕ := [0xd0380b01a83c08411,0x1c0580e,0x829064100280680e,0x8390a01603086a0e,0x201202885a14,4,0x230901402c06210,0x10400c41c0580e,
0x83415,0x100290801803808812,0xa41d8420b01803a09817,0x190500c0280580e,0x84200580c,0x200601c0420b018034070120300640d01b,0x200720f02004409618,0x30080200480b41c03c88216,
0x10560e4240500d,0x1c06417,0x10d,0x10028090140300680e,0xc0390b,0x148380901a039878100220480aa160440941382d,0x100320a01c0410f,0x341403c08014,
0x200641203008320,0x180400a41c8410b,0x300c,0xc0200761202c0600d0200440901a,0x100280c,0x901603408813,0x8018038092140308680e,0x521042c06819,
0x82405110,0x401803a09,0x10721402c86a0e,0x180390821403107d11,0x500e02184b0c,0x400c8380901a43807911,0xa01c0400901843588812,0xc0280801402c0600d21c03d08013]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2460 : grecords 20 2460 g2460 = true := by decide +kernel

def g2480 : List ℕ := [0x1203887c18,0x901402c06010,0x41806b14,0x20a,0x290941442c06811,0x300a,0x83007010c240510b01c03d08011,0x4148480b4180340700f,
0x1003909,0x190640e0200580e,0x441d0500b,0xc0200e,0x20500c01d0400b01a03807811,0xc031080120280590d,3,0x10500e0240510f,
0x180390841202c0600d,0xd03b0a01803407012,0xc4200480a61604009017,0x180b,0x85211,0x441202c0680e,0x100280b,0x3b09,
0x3108,0x81903808,0x300c41d0600d,0x83a0c,0x80200680e,0x310901442c07917,0x400c04009,4,
0x100300841c0480c,0x310801402c0600e21e04d0a81c,0x220c42005013,0xa0240510b,0x100600e02e0610e,0xa41d0530d,0xe8208490a2160310690e,0x803107]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2480 : grecords 20 2480 g2480 = true := by decide +kernel

def g2500 : List ℕ := [0x41c0410b,0x441c85811,0x420a0180380a,0x200e8280580c,0x410b,0x14030072104240680f,0x2206,0xa43088813,
0x18400a,0xa01c0521b,0x400c02906,0x200a0280580e,0x1030072100288590c,0xc0230e,0x8380921402c06115,0x4148300d,
0x208500b2180340710f,0x108,0x400961402c86812,0xe02005810,0xc04b0f,0x180380801203007015,0x10420c81c0500b,0xa41c0720f,
0x1c03c88511,0x200c01c8490a61603007811,0x500e,0x1403008,0x82806012,0x44120290590e,0x60240500c01a038078100240640e823,0x30070100298680f,
0x82807,0x110400a81c04109,0x180401a0380a018,0x20052108288580c61a03c08814,0x220a0200580e,0x30104300690f,0x8330c,0x1042c0601b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2500 : grecords 20 2500 g2500 = true := by decide +kernel

def g2520 : List ℕ := [0x2105210,0x210620e02c07111,0x821078120280610d01c43d0b01a,0x1884109,0x50100240500b,0x4100280701603007010,0xc01c8420d,0x10380961402c0621f,
0x10401002c07111,0x105a0c,0x64200510c,0x30a2160340851e,0x1808,0,0x1002405113,0x2113,
0x883a0821402e0600e,0x8400a01803807910,0x621003007a12,0x40e4250500c41a03808813,0x4140380821603007814,0x20a01c8500b,0x1907,0x8014030070100240580e,
0x400a01603c08013,0x280d,0x10072104248690f,0x30080180390801202887014,0x400c0200600e0208480c,0x20084140380921803407311,0x20c01c04b0e,0x301a843088120260508b81c,
0xc031070120280580e,0x8148320801643007810,0xc01c8420c01a03808111,0x420c01c8680e,0x311,0x220521603087110,0x100410a,0x620ec200490a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2520 : grecords 20 2520 g2520 = true := by decide +kernel

def g2540 : List ℕ := [0,0x801805010,0x400a01803908,0x20c01c0400b,0x150300a01804008812,0x8414038082120280600d21c04109918,0xc03209,0xe02485a0c41c84008d20,
0x60100430c,0x300701042c07410,0x1c84010,0x320a01c8490a41643087e13,0x200e03206a11,0x60108290901402c07814,0x330d,0x72108248510c01c83d0881b,
0x109,0x601483807810,0x180b,0x400a02406310,0xd8480a,0x80188400921402c0690e,0x218490e,0xc8580d,
0x1c0540b,0x2008018039090188358700f,0x400e0240590f,0x280a,0x10500c4200480a,0x4100490c,0x208580e,0x340e02888112,
0x107,0x180500c01c05812,0x21072120288580c,0x108290640e0208480a01643006812,0x84180480a01c43c08011,0x601c0400a01603508913,0xc0390801403408812,0x300c4250500b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2540 : grecords 20 2540 g2540 = true := by decide +kernel

def g2560 : List ℕ := [0x2100240500b,0x1105014c3507411,0x20681c8480b,0xc1c8420901442d0600e01e0400a018,0x210500c42c08011,0x883008,0x2080188480a,0x14830072124290590c21a43908011,
0x42405210,0x2a062100240590c,0x3a0901402c86010,0x140320e,0x280610e,0xc0200b,0x100390b4184340720f,0x601402c0600d,
0x620e42c0600d,0x100390b01803887a15,0x200901643286d0e,0x10072120280600f,0xa0180380a6180340721d,0x60110600d21c03c0801142404c0a015,0xc8400a,0x200a41c8480d,
0xc8300701282c0610f,0x8200600e4258510e,0x100500c41c0430a41803887812,0xe0240510c,0x34104240510b,0x1c0480a01643007a10,0x600e0248500d,0x881883808,
0x2108,0x8140300701283887b10,0x400a01803911,0xc0280761202c0600d01c0400b01c,0x20070104280580c,0x10e,0x100801283907910,0xc01c042090160408981a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2560 : grecords 20 2560 g2560 = true := by decide +kernel

def g2580 : List ℕ := [0x601403109,0x200601404009,0x390801403006911,0x40200500d,0x200821402d8690e,0x41c0410c21a03888015,0x200721042987812,0x801403909,
0x31080120340710f,0x320a0200480a21603c88119,8,0x300701203407013,0x110500c,0x14030070180350710f,0x490e,0x8500b21b0400a818,
0xc8300701002c8680f,0x41d0640d21cc3c0a21c,0x110590d,0xe42004a0a61d03c08311,0x1503b0c01c0408a817,0x100301bc3807912,0x10501282c87110,0x105,
0x200c01c04013,0x20e02805b0c,0xa02c08717,0x4190380801203007810,0x480b,0x721202805c19,0x30080208500c,0x500e0290580e,
0x30080180380981603086b0e22004409014,0x180490a01603a88012,0x4148390c,0x20e4208510bc18034076102220480a015,0x802908,0x390801443008015,0x500e0200500c,0x1090164300740f8208440a818]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2580 : grecords 20 2580 g2580 = true := by decide +kernel

def g2600 : List ℕ := [0x40140380b,0xe42405d13,0x81908,0x106,0x310a2160340750f,0x2808,0x80180500e02c07112,0x4100280741243c88011,
0x1402c8600d,0x801403108,0x190420a0180380b,0x200a0180380801242c0600f,0x83108,0x501002405818,0x83307,0x1803b0c01a03809015,
0x200520e02006811,0x390801242e88212,0x1483109,0x400a41803809,0x20a81803a14,0x24100280600e,0x500e0200500b,0x8308700f42004c8a816,
7,0x200500e0200531e,0x380821442c0600f,0x802007,0x82808,0x400c02885a0d01c04c0a819,0x20120280700f02004589015,0x140480f,
0x84312,0x300c0200510b0180350700f2200440a01a,0x21203607825,0x10310b21803487912,0x40841c8500b,0x110420a01c8400901403908118,0xc0210620d,0x88180410c21a4380881e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2600 : grecords 20 2600 g2600 = true := by decide +kernel

def g2620 : List ℕ := [0x320a0180380801303507110,0x1807,0x80180400a01c0490b,0x44148400a01603808817,0x8180390b,0x29070100250500b,0xc0380801683407013,0xa82185b0e,
0x3007,0x1983810,0x140380a,0x401202807010,0x601002808,0x280701082c06011,0x108400a,0xc4218480a,
0xa01e0590c,0x681d8480a,0x200540e0240500b6188340700f02045c0c01d,0x21002405011,0x1042405a0d,0x400a0190380921544008812,0x220e0200580d,0x20a0180380a01643008012,
0x42100248500c,0x300c41c8410d,0x220721242c08812,0x81907,0x460a0180610d,0x20ec2004917,3,0x600e4200510b,
0x4200510c01a04009217,0x108310ba2204889834,0x300c0208480a,0x480a,0x1083007,0xc01c84009,0x81a0f,0]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2620 : grecords 20 2620 g2620 = true := by decide +kernel

def g2640 : List ℕ := [0x440c42005212,0x721002a0580d21c03c09413,0x521082c0600f,0x681803908,0xc,0x61202887812,0x41082809,0x1483908,
0xa0188400921402c8700f,0x1483108,0x1062100250530b0180388781202c05c0f020,0x4108300b,0x400a0200610f,0x4290680e,0x500c0240520c,0x81807,
6,0x801242c0680f,0x300961442d0610e,0x240c8240520b,0x2a066100348700f,0x3108,0xb,0x841c05810,
0xc4208500b01843407111,0x110340cc200580c,0x20601805813,0x801484a0b,0x300b01843407811,0x540c0200600e,0xe02487010,0x42004a0e,
0x2006018038080120308690e01ec418b81d,0x185811,0xa,0xd8280600e0300680e61e0500c019,0x180501403507b10,0x4140300a01a03889113,0x420e02005c16,0x40c0590c01a03887811]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2640 : grecords 20 2640 g2640 = true := by decide +kernel

def g2660 : List ℕ := [0x40c0200501002406615,0x8320a,9,0x10b4180358710f,0x80210d,0x10701003407a1a,0x280c,0x180401042c0610d01c0480a81f,
0x106214c308680e,0x882486212,0x100390f,0xe02485b0e,0x240680e,0x501003407819,0x20e0200480a,0x258520c61a83c08011,
0xc02807,0x8280601483888211,0x100300a4240500b,0xa0180410901443089313,0x1a43c88014,0x4118510d,0x400a0180390a2160348700f,0x4188510c,
0x881c0400921843888012,0x190500c41c0400a,0x20c01c0500f,0xa01c0430941703006b10,0x140340730f,0x1006214c2d0600d22004409113,0x200680e,0x20a42007814,
0x1084a0b01883407910,0x1040100240500c,0x40c0400b,0x200501082c0680e,0x20e0208580c,0x1072108288590c,0x120b,0x280601483086816]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2660 : grecords 20 2660 g2660 = true := by decide +kernel

def g2680 : List ℕ := [0xc4208480b01a03807a10,0x320b,0x100600e0240580c,0x108480f,0x60f0240580c,0x601c0400c,0x82a0e,0x100500c41c04209,
0x2807,0x400c01c04110,0x300a4188380821402f0d022,0x40188510e,0x4180490b01803407912,0x80300741442c07110,0x88290701202c06811,0x210761403086810,
0x320801a44009a16,0xc04a0f,0x801406046,0x84140410a61603507010,0x80288581c,3,0x4080180680e,0x180600e42d86c10,
0x4120510c,0x42c0600d,0x10300801506111,7,0xa02b0581e,0x41003808,0x188500b41a43987813,0x64104298580c,
0x320801c0480a,0x150580e,0x4200580e,0x200530b21a03887a1002805c0c020,0x100280660e82805a0c,0x10600e02a0580d4200448c11c,0x2007614c340700f,0x20a41d05810]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2680 : grecords 20 2680 g2680 = true := by decide +kernel

def g2700 : List ℕ := [0x1002a09,0x10420e0200580d,7,0x8400901442c0710f,0x148300a21c44d8a015,0x8031080120280580c,0x280600e0248500f,0x8290801643088019,
0x90144308690e,0x401084a0b41a0580b81c,0x340843407017,0x520c41c0480b,0x8838080120308a319,0x108280a,0x40a01643087010,0x41905010,
0x60148390921603106813,0x500e42104814,0x180721002485214,0x300ec2808918,0x1405810,0x8180510d,0x300a41603006911,0x2208015040092164310700f4228480a817,
0x8420d,0x104240510d,0xa0180510d,0x10050100240580d01c04409815,0x300c8208480b,0x10d,0x400c01a03807811,0x500b,
0x20070128300680e,0x400c01c8520b,0x41885013,0x10400a018038080124300710f,0x180601002806b10,0x400a8200481c,0x520c4200480b,2]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2700 : grecords 20 2700 g2700 = true := by decide +kernel

def g2720 : List ℕ := [0x180380801683c08814,0x30080140320801202886818,0xc01c05910,0x200520e0210490c,0x801483808,0xc02004910,0x701443008312,0xc0200501082409013,
0x2005,0x802c0600e,0x210480a41643407011,0x60180380801202806811,0x4158600e,0x190901402c06317,0x30070128280580e,0x280741242805b0f,
0x620f,0xa0180410c,0x8410a,0x500c4288580c,0x21042485810,0x1d040090160308680e,0x180400a0180500e,0x1006210c280600da1c43c08015,
0x180400b,0x1403209,0x68200480b01a44089a14,0x4180380821202d0600e02044c0a01582c0600c81f,0x80280621403007010,0x6210c280580c,0x14080120280580f,0x10028070100280590c01e04409015,
0x400a4180400a,0x400a42c07811,0x290c,0xe4200580c,0xa8240580e,0x2907,0xa,0x1806]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2720 : grecords 20 2720 g2720 = true := by decide +kernel

def g2740 : List ℕ := [0x128288580e,0xa82104910,0x60c4208490f,0x84180490a616c300690e,0x1906,0x10040100248500e,0x110400b,0x100601402c0610d,
0x190410a,0x300a8300680e,0xc8480a,0x1803809,0xb,0x320a01803809,0x8310721202d87812,0x200500c01d0600d,
0xe0200480a01643007011,5,0x8310921604108813,0x240680e,0x1083809,0x300801c8410b21a0440a016,0x1c0500b21803407010,0x41803a088124290580e01e0400a818,
0x301242805a0d,0x2124288690e,0xa0180480a,0x2007,0x20a0180480a2164300710f,0x8610e,0x300802405810,0x1d8400b,
0x190841202d0680f,0x280620e02805811,0x8200c,0x32092140308700f2200480a217,0x10390821643087011,0x100320e42807b17,0x801c06311,0x88300b21c03c0821e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2740 : grecords 20 2740 g2740 = true := by decide +kernel

def g2760 : List ℕ := [6,0x60140480c,0xa01c0500b,0x802806,0x140390821402c0680f,0x200f,0x6010031070160300710f,0x200a0188490a,
0x82a0b,0x210901603006815,0x1a0941402c0680e,0x20a02808814,0x300c02084a0a41643407810,0x8030080144318680e01e04009817,0x10290600e0200480c,0x60180390841443006812,
0x100400a01c84a0c,0,0x83909,0xa01c8480a,0x2405c0f,0x300c,0x420a4208520e,0x14031090164310690e,
0x180500e0208500b21843c89019,0x30080140390901403008814,0,0x8400901404188812,0x2807,0x10300c02107013,0x8300b01843807910,0x1a05,
0x8200501002d8600e,0x180520c4200480a,0x14040094170300690e,0x380961a43807811,0x80140520f,0x500c0248500d,0x280d,0x200601883b0801202d06111]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2760 : grecords 20 2760 g2760 = true := by decide +kernel

def g2780 : List ℕ := [0xe02186019,0x100390801202c88012,0x882909,0xe0200590d01e04208912,0xc2c07412,0x80190540e42005d0c21a43c08111,0xa41c0410a,0x1c0430a,
0xc0200541042805811,0x10500e02187014,0x100701103087011,0x8180420e4240680e,0x10821402c06813,0x190500e0200500b01803c09815,0x190500c01c86911,0x10a4164300680e01e04008912,
0x84150580c,0x82d0600d,0x590e,0x400c0210a,0x2808,0x180430a,0x2809,0x100400901482c86a0f,
0x20a418c348700f,0x441683006912,0x801403108014c300700f,0x190500c8240500b,0x28062140300700f,0,0x20c01c04009,0xc41c0480e01e04c0b218,
0x414038082120288580d,0x180501443086810,0x41504910,0x801c8490b41803487014,0x2120280580d,4,0x280601202c8690f,0x400e8200500b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2780 : grecords 20 2780 g2780 = true := by decide +kernel

def g2800 : List ℕ := [0x110901a43808115,0x443007811,0x510e,0x20801504a0e,0x602107313,0x400c02004912,0x400a41904914,0x520e4208480c,
0x2485a0e,0x88310f,0x320c4308680f,0x110280b21c44009316,0x601202c080130360740f828,0x100500c02084a0b01903c088120280580b8180360700f022,0x100280941683006912,0x390901442c8600e21e04009114,
0x20e4200530e,0x248680f,0x20c,0x290d,0x190561002505012,0x148300a0180358730f,0x620e02486313,0x83c10,
0x2006,0x10028070104280580c22a4600d81f,0,0x6430869130280580b818,0x20c41d0710f,0xc8490b01883c08814,0xc1c0400e,0x500c81c8510b01a8398811102404c0c019,
0x802805d10,0x140300b01f04008817,0x44124298580c,0x681c8680e,0x210490f,0x90480a2164340710f0204500a918,0x300b02084b13,0x280941442d09014]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2800 : grecords 20 2800 g2800 = true := by decide +kernel

def g2820 : List ℕ := [0x8400a61683187810,0x82005,0x1883909,0x80180480a,0,0x100300a0280610d,0xc8380e,0xc028062100288580c02484c0a117,
0x20a01803a0a01803807817,0x40180500b4180358700f,0xc1403a0c,0x8580c,0x42085115,0x41d06913,0xc8200480b,0x220a0250500c01a4458b020,
0x1403108,0x100600e0240600e22c05c0c019,0x601c0580c,0x42c07011,0x300c01c0400921603008211,0x200841703006810,0xc01e0590d,0x200500c4200490e,
0x801243006823,0x4014030070120280580c,0x100540c,0x80180480a01a4388b019,0x1803c0b,0x100400d,0x200a01d0410b,0x500c42485b0c01c040888124260500d01b,
0x8180380921643407810,0x7012c2c07010,0x64104250580d61c03c8801122404d0a016,0x681884a13,0x140320a01803807811,0x90590c0240500b017,0xe02c8600d,0x721083809016]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2820 : grecords 20 2820 g2820 = true := by decide +kernel

def g2840 : List ℕ := [0x200521203587010,0x14038084120280630d,0x10941803808212,0x70104248580c01a438078100224500d21c,0x140300701443407512,0x8480b01803887810,0xc028078164300700f,0x80208580f,
0x802813,0x100400e0280580e,0x10600e0200480b,0x380821643c89018,0x421482c0680e,0x1030080120288580c01a03889014,0x400e8200500e,0x829080160310690f,
0x180601042808011,0x107,0xe82c0600e,0x30082128298590c01cc3c08013,0x401002b0a01643407011,0x20400c4280700f,0x300a0200500b,7,
0x320721042c0600e,0x420c01c8620f,0x180380c,0x80240590c,0x113,0x2c0610f,0x14038082120280580c,0xc03b0b01844089019,
0x300c02485813,0x280601043587c12,0x4290600d,0x10380801402d8680e,0x8200520f,0x107416c3587013,0x140410a0180480a819,0xa02104a0a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2840 : grecords 20 2840 g2840 = true := by decide +kernel

def g2860 : List ℕ := [0x8390921643407910,0x280650d,0x280a,0x148410a,0x500c01c0480c21a83808b12,0xc82105,0x500e42c08011,0x40c0210540d02004a0a01804809815,
0x10600e42c0610d,0x88140490f,0x1803408c14,0xc4208530b,0x220520e4240500b41843807810,0x20621803888913,0,0xe4200480b81803807825,
0x819050124280590c,0x40e0208490d41c43c0b018,0x41083b0b,0x4180380881603086810,0x84148390b21803407010,0x440e0248600d,0x418038084128280580f,0x4168308690e,
0xa8180500b21a03987814,0x8200500c01c0400a41843807813,0x140380d,0x801804,0x8490e,0x80200621042487010,0x360c02004a0a01603007114,0x40620e02805a10,
0x200520c4248510b,0x400a01c0512d,0x320c41c07911,0x200640e0200500e,0x20c01c8600e,0x82124280580c,0x41407811,0x40c0300a018034079100268540c01a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2860 : grecords 20 2860 g2860 = true := by decide +kernel

def g2880 : List ℕ := [0x210500c01c0590d21d0568e81f,0x2811,0xa41c0590e,0x2a0801242c06916,0x200500b,0x380a,0x460e4208500b41a04008814,0x100300a0180400a01a0400c81a,
0x8600d,0x4148400c,0xc300680e,0x220e,0x2104240530b,0x140530e,0x500c4260580c21c43c09013,0xc02185910,
0xa41c0400901643008111,0x82a0600e8240590c01c03c08813,0xe0240510b21843487810,0x29060100258580d01c8440901f,0x20a81c04009,0xc41c8400e,0x180a01883407110,0,
0xd04a0b,0x380901443007210,0x19080184340720f,0x100500c01c0420b,0x88290a01843887811,0x2907,0x40c02907,0x500e4248690e,
0x280741683007211,0x500e8200480a01a04088816,0x4084218590c21a43807814,8,0x1d85c0e,0x3b0b,0x4188480b,0x210620e0200480a0160310690f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2880 : grecords 20 2880 g2880 = true := by decide +kernel

def g2900 : List ℕ := [0x140400a01803408012,0x801c0430e41e0540d01b,0xac2009014,0x10420c01c0400901442d0600e,0x501242c8610d,0x188480b,0x310821242806813,0x500c02c8600d01e0400981422a4580c81a,
0x4180400b,0x601884817,0x340841c8400901443407811,0x40801403007,0x40298590c01a03808313,0x21282c0610d01e0400881422c05c0c81a,0x60120290690e,0xc82c06214c3006810,
0x40c4240500c,0x8300801202887110,0x1403009218c3687010,0x280701002587810,0x200600e0200580d,0x44180510d,7,0x188400c,
0x390961a038079110264518a816,0x400e0200480a01844489013,0xc2887910,0x1004109,0x200641202c07910,0x4150300701002808816,0x60100380901603807811,0x10881443187016,
0x81c05410,0x500c0200480b,0x400ec280580c02204809816,0x300a03987a2c,0xe4200480a,0x802008812,0x80200590c21ac3887812,0x400a0180390801403006812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2900 : grecords 20 2900 g2900 = true := by decide +kernel

def g2920 : List ℕ := [0x1403208,0x40100310a0164300680f0260500c125,0x220641204109016,0x83a0a,0x100280580c01cc3c09140,0x40100300801202c06416,0xc8380b01884008814,0x701603006914,
0x3908,0x4190400901403888913,0x1803b10,0x300c4300710f,0x108,0x140300a81603087b1b,0x401c0480e,0x10901482c07310,
0x28080124280680e,0x41c8590e,0x83008,0x1483a0a21603008812,0x300a4280600e,0x501803587916,0x180501202885919,0x4200500c0220488a015,
0x820072120280600e,0x40148308740f,0x40200490a21683808011,0xa4280620d,4,0x1e87110,0x38080120288590d,0x80310b,
0x80180410d,0x80620d,0x200480c,0x10a01703407813,0,0x8200500c01c0410c,0x341283087010,0x400a01c04811]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2920 : grecords 20 2920 g2920 = true := by decide +kernel

def g2940 : List ℕ := [0x10841242905911,0x2060104250600d,0x8300680e,0x4100400a,0x2c0700f,0x8014c300700f,0x40c0400b01c03e8b918,0x8290c,
0x420a0188490c,0x21402c07010,0x7010c2805a0f,0x180601402c07012,0x41c0430c,0x140310b,0x1643407012,0x80140300b,
0x280621282c0600e,0x104240600d01c03c88112,0x40c030070104240630d,0x100410b41e04009014,0x180420c82c0601d,0xc0390901603489814,0x80150580c,0x601c8580c01a43c88020,
0x20c01c0590c,0x180400b21e44088814,0x1030100248510b01c0500b01f,0x400c01d08a1c,0x3812,0x300801c0500b21e4440a819,0x1282c07010,0x200500c0200480c61a04008815,
0xc02907,0xcc2c8620f,0x1c0500c,0x1403008,0x601483808,0x64160300690f,0x82809,0x20a0180500e41e44189414]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2940 : grecords 20 2940 g2940 = true := by decide +kernel

def g2960 : List ℕ := [0x290821402c06010,0x8280600e82806914,0x400a41d8400a,0xa42086211,0x140380a,0x200a01c8400d,0x601843887810,0xd8390a,
0x380801202805812,0xa020063104220510a919,0x1082a13,0x410b21a03887a13,0xe0288592e,0x500c01c041098180400a01502e06c8f823,0x5311,0xc02b0d,
0x148380c,0xd02e8690e,0xe02406813,0x400c0200620e8240500b01a0380941c,0x301283087010,0x2084250680e,0x500b01a03c08812,0x1082a0620d01c03c08215,
0x1d8510c,0xa018039084120280610d,0x380941402c8690e21e04008912,0x200500f0200490a01a83807810,0x32092140300781102404c8a217,0x280600e02005810,0x82084a0d,0x280f,
0xc01d0400941803407010,0x200701002c0640d,0x18070100240520c,0x441083a0f,0x188410901403007210,0x5b0c,0x4b0b0188340700f,0x1d0f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2960 : grecords 20 2960 g2960 = true := by decide +kernel

def g2980 : List ℕ := [0x721482c07225,0x72108250530b01803407810,0xc03808,0x841483008416441088120260508b81b,0x620e0200510f,0x941442c0680e,0x104014c3487113,0x60140480f,
0x400e02885d0f,0x80208591b,0x602405b0c,0x4100580c41c03c88213,0xe4258500c01c03c08111,0x300841804109,0x20e4280580c,0x180500c02a8600f,
0xc01c8400b,0x18044124288600d,0x103208,0x100280841603008114,0xc0400c,0x40a0188410b,0x44240600d,0xd0280801202805810024058110292644cc9b038,
0x10300721202807012,0xa4180380801402c06016,0x501202805a11,0x400e8200490b018034090130280600c81d,0x80320901643087210,0x108390b,0x20e0288580d,0x10501002c06012,
0x801443007811,0x2906,0x1007,0x8148500b,0x30120280590d,0x1008012,0xc04009,0x4150390821243008814]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check2980 : grecords 20 2980 g2980 = true := by decide +kernel

def g3000 : List ℕ := [0x20f,0x80140430d,0xe02c8661a,0x802808,0xc41c04b0b,0x50108288680f02404c0a816,0x40c0410d,0x10300c0210490c,
0x42c87217,0x801404a0b01a03c88011,0xa018838080128280600d,0x1a0801604409816,0x300a0188500b01a43887810,0x690f,0x2805a0c01a03c08812,0x2210,
0xc0390c,0x28064100248580d01c04409818,0x1806,0x641485816,0x440e8248500c,0x32080180380941402c8600d,0xc0210841c03c0801e,0x802006319,
0x1002a08,0x20a0248500b,0x1403007210,0xe0208480c,0x2910,0x4100310941603807811,0x140310921443086814,0x100298580c61b03c08520,
0x60240500d,0x41883a09,0x921402c06810,0xa818839080128280600d41c84009015,0x50248510b0180388981502c0640d01b,0x4104240500b,0x300c0200510b41a03807810,0x400c0200500e4280620d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3000 : grecords 20 3000 g3000 = true := by decide +kernel

def g3020 : List ℕ := [0x1a08,0x2106813,0xe02085618,0x62124280580c01a43887817,0x20a0240590c,0x510c,0x200721402c0600e,0x20c01c8500b,
0x1c8440901483007c10,0x8280621403487010,0x830070100250500e,0x10200620e0210500f,0xc04a12,0x500c01c04009,0x4180390821283086910,0x200500e0288690f,
0x80150490a01604809915,0x300721002c8610f,0x80188510b,0x8180480a,0x602108813,0x1c05110,0x10701242c0600f,0x828070104250510d01c03c0a817,
0x1804010c240580c,9,0x2c10,0x221242c0600f,0xc8298580d,0x210a0168358700f,0xc2886117,0x1804,
0x109,0x80300901603007212,0x21002406010,0x20721282c8690e,0x520c42405b0e,0x14030072140300c124,0x1883808,0x84c0d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3020 : grecords 20 3020 g3020 = true := by decide +kernel

def g3040 : List ℕ := [0x40180381f,0xc240510b,0x180b01d44088b12,0x18839110274508b81b,0x1c0400e02004489b1c,0x1804213,0xc029080148300680f,0x84140430a,
0x1403808,0xc0258580c,0x300721643006810,0x100600ec200480a01603407016,0x1005014c2c8652c,0x400c01c0580f,0x421503407015,0x803a080140310680e,
0x110490a41a03d88011,0x11,6,0x400a0180400961a43989c14,0xc0290a,0x300c01c0500d,0x1403813,0x201202806912,
0x100701002c06a1a,0xc02a0701002e0610d,0x300941403007010,0x500e4248580c01e0580b818,0xb0180480b,0x830070120288610d,0x1c8400b,0x440a41c8400941683407010,
0x10028060100288600e,0x30c,0x883007,0x540e02c07410,0x140400901643487a11,0x20641c04910,0x200480b,0x7b10]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3040 : grecords 20 3040 g3040 = true := by decide +kernel

def g3060 : List ℕ := [0x188500b,0x10030080200480c,0x1405a19,7,0x180400a,0x641c0600e,0x1805012c3006810,0x2120308690e22004409318,
0x6010038080124280580c01c43c08813,0x4108510b01804009213,0x380a,0x100300701203007110,0x41c0480a,0x621403c88b1b,0xc208590c01c44409916,0x148310721603487210,
0x10520e02085b0e,0xec2d06014,0x107,0x1803808e164300680e,0x8390d,0x1030084188380a,0x1043007015,0xa42006917,
0x80140520d41d4480b017,0x1032120300680f,0x18064104280610d,0x500c01c0420a,0x80148390c,0x841c0490f220c508a925,0x60140480a0180358901f,0x88400921482c06e0e21e04008912,
0x200490b,0x60100380c,0,0x4011,0x190921402c86a0e,0x401484109216038078100224488b018,0xc01c0490a,0x40e8210600f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3060 : grecords 20 3060 g3060 = true := by decide +kernel

def g3080 : List ℕ := [0x621002c8610f,0x40c838080120288600d,0x380d,0xa01c0590e,0xc01c8410a,0x842806810,0x200490a,0xe4240500c01a03c080130284540ca2b,
0x500c01e0500b01803487310,0x20c8240600f,0x148400a,0x1644088912,0x8480d,0x180400a018038082180380a01e,0xa0200500c,0x510e,
0x140490c21e04089815,0x41009c17,0x420a01c0420f,0x841c8400a41603007812,0x140480a01603c08013,0x1c0430e,0x2005d0d,0x2010,
0x4140380b,0x1c0400a01643807814,0x41804921,0x300e0240600f0200440981a,0x80400a01603106811,0x68108380a2160300680e,0x1032100250580c01a43c88017,0x300801403007210,
0x20cc1c8600d,0x10601042485113,0x830070104240510b,0x1a0601243c08012,0x2005310,0x400c01c09015,0x180721403106a11,0x500e0280710f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3080 : grecords 20 3080 g3080 = true := by decide +kernel

def g3100 : List ℕ := [0x30080200500b21a03808812,0x200600e0250580e,0x60208680f,0x180501003487815,0x41c07c2b,0x401085110,0x83809,0x190560c42608124,
0x180520c01c06415,0x2184c13,0x180581403407110,0x1003b0801282806010,0x1483a0801403007810,0x32092160340700f,0x20b,0x180440901403007011,
0x3007210,0x10030082120288600f,0x10028060104240530c,0xc0210701302806011,0x10480a21a0380a017,0x310901402c06b0f,0x10030080150480a,0x287814,
0x290801242806812,0x20c02807016,0x620e8240510e02044409d27,0x681c0630f,0x200600e4200480d22044c0a916,0x401202c86a1a,0x220c4248600d,0x2104280680e,
0x60200490a,0x280921603086814,0x421002805a1c,0x1885112,0x20e82c07012,0x148300761202806013,0x1803809,0x430921cc3c0e01f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3100 : grecords 20 3100 g3100 = true := by decide +kernel

def g3120 : List ℕ := [0x68258510b,0x1c0480a21ac3c88113028c540b0170324680da24,0x140610f,0x20642005c14,0x280601403006b19,0x30070160300680e,0x21242d87110,0x80300701603087812,
0x4180561d,0x1203007f19,0x2c06a21,0x80330b41843407811,0x1c04a10,0x441c8690e,0x200a4200500f,0x40e8200490e,
0x600e83588012,0x200a,0x2005010,0x540c0200480b,0x3a124280580d,0x3007,0x280701082c8680f,0x520c01c0410a01683087813,
0x8032080120298690e01e84009815,0x520e8248500b,0,0x280901402e06c11,0x341242c8680e,0x601803a0821243007812,0x280801203006b0f,0x1804109,
0x280721242c06418,0x821202806113,0x801c0500c,0x140300701202c0600d01c03c09c15,0x842005210,0xa0180410c61ac488a019,0xe02c0630f,0x10c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3120 : grecords 20 3120 g3120 = true := by decide +kernel

def g3140 : List ℕ := [0x4248500c,0x8248560f,0x300a01883808,0x10701403d08013,0x28060104248510c,0x1003008820070102264500a81e,0x20e02505a10,0x40e4200480a01803887815,
0x100240500b,0x180580e,0x420e0240500e,0xc020060104280590d,0x310721042c0620d21c03c88013,0x140500b01803487018,0x8310721043408a12,0x180741402d0680f,
0x280601603008814,0x280641402c86810,0x8180a01643088915,0x601884a0e,0x10064120288590c01e04008812,0x83108,0x248510e,0x1d05a0d01c4488981d,
0x310a01603006a18,0x601002909,0x110600e0200500d,0x6010028060128480ba23,0x10620e0200500d,0x1042406010,0x1032080148520b,0x400a01c0500d01c03c89013,
0x80400901482c0600f,0x20ac208480c01c43d0881f,0xc180400921404208812,0x830074104248680f,0x60100240590f,0x248590c41c83d08027,0x148480a4160308690e,0x681c8480a01603489015]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3140 : grecords 20 3140 g3140 = true := by decide +kernel

def g3160 : List ℕ := [8,0x701003487911,9,0x10521402c070110280548b11c,0x110501282885c16,0x400c0200701202c08012,0x80180400901402c08011,0x210490b018c358b017,
0,0x20601403b0801203106d25,0x200b,0x1042c08011,0x401485619,0x320a01c06911,0x10400cc3006810,0x32100240500b,
0x12c3c08413,0x20080140300b01803408912,0x601487110,0x600e02906010,0x80250510b,0x8190400e0218480b,0x821643587810,0xa41c0510d,
0x841985010,0x18092190380881a,0x180410d,0x100400e0250720f,0x400a0180480d,0x801403008,0x20a01803807c11,0x10a6164308710f,
0x200600e0248500c41e44c0a51d,0x85a0d,0x480c,0x1d841090160300680e,0x1004a0c01e04008812,0x2405a10,0xc2085811,0x200c01c0480b21843408814]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3160 : grecords 20 3160 g3160 = true := by decide +kernel

def g3180 : List ℕ := [0x500b01a03887b10,0x20060148310710f,0x8500b,0x290901a03809c1b,0xc03809414c3607912,0x41c0400e,0x602007810,0x108,
0x14298600d01c43c09814,0x8280741002489113,0x80240580f2220490a015,0x1042805b0c41a03907b12,0x2809,0x188380801482c0690e,0x8200600e0240600e,0x1909,
0x20e8248510c21a43c08111,0x200721402c06011,0x400a02004a0c,0x180380921402d07814,0x30080180500b,0x300a0180380941403d8a816,0x3a16c308700f,0x300a0180480a01843487114,
0x8310801402c87a14,0x10b,0x280961883408015,0x40a01c0420b01c83d08112,0x6010041092160340700f,0x1005812,0x1050120298580f,0x8180521603006a0f,
0x8014030074120340901b,0x180761403087210,0x100400a21603007918,0x4180600d,0xc0471c,0x10500e0248520d0220480d01d,0x80148300b01a03807810,0x1103d1a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3180 : grecords 20 3180 g3180 = true := by decide +kernel

def g3200 : List ℕ := [0xc42c0620d02004709413,0x601c8490a2180340700f,0x1d0410a01603487810,0x1984009,0x441082c8710f,8,0x100401603407911,0x601c04813,
0x801d86910,0x400a4208480a01643089013,0x1002c0680e,0x1c8680e,0x20e42c0610d,0x3a0c,0xe02d0600d01c03c88012,0x100280601202805914,
0x10028070100240500f,0x100290a,0xc308700f,0x180560e02005015,0x2005810,0x32070124290590c,0x108280580c,0x20821283d0801122404c0b918,
0x1c8400b,0x101c0400921482c0600e,0x401803810,0x200501402c07014,0xa0188510d,0x1242c06111,0x201403087010,0x80490a21603507013,
0x620e82c07c12,0x144350700f,0x600e02405112,0x380841202907011,0x20052180340720f02004509814,0x600e02d06310,0xc,0x21070100288580e02204889b19]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3200 : grecords 20 3200 g3200 = true := by decide +kernel

def g3220 : List ℕ := [0x320701a03c08a25,0x4012,0x300701b03c88217,0xc0420b,0x200a0190390901603887b10,0x400a0188490a,0x701202985a0c21e44009a1a,0x320c02888818,
0x30d,0x200941603007216,0x420c4240600d,0x148330e,0xc02806a0e,0x148490a01803c08c14,0x400c0200480f,0x100280620e02084a0a0164310680e2240500c01b,
0x20c4300680e01e04009014,0xc02506813,0x42160348700f,0x801202c0680e,0x410028084150408bf20,0x841c0490a,0x1886a10,0xc02086915,
0x400a4188400a2188358720f0280540b122,0x500e0240500d,0x18480b,0x821242c06812,0x10500d,0x180620e0200480a81803607910c2204809814,0xa4180480b01a03807813,0x8028060120300690f,
0x1503a08,0x300a01c0400f,0x140300f,0x100390b018c408aa16,0x10721503007010,0xc,0x300b,0x8420e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3220 : grecords 20 3220 g3220 = true := by decide +kernel

def g3240 : List ℕ := [0x42c8600f,0x300901482c06011,0x831088124290600e,0x10841202c87a12,0x61442d0610d,0xa43106810,0x2100240510b,0x4813,
0x6012c2c0610d,0x10521202885911,0x320e02008014,0x140390921482c87811,0x160600e,0x1a0a01c83c08011,0x1312,0x106011,
0x20e02004810,0xc0390941402c0600e,0x158380d,0x190621203007010,0x80210600e0258520d21e04088a1502c0600d820,0x64100248580c01e04008812,0x290580c,0x901403d88113,
0x390801442c0680f,0x602004814,0x140300741202806017,0xe8250620e,0x1d8480b2184350700f,0x140380981e0450a215,0x401003808,0xc021062128280690e,
0xe0248590c,0x20050120290640f,0x400e8200480a21643008913,0x4109,0x72104290680e,0xc0430e,0xc01c0480b01c4400a116,0x30c01a4380791142404c0a015]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3240 : grecords 20 3240 g3240 = true := by decide +kernel

def g3260 : List ℕ := [0x288580c01e04509015,0x8440b,0x41c8480a2160348710f,0x520c8200480a01843488311,0x40210510b01843487810,0x100380b21883987810,0x20060180400c61a03d88116,0x601c0400c,
0x40c01c86c16,0x80180400b61803c08011,0x60c0200490a,0x6914,0x180510c,0x300801c0521b,0x300a4280580d,0x201242807010,
0x258520c01a43988515,0x320b,0x1203887810,0,0x44140300821202885810,0x400c038090140300680f,0x620e82805a10,0x200540c4200480b,
0x8490c,0x300c01c0410a01603507143,0x8018080148308690e41e04409815,0x3b08,0x400c0240510b21a44108814,0x20064100240500b,0xe0208580e,0x20a02007818,
0x60188480b01a03c88012,0x1403811,0x200621143c08113,0xa41884a0a81683086b0e02044409115,0x128298a220,0x3588812,0x400a,0x6010038084164348710f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3260 : grecords 20 3260 g3260 = true := by decide +kernel

def g3280 : List ℕ := [0x40208580f,0xc0208480a,0x30100240580c,0x41083b0a0164340b81b,0x180721442c0600d01c03c08012,0x60100290801603487117,0x83909,0x41803b0821c03d880138280580b81d,
0x841c0410d,0x480d,0x11,0x10841603006811,0x40280710f,0x2906a1402c06810,0,0xa4200500b218038080110260600c81c,
0x200c01c06814,0x400c01c0500c,0xb,0x20100240600d,0x541603007813,0x1005910,0x100721202c0600e,4,
0x10a,0x20c0288610d01c0440a017,0x80190500f,0x1a05,0x1002887814,0x8480a,0x210600e0200500b,0x20080148300921403408012,
0x60180380801283c08012,0x2008415038082148300700f,0x80310901402d07816,0x8300721402d0660d01e04509814,0x620e02c8700f,0x140300721082805814,0x1804,0x401c8480a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3280 : grecords 20 3280 g3280 = true := by decide +kernel

def g3300 : List ℕ := [0xc01c8400a0200590b81d,0xc42085915,0xc033080120280580c,0xc02d06510,0x420c02c07019,0x340921603006810,0x41403909,0x4200580c61ac3987811,
0x220e02c8620d,0x300e0288590c01c83d09314,0x105,0x4010029070100248500b01a43807810,0x400a4288600d,0x1406012,0x20068280640f,0xa01d0400d,
0x1042405014,0x8014039090144348710f,0x100390841a43c09313,0x280701002c06c10,0x42805a0f0260508a81a,0x10838080140308680e4220488b01d,0x801886113,0x440c01c0430a01603408b14,
0x190400a01a03888213,0x20054120298580c2200440b91a,0x1806811,0x188410a01603407810,0xa01c0510b21883808012,0x100300a0160340781102444c8a818,0x4174340c81c,0x88190410941402c0690e,
0x148310c21c03d080110240500ac1a,0x280941402d86011,0x210501442c0640d01c43c08012,0x100300a0308680f,0x180821443887b1002404c0c01b,0x188490b21c44009017,0x6010038080124280690f,0xc82405110]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3300 : grecords 20 3300 g3300 = true := by decide +kernel

def g3320 : List ℕ := [0x621204809a14,0x54120288600d,0xa,0x400e0250520b,0x4140400a01c83d88817,0x10400c01c0580c01a83c08018,0x1884c0b01a04c0c91c,0xc02208,
0x1c04009,0x721042506110,0x10a21603408917,0xc0208480b61c43c08312,0x8380c,0x300802c0610f,0x100500c01c84009216430079100224500d21e,0x6814041092140348730f,
0x2b07,0x60140300d,0x921a83807812,0xc42c8600f,0x30080140420921403006911,0xc0300801403889014,0x10801442c06811,0x1008014c318690e01e44008912,
0x46100258690e01e4450981a0360741092b,0x41c0400921403187811026c5c0c01d,0x10501082805811,0x41c0490b,0x140380811b,0x340e82007010,0x60160308680f,0x208580c21ac3807912,
0x42108814,0x38086164448a222,0x33072100240500b21a03988111,0x10401a44809c16,0x8280690e01e04509014,0x200921643e08d13,0x200721002c86810,0x601187114]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3320 : grecords 20 3320 g3320 = true := by decide +kernel

def g3340 : List ℕ := [0xc0420d,0xc0200480a0168348781402c0600c91b,0x802108,0x20701202c0690e,0x10801203c08914,0x400a0200490c01a03809020,0x10520e4240600d41cc3d09016,0x80210510e,
0xa01c04a0e,0xc03a0a,0x104a0f,0x8210821402c0680f,0x401603407112,0x500e0218500b,0x80180520c42c0600f,0x60140590f,
0x150600e,0x4190490a,0x8390801202c0610d,0x180380a,0x20062144300690f0220480a31f,0x4188400b,0x200e0200580c,0x8200641043887915,
0x148310701482c07316,0x108,0x80280680e,0x1404913,0x41c0480a41643407211,0x280600e0210480b,0x8280801a43907915,0x54124280590f0220500c81d,
0x20084190500b,0xa,0x20801883808,0x80210520d01c0480c21c,0x100280600d,0x180620e0288590c01c0400a216,0x10320b,0x240c4208490c01a03807811]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3340 : grecords 20 3340 g3340 = true := by decide +kernel

def g3360 : List ℕ := [0x80140480a0184348710f,0x80148330901603407011,0xa0188400901403587810,0x500c01c07110,0x300a0200490c01a03808111,0x380861803407810,0x288600f,0x1203d0a118,
0x30124280590c01a04008813,0x3087913,0x2808,0x1988212,0xa,0x40c81d0400a01a03a07817,0x901402c06011,0x290921403487811,
0x100500c01c8510b,0x40a0180480a21603487211,0x620e02c08211,0x10601442c0680e,0x280801443106810,0x8028060100250530c21a0388a015,0x390801282c0600d,0x682c07a10,
0x1809,0x60148400a0160540c81a,0x80300921683887a100224480a015,0x1404012,0x601243088011,0x20ec208480a,0x100601202886215,0x100440c01c0580f,
0x600e0288590d,0x601202c0610d,0xa01c8580c,0x1090164380a016,0xa41c0550f,0x200561ac3807810,0x10400921a03c08a1c,0x321003a0781022384809814]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3360 : grecords 20 3360 g3360 = true := by decide +kernel

def g3380 : List ℕ := [0x140490a,0x2008014031090160300791e,0x1406911,0x8020050120280580d,0x2a0e,0x20070108280b117,0x841c0540c,0x290600e8248590c,
0x4200480e,0x10601a83887b11,0x1005,0xc03086b0f,0x84a0b,0,0xb81803407010,0x38094164300741e,
0xe02406211,0x414841094164340700f,0x64140300901804009815,0x180701202905811,0x280701403106914,0x801803a0f,0x820052160300680e,0xc81c8410901b03c88111,
0x20c0200500b61844009116,0x1603007011,0x180380c,0x20070170300690f,0x20060140400a,0x831070124288600e,0x8014031072100248510d,0x1442f0700f22004409313,
0x4c10,7,0xc8290a,0x10380a0160318680e,0x70100288600d,0x500c02005913,0x8410d,0x64200680e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3380 : grecords 20 3380 g3380 = true := by decide +kernel

def g3400 : List ℕ := [0x6414838092140340700f,0xc832074144300680e,0x200821643888011,0x1202806212,0x600e0340700f,0xc0390801402c86a0e,0x40e4240510b61843507112,0xc,
0xa0248580e,0x80580d01e0488a01a,3,0x1002808a12,0x60100380c,0x2806,0x20e4280580e,0x10030080208580e0264580b81803406c0e020,
0x100280601042c07010,0x100320a01c8520c21a0380b71d,0x84200520f,0x400c01c0420b,0x6014842094140300700f,0x380a4170340701222605b0f022,0x100801403509513,0x300e02406a0e,
0x20e4240500b01a83808813,0x110320a,0x41c8420b,3,0x300901403087610,0x109,0xa0180380901803607b11,0x200601c0410c,
0x601805a10,0,0xb03006a0e,0xa0188640f420c4589015,0xa418039090160300690f22206c0e01e,0xd0248500c,0x20060104240590d,0x60100380c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3400 : grecords 20 3400 g3400 = true := by decide +kernel

def g3420 : List ℕ := [0xe4208580c,0x340a2160300801142444c0a018,0x80480b01803c08d1d,0x100300861202c87810,0x410901404589a16,0xc06115,0x1083009,0xc0200600e0280600e,
0x8030082128290680e21e44409313,0x421042c0610d,0x42d86414,0x60188410901643487910,0x180380901402c06012,0x40090140300680e,0x108215,0x180601a83808913,
0xc4200500c,0x801d0480a2164300680e,0x839090174300720f,0x200a01e0700f2200458901a,0xc0380801603006810,0x1803808,0x521202886a0e01e04088d14,0x200621082805c0c,
0x500e02485b0c,0xc828072100300680e,0x44248500c01ac3887c12,0xa0180410a01603c08915,0xc0280690e,0x148580e02a0580bb24,0x390b21c44008818,0x841442c0690e,
0x32140300730f,0xc0380b0188348762f,0xc41c04118,0x42988912,0x520c0240500b,0x68190400b,0x600e02405014,0x290721403409113]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3420 : grecords 20 3420 g3420 = true := by decide +kernel

def g3440 : List ℕ := [0x400c4208480b,0x180480a018436870112240510a816,0x481404019,0xc01c0480d,0xc0200480d,0x280600e42106912,0x10400c01c8580c,0x20088140410a21b03807810,
0x4208500c01a44088b1a,0x300c01c0480b81803407811,0x200560e02485912,0x209,0xa8248580f,0x480a01683808b12,0x100300a01d0580f,0x20e0200480a,
0x14039080210440a121,0x220801c0400e0200500b01a,0x140530c,0x680e,0x100600e0248500b41843c08019,0x80300aa1843807816,0xa41c8490a21883708111,0x500c02806112,
0x80210500c42004917,0x3111,0x200c01c0410b02004c0a017,0xc0400c21a03c0881f,0x220d,0x701202886211,0x1c0510d,0x642c87110,
0x1c87010,0x20601003a0c,0x420b21a03d08315,0x420e42c07111,0x18044124300690e,0x60108400a01b43888011,0x8320c,0x600e0200490a01803407019]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3440 : grecords 20 3440 g3440 = true := by decide +kernel

def g3460 : List ℕ := [0x200603008a14,0x721403407110,0x4240510b,0x10d01c03c0831c,0x40100288600e,0x188390941443408817,0x40180590e,0x882004c0e,
0x40e0200480c01c43c0811b,0x210941482c0600f,0x8430f,0x20c4248520c,0x1060104240540d4224480a818,0x400a81c8510f,0x300c8280580d,0xc8420a,
0xc02106018438079106230488aa17,0x590d,0x200721083809013,0x10401242c0610d,0x400d05812,0x218590c,0xa8288590c,0x210490c,
0x148580c01b438084120280540c019,0x10380a,0x320a01c0520b,0xc0200701043487911,0x390a,0xa,0x1030090140480a823,0x210600e4200480c,
0x300882c8700f,0x80200500c01c0420901603c8831a,0x1c86013,0x803809214c3707810,0xc03008216c300710f02204c0a816,0x300a016430079110284540bf29,0x8280801403107813,0x100280600e02907210]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3460 : grecords 20 3460 g3460 = true := by decide +kernel

def g3480 : List ℕ := [0x641603807910,0x400a4248500b01803808211,0x41404b0e,0x180400c02085910,0x61a43888a38,0x84180420a,0xa0208600e,0x8830070100300711b,
0x8300701442c0601a,0x32080240500d21e0440931f,0x100300801c0400c,0x20060108310a,0x802186811024c500a817,0x21203c0a21d,0x140500d,0x108012c3987811,
0x60180400921643c08011,0x600e0240530b01c03c08412,0x100400901402c0610d,0x80290640e4248500b01843c8a015,0x300a02005a11,0x40180580f,0x1402e8610e,0x501402d8a120,
0x340a0210600d,0x10034100280600f,0x3b090144300680e,0x941402c8630d01c04c0a817,0x52104290580e,0x300842c0600d,0x820070120310700f,0x390821202c0601f,
0x100248580f,0x180400c01c8500c,0x200e,0x8480f,0x520c4348710f,0x80200a,0x180701202c0680f,0x640e4350700f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3480 : grecords 20 3480 g3480 = true := by decide +kernel

def g3500 : List ℕ := [0xc020078108280580e01e04189c1502c05c0c01a,0x220e42407e2d,0x2506a19,0x200c41c8400961443086c0e01e04c0a015,0x280a,0x180410a,0x590c0204508b01d,0x20e42085110,
0x2005,0x60250700f020044091130294540b918,0x11038082124298700f,0x4180580c,0xb,0x20b,0x8480a,0x8280721242c0600e,
0x4140610d,0x80180701002d0701102404c0a015,0x20a4208520b,0x100380921603006a11,0x490a,0x100480d01c03c09a15,0x42085114,0x300c02688211,
0x85210,0x1c0400a016030868104268508b21e,0x80380c,7,0xa41c8420a01643106810,0x100310a21a03808812,0x180410d,0x380801444089016,
0x100250600e01e04088814,0x300801c8510b,0x18070104250580d,0x20901443007111,0x140300c,0x180400c01c06815,0x41885310,0x10a016c3088316]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3500 : grecords 20 3500 g3500 = true := by decide +kernel

def g3520 : List ℕ := [0x40c040090160300881d,0x2009,0xc0200781202907518,0x110420c0200480c,0x10400e82c0690e01e0400911302a0580b820,0x200601c04009,0x74140320680f,0x1083412,
0x200a82485811,0x843809018,0x10030080148480c,0x4100280821443487812,0x480b,0x83908,0x60240590d,0x20690e,
0x400a4180380a,0xe4248550f,0x3c12,0x10510b01803487910,0x200a83487210,0x600e03887910,0x20e02086210,0x10660e02c0680e,
0x400a018038080120360b017,0x8480a01643809113,0x20c01c0400901443206a12,0x52100298590d21c83d88111,0x691002244f0b127,0x8430d,0x82806011,0x2066104248500b01803c08813,
0xa8208580c,0x10500c43106819,0xc0210580e,0x8390c,0x3808,0x4010041092188388a115,0x300b41a03808818,0x148430c81a03888c13]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3520 : grecords 20 3520 g3520 = true := by decide +kernel

def g3540 : List ℕ := [0x60140300761603407119,0x4100290701403c08211,0x2080148500c,0x2060100280621203c088120260500ca1b,0x210aa164380781002204889b1a,0x300b,0x8280641603487910,0x300901403988812,
0x200480a,0x520c42486211,0x5113,0x180520c02907814,0x1906,0x83007010c2d06b0f,0x80140600d,0x1008,
0x400c8200601003009814,0x601d0400b,0x410901603007213,0xc01a03808314,0x280801202c87810,0x10e,0x180530d,0x20e0200580c01a43988111,
0x40a0300690e,0x420c0200510c,0x200500c02408c24,0xc41c04109,0x2006,0x43094144300700f,0x701483407819,0x140380b,
0x4200480a01683006a0e,0x480a0160348701102404c0b036,0x100400a01c0480d,0x881c8480d01c4418a01803206810022,0xc42805d24,0xa,0x500c01c0400c,0x180501142408816]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3540 : grecords 20 3540 g3540 = true := by decide +kernel

def g3560 : List ℕ := [0x88180941403187911,0xe0300700f02004c0a015,0x20601803808,0x10400cc1c0410b,0x200601002c07810,0x801405010,0x44180380d21c03c88014,0x8380801202c8630d01c43c08014,
0x18042100250510e,0x4218590c,0x803809,0x280601403808018,0x2006,0xa42405316,0x100480a21c0400b017,0x80300701004008913,
0x520e42c86910,0x6214c300700f,0x22060164598c021,0x200620e0208490a01603907815,0x1805,0x180421202987a19,0xa42905b0c21a83807812,0x4188400b,
0x501202888812,0x180400e4208510c,0x10310821402c0610e,0x420e029860104244550f820,0x140680e,0x1d8590c41b83c88011,0x32124288600d,0x2060180400a,
0xc2e8600f,0x10320c42487e11,0x2007,0x200600e0210480b01e04009114,0x10541202c0601f,0x20721002405110,0x20a0190380901442c06017,0x100480b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3560 : grecords 20 3560 g3560 = true := by decide +kernel

def g3580 : List ℕ := [0x21002c0610d,0x100280801402c862100220540c81b,0x761683407010,0x720f,0x401484113,0x70100248610f02204c8a81c,0x4108240520c01a83808212,0xc0240520c,
0x41403809,6,0x30630d61e04008812,0x400d0300761a03c88814,0x320941442e0600d,0x904109,0x4010032082144358911a,0x200e02c8610e,
0x310921803407416,0x210580c,0x180480c01c04008d13,7,0x140500b,0x10380b21e0518aa1a,0x80380981603008c12,0xa4240500b01a03a07814,
0xc8490b,0x200500c81c0480f,0x60100280891222c05c0c925,0x50100240580f22004c0b01a,0x60108290801644009816,0x100440c01c0580d02044c0a119,0xa,5,
0x30070164300a821,0x1062164308690e,0x82005,0x108300841402c88015,0x100290b01843807810,0x180500e42a8600d,0x200a4188580d,0x20b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3580 : grecords 20 3580 g3580 = true := by decide +kernel

def g3600 : List ℕ := [0x310b61c04189013,0xc8390941402c88912,0x40148400901443087011,0x1d0c,0x4100380c01a43887a12,0x180500b21c0400a021,0x200610d,0x80200620d,
0x400c8240500c,0xc0210500e0200480c21a43888016,0x160490b41c44088818,0x2108300690e01e04008814,0x220e43107910,0xa8188400a01603007810,0x801d08c13,0x50100248580d21c03c88011,
0x802005210,0xa0160318690e21e04008814,0x410b41a83887c13,0x2c06910,0x200a,0x200600f02d0680e02204809817,0x100320a01807811,0x400c82907010c2c86012,
0x8310c,0x1404009,0x200e02809213,0x40148310821203487817,0x420e0200590d,0x20a41c0400a,0x420e02004a0a,0x842406218,
0x21080120280590c21a03887e13,0x300a41c0500e02004c0c01b,0x88300901403107011,0xc01d0500c21a83808111,0x83007310,0x101a,0xe42c07911,0x50120288590d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3600 : grecords 20 3600 g3600 = true := by decide +kernel

def g3620 : List ℕ := [0x60100258530b01e4440b01a,0x200721242a0600d,0x5010,0x4248610e,0x100400f,0x4240580c,0x44140380801442c8710f22004489114,0xc03107012c2805a0d,
0x82626,0x380941403007811,0x300801243d8a022,0x201002587810,0x300e4208490d,0x8280600e0210580d,6,0x8490a01643407810,
0x400e01e441888124260500a816,0x43007810,0x200801503908,0x108500b,0x88188400e,0x441403a0d,0x520ec248510b0184340700f0204528e21e,0x400a01c0430d21c03d09815,
0x4348700f,0x190380901883407414,0x820056100240510b01a43c08913,0xc0300901643106910,0x2070100248590f,0x4148300a01603007812,0xc2d86812,0x500c01c0400c,
0x8280c,0x280600e0200490e,0x10540c0248580c21b43c08314,0x20a01c04011,0x21042c07012,0x180400941643006b0f,0x2007,0x401803408111]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3620 : grecords 20 3620 g3620 = true := by decide +kernel

def g3640 : List ℕ := [0xc020062104398781042244889816,0x6c1d8510d,0x240550d81c03c88011,0x380c01a03808111,0x300801202886a0e,0x6014038082120288580e,0x300c0240510b01c03d88833,0xa01c0420b,
0x20068210500b21803c08012,0x20e0200480a,0,0x108640f,0x81807526,0x1003809,0x62160300690e0200470901302a0640e845,0xa4180380c,
0x8210500e0200500b01a03807a10222c498981402a05c8c01b0380740f921,0x210701002c0610d01c03c0a820,0x8190520c0240580c,0xc8310801282c06013,0x80300961482c86010,0x701002c8600e,0x300841407012,0x500c01c0480c21e84188815,
0x180400c42809115,0x62100280600f4220508a81e,0xc822070100280580d,0x7012,0x41005a1e,0xc8310901643006814,0x30a01803508011,0x300e4240500b01803807811,
0x4100410a2164320700f,7,0x8210701202c06815,0x641a04a0d01c03e88011,0x1004,0x400941603c08011,0x110280701402c0610d01c03c0b01a,0x100901643006921]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3640 : grecords 20 3640 g3640 = true := by decide +kernel

def g3660 : List ℕ := [0x642c06010,0x80188620f22004409013,0x180400a0288580f,0x40100280680e62044509015,0x280600e0218500b0180340710f0220540b018,0x70104240590c01a0510b018,0x110921402c0690f02404c0a817,0x190380a01ac3887817,
0x10050104300680e,0x13070100240510d4200440901a,0x80140310a,0x8510c,0x38094180340751c,0x80200680e,0x8280600e42406813,0x6110,
0x88200600e4200580d,0x803808012c2807210,0xe01e04089b15,0x180601843807a11,0x4180600f,0x14031070100250520d,0x410901483006b10,0xd,
0x1c8710f,0x8014033080124280580c21a03c08814,0xe4240680f,0x180400c01d8510b,0x10320a01d0400e,0x208480b41c04008812,0x1002487810,0x1c0420a2160300801102444c0a81d,
0x240680f,7,0xa0180390d21c03c08015,0x290600e42c07010,0xc01c06a0f,0x601003909,0x1050100248720f,0x401c0410b01a03888017]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3660 : grecords 20 3660 g3660 = true := by decide +kernel

def g3680 : List ℕ := [0x180a,0x601242a0601102404c0a232,0x200500c0208500d,0xa41c0490d01e4400d81d,0x1003a0801e44909815,0xc4240500d01e04409014,0x3012,0x20600e02004a0b,
0x100510d,0x420961a84409828,0xc01c0420a01603809816,0x10032080240500d01c03c08014,0x107,0x80210500c01c04009,0xc0300841202806811,0x180380a,
0x8711f,0x10210d,0x1042c0600d,0x88380d01c0400b017,0x410901443088813,0xa0240500c21a43807810,0x1a070184348801102e0640d01f,0x390e,
0x8200480a21a04008a1e,0x6014030080120420a816,0x420e02405012,0x180400921643809019,0xac200480a01603487910,0xc0300721242c06012,0x20c02887215,0x500e4240600f,
0xf,0xb01d03c880120260540b81b,0x30088140310701403887810,0x380901a03807a16,0x601403006910,0x1a09,0x1002805a0c,0xc248580e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3680 : grecords 20 3680 g3680 = true := by decide +kernel

def g3700 : List ℕ := [0x21202c0620d,0x400c830070100248600f,0x100400a016c3807812,0x180600e02405a12,0x160318680e,0x210501603487810,0x330c,0x1002488313,
0x300841c0400a21643007016,0x10401202c86910,0xc0380f,0x500c0240500c,0x180600e02004e1f,0xa21883507015,0x3064120280620e22204889815,0x100290821403807a10,
0x200500c02004a0a01803c08014,0x410e,0x22080200490e,0x80180420c02d06815,0xa01644008c1b,0x83811,0x80220f,0x14038090148308680e,
0x1643488212,0x100290601202c0600d01e4400881602e0640f026,0x8220500c4208580e01e84409014,0x1c8480b,0x208,0x140300901403487b11,0x3b0d,0x8200600e42004a11,
0x804810,0x220e4200500b,0x60108400a4180488a219,0x641d8510c,0x60180390801202805911,0x190400a4250901503006c0e01d,0x150310741643007a10,0x621403007012]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3700 : grecords 20 3700 g3700 = true := by decide +kernel

def g3720 : List ℕ := [0x941883587012,0x20064140310701a4390781302805c0d024,0x400d,0x1002a0921402c07813,0x10580c41a83887810,0x280921603407815,0x20c41c0420e,0x430921643487012,
0x300a0188500c01a44088812,0x601203487013,0xc2c0610e,0x818082120280580c61e84c0a019,0x188400a,0x320d,0x1006a0e,0x30090160300781a,
0x41805012,0x1403008,0x1807a10,0x40108280921643407015,0x882885a0e,0xac1c0530d,0x100280590d01c0540e01e,0x20f4240510b21803407012,
0x3487412,0x601803908012028071122260580d01c,0x600e02005110,0x3111,0xe0240610d,0x590e,0x601202c0600d01c03c88014,0x320801c0410a0184358781002304c0a216,
0x40140310b,0xe0200490a61683d08020,0x828072144300701002204809c1d,0x8480c01c04008814,0x10028062104240500b0180360711022484c0a916,0x2a06,0x500c02c89519,0xc21c0460a11b]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3720 : grecords 20 3720 g3720 = true := by decide +kernel

def g3740 : List ℕ := [0x4208580c21ac3807a13,0x200c02c0690f02044489817,0x580e,0xa,0x72184348b018,0x184a0b,0x1c0410921a83887910,0x40208480a01603007813,
0xe0200520b01a43888012,0x390801202c0690e,0x288680f,0x2084180420b,0x41443c09013,0x401c0590e,0x802d06a0e01f0408881f,0x290600e0248720f02044c0a816,
0x600e0240510d41e44188e1e,0x80140400a,0x601002807013,0x1c0500b,0x1004109,0x134308690e01e04188816,0x220842405a0d,0x100640e0200480a,
0x20a0240500c01a43888813,0xc0200841403087914,0x601884209a1a43807a12,0x480a,0x20060240580e,0x190500c0200500c01e04989916,0x300ec200480c01a43888813,0x400a,
0x201002d07111,0x100300a01884a0a01803407113,0x310b,0x500c4208490b01803e09213,0x1d05a0e42304b0981f,0x18064160308701122444c8a115,0x300803289a16,0x80200701442c8680f0208440a016]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3740 : grecords 20 3740 g3740 = true := by decide +kernel

def g3760 : List ℕ := [0x10701042c07811,0xc028060100240500b,0x60200480a21603507910,0x1c0430a0168300711d,0xc0280580d,0x2060100390821403007810,0x8200520e42c86418,4,
0xa0308680e42204c0a81602e0640d01e,0x20c01c0430b41a03809319,0x103a0841202885913,0x300721202c06114,0x701002905a0d01c03c088120280540b819,0x10031072100240700f,0xc140300b,0x401002407010,
0xa01986114,0x300c01c0500b,0x20a02084911,0x1003b08c220540c01d,0x40a01d85011,0x40150500d41c83c08117,0xc0400921843408117,0x20ac340720f02244c0b01a,
0x8414030070100240510ca1a03c08011,0x601604c8a916,0x4912,0x200701002d0710f,0x60100320f,0x280641002c07113,0x300801442d0610e,0xa0188380901a0380a619,
0x14038094180340a21d,0x100380a01603407916,0x1002886110,0x10074100248580f62204909815,0x601283106812,0x482885a0c,0x21202886a0e,0x4100300a21a03807812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3760 : grecords 20 3760 g3760 = true := by decide +kernel

def g3780 : List ℕ := [0x1c0490a21a44108813,0x300e8280580c,0xc028060100240600d,0x400a01c8400c01c03e89815,0x1c0400a01804409114,0x100600e,0xc82c08c14,0x10280701643987e13,
0,0x108390a01643108812,0x80290620e4208590d21e44089013,0x20600e0208490d21e0408aa1a,0xc41c0410a41c83c09013,0x140300901803487012,0x701442c06c13,0x640e02006017,
0x82109,0x158310a,0x42986c13,0xa01883408013,0x80e4240580c01a03807912,0x21060104280590c,0x210b,0x80240520b01803407010,
0x601042406211,0x180400901402c8630e,0x300a,0x30080200480a21883408012,0x1808,0x100310d21e04088b1a,0x183009,0x1803407110,
6,0x10500e0200530b21803407219,0x10028070124280690e,0x80390821202c0700f2200448ba20,0x80140300701a03807911,0x2100250500b21a03d09b17,0x480b,0x701083186812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3780 : grecords 20 3780 g3780 = true := by decide +kernel

def g3800 : List ℕ := [0x107,0x901643007514,0x3a08,0x220c41c0500b,0x4140310721202888813,0x210641002c8691c,0x92164300a81c,0xc8240500b01a44c8a816,
0x41003808,0x100520c02d0600e,0x300901442c0600e42084409015,0x520c4288580c21a03888211,0x490a2188340710f,0x8c208640d,0xc0240500b,0xa0190500c,
0x500e0218500c21cc3c0861c,0x390801402d0600e,0xc029092140348720f,0x104300680e,0x7b19,0x2007,0x441903a0a01a03c8841f,0x200501803507811,
0x10b,0x1c06115,0x20941403006b1e,0xc1c0510b0184340720f02084409018,0x210621203007017,0x1102809,0xc42306013,0x390901403087014,
0x4200490a01603808011,0x100300ec280580d,0x400a016c308680e,0x210521202c89113,0x20c01c0490b,0x320c02005a0c21ac480991c,0x10036100248510d41c44009816,0x841c05512]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3800 : grecords 20 3800 g3800 = true := by decide +kernel

def g3820 : List ℕ := [0x62120308690e01e04409016,0x2104280580e01e84008813,0x108290801683087019,0xa,0x520c01c8400901603407810,0x420e82007313,0x400c02007d24,0x10400a0240610d02104c0a916,
0xc01d8580d,0x540c01c85012,0x100500b01a03807c13,0x70104240700f,0x100510c01d04489013,0x140300801483808513,0x802406010,0x85a1a,
0x40c0200721403088015,0x1c8420c,0xa018038082180340700f4228480a115,0x190601203006b13,0x400c0280600e4200580c21a4400881202e0640d01d,0x200e0308680e,0x40c0200a,0xc830070124288711a,
0x320a42d861110240540b11a,0x20602004a0e,0x42d0601a,0x4200500b,0x831082120280590f62084409916,0x20a0250540e,0x200620e0240510c01a43c09013,0x2088312,
0x8590c21c03d8901e,0x2080140420c01a03987910,0x100300802005b11,0x140300701202805810,0x400a0180480a01c43c08814,0x401c8500d,0xc0300801443007111,0x280c02204809b1f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3820 : grecords 20 3820 g3820 = true := by decide +kernel

def g3840 : List ℕ := [0x841843407012,0x100380901442d8610d,0x200601c0490a,0x100410901603887810022c4c0a017,0x601c8410a016c3d08812,0x28080124300691a,0x641403809115,0x20050120288680e,
0x84200480a41843409814,0x4210ac19,0x2064100380d,0xc8400b,0x1c0400c,0x1c8500c0240640e11d,0x8200500c01d04a0a41a04008818,0x28070100240510c01a43807a10,
0x300a01883908a12,0x380a01a4418a818,0x84308680e,0x200801403109,0xd8380d,0x1483908012c2805a0c,0x10030070120280590e,0xc02109014c31082110240540b01d,
0x500c42405b0d,0x300e0240580c01a03887910,0x110580f,0x20842d0700f,0x1050164308680f,0x100320690e01e04909815,0x80190841242d07819,0x40240620d42044509013,
0x20a81c0400a0160308681002606c1002104409012829,0x20072100280590c,0x4180600d,0x1004209414c3c0881b,0x148380a2160348b41a,0xa81c8400e21e04089814,0x200b,0xe0470d21e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3840 : grecords 20 3840 g3840 = true := by decide +kernel

def g3860 : List ℕ := [0x100280d,0x300c4280580c41c04c0a817,0x3108,0x70120280580e,0x10601843908011,0x2085010,0xc020082124290680e,0x20c01c0580c01a03c08814,
0x602006012,0x10390881843487114,0x400c01c8480a41a03887b1002204909c20,0x200801c0490d,0xa01c85812,0x300801503808,0xc42806a0f4200480a019,0xc81c8480e,
0x601002c06011,0x60100240580d,0xa01803a0b,0x41404a0c,0x300821442e06d23,0x10821483186911,0x200620e4200490a,0x20084188380b01c04a8b021,
0x620e42d8620e,0x828060168310680f02004589119,0x42c0620d,0x3008,0x311,0x4910,0xc04723,0x20080180400941403408111,
0x20721202805a14,0x40a,0x300e0248510b21a04409815,0x601002405015,0x701002c0610da1e04008813,0x110541202885b15,0x8300a01603407018,0x41090160318740f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3860 : grecords 20 3860 g3860 = true := by decide +kernel

def g3880 : List ℕ := [0x140380821603408011,0x180821402c08913,0x10841202807811,0x200480a21843888813,0x441c0490a,0x320c81c0490d,0x500c01c8400a0160310680f,0xc0200480b01883e88018,
0x500e,0x601402d86d24,0x64290600d,0xc0280701202c0610d01c03c0a015,0x500c0240620e21e04108912,0x20c02405115,0x100340700f,0x100480a,
0xc0380801282c8730f620844896132280580c01d,0x400a02004a0b21843487b19,0x82906910,0xc0390a21883407813,0x2007910,0x40100300841402d06816,0x41a09214,0x200500c02c8600e01e4400a01f,
0x200600e0200680e0208540b017,0x10600e02004b0d,0xc028064108250500b,0x20802a8690e,0x10300801c0480b,0x2070100248510c01c03c0891f,0x110500e,0x190921804509015,
0x200e0248510c,0xc4208520f,0x200701683106a13,0x108300701a03809314,0x401402c0680f,0xc0288600e2200480981d,0x18072160300680e01e04008812,0x200801203007010]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3880 : grecords 20 3880 g3880 = true := by decide +kernel

def g3900 : List ℕ := [0x10400a4240510c01a43807810,0x1503408111,0xe4240500e,0x8180540e0240510c,0x80180380901482c8700f,0x1c8410b,0xa01c0480b21d04009115,0x300882c0710f,
0x8400a01c03c88011,0xc4318680e,0x7911,0x84308680f,0x300c0200490a01803807812,0x200490e01e44009219,0x240b,0x18038080120340710f,
0x201643108818,0x80200510b,0x400a4208500c,0x400c4200590f,0x2506011,0x380821643888012,0x801202905b0c21a03807911,0x40092140300680e,
0x40c0300801643807810,0x8280601402c0720f22004809815,0x280620e0258580d,0xc0248500f,0x1807110,9,0x10310b01883487c14,0x500c4240510b01843607012,
0x400c0208620e,0x60e02407910,0x80140490a,0x400a0200480a81e44108813,0x1803908,0x40100280600e82405112,0x480b,0x60200480b01803407812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3900 : grecords 20 3900 g3900 = true := by decide +kernel

def g3920 : List ℕ := [0x842488311,0x8200601203c08012,0x1006,0xa01c0400b2188348700f0200448a0150360780f94d,0x8480a,0x83007,0x64200510d01c03e0a018,0x1042100248510b,
0x320c03006a12,0x180400a0240590d61e44008a12,0x108580e01e04409815,0x2080150300b01a83907810,0x83909,0x400c4200490d,0x44104240540d01e04c0a015,0x802c8891b,
0x8020070108320680f02044489114,0x110400a4200490f,0x620e43408012,0xc02908012028071110240580d81e,0x64240580d,0x801403209014c2c86b10,0x106,8,
0x10c,0x601803b0921c04008812,0x300e03408912,0x110901402d08114,0x100280601c43c08012,0x11070100248500b,0x180500ec318791b,0x320842806013,
0x200501503508e13,0x20cc240580c,0x180400921603106a0f0200480a015,0x80180410d01c43c08812,0x20c01c8480a,0x94180348701e,0x82806a0f,0x10380821202d8610d]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3920 : grecords 20 3920 g3920 = true := by decide +kernel

def g3940 : List ℕ := [0x8390801a43808113,0x8210f,0xe0248510b0180480a017,0x40200480d01e0440b918,0x18580c,0x22080208680e41e04008817,0x30080200440c21b,0x601884c0e,
0x10801402d06a0e41e04088812,0x10040120290580c,0x220a42c8711c,0x400c8300821202c87011,0x20e0320690e,0x400c01c8480c01a03a09013,0x100390a01683407217,0x180721043c889120294580d41e,
0x220a0180480b01a03a08812,0x1003008014838080120288580c01a03c0a81c,0x80200500b,0x721402c0600e62044c8b017,0x2006b11,0x100400c82084814,0x20060148490b41883507810,0x1142c0610e41ec4008815,
0x40c028064144340700f,0xc42887110,7,0x500e02285012,0xa41c0410901603007010,0x1806011,0xa0290680f,0x201242c070104224480a215,
0xc831070140460b01e,0x801c0500d,0x180380a,0x500e42086116,0x280b,0x401482c0600d,0x210500c0218610d,0x1003012c2c8680e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3940 : grecords 20 3940 g3940 = true := by decide +kernel

def g3960 : List ℕ := [0x2912,0xa,0x41002806,0x108490d01c03c08011,0x580c21c4480a816,0xc41c04812,0x941e04409116,0x300a4180410a0164300680e,
0x190721042807812,0x400a82405a0c01a03c0b81c,0xc0200801443408025,0x300a0188400a01c04489814,0x941603088c1a,0x1c0410a21a03e090136280540b91a,0x100400e4310680f,0x200500c01c8540b,
0x300a41c0500b41803407b11,0x20140300690e,0xc02106,0x300e0200480a41c43c08016,0x1030080180480e01e0410a321,0x31092140300680e01e44489214,0x80148390841403007911,0x8520b41a83808011,
0x84140380821442c86a0e02004409014,0x200490a,0x188510b41803688211,0x290821242e88111,0x41003107,0x80198380801243007813,0x100280a41643487111,0x8410901643086810,
0x21052100240510c21e04089046,0x110701402c0680f,0x18300a01603c0a818,0x20e83587011,0x200601d0400b61803407010,0x210741002807823,0x42485011,0x20e02084a0a01603807815]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3960 : grecords 20 3960 g3960 = true := by decide +kernel

def g3980 : List ℕ := [0x802007311,0xa01604088914,0x1c0400a01e0440a019,0x80300710f,0x8208500b018c3408013,0x100400b0188340700f22404c0a81803407810822,0xe4240500b,0x60108250510b21c04889818,
0x180581a,0x108480b22404c0a82d,0x300841c8400941403407810,0x20c02c8600e,0x1005212,0x320a01d0480b01c03c88813,0x4100280600d,0x140380b01843408111,
0x140480a01c03e0a816,0x600e42c0600e,0x1008,0xc03b16,0x180400e4200500c41a03808115,0x410a61a03809016,0x190621283006912,0x180941482c87110,
0x8430a01683007812,0x801242c0600e01e0480b321,0x220d,0x100400e42c880110260500a816,0x128300690e,0x1202c88917,0xc820082120280590c21a03808011,0x601202887911,
0x290b,0xc0200a01683407010,0x701002406913,0x841c8480d,0x28060120348700f,0x80180380a01843c08815,0x140320821403006c18,0x1c0480b01a83907912]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check3980 : grecords 20 3980 g3980 = true := by decide +kernel

def g4000 : List ℕ := [0x300a03487811,0x32080188490d,0xc43008b13,0x380c01c04009115,0x2907,0x10030100280610d4260548b018,0x1002406812,0x3a0961c43c08012,
0xa41883809,0x280601203087b16,0x60100250580c,0x8418040094160340700f,0x140300c,0x210941402c88912,0x40280600f,0xc0410901402c06810,
0x201243106b15,0x200c82004811,0x400e02005c11,0x100300a0200530d21c84008a12,0x300c4210480b0180348751102444c0a817,0x1c0400901c04c0a015,0x42104248580c01a0480c01c,0x40208490b21ac4409113,
0x818040100240590d21c03d08a12,0x20520e0200480c,0x8030092140310881f,0x1a43807b12,0x180480a01603508012,0x801202886816,0x72124288580d,0x60104288600f0200608d01c,
0x500e0310710f,0x4188480a016c348791603406c0e82d,0x10070104248500b,0x2887115,0x8190b01803807b23,0x10420c01d0490a61603888016,0x1004,0x60104240700f0250528b019]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4000 : grecords 20 4000 g4000 = true := by decide +kernel

def g4020 : List ℕ := [0x300680e,0x600e0210480a4160320680e01e4400901b,0x210b,0x280701402c0620d01c83c08012,0x80310801803407318,0x280801203106a0e,0x190500b,0x40c4250610e21e04088812,
0x4100280ac16c3807939,0x4100380b61843808211,0x182907,0x1042c86813,0xc02d87012,0x280701282806013,0x40188380e,0x320c03c0811a,
0xc03a0861803407c19,0x390b21a03988115,0x1003008,0x1c8480a21603086a0e,0x200e0200480c,0x1c,0x590c,0x30090168340700f,
0x4140300680f,0x1403009014431872100260540e81f,0x601242c0680e,0x210500c02085c0f021044891132284540b01a,0x30072100240500b01a04008812,0x941482c0610d,0x2005,0x8410d,
0x400e03407111,0x500e8300710f02084c0c01a,0x41e05810,0x682c0610d21c44089816,0x40108310c01c0400a11502c0640e823,0x100248610d02c0600d625,0xc8410901402d07911,0x180400c0240590c01a43c0801e]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4020 : grecords 20 4020 g4020 = true := by decide +kernel

def g4040 : List ℕ := [0x280e,0x290a21843d8d41e,0x2080220580d,0x60118620d,0x20802087916,0x108280661803407914,0xc0218480b01a03808812,0x400f0200580e0200500a917,
0x7210c288610f,0x820070104240580c01b43c08813,0xa41e0500b0184340720f,0x801c8410b0224500b318,0x10601042c0600e21e04009313,0x180420ac3086a0e41e04008913,0x640e0248590d01d04409016,0x210b,
0x108310901603408015,0,0x320a0188480b,0x500c01d8510b81a03c08311,0x20080148300c01a03d0a116,0x200801804209,0x200521404089716,0xd0380a21843807811,
0xc01c0500e,0x100500c42006813,0x20e0200480a21e04008f29,0x109,0x8600d41e04188a12,0x300c0240620e21e84c0a018,0x104109,0x14030080180400b019,
0xc0200490b,0x290701202a06810,0x3808016c340700f,0x280601242e08f1e,0x140500e,0x118330c21a03888812,0x1c8500c41a03c09014,0x20a0180580c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4040 : grecords 20 4040 g4040 = true := by decide +kernel

def g4060 : List ℕ := [0x520c01c8480b21883887812,0x60118610e,0x44100280801402c8610d,0x88590c01a03c08014,0x1c0480d,0x88380b,0x520e8200490a2160300690e,0xa418838080120288580d,
0x10420c4240590d,0x1207,0x2806,0x601082c079100260500a818,0x3108,0x300c01c840090144300690e02404c0a115,0xa0180380b21804008813,0x20080180410e,
0x11e,0x400a01c8400a21a43808015,0x30082140300680e,0x20500e0298730f,0x20c42c8680e,0x8038082164340781302a0680e02504c0b417834,0x120801c03c08211,0x320802004a0c,
0x1a15,0x761202805b0f,0x3109,0x20c42885810,0x42086411,0x2406116,0x100400c01c44188812,0xc01c0420a01a03807810,
0x820070104288590c,0x150710f4200440b017,0x1084168308680f,0x601c0480e,0x20842c06b0f,0x210a21c4418a018,0x280601043088f1c,0xa0200480a221c4589013]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4060 : grecords 20 4060 g4060 = true := by decide +kernel

def g4080 : List ℕ := [0x1c8410e02004409221,0x100300701403007113,0x300841c0480b21803607812,0x70160300690e,0x500c01c04209,0x2007012028078100240600c826,0xe0200480a2160308690e,0x280801202c8620d01c43c08012,
0x380821643006918,0x230540e0200580d01e440088132280540b01c,0x1012,0x15838084120280680f0200440a015,0x400a0180380c,0x420a41d0600d02c05c0c01a,0x1c0480b0208440a019,0x8208490fe208500b31e,
0x104610c300680e,0x88320741002406027,0x180781482c0740f,0x109,0x103b0a4170448a817,0x104817,0x100300801804a0d,0x300701242805a0c01a43c09013,
0x400a42887914,0x20c8200680e020c450b217,0x200500c0200500b01a83808a13,0x200a42005b0d,0x10e,0x80120280610e01e04008817,0x20d0240500b02004a8aa52,0x80180600e02084916,
0x10520c4208580c,0x82911,0x41484a0a,0x188500b01c04409016,0x2100248520b01803808913,0x1084a0e21e44109814,0x80280741a0380901a,0x8300901803487111]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4080 : grecords 20 4080 g4080 = true := by decide +kernel

def g4100 : List ℕ := [0x280a,0xe4280680e,0,0x140480b61803808015,0x200801c8420921a438880110260500a91c,0x64208500b01a83c09914,0x140500c01c44088813,0x8300721083407912,
0xe0200600f,0x500e8248590c01a04088814,0x380d,0x200e02486614,0xe42c0680e,0xd0490c,0x68180400e,0x20a0180420a41643408211,
0x2809,0xa01886918,0x320802585a10,0x110300801603407110,0x80410901403487811,0x109,0x500c0240580c21a03888015,0x80390c,
0x20070160340730f2208480a917,0x90280621883607015,0xe0248580c,0x220c0200500b21843487018,0x400c028070124288600d41c03c88112,0x400a01c0400921703588a12,0x600e0280590c,0x500c41c85a0c81a03c8b818,
0,0x882a0701082806813,0x642405811,0x200721402c08a13,0xc8290a0164310680e,0x300a4248580c81c03c08816,0x861202b8e820,0x84140380a01603007014]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4100 : grecords 20 4100 g4100 = true := by decide +kernel

def g4120 : List ℕ := [0x600e01e44009015,0x200590f,0x8190701042c0610e0200440d028,0x210821603807813,0x1e8500b21803488812,0x10520e21e04009915,0x301082a0680e,0x20a0180390861803507018,
0x3213,0x200941e04188b122260548b018,0x180680e01e04c0a015,0x40c82a0600d01c03c08011,0x300801c0590c,0x10038092144300680f22004489213,0x180400901403587010,0x21403487811,
0x741403408b13,0x601c8510ba200540f824,0x280841242806111,0x721c03c08012,0x80200b01803509139,0xc0280801c04809816,0x420a01c0500c,0x18060120280680e,
0x80180480a2164308700f4220480981402a0620e02d,5,0x821080140360d11c,0xa0200500b,0x30108280580c01a04409014,0xc,0x200520c01c0480d,0x601002885a0c,
0x620e8200510c01a44008812,0x140310701002485c15,0x2a0a216030070106264500c14d,0x200801c08e12,0x501042505812,0x1803c13,0x32080180380801282807a1b,0xc828074120280580f]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4120 : grecords 20 4120 g4120 = true := by decide +kernel

def g4140 : List ℕ := [0x1484009,0x1060100290580c,0x501002c0600f,0x18072108290580d,0x32080140318690e,0x100280841803c081122280580c81c,0x20a01c0510b21843c0a11c,0x90410901c03d88912,
0x301683006c20,0x20e02c07011,0xc8200941603007813,0x400e42c0a818,0x18052104248500b,0x10600e0280580c01e0430a01903807c11927,0x801804b10,0x80380a0160310680e,
0x2060100380921603006810,0x20062160300680e,0x10600e0240600d,0x300801c0500b21e44489013,0xe03408111,0x801c0420b01804008912028c540c019,0x52120300730f,0x1003a0b,
0x50120288600e21e0440a919,0xa0208480c,0x80140320d,0x80280921402c0610e,0x8260510b218038084114268500b918,0x1202c88012,0x300e,0x4210,
0x2406317,0x62104280590e,0x140300690f02004409013,0x140380921402c0610f62004509918,0x80140320801443807a10,0x29070100248600d41d03d89817,0x510e,0xb01843c08011]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4140 : grecords 20 4140 g4140 = true := by decide +kernel

def g4160 : List ℕ := [0x180620f0240600d,0x300ac1885913,0x60104240580c81a03c081110244500b01a,0x20084140600d0220500d81e,0xc8208480c,0x100480d,0x30901884c0ab34,0xd21c43d0811d,
0x10621043006817,0x1403a0801402d06a0f,0x2189027,0x500e42c0680f,0x1043087012,0x108400a01a0380da22,0x30082120280680f221046090140300700e820,0x83a0901402c07815,
0xc0240500b21803807811,0x290701403106b10,0x70100240580c,0x300821b4390a018,0x1242c8600e,0x1804109414c2c0620d01c04609216,0xe0208600d01c04008b12,0x8190500c82905b19,
0x10620e4280580d01d04489013,0xc03a0801202807010,0x140500d,0x80180420e42c88511,0x8180a61844089013,0x290941643007315,0x3809,0x300c01c8400b01883887813,
0x148500c,0x401843807b10,0x140320901603008017,0x3216c300680e,0x3007011,0x148490a,0x190400e8300700f,0x200a01883808414c2c86610]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4160 : grecords 20 4160 g4160 = true := by decide +kernel

def g4180 : List ℕ := [0x180701402c0610e,0x401403207,0x621403407812,0xc0210510b01a03807a13,0x200881c8600d,0x83808,0x100300c01c06d15,0xc8220600e4248510b21a8388b918,
0x200500c02008812,0x1803407010,0xc0200500f0300700f,0x300e0208480c,0x200721002c0700f,0xa0240590e02a0580c81b,0x4180480c,0x20e4200480a21a04008912,
0x180380d,0x10300901e44208a12,0x5a0c01a04489016,0xc0248510b,0x300701402c08211,0x200500e0200580c,0x180520e4240580d21c8480c81c,0x42885911,
0x300a0200480a,0x200641003008218839878110244538cb1a,0x20c01c04a0d,0x40188400b0184398821c,0x80380801803587913,0x200490a,0x100280590d,0x8380a01603887810,
0x4310690e41e0440aa1e,0x200501002805812,0x280620e0200500b,0x1c0400901a0408a615,0xc0310b,0x60c01e0500c01a03c8801b,0x190c,0xc030070128280580e01e04489014]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4180 : grecords 20 4180 g4180 = true := by decide +kernel

def g4200 : List ℕ := [0x20e02a0580c,0x801c04009,0x15038090148348700f,0x410e,0x1102405814,0x602c8620d,0x400b21803c08913,0xa0188390921a03c882114260500a81602e0680d821,
0x100620e02004820,0x400c0248600e0260500b11703006c0e02004208c12027,0xe0208600d01c04009814,0x530c01c8440a917,0x280600e03408912,0xa0180480c,0x60180410c,0x2c0680e,
0x180380801403907910,0x7810,0x400c41d0500b21883407a12,0x10050124290600e,0x18084124280580c01c83c08114,0x100380b01a43f08022,0x81b0901442c8620f,0x60140300901603487810,
0xa0248500d,0x821242c06c1404209413031,0x80210660e42487912,0x88380a,0x14040090160388a019,0xa,0x2016,0x620e0240530c01ac3c08a15,
0x10600e4210700f,0x180a01643407813,0x20400a0180520b218038079100228480b01e,0x320c,0x54104308750f0264500b228,0x20e4250690e01e84409013,0x103008,0x3a090144310691002244909818]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4200 : grecords 20 4200 g4200 = true := by decide +kernel

def g4220 : List ℕ := [0x180480c01e0508a81d,0x601483a090168300690e,0x4009,0x300c8288600d21c03c0981d,0x72100240580e02004409018,0xcc200581002304989815,0x200801202c8600e,0x3b0801443407210,
0x412c3006a0f42044509016,0x1908,0x200a2160300801502c0600d01d,0x320c43c08914,0x300801803488112,0x2084280580e,0x84812,0x180590c,
0x120cc1a03c88211,0x10310801243007810,0x5410c420b61c,0xe0208600f,0x108011,0x280621402c8ac16,0x2205212c300681002444c8a015,0x300c0200480c01a03c08015,
0x190500c01c84211,0x41484a0e,0xe0240500d,0,0x140390901604108812,0x84180580c01e44509814,0x180701003008912,0xc41c0410e,
0xc86a11,0x490d,0x1442c8710f,0x20801803808,0x21202d06312,0x601003008016c3006817,0x3c19,0x20094144400a019]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4220 : grecords 20 4220 g4220 = true := by decide +kernel

def g4240 : List ℕ := [0x540b218c3e08515,0x20e42407110,0x300841c04515,0x8380a0160340730f,0x100420c,0x8490ea1e0450b519,0x60188410a6174310680e,0x500e42805b16,
0x180741003809013,0x200641504009,0xa8248580d01e0400951b,0x1062100240520b0198348700f02a0640d01f,0x18040108280600d,0x104240580f0204540b81b,0x3a0a2164350741d,0x7016c3507811,
0x2106216,0x100380821203086811,0x6c3409217,0x601c0400b0184610c81b,0x180701282c0680f,0x80180510b21c03c88512,0xc0490f,0x20701683808a12,
0x10521603488212,0xc029062100248680f,0x180380b,0x150520b01a44809815,0x4140300761883408916,0x601c0410c,0x400e,0x601002405b0c21a03888013,
0xc41c0520b,0x821202886a0f,0x701042c07810,0x30070100248590c21a04409017,0x4248690f0220480a015,0xa01c0400a61843888b15,0x41483a15,0x1243487210]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4240 : grecords 20 4240 g4240 = true := by decide +kernel

def g4260 : List ℕ := [0x280b01843407013,0x43092148300680f,0x882a0b,0x70164300700f,0x80148500b01a04088816,0x8200520c01c0480a01cc3c08812,0x401402d88a17,0x200a4200480b2180440a415,
0x280620e03187513,0x100600e0210480b01a03987a12,0x200c02086a0e,0x801c0480b41803407813028c580b819,0x540c0240620d61c03c08511,0x1202905914,0x10290821283007815,0xc0240600e01e04008812,
0xcc208600d41e8440a016,0xa42006012,0xc0280b,0x6014838084160308710f02244809818,0x2c0901403008913,0x140500c,0x80188380801202c8600e,0x180500c0208480b0200480a816,
0x20521402c07010,0x4311,0x641442d06119,0xe0208510d21c03c08812,0x601282908d13,0x280c,0xc01c04310,0x180420e0240510b01943807910,
0x300a0250500c,0x100400901603507a13,0xc03808114,0x40160340921b,0x180441002886010,0xc0210e,0x200490b41803808313,0x200641002d07112]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4260 : grecords 20 4260 g4260 = true := by decide +kernel

def g4280 : List ℕ := [0x200501202a06826,0x803007816,0x1004b0a,0x14039084140300881c,0x188580c,0x210590d,0x500c01c0480a01643088a12,0x4200480a0160310680f,
0x148300821643808314,0x10380821283007b14,0xc0280580d,0x501403887910,0xe42c8680e,0xac250500e,0x380801403007816,0x400c01c8480c01c04108b120260558b819,
0x108680f02084489113,0xc01c06b0e,0xc0200761403c09113,0x10701442c88b13,0x200480c01e04088815,0x20060140390801484409016,0xc028074104280600e41e0480a816,0x20084148300841a0380911a,
0x1002c86a0e01e04189014,0x300901403086811,0x10028078140300640f01f,0x4108400b41a4388911302845d0c01b,0x1c0410a21603106910,0x10400e02585c0d41c43e09814,0x140380901443907912,0x2a0881a43807a13,
0x310721403507010,0x41d04009,0x4014,0x100440a41807910,0xa01c8600d01cc3c88011,0x40240520b018035071100224580e81e,0x80300b,0x480a01883c08616]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4280 : grecords 20 4280 g4280 = true := by decide +kernel

def g4300 : List ℕ := [0x4150411b,0x20901543c88012,0x108480c,0x80480a,0x83a0821482c8690e,0xd,0xc,0x80148390801282c0610f,
0x1403087010,0x10520e02d06110022c4889a14,0x901803587011,0x200c4200480e,0x300c41c0480a,0x100421002806210,0x500f22304909b14,0xa0280590e,
0x20821603108418,0xa01c0400a0200440ad19,0x8188510c,0x80180500e4200480b21803887b1002e06010822,0x10500e0250600e0320740f820,0x6014839080140390b818,0x100a4164310710f,0x80240610f,
0x41c04009014434079120264518a916,0x20088164340731102484c0a81602e0640e226,0x300a21603086910,0x21042c0aa16,0x1c0480b,0x42886811,0x500c01c0510b,0x20c01c8480e,
0x801202c08a15,0x20b41883407810,0xa0180490b,0x60200480c02206410826,0x600e4248500b01843487114,0x10841803407910,0x280741203407010,0x401483812]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4300 : grecords 20 4300 g4300 = true := by decide +kernel

def g4320 : List ℕ := [0x60188390981643007011,0xec3007010,0x8480e,0x84200610d,0xc0280701202808214,0x520e02888112,0x320701002c87013,0x600e8568b81b,
0x10380841e04009914,0xc838084140300781322a05c0c31b,0x41090164300680f,0x107012430075110240540b219,0x82009,0x61402c8600f,0x20400e0210490d,0x30d,
0x1405010,0x108280821402c0640e,0x180440e4200590e,0x4309014c2c87010,0x100290600d01e84008812,0x7211,0x2487110,0xe02805916,
0x108400a016030070100220480a020,0x140300721082c0620d01f44008c1e,0x210701002806220,0x8c240620d41c03e08211,0x300e,0x41c8400a0160300700f0280580b81a,0x83008,0x8580d,
0x40c0480a4160340921d,0x60100280601042c0600d,0x801804d15,0x280701042c06825,0xc42485815,0x400a41d8580c,0x600e22084489115,0x10490b41a83807811]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4320 : grecords 20 4320 g4320 = true := by decide +kernel

def g4340 : List ℕ := [0x421803c89115,0x300861643007513,0x5012c3508515,0x180461442c0610d01c83c08a124260588b818,0x321002905a0c21b4418901a,0x2070120290680e01e84088817,0x410901603087012,0x84140380a01c04409017,
0x600e42104b0c01c03c8a016,0x200500e0208610d,0x280621202c8600d,0x42006e0f2200440a015,0x2108280580c,0x200a,0x1070120298590e,0xa01c8500b,
0x1805b0c21d84889915,0x210701242c0610e,0x200500c0288580e,0x642507111,0x4140310801442d0600e22284809814,0x1003109,0x400c01c0400a01603609319,0x8c240500e,
0xc0600d,0x280821243107811,0x200c,0x40104248500c01e44208d15,0x22050140300680e61e04489013,0x42806a0e,0x230e,0x530c01a84089216,
0x828082160350921c,0x521002805a12,0x721282806915,0x2080120280590d,0x1342806a0e,0x320c01a04509818,0xc8300701e4408a015,0x18038090184368701102444c8a015]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4340 : grecords 20 4340 g4340 = true := by decide +kernel

def g4360 : List ℕ := [0x500e4208490a01603107012,0xc02c07110,0x80220c01c04008a14,0x10500c02807911,0x200620e02c06114,0x400c0200701203407113,0x821483407010,0x8480d,
0x100500c4258500f,0xa0180400c01e44d0ca1b,0x300a01803a14,0x10300e4248510b01803487010,0x290600e42807010,0x802a0901402c0600f0204448a118,0x108410941402c0690f,0x290600e8288680f,
0x1884a0b,0xa0240600d,0x300d43807810,0x40c82c0600e,0xc0240620e01e0500c01a,0xc03088b12,0x10070120280610d41c43c0cd1e,0xc0200600e02406b0f,
0x110520c4208480a21843487010,0x3a092170308680e21e04008a19,0x1805515,0x1004009,0x310,0x80180600e02085a0c01a44409017,0x380b01803407b27,0x300a41c8530e,
0x801805210c2c8600d,0x20921603887a10,0x41c0410a01a03c88912,0x40100240500c01e040889120264540b117,0x118590c01a84189814,0x3809,0x500d,0x4148300801603008b17]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4360 : grecords 20 4360 g4360 = true := by decide +kernel

def g4380 : List ℕ := [0xa03c09414,0x961402c0610f422c480a03e,0x20521002c8610d41e04009015,0x20c01c0400d01cc3c09014,0x20070108240580d,0x60240500b4180340710f,0x40200480f,0x32124280680e,
0x81c04b0a01c43c88c130280540b017,0x2088c24,0x190d,0x100300701c03c0811342cc5c0c41a,0x8300701402c88111,0xc03a0a,0x80218610f220c510a816,0x601202c0611a,
0x210601242c0680e01e04809815,0x20070120350720f2204450d81e,0x490c01a038878110260500a819,0xc4200500b61c43c881110240580c11a,0x601803407214,0x20601c0580d,0x201002405811,0x20082128318881e,
0xa8240510d,0x80200901402c0600d01c03c08112,0x1d0510c01a038882130280580c01c,0x831082184348781c,0x180480a,0x841887810,0x621483507a10,0x400e,
0xa0180480f,0x42104240500b01a84089113,0x48180380801402c0600d,0x18062140320710f,0x29072100280680f,0xc0288580c01c83c08813,0x20a0280680f,0x2407014]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4380 : grecords 20 4380 g4380 = true := by decide +kernel

def g4400 : List ℕ := [0x180801202d86812,0x801c0400921402c0600f,0x601404211,0x821603007110,0x828084128280680e01e04088813,0x400e42885b11,0x380801203487010,0x80180388891a,
0x2009014c3488112,0xc4290680e41e04009919,0x150300921603006a0e,0xc021070104240580d,0x80200480a2164300680f02404c0b819,0x88200a01603c89016,0x41c0490a418034071100244540d01b,0x500c0240550f0224480a21502e0600d01c,
0xe02a06015,0x140380e0240500a816,0x280580e,0x80580c01a038078100260540b81a,0x140400a4168300680e,0x10300a21a0408881b,0x1405816,0x401c040090160320681e,
0x10400a01c0490c,0x3a0c6224548b01c,0x4010029070124280590c0200540c91e,0xc03007,0x842c86012,0x400c8300690e,0x80208480c,0x841c8410b21a03c08817,
0x40248580f,0x80380a01643006814,0x83b0921a0488a816,0x300a8380a015,0x1082c07110,0x621403407012,0x1c86a0e,6]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4400 : grecords 20 4400 g4400 = true := by decide +kernel

def g4420 : List ℕ := [0x41c0410b,0xa0180380941a44009013,0x201003207015,0x80128280590c22004d8c119,0x501603588913,0x20c0200500b21883a07812,0x180720f,0x883111,
0x320e02b0700f,0x410901804088915,0x10500c4200490e,0x300a41c04009016c300680e,0xc0200c21a03808214,0x40200500b,0x10420e82c0600e,0x20c01c0400a41a43807a15,
0x120280580c02284989916,0xc028070128280600e01e04208912,0x81804913,0x41003487012,0x601003b0d01c04d0a015,0x83a0c,0x180741883407211,0x10400a018838080124288580c21a03809816,
0x1086010,0xa0188580f0200480a117,0x300741002c0700f,0x10541002886d0e,0,0xec2806913,0,0x300c0200480a81843988815,
0x80180500c41c03c89014,0x140480a01a03807a16,0x2109016c3407310,0xc01c0510c61e0408a829,0x44208480a,0x20060100250500c01ac3887c11,0x400c4240500e,0x8300a]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4420 : grecords 20 4420 g4420 = true := by decide +kernel

def g4440 : List ℕ := [0x41c04a14,0x300ec2d06a0f,0x180400c02405a0c,0x20e0200490a0184448a81c,0x100500c4248580d01c03c088122264500d922,0x10581242c0600d023c4809818,0x80480a,0xe02084b0d01ec4509015,
0x601002c08012,0x28074120310690e81e44008812,0x200500e0240620d01c43c08013,0x4180380801c8440a218,0x100248500f,0x2100240640e01e44409014,0x8610e,0x400c0330861443009017,
0x148400c01a04c0a521,0x210b41803c08011,0x40c8280660ec240580c,0xa4188510b01a03809014,0xc03514,0x10032072124280580c01e0440a816,8,0x28070120280610f,
0x38080148348700f,0x50100248500e,0xa01c8400b01803408812,0x8310b21a43c88011,0x20a41c0580f,0x810029064124300680e42004409016,0x18680e01e44208a16,0x400c,
0x40200590d,0x1c04a0d,0x280c01c04009313,0xa0180390921e0480a01a,0x500c41c8500b41a03c08914,0x10521002805b0e,0x60108280841203908014,0x10420e0200600d21e44008b1c]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4440 : grecords 20 4440 g4440 = true := by decide +kernel

def g4460 : List ℕ := [0x600e83106c1a,0x8290701a03807e15,0x400e02c0610e01e4400901703608012125,0xc02c0701142404c0b017,0x1644409013,7,0x601042c06214,0x4248590d,
0xc0200520b01803888912,0x520c01c0410901683409114,0x420cc1c04a0a41603808111,0x801603407910,0x601402c0650e,0x310c41a03888817,0x40220530c01a03807812,0x41002a070108340710f2200500b818,
0x1403a0901a438079100280540b017,0x60288600e,0x490b,0x300a01603407112,0x300b,0x10080144310781002a05c8c820,0xe42187812,0x206014032070100280600d,
0x80200511c,0x200601042505a0d,0x410901603006810,0x410e,0x180420c01c04a0a01603507014,0x18060100248500b,0x85a0d,0x901c8480b01c0440a81703808010826,
0x400c0410e,0x801403808,0x80280620e0300a019,0x108300701803407913,0x108300a616c340720f,0x14038082160300710f2224580c025,0x1004013,0x701202c08014]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4460 : grecords 20 4460 g4460 = true := by decide +kernel

def g4480 : List ℕ := [0x60248580c0200480a820,0x100280701042485212,0x8280701202c07810,0x420a01c8710f,0xc02805a0d01c43c08011,0xc02007,0xc200580c21e84409014,0x180530e,
0x10b41a83807a11,0x300721003488011,0x210721002885b0d61c03c0801102a0588b81a0380781082404a09c15832,0x501002d0700f,0x1908,0x188380921a43c08215,0xa81c8481002204d8aa16,0x80188520b01a04008a20,
0x200c01c8500d,0x1090160300690e21e44188812,0x1002809,0x21003089015,0x9014c4008912,0x11,0x30100248500c,0x104288590c01a038888120260500b819,
0x2064200500b01804809815,0x500c0200580d,0x500c03907811,0xc028070160340710f,0x80480c,0xa4180430c,0xa,0x8280701042806a0e,
0x321042485819,0x200600e0280610e01e04189019,0x140390a21683409214,0x80280901403009018,0x701442d0620f,0xa0248590c61c03d08011,0x180400a01843c08813,0x4100240580d21c44089a14]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4480 : grecords 20 4480 g4480 = true := by decide +kernel

def g4500 : List ℕ := [0x520e02485f0d,0x10033070100248610d61c04008d16,0x80188510b,0x602405a1d,0x40180480e,0x500c020851100224570e036,0x100400a4160330700f,0x601083809216034070110240500b118,
0x140480aa1603888018,0x10028064120290590d02044809914,0x120300680e,0xc0380801203c08116,0x20084140380841202c88012,0x421003407010,0x8240590d21c03c88012,0x140310c61c43c08011,
0xc0330a21603086a120260508a819,0x300821402e0600d41c0400b018,0x248500e81e44008815,0x108,0x400a4180490a2160300680f22044489018,0x380b41a03c08011,0x10600e8240520f,0x30080140400d,
0xa01c0580d,0x40c4240a015,0x10390841282c0600e,0x38082180400b819,0x190d,0x420a0180410c01e0450901442c0680f824,0x60100280801603888013,0x2b0b21e44088812,
0x300721203089038,0x601403487820,0x40c0480a,0x180500c0200510b01a43809018,0xc02405210a244728f820,0x490a,0x100300901402c88311,0x801c0400a01603086a11224c4c0a817]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4500 : grecords 20 4500 g4500 = true := by decide +kernel

def g4520 : List ℕ := [0x280601002b070104280588b919,0x1c0610d41ec4008815,0x32104240590c,0x10601083187a110260508a91a,0x180500c02085b14,0x8510b41a43907811,0x60a41804a0c01e04c0a91e,0x2506414,
0xc039082120300680e,0x20088280610e0220500c81d,0x841403a09,0x510b,0x30084150580c21e04009014,0x20100240500c01e04009814,0x18060104250700f,0x400a41c8480f02004409113,
0x100410c,0x140400c,0x500c02086515,0x140300a0160340a816,0xb01a03808311,0x10500c01c8480a2180340700f,0x1c8500b218c3409a17,0x60180380941403c09113,
0x40c0280901603408211,0xa01c0480a21803407a1c,0x701403086c11,0x501043087810,0x8200600e0240580c01a03807a10,0x8200521083106b0e,0x8a919,0x803808,
0x8180400c02405a0c41a43d08912,0xc0500c,0x41c0500b01c43c8801102444c8a015,0x140400b,0x320801202c06b13,0x3a0801402d0600e01e4418a015,0x40108310701843807810,0x41906a17]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4520 : grecords 20 4520 g4520 = true := by decide +kernel

def g4540 : List ℕ := [0x140480b21803508214,0x180600e02005e15,0xc8400c,0x200500e0210500b61844009816,0x3a0921683008011,0x10200601803407a1e,0x80310c41c03c88814,0x80180500c0288580c02404c0c019,
0x400c0410a016430078102220480981402e0600c91f,0x60104250510c21a43807811,0xc0330701a038082112240881392a,0x200a01c070112240548c01a,0x190600e82c06b0e,0x301a43887e1e,0x200e4280600e,0x41803a090184348700f,
0x80140400d,0x80150390921403808a120260500a8190360700f821,0x60208500f,0x64100240580d42004809d1d,0x830070100288590e,0x1202d0710f,0x320801c05016,0x380b41a03809914,
0x400e0210490b01a03c08a1b,0x100280721803c08011,0x520e8290600e,0x83008,0x10501242c06813,0x80180400a01c8510b01a438088170320681512d,0x5816,0x641c0410901683c0ba1b,
0x290620e0208490a,0x10520b,0x8310b4188340ab1d,0x1106d0e0288550b217,0x81c0400921442c87813,0x4150300901402c07210,0x84280580f0200440a016,0x420a41803809]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem check4540 : grecords 20 4540 g4540 = true := by decide +kernel

theorem gtotal : GBlock 1200 4560 :=
  (gchain (gchain (gchain (gchain (gchain (gchain (gchain (gblock check1200) (gblock check1220)) (gchain (gblock check1240) (gchain (gblock check1260) (gblock check1280)))) (gchain (gchain (gblock check1300) (gblock check1320)) (gchain (gblock check1340) (gchain (gblock check1360) (gblock check1380))))) (gchain (gchain (gchain (gblock check1400) (gblock check1420)) (gchain (gblock check1440) (gchain (gblock check1460) (gblock check1480)))) (gchain (gchain (gblock check1500) (gchain (gblock check1520) (gblock check1540))) (gchain (gblock check1560) (gchain (gblock check1580) (gblock check1600)))))) (gchain (gchain (gchain (gchain (gblock check1620) (gblock check1640)) (gchain (gblock check1660) (gchain (gblock check1680) (gblock check1700)))) (gchain (gchain (gblock check1720) (gblock check1740)) (gchain (gblock check1760) (gchain (gblock check1780) (gblock check1800))))) (gchain (gchain (gchain (gblock check1820) (gblock check1840)) (gchain (gblock check1860) (gchain (gblock check1880) (gblock check1900)))) (gchain (gchain (gblock check1920) (gchain (gblock check1940) (gblock check1960))) (gchain (gblock check1980) (gchain (gblock check2000) (gblock check2020))))))) (gchain (gchain (gchain (gchain (gchain (gblock check2040) (gblock check2060)) (gchain (gblock check2080) (gchain (gblock check2100) (gblock check2120)))) (gchain (gchain (gblock check2140) (gblock check2160)) (gchain (gblock check2180) (gchain (gblock check2200) (gblock check2220))))) (gchain (gchain (gchain (gblock check2240) (gblock check2260)) (gchain (gblock check2280) (gchain (gblock check2300) (gblock check2320)))) (gchain (gchain (gblock check2340) (gchain (gblock check2360) (gblock check2380))) (gchain (gblock check2400) (gchain (gblock check2420) (gblock check2440)))))) (gchain (gchain (gchain (gchain (gblock check2460) (gblock check2480)) (gchain (gblock check2500) (gchain (gblock check2520) (gblock check2540)))) (gchain (gchain (gblock check2560) (gblock check2580)) (gchain (gblock check2600) (gchain (gblock check2620) (gblock check2640))))) (gchain (gchain (gchain (gblock check2660) (gblock check2680)) (gchain (gblock check2700) (gchain (gblock check2720) (gblock check2740)))) (gchain (gchain (gblock check2760) (gchain (gblock check2780) (gblock check2800))) (gchain (gblock check2820) (gchain (gblock check2840) (gblock check2860)))))))) (gchain (gchain (gchain (gchain (gchain (gchain (gblock check2880) (gblock check2900)) (gchain (gblock check2920) (gchain (gblock check2940) (gblock check2960)))) (gchain (gchain (gblock check2980) (gblock check3000)) (gchain (gblock check3020) (gchain (gblock check3040) (gblock check3060))))) (gchain (gchain (gchain (gblock check3080) (gblock check3100)) (gchain (gblock check3120) (gchain (gblock check3140) (gblock check3160)))) (gchain (gchain (gblock check3180) (gchain (gblock check3200) (gblock check3220))) (gchain (gblock check3240) (gchain (gblock check3260) (gblock check3280)))))) (gchain (gchain (gchain (gchain (gblock check3300) (gblock check3320)) (gchain (gblock check3340) (gchain (gblock check3360) (gblock check3380)))) (gchain (gchain (gblock check3400) (gblock check3420)) (gchain (gblock check3440) (gchain (gblock check3460) (gblock check3480))))) (gchain (gchain (gchain (gblock check3500) (gblock check3520)) (gchain (gblock check3540) (gchain (gblock check3560) (gblock check3580)))) (gchain (gchain (gblock check3600) (gchain (gblock check3620) (gblock check3640))) (gchain (gblock check3660) (gchain (gblock check3680) (gblock check3700))))))) (gchain (gchain (gchain (gchain (gchain (gblock check3720) (gblock check3740)) (gchain (gblock check3760) (gchain (gblock check3780) (gblock check3800)))) (gchain (gchain (gblock check3820) (gblock check3840)) (gchain (gblock check3860) (gchain (gblock check3880) (gblock check3900))))) (gchain (gchain (gchain (gblock check3920) (gblock check3940)) (gchain (gblock check3960) (gchain (gblock check3980) (gblock check4000)))) (gchain (gchain (gblock check4020) (gchain (gblock check4040) (gblock check4060))) (gchain (gblock check4080) (gchain (gblock check4100) (gblock check4120)))))) (gchain (gchain (gchain (gchain (gblock check4140) (gblock check4160)) (gchain (gblock check4180) (gchain (gblock check4200) (gblock check4220)))) (gchain (gchain (gblock check4240) (gblock check4260)) (gchain (gblock check4280) (gchain (gblock check4300) (gblock check4320))))) (gchain (gchain (gchain (gblock check4340) (gblock check4360)) (gchain (gblock check4380) (gchain (gblock check4400) (gblock check4420)))) (gchain (gchain (gblock check4440) (gchain (gblock check4460) (gblock check4480))) (gchain (gblock check4500) (gchain (gblock check4520) (gblock check4540)))))))))

theorem allLower (b t : ℕ) (hb : 1200 ≤ b) (hk : b < 4560) (ht : t < 2) :
    Down b (Sun.ports t) :=
  uncontract b t ht (endgame hb (by omega) (gtotal b t hb hk ht))

end Sun.Large
end

theorem OMA.solution : type_of% @OMA.S_oeis_a322099.main :=
  Sun.consequence Sun.ports Sun.small Sun.upper Sun.Large.allLower
