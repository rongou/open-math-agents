import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-
# Red extension of the 110/99/133 case

Credit: @LuCheng-git (H1 search and certificate).
This finite case belongs to the known computation of W(2;3,15) = 218.
See Tanbir Ahmed, Some new van der Waerden numbers and some van der
Waerden-type numbers, Integers 9 (2009), Table 3 (attributed to Kouril).
https://math.colgate.edu/~integers/j6/j6.pdf
Assume that 217 can be coloured red without a red three-term progression.
The tree covers the two choices at each branching cell; propagation of the
red-three and blue-fifteen constraints yields a contradiction in every lane.

The lane propagation rules are due to Michael Siebert. Their soundness proof and the
first-red bridge below are taken from the H2 sibling contributed by
@minimumnz (upstream receipt 24053). The tree and root data here are for H1.
Between propagation stages the checker removes lanes with contradictory cells.
The packing invariant preserves a lane for every compatible colouring.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

def redPairs (d r : Nat) : Nat :=
  let d2 := 2*d
  let u := Nat.shiftRight r d
  let v := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land u v) (Nat.shiftLeft (Nat.land r v) d))
    (Nat.shiftLeft (Nat.land r u) d2)

def nextStep (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => redPairs d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)


lemma unmaskedR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  apply shR1_at hN hj hx hk hm
  exact bit_and.mpr ⟨h,(tile_bit g (low_lt_512 hN) hj (by omega : x < 512)).mpr (bit_low.mpr hx)⟩

lemma unmaskedL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  apply shL1_at hN hj hx hk hm
  exact bit_and.mpr ⟨h,(tile_bit g (low_lt_512 hN) hj (by omega : x < 512)).mpr (bit_low.mpr hx)⟩

lemma redPairs_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (redPairs d r) := by
  intro x hx h
  unfold redPairs at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := unmaskedR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := unmaskedR_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := unmaskedL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := unmaskedR_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := unmaskedL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := unmaskedR_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
lemma nextStep_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (nextStep (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => redPairs d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => redPairs_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

def roundsOf (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n+1, s => roundsOf M n (nextStep M s)
lemma roundsOf_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ n s, StateOk N g j c s →
      StateOk N g j c (roundsOf (tiles g (low N)) n s)
  | 0, _, hs => hs
  | k+1, _, hs => roundsOf_sound hN hj hn k _ (nextStep_sound hN hj hn hs)

structure Lanes where
  count : Nat
  reds : Nat
  blues : Nat

def joinLive (a b : Lanes) : Lanes :=
  let off := Nat.mul 512 a.count
  ⟨Nat.add a.count b.count, joinBits off a.reds b.reds, joinBits off a.blues b.blues⟩

-- Each set bit in keep marks the low bit of one 512-bit lane.
def packLive : Nat → Nat → Nat → Nat → Lanes
  | 0, keep, r, b => if keep = 0 then ⟨0,0,0⟩ else ⟨1,r,b⟩
  | g+1, keep, r, b =>
    if keep = 0 then ⟨0,0,0⟩ else
    if keep = tiles (g+1) 1 then ⟨Nat.shiftLeft 1 (g+1),r,b⟩ else
    let off := Nat.shiftLeft 512 g
    let mask := low off
    let a := packLive g (Nat.land keep mask) (Nat.land r mask) (Nat.land b mask)
    let d := packLive g (Nat.shiftRight keep off) (Nat.shiftRight r off) (Nat.shiftRight b off)
    joinLive a d

def liveStarts (g n : Nat) := Nat.land (tiles g 1) (low (Nat.mul 512 n))

def pruneLanes (N g active : Nat) (s : Nat × Nat) : Lanes :=
  let clash := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  let keep := Nat.land active (Nat.xor active (diffuse 9 clash))
  packLive g keep s.1 s.2

def tickAt (N g : Nat) (rounds : Nat) (fork : Bool) (p : Lanes) : Lanes :=
    let M := tiles g (low N)
    let s := (Nat.land p.reds M, Nat.land p.blues M)
    let active := liveStarts g p.count
    if fork then
      let off := Nat.shiftLeft 512 g
      let both := Nat.lor active (Nat.shiftLeft active off)
      pruneLanes N (g+1) both (roundsOf (tiles (g+1) (low N)) rounds (splitLanes g M s))
    else pruneLanes N g active (roundsOf M rounds s)

def tick (N : Nat) (rounds : Nat) (fork : Bool) (p : Lanes) : Lanes :=
  if p.count = 0 then p else
  let g := Nat.add ((Nat.sub p.count 1).log2) 1
  if p.count ≤ Nat.shiftLeft 1 g then tickAt N g rounds fork p else p

def ticks (N : Nat) : Nat → Lanes → Lanes
  | 0, p => p
  | n+1, p => ticks N n (tick N 1 false p)

def compactCheck (N h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (h+1) code s
  let p := tick N 4 false ⟨z.size,z.red,z.blue⟩
  let p := ticks N 1 (tick N 2 true p)
  let p := ticks N 1 (tick N 2 true p)
  let p := ticks N 7 (tick N 1 true p)
  p.count == 0

def HasLane (N : Nat) (c : Nat → Bool) (p : Lanes) : Prop :=
  ∃ j < p.count, Fact N c true j p.reds ∧ Fact N c false j p.blues

lemma joined_left {N c} (hN : N ≤ 218) {a : Lanes} (b : Lanes)
    (ha : HasLane N c a) : HasLane N c (joinLive a b) := by
  obtain ⟨j,hj,hr,hb⟩ := ha
  refine ⟨j, by dsimp [joinLive]; omega, ?_, ?_⟩
  · intro x hx h
    exact hr x hx ((join_lo (by omega : 512*j+x < 512*a.count)).mp h)
  · intro x hx h
    exact hb x hx ((join_lo (by omega : 512*j+x < 512*a.count)).mp h)

lemma joined_right {N c} (a : Lanes) {b : Lanes}
    (hb : HasLane N c b) : HasLane N c (joinLive a b) := by
  obtain ⟨j,hj,hr,hb⟩ := hb
  refine ⟨a.count+j, by dsimp [joinLive]; omega, ?_, ?_⟩
  · intro x hx h
    have off : 512*a.count ≤ 512*(a.count+j)+x := by omega
    have eqn : 512*(a.count+j)+x-512*a.count=512*j+x := by omega
    have h' := (join_hi off).mp h
    rw [eqn] at h'
    exact hr x hx h'
  · intro x hx h
    have off : 512*a.count ≤ 512*(a.count+j)+x := by omega
    have eqn : 512*(a.count+j)+x-512*a.count=512*j+x := by omega
    have h' := (join_hi off).mp h
    rw [eqn] at h'
    exact hb x hx h'

lemma after_shift {N c col j off mask} (h : Fact N c col (off+j) mask) :
    Fact N c col j (Nat.shiftRight mask (512*off)) := by
  intro x hx h'
  have hb := bit_down.mp h'
  apply h x hx
  change Bit mask (512*(off+j)+x)
  convert hb using 1 <;> omega

lemma packLive_cover {N c} (hN : N ≤ 218) : ∀ g keep r b j, j < 2^g →
    Bit keep (512*j) → Fact N c true j r → Fact N c false j b →
    HasLane N c (packLive g keep r b)
  | 0,keep,r,b,j,hj,hk,hr,hb => by
    have nz : keep ≠ 0 := by rintro rfl; simpa [Bit] using hk
    simp only [packLive, if_neg nz]
    exact ⟨j,by simpa using hj,hr,hb⟩
  | g+1,keep,r,b,j,hj,hk,hr,hb => by
    have nz : keep ≠ 0 := by rintro rfl; simpa [Bit] using hk
    simp only [packLive, if_neg nz]
    split
    · exact ⟨j,by simpa [Nat.shiftLeft_eq] using hj,hr,hb⟩
    · by_cases lo : j < 2^g
      · apply joined_left hN
        apply packLive_cover hN g _ _ _ j lo
        · exact bit_and.mpr ⟨hk,bit_low.mpr (by rw [tiles_shift_eq]; omega)⟩
        · exact fact_and_left hr
        · exact fact_and_left hb
      · let k := j-2^g
        have eqj : j=2^g+k := by dsimp [k];omega
        have hklt : k<2^g := by rw [Nat.pow_succ] at hj;omega
        apply joined_right
        rw [tiles_shift_eq]
        apply packLive_cover hN g _ _ _ k hklt
        · apply bit_down.mpr
          convert hk using 1 <;> omega
        · apply after_shift
          rwa [←eqj]
        · apply after_shift
          rwa [←eqj]

lemma prune_cover {N g active s c j} (hN : N ≤ 218) (hj : j<2^g)
    (ha : Bit active (512*j)) (hr : Fact N c true j s.1) (hb : Fact N c false j s.2) :
    HasLane N c (pruneLanes N g active s) := by
  apply packLive_cover hN g _ _ _ j hj _ hr hb
  let clash := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have hnc : ¬Bit (diffuse 9 clash) (512*j) := by
    intro h
    obtain ⟨x, hx, hh⟩ := (diffuse_bit 9 clash (512*j)).mp h
    obtain ⟨hboth, hm⟩ := bit_and.mp hh
    obtain ⟨hR,hB⟩ := bit_and.mp hboth
    have hxN := bit_low.mp ((tile_bit g (low_lt_512 hN) hj (by simpa using hx)).mp hm)
    exact Bool.noConfusion ((hr x hxN hR).symm.trans (hb x hxN hB))
  apply bit_and.mpr
  refine ⟨ha,?_⟩
  change (Nat.xor active (diffuse 9 clash)).testBit (512*j) = true
  have noBit : (diffuse 9 clash).testBit (512*j) = false := Bool.eq_false_iff.mpr hnc
  rw [testBit_xor', noBit]
  simpa [Bit] using ha

set_option maxHeartbeats 1000000 in
lemma tickAt_cover {N g c p} (hN : N ≤ 218) (hn : ¬Goal N c) (rounds : Nat) (fork : Bool)
    (bound : p.count ≤ 2^g) (hp : HasLane N c p) : HasLane N c (tickAt N g rounds fork p) := by
  obtain ⟨j,hj,hr,hb⟩ := hp
  have hjg : j<2^g := lt_of_lt_of_le hj bound
  let M := tiles g (low N)
  let s := (Nat.land p.reds M,Nat.land p.blues M)
  have hM : M < 2^(512*2^g) := tiles_bound g (low_lt_512 hN)
  have hs : StateOk N g j c s :=
    ⟨fact_and_left hr,fact_and_left hb,masked_and_M hN,masked_and_M hN,
     land_lt_of_lt hM,land_lt_of_lt hM⟩
  have ha : Bit (liveStarts g p.count) (512*j) := by
    apply bit_and.mpr
    exact ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0),bit_low.mpr (by change 512*j < 512*p.count; omega)⟩
  cases fork
  · have st := roundsOf_sound hN hjg hn rounds s hs
    exact prune_cover (s := roundsOf M rounds s) hN hjg ha st.1 st.2.1
  · obtain ⟨k,hk,hkg,hsk⟩ := splitLanes_sound hN hjg hs hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    have hkbit := active_step hk ha
    rw [← tiles_shift_eq] at hkbit
    have st := roundsOf_sound hN hkg hn rounds _ hsk
    exact prune_cover (s := roundsOf (tiles (g+1) (low N)) rounds (splitLanes g M s)) hN hkg hkbit st.1 st.2.1

lemma tick_cover {N c p} (hN : N ≤ 218) (hn : ¬Goal N c) (rounds : Nat) (fork : Bool)
    (hp : HasLane N c p) : HasLane N c (tick N rounds fork p) := by
  unfold tick
  split
  · exact hp
  · dsimp only
    split
    next h => exact tickAt_cover hN hn rounds fork (by simpa [Nat.shiftLeft_eq] using h) hp
    next => exact hp

lemma ticks_cover {N c} (hN : N ≤ 218) (hn : ¬Goal N c) : ∀ n p,
    HasLane N c p → HasLane N c (ticks N n p)
  | 0,_,hp => hp
  | n+1,_,hp => ticks_cover hN hn n _ (tick_cover hN hn 1 false hp)

lemma compact_sound {N h code s} (hN : N ≤ 218)
    (hc : compactCheck N h code s = true) : ClosedState N s := by
  intro c hn hr hb
  obtain ⟨_,j,hj,hR,hB⟩ := collect_cover hN (h+1) code s hr hb
  let z := collect (h+1) code s
  have hz : HasLane N c ⟨z.size,z.red,z.blue⟩ := ⟨j,hj,hR,hB⟩
  have a := tick_cover hN hn 4 false hz
  have b := ticks_cover hN hn 1 _ (tick_cover hN hn 2 true a)
  have d := ticks_cover hN hn 1 _ (tick_cover hN hn 2 true b)
  obtain ⟨k,hk,_,_⟩ := ticks_cover hN hn 7 _ (tick_cover hN hn 1 true d)
  unfold compactCheck at hc
  simp only [beq_iff_eq] at hc
  rw [hc] at hk
  omega

lemma k (h c : Nat) {s : Nat × Nat}
    (hk : compactCheck 218 h c s = true := by decide +kernel) : ClosedState 218 s :=
  compact_sound (by decide) hk

def rootR110 : Nat := 0x2000000000000000000002000004008000000000000000000000000
def rootB110 : Nat := 0x3000000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([99, 133] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
lemma subtree0 : ClosedState 218 (0x200000000000000008000200100400a000000000000000000000000, 0x3000000000000000000000000000) :=
(br 83
(br 53
(k 10 0x4091148b5448a3c434ea85072cdc4740895a14f2bd091888f5123194783c9a67551ae4395023948a9d50ac12329088d2057a206818b88d206521e490ae48ac25293aab498a869b9c2868c14f8d544490a2a88c1d222526f2073710a6788d244851fb4e561a5094a602a1)
(br 81
(k 10 0x14b48c7aa8a43521aac1c1023ab4d0d298674dcdc9a915aa89938498a6e869d4bda3881234f51d5292f55a4dd1911b0d72d6c84a524989311ae54cd0fa484c9cc3c932a399d7a4362343)
(br 60
(k 13 0x252a505ec1e428c8e51f4bd0eaa19495588a149a9295097a26abd88a3c5e8bd9a8bd8c93588901514e594b0490881d35da8897a11a40bd5112f4468de7794ab4a18409a2296b270c0cbd15d91d96620fb2b4c43b8b616d43019a8e51cb654d6325554528a4aeab5715b65126e5949554d62299)
(k 9 0xde508a1339ca8514228491339a6d5142444879cb294289122475568732628c96594a22674244990d88b9532cd))))
(br 77
(br 135
(k 9 0x19f7f0bd5d8b633d9c8f0992b44caf4ce15a4a57b674387921c466c64f47b8c40c87bf88897a5160667b3cac544b621d9e183354460737)
(br 149
(k 8 0x142752f6ce972ec9183a9dd2f630a89dd5759e46515519b8871d52f03)
(k 13 0x2d43a932b90ef466964b93128b0791d8ca591552d039bac69f232849025e89916c2da4687719070b6e313e81cdcd64c52107faf65a56642b925a992e69ba47090969fe792396b293a8ef1de5b11c96a073726e99a077f3fab4299be898b712d86d2dde2c72383aec10d4c9dee623e9621b1341d2e4d5032af4928c5eb3c71a26779192d0a596aaaa29459ad5c9ad2c91c0e6f01)))
(br 71
(br 81
(k 13 0x3ad6c435152b32dadc8c7a8e14a4d667825ab94a5ea4552d849d48494a50b3c6a224874a4cf68cdc56eaa28b0db1c1c2ee96252bd2959f430a112d4a5ca869d5a713)
(br 53
(k 11 0x4dcd31aa1a62291252a597b010434bd39cb49bd2e024dcd3729014343ba0286a244dcef092124497b1146522a51039ba7c2bb4d45c88c0e6e1d52917a948eb1341da6ad)
(br 67
(k 9 0xe510919d122f4938cad438d22878b524471af602a10cf29a2671a7c0eaef38ca61d54313294a22236824a4eaef1ea98b8ce6ad)
(br 60
(k 10 0x7539424d11608891d5721c6735ea7c6a9314a4ea5c8755d8bb1d43aa52695ea8445c7596a324c519769325ea221c64b1a65e9ce52ad)
(br 39
(k 7 0x7528472a329913e5dc1c3a83aa84e649d0c87b8c1d5a713)
(k 11 0x2266f0bb1d52e0eaad212a10ea9933838d6a99137689ea71a943aa2e26f0344532ad3f92c529428b97a1a2719fd32930995a942264da0eabd285221ca878eaa52850a0992260272922a50813a9325ea2ead3f84cad4a5176a14b94c2f4b94f8e543c7517a1da454a2f491568690eab91c25ec25420a1298ef3750ca1a02ad10f49c6449c1c87b8d3273))))))
(br 59
(k 11 0x95aecad264899123585aa24e34c8ad20248b8c94cdc2255a48a03132c6244853593739cad42871fa6a9be5e8671c65226f131ab2b1aa871aa4de22bd1761c657295082272d424798090395cdd32932aa80976132b9129679124a5093a976a1958992844ad42df89a5c21ae5449293a9761acbb838e11ca395125dc8c974de26a3)
(br 113
(k 11 0x22499072a526f429be879370fe3c91d0f4c83387f37122949bc3789f0f50a4c1325bc046f20323099214c1b3c3c5b86b608e737508bd0e711222990891d4b649ce6a126e6b56a1c1eb4d384de59ceb0a14c6ce739180eab92b4e649d9e1e515311cb1544456945ab9ce6e9f)
(k 10 0xa30752253f7322e4388951b4c43947370671bc894f837a252e1bd2617a2789137a8456a8c37a6e9f35c1c088b94ce8906f429125305ca14ea28475488a52dd126b518bd1be750e519d132926ea31769583ca12675e92b94a845b8a62392b9ba65260755c912a32564ac9135a844c911448ea50ab50eef))))))

set_option maxHeartbeats 0 in
lemma subtree1 : ClosedState 218 (0x200000000000000008000200000400a000010000000000000000000, 0x1003000000000000000000000000000) :=
(br 119
(br 132
(k 8 0x44ca6c7d312ba2b65b43226a68a147d25a3a92a1dcca6a4a9694756d578a893192498e54ad4a7328289386bb37)
(k 12 0x1315251146488c8c297498ca5248d4b88b945054946647332623061a2743993a44b062303122449263f8e5306527089307360a244990e2da763226e931362964a4955a7f1ae1bea5d64a572a2456a76232d0e1444345c32d2229daa813b03286b2e12b3110bda5cc42451e33c668e2b298c0c9f9ce56166479273556424da25658329504b689fd0d55acc45cb15))
(br 117
(br 89
(k 9 0x465011dd430ee39c7c24d0e214613b8e640480a32611cd152030347cdc394750eb013b8e54063297)
(k 10 0x1093942847980a32970b5729099b901445194ba4c25a973bc1c2b50e47cfe2ce870e69f91872a03454566ee3222509113c8538f8394e6394a71f69898a3288d9c26b6329c7c396de4043f9131111280a84e7439188094d192331f12d4559288a03074b8aea8b052ba64c242a2a4c24eee51094b43bb952e39697010ad509271540e6e8f))
(br 126
(br 113
(k 9 0x7295a4d9fc505ca772ae4064ea71264354388a3f870c14ae8247e6249e0250623230a723e6280a52405260ce2d951394e743888851265391e7349e930f)
(k 12 0xb316a8f125a4a9c1a67f53966d110f40622818a76ba6c48d1140d4e4386991150646a739840e46a73fcac8f8a2a5e93070c9404a8cae4635c5ac052e7710e498935984055a689a468a4d1e34485256809a2930e652e3e868971ce57115384bc254114952e3e89a57112a23ab44a58b54bc04eee51264450f14b33b5d3625ca08e58889780c4c94a628881ccb7a2dcd4b8090156c7c4bcaceedf))
(k 13 0x37ea2304935268a8d89ad454593859a1c7f1dc294b33497a35ce33b9cc21c224ce931dc5e926736bd2c21c731c67f3487f29cb61494d646e33b8555c6735ec9c2d4bd4785b1dd4e21c5e926732a23a9ddae971266b84bc4d1f4aca2ad4ad3bb7dcb0112659888a02971464999c4057a08e9388a3e7321a808a542622445098f96d4e3442df418fc244bc44505499191fa58754bc04eeff))))

set_option maxHeartbeats 0 in
lemma subtree2 : ClosedState 218 (0x200000000000000008000280000400a000000000000000000000000, 0x1003000000010000000000000000000) :=
(br 75
(k 10 0x25a8a922285764b602eb141649c21a602fd1121123aad5ae2247092d809d51e539cc5c8c950880ca4e144890ae475a85263d4a16b8fd192eb284f516a509fb01478f5539bc33480d1464a22809432d758226c6ada86421432948501385fa77)
(k 11 0x2324a4937e8a724e2a257157a94d4a65a48447af715242a29293869327b99bc2c6ef908e17ec8c45496a2a8f75cdc222eb3f4889cd5a1c250bf5ae1ac6f22a675192b35d2612b8abd54ed3))

set_option maxHeartbeats 0 in
lemma subtree3 : ClosedState 218 (0x200000000000000028000200000400a000000000000000000000000, 0x801003000000010000000000000000000) :=
(k 10 0xd6bd2930d1c3253fc8c8d65fd37012920c1a4a5f160e1a4c3c84a5a94a5ecef52429494151e32a596156440e92acd9c484909fece9b91bbc25d0f7f84bbad1e2528894b5ebfd4e4b5113fc4461e39926ed21e4989327c9739bd5ae2b4f504a4a7729af0f4b77d0c41450ca4e1778454a13051ef56984051e3bbd52f13)

set_option maxHeartbeats 0 in
lemma subtree4 : ClosedState 218 (0x200000000000010008000200000400a000000000000000000000000, 0x200000801003000000010000000000000000000) :=
(br 119
(br 165
(k 11 0x384bb0874ea5b5512daac0c949735d95a1829b1dc5093a56a1dae26cd10e14edccadaac840e6ad3054e23546304d14451e9296e484d1304ea2243a912a32750ee5)
(k 10 0xb3c8460a7e4145ee5b377585a9c2284ad14ec139dce421ae7316e6095a50decbd9c239cde135d0ad2dece385299685bc86aebb1214b6ce4b496b25474ae6e5146a95a354ad4ec84a39766495b2d25a2ed4747c241bd4e4794743b06e703))
(br 113
(k 10 0x11b1d672c8c5d56970a8a5d5457a8e17ec3c8d882cddd67e8f51a270bf61f5d1457e9014c5452027790a6e2b4c112624c9b2da148f1fa27d5a405113851e7387dbc17916e4790f75c9d9e02878a529cad25270bf43b8a2ab50e53c06e727)
(br 117
(br 89
(k 9 0x15a48942770c1809ca4710147d0c1dd92568778087521dcb1f0a18fac21cab97a8e58ca5c2961282a52297013963337)
(k 11 0x5094ac913a5a94b011094b69a8b90982ab4a68b982a52e5252255c2438b3c8d3725ce62533735d0c8c8a1296ad438ad4f9113945d93e5094ad123696909aeaa2a5c64a592d0e69187369c269a8b92343ab51e2028124c750754a51ea50bb4051e42a845351e23cd10a635a44a143ab4ef1f))
(br 122
(br 129
(k 6 0x1a2969830f182a0880cb456c254b3728aa8aaf2b)
(k 11 0x9fb946ba6f1b0c1baa8b0f212a28d7969094b5a626cad294734b66e19e9b08f5694ad708f21ef639ace1f6f21272896b05ae35e5619e70dec4a8d744c246bcb6e64b46ba631b9b867b4453b861f5d087878ee1cad350d1e3252b4251b43c5c982e5538649d529598c909d7ea5ae108787a3696b05ae972aa808b37290f0d147b96864b48894ee59b8a8a5ac925a7eb848da5a72b05af4b))
(br 114
(k 10 0x12990ae4c119ed11462d4448d2a524ebd478a71fc8f07f34912732ed275688c9128f17ac16bc0434501a68539131108956c057a0855994ec915a53b045988553b4451ae652ff)
(k 12 0xa72cc8f84e9d4378ce811fc878de34a154e40566d116f8f8a112eb329ee67720656c50a5ad7a582eca7348eed7192750d250c052e16ad70cea787a6c81a1e085bda9da72b16a2b642968ad848c10ad5c92b47d83097f88f29c8fab52b16a53946e124e47e4296b45a62b45155b0119260c941c3114358284a5b371c26494b609214b5a2485452030956c7c2ccb5295aa5150956859a635d5455760cae06ed))))))

set_option maxHeartbeats 0 in
lemma subtree5 : ClosedState 218 (0x200000000000000008000200000400a000000000040000000000000, 0x100200000801003000000010000000000000000000) :=
(br 148
(br 128
(k 8 0x59e5b4321228cdf2b65a7ed049ba2e4b61b4b11f8bace2b4c137e5745)
(br 122
(k 10 0x1d447a046f1413a837a8c8f409155eae423d0220475a888528e8228cb2aaaa768b94849417e9454dd558acaca1a96d710aa092a2148f0eafd5091f5189528c39a3d5a424fd4554ec9)
(k 11 0xb928435e1a9b0738fab472a1ee30e150a22aba8655d1f12e538eea1a2a832b2868f8e59bbacae94155e2a3252b22aad39472dce8a43543256ab9be7e15a2559272d05450a32b5be284a31bd77430ad8acde5a115aca8b2d0c1aca8ae5a5bbc29cd792a2628b678f8a0c54a0cb456d153f1cb4b7787ea5d0f95825e573f0a7729af4b1923acb61aff)))
(br 132
(br 160
(k 11 0x10e708ad82acc2b606aec7c708ad37d7a82cac8199a28ca12b6ba394ad8abbc77a573f0a10ea43ab456a8ddf130e57a850cdc82a5c43a0aad7591f203378183962aaecddde8f0ad8987ad7517a18a72b48b9c282a8656fd)
(br 162
(k 13 0x101244ad18227d0f5cbb4cf101ac9ab170e24e95a488f515b1f6085ce3f632b50f4ad430509b2b5224950f608c141542bd0b5479469697a50a0287a863be4a5ce3e3f656e1)
(k 12 0x818f5aecdd2b20a7a8d53b42b4a18aaf68e594b1cac3acef889734ddeb5d45c1bf2bb28ed596babda18959ea6f25d0f9fcc45ea0a75a0635451942e12c24debabda38ad3543aebabd1deaeb8687251822b5a2708a12b57a3267e4fc889da7091128ca1222ad5ed76872d)))
(br 92
(k 11 0x227154348aa1c455eb172f428d92879fa21477a8e2a10afd10a60d061a1fa9f26ca392b8481821d82a2c0e1a25656c0c26d1e4294656af62a385fb3122a9285da0471a7e5a4aea215b2d22af508f25d024d53efd678a723cad27ca31225693f2d5e82764b514b4a8ad45191f150d796a2aef2365462af50ad9aa2aa889b23c6b4ebf50f11)
(br 100
(k 11 0x7eaa3352da938fd89889cb5157ad042b606305ea23ca32b62a86cc444d1f4352ba287aad34b0ed488eb608ad4ed147591f81d451598c1447847a549759946e1071d160214efd22a5995a53bd68240c8a91546bd66317)
(k 12 0x569a5822b5227a8aea2af55e99f11087bd6a245682e10ef5e8b31de8926e9296d95af4829db31608cf1db311db41688cf35481bb5052f6023b5011faa293750cfd4065a7970da47a87a936569273950344c4517609310ef5693a39513114347a9fb170ef4de5acf6887292250cd4729fb17808a2a5b1f146ef3047a9faa290f3f64a3b4fd21ef5969e5c359)))))

set_option maxHeartbeats 0 in
lemma subtree6 : ClosedState 218 (0x200000000000000008000200000400a000000000000000000000000, 0x100200000801003000000010000040000000000000) :=
(br 186
(br 21
(br 83
(k 11 0xbd05ca348168a56fd23e5ebfc47d434091247d2240d114e870c650a2232b60bb44084ae7ec18c99247d2b5c84f9cb1f0de39b5d12f5182b986099c479ce1e1c260bd4dee3)
(br 107
(k 8 0x109464c1232e132410f2b7e8872328f76ae45289d10a9f295da8909d6099229512f5)
(k 11 0x16e5ca1c930bd6f9a6a32325b972464892e54614660c0c5c8c1395128cd2d3f1f14a4a91f59d432af7320a6f43d261921ca735cc8c428e17a9bd3ee311f9188fd2d0f498c14392b233672324ad731f4bacc8c9013d626444809a260d6472ae4b9844b952f090e5aba97198f9011094d63eeba19272322f60264c8c1c3194ac3dc68f)))
(br 112
(k 9 0xb929c5ca6c9512e3f88133a74778cd5397a26d6a0d69d29c9b5ca141129d2d6b24b53f50e32d506ba1d3a4b898c3d36262929d4429bd4e35ca726d3ec1286899092eddea3)
(br 94
(k 7 0x699092b4962298b0496a4a988ad226822a2ed14660d945694741a1c2471a266b86b8a94354495a274184a42b9)
(br 139
(k 6 0x3d54b064cc5eb4314b809196892d40c53a964bbd59341)
(k 14 0x2869ac044b6872154531172649312ed133f6134106aa749aab60220284a32d504f9acd744931434d74d8794fd5152d67110b347eb284bb58227c3cd6477c65096887a9df1114b40ddf350b588a3284bb572871673d63298aa24c47aa3f19a588f9213956e3950ab9a0c143d52da19199aa122aa87cfc7ad0caca334b689591de3be97110ad7ecd572cf)))))
(br 168
(k 12 0xed3450117b111da88b843fceb88941809c2891da889a24d5038089ac059e49419c6b4e9828970d6496a2a3f5034d4f51eacf2f6220cfacbf4eb9092343c970eaf5304a370ae4a08813559e22695a6f1526f255e8fd495c21fa56a8446926d115a913960b091ea2e4d17699e3d45cbb57a34459b060b19)
(br 159
(k 11 0x4c54108abd6829896f88d544b47295b15779153952d7184ad13abc1496b84de3d52e29c8ac452d91d84aa8de4ac5ebfd2e87da422aef29caaa2b2343e2238c70bbe5a5bc7794f1514f0f25deb59)
(br 180
(k 9 0x8acc5011cb111ca809fa8b9c21cb254deae3f4d73945ec04849cb37add04b997a4d4e588911909598789aa42751ae77af477b865b43)
(k 11 0x5543be8761282a3d64ad884bbd6d1de435c359a3dec4c68e48547b0921aa9552cac935ce51cb212c2adcb4b29767ec26820e335e424552170d1c8aa428b88d28dc341acdbcb6921aa88acd521b0896a42e1ac961242969fb6722a22e70d665a3fd59729133f6137325a8c8e54b63e899fa97a08849cb415666f57)))))

set_option maxHeartbeats 0 in
lemma subtree7 : ClosedState 218 (0x2000000000000000080003000004008400002000000000000000000, 0x3002000000000000000000000000) :=
(br 95
(k 11 0x77a0678a644c5324b93110f436f9e30f0f644903222f13ca7cd71034cc046f91e40d4626cef4cb24779e26a8f1658776f82c96a774c89d878d8d017f9ac659dd4691)
(br 155
(k 10 0xef3dc81a6c4dbad132d23043d4e711368779cc8cbdd32c90e6222ed3d4889cd1e545ef0f077c96c218b61a2a9226545a09575b55b59ea32b15224b69659aa609495448ad5e221ec5499c82a4a734cb5c81a5b01)
(br 135
(k 12 0x1335d4941de634d11eb5d242649b3d662a884d9eb31a6a936704cd9e9a1254da327aa0b67a4b5c5349b3d662536329284c9e34d1f282d259624a991ea82d25af5b1fe399674d82254b7329ab2c6478a7e9b538b9adf19479193d47adb5af4311159686355251da4b92554a64f1a891159505a482656db1a9c4c4f14c9dcb2d9e8b2b)
(br 105
(k 8 0x4c51924a8cb944fa8e142449ac8f72c7c398fe35cac1cd42548f64a5822a5322a51ed7)
(br 75
(k 12 0xa3256a116e6aa2260a246fc4c47d1972b2c5d839d851195919225be3952b3d850b94bb5188cb9450cac72a2532ef050b94e67589928dfe28c72a65de465963fe5637c3adca80a6626771198fa5607b77b952b9d83c946324e54cbbc1131f465cadf3988fb95011832b7fa9c534b9cc519283130a7436f844a7ca92847accd961d67caa5aa608d539450c1532d7)
(k 10 0x3fe57671ee7f8f737c9ba1a9c51d6398a32959315851150487a184dcc52b1ca43d0d32ef1824c9be265df130892549b1f4438bb4d9be26d32a17781e532ef28aa39ca80bfc52b7d4e3dcbb0e6e5478609418a9bea72a46094947a85af73))))))

set_option maxHeartbeats 0 in
lemma subtree8 : ClosedState 218 (0x2000000000000000080002000004008400002000000000000000000, 0x1000003002000000000000000000000000) :=
(br 92
(br 120
(k 10 0x1da771fc72a3cb19ec8ca42898699d4769749e3b63ea30971e4e543e2eb71ca244e543e663950f8b8ff53a14489d653c443de1e455222a32d22715465ca99)
(br 144
(k 9 0x928d339507a2925989aef920e6bbdc6ba3e192729ae5093f4b16329a5e0eeb)
(k 12 0x3e492c644c61e1db31236a8a6292932f948d14282a9125a0a45517c8d718a929da9154632122990eb48bb6232d1ea759ee1d67b9af411af61257519482a5ae1331348d846b933518c8ed1db3f34d1b10f3091b48a666254428dda4ca46231509991592c6499a4a3c9330e62da64e22868aa64c329b087ca6533496a24152525692ca51510b510757ca328aa4492a2a28a999498682e5)))
(br 137
(k 11 0x11914b1196bbc324c17ac548a98212f2d8892d80bac8aa024fe62a8877a090107d96aa2bb9489f2ec917c90127cbb2463228299a5b010f2914cbc41bea51f48f1f2a13c4529013c4fa992d8c93e4264c1a2ca496abaa8c652ee5)
(br 117
(k 12 0x40478a0288a52f5202909e2444f14c9dc989297889788bbc649522991113299c0512242973b8c17ab5c80a22224a99096307990a92a14ba6e4fc78cb51512f21ad88899280a849f4dcb7921446ce44529486c69715239542d335c1c48480a4288c1e969ba6c3e94798a023943fa449f69947125a2a5a4c62ac94066ee3)
(br 107
(br 144
(k 10 0x133152ed1053c9521c489428793e907465012a241ec71f20f054888c9e4889be9109fa5c1eda2447921662f909f69a1e41c85306daf7)
(k 11 0xc104cd4632948aeaa31915db6ca582f71ee232f7a8854bd5830f25244501202a50994947988a861e21f114a41ac79b6c6666e507ba9592508949c50154982133112a2f913301488809193e6a3638f901284c10654b90a25c889e5429945c77911264a17cb7edb2d0f73d5428c9523d5924c60b15))
(br 127
(br 128
(k 8 0x9fc649aa5a994a44fddb1b04cafdda3c4a93054f0f3948397f33)
(br 148
(k 8 0x609335d1e2f71318ca4a56d4e3c57e3c6570f23e778f13054ee5)
(k 11 0x12b083a662af10f117f5196872d864a20617eb58dd54576e6adc3e62f924a3c54e2663c54f493c872a5aa123e6585ad560e5f8b54da45f216a72a2af510f5a88537dcaa521e9996a6fa45120a7225caa54c45f8bf2d4ee4da4533111315498214e79788b537d2513e5a8f12ba3ba654a9fd8d223de561222654acb078a654a9b2fcb6a9e1f19)))
(br 122
(br 67
(k 9 0x88c3d0124411f0fa48b58cb04959193e61e80aa48cc548b8a95abc41e4fa1e51e44942e5)
(k 12 0x394c13c4729e2a5262888b58ca446091240552142e332c7b9e2729dc72a2a78a66ef309151f250a02e523228652f1142c13e85d21e8a9e280b2d2530477c456a1522630160c0cf70a38ca5288bc488c54444f950902449113cb954e731423e488ad52243d036090343c60aa294bdd523252911b1925264c462a40440923192a5e29b))
(br 152
(k 10 0x615f91b3bbe43b911508ef17f0f40d014cad432c8da1e8f1ddf277aa42fc69b2df3211c65f8ee1e5294654624480c7d32f10c190a2a3e5018d9058782ed6b1b455de304a911ef912233a66069b)
(k 12 0xa1489077285b5231b86941133519695d123450a9a0cb64af90997c8a15a90f236ef3dd521c5cb2911ba8843dda77a465a545cb19069c95f250d2b7b9cb212baa8850ad48926f5196925908990d6917692d778e341caea5aef72c4454a528c8ef252e346494c1c9e485194a5118f8912330f39532f1))))))))

set_option maxHeartbeats 0 in
lemma subtree9 : ClosedState 218 (0x2000000000000000080002000004018000002000000000000000000, 0x3002400000000000000000000000) :=
(br 139
(br 114
(k 8 0x5bb8c2c2b93792ea5c1c7aa1275a268f182a7)
(br 92
(k 9 0x3442447996c1c4e92e20eeb3f8e339adc848fd3c861494fd4ea3c3d4fd3e4759af2144921294e67ba144c53a1cdd67e873849ee99)
(br 70
(k 12 0x37ca29eab711547890bad6f2519a2462a28a8a9eab7849c428b317c9ea8c85fa0e9b2ce423acf58a9ee8521235c9b4acf541cabc4cbfa08f5425a229cbf47d0790bf4849fa7b937465d6c1)
(k 13 0xbf4acb9d05571ae5066e4253b35e86506575d0f5949732fe8235ceb90d5456d434dd0744c48676a494196b5df240d09152d7768a53351371852a3c53cadee44ca592f0722a84a933775da4455ea899214553315da18891ce930f6b93b13260d0e0650dee3d53b2767aa3f4125aaecddd77f))))
(br 148
(br 123
(k 11 0x52dcc848fa22a995c8a952d0c4ccac3890a6a872a5ab9424a94cbbc9d8a97ac1c5288aa65722a5ea2869966a9c0ef4ca933775acc60943848c118361539192e4b312a52aa5322a50d3d666d7)
(k 11 0x89d1442a22cd0d726cbf17f1f50dbefd28a4465a51499cec99c4dca8d8aea673b35e424942dce66d4cc5c9675cc5fdee762f6b9cecb939a6612ef21225dca254858a8b744853b946bc24e6f523e898ef1530738c54c4c6a98236a924caccde47c5ad6390c1c72c4c4cacd2e1a292a62b347e964b55d5266eeb))
(br 157
(br 76
(k 10 0x46c4e8c14dc56624c612ed1befd20633636465119686694b41445ca2332d2b3252324c5415fae76514a88a4a7384bbc20a8ca2b371726f718772326f59bac4c6e6456864c45ce830d45656f7)
(br 153
(k 12 0xa58c95d524c14854b2fe4a3de1ad7232929214652e1ac7b5fbbc2a5d672a2b07042a5ddf13)
(br 131
(k 7 0xeb3dca0bf421b4b928a9689db2d27ea5aa315)
(br 164
(k 9 0x30435e42fd236909fa6f2223ddaa23288bd5825cc7ad05faa72a2445ca908eb7eb44819d6548d59090d60bb47586bbb4eb9095b5cd4b275fa40cfd3ad8252dcb25)
(br 54
(k 11 0x3ac5994ef544e2a1facd86d04688cd7c90f46caeb05ea46e1a0a3769a26fa1475b562b3109d595ca344ed1d7418a91546cd73aea22a248bb4d196c64899ae688f553c44778b73b87d1cd1e3f47aa32c1538eb598a327d7f09)
(br 186
(br 21
(k 8 0x206899dc8f11548447c6ee6e31224e90327dea76afc5c876a3c7e9ee909dd52d711e2e4cd5192e28cd548847bd47eb34d75489135d82a7)
(k 12 0x96c649687592c248492d8cb442568ca1b596a9fa172b70b95397ea392c842a6ca8a8df345095b8bf1eaa751909455ab3124aaaa626b8a5a1909899095b898b8c4b5214257e53d0d13519134adfb412122fdbe275a2494f53f51553c444d87d1bdc65997e6b8752554ec1))
(k 10 0xf52dcb0c6d113f490a2a7e9821f26f3be5b251de565617bc24485417e965968f78ab44599525b8bf519314fd82ed14e51559556e61c6773bcd7378ef4b94555477d957edf)))))))
(br 130
(br 137
(k 8 0x2cb33109b2cfc92d5c12e5dd8612999016fd144fc68deeae4fc59b96ca425eb51)
(k 12 0x7ba642657ecd119515de17f458f85b9434595c244ce8a41ea2f511f496128c9074ce423dd0998ae4a29373bd2b1495cb8e62494c17a8a2bbc43cb72868b2b4de127313299921a28a5d250f4544c98303989037a89bd1481a653384a6c7ea2a3b4df909ea43d2145662242b9b192154612d71217783b9ea8ca5cad9bd661666f7194b5260e465254266eeb))
(k 10 0x1ee7e8f78ca22cd2a213ab976866c6dde465ef3117e8fa062332d17f25779ef09212779fa2330f7bb5c7791f41e964bbac778efb98fd3bd7e086afc776fbf4eb26684bbd2f13)))))

set_option maxHeartbeats 0 in
lemma subtree10 : ClosedState 218 (0x2000000000000000080002000004408000002000000000000000000, 0x3012400000000000000000000000) :=
(br 76
(br 128
(k 8 0x43c4c5497fc6d03226fd23289a62f11be78a0709)
(br 107
(k 9 0x54bdc7ecc47ba1e1ee4d97f317e96d2849196be4608c196c643ad2e53892aa26112e879dd5309)
(k 11 0x3e4f13ad131fa78a2b3114e59937092523de628c8ff077529373122a94c4de2544aecc4a18a798bdc8fa763abc6132b10545662096c7ea2ff05ad56373144df227e8fcc52d257157888fb2ca726c545f2bf1ee78cae12911f278829ccb9597ef10f73b8cb5fbe6622ba4ed7f31494788b3a8a632b849314244b57e5396665bfe330f)))
(br 130
(k 10 0x899ea84a742ee12d1053a66f58c86bbdceb9492b43ca6b5e12c11f244d4627f0953a441ae75b06523f521245f2a12264651f44e1244c9b98913206f51ef099592b15598bd61e22b313e52114e4dc2522a9)
(br 148
(k 10 0x131424fd26289bc42628fa1a0ef70b38fa26eb0a7848f1153097a854c5521779871a278a9454bd429e87097bcac7c9ee14f2b789374ae130f08fa870944dbf010a750850912f760933424546132b0ef9995184c547ba9d52d7)
(br 157
(br 135
(k 8 0x1112225761337242484f55494356e121dd553d45aafdf3312422a4b337cb57cc649083d54f59888ed3c6325955956e132b)
(k 12 0x3bc779ea2d4ee68c7c7ca230721288a42a70f91e27c92d0e424f93c4eebf1e216b2d544a8cc5f229c5f93644ad6235508f2d8849dd2e25a15c259dd22f90ae3ba2af15faec45662455e21e23bd52a5909153c5692f749888f1456325843d52278c444c6ba5a68a55d6356ea256e937d2aeb496361cf7b9d949bae67a945455e27bd66132b0f78a92d7c88aaa4c18c8fd4562226653a5d4b2fe42d7))
(br 166
(br 58
(k 9 0x52498b4521149988d790c043ae42f1090b5d13293314e925296aaa1e284914dcc5135abe423cb31ea68a9d821dc9b3453a26c5db4448891909a2789dd6b09)
(br 67
(k 11 0x3f43d4fda4b44a487baa5ae75c844aea29098268c648da0690921688899e5191fa896fc04404bb2d6324652d898bf87bc47fa267a8a112537dfea96b889ad4bf48be45f9766ba0235e1e44c5aafc989a22fd22bb35c98921a1c3c2464281c06ea0bf48aec54b5d01a490f44de309)
(k 10 0x2a47a8a998b441daa96b8a975c84142eb908f587bc47a8a13c8a144c040fb0f7f8f1899ae226bb758a894e92aa5eb1909b1cd764dc5cda25dc7d13489216b8eb3dd63152d71eebb92854cc4f14fc7bc861f09)))
(br 124
(k 7 0x13144c5f96650c3ca8a8a90c045095754b5c779966b8892747fad57e91)
(k 13 0xd754c8496a6290b4444e5a9092b8abc43c913010eb689156085ac5553190b5275a21c58230501449130ef2b1670f35d5232cd726e772fd23090c116aa11fa7f9d67ab44f11da6896b493c84ab06324545dbc4912026bb0475a26b54485ab44c1256525766ba245f96a9184c446093a305661763ab44915a90926289aec3ba44849158c8df90b5c478ee59c3d5248489bc4988d790a02df25648b454269)))))))

set_option maxHeartbeats 0 in
lemma subtree11 : ClosedState 218 (0x2000000000000000080002000004008080002000000000000000000, 0x3412400000000000000000000000) :=
(br 76
(k 12 0x7e8d126ccb8acc4779d71119a43572f11123b93709131778aecc4ab925506c6ef849fa1de5b34def2b20e4ae52788ef9d92b41c78a2222ab994bbc4bacdfe20f1116647c65d61a2789418cbbc77668770a1ca4aed05df2b11f1984b942da6e2cd2f012860eeff5983ba32733342b6a4aaa98be4eeff6588ca634337c2bb7fa192946515496b6ff4d88489b98bdc576522a309405da88bfe570f)
(br 130
(k 11 0x66b148a9fa899ea1e46d21c3c8da9b84b444ae1223d197a87ac6480ca495a1f094db04759133acf59492144cf57c93725c9f23e4baece526f0f15d9f8efa2a8ea487bd7563a0cae12a1047a7c4dd4941e8b017583bcf795a1c32e563b9ce1221c8788d849cdea1dc80acd9aa922a526129092112f091ead31de83bde56277492428ac1d173453329309728e34fa1eb9)
(br 139
(k 15 0x38d071fb5523e89a0ebb4ac68a3223e12e51ee25d7626e1e38cf580972728f126e8fa564dc24cd3ac4e942f5267131cab93a8cd23f091fa78a6d133acf546ca43d5c6838a11cab9398cb2cce343889314bb1be90c04ada6f0f4da26f918229244b048ca02a97a88ca42a9305d64dd1f4ae123c5154253125d2b43d72ed)
(br 148
(k 13 0x66b14f116ad130459a3e71902344c54cceab90f93c4ef4d91fa59073bd2ebb2120b58aa84d11a2a9425ea395097f868c5468c84a2a7eabc25de277431df7334def2b2e6166839d52e9bc044c519495969ba570f)
(br 157
(k 12 0xdf4247b9fa4fcfd84cac689e223e12bb232256a184b942258233485689723947ecae12751c6a1a3e838eb37cf1aa9432131f1a30716a68973553a94914259bac5a9a2f533468c25ca3acef5d9213f5151df09959330ee47ad4df87c4490859cfe122a5764dc59cae1eed)
(br 67
(k 11 0xef113091de89b7c759deb50f2608796f9a2849724dcd31be974486b26c879dc479e4509a309097899fe84a256a751425da0226cb3878a92e48934472bc46896a396134916ac5a6be42e4a98aa42848a95d93716697808959dc8f2ce1eed)
(k 13 0x1193f5213c4345ee7ecac759fa78aece51cb0923e839077f8e62d485334794da264251333576285093d4cd24ab9728cd37e024253356c809965991f434de1ef92423049d809093ad76424f52e61eed18278972396123447ab050921278ae5da75)))))))

set_option maxHeartbeats 0 in
lemma subtree12 : ClosedState 218 (0x2000000000000000080002000404008000002000000000000000000, 0x3412480000000000000000000000) :=
(br 76
(br 107
(k 7 0x2e43c90a22285599732d052d463280aa45c880a555309)
(br 128
(k 8 0x26d511371b14a8fbc447de24b5454fe3659d431534987bfc5489b5a92d5154b1bc9759baca4a9a8caa23aa1f09)
(k 10 0x789de71ae45ca6c2e6628ca221373147d1984a9c43515788a2a2ab92d6624c4eb21ab988d548c951989312a3118185554554662b98a9313fc465317bae5e2514576625868b3b2ba576927526e2bb5914b658cd46132b22223e32464f144572286599e3197f9492932b0aea944092eb5a8c66130f)))
(br 130
(k 10 0x14a48b444ae12c12322cd2b9082cd7648c6471a8b01759197a8bb43d2b84aa4465318a88fa8e12257094c582b9)
(br 139
(k 11 0x1af212424c56a910bb37d230914e37c8f2154a23c98a156af10d7909693d68a5361301096a154a245663ad76d12024560e6f8eb424bb35d0f21f0147aa4206b53c8a4cc5ea7583ac052b256a1a930f84b04788bb35d0f4792b43d82b9)
(br 157
(br 93
(k 9 0x5a92b41d4af11361dcb326df23bd2b84a444db444956677919455216ba0e95aa416abf3d86f47946b9)
(k 11 0x89424445124dad4718d18fa0e4daa44b8ef37ae498a4a8ca2247d19848c590a9c17298c55a278931495f22d486ae623551e284951424a8c55724560e3c452c25962d4b327f492a454606789594c62ab91670960cac2964212f2d45572454f91132154b5c60a225cd5b242a4d0e322aaa4c44a4b066e306570f))
(br 166
(br 92
(k 9 0x11925af7256f11d6848a96b90946d767892d3c61e8f23e718f14253e3bd435da1ea32564261ec1)
(k 11 0x48a62245eab5242242c54893b01059a3f21488915ac2446662759190f30d263215290946484a04895abc496a424e875a7491598eb5db448ca562448746e022ce1e4648fc84839458f9c7017590f122f9405216b8a8be428c8fa8c6443c05ea2868fb7ca384aa492834aa549809017589aa9254c05ea3c55d485499887543e12c1))
(k 11 0x2246b8ee59a441dd221969140512b510a598eb5db443c9114e946b92021f28cd44d13c501478e3518e33bca8889a1b5dbea91c62cca9808b92fc628fa9b2cc525ea84a3e1ec1))))))

set_option maxHeartbeats 0 in
lemma subtree13 : ClosedState 218 (0x2000000000000000080002000004008000002000000000000000000, 0x403412480000000000000000000000) :=
(br 124
(br 79
(br 130
(k 9 0xd1146819769110744d76a111e669ea84a26212c540536a91fa3f41bdfa51c8509628e5147093a889a8c4c642fd1528187184a3d3ab9)
(br 139
(k 10 0x23ebf26d1335c3c68a96a4210a54c85af071ea8497217275404e640cf742536899096ba3c96b7c3357e5d9211ae7acb50934c4dc3d52cb)
(br 58
(k 11 0xbf0cd4da26bb1574ce2644dcab50f14860e4cc90c950951ae429c81c94d15f8bf0b69b5d84d9c65fc9416c475391e35847345371120e71b956a2124ea0e7b13a8f0e337a8d733b)
(k 11 0x1034eafc84a26bb0a77f8a76692d484fd6ba26496124cd097aaa4898cd3d4ff44efe285cab51ee788d1293097e8a92747347883bfd131cd46b90b5a88d14e98a3c4fd486fe334c551862a9dca1ec5aaa278a3c688faa35c8912a44456a548910aa7d5cd4454891155728921e7e9e290a12c52e8bf1f44e90ad1087aa51e3dd0f484c542a9c92b7d1b3b))))
(br 76
(br 114
(k 8 0x73232a890747e826108fd04c2a12268fa32f123e71a0e25e26b50aec64c2428d74ee96b3)
(br 128
(k 10 0x5acc487cd489c141522457e53dcd378d97387a07451be1dc9b2cd5237c87aa5af2d)
(br 135
(k 10 0x84d45112daa28f7ae94516b55196399ef5d3b8851ccaaaa4948eab54d95121250e768891c184f63b8ea1dcf2b512226c7123cb19dcc2cb5fcc4446ba78848d465b19)
(k 15 0xff1fa78aa3312ba9695d92c24545fa84c4c10d4c63684b2cee12c5725a84c7c78a1247131b199418443388f6591962ff313c50944c8e2d63e5152d425032c89dc6e1a775f877538ff44d091fe81d5566910a9152d39692d5442b8ce3291e378eea97b8428655492f4123f314443c90a4bd45fad7))))
(br 130
(k 12 0x5dc2450b94909a24254248501548515095fb7d07489743d60235e3289854b7c8221f09628ef44e66296a2b960e7121e505ca41e426892211e839bc43536df54a144c432cbf5d9af3b908bb2bb4784c9443d523154941d42fd)
(br 139
(k 12 0xa0cb54523edf1528f1ca28b21395966fd844e9ca548cd25c732ec37aa59625ad7262bf6f92d28b213960e7126235d0790a1a262a0aa52124291ae89ba0f3b3d447d073d682d79691338d07a2a142eca0b5e5a262bb1be65b5e432517e83a1e0a996d0469a9644c85ae41dcafd)
(br 67
(k 11 0x7723c72b2c47a14fd1ca7e90a7d12288844c451e23dfa176612a4792450ab50f7142fd197216b903197215d8f740c34d965fc85232517650c2fda737879ca32d230912280b4425c77659c61de3e778896b8889411c4c2891122c8cb3ba457edf)
(k 11 0x2935d292fd21e78d54525fb09236555e27ec345d9ae878f1aacc46faea99a0e37de32d23f2125a90a668392daa8fd2965fc85ae1dc659666f2fd77252aa72878cb45a99a909e3552e883a74e525aaabc4e25452124289344f1428526bab6a245d9aea17e8fd4264b29))))))
(br 148
(k 10 0x145b195d9fbc478c244c9e2f71ee37e5a7e8fd4cc9937d52d71d6849334fcdf2149928de301256574b913659aa6624254288a024449926ca7292bf78c3c445014c899788a72cda22136110d4ad3247d474134572e5)
(br 76
(k 10 0xf123e47d227293187c2496a1301122152f76ba02574f187c644c5e247d2b84866d744adef51426322ccf139603411e235c7ba5a78a450f8c88fbc4e580cd43c6aa426566ba027294943478cacd743c44966a4b967616c899ae53a5cd32fca1c3e8e575551caaad0c83d2c8d92f51526ef11)
(k 11 0x21a72b44f14048da1e24aa9a88a93459a969e31923e489ca809315261f09149809e24c451bc5724c52547e12751fa435a243d2d7891b4b50f3c6321971947ce543d2b84844ad4b4a92a11cad11e2b91494c6ba96a4b0988cec7e9a22e4913463228cdf788a92d4d137e0228ccb1223f656809cb4184868c645a9be791a25aa245aae42fd2295a1e72c262287))))

set_option maxHeartbeats 0 in
lemma subtree14 : ClosedState 218 (0x2000000000000000080002000004088020000000000000000000000, 0x3002000002000000000000000000) :=
(br 135
(br 59
(k 12 0x2e4cd3d4689029d244991ee7c9114c842b4491284988a984a6496056a106184a64a60f2a12445be129921a1c849224687bcc43e69288c2532731ee3e4fd6887c9ef314c8ad264a4be6121cd4b7aa6c56df256deb3b)
(br 61
(k 8 0xf9123112067aa23251ea52623091114da1226dea08ef93d676d110949e5a3e676818b949d0988a6425499398990c97aceccea7)
(k 11 0x2baa2d9d5b4ec3e4a14466209950d6e124fd432de3e4d1aed25ea3e468bd67640496a922d622f9172848a36884ac4442a956af50f54b692928f95a93303b38d1424264a17cad4968ac94d42f79ba1c2b49b38c84949545925cbd6fe2032d16a4ca131113292c0c296125abd6ce4c52d4ec84c466e2443e5117aa144667681a654e73)))
(br 145
(k 12 0x95a021fabb406b2e112b70d145da5680cc495a02264a172c2453a8a24ac92ed01709033f4f79890139612731fa7b92d1dd31688f79290184a6c3b884933017297b77c4c89a62728d14247f1a2718a68f2127329e0327)
(br 155
(k 12 0x1113e43444cc45fa52612ad0a2c25de1514b496d24eee1133117eb252b1fa66a2653551525112d4889ce12e52ae728b53441ccee42a66a25151396945137318d8e55152d84c045266252612649ca564a4c2484d1656f7)
(k 11 0x4959222a992b4f5aa92527719729013949b21e8638480c9ca4cc472bd6b62b4f52ec485a25ac04e51cc545928da42345cb3b8fd2c9da627a909568f91f29921244df2a17288a9ee81a1e56d3))))

set_option maxHeartbeats 0 in
lemma subtree15 : ClosedState 218 (0x20000000000000000800020000040080a0000000000000000000000, 0x3082000002000000000000000000) :=
(br 76
(br 59
(k 8 0x262fd2771b49c2a2e5918aecac98a3292d6e1eff0e51ca4f9b83c8c242b24928618cb943095242c04deeb)
(k 12 0x12e0d24f4290112c4f3cb14879de47cef298f94ac889eee527984308693949e0c22792e6929a3c39475428fd2368aa1c2e5fb3b1f280c9dc62631546d09778ed658c914242b8d1914242c05d66f0eb48c77bdd0e4446293c3f50943985151ee75a1536670ef30823bfc72a2a84bbc4f3a83c95c395de404e54798440472c24f2753490f222e540475428ff3dd9673))
(br 139
(k 8 0x3dd0e39c3c75a1a6592e1c6a1399bc759a621275d252d9ba3e7f0e67b8eb52cf70c2735687387a028f)
(br 157
(k 13 0x1dca1304908a97e8fd69cac3d4fd3ab2409727652b9252c1728fd958f51154b5ea75649bc485521fad3958b9285ca52d93250de6989bbacab86daebbd928789b9dc4bae43bb25ca0e6d395c24295ca71b444252154921426562e4c123296b45114861e10aa311a42a6caaa54485deaaa5c96a3684a3d92ed)
(br 148
(k 12 0x4dc808f572a569722aa29ea898e3938285eac914254c05d66f15a809ca34e561dcf5073779eead43ca1a3ee51a67bcacda4ad8b091093ae6e424eb3792b698c91722e5eae5a58f787c947a9c61cad343dfe4adeed1)
(br 130
(k 12 0x4245c9f284d0468a8244d254ad73849b42e53a4653154868cc519505823250f12f472baa2cae12344c9131a3aa24ae8a4ae8309464daf51f25492b84b2ca2a1248545424e689c7c3b6422a4d1256b97e8b9a2868a02a97a8509cc97256a9848a92e498a0285284a59ddd749)
(br 166
(k 11 0x3d4fd1d693c85191caf91f254c041ef2b43e32395f3250b9728d58083bae477a84ea077a9542ad43c1d542e50a13992e54c0693091213f656212a572a0212142a94a126cead12425c89d292856092d47cf552552ed)
(br 67
(k 12 0x454f54247b9fb2b14268b9484ab490a32808a9286123d447bdda2a5182849a280b540eb3bceaa1848ff405a31112e50a1e5455a80be4425722930f405822026923290a028523296a1290a027754bb42e4f972a56808f53fc95bdc80be5a215da1aa239693110a172a034105095b4972be612212a91ef2b12f01212a2c3ddb83)
(k 9 0x1d6938ef89b247b9eab90ff5091e4db444ad8225a8abd4ff3ad9226288c5572ed2ba22296a435da19653d4cb446a244cfd142ad1eae54052ba0834622e54ae9309))))))))

set_option maxHeartbeats 0 in
lemma subtree16 : ClosedState 218 (0x2000000000000000080002000004008020010000000000000000000, 0x3082080002000000000000000000) :=
(br 61
(br 112
(k 11 0x1f32d22282c0c3393b151094b4ff3f62213479276d10671e4ea9b22ae3818fd21296c0cf73bb243c9ee2235d8d8b507313cf2752969d969111ddfa3e4bf93b5c1ddfa2a63609d969dccb938952d43ca3c939be07010ffae9111ddfa7ba2a575450ce95182873dc23bfc324faaca464f0e67f9159d9be072b)
(br 100
(k 8 0x849dc8da143066284c0c4ee362227596892a5b0384bbc516064ee368aa4ee31de10a3b9d5fee50e6184856b87743dfef7)
(br 118
(k 11 0x9109da889b609452b52b7b9018d868a229b8acc481a368a91b56903958f94451987cec4557e3e4d1465224555a9583b9a319878548e72d80bfc7b9118d9014465ad70ad6992d51465c566e5f8b5244ad131ae8a940ea2a2cad0f4054a26d191d439ab50f4051f09)
(k 10 0x9d1fa6121e32d03a895d35dfb3121e809cb451034d8e709206569ae728a787cec5fa22818d72b64a8692d40c8580c9c3b8790a98dafc6b9ee72b4cae0e6530c23b3787921484875879ca7b9cc8e31424632959a29d256689d49eff))))
(br 55
(br 101
(k 9 0x12d25709454e50b55161e8d8ff3865a728e52b612f9236404d79692b3fe2a4ad0123e12ed)
(br 129
(k 11 0xc927621f5d5542b64639d4662f90a75064f01086bf52d1c639c55924c5510ef454b60210130a1c8a9ce56e11921cd5a9588780c24438c92b50f1d92b2b4e6ff07764a02eb)
(k 12 0x10143c4ebe4848acc56564b5ae3e61e72cec4ac9e4b8e51cac52a443ce530a1c879ca6921893a1e431da9dc6dae4ec7ea0327718d712e548f230b243092f01395d677098bb468a328989dc3e62f969893a76a51dad713b988d73263239602ff8d8529724b518e5404879ae72a02a71d4e635cc918268b9473405d68510a3087d3852e518e6345d646cef0e6ff5388521e733ac7c8e13ae0327455c6a1)))
(br 67
(br 113
(k 8 0x127514fd3949d90f608f94068a073aacc62aed24e81a2a111526aefd1a703959453f602e1)
(br 98
(k 10 0x22242632ed3844b51588d545153b495fe7e8e17bcaca2a5a4b545849fa7cc044065a9d9013b8f988c3ce5)
(k 11 0x10314265a06f912b81b8488a1252c731158899c81c056a609030ad469a48c9a270a12809dd522d4a51158884f3491f4ae06651ee42503919dd221952b2b5014b91142484a236122a84c64445318189fcc5ee5153f262a2a96132b1198da12d721213f9d9de32426230f21e8da066091b43e8a196a584c04c2ed)))
(br 43
(br 57
(k 15 0x2849ed312d515313bcff81a4e8a9ca3dc95a03093954a3b4f72322868695bfcef9f87fa1298a8450a9d1f1ee777e8849caa10e37e9ca7b9dc3b93cef3cc8c70856c7dd647dfe779463bcf297)
(k 11 0x2448185fc0ca13ea6c3dc49dfe4dc6c2268fa45fe4da8c7f8964dc0e463f46b9d75b0e56b8e51e5d71fa58f93b47fc6c7f9aefd0e13b4a2a131f4ed521c2496129130bac244c97f884a62c91230175c0d7e77))
(k 0 0x0)))))

set_option maxHeartbeats 0 in
lemma subtree17 : ClosedState 218 (0x2000000000000000080002000004018020000000000000000000000, 0x3082080012000000000000000000) :=
(br 61
(br 157
(k 12 0xed1d414639bd4de1cc8e28ca9278ee8d182888671e4ea5da54309da68a445d8ea23e1223c916885da5446d2daaa1ea3768f530423c448d23d4e6d2427e87eb4490bb6a20eb2529ced6087e955575a253dce36444a5d0525345cb49)
(br 148
(k 8 0x1110958a95293bd421477152a5bd51a47885282f54a9b4888f57e9824c47ac9e823fda243c7fb964b49)
(br 130
(k 10 0x849cc98a6d2747c9386da888fd46961f68af5043ea2f54c545548731da9b35e427e9cb49)
(k 13 0x40cf73d50920643dea4448d246127322a7aa129b1fa213113d4e6d7282a4c9c1a2fd1ff15818d1424a788851953152b2a2a92a0bf5ea3b846d1aa5c44a5bd4770ca3a94a1cc611e51a304fb0315260d25362a4790e6f747852a2b031ee770ed3465a8c9193462af522a90a1311488455830324e23e2af50f284c452ae1))))
(br 55
(br 71
(k 7 0x28deb2712a4694a709cc1ce128dbbc5c8d2398952a692eb)
(br 66
(k 8 0x8ca4b3b141495d7292765c9d66bc1446676494d72e60a182eb294b994d948292a3b4bb0e5299d5467307d5092a1a47d4b8b95189528ce66d)
(k 13 0xe6f5949031ce2ed53043f8e6ad03994b3b386062828ca6236a933b4a4731fae17aa8c3f8f2404da1fe93c0c93bd58249d5a0e33994a70c0c949c2305023a8f2f551a5428482a52f56a919262a49caf560856d4e3c91af5518d722e829a43f9da735687fa8c94b5476ab4ee97)))
(k 15 0x95a3e518ee4dc8e122443f8ce9b688609fb231eb4b53965262a1a56779cc609f4a74b87d142752048d25c4a8915388d4d8ed1ea754bb040ff4d9c65f9497aa44ea1a292a84769a292bd5023d503212769cd1a0ea913ba8dc20ee5187f4dafc6084dbf4e59294f4b0f520475848ff53a5e521cc8f97e7f11f81a5e2e57)))

set_option maxHeartbeats 0 in
lemma subtree18 : ClosedState 218 (0x2000000000000000080002000004008020000000000000000000000, 0x3092080012000000000000000000) :=
(br 106
(br 67
(k 12 0xbb0de732b45da025692eb52124a84b58a28acb8b9e440e0309528770d240cf29b22234a5d6ae11fe4060606184c050f5286d1d67956b440611ce128d256220e7097a9010ed3aa029734876a5c1a4d69b42b04425da40e2a345317f92d3e509485ae10a8184f3b9bd76424fd3d4ff1495655184c0e564249da06bb1fec587aa4346b27c88ba5cd32b8ff22e305a23e56a7540692a1)
(br 55
(br 82
(k 8 0x25a90a12d1085909a2a91ae87a561cc85509a329143172066b87a9432740e0240c3ba7576e1)
(k 11 0x3d4eb12a4bb5c8192e5d9f43e5ae12b0913af93e9d440d3a5091349dea285ae75c147a9ae75c5c4b90314696a32f5206524ea5d835d25ae774e88cbd5034a90325ca945542e10f9508f230519183094a8f52b5467310f7a8e121ef59390989919424e11d5fe424bb7590f2ec20612ad39894a2ea9384a1305ae8d))
(k 13 0x4e8e61e52a3fc3b9c2bb2b4fe28c2ecd79d9093e4ea1ff23709dc56a027f123398849ccfe95206518a92030336881a74a93b8ad212752ecfe3b5091824739a6c42484bfe025da5d02484c1455090509cceb2b212709d6bb14e3b8e6d7090bb5520e691aa61268ab51a57)))
(br 82
(br 55
(br 98
(k 5 0x1091dc849528f0eefd25a9092b84952cb)
(br 164
(k 12 0x4b4b91054ed46a921e21572425422b4e5688a980851ae472b4480aa652ff1173089d3f456c24a8a8a969fb2915a21c6b4287921d971709d849fb0540887a752d15b0968884ab44ecff8d9ca8550be421254c04bb519012eca96583bb5c819423bcac8494254c05fae1)
(k 12 0x1211f33140482c65291013c8ed202728ea5dbe50a54b2c959ea3ba02fd07f1e494a421d682857cab4186023857610af910ab93a9a23e4a976a8c7a8ee40cf55192b3d435dc2772848d9cacb28cad469093d484b2c7ea8465aa52a57)))
(br 61
(br 112
(k 10 0x1014ac84901478b925709889348d892d264e818d74aeba4065a4052b7ebd44e8bb5484f23c47afcc23393723cbf222ff489dc4ad37819a6cb)
(br 130
(k 8 0x24693091ca5493a429f4408f2a72125c8a4949a8c25454ed52ed1ee7aa124ad0f39676d1)
(k 12 0x3e4958ee7ac244d9fed1136478ff42ae476846bb41adea3bad5f232c773b45f8613b9497abe6121ff011da2ed2b43dee43dfe77548308e7090c2b52566b9ca87bfc96a12ed5c87bcc496bd487c248191184a1eff68a1c1f64a8496a539252d50929dfe27490a1e4ad0f84a448da5a84a1eb917695a1ea97692d2b52b1ea4852d76c3c88b95a33b0ee7a9961847ea04d1a498a152bf1ca6bb4c68c3dff29)))
(br 67
(br 101
(k 8 0x103048c243a8ae30be60646c95c25ff230534892d485ae1db093dd03959cad3)
(br 66
(k 11 0x308d6b5345171a23dc689d4bb43d015add4a894145cb53465a2d636728611f4b545cd169d241d49e399012e4f91cad11fca634468b4cd6ff0f74b5a21ae9dc85015491b242a2bdc87b4c5254530ad5f2ed)
(k 11 0x569fc730f987a02849ca519fa6110916b1187909809ca42438e92f91f2524c584c452238440552ed1367ac24d15181cdf21ce1291206d1569342072b3e4ce345091fe7356a848496a3aca940454a030f0a6bf30923091769a30f5190916a849530f0299855284c04e51093a8533090962a451e0e7093b448b455a77)))
(k 9 0x202959ea26c26cce7f5087c9d47fa048d3b99613b489dc688f9346523e62e7f568384928132c384f23d5026711f919cc1db3b1d4e1489dd4657))))
(br 67
(k 13 0xb516a84a547c8f25c8b94b880a57030cef51dd522a484c44f54abf45f9ea8c9da1ea973a8524ea690eaf56b84a8958ac44549fa8abd47e8f30395b044a9092d4308eea9555222d44263e1be06a95d9032543786f819c6a980a3c3b52222ec1424cd4ab2c1dd723d41e58a53424ed3452240c775d8829eaa980a8c48c5aa131133911a48796b8a5d26020911e64a849d5463452b40596a1)
(k 12 0x81942a30f966a2acb12e3f8cb37b0488a0625d82658fe3b87695c7332eaa49d21455113da445199628c508eefd32cde40d1132c54a3e7b9dcf6bb07348439c5596609094547fbf4549113c86f60a13033dcf72b11565982274f6d7))))

set_option maxHeartbeats 0 in
lemma subtree19 : ClosedState 218 (0x2000000000000000080002000004008000200080000000000000000, 0x3002020002000000000000000000) :=
(br 59
(br 155
(k 11 0xf11cd6e5eb94505ca80c6c4b6ba346925ec3c8d8f5515caef0551e5124e9aa70c0ca2a766a93b3d57a43dc2f71ca56d472b5ee4060709)
(k 11 0x14a569bc7fa12426b7230ff56e961ca8095aff56e471f19a78a1256c6f4892d48545335093c55a132205112853a2e4a13aadc3aaf5caef2022767aadc50af5ca3844ecf572a02b7378f52e48191ba49314954954b8424f013c6ca3c5013d454a03313992570af61ee31016f8e57785ca1275080ade1a70a74bb378bb17ae54064713))
(br 71
(br 118
(k 9 0x40c81bbccb38c98a122f6868f94577c8c2f54942632465497aa062244d602a90bd4b553492922a5eb1971c3c489823d5522d8224b69f24596d3)
(k 12 0x1850a819ea659bc9f1763aaf440d019b8bd40ccb91875698b6464f537b847aa223d4bd608c55c87bd148fa0650bf4294bda0a232d1eae57c871d247bb15c3251ea274f152887a242c95a9d2edaa1e33149cf5678fd40cf5207012e488a0665aedc2d1196465c26a87bd1ce540480c0e6e27ca132c80b8489aceadb3c204ca80af646354bd2d73756e1e2f454c3ce51f272c4c72b2da709))
(br 77
(k 14 0x3d51526270a12bd1154b66aaebfc4854970935525eae3206424df24284bb55a212bb1be76ab52e206bb19e76ab6460ed96b7c304e196942464c51d57a26622ff28a7f8e198c0c6797a769c2f50bd708a49e281b86627ab8e1f6712d5ca124255aef1c284867b450956868a12f5212f1111525c27a9e2e315d5250a7a9425ebdc70c0e1e1e29921ad12af091a284c0e0337)
(br 101
(k 7 0x2b4bb11250b4c3789f395a767076ab52e3c5032b6b3945b1c26471f0e3494729f5095e9253444497a6ac255b37)
(k 12 0x78a24911325c8c55eb943a93a42490a13493c6864850909784d2444bc63ead22a202998da06455034f91528f1b40dc2264e62e4259ea7d1ca7e9eaa1698e107d285c2d12643d5033ebb61e2e4ad172f540ca1378a497a7a942d31c290a6a142e1a185cbd4e1a4c3c7a85eab4b6ef47c8f97a395422527097aa1d745ecd5e221e8dcc4f51051d542e1a4cdca6e3)))))

set_option maxHeartbeats 0 in
lemma subtree20 : ClosedState 218 (0x2000000000000000080002000004008000280000000000000000000, 0x3002020002080000000000000000) :=
(br 71
(k 12 0x1330e18c9098fbc442483bd60a3c507709096792c8a9fa17a7d789151c2fd928788bd7cb4e661f2c51e275152cf84c4c294b67aa061a244bb4f56588897af93c4f589a0f270f925833de2a51ada2193370a52db4cadc3e124647bc945db4481c24316aa1225cd0ccb5da1ef9324df3b1095688ab853b426327a9030c12a5ea7098b2519e81c266e247098f893c8c6f838549921e4a970c3dc673)
(br 101
(k 11 0x1d4668a1bb6127a907709090a98a8c53d50196a12e1898c51d4bb3d45d8ea62be67620678a2a6095a75315fe6f0a97081e5e2e10f24254a68be6764dc70a5e2641c76afe4e0fa29612bf03ca45e281a2a849bdfe6b)
(br 113
(k 11 0x43cbf19a2a4f17a99c789ac709ea6f0d178a06698f12657e27e3c5154ca4abf339031e2bf358e122a92bd4569930337cec55e6e2653f5f8d64b4f537c4c2e4ad37a1e73)
(k 11 0xb9384f505eb7ece974dc6893725e12212977f82244f4bbfe071f1fe3d4de4dc6f25ce61126086f56952f507ca44a91e4fabd35c1c3865a7aa3e2635b13af5938f13e6763d4f117af9898358849325be4af9a1cee061d45e9f4819bc264867b11f448e10ea6f2068abb44e8e144c2686172998996c204ce1494ca14de16cea530f92e4ea1d48abd511708e13e4f11e26f426764249123478a127d5e9adfebf))))

set_option maxHeartbeats 0 in
lemma subtree21 : ClosedState 218 (0x2000000000000000080002000004008080200000000000000000000, 0x3002020082080000000000000000) :=
(br 59
(k 10 0x4cb95237fc7c7290139647072121e288a46991cdca26d76ef1be9d8e5398b91e2a532486c9cde3c4d13249b1ce6ee3212788f5648aba1a9528499809769b8bb4064713)
(br 77
(k 9 0x13777c24212f56790944d077f89711dbec905b1429777a0ebb2864ba46839099bc04398f64ed312baf53fefe1a27b1ce6f0f)
(k 11 0xf53ec0411309679132e5be7fc7c4b8202814e8eaf5378689da3e8def512eff35c1c8499a89878a64b91a28cc24284eaf506b1d5723d542730fa4b84bae49929bfdca25c895dbbc25a6f808f11e2e50df0152860a027d7a868a14890c9239ec1d50a6f5c921172e50855c8c93d5426f09e37cdce6e3)))

set_option maxHeartbeats 0 in
lemma subtree22 : ClosedState 218 (0x2000000000000000080002000004088000200000000000000000000, 0x30020a0082080000000000000000) :=
(br 61
(k 10 0x2b4849091a281b855212f093455a6b089ad8fa21e32687034459a22481098d6e1e67113011f5ea1fa84c050f70a9c2a602276f95689ba0efd3e59226284ab622185097a878bd4325019bc257a9b)
(br 53
(k 12 0xe142484c0429d099b9a6911223e93626e12bd2121fa7bcc4f5425363d4f914e84cdcd348ab48a9ea46d217c85ea3ef93d509b18f5425ca09ba454ef93449bc255a1fb13384f523e2a66f0964a34649be47d134dc64a6e123d4e1424c9538455eaa737c4dce709569d4549072431f4ee963dcd12b4c99290112ee53bc4b8af1f1e2394ada4cde12a5)
(br 71
(k 11 0x28689aec405523c4789ca80c257a7d1a625a446495a15ad1424b69b0f13442daecfa2b4c94d8e1324569930939a348ca22788c9928729e25b688671f47126e8f9ce12a50963c448be4e1324e64c4f1384d34dca623e69a6e53246192bd9b9ce1275)
(k 13 0xea3ea9c6f83aa845d949809f6129b11177a0e71a3e38c408faa7259250812587d2da9e762eca934c455df238999c4949915b097783864a2f5034cc3d377183cbc4f715af541cef2227a8fd3d4f9969ef2537c2d9315ea64405313166f094d889244c90477a9314d84784871c0c85548f52b64dc257a810ce384f272864a02bd40d1f84a654e73))))

set_option maxHeartbeats 0 in
lemma subtree23 : ClosedState 218 (0x2000000000000000080002000004008000200002000000000000000, 0x30820a0082080000000000000000) :=
(br 94
(k 11 0x28af1849ac70972a741ce30ee839c6538a5244ed3d43c95a87bc5095fcec56c7089784bbcf55387d15c87a9dc67303e64a7aa035b5fa0e1ea80a5252afc238ee53c3dc72722a13e36202e122a548faf513253cc61e50d6714e928a54ccde067b87cc6c70cb4ad26347778a3bbe129b)
(br 112
(br 59
(k 8 0x4b5db5524e7fafc4dd525fc0471c3cbb2b69b8fd49d21839030f54b57f277189d10a2eaa536c9)
(k 12 0x7d14940e1eb93bc378c94066e1933b202f5839de6b09bc0cff64a0238c7fa227a8346634381d9c57549718d181cde1e9b0a51f512224754c87fc6cd31c61ac87d0dfe15d372d1da0d6c943dff3b4294338cbb2870f0b9769153f4f13bd3268d5501889553443a9c70f1da4552771b243b55268c05eabf1113d503878fd4260222b4338c1fa8aa134341dff1118254bd592a7))
(br 100
(k 11 0x15b25222676ff087cedfe50d036689dd6c88a07435c95b7aa9c5fa6e4eeb67710552883c15ea4a5055c8a1a3eb97f9072fca517e242df8fae6766b094a0b0166899207055293128a8a9ca994a44b51576cec989219da8b055c8a71da53ced29415eae31fa7c9fe5153b1db3120eff428e33b89dd0d378188d9fb4910935a62750fd4b69329415ea9b)
(k 12 0x10f4045fc24849cc4ece33ba4448a1e808c19890f406129b1363b8e3878773aae43fd073b90f4d8e5718891e284bfc84a425da1eed5f838e7638e4e4d9dc72bd4404d640536ff9486b1125ca6c1febf4488518572773a8ad8e543dc67704787a6c7ca22788ff488ff3b4e3878e323eff80afd3213bad9dc9dafc3bb8c819ea41cbf9da4e6b21e80a6e0aa5))))

set_option maxHeartbeats 0 in
lemma subtree24 : ClosedState 218 (0x2000000000000000080002000004008000200000000000000000000, 0x30820a0082082000000000000000) :=
(br 55
(br 100
(br 157
(k 11 0x14a7ca928690353d0c1eb5d39a922a47ac550353cdc4dcd62e4f9212ff09181bd686adafcada864b42a50a214a148c54d70704cd72569acbf7fc4c23c42afc912e5da10aa52e5f24fcf922b5d24aa0b948ca624c5da40d2d27eaec54e5a09b472d25eae3)
(k 12 0x1091eef520eff20e5254171c9c4c496bd5c61ef3128298bd51e732325fa0e49c93c0dc6990479ce6e2e4488e6f571a0e55cf589c1410acd719077b91341dfe28671a0f3f1fe29ce693953497aca45f91e2fc95083bfe926b11941dee8f42896a0e89bfcee38ca4c1d4222646531769a222b314654e3f6833f1c69ba875d08f398a77f8608c12465ae393d25ea38e06e1))
(br 76
(k 14 0x4ec43dee9dd6c509197f8f79da074344c3b87d1a3031dd2272bbc72a023b94307072a1e7321e80c9e921dce59d8455c2c181b8c3c40b7437fb865a3bcf1226ff1e2851f30348871c9c7f9c32d40e02bf115708899f5e260846cf14557e8cbfc8ac4c98a1a4264a8cd8c2631b7c87578a2b55488d114b19878f146c899ff2d30509809cacb)
(br 82
(br 157
(k 9 0xf13e47a8ee4259763113ab847d0d1332e12ad075315970f07541ce35cb9450d7e3dd96bb)
(k 13 0x1a2a917680c242fccb8492d5cbb43b90a65bfc7c8ad8484c5fe855c9d4428ee2157e40cf50ea62b2c3fd8a3a861549dd2238e1e3f41e65b27424a9808cb2fc899dd76e11c63c51e15301172751fead2ec39a4e2fdff491de4795b57429270e5406af131de8392d89bfcee404e57a8bb384a915ad115284bfd97292260e339a169244cd13845d9cb091767baa5963bd3738e0610135aa487c25eb05))
(k 15 0x2fc819ea304a965835aa54291196344f54654f0f2268c97ebb0568eacb4885f996a18a14b5df6370840d3f84a92911230524a8cb8496a4a754a5ea262aaa52f507ca46062b47538482c24f94a5eabf93840c81d0d22bf0fa4247538522cb049692e148bbdfe1eaa70ff4255acb15aef398bb1f478a124552d708f582a4626d5))))
(br 43
(br 76
(k 13 0xeaa70da404e23aafc3354e1f3130b6ff40d7e22a78a0650b84cd718509d5366721e64927098a330f40596ff0fd1d47ea5a84c057e404e591c4d4a3fd1311f7f8fd89b2471c3c38d027f92389b95722fc7fc7d0738c848f93c4e591c4d2224484b25012b646dc70f4d9dc202ff44a3221f19ad848dfec9404adc3d3625ce520250e330f65872c663e25e0e0e13c945728ed9fc3dc673)
(br 94
(br 77
(k 10 0x2850d1f27aa067b8f587c9440460a2af53c502a709748840552a54286491c64a023257e6b22a60a373140bb432464c3d1a0a18096b59d5b879cc5f9ad0225ca1aceadc3cea43cef09)
(k 11 0x2fd1312a529226710a3251a1fe6f94e855c88f9da972042b50176a154a38c23256bb52f1f1db071097fafd226b21e5c92517680a1eed37d4a0f13c8611e612a54a87fc7d0724ee344d22771c2206122b5197f840c26b61eb432323d6122b452c650a46c3c879ca80a5d9625a809ca978f8df101938adbb525709257a8df98c3dc673))
(br 82
(br 58
(k 9 0x38c3e59a72a12cb0cb47ce653089768ff84a6c20678afcb9768cb1a71f849ac789222e5092fcc247d136f91320e8fbfca677)
(br 112
(k 9 0x839366721e80a0e2130f65892c3dc6730f55f92542592426026b24624ae38789123292a624cd098099248bfd7e77)
(k 9 0x26c659094d9cc71a3e81844c05966b1e24050f8493123f0926c87c9dda20e89bc472a3f091da6fa13017f9dc358893986b152cb3c85fab45faece543cee1e268ab43b8f15faece543ca33b044afc44a6cce21ecb24a84a6ce33987299280c245fb44d61ff4b226425febf0f93fd9671c3cef29)))
(br 70
(k 8 0x3d4a717e8fa266b0f5659cc5d873568a13aa6c538d63d5094d8cd26c4d94e5fbd652c910f3987371891324d63250f2ed3607f96e86670d33fd22649ad4e26cff3f454bd4488f5649ad7ee1)
(br 58
(k 11 0x1cc5fb8424278cc52529df22b6129b20e71898a9c771226b7f8e3938ff40cf541ce339840e627aa9d094d8839c6730ee358e2b91fa71a6e5238c9b176771c613743819eaa71497fafdc2c9)
(k 11 0x3f4f71133b8a9359367194e5fbd447d132fcd62fd1f44cee15acb15b1f39898aecad1a240e13014d8cb14e2fcd62ab1f44cee911315d95a9b9db545d996898ff5397e1ac3b5c64d8bf35a1444e5a1da85494fda49dc9294ea11c7031a2555310e64dd0dda53bd592e1))))))
(k 0 0x0)))

set_option maxHeartbeats 0 in
lemma subtree25 : ClosedState 218 (0x2000000000000000080002000004208000000002000000000000000, 0x3002020202000000000000000000) :=
(br 79
(br 107
(k 9 0x17f112221e54a5ab84c11f29d12260b148c97a56a642428ac45da15a798493289)
(br 95
(k 8 0x13b085445fe3c488be64ec51965e90a424eb3fcaacee224364e891c27a9d65a5fe3d45a932ff3ac4ccee22132e11223c96af91827cbd41f5e25ac364e75)
(br 113
(k 8 0xfd3c478bd47896a23c8954b84888a97a8bd19e88a3dc2731ea445c2384f554a1c7ca2240cf1528b52951170cec548fa4c8a98f8ad2388adfce54451eeb)
(k 12 0x2da947e9e311708a91cb5b848a914dea872aabf99e88cec3c6123c5c221275314e6222f19d9d71f18a2cf254c51f848bd2a5c2275ea08954be4f59d847e5a264e18adfc56c45fe3b4e11db0d4c42a51e524a911309b3bd64e1122265a3eaf50ecb))))
(br 91
(k 12 0x75ab475b94548e70f11e3449d728eb49478bd44ecc478a3d5ae30f1345ca1f3371f22a5ea8f878a52ceff56b2c72868972fd0ed56c2521172e519ef1b188f9d8e57fc7c68882a757246511266f1173213455b07)
(br 75
(k 11 0x8f8f8a965884a947ca657e0dea507d3e64e75af49983a445cb9422affa08b91bc96a42ed1ca7ea654ad70ea23e788bf8ca229976884932eb212750a9264695fa6e2ab118f9aeed5e99ead)
(br 71
(br 86
(k 9 0x3c48c91f848bf88a642a5da12254bb46bbdce5848b92447378af42448184a22cf)
(k 12 0x38ce70f394445dad70bf2c8c29119e244d7708d733d729d24e4b40ea30d25c2b56b8f544416a75708b5424c252499889cc93a069d8787321c3f8e678af5ca27643be4524f926b8471a32838a627693be48fa33093c65abd1ea184298de9dc9df228f1178afd22a50614c882a1a929ea61225c218a49dda6b2257a41d19678f92767abb476a66892761ea9))
(k 10 0x1dad70995a8bd3c87c9ff113d52224293a45962e4d1172689ad0a78a940faed2261ea9)))))

set_option maxHeartbeats 0 in
lemma subtree26 : ClosedState 218 (0x2000000000000000080002000004208000000000000000000000000, 0x3002020202002000000000000000) :=
(br 57
(br 83
(br 79
(k 12 0x3d45492b60932e11aef912b3b58221484a055a1947d47ca135d094c92ce50f9ad931b995a56deb270f54091e4c95acf10248891679c24253238456a64f311)
(k 12 0x12243ce52249ea50ed3c8d71fa78cace527a6493996263277a8cb40cf511748be4e13c44790ab9528879caaa98a4ac7cc3e623f5ae850f9396128a9e2cb15a92a57034c9bc84a42879ca3d4f14881ae2284a44b9212ad3a87ab5488898bd61e72a1484ab50222a92a628547c7c8f31140d32cf))
(br 79
(k 10 0x132951f28896e4ca847889988ab47a8e52b6122a4ad67884c658a384f14243d5e270a12750e584b163e1daf13e44cc4437a22e171a3c568194f584a3cb521226622ad3a8a91094caf454be58ad7)
(br 75
(k 10 0x11f1f32c4cc1c45ced21276a3e3e3b59645c9983ab4294998391715a5b91f0911e998f8f51eab729596e50ed0bd788b776c245b94a54bd59683cac3057a142871bd32d7)
(br 71
(k 13 0x16acb1524cb8c424ed3154a548891c288c65322648c9eaa971c3c50844be4994254ae50f93d57a3d4e13e4ed5487697a5318a76c64894cb5c5aa124255238d32295ca1eb194c51112288c255acf2622663288899788ed3c537849092b484a842e4eb424c23ac56c24fe3aa65ca464f51123acde1eb71965b8489cacb41d4a41d0f132d7548e341d5a6f)
(k 8 0x1caa5264a1142cb13220e6b5084a5ea84a8498a66561e26b22e0d2cb84a841cb0965a655a7f)))))
(br 53
(br 83
(k 10 0x32cf51ea5293c245aa52c9c52b5c708a5122e16584b92242a943c5aa70a35ea0e54295aa50f9488912b454d55ead50d57ac1e4e19642a95ae6f0a1245ea24a912b52b10248bd4909eb07b18f52b43e52256c1e4ecf)
(br 75
(k 12 0x1095687fa841d4ff849daad5e8912b4e54ad4a5712b41d5a10ad741ccb529bc4ad7e2145eb05ae28596872263963e958225ea7ec255acf1e284847dda69212a13c48fae55a23eb923e83a85ca15758e12f53b656b7)
(br 71
(br 103
(k 6 0xa52b47c8f588a32910b9568a91d4a548c94204b71e2a57295b09)
(br 91
(k 8 0xa49e2f5424b9127529721a2f52e509439d6e5085528d1424d244d72ad)
(k 13 0x850d13c50aa51c25ca741a3497c87ac9d03849e22e53a3e5093c54216a84af4e11127ab5486a329bbb552910fd172b51724b5f2855285ebdc495c2f50bd8ca12ed21296be552d70b55eb9441c7ad247aa455224448ab5aa424f93c4a90d13853a1f2b5308f94252278870b5d52f5152cb1254895b031ca788969fb4941c4951924a45c22e4a9828b93e4f13aa154a6f)))
(k 11 0x345ff1f1d67fa847c9729d0f550972212f589cac9996a2268d1a515848ff68845d12a578861214f127572ad1aa24e81a459625b19164d11ea7eae4f142868a14d54e8c15488693a50996e510a4e94254cad6e87))))
(br 45
(br 71
(br 79
(k 10 0x384384c11cb095e9a454a94444795e8769eabd60952870ed2663221da2132878893b44cd71a2877c83caa4388f2b570a747083cb864e296760de3cb84a96ba9c153093494a2327aad5090f94cc4d0ecf)
(k 10 0x109464f54dc659c66f1524493a2a4f714a54a24448a57b9c29d9b87aaa4a571a1c1327f5287f1e5722643fc24d214984bd4f7678b9294dead07a93b2726eeb5b8ad1f478a959e29452884bc4f550b3c889421f26152a24889a250511285f29d43b947a8f91274b4fda4b854a2d444a841fb4930a94385da7caa50ed7))
(br 83
(k 8 0x2563c63ee12227088552cec7f0f54685c9350a196993e8d50fa40e629993870a7c56a94384fa3b4a598a66761823e5529f0b942a95ae6f)
(k 12 0x2642644cbc55aeb1ea7fb2c142e54ae6e344f1099689f43c5ca3aa85961fa429e2a504c9e485528c112d70a65530f13a42485222fd1a25ca13033c54a0b2ed54cac4e94ad75fa1c3a8a5448709f3130d2ff3f89d1d452a243c8eaa14384093242a7440869429327514a2962293a244e8ea3f4c12650d44a1d7e304a9254ad15256982891423051229a1dae9f)))
(k 9 0x132d70f93c50a489529f22614ef96ba5c4f92227dea708b70bd788bd7ca7e2627dfe7f0995b9421d4910a17cb9484a7c1d53e3956ef19b8424f93ea5dae13a910ea4ea7d7e87))))

set_option maxHeartbeats 0 in
lemma subtree27 : ClosedState 218 (0x2000000000000000080002000024008000020000000000000000000, 0x3202020202000000000000000000) :=
(br 135
(br 122
(k 11 0x152e1accb498d1481d4498a235d23298cfc92a02575358c88caf662576226d17a5691e5a87d0f33153bc46091e23e4a2a52d305da0cf3ccc54e2f56b49)
(k 11 0x11132480d1496a2294969545291fb2da48aed1d4d5244fe9a2d6baf18c92110a6088f54d2415252a3e92fd928a2aa44cad602e11822659e1234ca1d7a27cc9294df15260a644f99ea7132b515245d0ebd809032b2aaabb111252a4a543d245255d88b3dfb31))
(br 145
(k 11 0x2a2a0a22fd0edaac546597a88c848096e678f93b50139cb4aaa424868a788e151dfa26afd48603570fd3e6aa3bcfda38f1384cd80cfc70a62909572662217aed2930522a996489aa93574449f9de022bb454fd49293214b496a42266bb112424fd21b78c9ae898b2501549de8eeb17317b779889bd14292b2d7575adcc592262a933602243775168f1b)
(br 155
(k 10 0x7693b44da32d0cf56a024f84cc4501abbf44d6a25749d1da88cb6aa55d93150c94068a2b4c98a856a1cb796bac2f55aa3a0222a996483c5da4cab48bc050e2632513214f3b888c992d4492a232d4fc0c7ca2228488d55315684c4ce996495b222a4dae8e5144c96ba4cc6031b)
(k 12 0x16ae1909312943b49943af4989fa90898a3de26fadc7c94988a62cf569150c181a365706fcc642b76485ed55435042dc876f9dc67a9e02385314844556e10ab7304ae46d0345532c913b3588aca4f989887a18b721c7ab3e62ad2429fa865b90e344abb7c7ea64a767c070e5b))))

set_option maxHeartbeats 0 in
lemma subtree28 : ClosedState 218 (0x2000000000000000080002000024008000000000000000000000000, 0x3202020222000000000000000000) :=
(br 57
(br 79
(br 135
(k 10 0xbd15a5ca6311172df1723c55a2b499508ed26622575519898b37202509035c867973032f6627a9c24c4e188a9c324539db117a896a069fa924b234a4c45c28f)
(k 12 0x1ea5cc544c972fd18a3f57245cb556cb4628a0a92f55cb942b65a3cc0c708e1628f910a818d23cb854e3245a9e51e22a7cad47a9d6b7508793c43c9e2f53355a3c5211e52d3d4828f26f9154ca85726f2026483c9cab9a28a8bf5219884fd325ad9c88a3dd723))
(br 83
(k 12 0x3242b5124aa941c9de992568091c70870bf456a0327528df49d33231922557a50cfd0f2cb709270f331385330f088a5592609ca0993cc0ce5779236f84cae61e324e548c70c3d1e7b17210395b05c21545c8ad939e493b954a4550f182508c17ac9c3ca4e49d8303649bc19280b7c7b2b4334e13ca643c9ca8f2d8df202ad444669c27aa5488a4480a227087e9e6629987a6e54545203274fe46cf)
(br 71
(k 9 0xf22d65a60ab493b945a8b73254224ee5528809e2a53255a6f0c9405c2282e514976872d9e8301938e1222809caa52ceb7325d72311114254a22f55e8889e27b3b54a2a5921034cad412da4c949943aa5c30f)
(k 11 0xc276ab4788f172901448fd07ca24811e55af13950ea513735875c84fd454e58288aa5b371e24ae46df1e250602395f26f43a843c5723c5155693110172bae0a0ce3cab460877a28ad7ec0445572315d693b950e99))))
(br 53
(br 79
(k 10 0x54913788e12af138a8b92a47d0fa5acee07371ea37c5c8f52e522f1b188f2b456cee0616b3b40c5aa85d66f0fa10154bd4b981a763f4244877c9923f5730314a465ea5cbc6c622a27622ed206b7a76b1c945ead5d6bf)
(br 71
(k 11 0x15a692943954ab71e245cd172a1c3ac809929d5b83c6023e4f17288dbe478c6522b55288ab255a6f10e10ebd489924e8913255a2b43ae328892740df29124e3788510f031225a9174ec9ca9a4c0492a36c908956bc54abf)
(k 11 0x3aa0a9d0829bd3ab90c937bac13a42c14dea51e2175727a85cb94ad202569be4e1be261bc24abd4a68737759fc1750d548d1524f15085cbbd3a2a47f528789965b15260912eb22f1b9b87ca84959e2a529278886b954a524f1569fc869012b5129d37848b7ce10df48ab49d12242a062b5e27e8852a4919693a49d032a5178da957e87)))
(br 61
(br 79
(k 12 0x1033d4b98293208f96ad4b9709bc7093144447b84da4c519445324645c99e5ecc5e30f1e2bf19a2b66e2f61e244a9132795f91123c909fa265e2bfb18f1384992a53781a1cb3af2b7872dbcde0df7c8e17e9e2909bc78afec617253a233781cec145b7aaf1f1323448f672228f919454b45ea5a9da6b154844cc457eeb)
(br 83
(br 147
(k 11 0x484fa70c94a3cc45e99e529c24c93b01192948c13e5014c901709bc2f4a5568bd294e1809013e4f564afc7099253498a02bda3c8ca48793049d988bda39311315c9253f5c349262f5ad8909c32529aa3cc6c70f)
(k 8 0x1475140fa47bd4b75709bb25eb1b19a1e3115c8c933dea3f44cc3c33bc5c217a81ae47888f818993c61ee11bd8c72a564ac86b3d37ab8a51bd21b18cf1926f2feabcde061723e94a86b944357e526e69bb26373b))
(br 71
(k 12 0xf529449d4ae514aad1222455a6f2367081528780a9480b844cb245e93117b0152d1e4e16b6775c8c04cc9e02b50f993a4448bc54a22a96a36e13e4708cb2f53276c048d8f54ec8dd25d6c954854bac4edda7cc9d153c55abf0f1445015e9922a4f1054d25da92c9d4a152bd325ea3c503274266baa494981ad43d6ba8191b2244c9da9da4aa5c30f)
(k 12 0x5d48af44c88fcacfa1e5dae107976ab43e4fd3c6c62d82f4f580aa4404f94ca44862a47ca465a3e432a6478bb43c50196891406a29db7cf219a405523e50d4890142a647ca02df8da945c9ea658ee3e8df2d47d078a03295a8faf54a8c911cc51927d1527cbd49b8de448792388741646b94e880a1a72bc47ca82989e24c53b8888780bf4292aebc5d69d83cbc50f2d1a2809531b0de91c9d4ab7))))
(k 9 0x993864e5b0e1b1a766f16e7f1c2528f55ba3cab86fb1a7c485273c57e296360f24e9caa5101939eab714a5bab4b687))))

set_option maxHeartbeats 0 in
lemma subtree29 : ClosedState 218 (0x2000000000000000080002000004028000000000000000000000000, 0x23202020202000000000000000000) :=
(br 57
(br 91
(k 9 0x2644725c95afe3b91947c3c4651e5152d4860e6f08e2627a8a9266130f3951e43dff4312e4661f33)
(br 67
(k 7 0x2945da3c528a12951e6f1ae72cdc379be2f4a50ad7c9092b5dad7b187aad47aa949391184ab60697)
(br 55
(k 12 0xbb7b9211c3033dc31523093954a4a5092524254af7149849e28395a384c27939532a70aa8f2a7285c23d5091e5aa41cad3d44a8f2ed3954a97070aa51a2a476c2454b8532224f521ef73954a8f)
(br 61
(k 10 0x10130447ad47b8f225c4b9e612ad091404bb54b842073743d3613244c242d88e7f539371521cb013c66a29e230f4787c932849fc84b7c2e9da88a3ca1952569e52ebd21e1330f09980b7d4e0ed95c24f9133014b891424f73951ea5)
(k 14 0x254a52042b4e552a242da642943cb852a084af5e270a55021c2a544909286e54cc3d4e0612355a5d9aef74cc52a1280c0c7aa02789f246a223e5013c51199a06464f5152ff0f742686f95285293254cb50970c3d3614359e0287ccc3c94a3d61e3d50995c0d2e57)))))
(br 129
(br 67
(br 93
(k 7 0x345093dc9889f23ebd84bc45289b23c774eb84b3a4a4968650c4950952d9e622b484a963ef9)
(k 13 0xa5058df2a55f8a54b8a53da444257a425aa509110f5a08bfa1891a2a930952cac3e532508753e4f50f226549849ea25c61244797cafd4a24296be498a645089952c257b0111f2627aa13375e85b1224e9826b5fa7c2a2a4a87094c62226280d9e4e4684ccc4ee25d234dc774d8bd3e47aa6284cdc7747cf61a252d247f9eaf90a580c24d6ad))
(br 79
(k 10 0x8fb348f94595a870923e43c7f1be56e13d48ba1222309448a748c2b4f3373f823cea53c3c548f23865a4c58284cdcf69b2124c5c214b4917f31495da26292aa549425eb2717e2a4fe4d8f107956a6454b84f623e892a453dcc6f0f93a8915eafcd6ff)
(br 61
(k 10 0xff26c1d5014dad44c5094dab4809a27c91140456937093fc7f8794dbe532136f9344a982a948487f3aa1e8094a14e47c3c3fa4501548a90ee93a9576e10971128f8488f2a4a770925224ad1314955250612f5938a91f2f51e2549f33102ec950147c2536bd)
(k 9 0x1c23fd3240480b84a5358fe3d4a5101b3967295eb274b81d4bb5e85fc05327f11a52932774d95c2952e3d462a945488f5294ee10ee4794e99b18529adfe6f))))
(br 145
(br 127
(k 8 0x29c8aa4e9f11b2367749ca68724e788a5438ad29cf914ea54c843cf149ec6a7709ec3b9e28aa1e2ba8ad6e369b)
(k 12 0x8988793a12bd16e49d1326c875e9c2f115d4cd2d0bb29dc321455ae29c2f6229f23ca528695acebb8484fc050715d84cc423dae5290e56d7359d3f4993bb42dc2659a84a7ec68992142490a127b15d87a668f25a849094b6c699a7dae1053864296a136343c5be0e35d09b3ccd1b4d890a5a84aec6ba3f6346d0ef9))
(br 137
(k 10 0x1caf503ea5c9b14256976875e84ae82a3a22bd4f96ef12aaa29337289721c5495a9f84be42b6523c65a1ae56a1c5f8a92f4992da7e2aff)
(k 13 0x4346f4860e479074f8cd5b89f086d8e0e9743e76484a4c0427d7a5696f5543c5694a0fa6b4fafe4e3841e5da7ca7dae244ad404572dc3d93ebf047bdcf61c2a52f4b73bc3d3603da6c93a7d7e2df270f18685bb343e6aa4fb8643634bc1c13270a0e6f4bb5ca733)))))

set_option maxHeartbeats 0 in
lemma subtree30 : ClosedState 218 (0x2000000000000000080002000004008200000000000000000000000, 0x23222020202000000000000000000) :=
(br 137
(br 75
(k 11 0x2d422f2d425c26499efd41c37a3c45d094cd9e2c2a8913095eab43ad1e1a4509bddeb7)
(k 12 0x142cf3bc77896cfd9e9b23c214ad0f152952df3b8eb3c53647a1c47a7c33c5490a568bd6f9013e4f15ba1cee3f4f123278919709f2b50e175c947097a7c98a78c251e212bd4b48f11e1f4ae60d6e7733d37230e14b54a103094cc6acb53b4d8276a578b5452936e14388f4fafc1dea59694225ad74393e21ab73b84f8fd3c5aa5b8ef64cb477cec999e23f4e5426e656a851e6f))
(br 129
(br 77
(k 8 0x1f2a512b70a2ec90f9529176497a850e12464bc26564ed7ed50bf338385172dd0d1e9f2ce21a970e198c3c889096aafc3e4d55f8e187a3e8616784b549196787b865687)
(k 11 0x21c6ac353120a2e5093c49289f98be50e24b09a6dcc1aa5696d0e384b9a1ceb4794e3549f5fc7c3f8de4b86f568f625c6f47bbc4b843cf73b538d52e43792ee10f6384df3b3ac2f61270898b861e3449d2b4de874789d9d69f08f7c9096aa1c379d63e4d54390d7f4313e2e4568f7094b8d519a494ed5c8ad23ed5848fd3546a8f6a51aaa9709dd0e17284a5ca710e4fafe772b))
(br 145
(br 149
(k 8 0x54b7c47e12ad0df439ccbf04fbdce6a721219e777ba6c908e12f549848e12f5eed7)
(k 13 0x2027c9ed7a70a9a4650123280d048ca0349ab8f946484a4331a3b5c3b4d50bd848e1425da7ca6daf6724ea292d444a497b451eed74dc1c5054d848e111e53bc68a425af1f0c9384a127f1159dd63ad7e10ebd444cf4d888a1dae0ed32443c45d63de6224a98aa4a1709772eef784a3c70a9c538de485094b4f77084255a875eb5ce743))
(br 153
(k 9 0x9b11eeb09d284ee5f87b142b716e50af52f070d51aae137b5c3b8e142870cb4b1a8a856499e23c9b25c775b96d25d7aef0a53265a5b99e9d850d5a2b5423251eef35cde37ca723c7cb5e1e73)
(br 161
(br 57
(k 11 0x16e4fbdd673bc4091a43b5c4293e27cf6a71193c51175a122a4ad3d8b93ad3e444b9232a9222ad43a3c569ae2853b538fd394b9a3256cec5495b2d16e64a851e6f19e5bace1bc7b17a3e676df538a4b85191c26a96e46593314792d44496b54204ed4461298af5af0f)
(k 10 0x5b97e8f1ec9702630f47bdd3e0611a47584a3d6e67a6c2dcfe2dd073d8e12a48c9e288add1e1fc7b5f87097a7b17ab74b8972fc5fa3cdeeb02161e1fae14ba94de1fae110f478f94baf4f6d7))
(k 8 0xa71dc4251f1f35c4789b5bbbc5b8a721dae14f73838ef1ae53bf4508d77c972e514ef18fd2c286e66b8ad2dc64a3dde6f))))))

set_option maxHeartbeats 0 in
lemma subtree31 : ClosedState 218 (0x2000000000000000080002200004008000020000000000000000000, 0x23222220202000000000000000000) :=
(br 79
(br 155
(k 11 0x1012d22b499aecc4f11257c9c24ade2f70f1172fd53931769311c298c553292d445a6027885a9729970cb44b4a0c55c2494b4aba7ea9cc598b0498876d452d7095116a92dbca8d5e77112d2ae8c923511b79695743862a91dbe8e444a523eaf09)
(k 16 0x1311213e64a18a5399c609ae636303c9fa484c14251124258e6284be64a3061a80a9c8b9da3b49944a3cb62b49913279222709f280d2c8e242888473da9c455117092d7c911405da8f878431257ca123b6423b6624c622671824c8872b284a62998891e5b111479826b5fd0c8785cd5e461da78c3d2355c8e16a84a4a5bbf84c5094c98343084972ed78d8d7f2b))
(br 67
(br 128
(k 8 0x17b3111187d0c988a13bcac848ad2644cbe54a6a8fd23c9928a5956996ad5c20b596b84f54c496c257b37)
(k 12 0xd508fa4b847ca12bd0b5429beb90ed224b1bbd231e2455c284cdd522a4994257a1a288889789434c612a55f8f11096a8794254970ad4bd2e4eb2b11123c3f96a3bcac5ebbcb63b5113bd2e3c4993446aad478a1298bde6e14b3709950cae46ad0b51d468a427ca229d1e290a228952890bc5111f3311e28f5e92d0b53acc498a223aa3caca9a266a23b68a2d4ef2b22a56460d265a16ac15452d88cddc30f))
(br 61
(br 94
(k 9 0x4729c789324c4f58da5b372227a8b978cac4c63696bbc19c4f9b86713e462b46492d84c452e13e1ea521226572888ea122408d3092655a80a1e8f)
(br 100
(k 14 0x52662ad0c11a2fd13a7754885274793b5335c8c153b8425dde9997f5bd67a4cec92a1a2b4c198925998a8a42ad24afda4c141de5555d51515708e73743c1cd4f23988fa2e4ad23832aa61a99)
(k 11 0x2e45c96a2d522212434a8c45c3371525a97323958b51525ab84f98089ba47311224c5093c91c0d3093ca3d5a50c7d16a53b841d4f28f87a644c9a25c86725e5611ee12660206b3c9d50504b3ca655a264e114e3acc470a0a4c9f427a3e1ea5)))
(k 12 0x202649321314cb250fb38e13549912f47182304fd708c117efd8b84742495262bf4cb2424aa5325fa609330f10fbf8e12a29988c0686354bd26426647471823a9255e9111830d4c5094cb25de2f470992fd2765e8d1548755a870a9612d50ed3c5015490f48cbf338bf48e127ba665657))))

set_option maxHeartbeats 0 in
lemma subtree32 : ClosedState 218 (0x2000000000000000080022000004008000020000000000000000000, 0x200023222220202000000000000000000) :=
(br 153
(k 11 0x1e27cab54704252d77a1a7cadcd637ceec914a5e96f01111212bda38a964a0219d3ebf)
(br 117
(k 10 0x88d1d0112356b544b5c2949328bb244899225d5a4d602bd1a288a12465093c5111322852384af55a2124b66abd80a1c575174b8266ba789de46b717a264ea2f45ec46469f)
(k 12 0x544a2bc47aa77150ef2d0ad7eb3c4795a5b97e446473f0b777d5c404c91dd2e5fb7c5e93225ad515abd2662a2b5e22f499ab8c919315202f10a6131285e2534ca7dfe0ad8abd4a893e56bf50115948d5a4c9014c5fa344998acfd9e0ea0ea44a1af15295a1de028727c80b3dbe5b)))

set_option maxHeartbeats 0 in
lemma subtree33 : ClosedState 218 (0x2000000000000000082002000004008000020000000000000000000, 0x20200023222220202000000000000000000) :=
(br 57
(k 11 0x1f2b71de5baf4529322dc610f95ba644ad6f09508f11848a9e29911f095ea3426487b8496a12c92b875266ef5b87ba652d1d6bd4fae4568f11aea9405096a85a9ae80b54fd7092d1df3f3f46bc24879aef74c96e7717a4c8992f5f2555011325eb5dd652d3f77c442032d4459a41c7ec9480aa43ca9dc23f4f798a12cf)
(br 33
(br 59
(k 12 0x13ab72222dcf28c9f235d2b24532b50478f6a52f475a656a324992f4cf568eb242ef5b984759ee83dbc1ec87262995a90f5b8a14c55af10e12946b9ee992b8a538470a0ac918abd3d84b532d72b50e404b1cc495c259ea9)
(k 13 0x769f270b5c839decf1323850e4f8576629941480be56e27475984849c3153341d5a284932f14690910795aa498a42ef3c59ea105f99c6b93cf60d77ca1278a64c1438913bc61213152124cbc51a1e30967af44fd217584c56a849327cb5c8ca621336fa1bac8da7eefae8eb2b2ef8a8f93ad9a43c95d8de311))
(br 41
(br 103
(k 5 0x4452d05b95bdc53a66b1bc4ad9114c6c6ef)
(k 12 0x384f1a49f2a51314056a529f299099414f95ba84404f13846bbe5093d87c9e284a650ebd1ae132b529480a4aa970aae10d555c2ef41cd7969424b1573a87cc84f12b50f5287eb85052659243486bbd07968529324f9927f508ef0da424ea8f155759e23dd3e7f212875eae42d50921299aea2a58d337c93f27f6f35dd611e3aeaa98d2c96a42505e3634fddf11))
(br 59
(k 8 0x4b5212b44c642c91ee2a6365dd6f1435775cdca5a5a7b8f74b6c7070f14267eab9ee142f728284bc6c72b1223ca124e8c21114c8d570d756a384bd10996a644b5094ca1d52d7)
(k 12 0x4788e184c910a348c2e12f47e3252d1c3110d730af49e7b061708615e89d18434499679de85284960db1121460875428dcae222152615eb5c9e870ad52942404ad5e8e1214a12583c50a56a945692295a6476a12215c282932c92127888ebd5c8c94c4264bda192577bae221df331e28091b98a6509679fc2d499324ad778ae9eeb7ab5019b94e6b8ef16a54b5c80b3d1e5b)))))

set_option maxHeartbeats 0 in
lemma subtree34 : ClosedState 218 (0x2000000000000000080002000004008000020000000000000000000, 0x2020200023222220202000000000000000000) :=
(br 153
(br 135
(k 10 0x22296a4b49b5ade5545a55db5adf49bf873b3b5c3dd5a304ad2186f90d114f96e2dd1e1c32d3d44944b6ff5d70c447097af70ad7ab3cf61c31915a5bc04528f14057a4f91e67bd42656d7f8f567c44e743)
(br 95
(k 12 0x911d41a4b93aa023bd92850d52f52280886bbd927f08552842b24ea4c99c428ced70ea2948d7aa220a93c4fa672ced75e90c5c883a4a889debd4885ecd521808384755ccb477af4bf8cd21572f50f5a1a1b110f266870a12bd1c2f55490d927b1e228a84c54f15e86b1d5ea1e2489ec4c9d479888f522aff1221e2ff42c44a69f)
(k 11 0x1871423fd3b8688ab85193e5216b878d25218090125af145521aac1c565f245529485d6455fe4a5157a8ff3d59228b69446025bd776bd0c759fe324bd3fccf7a87b2f4b7446020e6c915c648e6b70b7324ad949558abfe0e485631e250ab446c305c29dc86922771b277218695758e32c9779ae97)))
(br 57
(br 177
(k 11 0x569af4b12d6fa5c5a94e7b8b96fc3c768ea3c4991e28f7b85ca22a787a7cb388ca6290c3c848bd8ca429f7b823bde568384cb24ad12d485094b9d5deb71fa86a4a7a8f7484f11fa78cec265257c9e32d1e31115a4d5175c8b72e5e2f5a1921424425332577896c5c88c860ecf)
(br 103
(k 9 0x1113e49f22af51ea4b5217cab47e8fd7ab244d53f78a42969bf010fd98a4a4c57a3865a15d4c9bef13e6763c4a7496222b4808c998adc5cc95eb0f)
(br 91
(k 7 0x27cf70794bbfc96acedf17f7f85c9424c91dee3c47ccc51f0f)
(br 79
(k 11 0x31515424569725ebdc70992608f2478eb3dd323b475468f73f4c1264df23d724fceb8896c709fa7c9fe768bd4683aa3cdf5c8a8a123ca9e230f)
(k 13 0xd77bb0e5b15a64911808bd1325e9848d6bd2c424a77fa5c9f8425fea5325fa1eea93e440c24b917284c44c91fea51da3b6128d568fd3e42d90a509091852a469555449588bfc7895256972f74cc3c1927097aeb3de6e3fcc94045397ad7a58751ea9d9093ab24e12f52e1da56a6496a12bd0a96494a14f114cbfc5494a5ebde1e7b)))))
(br 103
(k 6 0x970bd3dc3c11ca71e2878792f63)
(br 136
(k 12 0x132fd4852d292576e65f92f09084af4993d8bd3849943c3c2647ca1e1e4bd8c1924f932bf7e9e2574d72fc9784a7e16e495093c50e21d325b8793f192fd3c4266a30fa5bfc574872dd1e264424995ea44d71c25e93557532c95f92d4252eeb)
(br 92
(k 9 0x1db2d10f2b50e079568ea8f5b82861f4b0998a99a5b4fbdc648ea264df4f837e5ac943e96ff242264bd56849642bd4892d17b351c25ec8592eb)
(br 48
(k 9 0x7b9d6991fa7f9194852575a94c9192424751e29932480992f95ba845499215b0f3c46493f94bf509528891e31942480ca4f93256ef50f6454eb3dcf110e294f7094c8f71ed5a405154844cbc44bc256ebd)
(br 180
(k 11 0x43cff192eb1c24f9922949927d6a424f10994a62a849e3651ee78dcd6ea110a669be3b43aa94488ead50cd7ca64aeb856a3855237ccd3fceb5bcb48aa42849097c8e143c5b9330920295a1ef17f88aa84f11e29138487bfc7ca12948f93850947b5dee4a476a1321495d6bd)
(k 9 0x5e96f0f2c7730755b8994f96c16d21b787c9c2871327b879172128cd7535486c6d71153c485264b6ff0f1a888aa644ca4b0913270c66ba9fa42eb))))))))

set_option maxHeartbeats 0 in
lemma subtree35 : ClosedState 218 (0x2000000000000000080002000004008000000000000000000000000, 0x23222220222000000000000000000) :=
(br 57
(br 71
(k 12 0x6f202778a16ba5c35d012b532405c21526f6492d132e55756e27cb7a584a9ca2a4f26f2dd2f4313e3b55a50ce180c0c59dde1925bd5e6e13252c04e527cad8f880a23610e58fa23190ea438a116f114cab68723)
(k 13 0xe512144686ad41c294bd2660217b43569ca1e488ab490a223c84855a7584b248890944532e577890ace484f259e5ac92deb3c0470a4288919455114844ccb592808b5265cb438384450943b5484a222b4f6bd1aa28533336ba5c8c8b53b55a2b4a18386b12f4348dae9f))
(br 129
(k 6 0xbd56a5c709327709d3d59256bbc4044cab66e8f)
(br 145
(k 10 0x2a4a523c9f11e4fb5cb3bbc5baae5ecdc5491e4fc7c7795716ebd9b8488f284a94992deb1aa458d32648a970a3e3e531ae384a522284af49f5f91f2de29c451f43)
(k 12 0x49d1135a7c0a958cd69f5f82f6425be929729c1c6495a31f4b4783b97a535bbbc14ac91ea5e8cd88a7d7e2a488a9476a64e12524c87aaa4996488893242499569fcc55e891405c29702fe131f44532153296491170a3c378c92f52e0e594bd4bd0b94e91311778f512f1147adca743))))

set_option maxHeartbeats 0 in
lemma subtree36 : ClosedState 218 (0x2000000000000000000802000004008000200080000000000000000, 0x80000000003000000000000000000000000000) :=
(br 59
(br 85
(k 8 0x3c5090c37ea3614a894e86ad8d5b84c045ed637daec4e9097889d6889d509211f6fd3c4249e236c2512ad)
(br 93
(k 8 0x43c30ca52d8a2bc64713247031252470959b9c7c921549477885d54db1c05093c68afb)
(br 86
(k 9 0x6fbe5111be1fa88bc5f6a5122465528490978b547e99a849e2819d49d054c068a0f2732264243c5b48e12425e2ed)
(br 114
(k 9 0x25299414b311b37d72a513a1f4d1102df5c84ebe542424932029d4cadc408c54c8fb4dc931e284b14f248c7350af43a912c3)
(br 135
(k 12 0x152a525a80a32788a184af43aadc1e55284922ed20278932688df344ed5c8e7232b7668a12e4f17a8c53b4758497446c911ed4a3c4916a8e728a78a12ed5c89da8adf3ec7b5ba2444942535255483c58a59a9476ae4769f6bd17a5298a913c8b73548c8ca9913f4dc6fd6d45c1a943c942bd3b46a93b4fdda52a46127318760cb356e1323)
(k 12 0x1f290a84819dab911250c2484bc46fa06779e27a947768bd354c39b90958dce0a984b7e464850951c39913637da4430dbe61cb69ba4637cfd7387918a84a64a9212424eaa13449d1aa52a25f701))))))
(br 89
(k 17 0x394789caa539c2a59e3e50f39dc62230f7ac94244c1468ca5092e102888816a96e3d54a50c3c9711a5091952b9ce61cea565850b3c52a0b1991c2439dc612384ab4809e272a943e64a9112272a859ed121288911405213c55b1c74518a53528755b8d12a4a16abec93a2698a3239c84b9493a1273c3dc6990a2b061e7893f90880aa5218d85ccc4ff3d65a0c29719455d5b4b95b879cccb48e12ed)
(br 71
(br 120
(k 9 0x3042a491295aad10533c9ca4c5458791391b7ca18cf9b865d5d1150e47092762e66a50e46ed17a28a896a9dafb)
(br 98
(k 5 0x3e4ed1f276c24e31da6fa1319)
(br 54
(k 8 0xbd2023ed22ad09156b443e8d56890f40d862930f76b043ec80bb5eaa91f66197a464f576ae42a45ea345e9949e12256994609528d3989f13ec12e4408ba6aab4b709)
(k 11 0x3040ca815697af91831925a4e982205fa72ae41d57240d825ec248188d84aa4489a254834602e726e87be4ed3ee4e494d13b4fb5c860bbce53f4fb618a19cce31de81cdd230e6444ed50456d664ee70a5689c6fb17a2f47eb9e0a494fd528fb6a8d576aa61349))))
(br 101
(k 12 0x78cdc84b0449dce2129155976d119a7f899296131920240d213c5221d4731b462a7c52c061213e809cae71019390184bb5822127da94d539d76891fa7c89d6884b54549dcf013c496a7666be5be3e494bf4a2bc49dc844a60278c9df61e28199c2ee922b9e279176449cc4051278942609d44e8ea3e4d5449b4889f2828f95287ca0a4919cea7184893c84f1071a0a8aa18df2ac979dc25daad)
(br 113
(k 11 0x15a509cc4c99e76c3c284e697206132bd0712127da3bb61e5aca29a23e9db637392c284b194b453b4e6fb28e7d84ba6ee517b0f27cfa294ed27c911dac12dd1239cb72f54210a2dbe4549be68854d253784b3c7aa26bd1f254a127892e9f5694c3954a76876bd476c9c939ea3d52776a245c9326894376a7e1e4b8789f4993442b59e5ba243e64a2e53268a7e6e245371224fcec298b94f91144d1df65f)
(br 41
(k 11 0x72cdc7e9e24cbfc54912df1ca628f1156911824899a3c5ea3b499296130f182e544854be5211123ac247f8972a613491093abc55aef13a13aa17a81e5e27513e9d568286124053aab14524265878a2ac64ea0602b70b65088180a2290a122834b51d3778ab47ea4a6aaa512fb)
(k 10 0x90a1e3b55a3c5eb4307cb0c4ba46df5683c68a729822b2ac779be4c9fe1e3452ad4a5b44c4c508a9286423f5e23f436b56024862213a4894a89284a6a22ed68896ae4445729f1ca7e9e23f4f188a25eafb)))))))

set_option maxHeartbeats 0 in
lemma subtree37 : ClosedState 218 (0x200000000000000000080200000400a000200000000000000000000, 0x80000000003000000000080000000000000000) :=
(br 59
(br 163
(k 13 0x1f691aed013b4669ca891ca5dadc9b9a25c922a51f269a6e931ca9092584852c04a13270a46ccd24644c25213f55a7510172a1290af414b44bfdca222e526f09778939faa71ca51612897da648c99a3be42404752ec972647f9de89848c9265faab)
(br 127
(k 7 0x1291f73525a8492e4b5095591391d5c9394d55e5a8d9ca445314a5fb4b)
(br 91
(k 10 0x359ca103295d921425293b5929512d4de023ed761097da9652890e569a4c648fd425423b57275192808fd1f7093a9ca99)
(k 13 0xc9176a1242444ed84a2428491699769315a48891c25423b5721cadf21272c94fd649d44b50977875728897da649f856cb4e514572c0496bb4fd40e960e5b7d6d039189910a449226b698c925499225565147e8f94065a514969cb4190dbc2b501969ca7ed2c42512424fd649114252272cfdf657))))
(br 53
(br 79
(k 9 0x40c2f5f2465fe15a7cc94fd81d2c938812f5277ca1281cdc4687ac24fd40d024890344aac909fa52c9e07956a0f213f5093990921325172fd2427cc1e4efb)
(br 85
(k 9 0xc924451da23051a1830328f214497c3e542212fb0e642542f9488df0e64fdbe3b4f942c85271bf09296a3c0d1257)
(br 155
(k 9 0xb71ca464f9428b73999b2d19a33cb739c245b8cf7cc9d03)
(br 125
(k 12 0x111494fd1671cab7a6a4a7ecb44491a2e4a1244891f2398812952144dbcae20f2123a4299b2d5bd6c3f602135345221d5290fd12571498eadeb60fcb7b18f94a4b758e0f271da7e8c9246221ca64a1483a228920e88a44af3f15a4492d3f50925a93a12893a8f94257b47)
(k 12 0x12d1be67876b7caf3f0ea2bd0c448893ad1c1d446926e527872a4c5c8ad60921404c1449d4649828d1f89512b19102ad1ca3fe52304ea67a24ae0ff7eca4809f268881304918ccb472a7e20491102509228f96974236330d1ca818be25a94b952140cae890f84990244c0433d0246ab43e4ae67a4494a82294bd3e65ae523d2c2264296a1219e948eb2d7a9354a5fa0fd49572445134b2524a4d196a15cad3)))))
(br 71
(k 13 0x77976309125e85da0236c24fd0da7cb959e8126e51e1e9312240881224da9f192608fd508e50ed93b045298250c25123248933c9f7aa0e751a2448e23eca132444b051a4b4fd2243f542f932472ae44749740d12c13a869cb40ea2b7dc3c609723cbf5034f97c285764487eb04819db093a9262127294ad12459e2073743c5c8c13abed3e73)
(br 57
(k 10 0x4844a92144942530bb5b99e394c11ca5055b212fab618295244990ea408e5425328929bbc908689729f5d8ad1424f20e5f3a96b56d4b2b88d20284a22993fc0e447ad8813552544499a595d12fb07ad2df62123e5ca8111972a12991ca9167884d0dfea7)
(k 10 0x1291d4425aa88a241fa75509728c83ad0e0e48490c4c80911879ca4450790bed125f0794c8c150cea2344c9f4609ea752da9c13c3c932477787d1e47a9d547296ff094a24da3c95d4e93)))))

set_option maxHeartbeats 0 in
lemma subtree38 : ClosedState 218 (0x2000000000000000000802080004008000200000000000000000000, 0x80000000003002000000080000000000000000) :=
(br 132
(k 13 0x14580993531325096364cec28a777d8736589499ed339cd6247434ed2923a8093f4166a248185727c8d225e24b9720aea50d68d19e7b0d6ab488aba87232c69d8a09d686aba5c506ae9da86ab3984ba949f14d504ce3baad9aad28e1a65592e66cb6ae5367624757276aed8e8719096a4a49ccdaa97a55dec3e56796d8e8e07b1ad675528a93d9c3c55535d8e76129aa848be4cd96d8e86bf)
(br 125
(k 7 0x22283d2cbd8f9b18949f34d14d7cc1e972d24aa694b58e0f27)
(br 83
(k 9 0x14381a3640d1b499273c4f6bf1113064e46d27b1a8628af1131aaa83753368e9748c293199d8739891b192fd948812f472a649329a874b)
(br 118
(k 10 0x1311832726aa09831b0c998a0345083d2d220b7a6aa454a971b80855aa4f9122b932682132649825cafe620f25494b014c4a5a86918ccb4466ae4d4b18a09ae972d8388ed141d57f2d09196d2e86f1)
(k 12 0x13e60c0c80c6ce513e305070c133d0d56f10fd46e5288872be50126a94bc43c4e552c45124a51119a40d22f9286f15f8a1bc50346e3240c55522648a980c6c5562252cbfa195583bc483b968214ccb28225ce7969dc236573b85350cce50cf6bfb5a64a889197e55be65a122f9324a9048952bf15548aadf3750c994b36364c47ad04f99387e94396be60725)))))

set_option maxHeartbeats 0 in
lemma subtree39 : ClosedState 218 (0x2000000000000000000822000004008000200000000000000000000, 0x80000080003002000000080000000000000000) :=
(br 73
(k 10 0x2fc7ecdc16e60d5e12424fd4ca5c2233784a42e712d788d1908972ae12ef03259a52bf4f1a5852c04f15f83eadd2e24448c15cedf)
(br 79
(k 12 0x993ec849f65b0fb4484eab4951d48493289668299e30910233d12d13ed4a424cd2a4f14887ec0454c84abc2465be4f13e99c3f4f9929270a6a91f2c53c612294448f13a94df68f1124884ab34a939cab11144a5cf1848b924a7ebe44b957093c4fa39da23f4345223e9724f1f256e132711d3e51144a5ca913b88bc5f66b)
(br 85
(k 11 0x224991ea7d0c13ea125b1e24853f24e325fb5b7d88e99248a24948fd649f2ad928810f152a24409f4909e2916888d10144a947d24e15d522252e78a46126b13a1d532264f152878a945f46880c84abc24f93c4fa48454c243abc522671e2649523ed125bd5b39c3aa659a15b7dc84fd3c4992af09529274844cc24849f278d5c84c9469bf4fa77)
(br 91
(k 10 0x3d44687d3a92d40532891e219a4ba261222468cb63a0fd44ae496bd5922127d14a34d2ad119a13a813e8fb39d4a89809ac4688d1f673a259a0f140b447ea127889a73a254a09980977093f5213e99c648a5809763a8814e8a2a9b011724051d3ea049d91d94a94788a5334a6699d5123ec948eacd0815d8df3f45d808ea7d1e2404f2548f194a12a54a8f13247ea12295e27513a52c053277)
(br 103
(k 9 0x192fd07d4094a48c0454844bf4f5649f32514a48522d108f9b88f25e7e4ed3fad88d2f433833ab5029110144a968b0912e99)
(k 11 0xd63b91a3aa447d8df17248beceac906a9dd2299109122f99d8c93a844bc4f9242969a6a0bee523e4e53ec6725d32a5048bece30f17da12f5358b926495202913baf4324ea5e86fc0532091296bb3b50d4526e9d925a2dee12424246128d2952914151e12bd20a84a228092e9993848a34a5172868488fac1449d480af642e7))))))

set_option maxHeartbeats 0 in
lemma subtree40 : ClosedState 218 (0x2000000000000000008802000004008000200000000000000000000, 0x80020080003002000000080000000000000000) :=
(br 79
(k 11 0x494e73dafc6894d415da8487cc9507ada3c212739d4739a6788a939cd384b3d1e8394c23dce20e44a450976b2c7c8b9404f13e4fa14a893e4a92e5da1ea7caac88b9da2224ad25c56a22ab2ae9ba8f030ab888aeacb3f20b477eb9e126b1f22e64213ac12de1214a5cc8452c24485724254aad2a2a0bd64a41490a0278a943db25fa2c69abc4b1c860efb)
(br 103
(k 10 0xa68f1acd1206e30c5449037193725d032ad5a730a111aa923a80a24d6cd11e7186b23dce37cd1425e2a5055c24d64251e4dd0f40c35aadf2424d125b0778888bc4f971a447c89d19294cb5a23e451603293254e2d75557455ced3f1234d091a6cb612f5)
(br 115
(br 61
(k 12 0xa976a124c8a93e9727728eb1b8c5c9ac7a87692b637191148448c2460a124723a489ad124f16b56d633bb7c5c909449094c8df4249948844b245c982752449e52d5b58c8ebf)
(br 57
(k 11 0x159577073f4ed4b1758491137e0214cb3878489dcb35dd4c5c982848b7a09225d8b93a89faa2a0c257a4fc75225336b1564c8fd7d855a2596445c763)
(br 71
(k 7 0x35ae47184b35a4464a12424c13e86b5c9d48d20a5e8ea414bd1d466a5)
(k 14 0x3f529414449722a4b92743f14cfab72424268282a9450895295925c8c9425227520290a12bd131405110754a913092134152945212ed5c8c921288c3c98a82889d59a405093b51148a642654a14cfaab099659291d4a0a65c62ec8919275264332acee97089848bd4157217ab9569098e85ba04752acbd212a5808689e4c12770904f09e5784a943ca128d242505511975d59612bd1214495384aad226b))))
(br 91
(k 11 0x773c484a5243d12f50bb2b70f3bb7c474bb405122d8a61013d5125f3d8a4c7444c04d625489095849f44a9124e932cd0a91e5094a93a1e49d425321ed4144a94eefb1e22952e425f6649414243e94d96d9c78d663ae3)
(br 85
(k 10 0x568731ad22ed19a22522f10d681bd4358a8cd53f526c6fb19a5293f33494952f51a27888984a963a1db09334468f140512a5568fb648769554fe123b5a2425be6b2b6b3bed22571212a5095285713c5f489fa244d1504df14a5f8ef097887897df747)
(br 43
(k 12 0x3ba444ea5a84ae44ba1e5693b1d47dca5ea3d47aa347aa04789f2698f9425f73b1d49948b5415aed698751c665c24994b87ca1294ab478a131d2127cd1c3f5323f653017d8531729693a4ed47849a6fb38ccb87a942527738e1e264848f5609edf6132e34bb243e469bb55a4b478a9491838ed1db0f7182b65ab91c683a4478a4284a95f614f0f0d69752c7898284bedeabd)
(k 10 0x2e4910e63c5227a8ad4d5f6d5091769f63b4737a8b971af4849f67e8fb488fb225eac90bd5f87dab45eb8c7cafd2217ec91c63b57ebd5c82f5c64f0989e2e387963225f65f10f7196b7d9dc78875768ed3bafd4b47)))))))

set_option maxHeartbeats 0 in
lemma subtree41 : ClosedState 218 (0x2000000000000002000802000004008000200000000000000000000, 0x88020080003002000000080000000000000000) :=
(br 132
(br 57
(k 10 0xb8d6d7f61c1da67a9cb3a98a2d0c908a767dfeb70f2fe12ecf2aeb61f27ea5ce73eecf3f19e33e6e5592573dec2455638d3e1dce35b85493252b8c4092f5b0f548aad9e3f447d0dcf63)
(br 102
(k 8 0x1432c74d25290a335907755d54a6aba90a7f5b11967a9cbaaca4fd19b3ab741)
(br 72
(k 13 0x718d71b0c156ebb2521e9b86b55be4324a57399e558a524c89308b356d2e2cd435d88927c5295d52f5089445aa35511278571ecab6f92e1ecab13e55c9552fb196359123b91e2781dd5ae72adbe236d30ee47b9cab54871d1c8db9c598d6574bbb498955a095359e8a2b2b8d14358f655d8e865241db55a0d7622f1)
(br 92
(k 11 0xe54492e571da8e91b50e82e732447af45f8ee2fc777892e991124badcad8f125dc6931c638d7e3ec973c4d63ed1e9f)
(k 15 0xe317a3d4b3678775b9261eaa72cc549327715576afcd114e5fa24f70f1f67694378c7425d6e0eea13c57ae51e26787b1dc3ba85cebb04097e0868147aa4f1338a1a4a7eaa4d69f13e3b4ab449922ac610952acf6df688891dc4493c3d9313bb7c3b57e3ba5d3218a67912671dc931ec5717e598eebb0eec90d17d9db1d286929fa9f5494550455549b18991e49f1da55a26bb1150de2a5)))))
(br 102
(k 10 0x1194cc6c90c94a0a1e34636f50b990a2237c9929e521123bb7ca764bf437cae5593e0891327387a6e0d68d8ca9d9ef91a2a0bc4485ce3c464c8556444f119244c856efb)
(br 122
(k 8 0x1f6c150c60c44a8a8a444f9aec6c7d8cf5392968b942e4c97d8c953a6214b5155164bee52fd13150529689114d5f6f1)
(br 92
(k 11 0xed222fb20a1be27e833f545f2e51db1b24a73868c3d6e112b71a288aa27b24d92222fb4fbf47293e14188a0f4b54483a87455e888bec8cb7ca2d056e4d41267988a0f4b515daf109f325fa15b52b7c9f7c8d1505e2192e72dc628ea494fa54a7df721)
(k 13 0x3b4e528aa5bc47c9f646511768d115154be4ed8d8a0a52fb2a237e22a0be5ca345251225348c9129154bb44495a72889a3be415b254f872a25296889f6492554bee4243cfb2a41ec5695cab6fbe49288f1ddbe7db25fa141449531d484224aca92aa9e5da1e45d6aa9a8d5aea25f64cc443968b070dfa2a434321e1e4ad6f89f7dbf5e2a5)))))

set_option maxHeartbeats 0 in
lemma subtree42 : ClosedState 218 (0x2000000000000000000802000004008000200000000000000000000, 0x2088020080003002000000080000000000000000) :=
(br 57
(br 132
(br 177
(k 13 0x29a92bbce70c51d4a52b6b2b5bc4e31568295a71899a6cc498959414b3ca5fa2669a33cab1eabd142608fbb3ca4999287a95a479c6cf4a6af450ef4492e264976793e3bd563f4a4aaa48c45ce13e1faacd625ce77189907eab1c63a98a9f7d8f527cab156fdadcfc5e95625d3e17a5592eef1ca4f8eae35b92d2b290ca5cf43)
(k 13 0x55aecad4044f8e7bda1f2d0892b5bf41145506f64b54587d6c43eba43eb239cb733ece33eb6b5cdc2dcbd23299879595af0e27e07432420ad82a8753536daae8a1db57f2237bac8cf564acd0eb6565112474db385ebece30b74b9ce15df6df1f62654d71a7c8f0a54495a7191ecfb5cfc82a5a4dd2da69da33cedaca8219e4656eef3b63a33c974de0357))
(br 122
(k 11 0x4c52528692d4433e224464acd20292d14404ea3459f2d17a949562f4f22ad8233c949f6d596bc4969352f4931a2ab27d82504f99292525a60bb467b4687030a7808cf29455aa66208967a9e2229e52fd0f93a892be59e29d255e8f93c4b934652e5)
(br 102
(k 12 0x1f7111ce7d8a73edf3211a2539f6fd0b93e5fa3e60644480c84809a22e662fd9f919404a693e67be429e527cbf429cfb62c86c6550a9558df2028167868a96523c4b93a856922ab21e5dadc9f33df213ef13e4754ccb45088d24632122a5204932ac7d9fa8d548cf1e2b74488d24df239c3badc7daad3267172546323c6521f24cb3c5c8774cadec6224b92645c93292ca68ae5)
(k 12 0x92a06a92028ccb47ca3268c84fd19e6f9faf10f2688d11db03548d1729292a4892644caac24c754c868add1250d532d1da7d9be790b74c912e5788a2c3c355a276cb467a228cb9467956355322f4d53c9caf148c74609291bf3f72850d6e991519aaf5e239ca09a2265e2b73b65a3c415abd265be92cb4528ea4957b2113e5289f4cbf6621c69924a43c4cb95beb71190ad96bc5216fa4abd3b68ab9))))
(br 177
(br 47
(br 79
(k 8 0xf53e47c8bb8293167956d128a4c65a4c5e290bb43c59a5ca644c54a4b471cc483d1572445eafb)
(k 11 0xf176ae45e9f676bd40f18ea630f718a50bd969a2b97dd1c3b4fb3c5ea3c434454912a578c743c5f6cda3aac2ae88a86f18e8789f29907523489a59566b66878993451920d63daada32d50deacf1a2394949526893244bc63a46c284a994bf4f1097214ba3d8eb2d0d13b4fb96a25ea2a4d10fa3ecee990d67da259a25c890fa448ee991127b246449d572b7))
(br 27
(br 92
(k 8 0x1c6930729952eb708f7da7ca18e71e29f7d864bed4e7b12628b0937c7ea65ce77092aa52d5e9052f5262f4c91f929324498f1429131d1d56e6b)
(k 11 0x12596d24132cf27e4a5bd147194d264bd96d1c549be4bcfc5b93e4a5cf4319e2a490b4692628a5c6cfd4c92926467b7cfd7883dc04d13944c99e50e52f18e8cf1ac771e2988f1a2a8ed31023a8a93c4ce3b8f135af43b8d67b84a94404e78d8cb909e24b45157a67bc63a24b2309982d4d4d12e7d9ce3ed3e91d1c132a92ee4a25c7caa4bba6cb425cfba6a233f13e73d0e1291))
(br 53
(k 9 0x1da5297b471a253b3c5c96e6793e470a71725293e8e0fd6e14e9167b4c78848b54a52428496b78af68e484fd3c53ebf12d849da41484972bd6f878a12f5679193b4df5b93e97)
(br 51
(k 11 0x1ce4f1da7389fa7dc6a92ecf11093c57a4696e344a93c53ef51e25f8f1478931d45e9ce810c25d95227de27d081789528f298d12a596a50e78c9c65f9eaa588cd15211ce9fc24c2246ef236e724a4cb8c4fbd55219e3a9332d2233578a444c85f92b091ced119e532650214ca717e993a9071d48d1f29f2dc5ba64facd)
(k 10 0xbf29c1f48ee319e5f94e1d47d65a5c1e271528cf3e8424a930a94790c12f5262a54a424f14f9f47a8e7849d4a68f0b95394724a9f1e26f91dc67b)))))
(br 102
(k 7 0x75264828ea4ca7c7292e9192d515f6b726ecf0993e4fa3eceeab)
(k 11 0x929fb51515212024faf72d0d14fcdc3b8d64056e4fcfc879fa0f655b7de290d1c76a067284057a55bec9913255bb65a51496d5de2514808a968cb468b94286a925a89558894cbc54b1d192514a29da915e92d25a8dcc4465316f9e3454c8769f63ed0a4baf4879f6988fd1c52e992b83ed93450752665b1d5b89715776933031319fbed3eb9))))

set_option maxHeartbeats 0 in
lemma subtree43 : ClosedState 218 (0x2000000000000000800002000004088000200000000000000000000, 0x80800000003000000000000000000000000000) :=
(br 136
(br 137
(k 6 0x345271a32d0e547ccc4cbf4a6aab09)
(br 172
(k 11 0x14f3f87b3494a4a8e8438f5474e6d19f8569a250bd4c399b941cd8633456942c37ccb44490226d324b52768bf44c8812654e204a561bc48e927b5aae2b4c5b895709)
(k 12 0x2c29ad5c99a1351212529fa3d5199fd344b64a9989b295a226d864c5271ea265fa2648178a9c4dccc8a9fad11cac34a91d19b332a30f12e66cb48791d99bc63255d9c2b492b95de1cac322c394f1618e5689cd1e3f4f15387e9e2a70f58a9ca39444a949f78b0cd629c43932c325ad11e3331a2809e230cd62658a4b4fd98a54475ca1871d78c6536232a74947eb45674b)))
(br 115
(k 11 0x22a8cab51d40440487599364051d24e8aa448eaa51f091197b839a3e67430c98aa5a465ca344e17b89b3bc668e75913e56a3b053dd332ba576b32784c9426dee4650982c6c3961226d921530926602fd)
(br 94
(k 11 0x24a7bb24a2a5a5b9314b52564be4969cb0108f1866b26daa4750fa1848a3a8f29c4591d96a6c8ed0d07a58f5475eef11231cd4e24b5b47877c94d610248c95234d9258282464a8f1024890e9b7b9015362709)
(br 122
(k 11 0x10941d2512d80a121e4812250778a9478a026484a5ca84a9472992956883265ad142512454e549492c2542b712737895224e6284c33588924e8aa84be142e545509779154cc93b450989aac29c96c959225292b942858692cb5f24b47e8fd93a9e0228447a62509232d2530111248b5612ad)
(br 80
(k 11 0x1152b4e511568c7446d257289b30e3b09082a4636878ad43c378ea9196925849caf927650d0789884a04751323a97d36394ad4250ef70cd83a1e8d8c3969ca396130110947536404378eb1d6a92730e0ef1)
(br 150
(k 11 0x136779fae119a1929b989c226c89488c356be404cade3a9b99986f108ea6d134cc04788a598a4e3c4f9565863bc48a0264a6c8f70864bf50189b44475130ea8ea029b4c93a1fb010814d986f15290f27c44dfa8dc05524943e50280c246a839a2b0940a3a52b455a5b)
(k 13 0x2b43c4f98795a46e023e5929b19291a36e11e2c31fa30cd1295e3274748aa521e329496b24547cc968a4064e4042a4e53dd36f18ed5c6493168898a52928c98ab45ee2373115a72993257c9294c5e33b)))))))

set_option maxHeartbeats 0 in
lemma subtree44 : ClosedState 218 (0x2000000000000000800002000804008000200000000000000000000, 0x80800000003080000000000000000000000000) :=
(br 97
(br 73
(k 8 0x455472b245a8a0a13aade5a173058a8a53c515336131d1122e48aa26870f)
(br 78
(k 8 0x4644959b2d25b1123288b940eb2d66c249a8cd9494770883a860a4c4e1266231503a96c8894a674d8d703)
(k 10 0x455091e284a3481115355e2872062465a8aa134728a132b796a2a3c515336131d06740a9a9488b1cc6a94a8a99d32494f51e28aa5b111c50f0f0a5949564c92543828a04a52ac84a6486a1e22e51313862a3e4e1969ca474abca48b394a38ada1a0e11250c756f2d7892d1eb311cb296091d4b5570b6aab579487abc44ab365a8ad0c81c961275)))
(br 67
(k 13 0xf14b488c551b25a92a370928a7ba064465a434f7514cd2223de4ae18a859ef65ec945ee5b1184d1c505257a88d8bd969d49d14a8984ab4344913c4c124a731aaf7988f9668f13448c844b0623257a911112b71eebd8492d464d123688c242f4c13693262c95c30f28a222949d49d225ea3143a98a7322612e5)
(br 57
(k 10 0x1118ea1ee105f308792e45ca129b3aaf43dd092f63a4961e9323a7291d2b4e584aac10992c750f708285ee84c74e52b5566f111849098e884aac889d5cae71a2565451a32d78893314890a675849251424cc2484b14265e226622849d5ca4cd0950c68c9484c461eb7)
(br 77
(k 10 0x23ae123ad5109268b9424eabd1118ea1e212755e8891e2756a8fc2231540daa1d5095ed1c4c51d8a8709331539481c26224b44cc0d09928ad3951d0ea1ecce998db9c5ca12252f551509728d12644552d8893378a12751e21e2a133a263a285193e4789d450a261eb7)
(k 12 0x8ea1ee12f46a88cc74b95ed1c6886293a3a9dd035288d2652d43c629193593a910a1cb57e839d5c26f14572907464d1132898eadc28ee18a9caab0f540d4a43c75245c225b1d3d48e84e9828db8e1ee10b97d932bd3d83465a8dc749293268b956e384f524b0346c7ab955643d153952d29a88cfd1b23696c948ea1257525424ea51d1d49dec9fc8c9777)))))

set_option maxHeartbeats 0 in
lemma subtree45 : ClosedState 218 (0x200000000000000080000a000004008000200000000000000000000, 0x80800000803080000000000000000000000000) :=
(br 123
(k 9 0x11b1cc9b119294be2f5374724c5c9c2528fd11ee11f665a94e656d4d0e196d0d1b9d9bc7ea4a1268f398fd22b439da7c989c2384d5295a25ad5b84909252bd7d8608f68ab848d9454264abd4d96687)
(br 125
(br 97
(k 8 0x3052513e4391ead29a92a6ca3860a4af537a9c7c92d94a224453e9d12da192d4769a4a64a29b1d18396d662289)
(k 14 0x7ed4531305ea9d89aae34b183492775188b242f94a09f2717d12d522226cea53af46a8cd276a51297ea4a73649bc448a5334334ee899387ca529d07e2d8a6751153389493cf6894dadc52e76172569d4c53989ac944d5e2849f34d93a7c809f23e65a50e621e268c9d3194a4a1f2cd3d622222bd398fd495114f9111ea8485356b54278f5444a64b529495113badd1287))
(k 12 0x13e30c92a229f0a6874794e2769365bd430c872de9a4b52788a3627d96f92764393b21dc2fd1493d83f12d5c9bc9f39936425251be4e25b5d11193a4a96d4c26ca13161268a0b494391b4448da8692bd592494aebc498a4f0124b055eb8c7e826e8e7b2326f49d4e4b4385365393b3790f4325a4552d43c45a24454d998a708788a6d8610e5e8bd14ec998bd64b03)))

set_option maxHeartbeats 0 in
lemma subtree46 : ClosedState 218 (0x2000000000000000800002000004008000200000000000000000000, 0x80808000803080000000000000000000000000) :=
(br 95
(br 115
(k 11 0x20b091297ecfd4b2130323a819294761242686147aec248abdc5c93259e1303928a19ee373b266475335ac9495d8ca1b437b96b50e131320a84a2221325212fd4453e4444ec255a0e19891e750ef030e1504eafd649058e9094442654afd80c9c4260222a533a9154263a1e464a3a8d125649d43aa64424993087ea127d449ecce9b)
(br 79
(k 11 0x1fb2d44488c0c1ee83a2315a087bcb515689151eb031f2455c2f79294d1ef434447a82f6baa97b8acda6072584cec1fa3ab84849faf96984cbf5097183abd48aa4cbd7bc4c3d4f9698849ae0727)
(br 55
(k 10 0x4ec96c4c93a122374727f1d133017089dc6d92e323a3251d708e196852925455c34721270c748aa5a8d87097284c5686c99d8d51223e5969dd1c70c74548a1a4e2a23d3142b2626f71e248df2122d52955a122d5808f524a4b2328da4b3b1c61d56686c9d9303)
(k 12 0x454424d67bb248a9e27bc74478ef13070bd45694b8ebc42448da4ae13247ef79d9367b044c0cf5192f79d8a9bde26ab1ea5e8d149dc23f464c544b49dc64051d38d0323acb44d260d17aa4f0355ddc7c97a23696a12f99da2625a24e1278ced137191d26c1dd27131a2535438492d515152bb0992cedef47))))
(br 79
(br 101
(k 12 0x70c5470cb4a0a9aa9c244662a7888298a52c652384d5c3c5a24c52d7ddbc44519425ea425117d8bd789197cccc7887d8491117a4b522f17d8fd3e4f122a41552668bd78c247ca228a9e2fb338f13f4305c315424df3b0e23e912112d12d8fd3e4f12992d424f11c2425831521319bfa1c478f1344689e2849837f4383c9e27d3ec92a22abace415675aefe8ec24d727)
(br 113
(k 11 0x23ad123afb20672c943f48aa13051fb67bd9112ff25818d121268c643161239470c259a18b0982c96ae0d196c7468c54fd12d7dc443f58a66a0b25b7cec264d13162240ccd41482b164a872224552d839fb13)
(br 125
(br 136
(k 10 0x2b33b44cc3b7cb49dc543c627331fa25e128acfc449fa18261c753b8a883b1489475e34b)
(k 10 0x11d294438891e2ad3a8894cb0cf918641e4e8e8c329480c743a93af9968f125a93be4c99da1478a0224ab93a927629010798497275568f183af45c95a304b92b4ea4948744c92c9d3a4247ec9c7ea133b21d12e723a548c98a9e21e447923090f2f13e493a2a78ae4ea4d492a9478c7492a76c924af94493541493be53af5))
(br 131
(k 6 0x851257a9267324a5063a2a52535cec14c5f4292d788429265ed062b13)
(br 71
(k 12 0x70870a251914e22f124a1d4a644626f517a314709ea4998aa992be4fd10964873498755e8a948c4257a70c645e9c315a1923455fa24d3b28a4763260a12bd18a8eb864af70e6939a21d51d41612458f74cc39c2686455590e1344e6f721305928e121e2249d2522c93c25fae708cb84de4649693af93d64a49492aff590f52c2b8d5e4b0584813af9928e1889ad8703)
(k 7 0xc10e53c5131111262bf47a97af71c2789523057a21343445ce6b))))))
(br 159
(br 55
(k 12 0x7e8c93e6368ad94649154b56f13129143414756e41d932711542507648d122a93a3aa14b4f55b9cc8d9fae11ca808c344d27649230c364c54808fd64c9e9241c849f294b0cd596929294d520a3f47e9ce52c97abec425aa4b44a5f625a7524d1e24d4e7312d429654d52d549578ac4d923d47cc4dca3d4d541e3af71274a5237ea8649c39839c260a751ad66237271cdc6e7)
(k 12 0xf939472bec115449ca80a847715966a27117daac6083abd6027284297a9910a96b45c6b708b34602729ee17b01445f68723a729f20c129296c24ea888fdf623af7498f51a3011a261b9472bdc34491405aa88bed0e8f))
(br 191
(br 115
(k 10 0x35912812f4324e68d109489275c8534d8c9399d440582436328718243a26931fa40caea0b098c85e992f50755ea0a6ac262a1933138484c163693d2446dca2a527848e1424d11271ce9219249d0509abb062b1d)
(k 10 0x13aa50911cd429d9271cdeac90914264e7083acb51b27470ab282c254b031033c67639a269308dbe4aca26f1a38bdcb4a4a5a5ec9df642492a5a3c69b67564425aaaca374781b0c788f53c5222f4c37292746e0249df63841d57b0914ae52b5ee87))
(br 97
(k 9 0x295126724c3f1ca3c6028706b1123a94c338ee29c45e2267114952d7cd1ca5949938c94a5112f5058a889274ac8f13b87e7596bec788f15689d80a8f03)
(k 13 0x709724d9ac4d91d9d9c28913aa51363e8e539a34325223e972454fd40c729fa534d8395723c982bd1ca7b98299b24e61cc3dd365322c66751c23843aa45aa3f42e4f9384eb2d3dc9d1724e8eae5528f53943049d9389d9da26fd11d9d9298991d0b92b62a969d4e6f7649bc3de3a2e47b9cd92930e1a395a809ca131385ef472b4e5928891aa9d2b501395a287))))))

set_option maxHeartbeats 0 in
lemma subtree47 : ClosedState 218 (0x2000000000000002000002800004008000200000000000000000000, 0x880800000003000000000000000000000000000) :=
(br 125
(k 11 0x558f92b849df2ab115b3b24dedf14a8aa4a4463a0a57ccb499c56fe0bda4a6af13246492db1be64e9f018b4b5562294cb515b38a4d8e4eff0f95693e4d5921a3498aa2229414b5b2d36737b26533f)
(br 95
(k 11 0x1ac454df3c4d6931ec23b154b5da7c9e22ec2a5db1d7b95c689f24cd277891d22b257ba7c59d924a55278892a528eb84ed035cb5eec9428c9454df3c5264a47cc6d154b496a2b67659bc556365562a554f1b1ace1ec6f2aab19ae4eff)
(br 75
(k 12 0x509bcb724c8abb496a4e99a7c0ae263b87ca7cad25ac9155324e5abac74123256992ed358ed4d92753bfc2b49f19a8ab24e58ca3a3c4fd0adacec97ecfe523f4325fb291ff1944452a6af12ce4a6aaa1be65adf)
(br 85
(k 12 0x8eaa4e10f9969418ea526b07c9f4671bd969f1ea1f270a2285284245423c5274552d7ab44d6cf14292a36116a150d5a19c56a366f65878a527c878a2a6730ccc396af25119569151132d64bb43e53e4a5193e55a728a1a15926f358a13c4c928292b94eeff1424b51da187c8ad969ca731f28ca526f6586f27c215f2cd1f24951d728f94e87fc651d9fa44d6df)
(br 165
(k 9 0x35a7c3c47c9aeae1f278a6c7e9f2455a23c5be6bb3b3c9699e3d8c1729924f886aab5759d3619e4f9ae26ff)
(br 195
(k 11 0x86a149332d1325a46d2d182968c972de6af250fd649c20cb54c6c56cb5f237e5278d54649e21524b55a65be4549bf41928df8e8df1333595af18c83d65a7eb247e94a3f59ead94d9c4a51d15256cb4a7679293f4768ad7ccb5bf43)
(k 11 0x5554956c5d64f7f28a37ca48edaac54689db2dbd9290c9295be3c59e324ed505297fcb6c619e64cb4c11e27f8509ae836393d9c45496a2acb4f94315acb0f152915649adfe3b493a523344ea965af96f9292522a65af93c51967d5c465291f3555243265367358e13e519898c92a52d1f276b7eb73f)))))))

set_option maxHeartbeats 0 in
lemma subtree48 : ClosedState 218 (0x2000000000000020000002800004008000200000000000000000000, 0x2880800000003000000000000000000000000000) :=
(br 73
(k 10 0x133484dee10de3bcdf4b8ef559cc2ed7e1ac671bdde2f5bf1311d7792ec31225c9c2385564b929384ab378999be9725228491559c26f3594b5393327c8dc757eff)
(br 171
(br 127
(br 145
(k 8 0x4d41e2df568f1618e5142f90a19a9caf129861bc5372d08576a831b)
(k 15 0xa0c544ccd4679332d035b7ecf2912d6491919a8a98278ca445cb55a4b535505ca445195063a25429a14504f996a6a326528ea84de1f288cb53e475354a462c442a65a94af4789294b666a0a84ceab03e5be76d9489d065a1015ebb541232df9ad2c448ea1e2889d4895586f27cab15689298c31ed364d42960264ca464a5255d04465295eb7cd697))
(k 12 0x2f63a89b7cbb9ec4b478c8646c30c35dcbe0f19aa428a919a2b0d1d6faac6fa663c4f54d92d3987acb4c3186671c28e8c3889ea5f5589b30e46cf096bd5564b8c391a7c648c966972708ef23a66ab4e62ace1898f114590a5296be48ea52ef61864b3477c748e8c94762ae11c255c4c4d5e228b214b5f2c3509414d45599f2d15a7b8ad67ca5ea6f))
(br 199
(br 150
(br 187
(k 10 0x524b93e4b71bec919a5f90189a643edfe6496f290f9b2a3a30d427ab3c618ef899ea1f2a12667699dfeab2c66f929404f9b2867176c31ee46bd)
(k 12 0x89dc41be3a8983e50194d1667671da4857a9485b986ef3ec3bd32ed8e8ab4a4cf7a8c31a2cf2ac6f222809e365898489cc8b1f23999cb89e222dbe3c5da4a4992aca1a0c8c7c95a4a63a3c511aabec2ae8276afc1ec733a8a0adcc92f4d6977fdbc908c32dcc923a5fa64bda0aca3d46fb345fbfe5363))
(k 12 0x11b0a0d55598accc8e9c227ccf2ace1889413ed7b210fb8e8f1709fe19e55b3455b848ac4c2028b115a099d56ff508f11557fc56222c6aaccd413edea44caaac6f5385451fe89c54a2a2670c857b290384c3aac448ea846faf64228494a42bda2a3723))
(br 150
(br 187
(k 8 0x37c991bebd2666fb3c444e50aead7fbec5e932264f6bf1862dc6fb2652284a91eaf9122c9678b92fca14c9bc618c33b5de5f91d6f82e9327aa248b1bdfeab)
(k 11 0x60c55b075b1325e96e2a4cd37d8c4c97a37cd12659e0a52f55aff7d8ff264bd5f9292dc2b652c315256942cf14299379131cc44bfc629bd576f088d34b8cd44dd959e27df65f84f9ac3bc9f35c4c7aa3a735594d193291ea8ea9acf16e33cdf64c4c94885284c95599ec3378cf1929d19e4c9f6284c31bead55a244a4bd7d8de23a7a93e89559ac1ecce9b2fdff67))
(br 122
(k 9 0x17a70c553522a7bace9f8ad15aef4ff0e1925d9ec6f5f9560ae37cfdf729)
(k 11 0x1191931519e5591d27cc970c84b38ff5f8ff7d837b0cff55ca4709fe679865b915237350e180935455932948472a427dc74de3951b4841c257358e6404ad324de2028b2de9fa366f7fca556a1232464aab85418a87fc64f11e3019a85dd14385923ee3b1594845b7c7bafc59e2661a7e42bd129788b3ccc7dcfe2a1f255b3c30d56ef27e4311))))))

set_option maxHeartbeats 0 in
lemma subtree49 : ClosedState 218 (0x2000000000000000000002800004008000200000000000000000000, 0x22880800000003000000000000000000000000000) :=
(br 159
(br 125
(k 10 0x52559030eb2b1d84265ff5588cb4a2a5a25b6332555a08f91598ab26932714a5e9275598615964a5ac3378b1b0c5ec9d3f210a55d99255986186455eac93788ab25ff29)
(br 127
(k 9 0x28250693152aa88a028ccd488aa21eb41b08b3d0692384c928a66c06ab27149555f244666157114644dadaaabe5be3e561525197688ad9c34ecf632de534992aece27cb7266c74ba0cb4b091d32541156df26ecf29)
(br 55
(k 11 0x1291c32128276c9c7c9dec323289a2a324e130e421f2c394d5c68932649f218aab3988eadcc930e532d1216191d152e1242c349e921936344c649f276c9c7c9dac3969dc1531d358ab2e4e13995b14c6fa2a6b6182ace190d5c64cb626930c9668c92de3a3e64e2648aadc48aae2614990a52ef25af9619272531570a84649f249e0a708c956cb1986add9e52f5)
(k 13 0x6b06b5fa4c24e89a8445af4beab111116bd116a530da630ced4b8c322c709dd560ed5e9ad1326c935f9114b42f64296d1476c743b9325ec4cb0ab61226b55c9c2447ca84d64bb0dbe5711d4047569875968b9888753dd421f5333b57a203414b5297a83ab4cee24277266e525290c75deb71015ea227a957444932f515999132274b1325ea5cab968bd22d331c2d10e6df30e4222235aae4e9f))))
(br 147
(br 164
(k 13 0xf93ec3a8759485c9d5295299240541709bc37afc528b70eeab1bcfa58d4b868ab50837b0cbd2ad1d17a6185f1bd56ad16e949c24b57a55c04d62ad961f291325f6ff0fa384ab444bd358892548f0eaf52f5f655d5358c2f4e13e9a21e5da58df66b65a7c297012b68a1f252cb4f568837a84559a66b0d7631e27e8f196d6d861c27cd143e69b2d928f13d666cf)
(br 160
(k 11 0x52c8ed4c3f6a627e4363101a28649325597a82d5e6a2fc55b7c7ebfea76105fd8e4219375243630f188996325eb6fa9d54709924b455a85be3d57e3ec3abd496982bd132294e12a4d6cb4f8fb1f25495670a526b1564fb2dff67)
(br 162
(k 9 0x48470c74788fb90d54529da4b5f229450be59e1daa93e60a708679bf5b2a755948a94b45f9fe4fb2c7fa853301)
(k 11 0xcf434544cfadbe45664a2cf0d0e1325ea769f725a892113e3e4f55dd869a4a45e9f721aaccc65a02a690115691a9b6724325ab8659ea3057ab3c06a61218ea0367a592d4843e65b511eac94747a8dfa586fa84cb3d6a301ad8969fb011963ed7b21444529862a499488913d4bd4fbc6ab35))))
(br 153
(br 179
(k 10 0x72af529125a892933ec63e480ca68acd15622264c557a26d9e2f4c92accf94bd4808cbb19367799e2428ab2d3ee119e698d3358974db0c1451f25edfcd6ab4f86f6f87cab49b1f288a3d9e23cb725c7ca52a09bddf13)
(br 171
(k 11 0xf12c2f93bd491f21637cb2d3e554f1678cf30ddecd09b3259e242b194ccb4fb84618709866f7793e0735594c9b67bd4bc8f9628e53261a384f9282c9aa93525325252536e23e66b556690d292aacb515a5bfc58477aa2a6db4649de7cd56e22f497282a6a7c37bbe4313)
(br 183
(br 164
(k 7 0xad394558de67bd4e10de77936c3115baa96ff)
(br 170
(k 9 0xf139470927152523e529a29214a626485c2bd07cc4ce137b2c33545565f23e5714d60233c67be4c930d13908b1b3478bfd13516532d2b2648ad19e55cb545948e13262af5)
(k 10 0x38470d14325019aa8a4869b131ca1f32d2b2e522670c869a44ce10cf889c2f5a585d9caf93868b250bb4065a0bd9695713728cf202c344e4233ce13d467c4c3265affa58e13fcf5a087c85e9e52d78aec7c9652f632e525a9ac068b61)))
(k 10 0x4654917e7d8bfa4ca486878afe922aa6f27e43411c22fe52294cb13ee190d3415cef33c9f709251e329455ea49438683157fd4c4864a11172a4361a687cd868a33cff25a9094d2b5e2bfa48669eabf28adf33c92a2a91bfea61eacf19e33cff89db4445157fd269777))))
(br 165
(k 12 0x1fe226ffabc8c23290b957a4f99a8e9ea284bd46dfe2ac4f99f112f4f51fe9389cd44c97a494df3ed9a8e9ea293570c54cd9cdf292b38f93c6aaed3edfe3bc2f5df250ff6485cbc57a67b7c1023d5126b67b44458ce3b92e19ee577a66272d)
(br 145
(k 10 0x1425ed041532d8ed243c692384cf5084fa2c6714e7b5ed1430cde51496dbdde0c996b0dbe770df5bcde4fb2c8d89f2f6424856fa08a11da929fe6f87b3fcb733edebd06fb7b2e8b531218e9fe2269f37cffa0866bfc4f99ef71bf21121586822b652f1a281d5f2c327c669864db3c8e99a55490d6d8689b7c7c9e26685499af93c596898f14dbfe5b57)
(k 7 0xa0d8cdeef0c318729a2a6acf2925566a55682ff17f2eaffa091d3d47a996cd26c8cbfe6b53))))))

set_option maxHeartbeats 0 in
lemma subtree50 : ClosedState 218 (0x2000000000000028000002000004008000200000000000000000000, 0x880800800003000000000000000000000000000) :=
(br 115
(k 12 0x242918f5949cc8706f94bfc424de43c7ab4490bb5094386b7facc23b2d1f676c847dca4e6e310e15a87688871927097a2f51143c248c880d656598a661e2127d95c4261e877f9212031d1327fca42ee424d632876fa6c378ce44434652e52527da6676c8490a3a94c24e64452911256c25fe43c769a32124294c250eef0ce378449323a99d36bf)
(br 122
(br 148
(k 12 0x1ca7ea2a4492eff1ca8f3bc2ee5a55dca52e2ad119a3265b091de3bd2e3dd7f330fd64a2a425153957a395fefb)
(k 12 0x619a3114742758676c648a9598e8cf8cccc1c27c99254dd4cdb28e130d333b5098c88cbb4bd2963ed7a1368b3459ec91928cb862a236c10cf52d9254ab3158ecc432509b89f24d48cbb4a9be50e4642dd1668b24f967876c046a9db09212618a9245db192e28cbe69a344ed1fe809db4d475c32d))
(br 136
(k 10 0x16698a263451e53bf44b47ea3ca798a26f92ba998619334b1ca87d9d365991954d4eff1634c65a21f312931d23a584ad61d662a14a9934496a461154cd6652c3728732ed151a2e144c14a73688b75cc76420e70f10eab1562256e43a5cbf84bbc9499a89961988bb25b5d14b4d556124a42f9fe570ae992ac899fe8a95a9f1424491e3fd3656a1d3a264ab21c4c99a84c55a2fb)
(br 94
(br 132
(k 11 0x51642fb06b11c8f7d9df2d1014794f2311d8788f252fb3be5a23ca791ab44794f1904396f0f7b88ca63677fa6c48e26bf)
(k 12 0x474918e13b65af9054ab43061e9b969c289a3b0110128af93b63605fbe6cb0f96887bbced1729a89b4d592fb8acc48d982968fb7b91d3fcf73ee2a2e4c1405cb2910f3968a628e594a02574df29dfe44ce14cdee4c5db191c629ce337df24cdee30cbf38dda2e445553310bea689b2e4a99ac4df721))
(br 150
(br 73
(k 9 0x70bfcf70f9a590f7ba3c5c61270a421770948529b08e52526f10eab68bbc7c8f73be26bf1222dc76d3484ca476b84e6e3)
(br 80
(k 10 0x3f4fb3e46a99e3ed876b2027ccd48e9c238612425f3231137e89b7c9137b86f3e5c6c90d177929425ee26284a6df22131d71adc849ca3bd120df30cea438c34c5325f1ca87a3b674d87dca477be455c255aff)
(br 66
(k 12 0x48c844cc05191a28cb54669317b9017eb2466ca490a622de031d1ee344e37eb848cae2949c246464a0248a6c7db8e8a59662f9192989c240531525198ebb4808e18c8f915b297d8f94648ecc45bc04e14d95d232ed599deff)
(k 13 0x262f714a7096ee30fd3dd923f47dc25aa15a871deab265f23be3a38cef7091d2b4971debb099849868eb7e536d0ed408f92e45ca12c13a84d95c7c98639a7cb74c884bbd5617c60a12808df7ca6c2b5f28f3bd0e65084a1df276876aedee718b72ace1176c377d5c4a63a1f6d5474c93b6123251d23aed989c31520237e321cab9225f6778fb264206524c9313ab0c4cadc80a1d36ff))))
(br 73
(k 9 0x46d1d23687cc4809fea5ca44657e0fd70c85297191d4a461c85de4a4ef7fd248e94e479354752925268c85de29e324a470c85c757)
(br 80
(k 13 0x13528a80a13231fe1fac32e44dc25f61f715425763fccd568cd1370980ca4808f74242ad93157d84cc561f31129425de7fc742b315989158e91522afb948fb3554d0c93bd8729476425750922a3fd09b3bee47492528e8ef3e4425deab909213fcf94064757)
(k 11 0x1194547b9ca868d18ac8c3bd863ecad395017f8fd70ca43bdc3211fa908ed8acc47f861c85de485db1d1198e8809db5947642394ff2027f9ef19948aebdc4794ef923a90bb472c064757))))))))

set_option maxHeartbeats 0 in
lemma subtree51 : ClosedState 218 (0x200000000000002200000a000004008000200000000000000000000, 0x8880800800003000000000000000000000000000) :=
(br 125
(k 7 0x15d4d435612888752249d7ccb49aa931d1925b85f5282b90ea54d8872955a444c93b5a321)
(br 152
(k 12 0x7aaccc38f71c27c9e38745a6c8f1f27882b926f93c54a45afca494d908bfaec243d896a2acf398f13d4f91514b59e73599961ed7e0debb10e37a751ed110e2f8ff14af9658f12feb7be51e24cf95fb7c335219a9fa5a55d7f9eea7)
(k 15 0xd17ca132d2a681a22a49db1d19ea690314a5dbe65a39e6a5359aac90937c73bb64237cbe37cd1659093b5660f19abb4df5f8ed0913c66adf478f93b4b2aa6b1bfd4f19)))

set_option maxHeartbeats 0 in
lemma subtree52 : ClosedState 218 (0x200000000000002000000a000004008000200080000000000000000, 0xa880800800003000000000000000000000000000) :=
(br 71
(br 152
(k 12 0xd137c345728c84997adf7cdd448d35295a2f7232386923d4bd24df2a6ae239e6a24ca51f28ccd5ee1cf19acdfc5e9c27ca06ac83794a50b45197bd1ca28df8c8d130c5954a88c24e63d4f94f85db45c239e4767)
(k 12 0x244c17ac6459deb1115351e36305cee10e770a221d4c55ec2461860c651b7acd48c9f21da6ac64b3be5ea4643455d52919525db7f1f3471a28cbdc274bb68986515db67708f72a67bdfc1cc5eb7ca9368a53b692384ed4458b6784cb44458649496b45c259e1323))
(br 89
(k 8 0xd51eaed13168965929212cb2d76892d9c98e1ce7031251a27fa132321273b390926b2d486fee7)
(br 77
(br 179
(k 13 0x78982bd3d4e71cf2117a679763aa2a768ff4d4f93b5114491128b19426ca70cb4608f5688ed39e423fc44982f5888e7176bd8483abfc3db9dc325142549fe294bd265e2285f20ae3aa04a51ea81983113fdc3311317f9cf23)
(k 13 0x1ff2537c98dad6314a3864a888ed132f71865252176b865a48c92b84f75e8e17a8e13e4f74854281dbc988ed14af91dae1969357aa0787073bfc5490260bd460d66322f612425595747ea1260d24c570884b84f91f28498270d347c9c284d94cd1f270a12a6bde5a2f4f914a7fb847ca9af71eaa49cf59988e74c4cd14273d6430632789ea39e62f79a87c9da70cb484af476b9e437f))
(k 11 0x1f53ad1126889ce2932d1c3257aa2430d09a49e2ad20650a22529214455a14970c947ccb5317a97c4470e213251ff2d486fe28511262f52fbec1c2a51c2ed96a6a42521132e72f4a3a622247d92b85de2f484bb4305197aa125d142202bd0f3113b509569cc314fa50b845e3b47aa62bd1da988889ea890a9216b2b992b84bee3))))

set_option maxHeartbeats 0 in
lemma subtree53 : ClosedState 218 (0x200000000000002000000a00000400a000200000000000000000000, 0xa880800800003000000000080000000000000000) :=
(br 119
(k 9 0x3f1f2849d4e126292a5a468de1cc67274a74cb44486929692d0fe223a9095eab49a9093864a1e5093e6623865af5)
(k 12 0xea4ccb47c94214a791ea7ca84becf0b626a91a620f991cc6eb6f2f8849924b5197cd96fe183190df8ccb484a232519e3acc43e66323b3bfc888bd908bd2747a9d6621ea2249d88921a4d345ca12bd2229992848aec9d0ce39a2442576bd0be752665afb1f2465327087dc94d1508732344d9a28ca662213240a6d195e926a726a968932f5be8f))

set_option maxHeartbeats 0 in
lemma subtree54 : ClosedState 218 (0x200000000000002000000a000004008000200000000000000000000, 0xa880800800003002000000080000000000000000) :=
(br 127
(br 179
(br 152
(k 11 0x2b422cdf2644f678990e70914a6493250a2cae324e1265093da6c3d4f61ec9e3d51937acc4583e8cb24d32e19291132cbd24e1227c7bb5afc3d9232b8932227b5f8d51f2cf0e6bd568812648527632a7)
(k 13 0x78911ae8cf444bd39d36598930f2bd53c642ba8b3b5095f876a124c9bf194d87b1cc849bd663d4ad17a52a6df72d26ab285e93226536265672db8864a6ca71ceb3a889960839ee299073538a29cd36bd1834d84844a84c10f64fb249917a4c9e4a5132e7888710f6499f430512cb0f62654944a32a7149968429ecc1a894da28e7516ba9b70c9429d2d568bf303494264b23))
(br 191
(br 152
(k 10 0x5a48add42feca819197cd4460575b8a6b4d14e294bd32536424c9398f946499658a77088539cb332c49a9dee24a84a94991fa3cb84429ec7c87970a4d7f5d)
(k 14 0x3e484b84849beaedc48ca127c9c34d15d8cd944269af70de3e5be02fd769b194cb2c3b60284acc1321ec9370d763257612bf15d8494d7cbec56aca3e509385653dd365fa2a8eccc575535ea9a136e717ebdb89532a34d0f3712caae8e7a99515769a9b29e32127192a3530fb49084dd6a64242f58b19aea6c3f69252519aea9dc3251f22b60225abad94a6da453d8c678913c57a2f4cb4cd763335))
(br 163
(k 10 0x65d8c8c9313843e4bd98ab6ea4c426597197b97c49531baa9caeade1c35db1832d325ed74ed9a8992f4b8d8d0944412763b896f8ca92a9b864a5ae62bf)
(k 15 0x1351f2575358089b2ce62126cb8cdd437bdc8e9199aa4637e621927ca62386328d1f26497275262991eeea7b92d1ea96bb525598e137c8ca65964b5254c5f65f2ba7683c632ed9a9119991125b4d1fb7122c6293b6b1c333988bd2a69a8cd546e2aea6531444266628caa6a4b864abf))))
(br 57
(br 152
(br 132
(k 7 0x5ac96a321ce992f6cf6507cc8477d9d7a6a85fd763aa6d6f4d)
(br 123
(k 7 0x53b8432d4aad197190ea679921bca524c8f70bd438499738e76796e9b)
(k 12 0x404fb3d45cbf4549faf919e709be7c91962d8c385527e8e71e2295528c932bd0757a9f6c94887ea65196284ca94d123cfd7c99c8c9f2264e1314f954852c04e115af9908498aebd384cf136b7789fa792463ed11b58fb1a270c0cef15a6899af91de26cd17cd9eca3bcf90b77cdd5830a57dc847d87a936752ec937c9df8715a7aa337f0b96fd9e9b2d)))
(br 150
(k 12 0x29b1917b210c980a328887533c44a65f2cd0fb3b642132fb88859bb6331d202404ea0a559b459ef51da6a89b5b88910288ae4c92846293677a44ea0ae9b19659c6532202ad0ae405ce9b5ec24548ed5c87512590899b39ee570ae4bb9c52952cf4d8448ae810aea5264931bd961d4931da68ace9f232689bd1e2249339c689bddee1)
(br 146
(k 10 0x72c74a8848bd59e2047b9da915e8739cb1d335331909b29cad5e99b21068b95ea2659b1115276839d73510f653d25fa10257122e713e8f29dee167a2d2424d5359485dee1172245922de9a12281574ef4c8a73f449a8aef7088f1ee9b13647bd42b93ead3bd7b09)
(k 9 0x11911139e32cd3d4a285cbc478c66ea1db211195e99ef1b1899445cb1d1590ada8d9de22cef1544e5889673be12222e58a87aa22cf2dc4253270b2c49a3c67a9e3333))))
(br 77
(br 61
(k 13 0x1f3311db1d2623de4ae10d1678574c85c565689da5770cb43ed32708993851d4c59f11192495c21932509e2bb459ef525a90a62928f567878a431d2cb31425f6134a519e5391c6711af422299649013d5116782fcb45cc445cbd5c23c4f50eafb1eaed42492b85235e8fc13c571da2b91d32474f514b315e8c113268cc4689332d075968fdc3030b3a065488cae242853348ee7)
(br 91
(k 9 0xbd4b47517a1e48a9d47e33c5e99e6d1ea3d662849e28a9d4ae8b1ea4c57a3d43dd33318a88499b2519b2d19b2125a90c74739157bcc6fe67)
(k 12 0x7ba2d024c4e2bd05da34da4b531494e2e10e14c43b4f75ea2cda33870c54f111a6140ca9244e29921252896c2491cc5924951d1727ccc5095e92d14f311fa8a9ef25709d45e9be2f437c5e8fcea53478750ea99338bd21275264aee708ea62bd2b87c9ea531e27ca225e9ea3312537c993a8fcbecf)))
(k 10 0x294e133c1eee1928e34c8e1475da9f13164865c6532678a74952d11e65c65c26f172465c21de991da10aed719dee1968a73b47794ee126277a64cf88876b8c708998ea62ef172a75e9ec529924c99e1ea66c451919e7ccc4768b97dc853e474b91aa334ea4c99f2d19a5cc443b4ea67bd4279e23091d2e4ea53af4f763))))

set_option maxHeartbeats 0 in
lemma subtree55 : ClosedState 218 (0x2000000000000020000002080004008800200000000000000000000, 0x8880808800003000000000000000000000000000) :=
(br 163
(k 12 0x2327ec9458e4b092825564a048af63335283257bc543c6ba1fa99384aba09553f64a3c5da2bb19076a7e4aa9454f17b8488c55499a4bc243b55d8cbc6c72d15d9a8a0dd551109baaa3711f2465c35d302b89493e65aa0d8e4b1b19222a86cb5c278886cb5154c496c248aa3af15e9093c526425ce4b4e73c62333)
(br 187
(k 13 0x2534b58c8ea6294dac8ca2a788f1456621c2c996bb4545925562a5554515a64cb44663a0ce35af4ab2259351819eeb1c942ad4d4c4a8a9a536ab2581866c9529b1c244a51156915648a693164c95112631d819153c48ec466b33)
(br 179
(k 16 0x10af74254b2821565ec66ba1d4ab2f529968ab354bd51496a534bb8ab48a8fd2baa285e956449ad454c6a3034264a594a4a623b525a8d4c7bd0419c13a6b489be063b69771968bd39d2d91896a4b6f22a96d2e52c925a5c4e1544a0bf427d49a6c264a42478a12ad94d8ca28c946531a88ed969298a8ed4d4a8a97314a5e258e131d)
(k 12 0x9d96a3b314a42b4c998888d5488b242b5e28b968fd454709f32d91d747ba2a988c99692d918ad9492d54515112f18ed0456a6291931262c9969153c63aed0a0d4d4518264d755514164d46ea4a489a52c95562a3e45c9124cb847ca52ad1c2526a222682c97e9193e4b9152e125aaeab4a0d8def25222a085eab4c99485c993314460608996a52ad1131d58de333))))

set_option maxHeartbeats 0 in
lemma subtree56 : ClosedState 218 (0x2000000000000020000002080004008000200000000000000000000, 0x8880808800003000800000000000000000000000) :=
(br 83
(k 10 0x1254d52926a94c6498a5258e32972c62f666fb064ca4cb2f637232524c52956911524bcc0e334b1352c73b8c8ad948516132528b297d878c648ecc4395368c9112f55b29a5817b01475e27ed2e47671c29d91d4c5194b850a225eccdf747)
(br 119
(br 86
(k 8 0x504a0c745285f5c9132d24a2e65b110752249d12e429e2ab96be49288996c243062a78a126785f448f94253b29)
(k 14 0x4545c8b97882cd325c9427584c7478a223b57222b11126f11e28aae4a64745de368e94e12911154c899889335c957848b918252d735794b94426361e266cb68e22b1128a16e4c94ab0bec52d065a1ac5f45bc42965a55d67a0c263a183292530913261a1252a971172a244b6aa266f18e892c444cd415cca5caf5))
(br 179
(br 89
(k 10 0x4744255b294648c84ea82ad9284ccb63b0308ed0472c94ed9688cc26ae24a266329495dee4652547606e70e54544d9414955b2db789b1da84ab442c66af23)
(br 77
(k 13 0x1bf2d4a4769be4ca6294b242e4f9324ea6797a435321e244b0cdf2645c9830d94b9488a323c66a988e53c496b7e531d24a3951d2a252d8315424569cb459485293244461bc4ea5f1ca489e23995c7b05b9d4a52f49917260ca4f972d2e5afb2121cdca394fd425032b90ee70f13e65a848fd45592455098e8f121295305cb23)
(br 101
(k 11 0x16340496a131d20284c8c2ad254888a9fa84c953e213298088a85f96aae3a91a244fa0240c54cb63af524a948f99686b73854cc50125af94245594b293792d25a92a53097da46ad)
(k 12 0x458752248727cb74b12a8c8a156c8c3787d21c892d8f51fa2651d8a9e28945aac4a52d0e58aa5b2525b57558f71195cb7dce17264a524c5fa4c52978b0c7ed04809e29aa62514ad94a32dfa59ac2e65a4a494a23151f2609e28883dadec32d44929253151e294cb5ea17227ca52025363ab7222ab44844bc5ea3e49d56cb44495a88a2a84c942adbe788c98aa12454f17a9451153c4af4b56ca4d6fb))))
(br 191
(br 125
(k 9 0x3e57519a3c50d1e35d89dbcb1c242635d52529b7c545088ea124c62abd0c93c47f134d87ca5284af494cb55a505314a5eb33)
(k 13 0x12d57492a5357070c951dbabd49691d7a85c65a3b5412666b575455d8ca52cb0f599c4c4ed4d1c24cb3484a953115a4894a66cd6324b4f14263a3d4ad94864a6a2caf1aecb5571f29486b3d4ad78cce26ab0b96f941575ee464fd3dc76c6c54e3309658fd42492a52f740d662127ea362b4e57ba06571fa395093f4e6549258199c80a1d36e7))
(br 47
(br 163
(k 8 0x56a32cb44c7093230d361833389a5c1523c4e5445133389aac8a889dbc8ea2a8893644dde66fb)
(br 187
(k 14 0x12d113291f294a3b333b496a523b4df9ac044d5da40dbf191da70cc46f87561a5c4b4bd768e12f4f792c8c9aaa2494972ae5a7b898be46fcd696252df15725ab8ab1caf91f280cd667130e53b6ae818a1132ed9192eb30911c28d2329937856a34358994ea448955b2c19329a594b789f24cd4b11d4a5e3639a8809f294a6c8925244bd5cafb)
(br 171
(k 11 0x11d2caa0cb430de280901476333522a9a8f1405ca86ca4475194a4876f986971428a84cc05ca788e57bc8c45880a6c8e93b1924a76ab4a19192eb3232464f94a55a46cad9191d2527c9e2ad55b2c15ae594a5a3dc61a249b4648ca527cab6464a46f98647541387172d4cd2e574f11f2948f944b955713)
(br 125
(k 8 0x4b4183298e8c9446ab150ba6595d91912f123a405413e65a9194192895136bd3d652e5)
(k 12 0x30cb31fa3962a37cc396a6713046c66ea4d52d1cb250894a5ca7cccc396d2aaa3220278a24e196d7626ab0f1385014495a2b5660eac93e49923a8096d362b44a4f956c4c9b5091925aad22a495ca7ba6d7a27d012b597230ed4d63a436aa475012b5e22b5fa26a3261b2d6f9151be4ca831d0b92661b2948dca819331332926239666f92663252996c34445013e6666fcd6274b)))))
(k 14 0x25a73dbc5595d73ccc8ca22948e555d5c37d093590e2de871cc4f9ad5623280855be55b2d1c31515abb8ad92c24668752b501ab9534d6ef1b15b293788adbc2b6ae4b4c1b79be46cb26aab9310ea76cb484ca5ce21276d5c3862a969db6f91acc424ae43872a128ad5c649ee728a0b262b6f91a6cb183e51196a536321288935b09114a6c733bb894b943e51166cb472c56defb))))))

set_option maxHeartbeats 0 in
lemma subtree57 : ClosedState 218 (0x2000000000000020000002000004008000200000000000000000000, 0x8880808880003000000000000000000000000000) :=
(br 163
(br 119
(br 67
(k 10 0x2622f5113864715131385092b5569183c51284aad2388c842ada20b7877185ec255b2d0ab968e11c25b2ae4303)
(k 11 0x1214444c9c20eab95bcb44464296aac90b9c5293138c895b896a2b3122238c8978c75321ec8acc57a2fce3708f11532114b3125ae15597c2ace12f62a2ace790915156adab8a124cbd24284b9e671325a495150674495b2d7d890a662b65b4d1a2e13784852d4497c6f558a0dbd2104499c8fb7cb646c3))
(br 111
(k 12 0x1254cd6311ec324223c4ca6e32918f90bf7ca4ca139c7d97ebd92c24998ed17ef99693329b03061d9d7b2d4d632324ed10ebd27c4397acb9087da6465aac2fde27daf62a3f417d5a5fcb45e99653c8647311ca78a120d76796896a06991f65baf45ea0665aacbe6182fa65371d135988738fb2fce72f6e255c264a3c63a454f925a73c0c4b6ce9abc63217eabcb42ecbd7c909245db193c6433b)
(k 11 0x2269d85ec250efb1c243c8c4257a4c43acb525709094ce2640c818f7969fb6f9db9c3f4cb212fb23e761f6486df338985ec8c4c6468f11598a12fb7ba7c2a53684819c75a0b84997e8992144cb2c5e8429be5ae110a8492d7097a15c67738e722b093da6c22a48c664a11537a659622a9f24a935e8aec950d73c4c1db6990a4a344ed0e1aec949091522aed9889978d9d5b96cedeebf)))
(br 123
(br 183
(br 145
(k 9 0x5745fc8470a26c91f25e8bd5c8f9488f924ab9a28e71f32d989454b4aba8aa8abb2570dc4928a113ebd39e26e5)
(br 125
(k 7 0x1e32d0bd2942fb26772116e528a5172ed4f89f4c87ac552164cc42e59252949739df29)
(k 11 0xb79695aef1194a5ea969966f1318ca524644db864a4f898a82345c3251c276a82304bd26b13514e192c64928e5a0ca51ee724a20665a96622f44f9932d709257a93639d351c25e9932d19256ca47086f52926294bd568e12f53f2589870c942a5daa0c8490a8b29252504ed90b241c32d9285eae652192e12e643719d92524aa0a8b2909dbc6fa8c82ee4b3ba0c86c6bf)))
(br 171
(k 9 0x7521c932269f0f594a3249492acc94a42266322b5193864a9b73a46cf0bb5b9093852934492a52f52b456c4cdeef)
(k 12 0x1cc648de17a2ee5ae124a96a66f53d9369d8465297a8fc2ec911fa4c5c9c24c529659ea4a6766f14598a6a1be4294b9ec6bf1f6484709ea5ec953b5fa7c384de3d56e56894bd494af5ca486c6ef1ea4a519478569932d11594a32f5898732cc3795d35c4c264ae9b7385e9cf1326e46cf)))
(br 119
(br 171
(br 137
(k 11 0xdf3462a9286f99a42505294465abb0d149622304b9172f524a2ac93738ded194b942a4b90ea990ab619be4ca265a25ce7999332832d7a941132709ce0d6892a5572d68c74339ce17d562acdead)
(br 97
(k 12 0x8a90999c7484875264891124cd05490ea6891256c263a2b6232d25a5662a2ae1325111968b3cb468913098e9093d4ac8b6558ded10a514b11a595689728aca8b4b18245aac454bb5092d424e66f56ca42ae6a224b98e8bb4765212937aec94b943786f55c75a2071558ea5f0ea6710a1d529509bd5b21)
(k 11 0x88cb484c94212abb1c848aa42384d13d65abb22a4a467789334a494b4642112993b4df3d473942668995b844adca155b465a0c53a942ab112b712d49556d184c744b8de4852d678c11eb2d1130955ab43e59a2edc24cd2d1c3251caa0a67297a897242949c26f11294aac969e2f50f65e99e55ab63a5f)))
(br 114
(k 15 0x149454172a52f444a644cd054996a46f122a44c47512c396c4444ede19e559264c94ad10e729b8768c745c9a2f5968cf39cbd0d130d722acb778bd69617af13068b290754a5723459e24a8923a47652d1738894a51d23b1114e4a4fa44493448a51bd5b4961c846199e1a25cca5ea5e91d4852973ccc2f64a39e6709)
(br 142
(k 12 0xac8f545ac6f12eb1512978d14584c3c3aea0e6a0b9ec72102ae06c3b445cb7d33398e715649b445bb7d3389870bb4908f1a0a2379526c6282f1485111263a91144a645b8e137ae5490de5bca5872d1ce15abd39cb7399334b496d158709)
(k 11 0x1251267390938e23211e2a2a12909090d5448eaf118684d265a30e664cd2126a44c94c254b2dbf9250a596a2321b1ab494a0699a2a909254ce121be76d2c6796e55c4c2ace63b4b72d8dec3969092824d65a73c86c6bb))))
(br 111
(br 137
(k 10 0x991333321290a8a30ca5265cb290b78ea6623ad529426e3ab7968d126ca516e52c04bb394ad9488e9ca5697c43a3e46f1)
(k 11 0x1159da3b19485090cb66847ae5453365a29e421224fb44e32aaad84be44ecf9928569e642325451922766b3b8c921137198e82f51d2b49b73c9613030e5a28bd9da122e4bd0cf47840932b74dd9d3511e4dc363af126a142c3426424b545135143214db0c5298a486aa38c9b2b68b099489924c4cb2c78a5a849868f0757390d1cf215ba6e3b01))
(k 7 0x24a21d3b90b8c4cc96c250135c4c96a4a24b035991b485254db3c899014a6664955d23aed8d894952aedfe12213252764dc76068f)))))

set_option maxHeartbeats 0 in
lemma subtree58 : ClosedState 218 (0x2000000000000000008022000004008000200000000000000000000, 0x20880800800003000000000000000000000000000) :=
(br 103
(k 9 0x649c288bf44fd4b8897af921294992aabd496aa2445312235134c6fcb6963447a97b0937e7e37e8b01)
(br 111
(k 10 0x15a52d7664bf44894b59d76355292f55a39cbd64bec44479425222f46192d2f54b2956bc473a0a4d461a54738fb39cbf245164ed153214b2d514a9957a2d065301)
(br 159
(k 10 0x5ea5afb2420916acb4bd849092f5f34d1675fe8296bf4689f6848fda0bd4909eb11)
(k 12 0x3243d522738f14054a51dc23d4fd649bc699ce871f6c30d528e80a1cc3698f528ec305bada1df626b472bb4173dfc3a8cb445122f5117c8aad35451f3411f254cd5ea4d456af4b390d4d68ecb26af57d875212609ac4966aa0dfc99a3dce9f1213d4f94f8fd266a9bd4de4a541212a0a2355147848eb050ab3b91637c05cebf))))

set_option maxHeartbeats 0 in
lemma subtree59 : ClosedState 218 (0x2000000000000000000022000004008000200000000000000000000, 0x20888800800003000000000000000000000000000) :=
(br 159
(br 136
(br 152
(k 8 0x4cbec2f49921c9f7db7c4d4c54fa8e808992e6aafd2ba2fc7da46ab09)
(k 11 0x26ae50bad05fb230a12cdfe172df425fa212bb132e5778b8b0cd52f4992adf72d1f2434df425de295357dc84619a26fa665050929ae59187da7cc91f66fc04618bd6f8ef68b965a504df19ef9192fb1caa398aef908971a2e51dedf8ed9c05fb7e8309918b9264892755d2ae2e4977fb7c4c8bd5c922fb123099694119ef910948a82ef122156c94ebee4355))
(br 126
(k 11 0x10921264d0438c2f8d6d14f8a513e28556f9568c9424df3ec64d06433b3d4689f6a09213ec809aa4053264b4541428e1324fb193410f3094b8a535480a644854a4d9fea0b25be404ff18a56a0264d05532d)
(br 111
(k 11 0x1314248e96e529196a9332d2128ca435723284af410f2d848569532113152a47095e848509b08eebd13f3b64bec326628cbfcab88eb3c67a94c92665b01)
(k 9 0x1197f9de3fe47151211c32d698ef55a46a909930d0996a423be66972321a3194065a17b2d48e12152f72aeef3e642424465fe9323284af4f512e549093d44cc04e5b0cb5834d2624c5199681772d54cc5198a8f93447c95777cce422622ec37aa65af73d44ee622a4bb9692da6bee12d5))))
(br 163
(br 119
(k 12 0x2ceb5aae0937095757909577bc948a9457b915a5cc48a8ab156e790cd4928f14546f6a8bf498585551de428cb0cb72326fab9193ecbf5e9252649d2127513289242608c192b85cf33)
(br 127
(k 10 0x22a7ecd454de204fafd329dd2dfa3ec5e9ce65dae2b311417e9414662b2507ccc5aa0eee54c6225564b33)
(k 10 0xfb5e9ac5e97ca5a660decb0f792a666bb39572420fafb8ac96fee72324cd411334d57b1969884a82bd7da464645052570a33152621c25ec564b0924a88919202e5b7ccdce8f26292899a4a98a64ab659332322b72145683255e8486c2adda676425332421d66248484cc5aa242852831592bddcebf)))
(br 171
(br 153
(k 14 0x55a7c2838f3595d47b9c5bd9763d772324a5195eb945e8bd2de5a9778852c05cedf29aa08789f2abbf81a64b9570d44943612baf51f2ad2f8e5434974d8e54345e9863c56e4ab4c9711172a1aab3bbfc3fcb7a5878a428c976b74b872ca521505ceef)
(br 157
(k 10 0x384c992c550948492a3a84a3c39e4a2ac5f23d3ef708913699888ad326821616092d5b55556d76523dce51922b6528cc564aff1fe23a232bd7285f96d2c4657a1371d5ba5de2df)
(br 160
(k 11 0x1210bb96a42ef1e259d7996bfc3c4296ceadc065adf0455422ba8a9d56686d84197014765a2b51d8ad9d557f9bf23)
(k 13 0x1ce16794a949915ab09d43a90ed515a8caf42957659e3ab778b7c13a3a8e544b0cae875b0a32991e28cb7cbe1864cb942647daebc488a021ade28cb7ceeff06fbc4ea2ac3b8ceb75d9291d4948ea7fa9452aac9498abd0c32ad1262a65ca1bf294845c93311aabbc7f8f16f878bfc225e2ef1292660217a4c97c6a9295e932a123ab778b7e5a9288727ce715594bfc4249956cb8d852978b7e4745))))
(br 127
(br 153
(k 11 0x222475154b494d944a5ca86cec395159498371b0d2c5d5be4a4f9928b2ae2f1404f9b0d1488a029a9be12d98d75e2224b947455c44b4c043d4bd7d956f90bd809e25c83b8d689559832972d344066a988b0c4525a88f13e51d26b01112569423e4b9304ab35936254ab3bb969b77)
(br 157
(k 10 0x2c288cb44465b31262fb22294a3232662df098cb6a632561a2c941926f39ea62b4e5a6929aa8b4a62a0d4d558a9253c47b9caf946529a284a5caa09117d9314a5196f97e9767)
(br 165
(br 187
(k 10 0x1e34d15b1109988d4c88bbc88d7437d928cdb47ea9ab5856c46ba25280d35117d830cef0126cad465bf670998086fc069a464ad1336d1325cd56228a9557ecd4535e28a9fb31)
(k 14 0x29a509f6252fb77911384c91ca64ca61a4042fcef5c94dbcc44435bf29aaadb2d1196f9113f6ab3510d6f95378a2a2b5fb3107ad3511456529a8fd4566233c4750137c64bf5114492938444b25ea0c944b0cdf8c850a245297a64a2cdf5697c2b83f39cd619c88b941d5864c9bec92da6c2ad32648992dcab448c94e8fd919de5b67))
(k 5 0x7ca03350c998d143265b41))))
(k 11 0x5ee9b2d01d65af1569213c5153d40eb2d78ab6aa24aa696d2f44ca44a588cb49084ccb6233572d2c9290925ce76797a0e592b3cb739e962f6833312da695d4968aa08fd0bdb7d36a628b2523a7e8d14269a22a54da52d5164acf2c25d9ca193211faa6cb5a21bc9f7d81f291b4c84908bb70cb47cd164b6f9d9411252f5de67d143ecab4f8a967d4666f7)))))

set_option maxHeartbeats 0 in
lemma subtree60 : ClosedState 218 (0x2000000000000000000002020004008000200000000000000000000, 0x20880820800003000000000000000000000000000) :=
(br 159
(br 136
(k 10 0x276ac9232d277211924cb347f891132cdac94732490a7e7767276ac8f5b38fd45652426464ed0990d24848698ed5ccec2753227572ff1228ac265a426435525a2df555862a17361176d1172555925853315ba92d456b24ec61a1c992ad9b31)
(br 126
(k 11 0x48529252739219db24968872e4a530cf59492d90d6c09973c24c9a0a4696a4355052c04c99390114a5c8c34d8812db417ab26522e4ab1825c93ec3172c915264a9643491297aa5a26435a7dce265295587ac3d016a8b92654b31)
(br 111
(k 10 0xab32494bfc25b6329b7b55c9c909f248593452529092d93d9c80a123e509918c98a901969754b4bd90d544068a4066a96884c06524ee435b1323444cc15ce2665a3e5094157a42545949092e42f5224fa64356eaacb262a4b4bd14a6493f3b09faccce4331)
(k 9 0x94af484a5a2f64294a4e7ad2440456cc64e1eaf743e521db314a4409426887598be65a48c98ca45269a18a912ec489d6c32d84861ca42a499689933113273a5a4c52db5c262ad5))))
(br 147
(br 111
(br 179
(k 9 0x50501545091e299a8aa0a12bd156cb156ada824068a50529a5cb4b1a3a6488ea5296aeaf1426ab3b)
(k 12 0x26aa6d8ca2d2cb5d1ca294b9692920258ccb4ee1341ae8d11fa96c0452d6b96bc66a90d542972d28f457ca4325316566f6b58e74b696254659a256aaec7312629a9291c731485095e94551d3565880d1494a033573894d7535486765652905ed361294d748793e27cab294bd568a5a8ea580be480cd65b5b))
(br 79
(k 10 0x4754107978cd5590d76711d4d4a59dc844cc1490a1278885688ad60890b4448bc47f86bb3c25961494d512f116eb3c24a4b05eb4d1ea569722ec89275922a5f24ec5ea8e9dbe47c961306b34913b5358367848b913b73a2465a76ad90c942254a1a2992965a658750ea8f738a52cf099d935325eafd)
(br 135
(k 10 0x1299ad542766b311094d521988f5294908529dde27aadc719eac1a4d34252a6cc6ba9a8949dcc332692fd2b2aea6a534acd26122f64325)
(k 12 0x3d482a44948ea82a76a5129a49ea21aa4bf676c928e649fa92a1a244fda49474ec948c92e4ea5ed26fee7192688569d65a073468ea3f23b05508c10e6ad5e8f125aa4bf4eec329273a8e3e5013c5da212911f284ab4425aa295fb01ada1c98887264a5a8ec11e2569927ca03451e284cec438c12129127b2ec24c509149789f284a451d262ada68c114d84a451d1f2ad292a2a8ea09099db264aff))))
(br 163
(br 145
(k 7 0x11e2f90e61a7c788f1988acc5622ef0f64b54525b1d1a3312f8cd424a89a256cc50edf)
(br 146
(k 11 0x18622a7ba1a994d935435721371564cc4296c1132cd87889264b99693309961d64a4cc53b8ac44a29ca10a54bfc2f5724d89d2f54adf96be417aef526c61ff6329a3e50e5597aad26c7cb8e5a0a2d9dbe29c777fd8e764ec5499aff26e6709)
(br 142
(k 9 0x2acef56c404d1a6d248a8f7a4a1b310f14c5de26ece2f41ef6154b2d1186ccc6f8ff658c3888d5262df1e28ac457a1fecb37c7899b1155cd478a125269a4c5be59e233b)
(k 11 0x1010ff335f284a636b122a48ad9893156d673360259d5b526134d1aa61bf49d9fe1362ad12568892b572ff15d59ed6122ef3fef709aa8438ea4cd94cb15a9f2f6ef1762653a1329b3ac366311212265092e6225851134c56542969095ea22c398864cc42b2b926e93110992f536212bd17a55c44e77fd866715))))
(br 157
(k 11 0x1fa2e4a9929211a331494be2e3314951d1934914a649bc92a7d1f6f29245662514cd92848aab1128aaa89f2b55588a2a28b6384c94929924955b29b3bfc7e87cdbd7f29eb2a58f95fcaea436fa684a5f37faa82f4ed909297e9591a252c86236fa48296434d0874a5f2a494d90dfeb70f)
(br 153
(k 11 0xa1524bd39c84c96ceef0bd988b7acf498884a6ff5d2c7552df49a685ebd4988b933622848b3d454b5259273060c45095e9112a2a2af47aa634964894a12bd212a5145ae931a4b24ae575494c4524bd649ed6e9b92c3c1254469377ba94d444989f217331a68e74468249511a4dd6de07ad26224a531a68e54451522a7298329b0dbca4dde96ff)
(k 8 0xef1317bdbc30d25a48f523b1123a7ed25259a9113d44957a7aa227327e634b))))))

set_option maxHeartbeats 0 in
lemma subtree61 : ClosedState 218 (0x2000000000000000000002000804008000200000000000000000000, 0x20880820820003000000000000000000000000000) :=
(br 163
(br 146
(br 132
(k 11 0x17b2c6f710f2fd2643d422fd7a73ccc619f25354a1529321c3350ec50bb62a945d9d5c226cbf334a94c8bb54d63558ad2c6bf0915da6d7b2d)
(k 14 0xf934545484a28f9304a92f49996a4221a7ba662a9b266284d13048ca665a908998a92d4844cc56623e68ac313225a998cb348c9caa2c74445198abfc60a8a2a65a33498b05450bbac952a484dd9e332d878c12a444b14244c125aa0aa6c749186499cf33908e7262136739b45f93691136889cec1aca64509265e85d9275996aa4608915e8b34cc662ae1))
(br 152
(k 12 0x8ebc5211ce54a32a5c545264252e2b6b23a4b5191264b5095eafc2a63a8caac4244cbe6eb0fb28bd40d2d8692d25b5b91b7c84a66878f1305095e88797591c869242490b06065ecab52cadc3d230f93450a78952d523284ace91b7c3ab065b4d21e13ad12ec21d72618e121cab68933031422f5724c8a548cf2df9687540cbb8486190eab1a25f89b2fcd14cb862b11)
(k 11 0x11d4b4b0a9b23054972df5368a4b54d356b239e3b2124638444c74a0ae642132ff112c396c444266639c7f986ab0549cad18ed365a29a55c7430ca5a6957091822ec76a1622e190870a3b4d15d23b159fc46474923a212bd213036f92d20a709bce72b74b0776192d2faaeae10990d24a4cd478a3a476b6356932da68e52cea5cd4386963fc4c89155c742650a529124e9dae1b3cb62319)))
(br 153
(br 77
(k 10 0xaaa4a5bd5c9499e5b9454c6e2515cb6724a465499f95547472a3b25b3c8c33afc4851b6785e9431d5ba5c305c25e83c4ea5f24a67618d13045365a1d57b310c19890992a856f0f)
(k 12 0x23a7a8479731d8c90533d5b570ad92d9c7fafc23eaee716723284d4c29ecea9b864b0f2624c5559294d16f49bf8988e790b5498b7e7e292b733ce7b7870c944cc645ba5ca4aaae7ab8ad3957f0c172c352523b317f94c739861f284c6d257f8829c26fb18b3a5c7fafc5c9526f9aaa6cc46faaf19073b868a84c963a142b717260b0d4b39dca6b))
(br 159
(br 152
(k 9 0x4851d2b70f08aa32bd1565ecb5764b63adf2829a9dab28e1213658785597c5ba6d7617355335218ec6c4765a2642fd325cc745caee2a848aecb4539864c89968c561f11)
(br 164
(k 12 0x1865d9418ec54445870f1a2514a5bfd82e50bd72929475aa284e128250c2472b4487b069b2d0e5a6a363948ec56232305b9574111a499aa5288da4556d13b63a24c529aa88b45413b5c2122d522ac11827695711618e5294a9304a0a9a70c6c4bc461321)
(k 12 0x1cb3548c88a1e4d541212bd445cb8b1aa88acc37d768794572a462e4c19a8df9692d889b44461e3350972a644b69a55c68cb5be396231d111969119092d4a52146c90c457648460ca47fc45ca4a52115590c463b0d)))
(br 145
(k 9 0x12926b590e192d244953731125a4a62b78a2c961f5306fa9b3187d6c96aaa8e887a5b3123b4188898c3cbaaba88c84a0c0c8e8d143e632da690343ce5454988e5a5cb4a5ace4b67)
(k 11 0x8ccd53124aa48cd9ac3c24abb70a3a7f8ed2aa476b729a28a48e13364b630ea8e92e52529495ce9b0e13364affa08a4bd490c748c9f2cd292aaa4aff9ad5c2522f549293297a9c29b3feae149315c32516655460a2349619ce2225ec64525eb25b3cd426cc339c40cf54453a62a1dc2444b1acf2539cc61f4b)))))

set_option maxHeartbeats 0 in
lemma subtree62 : ClosedState 218 (0x2000000000000000000002000024008000200000000000000000000, 0x20880820820803000000000000000000000000000) :=
(br 147
(br 146
(k 11 0x3243e676df0f515b2dadb3c1da7c97a9143856a3af567b4c709824248756884ced925e9532b35b67b9c3b68e1f2990aea43099db24a08c9969ea292f59db84de5ed5317a70d6c525c290a133b73afc88a127085e9f6423855d12d708478eae112d70bb6b3492b2aecc521ad8e13d4112e1a4a6a90bb6c70f)
(br 152
(k 11 0x39cbd444ed21288929738df5e9daad12d1f2bfada226fb247094a4c8a5266822ca5959e5957f5b8da22265bf011ce5e99229b5b67a7e6f8ed37c4c992709bc7eb9d7f630e79f911534a0b84bd5f8bd6fd1c5e90951e22565350baa9dc3477e963292525fa384a57ad6e9b0f)
(br 134
(k 8 0x324cf1f248899809033e5935d1929aa8e9fb4452891438aad367e4457eed13f51d7edf)
(k 11 0x324df410c9a09415361276cb487aa484911768ed1c28b738a53248d9fae137afcb48fd878bd385534d58396837a94bd0edbfab2871fb3f1c24249d52afe824fc4b5facf2fc88c3ece54c5ea1e294bd5f9bf4723a37e5b3f1c26493246dda4a5bf451fa6fcd6b64446f94b291c287236324a54d552cf2360de3da957e295294d552990dfa2a7e284dfa0adc506ea90af6ab01))))
(br 159
(k 11 0x1c2a6cb43f6832929a8d8df8e8df0ea769558ec244b592cd908b755ca0a1e7321e73a6ca0d2653011291fb211931b70864c85296684b99b1b37e3b0d2424b4f5848992f47097af560876a52e1424f5076d859272cee3625cbd11d76cec8e91d649f22e5da5ecb5bf1913b90a5a19f2d808bd2433b4b5da0b94f9c32109f549724c90f70c5480a1f297e8b2aab7712e2b7653861e1ddce9b4ee3731)
(br 163
(br 152
(k 11 0x2769f276bf08796a4217a649ec935392dcb92d65cde5450916e64c84528a51d56e2e5da64cb52e14acb444529932d0b9908b996af496a433b5fb7c609728293240505648df4957a1fab5a9cd10a97ec95c30f)
(k 11 0x43a9b0947488a1e17d7ee10e1688c5475da848b721cbd6fc646489b70c346686faf63b350bf8d9fa9091b0dead97e17f2d487164d52156d8a5145ecb6ce47b7e333b13648484a42bf0bf90dbe7642490cec9d8b9969bc96a129dafdbe1c2fd0a970bb61f25))
(k 6 0xf5426928f24a243254f84f88f64a5cbfc95bf3b))))

set_option maxHeartbeats 0 in
lemma subtree63 : ClosedState 218 (0x2000000000020000000002000004008000200000000000000000000, 0x20880820820823000000000000000000000000000) :=
(br 95
(br 147
(k 10 0x40476bd47cc947c9da3e65a3e64a3860210948b543aa4aa57a9bc7a8e13d47abe64a9f1da7c8f13b4f99699617a96be64a06f1ed4b2d80b7c689da4ee124fc48b7c4cbf6020a5809ac608df649723f5054c9d662292e14243acc64ae7)
(k 11 0x2622032d6f873cc5fb3f0b1a3abd929314b61e262cb24a98af44c57a2f6c72d12d928cb98bdc46e329287ed8e62e7a39311cefd13194b7e7e4b28e24a0ea8532e62577b846e32514969eee14264a424fd3de63470753391b3f4af3f73a6ca39199f93143e9a3b4b1d1d0f1da4552158e8e3e61f316f8f939cb185064363476dea3bde4b3b))
(br 83
(k 12 0x187271e2212ad474c97ab3c35919498914c5193e4fd070c9d22f50d58ebdcde3f47ebd59f3f084c8476cfe624fc2e5e3478c9254c4769e327a590951ca38bd98c9e46df24e121a6cee320dee124c4fd3b37bdc7c8f649b7c3464e9d9e27e8fd7ab3e621eb3151c7ac9e4b0f)
(br 89
(k 12 0x80a1c2632d91bdc23a98a12754d90e4256f9d892a127593b9c3848cbb5a63b47ea4e2a50ef52129385690f2949dfae737cfc80868ced239887ca32f54243d65aeda687a9ee878d898c8c98d2c98d1c82931275eb2792c3c938993461a12343d369921ed1988939e27bcc44d9a30d50893c249389998bf5ce21f3b1a284cfc688914050f32613277a859e46f714b739eb0f0a4c25ce25ac97ac9e4acf)
(k 10 0x13b3dc9da634710f271254c4928ad98bb4f12122253268c0468a4a84bd64e9f11e24b0943862c853515673c96764852d4ec96ac64dcc68e4a5251a23b55b3113555c064edf092b848c8573e53731a39451a331494a4a9af59386f9a331466770f))))

set_option maxHeartbeats 0 in
lemma subtree64 : ClosedState 218 (0x2000000000000000000002000004008000200000000000000000000, 0x20020880820820823000000000000000000000000000) :=
(br 101
(br 179
(br 147
(k 11 0x1095ebd4989beab202919be871a280a627e9097a85e9c28f21cdf76a7c568a591a1e21b632b494c750109e7315a809dd563b4ab4f8f52250958c9f246ad15691c050eff)
(br 157
(k 9 0x14a6f090a94debf21a98a4ae70bf2adf27687ccb662df1414a61a17e424a956c56624b47e8e18aa129f0e17ea2a84d5496d1c96929385fa84d8e4aff)
(br 153
(k 8 0x10d2533128f255fbdc86a4a3b4f926e62df02f8e64ddad11988609c2f540e4b0f)
(k 12 0x708df7fa3b2d484a287fd8e5b0d1366893e12152bdc90a5b6326d7e14154933157f92115a4d9a22f6c72d6f8379c2d11fe7c97e4d8bab85a36b87cc43b62a90a8a1fe3fdc3154847084cafdf345a089b58cbf15358dc2889f2ff0f9b1b7e5a3fc7eb861f252c6ab9250fd68a4b31879574347c90f70c9486a4b3516396a1a80d048e96f96cc5ff23))))
(br 147
(k 11 0x2ad524ccd4aed0481a6a90d1cab847b9c0eb555faac87b1a6613ba0dd5eb4926639cf19d8ab39e8e38455aa45fa649dd6529aa8999dabfa4c3427ed626adf21c69a7ca495d4d682e7b187734ce72d699afe8f31)
(k 10 0x4d48cd05ff5711d8c9ee2d73115d98d34535ea5296b70d261f3315623d0d73827d8b194348acc5fe0dfaca92a68e7b1cc4a4ab2a6c661f3b152aaa42132a4cb5338e91d3fc73cee1a3c5153351d1da6fcb41ee66d863b331bf3b8c8f74cca9a932d20699a5b191be998e121da6464499369973c54244a526c876fc866347)))
(br 89
(br 146
(k 13 0xf55147acc433dee87915131b7cb4304e54263a4b55b577fc8c0c92b61303679092fc4e9827e9198a8f996a12ad22a4c9155748ad25ce4552d4257ec928a39b95ff3b103276ff5fa1f270994edce1cebf43dee142889559d9c273c5450941385cef707570856b4c70afce7bd8bf295ef2d43dff47)
(br 140
(k 9 0x14722a4b6133f1351933b7f8e139c455da4b51d84b567f5713b7f884bd67e0d596a76ff40e8e52e1f4d12d7f8e59f84cd754713167d2e1f11)
(k 10 0x12d27f291928ea1e2230f67c9c4451d28a43dff2911d73c867e0ff88cb521a3896b8439e7f0927f1d0adabbfe462dce140c60a8aff1ea818ada2b3e4f0127e475237f909738e149cff1159fb9ed633ca52ec3d4e79fc04a5c3dfa3dd4749d0fa68bf51d271ea808fd34d9e404997f915739db3f1cea38d1a5c3e2331)))
(br 77
(k 11 0x133042cc5aa7e85eccd3b92bdc7683b66284d1e224c4f99d80aebd5485742c953b2762f87ca13255ed1dee7b262223310fd43ea7250fd988c29d50f92cb68e1d47b9d87b91bfc5297a4c8ea52d034749f91c3f358f64253f0f7a39ecaee7)
(br 53
(br 147
(k 10 0x52894bd52d23a3ac0daa6f14a6a86a97c7713c425aa3f2c73b3dbfc378916f8ed495feab1ea889095ea769f)
(k 11 0x10d23a526c72504c52584b7d7a20284af5ce0eb2d2acbd0e19688ec957af72fd1c969ea384f58887ab24a527cab7e89323aab6f9cf3f0495f278d1dbe43496cc44263b4d0a92b49fb1a3aa3c95ee37d2573cec45632223194365a3847ed4e625ec1cee18a8c196d4c3e466b865b639294d22a96a131104f848c981c9676ff))
(k 11 0x2226f9113f4df80a1b2d1154b5fe17c6f6fcc4338de4b45ea23312fcfc8ea423fc869eb3fa693f889316fcec338f62f90f39e222766f2027b6fccc378f61be7b1c26f9be021be6f1ee1a44535504446ca7093f535366327)))))

set_option maxHeartbeats 0 in
lemma subtree65 : ClosedState 218 (0x200000000000000000002200000c008000002000000000000000000, 0x80000000003000000200000000000000000000) :=
(br 115
(k 11 0x4248292124a5fd162f53125a0d5c2665a94a2e1532daba0a152777fd2c5a9428f92104da66a23a96f2daba961370109b54933197fd0c4797e23d05ab898911b79ddff33)
(br 95
(k 8 0x324ef23a48a025ead40978ba0ac97e890a133f4cdde1233b0798eaf5e2a5)
(br 75
(k 10 0xb732c648993254a5a96e7d05b14dc617a949925383a8477996378ef35cb62dcc91d677af4a68910513388a0b011114487d609531d112c95b88ca44a91ca246228920ea15e9ac5496a2d4f15e8174434ca94bd2a5fe77)
(br 55
(k 11 0xf127f0926705266abca41f4650f1425de8927e77528649dc3bb453a4cd3f0eec950aec4a54a405194a5aa1ab014cad4242d7244bb4cc50cfdaa4cd3f28a96a669fa1aef27682bf592a9)
(br 165
(k 11 0x132b512944932a5096d54b550a324a519828bb2ae4ca52a980bac2dda24485ac049f96e8fc45314c921405524d51148492a4221a44cb62e9fd0592fd10e3f887096679f89f17b3f35a3e122bd2960e4a52d23b3f16a4c5295094ac30ca8389f8caf51e16a5494b1d244e50d54a4bd5094a2f5521f3bbc426622809012027735e620eea98e898c76321dc0ce43a6c7752b9652ff)
(k 9 0x16a9aa8a14ac9a08c9a9941abc7c779ff3b101a084dd06a623efd16a54bbe86324ff9d89b3fca514a3595c77a1e7f87))))))

set_option maxHeartbeats 0 in
lemma subtree66 : ClosedState 218 (0x2000000000000000000022800004008000002000000000000000000, 0x8000000000b000000200000000000000000000) :=
(br 165
(k 11 0x11d2ecd712d2327ccd56a1ef3592a668ba3c6883de3a2a48eae4c996a4367a092d8bcfc2333524af94fdeebf0e55065a2227c8f99adbc8a8e59adde66ff)
(br 153
(k 13 0x2524a5016a8f17c9c23e5194cad41ca851331577a0ab91c2244c97791582aa43589b20b6f3f8f92564a6aa35bc4aaaaf157faac4fdd627dee8acdc465ee2ac9f78a0a17664dbddebf02f62a90bbcffab85d83eadeaaefb38f148432e42f90f9908cb78aecc935ede97)
(k 12 0x3792f434dc3c5152d4a9378ef4ba6f5726e5f8b3d04c345d2f3f0ab2fe423bce53f45f8bd4fbdd0a4dcf720225a5fd6e573f27de23fc4052b9fbc4fd13e5f8e12dddf214b9434dc8e9ca6ba6f6f13e7793b7fd5c245328c8994ad733f8aa2c25230cd1968972fe436fa18ab25eae0ee3fbbc5ba5cb7afe7ebb28a1fc789526f9f88f2321a2a0d5d6fc5cfe6eeb)))

set_option maxHeartbeats 0 in
lemma subtree67 : ClosedState 218 (0x2000000000000000000022000004008000002000000000000000000, 0x8000080000b000000200000000000000000000) :=
(br 71
(br 153
(k 10 0x1010c9abb04b0a9aabb55d651c9f7bcdc928b520aa96a9bc1e2bd325eebf20a5f85c98305b7898a3284d1c8cd5ddee7)
(br 159
(k 8 0x3f44c8f14662e3f511a09314648e9fb41287177bd2c505578e9176484cb251d7bcdc5d93e3f5923063a3f5c6bf)
(br 165
(k 10 0xb7d84bf92a6e4b5418bbf426e9aa4b6f8b8c91dc7ea4a88a24f58fbac809112532572a2ae70e54743e543586d69945c8e91d608e798961709f22f4e18cc96de2d6aea2e35d1d92ddd7ef7)
(br 123
(k 10 0x1454547caa6bf24ae7989199ad1c2336f73892d1d7726a576621d65a13ad72ee4b6f5fd0cb7a8e8b8e1324df3b054a65ae4f8465528aa659216ad528aabb063b37)
(k 12 0xbf454ef28ee728e8a909455af371de7093e6b89f78877b55258a892a2ed77e96c45dfa77aec7e9093f55b8f87ec5e7635d153c4a8aba2a6828abf66f7b14738e3e287254552d739153c4fd9bd5c3f6aeb784d6a2a2dcd41283578f9092dca6a8219282c051dabb048091764bf66eeb)))))
(br 101
(k 12 0xb5c566217f1592a434722a6bcdc4ad374f9ff57129282a2bc5fea9827ca88a996b84deff9d8ffab90925d3b55e3e35c7ec7c78a12182f73c55595afc849fa78a7e6f7b0a57baec395ce105ab905b7b9d3e4dd6f51c8e93148519156f1a3bdd7f33)
(br 91
(k 11 0xf71525c932772563c63a4bb8c1acf7a592e9b860c75112e5092130573a7c5054b73c7c28ae725ef639c97459114c51f262688d10d133a6cbba7e77789ef1da591d4053f25c406ee9b1567799bfc141aba8f337393f0ee214773483095cfabb286a387d9f8691a27d2b89fbc4ee43a2d564ed4347c22e3a5da57570c9458535dcfcb392babccd2eef)
(br 161
(br 126
(k 9 0x27ca5aae22d3e8925a989322664a8a917a5afc27e6e0bb709932d5fbdc22c995593e3e5ca4b4896b9250b92664a96b5c9f5f898b5e96ff)
(br 106
(k 10 0x1554dd7f0907584b9c98a5a2fe664662aff25a2fe660a98eb448e99207e8b48afe4222c969171d152d78abbc2fe62136bf9087797f3317f1548522276a52a592294a92fdae0f925b094e9094946f52afd76f7)
(k 13 0x1a2ef4fc7fccc4f8892fcd177c842fe6677bc4554e57f85fc2472c55337782135d5fb5c7ca32e57b8ab92e99a96ff47c8ea673f12e9fbbc5f8e51574ba2ddf09094b951d4d9335f8bf22ddef188a644244fc05ce1aee12664ce3a2f52980bc4136992f65a4d60226d3f4cd4b88822d57571a34b13655cce52e57f8465ceff1374d94b35a7c455213a9ae3853e64afdeec1)))
(br 171
(br 96
(k 10 0xd70bd71cfc13748af5ee415ce3dc5ecdd361ee536ba7c94a823acfd6b9a2394c971c7c1119dd744669ac323b419695d585411cb454ee5251c55cee4a1368a97126e5a94db44a541aea7e86d8666ff)
(br 106
(k 11 0xfd39c8c8ab90878cae8a9da66ef11d464475ee909dcde23af12331548478a2264a329089145aaddf3f1d6789093c65a9f8d79bc7c4665a3c4f92a666ff)
(k 13 0x2325855584a829da66ef054d5d8cd1e2a3e666ff0575d6ab84c7c9f8ff998e318aaa9563467ea0a76ef909331573f7585c966c323226d19224ceb57884de131f13b84bbc7890d57666ff0ab25dde585557fcfd33110d74dd3e12f2d4844f89964cde7e13252dc2224d164cb44fcde3e2aa2a683252822662278cb5fefd)))
(br 181
(br 143
(k 9 0x4d5372821357ed455da395d9bbac3f52e1fb535766f7b24a6a87cb56427884f9ca808d5384c9b6cb46ba025a85fa64b5b68bf4fcc5fb4b)
(k 11 0x4cd4b3f4444f96b87773d1c424f13e5aa888d77ecdc1314adaf4745cbd931456df377e8fd3ace7296f745c1adef3760a7ca59214c47e9e34b4ce8e574f1296fd9b852e5a95bf48eb549994b1327cd068f257bafc283151e24c62a39e42d54468e1e27a97e1c32173b5666ef))
(br 51
(k 11 0x5063f5b1ee444a0c7c92b9e422ccfd1c26a9922cd33258ad1c7792d455ff3b22a47c9f7ecdc47d5629a5aabaeb2baf7455aa1bc64a573728295aadfa2acef88cfc6a8a6b05119b93f3fd5733)
(br 153
(k 7 0xae9ca8ad1c13f371eabfa6b04a684e9bc909e2bfa3921464f99fb547fa6f11)
(k 12 0x609fb171fa39e431f0c1484fd8b9213f63f5b262959314d4b9a322fd332514192a6a98bf5ee1cef70e76a9825edbe4228495a6afd17a649aa3bc7bafd33258ad1c7589f355ee8a8992a4f11567c93e648f7404d732532a0a5751455fb371e25592d5f854c052b27cc33e4809ca95aadfa2628f942d130c3c65a98d75aa17e1d4f922d563c4e54cbbe233f)))))))))

set_option maxHeartbeats 0 in
lemma subtree68 : ClosedState 218 (0x200000000000000000002200000c008000000200000000000000000, 0x80000000003000000202000000000000000000) :=
(br 115
(k 10 0x93d4c21290d4e2eab880d4e4f411538b92bab8949924cc064f4520a7f896ab6034b2ae2b456c65ff3b)
(br 94
(k 13 0x4448ba7f092522fc6b23d020bf4323e461ca812769fc4443c8d423147f0ee479d487265092962b64e83ca54a5b88394c8f0c5889ad3ef107778bfc5c8ee568b7445124c529484f10b744d6e4e15ab915a14cad4fc243ab2427e428889f84a267efb)
(br 91
(k 12 0x1aca2a828c91d90bbc37a964b8789ff4b20278a5d3652d277d84cc754b1928e94ba69333f29a94a3a4cd5ddf2d1572973f77cec3ec9f25cd62969dd5d3f4d94b12da5a7757161556464bcfddf112627d85c8b97e9fe1d5e34b3ed364ecd12e41f7013c4ea4b4f19494b3ee229da254a0da8690d3aa0a3ee76c9222b94e94b24e9f888a1aebabc8c93bed3277)
(br 97
(br 136
(k 9 0xb9265fa788b9265314d478ca5fe294bb77d2c788952651248c95bf53b3f)
(k 12 0x1294645c94a7ec841fe75252c12242da048b8ea1d4eec92464c4b699569214a43b933090478ee754ca5252d2714b23a1a7744bc4a6a524cc054a2969b1929d252a508e8690e9914a4cbf44c8792826952bc4aba7e0fe9b11c6b1de96ff5ccb45da422e4998aa12484c912e91c25fa7f94b4ac41499a0a97278084ca94d5286a5ca5e2a1))
(k 11 0x284789fe0811e50ef108978a129996894912f140542ad07dc444aaec46a2e4ca842350a234ee26542ad2b868a14bb0ee42ab4448e35c976a137b24445124453a112a12155a3ed769f1e240509568bb378bb4392d0efabca43ba6450c5c265422ee5a3f4fb9d9bc80a7682a7d922763c65b291fa445e23c5291113c4ea949e48796ae5fea5)))))

set_option maxHeartbeats 0 in
lemma subtree69 : ClosedState 218 (0x2000000000000000000022080004008000000200000000000000000, 0x8000000000b000000202000000000000000000) :=
(br 131
(k 11 0x129202888a52649f08525d12ab1330196b942574d2df5515b459491917ab91727296f5acfe3aa65290992e6cf4196bc4515574ee4a96bf48e9e2708e15c8b94b53b2f4708e13fa85328c8b3aaf434ee5315)
(br 91
(k 14 0x35d5ca18e79991d0e74653e8ec5454d932d406ae3c4f71eab31ae7e472763ee677f2469487d2e62a224b9968f1133151232ae3a3c602959fd6615a4f87564c54f119d363f45c93e39cfb649298ec5494a764fbc4d76723a4751128650d5a5ccb4ea2e45c9331d8abbc4c9723e4c97e888a645c93294ab4948a5968998ea244ce3a94a6219a992e65a7514d9fc05e277)
(br 51
(k 12 0x94956e507ca9512f10ab285ee968a18a852d125a956e51422256a5597ef188a643c54a11144a1515222f15ab544e89b4c9122654222abf55b048c93214a689824cca4f9729193e5ee18329186489aa46933193262a232d508952a324a5327cd0c4ccaad2e522645fa7ca544c45e2ad1312153a568f15085fa7ca5449254b5924953b10a78cb4429e29589d98c4532fd)
(br 41
(br 171
(k 8 0x50912ab172225572d156969334b54392a6499a029692325caba1ab4ae92e44455ccc55ca5ca324992ae2ac128250e4a5044ca5e5afd)
(k 11 0x4b5314cc5b5794c6965355199ddc27cf14566299d1c4644ad31429e2fd0bd98a6b15a39470bd5095a52932d31477d97e9f0ee1ca773c68eab99dfc1d55a2853252878bed7a2f47517ac10fe4051996a65111ee998e18ad1c7ea2a7dcfd3e1ee78dbc56a027dcfd0e10b3315a4cc5456a22f127efd132729fa9d1e23e53e439d55743))
(br 31
(br 171
(k 11 0xad304a1c450114b58582266022ccab12e9b2b622265192b5a72d232569aaf71c28c89b64855a3a64ca5414658250cc117b195055a2b5ab150428eec9a08e11c29d93227556c9928ad32470a5e5afd)
(k 11 0xeaf12667b8750d126e96e588a64325198a8b378b547292564bf44a5198a91922280b94aebc65a3bc6b0abb3aee5fa59014c5114667e2e2e53bcc9999eead14b96a660b9394c996d2d33608e1325fa075a5b0c50d4b94af47bb255a3c47ba66e72671107bafe862b4a1998d3a5cb5336b))
(k 12 0x48c3f4f12e93a3faac5a9565c97e568ab7a84497c6b35c2fab5426f15a6ba1c15a2b4beab8a872aae5a7bcec55855a265a17c77055a25cb2d17266aba515437b8b38a9113851996c9532287293dca19292f632a0c54505928ca0288cb55a2332d455aa05f1dd934102faae87250e14bcb5fb57))))))

set_option maxHeartbeats 0 in
lemma subtree70 : ClosedState 218 (0x2000000000000000000022000804008000000200000000000000000, 0x8000008000b000000202000000000000000000) :=
(br 131
(k 11 0xd515a990e5a5a464ba9448450de32d91b0c4885d29638c4429a04be1f44493a5da84ee52d433f868a547d24442a94568e14a8ee508f13954a33286ab8853c5159fb0caeab1aa143154b532214973c54a2842e5431512d5692d50bc586287571223b90a455433f559bcaaa86479214563a4fd334ec7ca23435da56b7)
(br 91
(br 171
(k 10 0x12d64983412671909796c44346821a2858c9292adf2f725666896b25554ad2f091724ad8226cab265a315252b98aaa9b333169610d64a3a9b73869192754b8ad3440ea8eb9ca63b9f55721)
(k 10 0x56a3a8892d7ad0c475ef3b0bb9682255af1a0a2aaad2c4ba7673ccc3ad093c68a5053b39e4239e2a283214569699d1c6491da19093c69a534ee11d78a3284d36763252b475ea3c5214b55d0f1485093a91d5851262d0484cae233f))
(br 71
(k 8 0x888a1142998a91151de34b13f1434778a2b231f26494755e4a45456bc5aa6f2664644668e998a9311333b4ce12e7)
(br 161
(br 86
(k 9 0x1210b996bc509246abca42650955894cb53f918e511294bc6971113b4b46190e52ca5e2252f188b544a5e2848892748528642f928a4464213a3ac465a25e12c9)
(k 10 0x11262c8423a89559932d18652956e51562254af11921c2893450a5092d10a4bb945f91d39512f10974497f0988a64438e51cb4b48d86558f52843090a4baad92c1048c44a1908abc869611196a42c935c90c750a25a889427aa45e22ac8ea6468a862ad5))
(br 171
(br 136
(k 9 0x39caa98aab1573b276315574112f090c50c54c8996489155986e5a5cb42c2aac84aac25573f)
(k 12 0x8aca44694b1914a55c2452956f921222642c90e7999334ee1213b1942541969418aa648c8f9a2885968b32b4ab0e79998b4b1663255685909292532115a4cc662ad51c282a5225a94d2d4151cea46509253152149739d1a45497175474c856932c30ad59b9c97409452434b21497648e510b474ac3e98a8110a4bb2556c1))
(k 11 0x30cc922a99915a5a647a9cec10f1a5c442ac529094c956e715684a9711a38529117da1c4ae22ab9f94c848a1618f925648c254a505921cb3315da3c252d0a1a3c553218490a14a58b321e7623a899f89dc7519a3bc42656639d5a15b4b51d3f50c55aa15a729934b4ec64cfc384c97a8c3264c950856a349973d1d820c5909e34b0f9224a0b26425be13471e21f9323ecae3c46114a75274c543cfe2267))))))

set_option maxHeartbeats 0 in
lemma subtree71 : ClosedState 218 (0x2000000000000000000022000004008000000200000000000000000, 0x8000008080b000000202000000000000000000) :=
(br 79
(br 131
(k 8 0x3f4998a0d5e42143355064ef918f919761f23e5425355bdc2f57eeb1152f48ad5e6e4b4bd14296a5e7ee3)
(br 91
(k 9 0xf514c47a4669bac69bdc2f4d6a392d8b8f114ba1c552d12d4cde28adfe6e294bd28ef593bec13647d1ca393babdfd279284da6622e7)
(br 71
(k 10 0x2143a9321ac755ec543c87a9f673a04c935b043e5ee1eebd3262a42434deaf9938c91eee13e50a1c2f75dc947c90a28576628f94c896a4ee126293be5e2fd1fa266e53acfd1d73f4285e8bf7c9ead33ae4e5d875a24c518a3acdc75c9de311)
(br 161
(k 9 0x24284be4abbf4eb22a22b6f999094cc7ed2c84993159ba2e4b4f524264923114544d62a608c542622bd9fbec1f284c8d7a3e4e12fdfa4b4f5215153e4429218aaf55af7)
(br 51
(k 11 0x10910af9324428fb738853351550a647d8fb8a8eb3ed0a78b040ab50dfcbfa393b8b8f911235b266e22a95bd53b9f895a777f1573f19337abbf48492b4b533ab8fd099315fa851facd0a53e512f19b8aac84f1324913ae7f11)
(br 41
(k 11 0xd110584a847db244850af91154257a508e5425ce668c9384f942a647d9ea49dce39eaec121278872ccc3a9324bc2444bc66e3e4505f218a3ad1dce69dfe4e112f1121429e2fb9f9274fc4cdca93c04586664266e9fbe6af1124e12b4d5ea42a4f471563353278cdc5f9567ccfefe0f93255a609726d0857cb1442a222149796a66aefd)
(k 9 0xeb3d445d277a8bf7bc9449dc24dd92fd0bf938698e35edbe6f111ce3dd11156fd11262b041d71144ab4be1c2fd0fd9bc45c6324c1192fd0ad73c44d757)))))))
(br 95
(k 12 0x9da647e9e2122ad1229d7ab544e95ac9091889ea7891709988d1c264c588cfd43708a1a646ba86ad5ea1c51d374fdd62669fb54777b93f1222664a325faf7338fd17a3d4bd9b911a3bae864ec7cbd4809f278af475c451710a7a9be0eab23a4253299921b59152528ca1264a7433aac3250959ab411559b85197b94784a645e9921bc9b4ca3e4a52d334dc425324850955d1e22e7)
(br 71
(br 115
(k 11 0xe14051928f0904e9d499488d2c12128c9094657a284ad2759207e37c2430c6419270a33478aa6d324251952c944254b1126e9d9ee16e52cc5374ec2deba99848ad324355424644dc247556af4b71251ef31a3a76998a8629333715dabd044cd1e4f7f)
(br 91
(k 10 0x404f555c98a46f71f278a2293a623c63a222f199b4c3c5150ee56a14648ad255e24563af59b9ee22b372ba5762b33266f71eb277d8f10f2449325cab4788ad99933011192e488a2a999fc75a77f)
(k 11 0xa3c444bb8c5ce8e28ed3998a3af450d374cc4612f90d396a128abd48895a93a0e8b9154753138d11a3bc43e66e4dc284a578933454cf4769dfc2b5fa4b878ab478c74789fa3c4fd3bd1da73f0775a9722cc7aab4a16a884c9507142fd07aa4612808f578b5425519a3a026bb854a3544ce4f2505ca74a12b4da4cbf5923f4285f2505fa78c9d3741c838f115af569cfd866f)))
(br 159
(br 55
(k 11 0x12b2b50132432566670a13d5662ac8aab4bb10a5d9dc75aceaed525a4b5923ecb36a864bed5b43119758477a8d1324f91d70115a80a3a3f5932d4ec789a2809f2649438ebd4d63d4f91124c97264baceeb71727ca021e2ab2dc40632a50ad50de2992e65a9d8a52b4b93e5ea3c48eb85013e54307)
(br 63
(k 13 0x1c2f52f47a8f508978cb5151f64dcd325afb4394efed51aa528ce385ea10152bc65afd14a7d8d31aafb4386aa1c992aceb33c447ea222cf238499a5d8d58ad5c3d55a2b4bb1111772d455f6876a9864b51155891c24849f2f75ed0c132a1294ad698569327745d570728615ad3359113d5663e44cbc4449724c50d4cbaceeb7)
(k 11 0xad2944cbec5295a8718a3e4f16a8fb3ae22264ad7eaac1f24cbed0e5599c1f2ad4c856a95a6182f53e464bf52e202a5202bd2b4bb438f91c6fd618f911166bad575717a112535583e50ead7b8bd264a52025da1c2f51524512ab7dd0c3e57a4c8d35284754a1e28956b4d86112f110288912eb3e55707)))
(k 13 0x266f5444e71cea9a662f47884b54af1a6b5478884d45cf119b8e724e4d62a90dcc7a97a88cce8f7f1aa49ce13565a49c69d1d4b0f160cdd7a1ca7c955435e3378885eb54c11113bab5cf6b18235449d11619294257ac11334b57a71a660214bb0aab334ddf2515474cc889833773d5c6a90945556252f522a4a5e257612bd758fb15af96bd0c17aa11e2a52b5a61a24492d4c9427755835a84df07)))))

set_option maxHeartbeats 0 in
lemma subtree72 : ClosedState 218 (0x2000000000000000200022000004008000020000000000000000000, 0x80000000003000000202200000000000000000) :=
(br 97
(k 13 0x63d7796894a226b1ddcb5778b7c37ce54b6ce395212436d115b8a43611cb6725355abbbc0be394eedfb79355c478a2264db531bb888a52e522a94d76aeff20e214888f94299cabc5419d82226223e60ef17faac689c2889f21aaf51cb113f9073bcdc3044b4ea8ac1cb77f8529d5be97)
(br 33
(k 11 0x13e59c535e3579fadc3b884ab5ea88b3c354ea1aa752347d7a93f51e221fd7a658792226723d3ebf0c10eaad32cae07547ab4df67855ceadf2aeff0a10eb2dabbbd6e97)
(br 41
(br 171
(k 9 0x3c56edf1195e921435922f56eef14a4c93e3c5115bbfc7b93f5bcdc9f9de7f8205e2df3fc5ebbd6e971113de7e23af13944b5cb11019ceae588a6486b248685f72ca5feab)
(k 12 0x2744ca444f97a4ca142dd02970fb434a11477dc456e791de3bd0a1e56e4f8b727c9e6b27e1e5174fca3bbd6e25d9e8f0ad679094f81ab3f7d9fea144532265095e9fc2de6e2caaccfdf6679297f8cf17264bfc7da85be5bc404f9486df558387fdbc5757b47928b79bf591fea3d76238f0aac1d3751edecb))
(br 59
(k 8 0x77a660e7d95c9f9077faac888909caa123e0e3edbecf09fc843ccb509678f91bec91fe6fc053ab7)
(br 63
(k 9 0x202d52f4ff33c88a3cdf0972b8ff55d5c2659e1ca994257a444426233f51d5713272c1c83bfd563f)
(k 12 0x14a4cafc3057a52a5cfb15a214c12b52eff20e41e7e304ad7faac3fd5a0c2a12a450ab477a660e6fb3c3e47b982692650a275011de4b9f6bb408ef28efb405123c4789a2809332d19e7fc445d8a1779fe9b8ef37d2f5732cf2b716e0856492eb77783f41c972ae4baddfe15a649f64baddbe6b27e2ff2d55dde3e472c459e8f))))))

set_option maxHeartbeats 0 in
lemma subtree73 : ClosedState 218 (0x2000000000000000000022000204008000020000000000000000000, 0x280000000003000000202200000000000000000) :=
(br 79
(k 9 0x1334706723e7ebf2860792226d6fcb6ae494888671fe4a992de8ee70bd14288a3cb79faaf23246e3)
(br 159
(k 10 0x4b44ca131120ec90ee88aaed51328b9311772d84af448eae2ee2252c78cddaa2b43060288a6488aae44523a1c257a87131132a12b72d2aa98c44a64b511344b54268648c224757899b2dab850d051783aac4ca32888b2b26825044cc44bd98862d05179088b97d5611286a6429a3e6e4b4bd13284c4450a226711f57099219de46b7)
(br 111
(k 10 0x55c8baae50ab412f2d25b4b8b9431934b0bb3251da58809925f1ad2f2d0ad3251da5c96aeb728aa594151421e132511118b5380cb6aee7)
(k 13 0x4cb9c9baf45e872a12bd9b9ce532124257a15b091314a52584a65cf43296a1957071254c47e338a0c94648fa4c9572dab9351572d839251764949964cb464cc56e262a0ade4616ef73052324288cd45b9095ea2331a3bbc28a8ab9caec24fd30490a1311a3896992fd9b9434de0ebf102468910c2790614555a7f4c891bbd1722a8babb375b8f745c4ca0272cdc56b9d0e8f))))

set_option maxHeartbeats 0 in
lemma subtree74 : ClosedState 218 (0x2000000000000000000022000004008200020000000000000000000, 0x280000000203000000202200000000000000000) :=
(br 171
(k 12 0xf1354e12dd1e48d3ef7080cb58639415a5c9114a542c30f2b7788c980cb6962961aa5bbc69b2d0c996d06e6df0929251431196b0e9611f2d5b85aadd2eef)
(br 159
(k 10 0x43a94cf1f28ca12bd14323dee4d484cc484cb5f6d50f7424f1a6a86b71a28486199c78a128f2ddde17b2d287217dc4461a2f070284a596b0c96adcb0a571178888d2c90a5ab777867cb5f6df)
(k 13 0x2968f1e23c65a92adc96a76df276495311be47cb44bceede1bf3b1e25b85bbc5bf2da5c5c294bd23c90c44b777d1ca1892890a22ef96ddc4b59f6f16a6fd9e970716f9d87097abbace385fa6aa3c8badd07a5823d3e5b14e86354cb3bc70a1c384a62e629c951e9f098a434d77ade8ef7)))

set_option maxHeartbeats 0 in
lemma subtree75 : ClosedState 218 (0x2000000000000200000022000004008000020000000000000000000, 0x280000000203000200202200000000000000000) :=
(br 111
(k 12 0x6aa1c225929f23a11d5565b574fe223c542b72ae55cff96b9c1cb2915780b550e4b496c1c202a92e43ab265aff25a98a428c88f21c8ca428e9dd533f6784ccb4f13243bc756e23a54992ff192266af01485ce3325a1d4999480a53ad5d332d808c92e44065a98a65fa4fc265921129972cb5de04cab48eae4fe0ee72a643b8dab93a872ae5132d05dd6f3ba965a888ad16ae5abca5e2c3)
(br 131
(k 7 0x3bc77d041ddfe5bad44b44cb959e484c913264b95df2513b72a5b1726a395de25aef3feae53)
(br 71
(k 10 0x119133111330109980a3260a233f11d7a8c151d3f7d8609ca9977c5488a02405114c93745d1567bf4709f24889924ae116f193e53e4645aa4af922a7c8618ca655a4a42f64af972860a7c394a992b3c60ade3af713ec7a2e5dd319f8ad27c8eaddee05c9332d3aab44465a94b95def1)
(br 91
(k 11 0x78cb49d3dcabb248aa434711534490d351177cfc909f29291568a2e4c92145592484f53de3acf2623de522e4999694355c993f59254d3f3dc4c52d3abc63aff030c9978cb5fe739ee9f)
(br 171
(k 9 0x8ccdd257ba7c4555a7ea76324e54447b94372ab6520eeb51ca990eaae8888c194b96cec396bfc789ee1863eb0499728e52b53b909553242f5ca64b04648b530c99728b5266ab1196915484c95549497a649294cb964aef)
(br 161
(k 12 0x8aa2e9f1923f8ae4050e48452cb490c4490d9d3f3f1ea265ca4b5fa22a7e9fc569fa6b9f8fd8bb3c5bd3ef70d5304991f63c464bf49ab04949f2ad6197c7ca22bfb7860932e510d94a636b25afbbb878ab48aa5ac90d1252c378c749a8449325ac465a1325ac44ad94b96ceff1fe7ba42e7)
(k 10 0x7f39cbf0fd4cb3c60932909e2ef1fa22256bc6521ca64b046196aad192fd2665aff0c19b9ce7b8fe13ef75f898d1dde355153f488ac2988b92644cb26ef2d4a5fe530f739d3e4848ea8ef75f8d54467e485152636b13264b04aa95a649ca454e54cc9430c997293f78c45de12d43b55110f998bf44552d6a8f1889317eb0dfe67)))))))

set_option maxHeartbeats 0 in
lemma subtree76 : ClosedState 218 (0x2000000000000000000022000004008000020000000000000000000, 0x200280000000203000200202200000000000000000) :=
(br 45
(br 111
(k 11 0x738e7c3d1541a9854a12a2b9e863f478dbe771728a39c649f6325732da18e5324b7a7e76ff0c9a08e7958fd21c47586972528ca02294a9908a984b9e8614a8727ce79dd5c2a45696a7522280a24404e544a950e1925c942751ca9092d4463a896192d14a50c04ff14b1104ccb55afb6793f3f)
(br 159
(br 71
(k 7 0x11515a8abf484c4467932788f1808c1445ca87081214a6455116786b10aa9a25f69f)
(k 12 0x3ec33cfe1e2ad1d50ed50f1969eafd0fe438fb428fb78c44618919fef12a450c55aa32452bc4a9193157e8c33ec1e499226aa3fd42629f6f18899c30dfa7b85aa821e36761cb480a32b0919b3aab237f864cb5213544bc45df5711722a993f8992b8b3ab50e4c52d484bd2a45e993154f8ad1c23e50a9f7b88eb44aea648a911729e2c32624051196bedff43))
(br 123
(k 12 0x7f10e3053e27c87264a15699c17a56cdd9e0349f285265fe67559570eb470bd6093751d32e513278ab50e0997e8c1b5cdc4c84cc962a384f942d1c7e95a1d47f4c8e13e50b4324649523a18a150d0d9bd5d3e531475f88c9f3477fb2c464f93c50e67a3a18287474408c2993c55a3c444902384f94294d3e8f)
(br 171
(k 11 0x137202e7202848a9908994962a9f1151015e90e2a53e4cc25ce8f0e594864c64a2ca45491d3258219c64b0533414ee2a099324a9a0c95fa324649cb251cab511d193418a89f40475788f172a643c567a187893343aeb0e5aff05ac850924b4595a76ef)
(k 13 0x11e4b44b57a6591f458bd4c9692548d2d325fa132c925a6ac762b430ff338325fa84c5d1f3b054b3dfa515158e84c8ea4097a43bc491a6b1522a7eb3c7390967a3d5a2f51118265a23092a2969f6fd1f67ec553f372624c5fe08f739df314961239c9dbbe420b93266249632ff24aef24a4ecbd98bee2b47)))))
(br 213
(br 159
(k 7 0x2b48f1868bc1c60c8ed9e5ab70b72f888bc50e3fccf3bb7c1fb2d23af52131167cdcbf)
(k 13 0x969cf531cf3b0ff73d0c23dce22a5765a4bbfc6fb9e8637c479bee79d865cc4972624c48f8aa42e7a387e9969f07f84a2ae72128a899455fa45e0ecf9bdbc23d2125290aa4205a24c9214acce4391f1502a4be3f90143cb521a188c9525f9db7dce1de37cef848df50e2b2922e2dc876f9fe77cb52b4b810e54c251573a3c549e2435418aa7e6f57))
(br 159
(k 9 0x67bf50723c9893b444bd90adc3b890adccf508b733cc940622df1ea6fafc78a0e5363a23a9f21cb7aba23371aa0a9a0a3dfaa18d550d7a2428ebdc5b9aabdab878bbe2323)
(br 171
(k 10 0x77c252121a84a42a915d9da571524295a76df06197ae515d6f9df099485ba76df3be4295a5c73a8aa38f74f8b8c9545115738ef417fc8c738266128ab9d1e454f14451d4ad3f37)
(k 13 0x4ac98a2a78a464b9be839ee212909caf773d0c39edf3b1964ba4613e47c2423e4b15738cb1c2988998c8e14662a848d52de42e71cf237bd1c4c53e679e233dfa23af539e2a0ad3951e871ce9f14d50eba3f507a8b3def37)))))

set_option maxHeartbeats 0 in
lemma subtree77 : ClosedState 218 (0x2000000000000000000022000004008002000000020000000000000, 0x80000000003000000222200000000000000000) :=
(br 153
(k 12 0x6095a88a2e245ce67089425cf4332c568d3808f972c1c182e73dcf9446ae3051132d430c17b9e357bf8bd4d49bbe4a3c4488a5c4bab4c1b79869f17a55d821c252bc4f925af7838f93dd6e3c45bbe4fb88cfc1e289ab9431a357324495ca78be55a5fc4b6228e95264a53576084a6aa4b69b6f1ca11254cb69aa8ddd4b222649159f9f3578393f2027cddc648f956d5d6eff)
(br 105
(k 11 0x3e4729f30945c52e6a968de3c52d8bc1c1ea91214b7938284912a65b07a588bc1cb79bb3c83861cb6ae1973515325a3bfc49c5bc25ea20289425fa117a2a8e2b491a0d5de31f11f7ea223c4f91e2c125b11ab9192a452bc4f95b891404969bcb5091789f2c325a50b44abc5e0f3f)
(br 165
(k 12 0x2233f0f91eec13f5114fa3e25b11305de11d395832911161cb5ff570e525afd9b8fd9fa3e738c9395de1e24a5cac11ca64bf47e9ca7892947da2ad7fd0c1fe7bbe4f1568455a2ff3de3a3bcff3dd92b712d7f9de122cf3bc9f5a888c8527112488c9245de4fcb5a28b87b9f27f27c72bbe4b07)
(br 101
(k 8 0x28e4266e15384cdeae2031726ea9c24d193a7c9ba867895393aaf1f08cc968e1e32d1f325346aeff)
(k 11 0x26b531e3471f27ecdc27e8e9bbdc2b53f2713e47dfa3be233f0ef96844a7c96bfdfa0974490e9f1bd5a25c8760888bf46bb547293ec106f7bab442b247f57056a7e121d4c9395de1151872dabb046492dabbf468cfdff4313e67854992fd7f81f5824b5faffab8fd0fd445a261bfe7e1fa813247e9093e64aa110e3eb05ee67)))))

set_option maxHeartbeats 0 in
lemma subtree78 : ClosedState 218 (0x2000000000000000000022000004008002000008000000000000000, 0x80000000003000000222200020000000000000) :=
(br 25
(br 131
(k 9 0x22e5a932891324497f431762245692244b45171d6992f8e520b331fa7899a4152572a64968cd5693f72b44eea1)
(br 91
(k 8 0x19cbb1d69993f5da24449f23ad32ad0be4a5093e55a2849d33acc9f85ac46662748d2645d2d4ce3e4691d6992255a77)
(k 15 0xad17656bbc7f8997287fa855a771ca958f956acc08bd2d331ff57948ad7c9522b52b38532a12f93751c5090988cfd1f55d662233f1cf335f83e509408d254a74789c268909509528d1f651cf72233f5093f8f87ba851faba64ee671091d6d11aa4756af55984c97c4c982e50be914488a915394f194a127cacc304f1949f2448f93c5325f568eb14773ccd7f43)))
(br 45
(k 10 0x224991325697c7715a50932186993b97e670c1265125689d23a72a2468a84992b5de5fd0c4693e3347297c7d4c9577f9ee2835723a3e53337125448f74cd1da6cb)
(k 10 0x13749d47304ab8fb88cfcaba8633e6ea39574467ee51de5b9434fe0e214adabaec2b5de22a90a5a56bbeae1dcef2fe0f4b28e93a7eab8f53be962ddd6b307ac7d37ab8ce3450719cbe22433a843a8ce1f5ca993b9333fd1f1f3371124cd1d960f59bb2c9ed3)))

set_option maxHeartbeats 0 in
lemma subtree79 : ClosedState 218 (0x2000000000000000000022000004008002000000000000000000000, 0x80000000003000000222208020000000000000) :=
(br 59
(br 131
(k 11 0xe536952892824852d999875513a44842a24de7d1761fa729b4a94493a1d4dea11ee404a1a2a42142f796899344a124a969f6960f950b94a5bde66cf1454b53bab9354b67e4d4a0cb696089aaa56f104e8c2534c92d4950ae599bfca28aa942bb9f8f73955525a72a8696ef)
(br 101
(k 6 0x4ec9d0928ef706bdbe761e2f7a393b4b6aeff)
(br 91
(k 13 0x4fc3be7ebb23e3ae7e7fb4c9993f47c96a12ef5d8670d1349923be126d3a933109368ce754c88f8eb5a9fb3f34c3be7f090f91f64cc45fa3bd3f3fde23ac7d849b48fa7e3be5627ef14863a80aa512404809850e2028ca124ca227ccfc69c7c98a124fd4b55e42ef3fd3a531214b69699880aa42673f759a63c5093490e6d27e8544833532ad23e7fc046690934b253a33)
(br 171
(k 11 0x3acf707596a3af148509212a0a563c65a90bf44b89975c444493a3244eab4ae212ad35d0e3f49fc25213c68f1f10a4493a4c8612149d19884a644a92e4e83acb5094cc44a6ef28e9d95a968f92b6661124eccc3c53209772a64b54493b2d889232aaa0c94505924e94144cb5faff)
(br 51
(k 12 0x88b3c3087ebe4eaff090a12758cf999337fc44678a99f9fefd40a74789f68489fc25fa51d1f1f73f27ecf0ea4ebfe2295121424a93c5aa1d49d889092a495cfdfa8d0fd4957e7f92d3f4a5bdd1f1fa214cd88cfd9e2fc7e9097bb3c96a1278c7c889faff3a9090bf7ba3e7fc94fd0cd9fa3e7fc453a99)
(k 10 0x23e939fe7ba8451dee938ff99a641b5122131f4a88921d3a49c7f8ffa3ccc7c8a5449433f4289bc25271fe3fe8f331d669cfd331124ea984291147d3b2149e8e295271ee75cb66e1e28910aa11a2a925a9911fa6a23099fb548f8f747c4c92b64bfe8ea9856cc52d5048fb4d2b9b91f1e32d504449424c532d34ae7efd))))))
(br 67
(br 41
(k 15 0x95284548c1385113483ea866b9ca88c646096e4aaa456be6ea9d050b4df23050908556be6ea752227d888bae3e1427d97c6598288a7c7c9f6849fa445d71f1ca7ebfc7ca12609ca1d622ef20a242a497214674f8ab8ceeb8f89d5f88525dde570914449f1f6ff222ef47d122d43e55a50a1447d96913abc47ca121fa88b5c7e98288a7ce5448c1495112aeff4fe3227492a148899d7e4fcff3be56c5)
(br 45
(k 10 0x4fc30d12c123ead0896a95ad71ae5f8d70f96bafc225aeef6a845d13016085f2fcef56d0c1fed134cc32f8d15f99c44937849a2213275f9093e4f18f86b9f278a2b4322a789ef4708cb5e82a3d5dfecb)
(k 14 0x22387a58c1446df1f3fca5bbc3ee5a8f8fb3450988cfc8fa7e224751bdff571fe77adc55dfecb17e284913a93f6199c344ea6b9962876f55d4b7f9de224a9152488a92467e4e9a6d502b44b0444ab48095a5dadc55dfe69b2cbe23eeb23f4b4fc344ad8fd5ccb2b8e12ae184d12d6965dc7c35d6a1fb4b4fda27dbfc849d69fafcce33)))
(br 55
(br 101
(k 8 0x20475224a3b4c3c58f51c7cdbca733089245eebf0ea449572d83a9133b26b476988cd1deeff)
(br 45
(k 9 0x212938ff50d1c544549332d7ecdc1d5fa50cfc6712a449aa24aff4c95a4ac89354ad6b83ea64d577d5c55e7e214892fdae3945f93f4b492b9512fd7f8891ca9927e84ab5df43)
(br 41
(br 80
(k 9 0x75369523f4ad4ea042dc7f9aefd36a2456a443fdae851ca9aa429f86d2a42094a8541666245d707)
(k 11 0x1024895acd1014c992275021b512b70d54e92e2025b9fa56a75020ead52b5220972449d83d543adde4ea1272d0c99bed12f51e2545fa54e4a3ad3f3bcffa1872ccc75cdd3f1d7438386a87ca260e7d1f2fb1f2759173e667437a8890c94a834932e10e2f9628e1324f944c1c6292a3e512fd0f96bab6ae85))
(k 10 0x6799c36a6483a742b4efa186d8396e3f4b741e76890e14e8ad488d512f072dcef44bd4488d52dd12a10ff928d73beae266ff3be863bd6e3be0e85))))
(br 75
(k 11 0x2746096e839967d0cb3e90761a2456982112c15e888a65ce659d42dcad7f83ad131f8b8710abbfd1f60a25863bd32330cb628614a880992b71eafd304cb3e8d73ec889f73f1327dbbc444e54c9f62b4c141d571e31199bfc609173edfa34d6e65c7d12530969ca78a12894c8425131f0a644bfc618fa448894c97dfa1fe891f4325123ebbd820f98fb5ca1bbd5a1fa789f256c7d965b)
(k 12 0x7d2144259628586750ea5f88d2f96c4a9423e59619ac50fb47d11349ea65a74222cd73942848208aaa17c9d5021423919228532cd10750b0c628ea2b5f2692450a2849ba869fa96256aefd0f9429337a87550c1c3a88199b2cfa53)))))

set_option maxHeartbeats 0 in
lemma subtree80 : ClosedState 218 (0x2000000000000000000022000004008020000000000000000000000, 0x80000000003000002222200000000000000000) :=
(br 71
(br 33
(k 12 0x3ac9734cbf26e4b8d325d5a1e33f8c97f1119e51d3f4397e4b8b91aa64a0270aa48a9531d1aaf137bd4cb0b725a93a6e6f7587ecdd9e7b9dc1014ed15d61526d0de678772b4ea99849371093ad1e2a10ec126b5b1c23ad1e4e4dd4351deee7)
(br 29
(k 12 0x12d75a233f176ef25a4fe22cf39c30ca52353a678b73f8c31831d3a8cf1d50e4fc9fbac54aecdef506d13279182752f8e733c67a1c609d4ce122cf3f834aecdead0f5378a5a6e8a9d5cebf)
(k 14 0xbf47c8f8a395b09324c573c9d570ad9b97ef70f79b8f593b3c7b87748cfb67cfc264e58f8994e9157388a9d5de2dce77b87c9de991332511d92bdc1f2ad98bf48c9eb1567d2c739254658a234a52653a214973d44cafc84932ad3abac438952a4a3a7e6f6a9924759ebb)))
(br 75
(k 12 0x11f3d47094b4dd92fd10952e3e7fc443d5827390923f17648ff61896bfd33571426091715a6f649112b5ce1d5860bf15bfceb30c3965ae721c6f4cd0c8fb2c464b97a82e8fbbd9a6f58f89dd5c9889996cfd2b7f91d2b5deb7)
(br 59
(br 76
(k 9 0x2dcbf47c428ce19e3e5f9d4515fa1fa5adcb4b8f85bbf67e52d257bb3c51dce6589112261123273a9091ca2fe127e9847586f849faa916f274e9093949fa6efd3dd9e43)
(k 10 0x1523cadccb10a2dcfe0ad3fadccb54a343f8cf3250a1868518664ab4214ea3fb56ae484c32424467e7bb3cce0fd424da751f690a12cf14b10ad3359fd6ea118619e67528c32127c92d4850988b3d5a3fd96910ea29433b3e22294cf7e8678ea33d02670de7fd5daa1faff659094ac8c87a9a4eb849f2ad23e7fc056e9d))
(br 63
(br 91
(k 10 0x3acf722249e12f50d37ac04549211ee8aa7e96bd5423d52b1d1a27891721d055488fa22952848fa361225aff3dc55da67fbc6523dd2149c7bd2df2ad1a72b)
(k 12 0x3043be96c309bd2e22cf1821eafd528509bc7a92a45542876a8f5618779ee7ed2c7a9fb3f678568878fd2d370e1439874719e61cfe22671fa569863bc9b8deeb3fdaa22a809f2ad07fca55b2d0f940696f50b93467f1167d0c5091a6087abf448d371bdf2ad528d315a34dea6f2969b9a6876a94b61d5c3446f468a1438a0a34871424a9bdc2cb))
(br 101
(k 4 0x2ec3a976ad1153a8d6ff)
(br 91
(k 10 0x1154246793f7b9ff2b069214794246d2128aa659e3aab4a08a12a49969a3e4fc7ac9d9e3c5ff01)
(br 161
(k 9 0x1ea569d47ea2acf0ad9f99e264672b4de1d57e24254c04ad7390c305220b542c44d5306021cf1f3fc7ea2a7bb3d5a6b1c26a99ebb)
(k 13 0x296c30f560b841ef2b30a644b5ea738f9404f1428e14a88ab3d324b52127f1550870a546aa849960878a94991354ad4af50dea10cf4cc7dfa256a390a425cea519e73a6467a84529424cc7e4a0a1254a5266971f297371df4719e212e14a9424654a122fb315333f8899c54932609aa6188c9a6d537896b445aab52307556cde3e24a96b4ce748dff57))))))))

set_option maxHeartbeats 0 in
lemma subtree81 : ClosedState 218 (0x2000000000000000000022000004008200000000000000000000000, 0x80000000003000022222200000000000000000) :=
(br 67
(br 33
(k 15 0x44a7495294a93395a5b25c6a96e569bc1a4bd54901112f152b7c4255a47c4b603576fb5c2b6469f8de5b8952942dcd54e8b9425013c54a6f0f19f84a94af1abc8dbe770d5a181e54af16fafc8f8df93aaea391f444bd1be88c64708fd494df549dc30cdf3685eb7de2ad918d5232e1122788e14e8b73849fb5552770e14e8d538552f5378d512554b857e8f)
(br 37
(k 10 0x254ce3dd6e2b5be5f1becb1bebf1721c5521be7bc64bf628911be7917aa978a3cb388f22ebbacedfa59273de8e4448f2dc2a49f0911e4eea5788777db7e7e47d3f37eae23)
(k 11 0x47cdf0e12963ecb12a152df5697c4e9c237d4abf117425c220444c04f1568cf0f140af4e154a3c3ecf70be5fb545f8beada186a9f4d135cbf3389d294a3a7d9619e5eaa49f17280896a247978a95be152d51e240af42a602888f740b3c4f93ae14788c1129d2544092a449e2ad2f8eec3)))
(br 75
(k 10 0x1debd33c6791f6195a30eae51d1f4fc84b3d1f110cf8f91fab88fb0c8fa4ecf47bf44fa3ecb1924fcef5e93e61c1c93a7e1fa78a429697c299fe3e1e455cde43133486ae8f94ddeb7)
(br 79
(br 71
(k 12 0x1eac93e8bf7099c8c9ea83b0c848e15a8796f96c3c9be404f917af12445e8bd849866fa2488c6507918709e47d1d57e122a132c650c9385eef5197191257a996bf3790c2f5e2495ee24a6f96ee63dcde20278bf43e509508f547d2325296a38bd2467f117d9074957e53)
(k 11 0x51d1f18629d2c5ba228385090cfa619972312a28ed13e91251d334fdea4fd8645d1f51c88cfca6fb286a3a7e8fa0ebf08529849d1243112535b9be659bc88851e0afb658a3a7efb27f1f41ca67f))
(br 71
(br 97
(k 13 0x14cf9103010408eb2d4c529253113cbc43f63e939e2a18f15bd27a3909444f19fbec7ea027c83a97b3f78c8c999274fe5a26693a52f9406ae6f22a7e9e2262f120f159f8fb3d464bf4408d23f4531a4eaf19682f65a91cfd3384a849fa8e3d6668385bd2ca39275ba22fb298a11945cab50717270bd4ea284f54451a4fd571e4de9d)
(br 91
(k 12 0x1a4a74b28296a2e7b92da5a86a3a4efb09d284a97ba7e939bc50c3b9ea8ccfcde11c6f29bac4042e87bbed0237aa4a67d)
(k 12 0x246a9212a120e2455a508433c92a8122a849fa22e84a62fd4953a568df508b91f4868d20e5689521899a86425119fbeca6751174253a3f525548791c27aa3470a74ad6a87eb8491122ad2a4a192792a859e1fb3b1fa77cb4949253f6761aaf73be5a1c3257aaa44b5fa1eb3392a85926f)))
(br 82
(k 12 0x17e35d87430de67878a22896199c3f62218667a260254d43848c378b7c47d3f1c3470ad77d5cce11a48901abab4bf6f8a11dd6e117809e25c9f34b1df574fe0e4b172395f216f0922e5e96e79083b7cfb888f141e5284a845ba3e3edeaa94a94711f7dc5c4fdf6cf0506a71f51df6b71ae404e13e50a7a9426f448f93c47c85ebe4e13c8a1afcfb8495c7c9ea509bd2253)
(k 11 0xb733c80b0c7d8fb689e3290776197b0912d8b8de14d86678f95ea445e8cb1dc6f33c6f9964b468955baa47e99645d2750c9592214d0293c44df41d9e41c7892384b7ccb1f284902535e81bdd63e94d6ea1))))))

set_option maxHeartbeats 0 in
lemma subtree82 : ClosedState 218 (0x200000000000000000002200000400a000000000000000000000000, 0x80000000003000222222200000000000000000) :=
(br 71
(br 53
(br 105
(k 10 0x3050925a9fc44888811d582f53f4998e53f69693c0446889408815ea523abc44690e24f015b92d3d4de9d26a3c52247e0227ef58e9013f5090eaf1568f923b3f83a847a9ca7ea124fc88ccd077c8912f5291d5e2a5)
(k 12 0xf9839e3274fc9fbec88a12222e5938f58aa0e78cdc1e32d284f537ccc5b919404f925ac9568e5528f51013e57a9f1faa1192889ea325fa3f60222240942fd7cab4da454e58e8df16e4568eef999174fc2065a465295eb7c4895a8e9293d602a11119f92977a945ea5a888bd6fa7de34b))
(br 37
(k 12 0x41e2b3751c355113c5079b8919f6993c68f2712e3f4f11e27ebe6460f1ae9f323a289748e8e9bd5c50a4e8a9be5b567789119b878a84f5378df41d2e222509ea7da54573f0ad2e5016f99e0eae507f77c54678cf3b90156bf5323963a0ee7aa94354f53cab4328a13b9ea26279569d5e34b03fbc5be3e59e33d470ff57778445eacf9b84a9d47cb3cde33d2f33)
(br 21
(k 8 0x6f2944c9fc5694a509d4a393a3f95714a4353550d1cea4f07f1ea614089d348de2f4a13aa54215023a891449321228921a7550889464f92e434a653a87)
(br 165
(k 9 0x1b47910e671fa4f95a454e58e8674c92d3d477d5de27503abf5427a869888464ad3cc45329d1012e4f90f92ebc55a11248bc54a1dc78af5327f)
(k 12 0x939fa78d74a2be6ae3f4f11617c8a1585e2586236f55e7f231ea3c5426f0a12dcde970998492e93a2a78cdc3c6de2027cd1450cd64e49c72c24fd8f8972ba4bc251509fb7bc47d9f278a0f279b9275044390949df22645b95a52bc6bb37ab93555c4d602265f278c9e8e25a396228cbd426622fb13e939caf913e5094a569152af1d1332d3a8a53fbc67ed3)))))
(br 75
(br 45
(k 9 0x4852d3c49d39427de2849ca9912a3b932528e31dd4212d3fb5ce31fe775cbf4a39ae1119bbed3e444e39f8fd1caa3bece38f8bd264abca4757fb044065a192509732d7e8b92851925a89a18a516a50972fd8f8509de7edf)
(k 13 0x2233733c4c4889fb2da5bfd432dc7fa7f0737c50ca118288cdc37c1e7e4a5fe4b5291432b6f87f37c96bfdaf570f538d2a508e53ec21d6b1137c445f6b744c7c3fccf4fd327ea0e295be770f58f87ac7eae2844b5eb1f5b83aa860e0fd3c65a5ea3e7d0fd9587583a85be4fccf23e67bf50716a50b7cee4b))
(br 67
(br 53
(k 12 0xe54246d0da42b44424898f9bec10d18aa4284a2206767d2cdf8090949df237de2910693d56a37cde37c9fa3ead2e6223e41b55a3aae48fc056e9d12d779fa7c8df2147d9f277a44672b89f901a5b7c95bbde2a11ca7e8c13f62a3ee4e12d7dc45e21fa1131178d2dbe9f)
(br 45
(k 11 0x95182892221ded760ae412577a24775a87780a641826fa25ae33cdf80a843c51f4c9ae2f9be9f222809827ea424b4505de7cc845c9f2fd42850df7370a1265f73f084a6686ef8a84cc7c8fb8c779388c93250bbc2663e50c05be27e7f38c284be284eedf25a50bbde2ad)
(k 12 0x89424fb214778f98f9c62f4779f678c44fe911c240911448694a837e02895b8fb1f2852867dbd4394f9919f71f0f942a4f11568851f6f5445729d0b52b6225e82b622fb9f9153953f49d9e15a8a9cb4b7784a95b091093e5295ab952715a72d2e3e9923eab8c1444f19b9a6494fd445f69f13f7d8b97e8fd7c87cc8cd30cefb2b8e322acf4c844cfc9fa864a489a5b7de2a1)))
(br 79
(br 53
(k 13 0x127839be5b9bc939e24556e608f149e0f371e23383ee7e9bc54204db273c55a27e9bc549bbc58250d3f6f96c509ea9bccc50e2a485f22042f5f2808ff88a248d729e223e5ea22fb3fc1c32d44512f1608569e41fd5a6d26296bc5fa47c3abfd6e4045c942fd142226225ebc5bf4b)
(k 12 0x7199e5f3ec5b9f483a7e71a847a8755092219e3a932a13e87dab43aa850a16e7d11c66a84fb4494c37dae47d5719cdf2382b5f2d71321e33710a78cfe224fc8a9e3377a93f1fa445127cd2e3efb299fc7a94242882add570854ec1c82b7c966f0ad3a9120ea89428d70f11e2f9569722027c9e2ad30512494754c94cfe224470ad4497cce224449fdbe5b))
(k 10 0x7784b4425ae480880a3b1f1ae523e5013d4fb8ba2423e6fc04ee4a622425ea95040a53112027cc7ca63d4ff0817cab46fa4e99c04d69d0fb2f8d31a71f37cee3fc9fc4493a9669c7ca699)))))

set_option maxHeartbeats 0 in
lemma subtree83 : ClosedState 218 (0x2000000000000000000022000004008000000000000000000000000, 0x80000000003002222222200000000000000000) :=
(br 101
(br 79
(br 53
(br 153
(k 10 0x1471418297b57c7880a3284a22ad14351612bdb7b9c5654db796f1e22f5527cdfe8efb0c12a5ea425117d8bd788a6a8b090bd8cb95f337)
(k 10 0x2869dc24a3c9c8b9278493b6fa5c1ce7cc8525aba8e6f15784a4f3711f22e7fd4c4851592d1c849f737b785ecb42f61337ab8a915284af64e5b0ad2a63e4b6ae0fd8ba5ce70789e55a3fd526f9d839e83579382ab113698a385e30921317182549e22a4f17cbee6f7b))
(br 45
(br 147
(k 7 0xd107f82aa4a0a1280a229907f54b84202891fd5240532224751e24c9fe12bd)
(k 12 0x2cf4325aa2896a131fa98264c56694d54c247dc544b51f2fed61f72d88bc47898afd9bdec5297a2fd17232ff988ff9a9093e498a5a8abfe86494f11f69aa4b1522f21a392d455091097090ef11ae52bee6f6f109739f25e8a9455210f98c9ea3e55b439284cb9ca1b847faf65a51e561c28295a5297b091e27ca6452b466f57))
(k 12 0x5fea2a28aacb48ad7545b5aa64149938487938a8889a2be444488c24febdb7cdc7888caf62a908871fe4f470f125e3e918e734e4e4ac9192f1f49e8a48d2b49e8e454fd22a96b845ebc5190c12a60a2aaa9709321fc755ec2484a32f99bd5c2fc3a9127a9f337bf83e4f19b9f65fdfe8e2aa3e66f8f24e3e66f7fab8891d47f09739d37444febd0899bbe6df33)))
(br 71
(k 9 0x8728a8c9ca990875e8bd71a848aa02244709ee8d264dea90997287ea24e521293c050e40462bf47cbdc80c24de424b7a124264e62a1c4cdf2849093dd526f35a948e9094b47d9a7274ce02b7)
(k 10 0x4ac4deae55c8ecdef655da71f132264424f11f2789fd325b5690948490a14df1fa80c9d4a2f71f5ba1c24299d1c77738570a6875e91751c49d0952a1d7e10ef108cccc52c06aee76f85495abd1097ca9455ca67084c96d4a8722225aada1b9c1f280bf6f6abade3e97)))
(br 105
(br 53
(br 71
(k 11 0x24b07125a5c7c3a94a3964a84c9c3a91d52891475f6444a584cdc7dcfc78a7e16b3f8e8a12a481266849a6021a4a52e5093aadc929351113d56b013964e404e514a40553093ee6e0d59ac9d5713117b355a8a514254cd64b6fa39113ee7e871e21f341ab8788913c4a97aaaed52de664942a5aaf5a3852c1c4b682294b999ade7e6f)
(k 12 0x4a5091f6689722e45911f8e8f93e99cad46830a2aad34a84142fd42468a145e91f94bc55a252f18ea942e55a206029d10193a6e222789d44e878d3553019f9fe8719e15aff182bdab8bd3fc6f839370f999a2e4cd214b4df3f2aeff147485f68b95784c7d6e97))
(k 11 0x1fb3733a9444602990be35cfe1f24ca4a851ae2b54a7f1822fd3287299474dc5291c5497c49511a3a6e8fafcce9f2764ee3e4744c94ae508552ab66e2b456c064e22280bee7e125a3b84225faa5137679119fb9451c6ac9c6a89988cfd6a54c050e1aa1ca874cad4a91477e9ca8ea9449d3f67ab4de3e5190a51f6c1213115e899495c28924e7ea22265c29d084933278892792b3d3e8f))
(br 79
(k 10 0x7896a425ce4b8dead22a3c4de8f11f9d92d45488c266e25d37ab8a6bc51522e979fadcdf0de47d2eeb)
(k 11 0x2123f4f14763f371e28496a41e0295a3a4acad4750737cfc1e31f9ba1c438e721eae15a6f8393f03acfcae37b25be4dd273bc93aaf1f07d3a96a84a2f3f2769fb7ceb5ba5c5095a5287ca12295e2ad43869244a50a94254a75add2e24a83a949da8e93a7eb72127c99278ab4de0815a88736c25ce8f))))

set_option maxHeartbeats 0 in
lemma subtree84 : ClosedState 218 (0x2000000000000020000002008004008000002000000000000000000, 0x80020000003000000200000000000000000000) :=
(br 127
(br 107
(k 9 0x7ca13310e198c547c94755e823847097aa6c261e424f91f29d5fc94296a24e843c6f4ca94bd659314953560c64a8aeeab88ab0499b98a5264c15fa9729)
(br 83
(k 10 0x505194a5770b21e333bbafc516ef730d51f8e63380fcd7774fcde38499354a6910b69f9fa9f24ae523208aa666aa6d9c5766a4669b7f989093864b0f)
(br 95
(k 12 0xb310ab92124a5faa52523c52dbb91b4cc7cc945c94a6fa39d44ca62848e126632133317caa64b53149572598f142451d534d533191c23a9333152c3c2968d886571724f4d8d54e892a6566384f114592be44cc6478a5681c254a9111949515708968b992b85fa9f)
(k 10 0x2cf2b0e173d1c8aa4a789f2099b3d2ce794b94608aec264a30519262f91833525a306628c8e14664b4dbfacf0f08ca52e7132529526f958474893113319494536cf0987b2c24b0309f47395ce2648b21e1eb3))))
(br 107
(br 135
(k 11 0x385093b454ccc8ca64424ed5486a983095e8a124a84aa492b0492bf5c29d92d1fb31495194c95c5c94e2e4c11daa9a688aa42a73b676152d525a92bf4c170895cc525153194c9bc509525c9324b4f97e81bca6a96a9094958287)
(k 15 0x2321bd099486f456622944951546443378a6a912529a32b99b9410f9bbc969611992a2a43cdefe8f1524e8928dea97e9214645ec958283a7c3f4c1a0a668489ab0632354c1908e13044eae62a30447ae4245f25ca944299a60a12990d523df23e5329d92afc9b915485aaef))
(br 67
(k 10 0x304ce24ae13b4bd8d919212ed59c3c92a36384de1c25e9723853a5b1c2549bd761c284cb4306925745caf613252128a8657c8d5385eb311f2769c2528ed3862a2a7092e57b1987a3c3e4e14264a3545cade5648842ae4a91729923c7aace1eef)
(br 157
(k 13 0xc192cdc455924968e4951522a6fb9a3c3e5969b929484948bb8acac8aa5b07b392158c9a9e387a39094840ae916aa523e4b9294e192aecc90c192a7c306425c4c192d1edebf12d83acea396f51d7e51ee62e71b51e6eef15d96a2a4b521a3921b19371214d53123a6c46cae2d8a53dafc9aa2a908fd45662a7c395d0bf32df254e122e55d98cb414ad53057e77c86df0f)
(br 57
(br 135
(k 9 0xb7264425422f5175494acb0e14251225ae13c5317a8b9262a98ca3c448fd32e568ca9c2f5967e8995b8f125a92c24e10f945d72548b94ccc51e9b)
(k 13 0x12b394649ca5b53cfc2d8e19ba0e10a3d96d4e9f2528aa5a304b78c87a8f584ca45295319b78e107e8bbd6fe4c42358319454688d1304a97aa12235c22f4e11d573254f92949498a4a45e7f4b152509bd761925297af572a3c16e9929cb61768f37a6eef))
(br 77
(br 135
(br 43
(k 9 0x3e4183197a840b2cc10fa408f72584af45fb0eb9aff171024ad2d15325848f998a641ed6a529725493f609fa61c4952db2dfe36e1)
(k 12 0x791f23a9154c875708849b57a1f25a3862a3713e262a93c4e11c23713270a2a7890d1e2f4e7239ec538b72391726442af45e9c24cc551e5b1322126d5e9c22d8ed26418612bd1fae13d93c76878c24ea294ed3e62e0e319112488c246c257a3e519125a3c245bcc53215227c947e9833122f1b119455259b9254651547d1dc267))
(br 79
(k 11 0x2e45c95331424218b62a4a627b845e80da811c4791ac95c2c122e45df219c4f2a4850fa6d2429687d988bf9295dc2fd0752f492a628f2d9ceb7119485c307)
(k 11 0x5b42b848ea383d91c708e1a3a2e4f070a151546e8e57488e13f494a2e24a857095d76bf0668a67c973473a8bd4fd22729fc1b8fd454f94247399c7ca125c9fc8622b312e4f942430b84a62960e13c9023aae57e53092b868e213295b9258b96d762f49497af50b994b9dca8f)))
(k 10 0x1e32945c43d96538a947a644c91b37a0e27d4e1fa326333116f291db25478c94fc8f35ae4a6a2e53464922998c8b2c3e56948bf1ab0f92c2413f314acb63593f43d4e3f494c651e465214fe0e27c1ec4f4f9528f29e4ae1)))))))

set_option maxHeartbeats 0 in
lemma subtree85 : ClosedState 218 (0x2000000000000020000002008004008020000000000000000000000, 0x80020000003000000202000000000000000000) :=
(br 115
(k 12 0x812343a95c672b4494a0bf6628c8ad39652394e633a641ca730e7297fa1eb70752982b4ea4a56e53758530cd362dc94b950f39a3c4d8734784dc2484a661e38464a52f56784c52d495da1847525ae5496829925692b8439ca5fe7b0ad67860cac8ca12ad9f88ca52ad7f9194848ca1290bb498a428ccd61e87)
(br 91
(k 10 0x26228a8a9eb314b5923d47a9d72d0991a2f5949f32572d2c9887322dfe1f264cc445bfd0996864a56729cd4323029a3c674d87c9db2d1a252bd4a1439313fc629093acb45695252bd4a132ce70f)
(br 103
(k 12 0x1fe990a5988b57fab43c4f9132c9a28ad4ac7cc3c7ea5323294c99887c9933149456ca5fe851367f887bfc72a6c3e61e874c87ca6c3fbfc7ca1d5aa10ada5c0c96a62326523255a4645c943293864af5)
(k 12 0x1fa2355a0d73fd42ad45b244fcff508f51fea156996a50ff508bf818ff1de7fa8516990ff68a1294881d1c95a8e4d90f849aeed042d5e4632e1eff4c88540cf512aff1fe3fdeb291fe81a659217e7fbd49bc0dc27b256569ae4952d878f5232789323bd0f7c9fe8521e7fa84cb528f526f030d77ea85c287))))

set_option maxHeartbeats 0 in
lemma subtree86 : ClosedState 218 (0x2000000000000020000002208004008000000000000000000000000, 0x80020000003000020202000000000000000000) :=
(k 10 0x2942b4e6528f6ff0a5264dea39ae8f11952a1c4f90e1aa33d5a5093e6f13e4396d1e29ce73daec17b7f39c219ce8747852b2cd52ec52b5d7e294991d473a445a93252b5c4951924b09739ec877f85cc64b78aecc6fef94243fe323fcaecc5457ca12992124652125698a6f157088aa2f3148498c95dac121225a84c95f2234b529e3290ab53e9b)

set_option maxHeartbeats 0 in
lemma subtree87 : ClosedState 218 (0x2000000000000020000002008004008000000000000000000000000, 0x80020200003000020202000000000000000000) :=
(br 57
(br 101
(k 13 0xe721cb706a9326f548e5528e55bdbc9496e14a2d3774c9bd4eff1213c440c244c52110365566127ca94ae26484af5ce0dea90f637a951e264928ad3466284a4224a4acd198c25214654a6f53827a6c496122949914a7598a3d6f0f)
(br 93
(br 131
(k 6 0xfb9f95cb727c14b29485f6cf)
(k 12 0x5295a2356f0f1f2424f9102e17ea7c238f95bb3c6489b2a4a5679aa1bccf56bec16e8b56bbc26e1e3d8de2a50ed70a1214de4fa9c438a91eab91caf93853e2a59e15246b85095e8b90a9284de91b841bd235c952cf2461426f948a12a65ac97e83d898c3d0e214f537aa5aa1e2bd1bc7897a871ea48e62cf5687ca8454942eb1e24a4f150952f515a48d0f548bd4a54150c256e8f))
(br 77
(br 91
(k 12 0x1d612ff22e11d236791523294bc5097f8d13c5154251ead04748d9e3c4265a2234851f49960ca4f97f8eb252f547b948b8574c921424ea1323747899424849d64607592b451918a3a9db214248ca129973a7c425194848c87584a6424ab9909e284af4849e290bb496a62f923884c943acc51f0f)
(br 103
(k 10 0x1ce5e8a947870a4298aa5fa48e0e9f394738a97ec3c454f598915346522e6423d4bd8c896cc53b3fdf2ad)
(k 12 0x15a91a1eff05e9fe7e08126552d73944a69628646ad7f885284a92f44c54afd14242519485355e8849e2bd16c849f2a14cab61e57084ab4a92628bb0496ae5da076a64755ccb43aa844b52187cedf216c8d1fa4c98247ae5c22128f11e465093b66e3b5f691b04234a184a32424a12a4b990ab57a9f212262acc3c3a8fe9f21e4fa3d7227d0f13eb97e854a45aae7)))
(k 10 0x11e9f29450a64a721276835e2aa126294bd592ad0b9908ad7882855a9f23e12bd0738dea92dd1e212ef29c42446bb50e8f56848ceabfa3c9fafea74f877a2c9f08ca652973a3ca7728a70a93790e8f0b9769255ea7daeeb))))
(br 41
(br 93
(k 12 0x20426e1e8b21e40b9c205421c29a9d42f85f7d8fb73a053647b3c43d160eaa10811a4754dc244b529348eaf524a98892a8652eb47adc354c97a9c2384a9285d66b94e6f15256a0e5f89d6b8eb35ce10c938552f50d787af51e2f54e7b1c211eb93864a1c3212dc7a9c25ec9507b1870a047503aa84857cbf4205f2b723290c1d369f)
(br 69
(br 91
(k 9 0x649fe326622524cbee13152527c992cd0ff7295af122a7890e21e9b849d62128110f84984f17faf44b5254a5364b447c944e9ca56ca57264887a6de2f5)
(k 12 0x50ab435c5f1d55ac90ff35c7fae50a35cff50a647f89b87af4538851e264bd55a15a3fbad7a7b05ec3d36cf0ef9584ca6e1e385ae1aea15e8fd1ae995c82862a788f1425f6d5172789f6bd56a1c28662709ae7f8ed2f498a65091da5ea1c5eb5c56932ff1fa4cb862a3859a262f93847da1c7db5c72bfd0a9f))
(br 77
(br 115
(k 10 0xe526294ae487b84464e1425324647fca494c255a24b09484395fe3951f295b9841d47f2fd322dc33d5a72a665270b346a9322b6524b5254a52170a32242bd1223a8e53fa648786e875ca140fed523284a652242447c647ea5a84ca55a1c2fd4f9214b498cd61ea9)
(br 103
(k 8 0x3d57ae526a485f691a7c4c87542898a15523c4855e96f0f1153d662454d12865290854af6323347fa15f2ad)
(br 91
(k 12 0x13148c4641d4da4ec54f11855a3ac20652f572a3c46496a8b29a5a563e4344f9264fa1e2f540ca5caff131425f6918b69f12d7692d7c91903dabb2530c24f14853f5e92d24b09112408ea96bd47ccc51f0f)
(br 79
(k 10 0xd726af53fc6bc842b52523e8e7f8448eafb91c249093784a5a304d1256b92a5ea304ad264b61a2fb42bb44c552334b62a57a23d073f49aa4aa95087fb950af924a495ea3f65a4650aa5892dfc92a2b479b8f525afd878891d4811fe852d88ca5a9288f8a9b436aa572e1)
(k 11 0x2147fb54e102a6128fa3af46b87f568ea2a43f9fe879521d5728521e1fdfea14c83a8a9103296bafc5f919a5830b5ce52b652ff1f73f27f0f5e95c1f6ad18240afe309f6d7478424fb5eab67e4acad24623357a5b5dfe1ae850f530861548429d572e10f142521b5a7e304a9214f147af61e87)))))
(k 7 0xad77adc56848992a97a846529bfaa5ce8f0d73957aa7))))
(br 33
(br 93
(k 8 0x508bd43a3c7289f252b75088727d7a3b46721dce3442e68a98c959e9b21ed7)
(k 14 0x2a57a73afc73a3c50856bbc8f8a8e12dd9a8b0b73a95a4f8a9348a50f93c53294addca678395fe9fa1eb711a23d72870b93062a54a7c4664acf5e93f27e384bd87a1c9fa1eb71f29f24acf508ff1fa90cc4b7d148795b090a2a663284b349595aa97382f68e7b047c957a305257aa7c4f99f370ae5b8e12f4f70f55e669b11e0a93368ebf1315bc3d36cb))
(k 8 0x29c2fca775a2c21c9e33c872b843d1657b993f1ca6bbfc72916cfab872cfcff10e2656e5ec3cb64ad47242e524284c3dce9b))))

set_option maxHeartbeats 0 in
lemma subtree88 : ClosedState 218 (0x2000000000000000000002808004008000000000000000000000000, 0x20080020000003000000200000000000000000000) :=
(br 73
(br 159
(k 10 0x1374cd2b13e6b29654d4b35bac5f9ca4fa6d3b01be76c126451692e18e8324d66f948d3085a4afe4234cbf28b334a63363)
(k 11 0x2c6a98a2d4d6395854bad679992b59c8ea52ab5ce762577311d8ad4e6eef2669d92d4551d9ba3ca29332cf2bb1823290b8523334d85dd048ca4246697336b95352c95a3a5d8f199a9652cf1969538ad9e76bf2c6455514b545b38e135e661f278cb464c56764ac454d73b3788f1ac9b24aa9cee6e9f))
(br 105
(k 9 0x11e67ccc90cfc26e9fca5ea16f19485d6ad0f116f3f7a88b2adc32b2822fe569b92138450a42b706f55854a3c3f8e6a15bd067f1d13347956d7)
(br 145
(k 15 0x474cd23290a5a50919153215292d2859a33c7728a8ea85c227daeab2c633ce66baecbb91db39212434d17790d244f99f4b16352cbbbb860a431d394ad2ed29b7d157a52c8ed9caddbe5a1451c31d7795c47adc70a4294b3c58f1e9f5082a5218e9c2cf3b82f632516429f12b708e199b3eae9b)
(br 57
(k 10 0x4a52126eeb32c94850c54cf27e6e3be5623b3b23aed3ee7eab06793f254a67624294bee7f630b733e961166f15acf27e6e23c9f1364f95256b3df6524a2a844a59b2d4ec236aea9afe25b199fa7c5699248519528ad94b3d5733)
(k 10 0x8f32c6ba2c2fd22728bf2b96e3959e102cd52cfb23290afd3e9b15735d3e67a7eab037a7d52658e1458cf27c1e2bd3d53ebf4d8d754c4659a9f07f4db3c19c7f4dcfd5643)))))

set_option maxHeartbeats 0 in
lemma subtree89 : ClosedState 218 (0x2000000000000000000202008004008000000000000000000000000, 0x20080020800003000000200000000000000000000) :=
(br 155
(k 10 0x64a3c29a2ccb1aeab0d13e4aba3870dad9e9b0bd3bd163bc8717ed75588728e73afc72a3acf4dc8c5f90e6583850ed751d370314a47498b5d92708c935d473bd564c4e11c2ef43d0e1c264d14a6a6a4b54956993314759eb31c238427a453b5f88cbbc10a6fb99df3b648ef8e87c8a7aecc43e6d69b0f9988ed59a1e1e93)
(br 173
(k 10 0x2fcd70a3d04f9929478ca629b1fe5f9479184759e7fa84cb3d66a282ef23acf0e149519a3afc2799e3d8f93b50f0f96917192a6c3e62b3)
(k 11 0x8564cec98c3c24e82a9a764344cdea7fc6531bfb2c252ab99859c861a166e10bfa38ab99dfe4a21f53052d05ff5705facf174721f338c90f98b5c2e6932cea6a594552e4a4ed4b9889316753a48d74ed2119af91f290a665060659875d06e72526a253454d541598486c7410c9b9ac74549a6719096a52eb49845accd72529b558709aeb3a5d26aeef)))

set_option maxHeartbeats 0 in
lemma subtree90 : ClosedState 218 (0x2000000000000000000002008004028000000000000000000000000, 0x20080220800003000000200000000000000000000) :=
(br 127
(br 157
(k 8 0x2dc495293d9254a4de4a4eeab2122cf254c55a4a50995a1e731298690f989091f34735e4a252496136751e5693)
(k 11 0x424f1a2a924d47b2dc2acb7a49252dcb4a52a7a2ddce628a35e937749d8c988d14a4a90f1539263c52959cd6a22d65ec2478ca68a0a9266a2d1156f11565b8f149966a2ca509a0d9c1bd4e598a92fd09465275317f56e322e6a6c665a50443926099529a27759c6496a8af9929513c4559262ad671995821d4a73acc2950e2969a4651d43c4287754c95154ca4ca8932549e28caae6347))
(br 135
(k 11 0x4ecf68f0a29bd4e5b85bcc42de634d9da6e7326e1ee8eb303d9254c4e6d537848aa44c51949552a51524c519529cd1e5fc8f131479cd6e2569b85751e4abd10992add37330f198aa24268a3c49ad44509e3451af49b186bdac3e6637f151514c192d9e66485190ee3e5373124b67a3826cbf29c77a6cc498cae764946f2663c4f99dd1e6e93)
(br 95
(k 13 0x47c6449cc4294ab04ccc4ae9b34c1e3638e99a4742bcc5364954184a4ecf2b09d2941a3313e4fe4c51d47a6d27474dc252435318e8932ad4792d9ec61311d4af670679899a2f553474dccc263214742b8df2b23a48509489776123a345093e5225dc95273b)
(k 11 0x9887a8d78ccb4b9a3234daf25474295a24d8ed2651716f4d8ccc68e51c24ee6bb126d79d8fb9989b14a54bd53b39421d0324e4a265339483d926bd29632d728e73c766e8f))))

set_option maxHeartbeats 0 in
lemma subtree91 : ClosedState 218 (0x2000000000000000000002048004008000000000000000000000000, 0x20080220800003020000200000000000000000000) :=
(br 73
(k 11 0x21a9690f92a634b1367f90d1c27ca3e4a3fc4c9f29b0993e5368f98d1c31725a38a0c34266de87cc5259db5c4c53651dfe1922ad9a1bd52770dea79f93f29ca9acc24ae1a4b5c1dca7b1cc61e35c59b8454eeea39ed7f2b17e27c8f2fe4a1528aa4a8f27cb5a968a89992afdae14129d094797f296489b2fd3f9589b182a88a9a4b5cb99362d65a92a3c538872985347936a12cc3e4aca9b5db9cc61f37)
(br 89
(br 155
(k 7 0xeebf1fc7b25a5095670a1ca28569c329a490929b313865acf1ca17ee19581cd32e142417e9994bad92e7)
(k 12 0x1f72d1294d5256797e49473929534f95bcc61f4b282a58a2a825cb96ae52cbb14dadc3e63232521eac97d87fb261a4847dca47394a5bc3e633f0a49ed9254d6e4b422c9b70b9d7e534a2ddca682dd4273d452da09093268b6721f537f92d2fd23294c92ac08b70d765230499324a9a0b9c559ce91d5cae93168896a629925ac92a68284ade7f2b))
(br 145
(k 11 0x25abf0e1136992ac51d36e75fcc417f45bb9312634d12d4d8e75fd06cea3909504e74b67e2db5d426af2b131b7931a3a7efb09f21c9b4788b1c29b7392b26eaf37)
(br 105
(k 13 0x92c3c469325292510b314fafc4c411e45a85c2214f52854a55c968e08fb7a1f310aba2c70a3eb7259db5c2e59e52898d1c1ec98d1d1f3b5bbec052a3d0e4fb85ae07370a7c5c94a87878a5096a4ae12951e8708f70a7caba3cdc274a1132a7708e114e732154a29cbf4f93f5596f2b)
(k 9 0x35c9887b23e76293294844a557319fbec545f6325560ce54d05097f8e72dc4a4ce5baae7e27cb787cac13e47aecab0ab1328f9fcc5f63fc94a126b8ef0f958c914a4f95a8b2ae6f53)))))

set_option maxHeartbeats 0 in
lemma subtree92 : ClosedState 218 (0x2000000000000000004002008004008000000000000000000000000, 0x20080220840003020000200000000000000000000) :=
(br 91
(k 11 0x3161f634cc6098a28f0950c8c296a14d859d9e9b9192111647ae499a8e9dc25a6fb0ab9d8a4a8aa0a865628aa0a8490a12a28f948531b1d1c51c8fb9ced260a187a6c939987ca2cab13168982475429b91bbc1ff4172a3a4c61e172e5476ae1526099f1d15d3be630fa582b6628ea120eab92a5ea8f23a989267a8a5a6c8750bbc9893177c3e8e2528ed5c50d14516ceff2eea2c3e56b3)
(br 71
(br 153
(k 13 0xa52a47394c7393e730e729a2c3d86f35b4c4fa1e5f93743dde05ec668f370bd9bbbd0f0bd5cafdae93054bd66e878a95f8609452d4bf48c64f94257a060c65095ecdc6bafc84c3d261324260a475095e87ca1503bfcdc2f493b3afebf26f0f4f8214489cd5a475095e931475533767a6c4d97201ed7b47a4aa612fb)
(br 157
(k 9 0xfb077a1c9f4dc0c3ed323ecbf5290e2a4a52b4fb3d8f92128a8e68d3ed3e4253126a5163b3767b4cb787c9c29f4766e779375f83797ebb51ee693)
(br 163
(k 12 0x549095e87ca942d4eae11c284af50e2f4f94f9194244dc66e173a6cbb04c94a6f1f27b6b896899274a9296337f28a969093d6ba9acdcfb43b4c214f5529c22129b17284a345ca3284a9452b85ceb31ce878bbdcc4550f27cbbb9a6d7e1c284dcc8c9c30f7787522a84a1e99474385091c31987a1e6e1526b0a970a128cd8dae93)
(br 155
(k 12 0x1cb5155c7c9cb4510f2750e678f9424e14fb4c4f90e1728c9457ca129f4dc0c7099eb313621c9b878c12845e9c2a96ba4ca2a124c5094f9ae505591f345728cf27c14b5d87a1c2b542d7698cf14172b9d662cc4c5094fa6cd7818a93049d4240e1aedcd0f0f49a64a2a126b9457285154b98a129f81887a1ccf26284a7da659b1417ac1396963868b1d)
(k 10 0xb18cf39ea3312a34109b6b9cb2d2127095d98a8b0f28a9a9633951da0dbcb988eaceb757072dbeb63944f99f63232609cb1db395b11d59bee2e1ccb3166b9a4e1f4b)))))
(br 61
(br 96
(k 15 0x3ed3e9b07fa9cbf558d52ace10ff5590f70a14a38fb4f87d87af5373309ba48a4a6dc227cff29cfb3bcbf1cb295584fa9c8c89f43e1243e529b5e9cf2317e7db4c539232acff26e9f4dc0c4dd0f4d8708c29b5f9373fcbf43d4e9306897f314c91d256ff40cf55589ba4dc252c51656a3bfcada8ea5c3dceb3)
(br 76
(br 89
(k 7 0x14b472a31d28e98a8af92562968e43c8ad1e62d1081d165633ce79b89339e8f091ce9b95d51496bfc9bb3e56e1)
(k 16 0x87aa4a52ac84af4778a72fc6b9dc72cb5562a4d14b47fd5c879fe771f227e12bd26e5fb9d361ce9f7dc8c7797e2ad4e43c2d4a92945494a7d315c27c9a285212bd4d87326df73306121522528fa4243ea1456956776b9f6d30f92567789f9bc2456b4537031de6b8ff1530f4d90f53842a1b2b0613f8912b89e9b35d7e93))
(k 12 0xbb2aca5156bf2069b1222443cad5362d4895384ee57092672152b842069b5a9094a54a24d4ed11ae2fc39a069b48976f9093779f6474679a2914d93348c87a4d4ea90e68a8b35d89b26eb38189b206cf0a5a6eb367c646a947989d63ee77211ab290d3359f6bd5489da9c6b09b9bcc44dd9e4252952acda209b96c8d3326f0328e9bacdf2ad)))
(br 171
(br 89
(k 8 0x26eef2b6516e62b44d53256d6d7391bfc9aa3a346527ca6e26f093947089ba1e132b47532cf)
(k 12 0x48c385a65583063270aace74d8bb2ac91a6d9f2b02b4e6d324c3047d316327090384a6d3e0ad99a6d9f3709b24c4d85349b84459564da6446972608bd848b9909f2ad4f8a0a5ad328294cec499362b557331564dc8dfed71569d89b9989da12ab81896a428ab8435e569b8d7a3a768eaa435ca195ae64d855b5c7d29a6526ef))
(br 181
(k 12 0x2c60a187a4cb3bbd2424d032ceee38481c24599a729b3d1460a4296a8a7fd0427dae27d7e1422fe5a9908b2fd32e7598d7145b9a1eef1734d9aebf49d1cb9ace2cddf4b145778aec261e2fc87a1c708d72fe129f33da61de5fa4c70a12e70f93868acf59cdc0996b9de9b94d1614e14daf0f0e1878bd9bbbc6bafd2617e0cec187a4d3733)
(br 191
(br 153
(k 12 0x1354a41eac19a887a4d5db2d8cb885f8eb4f99f19426ca9a8939482fd277710f6b9f765b1d445590f49d342fcfb4589f4c53717e3ec5fa147d97f5d4f94d3626c8cafcff295564dc6b9feaeafd2747)
(k 11 0x5043fe92a088769d6c126ffa4951a0d8caea5a81a8239c2cd0e4c5093853e67b4d03a890d1f2aecc44fb154104cace124344c89967aceb240d4d5666351b9cdc3eca11ff2d4c94a132e14b5214255626270a12425369915157532ff7392d0bf70c545f9cec11aa1fef9466ca465611ab598a8b79ab599087fafea3734986ba7c575ae1328759bfda747))
(k 11 0x10f2fe92a5ddc7ddbc12681bfe8216693a585fc2467b944f9270f54415c9f4d9274b99d9c7f99e4d93b699675b12b56d7e48c8722cbb24dde10926d56bf43ca5bbd67470d324cb3a3ad2b0824caba3ccc499094faf503b389da7cb3ad8ab1ce9b0fb4fb4c932cc27d366bc0c26cd324d034fd46df37)))))))

set_option maxHeartbeats 0 in
lemma subtree93 : ClosedState 218 (0x2000000000000000000002008004008000000000000000000000000, 0x20084220840003020000200000000000000000000) :=
(br 106
(br 155
(k 11 0xa68f05375a2c6baaca391d67a6c4791635d5651c94b9ccf4d95d4fc33e12bda6867a6eaf2311e23a8791da3a3cf655847c3c84cad0ed315614784c8c23e13154dc0c54a7614ec14248494ea96b8a95acc9084aa4a74797ed78a894bbcbf959292e73112911f0943dae1e16a54bbc3a8a550a3ca6aaf3b1c28a8e15493360a12d7109a3a6e3a93)
(br 149
(br 171
(k 9 0x22d0926c559261a62acd3399bc93539234dcfc4a503559212764ce3aa125290b5d26ef)
(br 181
(k 9 0xa74d5767fa7e7314e43b4d0309ab5e1e136a135dde35d7e93)
(k 14 0x51c29526999ec4c62aa290324e4299bbc2768b26ececf1234cd36424a92dd26ff266499293fc2ad7b09918e1426fe2129b5bcfc988e1266f18e89fd264227ef5949214a494a3a51ced90d24708ab21c9b3fde32d0c12a5518e8ad2aca9968f1304a9988a52a652f540c7fa1e93bf8708cf90a53670bf99a47471763c4a949c3cf62529b1234d926d12a56f4d)))
(br 152
(k 11 0x69cfc26e462b5a6324bb51d1d49afc4cd2364a3a13649cce8eef069dbe7648cd3a382ee5b7f0a794d8d3334e7efb0ffb3a8e9197f23e66d72964750f9d8a588f9dafc84beda6425470d7b3a1e3bc54a12d726cfba3cb64651d3b1f617f53bfcb4a4a12948ef54bd6663bc34509a3a66bf4a49da9699c742fca7b9c3d274d)
(k 8 0x11d1e26bca435e4632499b5e52266eb27699b5e42384819272148e3aef0a9326526b85367f238489dc263afb060c742a4c12fe66d79485cdde5fcec5f9373f17e6bcce430d))))
(br 96
(br 166
(br 73
(k 11 0x43ca3a7621f31b9afc868f598a32d713616e4668f5116f454cdfe156a72ce7e1da7b5f8a726cb335c5fcb799cc61f2b0bf17e910bd47b5c9f8ca524a44d9095ec661e4ecab09b0ea6b4faf63b37)
(br 129
(k 9 0x2fc91a3a8f13ea71194fcdd2b1314ac43cddc2b30ae4697a4392b4dd3e1df2313f373d90946499c751747a6c9b91d434a3cc656ab)
(k 12 0x9fa531923a6b855c85292bb1970cac2bae18ca522ae3b3712b7fa6226e3a485da2bb194744cd372170846c651d21b331c294c85574908f29cd71ae8ec345bbed374ada60e577c851d27e7f89b5bcace73b11d4c426e6333262ed4f81cd372b5b87d9131d46556f509bc8e121372b247378e93f13f43e9254cac54c364223b0d1564cd234dcac84cde520d68f2ac91a6e32bd)))
(br 155
(k 9 0x13fa89094d693151c26ba0a52450d1613231664fd5635dc227cab2469b1ae935e8ab2cc6ba4d93191565988f2cd922dabd6b9c29d8558874d9270584ca4166e71bc934781ccdeab1d69326e7e0ed47b4c425ae930bd2864649a6d3f1d)
(k 10 0x94bbc9a8d39f88ea8eff2b73f5985ecd5294cdde17b354cdaf1913b698eb4edde1571d59894cec49ccdaf0d09a9cda6498ab4d870a7c33aac9326691a6c21da62ace739ace7e0f5a4a8a9aa5281aaddf2b)))
(br 149
(k 8 0x3944b5215992d24d174da144b49398a52cd23224c76cb6623bcd324e7624dfe7ab4498887cc496bfca0c7487bd566a9)
(k 12 0x4a4949479695b8ea1f1943452e3a464f13d517878a5a3d0fa3cc48ea5228eb324e421e29b9991d9184991d43d673f1674717b238c9294ce1a27690a671d26691d1c7a94b4ed334dc3e62ef11d3d459a4699a7709a489b15a15a998491d43c9f2b5722eda252d334dcb487cec51d6668bd662fb))))

set_option maxHeartbeats 0 in
lemma subtree94 : ClosedState 218 (0x2000000000000000001002800004008000002000000000000000000, 0x80020008003000000200000000000000000000) :=
(br 117
(k 11 0x5392554b4c618bd6f94e4fa2e971253baaca493e515be8dd4c2849d4b9362de19eceab25dbe1674bd25de25d3f3326a1aec1998c10c95e9572d6f8c92f45d925649cb418fd2c142a9a496754d5628480bc4808dea96992d47d493441367f27cea5b86b50c5ca737e973f)
(br 107
(k 9 0x99af44d6a6958b7d069637c4fb8686fd15b54d638f85b5558bcb535a5861a2f1f17a61a2e9f14a5497adf0c24ea2e6fafe861425494adf27e66f9)
(k 14 0x1293e44ad6e4fc144fdca4faf42a4c92dc4296eab77c749f8354712146fb1afd3f9593e4fcc927dfa2fd3f47c8fa7f552669f7c93f0a9316c72b187378a72d52e4449132557430c94ba933377b84325f225c224a114d2f3f4f81cd3e9734e3e2941dd42976f847516b185293a508b945d5e562841ce52a529e7e56563999bddec3)))

set_option maxHeartbeats 0 in
lemma subtree95 : ClosedState 218 (0x2000000000000000001002800004008000000000000000000000000, 0x80020008003000000202000000000000000000) :=
(br 97
(br 143
(k 10 0x1f27da447da029507da852a4697c17680a548d398a11d6c9429dc429223ad6335867aac516c6fb39a9c1d649df273558b5ab64fd45b18b1be64e737da7c2ae863ad014acae58d018b92b5b9573ac7d9f3634f82e4c99ad6cee2442dd42750e260a225ba2460a9ce697)
(br 159
(br 125
(k 9 0xaccac0f295514bd38aec5d8bb4b9455554f63094d8d4e558ab969bca88bdb5ab64b4bd0d689276c69f)
(k 12 0x3bc358ef5714a4ecb4448ad4765282a841d489428359d5429f29c44894a84d67e8a126c449226b7c911284bd14ca72cead9ddd60ae8b095a84be4454e7303f399ac429715a5426f16a224a12aac9429dddeab0912ec44a7de225a5e9f48897b552aaa17ca5c2b2a1295e28e844bc55a2b478cb4ded3))
(br 79
(k 11 0x4448e8972add6b1cb5234ac2ac4b6b2df33ecf33067cd5f27ea5650d6158cf1998acbf4416b22f68af929aa0a6a2868af191d5c678f13e4d7ab8ab07529963539cc8b20a7c9f6305566b33d423ae221163c9ad7b27)
(br 119
(k 9 0x142476ae55e662875728656039a8656a1d5d4e6f2222452b528854e92b508a0d8ca4ccd3653c8c3b86f12a50922609cc0bf114aa2e860aca2e8656529a2d5e56ab)
(br 103
(k 10 0x244a1214286918886b429cc1431baba56999dc28b2b50ec6998b19ac739387ca842154277085a19cc1a691399aeaea706b1dcfd528f94e871163958d3359334aceef12b6a1be5428b12258c524ef2b7d8509e478942850ae0bef150a2c458a13c8ad488a1429de469b)
(k 11 0x2f44acde20a3b9235b4ae46a107ed5e4637a943054296889888aba565f45885284de24e889cd3335aac88a6c2aea11732d2f68659c6bd5cbd50c9b99a5697))))))
(br 105
(k 13 0x3c522d51964b8f6a522e1e2ad45af45e94a7d8e12962e3ac95b854e14139cacd71a22b491a0c9c92a8250696eb55878973275bc7c7c856a2dd612f1f445c215a8b5e81d5173852e3f9cc56a2c6f5291d117270e645bad6e1228eb840df67a0c9c47c3f398a93b94b3c4fe37bad573f0918e92b7081bd22ab0d639a9c5e87150a2e4ecf)
(br 113
(k 13 0xa70a1c44a1398ad15a15a93a84de731ed2e48d36c90fb48d2739840646a72851623a2c72d56d0d234db3c3d9234588b4fc4759f234daf44ba4e25ce6073509bc97759233bd3f4dadc4b49b1c35719b633ae8658ceb8f8a2d5e463ec458cd474e139a5e7e9f)
(br 145
(br 77
(k 8 0x3ec7cafc4594e5aa667da7c998732aaa1845af68b6f7db3c26767a4a224cd42ef)
(br 69
(k 9 0x2c6cf2debd0509736f7d96f285df1d1292e455be65a4a4b93e62233d42cd0ef39b848897a5095b538abd84aadcd5b6f9492f5f727)
(k 10 0x49c99adc669ae0f254af64e9f24e5f86bb7cfb1ca733f96e1cd9e1cc39c9d3ebb266a2877a463a708bf13a9f6b8771422fe926f0cd428e5305224ea7c6f8fe3790e4e19cc119e77d242aa516b7276f9dea111d508a7488fb3bd2a66c4456d67779f63ed9a142df6bcb4e6ab)))
(br 57
(br 85
(k 15 0x1f76f4fc458df46d5c9aa3a3e6824759e475f72d072bbe3a37dae29d4175a844d5d63ad1a67c7c1424499250522ef8e868bbdc26b844b44a775c44608cb728f919a75a8a14f735154193a84cb445be384c924e49d92a14453e5259e4acd749cc18f83aeab1147e7f531f23e65a3e622658f927dae1f749284729f31132e4e196f9708c7a7c14359728ef3f1be4d50d9f93f1114b59e223bcb5d733)
(k 11 0x27e8f8d532488b85de4fc4dbbd6e4f84ce928885ca2e5a9b67d2c2dc9f968b7509966f0fe22cde35c8fc9d3e24e9f2524fc9fa4a6d92474a547d5322227c548b92a55a9b96d0c2b65b3367bec2b4a97587545c6f528cb708889333954245e5aeb6488fbad3e2223951725b3350bac8fb2d6e97))
(br 153
(br 33
(k 10 0x16e569428b11106b45af57e9f1c249d6e1f36349c25df2d73853ecb1c25b8d5222bd1112f4f6c927d7e9b19626dc26b9491caf13e64e59c2255b111523d916338fe224c92a53ebd116338fe19d3e37a85d6ab)
(k 14 0x26cbb9372d4442dcf94db2c33cac9f294adcc9968c9508bb294b73249788997630a4bbd3627d96e11162fd36378972fd5655c152fbb1dfd3ed70fb2fc975d8b7d24294a1585f357558ab2dc70a7d972714e549422ece152896a2250a6d92444772856e3853f27f2d4455637c6faac3c9be9725a33956404c93dafd7aeb))
(k 12 0x8fa22508ef8e9c2ab1f6285568b13e19ab70fecf27d776307b27d16224a147ca5850bf6ae9f088a2df2bf55b5c5f93e678ab0ab4f99f2d6f8103635bd760fe5490b6322e3acf27c4fcfdf69b12e4d916282c923ee115247d4ebd3d8de23e9717e4463e7b13f5e94288a2c6f5596eeb)))))))

set_option maxHeartbeats 0 in
lemma subtree96 : ClosedState 218 (0x2000000000000000001802001004008000000000000000000000000, 0x80020808003000000200000000000000000000) :=
(br 136
(k 11 0x5b46fcd44ad5637d26599a75d166698678d355d552327044d554e5ab849a9354a6bacd29294912569be28e4fa94ad76bac6296a15ab5a4a822d4eb1a659c9eaa16a7b37e6ab9)
(k 10 0xb3334729a2a0ae4669453b67628aed75ab44d5415e9562b49f2dd9a4b4558bd4fbb4a1a9dc2cb0ad529965593b17a55bae8612eb77185fcec5ebad26df1a610e9334c69c9c2fd2612763a1ced4a45c9fad44ad4353a2f454b5c216656dac29d2256d0dd6d50952a5764fcaeca44fcd59a27d355c84eebaf92bb294d49d896aec3cc04ee5f95b595289f28627e7e5d555a3a9c94ad5c2fd))

set_option maxHeartbeats 0 in
lemma subtree97 : ClosedState 218 (0x200000000000000000180200000400c000000000000000000000000, 0x80020809003000000200000000000000000000) :=
(br 73
(br 117
(k 9 0x1092a47eae412309122a96a8a96f9dc6f9fa891bf1917ae3)
(br 107
(k 10 0x4941564f97ef97ec5c7e9558883baa5ab091aa7e8e53f656304d58ca9c52b7c428a73c9221dd52ed)
(k 14 0x11ac11da6aa44465963f4cb84a944f888a7dda8ba4a5a9252d4ee53b847396e424b527cf6778b73b8771ed4eb914e7e9965bb3476a12385128c8d537dde3f4b737cee494cd1da5bc24e171877cad1927d4e73119224a93e59a38cef5c9253e45abbced708771c276b8c2252e399beef84a1c19c734f84fb8cdf7e8a943c5155d848b329c7754a45da43c5bd8c6aa36a721254b7ddf3b)))
(br 57
(k 14 0x32cfb2a438460a352a444fd1f6cb25484a1e8d10e88a454ab3084b2cdf4457a5a8489dad554865a3484b5566232cb52a5c8c8915288cb2d7a464779ca973d99ea7182548a944454942fd3b9091fad7448c18c854b54fd11a70b047099a84c4656ab1093e4fb888f92e52b7e8b93e42ab095cc45c69f089528cb2cce34b90909723612e35093eb7)
(br 89
(k 11 0x38432dce8d2acb70b94b92a528ab5a8ed869c24659687222295fa2a44eb85aa5b9dc1dacb4a91a196a9528a55c84eaedc22945fb85227b)
(k 11 0x2dc9f0976b9ec3bd0e1fa88a1c449ec7ca5daeab11942497558e122491394f6eb03b52ecb4f97352c65a7c3e5966ba4e3845e9c34375a5cf63847c98284c9c46497a1bad57030b7438b7172384ea72922973d96321c489c21fa88a5d727b4fb8c19d3e294eb558a51aeab111488fb444fd52a7cf6d3))))

set_option maxHeartbeats 0 in
lemma subtree98 : ClosedState 218 (0x2000000000000100001802000004008000000000000000000000000, 0x80020809003004000200000000000000000000) :=
(br 125
(k 11 0x43a4e38e77092dec324e38edeb909da4ea568b2c3992e5e8c30b972c9d6e112b576b0460972284a92e60a49d3b2c72b528c364bf46995b5ad861a664a94c3b18b92a49f71c949f96e2c6aacfe125bcb92c6659a659a967711)
(br 118
(k 12 0x1530930c21e4fc252754d34548eb1530929545a1ab44b54a29a9691242a95c21274ed1242a95a2cb0eba0a1e14e5fb84c329b275a95954c386a757a2b043c85fcb5824ecab64852cacad12e2555649b5d52d516a295a2be8b1ad4a55bc9dd761ea5c4443d4a568a57090f1865397e9f13e23586ad608a70f22fcab42a7c61a75923ad0f1d69f35c6bab55325)
(br 117
(k 12 0x30c5992661aac13abb1729f708e10a770a2451dc2bf5283baac9727c931564eda27b64bf4729477097a3952564b04a1a36505922034d5057aad0b7ac7432c73faa95d276a1dbe825546196655c9697110a984986538c92ec9168911568a6a7632d5)
(br 119
(k 11 0x15a5bd0d030889cab70735bab4b54bb8c879ce1aa8707584add2eb30b929429dc2858896e34448a9daa9316346e76444c1495c2294222a69cec6b70eac1105444e625d0343ab6122c711212ad6baac5584ea9c3250a4e922ab6a8a5a9cab608771fc3f92d0c3093ba86ab286875688752d6ec3)
(k 11 0x13b2ecc92125554e34e4a8913e2749f13ac95589f69b44b6ad72b12625da6bf19e12e5fa7e0a4145a97e9f5c854afc9716a9f70882cac9f61b8c2845b93eb98294a648bd0c161ca602e510910949a45aa54d3b9290950e020e1156a544a5673095d4d0e212770f6bfb1a4c5fa56b30954fa4a13ee15ab8dfae7)))))

set_option maxHeartbeats 0 in
lemma subtree99 : ClosedState 218 (0x2000000040000000001802000004008000000000000000000000000, 0x100080020809003004000200000000000000000000) :=
(br 92
(br 91
(k 8 0x30cd31cc7d9a6a917a2b4e63e4fba8912970897d89721d869d0fb61a7c13f057e9f243ce51d5de93)
(br 73
(k 7 0xef3ac5a98653be4688975396a55541276f942c44849a238c95a5cd361835e869db84f6fd10e3aa0a3f5c221c75415cec1)
(br 79
(k 9 0x12e5a8889f35139b8c4689771a56c30ea40cfb61b0411a5e902e31d4e62f493a075721f4361ab425c4ed2efd12f11718c13f6067b)
(k 11 0x25cbb222b30fd5385aa5c9d43b844389aa22874e87dcfcacd5d1b0ad3a9c34353846d0a7eb850512b7e8858888938e366fa1d2ec307daed521dc61a1d3a1fa569bf5950d4e0856fd647ea0450d5b354452ecf0699f6ad4b87315ac353af46b97634c8290e70bf459c44f62ccc38d9bea5))))
(br 84
(br 107
(k 7 0xbd2945d89759a1c659a69f077778b31cdfa2cc9a9cdf23543ba95daab14e58d56698731f276a5cd3a992537cee93)
(br 117
(k 11 0x539cc4baf4356a22f5122c7355053f51d4376a441fae7598772cd262fc59b9caba1aec212bd28aa0bb64a7e8a73b4608ed56a36869f1355154d7694a50d7b01)
(k 13 0x76b8c355dad31f639cab2dc931565b9cf51828ab1128710ead2a244a7c55a45f239c25d5af91f2916a8ab24ce73ed7a4b496d0c5a92b410e3439264f8b73c9cf451be16687569233b76c244fa022dcfd9589f4052b26aaccfc59a0669ac74798865c0c739f6b334e4e58c6a9966f9fb2b27cbb9da9429cd16a99610a5fbb47cb2c29512fd4f8a73bc819deab0fd59912e72fd76e1)))
(br 124
(br 72
(k 10 0x4ec30c93449c7110c324d4a2f4932955607355a4d4edf1314ed26d513e2d63271b2c24daa6584ecd749a94ab6fafc10ebb399c63ec39bb493b3d662cc296122835737e4e735588da9c399f6870df35aad86ad)
(k 12 0x819ae3948561a7c1dd2e25d0e25cad61ad41ad5a6ba7443a0a32ca72cc972fe2e214b555a76a515625d6e27cab1767296e931ca735e8e340c5b9cd5a2ac55926bd6b84287953ab4b6a12bd0b7438852dcd69d6191728e9aa82d728f0927e1aeaba0c9c878cb494fd28287b7ca8865c3ebb1b49ced4a891565389f14e812156a555411d429ee65fd444b525659fa895283b94ed514e44bf53ae1))
(br 140
(k 11 0x1865abb4a6a6aa50d52dcad275863549f2ac6aa743b51aad758b5274989d69da154ad1084a76ed65876ad5be235051de80a9421d864fd354ed56ed56a4424d4a5a9451769d6a8ed65b84618a724c9d828a7275536a82766ac3469c2c1)
(br 132
(br 96
(k 9 0x92a9a27ebb470e73b6a64951b4313e988d13f50515a4fc96b24accb14e892b49faecec354c32f52e3ed3e54dcf4528e2f55a4f893d1dcf41)
(k 11 0xa2ad4bd2b2a50fd27ca73a9da254a71dabf0e765a257a1969f43d4ae109db543be7711498a6ab28d568a6ab3430df75a074714d39ced4a564889c3470a52de634d2b2ae8bb3ee9b3b4ab445a877224bf52868aac14eab3998622526a56f8bd2944a89749d6a52bb5961a25faac5f8eea515575a9daa2a26195705354225d67daf4779d628aac9ce025654144a94a18dfa2a829dbb55a91))
(br 172
(br 112
(k 8 0x29cd12d424d664a8fd539d4444fd5396a40cbb68a7432d4a5abb4659fa2acbb4e8cb3f54a30c912067ea9d8289)
(k 13 0x3b41233b7692744a942ed0f9faae2144a9e56e3b4fda1b0c4f8d54e92227c915283cbb55aeb04a9e49d619d60c35a8a1b0d5aed1565d9266195a49d965b9273edfaa54483992661a9452b2c678eb52986ad0ea30d0e559ced548c0434ce3768ab2cdce6b8932ac28f2550dda9f758719f6b329c4f90e7d87546ab45a93e538a721c9f569e425ca727c872adda27cb77d89f4693f88a2586c1))
(k 10 0xed0cb93cd475d04a089176ceca3a8a88881ac672bacd7286c39a8a2d1cd7a0b04a288530682e1)))))))

set_option maxHeartbeats 0 in
lemma subtree100 : ClosedState 218 (0x2000000000000000001802000004008000000000000000000000000, 0x40000100080020809003004000200000000000000000000) :=
(br 197
(br 73
(br 43
(k 11 0xef6a8ab7ecac8499b0117ae51de1c2d53f65632ccd809ca871c6538df2035729ee64b91b69b0c46da634ce39f96738d73a3bac5ce86adaa61565fd0eded71ae7789f394b78bf5cf0ed77c8b7b5ddb3b)
(k 13 0x14184d0c8dace506df3b2ce75d1c5be7640e862d6fd444df50e7f590d72243853a5a943091c2b97e8539c76b1c73f7593f2e6b6cec6bcd5f3510fd4b97e28f1b3f5a75b28210e6bd0c6bb7e06444b6bf42fedadf9fd4c5754556656809415b48bd65863850e135b9d65af57))
(br 105
(k 12 0xe6a5152d5095c0c73abb0c3955a7eb3c0fead9295d889fa0e70949cd7304fdab9962a557444f69f2069392b51cd7ab9279f8d5549fa75aaca395a2959632dfa56e361966a95aed3944feb29abf6ae97)
(br 97
(k 13 0x37cb39092db5110d889fa6a8976fd66d73f0fe5592e8d951576d7472de4b83ba5dbe1dd198dd6c1aeb91ae80a8423682ad0ef3b4f9ae93facc3d0e15a6b96d0f4f90f21f735395d5653f2836f55895a9c7c9fae34bd0c39572509675e56d5690335d3e2b54e101394d74e9428726aa71ae9fb99111dcd709fdb481bb6b32b1de7eaf347559191dd2b1be609477eb8d2f57)
(br 113
(k 9 0x3051b3f49d2b432d0f708fd37c9aab59e2b4569ed9297039c25f2425da43e4a1ac532fcfb7e87b3ac545574d572738893b55d0f40d969f)
(br 129
(k 9 0x9f25cab89f1f2356b287a1aec2950f4b87cafcabace97438abbe45fbb53ecb1512baa8a34a8ab275dfc9adbe8659c9aa5b7fa994550493cd437cc1accaeaeab)
(k 10 0x3547c9f7253f5112ce5b4df9f8d7abaac4b96b59e4e25eaecb0e16b8872aeb7b5d5614e7b21c72a5cb79114392eab7583e57a70c3c808bd728bd2955a9721e73aec15d4e3b53e73870bf4d51352957aad4bbac424f9ae973ac92b35eae26a76a34a0c46de4acad1d6848ad8cdc56f9faace743))))))
(br 73
(br 157
(k 10 0xe53bc2a47092260a9c6fa36a5878a96bbb44466a52e4af915134ca74f9ae3849f39696fd)
(k 12 0x384e3404548ef539732b3947e8ed1aaf94885c92a37ceea917e3ba961e334609aa7ec260214d3f612a572a1c16e7eb8d3e1dcef52848a5d6623677a154ec3135506de207411db35a995b5ce8e49498bf69635525173590a8a947eaac7e9dabfb7db686d71aa7ea22156c92e64a1dca76f967ad83dd9c29dbf7328298dae8eeb))
(br 79
(k 11 0x769112e4a7759cc112fd558aba8ef914aed65c0c448854adfa2af1910a729f689609311f7414ad472121cd7267d0d575696ec320650dd615a5ba5d0f55ce6e30ed659013b56e2244891309928aec262242452a25fa49eaed3)
(br 75
(k 12 0x444295daa90f28487cd1e361727cd56226092b2fdaa912063b5c61da951f689236a761c3c718e32cdd638ca722586c926aa38ed3eceba69478d90919ec349eaea1c04448a7619a63e5c6172b7234c959b94668f93b662196732cc88b8d0e50ce32cc76b4e763b45ea25d6ad)
(br 83
(k 10 0x659570334c56b0c1e56632cfd306061dd86951661daa969a3440d562b586355a61aad3236c33ba441e4e55e9561970f404889fae51f266ab54a2247eb44a917a709e47e8d5ae8a5a2c2480b04e54a8c31d669b54728ad849a6a51827c8a584aad2273)
(br 85
(k 11 0x1ae46e02a911b61846d0ac921301819a6445012b4e6890ce0c139c2444bad5a8d1a254992344c92a65a1faa915a809ce12952362b4d17686fa36c340d121aad12b4bf3f8d73ac2d4a58dacc3565668c0cd33d9113046ab4488cac448a5848a57cab4e691)
(k 11 0x14df6358ed3bb0c7d8f967acc718878b67d909889da87618ed1fc76afc2450e39b9c64bed66951a60e13da4566296fb34c2b49594a2e245c2b33f83b87740d7e405ce15b4b7dacd0ea510d385c638cd35b83b48773a54911a28493576a3566a9)))))))

set_option maxHeartbeats 0 in
lemma subtree101 : ClosedState 218 (0x2000000000008000001002000804008000000000000000000000000, 0x80820808003000000200000000000000000000) :=
(br 157
(br 149
(k 8 0xc51aa5ba4c5a5094a55625cd52dd27430df4b89d424c155c0c212769ecdf2dd2ee3)
(k 11 0x6f9aa93206ab1c6818b73552624ca5a6e67670a5968e53c68b7920649b5cbc9dab32c21ee22585196a84b9ec6f324ab608b3064a5d373338d6f0d0275922b612ab818384a515264a6d0a5baad2626d192b56671c94649f2538d7295da2225b9932d848bb12e9311239aadbe39c378f62dd26324a0c74e6ab68837d9272a5dc62cc2ccde3d896c24e6ab0df22252c265aa0a5d5b43))
(br 149
(br 85
(k 10 0x5696e889be7326c444a1a8b2939c244a4e64a6aa6284592a73245aa50cc560b8488926a3845927471bf29a1b5c1834950eb2524c156e9a354df306521dd030be3ba2e8ec3)
(k 12 0x2dc5a9724745a952e16a8475427326d6e9306b894e1e864550550a2c6aa9d8629ca12a454b84c3152d7499bc6a96e3b4c3a68c394854b54c17086ba4ca69c2c3a3870a535520a94a84948d570b168a0d549893a3b848498729a1dcc2dd76354b749862a943563aa14596340d36e720a38d3328b4339cd59499e07d50a4c9b0a2c2652829cd6e97))
(br 161
(br 107
(k 8 0x7b24cc328ee11be6a83dd1e22ab4a4649aa30586528c9354c39488eb7cd5252a3c45576114a3d986294d508baa92ac3948e50f60fce64bc4556ad)
(br 97
(k 11 0x2ec444379c2854e86a90ad15291d5088ea14aca8a2863b2956a2c8e963475aa38472ca5822525b252679cd5aa72e637d1123ad5948d570a4c51dbe6084a942df306c247472b05a20e645c44378e6a121217d1637a555aab)
(k 11 0x17659916cd12e4596637d5625cb322c48aad5b1d1564951622dc6e105392ee133c84aaec642460b84a2a1329648cd38576424d521299adc55b7c2529322daa0fa23542ab5bb463a16f091925bb348e94584ca4a592ecf08b4b5222351184aad5a73)))
(br 153
(k 8 0xe62b4b7b19aebb23a6f8d512eb7b188cb55ae9316e56a4a8c8a72de96c30d7a48b7b68d52366a95ccf10a50add2e9b)
(k 12 0x9aa831926a09b49966e1a0c94182e1a091d384d794d24599ae3856338c708c355c642dcc12b57361873b05c230d574996832612435c29b1c2b309370b8c354b749d8c5cd49a68a770956c392d1c6a9824995b585667186f9825bb8cb1a4c14e6fb396d59d56c3147506b6b38c8c135484adc4256e9323a70a12b304dc256e1c2c173b8c8a9aa5b8d522ac155b0e933f)))))

set_option maxHeartbeats 0 in
lemma subtree102 : ClosedState 218 (0x2000000000000080001002000804008000000000000000000000000, 0x8000080820808003000000200000000000000000000) :=
(br 91
(k 15 0xc9334969257599b594c486a22b922273c240b975a568b1d67b23a99a6e5a0b9b0e568b123759ec4cd5d91a6e9222c9b1ed2b8884d9130f49d342cc86a6dce26c5c9525093699c3523a489b3ad0d49c14286f1968f13ad09888eb1d66f1664998698c3c5754175a6323a4a1c759114391d1736f94914a5095b43a0bac9b918324a992a82eb4750959884a3a9b15244bad26ab14b5992671a573b)
(br 111
(k 10 0x5353b4dccc45c8c4d87b9db8c43c874dc0c4584cd4242606754d8b9206ad2227c9e244a850ec3152528a12a61a4ecc310e8693b92a951226c4c50e9da9450912c35aa4c324c1224a112544a571161872a851191886bacd71130950d263046489b4ad5375286aac2484c7606ab)
(br 96
(k 11 0x40cde085759bcfeb30c93850a8aa2c649c29b0ed1d51559a0610a54d244d967111370370a1c4ed115395240d0516629e0699ced92739ec22b49889354c6062571126270a2b4940ed61d45ca1ce1574acc5686c3098c8c98c0cf62a50339e86ab)
(br 86
(k 9 0x13b186998ab81cac59afe3dad7491868192b3b4a6abb3b2ae93111866b9422856725116599aa618a530e9a22cb9a1e7b9d88b2cc1e28a99e222db0d0e524890a542b245088781c255743)
(br 106
(k 11 0x91a0643a6c3854e26d6a9314a508e153b0c5a9c288acc5cd66818bf99dfc928b3988b330c70ccc3c57f31a493340c81b0e576b1264ed669989125aa986854d3488a5aab919ec088b853aa76192d275662148d2452d1c29d55855b5c43662871a2b194f3b25a7c952294a93c93ae14993b284509a2649f2850f69594e488eaf10d150c551743)
(k 9 0xd70893b54b4d14a5ca1c9295d95861a473fa4852a2c53a4e86e11661a25a94a53a4e873b0d730ceba193b4fd63a48458ff4364aac17252d4e59ced922973b5282ce762463a84b25567b))))))

set_option maxHeartbeats 0 in
lemma subtree103 : ClosedState 218 (0x2000000000000000001002000804008000000000000000000000000, 0x8080080820808003000000200000000000000000000) :=
(br 159
(br 136
(br 164
(k 10 0xc9384a68b570a3ac32768e94175aac2d49d294ab70bb48e91d455a24558676b549595661855986918696b5bc9d8ab04505868e8a14762a506aaad23a529676182ea89172c5a6aab63a09da2834d55612b7)
(k 11 0x5a437cb78ed346f91d5bd646197664923610c38a8709736324c5ad6350b0e9a142c3b0cac2ec2acad53bad092131da68f112f1d17761c550dac9151224a4ab53bad09b0d0c10e55a45d62ac5992675848a7245c23ac4296eb91a2e14253a2e4399414392309628c319e70ae62b55))
(br 164
(k 15 0x39d4b594745590eed1a32912e4e9522ec2cd4b3b3ac68c744e95244c24d2296322a4d1166a1c255676d34276aa38cc32ad42424ed5991d3ac87a96c34ccaca9b093b686ad0c3769c24ac619d6e594872adc42b0c61a56e1a6b04b3ac649a8629aa1d8d676185ba6c5693653b0c94a76a6a4e66474a6b0dda2ccc31152a63a30c54b865693b5b54ad839d365bb8cb316e6aa4ed71b)
(k 12 0x4a4cf2aca53243b44b956e132686c112659a66252629db6915acf25668a4e86d50b318b2ba6875a134d152bba9b1d2db29a1adc355425292e4d8a1256a52969b61844ab476c8c56b0d0e3ad1d1424488972b0d23559332da72d0d26df2aa25242557435b89722c8490eb32ad821db431558e95570a4cb32625aa6daae71aa11d86a574d5b898a6c5bb8cb3a62936fa373b)))
(br 135
(br 157
(k 11 0x14298adc6481ed4a5696e8b29d77430df4dc0c5fa9250eb2304d52deb635476adc6a95a2b56f43b7accacab62dd1b768bad6dbe354b7262224bfa1b7ede93)
(br 165
(k 7 0x1250e188a0673d0d3120a70a5349)
(k 11 0x14d5242de8a29ac10e143986554d749c44a6ade9225b4d526b72b109ae8d730eaa18684d747ca1355b891140c88a4eb20f6d50e6b71aa2256e355ae931c6958889cd4e14e8949b0e9a1aa731ec9725a1ae5730e228b0aca94a7888a72a5aa93708e1085529428b2922e62252511568ad2243a9127322d42c30755696e6a9da3b54a425ceb30a56f8f92a5aa2256e14ae14255988a4d0f43)))
(br 153
(k 9 0xacd245bced6b2eaa5a76df1ce7d96ea58e52dc3d96f4952e77251d65d8e156529a484b9ecbb819ce4b58630c4bb5d2743)
(br 157
(br 111
(k 7 0xb72ac649ca8c897a1a4c50d314756ee310e14a974995703)
(k 13 0x206bf13659bec6aa4a499c638dd6a58d5444295565d9ae56c96067b19e43926324a54a5561576f40cf62ac819cec9609732fc8eb45aa166529aa7b12ecf21c474e6ab17655d8ceb12e55c0d5b4315614a8b212929cd66344b9498e7718474e5529774108ed0d2f090b355c95d61ca56a3aab29298a4a9b084a3a9739936e312e93b194d49472ace96b7))
(br 161
(br 86
(k 10 0x1d65761278a3b1126aa0a9a22452972754a5e233c5b98630d9e55a24618c3c39aaa2ca63b2d2965342954d75d064a5351d968d74754594d243d90e67888c755703)
(k 12 0x354c1182ae95992a8a4d54140ce7ba8b908555b0ceb38529a4b2452942499864b5bebb19a5361252511618c3149a6adc609a2ab75b94608c58881ed4a559aa354df49b157518349b98d50f252c4529b0b5c96868aaca53d96f58ce7444a6865b085aa5dc62ad2968cb56e324a92fc22aa14592d49b45aa0a52a526324a955cb5bf1d))
(k 3 0x1ec4c696b7))))))

set_option maxHeartbeats 0 in
lemma subtree104 : ClosedState 218 (0x2000000000000008001002000004008000000000000000000000000, 0x80820808803000000200000000000000000000) :=
(br 125
(br 111
(k 10 0xa28e744613550bd4b5764d9e33126a2b49b7c8849cc84a1d7a2ac4a58a9b73d0c399114d95926e625fe773302f6ab77459572313e136c927e7624e8b27d7ae3)
(br 136
(k 10 0x17648993612a2335151876b16669dfeb32b0fd5292a2456a5dd6f8a8b39d8c184d240734d9535d96655ab613550b9a68cf39cab16a5de9286aaa5ac67dde2ac3ac84fa934d5561343)
(k 11 0xa99acc509155535f29aa524257b2d094daced212bda486497b090e6ab0a6a8b095ea6c559da29e525257a4a4ed96b0e86c10c3186a1a965a12b61ca42e4a1619562a53f05186a18b330ccea508561b26922944acceab0a6294c933a6d5348c2a4b94fb8c4692b52992b313e4a535325364a53555d0dcefd)))
(br 149
(br 126
(k 8 0x4152913b82a52b725aa4b8470b4c54555525c2948e12aacd49e82e7262919c655d86df)
(k 12 0x5152d33cbd39430d7af117aed1c6475ce50ddab71925e9ca1a655859b8526a92ae8d29327768e11dab350dcec116648d362aea76993b1e32d14a3c9834914e3baa5da51424d014db453317e59bb5ced51664a433a9c776189b1864daae6629c61ab5a62b4b739c529c349425db110bd718cf4d84da633348d5625c88a6c9192e77619594b4e74cce3809232ac25e76e312e294973bb0ddadf))
(br 113
(br 111
(k 7 0xcd1270913ec312627dd627c97618b733c974dcb43ad4e4989f9197ebd1264f89f6294712e9fb3839a5c5ba6c5396a93097b3a7e633b)
(br 91
(k 9 0x84bac91ab655cbdaaa6c4990930d2e4d8951acc54fc64789527691d4d8974b5870d1f256d552b64bc76373111d3f8de17a9f91909474f125af94b91d3b5cf43)
(k 10 0x11919226d313ad7b012629dbe430d4e59952ed0c95097a4ecbd9894919e61cb42e487a6e2e619dabda1ab45493b2f44ed929325a738978dcc5da1d41cd2e54a4c8ea6293af602c105395301276a4a5aad678e7499496182a5c30d50c73cc470d253efd)))
(br 161
(br 95
(k 8 0x9308726d5649cb4425565e90e127317eb9c3f4df2b65a55622122ab1fab3738df2b57aeb)
(br 89
(k 8 0x55d2d6aa22f1222fd0d539696274919689188bac424edb088ec04eb4c5a210e5bbb632e7)
(br 83
(k 9 0x3f5112991135a6c7eaae3e57a3c622731fac30cf4d956109559cd7a25c8caac55a6d26df1863853e5dd67919333b46aa85563045db5444b7c6fa7c91ab57a0fec30e6ab27e22eb)
(k 11 0x989174ce3a4c5016aa22f10c396a22f918698bf41aa94d1449c75e27e8fd2622e63af1262f996b7c559099185bb7d4b48c68a126faae5a8882ee5a39647095ebac399aa475be23b09344296b29aa521d4b78eb7c84b560237d014c5fae7))))
(k 11 0x4c49b49b7c2134939dfa39ced14a49b456e19a8eb44adab93b1cf6b202fd9889d901a6adc325016a983578cacc1a749b593b7ea366f875b04d51ca64bf4df868d51d71b37e323b44dbe50110e7ea36d35f8f1404769e280a5b6b101aca82436762830d4c65afd0a975c6c558ed21d3b69d5d675b)))))

set_option maxHeartbeats 0 in
lemma subtree105 : ClosedState 218 (0x200000000000000000100a000004008000000000000000000000000, 0x8080820808803000000200000000000000000000) :=
(br 161
(br 125
(br 97
(k 8 0x23a9f25c5be9a9b0b9276ce870de39839af54e4d89aab219d376743ab44b90eb7112378be5383c97d362f52ec1)
(br 57
(k 11 0x52cb46494a27cc92954f3b14e4b93e424d743af41123aa6d725a881224955388752853af43da944d94ecf27c52a1d0b110cf8889aa228eb3e5a29a9ab5ca68b92a66b3122214b75a6c249a8892a65b1d5e89b29e76ad14e25d4acb)
(k 11 0x13e45d4a678be22256a947b6b83c56b7f43a2c0eac910ea55088eadced26a7ca3acf968a6c24a6cc51d1929a8ae78a3aad112c15e8570f6b733c6ba12870a52b8895b93e67dbe229b19e29c9f8897a324cf2f5163b4bd43845c44ed222c923a98af536e3)))
(br 120
(k 13 0x32c6685ea236761833d3653d8cd532dc32b05354e7330c8724d7a30c5494aa3a46bd568b324daa0df2d69a9b5b84daf4314f2e165cc437d2610ead2dc5b926df4d996045a95aa88b3d673b)
(br 124
(k 12 0x4db0c44936d728a1bf0332e6a17e5989353b54ad32c5d926df9dc6467a8a33e6a2fcb31be56a6c27d36cbc5837cd58ca9c6a96eb332c6f96e65a6c4683a93ad72cd0ead09d9697a81926204912349365afeea354b714e2147d2048d4db2d8b31)
(k 13 0x25c9321cb30876887b5a9be9b186042a6d9f45187356497a424294c96f96e84a6dce56461cd4bd72c045995227c54a4c87126bf126a70e6b3089445ce514c56fa6e122b2a4a4b111162fc9da9d2610f034db05c28e9113048897aad37d861bcb330c5292a568de61a2c568bd61a6c6a93b5694a122ad5e9ec4e86fa6cb35495a2cd4a8714e528c549523111520e6a96a8a588a4daeed))))
(br 146
(k 8 0x38d2b1664dc0c59e56598e3186a793949315c2525aeed149aca9a9a8bd526561da0e7095ed1535a986096ec32ce96fb)
(br 149
(k 10 0x32ced3c461ea62f45eb8d0330c4257b75b38c5192fb40e76df17fac9875fea62ab5307d96f77aad8e93110c3808bd2dc5257ac11665fe93117d8e12a4316333b18a5b92760d25da1c261d8c629f633d673b17a9889b61a76df0932ce76d506f1e4c570b2de34d)
(br 125
(k 8 0x196a4d34a496f53131a6a234b0b3a68b70b759dbc29cf6659a659c46933b)
(k 12 0x11b4d52714d6aa374b0d532ed68da9b4729b490cb19727a29472134d96d6c18b4da3859e9b472374b9a818b4d7c8df46ddad718a59d6e771917e6583e5967189b32eb62fc3e526cb17ae3b5d1d4b05f936a52d5f281cedbe2f437d6756ccba38d737ccb9d8b7276cb62be4247734edbe5b85ad8c709e596f1a689d8a8a4d96adbe63731)))))

set_option maxHeartbeats 0 in
lemma subtree106 : ClosedState 218 (0x2000000000000000009002000004008000000000000000000000000, 0x8080828808803000000200000000000000000000) :=
(br 95
(k 11 0x69d6c71d8c2b5564fccc99c4455ac6e704fc9469cae2234d7a1772b2cdcf6b1aa152ed929fa3b4d51c7259d83b5a671c957a4cc44982ed0b527df227c69a95db250ed71cae2220292a56b3152e3739ec2637356e464ec24a98a1b475390ebd71b7c122bd384a539cf62745eab4819a6a54397f48c43c0d564cc3c93a929e2d310e35c0d3ecb)
(br 111
(k 12 0x4f95549478a032b55a9c4c52b40556cb1254c52b55b5c5557f59ce5558ab9583b6fe3c4edb3aad96277677dccc658d732eb635c51ee6adb2e622f4cb7dc8ca595651d57ad8a3cc6e65cc285faab95b0c4acf61ed2a508b72f480aa449531b9a467dab50e1f6bd1923ed7aa1458398f651dd6bd33d4ee3)
(br 103
(k 8 0x276fd18669c949284d603574eeb6b31e255d6b445ce14988bc54f2b13b958ad928ad7e84ed3184d9d6ee3)
(br 79
(k 11 0xfd405254ac3e4ed92ab428495b0dfa1faab8894c9595a9191169a067b2564adfa1a77f608559d669a07251a72b568eb40cf6a72924ccd330c5097aad928f13152330dfa34cc35bbec2adda7397f29b6f7d8a7344ed4042aec6adbec569a33121e46404fb0f22ad3a870a94e95a17afb405127b6990d4c5250ab76cae06cb)
(k 9 0x5bd2492c0c167573798625cf6d70e730eae222c939cbd3d8aa9cf4529b315bb8c16661956c10c3b1a66b7a49494cdcefb1c2738ad3d8e139d1a0e6975e92339d0e26299c256e15b31404506c65054d99bed56cb)))))

set_option maxHeartbeats 0 in
lemma subtree107 : ClosedState 218 (0x2000000000000000001002000004008000000000000000000000000, 0x8088828808803000000200000000000000000000) :=
(br 163
(br 111
(br 113
(k 12 0x26c45ae421c9b5696a54bb42b4b94b87b5389f24dd64d85494e7b14e9327e76c90a92850e3ac9694288a1d3b4b89f25d3b3d84bbad261e498a3b0d2d44ee3a974dadc27cf63c5169da628e854a4c44a9cbf0a798c8dd6bd08ea6cbe5cc43a5ece48d7ac3)
(br 101
(k 10 0x72ccc266ad295f276b5c739197cd1459d4380a571d1057397a3c4c176882a7c29e0a43a9425dae244a143af5f3311194c5f2494b3cc6673b)
(br 83
(k 8 0xeb5e942ab0bd758eb55ccc4c54375898bad572303e4b69f4d8fd2772b55c0c3e536156fd1524bbe5ae225730895ed6dd65cc7e9732fdf3314667693)
(br 107
(k 13 0x5a8ed224f9528f94fa6c37aec2a464a265a5e942ab1f24d842aa511405573303e54a875d93121254a22ed55c8c2a47b3249f2943d85b4fbe5370308894325a091996a561fc9b25cab99872c6481cac5095725848b91f37513e5592e4dcce624063ac31f22ae028c8bd2a498dcc54a6c54c653e304c92a61a475334347cc651293)
(k 12 0x1091da7ccc498c5d3b0a96a9dac52771d2027c896c04f95b9334758697192849ca7592d295da1db319992d8eaac849721db31424849531d5589127e76e70e73b66239e3a6184753176aae660a5a08c5b9bb49d854c7556e781cac2f61a112435d69daac55a229da6e6611143aec8b0a1bad7a88aae46202a50fd3c54b0d2027cad526bf)))))
(br 95
(k 13 0xc158d3b10ecb286405824063665b8c4959246d434957a0eae114ad30b929686937e92515b43445da222929ec12e7b5e8d51ed27437cb5c2cc932aeee525310719270d4c597672637350ec61c2fd1414552b708cb808fd46e0a930a1b85fa8dc8c88acd362cc0cee12f5361ed3e5596743758a1ace76e7)
(br 79
(k 12 0x29c5bb8c7191d4ed31bfb2c818ab3845ea76b72767098afda1849a6c344ed98d8d3b658446063f5169b0cb3f663634edc6e71a62ae663b4f9304495daad21a1869b92a56fdab814d361bc974986f25d8638556fd049936e17e9d6c10ab22dd626df2445daada18ed3e4495d6c10d37c9db111317cbf4f614a54b844cca78c93398a4af90c5295223cbb596d7)
(k 9 0xbd59cb332c49849e2c61a1b73ab8b9acc86936933d8971c26f0de93658c324c659bc3e50e499865ea5c98dce86d7))))
(br 139
(br 95
(k 14 0x17f35c3f6ff63a0a8b250ed40ce760a362d5be5357309b769f37f65cc47c849dcd5b6f8d365cec4ece192ab74b026e62cbbfccc76a7625c6f27c8712e43acc6088d6a8ed4393e9b11a489124faae061aa9b0ad529da78aad7a3f4c116adf49824d82c917aad27dc637c4db54c1182ed3f5ce27d3b13e9b21c244bb7ca4d9743)
(br 111
(br 107
(k 11 0x1caab0ab5ce63532064942a6e71949cec928938cd2c126c97e81d48914a92a4f0f5d52c54c7556913752ef337c8a9aad3b1564fb2c5e94a54a4ddb43)
(k 11 0x314f114a425fa475e27691d49d5c8e8ab788f92ad273b09f24d337c8ab295db0312544a52809da13ea92e58a4c63ae712516a4fcc6a62f44a494d568a84d5c4b92627d3703a186791d5ba6c9f232a1a4c98a5e76e32a6a1a668484995639d37438e8f93b4c5496762d3432027689721c9b24df2b7d4d5b0ad4244db05da21c932669b7cdfe62cb))
(br 103
(k 12 0x4c498b0caba764b696b303c4f942a0673558ab25d8615a8cd5c568e7031fa569573b39d660f245879276e522d6ef1276f924a9dbf41c3257eb9d374308b26e869d95724b3b50d5a12e9b5bb8c96859b26764b4a1ced5a23b2d1734952d432922f686a5a6c4d96669ced6efb)
(k 11 0x2de4ae30c198a4ad725a608d77e96e2de96fb2629d8e7929ae4953135d3b4cd9615b96a927312d61d2d3b7d8cb3ec3ec7dd8e4b411da1f74d6096e535973112571892b8c5bb4df634d973b1492c3191f33165ccc136c1136ad2326b8f93b536cb819c638ccb7391d23ae37dd0efe9f))))
(br 111
(br 149
(k 11 0x1da3b4fdb8a5309073a537db0aaa172e735cc3b8c748ea0615284982ab769e3591560ed8eaad362ad863b5af330e330d2980864b0cb5891a1d4b09768c3294b918694b95e3451926aa5a4b58a769e2354c913653bb4f1a184256e649da9771897054d45ce9b23a53aae073b)
(br 161
(k 13 0x10927684bf5012129dbb44a60276b1472ccc252e5a2a76f11e21cf290a9295cecf80c7449529618e555529a28874a61221c979db8c2529b15a878485e94a76ab4e52ee7626d018eb2c729295550126a94b968a3b5018e8bd27c94a4c7eaac9b8487e9f29f1a2ab1db199da9c192fd0eaf93b55a24cc326a871124dca6023b4bd2ac24df276cee32d7)
(k 7 0xe335c505af1910d8e855c9501465af33133658b0a4c4dc0dae5e5c632c4bb8c55837bb52681b5e333b)))
(k 10 0xfd10e91a66cb38c425015b9097e9595251d4ee564ac8490f234cd3b658b911143c24e148d2b1fa92cedc69f2863f44dc953b719434ac84c05112129dbf566cf))))

set_option maxHeartbeats 0 in
lemma subtree108 : ClosedState 218 (0x2000000000000000000002440004008000000000000000000000000, 0x81020008003000000200000000000000000000) :=
(br 152
(br 159
(k 12 0xab14a33cb75c9d64ad87491c73b21e95a4c5596e4a69233cb730c33aaca734e3e26c47ce7b5b8e1e2ac93294e7049ae4a971ade56731c614a53b4c4d97e9330e1e34ca0b9d3b1534995b849d8b9a4a4e51d494ee561f6688fb39b8ca99a29334c608d34796e9ab0e3e9f)
(br 147
(k 10 0x1d64d5868f0d755986df2c660a7c426a634509305561766895acf5992b1824fcd5871f0b3a9a56e7256304d1426a6cb07b23ccbb185d93e95aa492a8261be492986b94e8d754c27d5661d3455d1d8303)
(br 143
(br 168
(k 8 0x55a641cd334914a424a7569472dc9f4cbe4a494727ce310e6bafd32e10bf4c8ad61b047c88d28495848ada490f19aad1f671a7d32d1)
(k 12 0x1c68f1a29f28e929be93292c316e54d2648c9fa3a9a0995b92b52956569ccbb0b771926a9a4c2414e6b976b9304e629cc3265c23153e37c9930c69ae4c15685598649d8c4693230d3e49dd4c113ed368d2ca3ab6b1aa658d53a4860d1ca9d8d322e4658bb4f95343c249ab0d3a2565dd4c608c3a48e32b4619564996f894cd8e5345))
(k 11 0xcb093276c6ada92524c3a6cac30cb3b38b324eb74b1a295cec87a96424991c349a8a562e44ac93549722fd32e18a8545f2cb40e47472968aa462fe679cc5fb2c81a8b2356823d276f2fdae24d030e340d33512072317238d33154f89aa929324b0338e1f37))))
(br 148
(br 96
(k 9 0xcb192569cc72c8c6ba4c3266e87c94285574ece79fcac5c8a2cad871f15647d6e325261433f47d8707)
(br 80
(k 10 0x21f2513611e9fc255a52449a3d3f64a1f37126649762ed866b8a54244790ec3568c32b5c71f276569414edae4ec6196349cfd93070c34268a52545878b8ac23ee9254ae4596822dcc5b0c267f2b)
(k 11 0xc909fc1d496489fc1c7da4b495c883a94a4ab439cd72b692b913fa4926c9b0a0441d4a4255a4dc6bc7c2b6da9da8a92835ebb2515b6d9bc253227649cdc9dc1c2fd326694a6b9871f1ae4fd377594b4964d449b8d78386bc1d5a2b449b5c4fe57094c849cad5341)))
(br 160
(k 11 0x1a2142f9142285f2c383c9c4ecd117e65c246bb86361a24255a6bacd0393cdc9ba96618285bea512638ca92854a9f9d8b330c4e97e2753f030ab6b88b4fa864e334c36888391b52d277ca846b8699c66f4fa64a970c9430e4e19649c257e39e7f2b)
(br 146
(k 12 0x21258dc3490d7143277ccd4939271af57344a5aae24c7560b86b255c1575098379a9d7457462d5e46576a7552a6aeaaf598482cce324eba2acb3a9a64266ba576a709a8cdc172932ac58542a5137819c669a7df2093649cf5b0d18f8d34faac64a3e54cd324d3ec1849551ae608754fd845da3e3053e304eb59236a5d25c33b)
(k 11 0x15b51b689d524a4d46771f16671aa224c7338c4b8a55ccad39d463e5755113fa893aa12bacb91cdc2867e2e5498f8972ed3b2b051e46999ba56a4c5447d8649d232a29da4e554cb28647371725693258d4215a4cb345594e4cb5c2b6b2c3a8c7df335)))))

set_option maxHeartbeats 0 in
lemma subtree109 : ClosedState 218 (0x2000000000000000000002c00004008000000000000000000000000, 0x81020048003000000200000000000000000000) :=
(br 138
(k 11 0xe324cc34ac49cfc5ccec5c92761d046b8cf4fd7206495aa137cfd860a15b97a49ae44fd4260b0dde1374cd4950b25d7291494a447cdc649764fa4dd66b8729cc23dd69338e77192325c89b549554fd56555512ab334ad262669f6584793e4cddf415093338c9fa4e76e1)
(br 114
(k 11 0x2845294227d7a9993c0438c939da468f826556a193be49a93b4de8a1a2b726ca8a928f9ccd32a29aa4e7e334a8951b2901a4baca8cee671905b956999387324ca8c7414e3fa6557276898229452b44c18c88528452e66932f5724fc9f35c2966624e3624e3f3b0ab284e669c9df341)
(br 162
(k 11 0x555012032946427751aa8b94cd2308550b0d767a9da24ce330ca4ccc67cde031b133152d330e021a661943017cc9c4c94224d521271d0e661c9d3e126c1126a9182ad27c54aee321534927f371273513f50c9e020b75485b926a928532285830114950aee52eb)
(br 168
(k 11 0x11930c8ccec0a9a0b84324bb49837a4d573b7c89fcedda2669bafd1f1873f7ac6c9a8939da6e525250549829f49c645498329998cd156404c949aa51d0c12cea4a76a949c6450ca67eeb13e9ba761eaaab4cc39f8c92642ac9f7a94265aa66a0ab27dc2a9a0854c61cfd42eb152f59482749161c7c2a5a6f50a9a0a15f327)
(k 11 0x386669fd6475a03351339d834c9330eb6b0bacfb9fca499823d0a23d271d35e364ae4e4cc5c95327bad04a6aaa9da6a9393506fceccbacc642aea69dca6660b3ccce39da3f190404a175ccd565b8a161ca67ecd)))))

set_option maxHeartbeats 0 in
lemma subtree110 : ClosedState 218 (0x2000000000000000004002400004008000000000000000000000000, 0x81020848003000000200000000000000000000) :=
(br 132
(br 163
(k 14 0xe34f8e32f6475d03ed7b23ae8bd21ea9152ad2648fa9d449193e2dc5e942df3bc5498b53b28759de7d9c6a9246bba482b63e4f91e6f8e74cd4c6b8ad344a15d95349a896534c5bc9f699cf5393cc4132ab77870d75661a27091f182fb4fd75a60e127d526fbe5490dfadd75c73b17e2dc71d5ddf2b1ce9ba561369f1764da3df62fc8b2ec5e96e9b1522949b478eb1769b5ba4ddf33)
(br 157
(k 13 0x1cf0315d64b040ab489a7551334d18224cab489a759526c62ac7da7c4894259aec4cb2468d56bb1f0a9a644c9034f923554aebb371f665aa632cbf9988f39d661969f3143053ea76988f81c9c40e6e738a732d3739cbc98a73b8d3e38dbe1164d9c64996f3715ae714e62ac6324ad244998189949aaddf57)
(br 155
(br 168
(k 9 0x266e705ec8d59368bd39d335d29a27eb30310e678a5bf8996488f6b871aa44995226e068f32c994fa1f53)
(k 11 0x197330c1346fe27579316e23149dbe8ef33c9fb0d5c346467089f478ef47c73a7d821425493a9f6590f27d8a27ce14cd743beae43c93aae81aba752466593e9d4c95355d032077199d34938ef2fc9f13e8f32c4f9225697ee7998b799659e3f232067399753ae8c53ac2a5a3295356b1523355a4e89162dc6af55))
(k 8 0x2a71f49c0fb196aba9d8e3e2b4b7166f55fc568a95bd5e57490cb142a8becbf9394d54ce787854c3c95a1e9913a50ab4549a250adc264a949942abd35df33))))
(br 96
(br 168
(k 12 0x11f0c92a5c3370c95063e2a46bd64993266f0315a0dec31c29f5389135c53a7c53b84d11cebf4c8f5384ad475521eb3517f033859327135648b324dce70a530f10f7a8193277a9cf675f8759c21928f7adfc40dd693afd0f9b9f733)
(k 11 0x4cc1ce69c9c77ab333a3847e0759a5cc42ace79da96566671923e77aae2150339c73a648e9c2a993d04316768da969993b24e3be1f4b98877ccd0f9495746c6b9a25fa5727a0da45fa4e274c509d316b27acdc9b85fbd68f1b1de5666ea3cce324ce535d))
(br 102
(k 12 0x2dcb48739df3349ecaa08a920693a6699a8b44879ea3be76276964ec4ed2ed21332717e7d9eb33a8b248785fcc4f52e4a13455199ca464972549224c98a324a0a653a1964fcdea251e36314d126e1bebfb3d4667191962fca89872714e29c54a4eb30f21e8fc6d32e1)
(k 12 0xf526694bad2710fac823d2669c3d1ba4b8426eeb20731207276492728e9385f91ec99bbac818e387a4e49d0368881a3e3294bd4193378d84fbd64e11e53b8c539964d91e528a726ccbada4ced87b855351))))

set_option maxHeartbeats 0 in
lemma subtree111 : ClosedState 218 (0x2000000000000000000202400004008000000000000000000000000, 0x85020848003000000200000000000000000000) :=
(br 143
(k 12 0x1ae2ff65619655cd5313249d8e77512774920230d3b8c8c32ba5e573a9cee124ee9345076c0c65899a29c2e3439ae35ce3618c3122569722dcab54bb4e7186f993835ddab31da21d5a72b8c76976295ca939dd04514cd394c18c865d744ed2661b949d93b4893b58d9a7a96b56d6361d45f3350f93d566132cd099668e739612874ecf5498874fc5144399b5156cedc61335b18213f5bbe532a4d958729)
(br 155
(br 103
(k 9 0x5ad3733048d150939692b30a12f44795a42d25357cb0c7098a386928eb8ce7)
(br 135
(k 3 0x2924d6a2e3)
(k 12 0x206499414d587572063ad2661875d25675d0994da663ad263e509384eb5998751266109212eba39ae80d043d53b548d784d26ba55484ab4a4c7475b2501a285ebad3324cb338c86966554b371dfc2ce126ba0264dcc9ad6ea2bf1564d89b2ae6611942a3d8623d265047296b54d256673941264a2a1349282a4c741bce7568e7595774c9151d74122b1d5bd5470a82214b722b6ba4acc8eb15c73f)))
(k 11 0x1354cd5726b472670f4fc49e8a476661be5fc9e829f93f0bf93aae24c50b8cb39fca45167f41ad93312371cfe93012764eccfab899b7c4d53b71afe8e1f3610b367a6b5b9387cd54429534956e7f0d169575330e34cdcebf2b6719aedfa38e53165e9ea73a77611525b90151d3242d243d56639cf59ad6e7f19)))

set_option maxHeartbeats 0 in
lemma subtree112 : ClosedState 218 (0x200000000000000000000240000c008000000000000000000000000, 0x85220848003000000200000000000000000000) :=
(br 140
(k 13 0x15703968b35abc8c49877cd6074b05395703536620a72b59a6bc0e6b4723e16729b6f51d5777c2515498549a2b751515718d7156262a94993aef17ae381cec8f898bbc84c7d2647c5493e26d6f3b2f5c62f4569571f618bd47e473f0a5bbece1874b1269732eaf33)
(br 152
(br 166
(k 10 0x93a642661e93a66f9132265277cd447cd1487a6693a8a3e6a2a921e3ee6632e4ec124e38cbf32ca98e3658e31daad2dce71f2a7230e661c9d3309)
(br 186
(k 14 0x2644d89b5684d97e7524c49a9d3229c9b0935f8eea28619571fa8a653a24c99d44126bf5ed1522f90ad2669b52e069d881a7491a292349ea2207471373f8ab244cc4f9e55a38ca8c0d3f4cd274c840e8ea8a7e998ab4445d1f8187da7f5145e6632e4e51d2791aa4a096327ce315a71937031765ea0723a389322ee340e770915a48d27539365f899926bf32dce47c5fc8dde1373348df6c1)
(k 14 0x476a248e8a38c7c8f95ea0723848a993f0940e2b4705fa4d325094a1b54e4257a1cd5a5da2e17a55532fb3bc9338cc38acfc2adae65ac63aca2a8efb32e4661c9c8f9091370f454498f965c0c32e8a47e12e3a388fc0e9658c4d63ec39389b58c3bda24d97e9330c53a2a2fd265e89330c738fb8e7e24c9b1264dafc7cb2e676b)))
(br 143
(k 10 0xe324c91aa8ab24ce3a8cec24ce39d8c380d144c9ae133456185493b591ae93a76618e324cab30d33517ccd424ce330e7e4fc9fa8aad27ea2b8eaf291c661a06182ab1f2c393873aec294ed56aad031732fe7693062a1d4a0ad9da1c735bb8c5ae7eadb0e1341)
(k 11 0x4cd3f0ad48e1248d3368c9c09965c766613260cd5415142ad9632d7f3330e4e187274cc71aaf3f94c0411d68d04f99993330c29cbfa2be64e54426eaf331865eaae0e34cb96c2186e5adcfe530d))))

set_option maxHeartbeats 0 in
lemma subtree113 : ClosedState 218 (0x2000000000000000000002400004008000000000000000000000000, 0x8522084800b000000200000000000000000000) :=
(br 101
(br 135
(k 9 0x11598d1d371314dd2b70a134504ad4999aa5c252454a65354ce028493147df34d)
(br 147
(k 12 0x344c11358085393ee13441ad3ec1989e4538fe334c1989310e659b9dc226aa2b96029907ad44a0cacbb27dc23d54d988e780aa439682a295134c52b95a260ca447e76564abd548ed8454ec3519ba9a1fca9206999733d561479034f97f3716755d5b1f4ae822a7511ce5b94b411f615a9976d366309)
(br 138
(k 10 0x5fcac3466213254cc5c28cd1c40d3e3857e394cd38470b5ede099669c26bdbed7371ae958e535c2a473a8612609c268a7ca99c26ba3a72a3e6f57)
(k 12 0x17f2b2562a615a71d26c73107347476d26c73ba6c7ca6a8a5ad4dae83f9cc8727ca6b9449b5edf3708f4a51d48e6e958959cc95b5ca087325cad71a1e3f5722e9bccc4c5f260898cce2e23c43a56bf13aa88ed6095384a7c8c8f9385091824cc66a22744fc268b6111e213194fd5e6e16355d3ecd157a0c2427c8784bb63f03))))
(br 106
(br 138
(br 171
(k 6 0x54909569cf374ac4ce321d73324c60b0e52ef)
(k 11 0x49c95909344e198d1c49893689c240c8eb9e12266322648ea8449b46521a248c26933708f84909a49190e661cc4e17784adc226612b373cfc8ba8e49d47136699873f7d93f24dde28e2b67eb3739331df45131499f6166a91c35973cfe5639c848a9708549935315264cfecb310ebb2ca66e3ed374ac95a6ea926e7da447da6e9fb244fdce77824ddf3f8e84d926a984b46936b))
(br 132
(br 171
(k 8 0x464948e78e89b91cdd2b28a948916985396e952b49d618aaab5f31f)
(br 166
(k 9 0x1334ee2e266f587a4f312764cdea49a0670a473724693a7efb24e9d8997c8953049d2469128e43a65f71f)
(k 11 0x4ec98a57470e798c9c64a3240e4648eba4752340e8a35cc94c51d93cdc3ace74de32594e7938265f6c99487dd264695cfc17b3f1cf171524cd3a3ed7a2cdcf2798826d22cf4fc5267efb95873acca4b0c54a4e6e54430cb324e7f290bdd9563a38c30e6b30a3bece759d967e1aeb31873fa8cc41ce9330c569cca998d263f6b)))
(k 11 0x16b7cc3c988eb64ca499c6446494a333f26f0323a346632715b536630fa8aa447ea2544a89933f0eba8cce3223a8ccfc2a4c9a891f39eeaa6c9c4ad2661a9b0f988137339b864a6e7eeb94b04809f24c5013e424cbf3be629b849aa52995dae1e466064c48c931466b73f11e2aec99fcdc2b6328e95794bbdd745)))
(br 96
(br 171
(k 13 0x27f191358cb5c9fcac498e71cf034f884a4cc323a3b509918e7324b7998326671949894a335d4d586eb2125fe330347824cc33793616e7323a8ca4c8ea32c347bae7f370559869d037b0d4f338c895c24eb4cc1cab79b8a195b0e52ef09ba6b19545418183468294b4c94a02c393830e82a2bd461bbe131f)
(k 12 0x4743d6329bcfc9fb943d66f330599427acdc5bc7e823d47696f1f98c9c132c380899986ef98c3c8e87a9db170ab2ddeb279889ba7e938c8ed122fb2ba5fa32994763f090bf98a329b895a4c43d47989538fa4e95c7495ccdea29cab26e95a66c37794124e2fc9984cc5db03))
(k 14 0x1013e44051d9b9de48c5c93754c667eeb11d3ae6e7794995ccc28aef3e6630f0b9334a94c5a24dc1cb415989961c7df32707dc7523a48aec8d271529d8992a4d14995750c766e3bd2313b127578e93f378c8a4c8c27dc71743d27988812e4a92621c73f55e83491715057254861a4e39d05431d10e15a611c5313f8ee19d665591d43ce549931698ed1263aa62ef39a663f09))))

set_option maxHeartbeats 0 in
lemma subtree114 : ClosedState 218 (0x2000000000000000000002080004008800002000000000000000000, 0x81020408003000000200000000000000000000) :=
(br 131
(k 9 0x11f4ad29256fd0f1a1a772d1298ea77152328aa3a80c6c8aac645495922f1bbadf33027e32f14567614b413b511969552232d5de674b)
(br 141
(k 11 0x52f0ef94449dc2416a16a7b4ccb5f229ca6a6a998ca13631314b541a58b52644ccb6a7010b5386baa988cd4ccd09689998be48c9194c56ae1a1d76ff0f07cc64a0c96b6384f90e1ae87097a315335d4d523191f2b8aba2127cdd6b6464e13e6c725a191126aa0a4a2665af90f94cc04849358ca82405192e44cbe65aa5a463f47)
(br 101
(k 13 0x94cad1f11948a3b43044c953e58e56fd013261b1c949f476862bb2547c88a7e7651450d25b3d8e57092564ed2234d0a7899b2d13ea188926292a6519a3c5416a92dcd5b988a28f1a6d9c9aa523c6ab63959550b57c9e284a223bcc67649430c2460886991ee870f)
(br 161
(br 126
(k 8 0x177253630f992a5a959d49aa6238682848e192b5c3e4ea4b4b1c95c29f09f28ee1988a4b864b0f)
(br 96
(k 11 0x2ba2ef2b4a525b1c246ba3b151560ea4cc749f7684fc94a8c75cf030544755ccb478da6ee1c2b95f541b7ccc6b899172752ad298ed2c3a90e4c884cac4cc95c23c492d2509768b525698a5a92b8478bb4f30f)
(br 136
(k 11 0x2d4999693a47517151226b8e14fc24688874ee125a90a42435ecebbcb5514cc0c5a94e4590a384b7c249d5448b4c92d2deb3c2438499b3ade8b3dc3cb4aba3c6ef3308b8e9338790f476ce476ef4b)
(k 10 0x384c2911a28c8917ca13030e148c54292a89175370c3c245f20b596be61e23ad18a84d63298c3d1d0998aa5a8e9d48aa3a96a45e235c5293b0f17792a444961e6b82ca9522610e18792547d1548a3612d5))))
(k 13 0x5764afd0fd5ca324c9162664b152224564b3326687a564adda2568e9223abc496a3e95a669dc2429662296324045ac66570f455aa14a185326b93f0913370c3c27d824897243c70a453315928262998aa1e2d486a665b4721f2b16a45a125562a4ae1f3b52d338884566292d1c3e94e529ae2e53f1f15387894a9377b1cadfa7b)))))

set_option maxHeartbeats 0 in
lemma subtree115 : ClosedState 218 (0x2000000000000000000002000004008800002000000000000000000, 0x81020488003000000200000000000000000000) :=
(br 107
(br 126
(k 11 0x991324952b4dc3bc7d5625b418b94358d4b94b2494894a250928e994463e5064a2124253351445419b84793786a6662f918247d2a5c92b25b1710a1a7495455d308f3255284291f4dc29d0d2f2d4ac8fcc4328c2294b942c9532e1)
(k 13 0x2330f20270883a869ba243a8d299888b94e8e14040ae4b9ed4b1137cf32d26e4de226fc2425a428852053b0713b256489d5cc54649096a90988a0e324e160bd437c998f89923e6e1be9d8789927440d32911034cc943c92240c819e4528eacd4cc450710d3c880a22a544880a62794c93adf9689892d92d1c98a522746f9331f92d0c96a524b62292cde12f9))
(br 67
(br 135
(k 11 0x1e4852cc7c8fd3e612426228090937de216522a51daa18445094cbbe36264a64dc7734d1e3342444da65f3316fad43b9721763c9227716d4a8913150d32266366991146d3610a4894c8f131ae8f58b9a677c6d4ae1)
(br 93
(k 8 0x425ab1f0892e5fa4961247d3f8d91f65b9c0e24c522f95296709152c7c4e89152d0e12df)
(br 128
(k 10 0x13747c214e37e94c2945296ae17ea1247ca9cde068f32c47d470769e4f95acfe6251d3f84b7c98a8e37e3e34e7e52e6f1b)
(k 11 0x8abbc0f2a570bf4274cd8d870a62a57e9bef90df52956f12063c48fbf477cfc8fc0e8609752c2470a12fd3c5972b0ef7090911f15c0e864b4d5099889ab151826ac24a61f23e52f09454f1658708b5889728c8d584bd4ef11f529251c298ad5096a88f93465274b3166329033b8771bcb2a54cbe6363bcf101de6b1f0e33128b2552be48f87c8ef1f28f2552c25be91))))
(br 77
(br 119
(k 11 0x4fc3accd0323a48c544b5094c884cccf72510943d3f298f7112122ac2d6624461a999690f4b44cc247b2c64268e6b9d88c9454b61ac999a7edf26696a2b0722a0856484cb352221576579fa6e1c29895e1f1b)
(br 115
(k 11 0x4041a2489932526e9fc45eb150f2449254a46f91f1764894c95175c864c952b40447a22544611e603314cbf44c525a389127e6e50cdf9fc246f91f0326256e96252f51c2fd426860b570a6af54968e1fb439f8c94747f40e6f1b)
(k 9 0x949fa96d8d331c27cc6c4f8849829f47a363f49913e8f878fd304265f31b0f9bfa3e2f03262425924fde243c80a32264c1326624ee131776816b3147cfc9d9314cd1c649222951e4c5033fc5df2df)))
(br 157
(br 119
(k 10 0x1034250f2664461e324912df11849ec9686f9f8bb99c1ca291d4a5111113ccb44fc7994bc54a3e59a4a44ac6452cc44e94ab3c9612df2aa969195255587a6e4250f54ca99be7f1b)
(br 124
(k 12 0x27c9120ef10f62ed1e22e9f2ed970913a9699a45c8bd8c2652e66a9747489925dc6c6493e23e2f0319a4c52523e92a0ec911238aed4a2229ac7c534998fa228b8ab21265a94e3314642ad4784c9522df08f889314de362d4a50615acc5960994a54b1f038d0d5b52cc5bf0f)
(k 12 0x45509052a15c31b23645464c250f3d91f1110f3ca7e4789f64b0452a06d523684a2e4261ecb2524a62b0714a6f9178189ba7e83b8492a2283ae62a1c2529731187847b051123a8f92b4762e87d0c8e976cb26252b7e12ed1c21d50fa190f47d431c25c88552a3e222329bd0daa47d0f6589123a9490950caec463ea56f894bd4a52e60ef1)))
(br 37
(br 187
(k 13 0x10722b311972d06fd6e2e83d2c77852c3cf6424fd43d9683cac7784ccb5257c9ce0b598c3d1514a5ccb52514adf1bf095ed1ca5a4a7e97b52ca6454f11cf0914b78a2a2d613111328aa13253f4f64551e8397b1a652c3d97370ef6a9827e91e435191de71cc5bf3f)
(k 13 0xdf4961f4b24a6fa0e56d07a5c5c4a5be1c2792464a7390721298b7e2e2127ec5c73aec4793283ae53a1f32541cfd45d4e21281c95071c29aa62fd4fc7c47d827e8f63f50f6585cbc60f2b05393f1f7e91e25a94bc4fd838bd45ce76fcfc4351f78a027ca322d6d51e2cb1e25dbf48fab71b37e5a3c50930487b2c5e87b1e4711fd4adf053b863efd989192e5090f24cbf4385fa84976295bef93be4b47))
(k 11 0xed06f6fa37011be6a9173891b2450f4cbe4fd06f6fbc48fa1e1225abe63643c9f354cb10d95c1de24ad0725b1725a958e798cfc39c35c5d4a4c53e1dd4f1f7eb849f8a5768df46dce14a6b1be7778c74a1898a57438b9434ac8d1de3e23a48b7e7f0911747dda738f923e8bc0e4a8d87093f3113f1f45d3f23e95a62e77ea0eb9))))))

set_option maxHeartbeats 0 in
lemma subtree116 : ClosedState 218 (0x2000000000000000000002000004008820000000000000000000000, 0x81020408003000000202000000000000000000) :=
(br 115
(br 126
(k 10 0x254959e41293aa550e4ad1ac1021683010e198cad4a3850946aa44591e22e22d1a754db248f89b709fe939292bb1108b3ab85279592d252eb424478f727808a55685298b2b153938611e48588a4652c043e923445361e485529d66299)
(br 161
(k 8 0x193252972d08788cfc2b50e9f88723dd61ed7709048a646b222674d91e465091fe84c450f03)
(k 11 0xe14753315127a3a7e2766e2ee770913f49d3784dac21c8b13a8f9385250f1f9f9378182056a68ca41227545b24338674d93719d0e4794b137473fd273da662a49c3b8bb43cfc81cde1311192324aea9699968ad274c115a48c640f6914db247084d8fb477593b0913dd1dfe998a83da664e132671228ea3e0613a1ed773b13b370994e8e15dd1e1325)))
(br 85
(br 141
(k 10 0x84909a384e9be4e2462ef526e1be4e0ff1f1dc859f9014268eeb26e8fa4f031094ee7eef24a8fa8610a3bd24438ef1fad9255ec9ad6e8eff)
(br 161
(k 13 0x3f42162a274857ea12968305eb154b516ff23a1c28b8aa12ef47d3f0fd6bd2c183477a91d4648cc9464ca4609932d4fd0a8f822d924ca122747f96d1d1f10e3f91642cfe22eb0d64389937884c951d77911222649f298c95191930d9b856a56878f87f21e2f03)
(k 10 0x1e3112132596d1c4b5d7371fa9aa9a4b64a109888f592dce8e9bc9c88cfc7e8fd1ddd64951148e06a3a3e9f99ca3a3e494a3a6f118a9254461247cff7e9411fa8b4943fc264e7b)))
(br 61
(br 76
(k 11 0xa54548547d3b1f3271da424ff3b844612ed8f95c2a612404ef152ff8d9fa8a88b0d2790697fa464e3b50ac521e84a367e92546e763fc93a128dcecd222aed428c91de93b84ff21e849318abb62221d2735c849a68dbfe3e611f27f86bc04f93fe1e182ef0ee4449eff8d88fb841dcc2ff7e848be4fd0e15a9fa238be304b53f49eff93877b84913fe2a25a8abb4238ee2fbfd0a75)
(br 82
(k 11 0x4243c56a21d3b3fe12d5122548f5938754a61e1dca1a8e9da4ef584c943b4768eab58787cad64e3b5e21773b0c2185223ca1cff069308ff2784c44878c92a5358fa4e424a919cee3250afd16a4895224612688c9344ea4040ff268eeb57c83bbe6129143927948771ea3bc9c525ae80c7dc31b)
(k 10 0x1e21a612950f94de369b1118d91f49c691dc8d5488fa4ef51a52ae111b9d9c21f51e488bb1277a9fced1de455277a9fe3e9da754a8fd0eb0f0fe244853ac6d36c9)))
(br 55
(br 71
(k 9 0x7770877849ea872373b1fa34c697c9e2354a5325eb2711d2edc246cfd6485d9dd3b1fa92b264e3266eeb24e4066f03)
(k 12 0x1fa96a644ddfac924e3250a07952bd44054a4ca150e1e46aa743c68e9b8fd9f880b14752764e42a64ee5328e13264a2ceb40e6e384d510afd9f99c6b9fe9f8fd265d627442a65161328781d0c4a8d749c3abfc956a840c853fa55921eb270f9404e17aa1c70a76a3a7e771928552856a02718611b4853a9dc4e8c20eae1184ee42a2d331b))
(br 67
(br 112
(k 11 0x264768eac135423691478488cf2546d323c453612c11f24c8997fc6cd31f1095292222c38a44671e5321168d25c84a54184e2314ce9913284a447e2d49516a4258a9934c447e92d1d491608a3b8d1ef50796a8911767ea36a94784de1293c94fd0b52464e78c447c9fe25aa2a83272a6026bc6d3277)
(k 11 0x20642cc50925656d0c2d52d456624ad232d613111118a86899d0b2511e4247c89984c94265222461280c6c4c8f92644dd437cc2523112683c8ff84a64425223cc44848aa3cbf43091148a3c26522265ff1b3b87524a3c433a6622ed42a948496a212a52b4358feb5212569e5e2214808ea69256216029b22e84a55823fc33a95a21b4671e281a2a8498486b1532d5))
(k 12 0x1223c4eb40d02122993a8eb40cd609d6aa047aa8e8ba341d522998d881a6440d32753383ac6cfd102d52528ba364088bc6ceac90ff88a061ff478da652e35c81a6c4889126d0234b243bcf1949c240e2e47d177e91756a947588fb5c3863eeb8da34fe07c9d502d5244354ad8da344243c52da3bfc7ea131f1d73f29875a771f0e12a68eff8da64ee57))))))

set_option maxHeartbeats 0 in
lemma subtree117 : ClosedState 218 (0x2000000000000000000002000004208800000000000000000000000, 0x81020408003000020202000000000000000000) :=
(br 79
(br 61
(k 11 0x4dc70c7c3e64a20460a5a8a8f984a6491889fac51194dd967e8e1424a3a7699bfc4cdc30f929253f63e202cb0a976a127cc964e12d345094cdc2a522a4889184af6228925a8a9827e84cb84f99291524a9da66ff2669dc3c438f19d9156bcdca5c7e2209992b8414d16224797696a245331116a92be64e75)
(br 69
(k 10 0x3b4f50c1385da7f89d1d4797a83d51f277cc9496a567cbf49384d0a74293a6918a4e9c47f9ae75299373fcce1a47599c6b94d1f11)
(k 13 0x23f6323e1d46fa3bfc13b31a3a6e8749c1ff47658e121f3b0851d4897f9d7471c23e677372231f33888a4a4968e95844c44fd9b99c4fe229394c8b87ea266e2748993b2d0e294889e2205f287101424fd878cb8ca3e2947eb864a35ceb889110ed709f32593a244951143893c95117ca751e5b)))
(br 67
(br 82
(k 12 0x35478a12152d77a9111eb253b5093c57a1af3781a3c6a8ed2065cad4f1889fa24636852227e90a3a9ae51c928f1889fb371e27ecacce1471eb3742b5c4c9521f50b0f8d86524a4299c889fad74796c7e9e217af93d4f104d7c9eb273fd222147fc6cfd6b8f5277093f488a4b2724aa91fa76a161e7b12d709f213751e36f926f0948909213273f656cb)
(k 10 0x18af91aa659191af371af314ae22ed098bfdaa9d0f5708911f276a6435d1e25aed4cb864a2327c88f84a447cc3c2664e7f8b5989ea84c048782ead5090de8ba149980b8636a9))
(br 61
(k 11 0x3a8fe4b1fa88a0e690e3809fe49df291212348f53b501093a45ea76c2493a3e2660ef15e842499225e2916aab40fa10d2276c9d7a23683a4a9170849e031b41ce13b52ea907ac3cc21fad73f9521c23abd42622f64b4793be42774788bc5221d47f9274b5f220e8f9d5e2215fa991e27fccc475e23c622ed13249d372231f489118ec252ea5)
(k 13 0x24421522a51aa1d68519dc28d35842475568ff47ccb1c27cc1d1a109489c31b1f288a5296a3a95c1ccb529ad2e5713b2373f49c9da7e46e4e992d87ac9c40c8532d22a5236384f9839968d3581ad52e10ad93b548d9fa9f8d51c32593a0ea5478122f556b54338692e51e83a65166f))))

set_option maxHeartbeats 0 in
lemma subtree118 : ClosedState 218 (0x2000000000000000000002000024008800000000000000000000000, 0x81020408003200020202000000000000000000) :=
(br 69
(k 12 0x5ea6493911648f145488a8f275ea9c19b1124e4dd2794bd4856485cc545cbc478a2a404f13e64e915eab43864e3253a10a7ab255a6f066923274c844532cd21288a455ae70f1454849114c532e71228a894d0d3178af55a872127c90943e4a12d9fa8ee17e88aa13372569ba62628eda1c3e229f)
(br 61
(br 79
(k 8 0x84c44265ce70bf50f370e17e8929fab927711849253f484c45d71f28e425431db253f6c61c3254243864a88bb50f0f)
(br 83
(k 10 0x28709454759fa2644454a4452564cee124453b8dd1c9d8c1384bd758c98dcdc51e6228692a6347b1c3c88909a69014adc237d111e57a49511648f9182e1324de4243ca12a53e443676c91314055278af68f27)
(br 75
(k 9 0x2222128da229964d1c8fa6e222ed2126f9098db268f3b03ac45da295c23e42e622ed4c9471331164c9c46d3251dbe24612196a5222ad769013b51f05b52c3dc287)
(br 67
(br 82
(k 11 0xfd1ea789da1eae13c4ed2dc3c848998d85b6fc04788ea46cdf809fc548aa3844cc0636851da6f8e113b6fbc4ea3b5093c55a3c484932e11e288bb61e424ed28edf809e43d5c28c9f249d0f1e45150d808a928b277cc6d3211ba2be5be2361e337889dccb0c254b9c37c9a658df086613bbe61291)
(k 10 0x24709119488f14c61e2450f9294743d018daf480b9c43e4a2567ec249921f25ac88da2a992928fc2495a1f2591887c95dae10f948a12454f10cd88b9d3242454c5498a3e93bc5daad))
(k 13 0xe2378c29128e47c849a47a9f5923d4e18793b2366fa4b2724ac912584a369948aa48e83e6771b3acf148886bc4264fe3f4f1424c23f4df46d530111b49552c91be88a4a849017391b494de9193878a136346c4253223699325521bebd1f29948c9c7c8f98d891849e33ba3826478af64f4787a9493864c9dd6212613c54a26492af522ad)))))
(br 53
(br 79
(k 10 0x11d4b5153e443c24455927c846cec878488ac5c84c7d1f250f9a1a3e9b9e28a93b84b2c455da26e8784c4414b094944fd1f47ad5c21f22a5c32526e95c250efd)
(k 11 0x1963ad5a8d19651e36a50915693b2024ee1327528408e2308c94e90a207171f284a4b2748a94de8f048b7ca3a031b033cadfa40448d1e36e15484948ab7d22bd5683e52284ab48f8a9819e27e83e50392a229184a3c4293a1257cc0d2224612cb1f212ecb848f912748c255a4de023d511464a2be50921301a3c6d4a87))
(k 10 0x70a64424de4b893c046f47a9412776c25320f2f93844b51ba38891da792664f0152a1c294e14c68e9ba4e51d2e263472628fd8d3e093cc51f84a6456827683278088b9ea7cc6c8fc2522a527d0e53))))

set_option maxHeartbeats 0 in
lemma subtree119 : ClosedState 218 (0x2000000000000000000002200004008800000000000000000000000, 0x81020408023200020202000000000000000000) :=
(br 77
(br 139
(k 10 0x5fd194943051e3e5be5fd973126a92d2d3b2ff3328ab18739e3199a860bd6665a57716958d93411cf192baa2be64a1da9930476ad47c9dacb1963b5829f98d0c3550e3553a84982325018d8871829f4799737)
(br 155
(k 11 0x3fb2495b2d1b0d58ca4a88a364ad969199c6483fb26362f454aac46d1155a64ce4051ee703391e4cbe5ae222a5aa68f2124cc6e0217a76d0c8f87a1c1e5da7ca1245476cb509889fa60898a13111314cbf476b04ce2327cc9476c44c124b0947853be42632560bb5969f)
(k 15 0x2664b3348c8737c0794c90cbe354d635d67438b3cec92ccc50545b3cac308c1468c1446962f4ab2565ce4a98a66ee2f4a50d74764a95a629923a95aac95a1ecf433395525a4c43acb6cf1d54c1d4549566721ecf2b65a36ff09932c5e8fd52932672b89930499b2c7c8f998a2295925b999c218b68f4f9674ec889f25e8f94c925445db431dadf098d0c862f52d48d31b3a3d0f0f)))
(br 85
(br 161
(k 11 0x264911f4465117f91a3050a3e4339e2ff488449023e922ff4f9ac4b63a1833b3ae6e3049d244bfcec4489121d8e2e2329d2149118442ddc2464a2b4c9968f195a3b677f9bc15af93266e3e4f18b884cdc46c7dd67f066218f10d196be511426aa11af944488c255a47d76182ed45c88c253e1a28c9e288d9c84c7e5687)
(k 14 0x3f511b3caca6a4a21e221fa92b34f50ed424d73b3aeff3747c2a541516ce4c43e662878ba3e4244492254a129f0892665a549014ea12771a278a127f076a76023b5e22026b60a128793848be4c1091aac2495a22608ed84c9e6ecb23a495318b8a0a6259e563e6a6878fb7c3d6969d8a0898c06a77393843d2c3e50f538f8b28c99aa826f21c35d2e6f1b))
(br 93
(k 8 0x43d1708f939438b9bc8bb9c8f8cb939438ba7c8d99645d1fa9a7624eed39e5624a96bb4295f31f1a2789f24c613171f2768a53563e8b90e8687)
(k 11 0x992f43792e47a947fa2e8fa6e2a4994264e9f09d2664e3a8d11538f8992247993c054a0c17a9435561226663371da52c7c265e25061327569172a71f1da7ca13371124c89d84c9d3e8717a3fc4b91e93c5d4a244939378497aad08ba3e9bbe52245d2780a950e10f171f2a9c7c84cdc10ec176c9d3e6b))))

set_option maxHeartbeats 0 in
lemma subtree120 : ClosedState 218 (0x2000000000000000002002000004008800000000000000000000000, 0x81020608023200020202000000000000000000) :=
(br 77
(br 115
(k 13 0x2cf2d4443264a88c544968e3ad5d9ba7f091110d23cb848bae852b842edc2a9326821c294b264a262a94fe121923aab325173290a918593414249ba5711213011378093e2a701444eb314cbf49f88ee0e6f1b)
(k 11 0xcca2c940c170bb64b0f0ff929ab1513f779ff1b0f943d3f236ef1168dbfea6236ef10a8dbfd075ccb44ce1e7c82d4a5ae9ecaaaba649564fcfdd62bb0f46c8da1b2d455df1112d4fe2225b118792d10a3e4c2b528e4050e7faa636236ef1aa8dbfe2a24af926e9fbac439aaff84af48d96746dfecb))
(br 85
(br 41
(k 10 0xcb47c911095ea2c3f63e5e9474dd968713775848cb5ae3789bbad16404fd1faf943d4c3ac75a44f64590922a7ea13472368aa13372133f43c444588dbe53a37cea83901435071d68da0f494288b28e9ba1e223b48765c9c4c87cc6d3a46d520da30a6430a2c8d9969d849fa77)
(k 12 0x13f1f2df2364c5be83c9c7c9fa07fb7d0dd61f2876fc7c244f63ad1628edf04e94adfa3a7eeb49cfe254f93b43862aef37d0f111c219c7f8492745509488df54af44547b1126f7f8ed1fe4ecb))
(br 69
(k 9 0x147b9a56e70435bf47b9ace9b90151cef075275925ecdca6455454fc5c95a4fcb49fc444255a4faf686eb)
(k 12 0x1833751c9ba8ea70e79b89fa390c544c1425475388f0ea9f21d0c10ced079569fd321fc8523291202a91e49bc254a4dc5694b1f47893a6e3f5098fa654e530ff2022454a3b53f2721963133272a693bfc7fa4e9f1478d87ec7c384ed98a1b27b1a1ca6cb1073f91e51ccb1af2b3d865952e122265bb48face9fb9d0e2b4659bc3e4ea9f0df3b93e3f47ea95c24b4a1c45da59d3f27f4373a1c86bb))))

set_option maxHeartbeats 0 in
lemma subtree121 : ClosedState 218 (0x2000000000000000000002000004008800000000000000000000000, 0x83020608023200020202000000000000000000) :=
(br 153
(br 33
(br 85
(k 12 0x20ecd37cf13fc2873f21a98a8747759437f8449ac489ec8b1fc446488ac1d221ed528486faa5da0e28b7f86aa2283a45e2bd2deb38ad3066e355ae1ae4e293071294ed0dfef51e2b193693b2c8d87fa18113473d909444ff43758b7d0dfe4de4ee7)
(br 77
(k 13 0x1c44c9d43497a7f132444ea4454a4699ccb0f138511488aa952bd80870aa4f564854bb4c99b8306cef5125549e2b3af5de878d50cb0ea33c45324950fa6bb4bda39111c294bd5fe7b03abd64a152f52f60e3343d8eb1511223c993a8f2f1889969f)
(k 11 0x14ac939c0ed92a2a3351588d0e8e938649c22d491888915e9ae0e9f0738e737ad532132e70f6bd5686b0e12f4d70711138456932bd8ad0d3e8b0e14f883a7ec639c35a7e4ecb)))
(br 101
(k 7 0x12e4fc1c27e0f631e23854745d3776a6c1ac7751d564f9cf27)
(br 85
(k 14 0x26c9f96f54e0e52e6eeb155a48a0b2529424576df11a1bfc0fa4890a6b10a6f6b83c51b429ac6f1227b7f88d9ec489bc3250a4e8ff489ae0e5fc27c7aa229135c1e4e0f637bae6e4dc5689d88a0eff458fc75a12245fe4f8751ae6ee710949cff4ca6e77)
(br 77
(br 79
(k 6 0x107358eaf510a45464a164a214f188a0eff)
(k 12 0xe19687f7a867172853ab24424f16a8a1a1e78c44202a3c65c238517649531b42a943b4779fc3099d0a244671fe229906d358fa3a888a4aed1d53f2031b4292d2031b424fe1de839fc7d1297fa8e87a7e77a14cebd04cbb488b861e385224b43fcf3110f2ed0ff5ab544350aa53a876877cb5c2850ff4de5270bd4435ff1164892a22913253724a43e3684bbd7a7b))
(k 11 0x1c299132bd10d3b532708e1649075ea5c445321d59273a3c1ae75a94fe3ad2e1dc8f37852c1d273d894a2f437393ebb1320ad769ce41d7a1fc7564bacff3d93e8b)))))
(br 85
(br 136
(k 10 0x47ca8a5b4728e35e6f1b0489ec48a1c8b8489113e9d1fe8b8a845bfe5b6f11d09f4eb45fe8fa6f4b09122dd63b448c250f3f)
(br 48
(k 8 0x94a4ac91fae13c4252e18a9297892949612bd1fa84b9c35c913d884b5d0f1f)
(br 169
(k 9 0x334913d47b1ce9b09d1d52225b473d8649232d37bac428852465a38636d70e13c4c1429223e53a871374fd4775870bf5ae8b)
(k 11 0x2531724b5d135ba88cd1d37aec6c3d4857f9ce9bd44386ba868cd3c44c9835d7f8eb9bcb4849192db293b65a4252973cfc8a9fa9288c9e33513f6f9ab311932912284c957a1fea3a2f311fa2ec9d8dcd47fa0e8bca5257a8d7192eb4dc19b63bb8c1b7bfd3f262609a222dc2848ff8cd1e5a2ec609d5cf69))))
(br 93
(k 10 0x7520470a5c6489f90b2945d4a7f10a3f4ea4087545cfee71ae15a52b5e1e32494a960e14b29222e135e3e739ec8b94e4e91e6f11f45dfa9f)
(br 69
(k 9 0x3244ba6e2460ebd0ea2450f1d67a9fe1331176b5d6a2f55a8704cc543aa15fe9f)
(br 77
(br 115
(k 9 0x84a5a46d0d9ba2e7f10e6724a8b9fe496129111b5a876a1ac938511969fa751fa9f)
(k 11 0x7510a4968f1b19248a1e324a5264cf4b04cc6d0a424ed3f47ebe4fed725a10a677f83f62b314952da391d9fbac489922441fb266ea38912968aa362165a757f884af484bb47fb84444f93865a264e17ea95ae35ca7042cc5254b5fe75879ec5c91b4b5157082f43ab86622e49996842b849992bfe1e12d425daa9152f90ea4252d76952e16ba1c7e82e4eb1522a4c50b0f52dfe9f))
(k 9 0x445226ba948494a4c9daad0ea122a532475838ad8fa3c425115e9c2265929723e708a3c451f52878ab456c257aa7))))))

set_option maxHeartbeats 0 in
lemma subtree122 : ClosedState 218 (0x2000000000000000000002800004048000000000000000000000000, 0x81020408003000800200000000000000000000) :=
(br 97
(br 159
(k 11 0x4b44aeb25662a8eb8413a3aa2e34557595c65af91e2434fd17656bc5375093725dea3e4b0a84d115af196a3f2929a22a9134456912f11a2449de5a1dc978fc640be53d0dd67c9e229d2e9b9f711)
(br 155
(k 8 0x1bc7722a93a36a707799a369b22c4b5e293a7c2b52b78a668a856bc4f926e5aef)
(br 161
(k 11 0x10a56ca4eb16323e7a943510ffaba2e52fd1ea88c54b89199ac6c45494bc501509294d5ea274b3ade8b1fe9788ccc788ab26df24a4132a194b24f9b48f97d84db3c2ac6b75a7e232d)
(k 11 0x2572d46c7c92d78a2327123928f9aa8aabe63e132f19587ccb429c9f7cc7c9595af5add44103298092b49c14e99226573516733cef95ca5e249c77cac5594f1f70896c8d277cd148c8f14054249535889111ac2159ef12aaf996894aadea101949677ccb4949f2f5a284a65af14049ac441572daabe69b33))))
(br 113
(k 9 0x4b5294642865296c0496a4f110de919194a52e4d8a51ed4e405524752527f374fb841bce63d9351119dcb53f4053e1cd4e26e50c5450c6c8bcb536c9)
(br 145
(k 14 0x1ec4e8f94c9333dadca2a5a93a669f0fe284729cd9e1cd274faec4b5fe4b43e50a3e65a88b7c3e501729e2889013c51193a7cf613f3321478a0294a84789f32d3786fa665f49cfe0993250a32543512aea58fba2bc53326650b944a43aa65e2122ad7ccb4e6ab1f22943a91256a65014a47d8adaa8b72ac9f3fe86f9968df3ee221332d405114a4e150a2c1e2a14447dcb59e1f3334f894a85de9b)
(br 57
(br 153
(br 85
(k 11 0x44488993251926b99e6fca5192321e329455424a5199d83c6b23fe534d4d51588cfc15af194a32465113c5327ca2c1fe496b3114c9927c9594eccb8cb948c87fa6467d66223c4bb35d0194911405920ee4da044f9226b0ca7faae48ab5f32d)
(k 11 0x12d7f919384c92ddde2328a8f12aaf9968f97a9353156788a6d9f4b056be65a3e6222b5ea33cb7778c92ddd665cdc4459e44592fb0914049f252ff5290127dc22528ca2222ead96bad9219280cb51132d6e97))
(br 161
(k 10 0x2322ae3e2ee524ec70c751f1c2809772975d1447e6a55d6354652fd11d465564743c55729509ea8f84a556eb3ee233f0d17a8c950a32285c24ac67cd5294fe23150de4f888bacdf64878a64d14456e26d9e3e511344102857cb7d5619e55c45f72d)
(k 10 0x12912ba8cd49ad2c0fb55c466a444e1394659427dd46771523e27d013c4eb3c84fa3b3b4ad1672d149b89f4d880c751918b2947d567dcfc23ef194929252fd9d84b844536cf7dcec679fe8f8cf19ef18bd2e5a16f2d25c6f3ee7f63)))
(br 153
(br 33
(k 12 0x27c5ba2c384c9508c97a959888b74ba6c15af94f87ca7d6ecb1927c8ad94a9aac82b5f2789ae761368105f3895a8b1434a89f4d9ec7f1517f9ae22286951ac67a6c649f2711927cab5ea22c6b22a325226f1fd421273fdbd96ab)
(br 101
(k 4 0x9d26455b7c4ddf29f)
(k 12 0x709929719288adc64888a5d6e6793ebb0ef1f288a52ff5299e4f959265293e44e9324b93f115ba2c7094a64894b25ea38435b25424dc2ed9e5b992fb16e9788a6c8c89d20278a5c9119e7fa2c7c8f964a165a1224ea548b2527ca6c6f93e19238a74a77fa5c25485245fe244814f9ae2232446e6a96be5297a84f9fe6b1014e881369224a50a6f1328b508eb33c1af4d889f235e5264bfceeab)))
(k 10 0x88a9cb7044bfd4a3e48ac459e4f875cb475c456e8b045bed9e1fc8b22e975b93ebb11b22296bed9e4456e4dd3e9b0ff949354741bd0a3fd1729509297a8958999aa53151d73f889293c51b3ae3e3e4d11f2df3ee5aab))))))

set_option maxHeartbeats 0 in
lemma subtree123 : ClosedState 218 (0x2000000000000000000002000004068000000000000000000000000, 0x81020c08003000800200000000000000000000) :=
(br 127
(br 73
(k 12 0x1331947429ccf2924a4ae52fd0d113f25a18bbd0e564ae770926a2aa6bc95199d84cc9519a3c544461a928b526632123199d88cd1cd71cd572d288d8e868f855c26572d08fbe51128662899a3a3f1948a3a50c54d75532bb2980c6c92a76071265f288cb488c94444f12663335a183c5327096794d153b0a72663284d0e570f)
(br 89
(k 8 0x23b0912b2b5e32911b48be44a93ab712240d1b4b5094389dc25f6a503aa760248d2d4951948909545452132721254cb656e1)
(br 57
(k 11 0xd7a8a1329213251421d5222b5332d25a87adc9486f4c9252132955a9c4a556a0a8a1fa81aae6a2b4fb54e5b1f212425325b878d148caa3031332d2870955cac1332d424ea43d6e43cab2654f3b)
(k 13 0x4c84e8ad4c94d0e1f28753478ca4f6129384f6a52654e13319235274f8576deb190d3e6ae8dd05453ec8ca568d21a80c9d5723075256e15289590fa19ed3213270aa4569527b06f8c92d496868fa4e6b4f94112547e824666b57091119a6dfd1d4465a4666b4323e4b633471522a3478c94384cad5703))))
(br 124
(br 143
(k 12 0x20696d4c55d0c40d094b53e55b5c4c92e49881d45090d7a9cb5565b9cc2b6a214a8c95b31112a8933358186896a910735293ead2665a8d84c93e5054a8913e4cab612870e551e5a24cc551e621222450eab13268a7e6b630e62cd2e4390f49843c251b5593f3b)
(k 13 0x25291cdc9989996a463449909981a67190a7266068491199c8e6e4b49892d9bc0ca1a6f338ba7ca1a464b5338c92d072d16873309b529334f89b25a52b5d27318b8a2cc42b53e49cb486a8698a327dccd23a3b7c28a96a63173852907b599374643bcc4e73b5289726e8c86f4251b98a9d324cd6e28e2b37f56e77311199889996d0c2666288cdd2604cc0c93a1cb44b53524e871911b314dd3f0f))
(k 11 0x1670f08759c7c8a87f8e9297aa3227cfb252a12662213e8fd04a1943112628fa67291571d0e69984b9c2acb32ee4e9b92b4947ec5c425fa1fc5b19c8781cdc4de07274f8498e7431194c606a724a29e624ad254c52681899d354580aa61e2522629f7192942656fd3c41fc735596349d3e2ccab43c0e3ee1)))

set_option maxHeartbeats 0 in
lemma subtree124 : ClosedState 218 (0x2000000000000000000812000004048000000000000000000000000, 0x81020c08003020800200000000000000000000) :=
(br 73
(k 11 0x28453663093444a942285a21ce7f9dcb35a869284793254e670ab4a97210ec33fd661fed11f29127e7fb84b953a144a484cedfeb714a5a929252b5509562acc953b7c739091cb1b52dfe2d4ab2e5d62e5c62adae3e4f11c2eb2968dbfd4e99)
(br 89
(k 10 0x1091568d2845598664a5c9512a6712921d8650c98cfc6910e95678c927e672747c9931b55a142ac9d19e913b909244791b4f14392e21c94b0cc913a84aacfead13b50c977f95152df6b7)
(br 97
(k 12 0x50a5c7f0fe284912650ead28e51eba12e43a84953f6a23f69625c870a67f9fbec425561fc67956812dd3e27ce52450921248ab484a850e6b15a212fb4c856a8499438a52852e49c7e9d73f2af091771b559dc3b8fe1fd224a4f94287e93f759ca84a3677286a59f6759fc7e9d63c93f72943849cd32a7)
(k 12 0x35d0e2b4fe53c8c244d63ac992052e4387da1e46ab19e4f96e4fdd62c7351f268929539324a54178d2c50a327c856bf533511e2759be3e4997dcfcb1aae55cb714edfa992b9f8ad29cd7a1c25567315a08784ab4569cd3ee3))))

set_option maxHeartbeats 0 in
lemma subtree125 : ClosedState 218 (0x2000000000000000000012000004048000000000000000000000000, 0x81820c08003020800200000000000000000000) :=
(br 155
(br 103
(br 172
(k 10 0xa529c91284991669687ac26ae30cb393cac256b393c3493a5af91f63ee461fab5424fb599653e4fb3d5873f03bb0c7322c7b538b92dc5c942f53e5362469b1cdf733)
(br 165
(k 9 0x14e928f999a6c2e25394a9b2b686fb1e27c84cbc5015391d7db0c395e27d9f2b3)
(k 13 0x3ed1546c7d9873f0e54753661ccc30d27b2a4a3e65a2ccc39ad5c5994e95a6a257337a92d7d8a726c4d94e599e5f27e853b0c7aa129b1fab39f9193e60255c71c9c7d8992dde32d23a918a73ed095992961cfecf4d24e2cd6a2658632491b952b84891dbdf61ea9b3ee661ec7198699bd4928ad3969b0907b7192b3e50159c9ecf51)))
(br 135
(k 10 0x4ec990b3a38b3a5b24e11c28709b1cdc69f1922d4a7265f2932b2a68e11329727c874e8b34983393e9909f4c9c294a147353b0c2ceb23169a1d65a5353ab7)
(k 14 0x4cc9996be4f11fa81b9c10ec33247ea655a32572e30e72ad3639cab3992d45586fb10e49b5c265fa848991861d5332d0f64c98b098183c50d3ca6c6b1cc93296671f2535c27b53849d4e998ad848ab26d32f96b909324a72b47e8a726c7381a64545e2c371a7c133414244f926f54d898a2a96a648b0e691966870ad4389d29d32c31159894384aadf73f)))
(br 161
(br 159
(br 125
(k 9 0x14e8b0a64ca6c4db9c5c9764d9ce528912b456a6d328712e3f94e26a78ab50e21c454fe9b29d32c31924c8aca6523a6a6a4265a4548aa6662ab)
(k 9 0xd6c31f27accc7ca64576461fd56eb1a24ca12e710e3d51623294bc4f5618b70d13faadd64a4a6a6b194245a98684a5c43c3dfeb3186186853589b458ad264948fd98a14e621e1fc734bb0c4354d94a6aab232404e594929464ce4ca4dfe4d53127d23232216521fc734caadd6a7))
(br 135
(br 73
(k 8 0x9921243932e7109495fe43acc61932e335c428f63fd32a7)
(br 61
(k 12 0x4c8994b90e27d72e31923e4e74c96a39d725b83aae5c63e47ca64b924ab76782e59e70ccd3a9b13b6499e7086119ce34c93b3849952a9c53a4a29d925b93b21d4ab3)
(k 12 0x29c38ca7619669716e27c811d49294a851253ed9e2349d619c49a94a929ca1d65a8da64be079244995398a264ea9f132b733a6c4c85ca659e2652e085528e54cb3d4e59c1e509569034cb8c1c6793e4e542922a74f97f2cd6e73176399ae2b478932c37188da126d26af12367198a8aa653613578b0cb72956687)))
(k 12 0x9f33c849254c89f56b8c24dae25a26606496129b24655926d74fd1c424992b44cb144ca4d562a21fc8dc6509a388ccd48ccb49aa1b2925a84c96aeab1350f28c95b2d21b29aba5d6624a94b0c496128da4c92a2a133254a6a2126994668eab2569a893998ad4668e970c324e524cd35bbd2d4e24b094545699e2e4ad4c96e5bd5615a9961cb42acb745ccdf6ff)))
(br 125
(k 11 0x2a2a9cb42acad969673b0b79ec3badd17330c37f9bf4709925a5bae480d669a16f4d96f3319e59ced4b26b4798826d02529865bd3430e8ea5a1c54d369992c3c13361968c925aab0ab6fccc2adbf230ac9734d4b59e64acc84932a690932499a8a5a26551456b2c3958cf2ac9954c67956099324e6ab6fcccb310e5592d2b3154cb0e633f)
(br 149
(br 159
(k 10 0x12d4d98629e4659bc461966f516e999862dd26324aeadd66ff133558fd49893282fd4db9c738a74cd5691986df)
(k 13 0x1fa81a4ee71350ab78d34719673b93b3c9da4e09973873a6d570330ce3a3b7c40c84a4cc3156b3b38509668c9732d2d32715733a68c32cc49986599ce4647eb25564a4b99ad9ea224ea616a8487b14267538c537e66ab0b93d9ae2ad3353a4cc31093dace8eff26224d8a26cb31c2932d66fb0ece1ae930b9bfa6e6624c2652735a99691262dd67530b3bfd66770f))
(k 11 0x28eff09748eae345235bcfc4a4f70f055bae7e1ee1f3113b7f94752e1f2528e24a8c88b1ae4ea3aadbe267192064989b91d1c48d57274f846e32968ab92d1c5992686a4b3b12555ccdfe24b534ee1ed7246132a0c953193a764249909961b7c9284c94f031333598c3e8ee3)))))

set_option maxHeartbeats 0 in
lemma subtree126 : ClosedState 218 (0x2000000000000000000002040004048000000000000000000000000, 0x81030c08003020800200000000000000000000) :=
(br 148
(br 143
(k 13 0x569424b94ebb12e438a114f0135c4caa284a7f2b0774cab4e691aac4b91a2dc54992ab7aa561e29525ca156acc5392a2555a324df2b54229d32c31fe3fd6e3253237cbb40452b246b29c52b5d12325013c5ea3fce795a4c5993f4b8b1d4c61cfd26384a510f25d42c39588725d5ae3)
(br 149
(k 10 0x5b9ce9195661d5c9d819d42aba896318659d9e8aff16513149d8e9a594e71cf63a28b39dc3c708b36498637cc55592630c55b7eae324b77a90f2ae760b731646a1a6cab0c9a0a4dcf3f)
(k 12 0x9fcc486b250f21a4955a28aa5b3c55a9667cfe0287931496ceb30ff7a90f49887a4e76d727e9292714b3f8094554d3f87b8c568d72b449c05be39c4dbd4df8b8d72b5fe3d41be93ab9ea1bcab24d4f011427a9cead9fd0c67893284ad29c26d4299648539c73f1eacf809ae38e1f37)))
(br 154
(k 14 0xc325650a647a8df4984fa373737d3f49d4249c7acfc93a56df3a89f93e6fa6d2b1023f93ead10356a262e50d2b24c1c54aa14cb240e71f4c88ab3c8d23e995ccc43c9125c89f0a7a1a630f1ff2b12655c7d32f1276988a8a37039b86895a24c9953cc41c52e559a216a53aed1224c9f35d3256d463ef9)
(br 152
(k 12 0x5361211fa6c0552a523e3445284db9cea62c268243c87ced031c69585b9d5a31fa6a642854e5290f27d2b1d56a1263bc3c1270f9b8e3a3a569f8b329c9594e938f99d520a3c553e87a6c4dd274f9034ee1e9fa9c619564983a926d153c7d2b4cb8446e6e46e4e9d840932ad35c53aec46acc52932c309927dae68a4e3ef9)
(br 146
(k 11 0x26447c932848f92653a66869b824cb3b2d84ab92659dc676c9132434a920486846a6dbe4f9131721a24d533b0ce4f9fe9964d0414273d76861fe9bd756128eaadc67612684cdc53a3e719673b1ce678b3224a78f88aa6ca787d0eb209f4db9cff47c7fcac13671a653f37a8867256ff0a738d3244a7e82e1)
(k 12 0x23f0113f47c8fb3d5952b2491880acc1ecf245a9e4e54656e126ef90539662a49f265c70d27efb2124253e2841329b64b9e7f37918b338c9fbec7196737938e12a4991beb1b247393b548e74ed933f06294aa16f93b3d67f0995d044de4e27efb50d270f59fcdd924fd27099a8cdc9fcadc315)))))

set_option maxHeartbeats 0 in
lemma subtree127 : ClosedState 218 (0x2000000000000000000202000004048000000000000000000000000, 0x81030c48003020800200000000000000000000) :=
(br 76
(br 124
(k 9 0xab12272a1e9308987bbc8f9864dc449a28cc7c465230d23e87cc526a7087cb433a4e862a2448eb2d9b887a6e9377a069b)
(k 11 0x1194dc0c30c538e584a4e3eff14e7187094c9f909466aee345886a629694323131262e79fa7623a2251584a85319bb8c4c5194266f034d91523ae10898eb2486a2b3128650e2b292528f93b50e4a5054d9b95b534c998c244d67e24a9a94ac923ee5a0896a6b1f4c6a6a6c6526ef))
(br 91
(k 10 0x1f34733c739eb3f1f30f19f372869b896be59e24a9da5a3e5267ad0dfeb326e4d896a6e46495094c41927542d056613668a631d0f5989379db2443be4504a992a864fe6268ca526ef0f92347ca1c84986975984c50e55be4c90d6175253bca5271f)
(br 86
(k 11 0x2ae1280c74202b32029b4087aa02a155850c04f510f1f61ca40a14fdc68fca6025053326aa68ef94b4632252a0a848984a948487b539560df33e02792027a89d2ba04854d83d8ea9b1ea8faac3bcf6e30deb34b81bdeb3f07559bfc287294ee128cbbd16c9262262cf5983a93aff33c9fa1e67a6c19e55cd606a7a1859b3e6e50ca0a6eb377843acc43b0c4b88748aae3ef9)
(br 66
(k 12 0xb914a1012452652ad4ab04da944da4ddebb70c6414ad13863230cab7a853d0cb31271f38e03291c6618ef38d164984c5debb2e53627e9b5592922ea0c0455a531947566c915614a93778ab2523fd569312298b0d4e4fc98c3ccf4dc91898c3d3749bbd3613b8c867c04752765a3bcada771f98dd455b1566f9)
(k 10 0x3244ed47719ec5094e8b19e0ea4690f0373a6c7390d7190f7793b8f8f95a8c953a4c508a53e5034d87ca5e3ec31037c8e79f9014668e109465fe4fdf29340d4e6b853be63eab)))))

set_option maxHeartbeats 0 in
lemma subtree128 : ClosedState 218 (0x2000000000000000000002000004048000000000000000000000000, 0x81230c48003020800200000000000000000000) :=
(br 146
(br 112
(k 8 0x87a5a09354cb48b8a849936b52a49da86a784bbc4ad5643d262ac87a4d4eff)
(br 76
(k 11 0xa143427dc67d9ff1511f3fe063fc50bbe2ad109f4d9c67d9de1c6c98acc44cdca87898bbe2b2904fa6dce7f8a72827d35ddf1911f35ca77f8a6cb42251655936e71fe33d0f4d95661a851f7d9474ec6bd34398f6458fa22c5aa4d1233c39ab4b7294894da0461936a10a77195351d4d4dcc5df09)
(br 100
(k 10 0x4f88bc0cfb4dae449899ca4eb3ed36a90732627b9d926a7052a851f7daac4991927d1223477a4d6610f425339484ec25339dbbc87bd536b71ce2ad1722ea98a8cf504a71024e9171598853a2632143370acccd36812ac8e8e34f93a45cee124247acce52ad)
(k 9 0xd10a18a856c55337aca49d89326c56a84da2b66630c49936b72ae3b09073ae4a98c8a92ad298489b27cd10ef499eaa95ba3440d0f2a6323fc9d93394bbc2cd6ea913e9583be57594752956a8612a5))))
(br 111
(br 124
(k 13 0x11916e5694a1cd3261856b5d5630d4313f39a647da1a8c8fb98947a18ef334dcb4252a709f8ca2e9b39cec8c89f296621174f91943a6e87032524253f515294ce2e4c61e14b1743c4a54a892324daadae044a656b194a5de2ac994a54e9309d2650e4b8911ae9913a4b93248ab4266124d606a75586baac529328910e5b8e525d0f4c9dc425564ca9d271f)
(br 128
(k 13 0xfb5cd272568fa4f414c48495242484a24a9a6cb493a6645d1f988ad2869fa4ecf136ab96b248192626ca52d41928b26c97718897dab4a91ae4daae5a2ac938fc746b85b9cb5735ca7a1a5624e3e25aad2a43250aa124ea2a7e96a95c729)
(br 140
(k 9 0x126a90a925526d115691024d36e7819fe21e9330dde9904db9e067f89330dde8d1314b5354ad3624ce347c55d0dd67f931504969273f4d496a8a9a8939fcecb0ca5dec9)
(br 132
(k 11 0x38d538ecec15a559cd323454b2d1ce5589377893142c309b52956fb9688b2ad3f9189315a50b0e53431f6558fb719290ff528fb5598741508fb324a18e32af43b09a31d2d69f8fb2854b419694181cac504a1618538b74bd050339d2655c7c2542ad431501cdce9f9d682990a928499a0a95f6324a51365b90f61a65de2947da669b31)
(k 13 0x11f0934b6868fb4496a0699a3a4b42aceb034c89d1273f04d912a124d328bccc097529d4ab388891d5332d64c342adf60ef5ba66861429dbed931514a2069b1033a87552a6ad14c93f3bd03648b70b768a64719474d9ce15a55932a17db262b312562669b24c4fc4dcce1ac90a186b0ddf29)))))
(br 91
(br 166
(br 143
(k 8 0xf90934c9a3290c5265f280c3c1dcb3689ea4c4394ee9926262acdf32708d225f225c4baccab24cae3bcfb8e8fb262772ac44a4d3309)
(br 119
(k 10 0xf13e50924695cc4126b913649a6449893a1a25e22e449936999893b0ea44a763448949d0c2ce76254d14993b44cde131d1e23e4a1a63093444cbc5264248ed044495af1286d1969eb29212878a5788d11a357152449a33b8e861cb487a4d3319)
(k 12 0x25280a333f08513240cb66e809ea1332d4cdf2cf0772148d205e24b5f24a5ea2528ccfdd648cf513f96a465692d8ea1f197facc809297acac2771d9b9311e32d8b8f918659bc4f5938225e24c9f32d08978a031d7f896c2430c9b44c047c9724ccc61efb)))
(br 143
(k 9 0x30c55c4ccb68225a9994a4c399e20f9baa3b093c526425866b21ea58f14248d25ce6b3)
(br 119
(k 11 0x265f32d0628ea49a665a126998ad04689ea456573108996a7624d322b445926991a2b0aab3b84909039a25269908996cee824ec49a66631d13f4cce717672a3b2d1094b63a89b09ea2c33f4ce562648e9ca932eda20bbaac2444a2a96a6741344448975dbc55b29)
(k 11 0x1cf3f43c45d337883c653177ab3c23af18b88ca12a0cad1d2123c509aba7f290e63c5172d7f8949294665aff4fdd6b308ecb5864b59e267151327ccb422cab1169996c75fe1328ecb61efb))))
(br 124
(k 12 0x8ca533b067cce6243c67cce324253394bd4176619a335879e25544f90f4184c7c1be521def121efb4386f6493221ce513643bed862ae6b9f6ff47d5635d3e2644c5373367cb427c874d827ccfaecc62e26c8727c4ccb46793e4cd344e91233d23358c8b325a9aaae3f03)
(br 148
(k 10 0x19e30e7f150c32ae3e9fc2467ccd0121261966ff22a2aac929421e3e96942c384bbc4b5de55d3f14eab0759696653b0dfef1)
(k 13 0x142ff4c55914247d1341848d119f332b2f18ca9440e6247de223e4b5032851f7f89b73d0496853b0cab8fd36121571f40ce78ca648ca124c8f120696c6450c255613284a844c8997dcb40feef84c7d864059e176559370973c743d4ff8a84fe2a4562ef59891d1535599f2d8093f47c44a7ef539e3222e8f8eb4123f551fe4feb3151564c873d04eb2d22a45e024fd1fa8c7612c9))))))

set_option maxHeartbeats 0 in
lemma subtree129 : ClosedState 218 (0x2000000000000200000002000804008000000080000000000000000, 0x81020408003040800200000000000000000000) :=
(br 89
(k 10 0x4c4f54947588cc564a40c5cc54eb4725a252d58ab5c252c1183118a92d1ab151872978ab488982252c13a98b0f24a4ecf53ae22e5222988ed6b9ca3d5451195acc70e2b4e535ce19b87ab967e3e4c523288bb61f1b)
(br 97
(br 91
(k 8 0xf11194465a225e28aab44453ae52468aa324664a516521d6630f)
(k 11 0x24a88a2492a229b22a8891592a84444f5516524de4aad1326a982445318f850b048a9e2ad9489922aa1222a0a52ad92dac3949e33833ab4569d4266229d29888a2444a84304f128311448f13aab4e628488a74d68f1e24462a6b896c45152465654594bc55a4451509d88c947acc61f43172396524c456cb5f213ac124440d2d4eae4998c84dc3ce5889434652915b2d4c5e2df))
(k 11 0x6b9118795a8b1114495a3e5aeab16e4351921a98bc43867f1b2928690f98c44728e18aa1e4c47b2decf254d84454378ab44963e2262291236d7232a4b9557230b90eaada18ad35c14d4356bc42856e92b95563048f2dc47d5a2dc8f72c444455a6b9cb25044c455a6bd0dd6730e61be1ae3691111a49e28cab55644443e4a8cb7c9bc6d3703)))

set_option maxHeartbeats 0 in
lemma subtree130 : ClosedState 218 (0x2000000000000200000002000004008000000080000000000000000, 0x81020408803040800200000000000000000000) :=
(br 125
(br 89
(k 8 0xad22a395017e8f54ed3188878a02d513b96a2b1147cfc34576808f54c456976fd1eb1178894bf52572c7c94a622933515b290e69fcc5fa27ea8ced291378a95d5acc6224464b0f)
(k 12 0x9f989ff3f27f0f1153d67e879fe8b05cb3d0f2ceffa18ad19d4327e939253f63e88a3d767313e80896a8f117f8b93f4771aa172529cc7a94e228f9fb4c3c415b2d4a5e223e2ad5129569354c5295cbf41225c9333112294d662a4dd551333196c467e1faf12930126ea4c9c8aa225b8f51724cc453b311fa4dd6e26f5988ca488c961e26294a4a535142dca69d24ae50ad9493f88bf63ec3))
(br 143
(br 89
(br 114
(k 8 0x23692d046097228a9da4d3252ca452a764a5ea75c44495aef9)
(br 141
(k 10 0x1c2263115a85acc606f91293e4b961892a628cb85114a4f95abd4ae8f95044ccc606ed)
(br 96
(k 10 0x8689988bac76ab449daa1294c56a4cbae2276c047a9863d64a76c3c385ea24dfad7)
(k 12 0x3ac0f6a96a96e92d442b686f12522b5f2fd1f2515da24a88a44a97a894933117587cc96064a53150ccf1eb11788889f24cab498b45fa671f2445257aa062b52520345445d60e198a22f53444c5f29487f88ab5fa35498926992b511789e45d9ae3e43fbc5435696e3d454bb4989aef9928f917240552f5344948a57cab5fb2d))))
(br 97
(k 12 0x26292c3d1b1be76cb456bf42660225aa0ab5f2e51d63ac509ea56bf4494fdadb94e62b44455aeb29a3c448ad2d4fd405424c87e899445ca8f2dce64995611ead2027ea8450a4499299dc80a5a284910ad93a75f22849f127526028ca22ad758479bf2d24a9d1a247b0606404d727c889512229d7cab5fa4a45ec047a923111114893e4ebe5ca6b)
(br 73
(k 14 0x3841d67fc4512c13c4f92e478a22608f9444c11eaa12e6366fa448d8fd88c045c96e2857a52b94789ca1a25ac0dc25c9037a8bb395d68f0f58d85d85348b54489ca990a973a3dd646dfe81894bc4f93b5311523c51948976eb6f9dc928eb3d4e560917265fa152435f277054cb5f294a242a4ee72c65bed7)
(k 9 0x234d6478ef031c215b11a194c27e866b8ee27c8894b01394ad479cc3c6223fcf11dc7eb5ce63f4eb35e4646c76cdd252366fcc42755a8d9de06ab0f11c2eb1dc7eb5ce6bb))))
(br 107
(br 135
(k 11 0x45e02126df46d670c1b7d0e33350fd80ca43d45be86ed8c9c325081a6d19709252b29ab0c52ad5ea1fac337df331049b85fa3848b24ca4b0dea545433f5f24651b495db37)
(k 10 0x1732d253150b324e6efd2027cd0c7e8c340e4aa1a7c8c8f5928e55ac3d5a63e6072525a72a2ac39b85d9cc8aa5a7ea4ac30f93864a7ea4e2e8f12d12626e0696c95f2246f9989314b5298083b65ac348c54a4c1ad864d927038cb7c4065a9190d406524551b988d520649b7d1b8c88aaae5315a4b5be4c5faab16f98c0c8c9298aa4e86ff))
(br 89
(br 135
(k 11 0x12949c94a462bab5454c188a9b31131445ea76c9494a4a494f53e6635b1114956e8da07370f9405254668a17268bf4f11cc88c95ea39ccf354a5444f91ea819ce7348e6343)
(k 13 0x80a062b50175cdc56a0272a2e252e522f0173a3c949113f66223e0223e3246c73ab43853149ed647a370124e75b966e098d2469cb51efd46eb646529094c5dfae7a1cfc4b6023964a1f3251114a4f972bd41a4d14787abf4569a311b3c064e4b5294c5191c293a63011fa8dd6d439f8f92b4445e230df2e51277e8fd186e5888c328a98ad4e18dc066ecf))
(br 155
(k 11 0x3ac7e9d73f27d0f27e87a4c788e52b472c0636c30fd1da61c45253053e4949d1da70b061f031d64a4b7202e139a0656c3f47ec06b6731ea75a7e5328e46511728f58087cd1ce5929ada63c50124b0f4989f13ae53d5011424fbc43d5010b588b94f1359251cb1139b3c1e311494d7032023c50156bad868f)
(k 11 0xf13ae524664adf45c405c23e4f1406627a85375cfc46481a476f1326fcfd67568182998894e02ff26237d3148c81c96de3d4498b581a6a8acc4536072526323b3c3c75878a02c33adbe1fa78b0e2e30c73262df3d480986405194a52d3d43293248c44e6eb9f8f94943e4e7989867acd4888c39a849986f592a47674fe1e8f))))))

set_option maxHeartbeats 0 in
lemma subtree131 : ClosedState 218 (0x2000000000000200000002000004008000002001000000000000000, 0x81020408003040800200080000000000000000) :=
(br 131
(k 11 0x35c9a8e192a3aeb25a232eb35e663acf18ba3c4ee3213e52582a8bace58e8ed23278c5e5b3f05eae44ca2ed79694546c889f2e524afd3c6771f23a2032d465ae4fd1714e6b23292a5a8ba6dd625aeb2031d4bb7c3c6328891917b1d9aa663e4f14047cb94768ed78ae46f872de47cd556a4cc465aff)
(br 143
(br 157
(k 9 0x11910f8cb04b71e3114946b94e445315aa2e4c4e1929251925c9ff4913f3168bf41a26b1caa77fc6c35df222298a95fa295e2df)
(br 127
(k 8 0xc3132d71fa46d325b9dc5b868b84f97ea22406373116a46cfd0eee5618fd46d4f29)
(br 107
(k 8 0x92a523b65ad51ca4b5317ab043e4c112952c04225f2a196a62df24a142f9099a9972e196853a24f5948f93d662fd)
(k 12 0xa720288a327891998a944c6063c51e53b8476877262d17e9e2b91318188e4a4bd3b8f147bd4788e17e898a3ce50eefd7384697343819cc7e88f2ce061ac989ddbec325a3d519a691d0ef2d465296a85c966264ef2d077649cb2913f317e95952472ca481a93319287ecc6224b470d3496a3294b54384c9968e594a62fd0fd98c44949c28894926593254784a4bd3bcb4444775acc5beeb))))
(br 107
(k 10 0x354c10993864a8bbf4759fa1fb25a38fd8ba3c8ca4a495fa9f096c6529608e5a19faff2329487acc48ba8719609317e854dc2f53b470bf64b0f12d8e9619283968701436523f426e3a9f436623e4ed29c4b5daa91da72af632df)
(br 155
(k 10 0xeb111819e2325fa9b136618f18e87ebad928f078a536b0d54051e4656f4d192fd75cfc445258184db0453c45e21c2a722e9b7ea7c8c9fa88a863d64b0f)
(k 11 0x13f1290e75acc62292c3c9f898c961e2373f43c949fa21f198dbfc1d6bd98b7d4f5b08f11e730a92d49f98a4a9b8784f93187a6cb787387a3dce3c501464a7232404469caf18e90f98a6dbe21e72dbc99ddc4d61e4a5ca2e46fd34889ca994a63b670d18e843d33358c8e594a9dff43)))))

set_option maxHeartbeats 0 in
lemma subtree132 : ClosedState 218 (0x2000000000000200000002000004008020000001000000000000000, 0x81020408003040800202080000000000000000) :=
(br 103
(br 61
(k 9 0xfb1e288a32b911d4c44ecb5a244632e11de1e33b8f93187bd4738e53f4f1888e7688f17d898b444753188bee1e9b1e256888a9deb27)
(k 11 0x6b1fa3f89e9b096264fb1faa79d98608f92cee993999c3c4fd4d88d136344be750ce56a22691d83f51a3f493c4456c74ea27398f54051d1024cbc449c99475ca78c444d992568c53a856934989dd32fd25a3c64893c05ca2b445b8450b0c9ba6df24ec9b77c6c1a27dc45199da4e04b3b91639c3e6245c4d92d88bee3ab7))
(br 91
(k 8 0x7512945dd67f26e988949fde33f2627c9e223c771fc4e94a7b7dc7c5351d29b314943ac45f70f13221ef9444994e85297275c44eaef)
(br 61
(k 11 0x4a4751ae77a1e9903bd0f4cbe5ae2227cbec9db44ef0fb9da4b0f7ab54214f5948f54b452bf43be7693b94ea3948892d98bbd32c91a2494d12327a95e3e2652577b840e57a95afd8f925395de262949331150c4cc961ee7)
(br 97
(k 11 0x4dd171e2819354b62e8f0fe4792d4c529445f73f1ca7e8ee1ca994b8eb3f8eba1a361cc4c91d3a92d1f1f12e2651e5388f8cefb262f524a98c0ceb0f1e227532223314b525708ea39456bc652ef)
(k 12 0x759fc976a86750c92c6dc20a6eb3eca725c77648774cc7c38636a19f73f0d5384751e299298759fcce35c52cec45b8636ef10f3f62e7094a26cea23e7795d323f50f3bc40932773391721e9ba184da648d11a9d0be09f1f9393624464cecb93143951b1d259d51ee7)))))

set_option maxHeartbeats 0 in
lemma subtree133 : ClosedState 218 (0x200000000000020000000200000400a000000001000000000000000, 0x81020408003040820202080000000000000000) :=
(br 77
(br 119
(k 8 0x1371bf3188cb4479117093229c8797644bc69b19182508a588898c464670ca41d53239652285c325)
(br 155
(k 9 0x9f93e46c52c459ee52328d942102c146c53c95ea1cacf88c3c9689f8e8a7949294762214b1167bc492a363d488bc51f03)
(br 125
(k 9 0x78a93174c415b117fa7e3c62f2d0c114a6095af17f8e53c472bfe7e3f498aab1187ca44461f25)
(k 14 0x789fa4c61e5f21e4f12d569e27e9ac509312035796b7c969674d5498e86785297dcb2d8089f2d496c8e625dcb3c7456b3c998c8e50fd396de2aaad3f480b96ef491be7296f55d5b351928e9cb3f27ea71928e8f172d9e52ff27e6f88ea023c633350fda49eb311e28c878ab5ea80ca5ff5b072c065a2aedf43cff3d6524cc7fcb6321f2df1c30f928df206969faff1ea7cc3e62d7))))
(br 83
(br 53
(k 11 0xe51fef124e11a4893e8f09f9ba4e94ab5e22349f2144693e8f72c448f9de3451172c941eb1d709294a9224a4d223e7fc75291df253a8819a31d1ca9ac4481c945ec653ec1080c5e6a444529c31f988fb4c54315acf3fd1f94a4afd)
(br 57
(k 9 0x17af11de8f91fab90123af11295e9298fb9686c127e81973938fb4dc2454a9ad0de223c8ea3e1dea594d0dcb111c22071f3bd824a477c45cb250998f8ce32444529348eaf109e29a651e15b294943864a94c7e86fd)
(k 11 0x9ba6a988e58cb047da6f111f681c9492bf44c9822b456a65e2524f11e29f15a997e9fc1f68d789327ea36771372223fd0e7e3b460a8aeb2229484cc452980b949887794bf63e4653135c949d693929729fb1f0eb3f4f13fd0dfe4d53111150de287ca472c95de53)))
(br 71
(br 53
(k 13 0x45c7a9f27e9e3291038bc040dcdacf1fa475194c52978a347ea327c8e5888f99492745e0250e6669131263037c9271be2acb50380898be436ca5fa17a7abed03789d43a8c944488ae4d24c4f9465115ba742b50134896be40e45549d5b012071d1be6095af13f4475e2b73aa84818d71e281cdc3e40447e22fd17a88bc5f69f)
(br 41
(k 10 0x7ca847d9de709e222e5eab4fe812528092d509e245c1eb3580a22709b53a691f24b6027e8f54c5e2214f54e87aa026d25a809f71d0b949e6e2ddf6f1509d4809f27e9e25b96a1a47c9e27ea84ea1c27ca028cc7c0d2e5569195ac453a99)
(br 57
(k 9 0x1e2bb2244c9e2751f280856c7dfa15aef78d6c3d488bbd017291f224809d5d615acf7e83aa84468eaad78d0c678ad3a9011d5251e31d2e878b55253f66a648fd27e9bbc622fb)
(k 11 0x4dc92a52ef087be4e59b8fd0eaf98f92977a642b66ef111f525f247dfa778ad0bd1d55b3778d6c689ea495ca1dc4e994568ca997e83ba845da7c3fab5e2fb1f27a8b714256b5511788fd12dae07f5697e861d440a843aa65de8b))))
(br 125
(k 8 0x2b415b294c5fa11156a65e2b708e2f8284be67258751fa3f52d88b44e63051123e88bf49391178adcd69f16e50ce621f112dc3fbf4a697)
(k 12 0xf93f440d827e92d5ba7c1f2b75293214c5d9faa14b9dc5681ca7e97e870f262ff25298880a849996b7d1621e6f92c730fd508df52932534b901474a184b16c6b6fcc47e9f23e55b2506b6fc653ed712d3c55a3c426475568fc266223b8d6b72624653196b7d16ef)))))

set_option maxHeartbeats 0 in
lemma subtree134 : ClosedState 218 (0x2000000000000200000002000004008000000001000000000000000, 0x81020408003042820202080000000000000000) :=
(br 105
(br 79
(k 10 0x1ae7da3c1c28ea3e7d9d51e1d5ae3848ba6e67539cc445c2222e18f88fa22ff15a44c9df63f456c95ae7b)
(br 91
(k 8 0x8ca4a3c475b96221d7118ec1c5c85cbc63a9391d23b277fbec3c572939317f8224ed78a943c4e57dae4f63c488a3294b94e71f)
(k 11 0x838e6e10e73f03ee3e4cdff072b91f3fce69723c3f82f542529014655a4cc1dfe8b088bec9aa67077f856bb4839fafb8f878af47a9225e9c222278af68f1f479ec0ad264b588c7c5c9275a9ac264755a9f6734790717270bf4489353a94b1113583a23272529888f88927839cd4e222a73ec22ef19aa664751193c1d16cf)))
(br 129
(k 12 0xd715aef27c385de1e2bd1fae18f91d14aad7f91f4fa9c8f0998f8ef1fe8fd0c132ad7f9ed4e119a1c7d3e354e727d1e7311738492a65370c98d9324b62292bbdce099928e147cdc9292547b9cdf1924b6aa1d4b7aeeb3a663a29cb56bbfc98a6e26676c7686132ed39e4b0f11b9891b868e13563221ea72b62235d0f92bbcf623a8c925ab87587a2f4323225ab53b6223b4f992cdd3e9b)
(br 57
(br 117
(k 12 0xff0ad2f88e4ce0e1d5de7b0ad83a3e77a5c4295a1de8fc457a111a1bfd1f1caef4c8495115ebbc44532ff3da9c222ad6a99250d1f73a3c3251d44519434e512e4cc1dfe22f3f47898c448cccc266232577adc0ea53bfc34488a64ea4794f3fa184b525445a24455a8cd0e3e3b5ae1d496bb60e9f)
(br 93
(k 10 0x1f677c447d9ce4f91e3dc94b7119495315a9194752516f31a88f946456c045bcc68b4319e3bd6e47c9f9284f94af93260e1370727eef47e22e50b723e8623f117d87d94f11136b77793b0a567bd60ef1)
(br 77
(k 11 0x4ce22ff1113aa7c26622e71074455acf1de08ed0e67114a5feb7075265ce5b8b79f8a72626b9c2754f8266232d0f653ca53126283c8d9e4a498a0f237fbf47d8ad8394e7788cc1c3abbd6e2a43aae488a3ab767883a226b222a708ecde2248e0e754fbc45099e48c39cf72914a91cc5fa4d4fd13e67ab43d8754fad6221db113d49f39e4a1e3311e27e93388cdc92bbd6f0f)
(k 10 0x1fa92c3cff3bc77a1e3c44c95b2d18256ca5fe29d9e43c6bbf53f4319e5e9324f99243e228f0a50ea997f93e4459f07))))
(br 145
(k 12 0x7fa9c444649ca1ca9956a3e3e17a88a9cb77794c6baec8b0b5344ed29dfe4461e262b7c3dce6b8e7222739ed1b21a2766292addde3fccf83835d077f883a4b2d26311779ec3f9fe9fa1e4452577b9c9fa1e39c98c45de83adca69b)
(br 153
(k 13 0x41c396528c9eaef11e6b9277d8eb25c6ba4edf838e11e2b735ddebb04c5ea88a4aa196efb35e1e778c7aef432dd077fa2c37c2e65a989c251deaef15abb94e7d9de83bfc19252bee225be870f3d8ff286df0eaf113187872c1dff111be23a88a4afb879077fa856e9b)
(k 12 0x1ae759fc779f637d0f3bdae63dfe8b08ec05298b9c2528ad2d4a53a87e9ca8f1d62b4bf3f2630f3fd321d67f25d76e708f7582b65aff458f11d73f12d8eb7c928f93c6630f23a1ca991e275968e53c652ff4dadc4760e739d63f4e56b8f135c949113964aeb778a4a322d525888c972bae3e2dc265e28b16a9a875384993ecbe2d4fd395ae9b2228fa9dfe49492aec7f96e73a6e1e7b))))))

set_option maxHeartbeats 0 in
lemma subtree135 : ClosedState 218 (0x2000000000000200000102000004008000000000000000000000000, 0x81020408003040800200081000000000000000) :=
(br 119
(k 11 0x4c45bbac39556459153c491263114dc8c1ed82176f1396222eeae478ad324e52ee0e73070a75362b4915594a47c0c6091626c8b6f8e530494a742b88e3b8d68b5b8bd0c29947b0c3c5aa23d2960887b04e51db2d3c622384ed1927297687a6c53a8276cee36b3)
(br 131
(k 9 0x11d3845591e9fa3e47c8fa7ce62dda622e8f27c86956df2771f49bac78849cec4049f49cd5a24b67eff)
(br 143
(k 12 0x25aed1aa608c3879535763611d61a3e06f51520c24fa4c4fa3582306ae11ec3276936f860a368654622eb0c3a294a46d11305eae50c13ac94bfeae16a4c9bf515762258c3d956eb11d49bfe86f1)
(k 12 0x5b8f13ae233f43c7fa7e126ff8d9be236938793f13f7ab3d0f59d6c9f8f16789fbae9a27ccfab8e53c503888cf8dcdc23abd445e230c3c62eb31868f7a83b47291af14c5269b1dac36f8f51664dc3e0623a96853a7c8f889eb3f7588b2a440e629ab4430cdf2f91d5c6cf3f1453c6026495b292064750f4990367856bc51a544f188a9dff43))))

set_option maxHeartbeats 0 in
lemma subtree136 : ClosedState 218 (0x2000000000000200010002000004008000000000000000000000000, 0x81120408003040800200081000000000000000) :=
(br 119
(k 9 0x68a232d3051b43c889ae384acb0e1e3d55b150f56887aab2d106152a6622514aca8ac360b94ab9558882adeae508b7aab686f1)
(br 143
(k 13 0x11b14a26586fd1fe759ca61c442eceb3fdfa2ece588bc41fe729ed4e3ac75bc576202fd22247686f155855bf51b2dda60e57ea22eb35c444fd5a8fd46d4eff498eb3ec88b945b8e553b0586890eb406ba96824d6f1d7287fd5c7fd0de2d114d445f6395fe30c80a95fa14355bfde2ad236325ca32468b565a3268a4b4e58e8599276b28afd1cb43445e2f5)
(br 127
(k 14 0x3f47ac6c8095a5ac4cdbc4ca6777728e522c3c63a64a02454fd869ca990c9404c172b0cbe324304ad78c74649e2324c186b96ce444ad434e51e27295b3f1cb6753d0c39582126e17eb5c3c496b0c2f5364552d61b049f9ca78ab68650c9b15a878ad789cc87b0e22fb)
(br 135
(k 7 0x2b66bc04788b324dfb37050a95faa68732cca5888fd12e3987347c4586fb)
(br 159
(k 9 0xc36a96ef511d498f56989b14aad5991539587371017ea375b1fa222f13f4e55294d445ea534fd44586fb0e17e898a6de21864d966cf7a89b17af51cac37d87f23cbd29dd743)
(k 10 0x931ecb375cdc39d368b91761bec7eb5c16af54996e45488b95863d49ba86eb73849b5c3f586fb8ba3c20264c9dea0e556a37013d6b61fa789ca26c8aacdeb17a18fd11661d0df639472c4472bf4395017a91d70b4c7295ab322a1eb1172b0e6ecf))))))

set_option maxHeartbeats 0 in
lemma subtree137 : ClosedState 218 (0x2000000000000200000002000004008000000000000000000000000, 0x91120408003040800200081000000000000000) :=
(br 136
(br 76
(br 97
(k 8 0x474a77fd0d370ad7e96d2951d72c7c43d8247dca969374c62aef1fa4dd3f8a87f2265afb)
(br 77
(k 9 0x8d8789caa596bfc4b61a59bac919378db84a188abb4f19b8e522aad8383ff07153c52d7dc74629011fec50ef4de36615a83089275093010a691b15fa27e77e4c9b9de9fe0e2a1f677c54c54058331)
(k 12 0x1df0322c568ef47d07559cc8fa0e9323a59926474ad4583ed170f404ad7e8ef20e779ccb324dcaa50ef1e3075588f47d074994758566e10c13954e4787794d564fc0a6ff558574fc1c4b68698bbca1c7c73a3ce647d2650cef47d66eb)))
(br 100
(k 11 0x156913844fd363992624e762cca7708fb5053324e99d75353ab049ba0e344df1124eb0ddf2d09fbd68614e61bd66e3d4eb24e0e2669b3fc11e8b11ec19988eaf686732ccc37dc548f83a9132d77891aac91a6c7324e0e2670711f434dc61c7deae5)
(br 68
(k 13 0x4b499a5aff16a619234b515475a33f2468ec3c475d6879fea711d33d034d90361cdc7298a3fe8691855bfc78b3ce63fd27072463fceb30e5aef24614a5ea9cbb1fa50de2ab398528e53054f3b499511de35b04e561c7c2942f61e9b8e84557b497f8f521f1d0cf789faa5399154b586fb)
(br 164
(k 13 0x8788f7a8f59b8eb838bb30df71526e7da3efd266478cf30e6e33c49bfe0e8fb943ed078a8eb4dd1f3edfa3acff41dcaa10ab30dca8aa448e93e43eba29cb57eb8449ec649d239f893b3d0f3fd164cc50e668fbfdcaf121e938c39b8bd1fe48bc55a30c87a7e93acc8ebedea4cd2314a4f9c2678e5559cc99a4e0e59)
(k 8 0xeb3d56a16737117077289fd0cfb41e2aa110772a2a911434de3a3ec509570719e76cde5af1)))))
(br 120
(br 76
(k 11 0x12724f0113e72c343bdd641dfe41dc31520e2ce4e27c47d4334cfead405d62ab0750c559271f7fcb4869f655c67d866e0a0b46ae6fe25591fe5455952ab63e22cfb39472a045ea06ada1c744b449c7ed624dbe1373b40c3acb4ac9c31f7e896a071d2b29ac3e8731)
(br 68
(k 11 0x3d445d3b7da4e86a94488fb1d71f5d852a2cab56b5441e2a24441e4e9da965aed2025d93e3d4ff7e8911f6bb6a9833526e7d8ab24e3e33e871d1828389f3f4c186a3ae1)
(k 13 0x87b84910817592270c1cf50d53b5027a8ed47ca77f922ad10f988cf8e93147d4326c936f89dbb60e295fa23f3119e3ac743acb5aa4c52d0bd7fa4e9a8e527e1a17a753b65a1ff3580c1c2acbb96a02d5141529aa9a9c2fda49a45b898b15aa20e56c551a21ec54054a24c8f8ff83aac24e0f3b76849c3c60c75c2a9)))
(br 128
(br 150
(k 10 0x23a5ec6c6797a76c1c4d51d68ab4c117a768bd296362d51f569fa60a242d63a26cad988852953120e42c76a2515311f673c75829919e2adda37c6fb3d4a16639936cf3b449bfd32a923635c559761dd2661c7dbe48c7324e0e37c59c9d82c9)
(br 152
(k 10 0xd50ea3257a21e81a6d32c12069389330e3edf0d224c33a955218327156599266998256c7d32fd1da5cdfe2b63e4fca9bfdeb1b)
(k 11 0x1fb4528b1b4ccacc8c7ea36a2c9c7eab2a294933dea50d073f6465649d17ac137c7390f33e927abf4509ea5e9a70793cd434c93839be22483a369919e529261fe9fc6ca1a3edf5591b4caa6a2103a1ab475c1c24d0333916df46e8a11275292bd1f624e2ec91f673a65831d)))
(br 112
(k 9 0x15260c9c879931b08da182ad93318d8acccca99a634e7f2783c543fc8fa2aef608ed11659936ef8d91f46d151a6999db2783c341eb51548f550c479db378d91f19247d1213330a4d52f5608d324ced1a64fd26eb83c749b88fa4ed727e1a14a5abd45596a6912622cea4553668a6455926132529269b87aa662fd)
(br 104
(k 12 0x1ea8d8c393d2447d86224c919f497acb48d8ff156eb3d493838fb9a8f50ab7a9270776927a0c5476a2a4b6b63955b8f87fa3ee5a190750d1b304b519e47ddb2d26e33e8654cd31fe9383830d83437dc541cc679ff6124e0e41d378d90746d3214e49a6582e5a4c7425ad53051b7a8369d446aa429c7f4f95a49d231831f3aa65fa474ed15aa93249aa3643d1da1a662b31)
(k 11 0x50d0711241d1f4eddb1d20641e5a40d825151d1df3b8d93b3ec60bfc7fc1dcb0d236a1893a76fb27ef53fe0f150354c32ddeb1d3a8f55e91d24c49a355227d0d4544f8ef8aa3b6122a7ea6d3258437d3a608ed8dc3439a868dbd46095a8dc559331))))))

set_option maxHeartbeats 0 in
lemma subtree138 : ClosedState 218 (0x2000000000010000000012000004008000004000000000000000000, 0x200081020408003040800200000000000000000000) :=
(br 132
(br 143
(k 12 0x2564ed7678a7e5d57b93adf5521e91d74a1aaeb2aaa4eebb2902ce7e9dd74f12edea2f6b7cfeab4115a599da5b8933c4568b3739cd272a21cd12c34c957544619d73f1e32755c74779571db27a48b9a1f3bae89392e6f977855567f4d)
(k 11 0x18691d1d3b0c38a88f37d1591cfc4fd337dd2443e66918456aeef29a3ee2b3f94d0c9f89daad570ed71a0661d1c55a4661cfdbe4ec7d852d5d7b0f70355d1ca19be10e935b9f64bcfdde2dce11aeed4a477a772d87cacaa955918ef4fe5a132ed2ae3a2ab291da77cb4a69571d4b894d5476c743153f2d78830d3eed0a12ce1ee30e32ceaae793832d3e47cb60737))
(br 138
(k 16 0x7a8d2b5244619c630e0e13a870fb3be567aa0eab23acf07a9f73b95933a194383da45a99ef125630dc683a44d20fb9f93f95bd4d70efa18fb9fb0e52a109b21d6e4c52b50d8627e99a86c394b044fe56878a1a9d12e1155256e74fc77a1e9f983314d90775851e6222cc121eaacfe86ef41cfb61860cc5c299)
(br 150
(k 11 0x17729348c3295136919e76a3a7586933d8679055c1dd60f2df344b50bb4ea52c37791d35c9ba56c37da84439aa23a9b5b84fe32874a586c105684edf6b7529e4ea1226949d8a41d373ee520df9d9e5daf10c53b47d8fb6f9e239cef81c753643c9da4ee51da22cea498fef10cb5b966499e54a26e7314aab2cdae35c49a46ef41dd63bcfb24c839f69bd449fa6f291de7da258699)
(br 126
(k 14 0x93274499673f1c24cd4435eae3d67f3715d1869737e7f3105a95653bacdf8f8eba19f69b93fa090f98c8c86860b5c68b2e6230c5553268cc54d8f9551a34d9bc9c708ad78853b54b73849fa86c360887db438e4f4d26243d238fd753329)
(br 120
(k 13 0xc53b49d8932cce13acf59fc7c37e7e708599c33f628f5386a32b1c3232ba7accc86941aac9c2949b4c8679e452a66a21e49976c745a8cf99927aaabb29)
(br 114
(k 11 0x91bac50c932ce5694bd4689be91a6f1d1234dd2977b0c4ecd7099ae9bec3958a1b0e4626e9fb0e528ec3c35c37d874d8088791ec311e50b3deb3302ddc66bd2461caebaaaa0f27)
(k 15 0x40d2723eeb0f244b84f509d4a542224ed4c90313b27ccf7a9ae265861323d9af2b50dc30f1c3273c855bb48cb852250c4adbf3312b4cd3b4dcf3030d19890395a6f27b486bcaca1a3eeb1d7271da225ea8ec3ea2b5286739439187db7e6608961becbabbc2269a1ec791d52ef51323ac761e938a72d4c347606c1)))))))

set_option maxHeartbeats 0 in
lemma subtree139 : ClosedState 218 (0x2000000000010000000002040004008000004000000000000000000, 0x200081030408003040800200000000000000000000) :=
(br 112
(k 10 0x87a5ca943480a1f231524068a4de8241e2b2719e32e1e30c5a933514fc4c952d18f879182751529d344cb93826c9387aa62b312765755749e6e55d278f8a52d602137314dc539871f16a24ce354d261f29)
(br 148
(k 11 0x264575278fa046a9095293f43c9bd5cae8f284c7c84b9c61a3e73c9c47dd6854cc044d932117ab9e54a5a91714b1f5d89da961e2955af113741d268f90f6a8993950f2b5ce47d86c1)
(br 132
(k 8 0x60912fb18268cdc8094a545014c854932c117655b465b1f26e0a9609a31f968aecdcdf044a6e9973cfe83231a23ec4ec71b9d33552027396faacde8327)
(br 128
(k 11 0x12752a2491a4e9905998679264a58b81e59ea73acd70f23ed0337d32c38f819e3a9e5871f0f24e8d560c0ce793cd4294f249d8210f4db9c4598256c9c58e6abaaba3c50337d5d28f75a8a9a0dfa8b0ca556c7d3331)
(k 11 0xd514e4da6421ecf5292d15b314c85da958a048e5a98add4a790ad9893643456cc54a993a8998abc42dd1247d0f6a887bd52724e8fb0e6a30c30e3e93a34d50c38f9231871f3aa6662d1)))))

set_option maxHeartbeats 0 in
lemma subtree140 : ClosedState 218 (0x2000000000010000000002000004008000004000000000000000000, 0x200081030448003040800200000000000000000000) :=
(br 131
(br 138
(k 9 0x2ad3b0c350a76fb2669fbd476932f1042beea2508ad788c360ca43250a26447ced2661c64306669392e6992719277ca44f91a93cfd5635c4eeaa67ccc6bc9c5592669cad52e1)
(br 150
(k 10 0xf5182768bb2a5ead113330cd12a5eb2918637cbb758a93449176c642953207956b54a514a75a64ea0ab938939da958a12ed51ea52ab6522ecab14b3b49ddaf1)
(k 11 0x7a943698e9199988ea1b290a94cd2719a88c11832938494a3f01a2bac8e8a4a773f4ce32e505dc7d2b0a91e54a70933458693513e27cab2b67eed2761773b3b926a5386323d4e1276ef1ea5db3c7096e9acfc558a72adc252a020fb3cb55762dca556d1652f10c18ea1a132c11c24c84ca85c745396022ac7689f3954a4cc342654a56ca5e327)))
(br 111
(br 140
(k 12 0x13f33c40ce3678e555855a1e9332c76cb4e71cf034dc74a68e347c7732d039584fd36a927ebb2b65a91c24a2a9a91a6648ce79f839ab4bb3267622b3b1c73f4cc81d0c56876ab5e2549831f46bac498ef3b65a818569de3ec3)
(br 128
(k 9 0x6bcc53527e3ee671d2126191d738c3aba072b09930c5d95661cace350899bedcf271d619ebb24e84aace62a284aae061dd261dd871f)
(br 132
(k 10 0xe39393f91bec11e3bc8e7e49cfb2da2b6af3f968ad1c656a344fe9afb0bb9d8adaba9a77a28fb1867716e61b8c659761cd5661ab6831f0c59da5a27471adcab142c37794545439945439571f28aa3a7f2d2cebf9c73b7d91d1e32d11f32d5649d3f9dd05da3b4c32ae072b)
(k 9 0xd1277151ca969568b9330d21a19e9b15a4dbec1f69b4cb062b31056c7c49d4b2b9684fd4551d4b2786899136d524e4984c9d4ad96a943c89b2b532ed988a1a57570ed13e67a6e572d32c33cb73a8b724cab76c7e3af1))))
(br 106
(br 132
(k 11 0x49caea3a918c340ccb2ce4f371294edce475239b8ed39d03404fb93a3ca18a99b84ea4eb37387ad0d4d0c3b5cb5f73f07dcae8a9f8cb9b8fba6919476870f17b2dc569d49996887a4cc31ceb39f8c39b9454fc569668712da392da4a7e7526e9fa524fe3a20256bc68b51186b7ab90325240e8a8da18689d49fd453b2328d07521d22709dc3455260912f53b46898221cab48bee9b1f)
(br 120
(k 14 0x16649c7ca1c3d2711f16655c9e03352664cd8a809db1915a4cd8a47c2ad2327768ab132ad3acb43b5438f9579f8a526c1672d9fa3e878b256bb481a3f014c81e5a24cc059e096ab4e6791a455a449fa6ceb1d12d9b856b4c24deb2b9f8ad938ad29d2b8f8ef23a56cdc7a95a2b53249ceb475a31f15d9fa672bab8abbbd1f23a5d95a7dcfe8729)
(k 11 0x10f43529252869318e8a6bd49fbad038c92908fc0d279ac0475a07194ed442a4e18c90349c93a3a9180d142a61e2529740d27809031870f8c92740e3ac11da0e6756090343ced688f53ac60bbcc3206d10d154bb6332d)))
(br 101
(k 11 0x14748d291da70c9c849e245dea3c4d17691523b097390928f151e32770a3c8491540cf1a39194b44bc2470bc5039b92d4547ac25038b8769f70911576b8470bc64e9f24e1235d1229749cb1bee12426062b499212ed2528cb85e31f1e2739c30f)
(br 96
(br 161
(k 12 0x56d151d54c248e9c2f12329aa3b0f21e77c543266a8aa3b0311f14594bbe12385e243cef8a91d456068d23a2669fbd4ef8a93f3bce794b948e9298493f8a887a6d6e73894c250f45586fb)
(br 166
(k 11 0x8c90380a64262f540d093a884bed1280c7447e025251f2132d7d9df2923249e1223f019488fbecf58eadc849eae1)
(k 11 0x1334d51d14594a6a48e3b012763967e26b172023ad9248c977291b3f71c64819ce3944ed9270bd4f19fcac4ca5240d927091946929728649ce94c050993875ca475936b724ec339e3b371ca18729958b728284a66c938444a6461ca632ef11775a067096e465091d72925d03618873d51d1ae81b245163294b86a619256c247084ca2ec975987191d71d46864a3aeb3c64f1f)))
(br 86
(k 10 0x3ac40c24768ef84b4447e1301046cfd1f8c93146433cfba2c061e4047ac65ca4a48c8a994bd45d875b451b1f2522cc9b54976e7848465da8511e949294c67e3248d54bd62a4a43fa144251b1f1568fbb5e343)
(br 166
(k 8 0x1291531d1da75a1f194046888ea852e3ec8ea66ef47d763ac87a3aef5485251f68bee4f09)
(k 12 0x94bd5010858eccc4063a3bc54cfe5217654cfe32eb0ed8c8a98ec3c4c84ae7694a3ec923a3ee52a14b88f0a15063e8e93394bbcfb5d84a5de87cec4ad2977a1c94a468ebac87bed53091f6619314a5ea7582a5eb3f43e324fc26542ef84c544dd1d4cd9e1eb1d4a5de24694bac26eaf1d2522163af59f891a1c9b87843cfc4650f0f11d67d8e3ef1))))))))

set_option maxHeartbeats 0 in
lemma subtree141 : ClosedState 218 (0x2000000000000000010002000004008000004000000000000000000, 0x10200081020408003040800200000000000000000000) :=
(br 126
(br 97
(k 11 0x84945526025dc7d0f10f71a3d0714d5163e47ca2c9e024ad5152495cfc95d5cb7d0e2299131888839d54228ae32b5078fb049fa4e8fa1ee1)
(br 112
(k 9 0x4ece710ed32ac558cb91966ff2a2a6a8b1f11e157437fb5c4269a5253fae873acc53aae8b0116a539162d5370f)
(k 12 0x1cf0f35c5a8b5788d51a6405665dadcab50952f521e2775d49d324c47da832719e599c745808fb3d552141968ab2cce3a2c048fa46ad2ed0f78a94738ae91f50d5af1558ad32c95a1e72a6e4647cf52a2a28e732ebb2b5984cbc5a6ff0c12a5aa1373f3fc5492e598bb919a71f5b8b323e87a5c5696650d74a92edce354459664dadc1cd663950f4db9d3309)))
(br 120
(br 131
(k 10 0xa8a7ef53fc24cab8f8ab6794a30e937fd142adea28aab13f55cee937fc0411639aadea3fd360795ecb45ed154aad0295567324deabb)
(br 161
(k 9 0x12d404e54748e91d72b3c7a8e12ddc62ed1121c2dd769b67cfc529aa2af3b515ca5d91d3d44394b4556bbc545457287daf5112de7e2ac59b9501ab8a52ac88a9c95b2ec62933f1574507355d5c55d8d5aff)
(k 11 0x95acc9327ed30b79b8e18f856c7dfe28b0126c7fa3abd28a8eb85822ec9b2bab30b329dea33e5656b4c24d338ebbdab572ba99a4e27f5157438c9b5b8ef9dd56120b59bd55c254c2b5c649a6a9fa6751525ea25aab32c7aa1e56a56b315127f5d95a4dff11)))
(br 132
(br 119
(k 9 0x2648fc74a6b0422b550c3aad5e6e5767e2ab5d9dc444b9ae535ca12e8ab9455e7661c756e35d825d855ec31d5b4548c32f4e65dcb496d3460d155b43)
(k 12 0x24eb79fb8c2ceae38c8fa1b9c9ba221ccc3a18cb26f4d29aaaa67118794d2bb11142888bb73856cb4e737d0e7e4446190e58d275bd363efb0b732e6e4dc9b9cf334784dadc47c447db567e355118fbd4ab83eeab3b889014c416e4994e59a65ca8e8c334cb356c7e9a39ce502f55a73458569cd36fb182739f6a905e96f517dc5686ff))
(br 138
(k 10 0x4ccff1de2cccb7fd5c67a7e15acf4fdf6384d777860b2460c7468982e51a27d8fb9faaead7fd0c7f89fa86ef9889fa86ff709532c2abd0d3f16a50d3f7dd443ed93491264799e26c939fccdeb110ab24cd37f84acbb55b44a915699926c97a84d93b4fd3334d26a91267fad4649fe77aadc307)
(k 11 0x708b57a9870718357a2c047f82d60f01344a97acb41eb27688f53fd01176d10ff96a8aada191d49d962bb3b2769fbfcf514a7f9517ac9e2225aff49c8f92d7fc74809de50dff4560b941ff1904bb0d8301a6861becef385311c727099aeaa2938499675d9fbfe230f)))))

set_option maxHeartbeats 0 in
lemma subtree142 : ClosedState 218 (0x2000000000000000000102000004008000004000000000000000000, 0x10200091020408003040800200000000000000000000) :=
(br 131
(k 10 0x12ee30ff78cd4788e15045db7e77451265ec545968a3ae9a1fe30ce38edc4619c669d367e156eb3fe861fedf13ad114a4d8c949bb6772d09f5589933cbda28789caa59d915515c333)
(br 111
(br 153
(k 6 0xab30ceb1e29f8ed4b8ed87a6c2f52eef)
(br 157
(k 8 0x1bcff156f10ab789ff4306b1bd7377864bb447bc6869308ea6d6e43843adcde13f8eadced3252ee30de4b92d55856a6dcf03)
(k 11 0x535310c3a2cd45584da3eab39d2623b2d1571f6184769b2d71cfc7f90e15687bbd361de96aac98a6e061371d719354b587471ce28e9b8191d719474fcbb61caca28e740e3a3fc2f6caa6c25451c64d8bd499567289b67c765a39ca73ac5e9cf451ce39e8a96c766a1da932f5030a921c30a6536e733e6343)))
(br 136
(k 11 0x1430b59aa475d23aaeb9475ccc4edde50c274c12469b3f25dd72d29230e9a5356a729313fe5a4cd1d3fea212659cfd331674728e99a3c7f89d98d0ebb0f2769991d534b5b485949da1cc533ae91d3fea2166992d4a3a9a4eb445a9a3431868f96c0c50e1e4dea29690f998992baa8a9c87ccc4d926ed3c891d74c53b42cc91dd63b519f8e322cae9dab311d87a4d1ef1)
(br 161
(k 12 0x2dc80a1c56c0c9f1c612639c2456a3b034cd1ee70d5789cecf0bd7891d2128e9c25eb05c655c9aa9a55cb5d654478cd475d35ea3ac515518ec25cf3f09b5e89b7098639c61a628eb3d5a29c424e6b36ac3c8a9e26a861c3d820e784bb481a755a574ed12673c25151ceeb060d7551958cf8ec0c458cf0f69d569830f598f1276eb4fc49c3c56c0d4eff)
(br 106
(k 11 0x23aa8a8a4765b3733ca8878a072b4ee8a96bfc78a5a23b33a2bbca29e284a5b3f2664cea21db3527e479df337891d59612266a9bd4ff1a33b2cb091a2608893b5e31d968c32a64aecb09a2d5ca29373460630ced87875b465a4051d3fd0f13b4b4f559cfc499662ce063b4b74b8eb3b5525dc7e134d)
(k 13 0x7faa44dc8ecfd52eb1a21d723ae92e5d891a6e8fc04bb126991671d54c2451422ac984d05351ce61c753250473c74599159f91547b26761367d22c81a9c459373330cb2c24ff1e31d5e89fa2a99b252b1cf1d70824e3e779a21dec347c0c468a2c051d4c9c2eb14747501478ef2745ec067f09020487264c24e926c347c3e9ac1))))))

set_option maxHeartbeats 0 in
lemma subtree143 : ClosedState 218 (0x2000000000000000000003000004008000004000000000000000000, 0x10200091120408003040800200000000000000000000) :=
(br 166
(br 142
(k 13 0x1a240c9788cb45552d4ba1e3ae471f0d5304b715a52d0cd1286df0c368aee5a1c6df9d85bd245b986d193bec30cb7b78d1939d60c326d12b777cdc8fa864b9c61671f7d859952ff47c5d96671cfe4623cb327cb716e972a66f01)
(br 147
(k 12 0x16e76cb50f0e3aa8aad05a687c7c09d1d4d15bb8dfa354b77a9da3b533371a230c6faf472aaa56976b7a0bec4dd0f354b77a8ad265db31)
(br 145
(k 10 0x11111ead056c0d1f013949f1f69687dcb68635ccb98bfc40480d455da0847ab55119763988719cd032a65a525771f2630f11f16f497188b26cbb2925dd0df73f)
(k 11 0x809834317a76d2480aba6f95299186a194725d0f989039bc44ad8a92f4ed969459d95d4fc40ee687cc42f459b54e6819523ed534bcb4ae4ed3f43c9fd049fabb371c67d9db2da484f9cd03202a90b772a9280d747293e504aec455b3b0ee3ed1256cb443ce65a8d32cced56cc5331f))))
(br 142
(br 157
(k 10 0x47c8fa091f0b74bbbcfbaa9373ee931155c16e9771a06554938f81827b5bb8df6df1ce515416f816e62a5e23610ad39eeb4116e56d15df43)
(br 112
(k 8 0x23eb31494dad49ba867b0c32ce6e8f23ecb1d673a3e95b044ad661d67b24d52d5)
(br 94
(k 10 0xf6504e6ad0e661a92fb1aa11eada1c0412699282c10fba0c45120e63ed874112339986a4cb54556c7c614ada08c111575ab6922e343a28e712661bbec3371764d9260b7a8bfd1f37df72b)
(br 76
(k 12 0x12b47d3f1fe9f9ce7dd0d370fb35d164992b599c6454a940cdf4dd1c29ce62dd261e4671fe719cd662dd3681047c0ca93d873b8cd74587b23c349966f598fb40480b244594eff27ce61f72b2c33752536ad0b0cb6860e64dc442ceae96d866eef26e47937ab839c4439a8493a18fb93a0643dbec3)
(k 9 0xef9ba6d6ed114e59b544fd6639e8245692c114968834b44da26f1f39d494b4f230d82ad1766194a65a22294c35683fe7ec3608ad2cdab83)))))
(br 136
(br 150
(k 11 0xb330d3b246599873f0993edfe3fe7637e8e1234d96661bec61b7e7f2b0df76830d2e91d1dae4ed9643c73cfd6626d474eddf311fa24d3e479ce39caebedfe39cfb9f95d878a514a8916e43d4ae334430c8b4493a8aab5df432d2ab84fcec99d4ec25ed6b60cb78ad78dc43156681986990abb8d3e77ceeab37)
(br 152
(k 10 0x18b6326f15073c5693752e6a1a6693a7f6528243e865056543e7e1ff2b9dd744de06398a74989b598ad2848ab450e196618cb569234ddbc8fa7e91bac95a4d321d6b322a9340e7755)
(k 12 0x37d4313e2b4f547cdc3ee473f26e7d93743d3f9182ddc659bd64e2ab372bb3b8fd2438cb3061e16ab37938fb23caa9f69f1f73f91861b7c1335158eaaae9f6ff1fe6fcfe560ad2464badd0e14ab725e4e16e52d7676e3076bc497438e739a7693acc4787f9f644d55325eb0c9f95d9da6e73a4e3f41)))
(br 160
(k 13 0xa2cdc5696564c7c39c8f12699a7c2df55b0c8e6e0e52ed0e3d56e8f0225ea7b69a7e4e4adfe38cad8fb2c3bd1e5d96f09f4db9c73bfe474304da770354d43988718e749a1c5d926739ccb992ec38f8c92f45bb8c38e5a8f97ac393b7c18b5d5d54a5555d4b4598549fc9f4db9d324acae9cf017085754254a9471966575554b586992ea3fccbaab864efd)
(br 152
(k 10 0x37c35d2b43dbe992c248e86c10c148e8622a992b5bf712ca8aa464fd432b4bd1438acec93a2a996fb24b2834deb65938c30cbb8bf439d663c4f53ad2661dae3e1fa992f646d509724cc349daa1ce65c8ec22b49595a9925aaec8e86ed)
(k 13 0x4dc9f8bd91d0c4c891d9499dc57b4913750de2b084cb7ca4bc56176854b7c26d52990972a4bba19474edbec913f5263ed50d5136c123eada4923b0af6e211f4acfbbaa769fb7c2f5826aa77575845bcbac3d61a98f130487976d57dd0ecb2d0a1af417afba1d965a3246f9febd0d517adf87d9450cfd32e1ee19593b5445edc495a7670bf496864af32db2d5e3f45))))))

set_option maxHeartbeats 0 in
lemma subtree144 : ClosedState 218 (0x2000000000000000000002000004018000004000000000000000000, 0x10200091121408003040800200000000000000000000) :=
(br 138
(k 11 0x5253340cff1ea9da3a708d74ecffa08ff0ed22dea3448f75ab47ab06634324e99a86869031362dcab75d0e62df09b4c94e6f94314eb37f9331673f16e4c5668f156d11a29f89347a9dea2acff27e99bd53b292246aa4ad43a8c75f7111362a4bb15588933a489dc74ff3d682ab398709d73b49dc62ad2707)
(br 136
(k 15 0x3ad273844063a49e6a10fa3cc493cd6ea133709233ed754cc746f8f593cd6a24cc91c9ebac123e5463a91a1e998c32cc55966f5276eb93b94276b32b4ea5e99e395563ac59bfd0a3ad2e2cce39383fdca759cc851d659c9c559661e537034c84f936792dcab688ef2069314a890ef4493aab61827dd671926bd0c37791d71adc838892629d77aadbf2d)
(k 12 0x83a4f4121ea1cc46f9824c455c9c6faa46f9d63d4bd93b066a50cdf47c609bf27a28619d6ad2069387d5e932c141c7f9ae3acc38f8e393b7e5b0110fa1a0e40c936f824dbf01a2881952ad23e98b550726222cc324ccf2ae02df96849cfba8af424ef541ea2e11c67d9274ccfb5ec05821826f8ab83d45cb1d145274a489b98b06061bf45938988ffa0b7e5a37d07277332767fcb5cb0d)))

set_option maxHeartbeats 0 in
lemma subtree145 : ClosedState 218 (0x2000000000000000000002000004008001004000000000000000000, 0x10200091121408003050800200000000000000000000) :=
(br 112
(k 9 0x998fda0c8c80c9c3f6832b24e5361e4ae1a2466b89b87a75fa23eab2ce03312d24ad2730507a89231af27a08a1b046ba1ea3bf6631512327e87a4ea240d2747d0f65849c560e2347b1ce87a4d831d)
(br 128
(k 9 0x16e6fa1c839beab19e41c81926df55c7496a9a1c67b2ac936f8cf83893d05faa51d616649cb5fe4b475c7e8a16655cd541938df4d54d98883aacb30ee83a4e3a99)
(k 11 0xf54b48390f4cc541db4996883aac9919e60a7f498a841cdfa0aac7da66a31d1232452b49e1a3d5271225d9274ee82a5264245fe93bb65a264ed8a8b71da6fa4c4db3c5999624dbe19daaab19629d665586fbb4cf4d90f23e7749a663af12823f5154c887b4495c34344e626e46fd12b26d8af16a86fbc4fd5284cc542cc9326d3233c5593649996998abc44689b4cb063b31)))

set_option maxHeartbeats 0 in
lemma subtree146 : ClosedState 218 (0x2000000000000000000002000004008000004000000000000000000, 0x10200091121408003050801200000000000000000000) :=
(br 164
(br 112
(k 9 0x60d7487bc42070da8a8a445077893743dfb1f18227427d96f113ec18683d9074cad4c121eaabc62235d0143c6ba03417ec9ca8969608d541d6b3068b1d)
(br 120
(k 11 0x22aff20e7ea94689fa608fd67cd4939fe3fc5395a80b06ae51d0f2b52d0ad7fc8e8648d2726691c045064e5557199c560ebd04fbfd96263155691f49c5595aff25aa583bb4167358095a4d42ada32d8f8bb51c80cd53191b543ae3e9185997a5594b4116e4f99e55a1f330e352bb64f11)
(br 104
(k 10 0x4c6bb111fb1f1827e8fd988c347c55c1c72b2ce388c9c9393526b2724ea580848a945db55ea49cbb76cb443d0349ea229a678cb55c9c809f63ed5667aec65a870396c740ab99bd424dce75cc6221f6ff9a92709f4fd0f5dbd4a1cc5da2dc9fcec50d237fa7eab16e56b3c41e5a9f8fba89ca1f69b60a663b15)
(br 128
(k 12 0x1865dbf430d5b4d1d64b5fe43caea5aad98c8c3f491a5aeb3fd455694583c7c4fd1f96a8a47e071d23a5e89d305aa1ec8f2dc8b1caab16e47b0c7aacc8799ee388838d327dcd429533417e860933353b53315a5b97a142e53f5564b4fd4cd060f27)
(k 9 0x55986fd3ec75a4ee31ca22cfb8ac1c23d1f7582ce4eff728a54c426ee543d4b277e8ff11672a7f1d1169fcc62a9910f8f8eb9187daf443b0d2249d031f7158e90f17a9dc55331c65b9ab277a91115ae71362355afd1159d90e23ac32dcea49daa49d155ebd662c1)))))
(br 76
(br 152
(br 180
(k 8 0x474ed0b768c548a89bd863aa1bc487915a3a864d8e19585bc55a2fd182779d6136c57e8207554dad5da3bc3b4ef4d9d72d0e743d3677a2e2b11)
(br 196
(k 12 0x476075110160c9c2d5be3150160cb4256569372db5876cb5965cc30aac936f8a999e26ccb1d55b2da1bc4818a6c0ce74b64648c16655bc455b7ea3351a34d175556a2e18f95593bf44d95a3f481d0ccb689c227d2b4758315)
(k 14 0x1154b44b4df3c4fda3dd443c80c0d8296837d4f1f7ed34a8dac96a223c61e8ad0c29cb378983612221bf015a85396f1f23f4743cd77e9613f5e2771fa16a3ccb41d65afd0e78ea1f1588881bf58226f1d23b0f78a6c50d6a505fa0f32d3f515888d550c8aa5b413b44dc75e2ad2ba968ed0cb50e5abac75e223f3523e757e8658ffa1ab478aa31d43e2ad1)))
(br 128
(k 10 0x2952324651d4d4d63eeb01ce0e7d0f2505e2a596bfc2d4fd304a8de66a184851f4729faa5a0c9c505fae107ecd64e2acd31be931fa6fb0c529943f66aad8fd146fa8a1ae61b7c8507dd0dbe79969271f72d6094537ca2d0c6fa8615ab3ab8932cc5995b4396e25e31d)
(br 136
(k 11 0xd1778f21e2ef52cb455e2aa88455a23c8ad78bbe5b1d0a59d9c21caa53864e3c43be9aa3aae78cb63b371518e89ad464e07972a965b0d0295fa60cd478d064e23b3549ea31f13f21ed7386561d66927661889728f2a59692d1869f26ed725b0f9390721e769e3370f195a6e7dd1c9da7e24ce39bbbc83a6e7db0e3b69)
(k 11 0x93d44fd1431437da6cc18ec543063a48d2b20e65c9c8ed062ae123e394eb3849ac9e1a156a09da26d7a7d1d67fd14a3a1e95b862a23f4517a769f47691f3fd27a883ed1f56a247fa4e75a0a965a4347195b1f2ae6fcac4ad2dc495b431798fa1a21a9b38c936f870bbc96aae81bfe87411517f8e36fa8e8682acb324e5b43779451df2d9bd844ae7651cef19737b0860cdd2babda63af1))))
(br 180
(br 60
(k 11 0x2f51d1dad126226698b063ae11c2a68d53049b8df96d363b01061cfdfa819316f94d878779dabd17aeb17aa9cc427dd66b8b54894a76cee5a3949b8f54ac9b999016f90f7db04739ca6fa06b58e8eb1dacb16ee3107a6b0c5b90f67ace4f11)
(k 11 0x1c30d1be3d67e1c261d361f110d728683bae221d6bd1be7ea96032d20e788eb4ecf588883a233370c5470865cd5e227ef51e2a527e52a44d71869f14e52c3e220a56fd0603270936f96e33c938894a6a8bd1ed0732c78b55c23c44fe0e33e22b580826d6ee339d831d))
(k 11 0x1acdf2de3b153f48a91d9691d9b8e53f63e2dc49e3ef51274b53313e795e8ea9160c44354ed077d0e22a596a8a0ad96a3eff49c8fa4ea5a08df156cb0be4dadc4f956ad0ff568936f85ba6f2d54622a52a2a2b563af124e7e84fb04fd868fd2227ecdd438a9153c63ae1))))

set_option maxHeartbeats 0 in
lemma subtree147 : ClosedState 218 (0x2000000000000008000002000004008000000000000000000000000, 0x200081020408003040800204000000000000000000) :=
(br 161
(br 138
(k 10 0x2562ed0f4d91ecf262fd3b494bd42ae56569262630f554ad888c12630f252ad7abbc425427a856ca448cc45693645a6622fb)
(k 16 0x4ac91cd5314642b58670ca47695a465c31f09b5d95a5750d95aab110a12d59e444ad7dbd47a83ec9b2cd515a98278cad2388859b9e320b72b56a3555278982f598c3c30c3461e56ace3e446463d437cf161ab65298bf495a4623e3e25291a6c39976b3738aaa8b2b4a5de445231ea73ca5f709089569223d66239e6a465118f859aee5223cef1762b5de2ed368d15d80aaa5dc4646eb))
(br 111
(k 9 0x10948aac3ba4d231761f2ab48d5ac30ee918971dc3bbb5872b1562452625a6f044b9622ab6188ca3e13b1195b0e46ef1761ac895588f17677a98679cebb2ae46fb)
(br 126
(k 12 0x73a1f3124e91c04729278093187d6c809827090f498889ce9b918992d4d169878a944da64c112688b445c98268b944b59f0f19ead59cdc5592643c87a46ad61868a64a50a967c3c67ab5671f1722e54a568895587390aa50e69915a8b598ad265861e2a56985295a72accd316a395721331f56b0ed62cc45532c33382b51567accd311f56b0d1efb)
(br 136
(br 125
(k 11 0xc35441cd865dc7d314a4224912ed8617285265a72d1664b529619297abc45a94a4894d1e32d5555a0a63f912b5112a53153309109599a615a509337f6189934c4cacc4cca523a48bfab42ce1261a66aa2e459936991869198c54224e65d8d32ee5a2e51f788b32ee12284b90894cd5448cc62a8f)
(br 119
(k 10 0x24423cb35a8b323d230f25a948b70c55baae570915a2cd3228449a656e5050930d1ee52464de5a25b094ad8a2652b94bc4424879ca84a4c72a12b35ba5c0b750b0e561565aa84b926443d86c10ab61a466315)
(k 9 0x93c043b65b1910fae8ed8acc47a9e234c69986cf1dab73b8769a2e709978b3c455097a9dab759cac23dda166ed9688f26cb3878b31a6f51f2c372a121da4ca3cb31862450f39566cf78cdc5d8f53b56639e1216a55532b3788c311f2315755acdd71f)))
(br 106
(k 12 0xef23c1d4bb23de247c7723e12a9bec256f143d1577a4c56a1e95847bae3e3c51577896a52f113248c2450c55f6c31294b55a5d92987a1207f78ab48caec84a330f329371d71fab9010c54052967bc4aaa5a7a9f7099592b3b487bbc20612fb8aacc809e24048094d1e1eb2b43d01598488eaf14043aa3df6d3)
(k 12 0x91c0480c643ad662528c9670f405a61caf140647371194a5ea80cad1f2323965247c72a66121cb2978bbc8c8eb39475cb469bd66e3b6564dd238f92347d291eb190f161cadde404769cf2b1014ade27292948dd7370619acb346c7eaec1))))))

set_option maxHeartbeats 0 in
lemma subtree148 : ClosedState 218 (0x200000000000000000000a000004008000000000000000000000000, 0x208081020408003040800204000000000000000000) :=
(br 161
(br 138
(k 6 0x304245db190a19abc44c93a276d248c5c93325a8c445a9aa515821de99928b5284b92a662e1)
(br 146
(k 10 0x549823d50339dfb310356a2a9305ea76c6427499ae97f5744eaed03a8c44a8982548a9778a8aa5da126b52944d94abb2a5fae1176529267a854a64a5152e177911285f626cb32edcf09)
(br 152
(k 10 0x788f539c935adfc7a96a2d4913c4ea2d456a46038708f88a742a6ba4d565789fb630a9305ea7eda47ca06152608c1b3cadeb51)
(k 11 0x15315a4d9672b48cae95d1513b5e25456b4d1e36795a4711187514ed598a91be60a6c5469a2d4df2b6ba26c60ace8b6795852bc4b2d455d1c63e4f115af567d166f1914268a46344739be918c8fb35c4e92345809011867ab45fa16550b0c52986fd20276b55e240473c658335))))
(br 155
(br 146
(k 11 0x1f66bb4c7d9da2b4a139a06c307a9daa91da7a9529d6989d26d8633ced598709daa9498ed819b449909445f610939a249d24dde13b111c29376a0699)
(br 136
(k 10 0xa13990930cfb44adc0eaa1294e6b309330cb3368e54c859b3c931cae378a075111e81986718bbae6cf59c9c618b91ae47936b5186ad19e49accda112fb0b549bbc59bb4e540d332d)
(k 9 0x1013d4f114996bb45a9ea49b848ca0228531404c1a48c324de2b721240509449c240ce1789094b477a4c76884a62a97ab4ed6d512d818a5275a614a689361cd5acf59949264549ec42552e1718576ff5322f5b1c669dad26fd)))
(br 157
(k 10 0x40c98a3e9323e788499671f848a8982d70c149c7c76ace323e4779f654566f198d340eab37d8fb9884c982849a2b38fbf481847becd7698ed25298bbd2b1ae47c7d2614a5d9264a515679db7f1f68fd1d6711)
(br 163
(k 11 0x11f0e18fbf43bcfba49f23063270d348cc441fb497d8b9b0ce32ce3f270fb88888bec52bbd6e222fb3bdaa1c659b45da38c8a952ef70c9437d26618f959861aedf611561a746a96e6fa4a937788f37c7e8a992b85c731)
(br 173
(k 10 0x1013f460952f515a47d6af91da4c56e3ec708e32cd82ed928c11c6e10e393cc5fb4925a2dcef2cc37dc64d96767958f991880bec70a02e32ce4e23cdf2ce3f45)
(br 169
(k 10 0x3c5270d18f9f6fd24e6796e12d54bbcfd70c941e280ddd679592b47dbe47dfa2a23d51f6ac24738c18fca47a89377b864b451e2808b5aff1f7e849c7dbe344c14664b35)
(k 13 0x1ae7dc4449c94526225164b551e2395093c525129619c2385aec1a49855568b6b1f64c5deb71e24c4f1a682855ae32a488bc6937f1a6929be2645ad82889116fbc69a1ab6b109386d62ccf7251c661b7e8b6723e24ad311fa69253f692b3b0df61e3350ad2a51e222789fab92a478a0276ab450b06ff4915a4c460911769874947931515bf677196727)))))))

set_option maxHeartbeats 0 in
lemma subtree149 : ClosedState 218 (0x2000000000000000008002000004008000000000000000000000000, 0x208081028408003040800204000000000000000000) :=
(br 143
(k 13 0x20278b2c1dd562a29d942e765892a93097dd8c1ad6a6088f5d95629b094dc449a2608a584aad970313e568b92dca127cad9b87eb7d5613256cdcab3b880bad1e143251a256bf5f6c31f63e456bc65a15af1a892b26f016090328e2b52b39976fb176e784acc3c9424e8b72ccc14b9091e31195884a6447c44c132cdf48868982fd1faf91373064b092aa2965aa29f25554576bc55ae3)
(br 111
(k 8 0x15691b2ca68aba0a7626a7ca635b1f34791bec4ae5a496763e50d0cba3cc45694552c06e61f34728f31919474ec9687b9daddf6e3)
(br 103
(k 9 0x16b0115ac314580873c06b61a301142e51f27eab66e2024de22f195acc56a56395012b66e2e4a92b4f62b49dc44569cb2547892be442439b466e92b952b4056ee3)
(br 191
(k 14 0x4dccb21a4d60273872e0e6ee31a6738e513a3b4f948888a65ca568ad73c943f6829ac05c61c659b9c5053580b4d963b4789f2e50995a84c9aa5330543010eab31424e872dcdd6c39b8a11961ccc36aa4452889494e31cd42e50cb52943010f61b453619664ece6ad0e6bb7da3c444c1299863e461c2461bf5f62ad969f)
(k 10 0x40480b9503068ad6022ddcad3202445ca56b0c818e54047e95a752ed1eb320640cf1868a3bb4f19889f8090127c4c5458097703b38ed406b640cf13966ecb155568849f278a233772852bf5118084c9daad6589d1529114252b942d9ce39e62ad13a5094a2829ac8ce756c051ee3)))))

set_option maxHeartbeats 0 in
lemma subtree150 : ClosedState 218 (0x2000000000000000000002000004008000000000000000000000000, 0x208089028408003040800204000000000000000000) :=
(br 143
(br 129
(k 12 0x145a6d9c4697229298d8d73a69635ed317ed1c84a02b5871a5cab4c455cd5fa2ae4b5324a2134595963545190f95a9fb011aaf1202c19ad5c48a02609963458354dfa554d72a353928c132c3d4c3266a2609fa49612d71667e98301abcdc19647aed1a495721f260cd52e464e13c4c14255355951514425af572a35328aa8ae66f43)
(br 132
(br 171
(k 12 0xb31e2772da37ee7531be71cac548a5789562b4e34ba57492baa987199654d6697b389f2b6922b475c06e659d7395d14a296d15b4594859d74a9873aedce4b4315a1f373524d74064741052bf4f5122f93b4719d6971c659aa4f1569492d6356e75d54dae3074518a6ad760337)
(br 177
(k 11 0xfb2adfa2a4bb92d4c556232b2562b5faa68fb92d146fd1c5b8b74b87ea4aa90a97d92eb71e24bab4f6658ad2dc245be3baacbb0ad7db2ce61969149cec18a56942d75582dab4a161897719ce177255344cd7495d54aabc62343)
(k 12 0xa3a825062291d74b3d44aead637e8e514a0a220e6719668d92d76861be5da8f5d9de1c5ce4ab596b3ba22404ad51541524df1868dad8ab39c92d1488d06a62cc92b8c39dc69f2ee776f24a56855dfea6958dfa08aaab725a28fd157110bbb9aab259d871bf45d68adf07daa4bb598df71c968f7b)))
(br 126
(k 12 0x61ab471cdc34468b85c6569764ddaf532c638646294e1718e1344c161d1c3c9122245db453a2d46fbe5013c54a1cc973c5821c69f35d724d49f35d321865c9e32916692a646f932a53e4609a2808c37ccd55b5115a30d822b5e245cc3709434d53780d1456a6a30c35ea6ab2a6599c661a5e5a515351c261d0e463ad0135e6f57)
(k 11 0x18719172ed15a5d8bb28ea0ab5860e2a52a4a16bbe42656656982494ad2ecdf3b85db84c118301a2bac75996142eb166fb3b456a65aa3b4a515aeb6f85dae4709da80a521d6b53b5aa6585dae5bf571c22ed1a67972758cf15ab9c38912ecad33c86a6ab9b1d0e8af1))))
(br 119
(br 163
(k 12 0x3aca91f64c9861d4c5a6bc445956295c64950d464ab498b52e44cb9586df0f137e568c844aac99156a5156e109923dc2a91865594adf92c240e154c9612355e24ac96927196fd143545cd539ba471147a862ad234c52b1ab196fc0c818c34c94326303769194c5aa24c98b0c61bec15a7f28647a75872324a95a5a98aae222631116a4895260854a4d332550c91a3dc315)
(k 11 0x222b71564bbac264fb88bc4499c6df0eb92d1488a5224cb392c250324a81a2b23081b5ebaa2909b1d0c18a52932733864a1e2ad35c88a4ae529a1ae72d764aeb968e51caeba284264a4465ad74ae0737))
(br 111
(br 163
(k 11 0x3e5ae8198671c3461a0671c64618a0bf426ea709a19961db2d3f509718e37dc94768a97c9967d8b730ced21a4f95aa5718ed3f519a88435aa76d0c88b0d033ee2b312ae4b476c25c64b511404f16189b2e4e381cac30dc628aa57d91e3e5af23)
(k 13 0x8ca1ae3232d71036b827ce5b3a5dc632ce392cec4f91a618e740d726b85295aa294584c065240c569a2fd1faf913e56c248495a3e632d7928cb1768f35e47432225161207694a9771936b9286a2c24a2a86c378a02404a2c26072b14192a6224a98b8c8cb5e761c68490161d5e56115bfceccb11e8a9fa23e1357212e711e6bc0e8717))
(br 103
(k 11 0x202e31c73b0a18a8b381cac48c5d9c3257ed0c445253d47ad5da625ad513261c45e2405452ba495c62b4e55992569dbc72a03577e859ced11284a48ad3d92526d6e152d330d1e26523354fd1ce50c95676f0fd0a180adcad7184056ea11528f699862d52315a7359d5e1337)
(br 183
(br 155
(br 129
(k 9 0x8cd5c26cb32e646fd3541c323a39ae4fb2caa8f96bc946b9961ec96a1260a6ce332d3e2aa92ae427cd796ad51f11)
(k 11 0xe540427e4a344c32d6221a311769ea4a4204a192a22f972cb42b4659fd6616acb1a2b30e5529328f27da6495c632c2e5cae72a31191bf46b850c94cb7297348caaad771526222cc809ae3144ca84a5728d7569cc46aa51e4648f14acb15ae330c88997234fc249190114ae5698e52b49b22244646e332cfe061cb622e332d3ef1))
(k 10 0xe34ec5fe325265298881b8c989c2cb35e4a32c848912b5ce8f9dc5c9290365840e230d1aa608ed88c6434df276869d4dea34e760c170bf470c5683251ea24ad330dfa23ccb0c12d59773818cb3f48f8acc5af47))
(k 11 0x4253b15d69a122ba5db0cae952d3968bd9f6c334e2b4713b759e24a6123b62a54d637d89dcb496c2456c55cf172523d64a3953b54e5a24c24d32732a4f1a89532a4f115d948f93864afd0d330e321ccb32bac3948a992c26af370c31c260b4d099295d2a4aeb0e5a8a9091867d9a7151a6718fd7dcb469b2e2e24a84d0c8ab8dce1a65752b4b525848699c7257e888b8cc378d5e6e9f))))))

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 151
(br 97
(br 120
subtree0
(br 76
subtree1
(br 131
subtree2
(br 153
subtree3
(br 164
subtree4
(br 54
subtree5
subtree6))))))
(br 73
(br 94
(br 132
subtree7
subtree8)
(br 100
subtree9
(br 106
subtree10
(br 91
subtree11
(br 118
subtree12
subtree13)))))
(br 89
(br 103
subtree14
(br 91
subtree15
(br 76
subtree16
(br 100
subtree17
subtree18))))
(br 81
(br 67
subtree19
(br 79
subtree20
(br 91
subtree21
(br 103
subtree22
(br 61
subtree23
subtree24)))))
(br 105
(br 61
subtree25
subtree26)
(br 113
(br 77
subtree27
subtree28)
(br 101
subtree29
(br 93
subtree30
(br 77
(br 129
subtree31
(br 137
subtree32
(br 145
subtree33
subtree34)))
subtree35)))))))))
(br 81
(br 143
(br 67
subtree36
(br 97
subtree37
(br 127
subtree38
(br 137
subtree39
(br 147
subtree40
(br 157
subtree41
subtree42))))))
(br 155
(br 103
subtree43
(br 119
subtree44
(br 135
subtree45
subtree46)))
(br 131
(br 157
subtree47
(br 161
subtree48
subtree49))
(br 161
(br 159
subtree50
(br 135
(br 157
subtree51
(br 67
subtree52
(br 97
subtree53
subtree54)))
(br 127
(br 95
subtree55
subtree56)
subtree57)))
(br 137
(br 147
subtree58
subtree59)
(br 125
subtree60
(br 119
subtree61
(br 113
subtree62
(br 173
subtree63
subtree64)))))))))
(br 137
(br 73
(br 111
subtree65
(br 131
subtree66
subtree67))
(br 69
(br 111
subtree68
(br 127
subtree69
(br 119
subtree70
subtree71)))
(br 77
(br 153
subtree72
(br 117
subtree73
(br 93
subtree74
(br 165
subtree75
subtree76))))
(br 85
(br 53
subtree77
(br 63
subtree78
subtree79))
(br 89
subtree80
(br 93
subtree81
(br 97
subtree82
subtree83)))))))
(br 123
(br 161
(br 73
subtree84
(br 89
subtree85
(br 129
subtree86
subtree87)))
(br 131
subtree88
(br 141
subtree89
(br 101
subtree90
(br 126
subtree91
(br 146
subtree92
subtree93))))))
(br 144
(br 131
(br 73
subtree94
subtree95)
(br 143
(br 120
subtree96
(br 98
subtree97
(br 164
subtree98
(br 186
subtree99
subtree100))))
(br 119
(br 171
subtree101
(br 163
subtree102
subtree103))
(br 159
subtree104
(br 135
subtree105
(br 147
subtree106
subtree107))))))
(br 130
(br 126
subtree108
(br 131
subtree109
(br 146
subtree110
(br 141
subtree111
(br 111
subtree112
subtree113)))))
(br 95
(br 73
(br 127
subtree114
subtree115)
(br 89
subtree116
(br 105
subtree117
(br 113
subtree118
(br 129
subtree119
(br 145
subtree120
subtree121))))))
(br 102
(br 131
subtree122
(br 101
subtree123
(br 136
(br 143
subtree124
subtree125)
(br 126
subtree126
(br 141
subtree127
subtree128)))))
(br 165
(br 67
(br 119
subtree129
subtree130)
(br 60
(br 73
subtree131
(br 89
subtree132
(br 97
subtree133
subtree134)))
(br 140
subtree135
(br 148
subtree136
subtree137))))
(br 74
(br 172
(br 136
subtree138
(br 126
subtree139
subtree140))
(br 148
subtree141
(br 140
subtree142
(br 132
subtree143
(br 100
subtree144
(br 84
subtree145
subtree146))))))
(br 159
subtree147
(br 135
subtree148
(br 147
subtree149
subtree150)))))))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [99, 133] [] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (by simp) h3 h15
