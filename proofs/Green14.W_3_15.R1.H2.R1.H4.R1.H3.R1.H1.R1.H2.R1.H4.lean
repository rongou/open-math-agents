import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has fourteen blue cells `217 - 14d, ..., 217 - d` with `d < 16`.  We add a blue cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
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
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm


def reject4 (N g r0 r1 r2 r3 r4 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let M4 := tiles (Nat.add g 4) (low N)
    let s4 := advance M4 r4 (splitLanes (Nat.add g 3) M3 s3)
    let clashes := Nat.land (Nat.land s4.1 s4.2) M4
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    let off3 := Nat.shiftLeft 512 (Nat.add g 3)
    let active4 := Nat.lor active3 (Nat.shiftLeft active3 off3)
    Nat.beq (Nat.land (diffuse 9 clashes) active4) active4

lemma reject4_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 r4 height code : Nat}
    {s : Nat × Nat} (hchk : reject4 N g r0 r1 r2 r3 r4 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject4 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩
  obtain ⟨j4, hj4_eq, hj4g, hs4_init⟩ :=
    splitLanes_sound hN hj3g ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩ hm3r hm3b hl3r hl3b
  let s4 := advance (tiles (g + 4) (low N)) r4 (splitLanes (g + 3) (tiles (g + 3) (low N)) s3)
  have hs4 : StateOk N (g + 4) j4 c s4 := advance_sound hN hj4g hn r4 _ hs4_init
  rcases hs4 with ⟨fr4', fb4', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s4.1 s4.2) (tiles (g + 4) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  let active4 := Nat.lor active3 (Nat.shiftLeft active3 (Nat.shiftLeft 512 (g + 3)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have ha4 : Bit active4 (512 * j4) := by
    dsimp only [active4]; rw [tiles_shift_eq]; exact active_step hj4_eq ha3
  have heq : Nat.land (diffuse 9 clashes) active4 = active4 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j4) := by
    have := ha4
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j4)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  have hcx1 : Bit (Nat.land s4.1 s4.2) (512 * j4 + x) := (bit_and.mp hcx).1
  have hcxM : Bit (tiles (g + 4) (low N)) (512 * j4 + x) := (bit_and.mp hcx).2
  have hxN : x < N := bit_low.mp ((tile_bit (g + 4) (low_lt_512 hN) hj4g hxpow).mp hcxM)
  have hcr : c x = true := fr4' x hxN (by simpa [AtBit] using (bit_and.mp hcx1).1)
  have hcb : c x = false := fb4' x hxN (by simpa [AtBit] using (bit_and.mp hcx1).2)
  rw [hcr] at hcb
  exact Bool.noConfusion hcb

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject4 218 g 4 2 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject4_sound (by decide) hk

def rootR117 : Nat := 0x200400000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000049ff900000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([104, 122, 119, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 101
(br 120
(br 131
(br 99
(br 91
(k 7 12 0x97cce4a89b14b124c2f46d629117697358d540fb2fc649528562464b1768a126cfb8aa7c999f64892a509595a519424ff4158a60d272e24ac95314243c91298c65da1346321245b4cb344e2aad023a6e4bd5531315634984f8fe9798a93296739993781a26bb)
(br 121
(k 8 17 0xad2a6622a58a6b29229d332b4b554895cc5330529a59a56b129aacaf33d1525995e4cd2a948a691546932a91f476976549a62a58aad24eb51a694a2aaf9789b8c554549bca245158a5aca67a2ec793153d4a60a2a2bb2b52766c949296a4f66e97a6615aa1254b525ca92cc3b5335888254a7caf26a9ea6ea7a9816d646913b7f8de57acc494b52e95aa1a492781c643fd164d5192ee5e958d3464bb4d6662334d4d5419e93d4d6532109a9acb19784b677594dd830c5a9a5aa4cbe3295a521375da5262cbe4b0925e5052f3789627d2f4992725e9356652284a752ca5c652729e9fa5e93cde7b13)
(br 127
(k 8 15 0x8ca56ed2c51148515079a59314867e52d354f63e2131f4854d9582c6125a9da832967691e761f4496565db1427e3292bb515b9a4c548b5768991f6a92d4fd5d9215888c93c9f4fc6f1525098d26afaf76312b539361128ca9c9390995b148cbb52612f8ca4aad314c624e632b62b530499624ee571f4fc2c481235259d8c64cbb51541824a5712d2a549333b29d3f0732bcad76938772c48b2644863295a0d5ab30894f4b11372718a4dac6599f71f4fd5a212c52b69ac7d22d3)
(k 8 14 0xb1b06426222c6b125c44ad5db1f0a1254833fcfd051050d640a6a82a9ab113d2a90266a25065d8a685ea0ac44cd424aa12bd2a52624ead15a93ac51558c8487d245625384fcde849549b54a4c8292b8a835d3d2b94c4c49d5a4a52758a6b03a9a7c4c53daf848aa4ed20ab1116b5aa846aa484a435f041c7d154a54d5489658d45359582ca3eb1a328357d3725d135d8b1464465635897654a4c58976486325366a93ccc8a95fad9290de48ac42a936a949d4c508a94d63e848bb2be4a90a4f0344d3f2f))))
(br 87
(br 129
(k 7 17 0x7687c948fd4d5db5318a18b294d5418f95a4f43f8874b92a1290a32f324aa68dea3a7a29a9b93aa1234a91c424ab44ea54495da87a3e6fa887d3cced2c51f9a895c959b43d8a504506967f23e38cd50f2f0bb12556bb6aa5883265f2542497a6aa3bb58a0feadc94b12d542b710e54d2b13d3f06b51e6e87b064bcbcf3629dac3)
(br 89
(k 7 16 0x29cbb32423246a64c93f57662850cecfea994e8711f4c9423f98a10e83087b18d6218ee3fcdcd37f89bbfd2ba998c41932649bc2b4952ec9d54862d14f225a8cb15510a74952a3cc7c84a26ed408971e43fa2690a7e9589aa1438454ed378ee4ba9c4fd0ebb275321fcc564bcc8fa523b6924ecf30ff538ca5690831aec3e93276a74c99a8ed325417ea7c1e68b5490e569474e88290f2b43c6b539dac3)
(k 8 16 0x1f48b0ed4a6ab5304aa35764a4714f5192653af307d4eb0c4a8799a661cbc4f44c956284194c995d9294f56253a3e23e46c6430d3a2ec5d9e962c516e959aaa48f976314a72ee0a31499424c32ecf2898fd5891f2eca12c53e081799fec5424bb47c992c413a5322de6a74acac13197a3f194d5133f62a9496213658bcd7622a5d98a56c94488ad20d3a1029d35b0cb10ad79a227fa9c47d5a99549252c494a640a94693a5326de6a74a9192dcfd119a7a82b130c086b9ca4a948a1e31ac356a0a29a26c529d1721)))
(br 83
(br 97
(k 6 13 0x1ac414de9721c4a61ecd06f50850a4b29424894d4994895a16cfb21d3a9f043a853a1faa13152e56af413e9d545093589f4ac9bc6c335460aa9)
(k 8 16 0x95958549cc4319c852467e6f1295890e4a9662fc7c4a6430f25648cd4095959bc8bafc14a58a9464afca437c54ed17a56888d7c7f548a97ed1e2613a42a340d9fc234358a12d9fc9d66d4d660ea56962a949a7c4a52aa0962554a112a62ca64213ea1504815e894e0c9319a9f599292a4598a949a7c94ad70f2ee6a0a3a04a12ce92590d390966a92260a19ab376adc2a62690843accbd2752128eb5a2cd32a651e263b64f5f3f86f2c493af492a2a93cd69e0febd2f84baccd34ae3e2a44e9224d4a250d2c6f4f89504fa748b549329ea528cc861ef315a3a856a54a99588f8cc5b1bc12d0e2ba56c18662d8d63faec133732db0e37a7d662434b4ad1f24a5ea425dcdc33922aa9bde627c16665284662c5f637aa482ad526ff))
(br 79
(br 93
(k 8 14 0xfd81a6654a454506498c979a89a9fd037e936469f4a299ab888a4898432425ce3293e91227f295a488b244a60659c3df6325357687d3b4b73ed2f12e3fdf699a131f212b396713486929526476a1210f5f4c9498fa6a87a420f394a2a90a35492528aa433529679a6cfd3e84e9f5092a49a92a4d8fe9908124cff9598513310954693d81a921f4ff9587d0f240912cd0fa64a74991293e9121553f1e5324ea366a25e9fc0d215b94b4d9532513d7fabe08d4ccec76a3ef33ec4aa4c59a127dcce6a3ec9926d52266fb166eda4911818994ce4319)
(br 89
(k 7 11 0x1e73d105484875099215b494653544c54568a1324ad3fa32931293f50e4a4f34abb4252892662690a0a588164513f8e27e9e43f9da4aa5cfa4cc3cca44865303414ed61a744d64a998619023fa24450969507f30d333c9027d4e83f8c3290fd3faa24ba8419c9794a747e91a8176840a84272b49495a3e94737ccc8ca224ebb562cd)
(k 8 19 0x2d694a847709ecd62a891c4415129d11124d211fcfb2662a47d2f23e24d1f959553ed3d47e072707990a1319106a59f68aa3e2225b20caaa94e9031da49bcd094b888c0d191332126d9aad01c5524acf66a50a424ed4d41440c7f4fd124aca53a3ed3115a8c94298c862a5c42452a66ca54d09126d2a38a7a5692f4f49549df60953ca454550c0ddab72523b4991da99c9ca4d44fd50953485353b6323cc8cc852b5688c85590aaa95ab40fec9164fa954e822cb47d133648b71da99cd57921d133d4881f65d9e8da895349d54ac448a8a49cfd264a90671fc574c337aee9391a8b25c7dadcfd948fb3f62a93508a924e22c7f54c555a4a899a85353f4a92b562212912c53abd)))
(br 91
(br 89
(k 6 12 0x43ac51522a5ea7eff314ed41490a4e929211ccc304ad1d2ebb8e63b92ccd94892d1e0b0f12a12a76a1d051a42b4fe629db4f57c90a070f4b9a6c9)
(k 8 18 0x4a8f32944c26325299135aaecb1035aec9144a321233d588bb2452b3510509f334a52a37a822b58602cd553a98a5427652c510e58c5918a999fe5e556221ad31165fead062d8d25505262536361a270f45c841f6bb192c592848c96129084e952619649ea928cab2fb2c44588b1ed534d962c515244962a1948142629870f52461c867a2868b293f499cb68e212ad25325a091925e87a32fb11c4aac42552122e521bd3658b166a4fc4a9124cdf625543290ad4b5f650ac47dab6a392f99aee221929e9f6953144892ea108493e22ad26688993270c32b65e378ad3167e50c95db0305db147124d223fc459358490987b153a5a952223333ec24288cccb581d1d0f508fb2a54922a88c255abd))
(br 127
(k 6 16 0xb109395862cad624c92156942951265684a95a835daf4b51191091259218cfd41a54b50892d5218cab48d1e41e5212c63246841d64e2995d90a4588c96aed1fcb12b4bb668b1325a6b3)
(k 8 16 0x2ec5d97aa0e4d830e25dd8cb1b072b598b358e671f11b9483790a9ac861e0de8dace3e266b33f876acc21c9e95a575985795c7c95c3d059d87fa9a4c09181a569556902509275a98a20cd35e8ad45884cad351494d6669dac62b6a62353531656bd0c54a552b19dc2f50f8490a9aa428b4984899246aa4870c51f5264d96abd37cbc425835cd66bd9254551922a09592c0ddaad1318aaf48caee5e3b527af8a912a2555a509525e9da5ac0c5e9525aa532b07f769764e927494ed2431908924cde4e95a8d2a419aa8dae8e9d9fcae28e2a6d6b3abe570ff270f24ecec0657d63b7ace3e49d1f4a4bb0b5b5cd4564954ea5e47d2f5dc0e1ef31339787509351d3562a523166681cbc62c8426275959e70554837a841e505378ee3eb149d5e846d935f12cf328f0f4cd66c3)))))))
(br 137
(br 99
(k 8 17 0x1fd43109ae9f2b70909be7a8a96361c79425e634e8f6f0a62597615882a467f22c9b5b91e0feb731837c652d0de84ca58f51de74f0463b94e4c4a618a58a2c9b1ad6e2dd6f318a09fc5ad1d0eaf1627c86f18c4b244ad6285a96e568d669c55330bb12591bce2a99c251117703a190966d2d2063b92b152bbc3cf56f594a78ef2911d3152b3e509498b731e935d88a95b094f6df371094ae2a9e9f24ad8ad3bd8acb03154945f531a9c252b446332f13227c3cd3e5b23d4f1054f922569e6b3a93234dcfb4595348c49cbe5a69c9c16a88cf519505fa48df68489e8e24ca32f9232a190efb4257627a8b5044f4d3928f3a7a82f93ed096287e98a126751445daf499919bc48cbd9eaa64ca825da127ca7d1d53a673f02588df619a4e25383699264e5154245ebf43f91a7db3a4a9a64f4bd7ea7e46162d340c9bd0e5f1f)
(br 91
(k 8 16 0x2425ec8d335245c53e64bb40cebf03133253478197ab3a46fb4142b4c9091568574d9424f88da7f5531947334b594bb42d5363595e4f8a92bc9f378ad21df691aec21dda999764de5282a46930935d8bb5694242b15f2153458a60f91d3b4c5123297d8de7f03790f0618a9494ea619aeca1ac6c1b3693d1c06c4f976628cebe22df625a4f33818a113d4cd4f1fd43292b48490956aec3c942212914eb14315f298c557b2f0a3ad6a75e8c63153129e46a08515165e966c5286529288c99a5aa124f49111b44b354f2927ac4ada94a331515e84aec5794e59b15f22533d31452f2e9b95f9eb067f0c1cf65ebb23a93a429484a4b13e5379ebed6b4a8b55088b4dd8b4781853c74a796aaea4b230bd5aa4b2f0b5cbac20a95e9631d494513e54e2ecb33bd1e7f0f)
(k 8 18 0x13d2b492aa4569dc67464465628f9293cd4149642b3a5727121af9f222d3f62a4e1164a49990896b3d1ca3cfd2b27e989215cd2b24d4d9e92b3e53d94d7c22c8629884c14b1265214995c4944f9e95f4553d959433b9be462ecad0a3cfd09a2b3a3faa57b0994a643274653e18a9ea2d09092ab4a14c5198aa7a9497721798fd6151d2b4c523ab307f54a4e7e9a69f09f7c88e90f476867eaf44993e4d9a6999fc8c2530f9089f7cbce3ea9a9c458a114e3b9ed5212a54a9d8a27eb3c868631833b15652a5154a519053c54b14f686afa332128f3f799034de5e1dc674653e2067ed7ca934c2cc7ba390ef306f59a9d371031f29f439e72f06f19cf39f83b4aef94fc8e3eaf)))
(br 125
(br 99
(k 8 18 0x14b7698a4fc642b4832449f439631511596a4ab7c445d83b59a9ec654e5898a968bb84a2b231125884a97b3d284ad819a68a834e7a4aa24426babca92b130eb3a12af86651c4799c5698a79425660f25e96233a1283079449624698a2aa3a84acec6879d8ad1765ea7c142328fb3d464ad4f94eb109f2b4a73d8fa9533646152892c44d48d31aec4c92a254a14384aa8e875ed5b39843b26952a4fe53acc18d3e53c8c265625497a15d66d37fc7c27c94a7a7ed268e56a3a13b7fb4d238c84f56296c74c52f71f81c9c2b6ed5463215166a7b19094c657653d8c2cf5f9ea4b47919192229da5292abe9f51d672325d8df23998314a756bfd234a64e2967b5ac505662c53f3b1fa13eb14f63266c8e3e4ecb3c8cff84cfc4391d58ace129a791e8fac4878a85888f51e3e66c8e0737)
(br 103
(k 8 17 0x87264b125ca730c254fd07949b14b53b9621fa87ac49f53897c7416a5e911262c54e4b96f192320812ea265f3111226e4ea828997c9421e3ba2c7b5b94e4b97639a5484a8a48b166aa903f67a8929294a55194eab24241228943a74995a8876194262862d1d1f1125098b2f01d52ec32ee7a7952c955484467b23555430954e952508952863a84cbc4e8a14a897cf543464f30f5b850a32870952767a50a32b7315630302726348902b730c9f22d42091878795453f6190f62cf48d549321639e91aa925d761522e93250a332f142468b3595abe44b9325389905bca4f2349f24094e58cf42de227ed252a2861a4f925cea338b7234a9489064f8b7544a98ecf428e915ba87495084a67a3ba44455428303ba46375503baa427f3d94a84f24a52a58c3d8abd)
(br 127
(br 94
(k 7 10 0x212c54c4a3a3a9324e5898ab30c57caa6ad18abb222b0a3a474f92a67a2a515264ee21c9528cb156a9c49c87194774a89ea4c8729d4229d2756a7c27c7ca9e7a1e41e696a18a85d95b1543cf94258ab7)
(k 8 15 0x29cc52c42549958a323b94e534b15b98647cbb2545897616e84945128cd7c8c88cc3c9f8aa3ea3cec2c54e995498b35095425123bac26684961e8daa5594567a43ca747e3228cbb46d0f2dd8a1124a89554cf446d158cd666223262a131b4ec46dda6294d21e7b254c4a3cb53749e7e146478ae4a926871fc4a893b4c9d588ed50a7c4aa6288952c90256c6878fb06a6a7ebba4acc43e2a8f8ce5d8c9334930ed47d1924d4666ab421484a7a8c87aad51942c5092a62894688fab632b523ebb438672b430e2a770bb5995a874f8a922c3b91659a8c3d8ad3a932950b3316368fa1c8ca1e88b354e43c9ba9691a1f1512f31a4643aec568871432f336368aa6eed3156ef9))
(br 91
(k 8 16 0x27ab198729464cd46c449151629d25c8ea9a2a4c67ca4cd2262892aac61533d5ad653e686252629e559618b166cd448a3a23ac188f3d58929629355acc54968613930d4d9eca68e9bc0c62866ab52927e3213931bb545126299a68710f718886298d438791d57d4313d2b4eaa689f3190ebb0a0a7512328851be7a50a932911d4b48eca52313731b070f9ea92b113a508aaa7b1d569435364aed11684b16064f55b464c511240e7a999da2763262d7c27e3262d342747142606879a82da7ca15848190ead21ec55ecbc4566a5ea5e8e93d315254be1e8c89ea6f2928e9ea5299887cf5631d48c25243a9a1fa3d626296f91c660727)
(k 7 16 0x9307f9fabe2ec932b4b11fd3f2307ca07511315d9224c9865e9622ccb14a8c392cd456aa68e2d7032ccc34ed2f59e4e1129a93a4aacca92f4bb09f518bd3c9660d7350fa34ae6a35668e27ed666a4c1669d3143f2f66ab394666b0c26a9330f06a1cbca38a38aec5618f68fc0d2e22c29b292666b732cc94cfc13e7a669669fb0c35ac661a7d4f0f)))))
(br 140
(br 99
(br 132
(k 7 14 0x47cb356a6499bcc3b5fe81a669fa2a184b557d1d8f98a870c52877591a0626a4e656ed5450348d157f8c1c8d339f94911d9cab2baced238fac42c65a56a4aa69151da152f38ad0d333142ee9a4acc6a63ccc51e7319aa7e3b4bb456561e6103512549747afaed45533315319189dd263f2f)
(k 8 20 0x54bccad604bbac8d291cbd370618fa2a3cc12b2b4d63e909628aa654d538f34bc56963150f39ea9c994589893657a54579e48904f91a4ad643d3ca3a40ab41acb31788e4ee3e0593690a6b2052a2155e5693f5393eb10f227d62cd1662bc4d224ad439591673123a812b52a254ad58856c7cf266a65da23e49a64a123e3b4b345447caabb4c8b34991f50a1c5d29c2a5125388150ac56a176a7a7f4508a955459da3a9f97393cf52b4bc5393250b364aff27e23e66962b5494a77f91f4be4694a4f11246c1ab6131628d2388f24da54b727cbb2b21b48144ae29095e1a4a88828114493a3e6b1b52ab1235da3fc8fa4693a5caf0871ad238fa9e8aa84a91424088a54ac56a19a7cca458a42a489e35921939f2f353bf448e3e246a2cdd1f999210a6d158b3749e4a4a4f31acb106b50abd6b03))
(br 103
(br 79
(k 6 10 0x109264a92744b8ae53c16912a7d553193b0c54a9c40d7f1e72f08f0f53d1fbb83bc3ced2628fc24fdababc13292c0d2f43ced3f6aebb)
(k 8 18 0xb153a4a76976ff43c4ae5e5891f8ea9a4751f46c27ade8fa4f2b7f9714ac8d8a8495154ecad553ce929ea221868b13c7723b25424514ffbca4a84cae1e2c4792ec4a8f297879499870f21e8d91d2754e93c448ea9b099f9faa90b179aaa5d92b13b495769f9169ca573761c58a73272ddfe2ec6720d2b8a92726aa728a97b029ac949eacac387c8447d5e51847e66a78de92aeca3314c310238942b516a772a6ae287572544aa7b1f2574f4852e4f461a8d1f17c8f04ea3b5943946b508f2756a48d2199a9eb1938874844395e5092eb511d479022fa724bccc62c256f0318a4c9e61b56d1748d116fd5488fa8440d1a23ea196caca93cc40d1a618bb0f57821f7544a8cf310276d6444cbca15a81fa89a89329fad47126caf254a95d90f3156ef9))
(br 135
(k 8 15 0x5095a8f9629f2d418aff9295a5da125a9dc959f28f976af07928c6b4bd8616a8f27e4fd4f9eaec7728a61a12c525e908b1d3e6b157fcdc4c8b5ad48b485268487ca6a5da429350e5e494f95ad21425e613d549355985d7ca429325e66a42819467f61a5c275661ad5b10ce65783369aff4a5114bd3529a9a98b2192881a74a93e490a5ec51664fa522b5f3156184ec0ccd454f95aa12b713d5898a8f89d8c327e5f15276c547e4295c9c8884f6e73f4d56b948ea4f47c932cd28d860715493a6694f5c5114d6bf3d29ac54543e67a5da2a7522aad92a8e99a58a65fe13d9aa549389e5da6e4aa3f212c5e6a7)
(br 127
(br 138
(k 7 12 0x4ec5c67a58ab429d0e1faec93bcc5155a9197630cbfadc69a968f8adbfae29f938b8c9d4f47d4e4c49d952b8ab66f21131a7a12768b347d314f8b34f4a779cd45b94e4bcb75d8ed2d4a72ae2be6e556055af9)
(br 143
(k 7 13 0xf376a7c31e573e4677696a81a13370b33cd4b50cf927446d667c93b57768abbe5034ad6a40c9f5fd2b84a1c27cc576a065ac9c5253d4d4b179a7288a3a48c2dabc6715e5499a7c9e643bf42d4de2548e2da97552eca1967279589348c4716d4b49d3ea7)
(k 8 16 0x7c8d6b705aa132b9d86e35a63371313f5f248c732cc479592b4fe6ea725e2ccf92a54e92a1228440a74a94bc9aa42a6a9c31b4d908aacac9458c26b6c50799848755c469bca95d8b73cd1629a9cc84f3034d4e427ccdca993f4b4d45995a53d4d91cfc7cd0c3ac6c21cb327c753ced6a4c9d4e274a928c549664f8ea2a54679a9d8614e43acc53a7ea91525d1dd6b3d10e5b9490cd4f63aa694d3ce929d949334bb3cea62b73f594f34b66b372b221d3e41c6d660874bd764c52f48c919469f56d5c8da5aa714256976b74ddf219a98c8c2cca708d23e76bb2b4f9ac95b4e6622859b370a6abead27c69ac99a98ade422a690ab248c8d2c67e1b9235bc8dcd5311474b29a8eae2afcff0e2d466ac4a3bba9c588b322cc32d4bb29d1e186a75082856a66a4cbb4398b37959313ccad31450d626195a5bd472b2d64eed)))
(k 7 13 0x46c4d553094452109dbe4b37692f849323787ea22ed10e97ad5094b8fd26509ab8599f2874be6e0b184a2a88cad491fa958d651a2af94d4ac8877ca42f353c7c27d1d59a4223a91a533308f4dd2399ac4c581a2a8fa5727)))))
(br 146
(br 135
(br 144
(k 7 13 0x13a2629dc491547d5a15aff27569628cf4a89aa467a27acf15aae93af3416f2a90a38c6c50ad97c553d50535a68bb2bcad455e60fac582b241de8eb0a5e679fe284a3c7ccf93a0a9aa6446e0a7fa6b39)
(br 149
(k 7 12 0x204791b4952cc37a964be1233cff25447942a2c8eda4a4ff25305c48bb3fca7bdaa48289567a5e48d2f25d7614ea98ad0c67a9a648cd48ccf949a94f52fa8cd425d864146f4984260a51942a9678ad9273733dfe1d491c154e12631c8c54b3c58e6e6794e9abfd2a0adc166e53bfc9759b149eaa2c7a6a88a2b27)
(k 8 15 0x2dd370a7244afa38cf19e49a9ece9b9435ba5451cad1b869288c52ec9d47cf33d246c5af6a5ac65b8bb4f6872f129649324e91259cc6618815a4993255e19a9eca54d5b93d1e74b1674259f2f14e679220d28d2755e648a1c8c5324d6e9529a1b546978692467ac554cd4888ff4a4f327c819e94759c993cd2a2dcf36687993e5b9fe950f3948f38fb3437a9631a8c314c91e5e6171b1a97473ce52a6cf66a82acc314c348cb1a872f1760a97fb15e76752ea226a4fd76890de62aa5391529d9e83badcb512752cd6ad9434f5418294631493a5e531bd2aa92f25db1e5ace41decea592a996784fdcc12a3cdce96668ee9ea46b725d2f13d5cd5b2eda75b92ecdb1e3d9e73794866bcd2948e3f03)))
(br 127
(br 102
(k 6 12 0x21d111274dc4d5123fa1d666394e5ac7c25569285495996eed132329034451a47479134591f511525214e66a2b56ebb)
(br 130
(k 7 15 0x1532b31c15e6396f51818d2988a70b78198f5184a4e425518da8e32455184a11e4a96558190b142bacaa632140d574b5236296e2af6d9e88309b63903abaa72356ca689b29a8f2de473751cb3a8aec91a9ea195b50d2751e561a642cf)
(br 144
(k 7 17 0xa699ec51f263cd4153516e2ed4f5359badc4dcc728dda2d98a67c9c4785093b3b4bd3731c4ebcca4ab49bb24a9698c92843794e67a7698aa44e952b3152c762858ec2a093667cdc63ced6e13b7313e5159279b4c56cde4f1504998f3b6996e9395d5f53a34d272a63e09f31e7643c7cb79e8b75d94e67c444f84ed5f4728f3561dda628af2b50e6789cac6adbb54f33d6e27eaadcd4f1b)
(br 151
(k 7 13 0x28c95224c32dc9a96ebb1a459d4381a9ac92a41365a95aa1a1c5454341a46c781c7c9b98e2623e98a9d1b45bc754da88f91a67ce54a91632a51d9ba8e3f0918e5b850d8f098fc442d5125c5421bcb55493213756ea77b68d8320d230c95796ed311e5bd0df315)
(k 8 16 0xda4ad0914d8a4da1c671dc424a926d438aa6a8ea5681cdc9588a9dd37264c1a2aa77c8ed47c9933e064d4a94fc8c4e98a50843a247d27ca12649d4d4ed47d665495ad325a51420d322748b54d4531031a664650a6f391daa3a3ec98e84ea5a47656ed1a66294f471a69ac7e360ea5c4875d93351276d5a3b1f848a12a51f29c5b88a54a8ad6a0a4ea182dcc2814d43592aa9256143a8d9d5781a7f7927e5ace495a9ac98e82cd2a43cfc1e53fb990637cad1f1123e92a3c89f2a455a4cd6362dc9fa869acaca1a6b3b47cd38892713ba28fa12db8af264ad3372c71f48eda48d6e4eda6a1be424e874492254b1e2b3d)))))
(br 132
(k 7 12 0x40c81a873315724606c518b294544ae0a9aa960c64ccd49b23aae8aea92dcc5979031354396a5496e62cbe7ecf206534a88ad8a98af34a44a4c55452b5dc0e5e25ebb55ca753c4392a54b160ac70c543862c0ca99788732a34d2388a872f638a353854b159f1f)
(k 8 18 0x1553f52e86578b1cce6a4eedb1f2dd2b09f4ae962853d8e932574a92ec5b8fe54c74814a84baa4872344aeef3526b5731453c2aa571d4857662b1c324bba8a4262899c8686b7979112d5213144cd0e4b8976798ab731e4e3ce6e23446ad4a949cc5143475671e6b590e4fcbc20c9b60e5f774bb5ea592f918caa52b8cbc7b9babca888da1a6a629da918f6c78fc0d1b1378198a9096f2a3334e4af4851d098c8d766998b2f63a362da18a54a5e56a4a431b48d51123a185b9536753ea32f16d95a3a909e691cdd9e2a50355cb3314a74f490a3a9eb1c40d1250a22a9a369c8a990b3e4f0502ecb52bde72f25a628f2276439e76d57c7c4b5438fb3ca3cacb746df315))))
(br 98
(k 8 17 0xcf53c7c8a3166af33ddaa794eff4cc5e8b331c43be54e10656acd212f4579126394ef93e8c799879a46a74cdfb151fa908509214a9921d52351d2f4a47b9b87b4b83dd8d374bd8eaf2ccad76893b3cf399c0c3e43dabc939b8b30ad26d2b5e8bb4ad66115568da4297aa32edf2ff438954b8bd2b45696261097bb55912c4dbfd0e3fcf77f639454b451d0458c8d4e09140d4653af4f92bc5155527656a967c24274fa15ef9678c2919e62d6cf22b233cd4e25d033cc634ee9e33d232ce130f)
(br 86
(k 8 18 0x76a2a5455e8748c456a24d93254a7d1b12a2469f589460a2d262230a62c79784458e51d0c9f10631a6d0f0924c4b58e07fa89da4d952c727a4f9464693687978b112e15246a24b163a7e47031264cabe8d90e48d3e4fcbb84a9c25e429e9f28e8ae53a62f30835ecc6243374acae5d846a575f34cce0f290bb454936b1aec4b099132631a64b41abe19acc2be9112a9926ddaaf63815daaac49526c631e58e598ed31d1190b4ca90ed56c9946da7274f9114b5311f28192679a6c2bc7328c6ba5b5ea3d0d270f92d52d42606399267991c28e8646a4e90a3a50d2d49e0737146b59e626e86834385ad552304b3291ac727d3753bfc16b3d9dab6a294e235274249929d3e14e9c96b3d424b0c5646064cf68253c84264a790c55e627c9bcfe3b0f)
(br 80
(k 8 18 0x1fb4710e1fa94bb55e5a9525e85e9c4a93e5394852d6798f0312d22551a3a769ca5e94c6c29cb57f9da3b5f3111036163a95a9f0f1a65992eab98e93879a468a9478ec3cff3f4879ff1b12b246de35833ca4911d5262c4f6438b34f8a91d4f97f99f115392927e8ac9c9b3f481a7ea95a890c0d113f6664441fe4aa447d5b49b7c9e6acabcb12d5db3d07ebb4b5578b563a363f62a18e9b0b1a4c9fa398efd88915444a32ccfd1e624cb350d27888b353e3691a9c5993ecf89f2bcb381bb5ff49093d552f4ec76c75fe798a4a3aff8a8afa7a242f348ec2a892395912a7264b549e1f31)
(br 152
(k 7 15 0x324a39e93266cd52b4848da92ff27a7f97af91298dbf44c9fb1512f28d3669c2429cd349c4d8ed95a7a9ac75fe0af2cc93549026697aa70bc2a3354a51d4aca693a661e28c53a92d3544a984a5487a9284a7e3fcf321299598bb7c90f668bb4bd5246c7fc55924bc51c3d092767facc4d902848fd35aa56a1525a9a6ff3e5093358e89)
(k 8 17 0xb190eb1274c93e8c2999da9f13aa72d4154bb34c9d23441ad4c97f8234fa9f24cb51e6a787acc43935525034556240d9ac726e5992e40d1d3f56a2cc269fab153aa4768fa6794e6399af92422bc7131cc92c5da9981f4a92ed9e33c9f31e76fd04493afd49d3553bfe220b353bf5354ce360eb2d2cd5128a96ac4444ea588ff48cf91e4b196af4a984876cac5399a09144dd43d14e9d3342ec9353aa5fa306b59662cec6a1a9dff111f22c4c71be662bc9733ca376c0c768ff53a671b0b12097616249b3c9f17a7ca529ac8d4f13af353c3e7a95))))))))))
(br 100
(br 124
(br 123
(k 8 18 0xa927a9a86f4d69e30a2a90abcbb2d42833d579554781beaaa921254d7cd3989570deaf15f4b53cd395a6717152a3ad6a9a4c2aa69c851b4c48125542459765a88b926a15494b43d5ab71766192a5095a505331fb092e4892441e6c554aec5c8ca3e952b54781875f15ece8b90f47d3c3c87e9daa12e457cf68b8de47d3c4b4d4c62ce8ba85520ec832a45f3d10f51896c5de699cac5191a54942ad578933cc57c474f489619276725a8d9fa879e72b04b14c89618de0ad5853dafccd6b79af614143ced47174b85495a4f1267998c2a4a34990e79cfcff1f)
(br 127
(br 143
(k 8 17 0xf2573b4892ce90a969d89ed4509ab8a592a9e9772360cc327c5c1726326c6f235465094a62976671034d8c20b1a0d423c91e4dc852f0da47906a36285698a41a8c793a8ad244d619d76af14648a866196615a548db034ec1e52333a7a632cd5e7f07e98d3b48cce233232cd0323256936ed0ed4654642922898ba7c5092a4f85095aed16352b142773d4bd4a4aaed835996a4880bc612bcbb1fe9645539485099de4c1f6692445da948363e776312cb38fe2585aa4a7da2a891fcae3ecb51e94b835189b3f55125719819091bc28ca5abadeb52468687)
(k 8 15 0x123391a6b7c8545081244ed96a42bb2d4a942454c8340d2316f4f2972b10390a575b8b92f2dd6a9285da54988aa2bcb74de428511751a4250bf42bd464dad5db1926eab96e43a3628e565142bcda6985f42c5c06350a146d5792ab79084334c8b93697abcc35487340d3734c4da8a528aecf51ea992a12c5061165422b456cbd594f6824f5431435e65aa0cbe2245c5698a76cdc296f65c923419089da24c53b45494b412825d9da711441ac8722cc213ba0cbf0251952a12464ec873b66e5dc8633152329291b18b2a64aa4a329ba8c2cc4d448e28c95b3d52e2a22f234bd254641e51ea92dd7622a8ca1d8afb))
(br 91
(k 7 15 0x76a32fb44d7731440c5ac4cfb15dda212955d98b4d035e6c9334d3360e262252b2ee06284ad7d91324d1b3ecc5b88bb3b6be8723262a2b0524a978914e4951e489a324b85cabd61929845a850bf4852d6327da4a6b768fd424b52a44d8e24a9524fc64fb03d46693252bd761332ed3650abc338a2c855e5d8d298c64a095a2862b253ed8b1729a7da2e829092d4972bd763ed8b0f)
(br 135
(k 7 13 0x7f3ec8b898c5d197da12bb0a92ee8f1f18611f4ae6ea3b0d2f48c772b7176291744d0947d76af12f4dca32d54f30d218a81356a90d453d2bd763cc36a5a9e92a578f2c318a489127d15ab50c3a6c263e97)
(br 87
(k 8 21 0x13114256c64234a14b5a68cc943f67210a81d1d6f60c6390812cf48f549da84a662b415542a0aa2fd2662b69ed352fa09a7218c9452b4a52424855a26aa64ac51523ca46a09db1512221d8a27a82bf5212a63222a76b151992aec618c39b850c64ad425254383301c67a8ca362a849fa2a90a0a63e9e55a8730cf313d0c28da34ad8a8234f28ac5cafa6f3b9084662e9bc84717e8fd8498c428531c51a12e87569b445d314953d44e42284451f5fa8112f44e7a30efea9628fd1fa244b54da7ab946446a12c522a7e8fd26d22a1061a8c975a84f483213c942ad7686f184a909720d4a4090a4d91e54b1491109484ba3586f8988e3cc8f33ae5771f)
(k 6 16 0x3f4465fab92120815191648a26fd4249b5cbb4a523e92c54245f695a26309134da4a1032263e76ae5fa1724a9db2115489a664f459309dafd8caec3c8daad09b8caa4c3))))))
(br 118
(br 123
(k 7 13 0x12f2751f49d1b3fd130a32b6728aa524e52a2556e4d4d32051d5245b95f2916e4793a953f62617384a528f9585c8fd5795b3912e69c244792e954a63f170af4391e569a62bcc52dc9b9a6ad458da2b4bb3b85b9e68f1cc9328cbb13cad4a851abcad23c9734c955063f21)
(br 131
(k 8 18 0x42cb4b53f63220c44cc637a6cfd84abc2d50e3ca5c4b515424853c93310e2643962568b715ab14e8934cc635d889a4c49add7320d3330d470588d691162afa9986630c661a1c89aa641a8e990bb51e269eca66a1ac5b2749ed4c57a9652c4b5dc4c9986b5793acd8c6838ba7c3f5428495a4d53226b153f5092132f07d2e5fa97cf52e0658c98b092344d4e3153f427e26b95d845d0e10f1f53d2f448ba2688d56972973fd6a1f6428fa9f58acc2b32d4564a5a9fa15b5f30d258e8a116a8acbc3165a5ac4e522a247d41b6ae4899624db1613030972dcb396b1e14f1fc9f4fd355253d5b8b0a457259cb6522764a10b1730224a3ab38c84f8ee8517540c715b9314fa445d8e656a069d1531dcbb2b479388e626d2240a5e1295)
(br 127
(br 125
(k 5 8 0x2325ba6f1527a56a2a9293d496621a6ba8b75ace49d8cc5c176b55bc9d1fe333f)
(br 146
(k 7 14 0x475190a14c55a47d3e8d85098b598cc84a489b408799a65bcdd7327d2d4664227290cb67b17167505464565e2dc3155e116635b977374b6430325a2dcc54c51d48892232bb28cc32b53a951459091eb3)
(k 8 15 0x1225c932af2067e90a4896a628b395b394c48bac298c24ad8a1126069dc855e619231730947a041fa831bd463f4234fd439a6a315c9957851a1cfe28cd347acc28cb949d1e9513215a98a42a32bcb343829648ce57250bf49d0af2869684a62d38ba7c4285dadc8f1dd3a51821d0a314e5513f443a6e5dadf3f26f530bb9bcac4a95ab759851aef2b4f8a10bb518a12de4e3cc518b2872ee5da7c35976b7c1840bf52742722b12927e9764f88a5b8b72b52b4b0811967208281525fa08f114ad40916a326d6b3d8b93952cbb176a5a729ea542ecad52d494e53fa6b0253d1f525519685d95e46a14619ec5c4f9762ed8a6195b27069a56625098a59ade4319)))
(br 87
(k 8 14 0x90921569915c98a514be8d699d2c62aec518ee8589c5c2b47d2e415d729b3162e08b986c2ad4c47d316431f3061562618a91204a12b51d52452e929bc8445696898bb9c891654a5a6f4544e43258b818e2e3d93e9b0be92cd44fd0c45c7b90b14a198ab32c2a49095c9b63f0309b46502464c5599a6484af98a94c7d4381bcc3153d909765c85c90a468b262a0440ac49d284978c961555490874851928e72314a31aca14289b53d674b8b1486069aa0451a420f542b309ea26a4a33174a57250a7e3efd)
(k 8 17 0x27a9895a94a4b3927456a63152725cc648c93a489395249ca9299c7d2b08fa05471944d72242971722c51290a8d6602c503518ca26b92747d5dbf45ca3e8994228513495665895a1fb49496430326a9889b568953f49b8f8ad4c4389165d9625693a3f08f45981a8ddc598cc2427d37b789bc851d4565e4bd679f897cb5152d52189889a438312cc349e562be97a265aa6f034551909534c6b4fa5e218a6439298191e89c5c45d0ab37d84fe33173ec5ca3294889c5d497da7c44d214f8fe95a7f032cdfa12e952e4ad2d49d2ec26a7f1b12b4f9662749bb029fa973312a8198abb8bc4e12b7)))))
(br 126
(br 140
(br 131
(k 7 15 0x3ecc312eb52a51313e7d84393ab697281114a99e89d1769f0e2a9588aaccd1d82a271715e4fa4e5491789cfc9698604dae50252952c5274c19febb8b84094ac52868222f3382c8425a9b95eb109e32a6ea0c85138b854ac54930e5303)
(k 8 17 0x9bc0d2b4849e90a1428523e42a522ca8ca9589331025894a9492146d4422a3e99ced762953a0eab35e45923c4cd1628b3d56d2154869528409426f3cd72c527b290656291a3145f9e9471f1522ca42798a927c5613e8faa48fce4beb1186819428496a9d57c5c4ed76b793a50c9c8196654a264a49d98b2b46e0a285052e64211228666b1057a048b23d3a5894215f331ad2ec513e27d1262aec2a67a2a5625cca62eb705c91250a062e15f17548b95ad41908bcaaa59c5c54ad42ccb723c9f2062e8496b515d8af2c48f28445d0951acc9f95e618fe93aa42be2e518fea7c0d8a0b348d466993a2ee0654957162d32a49d4f9374f55f170519768155cb3176549a64ea7e2f4f033a8d028d952b530e3e29b3708f9093e8da06a0a2c90a06c32d62aff))
(br 98
(k 8 15 0x109518fe69acc4249d8baa50303eac4c38189ea5aaac5e4294a1221cb9205662433d54abc4b5558b917908ff84bdc8e869a6c8725c9994e4218c9706b90a0ac324c7f0c39096282bfcf7548408931d481549123fa5c43a956604bd847753e2e8ec86070722c245334754501fa6c69579ee2bd433911f211734796e28491ce55e8b8b8af2dd6645c692043dde604b3d23cf38babd0724d521394b53357a0f17416071316e8fa7e54966fb)
(k 8 18 0x3ed0425e0e5bacc2dc978b9fe8b20e1856652481a2a7c2453e1623fa7e421ef214586550425c4323caf1ac7f3fdee1f6b748d269123e47e4224f1f9c9a44e92745549451a47d22e45d238991783c843ed050227c1fe37a2f073ed5224d134fadc8b28ca51522a53a3f93e45abc25d125485522d26b3a48588af23d52f70f74753923c7f24c9f549622bd671f04ea7aa92c4b390c1eaaa10b10af58cf48f52489122b715e4789f5d897338b9268a8892cc7f0ce2a2c3a1281aec7909b23a462e93a7c4b51281a42970fa40c8bd6cf390ab21ee2622e810dd031f5623fabe3e2cc2bd3eb11dd0509f949299987d9aa7a7f8af13e7faec978b92961c840b749ca51790a262c6db0983816288a2ac3a8c914492983a7c22e9f28522b77d84795e5289713db8a3d4b8f844a3df71741deeb9)))
(br 130
(br 123
(k 5 10 0x9325d86329323798a5554f2644eb0d2b2111e6196efb)
(br 144
(k 8 15 0x49c615b95f330ffacaaac545445d3a2662a62ab41855b9d12a11736933312e58a2b25cadc992bd2f8ad34a393ea8a52314d32bc799fe2c8caaeaa4951769f4c95134c69aa34916654b14b90b2b5a5a0ff51a39e731466664c4aaa634756c62a329893e4eccc62c544c49f999feadaee2e0851649f25d523e92a9d15293a2a5cca42cc9d2a52e7f95ec561c1c1fe9527c3ea224c863514ea12328c254a325c81034d4ecc5952bb0904da92b74e95a0ff41e9a9d4b6b25c840d3662548ff4b6135b15a2548b2bd3a54d1d8a15a27d3a4c5530714f5ba5e52d3e5dc9e6725)
(br 129
(k 7 12 0x81316124494388d44a10446cf2f4dd6f332869b91187ca49296a02dd3b3762d44534a12ecb19bc552b7f84e54d6293a93a8b5109d4f95e9bcce2f19006ebe8aa8ecda6f2f5b83795e259394fcce2e4961f1322a0849fd574ecbc1ed3b272d56efb)
(k 8 18 0x11b7da26b13141fd52454bb4b9194fc1caf0a3ce5f65d98a4662a0c5cb977199b9159888dc560e96a4aff09f23288ced4f57d1324a98d1c24c84c553d51cbb2d62692cbd6e2534f424444c59e9114e6532587911424c5464b17f894933152d52d0a95aa673183cac4f931514394ad098c83f27e2610e9f28caf2a2a4830d1632aea752d272790e2b50ca5a92a4eaa45a9522b49d0b29f41c4eabe322bc5b93e5787e1b0ce27330a8cc58d4753d5255d4b53a4c56a54857a14b52a673475889525a9f42442465a889d9ec644ad3926d2d4fa5e26d1e4ba1f270fb4ad25918e64c45acf4954ce26b7039b2e83d463a4aaa57641c21dfe99c652d1e423a9ec651357a5b3957423b5156e3309629493ec30d6e34d3e34c9f26ca983cc4549432b315394262b17))))
(br 132
(br 123
(k 7 12 0xa6a5b31908d32b5433144bd8a69cad3f8f8f3314ad446267da54c2a568992947e9a2e8889f73544c7545447676798eb5524295d855a26a8fa7e7db0c9abccff62aa46181468f2be3aa7b14ad5490269895a9a3ba54275169a8ca54b145b9a6b92962d9a651ab62717)
(br 127
(k 8 14 0x48440d023f96628d110c5314ac94fb1c4288958ec643eae4275312c59d8c8b32544aa62485574c50754a74ad928b72bd8309559a42871518cc5e3a96b144d92d4960e13b252b2afcb66e15a8cd14514954d2649f32a51a1e061a681314a92cc549194b51d5893a9f0c69d8c5465456464659986d1a3c5192a988b15998a878b8c540c8caa2548b92ccc5b0a231741e571f0a5cdd2d8c9119296d0a958cc62f15)
(br 91
(k 8 18 0x4ecb126292c54bb57c549314ae2692ab225ac590ca44ed8a12a59b1652bca2b1d24a8e8e28c821e06548ea9fa429dc951911d4ee32b110e9da32bb9993b0874aa77211d44ee0eb31133ac0d8a1f6c5037a452a2cc94b32a5314fc62c86523145d90e94a772b173358acbc949335ca2a4cc6b2cd8a5d896a6a8ea96978e62c91d4d5534eccca693ab798abb8c931534b92ae4eabe2526f19c29a7473b58962bf832cc4b4d58a5dcce27170c60ae31a549f498959189ac4c3ba9e8bd3425696aca5e1f65659c94588bab99484ea5a95474b345d8b0f)
(br 131
(k 8 19 0x2b4712e5190378ea3d9e6774895a52b149b1064e95a57462ab5e62eef39d86f97986a9136122b94656226679ab53a811194c4388f2c51d47f43acc2ecfe4d9a68c897a32bb52d334552b798f3af89d57c33a9a760b9256a2bb4a45f1671f4562e04f0fc6197aa63f95eb36282a4872541dd5356ebb4b8bb14f33788aa56f33d8474a94a8be3b93ac5618439c51110a569e7210e32b0c5908e23caa48149a5ca0852e4b0324ca693a8e95b2197a629d8929f51d0c1a264babb31495213ea5b2917252e4b330fb4c5135cc566a0c38b8bb97c7c96afaa8a4b3345632122b115c930fabb2153623e99a2a4ec644bd3a899138a89b3fab5529f)
(k 8 15 0xb91a6308d654c7c0c31d5492a5c91d4b54645823cca3f1657719116ad454090a0c81bfa231f11f40a631910e2fac5354555a3ea7425a8ed6c96aed6f62856d4c96c84b14be6613a5918a8ca1c3f1bc5cca6268a826d728c90eb12b44da74187174bd8aa1a3248c26d5a9d2c5030305cc65624b93a3fa7c236a530c8f25cb92158a3facc0f2c51ad214b88f8b84eab622a98fabc24b515d8c5aba3e30e6e2469da231f4641e75192a3e94c8462a3a56a33354b890aea96a6ab7b14b127e2f0f)))))
(br 123
(k 7 12 0x20e9d0fb5b95e23e89a46433d2431d135486763aa2e1354996e8e9fc5145df689ab4aeaa23aabe99848d45399a899a7f3b8e85ca3c89a6661adc9713aa2c7e2e41c43a7696b0d3345c2a4bb28e2e49a9f1390a544ea820b7274e4d38b952498ad28447abe69847a5f535cd135bc5df68b)
(br 125
(k 8 17 0x224ad8a9769f942b325409eca43bced4649987352cd03a39152c51f2ecb344c2262a4ea347104ed14b18a922d3061a2c645daa62e1a68c9522a55358977170d38b976b37f83e986244a154d44548ce5d93b1583a7c129a7cd66628a9d474b113a4f9633597854cf4948a2951a654ac52f1259497658a3303879fe0bc44c634e9aca9a5ea5a4689aec1b56209d36ac62a8b1fe8aa1e2e12a22d62a959adc13aafa3471464a909d4567a54d3b9284f19e3eff8b8c350d2f226a9986ad977172cd6e8f)
(br 129
(k 7 13 0x2dc439524a93f0715a50a3248c5ca5946899138c942125aea5a8b91661add2b2951c5caaa2e44394f2ce2f2f25f33287299284fa55472bcb9899138caec13a96c5d3e3795e0faad83850a74b58cac42cf2f4b42cd0533928a0c1d4748cffa4a86287255265715)
(k 8 16 0x2933d44c5d2f0de569732121e4f8b559952bb0871a654a8f4153cc3908a92ccc326c2c4894f966d38b917476571f1524a8588baa98eea95267a13b57d4f56e8b174ae3f1904695b15047d2f43a24e24695eb515b214b8ad464af24d4a295421725691203d9e9f4929732d5d9e49a88bace58a5ab95544b652a190a4426a48cbd123f861588546429a9fcc3579771514a5d890a6a8bd6d2f568fe8c86d2c5213ea753e1e490a263ca4d190c21ac7f50a32898f29d2ecb154839ac44890e0fa9f3caec2cd76971763fa3e99a2e4f94245c4fccd2d5895a61a74186379a56d474915baa52b07)))))))))
(br 124
(br 125
(br 103
(br 93
(k 7 14 0x4644c91746467835ac9318cbd12a4983fa64389152212f3584ab418d0e0c73549a3222449a34472452e22681234bd4cad44384bd4755d0e3b8b63fa4444a2e97568914a91eb70e23c8fe358de478a3c4c2f232464832f43c929b4ee18c0daa639a3e2ea9)
(br 90
(k 7 17 0x2e66248a5c8129c498b64b90ead09143d123295a44c8f40a1a3c942b71491954f488ceaa8d6878ee0e636906ad49986469164798c47925bca6e13ca10891b4ee9345c5694244a8aa723e261d4f22245096ead82aa4b48932a5422e5028a9134bd2d878568c6892a489986ab19)
(k 8 17 0x1e49a93544c244d612b9254c5284c32142b60a4aa9c1842b4f2a12158abd22a454a12555ab70da5158a1e5865c89fa4ca12552f4f4990954c4ee8c894d15319e8f48c90d62abe4c9d61e3146292b0d134b723672234a1224771542a855426064f4951e4e6970ee889114b94246a4c3bb0c89a0a4a92e46a9d5a45c5ac794ba2e5511725cf217a0ac3097a4c2330d2e89ac6b94faa421e9cabe635b899cf48d5484556ea11c450aa57a4c87905ba5eaa4195250a24988956d53441a5a84c9444e662092f4c51f9c8b745c8d43d1f96cf44c622929fe8bbb489843b0d134cca79ec555a11256a5c7691c4256e8b88f130ad96a557291)))
(br 99
(k 8 18 0x13e5ba1a99aec2dd4a47d5aa296aed13f8b9fec509f1bd53a3917c187f98eb62ba6622496a2a7fc663e0e6ad2ccfe23f174cd764558a084aa3154663f3b2ed530a18a9225e96a7697662bfc629dab74deb2870a142869c5c9f48840e3e99a6f5109120e2e7fb4d524b45053320d5227e5a4092227d7a244972a55abb0ff5b95aed0a154b14f22b48925c9f23f2d214a131448a869a9338fc550f3d053af67e51c1ac5ba3af71f4f8ae4389f1194c52954aed1f10ac58b84a67256a6647a2f4f2ec9f5bc4c8b8177155babea52f4a9277350972dc912a62f314487fa2ebb0fe4b912548a9b0c54a75688baeca90a9266468ba9e1a0f2712b45a96e5854aa188fa5cff2d55a8907f3b532830892dd5aa98cb345b90e4794e4b456aed1553c4e69e3eb162f05)
(br 127
(br 98
(k 5 12 0x505464aaa4a12048488aa8ca529cc2454e24294240859d1da68722ab7)
(k 8 20 0x2a29109150d6d2dc8596a6a8cb3417a439f916a91424c88d46546358a2cf448a1ca34653e292369e48b97acd12235a1d6e2b70f2b739478632f466ab58129292a368ca1c92a468f2968ca7d262cc672e48d91ba6adc5099a4c9225ba1c52e6e8f3f85861a56a368cb342470e3fa1c47a8d4f1508ba8d124bccd11a131aea323c94246ab4c6a32449f0c659a4d0e549172448ba7d1e2b4cd050ab54648a1ca93f8b31673d584ad4649f53c7c52869c5d1b4645094b1533566434a14656a5c892a1a539429122ea1a5e9f5b898a1a8b9358aa4445519234b74394eb556bb4224952e487a1a5ca467fa893f4bd2357e6a48d1f1462a72d4951f438b52054e2cd3f174544c9260a347c5d1f4550f578c89552c5193ea7548a9c455b425233b515063918a71743d6ebb))
(br 91
(k 8 16 0x1db4f1da35952ada7c13e8da06a9d1c4344dda911daad04796c8b4884aa0a54d1d1356d3e56a9c29ebe14f9ea0b2352d134f86690d1ebb29ec52269293984a320a127d4788a2610e2e9176888ce51727d5a445170cd388a94a90556a4a8c9e424d525690c0a543a24714648188a0a15ab3c0c4314e2f2d24a98a53095d856c258b2f050bb4a74895a089d7c6d76a12913165f37091ba96a5494216a9cd1d1946c28b292f4cd2532da39314b55b4de2f3d538da0db2d45d131612254f89a33298a92f2544665e8aa2e949e42bcb5095d85e92a84a5c8b2058b0f)
(br 135
(k 8 16 0x4a4d34f44726a548508dea9629a7470b3bbb1e458ae2cc8ba3a5c630b346e8e7f0a914654cf4cd9f8424cb1f4b6ce152cd2856606f24c1b1fcf247d1566acca31358f98b6712a0ea7919d1962c0d2ec30570bd8a378f6314cd2a44899a5cd3f4dd7b9e9bc7b53c5c122711fd4e16aa78b97649a3c2969da3783315374f52681a872f0b92a4bd4b8ee2b96625b7752ca892254d1e3e135b0a7a54a5a94d1c172569fe8ec38a81c4b33b9734709340d43a39034beee84a5d5f5d812b3d2e60645566bb8b83f952c322cad2ecb334d4e9f)
(k 7 17 0x8a97248d445c82ec6e4b9c44f63e5696d5f44aa42a4b95d9db1914776952d30ce69a36488c534c152336331321c7328d766998a6f1ec17d528cb0e7e2eca92d4911ecc3478a92ec9cc4cb334d3e4c4a1494a91764393e66d845d8cd214a12049133891a2ea94d5514467e96cf45499a5a82618649994b527af60cf3f4552d8b93ead0b52ee7ebd9664fc663ea7))))))
(br 140
(br 99
(k 8 17 0x4ca2f1f1364c942c5132ed021d26614463e76ad4af07e8ff1f264aa91250a0a69936a72a26991e8fc55522851f22c993b55e9f19a4b93e11a89284b58a882c8cff27d4e0814192e50aa425cf66d4558a2d489455daad0593f4c23354e5145154a9292e61227115a846a5ca75698a01f3889662c5c628ab1f184038d468a7990a268a87f9c43566a34428c283246b192705061448ca56ad5320f2991bc934c46b06b2945544a1a56a343f50d30a2256ad448e2f05548832d51f4fd330835148799c5c45d1f90ab3034141be2e97c4c598839d896a5eb529e3e998c547e4681a2682d8c4c93d3b4fd628e22d4872255b8d40aec07f57a665696a548adc0a855150456c862a2bd418993d2431309f21ca75295a4ca4648d135a8814baec7ea5ec58b8918fe89a9d2f0a6d454544d5297b166ef3)
(br 103
(br 126
(k 5 9 0x79136102972e56a54aec30d2e46ae225c8d5c5725d92a9f0b54a63ef3)
(br 90
(k 7 15 0x87318b781a5e4b916a107fa1eb25cc4423effa5cc44347687a3aa3d46539524c8349328156821eda3295b2d555124455516d735103d2b6a20eb5950a2224a2e9daa1544569e63115286c44613484cec313415736903c90d34972632a5422e6a3151311d52d44a2225687cb54345)
(k 8 16 0x14b6051110f0357a842bc9750ab421e9712e8113e8d2b5720ed46aeca7172ad4c843e2e2b50f9babc3b54256916b722ebb3cc8446853c84711161c57651a827911f4355e539853212baba6e5ba1e45abcad0ed43a7c184ba379da07a655c9465396e56a5d431507956898ab58a308614684b8f2ad43c46aee7a1e41512a3a8ca8d12ead062a631730d5a11a55878224de8d5dcf456d9490aea98d541e6b21e67a99c34569767993381c16a229a9dc3c56a772f10d10d50b0cc52b52e226af22d1b538bb5bd64494c335a2682ae45e4e246a1a0554b96e53972af5d5436d8a8af1ac2058a7923d050ea7993e1d49f5c82dc5d7644c4aaed6e8d2fa5d1118788d5dcf68aa9)))
(br 127
(k 8 17 0x2a4a34fc5d370ad4ad6a2d4cd27cad8ba1caf1fc1325cd2c57a5e5192a4ca1429659b8c8490b353e0b7a5ade874bc8f0b54ca42cd14b8ba8e564855aed43c2e2891c4ed19ca121eae5b83b506712d41e6b254a6e2a94aa10509fced9bc855a5452d2841dd4b49cdc549fc61a96af29a5096a44ade1f1522eab8a34848b8eea9958c3265210a31e53f5495b57c5cb7878349e4a956b1447d4b1464a8af54ca33596a0692b95e83234b519d022fb2127a90ae2a92d6628f8b8471da19c66966519bc3726235a6491966ed8ba353e3f87e95a66c5d2506f16d638fafe41a645fe2e810598da61445125683f224ad40ad50e07340e2e43a342a6a2b53b56ebb0da4a99a21e5da54ad548b338838b34a5264ad448ad1448540854ade96cf5150852a63e76cac9f5082472b8fa2a7545c456b250a1c8fa2256b356aa7)
(br 135
(k 8 20 0x242a1224a2b1a9ba769aaa42b66254b349690a5a946668686eeb5b0c8b4f8c3478b522d6e13d54d1551226b51125166206331ba8d24cb354f2906b30c86a422a5425982ff4197d8d6b11cc39ba4c4be6e7f4b95e52d2b0fe6195a49dac9499a4996a56cbd6e4d52d4f449932449433b27c548fec32dd4f1512f5653b4c49929e9a2822ce2f4d90aca24c5556aaa8691714f4ee2e5bc85599688ba8cb729d6a4bccd3cc3c92a131486b77d15266c453e4bafe5bc5c4ecad469e6a79e8a5a5ea2d44714b65213297a5cb74847996ea72d62abb19aa8a7a538b318e6e0b3bb93d28c51b35123fa6e971524ba9d8614e9b9772124296cf5e71f1172b52e97aaa9e94ea284f5869796e611e65396ea18a851a1479264b922e5b8a9539b452ab4a6cf642c5)
(br 91
(k 7 13 0x454ad22a49abe5696b13050c54c58dcac8a95ebb1215da2b230529e498a15422cc71448850d32faa41126f5490a4ab354e4cc34e6676aa296a9e563b4a93355a295312d48f09f358b59891e890fd15b21468895aaa57623425d76fd2b58b170579da50a4a5ac54c556866bb53d4a4b8b162f37)
(k 8 16 0xa92aa95b3466952fd0a334ca1214cd59a4256bb4484cd5c8cd4c80f2590f502a524690a643886d90ae4908f2a9468a8c8e0abb27a2269e9e6a1205fa5695b2b4819094b0a190aa2aa9fa409729f16aad768aca2ea121a4ac87205fa8aa0c6712b7e9d454bcc8a8daad050b0d2345c7ed553e56bb63e07948532971574ca1ca7856c0cb31e71f90a567e83898a549e45cbf454a429521d1a48c4a91a631bc8741a0b175d88730c9f554f32ec833fabc254a333646485237989ebcc579e6c348d2e57ca948c485757ea2a54bcc9f5095f1ec873cd6a9b92d4c5451524cb341527b7ea52a699a76c4d050de18a549befa578a91586f254cd2252e2be0a0de892a56a09918a34af1ac814150ebb14d9894aa28fd098cb50aa14867a242abcf6265abcc0854b532529028d5d916549869f13125d6d5499a204cd5aab62ea7))))))
(br 143
(br 90
(br 77
(k 7 14 0x959065d922892a448ab443a2a455ee7695ea108b9fa89cc51256a1a29c1f482128f30d4c4ad16d228d043cc4a5449322f542a30c72ed120a197b1c8f1bd263d95e5391320c7ecce2e50d8324dfe18eed25c8f4bcaf91c442632f3b5ee4b83d9d55eb9)
(k 8 16 0x15b5f43a6e98a8d1109357c7943a266193751b3d0f17221d4f28d9eaf0bb51a4af731c1ef552568dcb4a8cd5120ed44a6a31ea331131188c7112622c8728aa4414f3509543aeaa2a6a5a815684b6822975d88a2459ae25762240ab44c5374489b35928812644d2a252cbb40932ad8688adb52509724caf7b99b2b05b2cd2e52a245d9ee4bab5728d2ba8889a8a94a5ea124884dcaea30e63da9c24c7b889229714e4b8f6c756875545254d429a2697887a26ad94d2f9aa266209a2e91a4bc3d4ad1e56bdcff2128da26cf5c84ce4a8aaf424c7b4b98ead5084e62b2b08f33ea2889421855b1a4cf444a0e76c26512eb914e2cd8e1ef874bab61aa912b40a6e34ac248c4ad4fa5c449bc6c91c4d124444dd2d51a2349095d2e2289cc54228c9da6e79bdc972bccf5c9290958f51e4b8a163d2cb8aa32d4de1afd))
(br 135
(k 8 17 0x7f0fa4c861a36a928d122a43f49a7c0ae41a7ec7b3d463d8fe5992679cdc8f0a1314f28d95e4c459a1a5098a794dc7d46c6798aafa08544caa3284cd12a66a1b1b038a24a19e854db4a51f58a790a350cfe9a99f2d0a92058aaf619155550d1313152d2a8c58d95e2b4f3210fe4acc3284f28da5a44a8c2a8f28db353215aa325456ab2a192b4d4852d84a5c6282b4b9a8a34578ad67cd479b16828499c79846c9ec324ccf3cece212953351112c54bccbda4d6607159ebec363d831ec932aacf4ee5609366946892bc4c59a19eaf54a545492248e564ac341e73142926a8a2ac513f24d527993ead46859abc9730cc54542552b57a428da2aa904aa42c35491a3fa4542a70bd8f25093c633f8ce4794e29c3f94e4ef1e4f0bd9f4990bd5e4997a5d98c5091f3f79858e9eb5aae14dafa5e960ae9eabcc76714653cfd86f7)
(br 80
(br 150
(k 7 15 0xcf1e6f719e44a8c3dcea3dd5a529e440d0d295815798e5c828cf476cac6515e532b4a748881a1a8babc7691267a4536112911fc2262f3119e3fc84aa0539ef1740e7a40e56af2f4c233cad294f35f0a34391e4f8c34bdee538cf40d2e63d0c27a51a9cf761a664cd5b26d2b1d457bb4528a4a5522a71da898b8b8a4694a9a1e692ed818ff2ce90d1ca4ca636fd)
(k 8 16 0x222a09473f4bc5855918b49b6a82a1c5411557986910714552b8b8c69dac679d8589296aeca67a98bf453946ba892b1c4f43d28cf33fa9ec7390f72b53d86a624fc6b4be2e4f45e98e56a6d432364c69a2561a2bd3f3dd59585a95b67aa927a5eca56061a3ea62a1a167229c9e90ac518a67a827bd7d4310a26d22a1bb6420cf5798e5297263126418ada7a9cdc420e4a9ea7361b68d251d7299aa4294b94195ac51ee8dd0e2a3b53329c314a71d49b579179f9ef39057bb457c5ca722ea99e8ca5e912913cdfb37))
(br 75
(k 8 15 0x9540c2e5fa893b49eaa47e88d11d093f49b5d830d2aa92e52f62abc2bc8543457aa2fd163184adb3c252a22f0924c455199aa719a12739126cd3f4f284b1c2b56d4951a4d8fe448ed6385997a5c92a8d2821e563a8cf44cab495ace6797263a6e1a26e3618e4f8ad2e51a4da44525329ea9a7127aa78ad4f54fa194f9ad040e30d22549a8dc62a04ad46db0d2e42554a5997a2466f5ccf44f4b9668c236a2a892069585691d3c53ab44492a5e95a579724cd9e9b8b88bb3c4f98743848951949e85b1c512959363b56633d033b55e519eeb9027d22bb1e4c34a8a8a43175ca95fb2d)
(k 7 14 0x51caeaf0c59caa22e9fa5499ac71326692a2b5114c495549133cc9540a9c2ecad8b8c5578fe15a9f20c893cc7b3147fa38a0902889fa790fb13112cd6387ea2b13564953354e5b0af244fd3c9354562629cd64a8b9669c42724abb4c5578669fa8ac5c5699b3f5389344ccd4bd8f37)))))
(br 137
(br 105
(k 8 15 0x12516e44a7a86c3c9c8b4c953997b1c48cde4f99355d6fa386f2149f9f8a526448a56875796a14719cdf6b4fc9f2cc4b99857ca53d13d3f2be828458962bd8ca38ae524362ab70a3a156654a7e1e27a99c5c5162ea3a7d3763a9c29e9e28f170a3d062e3fc8c8f29cea0dea718d2f95a1ec5142425229589795e223555aa44378c697cac224f6258c626285285662423b9845757a7e2eed1394389c9bcb553a562944487b2f94e2729fa84fe47a445ca52aba62c7a7ebb8a7a2e8f0f22e31cad6ef7)
(br 90
(br 136
(k 6 16 0x2266abda867eaf2a7a2ecf31d2f086adcfd2e59e29ccf8ba5f330afa250d2856eed28e58d529a844a1b315da4af706faf8ad4d59e28a81b3e4a9598e10d3dabf334962f4b25e3f5db23)
(k 8 15 0x2b4999ee8485bd2d23928cf5ca250d212ed17667952448fa1f64a33d7228a8912f4cd2544ab45491ab94347e9727508d3f59eed40d040a9a0e1c693b61a17aa950d1211f415c9843de6a0b34176a2a1478aa734125e8bc8e4a26c752b445cea0fb4130e1c2ca526922eed868aa91ea4932cf26c7b9367eabd729117a257414943aa5787868c756863a5e7ba1f154a476abaa2d541f55521c5d488ce56a47250ed8aa530d5b88f2d2a9adc24d22568eac72bd36435154e5faa11325c9421527e9369194c67a2e919a4ea4e45b9dd2b308bab3c33ebf3318f4748c556ea459a51243c19d425cd94aea256f1d451e1e3abdcafa87330412cd5d4147ba7ecd2f512bba28a930a6194856a561dc895151a7eb3c7b94b56a1a2154b50a6eb728f1748dda33d3950c6797729137a08a15ba2e91bb65f31))
(br 130
(k 8 17 0xb9254ad1e4cd31c448b24cac286a4a43cb733d724cd59172acc5499a5309514fd22acd388cd424b90b98ba1e31a5e5b4cd2e68e6f22a4e5153f68e09f97a5295c3d7357f06a98b937e3c43cc794a5e92daca34125e92892aa479254ad678fd4e67a4f4fd998a962a0445d0f5ed43037a54715791245d155222d3366843d3794a66bd53612133a3b3dfb3111727d4b1170f3cc2aa62a6a7a1fd1786ce4baab429c894f88bb3c57a9ceb455484f6824594ea915a3149b2dedaaf10ac78a8958b22be664fc5d31455faa1)
(br 135
(k 8 17 0x23cb31c42bd22334e22a53d40ae43896689146c515e66a360b72cd9b31448e2409222f61a454391358d1d489568bb62a9c548f724d7207aa94a848c54755698a8b0ad2e55f4899a7d19e315153cd4e2254333cee29e959726f12dee991128a8f733d32224f745a1219e79a3691c2494b358714391c544c89391dae1a29a86a2b411093893321629213cd23044aaf2f8aa43419e9e419eb7ba8f7af98a51829b3d4f454f74ad5e236258d27baa4919e6af13e91538af12979bdd1613eaf57cfa33c932bd32a1)
(k 8 17 0xc53b5452a4aea8a8a87f115a095e7d4cced16e9529d2208e48d0448a9cad518989bca713d9994e913ccad54b3cfd19e53952518a783b395552b2b47ebb41d67256a8a908a94882e51b3c4ac53429221d552a75789b2251615a95abc8928acfc3c5c0ea9895b473cd8a97a664e5219488dd1caf15eb72b62ac70fe454b9484ad22a9110d2451537aa59e4e52b4f5214a5e6f714f62a528a91e8482dcfe62ca55e104af0ad50a42c527abb9f8a91c4910af4fef20df7561c86abe7abb1523ca6e8910d3c98e4854e44ca42ff21af9faed272c512b3cd5e5e96e5049ccc521628c54492115ea7226521faaf1fab92b5daa18b8a11353155e84c545eadcbb3b65f23)))))
(br 134
(br 103
(k 8 16 0x12945d3d03aa52f74ad5256a7b3912b7ba7b15095abd0a2bcbd3c96e11b2b5ee8ba6eb1ae45b8c2a10de3fa652f2d0b0aa4b94ac174f2ad5c52e5b850a0cf35797150d8756d175d853aa4ad25654cc44a5528aa5aa10ea30a05461474dd43aea72a92872d14254a6b1525a799e98d1b4850f236cb52b0f0c23a94279894d453115aa11374fd33a3ac25da367983ed44ed4265741262546568ba2a9aa525bc3c2b53250cb5ee3b499194a115f508825d8754555aa90cafd51ad416eaf30d4221f2946d170d22090a2a92a49662a0ce5692621739bc3e52ac9418dd45522046115ea19865ba84bd04badd42792b46d9688124c7909756aa450add6b05)
(br 135
(br 98
(k 7 14 0x2d731262a09412b4da25cc32a93d1619e94182ca451c8d1bae8b94dd35c6850cc5414d51b2b70213d1e8aab92948dd76d24ad5b3cc50c5e72a928212b94a46a1505464ed234d4b99e84ee2f2b7bc54548ada534109928cc5755192a4ec34e2e9da6a5bcadef09)
(k 8 17 0x30cb7509392b5232d15c9caa434c562bb3438a56599053355113d9b9fd714b91e142388af755b8d32d495ada98c14139488ac5795932cd12257d5266a733d53ca4b89fead8712856e30d3e59d472dc9e9864ccb4ada6f293f850abc570914793294a8c4cb354f150772f4c32bcb713b50d3559ea250a62ad14727741a1cf43bd6e5a02a5ff739dabea3cc4d32dd4b8b94b63ca5dad5f2dd1713b18649a5552b88c3af9a65bdcc3cd3f3b9869ecde521395ba6a98ab49aa86778d97123c9529c4d56aa18d24a8bd5395eff0bd49adc9d946bd9a65bc5e56f705a94e7fab4a1af33d9693b2a34b51d359489f29c07aa9235414794eff9593d51c8493253afe7f0b394f5184a56464ad2965d2314b4ad6652de6255970bd9d91d4454a7aa5dee2e5ac66a0abc8a74a8ff2314c5c56a38a4d6ebb))
(br 127
(k 8 16 0x2a4153514a8febb454c5146ed24a768f78a915919411419e95a3f54330c8f286c73a830ceaaf268af308fef718645946930af5267ac0a2aa796a845491a54496bf4ad26ca93a826cad4396f2b494568a72d48d762569b94c959a42de575b48d263342a50256aaa5d94248bdd47539415644dd3646a869dcb53548e2a272ba84094287a5cad1508d51c8ddab5054a73257b82de5a9898ef752e2e4fa4648cb98a98ad3)
(br 123
(k 8 17 0x4fc69d849f95e9b0b54fd5b111529695f2507554682a395a133aa9e632dce529d8a92de4a51e621865ca629dcf4b726cad15e478b7bfa5c56d36b5968a3aaa56976af56d7f0de5ba3e0a27279cfd6769c5c4a67e57aa6a3abf371da1a682bcd8a264c51d5595fced5c9535d92614e5d98b535b8abd44a150539416763f5511374b185350534b9424da6b2d2a69a92f3715262c14b7579411ed2d133505a69696a438eef329c544ed5ad1cb79fcac4d814c634c65656c5c82a5ac32dc9b57857e7649986ad26cff1b)
(k 8 17 0x27e873349327c3b53d9f9154fd9a15fa89433382c8c69a0a9c95a4f54b0a152902d321251d319ea9651c8c9cc155e52d232b53d4156e1094c48f51a0a66cacad27cf31522a4c56991a4dd2d122b49fa54cf56150898aa56d1f60a9515a5a82dcd317cf4a359c9eaceb0a0a53509337113daf8af46d3f9bac228d6a16bafcccc582d6d4e4e44b96e56cb45b84a96c714f90557c8d3f07ab89721475b2b67eb55d84fb4c34d23579379f8d34fd2c69942954f5db17)))))
(br 105
(k 8 17 0x50d853d53d217996eb1a572f052d8a4ca8521798c525ea396ea195bdc908f74f4b34c521378509533d4a454a6228e8355642c514262bb55e16ef728e7bbb448a9c90cde7e59cf30f78aa8a5bcae5e15e449662bbb44aa9d3f1715e5b9ee628919ac22d17418ea6391750e834716951d42a0a2e91aba9f8abfc554b724d47978b3d1cf75562e4bd1755646574a928f151ee4fc5dfe0af8ac5e5711062bccb79794f04bdc52298a5688cbdee27297bdd1548dff0924251966639214ad8a84a6694a2a10f1531537acc6c0c597c856f7ba36919215bcf74f62f05)
(br 154
(k 5 9 0x2d4112b2a52b598c2503044cbc97c0e969dc4521)
(br 98
(k 6 10 0x12f10656856c854554c5d1b0893095a116ad2355e2f4ad4b98e2b4b954c5498a82b48555749885a3c8aa3e9b6421775d2b51b0bd97cc613050bd2b55d8b93982a5e7f91731cff50c8dd062a4a61323)
(br 161
(k 7 17 0x9b7fa6681c551b08727c4d91e61bdca72367fadd221fcb73c915264a763828ef397a571548452e5ea7c444544905a79b3ca397c0c7bc6d2f2d2c69c92f56e5a28e960a7df559799772f25f03a0810e2dd554758d6b97a76f74ac454cf96bfe224c4b722b37223551317bd2e1207a96bdd594dd098dad422a3ccbd0963a36539154f5ff231094c497c85ee4f9694b5213cd0367a4705)
(br 91
(k 7 13 0x3de2e84d3c488c24091247b3c5785699a362451746d21266c7236a596a8424cbba5895ccd1545d1b7bad44f54b8bc8c8b87bce52d50a43051634acbb4165e8da7e1b4c325b032be2e46d732969fb0dee4ddff7b222a092257a624f5154a52f91821e2e890ff48d1b44cc48d9ee84a444259e8119eaf5a8a09732d2a5095760a2464fc5d1141458e6e7ba3691c5545082c0d9e768d661a467babd436d)
(k 8 15 0x4bdee53c54af40c0c3214bd4b425ee94a7b050977b87bc551197a7e4794e15af729d378bad45786f4dd6aff11e98848c5d114bd453fc8b9feb0c55099187bc5d0315b154e52319e76912a318e48932454f75794a7950852d2e5d94f17425030933cc8b2254291a96b0c556a17667cb55d263098294520c1e4f757897bdcc745d06b0c54f346d031ee3dc81556127f884b3e068aa362527bc5d03a0ad42ee2e8da1214288c5d2f31e2a94c8c4c6128ba82b4c15536d)))))))))))
(br 132
(br 92
(br 90
(k 7 14 0x8aaa49b97646526a31532f41482a5c1fe79a3dfa568ed12676a3e1a618c3102478ea76c35138bbdc499ef070569331944d0205f415133dd3f49ab47ba26fd22d522a60608f24d52f74661acf0754d88e25ea592e818c9fa3f48b1d4994359e21a753f46b33deeaf)
(br 105
(k 8 16 0x15a4dc7d1354c25a3cab51f26dff0d0a34bc9b27688aa2adaec8486a32b28ce8f8a93ce2a2ba4dc84a90935493652c35ee8f41d171074ac811ee8b4e65e4a50d25e818f88fbde2e0a5204c249cad335fc4a662b3c1d1757de63da46970fb5ea1a45c4352b4a88b5296729588ad4a53943d1321e83a272125283aee89aa72b4342b61a4bc5dee12e2f8fe49ab424d527525f2b23e2ab70a93d96e4088ba44379e69b06f4ad064da5562af)
(br 75
(br 130
(k 5 8 0x98db58950c4ae86c4adaf714390a530f0cf3162e97a9a8ac64979eefb)
(br 81
(k 6 10 0x3b4ca44c7c768d644c64a921a9d90d4649b96661926c5a892f48455e7691c35179489dcad214463f0f21e8b90d619f6f7)
(br 123
(k 5 10 0x88c944ed520a5549de530d4ac9da57171871f242a9a3e95a2e2731786cb415b11a9a1afb)
(k 8 16 0xc58ba531f44525027d12b2b3cbb3162e15f4ad1f86a05db190cf4ee3e57a525ba1a466eea1a4b2310d2cc8121a92b16a20fea0c365267a3f0f21e47e52fb0bd2dd9e629768784fc5ca92ce32126a950c7f8f9199285e9371f50c62c9476966103174d65a56c644653522d9e9296f2303e97b712dd3e4897627d5afb24a5d95a67a2e96a6b0f3c91919e76cd447d9e949e70321f1719e8f93662af447c62c957a56a32a92ecbc919021fb1f4d440aeb1922f2376a1e12f8c883989444115e549869162848cf37ea1e978fe9f1e691a2e7b5da544d5118399e8b8b8b154150d298f8bb252b0b153125e88c945455f4ae530d47e1e21ecf2ecc50c340d9e40cc38fa6643d8b1715a4dd9e99bce3250c56a562552987aca99c364721))))
(br 125
(k 6 11 0x1525ea4c8f15e6ecf0ad88a5e152935ea1af727c8fa2a4bd5f5d9168c9fa4bc0709d522a5ef0703fa7d0316d62454cf3dd5a1fa792b43ca0f150ad1bd1686bdc3ca5e4a96d52b7)
(k 8 18 0x23e45a2a768ce1665740d3f19d77370a38fab65d9db170ff23aae24297c5cf3588ee45c773dabc09e81a8c8922d332a62e9f11740a069784727d5ecf0909e63e2c5153ccbb57c1c0ca931bc6d54932589460de79a54a3176811ed5e24ca56791f4f82af0d3dd8aa195292a232b25ab7a3f19478549e61864295bdd3525e9ab143e97b2916e2bd8a5d8a524dee27d9e22ef728cb115e28ca771102952535b958589e65bbdccf56c34499865997618af32cd5e102bb4fc1c90935254c5175712a4b32f52b19e91aae95c365297c4c4dd078699e5d5354852d62c64678f74ae2291c7cf30f26e4bd6e15237a6c6527c5b95f338ba1e17a56aa4485ef4309990b145352954ade4a0bb8bccd5b1338ba62a1ab54d4563305)))))
(br 88
(br 90
(br 134
(k 7 15 0x232af28ca933c3ccffbc90e95a921c88e24c87294c78ca9c4088784ca447b730f29b90a3590252c650354840c64c731a3c548da9b08b8f4d246c7303d1359e7dc645341d4e07a8caa4549ccaf4788b43898a36c709aa91b53201d548c795881644c78ca3d075292d4d9c4aa84990471408291a45398899aa239a2b178d86d1ee8b10c93082288f2918385eb4d03328a747cf71fe8b40d367d)
(k 8 13 0x839f51f1221cd020e8da06d339225da4c9944b1c4d9a634cbb3f49d63a1e07d3aa0e9b4d50f5399ebd14e16c88e755b7e8daa918eb184eb1d7687952710aa348a755421aaa3536b0a2e68b31d1f117b8cc49a18e47d4d693cc63a0ca312dda30aa0c5c8ea565562e63aa5fa4c49d0419cede8b1e60c735204452957614abb3ce2ac70cf31dfa1f61d13647c9b2ed563aa91078a88f3ed4399a3f03388bb17c1d4855199e5dc7d8b06d4c9435e51d47c8ed067629247902acbb443c76a2c70c729c63ccc44932cf8ea2aa940ccb19))
(br 105
(br 140
(k 8 19 0xaf16ea7a5641bb51f22e97a0e32b1f259f6534fd27c76a3e8793b99c5c16f2f555133f5da82cac9dae6a88fd9890f41c91cdeb30d308ad4acf324c879e6a7256872dce76f12f7696626d7328cb756a26449fa26a7ea1a7db1d8a1357fa2eed56ca33ec9ba5691a5e8b9f71f1fa8995ec542856b0a628919ad312b5734a895d696dc891d82a27170ed97a2696cac55d515ce2eb5aa6798c721dfe87c34c213e35a3e62c5d0f26aff2ace453a664de3e13f1712aa486a7dc7c7fd6c2be3f2b31453accea0b3279b447e1a5993e7f0a3184daaf0a7c5d3e599e6a22b44a9d49f5bd2c116ad5ba5653a3e5789795eb747d3e20d3527c9305694e6d458ca43912a525f1363c549d96e9ba0e8789f43de62668fd95358b8a712f8ba469b9f73313e1d50d45d2a62c7e3a47e9aa9)
(br 134
(k 8 15 0x3dc5cff3cd0f1fe8784e9315e36952a31feb3027c9514902a731e4622a27dda6108b4f95f5328c22cb3a9ccc3089f51c7e2e2635748d172de1e2dcc721d533cdee10e5babe6f2b13357abe8784aa6299ca56e2beb5d4d7f47e2e4551f7fc1c4a94a3994e4089f499150d51651845a4ca7076a2e2e87a3e3fa7c0a53e5292ac730863a2ca329c4b5eea085699add221157fa1e8ba7ca3146913cab4c1ad6919520879bbfc6f24d2327c3794e179e64393e7fc5ea69b)
(br 98
(k 7 13 0x4b41bfd663db1ca32564d9468dabc918a94998ea70ad2962a549664393605e3f936952a55e3cdee24d4f070b37f9ee458f64994efb1351461aa452b246caafe958ba752b62e22f394acad43c4b48e5f13)
(k 8 16 0x6b4ce5a28824a732d32adeae8f4459cc8f9533ec910ae9646d05399b41ef1f3b4c62462685091c7eaa82a66a9296297557b8712ce2a0a31862e3fa7c7f888aaa6d1e4614fb1ca78f830a2a87a7c7b0fe8a93e87add2f898ff7dab4829154ccf748caaa831f958a32986397a932645ba9d0f8388b27c4faf4914d87ba5f2b0fdaaada5ea5b073ec536467e9da48d173ed0f96c7d2a13e459272b29a879fb0714c4595e9b06f44e56a7ae68392b45e1e79a5487bece210b5d254ed2a447c4d5ad3336a2a47dda245fa122c743d075ed048791583a3e7dcb44890a2e8854a97a549448ba1e7f9ef0544915244998158f8b631df689cb41268b53a827f93e0fa9f2558e5551318d222a8f47bc155b31))))
(br 130
(k 7 15 0x19e2aea6a22b5cce2f311293ab150f0cf15b1743d8a7909f2dcc75691748471225fa166408daad4e89799ebdbcd0319f6b0a940d6f6293a5688b3159e8abfc454cf9b98e8b881a568babeeea1c8cc887e934184cd5b20c9f8b9fe5d89cc5cbb67bf52f1524a89a5d8b5aa7174be662a46d67c74df191374b53b7fa6648d5b46d373dd8e224c753cad5e853e9263b16ba46606fb)
(br 125
(k 8 18 0x7108b83a7c7f07d50d3e9b8992751b27d434fc8b2edfec725ef726231e328f0bd40d1911d764593e7bb3c2328f2ed376399f230b733c504bd3f4fa414b662178cf3dd8a3fc2dcfd1fc694893354a54474da3f56925463d5499489f449a1e97b160e1b4bd04fc45237e97a368bd8a8ff96cc42dc93488c754b15121c43161aa72dcfd23a5bb1cbb28e326f0da4891d548c733cf743c4a4c79d9ff078683f99e919fea1c356d0a45506d638aa715688f8daa31fe8395aa71fe53b1cf733d8a22610e99224da2ab1c2370d53859c758ea913ea38c99423333594c547d8e21b376780cfb893f3b46e3287aa33515263c8d370892ccc52f62a87cb51f7f854b149a953195365e4d62216ec733c071549233b1235383c365279)
(k 8 20 0x27c8b22e59952c503d388291fc713287156896bccb783c345b95a434ad5d8ad3cd1367a3f191ee67a4604f5492a59a3caf33c3dd177f8c694926918c51c59e4fcac4fab61a26286a7c79abe0e21c8f2547fa3e9bae623ce681a2ac72144bd8e9fa1ea90f35788e3f8de8b89d4383d9e6ed3fc6f63811f2f799fec727c81c1c4bd5e4f9fe8a8e64ea1c977f18e4f916484c72055e2582bd025998ebb1cd154e90b6922e9b86505713c7f56a3647a648b2761997645a549d24d8e25ab32043fc6d40cbb4ab1c4ac1c9d4393e06b38a7c32a3c485174ae5e13e54ced9322d8e9518e54a1e1b51b5a4e29d579842b91f1d43f628ce2586f578ff3150e2a441194af21d154fa8c439366284f852ad3f461194c5518fe26e8aa8c71459762631740d5523c8b4eb3e3283)))))
(br 72
(br 105
(br 118
(k 6 12 0x4c4f729c9515a812d49f08120ca732a823c88f12aaf6296e0f7172dc309265bb3aff1ee8d9fc3d8c649c7d5a0ef4b47c42bdd6b0d06f2be2e8f9179193e4ae5f13)
(k 8 20 0x9f17a7ea24650b7869c48393e8990e5b8954851327e2e15e4fa1e21d6f0d4c4992d652a7063a4d2e37913254992950d28d3e478fe18e9327d4e2055f1f21a3891201e8755be1e82288caadc342deaa95225525193212ea3224b75e9550e67925a29cb725d4a2223f45eaa89984226bd2965a3ca255a434bd0478a738d45291661a56912a912986912855abdc0f287579267b8968d2af23c97057a1c8323c8996a95691e425629579d49b28c7b4a86f2949321aae865968da3eabd8e24c874585294e4ba26c714e8b24d5a24a931d47b47c9089528cf7aa8b088abc9f6f7bec743dd13c38d211e4bbdc5344ca3528ea4992b0d12e3d8a749ab55225cff24ca32a57ac5))
(br 90
(k 8 16 0xc71353dd8eed1db2d136bd05ba2f6d9a8978a6b7a697a4d9f4fd18e448b27109194dfaa907fbec3547c7dadc7b0715d93699638c725f350eeb726c8b8187da26b73b50214d1c841aee2af71ac97a63130d68954ab421d9e2ed29638f7176ad0f721ee29da241169d1d48f224cf9996d5351d94a2b035b84b58e45cbd4b3dd361164190e9d1f47b8ba9b2657a1acf70aa328ba98a2a89912ad54c945e91e047a05526b1c4ad15a9314e49a3f15256a0838d24bda88d22954e498e4549360f531524b8c54fd634e226c713e9d41e8a9c5c933b9165eca422ce24d96e27e77a5bb5ee2bc49ab41ad8e458ea539c45382fbb5152bd5ab70839dcbd94bf50e48cb745d351028fbb59d40e270d)
(br 125
(k 8 20 0x246679eec54c4be95b2509d929329884bb14b74c40c37bd057d4bd716292b1d0c5329554bab44c512fd54cd4549464a88fcbc3d2553e1768724ca327c14c7b1dc8b5693eb73f4f212f48d5ac527c56876b70fd62a4a56a52a94b89a93a8728cfd2a50715251a5d06bd1077b8aa8c652aae9bbdca756e1e47976998f74cd6e4f8b0a6ec327c52cc34de1eb710f6190e4f8bb9fa6707949254c52d13754543a5947157f91591c34978fe4bd52a4a3e62852e6a54a7e0e15a2b58a316524ecbccf5bc0c5b94a2368ed453313f1f13ea8ca48fa52bac45314a9334d4874fd1f8988eadc6520deec7)
(br 135
(k 8 19 0x434498ba34ab49d08695a42bdc7b9ad52388fe294869aca36293aaf011e1aa9629863f8954e8955da3c19c775e9eecf0f76199e91c7c13a3fbdcbb57c1c15a4498b2554a3e585071768fc8cf386862ab4a95e848d8a5555aa90f72555a94946bd062b2659e469315294bcc7bc7c34ee4352514e23f234d52d4ed8a5d8f65ba548697a2564688a8cf706592a632f9590d28c9522451c7ccf4f8a92ecc52de2e9744c8394d2b4bd0bd22d6e2a8fef756ca697b2947e4a0ad254711b6a2498e42bcfe5bca47547e1a2b499091a761da2e61a8d2e5b99ebd03d1f55e5e8694e9394354a9519e1dccf4bca344c739ca2d8a79)
(k 8 17 0x95a2e9998629499206ad9788bc0d5ec55248ba427ecc42ce3a946952f4c762824e5e8bb154356876ad64d9871798c7c1467bd7e2e4a60e3f85ba6b17578a1aec934f84ccc362937175663f0d0a1c0cbd31c9f58c50e06adaa76d979e72525224c953146b07f332bc528bd35b3e5e5185485ea068319d462a4d63c854a8e52cf2544f89b81a2eaf1172b52aa70f649b1e3e29cc756459ec31f11e5794e8fd2c8b926a386857ed27f23c4b1de4323)))))
(br 84
(br 136
(k 8 17 0x71205150a29d45d7d8f744d6a82bf48aa265aa0abd12e2ea2682a7413cffa58f76987ba435587817ad3a89950f0b31c692226aab5504ae8a731d6a18e5aa24a769a1e90d14a5ada50663158f8a33dd1509acedee8fa7e9ca3691d5451cc5f68287bb4c65029cc78fd14f7c6ad50589ab44fd134857133e3e1e4b599a0a7b86d2f41929749416a221e79414614e905988699e4b58a85f1950511641662194c2a5936bd1542e8810a479084612f8b52aab47d85526e963dc74a520a186791947bc157a194518e95a45030af4ad978a731d078992f3fcbb82867d2e3a5b05b9cd5a8e94ab3191061af6967f8f630a570f3c84bbdd59aa87991a2643cff33cf782a75132513b1d63e0c78fa525dd54b69fa797d891a2e1d5174b82b5ee5dcd5f755125569e61e087977257bd752b4a4fd44e0a95)
(br 64
(br 68
(k 7 12 0x3ec974d5230f75947b52c7344d7ab519e8794923def050c717a6f3f5f63dc8f3f4a0a8d2e699334ad0f3dd178286d30c555acc416635c5d074be6609aa3174fd8f99e4ec6433cc729c229663523e358b64597cc35a906ad)
(br 56
(k 6 10 0x6793590c646544cf719e11f53b4e421f70f34cb52b5ee4660b51226829ee2823fbdd315f5195e61a7520a7b92e9d)
(k 8 18 0x485414e56f4cd130fe8196a03cced2b87a737d126d30f78ebec8ead6c3511212437d45ec3651d43eea2b0aca4e447535879a69bbdd6726f590f72ee3a12ecf91c86fa0879f71d47deeced456b7907ec848bc1513538a34143b826d454690c3447c571dcc7b28eafd5d85da430d41479bf59f1907bc5d2148c7da465da428cc747bcd56586845e66fd47445dee89c34eb4918d30aca0f712ab23cad6a2908a8c745d48633250935d889b4d4e1e59e1e4a7053c7cf7415a64196a931ee8b1a692a6ef229c24d6a829f6cf16a82de4f71ee1748b5e56b313a86941447d5e639f65993e5183ec4b8d45936791377b8d6829463994e4593263ad4539ee98a82b58f231b4c459865193e49a0ea218f193ed053dcbf9762b8ee33d1f87820a266b2ce0a1dc737d9e53aad)))
(br 144
(k 8 18 0xc2274ada8aec9ba763fd8e8b92651c7c4ddfa1324a926c72be1a2655ac522e578ee838c522f55099144cb7d12b86d05ee2b2b5a470d94a3e4f867c641b4c5155ee9ba0e5b85594a470d2a28f8cf6291f3157d92a744c8a31ddee232869fd9e62a3ead21a8f98abd3cc3c62a5223b510932de7779594574e2c5322aa92ba0ca61a2b4953164a8f8fd31487a74a715aa6cbc83a2e979264dcaf61d2f67bce32554f3267373152f50c628b73f8f32b66e63c36469711608f79c351d0954361e8eadcaa955194993089aad04b9326124d5abd7b844cf2ad575414647fc35551272b21aaac758a3fc9f24ca78f879abe8fc3652d313a1069d7b89d5d8ae97ac7cacbb43d8a328bc98a1ac473497a61569174dc5447725f1a59555628e29d09d389777d13745e6625d9e62ab43293167d363305)
(br 152
(br 56
(k 6 11 0x1412322d62aad135a0a328a88941a754d1154a56a29d155acc569c4c56aaa555133ee6a2dcd349861ad4d347dfef70f32b5194b9a6950971bcfd6792b8a8ad2746f3f529899f705)
(k 8 19 0x47cbb31459274890c586a6407d9bc972eaf46d16489c64fd4487a25cf32ed8a56d0416d31512bd3f4de2556d45d4d8c95a54ccf928894e4ad7dc1444d052ec4d2b4fd44ad47d8b6899a64563220a358ff51a0c4193a4ca5c23cbd79a1e4cb4d8a25d0f10f919fec32647badcfb34ca68f77ec152a22a5d44c89a4a42c14899ee3de0afd1ee4ba751212b7fbdd1348d292265b44d555397ea256a5115a4a85e95a2cd04554488f0754ad295aa32699647ea1a951369b9134157a59a24a23105d4492a1124caf5175360a086a9b0fbe926f7555231eea325519062c5d158ca4ab3c150606f3b9d48308f174de498a34f90689434979ee45d2b82ab4436462b5195ba552e12b49916ad093a0a330d2ba95a1a95115a0a522aa25a661))
(br 56
(br 168
(k 8 17 0x2dd2354c2a87aa4df4b5cd5751768fd549d10d10ae2aadb44de2ea99e681a462d43d86d3411733cf69726c892e85d6196e4cab40f2d320d0f3ed8a41e9247c47c6534e2e95a7f1d12e56a9b158ccbc7d8da11ec1926770d7576c425c8f0947926f0e2eca726c8fad84d26c8334ad44b96e52ab649b4c9da6618e7f94a2afb8691208b5b8ba25ad44c9e43ee3a8ba1ac4d555af721a1d4fb03ef1b3b94ace9a87dc749d62c3cadaa8ad3c91d4341d4c225aea7dc7d2f43e325da542e71d31d8a568539671724d2f33ca4c563305)
(k 8 15 0x23317535230fb436771f56ca68ff5bafb1505acac8c98a5a93b498e88fa2b19a691f41e8b2f22a86a662d62e79c4c8a92b2d5378ebdc314896982b53a44c64f74343d47cc54ba543caaa6351315b699f6879e42f6afc3cfb34c5f9da9aa1a07558696b2923a16a69c4cfb99897a747f9265aa25555251d8f91f41d053ee2a5253523f6d3f48ea6a7e9f6f726a7da2aa4cbc43cf2aea2a379a67ec4c95a2f056291f4d48fdb5152474d3f467a9a8f8ba2b4cf8acbc958aac5d2f9992f8ac149a935979074be2b138c88bced1f43cb74a44a51534ca6585f625669b1515ad899c749498a9ba0e9ac3d1f454fef718a949a67d9233ccfe81c4e1b41))
(br 48
(br 160
(k 8 14 0x2568bc152f44c67bf47928a7ea3a7985157a993f46d274b248c7e8da59aa825e9791c7cf70dad318efbb090520ab2bf57d45445e0a9fc7632c50bb5e9453d8d3529052957d2b652bf51513782c76328913a4ccb73ed23a2a2a4552b41d4d29b1997aaa24c8c9ccfb30d4645cbd4ae0a2d73322ad347c6543cfb89ab44dd1751856a5c3f85d994c541bdc0a6b6298fe278ba751e61e89894894b0e6ef728c67c4d1546cff48df62263d07b4b94da64dcb3166294fd3cd2e330d)
(k 8 16 0x24aa6a8a8b9e5554744a525aa91d534bb27632534ad1e6c523ebe862c5d1f456cb0d4a55514d87a0f253cd2ca68c51044d2b61a08924e3e629771921a794a52abed643292a52e329291748cff23c4bb3c49515918ffa9a9a8baab679b89f14eff1132917966a30ad9298a9ca52314bd24ab0a72ad1a715534f24747da8a83b16fa27f712b42dcd32962e33cbb34e569fc756512ea9a3e69d342db2b56a9b158ccbc6285f6f30f57cca155153c91d21b1721b29aa991191acae3255f515253559b95521a63c752f7d90d49495a6bdc9295a7b87f85ad2f2f67c9606aa8bcc955563a2e18a44a756d474ad18b2f33c63e6691a8a978511a4adbc8ff48d2f4ea6ea6c5e3305))
(k 7 15 0x2671d3f4cf45425c834e8f314e595257a3dd137ea2a10b615cd2b41d198e8475ff194ad1382b144b87b3f87597814b1741e66adbf57d297355451f0ff82a671d45632890fe59c53d34ab8bcada3f372cd4614e4da2e6396e4594c7f40e2622c164de9a96e5312e47a6e4da9a3d2529ca6a8f9f6b9a6e4d9fdef0d)))))))
(br 144
(k 8 19 0x5d9fd350955d9c46798a83a3f190fe6288f33d764594645c9d1bc7733c9f267071fc8522c2756618581314f31fce62ce064f83990ead26c9d5db1c4f99ea38c97a11722d9e4f8ee0615d93a3b98a99ab58e61c6646830ad3fa5a41c83a067b95a4c61f2f2b295c7452c5ced629254b66a3b4a710db0a5a12f96ccd1f33d3a31c9f2cdda713264e94da8897d35daad0ad30d9e5994e7703092c933b55a619fcc6a5a2b4bb76887d7e2ec58c82ed1f610d445b14a750ca8a523141558ac72be6f0d91a5c5398e3c91947eea3689f2bc62a530713f1f4952e232aa98a8e9e717494499e7071da62bfe9629c56bdc56e5a5e8ff8e88fab6b2a572d5151d2ab142b63eed4a6bad309d5d8f7a19a615aacaa2ff4bc8f25ca75942b5feac986f71ff0f6284bbdd374c66617751155c6aeac5053e358a9d5346d8ca5305)
(br 152
(k 8 16 0x10f167254645993e518154e64ea1c185769528e32494bd82a0c4f8ff27d6643d7a21aad30c82accbd28d06fb0f383a3e949f6315431fd1914d4d63262a1e5e1fd3517a59b1546464fb2bd0f8285dc35ee97096a152a768c71fc9707fa2c9763a564f985351ee555694620e8b95db7c555b4cd291ff1f1ac1ff1997a9689bb421e6f8ba7643a9d6624ca31178aa7d7a3ccad15aed0439858e429fd5ed30ad43c8212b20bb445d472d2b50d8c88323d0f2b5a628c892b53634c552ec5ea6d0d28833d771748d150de11f56a24bb33d0e1bcd72f1fe4d52e26d76f70ee899674b414e2b5)
(br 64
(br 160
(k 6 10 0x2250e82aa31d23e44ce2678fe9d07f6393a26caca8b198f94e4649b67aa2ad3dc8c8fe0410f5ef51389370d)
(br 168
(k 7 21 0xf37d69a1f1f246fb41433cba8615d8fe4993a53ab299c750e246ad3c825ca78f8cb1d5188e882b323c599ac7928dda0790965ea1bb6ca06b4495b59a291715a8baee0b191f421c975d94e368ca67a9a2766a47d5a2ec8fab46f3f8fa4dc948c8fb1dc9325c5d95e41d2e3fdf68715fb0ccd1f29e962968792e7dcd47f26dee0ed2aa6a6526c7f51c34465a63dd1f24cbd3b4f295)
(br 192
(k 7 14 0x8fbb4750b58ea364ea2647c7db4c7f26ec2ad0791e95a818b50b52b63e6d4483d04d8f9b4ad5b71a21caf1fc714e99e2ec52d3b25e929f8b525c3596acc4ab1dda1719693b1740d59b289d45ca591e89bb4cf9aa0b19079414973fa3e4153725)
(k 8 19 0x24a86bdc768da4493a4a9c44b9fc21df6868f25184ad2c9ba7f596544ad3fac99e8ba5f2d0fe2ace4438fe389461852b4d22ea5c363e23e892547fb292d1122972d38a1c431e4951fe66043ad512568f34b25c7f1c49576a271926c47d5a47427cff5991e63bb47f8a78bc7e32d31ee76a3e3b43cc7cfb6991f318fe4d88ba5b2f52d1313aaca3ab2a9a2571d535659d8a6d2f262fa1f1f13b43d038f9f6cf0b30e62c91e2fa8645a1c2149fa49ae5e2ee2615ab3a5bb6323e85654b2150f8ca92d3232569e5054a812eed43e96596b3191c49b8683ed8e67a5659c664b61))))
(br 56
(br 168
(k 7 14 0x6794e4bcad3786c6486b145d98a24d661a69f22aa6a6acf1981b52e5796a8fc343161a83cd61e14eb334c69a7d0343d2c4551d1ae321663b91719a4aba9a83ca823162cbc15e61a5c4d4ee4dad4fb2ee1a43541314fb63bdc7d95e15a7311d56d2d5d69a542b4ff256328babb05)
(k 8 18 0x4bd1f23f134144d626c6a0b5511f135c6a9ab8a8b151d4791855a296369e487c4d054e9058ec6433d433dc775a9f68393621d334dd8348e321ef439484dbdf1b0d097414d35981e84aad2947d20a61638ad30d1643c594eb143dda63fa1e828792267b8f26133e3e47d3631d037d80c236dc5125c62a768b20aaed456928722a4e9e47696a7da1f1311733d534fced9da5681d2ca4c163248cff47d0f26c256ed4b51552d0f19868c709743acc5256656863ab2a4ab44d869e4639ee82896b1c8a21d0f3de1a20d052ca065515a86a0a7b9868b2758a076a3a61568d63cb4cc34152b61))
(k 8 17 0xfe4dc3459a24d304ba1d1314b868fa795989733cb329d7a638970595d94ec71e69184ebd4eb144cd5a4343dd4b86a3f0f14697c8c5944c3fd8e48c4b5e8ada76c6a671d48e1afb4158a227151662baad6397ac56989d20a4e9646d1954d2b45688ad650e1b4cf455470d8c822d9e63b142561a45c598830d2558b0f1123fd5948d712249562bec8186395f5315a57c0e4b052ba8a8794164a4aca99f6ad45c2ccad5e8ed4ab16c215d32a0b252b512d32b2a28bb24d5a768768ed958898bb4c7f36845c79455663b8da318ff4b2bc1dab330ca72a8daa309fa6ab49586c66a261)))))))))
(br 136
(br 92
(br 123
(k 8 18 0x16f0747c34ca185f63aeaa3251f6fd1368384b49e794fc912a55a176b520cad1b4794e4fd1413c96b2d3ed9e33d0747d8634d791dc6322ced254768fd459020fefb1a4d3549c5262b45aa6d3d47dff0d0b64babaa98e225ca10918387f8693b8fa4c92bfda611656942b730c6792e9328df621aad33525828a347ccf3ee1ebd1f699a268f92544d6e4da1e2dc9b1dda622aa290da0a0ab54944b91eaf96efb34d0f0973f5f60914597ab71dda687de48a0ff5aaaa96a0c69a0aad244bb12e12f45b4cc35b97647bec2ec9b18d6a7d9a71315f1f38c5c1bd2e276ff4cc6f698832ecad82899a5c5ea768bb4d150b767a2f0f4164a5459749d5f54c56a0a87adc93b0e0e11e5492ed3286c345e3e08f5bb4e2721)
(br 103
(br 144
(k 5 12 0x2530508345a7e7f9e46d0a590751818b3a57514d54387a1a82c94fd44d1f)
(k 8 17 0x43d2e89856becb144d228aadc1ff0d82a6c8f89722df682bf47ead47ea067da569a88cbf5452a52a13efb07547ad626112a9176fd4a60a5882de8e9c962a5bed311dd2b4962a3ed0f26c2edf682bf43ca5e82c54b5bc9148f90d49495c9c61bfd0f828b5414fb89927589033ecbd24a4964e95a2a4adfe87c1427cce2b8ee7dc4c48ac71e1fb4726c57122b720a970af7ead6f25b0b686a26435351f6fd2d49297b50d6a879de8e05787a5f034c5354ad0d26d1f4b881a550528e7fbec829f7135bd8c819167fa0a868f2a880da898b92f454a50d21e12b3aa525aa4f0d43ebb0527a5ec0cff12f2d55d7da1a43607515487da06a948825d3e54bed192d448d338ba6a8685a977178ccf5132c489c15fa246fd29ea195a99a3e2b4bd82962fb4ae2a71))
(br 87
(k 7 11 0x40d210b3414d3284f30747c0ba43cdb2d3c9078a81a73989a33171198bc7dfa34d233f522b10831ec9125c9aa1e458b8fd3fc469fb053e9234650543cff37aec4b5132d62e20659cb4b58388cc5dfaed)
(br 91
(k 8 15 0x4850f0a12ccb1c15528c9a6968d3488fb0725e9ca1efb3f48b88bc3dfe20659a770f34c5270a26c1427cbd34ca91d4f21e52293027d2eb32a4f29892289838414f3070ad82c5c8ba6b0f21e8bb35f7150b991e22d029f11647a6c932265511647a1e6f829f61fa81a1a2f22f10e2efb4883fcfd1e61a32a4d17224b3121454fd45a95a650ac409197a8658a2666c0c10d224bc5d0d7d89f0086513aa547996a2a912cd4222efd19b0743632ed)
(br 75
(k 7 14 0x26a7da06bb0de86a06ed0b316691a5ebdbed1276a1b1f1865688a96b2b2a4912b43c9f69ea324aa0a9f448f62a4b52cc4553e9589f4be5a489e447da72112f418464df294f95b0549859a4c82893379da9f3f89a8f622f6b4ed669f09f2bade935dc1c38966179468287d1bcc34ed053ecfe40d053585e92194c1c4860f05498cd115514f228f21498ff078f87d2d50313e49bec4965b0520e81955770f)
(k 8 14 0x146b50a35a9871f2c5154145192228cb340d762ed7f2c5398aa3f171dc1227f234bb2a5f68c8ee2ee0a21ebb20a8da0697c551f10592a3261a3f271ddfe45449c3c40d153f87946abefb21e1170552d191f50f589035c5474addacd20a7d88fa625703194c14a2a1b19116fb4988ac14fb44aa4a09263a83cc9e0a2348a9f4457d8fb76aee0e05e5dbeca120a489769b0bb7dcd48d0828dc8b548ce225da296fb43d76589c41f69fa1e793f48299d7620a5dbf4cd51acc41d7650a268fc862e9f))))))
(br 88
(br 140
(br 90
(k 7 15 0x14a3c8d28121ea91b41a50e3198e54a4c9b087529024191d434cd3f47920d0f548da10f5391e7519c7920caf4588b2eca52a53640c794e9c440ca94c4da21e41aa67a14a8ecd42d96852c5d032625d9068eaa5fa76a24638f2334a70e48f272aaa0c20c19348f28b069458c298c74758690547ced0d259569435fa9683a3aa8b39292b4a06868eb1d43d02a1)
(br 78
(k 7 13 0xb710556b1c43c87ccc5c7ecac3d0d23886a208b3494d427d16a90a64d8fe768613b55a7918e4f99a15e4f94b17061579da45b1ce243a0c47541a888a3c9da1ff693ed413b551a4a847ea06829da3b63a4761e3fc2be2e638e5061895295)
(br 84
(k 7 13 0x29c2a99a9f4acbb045a94554f99a4bc8b41e3a2dd76fb23a9a99b0f0328e333668d2a29121550d1a4a51b5693f4cd7d866a733d1b61e790a74f9634e427eea7145895a3a7126d265153944b4c21b5b45a663fd2f579f64146d2558e4c494bf4478af2946538cf62e83)
(k 8 16 0x2942bd4a651354506d0153d3b45d5285a1b68b991764a53352a8b35067bed3352c34418c2348624087a3c91729c4ae9641aaac740c8b2bc41aece203d3b54a81134266811772abc9542a9d4610d24e4af52a630d508a117661506699b46786d8f8e67944813f5f475424193d4a46d82b1caf4a8a12ee4efd11f8eada4ce8a829767684d9e476994752b4da31c10e7a5dbfc8315a5dc1cfb2831d23aed08ba273953d0758d2b9997705a4816f0534e4e2725da3cfd8b9f62b4bb83cccff13b54e0e918fb2ee2e1f68ba732d7fcf495a2e5dca43595a8d9a641a0f1f8687911747d3d3cab456aea6d05bbed0745e669e9c66acd))))
(br 134
(br 84
(k 7 15 0x33c7fbecd34145a88f20cff7da0a5b20aa0c8418e8f418ea69acc23d063a9764d91d2ec9f24c8b14c3a9265d93f077d88bbec9b9185ba2ca524c4b1fe90a7da61d4cd4c49f829c43ed232d521206c2194fd34d554a4790f47dc8c2628f41ad4e29c9344da0e7f8b999a6541df629248672cd5b4369a731829641c45932a0e1ea0a95)
(k 8 16 0x9fa8e7dd7c3ac8ccf08fb36473d555313f4554a169c8496a467e81c65abac0cfd1a56a7693f0ff5ba7e7ecb5f6790d220e7d8280f6a22caea90a8450df499a4698c1541668aab4d0520a7d8ad414fb286a234d4acd3c82965990d05550b2fb48d2208313675459023694b510fa312441b4a53b6a2795ad242b52ba0aba8b85690e4dbdcff45c26d22ed698a51ee8b9a61fd5a7f8ff9ea444edee7fa2ecd22e67bf5f61fe5ba4e5d5413cc84284d3939fe8bb360a0cb3f4acc74cd27067cadfe5ccd393a3f5b3b56b390f23099a41c9f45da6047f072b7e99a98a86460b723c6134d4a67cb42468e5d8cf9ebf5f60bb939eecd19b2d3ee0a1c4bd20f0331d6b29))
(br 131
(k 8 17 0x3ecb3292d469a4e4e893d2455505a4a1e9d3485ba056a3089d1d4bd4546696a769f63a93e5460aa2d24a497b553c8bd095b360b493ed0f28a87a433d4b49e97a93a5b5594a8428b693b4fb22f2d3c8458c2792f67a9883365e8a96e95a42791a42cd175b9151fd8e53b4e92ad07bb4cf225a569e5764d49697afb34d2231c811b46394e38af45bc0d6a890fb4b53a328de04c50e8996bed22951065aa0a6987934d45414b513434d552e89b512ce7a4152aa9)
(br 143
(k 7 15 0x12f54bed453b42a6aafd272ac81ec898b9157da7ca718ef769ab44e5a62a5125687d9eea2aa683311125688eaa4ca9527e4f5fa27c7b2bd2f1263dbdc07b3ca7e2eff69a8434c63beced18e2bac79ea568bbfc8bbdc699ef4944867a927baf47fa4e7d9fac750ad42555216a548f25084ea852b3d2965753944d8ea3cc5fb231ee9199f0f)
(br 149
(k 5 14 0x292aec14d39988996a73174fd27254336ba9ccbced12f49e0a2dcc749d6b03)
(br 125
(k 8 16 0x1ee5b96b4f4f42f4c71a497c5ced5a8768da3ec5476bf6822f75d1365a25abd3f60a14e6389a5ead445e92ac96a63c548b90e9a97a91106a49663fd8e2724d5b94ea9094a6a18d1d554e4812a62e31c9f18e794b67efd9ea2424d0620a5a1bc412532d9e80ba6f54a9229415121b5351738e95d4167aa94b4ca950b25e91d5a94f6691d4e85aa2b390ff698fe4799e8316e41c3ca492a5e98e44c744b4f29f9e9177e863a2f395847ead3295247ea2662a1065134bd9692d9aaaa11766922810c495091699433109a96523559c83f92a554d21b4f2c72f6b2244554142ab2d9aa2a9e97a7928512ad)
(k 7 13 0x31c6945d6a3fa244c68e9ea849ea543f8d363aa62733d4c52f4b49c9399ea93338b8b4cc5554a55d4ce4e16a7e9524a9431767c14ed27290863a9689284bd2a56a273171bd6b51c7f69bdc2b454987a3a53059e939a4897add1731c2f4eab0a856b03)))))))
(br 80
(br 131
(br 140
(k 6 10 0x27d2d43c9788b31c9ea4d3e13d54a073f87ca430e8a4f67e8ba1a29d0d45d9b1f0b54b47927ccd9fa1a93bb4549da31c7b6684ed444148745d3a89d14cd4b55b33)
(br 105
(k 7 16 0x8ea5690a6613c3f1cc8b4b895916bd2fcbc25d7a8688b639fc1224592f2f5ea1cb317a4b9ecaf29c2f52256a564cc21d6b5f10e3992e63cbc96a42869027f43d477b92518eb521efb9485e98e5a8a231ceb2f474af43e2a22635aa4872054eb712b4fd5515259d1d3a8f94f17242a3a9251e2e45d25504fb56e3eff)
(br 147
(k 5 10 0x2cc2056e2aa24639e459aa52916a98a2a7ba1a4fe532d22a56aaa95c1447e4aaaa5281a630f)
(br 175
(k 7 14 0x1134766295a1e90aa579243490915b95246a242d566898b50aecf6569fc3d0d21efb0b75a8f32d498a70f6830a75865a914ac3ed6e5a94f0f4eca452c21a739da4263dcd634987f16ac74192f4a4b5416a6044cb57a90ade26f70952765aa287f335665696aed2961f64dd2517a2aaaa0b0690a1f1f)
(k 8 19 0x11709f3f8aa4e88663c551f186f715e9f86e58d2d4fc819369d9493f2529d12294cb54e2964ba9e7da1f3b54d2151dee079256069593a59cb4b57689717b0f25a5aa452b18e878de13a59a249b2190f25e9dc94fb3fc542067f1ae5a5abb42a7214358689bdef6b716e1c56324d52598b50f729d15b884fb1d3f436764f52f8baa420643dc5834ee7abc92586d644be669da2e8a8c745e3e7925f297d8b3aa90d484a4a7a9d29d155e4496675910d4fade516ab29828c3206959d44bd4b54ab33b414496bb298790d16e9790d4bd2b43d559da2e82aa6823b5211ee95585554344ecf7aaca65a129505553596a0ab3d2754b3c9ee2934582aa48f94e43a0a969ee5aa051351)))))
(br 129
(k 8 18 0x2dc4bd3f5bd1c9720d2b04323c7f5ba8f0f49c8ca56929f6c712f4753f51d2b5b92f48d473ed8e44d7f4bc8f8bcccff20a0f63790e4a91eb716e7f11e8ea668baa67a2a48ea2eb730e92095415214ea5a2056ab703ba5a5e37a2e122955baa425f0f8ea66a4c9e4a20a90a5a87adca8a672795823c953d92945d3f31adc514b55ba42a920a92a5b278984ba97451a45bc753d0872dd5e4b92a228b72d1026195a2c81e52e2f9ec7f23d52458ad22e5a9d0431bd0222d52b58c9272bca3102938c2d0a5245ad52111e5b85ad846f4baa61acf0c3679664a52f33c44d224ea4a8ecb4b55b89ea532d48d5e86bb44f5494a62ea1a6663854cf61e4b42de5f6306b5499e3fa865bc3e4a33c434cc8731e5715)
(br 125
(k 8 17 0x29c6720c9f16eff0a3abe4be3a56cf5ee4fa2a539fe2cc9f09154b3d4f2dca3a3a8fcbc25ca32ea9ea2b47488a92dd1b44cfd8ebdc4391b5b94effa4af50f056a1dee8793e7f99e3fd6612244a3287a9c7f23c3ad14fd27d533f0468fe892763e048aa4bd4494f1f4f8de5b96f2379751d6b294a714e52c7d3f7f854d135fca9ccd3b3fade47add1f7bb1c16e59a757527c914b6522cc811648d25672a89757e8cf129ba99e40c3c9f8c87eca531335692a49e882ad46454a7c1473d7b84f9233d538435ee333907b539ef0faf854a7d0f19c9723e9188635b1c8791e9d11e63bdc5991eed097409164ab3d0633ced2cc47da6a8abe9f9fa8dd1c295fa6699f39a4c5c161a4d1d194e54e3f4912c2a923ab523abd30c2dcfead7b88f2a4ad07fafadeb71eea7638f74e53f45d2d0ad54a32b5679ff0d)
(br 123
(k 8 17 0x8e90699ad5511798ea6658c99a5ed351d4141692bd0a4abcc3458795250243d7a21e5ed645ea1e9154c842bd3353d439d9495ec47d0e5ec7276292a91475cd49a5ac2b749d861535b52527518526777343d8b69c5c99a3a11f3f939fe46ca93b68224b273b4476be7f23c0b7b9995614ce7eb7cec9cbfc9cc5da616a830acd1d3d54a72751516696aaaa42ad8282675166a42aaa4f692953d2672912a1649b2b47943ce65b0d19a4cd8e4150f34e2e23cff2c6d34e43f553414152d86cc405ea1e92fd2a4c39d8c7204a930e5e7fa2e26c7945d0d204a9a084495a0fec7979252d5fe9317b170c7499463f8f68b98da630d5f87c7c10226d53473a82a4bd5b94c693b5222dcaf31c87568a5ab457ce51d96817ebebb87eb729d1f1fd6b18f4723da713)
(br 127
(k 7 12 0x12d5050508987a0a96c944b6728d8ba22e6f87a3b190a949e1e82a5a2749e96e51aa42b4a5cf58612a9d51c5e32102b548490a725aac62daa61acf15a23abdaa92733e1a8b8a599afd28249c345059553d24c3145409524f56652d4f61c5e32909252d51769c7c169b3cbd4349d1751da645d4387953969252d63f15)
(k 8 18 0x129094cad3b4f495a524faab1916e1f5453a8964acaf57d6b2c93e4892db8aaa34cafa3c4d4f1708ca1b171d6ea4753a2eb1951d3994c9c2a4894e44f894a2e5927d871923a5995248ad459b4d4e11934d264eced23272b8a8e95c5c9f1a69193e8ba9d8e1295493abca73234655f1f22e5a97a54a4715226a389cc35554664e92847a4c632568c95ab74e9122dd5e2571351e2e8789993a5aadc54845cf50d9c919a8aaa1bc1bd527eabe8e1868f2c88d916a94fc5d0f53854a7297a5b2b1524ea4f1715d524ad2f552c696a96c9415eada293a5aa72baa57192329391b5653949d3158d521274656b5945d6d3ca5b0d12746e1ad4a8b2167a2b050b348c9f30d4e48d194c51544d5e52ca5967135b9190b72d6332b4864eed))))))
(br 74
(br 130
(k 6 12 0x20e935d1b4108c205b0d1b48dae9fa21e61a5d3a6913d526bb6d0f457692524d2b6a86224299e949164bb89822884298c8ad1e4591bd0f3893d40cc3450da15e4e97651c5d49a28cf3ddfb31)
(k 8 21 0x31c3d8de3a94a5b99e30d0781a5c539124a4bb41c29d76ff40d668d1fa0915b976fd30c8c8b44b974ad4495d1ff3f40cc79ea52122a716433c7a5745a63a3d1b4cd329338c8a2b714ec704ab48ea30ab406f7b94c7b6198e569163aa5c792ece224cb70e6a7126bb598568ff9f8b78d916a716e31aecb62dc931dc8f19e47a5c5930c5b9871d2ec39a0d3afb1296187533d175444ec864a2dc5b94e932622cd3194a32484a21bd1f31b0e0e23cb713d59a42a73dccf7f861a76a70decf23c7f93d5a539466765d87ba76b723d1f3193d948aeaa31d4f46d2759f3516661907177d89ed155114b4be4a958b2a188b7db3c20e4a33df6bb81c3c30c832452e0eaa720c892ed1a19e498f65da9c771fc6f23c0de712ec9d8badd2f0893d96e5db1df6878fb2572943c830de4a52e87b3c9ea56868cf7daee0723))
(br 86
(br 129
(k 6 11 0xa29e44952b3cc148348c83bec2be2e3f9fe21a5a9f6795baec28a9f28cf248892a7a95d554323afb0f30d4b8a35ab3c11759c961e9189d28a678d279334a37da0b15)
(br 123
(k 7 14 0x23ac6a4a750ae894a24d56a828fe890b724ca76987f12ecf47df615186c95154bcbd8285b93c2f2bab4ab73f8791d4d4499364bd74b4a4a9aa0acd2aa4ba6a82ce48b6312e67867c75174c51f7d9315560a6988ba3f358789720a93158aaa26fb414798d9c48b8ee539f64d52587a0a24a9ea6282c5d358a82dca728aaa49b4c97aea745baaab58ee63a4a2dd4e29e2e2b3251871f878869a60b21)
(br 131
(k 7 12 0x1e483263190f645a5e2b926d312f9da0afb2629285ab345d9fa1e9085b2d49734c9fbee66a722ea4826ced1799a1e12f450c29f30cb53c8c366893978a72bf0f90c7c3ed0f504b2448499414151f2d726711451fcf282a5e899e8b5a488b0af29cc7828b566dae631507322431d07633194e2bd3308fb1ec6ff3d84693b13244635b926bb)
(k 8 15 0x47d2523e24c9d1dd0647d6929d1a67c641675b8ba6a5e99e45cb38cc3c8b96a24c8b8ab4c4f9354e5535163a31cbb41a662674507122c9fd65125d9544bab24191a869a4f212e67cd467c5c6792e599764e8d27911767a3e5d9789793f354353f21aa719e9ec5cc71355389f63c7e262763aa2f1512f1f16f3366853c7c4bd8cb351bec9c93a9083ef2a86d441c8c24bab33921b81484d2b692f59d4f51d5529d2733c555338b9fea1c6467a66fba289997667a93451a7399896b45c8bcbc9366a2b05))))
(br 68
(br 140
(k 7 12 0x34d3916a3a9e67a519340a763d140d4f8ea1563a5d146899b45da3e928bb13f9ec7ca7b189ecc42d16ea559855bea340bb469a631c9741cf4d60c292a944fa1e13d5298577453c8d34762608341eaab1a922cd152582a74227319593b0beb726d3e31d3341a3a23576fd)
(br 146
(k 8 17 0x3c9eebd063bedeea2a7f1d2a2a09a694a92206fb20cb58e8f74c45a92232d74da174b486d2d5226151487cc57a0627ba351d174912264be1e4b8bd69889a8acf7d92f2dd3b3ee0e81d2c0c51a48a3a5ecc44beba81a7b650c87b8f2bd29630c744a6aa28d748b631feb29430d669c1cfb23eff0d64f979335a50740e262944d1546d2f4f25b0ff1e46f2dd1a36a3a2dd4a20cb561acc41c5712c8346a828e8919a66b083879fe919f68d978fb40e261068d47497106d3505ee43c831ec34c8d5445d2ed3e3b9ee515230fd8ea53ca742b35d2a303525174c4ab05)
(br 158
(k 8 18 0x81a7ea2ad4d34bc67c14135a4abe8ed1ca767a2a0f74f1fc8f5bc29b3d3b30dee4761e7fbec7ecac13ec729ca57d8c77f853ced3f31dee186fb43cfe3de5f1f23e8291f2dd1534d7b6a5337d91faa91557d3f9893f55469a0b4594c1c25cca3c8a2a0a9f245860f2fb5d87d9742e9fe28a0b311945d9062d2262d4d62ea457a1152e97b415545b94e89ad48396abed163a454552d43cd15310bd2d5033cca49a282aa906fb2d4bb415fa71012c837dab28d25d2334cd61068d11a97106d33f5ee8993347d0752430ccf45d3e4d906a50834ecd322f0fa2ca443d87593c87dd15134ad3182a7446a3a5b88f528831fcff29d86b3)
(k 7 15 0x5e93a46a83450bb1d13c8aa3a22ed3b68d32ec1c7da828796aff1fa47458ca63fbf48d10646a75f625f354e53f47e1e5749d6995d17694adb151fe0ef703a8da6f0d48d1345d7d8b57ba0e919453dda71323a2aa269d4835a97659a8c34d7a4e915959fa176bd3f62705))))
(br 56
(k 8 18 0x1a70731c6993152551828b57e9f6243074ecfd122aa93f173fcaec167a3ec49e8e95c14fd2d652a71fa918ff1f09125c8f3fcc38e8973fe8e2829120d5930ca51a6aa41c970de53832adcc33f92e5aa448323d630b7afc75f608f8eadc8324cff58da61a449a2eb59fe3cd1e0af702575dac8d2989d5211e49f82a3a0f744e3ab730c9f7d8755ab3c1e8a64da06126f72a2797da46bb1fa21b1749c97c752b43d9e0b34b98e67cf47f4be3e27cfd23a94c4c0c8aa95c154e11d479ac79079a8c34fd5d8c711f3a8b227a9323e1ea76688bcf5134bd0527a41976fd21ecd0d6a2ad27e90682a261774512ea53c8a7669853b19)
(k 8 17 0x3ed0727a7eca41d5664fa3aa1a7e7da0e11acd4d63e1667543c9f9e92b43e52a723a9eb3c4fa467f87da0ac31d5ee4152614e4d9d49f6790731cff276f724cbd0fb4fb3ec23346920c9f1eed3c8866946a78c83a9bc47916fb46457b4c7da0e7f9ee67976192c87d9fa9196b614646991a592688b1648f26c0eab7698c7c14fd4688d09758cea3122e89a44ca26a9c7da32829fabb2d857d4e9dadc9f3fc2ca925d85994aa30514e4d1763f59e9fc8e4208b1fcaf3fd4e8f9d48359c349d))))))))
(br 92
(br 118
(br 140
(k 7 15 0x794e4cd05d8779fac69a9e73727dfe7d8a9858d8e2a9aa7cf38384ba7c675bacc519fe38a6e8389f162af28479859a7cbb3cebe11f3ca04711acaaa867a970be9175f102834f95ea37e8af44cad3cd0711e4584795a8152d46ff5a85092e9f66c5c5089f13e6696b1713f5998b377f92e22e973fd6e679e689a2b2b1664592e3fd461fe57a0ea59e445d277fa8d6b0d)
(k 8 17 0x4557913e66c7cf7089a2e2a6688fa268a883a7d9b032cc236959ea96fd3de5aa101753f4f946913f6ba1074f9264ca44b2044a0e9f4b97679a483ca8441cfd4f946914a844d1541d227eac29f112a39aa1a18566fb11f4ad153350d81a26244a17e845d3f137dc8c2352726dee3ed0709b49dee7da0f0d458fb47d078187159ad444cff41dfa8a99a23e89bf5232d6560fd96a83073fc3f4cd839fefb15e89ad56626f2d20e7ba6e79a46cd4a47bad47b8a32cc9f7d92f9bc562e0959bc9b52dee83ad53912e48a0e41d6afb48e1b31))
(br 126
(br 140
(k 8 16 0xa30894854650ac4a91f682aec24f0e2a5768a8b116abb1765acb53f8b8b12d516618469525dc5cc34f89f3bbfc459fca88fb4b57645a5c2062e9094b4850545d3e18637c7d37798f34d823c9740a63393cc935a9234ed1720a3691b7127e82ce44ed8637a9e5a92145bcd5249c27cb18b9f65ad445f5218ba532d5db3c2c48d2ec548f34ad7740890df5515d89f254bb58886aec83679be2e1bc9f11740e7245eaa37b3cf33fd165aabc4b99e45d5eb18b13fd174fadc5784152644963293fd1712e46aed3f07)
(k 8 18 0x4f93d67c35354ad1f123a78a13dca36184547b0d33caf5abfc91a2693a2a8fa9e61bcc2672b89a467d851d2b224bb83c54cf3dcc5a4c1427ccf52c5253f51334f78ba360fe9dbdcb745c12a308d6a12362e25ca361a672312e27d42588ee4da672d0c58ba3ed319eb586a0a45d3f1fd0d15241976a894a58b3c508a1224b148adc46d9e86a7e8fa2e9f7d84fd23471ee4aa2e5d99a972bc45cb1968a17d9a6b1899b4e56b71269883e9e4bb5891a50a7a66a7c454b14f846d2658a7d5f9597693c160f290f34ec99b4cb74b5ee22a5ec8d9e276d34adfe33d273dd86123294147fcac98a5aa5a7c3f85092e95a45055b8a4963054fa6b3320ac320a12a2f62c5c8284fa5e2e7faee0e13e970bb4bacca7c0c4ba56c34cc52e2ed306525cbb33e2f378f91711a8a99f230b12bc778bb4e2721))
(br 134
(br 140
(k 8 18 0x11f4dc7da869b8c393c3d3914693ca456c8c19a4f946fb22cb529ac3265fe41d2179882c1c8f1f645a0ab79484fc1d3723d5f4fe660ff415ad071867f94666a7d338fa4c82a2a15e4cbfd3b3ed1741e1e9c82a57557ab2792550579b1419a51d45315a854936792653fa089528d053362e45cfb2cc939381fd02a3338f33ed2e45c7f838a09bc2a2a9114f266a0b174cc49d1754e969abed3e09b9e68290a0a6f41c990949e495a88ff4d65a82c5d5ebb1464a9166683cc9c3cc5d3e08ba0899938ceff3f9172ecfb2860e69810e670524cfb07945e1e958ea5692a3699ad35b883a2c9b96e82ccc83a6421672a8c5d5eb1087bfc7fc542a5ff393cd2d9e8da267153ccfb588619165796eff141264c32ee6ef39091b5d4a1a92a09fe61c860a11a5095a7940c8d8974c6d294c156acf)
(br 144
(br 145
(k 6 12 0x61a4e3cb3d0f27a4caf233d15619515fd37a0bfc19f47ae8c3b3c9f2bcd3a0a669f94357d2b9b87761dfef315f4cd9e5d90f49ed703)
(k 8 14 0x5bd1cc34fcaf09761bdd03176818ee2be6295f6330cb783cb4b58b730e0e44cb5b3cc32dd2b7bc3c839ee5b8c3494bd26492906cf9b97317a9caeaaf8c1bdd27a6cac41ab45055f49e9aaecf61eff0c647e823154d54d15928b75e8b11be52d325615a5352b4f61e9cd052d2645698a9cc94a17fcec7b84aed225aa59ea1a0e588772b47d264c303de833d3b95a0ba40aec7933c839b6a20f33d41ebe8d2a2838af24ccf4586124c47e829fa62a6d44b995b4392986a9878a526c7b92b1ae3e972bcb169bcc21f432ec58c9e562bcbb839361ac810959595a175072b5ee6111649da626f0726d2b7b8accad3326d2767ca494a4e99aec52e1e2c9764ab15524a4b12dc41b14d350c8da56b1a865ad4396907429bc34ce2469f47ba0695a0e15a8b1f46993a773312d7b82995eff07a458b2b762c94f243d0725cbb3fd9b05))
(br 152
(br 90
(k 6 8 0x7b9235dc3c146ff3ed76132ff24dee8f0ff284813a8c2af0a90bd2b1dd0a45d4327296c14ff37a6acf)
(br 102
(k 6 10 0x4152343d3e5bac49710743d2e41aec25c8f2dcfb87a4c252932ed2e3ba7e1e625df53b24d592dd1e20e56adcfef7)
(k 8 20 0x20ef351c95a2e568770c35069b2b2b4a17f87bafb2545c7bab494e1513798aebdcafcf4f34d60f0f05b9fe8f45c8ba5dee3fd073dc9762b4c7fc8c3de0e7f845d1a4993251bdd130b328d7352d432edfe2995b4d5e73d1067b91a89ab52b30e9ac1e1e13b7fa0e8bc3c8bcad63162f369c5427b470a2a68de9ea4e50a56ff8790f4b8ff6990f25669a4aff286762c5690f72ecb195ad68d9e70f4de2f3928e09745adce2838b159a6e0ee178e22da14b12b4a39bca1cac2cd25578714dd22a127a3def2b2aa262a2ad37f92b91cb4469378ba462c6f72ec116f72ce1e4fc54ff45e0efb08d2de66ad98616e93a8eabc5cc39eaea3dccf3b84ca053620e95bdd3351c4bb3c93a0e4daee5a4943098a7f2555305)))
(br 88
(k 6 11 0x1174acfb3dc40e8220a2e839054dcb5511363e92d4a97a4fa467da4445c4f96e57943470a60e286571510543d3e24d6e69849a2deecd)
(k 8 15 0x14b33cc345c45d52f340c2bdee5a99b0719a7b9a72b1164d9a61767dd75514551a3dd4a63483c54459472d3c8468964ca26cf41cf71d56a3dcbb2d499668af27a839fc2e96a22c49bdcaf3a94aa930d047b87f82a467d92e69ab633cf748d6a43d4713e5d9e4612d65a21f1345c6b292f741e2a22ef34cd2d2d49b3ec3f8d22965a8a86f294795abdc6ba89c45c55b47c955790f4f8548fe9ec3d2b26c4d91e3fb4c3b926b57b93345c4952e3cc3c43dee8d1ef4116e57a2ed32d60e3145da5c89a34832d60605bd45525abdc9f7da447b98a81a9a799270fe6996ef716f033cc5e2a54133517208934542a6725aaa28ab3c49aae61c7d170714596e294b76452af7958cf0cf9b916adbccb727c5496a9699a3cc15034d85bbdc7bd051f3143c90a829ef2d03fa4cb74b4f37b98b512d43fc543fb360ea1)))))
(br 144
(k 7 17 0x22b2751cf722ab734d26083a79f4fe970b169abc27c97a7abacd2ec13ecd2bd6249977490d3214a924cacc9e2a49e6612dc0a14a97b9335dcc409796de44b95f0f2c2bb614f298952c519a4e4b74ac6695e8d16e989fead8a9175d81ca341e51546cc261ab4b16798b1901665a8d25a3d11455174f23e8bd2b45507a2aa5a79308bd1c99b25)
(k 8 15 0x50c3349395d7cd397adc5ab1ea7a821835ba8f41264cf2d6070f0b781c9c8a838962b31459ea84c595866adca90cd5496ea11f6930705488f472dd3767a4e15258d24bb839eefb25681a9215d3dd1ac0a0618a353dd7a5aa82a91eecd50c9427ca934e0e7f82c53e12f1556c1ccf22a9ca5a9299b495e8cf49c8b06f6699e57ac4d33146788f2ddee27cb733e5a69bec668cd7b98b2509f5897662c1e2e22e8796a93aec5a99a99ca4548af61e2e4ca822de5a66a2a2bd6a4cda71395cc4163172367a0ea8d0713ca628d91740d1a2eb3d29315522622be2e2bca181b3d295a82cc9f5b94983ac4a4ca4a96684c5532b1437fc0e2b19)))))
(br 140
(br 84
(br 126
(br 141
(k 5 10 0x908a133521416e291a1aaaa7c0cd8fd3541415ff2b)
(br 87
(k 7 17 0x105a0ccca12c5692e721514474f667cfc143374ac777f96e9f99e4ba0e13e3acf51f4a48eb3c3a99eb18b9073cc14ac54193e79a523a99e5dc5e9e1764699f173cc909e6aca3b1f41e666f082c74f3678753cd8a1338b8ff83a0cb758a2c47475255134f54228241262828eaa12051a3cd2ea708ba7d2b22ef3909074a60a26290ce4388fe50a7e7ac3)
(k 8 16 0xa10adc5cb5639155b861c7dff2b2668f882ac4a2b3d3e41d8741d5431eb2a296233cc79d8ea50bcd39115314c37f8c78f88fa0a7f9869f83d8c2ee4e8fac683966959072dc484c54b92646b3d866387533c3fc5f4dd1f44e569098ea10f31d5429ea354e27d2347ca733c9da3e91b1d537d95748423ab73cd1e4f5fe6793e4eccf27cf35f4b752dcc3cd134f5554748ec16825551d256c2898ba742d6b129d3e0ff33474448ca539869f1124acf5155b87f9b9310a0ca62f1d53c58a42f327c9ccdd9e41461bcc82c7491a92379069bc544c4a19ccf5fe186aa96e52a7c45e527fc760e47441ab6a1a764f9e68ea56ffb1a2c2e258a631f33c8bab33d4f861c5d069584c563070dc772dcc71865099b714ae52314cf7f867ac467c4c6696214902891026514e8b861a62a747d9a086a751a26a10c794a3e99a0e3b3f)))
(br 130
(br 103
(k 8 20 0xb11435355b46e4eab8a12c66f452b2989631506956a9a58a633915a535414c48e93e5da6f33a88bb47448e5639a829e986ad94d51d5c2c51256dae8a1313a9762c9128d0d298ab47f96f1d9cc5c4cd1d5354114b48d4f526a32515753ea24751657ce62e0e3752c4798e2a69635105f8e91a8b102799621e4975dcb1a8a764f0311749c2c943754595e8d81766f5aea60ea5693e57dcd5356d3799c5cf357ca1bfc4e53d50c974deee4d9625ac9c93c0c9bc6ea22feb5a4e7f9e75146c57ce581b4c342b2a17993e5da4a62892aa28a9a48bd145091b3156861a6ea123cbb27c25cd2ad2c46fbe9273fc10261b298a58aa2cecc456e4f59a6879976a1a728da57372a258c9e1b21)
(br 139
(k 8 14 0x30654545adc745cea22aa74474ada896b5142bcd258ce6aa16f3949e262469f2bd1ea72624ea820c24e962ff18cb718d43475556da3493968d972bd078e9941bd4e3ba0e4f96e892b6a2bb0afb58955b8af4f89e90e4615a61abc66a269f13e59862458b257a3d4e08f1e6e6ad844afa9f66d5c40c1d2f23a554e83793e8396e7912aaf275135dccc1be3a569861567a9191d2b4bb18c8e84ac747a168bbc34da6f15a9b8ea31b1e379865d272b99f6a7c8c11f275263a98bfea24c642c5)
(br 131
(k 7 13 0x13a9f1e6629628e9bd2f13e8130253bfc14e554fa4ca093d5091d2edf62b4ff2ecf32531d59d2427cc53fcbb262204c32dd5f332ab1ba889f57cff66c3479941979459b857a750d16facaa661a9e2765ead1e64b9868314e9f998a7495335d98b21)
(k 8 17 0x4744c62a8ecad210a895e6f24cb1a3a2435f5be728dcccb791eb52a3252574f918928fe37ccc08f3dc0ea2c54a5e65b819b5199a64b55052505454f52502f324d239996a92d4c3499aa0a6292c8445529505325b96a92cae5ec711eb7a5629e69a9c54e669ec949890286a64fb4f84b27ca6a569311e3f8e68179890dcc90d3cfb9181566693504bec94b519ba148e5e4a4656725aac4bb066acaa896298d5539999772115a978ad8aa72589777113e27d572468f44e669e89f588299e4b55dc0cafa772b5bc9c929f653893c741e94181a426123a469d4ca4490d31c9c865226a298a82bb206a998e087392d61a4eac67a2833753c5ad326197d3366e194bb4dcad538ad2ed6f211f64c9265693a5db1c2ee6ea198f038a81767b2c4938a8f2a4b1d1b474639863ac3424e5798f2553ea261c0c569062ac858a63656ff))))
(br 144
(k 7 13 0x41c2ed1a41a0e33caf20d072dd86103316044c99f5908523caa45a854eff26e9fa2a2050722ccf30c995299b414cc11a69e1d1f4cd2b538b5b3d412ee6e6382c73727ed663a64564aa98a7e4595e1554266a82a77fcec1ee4e2c267ab4bb151bcb0ea0cadfe14ea092ecf31d33455e723)
(br 121
(k 6 12 0x1332a3172d487d04a5a6217b3696b5952e1e1164ca0e0641ca71a6428eb318a8b533eea1fe8bb56615d55333e72b11fe67a3e95)
(br 131
(k 7 13 0x5aac54b9d81e96ab12ed6e1bd8630cb74a84fac6535123a4b93e8f986cd10f2be765daa661c548a99a60d762b541b1a3a16aa72a2bb58cc59fbfc11f5893f1d2b48eb145b9febba885393f3f47d9b17)
(br 129
(k 6 12 0x5bc6b4dc91a9aa08c32edff3d1fe5359ea326e94d2ca0a668e9f6b12d431e3e1873d2c4a37f8a5a6f0f94c5419f3d18eb128e3a2d7512869a0b758d2e8216eb19ace4878c74dd0f2dd62cd)
(k 8 18 0x1399eab26693b69a9614e5bd2d3f94c3c544cd91b1c2bf295b93243c032b73149331ea29cc7676474a8b2a8aa525aade472713f21ea0cf4475638328c8eadb4ba8851c757d16b8ea4f3d9c8a1504b166c5c7d86f878a8a8359295318a840d45952867216a8b98a9eafa34b02b2d44a101c5764f884651653952d0426ebb43d2ba8915a0ac3593c81025732aec4c4815aa4ca13140a23a91a3499449a86a2544a13167e45a9c45c7730e9ab1a7c2465727ea755d17a69652a37510fa8d666ecf518a1c75374ac8ea7b0f1f65a9a72723a1e8dabab14bf95e2ccd32bc38a2e1e43d3eb1c54b1a6e5994e58e8211f8ec5d954ed3540a6339589312649899eb10796342d1d48d129762b26b29c5dcc4da30c9b1ed452a0a15067aa70d3a0b064e6a250c5424f518ea1e9ca2a8fac59aff)))))))
(br 76
(br 88
(k 8 17 0x919fecd27431d03267176687fa86cd568594ed24568ad1962a48c93999b4053dadfe63a82ad1962a10c83926cd6566662c84950c23a92a46d0a36821d9a34ab4f2334af03d09ac7a8a06b525a6d0ff668ca828db2113e368d6639165789a5688b23d9a793884b21c49a6a0cda8a2afb4dd1f919e68bb1c1e6b563a3c37a468ba6a3cabcc613ecd0c46d08745ad4954d890a147962c345a95e50a3e27c43a6e8b334274793358e1e62e22e6e8311656a840b2712258e5791eb57f9174357749c7f0fe3fc2ca6b3141a3a56b1c4e9538aa7c27d154299aa77da261f6c71e4309644f9b4336d28a93e5a6a7351424eacc2d6611e62b0d8384acc2168fb3fc8b9ca42855452aed)
(k 7 15 0x1210b39698a8554429e43152d45aab28ac1c42a2a5ac4c5a92a5398a56a7e4fa2afb33425499a4652c854e76862a9e72031a526143abc4392eb310e41d2743d2ec1aea8b1e6c7166a38a89f19e839da8babcc518ac728c1eaccf224c41c9b49a1c7528ccf5a8ff1fe9329d9b0d02cb1cb35a8cd4a54e0cd2bc7924d5a5994f2115a5395f498a98b05))
(br 80
(br 118
(br 134
(k 6 13 0x1e6cacf4a32c43cd959e8f25181ed2d2758a0423f7b5850e3fd46b302bcc2874f8d2248a54b8f25a893a57595d51651c5429e3e1e6792152b28dff21)
(br 125
(k 5 14 0x19e635f4c52de92988cf9dcb5278bc753f09745d0a9f8fe45aa23ca2a9f)
(br 131
(k 7 15 0xaf1fc9707f9862196e49cfed22dcc29ec747e87f19d9a8a92e9f0c2ad15e8a8b72bcfd2d49326f498e9711855b530472bd6af3102a492a8e92e2969792a30cfcf33025892ea5cb53a3c8972045392e23acd6a2265792f1d27dfa0f242a6659a7c2ce3a46a9c972d59b17)
(k 8 20 0x4092a42ac4126561a6811ac95a466f1ee2e9091730d3ea722e9ea4225d3e8dadc8eabc7e96a1811865a9bab6a8d2d3d334a9a2e3a49c53d2ccd098986b74bca316eb14e99a9595843964612dd510fdc0a5a2c86b1fcc366c7483598a71a698c5d2b4f8b12dc812cccd314a308ba4e66dc4b253a569f22e57a0e422b2348b322d3b2156bfc5892b4852727c4f50259a425898b17538294978bcf498c855e098a154b8babc319162b62e9d08b5895b2b09ea96a747d02b508babcb542acdfef31377f89f13f2720cad4dccf2dc79ace4247e571505aa564b63a5a67ea727c8eabe2f13))))
(br 126
(br 64
(k 8 18 0x92a704bbcc7553abc8924d0720c15b5454e818f2af25c898ba4f3318e4b8850b38ea8c4925cc75391748df611d538f291a8c893787f8c79eaea83a9d5e12e43a9651a9d871f04e4aa4a8f2428ba678bac645cc37fa464c4ff3a84e4de61abcff4190312753b1de652c58954490ffa8c15138eb1444d055c4f242a9286a421126293a79a8a8ec5d07998a54c67b410a72762ea7a7e83814e44ce697171f72308914ea3087448d45d274b1a5c74f32e286ac679dd63e07b28c875383adb4a5589071741453a5aff23eb8aa68191f3485dca8c740d711a4aa2e2a73fc8952bce7ab5)
(br 74
(k 8 16 0xc57f96e9d0f4cd0f31d5055c4592568bca4695398e5b843a9c3a94e2cadd8a0b27fadcb34e93f10e7f4cc24d5b639fe93a068b2147fa75626116e23f2b3fd5e699462dcc315e618c34b9241c892312521874b4163a8518663b354e18663a9cb32dd261a4c727a39a0a8558e54539f65b843abc94a3ab7090ccefa638c32bd2e1860aa71d41ad2963ac47993f5ba762e2467997d8ba42a727493126c78f831e6282cad3d484cd0c52c4d71714e4996ec322dff79)
(br 164
(k 6 11 0xc545434dc4b88d2c0bcc348f262c151d03cace561132945c94cad4a0ff31d3ea74559a16d18ca63b4107b21d3b538939e6c754c8b41cc34984f5294754f1715e51c7c63b596eb5)
(k 8 16 0x1d5571222cc735845d8e7962a0a8aac409d30d2e3ab68b5476ea4754682ca44154b33672690919e69dc7d154a65628d1d3fe7f3109d94903555174e60a5199b8103cac4cd9485aac63e8a88b1858a4a52b499271172d56245d0e51c7c8b27281c55fe23ea72bcff15e82c0c3fd624e98a82c5ed613b1741c52e3a81a5682ca482b156f7115e7d96e1fec713eb74984cc878b8695ed1731de64fcf457e528aa662148b31d3e9cb34a353831caf1684a79306b52141644d2aa5d0f4f242b34410ba3a94a6912330b329c9e73146d6241c588f352b02a09f6c762c3429e2e162834acc37fa0e20cf341c5054e4eabc49a5cb75982bc9d8ba82f320cb72568b906c512779c544e62f1f6389991661c540d68b1bcf29890a66ac42c59a69a9d3f21))))
(br 130
(k 8 17 0xbdc35492b51b0c68b91d22e0622e0f692ccc7fd0e071d4a97da4a7426667ab51d4e90a102bf962b09148915f9e95a95ad692475292c9170a333e2e60692a9a9b1d0b167a532b4ad142695a22e955248bad67fc348d4289240d492051249809aa75a91b1731d2713d4762e97c4c93998f24348947456a059e62ce408bd153ecf3155a1561a15b5b4c5810834aa2e56916cf2c43ccaf41eb25681cbcd2b2b4c598ccd3a2629d434b142c8424eff24d395f42ccaee28184d29c34ab48d0c220e61a288aa0d364227434ab6931504fa2eb163917538a783a2624281a6eff18e95cbc1058f27242bf98f078a820d2637a464fb1e52cd)
(br 102
(k 6 13 0x27c43e3a4f9a6a710a8a9412b56b45d6213e43c5cb50951c89f5550f1c65a34a9e7aff10e0f6671670f21d4e21eff8aa66fb1ff03042ac44fa3ead7fa52129b0ac6467f11547cc37fa5293)
(k 8 16 0x67c5cfb9e8c5a5a9467d644590f41cff28d237d82e92e20a96820c34fabc2950e29e7a47e469728c83a4e95887bcc439e927518388e65d2b562c1a2c7fa662670779a46c730c543fc9f28d862968299927919413cc84185755655ea0813e8b8df314a90ef33ec6388a51bfc31d0f262fb21e7a5193d7fce54e2aa6126698b3e6295e4c67b395d41ac5d529e562162fb4ccc308b282c77fa5251963310595398a550f2a58a84bad683a9c62d053324e2198b2390a141959e498cf29cad438cf3c853bfd035184c5731acd2428f3830c51b588678ea319263928c15e5b214739cac4870a31ac4a1c8ea0d22c8331d2a23191f310c5623d07567ab50240c8fbfc52a467fbcc7fa4c45926a7639592bd031fe296f3538ea871fea31e566b5)))))
(br 118
(br 90
(k 7 17 0x8f2ec7127498a267da9d072bc3fd1721c8341cf3449f65d95e0679ca5679a254e194fd3cc794784794e44a94e220d3ac707dc5e3a45c63958c729d2f41de64187938a2c544e21c54e07fce54a59545163fd071832c852a75d4631c5030d)
(k 8 17 0xce95851acd3f1746c3362e12659b1caf9dc7c2ce3a9098347c678b87f2962daa7174f95a292ad9dbfc27e2e485174ee3e2bc35a3e57c5c42a2b4924e8fc85fef30954f95f1322a9c87fc54f23cc1a5feb694a3cce50b0d063a959a4e8ca10e9da4f4925f3525a1a0794491e6321d33043ce50a3fe2a47dfad322ea32753e31c4793a499c4204c732acd0d2557626a86c555afb095a7e9ec7c4767e8fa572327d8e10e950b2af0fc9f8b89bc8d835ac2f8e69b84eb1d5f3b27c4f98a5795a18a90bf52a4e8b39ba1c3f5dc2971d29434c84da3c977428a34ec5dfe0afa8917174dc5bd3790a5a31d174de962252b48672ff455e6056cfd3a4fb1c31cbb4293a7e94b4fc5df607fbed0aa8a2ac745e1a33b3f5247911727cc2a88a53ccb45d9511858e9ac542cdfe27e2e3c912fd09f63b360e83))
(br 130
(k 8 18 0x5998ecd18e4fa07150651c59a0b3717e902335214548e99a71428545294f49f63bf5214a826dfa6d22e81b35126f27448c812dcfb2253e4ad4148495a2a90adcfb18e95abe5e1e7494850d839154850d315fe224fd15e9595a0fcaf4fa47330af7eb162ed315727cc77fa0e6784293a31e2aff41ccf4582198430c1c6f33c638cd90cbcc5998852750d33d037d83fd3748ea29082ca54a330bf44e4739ea428528a989469d8ba0c31dfa8695a1849f5046d1bc113afa76b748e4e37a5e0b289a76b748e2e22e89ade0f3320715081a7d2b5b98f296682a2aba9e9ba9297adcc741d1399832adcc794b348188f95c56da1364552128c81458c2ad1bc32acd4f69289a29e43c92b47431ea2958c2a710d29d169b3887f99e2627da9ca38ba2c8b8da8124d12b5)
(br 134
(k 8 16 0x294cd45c9181fdcc34a046b8b81d686bfa9c4ac9f53c7d3721c529fa3cc5c48e2ec779896bcc7e99b174760e10a294c51a5fa66c5c295318aa2e8b7fb4c9f9267ea0e11530a422c872ff33cde26e99ad652bcd231bc28c6f8aaa2ff33d1622c4f67252946855442154afd8ba0c52946117294526114a790c51e4652967a5da673942aa229c8731d070876998e5dc9c9daa667ca4b1c8e2a13b48d8e69a2e9f4e4bb7e8932363c95a2b483458c68188b20d8f3d08b31dff1507993a0f3366bec498b245879334a522d1e116499646d43cfb3fd46474a51b52d31c22c8f9c899a2d1f24d02189654e1e67fa628da2d36544791b48b26ce2b5)
(k 8 14 0x41c5389fa0a673f1fe798e666a7262c843ccb7539169ba672b1554f93a4d91666857a6ca32149fa0e8b62859114519ac29205122945793a811e66b4ac5c485fe6784eb1ccf1ff07458cf41e6612aa51051d484184c58e94a3c82f984b216667cec3331cf339a0433c877f844c7cc556d332c8de949ac4f89f204f24e8fe2e8319e1466d204919027114a51b14106da1a66152a562e0d65d99e6693a69c5ea614a66aab170a5b88624aca67efb05299a3ca3c8b252acaaa98a24b21893d13a45d450314a9f9260748fa9443a8e2e10ea381a2502b5)))))))
(br 88
(br 144
(br 130
(k 8 17 0x4dc7f9f41f64e5787d475ef330a98e98a3ea6451c95548da264fa2a49ba8f295363a43cff66847cce632b06d5254e1b53233529958f36106792b1d37a62939060a9cdd6148cdeff33cd349cda1ee7d3c99a9b1a6248c24c9475085ba467f9327d3cab41b94b64d15335a6af839e05363197612fa3a66a5a2aa7b4ca3976a9d7cb206f284fa56b349d1b49518e5e92a308c75699ad30de13e6f36a6d273153219a5b90a0decd2f485aaa845b90aa0c34c5949473fcb71bc1ad24194bd254c21bcffa9a4f0d0b2c5548ad09b3fca1a4932b4827ee6b73fd0d2655a26d8a7d15456d14f307)
(br 135
(k 6 10 0x95d54a12b52d2867f9e63dd233fe562bc94adcf3838a32455a2b441d2b3cca4393ed043198a3fd239595a938f72be0e992563fd468399a15af34f52b41da6a7)
(k 8 16 0x9babcb74aca0bdd1518a93bfc26d0794a0628dfe768a89fde649d4326d9a18b311fecd0cd24933290a3ad7293fd59529e65b0d10d44d17476728392723b0747e52012702af52a3b294c65afd1494c51746dfe2de2615b1d27293a673b13999a6e7f4a4af9bc4addb1f129504af8ec1c2b5073f936539593b55f579072b43fa9c8326caf8fbcc63a7c968458f3491848f9ef392a48f9be822768fa6e790911e6faa0ce44557549d393cd25daff8684f54298afaaa89e8d2c2ac2aac5d35899374fcff86ce426d0786d642de0e47d0786ca5fad313d13f9ebf54940d27638a0d25597f8a93b463bfd27699273fcf36787fcdca19fa99a067fb1d0650c284799cab254bf62723)))
(br 130
(k 8 17 0x87a06cf31d071f68da1e89a565fe0610619a2659c1d0354cfb31d3e3ec9f978f70f363a1f134ac2a52d584cd328fe4b67a95c3469aa28696662c1c974725650a1a1e74f2a662c1d0d12789d1d8e44d0e0de7d9a679c1d375391e524c74ac18f47af91f0d7b8538a94fc348f8782932f3cd0d838de47a9e2a626c73eca489b6161a8abdd0fb5a4c508a1226aba2a9bd260629f494f58e62a621a72f57ccf958a12a4954f4bb0b5449429992b2b3160e2a24aa7298aa47920654a62b50653c89fbf859194d393b352d86adc2bd8e879319585ab3e9224e87b346698f335e4b54b61a2725d99f3729c9f0bb6397a81c9df723)
(br 134
(br 90
(k 7 13 0x1e433ca128dee45dfb2b15f071fa79a6c3dcf33ed9e2f9265313d4dc79c1d5e41e3e47b1c18f4743d264f59ebd09b4999e2dd6b4d5478b9374fe4e24ccf16e6514df6116a74ec4598e49a1eb72bc2bd16878390729495a0e49b1de75b16e38886b1a0e136478e2b715ef313517afecf45857adcf34b50749d1f63821d4151b3d7b03)
(k 8 16 0x9945d2b07f54a6af715ebca6b0720e41e824b67a9592b8b9e47b88b869579e4a0a86939862a13f9ea4e2833d9ba0ec71eea37e827a852549b195152484fb1cf230a94aed665a1fc41d3e7ba6c41d2b7ea8693937370fd50d276394f2343d9aa11ee8388b8b8799a9e62e27b8f74ac5c2d71730a4f33b988b2cc32c543d09b96a448512aa0aa41848550bf6ba22e87c1c9348c47d4ef3358713149199aa198b4c638915b99e584d328eb1a7e9ba2e7bce40e24cac2c2d554154943510cf43cf27b9a650c548a94a48cb4ca02f5099e20a82fd0429ac690fd4740ca350aab3922e51d618799f2d9e90f4cc5bbdd595d4a3863922792853e5dbf44ee1e6390e8b83e922794fc549d858d230f4fe8e8bcb60efb))
(k 7 16 0x67c5c7d12b9b9a6acc1c4758e6794e2a4c74760efb22e093a97414b68e113693144acb6725dc5c504795c52da3ac71b7d9419581a6b89253f46d2b2d8f88ba36fb4ad1f5a8af0c23ec38a946924a55433d0c726e93cd62a13e509068ebecd38d8d34cd1595a4646e3f31))))
(br 126
(k 6 12 0x24682ff1fef31295b9067f8838bc1c454f78e9e7132671f115508a74cc3ba2c20922af14e7fa4e45a851b1427920ca398e93a5e1b232b29989f20cbcd55425d8bb455799891d2ed8b05)
(br 134
(br 105
(k 6 13 0x25cff23caf9feb712911f0548d6e31de64151f4fa9c53879a9d5a37aa65b9167fa4a18e9494ef325283a1f0524a45bfeb623c6f4951f3fcafab48b2dd2a93107829ee43c56c95fec5)
(br 145
(k 7 12 0x50c95a530f17695cdcc70c329d424b9732a8f32718a678f22dc538a7459413cd9c8ecdcfe1422c95a95b3c9321eb1a6f153485b95acf0f2c514ebb4abfc14ea0d459e33e66132459777312e9b98e9fd0cfe4a825d5e9585392e6156b3ebef30879fec533c7f96f2b6185dc9e669b85bb0ea3a6f515ae8303)
(br 130
(k 8 17 0x95ded27ac92a26f0260662f724e99aecaa91e30ac6de47108499a771d284ad255317b8f323a98ab5856791d4c5775124e838ff30c4ce0e9597a56bcc591e6afa8e7fb1dee12a6357a2c92761a632b0daad6791d4c4ad2b64abdd63151bca624aabc795d98461a869384f87f67503379c47baa24101e92cf33787bd7482955243dd2a328aa591514997683141c2a863a13683daca8abe50a56cea935d20e79de6b249ca0dcc9b41c1e7079ba6749c099b29099574bb208389748126450a54379864193641c9b4a8f42c902568963a1e429a0d8706f1ee83164adc1ce2509031d2a83d1b4551176b12b7f99e4d9068f2ee62c5)
(br 135
(k 8 17 0x3168e8da5c7f2bc9f2dcbb27eb5a266792e5bab68d85aef7479bbdca0ad65dc0c3de72488a71dcb222caf3dd5a3dc3d4a858d37c394d95a72b5b0cb5d045798b25508af04969aa0bde56a5931a3a6f512f47bd7d06294a697b25504f2ff0aea9aa8a35323c942a08b32854e4dc978ececa3a6e0f3614f5379da26958a38c6c32dd2b838af99f4119ec381ca441d6319b255cd314e68e89849976f759c8f2bc7bc1e7e5cd472831f9d82ee8eafa58f71865e95e972341951db08af30c8d83a843f99e4f85d469065552ead1151b68279a887bae73b147bcce50744c1fdef3f52c3de771faf8b329c8b2a28aad661d84116af7b97661dcc5651d1664f97653a06a28aab686f3)
(k 6 12 0x61b145b8972bd8641ca433d8a276a38fe7a51c59254cf33ac394bdc6187e5ad7f4e68229d7a4759e9dbfc9f9473fd49506ca12ec312c832b49f91e9126731336a22b4c729e86f31fe5b9e703)))))
(k 8 20 0x1510f32dc9f3354ea7a5e5ed86a291da0ca44fa5e5ba56a8ccc14e9d7b8ac99b2799945a8ab455493ccd7951d3aa881babed630cc633b6b179a2aeaa8ab2ad5ce2a3dd3345d773113a1aa660831d94861bdc95c553322b51568f706b29175566a649c549d50d2456aaa282ad5446195f558e87a2a8639882ca4e1e5db143dccf2ed3a15a2091f792aa9ca84c20594e91a31d072eeba4105d3095d2354d095554ea84104591ee67a853a2966dbc8b2a744ad2aa25eab45da7256b1405d8f2ad076faaee153a2c8ca6281419ac850afa5da74bdca87be2434c83568b246a742053a25284624835131462872196944e84edeea8bff123d2f409d1ba5c555eed356b4a20d437d0f316483106a12ed3b9d9894d1029d174acb14652a8a727cc72dd9b25)))))))))))
(br 98
(br 125
(br 100
(br 123
(k 6 14 0x10546d5207f41586a95191655854bf57676c5d3513f619768fc24c1883699172b040942fd4162eb7)
(br 91
(k 8 16 0x42c24ed1464a8e2408525fa9d2445254687a2c954283b8a34f61e97a2cc30774ea067612a9d244ed50c5c368fd8c9169b88b2ae2e292fd3b4f120a27367a4858ca53bb78fd8cc5cb7a4e56cdcfe0fe9d2ee0e25645d1d9ca8b51214a4e1c7eabaa2a744dd1341e521774592a6af108e8bb929dd29aea8a2ca6a1f4f1604712c52a44cdb099785b5226192f44cab2b64af1475194561f030f14a91a848f1089d0451a29e284a1422c87a5e81a89e303017ae70f1fd0e3c4c682a4d3a21e3fc9d9286d2362a22a9d23612f10ee5c89d234b981985460c2b4b0218419604778aa753950be4849da4253b1fd491441a47f8da763ca12f14283f9163493684ac487936f1818eeb3)
(k 6 11 0x3e4a14daa4a51e284a3a8a8ba47c92a924251b78a8cd2294849da990c215a879e50978a8cee3c51526478a8d0a2548aa3a84a1420c5e2b9dda6b322a48a12266cdbe5094ae3ebb)))
(br 120
(br 103
(br 88
(k 7 17 0x8b15cc7246a70c72049596a9a9e8fa0a769a47177e89b0d64aa5d7a25cb781a444f54f1968e5c6560a726d5b488a752cb41e55b48913350f652afe97ca453c5da4c544b8a7238b8694d422da6a5564968fb2b8c89b22519848424795293b12522972ae068312b8c9fe1ff1b292adc5c95c665a2f74955519849d49e90324515a6884a5d7b0f)
(br 74
(k 7 15 0x2c63893aab24c29f2da48b71a6a72ad379c9522e3494e5377e8c1275f20f6d32dd0320e9640c83157394ae5f17106ff043d64f97fa2e9cc6c3ea8a0b751e36b190681cf56b1065592695cbe5228494c0d3945c5494f2b92c3c5287a2e9fa3e92b97a7a06d296567eaa53929d0e1f53b19)
(k 8 20 0x26c4dd36b723291a3624a94c3d23454fd465525e8bd5b88f9397caac1d556c74ac38891c55034a50f50af425e1e3aaa4f33d1861428fd24838190f7c8abc0c9ebe5562f29ea5aa13f5354257a077499564bc3d491d5522f469c9425d533d4d4fd15309043cee3fa4c3a916975496e4d90652cdc929fa494fd5290f40c549832b2f612297029d4e4ba0911c4754b92b4daa4c310954a2ebd1f25eadcd72f0a4c54ba18850dec8911b26e92cbd4b49893358e625c3c13f87d164a849d44486a3da44176fe7e90f466ca39a2c358e2508a6971159ba4a44a6d5222a92a334310f26d2b549f28cc6c7b5384ec3c752456e08946477978a69326d4a455192948cadd8e87)))
(br 99
(k 8 17 0x47d1520e2af3b54c858c85ae068cc7d274550794884a1d6b54df2ab22a8c84aa44b1839dab70c616653a9b2b14ead256a9aee3212d4acbd57d194ed2a4ad33505631f4d6124cc4d10943962ad0c69113343a0ebb8a88741c59cec4ad4241e5a8fa927c8bb8ccf64aff0f6496329b83d9569729c37a2cb7588559ecaea7e47e5a2f68a3fece92c245d92e41903194ac8c458a122c7d5b5065285bcb47d455221232d3b4bd4555a16f2d3a845a2a914acb314ead0de3da0f0607f2d8d248a94a92847f8d63f96e9b16e7fa54318f65bac40ceabace3e37abe7fa1e971713db5a4ea989697363e52a3d3c3f55c60d365d8fd4b5562942ae7294a6f6b31c7caba4e18cab8fb1e4955349e8f3f8b855c7c6f53c9fd0c5315653dae460a6ab2cc6b17a8b26d6f13)
(br 91
(br 89
(k 5 10 0xfe53c5c970d29e92a29626069a3a36792c5460bd2e06981a764aca519425830f0b126d2ead)
(br 94
(k 7 16 0x15b2f69c2349794c3cff117378ee3895a1652a18d6754d172b52f4f1473f53d4aa2656c8c2450f215464991628c87cf51b25ca797c519dc94c1d2a28cd6328e20bb1dd2a691c45517c755589125d5a7914651d714884b923298795aa10bb12a438f291a4ad2455fa81)
(k 8 18 0x43cff09a790c32b6775d9372f2c52344c1a55f5190a4b8a325d2d3a91308653a8c9b4889d94aa38783b9fc91bfd1343d769512f5192f2b45b96939428519fe7687a2c2534b28cb18ba32848244752ecfeb095a4dc5c94c1c56c6509af8ad4a40ea51922aad76721575d5d8c1ca509a39254095b1328e9bc8c244ad92c1c5969254d6b94a72898489dc5f3f8bb2b6df179785c4a5244ed97a6a894e417a0e1129d194b12392552ca3cbca3a54ef2914d949871987c0c5ce5292a1228cc12750912a4253a5594e9304ed96528aa840bc979dc518aa47948a58cc0e1e296a7ca541206a7a729aa4684a332f12f94a6b0f081dfc40a565e9325e9987e91bfd7621287c0c4ea855af9)))
(br 83
(k 7 13 0xff41c471cd534e5171568b9fe4387fe0d470f0975894643a0c254816092e5199c51841d5ca341d0e21c5956639a542f55248a8dfe50e4655aec548ee8397a4884fce62b61ea92ccf943a2e25abd07b1fe36438de4b90f2ecad84aa49151b0c10737d7c89cfcc38b93f4982c70689c5e3ed3)
(k 8 17 0x14747c2f4f244ab50f13b0ac333c86944a0c0aa9ed1d063ca1e56aa443d522592a850519a4c6258b62c749b597318d3354c4be4b3f4ac548e29520ebf92ab34984994ab32565a4cd0722a9aad697b4683aab1f43c96c5d7abb0a326c6b24d0648b4c4d4bd49a06768f60ad58a5e8cb4d038ba7640d1755856ade7f13c6f598499032f576a3cbd8645c8319c96a2e912b4204b8c7df228b2b54d354549b41c9d2057a17a798baec4667a4a85ec25629594610e3b9095e9e493224b15684a89a792242f4f2a35dacc5d9660ea5d9e489244a9518bd4665ec37f837ca48c82784e9343ade20cf23faa45eaaca50899ba4aa3042a4cbd1299ab427f9e48fa567a0853ca1c6f2a54658acc0da4652f4f4919a82e7912a9d81a12212792057a253038faee1e97)))))
(br 124
(br 96
(k 8 16 0x5744dc9d3baa44c854c15139c93d44e1eab0932847741a6c498feaf84296d9e942aca54499064da33130833d8a9152a120d27056790524d3b59a461b48b4150f558ab5d9fea7117939035950d94a0a84a4a51d3d23284b3c67c5d271daff28a8492f9c8499e64e8199e562eaa8a828da3297d5c4291a4a9294652749a842733d272aad3653034261e032a6cab4294a518fe4ad248d11a9312548d099784aca61f035dadc4c9525089fa06b2a7729207251563da131f1565390242942549d6720d6a7246379daab0dea3acd06c7)
(br 132
(k 7 14 0x19e33d3233d523ca14b9236b0a468aa1a63a1ebd22a91ced1f22a31e468791546d5d435055ea065863e43d2f10d8dac263a4697a0a8aaf491ced1fa0984aa90d9aa2a4155552d2f9d92b2e69233e068f9451fe86a1f4b09340d3b47c56b3e4a87cbc33cd392a2a53891a533763c16c222a87a528fd2c17b44adc56b3e4b2f14931e4b0523e94a5eaaa0b51b891b48d2f28e5d91b95d2482a5f3b47e8271)
(br 78
(k 8 13 0x21ea1495054d541282a50f28281e4e2309f4a52a6822323ca26a51f56d604ad408a943cb890eba902c89476d6054315092a2a81468a4c56d28c95b51c94af425ccf51eaeb2a4d3ba0845d1b4559e7fcac52ec28ca7a8da5e94c3d4214281cf5135053310f4943ccad42a0c5421ea95a47950ca6e24957931b1925f615c4a1c0d14414a38aa52a0830a6649e1e95cf430a8d2fa289aa2aa0aec7d102adc08a29c451c56db51)
(br 84
(k 8 16 0x2869e966791ac954bc3a966a32ac97c6c8b15197a364bd7618546508a316697a370f21f2b24a752b52e495151270f69bfc4983aa8cad4140ee329d4ad5192a82c6d862191626a5167a89c3c6f24da647c1c4debd10e835da9cac8539ec86a7e871bc285512a8d2a29d68e0ab1fe1aa1204a51067228323115156db1722aff5684c94f5750c8b97a4d94d76c710e4991721c9ba5cf255d6b44d43b18934bda629d164bd518d8b89a44f6528cd14a2ae47a11ba0a570d4652523345034c354230ce4ea12e3c9c5811a421d3f46e4a828c324e2a0934392e44956baa122aa88d23f8ee619124c8775452653a055acf)
(k 8 18 0x28b414a44aeb2a2a84302a12650e0a19cb1d0f2ee2608b87a852b2ed460a651acca129440aecab10a2889e8e28d8fab32952e61946508b343da6ff1495d85e9c51243c815091628546b701552e458d2bd508a11f55a55b3cf214e1094a47d032249322d5a812e4a336947226a72ac234bd3fcceb723e448b329c7d2e4a3418b79589aa82a89734b14a53cf48b87a5c2a3475052b43e7610eff33d7ad316620b511648fc6cd39cb1cc315)))))
(br 132
(br 96
(k 8 16 0x4b4de879feb734c12d2c51387ca5233fd6e6991944d9e19e777bc342ec7b53882a5e4ecac89c34f767aa455a0a1630746dfe1bcab157493fd6eb328e48dee4a4ff4145b8ff828d6678ab7b9de7623a58a5289aaccf3fe3e14e4e889588ff2dd2a89d7448d1356d299f889b3e6ea7949474958fce65ac70ee5c8a3c15568996220a8e962ab2cd8e5da0e41d050a39be3a2529c9be0a1d4ab968a25b52546cbc4960a8994a58b3d6f03)
(br 88
(br 91
(k 6 11 0x4bccf48c0c850feb314a81b1c2925c8be930be8559848a14534a98e0e29199f2f4de06970c62152251894946851a566638ae8718ea6a96cbcc733e066f)
(br 99
(k 7 14 0x48c528924c9192ab3c95bfc7923a0de2fcfccf9195d455fe04b0fd324492aab23ab5a46cf21c5390eff9d9a414ab325a9596dfe55a5214c4c92aab9188ec647525b2b4fc525feb326c7c2792e8f8c6c385247a448e62aa5c91a367ea9d9e02992c6f2252ecf43889195354151d2b5560874188739a5dfebd2520f61faaecfa38de9b81fc9534a0d568396703)
(k 8 16 0x47c0d64daf49309d2eff43c1372f43bdc7f0a943526a7034e6e7ba44875e8488cabd21d5213720f225c93725e7ec755b43ef22464dd5c5346cfd8697353cb926c910f32ba4af426c6556c8914d7aa92525fc8fdad57a39164752947e5f034b842aa44baf54ecf2ac0ad1b8e9464ae5e26c4752f46e662d72f4ad1b2b91d4ad3b8f8388db2f46d269711210e8fa0d0f3682323faba1e1aa90419a68e4292b4ee3ea30750972f5ac5328e3a9595751c9728e1e419bc2953f978878d9fdfe1360e6ad1d4e21bcff1d47326d2a5ca5e0e10787a3e931bcab4148790651bfd4eb3)))
(br 72
(br 160
(k 7 13 0x87a1ca31fcf721aaa8f79f99e3f48ea1af7a4935436ae5d91d8faa43de1a67a2c8fa1e43d07948539a91d8289b6154f4ad9e9187bb3a99cd53f33d1f1ee99a3f4925b619792f4ec152519726f7bb0c2c293569723793acfadaf467a3e9d9fe2474f4fd1f3fca614ecf3fc53ad8b73dcfec7)
(br 168
(k 8 17 0xc70da86aa49d28c8698ebb21ab7054b3d2e5194e439864343cb1c975b9157f8d333cb73b17218643a1ea331c25d4645976b7adc4bae45bab4f22754f2244d93a8e92f3fc2aa5d0f51da4a210d28cd56d574fd24715be80b7cacbe3a998b0abb2f46d3392d244d8cf12cff4493a33d5b530ad92cfe0a5847d16e56ae62dd7355ec3250fa3ba1e5f20c4bd36b946af4aaa0a0ad82972468f2cf152a5bfc8ec3d7a1e48d11aada8e1a930a33c8aac75151e4bd236562f4a99f8f763c7c2542ed5d414ad92a7213a9195b6f4ec978ecbd6ea7a7e8f8bd2b4991e48b274b912e45add9e4158f03)
(br 184
(k 8 18 0x495ff2d43c7fcec968f31f08317c891ad075d8495fea7a2a8fab4a343cc34b86f4edee4bc59d2531a7e25cf289ab49d6781be0a566269b0c29524c499e4a9a5c44e8e87a9e7fa2a53d0f455eea30cf3fe4a1da26ad5baf45ba662dcd31b45e9a687276a3a8ca38eeada55fe16f3b41ca74b6530d1fe14e5ba7e99a26cf22aff968b79d8ff8f84149b7fab46f1fe94a0a89add7ac712f5ea3a7e89d9b57d5b42d3f4adaa81366f25d9e9798ebd0bd92a2aff13f2f59e55d4e9382aa424a89adcbb24aa1a72a5ca54797a9e24e7e15b135be6e8f82dcbb3ccbe0e2dd8f03)
(k 7 15 0x3fd2d4ad154a4f748c24aff47ca32e4c34ba0e53d3713696892bde9228e572f146ff5b8ada7ead2e59ebd0f72f56e5399e8b09292f051e55a23a2975d92a5a4b6672f5ba3e83c0c5281fe67a07254b57ac2a2aad0bd40e6e7fadca7828a72ecb77bb1c29cf733cff4bc21b976256d2f64a0763a7ea2a51be91d48d3f40eaaa9))))
(br 56
(k 8 15 0x14a5304d5994a454342cca54b9a74b1ec9518e31e3e416064a9848ea56a594a254c2fd14e65d2e698f74158e2acd32cd165514e63a06a8a74aaa0a67929415154746351d3cafb0d9d92f12a82a5e13b2b4191d3a976770a3a5f1d6794e93a481ef1daa955bea2b2b4943de57494fe3e2ae5686b3ab3cb32ec9531e061ee8294b3dc5b86cec8995d5f61a855b43de3a3fd762ee9e48d7195d245b4f795a7ea4a2b1fa089499e9721a8aa4a4ad0d564288f486a569d9e5558e91d5554194a1d2324aa4a2a5da564ae3af721e1e4ad928679463b2fb0aa414b4990a82a5ca744d660f7a0c34fd548972ee06b9)
(br 160
(br 92
(k 5 7 0x792dca910687af443d0d34d7a21ebd5484bcbca744d6661)
(k 8 16 0x91b0cd333c4ea2682acc468ca3bb1c28cf733cbb33abd42c3429ccf878ea4188325e919d4990877f8f7979562aca767a169221a7ecad0f474992468516e760f753a932b31d3f8f88995697a149718e82a0d7aa922a8ea46528379563592e871948322c2c9d50d5e9134ad3f8f8ff19e378f797a0a29e46bd067af53b8e8c791c3448e769ad543fe5a435154b48b4297a286f791a5e82d843fd4697a0a89c6421c635d851a9eaa4b67f1f4c9843fd07598772ad8e21e9733cb35e863acc6b0ce7755425cc733d7a2771d4552d48e1b6110d42afe8fa27193092f17c919ff3b27f1f10f1d52e418b2bd0bb4d96641a147f94a21b9125f611657a0c795d151d8f98552790972ee1a598a3bdc556381fa754b94a3f5068f9dc20d2e63a1abd2143fc6f174a53ba264bc83435135e9855289))
(k 8 15 0x1152470d2744d45d28c74ad23a568c41e45f4b8fc7fa468296c2595a4d08e9e57db08a72b46d19482bd1ee29c9595a7f1f19f0312b2b46529d7a818eeaa856c956d6157d4148dd57223fc86c8c256571f19f038c84ad0328c7491a3aad3fc4ad9d40e3ab29673fda16268a4762abd61417a81c75252ab1a8aa470db0a644757a818a3419035d95a4d459af47bc3451a55328902652e14d2a44944655e8972de06b9))))))
(br 140
(br 118
(k 7 12 0x9728d61156079639642371f4b58e837eac54110d9c863a5686c759525ab24e4a725d0620c3d7ea144a91620e9522dfa42a1aa111d63a0e6797604331e3aac8cf31c6d106b1204d33b0cf25caa3688ec3d0758a4c2970d53c7521a3ca929fe347a1ff59594ad5c53dbaa86a231ccf29d431ecb8cf467cbc25d232ad8e24d1f31d2353ac414a9dc7d8e5c85f494956798672a9)
(br 126
(k 8 14 0x9dcacab4fc95c8cafa46699860f69521cb92c4a98f852ce67f1711748e3a5d82fafa91c5d3baf82cd063397717a791d14b2c54abec5c3dab33b2564e6af238f8834a52b9fb1d2f0955098e5d86731c31d4245d831d2ecfe2a3174acbba78abc5c8bce4bb12a45966589732b97adca497281a5e081a68295069744d6317434c79c95218249c0c4a54a44d6f174be3acf10e8285ba5225ec3adc5c3fa3e5152f0329e3b07)
(k 8 17 0xaccfd2745d2d2145cb05150a5264c12e65a548a9958b5ac53f53d4d1159dd2d3d94a822c4a95066a4b5751a4852a62f0f09354a0630a5a12996a94b960aec7fa2e53891d658154ab460824d4940c7fa0d5221e7fa9c9745c87b3cc11ed471a31c29e4eff33c51b04aa21f3d4cd0b1d0c3538c15b98e6795749d2d0992863a5c8d296d462f391764955a1574ee1b2719f038e84f4d25ca3acf23b2f49c86a3ac79c85509fa9d9e838fe23b2b1b56e932b231d3b8ea848e8b3638cf2e56f03608ad5fc995549387f25ccf81c75751f53a41e2b05)))
(br 148
(br 88
(k 8 17 0x14e1fafe51c5c2258f1b04f6da3ec5d0363a0e25b1746d6e7520eb19269f9165194e54a060955c52f96a83175ba444be3691a3f2b0b32858e2dc69594851514a845a94752dee32d5042c92aa18bce4a08b75c82f4854b9a6cf2ccac8f2a0b1d0614f230933ca821468524e5ab705e9be2e25926d348852aa2255221232d504a560adcab34ccf878bd95863a0c529e487a15430d2862f5535645bc0e0e95883a5b1f57cb733d59b0867c7d434ad6941f0a20695cbd59bc8505814ed0b3913b286835d86c7467a6e26c8941a56488cf2cc51cd2c716e559a667c3c3c98e42cac3698e9186c544550da396e0c793a0e7f4bc1527e92d032e72d2842cade8e12e5ecf8ea4611681b1c0ae6f5ea6ca329d0707f33d2f81adc54a4d221274bd6e5592f031a507284ea1512852b22e8e9fb3d3b17a2993763c8d2f24d0705)
(br 96
(k 8 18 0x2a49307b8ba26678d6a741c4bca353489a0f5d818a3207135992b2ee92b70f2c722e838d629e06f26e8e959ea5f1746d6e0a520d2a35cf451e2f4b6394725f1746d9efd0a72acbb5496681a0e5256e1e58f251564990f53a0e142315b9076384a8d74b5b48fa8c25b494dd6e83cbdfb1d0d60934590f8198e91967375b91d4dd9e4dd1743d0653d5f4fccf4769222ca931d4e1361494eb72ba7ea951d4a89b0ab5994a4d942b709cdcd375093996a4e81b1ca78982cd2d8b853a4cbb87adcd316e9fa76c7a582469a8e8fe5d8951dc8b5861e2be87cdc198b966b751c3411d2ee4f0d1269dcbc9ba465b45555d4da7b1397c0d6e2acb71565bcb4475075596f3b40d8e1068e9232d25ab284f95a96a12a422c89aacb92a68e9fc0d9f05)
(k 7 14 0xc3187512ec48dd4ab054c0d86598de8bcbc958d71514196889c3c9154889a847186a2a454a98285e9524ca45facf25e14c5f26d222557687c1c12a7921542454e24bd0f12b5e9bc21e8b819941548b2246d1d57a4990a3f6069b11a3a83d946530ed2aa148adc22ea10bc9b7ea2a49e1a19ea91529182a26a7)))
(br 118
(k 7 13 0x16d4f4f30345d4111b18e791ee9e9468d8b8b74f4811accf81c9451ab2a5897d850f8ecb48b8c71467b9625590ab729e765a465a484961e2f98eb74dd4f4fe060a7504b1878beb7498795f48d0f2a091a5c94a5bbdd9f0d)
(k 8 16 0x284878fe634ec31dee40ca187aac1569dc3c5f5ba4c5894218e81d1e2651e7a1dd4d14a9b2ddee1649ed5e6ecf25644c549177328c4d94653b4c5d6e7815082156e6798e7908328e3689df41bca334cb73494a1bca54ca86924fd2b43d4f33ca696641ac667d1e762c54b14f16ea35cef22daa659d1c5ad4734ae2c4cf65b17055a4ca7abea10ee25542afc5d2f4ac45c6eaa9234765f035b9a64dd134b51b1363b96e559724aa3a44d232dc9550c5c91a2e86cac8e90d47542c0acaa924abfa265c8b75096224d53036782e91b5960491474586b229cb748a3b2d0531ec914369e5b99f030654ae2e5ba46aca3b3b638ab4bcb709b5491d2448d6396e4aa85ef05))))))))
(br 131
(br 120
(br 83
(br 57
(k 6 15 0x425532ec9f97695a268f854e9ef357d1f4fcbb4ae523cd3f2ee322c612c70bb4a90b638a18cc843b58663893a1ef351c37a0ac3ab858b4c878f87f96d76a9176b3)
(k 8 17 0x7f9868122e9abcd0f04eabd1f06502ad20a3b4b7294c35090f4ad632918e3cd473fcc35797b6917623f2b2f5357990544cbb8b9fe2850525d86a91525b496a6b9126b19588a989c24a9a6a182f315abf9423cd8258c5c40a1e58cd414ab8ab502aaa1e50c8632304c322e9abccbb948b322c6b31c4b5e6879da9aac61248d9454d3579a8e5d85b8a14ac84b3076d75174d5e65db1cbd948ad23e578b108d4acd5537995a3ce1e8115379a1e55b0445de6a18c83ea6abcac459af6120ea2bd365e9bc90a0a4bb0d522dcc30bd55caf49d8e2a7132c62e0a2a0632954a5092a66af3166415865bc3c578ee47d5284962ad08991757c650254aec362bc4aa26a9bcc9d1d489ab50f15ab12a65d8ea87b04a118644d054f535798c12bcf330e1e5dca47f8c744d2194da42ccae17af343cde61aa454896a6b9126b1958c24634f))
(br 99
(br 149
(k 7 11 0x485272f2be11e93979ff3b1422791f731fe08f38a4e5e8bc7c23eb37f847dbd5b79dec588d6828a95a46923f097f85496250976931be5e4bcff1bc57e768f22de6731e63fd3f1ff1f4567a24af3a5a2e494ff45c425271f9792922b37589174be2689)
(br 93
(k 7 14 0x40c6a9e94c234f2ed1120ab195a4910c23ea2509478ed3fd361e4894bab4244fe16d2e4984ba961d9e44ba55213b88189a2d8ee5b8772365a7f3fcd640c7f98c5724c774da942563224c819033e9268d3c8790fd1325512b303ca4d294bd0342dda848ca8baa43991246850e5e859dc472a63e2065e9e521414fe0633ca5cbeab)
(br 86
(k 7 17 0x8b12f458f67fa17213b4ac9fe368a50e4fa188b27680fa528a46b308f28f26ced07b1255e8b408acc84450a54c5168150814b213c902a140d63191422da5a85a2e818f258845024b114a14a046d1458bc0e3228503b4a2438a628fa320f2229137192845d2e47a33454b51558899c5e27092124f5195652f425daa9)
(k 8 16 0x13545a2f2922658c244b8955286f5492758bb44988b4d94a425526d05ba4e9d91d0b458c22c8d299a2e54af4848e6449f4459362b96e7f858bb47d44d8c408d22ccbd14c8f22c38a121bd132334b598a6254c1b2a4c459263da455e0f24a9027f42c771ec930ff4a92d515254555789acc3b8ed425134995ec152845a065791ea508cc0e6e899a69317c49a556224c95224414953c9827712a449625f0fe3ca0a5892ab3558928ab2c62f2d1028d1334967a5d12d236535d034a2eb2bd5084d46b5752a206939791958bb44992976d3449af552f3))))
(br 91
(k 8 18 0xff51d0544c2d8c650927330af1dc7324d2208d1fd5e3b8e649a450f2b4f28ca2c44d3b648f62ee320a72d4648917485122a115e488f642943134a8950952991289cb553214da2ec5da052d318ee2b5192258630c2d8ee57a445891384912ad45c5c92a1289925048c3d274667a84a544d91e26c8f3695d21e57d1d2b132665099256d872128e84ac6522ac5153394a5a92a3240c4c44d76649294d5229514aa28bb516332111e4dac62e4851744cc9027e2e4a4aa26324952ed3632e0c1dd161d89315d366193752d0f15ef616136cb53d5744ba5484cd51213324cf3252be19a1f132c4e69197c0c244ad2ec694d4ffac90f2ec0f25326d164b497c0e2e99a465225489cb5354548ad8494a669aa2a9184af424d039b92a2428521e9340d925e8792f4715689340c1ad05486530f2553a4a476c0d82b3)
(br 87
(br 167
(br 97
(k 6 13 0x2069ad1d0b2166b10b25cab34e2e22b534d57a496072f117a3ade9ea524642c25f6488b568e248976790ad4591e6bad881b25655a5194553d92c848b9174861645cd705)
(k 8 16 0x2b4674dc54c669b22c254fe21a3ed32762c4d61166bada5c4252e9794b25c9559aec358a511346acc4090a3faa59211a9b22d226f097598975d93627e9ac65da4591725448a2c8bb4cb337c2c59a1e2cd170ccee3180ee47aee5a9fa6b1722e5e91f2fa589d254de20a7723da612ab32277366c92c3d161252549d409922563e45e166f2ed36f3077699162fa268190b11e9a916a928eb69529511a4dad227552bd23292c0de64fd4714b3c96335485038789528e40d174b9523f91e793057602ea5cf23490a8991317d1e38aa592ab08f97717408bb2b53d3f4ed17d1354916152815e89d0fe85b246b19cde3ccad34d8f1e69aa0635d1c588778c97694889ab4f32ed5317081aa592339bcba7b))
(br 46
(br 178
(k 6 12 0x4d4591d4a511a950f356e32908522c8ad5e9e48ca0479a12b11168ba841564a899da2772548606c9)
(br 189
(k 8 17 0x98b129a89ec8485c6d86cc810902f3624b4aec5913145ab4b4cf64a0ee56c9498c84fd8b8b0b129ac95daa90b33cd52509353f62e28f3d41513928ab4bddb2924a4d92e769fa0814ec94ad3f446e4a90a527ec5ced5489d8dea99867fa43253b566575613f52181b24226ed42e5282a42485875925e609132c5164a82cca5450a56118689a0643d2b2ee6a9d1daad5489aaa4952c57b0908745d5290a0627571408a5a5f172cc4ec0de655e1f19)
(br 200
(k 7 17 0x3a95a9a9e6a916414cb4cf4ad548b214aa94a902415294bd3b458c22cca5a5e9ebccabc3e6a3fd2f606423cd3b4be0725262908b2408fd548fd94a331716681a0a312b4a169ac856726a22b7d64cbc8ba422aadb05548c94d5893cab22a4813cd0f8cb0c4965e56a8a4592a4c5251c515312949194a66a8aa75525b5611e4b15ec243cd252ed524952f4d5314a4fd4662e32446a6a4aca5093f606ed)
(k 8 16 0x1314a5190a94f696b5a372523282c4c1daa9928ad8c8d47f9a6951e685c7c47d2559ab64acec46d524152f16451ea729a09864dd152c612bd1622c65256898a05924a4f321294e053b0c33f65e30e0a4a9dd524952f44cf33f633171925ad7f44d314968e85a7a9488ba8282a175d4a6e613d4c55a87976a9125295e92550e3f21097bb51794a1224294c5d2f4ee4a4a50f8cc0c929371c4959d8de60503979566050330469869c65025ea5454a1c49612949027979895304810fa45eda2a47d92a7a711173b552acd857735))))
(br 178
(k 8 17 0x4685224a545912a56c24b09a3a0a952f5e62ccbd0b325e1276a5425d2aa55d892cd5094661e79061c65595da1e8112ab10f38ba1ea104c503172cc3cc0ced8c97aad25e408c609a8127a89a0690a34a559b244a4873caba235920e88b3b502254929e4813266a49443e528ca8e8b2564212b2f51c929624abcc92a322c8919089ec32ae06282910c3ac9e4690f34a65a9a963095e91c262569e7174d5038c881a2e9097b6b24aaaa9535182bb94876a555d4953540cbd2c61224a8d29452c8409d209e46b3b85240c0d9231)
(br 35
(k 8 16 0x1153f5350953c992ae9524084f24516309294f4a99a92f22d0590848cbd3b08cab81c944a4f264a264a4ad3cd524a52f4d51b4b51f4557a4ed2f2b492bce070912f9485ecf5674be6a8295b495734b6421261275335cbcf313e06c312a21e64aab1b5852f47c9b977194955212b252c4fd4252d25ea3c4d1f81bb487a5a9aa369095609e95a3e4ad2f81952f3051e568759aa697a073b152ff206ab928ff34d2b2cd134a459cec59aa2ad9525ebcd03162ab84a161733ca2c459668725c9baaea990c4592f5b1354ad161bcc94393a6b152bb42d864d495304494b17992a9b89559a2661aa44a9567ea1296a3e89c0ddb7b)
(k 8 15 0x296416a243c75c489ab8a625455a9ec94fd20687887a36c345c9fa2f25a3857586608f392cf4b19a96d0ee54966bb5293744d2f76ca44c6368995b4ad3b929da81a6a28e9aa4a76aa495a84b194a43690667f9864b95623e92a5297c5cc322cb30cb03798a293a9ea4a813b55a3b5254c61f190a54c64a0c34ec966a90a064bc416628115192a527eaa62e3f5dac916226cab0f295295da9284aaa4c9ae9032cc95305133251a1e445aa452c4d5a2549aaa4b15757b09)))))
(br 75
(k 8 18 0x6497c42a7a50a548b042cee49b252b8f94248aa42a516ad0d6508a2a6296c255a0fa474886f47e56bd08f4951249d1f4855754c2c63eabc5c39a6b3b12a9bc2c428afa14a94aa6e92a1c3fa4c4aa7703648b11628f47c24e3e71568bd414484e292a0a931be1eb308f91e772159210945e3ec9549165e8bd1c5255689e90ac92b482a424155a87c943791e51e1e5ea5566ab0bd4b4852b9262cdfe76a1640c810ee24d478194248aa43aa1e48af45493e5e285190ea23e6e324bd43c7d2f8e22a53540d17929e45493e422f4b34384b65655acca909137af51782b0c8491f998ee2f32903ba95863a92655cbc558f661cf48b9564e8be449224da5606089499f4551264aa1d660fa43b25190fb350aab303ba54b8cd63218a9481a6d021174d652bc92b4d612792057abb)
(k 8 17 0x950d66947cbd24cafa6c5497ad30bd4a94a4991f5491f3790a26c954958269acc17495a2ec940c79206934a90324cda468f31e649c0d594255a3b48724c2da124bdda7713b40ddb3d548711a48120a399e439a6c14a243cab43cd0337877325da8ba12a90de84a4e8522c3ccde848f23e8794691352a7421d1707c4720a8fbfd0b5d90587b05660ee7944c9513576a2e27e3c9dac93cd6684aa48b0769dd3d5491a59b05560f38f956a91e72b125545357f88b85a56b369852a4255a2cbb12152909275761e557031214dcf2b6acd868f))))))
(br 132
(br 100
(br 129
(k 7 13 0x8aaac7b24c4a65e8f932039db4e2b12552155a760531acfe4dd3e2eb304757e5e51e3ec3152126711261fcc2b4cbea24dd4b18ca94895545ca8cd52f49449c7642486262a6b4972932ac9b58abc17d2e499564e95a1229d2c52a244b14d8488c27924b2109b488fe558e261a54ee1cc474dd66b7)
(br 84
(k 8 20 0xfd00dd0e77265768f2ac3ba3af725c3bb0c908976348713a6f55c0ff8121c8e9db1e44deea7cd4878ea58c852b0479c5563dd863d89596737123259d8959754f3df1e30c453deae091da7e922928d6a61628f1a46f15a769e447a4a378f2a52747509d2952544c693582e598574ba8a85a1ec74e28710e7f23a38a44c210e4fd414c52b2ea9f4b08f599563789761cbc2b66a8ea4b2122a8ea42f73babc2cc9b438be3f8ab21d1e11e6195e7113661a4531484ee8511e9f8b34fcbb9d83b92f3ba793b4fca3a5e37d3d5e931fa23a9f91e8a9c49f97d21494c217661cac9334cb325e59c5d25484ef1f)
(k 8 16 0x91176a5264b926c9d92638adcd32c416252b4d2e479562ad7b175862ac712c56f17050cee488629289a69cbd3522699c5c16f4343d334fec3299689d34cb1498598ec841e51e25e8524d21162172b12832f9aaa6ae88f1d4411c52a4b5254dc9590d3c4a6423f46d589da14496c8442ac4794a8992564b651cd2e474a79fe47cb4254778ba571f6992f44c8ea4a89c8421c7f24a3123d4a429377b242a59218986192d944bd35908c69da7e769138b89b79d3d5eb3)))
(br 105
(br 87
(k 8 16 0x3a9268e8be989ac9b44c9691d4b4c27e89b92c2f9850a4ac754ba54c70f207921e4a9717c850c63b8be6144d7a1f486ad2a1a9f2d12123a2e1be9f5514a79986794a8f31ed8e912cc95a1a43c3ce9e4388fbd86b21d8630cf324d4e11735966871ecde3cca71adcc2b72286d5c29d0e4d91e1146b81a984d4351325ca72ba951e656a3c2f415a0aaa913088f1d485244870ea4890e953baa41ec935e9213a9521dc9516de612a58bcd2f0de8691e3195253a4e562ac938792b43d66b9)
(k 8 16 0x12152c4ba2c10d79a9d8258a543992e53956c70c12a52a2a4c73fd62b392b4d525a582c9dd191b4b9094a9de67fa370d2cc47cac7f8a7a7c5d0b5722e7f85890e47bcc618b997c8490ace89a5f17458a73dcaeca52f3fc9714f17162132a72acb190a32b6cd41e74f94a6abf9fe87c3487cad2a1ff1d2b52b43c8f29d661ef5d0ee9716236c558f2d1418e9224bc4bd1d4143c51cc3aa9fb2990929495338684aa9c51e428eb0cc74be561dd211629517cb91625594a61afaa7122bea3a95b1e2f1f09bac49549445d623b8c64c9529107926489031c94d6912a6b17f8f6558ab8bab4093b2c848945d15978938fcac23e94c3562b09524cc752e0a0e3cb12ad0f2f3cdee0915692a6107b5690d584998ea569724c9b1fe79aa44b92654aad8ebd))
(br 85
(br 88
(k 6 13 0x137304a72545ea524b65e0a992d0a30a9d830f09529d7a1550a6084e753cc3a9e6a920617c7d2f4a940c958e8a940c952f52d79849a5c5492a4ba3e1eaf0e2ad1124ca0649881a5d1b4863a40d5ac7)
(br 96
(k 6 14 0x43d1d29cc70fd54a2e5da0663a3b2f0459365d43d2131d5e96a065dc4c21e8e88e851cc8d599e65797610a798ee4694b4b22e1a04994ce34123cb354a1c89a4263a3ef7)
(k 8 19 0x126c725e4764286839aca928f7211768ec340e66f0bd674b4b91e7911d4ed1f6390a5dbdc81926177194b46f1e58e4590a9528279a328797615f472ed1943e6204aabcb3a38bd4ec3e754645055e5ea06f3226474ca9a82fa529dabcb352e825ea430fa988b89fc75ef3713a7ea3a25e96438456831d4951f7b825cf31d3b457bdca0cbe1e7125443cf39792a7bcc45d91f878c343486c7cbda08bb8cc84ee485192543c81e9c4ba4c92a8c9d43f8be40d1e40dda3b4958caec9b8175164e8de7149495578895ebcc12f3892a47974ed53d1324a89bdc3c92b0d23b21578d23dd218f8775ec3cc2a909894471226429855e096d3c8286a3eb0c85310496429b974893dd7a598bd4d4772cc934ed532f226ed8785e9132f517a0a32af30ca77988b9272125b2f3dc4bcba899da7b94aa93063991e3da5576b9)))
(br 135
(k 8 16 0xf757a149522c077578fe955d8a3a3e955990a4e916c10ee498d63998612d2f49e7badcaf45a442cd1e5388f61a642a4bd438892448f255862ed263f93b1bd2f2b4c35983cd6617aa5d1e429309aa5f414ad0e5ea421ee8b6187149aa424cf35497ab10c324d76915784a8864391e89926618e645a44b12cd6e7902f52ba9cbc29a5f4749a864943fca43b5299b9724acec96a7628ebd4b512b2cbd661674757d4e39859a4d435d9354b44b68e5853746d1f4ae53213b40c28b5e95e242b317d265dcbc5482455f212f65e435da53bdd8625b3715e950959d8a25797ab915e4297a49a456e97)
(k 8 18 0xc753a06429363caec9d18e59a3e5bb04182b3578990f21fabca75dae4818ee45ab43b90d0ea714956613cff3dd4e29c9d10eb33dd761fe8bc85316387722e81926af26449932ad1cc3fd1757a6c49896308795e9ee43829abc7b26d2ab71254ec1161a7babd2a09523abe060754aa4a775e88f4dd6e4cb0c0acd8e1ac31cd2a7ba9c4846b5693626caac0c935b94e1dca72f52ac7488b321cf709b5b90e499869144839acc7b16681adcaf17ca7095accafc995b818a7a87794c6428ada423a871cd663fd4e475432455e61588930f649a44c315e4dadc2562eb3012d1ab33c8a51ed2a7baed7218431caf4a8add042166f5947d5186ac430962a903d94e992bcb73093747ca758ab4b908d4a926818792556614e5cacd034caee3297)))))
(br 118
(k 8 16 0x2f2fd4ad352da7baab5d8ea4aa912b7e88e9e64dd325c976ab609172cd694946d64cc415f4124412aab57a84a721e975490344c81a5535584b3969fa2642a5135786d2956e790869530f195413ca5a40caf89aac8990f594bcae9418689ea26ab1ac9b54a858250495854ce2b330c53d22a0abe5e3c92a2375d5067aa90b0c0d2a9aa7a59cb459c4d9329021542f33255e5d8954d49aac566638559928b94111e23d0e4a962ab0ad86a5cc95793f31d0d3489721a79ac526186979fe79abc9b0ea79a9cab2671750aa6a213f54834ab2a964966af16699a5cc719299a2655aedfb19)
(br 126
(br 140
(k 7 14 0x282c117b5796655a3ea9053a27712a6828fb1c56e3e9f858d6ca747c53ace7644e5e9ba531713b4fd298b98655a270309757a264796e2e5861fea9a3c415175ca5caf44d6622e9f8ee6f12ec323c9fa2e89acd5226f1744d1d30e06c94344a9526090e15ea917226c9d2245b409531740d92484c7829031fe4bcff30d2a82ae52ebb)
(br 100
(k 7 16 0x26eb4abc8f2ec25b2f41561a8a7a45c7d58acc2bcbb4896e50896c5d630315e8fa6e45d374be06265915989984bcb4af24cb7599422be06b92069f97c61a96a9166499425491753e0737b085ccb51f14d45d295c8af89acc8faa67b212e28a8aea5ca524d6d2b33716f132bd664bc57aae9da527bc748ec5552061a6e770a148cf702af15eb9acd2d2ca96a064341)
(br 144
(k 8 15 0x474c308ea84af47eba2ad1d81a4e1a6911a697cac51d43b08931d58ca42cad217958c74c33c8d32dd0530d235907f98697cc459296565e46390a59a06730c45665a7ba06c18e85894ed348a6482855a06a5c74a3cc52b262155c0b3abcc752b57c14ea2e6c08afaac154b48aa418613c778692a81a2e971867996ac62f453d168b94eb298696d860a15e0b465829a729508b7147b9b1e98a6651ef22cc14a3a9b2d18697b4e56b914a479261264c8a51b43d244952bcf74bcb424d2f055c8a726582bb)
(k 8 16 0x15d34c699432b1a45a5414ad32c718f794344b58f5920a31cb355976a920a5991f6995d20a96a82c74ac9143547398c75864e4f4ab819174fd0d2dc7340ca0882a83279fa064be2f1d15e6392f45d3d6991b4560b2b07322da65b8bd82a4562162093226db1d51cb182942752455240d772925e698b4b4d05949294ac5ba84a730d4b1fe1e652d314f0af45ca49930d7a549828bc15221432b12269c14b24a4a92cc654ad0545d76b9))))
(br 130
(br 140
(k 7 13 0x3ccc9264b31e6474bb53c79976b5ccd1b8689de345503457a3a92afec924a9b94ead18624cc33c956bb9f90d2246457f648a7569773f8baa4434a7579260a9ab95f3f4348693a154811669399c49a86bb9fd463a2fa15f3116957ae56b86cccb379b0486a9a548af2cb4d648af2c55a262ad50c849ea9a29aa92c5e69097715)
(br 144
(br 94
(k 7 14 0x2663a3ea6e79244af1b43c89948a2b2918630d3129d254755a50445cde49d54aaaeb312b21563a92c35221e4a75daa434cc3284f253834c6242e1a22cee23abd2b0aa9b3dc14e6622d26116554dadc50b0d225d50d4b55d4c61eb9)
(k 8 17 0x6d2b44c8f298b0414f2b6092e5d8faa684b9030d1f522b90ad9a65cd355d4a95ac928624d2a4081dc9586a444eb24a961891604ad474b163a845d8f2588a12446d2741505d24d56bb18649ab552296555d46361aa9454b5a1e5dd757202392aa45cacd92091174da10bb1a461a1552ed763a4e8c34bd5a4c576a9048dd61a8a891456bab932e55af65cb27024a55921a488752045d1541d1f461aeae4c9b2abc1868e2352e06a411346130d761e9690345506a811941864f46a2c95055b484dadd0b1849930d168b92a3d488914752b12251cff95a3b4b03ca7f4b4c68e1334b4c63a730ff2cc812dd0b45c594a4a64c94e55aed824a4a597293285620bb244f216850957254e8da1d46d98a544b95e568da69acd932d))
(br 100
(k 6 10 0x50c749d15e5d9869ecc6a25753b95aa4545528aacc448b94dd6d4ee2a15e9daa67e204959693f4ef2317)
(k 8 19 0x10d2cc6d49c970bac3526a91615057abaadb154ac061a5d2363123478697659848a56bd8a88baf430d7a2964d92a45c3486a044d8c25792e5892a69986bd96a466209114449a861a95ae2244595ed7457cc552b9274474f343d272ee5a9d95e02651abbbcad2ccb02a8c951d2bf2786879b4c8e86f2a8dabaabd3b2855214b9fa4eb334c155818e93a86aa6a64752d25a86aa6aa92240a648ea1aa963941283473dd750a1d1d5386cce562f3514b62e0de58c74bb43cf313f3cc49abcb7ae8b751cf3b7a66878a12649dc3e4e4ec992aca75dc3450a760ab1d5749353c6d13324de65dc355e47aa479a5e85a3a8d88e96f3f4cd5539826f5d79c4cb742d3f137aea7f1d4364e09337932f354b1c5784996eb2a76acd7479ab2a913253aee7e8da1e0b799c350fbacae52c1))))
(br 144
(k 8 15 0x65d415794f0f2eca115996a56458819664ba2c45ac4a1878a153adcd31724b96215eb2d4ca734cb32650387853d1d76ab1a625ca12452a5b94e12287a5c43cd35054252abd52c304c97aa3a444caed722e2af063d06565795aa39872d5081e57254aeca18c8b4a82a91e430d5258ab5a6ff012e4fb195e5ba457257582558b895694ae576568a71331e57254aee3225ca723ea92c4c10a754a4aad69c2c2b279a09320b4ab2f743a52c35748f049a8eab3fe82c7855d6d0f2558642cff53abc55857b4c5590b37619322854ebd54899609434f6071d)
(k 8 19 0x2ac87ac4952845e569559429907baa369505174ade65daa4564c334d228b95260a1e4ad0f07a228db1554443e5a91588d322a95982f32ddeeb90f24cc992ad828a9521a63c852e768fa9c79508d3548a5a66b3932872689a9e57315135297512629ada666c10254c2856994a3c83090e3596263932851e5422633d52d3560cb5e6266a92ecea4dc9a94b4d4a953ab7152d2c14b61e22a1e5425f2063b29c5094e698f2a95689d8c3938a90439fe499d48154cf4282a143d64b1538619323d305174ad463b1908caa54225d2548a2a388a394eab22eb5a6ad328496a4e508a3cb4a14652b9991928f2d2a6f28bdd48ca6e51d4f3cd2796d6562052912825da2e7912293a9e24682504f28bac51910a93850c3cbb16bb4c9c939772d538852ee828bb04488a72bc872dd1750479a56d32ad835d07a2ed8281aa67b29)))))))
(br 134
(br 96
(br 105
(br 127
(k 4 8 0x9ba863dc87799229b23a8f43c12b0f4391eb3)
(br 123
(k 6 11 0xa5c5c548ee638b604ac3cee872954e29d573b09ca129123d4e23ca7558769025cd24a74da1445ca79ca829088d3e5da23c4aa9c8326d4aa10638ee9aaac4a94ef39ca431f)
(k 8 17 0x279064884aa1477285e67f15c4750e89956a7cfc4292d959bc9ea260ee42916f354d234ad26122872ea690ee95856a7a6e932ac589f2859d852956f35089ece529424489730596c3c8792324cab82a172714a8da1625a9dcad0b7e894a541bca149a8de655c7c25679acea93b9060ba851946d06534a04368d2799191dd0242a4ca50ee42a3a52a5411695214a9799f234a854e0309a51683254a947c9306920c6f439624aa9d4647c8494a41cad1d3f428d4e1173d2a4b11fb67115093b66e8288b9fbcd3624c3b8a14748b2964e674791347c82c7489c3d56cf089226b3c2467be5050a78ba268fa0c24d625293650a467247d0944d058e93b12a43a2e898df09246fd95833c8324cab9b8de82a9de6c7)))
(br 80
(br 91
(k 6 12 0x4ad0f524a48ed4754990a3226ebacad231470f7c8499748d1ce0a10ea77e9dd03051a46299ec915382f94e264791323ca749a544a89a0f242a6c7f48c8f8b8dec7)
(br 99
(k 7 12 0x1055b4f94847bcc44a51f4b4d2575194b54a98826e0a9b94e695b50739105949233dcff988b23fc4b45d2352cac52d217faba9b89c94a37aadee05d4ad513492b5d82c743dc875588310652abe564144acdd4b3fd1714af7538a70fc6b33c5068e9697e26f308b528a54152622d1a91)
(k 8 15 0xa543d233b4ff22e3589b768873dd4e147172acf710eff2786f2627cbb41ee393da9d0a24aaebe52d54452c64c214e829f27bd1c92a2e30a9672771471acff76c0c379da3b43f51c4b1bd0a1a4fe4783dcff3b4b28506b1bc728323cf60a72e9ec6b20d0ea903ca94610c2874194e950873b88e7985488ad094a875393744c8526c4d9bc9ba5687923232a2ed226a58ba2c1a67242830a9c9b09b27895ce51930c14ed20a1ea7a5cbe5168183c90f0ae72f340c173471ac554748f81c849488d9c8559746530a07051063da1e47956f73b88b2942e4b22e8f2458871c54e931e63794e0f2a521d06af11d2fa8d2a2e4a08379549582826ca34940c82a1681ce5192cc74255261651f1e8931e48945caa4287755c3c1dd4e14e3ba4c852bca326d0e1139ba9c8b3b5411ff193dbcd52cf)))
(br 85
(br 83
(k 6 12 0x2cc773e5672ec2a8f99e90931d371313347d1984c844dbdc164393b98e4991e4588b34a941664d93e267ba0ab90e66399eb10428fec710942c841865a2ac149e7b898a12654645926d6299)
(br 89
(k 6 12 0x11f1099ca3b1b28e498ad061a44c672851b4711e4a0c74ce44c6f57d0b40d1779b1ca38d210a38d3d3749889178fe33c3c24c2f1fe1e8f)
(k 8 15 0x8754cee414f940d6f0f33c832b6206b745ca35d8ce2edee67843941a388d28c8719cc9946778b8777babc848694690317c3f9a53223516c728ec09ee85a1e1dd0f50d0b9cb3d073705333a2e3f95220c41c851d0f2af1fca33b81854a469dd0e10ea91dc84c750f4793d48576504f343c418ee8ba6aaf7b8f70f7848aa832128c883448bf1d63c7c24d52468b72ed122a45494b170fe24c8d5793d2248d8fb1cbb43c47d8ef70a7a64934f58e7cb3d06038aed1d27b0f5791267aa4b729e3dd762eccf41903879126d16e33a2d1f130de27b1f17c7f639ee47829a14b1578ed2c48d14f4fd3284b1d1f22e6394c8714728f3752d5757a0af71bc1ee774c8da379057cb3d0619e93a4d173dc7ba128cc7c3dd0919a15032dc0b72cbb5091a50a58abc4c99e3a27a58c5c2c48da0bdde69b)))
(br 70
(k 8 20 0x29eb733c679feaf12aa32cc2bc8733c81add363cd66245461ef2b3fca3a09bc2ee5a2e469244a355e727ca771727228e9b28d0319d2b6792693966638915ba2c1a54661166519ee9916e8b912438458de40ae4190b4418bf0928e149fe30966410874188345a4414c67479664188b0ea4d5e0b322cb0be7026915e5b8419c97709244418b7599264acc44aa2546106af22c9328c6b3fc518a341b3cb723d4a146b3214b94cc3c0f9425065c92a208ca298e243d1f1711c8b8af37117959364266e909fe176794263e77578518c239a1e42a06831372965284bcd9e08324d5f2b47d1326c9923d8e126227474da1e9108f3785289aed6f2307fabc8b916b94a845a2ea0ae4414d8b333d32518288f5392648fa8c5bd2c7fc861220ca8a82848d0a1290d94beb435196884a0ce54b19)
(br 130
(br 65
(k 7 13 0x21e47a322e65b7d24c14f49aa4b12454e45923928631bcb113b9c9727cd1c58923238babc4c8a64ad6b378962e88ea56a924495a6498a52b191843abc7f2526f049aa5398da4689cfe8e264244f643abc9ccb62ec71028197210e8babc8b2c4a34a89344b3c1b422e79df54e8112a4893637d1d5ef7)
(k 8 19 0x2a47b21c489022a8d26d134a8913205471232d05b43d5f574ee727cc5c0948f63ab6ac49a1265c8423d4a854c74ba2069136a2c15552268ba4a98412cff59a2e4895251a1e2328f5d9ee99045aa2f355d2743cc723d524c962494333e4548e25c8cecf539461ff0f3cd665d80dc7a99034a666248ce45399e388f25b8cf4aae42692232d04489765b8955cca45ca632196848adc4b33cf31ec8106d4a5221dcf7798ce9b21e19c811ee7e26976a70a72e5e67fa168b902b3578929a433e871d24426f0f9298e31caf99937290594e52254c8519047c75372458e87a66066f))
(k 8 16 0x11742c8513243902b30ee5ca4c37a5243a828489e96252ce44e663754b451a97093e4fd8babc9c9238b8a710f3779b1c04d2963ef39c85394663c7d23398932bc4715cc781b3c23d192cd6e08b5492a52abdf2146b344de623c47abc8b932769f2bb282929f2b37f89592a771263f90e9922d1767851a3d1347dee424799167ca9c51e06a322e319ee8492a7c89524cf92e47a17284a54c23cc3ca54a710945d0e8f0f329f1a8b28e9ba4d520bd191bc650da4aa4d0a4de06af11d1e45f9da2e49aec308de499da4594610e9922c226f3438deaf877a3a4d4e1bc9357d1e81acd070f))))))
(br 124
(br 132
(br 152
(k 7 13 0x19e63bcd47112bd2a47b8710bd519ef7d878bec3e9631e46698308851265044a14ad2a59126489a8e712967ba52978782f5124d95a57c4cf75585597a2e84a890f744c7aa969d041765ea46854c8da57834dee449c5728d)
(k 8 17 0x2acbe89da346544ce5792e5351eea585850f0f2ae3e5e8ca1564120c050f50a32285148ea26c5596e1d5522c966851062ae6e2f9dc4baf5124683dec244889ace9f0f2267ba6aab4c815515094ee8997a890f42d9b4992357208fa1e1e3295691d8429294750b24185192e8317cee17d0a2cd7a890a32ad0a448ea34c975ac4b97763114ba214892944ab921e5493b5582ae9f134ac7704d879562facf613ca64c3412521d51a292992bed20f3a495f4bbe8f745c94a66f3226ad252b39ee9aa569dc3c9993b3de56d315e958c734c7eabe2723a0856a4d1f1dc4a58d3c8ab23e9aa474b3de823dd133290f56aa4b9c888f95a9da6e7b93379d04d31294ed174ae830fb88f73cd5916e3cd2b2312b495ee7fb4cc2ab6b6a524a6ba7b92aa8c3ec271))
(br 126
(k 7 16 0x578977fa3e5bc8cb30a717232906c32dece2ce9719042abcf78bb4c52846d42a89a7372ad8e1528334c8f9f851a27175785065698b4c89aacaf7b8a115f193dd378f87bb4ca967bcc194795049e9ee2aca55796ea19b844d0250c5c8b9132b27b294c5a7390af7ba269e84e1ea6227aa0aa298abd27226c72de474712a29cc7093a8a5c25502af8c8a8c7d27559eebb)
(br 138
(br 80
(k 7 14 0x8ba662b64a134b7146bd15eadca9a4919231fed35364a51d17590b72adb406e3fa0c6b579a655a940af379a4412966e22ea5565a62471f79937a38c334cbd22d1712f27283238788ba1e679a69dce54d5644f5255794e5ed865661246a3a5656a320f7b08ca466b2d0bcc0c96126a0c28ab2ad34919209232530f0abb0a0eda134388c3415caa447c8fce5474aca7ac88d19e7bbcc519ef0f4ad7285)
(k 8 16 0xdab914a5e8514e552538a5154692f5325c87980b556f74499e7fa8f591ee8c89e97a6f87a8e548559ef0f3cd12b92349921ea395ea5a09840ba5eb1a569e4655485edf4ad23512052a648b2bea29e8d2cac3cd3b88d329422f0f2ed4a56aa499a0852984a90a644c4c69a1ef7545727111f2944e6b76d878799194b8c91f48d4734cf711391b3aad8be9e4618c9a6a510f7ba32b9a08f744f020ca295818ca468314a44a92d311654ab48b91f4ae1e4bce6a281))
(br 84
(br 156
(k 7 15 0x790f41e4890a4aa1e76d34d572bc825672ac090f52d0495da505161ad912294523dcca3f92e1a60a8122e9d97a1b57522f3b2f60a204bdbecc424acf1a4ea419595adee938c329c1eada42e04acadb412e6abb02b6cc66e5d455d9e555760a19eb6a9ca3a9eaf878ba974ac8422d24a411a52a1bd052bd3b43c9db3cfe31c23d0a1b885be97a6f24d56a1)
(br 168
(k 8 18 0x2a94b19194294aa7913d8c9a4acadb052323cd2331cf7acac23cd4ab68ab1ed72af0554f4a58c8755c87916d131f07abd095bdd8d48c971d505a092b3fd1f48d3d53535ac8d2054369e5691954a03d2f4752ae82f75c9c4108da23ca0ae47a564992956d15669a0a9487a712e5e61665c87b0f26e8e0f4f39586d0f5810c78faad055d9045045f0972ad462e9417bc7c4baf57205d904b5e34752e4ee23e3c9b49a5ed06da5125691a0a24f592e63248e6a9e82b29ea0e3287054f721e419e4acadb05108511e4f74f4b9604ea810978ca0a25c714982561e5d90608863195792b29d7a31cf30ca930e2aeabcbd3acc441519ac8a22a9051fd1920a8c85140a0e62ad)
(k 7 17 0x1742ca7726e6e8fa87592b45551caccf50f5349f90a879da20ca423e4161f3748d2928691bcd330758da3e79a6cbbc282d691db67ea5bcd33b9891c3d339e95956d0443e7aa69414a6da43f021954b611132a8ba45cf70f7286e6a7cdcd348c2aea79e9eea596689c3c50d0b3ba9e9e8ca831e89b2ad2309e9eea744d42a0c3c973a8af18663a8497568af1fc24caf89aad7731)))
(k 6 10 0x9596e53a833734d422b653a84951a503591424084da84991ee8bd3c899b851d1abea643d224a3ad65596ea187899c4e9731)))))
(br 132
(br 72
(br 105
(k 8 15 0x45d5e21dfe8312324cff7ea529b44c136791daa37f88f8d6a38ba1e14656a5c8f7b87e9fe478f2af4388fa1ea321cf7539dc468fd1e4975790f538518f26924d5a6d24648e3e8991326c8725e2e3cd172f5ee1367918caf295fec714a0978ba948f93687bfd2310f91ad663ca48f9e67fd6426ee2c8cd65a43cf7b4a545296261843926a726c8f30c24d4e4d94a56b1e7229c93ae91339a2c1b4c621d1f2151e529da4847f9ee87dac4ed0e8f09314a9513a08ff43cc3294949ff5b1fe90e745291f7d3292aa9)
(k 8 18 0x22e7744ca73fc6b16e4594ea34849b91390b1c57abe4a94e61ad6276fd5298e5b93729d1f2672b2562ded6abd7c2553150656a7a6efd0f76196ea0a9663d0dfe0f7b8a82c8d0c9ca6eb5c5e6a2c2a7c5e5217a1844daf4ed40d621bd2a90abca3126a722e2c32d4aa42c31033d9267f94e2f52a58b1c1294ac5d36a189b63ade469715a4ca267f92a4795223c2574360dfe8b91791a0cf3087195e7131066b10654a4c4e4f34191e54a2d5e246439dca9254ff44c8f0873cd063cabd4625c2c487418ee51abc46a2c9553895cb4a9194892f42824495af74855221d7a1a4af224a94aa0c4194e8d6184f1dcbd2364987347a267925d6f0f))
(br 88
(br 105
(k 8 16 0xca9595a3fd128310e7bc4cab1069326c2569724d0610e7520d364ae262328525c87a4c9b53aa433cf7418a38998c45cea2d6932261e126a7799b425652b3d46a184b59e498a72b21e52c64ad53836cb53643d2389a2c2368ba0d2e5288b5391f3ccff49b1c0c2af31d0624ca53f54e4d9234ec208ff8c98424d5e7b9feb912926d4e7fd4e5a2e487a465462e7f8ff29e3e4dc672295051c3cad7f8672ac7520d1d4ac5721d4e12f1f4b58eb3)
(br 85
(k 7 14 0x3aa1ea922c23c975497a20c3dd394b626531047992a819168fa7820e1e8b8ceed48c5650b1d3ce322e4cf4dabca712d4c92a07f258de992329524d062b4951446517a34985193f54ec7103308968ca829688fd5d7f46d2150e1e478c72154eb3)
(k 8 16 0x15e499165bc4c126a957a3c5b95a45acc94afa7f831926a91b4ca1fe79926a722d664495a4ac892b59e184798ff29d1f4c50e8baa5031758ba2c30a3e8b9152149f8da7ea9d0351916b31fe3b4f33fd17bf88aa648722c5d1b4952371f0f29ca2a3691653abc4ac0cc2c70af4b6728a88f8f2992246d63a06cf8ca0c8f88507b41abc63d8c758b864e76a9d44a8d054b50c677f91724d5a22e67c7d8d24d2b40cff5642e2ffac9164aa163a28cb309b2959e5198e59a0c99ac6a3906751665bab450cea26d9e578cf638ce5054b19340d193aa82a5d0c67958194f2bd24d5aff206a78758fca65a55d432531719ecba9c8bafea1a3e67cac95d8c8da7646d9f1d2b440cad4592ab7073678cf418bec791843a0c45a4c3b50e3789584650a6babdd5fe172670ad1b3fd26b31635cd6b47d234192328d4ecf07359ade1e97)))
(br 92
(k 8 15 0x464f711fa58a5b0cbb2cdfe14b7fc6535c894ec199e7b94416c67c4e3e7b8b714e5ba8c959e6f73b84b94679112a95e8973fca512e34c995395e14b1759a8c29c4551e0ccf1a67990f8ba2a96bdc4c916959131330d0459929504f345d5e34dfe5b8d343c959e7413b5ee2a4bb34d2b899c40855e9521e97425a084ca54890965a2bcd352d8333e320bb4abfc0baab1d4b7519522ac7b2dd2a4c9dc4aaf4a207787a5c75468af2a4b3099234d37f96e76bdce33110fa0896ad25ad0f8c9a77102652eb35da1f417f90f2ec8fbf52b50e5321)
(br 68
(k 7 12 0x8d19e439567bd64950a3428aa10a514645ea348218eb32ad2b3107728c4b99e85166bd3088528d045592e05462084ad469c4a599e12b190ba793b8cf8197a26e958971d5062f9dc47a14bd0ad4792e47c8317cee5e9868254426a95bdc873b94b31ccf44d26156f744c7542d0417661bfe977d389410bd28a824a9d5294e662a9)
(br 84
(br 140
(k 7 12 0xa730c9733c24695bfca7656ca9ad2c25d069b89713541ea45f4388306d5393213261bfeb2770d330d4e679a5035198431b2b2eeca952ca1519dbfd0f33c9351a97310acc7e565d96554e1e5654110f9da62a0d941073b9597775106fd7f8546c2b5bfc9dcfccf2b64721)
(br 160
(k 8 15 0x3fccf1351d9d97ab2a932111f67a8c2bcc37ba26518c32cca2247435ae422bc15a875da3c57a4ca3036a1c752955eb3226cf3c821c935991e5194e61d2c50d5e67bdca1ad6b2c852f0f03c9dc414ac3dab52e42a261e443de6679fe87478f75647bd0c8fc6d6b08747bcc43e3a94a2e2166a52e74a61ef2b46c43d0e47d0f3789ba3e7149c74a54d40f79bc751f3b93656a42ff22652ca4679869a9e653ad88d9ff5960d1f52c95a928fbdd132468f91f5ce36b290f10f9ba4d65b5c85dad30ed52c513dca314387ae65dc863e11f439dc5dae72123a5ce3e9a9e699bdc43e427bd3e6e0936395e8323c57a2c4143e261e6c723d4b45d13598474a2754e4f320d36ab)
(k 7 15 0x1d4992269c95a1d45ea26993089728cc4715845861e918bb43c7559653213224758d5647fc55a64dd4b91a1e3dcf3252a4b22d348c9726a89c3ce210fb0af32915133e53756558d4744ef2264653654942f31d919a749566427923e4751f879569b88ea6a5121e91a66964deb245c20d7a9d917495377b90f0f010af34adee3d28b4c28a6eb2c8e6212e2bcf34b4c4e37d)))
(k 8 17 0x21e8524d665eaec464159173ce32a359a46618e2144591dc2b5864855944d664a9851aa723c42aac0f2bb4a8eef71062c89ccae1ecf06167a2c5395a1fc206559093c1fd4e418eef725419f2144e067ba727955856c841dd56710f24a915505568c9851ac70bb43cad30d06121b0a8c909acf75254e15a8f94ea51ee52946c33b8a3126379214a5353b55648535619470f0546eb3b504a9989a3a3ea0cb49da5b0f9088ca932122a71546b2ff2ea3894f175987933cf721d1610317e6e4b5198f92d2952329dfe126b323c8243c858e97))))))
(br 92
(br 144
(br 130
(k 8 15 0xbda0ae70f08dcfeb647a0694cac878ba812ec5253b28519252af13f4aecacf2a857a4c8b0ba509767fa6d2bae87a7506f2e9033085a50a543fd273dcb7958b72ecaf13f18d2b5b9a65dbdc8b265361dd0313651954a906f25cee2d9523d2551e0ee278e4590699768d30c45524993b8ff498f4a92054e9121e95a72a682bc9a812a4bd2ce662dd4b1641e8ba50a6c598a0bfe564d8811aa9a6f07a4097a4592896a06cf03d58966750b15b95e9120c59a6e24ab795c3d163dccf2323bcdc23d9e91cacc279)
(k 8 15 0x12e832868e5da56fd26e26c538f31948d7630c265414b99f2da39a617aa76561e0d68fa9c9930c41ae6bb1419587ba973b2f54f0f14e282ba92aaed453d95c8c87b4e9a1769594754d3bb8cb4578c341ad7191e4152c39595e48a84d37e863595566576905d9bd1f19e9b4bcb42e7519ba62a3a830f0879de6e598a64db4e4aff2c65ba868995e678f70f7a39715da6c3fd1fb89633d96a72139508eeb9a5af73fda68cc2c43d86b1a96998cf43ed6a1843d2d428e2974c81dc9b53c7d2314741b3dfb29))
(br 140
(k 8 15 0x17510540cc482d0450e7e1bc2d8791f5d834c831b54ea32bccf565e63fd2981d4426b1743c0dea1518812cd62a779a145894b4cd838b9519194b2dd7594a62116549fea70a914b2a81abccf798a6c7c15f2bb88a5c7d895be9a15eb79e8a32bde6bec5e7214751204952acaf5dbf45050a449524094a46829ea2579844595242a84534b38791f2cde74151819f5779d05333c8265ff0f4e4294ff2cd4ef358c541e49ea6ab8aa30f4adfe2a2ccafac4859dc57d9cc5c4a94698956bb4a5fb2d)
(br 152
(k 8 15 0xb795c3c2fb4f8aa2695d04b28715b889ce6faa3cb42ec912267222f3951e5a2273969c2c9f8b8ad285878b35d887dc6560a2a0c3c37936a134d5216658a7a2144248c3c7b946bb8abfc69a4625277878879a6f7a8844ebaaf5588b8a744e1e5cd1b44d179b922a10a140849488da4a9568d9c8f745c50dee27aa72cca32c6b6899130f1477baae2af33b40f7712f499204aa284813a91a16e4b8f65d8b4990bb2dc7f379d4812969392ebd0ee4d8a25e9028d9681bcb1308f63a9032d4a90b30c3a84acf43cab1fc3d25553050ab19ed32889ba8eff0b748c9d422f299bdccf18915f474ee56ac9a6ff1fe67c8e5afd)
(k 7 13 0x21525879424ad9e8b0d6c319e991236462e24457962a15a54e2ee4e1399ba85232ac50cad6e09ecb672b167bf54123e3f44f6469aa27175791729c771225891e52cf48987843d1689c54fd07744d4287aa59ef314e52d59a8a72ed10fa09429985c6bb392829e89330cb70f33ba9e730f4884abcc55c59a7aa7e06bb0f49d5305))))
(br 88
(br 148
(k 8 16 0x1319ba8453eb252cb5410a8adb37248a55b5593c844914992db79968a5a0ce4698aec7d4ab6a632b0d38b96e93a4457a3e47ca59699e8a9172ce1e12d2959e3f94f87a9c9b2bd1f246ca86ac7aa717699130a363e2e9998eaf11663a9d5631caf0e68e9e4458f2189598e88ea2c9931a145792d4e50a9550bcc4995e5e849e04579235ae1f5110f4999e5797b395485b91e4b8d25e95e49d3d63a465a1e44997a57a929190c142161e5099e5fc63c9caf33d3f9995931c9743c67aa2aec749b2453303)
(k 8 17 0x24505454ab2842ba2c94e47a460a76ce426c8f22d22768a0c14a19c9413b43b48ba0a46b22b2a48a176e349ea72b08ca4de66858e9e433c9b1ed47136ab3f4ffa08bd0954da571d0d326cffa4a569182aa49694212b43cb342bfced12b91a164dbf4a9416622c22a6564de355d256858e853c15229913b79a068282be3ef38a84096f177e853c3cc733c31e732d0a79dc544789a9f95225636ced654b6a2ff27eb595b2110aed139272f3549430509da9d4134dfe5b99eb19419fa4e9cbf6622423cbfd2d4548f99e544ff47dfaa5a060832acd38fa9cc71e48b8a847d4e611e48b96bcc22e2a3c9daadac840c9790aa26d1e69c8c24b942fd05322d175794631d214ad396992ea91661e6cf2cd36153173b4b3419e54a6143fd261fe1943d394dd855781a81e348b9319ea9623ea731de681a163b19))
(br 140
(br 76
(k 7 16 0xa703cab6425392a43a0ac71651a4554754ea30639e531909464ab3c20a106559a50520b032ab4a52d4479a83153f4c20874192e61bfca7414cf408134aa612ec5d904879768aa9642194952044d58e878b32edfe408ff4992e55cec8559662a9)
(br 84
(k 8 16 0x15e69c7419579c754d414d2a1644408af55d6b4ee0a22f734f743311058e94b4109ba1e1e1de2e2bd3131eb24dc21ecf45cc35086936906a75188310228977310a7adc748ec8cf30ab1b0a13092614c9e0a50cb329aa1cac292c31431710e2abb63b270939faed633cc29d4b50879d2d5eaba764749b9553b9ec3dfe33c246616399f3304aa56772ccc240b0e0751098a9d5b1e696135438f3598f98e295310bbaca62a723ec37f93381c5450a625295919ea352de6142694c5419c976fd02abfc2120505aca623fd3f3f453c7930c9da7f4d7f8c381d6441a965631d312bca75d8ed9c85ad4a98bfe1f21)
(k 7 12 0x439124799e4598ef342c2bd4e6198e56bfcac94a3cd0b3fe2a184ad29559969e49c91d8ba1e4e58ea091f22cc78a8c314e90dac53a1f1545d41475fe1e68eb0d33819da8503fd4f211e42ea5469a0d4a3fd279882151f21da67f916a71172ad4ec707922e2a8198e8babde629b1f50429cc7a59466567b174c672fd)))
(br 130
(k 8 15 0x3dccf099996e643e9e2067b5683cb1d0f3dc972ad324590348cad43c51d5656abef73fd0661cdc8190392a6ec391b28eb61b52a5fd378ea623dcc33fd0615e51bfcc748ccf47cac2f59e7b95e15e67c945592657d04de33d161fe108f220b1d5349c6f28cf72ad329b0c7488912055e508c72bd265e850ebb3b050f2f5da497a9b2772b2b63a2f4b2a76a494c48942a38c39d90f5ea935b2aa9c159a395acab0271216516383ba7653a3ca32bdfe127473fe1eb3)
(k 8 15 0x33cfd42c9595a4d98e6195eff28e8ec9c638af7f844d9e61d643b59eb593d105732b5871d2d64ad1d678f257bfd29287033f66ea109bc0cfd63a3e4dd9ea08a54e4bb08d9423ba0c8f1329b9bc750b7baac4adda08f9dcf228a94912849d97a1bd4f1d7b867bb4c394a460792aaccf72bc5392a9ba8d790dea6a62a3a8240cb32517661dadff0f23e0cf8ea8447a5653ced1f186bd142b9a765ec2dee91a52102ed56cb311f5ad5b9b967632550f26e61c75fed3))))))))
(br 137
(br 123
(br 118
(k 7 14 0x15ec92e41847124612098a850ac92c450b4cb790a2c26248c5e124b535475695259216240cb4911e48d284588855bb26429502967a208af4daac1055ec934c4f49ec755e2b6caae867cdcd3ac91da4a4aa12bf1f9089aa92a0936af55d1f84aa4264a72ee124098254a424d52528e3f59287cf4419769b262ad579455658114560a43254c54209bafaac6f0ec8713164a9692c5e3ef9)
(br 126
(k 8 15 0x3e4b948431a3e18ea722d2157c9098295c5d5f2322e3e54eb70c790cb445863a646d15e8b3050615e50aa48b47883176b913345d06a911f90b067a22c215234b6623e6821f98250a0cbd448b13e45798eaba3683096b3e421ac74673cd36ab0ab2f4b104a97b1758a63092e6720f631c5ca3c2d062732113685af5229584dc84658eb4c17c8f3189d4592248d2114285034a8672f95bc4ad17155780fcf945abd5612355a568f2c5a65d89d08b42a2aaf08f2662ebb34d0223e8f11b9e88b4cd174750912921475092c923a1abca3051c4b735790e8daad52c9)
(br 142
(k 0 0 0x0)
(br 138
(k 6 10 0x10b14f45d052b14155a56469232332421e69af455993490a72790e63c7c53e6a92b4aafa08216af9edcd8f4951f90892a56b69844493695a7487936bd132ad14e8f84ed252b4851f31cf542f9)
(k 8 20 0x64d353d27aaca9b5d45c468c91c45326d5ea4831325429d13d556baa909cad773596ba958c92b43262e53a6645d232470b57ce5439e898b244f69e95a8e67c3e9a2e4a12ecad0755c8fb3d5e57a051abd931731e3f2127229a98a7b212564dd153930549578af48cc78fcd4a28b9db67290b4a9aa624fd414e4a4aae8fb0646274bd69c9453df24c5715752a17d65c8b31d1a3c96264cac608d2558fab68f258a6c9d2b443e564d95b355791731cf913642d749d2b69211a69a6455aa4b15e428da687a44a1c8458a56b892290abb495e89192a64c5c50646bd4863e0c9988d32bd6215ac92acd345c5c91955526d7211a65e451b4d225c8d32aca758a4228cab3cc79a4af479a5690a629c9391e581588d32bd22c7968609524895a95c8c90af51f26290cb64b09)))))
(br 103
(br 126
(k 8 15 0x15ec73e49ca4c5551d8bc0c15ef920675549124e5623cd7206b5ec250348a3a2728aabd2d09d849f2bd162c7233034185ed04b72e49697ab1244c13cc1490a7a8298217a25d648ba3e6f3b42bd8e4862e21cc7258672bcf74741898a3284ac444be4117416cebeac4814194e19ae67245c485094d91243af522465212f4658eb4c849f216297b1d174f52140c9510331d62233315664230ce4ea09d60a0a58b1c44be458a5414ec728d625c9f33941854a07194863aab)
(br 118
(k 6 14 0x90a9295b4d1924c6f21eab1a631a7a40a4a15aaf34c991b4c190857c3d2f34e1224a84b4c909128cc3c50cac90abaad54be4954b40c12e652928a39092955c9c832de1e84c0cf3)
(br 124
(k 8 18 0x12125e1bd3644a0c9098275132f3132ad0a92dc89205492da84a7293a08928ca94bcc548c256c542f4ad54ce54224c8311a9b12a4d9025488a53895508a74988d84dcc9ca5631d0703608a91529d98c141cd824bc81945b2d34939068adf65649d49515652bde62843c91a81c855b190da3069eb28e644860a834523c448a7468fa9e9d4679c8794548aa429d28c6d56aac408de1468751d06304a9358bd47e122a44e95a54a4cab4c8af15d9e95a8ccfc549824f141a98a1499072b53c3c19c8321c75539465588d2548ca56811e4a957853a4a5d08141a1e9d12a40a3542284994ac1ed0695a6cc72bd7ad3)
(br 132
(k 8 15 0x1374bc5889e20929609239889bb05311e4b73908f2de7279a5e57549a79cc34c54539064e94a235824ca4c26d1a4c5210651bcda18c143594a43b4d222b4f224562af0ad132a7244b12bda64b460d7426d8298ce4b155a2b1f14e569224497226c91224b9a0a4228c126831e55a2089ba2e5b9bc7d4da445bd228916253ae60a26b314ac9d2444cab48987843cbd1b1ec56a72958e66390a4955948a6c958873aa1e5690f4c88babd0f21d22a369af435844af45d1e49d2b60a43c43abc694143d95ead1341d62ea398e4389157af5a68c89d55aa4448ca569174a55553d2b4fd254bc5b5564e9724891a54b0451e9f811464796eb18289cc5e3303)
(k 7 15 0xa99bd2329c48942c716f2b25437aa5030505339ba4e5baf4a745d034892d3c83794ebd4c51753552b90538c2c74ce724cd319584a8b9204a957ce62e4e454a7aafa09390474959ca86e6a7498aca17255e5311853313d48e73175065a28f2b4b65212799a7a94a8e4f62f3981b048e8da2a44a952af24c8baeb036093a28450a92a940e2b19)))))
(br 99
(br 124
(br 143
(k 7 10 0x2644b24c6129c8494e1068adecfd9784094a4d98cfd8b8752ed172b50985bc484a4a9a87ea6a832cc56a7b3797892ab4fd2ee2eab1317e8448ea8d12c8ba5f3d9c89794e93a383c6deaacf48d5692f24d7723)
(br 93
(k 6 12 0x2ac2a4ab294de8488a4ccfc4ca127ea9ebfcbc1268329d561849d23479829e2bd15726d1a55a142948f26c9378899c5e3303)
(br 86
(k 6 14 0x3c48926429c837893a08d4d90e52bc4f221c8f29d52af1a44e8811d45b0b6871fc218fe831ac732aca61e44852578a9a550af2ac549d45932a116e0feb720c5f4d55703)
(br 121
(k 7 13 0x4fd5244a7af153c5284de831959811b413c50a6fa78f12fa7f570c12645f5594e24ef152a0b4914a4784ec946145cab5486f294b28827f13a8f53a841128b5088d04f9eab6835581046f509e34f53af4305354c67a2a6534f62e050d3d06532ce5e28245a0c8f4944c68a7ec5e32af)
(k 8 16 0x1429b14c499569983fca62f4f15ea7a3c26c8f2bcb39b855d433d53c9b698509329b55cbc3e8c2495054de7a55d1b2d92f47cfc9fa6e2bd3f8589ecdc85b4c26d26378a6ab9782bc4f1f4de2edae2e4bd3f0a147a8697cf4abca64625e578b6a5a4c8b152578ae69a6c5f13746d262ba2e4d89b4fe16a715269ace8e7527e4151999893949572f67a2bc2bde29313d7ea6aab9c84bd254cd65aaa7a13c5d226d66f2062e53d3f58d2f4564613d2723fb4b2f5953f1760a4493d225e22af2f91a4c2995f1709eaff2f2bd2625a1e8e83)))))
(br 132
(br 143
(k 6 12 0x2468bab420cb794d6b45d2515aa7cbd5623e1643984a29174bd0b7882ae8e97d168212c8345e5a15d97a42ab42da77f0f185a8249531979474b62e0934893260d749545e468d)
(br 159
(k 8 16 0x12b96ade48576579e208a3686d57df441af457adc2cb314960aa2ad25b68347bf8d478a5e8ca2e49897a4d594b60a2732d4bc3e0bb9697c932bc48c6f96bc496a63051392de5aabc66161365f29c6f0ab4dabc93a3d4c9791e26af34bd170b75fcf32f8de979268cc2d33969332aa93ab84d97c8315a9929c895e826e1643a444b4952f4f228e9560bc55e8d11e539474d51948d064649d5596628e2eab22dcbe46d4f054dd2328a98bc57a61)
(k 8 14 0x79af4998f35e879aa64722cb73f5274f08c92b0bbfa6a5b9268f1565bc0c48c5263698a474782923b7a6a136a4ce55528a34952ad4661642e6655c2dd2220d8254a6ca3cae52af0f35e878ca45592379a92ab96ebd2af03a78abbc48354d0553c5b15799ab6a7c0d491e282dbd1e233572bb39157454d44da0a22c9b55d4c5e8414acb323ca526d8210e8326d228d57c5c9ca2a5d9e2568ad8c88d25443916469064da442cd1a41956c109521d0645a3255ac426c61244ea929254e95aa95791922a5d9e36918295aca8d04b95a324d91946aa6257254651f6f02c4df535a4833060a7886f469ad2629ea19bcad51c82cacb71a67884c55b0534cf14198448932329128d1e353131548d34894978a6d7a2c4ad27292a66a4a8f0512550e5255a92a3bc6072f)))
(br 130
(br 140
(k 6 11 0xaf15f1552421cab5650679926a92645594e45894a0cf357b044bd4949c5bcf5657e92f25f2b5262a56582a10c18b92703)
(k 8 19 0x2a5155240b7488f523969523ecf491cac4ac8357851d26af3cd4ebf915a088f9984f54f2d4ad8f51cb71f53348e9e4c4216968fa95d767a10e9192a633915996a46929e44f4de53aa44952b4c672588ad54da47e95a48d9d53496c95339ed267e12d22de691d3c3f55c92ad2a0cfc455e72b40e4e0933593693aaa69a1691047cf4ab26c799574f4cd164e4c26912553c9157a06254495e9365d95640d5a7d1525e9429c8d331979311a498c2c286aa9891e81ccc2be62b8aa456d2fa9a67498bbc43c94e4592f53c591e4995042a6ba78ca53918f51cb745e9e2a51e4c42ece67f7350829dfa2ea3a79aa47928ebd95d496164767b394a55e24aa7af232a560b6951948d9ece5414ccf12da29a7b2996855926265228ece451e73594a606c1))
(br 126
(k 8 17 0x1239ccf51d16e69cac4fe469b91e8daa45650b558a16163a475372832d1e72310e2c48755a0e621073169b044fd4d5ad2d53e46a08a0a632353d2b4868eada2a12da7adeb5bce4e2baa78f93d4ac4f55b9ca9e968898aa2ca0a9e8a9f65e09b97a47394552109f8578f9533d3a93679a9cbb858938b6cb512328af53e8e2244b1949b8fce456cadd4d7996a8e8fa8349033ce54aaab03212a62ef106f256832ae8aa0a96908a0e6cd32ad17979174ae7e9385bd3ca0a9c5b9e62caaa41977179e8f32ee463cd37152a0cbe2b19)
(k 8 18 0x13d4dc9faee47a5f392728952479c543cd159bac6adaa691ca52129298af21755226d7394869d363209cd767eb9ad6adaae47c962af3993dfc22d5f530be8d057bccbb8c9be5b17139ae92d8b8c19392d225312b3199f88f27a8c95ad361c9b2ae5f331261be2e162a9a2f3952456c642f8df4323e7e93855a2f392728bcb43ad64a94a63e79a9c27299a5a60942812a4b12944651e57a9e6f13333aae2e2bd6e16f17a384993d37c954f50cab49e5f03)))))
(br 91
(br 135
(k 8 17 0x1da48a2d5e2628b918915394222d0259c84bd4bc599da4794e5d860a725952c17298cf44e98319a0a9e2acb9539da85ab851a9c632054218c4aaacad12a8b2ec1f5921267d27a56a2cf20f2f1305daae9426b5782569d50a9d7af91219aa5e2571b4bd217c9662ae57be52d2f4b5a5b2115eae9da5ecae521972b5f253d5cbd116afa3c2484a625390923c84976358deaf29df250a5a2ed7a304a359c1445946928ab27290a328ac95530a12e6527c92590bb51f03)
(br 139
(br 80
(k 6 13 0x18342a665590e47b252b1fc4eab43394b2152b608c12e52b488f917d3129e5327264c647ccad461bc8f29d569523a5684d90e3fbc522bd06f4d83395a7b1ac6323d5e81)
(br 94
(k 5 11 0x91484ab0bb2cc952acad44be42c8d2429164e8519565d8e2329674f2b4f21ec34a6d22f1)
(k 8 16 0x84b04f92ed1d121204917e9454e5f2c913a48bc47ca123f451dcc4268a7ed7d9226d4f46451dcde23c4c9a588f5594d91d5c2928155495348f29c82f91e9d2ecb128cb36488b5589132497aecb319226d2a29967291565d8d64596626cce12116ab15659d5c76c9c7884d898dc5358cce4ad848f152cab4f5fb3f2325ae6e55cbe172d41413331a74ad6488d295825c8c93c4a501a49e3318e6e1b864bc4de1934791a6c648f23c6468f10a52aad1611e4e4bb4da32f105f609728d28e5caad2a254358c637a0a0de3d886858cd1a06a6f18de29b0199bd365f0f13d9163248d91a3d02af1024a8c155946176ad87e4752ca3a66518f1205766f031cdcf137abc206a699cbc18cda4aaad360c623a9693bc4489766f1762595a8d1825da3a56aad1e1bc7f28d6703)))
(br 151
(k 8 15 0x4e52528e64a7309214ed284fd08d6486f2ad768c8a121737568c92ed2b1768c95a958bb4e592af192958ca22d5691a4c7694695a7260a869209d648c19595b371254c5152860b23146499564654f578415095a1cd023197c22caf6495660855a14935da3eaef906d255562aced9b8de28ef14e45dbe67a328931ccab5688b23b330c93988e2eea6319bc0daed788c650a0a45cdc50aad360af4994737a6c33298f1109489bcbb23aab2b4499763795645cdd1f0304eccd09053104f24e9ac650bead0de56822eaa6f424379448548a6de244891509092b448d7689285f2212911d4ab5caf429a94abe8564a0a5ea0627292a32aa9fa8eaac09e93d724da2e0705608ab2046f2353ab3)
(k 7 13 0x2cc8b4b44152255c0d2b1f21ec932ee6e12abb55a46167471aca70f676cac4cc5f64a747e881a2b335055d82a449697abb378a3a82fd414f946450922ad2ecff5f17a4ac95b05292f4bb7c8bd4e4119509be5660976f91f25dc8dfa4adda4ad2d82d3c2bb472bf5b7c8f91435f22cb31672d48c78a72bd82a6a3e525818a5aab214d5050ad7c9635d85895142f942c7cc0ddb3f))))
(br 87
(br 135
(k 8 16 0xbd146a9ab4829f2a0cf54f20c1f23f424a91f3052f4ae46d0e2e494bc54e8b23692a2a84a6a8ea0ab329eb58cf030f9768de4a5152b4f927a8aa3278d0467252ed4266e495414d417caeada38c92b656c251d455193b4959165eaa6f111eb68a0cf547109a0bb515568a622b418ca565ebe50f2f1e29895aa79522b8a795b094651d4566a0fa8499c4f48f2b48ba0a12870a120d16b389ac65312af3d59a3ea77c9350f95c952589e2a9a9d7af30f340d4fa38f98c831be54709cd5df281a54ce54d3d22d0eab05f53d8f59df229a55a2d439088f28c519761f2a39faae55e566f3cd4f23)
(br 139
(br 145
(k 8 16 0x2bac4a5172ab136a3a728c976958dca70a79696f60ca7131ae99258d55da5cd4955d39a3a2c4fcf37695a4ea6a3b572a928a4b672b59392ed5679a6abd2ca2af2960d399592950521a7a32324ad3cd3f050d964264931b6ce67a5055d2924e68ea2a52f14c49eaba55b064a242ad52d452ac9ea8ac9233571e298b1b2576be4504c11465cce457539554ab51c868e4fe32091aa9925dc85450b9d55475756b54e425772339305412429ccb67a324653c63efd2629c9fa4e55d3052d4c67b05)
(br 156
(br 126
(k 7 12 0x50a122548229d3c47cde69905a38b364a6d2b46410550b22165536b8c8b8dadf207eb6d3482e0c52dad716489099337a3cf4285330fe3228eb18489b2448f59c51c7e8b2ad03102b364ae4829e2a0885daeaa3c482d1c7e4b519294b353)
(k 8 17 0x42d475e4a699281ca53108d5b4a3325365295a14b5554d495e6072d0b38fc944a846ada9b184a32ce5af31369595a14b55525315cd2b2b44da562055b257889b284812a5a623c8327a2f26d56234ad15b254f4a929a9ec8592f90ad2caaba922aa969a4c65b1903051aaea6ed64c68e52992958a3bc498b255a2b632192b1234b6d04c10c1bec666a216912e5412c4aaa9460cd48fb24306aab6ca65b094742a5825d5424c5e24242cd36a7a330b15248cf4de2e74d5251916f5d5371aea63e4f14689b53d195cc2c60a5aaecf502304549827896284cc4b795b3713656ccd1da393d11d5561699a7a438fd9305))
(br 46
(k 8 17 0x204a113d6497679aa68af91193b5f255b04495928c9472b4bb3242a5a68c95a515936b7ca3a1f2c9064be67aa957537ba8b5b253781c845ea3290894abb254dc28e52cba5e9b885cbd379894795a33450aea83255151a30a333f1455764aaaa32bac85f24a5194853781bc4aa89b4fe62a495a8ca422aa9b2b52b0a9aba06c90a35e952d30b9234694daacbec668a2e451972ab1728d34e6b0909bcf5655155528aabcac6495295cce324dc699e3472ea99a7ac92ee424645ae93218ebf425f3f98a4a3f55d99850a9771465414c67b05)
(br 167
(br 24
(k 7 14 0xa355c978cc22cb9235923e8c95da561b49127484a0a8d176bd16878b24495e2bb244d2529bc204a5789a64ea12549033e4a92042c73709d4629a2c8f648548d2c92048d28505295229598c2334555d3f1fb73378a1324bb14c8fa5bcc295473b51f4d5e68289d40c8b64976ab)
(br 2
(k 8 18 0x60c952b4a5f34557451e7a2edf281c845153f40d21323253e8f34bc67192612abc40f6519f49fae642fd1e240a8f0520a78ac615281a5a7b254571bcab2cdda2740f4917890a13a2d0311ab304e56aa5922176f212b7d1503252a09e67ea1682a0763a382b6d6baa5f099a8b42f6c4bc4b9305473b478b264a7ea5abca6a3f50b4149fa5aa2a0685bc6321932d183351daa392da9d243f56246c66123e4769e2a9c2652691e216251a0cb322c6b378d34b4fd424a93d846a0c8f1acc626e1acdef110314d1647b24ae18cc919d4715d56a5)
(k 8 16 0x14146476ca5f34557428d0364a8f210ad1da2975b47e4a94a42f9233033e81f184aaf109ba822ab24bb90bf456a8f051e2aaa0a26c8b1f4428944f5165915a8d213296488f1524aa44f3122552ecad76884a07451fa85a0a81d8e8e34cab9a8b427ea2a96f9929fa1475b6250547e5abc8fd2c52b4bd2d8ca6a183350b1306f28fcb45692da9d243f56246c6612147a2be478aa7094b652690a32b8f12848b34d4e4ad3734ca75983dd2d1e0a556a5)))
(k 8 19 0x1466b22c3c5370cc698678354c5f4d845c2d4b60d533596b28d4e959bc5192281aae1465493a489a6c94d4811fd532f88f9bc0b4d89b4ac4e3e4ce632e6abaa62b4bb4ad4e8723c9fa6a5084d97c50a9cde2848f18e96f327aa08a55d95a958b59bcbb3cca32049086f7c97679a533d25e57d2f79c643c5f2829e6ad3f96b3b47ecf41bd36f32ec789f2ad4af0615ad3283050de79a8e2355a54bc5662acd39a88cae2a3a9248529424a53c89b29c6f54962f12322b5e2799197ea84849e23f52231a5656b4c465413e4fd79976ab033972489bcb17ea621be1278c146365)))))
(k 8 17 0x136f321c558ad4bd2303a95a9328c628dcdc97e5c76881469462f536558f12ae9f677c83c55f7c9fb6790815737b3a4653be66a4f25e559672162cf411bd369ebe66e3e66a9087ca42f159cf33250e6315229c9b49a6a8e8f14b4d32425ed5a32bb49b28e4e55b092af4f8582b826ab18d4d14ebd91824725a3a9eabbe4fd3b4bd79cfc84957858f94d65e7987ccbc655ad5f3ccfd438f91574254f4a4cea38f94394f0b13d1956726cce20d0e53bcde212a6729da6b327a3b52f558f699878aac84a4e8f03)))
(k 8 17 0x1530b2ac7c8f94845e89b43cfde215a4abe4bd55aec5d9065e88d20de63e483439261e68e8cac15583c69e76a8e8ec2ca4c25a6b30817890e46956235053c45590ac12746096e5a5e86f20d5f2ad3d8f85c982789a455a542fa33495e260a0428c8d2b45b11a9b789571f1824251a2555685109829e209254bc50255af576508a6ad628d6b0df2396d7c9688555d3c85a0a7ccfc51a46558811f27e8838c9e284b1e95a14deb782476f429566fa7d5c26c5328cde55c7ca169c5c2f51f51a5a478bd5590e25a4f215e646c671e247d5f0c142b42529265eacb3d7c8c14f66a18fabbe52d8cbcc47d2d60aad2b59891cb56b51ca121d0547da70f))))))
(br 143
(br 120
(br 83
(br 88
(k 8 21 0xa9565210b331d21308918a6a7ce59e464ed51a5246553171474ae5279c6c2f65a254bd2ccb22cc39ac98e4f448b1cbd45cd254859ce4f32b63222f392a5fa4d52145d4950d631b4bd11c4a97a5998f3912a3f55263a44f32b40e12259159b0936692a4caa8a56c6425cc726e7254bf44a22e63a6a19643392727995a63c64c30b22f151e69584a952af8b8ad2444ba0c93638f32368359bfc2f4439672b2174f09163ab6922544aa44752b4821f4951d4ad2a633090872f5094a616559e619519678bd28c9357a570f)
(k 8 17 0x549f27ea328ab3c5e8a9206e2a2a321bcb3a78499d5832cddb0b16b19ec6999a647c5c42d8eab1171dcf62b95e1652659893425a6165193e4b362531378598f62ca749b033c64414f45959abc598ea4d8f65da5c7fb12ac9f2074f9164c28d0cf1d672959e6d34092b45c4994a4bb3c3cd566790b46cf349b4caf5082132b3a884bb53d8791e34de6932ec3a87314d76799ed520e6208eea526cbb0594d8de3b8cf45cd25da0522950a65085092af96088788493e569326c431cd333cd52256a948829a56a90f3959bc6517a2a48123a0d431ed5e2727f8e6834cc1cd219fd0c43df28bbcd7655895037a4c512546542b048797679906a959a1c126989bd2a5988726c8f10e3daec60a548510e3da0d1b25c4acdab334d5213d1729e8b9f32b21c21aa40de8d4aabcd35081d59e4395a7eaa4bb23522a3))
(br 103
(br 77
(k 7 15 0xed11258a4b0917a58bf51946c84a2f0b0fd4a62e2adf23b8a14258e5e8bd16c3b97b090ee9ba422dbf519037d14535cd2d8ba7e2dc2d359ca0c15294bf5254d5158ba3645e162c6aa8f26f8490931cff76a448ca2e0eaa8aa4c784a2a305553b4a91d53d7ccac928877c9fa152ff76a16f3)
(br 71
(k 6 10 0x127819314aa8c3f52e50869214c12452a51ac4f30a334dda9e9fa1dd371bd3f79aa4224da258ee1e4b14a8a341952ab)
(br 65
(k 8 16 0x1fa29c5d4117b092747e92d84a95253b47d149465fa7f88ca04911da3ea12792572f2c60643821e4a43dda0f2754ae9ea10874ea5df240c3a959308de7722ea78fd69a1e5322e27b0b2769f191ff2b4a8451f48114b3ca744ae2e952344a92d95a7a915eabc8b9fa04e95c5d2524640c0c329fe3fe5691578298c2af2f542c7031e06b9a32ed032af4c73c983090539ec955e3054a9312e304892947b15c7525d2a7c96116415e5325e2e17a82257492748519612791230751795a4434922a15ea8cabada4d495a38f98787715c4b6067e88d84b1ca33a890a544a8e28491a50b1c2252aa33068aab)
(k 7 16 0x212298954bc464f2c789e4a89190bb437a2b4125e48c2526256934949163aa44bd2125526a50714dc798a66f495522a4bd50a1c8ba9690a2a9588d2d91785a12142752452b21cf33dabc8487ea13631173c8ea44c2c5b0f22cc86723b54b42503485251da3ea561eab))))
(br 135
(k 7 14 0x3baac7cd05254248d9412b48dbb44a6c681a87475594f28c33a36ed426763b5992750985acc0de2bd5cce1567c9769556cee2ac834b84c5f33d4fd214542baf99eacea5db4799f35b0879dcde8228d3d1a42a4f9255574de7a4fe972914aa090b2aeb627294a0d2a4ee6f210a54feaf1976831aae1399ba1c9559d2d67514b12f52b848a5c8cf311579a96b3247034864aaf)
(br 99
(br 133
(k 7 12 0x2ec9112a2c68796d6446a32277610bb3bd268b2f06156a3296ac455a462984aacc8f0f29b102609d67228a792a4b1242439125897c2c6136d25e4e63298cdc514e684a62715692d295211c4952c490aa522ed0b13d843d2c332ac975985b6068d4d9a717)
(br 126
(k 6 10 0x59bfd291318c956295492a43ac0e564bc9d95691c66722acaf2c4a5a3bb5150534bd0e1f94717629a57951072f25841ce4aaa734b3e4515072f14b21454c317)
(k 8 18 0x2b495aae93a42242aa9345f55d2756bb4bb093a5a7fabf472bf2f48d357683aaac9ec8d2f949394ccc20fb4f565298c94b0fd6725291cbcff92c0c28b213d99518c954bcbb2acb3258a5c952f4b497adb294651a0f321464c225c9b2cc0f625a3321bfa97492a5ff17152525192a55a5652210f514b57715093bb55a9a976094ce4752b5da99a324f4ff929e476a6692c860615a5751b25464273032ce4aaac8455506929572f8b87d15e21ea2ad2ee2af916b9d8b34ed5f55dfe24e463b54548c3a97aff12b7f9565255d4567628e9ca92ed7ca5287ac82a6ba7ca92ab3fd3712695a1c498871d4892355a234c1558ab12a769dd52830ab2950e4dc60a1d1a21cee9b0a949a463c857a0d3343a3e5e2ad151ec15aa7d25194188210f3b24d234792c557228c9856309)))
(br 87
(br 89
(k 8 16 0x92ced0e37c250312b8da321253cab52b305464abfc769770b14137bcc4849576a52236abaa2ff40e4a3fe82849174246f2063f55209a7752b243fd0342cf246ab4a0a2ef30dd94468de498815492a518f33250e1e695c653122a257473f5192b4f260a8c4789285a067c9fa1fa7951c8490a6e949f24ee2a81d2e2e051e253590aaea88f38da7aff10e319216462e79c5479c0e4a12156636ff4a4b0a6315a0974608439e6813044b5193e53ba58b0ae6aececf990c5e1645cb3bcc93818b6a071792a825654b114a3ab2a089249a522924a92f174a68a929e449a52c18490b45cc97ece41f54b0ccaeaf8a325446840a352a29633abe4bac68f256425198e2ea383388352cc151c5cde20c7ea8c9506f3c883b3c5de74f)
(br 77
(k 8 14 0x12a5e9525898c2f546549627b182931373ce060a4b125e9bcc458a5e1216309a082e8794690669cbc950c95acd397c84b18b8989dc9513748af5466f095409924885d2543fda64892a7790864aac69234933c8911e42492e950f890a169555c9ba2a8da43251ff419e9621febd25509304691e4b1519f4559e61b8b60f6adc0d674b8632065ad437fa175f4a66eab840d5b4dcef2f0ee69c8446a54b10ee9892aa38bbb418cbd7f9233d956b38909468d254bd2a62e53)
(br 71
(k 7 13 0x24652c5ced3247d1444ad462a9a47122e91850cc4ad5185b4aa4baac7b819dc25c56be5197690e3cd1592a823cc8710e7f8c63091a831ecb18ba0485a064b8ae14c870fd2586946a0ca30973c962ab8b9174d5314a519484f97685b62e97923033fe4a2ac4192e55977172a29dcacf984a544252b4387b2ad2e1565d8f6533b84995685a32ed5067aa9)
(br 59
(k 8 19 0x25e91a867998c0aa3898c5b14d5952cf2909bc858f942de687045978950f952a169aa072f25f8325e7ed5c4ac8e2e0ba6317a530dc9d97b2345dfe2068ad9c85bb415b5ec40a5736634e65f17798b1a16c1a6e23cbd4313a5297a5d254de277094bcf342cfd079284a57c92a5e9740ff2f6ce9bc6d159d91b8592b7991d0e830834e4c919cf3768f348d218b87921e2a25f2317b43848f948497a43177e82abcc2136da3d0c1dcbe06ab1095057a9fa5618c5590b3fe975714cf38b84a97a31bfc3b6370b45d4390b4c8b941494ff4dc54c5cba5fc3613af92a41b43a467b1063f90a4e884a0e560de29a449d1f412583378c1244f65289d55d1c3d8eaad818318ce7920c208f33c906ab1d52a3fcfd06f21e8e8d9e57aa3)
(k 7 12 0x9b8e321051648d238a1c4e95a2767a12e9d154c279232958633ce0621cff3f5211bc8c9fe7c98490a362e812064b9153f44295a4e88748a8c8d8b84de924ae5a21c93a29e4a4ac6120f2968ea95a8a58c24f3a0af47fa4a1db478189685f171a67f9e6ed22f098c87ec5d033fc4ec2656515094ac28cce138ab4e91b1716c3fe2e84a1c3190e3ea5ca695212378ed3fd094b86f4250ea7a2ea9)))))
(br 105
(k 6 13 0x84aa43ba4e9a906b3092a36775488d1bc6357415d5d9da0d6628f095e8a919d199a879284910c95997a1ed528cc84fd55d234cc1eca55fd064dac62e97)
(k 8 17 0x1853d254a528c196129ea4a9a8652246930856974fa870a38b9bc7f0de14a4698c757c9024862e4a97a0c6a366d0b24d733cd0e9b25eac879282a32b5f221c9325c49a8d2a24297c0cf948d0221c27c5d5728c6f4f5528f15a41837a8c2714660ac52108d418b67f8b9414ce4e2b4ee1068f26ca52548bbcc0c99b9a4831cd1a5e94a063371bc7320d620da831066957d12a309ba92af8c46695a141b88a17565146269fabb2872b3ccde135194f47722506a91e625656c1438499dc43c649ea2405f5e8c68d212928fa873c9260f2875488ba067924d62ad121a4a6224ce21cc8941cac9e89b60c55318552c6762c696c84898b8a08e2532ca2e9348943b24318be3791542d199e992275193e64229f09acaed2eb3)))))))
(br 118
(br 99
(k 8 19 0x4a8f24496309057bde1254a523c909a083ca16af6096323096c848760a82848184677bbe49509b81a127bb04539ee7e9532150484ac6721f4553e4f711a4a8506424ad1d553dd233b9622a527092424a963030f9486127ba5b1b41896a2e79504f71ee4c92a58c2460ca5318e8b156aaca084991e3cc2cf73fd823229ba827bc85521fe3d95e55dfc60a8a9c8f27733c3fdee4a92253c8915f7f58d7426ca77b8f2184a758c5c524915cc9bd868e5055b2115258841cbd9e8bcae120b32a65e90c2652d31654b4ad908fd1597f94b2123a558b30b2cb0910990a7341548a908d8d26107321e56aca464b4f506236831e4b22ac2ce774b33bf425e7256c2c5254155595099bf92a36b566141825a2e978e9755686b0958818ab5f319)
(br 89
(k 8 19 0x1dc424524de8564a1c23aaaa62abc65414de122b44c51990a12c98d840d49a7aca44b2458d548d8932b2122fc752508925509649d65a9714155e125149bc259209a978daa4484ee324b1046c849b2b5924ca6a4d2a4259dd2ed3242326065c87d7c90354853c311c4732a6c3212c52b84c3cc10731c50e5880db19848ce7eac48cc8541172438eb2d518f342d82133094a4812e41d4673e48bc265642c75426724263b19242619270f4b8851dc971623ba64a5254b9558212a34ca151a212c12a412b494c8a32656229299215830b07f58982ab69a9c10930909428d2989028d3f5921068708343d0452cafa6eff11e84d059229e1e419a7212555228d7223446a8d82af)
(br 105
(k 7 13 0x48410b3d8c8c2b108d57932509ee56b244da72c112b45c7b489124ac7ec85421ee37a0c8ca7248943210f353cac9b5889723d0f4ad929515661a4a1dc58a9d0f3dc7b94e1d56194a3317075a092b4bd8220d634907bd7545b090f8cc86124a5197989f847c84ee22e244ef3941abc8caaa84982a78584951b3b84e56c833187b8b8774dd273dd1764841a5cf745ec62367726e8f214d5fea9)
(br 103
(k 7 12 0x1193048c941245212ae12245fa798484ef0987aa48c8a9909217e9e687a5420e2e8d95a509fe304b6aa55d06351c25218790f3f632f91563049125d093c9464a8a33e49715c256527c8f95164277878c14264703)
(br 87
(br 129
(k 8 17 0x919931711c2c52343cc924ca6974dc485499c890ce5022e8ea65152ad121299e61231719491bfc2e9bcf34189092e4a99cf355815c6f1a4c348b24a51f4ab1fc5ca5430556c994a83518a49932d0c948d2242a8cf677162244b12052e4854222e8128ca1a5e4e5251e65a77123550eeaf962a9648b1255212eb7f122649267fcbc3da5f439b82051ac1284b191a6c908f330c5d53d4216339474f3558a14e4914249bb04b19187ca43674de1e8f)
(k 8 18 0xc69b0974e5fa9680a83058ce5fa98c8c097a6d9339285faf312d90bdc50a324b51979c2c1e4f35c9294894227287922b10f309908b99aa543061e8ca527f8752858350c8ca1e84d9c4650f426ce2b8834b841cf5ee3f4a62f90b4d98c87a128598443d0911cf73fc58612859ff831fe55d9d063190951d1b4e4fd42d86779092108353a6eabc6464895b0a9221cb1486325cc240a161c653748cee48d199e972fd252f39f87bcf5092e416299a131932672b19ee83182425627b9ff23252f38baa4948232419b479216b2988fa21542c9152ad28253c3e4243c1f4691e51ac9242aa921a0aa6722855d143470acc65525cb2491a63397e887aa48d1e4584a63b984325725690b3119321848548ee42e46a0aad4711794a42a116d4f4819f9233bc3d82f9))
(k 7 14 0x41ae4a743c84883294ad7f90a53a1e184a79cbe41e54a23cf75194f210c63e54e5c992811ee53a44237677ca5690825d49a092290c244392f0f7b8474ee5352395877467062331bafa5dfe4ac771213a903192320879fa570f4de36219eea124243d1943a0d4ea9064c84f957c754ba1f03))))))
(br 124
(br 100
(br 123
(k 7 13 0x1064791557de691c5d0f4243195a958f651840c5c45d09aaa46a0cac4c4614e91b5093d45d52530549024b8ba12ad418418af171ec6f2f891a82aaa62556431743c3f5567d28298c24eeaf2ce15287214bb2bc978ba7e3cd3b142a8d256d1fa9ea2a91a9717424eec3)
(br 135
(k 4 7 0x3cc4855e8a93d2b566c313d216424e9f509)
(br 87
(k 8 16 0xb34cc831423357c7ec2caea62a3bcc2edfe4b11a2053657117bd925a794d4d55d4f525a096315647926b90fa46c94ae18c835295d143552aaa0c943fd835062e504fd2a6333d026dc4835455931a5e8bb0228c54bb2126a8aa1292811b51b6c5525a582a29a956a52062b4142e7a6351508d3eab34d2be2c94afd0822cc8352cf6427927a30cbb2aeee03b18e2f3dae91a22a8f2b44e9fa848b236a2a5d22e8da13394185ed3931a2e1d83cc6cba27a0c30964a60e247906a91f4850613c8ad20ce2a51398aa1242a35661ed6306355d4a1347147acc7ea32f31173f54284b0cee8713a5ca122ab25604c34240c62eb99088aa32b09844695a412e509a09214e50998892a832110a2a95b3908561bf542a3)
(k 7 12 0x2128f25490a36849213c8ad3f509214894392a9ea5c243638ba4a8da12a30b59bc9b48e2e938f628c3cc844a8c23ca74fd24a4e92b094b88c9845ef36519bd0ebb03f62f230ee6f5197613a7ec84369fa44a8c4869a84a541dcf295cf52ec3))))
(br 135
(k 8 18 0x19e1cd869cc84953dc5d88d4a8f23048198631a7f2124f4b379ef6b19e61966214a93054e7984c8fa4a986cf2ec4aa42af28c8f1199f8eea7b5a4c206cf30caf15198a9d3fb584c56681aab21a78a7c86bb470aeaa54f2544091b3998df460aa22631b1e49d4e4c15184c8a79f451b0eb9539874d0a953ab45c9864c93a548cf30c992a6ab5d506420ee8328c29d4a2a52198aec51b0def354242247ba6ea390e71a8856a867240a6a50551283232834d1562ad7661bdc61942a0a8c9babe95a729ac86c218639a9e9ad357d8cc543c9827b8f34ec50deea38fb2318254a2a90946cfa0842d049ca84478aea9b2142aa2b92aa33d424c53ba0aa4c118253543909ef4f53919135ababa55e9aa18b3d7546a903ca5cb95994e2e657150a3a166291a533926a1e51ea394251c85873d)
(br 140
(k 8 17 0xc72bca11e44b83f55e63a1559295423c8c71f48d4cc8446c792bdfa2be7aa90a731caf7e9535112324d35535290fee6c0ab28d94ac104194260bfc0a730eeb217fa2b4f0a952cc17f9cd17a6899c556555535be89730c870a361a5eaf24e548b24184b9ff21a7a9c97a97174cdfb2b22e939863f48d274954b8b345d634383c90e4b9726f121a6b029a98420cf62991ec35784c9028710a4ea8c9509d4093251a5c5ca354e2ac45d0e3ca0d4929d8ebb07d8aa067e8a961a6646d414cd0e2a2fd267038b857a8cc31faa12ac8d11549d4240cf4285fa95538a740cc322aaf2e428e2aa12a59ef30698a94a4ca2e242513e88a9027d565314e8813689ecc4695481528340a433d59555536a2ad)
(br 145
(k 8 18 0x14341a5d152b422f675583bcbcab4baec4265627495146294a32b5062f93697030a0c9b4b9fd7650bfc1067f61dee4a93a1ee85e1c7f255766094226495284c155a9c544a2988eaa082c2a394cad3ca0c750a649cbcbba52c888303255524bc955c87ba04792545764a42e6ac1469463f51503b92a30d55062553179976a90a69e9363b8fd2ab055645d370a5abb179eca559525414c4ff27b0b31a6093b2507a2c91a5253a1455a7ea831550abc2857a46abe45d25304ff1398ba9efd1830b424f216b559828bc953513984a7afd3fc9c95b1522e7fa85eec7)
(k 8 16 0x143388a2bb15e3f90e53af659bcc3e95aa6a43392969ca662ecad52c5c9cc244f6428d9254f6727e86f30cf70de22a363f93240d8e25caf619dc8da6c67a250629c21d4156e7241936af33892a42a915e1e5464e91ec32655a33d0345cc13f5e61bcc125cf729c7ba644bacc3f53d9090a535820ca449bcc231c619dc9b19489212f7aaa0c97a7a539ee4e5854f6b22730b40d26750a224d3250ab47bbcd5737)))))
(br 132
(br 99
(br 105
(k 7 12 0xaaa5456a9e44966b108f29e46979fef71fe3d92a7b8a7ac4b3232a7a5453bdc962ac919fef73b8fd083538f62f95657ac59f490634182ba6c837ba5f170ad589557ea5a514613f555ae81de9e4dd1d824b5222aafd2b479c08388c2ad24553211224691e3b8b167a2f2b)
(k 8 15 0x56a6248bdc5d2542455ec10f60fd474ad3989544a6412ccf1ed325790e44ac5fe15e8eac646474494984cc84954bd1546c640be3aa44713f4568bb2b49d29532799088d26d0e448a74a8245064794acf588a0aa5312443b8c25e91a44a540e253b3ce620cf649ac646256a4cbc5d91a56a5b212543d8ad2951e2f96621d0341926b18ca5c48c7124d064d84aaec830c64ba32530c31d3b99e4ed4145c5684d95b2d4de8e2b54a49c844843ccb68e8da541dc71505319189b52bdd32524929372f23a48c8d504af41bdc4de8f21609231f4950e2464894a97a53a0c4a496b324d62ab))
(br 129
(k 8 18 0x5da342a292a94a912c753b853d93210b5d254630972ceb2652686c8ac551242b0aa31915b375991725448af576970c99784b93a4d8f2c9a88c95192a4b5192529794725e4753e5a56455cbe4ac925a71909251922ac7191cbc8ea329507fcdd2f4971a5ec855225a5e9514a9295954f90a5c3eaba0774aee32d368b921697c964254b252224aab4658213691c2c4b9c44dcdc36936c91528f12e25e3b1958abcae97a2e41e4ad475621e45ea8c5f692b196a0c1ce3a56aa4322712455d2365e049909e65a774b8c14b52128cb12a5562424ea0cc112e56aa4909de32cf)
(br 89
(k 8 17 0xa48567341a730b08d85aed2b10b51896ce5614ad4fa38b152c5c55845cde529844b4ad622a50e1bc8751c74268e6439124ad2129290a5685a8cc898562264bb5c8539627345c8923a4c88ea5ab12d952498a329cee2ed729722a8d8c88ca828ba5c8d5ee6e1735dc84a925a28eb0ab2aaa832d23642aed942427526490ced5d4bd3c4b57d5052eb3c5d924847715a8e8ee2e29dd3c9686c739097a28d574cc898ba5da6ff0a3379fe8c92624a295251895b2106f34d652e4632b45c4845c906a38b83ca169719d274f03694a87114c23cce5922e44ae961be5e1de2e90b244b91e5292ad35492d4751b60abc8eace24cab5892d26296d1cc92c33b4a6424ee570f)
(br 94
(k 8 19 0x4acb928c30e4291962438d343d2395843cad4f549722472d584a953cfd174ca146439269156abc12c6f48d4656d2f45469a1e91ab5224484b1472e8ded30e695c8d0f588195629724d72cf0be24c571fc4baae6195f176991a318989631791861c7550e5a9795bfc25c874852530a62214ca10632931504ea972892f0531ec0e4c683578ff5054654a5c52d2322f374852b578795695213b45d4654a5dee67b4c6792590a570f48843ab43caa51209151848a8c677fa5cab43c0faab15c6f1227ba3a1e95abc1ed5ecf5c84890626f235648bbfda69743c25cf2cf21d32771325d8af2c4892e49588bac59f2312254a8c7f9370ec5f37aed2e26f7d2344dd6196a6233ec6908cafd243296982e5628eabc8955a6c909629492b4845854996bf44ad4613deebb4b80fea32564690a1ebb146cf4a4b946956a7)
(br 84
(br 144
(k 6 9 0x2bcff30ccf2c24d929aaa835d0ff4ec945051943c3098641b255d5268aad1652ed175563226f5d57d1955592fd)
(k 8 17 0x13957a1c570ff30d0e58a9c2c646439262e59e24ccf5394621c254e27729d86970fd7f93b4bc25e874197648def7f26c7fa5e91ab6775794621c9528d86c924667a763687120d5a28c6d2b54e7bb4c2af23a5acf0f2c234d36679920c2a34bd5a1932f48d3a55d6b4bc58557a596297b4c23dee186699dd5ec90a5699929bad7550cf51a969797360963198e81c5065dd449116279272c924699d04474a2a89221d2839119269a83314ee2a28ac948d7119258ce458ac329465fb171514ed45beaaa98a2a2c632a08cf29c734ecf71b4ad69871305192c4559ee304f73fda71d246c8c54fd8bd2448d4745cc24d8c351c8711ea1d2c43d9cee5c8919871d325173f5ee1bc9348cb13dd4e162478ee51aad9f3f))
(k 8 18 0xafa5c991d426d2e43aec34eaa2ce8ea5e5a8c91a60972af15e47565969a6f7061a5e469d9ef0f04c8a28cc8d294ecc36991aa709723d4a4c93a23c96a46f75d9365b43bb0d56136558ee976983a94a43a442e52b419361aac48cb055e4b4b114612363618bed32ac2fa354f1711d45c8969a6e1d47f9ee2e2b09124da9e912c52f1748d599692d558294751ed2e912acf2306334928e6194e0c961bdcaf156b18bcfc6086d49592aa94327f651765894e08e913054f57d647f8264ef0bb9a86a7a57471feb28de52851ac6bb2aed7171563dd8657857c968f2f28651d4eb0ca65a0ff24576c93053a0914a65a55a8e60d853161453a2f190ff29cb12e52e9ba32559474fe2f55575fb21))))))
(br 100
(k 7 15 0x121819527723c544b108d975024c963214b952b30b390952bb0a78ee2bc851759986d317b5948959a66870fa5d83cddd5d284870fa37ac67256c575ad2f9091712e499f4a330c56d294de42798c2cdd6b4b54f97890a8491134716193748c8bc64fa778184ad3f61a6e91a9e8317c2947141c5c4a48a8f24294a6e8c9dd521f451242a9126a527a7159abc2bc8f2ec2faa62e30c3fd17af94a9baa642f7)
(br 140
(k 8 16 0x4bae48daa411765d43958e6834752eb322e8e9e6d308199cb31552e60952bb16660942871a65d91724c5190e2d8614eb0c618cea4a5cab2ed2a16283162a4a5c1466f8bb4d662e4c308330a84bb2564ea5d5258cd34f4a515255aec59d542a5065365650bfe42a72467985997395041a55212a54258a5c509065292a4396260a04588a6518952a48160a42298b8589471722f3f0a12c6ce5c94645e672b1fe49c854e24c9092a811394a8da51ac481956c13e854a84b305d54cc425d398ba7e2564281e542550659a42291f586af25e8ba060419dcb11d4994b9212955e51c5c28e2f039c95240c548a97fafb1730e3a79b3c91a769784b9f5458b85554d4cabe538b39dbfd2316297c5e5613125d329304be3ca14095295afa91c5e721672f14e50d2ccf5f4ff8e976c7)
(k 8 16 0xb32fa7bb4ca12172d2a52b0a985cfc123918b98617a9130e5a50932538a5a6e9ec5c991236388bc8d371bd5ea10b348d3d0bd37d1c2852a59a962e2c31781cb56228553291595852b96899d66aa0a769a9434d33315089b1d498cb5564e42ca6250a6e6e564b14f5312aa98a7a611ee994ac59a9629aaea2b39c890b4bd172ceaa21755117a7a97471ce5a95b4c25683245fe5395ea117645da6ab04cd262eaca5e2c29e9431794cdd72252af22e99aad532115263896c5d0b55955292acd2cae9cda645c69a472d04aa429953ca7638de23b1748d4f4b55ea194863a9d332ac31dfea3b4c95c8e62c1)))))))
(br 89
(br 99
(br 124
(k 6 13 0x78bfcc12a48d2ad33415031ff171370eca74964e8da161837e8998aa0c3b4965e29455d27becf52f8bbcc24e4e8592f14dfe29c92d3e2ebb079908aa578d2449528a8529e49894a892a5e2ad)
(k 8 15 0x82cc41cd764195b210ad908b64aa066111b14b217f9e6558769021aa7a1dcc28309341a5dfa12a81985311065d9da56c8612057a93513f63a2a91734a043ce761055f3110220c860aa915a4b5fe798791fe339e617c7341a1410a7d41aa69307d41957037e8ad1151b4c23b55283152792acb492e9307fc56a72d15a8ea2f0384829c554c5faa4a7a4ad498ea4c1b4953ea3a84c0e0ab10937989615257cbd1b485034fd17419a6474551fa8e8aa4da4c92a6e8b9ff0312a368ca4091aaf8283cd2657aa47311a41a6e47c0c9aa7f392073323a7995e469a70b84b0440d0917c7f7996e5355f27284abe1610ef34845bd672b3090ef4f495e64947f3b2dd0b7f8849375d8ed4cd5b0b20cfd4ad299f90353c873f5531527fa17214ac257952b676ab8f33fd2b2b6a6b18b840d51a7a4af32b51503bc955a5bbfe4ef1))
(br 91
(k 8 17 0x17475308d23f4ed5246558a147ca2a92a24951e4104f940d928d0ef0513b40e1ef110f849fa409e216585a2b2d1f442d631d06b8b85ca0516474f28d9fe84bf45891a44bb42561e2fa92f11314859287be50a1f2849e2195622917c0f22f9026742e5e3fa1e7fae5264b4adc5c670ea6492b84a2eff26ea1ab70f81a5c8e8de87a1211d84a1c5d1e5053f556424f94690f78b0428a818ee4994e60c3cad7ca121e44954a53a130f305e29d)
(br 127
(br 87
(br 46
(k 7 13 0x76c3c752b44aa2e618ad4ae42ac879a6b2545cf2f11da8b890bb5053c48192843bb46f294c31d9054c46130c974a840a5cf353aa4858970fa6188eaa5db5b1fd0b9b8fd41845502a294aa92364ac9095a04937e91ab923a8594ec1)
(k 8 17 0xed5491a484fd5c8a93f59278d4455d499792e5394d69d2f40e435b12f90ae70b0f25c8823b94e4a8d34ec9292a872e47729ece34d455455b40d0f42c21ca7b3c6d77b98478b21f946f11d4c12e478ab442b266e1729724a5cb2505959515154942d0f4940c990a3cf3c38d3516cf3b55cb3cbca692a829fa50546b585dc865eabcdc8da7a98a5f431464aa5e8491a82cac636510664d75478548f2408c28325446d534261ed79a725b3987277574b821eb6833b85491a5cced3f538525da29a4a53cec7740d0f079ade5ca9e775b5dd5711b3b6ceaba7b3fb99093b4f9076d6d0e278a535a16c9063498fe1e2b2d35579eaf62a33b908f95965f0f014f8d4695c3c9928724d1ebb18282a7b1d9b95b25ebba5c7724260a0aa715390ab28296597cde5647))
(br 83
(k 7 12 0x3050af316c204b13988e832ec26576589f2418ea28cee970a940a430504ea149628c51a1c5d0c2849a42c56325a15062149d204b946cec5d9064392e485322d8a35c83aa0c5c8753f4962ba5d6260cb40ea474190f4b98293)
(br 67
(k 8 13 0x225e28aa4aa32649524a789064a932a91dad31063c616254ad2657608d1d8bea32b4fe1e2a369cb4769526091a4d9321da4c962c93c42fa5e929585192e5dcf42ea1f1506f3b51e469364cd6c11d1dbdacb0b9b83ce7a30bb4368fa7eaca165da30c24994aa14414408da83548ca132a93c85f3f83b5e2a94284c97d970bb20c5f05da358e5e256fd1fcdd2e3c58293165184c928e6e469a6878a91743c6162ba8cd32f83f1cc612644dcae1589ba1f6755e16a334d0677)
(br 75
(k 8 17 0x1434852b2ec6b12b518bb4784c993213c4812c4962c46b05c6649d0f50d0b4ad373788ea3d8629eada6f213c48117640a87050ae85ac47e1923fa3a4195c26c62bb1188f0af3b04ed768ea868f14eb76b30cb70307c92d9226b091f4ed87a3a0f29923481255762e414615cde9e44a64f12c4259d4d6204551d4fe2e4792241d5153b546978a66b2122655f6485f524ea8e9215dc2c1d9fcde0fac91d4830f19ea5e98a428ec2d86850816495a879061e279132a348616234f10fa4688518532b91d4d67707e1532120420dfa3cac65e16283102752b63693)
(k 7 16 0x8908984a8aa49f2959093b65a6911241a4c28de62126f5d90661c0c535e27995740d514150b454498de1240c372ecde29a79aa669aa44aaedda6191c34cc912181a769e8d3054549d9e63f926f19289d8de95a4e8261c9c82a7a589464e8f14245dbb65a1860ae1fd6e7693a9e2ec8493a7f052c4a31367e9622c49d82cf6061524ed6ced28c4aaed0b17146858de2da1e325a634cc128d7277)))))
(br 87
(br 139
(br 156
(k 7 15 0x152fd4c4f343d031844a8f3091fa29de6b93047ea0684982f1056a04415485cc2dda8185bcf340ae5417e8b9309418490b485031e5e25050960d3c829e219260c250f43852c8d4392a7ea9de60fc8f0fd9ea9687a06849da859bc85a7a7ebcc82b0e9f7309b339215188747899ac6a99868f1e27edaca353a5e42484bc5a64168337296426a32b)
(k 8 17 0x1f37d4d4ad90f92d5c79a9d7334c6995b3720b2b05f40a429a972528f34acd34a869cbcd640d464ad038292b3ccc312a4265a55ddb4b081304a53f5f2648a976cf4a8a5a7e9f285cbc2b50f325a653c8425cc6618fd1f89742cd3978ce6b020cd656a94f2989825ca8ca094e95c140b4f095235823497254951515211a6fd2967ea42bebc502079a55e254a048d2e5da424a9214b923525648c42a4a5325219e81568a814853a5684ec864a2c2a8a042a59321305fa4f60623aa93f4c148503828f30f340bf5da4ac76d2c34a8c87c85e25d))
(k 7 12 0x242c7a070b1e63cd4e2430b29ca961cd52513a2ea6ac794b291156046494e31cec53bce8229690a37374ad862773d1579e95aafd2c478df21a7be4908a52ae53a6a817883ebc51d79869aae5392ea93c47d7c89bc2d253cd925cbb4b8a7655e5eb38c9294ed6564279821d536526290a5f0b9aa5709))
(k 8 16 0x5196b82d3c102a9306d651cfc69ac6be8f1a4879bc6161fb3d28d217c898962ed5f6128511e419563b876a0a7ece52b2ee9e474bb156619774f9fcec8ea72214c3294265464a963091a69e1dab1304b912e81296be4e55727251ab73f1de172d0a32f9560ed4ae4220e2af908bcd4ed9b8fe178ed4a906f10b158521505daaaa8a4ea3b094283b66a5ca3a90a63094549aa1292bc42832f46e6e5cbe5262562ac8742c5ca429358ac298c251596849c8551172c32a290c5c53e169295649986f18191528c609465493a4091af10b16057d85c2426612ed0ab53e6a2c5211dcb93e5da054bb50e6197d8f58d7d2961279cec848f93c55246d2e93052ac53124cc1242b92c225d625cbb6128acb54f0f)))))
(br 83
(br 99
(br 130
(k 7 15 0x9da7eff55d0b52d33176d1b2b2706941aa7170abcfc9333e468d9fe1568bcecaf56ae293850a9aa9c9d495e5e649cf345e734f04759e931dd3b93a464ee2e2c4a915350a929d850d2de75b7fcac23e460f627c8d1b4188123460952a11272a5429d9dde62468315245982f30971555260c752737)
(k 8 17 0x1064aaa52d23411af34f4bb4a8bb256a12a5939089ebccad58bc493a362862e46d39474a6a7676aa294cac339573f246284a99ec5d2a23b2346d374e52725a9d9233cc6f52e6e3fe7e30a4f2b12b69850bce46ad8215164c942692bd0717588aaab22aa0c20dfe91cacbb90bf43fc7fc85fb1508f4fd214292150d5208f33e6ef348458ab4bb78c2c789828b87f03b4c91636a0c9512aab0d222cda4acb40f5e230862548da4a9a6af0953fed29faa6935889915ab1306430912745de67f8775d846a055a13c2bc8d40932ad2ee42f9))
(br 139
(br 149
(k 7 14 0x76aa46795e54ac5831dc9ad2c469e2609573b5629516e25586589a61234ad9ca357bf42c54b5788160cdef30cf519622856548cf330c54962972352a2bcb730ccf3b502ff0954b5353b612272a330de30f14da294d98851a66af069b0cf328e8a99d5c76ceece2643feea5b9daa343be449dfa849392ab0923d9e139bea12af2de6705)
(br 173
(k 7 13 0x7fb0ca114b5784ad7e5aabbcd0f0f16194658a0a414af12a54b0c968eea35d8be96ef125aed4261e30c9b2ec8d2acf979d94830bb2a4d22c4a92050a2048b2dd421e6a155cbb216f6470a9619625d884a54a98788b55c8f2c4a3415062747895637a5461a8cb179d3c3b5423b841a154b2a49757956242a12e5054247ea1282aa58643cc32b56e5d)
(br 167
(k 8 18 0x10a5bbfc429465497250c2c146ed30d29578ed509395145acd3909e6609463cd62af242b394677076a54b19ad5cbea86162eccf7fbc434d51484c4ae33d9c8409326b22c3f28cb1252af30de609940982833c4a325576fd0b185adea8a42106bb33caf15376ac5522c49d5148d4b4fd4ac245483f67aa8dac52d5e69aa6812de720d284aa4b156c14a4a762a557277513f4c19e8cf34c43cd34090f5c982af1fa76a864249e0af9)
(k 8 19 0xd33cc908ff43de27ea0a6181ec923492c1a67992dfa85a1e768750535887d14f318a85351465da64698de50a0ac10bba8841abc41aecd33cd1d7e89515ab185a1e27236962af2ec7ec8cd33cdda1625cabc91ceca182a0415f0f788b194990ce5fa79825b39184d24a8b718a429aac4c184820d5e50ce4b72b60a8b0a151905619e628cf369847abc87cec9734cd64ec8703590e4b1bc7f9cabc4730c8795ed341820d293dabcbb3ccd34daa49d94d4f61e79a0af9))))
(br 124
(k 8 15 0x3791ea1234bb2b47e88aa849313e4e142abad32714f93c55299590685a7eaa8a92655acf14620d55106469e27e84ea84af4ee435b0485269753eca9da93512922a59e5bbb65609557a935121446d6d4f5d85da0c8d13598aa4991a55aff02868a98a0450bfc57cd53a469da595751329d234ad3b5461359d96753d35578a0b0eb5ab73b2bf1e1826d16e579f6cb4d10254ab4ed9094f2aea29ff373cca2d952724e48543432a6a19794c66a76cee7b0f)
(k 8 15 0x7e9db3920a76cac78c9cad21614f409629fc2de30f216142f12646991a4ec24c1878c15d9053b478a0a469325096e0af545faa161aca2ecf176bfc918c12860a76b3c509e2a6a530f95a542749fab51d82834e1294cade6769e20579431d2b60b3f3ccf185a2a4fdfa1da9f93a7991f2b1059fa6b1d2b48eac635a56415e620b2b4987e8c2919e282cac7741abc20a7ea84839f8751648327ef1414adbf65620b2b20de656b0c2065620cf35790abb7f8595daadcacf32b413a8ea86561749d9f9da789facf34cbb9391d1b4d32b458aa69b92e2c55325dfe2c61226aa8ac309909e6ed0ed618b142c9bcd5214ac61d3d5ec78e608e39877a7cd52bab9373b476afa49a7b35b2bc495c561ea9))))
(br 77
(br 149
(k 8 19 0x45c4758215b6590b3c3059e8d9398ba3b334a4496a29b856aa42356e4ba54c78b8cf2b6a8cbe3709097c8e9e8495793c5448d8e5ba2e58bb43b59e31e2e8dbc40b337638b2cbd06bf9721026498ca315d231ec172c94096260942b734ca9906c78ba7e1525789724cc75bcbe362de4efd04d2e54215a3a97241a859e193494288a982cf4bd23499a60de813057619e7ec9c3f4d35090b17b2882a5e51696998a3b9c5d5ef9060a730512657c2495678ad9f2574ce2ef322e265513058e518c95b8a9304bb15252982b2b1c769f2b7499173b4a928cc7428519daf911d3788e9727976aa48b88ac75090914c84a4a52e2e2ca7ecdd1737d448b926b990679d6d5e028962ed5b99e57a5476b1e5aff09cc164e9f842559a8a424fe0b2518e51a649b98f4f7f9e703)
(br 161
(k 7 14 0x21684e0d41a4aca9685fd42f993a06b71f2193253b56e96884c2d5b8183b91d9b8fe2b9bd795ac53504ed57bfc7f84963b053fcad3c67e142f322aad7c89c9da56d264296b3c6090250903545655243e54aa2a4645a164ccfaf12727f8d2ed1e30956884a2a769e27cc8d2f21ccf0a15695eff40d06084bc52d4565e9fc2d2740d76c7)
(br 155
(k 8 17 0xdea93c4c92343cc6b2ba0454a2e8712a20606971214fc97549f28bb4c23d52818ed4247d40d921e4ed284a95686f8e88481b8dea9133418fe819c93d8e9ec3fdda78a1682a127c8bb81a3c4aa8c3e4d3b1aa72f0c9518ae146634bd05a0a2e2eaf0769e2bb7f927458ff031886fda08f648dfe859e28113356e8296a168b8b9392c67b115848bb8bbfc8b1053c57754d29999ff27818a10672843110c8b4e87d3b50ac97cadc848549427534c3f55f418ba4245c993b50956858983054c4ad34ca10a957a5a50c5d358e90942cf92852d79b3c999a6264af2dd26216f176884b3c84a2a416730b4bc22c9950a5b33212426c72329a829e284c0cd3568c13b4f14248bc0c2a60a8a9e27691781a12ad41820e2e91bf4ed10b60c263a1e29325e632dd76c7)
(k 8 20 0x42d1ba4be49555c9f897595fa8493910a952ed461acbb9184864aa690679a5f412de7b34c4fd394a6de21497ad8319ad4920c955dbf448552aba964a94625e833cca3255e21ed733cdf30b11658c2455d06518ff0557c5c85a2e7c841bf50917341aa70b4cd1b9c8a93e5151f4b1264ed4255a79b3c3d906499e6109549f2aaab4f3678204954ba7e8524d760854ab24ad1825d926f95bbfc22ec92edfa5689ebe62a679e615a799165ba84d355e0b2712e5592d494fd1239ebe509cc93548cb9216833d91713d8bb0e18e16977fa4f032064bc9aab717212769fa7c9432340cff4182651745542f955ced07950c14549da78abd2d4241fc2f2ae2e93a670356881bfc1dde2b724d76c7))))
(br 149
(br 65
(k 8 21 0x9322ebb40ca325ea78f94d52961a064d6121e661d6d6f2c6bb4a4424fd2e4a33585eb78fd99974a6a5a7ece4a89f32313940993058babc24d2e07e4691c671cc3094a56a5d76378ee2b634a24734386f21d465f48dad2f93f5510bd6f162932ed050bb9ba2eb78ef2357bfc76a5a25f09284813b47752cff213058b8b11425cc152a2823ce9e28a90a74c1b2abced22aad22ab9225f224c8b55cafa8c4715c92ab6a5a5d0f81b3c2351d60a420589a51ef31dc931bc9d09347aa4af15e3788ea4a78d453979b5b2f2ec8e92a929da82cfc97c6c2351e2c55e96c5e1213b479772f8a893109478de1177d57bcd3f45c9ba2e8ac8c214939da5a4ed49475525dbb5fa17740aca5dc875891a93274a12b421d523991a56aec416caaf7f95b24ccf2b4a8aecaf0fa7ed9423c3788fafa4cbb918b179cde06c7)
(br 53
(br 71
(k 8 15 0x1273c4ed5190a54487a4e3392f032152d27696bb576ff0f961a4a84a5a1f24ab0c52a8d334162e5bd6741646818878b64b8c42d92e5d48dfeaf24e82a1e6084b9d4bb324589830943ced4a860976fd4550f408ff59457aae8aa5f0f305490954e92ebb0f29aab5f2b721ed300df5151a5a60c9c6725dfe15a9dc9e2a2b51d8288e95aa98484c9872781b3c24e0a769e23c48d2851549c205315496305798f34162e26ef333e06c7)
(br 92
(k 5 9 0x49893548f6284a94bb3c11250b244a9d46751adcbb10919cbb7ea5aaf)
(br 74
(k 6 12 0x50b1d524e9a69325c1daa967b0c918c661adc1f56ea30a1204ea259864163a33abc2dcc33c9929391a4b98ebb)
(k 8 18 0x97a06cf31c76bfc5bc9c3fd15578c35b9da4b9a66384b98d23294c73ccc32dd9e43ca340d235dcdc30e2e79a06639fe9386998681abd270fcc725c619e6cf3fe6f5b21210f4e984512a47921e51a664243ccf2bca4a06518a590aa5e23e4ed24d49a08b72eca32bd29545821e6cf31d1740d2712e5bab643bfc97a2e9cabc84a070f1dc942a499a89824bde27c90f8aa523fcf976a0a0c954a0a4395a931ccd330c69abc4baeca306f4e94a51adeb61da78aceff19e5bc3d174bd0516e24cb730caf7f863bfc6f30d4f93a2e1e27cc3cc766d4b97d6efe0a38babc56d5eff076a3a935495a6189734d5ecf0a57cadd031e68aa4e82a06c79b82b4fd108f2f10b734cc74e94a42a043c90251944991465bb06924d))))
(br 71
(br 92
(k 6 12 0x4a9464848d3056582d345d424798af7f9a62129724d6efd0a96796eed13330ccf28d8343e2e9394b59ced33d09225fe90a072d)
(br 74
(k 7 15 0x1f2b7102989869331a96a9a8e9fabb1024bd17639098792e61821d5257aed1715e52b0dfe10fa7a4c8b2ed034e56f5b109415035b94669884d6cf13f54f45c9ba9e8bbcd8e87dbc5147330551a6afa8291a84a5b650989024b932ff5d9425896e698bb2dd8eed13130cb77ea7e818f187a0b2918e399a65d8c96195e272b2976b731e2e9fccc1edfe8e9e613af1819861a47d4760acf)
(br 146
(k 6 11 0x1038e95aa9264325ff2108db9b04879fe638ff97a42f113f67a5e578c6d2ccf4be2e24297d6dfef901e2935daa5fe3fdf2ed2fac6b2a8e8adc86129c8c14753f99a5305)
(br 155
(k 8 16 0x848c3324a38b8bb91a06af1f2d349c998ae9197649a06b71e64cc861e2f34746f235264a48d5d91669b1c424ed2a4a330d26146a940d76ff1f2152813052696b3c186f922d091094158651c5c5dc8d0357a4e10c414a5798ce930868b34c49c0c499523790ebb6387e982f943d0931c61a97035b84255e61a4ca33b4a908728d52bb7f8c12664992f91c25151e6f927e769e6ff679342dcc334caf264c17c85b9e287b0ca334ccf4581f9fa94a06f141499234c1638d324c971bc99c0c855485dbc4a334d39176519a6970fd475626491a4cc142ecd34c99210e7914461295e258ab464b0c9a17117579fe5b98e1dcf13cc3bbfd0520a8aa852d678cf2a50334cf31033db1e6648cc72dd763b)
(k 8 14 0x5bbfd273cd0f45cc722e5b8f3639f2abcbc30c932edfe87876bfe4e63c84679fe176ff33d528b98e87090a84f956992608a12b51d1f56f05127639167f9035b91d6789fb1ce6b11033cd9e57a8c799e27c9fa474a316278982a5c24f9213058ba7e8182ddfa8ad2ca32c5219390519e4b95ea916e618ee93c0c2be5ef97f8b718e5bd6c3fe128aa0a7c87b8ba826190981b3c7f98e5b84a43946bb10a8195e9fccc7749)))))
(br 92
(k 6 12 0x18cd328c7b4162eaf3ccc33fc15f052a69a84a5a0f9a8aa50976b3c0768c50922d923c95c50a4d4628d5eb7)
(br 74
(k 6 17 0x19e9d9fe76bcc7543cc934d529325c20aa967b0c509924594a61adc325055ba8c619466990530d9e0c184c748eb4ca3b7abc20b1757a069f878abd093b61e9390f4b98ebb)
(k 8 15 0x2cb0914d5494d64a5a76c84639fe6199e2ed5e348a348552f11217ca934111d829e28da52a8b04909823048152de27c89dcbd0f8aa521865b946ff3e5da82837a742bd3a7916cc90ff3e63621e7fa5c9db1e5f211fe3c91a69a1c33d5a5bc144ba8eb618f4b22ea31da5dc852f414648ff3ce9643d270a949bfe424ed1715f0f66d4b97867ab4b7828af51d6efe45c2f2dcc73fc9718e5195a69a1e5ba4c52df278a82609659792d3fe4282b3c4162e8495263aee6e0752ed2e1fe8764ab282a82811528299321109514fd5493a3e84995e45946a93494a1f2871e52156502f114669a42c1a493463a2a878619fe9cabcc72dc97ad8671025290548586a931cc12b461a1c799376193721cf669abc81a4631add9e414c321ef948d212a50331d763b))))))
(br 71
(br 155
(br 103
(k 6 10 0xa0c5d0b28251aae699d44b891c24a16390276881485f2ad0c7a48ed4aa6a424499424b54c74508f13b505504fda48a92e4a17c8f99a9fef3)
(br 99
(k 7 13 0x69c2d170f150d23318bfd0c1da2e13216219acf60f70b69ab415f5be66458df39919392146f0579626b496727b8ba0c2673948d2f829fa273338ba4f1d10378a0a7c87c90b9acec9da8243aa3490ad3dc0d521a6a94e89d1a6a9508ad52881a2e828a945d2d419eca120b4158bcc4e9260db91093128de43a0d2950d522429e9ec6f2168723493254977896ebb)
(br 91
(k 7 11 0x48ced3c50943c186bb176c97fa542adfa8489ece4ad2ee4613948d3f57a2c459ee664250b5050561c5c3c4b1568c345d275d8c387c0c90a7a9784553ac31ec8b2ac5794297649822848aa74f125d5af9)
(k 8 17 0x206bb3e42554a3e44257295518954e86092e5c992952b49922e304484c191a650f8184f20d2621c6924cc142aa41541e4ae15e7e250aa3721cc143c895492e4aa05762a4814fcc3186304a987be5a6ff167849e226aa2a5b09256422ce4727634e16572b676a1c69aa72f7c915818ed1da1daecc312e6488125477619da4564a102c34c5413b55af915348d494555115a7ec8612192d32ec31a4c8329b2376aa45da6a2b612878a112b0f2ed87037f85730c205867e90e6b1566197c879768ed6c20a811daa921d063b916414ed424f95682a49e4a4d72306d76424fd4163a7b031205394751624297b25f254e1e3f51d4d61282d04618c651887a8cbb20c409463b92a82b0eca768c33b48306721d075b2e8094d6bb91bfe2eaf))))
(k 7 19 0x59cf303743946ff33c9749c15f67172b787a4613b82ade4e15b0b3f59f211422b6b2a970f52485cbd6e1d555304c32b443d3a60addfe2b5273cd9ef916e0cf82c74ad93851a5c6f7f9067996b4ed76578b787c0c2a2848ee8754d3558d4b7996e679f23ce2a9da662a4b712f25e1299ab52533c37bcd1d858fd474ed93a06c7))
(k 8 18 0x42c932ed0328c7889eacec33b4217579ed3df2848d3195419f8c32ad2f26b093c6428187ea0a7ccbca348c2a646b8881216b13c454a8487234a39c8ed4d50956825ce4a38e90b7c9eca5864ce5093c4f9858a91dc6112e3bc26de3f8849fa7b254f90fe66d38babc2152a4090e0ee9aa3a9759d3f45da63e52115c932ed176195b2ec6313c858fe979dd3f2cb0327a495150c63bced5f7ca2e4151719309819748192f255032397f58cee25e2f2357bfc15ea7c2ced415095062e4254342e1e28c7756d2f8e95a799511b4811a66193b45ced2e8f144c3cf37cb3c55d494ce124848ebf458d4b69cbe2e8d92d3f5174d5e68a815d5ca4a7ebb9ec9ca929fc6c5895645bcd178282a421976ab2c4de24d5e7b06b2c4df578189790eab57ccf22c34a62acab5f2c7)))))))))))
(br 125
(br 92
(br 103
(br 140
(br 166
(k 7 16 0xb71b5050631f59aa59028292a569155095906d38b3481414954b8cd20505538ad5950f5bbe44a9624b495416562d5f227eb5414b147d4e9f13934dfa7c9131f24a962cd1e4596e2a8aaa38976fd34896a1eed4e54282c5c2856249a0b0d)
(k 8 18 0x26c8b43c831294d51f5da562d55a41a3c4193c1b9628297c548f63352a3e87cc7c4a5fb1741895425764f8b187a5c334c13f47e99b038b88f1ee3e570c13f67e8b847aa48b6694b15a9ccfd0f898cd58a9c126458bc45a9e1e276a95450940d1756adc8299a369161fecd0ad5566694a2620a3e7fa1ea916287a2c46d0513c8b9f8d658a3e9f538ff3f43195245b35054b90d4d5553e4699170f5ba5e5b116358ad369023c95197849ab44152488884cbd112c50595a7c88ace82c34222635a4a922d9aa2a0af921282c0d2e0ea1391e27aa410621cfe568b04fa9244a23334a67f05066c44a143e7f1306d4593eb15390d41440cd37c916cd19a8795a4bd13334daa919a86b049d89f97a5234976fd8b83fd52ad22c754351740c57d522b8da45c3d6e71))
(br 124
(br 74
(k 7 12 0x2a4d35449f2366994f45a5ca89a66722656a1eb711715d572dd8222e87a0a8fcb55148843d6e932146966d3426c656095226a9894465669146099a085609029b2ad063a9524b485304a90b796a85224a44ca261e2455b37)
(br 130
(k 7 14 0x56904bdc59076d133a3b4c9b8a715d2f2bea1cdcb79894334cc1929474de531312fa096594a5a066917413ad1c94cac9fa485eae6b2a92849494cd2741306aa304bd1835d5a52d5264b1b12b539134c5294b450a625e8bda1a5b33a3947604ad4ae6f0d04d922852f4b56996ead953172068b84da44a127c4daee92959372b6c315)
(br 102
(k 7 17 0x4ac4d16e8bc0ca08e2851a4a2941b0a921e8ca5ac44257412d62234a2b0d02dc44268ea48a151f24d3626d114b4835688f264ad5aa041c55358d5a46d2b26695c7c95cbd0d4b89b1fcd38b856c4456c5cff5b98c4d88d0ca44a2ea2a2a4988646a9c992229b9588ba2aa72649b48855c451540d068b0651128d2dd4e4c4831651124536bd0daaf881a23354552213632a9caac5cea0f6a7126971955aa9)
(k 8 18 0xa919c87adc5162294888cae368b92d87b4caba924b61e4d64a2de2f53092c24c13886d548ae8bc0c9b96f43069a5cb75483291a972de1228f296088da1ed350e6e5d0b59a9a64548d2369b50c46e8e8f854d5fb995b1b26d431ee7ea911b58c8919552b508fa6d4394a4ac127ed35391f24cb52a4bd1374743c50d1b27aa6a71093063eb297a579b94f2ba891094bc9e9b2a649a070f11a4d956ad5b8a91225bb4e2f13))))
(br 132
(br 134
(k 5 12 0x5ea252b0b751d6b27e762c65a4ad7af740ca3a06a7c4c60a5a5e85d93e9758a57231a64b97aff)
(k 8 19 0xc11e4bb2b4b2aba4be3e96a344acad4b65ea784b52688cbcb1093a797656c4e8e53cd425f2b14595d5d1fb692f0937ba273f04ba7636cae5e88d144ae2355095ccc2b0fe23054555a4544965e4ad37b684ce575756a4ea6494f7414899ee82cfc93aea9244ca74ddfa3f425d26b2a9215a7ea26232f21e43cad5ba6f139aaa45b95a29eb126c92a624dd6145531496a6ad0ad828f25884da0c6797cac225fa7b91a9f16f0f4b9494544b8974993653a7ead1ee25c8b97cac8d8f653a7c899ef0f54854a24ad3dc56905929492b73a2b6b63d1499ab0a7e8969064a228632532b16e8b9b84b68e9b162ad43e9b2f48af44bd13415671fc82aec8b304ce25654c452341424cbd5491a28f6d4966b2f08d4b65e58c7d2e15a972348b2ac89a562b5262c516558a92fd1d6f03))
(br 136
(br 56
(k 8 18 0x50a82aaa4a26e92acc344ae82be942ed1944d8d3958cb29292afa662dafa09e128bb55504ca890ea9497a4365648c14568699b4ed8b96e15aed2f4f2aca1a06d2eab2bd2b45d95b0d7bd448692982a4a699139a8a94ac1747d97cd454bb50da8ad427d031d55a7692926aa4aba5ea7e17a699b4ed8bcbc29d1756977132530554d1422f4976ac24d55a2b57a51d174ae0a2b4bd5882c669d1e529d95a4ee62a7c5def151510c4b52b4a0a0a8f28493143034081962a76a444d091a096a1367b204938a95926ab495a2e538655b4ed489d50f5481947b3aa1ea92447921483284b1256a75e88326c5325e81a7f2b45b342f48b3c96a2d6aa08a5aa528a9daa9117032f52206e459e4972c50526697897c5cbd2a42e25f172f63e1e56158c44c4e6a651ee2d8ae5395641a6d3e204a91524fad454d5576fd)
(br 45
(k 7 12 0x4e4633fc3395a5dcfca39da9f9632b12e126b734e561d4d320d368b1360834bac51329c799aa569f10f6690a7e8f230cb72b5a61366695b7156c2b66ace99a95cbd1548af497845a5dfa15cfe24c8b43d6f030898da567f86d2459a51c47cfd6789833491a3cac532b49cc3d2f5b90f4bd2ea9)
(br 34
(br 177
(k 8 14 0x11e1b916295fa138374156726b1320d36037a484f89a6c47a7cc35482b82e548be1b9169b69c5c869fe6688b30d520f2832ecad4d8ad2a515245a69713e6998620c4fe469b44cc313e4b986a934e2e0854a93e9b34e1a17cc327d7af7056b4cb54b9764f9fa6721e5e93343cd3958bd0caa6d9a58a0a8b1674b8de3db2e2fb4c4d9a7138b92b43e06b71224289154a1a5e93e0ea48aa50d246bd668fd26d62a7)
(k 8 20 0x2949f454b509528448af517668bd4290d45d828aa6c2490a609166684fa6ca22d7174344b94f35526aa13f033dd178296a1e4392d4254919ad54cafd2728a8a3cae661832b4d68609e9189a0618d1345c8b40ca13d8851e4814349522d26b70912859a608ad86a2a4ac456564dc5d1651d0f4ad1530cb724ca12b57ad305f1053f6ae9f962a58dc4f23c82dcc3789f1320d36618a90a57e9522a5367902abf49b41a1e8b0e661c6ccba5656922d34b842a6cd32f48b0f21a681254bd4197656a1e9727cae3f4549fa6956cc11527ea6a8697acd0209367b48e7e69c4c22da64dac54e25cbb1238b91b4a91e9b22c9f2f4488569768f9f89730e2ea913661b4dee12b4591e3db4c9b1ee631223a947569ef331394d62e56c4c8ba1e31c0d6f8f))
(br 177
(br 23
(k 7 13 0x8991666c5d6721a9f91330e2ea392eaf94ea91765e8ab22c8d91e9f8ba8e244ce45d3f2accd2c54efd09e8d93e41a465e848d24fd1626d44c838b88b27cab2b827a0c6f5388322ca94ba6c5ea5612e136cd4149745957174ae4645cbd8985f51d0f81adc26d058b88b30c9729c48a3cff548f722e48a6645a56971eeb730d7ad3)
(k 8 17 0x1363fa265b85369c5c123174d98ca19773f16e4dcd4b08ca851398b93641a1ea115152e2e609da58cac2962e2ec9159c36a5cfe7e85f43d6f0320a95a1e2b52e8986311f3f7b8b725c850ea4d07e9bcc3488fd5da57498b89b244ad334c353aa47b8f72b49b23cf25a9064b8bb1e4b525c9a08f8996282c5d7725e0626c7d50a7c34ca94b96e244850b53625cb153af44d90a48a2a194ff2d496a668a9da1a6a79fa072b1494354f8bce44ba7f47668ff28f171eca18a92994745d434d9074f16d34e2e3397e0a8b))
(k 7 13 0xab30c8b12344e2e4367e9aabe20d17458bb4f825e5e912159d4557a9b093669564b95a22ca518c93284ab818972ac589570333440c4e2e1e485245133357ab7081a0c4b164914597626c4d24d3e26c5930cb724ca719c9f5c57afd2562945f244a1162a726e2e10a95a6d0f30cb724cad2857ad3)))))
(br 148
(br 130
(k 7 13 0x245428d5249794911d2e1498dbf54b112b0cb515489453f50648d37244954be56bd28e4b686b592d4ae730d1434e5ee5391648d3951d6b8685265613d16a763e3624d43524bd92cfc25c4a916b7a3a7f03)
(k 8 17 0x16127641a3f2b4d40b5a4a5af7255428f8a197c5c45e6b1312baaa3e45d250913d91e49ade260a938d858516f2b979512852b0312d4ad392253126e6e2733b2864e543546772b13142a249b13716d265090b652e65aa9f4914244a832d2f5ee49496c3d312844b5434f899032ecb98f24d9772d0db5158c3414298d253b7b8293512dca950bde2e9aa0640d4f26e261069dbdd130bb899629b1db2b86c5461450d2f4f86a068fa2e08d8d8f2bd4fc5ea3e97c5c58a5f0309b8da2f714882fbdc58a468da3e98a241631f819ee8ad854f22e5e95245a6c8bdc53e1ef1711fb0c0c9ba7681c36720934aa2b0d45c4bea3032a576fd))
(k 8 16 0x4ac42a5aa89431710d58525ab8755090d495178193734cb796c148da2e81a5e8fa5aed0f72f5472865b97b2d95a660a3cfd5366a5abd19cb7898d34e52d048a14bd6997951565b6d242f5a6838b94d133a38f79fcaca9cdca3c4c334bda88f7699525bc5c4cced350cda896ea3a8651e668dc8c4b45d942c12d60a58bfe1a293472b52b08b6995228e69bdc39a8ecd8696f174d44e53382bfe2a0cd5095320c9f8ac5c9508b609355a92b0d7688d9134fa2b3541427e3648d494fe0a8aaf422c9f2268e29c35fb31))))))
(br 91
(br 123
(br 94
(k 7 13 0x455454b44fa1e1570f27d2b8a90a24a7154c340a46148942fd096d3c94a5a2ab29506be2ba44de24c75575179788b104912249b28d3e1529f569154961f1125a8aa4689897c8d0f959512050f9286f0891d65eafd1c49882489464da7c48a828aa9e7ecae92535792261b09)
(br 139
(k 8 15 0xc93f44b894c54fd54866a2c811a655d8c5e28c60953314ec7ea8b2f48c8a21ecd389921152a6c3233247ec4c448824f86f43c9f22992a321ed308d3693ec5b0c7e554a90cd8795a451c458516c934c44a6a62408e234c6993e489c46988cb438a5a549271522292a8912936cac9b868b18e34f2249b105492570d3262a12248d1640953491060a17948c44b14ac51b25fa8518610d51902989574f5849f26ebe214970c12299247a5486aa49b27e92a1)
(k 8 15 0x9ccbcaba5a4be0b1b49d0749442a5aa7c24ed43c94a628a84558dfa53d0f84aa442497b1e4d8fdb99da9122c5691aa9292234812fa5d2648ced43e5a1925f59d469f2565095f495479890f2452b5954927ca3a7687883c3c91458da31a560fe934f9c425d3e54e1e6989f0d39dc3d47959274ad365b155a4a574d948c128c524e260a629318254a624aa85da244ad13656a7c50863cde4fce543505318da76929143a89f5695f4d96c69894a83475553149552669c6230d)))
(br 118
(br 136
(k 8 16 0x13951c4f92926d61a3a724cc4156c0c2d8e21c4b319a7ea73494990350cb32b91b334fda3cacaaa8af913e6692a1fd6627d2f054c4c6340d3e224953a8b24d29e28d3e478fc959a4da19a2ce568ca07392569cca43594659ab72f22666cc489a52abaf93152d3b4bd392732ba4c5c9589326e9624aa92cd2a2cd2b66886a44ad58c1c4e53b586aa3050797a868a88919b61968ab9289527c5493e459ac8391e932cc4fa9e562a49529c47119668cd58acd038b85065f5f5c52d2adf30f)
(k 8 16 0x754d487cac8ca2af9256465173e4c1878b226cea14ea341c5199a6094ab343498a54608e2a99d9a454982292969317e9229f2a66a464c925c9130529252545618caa487897c651543d3e538a68b1162098258acc58a565628d13254b14c454c661a1146498ca4ca4ab7ca4c1fd46978278b620a44791fcb125d3e26c8d5981e53e51bf4f92452a4354927c87a372b58497c1c11e5d254aba8a367e887191464abe552a114b87a2e9790f4ac9b21ea4aba93a2f2f2aa51d274dd2f43d82a2a2a54c4c92816cdb51574fd4b5224b542950a91424bace1e2fa2e93a8e522854110f9ca0e89a2a9133592045cbe2695d7c2bac1516262cc5f49d464aca52d4946099b1725a8bc55f303))
(br 138
(br 135
(k 7 17 0xff4652b07a3c946499424fa0640cb31b4a54b8934889dabf197fac495a322eb6b9d92b5e9feccd2ccd45c92a565697a50d0345cbd4ad4629f172f52b40c5e96654a4d9a4b52b4a48ba573158c44a7c4c8ba4e5ea5a17b292949f519292f626f9)
(k 8 20 0x2a296be44891328d3e5988b10d389369f2928696c82946b3191869d65298d1c214a17ca7682b248ca8e5ea5a51df29aa772b12286b1aa399219233d3c9f51939293313260a247114b59a4440db25889f34b24b614155a26a4ae93114341fac93f96740d3ea32be27295c45414c52da4c14193497ca7298b351226c914ac9c99a3a95a7f23c9f5380fe91d8d229c8e2958d3568ad64c444ae22948d2fd4345385f26d9295acca12a6599429f066c46930358c5c5bd4f57e220be9f23c49937326068692d2162e9115ad3588b326d0312e489fca7434fd4659a4a49f244c9091b195a699928dc5c5252d1ea9a98a8b2b82c1c589468c9f209f8b953112f4f948822ec65893e7cc4466a4cbd4155a05b69e98c45378b88b95b375345b2261a08230d3c89599fc691355361aa4a3691a0b199c82b6231727cf928592ff))
(br 88
(k 8 16 0x13b4ad35088a832b82866cad3986a7691a6aff29215b0396aaaa69fa09340d3e9c993094466b2f10d98840d9b058c9317ec9c10b1740e724dd2f4c52b7e88bc165aa08855449144cfd8681e53f2d0a4a62869fe728193e1924fcd5fa0a33699b4f96c5c2ab2d3362e81c3c27291b34fd4b60b2f8889895a40e5a7ea9a9acbd0f436134710f05b064da9121e489e65a3e8b34dc3d13e1ea829711243e0e95a141e6064990a2da461a21a7918632a6841e1b2d21a7d8284acf216689294a12552e9f34c436068884fc356196a0a9113e4d84294317519a68cb25fa2252b12b42ade88a070704b8f311b6a0696cbe1329)
(k 8 19 0x988f98c97a9da4aa3c1523222919f28692b50a12ff0c0c451982c1c20b477c97aa4a6b130a5d3c9b868c98c85f5b5194360a0c1a39369f23df2524a29525ea5b1149caea5a5fd5f93c4d4d0a988c9499aeaaf947819929c8b6c45450ae5ec965709085193119584f9e4855e8a5937498192b4c48984a4efd059bf54d9599319226928bd4b6124b63240e56f99782f64b094e52d3f49c993279b8959130d4652f14b28d1311b754ac971825ed361ab0a4a8c9097c925889041697a57c4708c8f4f95657878bd4b4a2a5b2f3f4988b2c94fd958b6c952d81c244ad530d099c368e5165664c160e57c7c865458a11bd670f22259c5c9692744509af8892851987c4d070526bf1b516569697a86896d1d554e4bd93c154f29)))))
(br 105
(k 8 16 0x30c32442a548b519371704ae5295618b30f9518f966856a264e83a0b157f8a94345726d537ba3c2227f4bc2571588c7d194a62e2b4814ac8b17d0d49905255156190d49c4e4b388a13471391ae8e3f9262f51156c544455a9c99c8ba1a91109319111fd6615b15555258bc7dfe12a2845497a6f30d22a3a5614a631fd071702faf6564590686a4c86ab5ee9708fb34f78893f82887a56f7868a37c88a9ee54852ebe95a1f1511359ca4f78888151eae51cf716666c3e5a1fa609223689666c4525307192a5158fc5cde13f51c5c8695a22f0d455097baa487be48695a8ac1586a7)
(br 97
(br 83
(k 7 15 0x3fbfc88a1a8a943171173f942f91022330d428ad489124baa4549fa8a95abd1298895a98a121473b41dfa18236cc42449343cbb2a60f2920f112b61a09fc9552a4d444b62294bf44295b0d8b844aa4ad28cfd5ebdcb322e7f9179c91720e4de7e8baa4bd7b8f727cf95d8bd182244c13f6565dc1e5305)
(br 123
(k 7 15 0xa79122bc4505049a44bb17cde418a950e1f0d10597a128f894a2249aa61ebd222509122a4892457a45d270be1a12624d114b50986a3f0758451af51725a8fa2e1c57a892f8930b51cc1d54249aa4978391156c3450c5d069f1560c72946d2d14c33a24ad4461a4bd1b2446487e34a8c8d946ab8b9114348915a609262da0d3e7f)
(br 75
(k 7 14 0x233093f488a124faeced15247c7f1024fbb48fc261e8b89f5d97b49d19524448c23fa2f1f1098193ea6aecfd07194a6ea6a6aed979e45089bc9c4552d5dc647f7c97a548ed51d3e3e47f1328114d23a7cbd1da49aa61e0c67eaec5da3e4f9fe2ea317a93a3296851cb5f210a55907091e57647c6f244a90959e65a54c3c54bfdda950932ee0e2f5ff05)
(k 8 17 0x25557031c9d46f92cc18df26712a8fa0b1720659855aec913b52a82c1c10d4ecbda682a91d9254a8c370f248a552f10d4a84995d4697a0aff938bb45497c9d0512d445da49e2b0f33893922a3952930ea5d033a3cf20baec4d6069dc7c4987e91d675d85e91d229509112288993294992b4357705838a3127234a9a5c54c108f4bd0588a06bb8ba7c8183f46c49a5a88a1a81a8d2f05b3aa0aff2385e5990641481a8ca946c88a5e17aec97c7e2e3e43ca0b172cd1e7f))))
(br 93
(br 83
(k 7 12 0x28c3b334f749d0d1051c466a0a8d295660cc4d882f72331325a3f5ee8ac15022cd371ee89a0a8154c5c99a2a54815e229188c9bc6b42a3e8151823244a3d07155668d4359aff0f741c65399664450f8992311f1352e3e9f0e645d0f668734fa0aab)
(br 79
(br 129
(k 7 14 0x1944bd617ca4a86a332754c4a68e97956971517e893b04fd23d1926ca389823064d3ef6a99ac8f1464dace5e25b474660b1711fa3a3226a549351fd66478634dc4488a544a6d72532446a5a9a8a8a6b6b92c2451e3efd9789b0bc4b2cc2ba4c6323d6307)
(k 8 18 0x15324e47a8eff0957fa5282a8639894a7eb350e5f0706395a26f727e91848e8a8d2472d9582f7494ad672f3dc48e33177e8c124499cbc3f44ca343df31f20a4ba1e28d7d44d4b5ac2b226a9cbc8f2271f8b81d41b4d45112ed619acd434ccab1628298e0e1371720f0d7b84bea6478965192f414c61231391c5c4bcc655c1c83bdc7e13597c1cff18d5306354d6687a5cf748cb7110f24ce5213686b377f5cd5f3f60ac18575ac447173f17d5b05b6228c9fb7199cd494cac414ae3f66a54a57839784b9e49528c11c8f2ccf21e4c14a927519d42a56725eda2630d4fd4193a328ac15fe54c752524a52f2ce0e49d513acb51f8784251549e8ed1b263f48aa6e46a995347cac41e8e47c35ee93))
(k 8 17 0x4a953030fd81849e4a95a6ab34fc92abe88a5287a56769fb0349cbd170a308c4b14cda40d178384bd6f68d1f5992a2787ecbd6781c5cc6166a9c5d0937843c42a651159cbc51be483ca459c141fc3f4ad666312f59d4cab49a5d23075265054990a41e2207e37a6c2ba8c99598ed2a625c448547e2e075409330d3b459c5cda28c9325e9fc9c51967177c88520a9312c20a791b5668d4a81b88e6f20e93a2a93548a34145f2c4cd0cd1e496c4509318cd2891a5891f49cb14c88549d154660ab323e428a320c2352d66a0ab3888c1cb663171465286314684a048d1ae9a06366ab5092d4811023fa8cb34c8a8a4ecd8bbe40b6428ce6345d054094a588b32c496954bbfc0fd479bc958b8214df172ae1a0a642aac8124c428bd52f7)))
(br 79
(k 8 14 0x222939338cac50547c4aa6a11b83cd50f47d6247e33093b494a1e3b5092322d9b5272f5622327982c54828b13b4a9cae524be128c84ad63290b13b47f8fa37118bbf424e818f32f24f05838b5ab2fd0fd27c4488a263c9fa938f851e0e8bc151f53843e0f290ff171d43f62e87c4ddac101763e88a132f839fe8a88a92f0782a2608d51e0e8bc154e2044662e4dc4ddab504bd1cfe93895a76fd18d31115304fe18a322c489455fb111624485712a3ea5a7f17c831983f92e5711c3645677038b87f49dfe20d7aa3)
(k 8 19 0x4550f47c8fc9c47c7f2a49566a0b1720a3b65e54a2e7f9622c4bdaa6ab1bc1e4b149cbe1e3b43b5564a9fecd425930715fa38a949d157f9568b876a8e11e50c65478fa2e0ea468b293ce6e683aac0aa8317c8b0fe6f15d1aff1da8da8e0ab76a0c7543d2b49d7b237478f847a0c7522dfe936688fa6e93a4d05a588791622d178c8caab2323f8aeff24d62049ccf478fd845ee151923276a8f17898117418ea84a1410b832aa646623e94ce547b59bd46a70938fa5e55a9e49c3ca331516251bb51f11f559fe4993247ca72551a24d17238a75492c55871334994999e1e2c44ed112ba3e15d33192a47f11f9787f2a68e41c2a6532f51e1e53847154a91fdfe9311944539424a91fc6692aed455fe631fe5ec5d0697)))))))
(br 86
(br 100
(br 123
(k 8 18 0x8ba47310c798a7a5b8c24ea849310547d86126388f63593a871869f144a304fc7d9122e76d39a95622c5a887548cd224a32752ac3097a0d3e27d135bb4e2e2854323cb715d6a5399e871a888d308eaa908f66869a0eba9d262136fe33626b563c4445d5760493988ad9061b6629f19a8e81793662a90835fc9ab594a47b1e23151354fe7613f63ced6211d514715b58f234d62289a3e4751f5c6564550544c4465e8aa273523f3f2768fcae62222898d38fb1c6996f2bb0c248a8b51063891f23c9a898ab154e662ed)
(br 91
(k 7 14 0x40d194bcc74dc6b22297a3c9f04d5b52b56e22ff20a34893be52b498cd4144d4f9adcf4549f29e99b2588866a272541607151a61c41ea55158889d2cc4e99b2b498c2aba40c7535415394650945606b124a4a8e2989414e5311442b3c4ee2a4b327c4ebe5260c258d04b515baaa26514c792a72f10f192be4a0c5606ed1113b4f94e8f908f53cff4e9a6638fe23c87152327cbb552a1)
(br 99
(k 8 14 0x27a1f6a293a2669bc47cb34465594951b4f50e8999a08330c44493e4a91429e8f12a6968722281c147c8aa8887145a4acd3fc5407f15e7e7f936223fcf923d420b3313fcf94249f0cd92c462a4549f81866c451d12a5a895a296492a7a50866a0c95888618e892c44298ad74898c3098fa7443895829fe1346944c7113a952da41c562220d132548c9a7090b626a4e8abc63e4d488c6606232cd2751150ac48c9f291a3a8a88f274792d507454ff3495d1f2989631746d0746458c563e27cc326e87454475e2952c606ed)
(k 8 16 0x2542356a848f23f88754acc3b64a9b34c1253fb3566ab0ed2664a1118fa752a8a8829112851f9e8a992c562e2227723c20d7f4962a768831345b18c671467726e3e50c5da61258a943175588a9da50c5c588612c62a76a8d090874fe2e89a0649a4eb55985720a9322445e3e3392681a74b31fe0e9f041cc64ca7d178f850be48baa650a7e2a1278dac68ca1c8c87cc7c58d1b8bc449d9dcff150ee2368ba1e3eed13751ac4548aaa11469f598ed052d1b88c562e999da5fe3e50a7da6ff))))
(br 120
(br 97
(k 8 14 0x9faa488be4c74b43e552bd0c718e872ae2249891adcc78190f7c8a75e8bd4dd2d11d4265e204cd8b9f2b725ebba2f07040d9a8f8ba0e9fb1ea222e31e067f425070bd539f249a070f4bc54bfe8ebb21e939274f9065d9fe122671435134c81a32245422ae22799e89fa5653c3c4ae7a8c88659a06c6c1c9bb1d0e16992a6e9cc0e5e40d5b51bb483a625b98e24a8cadc9f2f52b18e19d3eafa1e964dc47976f91f32b2f4222b77ca0e5e9e4232f94761e8398e879e88b97aa727d4715)
(br 105
(k 6 13 0x1ed0653ac49544c1e53f9e96247d2aff0473d87e5091e9f3352f24c8991158922445da13988a32ed29d2d545158b99ab707b1fe8389f63a65095896ebd)
(br 99
(br 118
(k 7 12 0x12aa590e419671948d1d45421cce2e92a588f9494f20839da471949e7e58c9e963232ccb648cb33bc7c5b63e13e3f9e445cf3514fe960ab1f4e54528b256467a539624ac448fa4e4a93d2564a23f637c89dc951751e2303)
(k 8 16 0xab3fc9f08cacd0e21cf6206419ed3e7fd2c8ea22919225464a9bcf448e3293b3493c4c24698c5d094dd3f1dc4dd6e43cb4fe08759a0655a27171575cea254d1c4d9569ea26c9c8e3e4f443c94bda324ae3e4665a5b9344bab641af5fe2265bc5d2347aec2f506a992b388b6a6a6e1fe3f9ed310bb8fabe4b5fe4f8a1495373fd2c20e3e9da563ab2293d650e48d1d54e271514d7f9222445e87b2d9cc4ca7a5590d2a106991dc7b16d116691f11e5ea7e26a727ea887fde5154e4799eaaa4b54f27cff2856e45d592468bcb515939112264194e811fe89853c7cb78bdc422cda47e5a9ea5632b1))
(br 91
(k 8 21 0x2444553d504977faeea38bb9789d47844bfc8f51eca871094399a488e34d091abaac4f62a455337f93d46e5f2d08acf5259988f27c3195b0ee872ad5fa9b1ebb113c1926afbb65e1db2f87c4431893c652f43d11768631257fa8e8743e2a55a8492a5e9ba0e48c244da3c8eb2f4dd07479134f82ea96cf54789afe224711f33d594a8d054d19c1d5553309e55d0e4b2f4dc4be4a87a33075d84aa271d25b0748c426272f4dd6227291295451452551221c9154a724bd534ddf3251529ca4a898b193854c44b14e65f1d76c0c4da96b1a46206359365dd2c8705dc95394760650cbc4960688c4c2a4feb37695f254cd43c87a0688abe5dd2c9fa3889c752d2235522719589233b54e4952d152b32c62b1710eada261ac712548126c9124683a5e0a75399a2eff079388fc98a130f5d843aa54ebd)
(k 8 17 0x22f071178fa8e3e666ff07cc9c9b4baf44185549855558b18b8bd3e9178c855c0d2b2f686099426068c895a1d525ecbc978b320d1e55c5ca1d1e0e24c3ca129f8a957c8d464978962ce2e20f6d95c7c9a1327c9344ae3e59a2b192365a2555f2cca925699a0d262346520c41dc52f2557a8704692a872689b23c8157c8d4997a6702a46e3ca1c83889267f11f8c9265ea5dfe28d5312b54c4b888a912d7aff48c3b97aab53aec9f)))))
(br 124
(br 80
(k 8 15 0x4d98eb72acb3222ff14a21d132a49f638c727c8d2c90f218b74986190ec716f174ac2eeb758cc32ce7a51bfd0f4e87107d1a42e9d2a49110c3eb023490544d2254b1cff150a90ff27d525aabe8aa5a8ca2457459439569d638912a53d49493274a361c7c3884dcf4b74658e106874147910e18a9e2e8f3154e97523692d7414e37150f28dadc935489e952bc93a454884967e8d9598aaa52d152915e8053af84e49a1e6e92aa4716194d0f281cb51514392aa44c537495333dadd6acf021936222819e6962452589adc4eb0ca38a96d46489907312cd6aed)
(br 72
(br 103
(k 8 15 0x11742535051418b75aa745455923e88d066a8905ba6ab5aeaa2ed044cb62f0520a2aca23290344497b7a765bd7355c77206c720cbd3e841a6a7f23eaea2e712a586768ab22647b1c38b0d4f3d25e4a99a0474a99b794c65a12e4520cb529c8185a98d063894e4acd51244453906891291b45d312f60aa69170f282ce42de225de1e8fcb42191aa99e889a965bcc5515a54d4448b88753a6f3925438a22a95d5db550c799a567f8ae9ba068b854a6481b1cc32f4b52123696a2badeda194a730ca92d49ea971517b134151ba19392bab54249d236ed4f66b25)
(br 99
(k 7 16 0x928d647a1c54cf4cd23e47db4a727a99c4c4ea628ba124f62a1129e93aff29c9ecfc0d14e8f96898cb51b455098f844a0c6d3349ea9c798893d224b74562669053a2a84c7d6f53c8f61853b347921dfe44e465b9dc47d9a82a2615158cfe41d7c1c5333fdbcaea5ab8ad69ca271f9e91322aaba276f11f2709ea976d8ba471f92c0c12daba2684ad71f212ff5d8bb21d0544e2abd)
(k 8 14 0x1069345cab2544e9561333542420d523f8ef1f03b87c9c2a63e938b3172ad86a70838a93a768a94454e499156042251547e4f2d10e5392f1124d76ff0ff1dd76bd0ff43c773894e0e25392b3346c9ea62aa93976cbd4726a8da6253a2b0f0954e52fa593691a2717888535052b80c18d2733044aed2a92a2a539444f52f45cff5d8ff99d565a13b2f3b5152a2b18478febb3b6be99cf422f5158d2d425764995156c8f36a67558187944c43936468ee3caed7ab7)))
(br 64
(br 70
(k 6 10 0xb67f96614aeced22ca316e5d8b63c94619e5b96c8b28cfa2a2cf2ecb328ce6b518e4188e598ee16e3b1349b946a720cd2a9)
(br 90
(k 7 14 0x1311a4a329cb331c546c210333e2a86d86125862224d111093aa6aa8c7e6221ca3618c72261db3d9a33c3931cd2a917620c8b638cd24c833b51e1da26878266531ac6d00629a0d0e3ba4cc730c5367254a328f6798c1124ec54cfb0a5a9884ea1cc3126690ec770cf3fd0e97c4531928932ec69275311ac7725e8ba1b1189888c4d051dd4eb7)
(k 8 18 0x29c6923c7522482a26bb30c7f90d416124163659827e3629a1d86a922ca305dd463239aba4155d548c727ccf2ccc38489f0c8fa9d05058696cd59e13abb2cc8b11d8e4795231239b3d36cd19e5388290576459461414650389a0a9b126bb2ccb712cc354826eb2714dd1328c3b0ce5ba1e7faec4da4c1b52d4d89b548434b4674787f4ab3d9a6516d9e96d3a9da2232d2221364a93a3a96525622299eb35810ed27452690c75d9daa509a2492d545153b48252db45d83fd77152a48234c9722176a527426a26cd267096050d2c89b31c265521ca4e31c8740d3623ca9294875b8ee107a58faec2a49b679134dd255b93e9d06992ab29da3e1d9fec24b4ed4549d2963279)))
(br 76
(k 8 13 0x6697ac0aa48d0bb22606268ee59a5b3511f66a5f231124ebfc6385d98e67a1c8fc4d055a84d4758fb1c956684d5490d50c8d18723044aa2cd8fcd4ff28833e5ec0a26b576cc423e9d2266a82a1ab8831d9a3ed0431c3cc7cbdb0d343cc942f4cd3c952b4a4b718a8a6c550d4155549535849099690d23f611554359b35464539172ed1f63c8c334ab6792e59a4c5da06eda886d1d4416a2a90bb35a745463eccb345459a84a0b2d2f66271)
(br 84
(br 136
(k 8 14 0x5b2cc6799a792541155a9a49d3685b93e9d2ec9eb3cf36107547ccf3c92a3693d4d59b1910e16abeaa3615753555612890aa9f9164a96a1691a18e76a0d1324a69604419164eb36c227a868eacd8c9120cf57c67cd67e879338d9164ed7422e7b3998944538fe5991321c7f6385b1acc34f9150f4449165522b090b78a852cd3c8cd4d415cf46396675425153288927492ccc498cf14e66b729c3cacc334876394e834b9c43993e5388bd74cd426261762d94e9b22c9d224e243515131426869aa332519e4e97659a3e2325ab3d8f1314b26b2f33d6f5b1136397a5d9135ba9e6631)
(k 8 14 0xda53c96725eabb6d0b731e0610f15555358fb34618cd1a55113a2acf42bb136399f258f8599771f33cee46c5522d7a21eb2a12cf0bb36912874149e866cd61e929fe8b84d84c7c33d1f848ab3b02aa346da8925aeaf4820269ac7346954651746913a27a348ad334963e2257a3b944633113e14f331b52606921d45094a9162cc4e8fe43b1c5e8bd61a7d0622a454cf6692584c0c8aa1266c7cbd3c8678873356b1e63e1ecee81b1c6796621c6981add2e71))
(k 8 14 0x1152dd3a1f8ee5e9f4439465392e5bb346688d1275453526ad4cd8f8b50ff5d987274244badc5ba352619e23a6a6394e5bad4d25e8bec7d050d241cb4490d24149a8994e5bad47723e3b96ecd2f4a3310439542ed8ea5177153ca625048aaaa86a5a929e46d22c89a5ac78488290596cc51528282c24794e84e8932cd2e5bd444e926166932dd2e4910e31cb74b455529e59a712b25288b15b439472d1e496a6b512a2869135b9559ace56a4f496aa3811e53a57c226bcd566a16b5592adecf4cd515851f849414d45647d3c94f3d1fe8fc962b11))))))
(br 132
(br 88
(k 8 18 0x3dd47544934aa232b1e47facc8e88ee057156cf71ee9b9feadd753944e5a4d53f544d32dc8ebde2234e3ec711d28e7fc458e43cc649a3e59aec46e229192d44d1b2ba44e6b1163a3e2228fb1e56cf05bcce5e13f9db1c96a54d22dd3f4988acae3e0a8a9aa0b1e3a8aa5a83c7d3f414b781c6425519958b39a83fc7fc8cab4fe766925a958f7ae8f744c639a9a682c4488c7d8e20a2e2a3cb52e8a94f2b0ff96d7488cd56e12d91a0a88b1c1e8cb3567cc40f2b72accf24e7620e63d1e062067f4fd2d27c9ba5acf2ec81a5ab724e4631d3356d4714e40b3c69a4dff0d11d69a464d9150756793e53a6c33c9547d074b897638c71f4892553ed39886d181458eb2d5754d4d6dabd)
(br 72
(br 78
(k 5 8 0x9a85dcbd6e9ba3e1868f83c0c1990e3592a4553144d05254d21a4f2c7)
(br 138
(k 6 11 0x67a9f375ed4d6f26e549165ecac33e0a8f94689c0c2ee6a829353fd8e414a35ea27311ee3dd1f88a760a1a1eb2bd7fc941763598e8728dff0d)
(k 8 16 0x20a2730588b2296844d6f414452db0a76cf19e44d6eadaed1f19e8f90547d8f254344b97a267111dd1f33aa94b49691abd435ee2f46347c7f194a74a8a751de431d2b4349fa1a932f5ee26c55a3ec74ac2ae4a5b98e41c0c418f2bd67882a473f4ac954348f5391d47d112f54d2a55d2065e854cfc67c0e0a0a56b20b4d4683dd7ac68f46d154f21a56b2511d4155247e07551ee9fad2aa8bd4ee0b3117a5392691c347221aa723cb71eecf206bb31d0501fb1caaadcbb3889520905b0c44879ee0da9fc15699282349967cbca34192abd30d4489a0a16e3fa06951dcbd1265eaa48897a54d6c63a068297b515d847b1c4396e2e8972d526a943454a7e86af5ee27e9dcbc7f1117b855c4626c704bcc693699055496e34af441ab68992f5464b036786392e49531554595aa82a91e4d34b63e89)))
(br 84
(br 136
(k 8 18 0x25f3f40c2d656a18f2a28a3a08794ec748fa46519fe7bc542c2230f48b10e8a9a6599765b8f6319c47ba2b913cafa0871093455204acb127512f44b06bf99e8ed45155a843946b0a3e7bc55510552d96643a251a2daa9d460b2505b64a9a913c5d1ca5c3c36d6c10f9aa574ba3c759e83851d775c53b9f9074ee6b2509d87a471d4e5ee4949dcfca0cae3f55105a2a56ae857e3e516667ba343884a40ad45567e95c1512504b5414a33de2a0f481106a9c153b31)
(br 64
(k 7 14 0xa310eb71ee8e9fe8ab0cb307729d6a598a34fd0f33c5b4bd86998a894e418ee33cb6b51e50e10ef7246cf26315274d33b18e43cff1868d538cf4396ebd097a1d231dd9e9b93763a0f03226439fe23c3d0bb5750e7b9c51529e5624b2f48cc781a7f1f)
(k 8 14 0x2c28abdca324a2652a5191f115ef1d05b9e48d92afa8ccbc466069d86d5ec1451a2647d334d65e1765b274b33992f29c8ac14a361d042259e08d20cd50d5b93f21cb74ad156196652cf727e95a2b051ef2f9d8b3115618aa5996f3b3b9131feb598e89a4a9fa570528c1124167cbd7a25e7fcad154953f8fcc41959e438438aa82a5ca71dd6e5987f1866396e919a63db3c435866998ef719e20a43d44ea3dd2a2cd3a414638a9a4415ee5045b4bd054d56e59a4e765f48e87929ec22c28edfd6da0aba2e644ab2a0c76aa98a2b2b4fe3e28ecf41c4959f05255131414768a92cbe0671)))
(k 8 13 0x17b2f126891d44398e679ee4fad5154143fa744d65e9b94e47d2f89a0a2ecc7296979ee82a25152766233c9191669a969518e5d97a44ac28ebdc24d3f5ea064c4899acbc5e92681c16a2612062544abfc9740d056396621c7fa0ac70f74f98e829669d618c7254b36988731c24cc281a5576710b32ed6a458f74646b4153a33c398fa7747c932f5a623ec734c8f3191f186439e4fe31cb319e459a6599e53681))))
(br 136
(br 88
(k 8 18 0x19e5dc643dc6397755b4a7241c52b3e333511e59a2e5289f20d8e459468118e528e2ad96e89916519770d2f416ec769aa220cd325a811b482c355b2541956e438661954e2d92a679565d966720fe369165b97b2d0db050d3348a51218e7f26cd32d22dc2ca2c7d1a45b9cc4cf291034cb7bfcb51d868b29eada25b0dad94e2573526b2d4149a966d29889aa0d1310d2ccc78987f56d4e590a1869354189a539a67210799a3f354f445ea23fccfadb223fccf9c852a2d4f0d8cb3426c7f17abfa9e713c94e14eb3adab0b1c794aeb24c4a756d359cc5419b354152d639664f8c7546aa4d53115b67c748285b98f1d408d21a52b512d241b36329d)
(br 84
(br 89
(k 7 14 0x10dfe44adc13b4387ec704ad451963b0c4b449271f26a4c53d8b89325c87419975ad0510e793886998e99bfc8ba570f0d38bc7e4b15045a1c9512d6e6182791e8763bb412583ab69990636a1d1704d439e47f7f93a2758ebb)
(br 93
(k 8 16 0xff10e8f086a1c1550f2f28c5d928e221d4e82d4405d1a4c34398f071b64a21ce2898a98737fa1d4f3f18628cc31789aa1b1d4155fc0bdc1c50e5e96e26ca3274710714397a3a8b68a2f4b897b2516f131c4958e838876269128723caa464479475b0eb13254d2790b697a863fd0f4bd031fe7baf663e0c6609fa2e2f7ba1cbd31cff10e828e24a8f2691fd861ee871fd2610eff1d50f1dc7f31a0c07f349ad6e6190623caca721090fc092226a1ea1e51a2cfc18e53c64632a8a09443da291f31cd22673db0923510c318e0eafa26792ba9cbdd0e29cc74e4618d2790b724e66319545ba0e3190cb68d)
(br 97
(k 8 16 0x263354653b47d0309f4ed7f7ba3e879fe3dd6e4c569b69c410e5ecbe6a91a1a17b35878a0b1e8a81c9418d6e4990e9513e12a4d554ca5e90ea70931ee8d1ee892754e0ab0f2363d87f1f274388d235bdc8fb1d0e3b4f709d439ee82c6c3f22e5651d7b9db2f11b4bd0e9ddad3e8327e27a1a22f3d3b47b89e69c7d1513b9aa3e5ea570f13aff538a9a06958c70f3fd6e13d455fea7638551e52f3dd0508e3993d3b67e7b89e874fc1c4889d388cd2d54129ec247d2f29da5ce892b3469604f7c89415454f6a423c28669e57d416da05e7f8c71598895262f78694556cb6c7cf718e95c543dd0f92ada8aa3f51ac822523555b531456726d)
(br 91
(k 8 17 0x713c91a6b2268f1da679dc47a9c9f087c088731a36334f20912a94769b3c4ceca4fa7487a2eed2468bbdc8390f3fd9e769ee3b0792a844a1cd33dd222919e3b9c64a079348eecf224ed3dc914a886a364d5eecf27c8f0db178984fc4c8f539ec0cd9a93465434bd7ba2a4bc431fd3529c9193a43bdcff8e887275352f443a1a5ebdc539a64ebfe661ee069549121c4392a6693b031da6364e0e8b19a9792a33c66c3cff3dc698f726aab9317a2f66b1b3895b4344347121a845a8d71b1fe8b142f70ff358a69743895a84cd0d6d3125998cd8ca264acd53a93)
(br 99
(k 8 15 0x3f93a7b09e870fe438ee21d6b16b1ecfe6534e4a514d31943fccc8da3f1d8992acf13a9ca2a5abfc45cf64383892a1fa2420cf69d7f83c9ec23e3f3dccc4d474951a4818e6872f59e970afa6d9e434998868fdee8fa0e41e2f2520cf61ed1a44d6b57c8310689c7c8f99eb5a26f754c768837bc5d0e8f0e6478b611e6790d171cc9720cf65e91a0cd4167e7b0f6831cdfea706b1fc7312c41a1ce21e8f71ac699ee730621edee87276621da6798c9d16c4d1c4224ed41a0639a1c1c4877699e7929c5758d1ebdc50e8ab4a67132a91f284f740cbd27a818ed7bc944d05ee3dee4e8b6a7246a3aa6a1c4e3a9f)
(k 7 15 0x1ee44a7c0831d58d134aaf74f8d64492622e87a7d4eb527413344d363ca847343912488438eea11b4471945b499254b94e2041cd0e82a24910f22594218c3c9cd0e40a7c978539ce367ba5c08f2a86a40c343d0d26d43a4d6acf14e25c75204d308ec94a746d0e89a4d9ecd))))))
(k 8 15 0x2dc5a87166a2ac720466acc4cc4da5a83475134082dd029d22ef7929da0cd5b50292b1cb3ac866956c72d24badc96b3ced868cf45467a457a790558a93a5a8c7184970b4bc88ad323416663b4c8d998a8a74b58e8ec8a93a5a9364a0c75a93a1e62a27502d32350616e69cb4678c72056eb5276268916e59a3a40e6616b133344d91a815b50614b67c0eb62455b1546130ccf334b586ce49789fb1d1727c52c4340c795a8fe40d6945d3a81679454763e204597684f56a66b3e1b19)))
(k 8 19 0x5456a81165150c727c9ca059e4ad038ac1482a7a8199a4f672968669464c539adbfe2a083adad47928ddb0d2a2ba869b3421d9b3f67a7233e668a93b4ccbb33c8abfd651ff2349838b3c83456065fc6113148dff1550899a633f5450d1a65996e9fb1a811c44753344d654959e8aa840d2c72de668acec5ba46598b75da9e4f99e2ee8bb3e7e8ac0e0a8f88e89344c4d2a984ac93f1548e98eac9598aceea2712048a9230c34194e1892b3ba88a20954567751389a44f483595255b44ec76a28aa84474819c9431f76aa449d3f33c6948e06509264ad038aa724ed9a11748ea23084fcff9da36c70fc8b16c9318f034b50607134b1c9353b3431c38dfd5b29c937fc549586834a54835c4868aa5dc54792851f4e5dab1))))))
(br 89
(br 99
(br 93
(k 7 15 0x26c2149525876219061fa992d4ce47d368f0fc7f0a93241d5627ccb47ca623a99a928a986c44afc0d1e12f114b4b5c0c332988ca635f11c9d1fcce6f0de5707e15d449023ea94973f8cd2c620eaf194944e92f3d8f98c21c6697c31a664f13347d0e2953f668feae24f6b298888b693dac1a52a539363312e4460a3c59a6312e0eff)
(br 100
(k 8 19 0x8ca1ce2a52148d1fe3e565474cd3f57f47c7343a8410afd2a4a8b348b5091f050c25a8daa591e284ff66a263c4284ab13531296233d04abc50f5d334788ce2a8f260a4f1d10ac310e66c55191368c9fe9d98627a7d55942f922a4f4990fe42a26a18b91355bf63e891fa7f9138c9111279c8c188a328522281c241ff472067af14a8328ba7e90e8f1314e63a2ea3209a52a3a1eabb114167a95548214de28f112f8a98fa555607166c1449154668bb1518411643a3f3d8b96e55bf542b11194a8ab494cd2a46916cb119a3c4da34a3254a563e1129b2a499266a49168da524e5752a63295428a922447eb2993b9294957530606ed)
(br 65
(k 8 19 0x98c5c5551cbeab05f4562e0fabe8730c8f93c56e3e47d629f8632c666ff23ea71a6a78ded18873349d2671d1f2ed1fcc623f631fc5718c6622276c7d7f4fd330a109e8951e3e4667ec9d7d1d5589eaff1f5c4a747455c8763d5b4ad4757e3e53d8c84cdc4de3fa32ef3f6189e93da394f11272a7b04445624ea2b053e62f1b07692b1f13aa397c445423c9fd56414952ae60aacde1bced17d024dd171e5861da37a648fa850e67050ac4fe1e53f2a40d2b1389a63a8fe46d551d18dfe29682c5d294cc4a4ff8bc752b3783b63e8abfc5493c6f1e24fe0aa76182bf3b988f28da0a4762e7f4fc6f55c1c58a0a1f4fe19b1f132692158610cc340cde26454ac4c31d50e8f)
(br 142
(k 8 15 0x29c574448496289a4e3c5098198613a44ade7621483a4f193c4589e303446be7f25a0cab122eed4cd6e45d3357ca7378996190e8f0b1788a58c84d8e68bd5c9dc1c53558771fc8f2658611e892c6479e43362f2d4250f1f04ac7cb129de22ae9ec5d0749d2b8ca2a162c1a568fa1c9998e228291584bfc28582328fa4a5fa8a8a923e1a76846d3358a2a2a54eff2ac8f15695a761e49543c7e2210e55c7c0c5054a90f25436127512b41c4aab733588ee464c176a2a5389512a408fa31ac4bd8fa9d139aba0e39a9c2853a619da7713b58a1e3e2ae3f5ac93c1cde2c4434cca70a7609e2c31871f16e61a3e8bdfd1e4b0f140c3b6530714e76a6719446be232893b48f25499424275423ca1260aac24a871e4952ad1329de260c5e3e67)
(br 149
(k 7 16 0x5b53d7c8f0cd478a7378ee3c89fa9e0ac323e2ba76618399364d44a1c29c4b21d5229936938439871f8cbfc21dfeaf888d3e8e2badc8b9fa0e253ac4ed0a7275523ca54811fe8b8825b93634a252509b7f96ea1889864c8ff4ec47adcc316efd3b5824147fa0a61cc48ac94348ee81c3612750a7af91ebf82bbc48f8de9fa247543882a9d476196e67)
(k 8 19 0x52881505424a9328c9827cc5d470439fd1f509028296a668524fe668c2a188a3284837a1d331511109e95078c7e2eb530d1213fa5a1cab5653260bb4415324a88e14a559fc4662efd378ae6993761a9c1bc9b1dc1da5892b1788a1287b596b2a4962da2dc5ea6304438eea926d56425860a99e93d50c44c14950d223093e40de43dada655aa717212c38d93d4cd0d45c89be5090be449a6c78aeaf89e7f88744df2112a958913848aeae4cd3f54d1311743896531fe4dc6d3b1f89934c8730cce4a4ed11ba7913114240feb194c9d6e1134356a3cbe4cd19a94aa4952644ac24c111144d427f2222a484c0c5b1a52a4347e8a3310a24133469448993e8852243d1e542b1082a299a3e91227b0542477224cd618671fd2746d5627a45c6dfea71125493260bb67275))))))
(br 91
(br 118
(br 127
(k 7 12 0x2a42a5431b41c45c5c4ed524b49d57d4229d623e4a160855d3b9ac6515495e30f09e92e98d4e2e97931608934b517285e31d12a5187f58a7c2736b65c8aa36a15548f8c9d40c19cd25333e51522b194288ca548ca4aa34ae761a6850eea930542c9)
(br 135
(k 7 16 0x26a222a994a3a11b44a22a93e5e225592445513342263af1588fa2a5294ad11608c1252f10a981c75422c4c141e5b3d15250893438889428b9fc30e6a7ca4d2a22f7346c970beb63e4a919a54b0ca8a5a9ca7b1b53a27190c325e5ead8c1d2d194f42a52f2f8b92da98933265615264a5e939ac9423ab144d82276714553d28c955a5398c8c1252a124df30d)
(br 131
(k 6 11 0x12f43aa4cd304508226072f88a524b4a98cc742c6be28f113f54597cac23a668aaa953ea2428892852560a36c90b130c5b6092a2c52e9f)
(k 8 16 0x143494f5252c4818aba263a25a9519d319c8b14f8c6a4a9351e5630443cac9f7cc448ea7a40d35a38aa182aed1663131394cd529a9627c99298c648c9397ca529e888aae9351e571b1572fe6f9787e1dd0347a9e52cab9928f1928d95796acb2f53c2949d23c7d58a269fad89b28c1e8cc89aac33ade4b9133bd3c3792a899463b8ce9fa38a5304788ab194a1224b21ea2b1d232509d45245f1dd465493946d2a2247d254875095f4bca181b241dd12868b12851528c97274fa2c45b1429528c9d52a7cfe304952c4a11d406f789f288a245f338ea29298a7b1d50a575f2ae3f8ea8f0b12d9822593a89a7d4f1727694a069289787cd323a3a9928a9fc40d92aab0f5b2ca8188ab34b144e9e4e4a140d65afd1d2b0b0a249ccf4774ac8fa4a5a9da9e2f37))))
(br 138
(br 62
(k 6 15 0x10d22c448d20eb4729c229fc9f13f073fd0f5081e543499e8a392c4449d394fa5628c793353587c648ec2457ccd2bf2b8b8a1294a3274811494493a53c5d3e7f8958cd868c38cd7e1ef9)
(k 8 15 0x3ca74cd2f4a93249489db25fe1f2719390595a7212d3894ef92c61f190a587a72959074f8388a79cc65fe8b9f22691a5e8b1104ff4244d45cf954c3478a1206986a7ab14951926af13e61e0f989a949710a4ba2249ac4c326cbd4f8428d2b110a1fa8754c648ec24cd234bd3a85ea7d374e48697a8c93b0f0974ebc509338819362ba8c930878ed135193681926b164a2425af9494b124af11137cc644e9622a49d16c636992e4b10e34d4e519623c4a9464a3928be1e1a498a0e879fe92c447ea0f193a89d07ca768e49a734f139274f18ba3a7f15f8b9e33722621d1329da64b8a5cec551bd470f338429fcb11747744c7c8f92250a205faa324c2a9a6a964858a267f0319e4aa588b12fa5d3ea1))
(br 88
(br 148
(k 7 15 0x4de3a3ec144b53ef11923c87f225e24e92b1e4c97ea3a828e23ecf50910f4ee127e8ae9fb1147488c3e56a4a2f3125a3eaa225b1712f037e8a4c9d71224a6c3d1d789494cd2741e0b191032c89d4b4f19ea6225b053c692a1060abb3b938931bc952124aa5cd3276b2882a9878aea1e9caa4b6cb4288523ca07093f4ea24e96a147508523e4e79424a543d070da9b1f53f0d)
(k 8 17 0x20a81a9f190a899a9cc76330d4c4f15253512d88a1278a4e8ea6a12b3ac449f4261aff1057f94d3f5923053f070a2273054269250cbc20696c5e3245d039ca629a84293b1d10a8193a7d4ad411544b62f3182882ce493a6628555214793a8aba07395461e3053e7e8538cd27e9283c5e5b19869332bf2b46c1d50513e82d267246d9221e6aaa818d277b586572f12f4155fa4a76aaa1b4f066c9521a5a89ce4fe1927f4f9534ed5753a571712b9994e96c1c4b88660833486b095296c5eb64b5874d54f0f8891d41d3723a7ea3335525e33d12d45d2744c9cd26623e9425752d15d1b552a89823ea5a4ea55611398baaa89a5e25a369524e99b1787cc425a8ea1f394293aa188845e730f27caf92b46d5f8ba3b11868828a23aa2652a5b2f4c50f10f83c361223a96cf4a4a85e347))
(br 83
(br 153
(k 5 9 0x4b082c36333b111c190e938438fea18e88f424ea4fbfc4450d425fea393f07)
(k 8 19 0xc13e4a15fc3061a78c743061b3911d4354b5494b61d2746c98ced2a2ea262133b51c3c8689f7c9e2b98a5aa4951427ca8cc2c4e1e95d1c51d2d4ee1f370de4792ba3986438750eb6b0666751a27170fd425527893e60817952c121c7d5251982c1c788ea44460a1a889e31d149869f21fc5199c2b1fb4914982c762e23b4955e6f39af9272a65b959112a460a1a889e31d1fa75478c13f56f0852f53b4344b24c61609fa78c9c7f04150a88d7d82409e29d09360c1d134f8c12a4bd4d454a8c9c91d54a1c8c97a548e2cd015d7d3b41d392762545d1f6331d60846676438eb1d4a56554c344298234ccd2528cb04a92089d2a4a299a3048215d5ca3aa6439564fa3311182bdafbe493a5249a22a9a6e2229d10ea33366a27d7af18788791d1d622a90418793ef911b87a724fbc5ff3d))
(br 78
(k 7 14 0x12597c440828de228d96497425fe938cf2b0ff44c74789f24488124c794a8319e4fa9f1420f86e41497b045062e69a6e5ebc497c263a4bc498ae8bcacce2a441304a327a3494a28f03898695192af12570913da29e2f9878c129e1888e1a53154c44125823ca2217c7f54bf4304bd4a8fb093a884d05514c4bd11d45e3244d1251a0e4abc449c672f895104f161b04819f53f29)
(k 8 17 0x61c753249ec3c8ea1a2552f8790d44461154eb5108daea3a7ea1b0921e959f2445871b0ea4653e46d13a48278fe619429f2ac3c8fe678689f7c91b40c1d6ea2bb0e30cce3fc44496070510592c248c8faf9979134250d9b88e93f3d1034b49e7ea4e8ca132f12f95c160e2961072d8fe2d18c674a903605314b6270d2a695a4b1112af112a465e297be61ec104f1fcab3e84752a8693c5512a871c41f0fc6492a7f54a2c445393e4f15083f8be750ea38c3d5297))))))
(br 127
(br 83
(k 8 16 0xbb82a3a083439865daa466ac42ed52c1889da0a4c7e5a9517a61cf4831128894241b344f952b17893f4749f3044f56f5cd519faee3230cbd2c613070bb305329d86093120ccd1530e0a9e8f1294498b6c108343cf949982a9668a92e843e2e82c64f123e76b047f5884354920ce244aa505254991195891a10c7354a0a2c4b52a4692ab350e8f26667d6746562828468de59232a49d44148741ae64fcea9315c21cea41dad9a3c478a129892a8d093525e27cc9d7a29acd1d44193e95c7c8cc545e9da8a9e33d232143199e932849830561c6ca39112f40cd37d1ee71727a448ef375ec4667eaacad932e658e1e1b9559589a9fd2b8fa4f831989fc64f10e62faecbd0ca5ccc9c9c93cdd3f19850982a9019bed623430907193e4bd9d83493244a34aea3)
(br 79
(k 8 16 0x5bd3f4cc58a324a8fa6197a225a6971a6b7a7f6720a47d2e9da8e8716751c878f9dc465f3272223c5052662a768f91e249a23352c52726d7a4f50529e98a12b147c9d6982bd1c471dd173b5054cd8220b15304466228fac4ed182a16481e4e29d21c43bb56b1b1e284927465627694753da312631ccd3f0b188a3ec19275113252a2224d633513d68c859fa3e97c6460a2a64c9d760319e576619833f1e28d49c8c9fd3a042a1d769941511254a12c4bd4b85d9824994276cbc60993055ac1c0932baec7317649ad4852784e03749d6d6b4ec8acb49dab658c7e4e49cee30454e5abb47e2e10a93a2ea9aed0e49da68f0c12c6229aa4e18c3197cc934c31a249520cb5428c9274c13b899444f93047cc9cb12757aa3)
(br 75
(k 8 17 0x454ed414938934963288b34bd10d58a668a9dad30f93b5154158615319254814450d0f24e52b8c912b16688d424284d34493af95e9d4454933b4f19e8a8dc4ed535352665e8285a8faf143478a544ec447f0feb12844463e76962a90f99696a54942a28264e51b4ac8e4aa2b196682baba78a6ab13e48769884a763187e1f4aed35ea0c519da0f976ab6a3b34bd45526146cd3fc3c26f314957a2a72b24b1778895265f2112f112a712d47906f4492ab14d88692a49ac48d3f82234978a5539273254c4ed0f30d26417ab128e8e92c24a696a44932f99a8236aeaddac93063b1b2625a1da88aa32db5e0e9e55ea6adc5c51c3ca482fcb55765d4fa9ab683cbca9a5f2b8c8ab8a3cb51fb591295a5e9987122532f94164ebb)
(br 67
(br 93
(k 8 17 0x2c4c910a649da58a64649325e8b519278a946924cbd0218f3113e67a24e5e369daa9212aca64e3250549c55ba8a12212a93c449552b52c49ba989627a8e8db1127a27aa928ca588d14cd4b452946294a98fa5a7f268a31f2a4a64d24fc3796a26e43ada4e8f1a484c1c2664f83af693cbd2626d7a89117a888f4bea6839491c4830c2a4a655b2a4d227f5749d534ad2f41d261f2a4a4e5f0b55291a49936711f50b190fa27f2741d534ad2629454d64cd28df214783a4e122a4f91395494a58a247d8883d56d7b0d2a299a3e9f843425262e7112569ac7cbd24c319267f0738fa0ab997a1f83851e7e99a5b073345fab8a924c692152d07583c251e95)
(k 8 14 0x43ca12628cbb44289347d1b255520939fc6d422771586a0a041cf5a62a47f86896a373d0a5058cac43a9629ac56221425292a8910f2c9fc41a4c34d1d508fa20e32b1788a51123b5528ac647d1028890a950934e55252c35f2cd0f95a8da3f9253e59a3c852934690a922e227ca847cc64308da3c86d5a99a898a8518b33b12545676a926c9508d3f8ea850754647f5490a4ad9a0ff1921581515319f93f45a848dc7dda24ea123c212854a93650b4c3c512149669db1550a8c2331d4f4ed4aaa562c913609b849e2d30d350b356222a3aa224dad4b133512bd))
(br 59
(k 6 11 0xa914a82828c7c291d5464ca24259823a94995a1e930ea60a569d0549269cc94a50a93c4c938c64651f59a1fd46ed)
(br 139
(k 7 16 0x88b34ed03798a6ab10fc2c4cd414dec7837aa49b1f906bb16b37c7c20c6f1bc1c7f30c274866098c6497626abb56d151631f4eeae4753b20cbb3f93d5cd3b56e4e571524e855ea6b1aec9690aed0cd256c661ae6adc7e3214a7d1796343e561fd361701b2b815c8db5937571fe3e1396b4287e20e761836309cc6a3)
(k 8 15 0x13a588965130c9313b49a5b0506349a0a475334bc954ae923c5092c505968f1324d39d878ac4f9049b34c97c96278a3a82c5464962499194b60abb9391cb5ac699b06b99771f35f5ac8aa3a9acde3e30cb166c7e24e4b18cb61321faec2650593c74afa0d261e2cd3067649d330f993a6b1f12726d3231a4d3baba225712b20cc6259260ea935d8fe454132f19aa0b3343478993274ed2b0998febb3b52a2ecb5499364f05ddad3ba4a569fa4f2f2b89515cb149c9d0c61f9fc9787ebb13824d764ea2b05256b19933b5346f07)))))))
(br 83
(br 139
(br 97
(k 5 10 0x2368391f3d52c7ca2252a6a1d63e78a2acd142548fe8715305)
(br 85
(k 6 9 0x2269d2c4b523e76a8e49cfd465621f2476333d3f60ac11194284292a4599d075088c9d50f589f2cd)
(k 8 16 0x8e1f51afe8dc3c276a35fc42a3d1b87850a24b109687c663a0fe8f9f2a92c4eacd03e1cc851946920d1e0968f8f8febb00f9c4a32357f46e1e2ae3f8faf422289af888cfc5547d1e195464e8f93c51f4c820d5c8752820a9551524871195291af123a7ca1ea910f8ca223391aa1069a1f19444b2464eab1668a32248525420c85348ea398fa164831d51e1f4854a946b110f47d2d5884a942868cd4682a65823c44151d609e27cc9c0cc4b7c9e28d29286bf44292f535e9bc9f8a31cd3f8f82d6832ed827885edad633f17a6994a4c8388aabd28d07198bb4ac375f06728c660d85192e33e0da625c7cde5704392a4c97af110ef95d96a508a141519698a3a36951744791120483846159fd2a7305d3391e55044c456f5f4f99ec158208f4ed07464e62ab05629f)))
(br 135
(k 7 15 0x54d3d4d57b41c6749c336bea387523c1713151ca188a1a7cb34464a988a1b0708ebd43cec306bb2d4a1304b18382aa26c12ed1e05b0ec7f44d83538da7c0a9c453b47e333f4d50d1199fa6af13e59a5a886a3a7cc652760aac4451f4a53d27b478d81eaa48d838994787ca7a57e3e8ac6451df3274d4286be499199da22a96688490d3c5114260e47d4754c938daa48f1fd0ec3)
(k 8 16 0x57d199f8fecd082ca4ed4658278884a23470de82a7aa3cae7e1fac12651ec306f60d330669fe67474191b21a7f0fdafa3e3aab0b127686962fd2228ec65824396a305769f04f10c67619565e854a6aafd1ca3a772b9f84a96254b051e232c14fa4c6693e5a9113f4f944d820ab335e2769f3350fe60962293114550955d44d32a40cf1166982bda4e8e1116096a934d4bd4acf90fd155825aa7c44519668aa870734d4f96690e0e70719d3e7f34e7617d7727c8f08f46d357e9f35f18247952449fc2931d7ea2a9a8afc65f2142ab888fecd04f17c546335f548fe8761c7c8ea6a7ca722567ec64a30932329f6099a95c1e762567ec65151498c882b053e95c1cf161824d8321e2615a7661be51d28e8f27)))
(br 131
(br 79
(k 8 19 0xf147c893ca0a4ab0c3c92a6187ea332f4443f079465114265e1e46d0f29390a9b19d2a127448f24193c8582ca5262129320a84954ea284950f215d2b1f3f8e6225110e3054944ace65ea553a0f28923c7f0831952a429038c9cc5558850a6d51136b14356d495dac1142648649e5059284f11d0619250c650d7685d425113c47d4ead4589fa2e8ea468a12a8fa9389ebc5869704b50a7f40d3f58ace8293f57d1d29e4fe4b6312a86a4b932327892aafe0e9658d5f47d9395864a2252612213514d64b6b212938849fa76d252da5a2e5ee0c52d672f7069fcac20a95296b0c6692213499288c91a97416ce326ba9fccc25d2a212769836b92c0e5e1e29521c60e4a86a347307915cc92c503498e60193f19a6c9492b58992324f129725526e621b494966627a5781cd4588f12752abf89b22535a4d7e8ebb)
(br 71
(k 8 16 0x1e424d0e47e2e08687558f28908943bb453cb54991d212953f5624752576aa44088107d2bced62494714360a13d2b4352a2de3fac4ed24b1f8b80fe42e0d374bcfa4d91d2aac48ec1556c123211538aa4a52559247d2f54e5624a64919225522c5364a88893e5f1f13f1e59295ccd0e12ac92a44650d4750f4dcca32472b11928ec5556cd34c95849d13151e2edb784453a279123cb04998f9051113ca54ed454852942558278a7526c303bd251147d3f40ed62069950496424c1cc489075a4a7f1906096a7d224711753693c950f4988689932a2b6b1924c92e2ebb)
(k 7 14 0x94ac52f444f11e286aaafd0ea8d26c78c9c5490f4bc8ea2287c7c578c93221c8fa4c9d255158484990f0f78b0c7f03aa748b54962088c7c55dbe9292c750f8c8c31bcab45de2cd11d378fe4190ed30fe0894398c88a12526324aac65e129106388fcc6b12662ebb)))
(br 79
(br 139
(br 93
(k 8 15 0x58e4a4aa8c2d87619257198331bc7751806060994aa3e8ecbd0e25b3385b47e0c7314f47afe979fa10e8f15b93a9f7f24e3b65a60aca81cbcbdc192c3f9364b9022156360d0316c38936bd0cd2a222c93c5034383b13439a54889f492c64136068890a8924a77518952c449c966526a9291a0fa4f15479512f5353f43387c9632d25cb64b5653b97b8305b4a8f992c0e5f6b105b194b07da4c7c7707d3ba232566c9509a47d059292b6351895454870e42c44d8f8eea3b5a5e4bc4743c589824bc4924e52be475a4a1460992789df066304d9fb7f64c4be5a6497b67338b78dc4b11d0f154854785ea22c12c4f11f91349549089a89fac13c4ef53)
(k 8 15 0x464954bcf2c32d4255f27ea22c11351f4f251a64789825187e9a6c11e52a0f2671faa309528de2a3a22c11f2bd25cc344c7c41452a622aa4aa344942618f95e8f93a96a3e4f14ec54518851e5150791b512a33c592254894b93a434c9233111faa39e2869131d11c8f97a888791fe3a9b1fa5560ac44c94286822a3ba249551c7c34e624aa3285285030ee42ad5924b93a47c789129fb4c6543486974b128d82ed))
(k 7 15 0x12721c9734c0ee7b1f127499195dace8e95b2549d305620f996a06888eebb324b5305da544d3466132f1a651d2f3b91f34d0e47d534bd6f1fc932f52f1b28e2ed290c934d0e138ce3bd1c6631849c763992f1f06e76a311114b25cbd76ada1a8c98669858a2b3b434c34bc81aee4e8f))
(k 7 13 0x1bd131f09e931127f037a26eea387511d2719c83498fe8715276a124ccbc47ced5490250a547ca3223288aa4950fea1768ada2b194356223651d1c28e6aaecec236bfb0eef2b8fb340b1266a625cbc8328d0e4b51125a8893b173188488956e323ea4b2f49aec499e25d899205113c51a12a9bbe433bc64ebd)))))))
(br 80
(br 103
(br 88
(br 120
(k 7 15 0x22ac74dc56e2253a2ad326cb704fdc51d8b89594e419649f6384ba0e0613a8322f5b29d024742765a9e9a4994ac644d94e254c72ac46529444894b94e8ab4c25c9d2f62e43a6c6392e7f11569d1d0625c6392e53b4c7f26d3e1744a9a42c9043f9f4eb49)
(k 8 14 0x7f26cb7052b4c2e97a3e9e62a06392eb213f4352b4c87add0a0f6d309d232dd6b0d05bce491a7d6a9589cb1d034ad9a8a91716d030ff102b79c92e8188bce50396ad487a526393e91c5495a2e8ea1ecd86c64136834b8568e97a08b4bd2b9c94ed31c469add0a5a4a1a5638a1e8e8ab1915b194414ac9ca97194f8812155b53b4c3dadd6a21a8ca5e8b1394b9190e2a74587f63a06832f445d1610719638fe5e9650f6683ca32830f2750b5a48958cc750f4e841c5d2b2f49c99a4fa3a4a51727e564ac8f53c632de0614d7b492922c8322f4b745cf29ccf62b11))
(br 120
(br 102
(k 6 14 0xb23f92b114651d45d567f9192467153b1c4d8958f6a74a8ab24c8d25606c114e3c8d287ad28e93298af48184c8f6591c481d2632b5)
(br 74
(k 7 14 0x22e8caac832224f61e8c829e9697b4cab14d238b87746487a664662e7b10f4753a8ca4e0651c6b2458eb74ac30a92328ba38aba468d314e81a2e63aa463526b72f891a9c833eb0443d174451d23a3ca4d6e0a3d3e5a98a3b176991abd)
(br 60
(k 7 12 0x2dca520c5296f4904eaa4e2529063b461a941de2a8ba5abd244b74e6934b1827c9523e56e40cab2a4b72f511a4cbc8ca3a26e8787a8725c35a7d86232b2a3ac71ed561c488a3a8cb1c674dd8227c75454d3152a88ce389ec1a75727cef4b12f435957a25e8a92987a32f92328eb1c91a1e97c0d6f3d)
(k 8 18 0x633a902d340c6392334d4e9bb044f87cc3c9f48d4ec3106458ce26e971dcc62a503c091150d1b4de52bd09327ca725cc7549038cad48e9f263adc30c9b8ba8e9b9252944664abda86b52f43b3b82d2f49b2152e45cf943d6e20ca92dc5a96f25524bd1da98a1e8c88d22cb592a7a252ad9da26a7aa98e9c41f2b730e4a4749a43d1140e7a9d2565ea7aa4cdcbb2f13a2449f26f1d23492898a2a5d2c8598e876a3a5d3a92223288923754481ec3eca18c6b4fb0d524594a2da4bcf99294e4e6920bb2b474e31907b4c4445513da32b2bb43a896459367a2533d464444872540cc78eaa56a23b370917fa8e8aa3229e1ef923a92a1e8cc0d6e21f1d4b45654714ea695c55454bc4896ab293e43c7b22d659b89f2d50622c9d53cf47f9371f652978530f52f516224ad4727c838fd257a87))))
(br 124
(br 91
(k 7 15 0x1da8512a428d2c10be34ad498a7434c63429974a4792c8de494a394f330c7a3c6d2b1a655cbcb193d5b693179c99c4162e2bb29898949ed4b45d2d4cd2b8aa2222a7d4b4959c92d28e9ba67132671512b34e93179e88bcb4a951c44e7a96a228d91b3998869a37390be9491e8aa27330d3a18e251d29c4d264a912a68a93d515151fda65395625251e629793a2452a389dc2f12234a9eea2442f29ebf0f)
(br 90
(k 7 13 0x4b5151293fd0e82a5e53cac20ca5d6d0e5392989a5f0f2328a8ff43d774656121f150ca56d1586a149f9fe8cd2d0e5cd19204870f6cb8c641a9e8ca7c8f8990f4649f27289a3d174de5ed310fa29335b64a4944fc4d05869daa9)
(k 8 16 0x44c23c831ac6926626d341441657190ca34a1e208234829f43cee28a9f8b869a264f6669b29c2f93344d0d4d91a35a7c9163aa445caa19d17b984458218e3bd8d529f454a195246ce50f8987719d5d9789f24e0a4aaac82a724e92a488c110a63a2a309824b93a46c7745d2ad3415195383583c9d50e3d98e4891b4f95610e82a9c86a5491ba8534e8ac2462ac083d5d50d9c90552c30774f9864e94e24441a364e8d686a5c98a5e869847913cae89fa5b049ea27156984ea9c93469690c45925e8aa44c14d898d155d455254344bca2a2a4125f339e84be2615a3682a2f4598889a228bd155d4556d92a7c4ce7a26e4a8a8ee20a440a694a2a95a1a87afc3d52bd)))
(br 140
(k 8 16 0x2a47d10345c7d9e8639533d668b2aa31740e5b39139619a666894ad4ab2de0654c3c66a661022c92a833353396cac4ae3e87943152b52de0697c746092e1a5524e4a8ad23fe72a927243ad45acb67a2d45451b548b581a1c9510f2dac84aca97f838cfe46b8a2f514cd3d4748ea2e45eb70f66c343361f15054d9549a2a069999a8a90d11533549a691720495bc90e6702ecf48bc356a5591a66a2a830ba868fa759c82aa8a46b0c18f394ad459fa2eb529a51672c14553e54d454c45455b9cbfd434ad2f4ce3b0513a22b2b27d528e84a9e5155289ea2aa986810ea266a5b2b19a4bc5cb0c356a5580df5195a2ea94b44ad1d4e91d54a556eed)
(br 136
(br 77
(k 8 17 0x7ba7d3fb1c352b13f170638e80fec62d91d4297c7700699a568ea1c3fd9b19ad67f3a8634085544d494750d4f922c70ee4598e8ba9463818c837b8fe9f1524292214d063fb1c77b18c74e8e2ab115476d2cc9154898227818d0ea88ee499c47b05d2d8930ba81434aa4b9d42982a8b675438ca608f6590ea8aa455220c54a5a8a982911f4659482d916a92449d13a9744af41a46510a754ad8e13a4b9d62e5e89d09e8a87a89af522b7)
(br 63
(k 6 12 0x4b61a40e2e292c7435a651d394950f1530d25526b710354a1a274a91bd8eab08ed255d4358e1d5524f88b27c93228ed4f4cdbc83baa4892d88eaa53ac1)
(br 91
(k 8 17 0xce6b18e12f4aeae5f43cc62985f9da1c87a1a770c799a2697a568f11744d5286a9c1ee86a9f134eece3b9fe8792d4cd4743e560893c90e4a97d971398ec4c898ec9492b6f2527724b0f23e061e50f29f13293038b9ec44e3a48897ca454e5c8f292791dc2ca0448d3a27982959589ed9c8997c2fab6388bd5704fb79dc8ea728f4950f8180b443166667baa50325d394b4c186a4c4e69251c8943ca4ce606474952149163a1aab)
(br 105
(k 8 15 0x8714c8f20411f3d31a1a9f0534394a2452b4786399463a2e5f20c204f24118e4bd0647cac54a523c9dd3e23cb5a0c1c496199ac8b27e878d645b068753847a1c4e50f0d27d7927526b5126478f786a2ecd14e10a8fad4970795ac5ca74f88729cf763866a733f3dcff868499129cd249f2450f25686c7552c30a4a3a7711ef7548a70a99ea5a9f1a4a5638bca7a9f236a78b852a2e9f27a8347445d9b2b86b044acf752f164fd0f0f8718d91d22433a3697cac1ed6b46cef3f43526638931748921d1b44c209223e8c743a2a4997c488ec45cc73ca0d3e19c9f31d1619a7b93b492926b1345310d3c89144a0d2ebd)
(k 8 19 0x10d21a690ee7914ebd0bd4894e348b21d4bd27ca741b1c9493a3dd4546e92524f28eb0c19a8ad1c9f63aac328f64482ee97cad03318bc89438ee8b90348d330a38de8fa5f1d2594d2e12c916684fc4c5e8868b53843cc491514cd07944e92cba0686c747b92e53ccc0eb5f5382f2247718b3a94c8fc6c8f43d0eb54983da9c99a4c49bdd176083c927490bd4f6622aa7c18c66cfcbd4a6929143c868f743c9f3fcc612e3ba574912f033cc75861164e9dc7145d565249125c2f8d69f0299650e4f94f1d077429121ee89a24958ea72335222253eab23d8ea9)))))
(k 8 17 0x16118f1346d1d11d56d6e419364596555ebea1ce4475535150463a7e54a568181d5524aa34b54b44d33673250ce51c3fc74a3c4d8e4b52925b1d9592d9f9510c39cc74838bcc47b9fe3367a4cc4f712b29648e9ff0f27c4f513b4d0482a1e9e8e234e65524c82a5131da48a3cc52546d2b334a38892269b4f54d998b7819738d82da25514f54d8793d27b571866f1d12b3b06f12d7334cb751cc3a88a720d492928ecde7b1723a8ba5a2a47f6692aff9c8c745d49272a71073705e96181abb33a38a1d1e72968a3ce62e17b474b61f131264b69e28671273379ea544f8ce1537f50d3ba390f27ed60ee612154a4e56ef71366394e15d2597aa8d1e3a7b8a731d3e2dccf0594c348b9492648b4f61a08aa4c5c7ba66a88f7ae8c62167b0d11a1e56f0310f97ab253a2cb48214be6193b1d2591a3dc42c5ca730c8d4faa652ed))))))
(br 105
(br 124
(k 8 19 0x97a56a3a6e87adc4ac88b256e8b92ea3899adcfe14564a8e5ac45fe87a7412749a7d397f8fe5b84957a5b992ff17a8c99261a2e9f1fc5bc3d0e5ac4eb1cc914b50dfe9ba4ea3a564fa1e96adc45d3e95a1ebd10f27d6e64926a59e8106875a97a3f992ff15f64a4e95a1eb75184fa1eb789c543f88aa8a96a62a3ad4c9305fe0fe64a7e2e45c8ca62c951c97cac24d172247f3c87f898931fd2a9f2264f92a4648225694cf49f256bf0f5b8435174893eb74bbb416c9344d3e2369f1468aaceb52dc2dd3e439fe2e27d170a314d4e52a4edd4519da52aaf5f20e7a25452cf547b395f5d48310d429d6b2c30acced1751d2943a26b502d8d64108295aa60ad7c939e87751a2616f16b78798ea7)
(br 134
(k 8 18 0x27c7baf507286c717b1704764e8b97d3e8792ab714d53e728790f27c7f24e8398666a4e3a4b4cd2d5fe09341c83224a75256b5121449cb74f61f2d3f6522dcb530d290b19cb1c5d61ea4c9d1b4ad078a84764f3b99893adc16c3d1709f4ae4e4752787856cef274edfeb5141879277fc55db192d6a4854676f79ca3208f0ee69538fe44adc06520d4ef744c794f84a906a761a940ee555b85e8ee7116d377b8d62957727d2a2dd615193613eb598663e6e5bbde969394834adc4f8f62256ef71eea58b84fd2430cb77ba1e1334fa4a89bdc38c9c8bb9a2e3dd275c575a4ca5da7fb040194894fadebe15b14ebeb79daae4783dcee7f3330dee4e44f6727f044b05ee58a324fdda0ce8db047b2dcfe9f4ae2e27f2b45c7f4760e45dff11)
(br 118
(k 7 16 0x9f09da0d4eafc3c4ce2293a3e64a26f710eff10f2548b27c8753a5e4bd0f23c1dd26a394e9f23287a556e4a5312c4957bcac4d94923a87c64b132478a7a64a324b94ea9226a587f3fcc943d2a7708898c7b2f8b153a7d6e21c9729d9a1022629fa481e692ae91481224a99ec44538d65b9ff195a829d471fc9b29692cc93dae95222499324a97b929324a92e852d25253ca7c53a2d8317)
(br 126
(k 8 16 0x4a52b2f4dc8b3dc2dd8258c1c589820b12d506594f93f272c941d0213e58ca52a11b5392f5bc45292548b33427c914a49d5bb245394a14e7bca52a45b0421cb727e22b5a489f1495b982950b129d3e83853b0d2f1f14e47e7264cf6331704f90e5bcf636b0a2a0fe4fadc14e419649594ac42547994b0453a26f18b84fc7cb70c3529175bca63245cc14667646662257472dd39083bdd135b913275834923e89c663a3dc7ba1d131135390e5896e591195262e1c54e29d865ba0622c714b948c70771ac757b8914492f2dd3b49888b731c9f78962bd)
(br 136
(br 94
(k 8 14 0x5455797a82f74ac998ff4ccf2b5c552908f9347d44926151979347d4563b4516294a2e5651241d334ac4cdee5b9ed994bcaea568aa5ea2aa317a48c72dc20cf29f4cc9699af72c6da2c49d225890be83ca43ba533f5254bad92f45e273d21e43d3f94a3e1223acfd1d1524b8fa48d248ea8e4fc774da1e9311d979ac194a95a4ea30a1f177b82d28b0f4ac9f0c2608964125e7ba5a60a44a29228f91ac49f51223b2f0cd99bfc4a52f1f43d3b2513e224cd514718f844a1e8728ccd8a91f21d2f2dc44bfd0f4e96331)
(br 99
(k 7 15 0x12d23423a5d9e84fcc5ee3dc713f8f76094a0f72fa745d13562276336d23a4e67a8c89ebdd1d11e7fa755221c9f58a0c47e2e5bc4c8f91e2d6a1bdd134fa9c4556e1eec344d4e5a89da3c7527c6b3fd1f2246512ca754c94304aa459393054a44c874e68a23e9d8fef71ee7fa36a8a2ab113ea78e834b25254ac5ba3e47d86f70d248a2440ad53b49)
(k 8 14 0x2dc14e8acf52587a8e23c9f8f90747e5e16c8708761cf421e876191e9d0495ee9da1d1f61b344fb2453a0e5149a29d9ab59faa414e4da1d6a21d924b98214e5b96b710b12d4bb5d272b8922789f48d28a0fab5122c930cc11828a9667a064cf67285244b5aed253e22a7ba1c5b324c113e5b9827b912468ba64cf45b9fe21cb78799229d829d0872354e609fe4bb355225c9f11b28e7ea712ea52264f54b4b5318a92d7badc4e8fa87ac41f67a43d3a96ad44bb350317)))
(k 6 14 0xce8d8f54e23a9c9fd2f27d155b92f6199a58c5c4f89f8b986669632b13d5494a89a3e6088ebfd2945c631178eadc9f5883d2a4b130d4ec722a8ea5612b8ad252947562122ff2dd3abd))))))
(br 99
(br 123
(br 100
(k 7 13 0x1767a9887f2ac61668ab57d3aa92c4b7106b6a264a8a982a3a0de2453ea930c8b16d4fc9544d52ab2de7a27ab4aa545546c205f4e8fe3591e4faa4b10c38ad0cb7a4c442c841226adce529549023348523e379dc5313e419564e8eaa92de92fd)
(br 88
(k 4 7 0x33427e225588344e1afd13b4f91191d0cb7)
(br 136
(k 8 15 0xab2f492a3e129259491ea916eb55d41e83242b04998a1cfe4b6908a38846912c1454792a4b73f8b72a4fd28699a6ed25753d8d86b29c8fc1c4118211863358fe9b01d4890cb043d1fd521fcc345d4e8323e538de3387eb7aaec69f1565b9360999bca6ab26cea0aba79bd3f04b69f1b559fcb541848cb71ad36332ac4ce86339cc91a868db0c4353d8da0d3f4716e26c3f3f44dadc54c1d3e14e2fd7cafdfd072dcfe21cb7479594ed7924689986a0d263f1d1537eabe9fa2e2549b5b853915910a9538bc5b96c4aa264594a5ba1e7a574afa622ac87528ab21e2e576e245cf567b68c30ab0be8e9d8b6a52838b8fd6188b630c65b96c4794a5babe87868ab0449fa2c8bc7f558ab5390226d6e0bd87630fe0fe9b1dc89549865ba1c5b96e9339)
(k 7 12 0x5bcc52b16d4f84da7d4a5b844cbe9fa39334ed379ca5641ca417a6f13e5d549365285b5bc74475234949d54932a291d27c95abea3c8cc324695ade5223aaf88aa921a2ea9c4dade730511b5463a8282a60e4d9129f04685e9f1d4e65bcaca99869bc745268e4aa0e52fd))))
(br 88
(k 8 20 0x9f29c29d3e7f90e7f0fd4553e3923a4398cc904ae93273f5e282a228ea620b31754cff526323fc0e8fa5e9faae9029f13275a89293fd052672b51e7e3f592550fd44412c6f47c642fa04aa23e5e8d69f3889f319e40c664c5c714ac5feb69fa66874790c465fe378a551c47c8d3b21c8cbfe3a119388889c68646527838a751dfa731178cc4c178ad8e30745cd6631fd3e524a4cf51d13d4663627d1f0523afd64a2cb709e89a3e44c6f43a7e4587f1cc378e6458ff1d12a4560a7eb2445a7cbe44c0562f2a916389cc3f90d4eab13e8aa8e7f8cd6487d334851923ca869d23af13f8ab2549f27643a4621e3e2d464ca5778b98cff22e7f87d4f992718c88727c3790e4fa0491cc49d9198bdc4648432cd744f90e9520e4faac2ad2327652bd2460fe3794c2b23d079491348d1788c35fa83)
(br 83
(k 8 18 0x3e5112bf1f51ca3894c1c61c9d47af92751c8bb7a7c4458644507171193e51161a2e6f08c9e3070ac9a1f8ce52a36ff02a52ba9a768ec1d6b27f5713e7fc8c09e9fc8d3e8f3989faac863fcab465074ad4713e7f95723418a9154fd5049ca3a95c642a469465399ec449ebe4549fa8c9f24ae464fd3988ca5870512320e7f2f4ff2ac07f25a7d8227d56712a4e607f60a7cd62ac434590d0b2fd4e5112ce82a7a1828da7ce3191223aaa48d61a545249fd0d565e98647d177e91a1fe7223ec311abd5491d3f483111419ff1f4544755733045dfb1f61cae32464bd3f51141c475571f45de2cd2869fa2e22291d1d1749e3e49c23c8f99ce6651068927e8b8ce8dc653e27e8ba0c5b1ac339ccdf13)
(br 78
(k 8 19 0x11b47d071f67b292ad130598a892a9291456530512b23a48d1d41d1b3f67a2f55db0a4b2908ecf52594d060a8fb0427a41957410e59295a4632464ccd414ae0a7f93d8f92b47cff8ac649894795922a591e3f896a442492e17afebd4ae2e2452b83864cfd474ac18d3645bfe668e9331fc8eaac2be6b9e821d52c94ac8f668959fb4982c5c3890692a9230ed6ff8a88eaa48902f9fe3aaa57b18d069719c771fc8f304b50665e9fe919829b26625477918535be26618feab8fc443089b0839ebfcc115238b0c439feb52de8e11e2fadea39529b22c20a8f5b906c330489aac60c7d92f9)
(k 8 18 0xa6874d8d63291b1b09ca5aa39923ed3d6f82838d25392a445b252d193196690eab29489abe43adc174b5294bd4389b7f93e6195f474f1544fd14588911a8af62731952a829392d3c4bd7c9fb4914b251e3379e91911d28b49438ca9ea4b11ac91713d8889cd1e3a91a62fd1f32789826d198bbc4bd2a4ff30d9a544a0ab6ff4a4c9465271f294c3445d3e9d8737f8bd19288d46be22e7ed252556d37324d73d1498e92241a3264861a6e92a1c3b20cce26e26adcb50ec832f65b4b2de3e48b48d2d93a3f133362a89)))))
(br 91
(br 94
(k 8 18 0x11341d114752f0f952e568ebfc06f4f69e910be2e8387740e5e5bd2f25f4f4ce5624a318e840e7a8ebc49ec45258788990744ea6bd9f32f40d5f4ac78c74164672f87141c7506b3aad47d4d8ee9f0774ad4f57e9688810cef3d7884be7af1435f30f49821e2282a067ca572f4748ea267cc3c9f09b489058ea1e9d44ca456d12149a3947174ae9e26d3e4994b26dfe1599ed6c83c961e2be1474793a449327cff1264ec3df220e8ba451d3fd0f13e1f33d87a4de31522e918eaa9a568389e9293ba56a30863d93a559471387851cacbe28d2b4cdfe059608aa4aa4d132d47d4fa9c26e369ea4a89a1e8b9270bc2b2a61a4cd5d4351751c31818cfd2fa0e93a9a2f2f1225e47149891454b54da7c22a82d1ca2cf50d94a769695397d3ca1a2e92c3e22f7)
(br 124
(br 153
(k 6 10 0xf6415269f40c2749529cf6325575f273232524e99255a732f27295b0f3704dc549d31a460c643a4f2b0c69127d26ff)
(br 118
(k 7 12 0x5147910d48993151036095221e97b054588853c3e5a4b515294418c9294f61b751459493d445414dd2986a3298d7c4f53e98861a7d5f53d614f4a3a3a5e2233d4561ef122e81a228a92a21442ad47f25d3e12a9d3059349)
(k 8 15 0x3c54d4de4e22e89ae727445394dcab87b047f9e23c51128e1e9d1e32d0a32a6be479190c3afc5d0544d3e9b8a32ac0fac19eb0d1b4b61e22f4f0f67f23d2f2e69ba072b25e4c41a4f7732569aa2a5b0f4e897a4497896cbc8da4f47a491978a7c516932b18227297cf4b2cc5e296c3d272914e57d4f4b67a928448ee9125cafa529d29c53e94afa8e9278813693224f20e3138da5a9f27427d865194749cac46525147494e88d49636c9939254ad2d15f81a5a6483fa8e53a44c9a49e3179b828d0a4d949a5ce44dd254ea96234feadb2445c893ca7dfe29693d149d50d2b2eaa793795a068ccf4535394a49727eeb0d4b61f15)))
(br 134
(k 8 19 0x7921ced0a79e88143ad45ac149512745cb58e85f254713c90f8daa48a88dd7d752561ea49159c810cea5ad45398ea8c28c95a6a729b84aa3c230bc6b1dc3b90e1e4dd058388ec65494e482a27371469384f4a315c3eca8ba5a47519a49274b496c160f2909f3fcf655ccd4e0fe478df292a5331151220a9f45c4982f8ce358fe934cd3e3196c0c34f8ff4b49c63216527106b24c431fe52a97b84f9ee2da6f695443c94689a9229693a4cc34f51314b87a4f4d4f88941ca38193754ca5dac105665295a3aa9a89825394f9686709394a0a3193630ca746c9bc7a269f05b41f1e952a44f87527cafa7683c75524a559969c40aea271d244fea93f4812d6a6bd91ea3a1dee0953a9225487157d1326d3ef723695bb5078b89328ca57fc44225462ca1e2047512679214974f92ab1)
(br 129
(br 140
(k 5 13 0x43c9712a4f82f8ee936185492b1d2e2c982ca41515063a95a749f2c60a7892e83ccd15)
(k 8 17 0x11d13e87a722c49d4a89ca54718ba0e25b0f50d1730d33ad88ea7296cbe27111755449d8e9fa968a32acaea8e769624ec4e5e9b88992b1d2263892a1dd3e2752f54ca4b18782561f294b60ef12c24452d5a541252476ea349fa88aa5da99aba11e87aa53a14b1f5264fca52ac11294e49f26ebe47894b0d3bad8a3a7aad821a3c7fa5ca6de1e23f56d089c3cf545888c11fe3a4762f29054a249f2562251e268b851e3a8bca59278bb47882da6d3e4aac65e1fb1316f649e29c95fa3c5e6e04b65f1d5658329454b109d4489d514afafe97c74f22d49d5892b1109151622f183857e5e9e844a746725e3c94628d52c176ca4b128ef14e64f4924e8291143d372a3072ba4a8b6c3de29d0915465e8bc74276a2a0c16524cc2245f4991e3c4ba4fab6c3095225e24fa5dda10e41e1e43d47114de2b25))
(br 139
(k 8 17 0x48c88ce5690fd9ca1f1909d41e8a9ca5a41de24b4f18ca3a29f4741d3912ba7d25197eca42759209d9ea0a64905251824893a32d26223263a51d394ad1d7ebdc525e242aa64f6264c51d54d138c992ed2c42fa4a7888ed7d4f24626164912764621c7f0fe2c87e9dac91fa76c45ee5f0693a8b264a6e2a9ac3c63a3a911489fe87a9d4613a6f43c1fd1306dda8a97c3f8bc851ee7692344cfe8f5587b13c2222f7ba1e870be971faa761aa41ec8635956538fe13a48a9a3390a64a8d137691318c7f94e879ec7f8f19b992a314ec3549dc1475f9cac2b49529282aa8a988fa751394287a58966928380ff497ea8cf72a4c36483ca5b390ff1d3263223b1578a04a4952609227e9e21122797d251ac7f31858a3248983234d8539627b8c63b9ee2620a548d6a714e35bdd869f)
(k 8 19 0x23405b2c8ce8885275498fab5026cb2c1096d669e13e0f491c526448127a49356a38a4d1e2f8928e319189e41625f23c3b1c4c661a14609268a9da888c153a4449986970f224b294e60a13a6b1829329d3313b073fe224a539444933b59213a4b94e429faed4ce32096649269d215629514e1e4e22d87ea9c934a9dc4b8f27ea3224cc325cc94fa041bd773263693a463dc9d4c51d11d7b9fe83a4e8db060a929453f4858a88db1e8a88ea6616a8b071a6932976849a7cc32369ccbc9ea4ac5c3c23d4eff88876d251b55d514e44edda23d6199c9c57ddb0f3fe32a9))))))
(br 123
(k 7 16 0x9f5ea2f494c423a9da7c38c3c87cdc87d8c87a942a54383a4f4794a2f0d21a1270d4fa2f05038a92b4a7c42aa61a7ebb426f0d5491b3910f419221fa86828914e50f438552453e2a543474fd08925c936653e668714897353dfa20e9f2249d29e87495e851dfa38cf453e7aa9097bdcc444d262e1533f50d6f45c296727ea5b1b53e1b111114c5050a39eac317549053f4304a930a3644c5d3ec9)
(br 83
(k 8 17 0x2530727a51c5c5484aa5a87a2f3d28e530d14666bb417b594356b949fe8bc144ee1a7fa3f391254a5da829512a52d0b8aa5838ea46fd11f76a46ac8ef29455059583fe1f3d0a9878ef2908ed4552ed86886842c8ca552cff9ca1f3d10252c7e2e3b48346c8ba2b051ac9e8959cd2a8fb053f1913a6694947d0d45c41a3a8793e2531f43c4ad7aff43457515490f4b443e7e27d078bcf487a1aed47e324b44fa573f11529656a9a3b0f2725ea2affa193d27c21c4b959064093e1532b5ec7d0d50dfb1117a1492e70f52d279491b88a3aa9152bd43a2e2568bad660886a93f54666bc4489431ed520c28c90ac12569d03ad7e1e48aa52a12946d1f49e7e8b92a21841cf53aa94389ea1a9123e753c4c151a0af9)
(k 8 15 0x86a5621992ed47c9345c4ea54464f14bd175aa0409d1d481a248387aa4fd49e8e24f2f06f17d1b549030f4984455293cad031525d64ef93f63e0be2e9703bc9ca93b52622a8ba32f91524ad3a8b92249c463e27af911b172547cc7d1eff13d1ac875486b21d1a465f225419d0f3591e1ac8f20ebe0e64b9dc8f9392b0702549e9392efd839f23bc7c7cbfd260f2828d6a9156911523f4f282a4e2a41c3f6228c9f31f56c5360e47a4c27a565a8a6964ce3b9ac0b6418ef4783a4e11983aa4ab8f8d6871fa8c86b24a8ca23075486b52a3f2f0d68fd2c48a544f4359c4f29783598e9a4abfdda9f)))))))
(br 134
(br 124
(br 99
(k 6 12 0xc145d334548d2ecbd182a91191069b4c8bb5296a03d6193f45d2755cf58526d220868324552cd12d4c96a27a3ba456d6089b4644d9c553051474fad688aae9b93f8b93f5588dd1d3f45d9f13)
(br 103
(k 7 13 0xce2c936cd27c9e8bbadc8da927126d9a0e469c0a150920ab5038cc4bd2dd615059a1cc614456a44e12890d31a4b71130544d6a9e9864a92e81060b346949a26af8c14f676c597a10ab53a90944cc12d53ea907126d9a8995644d8299)
(k 8 17 0x1225da3c5360a9ea269f091279164faca9597b5f1272a51957e7a25b3d949110bd444c3548875a86f304996685ae4ea8cf5114891352cfc888ee5e9876f17f3391e9f5d88ad7c43222c32bea344d6e1873d3b5153342a72baf93e96adc8aad5a71710e948d64fa2624d826694709c9a4854a517aa91533632a0cec277439e932948db2d2f58622f3d24e98d1ca34549ea86558ae9492951cb421cab36a4c8994654af56e0954f6864796e2547751cb451d534ae865196ebd5dc3c4b59aba8912949f2f4810839faa67a525da49d3528c9b5acb5a4b2d1364495260af45454795aa6ada7e99c457625a88c5d4d262bd102871265197a8d26676ad56eff)))
(br 96
(br 136
(br 74
(k 5 8 0x33d050b24899444922470b251083a44ff475862942d19d1d6396cbb)
(k 8 18 0x13685204a51865b08c9529c9db31428da52a7c1639899b3d4a45b428925299c2a3794c4b15a4ed4a45b34a4441d629e8195629b4ac6262ea3a7eaf8a3b3ec73d9c858902a522e7fa16321364996c474551a67a76a1419549646683dcb71ee936982f55ce48b9ff194297a5880e419146328532892194d24c4479064985b42832591a5521bc8308a528d26540934329063fa7e4d9a65a98e0cb395c492d544f2d5ee26cd31165927c45a45620f751e721a68c8ce6634e5b318294609f63a0c50d3e9fb0c19e2ed32d42f92269ac43f4a967aae7ba2eaf8cf69c4c41a8ec63dc28c9f98922650914f9bcbb47431d2267ad48a1ec41ac48b9fe5d30c1953ef70bb4f9169109f7b926489543dd431fe825aa331d126619a4b689186679762287ba525d9573f1638999acf3fcee2dca52d869b3d162dd7a7d))
(br 94
(k 8 17 0x2d5692a50a10b0510b130d4b14489a4ac74b0a92151828ba9eaeaa93896a349549f96a67a1e7d10a13685349fa2bea89164fb3cab2ecc4aa244e6e2148ab749c66a5abc9c494a822cbf51224e839066399e9b20efd4c82148b32912388c3b1a7c1463d328b244aec28ed2a8c3c82c7427d174fd8e87976835487fa25292c494c1d1da4cc47b99e28d132ecab5b8a4a4a65112948ca91d05915484492b292edfb09)
(br 150
(k 8 15 0x44c4fe7ad30b8cf4e32754549264cba56679a6b097151cc0a7f379ece443e7a51821495c4cf55130d9a5954b190d6586ba60ed641e8e2a649e8f0f33c588ca3b9a67a49d174fe9645c932dd4626ecf43ca389ca422ea3a7ef228e9f4fd3d9c8890d344a0d9e4f702b6810731678ee896684f6733f272cf349334c8bfa0e63a46530519e9fa124fd5145cfd638aaca54793c8c13f512d9625b8b76789b50ccf2de6633d1928d6aff)
(br 157
(k 8 18 0x5bdee4a64e83a7cc712720d8669cfc12a66922a354d435b90655c3cff0893fd9a6392a84b3c20aa9086ea5a932122895e5071225294b82d8499cc5810e244ad6525853da48b5a9729a089966894bdc87a663de2e93d8469a62999fe8ba4e89175699527f8b550d6f2b9c80cac35ba469f9ff752eb334e6320c35ba8f293fd2352c95466128520a415122a532aea925256a7e8c7146b520a4598e652a4585ee7f99ea6b0a771ee5bcae721535f1870f33c63816e4b44ac59eb518705948122b5448ca83ac4f7849a429a3b9f44d21427a256e02a8f64e2daceafa7c9ccfd3701c653192d48916c3c66a52cf6984fb4d0f41ccf4195693)
(k 8 17 0x2524caa5193f433506cf2dc988a30672da6e95949dad32ac93b0267a6622458ac7618e8d376849cd32dced8ba3b691622dd524cb0244cc4d35a59cc1422cd22dc7158902b5989272651b91882965335136923b5d2641568920c7d34c9b8ece68221eb710f69c5d238c898a328d947267394663acf1374159ed319e54932a6bb44ad9f23498cf48e13571ee4cd1b9c8549131d24eed9ea0e3fc8b99b079891d4e56341d333fe323dc5d6aac0c9d194f54b4fe521948312ac78d62376f49dee83a7c4c5198b94794a473f1094e46b898674a91966b3cff3b84f89f595832560f5546413d1e49d1351d074f90967c7494a829fa72ed19a9ea324aa4f233fd2749)))))
(br 136
(br 84
(br 56
(k 7 14 0xea419ecbb24466b0cbd2269f16a2329f09f4ae467b6397a4f5862273f5dc5cb72aa8e95516f1d448c73b8c35551d9e8893b53d255762ed36f715f9d8a9ac6a1b0c24586d32ee7e31cbb99c1c4cd2b45d55524ea02b9fd65174c53e2aa89c6e3acf2a267b025d94320ac333cbb9f8b54fc9720d16ff)
(k 8 18 0x31c61c1cfd4649b5a4cf2c4bb2f4cd08f378bc3d896358bd4d93f27cff6189f698b11175b6799425d066788645946234850c43220c8f22c85234b24d1868b9622d4cf7688bb0c9b44cb12ecfe8c946892544193e6184fa572344c21aec8db4cc38b827da64ace51b5b93f51c3690a6523a76a259e23a99d4447ad6b1a869e8bb4acfc8b7f8596953d0bb9f916953360e5b1176191e669625eabe3dc775b8b757c8cb360e2edfe2f4b73fd9e27292d6433c9fcbcc4839ee4fc742722d3f6622a9078ec649122e33d6e58bb45d9fd124c4691d45b9bd2a87))
(k 7 13 0x4f97ab52866688eb36321064fad51945dfa8b26c458628da5c05b32a1435254590d28c8b2cd3f8c08753494a8913e3aa55fa06941a26309d49f38b1c4f88c94345cfd9e04e6af191fb3ca366834a3294c5c8d90acf50d8e335ee83b4c3f90a488912c91b126d30ad3e6683599a27ce2b509cc5da65b4592ab7))
(br 132
(k 8 17 0x1525b8fe47aae30cbd34c7756e1f3b0776198e559373713b6998f2b51c5fcab31cbd7bcccbb1474dd5251ca9214bd58b3c6199e2aaa920f3551c48a942251ab72d4b114a28d6a43d62d312b58ac23bb3c7b962c79d841cb754d61879339fa45810b0a95ee89d0443d5326d6e6399eb19695911232aa4b15eca412abd5da6613ba3b07434ccbd2dd6227696ac59eff176545310f64fd7aa4a5a8c9feb144d8e5b820c7344d1e5bac59f23)
(k 8 16 0x23a5d9c43fcaa34a04474833d91a4f843ea27e9c46119e776187b27ccf1dad35a887b4c435b8cf2dd033b28299a2aa485d98687255053890522a7ea0a7140a14439a627ea5a4f3b3f51b1278ea5687adc87d5ce23fd074fd1b30832a05495aa4c0c6c22462a15b34c954f956c7112a0b222a4d395a7acf10f17c9f1fda6358f69190f51ade7605b4f91eb72ac4596e4db3c0fe912951245c9f83b1e5a03d939ee4a84593eb50db2d878f74b54741cbe47adcab49896a7c6f25683bf44faa4225524da2a969facf5e8832ad1d116aca1e48e7ecf2dc6790f49d6ed320e1fa8a8e28b0c4d363849da7391a65d10d1b5b830a2d9a8519ea9ac65196e31c595a6cf8b959296532d27646c9f23d2d116ff13f070be4a61e83b4d6e55a4e32b1)))))
(br 140
(br 124
(br 93
(k 7 14 0x6693652902c11a4b51d48d20a0e856992a43c53a5298222a54a15118989e4c8398da991dc47668a9234993350e710cd4b549215324e91f2155243d170529346d8f91f2dcee4299a6560a54255525c5452238d2953a36878cf5331471f468455867fa2f1f1178f90b4966843d65750c4f10f10c4a54ecf49a9fecd1295ae2e7fa8e5a89)
(k 8 15 0x9f9ea571724d3311b4a5138784c9042d4f899b348341656cf1fe8f91f54866a64a521ca30b23792e952b28aa04788ca47d1741aa6562949919a52885608cd4ca54428ba4e8ca13b9aa4e8fd5c45d07119eaa61e1524091e50d0e33ad73d094cb53d6093a954153ec31312049f9d90f27c7d8b8a9030a0c3dc3d12cd27c87c4d0567ad44799e3b5fe548a9cf52b257152ae2af35a995795a4c34d9eafa2ea9a5676c444acc12b90236cb61e09d2a6e22d90a82c9c89c3c45e7aff4fadc2a59a6094982a265c4445339fa4f134153ec7))
(br 84
(br 74
(k 7 13 0x69c5c88a2f0f10f788f5491167519e7fa1f2b2568492b7ea1e7685947622c311d1d6224453f0f6a2cd0f18ea1e23b1f334fd22e87ca533958fd43c5b4e4d39fb044ac9322cd35b888a1c71414fd67ac41ccf61cd1e2467fc7c16e3a4e8e3111a6852c927096849a71d9cb1c265865b8872dde2087114251abb)
(br 50
(k 7 14 0x16343d394d4948ea67bc57945d154148f92669834d6251c7d0743e224ad49829114151631d354ce131d0b733d175e60a19f3f24e262ec932d4b70bd2751bf447d3b4447b2dd468985dc15955845d44cb68d0d24f441c951d88a2a4ad394560acd)
(k 8 17 0x3b4cd0f6111bab0cbb439626688f2ee831f22c8ea0b2713976aa28f976ff09ec449ec14ed20acd0eaa36192b2270f5a96210ea9a1f1141461a74ed335a608727e0f112151f5dcfc2c59e13a178ba1dd3e876199a31e4f9170f3fd6e13d88a1d0944d77352927e976949e2768d32ecc38f8fd3b50a05d1b5412350e899fa4ba0b451399ecc623171178890a13e7b1b47320d6220cb166976c710960819b2b43ced1d45d0747d6a1fa4bc451f0ed88a3e3fd118e869a2f1147d1387835a3ed310c7b95ad4829e2c167843dda3793e41a1c8ea1e25e227eb343fe7a67a3a95c158621eb51446f27c829e25162287c5c43da63da66499872b5b830c6f2a9113b46d9fa12871572de2e87c4d76214379867fa0c8988f16276cfc58c1cff88839ac45d30cd38fa7c8ba264caed8e71)))
(br 99
(k 8 14 0x2a298c7d33415130ed6191f186b6cb4268b3714c82ba641c532ab25d2a9e8ff5a9023592789bc48e91f45c434f46b2469ea66679862471f444854f9944a4712d90a3b9bc564cf8f8ee23acf45de284b4d2a1394ae223b9bd3b0959ea664c9947182882cf53312522d1f174752755e26c10d38fa0e7f869a9a8fac689c5d67524a9847cf647cfc8fb048b91a6633da72b2c812a5b429ec4a9024591d0e2c122d0a0aa32a15111884ee2e7fd4c84a23432d9cc1ccab46e7e8bc4cd34f9071fc8f0ff849a657e371f0f6409332d0b5388c26099b110cf45c273e9123d93e5b09f11c8f4586d1f58269a1506b1)
(k 8 15 0x619a6872544b51f5d9a667a65130848b2cf5a8d35bac46999e5296a27e87a0c9da3ed324d271da99a46b73fd623fe0a23e87aecd319e5da6693a3e8484447761c7dfa2d90533da6c113a3fd1f5d8cf69bc40ed69c3d3322cff5ba3e678e64bac52b2b11306f40a8d7616e4ba559a698d36789d55844d7681334cf5a9860d340a4666a62950bb40916a344c4a99a16ccd21e4e99e5da55499e8619769596c444f50252d674f440b3cbb0cac34a8954f59a89bf44fd2a3f4cd888b79dc15820ca378b6953351311f4a923409a62559e61bc44a902ed4153211d9e8daa354ced44c41a1e36a5243c6d225295a840c3d6e0beb74f99ad30d37e93943cb503f44a2c9f254311c62220c592f2a68e28b254d234c4eda621aa6969068b2db3c4aaad6317))))
(br 74
(br 158
(k 8 18 0x22f2d18e54c14bd47411242b1dfa5e96e25c872dc16e754ec1430cde3a9440ea5b9c59a9c90a13507476aa829942c8ea63a34186879f9eebb54c444b65245c5daa4afa3689ca60aa8a9292832aaf37536724e63a30c6f6444da1f2d145052ec28a929d88b0443c915b8b769a923a98221cb75d8d324d3e304d341d0f1fe8fa0ebb95851cf64fc45073fc1c622cf0e283aad8e4b511222c15e569136328eb292c57af112321d3328dfe4f89b34c88a4498a5a919fe8baa21944d99e6f21d22cd2d63d9365da0448a9443e2249aa56e0cd98a0a915582de62a889a90e22cd204a9152a4a4a52a0ad319a0b74495d499687a82ad29d6188790f525274fece24a468fa672d0ee2dc94f123eab9271313b8ba27050bb2dc45824446b30d0512d21482669945b1511853a45d0f66a257af9)
(br 146
(k 8 18 0x8988996d3e7fbc450de21fe8fbc4694c9526525caea3a849e27c91b7685492278912839366f4e8328de9152adc4caac7ca1254a1ed314b1a7173e5e252b3c23b5d2754523413af79fa1e7f97341e3f09549025294976896a44a925ab487a82a75f223aa6a5a24903094cb0c09d3a9768eaa4811fe912ae12245da33cab34c4fc4d4b78b1c10ebb25a88add2b78863da48d54b343e5435d9a613a3ebc54d3351d1ef091e27c9772d1ee7f9f267cecee48c26edaa8a4e8e9a6c70a3a894769c5c4d8febd8b654be63e31d295b4a1a567c91220a89a891d335526f1529689a669962212daca3a21ed3849e288cac379a6f949b044c9020673793e5da6d271f2716099abd)
(br 170
(br 152
(k 8 19 0x89a2e558ee4293a6695267946499a62271727d6e08594a6d273f57af11175353fab91d5ea763295724cbd5146508b9fe5ee25594ccb5e21a678c755d4ed054fdfac11365b92616e61bf43de371d23441d0ebb54851164bb4e97a3f40ca897ea3a16e5b8f0cab2a5296d8c9d60c441ef5f51d5244576589fe2a694d2d053dc519feb72c446e52d395911415132acb19f85b13e3495648ac4ff1dc3f64694c1433a3647c4d8f0912d5d9a6678d34d48ba1e99adcab26423e2e87aed9a334bb548cd3c57af9)
(br 131
(k 5 10 0x4b62ea291f45e52f125a24451265593041a58eb18ec250516216ef7415862a52711)
(br 149
(k 6 13 0x28c8fbe4f78ba4676cb5293f44b6468d93aae9fb0914384c744991f4fe96ba9177e91f2dcff2ed46acc447ba66949f305)
(k 8 18 0x27523094a44897af13e41d4931bca969b047ea1299043aa4c12ae222a4fd849a6949da7c9174451b3e4cd3f5097891d2f49d82a246093218ef11225490f112f48e9da5eac4c144994335e27c9525e932424654e58230469244a915287888b72f5622dc24ebec7a66a38b14764e9f16278a221dcbd4749f8bb3c639a6968ee7f25a84a0a8ea224b8deffd4a6c0a378c5d3944e5aa69da7e8ed8892982a3a1532346d1d848b13049127c329223491758adc5e93254b1c63b4c32a267ba4e4baed3618e6999e2cb0484ac4a9244bb13e8ea1222e89cb5093f511608fd1c5322ed5219e63ac4f909475489948211d54c4419622c102dda651cb62e899fa4a4ed88bc43356e9495676a225d97af911b639f3094480d655adc7b46cc38bb3c424ed3e6468da773f27e8edbc45de32725a88a3a84bfcef73))))
(br 164
(br 131
(k 6 11 0x3f48fa4e7f9da252d38bbc5050bb3996e176a9619271125a069e3cb74d5eea3da47bcb63a4762309)
(br 149
(k 7 16 0x16f094a496be4ed444639870520a0714ccc491849520b738ac6a93e6222f4b758a5215196be4fd4a5116099461a665b8b7519360bb4ca2285244b13044263aa93294413e7f994e6219769996e4996c7c91d46d474de12d31765e8d333d62972468b876aa58e7e90969843bfc9f47d76f1)
(br 185
(k 8 16 0x49c9f3fccf31c48962ab1e251a5c24cfd4251d6098ed32ec7ea5284a22bdaca8291751c789626944463a15221833118ea50c1949f2914f90941511182f74cc58932ed9c87bc4c7fc25763fcf727d274a5178e9943e4ea2a63a304ab34d054f885489760bd6099a75089cb5829f14a429525884a3aa443de2648e12bb2231d3290476a3a94a12183113e529424ca30513474ed2c509968679567fadcc10f64893e3f4cec72ede2126a93e4bd82a240c19cbdc672ec7f9f8bb3dd3e46c2de46898d63d8e65597a61c5d9e474ed27dfe77)
(k 7 13 0xab0d2549224d44d5d4b133428d138ba22fd3b512f118e58a2e5e9f3050bb5494a7c9025e9326083062284a52fd13eed4748e97b05449945b889c5c16c6f39bdc930f760b4d3e4a4751e27ea229115658a7d570913b97a8e93f17678c71dcfe0e651aeccf182a5146971bdfe0bd16cc721e227ca52849945e99a4e847cb6bb4e6ba27c912edfa76bc47c9265ec170a9b))))
(k 8 16 0x4760a8fbf420f1d48e569f92b31cb749c5e947174fc224992a62e839fa89994a693396a7649b4e0ac11fa9a9365e96e515352dc4d48b4ae3a30dfa65063cfdfb051453f4cd2c8ea63a34575459faed524e52b0b74fc7fa1ada7ecb44adfa2265a6560c444442f4b12765248cd43f55d7ba8f23516d23dd2318e3f96eff968bb4d49a98e444775d8c32dd352edfaa92f48146888976969fa94cacbd51c7bcfd3744e0b090c758bb44d63e7e87fc7c6f4a5170ca8b9facf22ed3609174fd9a10a995584cb1d1741c9fa2e83a571f5d88ea135727c34cb56e26a7ea2e8ea0529043aeccf3346f4d91a2eccf334e2995ebc44d9174b5358fa1e7f94633466cb51120493122a95b89d2fa47c6f46d1196b3412b96c3ca966d6467c15863348508d30a124260a893c57af9)))))
(br 146
(br 62
(k 7 15 0xf47f3b8b6499325ec241de728990294a3e3dd8e34e12498b51957a05eadd6aa0ad35111c555b47f34e22c111160851aecc144ccf408cd15713638899dd3e49bc47fa7e8f8bd1bc5b1dc31e363d93a9a96a26c71a1b3c1dd9e4fb4c51d9eb789863a745251f89a22c12f67a0932ad2240ad4992f60af9)
(br 68
(k 8 17 0x45ccf4ccf7155b4cfc4b49f4de2e24d533925641d3f5eca4205298b98e54bb46996ea197a1ff4345c4daf60a28f43899515185b84d2f48d1448ba7f414394951d1445cc1698ffa198e28b13564c14157b3118263a571d0ed2e8da91169128328a2989746d2748d2ecff3554c4460a6a18630d1aa289d6096a67cfc2228d194fe4996b35549451055b867c1552c14d42ec31144c31246d25d1a60a657a2873f47c47d8f5f5359193550e76f763c245d8939b53d2354113d61a3eed08d889fd524f8a1aa52713e43b4cb7898bb23d133b51f117889268faa445d6e8b518c747c9366bc41b48d5a9da529095e85bbc42ed0eb52444d5278f9268d16e2dcba9d0e65d99e5baf4ed8991f3fcd333cb7152bd156679a6274a95e96f139e8c3186d30b57fadd4619f2d04ecb5235d4260af9)
(k 8 20 0xa53bb1d2b1a46196e30c679fe7bcacb7414bb8e848def554153a21c971949ecd494855054ac13e878b8ea34a568e93d3351d4ad9eb513666a7a274914f4cd3f8cda2b1c9a8f787adc05d50caa34cf51d5aaee2233d3b45463944cd76aa41d493548a9638c32dc36ad48d2950e31cab50d0f49cd32de2666bc4a2a7a9699a0d32de2e638d713335e2152489033b4b60a13b95bdd134b42daa1c8d777b8d67fa0a96b1e12c1054bdd0561a2631d567899a2131f3b4695da646688b26cc331cb71384596eb55046f0568a083548725aca5824caf45e827cc796a44a91a66198e8fa74bd3067a12351e3ebb0ee4eaacd313acf06d3b57b8f93ac124cb70cf47d3f50591455524c91abd8985eb050915d9ecb60af9)))
(br 68
(br 152
(br 120
(k 6 10 0x8f8fea92d43fa3a349db4b04eadd1f7ca7e45cb76986f27d8f130f93b8c334e562dd162dc42a5a8fdd62ea323e33cd32ec7f30cee45d0747d8e45cc745982cd)
(br 124
(k 8 15 0x26e5a76ad4a905ac7c9dae93333cab26454aaa3eaf443d7a4eabab5a28b576c4c25a1451a9aaa2874e851d6baba235510e8d1769d9867f54cf45b9063a92221c9d5d9861b48d54932a314710a3792d524bdb58859cc5c17abbafaff2311767c6e8a2ecfe1d5da041af549a29dacf16ed31fc43e8a3faee26cd13991a5a2af454b5390a9d445ea392ebb8b84f9074517b5127b394cd2d0c3a2cad2967a130511faea8e0eb6f4fe8a9e8cf11a918de76c5d9ac7)
(br 132
(k 7 13 0x2c441432a0af760cac195865b93521d134153a5141fe83c44ff354ad1a2dcb51fcbb7eaa430c6d469361355233d0f898a92660a46d3558af43993e4192230d5312b1bcab7ea5b234d5152223f63f297b9fe3f4d323e5599f23223354a626c7)
(k 8 16 0x5497b0531c102c70b783cae3a4ae46246969fe94a0e7bcad1349c548ff1ff455e9ee2f53d9693955d2d4f67717061af5394b53b8ba5295cfe0a45ca1c74813f47e962c776b041656e2059e4ad3e16b791fb694e436a458e5e939414fd04fa7ef77e8b16993628e9fbf47f34e26c71161db892046d274772ac6f0ca9f5b89f2044f96f5f09d76a0a96a7a4b575bce25a7170bb2f8cf4588bc4d6e5893f47d057eaf58213b155a4fd1a661946652ba9c8937ed541865dcfc69c5d399e8cf34cb731c5d898afaf4fd13e5da8e9ccf435828c32ed474508728e6a1224191af763a0a588a322d6e5d9fc18f474adfa8e8555631d4153d19e58a0a95976fd2d8c3136619bd3d19e2596e618aa65b1963698a2aab054eb055311))))
(k 8 19 0xb54b5052f51d0911062cbf4d31c58e5b90215685244b733d3e5e85a90683a449c89348a822891a55474b1a8e9ca1e5184b5d99e21ccf2ed6a2df2948d6e4142d30ca1a0ebb2dd7a8e8b563d1413e87d4483565434d51d61962639767f54c4419ebd41d3b9588bcde72a0844e924594729164812a5da524a97e8b50654162e639648116ebd1162d46f2ac2e9a66129285638f710a33a6c395e86f19553630851858e195525e8591347ebdcbdbca0a5b17aa49529d88b04274b534cbb2dc7f548b71f4b55891d52465245468999a22291aaca91bc769fa2a4d3b1a6eb119ecd63bc4214691dca2a356e13a51b0c76a4552528498a9619dc8b66956122690ee40893450ee40a949ab344468a8f922a95d8257174550fa892d88d14455055550fa89a57a30d154e4613c535111a1893aaeae33d1e33c4d8ef9))
(k 7 14 0x103390c4ce622c13c42de2278ca49902c691456225925683c25624e932102b530de29f091bf6768f827f3b418eab11dc5aa46124e54b1acff3f491c4c2c6467fc258244c99335e2c72124245da8c63c4d324a55160a7a66a0a8891131d0958af430c8b174756698e5589b1fc611dd0a469174245ba7e469e31326ccd28d6a414c328cd34c97af9))))))))))
(br 92
(br 131
(br 105
(br 126
(k 7 13 0x94c351345c5b850c5c995395e7bc841dc7f24d2e5b95e53896c2428479525314ac846156d5893657a0d7a1632d4dd3511f1f52e5b88b53c8453ca62f4714e2bf312668494f294d56e23e8a916932d65e1628aa5c31abc94a9e2e4bd052dca761cad1912e57a32849122426f142529847d4650921689119484a14bac566c9)
(br 132
(k 8 16 0x21eafa56b0c844be8a928ff868814a52a0f23b903214ac8f0ff2ae430d25e7fa55263fd2f25e96cad0d57c7d130832b5674b92f5b886ab483324fe2f48b434c94987589c5421e5f5e88faf486dbc418cb4b488914d8654c8a4d1d0d43d2b11495c852a22e17c9108d7b312545e8f3459338b91c2bde649a2f6702fd8d514ce2eb389395c7c9aa66949564a5e70d0c98b97a95956b34b849a545322c25d923aacd6eb122e9a9e62bd61948b724c3fa2c5b90f55acd624a487adcab89a9c23f2fa4a1e79a5223d1f0bd978f3a0833a2e22949835d25a12f259792f79a8294e4c4c4f32f4a7c94c38123ea0a5288aa64211f2f98f5b9372f51c428ee53bcd2d958b74acab125a4aae5ebce1af7)
(br 134
(br 135
(k 6 12 0xa0a8661c7ca727e98abc55d272f6a69892b25aaea568b494a75b847dee58a62a75ccaf798a761ca4618a779cd41566196f3f49e5225b4158849d5d96d7d533ce7b05)
(br 149
(k 6 13 0x57d355947c2bc954994a8fca535504c127e57cc457afe27f29456beb704792f294994e8ab0c57a3e8aa5317)
(k 8 18 0x9989d4b29666a9c37a5c94abf1f09323d2e53b0c3c95e53c5c25cc324e164489758a8260bfc47e1688a822bd1721682963215755124282c452211692c2cb13c888a3ef75a82d8ee8ccb4859ff1166824d2d47ea30b2c541267174144fc6330cb5968f254845a9c831629766854bdebb112be8f8f72e255a9d5f85933a6a82216a725cb72bd5f8285794a932c5ff2111124d4e1273d5b95ea58eeb99060bd96a45153356331bf88fa17214c505445414ccb122c266612d6168a90b24ea6af1154b9171713f4cc5145e16a726c8a91145d4ec3b1ab44cd432c53790a629480fd424b9218fa62f71ee8ca0a668cd98a24934784ce32815649f8adccd25908faa5a3eb384f8a96a9322a8b92ab15793157d1f23e3b917214142149140ac54ef3)))
(br 136
(k 8 19 0x970fe8f13f0c48fb2a9c4acad5884c68e959bcad30d4e0fe8fa9c97448970cd3f8ae508bea745c5c0927f2d4278b68fa2413e7e8b539427f95e4d8a121425eca92c2cb522a1e56a8906d1752eb16484b91ec9338972348f29485a9d064b4c113f53962b70b1a3cbe5629ca122a94a3e58aae1eb308f25c478b241a6a90a342e934ad4984796aad1662a57e161668924caf3a85d45c8d0bb2908aab48d9896647c1485a565684f5bc4d4e2162456ea766aa41f52685848ac6f624c8dc88b11fc9312644a4424cfa24d16ad18649cad2e07525d13152970b5baf4ae9294bd1f4ce7a29e4a2b461a0c3cb030f28e9114ea990818ca64995ab726c92a5a56a5cc35e992f7)
(k 8 17 0x50d2e5baf445e5e53a7eaf1232d12624d7a2c48f1d5222c4bd1dd9a54d245497a4b4af1528f8594e59c943355a242bd2bd2d4f522878970f34b91e56c55124841857a54a56478b315498cd091215029595f172aea4a42292ad8a99aa921e55acd4e16427f471350f96a152125653c734ce42910de5b94ecd58848c8442aa5ef31242117b8a433142e5a7baaec1049c3cb71d5474acaba168d54a9266a5a3dc8a99a5b923315e848cb4cd2a4bd9090f4ac8342d67290b12bc892de620814862a949fc990b598a242152eb1599260b15251798a432d1e52ac9292abb1abf95e4aa2e455924cde719)))))
(br 97
(br 83
(k 8 15 0x12f1951cab3ccff4a412f1951ca923e8d7989e4fcad15a5dcb61694c348ca5285c545947b2f51796a1f110812f4b34ad2e609562c6adc5e32fd12e609fe0ca4c91ea1224508b64347d949294681f643294c5fa262889c67a912431511a7e9febb4f92121e4356b37886429372b50f2ed0b2e91920cfc3326288912869fac1548c2a6f3f27f0f3cc0bcff9592d8793d79833aa69bcae6685b0433896d7e1e79952975990f3cc9595a4c529879218d866a95ec143ce1e5086f47cee182a29fa8ac150f22b2d1414153b55a1ebb4f84fa0c799bc970739d911415434967ea991f446430f21f3754854c3c9f2b57af7)
(br 91
(k 7 15 0x4f61e8bab296c4454c1425a97cecf23a8858285093e47c3c9732422ca91d5661f8ee479e42350d549824b8b3306c242c1409eb33c887a56a95093e64a56529316325c894dd22569930b21254a3227c7722cc1142a93c840d359695a911092cc8b8795a8c9224baa48cbf52aed12e648e6049c857f4b8f29f1d4852a4ad2f916f7)
(br 71
(k 8 19 0x86a842ce0ab5304212953c8aa488da42d050fd1f46221a123daae0ae6d48a54444fd424ba2323da1f214dd2b03558954c90220679435055a8b54144be22144c11b4ee81aac21d7c81c3c734faec143291d5053c8949bce68581c4ce8d3244acf246c3cad5d90a1094f902794344a64e8c9fa8593259c156a93206126968ef3526a88a127ec0cf259a1a1e4fd14285a452aed1668a93e09a3e91a313b43e9145693e6d08b053c82ac5f19c535d96649a1676cbd05244ba89)
(br 75
(br 123
(k 7 13 0x4a51549cfd42c948c64a53e33a1e6f25243e2af347c8fa1e9ba5a7ec244fa3f1117342e1a7e92f42e5a4a61210d4fdc56343cf38f841aa40fb29b99063ba7c992048b4990f17c9920a2fa7d77210de15305b1a3e21a88cb43785b054f90979829aa61ebd)
(k 8 15 0xa8a7cf2ae92aa92d425a9f4ae5e8c92292a1f0925288c3484a1a4be7643d7a4c92d1530d05546c244cd2f96a56fd2a29685ecb5fa3f52f8c8a948525849e4969fa908a916a54acc5f1dcde21eb342c16529321e7e92f8c8234a920e1e96c44fd3c86f0159be56fd11c909228d464a92160a2449aa4e54c442357a8ca9254a2f05435131521a8a9fa4c60a9ba321fa30a428bacc81649e70b0794aa060798ca5b1f3b88197c3f12d4663f0d43d56829321e4909b4633f423284a5a9388f1f1f4f24a8f3829dd3e4b5093f5055aaec9d8c64893e799528484266a8c98d0b23484a32a92125da32fd4a8fd2549592a5049181c7c8ca84f2ed))
(k 8 18 0xe6930f2aebb4aebdc499122343b7b956043949fa38a4c8982aa4498f217a889262bc3dee8b0469e49376929828468c2549fb0d7bad440d02559124a8c61f47110223ad526bb20a49d1f1769549896768bb454ed1d490a068cb243c8eab99eeb51223aa84325763a913050951764e2325aa5b1f1ee4ac34a1ad8bb16af73b4479b2d85065ea6844509bed06428a8f28ca0abb0f74158284a2a1e4f741552892641c8f2828ca95558488daf725479174c120aa920a3c90cde7704663e88a5ea9454f24a8a910550a5a3b9d45a9fa2855290985ee20a7baa5120751948127aa4549e423282c6c5754b0526830b50b588a1282b02794983f8a8e6255dab3)))))
(br 91
(br 100
(k 8 18 0x142772c46d0b65088e818ee1043e91a5f498ed1bd369f0431fd3e2c5034dc5c92a4288a0a85936950f74aaac04f909fd2d3fc3c83c9be0a92c54449850906f09a9e98d0a2eac446827ca4fa933b56629ab13b4424ed5992ba1cb4588b67bc852a1db474cc932c42c521255662f9427f0fb0f8184aac44abb4818b649943151094d4ed3e8c65f079388fa24c76bdcbe1d9cc7b4fa5c4490a214fd11a928fb114b9563b4894ecf72c41f43f589ef114f87d494ed81845d0b05409314ed49464b3444f74ab34769624d9024983e9023da4c37a6c771fd3e02fac5024fa6e2eaf)
(br 140
(k 7 12 0x454888b690a0622c77485035488b57a341da931cd52a1126c11095890976a2a212932fa5c5890324c39a068f10358a6d2e20688aa51a23c9525d0355ab49a94e4d5622e7514ed354b5da4ee2a8489eb066694f4f163411099d95eed86a4216292ca6070f)
(br 135
(br 118
(k 7 15 0x5dec3030a1818b3288eb2f1539faee97c95270773c9665892abd93f2b039926a90e66d2068b2543ca7d1e9584bc0d2b11aa9bc83bc0c9730497a268191aa920649a55422a46d4b48b23497454cd59811caf54bdc57542954561b2912d95ada9a8f752e1b09)
(k 8 16 0x898a122d250bc971f527291314ad26a1bdcb111eb58b1b094794a4b2105ed3d6620b21304a13e8a9245059285ecf460929a3a430509f598f639b354e2cccd29d621cc39c85632acbd11e4964298a4def1103c83f58cd44a6ba66853cf27baac2ccf2bd9ec8453cac4bd212c68266adb030549e4f7558599e57a949214a68f2588c54242937b9662772d9e93b097304fa14da32ac97458bd4b54e9306091629d3d4116266a9e7650525276a795acc484892c68292c0e530d16698a564b6424b6264b47d46886c852e0a92ae1a0f2a92049f304ab47857ca48e9350c479cca9c45ee44cab2a4f753849a5caf4456309))
(br 85
(k 7 12 0x45445bb4a70a6f7104468de4a8792848b206953dd5e1b45d425832d182182b322c5f53890b362a7b89fd654985c14226ed42d5e21a76b348528493093599e45d3fcdc1f9260754592e3dabc54a2a399122b9bca625aa0bb439a24932f83b3b4fe53a447691ebf9361da9548881a3c774583b9fca73dd9aad)
(br 130
(br 86
(k 4 6 0x24c3ba2c4529c398c64991b2113624d2f31)
(br 79
(k 8 14 0xa995c548a9ee1d431a6d1653cb45862f451ee3c99b2507f53a7a7b9333de8a549fa167178acc4999eeaea8a4ae2a134b119aa29527ea2a6f25a2fa5e6349044522f724ca71865a549178ad041ccde11e59a854ec11fa1f4af434fd3356229c39916499d4b125dee28649d8c336c64994eb32672b8ac84a388b08da3a9cb63dca1963999672f378598b3244de46a9c399663183ed250d1988f4f24286b0695a7741af822b83599bd2511c6122d2f29)
(k 8 13 0x538c2a933453bdcb1182579ee3dd334547f9dcb645459a67219b8a92bcde24d1310b378f22853b25311469214c5452eaa4484ba2549a3dd1ac111a1dc8954b368e2a4cd2164d8ba7b9bc0bb2949a167b96ec675113242b1a089b22d4e3fd1392a2e3fd2999892cfd2b1dca929c8b2628b90d15e8ba7f310afa5d9eda14b4bc9f6745d3f85ccc1ce421dd2b4ce5222c952f4774acf34313f4ae6260a2e88c4e8e22d1705317e6689c2c9b0a9254de4ba245792e22d2a4490ab117af724a3e87745a4ec691)))
(k 7 17 0xed29c9394aa545484c10a8bb6529083ba07294bd26454a73b6c64da44126911527921424d22c14fc972be532b0a74f92117449a54ea42c9f0a4f724c61111398eea713e05d89a7ebaed21a95488f73b47f1855e16281a6c4abb46106d818b6509cc509da931da8186107f60c5751c5137ac44491a50bb5663b50d49825acced238f645a7c4592630ab52f2d))))))
(br 93
(br 83
(k 7 14 0x1d45b20a5a966771cc414aa60a3c5f10525cba1984795e868ef058b99a7b10f47cee4b8ca0ee4152e9ba1e19a3457598978b91747d6af307e95225ccc2d8972baccf382890a3c831fd9aff09a3b821a447b294b607f88a4282acc5f623133cd1a9f05360c7320cba668889db5f45c7703dce291041969ecb63b9cc433cd3eab)
(br 79
(br 77
(k 6 10 0x414969fa58e323196350e0b2f1ee66a0af3093888991e4452d65e4bc995dc638291158c772bd138b882a4dff4b1da0c65b11d1145d9224d0347cb5927115a897ad4f345e0b5f)
(br 47
(k 7 15 0x10d0a923cb638bb4a39f449b161d9fe18d113b65a24d8b0ee1e9728296af287a3ea3a5e9d89919a4cc0c430fa4c9da9698e860af9798c5b51d0399876974b149d1979aac12ce2b19fa2228ccf57351c87a04f2207193f4f3668c5a4deeb50711545598e86095bf6527d2d4954846349867c434ed5608e5f430fd97e2c8ac7e06c91310aaa6c34f393a42318b57e90d1755305)
(br 71
(k 8 19 0xb33e99c6491a770669e4799c446471408f2671e6f71eea5881d0d4b97a0a159dd6a0869043b19c2d3c8da389ee398889442d414eeb50e6994682b0f2899c498a22409da90a3459bfd925b0b62775f52cf31e77313159911819e6cd44d6a0f2932cc59ced5f45c162933cbcc988fa8d8284254959ced2145d92471099aa4282a22818b54d50d0c95aa4c24d6a64984994244bc5ac14613b8b64c8b184acc4352f5a933039d8424f24c8cd3dd6b0d27e97bb50579c3c446be8b83daba1552796a1e1f88d73819294852760d3b45c869991941484a330347de6ab)
(k 8 17 0x829223e8c63de1343064ad50987ac64ba4c888ab66ab24252b03031bb41fad4558c6159f68609755811c461f434ac638188f8fa974982caac9389cbc43e6aa1a9e47c7d0f2435da84a5a2310e0610d87890a355682d0d4b3983f62d0508e971cd274705d4491a3983b552a191a3ec3509878928fa8f9e484a563219a90c960af305588c434c626398a2a431979c5c4087e92b093b4c22c5322543eb34408973e87d3898216d0344d328d1114b9e632206cd1842c52eb99498c9022948d26642fd0954b89924d3b1fa8cc5c2565a57bb697090fa8aa1296c45921e6a3a76770cc4f12c030ec12f2bf061b2da763e9fc9300dcbcee266767387848455514512c4f2669f4c122a998283a8fa931191c511408f23e99c02e87f0e9388e5b52d0f9d8fa4b9262049677212868da0ba339dc71408fa4c9cd6ab3))))
(br 123
(k 7 13 0x20aab43c55a5c4ca127ea3c4b5370ee499e6ab57a3e1dc7324cab87a7e10543c952789b3ba4c2d4aef31e641aac2d5e6499577747c343f52a3b9369392ea3cac0f344e8e979dc6324d569590d829052d497b2e8296a9316a76c2c849da21a3e4990689aad1ea9)
(br 87
(br 100
(k 6 11 0xed2e9e69998c4b12f2fae617876879062ac7f234991ecf33687b2ac9b3bc0c7e8610c5132127924b05b2889a4d173ce9e03cc2642899da8d4148e0ea633ccbab3)
(br 135
(k 6 13 0x51e5282cdc8f1473ba7e1da4cd1e0649a26ab012f7b40d56239dc12146975053b8be7b24e8e0addce428ca529dc2505252edc79290a5c36a321bbbccc0a062a503559272f)
(k 8 17 0x1da20653204ed1844350699ac62e0c276936817f8b14c98c41a1a23e067b21a1e566931173fdfa8a884bfe1a25e7fa2f312b481102974a9374bc5b11e260be812649558824d2e1fc2446c944251a8aa5aed0ee4a8f66104bacd267d3c894c5c930fc7b5fc498815882789259c5c58cc6ff4aa430d216166937f91d071922603f4bd1e328be5d46423d131391a79548470fa40c7d3b51a969750d0aa14d1340c634690a419e479a9640e2e97a5cee5881865a391527ea44239947690b88d2c909574462eb9a5e32c652aab22a051e7f0b2349b4664260c344661aa90c32b102b399886929aedb519233214b486c2c7d9284661b3328255c4c11529a34c6b38b87d24c81254652ad3305)))
(br 75
(br 89
(k 8 16 0x1e50510a648fd2e8fd23525828891e48d1f4772782e8eefd49c5e1630911b253b47d4147e974ff2f2df0f1193f6131f07f86a22afa0b471325a93b57d2188a0a7684365a97cc482c64aa4443e1213ea35913c83f4ec991355250d9dac612ff25a0a6810e4ed588ba4560a1091e4ee42884a76855894c669624abb4613f81f98445234998f87948484c444459a4ce4214e0a4c98c1f91e4c92dff1719a908f20932163244a6f2f3fcb543e1219c7982bcc98a32869213fc2f24a525da8b9fc2ba3c5aa2e90d7caf87c4ca2e5ac7e5a4143fcc71120a7d184f30b)
(k 8 15 0xed4449b1dd5d07d299065acccf322e999da06396ccd4d50cf3415364c8b110a7943d4a44541465095a8498c6ab07f4152620a9341d1ca3a1247bcc66c5cef0d05ac3509798869fb2111cb15592622e7ec7d0d31843d4f90ab34707eab6a0c7ca7a3e4317084d0c5b559262a30931cbcef0303ec44f22871143d1990a8a829da0f67fc65057e92218d0b3fc134a64a47741b0681c5c478c28fc948b91eed96810a7f31c5c31aac87bcc999e642bfe1295))
(br 100
(k 6 12 0x9a879da10a9345cff15d364cacc0fd66771b48490a0fe85a15622cd2b498f64ca54828858c99a76a12ab)
(br 85
(k 7 13 0x90a0a66bcc3ccf22ea4c5692f1da764be86b988aa532f899264a52107944d6b113f466bb4db03109769fa1fb2f484432e879926aca233f82885cf5090f34bc761a4a649849ad4610e288974ae1514567b9f4251113954a0a169d8bf73223053caa421f313086158890cfd2d10b091c86d4b4fd424cd04e792c4f60ed0309c36a152295)
(k 8 19 0x5d3345898411cae3dc5c7d1524d8fa569323cc9302ba0493444a6255daa909345c571b4a6435da9b06d59a641159dbb4753c8aaad8ca34af9322652585a2e435fe24c991f8a93d84988d7fa2e951b441526a90ff549627b10b09563e764ca0a57498991f90b3d82a67e93127672132d09e139edfe8bc34738ca0c2068b8ce8d4087b368799265b07c10b3fc931fc65374a6760b366d6388893206133b21677a58204b62995c408c23ba4e5e2f9e42246108d9dca67e2d33b17cf3051113ce4ac9c4d521dc1de22934d89316d053346d4cad40b388e0d1340c255522ce123e95a58a0a4c89fa56a940c8287eb32656b3b498bbc353f12f94a430347de70f))))))))
(br 87
(br 126
(k 8 19 0x8bc843dd1a914ac09a53c54b15e93395a7e28e8b9334f9ee97a57150989fd2f8ac2c285315e58350e8ea713e4d0852454d98acab19088aa7c2462a6088b5264293242b129c5ec2e530508b24ced17a3692ab121698a12105459fdee40dda49a0c58a2e9fa3aac4a60a44c60c15267b9da84ad482897acc91205268f890ace167b9da58a12c9126989624a53122e45a6a2ad7b8124e8e3fd17958b364864d0c0be124f8ff45a0c2d53e64a56933b42c47b2569341849c3522a74b809f90c5d164c992b147cb53b6072d166819331e494a5e7f992933b4b14f94f19)
(br 118
(k 8 21 0xc661418fe4fc5c9bc0ca923225d529321e5d50b4dd82489035456a44537a290396864a130313454a4c13f1942ca13089f49a063f8da217192ac6d54a0c20c9b5494c508fe2693677a588c9e664c5c3f8c7034d48c8b6299348ca52649849a95293979e420c7d4c4c20c89e21294a234323ca154888d2d5d2a62e504c910fa3a5f4322e97dee07131428c94b0c94b62a87a33350639aa5d3f4f91725d1615664c2496957118194122a4f89a2ec648cc3ca186ac48fa7616c9b5aa160298ef2955d1cad9b8548fe41ac72987bdc0f38ca048d5a8755492d18535455032a43cca98c8a164a5a3266e4f232234da54a4a5d89acc8183092f19574a3cb430c3e1226b2d43d2243c1429123f0f23e5288a32ab24d5295)
(br 130
(br 140
(k 5 12 0x21ac1515490184f6759096a28721798fe64c2ca292179a9c4ce1ab104198479534c95f64315)
(br 133
(k 8 17 0x25eb29e74d2f52d17d99ab296c340c3652a94b96c945aca14fc269d642899218a8bd43525455135483ac5d0d5a925147566ca58c848bad4a92431548829a85c0885a59532116524d7b1579890a2f152d55b311222f52d2b62aa29172cd6a5481bd622c4fe2110d1750a75162912b4a902af3a8b5ea9b1590d244f62e868a9908835583aa048b489e6c117a86886aa6bd4fc8b499215653d79ca4308fe4b47d48566c9)
(k 8 17 0x90a52f31e6599fea708552d263f92e20529574458a8f32f48b538b3435310a09828883b5d07159a633d08b609228d2f45ed152729060d761a98a225ebdc45e62aca9294c555212247cb51558db41e50f5e882083a3d3c9f4be422f4485165ea147909ba449927d7a869fc2f62a4ba6d624451b4548a91590a264352194bcd4e1415767683106631dd5325686a8eb599213e298c7214a55206f20e8e7546bcc4865e88ad6a7a6def43)))
(br 136
(k 8 17 0x3dca72968ac2c42cba14e0da6c9f086d1ef3351070b589ee262ff49a5c075454f289d1cad8589f4a5ee51c7b3fd4e8bad422a13141a155d25d15998a62c6064cd0349cb68eab1664f813c79468fab3499ee58b249da2e17a31ac4933dd2e4eca89671713e59cd5921d49326d3545d6a4b496aa29ac843f8bc50c753caa31547c89bdc589ee49b2557410b31bd3e1bd567b84f4fa45a0d095894e17b2947d153dc3dd3ba987bcbd77478b32a51f9490355d442c40c8cf706b3a3ca53ba991e20d573549c3c649134bd0b1531f4994e1e56319)
(br 132
(k 8 18 0x5b59289a327916a2d4c94952d2a490c665e193255345761b214b5894d416c4e5226af317b2f6352b25ec9253138aa4c10a32a0c673892606d3625c4f81d47952d3e9b926833f96d50d294353747126f3559035344ce1aa2a9af38c93526aa59fd198781f53f4d0b8c7eda9891f2d64ac43fe3294a1e4d51926b0f899192f50f58a9c15399a2696aacb5a3a1e959921434fa0d5318e5e10f1fea699c34459534be1ea926c2e70d94ced265b42a3215485368f21a1c3ca19364a61eb5325e6f7)
(k 8 19 0x3fd2942c50d0b5891a7b8b124d0b45c1629fa3a16a1949822962452e56c2e432d04b6f649ad37350d53103969828a92d90ccc3dc95a89535d1ef252865a55b57642b695126dee9ed050b45e8e27e94d44b104b174e3434d5e6ab2b27fa2e4cc5592a4ce429345c99a9c2ad267fa42b17991707fd053179c86e21064f9fe46c844cd17859e55b1925251c49a17297bad44fd26589ee2427baa624e07515ed35a38930fe2a49f49bdc49ac47b9d9035589289a4c4a1c852545aa44a68e8d15647a4c9491a7ba32a711529e3248ac5e70f))))))
(br 79
(br 90
(k 7 13 0x24f11284553f444502478b646c141b62250b343e90d50419445033c8b23087ea36792520f47da4c162a16c8d1854e1fe979e6798fa4c4091a7989b10f8ca6a7e91aa7184408eb3308ad26329a9fa46a4e261028d2859aed)
(br 96
(k 6 11 0x26509445033cd0f1113caac6720a8888d9287a99a964cd2530a129319a3790d828ce1c47f334655093220d02a7088a865a4261eed)
(k 8 18 0x1112044091e8795641ac44a9026111a75106a711107eb1284773ea42104b128489538bd3b51f28457378234c9224de1be928c9243f484469422c512a710261968888fc6f05d64a1a50cb41da431fc66a2484812c45890553881768c23f11a508d44550d508a24496276924aa095509bc7d117494df052aca7339fc339023083ea84479024d2f56241512790e203b37924573e87e8490230929222a8a4a868ce4ac240f3516492afd07d184f315335123f49082f65b294c5197e9845ea230912a08c4b449026f206418e699588464c904633c3cde464c217a929be5a7904be530f464f24d51958c24649053ea56252792c612fd49858942268fecd14266a62a59718cbf48c9fa4ac25da97)))
(br 83
(k 8 16 0x96cfe162d91a6f3fc8b086aa6bea885a9da60a226f4de164f102459fc20a4b8dd3f212ed7f85e5589aaa254cfc733788d27e8fa230b2785d22c610852348b55b35173fca925cfe830ab4d5064999c548b543441552c1afa3e22290983052c4cd20a5091e757f87ea4e8aa8b053351f9d9053348292e589be2f2b212909828295f49cce2424d4b84862b052c4ed425fe16a54a768524d1e2430d8fbcc86a265888da975f8280c2cd486a689a63292624baa7114145a92e25cfe4b45ea891b475591543421aa92532749c144b926b12324b9d850e3f0d44ced17b052c5e70f)
(br 75
(br 63
(k 7 14 0x252849db2d1f5051da7ea424cc768ba5bca61e4c2632223f60a8486d23458a162a134a1769be2e236bae6c4bcff57d1796a361a4f26f07d8895e1610a6f4247d3b556162712349083a7d49b248f9da16282d3d920f27d424ed55854d1c76d7d2f4188de05291e49087a97a4cdf0f)
(k 8 19 0x234bd3f4a90259be8e31888af4ae179e48cb342132b4be5a8c992879565c5e71f23e0de4be66b785e1f9214463f170db4111f4292b0908bc7cde4143f2bbfd921fa5723e9998d0647de63ce1e1123caacff20cf3109649e69b0be8eb122282a424543cc44cd3f490a9298a3288ac59223d2f47de70b0831f48d2d59232483959631e42c49f09798832d4ab46427862449625ab245896af38f80fb214149e588b51e4771f45ec9a792f0793e9214696ac903cc560a84a528fbccde0a98899292a1a8c9e4909252d4a98888d8293584ca42ad3b52e1a88c7c268ba4263225b4193ac61e15297d1d634648fbcdfe9308f409fa5488120c34a128189a6d3f45d5893540c9b2a4fd4a89591a79cc52923e34a528895c43e327e89a88ac59aed))
(k 7 16 0x79088d054b97a4cff33449526999ff052c44961a255da44a0a44c85c1476c256a3b51f66bcc818cd2263e97846a3329454ed1c425e09ca42b4543f238de1395352cf347c6ea9499622a4afa76a5a5e2c66282aacff0f102988ba828f20e66f03955ced588f28a96aab3cc953fd9ac9)))))))))
(br 137
(br 103
(br 105
(br 126
(k 6 10 0x5395688c5d0d0960ee890e4af185f21dcaf4a84ca129b0e4612dd7a9112a8a8408ef6b42d4e1323795e7b4d91e83)
(br 123
(k 5 11 0x2a42b53f4de1a8792a7c9dc0df17b5a563e52b47877a1a6c878953e52b47adc83)
(br 124
(k 7 13 0x5aa84142853da6c45c77b587e33a16a723c3b9124da7a5cd374f492d267e524b74462e4fe5e4f48b8ee9b286a71172bcda4a8c6ab11253adec6910489ecee1ec474181b88f1749c3d9dc3ba4e8ba443da0d36083278ce48a87670664182e4887f174fd4e2bd6f4704192c1b5382eab6869dd3f4653d57850932775ec3c338c616fa3a2e5ba9c972b)
(k 8 17 0x714c4cd305190794d98227229c892d48f889833f43cee27eab31c34868ea42843547514cd3a95a9b2acb725e55a443367e95a5e8f88856a928ba443ba355ea90a949662608af8ca540cd253362e244a92262294a4e07b489dc955baf414c754d94a538915b84d9d48f43c911745ba228f95ead0ad3b9454963e8d122244ad8ba1e9ad35522bd555bd2b266b2ad71743c47cee95ca61a0c6b58f6568ea7720c92a443a8834acda5490a15a6d214834ac1e9b02b4a67b0f6913badd7b09))))
(br 90
(br 129
(k 6 10 0x8fbf5191293e54152e6aa1d1c9a91a76a0a335058c9197e92d4bca588f49682cbcd57bb1b1f1705d91c4e4828c8f25b4b51f27)
(br 84
(k 7 11 0x3e5052b47b8ee23a04539ee3ba4492a328aa1331176558814c51e29d220ea66a048a9fa914993134875415094a50b49092be6c215d5d636f9149436f709a091b6053f3f5251fb09456631f03b9f2bb478939ee8f2441cd02489dd3e13e40a3c8921491538159ee3bd8d271114e3591e488f20f33a8373da9cf70f3104f28f1dd26a1)
(br 79
(k 7 16 0x1f2a73dcaf0f28b90945c19469152bd11389e7351ef43109539112be2e7c8a7135a5a5a5dbb47cd9461454ee26b114c67afd25a1f27ebb5334f67e414f99783bc24a1444fd1daf98bc6438823974f6318e613893444a116c71339053f4f2608fd968ab48dee086c7d49a6a2224cb63899c1271fa68e239a22c108fd3471af8b639c6d2d0ce17bdd173593946495a1a88c1487be424d82389428dbcd4f27)
(k 8 15 0xa12443da9c7323c4caec4c511478ad3f526529421fa9345ca1578338c250a0c7309ea7a2e959ad4e1db492bd43444f71393dcad98a230b0832ee2291a2afd3b811aaf9ac247bc44db0d0489e68cbf50b539325692b2b55e06f2aa6576334992b456c2ca713253815cdc4752d225dbf4ee20c568f6378ea910ee57af67b88f939fa930932250619a88d551eab319091848130485a9c992bcda2449918c31a4cab141288ad10aa7408ed53cad4889a9fa7760c7d1af9))))
(br 80
(br 72
(k 6 13 0x20c4f8953e556958671fc8f2bcd6234932f506539041da81adc8323c9f42cf6538712dd255247d20d26770979db2b484f940c632dc7c9dd266501fe0abd4850b3cd1522a55be4de22af93cdda9b)
(k 8 17 0x7727c7d19414fa18994da170d4443ce16f93b83a9e69b1bca74087f1ad2a851194862e3e9da792864d911959e624e3f904651da9b20d170c3190f6a74f890c0cf914e9b9213e556358f64dd0c185f290c64ee07f9391a930d687adc1fcea4fabd2ac10ea1d55e47853a1495204ed23de64f894a6260a2b053b5030de525473b860c154e23660c1519999d411e8da9c77829da919ee9f01bcac6b3e47753949928f2768a4c9cb6f34981e45d3788a7521a3d0ea328f22be4af327c4fa228cbb5361fc9288526c93378c277234ed27c8f5585391976d7c4fabc3b50357a3eab87aa44ad0324ea1a06798f385c34858cf25948670fa99a2e548ce6090b052169bbde6219ca749d0b9084dca4f34152b40d218a89f2a5178c83e8fe9f19c8346422e454f90629c0d0b8892b3dd0f4c4f3465dacd))
(br 85
(br 83
(k 5 8 0xad15a3ea2e21f0d60860c350f429dc418832251160a7c9ba1e0ce5b23d3e4fd5343d0a8b92691)
(br 59
(k 8 15 0x25481a6286cb48f9530f18298a87191098795aa78f9415113b47db39434168e7be0c4451f97a365ba864d54342cb22547f294852389f3e8993b5093df06650c211a4d93c46c3c3727c0951a4f99d822348322484a149f254675d90f12186a068d26c9f57860a34951f20a7474d4ed4689e4aaec479648192b0f1124da7d527b0ea8795a11606444ed2c61551b2b66e5bbe4262894368e2ecaf486ca4c57576c266a0fb054d511484993b44dd0560a36f9a18a912157a92f9444ed43d0927b038cd042ecaf25f094e66a10a8640e3250d1f23c9ac34e221696a1f0d98857be4f73f64315)
(k 7 13 0x14ced42682424a238aa43f4ed424f754a4437a1222a0a4cbe4938af8b9ee9f0fe3d8f248ab4504ad4864e4a6325b882a44608ce7baedf20793daec8513d4295a914a85b1da1ef2745c95929173dc957caed5218c1ec5b118ce244a931c9c31bdd3e8f13f578fe2bb1e42dee0ed446aa5dbf50b1662e19c0cafd338f24da149b9eeaf08f7ba4d2a12a7ea33178193e83)))
(br 130
(br 65
(k 7 13 0x16b14d0f09fd3c7f13d5e2f56217a84a6cae254ad3bcdc6709f9ddf221461334735e93e1228d4de1ea70d62bcbb306ce249f22448f1823c9228112c579be162aaaf42457b06331713f538ce818fe4a93e0af98a2af945d037e860c34f940e8747)
(k 8 15 0x18257aa49b152cd098af48f2ed03548bd4d93e028aa44648cc49b0d42d57c244f91e2f5039993157c5c4f96e4a877569f41eccd42827d26811455212b1dd71206ca7ca4d2d48a9c5382621e9557a4aa2e910bd45d227f4253612a489ec7f17a84a6c8f1e6878ea25698a9c6b1dc7b48a4c2bb253352212738a4cb73ac4552075235525c522a70dc5485491c6b17b43489e69b1ec675789b43493126174fd4253647aa4b15d9bc8b8fe5b854923094347d49917578b11767d17a81c242bcf6bfa5e5b8e7173590d2a421b3348caf88a33170fd54c25362a4b13049b24c2c4891856548e2e2a4de3eb348c893c5d3e868de4a9d51e79))
(k 8 16 0xfd42d0940d764f89527d5f1711124d8257a9ca1a6e4dd17989dc9f8288e2409835f182b742c2dc755498257827c82af3050606e9f2a5762d1768f97a5b8b75485ba6d5e485311c481304a62bc6726d4e0f182a58481249a8aa7b2112f2691224c24198bd44a7b31182cd0a71cd22b77e93543492a1b3117d1d49b84d05297682a51742cf92566213e4f1e4953e8fda1abc29d3e15f177ea172d135133218ba4e2da53038ca346684fa6b1f2f5f2819ee244bb335da848774dc33a4d5f3dc9f3f812a474dcee53abd038c82d92a2ed033588e9f1ec3d94ab70915696e4f903afa4c16c822e92a435391da5d3dabc4883e4de3ea44532555e24d4a4c93e830ee95926020a5685bda1af948ced3cd5e0bdbda146766922a74690323eb9a5a2a4bb868a9b0c244995f6b21a832531546495a1a4b6124d5068cbb4f30f))))))
(br 91
(br 123
(k 8 15 0xa14f85e3788e57c8c2149527cde194ad52c32a147d1f295a4ca1578bface9f66b242b4fed38ae39b4c157a9a8f0d27d2b948abd4c4b24df24a47553525456470f15a5788b1048911645cfd42d5e4b50a912b55627a96c44ed10af92472b2449195649abd920ea913249f4ac6b24d4209155a5652a1490a1a325f3110ea64a56a1698a7ca4f914f94a569fa427ca87530ad4ae132387a3c27d162a48b878bd3f44fd7c8697b0f17b2d5088f22e4455a95855d638ba17113acfc222ad3f8df5f16bab90d96c3da6214532b447a42569221b61e8b116bd55a9c4895e9593e768f9454bd3f44f9824786f57a36462442f5226f3043189137abcad23d569b)
(br 135
(k 8 17 0x516bf3151d5d07757cb3158af11aa7285251f43c92f57cfb2b49ca44f92a23c91458a153a8e59ac453a9f151933f11650855aa757055a459a54982829635082329252a39429311686a7abd53833a14931614370237abc53b0290af62af9156129536eac15151945542234c92ad5eed0a38a95f4642bc9316647a2df286c568210549aa7299284a5193c99230d05620e23c956508a128e7d12651935558ca2f324ee24c2f1f567292524a54264859ca556f976c0c574cbac2afcb4bd2ea11b0d4c57a9aa5a435214acbdaf86b57a0a5d5354b55f2bd5664a4c1a75d95ac6522eaafca52b4bc0ef0d94a5eaf46495cb5db09)
(br 151
(k 8 16 0x4581f6737b4b66e9995705464f949464957090bd4b66a324d395869af4a12bc569fdf215b614f48911957d262f66250abb2b828af9395594361496064c5fb150a92be128aa227c8af2847726c48cee55a4d221faf941447a4c6b4a47ec5caf648409229892d143494c435952af82c5c5c55669a662a52384cfc48af511454eb0b27a45d2b8cab2059c5da664cf54788a624dc0df4942b4c19a9cca515a7a832b26eab9834dcfeb58d399ab717829054d5314a519455118585792696c6549117829e4b3028d6695a14de57b4e120c650a7c84cde06b10a3c0e52989112bca111d372b63223685a8537968a12bd0315a35c5c57caf7ca129b9274d29295a06754a592ed)
(br 139
(k 8 18 0x19aa2be519484a2a322452d3060b110a97ca730d1395c48fa4abe4b4d330656143494fbf43f9112f55a48869ab46715650a467e17b0507b9f98248a853f3309e92a5391e4d1f469d1d0a13f3948965574854b59a272999395799d2122250a7c9115e284af99b245194257a4248d6c4f54534ca113ec958e2234c9b4cca1214af90d1dfa2728556c9151ccd3f61a19a57ccd274b4a13260626657b4d0307399b2612b113e294ab156215a74f23c9f848852bcc958a07290ab998da4b66e2c48f09b84a3290a1a751319b9024d8a49dc53936a12f72e910d33b8d2ad9f8bd46434cc97ea32486124660b49a784c54f1f612869d43a95a6b0433a89e9b15635962a7a3d5f0b0af4895a3e53150850a452b968af284ad2ae323f509244f912258c0caf28592ed)
(k 7 17 0x45463226bf2b4a632a395a14285d1e464550b649150de47b25564ada6f9166889234b495a46b5c64c9a683b65664be51122b23319335e89f9daa3a44c955bf49e849a9c53cf24fa2c7d9484fccc85c96624a458d1d23888126a74542f2cd3f4722a92b24ad7c94b53cd30c134c6f2c6664b55d9e9334b55d8ad7e5615d53a9eafcf57542e7f05055bb51e444539f9621993f03)))))
(br 87
(br 123
(br 161
(k 6 11 0x8a94e4ca83234dd0910a3091a4fb24a0c3ca0a9642e5a4a5e611a768e2aba3ea3bce1f0d086bce1e35946bd)
(k 8 14 0x12558682f314d4f54b468f28894276c8d370de09ef3458fe2ce45aad173cc79aaf3d16a48ab442a2a769950645c45e8e56afe5327c13d571b28c8b9312ad15918919d5425abcd36106ab54c6315c6f45c50a1f5709b1955687c6c14d55d04a748e62f354d7c1537b45d062ec6b2acee538832b44c5f21da6f8bb244f5f296937868969be2ea107cc8d2d324eeab518ad1f28bb24a12f645a428ba0c50a9c7e104ad045a44bb558f96495c55c5d1e27294b25e70b13d22e428f9219993e27e724548b4cebe16590a1258a2b394445391f57ca78b91795cf411b7953a12589da5acc64622a9888b908ee4ca56a697b2328e64bb4aba725ea670b9b8952f4c94ac64a6291a22193172ae7b39131446ae47aee5afd))
(br 135
(k 8 17 0x115305f284c651f2c4d31f22acfe469a624c6f0933c916a934caf47141495e650e0a9aa327ca12122f348c84aac9527c0ba4aa35e647a383c96603cc92cd1b351234bd2d84a07431f279c65da13f832ed5b47c20cab1a66a97a465d9a7471475595c558ab2ecd3a3e5d873f9dc57e52829314a515022d1a7b55d2b5aebe0f68d2b8999a9a6f90a93e63e589da94c244147b20cafa3d522f66a9391846a2c2368e509dc670775d85d11a334180aa41414860b88119a343b48299599466f1193782ec64ce45a4c46922519165779a9c0b3499db3534e8e3e44266a8ca4e5f37)
(br 139
(br 52
(k 7 13 0x5ea0c16a7b7c992869d45a942434c22b8852a44f061418f4593788cbf50b4354b79a9c11182a34c9264de4795714c655592314cb352cab42c79325e61563ca0a8f3daec42cf35a92954a467e89bbf632968612853164bb44150a5ea1a369da798d31165092a81977110ed4092b197e8558de2499269942fd1d642b1)
(br 22
(k 8 14 0x1bc594d54726aad05d63cc92b5f2121464df4d2b612869d48898284a324652341491d1c484615a67ac97c92394896a4284d7c88c650d42cea48cc98ab79d1ece4d64abb16a4b4b584a524249aca592252a92d50b4952d324fd50a321497ea063f65b63114b388bb4414c61427b2182e59cce07e94c64d342cd61ec1719c3d85e9982e5d8fe18cce832988193276a448cbf5211928b1faa14d86140c55216852551eb10fd4250565c67468835e8a32d49922c0b25310d5245a8450a2238a34f60b337916918f68d11a58b4cae1fa76c64a12d5e6a7)
(br 202
(k 8 17 0x7117a83192b2947325213061251e1a7524642437c1421536c92aebe1113d8ca64a833d4a6320fa8d23c958590520c22277b2aacc9464888c97ccf5fabb2129e89b86a2229681a6e5a3f8b54b4c952ca18595218309167117e8f30ae5d93e459e67b25a206127e953998cbb498875a78b38ea9527ca13281bc6437cac3a27c5e0ed318f655a2cbd1063fa544aa1ad32981d4491b48b84a0a2a9e6434a17e8f521233032ed360bc76a531942c9b0832acc62ba551eb111e1528f26e321028f1f5472160a329161528319c755080cc492866e3f642389751a106599522c9623aa841b5025e96a58a6c5d8ba0ae0a8d3783797a459ec3f0bc4f8581c4ba1c60a8d08d14cb137b4cae1c476c6486946a10fd1c50246ad48c97a4f2c5e6a7)
(k 8 16 0x832646f05d9e96a5e95a51c3067264cb4bd2b6121833d06f4092b2d2b60a0b582cc4f9869d4284a326cf64a91a0d64185e3bd34452cd3e223555687b4dd2315e8e4c5e616b4b0cb032853164bb43d87e3798f11f190de76c8d1a1e691a6c9f6485490a7b0cd0b26cc92543f4187748ced47c548753ca3c9927c9555aec27d0626681bf486cd55b464849faedb38531569505c571a6999b869c2511106434eb3d8f83683f05c5319cf23d0f651c0cbb4d86121421509869fa76a2c318ae9547ac428e46c1896952833f45be7aa39fb39b58fd1528ca34428e230ad4548837ea8415461418ce5697626c5dbf68f053d8379167b28c8f0be1610685184ed0b2bb1f85991f190ed8ca84198de59ad5e626c205113d93629966388852a4ad2089e8d099234ea95a1656b4caea7))))
(k 8 16 0xfd24656c342091af94fcd3091849e652d2d055aa6aa64c8c86bcd2f1553264679d9dda1f50942d762ac3b5fabda132334cfe7713e445096496a9189f26c7cc8dfa24abb3b49f98b85c8c7c96a3ce862acff4107b9fd2cee27e9b2a44f83f5329f1ecf3768ea4e61658b24255da3f936ab2b9092cda7472527eace14181bb52913581d1d561f223a06b51f2ab978b3212bd4d529434325fa60be6163e4bd4bc2f6124268a9cdec57cd384a6a55931425fa9cd9c7ea1264a733f91cdc209e69f8665ea1a4fc7721679acd6a27e85be4653f4f350885c25a6a7))))
(br 123
(br 93
(k 8 17 0xc1918fd8bc7d11192799569696a11791a960f8b6552ac7123455bce4e43cb554953253233cc91d2e867709346a862d5e69b1263a9e6257094f479bb47dba967534da4c837a8b0b4ac4a4dea9102489364cc5c525114b49976ab649cfd47e2e9f0f98fa1249bcd6a2469341911044d05237ca2e4de167709b95d1785a542d9e65191a9f1117ca4a48e169baa427e62918f9a2a723366e96bf55615649922bd9025abe47e9f2a999a9f2624750c9522e48531205f30b076aab2750d3e8d6495323f434b61e8f1f2928a947a8619a167980fd40d7ca9ab91e09947172beadaa619a7c86a2e7cc2c7c93e84bcd6a21a8b9f30b15f8b90a54a563bc8d064fd455044f1fa939dc1fa4e47a7d5615f8f9bc9f13f2d2ae1ea7)
(k 7 13 0x16b47d9350d36419bc2ba9e31c2c13f4593242a8d9322f6b2470f3e4eeab09fa15117ca7207540953392d6c18fe914ae2e4fca34e5935ad4f8591710f33aae8b116878eef955a9c949f23a83ace4832b47cb252929457858a94d94e424429424c59287be47c9fa9514f4895a52c34a95ad568f))
(br 83
(br 105
(k 7 13 0x4096685b58d2214834b442902914aebe3b8ab252958a3a3a152da79bc1d485a46f93f4a4a5a888fe91379573f02cca967612868d35728e2e166b3c25214448f2a50d85859a1739244ad55c7c96837a5a45ca6468aa8e8f9430f)
(k 8 15 0x4c53937a473f304464a93786f479562333f1569f1fcef492be7ea120eef93f5563f4549fa9ac256a514fd8ca0b110330de7511937a4b3f1db4f408fd464ab414774fcb43b8408da7f3da161987f4f9e65149f56c3e4cef35a88b8fc772a40fe6f30646f941875494cd0774f5fa79a7c8b90958cf391be5571f1e648d0957cf34563e4153527ced96c3c2edfa859574650b84ade26b8f1fa7cd7c51dbec619ccd2ec734f83b4fd4ca8c9f9f80cc2b558de5d99ca33f82d6753e4de79a1449e0a7cac6849395583f4fc451e42c79a16931264de164dde6b509ca12832ee172d141848c27c90946e22988f32e9093e492a1a7ccf424ea5d049e8584a96d3c7ea1a5d6087c8ea88a1aa7d7d0b4e54766aae3e57c8a88cb048d9e8c2a7b314a61af311b7ca2a76a131f2f411c61a9cb61eb3))
(k 8 14 0x21296a075706d6096a398768facd28cfe0f4b538881947474beee47ef63b4f3ab8979e7578c9dc8a9f25a982182414996327084931308811cc6f20cd6b50ca7f1117e8fe4b5098ca8c2ad3196b05da414fd050c65fa869e682b3563172824250d3f56a64956414810ae3f2121147e6b2ac20b5791867238669b096abace224b4479491b6a6ab86f1b4f679d2c52cf3a487c3f479304f336a5a24eb54169323082c9d1912c73a0864c9c4bab82091c130bc673daacee1ac82992472ae062ae1e71f4b567a18f91829fc0d0924d2d9a8f38c9dc504a7c0cf347cf24352396c9e1ebb))))))
(br 89
(br 135
(br 91
(k 6 12 0x3fd093b496a06c322a425622a5da4112d55d4e55d058b986b9896a36c0c14f94569e2420f52153cf43e52b1ea07154a42a152c345cb1209db5f2520ea8b94f3b4b5fe819da6d)
(br 87
(k 7 14 0x45583414bb09ca5aa1cf54e4f46f5d851c6525768bb95bfc8c9528292a3a93247a2e25305464a35387e76bcca188bbcca3d0d7628c5d2548d76a7c7f9da94a8e29e849e5312048dc852e0e27925439155211fcce0a67f9ad4e152a729f472ee0a93)
(br 79
(k 7 13 0xc14c4930eea71568914e4183bbcd098f8afd5c9749d2649d298182d67a614c4cd4865a2bf5749ca7508769dca716a4b8f2a11825dabe2d52e53a4e9340c8f190d6a3884ac4791dc7d0f25d4b905285824f5055a9c4117209026f1f4f260879414a75a83a8d1f282982768061f88d1e5761e5094ba4e339054f636083309dd033b46f2f5467f)
(k 8 15 0xbb454c312a52962473b4428ff170fe769dc548bb265094144b0fe4b57676bfcde4951724b1f2124cbb41bc99a887784aec42632b17983d15f79aa62b06fa0aea948b1486124106746c84bcd5f3fe323f8b554a0c99498a94d449962768f449a2a30952769624b079498855899d564248b4b4854850561a5c63e0a76a1213d95ac6a1cb44ee862c48d2651e4ed465e92dfe28cb10e24642f1dd061dcdb3b28e4f4a3224de236ff1f11abd7984663ef32c4ed3e460b349ec15563cd0549d572be7f8ac3fd5f8c88dcecf355c6b5491a830e299498f33fc8f9ac949525ec1586a7))))
(br 91
(k 7 16 0x82c5ca724ced0fd4256276866c14a128d4e6f14e7e94f4ce2e8da2a76a12819fc94a06588a751e2e76a573f1392a521256cd19a90ac49329e8bc2d29829da14f9cb4cab84905424a333458a2a90a4a3ea12d315251cadfe27288a4285a6e94c15093b46992610ad3859daffaa89c93385c1509053aa53328c4182c9e8e750ff51d173b52e16276a5c555081bc5b3fd9a4bac4c129e0a9f)
(br 127
(br 105
(k 5 9 0x9b9133947a4e4bc2c1fc899b897152128b916b1)
(br 130
(k 6 10 0x53aa4c3ae727045e731940a8288888a9339575272862d64f2d53cf414d0a6099a4f8853588888f60a8f275dccc66a424da32b1)
(br 90
(k 7 15 0x2051a3ec654721257b064e52b3cc2a8c6bb14e8885629cee3191918d373f55e176554bcf446506478de318a73b95f83023d4e5518cea799515d9db754094a4fa8c498815d8ee798ea53879a4ca728d3ecd)
(br 140
(k 8 19 0x51932a71ac8fa4cb1424ed058e1e76abaa6a1c544ca2e45d213347e128a33354ebb24ea99177994619a892c6869f076a131f09676a78ed958224b1534998fd0c8f3cced0cd8fcaeee2c4cd0f34b563af8ff3b111214f3c3ad74f23f0b4fc2c4a31acf38f9772b16235d0d4e19a973b90342481a827991f56e9b3958c1bd1ebb4ae6e0ba578867d15e8b0ee99426ae2eced14f5bd579dab69f9529ccf62e8313261857bcc798ea6b0fd40a8ccd27d4e3cc791d49f58879e1c7755d3749e2a28c53986832be1676a845d9da25a79272a92167a26e932d6318ea9c95154de6bb42c84a563ccbaa749e428d)
(k 7 12 0x6b256af1e47ca6295a0c26e42989daf30af1fd4e2bd3e2c493242519dc3c8799e99a89186319272b1094cd02494a79d8b1225322224296298a4f3d8baec1861a856bd4ec99a187f2247751a7d2e0a34855e58a147927ceb2d)))))
(br 87
(k 7 14 0x7f46d4328c121bba6f194994269cec418834854e24d2e0eb1b15e8e465770b04b96a9312ebb29c29d46ed8cbcc3b6ae8da165e8bb1ac7f3f4f20f327d2e41aec7f284ed60cd34a83ac2c232f340932a711918c9b5abb54628c3aa36aa91f0b2ee0b17)
(k 8 16 0x959dd1128295bcc2d61751e972d6c102786661306833718285e1de719257090554bba0bce3296a123ccc305b4dc97a48ae779e9a66b2242ad0b0cef34bac47e92e50a6e6987ea0d39558832ee16a3b344648941a8e5d8176949fa6f15caa2850258c6444ad5e6a30a125cde3f8be23e47de63f9111da79cf4de8106f2aa654611f9cc452910655c254742d2b1d4f358857552608cf4710b9898288962b79274fe8e99ce4a7cac4fd6f37aee0a15682a17394acbb668f914614f3e63e9ea5cab7eb0666853d2f4b84cb41daa3a5a5a53840aed9a52cf2b51fa0eebb0eeed518612ecf24a8539dd9a588b13e4ed50c6449d195d91158c153f17)))))
(br 83
(br 93
(k 8 18 0x56a4e29aad0f0c350d0b26e5a87a56f712d19d2e5aa8c4148328ccd378a32acfe1568c8d7211193da8ccd8f8ab09fc2d1a619e61fa8955ade6f17ca19e71f7b8f7082d0d569194679ceca186d919472d06f51c7179a471f878879750545c20cdef71ad5e77051a3248982552b6a19fc6b428fa0ba0ab2d4243b42896c5e223381be931f1fd0f3ba8c1fe85a8c3bb0e5af708c9550b26d0a3ec152e21447de72114387bdc0564d575215950b05469232127b9468511715d46359ee775a8ff48c51ac7173dc1bd46829867ba1e7707e828eaaf41a0442a225786f3fc6d2bc7b214c3419052163b83d0c50a815a85543c8789e8ca23212d422e19c3de641986f72760adee4f5291d55e88c151aa9119879fe0d666c649b224ab8f8cd485053fc4dbde222431f3dcf31f8799868d0d6b50c32e8e6ab334ee9f)
(br 105
(br 84
(k 8 16 0x15d87a675744424d8159e1ea310f4988bcae22cd123306569ca163043056e9312b67a53112673b0564e50d2b578c14ae2e2d6afa14832533b2be1f0547ca4a3609e93122c323447a063e378a0c655b26d875793b2be1e06f3ba5659d860df19305031f5190f8ba0aa5bcc4e5028ba1e9586f19726ad647d1e817986f43c8bc7c8fc458614242912910c194a0a8bcac429430f2b56e23e88ab49b10620d123b936c149bdc56e3e8788fa04b70ee937b84a66ea7b3cf747e4309)
(br 69
(k 7 16 0x146589571724c15a2bc9c934ad0b20c9e1064f19a58cde2f3f07e3dc95a12752b4914dd6e8f044aad2b4b5175260a849fa91a1616282c5d2b4186b4cd0b052a4942b13e5e6cf099b351550d4f5b888ade2e7f0532268656926a69e6ab833eb694c1494aa3093cc2ad375ba4679a4ca18a67ca0a41509ada6f3b2b8398b6f73e4f30ee42aac58b3cda3e46b14f429423bbcd070f)
(br 59
(k 8 17 0x1091fc7c8f9bc8f8deab1198fbcc29f0b82adc66a4282b3c1c45a909824ed6b1bcf398c3c4ae0a3cd3f26ec59e72945461878abc3e2e2528cbcd091e646a2a84c84cd8f8cd3cc2ad0a9b235216788bcfc146f3424ad27a4e9f99b1f43f425723e47de6878ea43d7745e0a03f43de78f07ec342d171bdee1e71f43c6f518389823a86119d229366a0c30cf3518deb3956668c3828830271d63294bcc3ac84ad424cd8f853cdebf95b0b12d5ad0288c5dee4146b5b84e4de8fbde4e3cd172b4cd4152167d240f34b9751a418c2358ea3e982488ab25d9a0f3c7d6517112468512799a6f157117b8488a64b9bc6922448912b7519b44146b11f37a16a3408f343c48c151aaf)
(k 8 20 0x6195637a1448a243996e35cac5b4449b156a492288b342dd15446568c95e4da8c90a6a82a223e5050e699906f7ad90520af94247a3e539215113491f23eab95e9bbcc88adcc3c383f33c8f17c7360828cb11cca68e2566432b13de684c7d5313967cfcb712e142832154614a8535a5682c5c5d49ccce0b2713554c4f45de611e9fa8ccf7cc3e321e69730505234b526e858c31cccf9d89ba62a6cad19b282d5054ecc3a7ce4f3466928505191ec30fccf4296a90a8442dee8bc44a6052b3ea68c8362bcad6b2448306b428e641a4d230909fb674aca58faa628cb18b86f57d177bbcd36061304b58b99e6911f43de69f99e9322226c147ea12b14489308cc5546399225abcc5aa2296a43051ee8fa2e52c255a81))))
(br 91
(k 8 16 0x2441d553112568c91285025691c9caea1a929151936619dc4f936bd0236593aa96931263a9ec7f21e8f5482f525192568caa50a27c53608931cca310543ce63a8aa53488a98ed7fa8c730ea6093e28d0548d24eea119a4250515a8c8ad7c9facd0cd9992687bdd1633460a4d233b93943d7aab222508aa8d8ff425119083b8ae1fcf73f1268b8292142dee3fcaaa2226288cb5399e85324cea24cc31f53394c140854d95b052ae6687bdd228d)
(br 97
(br 81
(k 7 14 0x4b4f743c42af42149347d025e95211c9923c8125afd4881de3e7fc650f79847a32849547f9eefd33a5c3f5112a8850bdc64532a886609ee2b548b88ad7a3b83a9e6a93e4bd1473cd52a182a9bc753ce16773f43a95245de719a48811dd32a1)
(k 8 18 0x9a3fa0447de67fa84959fa1d83b1fb2b5e8da3cd5223efd3fc4195636a12f31476799d273ba5c0f6a942aa2348fa4f8a143d0655b043a9024fa444ad197e825cc12ac9f8ca8f1f798f387a4e4f0799fe8d1ec932a9062caa8a361213d3ba850f2b4834884c9dc83609ac4890a6087f8be4cade8f956771533f9b95f04849e53a7912cba7e4fa2e9bced8f0c14fa7f1f87845d0b3b902832870f0a64f8aad3c9f3b912919682897a36aa45b2ad5af7142468f310b3fd277ba2e913b89391a85c85414457a4ad170899c90b9092146974879312f5119c8524832987f4f3ce4256bdc3cdee93a1e2935d11375aa84f96546912cf49d0f9fc6d522327b92683245272643cd0a44a7688aa448a7d8305))
(br 85
(k 6 12 0x1dc8b4450b0711dc93569164f8c18784ca0c9f7eb3420c8d9ca1e26ea3c6d0f45d233b83891b57285494b4b52b5f210c8d26d3f0509722516b1)
(br 103
(br 88
(k 6 15 0x26ccd1cc13c6d48d191195056348cda8141a561fa8b15e9ba3f197995a9703ccda4190a8149cbd4b99b0f12e2c8de22d5e1169740c140f685295165ea849f)
(br 102
(k 7 15 0x378da5aad25b0f060c3d3338a5a4da0c24d1154ad40fa3acac892b64e39889304a15486f8c9362f50f41c141d51625c8341499568759cc2c0373b8de428863a8b34322ca69191949ca94fc8f4985e9c50b0e29aa328b11d06ff1fe2a4890c4715a92efd)
(k 8 17 0x2146108584879a72777e88d0c28136841cb50f2b57a970eea10ff42e3215e9350e1e91887c64e64daa421506c102a6be1dd2e256973066e37bce320834b982f3879424f10f49d2691a3e0f34e69225cae57a2cbd2984bcacf648d0b3cc2066e933b95a4d814d1f2b5e676ad4e604f8ca2e9582d0622aa8bcc9f1b4ad0c2184da459528888b2b4e29730422d26256a94f48d465e685a845e93e83909ac188c28581e91b50ee32b12e9b42d2790840abc98a430b26c33a87279c98125295d05490ea4fc4415e714990a479652bc8b2f529508ad4b91b212ae44a928889fa4c7325c8b0ceb739548833cc939528c9e6931cc8d9394ad0f3cca62350b3b8f3569ac458ee54879a2d2d2bf02335a80f6a126c89798b655e1ea922c9f2044dd3f45d362263285a0c3890a85ad58305)))
(k 8 18 0xa691a2567b235fa76cf50916b4b142b1111999462573d9193fa39630511913641cdc5aa6e572975b51a670b2961025526d6a2328150962f315b4b89309356a0cd60d67b2648b508933cd371dd1a5a82048b2a936b51fc45a852b518fd2050b26c205062d8de95c64a158846cacaaa7f4329a8ca6f3d2c60aff22e48df23fc9ebce422a479ca4afadb474dd4382895cd54322a3ce4296a1319589153b4cb91e90bcc7991c3d88e45cde7f51c3c26d021ecee5e812e37906aa91f4179a17191e6a10236f67779c3e422140eb192b5023b936b50ff0f1023da5621496a12f5460da7e8bd4ba048cc3ca158c7c409fe5a94610258a0c235895b4b141a2f051067ea5c3b8be308da3a8e2b51070b1065b1ac41a8c964d83ccee604a68d2043fa8c1e729134c18296a9b378534ac95aa4fd42c5aa6d26f7)))))))
(br 77
(br 91
(k 8 16 0x19abcc5c8bcfd2742cff06f458c64fa7e2b59e7f822caba3bdcff96876c9e33332a6a59fe859da3fe1293048a5a669d4892c60a8c90b3fd2ea309745884ac62e499fe2b50b3f4ff67c8c1d493859da5892924ced21649962849daff15e5093385a2a76c5c53d0b46d5e2bd26cf9c85e9159294c58c245891a8b3b55a0eb2315e679052c646116b142d471740e8f3720a469422724dd27378792151b051daa13a8cf1d458a2d093b55a20a76a06b78ef27057ace67a2e0a50af6f7a3850ac43fe0af73b53f4307551d3d26656a46cf4a496bdd2524cf2246cf1ee9340cc1244ed4683333c48a4c204f2b1122ed5084599a3d8f2b13b4f711e1e59e7b9daad11140d62115ee76a452f2b)
(br 103
(br 143
(k 6 12 0x4f4d37ea17570e68f1827b26eaba7e485474dcff0ab66be6823e64a07e3da56859f33d3362e6f024d9af95592148d1a215429922e9193e2497a5ad2946e43091829ca324b92aed)
(br 149
(k 7 14 0x14c7c92a19aec3fca67ba12aba0c09c8325d437fa52117294855f799f23dddaa11520f34b9e509588b2bfe4266c644651579a2e76a1323014b6545cdde637a4e848499425ea82f37ba2ed3152579821835714c69c6c8f8b8752342caa68da8e0d8c179a044b9a641c4479982ff24266a5a60a2f23458bb01b8ee2b9d6b63497a4aaa44bcb411739468f22ca4e5d952255172eb04df05)
(br 161
(k 7 16 0xbd2842b92e55aa45799a6d15e5db047f92345521798551b4ea484f749d764152346e821e6479773f999bc1bc8f7b8ee2b91a6989bace92a7ea7c2cff58d4720a9f8ae7fc8d06115484ee3fcfd4bc8cf7090bde8e7cccc2060a8cc2de649d3e8b12146962669ee079cddeecd509273e556991ee4aa2aed)
(k 8 18 0x1f35324c831da7f8aba3576a39e72322e4fe4699a36939e7190932bd5a4193346de6d3069bdc572b4975498248cd32b49f3049ca0e2e14d470f31b23c8da46608aef324641a8e9f4585b636abaa43bb3446deea3bcc668e6578fe8337c149991b48e8e9c976162848d382c5c19b654a62eb3cfd332be7ec6ec63dd1b90cb48b8ee27b170815490a6310a849da939c9161e59a9188ba123fbfda60ae6099b3364c9334d2358d570fd470792bd334162e45c6f265a3859ed0613277076916774b8774cda682d244ba4a769321dd0a1dcf945a849094269890d04fd4ce46484f78493206e9fa42cd92af4668631dc4f16d526990a93798f719a3c8f78494c8499a45212ed2655a214af29214e5a57a5c14ed6918ee8315e2a47f2bcde8bc157737))))
(br 105
(k 7 11 0x23e284204df1f47bcc7f13958cadb5a3eab9e63ce57172d6199263cc9ba9e49bdc3a8a22256a798df1f4788fbcc3d8911c4deb112241a247f4bbfc2067212e910f606d3ac5cbd37a0445c973789279a55620dc6f4996aaf)
(br 85
(k 7 14 0x12a751fc1647a4dcda3cac50508f3c92a19c471dc4d25c571fc3e4ce2ba4cde1d43c91eb10f293228b1254554c96b1f2821d47f8d83ac6cc618d269691785a962171b23cf39987997b8d91e8bd052d8f863e375f59d471de6ef7)
(br 87
(k 8 18 0x42cde774ccb125c339095051a91a5a50a0a5a86717a4f0cc3f40c2e3d9052d4ae2f5054b84cbb47f3bcdc3392e14c991bd763bcac25e462550b4549b8ee84c643ba8497379671e694a5c4aa3446a85da21250983232293242c3b9e43da8d6b1f085ce4fd9ea9622a84d9c76a2b3d52e460a158bf5154265a1f2ed5a8b1828b11da3fa0a589ec8320a9ec6c50a328596aa39b9352ec7f0a3c2cea76962a10912b4bb3190679a5c8d0c1445dab58f88d9fe79a5ca1414bb95c5c1c4c619a424b8ae18d3e8592622c8f94796a961c499429d4299466b29646d3e935a890976f311b495e6932b2aba8ec78ef0b3fc8d94717125499fe8b92d2cac14a55db6a872b828a1a56519065db3649bfc1fd164e4c62b91e2d54649c2e6ef7)
(k 6 13 0xcd27a4aa350511a54840ccd19828a69e68284d8b917929da813e42162e76a552e256486326f3b4a3ad449d1f054fbfc24c9912679a5a9f11a79a5d6a42d432869f25e0af7))))))
(br 143
(br 71
(br 97
(k 6 12 0x1ac5d8ed2ecad4a84dcdf2713c2aa125da5c449264bb4c4b9fd4649d371a67f2ec8325e42ff0772052e69a2212b1bc9c7745cd615641aec7334c5594297182854ab3c38a42484954ba6f0f)
(br 105
(k 6 12 0x224673cc830c6798dea3276798c6930ee1bc7d4b86f1f4b579925859fa84956cf0568ff9ccdd3f4ad2679a164babd0f0318dea1a8c8d24dfe949564cd4160c0df4f2264b292d5e6f7)
(br 103
(k 7 14 0x1119da06859e6b52c630672ed106a4c5c45d3e49d414dd524b8ee509193a9e454a5a5d030d9d3d1e5fa42911548a14f58295156a08f216d378c906153193890213eb525cab3f563177238884fa72ab608ff3cd42cd156132f342c7fa525da56b3cb4ab4ba4e0ff31a7a9749d3f4a66f2107b4b8bb4f919215212b52ab1)
(k 8 15 0x232ad88eb52ac8ba6e11b3745e32938818f6969064ca04ad15a954b88ca06cd10236a0654906a35abfc20d52093a7aa4b9db5430939d93eb5ac6a1d2d6a3fe6e96bdc50dee3d92e5582a4de8ca6ad384e0fa774f9b499799674249791c3c769ee25cf712e5090a635884a8fe6346821f39575da8acf52122e359fc488fab13d85a9421eeb531a1e8151845e32f340c8343d763e44b91a31aba1f5fa9505530a12a926e8b8bb4bc64a787bbccbbb9937a18bb3b52e775587ec8cff2be7f8818c8d62bb2eb990f2352156cdc1e4ab2b8fd7fbdd26af))))
(br 59
(br 103
(k 8 14 0x30454a2a286067fad440d11a8a3696d0485c5c8c9feed16a3e9da1e67ca847ec452e5d98618641247494f8ae34c214f65ea5d5e6b1fa3c8c6aeaaeaa4853e5423f4854083e932932bc9f1fa45608369831988a544196a4dd264c82d9fe81c64a934e82505170a0d45328bc64e240869ca4ff455420fa93204bb27d1726582127193fcfd88b344dde63cd871a618a5aa0a5c3fe5b471e73761866c65290977fa344ed4d8cbf50b4c8185a655a5a46ab496c2d11928a6ab52b51d2946e1321)
(k 8 14 0x8cc2494c0cf32725688ba8d4369a1e061a8c7eb5a373b0c369a1ef318f50de6959bcb598679c5d2ef70a1a8da6292369f5091ee6f12a9ba328ac5c7f07e132612254624cf679b0d2eff15150e8250d1b969e63dc7f1194ba46a33cdfe8b8c33cc7e92e5aa12451c42ae6f59c7d5d5e67c92384c3c0b94b12e768b90f7999af75da7c8b851d46b549517484ea102a34862a1828d20c819826b232a388a46616a31525594295768f314f799fa7d0f3908dea5c943dc2420d2a9e9e63dc5d76276c1a2ea31fe5dd0d1b1523b45dd0e1e7ebcdeeaf))
(br 47
(k 8 18 0x22e888633cd191b4a97fa5c3dc9f50a1628d6a3dd264b84aac49342da6af1e63fc44a7c16d3e6f4b89f1ed235aaec15af711d174fa6ec305a9822ba2e2d9cd3e618de698d32344961e969a72704f23cdd2627d76cf06322ec322e95bfd0f28d031867baed2e558de4ac3f91b471fa9995a40cf6a386e24c7b8ca7e31cdc3ccb14989697126f70a376a2a3f87b1b4bd12aab589ef170b13cced9e88e9590f7b9bd5e21e969faf751d171264b5eea38799ef4d115631ee2eaf28cab4f85d93caf1fa9591a3cda64ae8e6708d5793261c5c9f15d9e83)
(br 65
(br 103
(k 8 18 0x1a68ca54ad234284c12f59a232b59ea4c264958c8995aaec18c8d4aaac13321335098c895987198784fb356a30d2d1f5095eda618691a5a76a1281c64545f33534d0b12b30d3d6985d8c9f2f3b391906184932b124a950818ca1e5acf6ae42499103214f4bd25a9506b4f54f909095899a630b13347e5789527a44af6aa3b04ccbb197ea2a90a127c96a1ce5a9fc3a5c87a8650956919091f4c34f4b52adfa4851b4709e5d95e56ace224b112151de685a127cd9c76ded2e2548c98cab2bcdc4f9da859f25e869a14465fb11305834a9194a50b12f090614252ed360d6317)
(br 79
(k 6 10 0x12161c24ca187a5a5a888ad55af710f4bd1d170fa409625a8a9768f32541b9e60bac4a38b8fe234b50bca93f42d7068da1f2b1523fab5eeaf)
(k 8 20 0x8940976548fe5183f16c429472b2e303102aba4c0c6891fe2ed37f85e24e1e21295256ff45c8914f8dae68ba86f761a5c6f111b3aac2beab3cdeea389342cb54b896a82698969d946559e7672174b1e6f78b91746d679f9218189b8f3b3a067f9ef330a33cdf29c89560a2317182ed2d43fc3debea39ff673e87d9f891bce2e4d55d7696a2f02f3de2e228fa7691a5a8767a1625d8fe6728296a1ef740c27a068ba5c3b4799488b9da81ca52aac902a8a825e87ec5d670debb1473f7c93390cf6e61e681aae919fe1ff0958a5c1be465ad1c69c5c751434ba1ebb1fe3fe5a87bde5646c813e46b2ec42e7287cdc18d263b6163b4b5799fe9708d5d9da13cab9e69558c5e3218d2107b3197a671523697a4aa5c4a9e646c5ca33dd5aaf)))
(k 8 18 0x40c4f89f2332b79a8624a87c0d112f55a3cd3750cb531a5c33a2e1397a2d81e4ed1f49a2da7c2d52379a170345d2e731fa468ed2f44cb3484933214b8de49481c652d9385497a87a5e6e93033ad5173dc93a330f4f87b02c4626d819f2cf07c6f13c5b06779a069f08d1ec7d4f879c65f23192a4d4b84b9340952eff0974fc3cfebb26e7b89f25abd2a45e891264bd27e060e455198c63b493569ec3f51981a8631aed2e0c68ba16a30937ea073d3dd6a2049542c339ed42af05065627a2ef324c2f6631f5173355a2546d339e6ff4b8286ff56a56859fa79a5d9e25687c8ccf117569178cbfd0b081554828ca56fd57b4c11250bdd4745c40a8d3e678f6c3)))))
(br 149
(br 65
(k 8 18 0x2041faee637fa5d471bc7f83fd527ea4d1ea38def708f1bdfe7bc5c879dc0ce918a6951ec79267058ba8e4f44bb06637f905244de25d674dc0f631cb66a8d9428ca0b170cf0f5893727c06333aee6eff3cd47498f33fcc113e4a9425d9268d2767fa86102c1829479baa429f3b45e5a79bf5eeaf047bcdee49a1ed322a768ed7f93e3ba2ec32ceac9fe9e96a66915334b1079509324f99a5d92343d2e25cae43d0521f577bd0ce225ced0a8d05093b9daff2cf4f4fc99a1287d5c9c933424b57992d18caf3720b178c8c11234650f3fcee2bd7b9b8d62bc8445d8242c1487aca31a5a5092d43c693b686f714d1b48b60a551a1214ed094bcdc2f4854b95caf19c61c3c5284a9f2a12b4a549bdc4a9154252e61c5da6cf)
(br 71
(br 105
(k 6 16 0x60d5d2d829423e4ada6a229aa769189da5d3f79a12cf122568ea4b4a1282930aba4ccf29678b73e4939d96529e49cede6f70f74556f0f252af)
(br 87
(k 6 11 0x298fab719e529e96b0f16e5496d8296a1d4b745946f708b4b9fa2d922116b71c4f2b10950fe469984e66eff819373dd26bb)
(k 8 16 0x49c3bd4c41526416669185ad44ed1db5309c1e4af33938b524f0533bfc0db23265334f8a717049a361e3c8995aa868bbdc25a5b2142c5024ac0dfe8b9ee9721e818299e416d22878e6972856243c63153191cc48ac5da21e6921463285ee21e91a6692a0aa90facd1da22a8526b703ba069f24d6a5d4794660a7e8814ba8c285152dd3725e1e2d46f2149744450bb5fe1234fa1ebb4a4a18bb0c27c954584fb34fa8b83cc77499025baa4de1e46d1264863282a06a91ee529865b93248d054fb0454a151a0b26702d9e69327e6616e37afaa4c32148b0b691a2ecd2654248d3340c81a64408ee3c952568f75ce6649ebe4ca4c8b1e64164649ebe9f09f82b0d6a26a3ca068496279ab42f04accc6d318e22a47118d0379a2c4ee0638a46bb0a12e92a5db0d2ecf)))
(k 8 20 0x828a387953bba7d230952ec9f3dd528a882c3cf74dd6a126a927cf72d4792ee12cf0b55949567b4c454cf8491976adc8b8973048514c232a92d4753795740d2e3ce469320688aed9e5184fa465aa0acf12eff28d860c33e542426ae88b3da633c49ea3155b8c1244a32ec43d765b9527f84ba7c67214bb2dc7967c2425d23223793b509679fa69ad45490a5a93e938b533dfec3ba9049d8a348d7787a2e2d5867984554fbab423ac3cff21e37bb56e1034446148516a92b4bb27d9e570819e67b4b87b27c4fbdc819eecf5d891b3d2719eff2d586698d328c3cbb56e6d1213dcb53349367a4e7e8c651a640f68298c538b90316e950ae178c27911979827ace975ccb5819ec40d524596e6b0ad19d2e630a94660a8492381aec8a897829e684b4d9e176948de31d0d5746c50e429cbcdee4dd46af)))
(br 71
(br 155
(br 91
(k 6 12 0x50a2ea7abccd1051d43a9fe4cd1730e0b39226164e5da25c8958a44548d24995e1566922d2311644957032bd2e40caf25ced2acc34684259e85bfda6ad2ea61848676ff45cf98a881cf5da24d630f)
(br 103
(k 7 14 0x165604cd55c4152a36b0a410977ba468b94c34d56509621fe29a2d7b4fc4759c55926f72c71741ce418430d0491c84813b9861ee811dc7f11a2d9a6a949ab42a48510cc61b84e334ee0ba5a9f3192927ba16772463b912851ee85ced2e61bcc24c4e2d8aba2b233dcee0a73320e2ebb)
(k 8 19 0x8d14676485e64f60a8b92e4c8f30fe339063da5493165051e46f58899204b52341098c9848142d065496a9356bfc1fa5493d263790a16b0b58d533cc973bbdc3f6c64e4ed3f666a993d416465054d212829328baeced42c3b48d25d2a9096a82ab445cfd4e49cbb6327ccf4777f8a188ca5aaca0b394960620d163b4eeff45e1e0ad1dd165dbfc6316a87a4deeaf08ccf50b7f835a0a41bfe06498ee2164b9ddee0eb0b43cf71ee935783c8c648906af5894aa307720d0f0ef277ba2e818819265754c9ca4aa5a0b172a63bbdd5eab15610256e3c519565785a6614a56925a6bdc2055b1509151a2418d0b9c95a509d4f3234931edfe4ed3d0aef34a40eef7baa4c2baae1e232ad8fe3ba1e2d51985bfd5ed312d42576769164e4ad206b53042b49152d0f45d4690c545aaeced415fec3)))
(k 8 16 0x48d031a6b715e6999e232299312c55acf3cc9128cc32bd2e26682916619a69109748e1669884dfd71a6ab4589da9f5bbfc26705285627694d20642a4696aec88aa69da52769fb390ed4b55691a7d9e28d1534ccf7fc9ca08b730c45534a37ca7298a0679a4213d91aa6851dd033cc6f0ee81a7c3cd05b3aaeaf5d837add0958860a069cc9d2576c3c96aae12234d5a96adccf27ca32ee4e15a46942b727c50bcc06d6e79b4caf9987158d2516e2dd3f2d1e6379a65bc861e1253baec49502aba66af19e9f94657cb459d774b2de16f7))
(br 103
(k 8 16 0x792b4a52acc32ec1674a94c3aa350b3192627abc232812f61e7c885224ad2bcbd2048ad9c849092ec8cc643d232c6f648d0b0f91c8d73d091ac65292a245095e7caf696c650f45a5c16279a5d3f2acd2286799868b2550a1fe87a5d7a5701fd276b50c9766855d1e0a76a121e429a54ad2866991684a5c69a4c45b0dfe21e9730de61e4265fa95416461b45db3496c1479859dcb19a616a6f9985b4ff42e6669986535ed63bf894a4a5ddcc7f8de31955859dcada1885a1e92a5c94b16b9a1e9379bdc7ca728cafe568ff3f4f91866b9e9192b53d0fd6242e0b17)
(k 7 16 0x54926c328410a36c0dfe8b90b3fdee0f73cc932ef1e42d16ff31ebdace8d9327f45c465170f6194642cf324210af71ad0b4598f3bbfd1b45d6f69a5c34a5aab14682a429e97142c76a17391dabb8c8ed1fcee51cad2d33920b250753ca0a285627b27b1b0ff3fa16a38b83b9e47b1da589768baac9387855a7b1b129a39da8b13d8dcec5598d0b3fc50cde18dfe2e747559dc49ab5eeaf))))))))))
(br 89
(br 134
(br 124
(br 127
(k 8 14 0x445767543c87bb51534c8a92d25aad286836394347d7a5d8892b55734d1e454a742d2b5b8859dab54ad1f10abb2b4bd518bd2b45d9db31444812852b590f2568af3f4b8a222949f2dd0a7e8a798cb463d05422e298aec8a8fa54ab496d56322f45e94a5795261c5415ea58b8a553aec46552ed8790f58d392730b3b5a73d15a5e8a0a6e815a8695483a93f51504a98c89ad05612c2baaeca78784f97a38a24446730b69982cd)
(br 135
(br 91
(k 6 11 0x14329454ed0cd2a45b304563348a25696952a11c62a1822b089946a12f4cd33c565230460a36a176d7c302a1769153f97a186c13352641)
(k 8 16 0x44a5298b34d32d4c114745ca160986ed19a1e5063041fcd68e93a4c5a80df7d51eb64ac5d093b4b520843d1cf345d32bb16a50982619312d59a2d4c33045e986558d2cd2a42162e305567998651d7a2baf851a1c4399b1519a45142ab23633a4c60a2af30a9669e6c327a13d3088f51a1e77371121bcc33f84922d5246d1c60898d6d3b51ca59ea0b17418bb2a5191c532a710a20c935486149d6a4a9298285492ab89c453cc48aa059a2d4ad5d88f9446120c45e4ea15e82faecc329d054ca5c28481768fe5388fa52a94b67a2a5298289bca547253134153d1528ca9c50bb58221c4f54ea18a895a1c9745d3d5651311e4394e4ba54548f2ad5d84393ea1698ac9268d34d7aaf))
(br 143
(k 8 16 0x17a97334c112ebb2d4ed0c32acb510e4baec85a8eb2119504716092e7d17b59294a99e8b5041c6636a92ac13eab4292ac1668c12d46096a409433789a9c2368aa7aa92b54b2663229c54bb5422656a284d609cd1e6e96a844dd2653c65822d57a22e7992e56a17195dabc318ad15a5599ed651efe1c4fd18eae2ee864787e99c5697649a16a3a4f5708349a5a52a3c2b61743112294e2112b5466220834994ab5126c350d650e25a7e92d9ca84bb2b430ca7acaa441a5a8ca8ec19e9270b5449771707ea866f0b2ae26222b54b4a52ad9ac7)
(br 147
(k 7 12 0xa5aed130675e8ea53d2b9689cc151b4ad2e4b5135584fd3d2b6992b8c976a712b4a90b448be3592657cab3f8a742c4b97c7f52e8e225512049341421582a74f92d12e54c555ab7056e731b55d433783ca84cd3f91e1527f225570fe47c555a2b72d17c7f22f1941576c7)
(k 8 18 0x10511550a6213d4543d34ebe1dc9b57896a120a66cc4c19c8a122a669fc8f4c55b0b15f2be8f85bcc7989cca5154ce9e2dd1e0ceab9830b29d5f1314b43a9e668750f3af8ea569fd1315a8f8594f5bd764f5da30cab4ac4abcc3052a418fd89a0a2a59a2ae5e94b3d17a549830527254b3513af909226f32eede6f18613da499c4f4de55d3d3344e721468da166f2ad0644de62048cbccc3b79767f061418ea798c12a50a2d94f88a3d4e34cbd17a752267994651c5491f3110aa59ea9c2854e2a68f2907fa5a7b150a131d069c92a56bb44b4c13f63289a0abb578d34ac60895224b566a9c608cd4ba268296abb142b9a9e10b0960a7a5da32ed4f8526729512a248f266a245f1ac52d3d4469e99a267f10530469b354e2264ab4dda9f1561e4cd85a1276ab56f17)))))
(br 96
(br 93
(k 8 13 0xaf224ff1328b8fa84a5484aaa909fe710778994641c77578a328276df50e4ed1e8b83ec85fe1274123c9f282994951724266bfcf30f29c4990e6687d4246f45d2157857a1c85c5d4e093838ee53cec8398c6f45e1e830a623c36c9422a9cde4690641d0f3fc4ca264a4a19e6af4b4de29caf41cc44fa0e2994ecd32811f337fa1e4f9bc530329bd1320e628ea648205e91a479bc8398a649c9e445d3e8394e4c622892681b5333108545e3a169e48329d2b05)
(br 133
(k 8 16 0x41d732bcff0afa58d652d4689ad423e96578af37c147fa3ed324e5ba2647c69c4412b19508f25a96b5760b3f4860e34dda818b723caf053cdcc744caf8b8b723d5f93c1469956ed9c9072f289a0f051039ccdc93a3f2da399c30e5a94a325aa0e2733d46c9cc65214b63e4dc27b1d4b51b4666ea1a0e90d7c105989bcca1caae2aca12fcfd8e2d44996a53943191194a60f0557bcc1f8e6618a1214de1581867290a5af33f63e10434cb56119479c6505578ed232b8a9d1e29d210ed296699525ad5d829055899aa79fa431d11122d3b9fa3c16a88dad43538f29bd1e0e83)
(br 118
(k 8 14 0x929431f2dc2c5122c61294c1c4d4b78493250883b1d1747ca13fde69586523d1708538a9ca12bd062848f3cd2b46cdc29c9f24cfe50ce28195e112b2a9caf54851a43091a4991464c9f421e9689a7a8911f849c51a47d03112ad8feb711258932a723694aa22ec1d5603d234d242aa416e858e913b68fb2908eca50b4150c3c2129f31ce2509362869aca5394c67a52d0f23546252a0c3d1789ad487a969b887a9d3752c8f4867629e9fa498e28d3b43e3e1430f21244a7dfed3)
(br 88
(k 8 14 0x41c8f53cf345cff0fe19aa91fd4e45d1e1fc84a1e2fa7cc70a749a1c84c5c63bce328311d45ada3493214e43d031056e670824b3fc41e528c8892f4999888b94e8966a7c7f8c743e071d378f31329f07f5393f0f15238a331741c148ba0a5050508e3a47e1e22423e0e829e6106691ccf3449c4473f499539190e239c244d0de792645e8da26a06278b63c90a87a253e107aaa228288b2662e4168e830fe2395225c7422cfe2fbcd8eab1fe8f884c5d2741d1d47cce16f2916f0747cff8790f222a8c5c99ab70947c47e2e88bf45196eff4f863109414634462e43a7d06d3)
(br 83
(br 158
(k 7 16 0x9f66a42851c4b525445c932dd4221ea14b52a492522d495aa963878852d48122e958ec65491a65b86543c9f1fd0e2e92a891068e9298796a6909320487419a68baa4654a99ca225944ae2e93a1f3954409a1885a2f4cd132d9893e2d3314e4aa2f4954ee3b05139449024a539a188fa5a8da2f6b554b5ca6322530f9abcc335312dd2794a2eaa889253310e469b3656061b5a964662e9a9f53179952fd)
(k 8 19 0x23b6b2d68bb3469c452105ac5caf26a54c4c959ca42f32229abf4a39270918737abe9b96aff08ecfe3296a1e5496e6981ca14691b47d5582a5865b93e8ea84a1aacd390893096a253e33c1caf4ad130939d907a39070f24ec724e27e85254a9838b76861e4fe0441d06879a79b0ada6f3b8ea5719828ab2d50509bafe872569689828526a982c3c4168687aa28ec849acb5e62a45b9a621e8faacb534e27750b5baa8c69c8495848a5aeaabd8d07484b719a84c5d271172de326996b2b29690bcdfb290a13796a6996e6184142b619269dc1d1347c4153f34caf43a271741895a2684c5cb70d32747e72156cd4c496888b354b8c96b0700de4b428fecd0dc87155124cc148bc253e4ecaf31c94cad0947e3a0b5c3a7dff33))
(k 8 17 0x12d2b069b3443e331d9aa124a5090f23b90e5199a50c6541b5909a3a229f05aa8495264c341b1c4f9e6ff1252d509ab92524b0527c46a3a2dc256e31e8751d5e6386f041ced1e79c0d1328f0f11661ade6e1863eadcfd31e4e4b4a0d242693551d0679cdc465371f586aea5a9513720cb72367e26c41a6f194291d2ad3743e4e11e4ca0d5305087b16cac0c8549cfa415414dc9bd263a84c860e16a92c752b1092d4fd465069588cc0d134263ac743c16b1d4860e9f2bc94a727e99b3501a4fa4acf52157bcc5aa831126e5abfe3e93))))))
(br 88
(br 93
(k 8 15 0xae33a4d172142b830a4ca31b4791cd0eff1268b9fc7f95ac7090a1ccd838cd45cf207ea18be29848612651724245d092660e41e56ff0829087e9d54151d2950e131f0fd07c6d1e5fe9393e5f1093c9fa9b2329491237b365a970ed3cca94387e21d17093478563fa0d277f88cc5d074f84d54330879d0d472f91925c2417e128e8dea7a2e11263259e48bb352f0f1fe8790f1294992ac71135d3e89327f0b0f29b4b53204d66a5b118b845d1e652555305)
(br 94
(k 7 15 0x4cccd28c994244265a42da645d0914cfe19b1d4ac93378d32664a95a989128b0ea6f0f3172643f65b097f8226127f87a5c334fd8889a9be1228679a4251cb5057f869c2469a4f21879112641365241a42cd83a7c3292e06534892449fd9a4a62a25e12334a37e8ff42d05224e2a7)
(br 102
(br 148
(k 7 12 0xd234c6d294a95394734d2b27e2f072665bc0c52bcc8f88593f073f54e1bc34a0629c1cc7998829a6958d333adcf331d16465414b4f343e2e8928e85a2e798f34f9174cc9990e4b94a8383a1e049224ff07112fd53a8445c41a1e7f8390f818937987f46616222b5ae3197e89bc1d194d8449395d4f30522d6e7d)
(k 8 19 0x52cb496a96699e469d2428eba9e4ad576670525a5243f8c6691173fd2732ab6299260a7ece441d41698654ae0aa914e4ee2e2b5391f49bab7170a53592d4ba9dfea09274c5377ea06444b70714eca18bbf493b1d1b40c45d115686129d3f0799829d5b5853d20cfa38a0f114d51d22e4ae5a53a4eff1a74140e3e3fd55053c1cffaaa0c81c7423a0a8fce61641c4dd1fa094f4589f53bfe2b1926653ae2568bea228fbfcf30c782a5a2ad053ce86938c61ff392b51d698d35bd244de9e474b7142ff53d64d247d534f5410e483c144e54f0b8c90513463aac0873ad04833788753c6c0caa0c44de53b4c1d60e26a2d5321))
(br 99
(br 132
(k 6 8 0x34d4125d0315a79a6a3f5563fcb73ce323fc25dff1f6992c1a63e49a066557b2ac9707a559fb218c91712a52c7da661)
(k 8 18 0x13f53d1f3b44f5e6769fb371073c95223e9dce5fad310b34c969384a42d274283fd270dc531bcd26540c32a149554c14859a67ea7b2d20a21683cfc9b9a71f12b41e0a8f25827eba9a6859ca842854b2d4846941496aea9ca6a25dfa792a67a2a479a061faa183a573725c8a9fad33092d0eab0c14fd41e4f29096ce62a3fd0b3c90354883a3e7fc543fe56fd286479e681ce47f93779c84549fa8ad2cc24852d1373fe428d83e94a8bbf6a29694f4852d46e2af31fe8291f20d338bce48aaea96ab48fab6aba06a8c767a4cd1793c641a683548f24b41e65a54cad473f539ac869957593b43395682ce7024b4ed554673f6da1db391059caa494bf66222f391d434cde83184ed22efd20850bf50341d4752876b4c81a0e7fa63198e8969e55b11))
(k 8 19 0x3fc3794e769faa111d6042d5b53142a5b0503a8ce694c65a8d81a52a2fa3696ce63212b53cff23d0a56a2d413b64220e8bca5218a849aa681e54839337fa2f2d045b9919259128528e121a56d1bc8ba331d0e256c24f245c509d49f7ea5c464d245d871a50b3b5074a41379faaa2f94aff29d3341673192564fc550a25a569a45b9088ea1e691338c92d95a0e2530f3fc961d5468584845bfc89a152941c8ba531506b25ca342c24f22127523227e52216131741dfad305d20e7fb4ceaa3825a071d1060a0f2a3c244ba0a328f33b0d24a8ca9340e1ea9)))))
(br 76
(k 8 17 0x3ab1d073fc8eb2a988ea56aec41d5e619db0f08aa4ced63aaca889590820cc265474954989553a0a0f2932143ca4282b1c328b68f90a6f095485054984ad66068f12aa7117414f223c6f46abd760cab592a9312aa761c641ac87538a74ba0a21c9f2bd6a16a82ca5153fc3f12a82a5296a2aa70832b4f35a9fa89639daa12f44ecf3584a7454798c8895aaaa4565a1ff1fa08ab14f190ff8cbb6424a51729e2647c4ad0e51912fd4d495a9650e425383ea15463cd03061438fa51912a715e8fa06950c27e9c51a24d1741c644191a185135d485129439e41c4f21c50e9757821e0e7923297499354a65a0a8ca4a343b26a1cec938fc3c24c8540d0e2150327d4618f5b3b50343e26b55d8612b48925244ad494845e6294aec8946a3f0f5e894a0e9329c31d1a559129521e8c95656c858709)
(br 84
(br 132
(k 8 12 0x8b956698ed455fe751a6ad043a267111d2b6772176846cec9353c3c21e2e7fa0e55ad44acc22b5773ce6eb0aaa20c106615fdda8a9c682504d30f376c64a7908252ab389d5252dcd389b1c4994e1d4f31fd0f5d512568972acad60c714aa6210679bb5331da8fc3c5ba3431caf43cb776ab4ab90b0ca5885518ca9094e4a883bfca311f6b296408c7174188345cff06b4392b7fa2e89abc41c8757aca13b47cddfe931299dc7e1e2a2529035910e7994f4b44d6abb)
(br 136
(k 8 16 0x11f14e7682b4fd23d03639e44330e96b520655847ced63a1c8b9fe8391e951e4a30329c4a153a52cd4191d5f5514c55913985b35695690745cab24e7fadc53ad4af3ac6415fada324ce0e758588ec2d2b2dd4e15f1f76b4c1a53183a4e1d5650eb2b075a3a722865689ca434a633d272a38a43516b4a4ea26675a8aaa2b2c0d767a712554e0b794a622d4495b0512a4f4af52c3fe3a52a2f511e5067e8131c3ae656c654b43a273f1fe839e56a224ad16a57cc60abb)
(br 140
(br 93
(k 7 13 0x5715502b527717565353b50f04990a8728c40c156a12149a0cb516dda093439c465378feff0612a92a11aed3fc834393749d173fcde20d05235261c5212554ac70309e487254fd5d5058b9371c4de25481485daaf030954190b5595551a3a85544881438873892aa7)
(k 8 18 0x47d1b53c41d269092a3fc3c418934ba6e23b51485153ce0e10e4aa43073cc7f87a2eaf20e57879a2eaf4a8d682bfc654184438f515508ca214e2af0c48290cd21a5414a487a2f3b596620f35091287414508a11430f9fb53212a850912872a244c149510e3aa70218ae44a1d057f8ed4154e55b4c0ea6f8388f8a28922d1730ca511fa0a9e9342dfe1414994a45bfc7f45d334a49747813f23ce2551b46943a0c438d27524d0f53b34499da2731f4acab30d3b45c4a5268ba6a76a3b0746c2d5268b9da8f4188bc2ca73b51520e85c8505798225da87121505da4aa355ac70cd38a7250890942695b4cd22493a528acad5541c49d073fea29890a3fd429c9031d3a834dfeed4552911637c0e1e103459870b12a25cd3254d28ebb55ab7))
(k 7 17 0xa0b1cb71490f60e7f9e6a70f353c7c3499a56c54ed01c5069c9e68e8cb411e71542d8e47894a16769d56eab1e68391f20e8dbcd4e7f853d453f253070ff8a9e51b5b881a4d1b1fd9b0f18e0a176addfe8399a31d4ed31413ccb7388ca458c322d422730f49d0752441e8e1d67295a3b3353829d4f3a8d356c9d432bc5b8f351c83a495e56c1e170520e50d073cd31468f229c79255252b60abb))))
(br 140
(k 8 20 0x43d4e873fc9f1179c8a52ad4e94a5a14e43bfd2942e2a0f320e7a55879bfe42a77e96a3c92b2828aa524a4ff79bf4691e43fd06b520f33498ff27b1547c3fe3e4f62a8329e456835929d12c7031e0a4a8e427682abc971cc854e9691225c8b052a9d290e4c2af8a81bc3f63a1e7fa254b4156a3fc214739e92eba892438f390a9dfac313e55a664ac94a2e9f20c4f412485b1b1aaaca496aa2c6c453e27c8b9a63a2b2c7ca61f0712d30ca527e7a2be35a1e2aff4154e2faa70a73fe7e81c7404753a0dff392b6162164a6829994f5746d6b4989f43c41e3a959fe43a1e414ff1fd3ea7094b0c87839267e93b21c9da727ec7c9310f157fa0a15728ebeff41c4185a0d12cd08bce43eab61649a5230ca74a50b31e2a2548929dfab720e097295e65ba172134ca32250a544ff34d1528d6aed)
(k 6 12 0x9fb1c9f2dc9e8d33f429ad512334d209269b34b51a6fd41652a70225faa1936add2cff5a84f956fd3fda71f18e8388657a0627244ab47f95e83969562b4b5214cd16a484f31d4e48fbf5a70b16aed)))))))
(br 132
(br 86
(k 8 18 0xf25a92e9d454ed08325c4b2d4551fe76a36321c44b96b31505212d2819a89712457a1e862d4af4daec1e53a49b0c46a1e4daf4d304091d5e478996387f92661984814696e23c7915ef330cb787888add474b889b1c975a87347da6a90f346576a88997692645c932928bbcced51c6b0613cadc9f34cbda5845ea2baa96bb176892742069298bb52a1768da56ed0bd4ade65bc5626f125e3ca624849504dad50e2dc9f89c552602d66a8fd2e62ac877236328704de051757a0713255dac907947841a3c691e6328797f26b0f0931fa874f04d1c4aa3ca252e2ac1b4caa5a978c911559a4f111955c0c4d6387fc7d112ada64f80533b34a061851110f314643492688c565a87a5c22e8accd2da4a3249bc44452e4592ad35b86d018e227315519184e209a6d4aa5c8f92a52936d31e592286879492548e189129727d7ab1)
(br 140
(br 153
(k 7 14 0x4b53b9ab3e57a3eb594a76c5c23ec10deb78ba7ca98d22969baa31754cc31414692aa9cd53b76b244fe9213b4794e872bc25d978fad29fa7e2ebb1821ad632bc4395e831fa96d2c20c8958a4aa191a975d9251fa96a3e8aa35932f)
(br 138
(k 6 12 0x9dcbcb104b5331330de65889dbcc1c53258cbcff5d879a5f672dd3b5f54d4b5933502c54b53dda4e8f33b5d8bb2c4c379d244396303)
(k 8 16 0x1fe2cb4b8babc3fd2a53a6f3b02c4814995f691de3a4be4a7ed2490a4b031069b8a9506922ac8d176549125bbc48e86120ca95d90a9916f5950a40b252a5053b26eb6cfc9f9355bd2d7525a9da6f2f08d214936552a55edb670992ae4ab24ca7f94e5bc5c44932b496f49438408e2b52a4978f34b66a4b5879f8af60c9f8baecb78982a93b6954cb732461095648ce1934b2cb1b193579a8c72dcbb27e7e2ad5325cb7a4a4c0d2954fc7130889b4cb464882448fa32887a7e615244ada4835da1562ed276296a8cbc792a43b69a192873b479a5db438ac62e45e06195459091740d212a2a2aaa4ed173b67e81a424765e4be624d93f4bedb950329febb8b926535172265e76a352a2c4ed564c33fd2153834e3ac130cbb16b564eda5a42474bb979de931f)))
(br 146
(k 8 17 0x49aa43c55281264c12d4325519aaba90902789820f2c9305262654e8d16a6996f2d12f948a9294b543d7653c744a66a1765bc3d529693b609132d4c3305e29d1a64ae1e08fe462247e5e8d0b7b69a72d0bba59299bc74bd0d36092e7994a54d650e2ca8197b2913351de3111532f0bd87a673534c40e537b898889e243d3a43d378eaa4bd3ca24a5a2630576538bb2645d8b52c88ac93c90f03cea26130576c934e427d1fe7888311a4ea26f125c88926c926d2da384ebc52d2f4ff4bcd39994b63488a764dbc440e5f2d28f0f34e3e28aa3c3cd332498879d15477899269c4c2f61e305a55ed9269cbe5295)
(k 8 16 0x2c48f0975886b2d1e4a930495845edb33a28ed5444b8fa6e4cd513b5539a89f8d97f96bc40968528ebd58aa217f3a9bc632ae3ed32525d91f699358788f95238c44f30549d446dc45dcdd6a2ee1e69cbd0e4bd4725e4793e32aacd31475eaae96c3c76a5af18991112cfd09f6098e79aac2f506d325b0f5884104d6272960a3f0f11353a3ed32d48fa965d9fa9add451d1f879a7212262a294cd441485768f815f13a5a6e990aa8d76b240a7a791239aad82639763fcb72ac9b698a796e931cc9b27c1f44592b109f1e694d0cd389bc4fa2f422e8fa5cc720cfd2dd632d3044b5da88a528f8fe4987f47d110ed9a8fe4daed0a2c52145d354a55d47d8247d1154b2496a424bd4d94aa28fc3c6396e1e6b5a8f1347d91a2aea45d3b9697b43e6aa5bc412e8531c692dcbd43d6253b4d2b31))))
(br 118
(br 96
(br 80
(k 8 16 0x42d0f29238a7caf26e419fe2a54e23a94aa55123efd25aa0a232fa4892a7e066b1fe50497a7aa489639ca4f119222875a4a7c78952ff3890b444fd25a5aa6e78a1e1cd3f3f078aab59475527ecad1711d4ae625485b9537588d2d4e0eaa9418a891b7b0bdd143d3aaa50b92a1c4c992222a08a5c46b2892629913e5bca6ba07f27e22893242be9f4dca48a9281cc9e3fadc1cc854d92d3c4fe5ba7c3fabc4494197a16649e29ebf6920fe8719287adc859e6af54c4c87a568b9867ea1610e650fe852353e549fecd)
(k 8 15 0x2ae269ea5f290c9398ba7ec751113b505355a5e28ba1eac89b0f153a6e8998f350a744c63492a6528e8559e2592044ade25ad24a98892d1cc88ac449a1c44d495c50aae99a266969994907466d765ac92bac4877a491f4f5139486720d0b13da0c4dfaf10ab22d1e324671d4a7439fe638d6b598a247886d46878b352f4e82ac8db88aba4adc155e266aa4234452ac65276d221c52e9246b35e3352230b449451e2559922ad1acd0c929cab44cf4fb25))
(br 136
(k 8 17 0x19a2494b5d4953d2d4ad12d5d98687c646396a4ea26890bb7896a97a321a4acd151d226b5186ab3348c892add2b2eca531de25a956319f9132ba78a548c91acd4e88c93d05aad44de2b72d4cd458833c44ac3c9757aa44f91f2ac57cfc4bcad034388ca5c8ca7e5e214a94a87f42d17061c64ab4b63a4ee1e8b8f15451795a9c5454343e5213fbacf55127f1d22f2d8ca7d9a464f125c4acd68787f4aa756ea11423c52d4b95220cab3c4ad4aca56384767e99a1f194c52d668930690b6768b99a8f43c334f14b63224a5d76b1)
(br 120
(br 88
(k 6 10 0x66a268da6b3d1f5152164f935878693cd8e1354fcca930d2975d88543d6f191360a78ba7d0f8c9fa5ba2aa116e959928f98e26a06ad)
(br 102
(k 8 15 0x468724d906a8846d3e41bf4428fa8d5392f294945647f3ce5a9492e859a44b9710b1cb551a4853dc5491fe7f290e425e5a8dbfd3e87c6445d35a48a221427cb79ea62950a746ad4a5286a194858d3e41ca5fa40ca491a63cd4b7928a72952931c4ce2e284a5948c6d25351ca7c65c7747e6b0f8ca241646d4489b25e4a27e8fa149aaa34911346e7b2d27ea4a2e11b7d9589aa1653311172dd3b968fe8fa07254a84d9fb295ab2412ac9196624d53da4864c5cb4a9335193519291b45dfa81)
(k 8 16 0x3cd4e4fa6225d12b5494494ba428c72dd12a91f4a88552ed815663264a62ad15e4f96ea10a50fa995790a5a9522d4a9539125090f3256e08329d5e4ba848921e44906a92b456a4ac90b5234e23e95abb0c9549421532556ade7a15e5494a56a9319081abc9f25d4256b0c40d525694ab7292c9aca1c495297991795a7a4655a4952d14a4ec653d0d2269268195e2349213f988d7192b6b29911e20d5e8188d49aa57646d252949f2b56e26297057348e6a59b47f214bb024eba96d667a988fb294959295252578fa7ea5a929524a827c6625c5c45e96afa5287a6e96bcc9ba4c2befa47acf0b5d8a92070f3249f4b56f13)))
(br 88
(k 7 16 0xcdb4aa33115b153f4a90891c47d3259a19287d44831858d5a4594555207fceea2951c53a25d532dca4a6a30c54a99538aad244aa420d8e5b9764bbf526454fd0c2cd8f93d27aa727a951f44b0cd4b906334833f4313e8a4ced0f2dccd3292b690c71b4cd328fa25a9731cab4a984a94281fcb2a4b34b710f5ba754319)
(br 100
(k 8 15 0x2c2081a9255a8aa64a899c4556ba968821531d8a9fa3f44aa2692a924d9fa9f3cca9668a4b34faa10436041f9f8aa1deea4965a2b5711f4468fe4782ee9287334ee2565a2552671a89494ed154b53d4bc16a8a9950e474d61ad15568fb51255020ff96b34fd2a412b5154b02968308fe9f66cfc4b47d454cdc089727c430c6a216f3f2bd534950c642a489234acc541c5379fd463210e89c744d6b21569315568fa0712aa2aa99280ba9ea1d138eaa44f63a853f47d50d046048d5a411a4d50c550aa88408b32d47c85042cfd1b4b702b4aa295112958fe25c7f4fa859a4bc1c62b134f4c0a5aa8c644b53f44c62b4a256b31)
(k 8 17 0x20c57926950a4b35133b90f3cea645d3f0834399a772929f90693a89c48eaa65d8638c2a9d662a05a9dd0f3fa8d043898e21d768991d4548d56a044cd3d7e8953f49d96a2a2d429ea27eab2a99f8524b24fd52a725435855da44ad449faa54f1d23a6723b671575323a9704bc93816656996aa2234ff2d46147c892624a9fe7e9f1563790e4f8fe8fa5f0f6682c8ce872acb8a620b82c9fc3fa354e9292a9f8b81ce3b492550f21e5693f7eab28aaa48da5d6ea10e26394299))))))
(br 126
(br 140
(br 142
(k 7 15 0x4b62ec92c50316d3225892750d4e9bcfd53322b7a5ea9d26d6153aba5b3f40ef229cc1a06b12932f8b8a9153515515c67f0552683290a72973b2bed64fc3fcec14225a9d6db5afa7f993958b99581a9216da599b1731d030cd8b8fa2d7512d74b3356b4930c2a59aa73b93f5264f1f)
(k 8 17 0x60a4c19b2927eff50a9c142cd1146140d828a90a8905581a749923e254b76846193253d642dd4ecd9491f29d3f7fbc430606429061f59a50ac46184a5053fd5145521538f2a166853b35624cdc49fa922d6a727cb10b6b78ba5e19b6b29293a4298bfd2f8f8abac48b89f3353190a9e7b5512f25e94d04de545030c158527144a1a487d40c7d122929fcf41c537a4a7f2f48428692152712867e90c151349809fb8db4a94293b45e0671224a10609f4a54990a4487fc848150a0c214e39112d5bd0354e2eb2a2a82c4d62c9093b2a5ac8a3e998cd1324b96b2f13e4cc169227c7f2be062a44dd0e5147d4fa67630971f8fe3b8771950e5781dd3db6b02713353e40caf89b245782db24812c53ea58b896cf527061ec6d1c7e762c6b5cee6f170f14f66e8fa5e41c85febb))
(br 152
(k 7 15 0xb5a831d2ed2b2dd594d44b63e89a161422851258a3f6b574284af47ccdb5aba58d4416f9fdae0a5aca5418e976c1085a9c932ec9d0732ad2a2167327d42b14c9152f258a2b052ed1f54c8447d3f9487a266ff54d154ed1f4d48fca6560a94e91289ccd512b31faa8a5a661fe2b3b5d84ad252123e8989ba93355355941d5616f1)
(k 8 14 0x45c55d4a49c54b105d8b564b046222895b066a2c95214f3558ca446c5d9547d82a6a13f3b2acb72ee5204d31d133e99ac926abb85bc4266794acbb082a978842cf2104a55485133512f126454a7a44a42c1a4a3a176b895295aa693bc49902259a9f4ade2c11864165629d175dcf65295059227498a89ed152b3344de5f1d10524e3a5299a3e87d9eb245b992b19484fca41f51f2956249a1615f0b89b24a923a6684749a3e9fc1f58289a4ccd64885c754f54d26420b790a3f292253b4142d54e3c8fe44d245c692b4d848aa524a54d4eccd9ecade211f305923c858b259a54864cb5278ec8496bc6aaa1)))
(br 120
(br 86
(br 88
(k 7 15 0xac9e569464668f244a3221d42819265ea2c1fd42222cd2ecc947c934788943841b353e7d1150b3210ff23e66958d33ec452da481662290d26d264834e6695c452d42c8a308b8ccd1f5554d42c4cd7127e268fa8633172b2968932563299)
(k 8 16 0xf34ed8f192b2c91f4a90c32d6929598e8993b8c8c75d5170956390e4fd2c8b9fe9d96a8cb363e8912a438cd7f8458965d21c93a3296c451f4791913d8897a15ea2c64c94562e611565291a40942439525797a8b1926690e5e9f4ff0b0fe2d4a92ac971fe2a4152729290c2c6d22ca95dd865b97a5652142c952f63e930791fc454f9022ad3f45c8f1fe2259a2a5252accd1526d6e4c8a9455312644564266c65032ad865aa745a93a3f88aa1c1ccc24ea56324b4439021cd1a858fe8f033a1c959ea0a66a5c5291e4ab1d12ac8369fe3b98eb5548528a540a67195645e50e4651a5e9f4f21848d1065ebfc16c9318a9eaf206c709390a0a81a5d32bb))
(br 80
(br 135
(k 7 16 0x111484bd3cc5e91a5496e2dc4391b9ea0a4659b3f16f214acf3538933f93d1f4b544cc1335122f41bd4761a9cab14e5e8f2b728eaf4eca44152924b2b6196a56569445295ec5450d03a39e69dc7c53a324c96eb1)
(br 79
(k 6 15 0x1064963e89a245eaa28c894913271cc4cd514f6e2379fe9888b94b293fcab190c227a8594aa244a359a5aa9c5e88d114c36094e20c815aa4c4cd4710a44a9c836696eb1)
(k 8 18 0x264894a42d51330617494953d1154451f1de929ea074313a6096aa90b12247f7f95e60b4c4984e8ff5a9c46697a229fca934d4e24c619194de428bbfc7f40d2e2c4ab24cc363852b0c8757d5406198cb52cd24954863245d5216244bfcaf21ca769943224971265aaa4d3a3d8c0df5f44430727235439ea668f906ff186932be69c5d4e22e6f106a8ae658bfc4ed2653a2f1f638d34b8c734cce16aa757cac609525aa428992a2d57a0909348d539130b0b553913150852a46753d3d8e19a40d1a1a4cd408a4c55295292d336b249b1cbd3f8224cb0b55cb14ae7e43853b0cbd33453a4a419fd2e25cb525acd69cab305258f9492254f2d4bd127828f290a2e43c5445ccd4952e5a90e60c7ca78964990eb17f94f4551f49495b360c69641986439825aa9c53a755ef3)))
(br 74
(br 146
(k 7 13 0x28f6d41434cf4639522e89f14545c6966a5ca934c3fcae558cec744c7cbd888ade1e4a5e63053ea701fcb6cd4f89a578d249956698cd26d6e9d22e7f8f345c3ccfa8bb249eda446ad2990f34ecfa66a67299a9294f49d548cd13540d299d9e73d27f338c9050578d34b40cca53a571725293266a3ace4ca0a8b89598d47b1bfea2bb)
(br 158
(k 7 13 0x42cf310b9da06578c90ae2f4af4f929799197faec4fac4609a69d3ed3c4a4b73fd3e22c8d79952031348e68127c614a4234b734926b4a24a9ae8bb4d50b26a7fa1679c7d5708179abe9ea71fe5c489555694653e2ff0b414a724254bfd7624d1f05b5d90a589267d6488fa8690a4e9abfe5733)
(br 140
(k 7 14 0x13e5dac44ed0fa2b0729544baa5207ab69822c9852922494c3e8a16c6924d1b25f1a8d1828794e7f9a65ba747f8c64386229c9d1358fa0689112314f85b41a1ecd126559fe2527fa2e98b04972bd710f2025944c293d5512b8b353e858a7cec16c692bcc2ca94a889492cf517fc5c4a72a46a642d95ea75d95f12e5dca4bec7de72d)
(k 8 15 0x17b335552705ec4cb73592ec8ab22ed9a4457faeca458c8413a5ec5e661924594e7d274bd94929576430504a4faa2db421c9f5d94ecd13aa2af6233513a5393f2bc8f8596e03fc5e3e891a6a7216bb13e9d2dc558a74cd178596e4bbfa4f2d042c5d1222d472f4b743c44b3626c889d1135d9269918e8913223e8942e2e93b2442cb78bab293d265a1335d53cbd00b53e8516c8d449925eb366a24f7f1f48d0bb2365a892f45b97a9d0a73e97aa793b298292d23412d5349d3540a74216bb31cd34c8b2a29864331))))
(br 140
(br 135
(k 6 15 0xf318692ca4b147c6682ecf5112dd29a78934548761a4b3524a5a98614f2966dc4799876729e4a64b5311b0612c54e928a78888e3f95f53949768f84d652839dcfd21)
(br 121
(k 7 15 0x2a6274d2c5354ec58a6aacca42be2f0b4f4455299294e3e912121cacb49090e7fa35329e8a71051724b2144d3a2268d2755245c990fd1324d62bb049a7ac78994b43ad4b688bd265a10f4b9a92914f359eb042748f2bcff2d4879ea42c3)
(k 8 18 0x4ecd52d334908a74859a899a70b54461a068bca49d89a9852d85a2e4fd4fb4ccc2c49d304a953a773d0856093244d3a1fe529c48149837b348325d6208358a4a53b348d29471264812d4fa4944a65a30cb74e99a4a52f492051247d17909352c55340c57e92c29339aa2e5784ccf222cd69f290a766c7c4a54e81a433daaa7c24d625296a16acd44811744a156246b34992bcb54fdc4529320fc5292e7f1dca7a42af111478fe4b95e878b8cd4f42d622711334d69616d0344ebe2c52f174f911265372d52549853e969fa673516b4910e6692ea70939899b1305aa4d11b98cd2d4b14be345a8cd44dc61627aacc7d371033f25a47d658ba7f3b132a494e5ac2dfebb)))
(br 146
(br 62
(k 7 19 0xa5132415023fa342ed0324cab54cf327d123fc9f3c932296bb24c7f17649a05925351123e88956a9b34a4c148fad6a9d2ea220aa4ca5334551f4874a23e90a92bb334c9c48bb3fef69b0ba09f2ad9a30cf29d296924c825d7699b345dcf52124d921369d3248d2d48d99ab48ba61d5d5a45d21cb222cf6533529299a1e79992192f38fa2b2719295956d3)
(k 8 17 0x12d4f42a56e6996a609323c99a9d0872d5522dcc34e91a5293266a9c4f652889fe2429d09da49933d4a66a0f29d1ff3d5487f1a4c1081648f2cd26aa0a233da8aec5493a234a5949760549e4a6bb1a4c32dc8d0de30986a52e84a662c1154c90c33ca953e930a927e888bad494b5d1a72d438bb9a9e64e8176ba4ea1e81ca424e524ec552d4ce262827f9e68d1941d0b52d17440cd69d2a2690439356b811291a47fda51a9685a2ed167a0c321eb7819639dca52d073a48f26381a5928d4b89abccff5253a12ef34d82d9fd4540d3f1f1352054a4e8e2079d451a97294a65456a18c9f4daec5ba7a7f9178fa5aa7669515b52b54d3b4443b846db52688ca41276d2a93aa4cf452496c5d41446a254aee0a89))
(k 8 19 0x8aad4490bd9e99ac110549d354f4715a8fe24d1346a42c90af5e9763993a498699271521e9d90a645496e5a992129a4d75652168d2757d2beb2a2a3ce832d8991745434a57492936d2768d199bc992a4cb60a0b29d2d4c10b2aed14a4c14596ba79a0ac4b3228f1757e932d6694921e791ac258c64faecd32624fb0234adc29d134b6221a5e69aa62ccad211644692312da2ea623e94f35948bccad2982b042c94e4087220661a1c9a0e847d2481898d6204359651a1ad3ab510a504552e8269e4c131cd33eac49d9492064194ea4cd427eba9aa8669d1c4f94e45ade52cd0794b93e2ac872dc6130c61a7d82235954c4409f4cd5a8cd266829f4215353ed0562c91867f842c87949867fa224d27506183294461e11a22902b55daa67a89))))))
(br 136
(br 88
(br 83
(k 6 13 0x391356083e9fd7aa4a2a4b88ea8a82a5ac14544936952891521831f05966dad798e866a0a7f2dd3e2ac9f24cb787c64609524b956951214285929293a16acc859a5e96ea1)
(br 139
(k 8 18 0x27a3689a54a24a390e4b956448d3174fa64869b354522ab44eac6aac6464945555a65ba844f95664912274852a5215167a34d194d495c15451759a5e8892a4224a922d2e10ca96488c9cca9698fc3247f030c98c9528a912852f6da2da47889cdac68fb249f0448fd294baef462a464c64ad287221924fa845ea2434e9296896b351564912adbf9c422c612755a989422ecc9306323fda654a0c27f8364a56296c91124fd8d2b99856ccd554aeca3257f4ad5528b319497630450aa6b7a3c4c26b2d484694292d51582368fa4b53a214a51f49db6855a74c95697a95)
(k 8 14 0x3256351d3e87a16cd19287b0487aec8297650992ff20a50a1e19adc5e93d2f498cb52a287494c52d325420ca388ba9a8da40e5ac98c890a6aac9524acf53134c4b592b192b1930895a3f3d0a15b4b74c59a9e97705151648a4b36c7190a15b93a2eb4cfb3325a0cd4560abfd2489568ff54cd395a3251c3c912ad4645e9070fa7a2c224de5491f2b33d58531224a9bfa322249ac64adb68a14c4ad1567d0aa9f531baa3ac11923254282c8692143214bc5165f332ec609055bd1e2741)))
(br 100
(k 8 17 0x21ccf514fcd31e442a4e949fec10b6d2c9fa4f5d608792d5524d49f90925575052a4b54849faba90cf4b6a3250cb6529329215f4b50552ae845969263a91a5a82c8e24998446b0d5a0e24190a15f5154866a524854b25309fd4225c45164794d5491b531214a4a4a21d1e3c9feb527a92a92c744c545752152cd39e844cd55154e32a4890a5b3d2a319308cd08f304a5284fe4aaac3fa4e8aa5b3b4a496a243c8c27592899cd4af49c34e7b215551d044d2d1960c944bb34fa11a47ab5251947d0f27f92e8912ea7a3e579ac418af898f2935a87925521106a4a323592d4aa25870b1135256a3347519a7d012e8d526a2858c4e20766ab521e1ea3aa93064a234a55445aa4b2d24a3e964c12a6321e4851f40ce87a1d2e529feb5136c14484fb348ca14c12a426c7f7f9263194c485253c8ce609f52abb)
(br 96
(k 8 17 0x1491ff2b10544a7d191560fa0c9d56e254cd1fc231cd3e1865aa0d2546549092c3d2b16837a32c320a544961e7d49ca4449473c8ba1f52587a924a56a698a4d55354750f8c93f45d353351d28f0f4ac7c0d22e9f4398ea19a8489559020b31d4150f438509d5fe1cc87232a12253e186890ff95a3249e1e8e93ea110587a3aab5b88906c331128ca529992c1587347e3a47a1eab11fa3a57176982e99a8c9a6878cda7906a1012abaa134c831b50e895492709f4289fa2f195248b3f9196454f43d52a14aa9c2d275699259687d0e426261cfed663aa69aa4b191494f53150a32d316b8ccb63b0b0c245d3326d034d52a14e0a255064be1e538c6a3449c3cff29cfabb)
(br 80
(br 133
(k 6 12 0x3345e853a1c634182f64b4b1f48b57cb55685ba9d7b11d2510eb58eb4c0923ccfc18679aa91db0c86b210e248f33f44a532d0186a75267f6b54c9fde5258e8a596b4944ccd4b55b19)
(br 83
(k 7 15 0x42add432caa329524754644a5194e8c231ccd4651a30c6f1d5526997a5d1fe21ecd2788b204755495621e4394acd3f866aada60fad30fe37a1e9d5b9cc2a22760a66ca5492a5068c894c84a1a773f87d3c548972f60a43a24152716697a69926b50772c9212320ccb55119cfe5a96e9f)
(k 8 14 0xc71f4a5136b511a2eaa449892c3d1934cbd2a32b5b92b638c35784953153d6e5a9d4af19c3fd6e3392e30d5ead1254c541524b77f95f2b99a741e5194fd525a87705ebfda68796a970e67f0c6618de5aabd3a1864d90ea91069d21e34d6b2544c7c0eaa94a425ea950cd395b468ba0e62186ae843b4d128306f4e92620683136b2a99e89f09330d524f96e3fcafa1aa3052ac5496e52a4f410ad475fe8f95ed3a4817a792756f0f09598f595a6a32d0b73c9534113151e5e52e3e87a6695b4c4b55a87a572716e63a1e9892d66e964b15)))
(k 8 19 0x2171d43c5153a16aa724c4fed70b8e9454a569545038788ea0cb55d87924c5bc3c859199ec74638a52ac873984658666825828f255a74932396a830b541a56878f45b9d452847a1ca51e56a49a1ebb929c492a0629d1f4561e18e5baae3a14ec334c5398687295060f229d1a368a78eadc55b1c9b3a8218435a829e7e8d82a1e8718c09aff43a0c20a87479e49d5da2424cc31e60a18705494b58a88343cb524e3e1fe499850521d0f12f439054bdfe63ad57625c3fe8b1985885adc8d2d440a25a6ad0ad9e8bb3fca7a2a3a6682349d2c90666ca429d871f2ee1e23e61c3d5631c30e6698a569d21ea3a9c1695a4eadc49aee0a95)))))
(br 100
(k 8 19 0x495831d4f52d2d47d4843792e19a6f14c655095a050c9cde734a890a84af23c953e85a91e90ab52915a6099b190595a9f4952142a4ad1f706a13a837a5c60a5a61a42af1024d92a7f3585692b2d2b8a1036a55836d195260c1b899aa892a4bcc44c56a3cd2466c65130b0978c349ab66212635ab64215aa6d2456c84cd8c8a4d442d455214cda4ae220cc466a851211749c9a41a329ea84ad3fc5412e95224a60da42cc424f3142a548ec65325a8b5484af3eaec9e93d96896d45260963886a93b353d5088aa146f4849ecb40e2bab36a69ea862e2141e693c858166a84a7a4cfab1)
(br 96
(k 8 24 0x4749399ab0af5a110f54d4e99a272b54442e7e8985ba15272ed7a2bb8154816a1f3f31d2b195a2b0c0b53b1c9a654a9c1a654a9eba414752b3d0bb15e499bc69aa3619f91d638d395c948e853e770f4b45786f16d512ac94a85851a69553a7a1e76b42d3d6196b1d49d3344c1bc93586525da5b259f8f34951d6382f6f254ab2a721eaca7f292ed474ce562544f53342d0a217794959a8909946aec51d33236769e95ea2aa62f3108ecf5451292ed7a4fe7696aa6152cca8f2b9ea662eca98bcc5121525b93f27b5d27aa949ca40de87cad3f2f6529d50d04948c724f333fc99538cd4ceca25a5e91a9914e9b88ec2d3254a866227c27d4f5134d0b2ee4b2127693a3a4a41265bc74bb94aaa2a4bb99a173b10b8e93e29d76af9f8a72c4cd05aa9d5eb9c75631fe99aee2e274cd2be4319)
(k 8 17 0x4a4de42d514a53f53d56e6a110b61932ad0a8af24ea4f73999772515a5ee529997613a1de3aa12543522aa0ab4ba42c568d43295a929dcbb214e62a747a7d2479aaa8ea163f9265044c4c765e3aaad467e204b73fe2e15b1545c7f9e623a79c2d154a456aecee11653a04994a5275121499a2a79c8541a4949186ad08e832a31d34cbb5794d1fea4b34c74f52924e44cc78a92f5543985ab429d9a5796a4996e9f2769394549e526695113ba899b3f85c7444cff5262a90bcd431914224c39acaa792c3534893a14a14c94904e92eb7a497a93a84f25489d2f4594decd16e5e8bd3349610a4e92ca94a84e97a66a843e31d475b4cda9d244563a6686693b695ecc41e541969533d9489d454cd1fe16e8e99b49258a4a75155967a93a147988e8e88325d765ba4c8e9152dcff4e8833fd3b66a8632b1)))))))))
(br 120
(br 105
(k 8 15 0x4c42ca1228562b729c8325e5ba12c326c58a62cd242538fe0ff3582c91f4990c44166168aa127714e935ba5661a2c47e2e424a71dc935b9629595e950af4c93647926456120b73f53c2ca2d17284af4256e15e49c550b1cc8b20c579dc57a7ea761aa48ba5e4191e4650912192b247d09e992824784796c4d97a25138a84a8c48f3fd1f1dc9929222aa115e46cb51f8b9320f24c8119ac7944a86667f2923e87d829138a890a5ac34ce7a889d61622282b0c4aa3eab3cd4e22e52a5cab0ab1fcbe4894a246264194f1104097d163088b3e86341932a158b1c525554b511a28fa1169912f491743ccf42be62a4a230b3f884e449913142d336549890a0a85a124aa2c9905597d1648a2e4dd4f849329726d62bd)
(br 97
(k 8 17 0x2a4995d93a49abc9f206b719aa7049a74af1254c8923ca2e42176514d78d216a14c5522bc9f29d7a9f92f1328caed778190c2dd2644a560935794f4510491549732ac4991e1dc54a74f827ca79ec55055e91945c4bd3b338185dabcab27c2d93e55a9c42d5f2ae2e8fbb855a33113fd2f12617d3e45d1e53c54548813262e4157b0bd19642ed0347845c84a92f414a77b9a1e47aec9d57857a753e2a49f13ebd53bcc88835a85414b511978455579babe8f2ac978f266956898585e8b6831dc3f17c2dc82a16779b919486be889068f0beab5d835a342bd5946a048f24499123053348953b1c2229f29c4952f4450f29cf32ccfd5249c15d9dc566e88abf2f27aa29454be22579e58e24e64a932561d5f0a95264b3d81bb428b2b465525e91543d811daa6a5b491155496e99c943b69a99a5a8ac665f09)
(br 87
(k 8 22 0x27aa702b798f64394f53c542234f12e5d10717549493c93124d330b1e681a425e94e23d3221688ab297c4d7322ef314aa3c0c819217987723c6b97c3c3e9329709540c974ca92265193cd944ca4c62046ded03090fa958c29097aac9e4455555148d11612235daa92e8a19e65e8f281c24389f440e4a98bb48e2422345d41c5c083aac4e2e7b1174fc47a5a1ef3a7aec9f11952dda849095e88b9084dbb47697611c4e2e465254f40b2a59367992a12ed81adc2168a9269924aed52552456561da6327cf347c7f0a976898a0616838b9254251716d4be4aed81b2445a0695ad446433425163e9321538b932632d445ee6a5bce1620d030c63f88d244a9419172f149a5a5e20cf38c88388a127908d2a5064d96e957688344d4ec7)
(br 99
(br 129
(k 7 15 0x52422709b7a9e9785acb79792b254b52b12b19156c1c46a23ccb7adaec446325acfa3cd6b3d03cac69bcf4a896f2f2564a3ce56254b1938a2cbd332c62eba84465ebaace4ad2612ed0c9559625d8a2aeb512a509464cd19a55aecb18b9db1f)
(br 80
(k 7 13 0x1329f23cab13201fd64ff8c9ad163e816e5e419ad134dd1295c544d95645c1e66e6686b19d94594beab11c9b0fa733f88b3fc972dcab44c2c266470f29744c5ea57374581fe472fa2cfa10b3ca2c7d5583e9fe8bc6543418ff0e532b1)
(br 94
(k 5 10 0x1274597685a2e3e9e453a0a8a8f2a9097cc62ab6822aee3e539630903fa04ff2566299)
(br 59
(k 7 12 0x1ad131164b5323e9fc89879558f64246179aec1065a92e46cf5fe55976a7099ae8ff5ac2c479194550922a929ac7996e4f20d11979254dca496f2f1e70b4ac9290711424f214a84c65114c5254abb411597aac9fa4296c2c18d2e53a56ffa18ff42ec71f)
(k 8 18 0x2344153245c553d08911317458336625f50d2f23d194cc2c9fabe4fa0aa7090a7696c2d2f292ffa1893bfd2f24231aa2a5c5e66484ab4bc558f64851b1722e97a865b41c7c55a5e7f897adc85a135559c3da5e7f96e21ccc22b494f4a73a8a23fe5e5bd0c11679224c92f8feab39ac610244c947150c5592f76d24c647c548a7a1a3225962ff09b7fa7e2f91e7b12a90aad0607f85aad2f20d178991755553136478d625cab45a134906b99c94928969ac35a3e4725cab9992b08f7691684d2686730e22f89b5591e4329c5390b2f8d647c4c7e1562ad2d29e8673055425218ba5ea1a0c558d647a0a31a2e4fc4cb711)))))
(br 91
(k 8 14 0x131a4cdcb991c9dc3c8993b42c97a4a8cbb4ee49543465374c54f4b14bb9877a4a230923264885c45151dc35a4cb1458b10b61f9114991aa912719539432114252d314bdda588478d711102a19989752c4f1fc1926b97bb4b129d0b07f9ac5389a8f8888150ccce6212ed2970b25e99c444dcee98cb4549364e92258a8627170ab2f91ea6a764953312584cbc88ced7613623d2f5dccd472862e1165c53b4451f3351c22e233d5889ea92a2cbc54889db4a5a4c9c245452ce9797cb24bd3625c9d50854af2a49649b47c94a0a8644eab0976c0c4257726d168b8c242491184794f57622c6185824caa43aa54ebd)
(k 8 15 0x4ad531f5541531f41a667993420d521076d196569322e3c932bd1323ba4a4650b234770772351f79906818b89b95888a3eb524a84a32ed26424e768fa22999113b51f7fcac4be223ba2679c5d215497d3cc8710f6b12c87a2f3b0a9b5896c7cbcab1624a936439254865e9313d4ccb12d676849258b95197c441549d549623c9324ae12ed81a3c3ea628f88f936be9b88f22e799ff1f05b2362f111dd2a22ea1c44ff3cc7f9e71f485524253d12b4908bcc533655e88897aff95a9c3fcc63cc5b4ed111dc99a0e2e9088d465210c2849da9525e58a8690a32889b41fa6e064c4992350b26d7a97))))))
(br 132
(br 100
(k 8 17 0x50d1f90b22a8af288a740e25492b3b4ad21a88754ed4312b2d47e220822cc85e6f7113a0bb412eb79a51163a421db911c52ab11a66188f16e5593af748420d2e47ac513638af25c63a7e3195439926b5274498712c4da4e8aa832e263957134f89712e39a752a47c90a5ef724c8991395a2f155553f09dbcd2f8a93a0c3b6c56233554cc44866a4d5621528192a6192130a7440d8eb18f829aa9aa682a88818ba62af254ab09554b0c9aa3e4ab1c63ac5da4ed6d44c969814b6262bcab2dc8d439633540e2b19242698c72ad0330c97a427fa624c57954623334e881cbc51d3b5796e6392f4ea04ff153114c62b25)
(br 88
(k 8 15 0xa1c0d0f21e3fa0cab204a198c99a22a1a3e1846d19379a2e7f976970e63fc9f45c6341c7c3ccff1b52e3ca3f2d26a5f507038c8accec9aa86bfcb413e8f97c7f1140d56c715625c9ba5ac73fa1e4daf44d83c9070d4c49b28296a2a1e4f7a4a1b43262bcadaada1a7be452e1347323e1f8e6ada2a0fcc63d88aaf5e6973228a8e61faac79a9d8ed310306999a0649847c0c93435118a9ef2d0e70f4b895244409231112a9329da6b7)
(br 84
(br 105
(k 5 8 0x2232f44d1f08f2d63e4aa4c57a2230e3e89a2aa7097a1f212457a88a3ef7)
(k 8 17 0x1cc871c4770f6c712643a9c9f1178688e4358e4fabc3b8c24a87790b0c9da2e52e822ed13a693347c959888fcbd4516f1340881aec409fe97c7e428d021d067ba57731ee95d0e7623e5e7988d24c47dee4aa4288a9c9d88d8fa229f6185cd06a1ced2f3cc1d45b2f8ed47d2f27c4facef741b0d5e226873cc20c7b3b51f3dc5d5791f4ed114fb0cf2434793dd1f5e888bb5132228d2f44697af75bc3c0c66b5b94e1ff2f4c5210939d91581adca712676a42af8ca5c4792205557127e054943bde22bf893445fe44c2050ea69223da3d173b823e227302e9340c3992b498a5d25258892581cbc98a2299a2b13111358bef75b84ecff66d1f1ed06999e68702791e7fa2287a5adc5b9e6abc4d4e2329bcbcf71ed8e24b0f31c8a9499ba4a4551f8c80d87cbd86b5))
(k 8 15 0x7bb4c8905b24d0655a069d0c222f1f2bede81a2a47cf7454ed55897a2e7fc7d2d2bd331317bc55a64bb1c3dc8744cd3388d340a96b507f8e6c8a1b213c9ee3cd1789818c718c8c2832d47f12d020723b5518c8ae8d18c4788f26d1a2be1e790e231aad2abb0971866215ed340a42bd0bd2866123499455765398e4d8613dd155b82da0649a2c479ee76a544be067b9152751f40e5a13b2144e82c71061fd5f4fcf74be6e0c32d23d1f18d2abb09790f1547cbe4daf447b0d5622d1531c6390226b418189d969514d64b2f17631d1d4453196aaa4bbdc2dc8b87fa1c8f5b9de1a25e479de06579574b5a8972a24496e0ef3b768832dc794aaec5baac1c4b74ab0c1dea244ad45796a8b0b744af61e25ca5ade8f91289a9c90912931112f54b308c72dd1152ce64bbdda691))))
(br 136
(br 100
(k 8 17 0x22e4d44c3e92e1ce2eb14549abdc2964bccd3a126929862a415eeaf035cee6a8288f20d3a2dd194490548526c31ee38aac266973353a44935135164e241a4a36c547914a8ec841c67a8aa0a92a2ecd308478e24d91ad3262668d244a0c731ee85c4d6a11934d069d42c8d0d6558f2106ab7ba2586c70d2c087ba3c8334d9aa0a3a1cc7ba9295a4c8326c24c8d5b936d35a89f0614153e9d1a443c834ea1d0b0f74550e4fa0a932358610644e668a9869d8baa426ca9928619ac334a592a85438a92d8c962aac0c2a47916e27d0f43847479562a5069d42c21d5290a5a82a4c81a258695)
(br 88
(k 8 15 0xd36396ea743ced25a09ab731e82999da09fa3c5cedb49e4173459e56e3497a5d84553fb7a8e3dd0d99a2c691f44599aa769890c142464215194a103f134a15b97634d276393a769e431ced3c8a434d3a5b8e239a0d2426a86a5d165d8254c2768ab25d1641b1c938c2d31da899a64badc8b8974f95669883639172d4e945474514a2db62e2ff3381ad22fb3382a3b491335b68ab4cd40c37f564a70c67a42d172dcd32ec53d65a913f99e351da8c359b190972acbd40d3d43434cbba4c54ed3c8c70b7458c753cb52289)
(br 84
(br 140
(k 8 18 0x2974509f4eccd2513e7fa9c9994eafc2c4f90246bb42746d434d2b6a3a4ed1311a9aa9d0ba2adc10687cf52f9d89ea1b1f10d0e5b62e4ec54e7b1727b915668a29e0ac318686829f068f905a2a9f3f145a7b07174347f4d5034193f4d61e1339ea4a5522eac8fea7a069ad151abb09ecfc8b34f02a483aa7e8bcf49e94b5bace61a1c63a2f2f416a2b524e92a2e9789d5fc53a9ebfd1571226b5052aca5e89aee664fd33296ac95f63a2e86d45db6916e698b730cd3538d38f9334bd31475254d49fabe9ad1616cd)
(br 105
(k 7 15 0xaa8eadca726c82b0cb524acd11a7f84596a66dc4ea22cc6619154f5318288b5ea2e2711e25e3e26290c152622c82a3ec34e87330d6b24d4e44d4b18e5ed7d213353585d1418449ad4cd3a83093ac33fe0a12682a9ebe15533586a78b9a42a29ec14bd7b90545d3a3d026d1699a2ebd4b86115335a5693135279fe8b5b80d5ed175791f2f)
(k 8 17 0xc722a81cf498a3e5da932f089adc6b27a3e1762ee7e877f845d060ee8749a26bb55d1e3dd2e1fe874d8b745c9328a8f47cff538714f8a73dd9a2174558c1e66641a2a18d4489cfc27d06f763d2c3888345c0d9790eb9b0c539ee499313dd1529d6e22691605315a825e6689a9c4e96b1516e4f94ef763844a0c2247b434af3dd06a71149f9eea2ad40b68a349e5765456d454f716a539eeb76682daec4ecf42fc54f729c2ecf757a5e25ef729c9d63a0d870516a4bd1e3f892cd4234a1769dc165da9896a92a3d6e23497538b54d4713b4a714ecd4f91529cf724a53aec54e4a768e2b757981284835dc6b47c4d5068f9ee4987b8ec7bd4e76ca8835ea0aaf11f2f6da4764acaa0a9f20ab711a82a9d870f)))
(k 7 14 0x61c8445d3ad33345bc14ed14b5b99a2f45a9868117a5d21dee31cb730c3fd24b585892d6515474b545cea061909025ab1d034e9da7921a102b733463a1ad318705a48c7204edac9a45e9153c8c331c6198ebc97b0b10b63c552216e55b1c63a053a16e47c341dd6f0322c971867fb1d6a89102c6a0630ccd8f92d16b0d336162d5db19))))
(br 100
(k 8 18 0x1547d92a7a5ad445ad7426aaec75592acc331e931509f439869e92a0952c67f3b152af63a2e276a952463a2e815a8186b3412c4c78ac6416e9f31d6a2864a8c8af18cab2dc9da3e23dee58b1c61cac9bc5e2b310619370ba89251f414257ccea28aa758e19a8accd620cd5b667512c62e1875133489a4e49ccd54e16335694b4a93fa7a1527f2744ead44eb0e2a187154b5334fdee58b1c4cea22cad242c599683fb1c9b8a91258c5c18f154cc8ac5cb1b48c34a8b545d532b98825ea7a3d8e455369927cab2dd1730c4cd175249911ec3638c7558c34cd6ea105baa49f61a4c42d15265171f692186fe3de6eaf0d34e8da5890b24cf74c873618c32d0615797d634a599b2d8584a8fa9d49c964305)
(br 118
(k 7 17 0x16aa5c34972740939fadd1d50b22b68aa2771d023676c72a85ba7679a59264fd1724e5e4a9854912e4193f12f3b3b897499c44191a5a98697a045b95952e7e8ba86a221a31e8359145715b4812862aa90c78a9268f942b1)
(br 88
(k 7 15 0x18e990915e84bb4dfe1a9265b94225cc7336a7490b724cbd348244bb5ea06791a66d116cd18e5b9246999a50914639a431c812f4d2a7a4838af49520a55b1c9b4cc3416ec72accd509260994b58e699e463c544cd3542d1f40e2a6111d81aec50c50ccd8e5b9a681b361b19)
(br 140
(k 8 16 0x8127c8a9022dc693fc1762a814eb1c5a8f211785b1cb73f8cd19a52b1c790977fad4b74485bad5270d053c8517618c32858e5a8612648f0af41a9c31cf350c8f9d95ebb0a757b4cb52850223a66d2445d2130c8b85a2a5dabc45cf6859498aa856e243157f94b164a89368113111da67116e4fa841694e8a98d455865dc8526102204954158624da6204d330d6a63831d4b9fc2d330b543e76a75b8ba8aac310b286b2c72ed4414985cfd37aca7a5d8af98c847fa669a96e2dc614853153b34276abcc51f4849dbceb21e759a098d4c4cd9ac561aa9)
(k 7 15 0x11f5f2dd558595ba0857b0d411265ba9e3a186937fb4c5d98614eaf30c49aeccd79c3c3dd0b5156e4f99a42d8e8a879aec3db1cc34fc53af25bd5452cd248b1b250dabac3469892ade164bd377ba8e216835de055e3dd151864dd175d5415362aa38c351c937b976770ff2845d638f71dca761927531453a99a615693354d8a8d692554859ef7926248a82aca3ac6c557b05)))))))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [106] [104, 122, 119, 107] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4
        · exact e5) h3 h15
