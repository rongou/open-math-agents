import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H2`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR123 : Nat := 0x8001000000000000000000000000000
def rootB123 : Nat := 0x2000000000000000000000007ffe000000000000000000000000000

lemma r_bits123 : ∀ x : Fin 218, Bit rootR123 x.val → x.val = 108 ∨ x.val = 123 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits123 : ∀ x : Fin 218, Bit rootB123 x.val → (108 < x.val ∧ x.val < 123) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed123 : ClosedState 218 (rootR123, rootB123) :=
(br 101
(br 130
(br 103
(br 149
(br 107
(k 7 11 0xa3304b12e451893458b181a7416c609bca322c9781a948192628c49ae481ac4fa0c6a52e51628c9325c6f2ae4a9510f508a14588cc24204fe4591926b0f3d88ec9d26a11421c52584aad3a23a8b52acc0de955791625556a187d22c4b9569551881284a51193dd2c859bca32c29488d5c94786a5e062e452c841ed354e92a712060f69d254a39389542a044e89d3a83ed7493cf50252a8566b5)
(br 127
(k 8 13 0x2749516252a2c0c2a52751622d2a4749d1b55213a8b424b581a3c5c94a304a94693a11e51c0ca6aa4950b98192a835a8b113a83172bf45d0c458b91728b4253a8ea84508b5285465354a2d46a8b946a848c9364696ea545845ae4458dea514aa1ad4879467d54c045b95e26d723555228f0354d43589450af28d1a54c0424cbf20e862fea7398b89e8690fab1a2d845ca434d21e4a57e2e5014a507435ac34458a1a0c7d509260a934cf45c95f4d2ba7d4a83e85a983413698c81a2c9b0379b4d293127b0858c9cb750d0a4869a835285f9374305098c5096d1e292bf45c0c3f8ea338b9a48a536a4c2950a10aa5a6a0d1ad1)
(br 92
(k 9 13 0x9d2acb32668f2dc479a2232834584e90b52a0d665f16a688d15b90d85d8c3a8835096615986a0cb38588325e8620c8b3456eaf024e73338684bc35a29b2062bc99a6d1642c42add661aa23c7d30842adc6f24d434116a434df2111e24cb352c05531d2324d841b4458d3ab35bc24689528c8a985895142a9298a9a2c85a329508d2c8fad14182cb4468adc255431916a37921404d12c88d2743ac7542a94984e91d50c648ec2e0642d030be164d15f92e9310248516097472952a2347d68a0e8623a29693294b14ec642950655c2c20cab42adc2c8ea50893a58b555aa5674f12e1d5360ea8f152675582e8d15b90d16502972988f0a65051d2ca5c2c8ceab818b723a8f26cc60b65b9629d254ab0b555a3d662544a91ad11a22d4d1ac9749ca9a608979291a0fb610c685c945592f4d5aa04b71024a827a2eb35a8b527a8525da2a541859c742f8a99fe0e1fc808e23faa63a590a92f91d2788d1531d3f9d42d5664a84b9a48d68a0c599a24a846b452e1a48d24a59c75335599d2727)
(k 9 15 0x10259a84b134420542589a327162508a12c53ab70c2304b14a9522dcb12a4fa16260a35a2284c1116b11aaa98e89d84a6c9aa16103509666d8c89b9b49aaa685cb53d688b740c22d6e1b632b31032acb192a322cd5380aa63a10140889548c14a98423d662868323ca920292acd12204b350ad42545a89716a5ba0e82586168128440c9541ac64a2cc59aa6a9809f44d9264dc9bccca5a6e2c2a6ad4b66d478a354c934b8a698285aa68124a4dd53a685196a60d4cb107d429830bb0a3d06d193a94495454a9a20c6a90c641a5441b444588b4a84b906b5295a345a18204b13a84aac5072514a549ab011453a84b94a49d0b4aa0506d13e840a8a559aa254a9299450df533188125546750c62a53ac90d1a9a1212f7514a2e8fb610fb39a28955589aa553a45d1d6aa0d422349512a1028d254c35d07d5893a4d52b3926642c20616952d5061c5a29713a192a145850ccd2e54c744188d308fa0f2835a88d1f55228e9aa0d2a25da32786820d02a10b540a54418711099aa84ea1f44964eb512792c25029d11624e691a30b41a9566af))))
(br 134
(k 9 17 0x4cc8b9175891750ce485a86999398ba0c8da8612f435ac041dd3ac90d25891a40d1915650aaf393a87dcdc51e333345d061372f80ae42fc772349ba668ba0c979621bc93509d44d4e260895588930eb35509ee722368d809394d51710b41a1f370b92842857e9d2367213a54942851433526cd187d0eb2c312a508b926c5cafc1951ad10a1578fa2a4b128587393a85ca5494a72889f43e869147589f4aaa8eb94ac94a19395cc5c3dad44442c53a50aceaac306546b45061a28d28ab516a2a4ca4d84d8ca8d68d0e021f4b564c9c2a4af8b9275a854cdc9bd6493618599868bce49c8b3ac993378592513d43ad42164e97b0e0614254d4424d1a2c55277064ce5421c449a86a33d16e5489361afc272b14e83bb0493116b746c641bc93548933b86f2dd169b99c745880fab12e4b385a072503e9fd62c312d41d62fb4a8819032ce17251668da06c326a3247130481a2bed3a12ec34dc93c6c4192a3b89559c2c2b3358d93d93c0d6ad70952e65a4b52917e41c9d6a26e5f9072743d864a4808a9ad507276890132464afc5193a325394a9a2830bf9ccd62e20d1d1464ab242fe72c334606ff)
(br 128
(k 8 14 0x54c44548d72e46ab0d2f2116754c4b6a68314154d4a18c835c9feb50da54d068d68c9c90846c85727fc3c2051a285aa61845a8446aa5fe1527d08390a35724f41a3273489797d142b8d11f506b926aff10625c90a0d72535fec30ffa6a354b171a2152a51722acb961a364223446ae44d54a5493546b0e2efb1862a63a1396195e215728d2d449a86a993961a946196ab30c34754a29eb92bcc3272ff46aa6422841268193ad4598b35ba9450939528b92bd028d23a2e67a1439ebfd1a2348eae51e1dc8ea24a6d3c49d673d52aa62e234609525ac74c37c8b92bc49e8224cb39798649ea6a50c33fd5228c96d3521528c14da35a31b)
(br 125
(k 8 12 0x11723250e42688a58ba0c458a159b24819668b88bd069e25aa928b1911981885a334f8bce4ea207194849cc5c888d140e322744595381a350b908469fb398bd3d06b912548566243376888928434a548b9f425aa9a0ae45c8b325632a509ac5c754a89d294a159d14284da285661aa6d1f48d1d553599cb0c29492a7566689210fd4ec64d19984bd6681c65930916a4d4a7d0c22477a1c2d2a274a51722356a50d3512a9adb51958a3e06d7)
(br 140
(k 9 15 0xff13a274fd5c86095f7eb468a2069d84ccc2948d68884a7446a960727236344b399a06266d145c39acc99c0e8a2cc274be2c54a23c835cc5c3f6a654d06d116141846964b152c0e4e2a6d102e507278b92724e8368d0c52a4e2e450a86b541c0dff4711a54d0328434acd3a3f49d529030b34ed05721063aa2c59b0c284c32e62e2e6068d22e20e42a5242818a1107438b9175792111650c5c819438b9d58695a29532cc30cb9296871709d5c94b039384692ac308d8da2c1169d5f8952949d41c5c1b54a0b2a50de8f117432851a2848f0595f9068b30d3b037fce44e85ac9d4a2d4479071714a5a8a14ec0dfe06552acc2853b0384b242a67f972a9478619727faa54228458a7458942a55988f2845c8b95b8a922ea17fa342e458a2d1e5987521cc350a74999398b8559fea1368359661bd1f412c552a581c7446d4a1871b4e813cbaa10a15a87ec6d16a5135a093910253d379a9ce16485270cb45a1a75662869705d9ea86a11465888b50a342067a8e85aa3c9722cda2d4c322d1aa50518b6b50a55a9728b14b45b0e3616a6d0f6b393a7606d7)
(k 9 14 0x18627468bf613332062ccd1618a527459cde130b0c612afd68889484d1598b9156529729d81c9c16f21999178d890acc20e871793d1c42e0640e8226a9d1f4fd242818972ae2ea51215c8fa1f27d1b54359618529b450a7418d3b21242b3049dce36a1c5c2fcab20d611ed3b0393ce450e421132128552242b9224a1598b9284a568826c26ecea528666d10a12669d85ace130f142589410a1598ad96647d04b111ea154c6e2e236a17c89d2e4a930454a8458942549bc17e9d588b921d42b70592366d858895b81bcab8dd04b154a96071d1372e4319871b2da5c8c352c2d2a25485885a949d90ae44849ecd63685a856603eac4b34ac2df242c50982588775a90b5cd0c5191e14a40962a08b1206c29d2e5062e52f2781b5c46d0f5c91b618fd42dae1c4b113785a863a30c85b5c619ae2cca942e3a0af22d4a8d2742a5171daaa8485a4e0619bd2b1b6bc9420e6624c830c6a92668b5090b6b92742ca52169d23a9388385ad566b9908a1242834744847ec950f998b12a49528636c335df21731b1fa858444fa95234216a6a593a0c99c3da307))))))
(br 82
(br 104
(br 128
(k 8 12 0x5791743ceccd0e6418469cc46a1445d2fa1a6697a288dcf459cb52f1068d93873514a29ec4b8c72f0973588b21506514e68d9d92b50c102971ce8a63ccc95a0cb366adc9aa32908af8ba4e25c8d8f81bd521bd2f45adc4491622506af8d88b11a535213ea5d72c328208947d044be87456682e90b439e926334a907d57aa67313d95a4cc33793b50c4995c9e94d609866d4685368646c5c2367721222505450b73d8d8a2a7b1754e872719a50caf2c68f9e8a92dcafa6cad06ff)
(k 9 15 0x23da72f4ddff1911b4a60e7d15134e4a06f34e5eff8cd3450c40d6e58a3cb38c88ca3df6cd10e2cd6e33483a32b73792944445e9e9399b250b74688d29ab193881add9b194790b24e5b927336172510b66c655e08b3351f11535fe42cc32dc6f19a93a7606393a07195b925466168f24292a322dcc39391118685c9cfb3e91b1f7274652566abc4299a2bc8593bfeaa8314e578a9819192a56629a7c9bca7a4e9da3c368eb2f4989a8cda2a15251a62be4f610af939458cd34a29a6f98b84b67693a128f08f1ec6f41abe1647caf09b2be962dcbc4ba166388f2bc84a762be8a6f1f297b19ccb1a4e8f81f4b63792f454265f032cc4ed1611a97ae52e11b452174f217270c6398db3b13b97873859d51ed31724a51b11a3e966b92f89699ab12c693dfc46c3ea5a66d86b63354d8ca8b4f4785d535191f2a6d155e835b88cd74cd0de1be334d0fa29c8f6691a4dc549bcae24c46d0449c84378c7468735bd34da590b69b8de53526670855c86d2347d11b3d5a9522a48cae69a27a8cd8c5d5355e4f450e829e9741ee7b612c22ed356e837fcac698cd598b34962e08dae96196a3c3999aaf25a66c96164ad172c495a350b12f9292f4b6562572f9ec241a72f2c35b95a0f3b20e20c4d541b1a3e564cd3b5063e2372ba1966cd5b8b716e8327a1cc5ba0d0dfe2bcb725c66a6e0e659a2f3d3363625d7325094972b7236669dc1d870f))
(br 128
(br 124
(k 8 12 0x12b16f1d1434ad6f172a65156618b3b43866b15458b88bccc57cad6e81060a6e669592b908a1ade2e4ed3d336c225b3b0c597c744be771f182548cd62c5ea68f1861365b98a195532f8e9396689b3149ca4aa927a97a1e5863e639d84695262ced1d272cd95aac26cb716e1274f549bc62936ab8e85b9bc42aad9ac712121e76a291a054d7d53a7b0c2ad533b9684dcbc839375f13621cab30d8b4b0ab4d96e8512f11e3e98b4fa8aaaa98e82dcc32d89330d66282c5439745ba14468873794e1668961ce59b1b)
(k 9 15 0x25ec5099ae65e5151a4ce3ab70af51aa6ff2761dd1941c83adce62349d9c89d29a9da86b94bb0c8e89ca871915e8d7f897d0c9785c9663b335b91b3fc3988d9c99ab7119908c54e88d4857297618a714d5dd5f4311a7316a1ed1d29a8d57a0c9ea3a46a8c2be4e0c71d8c9115351a20c66ccd8aab11a29aff24e66cbc41a36865149ea8a56e4f2f07355a9a1cd0b1d99add031711b5789392f9dd4ca993d8ec5d1e12f4323a9588d20e2f1b23a9789720e5629a8d2671d8bae56e08d8fcec9394d15b97c6e3a24b4d9dc84b98a691f5b14d47cf667171463353db194d51c1be9f2f8dcac2c835d3cde8f91d1932727288a424f59226462c5e9b3b3351f535590f47c44abc4d96e1948957a740fa4da5d3a26c979dc895593953573210b94182c8fa9d2729e87da6ae52e1123b9071b10644aad5f176184c8836196b4312f30e9a30e722dc54cb7a7d36772107d23e7a53d5b4f67613a52d51a6a34c913aa6a0e8717156378c91bcabba96e5d5350fb3d428476c64ed053d4c87d4f6722bc7d324a99323ea0c4caac5798a6fa6cadfea912f3984f65f274751e095a7ab547c9c6686b99ab510a939ae66a9e5e29e3f1919ac523a1a45d334257252c8826d93aa5564bd1d27b3502dc9e5e46e3b1723a266c693cad6e274b724e6d2a429cb71de5e46c9d578a949e3f21034cf42a55e894ecd586b314e459362a5462a5263149b0dea30fa50a4e560fa4c9672b0cd978959be3a1bcf7335b8929ae7d9665391d5085966c644766659adc498caa907f9dd324cd0ec525643d1f99a6d56c7))
(br 140
(br 139
(k 9 15 0x3ec99a3caf26a90d3c5782ce82751252d506b147c9c164b14391e9a9431115351f0341bfc47841d0d5e1f63ed06af206a994e2c5f68f93832a74fd162cd2162e58614659a0685aad1e42d033799c4795e458b9378af61a0e9e08f11aa1a7c0c238672d9a630d07437fce4b68b3ae939a68ab668b11fa8119aa11024a942afa2860a7423c40abe82fd336121825090216c8358a3c59906af93837956730e60b2fd5196c478ab2c98a9d0a216d530de55a8d0260d3458939468b14e9fa16e81a6a0dff2b11e7f8b12748f20695bfd162ac8f5983151a612c4c1116468ab2cd0aa1638b108d24c6763855ce5fea136829b1f23c47b15ff4124ab154863885a9a84598519bd1eb92b656e06599a61bcd3638859bc615cadc629424cd271468717d81d3d1e274873f54d8f83a95125ccc37b4e5e23ea79ad5eab050ce60618b4d95bfd031d0de4a9215789e92736a3b2f10f1f2bd5647ca91628b4e899a56348c5979622575d85c24a98b32a65e58c9c369531d4785492b4322250cf481a873908358cadfec9)
(k 9 15 0xcd2365a9169cbfc8489d619112c42bd06a1668a58a78dcbd0b1424eb0daeb31565b8ab2de4e1168d619fe06f536a6ab116b716a3789d536130b23e1528d2755ec3272ff41859cbc55c9cff07da132f479568d95330dff4d0ff45a7592236c33fc30d3ab36bc84426865494b5983796a8f0b38e9af2f498549844795eb51526f8588123e534fd6295e612844bd4eb311d3788f95e75494cd30aa55623a4191b4488f2831f5caa4538a7ae516b35b94d08b306ba22e9a4248b29dfa9511e628c910258a0d165aaa5ff2b0999be8a46c37d4e9e1bdfe16f451622ac9350b347e95324d9b0923e24d4228d8a54c37a8c932cbfe56093978d31bd6e4bd57330c237c2c142ab9990915e6f85d4c23c6f5485b9fe67408ab25e6f3fcb21567f99c9350cae3a1bc59c2c236a6908a740892a8cd330942ab14669bfc0cda09be161bc284deff95a4daec70612d51e35cc9378cd1423358a672a449e7253e3a29b09476162a46f2d493bee8e8f06d204a98e8a8d35931f558a68b5a3a1624f474aede8f2560da40a9a67282a6aa63b1f5b91b1af3705f54d3cc289764828a2dae54c7d862c44a91d50b04a9066cacc9a1a9b0923a6b88f5891f23d6e8b1925ba8620d2b4751e103432e5ae4f542b50c52826dae99a3169a214c15349b86f2acdb39338a129637a6e6d1025353746b15ae22cc529a6d649398ea9c234b250a3a6481bd4b8da6e8b6bb0dff03))
(br 146
(br 124
(k 8 12 0x1f4236859be9e2848d9568357ce43e86f27a8f2be8e0d3639f485cb45788bc2d1e2bca1558ab2858efd9c897956970fd4b6164b6428f1464dcab41abe573b10b2acb716e169a7bf6168f12d8596eaf4be57092721a7398184dd74d39791721d8216f3324c5bc0c253034e4cf3d50c7428cd324e7626cc512152d8ed39791f0c137cdd864ed2b55826e064994362984639dc23c69b1cafae9f44b8de60942304c2fd15e63cb616d7)
(k 9 16 0x12112193cacc718ed708b13b3935e4211e9535e562a41bd2ad363cec53da61264d8c769b5e4243c63b5e6a2a6062a4474b234dae9395cbc0df2b57813a59908b523a6f95a3d5223cd75986b9bc8ea5e37a3e060953ba5709272838d3059499466f95cec95c745986f49b5d8f0b1274795e1fa54a0cd3a78c12bc4195f270a340cde31cb96989d0d37eae5074f9c849ae61e06f54c6e3a095285fa548b969d3caf0834788357c9c1bc5ca0cd39d88393ce6571722242ca15993b2771d18a69cbc4098250c2c0df0b409823ed4335638276726bcec34cfb6bcbc2bd0653e1e34cc72cdaf0b90863b4c9698ec52a4bba8234d2d282fd858c534cb306d90aa454c2e9e8f212668d32cdaf0f12d858a13158e48552af0a130521498a6c85532f958c5284aca9a182a09863a8f12154a3b2f8190b0fb9394f85a3c85abc93a7616681b14d342e9e2168357ce453e161bc3154659a3cafa0cad0f0895483b965823146298f415450218b0314eb350c762eab23aad8b9a188e89dae6432f458a19a7171a6ada5f2b041d05218d911485568923a888ab4be562ad0b4be42b95488f43c34e164ad6266a3a256b142ca0c75735b21e8e89ec2445ae6572f0a74093d4ad42ab59907037cecca83c2c2c51e4bcab50cac87a5e56d2f37873508a155ccc87a5650956b313bad91d5752b4865e121a7a1c95a3d72d3638938aea7b0997cac1033d8f9295465f1d81adc8789d43e224dcb127a6ba85662365c93b5f2bc2bd3b391722e6162e6370f0b94b9662e51b458b946ceed7908304a155abc2be371d0ab12eb9a793d1524ad3e36255590a9255594bae6870f8b837d3ca78b94a63e97c7446e9e27ac50de9b8fb5e06c3))
(br 98
(k 9 17 0x37c2c31c37a044c86d37c85a6ab14640e42ff2223064222cb331e82485720e6c71868b508ab116c30a6aacff90a22c91f254c74825448b8d77cd049ac44618459f59222daf2144822daf2113b30e6e30e36f91fe8ec0c3e63a40daec74d89da5e7fc8453453c6d5631d6e28ca931dff41959533fc99b0d2f0ff958ff30e434d083a9a0663881bfd361f263aac84909484deff95b044488da6c61a264263c46aa0d77e943511666391d1870f35d3216e20dff2ba6d048189b2858ec1152638ff8bc4430d4254532285fa2a663a1d1726681906ab60be67a13b3dd4d2f12ec30c912ed761a2c29d565b92161acc348d31473b97987170a3296d36bb1c25f5da18649af5d9d86bb368230ccd9a8c335c184c36b9933b9ebe49693b54d2f908811fe952cc5196669b1e820ab84cf4cd7ccaec31f11f22230e42af41848517a79bc45d06af25e484de107174855ec39c8978951dd87216b93d14b4e62e81c44ae93a2772f13ac3a6c8592fb1ae4e9216382a73b8ea36f9438f90fb31d5e31cdf218583e93243e66c721eb35b91b0b322d3a43cd75c95b254d78dc858707)
(k 9 16 0x859f46095e49a068d33485a4f1d0c32de0626d8eb086183fcdb2b5bc0c40d334db1c9396eb311af942831cda9b12b4a98e61a35831f2165b8b7166579870b2342cd0a60c7642236c3234b708d57c2df21270b2dd8f070c3878ab30dae35c95a1e939aeb31567f8f9419aeaf4086bb1d170c3419926bbed07888398c669be4a1cbc9345c45e1e47d036bb0d820c32de065987fadd5221e950ab4de1ef921ea9309033e5af4115e2bc819531d43d5645ca0ac32b40d6e3f42bcb741d85f21527eabc20e56b7839f640c57be5ae811ae30c61c3cfb548418d364bee2e81c451212b5bacc8e9f71740c1869522ec140c7eaae3ef916631d8213b7eaac4cd5681addf2187397d8c38399c8ba6a7c82bea661acc30cab8fbe5fac91261572b59883a4cb36383063ec38190f25e3f55626cfd61c7df2d750cf4116d37f8d3223335b854cf62e504d74753d818ff30c4ed6e50cb761c3c69b5e4218e4b62f4f22e3f48f5998f3920663913550d30de63c2e42d77d837a4c47516b716e186d7859370fa59d3d2f43c4be16d7b6c860e05b478de40c952a506ff12a59941485522543988137aa52eab0b10d363967412c94d3f47ed850225e2ae9b415484ccc34d90adc498a92cc97a768b5bc1c43cd3498de558fd7fb5e56b9))))))
(br 97
(br 124
(k 9 16 0x2123eac496b24254c935e5a35cfa8e9351ae95355fa3f6aaa11ae50d3b14260a0cd7156c94a88310a5492ac96acf43266635c559aac99d83eb54559aa5bc3cd7a08d7044d4c71286c26d3366a4de3a4748335cb0932650584e250b24da285faab0a9418a925592d59eb141bd353f52a66b4411643d27291931f0fd5098b1d9d8d10d562c8425d931f03ea84d19493d315ab0f998b13248e87d5151d7ea8466b4421d92c58dc1c8d9566a8a12adfa2c4fa0a1ac9b450bf49088319d4216efd589f6724a51b2ac4a5373eac4c18e87d2aea5942fd1425198b3723eab6bc942668eb14cd5584dd2ca9132264fa4ee3ac516a2dc9354b363617426d6a4c9b42dd422dc8fa6d6a7d335ab010d11925b8c553ce4a5866d84bfa99a3351365f939474ee68cde364a53511f50d645a9a25fd168625caf5145b8992858a1825bd7d371d998a11476b0a94b90a35d2a2c4a12a516286b26f1015f9a235d469ecd44f61e2c4a1272955fa4c10e4b916c55086aa85015489e946a117e3fac4c14ab26770d)
(br 89
(k 9 15 0x2429ac2c8d8b70d18da4e4e19a9348485cd69e7f13a888cd2744a9a66aaf0cd9a85496295276222a4a15bc7c508fd5ca327d8a124c8ca1a9723286ade5e2ac5b91949892ac469a7a0c53e4a53d273f454962cd8c9614bcb1869d4fe4d409db0c3519304a19a9d55f3915e8f8892e4a1435072067ec7c47d2f5590d504c121b214b82ccbc3f50e3f52f1f2bd436b2e92f232869fd2612e7107f49932b111920f2f12f1f4ea856f1d15212eab4c85593d1f1fc4cabc55972975a83461a55aa421d2f2ea859a0f2b726a1d6aa3ca5c315110d3354b96f1f236565112dc7dcd63e524514bb214d65e7f28627a44a64699a83e9129988abd3b0109a9269d12a304b14e89d2557325095121504ba9d0bb378189d23286a4e175f3f89d2321736ba19fa5d12b1110312f434a8950da9ea84972ad6a0cb4546c4bc0d3b358f839c2c4ba4d1127a5592e434ab5a85f25d3b3597b5c274fe2b266a24d113234cf66a8887f4983fa428bd3d6e44486cd43d90d49956a713520f293455220eb92adfa62a5c669259493a524d15c8a186ade66485354950119ad1101aca74486b2484d15bae4346b30d21ab68d184cbcac8b75c89d808d186c5e86274254ca449a3690694b890a4cfe5bae6170f10f1571f509194041569938838a5cfb0d5a89ba1a4baa4890a78d9560ef01485594761a9962849cc586a324f10a45c7c9ea1a39952a70e21c55683a321d441cea8fa1e711a61a9727a4dd494f5f68c83e8eb270ea4649345869fd2ac9)
(br 131
(k 8 16 0x2153954c1aa5c8b74ed66033315e5f85fac4afaaa1e0c55c9bdae12f4f4643554ec523e2794e5fc9d92950c53788d274469aa4ed55068791b808c5137b6a5434834d554d93ab29d2aa62a027d648508fa4deaa62c6e3aa90133aa93d62bf13b88abd0618e1e13c88a5c4ed6a215626f6b93b0972788725e3e29c9728d7f276493304ab26233b25e29ac9999294e55912ac90fba4ac55110620c7d64c46764f1213793b888234ce629be722366f8e88f84aca4de9706f41abcbf64d4c878838885791d53a348337841ced6e4ec7d2544a8af4ea0d92635488e9933723a222b56b8a32c4b52a5932f22220d1d3789726592af3b9534cc9c8b15463a2849312a6f2de1e444b96bced170d16e1bc4aac57e1bc58b355e2dc54c6ca6ae4cd8081164b94e8dac846a2d6f3312a2e52e33488a548d3184ba349545cee1ed1)
(br 96
(k 7 11 0x589565c95e7fa348e9ae8691925e7fc351a2844ec944391b0d36c0c2764a13ac98c972232c913d26e3ed7818d710ec90ff87843cc67f1dd934321e105196489b6b8c93ba4e1a2bcff43c3fe3286b262e9510f4a887ae51ad1)
(br 75
(k 9 15 0x23266c44a113b0123a648d52028d17e4cc9e9daa88fc44d70c5a9a32c94a8a923246a229d35446ae51623f0f0d2d707d62a32c924a8c88d2e450d3327aa69d356aaa908d19292c453a6a84da3269235728ba6c8492a3217311266b74d6024a82ddaa5cc04f2142c93ed2523a64c65fb1709e4d97e1bcc94452a464bf07155aa6a6222acaa44f5525c9c464a85162543087538aa44a90a46ae4ee1aea6c84c91af110a8c3cd7b58a14066a50eb2404d78891128656e7650d4d56e5f015ba2c4046bc445ab265e25488a3488a64b9b48b5324b9a69dc9a095b09c43268699c46530d24e2847d2764a2e49d8c92f86835543251525f8bf93a5f0d18a2dcb2284da1ab515052954c7e3a2846a9124d6c2c523a2853b1925e2d52f3ba325fc35921735f222368df3708d6292a1921c4ba9d5a9731f6bc0c4452a21aa96690d8790d29ab933602d1)
(k 9 13 0xd58098a990e29d2328784126cbf21e2adaf25464464bf55bee42950ff5f89eb258a18aab3564a8c88319a62aacff80aa46b84eb24d7628957d8d7928ab2a435ce29d192958cc0c4d823532af1264d838c7532b53b83b97e990d738a75161a4991ae47cbf22d93110d75a9c4388fe2747f4da3221e64ced7eb14a8234938e864c7e221f6033d464979fe878de9b1164cd1d469433e890d0c908c988ced2abf54c3423602d12aa2765cc7e1e648fb6b8733fc5f96e9d2e51618d1913ab72bc64a562e48511116484c68e921aac7c5557266a3b191566691b117a1bfcb946c05521fe9286a956a90d513db5bfd53418fc742dd8a7d8445169d8cb243fc9d5ab5e061723fd9b01688276aabf1f6d70fb3b8c6c90e64e9728b16e3ec274c719648b780c5c3a8cd49446e6a37becc64651f4863a4445cab28ec86aa2349a88d88afc5ca36b70c6ff80aa48c85f94f1b49df62dc2864eff0d550c942dd5199a831f8e85bb1462bec8e850a228b4ec659249c5cc7daf0319a2a4b91fecd80b46b689))))))
(br 91
(br 89
(k 8 12 0xc50514e655cad421921f65655839cad8e9962850a1f25242589614b87550cac55a1e43e4a8c9251036131497112264e2ab27aa1959cd3b0912b409a208395a4d62090a025d3e92b5047d216a08969fb6195d3c9c9faa0a571d40a5d8a44449d4f95a1f41404404fe43c93c042152e478e71d8b97423b25424c64791649ac40a725424935087d23c8b699d53ab9044c95191c486a4a95895a832593a04a1a66b1844ccc1f6c72b2594125cab93c048c8a39d61a20603114e83ab4480a521f61a1d5a29724aab5491d42c3ad0480845a0a7497a56a791eab10150666859410531f4bb0123a4968217e5e1ce16819587d12b9790110b2ba0a05a2975c8938b94953a49cac53d3a53d270f116495192329288cd3e1653e56d149a0d62cd)
(br 124
(k 8 13 0x234649f6670d0155428d2d5072b08d958b5236670114220683a844acd34cd624ac4d95f3350c3454c051a41c94a3657cac8dc042865240e37251a699c356a4ac1cc8babd56458992858f330c78fc0d8b1d1aa354c79991d326063151d928d10e6a1081928969f5a2b5354a1a06112509b5566ab16570923ab090f4ae824e60e4a51f0938d90216d6d478514f25151a9b24c83588a0a6a949cc834ccada21527134420d62265a235063ccca2cad622c4996892e1a20c97a4c49a3449ac72b0a2cbd2d5a94f54d0c10d1168fa2a14d55a91b434c754cce02cd)
(br 131
(k 8 12 0x18b1d266b92560e72b4e820e56a16a8834059a18d0b4cc504fa22e3e1cc494b29311a8350cad72a913224e57cac6695f3b54895916b94990f4ac9d92b5c92b66aa4978a3c44b915e8343e768b99854916b969c344b822d2b54a35724a52b10f4b90145897252859ce5733116252a925286a66568366b445089914262a34142629ce1e4068b3314550a0d5e26ca1099a0536c50e64ed06498832a4de458a968a34499a69d5c89b256990fa468f64583d91b0f4dccc345524ca0d9ac7)
(br 75
(k 9 15 0x2d48e95e66cccd31325a94529b1d999a72b062c74b911f0121257973192570d99959202868faa6d148cc24808bf86b341f4e635506b9a18b969c5c466124650166880901a1d14d5578a1c95194aca187923e67015c8514d580a355b059468999a68dadae6422d53b1a71d14388b34b688324e565b52b999a6b986a2c1f54386826695b24a67d10d21b2b99c753a6a85d116435018b91f50521406568d0ba8fa1a0de5d95b55721438bc944762f19267012870d0894648fae68280cad9aa90c52764a314fa5a88c91250c7c38942274c540a6e3a23b2513b1907d5a98b2b8486a91aa91aa4688fa1ad523492c76b6815cc0c4356a21b3320d5e040d8656b5848868d350d33808855d4fd536568d5c96324a10246ae60286cccb394723e97c051621b0f28b018bd0c399290ea0db2540ad440ae48d25286a66d247d19584b9a6cad9ad1)
(k 9 14 0x204c72748198eb111a1364751f035a93b1907d22c47438b3666c74ec0426d622bc8ea6d6a13671206699927d4ec344d88b136c70cd4dc0d1a19c99c04c923a64c0d3ac50e257880bfcfa11f192570166aa44ad1a0faff5a925404638a5aa5ff2b66b4421c8cbfccd5a9331fa7334d3a2033320d5e3fcaf334b91732145895a348c87d80bfc47c23d1b018b89d24280a34d595ae45064a11f95d06321bc41cae02cd548409ab1d07d7fa3a66b1413b457f840bfe3a8484e9459b1921217f2b66a3b25818578b50995f9f5fe051a0afc8366866a6c19d1aa95ccac22ea95c897ae48ba359b01688730e6ff2e4cd0d37f97266a2c80869c04fa23e80c5c34d1e1a641a35413563f2b5c846cd5a0c9446cffa0c6423e6620e570166aa44651b23ed58e89d10647e3aa95c8a88a94ac6ac76832515319669354745cd046689d334f64e51a1034d4e63b197fc0c4044ca06285072b7f820e568d26d7212f42e1f2511a4cc83a0cac18d1e5c8b1d05530166b46b689)))))
(br 85
(br 124
(k 9 16 0x2d43799223c8fbf502c521e8f8c53794f43d26404c50994950162a044356a9397a6c5661a0df1f4947e91786ce5064361e092cd52a4958a73272a310d8b9522a4b59a8c54e46a91aa9aca0e561a4d5112b5152408da102611a51ac5808a10898f8a12252b8bb1462912b56491722e952d44356a45d1b01a291720480ad44ae2e0eaa1224de4043f6666f2a699a5717256b5408892d592c58eabc4d864a842932b55502957e86d060cf4da255fa6f036abd42c96285fc2c8fbf4368c57ecac62c764b0923e34c50a029946810a9354e6a7e8c969cac589933b21286a4b0b4a8928a38fcec34e4b0b0675647e95f53399414844ca04b7a5e976990951cad8ad71021bcb09c4b0899a0a063e0de0d78fd4532711398b96a315328126a4d53207f39cac4ed52859952623e7142c35d272f4dac61a0b29b08bce49ca051ac508f8b9264e49c9947137aa602cd)
(br 89
(k 9 13 0x31404b42a3ce240440c951f44ad44ad0f3252a2544465a996284ae5a7f2170f4e8465255a98b1d0fd5098a069a3e5e6d23efd8cb250f091025889590b87a5c465f68f4a8878a7c3ca67d82ec949291742e9f0f40a5c8f6294f49c8724a808929fe5687a5c86a3a0b31d25680a230d3a8d342c62a3269a174f2324854195a0327093c968290840c947580c74ba8f5aae447d4242c7ecac9914234e5ea74a8fd34c69a64a743c938a742632495098592569cbd3a34d0f0e249c9796a032f5ab5c465621fd0d2a4e214f7da567f5c854dfa29efb62a163165681081299f6a912940ad52e2223eca738c341ae3f995623eca738c642ab2f8c92f1fe4f012024185d444fe53c4ad2e5340b153a0a7868711526512651c96851d632b10629e4a980901464e2314b91c4ea434b929e04112e832795b1502b54788308184b5c49a9c4050a3ece649cfd1ae8ea829ac663e870679a926409fd42cd)
(br 96
(k 8 13 0x3f4d33ec8ec947f88ea3d0e2355f1923e7f88357b142331d5a91a2a69993330a3c9762ae42d4c55785a9398bcec62cadfe45c57ad4464d35396a592568c936c58e849d2995a32b508f3388f8bb157209ac051aaf064a02b53155e23497ad5732718a4290f4692f439363155f1d22e24d0f95bfcef0d11e5f88cd3c8cc7c97a8e9b8e84dc652517e9d11ec58488eb14369094e91a505398ec645354b3154e5ac35fe12f4963a811028f097125465028f8ead47da357303101202869093fd42870ff53a129b4e841a8a8e9ff0d083579fea14684ae2e7da344694f50846a855e234814dc744393a4cc2440e6a9d839a648d95bfd8ac7)
(br 75
(k 8 14 0x69b150911f9998aaf18acd21647d2b7e98a315a6b9049a032b978d71f64cabea628a8e88ec069aaf11ab909b80b36666989d2d4137338eb144d8992d656cd0a66684069b336294d5aae435d8a1bd175cb4d030d03accd5e14e7dd4ca30c595a1a92b4dae2a6d7232c945c7e8710e65d242a0b558a355a69a8d7274fd409932b8491121e1a6d743e9b2121f170c534cba34c6ad1c698d3a389b314d337d364225b0b1aefd3149db4d032b5ca5407ea058b1d999a624b2b1923163b53192435010e280d34d2192c5ac8891c4195024490138b163b335785d0959769b214441a637a3cfd2eb1490a22474fd3290f2432b2eb54405215063a1032505d47d3656b50a690a2280a357206599b1495ae453573111f6868758ca567106f47c059aa914e1d56a47c4848162a6e3a4744db14c98484696a314b592a057303)
(k 9 14 0x4e95566c0c6b9324eb1c66aa446840d62b54d88d1ae1dd5e2a536b51fe3ed0f1d55e1a7596ba74e30d0d54c8af35d1926c998af35ccd639c426cd763b4d3a3fd1d266cd54c047f95e3fc278e669b5c7da66af15f174091d35c8ea34274736ba658e1028e9fe9b8189923caf256818c74ad019da3a7fa6d524cc95aa426656405194aea653e66c723295c0d9ac51335f839cac2771786b4d037f8ff43cc9848730c639d4c86837ac64ad36ba5439847ad48eb150e5c88ba1c7f87ec7cfb84972bf06f95b5d2a1fe11e354df2b8ea6c468a0a548d5f8d51aa5d2351eb9548538d34395e9d1a631818546af11ab947ad4274d34395ec524a3263e7d887ae41f73941a1eaf8b88f98aff2bc578de5058ab995849cadae9515908f95c753624b5905d62c755e47c5051192a3f1716a6291f31642204628de5d0ba61a0cad015caa43f97e47925282a8c7c9b8e91d8493d314628c52d4eb197fc0e9a89)))))
(br 100
(k 9 14 0x69c1c39be440d0d4eb043561ab10f98091711ef96290734c459c4c586ad44648dc050d5a8812249962acc21d17598876083f566873ed4245c8710e5abe44a88723d32b3628bf2c442c47c5d2ac108f97acc11e5093a23d2b176084a90a8f09547cbd66878cc24286711f61a26489598771423eaa53a2a4f91f62048b9d89ecce3b0d2cd8a20e304ee458c141e770d2325253580927868812258ab310d5a8a99f501424458c73b62be50e12f0d46454b546a89dc35f2c5101434d538889304b3276327e899a0286be45392eb362a1c80a326282a4a195b15f211f1943582638b90712183b144ec6450831c1d326283ed63074e8990ee41966975ac3616af0c5a9895a54f9a19a621a9925566095589cc5a98aa31f62561a7c916d32868c9a6b318a1075ab1445b4e1a29df33b43886a541f7072932b4352ab112ab3498f9086bec6f4a982425f29321a4352eb50fb4e9327cabc3d8a79f5094a84bc356ab385b5c0e6c523249c6297f5d86d0c62c0d4e1434c95350d6b0d578c509545c64959191dcbf88c344ad8b015491916b5b0a74acac2844aa8d7e3150114e47c656a3155f1711d8c97e16b1953c0d1227429c4090e1ed4e9d8cc0c10234d0c43c0d4e29c93a8669a3d6b0d084a8ca72068ba1e322fc4ca8c3990350caaa786a5582ff)
(br 106
(k 9 14 0x2c43fd4e31ca957b145791740d6a31d03588af6292b250bf1625a97f1d4d8264b1106a98ed1c41a7759578af12b90aa41532b90ad5ff0d13350c9d11ac557c04146ff5f972334b93fd5223eb9212405fe2859a5c846ae5528f23a87a02a70a13d8ff2e4cd408b94aafe2e3fc9ea4ab508f7f90eb905c99a4da06162854d7fafe068910109b34d7254d5f0d173034385caa4203695cc35262bd0925ab91728ec0c23cc55c942424af25ab990cac4ad6a2fe3a6681dd2640a0d722567316a8357c3616424404a12057ecd18a9293b334389431d8688d314889034380abc43d2b212834088eaa495a03331faa334cde4e4314d33f5031d1a640c050eb98ba5c0839da3b0d438b918e4c8c73f8c7998b92a4de9b1364a98ebf037a54c70e699c34ea28b210dea916a37c3506af85814ba4aa2b18698e0fe97c34a154c742547d286424752b5490b0bf88cec95c9e1ab949c1c5a81128d11a9724c49a6e02b5668952849921a62943330b52564a20438b361a2358a28c85d15427510d0c540cae2e254c528aa185a0c3162e18a819dc055ef9)
(br 127
(k 6 11 0x8d2746511a4ec0c46b1c2fce649a066993a4692b7e9ae950d38b88ec5d1a1af454a88e8a36ba04770774d9646ba556b0d)
(br 73
(k 8 13 0x10d0bf958b525e5fa561ac121a95c1c0fd7c9f64a2ce321a65ac1c1f53a0ef0730411a5997be56a9b86c744ada231cb31f31d13a43d2a671f26387d27616839288318e59c7633090fa3f48319d427d820d0fa7a4e9590845a344ad7e87a561a25f1d53c1fcbf1be167eced8e21493cada20ce329fc52c1c50632ce69e20c8f93a74878ca31ca39fd068559ae431e326884b14f8799c3f9f610a8f125939fda229e7f85a0d6623c8306f3393b879070d7cb344658e1cc9d254858690d13a86a55821bcfb10b5b4df2b0d310b3792f69a564a4bd270ff3b7dc3452cd311a6f978af9fc49616469be76c78390f12b3e9fc85a744950d8587f1e656cd59890a5229e429f50995a544ad9a1a72b53c349786f8590d69c95f2d7)
(br 133
(k 9 14 0x12759ae421b172d4d141abc4db344a9324d899282952d55e47b5c4798e8e82d61a68a0d5e2ccaf6684cacc86abc7da3dae7b1827c96616686c74cd3388f21a7c9a2af418f940c7db1c4a932b36ba1c819a24ad03868af34cbf638cd15e9519ad18386bb1c579ae95609254347d51486a4ad713668b35f235c4aa1c8f5992c2fe1a16b0d34486b045161af9578d12d43f6561cd2587a542864a2cc60966838ca761216b0d0b547a548ca1a2750d4ab0486be4868d34eacdae34421a9b68be4435254188750acd9b350835797e15e8328e4a7d8cd6894535ccd149555a235e4b097c8af26d82424cd49cd7598cd0419a69d3e91ed70fe5fa6c878869f5ae2d435e1a7d34506af3d84368a8499a6bbe44763235d1d86b041fd9a34c849fd2ab343a044098e35d1e2bc4db5e1a1fb09039abd2ad70fa4ae1211e7d6bc943e83ecae8a15e4d9f5ae0ee9b66c35f21fb0947436b5c6bc64a2a3a255af0d608399f41ccfa86d145487d16b0da2a0c46820d5f392152ab918e435531d0734688325a734a936d713220d424ccf94db360e6f)
(k 9 13 0x46492a56689f499a869592523a3a9830d8190369a6c4ad0d50e1e344389370d21a8d21a9d3aabc6893321a68d4e0e14e478791bd370d7c89d28566cd11e4d9424a8fa1cea64ac50a4af9a19a62844ab4d66d717240cb39399a3ed190fa6999a166fb93c367240cd320f2d0f99289b86a0e7d8e9071ccd309569c34c724a69be4669a6b36b89531d0d106d11ae6386bd8419cd74aa6e1ac1266206a61066ba54c6475160fd57a0da3071fa698d14948e86551c368e1fb251a26b99b0d9abe676871a28c97211eb36690d256811438ca1ac1578d113b1910d43d1153925435193ec92a1b0f47b342361a21a992349d284869a3113a886a3492a7506af3d866a3c8ca1a4950d41abc5c8b93364a0f941abccd868b933633391665791e23e328687ec950d1671940c750e12a732bc8cb3457a3e4764a28a4ae3a54abccd86be44251d8c8af86b04df17)))))))))))
(br 124
(br 102
(br 85
(br 128
(k 7 13 0x11f0caa730c538de29c6faf87523ed561a6c21446d339cd54d532adc4290f6aab45398610259ccc3292b4ce7b4114e194ad99cb56ea516e5145296ed58b94e8d1391c4de27281618969941c4de0e26f61d54ea06f30ec659cf52d52aa48da224acb72a488a6e1a152652b63a040a1ccb112b65ab5081868ff2b63a28a8d8885490a40ce5498792b063469031b2731312f40c4682c5)
(br 134
(k 9 16 0x95a544cab4254b72a62e1fa3f99586911021ab790596ab0d23550d72b626316fa315fe4ac4d4e21458b13b58ad2564d4d5899667f12224c3496b49c4d5afd0de49888d7e269b256a98691462659b154e24c549aa8591da99bc264a962837ab5aaa2c46663f471354354e262a649a9354c4e2ad0ad9aac6121bd1b0c58ec445552a1aa951aaa93298b3961cdc12a4b4f6764ce5e0955398755132799a8a94244ab0c99408850b71bd3645d2a315354c9e6622561c52657e2659a9d171361bdfa194d55556f3317e2889b27afd32b0d22071328c3549fb55136569551e4ef3558c3c619320ff5493330d364d493959c4ea4e51126661b540ee9b388d788ac430ce2889aaa93289120424e6240a6424e62d52d67fa6a7113f619af114a838a4c1cce21c52b5307737a2218e3b9aeaa9be169a96f33212b356cb46a84cb1488a6e3a23658a6c4c529309294d4ef6187885aa20ee812c66a8512a99356561e41266d4c89b3cc455ab5)
(k 9 14 0x26cff96861a2e84a05fa30cff12259a664ed870f17f039ac7c4d88bce440d05fa43c67282d72fc6b97e0993cc3ec271282919ac4c2cc59c3caa91e59a44b0a222a4fda0b5e2635c4b5869114e489c43886bc24c319cbf40d84488ff9593b87884ccc54c4daf411416b93b87c463f3d27a4d9fa43d2d3f54a2ab0316a599870f9a861ac62cebf0f8884797e529412aa719acac444a723c6fa09171fb415fa444edfa9a853cf4389debf0f898b68a5af9fa9ac3c505fa425619ac4c49932294c254c7737c2c2361e28a7e9868242e5b116bcc44b6221fb3387837cb61642c4ce7a264ef0f9584ca1241cac538734cb1c3f96e45dfa16f0941d4c879091bc6ac453631d6e13c9545dfb33155295365b83fd4e5acde6b0322e5aace3e123490f3312625ac7413338d86d22c4b323e59d8484cc4f20774ccc56b352a288922077afc3e626b91759cf46a926488910858e8953566a71539352c6125ad5626ad23a1fe40a670f95911099c45034d903267119e8a9cc44cc455b372762d44ced23c9c66a57c52cee622bf330c663cee230f136998b3958c34ac879116bcce7b418f89bd440de3fab66e4ec9ed7e1f3108d1324793d4091b1d27ad72b66f1113d3f61e14a40bf65611fa998f3d2732b6bd0626c5)))
(br 95
(k 8 14 0x435010de235fe4c46320e16951014689922680a35fe3fc9140526a71263e88126443cfe85a4e1a26e02b51354b5fe44cf6263131c52644c96a649385ab43f4ca46d132629a9b5aa122d54c89da2ed51a47fa2f0f4a886cd4d5135689354b61a7525296a268f935988818682061b0b418633f50b87a555e4050d23a5861a1033b80840a030d3ad55351113fe3e26a75989112461a955480ea4ca6ca98d89b1f5ab31136549114a86aa22972550243d330d15235537015ab0c2650d12b25623c7f8795532d10514588995d32ad9a91755423f5380a1a94aa4ad32895a868988bc34daa72729aa624a51744d16ad6a8512648f11331b546a9f435662ad0fa2662240c345854d95b4446a5696c056ab7)
(br 90
(k 8 15 0x20421d0b2c457b0c5563a41917878fab78d91d43cb10536a71d0c70f44add1e22e859175bcac6192645d6e85c3c309f5ab3104d98e1e4c4818e88790f8fcd43fe3e839119ba631d61b148da2224c449331325b116aab498a2242d119691343c859ff2b9a88309352e6a45e5b2b11e4dc3d6211394a2f2b2562b627350838388dd36572d5bb445387f9fca94786507f41b4526216439d443d84990ea8ec453610a4c9dc9b25a94881aaa0c839114dc74264fe4b8b09fd370f6192b132ad136214994450654c24ea6d10f24cc455b4b0c64c8852049922c3d6e1dc499fca926c2065a94aaa832632b43c0f32d88ab5ab0d0658d9fe11e9ba28b324c873fe5a2231d0a926e1b3313686cc4549372d6191b11b43c443790b1747422c34318a9a1b3346d0f2d5b89798cb72bf1316f170f240c449896e4dc35ab01)
(k 9 14 0x34485ab4106718689dc35171531de1b0b2164ec7986c455ad5095b461a404d120e88d14ca1299991fa9b454a4348b90d44516ad6aadc4467685931254d18f86a92a3aaa41aaa90cab79fa3e918690d47ca580b0c58a022b4b19da16050cfd84a4e1ab114aaf7f8d5136355225121a56891295a32920284895a95a2631023188698aff958853158e995b8a1c3450e1ab12cc46cc6244a559adc1aa4098d2aaf6184aabc3d9363f50b5790b45d661ff3562a9426d5a1fe49d541dcad26e5f358692d0fe18cb397cd5a2b104aca4afa2f1b3fd4e26468894bf60e9557b0c24c9aa6d6226d5a4d4d5488a72b494a6c59a2e89528a51134aec25692d11e978ff4368cd4868479073163902c54cadcf2404d11177ea16ad3142b452b46524cd132ccd14a51710a62a661ab71521d52a68911629662269ea549a96ed19493f0d2244814accc8bd0c244ca4298a1a4814acf61ac31528587b077978fe4ed529342d5a4ad175b8af2dca507186aa42be9dcf63e0e2a986a5586d54b80a76acc512a91174498a809111c531405aaaf053cd5a2b128214e3ea2ed531e62356020834cb1d8a0c74ccd496a2ea568add1b0f))))
(br 106
(br 137
(br 100
(k 8 14 0x2fcaf39cc4314b7439318b839cc6da16b3b16e879aa3424e765588b29cb52630943ab4539564c68a316428b84595e8d34c22e42c53087d11a9129443ab4b72ac284ad5b86345d1a234812628b62abe9616e61a1cab1a7179c830d1731956b742853bfc4a91642b0c18d4e22d6e2149561d7c7f91e30d5f3b2be69a96428b723c46922af37c5cab54cf447c915587d10ea29575505f9574b8bcf429a8a214a730ca955cd54215244c444491f4ad433962bf421335213312bf3339917116bf16ead117509352dd22af069a3d6a5092a0e26d25522aba58a322eaf11a45ab49518645c81578c345d16a122e5187eb0d4e117328faa75b88b9f55e1b49555a467213b45cab444d33d0af12ac350ce49ca7a910de5396a8b87761cc5530d)
(br 135
(k 8 14 0x101314224bf576622ad8a2949cabc39a72ab80a342ba5a94e8d9d86f1ed3211b3b1429949846ca56e1ccb491a915590912aaf13284a459ead26a4e58a14a62830923414aaac8d031a9dfe5b95624c8b61a8662fd2762842843b984fe34ad46796a3fc56d651b3b16b47988b730c5acec7f98699122508a1246aa30cb491a91a5aac254a157b3e6a0712855e48aaccf1269ab0c5696a30d534708da5ade530d0a94c8bf9d845aa44ed16ad0378f491a0abc288c557cc6a7141576622a4c52b642997f8a922c122a129ebe63117295b82454254adc4892a508469dd32af6783f94e57a5424542538915798c19cf633d26a91428b6184a877529235f12231d4b3b15231b0d573d)
(k 9 16 0x37a44c50910c637cae164e5fe1d49ea459eaf1229e85799f3986b0ca78cf9989333ebaad1fa436162be563f430d4230d530d488871bc84a8c5390b3799e912127f5693d18a2be5626aaf13d30a960227aa148a34958950a99fabe57a8522fda0aac52ca9928afd2e1a14b3ecc4a1436562dd4b2968d087448893193640d4b46cd42350e4788d558fe0ee7f2beab4dc36024849b08755c0c3792667aa42acfe0feab262ff4d88b4d5312856e26d534b56ad492a1a24a9e9f4a5c3522131af9039aa3446c360214b958859d64a7d26252e570d13526d1a1374b86c056a2bd0d22efd1568194126cc31f6726707f98cc75748d9889b42e4a52c4de861875585ce61a22f3928e61cc5fa750515fe8ba6aaf46849a2e619553186c041bc932de8a22d35468932dc5b9747f9458b8ab45d8e8d9e8559865ba169bce48bd2e1a0deab273177ea454211a85c342ae0735049d766a122ab0fa48b3cfe0c73e9175d2d51a2444898e24cda7d858910fa48a2d6f551312866a2ac3eb3cfe2bca7a2e911cd1a07148a2d6f4b56afc4ad018b88f11e8b90d26dfec75492b090a6dfe485314ec8d11b354350f015a8a321a80ad4485fea15f80df1743b14a54ac2627f1bebe2624d53136ad50f01245562944f48ba347da7a84529432b1453e9560639ea1c21d8e7d50c040e33d435522ac22f3d3daa4308ff24aa5d7e7a6350a456ed3)))
(br 97
(k 9 18 0x7eaacbf2845fa8296942254a9294b51faa1aaa0c4b4fd5597e22f2d2aa96bf5429114d4b42fd2a4ed42fd988a79134d222fd62850552ab0fd4a9535f50d3b9ec3c8187d0975394654a5481825d4e4c55695a793128d12c5a68952fe5a25a9aa85fa157334ec489524ac4425e8618ca99d88729e97a5c5e7ac91555a87ea857e25ca911f4ba549d8a98d82a46348d5616a19680679bef65452a1be369dcb6621433b9eaa406f98aa52a46c98a7b3b50bf44593b4bb161e4845b953313f49d8a990cf40ea9daa42a67663508b691f1be62a94acb5930714240d7e156a509740ad44b622a910b3ea843e8a196a46aa1529519ea110745d0b4b952b521610b4b9f56a42d42bfa3857cb781a16bf1b485cb6732510b2fc7fcdd422ac98afc98ad46795e1fa955f818d9e7fcdc25e16bf9ca84ea038cc65aa9081aaad425c98ade7e8f9074f55e4944dcb59e7fa8506152652549691f1fc6f32aac23f439e9368386f20eaf3fe6ea10ca1cc7b1bc8b50afd220812fd4e1c49155a6425e6220e914a898cf5073884a6c27113bbc8e29132aa41324ba04ca3ead4584a3a77072fcc220e99a36a950d9e26a2bca77ecec8bd0e7aa18787d11fb08499c662a912e1c556205460e33154a54308af2fcaa4f4fa7f85492f1f15245c6eb227a5fc5c5fc6e62a109dc1ce22fd2a13b7ecf4bf8b898aa4aa9fabf8d83e8cafd153070febf8fa45930d0da0cb0d040c7d1b86a857e23e9b14b929f41327f26e970d5a825cfa86ad445e7a46e1aa1295920a71f5334d1353297f0d22e2951614f4331cf61f01)
(br 127
(k 8 13 0x12b2b6a6a1cb41f6562572d509032a55ab51461f56a4a851ce49127b035087b2064aa3448add5abf0b52dc54a9c52e7aaf2fc5b94e5fd0cc6294ad15a50abc3f53d4b49ed2e2ea9418950a12557e2158a6318a56aa54681b2442aba23535a58a6c7ca5cac2b69b1b5f831a222575350e2e8d14e56d349d85bd0e2f3d6485bcac8d85bcf53595a0c16b2b9a96e9309ea84a55b96a11663cf53556d0e1e13d509471769c0469856d2d6a2a4ad192a715ab51a642491a1c3e5a14ec909946afcb50a764848a9c48a657e18d6b438f8bf11b0f4b49ca964fc6315a548a72a45a9dcbf318bf2b4e70f98d0c5b97e2fd4654b4e2e1062dce6ad106a909cd2c2dea6a5cb62ea116e52ca9ce509578969cd3912d98aa54ec9132424e6143172669614699147179cafc428af15e8d142b726e9654ad6570d)
(br 132
(k 8 12 0x12d5284bcb4a69f56a1f59331042d02b5aa92d95c9469a1e64888a1e64c7d2b7eb144d556256ab2fc256735595f0f4c87d2056a0fe972040e67155a542acaf388ab2de629164c34498bfa184ab2445883579c42fc3faae4b110fe5b84ed26bf2568f8b786aac9e91a590b4351f23f2b23e16e499c49186c3c24e76a188bd0d6ebf07186b24e64b44d67ec924aaa87f31532494f3210a1cfc7710baaa24559e64b110ee21eb73689b42c498a6b796a444b63e45c3995f5315677256cf869c52e16f1f05f96e5599f558895548c9606ad)
(k 9 16 0x16e67a16ad10b33c85cb55a5ba8429e22959251fb418d896c961643496c2c56922639531199aac86a162788d21a859f542bf17e57d2f44556d316e4ae16889422dd1142cfa2a496cae1a4450b2848893c4bd2685aa55a4ec8d12f439265b9f4ad43602b50d383a1e2023ead4ad16a69a1e5e20ea1202b52c631c3c4ad2921e0ed35b827a7ecce3f11237011a69993d97c3d561f49490e6f264b51a65a93951cad96c96162ac9eb245bc3cd312b508b742cd344839add0b56cb62e34c45da664a1ec51172670f9e91729dfa92a02ab26213c8f25d2b9289780ad412f0742e5a22e9729d9211a970f655b1e1ead9da940ee9592b5a97e7d4b6162d4953145b99e4b616a183846c5c4e51b1b2224f62f33808a0aac319252d5564e4a98ba0c2fcc939a72a31565a8ab5f90d41d935310f18a508fb412d56e504b5558b56785bc3c5496f2d8bcac5a992324e626f2525aa9c5c2792eb5418c928f2d13992cdd2b51c2c43d8a5490f32452ab6be57c9b11a1ec6f50aa4fd678a10e645cc74191e4587d2a446ab4a13dc3c2b4dab5087a9abe8bb256e1b45062ec512b8baa4a992d8bd4412a80a967a435114dd7cfd5589b2b49686f64c1c96a1f2b85cce6219367086a661ec714155cac2acbf9296a14a45d92ab22e63a1c8b88bac8b540b3ee68322e06362b24ad88929444c98384d51156cb48bafc88a6a4acc6b50875a8ab8b917398b545cc6c986d4c92a1a4350720f475093551ca521a975695628426e8f0d21b01296ad5a90d19e8b0f655b1e1e086a2d1a2bf0d7e91722d8a8720286a7aab64ccc86a1612b46b258a20225656ab2fc2b62ec939895aac5592b85afc2061ac99ca8e76af)))))
(br 98
(br 100
(br 134
(k 8 15 0x559c49516ea114e5188f12aa7548951524aa9ce6ff26603b468b542656459bc459ee764cd0b212ff3a8a7424b531847aa5092d55615a54a2c89a5c3ba342ae670f0792052e156a94788310647d4d3d508832229cc4c6346d2e2eaf03da5c8b5688b54854bfd4e1e44746f47aa41c5529555b5c978af0c2a714e9508ea27170ca4ac267a83a84538899cd16ad12eb5af837cccaea9c56ad441cad50c266e25457a128b85d23516a10279c4a18484f0ca46a8516ad22256ad696871590e31d0da3acc41967a8b5489eabc47cf640a5c4b95e870ca8b50816138c263e8bcf47741d2ac3)
(k 9 15 0xab30e0208955b0e071f09594eab6b84093144444c0d571f405874d16e5292b6b91f4ac44a57134055e8d11343829e26878d909037d4cb343c4c2266d4b90942b5d56ad0a730c34e56ab87a2221261cde0e087d85119d93b2971757842a971715e52cee128f2121953b61cdc45d33579116b84a95252c451761857a84a52b612ab109b184298ca95190995a860feaf2128350cc3a5bfe3e1cc88abcad10e21c4bd7e8ab711643902c30a90af294a988d2d1f1710a2162e10b1715242d0e6252c4692aa311ea988bfc07350c2531428952a48ba26221875345e7214e84a2e972cd5aab89cf4a2a3614155c4d171179e88ba868309958ab5447f956a12768bce44592e08b30cf54a0fa23d4b3d548b745cab3fd13118fbf4a285098d6e14e8122644e8a10b139b9078dd7c9ba3615ea125ca740ced862d4a129c80a268f222978af4fd5f53e2745040c4d8623e2be0e630ca56a2e773713ba788552e0230e0f1b4389723ec321c95abc8f14b80d14428af23e971b8b861a84a50a51864f62ea1a5abc39a06a70a12568d2248531a8c4284296b2b45d1ea97f8569c489186854ac2a51e4e4fd40897222b54486f2d443c5c4392ec342c4c508c3222b545d1230c6b96661cc461a850a1395790aa14087125c5aa3c57986a154c7c23d5252942568d70ee8742c05571d))
(br 85
(br 135
(k 8 13 0x1332d41e66280b0c8fa275d0d39891f4adae4e6268d1334d899c054a4ad336b96923626ad07918d3652a1261888c253330e7618f3b26a4be23331fe99935295a72b6b93b4e6273d05293330e233b8f84094ad72763fcb72968309958a51a66f277092be0f2a59da9c3fd3d89d049e911294ff4db0e62fd111998c730c1cc6f5389b30c9f338f8204c7b59fe5111e2dc9ebfd0a4f50229cb54699c52844b1ed64fd314f5fea989c744a9321bcb75092b42495ad5175793147495a6b092122dc818eccc2063ad32964d6be11b6b9dc4d362036b10a2153246cd42367697a3a816b839cacd344dfe4ec3f90a475029b26a7f90250cf5870d)
(k 9 16 0x10ead4049589b8083ba6d5b252267f8ff2bcc32223ba6e022bcff95c3437902889fe2062e184c122447a04185068d166adac8c326d5230c40abc309028780c745a986565113f61242cc3424fd9292f42d1129492abd13037a846586b0e720fd8595986abc2be1a7ec4c52850cd61a295fb090a7182b54261aff9593325f0314e9d90b4ee4aa516a2954e37c4c3f495a5f0d0c74aeb3253793d0eb258888198250c95139a8194a12267b1f18250c954b0922642453cd606ff56860850a963e15ea195c2413653d7e660de619534b0a25a94e32cce3f11063508999bd1116a814395f2572f1bc830df334d8a1234b557850a9c266226561c340dec7a784090ea7040c450eb5a988727e6f16655c87409527f2bd862143f49e29ce621c9b429114ba043facc3faa6bf1316a84861214732ba2d6964298c23d6aa989bfe3a24a61c344b865494c354c448e8818684febe3f6a697073afb1c2791d32aa6233309b2b64b0b0858e861c7484bf5122049c9faa12732110e1950229d1a30cff44c467a10e37b1d5b130de4750d4c91d4354e928a99bcff1433584cadaf3722620241abc80b0e4a222d7223011398093995c4d1a15e7fa2684cac4ce22d79e89cc2d1b24b13226848812dd5e44c8f2bd4a7fcac4ae4a2a663cf4289528927e7fcae26d77ed048690d45ca799e26434fd0fd89a1286a6c7ea965626450a1419e668b8c12864a57d1789a1c638a99f9114342a62313af911204a997a6c2734f3791e2864aa509b5aa2e2a4b545e26ff8e94f45d13222436262664467f5f8ea6c89a76ff8088ea2295913435119d899426168f11d849254f622564a986cbc92a5624b0ba7880a1a1524c8f27792ccd13af91147454c365e6f089c753284bfdaed3))
(k 9 13 0x4250344c8391d8489923ac1262fd0dead89cec2066f2bc6192c2c40d1e5395eff2161cc5791e13dae98d4f1315e837fc3c41e3a6b82734f0aa474c28f63c4c35e221031d83cbd0e4ac638449f51f252562568f92bf61623a113394764ac78b8878a907d54a8dae8ec4dfed314557a12899fe5342862f1d081928ff26d2b86a0c898af10f13869feada5846c6cc71164362e638a131abc237630b586d0cc69b2371d143638791c450ce69913639a861b0921a2d486a84c64741ce6a8eb1c1e473215370d4cc4c06342cad061324d8e70da185a98c4d4a1cf4c69989bfe1eb70d792883226565092963ed79e857ce61a12e35d522154e6f11283abcff8e91f08340c941531b92c047f8308ee75a58810fe7fa66030d09980aa62229b8693b1fcaf8d84dcc5fe2bc50c34aba0423e9788994ff9bc756a5353d0971e8fe29c32942a96bc741fd078e83c943317ec6c8084c9fc8e9fa9b89bfc2dd3226c65548599525117135d32654b895264137313f9844aa056a0de6114f3d50c361ec3)))
(br 126
(br 82
(k 9 14 0x47c55a27352270f02ae26a79a8a194cdc4a60e0a1558a147b2434e2e2b429d416ba243990a16d4e23c6730a85572b8984266ea584cd4ed74b51242499a9d2d56aac6184a8ca44c253330e770f15614eab44b2444ca9c25564a58652dfe11631b26765ad535c45c5fe55b262ea18fcf4568c32a4448fb4126e94a5c2dc4ab0cae2b461a54e635dfe22c891f58e791fe3fd2685845ab456b1e761f4c68d8786322687162950b789a76439f5a64b48f98541097958c3090f2a7085cb5aec323e879ae504de25b2b43e1235c9153a249692d8491309e2dc3d2d53ab55647c24e76184569be167fcdc858ff89b4c94883b0cb73990b479fe42c9363c3c1be167f889a16ff61b5c44c89a66368ab533786d538d71b49b6189319c619535998f1f16663b5cc2ab50cc4a290742d2b35d1b2726bb1c11e939d92b0ded70c147986173750847cf2329433b0d757c2c9da632d15e15f139c8af959374ac57c4daf41558ab22e9491d35d8e5f18235e52558c12258e6f00d7b4c4d0ec19d8d751c4ecc32b1674f85a3da725)
(br 74
(k 9 15 0x39c2489a1c4dce643bfc9c8ff9babc286128590d8b9554d48bc343ac4dff0f0492268f85909123138b884c34689d496c5dfebf08743e7621a8122e4361e7384886c5e2645d137fb4c42dae1030d578d111ab110d9dabcff0ad2ce66d715e59a822bda3138790b46cff24a6893124aaa9f4aaa45525892556c4d7ecf02060eaf3a9ae20440a444a60e2861a7535d2e22298aa49691baaac4236a933cde33cba24a98d0446d9f55349314355558a44a590b44d0d226ff9c89aa63131430d16250c968e47c7fc4c98a8e1ce6b1baa9d57e4ed1f07550cc49da0e18c7533e261e4a12fc931bd1133e631b0cf0bf3a99f3189bfc45d2e2453154867c1c4d6aabf5884d4c68b9744b9d5430d87b0c7f9334966224b555042ab33504df3124a4d683133fd2221a92a445f8bf418ea1bd3d0754ba6ca5afe1f31618c32bc8d02836f2a4de8ba132b578af22eff0dec35f9d54242444cde2454e2a72b84889afd0f61cc48b90e4d8a2c5d5e4b55543d868489595330d7f2d48c344eca19c8af9593b2628492335aac95624eca749429d1738962888a74951748c4c489624986f1230f2fe6a88c24292aacace652d1f848918bbfd5a4f4379fe29e6b2b122444712466606f99a4499c3c389231322699c454e1314466a7108a9184ab4898aa9d46f99a4a0df311d46961aa5aeab)
(br 86
(k 9 14 0x1bc930b39ba1c43b1c3a842a2cd19bbfc3789b0dea77f8a7215270f0e61cd222448b7f8911cd26bf1a2928ca244654b90908bd4d16ff24a45a2f135f81a50b291ff1787adc928d186898c345b926434df1309726cde49b5d170e64d926133389830d4bc2444d362270d4bb461e5551726b090499f62646c6548c957ecf0932849ba46260ca43e6a916b849b5cee3fd138b91b4ac934cc25eaa4491a48c4c1cdfe6b8869ae7130491069474e26092355899948e83bd7e260ef137f8ff266d70ef1387a154e23a2a6932dd2b276a99671f4750a474a996663c7d2b12e284e72d3ad548681de96ff35e562fc24ce24886721f6f2fcf250cc62735848b12848fa3a89a1c9fa3e67a6c8f97e9e99e06522b3d669106f3c94248b5e4aab10e044ca39cc7d0e8b7f91f6ba1226f1115622d0ea18e92d0d73fd1644cd799a13553a8d73fc50c242844399e7f956b1aac750a21aaf156458872ad4f1314e29e1a25ca755b5c1af2b558c186c266ac9)
(k 9 14 0x44cd70d73fd4e57b242adae3e8a7afd4558cc489832c4d228e9139ea6241c5f8bf8b9175596f132273d23689cc68a10f3b07589c2c4394e3abfc9d9138589cc4c9cc7dfec911343adc2a56e53aaeaaa1162508b72acca192ff4ed4e3246535c2dccb13998910d22bcb12dcab48c4cd71224b952a79a833d6222d6e5583eb252d57ccc3fd92a71925fa562972b7f92d57c5e8b0d08d90e4ae2eff087a2c4d6e46d2b43cd30ea73095afc9c92b39b4e8b1302a9ce6a273134ae8aff58b444c56e435864c48bc34489af2530d5610930caa9f61b0f1fe18e869ff553eb4c43d133fda6d1588a38de7d28e8e91d69a1c5161ab092baa87520c47eab394d54521da2ff23a1fe1220cb198dfe2cc5998e2621e8ba57090911f4c628a5f8b91d43c4c45e26ff69adc2054e2528ea629edc56e6bb0c8494e43d864750914ed721ec34088724487b0c57e268fa1ed73790f1531853d23626912268ea1c89a129b5b889d05091224f50f1714ec37faad422ccab22e2dcab156d730e6a2dcc32ae3a4ac6196e4ad571326a848c33fcab8ec7eaa22684aac618fa84c7d179ea859285))))
(br 90
(br 134
(br 97
(k 8 12 0x4f254a106520532bf21489a36202a1d2c4a8cb0fb085886540a4c43d6240a5425481a5a644c9112554324b1340a5d7e7f0ee24c975f84452f554189764c2c21c85328fa1f4444ca814b84588ed2d06654c89710b5350adc18c773084ba973f06330afc42bfc309821f56250d550610a2852f370fa3a8611dcb34b8e87d0773083198477a5a6602182970959f8455349e319861e9b2c29887f0cb3f262bf3fc222bf566c35541951444a5845ac66e7d8e95917e67d442fc7f4ca9b31262309294c59f6187883cc4106636164898a6475132b194b8e992650754b9367d8083aa8c3ab3c1170f67a1542a9)
(k 9 16 0x52c4ed26d31a6c933c8e897a68ad25d92b708e9fd2623e161528f21697648c95b88591a6116e8503f8df375191ea923a8788ec466e584a2c45929767c4c4d442956d38095d11b42abacf2224687f5bd2d5a1dc4c5a69ad845bab5922acb725c44d9ea596ead1823b840add2ec984844696b706f52cb115624d628532942d30a169c1c2cc93a591a22250d2d6ead8ea1c29d0a22c88a4c99328c910a54b3d2a6885ba149ba1e88aa4558830d1a6a4d6f4b56887abe8552ca8a228d26ea923ad310695c2c28eba428a354b3c535522a54ec910a50c69d355215b4d32696b73e8d3058b4cee25e96c44c126561328a76895b5d15d569a6850c1445a62dcd3b0822f0155b4cee688b756d2d0eff2563fe1e1fe889f63a4ac49c3c43c87a392b85c4c10ed39794b25ed349c744ae5a87896d1d0f476ba10f4334e96ff3084aa4c4ae630b25687a3a3abfd52256549fcff06d27a1642898cdd520772c95b2f0b23f90effa5a4caf88525e1224ca98eccc2b488a3f0111180d7c948ad88bfe962be611dcafc6e1f130ee4049e23a59406961fe611dd0a54b4d5644c87d0d3326268a14284692628d99a8643e26970ad2c420d0a56b451a11327ab6234b5ba6c6496e4cd361137f9134cd569b2ba4b50616651cb65623d930b3084bcc7351062ca3444dfe9b3249a9324a860cad1a222951137f96536ab083a98a6a3aa2c5c6495a3e93e662b4c989ade962ac5594d1326c2ae560fb1164c2c1a2509027b0fa41cae660f7470d12b4f75f2235389add2eaf))
(br 142
(k 9 15 0x223531865b94a40e271b2068888190a54c6d1189aac52e0617f572bb1189bfca688540c89aa6362a49b2dcd316f4d4451e40ca9052926415b9524d9a68513654abf117f9f426d4a619535b8b6d2d557f8439fed3252aaa62b716e26cb7a5a062dd531b89832b0c61aa43295540adc499295bb4e0ea125233c81adc2a59e40d6f138d8b719e5bc4c8189fa96b721e9ba96a989cc5fe14b89a07311662ce3e871119893344d038fa6d56ad12946d8640d1b5b82b4b130431a859f1b1114392661888ab5569b0ab33e6288aa446c2dca54222e83252a14c4c22c443a859e2ae22b7a58a5c24c30a39d85fceca5cbd264455618250a5d869b1316193388aa66e2764bd0eb11825ba3c43843a94b7948b747a85a72512f2dd4a1fcaaadc83b4d0e4ec88aab35618a5a9487478c31867f2344ba06b710743b4c9a9364cd1340d6e69a3e8a23422292a3ccaa92dc44d032cd124696e23da6872562267f2dd12af13b3f88fa4a8954b0c166be40e3e4cc3790f0397a6d5640c2bc87468aa91eab0c2c34dd2c2ac2aeaaa5a3d4a19ea797f550fe5fd2d862ad36a98d93534c69a144ae5a69aa42b4fe164499f4ad46855c4cc34d847b255269d2dff01)
(k 9 15 0x43c4bc24ff09919254d6f4d55861aa63629b2b7fcc42ae127fab4849864255550909568a514aa998c1ca592e18497878af22f4b25e562dd5ad1111558b7222ab09721d3209e4ba1e233b5288da22ab578ab136554a554c6d8609b3ec454307f26cd350e234b0a51f4ba50c52c9b31c6ca9a871f4c8832dcd30268fa631dd374388984a18c32947d8d84cd0e3e2b592052a4cc3a7c6e42a97fc043a94a10e15ea5859864259f3746c52e122a61681aacda44443a945f95e23caf52c2c85adc2c61688b0c23c81a0616cf3e8378549a31147a948ba16af20e8599e4de22c3089a3d1b369115151b96889a229b34c2bd4a30d2f0b19e33c7f61aa4fa75a3847c4caf25e41e768b8a2a3e16a5252b711b23e2657b3c20cb385d3483a1612f0b5789784cb6560772bf1136aac0da9b5596eaf2764ee36047a1e765bd149d96e54aae5aa5033d3b1fe5aa98d854cb556c38088746c10f3785c24af1a28dadc446165b85947c8189e4bcef314daad5b25)))
(br 86
(br 146
(k 8 12 0x42c4cd436ba1285b3c849a24256f0d0af4259e15ecf8d8b76393b25e9310f0b06b99526a18751266d4d8d724d520d737cacb385b3e6ea10b343a064ad0384857e6277262cf29699c444bc42906cf9588599c24556be14663034d877262a507737903574ff0935c0e6b3849aecf858932033319e99a12b703fd56124ed4a6b8d767c2e5aab089a45564243e942aac4d9e123135491312d67956912be160e71b15703041c0d564ace7090cf86898a455626486a455245c4d6ebf)
(br 134
(k 9 16 0x1267326c84bfc426aa3fd0a0b342c266a872ba4c51d9993144cff68a12cf26210f3533cb7848a5c25fe2626ba12cf4bcb43f8ff4d87345cae90639bfc4590a8ba4d1a35c4c92a1cd1a54abc424e64cd1326b2b579336ba5c3da120f735688278a91ccf7331353d92b131a244ed6424834ce6b2b3784d5a31350dfe9b1367f84b95260ccdae1433584a4d9e4cc53c4c68bfc8e92b50e121a3437f88d1324699e71122b389cd442434a6c45e86ff44e7a1a29b0d18bbfd1346849bfc849a29b67a156f0f2120e6ff46a163fd09678732870915245bfc85c4d6ebf085a462625d3625c9b10a9326a916b9131139ab1cff25a25b354bb5c89a5a2dcbf2ccc7a592e914c895d448da573516e6bd4c87a5a35d1d958858da4c216be4d42de1e858e90f57c38a5b356bccc9b8b5ade1e0e6652a63ba1495afc4d4e2dd133fe2e55444ebe9b2dc508f244c89a5626cef0f4292e44c7fa5e934b4bfa5cd612ab085b5e6635cff4741a4609f6262a44bc2dae8eccc3fe865b952a7426aa2348bbfc54a1653b5c1fce643c252a15422cab1d1161a6264063aaf12e33d2645b5c578872adaea71421c58298c266ac9)
(k 8 13 0x968a99b9fecf2ac1268d11aab33c8f8cf2ae26b7878afa1d370875baac22d6eff64a147f889bfc938797e10f1b206ff64889a375126c88aa42a627330ff4dc259e29c42a348489740c499fe8553a6d5640c9490f07252458a9538ab99c4c2ae2621cab3fd92855bd548991349913678b733e3621c80a1eb76392d4250f0ea5b99e40d134cafdfe0c754d4e99a071f29696c04aa8550d7329426d4c891574aa891329926d2154f1355cd424e527f844e6e7fa2c89a06c743881bfcc78b95618ea143c31d42ff12e60880ccd0344d8eab4d8b354c972270f0a9cb63e80aad6ea5)))
(br 134
(k 9 15 0x4bcac8324b3757a842a51757c3c217395090f548a94d8a97fafc438a72fd2245c4966a85afd5e122246221be62af21e4443a9bd231312d43cd38bbfc379314c91192b5d52ab1fe049cacff0914eff399074393520e9bc2d5e214849fe6ba4c4c66692aa48593626c9acad5e4c4ff24ad754cb55645c8b88d4dcc42455667c4c538ab99b5c2731353846d0e2eff2865566a2ad37098788d2162a48d8babc469175788d554fa45d23131391cca9538a98bbfc3f8ab3fd37095f8272879d8bf85a2f132aa3f92b978931bc7f1de1e45d7f090fe1f453a12ab8792525b09256a79782a52d55d7c3291a2126541ea72f37b5c1de5221e2eff69ac44889e9bdae7f93d28a54c1d422ac48a729e867c2e0ea1968206528ba5c4e5361fccab1098d84fe5789eabc1c6c24f69a6f558711752ea912e678cf2873d9a8b097552a1879391234b43c22d363f83f9233985cb4859164e5131473ad15093f81e9fc4fe730b48d54878499473925e16a1142216ff263471ff63555062aab14c4a18782ea16176637d11b9c8ba92d8d22a95fb0c2a5562ad0e1527d678ab5393115f3797e910559bcbfafd162e14658d0cd30a5ce52d5faa439896d7d52a77f849ac467acc8589769aac33cfa2622462238aacdea90a9898ca2ae56a76b8b30ff45d1e4392b3f97e7325c60cd459891559172a63bac4b32ace625eab4bb4e1225c5fa360da978f9fc0ff1b0da4bc7c50cfe4bc3ec21d45198d7f3503f946bf9c93f2fd2f0b26623687d866a4467a4d53b46d179ca5a2fc2be771feea4d98aa586c9)
(k 8 13 0x12d5b91b0f152c918e31e0ed311105943b04b1aa8b730c9b88763ac4cb251ae5b917468a92270f0a988d5430a228d10a30e222dc45e7288aa65a15f9c8a7889851b3115325558c3235928924a4252595898d2d039e887cecab08babcab9ea0f5f4684ca4aab10a10b294bb0c27a56b69fe2266331e1ec14d861c1c4a4990ceab89c3d6e4ac2dc53aacff28a5593f638a5addff179ec4c24caaa7aa9a1cc7979534a4c75bc1c6388bb1cab9f843cdc4ae2f2922eab27a83b1e5e2acb747c95a6a104d96e9905993532a9558b730c88aad2e1fe2bf1760a348b88555aa59301))))))))
(br 106
(br 134
(br 103
(k 9 16 0x102c32227d08161a5c84ab41fe8ea2d36b10ff3e8339f51d61a8489a662de562c4a18e8c322cb588927136c3186852d46190297858b510395a2dfeb915e588fa3fd2924f215ca122642166692986a92fc4b9162e425c8b3b8e2c354ad46195d30d3345a863a1114aabc4cd094da56b90ee32b0ca8a621169b5c89b58afc30eb295a5e30dfe30e3aa11fe2a63a95ad4ea3fc61aac4088555ae43fc9b5fac426d72257254cd5e7f84d63a7fa2d86a117243885a5d5e25d862435d7fad5062129326caf2d495a5c989729506f4d849ae56aa956cdc2b30b286ff5c888c9c5fbfc9d9862a5435907325d274a953310a99b93345c8bcecff41ae68e2a46192e5f861aac58afe629513645c755788b19c4089b549d586a108325e2e45d3b3fd162aca12fc3aa6d86b99c8b12a42c5064c52a4c456616752628350abc5496e26c957f8a9156b525e16b99584464a42e2eb905ac4d7226c5ac4e62849dc5096a1365ac4e620de975caa55b2d16a2bd422ac44d433babd3208d89ab4898c240ad5263fcb9156c32864a5174d490bfce61dc811bd3522e61bfe72af4a84ecff58a546195e991724e55e4cd3b0ca5fd0d86a1458b52b45b45bcae76b9256254819987745d35a1abc469fa3f5379d9174d686c34b815b215aa4c49498c5e8626626097389427b1428b99abc44d335586f4b89dccd160df251424a4df332623fea2256838b28590ad526b920e20f314852a26441d16b511d32a5ce20f6ab24c3da5c8b50b0d530f15a438b12b6122a488a16bf089861989fd2a54ab5721013ba64951064ba8440d324d54220441a02774bad42e4952867258438a4c508e29787aa586fb)
(br 131
(br 133
(k 8 13 0x1a664a3ab10fb3fab4b50d3152b50a956becfeb918e5aa6c4d83ba4ccd26c669bd5a106cd5a842a4c8713348897a669fb4d5a6f5ca5c3796a6491d49da6b70b79384292a9325d7225c836685ad8c3365aaaccd36bf12d2fe4a5a86f4dd2d27654b2666af16e11d27813c6faacb5229754827a5cb75086f13d6a20c91094a5c913bcdd5e26caf25c911061d4831bd22955f82fc949bd224bd3b12b3f27a5c319473babd92c3)
(k 9 14 0x2be8e9512ec90a97d85a8a94fdf6649fc5cc3c9388b9b992bf9da4c69820ce32d43cc99d8bf1730f31c87aa66642606b716e4b4bf13f37bed22152fb0a97d9bcaf27626d2abfa38a12dd3b266a91334eed605337aa4afa3a561e206a9091539529564b0c5a9922a41229b5f8bf28454916b5324ff3b49849cac5096a64cec439262c4a12457e21ca964d4c284a5a457e64c0c244879f843cfc43d2ebe47d2710f3fa9b4d6e2bc57b2445afd0f0b75f8b7878106499969298aa5933b09b5fc0d871d1528e8c92d44babc3ec2e6beb53f84bcdcc95fa4e7649c21e3a2d64f0308ba3ccc2b49315245a0d6a25c3e94e9123a568cd48a2d7e64ced6e4ec41ad42048d244959dafc51d3b54bec469224ed2a23e2355f3b54b2587110c93ece60ad62bec84a4ec9998b92b45aa6e062c4b90a15c89b1428b5896b1d15353b25a625a4261e49d0964ccc4d891425930329622d7224497848979391d10940b250ed35b8a115ab52125cc3cc93ec5b96226d6a1e454a34972d5736d14b5a9094cd92194ad0913bb25f72709193925087a5a9cb58e94b2dc56a5c9597d7206548992b12d445ab612d34989da4448a6ea12d42aaa929d22fb097628731bcaf11637a5d520e64b8a9245173b5bc3c9388d3152e25d6a3155e12e48a056e0ee39a9c5b8ee9309181a769754b25872f))
(br 75
(br 97
(k 9 15 0x53a04135925089692d2ea444a5f70f06d0d24d17676c938aa420e768793b64a548191d45a2e252af0a19490120691aacbc4ca3a1fa5ba86528bc3ed25252923a476722a4b794a848794712a54c3e528ed448e8ab48c467e4452913f9d893a5e4467e91aacb440885841a46528bcfc5552948cbd52fb12930894aa5f6b4c3ec2650c9539fa43cc94451d9f887a4efd4fe2e15e1356a7110f3da842655e508b75a9951613b45cbaa10f62689113b88a62c92e9c494a2e4a5174193b277598793f4451721e49d3b9b90fb1ca52243d378e995521422ad9a4b676911174a6629dc3c9885d1a676c94acf43a88b8092942c8b1293a92948c0c9ca228ea173f9b84a6be8fd9c8b2221fc5fa381bd22651226d204759ccfe5a9b10b4a4ea8e91110680d2d6a4bc669720eb5b4feb298931564b92aaaf48c2e5a2224e45496b4794a2f3f2c29889ca52aaaa5222d6032f7d84884d4a54e2d6132f45c4de524a67e1525adb49197c0c4c52f4fc9e1b495262752bd230b649dc488998e8c92528b8c92be16990fe46ad4b93b8992845a9174ed726923b034587526517534246161727f2bf038ea2f3f4088313f9da528ba4442d427514e50b252abf)
(br 139
(k 8 14 0xa90ca815bced0b16e8497243864c255e2dc84a632d172fb14b578de2de12c939d4c579065f9114c50996856c247e952cd2bc4891a628e254aac409522f95e23498aa4e66f15e56e76b7878bf10f1d15b9da3a98abc2dd020e2ab4ac25933321e6490f4c45a96e2dd93094185fbec849314256f0f13157a12c939d0c2e4c94a8b9408b954a8c17e7e5f8b7324774fc878e82ad2ac90e24885b8df4d3cab612444811029595a5fadc5de5642531569bd72d3)
(k 9 16 0x56942bf1531d03fcfd295696acd23a1dc3ed5a95aa652b912b1a6ad4d438b2612668c99889115e4dcc495ae4cd548b9334afc241ccafa9cc4ee15a29c94a72d499933a38afa9cc41c4a999b362227ead26c818af959dc40d2b928c526cb9121b5a22710e2c99989b5aaa63aab04d90e8b988409f481ad64e1bcb507184857c3e628b9489316b531925a86f2d5522fc38ad4c945ccc22e665ad7795b4c438b52857e49d1f24b3f6989121d93038eadc5c93f5f8af16b3f439091a6649f43367eb55b8cd16ab90695aadc3eccd266af3892b5c936ab5489b27ead25aaf14669992988518a73f88aad2a2e457a1c4b4c9578ad2e57e87add173b19234c69a6d721d44d90226d170105338b256a10981a548b56854b341c59a0e2fb93909334d34591d2624ece2cd54ab4489a63b85aaa4d3958d31a671286939dc9d861948e2a956ae526424b522c2fcac648ad8496b5316a27698a12ad325174306f5484d9d41c63a84ab484b25173323a4d90964c0c2b63a15245ab57284b4d6e15b1d15b092e4848b91c56a9b19221266cce7e4eccda9a56426061232506f13e1275212c969a5434d721d47166838cf465488b54d9214c656a90732bc9b9589b2e6067755cbc5c93156a5e06f26d531d15ab925acd9f8c926f2b57850972810f6955f8871365c8ad26d22ab2bc4e49e2acee95cb448972d30ad2e4ee4a902bf928cd2bc5695e1313bab59b2d1564cd5ec94c84ad9a1ed36a92568119a4d95e775a83ba7ead1a649afc2fc5590f3f1bd5ab909d90e93cfd5a15a2b4ea935fb35f70b)))
(br 61
(br 152
(k 9 15 0x13344d014742dcab89ab43795e5bcac95875404ad89bfc2a51e579132bcde5b82bd0611e57c5cdea985854c4cc37f85c5ff2b10e3fa26ad5a91351cb725656c2c4d93344d5b1155cb489a7685895d4d4344dfe24e89a768f24e89a761dd873f0a95b8939dd8644e76af14da18c32d4a989bfe9649d3315313212998a99f88b89ab48584c922af13ca9899debec90b7489922d48b9fea99e87faa4ab3b93b3fd360b789d7c4cd17489373f1179f8b545e26ff56b4c638a13f8b50e264aa67a14e55cfc54843b256a8f3b8899fc4889d9fd9a1fd0f3f56bec4c87145d520e24aaa5925a8613ed42264b515ea1132c70cd55a544688babcba4292a25466ad42ad862855e1bd925d38aa67a324b745c4c96a16a6925686ff9588995f4715f17162578715a8b5899a6ff3b88ba7645cd37fcfcb1a669d96e4eda7290fe558a77f96f1356c3c5891a0dab14884dad44dac48598e993e893a444b4514887f42d32cd1a6639172910b489a62451a1332132517135685d1fe531fd4219a48aac3999a48ab43fce642d1364ac47f8ea0d38ba525d488ff33a8458a6d2abf)
(k 9 17 0x10f10f61bec7f8651dd86c91fe4d8cd3fcfb34d8e43c43d4efb11d444ca4754ec961aa4195f6699920c948c4c649a6ff21ecdb084594ec91ff0f95936b1032ac4a9186a1878a111648986a96481c522a9285a6b710e84869c852d7f92966986142b729ca610f1d14e8b90e4cbfc54942c30a11067154916cd9e85bb34ff958669869924c7fa9cee11e47501279013fd2c475fed34dad422d2266888b340c2808e2ff538715b8a71fd0f4b5a8ff10681a1d9227717117a1bfc45dfe2a626b787849a44872168bb35f624c4a53b45d22b726da6ad226939362dc4c9431742d9a285860c79dab4a126c5096e85b345396a4cb0cfe26c91142c310b50b352abf0ee4aa128e8bf18ead2070920669c9c285524ac4d222274b2272d01c6231d5a8ded34d90b2167dd4c2aa432dd5221c9b63ccc4d9f70307fa3850ce5619a96e23c912562313668951222a5367f29c771422229b48afd86ab08d2d69650e1e34c2057e64abc4941630b4accc4096f175f85fc9517698bf17ead192ab7da464e3ed0f21eb51324aa421dc7d25522c91f65a8b55fc5d8655461c3c4ab2464aaa5bab4879015f90f122d356c5e1216ead15a164adaaafc5895211649d555ad313614b58a6cb22647d4ac5b9a69b388a934c87c855ab50b75fa5616e9da2d5ac98e9510915688115a9140696bf0bf52e4e52d4340e3e2034b95b2429cb52a6564ae870f0b55489da4e5c62e9122f012772156b4dff4d))
(br 54
(br 159
(k 9 16 0x8199a8f05b82fcec873f8ff21ecdb09952b132324d3439dd26b1092a2e61a450645c9dadcff1327d8b53ed9a3fe5663478ff16acd0649fcca24298b24eec349aa416b137f92632586226439262643365e91619941265bc9d22d30d343849bfe1eb5109979134262e24e637f8912558624cc33bb26c212669cbc629226496aff95a9c938835488ec2c959138ebfe6e3fc834ac496621267758a231d13b226ff4392701a582c4b92d50f3b043c75015abfda69b0a726cde40ca73ecc94390f3244ed1741916d35b8ff032b34fe1fd0efb0cd3a9322650eb511d49d0ec934d26ad1322c6760815ca6ca76185c89b5898c755b8932b4122b96196a9b16a1fd5a99858a7162958bafc8099284a3a40c64c4c8eb4cee568b729c379114784394e47c4c29d0e0c6c947c9ec2650c98ecac9ca061268793ab48ea7689a0693afd220d397a3cad2064452545da67711a22e85a768348afd72254a70b18e951888b1c46c26504a93327818952648ea4e267723b2b1133b90e21e4e1be165b8258e2993fab448a2e1069185afd9a10e3f9943f9dc4a91a20d22bf618334df3324298ad45f8dec3256809339693169cbc4c9625c90b1262a4df5f9b8a71526f699310fe478ded312f9887f1bd62266034b5ac7440d132bb33379863343f994296718ea024f0ea8095ad35a84f3349153c4536ab)
(k 8 13 0x9326d2d14453936136b1438a92b56ed30a2968ad0a296a6cfe244959232d5787787aac578af43d5621eaf959368d08b95861a6443d1aab24cee22c548ff3fa4d5a20252e3a404a5c74ff5f2bcab83bd1d01a5bfd36b51565496e53a1e07754a722b477a5a9dfe0ee9122d5ec91364991a23499132930b946aacee2dc5a8fa26d722dd5a4cbfc4696e64c5d162167fcb430a34c94aafc548a929df6256b1698952442a488a465aaf43d561629525a91162ff5f83ee167fae51afd0af469a62dca92bd925a8934bd5624cc92bc49ad4499a6ab3b8994b455b4c4766e4bc49bfe963fda6b54d83fd2a990af245174aaad7e8f))
(k 8 15 0x234c94ec4c8bf468b5256a1abcbf6498c95a26324d32fe76286bf31bfc648537d89dcf4405399da6da6871725a84695d3fc3c1fe76d3569213253b3fd7e930cd5a9361f48d264a15fb0c2352611aff1861d48d265fe8b8912269985cb57e29c96ac5f6136b922e49ab496ac5a613243c5c234991a68718e8689bfcc312ba39137fa5e935a84255a1f56a9314e8d14642d5e49d6a9914e5895e91649dc0de46c3cfb2fc5890ed38b86f3ec4c89151936bf16256b4e1614f0f089ab4a146afc5683ea8ca158b4dfe45c1f542d35bb1c186831be1651d6a1bc4c96a458631331353bfc9d9fe468ad508a6bfd6a930a79eb0e1e0e26f42c1de169310f53b0df61727fa342b4b597a4c0d2835692f95adda612d57d6f171164c96a50d4eff0832266f8babc4990629e7a57c29e7efb3bb0d92a9))))))
(br 128
(br 99
(k 8 12 0xa54c55f17262274a1294ad9a98aff0853353a0e642a2d4a45cff50adc3355a52bec244af3f62e036c4d329b7fafc8e84089937a9c424f6ad8b883c748b8839f63a9d11748ab56e28447d174487b22e894eadc4488b1b5324d51f52cf6ad7fb4c26e3a66827a7469a44999886693657a745063a99135988d38ba3a913d8ad16e16f1d508fd7d9a687088b4c9fcd626206899fcb78ea442863a4c6229b448fd3140d6b73153a26e3a59113629b4474ca4c51f448fd2273d50cd4334733166689c3c21d8a9abed4aab)
(br 129
(k 9 15 0xcd324d32fc2d64e92d7c3ed0e5fb0c9f849e4b3f36aac50cc392a4ecf20e3f91f4b87f25ebe25ca56495f5344dc1c10275aaa5d7e18c44a3e870aaa5ca147d0ec9282274a1319413269abf13a5092ed310e4e92e21d4a26ca125d7e274a169844a1c839129d25d92554d30fa2cad44bb25175f5b94d135478a52c98b3f09b528d3a688f1c44495a668875c9fc9b23e47b4e7e6d5587f2dc4b91e294c39a96eb524e30e6a5bafd9f1d11f2e4da2aca52e49ac24b499e2de0ec314acd08188a4a2963a23aa530c0ee35d3d86cf9ad2d6a0daad2ac45adc1b55a558204fa56a5d6f09156a523a528892dc1dd8aa5a689d28490a3a9783b0d923349aa9436ab43f91ab924a6694a534daab14a24b4d4bb0c4458684b3df72f11e4696e3348723423d0e61cd416d1e08f44a1e6a19f3d14b3546866a3a6513a43a256f415a93d534898a161cd44e85093ac39a866a751a11e9d2856f415f89a8b78e8b72fd868915a5b8ab314b78487961a5c0eec54ba959227222652a2c819ea3461b14568ad4899e23d4a14a9712ecf61cd49f94a2ad7e2d45aa04559b436a951e123352949a9b45c94a814bc9df605f9fadc2e512bf043cfe3a2ac9aab6120811b50f3f5ca5da717)
(k 9 17 0x266c313ab733ca68a167a26ff1865ba5e7f91b44c11aad2dce62b52661cbc9d88d89bfebec920e308e641d2e44dfed30ad5348497256a4ccfa198630d1314d4f676d37fc3c4292e668b925ccd4683e99a895b93f294cf2346790e226635298735a587b18ccf16a50b0c30d42fd19ea6850b0e6a8d2260f6a17e8a11869d4689d5bd057e314539b45ba24316dea521252846b147d578fd61a5c2be6616f092bcffa182b4de5b9cea63193f4c6262942fe669761d7c30d1230d2e23ac5226319873552d2d924253118c2956f3b0732e4284ad2ba8d39abe6212f3d15b4d29a67cd45bae42269a9094d33e6aa59d8a53253529ab78485b931aecf434cd5ff430f6535358494d5755b9dccc9e867d0e6a4d6620e246a649d26aa53485ba253d97b0e1e18b3b08d378fd5290eb91faa1b342fd1a4fca59ac4df63fc21cb7899fe5ccfc26a64a1d4e1bc569ed7e2b442a756f310ad8486f5ca5da650d130872bca1a3cb72713a8d0a525e3a27e9712e5b3e89fc9c974e85b2249766adc2d8a70a52da3c67abc57889438af4ecd4c64d49fc749f92e67cf4e214a16cfb3d46d2c938b913acd4685c8e6a112e9d5b8b519ea111e335424ec9c2be9a30d3a8da5afc14e7d2fc4eadc5fa26c3448fd1faaf1fa5bc24266af47dfac34bb242dcc53f6760fd9ed6c7ec26663344b873678cf25d724f4485354bd354a27aa6abd9b3b07118d5e5bc249ea6affa18af29c5098a7ea5c57942cf24a2873b9ea9ea561c3c898939f49a9279ea94cd5a8cd5f87ea947ea5ca35c8bf1faa729411b355293526b1f7ea5c3f52ecf61bec5f8ff5b94e10e48a9cbf07d4e829a1d42b72e67e2dc535fa1be7eb94bb4d0317)))
(br 126
(br 99
(k 8 11 0x7da947daa4830fb3d8ab448fb22e55c3d4a83a548b917899fe524439562dcbf2ae93138e9130ff3192644d570f5288eadd0b83a847fa2e0b7a0a84ab1a61134155855a168bce542a58990b8388f8ab87a95f6c50a92bc7fa9d1a216255feb15f8a70fab70592828e9f56ea516e859fe42cff21d2ab16989303ac4e82b707521e82ff42d42224474508a1529130f9da9c26b2b4a90f44c2556087d1c418e7532fc8988aac529133a8ab87c2df731)
(k 9 16 0x84aac1d5292ae6634cbf84c2c2774152857d061e141989d54d5fbfc10f9fc45567f84ee630f2842767f1619da5e1f3f61843d4230d57310c355b3c988c32165c986b750862c74478316831d43cdf330fe3bb0d5615653b15933f89850adc25d8a5253150b0c30cb9879922e6672904c52ec3968c3315930b8382e42be831d50adc0df31968c564a1f0b13b53a82878c564bfc2631d42e66ab958c9098a9e935c838ae4508e33161c3c62972488c32c2b996848ae6521870f1ec226aa9198c2c4c54a66841cc5861224f63ec36289686daaa4447eaa655cc444c54a6689da4425e630f33c43d2ea161cd5f6a91fe8e889266a9648ff30c294ff4ab4c4b8ff12ec354b26960b94bcad3d1fe84973611093fe56951fe8eaa65a4e4488c5a0aac5c93962b4c62b2410e651033d25672294b914e912a541558774745c8a762ce5a623aa1122955f84e51654b15933f1724a97ecf8981ec89aad2a9110207b48afc54b3d2ac332433444d569548887a04445474b94a2a4ab678cf41a1e95619933d0a7898a70a9888a740a5d860a7c3e5b1106f89a9e9388725e3f3952b144454912f0f9688719f4929e8b2a50f948ab2245191ea502469e6f4452a1bd522faa6ae34f58502972921164acb6da2ad22cf9cae5f717))
(br 132
(k 9 14 0x12512d9592d5361e8eae4698b787992c52628385bafcc91fe97a764cb4ce61fed320e52adcc24bc83a56b74bab45b9a61a731314262b75f837cc5a6ad0a562a62c989c5c8584b63eab2767f87b25e16bf2167fb4d5a25c7b30d3b44ca692f0b878d33151341c85cc59234c25da612f2d62b244c57e69856cc4a564c4e2e34c83afc9a9a6ab0ad6986998b2555cbc648a51929769a6a49c98b4c5794ac596c5c5289ad557e25cbf2b5a619aa515697879922e4a519abf14aaf25e5b0b17eff95a544d5561572b5895519f2b16a2acb72057e6985bafcd383c75723ec5596ec94758a0fb4d1565fa7417eb72accf888b534c40922bf85d5412ed32fc4eb3e162d4d397cac67935888811569119e2e5862456f4b5f8ab2dc2e4db2f69c764a22488a5c62a949084594b36c9489a0f5588ad47f99e224aab3d560abaaa44554d29722d6ebf0995f9171ed2e2be97a3e975589a91fa6a44a1a3e9720e89a2d6ed3121a68874aa2629ab783b242565214d369fc8797892cd59efb56c0c7d8ab34e5683841a745550fae90f4e89b34c7fa167396a5424cff5f9556990b2de1e7d2561133542cb787b366223abf162d307d69cbc12b499f5a618d5e2c4910f6952257f0b1624e94a4484d51144a95a6b70f6528914d8a56989113b1144aae4a14ab73ecd304ad4a73969034e8a5222898eaad8a4c481a2462a9447c88cc4e666cb4398f64588b5b8b74188fa627344d570f1fe4d5562ac7b85afc31498cd5561136690f39aaca385bec4c94a1ec98aad3653428c7b22d4b5d308611559dc7cfb24a9aa5a88a243ec95d152db092923f3b2aeaa2dc48aae4aa516f0709155917222ab2665b313985a55548adc47d4aab81b4d5ac7)
(br 99
(k 8 14 0xc518a56b4d1f062ab51d2670f55897ab5a72521e9e8ab4489143d8a1570f1bd5afb23a66855a244cd176991f55556ad1173790e0de890dea555b162618b172ac56a1c4f49dcb58a0f643ced5aa512d4f55acd7d89695aab25a56b4c21da6294369529155c4c15a612a5a60da6109144aa5571d1563ee8e8787d9ec89aad5acd92cfc5b91a1134115a8d45c2366639a9c96a1615a4a9130f27f2d99c946295a21695314ad368a91d4ad28296a45131355855a24951258591346ab57e09d234ab5289298c92945172ad52891562ad52c503fced4e2dcab9987b07344aae4a44ca58bab5a6152225569110ead11a2ad12116518e68d14645b4d5aa50548bf85aad2a21c4b616ab56b35f73113b2fcd34988eb4cfb85845cec14bafa45332268b56b4d6f07)
(br 129
(k 8 12 0x5ad54b94f464b15771335698a3166a9e9553163b3f11d2b56a2e4952b57ecf07d4757224e9796ab733eaa2b444d1daf98667afc25e7d5bb4e7a62c1c6799a156c36282ca1cc32ac56b3d722ac56b3ccd0c548b0e7afb1865b8b76984799e951b5561725296a7d1229daa857da6b706d256be978c59faac7db3c858afb4cbf5b81b49589a5f3f5589553c5496f1349d9f55568cf0b33f0894fd5616e7daf93526aa09b4a967ad4558894d59e40afc0da7d15a590ee47aae7e21c43cfc2e50f0797b4e3b25)
(br 139
(k 8 13 0x262bf18a4f572d31a6ad0a352862b0d2e0835293398cf552c9067ae5315f86f2fda64c4b925a54b145ca62bf2625c98ad39c8b505fadc8d2a66262cb44c56e314a52ba9687ba2cc516d356896b149a92b3d0ad51444cb58a31462a54a99ea94a28fa56a7218a36d4d5f4a92d4f5533164c4c89825d5269cb5722b49fc4c4ed2ec308d2b52f450a92958689cb58a34ca592ec518aa90fa2b4ab2a522324ad5299f130976290f14e52b252a31552c30a956b367a193451935d059568518e666d7d2a8d04babac34a95d568ad66cd45897e2fd7256b4ca7a7a619925c92d4f5121eccf56aa662fb22620d6a44e822dca93165a1bc8f2fccf11e67aa5f6226bf698225869d1a613a66da42896b5da1cc61f25)
(k 9 14 0x186892b4528c9618c355b1462c4c2244b676c56199afb0932dd5a2c8955286996b3b122ab44c945a95a474b52870f928a5122c37db3c92848a2682113a5ab56a24a26ebaad69861b148994c772b5925749db0c53e16a1c961e192879dc649c443d86892b5f73111f19afb56861b1433d5a62c4c42ccf5c8b93355afb96a3a1f6122fb61cb424626ad04b99255b0d8b1d19e216ab34e3a30e3e42ccf7dae6aa1869d21e3252a5cd744cda66496a7dab421ec34a8fb2d55acd27218695648cf5685b8ff3b1870b838ab2f6c333c44a0e33d5b0b7dcb4649a609e62a6c89558ad112ab30e3e16b5f34d0b83c76624ccc3133559871f0c9af99e57d57132266688310689156c561bee7a19ead1f7471870f1a71d1729e869a4cb71f6cf5685cad4606aab4a82ab172d38e8b53ec5caad9b6310f475861724dab51d67cdc7d8cd112c34b8530fe44b0d561569b69a764b3f12a568c64ec9eb0e7e1531d0a962b2454a66ad16a4a95acf898ad43c878ab4ed5b3f12a8792d2fd0f172a956b3e4a25aad32496861a56ab0b18a2a42dd16bf34d5a64c4e0f21))))))))
(br 136
(br 100
(br 134
(br 74
(k 8 14 0x10ea7277170ab25cb31ed0e1ec56a5c1f4913692f3f378ab25c2acda609662ccb52b52e878f8973049dcf43d92e2ad1742d67614789125cc15f8b12d4599625f9f59f131161cc62c0d4e1f4695a8b516aab13139a06a7368a329cbf15a1cd7f3b6090b45c2a676b52068b67bfc858b53ecf63ed26216fb3190b24d32438fb27aa2a6ab5679455742aca93783eaa59f3315a33d52fb3a8c52a42a59e28d8265097898cf5184fdf67f0fe54b3d26ad12651c1e7621ca90f6b51033dab497acc4f552cf45b5c1831941d4e4fcb54388722e43cbc8cc7d2e4c46d25c8cb04b0a32b33f90725d7e2d4a91b4238653facc4a51754a5cbf4583fb0452cf64bd844c4c1978a925cc18fcf41bea6aa84b93caaa5a6f9fa3f070e61fca93d8694bafe76c3)
(br 98
(k 8 11 0x2cc4386f45cb53aa5c5b8f66b83992e7143a2c5398621cee4749730d169d0ff53861a9c31a2eaf3b853cc421d4e579ec899ae2768bab55e61a5d168d1fe12eb52adae12ea728c3d8ca7fad5862269735c3d92e5bb0d1612e4fd16c359a641bcab276fb2631757885a644baadae1ec9fa627f0f69712e3d9313fa641ee7a32a2d86a907da2e61d0c8b5785b90e8b2868b9fe12f67619dd4e2168b98c4be2e3ec98ac333859bc4ec732bc8f999f67b14db391641d3109a41ccb619db0d523ed17099979eca18af54d2f8ba1c1953223b4b53adc52d0e10e65458655bb0d6691)
(k 9 14 0x7b25c3fd4e30497579dc2fcfa32aa42bcee304b20a757986599a82a50733df6af17e8bbfc25ccf19eb13b831abe0e19f133fd7e7d3a88b2a4c305ba1e3a2dd22619b445c9a9571314eff3bb048e9555793b61c1c099a1a66af3b87d54916cf32a7489896cfd4d6b9fe1ae578f73313f3dbee623fc9dc7460a0e2765590f3f8ea9c6791621caf33e2624c8b6bbeeaa4c459994459544e8ab1d19e29d17348a5bec43a2ea798889cce3aaf1264b88d24df6539320aa871f699a4d16d79a855b04970af4c92e49b3c1953211b1334e2e5f22e3d89d13aaf67899b5caf4b9d4498af1ae579d439a0687264f610e6b95e754ba2c1322650e8b328971168709399932d70f685abceab3a2ab41e48d11a2350e619de622743fd274e8c349916549a46089d2649367916265674510343a0e67849da55d4c9531d3284b91a6919e4b91659d141bea6588877f92711e4f25d5e49cd311622d53190973d9fe235a67711a4bc1dae1ec46bfd87312021dd1a12e47916d712ec354c74e20e25b91a22dfe1dcb312e8b8ea1c4c92e3fd1a8589745885a6566af0b34c91a33d0b2ad2e21cff45b5d5a29a67a5c5888d5391e30c3f9a7274988d4b9dc3d9264bacc15a7b2cda657e0615e61a26b74ba2c41d4e13d7f9ecb333d162c4774787b33c67b5c4ecf6c34baa4fab5)))
(br 98
(k 9 14 0xa54c45791947c2c6b9330ca993ed4aab2363284aa94975589ecec8dd34ab3683f9a4654eb0c23e164743d94e464fe9d618465a67b232a098ca30c63da9c89a32c37f8b506f9993d4c9f6a511e47506d712e3fb0d573f08761889c2cb74785aa1c2552e54b0d5634c7325a80a1c3a9330b0734c927464af92f1348adc7d919132659b84aa1c998db0c12eb54394a25c7f61aae6ab31ae4bc56aad4a224106da6d6185b89d61a2c7f986a9186b39e8a3d153757c4391e44aac8e8ab568c32ad123fc44aae7b3f89845966732a42a556224b32a5873d7d8c32760f2108f274da2bcc344857c6c8f30d4a043d4e261f5869d4b893a267f986a70d21dd86ab22448946a51560eeab61a5d2a1f6af0979894b849199384f6975389a3c4baad66262898a9ced1337a3c4795eab29a9685791f3111ea59ebfc4594e2ad2e3fceec354c5c1574f618a72dd1a16e732ad5a16e9114ea507b53912404fec34e919404859865ba746196f1b13154bfc226328089754aae3b03)
(k 8 13 0x2429709e30d2e95262186711fc84a26d3a588f10b6b986ab4b89894a892b4479575d2628ca553593acc558952b5fe1c5860ee8f5293d1fe8bcc5013eaa411ea940c81a266211f3f0cf2accab31866786f5588b1b4a97fc0e324d4679570308f55a367faa6020e24844786d558cb354488f484fab30651f51b26a2aa8736aae030308f808ab156c327aff388ff23c7fc04faa95a8264cf19ed79a89fbfd6aa90930ca870cacf9b8658d8b555acc80931406362dc3eb3c459555ba1d3a15245c642a56b317f8b710e598db190b39a8db0155c0d5b1d2020454bd155a0cb1909761c044688d2c4e644c69d14ae44d197fab54a1169322e751f680a3a3ee133502c50f172ac7db3d5a116cf30c2c8db178c861d2d2780a95662831d2aa8c8af35e027513a35d5b3518633cff30eea8b8479dc8b9f49e8ab23e6a6580a9552fd)))
(br 103
(br 90
(br 134
(k 8 13 0x23c931868e9af030755c9868e88b6baa49d8871335ca4c599555ccbd5a0714cb0e0202a666933aae42a66e7126e7d8e82a5f69ba643489fa5e7758a541c66a30c38ccd5285881a66758ca5dae4f15a21e16589134ec4c98420e7689a169721658c9d5e49d3524e0b6869a92d4cc05860eaa94d45152e25cea4dc96d15330b2325166a56532c321693a3225c9da2d526912a40c3eaa51eb16b885a4e54cdc4988b30d53198e9943aa3a206fb1a2974750e1c5270e256a645b93326b1338a5d5e46493d551d0fa4b5330161849e5a992543f8e28ca5dae7b08324e76a189d91d2b67f0b26e96d0cc2106b11470b0bf20eee20d8620d63439390b2172d08f22dae8ecdd5215d418832b51d11ed79f883474b111e7593c6606ff)
(k 9 14 0x1033528685c845c90b4eb443e97252c0c34517579415c9194d58628717344b39387d2e49a8b9aeacca90a0c9d3ad13ad1c579722ccd18488b254a5acc448fa8ba62a961c3c52836aad863442052e52c0c81966a95cc04175452e52a2335d5989e99495047ccc6d9fae44cec2589f5521947da54859527d12a548b09b52eb981b5c50da2548d74c8575213facc93a5424d72d1172a93482e5a22e5533f45c3f952b30ab5cc0e5e172a934493952b340e16254a91a25995e9d2acf6ad12a216975c85ca55ae2e55a26327226b7052d06c37dc662e2b29891350d724f1068087f56d2c404d73183e972753fa2e4066b27599012b415a9d5790f529735d058a555e4054a61089a06325ba5c8589356a0214b01a0c9da2202ff0ff87a02a511225c8b3ea02c30932cc528ff408dec3879138095ab92024484cb0cb19f8b990b5d532d127216296b98cd752104f448e335598890e244b0c3895a44b5c3fd5a5cc84224ad1f435e32659b84491f137f830d2e45889a66754993c1d53b4cd4b49916695ccfd5241c9a9533d26a3fd533117236a6a296b954c9408961aae6a2e51b54c043fd7e11eff54c66071d))
(br 86
(k 9 15 0x754d487956294579621cd4b357dacc9690f808a2d0c52ace32162950ce2b95eb37dc5c514952c4aa85de86972ce8a2ccb1989d6321355155e752541ccea9706534a4df6d10754ce6e4cd7e1094d522ab5995528b1981c742629b6889d59903058d1527a1b442bcc268ace3214b2d45c4ea6e909371133ea74b99f9138baa498a8607797a965a0b99fa2f438cb448e9555c86d2a5af034b8971727f45c4bcff030738585895e4fd4789994feb315e4dd2e2bc1a52e49b5cca0f6af4e8935caa5f611740d729507348972a95f90b26c93a2717172528da24e97a17554ac0c3f90b26ab71fd22b355c949ba86998a2cce5e1f49985898ccc256622668a344a93ec4cf62544aa646b937251ae2c5365c8d74ccb55624e954d4598754ad14a184992f45255727fc5ca289326cea1d52ed18c8275261d52e4cc4cff0928ea7d4b932a91321523f9d4b11526f5ca557e0fe9310b2a64a3aa5c0e27b42d2e870a94990307f2a4ea24c87349624f4aae44b8a925cf625c95348830de3c8ca95276858773da5cea44c899a32d12a599e485a7642e8a654cabc3b9521ccab4a8329a50b07789a067b4b899a5e77090994d2a949b5df70d)
(k 9 15 0x25cab0d2bf2c422eaf12d4d86f8cae5562bc0df458cae5f6152ff1339ca6c58a162a68e22eaab95f9d41438cb0d5e0fe50d334d9f6217319ccb4999867d91622e731913b619f75558830e8f1924a42d867dd55728317217258932262a961cb556096a0e0e32ac458a0e0e26932aa5f6d715630c41ac57230c7d17e7d8fb55a4498aaa30e326918634ae5520b1a09873106195f3154bee6a2fc5cbec2bca96193920c7da450f5887dac458acd73198b8b1162bf0fa348ab2fd62750aaae5864647dd5562831562a5f6d78680deaf7d87fa26b15f9d45c95e22d6222eaf7da0c2c586578b130d730f68bf430d397d8bf30d191865cbed521314abee6a2e44889120d5e61972fb12a2568b198b8bf106879454c5553ac6412eaf12ec3878c314540abcb904f1cd2ab14187d4249cabceafb6887d97f3515e26c995581cd63470b968d557e2ccb12bc2c57eb97d9d41958630c93ac49ace65a2c44d4b1968cac32e5f6162d107b2c4a19d5a2af057686b1458b168bfc1d562b91355168ec38c85cc94a18f62fe161727fd0d1958b44fb05f496169d91926e9fc2d3b3ed62c3aaa0c928549944ed17555f881b0c2e4832fd17338cc761a9d1190774998690ae48089330d720e66f0de3bb0d12ab5491923223335488b922552ab598b9495010634592e30c6f55c660628244cc501112404cafb1728093330d5623a6bcccc38c8657dcfc808c355841a2c3bb0e321133d4048c9392a522464cb3f7dacc55848b0d412244b4cab97d89dc3c504c39abee022cc59c4c2e4c34b8452c45c516408b2514ff4ab0d07431626189130e52fb8cc5dfaa5)))
(br 97
(br 90
(br 107
(k 8 13 0x11d628c55ca5c41c979e92705d5c8811a556979289796a544c91942d56254999387115642d732107155903354bacc102b9a09fe2e4ab4dcff156112a5235721328b44dff2d077558219748b255732526e559727fc767e0ca44a9420c8d225567fcc4464e22ad131d9aaa4494439be9e12ec524a62a326524a8e90eb99f9194ddff0315225c3ea6c4fc3bcbdf69527e9793f7da649e102a320e60a6c544fa2ac99ca49fced02970d29509710643cfdf69ba64ca0e24b9173b464254990fe979fa5efb3d8a90c14dc2c9bc0dff0d)
(k 9 14 0x4b49a9524d4fefb18a7da6a19b355994f2bcbf3fe2f190fb5486d33457ace6a1532d21741908af2fe2f250b33043e92a32ca55e1ec6518d7e266a5a327d9ec938cd8c9459a9967e1b5ff0d20e12f0b9291618a812e4ab1025c9573f14a98cd55210f3f47c1b4d252cd566184a91074093c10e973499454e3e2a71f2bca6afe4e47c5492abf9d9ec3dbfe1b550c54b88fa0f3d173251567fa161c66b3113f55c65522ac85c1d1f032a266b250872ad03195989fc94448fb311725597f551fe5fc66062e441cb313f4ca5cca305ff3727e7f8995fd2c388634087146c661b1d0bf279294ec7da3eab4b8974590711249435ac67fc64c5a687f9567198cd4264ca0cd92a32659488923e335f662a5d5609e465172d4944c67625d571d5c943315ff3f54840a54aea74ab19aaf0d2408695c9374c956254711f485a329a9965297598c512f3d26b3125a50c2e6bb33989ff19159a1c962f0f14a265fe295315584ca7425e3e87aad662cc5fa04408aba5cf449cda5486693aa540c9456c812cd3b358b88b87dcd50e4c4ff4f19a4c63a2064a157313ee6b2f22e4cafe0645d5b1ecb3057accc11ff31a58772cc50e5f594c5f69907d15e7726cbf3d94b7fa361b01))
(br 98
(k 9 16 0x102991724ed0235d32a910e4c8b380cd441e3a6bc842bd2f0819c9af3f9d92f1226bcfd330d09ccfe1a0cb0d2e4a799e271726e86906274cd4fc8f8b92767eb31224e9530d05c93aa940d0d28a5c3d93f4b89d53c5396eff81a369a033bf45d40a6a9713a5787b468912052f0d43848a9caf08f95e9111f7ec0502970b93f44ba769e8f9fe1fa52a04ff0a540a755e838bc64204994b89935c40932276815ca6e97548811193186d6ba94990a52067619532971224e92e274c64cace6a29485932b312d4ca169da5c83a364215e8b14a3fd5e83119b0820d4a40d8572978bc3c578978785c94a976b8af25c161514be87a952e244975387ea5c9c99a5152ea557a062e1079788c907466729135e7ea7040a5d22af86897a944aa8c2328ba44d79f85292e2360e9197a9e0609183a9c8babc27e91226766f14a8323e174a5a992d2749aa4a96a0440c367e0834ea94ad8912c28ca0e7e818b92d0cb3710680a742465e2467f0d4ca5d5243c19b2f2bcee3f8a5ce41ce6b513350e910fe21ca9a971757a0c4fc8085348a1c9ca0287c5d022450143d329759bec579416b897878d79684ba3e1f6a557ce4578a7a334d4bc04578a7a052f0f8b88d2329d2544e8af469b44a88cc7c35eb72f232339196bcfd02978689d234275031d12e29a811b4ff018189b13a4d883579ec4d867419354fcee23232a0c9557a942069fa749fc3cba28296a6a8ba955e1fe776ba241dc7122465089a0a32529663a29499206022244b5214365e770ef3f6b92103299d023fcfd1787a5d52274872024c9020cdb1a061e9710243d124750143c4d61e809a49e91227f2543e32814e9fd66ab)
(br 102
(k 8 13 0x40503097489630d08358b44163193453a0fefb11d58e7e45e3f1948acc4587b25d52598bf4b448c661a0f62aa0c29d3a236622752e59c3da3350fb48840accab434408bf8189b2fe1a9d21a55aa60240d3f1522a5f65fd1c2a5f70115250e2f0f3e8b321a27566b105ba5e1a45d0d59a444b8bf3ee7e4650f9490f8b89712eb355aa4ca13b192fc4ec042c4814e90b50c3d0fe834cc3da32520616e9120d6616325d07292ad0345d5229c558af7d9dc7dc0e0220d01101468af286ff41c6480906fb097408a74686906596dc51941c3da2a52622ac599a6322648186899205a24648c9f73f2325f9f6d11570d2ce8e25d4120efb086aa52e21c9759c6483afc4352e59a045584fe6e1951955aa52ea54892546446cc431a5255acc3f92e1fd673f0bf98a4a3fe331712e41d5e4fd435389752b461e95)
(k 9 16 0xfb2ac4ec995fc1cc10554f44fd0646b45f625c2aa0e3225d7f352025588315e54c1df609740d548392f2d202aa9457f2512f8090725c59916838c8a92cd5625c874bc4ee7e7f166af7d88eaa4d128a11a34ceeab075f9948c897a5c7f09daa60e6f102438c13792eaf7d896a1c17552972bd561a47b03dd5677075f84bcb457a0efb15257945162599528bc7c60abcffa889745c64859559d8a93d8a94bafd0626c2a67e2e52f2d0c1328ee2c4278dea983bedae951720ca7db061a13b5c9573f203355485512e60995a21830d344598fb465522cd5586847d0e9da8a8d68994195f65f85fa2c32aa4b38090d404bf20210f3f2bd06fb08d98c3da3354e91923e2ce32ab0f6bf117a891712e438de6d2be76fb2aa12ebf8685c9529715ec129e8facd178c89d1b4b325c175667f1668fa16434d19da2eaf7da0c2765d5c8a0aa5562a5f6d70c6949564a4ff2e44baad5215211a4d97ea93186b9365faa557319a8636885792f4f4662f0f4abf427ea95c83fe7e2bc98b5d12a92cc5986bcfd52b987883534b312e7fc0e3240453cde7fc6448acc6b96640e022424c6a6af4483ba5d72a95593d0ab32c047f956988fb5c8b716332b5e333f1198793f2bdf655acc7d8af87832bed0f5c88f9454e53b57bec4ee7aa7c3e022745166693a044195247cfb4090f5999447d2e47cff41ae4419293fe1e958cc5dfaa5))))
(br 91
(br 90
(k 9 14 0x1434ee4a2b6269724a8095a29447abc56a03134b8ad14a38c059a0af62c650f14a226972959b0140c5c4663a2027d2bcf62be0e2650766841abc80a96cd23a80c4d2e1f4ad23b071264d88f50d535787b0fb531331d1a6269707b3a8718e87b8089f897899c49956b35170d2323358a26e1a19b1914b251ff0d419251370d12e38912bf27a988819294d1364bd7e1a7d8e89b13a20f531eccb130caff21a27f13475094e8cd27f1307b34ca79fa5f3155850cd3190a5a6cd24bd1d4cc35fe6d5691d43431a6c2966a86c4c2263a3e847c754a66a06030320211b0d5688f46d0d8e856cc424d5b0d11d98a7a808ad869f5fe4742436192a7a7d106878ab9293d23d1b3fcab8ea243291db1c054a11787c944788b23ce3190e210383a32718ec344953d40ec641c971d4e30107144e1a434ff458869d5264cab59aa907543cda15d5a2bca2a3234c83996aaa515e52c3c21d4b012b65a1947d23c32832c651e8323624dfead047a368a14554d029713d40a968214a8114a8f96c044d92e1073f45c5298d1f0f668af27eff15e1ed9a3344b9945784bce34b669eceb47136668cd1d48d4bc0449936071669ed2e0774b1fe3f94b27a4c296cd44cca973484ba6c2f85f69a96ff46ab61ad1)
(br 98
(k 8 13 0x1132271713244e2e19a5cccc56c4d170d12541e9a44d0b54d0e8b885d142b62753434ea4fc8f10ba2aa7134cacc2253640c2b50e334a2c72cc0db4357c5d2247d3f40c3fd2245c5d4a1d5351225c8eb531030d0ea92c0c2066d528af2a7130451bea6b940c5d2e29c99a2d0309aa1e8213552a7e8799b1c5794a4c527998c722e2644ca52e4cd3fe071746c64a1a76172af4ec9d9fe818b89b334909cc1a52226d1a26c9944a0d8e122a512242ce699334669729759c3c8c89399a4051957ccc4bc4e2e0db2545c27e814ea9e0627498a349929e54d338f9634cd039283fe973f89a24233334686f409320ea2c859569cd12a56388908166a7421d8e1cc894ea942430f39a6566ab)
(br 82
(k 9 14 0x2b4131a9c4d5b1715380972a908166b4431ca98e854c767a5c881c764a11f031fa66b1c40a6a7ea7ab3206134611967aa9808b92b525056cfd2f59866ccd8f0196aaca1845a25210b93fd073f548cd4962e405250ab9883099a39aae3f3320292d0d8e20c3991a50d3f41b35a22a4cd1fa669e48096323a486174f92aad670f0cd459254cc89a2e7e3341fa66d3ea6830cd438a94791d0b2cd19b3553aad663342a7134595f336668d06b10e44ace3a26689d764a29e8937aad8e0b3274b909d2caae7e27f5312254aad1e156a77fc7441956379fe2a454c051ecd81863d0cb310259a4e23cb389bf40b3a9d15252c8244da54a3c87accca10ec722cb356b362e286972524786923ea6059a2c050f4688d95c81aa67328a652368192da9a3c40d1e51535a1bfd06cd68c644a4ab5987b6890f47d2f28f1316297ced162242f93b449ec89a768b6393d24a2067a21ca9a2e0eb90fa206b93fd1659839a448d15357e3e8b63ab422ca7a988f3fe06534ab21d8e116b911eab54c663a22eb918e891662348b63ab45689e95b3f5984ed16ad63c4c2a68b639138bc65fad3)
(br 102
(k 8 12 0x12ea931cb356cb4969a30721e31cb396c048e88b45c2ae26a3cce5b0d0815984895a7515b17869a24050d31c868eab35590120483c0c4c89740c344cb457e5745689d2b52f170a993a973ac3483b1c8b9622b49121a8b08a55c5ceab31621261ed534bab4ea26c9746b4633451664c57e8f89b0754bab44e88b56afe1a0ea2827554afd0f6889727425cd2ad1a28d056c5d522b5661fe4e91e7109e7f8f6ad4581cc8b2cd064baa44190d54d2ead689d6333522e2b465869a2345331a33b808a911e19566b116668a2e978c85ca3232aa432a04474cab3558814343e95a4fccaa934440a6681c04549031d5f8b1cfd170814b91e4cb441b4479ee6629a7ba1b1c63a2e21665949632174f55ace1f25)
(k 9 14 0x9926ca72cc2265326c65808af41c9b3aa5c7f91d4b8911fe758b8234ca914754f190fa1534ed16910caa995381c760e2aa7513b45a6cb94bafc8997299a2e45c9accc92d552254c7b1168d80889a767517e1f4ca8cccc23522a713b10e48d7ccb258eb4c2e61a2e58e2273f099afe1a7526286a0335549130eb3111943dfea9085cfccab96883e972a931c1d632206031722617f1329c89c5e03350bf464d38b880a5cbf34c3ac66670d4ebf44c519819316396627ea931cd12cdfa3fc999318b825e86a3cc5a31922e4fd1399cb4898689173f7fb4e1a2cc476ba4750d4ba0e8b20654a0ea721ad12262e61a40c34e1b3b8e8a931e9e31d03848ff34cfd689d6aa25c69a330315589c848c9a62fc3fcead33d8126a9c650e754bc348c886a449969b1c4c92e22d178c8992450969acc8993221a15f0d4b9d63212e691fe8d12e7512efd69b468a21e22cd169c7c262a95f8c7344b369c4c8c90345898a65524c58e265671d09748857cc49f94f1d0838b9a2ff8c89122d7e22c4991ad113f1671349e66234b18ba45a70d9a854a2e869d41d566ab0b9548b96898e4fd43818ab47445cca55a4567190af22eb95484d92eb96881d4f655ccc4c8f743638ab0e70959c3c44e1a0f6b13997224422ceab954afc45d034e89786868966732acc78482acdb03156b32a43d932c70599e4b193a3b0d488a934449ac434526755cb4e4aad)))))
(br 88
(br 127
(k 8 12 0x69ab4d11a6528c7aa8a55c9a3130859a6ad16b032a63a1352955a4ab1c5f88769b45fb311ae8b852b1c4596a21d4b038e854cc14fd2a15a8752b1c4a9532aa47cfcead10ea50cc14a90f20cd352c5dfa2d53522cc72a44191ed10c714ed79a9b44798e24c8f5495a20c46d15a2a566c644899a474ab1a2838c9132aa832331d35d6a1a29d09b689d48e9aeb56991722e83066c4c8cc0d4e8baac328d13ab4c4652d55506104439c449c663a26c89aadaeb5368689ae8d1178cab45f9134662e13a56a0cbf689d49697e22e32950ab3681ee96d13a93f52e3a0ab9f9b489a06956bad66222ead069c5d5a650915557e950a334d036bad5830d)
(k 9 13 0xa9276aa8a54c61ed11a65598e295724d4a52d66231cb30c737a94b58cc745052a5c95a5f8b36982ac3ab1cee5fa54b910e0e6952948763ab5f634c568871ed2a3abeda2fd07dacc4c556c7569724d45a8de2d5570307119526559357db1c7dace3221c1067b0871cd07312ce322bcc77dcd487ad5a2cd0558cd87ab56606baad66ad908ae89126487132489312cd2aab39ab47d956cd6389893193a7443d4a8f09b2ce1ecd0b3879a6ad68856aacb534ca797f1d1a626e8f5ab5e0725091468fb2fc6bb4d5a166fb6687da451d1a27d84cb1cb3a28d7344b3aaab42cd56cd328378b3558549ed7e21da73319a5557e275a6d115e989312ce266b8af2cd9afb3a8d32fc41cea1565f9d68f2d05fc9d223da3a57994308de9786f2ba7f7d855a4493698c75fab41672d195f6cd9287523235e5a2a457cb53292aac99854a6caaa44f660afc8386d5c9392be62167558987b3043f95f076bbed2a20eaf20e608af15ecd09b3f91e5f877579d4f747024da707127199f87d26cfe4795e1ec655fc744649b3d88f26d824cc25506af83b5d6b0d))
(k 9 14 0x226c518b1709925475568a952c8d62b1c53a2e0ea4051a8ed2d6b0d075568ad2971d5a8ad2358b0304cc353a66840cd24ccd463a06755691911b1308f8cb3453a2f0d4a8ad2621d51f1915301152d715d6b8ea1d4a5c4c5391f038e8ad15a4dd761652c81a6c952e51b0d5a840c4d032072f17266a125ac2c8591769931898ad819a4938b9a5a06207194f59a8d62cfc80a322d61a09963ab421c9b86ad429635d02b58688d262996388f26d52c569815ab5a5c35170a599ab58684f3352a315533f898c508f6684fe9f354c58b19056b34439d56b0d819ec3a9194d47563856b1c8fc5dfa2a4d70a344dae4c6071d5a89aa7e4756aa92328fa26c7227172330362a248c875638ad5a80eb3156b1dfa1134ece645c2b62735a5b1c4663b036284c94e9d122499a64691340d4ead22e4cb143ba021dd5ab586b0410b63a2e8d49862aa51734506117a1cd4cd80851b1cb1c7c9a98e8bc04315214fc995483367f1d2169926244a0252d214fd8b416388d18b418bc4c8e98b035591740c6baa41f60635c7d54cc42a5ae262a940e3ab911d4b5530123e47b456a2a45c98a45c4da64afa96a9a3a8b56b1c4491d5c98a0b98eaa427b3f8ec0d1e2e44db144c91d45ab58f1300c35d45ab4c56388eae40fb3da0b15522631d81b5cd1698c518b3f23a9a95e8b23a23a652266a194891573f6bad47e953628c56684a95d5c95a8d34d160c5308c566a3453ca0a3a2359b3f89aad4ec70ab9e86bad45a93f55a9c21d7221d5a8b8e8568ab62a9c6bad59b0304795b131392b50f469a62bd07437e816686af1228088d2ca9c8f10355a54ad6688798d0328c56a06ab20cd362c5c29c87a3d6a034cd686af15e8f41b4632a5))))))
(br 127
(br 134
(br 103
(k 9 15 0x87ac49488ca1eb16191943cc98b887aa5a28d020e6e4ed1387a165243c548eeab10a2664260afc8ba12a18e90350c4c61e2665a344a19c632465fa4b51d9c9d4689161dc8b3466e30c7320c8b87a1562287192870f0bf4096287a5681c244d8b14191340d564e542116b1085136499d672a15fb0c107398c8b130caf8787510645b0c4e562735fb466a45c8bac481c25929d26a4c88d11a4e8e6934241fcea9aa64ee1cca324c995488324c2869b58839cd51b191362768344e522bc468b1236869b9ac3da2ad15e4650f182734682fe72a130428caf509038ca05862328792d43d1b1721e50887b5c8346b0e5225694a6abf2842866b2d08d30e5230e6b0f4c8bf17e9693587a648987387a33170d79688b20d7e4e4838c93f07398a6b4387b0d6228681ac45597e54a642a4d2204ad2acc1286b139c5d929516e9a8d1252854689ba8d5228d3b054c654737858988a98ccfe06206c3113879869922681aa621e992048540d8735152939032573f14641cee524ac54c4d039aac454ca9a8e4e28d5223293d1c94cfe06c9b0931068a355a1a4812c42b5a28d41ca421ea961cd42bcc640d0640d164dc93a068351b26864855310ab186910636a3454c75265452146454c7546153194dea72b1299ba322a527648c387d0c257519b95d146a98cc2c9382ad5b274ad920be6b8d134a348110e458a32fb24989a2758cc0e9ab5)
(br 96
(k 8 13 0x43c9a909aaab4c50eeb5038c2489a068ca9d3a2331d45d8a15e7121eb921f3525624e331d5aa04b9935899a61722bce2810d3a5935819dd6a8d0ca5a90f62a640fe9d558a32acaf4683fc3d1d35d6ac30bf0775590f091224391b1756861d9461a13352328ba522448710e46c5c34cab4890f099aab4ca156770ab3b8a763ab50a1870f039c5e324a4994d91746afc5567643a2ed34a8a5cd4619a69ac3c2069b4a869d2cee52d039ab5c40898c4d034bcef1d5aac41f53a1569d234ee10e51529094d0e13653ba7461a34ca21c11e711f656328519a68f8ca04474a5d353a49cd3479274c8a5abd1a775a81cd6234d6a8f08d8b9321ccde1fc6f61a8c4394b43d864acc64dc21ce6618c74b07b31afe4e21c8b8c6c3286509cc94a9b038ca9d2ac9)
(br 61
(br 166
(k 8 12 0xad1162b4c553841ab5a28d43c2868b56afc408818e87108346b4441a1e81a192b474289a2ad81ad42d5194e8809a2750b5549a28d56b4c6290f4ca1219ca95a9091024ad1d988a98cad60642412a6956871205aeb569aac29caf1a24aaa51a2bc8ca361e5597e20c40afc2557e8cc3c26daf035ab0c4e8a19a68b5689d212ad3a861aa461aac50d0338902a74a81cea6a191981a9c8c89fc660615319a5b0d8a54cc312a54d0c47b4c4cc0c12a3db087125632812a6619a649d2f4ad1981c842a68646477618559c4a969828cad1981cc56ac9)
(k 9 13 0x10f34cb516a4062e20da28d20669ca450a1e5a9172b48c95ab569c7447552418a711aa9879294750f23a2661ea75088ba051d4a4879ae995ab0c619a6819012c317898c334d032072b9491340c2b56ad38eaac4a9135589510330cea40cc342c7481868a0e87358c84ccac9aa327ea0c4ca2f4311ac312a476ba26d8668c4e1e4852d10f848d720c858ccd46ba56a1ca4216331d5a88c95b171293a92942b441f61e0e29b8e83ba6daeb569ac4588ab4c88316f430ad5bc0e12153130b1569294a98b03538a912a5493aa709162adcab619294652124e8ec044a91e30c874cd856ac917e43d6a314a12a634ad63a152b505187b44214a9a1c5d1d16a68ca51a296b511a2b63a8cc0c5a93b15ab546b4d56274b547422f4387a3a50e528d618236870f15e6b8d7b090f35d361136bd2ceeb5286bf07309d214b53bd2e2681aad3230c26c773461e2a681b46329d103639a245ab42b4d1698ad11ad11de1e18e29cee45ab49490334d0ed18ca1444d4396846d0c2a4735951b1387856c5da611f351438b987298ca54a1a0635da646495a1f4307581a1e34e332f389192fc87b450a1ae9b143a5cacbf2870f4c9030eb4b25a1d6972b042cd6264eda70f0ee26cd34ab5ec2b558884909569d42ae1250d035390361a545595a10f6144ca5d0c55c0d4e5858623a3aaa532c508f5489511ea938871b08951439e8af959c42882f93c87389dd3244c25556d31570356ad59331))
(k 9 14 0x206d146c644c91a68afc13556b451ad313229b2b2a51a52cd38ead4284428eabf4e98a1527511d8c94387a14c546826cee75286a6a34418e22fcd745889d2cee995ab0c699428c9194e855da27346851952619a3190d14d9870f09b4eafcea12661a3a9d10945d46498d18584188324d5b17a1c6412e8622cd18992622cd161c3c56a1215b434ee2e2770f2b5a2d342846a144d44da571d38aa424e562be4cd86264ad0fa19dc49961899a6d15aac4274a32a4ea11a48a06a71325394320d86a9628a314340d1aa7046c66068b0b1468c34591ea95ab244856a0e2b50d285a648d16a4c90fa8adc5a8ab2d6c221ea750b0e6a30c56aac49c69aa64280ad63a2724255a43cab6690a344eb5508343cd790ad434e420a990a565b6515a4e4ad3a8ab464a11a6ad429515ac7444e1e5a8ab54561619515862e50e1229d09287178ccd5621629d10ead14221c8b569d4245560fea7618c390881a9cb0b0d62950ab8484698d035389148586c5119b0a022c3272a642b56485ad2c5aa2f0f22e164715aaac44e965f82a5fb1387b0c5694246889c5d56618752266912652da61c4ad8982c95a38d2e06ab29ac35ac7422681ab444d5abf2868991361c3e6a20689ab489a06ab0d74d8ee1fcd74a97ec35aa642855a27443887a32d14d8bf45ab4ea26a68c64a13f50a4b4a1c3cd31868b95a5090f46c4c7e887afd2b50a33354a8d12aea1a0ca5cac15761899a645e870f11ad724e8191943cd79f96189cd434e5e89c756ab12126195a4bc8d42cb1226c321250d035391361d952a25eab2b457953170e61ce86898632ae06a729ab08eec36289523c4a91e264951a68f27d2ca9986a188f69c9c5590635c5f47aa44594e4c9562b50e2ae9b035ab26626d))))
(br 126
(br 104
(k 7 12 0x67c3cd32264fe324ad0f988a6cad0b45d1313189c3c28626d39a80a7afcc4c19ac3c10b5f98c658616e5fcd454c659e8d0a0c3e568c8879a73b21c8592b8ca261ed1330e1eac9d41d57e44da62548d0734690a512267587cd662262bf15523cea0cebf43c834ac659eb1)
(br 99
(k 8 13 0x8e8a1316831323b19232699ec8ba121af131ae62cae821095054262cac1aea131683138ea243145698aa78e91346cc41d48d5692b62b046991d506262828d3163211a89cfd4234c751168d98adc4753550542608d38f895306321427508ca8eba54941156a736a143a8469ccda56cd434d0f9a92b43d13a0a5662b10ad28298d2c399162bc8b29cb7398991f14e35c19d2b3126219c6f95b168313558506629326a8e8b1476620a5b5d573d15d9d95731a0c4e1e43d1d2829aa3a1af4198c4c2728b2c729569ae4c63b1f6994344c15d55a9c439574189cfc8e9ae4742c4a143ab4d745a135311a144d7314de15a4aa346f286520c5284e649a9ca0c25572b021c8150c4e3a8787328c2c516d356849a34ab0ab39926a195c5e32a5)
(k 9 13 0x4091b41262107298c875131a0aacda2fd82b1113a095d29d095352915e1cc8318d8b418785798c1bd5e53d34578af53ca63211328d8b4155a94529560a19ac3d86326562acc33263e0d71af1d61a8414262c7586ab25a8e95a62b2413b4792d4ad56c5a0a94a0a3a254c39ab3c5391d07550cd586224a112abf12a14b2b62aae8331898a729a94b0c294c58e9750a355b16831312a1ecab62887b154a32454d06a5458c953cae32a925a304a5315920ad52adda62925bc74b10b6a51626794a18252a848eb1682ab0b115b354759ebf09ca856e589394749cadd4ad30c133e8a0adb89533d5298ac989867a34c92c4329424ea046493a568cf58902194a12b6ca750f644a1461929679431b450e52c133d6295060aad0224457a2592c50815b854b2450992205072715a0c2592a59329a18284812a63a64cb6261b487906af146534b741c7c5c8b72a481328c14aa3c558793194620506c515e324da4092aa195a963317)))
(k 9 13 0x23295c5c256572714a6383054d40a94c78ca561925553d5a93d52c7c1aeb19a88f28467afd6a11e10f1750cd493d354b1981c742ad8e26a951354b495c7556c74c90331d1d27a9694328c43b4c244ad9aa3a73638c12b51d81c654a4fc9d8a72ae567b1174ae7aa540d92c50b12ac559420a136c7481a5e28463a0e873558c667e20668ad4ab20719a693514256941629a31f12a256612c419cad9aa858e16220cad50cd54d818a10af23c871de86831074d68c654acd13f12167cd49591f133139a91390a942346d1f67e23c7d6787d20c4ecab2e9328f52b255203d9f67e23c3da6662c918606147b24ab4ca9452ca952b1c558c3a694d52895a26ab21e44e96a56387b30c30e3225a9930d56a554cd58a534a9186d127a18aa127a5b98aab638ab4f5524648796b3d68895c3c2ad8e549a319a6a959a2ac9fad4c529a146855a8a5d3632a51922156a6984d696b514a2d56ec90a5a96571934e2e8b17e699926688b932c9069d3556535927b628558a59c53244d174ad9331036b5d933f5a8bf32448418ca33ecae36b56788d88cd362e6191b2572d4caac3b8fa5054b2ad1e5454b2c74142932b50cf2ae9e89a7e27b1b8b94d33c379069911eab95b254aa91426994b44cd30f6cd182c5558a5c4c8c8a94994628e3653c62d0626ab52b1e3b01)))
(br 133
(br 134
(br 100
(k 9 14 0xcf0c149afc2c53a5a8bf4a8952d5828f262508b3a28bf2cd2a2b56a9716e44d7e4d53a1628f2fc4e52e5f9bc4b8c15fc5c4651e26283ce4c15fbed2a2648b9328f04dcea9947acc8b932b762a4483a563ba2e45c777d9290ee75162cf14540a6a990ee3692e1dd9f1703d9d4ee83890a7298a8a7767bed3a26267bec991332b45c67875989dc4b9350f3451ed32b3568b09d4ab0ee245526f0234de779896717166fb628992762659e989456089959d742660f2720e20e564bd433b87559a5d6aaf1664b8c14795e15f4bab44792ea912eab1221d43bb152eaf37854a3458a74548b33ea559e166950914b89755b1459abe26659d7e421dc3aace62ad4c81fd2ab10c1378fead1628f15a4a813d061d52f3ba759eab09d3148399ea9a993113a46b3ceeaf7d81dd32cf03bb3d32b313a1dcb34cabc97899863a9aa59e4ad1960a3c378b397a5d6ad70bf0ef074889ca5307304ca46418d5f070164db310b30725ceabf0fe83982654e83b8fb3112e7126232a648c8cac15a82460e59abc3b93f2783bcbcaf0ee6f48a5d8a0ee1a4754883a9dc2acef3f27a5c41c770ea9d8c14c55594cbc55cfd2e6f0a94b9822c275599fc5092290a6220ca3838a10ea348ba914bafd2ac3)
(br 88
(br 90
(k 8 12 0x41c2fd3626d9a19a77579ec27e60aacfe5f947564a6d7492982a6c9d5e4fd07304a6a6aacb3d864fc7b41d9a830a6c9c96cc5361075928e33eb261137a6c9d5e20e7f1364cabd9b2b0549669a8399e21da64c4438a33788749c1cc12b2428c354b3e6e09b36d34a6b3c2a4cd9fc1cc18cc744ad2f8c85791e4b0ee4d91e4a9be6208141abe0e26caf23d8209e9513220d2aaf1064a86f204eeab0fb3ba568ca3d9ed7)
(k 9 16 0x1f7310d1aca6a12269ce4c7a28fb989d4508b930d7e24492aaab9698c318683245f6851f61871d35e3245c2fd322cd87374b48e98719a282de9ad32fc5f8a1106bf838aca059e33ca12ad66c30acb3d7e698cf1d572d120e67867ae43bb5e9a204eafbaa883166679d53719eab25a24e5ca0e0e2567567afc41cea1fcbf489aed305999f599b9f61866bc1ccfaaca435da67d8bf24e6bc86ab4d0cf50867d557e15f49afda71d928d10c367afc14331928bf619a3370d130e7235d66264c33459f2d1a2304b32628eb3d87190af30e7234a62227390b39697f27488cf6bbee6a9d0b94763222e68adda61562cdf6870d135e3235da65f9789b92d5592f69c949aa6e8c9a6d10899ae77498611945d0bb1359becfe35c34dae772261a6855cb4469844df691558d341cc151b1cde166872ac4d9572d23aa2c6459bed9e10624f3f4c4ee63a446384eb3cee49ae57ead26a1253faccca4d53110e61c1c3f88e9fd0eb39b89aa4b3125e30cfeb30ea4bc7f59cb55627f1d20f450c33449d419d4b18932dd06aa861cfe3a8518620da3358c95520e272a39fd672507f11936a1e7e4bc3a8e67f59cd5f6cd0d746a32928998d72bdf7070facfaa8a89bc5f9a67db06fa34c60afc67c4c838b369b5ed630c9da4efb1079386f6bb4c30e76bf0af30d555f8af35df669a347d89128a7561c669a0de9135c61afc49d31928bf61cdc4cd362c3174898649cd70fec35994567cb498987190d217f514645f9ecb348893afd1998bee6a95))
(k 9 14 0x284910b9508468eb3348aa44a4fa2e46f1f59a3356a8119ad10bf122c533448a362e5a8669229712748acd326885699a650814ba0e335667515ab594cb49495a68848cfd2989925345720fabf27ead10eb58eb4c1a245c20d5ad13a9532356b2998834cbe4797e57c5c2bd02b58ec644893920cd7245f612e60a6cd113f4d8b31ae40a5ec268cb4194770654ba0497a7eb3b0850acda2fb0914b9825149140c64284489433136881132914bafe6a152bf2bc3b9029724eb313a15e5fa75064d53221555254609951a14297095275f625caf50acceb390ee4d56683a6e255f6255075f93b49c9acfc9a99b19b1881334204955fc1c4b95f3f95eb3aaa444e8fb2ad2a0818ee97306be6f4bd6ad7948b50c63b860ad4a19f9bc2ccca3babc244812a4de2a4489528d2055e2744baa491284245528d16a4e8fe2d4ca16ec548a067f191215484292e7523542488971230740afe3ac309b569ae2b4d77d82bd6aad06f5ab5c428834ac89ab43056ad7378b516ad15ba3417295172b541913958952324ae6eb56ba06521f6ad02557e81929320759ba32ad0a93aafda29b1f64c8fb2b23aa0da225a7da652a45cfb46820d2f2b5a88b96a7da34898d19693128450b466e9956abc4085f92d465069d25499119389a251559255427517e8c8a9688c1346da8d9cb0c96a322bc98aa4234e2ad7d89ba32713048ca056ad79a9352b49a95aa10c39a8a92e55abf22e30d3a15f1730d1b1926e1dc8ca6ea9379374666a5bad63acf)))
(br 126
(br 104
(k 7 10 0x28498a6a8d1f62fd1b23660cd51ac30af7d8a92dc7dcd51acf12b9c8b746d2b9887da83274ac95cc50a4e53118693a264ad4743e63414a86999ab31a71310930ccd5999efb12b5f9277d9a613a63cae1f319a859a0c9b23c4eafc429264eb4c87887698d3598bf67cd4b39662fd9e0e70f988c34285fb3d2a66d064ab1)
(k 9 15 0x9323c37abd0f34ca694d4253a949295cafc42437cc4da57aac6187d649723258a0cfa4cb45899f414a819e859493952ae4c525a9a858a954994a55f621e53e522bc87b3e82a50bf11ea521ecfa0ac45791e67850656a533e5a2c458972cf7d849c743c9425bd3c50d2ea7b0e1e8192c5c5f82e4a59fa5cbf0b92965a28682ab89887c752917e55d0420e1e23d56a59284b5558ea83130bfa0a6b311565f847682ab2fd0f8bc949489888d56abc4695ad79a898ae54afb678fb4b42ad4b31282838a52ae631d17e25498a95f72912d4a5f633c488ada0c972ae82a592c5c5064a17e2948d87a566217e26c55afceb3150cd58616ebf14a8f4ac5f95612252a3cab07543cee5fcd5f6951174189d5f852a0c98afc67aad2b255887d4753520f550a157895a5ccf6bab489907a0895a0f418e837cad179cb1592a91561f693948951f6a7a866a15aab678187079fa5cab0e6a79870f1424255ad35b89fa5cab34c2e69f0f1079685c994949734f8792514f43d43357db0c7d8fb2ae4a1f6955cb3d0228247aac92a569f91ed32b645e9f0f15645df6494d787b0c9293149556494a0a529acc5f6cf5292b0e6ad0fe7916e42494c95353fa845692b19ead92aac1fe261734f26a7f21e4ad314a98a4a24cb94d6aa2627787839b3c1ce6a7f56bed622dcd71f67f2941d4cf4a4fa8b8679571384857cd5297dab44b8b71cc4b94957a052220484dc4ab47b1592b30de075295424fd8b4115f25558b38783ea84ad24ab926243e4aa56989fcacbf2e484ab45f92a34cbf3e8ad84cc406f57d5543070254ef318792d14b2914a21d9b3556bec2be6e2bcad7d8952b5562bb5f698952acad4ae1e2e4af5fc9562c7))
(k 9 15 0xc98c90f3252a264c959a5c4d56212f0f14a9ab3d66096cad4acf12b93ac5a20cf4ecac23d6226a9d67b5e0621ed116626ab367a64599a20c30f6384194255accd167a942ae6a959371af198185bc3c98b4ca104da7542cf6888334c4d50e1959f3716e2848367a74679a67d86116e7387ca43f8a79fc48b3e6aab5986f2dc5990e1bd355590f5b9cc4bda65fc0d8eb156c942cd9e33c2ae6a6d162c70489a56e2ad9233d3f58acc4b893204cf3256681ad420ca347835942cf0609b59ea6a2e8f818ab5358e17c8f43c8795e2459ead53566a58c92b08f52b4d0f19e33e6b3719e57c52b3e666986d16e61a04ad5fc0c5f96e4dcab34c9bc3d4ac792c742444bc3d4a2cd258e855cd452a1e2652e47556b30734654a4c8ad475562cc7387b1d6e25c4789d1af2d55a5425a75264e625d562332d4751eb364b142333514b0f47566087a05669d26aa1106a5688ab12e0eaad558ab52acc262ad55b1c43e4a8108352b456e02e536285566d8cc0c2b42b662a19a89acc64a2b4a152b1c498ad7d8b92948c8814d64a9d41856cd45c8aa9fd5a4ad3592a4d565548ea532518e15a92aacfe10b191f6ad43cd542b305790e9d9a8a52532515b355092b5a93526aad7d82bc834e937352532587b4562cd)))
(br 103
(br 142
(br 134
(k 9 16 0x2a43298684a4b5924c84cd4588a93aa844da4e0cac314325548c39a869284c126a5bac6aabf1166188b2275924d3630d1324a9086558d1c5591a90942935493324b135b88d2c4c1136a19ac3c8ba1226b0930e060baa12c44d6ae713053999c640daa19a8cac90978c9356488989399a6a9b04b90a8d0de9b182939984693649ccc195372589c3c46afc4e5039ab244b858a749b25c4d582939989781c64ee1624c88510a936baac9b90e4d55ea1087509264c8a12646d9ab25664944cc934689b50c3c24c8d99c6450972bf2429ab2552ad21e46834a4c99b26325b849a34619af352dd0a17eb70715ba333311912f3894355579af2b0e2135aaabcd795a26774b869264c9939352dc4055a1c456d7dae3eb25198188f1632511a4cd13378a6a6e7549ae44c96211947ac68e22c8d264b19a8972328f3783ea5c1c54689a668f0fa38a2d92d70714b9164dd194991a26a714c88ca8c8b58b0d52b5)
(k 9 13 0x479431914290ad45b81ce6aad8c84c89d4996ea103fa4ccac916e215aeab1726495614255c9632a5232284719a86bcd50a93ad656b305bad60e2d64a166b732455cd4b515629b174788f285162ad6623c50ae45091f5336a96330326a8c8ab648ab3685fae552236c92ad6614d5caa440ca92cd1e2066d2a57319166548b3a28a98db244688f234da464b728246d2b5ba156630c96a642331729f2ba9d3481895d053261a2f1b2368cc9552ab52881a2ca5acc296a595a06206972574b97d4c959ae619662dc46912c3818b32a64aab049cac93a956623c2ea3422c909b51aa58188b256930ad1768e485268d296545414290392a9552b9085282a488f29657275985588f36c9cb7818a31866ba2c61a4c2e50a56a342068f6ba6428cab22c8f6bb24af867559555050a324de4ac59a2e96a554c6d6b010a58c8b9296021559286513a6b9d46b8a09bd1ea58cccc2254a3e9864c5419b8c324a4954b3140573131132b6622fc1466248aae4a80cd4928244b152a3e322fd1914ac980c5d524940da5122e912c54b191194e849b5d5a122ad589310c22b522a0c95010831b52211247d2d531952aac2c4458898ba963280b2566fd))
(br 126
(k 9 14 0x2b456cc66afb032cce4a11ab9126d7263351631c67ec37dc3d0724a3ec6bccd4b19030d4ad78c892a3230d4a4656333878950c348ae487a329aac42c55a1873f87a95f63ec711f658ab592b312d116235870f326764b51943c9a8b35690f4292ab107d4c4f649c54982d732a3484b266608d56cd446994568b161972850b19d97243d86205ae957dc342e443d41578a7bed0f5ca544355615961a130d8789a9a2c31359cabdf630e329d4085c92319122578951949161bec57895899136889115f458ca03412022b5017d860c34d1405863ecd11f655c052335469355052d0ea18689afd2a4ed0987c345052a5684aa5a912b57e50e1f25095689255c868a0c8d244956184895b251233589bec9294714541a04b73a850e734546891568a7a4eb92bc3ee8ec328b134ac656217256cb45055650e1f2511e599434253b87c049393943d6611e59d062629687a34569721dd869728a2ccb10654092ac393a0e871909194a82448b1102548b34a89cabd134192858ce5724e4255869cd15138c858acd5a15961c942ce8a44d562ad873580bed4a040d14fb132021829d0fab186c2486832c351a56886a34ad9aabc2b5f60891668258acca98c8a908f2ae833580a959317)
(br 134
(br 148
(br 90
(k 8 11 0x2872711ab91193d8ca93b0c8487b938a6c9d8642499a87275893b1a23dc9d1b552262a5374649da35724655f2b04ae768d5c82768d99a5d5e1f499152692c48d8986529abf4645889740cd41f49522cf68d097b1a2622e761bc8b19ca693e66a961c3c3ba1224eb3578378eeaf06f24e56b946ab4938ac9c66a4c47154838cd440ce21dd826f4688cc0c37a6a951461c47d1bd1ea95887b08d4bd4481cd44d4e25caa52746502d7081d364e23626234b0ac4328e309438610fa38a5c3296727579031272288ba68714c4c19ad4c2648154cbc9887d60a343e89d3b92a23ca354ac5aec9)
(k 9 15 0x192c118684884986839b82e51a837d8b2b0c84a6c5ca34426664ce26b787a145f8814d85119461a85522270f5bc944d8452c4d1579ae194388cab1205861aefb3243eec689885235870f9889b0838b8a94e5f668abc92838abdf6d70d146902c32a8a9a06344a13da56811f6959ae2ae7387ac4c984cd49988d89a122350a1629b928552b2d707b54df731064d4ce258c266a26ac926a42a35521f61e6621ed433516e0fb43cd4b7849aeb121207b38887509566ac95982a8cb3507d4e942465465b936b126a215365ca35a2ad0bf9992b4942a61e4696333989331338ca1e7dcc492a5a4ce1e205357dced5e2fc9bcac5f8697dab43e8568fa7b4c8d24687d58c3e2626d194ac7da1e56889ccd1795a3437919a383f91b3bab90f46656b15c8306333311afb1551172d4d8fe4e51a4b4bf9acec9aa324688d99804fb3a6cbf3d8a937ccc4b8a9378fe59d1e260de32a6c4caa44e5168d4d6770f61858cb459a2630e76204b12da8d2a53599c3c569622e4ad2c51a1948d0cab154a6afb6b8fb15259873589f42a48b1f6ba4d5270e21bd62a999935162a97db5d9295))
(k 8 14 0x9da122d5870f1338795a3449ca02fb0e654c3c21e8cb453a25d6a811397d9594c61e8ca355e4e5014b4389a30f10f508bf272d1969098c92d4650f4a8a2c050f5aa047da32464d19ca024c41074368d661e8d61cd43455e618b9049507272a53aaf959359c95a2e441b0c46a6b392b5f612ab909d0de953a8954d506af1274d5452d495a3b0e322e441865344e65a92aaf068cc68e0e7434266a4ec3296b43acb0e1eb10b5ac858cd49aab4b58489d2345895a4ec6346cd4aea4e4bad55ec9))
(k 6 10 0x8ca94142b759858c3da3291276882b66b030b19a8ad5bb464a226b749c528a123d6264c662e26ac302ae6aa0cf45054b93accae2a42266b3d61a9602b5))))
(br 100
(br 142
(br 134
(k 9 13 0x4645f8fa3bb048091730c99988ab10ea710f1730ca160cd42dcc3818c3549214ca72839941a7014589321cab45d8215643a8499598d322ca910e6d41c2bc5564e8750accca132b322e97b045ba2eaf09db05314993155b5c458da59852d67014c48494ec12aa1e6aad02dd0f3f8088d0c357d52699f66235c2048d3bb0c698b15b9f69a1af014c93f41c43843a2d662773d4ad2f01186af9a6186a910e61d2e7a0af5b9574b95a32132c321e0f31388b7156d712e16e4fa5a06871134babc1664e6996e35d532122eaf92722659d7d0e57c055a12b939a645e32810d322f1910e558af8bc9d1e2bcc321d2e10e97469c45788d2cc819b50ead07b12e53a1c4bb0c3fa4e4e23c93699f582b50ee5b9391dc37aa62e23471618ab206618ad69cbc538a72aca961ce4459324655f9c877186a997cc415a8b40ebe0ee23d533115b01a5a334d3d8a10ee959c4988ee95a64ad1523b8773891727e9d13503390ab6b90e6187115637b5c914792b15661aa42bd56379867726d352e29caf276872dc143394850220418e7298a4552c383843ab46196a81022e970143931405869913222d0e57d4d2656e10f39534996185b8c643ce4998ba4566c5)
(k 9 15 0x25f2b41c11e8115340ace2e8188f19432acc55c0d4b190a58ca4214543c5cb710e8caae0621d2945cb721e97a562963eab59ab42962e274ab818ad45c83a644c90aab59b145060e4295a214a58c84652ba0aad8a4a443c64ad10257d5348b142a7098c854994a15288fa5709568a562aac5260e2ac32943530caa58c8ab62b0d6619459a14ad0ada2c4ca49665492b40855acc47aa48189b143295a1029710e142812f91eb342858c7cae86d39a848f07323cb236acc0de8fa0aa54a244a527448acc1bd1e55aa430cab18657d4d2e2eeb5aa6912bd668162c662efd0fe5fa5e14a970876294a4f2fe2e17f1723e4d65e8706d4b88b978fe5fb0c44ade0609762b0c2652ea554861aa4b316e25cde41d86132c36b84ca249716f072cd0eb514d538a78390735c838a929e9a7eb0c8ba1d2e25c7f59b1502166850b3439aeb522e5488759b1425f4b5989918b1754a951e4bc569fa10afd4b8186597ea5c7ea6b4b528a5ad4214c57ea5d03170c3a696e0c335d328925d6a2dc3ba1d5a314ad18b2f29ac352c0c30c57c5d2f5a89962856abc52cbce610eb5296a547ace8a2cc23d52a50855990315a5290ab318652aa6a6c51866281c4d730ea2b52944b90ac55988716eb508161b14a58189712e59b5c3d966c50ee2651e23d0aa554cbc2bd8a1948512ec508f32a9552152c510e85152a559bf5563145ba143f4c5529031712752823e2e95c9d6a294ad2658a4bd5f42acc55abe5f862d3c5aa1ca597c0c23d6a2d4da214b524c37b0e0e156c5186b55984cabc558a79be2e8f52aa63701))
(br 134
(k 9 15 0x1829d16246cd4348ab978b30c6c158a5497952598b35bb145892a4e4d21a454a726f23cbf0a9468b55897e621f49115a4e52a5a9a42b4fd809228d4b88f16a2c28f4a95a6912ab15985fa349508d4785fa54b5499f416246cd4ca2352a2356a8760c4c4e822d1e87acd2a21c95568870e2975a89121c5b9822d52e690b33050e12a5a98a874bc7c608952d4c54b9bc49d194a96a2cc6962a3ea607360cd4b70b35b9a621e6aad087a76ab4b87349c8759935608870ad37a5da69516e24da625c4ba8c49e96b3182d343ad425ca5acd0ec5978608da59ab4598911cc8760a5460a4eb558c242b4fd2352e1028d6088f955661c4c115236853a04a14ba74369134b8555988d60ab66a1b44c48d89a5c4c897102a33891a07d58a3c99234c6c124e3889931acd6a2349ca4e549b4478eea194346853a9a26971221c4ad1f6a986b12c5397a450eb362abc4b865608262bf368a14b983354e8b323ec10779f8a9598328ef5f43d1960a9c29e7a3ba329713b4bafd2a12e599821668725ce31903a8d2973895277049d5f615989aa1d82655a8770ab438ee2454f6108729cda3bcc44a895262a945843c7d0f116418a594d0e50ceeaf48acc7e881226245fa6d122719e8758c94352cfd102989233f3ba5d8ac3)
(k 8 13 0xad24f3124e10e619c52f19046a8689a5cb357831a74a695aab528528791b52e9d6184b6a66d294950be94b539e92f96acc819033684aa1c36b0d2e52a7440e6230d2e53c9552847cf44bcb4ad59aae12c50568ad8995e61a5c142854b9828116227a5f0bf1961844d0eb12bd5ab3a2846abc55c4c44cfb6191323410eb342b0d099ea8457a12ad15656982598a0a761250430497a2a355e27587019a894d4c94ac4505122bcc3186b350cf410ea1a995e589862bc5788b412c457b0d6644d53192a65789761857a4f4130d662ccc39a94d11b5791f3d0cb3554c054a1568f156872bc89152a5047ace262ce1216654a3d4a2272d3ec40c655f5316e598b384853a04a92ac5151e55ace2620440a0289a5c2450e40acd5e46c47956b306f47956a952d0452897548ab598b7156a70af48acc9ea268089fd16329740b0d8afd)))
(br 142
(br 134
(k 9 14 0xfe9b1948f83aacd5ea11525b8a19a845a3446c6e0e102ab0ea9716ea110a22d2e8d4d8a1166b132c3c9a96e4085c94275195524d481c95551524e5214c4fe57e073f368992a4a113fafa2e814b94528b1b1230383afc40a6214e814b82dd42850ea589c56660a720af97d421d52e29d573f081289531f0b59d60ebf81c642452e1de6259854a6c9aaaa710a912e8395f59add2241d6265878a9244328ab42ac63204952e6540aa41967e838653aa44995f8549bcaf1530f03dcfc93c1d02bf10b1950b3440966205075084c899548539433f27e2369a9b2726540a5c2a28111a8b9dc1c2269728857e728112e9932ace1e2a4a112e9109145a3442a721531f1424ba9a25ca155cfe06818cb144be962c55109997ab6425295467e97125409514caccca0e232a644094d879ee7a24a609332e69a6f29a5bc7c58a9b3f13f58a029887760cbc9f9312352e60cdc1ee9a13c7b9894d4b9170f4d8b323419566284f68110ab14c449b054d8c889a04329721d5425447b58cfc0fe819d64b31132288510da24cf65958825cb27b40d357e4fc4f4dc25e7f0f21e4fd6294a62a8aa49b92f35e1e8b08b8795322d7f1b0810ea6f9f8815fc0e0eb5)
(k 9 13 0x50972628a50c152a06331716a5097262935928a5205352b6ab95b55d4b178cacc3149b4f4609425cc95075a9074957e204a512e295722d5024d4a5205573f059529031f2fe33030e65296a4bd2e1cc975f8b95151b52c66afc52c643169a89862a3eab18a2ae4aa6d2d1952a062e18a5297452a64528bf8bc945a892a962eb90a6a5d8a1c49941d6a2ac55d348fa654b5316a52c6d5229441d1952a844658a970ea274996291f52aacaa94a4663e5794b41e2652e36b55991f29e26e3ea5145469560ab40c954d628a2a5c6f26b1f52c6455a3649d1b3f91b24a972627f20e92a36559be9e1bc4c572a0c9454e83078f852ae452aac4ba044e97255cc65eb50a93a8a141d0212e83a627512e8123683a62995aafe070115e87972628c58f90f92a02495015f8970b26297250a944e86552842a5c57a954213a57a9417e26a993f2bc5fada5d8a818c82fe37310a555c049889712e5098a818c925143199488521ec51ae62a941af0f4654b315c9252a7130755098a3152e2e4c552c65573f17e8f8ab2fe4a8089709740b14a58cc5d522e44993a45d4b19252071a9c653a31445d730f2a68b9534e8afcfc99945a5ab71723f5362c65029720e41d4a4a51b8785ca533f0814e8ea21e2fa050a29c94902af52c5c4996e528a52063e57d4e32a10ee10b3f47c9fa1e8fa0429e7ea58caad66fd))
(br 128
(k 8 12 0x10268d14c528afd0a95a88103ca05f625e1f4d62a644b98217e8d09721eb33c94225cc146bf53a116599029d15149d5e5fa1e1dcbfa5c356a1669d4348c8b513b19599134ba04988914ba358b351414d67a25cb74e8a0a329d0359e487995194ecd415efb3b847caf25d03458cd358a0d120673451f62a556a28af8d85ba04d1acc9446e1e51457a34c57d87755d359a19412f358f8a90865164a9c9459aa055efb0a91f6ada9a8157c6403495681accf51999959928659ac3dfaa5)
(k 9 16 0x835b862972a54a52ea7c641a3351532911952a6a2a6533f4bbec4b64a0be2c69ea5252438ae1b8ee274be750814b8ee918cabc25d221a2fb0ab588fb94c65253aafc948b1968b09a2752443466a94a5df64d4a18b55bac6324d5314a47e9a32d2862fc655e4d4368be2c275119b0cd52f3f10a216c24b64b310973a858a5458902b53d88d2871948d357f0d1a26691a4a98a9489dd846691ad19a825cafa1cd6324a462d642fcd43150252e6b2f1294094d2ce6aaf7d84eca416ccd0694ba767f3514e4888d4652b4d5f9250af47d568c89aa5c4ba9c564b094268cd52f1f050cd52e5f26a4d566a6abdf6810af7d868bec951a3359f90d4644366ad14ba3486a323ecbf2ac409564ea0c4950d5f85b29cbf7d9b67e0755bc64fb59ac42e4a1898af15f2547d5625c28a974097c4f52a2058a20542af7d84097d1f13a5594153502af8ca95fb3918a66860d3c58ab25cd0c94a8719094a05351614a67a8ca955e27b3b53892a32a54d4409525c8a52569f294bbedfa14e953143dad4bf0bfa3854ad6b2152468b55bcc667290fb04ba44c1328a7314cd5087b5acf450afc1c52e66b453259c4b9425a895336d3430b5a1d653b4083894268d643463629d192fcd1a1cc51b350d1989822628d5b9193454e4ecb095d848fb50eb33f106465352f8fb2352a1ed6b315fac61b0f)))))))))))
(br 97
(br 134
(br 125
(br 136
(br 107
(k 9 15 0x13160a7c33e5a0cf306a2953167298d3c2d59e3d8bf519254c6161332d4960e4d418cbfa69826787b62ce637470a3b79315fa9e0f69506754af4b567846c14b52a2950cfa2c9427d6a27d2e27d461c5532d83cec1826fa78518bd315a29717a429468911268936c14f89b1944b93e54ad427d0a548852652ebd67cdc24b034c925609194285aa5c1c57a9f10e38aa481d1c25c93530d39b84292e4d932b53164b6b2982a54e8d14e2648754b14234c54b93626552b5092aa606bd338fd3145b34c255254656223262a5c9b5ac0cf612f3534c92b1492c0c49627470345fa9aa651a5a87f0ca5f4a8accb52562ced4616a4957aa904f9c4b95a8b95ec6494a4a214b52a6a6d30a9aca76908a928a9751d3b92b160f3f0ca5c93210a53a6426d4e5c9b4c127e2e60e2e5830546851582730fa83935515329720e19532a927e26c9941e8a855e85ea5cc110a4bcd44c85ed550a27d830b1363285c94e97248befd19e448da0ca378ba7128e0e33c9ca7f314caa52a12a4c89954a1c54a8c428fa306025555d4aa6caca8a485453187d1eea64667e9712d56531514922a4be929dc3890a3e895214839c47d5e87d69a7d6a0eea327c5eadaa787b9da421a33b9c945b4a5ca3a9e9da4217c994ecb99c8b528e8b0703894f61a293d16a32d8421efa85accfd8b2f)
(br 100
(k 8 14 0x1541b67e839943e93125e9fd84ca27e7b30632146d346481cd5121533b83a74368f66086da1839d0d124bc2fcfe324ee0e950da6084a952651dc488ee6d9893125ed327f3544a0ed506ad0cca1332f3ba323f41b4ef35032a74953dc667e2a51983b3442d32265521528727c8c87ba79fc2a67a4fe320f67fa797d2a0650e2a7978653fa441fcf69566acc4487b41d1a2659a6a87f2640e73544a8c559224fd3b518fe4fd07549ed2abf0a69ed2a535122960f6a99fcd44e95228d2a89a7739348a6c86da4bd4d1123d9673515257966224b389ce420f3997ced224bc5fa544a93e892ce8ac5)
(br 128
(k 8 12 0x2fc629376f0d32cca7448cf4d86334453d2e98a8e5b3715e2bcbf17f535dd2e5985a92a7b16a99678cf2a628e8ebf98c4ca188d29ca917ed39885493b53d2e91062a34b54bd1450d4f8296d58d1b39068abcbf3dd2e6b1716654582334a9678b314f5499acf9686533446c14ada9aa1a5433d7246936d5166c59c8236867ea543f52a5c86d46b54b598c6ca9a860da4c98c564cafd988aaa6c52ccafd6081b52efd22425d9e2548d608a596d9cb54da9b5c93526abd09a97d2e60a34cd689052f482b3426e8a951459aad5664b468ce42059aa2da4a2acd8b2f)
(br 79
(k 9 14 0x344b90d154a14a1a7e2349b9b8719289b166712aa82a243892f2fb450abd1128397e1fc97224cf27ea8a5b075cb5442d665cad44d83ba64b924a38a452e12548a656613f96a4490a5a8d838bd34d124bc83a3469ad50ac527e234d39b93f4de1626b638b833d0a4b53246db496af68e41442af4319fa62a5c62b4c5ae0e8d9793f4b4aa89733e6a52e5b0b19e2e4d14ba433708933e6b171225e846ce5831bb391b4fcada37351434bcb485cdea216651d7f0b34c2fe164da544e8bac52d442d2faa8bf26cc5a3af64b4505cc5daa2148c91a9507d4b48ba3572d528e69ad4920a746a144ca5a8c91a9528669ad49f8b9a1a8ed52f896a5415251a5a5ad52d64b31036b5536106972258a15285315a226c4db044a92f6aa254e214d52734318a5f99c2fd2e34d12a39a88927292a5b07105316da25d7ad124a4aafc305365f84d4fe6316c67448c510a4e98e8d83a9d333b)
(k 9 16 0x3366a42aa42a49d89afc41465042a64ca5f4e84150a9d66acc5487ea15325bc3f53a0aa40ccb3b54cfcde08d19446a24da224654ccfe2e234a2a769d152d50d554932cd97a9c8282ec65052623689d26ca783a350a1366d6aae48987b25d562ac652fc69a1c975489fa1c975c89d21417d1342a65662fc54d3b37a2f3f13246aa6adcbd4ec50f63353b4ba0e3348d9aaa916a8ca5a97166c70ca2e60e2a4f73f2f883aa4de18259d44cd50d1b4fcfe10766acca1a0eb967810ab168885354971aa4091ac141d7242c7f59d3c6296610ab118a6aaa5a65448cb3483ceca1c5d4f3f11a9a9073060a275660ca9d6892a14d8b9ed8aaf08505568cd5054e9aa4650720f6d1ed2acf9c841d6209e63b05722367f59d3c0feb969883ced4f3f1a25989d2768d3d88d60abc0f642ac53a0f69d5988513a1a52a26dab6d136d35cb3eaa8320e6686a99c711b492c1d72628a787183ae46690a4a98a32a0eb34388745c9dc1c3393b83d554e1b507314334cab30d536a0eaaa4a17b5513942a0ecd5989dce58a970d556e7626d192b6466a7076689fcec9dc1eaaa79786d06d4da333f0da1c48d2a46d26d2e63d3c4e52d949395165e415199fc1c4b836cfc58e7f070f66a8e2975489f8ee9751b141fa6d1368cb14ce518b5c660e12ec541c9da0f5597a9cde1826ac5c9910a3052a26c896aae44bd4e4fc6a9329754b1445d064e92a1ec82906856698ab33f89d1822a60e4ba5432acc225461073b495133db155e18a44c5d072620f7179f8c559c4cb919a1bc51a5d070b67b9da548d8f64ed2e12a4ee4a579f83dc4d3f5984acee0f551294ba6259883a1483b557250c4ba8c899ed070a31ed0796cec2ccf6cd4a93f41c2f60f2d92d1d7e91)))))
(br 106
(br 95
(k 8 13 0x4fc4e52280cec24450b3e731b2b214d37a55224fc24c6f48d367280895405932709b2ac2547751a242e522970c9a4c1e4e19f3912e83a464a09728c77a39d4378ee91146c998c2c10a770ea9727d421463dcfd22808a344e620e6a104ba86629f0b53d94d51c0436850bf52e2ac4aa84f6919a9012d448a9c9fa7ca68919fa8d0209151a24488fe235473164c5c2550f1722e56a9f9883bd1c3f4d33d8754bc3c26acf41d0a3f53534d2e9f508258deb9156255427b1425c8b92594d42d269714253842a069b2c681a353f07488a3262a10da4aa459329)
(br 83
(k 9 13 0x13b11227e0f1b0afcfc6f9c8af9be020fe37ce592132324da890de64b0460c1d3f27049d826faf81b52250983399f9610670ce7736cc4b5b053e0f6658785494248cfc27e87aa4ca1b4ef310ca2bf273bb059215148a4e9f9bc12371286b24fc4a98327b5a7cacad65ae7e57e770f11a5493b488a9276914a90f4fc37c9d82c983ca42864e03fd85233f3284fc9cee1fc9f43d1243c4f9399f9dc879391533110236a467e6527e4c53e4ec1a6873187a266a0fe4fc6d328ef310fa1fcca14727287313bb04123393366a15f9c99a7f93850e1e73336628964c5c6092e508549226d305920992467e6d084a061e808c5252a922e9d8c68148a5c6493940b04ca2a454b2487a029c99299033a86724c61e49e02970c9989391c44a932c993b067a4fcc113f4886d1466260ce498828a05829f0da3f4634b86f60c05364d498aa453676810a2334da06f36c9c1bcdb59aaa440fe36c9ee20a12dc9c9dab298b4e729f2c2ac896d861211a9f063acaa6630f0613f8e6669592b34ba1a6a565615564f01073336622635d13e3b9549c9b4cd93b25121033b0decd0b6284e69f091286b23049124a8184a630f12a488914c552086772b66f16c124a14ed3e7393b260f2f)
(k 9 15 0x40ad446c9e2b30f6989fb4d92a908baa61e43c549740eaa994b267e7b0ee12f69ce4174de91069d665f0f54a24409292534704acfe52c912f256530f54c1c20e6a3789fa52876493f1571744a0e156c90a3949bd82c70fd8b82a483a55226f9485ad2b2909504a9bd22a994d1c2441bd22650de41a5451c6f4aa067554ce67e4a42a652910288ba910be4d9d553394065e0de40a0e4d62e20d0794aa61e972368ba5e46c64c5c3249e4e5a72f548acaa4d34496d18c45cbaa94b92734c978a39925594db41ae4e9113264a2e94cc5821532924a93ab24be624f1593260a9183a7c8199a253471519ac3c419313ba6a4d87785ce50a2028126a07742cd5a69f5a82065f439313ace49aa524bc428e32909f1bac897b4d1b98a7c378f64bebe1272983c3d52cf12280820a6f48a2424a9124f013b912974f9511ec3fa2443c9f3889980a5d56285473244b9473267e91192105379933f0ea828ca974881553f27eb28912240ab29750ce427cba273273789a9033f8bd4552c5048aa6624c4c13f898aa43389320da6a1678b58428df3982c9c50cbc9692d296428919fce5031706d879060de6d4897b294b88ba62a928c4052ebd1591530f4b8fe1532f414de9106f28a2e828a8cb57a9f448cf19e9f94ca30c113e25d3f37a467246d2780c1451d2e25c9c9233f37848cfcfe6783f9222458343182674fca430437a5d225b4d3246720974098c9cc0e02224cf0fe5a9233110219d22c14fcbd362a49b1295482a2509be52a9878544df290533790759285228712f29a82a5e2849b949bd2209154ca61e970919389184ab249e6227e91829270489c4b639a4c5c49694246cbcdf591225095d40d1a40ce2549374794a7e0eb9)))
(br 130
(br 96
(k 8 11 0x2cc93a9cb925e3fa44978469fe4f01095519274654ed71365390a44883c2c94b4c8da5e4ecaacbe4f014a8948a7aa8a7256729115f53b5c26c8d8d8bd2365e2449d23453a564f01b59bc344a5ca64e2f45ca342e53a46a0c389664e91a91aa8b9142b31728d172959c92545d1b11a4dcbc4f89d236ab273460227c27d728d0e283894d2d214fd4597af45567228d07a8a4a1a73f908b994a55ae930225a73b033a253f275389f2cd6a4a53910706d49cbd439080ee6d49cbd4394db49792f93853ceca19c8770e68990850ce5278cd1420ea79c93950a452ac9)
(k 9 15 0x1aeaca9c5e9a29f06bac4d13dd3428450906a79c85d24d222f4d11a25d1a2934facc1a2bdac84fa84bf26c509ee7226daecf04ba44d724f019a82253e5357f2713f4331a522765364ebfb5814e545236b0f75f938499ee773913b4983eac45fa46d6d79f94f2bc4aafcd1053afc539fed627cc668a249ca02122c564ace362cc4b8ce4fa84335424fa9c6289b1954e91142a68b0d2c2766b455986568c0429cca405565a87d2249f1dcd14bb5c29ca14867e514cd449014847d5149159b265e991365f85fc5d2f3b98e688bf0916285fa45433924a3465ed718a4a895091629de5ec99f880a6446d6468a02691012466a2fd031ded6688a8a42509233925ed79f974688d79fa4c2458a3153e404914ab251218a7718c2553b48a7c29d522458a4acfcb1a864d67f170772253e49d7e0e29f0de912d6d79fc943495b1226bdacba284d72e4d14985cd24c537cbd2ea3049d7e915984cce45fa454e26462a455e18e8d2153e21cd704ba8491122908915990c4fc6350a14c79c8c72153e28daf592e95949d250a93889542ab3290a28e2a7565235512a428b91525c64ebd2e2c5aca7c669210eaa12c52a0834894e578f6a1142cd0e23393e1463dcfd2548b16b33909f5c8952747127618e728558b5cde1c42a3275151ad1152689622f45eb453e17a7125e8ca152548d545889f50972236b34e8539a72115251a84b14ace45e89f345724ec274a31c48569cfd62d749850ac24c8e2284959cca42a4c50b329d9a4a98b5f9cc6c9ea9a26471948b08bf254a737a446692aad84ea9ec219a7120ca7254dea112ab19cc9c4e92f4fd394a89d284892554615243152c74cc859307))
(br 133
(k 9 16 0x2d49aa84bd032a5d7e91066a866a94ce44f94d14319e27315fd1c25d3e0bd3e8ca975f99ed716a62893a9735509a2314a11fc62a4493a629f3468e252652849ab44950914bb167210e4b98c589565a9dc688772252e39a7dae22439acd932f0b19c93e255922724e5a648cd413ec59cb2512314bf4e44f98ad318a9113e2457ebd4ba8c1a28d93832accd1284344ca4c4cd50a642457e2c731508cf68a366a09f310509c4954949e25da73919e24a96a5d3133e868303ba157e55566915886ba04314953b93655566910979685fa8f3592d457a2fc13598a84ee17b634d846cc49292a912857e9f0954b99e53d673912a53d2f4b99ed794833afc48897a458ab364bf428e4f5a89d28c90c945c906489ae85242468858ca54b524a4959b595885c53e27dae1365fb5d0327464498b8a4e4e1272f6bc857a08524d2b39042accbfaaa444e92a284b9214952451a2144a96b272450212a7128c852f526aca7c2d4994f85a9329f978499c4999db5e520af3ace43a92a5a8b325437b1672254b598c9c3a96a1c4994aca46292a314b2a55332164c1c9291a4a8d75a84ab5d622542052a91083a551a2d49540a7c2c52a5ab5e521a29f0cf0c72f4b9260e239a4d3ed75e84693ea12cc59ad4378fe123074fa5592c1)
(k 9 15 0xb51ae9516a1530f3289fc3d7e2f454ad5ae50c9451e4a4957a1629d2a44f9ae71152994a95d0e3032a42a4e235cf681132935a84692a8310e498bd4d9670f1425a91a5ea7d0b070bd9285497a58c3c1033f32accb94284fd3b51e630f0a938b5d2afd0bd6884a8e4d30954da05722f45c87d58a544652eb56bb045397e689fa4a8552158a314d1468bf3156a17e508b912ea17e8a12d49512a8d609474712a5a8d12d49512aa3142fd3a8953445092afd12ac146a4c215fa1429d92827d2ea33052a13e5cb056a819485ad342569a232c13f61e9310a5ad645097e465821d49111a50d0c2157e5092a7b7e8d18d8b93454747588acc9440ca4a8a524a52646c42bf4a1c96b30f05faa4c59289712ec512225562bf345fa13eb360d1c9e94d18b5997959025e96772fc65acbf64b015e8b50cf4c57e8d19e5883b93ecf40a8433d1a27c8350b445992a5f8b312a4eafcca3144f9594c61e80afd6a2d4c53354243d39296284b531c0480b465e43c44942539662cd3e6313e27cbe38906d18da644f88d808bf050c957e9117e6885fa867f39273013d85ac049f0d329d3a5aa043453f9ca3512142245015fc9462ce52ea310f4051a234ee5449120248a5cca12e9111b015f84acb42652265598bd4b42453a5e99441a35a2244a8b346d08166a5c42827d0a81a29222059ab350bf66a0cd9a92a13a66cd512a70a95aaccc52622253131c6c5396a46d394a8a727ec50e6314bf29e4f1b26a4a89fa458b3944a8c28491628aca5e914d40cf2f48b1566fd14d5391a5a83facc24e7f448ee51632a74ab059317)))))
(br 95
(br 106
(br 80
(k 9 16 0x7c99e1cca1936634ba040b690993133d8989137ca8e163e4cf8d9dc4d835d0c4d8d7079d8738da7c1ee262273125e964151709f42b3e3619e4ba047c99e2452e778581ce767c99e276c94ba043e6963e4cf8da16770f91a6cf0b616cc939c1e7641c3f49b48be4cf8da7f0e5322e9b87b22c9b998a1a049ca6ea19de1644cb0889a8e7212ec9246870b22f1b266a58b750e763f6369f10a4ed0b338b0ced4b3d8771ee868b988546771d0324e7299da369f2169da2e0e42d171dc26e768d9a69f0d39da168b678859dc18e627b12e28caa8905d98a2c46e6e538a59de26917cdc48993144d1622698a147327c62a168b44846c678593e852168b67864a24324ca226c92aa2c917caac93a4a8586728d518e892c2d1d26f291368594b22c9b42e3a24cc92de533f4b845a3411d33a2eab0b27645b4d9e1365ba7cc92369f8c99dc760f0319234d221473b1930b46c7fa6a949ee6222c27e7b8b83dcd4c994d2c3da633b0a33ac2d2e22d054ec45c2e0e1a685a5c4ed1b80a2d9e1d427cee611461ed2e39859325173109728e16699fa7d2c61dc6f8587b69a45f295)
(br 72
(k 9 13 0x14e5c993432dca590f94a3652d2d85bf4539164d9571309b4ed4e5590319a26e06ab3392940d6f3f12a6491b7e8579dc9518ac9898c519255a569a064b152aa3088a6d2aab9f9ec334a26488b254c92ae261ff6b55422c36a5503b5c144dc956289f5bb269a42c7f0f651a5420a9b5b8c94154703146ab9fa2450cb71ee96314b712a7b9d894ccc4a66767088a56761463da56673f075205461b56f034d83b8750ea774aa8c40ade16970fe22ca72acca22525156aac4c49e7649c9b8da2701059aa8412bc2ed265a82a557a26c13e9b9d84fa6e36a7085cb52a2366f444caab13645d058d88385add9a1171326a9da9c45aac44d5e539f44f94e55a24518fe9564be4578a9c6d3b5389da9c5c9d453a65021bc752bd7a45866a2282a6c398d64dc358e6a72e6e33b2aa7ec6d3e28f1b13b88b14d342c42cdea395588a6d2a1559d8d69f1119b92944495aaa6e0707)
(br 64
(k 8 14 0x18dfe8eccc202a367c4c96a423fd1d0cf519a6663e6264cd3f81a2c4f8cf0ea9719f111553dc766633c51be6263fd1d81a6c8b84fc5c4dadd1214d7f8c98bd0c2d50692972b74b91d45c8bcfc8f9018b8a74063b4d3d889ad5f34b1726296a648d3202879ee2e25c672dc8199226d2ea3062a9cb58e9924a9ee7e13eb51015aa2ea3679273145cd444fa3b118389912e579469524e6990f404feb57ccec45d4e1331d3d8c526e0e28c9f26d9e19a9513eb5265f31b15933451ae425d5e2f5464a8a35cce4ea2bc4bad5061468924a2d6929b9729715f078e87ca8d930b)
(k 9 16 0x4a8af0c6a31473b8a34a93f2d4c8879a49927d6a4a4fd0ab1ee9713041aad1a4a9171270b216ff4c83acb573390499fcd35a8ab458ff116af2ad2b0f07fd0e96234c534e768da7cc20ee4fa241dd564f8a37fa643a89f3e8ab27cb73fd1ab91362649726e3a25e1e2e47d4fad4a22ac32a264fa641fd469513e14e6d4c945933118a28e878899069327cc27d5a8611464d93e5920ebd1fec51fe53b251a28c9f27685a5c5a830a5ccf82a1425c6d87a35722167fa34499ff05324a38a7649fec54c84d94341c7b46d1c424b9968612e51b6b25a2e6ab0b17220eb949c143d933172cfb58a385bfc1fd4e4fd3151b252b2102ae62c54684dcc682a8cbd4487d20a852357222444ad45592e10a46a6cab45ae4428615787321467985569541828a5c8518a33c771364b98d6a29cab2d57a898e8c50c598a341a7375a9f43ea6266a5425c8b3e89741d1ab91fe698975c86140c972157a894f8157539ba8c9f12e8388b27e628d0fe22d561274ee7e7c9a53151a55931104d9a44dae52e13e34b148db249d92e36ae6622d49da36b9678f90ff312622367ecc59a6104d9ed2e0f68b5591b578f92350518ac9519a48d9464b91b67ae52a43d0552c972767e89516a30a2c4592a6d89cc4cf0938d85ad2e26f94c8458cd4d8d2136a34a957330fe26ca727ed6116ab2d4f64dcc95196f3b04d96f553263b030fe14e7f2d4a32d8671a6a39b993130a73f8b54696e335034dc6d1301))))
(br 91
(br 133
(k 9 17 0x274992c446a842853a25cfa274fe4450ab3046a1672d11124683a9453a28c8d11a4cc44d12850a9f02a9650212ea13a88b32935415125a98a4289fce4fd18a44d344488b32c1d1a3244bb1441e3a25d922148d4fa844b916b1127429165347caaafd214ce1669d3fa449a192475313a83ac84b1259469d10a40b1425c7f54862c74c9408812853e8d2fd244c4ea1f26528522122991d65a4d462be43e8819d5420eb4b32ca453d23059c8489024486d2256a252b34c4ca4a5434b2769990750963058e91d27c20ab34e99a9113a2d6d2a6a0e75aac9418b3f96929aa9310cab1131459359f866ca567393a8224f92ccfe45d2c2244e9966a5658b2d032ca5669f9f355489174c4b4a233f111a5ace3a18a12cea9728c335123e8ca8b64c4c588b1aa8b1131328d12460aa9469051d47fa64196524c88b2cc99cfe0a916689f06545a644c8ff40a5c59836a052e916292113e5488b27c654cc447c92e4755536ac41b53e4c8ff4ba056a8308e93f254e8a1465554283f9b445c1cea27c1be0e34491a68919ca360ab9)
(br 141
(k 7 12 0x2445a9ec3aa27312be2aa509d499a7acc2db53878a2aa33baac1c6296a14f4b554c52d512144991a289a5b3b9889d3149959c44488b5269a23d95f3466218ac957c41925238be274fe315934f59c5c5389f174c54890168880b44f6464488a124a91afa7c9da2ca2a76d1838a7dac93d7d67050a11969696a6a52e4a50c80c9e0a515172643464f05668a30fe40a743fa64a16284fc9c4cb34a6aa56af9)
(k 9 16 0x8e8d12ce0b331925984498d297cc4c274a98790120264c450529a5557280bfe661924c5faff2aa7ea4af92ab11898f921f051258e844d35ff330415134d41c8eace660994152258c767f030b38e9354a52513a64ce5f313b5a2c8094531669a3a325342d69b6b8e9114c4274b5aad35fe444d123b3f41c344459a291b889134501a2d3492a02b38291d2ab110cd4ca52aabe6264fc8ea0b5f81a6c64892cd45b274c99f865204429133aa4b292c4c95996d2e4a7272d3a692927262b249a8b51fa9d9499331172244d1468a72e502112a718a5aa0d3264d35fe0ca9114e5c832a2e269d27e264759889159b146289950889d7d174089912981a767e0ca912c481a856698c942cc46992c5488c52d502494b558d363a16a8319313494649034c9393262f3f16a1fc89a253a4289d3265216a628ca83116894950306919517134ccc412e3da0d0a1724764a9717253a4a894e8429129f24468a34c940d8a102835ad3489832a459a4948e9953a0658ba443589120cca9962ace222d4488a1116996288ec456a4a4631118e922195928b4ec4df34b13a64a0640d8a192c58b8a72e5038289cc145089d58c764a2d48d2cf2d13a62a0b392bb1d16a4753b55326222c462b244689f62a4b1d0c5329353151a27d6a226c5648688d2c52d65b119888d2d4c909162840a0d6b0f101aa9923258a2041ecb2b15ac743599214e8d3258a20d6a47d272d6ab1107db69a6488d1448538fea9202d13d8510fab1244d136c169a0c53991622d53b8c3c42a4a4949166d54488694f9922d6ab11094c3da23442d8e6914f9164e51da2c160f3b)))
(br 81
(br 133
(k 9 15 0x1050c64093745a741a51246b144e91a4086897c40c94fabd0974c66a12a814c47e84a9964aa17c9073e57a095699fe41d7b211f3310b94a83ea5c3eb3d7a8119e94a0a3145547a34c86957ca8672750629dd325c8b52355241e4216a99236224a53f2e48298b3744c67c6c3ac944691707509074090713f5366eaac4426d134ba057b1d12a7e8b98388512a989a3391123e9394a87742c466e0fa5f0813ec94b91558891130902950851f57b070bd3b888bfcd32f4fa2d7111a7314acdca60d144512c50c59bbfc584fabd358c520a85093444fa0fa42c468abd1192df294b9f24a662ffa1a7c18aa89a33750c5c92b3f8284fc8cd358a698882547d1d57a6296c5e9026705caf4c5a1a26774b840934414deb92543e86f4a84d494d69f1724a8de54a2e0e1353b8a12a4de957ca4441c32942f92c2445399aa253a19450be48d032ce511b69119ba26890d61dc9a89a458a4fc44d719c8a7cde23310a1204919c95588be448c1d2ac9)
(br 141
(k 8 12 0x3152253c444dc746ba02474c9404d1538552a4c526d23050bd2d42ba56aa13654d563a8b848b148b20248a5444501a7a86a93460a7b18a5a88b27cbe3da5a1eea657d138ea2f310c94a95254c9cd7d162be914f85ea7da226cbd31446885549034dd563b0704593e54ad422dae4fa5622226a98e84d91aa127c80933889429520225485446aaa93460a13e80c141f53e25603112031d5eb3c4a9fa193354c58a12afd12ac539820592952745ea6c1860a6483b9163d97542c59c89111232a0a9d136b5099809923f49b48a5427d3a5a90127cc925a82992914a94c3d9028b895314eea1938650a19b992c52aa2a33789ad450913556021d45d1bd2244d5564a5552f9)
(k 9 15 0x8e9054449ca2280a331d8f87f9d4a6a7e9112ac9a1ccc88a3a255924a51167892854a55fa9cd55f313105254c518a3d8ff67ce45c4ea4f91d19f116ba14aaa026b9920993252a67bfd1db5aa66615388cc4554264752f58b379c8256733712ac954be6262be7fccc64a2282cfc92a66cf81a2c7f83790292c7433d31459557ebfc22dfe534cf4049f862cde9b1d12a4b89567b5ed622c630812f52e54cb4246522559e17d7b19a3c4666404223016784de728b7cdae2647435e6e9cbfe069b17a629315352a234bd3150118b253591d41482c9411b734a81ddff374958b11448956793f49492c14ff26e9fc444953a3fd114ab3e064fc8ea4a22c95316228912acf0316d7399b864bf6be192fd4e6a6f989aac4c63a226d3252950fa4aaf59e08fa858a47d2ac94b41931f4ad55f220290d3c50cfca19738bbe60a102d727d170cf80a6222c3da05431d075245424869b051224084ac04d117a1bd2a9116a81298918489b34cb50eac518aab127314a934cea48a5542f9928a90ca8d0919291f15325aa83a92240a6e5a254c564be4a289324493aa281aa8c564c7448a726b88d498a13442e525aca44de1229564c160e1ae64d345ac845a99220e8dacd14468d727d6b510c50f6956b89fb159213e6497c25602489927b33cde12a910c7010549a56a4a8d12551ad74d9675845a93a35d2acf3e66b2d20e2059e1f28399e551224fa1433a02655e9271f30111a33cd3202899123e9ed02d727d6a4fc13e615e8a934b3c17b514e63ef90812347b6b92264c1d2b5514e6992226d2e23e6322d173d955324d79f89127c4ab245c92ad783c16233b)))
(br 76
(br 141
(k 9 13 0x1173e4bec7448891475666791722e8eacea243df33526e2a6b319e9b808b36bc44254b33db2420e7cb144aaa51657d4e4450510b4993f0704fcde22cf13e6287b1dd523fbe4a64145463b0733c48be4839f243d9e8b1078ea22144a12d5f29f4d87b18a770c94595222c809dc649ed8a3f59dac62822d8b530ee2ac654596664d7e62679590c5b788b44d4c2555251d8ab32026b8779bb3e2228e224654ea2cb8942b31063385ead4a1195162a4ef3712a5a850ce531628652d4a19ac3df3132a214235ccb35988598b333d0a66d45018b9250b12868f2d4c4988ca50cd5f218a4ac9c6292aa9202599f298d2e22fd065aca9a2cc67cb498cde6a163595349294e2cd07358b834a7d0109d13a3f916c5b491a5653133ccb370cf9a8b362cb6221940cb4ba28659aa74419163fb14cd7c94d5141ec835490a6695c96ab2a8a6aa29960ad1)
(br 131
(k 8 12 0x54a2c4de4a9b1374594735ca3cdd3711192459370540c548954d92549c62c3c205372d7c866a6ca8ad453b144f881318a1ae88ba2cdc98b263a0d7229927b0ce48a6c2f441ad5365b24a4aa2ca2aa337889513441224f4da4cc912a6488b6bc460b3b12a3154913b6b85892c3ec468f251361d465588b15aa0c499061d488b5c889951695968509a225d649c9278e9ae932924192ac98284b8d6418a3a229b33acc4752e214b141992631365b42547285244861229b142852da7c0cb314a911a29118ea2e6f0b)
(br 126
(k 8 13 0x9149992192b3359164d4933dc5c6792998bfc22c27c91428fab34c4809927ba5c440d1aca6b4b9ca0222cab648cf14b9acc5fe27ea9aac195664ba2c25ed67b28e48931808771f47b64d2e221a2508cb3516655841b14a2274a9244ca50d2df313129508f924ab30a2a6af95264e065489434925652344a1928771fc28a0c50a7e62530ca4694226af925c32acd06235224c498a347fa853e0ea45a859343a584bccc1171359d2c1b4f924a97a386d152488fef90fa3bacc62a5e96530c5a4a669f88b2368e671f24c52e3149a8b341a5672223313fd3e64d0e5b0b)
(k 9 15 0x81c14f90c51ee3a5450182905818669ee26ab21e4055144d038e9f2254a8891a6aac8e91d245570382dac20c9143d013d9272a454501b594c4fcb316a62cc6267b8e93524e3b8f7472631d0f6d77cd2c5360a524a110250a0b610c618c9fb5c044ea72d17c8404d17ccb59f3b12a8e868cdd3e26eb3488976b94f1f3471515656250a6251da33728e4993e24cda24c77599350fe48d1df34b29e3e68e2c491284b30d16b93e48be6961dca13466f6b2989dd64a7cd499a763e68f2d1623e5422cda22c458975474d66337338bd0ca82a4496d1c2cccf948b1314952f5f22866a2460b39a1c2c6b84f92f0b3e94b0654bcdc42aac489928b3b93313359c14599f34b0fa4490a28ac545cdcd611d9f87f3143baae274b09d1fda29f87713e5b19e7f9b84889d244b54fbe43bace970b12d12a7d1fdf227d9e0c63e8fe3bbe4cf898929674b819254fc48992255254fd2c3b8975985b4fcde176b298f933c8916a25d8b3328e4fd060c62f5a34792c2c5889d9174f9a99a5a8892cd8b130ab99a77051625596b4d8ff26b6b2ac9b898ab819313e676154651353b906c5112b526259a14428ca5aca44f8654b8b544a36173733853966c509b62cdc59c144d91699a422166698ad196846c2c62cb49a8b342c59c5d8b4b41672832167c8c559a444e5714d8a891a5adc52d416764d48d2d44da6ab2898b1495b8cb61616a6289722d120d64b916c5215a371a5a7c4a8a9628ca3152e44845b1566c9a18c90c9bdad690c4c628b54192244e02254ab24eb56b89564cec255928086b88d80d3677050a92148d12e27ad6262144bb1672488b398d3b0c52d8c521567138e89292abd1f2a6966c50a2be53189ad602152950a922e262449ac564d2cf711))))
(br 66
(br 131
(k 8 14 0x1474266681a2c9b15246cec4667e4d86317a194a12e5029b162a8a62a913732a34c59d89b23551102c50814d9524698b3709193a42a8d56371d02f6333313f434595528e28f292f6333340d365444da4e3d85ea6ca94ad567711054c45364582cc9b48dae6615468a34a908d2a522255426897446a4c4f922256726bc46760a93d9176b2a2acb445393e29c9f284d1468489064ad54d1549bc4a8c25892227da2938dc144767e5645c672bd273292b2a38bd4fc4459559574a627d1b4e55db8911a2c766e12a489166f24d59102245269c8b88d69393a4a4949590af4ac99a488814aca448a8f1d0655a85f4957a244654ac46aa22c6f24c46972bd2c729081244a14697228b6b9ba8f1d2864767e2da632f68e545659bc463222c50a5c509a29f05cac52a2a49d285162353e6f12a5e9722e4c2488d72456268a4e0b0b)
(br 141
(k 8 14 0x9ba2ebd122909431d0c55584fcdd7b112965aa325c521aa9a213a35d2a48ac43baf56611b0f8b8b5243558e83d8b5254a72e527212440fe9537926b13460a2ac9113ea709f35cb59ba3229c95aaaf41a2a941955244aab5d2a539eca794347c82d3d062872753cd74a8911224f8cebd9bace234d048a4c7ed64345af35588565a28d8b8a13148d2a2a98a12c48dafc4e3a0c5235a35953c6291a8e8689fa512ad3f4b14f9c9531734f6b95353d571988cc44593e22dae27e2214521444b11164fa863a0ee45d64bd1519bcd4449722354222d631d0b18e8599169526dae4fc46aa24c7b1fa8b11a55513549371d8785492721033a2c9f2e8dea11ae9aac426daf111ae4fb460acf)
(k 9 16 0x1630f058a6b438795616658a4c50cd446859a457a51c934d5627ba5c5c488bd6892910f44d1655ac6622a4ab156b167bfc58942166bd2c498962a11722e52e17d4398a369633c2cd6327aac2c5594e489ae4f92e2ac9f6791f10b4f923375985e8bd898d655d2c2a5064f94b0828ed556613f3767c2c8e8816289135d364dc5c8d727e6f4d8584fa3aaaa329bc2d660aca8b0b9ba7d9f6b29859b14b11748d41446a334705a9a418e16b14b834c2d6616a692c59f5509b14e5898a5b4b8a3a6d0b59a445dd6698a7620c89458631a5364944696b375547fa631985a7e86216bd2ac6289b468975ad342d48d4d82a49f2fa34b585a7655cc42ad8a2f42a47ea3aacca2f49f5aacc4fd378184fca459af4585515ea6cab998a1a7e830b5ce69aa8cde171913f81a6635e77050d249c81a173f5e93b17b0b4b93f4dc2c557130631453a5592517d7b0b5991308ba1c2d3b67d54ce14e5589559ccc29e669d8ab6bc14254834fc41c9e7623abd2ac58952cf12a5a91d5eace275509fa9d7a5484aaac89acd22162952ac18d6a55cc45a962549574d12a27956b341d2cf711)))
(k 9 18 0x26c4c455b3dfe2747d12e8d88ccc4d66233cab888ab7cc4c67898aa4a121e2c4a196a7487aaa49cbd96a45f31b05164e94b26be51c5253a5154752523272862f64a2458b390bd4896250a5c584c9a1a8e1d4c5a4aa65a4d4588ea5e8d12851b2d11a28692235072717b25aac2c2a56a4cd3b4a9550b5878b128491aacee3a12b2912a24abd33493ad5362555262c6c968bd334b54d8b50de2e992955498b3b7c8a91260ba92a46d664ccc4e6be095a2c9c344baac89125592a91595491a4ace6a71b0d1548955086b9229b12a48b149ca344892aa93789b142589a28d498c5255933b82883244d713b2775541a02a9057a4c1963a9b07f26cd332a5d0211d3fa9d1244c1fc978ea9d01469525551309b22c9522bd0c9549251670548b344fcb34d88ea9d2e4055223aa944849101326969da5c89abc45aad1a192a914b26acd22c52761a67d226262c43152e81224225528d4182064a89a5dae1264b98a810b34d9528980ad458aaa2c55214b9c93baaac52e0c5458fe5a9531b1525a854d9e5a82cec2056a224692a4b396c4c2056a54d56021565a963551664596b1b18a554975882dc9c328d2975acedae0b65988b2d0549634d9dc1454d552225c7f156910fe12e4598d621fd6653d3318d2929e99c1482aab3b5488c98a8b2444899aa955dad929588832864a2c9b3a8c962aa43a9922cc2ce4af9203115e8c94458a9107cb1592a1058d1450cd62e284b17f94d888a6c45928d0915e94d4d5622c5fe41c3fd62d39488792daaac48fa3654d5696a442e8ea17522a17c854c04d7244489522a6375588a55fa7b))))))
(br 107
(br 141
(k 9 14 0x41d0a27d828d099448992f45ea7d662648567aac4658241ccf136c15893752d322a24cacd0726ecf0fec15ead47e9072cd3260b24314bd4f99e1523066a9d3144d4c59899e2a60e60a361e26c9f20260c9c90a628524298aa4989134c82f4de9b27d834b29618a9926d0a2642768b4288326d335154c3d6a182a713553a249899449cf632ad43d91283b15931d18229d8a21454b15060de2f53e892cc22d52cf0895e94f4a98a22d9f2d17a4298b195582a67a13460d569e40439a4f2d44a544a9225488955b15921947b19e0de2559e7b939532d1065cc644c44cacccf304ca2cccf0fec15ecdd6b1113a4a98e688d143c88a0cc91366f5889d254c5558519f48326c88a9e37a5e770fa955a84cad41dd01559ec55a444f92a68a9c214de979351bd11326aa14e45cdc539bc3b8deabb58a728da35b44897a54938b53188faaed668a645e92220d19589a2244d12e8acaac8388a15661745193ec908b4e9362f4854f9be0e16a4e9ec5a92aa312a468de16a5cd655685678b920c6497a910914d89f5ca344f90637837a1c64a7e161229513e539bcb6ad45a93a68a0e6a27d5113f1146dbc26d6a46441b253a1071146944254b513e51a36a22348313ec915356d3e27d3a6f93c058305)
(br 131
(k 9 13 0x87a6cb506f4d89b879531536b69992f912e2d552628974d8bd0b94399e5ead49b8c8315525aa2c8fa5e9b69c445ac4da34b5ad4c912e4981c67ea9458c11c536d38e84d92e6296b19136d388c0c5e8389bd2a1942c4e29513e37b162209f3152e27e4e54c456a2a4548a95aa2c3149554be45498a0e2a922c45a056b1d8789d24e445529524e54ad423a8754b15921a21ed2a278c69705a9c52e6f0e29f0959c893588832e5a2304b124ea212eb52c44b9464fc9e228d0970e2b527e2222238ad4bd89738ac44e57a4ab04de9b1724456a5181c622b94bb160b3b129445525c85562294a5562484b14449f5e84f97a4bd33115a82d6534f11a5ab3c2c4b5378b52f53f4710a10abd3152e1524b9c56b2f8c89b16349a7c2c4934a95b4fa726f12e2c459972974989d2d42552e49936b137cbc27d2618eb12b29cae4df3b828952a46292a5881c69e4f5aa5c4aacc25d2a26460d253b5aa7d9216a1dc95589534f13a548589bd263f425562634b8852d45ea22a945cbda70b)
(br 81
(k 9 16 0x12f88b4c889f2c90cf3fc62a321fe67cdd53115a9920b588a247fbe5a68b22209532a5d9e444314a23ab4c4bad5fe9b12f448b53149506292b694fc69d6e3e4fa262212a3258a651122244a9dda69f7c99e25489095315f26b0c92632d3e52a4456a224f9629ddfeab1394451a474ff0ff9bc456a1124a98b391164a98b1164857c9fad99f270afd6c5a98a4451b6b2d92f3f136446b660cde0b0303d9fe67c456a2231f18a7ebfd92077344fd7cd7cff69825ea7110c564be4254ee4ba723e5faff1293e496c452acf55c4c25446b162206562c447c84fb16232d5591d19e22c4b9ee5b115a84697493204256aa2565af90812a49f5a87ca14891132d13e8d62c45a60ca9d1a6939399a96a890659c82f9c47b0ca7f88a5438a72224b09132d889377cb15922226526cd113e344933265e47c5592740d8b5b0b969cfe22891928893d11155a253e315a29724af90896496a3451a1c44b9ec7f4ab060b3b)
(br 96
(k 9 15 0x1371d12af90ca4a832ac432af44bc7ba5a769d9a8650cabd1f2957e8650ff5e8bd97ccd369704aa6d628d12f08597af63a8884daf45893e4da360626ab10651f52ebd85c644440a36b4e92af95388c90e7d1f29b11349cff3d89b97a55620ee32a543d895b5a5e9b09bb589b97a7d7ad309d8ca224659aa9d3a4a488ced0b13ba7927539667b0b385cbd2ac90de4f87b8f9291ec4da4e5e11a6709f24d1a14e6b11b1fb5d2c9fa6c6785aea3358f88d25cd39f9ee0626c24d2a06f328e2bd25536b1026e22654291224c2a9ec4d9a72f4a823a36dacde64c9d3aa70d34a91ab99d82353e648d149cdc3f8de2334d51432567399bdac4d966671724b9364f96612a5cca4d149cbe17050c9829fe21c9f8584a8d335a16872323ba7c9d83b1f6169708142d0e4c846ae53e4ec938b99b9373ec2d2e4ec9bc2d3653b589d0bd2ce169706f9da162774f4fe220fa428ef337fa6cce47cff44c4a84acfda616d66232469f52e495370313a4a8654b85e9bc37c142f5a7114dcecf60b669d2c255a64b93f3b04498d2e0ce31a5d664fc2c4f90144469a1eff99880c1469c46761666717a7d85a6e5eb5)
(br 126
(k 8 14 0x88cbc599113fd52444ff4d99c27e7b88c4c2a4b92f4950655eb16227ccec254c58889d5997219d7b0b12f33e1644dfe1c4988e29d255f20ca8d25e3da544cb1622ab1369d8bd1172944dfe0959685e984cb3b266a5acc196c298aa44ed3626248a74bd3292a4c58aab7cc3c12ebd3142e4bd4b897acd568588c643fcc5558232ab42c45720775593626cb988a16975e93325b3b0e262aac3464a2565abd7cb4c1ed4e2a47d29d3a10b3ba5c20d029d1024c922a710b4b8677caa58ac9)
(k 9 15 0x23a4ed0b96a5c8590b968ca2a52d4a90b3e58aab1561ee0625e170526681a764c50129687a6e3a2b3038289f33e16b51353148d8787fcb55647422536ff5a88b1ad920818eaac8ead449c14939524fc9f27e8b62b267617ac525aab1212c52f05252908ff98ad43b9124a66222c98ad566c985cbc112976288b2a454b15921065318b3d067419166520617a9740c7e890ce9b5a93b15b32c2c5489d9172f55a54539564ec4fc2c398eeab4bb1467927978a99993b22c7faae263fccf4be16b596845a249726e4bc0e0a4bc3e53f3291342eaabd1364bd123e42273f7f99d2f32b143149b4ba345461613e42d2e3fb5865112bd13645bfcce97ad4558ab3288926c4d92e655e93d26cd14689f26d6a2244d8fa5c92f449f2bdaab4c26d0e25cb35e8894c497acd5626e064e5314cca6cdd2f85c6456e6e1a76b9f89727f270ab22d120c6299373f22d2f1f1279f99c2b66d9386d69cbe77054286496256c9b5a9bc5ab3c588c54644960b5b5a8b569cfc9fa4e5a91a12e55cfe5a69c4c4fd366489713f5ea6d6a12a970a7936974aac44fcadcbccf4a98aab24e0e26299497a6d2eb59688512a9731c4b848a6cd14686512e9b4aac422e3e34cc522cb0cfe5eab11f4bc38cfd362ad12b582cecf711))))))
(br 89
(br 100
(k 9 18 0x3e8caa920a911222451d09138c163625e1707111388ca11742d2e75588655090f10b389d44450e3f87f43cce6548bf40da7d195264b849d01444e30511182961aa91f45995521612e849c2694f2f2ed8446d2fada0ea7a4f392b7113e9432371f24e88d3c85c1ce30529289912389d44591f43e361fc838599522b70a952e5e22e7e2a48b8f94e464a963853e074b3f81c5225484f9c60b1b13f0b839351cd0b10b63a2c9890f53885cc58ea94c87f232a1a5e31c7f3dd6c4b93e053c4cda38cf48bd3e6a9391721e4fd0e323fd2c9aa4e1f213e1e8727d2229c49e7a83a329f399394c47cd15273fc6c20d3e1c44098d2e4a47cc9cff0b60a5422c7f4a8859c60e1ec40666a19c4a941c38a86939531115e135a5a4eaf32c6c1166557c2d32264578fe0cb432dd2c4c92a7b10f44aac1f3273fc6c4b93e3fc2d82b508b29c7f4a92221c48a7c2452f0b1ee0e22c85d6433a965854f8d88b888752bc9f85a45fa08fa0e714f8418b71b53a456e2a48b25eab12e45a5e2456f4b1231b13397a0e13f372034b43e371d10346e428091b48c144f9315492e19452ccab74887ec7c4a9432e8b732cfd17110be53d2f41c9e48827922975b8914fc2d32c5)
(br 90
(k 9 14 0x3e4830be3f99f1d20a7c8615e8632a59e17a9524c813fc3c1519a9c57a9f21e8b850a2747405f240559828ab26c7b2036b13713203038e91d8584da7d0f25290c7452e6a82a3b0123a80c0c4fc2e5e296af33c57c7449d5e4dd9f0123a1c57a9f0af15e61a58c518d0a33d530f8da644589f51c51d370f7ca0a10a38c760621e8110b474151d8d8bd204a39378ea648e9471271d4b99e2f4932053e8585c1c8e838c2c2ac9d38c757a2543f9374fa1e9b42c5793f277c8651126913e8e91b0ce9b8783da260299137514e280a1e8eaf66a2323fd2c49d5e4f8ff1b042a7d0f7c90f27e0a9b0f92f53e264bd8ec2d2627d0f13f0b10f32be43d8715ec7502c106942883cfccf4c8cf13aaf3d8810ca690d27baa8429947d0f689085328f6811823d83fcdcce38af414d4f47d2f4b95e2f42a50b1f9966e998e8bd10e21cc652c978f88d98d5e67a648f8a3b3d1f5591f11f449fc4c912afa59ee022648ca15032330b10a38959475334b085cdcfa10b3752cab38af53f11)
(br 130
(k 9 16 0xacc3c9f20c8789546506b126e10f6b54ca98f8cd41a448fa1e19d9ea13444195920d2221e6793eac98c9b8ea21d236b50850a7da25d1a293122688af27e4e5ae3a27e672451d27e062d74f5651d8591d4049ca0335216939788354487ac491284d11012aed668974938da64b59273456b1a28309d2150668a4e364749127c9309fc74ba214b91c526972869f96233c49a7d0a8385c1c1fc3fce52223e55c9e0231c7f25e3a20c879076d2168da2e8094342cb11ee9e911f225d3e50d0680d14348c71fd221fc9f9390146c2ea868a9d0694da1643c9f06738a450155af66a11946d0b4189750a7442d069549b0426d224f88b26e0227e26e5e9125e9f81834b14712e4cd0fe1ec54c6e3e22c99aab253365e912b66787b46e3f01060a24911c4ba334d2315329f5588398c3daa49a9528c92593a744293f33cf6cd091334f6c515e5fca2a669aa7b778f8bbd569f1b41c44ac9729387b8e83dc74b93aa0214b8e89b52e4e1ee7e26c7ba793d1f4891d1595cc6e1e23a851b4751f42b685ac63a654b84ba2424280c752e9913226d0b4ba458a2244da441c4a7c95230b0755495b22d624895f8d832ac49185a0d9ab7)
(br 85
(k 8 14 0x4faf4194fe314bd2853e67c742853e67be451d1318a21ca740d3e3a4e5370ca54d43357cc3cada9f1919e8791226b0f328f942c586373596863cb467aa52a4bc8e9f29f2370f4b58a9921628440c963a7c8f9226aa8cb0f237192866a19d0126a9f1362aa711966b0f22e8e92f46e1f195eb044653546ca9c4e2e1358d89ea6b5389c3df20bd2e9026517a7785bf45e82264a1fc611446714b388f930a7d7b55428cf4052a5ad2f1fc1128528a7d8a2a4c512242cc533cbc46d0b304b1339fccf32819cfe2465e6797a669941ed019787b20d9e4fa5427299338673f901978994fb165a2f4cd25e4bc2f4e25cd3cce5440febd38b352229f1b418bd3353e8505c94e853388541853a153ec5133979338f9064fa563311)
(k 9 14 0x3f507152b70f97e8fd50d820caf91f2cd23a7cb156f4b162a78cd3163a214952aa8913a4292b0710a628999ab444d6be8b8c5256d218b1721c7ea64c23351d12a62ce52d10e53cd6a6657cc6c255823f562948b78e89126a9d23e4fa143da544f8ce2bcf65bb16224dd4f0c6256aa5c6a71f8d8a793f1110b071624f8810beb14ab044898ab785c644bc50e1ef97e9350657cbf45e8bd8ec658218a990952f5824bd0b19888444c548cb4316223163b195b8f912f7e944bd20e3e5fa14b98a748eb156e6520e132c5888b121ef92268ba5f110cebd7e87513c889956f2d1fa162b78e8b8a0c4397b1d88c651603ec657ac102f9d632b72867ea0e314655b8b796be44a5225e8bd17b1d2525ea4633114d89799432af427e22c51323a939329225ebf4628ea4889c8b1aa97ccab712a2c4ea107111064a95566ac4ca1c4953152228e88d157b0716b4dc8ed6e7e979290cebda7888a5488b345ea524bc5ea534f88a3a444bd4fa160e27cb5c7488a529523abd6089fa9f1d0e27525288b3488b156f1985a5c46e1e20c5b9d61615b978f62756f4b1a23361f1b1328c8999bc2e6a07b40932cf26e3f4c141cb74192210a814f84ac1cfd232b73ac2e5229ccf14e67c3c5399e21ecf8d91985c1cc11622e85ccbd073a89b183130eb1b87adc87887c6c9bc2e0ecd8e9351fa47d6e19f073066e41cfd07b9ab042159f1b87a7443d0b6089f26b0f7e93114e5799e2a61f4f8d8a3c6c4f99f0b83a55f2a1)))))
(br 104
(br 130
(k 8 13 0x46cc1069af5824f899304a38086f4043786f5ea7e3613ebd146404b95b8a31fe488919da7d828d35c7c3f8c1378f928c5c97ac10b946adc6082fd3cff5ba0eaa2f4991f2b717250d371251fe71a1b4c8d9bd7ac14f91b0f9a1adc5c97ac1878a90915bb34609a64baf4518975b8b712eb960a36029b16e1f2858d98229ab746c4ed07111f260af47c858a0d6ecdaa891132bd33416f3316f3b1525cc6e9a8d8092f18a4299a7cadc6690b1b11242b061ea714e5486f2dd9a2bc2795e9321628c46a9c94aa6766f0a746adc4392e0f6a9276a3378c557d8d225c497adc10b5f2dd1a2dd062a74537937acc6c2a2a6a34b79382346f48cdeb30b0b76685c9bc94a4c6b0debdb1ced3e4cc50eb31b060a3410a4b9c51ab794cee1f07)
(k 9 14 0x18a428c54c9830b3fc4e5464d58246c8da64a362be423e9f227398b9254d4c58589ace5f22743e53a1124526d7b251224eca714ef9808b13e49a93b58c4488b3506652725e829d328319a20e770120e9f88b152f2d1822dc7b1222f53ec133d363149f2be7b5382f53f110b94298b0b8383d99e60cd5295091113f0729c7f85ea14c588a6d2e45cff16e2dc66ac485839830b19a0f65526a41eaa654e853a1694a2f4f0c153a7cff428a925c7b62c450719226234831533b8383148d5b8c1a1cec14299234c19ac6e2e252a71829b05091b35608428a720c8b26d1b357ec4dfe0c59dc1c3f50a4d47ea14c59da9c3156e9b226539622dc5baaa29e6b1b6688dcd53a2dc5bc6d8a831824d453a15fa41c53c6c8dadd8aa17cc3c44ca77c97241c509dca7142aaa0c53c3d6245c3d92e20d833513e29d07114689c91940b0414e816088531e0f291363fd065188783ac442d0f8389f5189126c609473b53be45567e2147b7f846c7e02276a74fc453a13b50be48093e52c51ced1a27c6954c458a12e25e0eb11f2889829b2164d92245cf980a8c11a2b65ad5b52e6eff4450ac14da7d7ad3))
(br 98
(br 131
(k 9 15 0x13b4bcb49dc3c87b4c075244818ca5cd35e84bcb4d36ac2c14f3909bac94e9f5086f69840ced1b87be442c318baae6b3ce67f3b4884c97b0b0bf3b4f85794e9117a9f09f04d3da46b6b589f19a2056e9185a5e325a85e86f4389b53a45a71115e46c9c97d3e4d8af3286f4889f1ad1b5390b46d6a0bd9f97c1d536b916b3796b4ba9c2166e4dc5c93e5196e6f2625362240a5e7f0b8c84fd3e234c616f5d45cc429d1a50ce453d44204a71b878a922c4febe9b09b40a9c2e4711464e9525f05fad8a6979fc2da71d0d3548a94b94e25ca787890cfcaf13f85c7491091a8a425090b4ba7eb25ac8e8245733f9cc2c476a20f6a1566733b378389228b11214e8d3894225c6f48a7d6e0df3b25e15e4dd8e662e6b39bc4b8de57d8e76910de4d837ce6769f88c144c8991c52a34c2545f699ec444d73b0bf1b5489796a711f2246222460a950f73b2da699230b4b90b10242d3b489ac1ad324c4e2b54f86b1464ed0b4b90b1ad3e7107b4e9464b97d6e4451b10f4b4e2ad8489ae6f3b13e318a320a713bc2d5e4151147482a067b093a1d592460a4e5314de3b1b1114a87327c99274952c28886d98aa50e4451a2be7313e4a96c8e9ad2223af940ced4ec9)
(br 137
(k 9 14 0x11109188cb46aa22142d513643c463ad31fe2dca788b246489b6a819e72ab1525596e53b26226d16e7e8a96a8b71525f8885a9a71122e69b54355a71d1ab0f0b73694e22c45d0e2bd16a92fb267a46d250992de7292c74559a67fb544743daacd39f8ab7fc45373119217a64c2c6999243d6f1d9c85ec2cb49371d928a79fe85b25fa3246491d324be52d073d080ad4c9a593f3244087b2ace264a034f9694c22e024dc9bc75012454e16e5aa048ea5a9941994809221ecb740880cb57a9b88a5c9ba728797a46c859feb764887adc87c943f95e87c6e3a32571069ce50f5496ea11522acfe5bcc5aa0ffa583dd2e3ab517a55cb43fb4c5a92e5b8ab57b26228923a8088dc750a4741fe37014c91d5b82889928cca26603113541027f1aa519bccb3910e4291d88ad429caf8d8af29daaa19b8539466508729ca32fa849c83d9473f88c74285ab016985aa1ca710e53a144e53d50a62fd1355593d5385494e579173150b54132838d84053265458514d86b26d42b78788b21c4395e20488a1d3a3f5114b8d54a8fd354b745d3c2856e212a17e898a84956a8a5a749588cf4519aa2729d28c975ba2592f9)
(br 83
(k 9 13 0x10f42b549b84451b42a7e32276d587a3426c2166b3b6a842a7e22d30952068d9d84a9fc54a1e36c922243c88b4daa355921030f4145589169c4425ed34d887a1556d514248a226a96ec99f9b480855907110a988c763253d5910681cfc1851a4853250c744d8ef018284a88fa5f61a594c819dc4692b19152818ee444ff31cc41bd522a6764651181cfd927b08e8eeab97848a03052b68c9360df059dc7497a869db2546235191a625f5b2b6a6dae331d2968c8ab3bb241ee9611aa34d86526e76631194ec832467234c2aeb619c91b5c663a17c9164cfe2220464aac2acca244814dccc205921949b31841923394750f3267f3b6a8bd13b87b5406f26481a7a033b9695b8cc441fe889de6622e819db25fa9713632428e3a4760a475a6204829ed935b1fa275326a8444cf3743d0aab1a68785bc060a9b9984fa8450cdc6ac3c23f01519ab0512743dfa10f29a55aa274a925546c99d84da7ca7a8420ce28e8838094305081a788720485328b7205370f03490643a74ca27495a7b2636f9)
(br 77
(k 9 15 0x1052329734c41a02475018faac2363a80ad44dd0f8e887aacb513e87a85f22869f13e3291a27d6b371fe978872f53e8f89f19c7f8b52353f6b2632f9bb4c5e867438b92acbd4b8894fc66228506743dfe12d5ea5cab1725eb4e222370f7cbf43e505548a92068d9fd560f643e364065f1d20240636f93fc8ea021437cbfd3f115aa64508f92227cc043e66f1d5a9112027f3fc4e5f26f8289fc74ff13f43c44f96985491b1d4440eaa98e923050eaf90759091d88895236020ee3abfc8288d889bd22bd4ba8c194fe2628525e5e1948d3384fa2497a5c55be44bbfd4211151d52ab1fa9fa72979691f27c8e92228e02142449231db5851a5e9181891859bc4b9399fc442463a0c69780bfe0a1fc489f247e2225c5f97ce424ef9a7a3e286777fc040eb3f4bc740cf379783a90536aa6869f69b547ca22a3a3a0814bb542052f11968912044f97221d0711476320b988943391431d0da4fa447cc060a1028fc75053e61eb7)
(k 8 15 0x1dc27d0a2accf1126a4449f3e50b1b054a268653c8294232be45593e898db54192fd16a64a647ca8d1623a88c6425d5257848a5c37d6d47052d41aa7ea5d521229712f5b5195ec90adb551154b4cf6354889ec23285889113e5fa5344953244d6e5e2231d2227ec0422e22265fac93d880c74c94445a9018287b25d934d23b3f1fe88a02444fd64be43791d4e5019a90127e223e49727288a25935b51ccc97905272c9518c920b3f6ac0d5616b111222ae030513e809424056af98d82d53e4c93b6a8d5152c93fc69a33113e5fb430a5c456a475521aa6d1111ea331d222b54b88c98c41676d5276fd579ec195f2284973d88ea0a88a24f945844696c941676b7232464c94490124489828888579ed925be043253a4f943591324f952a79a4278cacd7cc6d071f)))))
(br 92
(br 131
(k 9 15 0x12a8d2d4bd0854db4c81a424ee5a699095653b87841cb4d31424196f0f28e27e06969a69b28e12f4796825d1a54a4c45ade1f3b94b54938cf8d85490b1b6a8d510a6ac6e1e2344d9422f52e858c8811d4948a90ea9b87cec87c6d6a05f9f88197a6da71d09db544fad65a1362f52e41a1441a543888727d36b58c82465e67a6da71107547522245aa16d9f99f1d23a88a7d6a1626aa0c1bdaa910952d6225ea7e5a17a750bd4b9394a582950ee28abd2f9423785ea452e41a1427e2207554cfe3ab58c846a326f095234de25446a15062f529564b73ace43b845b3e6e2be50a32850deb512e50b567f1d69c2c8790f9990f011a9737a46c633d2f9c8b787ccd3628b1d43c8e93e1c61e11d43ed6ac9c4de43d6e26c4aa4cb760ca4183294984dc9cde2456f390959cc467657c67c9c1be3a1374987dac26e9caa4de46857d2737e052222c54b1c8d0de31a14d550d6437a722e29cd7d3e87ade36146588b141b4cbd060cdd3b13994d3cde5659e20cb70e2970b14b9dc34d0e1752e5b97c274972a51a6a942589826f9fc741dc4f49ab25b9492932956449e8a3067f1d11a4ace4de910c14a5262448dac86f0c13786f26d228d5ba7e1705)
(br 77
(k 9 15 0x2dc4baf44a84650afd5ebfc12a5a8215fe37a457a9751887a156e23269a544f8b55553926689c3dfe8d60834d2a2151ac167ca45e8ea33c8d9828d232bd428a30a59453ec15ac745e91a25c5e91f23aaabfd2f46b4c608bd69956091998d25e99d2e1828d41c650a4b44b93e30507194a8c127c4b8d325c771fe9f60a356b1119e1229733e2234c8092a2157a9751819c6f46a5d6e12234a7495027b1c48cdd260ce8dd3d1f2032f27e2214f9991d4e6072f7f86b19c9f5b848a7c889397f9de868d60c14888cf3051d19f11b587f2229f0de4453ec133e3619e4b98c9f40e5e25c42885b6b3c67bfd4218227e636d0ea42d4344e62ff0973784065f6d3f8388db1d4049e44446b053e2024fd0c3a875a6cbdff4b5a91124209f244daab88cfc27d56859717fcc454b3c0ffa196e6d4187116e979b522979681bd224193e9fc4493c0441a3a4888d12a6980a5c216361397fa353e20c6f4ab0423442a0c97a1888aa4858db3e0a19c50cda67d656b143679821bd2247e03051464fed71d0914767e1074367c441d6268191fa18a319c80d0d2e2034367bfc818c125c379b6aa19c679d6720cf49a1460a0475087549224fd026d8ecbda6d5)
(k 9 15 0x8590b7fa5ccf23a889131b069a056a2ac4fc2e522d62209f85a36932771182b04698cf8590b22686244a91527f27e36d52225b8156d54152269cf45195650d3f1960855846c153ec103f9a72f558ab2353ed50d54f96a69a8c414d569add123fc11958a5d0b1104491b054653ec113e2a49f44b541194fb06231b097428898293d13e896aadd0611255855c452e8da1441636d50ff559a617a9f4052ea30ff5089511b05354b54f9055185ac45058d834d02b525e8da34d555b04ef1f0d56099e3fcb7475112225ba5ccf30467b5506444b70d388b0455b3c46e3a21495182b5888cf6aa0e7a304bd474215a634d6b110fe284ab67b544452e2351116b1d156d56086acb46ab4d9f4f29828cbd5596a16b0113a8369c441a759988d38884e4fed3518d333c7f55b55121faa117aab10b5e9824c51717b0b7e833d7a46a1622d302ad8251bfc51b4e22b51561a6ab448445a6ab608d31a6a111d10b3969aad9ed53bc4c88828d2ebd928a58771075588a3ad322e7f91d2f67a44c3c94a228e8975ec650a28c4049f5b89f2024fccc8388a248c88920d3ec18290f34c971a64ba04bd1a64b93b2ad1a6d21e6993b2ad2e25cd327d833d082b063652c4baada67720a9d9171528d18280a23058d88e90197dac828d397d649684b4da9f939a71155a25aaa7)))
(k 9 16 0x19226cc73da746988964b042aa96a965326ca11320c68eb258234d6e8911a698896484ec89d2d12c9609553a5ecd48e8d34b6222852d276d37c91166844aad7b252221fa8d47431ccd559a71123633622c99889ab24324d363c443fe1ebd6093b50c69c44879931b13b69c949ba1e18e5b3527655af43256ecd7c9945ea6a6999228c49d92c17f83f662ab29a4de624d52760b26222648799269b044ed9269a8c5087f334a7a8b272a5931b7ca5416e3b2ac5494f05322676c951932950f612a7b298c74d89f0a32de3e5153ba198d129da68a1a8cb726e47cde4c8912869d5bc6df25544d93b3fe86630833883f906719e88d9572744a7c8d88fb4e96c71271fe137339a9a51d4e9270c73b3fd1d44af449e36324af9d89b99834c97a1a3f3b127379931b26e8a1a650cc65d48a5583050698d360d2c2560a1464ba5592192f932ceec21a74b46c27ed6324f93189120cc90c936a7eab3b44857e6627e77054d82249560c14c921f3b34c5593626d112dca5b250f9d8b70b77c8489b5830512a63b26364cd3b69d548d8c1649a6fda796b16b559373325e26d271d89b2252f033c9d827cdad3e25ec13e44ba4e8926cc73b13b336a218305122cd4d81bcc61b53ec113e31936f993c6e6e14246ac21f33b46e7a4c44bb049da36f93287b4ed1b44c3c46ea63042da253e3b87727d36236d61824bcf47fa36444b79da244ba6cc70507b3287b4492149c4690f25d2a531f265226765353126260cf4518fe3999a898db248b84ab041b53e899d88727d36d3a190f34c44a8436b2421e895594224489255a61dc9924e8924e9564b0446cfe49d42122b727335879a615f2764be626d5))))))))
(br 128
(br 106
(br 95
(br 129
(br 145
(k 9 14 0x1562f5466b47c5e8bd488c94a93d46bec245599e99a05d69a2e3aa102891a5abed3e4f51d33423676668998ea2d4224e5b89962c743169a8d26a9394d62af5461acfb27a8d31556334a0a743ed1f469a662d34224c54e932525431d08fa3532678fb47d7b35028a74ab2c87127445b4d4249df73d10dacaca824244d98b595e89b2dd9a1a5591465bc269a2b23ee129d11b4d1022358a1475b7da3ebd9a8519645c99aaca842664efb9e89b2f48fa24558c551a6423e89a088964a7427673408d345a863a4d0c59d834e775d4e89b2dd9a2349b2dcd33169a0db5d0519ad328b9569d18a6989d48d366a16eb18ab939649a93646e4eac99aa119a9aabe93bee7a1a69a855c9ece6b0de5b88b6995d4d8cf9aa84998ab9ac7c508a34c93ac58e9e41ac8b27a9b288c504ea25160512ca74c54dade9a0a13a98a5ac74ae86b5aa345089b5bb345197b5dd360d2a34a8fb0914698a6b4f862a0f5716f6757d169d035a7c9b5a9b6760e24bad4a30d38e99a22d1aa16789387f4dc6c1b5224e85926acf1b51a6711aa35589b20f3b09b83a6b272724da4e27c83a6da62458a9ad644e8c5518714f889558409135d2829aabe594dc757b55)
(k 8 12 0xc90fb51cd445adc3ed465ba5c938fb9ab3c9985eb148bbed2e24ebd1362dcaaa6cc592cee0e4d52767c4418d3e2ab35519362775508b8b88b64d056e26cb7a694b0a1338c55193547d6f5b0b7afa6d2e0aaa7e3624cb720537270d66285ba2c9f2c85bd545b8975a57d5e5035f4dcee0e1359d9ac4d5122aca348d5424da655e6aa167c744d426e0f3b18a5bc5e4a45c509933b0c54f676275a65ecde422ac519ac2e95f137074ea844d5374e97ac593857d375509b92a8428aa6cdd3ac58d86296f3904ec9e83251362a6a355cd63ef9))
(br 124
(k 8 13 0x92c5c62850cd4d3316424d45920ea10792053a5e93ec5938c50a1314f3471a662c4428d8a93b262e27ca892593c1c3697a7b04fc9d3a5ea8e3f3b1315a932091155425d9e822d8b391a6628c5a5c94519321e557351561169150a633d4e89113da89a64f64e6b2a31f095266725664ac511226cd348d557a2449d24e45d6f3d66c8c4d98a13c9cadc1b469206722549f22c811e4e6c5142988811e58a315418296718a9f45e4b274e84a93248925939371f137551164a88b1fd32c55e94509f489314eadc8f85ad56629b66c6c0d240ce58a54c9b52e6222426cc6a1102c59384889b4492b316684ab3448af44a83351649d4b31a24714ecc42968b6989d4d86393a867a2845a9326d03f906ab2793945939157272d74b31a766b13)
(br 94
(k 9 14 0xf73519e1ee0f272771d146255fa27a8ec9c8ecd5572308394991cf64e7ec6c49c9ac767633d078993948493d4e3650539036ae673211463d9163f4a0c9d575307b28e26244892063b359193926cfd14182a23271271467b2aea7232764ee4e1224e95727a9c746789191840c8e3b352cd5433c1ee6b1715593c1e7613eaaa245664288c1e6652483d7c9bd45350ab44d9c1a4fe1a47b1fd325351a4d2421a6734e6925bd379a846d448ea7b27146d30d21fc8d4ea3b35b3dac50428d1a4ecd6b6fd1278e8d32669cbf4338f64754683c9ea60d28d1368123a41e4e712e642244892066b55919ac698e646cfe1faaa9ed2e54d17236ff11a9dcd69a06b2ac269ecfe4dd440693d9369751b4c9cbf4468eeab94654c7712f1d06d186aa913dcd6461a693d04aecee0f1f0950f68d236992ac1dd564aabc4a8774ca8c3987326d0254d173fa741a6b22649a986128ea2c359163f5133d83994d3e154611454691918912bc8b838196b64dccc47491aa8917ec8c409233b4bb1445e4e49e4a099245fb410cda891b93cf64625ccf19e4bc5c5645053b09ae8694252e1c49d93c8e6afb)
(k 9 16 0x4ecfb34e4f5b2b64751f9d9f6972773133c236b2648d355c398b451a56763ec30a3ab58f35b2553256c956784894c4251a1c53a6728d57230f225c9a1369da3ab5368ad957230d341cc4974e91b27705025e0aff34eb64c4a355c8d1a1d47312e4d1726d131424c24b85cce4fe554d334898a127b5589bc8c576b3332473b829330cf4c68b1b08dd7e63130a13092f5b7fa340a32341c9e3fcd3398ff34d2e9d45856d4daa9ec67c4c57c9b3169a67c6c4251a4e9319e8b913bb3c244685964cc69b230975ca8a3693b054ac845593951827a693ff0266a13234e85aa649d112b7272a33582e45946d3491a2735988ab1469111a4c47ec8d46992745ba5d8a33d2346c7b123518fd44c2e91a7ed6cf7355088d9317da349129625ccf9d9318d88933c977dd141b4893ee3624e46a2546ab08925cc62464e28d5707793c6d1a14697629230c266a24975bd6d3e52c50d6c51bec5193a629427d8a11ee962859a4d1461ec5ca135d49c50b364627ca319aa1678a126afb4b9e449d463ed359199f13409571ec3fcc6315353c9934d1a69883db4d4249cd37dcf44c68a44d1126a33e4264d5eba28464bec64cc67a31431cc43dc7c51bee9a8d2624c4da1f6a334c989f7274492e9d0a147c55beea21f67b93b3426afb4b8fb67884d05392ae3d9473524f3d91bf52b17))))
(br 83
(br 124
(k 8 13 0x113afb249ac3c2252782c8c49d331332344da607d90a3f3319a93c8e0a9b29e17a4e9ee3e27d1f918448f6334ff6b89aac8784eb14aeaa27f8f90f12e41d3a4dc7c76284c916cab156649fc3693ad326c9e34c8799262a962e10764abc50a0a53493a74cd64c7c4f6421fd358fa2f0f3192707f6493d224b64dd0c66912415371f0c549d4213b2764c1d3f3b026d56649b69a2ad7a145416a7070b74493739156648a1929395054582c9d3a2ac44b241bd224ec159b1b)
(k 9 16 0x1373324a4dd0c49e6e05b30a249b8fcec4c89ea849eb24224fe8d9d90909b7ec7d57230a5a4e6d9891143d1f49d4a4e5271ce46fb0c129507508a127a53d43a692e83a361e6987741d4d236ff6484f47726d1a992ae4613a69063839f60a15536c8c64a944a89536b0491a7a83a753f2113b50c9abed122744e84e8db3164bed82286534f450b05fa234a127a44b24398fe2848d33bed4a25c53686a508d3f86493d468ca7f0659dc7dfa297352973d89c8c1fd121fe260653fc8c9ea4ea2a5dfa3f54d0fda688d4ecf54afb408325133b20a224c125d93432865091a16c7b2849ea364647d5611ba7a874d0ff3d64a9426b3b2374f879a64ec9dc7e46fd15e519426493b699571319a7e8a589f9a8911eca38fe14ee13598a266d12764a749894a8d08d52992cd448c94bc9a93598c3c4498252a7e7afb4ac5c8393624f078d89b13ac549e4611766a249092149ccd82c1c579368393d1432dabc4da749e2253d22e3dabc50e7aa3308a1a250722717524a195f89cf59b234687ec8c1f686194f64d94323efd91d2cb390fa9891c5dfa31ced2e12f37a6b4d0e226b5544b043f92a27c669fd131371f469552a29ac7d13235591725e0df274e897a259b2323e26a633f65e9708bc9e7ac17daf47fa2e9a891a65fa305230c19991f336469b8289196c7ec6d42099a1c8c29b2345e8622f139a8c1133237ed2ca193d7e8fd66c6d920898fc8c47e465ae273523e8d9358991f9199a9b09ac7e46fd559312368fc1498cd41c4af9fe6226a3fcc4ca0cd92a627f2973544c5c9a93604c996729ed7dfa47c2549dae851566720a331113394f59b5f3fc8df613a8e832512fb8bcc44ce0a4cd138e8fb8bb050708fa653655c8da6c7))
(k 9 14 0x47c678cf25d0247ccf3b852bf464a96294b22966b3d4fc5c33c9390252c5c93937239e8d326e4a48c46b3e6b030fd14b358b84d63e4fbf4aea0666a6e46c709f448ab29a973b891aae268389f25df6234d347c22e4634e3b1323a82867c4e462ada6771052dcd345c1c8e83a9031d6984ba2c9f09746af64616a6090733d1616f1f0ef434ba360a9b9085a8a32de46699ac1dd1a7e946ab0a3359234589c9467f33d5713051a250e534a7bf44e5fa812f52e08da6a253efb8b8a50ab69b3c2acd38b8d38e8bd476471f09f4688d5a92316f1d509a70723a2f46d16a9bcbc5a9a71d11a5ec8eaa485070408f33d4fc8c9793f1d5085ec8c5ba5e4cd4191c763e9b11a34c14d3e4d9b425e974daf64afb81ae422e55a54919569f16e55be4529567c995062629ca2d03146bd3e4818ab13b357cd3e26095529fc88a6a5354a0caa540a5c5288ba234f4bc0c9f04a92f494fa531952ebd7d92346c29848d4a9728c5eabcf6416361f31b1f3031324a91a4251d1f2a54bc8d571f09ac252e09ac8e9b0326a929fa27303125a2a5e9b175285128c426469294f47e6a53d4b49d0997a5d7afb3b8a51b41229aa7e46475354baf425cff6987fa5e0a12e8b0a317b434b9dc3fa7e4721027aac5bc153a2ac89a4ed325d7af912e23e9717af96989aa4aa5445f62f49928c5355d3f93efb24a2f66a2f6124d4798ec7e47034d826e63231235099269c744f91d56517050aea353e2355e15591c852ebd13e1925060a9d5b905324a157891a6c2f48627cbd2963e4dced2ef91166493b13b2f54d91a6d2e4ec8d284c94fc0e0ec5)))
(br 126
(br 139
(k 9 15 0x34d232324e6469d08ca9b33273233baac2ad4a6992591ae4919a6d12225e84ecd6466989733c95232a55c9191928ca942e4ab9cc8d8b13095879561353161e64cec4ed4b8faad2e18e7b17264cec418ca64c6cab5289da37430a19a92ad317a52c649793e52e6a4ecab46d4ac9608b92b30f4ec2967a92c6c9ea6a57c4c929563149526a6511ad19dc7e46a70af52881444a5418b74b89d24ea525ca191862a0452b1d92173430c568911296328328a5ca5e9723a9a94aa10c54098ec9a590f27ca09279e91f3dc8c3f99f13558669e42967aab23aa127ac98dacc4692a16e4b8a922e475b212ac89959d2d3a2548d2f57211a3b8e7230c55e99ea318a598b3898c525424a6b25522bd919ed5628491b1499a822567a1334192ace36bf0204d12ce2264a746790268a368a133412f49ca7a4f52fba89dc7ca7cbe8b114a91115e8114d409392a32f88a5c9788cc4672b305e902af2fca32668223232a04999cc8d8a17ccd28b3b28b2f25e5164f190a13d8a31ecb2156b32e55230a671593298a599427b28d0229e8cd352b3913a6392a17c670ca994087725e8d97c2bd062bc7f17cf27b15249cb2675984f95e63b25433d528a925449cce25c2da841653aa719ab3408ab2cd52514a2b1d2a31cb904c92e655397259a06b2a5286102b99d8772fc409725f996b225c2648152a46a72cc245561ee36bfa0af64a0caa72cc5295b0ef635994217a7b5faac5f9a225c2aacd3a25ccf2cd2a254a11426552d14599421a5454a8a152b1e6afb)
(k 9 14 0x96becb32fc5e855a956603ea6566a564b1c46cb94691b12eb95eb442f56629cbf4e8469925eafcb355852acc2954e59b258f352464f826d3a55aa5ae06799552ab12e2ac9f91a757e119132bfa5a7447d8aab04eafcea136ab132bf62c6c5582ae464cafd3b355992334c15b46c8e6abf12353966102c54d5360e3235faacb916618b2d5fc6c19d4a14b1f35c6ba0ed3097a04ee97628408718caad66116a912345a7496855c8c4eace66750972ce5a9984ea4432a6646c508b59957355fd4d7a15235d5641d931b26226d4b9ac4c5294e1423ea9535599354dc8d8f1d0a34b88d274975f8d73ecb352855b5c4f92eb30f633566bf4a8699dcd710e4fbec328956b8fb3ba5c4f8409dd2eb313a1fc7b4c92a1669d48afd8a0815e8fb4e9947d85959a9420e1e2ccd719f1355898c8c9897247d67537da558e1a68d11a25c8d14e5fa757a2747d8a346b04cfa299428b1b5f8870f651cec3ee3f4d172bd4b8cd2e49d8b95ed56461f4a6ae47dd158222693a476767a5449d1f4c8a6aa4a6a5491a663617eb32769706facc8d3a47c4aafd230bd4e9029714d2f53a1023ea5cbf4cacea6c5688a928ad12ac474cabd13e63860b1cca688a58d1ad9f65ea5d7e1e5669d0ab31cca2967db1d4e32566a514e599ae25eb311396b5d562cc5e957135f852aac3463e2adaf3b8785facca50b3978b38fd1428e3e97aac87a3ec77da566b11))
(br 130
(br 96
(k 9 15 0x9ab5c2425d063509b4e6a726c90ae4329235591b26cab8e9aef91191fd4e1b536c70da1366d25c3987d9ccba36a0e7ad11ae5c9f21278dc7455a6b3d59ad42cc418a54bd0c47c97539673511f5c94e599457dc6431d4e5cb4c3449b529b69a49d230f9346767d919166175f717a29cc59945296863ecb39394313252becd768c6c34e468d853974912367d8fe4da969e2671945c8cc6e8ac710712734da2d70fe93accbab99ea546b84ba6d175c826d0709e7fc7cfb90ae426dfed74f83ecee418d73ed465b9cc4d89b5bbfc3ecd7a596e35cfb4b835c7c9da36d73ed3e50c6725d5d4dae5a28d1925c8fb29e2e106fb13b8f9f72123e51452c9df623f1b4ed273ee4227b4313da1a3f3b2ae6aa729647e761f68d9fc7134e42d74f89f0653f92b6b2944da3683887ced1b26e866309b5292a4ecd34fb5df208334d72254d3083a7cd54e34c91cd5ae0d2295af354dd2c4d9352371934d4e2471934df64d51907b91b4daf39638930894f4fe25d374312688c644badc9e9394888fa2447d13534f6b247e8b350972de3e20e8da0c4d4c6914f84d5547ccf497bec7cc6cff2759a7446cacbec46eaa4bbfc3eeb26523e1943d1b6aa565f6ab4495559cfb4a96b07fb3a866313b3fd27349351c422a26b21c4898ed5493bed3a0c295093a74ca4a8c74d9ec7f52819676a726c29642fb0fb29c9b3791b1b046a7cd65392126691a3e25e87354dbfda22947311d2333923335a589094355d4b9aa73234dbfc26c9e29ea61134b12a44cecfb4fa744a9f669b1c0de2da2446a553e12a449bd4e4dc6dae0ff2709ea3a8dc9cfe9d1f60d27f4ea5c474fe2369f4748793e3fd65124644bd1b4fc9c36a673548aad66bd)
(br 91
(k 9 15 0x7f972d101ceb6bf26d3e7c8cd11f4d9424b88b5fa756623ea5688a693645a942cd3a5494545c5c22c9b46b457256c4da7c8f91f12e274cd44d6d7e8b0a54d8a50f66299abf12e9badb45fe1730719a9b13a20d9ab363ccc139ada3abf4588b26c669619393d509ed662cc8b1171714d46b45722fc2757e4da7c26a9cd6d7e8b14a50c2e57e8f9374d4699ad17f82459a5cc1c2749166acc292912959a9b63c8c5f8cd20ea568818d1290afc41d4e41c970d6895fa7ca94e82757e8b2a44e91a29c9b52c8425d078891747d07a691f45d2152b45733b14a27c4f9657e2e49b09b4693abf13611a4ed6d7e4e60e9f9090713a8ba9c4e91aaaafd526389f20c9b08915265668a3287274ea9c5498a2459a28d274eafdf226c2c8fa830fa2965ac50bf3988345e4e2fd0717e41cf52d14e5f9074d54a342fc8354853c1cf94889b20d4a13ebf20c38a9aa726d1acd6882249b7cc9ca1272938b28fa0c5293252522c525e87a3e45e4e4f52750839a45275fa741433c9069f47cbf93b35671b)
(br 81
(k 9 16 0x12723e8bae44dbfc7c825ca555b144b94ab9ad87746489344d62a417c9f6886f5c98f5b8394e1564e83dc7d2a62d344d64a13b1f316235b11f1bc8ba9c1d7e14e5fa7412e6f29642b917a90bfc52a3e7fb1d373317a4f8bd32845d7ebd24e9f4e8d72fc9395262a7d72254ff1aec73d8b92a45c98a152b98ec1c8e9febf4585ed651d2e449e221428d1f29d3145658abd9cafc2fdf2077adb4d3e63b5d5614d90ae44de424e5435ebfc33e72172a98e8b5ce51f50dfe8b19e35dfec74dc8c688f927429642b94d92f47c97a6e8f98c68c5d4e22cf9172d113a9e8b90d34e91aab449a29f6b84fc8d171722766a27642122bd0c69d09f9398b377c8a107b55b151f8bc94224979a8629ccb96883d92f1f3162f115f862a4e9d2e45f8a937846a7ce62a572d104a98a9f398c517e318d73153f274ebe60f3b12a6897a3451a20e5faf4d10bf918775293783c84a0a3af9628d117a7c9a34305fd4da241cbf246529dc9f9089f2fdf2c508d6897a11ad117ebd8c8d120f2126ef962e04e62f4529535e8539fe9d2f643192427c97a52d0c41d232964217f072957a2fdf2c59c8a720e8f98abf062d6d7f1717e8bb44314ee4d8af47d4e2544fc7c8e93ac55fbe64e3e455a9427d8a68c1c48ca55a8de9b1f23e4de4bcff91a9c3e63e3e58a23446af6aa25b1f3148d68afd531b23e2965e5f89b97297242a5548b92957a46da214597d352324652aa48d91b6294ad112791af4ee2e48d2743157a559215ca5c2253a2f642a50ab2766a1a25c91b62d644cc9d7b234f8d10912b7452e52a5488d68a24558a6b1572971274e9278d8c55c9a3230fe2e49d19477628b946da2a58b89522ea548d8efb)
(br 76
(k 9 16 0x14e599436b1a2474bd45c8c53cec2f642fb17a295a212d52c7cbf7c9948f88fcec8bd2d4e48c8fd6d7e52d271235fd6d660f6bd27c8b2cdae2c2a6c842a4c552927b0c5df69d29a99a76166c58b9f21665d1b427d4e5f9ae27df63ed669d9a88797e48acc3149ea76b29f45c35e96f9918b313352e3ef92767dc84539277dc5d4aab09b1a21e4954dace6623e8ea9c47d36b31a634cf623e7721f3d4db5e462cc8fa95237db1c598ff528b393a3e47c9d918bd17ad70692253abf095315534d1aea526e87a3e2764eb39a8ab156fb1fe47d4b28afb4e956a70ab918f6bf1352a4c549d3a47c62a7cbf55ace2e48cfb246d713a5152ab363923296a992d938a59a8b314a599f48da29cc1171f29420cbf4bd6e66ff24652b1da31115612eff31da24d9211571731c5589d2ae774d5389395721345ae24e9ea7427eb6ab31d6617a971525e953529667316629b2152aac6b84b97aa56292759a75f61f6a72cc7db5c26c4dace3b4907359961938a735dff35112156d7b0852952ab4dc845989b6bb1c63b46472f17a68952315162a53618a6b9668b56c515a33b398d314e48d6635cbf27eb63e67635cb30e2c545c7d3a20cd314a294a991a6d8f070a5688bd34468c8d4e13f2329452b45ae49cc50af93a2457cf4d15985eb5cfb0d17da341dd4a839f259853b44f92ce96484b33e45faf672c517a29da27c8ab2fd672714e5f8d12fd66a9218b316652cb42a56749052a2d8a41cb3294e62fd072cca554c84598c5234e614b2d9388d54b441fd4e0a796d44539674152be63e06591af49cacc5997aa90bd45868c8cff29553210655ea3a2cd261fd4af94d8d729c5297a9b16668aa58f1b)
(k 9 15 0x3147da943494e9d18a52bfc2d4a555826d153ab309d8b335e5f5b5584bbec669562253aa70a524556d70cd24556bf0aca4f1f5597eb3a9af44e9562945292a46aaca7a75f62549d1e42ac9d5ea954e3145aa547faa424556bd5f81fd7a668bd334bf9398a54c6c6299a0fe915e94aab14356cfb47cfe112b557a75671714a1953a1f6730de53d92a94a8bd295ae2a44da9426a74a2a5566c711a4a8693147f9f48d18e7fb35523ecb30c22cce66694d2cd531b09799bfc7d936c752b44295a2598a72a6a922c6b853d4d8abd153549ae4cc8f95393cec9cc8d8af914e49d5eb34e939334a91419399a548bf9c84db344dce4a9a4af422cb3398bd1366291a9d9c8a6b24a5475532112328b5f5992513b39166cd4d86f2cc4eeaabf548872829ca552312abf62be46291a15ea5668bf2766f54b46361669d25499a469b34c648839989d256462be83598cd68aa58e116c5152d10a945936bd0af284a945835aa6b629c64a54c50952353ea2b467673051919235644ed3e498f62fc9cb5d17535e8a72b3331364591a1ec9b93c8e421373304f8c66f93cec930a72e8bf49853ccc57c9cdf6b27a50c96c9c49d7e57cf6d63cc8df29d0f6459594453622c66a6e46c71422fd522747331d4e33c15cf6bf59814e9d7c9a32718e7c9a2cd11631d4e335a2a9378598c750b3450b146388d9085f93e37c9df29d08b26d7e29c9b37af6b212759a7459af4a917a54b45262a4cd0a90de9d9c8bf2ccd7a4af45499ac70bdac854cde3b2113a15293afd7a15554afcb329d9af90a74a97a5484491aa766b464633466be4c764c6ce307)))))
(br 102
(k 9 14 0x274bd2a431d532518e26df25e88d2ca941ae3240d92274ab3fe263e51731e86465f695106275f6274a9558774649b52826e868cc3c55b3d2a2a4952044aaac9b5aacc2044b97a715a8989f71712798be4b34aafc083a19669d92846aa52a12587d0c4196719232a29430ff5396bed4ad104ad16327d895205255f8ab05ac965efb8181a481a0aacb51024aafdf23ed252761fc6f11abfa9cb5a2c520629d8e1535faf429e470331e3a2fc91c0c1be5aa2b444db1e222fc5991b5faa48791b5fa6c5157ec57c812b1b59853a558ec9236236a9afd7a192a709da04a92769d4592320536bf81c74192a70a92751620536bf81853a54a911a25a46b169a5ea75a22549b63c446284ee5a91a54c54b81026554d544ed1493a8a0de4dcec93c6e5a9513a4ab157e16653a5592f938c1c4e91a64846c5d4a32552152c913d31a95f244ca71368c96b033e58a09d4493629a92a267629a8d204a0a62758dc749898b111fe1129d1129f0978fa068a1163d966371723e9389b2728b89a4613b452d44eb1636f95f8f92227cc6c83102889f2970812751b3a82058a9d888a0b15f2bf3256647ca6bfc09f25c9b9691b3fe9ac546c44f91f2465237f91725aa2c447fd351a204f93fc9b4ba95a2b7)
(br 98
(br 142
(k 9 15 0x2ac9d0bf55acc4e84bd3cbfa9af425c5388d27536aba7c0c26c715494a2d50226d3af90975e8ab325528194e14aa96b9361eca525cbf13e5ea622f53b2ad4b3513a4d632919235fc0c5f8ff26cfa2fd3af98889bcec4e9572345c4d97ef91368c89d2ad7f03928ab53c5e923116f92cafc7ca065fa6e36a326e47d563e43b8ab69c0e9e07f48df281aad363e5371063894b246b5408f92ccf29d1f28193540c7ca067991aad7e25a971aed328291a5a1ee96bf0ee18d7e898c952a6259cd4a79315fa47030ab2fe962acd3296bf329455456af988852e6291a9c90b5cb3116558bd1565a992a99da9629e074f26e13f237f9032cd569b978d72cc3e69f4b1f259a06263030f6a92f4418eeb30b5419163f8b33cbe696bf16648ca9908328f2bf0ca7fad5f213d2381a6e36990bf4b91326cbf4589b0e622292ced2ebf4f8a724aa6a469b14d4bafe0648c9b13a40932bf7c825d025c93b1909746d3222e81116994eafd66b70f645a369d845cdc5a8ad92f459374d4e89b5c8575164da666f23054a6e5a28a999bc6e425148da8b3b07d4f864abc45afc4ba7c4e92e459bce226d33377c8408e35f136991368dcc464cbc46d3e27d921371b08daaa740e28b37936815fcee0707)
(k 9 14 0x11f43cfb0b34e956274ab7dc5c4693a2357b230a5558688bf231f6a54e8296469d7c8296b64ebed2397a8c91a3245c4f9a2ff468a0a1e8c97e59c5c87be4539661139ca2d7e4dc8d3ab7132548ab52852b24da40c9113e970bf399fe55cc47f8515f65ba04ffa6956a54684b966bf14e5991943d362ab5b4ed7eb71a644d564e49dc9eaa34455a6e96156b3536321fca9ce54b1a259d15f67b095344f626cfb5286924f377ca8d3a07726d2e2fd66911560f755195f68ca957b1124e0fb2fe9b1b282ab0f2a78795f8b348da29d4c84b9f655d345388368a329d5291b12e5284fa3eab236bf91a8d7a116bd2764ecd64589734cf69d0bd558d12ccb54653b350fb5c86d14abd558d10358f74b689445fad4a2c653b170810daaba68ab1a2510aba7c642ea6ab526a46523458993f95920f4540afd3a26e9734ca7936ab0e240afd7b038889dafc73142a697a1a67d2f5322f5473716a28ca912a6d132bd5fc6c17ea35eaac48d666b8b58f8d3a78512dca34d8d368846e82b514217a9b4ed2f230ded383820479a5a6f030a652d578888b839370de50a2c7951cec2dca3aca632307f1e4834c87f1e5465bc6d7e9d7cc948496e2fe36838a6a94c92369f097534ab52aa4b709f91891cbc14a832fd531b90a64919568d932bd7f913146971ae8984bbee9e5f9ec89acc329ae3b8a3559f6a503ee9a9d9135ea452e44d663fd4d2f445aad3b0ff2adae25d7a990ab6ba2627df6a32dd4b3524e9d8a935cb3a985e9070fab34ca76da27507132b311a1c44d194599f53297a289798c4baf44bcec4b88da6e4ed9c1f53f3b7da8c4692eb72767d887a5e652767da052e9952b46232d))
(br 94
(br 146
(k 8 13 0x4d98f5d1528c9a7030738498f350d7698d72cc28e6ebf9a835e36b512f59aac136c72e5aed308b4c94635cb38dafe071d24e49d194b89d2e5a610225d2ab91ae132d7699f6c7ae85f9ae59c644dd555fcec245ae5fb4c35d2252bee6a26c0db5530556a71375a956b31a6d7276678546b29b97bec4a9224087f26e814c92341cfb24eb35bcab4dce2bf81c44464fb182ab538b5182ab598359667da6491a3e584b97da8c49df71b5f94347cb3236bf34da317060c8d362a49b9b89b24f1b5a9270ca52b043063e3064eb335d561274c9473b13723132475520ce51cee4f3712751aac28c9daa5278f9671b5f826d4b9bafc6393a55b5da6f9)
(k 9 14 0x11b2264d91b5fa8c5a94a34ca525c4ba9cbf51bfc24e599a2aaafe3624e5a89b52a745fc6cc783be429cbf5488228cfa25d7217e23293afcb3a9a44838fb4bae52a35d6a0a1a5d4e6b8ab599f7530ab539666bbe54b110b91375f9c60e6087caacd30c755b5c548a9a9afc4b9a65f84eea69b9278dafce30712e40c88a5d4e4ed372069d46c8d89da4f03889957ea308caad66c1aa84c982a713260b5c60a6c2c91f5989726dae51982ab5288f927518f6652a6712064f488ceea69bc1c3885913a518b271aac6c54d124d84ec1ce226d1b4c8ab12346cfe9d60acc2ac97a984e9c60e29626e472f0d3a9c1c1c465a59371b4c89b3fc25d124ed369d60b5d6b1d11f918ff6884dc8dae29cd72cd2e2742747b26e46d75a893c5df609d3fcfb918653fd2ea711347e46bf5184b8ab3db5c20546475122acf6bf12e21eab2fcf635cbf2ad346b835947375fb3c184594d94b1023b936977d8fb2ac7da654e25cb51f68798e559edaea508ea756a2fcb521ea555ace22464d32340d69f469a71f0d3235fe9b23252c8ca469d137373291f22234a743fa9556a704dc8cca1d46526e321a2ff4651a12a9b6989d06f234a518d36ff5ab5c8c93625c7f5a8b555acd8335))
(br 90
(k 9 14 0x2648d82664f1b59b248d8b79abfc6794a295ae49c2fd2726d15671124e4d89b1ee2204da664e54c6e0e1329188127677111111368f96699938994c5531b5fbe4a084f566ab9a84f49d5982ccfb9aa751b5fa648d97227566a58b859aac295669d0919f69d5f854bed671717e409565c88c974ab2e6ba13eb3071204992eafd3b0388860c6ca29278d9572d083a7e4e304fe4da742772d9b9672cc98aa6364ed03236b724e1a74b2ce8a19662994eafdf32520e8b893a331f26e0620e4dc8447d1a6991f1dc47d1a9f4dc0d8226481274103459dc5c408815b89d4cc0c9389dc0c69d153a145329a6999bbe4329129899e26a5bcec9933e064ec9d3fc448a34093a52c9b9ac4eea31f4c995f3111024c93713e4d822ccb3754cedf22468b26ca2845adc9b4e9733b81c1c7c84949926d42f9939130509d5f3555484d95593a8c990a137936246989d4b2b781c6d7e247254bca3136c124a0839bc952f32832cdcff222ab51aa44c8a98d84dc8c265531b8393b26d1b60c841ee224f493d153b8389f1464cc94698f634d169d937074e88b4ec4392e0d68d4fb057213e37c9c3f8c12653e5fa6e37036b89d23e67aac4ea3615e4fa043aa74e30725e40d2392a0e4bc2fce3252b6a5c9d3a33d254bd562da54d2c9b8da644d87526d721369711b41a7c8d9fd3a4bc389369f07597a367f55b05671d)
(k 8 13 0x48492c5c8fa0e4dc0c207118990383936b72428189b63b049d86d165563244d93aab7c84daad8e12f0331e0e3e4c71f492863c8e5f352062a31f7cc9c63a6d321924dd433513b649564de3646e0f2726c819172ae6b196088dbe491c0d6ea71f225e066390331cab8882764703276c90ff4da5c7c98e54aad4615664aa45093749556f940c2a5922369b55b1d3226c4ecd44d93af9173031361fd92c760b5c57942535921535351c4651692cbd562372718e9b08dabce663b245493626e5e67aad3223663a856eb3))))))))
(br 126
(br 104
(br 130
(k 9 17 0x37c6c938a912aaf28ab991beca996e54d1b3fe4e4248dc9cafa7e1eea74514e5fbfe47190b3428b1669234ed8e5cc943ee4e41cfb918a329cb32de3e16f1f3ec8c9f7230a78f9f6c10af7db3c33caf91853cecde54d265bc1c10b25839358fbe45e9253aace362cd1923e48cb78ca357249c5f94f230b92dc9b4b8f654d3560c7dfe4d51917f231465b9671f0fe67907182fb20ca957850a149199e83aa4cd20e929944995245d46735f8a917ecd13249994678b71757e7359c6c8fbfc8c98267966b9b1a4463817e912e6b2b316648d42304b3418691d4952157f438d8ff266254c70c1a1bfe469b0c17f8b959d2c9e883304cfa18246476759c6e321732324612a2154f2312ac17f98e11ac106b3044dadd1b235cd2c538a76386096e8d5ccec4a91a16ea102e9cd22bf59810b2548d653b06f2fd2b357cc6e3e125639733b12363c2c598cd2143348559d7cb60e2912347d214b710a935f8c71645ba150624f414ecde0859dc94a2c66471b8391714683c7d270a1a557b232bea98bda58852821c5221c57a73ac907106b33064f1b152429234ab1c88a5aa48d217d3b13ba4a451a234aca457ab97da7c6099e33442d6566304b363891254a4ab259a1572046a9cf61ed4b4dc8c4aceca584a90b234da76b915910a66cd5f24d45caee1fc5ca7ea75959c6e3e2e53b1492b2a99688b29c4194e3e967592de831b83c3c93a3e29c276a78fa4a50a148f91f53a558e7f885092cd4e2cf12ac128433d7ea30bd60a9c4c84c93d4d5425d4450ab38d8b327a51a544b88ca4e0e4ed8253a349d94659a1572d7)
(br 124
(k 9 14 0x22e8fa0e6ba54839ae9d20e15e9cc4c27e770747d020af89a3e83ce483a7d3a17a1953a4ac4dff232726b88dc1cd74a8a713ab30ff4893f1f25a988911d68a18f5b9ca3e2444e98e755787309598a4b1b31d3f070be21c753789d5785395e9d10ac72164ebfe731391a84524950baced2a2473162850cee6a9d13b9a942c7053a14cd10a4aa866b1b8f953117232a62158f3b0a74298a48d2a2565b1b838c70c7275424a89d62ce44a91b136ff62cc4599622449ea659a286ff46d2a29c3ca1498a12974e85318ed72369510a46cce9d50cd6270f15b8b875838256721ec4bb166223e990a63da566b137f93514545c1c84845c1d1720e75a2c949ca4a9a841ce5321d46728d361442474528ce428a5d17130b7932d79282647591c4d31142b7c96724c5250959887592dbcff93c2d3a093a563f2d0953361e095aa9d63f3504ca74ca274a1554ea21e996289108b4cc3c9f4acc4255064f9224e941287479384e92a9f19e33d2a2cd7a9139c9636bf09895b9c97e87c8e0e16eff04cbfe7213a4a98b3913b354f61f2316214e992c58e28c5389da9e1e6ba153b318990745c5f8bf14e5fce5064893e4fcbf1bd0742dae9d03fa9e720b1286731341cd742b1e4ad3)
(br 136
(k 9 14 0xa732a64556365c9a62a446d32a72e61e850a92e61e42c67c6d7e9508dafc3290a832555246d4e4b4d343d728d0a755495468a2c8d555f84ea9da60b9ad8b99db4dae14e8d2f40bd4dae49da9cda8514ec52762ab3b9c93b98a5429e764c6373587c7c33e6233e820c74c93b316989531445d164619e96a5c1fe85116654c98abf18ad317225c4ccc4a9a2eb31354eb3d7e18e9933c46d14678f695316461ec4e98a9769a0e7214654972bf0c551b4daf1307b1464fb051a0cf5fa7c67a0d3a0d7a2af443d4e6b9068d21e555069d3290f35c17f133da464b95c5c8bf27c2cd7ad7a2ccc2e451918518d87b162972ccc61ecb38ba0d0a136b946c21ec125e3e26d1b5fa7c9192e26d822c4f6834a8ff14d7f85193e5392f455ea144f92e41a545157a9d029cf659a75061064f9af454ba058b19063a148b99e4ca756631d522357218a42a746792e18a992129d599c41835331d5e33cc713a972a6af25a542f52e17a67a6c97429554c4c14aae61e15e810994291a10ea92bd2ac70cf43d2a33d0a0fe87c5c3292342b3d66051aaa6b315491726acf19e879ed5e9d0b30d29733d0a25cc110acf4aae42cd31878b33f95f1b4189d2f45e93205198aa506850a94188520d66274814bb142f98213240b0441b3c34a5d5e33c23e73a2b05095ea541e497262aab052ab94f842c6c25e9560a8c4292a6784292b3163aa4428a34aae5aefb)
(br 127
(k 8 14 0x26426d9e2a69a106a94cafc9a84ace5359189caf53569c7c8f8a2ac4990cabd9183a8b1152994a8d7428a717ea925d8b41988275173134c25da60d4a1a5447c6b4c97a650654ca344ca8647391161ec97509a6d70d63d84aa7a9933d0650d36264bd4594326c2c4b73a8359144296c53a75334b9889913a57d1a57c99429ec4db04cf8dc3e6b131175f8835263616ca290a9d89841a14419393dc5c4ab3c48ccf25d7e4d923b29d56213660cbc3153e9cc8d7b19)
(k 9 14 0x41c83a26a91394c60e8996792a6446d7e1531b7d88112287a748d89cd425632236bf262a2c642345917e7512a42a0d170726213a752548541beeae09583833a74c7899d426e270f22683875928ce41cfb42a0e82b110946d7e212a2afe322cc59a751b166b98389d172911370f8984aaaa9aa444652a5ca7df6bd24631cb16982f5831b8795b03f9075987c6d6617256e8b23141b1ab24d4b1d059e4d54143d671b5f85fc8c2dc3d96ea7a292318eb718e7b5889d2e4a7246b35ed2e325153b091c649dce57a4ee6a911235e8469acd39da7e3e057a0d3a7b2465999e274c72d867a74f619e8311a284973a8cf41c8c3db4e7739898c511a5e9634704ba058b0f28a6390f5892d2e428e8f455ec6414d62a74a6a474531d32246409d43da5563390cf2cd2228c4faf44aac6254659cabc669634e53a4e4196c6854c97ab3a287b21e214a4a44bd4facc10a388ca91a48af4ab3e360a92bd067b33c20d4221532b363cd5f71723617f1b4c808332a657f1b9a831d326797b0f09d28463a6420cfeb1172bd87acc050cd566992f61e69b5c6b8cf2b66bace6a0eb4145c5999f3558893a45095e8cf2cd170d76784eb5d67351664d662b113559af6365cafe4a07526662bf0af509a62f46786759cd57f3909aafd66d70d75eae41d542699aec7898c7234b11624e4aacc51b2324a96896cfe725253f1065ed864e5c8accb458cc49390b418dafc98a462f64ad383849d7a3168284cb458ce44c9633119e48a633510a5eae4554959c923988959693f27d3112acf21eb39ab1df70b)))))
(br 107
(br 124
(k 9 14 0x6997e4086986f82a752218ea56086997e55af4b0832d861617e83d7d696981d57f0b9695909f28e776182a74e32509daae2209aca552bf8593b50c9d9ee1e071286c1829a60eecf558a19c57f0b92896aac0f6a54093a3287b5586f0a32da9448a743d8e251aae0b3b8f8ff262650654e8a37fb4c4c61eb78a354aac1c53a1c47b26aa355afe2642c4ee530f1465292785c1424e9d85afc42c8152b4e0e950a58e8a549e16216a1cd421616ff0ce3d8ae42dfe26c675589da9d8ea587887cccaaa1f3b12a5294993c2e0e09d31e770707741d4f379271dc9b18f074f82e8ea19e4e9d5fc2e4a54cff13243d0a51aac254b0a87352961e136ab14b291923e8559ed4b6182cee3e1170f1a62c33587a74439164d63e22e1ec708b42e629ebfc3783bcc5fe13b87a14a32a443cff4294a67b090f2d66f32498952274cf3526aff14143ccea59eaac4d5561d445aad3abf89a845fa3a28c37aac9fa1e8b41cbf0ab5fc9e2605fc4da687a749983dafe26ff0ff8ea1e10aff21e7fcf4275061bd2a1bd16bf89aae6222cc9294a111d50a629d192ff07b28c9ca2d7e1063294264d4e7a21e3f0eea39989722c829ec38a0aa39daae3e0a1858a16989d9c437a860a9d21682a825050b5faae4ac5)
(br 99
(k 9 13 0x11d1828d23a82a74bd24a89846d748153a945e8bd888839828d2760a274bd1494d53a236a5a77595ec164a7114a30460b4e3a8289d2a4c114e89a3a82a96327d05295255cc6361a6295573513255d062614a60c94156a94c89952cc469c1e164b42a65b312760f73b46c52d0e630f03dc3d4a2a428cc21fd52a598bee2246c8893b60c7c5e9822366152c1c2f60e29441e169360c960a951fe295118d8952f423a659898283a3423b3b42d2621516a5879313046088588a9c88a8c52e32232c1277318e832cee2285a95a620e9f0549951a4c50a4a88552c45f6274b32767dc445751a47d2527e9d90749ca52ac182ae498a0e5292d6484ac1d3115d3ac9452e4aa594826c7752c944c8672154b319a8264759486d1d4999acc41d49594a6ac12368f89ecd62620632a57f9392a419662608751960e8d04c9b47f9466226b0f32519598459bc69a04c983a14116a792f4dc3c83936d39281b5169910bae99c3b93685989138ca963a1824bd4b0b46d19042acca5a9a6a304a59dc7c8dbec3790b4999226c85a4c30a2c5ca4a8552c1e0aa1)
(br 94
(k 8 12 0x1a619e855fc744a57e2fe6b0b0ca3987348839a448517f358d9614e848acd5705102609135987dc44ff5385fc9499a262aea71d14e558fb49c146788559c4467bfce3190c185a360b3388b348c163e3fe26236206530b23705838bf2822cccf294c19ac2c5290a2acba1562ce6a9138832cd5830592a54184911134663a812268cbfd2e14d464fb3b92a971114aa949ca3b07a9855a944655669a0455c147d897bec38c4d57113fe7ec511b8288e8ab88ccc59c6e322460e25d050972a67f117d847dfe4950734e3a29497acd713fe328120a912aa5567e899f629419d2e55acc25d66559f73f8cc450a44d2525aff1a6215f71117e2328b4e90546492bed3ecf1118289155acc37882d8526548bf24afb05b48917054fc1ce2b9)
(k 9 15 0xbf4ec142768dc14fb9e869b05365fa548e92e2ac50e161169917e36bf989822373d1058dc954aa10a5928a58c889a843150252c648c8a1839193162741071314a14e8a55c8651d4853145c98aa555cc63a097284c9465160eea319d57137f87fa1e5fa54c50714581c4ca8b8788b5fae45c887899371907112a1c58b33988a531632254428e243b1626ab085106a58c92a2ad8a4a45290b3114a4298b195cbee2217f3125c8797ecf1f687811aa0afc418e642c3e631b1318dc4dfe21e9784dc3c4cafe37318590f3ec5f8ab42c5f8994dc6e1e21eab46df73188a540eb1d4b894c2c52e16ff25217f1b216ff2fa3662a19aaa4878a58c887c9531152528b9102ab42c663a14a2ad2b311722ad4b19888a9c642857e2975333e329d0a58c942ab042c654ab9157118989512a494953a85f9f4a1282954cc2c126a13a85fc6c8c8a15fc4e4a2fcab464b911943d02a142c7485b240912e9269d10ab992919254508bf4a9cc50a14c98dc1692161264ca9d13abf09149d1b4ec1446d0b102978785064a98c2c54a7b11558c110692c6e0a44438a6275236995fa54276264945fcc636264bba152712252a4f258281dd278285299d698788da52752657f2517e1568da153243d4b3185a866ab3))))
(br 125
(br 139
(br 92
(k 8 14 0x5f162315026a9fc41b3d0f09d8297a4b44b982a16aa7c94a5a12a6aca42ccfe20d9e4bc452214c1fccea514ad514a2c2976acb61e294d512ec50a34b90695095085585aa62a052e14282a456634d9e539cd3c586528884a91a6aca4206c311488304a53569f290888d5b0a5e9f2d17a52c961e20453b54355114a8a7b5502970d5b0c8c9294f8892f0ba6782acc5188133a9672651aa928cf12a970b1929aa6d4884bc145ec9425d7aa30734892ed54fafc5094a31ca9888a54085f12a7f12acf0b14450a44440a94cf39418b120aa91518896295111a298a92a0467af52219cc5878c750c6399c5298e8fa8c414953152e5998252c9d3f19)
(br 98
(k 8 12 0x12309120ccaa5324a78c99ec445057a17b41272919184f97a20d5341528912a5921065992b39214970671c67a8c92db0aa6229d123a084fc8e0a0e21c51942a7d0f5e90f2854a20c8f91942a7d0f8884e942429b4a515242acd92ab091cb6a2152a548e8207b50cfc48b2448942a515227aa14ac8e72041d8522a91525153f230e2548a929d22971064a93e17ceea588b54122b3648ac9dca3a1f4f96a4a1412853f471aa329433914aa7c3c918a759b267a27c32a9c4893f2314e509227b13eb31396a92d88a5c3d853cb44bc94cea516629e46c9b087f29c9f122970fe97acc28b114b87f21e9727d4a670af418af489ee3281)
(k 9 13 0x30452a049c9dc828794e4ee71091204a59c8c187994648c9a289d43cf65150f4b8812f58231c4fa044697a58d026552c64304912c4a63b84e97b6113548a727738838a74992950f1328294a91328912f48292992a7440a2264a14549114e90f10a83588589028352863a14a5649f420acd4892312305123114e8855e86721e91528a2a4448a14a56499632b3094a0a9d2a52258894a6a9d2a4b113e28a2cc7b55d652948af4e22a44f9469d17a1528510a92af65217a8d2155627c82a22a910a48926bd4e9c632bf28294852d8c9f3b929252b111b5168248e52915f8489dc408412466a29f0f244cab32529a92919b353892925ad517a6a89728cea2cca92acd53dcd522bfa4820c44c1222528d5a3a44609664442fb557e9f26a105aa2ce9f0f9e9110e24895258ca42c52e9d0b1a44f6ab057a0582528c14fa1ea724a3d840c44a52c6724fa1eb38ca540ea4aa4c8194813ebf4b983476a8b3828d50814288127e8a1d5222059ab39a90526a414438ee4f97f3542acc6ab05924d49aa54d52943557e4fd1c4a4816a94a9ac3c514959182568b2382840a5c8992a53c8daa102978f63396cb352ce4428b3156cd9a89196685828c16a8af0a739b1c4198242a7c6393e6752b267a24c2cd22918c7246ab9cc146685f9d483166608a0d16469f4aa644aac44f9663e929a290f66a042acc79a92a27d02514ab9c8b19de52a5928c113e57c8c49a463045492b234687d515032918e4092ab11664f9271634ad1647052829498e505291ed2a43c9f12e579ec4ba1e4f99d02a5059204c12ce8a49d452ccc18288552b2632a1)))
(br 99
(k 8 12 0x123091ce49f38c9447d3f828c92869f0a93359241cfe47190de8891b46482c1d3e9520a2766a24682a229d102a58c9230a532c2d05324fa20a652468281ee7f3d19e3367f1988a0c8587b88c3d2ab30c95289acc61e12aa53260e27d391074fcc48988529632c991883a1e64ca49492910a33d754a4fd0f6a8bfa7d0f9acc42535d4d67221c9b8789b41d3f2585819d4b070a720c9b9da8b2320e9188552a7c8d8b341c3e90742cf63e516462a694c7c42cfd238cb260aa11625e81c4854dc3c4aa0c9f9484094a9b11a5297a9f8588d214439944284aa048d21536136852550f0f119529194aa7c182654686333d0a3048710acf4aa0e221529dc8c4fe324fe0e9f09dc960e20c4fa7ea791ce60ab9)
(br 94
(k 8 13 0x1573f829619a90f94acc28f3585849c1cea31b9aa7e918294751652bf13e13f48c151127ea2c8d7e4442153e27f054a511489c567190ab82a5226c3a8e246d2948afe6a11148d7eab0c14fa1e48ca44461e4f8974a41cd23235fd4e322170f0e260a7c9a8ab25e5a24b050ee2cce63a8f633cdf295fa46929520e246124264650425e8e25d2212e9140d261621c505494e9aa918292d4bd3b23238a7c4b8e30f04ba1c854f89d0e2d548cfe22c51254390b4152e2a49325c42a6d9e4bccf5984bd453ba9855acc19d662046f4da5c4db3c4a6a292afe7e10a929ab291660a996d55199fc461e1c49193612e46d9f2924b235f8b0ca46aa0b494960e415238ca445fa3e26c96afeaa8cc453eb9)
(br 89
(k 9 14 0x109464152ab8cb24204c962972296630b085053aaccf32a963220466d145163254e62ab4a90f27d4528a5169a4ca744b99a11f41d6552ab6292d12a25e8142d5420d0a10e8533c644384a974a55590f67995731114a2a442952718c8929b4a95098a2229f24a8c8e23da452a48d110b19fe4e9112a929278ca7c2942da464f394e892a4488a329f0ceac923395cc144f4b1c660a24c819292546492a3240a8424502b9232c94290f49449cce5490b192840fe6529cceb9528549fc2867a92ce492a629e9638ca0e9f1022bb318894b0f4aca42561e43d025649d5144a84aa4cac9d48187ca4a298a51652c9858335231f11fb1a725d2522129d2e65e55636930cd3152233542c982d24588b16696112e67a6c1d66248afd3a4150b43d315544883dca51b8793e9b0a94893e2a71187cf488866d25313a932244aa91b87cc562bf4a9132c6123633263e27c42b267a13f6392c1417f274a50a43e6292c2d4335)
(k 8 14 0x20abf14a44498b557e9528a848d598892aac84c8d3136882afcd54b93d4949eb554aa1027ce24b51f4650711628c9464628a198c2c50c1429e324a8829559d9f446506a562c453a20a7121682a22950cd292c982a8485a0a564a50ce41b3622c555842c652520a324caa703a956915fa542460a41592a19491110737a4420f2921689d25226692912f0b98a8442d05488a121648e0a919c923a09590ab9ea9443a0a0cb559da4622c56a84694b292161230b9c8489070b989631230b0659886f21c3fd8edb0f94b549c97148c14968a717cbf1949dc7c4dcbc3294f6acb6aa0514d867329b42769b6a8ce83988c516333a0e33115c89491b82afc6a84dcc4d58787533452652292aa9ed569110b3a88db3e1f315fa541b5564b8c9919aa24b0512ed5668ae89f3aca442d064f819d3f5393e5f25e1ed598a866aa9)))))
(br 98
(br 131
(k 7 11 0x2050512e6497f0b13a5c8c92e6762e60a32482ae6162771d10b3790b4ba1f316aaa49d8b982825d034185825e7689d05aa0712e672a0c144652208b5fc4e831da9af44f89f509a62557e0ca64943234744bc9502139829c4495034117e69a1f3123a43cce2729ea3b5b64a853a193270c927e7a4ec99a0c8c4f8970e23292350a2e1f316a898c3c8e8a0a629f9193187a84a0845a7e62bf32636f9)
(br 137
(k 9 15 0x17eab46464c2c54d3a4649b2fd56262a55cc7423297132bf232c94e8975c81ed7ec955c445089b558a764b542654e0ea9b4b87b28c9719d560f6a764bfc326164645f9538ca744d8b78cae426d4a64902ab1360672dd7253ea6818c89d156991394c533535fd263a11940932972fcc92325f99233aae22b314e4b8ff1ff0f23a7fb4e9e07b9f9fc474ff123119fb4c1eca38e8a31ec91889114b5fe974d8b91675309748bfc0de3da5d23118c8ff0d554e474144448cb3a98d59fa457ebd0d54444967f415f8972f4a58c93d4646a97c559aabf918d52944e8bd5ca5c8893d5293fa0aac4452e29c2548240881329fd4ad30ab3567b230a72bd5719156245236aafe721727f902972ac5e902d312e59afc2f52e5994b5285ba94538beada5c3f95eb340c663a2bca525c4bafc509fe29c876a8bf55aa42dc2fc6646157194ba049ea3255acd93170c945885bfd4516e834b8c91473b106204ceab53850c745294ed313a4ee3a08b50b5422e5350a7672c9a782bea64e9aa7f9a608b5555a0c4e9fe4ec16e6598a2daa3fca994c9d99d570f1fe6a852cb3112853a1428725c4e92ea755b267a3fc23a512853a6a84b8fe750fe835591d7fc8c1031d4e9566a91d7fb4c3396b19d564c63610a4c96f317fc3d364e420e4b410e21649c9c53a4a93947533110ea7f88b55887aac51cffaaa82754a8711e43e8fe41944388f2ab4e8a593645d1c2cd1154e971d246a3c3d333106ace51d324f615667036ce556c945a857ef9)
(k 9 15 0xbf17255c1425c835c957113fc3fd4e2ad7f231fe1031d102c9ad95648c4ba7432646ab5fc5c2054a475113fd2e25e4612e8511d4ba054e25c4293b234441cc9d91a457ebd1065597a2ad922a69d192ab0ab53ab6810ce2e8815bae63a1729182833ae44097228a2063a8555cfc5c956adc5e222e41ed225151d20cc94088892240add722a4bf55cfc27d025cab655c5e462235543cb9123498dacc5242e64719277318e88ca860a25cbf20d0543c2e5162e53723051a6d2e419933b1921dc4749e8399aae220815582de32b92a2ab91c74b0a362e49799a64c6d230510643cbf464458f7054e90f12f2316f055c87b2a43dc8d5711598153a494e3b0f0b3a99ff1920b6121e2acd3166978e8ff1a65597f1d13e27d330538d446992325d661726a9fe974d9051ab233fd7e9112e559a613eab59887a3b335f86a94c48a8c5fa2c69895489ec254714faae7f115e82e43da06331d13ac90c94e9fe6a86aa0cb3106815b851592b32728e9925ba229d23a204e25bae51614d8c94220d3a6ace469c74f74b14e1ec3dafc3a93e29d929f951464c9ad9dc4f992b30f68399896a7a5328c29946c905e9c465326b2a2ce646ab1224f8ab648c909ec8daa40956530b8cf6466541cee2e15327eab310d52ac559ab39418ff2fc928e255ca398aac7fa853e27452c4ca6e62ff0bf389429285fd5c7b28e62ab8ec8c5087127aa14f852556a18ec1414f3b0ca5fa2c5ba6d3a2fd3b6a89c8bf98d5c9e95798a76535593b13b88cc6370f0e2475025843ea3a710ab9ea9429e7a9d8889daad491aa4ed5739276b885390709295573d50b25f31f)))
(br 95
(br 140
(k 9 14 0x4da1491a5494a22215258ea0a9d22248e0ab920a88a3a898b947c8e992a191aac3e8713a846cab2ec144151d389d52211b2ec15420b7509931b1923252350aad0a222829648885d2de3aa916b2de3a2dc48c6e0b494e82acba8d87b91c1417557114aacc1d56e4285c9432355846b24428fa215fe55ac41650a46992a116e25d0ab90852c8a3214be28d43678b74ba7516252a12ac888a12c5114288ed6d6e9d598a31fe22d7248d5705494599054964685548ff19e598599cc8888558a74b9a19468b166ab16351d621d491ac65220aa1246b17f858a2291559ed2b17111468155467724a679ad2219cb12450a27c5924687ac4839660e6cf25d464a444523599cc8ba4688aacf6914a8949571d4148291b4ac442a73346e0b0709b99905444ffaa84968f29122a292b11116ffa18d6cf12920b1b4984993e8513e87a5622b30ff27459aaaab3a8693fcb920f454f835a8659d94bc9674520a4cee288d54b2a4a2ce8b170b355cfd22273052f3452675517247c92acd573f8ec8ce2bd)
(k 9 15 0x42c1327d2de6250c751112a4748eb2542ab24a33cb7988cf88ae4558912ab11051aad1baa8ff87cc52a2ac2ae3a75156c950cd42a53a11711474d55c8d51d43d92f1d13535516c95091150c3aa849aa22122509ecb0c8ccf6ace52b1723a6788b1465551648aae46244a0a3f251fe91a23554a828c216a2599fd5419e718e87f91c3ca49179283890acf54c47525299473faaa4572bd0a1256be1424ad7e6a28495a9a2217a2845ed566b0b14285c5d1114928a71928a49d5431d4e845eb291c742c6ab352468e84299c33a64339d66a01fd566aa4a1592a12461ee6a1ed5588a5556b30ea4888ec7c9cacc2371d32cc53a14151c8dc764a9d13a50532d53e8a29f44e497a2a2c28c2899d16ab0973394675075488989f4c6324914c4328fb3945b554249492d0c28d9e3acc4494eaa11aa4c49132a821252d8d53d9567550ce45e9314d4ea284b13d8754e5464c458cd4bd0719a9d63622c751227b2a69f8eaa35594b0ab48855a4662cd4e5ab5513d9189933c459532a7553daae6a1d4990f68db3c91aae630f4abe45ca0a285314a4b985945236264b1a2c9446c516370528a64c2e92a125224d2382a556623a82c6d2911b1c485a46929513e22d6213e49d250b26c1c6728b48ae57a46c09759c8e8a9d0e25052251d3f1174558851c3ac8e8a9d356627d20a494ea2448bad82e8c6672728b12645a44599d68a2369f2368991b44e628b6aa844c4d5898732ccd503a9c53a6aa6c4c4e2399314e8a16aa2e4628f2529a3a99f311319f949938a8cc6472909150a62d585893d2413ea1a0a8f25153498453547526647318da55f307))
(k 9 14 0x10f32487be40838cd4d3a183251931994c1443cc92a6a108ba9c663b13020b5d5092a8b23a8799e9b6384bc94515164da8421c978795e4fa55f3232468e883106a121e4fa560a12a8115f43d431d04186564c652224cc93892a57c64d4d4305a48a0c945281e53e67cc52b0f32454c2052b5fa48aaa8a4ac8e6213f5f13f2392a85f31b0f92f523929234a853df225693258291d4a4aaa4a416932f1557c881a4abc16e52ca51b828afcc6469f508c722693a3b4964c2c7f91752897166ab18ed3889176a917166514958bc44273238bb5413697136cf698929de4633cb38caf52245c8598e4b434d2dacc95198bac42149555a3248c52c655226260b4c43c8ccf6381fccf9ec8d2d10a2cd4a22d2b198bc440d352a4667ce62ed5418c7136bd1195ebfc5eb561e16f3b33c35aac5292e67c5c25ca353af42f52e529aa182c72f44294a5eace1e30452a2cbd19e52982c769d3c5e8a3529aa22255aa4c727ea8a72bd91885354c7146bd699dc529aa21e8516ea5598d310a8d2958e05328e7e216a35512e67859a161e96d257a9b0a54085ba348505198a9552294cf638589028522e214812a4ce5ba95661ac38acd7b198e84ee62a5045a863a1072987b5425c836ac2c235168586aa6d0b50c1448e1621e8ca14a58e89cc2c5b87320c952148ec2cbb4982acc69826da70f11a69ce64648e161428d131276a19188b1029b8788b26da6a524646d3b87a32858e88d95d526770f09da168da496260c74286b64fe162c492a86773982b1c1a6296331d2930f40891c144e60a2cd0b1d43d6227c9721647e4a459dc829058791f8c90f464498df05a4a6cb348af60eb9))))))
(br 130
(br 125
(br 107
(k 9 15 0x7b62c451b304a693a96a24398a35594f8d9dc8d9564ea6c48d4648e36bf0e631636146428e3494953a21631a144fcbea35cc1c2848933c50a963617e4ec954313b2f1131b4c852b1491a365fa544e862c9e3689518a49122e60e9512f41d1b4a98a6d13226a69a545c94ac551cb44c90a314a534d467d084b1532224a1c6582294d351a0e9d90a7c8c82f97e951729f91852ca44fa74246952965248ca55c89f4ea8e4a0a12567b234842529b3689f34c9b4ec945c93b196089d87d4f43e91b199fca41367d9287328d2a62cdc46ae62212b4f146bf142cf062a7b5b93a7e37032369f851d7c2644e91946a8e722e53d465252331142cfe461358da142424a9fe4a9913ea352820d3a46c644e91aa1091c653a46ae49ea5582214952349b04da554a2548d5ca7e0ec727a2429d628971cc488e3292c25f8e29d31e4a1cca497e1cd3f23294388b952892a329f24e4d93ebf91838a7c9b67a163625450d3f38c942bc64c50e64a87331e4a62a644d9a626d2a5c87127ed318e9b9293f48e3285889251329513e7113624e92a153f1b112628854a89390a9f24ce29d13ec709d4993e274a9a7e93063909254667e9742ae60e4dc46e4ea724e50e468da54698ee838854d849891aca6ce3250933891222463a154f1960af44a5460fa42a95720714b8a551ca42154a4fb1c4b52e2f53e0bea551818d4b211265194b1942ae60e1272148c48d8e48d728d020ebb0b9488311ab98c86d90a944faf58214695206a50714b93f5294612d62a8e6e651439183157a9f9b9cc4a93752b1c4b84bd3e8d6089311a9726e91a5ea5428851fc9551ae6220cf52a6c2948d0e6bd6084f682a5089a892f4d52324af50a9f04297e5e2557e4f8bf81a8e36d1)
(br 100
(k 8 12 0x4e9276aa9c9aa4eb3044b053a66844a757e2948888329c71839f44fd2f216224fe0ecd59c6446c63c1d661aa7d2c48d9aa91147215f846e4ea2a9c4287151922bf166888c7839f4518f68394560a763246cd518f072366aafc31e0eb31aa41e769122e1fd8e45d7e0e642c6420d0a7f598bf4ed53111a68c8a8933452a3278b89f31c7f59b067a9523631e0e6a90b07d83aa53a0b38dcd4a9669070c7518c7838c760a7431e0ecd8c91b18f0718ec135446d6647c8fc6d8e3551b8b98c8d89d8383dc8d07275aaa99ea842a4734c93d5193d27a25672a312a3686d9ec45562949924448a7c5a922951b41f452a8e2f3d8d84aa8c992845189f4cc844a8539ee0654c453a4f53909f9cc0c13b3f9eaa5aac5)
(br 156
(k 9 16 0x45c81d141b606354c12962f2713a06f93a745067ed5548669c55963927354a54fc9455a3619a6094ac720e1f54a60a7e8b190d54e8a28a3488d32444ca9cfa24693c649ac94e29d4f9190e21c636cd0894291138a7552bf0c193838a4d359287d2443e923272222474983983458c84851227caf93c945892213e8329c8d9f50b19528bf41c2144192271888b1245112960f1966acc45e4aa29079d90735437b042149d304bf4513683ced3e52460a0e29637191224f9218389f4c89160c9c389221758345598b1514444714ea7c8d956215624e9aa915fa5420e8a28a8ddac49d71a2c8d2d4889e974da4a431c6c3aa168cb1cfa24aa91272475954cf425606639f5aa4b4a2c8d1910733c6099f038da2e10b1713e48c0c5395fa2b1e473d468cf2cc59a0c12691c1cd5418ce7d0638c90633cc141d664653548d8f4519e33e06305661bd234d58e914e8d512383acc1be3641c9b9181b59f5948c4ccd64a41e32c76689b4b463b348b98e4d84fc0c8dc5e4f3d0b32369f13ec74288d60c654aa10a9aca9e335564ec5492a59d3d3a2229d0a54ec860e25491aa44eacc9d935486b2631354e82e9fc97274cd55cfc25cbe2a4953fa9532224a51f49109d48a54379233292d8d8a555aa4ac94a6991b14a9d48a7d46123231421b523031234467ea96ab1462827c8360c652a14a4f98e4aa8c4a93f54b565a20e52a14528914a8489bca5638512453ea313ed53e89327e6f27c4f99eb331c67a46528b30a54d8dec783a228514f20e69a326f638914fa8c4b8933f92142c37c9d194f84da1469a0c3394f8b9fd8e1d52ac14e8c711963c1c4f94954b54485194f91963b051ab9)
(br 79
(br 170
(k 9 14 0x3145149188a748d9274e8a963af428288acc91923839072968988a9d3a24488a42a7528b312688c1c8390748d7e59c94838a724a91afe367d156505214460e2fe36895e92144424269919218390788af52a20e8d9a6a508352a344dcae49e0e0ee599123b20e67a467119e958daf5a285236222894e892c1c8d9f42451183a557a20e6f0712457b230914ea36a517a55a364ec458a464892fc225229d12e8c848c8d7ebd5c8973145112e69a941ad8e8d07183937399115ca36bd68a8c3495924d7a46449af56620659a74ac94ebd44837af449acd2a20690c9c4aa431912a46d2f1124dd0e428d5c9071dc8331c298934449e48ae4254714289bd0ce626c37a54ac9c636bd68b045c98a9282464b090c518b078fa4e2e637593785e9731b0715ec9526182a71726295291252254c5a8af64618b0317e26d2a2a57248d3b62af622d5)
(k 9 15 0x315225ec8c4a98a5ec445ca47271722e57a62d64449114a844a942469a88a549d17e8ca0ebd5c844cd45ca1248c8c5ca944857307286a8937acc458a2222ea542fa948d0e61c5728daf5a2a314549d3a1439084ba4f2183a36da24e9d24ebd22245e4e95046e4e952e94a4bd0746d1aa19e83f9073d05d9ea54a0a8a20e7a9b9374f58e4a4b6d15415ca3414591a4f433992712b458daf5a2c1212254898d844cf64e27b1b4983154683c7c4f5425cc6eb222ea725441edab913f96b1622d511b9e82756667c6e6a27aa127ad10a168c1c8d97268a8c9e890c65075c88d4f5a2c152890b1441e42b913790a36d1464274d562973258893d464295a34323e8ba46d52322965218a68c8c2e94a25485292d591a867a29462a646892a859ac6c284c59e8d15293d91c1c9a92a8c91b274d56293b5cc442854a254ba254c536851932c5354fa2553522e9a9cc5997f034ec952214aa314ac1146295a31111f4951162b55a64a42e4c591b5459a5263884a2438ace6a0e24d98a915464656462aa3236a9236089148ca5232b912224646bf51c944dda28c93f9288cc8d171726893b62cdcce1a25cc5e860fa972948cae48fa524d5239b972d151c443897e2ce3244551525194a98a5c87328c4492a46b041d9294d5234f4e24aa15a226ab317ecf09b48c8ca53064b1b2523164a2a63648d1923297a289510ad131438ae5259089d354a0ae457652d11254e9732193c1d7b63))
(br 72
(k 9 15 0x57b44c717f1714a2fd66294cd68a640a19aacd0e344de3f868d34b3129a49492567b235f8d117e17b35599354a537491a250cf59e852525c9190ba33647495989d276b95e82a67aa106f94ae5196391913b5eca5a30712a8c8638cf81cf54231c3f8de955c8952da8d19e57af433ce647d23638cf2be373d68b045c8a0ae42fe3f3d2e820ea99ec7d27054cf5425cca4de524639295452a5e837a85533d91b54a89074a8710bd8fa54cd8c8b32a4519aa971375ea066f1667f22eaf6285b63f3b5cc445992a2cc5997e2e69a952e8b32a437a22953e85d2945495e6ab144b95e67acc26aa0a5636559aabf3689a93593accc70de678b33f97f034e82acdabf0bf8d9562833f6aaa46794ac705fcd50a83acd9a1aa971aa6f13aaf12e25d5e67acc4b9074384dcfcde67ae42aeb2919230ce4bced41819238b8ab1124a9513890b1b4a66a274b9354ab9fafd7b2511a444ab2e4d59f8d5668cd19b352965493542c444e88cb36930707f4eb0566274a53351924a26b2566accb78fa445521bdaa95182b9638a929467ae42757e2751b4958aa305fa54ae254da1bc7b62c44274b23692ac112a2a58a5cb560623238c448cb045792e55c94355120af88a0f193889dc449db552a0e3594ec46ce33526a9dc0c1c5ab3f92afc2764a388a4a071b2069d5186f0da97246a36ab146793f88892a5d46246bf22292a5c4db3daab95e8a9126b3106a51728da8c2951a4ed7a2959b070a3468735eb05a355)
(k 7 11 0x49d26c11235385593ac52e6222760e445aaa911b9184ec44f62a5aa8389d608c15cb1c14a48d3b5f3f8cf46c4653a6289d549ee22334a909d8c92a67a145153a7183848e7e93a7582b30fe162952941fccf429f442a36222c458a148d3344b90aa58388da4ea509ba46cf52a3582d1))))))
(br 131
(br 104
(k 9 14 0x2528da942c50a222b716e67a154a7d1526090a2c4853991b2233b63a342be46284de4a4855291b0a585a77295bb342a58e314b7296362154d3e8c10bf8da8a732de53552c74685fa8ca55e85488d538428e3495fc8c1c5524ed1b539bc4298ea510b949498d88363add9a0a594a3233cbf8da344951f48d8e235722bca09bc5783b54966bf8dd34529668d8b35caf44b8a9106b7378b72cd7ecdb1a445ba466388d2f4cd0c588dc49992db888d0b76697b55a2c8d16234cd2f433652639ac888c74697a252b766d5676565270fa5e89126450a159a1f43790a8d334e7291521f4b393ae42846f3e95948c9d9ad1a2859ac7858c52827d16e2dcfa4650b5e91a8525a1bc833e96d46aa46292a4285f885418df6d3e9415b4b946838a565a28659dc4aac8d7b2723292841a94c6284a74693259d4958c5390659dc56ecd8da7c19a6b998a7638a9ccc5097a52854ccd4334d651611aa512d549bc46adc20d525e86f1428525aa946d6414e92cd8d8b90a94697b1b2da31ebb11182a495daa8a5b68a514a1bca5b69f442899216da8d3355207d4beba8d3356f290a92dcfa235422e68662cb6770f1115894a5c8a298e7b9188d0e32731c25c85468a393ae6761328b3047313e60852c850ab904686f90a165e9db1e1618a469cc9d91a850918de71304854f8bf51c9e36d7)
(br 92
(k 9 16 0x1594745261e8ececa0a228e93a9b0a18e84e5431d8cc2c4e44ba331d858712dc2dd3a246469b14e4f96a24c5d4296f1b09f4e96e272d74750b0ba4acc879ae1370f9989f26c5f8b67d1371f222c50e2d79d89f2828cc76164743ea8662c4427cb627e4624d7e13f6735cde5053d4e61f1b0bf2145f9c672273198e91122244672716ba2ea643d1d1c48d939096858e88b1a68587ac40dea94f92e2d916215364e50fa1838a2c38a6e3e25d669109724d6227445a7ce2d7a4af42de1e466724e49cd146996e8cc764627c8cce4306b30f09f9e89fa2a3a23e910ea46a8693234d8a0a92854e4a9106b723a11b491239ca3a87d74a95095d2a63e9b9d9192325bd241bc63296325bce44188d4892d47542a98d842c742a63b190de9c8858e87d2853e0de9327c1bd26856bd2616c71529c9ae4e6662f5392870f1a662c764643c93ac618a8d2f6733317a18a8d2f67287859d263b234d88e9ae8b08d274d52dd1613ab75987d2753e7317a4a89b2de3a6ba145e8fa0df6b252b7295598787d18b4114b378eaa48e852c64c5a08c51854e1bd7b398d8628c6529f48d0c7509662548b2cd069d2f41f6721f44bb145986f62a748dac94517b614964e9f14f9c856cfa629673fb695f2fd231aa3e9420ba9759cfe931d17a564934e86392a9d60891a549197a9724c22cc2a542b5e1721)
(br 98
(k 8 12 0x27caca3a8b13e45925476764e616f908cc2d524750f5e923475f2652c2a09272450f2773988892c6464ab2a117b611619d91d85d04192a9998a99dc467e35c92a72710c9aca3aa17c8d73244f95b4dd933314e474d72c29fad84fd64459371d9bc8c4a8e2116d79284fa8c9ca7f27b0c2e429d0919c6722968247419b6138943390a52dd3e294b787d05f2505370b7879926b838933378e9cc87838933378e93764aa4324fa2f44da748dac88d528a58ece6431b23aa08de648aca2c9b4ee2213e5d1bc4fa1e27c4593b4da467f115e8bd13e649f42475b1531b4fd644feb622d1b9bc764222c91cec8da76556469f13b8f87b9189590b25f2d5)
(br 107
(k 8 13 0x5ae462ce16950a52f4b324225a957c97a9b9184aa4aa50e226443b04714aaf67612d574e2952921c4c14ac844c98252be44a8e2bd85ca44a8952f4b317a34df35b0279c5215e84f7c8216f74959a6e4649493a5428d3627c3797e4fc964ef99d827e467125e1ce46b324a49491a559e1664fc964f2124609e5993f2792be6169d1221ed3a42c85a74e6324a1c8d0a038a746f9c89b224710de9542d257a1669d123a4a552510a27438af6731990c6c8da4627c6f8589ca16b1295a60710e27d97c2c9cc6e324ed1b0858dc644954a8d89f91a6c4953e4854997c2d424e51b27aa4c8c52a3627e469b136d309f918429be764944f8df4997c2d2ac7)
(k 9 14 0x13b42c566669d89546617291195893b8889742c9b22d429d15b4e90f50a324e68a56d5546d0b8e92923292a748ec6d52274276372508d9cd1a26c4b6b291d6c42c6daaa14f8d52744ea6d0b08d9f49d9c891c6c5093b0b4fd152b2113e46d1da08d54889cd162244469a7e910714f923494a90b2431b2242448f89f35a253a23e71486360e29f245ab5b07d23e714f93b525229592885a147109f4750a2169f2451d38a7438866d4d222426f24e499c53f1b8caf448d414e91f49ca8923236a8163373ec2c244b13ec6c2a4912d63647c1c4de9191d5b9f53a245ab5b9290b2731b2ab2321e4993d0712452e9b2a64664cec6489f9191f92c9d2a1279ea543891b42e721c445c8e7a19c93a4445c764a9d11f4b9365ba163249f93b5542f913a648733257e4444eaa4b72731945842b3c2f4cd8c87d2f4cd92ca48790f5b97e67a742861ec74d8a10e6bf1494653a63c7463b243482fccf4ed54b74668a1214ecbcb726e63c663a8b0675f89f244cd21e3357ea49965225c19d0a1f29138afccf4e8850a592b34a163a6e461f24192a8513a669c44ea3a058c8e73454ad2427eae99ac9948cf9b8851c4a4ce68a10638cfd378ec6490a4e3e5210afc853b2713a94d3e728ec96161533d192668950bf49a46715ec642c4a119e5053993a548eb064af913a17b398c8cf92c8419289192710cf4e8c966a84a62165ba7266a868a2724f6c69d272bd2465b94f64b363224c274bd9cc8c0aea963894aa50ec94ad2636b3)))))
(br 107
(br 146
(br 96
(k 8 12 0x1f210b1b688699428563a94287292071b31d4a9507146c52ae606639f31d1423e446d370331c9b837a4281a6e36216931a69b63b454a50c73276a19a61a30bae93b1a69381ca4529232233b42d26c7135a1c6d2a6d2160851fe12952949b3290b0dad11325293b42d2a6512a489c6521c40b29369a558e29c91a7c4aad42554e1b5366f8daf44ece24ed1b939a62e4a1859031670b1396393b81a7ed30ceaccd4ca4d48dc9c2452a276c75cb4c1bc934a897a5c7f24d670ba79353e47f34e7a1c49a90b49acc4dd2f8594f8db1cbd8c84f40c1bce2bd0a13d926b309338942c70713da863786f49a55369d)
(k 9 16 0x36ac4b513b81a9491a0640e76bd12d2fd234a8710e29148d7aab123247034a90352b1c12a4fd7aab069cfd7a68ae469b1e76156bd17ac71a6d19185e99429676c724e9b8d39f8d39dae606162953444894268927156a697f6b0d19edde6ab30bf43d66284b19aa0626cb10774f8b91dd7e715e8a8afc4faf5a3232dea785fc2c9b1c57a6890b49e060e25c943599085e9c458b444ea866acf06d9a9191dc9b90836a842ce579ea0da2a58da145e966458bd8589512e45af4ca14303142f912359a06b50d31434310384afcda294fa9509b42cfa3282fcd33696a571cce2bd9489f094afd6185acc3e682b08a590b1442d035f84fc8d0306585acec22fd370bf8197a4f85fc2d6761939c53a1426d2924a84e9c66a2474985acc8894a85c84246768594a122bf91be5560a797e3bd25218584e9c4a12d6bf9aacc26d355984f90abf5e84dafe07230a181a42a58d86d12384cb47d1a653ce29d21627c9526da6bd1a62acd34a88b42c3e8da9b50a958e22c2ce16730a536839b4c971957b2917e59a460a6a1506571954b1b0851b41b536d352b1da29917217252a7c52b1c6289752b442ad3e0bf4e9744d9a2a58fbe676095909a2cf2963618a911423b93ef90856987b296324db1c314974a94a2e4c746d0ad1918b52944b91b5f8b95a8d12e54a14b1b2e58a5d0e2588f933d2350c745a87f4649b52852c6c4bae58a7d038995191f252a6ebe3151926e46254244e24a93545be44d636cf5fa7606a3))
(k 9 14 0x48c2967721246c713b528c791b445eaba9a8892cc44b4c5087d4ac8e92116bd2772162862a5c4a6ba9a994918a569b1da2991565f98a6892111a2eb44ada6e5fc0d123152726f035282d4a550cd44a943031124d5674909ec0d124854ac517e234bfa696652b453240d4914329abf4a95b50cd4275425cc849a9355986f2354a1bcbf14a8da6b450b1b16617ca71ec39a657a18f3b26b1b17a59d0d2a25469af463a8d724ed1b1464b94a4ed1ba6c844b81c516ab3daf58a0f6294b945d6c31d37230a728ca532842b4d8e117431a693a8d733b1464d4c53985bd7f2111a5fcd50a5364f1b68c4426e3a26d3a31d1a40cb309b9b84ba6d4ebd09f31d1a40cf931d36a12d63e4c79d855244a554c37c0e3646d3f2373513af9a1a567a0a369b1d032768dc85721a65d1b4a6a7b431214d863972d3a691b1a6c70feb99ea949b82fb1d465ca343fcd3358b329cf61a681bfd3627c8d1366f8daf5a2c126a6490629c5e9a2b926a68a0d4a09d5facc7fb1c2e2a19e93a9f0ff4191ad12a22fcffa4af64612238c0c63967494d44e8a7529732108352b469a172bd24e294bd22e6f031572326a106a5688a548d7b1b14a3e8c5818a56388d14e25d06a56884d9567129d7a7b888d117e6889b63c8cb5852cdc5726ec588c0c274a54d53e6388d295a20cf5fd5c33d7f4f4de071b518712e414d0b26d261068d2766a2e49d90a7c8d9721262c6475d48453cd53ab327a8e81c5274b1730b0e2379071b4e8b909b46c8350cd51ac712246d0646c831728da167a1c49ba84b905ca7e368346b44a58651664fa24379121bc7f214ca9b9b846ca29f13746d43b389348c8da06ffa8a6ce2126a1d2d1b53af58319))
(br 104
(br 143
(k 9 14 0x3e4a514a46a9cb311b4692546d7aa314a14f4d468a5a36b318e9b11aa766adc14ea59e84dcdcb94686b26cb35eb040bf5e99b2931e4a31c2e8b95ec95463fc46b1cb914a2cce62358e5ccf49d8b3399febd6085b11a7b0f6b31729b5b8a69f22f582af0fe5b8de9b2cc5b94d3d8cd7c8b759afe37630b79989930411a5f4299ab7918ff18e28c16c9746add7206b4699ab77fccc16e9b638b75c8c10cd09935a366ab77fc8eb61ccc72642967a286b94688d136ff5eb0429e46122b329e8a26d8e0be8d1235251a6b11aa77f830523359368d5cade962dc5193d235826b26cd30e65caf42f58217a6b5185c98e8d0c79294ecd5bd56761f26094e2648559af42ddf259b345287760a344dd4a4c96e1cd82a10c52967a9683bb051a14a59a14b76696c428a726d4a2f4cd7c93d23453936bd609bc5490a6686f10a6696eb6598bd254cd7cafe369f0cd31e464d5430b9a1a14639ee224ecc727a50d1a0d73b3fae56e26c5b88d3db1ca1ae4bd6084c90a9b17a10aa726d9af9136c103f93e5fd657a66ace370f)
(k 9 13 0x7fb354d30491c44429822dc9194a853051a294b3142529668566c6c2fc2a4a15357e528bf59a1636234cd29c949fe8d8715352ebf12931d1b66acd6e166bd13659d8d82910bf22c7fa469b2cca3888a50736687fd6d4aa707f9728d1fecd91afc336525cacd6e52c1ff434697a9b42d823042f441a6ea54288d2f5829b028a850a1428552982a719a3345e9450a67afc0fa834285397e855e849eaa284912f6c68566ace369f0b3528bf2ccba26cb32fcda19e37ae4214733154628d72bf236b35e8284b38dafd9a31d1b14246e8659a943157e10b1b5997425c732157e2e45f90b1b59af49185f966859498e0f29b2fc1dd0ab38db353e14ac12dc3066e63890a9636830cf1bd7259838a8d7e236c117e166739b859afe36854faf45f85ec8c53936a50a234acd3e24493c6cc75bb36aa3049f9834f21626f4b46d4e31c4b9532d18e6d4d92f1fd66a5236c526e5ca3646ca1ae5360858d973433157e217292e442c6d66bd10b5f8b759a6e216b3638b38db361f25))
(br 140
(k 9 16 0xb347c4a91b274cd548cd5997b2720645d0355a374f09fb2552ff1162a556152c988a3640c8d9721854b4f2445ea071d23aff4d82f5727fa6c7f9ec2a5931b53a8c4d8ff1722e53620e371f122245724ea36a74f86693a525231b2229084548ae566b717a4f8a909faaaf4de9a850ce43353e5ed55fe6480a26faaaa47fa7c4ab24549ee9a164a112a4f87d7fc84668c927cfa2748d33543030ab4883e9453ebd9195f0f65ece44d5235e99a911262c693af6469f19ac95989b5ac81a675b17a4fa6627cc9818bd8da2446d2a5ea4f2312a4f89f4e8489936b5585ea55553249f8dacc5492346d7a0cd1f5fea9236952f672255927b8883fd123fd1b48b143250a2348ba767223492a744dcff53d3b3924b1d0894eb26068b1425c8a14e819e9daac0d22156819749d64a541fe753e8ab3fd1a1f48d4891b31592284c54963aa92862828887d0d68933d229d222b9ad93348d5b13acf5582e49d9cd6d43858911fe93a24cf8da7c349254e4a21729f8889d234cf0d64951b2899e9f474e218a771f4254719c9371c6235112333e728b18a2e49da1c9522bd518a299b1b23619b4916a235635b91bfcb91221c52e1225d325129d04b86b44a7440d120fa8b19a4e9ae46ff12e1124bc7d3ab9ad8448e29d1224eae6162749ab34ababe486cf238da7c50e16139adc8dfe4cc4fc8c8b23b0b5c8336aa891fe93c8e36a912946d9a1d49f4741d45d928e2914eacd6ebf)
(k 9 14 0xfa4eaa4bd1fe2cd3a910bf5593a4583b97f4d1fe9fcf49d54854aad66c921e5052117a59a453a28491c3caba7d560b3559369f0a1a49172cca91525ebfea31d13a13e4bacca8a427755b265e2cc2ccb64d8972cd569f08b4e9212a5570f1fe4f55626b614eb26222cc9f0a752966295357cc3c5f9125292d4f566c98da641f55246c3da36bf26d7a46c4ec9606495111571b088a25568dafd3e45ca4aa3031565ea2e7c8b5a4650aae07258e848d03559dc2a4bf558a99e93b1107b3e57f1b64a8c4f96645a760bfa4a4521818c93e448acc4891629e769f19303b08c91369f7f89f1370312e48916242794dacd722fc6694a296429f0bf3264e668cda4a42b31665f93d2fd3e64c0c9289d3366aa0be636b70a9a8a22a0848a3aa9a4a2e2a31d4de0627cc94746493f2109b48af5034b91d2dc2ad3ba8b241f44dae52f2112232455a7c4d8da91a8a4303a688ed442fc9b48d2464c5c4dc9f4f6c25544da44c9044aacee4dc76a3039193b0a39da7d032065e853c745aceec92768ea0d527b13e40d230a391a7c91a06c93b8a35f83faa506ab0bd142a98e8918a31ecdea91519196f034891148cb74fa6e7e1b47d06113355a768d9c4a1ac8895b9092853d91a7c0faa72de829ec3c4e8a10fb519eb25f2d5))))))
(br 124
(br 98
(br 131
(k 9 14 0xb52461329f1d662bf09f9192314a13f23a2c85021932313e64ad640c866e1235fa7c28321698a191b5c246854d9119dc3c2bf2148eb64c49bc4676c94ecf46990b28e99236bd4ed7e34c9dafca6a0451d7f1b3a9412f408b1acba52cde7aa11413e9451f50227e814ead40e73b09722d3a4ece723a292311622ce640ced0b9b84099c8b12a738dafd3e14240afc27ca1146bf9185f1bc45afda69d6bc944b94222e26539230de43b4c42a9eb643c4bafc64a9e76222445033b14229cb52849d932bf40c8c294b5136a740b4e8a48424298d7da687c4c87cec193112be53ab7219ea7698c8d3a10b6b03795e5fdae8a8b17e5793e27c75264bd458bf27d3723102204d62bc1ec3cbf3190f2bc4468abf458bf2d4c94c481102a14fcee6e1369f48c5793eb515e2047126e854fb244c4a70f13e4c9161428b2c83ca647b14275132814dafe371d125699425f8972855e0a73b2f44ee46a12d2a092e554a145afd3e13189845cc6773d878a725429c958dcc414b21ad83b23e6324e9f9dcf592d5)
(br 146
(k 8 13 0x2acd30bd8584ea8c992ae26bf2ba1c4d15e86ac4c46c51b5626bfa39d446e6e69852a751b356262dc46d3a9915ed55f84cb4417e9968d043682be26d54ea867246c89a1288b5485a227daaa0c4c9462d49dafd3a4ec9da06bf285aa2d4bf8d8bd46c2fd3a9908921271446aaa0942d52465fa8d562f41a65d2f62285cdc146bd5fc6c69931514a35fa75a29f2069ba36246991232757ea355903146ab13a2fe362fd57135093727f4528a1c4514eafcd3102b502cd2e2647cbf9d8aaab31f13238afe46ab88c741cd2e519a6284a35f84fb4c69942142675fa64a39b8d109f2990b68b4c20e1635916bf03dc8da2699035fa8d3a47c9f0a0a2e2627646bf2462fe26a3276858994fda6a08a9918a95fc4556d7)
(br 137
(k 9 16 0x47468871345415f87b2bcbf5084ed7ea164a74192898e8af35e7a1943f9129d2f57eab1fe13b353fe1e1fe2153b3d6490f2fca127ac90995f993450815f90f508a1205929d9cadc5f9234c5064e42c97910f6d4497ec91322656a52d56cd9a82a49d2657e3fda6204ffaa95555a0c204ff6983fcfaa35f8144de47cff32a149183f9b9fe3d9b556d714b297177f87b22c54cec5bd2d3a14a7b0f651a7556c99e89b2a4a708322d7e990fe2657ea30a2a653b3282dca925cca995f8a72fda65556a810a24fd4532851132655f8bf6996a1ec2c9128764a74448856981ee96bf17e4db4d3234d7aff0fe0b34b3d838a74b4aaa5aa048928c52dfe9915353e72a596a35d92aaa14560a28508b378fe5187f2ccc93da243da04538ce3f97e52dfe99beaae3b111395f8bf4e44c90b0f15e5fb242bd6a1a283878995fb366a2bca1137a787f4dad44e55e2dc43a169ec914f1563fa6d3226cb72a24da9c449367f42c3c5b845aa54626cb6a225088b98d2d32bf8ec6c2f5562727f29da613a5ed1c4c97a4e943395f8116b7448319566f20c90a628b5fa7592294a734cbf2ac9c898afe1e2ac890819d88955afd929d9a855afc549114c696aa89922ed32aca19ca0c0c73141852c84639d82dd065f8ca50cc51648d5755c3c5789551835a1d52146b7428b72bcbf458a73e8692ac35916b710640abc348fa40a9c55834ce516bf4eb267ad5)
(k 8 16 0x7f95689264549337f8513253b48d56858ec444dc4757eab8191d17e2fd238e99222c9b87a740b5a6a6d3e64931193338ebfd6e27cd7153419369dc3c43c9f35e76bf16b6b93251a82878d71eca39d96b1eca32d6cd2f43d946a591aac7f94b0f73b4e96b1ec51a74a555b248786bcdc4e99a2d6870f0a74f4a35593ac99dcd42d69f26e144c9b5a147b0eea35585f947532ac49d47379d85667a9d17a4c947371595467a20438a8ca8a16aaab91c76220853c96b0f17ec913e16ebf64814f6f429533187a742168227d6a4e5555f8b513644a0c4cafe1ecd8d844509aaa0c9d9412135555941147555f9429f17e2fc438c64f53ea79d8a6a0cbf8d8530febf09d8da0d570f0ab81887cecab22455afd3a2fd0f4849da3731a694b2ac2a49f10a6388a2f3b9eb25ab1f))))
(br 104
(k 7 11 0x11b13b5157e1af3b46e4e09d6ba56161ae651ae9d69c1c6b8fe275361d449ce24d8a3276169f09d4c94342c9b51a4483885a7532d75f90713a9b146bf27c52897294ca2169f399074eb5da72509920e6a23f355f84dd151f2fc46d3b9ac3e2243c2457e29494a373587c4d6e16ebf14521e9538a16244a55bcb60ecd)
(br 107
(k 7 10 0xc94c4c10a9558c92ae6311031e7691a6c4098ed350c1c136b109b63b05a622683b4d43250d325d624c8e234c559ec8541c83a567a4b4951624de222be9b42d826521626cf648ce2ab095195321949d1234ec1c9b9571138afc4f90b17f119b84fc2c4db044dc1d8e13b07145294ca4eb052a136c144c4f89d5fc2c5498e22c9b4ec1c549364f9571138b4e4abd)
(br 131
(k 9 14 0x9f4d91b5ba8426c92c2d2ebd04c61699509272a52a11b98aa48793e9b8e846d9ea911b4fa6c6099e25c8549d3f0b92ad46490b0852dca533e370f324b59888721ecf21e64a1443d2e649c52acd28a93aaa4ed0b27685a7454c6e6255426ea99d85baa637318e89742cd32a442d2e548d3236a92deaa831365491b5b90b26d2a2dd429f0a9989624489b2dd2734d431d9294512249e92950fa388710fa26d0b59cdcca1233a90b59a3e714e851e425890348a6c2c4913eaa40dea9aaa3e49d66718dc957a514a28fa2a49d388b716e9d0e2a9328b72647d5acc440a6288891cc511205324c42233b8790f264bd919933d26e8dcb4e295668bd47c13ebd9189b9dcb4669454e88b5a89910b64a74b5282aa96b453ecc46993612eb54189d2f5222ab030b4a6293c6d6e2ab034d9f45ba4e55606714fc9449ce24d86993691093cecc6c9538aac2d5e9513e04f4da7e4a28f254e89721e8b1229b252b734c4ed234f993279e90b5653113b42e635d27685a5c8d9932796a85aabf)
(k 8 12 0x813a9f43aa74102753ed544c942132a896e651f6221432916e9d20654c6e4b1d12946ca328b11155389d41c49d4c9551f47151a464abd10f9a91d4d66226a2467b9ea5622045939116c94ed14ca1f56b315bb3432448992cd9a84c95741193110cd878a5a4f41488a32ad92959e84f5929d06498d3a18c6d5396acd0c94e94126a85d542447155b259a951412d68eaa8af16e9d648a72bc48a64a0a7422d6ec99e9f662254a5cc4282919387524531a59f44e89d48841a744ea463e0fa9d98ce426cfa1123e8e2915ed564a1463392913731489934509b5193933a1f5d08b989390c6c94c66a1267519c26cea339174792a740ce8b8788b1169d1167d489352dc3d9572764cf542d5)))))
(br 136
(br 98
(br 104
(k 9 16 0xa74dca9a329ba5c53a6ed311a1031311b373192d15396c4d374c89d205075eafc4c84ba65522044fd2f4b97e995987f17d4afb052a3425c7b4cb366a2367a19a69cd53d10246cb75285f1fc4da6abf4ccb67214a4d3344ccdc3d9321ee5aaaa764a2cc2bd3a8d8a6a2f35335fe7b13622f4546cff52ade3213f1fd32a927e3facc25d024eabdf6830ff3356e1cc4dcff2f91728d4b1924696c1d1a0bd59d0cb724641a2c0bf2d83ced2e11a5ed149ba9646a6b7108da6a761c57b5508dcc5453fe9a8b817e8a855ec645e902505195553b2526e2169dcde5a22c408e73ba2c1d7e14e5ea144da760e34b14f3b9ec7c4c8bf29c5e9c53b2569846ce4b38bf1b08d5ec24276433b14a276133505ecdce64089d2f6120e6992721ce6ea39dcb42949a0e699294fa1cd1a2142254aa32653a03397c7142a741471f4ba46735ed15f69f0975394a4c452a62994e8b32957a23459a149dc7cfb6695326d3b46c9b9fe8dc642f56625d3f4cbee7a236b729e9d8a9a5c83a7c25d4a59d3df699968992f42f50a42d329d92c3c4f4ba1a52a1cd1a07b96c6d321a64ba642774540a367fa354e10f3d0ff69d342367fafcd3a685fa8e5a690519e89746e5a995488b28a7fa5c8da8c25e7a1f71b96a654a12e992368510a1ed2ea708b698811947b4ba957ad7)
(br 129
(br 125
(k 8 12 0x1568ba7e5f85f11aa797cf45542f91753c653a232a546cd4538aa994aaa34a293b9ea4a97978495aabd13a4f55597a9cde2a440932a70811ee2eb33f81be4692af492cec2653a469ab395fa442acb313aa72fe6ac92469b8bf8d93f12ebf9a84b96a5ccfe4ad713a41eda08941eab2f113375e92f0674d846af513372368bc666a16683a9c55855a34e22ad4e2352b5106aaf6468b8991aa4eaf65e5f24217a71254a791a5f3b9e89d85ea74d59f94c4667e6727e144b59dc1c2e67e9ba76d704aa76764de9a06d6a9f489156855ed564a9f)
(k 9 15 0xcd5597a9f28c548214ce975e86755d3c3249b972ab1ecfe25c33aac559ecb79f93eb313a559277f8172bd469574f2a6559ff1d338b753c4bbfd2227455c75921368d2ac46add3ea70b34897105118e9a8b9455ed6d3e6489d2a6813fcab8e8b897a274bdada7c28839a5d7a9109bab6894eb244e9fe55c754623a811fe4d434c5c634e89f475035b5bafc11a4ec65566987d2329d2357e17a9734c5e966102970debdaaafd220fe990518f6975e8b328c539667b0a7409666755c643fd2e53b4c13a4ca2c5ba6c31932a32ad1216e813fd2e59afe3a14e2b71953d3a1129d5fcd45384e93255a2d7f1d64c4c19c912de321253daf41bd3fa683397c4d89b9f9bd7b194b96a4bc26536a7698d56480d73b289325557a8d17b1913b266aeb53253e27467244c928c2f53a409aa9f12218c991aabd4f85e933238ea2c9991d08127c6f5ed56469b2728e992234bd23a8113ed5aaced7f0713f6991d8c856d473d9b88d13d9bad48eb244d93e3db4c4b91b205524f93751afe7629c2d60e8ca0491a32555195fc6c1457e6496a5387351cdc8da6e8cbfe9a4949ea4b23125a6a7b374c85393e2e4539ed2f1912e4d93ed31164b8734fafd7ad7))
(br 139
(k 9 15 0x52902b71ec214834f9935b0f6ab28a4e8b75c8c9ad8cd1ed56b314328ca296f4b0d2318c935d6d3a7f8326b6a31ed56bf13a5c94b6a93b48d561eca5234bf296d346522040adcb74b11a5a9a65fcec9184967f23299319787751aad3e0959d9169d0a34a93da5b549a8a352d3b48e7aab64c7c8c892afd191412357f6d0859184e956858c85bafc7f97e973d4184197f2d0b94b9a68c97e2332d514464f69d25ab92465fb55074b26a0f7199e93596829e7e599fcceab9c895296152a5a335b4ecd452dfe10ea96a85f2fc2f85f5797ed54595719c5fa8d573d05f2fd167f8a917e8b6a8bf29d572d64c4c465222d4a6a34bd3341227b28e322cc52a5c52aa6c29d04d4ecd24e497a2a263250f5290f66aac52c6e6a21ea529e514f719172418cf139685998c29ccaa510625ca92bc4ca94a2a9e7228b3f2953e53e1e811665284f97e2fd1c54b26b62d52a0f6a519345539234e4c989a740fe679c92f46ca34f8892cc6d295924ee1eab9e866a74b9464548ab4b85ca5d460d32f5128ca74a2a9a5eaad0a9f0be164fe0812f68a8550ca34f97f4743e4a13d4d53e8513ea91562454e2f5461b53e2c32529f3d54cfc6497e27aa93f92d5153f230913192510f20c9196d3c489614fd167e970a93f88312a92a449ec3d2e12d52e773d4fa95aafb)
(br 144
(k 9 15 0xbd5f96a810bd4b94ab912d9790f1ee9a9f8a952aac17e55c6eaa2d541059aac59afe37554f8a6855974a59e8d30f6ab5ed042fe37556b89d8bf55db48dd34083a6957554de361166a9463da96773d64859822d0ad7a6c6c9a84b98c649aa5ba967b3b87c7c2357e13255a6e1ee473d2da9ece45f8d54387b3555755418ab14f4bcb4d30895489745afc418974d8b52f93b264ab5f97a0f655d55533f059548830fe9b15e5f09d354bebf45c8c3396e5a94f558bd0be995face3a16a4ed727fa5cab0b93fda65a9568915228ca922d32558ab5eafdae22cb315245966bf0b215659548295aa4e956591051659cf42fd464b85fa74ab458ab59a2593130d727c9d5a84ca7c6b93ebd5f91d35da629a9d3559204bc4e3a6ba0464a7425592d53d88ea1eadd048795b4f9af2d09d4c896a74d55eafc4e5135f8712e4590e25ca7e4687a3413e8e9ae8143932b50bf4be3a878812e5aed34592d28a8d1238ea1e9d0634688d5eae4d54d896a5c4cafcb534c57af44b52e699cc4953e5563a64a745a9a627cd796ae42feaa64b5617070812acf65553d23672172871525994f5596a4091a2ac1ea557a850638389d2ae7e25d4a21d2d13a39c25669987846a1d4d2f42d69a5349eaacb52e84f557094683091b630c3555ea145353da089713a5f2fd072251a504d35284a90a46d8c4a8c3555ea8c839094d4614b8a2a129723697acd073192d25a4267aab28a596129d9fa653e2aa4f85c87b40a5d6b4d14a3985d06f54a9556294510fab540cf44b89f4c838a65532d044aac48d3f5593f55428216aa810f6ab2e52ebd6b88d17e44a744a84f8995994b1b1333713f3b3984ca769f2a53a166449746d152a555cf592fb)
(br 154
(br 89
(k 8 13 0x2fc8e9924faad0f09f5aa1e5ad7e1b5931b11b2e853c6cd228a4766f0b05d4fc6cc620440a5cc943819c9f34a74408a72af0b2ec7434b3556514ab2fd7a2f49299a5397eab0832fe9a5597b1b3d885204a514acd17e9d5bc64438812f4994b825e3a995a857c6d920ca408339228b20d3a99132388f6bd5f864c7c7f14e2a73f3f99c338cd3d864a147ebf55c4c4493a10eaf419221566d648cd0d22d50264d34669021364f99c4fafcd264aac1570f27cce1029128a9f5faf50a19cbf12f3390f3257e8512584a7d32fb)
(k 9 16 0x2fc9b94e25c895f853c6e9a6314e8707f93951afd12ab0ff2056a5f89b97f1b4ed464dcd325c40afd321b492a6e8ca5a9755b5c4184ea257e4d8970c65f841d05aa89558c92fc468cd20e325a8a76497f4d0add0431bfd12ab8d95521e4b8c952cf48799269a24559aa9b146489a61cd2ebf9dc7c559aa10aab244d34489928a25a7784aac0ee7122556d54b94d4ec4b676d552bec858bf8d8a71febf14737319370c998c6d0e11d2e8f6bf5582fda68c85fa7516354ff4d95b27cc92fc87a6c8355ccc8c96a4c4836497e225571b11d5557e5a45f9475569845d0c5305d4494b1b8786d13a5594c53994bf64cee3e0e31d2246d2167f9561925f97c6d8dcc464a5a34c3baad46a56b9373545fa5a52e32ff0d75a937355a64dc692048d9ed7e15e631ec6f2fd933b1373fd2e23a668c94eafe6299102325aa25c298f6d33253a872324484bc74518f6a5334b2ab8986d0d59689db54da910994e8991ae53e1eab1464f90f146d727ec33b96a948d8970c65283890653cee7f614cb35f6a906bccc8e9af3713b55a36215370f038d563626d3b4b8f6bf07b5f8ab3b83dcec9dcfc3da9536d38f86b97e9f2aca29229709b4894aa31ae8f91d246668d9ee322249716f4e9aa7f97c232aaaacf617e5f51cfc5f92e9114e5293f27e5f9ed56d78986aa442a57e578ab6b9ec6b952578a928a84a153e8921e35e8a27a8d2b68526497a4a89848a2a8c8112a26cdad548a5c4b877518d73da95f6bd))
(br 159
(br 94
(k 9 15 0x46a1e5f9a68506f18d7e24a5369b5469a460b94b9bd22a322c4b9aa23522244d55f892a45a67b2a292aaa6a9253d94614c29b561e246b307e29b543ba8d3eab1a65f92e17f575589b2adaa11246aac55a14a925cf634c8d0be972fd4634c1eca34da5c354f6bf48c4c17c9f9d955586164249b2ab3b8791d0a73392281127a292d476b61bd2a9d13ed55f89b28c9743c8789b4b97e9169c1c3393e1fe9b488b92ae4a216670b94dd362749b27e1629c9f19d577f25f4b8e89712e48a554624e4b840a9ea71d1664ea44f71906a9bd52274d55f892ae41b64ad54b842a9c53525429528725a92884a9f2d495aa9787896c2545146b90ce51aac428891f4774b91f48e7a1b477152a59c65a1123b8fa9792b553efb11629d0a1533da5c7d87b3ed2ea717e699257daa5027f86b22cfb5c8951451b64a812268b2462e63217253c643dc4e3a2fd4f92a1556d7)
(k 9 15 0x19a96c1c1ee3b1912e2757e64c4c96a3b0b07b9ea5afb0859f6970fb4fad50210ab50ba11685a063a09ab796a5cfb5ca1c668a2afcc9838812dc7b1025b8f719918972fc2066e5cc66162749733428a512d51940a144899a4e9edf74d25a20eb58e8fb4e845a16972269295b5163a44e5abf10f8ead4488ca5a897928aca8a9796bed02990564d29f19cc9a68339b48110f5a89f19e325d0da4ab267a12a6913e81668c922619d2f8ca063a4b44fa05322548ec7c4a8fe5397f1316366becf6ab0368bab9091b5cbaab0a53d9aa3ecbf4668e0a6fb262ab4fa1e9d10f4653a27d0f55b364a1a68c993131370f7538cccc5aa322d4d35c8d33253a20e89b25aa8716a324d38fa463fe334d08b8fa269b8653253a7fa6448d3221c3356a99408872653a21daafb03387e7fb5d0f0d72ec66660b969b5d59918546aa8ca0cc90a633946d78987b0f6369a55921ea50f6cd7daae7a2174d156489133ed062ad927b0fb5c9562e4ff488fb4f93b5344b87d69a9452aadae2ad92a3156324d78988b42c64a760e1374094f4e9567121e6bd85f69910e5599226d0b4ec48b4cc98388744caca9eab10e3f867418e285cedf6d5969311325185328d361929d192d53dc7c298972fd4626c7b5393b192872cc4c324d3438b907b26d2ed59d86ad56170708726ca2144b3408ff2e54604953a74ff3dc641ed665aca31ed7e465256b9230ee91877b58fc1c64a9d9a65303b48cee38a8c0ba59929ee3e14ca3097298ce5187121cf65989aae3aa9))
(k 8 14 0x2fe8b550715f8aaafc91aad3e22c91a147b6b8851c45998ca587cf428c71459232cc635544b912d528c9196671559232fc38b4cf71d2b628b5591855b5cbf29d2e12abf17e55c756625ca551895097a063a6ba9cf7191335f9a63d869a468ccf491a334528a516f68cc751622c938458eafe7707037a2d7e48d0724659aac539669724641e7646516bf8e8ab25c5fa2daf1310748d3e1aa972bc91a362548da5e63a892f9da7c546468d842a9e5ed70a72550a41ce22cc2a54f073194b0f9e8972bcbf12e2c2aaa25aa9f07b4bb5c3552e52c3e5afb)))))))
(br 104
(k 9 13 0xa72cc9aafc69a170712742e0e29451a55f612e29d82ff1a71f07325d3256c2aa544ad150942bee6a085aaafc5f89b8fb4e4a9f0d350d3b838a512e957d89514a9b236a714ab32871f04fb3cb3b69378489f2bc9752bee6a0b95997f4317ed313a465234283dccd2e1728569a6c5f9670b92c3c133270d34ca5e8a25d2a25d4a166bf34c5f9a69922cc1032acd7e27da67da1422d3b3ecca970651f6814b93726da6a59a90b0fe8c86d4da5c4092a4c9434649b21618c5b4dcdcb942afc0f69726d62528458d6a55cb4e4ad714e83a462b7134b85ea1442a657e16626536a57d83e8cb1315f230f62893259a0ebf0a57f8852542ca969a2550f190c79f8fe57bec8391316eaf91846aa4b309d98a657e2749aaa443ac48d9fe318ff166b715e7b94a96324b4a6c6c21d3a63cfc4b5327f7dd1d0641c25429d6f4583a4b2310641c9b5e89b1071b5396611b4a4ff41a956f1911a04d9668b19495075e9255b92528a92c1d32bf4f8a72cc8c8af7da542cc9b20e322cd37254837da947d93b3ee0e20c20e77070994a89941bed4b2d1434b89b252a1a0d4a46e6217e4b906855991b4ee3e12a7b10a970c74d89941a9425c8342acdf73528604e964f2a720c358f6bf2325b841a74f6b3a583dca4bd2521e58f234d852a0c98afc20d0ab385c961ecd)
(br 107
(br 94
(k 9 14 0x3044d9a745152851f62a55669a9425ca92ae26b50d32ad0a18e55a16824685557e69c4c818e64b9824250b3714afb32833a3f370a532957135acd43992e3c9224e4734c846d7e44d57414dc9dc3c4889b42932fb9aa5421f0711a235520979faaca569cf422e275542ae45c98e16a7129d133d9452d44db04a285ca950320f1318e91a069b14e38a2659e46ab2669bc2efe852268198e44ca7a99ee3a14e2ad668514ec122653a6e4dcab9f841a689b29d8229cf6891661fc8b244b53d9c66b1912e4d881294f625cab29c3f94527a6d0a2d485936971232647b819cc548fb42c9fc6607292d619467918a97da4207e39a14c12768594c378b35f99e07373e859aac4b8b3558635fc2c7f1029b18f071f65f93b49cbf558650aebf3f83f92e810ab4b96455a45367b1f65a87f5fa6426d0b8784dcdd6a0de32a6df6c14a8b51f6731f62a67e4cc41d7e2fd9f3b17e698917dcfe07291f613e5657f03918bf13e45ad59e2d442d0a81afd67370a720e9f7d9a6c7028cfe46465232fd660e691a5493a44f6ab388a90912a5f69f01ae7ed35294e0ce5fcfd560972fc17d4ad345854c8d5624c69a5df73f1a65f8fb4bc0efe17f0b17e7f4aa157325)
(k 9 14 0x10f32426b13638a354aac819038590318f0f2ae6a2ad533126e81c944fd037f88ba98a98a77fc0c85b1e9a67842b1c51aa557190d331a766788caa5561a703093469a6c7608ab15263b4d46b90952e64246531262ab2e42ad32971323dc9d660fa1f4e31909b7f957310872e85d2942333341cd33f51ae55226ab340ca926a3fe063fd53310328e2ab59832cdcff0e2ab548ff81c649391f2762351614a46d553d55a15522fd3d908d341c2161669cc49988545c6606b98e8ab1025c956851569749c4ced6919f61c47d948176628e9c49555845a142ea3ea35caa45481b5574d1571d38836ca4b7952ab4acd426f434a8fa26467a8c4d9ec3ee9a25e5a715594d0534f92e6d09d9f641e174d3e8c1369a460946a515219f0b839465d5cc840ba9b9c4951823d9467d40895040d34e26d15240a167d9482ea54a50da1b4a683a5c60a7c49d193ea3aa35cc0e4ab5))
(br 92
(k 9 14 0x4648198e4db4c639034b89b69cec5487f34d1981966ab0d333b3c31c9fc2e9a21ec79d92140c4d916d367c1c599522a5214f9073ed461c44094aa920e19efbaac8414a2ea15f71705599ea6bee421024a952fb8bc3c7d8fb2a467c850383a7e4a33d030cf5982accf3f33c9fa8d5233e0713085a3e98cfd5242d6613e9b81c1e3ab510f9283392e91a163a13faa9472511f4692342d5642d7e33c7d47c097bf94e7f556987d07eb38c8549942aa5924669c7cca971a64ba95471d89852a7c8c825d365997f3faa95987826e7e970954b94a9f51c95f613ea52548c83eb4d4a2fd0f42c8fb4c85a3e59c650b1d1a6465f6818bf10338bed3e24e85afca0b4d198e84650a91a6cfb87c960ebd1565f91740da61571740c2257e67af5220bfa1a545b8a569c5c2de7a96aa50615626ca369af413baaa6da70316a14f3f33da6a98e84ed0b98cb49da870f23a23a874d91d85b4c4dd2d48d3e8e83eb4c43e5a43e7b4345a17210bf4753625ca94faf45f84b9a71d1169f3ec0e0e4ec13e48d844f9229b53cda2449f83887254a1d2c8390ed341cb44f91a27c43c9fae9b64a53cd32c2a7906a996c5cb689f92c0c9693f09b67d8e4a19f0306d4b86d33d361c46f19d7f3faa8a9152974961e17e83a349b13644a0ea94faf5f6d5)
(br 95
(br 140
(k 8 14 0x12d4d43e8ba4eacc598fb171668ba622a5ff0f051c5cfa41c972cd173889d0ba40d164a9f07faa4b30e244c0cc63fd9f1d09f193030a29653ab3429032cc9f5a90316a2153ab39a92526e9a96a715488391718c4faad662ad928516646844c9fbee6aab649ed2acd0cd4287121438cd42acf61cc97518a322e6a11b4cd072b9567b66a5441c811ccfa2ac85126559c5667d89fc1eab25488a2a4e48a54928ff495122cd0722439a452a8510a99a4e7f90321492a760e714f899ca4255f6ab46c574136fb4a8e2574ce6a4ce4a853fe1e10bb38a5cd66e1fc63a9831d6dfe850a339a6e2d485a98857f9f4a7ab651d0342ece1339f907819ac7d10a22aced65c45aa8b6b0b385cd66e7f8489ed351128389327c4faad668520e598f6b5a99c63abd)
(k 9 15 0x1170f643d32b32a419ea91325bc0e271d16a3d8ab0ab429ecb2489f62148ead60ebd0c93ee2e23b553ed07819352442bbec4d9a681c1d7ad50b3669aa28c559ec3db343d99ed54881ed5259b35920969c522244991227b87af4388a99ed1b8787b0f6b364b340e29113638a7c91b24aed57d90f09738a7ca904ea7c91a1af43ee7e81b3427d7a2f4cd46936d583a545993e43c9f4a95222703226a94d63a32464a14b52a43d8572ad322647b0f6fb41d92956684ea24488b74d5923252a1a67d10f27cc99aa55f7176acc44e9173e89941d66aa87d1293ea04408ab9a75d2ab214d4e228d2a9d4f854ccc3e93afb879352165b9134ec0e3a1f6a945c8bc3c2ae06274915991d43d022076f1f6ab4dd527109f4c8f683a1e9566859d050710b4a9124b4ab38bec0de42caea31ed2a206572ace3551123e946274ab0af453889d4c84a8e29d83a7c0851cc7b4a8e32927e3daadf70f26e1ec81c1d122ac81d153738c757a22e818ab9a6714fad48b91d818fb45d210d34d5f67126a894fa7455aaa40d223ed3e87a543e9f620e791f4891c6aa1c5074f883bee1e2068923e4feaa40e0e718eaf5ab25))
(k 9 17 0x32481a163199f1909b42d2ebd25a2561e17a255362561697216838c992cd0c913aa1a2ce223a8b54891a7d362a4711069bc652585ad4528a59a8429652a0855593540cca9b2a64a8c883982950ab4d907389532518242c653e1526393f45cbd31e1f2515345c599ea0e215221dd0713227ec73dcf59295095638c717a63c3c2358e4fd074ab24f625445e7287b1cbd42c659a0a99692ac728625a8969c5c6689f4d8575528d11a64a7513351a621441907106879faa4bb9774194354e0e0c69f43e7655b1c12f6991b394f931879432e24c6bad329735648a927c4fa6ac943d07170b633a0e87af5120a59a9649f0e260912c927e8b93e16355e63358784e87f66cd592410a9c3d8e16d519fc1d2b3d13a548c719b174889a9cc44aa53e1533f4d455c44d0e631787c95aa4642a4f755131388994b93154c3c4ca7c9aa328384f1fc2966acfa389acdc12a9784a041fc6725ec6ab2964252e9d87838a653f250b533891389131224fa553619c7108725e1e2ad3e9b21f0b928cf0cf92c1caf0819c60e9f12a41caf38c3e32bd136548fe26c7f4289ac3c438fec93890b07b41d92959890726acf0fe4d59e0ca83b3ec6910f61945598e9b41ce30f9285ed14c7055a4487a764a5a8fa22e5597aa517b2d27e5ed1487c94ca13ccf19267a1e3718f074a9ec4884ecfc9fa6a4aaad0624c41d0e3fa55925748ba54bd49421ca75598e8d86724c8338cd61e858cb3566fb))))))
(br 106
(k 8 12 0x2349d3344493683a9295136838e2448cb2510f3252a554cd0cd64a5646071aac8c733364ac724a87af44f85ea44a392287993310bd91c1c2f52298bed2a09d7da7c3ed3e1b4aaa7523030915e891476068912187840bed3e40c7daf5229592afc8194743eba43d179692543d7a43c91a7d1d14334e8e4bc9587a3a8b1166988ea149717e4ba4536bd0a2c8e3e23e9b8ec0e0e16d4fa3467a1e2353e48c9fca441e5291d1426edb2d1a64dc9522bd7dae44ed3e17e9f3241576164cb51d8b8559dc97a6d25091aaca517252a44ef1d8185ae831d4fc92a1e5463b235e864afc2144a86dae9857e8b048a2d7e2fd931740c87af6262952324692a6b0312e48d3e87843d2e9fcb44ba7f2512f3509fa8d2e1452d4d5254fc8d22bd7d827d332347424a9f918c934cbf8ec0c69892a45f622e1e5044fc8646283238eaf60ec5)
(k 9 15 0x3457afb18e68a3ad723e1a29f7d8fb5291f13efb5e9ae0a54fe332d22f3d64881c7e3ac502167764d865a1662cd37498e91d43cc99e84aaf49097ac56b84aaf4cd05ea432d4d616c57da644d53a4745862e81102a1bfd6a3362643c8322641a95a203a9a2ff9a993431727f8a73fd922ce3b1f1665cc4d8ab70ff2270b1434d94e658c83587fa6ca7a196626ca76bc65a20b981ad459a06638b55ec663ac1206688d73466a668b9136d135d7a26a8197afb04e9c66a5eb5cd19484f89959bec949624a481a429d4cafc4d5034e85992a4ecd52140d32d702fe6a9d4cb14295a2cd1f62457e344c52cc438ee4fbec1229751afe8e22468b061e584c513626a654ab05aebd858132285571f2fe0620691a65662fd7ac518248ca1102c1598b1172c1819036297ad78ec9466868af4c5206464d35ec9459992cd918b9116c516e334a58c89099e9d2e5362658ab3081196326286292150536855caf4464305254dae54a66b1c2149290b275c9416298f3b17e2fcd39289b18eb32fe32252bf2944d9a64997eb55086991f2fe328508fa6e3226da6a523269871294754dad5721a6994ec4be429d13b919a6b962c0e3b07))))))))
(br 105
(br 106
(br 92
(br 134
(br 103
(k 8 14 0x10b0b3ec21e9ccb5fe8b10b3fc5ec44859bd1ead10b40842a347fa2e8145a84398da0de8f22d5245ca950adc5f845afe761165aa3a17d4f97a84284c23796a0ef4f82a3a2d65ea99593913b87a73291514c656a9152ad7da4c2b51e1624750145cec2dcb156c2d7e17e35c9c5f9073b092d65621b56e254b15f884dacee4b9589dcac45e9e03692eb2b195a0d011170935aea329a788d0f2b1444939dab5f69729e93a762a4819534f20a8ec9c1e51636cec4e4a937a1225909272549bc4b90a4aa0a8b92e9e779583ba3437a54ac94f4e498ab6528e86f2d6228f89aac8896b4ac49cf24b9114a51d54cccde2047725f2b849434ed2f2524ee22262ad97cfc1e5263796b8288197cadf612f7da67394043ac742132fb5cac2548d8085323cea4ad1dbd8832227596ced169b)
(br 91
(k 8 12 0x23c9da5cab12b4b957090bf14d4b616834b8bf2565fc5d075086b0df2b07d1bd276092ebf51917090c15833b25e829ad4e811260de84a3d5624e8f24e0e2034d29e1f46f56a3c4ed0b298fabf41d2ebd27e41cb205136a3e968b8445131341c42e4e42e9e90a632b37887cc4891ac4ed171432f9886d90cad4ea90bf53823e965140d5a15a8f0a28892d8ba0aa71052024092317a6a16bf0718b8794b6224453185c4d1215a8f0ad58afd2e2572929695cbd0b14d3990e4ae5309474879058ed3e0e8b)
(br 127
(k 7 10 0x4090e891023bb043ea12459091bd0b22d1e2b66b8fa5c51851a542252658a2e622633b2670b15a8b4b897276a32169da4d82bf0979f898c0481c76124ec6d2249b8de5ad2f4dd4325a5c8089726e6d44e3a8745893023cda89cc43bb063a2627780a1d6a9b)
(k 9 16 0x5661f0745a9c4b90f44a0efb1f627e1b5174b025d2e0f038ea6c2034f7d88f11313112fb51860cf4889028953897cc489cfc819160daa73ee7e8116a8189ca03314585191f13083aaa02fb9fc45373b2767d90e08988a34609011072b44a04306567d9bc53d43448d64588328df68753853502a7182a308b5696b539466f5f8b108b5f94d958bf293277da040839ca0281a7a1c8f84b5ae562b49fcc4be8ad10339b5d3df66f4bc5c53d0e4484ad1e37a05822562b24bc9640931544df2b1021b4a928cdf4f7d92b0de0da2eac46f929277d98e0e9110e23d028317a25645c1c47a4ea7becdead4b841a5ca128c5e8a34095c41c8f569466f5fc2c5f8fe5492a25656beca1946bf4b94d4451228c95a9c4154ebf26c137055fa55824ec2d6769b3ed2b0752b51e4c51153a240e28b5691d958894ac1f4714597aad7da5c4adf64ad4e25536c11432fa965654d424a5a522d69a82a9e56109aeab30f24ea7ab5f640d2b4dc1e5e23c449824bcac60897a5e5623d1217a9756bec2569f93fa797d2253d0656c1c4487da8d2e102a36091d0ea4895b2783afe169325e1dc9b23eb226c56a3e2226c26d2b4292256a9c5392f42cde16a9b206ad88a3e7e45c4bcde29c8fb8847c94a7aca444bd264beb33124e8fa761be2f012268f93f0de5a9175b47836ab54f114485ae9e6f06fa68ef1f12f92a12217252174f37a228f095cbcde9b2564750125f2b0e236ab516a74b887a0a10b6b8e8a716b5f8889ea3a9cc4d2b8b9dd82ab))))
(br 128
(k 9 13 0x2accf0de424a69bd7e44d9f23081848a6cec9b7f89b2ae0a29b2341415a6f9181857f237f97c559b4137391cd1a36a3acf20e2347d8286f426460da46a6dfe9745c84143259f6895387ecacfb4b8a72fc47cbfa6cac21dfaa6bed462561fa872b5f69729a4ba8c89a3eab4a8a72fc2357e5390e5f0aba6a2421d4e559b455b3c7d8fb33887a196e9745c5c26d6a21cb72ac56b3c4d99e559b64a26cad4f6461f6972dc9ea3eab8b8930bf41d265ba8421d1697047ced0e9b0ee4da3e33c67a2c2b4ba6d47aae3b0311e22c359f6cf11e6f4b88f11e8b5b911475262563588545afc9d837c8d17959177da5d4640c7dcfc83a4c1418fcac8fcfcdf23047a2d2e11e8b9fbfc4586d929f624647a2e4250d1d12e3ed0b0595b3d361131326c48d2e0ee9751885234a6a256f1f15ab4a825052588892cfd05449110df1d4ba3d56bd)
(br 125
(k 8 12 0x25a5f8ad4b52f0b056a5e5e25656a5e16126ad2569b67af425f254982b65f2567c0c0debf25e164b448a1f295e8a7a5c2052f490a5958a3a5c43a8e9f29043a84b14b946162a5458a733c47d619d883a7a5d03398bbf4588c14999e42c85a34cf548cf818bf25ccf10743894a5e1667a457a25628e8f410ba22ca93782f8ce41a5c9da4e43a9c4b982a340ce62f0512e4ed2610b98836a249b9dcb50e2b59e5151311256a9452b3c5397e56cc4969454b6c2811254c54e4fd314b99ea98b897a4a9325e4da1c9295acf8185fcfc49937072768181b6ab3b9fa2e1bd5a9709725a93568754db3d7b11)
(k 9 15 0x838bcaca30204c652cae2ea717a7fa6c4bcde3b88ea5e6f4794eab0bf8595642c8797f2333e4233e061365f96f2311e23d36cf5e85f99f2b05fa2e628d19ebd19ead19e19f612af3156cb62e11e7f93d2b672a508f5289b23a56a3d9e29c8588f9da1c8591d2b516b7136cf07723e3aab9faa41fc15a8f5586f4da2424a8f5588b10f254d9b67e23c569529fa6d9ebd17e538d62fc52ce4918a752a62ad4593924445ab5571711e7f97e08f52a2d6e0b547cfd5611eab67c0e2213644512445099189b67af495a2296a7a474c133e9214655a245b87f5392a16e8329d16a5156cf9cc5dfb1310e8988ea1d364761623a9b23b0b828a91532f1520eead474df2311d2b552cf1530b12e89a121524bd3e0a0b729e135d2a61e4a511568972a41beb67326d1342e3a8b90892c2c4992e4151d548a1a4cb70be89c455a8b23a09e42a5f09498a395a8e9be461236722d9e9b5e8474875aa6c25c9ba295a33c8f3163a8b1234a51624d234d845adccf568ad9283165e8b26e3b09818bd047c0c9594817c6f91afc8f5ea4c23e3a22e525eadc458bd2951e2b5264db3c3184d9bc84a4e521269b5ebf44b92725c4988567a6d7a26d2a4852754c165707))))
(br 98
(br 127
(k 8 12 0x39a7c7ea12a314698a0c5b08323ca0a2f115484ca769f31c63a2f11568a1222ad0fa9f5f9ec5ea2227e0a0e6c740cbd84a6c848244f6972129f8f86f28c9f1461ed5b094783da44a11064b8f6ad296426769f5f91d15a8ec25370d08f5e8972f4c70f69f5689531c2658ead1334252e7c8c71bc0e6514ca7e46bd4d8bd11f4b0952f5461cd3f3b14231d5a7b18e10a994fa6d7f010bd0839db1c8509dcf447ab4898893d7caa5462f4569115e9f42f4c780a653623c9b18e18f3142a8d7f13)
(br 82
(k 8 13 0x27c49456936a74fcec63aac27ca79dc5c1373f27655a3d5281847a7e8708d53aad8e2a4ab31c9e88b56a9e2f131528190b63c1c152a3272a78b89fa1c2b52e2054f1740c4d94e56b1c4d95a45d034d67a26cad96a7e76fb14d53a165593e42d1147491a1629d57136389da9c4ad114e54efb28213f4592a40a9e73138bbf423d56838a78b891c1c264de185572b45d2a0ad476f2972ae063f51d0f623e1643913559cc26d5614eab1570f4748b956ad308929bc83c75835d157036381f4735393b41cac9b1614965615b3588bed3f09085a3d0f6393622d2308b64a57175386f1fc9b2ae1179c9fccea721e64a3d5629c87a644593685a1e0ef9)
(br 132
(k 9 15 0x4893551d6b3e52339cac44a3c444ee05f88d6d12fb0f67d891a54e648d22bf1f22d67ec06469b1019190145d0b4688ba44f649c61222fb27648e4e1fa614ba453e0bf898bf80a1489c9cf923a9593e48e0227c8742c9da5e85da426e3f2348a5d7a2268712a4fc9c3b88d4a8914fa5d82a30c93e848cad1a4147c98e990c91929195c5cde19245cec45a770d08b64a76f9286808f989c5d0e22ec94d511039afe764583090a9120a4c9ce564dc8cf912a1f6959cd0a4ecfb07ecece72b4889121a854db053ea711328d8e4b84851663a6489af489a624bc5cde31d1320626c8fa5d7a26d8e132c707992a0289af57f230795f824516bf89c5cf632448cc9446775515530888cece24ee62919cc9b4fab4445238fa262648519295539011f260a9ca7913134392b47460cbc8891130425656fd1e6471f18f13042a7c7b91c0536ab)
(br 137
(k 8 12 0xdebd28c51b1c22c5ea6d463e4bd1225095a8b3dafc12b01136f94ca9c568a79bc7f518889f2a31462728b2844052aa33da457e182813243fa44919f26f53c5c2b5162a4ad17aa3478485317c8bd88a8c5e83da84258dea38688b31cbd88a457f0b053c8f9da16c71367caf5461130b45c31d1e0be9b9fc4463936f95488b304548a988cfc22253d5f9aa2e0287887a2d92f90809928b989827cc5d4e870a94788f3698223c88c050f22ec97c9174488723c13c7f63a64639f2a70a988a467c9bd36ab)
(k 9 14 0x2168bbecbf15248d7aa32829283267f177da7c9593f8ba9c4d53f9d84952ebd83c4429cbf918a329c2b4f6bf8b895a9c4eafc4ac4fe0a9abecee48d7ebd4fc0411e379f70b45d5222e6f5688ba857e17e12a254ee6f7dc2c1bdf61bd7f175183ee2e875387b2fc222bf9dc941ed7f1727695a9c409923049a90264cfe2e97bed3f0d097838a35f854cad4e0a79dc7c29cc660cae2e2fd07858919522f4a94bc1c56880a8d7a1174f868a14051f8bafcf61313067648d173bc7c2b6306770d9ea9c22e92ad697304ee404435053996b93b054f2b276223253d89396b39cac388bd39cec9d8bdad9ee025ac53cee1abf4f8973048b40427ca99d8408ef0d60a9c42d5253c1d0f1d08748cab0819d9f69f82855846b053f050de4fc8e020814d53f3b0a1a9cfb4fcbe1a4043793f3315640448c353ea70a9438ad2255621a5ea453f258881bcab27c95bf64701029d3e8714eab13e959be5f0d0a91533b4f8a72a50e4942148d6393ea755c46622a488a0e4fca380af440e0e2a4808a992b1c92c0e3e7b13322c42a9e1a08153c3676871119d8506231f3d8a93f51104890a512991f3dc06462044354e8560a7c828a9888791bca78689f29c2f53a6f13e48d8e9980aae3a9b)))))
(br 95
(br 77
(k 9 14 0x4447cc1c5e9430120688847c0cf92f6021ed4d4c45abe4284b516a0ac186cec1222457b258487c837a55fb2b9885ec94a18e85096af924abd04cc252a7c83e52a92d551f5e9be2616af905947d6abd31c40cbd5a942931314a9317ca065551f5e9be032305752960c9531849318888f425110b52ca625084ca85831d23e2f622222ad9ed3110a36b063b3b0fd989112128d8f8288714c8eb1d50c8e0207b4acfc9aa23310a1142b593be4398f23691d408a72d66a2d622c186a7c2f5fa07550c845096a4ccc5f242450ad42d5f260d544853330483255133e91345ce44de664de9689c761a2f48b23e49ca1909f213110ac15acee1a3e5235ea7c24c7b99a2623ea328646c780bfc8892b2860e24abd24e50be626254899160de8f958fb4faf44689f8ea86022044ee02425024faf4458ca4d53b3fd314a91d2728e94c7b3eac44591d4fa861acf)
(br 127
(k 9 15 0xa34c49899e3d93145ab42628b63851a54a18bbf4518aace52a2dc3ea643ead6621179ca8c3e917489ec26539339354e5228b50be427d4922e95a192d12b338985ecdc8322ea11625095a6092a0ea91424b5b88a13e4488954fb062ea69ee96142608a12c52a98841a8cad3483da548344d23170c1122954f8955887319e832924a9ed5b090c151949263372553e2c50613960a8ca12d88330451a546092b133d9f4568ad419314fad676254c72c4ad0de28d8e9123a1426331e667d08f24e6e1dd5a1466941ad6164dd132962b4a19d93752ca592f332633b3e850963313e5225340c5a96269091568915091345c90a62cf58a55170d17a16f1716e8b4e84aceca589f9dc244867689ab611b1398a468b568299ec90852e8a7b8ba3a8b5083797a0f70d4f98f3313b8688f5ec2456a6420e763589d9cc47cf635a5cf22dca31425692a7b89c5c2651715a5ecd50d8994b4741b4a6426b7231174d53b1339a2d2206b8ba62aaa2c44d234588b25445af676a3046c344d4f27b4a97a0f27b63ab4d301)
(br 72
(br 137
(k 8 11 0x28c568b198a2c568951f5462549c9f4a17c9ec48cf9518951123e92aa312a4e47345ab47ca3a0bf6b4a87345a84f71707b3f52a1ee1a4c47b1615557b1114b3d87b9fc355a07722e1a1f5f27b508771f26f22e7b13117b257ca1b270bd889fa86925555f2611424fe1a8551c2c4a83d8e6bd21288c0d5a508495177ca5423d5a1bd2a444fabd51b3c2b6064084943fc5cf6ad28d7a2b41c55a263173e53a73112839010faf94ec0d16b7)
(k 9 15 0x143030cf4ed4228656214959cd8e246959cc975e88523e95a5c1167b50d2e2e22e33d16b723e47ab48b916a181c044cca6d2c53901546d72b5b92b16e0e6ad284f74b8b8a70967d26aa10c151a4c4c4da22e3e92d2e0e6a11f582b715a50a4a3e8ad2869e7b9d840cfab10ee36a06ad116a185c341ec8b91a16404b1254bd26aaaa5aad959f212a9f868b712a86ac48698e24cb795ab44ed2b8084b52b3b86a7ce62544f97a8bc0427e770d4284aac48ba9c1dd2b5ea2ead27c6790d9da149295a80917869844057a5388bc35624352b45d5a73a584a55abd246859dc2b57a8599e204bd5bcac4a85f5ba031723e22f2b04b4acee1a12a38a1b3b7da7d2e1174760286a7c9d92a4ee1ab124641d2640494c1d6e404fb67ab60709206222ad15ab75e925284a77c85ec2c818a3c953e254544db258bc15f619e5bc0c2dd3af90a13d85b275465bc5c1c51a2863a23e4b16cfb4ea7c4f94635a3e1beaa16c7b212cf0f62dadd1e45df6bd8082fb041ee661ec530964492b4d14992a12f90fb398fb3db06769f05adf6532567da8d3e2849f4ec92a0250d2b6b163534a6a566a4086db5becf7172569d86d2765f0bf2b22436ab42b48995a9e9ab70953d83f2f526254304be935891726a9524d4224c6f204a6a7e7caf437a554622e5f17b255bc2e1b27))
(k 9 14 0x10b216c745c6099e474204b760ce5318b89888160a8c4096ea185c348b90d22ec12f54645d034e890a2e4350345d6e8b19e33d46bd56c4428cf614e51cac519ee2e12b939172f448e62999ca8c9c8555239c9eceaa18589386345e7249c408973995a8d9e22c5a97aa321e9d2856ef928e28c82ac6564f8f945c639f28bc3c8b9fb2b27e62146990c7499164aac4879628eaf49da229f9289592b498b52553f3b0cf306771d0b13063a2de63178690709f58b3c6391689c8c958c789c2c33e0628b135ec44588989174589c5d5a11b010809852abd21a4ed265b89d9f6954fa9c24c9f3e88b9f61a10749c3c8312926282cedf69f4aac49597a1311b49794bed3e0792067145ca4bd5b81852e4b444495f680a4c4069a98ade764ec899074ad2b292f6464c44f9b45ba244056e9708f9e602899ee2e24c499dc8993b809f6bd1f69f67ab4e709))))
(br 125
(k 9 14 0x14ac713e63a2ec116b0113e4c4c7304cf09f5a9832f4d8c902fcfc9fa1d8f1718224447b258f0b33e270d21a5a90d60843e1ab5439092a44390960895a0f0964c365e0c197c342d65f11097ad4978338e636cbd22c186c9ca514a9789b2227d2956a1fb2b038a459226e5f0d60c253e0db0d0639ea021bc9f86b0421d6a4347ea1b3f6489160c4c9e9127ea962ea70de2629f2632f18ecf4d93118f0b1394db3e2607128a7cc70928e27b63b3c0738b8398f236cd6769f6495311647c2c53c5ccf09b3f87b1b51e9b86d53ced8ea514e31e16081c94daa509fa457a2667563a6d9f13888cf262678c733d23178088190d648975ea4c11147a5d7a28c8f09ac94a3cc46f479cd8f0b0995a8a9a76979cd921c45a99331444f6449114047d4b9351621649294f3b88b1d4a9f0979b6060f64d62297ac53e12b4da069122286a0224497a6c979ce4a975e889a764ee06135a3c4c2e92520e233b39a3c38a229b63b3e12ad)
(k 9 13 0xb522d6f0b0cf97a6c42c5a94e53d17291d4bd5b99e17a9333d371d19e33d8e25ca2945aac0c2de4b275e845c0c24acf478734594ec7528c7152638915e890d7c85cfd16b71258188f63b3e2640ca931c4951337af44cc7d5e98ecf4dc4440c3789b5247b4baf40de73458a4c7d36c79190d40c81b242f8914daf5264aca7a265ace612939cbe1a2268f81a2c94a5614b5d1cd16c722222ca4a267b17d22bd5b811e41cad6f030b7488914daf41ed1e246711cd36c767c24474b5c4d224d89513a876488990237c5c9f14b8b8f9559134c486be67687126558446633b157234fa6d6a4ac9589b919bc4d84da56769309a993173e676872128e90d23c47c4df20738ea26912be9b63aac55a761cc284e72b117416561749d1b5572748844cec39cae120951c61a7e8a1c9c44c44db3b082d0d1f36c8d369f6082d61248cac13d4eaae26f90174e6c14883991d45d05a28829cd829195a7c41caf92245c42d7cfaf91174ea26268b5b917146cf17a31d16b713b5b83ccad9e31c9f44e462567944e2e11e7927c8fa2647af49a84c9949a9e646c720e28a9aa5e2e2273591b24e7091138188b9ec4769a8badc518d63db3c538679ae26ab6391f41d3f24a1bccf8ea3c6782fadccf46c4d7a911562ae061ed034c53e4dcab63828da57a40c1e64e98a7cc70e2bd8890313750c9e475358fa7c0d2653f93e44e3ebd11f3d88fc25314fb1e462132309932c7439a2223a98a64ae9f50991b1d9e9b24216a45c352126e45af51e17a639ac4f94b639ee3e2f44d516b704c8bf2345b1e264349f88fcd6469f2464fc9f9a52e4259ebd07b8fa2613313079aec7e46c74dbfd5b01)))))
(br 130
(br 107
(br 85
(k 8 14 0x48c3153f2b0956484494a61628a55c8c58490d4ad6a10936cac31cb30a5426832b4acf42958e9094112e2554a6795b15332f18a5c862a9c56d12b58684fd6b0d0b54791f3daf602314b94645ec06471108788184af52a23a810955286740d058a29c59c25722549eb14b9276a70c995c263e14ac7172bd14f1f0bd388b329459c257253cae32fd05e972911f2499c4b19787118a9928c2f52e52a3c11ebd4b9667c94a17af91633512290a94ce12a90a94bd14ab949cbe5626488a142457a8f0299c58a4f52a254c52f4c74d9ec4a84fa658a26cfd2428f5ea5c4458e18e9528c7b0b95ea3e42a504894a8f5e921159b09c50162be676184710e2c52e4a38b32952a13e973e419d2aa562a6424f2162895314bd4b9f2484f92f54a8f85852b1c428859faf47c98e3153ea312a2558e4b4639f30162a664725)
(br 94
(br 79
(k 8 13 0x2567da7a951164d8951c6567db147fb4415ce2314919c53a0fa4dbe414c7b3e84b1ece240471202614dc8d8e0f7470db3b0fa68a4c95868d2d2b978389a2939d868a4e16f91221a48568a951f2501324289138c958f234d88fa5eff2028f436b60d1adc348691f0107b8684d9c58e20642a44a547c967623d2524b3f08986842cfd5b47cbdf71111f628891f6718c897c651f6889d24423d22951667c9c4d192bf484884cbdf612f7d9c6321c4fb86888c344493b42d2b4797c8c88990943949c5a22871f11e7d8a19ce3ed11f70d4a93b26ca1a4626d2626ca3a472bac9c421437926918689da168547b4485a461be764d4a548c84a4c94d0ebe4ca564a52c494c73d8d131d372316a26c9d929a21325a9a32747cec86bee02c1)
(k 9 16 0x12b9298242e0eb107ea0e614a888a0e855c88526483a54b9498c510b83ae442d73190871ee764ae5e4ec42cbc3d91931d1e172547a9441d1e1fe8f07d9c60e934e8c70f7111f64c868cacfb3890b3ec9ccad0b0758afc4784e9fe3fc8cc2d1ec51fe47b444e93f275210c70b47c94495fa12f37c94fb11f3db4582242689ed2342e0e95085d05113450a47ae54a0f7250f683a4a48cff3bb443d84a49d37c9582951f63ec9ca4a4ad3f2fa4e0eb958a5c81847c96564952b8389f86f6088f52c943061a8086f53d3f27e8f92a1e76494712927da32928c18698f6b2228691106163a52a592cec4953a86813b4a4da4ec954a8f9f98e7b11e1826f23e560c32563a4e5e12560ad44aa3268d144a83fac458932389bc870e204f40cde714e9ee4b2912a21c7b92b1e461bc38a03113f49789da5eb586a3247602c17fa6c435252e696205292754b3d85ccbc94a6c4252a4c9071333d4644ca0ed1a2895132264e72594854e02994953a7b91886b0468bf44bd328683b9ed3a5cc944ba4e5c92548d4f3f82568b2349d475fc1e16b3))
(k 9 15 0x3f40de7d4c9222476138c953abf276436569193b13a993f54ec504ea9d8a4a5a2314950d24a923246a71bce29d9289d0a74ecec63c8e021a32b1a22554f3b42e1ac1063c9507689231fa216fd47c949e92983828e9dc2d8e6d92b458213ea72170727685829cdac14e923030ced0b478794db058f256284db14214a345ae412a9b60b44608909a28b5cc65fea509f7d8554244fbed2a1f6955287ca1c4ad1e9f00b281cee1a8712f2261a80a7d3a3e424e1b2f21a23f3b9e9f64250d95a7d2ac153829e32a5086cbc9f518994250113f0d608639ed0b0c73da169983a556610d43b04274ff4a843cbcff86a8c41d0b12b2f40a1ab327a86a323ed3d4650109d9ecfb0d889094644ec04809453892b0d60a7d6ac90c7928978684fc7d0d68868cbdf60fb1907d14d3887dada6d6b0d0fa4ec7d868ff2b70d4d8b320c7d5290d1371f46b44f609395b1c40cda4a81b5264fafcb34e85994f3d9f4424da9563c9488a4ad14c82427ccec4eec3234acfac70fa598499f4fb63c643fcfa7d8775ac3414b2563a567dae49185c8b9889f54a47c3e61a2fcbd1ad1519253e45b656d112a4957217da21a24aa4df624ac72542652534696b33d9372f0932ccf909ca74953db1e4a4b493097a29eda3231721bc2e4df2f6384e9ec871fd661253468e8312a9712a6889d31cd13893231d0d3450a935fc2e0e0de5397e598e695024d4b5d545094ab1c858bf4fa463e4de0aa6f498839bc914aa74294da1c44ad038ec953b191271dcde7d91a29c1c5fe9b13b4ad2f408ff38a7d6a1364ed2b5f89b53d145385fce437d45f6914ac3582b1)))
(br 92
(br 91
(k 9 16 0xe61fe47b3cea8e9529d1228e848d051d9583ea4616bd23a288ea88860a3d8e25c2c57ecf45887873489745152795a9eb123a45d1d49e564843f916b1a79d56621e8e90b25d228f23a85afc1f64288927495171719782fce6174f48acd7a1131f09098333479072b06b99841cac56441d3e730b8b858b3d16bf152a746c342165d528bf2cd7a20c9142e322350f8688d07311252a2e770f8f859a041074559ac45494e29aa94498202599e9a7eafc6b4ba34282bf4b89759af415e5e4bc8d53893a9f6b4ec8d063b1a9e16e772f25aa6c2d1e2c444c941f56285d34b1a9f2f598b12350b41a9656d112e6389754893cad6625c95b041d43f8eb2595ace3a19e59cac4ee3e958632ad674102ccad1e5f9671d5e84ee1a2ae7ea92f455c5c9d94ed11235f8978fa2c6890a609179c84ba2c33e3a33c5f86aa454b469b2b46c0407d8cb452124286ce501121b5a66436974f2425250d23e4654959a1b71506971d459413446887f23e678a65fa2c8310aa7bb92c5ad8e5057a17a7e8fb1f43486dac25e3f236897c5994e21b6b3f516295a2730a6c8447cfa47967412ba54a96a7bb82eacd25b1c744e859a74235a2a7b5c9e5649d4f18e18495a43255489097b4f45a3c164915e8a0c758e11da7a2cc7909f449e662a4bd0919ca2e9f0d14f49d3a21c7347421a75196721963b4f459394ac95c9d1d10d486724863b4f3eacc909222832b93b461707)
(br 103
(k 8 13 0xbd10b4ab0422d3a4a9520de85a457a8f12b34a5e858adccc4dd0e2203ba4e569d2ac2349599a6d830d0b5494a08bd8ecad1e11a9560c045e93317a86a132f26658445a6d0997a3e224cc48cbc8ca165265ebd31d177e863a9453d8e9d12f2352a2358e9b60bec429272f4436729590d8ea2d3a4ac8b5491d4aca9256a50710b195a3aa7a153a256852568ea3d4a8b638a1a1a8b23a0fa5a92ec62f4952a64f2b25613b21a7bed2624f2b14f4e92a524a0c752b3e91d5ac2c4a8a5419220e68f214ea2731913b21a7bec33871438a53992b4050a2a490a963a48419d4b394769e8b59821517430ea22d7a23a8b42acc92a3a63a42093a0c7452c96568f2665656b95c34484c711a97c367210b0d95bed3707)
(k 9 15 0x68a6c8ec7c7d9a2868c72542c2a7a5e2e63966fb2564b895a5d2a0ff41a5cb342b45fa1272b3445398e51449d3d16434d14b8639670b21a63a4d3a711160a745c3487a3a7dacd0e0d13ea1b2b3ed263441bd2e5f88349c349387d43ace16858390734443448cbec7839669d18e08141c5c43acc3790ec77d88368a9546b112e7d88924c975f88d24c4fe027da1d361367da1d662cc52a4c4b8d129e5d598d152c2c598fb4989b25ca57fc451e2cc9b0a52cc91a6cce24c91a6c4da5cb348c644b91f4ac9723e8ca57234d966d10674b89710eb348bedfa0bf2b0c637c7c42d228e9a247602bf08fa047d9d90d496162466f21d36097a6e466f0851f57e930fa979fa92c2e5613b9fa4c2f85f53cde4050f170fd495230b7da5c8fa56495a2504677da942725f25692c9d4f8588b21a53e4b0b25e80bed0eb3518a30c58ea2ca294638a6c28c48acd167d90f19d360c58e91d4b91d59a2c59a6e468721aa1a964bc5f49e5651c33cbc3891e6f4d92b7da4c1f4be23e4e10b4129e8b12ba0c963a23c9329e24e4f2529e8b12e9185254f519527121a7d8fa854997d230b83af46088f3a881097a3e56a51fab316611e97acd2b40b04ce1666728c929fa88a3c45d0223d66c18f8a344412b212c64a3151f88a5c2b72f88acc1394bc5c6740895a1e815a8879dd1746b061a47cb3037a8ebd4b85d475662f45ea5c49ea6b388a3c47892a5e3ea311a59b0602ab)))
(br 104
(k 9 14 0x9343602bd24a12342af6220851ce8a4bd43949434be1abd60a7c6088723c4d91e2ccfb1f68f979590ba8f92a7c4f91e1670d1662fbee5e48c85be60e42c23d0f0d92a8d7a47d294341cd7e42d662765b24b0b47af56e9118e2f51e2dca713d4794e9f16f0f8f82f64a8f0bd3152547906a31365390b2f51ec1121b6830c2e4a51423ca50651490ca54eb79584792b2b0aa97d3e41c444f89f47b05f627ca723e4c946838bd6090747c2cc7da6cad6f450b7598c14a855617074188fa7d4f2924a83892c2c496169122292a7d7a4ec504f9b0cac4ac83838b31672f3064b0b5ba3e4ea51fa14e47b054a18a5a8ba8f31c256a7609662769f21d0b2cd1e2cd8ea5928c713f1f1062947d4fbec468fa63a8c0b395d14e63ec8f91f3ecf69563bf5622cc9b0b34bb0494a8c3056612e8151a444dc3c2164a3ed2509a4abf447d36598fb4ab04e69f1827c892a96162961e1672f14b0b48895a1647cfb4ae5e5f1829525656d2ba38a585852d8c7c98252cae77254fa3d7a2fc368915eacc27d7a1672f2876b4ed0b52a3cc72963f6669198f19047a7e9613e8f29e771f1464b91e63847af5222342cd3ebd399432176113d97a9c418735992f42c9ea5af94798f2552cad6f09045a7d7a07b38a7c4fc65015b8c12c43053ebd038a7d830d2861829f88c0536122b71830d06097b3b2456f015f860a9447adc29a5eadcfda492a14a3dc445287d5fadc294bfaea1a3db06b60a51eeb71117afd045484bf9c433a557ac14da7c1354ed369f6081853e468f75b11a1f53f3b5bc063eff)
(br 98
(k 9 17 0x27426c891fa889833d494aea4b614fa3c4fb1c2f4954951e3254eab0a311241a7ca74e888a7d8efb0c18690d27c4d97e598494f6b383827d669d4c88bce5254446f2764e48bc44be2cd0792a754642c9f2029913e6f47a457a1f69f117272fb869073ec9d23d7aa30fb4390d4f90b47acc3ed0e4fa9d920c14b94e28cc14fa7483859aa7074395315b97aa7194f925167611be168f528a9185012648fa03110ce4353e2748d80b04609664951e53853c45258fa95572709b8690d0e24ccbc1234da658e1669108f37a47014ec94489022a6b326e3efd24617e1648d36167534350f075e886a022730d48a8ca48918cbf42a280d2d0f076484794660c643052e4796653c1c23ca783d4c4963e24a53c8d0b83b1d4a13a46502c1182b323e928812648f232c153a945494a1f3014c9fa4647cc950d13a31d3246c05829b55c74648c917b3b22229593534f829616911229f1fac98c84c9fa479463ec479372552af58e3f452b0491a5e888b37e889235823f52f30511183234d9212544c91e60a9d4b1f55c246497a1ed3e304ab2227eaf5363f57e26c64c44c1868bf306024ec2228f5488c93560a7c8ba0d4a7b09f7e881c744d49a985829f52a6c4f5337e8710d301608a922481b04a5478fd30460c7431d83014daae3eff)
(br 95
(k 9 14 0xbd31c31c3eacc7312b56d6f034e8adce52511e40d3a256b7399c57b19059add3a41d7b0116241c85a77255e80b2a7404a28b65fb5cac0fa2cce69f0b272a69833b5bc34182b1216b786860a0ecf0f610b378f70d60ac52a10b929f64cac40dea38c837ac2a342e4acf1f22cc6d8c895a7cf92ce02494a70e637c5d3b42e1ab74e91921a4cc0495ab68690d80adcada1a56e03110b7999f70716e4fa161bc2dce7614e93b2a30b86c957b2723231c80a3a6f5e9014744a64a1c4c123b238c8c186ac5263048cca44957a8f0953e5830d25691a0286c753e1821f5255e93f2cd2b4ec650126624a60dae570d1234ae3280a1b1d67a6c63848c957a07b638c7254895ec953e12223d3f256785aadc7e895a46fd63ac431e4a0e6917eaf633091821169d2d43d8fd58a549c89fad89167af6862f45a92ac10955897afd1164747d2d6b6b791822e86cf19f11041a2e862c4919985aa24919dadc5a89d936b14ab061a33c4b99f113041228b9189d15b5ea44c19dade02ff)
(k 9 15 0x48b061b2718263c2445d0d13e9d6089f4654a04be7a9f4ab0612c90122f927d3aab60992040d64ab7c93e9d5b90715627c29f0db5aad3ac1049d3b2b7c98283ade3b0119243852a3e1625685a3c25685a3e4aa55b8952564ad3b2567845d8297a7c608bd294c997848b0452cbd3f1925e8589f13ea54ec95f616a9f13a205113eb3c1ec874a93e45d562170722e45df2c16489f0bf170be83bec479114fc957a11e4953e7d22238a2e17c959129f2168f928f927d4e9d5ba461a15623c9f2ac5ad1e8f9ed6e9d0f65585ba3cfa23d3213a86a7df6bd0bd4f84456a9f16a8f558bd67a6e021626794f42d6e7d19e1f61683048af516324cf5a9c413b4b5ba9c12b39a456e2934b4ad9e42e522dcb10faa563c946781cd4f49c75a59c56e20e5b9c41824bd6e9138c5c388915bc957a2acc926d6a33c41d02bd2c4c912515b53e7292af52258adcfb0d1564ad6e16e9d27e8fa4e4fd0eab0c791a6c49d6e2ac47d2d7a4dcae4a14595adccf83c063a24a43af423ca9a1e32c918e46451d1f255e9930b24a49616232fda985292a44af4c997a7c52892cbe222152f7eb3e12b3))))))
(br 126
(br 127
(br 107
(k 8 12 0x1d4a31114ba2c9f089a2e7e60b1d5ac91f222c87a3e9511923e8cd7516b90446baad45c4d8ea501d51145ab61a22c955c884b24266260713bccd138ebe58a13138ab495276256168fa644aa334128f090952254a0cf314c89525a89a0c4d8eab149559494d93213388ab452ae516182ad2e455b161225c9faac9917227f1156a2e2609fa884fa16222149f7c89f608c1156912e42097240a2c48972614bccc979f247c40923334b89b60c261a14b2169a8925c89972a514354d2e60c26322b69b0ad4b93626c45a5c25536c14fc7c18b2f4bc65a2bd)
(k 9 13 0x33c4aac457516a512da49394652d13f428ad4b94b1d45af49199e4a91d1168352c5c558975897a6784b99eb111f99af6aa10225d22bd09b9892e67ac52b0d162222ad2c5162628b63822d3ab72c45b932a1255f222eb90aac8d16ad5e87512acf0569d485458679ed2ab110a4a52ac722e12e751121c6468525516bd8c9172167c87cc4c88ab4b945adc4e9721113bc2d5acf1164695a116cf3a894a2d0b116cf42894b04426521ee2ef91364cd0b45b3d2ab11623e522252f91234b8485352e7cd2e2e07545936cf99af61abf17e55a2e45d7a2ac8e94ac713323d5647536bd8f8475320aea1e82475329b52b1c19c8f324479371d55be422e4cd463a8c8f988af6262fc4f9f2ab15a4253e2669f7c92ebd09f25d5a47d1355b261ac50469324f86b56c7c42c35a1df245d0b21d1a2726b10b43cd641a1532048a34f685cd55b135b84b93f1f1399189510e20d32859880fa43a14f6a15b8832b52f1326c12b314d51f4c84a9ee2e3e48fa33233aafd624dc9b45c2b52e4d5365bc4c2dc9c93a97358b92442e52ead27d162229aab491ce49d9352558291a7d371f0d613e56a5d162cb370aaa5e8662cbc2b58b234dc657ad1))
(br 124
(br 107
(k 8 12 0x62cbc6084cd1d8b2b4440da62cad8211ac19dc3492a563040a2532664a9d098ab3254eb45670b14e50885a856613f3b62b24978a126450c961644c5bd1e1f58e4be0e27c41cfac785c958244c63c9487a232f27c27cc792c2d8aa52164458a111459370d21a7b1a292a226494b0b5984bda216130a54b09c49bb4617251334d9a2494d19d89694d253461634468cec8489368cbe570d4faf486a4a44d4a2952544d4209137c3d0944c28a71244de88a130d06f4890b38c957a44c8ea1289a844493b0d6484d91252cc53d2671d2b222622276652254a8ec4c38842c268243d0d4750243d4a29d41425932b141378610cea152c958aab)
(k 9 14 0x4942949549696871253f93d4c5251927f43d0f23064a3e270b043a850a2624ae4b1d18e57e8b133e91310b41a27310fe4765f2552adc27662122bd09189a3a9d9292acf0496be3eadc5e891458b7324fb0b12a3eb3c64a564acfe67c5e2620e9596eb12545b992bd84c34678a112333d37258e8b1284bd25612027d2b17a58bd0bd2c4934ac5e570986831a5498a750b09192c5c10b86a464abd17a12c5e88d11b4545a453ab70b18681667348c957a2cc45ce6b14a848c2c37a4a9b4eb3e26bf12f558ab1429f32612212c924a31d319188707f29e63238ea960e48d1109b43a8c598276768753b246082fa5ca72468b9fc889026fa2885a1e6e24a98c2d1e1465f1368f27e87c8c286731742d8ea512387864cf50e21e0c2a3379ac21f3d4accea719295a768f5288f11e91c3d36ab89b1448d7e48d664356212abf24640acc2850b3993b8687395b1483a5641d2b42adc117a2cac4ac94e61d41ce56858698eb1039d16561374f859a7cb7959cc28e8e8f9284996f2b2572d12b4da772586af6122349526c4a92b07b5fc8e8a7d0a12367287a1c1bd3643d0e2741bd470d48af421e1a245390738bcae8a4357a20c9122f2b21f0d132c742ade26d1))
(br 103
(k 9 16 0x212bd23ac791a6c6492a2466b4348f5e8691371d63c4c23ca521a9b5e8aec2d091462630b47a942963a4248e9f498a66469b63c1c84936252a54a9114d488a2ea50b1398b13261b094f82033539c241ad2e4f9194451ea521a4dc71a2a529b5e82220eb119a9cd1f0909493598c2c4de771147a9449537528991a49da7c989ee229b63bec889354356212b232730b21e576168890f9abed4a24aa554c2dcc9a5d245e92345d5b018e82153e0929ce6afb1370d588fb22e4d647014c91116288891c066a7326a88a469b3aab42b5f68681ce6f2380af492883a9931106ad4649ac95f6a5848991010f6ad9aa7efb1f62c4fb0d28258c8c3e9222647ba595619c1cc9aa75227b7dc5c274955892d5e8952448890d589f444a96726488690d889927d26a5897a9108fb0a62a556c2c1854a4c5322f4c90b7a2a669228a2b5569980c7626b321a88a462cc8b97b1940427566267194057a9b8e852e6a58acd1743492a324de0286af61222258c342229d3a847a44a49229d4c88ba6a9d1370d58acc0f6b32748e935496168f4889ba3286c45234daf626bf0465f69540842bed62474fb5288b26d2942c2c50a08b26e6260d754b1d2168893b09b23eba58c963b130858ec0412a19d4b0f11a2351ead9488515aa588bed8e25459c0425c41ade1616ea5358b1295662cd5713102469255889c99c94a4a8ca0cad52bee2e15a879024aa34494ad45d294288793b53d5b294aac45695542c461a26cb147484a22425258585b91f258e84b9ac8eace2f13125859234753643c91475170721e2c51156c3454e462ce2e49426eaa858ec0492845927258b88549442c3c3986f4d91e244469c526ad948ad2c4a289dcfeab2f88bed7ab9)
(br 100
(k 9 14 0xa51412350907325d3b1d8094aa710b12f178690b45d8e31d0d1821832b8e84fcd6467da0e7384808fb0ced3e42c2733b53c5d8efb52ab421d0a1199ba0e858090d404434ea203451f613f2380cd4e6ad056c2df607395adcab09f3989f21d57230e655c5e02858484b93247cd491a168b9f447885c352248d1743af48e8c791a1616e43d162e55a162645d3d4654ab32227d85057aab43453c8c5ea1a50488af459c351f0b14e21b0b4b957178983fa950b0ab91a7c529671703ba7c27e4697acce608591c05135590b47af427d230d848972944095652c5c42d2b3990b47901113a488754d178ca450221ca555acc4ad1e26e91205661661ed1e918fa0e156b30d645cbe9721655a3e2611f2b16683a1e02bd8eb145584395685a48ab10b490b35593ea11264fb055a30429582c710e4facc5694a1c53ebd15a28450acd0a2854aab8c8a513e2574155af58a27d3b18e23d7a1428559aae022b4404a52b556b311940480a6efb4f889b1489c6442c0556bd10a52844d16539f6a58ca022767da7cab56b1c09f56ccd5622d5b3ee5e0894faf425d564993ead9dc362231c27cab9594ab315b41cc15e84fcad665744c983093ed8ead023e56ab27d7ac51113055a2b5335587d59c3616d7)
(br 94
(br 133
(k 9 16 0x17d110c147a22ad0a55685290f4162c7423ce62cc59a3e4a08740acc94ab4a0a22c525696b4458983257dc249282266a88a461a21a7f1565b8fb528fb88a3d5a28288a1c638a32b52e5f0812968288a3d8a1fc244feb3122b76885196f3f2749aa223d9115ba3d7f130a7a5e56245110c25bd3d7e4ad4f59892a122cd1d8b9fc294914592d84a3c47afe26129a7a2c4a5632583883adc8f0852273951afc47a1e48acda228c59a1e87126bf0a5878854895a8f10255417cf235a8c8f4891156a5df6b90993ee8a26a8b3ed2244e120ab9a927494a4899f75108f2fe6a94d848ea52c1047cd62711569070972948595a0e8b040a5e57091114bbed7214b2d4744ad4b414458a2ac4892eb327c4b96683859ca69e8b060a4d5a53444c444ab053efb86860a7c4bd02889139aacda2505691a23452624d5b0728215a6897e919aacc254915985112b354f8ad49b042b66a3054195a964ad7)
(k 9 14 0x62bec26ec58c8c50879bacc39afc315359ba6e031d04fbed8a28b1f09a9cd3f3768c2416e6b2ac91a6e3e0c55763b1909fa148fd763b0128b0d45a1225e47a3f551164bd234d92356d15a21459fa4c1670f43cbdf6b908e8fbaacfd8a688b90f6c534646404ad016647c76ba8b9fae49fa3a40682c555961434ad045d763ab910d48972bf172d15bc4c4d91926efb15b3b4984fd26ad0fb8ca943dace5e4bc2151e4dccc0c19bb461a23e033b21a2151e10a7197862a6cd112e304e6ad2266efb4f9015044ee3e4795d9fc4c2cca54591340452c66ba44d0d4049fc650a27c8f21a8ccbd2f3355b5c8f92b598b34057e6289295afb5293523ed131452e1a2b50113e4351f50cf69539afc4ada2244a5a565f1621ed02958689526b0d14139a3eab80ace1225cc72acfb0875196ed10ad5292e18ea551851a9556c516e21a8709d3dadcbe2dc404ad2461a7b16eab3facc568b32740f296accf70d48afe2629e9714612f452956e25cb70ce519dd571f15616eab15a8ea942dd1b2335c4c5696e06b4badca28d1a1a1a9395842a74ad28c2c68686a4ca7a26b745afc5f9464990e05f49a7617c629be9f2b0dead23292c052efb23a808a7c65134051643df652c52cad6e2570f0ce7f55acd7317))
(k 8 13 0xa513e0738494afb63ab40ff1d8387f8987f86acc2cd1789837c4d8e12a7b1f61abf22e6396645d7e24b172563f852d3d0eb315ac77d843accc7838ad2544bd2b16717a2a4a56511aaa161ab904f9cc2cd0e3ecb339b1e122b42fcb3aaa14955cb445c8b318e8bae6024cc16745998aac7e768586839a142fc2b68b1f4683190f5b23f3b42ae5a22fc2249721458a9516b9044a15722c49d5f95b0d11713a4294a8b5cb1c21523a2ab622ead22eb922f0da58a52b556b312e398878698e5c85891ab92650a1150d31cb9132b356b462603a9f53ab30852967e6382069e5f9671d8bae45297220ca7a9292c741f56221d4a4cc4c58a3a4ad4ab959c1c8b95a1f562889175f92515a446aa855cc3431e6a9289aa84ad31e2610ab15cb4616b7))))))
(br 134
(br 91
(br 92
(k 8 12 0x43c29eb341e1675092c2e0e13967a2d7e09287da79fc8b3ac2d66b120229c8b468b3589010f250ac64a41c24d422fd6245b3c22e53cfa7f23e1645acceb1d13329c46c050a0bf3cc764a2ccbf41ceb111a241cea202852028d0e2809d63a22c369a28997e3460f0b33d6222cd12aa2334512f55688c734436a2d62344971170746a1455a7642d5224c976889322d632512522cd1478c708f978bf85a2d1218e8f67868c2c8b839d622ad121858cf889171571111e5fc2c479521bd114eb3c88845d3cd185c1c849165188fa2d3ab33a951404809f45990248844d56022fd4b46623330bf33dff091130d6bf9f99e59c5c1acff14b44cd7114b88ca529cc2e0e4ac97c450b59b450a45c556232f095b3eaa3cc749484ba3ccf122b32fea29091d17f55888ad68c2e4abd)
(br 86
(k 8 12 0x3245999e5e9930b03fc5d6628450ac53967c740d2b3af99e57d16166cf12e0a2b34ed7cf611a58a2c548be5f91e7b9d8b317a68cfc59b3e17112022d459c5c599019a8b33a9cd920a12c50195c74898bf9d9cd9f090474e74d5f913226ab5983485f58d3c2369e53e9a92afca7c1c5e8d12f60e24abd17a5f59899a2e831625ec957f2724e4fcbf46a4b13858b32772527655a9c1ed0b54892a3cbf5e8859572559c9c459661ecab4ec5fc2e4a234b18bc4e22910ea3492d8095b0afa2cd1ad88b2ad3ba6c063e2d4c72f4324f646a3a8b106458a1234913d9294852ed1899134049313e8317a6b09dcc488a034d4f9ec20d6b0b0b1988444a248a0d01a6a2d7eff)
(k 9 14 0x1831d0c108d89a26771111d9595f25643ad626f91f2888a5abf1733c889d63a42c2fa9f4b40c45e1645d25a59cc53ce69c832a4a737c88922e6588c4c5366a11e4fd2cab92892d2cab88895a9e5f0fa8f85c9d2217c215f28888f17e167d11642814e4a2972b4662e714889290a913ec742245f48823ce691458afa1488a2e4454f85a5cfb1309f3e51210b17182f93ec257ab30cf8e89c8274974b92c75f24e416a7b22e771d8888b99f1d22275222b5222bd858a6be480af6124ec9da268b226117929cd27958496268ba5be41d6722f86f93859ce48b8988eacd030df2792c2c8991d4ee4a25ca6a244ae4e8987d8eace2e2564ae4e89c95f21f43ec741f64f251113ec4e16bd4885b1ac27d1d2fa267d162489313e6261a4893e6028b0fa19e811f291a4a2633c3286944a2e02bd08b898519524fc454d4191d222a69f28323b133ead5febf22245d4d44df21f287c4d0e43d0123e20d31304a5be57e9f7f849656f907325a4a6aa5f59c2c405664ad257cc247c885a454713013c5b38d0cbf4fbfd7ad1)))
(br 103
(k 9 14 0x2d4b13042f4ba12b2b33989be51d116858f94748ec2d6a87030c4d017c8bd4d63a9b51826d7b0917b1d16a4ab260e4ccad8a32a616b5043a8d6a474754ec4c474ea4cd1309d216671d5ea6e22b30f9475463e58228cb523a9d888bd41c7cb06122544a8fabd041c2c41a2d3a26f1d4056b1112a5ab05fe2f4429f28ec1c3e445c753a475015ea8c9ca3a13e8ecccfb5ec441f5021feb13e52ac14dafc5899224ab32f4c985842eb264ce63a0b13dacc3a8bd23a999dcf69717a1ed0b59a8c166758585e98259c94b53da3e2204b324aa8c147a4e562fe771d2b6558a995349cdd2f7d8fb13ebf9d9ce1211f430f655c4c25686446262c42c52a7b9d8b50ee7d85afdfe1bd250954d5622868d272a1ac626fb18e2157a0cb254d563093fc89a664bd0784842cd46f24c98a025899458926a192c7459913474ea9a821475599f68a06d59c9c98a3b3313f3b27e1debf1392858c9423cd20eebd2ccf60f67758c4df7114dab42f63a136215f70f0935acac4a97a1668517a8f95c2c1514de56933a8a1428935ac760e20c3ec7da6d1a9503ba348f55ad4498ab256935ac75821564998e710eec10fb37a5449ad431d1e1bd3616a8f25c9b468214757f9dd564ac5aaa5271d0de80837a4b211ff014b88e9bcff4d82aa858ecac97a6cfb49af442cee4a92b25f0b0531bd2afb4b88ba555612a8e9bca1bfd36b1568b124b1d0459f7554293326caaa2c9cbed1e7504753675478899665f9367dd550abd0ab24c9b3a87731e8a8b9595743489323c9b3acb41d51e2c46f4b9265594344d3755928216c73aa3c970b2b1cea9b13b54a4df6ad08ea2d524e8fb4988f55ad622b9)
(br 100
(k 9 17 0x17a3ec7dad50eb3045a9cb33ed0e2cca724e7fa3a71166539f74d48b14126a92ad2a166a95a88b0e29f1563a87143aa58ad710b27c45d22bd598389431d27625c3ed0e4face2e25cbd13e22d1eb385a458a14e7fa5413f3329df2c56bce421d6a1133aa440fb2f44d0eb5598972a4fb0a68767d4f8045cc6a75d44952ab0e2534fa9f4784f9ec4facc93a2546b56b8b52cc274a9ada9c4ec45cbf5f5191f131460ee8754a2e13b2a5063ba8c54a3d6aff14e16aab4488b21c9d9563b85aaacda8f54b5c479133ec8f548970f6a945cfb5190b27cfb45d6611e8727d4e9162c442129512a5aa1d660f67da1d8a166bd254c52d5ae2ccc511e588955996ad785c1c27cab23a87048bee2e950f94750eb55389107d8587f1f652e129f21e2e9507b21e7caad0eb5598a72f424ea79d8424a7498df2b97884a7ca37f87d3ee169514e4bcff518389444192f4ece242d2b6f4053eb56bb040ea888bd60a3e164ecab09f2ad672f41c608256569f59c5e1244c8f0c727c39a2e8a5ac442b91a25c8f348424ea9731cf6254b54fd0c4789fa0c34a3d3e4bb15fe1164ad2622c599165f3dcbc31eb616b2116b3116ac14f937182a749cec388539e4459c65eab053ced261175b14597bec9b9356391f3b4f8448754b89745ccc27d16a7116b555c4412f37a5cd625f092d4f627c3a9eca689fadc849d8b528cc412f453a96b1145844cf68b26236a5427e224ccb597a249d8ea84897a55169755bfc9c8978892f27d6644c8f0e247a8b11095316ba7d96b2f9889f4d47da544ed3eb56084aa5cb383c2daead)
(br 94
(br 127
(k 9 15 0x5c9aeab26c4d97e4cdae9f17e44c308fb376b8795ca2e1169f26da29713616a27e5e9b6889b345aef90a925dae25c4fd2d8a35d6a1f29b14b2d3277ca7da28f2aa232914069a4a826cc28bc458a42c1f6174d5f90944c9b272bf7ca8c4ed0b49856dae9f4592f44c48a3c4851199a12d75590128a97a0210a3cae5628b0d689921445ae4854d4d8771a442ae427e6b97b5c9f8ee9b30901444fa14588b5c889f44450142ae5173317e2ae27172b6a1a9b0912f56cd62e5210c22b857328d73acdd162328525e8c9d4978b944ed61be768d4db452ead0ab898ab4789accc9ac253610b47a7c97851349352734546852d455551a550a2276498c337404949c51a8ca153e26b010c21a4611c50a9f5aa6da242412c9356a5c9d8b516a9ab46169f27697823a94dae6e0de9f97d2e1247d2f40c4bd1b3b6884ace46125c1dd3e85998a5ccc88cec0e2571be972f5aa6daec1)
(br 136
(k 9 14 0x41c37a4a8f15a45d464fb142ab0b9289f8bacc4f93785a4a28c92a027b8bafc2453e998de5a843b44bf1554b64a5a88f305a29f9d8d1087598b53453f5b28683aab2597a6c42e0e1253dc7d0721c3da6e92a6d8a24aada6cadab226cfa8710e25e870c29b9296aab0fa26e4a26d6a9f0719290e23c5aa7cfb0b5987c8f73b26e92c2d7f1d0f951925479016889291621d6ab306f49536c5558598fb010fe6287b5fa444b8b112ebea3522ad8b81f5665fc741825747ab41fc8f5988f628a32c24feaa7b5fa4617131365588d4bd0b24aab4788f10a932ad5a4043cc74ad13345cfb488ab24c899f66f5683cc963a2ac8d80a14379168b9f6c54b8fb26c51c5c518851d51f0b25e8b916ab598fb26c4d9f6870ad494fba2c2e0eb911e3d9370c660a3c949edf62d44796a2b4c20c29f1bc4f8deadafccd5654c4f92f4524a9b12e599f2ab13626d3e2a4550de852d52d55d6c3d95327f5907b56d152e56460d153efb978ab15b42a7c5593e9785c85392aad5a2b72f47a5c559554f8346ab2f4d854cb51ef913624aad498790a64d912614fb0456842995362fc38a6c42a8aadaa8ad1f4919689b25cad0762731faaa5a9f6883ea7c928612260256ce29b5a842a6c31c8f81a7c5898a977d9ee7625c0ad45a5cb3aa8b3059c1cad929f697a2cbc2e52e2670749883a4d5a3dafc12f929ed5a4bc571f4fb494b5549252d5568f13756cf90979f43c8e31d42acc2b4d1428d13c912c1bf8aa9559ca14c13095b28a96c945ac9caaa8b2f3da7e16d7)
(k 9 14 0x13b495071ae4ed0e2fc92b45091a29d89560b5d3e5d1468392f27da25f83ba45013453b41c2552f4fb05ae6f097a6c13ec19b92b92c25a2404d109b58c1c0954fcac2551a9b978951f41f51a9b10ad19db05ae93113202fb2567dd352244da21139ca9a4948ea134d4b9257ca457e01a34537caed325119959f74d5c893d0c3f97f134ac4fbed6608ea4f4d48afcfb44c8497289a241ed7e24abf8e8d12022557f4d848496b31f2fc92a8a37bed721227b2ae2697135849130bb4b24e17626bf11d44cfeab48acd5a26b13226fb0a389b44488915584492b094f844d2b352ad0eb360c5c2b5f625e0e21c345829f59840acc40a6a15d5afb10225ab39ab451e1f47cb4423e9a7cc9449c1d7e11e83b142d5822d60e465252b4c19aacc9b93751a0e0f683a4e4abf8e8911f4c5122bf122d1087245662457e2cc599f29147c9411ead9173467f399aab4489a21fc8f56b062625cb324c9587d227179c8b1928a79a2429633929e53cd19ca0566a3092a5e9749ab44895a0fb22d0a970fb53cea42a8d022e2689d442a44a7971a2ab51d49c1d7226a9709368be427cd19a84589f7d9a33514f45a4a7d9a293a692502ba464a2451668cd566ad0b1a294596a329483892ab31f645a5d02122ad2a45f94b5552d928853e8bf7dac442b45270705aa1c7f5987d0fa8112f30cd52e2b5265142556a16a468ec5168cd4929252d7457d9a2934fb05af0b)))
(br 88
(k 9 14 0x5593e950fa4d8871469b5ab4488813f094a87d5acec3e9231760afc92851a5f253e897a8da204391a9b11b2b9787d1948d9db052ad70c71824a85d17d2756acc2558222e37a15251664ac9d5abf48888982b334437ab4608569829d8884444ac955a7b48afe262cc3a82fcc637a0c5f9d49542c1c2b28583966a315641ca363849c1d7e1dc41c932fa2c5587737c945ad0737a552ead5c81c47d3da7c18f2549817e9a9321d0a3d8c72fd2a2547b5ac1c92935328fa1bc37afc1f57e8d4a8a6a542557e9f5ab04494f624a91255661dc3d92983afcd14984bd8e6f558b330498982fb09aa228559b443450aaa859a6359968aca22853cc953ead6bc2c4b9f23d9361eda222e5f3e57e1063da7c7cafc262ada7c40eb69b3db5d6a1134c56ad751845aac22c2552f1312a9b5c933345af3f08b11655c4c11743b2a557244509345ae2264a9ec44d0a11b134a52a8b5fcc55a1f4499133dab44fad445c734f9264a448c5cf69509f5a8378f7294aa6c594fa1464f937334255a1264dccc52e53094a8a309f9b92f0ef2938897ca52a9b5ab5d82ff)
(k 9 14 0x14688acc1698bce52551892a8d2abf0a250a1649e763fc9db5d461ae8913b69013742b4676d726d4e8d88b144394d0c2751a210e7580ced36102b32fc4ed2b42b4546042c7d9ba3da220c7d5fbfc406860d1104eb6b9b83ab144385f4dcead19789bb1449e8697b446897e7b16f56cb7ad73780a3e769b88ad4688a708d2ab45ae14e46a6ca5bfc4ac46ced7f0924a8494ed74a86b90929d0a510d14adae8d12b21c9b9a9fea1628d102dcdda25fbfc46846b163a938d126e8713768ca5fe1a2792128ea14429a44a8691858a11e7925e6968a36769b5ab04628b9314b56b8b90d7978d7a6a346b9722e6731d5689fc4c4fe26d722e45ae423a56a6c8591a1d63a8f5c8ad075234a99fa3c4d95a26ce27b0979d469ae91a896bad43a89f8f8449a48e88d80a6cc22a430a5dae8b88d112899728f11a9b27e54b5d6ac58891d22e5ac441028f14d4751a775aae45691387a024088f9dc2d4a231cc29b0c74d94d3b9a4479373b936818e8ad26e9f405170b94091f3b846a7d36b588b158209b8884bd371159ad45a853a444dad566c11ae404de3fc0e29f259fed7518b329c29ebe47c4c4056a45c5aa3e26ff0a24688f9292f539371531d4056a9b1374786538a4a4489e9844da9d1ad78888523487840acc2069ea78e88111f1189a1c5aa26ff0979652b43c9ba569f2883ca2657d2f889fe852844f96a84a34ce49d1313f3b23a5abfe029b60b15f2ab))))))
(br 98
(br 124
(br 146
(k 9 14 0x479f622246c72569da3e3a9b0732ec241d5824c8c12666e2fd09444266232f2062a6233b01768228d35530b4789ea841d5362fe16a90ba3e8bf8ea169963828c2d3ad71078088f31e262228f28c47a7e1208e9ee2237cbc4753a6390e1469d37c8c8ea121b4688a28588a7d3631c85a3c31d0a444d11c43894468937372744db1d3240d091412ec2c54c451e9f6baf412f53a649593653b068a4f8d70f2a34445191735d32d110b45d066b93ec14e9090a18e93e50ca5c1daf2f11318d0e0612a5af1117b094fcec256c13e89f1a2d74e9110ced15ec2d1e23c10f139da2e2763aa3e1739142a7847ced3648e0f1d27c26d524ecd189923819238388f85b5d8ea513b13b1113e4cc7bafa4647c75360de3f91f2b18250a5626a52b069e4fc2c8cf5f4d91f1d8988f4ac998de2f4a197a470906f294bd47c2c9da47010715e89917a854d8999ec45aeab)
(k 9 14 0x1175190b60a944f97b0921643e7a29cff8e909518a71324ed1a4cd5248c1a28d63ced4e9f27a8ea9410a611b67a0e24695b57d0b338eaae2227aab14e475570942c0e31d55a8c53a162131d4fb0656d70ab6089d93a9f2ae224cc2148d4dcdd2b17e95d5c3783bcddfeab1fe247556b84f93355b5c7f93355a6c3fd32bfad8ff2ac559fe772fc2768f4f93316a8f55a6e6f118ec0491a168b9a26497a14a8f35d5613ad12468bcf45386b63a731d21e1fc8729c8f8e89d4f44c94e8bc7672ab60864a744daac478a37f89fbfc7fa3d5621c5ebfc19ebe9f9337f93f26446ad51eab4d97f1d116638a735e468b8d77f87f0fabf3fc5911e54b5d7a14e9d23c51bfd921fe4d91e57cff9995f53c744394e47b24224997f91ed755cf623130d788844e1ea53245297a4cb5e464dc599c47b10e42443a9c89a6e5094e99528712644ca74c75ec8e3b07))
(br 100
(k 8 13 0x9f45cff056a7c56af5ae052a2d5aab5389524295a7c56e32bd478871327315aab25685a3d672f247070899ecbd7f89721e0f0107daf4b3438bd2a4a707b1f68797acc1ed0b6b90935c52d15f69f398bd0a9899131330752a5c8f9f69f0a2c4e2e4fa9d3a10756d667b4ec93a6e809ae11f5e9ee5e4750911f3dc9c2f516d7a984d5224d54b1f1af019da7c4f84c5ae89cb489a0e8cc755226aa2c4d664dcd723b0725a9aaaa4fe8b135ec2d1e0d6117899ad5abd2328990b6b8d747cad4663a2d73f45e7aa91339ba266ba3a9e9135ea8c809178f93b6ba7dfe11621d6b3729c215667fc041528f29d4b1f14a2cd0e53859a1c52d665e952a547c4c89856913354f82951f2d0ee8cc7489cf5522242b52e4d53f42ccc44d1238a2d095eb5d5711)
(br 94
(br 136
(br 146
(k 8 13 0x809af3f113136c72e67f2318e25cb328d731709d136899bc4dc0e471d0de11707116b323a87a6c43d72fb136d743cbc59840cb34895a6bcbd1e47493a06914e856c244be0f1d14ad7639ec4b98e598976b8b38791d34493acd1312790c1c5287b4bb5d1e2263da442a51ed75fc2c1ed36478b31669d2168f07b39a6e4e31c5997e9d4d426d7f038e8a29452d3448f31e123ed0b2067b48c528913da3c2b49b9194a1cc9fa14a1c0cf6c76ba7c11eb92963e29449d1eb95986d224850a58f95a42985360712a67f1d14a4b536ad8988f12d4fd2ead2a471038c74b99fa15aeab)
(k 9 14 0x27cbefb15647d3e45c8fa7cbf090d14d95615a4fb4632ff08ba768b26cab8f88783ae47f90955859224399f48f4f89da5e7fa5c7d8f69f2f847aad72d71fe8184e9ee2e22e4fdfe55a355a1ec9faadaf132669d8d77d8a535cff5042767b529fed1464849aefbad8295aed12126bbee6e3fcad847a7dae45dfe91808a311eab1fe519568d28a404ad212d7559ec465227f8aaab5194783da457f0b89cd4939fe45d7222c5ca6c7b173230d1938b931daf0b83831d3e5197c25c870e69f9bc24b91372e52e31d3ed77d84fa8268c9c31c8f4f956d7266ff80843c04d72ac2b4a391a2e7f884ab48f55a34488ad35e8a4044b91ead35d567b0bf23d222aa972aa8f568aaab68f6bc2e272d13f998b905f1ccf64d9febfad842d4c5191e28e464fe668b9b9531367fafc4c89923d2e2acf6d70be1164dccd2e27cab59cde0227f3b06f4d82ccf67335ea723052a7d164d89b2e447a955631cad94b533dccc2acb959c263e17f0b09b5fc8c40d2eff09b23cbf90851c8c7b42cab9fd0428c7b0ffbba3d4a11eab5987b1fe5593a972a67f33899090719ea6e56cb92f321a0a13230971465f1aebf1168fa0c2e0f1d))
(k 6 12 0x68bfc938b9184d12452e2cd23428ff3ecd74c8ada4721135859fe9111e0859aa6dfed156cbc919472953590852a3da32541c4895a8e91d1419fae64a068a7e469b13f4dcb5ff01))
(k 8 12 0x136ad30431e3b1f09ba3c9ba6da227c909526888eaa48ba7d067b1336389bab5a29b8f93331c859334daa50315226d3b9eb45ae40c3d88cc753d518439331d4daa423a994db1c27ad73d93d2b536d189c446088198e97c763e26a9f132c76b91d08d4da644db1e0240c136b59ac044cd3e27e4263a2f1f047ab51d81847c75524fc23460c75329b63c4c80a4215ba090199cd498a028ea7a5a9333f548449331363b5e22ab))))
(br 94
(br 128
(k 9 17 0x35c89a12424ad5cb3cf911f44cbf5b91353c25ccfa1a555aff1ae5c9a244cd77d96b110cf898bf182b315b4384863a7dae2cc156b318ead48c4c63c262e2ccadafc23d3e8fa6e9b156678f62a82651ecf2dcab1567b16e468f6bf2b5231312631c9387b9da3d3e0f647a4556d78889fd0d1f16e2228d8f86926e8da1c4c4d9324594384a3c3593e15a6b5b8973051e06911e8d4bab4348348ad2aa3d1a10a8f2334312b1f4fb0536d111e2473b51847e9b3b11f459194f86b22cd35b5b95b1229733e22bf11a2648f4f88d11f48d194da7d82d77fcd463972156b32fc5589d2acf62068f2ad3e9b276b909991956122ab3d86389b558fb4ed1e9109fced1e7d4fb5e2213eb32ac368ae28e82b98b93b17e9d2ac6793a33d1e55a6c99a0e05490b114fa3c9d9d8c79188f55b5df3250855c8ad479533fc23c959ad0ab95f891a662e656855991f12b4de12648854d5fe8f09d23d374289d23eaeb309b4f8ff5ab5d8235c27b376bb248f91f5f96627d232adaf412261ed7e6b8d72cc9b3e82e50b3f1370317e4da5a23d1f0755c956b30cf4dafcd79f89b09733d72bf9dd75175511e8f89733d7e5989708b3044c9175b47a7c47aacb36bcd44d84fcdcfa5f88f136ff09b3d91eab6bad62235c6b9419196e23cc72e59e7509d1aec72e6462ccb95b822e6e8f2e59e851234d9aeb58382467f1f23c4895a47acc4fd0a47b5c1cd6e4d9031cd2726d662d33b6ba749f86b23d9e11e9f13b47b3d7e48c3f89121d825691eab11ecf5984291ef96bcdc8f91e47c95a46cf4d856a4491a6d7e26cab030a14994dc8daec70ab2dd232962ccbf26cd791dd49d96b48e335d9f85bcfd3b818b31375513649ab49da56b72564ae768f678b38bae64b1d)
(br 124
(k 9 14 0x8f84a545b91d217294388714a488cf2912252a74fe21c44d2748adc49d2252c2d1e23c85a1c27622444b24a49d25a6c214954793a9167c9412284a560e09358c7493a449192b67a6c11ecf11e639f4ea2dd290b759a745ba168f216c748c4e4abf10720e959e8c12644bd36b110a9f1364f84fc244dc450b4c89b24d833722210f3b14b83cbd8254899a5e1ee77114f89117f112a4153611662260a96168f0c14844dc8e068992383847aa44788f83a949f85b1c23c999090b41d221944ec1d6244c97a470742441c655993f0b60a5448526919232ae262cc95ac29f0933293a24c7b63afc2e85f9f5268f13ec1858b112a48acc48cca9b1268f0bf85a4648d269d25e26e46c78384bcf69b27c5f937370934d8368f628a6d3e8f048afd3e4db1c14c6f4daae227192b5c85a124256e14b2b2564ad1f09216478a54eb5e0e13e4ae168f17e4d8b72229f10e4f9230b59911147273372576152c2d1f2709b2ccea1cc2cd7e9d48c4ca38b79589b4f89b2dc5bafc4da7e8610e2dd0b3f97f4716f2b08539a7d6627c439ec3aa6c21c739bc2c4d9375289bced3e2956e25aa585cad1f091325283da5ca50438f72f4caccca445131114fc8c10a4b52b374fc2ce629652c2c5f87b59c1d3a12a4288588a7c0ba3d4890a25485848428f54b0b47b5e4ad1)
(br 136
(br 146
(br 107
(k 9 14 0xcab14dcccfb11e4fd3618263d7c8f2fc3ed1f3f499034fc56a3cc73dcec6397225c9318e9b8e89724c3284f438de9b588819cc2b536c73dc8c3451e07345a4c3991e7b569211273f5c8608f68f14a8b0ae214a924c1b471279ed1f3f4d88b2529b1ed662e43dab41c52608527ab4f69b63cbc38852ab471308adcbc0f642d16ba26e072339852983331639fbec1363dd0cfb9f8ad346b72f1821f54a1c47907136c9c1e55a38c0cf73b4787b0489ed372325e296d630430a948185f429ee7626c4c861429ee46ad63a7c5f966132b320e930f69797e97328ad12e4bd32b30fa4dd455690968a7ce624cb325d7213e712e48394a30445a953ead638a50d10cac752dfc2c27d3453e20e60994d1568c73454a7b47c2c4792f14c9fa3d7213649962978b34f91e244f73f3888b2942b685294c21668548cd4598615286126e97abe794bc8491829a1456e5e8b27cfd5aab)
(k 9 15 0xf685a5c932268b5292323f2f33d366523a2ab0307b81a6e5e85a3c81a128987b42c85c4d4a4bc97b3d36c70de6399e31d3e18f0b27c9793f03478678cf4d9949d89f4da3c4bd2e678794f9cc1ce161cc9b4fb1e1227e9742c42ce64d91ecf89bec4785b89d67c0d2244cb733c4bcf685a3d4a23a652168f4388f10397a1ccf4d84e91e0894e9ec8f4895acf10f43856a3d0f8590f244ad6784d87939ab4894fc25f6b309f3c91215a4fa3c2168f56c4cfa40d3b49c3da161293dc5d3fa393faa8c78ec4d2233c5152931cf658d1d0f0479f6129f08f40cfa23c49a750338c7536bf02153e8f08fa5c85a3d5a1828f2cd3e738483d88f97ab50f10a16a75216129f4d897acc3da5e2ce168f0e65546b26cb39787f85824e4e556772f1670b47ab4599370f14347ce60e7275994b26f0b2964de172702cd54eb3b47a7d4ad108f899f626c2cd37073ee5e2fc9320f21858a3588fb49d3b0875196e33cab2bc4c5ba0e7dd8d2f0ab3ed0ab11f619f414be0e19f1325e67beeab03055d8cb1899637dc5d2226c26d9efb0934dc1c4d95641d2624cab4b99eb111341c4792efb90a070b56897d761e44d0720e33c45937234ecb795554aac548cf5fa335d89cfc23cab276b7276cf899454fcacd2d4183c0e3ab9))
(br 92
(k 8 11 0x20e52df67509733e2616ed1838cf11a977dab4938fb3452ed70ad1d626688931672f11e519664bc2c56b3df75504591ead8993943c1d4ad4586f4dcbc4595b0b8381b6aa39a3c54c3c33ce622d2ead7d885a5c459f6558fb346168f6ba9456cfa8f90b22eaa22c2b53f45aac11ea5558972cc19d2f4291ea545c65ae4fc4b90b478a52cd6e519f427e853686ba14aaab52e23cb75989b1aead28c5691f59adc8c95a8f52a2e2642c6f42446a822bb19a291f10a5b8ceb32168f216d752a2e0f1d)
(k 9 14 0x9bbec4d4f664c4c89afc7d89f2f8fb9b87b0f6ab89b5c4de3a26c9688f64a947d08f7da451d08f7db3e260fa4d5231322e19e7d5abfc4596a3fcadad6a9a061fe3ad6c3ac4ebb451feb53ec757e4cc99c2cfb14a4292d207453e84db044fa1655a3d6b370bf08b16a45cd54a8f8588b7f8a095d2d63a8f55c4c7d84f957333ee8a157272a4a2d4c23d564dc756a716bc647f9172d611f5d8cc744656148cd4479ff5589889909488919bc47a4c4c98ecf4dd1442e6e217134798e1328f226c78ea960e18e9b8ab89cb41fe3d957139e89faa7338cd14838a589907277138ed541fe9da2cbe4ce329b83d8459ed1f0b04bcb66684aae27356b82a6574799e23d2d4fcdc29433d27359bc244993e0ca27d8f553888f27c23d260a9479b4734fcde6ad717e6389f8ae27e579aa3e161227b085cd4e6971453da6c9a9554d6168f67c4df6ad0ad2d6120894fbed071f697a162327d4fcdd4a0fea5898ad25c2c47b4bd148992f27c971fe6e4dd1ea512747ad5ae266d714a6bbec16e4ed3f1f08f4fbed4a84827d4b1f7f8ff3edaf5b09f2cc4fa5e121624fa6dfe3ed411ff2f12759c2c52d1e598751cdf69f5289b4ec27d2efb08f529670b6bcdc4d90b598b3608a526cf6166a55b8b325d0b14ab70a54b936ff5682c5fe976bc4e6ad1)))
(k 9 14 0x58c666a7f87fc64b95bafc5c9192e4ad30616fb13d4a8ff23aa2848963199acbd5a1fe9ea5489ab42b61626dff1913614524d24c908f3ac655b1d60b5c4f889c2d6e14d52c2d5a2cd131672b0d79784facc0be438e7378ca3c465374fb5d830b02c46915e8697568d70954fa6d82ff9ab449189baccd7182137371464db1c488c960a3d9ead15a528b142ae63b0712b9b91d63a524751e7d9234a566475295f87dcbd1d2c57233c8f1720b7a7a3c59c4d22bf21e27c8fa384d51e915f895a8d7206391ea590d349487363cd55afb16e4f97e5344f946c11274f84fd6c39da656a5478ad28c489694b56e5a4a349d4a8f0cb2921e43d1e51ae566d1252639561a29f91855a442ad293ca7d66484912d62acf62ac7b24e5eb14b8c707d4f97f230b132a5c254ad398cab34c8d124c48956974789912932a545692932a5c8f15a4aa7c6895a9360b5e1725))))
(br 90
(k 9 16 0x192ad1a2b741c5ba5e839a3271924d5ff0109926d092032783be43448f2ac9b2e66228680afdfe19ead4062627cb3345ae2267dc5c2b62644d92b33e44f9625bb4696166688ab4dcc411e5588f2b696cf599a313098a029f3e57eff16668b5cc245c21d56478b91730167acc1569b80be427cd75884fa9452a3d6ed193823e6220eb768a9467856b3d1e55c4c26267c657eff0ad67ae42168f2ad922ac89089a8e32a50a323c9b9d846a3d57317fb5d531104eb44d71135697e09d9b51ea568ade2211e274fab316640d1ead2525697e444a4a429aa029959c2423d3e2428f0ca44c4488c1d66a512140d4a15b0313a52acc4991e56aa622b967885a3c50906870ea51d0ecf03a91ecf2de2627d36bf16e4f89f4d8a3a3c47cb44d96642d1e2168f95847c9d3e9d52b443e89d55c05f3250a940d3640d5620654a3d9e1f45899e7cb0419e5b9f5f3250fa1f27d5b8599f2549f4b96783eadc2a4fa5cb3e33115f81531156adc2168f2968759b245f88b2a5722748f11e50a1c3e942a50ea25685a3d4ab959b3c6796611e8733cbf9888724cb709d3eb3d42f98388c98292a7c8189f13f8c8b92b662a940e22ff05993e54c4488aae3213ec109f7f89f478b355c455ac96b85cb3c27dae59b24f910e2068f5c82cd569b7cc940a735d925bcfc5fb3d521aeab172cf59823d72cf8189d9f4b32fc9b7cc444396e10e8f116548479d566b967c1e031d)
(br 86
(br 142
(k 9 14 0x45c639fe8bac4cf23227cb331e4a305fe4d494b0592d70a5638b724c24c7b36a3c3991e9085893349a5849483529948f95accaaa4a5766e18692819032a6a49842926191a6e56c767c1c5b9036783fd1659adc1ec8f5489959b3c458c75884c5259dc0c9db1d6e14f03558c713b81c959eb98985989963b2439a26173255490949484d4d661ec4bce689a2e0627f252aa929d441a658eb7026299a5d758e27b092972581b3e0e1569f09a853266bb254fb1c31c5ca2d4a31d32033a2d4ac755bfc4c51622e9a13e8f31e764d49acc53226a9f13223e5745acc29d162268b42b1d56c96bc4460888c7d8e44c9f172a931cb30f64f98e44c9745bfd6e27c95b1c2068f2ccea42d342ceb62ccc789c44425664241ec9ba2a658f071563693e2e5524ac95a469b6383a895a469b4cb1c4d922ab598b34ec9dc0c1b4a98c8a99dcad1f25678b341c639494868a7d11742bfd9301)
(k 9 13 0x16683b44b92645352968a9407b30b1cb95f8b931c28ca127e52b368890ae415da3a6e9da7ce6c77d84fcdc599a32912eb91321ed3ec703d9858eab6bac46b97e26a55b5d3e2ad355985f93ed781827ce69dbed1307b0f6b34c8aea6a854fb5d8e31c6393eb30c74fb5da2156b313b2169dac425d072ccf27568c245990b63891a7d3b29685a77290f697a165a5554b6768f16647a76c768a9441c6d81883c2d52217076394b1628b4ed0b68ae448e964595622ca913a94956b312952b44f61667b27e8f89d2e57e8b58859afe17135bc445998e047bed8e59c2d4a246b31f6c75889f0fb2ad62b309939b1e6a143351622154a2c66ab326a050984fea5aeb1c58a0e1633b4bdf7039490945e0207b4795713162b9109839f68987da5c8f2ad726d090a6a7311ea50e647a6df69f0bf8993613b7da4c9fa6d72a90737d9354d83291e4d89acdd0b4bce6fb8484795701939212168f0ea3d932859192429a995629d28e296323ec3d94b4b8b8b12967b81ca4ab89acc4d90b25e9b83823d3e732e40e61b45b9dc2d1ea513111f3b4fa6df626cab08f4d6970b13b4190a3ecab4d522b189b1e22cf))
(k 8 12 0x88adc95b3c58be4a9863a65f33119214e3ed2d0b5b83ed750367c6413253a4af95b86531d9ea110311655b2485956c78c84e90326d0763b0498a4a839070a72651e63cf427c9b9b51e63c9582a17cb5c11e45c0c47b1c9291e2c50ab3678459565c632b714626d194793d495195baa422e7b210d6479362dc8ca3d1653b1c6796e2dd1622d1e53c0c40cc72328b7fb5c6383990e89a2c9fc2d6e14b45b1d0367c1e22b9)))))))))
(br 107
(br 85
(br 126
(br 133
(k 9 14 0x84b1c458611668184af46494a24cc97c9094bc215929f08b3dafd66a11663e6660aa9c592b326af984ab49c8f9998f98490f1f3330953d9ce82c5045bfd0f2951e2ce12b918a4d51d458b333c2b5924458af9998215662fdf2a10896388f25ca5959f2c5a0895a6a96af464acc2ab3556b3ca498a14262abc9aafe56f984c4c54d135f84c91a9514a4cb14b9958849333529566254a0c4d8e44422d095995acd067509374255a1119bc24e289b1c22649a354222c297139ac255a1528f1fe3799c93a97094aafc107419388f8982653330c4dfe0cf3320c4788f19e8313529530ca87ccc4a88f54889a3d1211e329a44d9450a1cc9b2a4512fd334188b15f331252888cd3147fcc444c7fcde6288afd320e2ad31592166bd19f29061315fef919e215125155a33d371118a3e57a67cb4989663fd352bf1167afc3148f18a669c49b8e2ad7c89d2b59ec999c3431452ae65663897c34a56485f8e69531484913a8a824be22890ad44e6a4990d314b9408c52e497c351388a5c62972a55e8952b44d6526485ca14cd88c359efb0bd4b84988f89af54a2844d542cd292b90b91269a9c61e4faf4389420e2915eafd6607154afc135a8afd3240c34274e2488a0d25025285fa544eaaa829c448ab66ab3678712bc8f2940de850cea55095ac7113a08610cea15292b5844ace689d0502c50714e92a4095acf1419383dacd13a589388fa5c4cde15a5e91f4b49afdf325)
(br 125
(k 8 13 0x8da32a912b0d112568c520262a955215a44a958e3347b26a3a98a898685290ac910ab90952b53f350b942864cbd9b0d67823d1a3d93f47089468f64fcec46480a328d13b29a7e6609e25d1e8d1ee273f10dad886a33339fcbc336025c95a6284b517130e26292b4d3d8a921442d3421e3697d6d12405192028912f42ae443a6ead254232874de5ec54b8c52e4a6a6a1865b012271952d4d7b1118a5f821512c912eb9097398c951b14cf4f89fa4c4bd8a214a58d92f4fe33535e87b2958f05)
(br 137
(k 9 15 0x4cd665eab49fb14548a759a844494a0bf42acca5508a962d041173554d7a2958e22442afd6629e7f011125c8ca80a822142160256a6566cf052c04ad9a90127ead28253a958e19a52c04a0b155229d3312e598f6cd3161a213530f6aa91d54e5aa0d6c8494e2fca393d16465534eca6584bf574a7424f6141574ae8b4251f3f5e88523a22495a0cd4848854cacc428cd215330d67c448c992ac8bf9a8c52e45ea5c5ca32a533eca132628a764c34f6038a9ea2bd044af6a222cc798cd48697e5e89963c451a2fc52ae498a7ec51114494a10a8b1168f9faf44c542568a13148ca62ad5289929d12c78e852b1428ccf5f8852251911e4c8df2b62aa414254c750a4c53d4c839a658a26aa11328915222c674c53295146c552b1e82ff095966952b59a10f1f2bc6f63854511448a73891f0d23a48a22ad5e95314e4793b54cde54c32ced4b3113b2d71d3786399d4aa123a28c892b662ff09922cce5191e9e86f0a2992a709448a7424991121bce28b56c458a1224e53d2c3354c52a56b345461a8eaf44495a4d51d50a62c71539ca7a2966226463916ad8eb161e234bd22219b3538ab4c52843a832cc66a3fd8a14262c74a2c448885550cd6d699095116c59b89fa9693d7e6b09091a584e9551c52a4fd220f74b50cd6bf255f88f17a7114a86a24aaa7aa10ee2bf3523a57e6a712bf1145ab45463a1454f5175f88b145685e93b0d28438ab4ca284ad52840a5c8fa2d8aa70c59ea6b09648a5051a757f3108f2cd9a5e8ff12227a6723ca330cd493c2449cce3d9bd7e9514a4293b276a5bfd256386f1d41bcea95137af9268d09995bfd7ea108f08f2155263bfe6222c63944a908fa9c9d1254c63bfe7a1bd533fe564dc64a2249cdf53256ff5fb1682f9)
(k 8 13 0xbf10a9f1432f0c984864c261e26a995f941294a0840a5612cd212c997be414942a8532254712e50f27e12224952448ca4a711254252642502b926a0e6674092629d4a2159266845a04a55ca865f05101a090d087a9d6c8ca96664348ca8353598c50bd80935101a9af50d88a245384cd1e44af602a51324f9018e838a028b26452a9e5eb3648c505fd06565ea246297a63a941424acf5322649a8b9a4a9e5eb38288ca24a0cc498cd45385fa5489a085098a3152a99518475414294154a244a972a599cadfe24b050bf2cd2a12a56a7c38ace4b3516613e8509b4fa32cd99c359f1b))))
(br 136
(br 133
(br 134
(k 9 16 0xb933d2d1f26792ec91f267a32cd0517ca321f2a925d1ec50c725a95988c94b5f22547767ab4648973e58a1e47ca35194283aacc4f92acf569845c95355d922ce975e98a33c5ea246791abf4650a25c57dff3125a9ba26f92cd5a4e462847a5c7cb34b35691b23c33d675515a5c97a7917e8d42cdc534b35e98b19139514715698a2cc934ab269e1922fe26ad17e2cccf64a56ba8b16618a5ea2c67acc4f99e9b166bf09733e668f031c9fa6be4cf999515144fd5d66ad9b89512b1317e6297a8f0cf8991359ab65b252266685999c54b3d2a25d8a31ca7b245999ebf1161e56663ab44d88b568f933d2acd08f44df24bb166e1672518f130638ee67c4d5acd07b989f227cbf598335073344cb367a541cd134bb165a990ad6492f6693154d133d842af51233447a5ebd4b8989732d2625caa431a26bf0e6ad0ad4d8774c91625a7925e6344d2acd67bec47847b24ca2bb337f84b6628315b133d95d21444cbd47aa5121fe978ff535312e51f331ff134b818df68513ead29a2a9728f137ac847dce5a132411a4ce8326e25c8fb38ef136786493c9f15756e6a42b3d66b5)
(k 8 13 0x26a1cd2d48eaabd04b91f2d5eae4554a596a429ab148e97a0fb9a847af65b611f62d65a2d63b5556921246c7047a26b73526af962c4c5755a62945574c50f6a2a559a2d4ad03d8e2776487b5f87db24b556b34a9a26c59a856c255315b1313243d454b4bf3d8a28e28d1ec51682996282652a52cb55acd7ccc44292d7d8715a87b2baad089a2d4abd15da294acd226c563845af4999f64cca9a2c9acd19eb50cf5a9310daa96299a830b323e8215ab35acdc3d8b5314bd47c4e6b19038884a8a5f9ed2b235e9312943352a52933232cd5a07b2cd8ead15acd0599c4955a85aa8295669330e6b356b3c2268f4b91924d135295b0e256a7c99aaea7c3c48916bf59af66a0bf59ab4a688f43d4a27d0f2fd66bd29e27cb356b3e421166282ceaa2ce824f27d0a47842d145fa44e2bd0abacc18e79a6cce6e918b396ab5f325))
(br 125
(k 9 13 0x4b452b143267a23c7192b346495a0ad99b3d6a4e497628cf31467b35533517e5c838c94b95a89b56825d3252cb45688948c54a967ac962c842963225489ab66a4fca50cd8c8a53358b2382b1c5c897a5d9a1ec51a24a994697628ad4e44be7e27f133db345a8914fd9b19066a3d6a4aaa44e4f644b159226c3299297839cc562a923242ab45892e8c8b1154692e51354ad426cae44cf63245c9920c63ba4ca938cce5e11f1926ca958b359f0d113468b9588534f8c5404ac9c4b99795d1624fa5e855689aa32851138cb348097292aa51e2344588d39cd439b144d666899528f05cc654da991b236404a7334f89327b330c639d6e5e85449192668d2669f062c3d1a4fab424b33464c64dd1944c5368f3346a3c49843cf52514e8097361998732664cd0a63ad862ab6d32f4b88f1014795221415cc68f8c98b53152628ad1533f498a9214c72f5282467a25466c35019a8b1c04718c88525d8a29b1b18a112c5adcbce75326a25abf6288c84f11e5fd4e6a8b9fc4cf6314bf2c4496b2a2cbc254719294562a7c2c49f92897a5d8aad27a92829d123352b3d40525a8925334a9d163244d252424067e97629ee46bd)
(br 137
(k 9 16 0x23516b912d58b3c162a9679f2bf0bf9c92e264a79389954b242cc8b22442c6422cb23288b8caa5922a5720c94294646952891471963a9433e1a7c855592324b367c3412284917554b57e2ccf933c1170dafccd0964cd4e231e32116f91f2c746ab42361a2328facc8eaa44487b474693887b12ab19391d54c35922cc8e96212ab193c34a096223c898eaa59eb512a4951e26e64a3c92a32719a9192a45f8b556cd4339092d66acf5982148b56cd44654aff63854a5c7b16a2c4a996b3c1ed2a2be678f6ad388991613dad64e264b554b261a1c4c917e5295246c044ce4e2fe6a8688fd04a917e8d9ea549a81175f64cd4e2ad7cb34236b691886a4b277c8b94345fc945ca3415f8ea2e7f19ab9351131948cf9298b38d923294f90b34fca708cd767e59a2e3a7c9c47c95f538f999a128d5685f856cb4e35b2829697f3f0771bd2a4495a5fc9c5688ec05238f8b5579095fa349188b9fc64f65052d089a0aa42fd532b65a0c644d1e833549c928712a45a91d50516639aa4e2d5533fe333f24ef947af49e91d04bd4e12afab5162fc15a7b4ba2e1a27f3d4342654a4bc755210a6692f0d13f8e9354fe82a914e4c851a9682c77f93f48c4b87322c9746ab496a8222d099fa3c91a7e2355e54c84cfd2e5052d089a095f4b6133f459ed7a23c1bd3222d0b1d2be515330d0afcce3a3261a890675396b8488b4254629d094788e87a652353213f3da9c54a664629c8b22451916952a457e128564847d2158ea69711ea90f647b36833d1161c54e4c95f2bf358493d4964629c9ec249dabe8b64ab4848548c663a8d32282234c25494166cec3999a3355b5f45afdf2c5)
(k 9 17 0x29632cd3142958a2cca5166cd8cc146284590a5ad6c629ec11ec931a94b38085154f4594e5ad345aace32bd03dd3454a958b210f62a56610abd44899af4b3568b52665a955ada242a5324594ea5628bd05a98a5e99b5353d345a8bd3354eb316a99b3e322b47faa653b1425682cd15254ccf59ad6633529e978c5466a60c92fcc582a6422d9266a9c3264e66ad4f62d45ab144754e5aa66bd2728c873628b593b251223254a2c232855e88ccbd9aa70a964a6466a5e136cd4fad566054acd2a66a6411654a3c8566858aa44d84ccbd532d4accc6689f2ce4e22c6319a8e9728f0d2a32cd52b567c345696a668b53364e0da8ead492ab4428b19b64a539010e24d99d6acd8c862a640cb1d80a3211d32b267ab50855a99b25548ad0a78cb3492a0213ecd29e32564993358b0563a422a2a7254b92b49987ba0a1254a7ec511a49e0a2ab275448faaa63d74234c55396b3f8e846885a8a4e4b51d62a9c448e246936b53dc041ee822e6ba0f69705b54e3a8509fd150acd538a709b0f6898ec042a63a669c56b190ad4bc9f0e27b4d859e2c2beaec053654897a6ce225d8b1d17e54ac4598598a27129a7c14e852463262ab4244512fd011c6a20da9b2d4a71c63225d8a7b9fc957a13253b1c63c0411ac753ab456824ea742c7602bd0959e94524ead9886f12a42a9e02cd15a1ec852a57b25099cc42154e4cc063a1bc532b4a310a37d045066e9911a1ed2e1ed9a5ad3f42a9e7a4253f0855e95a9713f8e97aa992b15f323))))
(br 141
(k 9 16 0xa931462a4f2d044a157a2f4e2166b5121478caa554899214bd62c740655ac863acf099629235e8a90b554af429491ad5531d13248e3ac590bfc16a7198859ad5520b35ac064e05fa2e62896288b1632508554a6b3726a22e4b0f08f1bd0f54ad4549272a56ac9679350b547b24928835a9927b2665a8a5a4e39a64b556d92890ad11e5692ab119b35998ad2d439a5592cf085668cf458ad33c256aa56afe4a2f56a2fccf4c89512a5aa6592b385c343364a2fe1a324cd808959f693b244949941946bf4a89f31c7318ecd26a485016491d1cccd40d4c38a8d8a2f49908590a1a83132398855c881628b5254c54059218a8b2d41cd920639ca2c7362a645f93d40592202635ea16b7531274e91a5c91912a4fc9d9213f354349cc858aa3448c52322428f62a9c4e58a952325a8bd42ae42157a63c04315163250a8318a464474c2c590830b158ea35282e4b13bc349f02e672a53351607186b356a2e4b526afb4044d5f6173594056b0d42d4c2151613e4ac9d6aa36785f98afb18a142cd5fc9426d19315f7211538088ca7b015a81135180a7c9aafdf62029b2029f2fe4abd18a4654e21662c3c428713dafc214cd5fcd64a2bc428c5214cd3dafdf6c79194726aa49494eb3c5666b2309799d012fe3243c92b3cbf85a2c9389f04752cbd238ca9c255025649799e673884fc649b80ad48594a4aa0225480a96725644365f014293d24f0d4059222c43616495014364e9d5fa656705)
(br 146
(k 9 14 0x123959234f9661dc3d9666163ab42b66a21e4fcd56610ead63b3424d2e0a6b1126615985fa444fac6460b19a96340a269747af45f8c72fc9f5686697afb2fc5fc4cf62b4cd090d1c29a051347af52e17aad0bd56a7c24433ac55abf59c3442d1d48cb94f8a5cd56648cb366825239aaf339ac2d2313548d0b4c891867194a185a149158acd5a23a1324fa3ab59ac8e02162204b154c4c5893a11ea95a89b56bec11ea989c741be3a9a9132cc9bcd5321528f22659d649b91d13ecd1525aa3eab35588cd11eb540c2e1acf24e5f84fcf64b94a67d8c49c9acfd8a13ec54b890b14c752a8df627c67c346297e6392e52a6431d4a9325e12738a757eb3858b310a953344bd4a6683da943da7438b366a1c49585b1c25a80a5d3e25a5f91d276027b63b1462935096ab36138a02c54f91914ac563a8e470504890aad67880a94ad0a34e95abf2f45f8a109d4cafe12474a380b16460a94aafc4fc45d54489174b5fa4ead152bd2829595a08b23c309ed434b030a85175f13b41041b1d3225547235fb16264349d31c1c53abf10252a1a89881123298ee5fa7532c52f427c63cbe462bf4b0cf235f837b1424cb348afe4e4dc99a266f67ab616f9)
(k 9 15 0x18f13464b90a088b5057e4ea7a48e3b137cb14678c57c9f70d18a18e4fb16028c92714ac50c99398b0d4644ad7e2fd8e23464a54b91593db153f237dc14234b17d862b263a0cf58cd5197f8589bc47b2419a95948bf3fccf89a64166bf23cff5e890acc8991f3164a2c6698e4c5924d4c967bee1626a26431d3646a9c9897ec587c8c24e1a31cbf0c73261a584c95559a719a90d17f239389932464c8491992869554866a71266a162c4c316269692957513264379fe254b11c5933386c2df2ad09ecd47fa1695668a112d84a16cd7c8c73349196642d92950235432363cf60a136c712367ad409edad4a9b639f705808829f231cd42d59e25592a924e6682c5529567bec59898966956380eb3159ad459a422cc9398a55922629566c2e1a14b2126282882cadf21c47ccce1b0b2925258e96a0a4f51d7c8242854d98e54c748eb2463c14829495463af980c8d8a4040cf3fe3aa980ad427ca98083898f1d4b44d53e63953017f80e32b8ec248ec05f2c518e8083bc058a2e519316124056b0504fc650d21a8cae448d3e48cc9116a59090186b160afb5193526ac93ec4b4c76284663a9aacd9e4d4c5649355ec8c96899a3e6b0b119679f60c967ccc5e8c998a4c5e99e2648b2d592b385c344d61231cc526a9898b0f18b09918c9554c54b4599321c6670d85be55b2f)))))
(br 103
(br 89
(br 90
(k 8 13 0x2a61b2b262808a90c9afa6f0b86a648e90d4651d2b693a870581a464a48ec34869274e92740c16562969d49d0111d8993595c344e94286c2d33250ea0f72724b0b4c9922571d3244c8999a9930b86ab48e91d818274e25b9191d49c94c34484e293c16562744aa4a8119a9388649696711415ca14429930d85c1c5e84ccde6a649353263a1332d132bd099938c92949954c760212b27334939c468a1a4acb29a96b1ed2381a8c509a23461621c9f38852b4466a8471063a2a550242c9524e85a95728582c6c93a262e6464a49a89593c3486c0cf62d7354645cd0d160f61ee4e54a330309f17e7b938bf4dd530d0cd5fa6e2a44a9a2853191d334f7358d88ca62287352870392ca49aa331b0d1264ad9acdc29466a550ab910a26e854f8832fc0c6bf42cdd2a153374cc361711)
(br 130
(k 8 14 0xa304fc6ce2852c446c5250b0b38a742167542959409263d92b14913e438c63dcd6368566a844bc5cc9d293f6162162fcf7490bf4a9370d8d87b28e5608583c2c4a972465472b0a32165646606206931ba090320f0b03da4446ce2855e891075b09c451a053a4ac7b12a4ea1562bf020536cd8da16958176931b4291b10b2b40d46a1929f450e0e334429fa2d8811a57f6b0853f57f5313a2fd2a1c5427b8d81033f4e94b2523292c4452cf71b8184085d204a550c944e89d254a12e8cd20d0252c1c294bf92bf6168b12748c9fc0e4a889fb09093095c1d1b3890d46d0a9f126459223f5071253d8734fc6d0abf5e91b28d4ad1)
(k 9 16 0x1111322655a52c742560e8dc344466684b342663a54e3629616fd10b8687b0f9a5a17076684ebe42e52a4e8d14c8655286509d4cb464b0b7ea0c8d89d10b9bcd458ca45893249a5249491ac53b1d26e12685cde4af95689289d9a92940c259aa108b4c8995884d5462560f2b2a71b08326a8b4cc2d3a44499038cae0f09256133118d84fccc3da6e9985c342c65207f4e932b12863a4355b8881ee971307d24d3a4dd29489293f89954cadf21329127c7b1223a8952449d589fe172556891a6c86c2c2161680c6c809018e91b48c8ec9d1942e4a474f914540c2e1b07048c961286ab44d92a4d439a0685c952212a4950d4cc2d160689ceb64da17252264d617372031b13685c350b115e9012024e9431d109949098e9f3071f2ad10d27d0a4d52548952081858811a636851167b4a89527c9356c459a1f2931224aa1a7b2a68ea6a1ec9f26489cd6231b08b4452a2753e2548d91186aa4ad0a5c95f222cd19aa74ea2b445c3438923251354eb457a24ad113a495a2868ca42d6443531344ca0ce8324a86a2d3b3513768842cde1b114cc2dfabf0ca4cc992529bc255a25446d0b88a12ad22256c644c8998dc057a2130712a9ba5212b358dc4424e12ad66805545cd532bd09399838a4e124d4a926f0b4cab42a50b4c9112233542d16958687b47456be415a999a87d22c998691947501a9c6c27c516229986c2dfac9)))
(br 81
(k 9 13 0xc911186ad409ac3622b54a8ad15abf7c9192fc88ad5a27b01ee22b5868b53e46496b0d3f52a17e5ac34fd688c92fc1632d476224751186ad5533b129929257c87cafc9ab244b57f2586cac5a811692cad7e49d6b054a90520a7e92a56b242344ec960a54d257eafc4052b4644690abf82882cd64eb54f813f255fbf42471d80ad5521272a622b53f43051a7e8bf135609628d398b515348d6a58c1c2056aaf938a4cf47d234524fab113e22d1abf42c15a21a23458305031cde6a11d31cdc8d4284a9030513f11939012c5350459a49f1a2b19bc4552b51161374ac9c8eaa56ac913e1555aaa63a22cb53460abf86c6c0bf95c244a4a19187ca329f5fc955a233230ba2c4952a45064e8ca04fa56c4456a324ed1b80892cd519458898bf48e031b54c756a2a5092351d16a4a953112224051a2a6b540cd458845cd57e3455a475353fd115ac6422d7e27c9ac255a26a8b4a93b41c2a55b1d3fc0f6839a963115ab261a1a31b23695a548da121f51b92935434a1c9495a3692c65169d04e692419f63286841a764a2928d68ac40e29d2564a235a2c10b5afe926892b0589f6931b8c9190f7274ad11145938bf9ac6e1a1ec4ea1b5b252869352057e26b5791cac27d1d5fa471b92ad60b03)
(br 125
(br 130
(k 9 15 0x1cc850a15f95e42c38c657307038c657a0e32934572fd08923c9aa2246992714f846cc68525d6a23692a43590fd4fa04a50bd4fc4572274688e22b2889c5729f07b8d95983a857e344a1172254bd399c55f43051d1e7128451d3538af48cae45093e2350abf8d81c56a5ca7ca588c0c3f50b5c885b05115a8a1a471130562444a1a9642c1c34519888d14360eb10b69c60e7eae458cd140c68d0e5240e4a16d3693b439095991b053e30409d38c1c4ab0642242c13f5a34309eb45832357a0c4951b10b235f89d3350d21a46ccd889ec869a28f588468c64fc6c46e2225c734784d5fa889cc8ca4acd3891b42d0c4e99a42c8d7a23418e869548441c344a91a12f2320d4ad124a80959406462147307391a341cd5e97a1af5829b20e41cfd578429c4578429cc8f4fc44928c250d0b07038cbe3292bf57a44427e32234a5af4e242c1c4be328891968bf57213b192542553b210b94a94a2e45c8e72346b444ad2a5cc343090a4b94312b2f48ce6528a99cd5ebd05ca74a58c88c9732346c0d8293)
(br 126
(k 8 11 0xbd44c9a881504a1917355ec9424d1923685cd5522a4b92b458d3354e625c82e4de8d60a561a494929c49511e38ae42b4a19964a4d450ccb253889718c734aa6c928a527f258c9252561a935eca45f86524d720cd5faa4ad9a823e5b012271909f49ae44984fcde03355e87712624c9966a544a97ea90892fd2a42ae41cd2a194951dc9f49ab44f83892b334d82beab2f2669f49af61a2bcad09521526b912e2153e10a4bccc969cd3612e579732f095216669f49af5a311)
(k 9 15 0x47cd5039289926a81c9516b53348589bab66a4650b0b13289acce16264c10e6ad91a6e4abd09b5ec04398bf1952624d354f9520fe54a3c6513eb9818b912ed140c1c5025c847c0cf69f125a188525e6a689331332d5484fccd3b13e3dd0e068b5a91926a4d55d92c2c1c66a9e87192972a905cb4616549210b95fa164a0e2af07338a7c31a5c448e2a99ad0c388b9548389129f9ac0c5f84fc0e3207356cbc389ec388c947a7e6a14127e6a92a3c5049f92ae5529320225c569cd2a12639ab4d104f329a28c9c410a63a19260cb4339a549bc066a50c50c42ccc9e810af22c972a65225ca92166e650652868b54885963334ba3c998950ca71909ce4a9b5e822c9392a3cb912a4795b3513625b012872522719479720b147c64959aaf449535548ad2e5270366c4426a54a056a26c32aa57a126a92d45897a20d6b254c858c9449552bd1722669b5888d2c552952062068d41ad60e2a2954953505ecce4a4aa6d5a254b515e8d037a352a9317a2f64a20f63147b6a5f334aa6d822f4648e6992b3070c125e5692547cd6669b1622e4b5266b18384a96a8113ec960a0e162142561638abc318972ba8585ad46488f66842a7ca7c2d7a2a30b0e29f5aaa49a89f4d56a10a5aa7d5303085a555e07f83a556213546562464f685a5c838f69f5aa0c10b355e8bd3355e1a49f0c9192cd38cd4669731956837a5e32b344fcca4faf44dd135692ac954a4c26493608654b5620f60e6954cabc3890692ac59a267250e649a555a4dc93065388514b451616589964a4b4b69952b335ea6e230d)))
(k 9 15 0x1322b53e2b4999587b2b5f24161a1f2cd066c94e23451f052320e26f23e0b0d09989750c95f21dd1986ab562474fd0a53e4a1a564a1434acdaa568c150d60848e4a951f291a84d124a265a2fd09954907959f2cd088a146692a992c6670d5f8ad10956c644b6670d05323e6623c7318c53a183eb0429ab647251a24b61a183438c919409197f91991a346888f1c6324d5119290d09923e4b353fc8688523e4b119988526646bf5ec2c8e94a8894342c6694a46c6d1182888a4b05324548a98c90b464a988a5d7a4750b1354663a4d5438290d2870585a3c8090b464b71b0a94663b070fa2167d102479c5062328f5c8a94644291e548e34324a86a330b4bc456a1a486a329f41454a6a9dc742a57af90815a848cd454a057b0b23a2869a9d46f2849f8288591b0542c6c478c63884292538af442d1e38ad53e1014950abd17a868ff2e51b23e3ab5335531121a5645d8e8a9335f21254750d9daa6230709ec459a285018e832a82bd14388a16b592a1a995f84e99a8f41c8ea0e8882149d5fcad1182ae427d7e4746497e8ca7c64aa6224641c53ebf3260ebd23214b195e8c94661a14a5cc6406f4ec66972509d508953454a43484a751d235732b82b0483a4a88855d2541e3b4b1258ecae32474f915592823e4b558891186cec9492555d078e89ac94479ff557ccad7e424cd12b44d3b1d26a4aa3a4ee230d64ab52703))))
(br 100
(br 89
(k 9 16 0x22c3d9168890d569fc4459a869071325697f6b8ec4c4350560a0f2b2328690d3d9073e48496a83c144a96a83c34838509cc817e853a125ab05073f60b539582664f0123224eb586c44318714647f3dc1417b27808a590aa0d25017e889464bf88880a32b582d4e369f17a233098e87b24c5ac6422d5aa98683d9270d25343147198283f23286a12af23a84a328697c86a9c84a3286a7c8e95a20a7129e3286909879edfa15b0d2022d49aab61aa921a29e0b1929286842c3ea6fd20a939058c842dad537ea7c93a02203274660a52519435017e9193f541879ee372f05ac14bd60909568c12b5071466095a9f2025188ea7a80ad480af58256cd46695aa904faf58256c64d619a4a494a4d5b09182524e228c9eb066a8cc16562f4cd2123e880a657a147195a99b052228489acac3fcf60a222bd334ad8cd145e8ad2331166895a0e9511153c660b2920256853a12954660a1354ac259ac73d82a53249c4cc756a21c9f5e85a9ec4fa159b0111953893c049793f195ac1637231198884d62225612ad0712b65b195e8ad2530904596a7b10f9a95d2d68aad9880ca851c57b4515b358cc459a26e2362b58e99988bd8cc463a304264b5a4c1c2d60e13eb560c660a4251d4d484c1444cf64fa1431d323d840a653f49099a489731d2908b5e93258653379582bcdc63afe26ad7e84baf41d526ad1621c5113057a15e4a4fe9325d5a29ec14a9f44a8752f5fa2fd291ec0e24ad3d26bd2be44d5e4457e7556a2c2f89a8bfa2995160655797e8b13788a633509bd16221c47944e6275568399527522c5f27c079a3a965f6095245afd2a9907f4a92e1ec1c65aaf4c8c14453115acd4fad61b0b)
(br 81
(k 9 13 0x88c347c884be6562fd16fd15a2a61a31d1d15ef97e84eb14a931c4ba722b5530d18a7e916152c553be50f3b18a31e3b231523e4a98e8548a77cc458a12a45c445aaa425ca99db161a22cc114ac718a52aa43154e214a945be5faff09d4f88ca02b51294988b439094f8a9465fead080a753e7fb163a13aa1314628c18e83fd4ec14ec660a116ad2be2357e0a988a0eb50b5afab50f3b04456b5b3da5631511458ad25488a0ac515a83ad6769f15a4a88b15262cee2216b1960bfe1b0310d20a7eb1d0316a8394aa915263cbd0e31c6296b0120663c1646304a52b49db145295a4044de771162a0a8b20a2761a4352a48c3f4d63dafd8a9907b6295a476020f7278690121a7124e953160ab54f8a916a2d4a554c744052a819032952354b1440e8610653606b58c84ad2b0362c1463952fd7fc6c46d3e2a49db1dfa25426ac526a953d89548a7c4a8b14387b2453f3b152255261dc8b3d8b5254c54fcbe1a28a952a48d93a9f918c12c42561a4352143cec638c79e83da54c74ec8c6287124cc54a83b91643ad49aa542548b244f6c586cbc4e89d2960210786ad4e2294244c18ca029d4487b41c9ea1ac110d318e2bf4a87ec6c809034d5229d095274f6449230d62a7e0afb)
(k 9 15 0x11988b342950730632bd20f05082be57efd2224edf22529f8e92b0eaf97e847a949bc75353e460a0e4ce26fd2267c93560c257aad18256860a0488a0e60af55e1f2fd15d98ab516033ac4a94ac1c17a839c55efd0bd7c89583ab42b4bd9a87d4ab066625483ab4414be4c50738a26af4cc34232b520ac54f8ff1329f5f88cbfcbf11b808ff14a98c6ca19ee322247b86a7e224347ca1b0b04c4debf8e88c93146a16bf86bfc4466a4451b8e9353151b26a62c461a9f569050a78c97ecd0714f94e80af42c4f70d20231d4a2561b07091a7e021194058ea58e9198290509f29e762fe169586b0488839c459a44d292763a276c141c4dd559dc44255830b86ab52703123538c7037c1cc186c2d5e27b11094ad60e11e60a0e4d4f6b5316230d27a8c91252889a9a464f50d14b190992261ac588849e43014f50d0539553a1b54b196083684a9553a464fb2107d49d6b0d83c14296a69da0a41e16fd4f881a1a7b15ac717a8685e9ed4f2f0a55688540d12295fa0f6ad13340d5b3526ab586881c6c3dc358a9f062a86af978a1a5f1111252c6c296364ad2f8cbf53f0520a86844e422273998c355a19a2957a226a54c55b3513e1133dab4b598c362218aa57ec2d162b439856c0c4fa14a99f8651528f52c4448d5a8093540c80852a3e32bd88b34548529459fc657a07195838ca57aad85bf45484fcdd1313e45952a7568fd1827313f032a57a15226a6d56cc59a40c7319b352a52a444958f6ad0af3a8a94ac1c5e82b4bd39a7d2ac185c342f50d578953350d13e388a748e32bd8883894ebd7e90d12a869cc2c4852750d4aafc4c8714fabc1c53e5247157af60e2750327a49d0b4ea54486021c4af102a78caf42bc8ca9d7a29cb142d2b0d60c1526fb)))
(br 94
(br 89
(br 133
(k 9 15 0x93a4268c343453e4cc6c4854168b0468bf44c9a22474b2169222d2a344855cc1ca38b9a18608af4c9941c532770be3f94c7c8b9a4a830713e49b46963441827f24cca68c9cb99b90991c94828b97ea322649493a7b13252a1c9493a5ca4e4b0f1097e8899119b9955a26f110fac1212ad8c8810817e86326d8283a5418443e6f11428848fa876093265119888aa87f27ce7119b91194ab64a096c94fe4653f6b105a7a664a94b28e88cb64b070fa0c66509b054ca6624288cb64b2f8690f4bc82bf48ca0b075ca5c43d8241e0a20f05688545498d93a40e527113e2154ad10656089d68c264a24a274e3072521fd3a1c53e194814bb06321039b9949b9c4328859ba2638c6446d37429374d93ed18889f12e6889540c1ca8a64a4897a88af1fc97408a5d251926ea5d466ac112daf92e10a972649b03e98c6142a7e6f1186ad428b0583861425fa1093095c969fa0f9445268baa9955a1331122282c1c8d8934d53afd6890716a42c44ad8c8852b499099216221fd623e46690b11389a29313524ce268881a4cb4cd52240e222c26112eb13444d91611630d15267132ca43e87b4a8e268a0e1c4d10d148a3b052c3094ca043f5a213e49c1c9a88549bf4e29d127a38ae4f9357ec6e4a29e9b94c3e8e41dc7b1e48548b445569e246d626e530e64aad1321ad3e0959cd3cf71b03dddc5d26692a4d2224a932ef3568bf45aa662d43395531ccd2a09630d1c20692196c268d2e4b07033ccebe256a62149544d25a383da569e1023e8f2992b43189318c7e859bc461abf)
(k 8 12 0x12f2560a0e0ff1181c144364a8387b41e0a4942b471465171189afc41c93c957e26e1a2730e3535fc6e2214392a0e50d073f6a72b04a8e25b5a9253457e294d12d438afea71b82a7c3f4f212f352949aa1e7b0b97e9191a2244d15cbf52e938289387b66ad48c8f63453e214cd1ec809a29f5ac16372f24e09539afc19a7140ad4f649cb54663625e8ecdc42a048c89f26602688651ce4abf24a3da36b54d8304ad3f8afc95369720e4c95a1324e8a29ece74392afdf214b8c89f5a84f9c5a30712f49cd64da644d8d1275261e45aa753ec123213271578b53f879398a8cf483b45191a229e3273a28b534453c643f99a40ccd328e7259488391960a4ab54e9ec52493c045fa5e4fc656a29666abcbf24e6690a39a7da24d4af1324da6abf21c2d4bfa88b52fe322fe6a9f92c6e0b23))
(br 77
(br 133
(k 9 12 0x10510568b04848c13e51aad2126095a689092544b5ff334b8499fed15fbf448c18d7e956285fbf45f92691c16930718a26f23569820e723123a4c1c94b060a2553526ec5135949359bb462231460b449a90225527497ebec117392160e25d5a48d356084b9034d50b111114bab44b96a2d66a1a28d82b066e345454d481ad448c9383881ad5830538c6468a0e608f941cc18291140c7e89588a33334b87e8752160f330fd4b9f3370f61273383a557e09588a5c8c8954089588842a55270709fa28e227d2ac17d89729290a2307256318854fb041ee2223c47d3583035ac3487893152a50c6c14784acc73dc8d5e4ac9596729d0c2be8a2be532311f03206870429961e3055e1162999414d02c54798d2e25c8d909a3b048da94948852a49747c4483831d1d8252838ca44b9830d1a260a0e4ba3e233322247c0c3293b235a91108131a5c4798e31e22f90a3c460f3340c3692721a610e242cce0e0c7388f66111f037ca4c31d453192627d0a31c639026327d320973ec61b1ca51b1223890930a22c73dc8d7f25)
(k 9 16 0x734094a26a25d0252cbd0e51d352953f4324a465fa21a9f2bc3092f19e4e4bce66f60886a54436972583a4c18cc71cd3e49485232929c60e2041bd5e2153f1b31c1ed5e494de1bd3e734c84665663926af2be5165e6f09512a80a34e69f60c8c43d3f31d0724a63a3e6641d3f27f3b1524492e52a0e63095839299f96941c6690a54cfd1f431ee5e4bd3b2360da83a14a94798e6320e6088f31c6094a83a145284f4798ea931ccc4bd82734f8a92346f2fc5f892a3e7f3b0c13b854a3e7f2f0852d8c139a7d26484aa98a9e84f9f994578c590a7e810c6484de57462c853e7315f5797e1ec734fb1e47110cd4f92e4050d5a866a346f26a1c4959487b8da7df67c8c114a236fb888891c49560a7e0a141194c7478990da8f49c943048f9b9374f8869f21c60e9f5f90d08f5684ac1c5a9ee1b291623d825238d7e0e5731c8f4fc95f71109f1bd3986a361a32912e3d86f27d830d8886f04349d33b04df5f4fc3e41eebec137847be57e930716094a3048f378f95fa7e4b059d91d0809bd3a63c1c0ce6f13a7baf863a657f250ca3e49f9b98e09f476af190639ee3e4f89ac7c1ccf633d7cdf25608fb4944953ebf8dc148c8f62d4fe2526741c949ecde3ec4051a7327a8cb1d3e101495326f18e39a7d7f1191848da28888d485830504dd1e97888a734438843abad5830d06890b371c622568d129c2d51a4960c65ff03))
(br 73
(br 125
(k 9 13 0x9a8b9a6ab42b52e91c94c1056a5e9a252911845ca5c8ca428514b214b62152e9f2964b9529593e465214a6a6af838954944aa4a12a792368a9f60c34448c14a8c1569075c8892b507458b94344bcb45697329a99a21734d1221c652a0c1c2561a92b043050793b453e05f869a25cd349289194c1d7efd0de87903478214a932a333f91886da424aaa9c4cb3f15215b699aa3353978710e64ba343f5721cce35308b429252e52f0b0839199fc95354293510b32c952eb15f88d2a43da0e34468da50797868d0ca19eca1925aea1b0785a2c23d4a255828384bd3432a950745d4d5e3047140c2b47d4b95241c5b25e83ccd0a0e30710a3895e070d036cd52542a3c5492eb912e514952172560a46734fc4425e7e2049d1ce4642c3192f27cbf38cfc85c8e4a025cbe47cbd4e206429c53f3f16228a734f95e468af8cc8e221a25ca5c928b9888a70e29f8ccfdfa23c209121b6332f13a4be1a40c854792e1c49e8ee95344e69f12b3452a54ca2a128d449212871915995c954538abd821c4b10d1224952e42b29193a9671214b61c5169f01c652d14950d2e616224b94b919a589f93abe0f05)
(k 9 14 0x4052520283a3427d16444c17fc64247257c8a191e28725389354352525d6223a0ca7192d555b3b88afc9f82fd1f277ca46494496773f48e222544dc958487192a7c4a9126890d12737a47253887f8ff91c7632a760c148c92b256c79287c8af91c9434468c95f2fd095929a2c10613f91e247253453e1a25ca4b2712a929726157c1e0a1fa84b041170583ae47ca12ad43422d0948d5a10a8b8389aab40eaafa29f5831920e41e0a20ac141e46d1469074944c92543582af1822be1a8910f4b5074648cc3692424fd213194366e436265552d464654364aad13342442c955ab94b85c89186d34f91f24b444cf691d1468cd63211e4292e3dd3496be61b110b934468c369a2b44cc3423e4ed17cbf42e4ad109a19ee9a3441966e1c53a50c7b63a64ad918579627b0f663838a746514744d4338b1d62992122c4af3ea3c888e20fa368ca7f58922ad7cc942161a2e42161b333e88c9c4b92b45697285459052b44ac353208f3e9f2953f45550b0d10a93c14869fa49c8582ae5a221a6390da3905506566113a1f61b27058d55419594b63c4c1f4727e95d88ccca28652227163c8ca692da4949a5a462967114b58a14a6b992c1d7f0b))
(k 9 14 0x15f2f13586a32929fa296363f4c512e42c660e9f1025295e43884a3683d1c44cd442a953f43129878951c4652b58e18c52d4c2326353873071479b4c50e6afa19ee5e0e244a362951e2e50d838991528f1123e8e280a165e6320e47935214a73b10931aba4cd1b4266a11e5c98e5e2e4c714e7743152428869c56a41d1a4b88920e7115c42b1c428a554a3c38ae4c61c4c515a3ea5ce7534fc4482a1a0a398d1e972964a1a3354355a2bc89a2440a5c62a52a57e9211fb43242949024a5fb33838a508f2e52e2e50754838a26ad3dafc24b4344cf6af0c72160e1a28f2e6862248f20e712e6a618e42c1c4798e5cd0c4ba0f5329856a5ce69f88c2c1fc8f8890523b197f84bc44f908caa62223a46513111bcf956bfd7e4348d95b193fc3150b92be4388c51c50b478fb29637050fa38883d4d0b4dc928e6615f8628e3258285b20ebf25ca19ee3220e4d6328d98c8da527b089233071ee1a4658a2b4891c66b5320e2b935479733b7dc453f03))))
(br 88
(br 130
(br 89
(k 8 13 0x4645f89560a0e1422d8cd2552e5fc9460a0f534f8a54d4879ec4b90a66a4e5f2b0cd8c8f617e7d1726697f254bc668b928519a097f5310a2159ad14fc6c2fccd5097230446d9aa78c8639720f67d4257e9517e5c89aa325ccac9b498c73da7446d0a18f113db364a08cc44f613f1b42b35a3230bf48ca53e8cd2da9f6884fae4bf3344298e21b2566849a157e7d10a2849f66b460e27cbf020ed2714ea3309608c103690a7b5fb1c388bf86a75330b)
(k 9 14 0x1f291c9413b257ca1b071327c8712661acd1f252839b3532d111b1cc9d4aa32254378b53193e8386b0468863be61a2944ebe44e8d16694d23b2363a664a10a9512a990858693b2524a2154f13b259092586ae41bd2a1bc855c932172852744ea3b2392b1c2e4c7968c7368c752852ce2c7468bf25e9db1d0ad18384ad3e63c950d0bf6393a86a55829318e2757e0bf4ebe463a951e2fe461bcbf05fa75f252a3e164344959a7b88820c2a9bd3e42d7f250e246c345f93a86a558208d9b64a86a648d8868ff47ad622d109a9eca50509b4d194a37239283dc8d192761be46d143622cd01bcf72946d2a48d0b4e84ec963216137c2c8d2548593e7f97eb586b05370323208d255830d579a207b57c8d8e2e4869dc5c8a1c24a560c644658e5cc1c528a5236389ee2224e429f52d83b453e40c47a7c46d0d4c91b434f69503dc964641e1acd24648e3623691a064b483669ee22d1037a752a1bc9f2fe1ac14d88690323d3b250939cd2b0711e12aaf274469cc4e9c48583ae48886d8684fe5e91c45a2cd090a07254e82fe129d4a89123c712349586b0526fb09f4e84ec0e322067da747d8ff81ad61a1253ed4b03081c964648df62572512795a32fb52a7d72434a107fa46529f6360af27d3b237dc643ee1a1393ec6c57bee328d6384ba4efb1067d10d7d90d40d0e49c868fafb4fa46b505752d88ced234bdf68da35a2a3))
(k 9 15 0x51826e231981c74cd02d53626e33111368c84d53baba6d6ac181c3420668a6e4a12581a6d8212992c0c07b92d357e60a7cd113e9b094a85a26381269d31d321949f1ee53255facd5a18f2514227c92b453612594a849aa5d66ad668c7166b913e24abf819a240d3618f2525c4a64a2658ebf59ab423da212b3508f92c0c4951ed14dad405a9067b8ca6e066392520c56a5d662327da4c1ee6a92a6c24c9f41acda2cd8882759a7b12ac10b560a7c31ccd304d18c89741ccd10a4ab05f64445691e3dc944a8971b55a254f74d09f568614ab044ac652b64a4ccfb344aac950a25aaaccd250fefb4ac1d7e931033d81edf62656b311338c8acc95f64cd6b076687b16a12632a652b075f9193ec4688d7da54418c626b630f3334f89f2327b13e5fc6c8f81ad5829b0889f59a275a24b8d11264b5a20569932c944c84a4ca931224c9ee4aad0c6928fa4ca557eb386c2c5548d43cc709959afc26e462173713685ca58248d0b31d4248c0ef29328510ee654ec2c49e561ee464a49d31e16b35fc955a43c4fa2624a26432c955a4952a9324a608994a89687ba5c955ab385afe1a15b0b0d143487ab6169b21a688d183848da29756acd9af9))
(k 9 15 0x17266b1c2e58efd0d14652b628c7256c57ea6c19a8b0a762a6e3234442ae4c526c45936314f71108e8daa734632242c516a53c643d9194dd1ad14db060b030fd20640d17055c9193f5056090525c4baa503628416064451d54ae56aa324682868c147ea84a92b58e4942843991ad14955b234158a494fd24b230934a88d629a305608c52b4505052858a56c9462a4a5320c828ad92c8c254757ea0a668288eb2556a4d7e09391c94c711609d9d89d85a4c2755285a2e4abf048ce29d928a12122764a9560c14116ad5fb344948b568ad2342b280b051aa39189930421292c8e5631cff07daac9676a324a4751109ea0543259da2d7e13a91a9c4864a91a8c5390949546c182b160624a42dfaa10a71fb094a92b48c86c2d3b0510b7e885a52a15690b82b44568fd82b3460899868714e99a5689d12992ab456b3646434cd12ead0fd8490d4c9a2264829c414ce29792a7616bf5984e4a9439fe3fd2ec515a6884dc143f49d82813efd9ba84688937e93b054dc9582143250d12864a936383695b251317ec3c2b64b230c72764b0562c2c4954218f2314280a4b1d60885c9492a0e27cff51c8d8a1426284998cc542c8e833cdcc73693a9b928316460de9b85c95a2c182c0c29d9a42da2202c710b83b460a41c48d0b94ab415b234d9fa41cad09998856cdd4b92bf616c750acd4af9))))))
(br 103
(br 125
(br 126
(br 89
(br 102
(k 8 13 0x419493ca54a0844d064a0cf0b98a320a33526a91568a0cfc2b9599788523e831780a9425682495194892380af48792241848c8c91848c8eb28bcd55ab12625c93112b0d2e452c667207598a54b9878851063a97a9508f9fa960209b254f221a9b28d1498cd43290b4bcf24d522a51179aac55b110b99c91b4dcab2b63f95763273192929cae52305088aa423e6ab1868216832314b2f8082c60aa928a82a44a0a5e4bd1ea58c9230a59ea7317126528930f697a3e8b110978f6714991147cd55ac9)
(k 9 14 0x94a22ad15a52838ab593390713453e8084ccd468af4a50eb11568809354fab480a95927310a1225d829050ce39c4485409394054a52c852969f5e858a0c516524e4858290b45e2291a7ae421a2548587a4d0b48c52e162a55f354c868c8c1455a2fd2b355882466a569942e4ba2363dafd629526a2c5728513751535569353450d4283295a46cf75527d2a0a29ccc756d74aaaa55e7588887c2c80d4c4be1e85939214a988cfc8589527cad8d841ab497a166587a033552cc42bc9b5689ac9505173112169aaa632511569fc4a55a1163d9252e5277715a9b4e93e961629113648af48c865929728090156a94c24152344448eaa4fa1f35246928d14f892cd61e64a02bd0bd918758883ad1592202992ae488aab1132c91d66aad101a9833c3c20d62ad4066aa539887b449a8b125e9182c9486922568ad2e42ae7e97aa70d879932924a569922b4b9aa84fd8c274ea409635568855a7d2f0e655d06032342c24244bda989e9a2732168210291091a9a94246a6c9132528d1b3d04ce294bd324b1101529920854cb4682671922f4c90c2a52b9254d5628f0b1928506c6a58e6919a9ee2e1414d51e3dac45faf45053223cab20d621126752ce468a621221ece7355888f1cd7a123394c54aad326162649ca74a52361931b4289ca743aa549ca94ce4e4a920298a14528bd4a95d1f410ad3992a488528871cceaad0fb0d344ce52c0c2ad3acc51f0b1224d6364c5192635d4351707556cd51eb10c9568a58e64c66aaaab4ca1394e9442767f553a87327f3117e7d236914a82466b1b429ee2313))
(br 104
(k 8 11 0xbf246106c788ab450c8348e6a2751b4aac41d6229a98e18f1114512f354daf55a12b3512a2367b9aa6d63132228ca461cc31ceb110918e7379a9454d526bd5684b9d4388fa9f13348d133a93556a6c2ab233aa0a42a0d63091060ea83588971bc1d622516468b24c63a16834a84c87313941b1ceb115684a8958093e22e93569cc9189bab5264cd1348d36975eabc45d234190a45c5687315a4aa5e5a8cc8d7a0794faf415597acaad499941e55a458690bd3ca7d261749cc2c5551eb141a542f68a514ca065349625ec8d2faaa162208d4dc644651a24c9b5e88d84a7c91846cce3296a0e0ab9)
(br 92
(k 9 15 0x24e1f2909894e1e89b548cc14204a5354da1bc63998bf195164ed6344d561ab31465271124a2165227cad1064f89f3389dd555a27c41a6d022e88ca0cad58a548088b4beaa8588849aa497a2222d7eab04acb62294a029b1364b47994827a6e229f6ac340914a903454ec4164a4965363399454ee4625a65246261bc42a0a6aa04a511a5889db545fac62211a9f2bd024646552d0c244afa29254067723458228d2952a480a042451a2449f82d245688d2fabd26234a7ac480a76a7a945291a6a92d2b489c656295019cca975294f4656257a04a1a962b48f9da7d07170854e93e23c855286541432a042b4caa525291a353625492c5d2915a4e8954f856a329558c4492a2ea984e881235375791c1506c72762c44ee467111238c453e1235f99c5157e710e68f48892c5c6a8cb112129dc8e0210f40c2c0e31948c144f86f488a51bd5b2906d4cc96c4e7e3548586c444f842a444290e37ab46a86942c067f234d8466aa8d0be4d911466ab2f2924daaad512523438d4e52889ab0f11994838d44aac465e1c51aad0913988f3c81cd3644525a5d14e29f0851965e6a8a9c8c8ccbebe57c0526bd)
(k 9 15 0x22291ac485a468b1aa9aa7c85a462562246d0b48e6aa92028690d495015ec242c52a122955e9174443991a4acd49193f1d6229b54c4c8688bb546aa1b1121e3a8d548cd52a45ca7a0264c6c64c341ec8f5e9329b1924c5253291748d1124b054d4e24452aab54b344055e20c91d5458cdd254061219ac90c966cd552494898b166cd4c90b14a95e4d52584ca409fa2b255e1629507325c951d4d221551162649d4f6778993510b4be8a1273720c3dc4e6a770ea9aa559b11868832544e46f4d506af058c452a54c4c8992a2a33523311202c949b362e26a992348984452a651114ad5ce6a50a63b9114ab34263139aa521ec34a160ea953d87b42ccb430d22ca6925b0b32c4e221353cd5c4054a053a1c4e224d6166526a8d91a6c3255e2ae733348d19ab119a849093366ac99189ac244d53e4d49546abe524241a6ca3da6c3d827d0d3eaf246cd88a0d8e4048ba1a1d4651cc71a2abc92a0309073a9a221cc8f8bc4c4b8499c4e624a86ca44aa6f11406762b2398c79192725406124d49a8e62358f230aaa8aaccfe5a13d0b2c66b1189a6d7aad))))
(br 130
(br 102
(k 9 17 0x2ac49956b91424993555afc508b138acc2e6562e4b32f6921d61a2f459d242ccf697c36029b0a919271598b14d8549c4194be58848963471749328ac938ace324e5191266715252a449a9528cb254226c8d2c5410634d94149d0c99a7224e57195c8a12ac49aa45e98e50e1a9b10d4da32b380850d0c2cce250cd40cab348aa4a38b14d65709156504174812c553511633559d8c2c5222f4b380a6e4a8f09b1c5221264e9c41934f38aa438a6e1a1f52520cada4a41a3c4d5921ec919c89ca667ba29c6322a51907b9fa6e020a93d9c52543491c057e20c86a6c4353626c83a192f4ce328f5cc444188363814248ce58e47a2d72284a95f80e2b948af41d485a048d5cb1c27295ae4ea2e43dac5070d4d85890f2310b9ca22b92729784dd1e5a09b50d66570d2be246a2246b32507ba3992193492e65e1220e2c920cf74f9cc6567070915589c99c26d565fa444ae1a8310e4997e63c05421169710d50a4cab20295841d651640438a457a9b12b2234f499494ac9ca8288d3d56256754daa572d5)
(k 9 15 0x2f44be02266715eb442cc83509a22f420d8e4f49d59a1aa109f5a849a7d7ad138c1c4a921254c746a1a2950d2f5a2c108b39a728189326e8626681d1e3217e3452655a345ea1a48a029b428832142bb4799c644be1a2f51e9b88899a73191391cd670b11a5ea6c5994b4f9494844f9270d4e890a2ca5a7c419234db1cd146891111a5a7d7a7109d3a9062352659863a34bd15924d0688c3536858382571941a54418754a98e9d10622e9309e1ce429b4f8af15e8310680a6d2a4649b63839a4cb3a6da28d13619c1cd1a9f4989513e9d119a3a35070d608a10fa46a2c85956950e246a7cbd2464052a0e2915ea6daa0ba404d246aa454d1749d0c998e60c254cad260e675245665d54728248ce6071909d4995324cab46849a3440516bd2929cc355224c68a3480af424e569c94324e030d4da14548246668b22e83a1859cbcaea73338c84aa0ca3a728b08d9a52f8697a9b2529ca82194ab9789cc3666a942c446897a549364591928296aa56654c5e9c4854890b5044658e919cc1c24d2a12695868c74e840d065f0674989b41a54498834db4441b1d1ac1216435264d855a350b09795a6d2a40c85c5c94a229ca022c50195c351612b22d0a4b8e69b5e85e91186a6c96a1a21b3388aac8891186a4d52d5a7ae42e44da17634f98e8188ca16a51124d4e24882fccb3558a75660b3a3c650b0b348a6d7a26a5f89d2f537252e44f94a5e936d18892540c9289d2360626d8ea1041a7497a353e2748d63ae48c8a6c2c39a35061b441a349baf536d1608bd27c1229b5eae5ab09))
(br 134
(br 102
(br 136
(k 9 13 0x899ed2b0b54ce454c042770b4a87b54b245f92646556355361aa9b465062145f83acb536d59c8d517ea91aa9b80ae4204bf4a9372148c936349628f1528c8fa26b192d4e226c3cc65074a9ec4da3226d194a9722557f393a8254f658c650b4185f96aa925e0f2953da6e0224c4991ea90a99e90b9887b42d8e14f2fcf27b15f56e3224c6714c57a79c66a9564acc3f84ac4cee4651e1fc9521ca8a6a8ca3d661aac712f3aacd365152d494496bb2f0e2d54989d8d589aac44cea588751a52ab3096b552f3f85a9a4d554a4c5887d1b47110e796aa6c9e46444c734ac2c2c4fe8c89585a0c8c95210e9585acc549192a4d22a5aa93083858b3978876a8d5495629b3284792b0307142d2a7312a2567e47a0c1d4b13f90621c7510e694a8b12a51eb31521c447aa6ee46492a6e38cd65e1b4712a5aa9310b1672f3a8832cd620f28318e736aa6eae1cc9b24cb303c93326e8f450f3358ca0c31e864d953012661533358e7e20c51a184dd0cca4cd0b50e5a152d55ac943a8b21b532177a2c644b67f0b348399070b0fe85acc9b3c93b1cc3ca6c39a4c9885315e9e928c99aacce29515e4b89516a772ce6a25458accfe4fc4b9dc9fa9e4aace162cd36354510afcfe4a651672d2d4596629ca6ac954c4cf6ad)
(k 8 11 0x50cd44057a5893564a3c54824e1f353254299226263434645992735649132321fc8f9aacd62ad1365e8830a19ace5320a1a1a6c7320ca8a73130b3928ab2269b0e6c70e6b39aac55a09559c1c4a83da55662bc952cd06ad64c2c2a57219d0113154ae454ab52607156cd5561d450d73012b5360e62855244e6aab8b84d55992ab4559354d9594d5072b1069a93f44d5b310256534dae50212ead26d6218c429371312e4597222d568350ce616d5))
(br 92
(k 9 15 0x42d2a8f216851065ac9290b5985ab49295a85af442826d06851065a88326d2ac14684288d4a88108d42a4d6b071365a89b05f3393e930af26d2a5aa0d1ac12168c9564d89b20c2a69e9346ab65610b0711a378850a8a350a7149ab57b2905550ab1419555153e4b4a2c6450d062168340d1f553a92f27c555068397eb12a44f90741c2c8089f60a6c4193e27d83194a849aa50313e558a2c64a9498950f28513b4aac5364f0b11d46f0ea58a0d362169555919344a949d5d5a15293054a4d5a8590c15d55552759787585a156a136b1404ad0e249936a2a7d7b11081a18818583fab3074ad17083cecff114f90b45c4b9434e5033f850e769f2851a277514c5534712ba18a91629f9488385d645489696b431523fced3f11459290e653d2b9493b88d44a8a9e277514c65688aa43788b20cad88c2d5626343050a1c7198aa4508714f8a19c6565e8a11c553290f227cad3f856ad50754c45261829522ca39269f2f40973328683a38de215272b10212c81a187325680a14a949cbc206865686f206722762167281566570b075989294bd1baa8f24e425d2a2174345a0c98a7c4f8bd4b952ad96c4536d5)
(k 9 18 0x56458d5b35058c1cc14a86528683093838654ed51a1a545486558c955b290b1272b33a87b40439a7c4facd2a4ec4a90120d8e25501599d4156c728a5a1dcc72cccb2556c445498225d6212b58a543990a9f5f89527e958ee9713354899c44e6c756b545a9aa689434448d42c2a62217aa96aa4d5a07f9a9ec51d5b2513956c2c3f89cab61621634ad55311598b118ead0d55a8889aa7f14394a355a9324a15b259485a8ca588652d4c93daa622253393249c8670ca5ea3c7b569931185accfa2f42f4f641b0416343328b33d842a343889e6515132c957aad05eb1d5ad5182143396a8d51bc98a4a6a87b9ccd55b0b08f073599ecea2021d5667b4a9aa1ecd54057a2cc349aac7054636a1d94d26a93c2cc4b533a8967653485318e59a3e162a5aa0e64b9dcb358994278c13b84f1e465599ec5490a4baf55b114dc4c4d80cb2558ab41c55ad525e214b583838ab5aa8d0589cd5a2061c4e6ad6acd420d8241cc14957a17a854d45ec955a0e2ad6aa6e53092b249992564c98588324c9793e85ace222f4c924a284b324cc95aca4226754e96a0aa830974e506899d4a2a02bd08326a20e76714f93580ad5a3113d85a99329193130c9858c954acc5997ad14c812e8124d6ad1608d12f40ca5ec94b5ac84c52a8d12a92af52729054acd321267128501468549c5013457b350931311c5273744c8c87b9a939a1a0e522841d450cd6728385b24328f212a65095348ea79a19250f295999434ec4e9367b09b99899a2e989ee864d6769f266a193f0b419334dd2f266286699dd9c405a3170a1abf31516669f498689d525133496ba9cd156626c4de0c1671b32a4c25e6a3f8c9548772cd367b0f70b89c455aaf)))
(br 136
(br 102
(k 9 17 0x4049aa324060644d1940d2aab27264a024d53627a954944acd556a925e3487f2a51e10f9aa04bd324f62d43da5e2367b9ab24e242ca90ea0f6a797f3542d929598823e82650ca8ba6a4d5074713731d3f38c3e4a05593a759a96a20d0f9289d3e85e9934521f253293506741cea349131a67207338cd593452b65ea071b28a64b1d2a7b0b13294a107a29a52a255073a8692c5060ea34a567231cb52944fd174ad142b6a7ccc3dc4d2b3564a3e321925fa545152a25b1347c645aa5a9292d494f6a912f23c4298ea29ee7e9b80acc81895204bd1028593650d0b5ac950a0ae34a54b5119166694a89b409195ed14465222fc9b466032547880a6c5866614c9b92aa5170ab2a64b036aae439a321c5194980695ca6f33968b92764a0de27ccdaa9325a2969d92c5c3248f4dd1b3552735548ab1a4a526e8c9532d0b5a889d54a3257e6f2508a4650b232694ad14a2852d2b458c953170f2309362ace21d4a524c39aae5e26c99a5e2d423e7e753262761113989138cd14324b538838dde271b3d9370ce399224daac3aa761645c585072d58cd56607199a5e929aa3566a1c48c9a438b552a354da93125368b18c87b2c4254e2d59aaac97a4a0f62ee694ad16322c4979627f0b15593a719aacc2764a9a84e9726ac9464a366acd526a98187f12b190d547cd42c64a494a50f6958c84b5173fac4389ee6a25a9aa4a7b5489d244a287b3c9929585acc8c95d2324ee4a95858389ec9693248ac458ce627e6789c2c20ce21e4714a87f2d27148b566aab0ca5153528a5a0ea2673f4acb52525a28cd4f64c5190ea5292b2d49444e5a8ccd6160cb251072d065388f35d0ab388f3356aa6d8ead)
(br 106
(k 8 12 0x40cbd1571326c8193e0e70b6388707b389ccbd2ba3993541b1c9282c91231c872aa7338c966b03848499353fc0cbd0a50fe911230b55b1ca9898898e61bd524baf49c9522a41cd0944eaa711e66a20220e26691094c4ca1146d419c48484f899e6bac74dab44d95a1434d9b49da9e55887498ad4dcce5a42ca912554a4caa8972a54525e6d928a19b65a9b5e86d20c1c4ad41d0ca98b8ae97a9f2b427c6dae8954955a7f2a606b9)
(k 9 15 0x2164fd36b913626e5aaac4c558932ad4a545195c95f1707f4657257841c2c2bd06b19fc55a6e424266a9f04fcfc1967e8ba4d72a91195893e2fd26244a55582acda4f9fc4fa271910732aa57303065908655b4a942c224613f8b1a96654d84bccb4b57cd66206590a6c5597e17eb132cd42fe6b0b8483d87b24c992557e1dc931fc6710a52d527b32ca42bc573290b33a741ce16294fe4daac51d6210b3f4da16195528f89acc528f6464899fd624dc89d2e1627c27ce287162911194fae44ed3350ce21ecaad0d3eaf41885a4455e16a55592344c478a93a93255c2cb6a7c999335593350d067b4db1c26a85c248587d3dc4c27c9d38abd66216b32a459a1c2cd3a559a490a069ac241269d4f8a5a7566af569212331742c9f08ba1a3221e695493f5d1165993e9d0694a93e1d46954ab5720932ccab56c4c27d01688d156abc0d2936893eb92025694a07d4fb44ad579842bd5a45d724d45ca271968a5c2b6260ea83ab572a996ad414538abd09688a90a942d1e38c957222613eaf3891354ab4424a512f27ce2af9ab445484fa27192aa89aa64ab94983255548963130b112a489ee26630afa2858a3c3e8494e64718d227b89c642e68a21f258488f27e7b11e39ab4c989c2d66254d14048c9a21d57280a3c4a9ec1f4758997225d4a25e8a0de7328a5ca5d2aad1434ee162153b25e3d90fa8c2423c7b4895b139f82e52e514b1276a1c2c9f9672f32ab6432504fcdcc74a8d14668a345258488d9ec12e7b8c92a910f7010e6329454b8a92149785962ad89cd536bd)))
(k 9 15 0xaf1198b8c79aa9464856abca59aad44957209b9aab51b89af46497a3255a14a6497e59cf42cd1e1528f5ec9431e320712a6a68da4c4aa5f4564ab62ecd15a4d97226cbd40e363349b0ad2f66b13918ab1421cc7f55afc1ccfe41ab4b914a668c75682948da6a0d73430ad52cd62ed50d14b88ca16ad2024dc39c055b355e859ab5076688ca94167076684dd755ab10b31329f13e17e735987363ac55b3523230458ab536bd081a866a2c42856663a6c8187115e4d94aa14f95907139afd633556843cad32a6d7b290bf4f8855999a4cc94cac464e735145528a5948a590850a94990a1ac97eb19aacc6687390839966a52c6ba232329cc58942cd9ab1d5a2565fa6c95acc3286559ab57b0b92842c9b5e8399c43e97a9b4fc943355626d3e5ec044948d8192342c97842a465213e7325c8591a6d7ab908726c49562739a9250da46ca42c64a80cd6060e666cd43347385889a4b030e2898992249192a02733366aab2162035d91898a02733366a9b6390112e44c4bc95229b5eab5ab09)))))
(br 89
(br 137
(br 90
(k 8 12 0x2524d466b26170d07b42e1af90bdb2a8249e52859f223cb9172a94650b8ec1c12664aa4a8cd4428991334154c063a137939530d10a2b499215531d26e8795e2b59b357cc6c12b878a5cd6128c9ee52a089aa5286cacad858559518dc3e3a23c8123647895c9d3a5ed044c97a2a48521654a3cfa0f6a18e8a913aa13455b4b7cc941fe0e324d64363655880a3c80a6e5c9ac23d7223d9aab26b1ba084e95a55c9480a6acd0ad324bd8d9570d7c91b23c1f2c9afc342b50d9384193556a7696af17e8c90d3888dcb50d549f4568ad478ad17b010cec94ab34f62752d075478f651c34928cd5655d868af21c4e95621e1a69aaab43361ac98591b4342154ab9246a5aac1855a44889318bf38cd42f5354dd1e52d3a23d7255c644788ca4b4b4e9565c93786c2c8d9378695619c8f5caa63b11)
(br 126
(k 9 15 0x838954c831e969968d0468ac51d2129983fcd5a2f91f24451d8c8a085054b1734622274a58ec669685a0c122a93e84a9ec488952b4c2152ad45d0d3e84da75a275888a90d11f49149898893929f4d13aa743e87d0ca9149849a227d3aab4444fa1f52645caa9f4ea957c84ea44809230907540536444494f67348984282854d87c9cc9d48b457a15a7d04b3ea7455622951f226b1b10a3e64a5566a7b5687b4aa44688fa1ed2a9b588f94442232d858f6a0ce50f13aa2c742b6161374b55b0b47820c9f0b4e898d4d113e5358da448d90f8691e9b4cafc19d2a5c94a2041948eb7232674882453a1c49156be45c89156ac432a82a5848245f21194899d629504966a9158ab4117a2a6aad256222456222e957ca82cd1412831780a94c212a56a6c29298a03350e32556a4415ea688a2e8e895a0a9532ab0a5568cd8685591ecd156910c723e9655a962e2f49121480a942ad263e44294a55c5c58a033542d1ead84875214a910a932329120254a94fa2b40eb451f6230d15e22f452a9173a94b46cab5288918e8da8a7d42c0532c9)
(k 9 16 0x819f499324ab152152ab1530746d328bc042dd622fe1613a508735fac66a2dc58a84ab2169aafe522c4689ed0b145297293da16bf09925522ab888858fe285527d07d1ccab2890b0fe932acca1ecab50a44228e646cfb557c82157f114cc80854afcab88a65170991193da36859f57f258eab411124d5a4750a4951d519f422e958887d2663a4244cc466a42c389612dc713da171116eaaa82f90f6aaa3a84c664a911018888ca0268c466a10b112663a4a50f1228ec445148f274a33a88950522f992a6d7e25484ab484c643988547a370164af45b82b442a52953dafe2215219522529194a82dd0ba290b9aafc55c5d5a2fe0311055ab57f25309172622dd9220ebf20ec99ebe417a950bd9ea4b4728a92ab57e5140f6bfa287b9ea5593113e89b13a5287b508ad4dca464be45c93556c449aa222fca194c9612cd2164e495334ad9aa524ac26b0ba1ab434499214ad7cc6e6e2644cc44569331b2169aa5215a9988cb55607f2a64a5b8b71114aaa4f61d4ad15b11476362744095588a540feb1ac96e88ab6167d0ea14680a652a0eb115552d5ea6c8d8f95683ed556e15a6115a7d88b357e1eca9adc16e3dd1d5695c944c9518d8bf132ab0b105d3d96f5b2ad5aa192c74688d1a1868ce56e51d3526ad18dbe61e26af9117a2aaa1947ba188712643cf6af9a9c423cfa4cc2c39adc4caa41c55a0f73542d32137388ca9951af40e254ab454add262b4a947b344c9113ea55930d)))
(br 134
(br 133
(k 8 12 0x1359ba85050429533788ad45089f2b5561fca31472b27d7e2644aafca14ac9f12555ab66216ea115aab1162864a2dd115eafe3a9b0d14e83e9a311568d113a83828811024d4eaa32649b9379aab5422648124f110992b66e93cd56a137a2a649b830a85064dd32ad15a519374cad592af11e4296e25505418b7508955584087588a3c88a156ab913a4f84ac45054184193e5d1379285464b379aac49b906815091720b254ac285594292556cdc888b90e29d5b91956d3d561424452a7b12527d424950227e22851254eadc3094224a9d25622ad5f840a149aab41a55a26aad2153f115a853d569b9c45aa7c56a84389072fd4f1c622262b556a5592cd)
(br 149
(k 9 13 0x4648e8f992c9c43c94afe4a43d0ab721e21e8584856cdc56a5aab0994aafd0f7c84d44953a9356cdc56aac80a4abf8e8ab142809f4d10a93890a92c760a9b21e2047ca6a751277c8999aa544663a7c9379aab54224e549c4d1040a6b274e97aa38284755b194d424e3a28e0a24b2d4ddf29ac9d6a264519274cad438a02879359b9274d506ad64abc5a893a74b5828ab10655c14a7a3a24e7524e8182ad51e0ac8d2a95ac750f0b141858c9d5628440926b52ae361072783c150a43cbd03a9264da853b055bae49b8f94d61e1264fc9c508e3352029b8288b45c26df28eafc2ad6280c144a952c91f282a6a5e8a2a6b054096164ad44757e5a851e4ea1c04b182c951e136bf43cb54745abe45096249d030511e49d2a254e2c983816b019ba331d26a255015f95628ea1c056af914296a1e4a5358cac45a8b54a517a191d9391d8c838a55379ab255a324bf2ac64925426ee2acbf938bf15a5caae9e9321e4957e1c5569d262588aba7a2c878ad2e5565fa6d6ecd)
(k 9 14 0x4745e9165aa1216e56ca42529a9ed2a45c459ac924e2acb515a4a8fa20cc9458ad9ec9f5ab36222ac6496e22c83152b588d6e3b1913914325ad845957112dd7222c5891d5bc945587b418a7a2d924fc459b0521e509332f5921935f4dd0f5a868afc569255594727c4ac057ef90f61f49f4064a68c149b9565fa1e26480afe2331092ab5565f8b724c2ac9d50c961e1ecbd82c75361a2bd43c1ecea24ef94d52a43c93be53556a849a89329f5f4dc9bcd64eb51321ec9399a2e1274f45c9922f355e85e8f7275ab255e0932de3aa112aab2da43c9f5ec140ea2a50a938e88eaa622b55c88caacbf2730511d5f8651ee0a75152589422a4a12c4e24ab242b6221d60a41447ac5927d26a9890f2b55627c96ab45693ebf888ab2630f2fe3a0ca5c8e23e9d41ed369f8282c4a182d2447cdc53d3749855d3d37458a9479c488a55933317e50821c931ed4253d56671429f26ea1c060b2507527cad5597e255922a4b727afd1621e4a13dcd61e26a7714580aa28921f43272525922e49c9c5574f0a142afe0b170e27ca3a2f449d5182a0438905b0b251e3e480ac2c9568548e22a45ec655f4a9ec389523249f8ca3e2249d0a2228f2148789ba3d92710f6ad9aad59b1b)))
(br 128
(br 141
(k 9 13 0x45cf9093c5d4a7c8af1f3312a42b5f32796ad445e4a295922648bc94a55aaf493a2217e64c9e2efd22e45cd1528852bd6a2acf902154341958bd7c9f4294fa5ec5c13e49a457ad10812f54652cf6215720b2812a61572595a3c9e97a8552ad64f051422ac4aafce657936284444a94796e7e8a142b24fa2b25f95705928fd0f229682ab2845056e0955ed05fa27a92d2d4193afc24e952967a49cfd5068ac91522fd6e0ab9ca8b2b10abf93c162e1ed191f28893d20b2519ec6a910a10595aac4ad9252902204715e8637c96d1e3e496c44a0aa24ae5a204f9a2c14f7275ab342dc3abf4856688f132bf5e9070c983c0c2654226454a3d9255cad4a25693a942ad0a4ad4ac91414299abf15256d2b5b8712569ea164f058b881a942655a1cd275e8a966936bf15a668a0c5c5b89b369532b52aae4a121165728517a2b49914a5dcb68fa58ab08ab942852a3c5ca14b3270ab24c8f5c90e14181c1d2b52aa56b1d)
(k 9 15 0x4cc74cd17a668c97ec24429327ea2c2f57e9b0c92d57a325fa26a92af452d062f592fd8484da14fd2122956e424c97ed4d9a811fa848324a145936a515d4dab63a50483844b25fa5ba2c50a6d9ac719a5e9278284dc1e3a14a837e8a108352a2c50a6d6eb9045c744da644944da4f418eadd4a264b95a84dc74848a8a969fc963a91568505329b07356a44b91179382b66b2f11256d4e1215b354dd258e8992dc93a5682a57e89b16a26e4aad2128b8852c693a5682fd1725691645d224dadd9aab15e2ad4a7c849d4a7cc956a092a3d7f1724b092e57a2bc3e96e838a316a1a23ea0d4a8f2ac5585b5a907428ab5bae64b278292526cc924a5f992ad10764a9464854c1c2cc954ab503f96e4291993c941fc8592a6d5a0b72a62f2f0c63f9360b28f938595b82c89a8f2dd532552aac4c8a6aad6e2dca94260e2dc5baae4a09ac8cc9464c30945c15e4dc8d4211930a6d572556b1c5591949ca95a8b58388324aab2f56eb98e8ab17e49d6a296331d14b57632a1840ad4ab93c144756a0b942c76120a593c750592c1c848ab8b9922d454b248c992c71361a64aab8e8b57cab423ac923b4142917a2855c764a1258eaad4a15663c5c7d22e0ab766cac5097e29556156a508588ae56a2e57a26b191cc8c992c712548aacbd0c7508a5a56c7648ad24aa924aa091929b4195add56a524e21ca58c9561528f5cad63a45c5ba0f230a55593158d6a4bc55c9e8b111165c98e48d2b4bd11559192e4ab5ac74528c74754222225503455f8bd294b92056a1525296f1d2c64664f1155c959b03))
(br 131
(k 9 16 0xc97cc9cb9247091278583263695c9df249e12b51514654a5885f85894b5150cae5242c85afe2224f0b2364ae12bf7c83453a9144448a324ae4e48d37095e90315b0b16b9591120616f92468c92b4464f095ac942a3259585cadc056a6d42a52c6a28cc96463245f847ab49f5a993038885b9e509212bf14f4ab245488f569314452ab57cb3446d0ba785faf4a5458a2ab4a54c9034ad0b136236f94655a66afc8da06a19291952c5ca4a09950dee929b40c5b99a31cb95292533423c9d5b93793ab57e26ead64cae121734b40c5c9522949bb264f2b26e2864b1b42d6b1d1f28e8b9262959190b418cd068a4a919399af914992c741f268d6468a4ab79381d51d92add3666c2c68c8d7e31c3351da4c6d0b64bf42b2a18d8af9588d9c41ec931d536a18e849e561d6169d5c88dd252b66925524162cd476929b12a24541285722845b942b90a1928932de831d10253d22102649ed4249464d3d62cda484aa8449d43257cc6c38a4e4959a334a4a0c53e927caba66a867264953296a7a83498ec2c85885a859a9382850b1d49c85a4eb9a08cd08324481b09621fc9550816d3abf0814e97283166832792cacfa284908839c85e9c4b7136859590ba7ae429542525535c949928b72a6562dc41942a5858a116250c96471d0e2419494ae4a2444dcac835c84094b2b24a7b50b351614249492cae4ea508928471a591928495257252567193abc92840d2542cd1218da161c50b2a490c9e56b95a8b509138af4fd1168d8b795a9eb905ed56162f4b92947ca46362f49107f9b92141a9424d6a4185bd04b6b995c9da305)
(k 9 13 0x49445e46fd11b4e881c6c4e91f2b3ec14888b7929fa1359bc445b911388fb255e92556c74519414ac47a453a2dc5bc963a23b237e91116e7ea2209d85a567192c757a9b20a244205462c2915bcacb52b485a3a5b8b723cfa56af64a07358a74bd7ec24829251c63656817483494b09367d48811556912a49d38c156e2a70520a8e9925ec8dfa0eaa924a9d2d442d3a495525e9f44e91e244759a89d9288f5aab44d63620ca79ee169588b342bdf28892742484c657a09d85c2452885cd6131910bac8c7137235890b10e4dac65218f0b24f1b217377ca8446d0b48887a6c919294dd0f85a4612bd1278590b5790342d7215b1b42df215b03135949f32b25a43c9f5e851a94af4e86956c2e12b59285cac50b1071921613b0b247194c53613ab12f612bf7e82e63747106518835ba9449e5e1c63688af415593afd22fd0479fa5ec2c2d4bd4f81b57abf48c6e4e2f4fd0b97ea1f0b40e132515e23d7249c5494d8ca4e24e6d10b8485d2166d93a0e4a8f24a49d06a31364a442ae492a9b2741add4a05f4288596e4da164b092e42dcf98d81b51ea52fe4b275ecae0ad1)))))
(br 104
(br 129
(k 7 10 0x25220e225888f5ec641f284a8d222c4935cafc13b07849113e55a8090b10b94cad015284ad3a0d31156a4d72b504ec4572116b916e837f89488b20e22b92564ad7e222b52b506ff8cc342e4ff4185196e60a4a915f8ff0b75c8b77fafc5c85b528ff2e57e9318229aff2956e8317a5288d12547af47d84a8e5705)
(k 9 15 0x95916bd9bc145a895cde0aa50fd9190d12d93ad5f212a4f92b528c10f947af5232782c1c5082be0211abd17aaf95c9e0a9b092c5cf97e853442d0656a9c1e0a20b2b4dafc8c888c043e65656c956a202889f44465a20e84a36461cc94a5e326b2fd7a2c4bd1625ea2319063ce51a2048d11abd35c8c7ca36bf7e888994bd46c4e5f32b2724e65288cb61a233113e4589f2a124aa083ac45434963215b119691b05bbfe6a7cd0d1a5faf4519822350a28cc10ff46935589f2ad50826a4556c465a214a1cd446a6a51d2b92ca409d154f6ad9a8bd2dd0af987c344889146962163371625ba0451a7428cb7418b746b1e820eb1926e4ed04b12fc4ca357a2ca86a341d6cb1912a48e8ab111a0f6b1272b73a8b14a90b410b72b51a5f83da64bd0ad25662b126214cc1ac9624c56e8d87cd5fe2543d96e7510a2c4bd4a8bd1ecb73aa5c4292a8090d4fceabf888752441ecb70a71b9ac3df2fd4dc4c8ca0a0b524abd958fd4955b099b8fd11a5b97b0516a17a9182abc4ae0aa58390509d869fa2224de4b2710229b2b93c356a21b4d4949582abc5a92582a949282955b2595c25063f5190ad4de1aa110d9292d4355ab5898fd1fb0921244dfa0bd9288183c9e0a915f90946431d4a588857ca849a889a13351f284c957ebd0ad9aa1e4e42c53a4d5235ec957efd12544d5a28c853044ae6a7fab66e2628d20c5e9313fd5a758c8bd1069d4945e93a549d4494830755eae6aa855fc343065639886add0614a5ec9451982304b917ebd42cae1227c2f53f0d18220d6e435472b93c15370b))
(br 95
(br 137
(br 77
(k 9 15 0x125aa8fa80b54fd098cd6222c49904e9f48f8e8cd1d6233f7eaa42747d988910fb41928122a998d0424682aac952a2543e932a9202b76682464a7d146992124c4fa1123ed064a9d2025bb343189ea16abe44d425532f98786aa66020c140963354a51d23b112aa8eb550928f253189ace49cb5424b554a8d52aa652aa549ecea80c4492be42a64b1d9f84aca4f912d4ccd44d5328ec6c9aa528e9f266851ca4f94ac941f6aa2028dac2cd3c955428a13049551b56570d22292895c951d6a86a8d584ae4328750ea8ecfd2ba0a5b2524a3ac649a9aa849330147888cfe863fc244ae9531d8888e98c5ccfdfa44447bf423c7f28e7ed5809bc4fe227d11e8885c94d230d548829ae4d58ec443a9226abe67e28c48adc8f3565725aa8991330111d25b113aa1e84a4a6310188a164963b3f1359992d4c91d8d84296e51d552d929392aa856acae1abd)
(k 9 14 0x8ea02b519a6aa846a9f223e3aad0b5061246aa554e2ad21a354af925aac757ab725cec8691d3e64a23a2b49d7cc956e17a56be44e9731d839352ddab2b07d2228eae53a20248b55420d5889f28ed3c555f325568f90d5889f2ad4045bc756b1b046d6aa92f63a3e5016a826662f945dfa254a91533b16e6acac2649cb565631c2e1a254d5434869ab3b46c2b57b093988b92992aa4495177c91754bf43f52ad507ea54de1c64a22e731198b9ee86214730f99c9aa1c519928f98d8a99d9bd1ebd48830656d52568ead47c89592b7ca22b5868b742c42e4b114243da570d6aa041ec9cc2caabe43d95585c461a2163dbe5fa40c234f685be485c348b9417cbf5aa950f95a911222b58e89bbe51d12a7b15a7ca3a88c2e1a2227c9ec474ca47c2dfaa9095c2e4a6a824683257c83aa061a4e555119928d52163d9ab3faaa44928f68590b6aab41ed0b9f8afcee071d88af4faa31f21b447a542164aa46aaf9928ad0f951a5454c44848b71dd5a4452a730ee4692915285c452ab986812a99a4b3f45d2223572a91254a891478245129d2b415537a46829598be41de668b90945ce612b115cc35fa15b0d2027c888c2c8bbf52a911fa858b78190b3f52ab96a9252031103d91f113f62e951aa26a8ca828f88c0c2643da548f8888883aa566b3123dfaa912a569412b501478ad2226a86f7ea2e9598be41b55a1fa36ab4a94788110a56c453a3e48db24858691d66e2bea79bd93110619a9fa44616d54a91b32442d0a4d4fed5508771357ea164295246d11648c933a54859aaa14cc359aab))
(br 129
(br 134
(k 8 13 0x2de5616f259dd54929aa95907157559dc744e88d1f45aaa54619246a8cd54593b0d5459f69203ea57190fb5585a8c34932ab20a8c91164869356568b4a88d13a42d6b1112a8c91a4655585ab485b545693b2862069b2b5aadd06ff222929aa5b88ec94d5aa88ea0b252dc82b565624b05223198d882c95110a185a149923a64a02b710b50b551612a255164cc444084fa860b2503fc9d0b50b5556cd1aa16f2b9492b46e3a2367d24eb58885aca51d4463223b4f10b2b82905216d51ab09558b1204ff23253d5585c4442e224460a85092c7511aa921444b182adc3fd1a276ab5b8559435585b5516b9)
(k 9 15 0x11d116d523a6a96a354548a99dc7516b913b8eb348e8b71ab279293166be44f95a5e92516e93ad45554b2532b49ab445ae63a27c50c759a16b2b256a493b4aeaaad2e44ed6e5ca2dab09055ab572848b9216ff051c2e4b095e87fa569301b4d32584aac2b4d6958b72228f4589151af47f845c4572b58e8b712a4cd7a12a4f9f46f4ea8c4e88f4aaac1f52551837a75821254ea2c4eaad6f1d13a1236b4784e89d3ecad6e0e69d0e646aad830915622cb58d8a1847a75223ea2cab5b98207d9cc6c5a8914d517431413e834a547da7cad46ff1562752624c2c516ff8d845a76222ac8b2f41628e9f5169d5b8b52368d2569d212ab60ae60a4751b444b7222ad0690a988c749f4787326aff2560e31d399111c5fe9d5ba2c9295a24b2b5b8b92b464a5622ab66c642ae3a5e84ed46bd276ad6a855c748d90923a8b47af4509462b46d55847a833517a56c8e12142559c4559fcb78eb55222b445af423d262b4851112dd1e8b5e841d1b46a4d6b1d24a49646424b58e84696f09558a12348eadd16d55c9112dd1b24693a364752395b5428450c1d0a47454c451e4c42d63a92ced6e285aa8b2469583794f45c7636204989d485256221524ac464a495232468d142aa82dd051f27116b76aaad9b01))
(k 9 15 0x12b92a2f0524af90829f5255ec645e8d5495f28b8d54cc042b57a414fd54823e4ebd17a7eaa6031d21a3e602434a98e84961af94145e90d54c76569b030cad2a3f495ad5522d57a354b51aa8b20a26daa9508f82aa4aaaf602ff046ae445bfe0a26cff4ad9a4945b9821177fa12592853a3fd2b0522efd1524a838aa56e27d5acd919250ff1731746c14fd0ad1b5f223b2145d723e536d50469528b7c82056e2151a7ea4e2ecd11a0912e62e8d7fa3a568aaa4b1d0a926e3a84cd5177e849d3e4aa448486b4c92a9b0fd49e2e22e42b96a955116b71aa5bcac8d95a7e88d5b8956ac5d9b238084fc948eccc4764a474738b8854ec299cc8ea6e66b91364a94f459171aa8ec95262e73b2e67309f88a3a9b99b361aab05ec960a7e85264abd8e8496471d23a49d1d82c84335423551d3364a0de66ccd732b0d5988a392be53615256ae4ff1fecd1522f6127fa8c4e89d84a3a0a9889ecb76685bb34ff16f2311d888e20e2cd2e56e4750947ccc1c63aa35ea6e3215a41864c452b330b1c946a90a8b41860a0511116b712a2ca8f5550aff99ae413e8509f508ee990433da54255929d9117fa2e664948b082254aa5ba6506cd0d54585aa2d06204a918c428854e5aa8b9b85a98c223439ca2c4b519556726acad2a3551d0a1356728ea2c8e98c2d6324a895509824ddab2b3ea8c4ca4a25447ae5164965626460952428814459b254f885304b70b94c4cd45b54215731d27e41d1d31907354b79588f1bd167512a66892d9e6a0a93db345490abd88a7e6606f4c52b3f22c284c13566e9286f4d43e5826abfd314acac5482cc457b1d518608654c84b6628b6a8c10aac448145b557343125b1881446670712e214cd45adc458609316acad2aa341a6e1b0b)))
(br 92
(k 9 15 0x2224968286a0a8c8928b76ac8c11f258c919296a95ac742d6528e86aa0e0b0d958a08ad475531114b54b5488a4a16b118ec66261498ec246aa848ec6488a1a12791c051143486aa5aa49d1924695a96a98ead60e2228ea3cd50838887fa0c4b8d52dd072b82c3435602355424a454c4454c748690d4468647552d55a92944450c76330745c0c266c70de919064fa3b2126623c4e99aa192cae0a232272d52de0a832560ead55094320e334c1a188b5ba0e0b251aa354ad1ab2b9681bd5a9515a5ba22758c8429826aa5a53097429826111e609aa6f0ea25c83458deb782cce1a253433051b11d5ebf46a852c74fd3555244488a3afd3557a2dd1b3f5113561a6f21a445214ac2234356896a33675b91947af48e91196c352e4a51d0ead550c944a51163888a3c4b616b71fa6aa357b0989a6c4da2e91a0616ecd294549362a454a9454ad454c951e11eb560854a956e1dc4da7d5b1d18220d6e4751f0512349d1a48d365bb565615a6accc609aa5bc151b06aad4566ae47c95061367f94c9388144536474ad7fa3e6620a88a3b330669ab0544488c76669b8dcdc9292a5a840d82b54691b304ad16b198e89292d4652a8f13641a06ad5889b16a4666626cacc2c5a9014852b2792a3c2168166adc4f8ee4188ca056ac18280df0599a6c5bc2caca4e4e69f036acae1a4445050b88842d2b1156c944656a24ab723c23e22b554c748da4a16a8f0952996e5051f1708ea3d6b0388b3445c4864e85c452a25aa088f9f9bd172d552d515523e3a92911474d52328f8bbf48b84abf5fe23495496522151b494b58e83a88f4a885a555b2d03aa3e16b58889696b1112a3b9364f2172b6ac3626ab)
(k 9 13 0xc714a669ff2b13e4252523a4d64a6aa858e9b0cd478b54648ecdd4612b8e8ab7cc95371b2228ba3242455c746392555c64475096ac8e570326a46e3a869aa14f8ec6d0d6491d8c8b523242592c707f9acd5919372128ca3d2e26b0964af48ea2e6484de371d5aaa5462843999b0d23c2130d3994a669dc950919a9090ee993f8997e8889aa911426b5bb1d563e51d0c78ea232d46425aab23a143aec8daaa163a65094dc4c2f632233094684664a8496f1d355422770946c20e129d435923551b5ac3293a6ad55290c144454c06968f0a94663a445ab131f29492923e3a869ab092bd6a25af909899b0d99c65231095e87ea3b0f7c91d3e43a9328323a476321ab0991a344c8d55b94aa163c4d3610363c245493e476061bd095e90b48d1123aa563c642a42a5198ea166f23b2363a847e8528c7aaa1b0384b247c893abd094f87c91b23e3b1354ad54707))))))
(br 95
(br 85
(br 125
(br 106
(br 102
(k 8 12 0x4f525425013f53524a26e02c724a1369123602bd037a562e4351126273a98fd42c10b3186a229509b88af42349b8892585b1e6640445895888458a9a2d230b216c998c344889145af6262b50115a26e02c712b9881cd5a4c5927184a222569b49c63a56fd80a544452a0e2910e28d80af6467b24a2629aab64625619c9185cc4b97e891828318b9246162270b64cc61a2448d24a18c7123662a6993170c72f4954d8256a34d468bd29a53682957ec8e026d)
(k 9 15 0x2b42c66a9508d5692b3113540e228918e81a1ac11124a91aa482c471aab1cc90a89c495aaa6292a7c3389f3da4f019a9350b7ced5131b14fd958446aaa4a541b55b2516b9ac06072324625480af50d429353f4e622438b044d6021fe4b2381880af50d0bd27f0d42846c0436c367281cd44fc4fcf6bd8893f28ea998222e7f3986c2c2267219285a261a273174a8458e6895ebf626415014340e31b378fd0868f1fa733693f2172b1fa9dc5cf69511a848a1255fa8092529c9512b4d3261a26a7306d33c0ce29f0e236838c064642c4960a7144af64e911318089f9ed2242d092173110b7e88584c8e5621335444446622230d609cc405119884a98a8526a7384c8d3e1134890b3f0734891142a244450a222a4a55254890911234a128524e9180c8d7a26a4c623331124350b2ba51e1b1160c4c1d5fa8083a9424abf4a693a7ec06624044491a2f52a7384c8d8e22289222c1033c942569a0fe6d92c06132381a6c234fd458849fa8b24a915e8fd1469f21282a22859fa950fd37a0a8590b4c6230d2228587342c9b222714890d4051142af51226228f27a6c3486a1e51e62fd127869137ec5c0a689a45fa14d48a3e1b0b2565460626c4dd36024c48bce5fb233690d09b86839a44897e90d40c84a1a7346a7d82b9))
(br 130
(k 8 14 0x2153e80c8c40e7e51d67251525e96648d3efd0a3accce51e022344490246b153ec10869ed2a24685202998d88910da3932b30714c859af51e6d92899a54892568ba7e919b44f8738bacdfa13ab304291b3d494db1724b0324a46c3582911016289d3149544880c44a30914aa03272921fa895e92b45918c560abc8c98a254234e664b162213e891224f88564a844fb1450885155919cd3e22ca148a55fa2844eb04254f651d66608bd17a854da7c16727147034e83dac52a2cc40d1e895ea464b0917a8d88da22bd4789f42d462f5117e812799a066724e4adfa734fa3582b911e4d426d0b6349e3623271314a17e89284cb169b331420a9389d58a17a50a464a2771180c8cf62a449e8e9124e51d361c4939370147c6c4da9f110c92a4e24952229291292c950bf566cd)
(k 9 14 0x2e459844d227b889252aa1fe4b132e55a60c3493a262267b4a83da553657972fd166808c52cc3692723d5e2a57223d9b019282152b41152468a0d8ce73520222692a29415252a1b4b392c9c8792249e02af24a96925938892468ab9282495494654148892cfc91d0602cd7e83dc9cb321e4fa8e489462455b0924e898669d4ad2452607b19d232715151e4b0915a2ab3f56d23130e2cd9a8c5252b928aa8a832591bf6163149f24b0b14d4a98a13f38c4d220cb2527f134d90f4055e0e29123292c3c4aa4b01669ec15c4d873389ed0b48891578c514785c96122b440ca942e4a8f14d2ba16855ca24428588ae73488ad25525316121224d9ec33c2c92c3c42c059ab388af408989a44af888af6286097a4452a9117a62abe1a28519434bd21a0ce4d51739acd0a10a9aa257b1310a141516569ac8ce7090a3448a2a032313593a257a0e289a258aaf7e886a471b08550566436160712e25866b1345ab4a110b0191bf4a290a11ead24415b3589a1411f458c94f9a8ae85a556631ca92f4a287598c34244e21171356cd446ca3aa73348ce64fd0d4d62648e76953dc459ac9)))
(br 137
(br 124
(br 102
(k 8 13 0x22d3a4891a22eaa6508b46932c512aaa8919a89962ab418b35a0853c34c55b89a98aa75688fcd4ad0a0cd52b3112b0d282c54cc6c244ca234479d6024c44c8993acd55a23d31057e1253b266335282468a964cf44ca025691729d930d4a9412644ca2e8d26226e8da2c045383f94445a35331d07f22d32ad62c4445d22028cc53238923351235556888c34afa46a72462a2a49e48d9ac2488923171495990f98d049aa1208d339849a93137a4683554a845aa4504ea9507f2891d4c4f23fd3943c28a0c75a0a658afd06124488c7e7a0c341aa84dd5f38b249a992126649c49a986ab09122234aabf4c34128a64c5e62262b723eaaa6335568950b72ca34af9179892747cf6020d224f013c93d21f35554c295264a9abeb5a9e324b78ba461ad5)
(br 106
(k 8 13 0x7120d8a8d1065053587a24a0aaa3f5358799295088b1676556622ab119aab426a9d0b28d8089d26a8d38845cc637a0c389118b88384a358a485315044c51a314fda090b3f6aa751351bcc28326b0f18a93846a64a2d066b014a8991645055d28b174693a1d5fb2312b4e8fd3a9bcc950abc4692a254a11426f13aa715e4a867638da999c8992845058a50a744694e4cb06562744a91a255313153aa704f46a1a4c50d36a66029b22ea290945e6207ea3cb7a5c5e7a46cfd426aa2f64a136469faa72630913685c947e8652361a2dc7356886cd50b6389b42cfd4ad2c4ca822dc8692afd8b89b2dd0b92ce445e7a9a8bd2b64b03179311428d2f4508a12553a524aad3d5b350950953ace5425557a49cb742d5b2506550832d05174abf42dcfd13b39a4f491175f5388b5564a4c42de734b8bc370291)
(br 98
(k 8 12 0x4751b1464e91d54c449ba7a29e6204ca0d8e95cc682fd040a74955389d2344ed2356c94193450954195b3150646fd09d6489d2248d56c46127313214e9d5b8c1266361394cc34bd2342a5331d0815ba76225ac3c8ff231324c4f2a72470905ba0e4648d374adff417e8fd28218e7550ce4a094260cac9189d888671e49d609431d92a6c11aa0a2ea39c88ea8e4a23c8ea24bd2549d2124062e8d888388a0aa4a28308b98a225088fa09d44e54647a8284b25fa23a84a3582af)
(k 9 16 0x4d6722973588adc4451216e9ca4e9132a64328a74266ac10a16080e688a2cca50a456f2509a936998d885a4499147559288bda48d11b01554c988a54574a7468a75b94f0b7539cc40c8f2cd32a7a466a52d3912a46e6a9c89593a443f9174251a213355b9ce1a2dc284b3af845194fe0a2aaa2c819239c8399143999696b35ba164c5111b4b393a464aad04da9e22446025685bce4ad11d24ec9a285529eab11868479d4ad0b73c90b2dd11aa88f08a36adc95a0a464abd0488915558265868849366721a4d9fe8b9d4538a7aa95257d451ff5545a45424449ab0492a4e13564d7ce6132b30735ba2e969123a52e46273238f9667121a246621464c944849c451a0cc90a0a12735b946919a9411460a28b166735ba464a89125194a24693622c896488b14e4c61245cd525488a30a71712249c94eaa14e865162a09550615991f411c523255e8a5cd5550aaa628baea2e0b7d564622ebf358495548e4a7308d84839a2c598328e68b0cab3a5a4f099a9391161c5665088a1314c88ab332d2c9ca7e51d564a91568a921eb5a2e554a1a088343c38a2258ab612730e2505529b117504ea2650987abc29709494f24954226a184a391c9509aa8b323c524dea117a1bd5355a0a452afd))))
(br 106
(k 9 15 0x202b74d4fd48492824543019a88d26c469cd8a06598a64137015566aa1315fac70b9888a722e023f49ac063e2148d26d8abd02355e66c0466ab425a28cc55a50a44284c518a8d57c842b4a148850abc50b3425b0b569429198c351611a7e98b2320288a6c4465a56a1a4248b143177ea4480828683237e8a14c62e21664c444d90b3186b352a1fc8888b80b34848ad2561a808952b47188a445692225484a3491808fd11653c06aa444579364e4d30162c8d7a7b18a8ba6a9288ea2eb9315fa4d447c7602173012c40cf0b58a461a045c852b5549445e72fd0a75e98e3f53545845e72fd4d63f010735061222c469fb0980b16462169aa542b4c996c5c55eba4d59ac74049a94191885a5491b158efd24e4d96e468b7649350b7459935f8e89b33466a2c6698e334a3985173305c9d4ad2469725858b716e2c49164cb62f0d989b42de6245cc72f6462069aab622435032820ff3f8885bcfc8fc8e02bd236c74d90b21642cfd478a34ac5c88c0c1d48fab62223c8ea475580af442e622168b29c45cc6230d5c94118e81c742848f9a8e25bc5c85a2e63a0642c91c7d7b0926a4a898cd58e0b730c7c92851458c3555ec444a88bc7c99d557afd09cb256e16ec98b96122f398584ce168b29e221423256e7e95356492d2e168b216c798c3522890a12648d578fd22e8d5c8b924a8085bca484cd61a6d8191d4444251243e020fe9112264a261a2444d87f48c35433514286c2c46886a128d5790b4d52311246c4536c50315334b285364251739bf58ec1)
(br 136
(k 9 14 0xa92b4649025498ecd23a9294105c95b5d4594f1d496aabd09b2357ac50655492a244955683255331669212049522e64aa58a24429c992be8b64b342d84a8ad315174b858ad314aba559331869012a47f15f3261acd0e243485255552ca4480a4a24a91aa8af26d8b235e9ec09abfe630331e3a26ac7254a97e82dd3b1d13a585255755b0b13253a345692ac913a255933f8690107b2dc8553c742168b5b88b47ae4478f69128a2bc919aa4a4e535475258f925172489535049ac74e68b0858ea9eab5b0a9a44f64945ba2ca78e8489ec538fd2dd171d8fc8d7a45d0331c2b47b37a127327e4760663a6c5e8bea2d92af62a244958e11256cd5fa18e5ba4a9d24a2458ead8691d081338e6c762b045680ce854cb14214c2bd4d89510a4abf43384b66a995bab412a5d23a71458929ec2b64ab730af52203acd55a5e89126a85649843298a0b28519432b14d24050d314ad3a90112532c757a1d4852b49564a2d9ab3)
(k 9 13 0x668b3166b1568b32b57b25059a466a166b731592246bd2631b23ac17fc042dd2d494c98b848ab4b757499046a5b3548c5e1614b458952b563253fc146958598a8db26622b4c5264928cd192735bc5c668995b8a7abe15a5eade969116ecd92c2d662646295b2510a2163a2aa9d9a98aff24e858739a95ac960c345051e62901202b921a141b0cd51e919f89116339404c5918cd10a3892a22d1e2dce691598bd042c04458f6a166cfcc11012859a4cacc4884357a9144842a444291ecd5998317089a0a124063e2442b51648b356618f552a4579220ae851ed9b35508af62c8d9211615a914cacc4699a5caa42bd420ceb3568672cc555227b4a972b12464d99a5684d647251559fa3d0d2121ecc20e2cd18516b348af48698a2a45ec352210a3da859ac9858c90c5286571d0c7aa854cad8b412821d5433518a095a0a842a682c59582454b56e82a19a8c92c53d11a58992a1282c58bc8c53932264b116285a0862d04a5abb355489aac61a42c8d13536ac42b4c5aec74075a5aae8519cda296aeaae9944d058f3105098b1d4c462d044695b3563b05fefd))))
(br 128
(br 145
(br 106
(k 9 14 0x11b5149c4e8895eadc9889daacd44293a5048d5455b9a8288f29d2564ac52828b862d065612b315566afd2062f503b58bd237033f82caf56e282bd7e87f0d627cbd2ab03a6a3440d3a5eadc4f97a4abf6120b27e90319c509cce29f27a7ea545ae7af92828b82ccceaabd93a440d2bd539422f49f26a69628369fa9f13af913a50488d75fac79882066d4889942a7c9a89d53850cf532c7044a7440e6692a44de0a28516e8fa254ebd8e84abf4b489f40e4e6d20663a742158abd0d6629fa2569a8d84a6c6287ecc51d5089e931aea349891793a75f2475310da910651d63aa10831b63a84a758e24e9d11b3f6622baa69fa53849b52a1c495117348c584a34aa9fa915eabc818895e884d349d94e84d7d1a485032aa8faf53611a1fc6b23e35d3512bd5b89ec0c8ea7a29eaabd4864e45c224aaa163abd7eae42de6250898a76b72c8a124e594f8fd63893cf4469ac4891b1f11a495225050a45d557a2849f31c4d9fa93a544892a468929c6aabd3d847d3157e9a8d122469035ca6c8ec9c2f4d611b398fa62fd36891274b583dc9d318bcf5f2cd)
(k 9 16 0xff09f31dfe854d42ddf3251722ddfe4464e848af3fc2454d133aaa9a697fa12b79a87fa14598b7266a0a16ab1b057a2ca7328b9051aaa6d0b118e8a32e50916e8d93759d553584d9eca32de3e59c764abd09d254bd5189d235326091110a5b93a60a9c991328babc2cd322f51199859af49d0b38dcf62e91938bd2362f56e60a344693599850a345351a4d8ba445563623582697f848936b72ce2f485a8a4f1b09fd457b258e91b28cb7305730509889f8ec6c11b3560a36697f888a144687cc6e3a9920a7c8992748d18e858eb047c966204855eadd3611a4a88d275f2234955ea8cc157b14505172830908b0caa7aa98b1d5e8509949597a4de6a852a228682c50895e98aaf64bf4234b35557a649250c2a9d54c745c93ace0a23ebd13693acc1c522195524151a49d2a9889b255663e58a7b8884652ac918af95688547d5510a4aacc3a8a12f50ac97e93b3fc8f98a811930306582a4aaaaa42ca3e1927baaaf49c84e91b398289d62be44984450a62a0a0e2bd929cd274e9052c725488f924abd4dacd6ecd))
(k 9 16 0x127479fa14142c75275b9257c85b9332782a449b1fa5b8fd64864bf5258e9f2116b782b345e8b76a92b4d846b1411ac58eaf446b555e29f5308f82cac578e71766905266cd1462a4cd99b15fe13a46c142f6222a48d8290d45daab90854957a64a0a2dcfd1fab917a2de1a7309986a6dab1d1558e84da548d2a60aff1fa2f62245cb96a91728ea9a2eb98290515539af41cd7ad517257c5e3a1524193322d1739c15ff5b4484451766b245b88b43462936c7af8a9b1dfa1fb0d88a2ed518aff9884688d5cb546a846b557207321666d54d82433346c14c57fa7c578af1264450a9b8e8c57fb1d822145b9ccb4a8245e2213a42c5e0b2708ed1e0a9b08b8885ba2e0a0c97e9055b9cc6488582c9e2ecd59839c7439b141334b4696e5491d7f84ac342cd5a1b57b2516e8b8de4cc1482a4a8690d3cb564e9112a24e9d2360a24ea35e88ba348bc9daa24a8ba0c8ba8d8aaf23a274d503693b25476be7fb15063fd2657d669b1525b847aa4b73145b8b7316a74f4582dd224e91a8316e9311a628a7a2d6f535388d27298adc5ba4c28a829664eb38bb35f31b19a236cd24a23eb724a5ca3d1211d5ba44cd59af62e2b4214b38eaf44757a9b2e4496be57d1649e2ecd888c90de8f45c117479fc5557ab7488b744536444b75ca2445d225ca12224852e4266be9b1365ba463ac16a89286da0b544956e4746086d4796f25628a0a65aa9b056c76361d49526ec588893c45176ab35f303))
(br 134
(br 129
(k 8 16 0x913348f2b4334b9858913360ab71620df0b1354d8a8d3e166724a41972b748b54494a7c6cb78584d4c5a5addff3116e14d5b992916a8b74940c941a2e9e9292593b545ba6cb985892a3cb71465b9276aa44b9828d51ab2516ea749c539324951e5ba6c8ca169894eb98884c88d1a4915684ca0c474e6a75bd344de164cca78e91d98c45fe8920a4952726c125afc7516cd88925444928ad4cc9c0f325255329b08b88a4acd85acc5b9424944c94e92c9e2226525859192344c94e9296e46c9e0a494b713292c9daa47462c2c9286f27e765b89918b2529e3b050489b64a1b49aa663ad54d8112b78ea76d58482dc5bca612d55c82666e2aa9aa324d99c39add4e9d0de4266e5c82ac654ead15a13284cdca74f819d02a78eb15fec1)
(br 133
(k 9 17 0x6aa227fb347e9464c5aaaf0cd2e6365b8d546c4897339236cd0b95ba2416f1b66be5061319cabcb951854c448d89588b35674f18a4a8c54191d254834d8519d4d52555e254836684899a5189b59cdc354ad489363e59a83136578d54451b66a569e991554a955448c515a214a962a0c7ea2295989822148d2a46a91a5b952831fa889114a9aa1ec5ba269a27d821ec3aa3c8899cb759c9c7ea6e419114a8ad2aa892aa95a693721582ff488fd0549ed2b11354c124e182ff9b9064ac6746d2a990bd256223fdfa13e414ce41b1582614d88f28c0c2c5419ec4e8c96292a23c7b6acc46a98ac15787b3f51108d8f69564883236648f6956acc41ee227ea365bacd9a162fd46c3f652a6adc458de5bb5482a220de5ba45116aa24c15cccc136720a982d3456a0b3935506166fd26a4d35446ca34e95a4289d82a0c299663f506224f951a564e3e441c6cfd2627cb5431506c15787b3f51b668b711b9896ed517a828916aa24c15cc5c608a39d8c12cc59ce4a9a7888a546aa242c52a4fcc411e950daad4194958d5f51be4419024fb041b4751751e1ec8f2dc9e15a613f85697a4150a4455958dccceb393888d1d39262608d52f49e5485388c74aa862b063a958993053e1ec6711e5b8b733d3d67274d849a3c7b142a30f64987ccad46910f962982262956aa0d5e3544a8b156841929489b5ab313057212a36b544d888a62b7a7acd9b25)
(k 9 16 0x2dc3f5f22dc5496f258e84cbe44796e4a90592c5e4e911f29b16e7e8b74164acd1064948ba564e18b1d4d892b155e324579731108d54d5e2357305122d516e416a23546ab2449daa82d45229088b26442a9e231d448a718ac92a6334af1aab926e661369dccc324f2a7d4d4f111aa2bccd64c5e6226a9395ac924e20c9f1069294f1d4d91708d41b155e5cc1429e4e11a4d49446a0d5e1393690b1d042cce3a9f4d8852349393646a7d72d56088297a4a8c92f505256a64f87f58c5c4595f53d6e548bd20c994964f1d09982a6c29e8b88a0a285318bb356611746a0d2516e46ce445d1a15a8329d255b9cca916320a6a92b535393b1675f928518379cc93b18609329d2b5672520a6aa9c82a0c5494620efa40a2264a562f2712a4ec39d7d4e0c749cec3550659d7e4a9b099a98931aa8328c355075f928d514649c94205113258a831023f52688a562eaf18a5b8314b7a9a0d320fd48d8c4c883488952658b5353848a9c49d66958bb35f31b)))
(br 140
(k 9 16 0x19a5ec2c5e99b03091588856490362b042e5622b440d128f3144888f4dacd7b251727f885853a4b1d81a242ba42ae457a2c4da9c1d4854dc963b2309b8eacd7a4cc29e3b2323b031235eabc81bfd8a0ad2c97b45494c50af31cbda9a1626295316467b0c92f50a10ba7cd5255689d62853d16c94aacd9b1103264e91192cd8b9272561126292b2ba0bfe360715883dac52a6288b25453895a0a3431612538a76391654c744a8ad1c4a9254f6b1958a092a8d282a2ac62eff056b34ea22e1cd670915263a2eff142cd428ff2bd8ac923aa093f4ad4e928b91c456d1453d55253593329c9519ab09221ed6245c9b22eaf88d163e24b1d4244ab35664458abd91bf421293ade064d8fd07181add9a244af3fc2a5062a4e2cd1365799b0b3d8a9c9c7e91a5eae4a0bfc2f5722dd258e92584c2c4789d2e5462f49b2e56e11a46c8f18aa334bfc5ba6c4ea469b034482f6aa50b34849226294208b5ec7447d62649430908ba991acd38bf4314a1849094d893af4a1488712aa9166adc54845d151d5e8bd544912851124e7fc6d0a13a7ec248ba12ff12a4ea45462065ec745ea6c5ea442a51a5eae56e8908ba464e2dc53bf45ec963a18ab746c539452462efd7f85ec946297a284914abf61222e92aaa9124aaaaa4c510aa1669ee46095bf62e91139489fa0691c57a9192c7414248ade4a07139923237ec24324a92229d0fd4462e114694464a91388388bafd50b35662064ad03848b1206ff24a41c2481c75361667308bc956727125379271031d53c0d229d15e2bc50a462e0815b9c4a184822a4240c0c4f903175ca34408752344ad034d95e818e88d84b158305)
(k 8 13 0x20b03103929fa8888e87956c949bbf5f22549d2767152498a82f940c319fb2b6ac8c2dcc13f5119985ebf51111d4092af9538297317cbf612282c142410b519198247662fd444262fd9193d4d606f934bfc2f511060cadff0513b3fcfd41966f98d8f91f24151d60bfe0623a84a22d522211af9609aa530609531d8285e9f2fd1f2c1356123e6227b12b213032cce6b791a6c88a0a7c91d272f90a650909469094ab542128d7cb04829f22128d6aa22324837e883929ec3e64a41492c244abf6ba3f5119ca8e46af0b3888b72ce0a2dc47622254997e8469cd6f23263031324d5314454e23c99a0c6df2cd))))))
(br 133
(br 106
(br 125
(k 8 12 0x4c4fab1122ad13212264c35424450d56b34838c6b90cd56856af622192a17e848cb424466b25421225bc51669ed5b3186c4c5890a2c5fa668b12b61209184ab44b91125d5ab95e83297ca12b46093f27ead284c148c4c262c950898c4c9556b34608ea0fe5f2852222c4baf55ab986a4c45dfa0ca3dcc4c18693130498964ad8481ed2a9706f92902315255e87e90d3f48e525395c58a7b4ac9c27ebd889fa1ec6392b3110263b061b1348860c1460bf445c344b60a8b84ba461a810912f849a452ebd5ca8c519312e41ee62b17e8c12729392eb182892a44126915cbf42e49aa572548c244fd23115e87b2233126285094cc4991d5faa163850cc42f46393d2431850b1e6266c944b6621826f4c5469526222cbd10a51cacea204519bc9348ae4508ac88b31e8f313a84c97a4c6bf3f48c4e1a9b)
(br 134
(br 77
(k 8 14 0x509031d1022e52a8318e819d44b8811ec9327a4e24cb76698e2dc415022dcdac181a4418291334579466690560ae50210793a44af09129ae460a8ccd4a841946182a395a046098c5886d305724ad4666a542451d60c0e4a6f146306063066618ea12c4bd3044b98303928f92f46394b31b062630430606b141883cac63182a3083c9e0ab14a9f481935172812ab112b289a3a4e483c76235f15f5c942ff3185899ccd40cde4749ca34752662c4cd41a2611a378cd3accd737126241a2625d72692ce4491d9fc0d6e8b083a04ea0f713488aecb4279174b40c1d52b2758893a047fb1c4586f3fcc667508950c19fa049b98c3db1c378811312593137a56561bcff31c9c82a150351a642273f5e8a344d160f99399b2518313126b9959371464457a81c94b90b798983138e9310c711222b130506b5)
(k 9 17 0x4fcb72765bae4cd0ada6bfc4c5622c4569422c56b31142f93f8831ed2b132c96088989741ad44bab42d4ada692a609f5fe10740c64b04fa41ccab111346d03475161718998503226c79987749c7c9831392a8449496a64ee0ef7124a7f5e9134594d81ab52212520ea220e2298ad422c95889f22e23f9dc9295d89a2c3fa5662ad1432264a9ee7e0bf711fc9598a859a2d4988b52660e652b4a488b2d4999885e96248ccc992d60e122989848b11d83a627cad4b21228b56dc4334c79894f11f137c84c95b5d839fc23a815a831a0c63a444a55f4ee66a7b24fac124e0d23ed3df22567d608991834b0759c95b37988f966a555e0fe42a548b06145a2442891938474ad45d2e4a214815ac1c5a8b516a814185ec9522252770c2bd56a5c4ad6a256af4ab0572930931be6249caace5f260890d3449d6af90819bb041328b4195f89842a2e6e234c94acc416b21a69f224ef912b3111d31b066e7d7f841984811161851a5093228432a65920c931a272d3dcc4898812864a8b82554240cae4e4b53944c5a8ffaecdcc2f908141863a348126592c15785ec9c4992e60cdc3090a8187b2658a5348ecfcf95e898ce442a071d3fd8e40d165f09fb14de4c8c14090345a0c2567b938751bc7b62a541ee5aaa8c14cd251023ba65179389bcc4aabe4c242c4d22254852245e89142a5c4cd172d4959226f40b0572a3))
(k 9 14 0xb92aa9899aad2aa959924c55a950c15799ac71221852356af445885256566384ae469fa457a9b0c10f7214aa2e224c16397a24a952f64e12a8332491122bd42a8c3d98203e9eeaa5c98b234582451215d98a355a62a8d8e0a3628a323aaea2cb5aacfc2bcb5aa98a92c8d7b111713a9314ca2e07598a64285329b1824c5328ba8d8e1365189145ae488b157afd084a3d5e5a8af264b5988c92454233445cec995689d0b528676488a116aaf3a9327d122bd2961dd42aaab64a2452b0fd508b51435d9884cce58a1f45ba74bd92819cfa22d1aa12d4bdaa93c5ab35364dd55131aea6e9945c5eaab2515a5254215b5d3f6622f58a92c9c2baaf628917e97a2d498b15252ba6296a5ed54fa6151be4116ad5e9fa284ad0a13a95b257c8bd12792be5223e44ac7d639111f57a274bd121306564192b489f5f32517a3e50649caac9448ebb3195a545551654d7a2632d555257cab55e415211227ea2292af572247314a50511d4591d2e424e4e9582c84474fda485cc764249622bd0853360a88b1c13ccd4c895907315a898c8d1325c24e572792be53707)))
(br 94
(br 89
(k 9 17 0x31488ab452d477ca23250977e92588bec9c8e216b3588c64a39920f2ad26ec9889021253d93c97488518f6aaa4451b2488ab4c30d0af245fa1a31118a57922245a2fd28268c160e0d15786723d2948bf5f613a8da8b471ecb71f2889d49f11156abc8885ba748fbba464a51c889ec3eadc3d8ce346be2928f1eca3a396e750a219d6a9f0c6518f64455a2049964abc444ce2547dd25253d8b0c956e0beb7292929eeee55505256529186c9c5793762848d2511928b70a9a2e7238c1c94a6f2511e26e4aa994f10a9b2be6f118c8a7ce42d339a7c6c5ac1c58832a2e23371221465bd3d379c83ed3d378897c52d2905fa5d2456913514889b5882be8b3752e232586c744d5fa292fd7d9352de3243d2b09d23d221228f9388f4dd1c488b10965ba451e26cb711e7d25503190854e89b878854f89d0da34a3d22d192c24838b705f5ba444e9c42367b4a94f24a9d38c463212a4296140c1c25522fd09192adc9ba4a286938673269e7b4ac461a10a7e8929ec578d840c950d5ba6c2dc86a164e9f09324e9f42a75a2cd1355688ca532b252ad9283488f3e9295688f27523257c89d23268992569363459a31445c6523350c5488c5648488fa57212554fa6556cb43e5220af614a55b2513faa95f5566e0573ec6445b16a71d888c52b4d1192316224d8c90c54c95c62add228f1a28e8d13a85b93d229d7e9111124d84a937113d888abc7d4786126c7d5188b1f4d15b9d48887f2dd113eab44e6423347d88b243b8fb479464e43f5254469679296c94b4889163e97130d54f60fa5d132688fab897c694b5555ba461b13)
(br 81
(k 9 17 0xc7063d34bf0d07dd361b2712b204a48814452b3f86892c363a9b232244811559c97d2586abc1f632688d13ec889f61b130d14965263c241232584892ae43ea2226c26c8562a743eb1e4a445255cc7426e4a2e50b093fe3210ab9102255256385c97d0b0949df649468955204f61f4c58ea4b111f69287b629a249572fd89c8c2b456894cad23258485f24a88a6c40c2426b4384bfe322b52513f489533ec4448bf6260b54ad342dd11899f42dc7f96f4d90a2222692c75029b1118e8fd4e5118983166e2f92b390c59b92b1109b8ec96d22548f4742666e4abfe9a9186810a7d9cc142163a2169e206124dc9488a3a12351555fa92c4c21672a6a225b8950c2859990520a858b89b5a64b0d0934895a2227d4fbed729710593a124264a068965222dd372718a4a96aff868ad344a0b143466eaac34445234d90d23cc73e9555694550431e8b5548c9626f911e638ad88a3a1fa49490a22c53ac4c88a1a505116291192c75363f505494b8c3417d8a52429c364b1d2322a711629a21557ccac2bb1e4b13489631ec6311699a4a68882a23453086898d5393ddc318ad4594549505434c34757896bf420511a2c341c523050fa1f63a22c4993e5b9f60b4121a888a4c3505938810ea6310595a4c3ea4e9fa2bec4284893f2782b4415c9f20b474451e4ac9f7d9112932986c957307)
(br 73
(k 9 14 0x414848957f8ff66972fd172246cd4f9233e5232515a0b996ab4d111d5cd5622344aaae5fa15b251a2aaa4b1124a245a218e5cc96aafd91868bf43e95a1f55548c95f31304795b099291334425e5ab92123d8ad2e52e91c96222444babccd15a2b50a3c91124ea2c8ce2b97ebec57a3616a389a29b0e2cd24a899f41ae4a0d6970bf2382ae56e535255691d12a38b3447c4c4583ec750a54d5e1d447c74af5aa246695e7fa2607d8ea1572971433ed9a1f52589889d547d2d5258ec8e231912266888b352a2b53919a48bf4b0848becb5aac46264943ee9292c9c8ea6c56868bf4ad2fa4aafa68b93f4ad1722fadc2d53615a855c8752b55e214ad2dc42c65234d0ad2dd222157371448b12443e8ca48992244b9428f71128a669225cbf44462657889a152548830a1572ad2260c93ec459a44cb4c952210a6b1f572b74b8610612a87b23e8aaf2262c464a73114a84f99311a29f48b9a216f45414be16f45556262ab1392a4444d6e4cb35f30d23a5685bcac5aa7c23c7d92c4c4c9114356a2c51192c75361f63466e344811fc99d14bf0d13a86c943e95a8692b15a29c364b1d0faaa87d92c4d224950524ab892b0d21aa9c9c345257ec4c31c8f24a713a9530e3251f6929330d48886aa71156d1422c88ad63224f495751192a1b1d5789f2b5454752524a2527149df668bf4889f64a87f25a7d1e64a1842234b29c94fb344ea3ecd11e4a2c650b0d0fa2450a122852a72738c157307)
(k 9 16 0x57e474511983a4a7e90213e6388a46b921a8390d2e5fa18d2332622cd1fa5364a51c3466a64bf45ca4b1112257972ada18ad2be470907b889fa3f4aa90286c4522434fd648195528f4355b13109334b953c8ebfe3216eb909b9f489a6bfe1b030ce204f67c87b19c811097db1e46103090c63d831d1c9f84a074d0fb2b82e6425898e8e1725321e3a98d029704b89be51e246f9247190f67cc363640d130476324761b3f9988f3e62617223eaa23e3b0d46606570cd3a84ba14a64951909542c34ce1d47da26ada3281a2492be51e63152428b892b0d4666643606435f291a7c335a24a8cd4763227cc725263ccc63c8e4a2552524a4acce1a1d4a29615561b3f899ee2249492a1a68cd494a1b110d186bfc2e43a8f70d8890d7fccc7fa4a25451e12a2c94b97dc8c1d4a60c53ac44ff4787ca230d3dc4dfa4cc7ec4c66a3a1d51d31a268104a98e5a1729fa2866866c34f6514c74712db8a4e2e42e6e367a2a7e664b4aac94aec762711040d165624b7724acd24b1d6392549ccd0929c49957d1442ae4629724464b1d318a4c7424ac58eb1cb94fc8e0e1730d19a5cc644b9f325109928476d3250a65f0eab986925444b91722e6233f8c84961acd0ea4587529ae60f3320e425450d6b9929252e633230849f291928448dacd3fc92c249285f88c76322e48ea4ea6c961b030914668a5ca1a186561c4554c530a447545c4d6e9b))))
(br 100
(k 9 15 0x1671341c474af839092be330523a4d50524eaf7d82a4b33a859917458ba448e8f9a29f43e87d3ad5626117519161ec7518e9913245d1e639f5671313918e59d1459cd55efb56bf42231d2bcff519114244451e56abd661527cc447c88ba4552fd25a9c82b47d3a9328f888990fa1d5228f7eace262bc4792257ace0e093a45469d7db14599820973e4c14ea4c4c55a8b08b2a96eb3a287b2cc59b052a0eaad2dc6087ca749545a8dfe146653fc519171311609945cbe22e26b7305264153513e37c9c989830351a742653f02fa27398b9134ccc507519174449916f2707b7ea225149a87ba5dc5331359b14127889ecc15989db048b2731713993bed46954890730412e83a65264e4c741cf951a7410730b1c7ca2d462628b498651ec1947ba2a6441a6e1ee267559ab4116489ed661dc44922b314230a2d46c557c342b4b73fc4c55a5bc3407b98c4e1a15ac70953dc36227ebed162dca11114a9f2ad3ec2756e56c64224a14c8254f7113e49b87b0cb438992b31568991328306545c4d6f0d49831d5b1118efd2227ebec7ea0a255317dc1c88a362549363c643a83ea44a1254f622c8ba456e12665106898972268b889d43a8459d6229556c3566cd)
(br 91
(br 134
(br 92
(k 6 10 0x8b23a27d624a59a22d5b25056a2cd14990611668ca42fc5e320b1459a34daaa1492946549a24fc9b3691219a9b22c49947253460e752426886b4b87d1466f0de8b3460e1bd8305)
(k 9 17 0xb159ab43aa721ec8b8e95a0f6ad59d2c444759f9f20ea56ca567550b5344a3296aaa2e263444a6627c9313e622554813469ab54184b9295553a42a26930be89a8c568f91f3115356a833ebfc4c9a2518a589993a748eb15661278b92953d0525a828ca56a6493c5cbe930ce3d916274a92fa8c2fa2e4169e2651793ace92065286968195a93266a58989e4a155505a7acc82a8c206652853a568535195518a7511da5c5c96a64a798b0559c9e4a55441552415a28d24a8b91653d195544cc9d66ad2228ea0a14b414ca348ce52e3ab34cb150645c813448b0f94762e94862a0c8b4cacc4e95a5184cab4c559cb4598a945d562691059b1459a0a854c8a3a72c50c18893246a0a856893927296cc4998c54c883a7d6b271462656618b4d29ab581c769220ac120a42b4441516205324ac913fd3168b14589820754bc44222973a9034ccc516444b13053e0ea7cd352729b3168ad5062e61e6234b4e413f112c6762ab11206b13a9321225325648b050382c9c194a13a9035a84453199a06599d459e0659a658a18a912c4a140c36902c182c764a4743aacc18a8d9c9118ea2c22cea62a572d08b2cd3a3e56b5589a6c689322644cb45264443e9a29159850ca681a6c48a629323a5549b1694895b4f948a1969a7a4448b460ab392888902689d44ca441b46545ab42450222cea4ca6c474f90cb29488d12228b3a91196929aaace260a296c44548929a269175222a5022056b2908b569520f64bc456a2a5a27516a26ca96889cccc59c94d148c14315027f84b912810f92298ad19684fd034091691206d182a6506cd))
(k 9 13 0x3149a8997cb341f6526694d29acd5cc148493618a8324dfe5cbf493893c158a0da8db1449c858dbf5365c859c144c8814d967291054dae59b2518a3e451b443a93294acdfa49459b460a28ca9105a4893d264ab38e8c50949332559bf4494c54f92559c145aa4a27d8a49427e4ab531662f94d84e94648516549a3055c85a98af91f2828a968a4ab366c1c22d721727fa7c7fa2cb38e88b9a281d3425a8334bfc819a2346529b5a8d14750920668bfd8a0b93469a8d05ca6c8b819524a49493aa79d56627c5ca6da311668c515b59a069d16659e069b09111a9b478b328c95c9459a0692a6c92a453b091a21674da9ed18d8b3244714eb34424914f9a24588b10ad14d8a32064da9e8b2a53a22ca9136d166ae60b1912922df2265452229d2228cca51d5981f329928a98e9f47c9a29b5a8b3344f91113e5161f51715a52d1196a3a9959d14ff6292909b68845a74d14a56711252274993168af96683e93ab3344629161221f339474fab3a28a912641b448b7fa64314259f5662cd3a5cc5dfb13))
(br 88
(br 126
(k 8 12 0x8f31d0915ea7ae4434a948c4c50972869a2284b926a285f3250b992c34d14e88691789cd486a2e7cc955a18e7d2b4b91730d1fe5c8ff4fb450a274c744c4cbfc9493949e9a8ba1e41abc4ac95ca50583ae52a9318e6891124c3aa2e8f23a49b1e261f689a54ad15a4a87b89c3522b3262869a22852512b92aa424c6f92be4928fb1526f3fceb0d0c63ab453a0f629b4728eaa8fb554f71124c344c8989d5a21d49986bfc378299bcea31a0a9d2e52a9b)
(k 9 16 0x12659c650708b2cd3a4798e11e8b13a4a517296f947accc789881a2c9326a4a49984acc89be52222c5364241d2a935cc948c9a241c7c8ff44cf711047a7df624e2725081a26c141d271d3e88c86592899107254a9a29357826663070a98c9a311054c46331d13a3449f47903346221943ea3c9d7cc9536b503a89d98d2a4295ab907b4889156c4c214ad5c85cd0d117fc0d16194f90919290720c9132a64c10fa5ca1444444e2292a3c85304fa20e60964469070c6f94787d60a0d5eb51f2608f9305fe07d47be47d933070b531a2e46656c1579075ca54459f26089722cf9305fe214650cb254892525d075cab52624c4b30511222952b4328851952744d5a2aa7b44d2a915986311631966750c6378eb2524ac1127928914c5f63ec7dce45492e3ed23558888d11a8cca4a2a4a7d8fa636087f92695911a393e2d07ba38c17fa3441995329509598a3a20c95a68939295549468c4c95888f9093a6c1c89c448e8633a94540d3f254781947b92a373124e8da22f92564185320d3e8ec1d3213c6329a8c9f72b4748e92a9f60ad5370d04d92a7b15ef98683298e0b54d8fa48c9d1d86884bed3a990fa4a84ea6d2e425f224449c750959a3e4a2742751d4d89557c64599262555e03799c489ed1b93a55370d608953e4195270d049a764a1bc2d53e48a4e1a9b03e68a8698d360c63d9f460c350612a1ecfb0d3449149abc25c81318de2752622c45a74e21a248a4d0ab921a9185aa7cc724a5ac352659c760f05))
(k 7 11 0xc54142449d939fefd04abf537253344a9a292a0a2624abf49284a8fb2598ad4246fd98b15362d4c51a2b366c1c22e929a29d255462556611ac52548da4a88ad42358241c68c95113056b274d825532688c15ad0c3056a93062cdd320fb115aa8dfe2d49b92a41a6456a4c5a8917e8b556acd9b0d))))))
(br 125
(br 106
(br 139
(k 8 13 0xc54349cbf462a1a8088948dfa22280ab4809faa13da448994d1234c622714f888a7c36c04c648d4f273137eae4404c95093556848a8444d4e48d4301222ad3d87ecac4c4fd89c04434fd50b24c6cd03dce61a247397e95a48c44501628a2a15397e9ec4145253b01918c9608569515058a80af41645b62a54813d8c50c12a98b0d0c54a8a6ac67ba4bf43153b014fc9d221825ec9cfd22286a0263105a689cd8d277ea7d72a3)
(br 145
(k 9 14 0x56b34aa99b03147a287126eaa244ad15ac58999abd09524c9b8190311a4da4e9f088ac3454f9450e29fa195593af5722845eae59b0517a26a27d8e4d44c9632b4acc536122bd898992f49518ea166882d14a6a0a951269593ebd5cbf428d7a8184d546bd898bd40c10a93cd57b1313e132fd27d8f314d90324abd5c93144c9b18e5e9ec534712757a9366c0444c735690312280af5360e6c71225684dd36030312524e81b14b94895a13b41234536065180af5461ccb10e6ad0ad4a505324e642a8c1cccd19b013254e202649cd46334aea6a7356b1c6292531522122c5568fd18b2514628ce64dcd602bd3d8611367ea1456a6aa89fa7326a4cb34959924944a97241ce3555684ea8e030324a276565689d80af5261fb011c49510349d46c5031656a48fd316bb45458fd2bac549d46146c5819f44585ebf546b90c5468c54a8c518a80af69212a1824ac14e34312a60b145c9824152afd9590149ca4a8ac5818ad25448a022c471319015e881c04c528a766a7328a234fd10a46d75824a8850fd959ce3e092b06bb2b829252e50117292d143990a955e8bd24a33dfd0781a6d3f09)
(k 9 13 0x5ca130522614da492b27192928c113664ac52b091831329a8398225c7e8ff0745ae652334a69932782c3444cb98684dc352509b83ae6124fd078286693689cfc4dc1e22bd036ab6065e92b17a81c960a13592cfc5cc1c555722b50192c0e220958499a489fc13d034887395a029b0afcc4c115b073f88f4c447b043a8b948c1d365b0b92464f4d14e1828d8999a304cd2464ec986cec19251a361a202553148691a38a4e0a20e41d4229c83a552212b4760c349ca0240cc1ac81cd830da3c140b6934d41d48550a4a4ad1e1a4cc9acee23314d8305268d1260e7310f2c1a3a6c39839c1d261162848d399362864f0da3bf48f883840c35829b9d91f20483a4c1829b86d1e4f052a6818234e753988819c4496069b9dc457224e10a7b99a6c1367b998839829ba19cc0fab912a305728d1259a9c41c57292a6e5282a4c25cc126260cace613146c34b917292c164ea3111628739a8b914c73a189a98b25819251723e98ca690d838952e6868d2862466a818914e893a0725829c5261723e8ab2729286a6280a344b43ec9622c55185b58c5ea6a28f0786ccc4364f431120db25445824460f034dcee129f)))
(br 100
(k 8 13 0x424848931ed5f1107b247092268babe22c514e808989828d8983153ea315a5188d60c4c3054615460a352662abe2f0d2260a756b1c3daf49ac9c4a4e69a929599015e87b11a7363c244d49d5e98f1391862a7c62acc8697a4366a931266285e96693a2abc18d160bd91d153549c4e2efd0b33d8b14984ec6451c34a91195e9c42729d51b153e25423295609fa62a7c27463bf63262c8e1204891319315015e9ec3f4a99c57a9357c14889021fb358d87ea234526b1b599113f4405faaf21288a02ad1114aacd8e3f48f46c11aa17e98cb38b9454344351259bf42b480c6cb30a29c632bd7ec8c7ec1498899214ad40c952f64610a9aab43c90a434fe9559c4526cd)
(br 94
(br 139
(k 8 14 0x12538962fd24a80ab4389fa10d404932da7e361ccf6b324a868a0c6e02203237ea8c153258889298b115692508b153253d886a34a29452c33f9a98b19a38464f646cd6031114623c4453559c34f651526fd48c4c0a986c94498b30e64ba4c344e723a2bf65622691122a2aa2fd4455a4461e28c46a4c929fa63a1a8d9ee02af08f4888f808a2c8d5a1fa88a47454f854c94fd0fd2f8fd4ba7d4646488927a6c3448e2305226414e325119938ad4ae8a1c54d448854bbf526b9054a3e02244505fb2b222505fb0f0b3479417ec0526075a09a22cd22fd1521c56687c44a0a7a2373d888a992895167257ec04f6cd)
(k 9 13 0x7eae50120e2e5fa910917e9014ca6c8092548883a450146a8c3459a31c66c6cfd19a26d8f250cd639c4928a2bf4e6b348a027b0d1848fd24f075c9073f45f1032cc894dc948c9fa0b70742ae441d1a41ea6714893b10d3dc9c49e471b80a4c4360e46e8e1ce461251c527070b392d1c255fa202a34ec8d2218ec514747a6c18f2534646fd8481532591a8c28ca29c646fd15293893a8cfa2a449c9ce3075ca7c5499a11a714889da27411728d808af2a6b95684aa265ca450121289a35462069108946c053615356d145690225a18aada2d4ce7130c556c245995331e02cd3d913494b92067117221ab910796d551aad13d3352a5cc3c3da4b0108540d722bc54e8a84838d4e26732aa58945a9ae55a44ca091ab9153428f6cd80c8c215663e89aacc4093b3f488d12b42c537258482b6a611a5897d0b231fa8c95a51a5c4d89b8cc1d7225c4ec8c4789b3dacd9b474982fc1c970be4b943464aebf4e7232469b09b2a64a82925a589b4acec586660e6c5266839669b9293d1434ab44b91434dc946393ac59d8b9095398fd5cb4439b141cd372591c253f11))
(k 6 10 0x3f44ab04499fa47ae45784dc8d727513643445d6684a54f64942764f0d2e5269112a21ac12d53623d72274950da1668f3e94323d3b250b31ece21f537110c78c9a24aa4a5c89d31cb991bf6129f))))
(br 89
(br 91
(br 102
(k 9 13 0xfd465254fb4444d2227da30d10d46d0a46e4b0122644e3222e028485ec05098e8fd11347c6489c348d885a2c062ec90e656d014953a122733d9173451617b253453611713b2339a2c49e028e892c750191a6e060ad308fa910651d5521ec23cf68e9d55a195414743290d404a2694ea2c48935274c5434d13a89a9cd414757a9b8981d4bd869f454e3286a0217b5f54e268b0504e693a16031710a4f952d18dc442b50d3466a08ba26622b47daac4c2beaac4d168bc345eb44ca44c8bcac9b27c23e2ead11684828c4d01a08795062e9d62be43d916345191a34524a80a753624b1d2328689f4764a9b8184e84fa827d488e31912249438d853ac5117495230d1170121a2248110d449029b27d7a1ec4f871535254dda481929b18bd1d68a4b10286c9d2254b46564048ba4aa09f47c8914fb448ca1a2b717808a968c463705)
(br 77
(k 8 15 0x45c4ca3a028ec961a9d1459187d2744050b0daf89d4348131823b5f89925919a34546c929a30d3a91346d234cb148d90191891c96120d180a1491236184d12468b418991924b232b7132270d2031b8eaf42bf13868af86594a45010c691c764a10944da286d148e92e4c8891c53a5052d011d5f1c62673a2a1a8d91523255e88998c1f495c24c69d0894eaf4458479031d21b013ca658af911b62a32869193890d4c891237194342f8e32b6889d40c51e570d07c9a291b5c6e4a24426636bd2760207192c6480d1492c3486a4b030bd8cc8ca4a4a1836b86a031b8e862a8e275297e92992cac8c92992c8e1305)
(k 9 16 0x7ec5c46dfa6297b1d1525189d16221a7b2c51d3aab445ea6c515a8eaf5160c59087b0ea42a4e1b5f23a949325ed4e371117a4742c992bda291d2f44e83dd2e1a9492951d5f8dab64a1ec5ea2c4b93a05125a7499a5d145e9331b62be42832b0c92c48f27657192568dc041ccc9258c92c4b618ac98dc362e2328690d266031b888405328dc344348b9331b92ab428a86cad1b92af5f213e588963d88c9a2bda28466c3254045864a8b92d3a1627cc5c58dac9324a68a2e4b0fa7b86cac5153d808b1434f9505171193dc94fa435014c8932469f126f968c6e0a292929cc4e9194968a8b21a27ea5a7428b234cc88d2d3a7345c0c2f64a2a6bd808992332920227633177e84596325012cfb258cca48ca03458287d20d01142aaa0b2586cac5260a49d323e47349e4a45c5b5498ba4a731738b97392c9c41485a492792d3e1a1176297a5920a4ca16031b8e8288ca8b08ba5be41ee220ca8b0738b932f94ebf4928399ee2e0ca8b4c87d265170a4c5c99a5a528dc95f2ad22e45e1a2be8b95a52ea62966586a2c869331b88b140d27306939a2c0bead23dfa869ee2e1161ccfa0e74546cc27b888a084b0a28b1ee97257caf6269102b49d459cc2029d2b4e7030912b4f60f6bd315922b464b15f313b5889b249d2265153544c89c359244c4ca53257cab42750d8b89d43532c529248e4a192690f9489ee26bda58509cc5150d8ba52ad1324362ec5113a289ac4e1a48d29929255688ba745a53aa0a658af91a2569013466a22680c5d0a1f286c4d016289192af45e9a22758a0fa4ec645e91ed17e8588e24b2444ed852992c165709)))
(br 100
(k 8 14 0x3e55e4652b26a93c6e3aad20e464f90911f69645c462624443519a29f28ea6aaf8daf48dc147c88f1ec8b8890120b198db3449d7a475fa11b4ca671d628bd414c58487eccd0966a7c5e9fa23646cf71d628fd17a1f5fb418983298e8b266931fa9922644d5a4148ea268b8c88126602bd0a945922c5579110a98cbf48d8638e719404f7331fa3f44ab1c31dfb0144cf68b668ad232bd12956b34126c78ca02fd1135ea6ec584c8c3f4cd8ca02414304ad8ca031d13e56b360646511122fd0997e90d3f527430c67e98a8f066d14857ea2e264344793550e1a3353ead03193e958690982b046299a4049115ead122850e22b48523e2680b35262023161b09202cd4fbf6563347ea4e66a4c66c063717)
(br 94
(br 139
(k 8 13 0x4047e95b1321a2bccd8091d2724353580c441fe1a47ab44e99afd89d2c5155e488474e2af1a280b351e0ff0d4048691f195689d24e47abc3451ecd7ecac92a4e3f6126680c59292d1f2708f12a737ec2443468a3dfacd95a7c4048ca4b45579018484fc6501668af21a80ab4a290d9392918b0d21b455799b2507347527488911127349d5e27c912559afd9591943486a33390919398a3161b2507322d2215aaf3348095a4a90a913f8ad1f439a4448895a9b34e208fa2a1a9162c442b49548857a651e07f28a452d86bf6267b0e6628738089f0953d9270d282829692c741414f649c064e414fd0917cc9440891928ad4949549c3424e4f01579053f47ec9427c957ec34254f612b417ec059b1b)
(k 9 13 0x9b86a332541c2459a404592464e20248c9d3283c14569271229b9291919a48a3219b19389ec8ea4a1ee4e23c389ee6a3349f9f6334b0955168223b5daaa3221b7724af9a5a6e2313038b36324760213648cd51d232cd8984dc7480c9c68b360a123131a2af3344459a30a6c86a0292c9df31b09296a68c6e1a46c126d18dd1e0a0998da4622073629372509b92be61246c839fa54e37050869a29b8dc459a26c62a323147139a4e1cd372554d030e62d5259385ac345ac05371b8ea7c44dfa44e4a82845a1268c4c459a319068d7df3258892523a9399b071222bc44d8a91336a711408d119a346132519b190ad2464a464d149623139492524a26e031d0b58ca032710134536cd8d82b6231315e1fd37071278388ca2c2be327b0fe9b88a0424f014662246501345fa23a710e29126e0e9d1f24064e1fb254063a4647ec059b1b4983460b19068c6d230123246c42a6e4a2653b1d08c9a280bf5110613458a4dc94e70909b83839a6e22495010e6d17eb353f23))
(k 8 11 0x1325524a38c153b2725625646fd10521b2710539b147ec5e562b4344a5c953a4abf49590539b16470921a629274740eb2795c344951b479f56a9b0d14249b8384abf62e8184064e1ed36b50b54d87362b4412b0d7e88f2758b178d826d6b0712afd18aad91b3449cfa4d93e1f4911832b46e2e27c89c5d2a12589c5c09b95d15a21f49126e4b23089c964644e2e957e91722e91c2426526091a58733dc962f1356848c86c5d2a7b1a286a469b21a8c919495371d09f929198b84a84e8ce42cac639edfb1991c260ab1))))
(br 129
(br 77
(br 127
(k 8 12 0x88c6427e2214d5bcac60a7df2c50989555e899af58b118984456ab705b91f3549e22bd8cc7428218b2146d356e13e8e8a6cada2b71624fa3ac18f891a3625e22bd0c1a182f4c777183679585a9a24b13e8e98eb657d5713a55463ae96a535a35b91ade330511d23a972c62211d5ac442765288a3a50e33311315a8b5418c5a49190c6895382f6aa691069caaa8d68d356e272aa9a495a728d18a1e56a9f20a4c9134acc71d20a5a882ce52ab160c348ea427c92347612474c1050a2c7d2d6aaf98989598c4a897409234d2124dc5ad553e1f448a6672213350fa4c96b4d9585cccd2b11331a9b4b8eb061ad5)
(br 91
(k 9 17 0xaac9484a26aac34106899f4b586a022f54120e4f422ae61b4b31c748e9012024fc940fb250fb19a29728dc757a4959a183551730717a20ebdaac948ea3693c05aa234d52364b1011a49fa29458e9aa63628cd2ab2723617b25a5a671d12e345831386c448d8172d148a5c68a12c14763e19a4d613431413468a4cd25345735b0cda09831b8c8cd0d1aaa73274761b0518a236c58e86ac244f6aacd2531d8f86ad551d8988db144f86d13e7d31b549d13e48af45a98a4457b1d928c52748fa4ed546e02f922606d60d564a20ea6c7449509489420fb2960d561a535252d4ab96a60c4c8495f4596b0708941c8e25d1e50d06021aa4963b0d23b1316d4f5312cf258ec1c44c226895ec95318e93180d044764a4584fc948ec04d123a4fc356a47509494d16288b30422517011825ac3413a8b2d63a2050d92c1daa15b8ec4c8eab622c9d2d5ab250613564a2ef138ea5c3143e8e2d54363a11238c749f2529192c1d7b55889552432b23a4965659d1da696d24446ae490acf1d60c360b3b23a1728089d2e6331d5e88ca631d4059a464409a3254851b17a18cbd8e8a6c76029d62846e0213b1d92af4989a280b34928bd8d85ec748ea4b014eb15f219b552525ccac496128e9731f236345221a31b2ab45ad8d1274bd5c8a6b449f668a2cae1224ab98ec660a24b090b93145ec963a7c8bd1c44f8bd489f492a3ab9316130719a8493d19a8ed6cc63a89d164a108b8eb167613f4e91b090b2cd47cc5a693b0df1d16a5923a84c7c244818e88523612c55ec05ab23)
(k 9 13 0x12ac11010b547c76222aa1c6bf1d83af48ea0a122991a292a028f5ebe488955474256ab11609f216a89172958aaabf138e8a148b061a43492be5110b9848afc94b988c760e304a1112368bd335f2b580b5447a1a2ab252ab1d838c18282d64a2d6228f19b1b155929115a9116688ea04554b592c458b077c88926e1330540a6a88b0422cb588c0416250d661a495f24242dad4398b64898a818e9554a4aac942295538c7623076aa7c4748d982132c50fa4a98acd83a7df24451b0afcf525465558ec1c8e9257c925314d1237014c9093e4516325151b92a031d519bc18b0188a3618ac72e60e9f5e851c2409d1c5025ec94c58e9f20b12f4de1f51f4fc94b931613071722d6aa2654216b2716aa6a4acd142284c54591f27aa14c842964a11c56b1d0d68f98a47d7b094f8bd23e5a92550b344896a0bebd5194241ca362c7447cc55e89923e62af5470937c05ab23)))
(br 73
(br 106
(k 9 16 0x277111722dcfa15592cee12c1142568a1142aaab66a15a5a933357f856ca456af56ef90bd9285b9f43e87daaab6261165aab43e96a2a33b45c75724f5250a12b56f137c9294754b0ad2e6532b0d695c8c08b48d555a234bd2b51d5c95549e4b3b84c1c8ea4e15a44a442e546235122c4db3f127588509fc8d48848a23375cc1c4f9922e4c62445aae50946b067622c244c184a268ea36424cd2e51345891123073044446d48850a460e6096d4d09144e12c99dd54848959ce3a3042e63b079d864b06274b12b8e895c94b99394d30677055b8143775bcac16a89408ad2dd2290d349d91d2649bced0512a5a96f4d95b05ff0d044e831b4ad6e4948b1165aae4cd0919a8b5cac5c942246aa64c1e4e11e50d0422d222460e89d556f1d12766be6762664c9ac2c8d650c744e828e3b3b16f4d2f4b228c5697a7335c240d62c9425bcee7a49c45ade3a1ad7ab90d62373b50b364701)
(k 9 15 0x1559d91345ab45b88495589add5af913b8385912e65898b72265ba57197f89a850c956f4b555f2405072325bc4d923e44647cc4cfab75ac749293a0ea8b119555169d5c845a762644c4c9820be912aaafc4d6e26b3b226b756c759246446b045367613b2947422d3b13a58276529aa3a8ccc45ab0410268ad5062d54f4d95addff0d068c8e22444476324760286ab48ca0286add922b4099a5cc4d126aad5562655602b77cb348e83351f0123644d6f1d053ade1aff2022342e686b786853d1d45ae48ebfe322e49122e27114490147412146ab45ca26b786bfc4748ebfe322e6022dc92cec42ae411b432de96ff8691d27691064ade767d89c452e2128e9fe8d8849fe5cab4a346cd695c6446e3a2c8913348e91d92ae4d7019182ab25489274ed255cc444ee261c5134049dc952224a89d2ca2a4b3b5cc760e15589a031d12284891938899f48d93a915bc95f2bd0a199ab74882447d848bd5c9233e59a11b4d7fade562dc0b31d183093344767e60ae42761266973235b82d5673469ab728658b05ff2b1a217b235c8b748d9a48c48b05ff1b8c892a22a6ceca6bfc3fe9a23a93cac2e6573b9fadc5c81b56f2b7fb061b05))
(br 69
(br 127
(k 8 11 0x2f6ab1d0aaaf63a2dcad6aa25310c92aab7569555e85bab59a1428d2dc5089956cd5aaf91f288850d4d5bcae0ad107d5b9115699a06d56cd411f3588c757a27cb13249b913111379c88964a8ca18b99595b0634fd0ca0a3a1f4cd2469b2b4488d33427512234e2912e49ea562ae9f234b19c9f646b782c643262234489c456e16f2b6a8ad23a56a2450d1956b24d50ad2d5062971f06953cad12b7a691944428c46ab686252ad8cb2414e89ab66a14d41a26695a94d8cade630d)
(br 91
(k 9 15 0xda3892b92a74d50448fb251c53a257256ac244151123ef94e9aacd090ca61a4352541e2227e356568982ae43e68a0d2894e882c34da1234c55a86c4424a97233235ec7480a1ad510d47d2b4752e13b1947647055c898c65011b4648c98e91d8282ab234ec05aa8911d8088ed2c62a632388c1c475294c60e6894580be59a10d46501a6a0e14982cadf36b19a5e98a829016ac8c474c9998f94168647483c8e9625286b542e48a276930595dde127320a2241928948972d50b944c446697305868cd354355729710d2f6220bd48c44c98e8244b36743448d55aa898089117213a598ec04246aa809252e4ad948afacf012d291122b98ec24928d55c86ac059a43444b5459d0da28bd276aa505556aa445aa4a84b163b1183cec21ac98e823676a981cebf3b8e9f45eae44c61a192bda0854d3ac51930d348bd03893a5448a64d56af3b16a5687518cfa274b53261a62d7e3a8913a3351da992518a2aa62d7e8a18abcd7d3a5cc7677078890d141325462ab010c9145229fc453a8922207d246ab114ec1daa2746aab4aaa4a4957a1129d2aaad6aa4445c9ed7e3a122bd2971709d8e95b5f928afd5464a74ad6a9f4132c58e935568a29ab01a0935648adaab35f313)
(k 8 13 0x4743895a146910c539ab6122331d13b0166af4808c50e7018490166b548295a2331d08f89ab428d1b23d2266c057a2371d41456b35922228915a64be4425134899a18b1331c05ab171194e9010e6479c57a17cc962883b15aa1058c89162a750d083a22c54ea1a5f18a86891b1522d518a3244698abd5690d22e9ac04c56a9ce1224611d8cc8d0788af444491c050d46b55724350141d1110a888a956b248084cc1c80c458af9050c051ad5669052228298ac9354888cd64888b35f243448cd448b15ab0119a5c854c74234e6c518acd7c85550d84a34c56ac1e769f)))
(k 9 14 0xd71926b01035c647118ec59289d31d1b80c74465258ea0207362c96570920217a6b93835c0612d515a8e8913e60244c42647016a88ca4593170c52770d6480d72382c644ec0488c357a1259dc344e91a48d8b016a8c905f20e718ca4a80af48b91764b144058ad58e862b2491af41232380b540e6c57c925829255e855ce6c56acac5a9925e8d5808afa6ed586880a4b234144691d554faf93546aa1ac962cee12415111193e905494d72322e91a3a1561ad55ca7c5548dc762204b5ecadf23e5aa314c9414bd21a80b547c85eb44c513a7d82889141304967d6acae1223646da2869274750d4ec144153a47636869a2c514548cf939905474f92d84e97c5164af938af414d92ced09868bd808bd89b55224148383ec748687d95c152ebd182809114a5054ee1a20295a5d7ad55cadc24291b54c1828d57ca362aa64b14d51831b18a23ac55e8b73144ccd5aaf98982d47d82cac82b249ca364baf6324acc926e54656d527218daa1933716e314636acae9a9714d4ed933109127daa2359229a246aa5691a4ab249d9379a8954de9ad595b061aff))))
(br 137
(br 77
(br 127
(k 8 13 0x319331d6089d11d2353a5acc5170d2528890d26b11628459416290a997eb4418c8b3f53a2234b4756a18c1e49e9962be48e8265f3113061a3449501f6aa671ed2a59486cd5a23e4d143516757eac41633506344c76224e53518b1d43c9aa564451355465fa4d48e98a4ae32465a2fd91828e7288c342973d4de231d23a11ad19cbf5f2bd18e262991d43a8c110a474a3aecc532c7246bd7e85393208d9893250c8d172111d1433d4cb1c2d6aa23b5d484476bb3547cc591af60218c751469913b52d32c705bd2cc652c8098cb79da2c28840a9cb53186323b4b4cb061a16a8317a4ca444c9355156b0109928ab580d7418f554acfa4ad4e2dd1673155434c753916274c6284ea404915e86d31c8b1424f4cce5f2d5)
(br 91
(k 8 13 0xc509d9f891275824749da5d170d0b586846c358a3150d3a8cd21ac59c8c580b449f916092d56c25561b3f2828ba390d0754e8e33f48896cfd3543602484276ba6692f3f46d0d8eaf457e0e315019181a677310c6c1869014448084498a5f1c52212628cf74111651cec88d7e3b3f0a0c063a21496aaa9122e2307092c44ea445094888b27e5927f1f12245b1603235eb542234566a1a13c8099a8b6a8afa1ac52d48e9456291dafa748f824f414e99b01afb54c6123253348689d9290d2846334582b516a4e88b48942d59484d6d70d04f86ad486a36c528a5a88d9e48b62b35324342262238c744b86125d1a21ad15a8c5444714e9648688d225ab0121a1149d28a7d0fb41929251f48d24b55112494fb416aa457af9)
(k 9 15 0x10a8f1ec478f74727663c1c42848a668258a3a4744de3a62a644693f8ea8cde4a4f72323a275fa2642c8ea1fb2b398c54ea8c3f656496527b5e84c8b5255820c6c112a99a3c344cbf4a5a36073aac7622474915043a92355929252aafd9190d1a2fd0ea5055548c9443532b5a3af526f9086ca52a1425a9d4336562449e997c8aaa233f16af95e84cb041d4fd3ebe4265f2a1639014442ab119faf457662182a788b1c8882451250b1e6208f2dd2c98cdd830d13a132831330117a912787d29ce650c869d4914059af99d8a13143e8631d6aa62a1242462a660240428251cc532fd95a5484a4a609014c8948c6c12869953942c71454c92524a934e89d099929f4c50e6750fa6287550ce446c06ba1ec13cfa49cec4a87d50ca4609424e5014e98c9c95f5749e47ca1268913ea667a28457662997e8aaa541ed4e5acc457d4f0166be414eaa07114e4a91a18428fe5190948a543a9232522290922c503fcfcb25a9358f895a9d8b013d87c9fa504278e651966035523a4893580c7c488538090124546c537af646d5)))
(br 106
(k 9 14 0xb718e18d16ff0951928b31c5c235fe4d5265b846bfc1ce6a934a846a1aff63cec9d864a2d6e3f42352a3f4b745c343150d9db1dfe2826318a5b87321b3996cec324c6274c95ba2e2e89023a7d5eadc3162248cec31676476b61422f43e9fa9562d0523179f886a429c90a8b08d9d839a3486b14fd7f8854b62e95989ec26b01132fd7f89a91a648c94acecafadc9c8999588d26a819dbfe1a4ec9dbfd8e0913d9352575d84818c7b4acadfb418bb0412a5ec066a629092dc4a97ac51322652a3157afd959010c58ba0222e73216121422850b177ea542452a4455a4244aa452117948c458a2449a93f4e5fb1f122c580af4f61f47f2dcc54d50122efd15a3e85ece58a11a62ab612272aecd60245cbd1735d7e9845c8fa8545c8c090dae7a8d3143dbf64609ad5642242a140531a2a345151a4cb1495a36fd7f85098aaf1163d8c53a8c516e83aa9f411ac557c06ba1fb171314351a7ea6491932556762543aa2ea17e85697a7b0de284f71762abca087b8b9177e8bd5ba44499213d8993183da831762847cf72345dfa257172f56e7d9c8b717a5b84b18e2f2b0909f68231450a449ea427d919ee4e18d1b0c663cec629fa2f56e213353f64616f27a0cac318fd49e561224a9f48d2f4ad3f43e91a5e9fb413dc5ce6f9)
(k 9 14 0x23a4d552fd1830d21a46c474fab55488d2d4c5688b921a9d2d44ea1ac545c4492850bfc98d16822a6aa4352546c3ea2d3a23a7d5a83e8731f6566322d8af9116639524e62e3fcb716e8911a5ba6ac13e446952ad0f92462e57cf93043d9f2a97fa561a3e47cadc63c8c638c1869411d5f2ff1f23e542869233e4a921517177e9092dc1fb2b54811b113f4c6a77cbfc4a891549171762b248b845ea6918891709548c461a0fa0fab956d6f11212868b64e65a9589121a7d3dc5cff4b81293daa67d116b95bc460e0d13151b1118b010b99f98f1d2823e85b9cc7f98c289bd8b2b0c954e22465417e8c520262ce438a442a539889f51a245012328098ac93483ea14555727faa63a8b1fa54d1788911325022aa92c46527b9190d315012568da2e12ac918a92ab6127303fd178093757e230d468ad34525254569a24ace5fa4364e45cff11a7b62abc0a95ac94ea273210411c4962cc463a26e3fe7ac5088c76bb554955a7d0ea2aaa0bf52a13b232aa712a4b792a45f2bd)))
(k 9 15 0x732a422f0d4e846c352a5682652afd415a25a98b27080a4480abe228e84e55e93c6462862c5e4e2435559cfd49e3b019188e9bc8091d5c93b49d229317293a7e0e0c580a1a92ce4316734521a2a49b928a980c74a3868c06462450d4062e12b014944aa4a82b453f277caf413ec58689f095378954fc5e4e2b4839f2bd1165e98f23053a3512235823f48d414c57c85ec9e031757b24475311053264e8e85931e76c124ef9125939729f139579724c4f912b37d344fb264f178686f1cc852725c9fc57b148ea468bbf49b1f291925264b94f85b098a44de9d3262f2780b548697a13af92f50117b0dc08bd09f3983062eafdce0b0d9c862a7cbd4290d14280bf4bd548d513a6ac3424b054353a6a90d45d8a9f13541465215faa91257c90d48d073e4fabd1252f5f23051722f410fa62a7c8fa865ebe60ad19390510560b548e9aa8b08d82b4488a3a83a46bd0d191a3a2f4282bd416d72b93be53610afd0435227321b274fc148091d27e0ebd0a6a062e9097a203054c4c186b5572b71fa27e0a12b053d93512b6abf66212ad527d8216b5526b417c862952fd0b54fc142a5fa18a48d4d4aa9e0ac92f63222c9f2a4b529290b1449cb724e5355295828a962b244a8c74d842a2c5a9829f5b8a6a558a24698c5e4ed51332d6aa62af45ba4e5496a16b278e89b3148d11f46d35556abe602ff)))))))
(br 125
(br 106
(br 132
(k 9 14 0x14a4dd74649cccd0e66f1064d92341c9b39a7c4d54a4d891a6eba14a672564d9127b3988d254a521e959ec4aa032366aac326623d94a1cc9b08741a06398819e5366d2953e1933120629ce640d367b08d30a95561073f083ae87166cc45287b29507398794da7c06d1ee4acd9f95f0e666a273598aae2247c7f0cd1cd16519bc39aba574a8d551a4c5010e75519b3f9aaac0f7351fc8d39a7c2be678f9353f9012ba2bf25819fcf640531071404f27b4fa6e4609137c4c89aac47a8c574fe2544c4e2928eeab879252249490eb0a4aa521e54c6fb7cc51e730f63299244cde0e70f2267f5583d9c536cd85ab42ad821829b918a2a44a50f6a71069f08097c6f27e46a31454955d52aacc227c60aac2ae1f0b1828089b182a8a8280aae3e29c4052b8faaede0da4a9254057b2b095235822b4e35d4fc8ce62b437a8c15a8391a7c6085548e3b9cc404f69b91aae06c5)
(k 9 15 0x153474f93551d570d156569fb0b054c1d3e15a9f2ae032304acec8d3053e1ec9c89e1455285a1c48ca29f56899a464f27caea1ac12a448c9e4d50b39ab557111361339d8e7355592318485a46ab26c92a8c85a1e539172ae4a7326a27c8f4a87b53881aacfe1fc8f8587f13e794dced5a26c39a9c9b87b539942067f56a1eab628ab28414e65286724b46588b144ae460ab87c2c5593f2350cc5fa2ac9ac8d1780a941473f2948f83fa6c8f9fab62218b01146fd918a9304ad1fa808c1225221b48937a9c7e94e62852c450156a2c568871bd8a19263224c18689aa46c58086f21ca57ea8e2e27e1bc8f988870fe47a9622ad0a92f912609fa62821e7f1156a8c1fd5a4e5317e856cfe1a9b859350a52733f9a8294c33f85ab4449369189d235824b53d112ad52b143149126e7e4453542d1226d830d018c7f489368927f23206142ad9ca966b010c54488f8733fc8d3621e64a8450a1ec5131b789aa86730152bf5571312342d16037c4e162267f48e0242c9d90e7f88a2d5a3f5012622b62282a027b0c7175389fa3f11080ab4ff2311156c2d361369541487bf4444c9af93322f139fc3407b91a55fa0fe3dc8d370111f98a024e487cc50152a8489889cfe1648e0209a7b44c4cc48c4e6a4ccf73f22644e164da941fd372388ab556cd))
(br 100
(k 9 14 0x4654b110a2abc85a96224051184ab4569665581069f56ced5e146a72b4b309dab5122358259d142b4c146859c44889529c95ead9ac4e2e1668f038a8c60c4d5a51566af85c342ce46859231562262e272a2a6b1f91ab44d62e91acd0e15b2342c2ab39569d422680c8d5a59cd4216c148d4212939b0422c1ea8e724dca739c8d5a42d674557856c8c10f2356a0cb315a6105768b2310191cd55a738482ad4f11123898a2a272345d4f19166558a7283138b889c8e32a10b39493b426464d62245c39c8d4e42d1922e45cab4ee233d4d42be462c66b3989ab4227358b854cfc9ac26470152bf428a7b2cc272fd52a855e444919664a8b37ec64859197ea86130502c62e858af91bf5164144d62644d4a20e46fd5580af32d16324ac442bea54163280bf51708c9ee22265faab5383da0c4fe6a4fc9acc4f63f47f52aac7e9624d47ea955717106222809fc4183f53abcf64648fbf429545888b29b5357e9fd57231133787b5790f1fc91bf491c45570b5688cbf4569164883dc64a94ac448389506548887528874ac649eaa622284809127b27a8c8a08f73f80a1dfb230634795a2544aab49a9052555231a3e22202a523c2154341232b17ec5c578954160e21a9125622224a17ec2d66cd)
(br 94
(k 9 14 0x9143c4d8f617d46c50f652ab423536518a9962652363e2b55e2a70120ec5145a9ab45c98a314ad468ad58a8cde3342461257b144961228aa757ab4f72324628c51b145684aa8d8aa526e7640d530fd39c8c48c7340d3651ced7211aad1237eae439a06c584a7c27d362770f5287b0f701668489373f24b09089bf6a6a55688948c44c2491abc28e822b5013da958aab0cd2bd010a348a12c520e7e8b151ae43d91a9b918282fd4054ac5559091118383dc4491bf612c50889fa5f5187ea32a35289da8e0eb94fc14314514e6ad578a1844501a9a95fa7348d724059a18a9a837c8dfb010dead898af404809224055e2449f4054ac50539ec46b055e202c53f54aad0de494fd2f8629bc62a769f52ae5460fd80b341eca357880a8d4ac51fa1be26ad55c5c8793e41c4468a7b22212311a2a8d5e44491898a312330bf443c9f39c461227c8523c27e0e43d0a47a6c444ea489072953ea35c89f027d46494f711308c118291a6f1139abc7e85ca7c5ca3c1ed46304e6af88cec2951f1324a2464454aaecb4a6a5611e65aec942c6333539c255b0b)
(k 9 13 0x296a1d7447cecb911f1316621eba2b250d33a6c843f957350fe4f91f5d39c241355596725568d12e421d6625b3555ab622cd12a444ad41c42a8cb35c8b324459ab626284ad15aab22256acd9b0d2568784ae125799b252125799b35166a55090714628d3f2b5c92b13f2344c42a8cb36892528c519664acc439946b9146598952952521f3539c2448d5621e8759b34558de2651f1356bf47e8a134413ea368a9441c4e54aa38589f4e44fa8c51a0e837eae6761667b28c8c8b385946a509f81a7468c448cb046881ee564fe3228da323418b914795a47193453efd8489121733172509a3230a110a7eae4d191a0c4390a1fc48d3cf653d1eb3668859824e5faa10a3146fd306561473f12b4f9cb1420ca5608419eca308d41b058aaf07b4e982529252956613711166fd4a8a511ac12de14a739593efd5085993652a644fe8e1ed3f1115d919660c32b52bf43f89d4187120d1146b058b090f61ee3286a02106fd1faa55084ad32a524a20dfa1d48329e9fc06227b6289b10d1370142c446289f99d42fd59b355705))))
(br 89
(br 100
(k 9 14 0x8ca16a521257853a272342d4afd09929d4a4ac145392a29c959183aab4915ba16cd0875b8b72ac91a06879a88b916874288ba14ad2233512643a2e12b56cbd571922e46d2f2ad32a952854c760a22f130554ca2f1d02aa2e55cac3990f239ac2456a365051789a144ae3a1572b97855d045494ea0c749a87d21edf099191b15623e97131562ba3b2b8ba95fa45d192a44a884a56470711e3f88f5487b21cab27b174ac4429484a564614345c8c54a2f1b4387f55ab48e92b97885212a0a964623695d149ea56a58bbf454add9b010819956e4cd179aa163f4a92ac4ca2eb742e262664c9ed171173a87b515330b5781327395a06b722681aae120b1a59531742d094a9054448d91b3f5262b4912a4a725429d53053dcbc569faab23626aa10eab17e8ab56c5c3e8755687d5490526689a2c55c5d22b70935789124c958b9371fc5f44caf45c2d9b0d)
(br 85
(k 8 13 0x1224d91f52c744d9134ad4afd0ad3a92a26c8ca2e929165952b341371b4292f2a49b4c93d26d2d5b89b11645d4a4b56e495371d44d5a11b4da14a093326d4ab707f45ab59af913611f4da6495add4a2324dc44294718c9368d91722e56b766c1444e1621f13226425369d0994da1689ab5f2304b78287e8929fd5ab122629e89a2d6f111fa25f1b42d0f4296e42d5af90a12c4ee888712a492a9e915bc159b0d25e8788fa029b202a5080a053a2050152b34a788e93a66d063f13888a5102b73041de024053699182264e62660709080a2d4a102b74eb360a13666a173743c2b54a09997c753613656cbd9b011fa2655a1fa2b64b234d8ad2029921c809014ca4a9b099247254dc0e3a4748ea4aad15b038488da1426d3ab7116ad66c7c336822722629cbf4adab9354e53d5bc8c66d063e46c4e6a6b787c4df2c5)
(k 9 16 0xfb31494ad226c534501107629a220f1d33466c6e030508ea6d0b4c891a6c43c2d5a48c56a1f0b7ea847e8875699a2b424d9a89c341ec8724d9ad13c8ad24645e26fd5091d10e49b34334e61fe2619a7eb443aa3a56c350ea18583ec642154aa108749c350924695a361a31b29f2b7e91d3450785ae49591742c938da222170f20c49a361ec937ecada248c50c2e0ecd82ac4899622c5722264f172854e92342cf90ea92c2492c744dc4d5a25f252e501528a547446e3a8487ea1c48d369989be58a24a809a29b46c41ce21a29b80907345018da26f91a30b6688491b48ab42455a4cb1426b1b5891b87b344244cc4d5a44c89a658a2a43e9a29166be50611d2e60e89bf42e6970d23a89885a4480a3a87a6d3a44c54e3685a1c0ca794ca6d5a41d13096ab636494994dc054af95084514a4ea2c418b12848395a0242cb18e72b839f4d10b183a1a68868cbc6896d0f20e574f09194a58c94833e88304f4dc95424ad0b48d722849b0ea3cae61a0be4d8a152c8e022942fa02990fa2029b4c93c9589126646731324ac409829b92c0c4ad328362c7440e4a959230a5264e72b12f4ae4b0320d8b09025a229d2929192892a229112525a22b1868a0a743884b29440a6e4a9162838a4a916888b24a88a6d1b2465061e26c8792d3a52cae024aca78754794f49a74404ea41d01408879143acbd0b68a6d723448ca56a791e48d1b4ada2a941b360ab7)))
(br 85
(br 98
(br 137
(k 9 14 0x16e8948caf2942dcc157c2c5288e95a9b918a530460d3c296615299b3f1124c8cd0c148c8eaf46a0c235233055e9b5bc44476362f4a4a624b62e204c153c741475d204a944898a0cc10ea1a506894c89b15d33a9d4b417e8693342a68246cc4a081851a34a0cad09b4cc767e8928237880d053223a4699cad53a940994d94f1da0b0622ff07e93a46cad5e424532dd3626c2b49b88a032311a10646abe56568a94dcc4da48d4110656c44ac9fa4266210f41bf6822a68bc7c37cfe22871fa48cb78489f94e229b44843d0643ca68708e94d064350946abca384690b11a085794cb791a6d82087226826122e7f2dea79bd0f07f4ca6c2b428673013fa9d4ad51365389e1366746cfe5790907f3355aa71f84455b09438474fd0aad3e22ad9da17575aca3378cd1094399b1f0fd44abcff1fe4956e9b0539e93619a39d5d5aa7918889aa8d15e7fbf4cd29e53c899a9fa2242996e3f4ce9b92ce45b9119a94f26dab01a086714e37dac26ca533b0426ed6a9adc5bad6d509929e3a1164ca266b1b07fa6d3248e1248d4e19c20cc2892473da0bf61ef9)
(br 143
(k 9 16 0x1fa92a66f913122e228289b24aa99fa9da0c537cabc88a0a7c8614d8f94ed4ea510629e0a09929ccc4ca029b10aa710599a82837cb3480a0a26c3499a7ca0d32106853354eff2024064a10139a6440532d51329b899808ae9ce4b1d52911404889fa8b1aaa2a3b25578256956a9f2730e260856c95f22bc3892a809cdab5d8488ea644ac244245355152a665f017f8889faf92dc829f3250c18e8c124a9ca8c8bbf5f20a725263176a86aa3aa120a88a356eaf15e24a7ebe44693ad507e985f287ae8d51e46a9377cbf4e70907cc25faff1fe3f488ab5f21f2995bb350615af912ad527639a9426439ab5f2cd20a1ce3a4747b7e83f984850ad239cc404fecd97bfd4e4149b92b1115a475823356f0111d8083a9012a5031d8291d3362223a80be48ec14c3251826a8d50e6c10fead9789f182294813e5faff3da9c475f23fccd2a2a4c760a24af98892d0f2969fb310f94295229a7b2debb1d80a647c8d53e4e6404405fa991f2ad24a80adc475f282b04234e6d5ae89913246add9b094dc8c29c8391846b060a20df241484932f91f2a75282b54e41be59a42482a644ca36830f98d95a1a4a560a9dfe1254265ef90995291d7c983051825b91d415014c8f9539050f698be64a2b4c12dcd584c8c609054c87cb054e84bfd3703)
(k 8 14 0x425472315e66c6c30484c8d5ed50226beaf33636474cd91be47c8ff3e50d4c90544482c64829fe415f30199899305198189182f6031b495f2852b42064a7cb0456880c8d036081832f80c0dab090d5609f285a063e50325e84a3b2380a666e9b1aa21442c05f2529017f880bfc878ad1068580be59a4146095aff0735291d2628e90b2f4d856be59b01918a54144bd3666be44054a334a52124663ac182852cbccd7cd3c60a32ff81a9c24a2dcc184a6e160f660abc4bd234d88ea0c8ec8d5e23b2340d4b016a8424f6426469b11d42646af081404f6cd099234814253610684a355ec1182183094d8c1538cd80a960a137491fa952367ea0c0f7237e8829cca560a9c29d830d0774c96e21247532770e666a9e5e1ac829ec7728c8296328e3a838dc05ff2b)))
(k 9 15 0x474d53e43f4a5246cd648b76a87f0a691e3b191928eaddff2b206a78e614d0e246d58491d246819fcfd11d819ad4a14ac92465bb54f96681de6b237fc7c444f926e87a46d59a935294bd3e4d53f884a2ec97e84463a6aa246abe48e9aa7c8892154a6b5bc4c495063e4ff998f98184cbfe261ab091f26aa64495f2265aaa12124ca4a889257c8794243ba65ab1f91a6c3f54a06d2152688b550515a215aaf92bf1d4d824d4b057f84bd3664cc44adfa4da9435485296bef96683fb54fd07f6a82b4e71f0fe7ecad4b1d097a9452bf5923f4736ac248f82caf42cb54304855e8f9568531eca4cbdab1f8e8ad2364f92b978a555432bf63ed598a6c8d982264c18288fb057a26b1f56bfc6a95a193633fe320bd3e6231f15f988a8c463ed54d91f14ac914a4c51f4a942d57eb36462f49117a25e32519a79fe3aa51f29b222648ad15597a6df2cd818f91355e9f28eb043348ea5aa50f97fa6d35b5c441371d335ff1b0a564bf411f318fe4d94b6b9a9237eb5626a7))
(br 129
(k 8 15 0x1aa889f2830b73549c9f48ea644fa9df22dd11356129b1315c85f24c8f93e9b335f22ab096a84f8ad29c9f7c86ad56129b62c1c7c99ad10ad28d8a19ad15884db3423c9b66b4446ab4445064751123536c55b8b912242536c55ec648688e8b78cb1458c35fe083a7cb74dab42122650791a7c4cadd36c57c84db150d137016aa8413e5bc7c2de3f092e41ecc195bfc8fa942f4a53d84c9828ca943063ed57f848daa3fd831f4f860a3d2f3fc8e890bfc0be8d20e9b1d9987ca5e2a279286471d92824647490c1afa5f3d84c7d6e9b628305372b11b41923294a395ac43349794d91a353619a7fa0c3348d2948f979238f94d29497883a6a35fe9b95adda30517a11960c754a668849aa4663b014355ac9)
(br 133
(k 9 16 0x11317a336661ab314ca4b2314a18491a656ea114a589235e992a318241546414bd4d90d3f484a6c7e9623f54aa1898669fa86a2c7e92924b0d58a8423c9f1bec6578af99895c94959f49c9be760de8f11e60c963a23c7311e8511d11d428912bcfd9c9f50d589bc5ba854624a4ce9691add370583ae484a564255a83845e26b720ebd8c9230ea4cc1c2be6e0ad43cdd2389b55424ac5b87cc954a27eb78ec1e0a354aea966689fc760e87adc2471d828c1869091094391d4260ab711684af6323fcf916e2dd5f0916e5ec66268d0999b92383856a26f95288b265aa41482c942360a1d6270923a8692343e4a48e26995ba8536c51fa8687fa26fd33542295094ac4ac954954a5cc1e0a10d3f4bf1318a3f489ab562a12562e48f1ac9114b2b83c15460f941542a51fa6284cc959a246cd828cd434314ff869237e860c2491b360b2b10d3f5ff134689abf4849fb050a3adc341f3316295a4b4ad52c9462a1a15a991d5fb1350add36d1)
(k 9 14 0x48d19414c909b808c983c74a504996f0720ea582ae446491c1602ff0ff8c85698af921a3fe02d5509920a786fafc1d6e20eb720ebd29632b91079d8c12dd078eb160b3908fc15a2989013163a17a52c157219248ca582c05fea91fa6a82f93998a4260b546a84597d7b1123a5694e41820e7a8398516f9628f968862bfc48d8abd8c8c52c47e95a62be42dcff4dc7f8df2362b55421524aaf4d51234388ec64a97fab5920a32658b2304e4c268b04bd8792618a56a3456a8462af646f90997c92691b54344838c84258a314f968a34a12aeb38c57c89cb15aaaf14144509628fd3147ebe5a21fad110ec5355431f91846dad2319a215fad1282508fd3c90e1e49a890a3e8e919946693148dfb414c97ac587adc26ad17e8a0a651d2367ebe58a1824cb1419cb71f28762bf54a2b4889f23e532c53550617a52bf452a9c3e8d5539234cb144d61e88a1a13591a6487a1dfad146868c343e5a2fd0f968860c7491be532c51f28e8b97ea9448d8ad550bfd3713))))))))))))


end OMA.W315FirstRed


theorem oma_aux_b03ff26165 : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1.H2 :=
  fun r h108 hp hmid  h3 h15 =>
    OMA.W315FirstRed.closed_to 123 (by decide) [] [] (by decide) OMA.W315FirstRed.r_bits123 OMA.W315FirstRed.b_bits123
      OMA.W315FirstRed.closed123 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by cases hq) h3 h15

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2]
  intros
  have aux2 := oma_aux_b03ff26165
  dsimp only [OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1.H2] at aux2
  apply aux2
  all_goals assumption
