import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, `109` red, and `86, 98, 92, 104, 116, 122` blue, has fourteen blue
cells `217 - 14d, ..., 217 - d` with `d < 16`. We add a blue cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied verbatim from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert and the generalized `closed_to` bridge lemma
is copied verbatim from the merged sibling proofs `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.{H1,H2,H3}`;
the branching certificate below for `H4` is new.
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

def rootR109 : Nat := 0x3000000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000004100104104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92, 104, 116, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 128
(br 80
(br 106
(br 102
(k 8 14 0x14adf14af71fa1fc255e65f9188b4647952936c709113f231ec897b9468c90f246fd3c463bec91ae225e2e8ebdd4ac309bc5d1a879e6558fd23a87b8ca71ee8b94eef0fa329173ccf746936379565f918a68398b88d7ea9c519434c519a5bbc9b3dcf314e3ccef8ba1e4f5ef233d843bbc788811edde538ee431969b1bc4750243b8c91a2ef34b88d19210e6578a9cdf0e61e4731ee3218c7f11673192f332830a3ceeef06121ce63b8fe3c9e6e308b779c68152abc718551fd4e4fa363c478a7e1e45c85873272771ee2ef1216e3578a39fc1be3622f3346d468741c8ba9c6594683891944fa205f6799412062e53a5c308711f6323dabdde2943b8de3d95efd1197d93644c3cc3c55903177ecbc99c14a19de4d9377ebcdbeb3)
(br 97
(br 123
(k 7 12 0x5395e60a0f450ee919c644983350e390949b68a2be44c4c71748eba7d0a7468a748d0f5b9a6112a73ece39aa7490a1e16f2f4163641d051879da9cfb918c129c1551aa52dd2334e2f3d0b7ad89ac7df21f4aea9ce334cfb9893660c3429ea738e6a12ecb246e347d6e17da71d1927d94e3263a8d8e315e9945e46fd)
(k 8 15 0x8bafc9197e4dc9f45c6c8594514aff99a5c858a50e62057f2397937465feaf08f27d164393a02b4fcdc9ca1d5e8393114b3526a91bf5074652f0f13a99881a7a86b4c8b25c57b1cff9b8a2afc5b8a2afd4d69c8481adf1b83839c6c5f96eaf1395fa9b038f84e57f4d08fa1c975f94b352429ca624de1a7db4c659a61e53a5792e60adcc787be44b8af638468995793aa725dfe174fd08144a6240d2f1d2cd7e0fa14a98a3491bf55e4e840bf52e48a9c3eacc56c9d25e3a5992298afe2e2fc9717f311f4b1a94578fa98a32b387bc43051b41df27ea2e25f0f0fb174b844a7486a3e8d8a9c7d2b46d3af9262898b38ba0efd2357edf))
(br 87
(br 142
(k 7 12 0x7d48ce3262e72ccc108b91bdc29cbf73891cd5ee38c91b9c3254ef71ed2c3f871a75020fee738cf7298cb2fd1632c3bbbcfa7316f7782d0b2488f50d1f6661c7350e6ef7b84799445a967d908e316e64bbc91bdeba61040b24b7738e78b87722e1f6429990c9b3cdde38ccb3cdee971962dcca45c7fa967bb2c34ccabf3d9232fcf34b925116c752966f1)
(br 62
(k 8 16 0x6594a39d824bc851950452a324bcf4df087c8c976581a995de599fa3dd1725c48d4e7c96679b24c12de7a154469fac98c92326f1b465c60ea973e4c1464b34dcec39a4243ca54fcf33e487c8cf19e90fa09bf1314b305de658699dc65b98e7166e51f23fdde8d8c778d365643c27b0497addc6234aeb24c707fa8a86cb196b79e859b24cb2dcdf25ce539cc73dd3639c65c8d1b31cf344dfb3124250cee45d666596e22f4f779371928d1cf0b2dc485ce9bbbc2f8e64bb4e560e790c2d134153646d051cf13718fd11728df425e434d4154131e3345)
(br 70
(k 8 14 0x39473d34899ca7b0df3896d575214f4c2f9256574e55f93371b0419653e045fc4cbe43d230a6c910ebf1dcb737df20c2731327f1bc7737d82550bf7f89cafc8bb2e46272bf29cb77c9be2fc27a2d8291141416360b49ba66426f82ca66bf32c6f93f6588bcccd344d1f5f8b4f61324f06f16932730e61557edf0c647d1b4645a6160d1411945ce6cb3051648d4e47c736f8e305e299cc6584da29ec6530a942a84f0f66096e65986661cc77b04c926c43d0e9b91373afcf3459e217e1cd83213e418caa268e22892b1cebf308153248c27b249ca36a5a3ebf5386143c4c89960996ef29c318734e5ca4d47373afe2f31)
(k 8 14 0x182304aa989942a855409323fa94df242898f67c966184ae9326525426460a1c6f1fc7b3281d1391ed748bb943f984ea199883d1bf591be42ceaf9489311c64cb040f66226471ccdf24ed33599d4ab0d135918b33a91727b3937d4a19440a46550c92067a9c8f29aa94959d83527a8ca048c9d49546e8a144264e29510e2fd41459be5396d09ec14c9944b8954c9136f9d662fd0913f85fd052537c2ca9df20652e1bebf5982d16e751c4f69d))))
(br 127
(k 7 13 0x910f1448937cb1c2352610ec746e262240c74d3da1c97a6e668b13a4c41e8c2f9224f143917838f14293947d1d45d22d323e8b8f163889bed172251987a0e45c77a2e362244d5167b46c45d16ef999cc11731869174e88726e3a83a5c9989cd35f642d1729b1b26e7392f3323a99a2ee321a23e66fb5188d44d0d38c87a6471c5c77b4cfb474778ba1ce8ba2cd34688b25cd386a3b335f9bec1)
(br 142
(k 8 13 0x78bbc77899bbc9f4289fa1d2ec9021e36ef1fa4d4fd52bdd923dcfd1e227f417b94acb63aac3f533438871fc45a3c97156f771b044cc9b9f8732467f4be3627e83c66064853328c48b4c23e6703738ab29a4dd0e919568da8c1849121e662747d4da5dde2cc638891bdde32d23331de28d0f1734c1fcd34394aa7788f114f230b253aac559494ed231c8a74ec7ec5e829116f44a064fce3829712947b7892e839a6871e273a4682a6deeb720e22e9a3c60a1cc7f29cc7558ea1cc1fd56e7206e33c62e1123f92f17242037078188ccf666e727e8dbbc196e21fd12988855988b4bbc50e14137c0c205ce4384fb9e0e8b25d36bf)
(br 137
(k 8 14 0x1033ecc921e5389b6facc1fe7a7e82f8fefb13f1693f98a1c3f8f9869439e87f699369125e4bc739e8fb3fa9556c714a63897b8cfd0e638d23333782449e3fb8e2e3e4f11fa7cb4d4e1670f4cc43ce759b4caeb1c73a2f033f4fa39c414fa145051d5363facdbeb720e698632049ea658e2070710ac745832bf4459670d2349ea629aa747b305be2433546d0d29282830b061a304f93f66a908654854146e7a551be39d829fa3659a0e51d397c8954d5fb45136639be85933869717ea36878a3c3d3f9acc50e2dcf91f25253d3e56e859a67292f1569cbe4df9aa7473a1e37e728d9371dcfb29df243c8ba673572a34728e56089ac3df26fc3457e6a97956608df8ba0e91bf522bf)
(k 8 12 0x4cc51adcc737c92afc265251a67d908e37b9be2fdfb0704b96f23778b7272bf738fd12660c2dbe3ed337bc343dd8237c59a8cc73e8ef2fcb70eedf1f65bbdcf14ec7c0fef79e8611fa1cd3e85598e327a329fc459fa11b197da7d8221e6b1be731943997426c85909f45be360fab38791748d0f7b919819bf3d07d398e54b8fe5390f48dee819176fbf56e1845d1caab2ccc70c238cfe37c973eadc0f4c75596646d411230f37d6f3d0a75b90f609666fbf662a5)))))))
(br 102
(br 130
(k 8 13 0x3dcfb15e528f138ca52ad4e13ebb1d68cacd0b1b12346ce1539f623cff71a8c4b93347c7fa1c9745d5e38d4e1c7232958e1398ca9495a32b37bb2c234fb1f71f5799e2bd1b5992309b94e4ab37b889a3a67aa58ef325a4fa4a26f453fc1ed4e8b83d91ea746b8d760fe9fb8c8c95d7bc95175989caed0f3844651e3896650d2b3dbac9c861234e21bcf6f761c1c15df63849b11f44df68caa58e14acb1128c89ba350b90a1a92bec8fbcd5e46ca5619431ee3ef0ae10ae47cfe3ddc2890e614e370724a8fa0e7ba6cab26e8d8429ddee7dc6566df)
(br 82
(br 126
(k 7 11 0x5c545036dc5ee79cf431e468788f26f398b9136fa1215f1743d071671b1934592b84978958c90918f3d91a164ac71ce519879be2e33d5146fce62f4d1be0ee89cbd1718845e7b75156df2463de7a236e14ee4a09f518be64da424ef3dc0bdef1731c8b966df408a70c363a3c368ca7b4ad04a2a6e504da54477d05024dc2ca6ee33ce931d)
(k 8 15 0x650cac292adf0a63dd9745123c295f42d07a2d64298fb03d99692cb5796637c4bcb5025d8dae123e599363f8353fd170a72ee79b8d095d8a761c1c9692d57b7cf61cc9eabc4088930c6a592326123a619b51e204514f22a91a30d1d3688430870d14b2514f23565d34478b3658e12cdbe1e541196e1324bb12e54d8ea6bce5a30d750cb8c9e7858e9742362e87855bce46a0a362ec97bde3231d072728cc6cdf0c29cc868a46cb8902f72927192146cf3236e308902bb196ab8ea1478857d05ee3dcf33c4ab1e68f3f83ad0a1ddbeb331d36858df2433728a8ca824ac6c4b68a9b8fba9a048ea3cf17785910e32d4e3facca2a3679abc852ec3f99646cf64790a8131dc325))
(br 100
(k 8 13 0x46d0723a8d9c49192341d4e4bd8efd23277854a3c465565d97444bf6eb450b3839464b5e6778df46c978f7839e61163675cf43fc878394641cb3799be85cb4e21464f43dc8e0ee33ac46d76ef2123be36f3156dfa6a541bd8e4f9074b8aaa371d13e4bd15de1fa97a8afb558fd08184c1c84923515177ea0ef70f74f87b43c6d66852167e855b7d0f2ca206a2fd708a346c6395efb79a3a43dd62142166f071d71b145399e61c60e11d1729e3686aec9188a514f64fabddf25)
(k 8 14 0x1eeaf41cc308b779e671514579ee3c4a8bdd661548b91778aec9babddf2507ecdd7613e3fc1c3bbdd668512f77847aec71abdfa4fd07a2853b8c45bbd2333d0a464b8c8cab4dcdf21c55ce49fa623ae73450af968e337cf3a687b1c68ca47557ea54a299e85a0a342050d3899507b30f2b2d9c9761ed07196c737dfa12ecb04babe72df153071418ebf68a5951b2ca91a363ed1b3d0af234816fa0e518b2cbcfb11b9bc5c79afb239ece446546465be4dd231c71b9ed342050fa682fabd1afd4a88e91b77a3253a4667aed0a1dc49a3cf326ea329c47dd67bb0c7dab287a621168a2563621c7e9be819babc22a3237caf21ca32b8550dec30da9f398fd37e1a0777db7cef45cf72a7070cf519e6a293b4bdbf3740acc1155e3f54ec726ea08c76594e28edf29ccf59aae4ae1))))
(br 114
(br 112
(k 8 13 0x1522833d83c6c48d66206a767a2eb70fa25f1f21a46c5d1316efd53aec295fa9693a114fac708741d9e4b87e93b0713d0f69d4349b91c0c838fd2763686936276064bc3d6e23f0b27e2970d91a33170e64bc3d5e1cc8cc5c97a9b0f0fa7e92b4cc2b9ce1e4be2eb70de398a793c7324a854be1eab63b2c40a1a54d2f07f23c9792cb4ea54cb1cbd331338d822cbe47494292522d0d1392a8e625f0f45e4a8f1f654d2e4244593f0f63849cf62ecb092c6ce64b9259c89323f091263daa725a6c1cda45c5069a85266879458bb2c84a360f649a28aea2c8f45e73074684c4da42c3cb18b37d87189cbc83a1e8491632c714dd1b2312e2374149a46514f64dc7146c5dfabf)
(br 82
(k 8 12 0x9906d226fd5388b9394ca26fd57b1c18d174145354eff83905504469c74d11a44edb1b21273bf50a25e39d2d46d4e7f1378ba26fd42d32bb11a0fe8122eab5d90945c83a464f62e48e12bb71966b710a2330310a732128ba5c399570f5b8fd2324dc4c408fab763826add0b07310a347d29a3eb8c82c6499a6a91bf55ecb19e7b8ab8792d4ccfd6390b2347b23e2e8c93926a4be465361e85d3c8d94d879f33310f9e91a8cc5dc6242c710f368fa9b0ffa692157a352d25a4f95e4b9c70b22efd465f6c1)
(br 76
(k 7 13 0x21aff3ac4b47a3ecb32dcc13a8a322e115965d9c6af2dceb468ab2daaf2dcbb3ac75936899fe6d176759ff0dac8b42edfe1830d11a82a9dd61970d3f4599c69529a4bd4e5998e65981719b41b54e6594d29acb398f72ddc68d579546583ab1dfa45c398a89cd5ec73691a11a7325eaf5dc246587f28a51682cb414fd578732145399671c256e18e7fabd133ad82227071662cd5e27dfe75d05767d)
(br 124
(k 7 10 0xeb26b1317e2fc1e94565abca2b04eb2d17e176eb9295e2bc98b1d964d5131569b609b47d83aa3d7e24aeb2bd6e9d0af5b9762bc4391b2dd7e57cc4e2428898bfacd3c96a44485c7331ce5147757beceb60a345785bb1ce2428cb598a2abceb44d827d)
(k 8 17 0x46c39c1c8b88b7f90a3fc45ce675a3c852463613a3dc25fabf1599ca62cb0915792f758bf322852468bbf612b715e08787cc47191e3dc24a2eb57e22c5493139abd966793115671c24cf29d6e1ce5799e8f89187d3c39e2638e8a47d2d7fccc4384f579fb1760cd432d3a6096e20e46dd61d5974d117679fe57e0e43446afdd73912a1cc9cbfc5c57e1853739cf77dabc45bad1a3c936c10eb5d9075f95e31c33e2e87abd964cc99a156e14da288bd35fe758fb89a353d60d645a50410e756596e46dd660c342be8b2d15e408a7759b4226858d9075d913658a344ca6996184732b3397dabceb6081cd7eeb5ba34aa41c11a8cc6d0a38afc368ea10a8dafd2d46b052207157b2cc70eb42aecfb05)))))
(br 126
(br 82
(br 99
(k 8 12 0x3ccc327a92bec8b9191f74f61883c6cb8c3e6212b234be134d24621e9907f8992e8b90aa79789985b848b9176192b4be12928b712a5dc26465c50b25465c8e625c45bb8c8ba9dc238c9badcc321caf2ae274105393f71c8cfb8488f494a7a4afb1c22a3097184cb8d8642cae1e3842ba7aa7186fb8b92342460a2c2d93d9ba7ea745cc337cfb89cd452dee2ec409f479c249791e85b0dc63c45dbcc8f2bd4f1d)
(br 97
(k 7 11 0x25c3987357d14273412324654f8ba0e73a28b38dbdc2449753a1e264811d55ef11878da6a4651d7392346e0e4d45bc8c8ea332f27dee58d0b13d91a634d11e1834d4b93f3587b8c45d2da28e724566df)
(k 8 13 0x53a14298c25250f236592050a2a640c24439852eb70738ea26858810e66faae2e22e1e91a36af02ca14e611edf0b239ca6495be4c8da3e9ccf357852636ef0fe4791d9abdc4cabc4be1287b7d56c92e24b69215f3d36897c645150977c6c73c3c9da8b17a688b5247bb2e3a1094de2e2ae1eef25a426464c83faacaf87b8e6ac122e1ccaf73a0e28277226838af5162e733c5be26ea2c5c45e6ee70b78ebc440c1c1748189b7d4e2aca6a632f1378da4a95ced0f14da284ad1444aad37a0ae31713b87985286af4eca2d3e2f350ca368854084dc3b491569bcd4bb1d7794926f134751925e2134d91b9c8493b426822163b0728a9891b4ad2f117378e932ef0a7c269a9b91329b099ac3dc6bb)))
(br 112
(k 8 12 0x12d21a2bf2226e87a1abf37c54c1ccb5526e4de3619654a262e7b81cca9329bebf83d145b92e599be838648eaa9434ca11da4bdcdf112c712e6598e5bc5e8a45ca0a3a3db2ca72cc65865a0a1eb7018974ca4bc57c3cdf256b33ab0e6a9d21e48c4e9eea963840c1c9593591a2ecb38d2f5b8c726b0f29a4dd2f91a9d7642c4d69b2b2929ac4c516b7172131b12f9c90b8e9098d92f928353ece39acfc5b88d6991da993989c1c434ee7d92f04a353ed174de6a8d91b235fa14549561694bc5c718b38b8a763c8c535c70f0a90f69728e47076193746d0725c9b85d4790a63c94959534c61e4c66f3518e29c9a9b66254cf65991331e0e4bcbc1c8ab30d2f41d1b3883b98f392153225c86a1d073dc8c3690e37d269192e4344ba3d861a7453d869a7f4546c5d7e95)
(br 142
(k 7 13 0x651ce73495032a46196652e4a811359288730491378c131e1218e813e837a5c8f1ceaf3c43c6e2bf28d867517e48923618bf0dec31cc91a29712a8c32fc5595e185852c9025046597e83a6e5bd7483971a7a5ebbaa9941825118861b04af0c2591b6e275c8a34a2a823684d2e8610debf31cea1eeb731cbb40855a1c2a50ebf15626d025fe459285)
(k 8 14 0x2a48dc243d843e473d488b741e122ec3d96e43d867999663551139790b61832a24425bf0730e2f4504c586758682a9bcc710d7390d4e5c6c3266968bf91c252a26749428af0810e6bb2fe128502cce6bb848bb515315785f1ec6d4c4b32fcdf61a56829928a438bf2ee1237ca28bf98abc2ad8e185825dc2491884b8e1e6fb0d2a05f307025524412a9ba1b812a8a08f660c5e8aaf246282bf37e8a32d231314b7d9412dcc3878e715f570992bdc665c3e465153f15f0f89cc439c57b8d865150d43ca5c8d1327edf34d7e53444cc471c8cdf5d826deee30658b976ef255830946cd48989aa3460b0d13217021d513274853e90d1946fa322ca247b1cec32169fc4c4d62e898594ba3692a745fa168a236651d43d91786d145397e2fa9ab04e61edbe8392e9d0ab2fcda2a6a6accbb408bb0daab9aa1612c9))))
(br 130
(br 82
(k 8 14 0x850c2184738d8f7428ab6fa0e4bb244e636798af1e66fa9d56c72367f9d63ac29dc71b4288138c8c8fe1edfea77993522e7f39d0b4c8839fc8f93947d1a57e3670a9dbebb1fe718e329e8cc6c8d478551c683c2c9b4cb0c23aab4290b4652e384ff2331d63830cb44ca051d0a6b894d8c9b47d1959e8e11b4dfa6a355ecb12218465a64c34967a678bb1c68db0ce13ac5986171cb45d8c796a8a3e50a6fcf4cf2e88f245410b29727a85494408612e90a929363a1fc851cc9712e4fb1c215f2e33e8a702ea7dc6bb1c67f1763f8c26fa14af46adc0bd1a4850f46d0742df231de63dd5923291cf4496434d13b6f98e7fcb5f6c1)
(br 70
(br 96
(k 7 13 0x26c3dcc0bee7632ca344c5f9637da2673a2abcb69be73b0cbb0df5789aabd396597eff2465acc639936eb302868a6dbd1bac83abdc8bafc8c8e71ce428fbee8a3ecdf3ce2637c29aaf73becbf2edfe1d450deefb6184b0ea5dccc96a66df758b40acdf579fe3ac73a2d171178991b75b7d7e9111b579fe8b8732a264dd68b45d7f1d)
(k 8 13 0x10aeb1e6a3042a1dee3c4a18878da27391be185324351b9ca26f923a8990f9cc8c7d91f7fa1e33cff7894328b336f9c74d57b2c5b8ff39d0f1fe8fa1e8d9ee9a43cb714ea1bde462bce723651bddd62dc3291e4ebac1bd4e2ddc639bde0e2bdbec31f643dc67c8a88919f861c2c4ec8c73a6bad6e43c4789d9595310b458e8c390a5aeb8389109e1647f245d644df339043379233f95e459c6a90ff4dcde5363e8b9cc48d3f7187b2ac732469ba2dd6858d82d16f7dccc4ddf224e5ae109b73c4cadb0c4dd8653e660d73351e3646d33266a2cb626eb6fafc4756e0e38badc579ff1b3854e4dd175f8a68eb7fa9de639c9bbac51a3e272eb89a9dbe29c8c88b25aa78ea447394b71bfc478b74fb0cb193719495a7eff53bae0ebb))
(br 78
(k 8 15 0x20453b245368acb31c5ba366f838922df41d7e48d96153756489b1e2a09cebf32caf3e6722fcfb1cedf60c4c25d8e659453da0e39d82ff0de2047523d2510244e66df166899228da46b75f8f92a50b64bac2a59247cf715eff65854c6c92c1c37a4a83c2d7e1d75142d8225c25b2cc13ac4967e8da2e4f666bf2bd6f1d27a28aa93d95946d07478e33fd0f2bcfb6587b216af518f707b37acc21e8a3e53638a16bf6f88f37d824e4388fa929447b9be4ba1e5d5151b0a2c11176f8533061e6390b75a364b28d6ec313d8d8ff29d96838af31dbe46c7cce4cb5b96631cf746ca332c9ca368fc1c46e7adf43d86e1)
(k 8 13 0x2a5fe5d06d9aa646095230632c311b3f913868da858a72fdd64d5391764ca6a22cdb3d10f929133acbf33e370d2ad64a68eb42dbe2fd823ac7dabc86cd499a3e9591b304df96c2d192691b28d073ad1918675b7c3050e42d197591928cdf30586552ed14428c38698911b16c346d3a8a0a26c72263e5418dafc439f2c11f22171b3acf7839464e5821f2bf6fb0cba911be3dd922bc38c4d8e38c85a045d1c6995d8e318ea30a9839c471a648db7d867d1523dd1b6f8e36389929d2537d925787331ce323c83c6c8ca3686b7d865054509975c9443e4a4fe668fb7c3e4e65498e54d3d839321bc870b2f96f8679750d42c6d7ee1))))
(br 134
(br 74
(k 8 12 0x2ec5db7c5797e71b05091766386fabcc3988e36087dabd9e4c54546c6f97eff10f71b0c29a463b88fc2c92c8d7eeb14e31dc67798747c91bad7f09a6a643ac77cb50f46c915d8ef1de15532af21f131c6ff60892a3c8d92598a649107375b7d7e24abf15eff26af739d0f0ee43b7c5fb4d86f90bb609be304bb37e2650cd32d2c122e97ab292bbc6f8ab2cce638d8335848bb1f28f1eea31c6c137d86c91463ed175799e63885bac3ac879fc7a990775150a3e6971b5f836b24c322e1edf621d2e2969bc6df221ef975afdbee1)
(k 8 13 0x919b49128c288c384adcdf1c61df0937ca2c116e55c895554d4688d966c326acb1352eafcea1e2cb21c8d90e1551b75afcc7428a30eeef39cf716e4ad663c41e56eeb5f9d64a2aabf60c74154df618215f956154df60a3a1871b29642e56df26aa69be96adc5f9be969f63eb068a4748731c6f8fab7428f717e9b1822dcdf5f8eaeb0eaaf1be5a6168f9eec392be49a821a68552e8fb15ee7246ef13157a1261b7e4a2fc26e6a849941957e235365530d82c90df64986599550f23d8daaf1d46facd9638cef43d0337d6e31d0ae1))
(br 96
(k 6 11 0xf922eaf17d8cb1ca882ecd46d8cbdc4b98e739713e88d25e83cb497c6d8631c47b9c47bdc874dc43a6aff1f66627f83232914ac83a9a99bfe124d47f286a6a5f194de2ee3)
(k 8 13 0x4d07f40c1c38d8e8f15e4bb2c7914e7788d11a30aecc98381eb1d1e3fc973ccef65821a13211145d6825903d4b8fe212618f455398f2815b8d412e5da2e7b839853c429cc9af2ef5ddd5e63dcc725d9632c0e76fa09f2910ab3b8f62ace60eeef419e263aec1e4c238cfa38d8653612975b974464c930d1e0f13dbcd7625c8cabd1b658659cc8ca5c4083ba05de7caec1e54ef15bc9465829b26363dc92a3646c22c908e3fb1d561de40cdcbc80d5e423190e63bd168198e718ff38cc2c6613072460fd4e798773244868a40a833777c6d76205371ef413c43c9022ac5da048b090a4d64ab31c8a909f26105d5585d15611205375d9eea70e67b9c6639f56e85))))))))
(br 89
(br 74
(br 102
(br 100
(k 7 13 0x10d719c3172161c6978cc3c43ca37c91b79a2e7db3c33d3e4381be5f3d424a746446e768bc951e13d33c6de63c491c3c4bc5c43c6ca76abbc96a362d6e346d4e38e2e0def31534dd1eeb5650f0ef969159f96387b8cd50cf45d3b77c6e4a23c2776147bbc146e192b8d1b84c1c9192d84839cbd1741c858d87d45d4579847a62758851ec8fb1cf43da7e3851f4543622f7)
(br 120
(k 5 8 0x9cc5dfb410ef8d91fa0a16505317ea32bd11b77a168f90f14e4ba24a2c662ed5)
(br 140
(k 7 10 0x7b1f68310eab07ba3d2e4bd5641af437e8a7d8fb1bf2d2c6f7161cac946f8797b92f45349635ec4441dde7b9be23cdf7d8389cc4bd7a8f4b9250f2df24a6fc4556e120e4262e0e72f15628317444f241bf5be3ed2f0d2879073b515ded5)
(k 8 13 0x5347ecf52b27a51e564e50f45c9ebf4e337bec22911349aa21e7bbf50b22eef40a5c46dde88a162228fb7c8f3dc1ce1e3f88bb84e35788955dbe6f7d82baf4386d27110ed537c4cdde839ee3dc6a8a34d912ef25688b7df61236abbd0b13b6abf61e814b8fd33c21e677e91ef71524d891529f238895a05c26ab7d563d1de6f89e9047995e879be6f7d8f341c4be0e187516fc4428d02bd246147895e94388952154b8713cc41902df55cb45590f0736f95e4f94efd3390f37cf646ca4833a1a9b969431f6ef8ab7cc3c1df23ec3ddf6838634ba2e3dcfb43d177ea042770f4b5be3f5f67510a698884948f7b9151ee8a92b8dcddbeab11e7e8fd445ee332fd2230d6fbed0770886bbc799114351f7db7caf46c958df8896392c3daa79))))
(br 94
(br 112
(k 6 9 0x1f66125c8915e1eda641c8ba0e671752e3f4338f7555f8f425dee46c839612adef5d9283cec6ef277078ac6483937479071cd1529cf73f9153acef3dd2ec9)
(br 132
(k 7 13 0xef4c4fd081779ee41cfd42dcf252ea8d8bda6a89a3ee76a8ab2a73541c205ced546c7b411fa0e7854e8ab2825046900a3ec22ad3d4ad0f0a373a6ea63bd2f1fae74961b2d092e265a4bc993cd07125778fe7ba3ea623d563be3624aef4d61ac92561ce5a3ce2a16997d364a0fa3bce6c92443abdc97a4a839a4fd12f9694d8a8bb43e4a81a99253cd563ce3629a92b9dab19)
(k 8 16 0x18dfa4eafc1c55e0aa3d7ea0ee7097879c64dca085fc6cd53f62e7dbc4f312d8da227e91945d1f46daa79bbc9992d8c8918a93387844d649aa45157eb9d5e0bb339468316ca71e27f14639d1eaf2ad4b3b1f64b87323cb29aaa08d2af1f619da6879921cc37b04a33552e55a6dde1fa47947371fa96c350f2ac57b55ce39c4f5aa798997eabc958f38fa1e9b78cc49f95e8d84dc3d1f17f17789331826aabc9741c6a9330f73c4c888e760878abce741c88afd322a6713bd4e87857b058626ad321e974bcab10ec90de87a6a5791f85b9c4e9322366942afe4aeb)))
(br 106
(k 8 13 0x1bec1192970fe20cc91925384773ced76a520a1ccc13e8997e820a053a39c239e40e4f2c10934e89b4cafc43a2e5fb4ca725e764f4aaafcc198abc7291747d4e3c4fd5f8a2b4dce1e43c9a6bb28273a2ebf5785fbf5054645fcd5bf130e645cfe538790aebf578565ca0c757718e598c3d1741d2e27425e1ef96fb0c728c1325ce879e68b8c126ae73685dd0c39d931943d0b3ec47a3e4fb4c60992305ce6990f2bcd337e326da68c151438d54918df5f9ce7922e37c735fd053a1ce4d4f2992869a90f71b261a1bebf1be839ce8b8f443d7639d7e6f879106bb8bd043988152c65fb09)
(br 126
(k 7 11 0xfb22637e62bf0e689b044894546e629da2e2fd17899743987386d5e899352a72d8486f262bf10e3ebc4ab54a6445c2a8111773a1e2042be2e87bc4832d88f0af29a3242d46839e42ec8a4c9be836787f2bcdf61a947ba461bea56791b1cc8d8f57ee1)
(br 134
(k 7 11 0x25cbf3027925a8289f3dd865d2123e50b26e5a2fceb21e5fa6cf21760a990f96f888b7eae3e5228285f8634b9c28f0717ca6a1ee0a70b7d8621e759758269a7499a1e8d9ee3bcf7609765190f0a392b9c60a5e4ba2e8dbbc8bbde1228cd325dc2c9)
(br 130
(k 8 15 0xeb1ef110999b8eb44d1e788af71aa43ad1e37ccf30d521f5326485fa3cdf11ec9709b45d8c11ca739bea59d82daa47f25cc11ca8dabc3dbdc3e636df618c10fa9929c0af3f47a6f2537cab4cc7ba0e2a5be929a653c6dd62a4e328c3d93251bdc53986325322a2f792c1c4791b52b7dc34d11b6487d0d2739833b578bf25d0737c60b9c8dbdd8637d2b4cc30d52609931b27e586565387d69c95d628261c6cf339c9ca1e9fa37072328d9e2df45e2623ccf27e8dc5c4cc8f64bdc698f7648eb5f9870711e52b7dc33d1be7b92e4dc4f9831f5793714adf39c6f8c952c1e7639c95c6c53b7d07176f330626182c34950737c529a69929dd72d13e37ceb244af5f8e7296399ce1a52e8f1ecf713d8da1e7b8f70717e3e68239cf63dd1770b7d869d)
(k 6 10 0x37c7f264fb1ce28dde8c9e6bb0df7d94178b3c0ce39a3d523c93e5387b23cfec90859d65a46d0754892b0d3a1c41757e61aa4a6875c94eac188837c2c61aa5320549d709192ed4ae5)))))))
(br 82
(br 62
(k 8 13 0xfd29c3b8fd57aecbd3dc7e91931b3c6f91d3f4f367aa426576112af548855b91e5e8730af77936bd0a37e9de429bebb1464adbe1850ab728b9c1cd3208667408bd2dccf42840b2d3a21ca71e2cf5d85b97a42a3c2eb54573f8e10cec32768f21d5283092b7e0a46c6f93ebb1f6515cacf3e4c3398632dc9b1fc4f95e6f9decb4e872aedc64652526c3994c5d2648528c6f8df47577217884cabc2ecfedf26cef39c1473b738852261e439f2b76a9e42e93241c8cabc4799ea91b47f20e7ba160a1525051733d0b1b10911b479c79942953078e89f4b4424a238cc2bd022f920e1d68f3c63aa9928672ecaf1ce8da1e3f9ee549cccc833a14b215c7f43cf754a3ca2a3af17e8611e44990f1b11b4f86747917424fe8510e3f53ebb0ee0c72130830cf5de7cabdaac9)
(br 38
(br 100
(k 7 14 0x1b477a6c2983db54cb36a1c2c83d18430a8c184e6cd4549b15e8497a7b9fc8b96139906a93487f2a44ad5ed536a3c908e18aa0a45e3a6188a9759a23a1fc7b4b20e70c54553c43d8674847f479e2cd928cd2eca36aa243091b6a87f22eef20e73a13159e8511de612b3254259a08eef26a54c94089213dcc222c5c8d8e74785971c263a850f74399e4f55e9695241461153154795699)
(k 8 12 0x33c57aa415f17799f66a9fc43cee71986759eeb70993b9125491edf0773acc337c8f5b90b091519254caf4c33546f986244f15e94d42a5ab721ca2e709db561e7b8bd13a3946f0f356120fe51bbc66bddf641c7c8737b9e2b739ca96182d976812368f3dcd5275324d40eacd7ca2f0f0a2e70c6474ee2ed125493af13849b811275c247c669767741d3da28d212269224ff056fa0c439c24d8615e87f1131b6792524acf4cd966a8eb0cd4285d399aa1cc449fc9b2164a6111243c95bde82224a0a4485354c229c5d6e21ecf4c895bdc9881fe56f746e3acf13b428fed50534892d0ff414790a828b719c7f4db35beab))
(br 44
(br 85
(k 7 11 0x27eb70e63ce3e495de8bc6c478d524abd185175b99b0f33c779e614e66936852a51e6784798c47aa4ef658489141ad4e2cabd84a1539184a910f9588f8c9094da0acd5bbdc4488da56f7678145129d6a8910f939adc9290a47a6d9adf)
(br 100
(k 7 12 0x1ecbb1faaf20ca915e44a8c2bccb0e12999e3dbf5120a602bf48387b448eb251750e43d1b2129f24acf429cc21c9f3d88751877a1c839ee9f42b8c28dce2129f7e87327dde39c895387957936d50b67e8cd1a4755181e8288b43d29986891fa669d4e614d521cc668c33d554d5368732367d99c6793d879d7090931b8cd30bdd0a8f)
(k 8 14 0x7b15e733545e89f0a85e9dc9f8ca048f2744e9c66a93e47adc8c96e0ee917e88113b3911e5b9cc4093a53a157a424a2bf4df5d8fd10a44dbeb76a9446690f414399024153a21a6861c163a2da870cd0e95c3346ae32da9d2e872a74cd1bf1d428ef1d66193e5ba33054743dd021bf4d7d84db7c9f29ce343e0acd928c3066abe2f4554d3724adf38c1cc96e146a2372fb6a4a71c3c7b89357b9dfa2dc275cedf14d8c8a0a766a90a2a92c3daa7908f16ea78291f5d85e9aa6699e1fa772dc6f091aa4793ac3879461dd0f27ca70cecf7d91f4ac23e6a8b93a66c3c45dfa3ab9c5bc744896e224e641d1e2dd024d53b056f8b730c439fa8d93e618f717b095b9cc2dc3999d222ed46812126188da454e8f0a3738fb77b563283)))
(br 85
(k 6 12 0x18c1ac771228f2590ef703ba157aeb2a43b8a29ee67c244e94c991856e439cc22ea733e361368523dee1cc30a1e4e5eebd3556e7f0f23f863658a91fc8b9cd9edf)
(br 100
(k 7 12 0x1df253c423e2a484d53be7a23ca5be4d58e974398ef4955e1c7253f84c9cc7da3d0abd1c60c31b30d1e185467d8fb79899984fb4288abe5aa46c732bc779e60f4799849b47c864acd2368e81fe36732be4a1cebb4cd0f11eaf12f45e7b1b3c692282e14ec7383b8d62e7bc74c3c3d1544e6afd)
(k 8 15 0x27c6f99e2a467c94c31ec749d0a2494fecd1be87857902bb23acf8bbf46f83984757bf4a95d92f10b195e829aa36aadc6a8879dcaf7e9bebb0fd0e68f238eb5b936bd28b9c538df19d863dd1f10a67996453eca30a27ea641d59a4963adf3988cc94bd10f5dbf43cd056fb35022642e9fadf26237e3acf242cd0bac3788df0aa3f874539f66f9865d0297cb35aa39c13a7cef1e682b7c28867618c32e9467f4ea0ca09c21cc73c9427d866f8b77399e5d8e80760ac308a30e6ad5394e14e8f103582be59a48c669411cf1d1ad24679416146b35495fa79))))))
(br 78
(br 130
(br 62
(k 7 12 0x13d73c4c8790f579c26f8a97bb2c14dee8b8ee45cf725adf40907222f71550f4f94e27c918c679246999d66f5b90737d0f282b76ab3439d1b2de2e46e3e6649ec6e0e0975ba7c38abc7b0a71f26dee23d0b2a47b41c47a6cb187faf8f93ae6e23e7f9dade1e1ce6f1067393c3ca45bec30e64744bcadd643d0a41c3fc3d1f89a3692a2ed3)
(br 38
(k 8 14 0x25cfb282df1e239d073785fd047b6fc7439845209336f90f2dd1739cfb102df89a441bd02204a0a2ed51c6fb3cd7a4f87108f1df0ebd2166fafd32af1025e90b39cacc3ca097b073794b1dc972bc34922bf4c843d1ba0afdbeeb21e7b91b4cc7c93692a170f0f2b1c1cde0fe4cc895bbc4e341e2e26df606f25d029b1aa7f03ba06827c9563d9aab76fb347299a4e62e6581c5563c9023d906cd6fb841cd6e1bd1f2fe361ce8f27d070a639a763dadc833061e43d1739d5e32ca2adc9b20dee1353851e6927c7091f449bc515c28310f4d86f9ea0e7b6f8b7256609bc1156e7920c990ba566567121e23ccb9aa16a19ee43e0e6f9a52e4ec95a768fadc88c5c444f648d6e60bdc7b93d8bb7cfec3)
(br 56
(k 8 15 0x11711e6a878b549cb9d7a6593f871be73a0e4f4fb8b878a2291878e33dc4961e1b5ce2dc837b8d57891f4cdbe4b1397b9be1372b4cc92cd61e546373dacb0c2fdf66f8bf42cf9578f139c8388dcf6b30f0e73db7d8646d0739c61adca745c8db7d231308e2bd7a2657e60a1e3dc2de570f15307618c36f89b1ccbe9546197a6992bac26cde20eeb0eb5f95e53928bd0855bbad4e2bc9b9ef3d41d861ec52cf6c30ea34a45bf1d1ee3c55e1ecb1a2eb725cde23c37add863ddf61aa8dc5d072dceb0d28ebdd4e26c770ea9129c379ed1741dbecd1868f8d347d175b9964e4d38391f3ed0744d1b45dbee1)
(k 8 14 0xc122e6fc4c2dcde4ccdf3de3a9b28a1a4f35e85eb4d324fabc8d8a7838d32fd074ca1e23abf6f8bd37c3497a5789937d7f592821157b1d92bac9b8b78d8bf0df074b95e3f8af8f82debe8f9fc9f7b85d3c40f48212e9b18d0b348bf20cab5987892a3e9b24a5f92e37adca96fb0c3797a6a86f45d0729cdf121aaa1ab7288aa1bcd22dc792e90f1023d8f47f0b65514c691e64acd0b78f89ba7b1b6fa7e8b8732668db0ccd7bb848b8bf475be4ccd325adf1339291341dbf1d4d8f71ce2de0e879bc5ba9c46cb75fb7dd616337c942f64b1716edf3ec4291334a9c916691b39c8dc1c9ec5d1f2468fbdcaa8b748a170f091878754ba3e475457b9fc8f8d5a091d48b7d8659))))
(br 106
(br 87
(k 7 13 0x571dc7784c9024d21210e5671879a6971324e5024d92ee70fe27a8f5e9264c87337c991fce242cd33bc9b1cedf1dd02bf21e2be30e6b0f719de44dbe8b8976989373996799e45e986264f222f1d334c3408334de8129cdf1173fb0c932c90b263170ef354744d97e3bc9495a36899ce6fcf4e23349e8ef0f45cfaf1)
(k 8 14 0x34c41e7a43dceb70f2df20e3f491ade1e20e28d12b742dce7d8bf43c7da0e2f54742c4b93b38add4187b943c9135bb7c289556089dc7d0f2770738d6e4d57ee739c243cd2e205be5b8733edde5dc6f889a0adc7d9239ea4a3cbbd138790f0ee92add3d266b1a768bbbde2cd1092ddce3f891c1c859e290bbcbf14b73c252e3ecef27f0739da628f253bc9b9f613b44c25cf1f3cc5b8b7739e31341dbe9b16e1e33316e9ba2e78c6d7e8f9f625e730e3aba6e8bcd50b05fbc4ce7f2ba7c87f3c8bf4d53d78adc1fc319cd1e0e331cd428a630b2825e9fd124bc8f13337adcfa4ac85b8c9ea62e54d427d54f138a5e1e4d48dafc5062e4ad3345e1efd2768e8b723a7f4d4698bbc5bec3))
(br 114
(k 7 12 0x6f0e25bafc9a895c3d235bb0c57a261a50715737afdd62769bafc958d2e70aaade761fc5da6a4b0f61c441cd078495e3ec29b554b8f30f2223cb9d416187d4ada699037c8e0e7bb84564d23885b9094bc3d1f1099296ebf41c57a12709f67e873a246992da4a21455915e7d94e411251e8995792541dd6692444d57e43dce1a4994bb0c4b9f6e1aa83d9cc23e4a9c9a42dce64c5093496682bd)
(br 146
(k 8 13 0x1c58684cd42c8f222e97a46c340c7457a12618e23ac57cc4799a8a28f722b0c3ecc47391f42eaeeb888c12fc2889957e5ac32bdf247cef46c60bacf72463bd2339d123e9a7690409564d5f9e45f8ab34bc63b0d2a25485d428f7266fb12f0f0b279228f71d67b952ab21a11502664b2f18eb341a48a38ce79d8fd34c978e87ea250f139389d4853dd36112692fc3796e7797e731124c86a970de1bc37cf4d24da15d654c73851a68691ee5f92f739f65144da52d84823dc6bf0897ba5c3f63a84b9d2d618852c70f0894b9a4810aaa15567d9c59abd)
(k 8 13 0x5bad2513c43897aaca9b0d26629d7a16eab0de53bc59a335363ec744bd4e7d875af511869fa84878b34144b28386f1f61a6934c558ab66828bacdebd8e8410a683b845f8cb7dc445ba224cc3425c7d37e5acd06f96898bec7db0d11389c2bd19a4bcbf3884b9c612304fa2fd071c6f746d8655c99afce76fc74eb5518615259264ea5c41f5865118669a045d8e9c239c448fb112d2f9264409f2552227c9d4e18684dc444daac276fb8884bcb4fb2c9d59b451365f8e24c461976222242e8e2c30ee38a453209ac309ad31d5c234af90df8e92d88a123ca2e691f62ab8432ce23c51225cbf15e4186f9dd223d9348a42a64558709072d619d61a3ac298de8b9867122e418737d84d9868f245ce4e4995f81c5faaf132c3474eb789547381a5126f265d61d68984a157b35)))))
(br 94
(br 68
(br 75
(k 8 16 0x4d1dec11ca7ba64779d687adc578ea1bde61f5321f46f5b8475de6706a10612464fab726505a9a04759823bd3273867424e121243d33379d4857e83790b69133551d7055bc34305ce283097b9d670909304f3778511ef411de6f1ef171ee87a2673a7e4bddf095baac5856984941669098e8fd4247d709861c2c91c23ccfb1914b799de398d373a3a1f49957986358a8d33dd1d30e0a1e68492c7ba4a9b04ddbcae999bc1ce70d764a25f198a9f44db0cea3ec259f43ec4c3ea6d0a1f489bec6926443e5e85a0f0913787b0dca8f1337787d4cc7e8fd7dcc536464671f691cfc7dbcd9a7292f0fe8cb949993f4d9a643a1ee78485146586d5)
(k 8 13 0xc911ed3039a16830910e738c15b902eb0b6c3109738c939cce39c30afdd63bceb3f88f7b8ef39485114f71233704772b54e769a6c466360da23cd23eb250521c8eb9ceb5d879c14e30fac93dcfea7212758212f727a6d0a29ceb0614d90ef73f8f7182b739ce61eefd212c13cc6984f14a3c428f78b88c914511861282add22ab2361c691192931cc39cce6f20422a9dfa12549b25e624d0d38d824541a8d322a3640cdc4557e37b8c30aab0d1ce868e771c15321cc1b5325b0da61836b9d32bf1ce495caa0a3682b4c2686d1a818a6cea82b251eaf))
(br 62
(k 8 16 0x3f8e27ba3c1bcf1668512327b9a61234cf175a8c1fd929b192384af5381ddaa47abd361cc82884c65058a8d5789764bce6709bc479098ca0c7889a5b51a04a09e24bcf157872b4c6086142b9ca22dc7b41a4425aaf7796e05ed521525288671ce9b21aef37877c3d1b28ceb4190505b6a97723174212e729982733dc408e6eb698bb0932d5748da15056489b46c5d85b2ee46d5215e2991465b9074642de5e7512f0ac545bc149fa1e1471977883a8c990c2b7979ee34e0b53408bb0f7709de812aa41c848849ef199692502752824d89b8c9a63f883bcdc3151ee2ea14669a61fdef051224cb951e494993bc7b90ab73043251e3092242a6e1a26de234c2063234e56216814db9c73814d9613071ce8cc3c48c69668698ebbdaa97)
(br 76
(k 8 12 0xd22abac43aec30835262d5368d517ef11e29ea1c6aa0a8120a8f2aabc1ea36869c65f8832169aafc5b7891e9117e52d1e16e91788e3106848d64a11e91069488bf38c73a04aa3d0ef1a871ce457a1289c8cab4110e5192e57b242a941578af61a362ddd6f18a86939c418714d6b2c30ee2dde260c4c2490f788532450b2bd02eb828f1212a32ec85a2e79a0a21c7b26d0928dce3b81a6467b21c8178abdaa4d)
(br 72
(k 8 14 0x39c456b2f14b4e50ea1e6f14155e4bc69a371d44d5670c5c1fa69c355e559537b8e570bec9c83aa36bf57b0c5f92e9a9563349e8778feab25e3a8530b150f12aca7358b8559b4b091446d464792e16ebf47cef23d5685848c1445354142152ef33c41ece7c28af44ce1aabf5f623c19e2a60abc1a91e97619644cca68485fabc398ce9725e21afd456462627588beeaa26c7d814afd5e4d9372052e05235558bb15146418c34b85155b96822b2fd16e7da2e61a363f55f1578873a5c9c9397891d7b9c7173ee0a4d)
(br 64
(k 8 13 0x1b4438af7d8cd22a870863bd2f66a14eb37a8cab0e1298fb428fb0ea99954de9b15ec31761e8a31fcaf4792f49821c74eb42a9c1cc3d708e109753986258a8cd829aa2aa6f02a610de619fc5b073a1d467314641caaadcde61a5cea1aa53a4c7d8fe849869b1d645d9a8c8e708f1708247a9cf78e9c25d4a0b5612a32a85529c2acc221c4394e4a2ad4e39c747889b5592ecd0eb0e6e7518f3246e73bcb0bdd360c3534b94f0942964494c3424d53f83abf439cded55796e1fd5621c82c94649aa6108f669c2fb0e741c4794177a1caf8e89b13741759073bcf12dd9a324fb709bc39a2a1a71564c25462669b1f6cd3ac4546b092bc26cde578919a6579be3a23b4184b5443d0737c14f730d2e4d)
(k 7 12 0x83883779335ba8c3795619de2a70de5582384337a8c49aae3a89a1c778e71ccf151bac148ef0bf559ce539290f7da6c7895643c974cd1729e262ac1de93559a62ad2e5fa1c9b8f130a6e3a3ec77b2447aac5591b28de2a708f34a5d9a5046919254d364b9cea092653a3c798474951b439d648cf7504e74d8b739aac394e7b6b561259))))))
(br 102
(br 72
(k 8 11 0x5d0813cc3d192827085ba04fa1e4e341d191f7172ea5c7083547426b84baab011502719452e1f212f41269455630aa716f177887d11dc29a632852224f84b511999f4aaa227cbec5ba0e7ea1ec321e1f6228eb7d2e1ee19e3adf45d2d2aa969c556751120feb78794523e0e8f830deeb733d078b83faac977d81c47f47855bdd6e519745b8f938a154e23c4f8aeb720e5ba0c48d6e499e644502973e83de3a9711f1911e0d5191c66e5261a791193cc6c466368e8f93de3e8baadbf05)
(k 8 12 0x77a1c7323c204aa3e4ea22a0c5b83ecf740c44e1228e10943e92d3987d409162a3f4b709a41d2b26c7a8125a4b622e33aa5c4bcda1b48a1c511474ea0bab78aa82ab0af128aa228a745ce20e32a87f229c4408814d9f49392857c542cd14eac912e619f66f837a3c7b9beab36849c6c7b92e43aac8bb8c1bcaa2ea3c29a2e37a0e6fa04e230cdf0923cc8f369bc55448cf15e40a3c8c93626e47bad2d839bc41cf747a0c929377b9be27f2537cc383a5cfb05))
(br 106
(k 8 14 0x164df13e13f0944ce28710d849f48e9137da6c47dce928fa12e698488f898e526e4bb7d36394729153ea5d8677a244f42fb7c9a1ce4393612103154c482897849053245fa0a649355f0d3a8711025515e6fb0c155fa39e1b1310e21c61579373117e5552e1e592698fd2169aa2ee33cc60b9c9a44c24da34c87907649f66983ba2efd1770b2668fa764fb4c9b739bf0910737dfa47caeb9da64dc4c1e243394c14bb0c9d9ce69a26a290b39dca518f121efd26cd33b864b9c247877ec3c919239dbbc0f5fa699df179eabcfa99)
(k 7 14 0x4954544c811e28d8cf2fc46c4ac91f63aa9069888f90f93a8bac34890517eeb4289da441752e4dc44fa2bc86c14879ce39cfd26e227d4c91341438c739689746dfa5589b244c3269d44b4820a2c4d9e5bb4cc306961a5e223ac39b0c8db3df208f96b4dc228a9bc4467a270732c8394e7b99f1b829f552e5)))))))
(br 95
(br 94
(br 91
(br 117
(k 8 13 0xab13aa713f9292342c4dc766e4bd373bd074e9e21321a66e650d2813c4731ca82a6a849374264a22e369db39ac4dd1a0f63fa349b3c54e1c4ab2248d9e226cca6b458439ac751bc1cc3991d16539c439888c74de891339292529c8e694e8e5488459549d1a4854cd543f825c9b32a2e6e0e28d05246aa556788ab0d459266714886b4b49abc5322226f08d388d2e521e43d0397a13354b4474e6505378186954c953b3108b4492509a81a2d334d94d1378e9ce85aa6a3c953a21489a06691ce811fd4e13a89206650f49b0d285245330d)
(k 7 13 0xd508578aa49991781a36ab0e69988baa4a7275e240dc68fa1c548a923b15789174cd1b2369943c3893373a3e8b34c9748c4c434ce474f1818894b85509d32a5ccf23a42e06e713ae545a6c8d9334e91f4547f04dcbe1a4cd1f0373825e829d1224e9364b965cb09133458730b2911fc48a2d564fd4e22c45c3c225168fc6ce35491723c4291632a6d2ee1))
(br 87
(br 106
(k 7 13 0x1094e4479398fa3a164a591c72ce4db3f0361e81e9ec6d2c8551b43d9c4729fa594688d4e81b11ca587bada5e654c889bc5394acc43883594484a6c8b4082c9a4164d3314250d47d1a4bce73bc4687b32cc5094c94b47c6b0e24d8ef359652239cef4ac8c479092687b23c71469651c686934f14c9171ce44dfa7796523150ca30d1e264957889da62671ed1d7792297)
(br 76
(k 7 13 0x4452f1cf2541482a4aeb2ca7392548e5f150aca1323929e24b8869032546dd622661a472f46c7dbf4d34262a4d07aae92e0d69d31ce346c8a26cef4d434e128d3f62a0eb929a60a892221c73191a364c5233ae5a868eb2123be62fd1c6468ee3d9172f9a90b10b98a5e54b8c4deb697a1aeb3be4a82994718e71cf2f3c4672f8e31c65b1a46744896bfc0f4ee43c7c34986858cf0d3c5d695)
(k 8 15 0x45d2f13f75c6c44dd70d0974e82caa4691451a1ac8ab0d2225d154a89b4bc999c68d9bca7448951528a888a4489b39ac4491d919868dd5471a2661bec246e387a3a9ba2626f6b8582891a734e51597895455e21be3731388ba9c4970a98da343883ac545986a44c722a26ca7639154be1a893dbf42049a22e4f13a8da4b310757ea4b1506e29aa4da1867dbc4e5226385864991b17266e7494f63947324a3c5fac334cff4b9151c7252b64bce7398751a5c68b09d22f257286721dc673b0d128f)))
(br 84
(k 8 13 0x1ac34c943388e8b2467f88d22c6920dd6a745c22d17438ef5395526b0f7192e638aac4ca0c744591d53bacfb12532aaae142c4492a2a7f9154fdce263130e2ff728654548d9ec5063655643050e242c74408898d8349c53b257588db95250b20c72532a15c30711b3d92d0d2a0a6b55898f118e38dd48d87127e65789ac4394e619663a1143a91a650d5251a443d1b31cb246c9b329ec32955114e5349c6624cc22dc655c3c972163388942b1c8a9171b70bf41c67189845cc4ca11d1b4144d662f139d156188f88398c949ca6f05455d65b478cd410d2315215fe99065729123952f44437c6d0711283a2e2631c678cf8dbc63a25cd30df1b38dfe0db2518e6f08987bec9704b44a2dc28f)
(br 83
(k 8 12 0x71b84396369f9fc91bac12b4d40a5c44cfe4591b23e7fa2c35b1c729d681a74e30712e25cf6454e212e89a6c3886145b84c34a8719ec8b1c2674488920e469c53afd1fe38c2365ec33f844b947f6393311aff22a255e29b4251610244a6c7f9f6c34bb547f88726aeb4e87111561c6c2fbc4274d68692546e3eeb31cfe3acef4ba648388da267f47432a2d0e0e54bcfc0f6ef4bccc24e26c723a3960f034d8833bc419358f91577c442ca3f070d21a52521aaac75df1b7585b4dcff0ff99a2c7f1fe48e22eb1fa26dca3951383b1dc285)
(k 7 11 0x8b1c28d22a4c52a914749d08b98a1e4c49144df68da2e71122494fb7089d22e261f68984844b8444a449b21c4cd0eeb8888ac74893fc86b85091378688d8fbae36850fb44842a25ce23a6d17c9507e894389d18f091fd364cc3891b8bc74789ce7285322df7130fe1447f235cf0948b54489c23849b0b2911c4da1bd123f4449fc89b85168f)))))
(br 78
(br 106
(br 87
(k 7 10 0x9b0e68114e389fc2c9363ba3e498690d2533988d23d1306b316f9b44687723c4a932928f69623646c7b671871f4c67219c47a1c77398a3c2dbef90719dd3238d8640891a048f4a8ff43c3b83991d1b31135186e331a3c9b1ace297)
(k 8 14 0x7291f73a24c148c899c641d132072373a3e8787f21e81c1c38a5dcab7117539334d68222c7f1c6789f2b71e2225be839f2a7898304d6b720ea72366f91704b20bc56e1647f53a168923e3a87081a59be283231c71747d56574a0c0ce337d6e554311e21fd565ba0e5902e9fc715581bcb245174695ba263a2061c5f3350e2fd1be9c9fa789a6a70e64cdce47df25253147de203539a25beb789a44638fb738a6424fb4ac98c7dbe4c5133c477a5c458e78e883b9e13031e223a56e2689aa8f18f8d6df5b9072e663263331df2308798b4c97a6655da663a0e11a8921d076fc4d4e9b08dcc6666388d38d2eff0893c5a61fe8b98c834b871c6cfe0b24c4e2e51310e67187823c7e068dbe487a36df0d21cd1e2569898c5b26ce29709640c3cc6d23415f24751b13547c5ca0a2f3178a256ec3))
(br 130
(k 8 13 0x224df3e43c62e6f91f3e5f673cec789f2548df578e5aa89fa2523304f98f8b748c8dbe4df86888ccc5152f2d7dc4c5b8a72a5c64e487b8ce72b6f1448fb46c4e56f0f7c83c61ecb23c44adcfb4b844bc48fa36f96f890a1e8dbe60ec30cba692e26a894c91734e0e60bfc7c996608225173334d6e54445e9a36bc6364cc29a8978d449dbe499a7f0b6fc74908d346e4a61a6691923304b723a54c1c41c88a9d0a6091d303235bd54b248d1143c2154f1b2664f52591a565be1ea2adc61925484a9cfd2b54c1cd612e8da649ab04576fe8595987a2688a36b78682ea22349bc4482d494a246922b72bc3488254a649287346d6ec34793b21f254cc4a89199986398c35bc6c1cea9d165a8ec4dbeeb)
(br 114
(k 8 12 0x186919a42e84dd350a47c24b6cc44268a1350746eaafd0654b94d0e309289132626d21e972259644c6d2ab092241361289a6238c8dfb3513f8394e266a911a43a9e2641c8f7f92319ca714d5e32c45c433493148adc29d9689137818d340d318b9311966923e1e976190714143a3c38a9cc314191a768d95b53d2597a56246e79994eb775c445388d30d1e1950f1a64464681bac88a564de360ca8dcc63ec35b9f6f9)
(br 134
(k 8 13 0xb72ab250aa5555e429346f8df77a167e83aabd2e26d82c91fa8190318673d34b49de46cc4ff44821e26df30cff1de2bcef30dbf314b8b737d8224aa59bf2d47c2ddbf1b4ac4b51a69a165bccdd71112e5354b7598219511534a6a22ebaa8ff156ef39c9b37c40bc45fc9dc454e3bca6cdd1b5b8ea40cef42dbeeb428e32a298c6d0b40ce723681c8c43b0446d6e55dbe2be3e73a562ae6eeb92c74105924c8ff1e4c93c51243d0324a7ebbc2bd92df15e40e3af1988cb2dc07a995796ee339e463bc879de6faad820ab11f59929a42469a474b09a491305be8d20695a26738df8fc444250392a224296b23e964ac1dd5e5b995be9975cd46191b9292514e75995321d6656093734c75c8d134bca7c3d6e4b446d26af2a620e36eb12e46d0f5bb0dbef9)
(k 8 13 0x1b457a2496b7c42e62a28b743cdf848872bcdf0df34a5e273528a18648c8d5799545216821be1b4e389a1c84835a5dc64ade26fabc37ce33293136b0e6a990caa2830e2e89a5c8948e6a92982c926a1a422832a2735a28414aab2df3bd2e608af5141152ea926e37cc397a56a5cd477a5663110e65486f8ea592a52e0b4b7ccb674498212e874288920779103bc90b2becf5b1de578e339cd7233066a1de52dbe659886d2a49a834d9d0e3a9ac3a88744cc64a1162a51aa6dc49a8ca214c89648911265468b72a507494d28712377a067393f6faacb88df10410aa4714b8df36982839d6ab1d)))))
(br 74
(br 84
(k 8 15 0x20e5d2822263d974c396c441eccae122e33cde41c1550f112222c91ee13da3457672a688fb7c3acd32524a4cc6f0246c46cc238cae8f1871f3edc237c91384eb0914291b8391b6f9253fdf63acdf46cd3257074948d8ae3fb851f3d11142a0e6f83dbfc46dfee137e3e1a6eb3848db8c379cd1f4d2e8fb0ff838479f65d88a444c87b11f1330cbb45968899d68f0f623cfb47e8b1108f3fcc347e8b0722613d37c6dd661b7c7f86f4786f8d9f6236ff8fb851b0522246c8dd15863c497933550ba46a3e2621caf0af73a2678a6433c55a45363ec87234995787361c466243c8f38d1b1c69930ca2897b8cabaa8f483873679566f841cc5328b88b2adf61ed1e650e644443965c65795611633cc6366f963134e347a35c2fd)
(k 8 13 0x46c38c4d4871334d4e871ce6f9091bec71a67f53a6cc30bb86865236623f473c8c7391a30cc4da4f4a2a350d7c9e2af11a4d91b27dfe39c36d3612618a7176eb3fc1ccdf55b84c38284b8c39aa9cef37c788c7354a995f89b7d4e9b1154589937d4ee186b247f8fd848eb4c830b54f93ed094351706d42cea565311169147daa871f26a87582da2c2cf9869877ea649e9f66a8e5224228c67919499a288f1be9b8fba6c151f1f63be2e24c82cccfb0c7170de99a2c34aa2670d264728e56a9fa059884926a61092389bed584a355ec1))
(br 106
(br 76
(k 8 13 0xfb10ee315629d1ae70e7469fa1fc10cdabb1f24d4df3f4d332a454f1311a1c5a6123350695d8634ba354eff06d435096390344dce1fe6d12f48913338c6df0da7f22683b4d4e9b22e4891a1b48d4bb0c123acc349a454c148c43a1642dce4cd234c5df0d2b64fd1589a1244d0d46c3ba6b2350662fd32885a1a6526277a6e39cef1df313281a9540d61e82a1271a69237e8e30aa6b26a4c5de6586dfc3f5c61a49a7789138ce2699dcda1f27747c455f2184e390a3c5f2da8aa12309f30d1c67e86d479de48477cf4919df350dafd988e31dec11c6972b29093177c561a650da4251e8f9223e41ac851f2128f9b515989c51aaf)
(k 8 13 0x739fe870c61ed1b1c64553145c4d09438df4d9863bd174ba9c5392e4ec970e33137dde1de931578ac4c31c8dce1c44c4b2a77cabc2441c6128d225ce7c846c2425dde6fa6d6e06799a347db7c8a9be3288e964654293345c1966b0946a1c429de46a6c86a1244d6e0fe40d6ee78e8e743531425fa4c417c24fb26adf1f6899f27146a4556133779fa0f4e26d1c6868e73bd566f994478de4bc48a5e23a3665135164cc98b94e71ca8f8b8e76f93123c25cca38b8cdf84a355ec1))
(br 114
(k 8 14 0x4f47e9d43f46d5596e9109f3fc9b82a14545fe1c48895d4cdd69b5b8eb1a53108e1961a8b22647c5c82bed5644c86d3d1f06786a624491e38a3e48ccc5f4ca8f90586c5c8aa3e3892b2af3347d2382bed5e8d14d829fa236fd0cb417089111325d9643d6e7f8f9839f72d26e8da46134a7a673188bf4ea15588b849c8e1aa9545d222244850e8e308aa0e46aa7e81d0df55709642c9fa19c659d71f4194d06961adcfd11685359f63ac8922af93ec7ca2e7db851e4d0b7488b71862f9ca621396593b838bd377082d3842befb378889108ac350487a62aab85fa429951aa9)
(br 70
(br 130
(k 8 13 0x11d0458ea26ab1ce8d88b89be4133868c29b0aa9923d6e22d3726e991558db7d56eb3ec6fa661373326a49b9cf94790f0afcce6e6fbae1a2264d8f89712689b9d177dabc889be574758df2ac454da29898e86b2aa8f9eca0a3cfb2668db7dc239c46d86e312d71bfc6fc74428ab2aa7b03b53a1453ade36272a69551eeb14d87896a66ff45d3788a0e3edbe21cdf1fe7b22e8f8db84b2385331f2a29d64dcebabb7c7f91d75a5b0723e348f922a759bd325050b1b196968e79b89fbeceb6fc44579867f94508f34d75d64dcdf1ff2d70ce4caa9)
(k 8 12 0x11515513332d155e89c44133315784bc3d17848af89cd42bcab45dcf1d0e27086f865455c30d46d4e236593ec2c8f6608e136a3c4cca2c5e2a608e1426461d6270d57b241a4ca4491146d0b11f17a289b8a7266aae38987b1164c61e4bb8d1b618730ab4899421d1623d5e8d8963a1f6732828bc544f6362271571964a28ea44d1b23c2b91f178a93489a3683a6e9991b8b9414e442cdd2db288f1c647c6cfb1069995f17a28971c6999171341d1d26f0b1170faa995c2a9))
(k 6 10 0x19cbb26a26cf164a2219e88a442aa2521a6c9b8694391b2ea2e3a1942643e679f61648f21e999967e670e655a2c165922f28b264ca89c6dc2a9)))))))
(br 83
(br 94
(br 62
(br 140
(br 106
(k 7 11 0x311cea59e323040c85770722423646899e31b1de789f6849cf33105112e5899fe8485dc263a22e7fb8d9a3fd3d24636c75e33f1de3edce2055e618c74bd652be2624244d353d4dc697fc548499a728cd3fd211ff15424d245492a9b094750297)
(k 8 16 0x83d5479a461ce8f31d1b8499a23e8d70812a3c70a8dff151462c833a24aea043cd030930c235e625d468dbfcfb39e2b4d12a3bce539cf78396e8d9158299a12f050a337906424ff3852f15296c2204618f30aa8340c54a5a69742a8a98294d668586270733dca48c79a5e91c4ce70bb469ce419f6ff0f31251ae18a9e28e9c4a89ee4fc8fc1458cf732cb6aa25c67c4cc372c448d8e7385117293f39471c6d233de0a78a9a0e3839ca73c4c574d2ff29a34c24348894bb862a54c4bccc738694bbdc4bc2479bc63a8527e79915425de7d99e28dce106ef39d0327f072763de563dd177dd851e4b48bb950339d1d14a5763af79b8a7c5c70992f33dcfb6392f1ee96a2ae11de90a2a99a0657cec9193f7bc75c61e6834163725))
(br 100
(k 6 9 0x83d8454c44990992f871459071fd7644d114ba543bc4b9748da665aa50f61c489a3cd24a8799a4fe8ec14ae99a47c8ebbe66444e339c71c1e5a20eef2a641d1ef32961250cef1fe361fca93360725)
(br 120
(k 7 13 0x15529467a467595266c151d53477a2e619ff150ef66a2645c43bbcf78e94f485fe850b64b8cdaa88f52a3a164cd428af21ae326c85287133fe2b2f2369090544ca596871136a68e29ba163a9884db3c1c5371f45c9ebfe2af314390a268f9513bc1ec8b9fa163a17c7f1b6624f49ecc4c344c2048b4dc76460bd2b26c459868ec8c1553645dee2ad5)
(br 115
(k 8 13 0x28c8293640c4cc34ff4314657a7eef18625c868ef8a8fe72aed3212e95214e53fc1468677c94e310927e99bfddf1551cbc10a4b45897c24e32971d121a58a98abfd460df3714351bfdd64dd1d08d908ef8abfd23425763951549607071379fa66475ee4ec71a95765c47f7589b2873f23c8b44e06b71365188d5791650cff5d923475333bd2e41c89089a0adc8d28220d2e9b8493f2ec4d9163fd764bd7c999319f93157bbe2ad5)
(br 130
(k 7 12 0xb76a984719372e90aa9136469c67104bbcc18a8c712ba57e2ad508699468518946120e799ee851c5360caeb2268a8ff75bcce30de7b93b799c70723552690cea18454d2388c48a9851a9508d7f986455aa63850e96ff48cc746de64b48dc8c476362365b0720e8b9ff3f7188d1371d1c6ff2bc9db0ca57b9214348388d2665a8ebfdd67f)
(k 8 12 0x3349919a4748d9332d32d549f92d868cd50e369b9112ddc715063308af5da263de124c48b9de3be373d668ef8ab5427f15778813de6e3be1a58d136389b4ac83bcc0d29b9fbbdaa434e10997f9ee3dd0311226385524fca1a3dee4d93f22aff2948f77cbc136ef0bb13979ee44d1d4454d255fe44d1d9bbcca183147819d0cfe3fd363ccff3dd524554f77a470796a5c2565a3fe2a4298706f96a547b9179fc0e4a424899de28e3f2d2a611b337fa262a58f15799110f788a4689cb4247377b88b995c677c9451925999ee81c348b93f92a26e5978ef25ce54245188d34c5437891a5d1a77bddaafb))))))
(br 68
(br 125
(k 8 12 0x4f08d6ab3448dc2a90d5669117091e5594a8502da3e4a29513385fa22ee188c0c6694a1cad5618d53f51344536c70be18d1e58c4ff16f76693308f9dbddc20cafd21432b55361a48a86599bcccd7fa2c4c8f38a8851ce7fb5433cbc18dfef344d36234d51ca8f618455ded5082fd66842c444fe2efd3cdc2972aa9a9090f6713bc3897b49a3e4a3dc95888ef47c49bfde60ce6919a951ec1a6771921a71a672f44dfaaf)
(br 115
(k 7 12 0x25cc6419095db542ee2b070f74e91f40cfe05ba1c24ff5da1c48c979fa83c0cfe41cb74587ec352e9b1fa2ec7b4293a20c8523d16214ff132470ca8f40cb7c4cfea52060a27f0f73fcbc974ca0ec310d3f93147c82d0e0e3dc89aad372748b5bbaca188694c98b8ce2226471c7311364564b0d4c87b24ac344d1eaf)
(br 100
(k 7 11 0x24a8d91b2662e7f86f0cebb1fc46a3c8ea4b1b83b8c479252eacd8dbbc389078292a9a9321ec9952bdc1a5fe25465243314ed139a89d14a8dcc4e192854ccee108b70bfd1326ca19337fa62af8abcc77935899232c2ef6683d13b5511483c9412a0e57c55c219c9296932d0c3fa3d4afd)
(br 130
(k 7 11 0x16d236a52861fc8dd0e2e4fd1e41d437fb8c90a2a2ad4a1bd5e4dbcd0d097619fe9f88faa4838d58fa6cff30caf8e847e7e4ee46d546c9fa870711a4ba3d9a23c6952bdc4192e4dc1beab1b4aca57b87f10a5b9660e59c42c742ae871b485feeb)
(k 8 14 0x4fc79bfc4291750d7638cf3638ff8d96477a36799556a98f1f10e1c6ff30d1d384ce0cacd21c69354e546cfe3fc7ec6c8f3955e54a343dc4d9fef3a189b99c7fa14b20c6ff3342e90ae130d1e970aa965c6778c713a434817e99c2750d34a149930c18dde3bd3661b552e0d26687ec1c8ebdc9947d0d32d5424836a655d13686bf53932cd49f8cd77a3e759e7150da618670c67f25cbb66a26d546c8c439c20ca7f1b49d1763fce18aa4a1fd4a7e975e63dc4cde71f23a0ca8cbcdc27f9a4159de074d20d4613fa9431d06164693fa6d0a38c1e71d7ba6cef6a8575ee4f1de2953f30aec3dd4a8b1c28f8597b9fceb5b96322cf711a4dcd2ff0693f90aa521d1eab)))))
(br 74
(br 75
(k 8 14 0x23441c96435367b29470877234e1518559dcce19daa458ab4298457823a6c9218c235ce48dfac33acef10d519e6839fa9b848592767f99c3d86531a3d4a0941762a3d0bac91949d87b1907b32a0e11ef33ecf78c8f364c95c2810433b84922caa97615e7fa04c64d916677986f1dc3b98717415071f7196a819c8e2ca0464863339de7716d4612c2088d1890930c9281478fd23c0de9e619d64718c3c5fb13246978ce839aa9b3d8219fe75bbc7590789a6c41c86e11fe4d8ce7ba121032570c650a69)
(br 100
(k 7 9 0x6920e8f1dc810929a4f69d07b798f719a8f302155c2f326ce28b0e21c25f4090321d32424a5a2ae112d4bcb2cd3d94a7f1e24690709978cc5094d93d25e4b60ee3668ff40c165177185f4c5377f91f153ddc2a3)
(br 70
(k 7 11 0x2bc21c4221cf65505f22a2f84859709365042199e2f8bcaa81102154cf578f3355162d9590ce17cb66f519a410d9a3f44997c384862f99e4559a675787b15e3d38467923669313348cb849b1e99c5d95dac8f148d153ed9a49519153ac7f9d66906a4555e3cd9e31459c451a0e0bc871467d9c4d5218f323e8b1fa4c9aa7f20a8f8d2a32f87110238a8d9e61)
(k 8 15 0x9b2bc99a2ae320ef724a89a36eb22a3d8694e87b07b4d9c23d5199e0ee5f33d5e1c2f731c8199aa322c638e13346140ca391a625f0c2a515ecf32bec0e8f646d31679c628cbe1467b08551b3d9a3cdd611f2fc8c97834cbd9e28d413f646cd25aff04cc34e245c7b9a8cf7ecc44c9137ea9479a3eeb3289946c4c4d27e90e5f1ec2f8fd29e779ecd2cd0ca34a947fbacb6f10fd20e8b11eaf081329fcf72f851a62c3132429770944cf657c1ec99a1a6b257580f984458c26552b9c478c219dfa3cc969fa5f3548f4593a3cce11e677bad0aab))))
(br 56
(br 70
(k 8 14 0x5f40c5593345536ff25686a2a8fa0e8dbac7e91b829aa11d0d3562aaf1e24d44ea0e4f40c75aecca2ec13d5f236a8492ec41c8b2beb2358a845a371541c13d1681c4c28e7279a2a6563683bad0a691fa0d2993f66a1d6578d62a1fe8b4541eabc6d6a8bb72cc4888af7e96f3dce325a798db894466a2f28b2bc959fe38d5e358a8a3434af3dc57e760a4544448641dee11d165da1c8a90d45a0641c3c4bf237b99e9b15d239357ba1a8f9deeb42c7491a1a615558a88b1162bc519246b1541e7ae113d9191b3f5e27da0e11f191ee53e37233ec7ba364751b7e9d628cf7474fd3ee4665aa907074779232bdc2838d62a237070a37fbac2ae365bbc51f22246dd64660e47bdcfb8287fa32e30f698bc4fb0be45de246dde7dc8c4455991bddaacd)
(br 66
(k 7 13 0x22cab1ee48de222dce23d571d0e7818f16381fcf728b9c0da1a834cc8f8677b828bde46ab8ea6c6394628c9fa2d0e20c82a3307272a1a7a8cc550d3ecd27bbfc7b869418ef378e304dd55ee5155893051aab5451a063fd06cf165475133495643c8de2cd0a209b7ba2a515585f40df6e10f73beaa47e6e146a99a4679ef1d828a346c9ca3677d4c91c75e249451936b741cff13551c7dceeb)
(br 78
(k 7 11 0x1fc6d3ac1956ecd18666831cc4da25ee12bc92b34f67fbec2bc6ac76464d492a071d3d9ca8988fa6cc383832adc81c94e575b9c4591d7590d1e6eb4c4991314d9862ddd6559a88b23a7f4d46195e7b1b5aaf123e7d955475ee3dc9dabc789f6cd3fe7e1fc37a6e0e4fc88bfc35c1dd705)
(br 76
(k 7 12 0x20db4324fe18e54a0cd2450c3208a9348ce0b67b57935415d6650ca495ce6d06d738d57888aabd921066746d2d0da438f6af3accb313945d8548ff3131d3608734a8d1b31cf13ddfe3ec3799ef13244093651b9c799ed5e1aa1ecca41c8caac1d8610d82a2ae71e69abc5d655)
(k 8 14 0x34b9c8291e11e55349bc0a88b3ac82b348a28c6d206639ec5c60b071e2eb2a9ca831264d88f4c5f61313fc6a33df68ea2c838e366a3cd26513d8a845bcc89bf41ecca8f578830d28b24a4152532a3d9a3c441916452227e99536115519550ec91921e9523ac671eccf15e1a4f628c8b8399e415d62acfb708c448d5e5b536619d6a93283d96d73865618bb6a904438af47906558e72ad371d3683cd5e1ed4675a6c8f2ec4d9597d91d27ad57899482891a2a9b21c8fa86eb23f2ae73845d60a5647ec7445b862ac918626d52758bb454e11ceeb1ce82c75460342989e9b384eb45a0caa81)))))
(br 50
(br 76
(k 8 13 0x30c69262869fac91357fbc4899fe889eefb20e8fa1ae71ee46eaa4c5de212a51ce46cc5597e9134266b2306326cda11a43abc7ba6ac318e73a1a8fc26464b49b20ac3838692bcf1678fb1ce8720c1e9de9726d4a16f2d06f35c14a1a3f352370d444379cf2575e1c728e74da46529864c4a533d137e93124b1f3accf44d099ac0c15446993094d92d1fa4091b23618788ce10c674d9ec9798881226cf2263d88d84c8c3b8c9bc4f7315786d0e75d92e811fa2bdf6779ed4b2f)
(br 64
(k 8 15 0x9325c4ba3ca306d458fe22d3f1cac72dccf4d89f9ec78b54e757c4c34871cb60e58c929fb5991b0c9b9191b5119f92d4851b678ac9cb210a982cb60eff21a505ca3dc7eb9daa5a4ef2069fb9cf31597b94373c8e4b091117b9de7e8af0c63550e6d1ec12d0a3f4f64ba6cb79f8970599ba6cc908f36a1e0e86897494908d551a6c8d3bc8521cb39364b90a43bf4b791c74b1992214649f68b23646475252160e41c8ec452d3f47b9de0f60e47c952ee11ce39d0d15d1df414deeb1d4295f3cd1141c34a722e8b71fd0a88d0e0a1ee8faac26d46e792bac5b91e02f969fc2128f2de5b611a88b25a970ab3f919319de8f21c45adce1928b71ec559ce7d9e28f25dfaa5)
(br 84
(k 7 14 0x20c4b8de5b91641a7457824a3cd23cdc27596e48c3ae230566a3a3c47bb344bb85fa8d0ebb68e3618f338c71bece53ace73c66223488a7420c948f8e87e863414747d888cbd3b252229cc14eb66864a3c40cfb0491f474fd3ec4b49311aa9ca9d7088b23a73924fd1fafb20e8fa0a7dc94d27b10723a4e9a47b4d82f90430f05089e2a09a5117587b235c285)
(br 66
(k 8 15 0x21a8d08d909543d867498fe12ceb2ba9e9fa77c8c7e8b6f746b34869f6032a32d6f341e4204b898ab75d64469eecd25e499571d9ba6c72a4a157418ea0e9ab843dde224d568387b41dce719c238c6794e4624df687212799097fa06274ff1fea340d1325e3f87f4d9de709ee7e28c4b91a51a365ba5ecd12e86873cfd1f2d32f8ea269b09625e3aef1694b91a7da1ae19187b9de9711e779fe7b90970c641174f40e3a7ea26e70be3dd9a4dc160e28cf308346d9a7fbc59e13f44e8686adc9b9fe8fbcc73c1c55a0a73c94aa88ed5525b1c6dd669)
(k 8 13 0x47cfe6108e20c7b4b8798fb7e9ec3c4cf1a8d69c89eb7458778f466a6a33dfa8b05e5b9ec2e89e41d253f4b69e8a207c73ce4aa7f479a43f48eb36aa23c41a8c96907479244f59a48c8fbae6a23e0a70a633903fd551e15546fd2e24660e1353fa124928e4626e494bb54d241410cd4302f741cff47e0a3dceb25e6b111599a8cf5b93f51bf40fec39887b05e7f21caa07b91cf5073f59a48e12d530a3440d4a4394628c70925445367b2bc8f294a216e7714a07aa5272e15b84f0c7071ceeb3c5467f0328701e9709e98d254b8e716c6352a3c83a7a9aa0a22703739f63dd073bd2e7888bbc4e70e124a5dfa11f2f3f447897799ce519fcb7929ecd29d)))))
(br 66
(k 8 14 0x26c7b0be4d9d64091327e9b10255bac836d21a788a9204aa24c9e87b3ad028d27e4bcf740a5c19cc2ab4d8f11079ea3459ce34691b559848143c745592f2ad1a25c5352e469569b40c24415560dc1e6333b8f33da5c279de0ccb73b8b733aad02a5078a473d46a0a92b340191e9dc45466abaa85e50355434e5468a5067a6a729723632e114623d9e75858cfe9b0feeb1467f91e52a265b73891bf4519371540ca53841dbac28cb6a0c24778f17fc6d06334418ff230e347c544793633a944dbad5638c2f85f669c243c8c0a5fe70a131510ecf1154251b3de33070f79c9375b8538da0eeb468392127991c4de3278bf505067798ab4e8f7518b61d26e7e8ef4e9469b12540a6e1ad3a3fce147c1d2e69)
(k 8 14 0x9318e789c67b1152aa4a1a60a4950566a3c03d31a3d2e0f6930d241a3c8736a942a8a31b4414f16a9923cc4db55567f23c9734a742bd09929aa6560a1d65192f0912e4e9a4338671ec4920e3d4b8fee12e88a9aa9b274219aa378f6124e1649d6a32a90319c8391e3f4969ec34a3c7a4ea5c5552a04549198889c9a4eb27231abc9b0d29da6270bf4668e14081a9fdc678931869ec8d91983a1a1a50912ee110770b346a8f2628e92329b0770a1229aff1248f06a654e1c8a043d86a34b8caaa38a8fb07498db470eb5ca20ecd0d21a59b3912d153812ac460a07bc098482a7a21b398aa6a690af2a8af6b418cf49d34cc4d6c243beaa8a971246699eb35aa8d)))))))
(br 102
(br 74
(k 8 15 0xc33ec61952778af24645d2e3cb0c38acaab889a4918979ef233d833a4c328fd7bb0df6226fd2268555b843c8e303cabccef17e832abd1e25dbe1dc7937d56a503d25e91995ee48ca51a457c64ef4b82d9fa43c5c3190eaf7891f1364bd17789bec755b5422307759c67f9230b3110fed57b8789c6671174991b31a3c1c5f24499e3fdc2a311e7d92d2871944dfe8fa36df26211c978c82ca5e8f98c9ea9b1791b555e21c7b0fea31e252bf4711c68ca468fc4498a7a41dc67cb55768d1866388da5ec37b8bb31c97bdc3dd86e12127b91b28677aecc796a4a8a9c27183871aed091ee778ab7cc6c30df27086f71c4431c9dc5dc61eddf25478bb20e54636f93c47fb85460e1494f238434be4794949b3890eab6f846c5cf91f2ff0a89fc8d18d177ba368cb0c1e27cd0ce24daadaac9)
(br 82
(k 8 15 0x1dedf1deb716e92bc48507723e670e8fd16f410bb6aa0a31384aa324578d4c2504578415b8aa1d3cd242e8ef649f62ec7946be42783f884828633d8c5122ecfd07f20c6ab723d222dc5856e5d0d6505e27dbf4f21de308c47e96125efd4743a79b88610a277c74839be2acc3250f64bcab324f24891efd4e4da3fc92cbc6f96f054741a43d8c2af77b564246d214f40f3055b9745d88f5bce483830aad23116fb8ab55f26506a5d9072143285d4e90a2ecaf45daa70a364619432975252147f93d38d5523d1a6245141d3446b84458ff7195ed58c91b3fc46d9647a4ac3122428eb3e4f24191eb73860a25ef71be38596af7d8f707eef1868f1c23bc31a3d5e61a4afd0da8b86346df22bdee7d94b48dded529a385163e4e131b7d9238cc9464e1136cb23c25a796791d4bd037c88723e8318d0348d257badd5659)
(br 70
(br 106
(k 7 13 0x2466129248df2911155d95e1b52f1a4ab27a8abe4fb4899488a46a68b39f73d12e41e468c8bb8aa0a31a493125e4669ac93683de673d455057c9231175541642710ee525860c46d28c455fe22ae38baed9289155388b8b0d128395582838aadf23c45dc5507099adcfdc2c8c4dd6ef9488c33e47b921455fe226af7c8af9198c465fe3e6363e63e7da1c519311b57653d5e8ac5d9259)
(k 8 13 0x55aec3e42caed2215246ce248dc33d156f91de7c848add0b1d27670a3a8d8ef152e391956fd32d5446d222dcaf25a125928c9c36127e708c98ea6283bf48c87b7da3e6488bbee6275956505f31132d147088ce15764656e7c875c8cfb12e7dbe491b8552176f912e45c97937afc1d76e31372cbf4239fe195f6df648f955c547194628d377584893a47bae0e53c3fe9acb13a8fc1d377b92112138995110e19c8fb1eee388aa55e1651f236855d891c5c909338d91f89a46f920e8d9130ca37c6d52236df4e95624646eb1392e2654e8fe8ca8a47d5647bdd6f05))
(br 84
(k 7 12 0x6507d1c5863ec8aa5c45c836199e6534c443199e3fc63995f6f922e57892a2a83b0d2ee12dc3d92e378ff0fa832367fa4d136386f0fe37b2c839ee99a2e8d9ec8f9fea361889937759ee6f5bc142ab0536955163639747b9c655388c7246e307b1ad143888347a4a8887db1dbf053e87111e931fa8b28c4793f1f6df3dcc62229d7085d44525829eccac9)
(k 8 14 0x28c494d27c8fb70b0ccaaaab7214144ca38a4a04532be4eb5baac38e122aac34b88d9ecb8a249e9a497788c717d38be556d50b6114e14391708f348ff47cff431eee13ad0723e83a6d8610c975584f944f91747b1ee7c956145d6839c419ceb379be895bc143868a1c311829de8da0e47ce337cef9284d9f4788597bb0cab6ab245d8c2aac42bc56e2148caad150bb42a2a5d888b722a49a5c465234291137c86bf54132aacfb709150f7329269709bc444fcc3150e138d54ca0a2475c2651c50aab7c843946bb23e47d461467125a75b851e3fb0c7db7c228512c8479bc8eaac51759e23de1a41d4544c8fc34378839be8b1b0ca0d48aab7cade0a1c426c3f92ef78288ba3ef77d8f73f5e2c31c63e437d069b1f27b9fd8eab22a9b8df25699bde0a136f7918592471f4c5e2b73bdaa91)))))
(br 82
(br 91
(br 62
(k 6 10 0x2ec69204458e33cd763c8719741eb5479bf6468d22a6f8e327cdf47c815d88342c149d1d62466fa2c91bddaa20ce320491a2d76e7)
(k 8 14 0xd50572760a789e4788d246cba833f41fe4a4281a9dc7f14d119e4ba1fd317e8631fd3aab1e20d4fd185764e88b99c611ce919fdaa8d11681976174459764e9e60a39477b54f34748f1e63cce37e8514e4bb6ac8c5d875a14f74093a44dbe7191f05469030d222cdf28b542768d4085147daabb738830ba8b1aadf105244ba0ced537d1abb0d2728cf276d538d1a20c459ef8109f03266df2063a852061a4776aa7556590fe0b2ab489451222ec8b9cc54909139a830a2c812462ad54683d37c89979839138faec11d760f467a44792ec565a1a4bb3e5031562ad767903ca1d760f755b55223d2363a3bccf0873f8610ff67459ac3c48a2c8f1455139acc48d8b220ce745a3dfa47440cfe82b0d3a65))
(br 93
(br 126
(k 8 13 0x184e71028d102ab22e57a0e0fe57bc44cb9cf32c6efb3994488d530861264b63bcdf558671de8b38d1a1846919c739234692378949648d5121fc7b4749e8818ea5a91a4a23b7745e6a3529e2267f2d2af8ba0e2adde6b32d0c39e6a788f146c899deab4a91d4d455cbd232463d932e732cc43ccef8c83f45cf33852e1948b25e79b7c973bc8364821cf6e31191f8af8b90ed5739644be32778e325ec745cef4b91b3547092f535e7491b59245c48e2e6f99cef2fe997887b2146920472a65ce7d)
(br 106
(k 7 13 0x1b51f12a11d12286799e2658e8c939c14593513e9fc11c326774d3681e91c48d924b99c309ce853ec64aa91f9aa368c8e74bd594d4f90ba1d1f62a0250f52a84a420f4fb450b220471cc519329233ec5479a260ba33994958b89512aaf3963f35be9131928cbfc50e2b0726671933a1c5ca8c6e7a28b1915f339f4184a64652333a244eca652d2f23f232ad3779915425c6729669a8d)
(k 8 13 0x4648cb94f90fa1f5de4b8ff3bce5468eb4744f4ca7f23a71bbc9ca367191338d2f7fa34f70712146e767588d89896c7d3744c06ad7197f84b99c5364a6d192449de3c974850e12152e7d079224ce0848f8890699e722371f296a6992ff3bcba27c82bfd0a8d8a8810f62e9e432a5c853bc1e8ff32aac24345a6a363af32863ae0e1f33b8f850d1b2d47e26286471e663106ef27a96b84709f4448692263e282ab39d134dcb3bfcb23ea362a1237526b2508e3cc928d4fe28a5d46a24a68833f8f1779f63adf0fe1fc73a54ba1b4ca1746d08e7908e415c2659684520a729fe789ce7f1ce78bbcfa99)))
(br 97
(k 8 12 0x8d1fe970c638c833e4f18d81f55f190e78f8c9224818b9fe4a72a3c8c9220af82bdc22e2157b95034682fa348f4b936cb196449052744559273a54a58f14bd1fa19f4fe1b4369fd3683a6423c7f14319def234688d2747b9fd920c2236729ea4af77d87d0fec708ba34faaf2369d28650c658ba3af77887b9848111546a32651928c9ee3c4f78ba0e7d4bb540fa9989a0e25b1d12e7da0f230c7197b8718fb478fc95a1299738d519253d2e8cbdc274f64ed031fd1ee731c339453f95728b394555e8198efb23a92a322bc7d91e5f26b2532bc62efd)
(br 85
(k 7 12 0xe5414e10692c9326d0fb0c659254bb4d0da1dd321be4dc14f2458913fcb444e0a2ca7442a3213b133fb54368c64088944cfe196f74d9e31d12e19cf26f8f30ba7937c6fa048b2646fbecca0753127e6fbed1242bf4929f23f9c2a68465127092a5d26e2a46c3be4a3dcbadf32e3a0657792a8b11e7f2249b0fe1b4b29d6a8611e4458fe47cd48996f7b9de8188ed0cfb6f995fac9)
(k 8 12 0x1841fa7b32bec9288f8e8459fcfa0d67dd141de5f134743dc8dfaf1059469214146a1f44d5bf1d928654c9191fc3da340f63a4e8a59dc9eaaa7b469643191f46dde46a261b6322648b1ec8d919f5aa27b4922a368fb23c338f6792666a6526e78847c566a8913a37c79c4d1d47811e26df6a98e8d965fac90656487d9b4978c89d7087b1dc8a9646f8d4455f68c8892060a91ce47d115328909659291b551a22a8d2bedf22645de6919c69726691bedfacb)))))
(br 78
(br 97
(br 130
(k 7 14 0x23c96c44cb1ce99c94a28e3272a59fce252d394a8f70f24a8f42e9c2a91251163af1448355ff334ac208fb171652f4d0e17d9e22724e6b270947552225b9e471c74279531f7ba272314f35454c6d2328dee7da263545baa63ef924a8d9ce46dfeeb25a388b7234d3254e19c8d346c3da768ebdc1acdeeb5481c5133e9bc75a3d2f07)
(k 8 15 0x1350f797cc4929714cdee24a69da62e970e34c9c24764a3247115f7b87b8b899979966a25ce14ac8c24a8f4bdce2ab2370c1c0b28d3269a1ec78adc7e82ca34993269a759566a26440e4612f11b49452d14db4be53529a1fd02f105573a2e7eb264a1254b92d98a0675c44a28e791b244ba06e12723de4af92461a65a1f7313ae9639ceb47e0645d2f7896d9ccd4ca3ec3da5c8112ee112e70b252b0d1118f86d8b9f229b410a24ed3938a64659318bb8492be5f6222424894cd3488a06eb1338fa06f973b947b8235133913df60a25541b9449ef7919f2838e523e44bdd172470769828d54fb25e6323aff1ee91c1c3e83fbecc647c5d2e2a25bd348e81d7fc6d130f610d2e988ff2629aa4a7f44c5de2d5))
(br 91
(k 7 9 0xab414f723ef11228291b8989ca44a0a6c8eb7d5608942c2449612df44dce5545590e3dc741be7e3da471378b5420b171aae7898d520b1d7c955063449077cc14a0b950d70837c1424a91c15ee4160e853c5d6d3)
(k 8 14 0xd5098a251a928cafb08fa35130502cb54fb8fc8c41626384f38b9ee71a5c3291d434fd29e3bd12d53e50e0df82a2491995c210d7c8ff44b7cd340d3645c4952e36863384f73f24a474ca2ac8d4d049a2897d2e6aa69e24b9f247444d34973e4779fa78c8e4b0d2461f447eee333da3a7c93b92c14205f2368f948cdf3c4a79ec69a5c248cb48cf637a6cfad557b249192e4d8653e9f62647b9e6ff3e441cfa0c6224ab8525829350896aa0a435f2699ca911fe7c92f12f4bbf62679b843288a89869869ca829390e234bdd136a8ff44c28b55f29b5581967254a64278899c4de32c1479872a65f2d311248c799ee962466554b255ec7)))
(br 100
(br 74
(k 7 12 0xdf9e94527a692367d7f8d323448dc619c7a1fd0f4d84aec45dc625deec31459686faecfa0fa3cd76a91ef194549b50dfe47c9998e8aa2e45e36e30fa53d526abdd86132a91fe2bb117b975c30526e848e7262ef34cfa26c26e12df0976fb855638c4cb1c739a68d9ee819fc98a2a81a8c73a5e8b9ee97385870d)
(br 70
(k 8 13 0xf71eca89c60fb31225237b9fca88ff719ee9741c838f33e50e41c8bb8c878491913d2cd144c62aa29a4103453d9124b9f5fe34d1b0449fe2e97933485fee361aec8a8a31e65f349322046d30821be45f1b44567a1f315869a45466b090d2434f9ae9654362a36cc4e20f4989556d4245b54d3d9217cd142a985a284743662286310b67b152c83d23f45464ae87a309be5f1e622e2e9721a4da8a89be4faaf26a48c3fc5daa40e2a3c4e71353dcff233288f83897c8ca69438a91e3ea131716389b7c8ec1cef5d90d1e206a81434bb46e8a5526e7890d46eaa276df23a37e5ecf2367ba29941a8d203d8ba5cfa2c8ca1ee2c97d2f91b544ec73e54d24d4f139eb2102df39c739642fa24958f1449971746e8a4dd1346e3a2e217e8b1770c555efd)
(k 6 8 0x262c30f725d86434611dd5e710e321d761544c58ec3369714241b6630d246b6bf55e651e2368f74b94d38c259fb091fb131c6ff5d8713bd0d0f61b4fd919dc27a4625caec8d0d1ecf55e7d)))
(br 84
(br 114
(k 7 12 0xfd0ba04bc45fe4c974fd61a547392f7f9d6204265cebb131738994ba32c332e223ec25e5a7db0cb734df20bb3711eb72edc22648b9157fa36bb12b34dd6b726e4f63645dc6c3829f43291e1f5c62542c8ebaa92a554c45799482b8441e0a464aecfd1588a627e9c27d5d9192ec95b4d6e4c4eb2648a91f70a048fa0b1b5344c5ee97b8ca69055187d4cbfd868d)
(k 8 14 0x4bb1c78abc7193270b0c898b7789f685022c4c3d919409e271abd9611791c4ce70e78a93791abd761c34516e8ba36f111b97845255ee57b8d868d1ce38cd34389b1c29306f3e8da99638f746d1f07d7f8d2a329a7198e31dee3de367b0ca9961889a249c9952338c3294d1d226236591f4657591d5142c8ca47bada665adc8d9457987d2263a4fc8fbccf93c4df899c22273728a4de7f077589591f114e56747d1b2364489ba269af31377993f71a3f077faec88a0e07b739d7112a70719ccb7f818ccaf78d828cb34d78899c448bbdd231767bc6c1a9770771b0d1b05))
(k 8 13 0x3e47fc548fc8c1ea6af12261126d1fc32a15362867d226654143e62679b4d5ec71c6425ce4d47f44c5febad3369374bc32c5d077e8891b49520a698a2a248da54657f88984a1c848da4bc4f424ca911ce1be465c491cbcca1c46d4aabd1a3947fb8c9e9fa41dc723286426467fb9c7f89ebf626f11238b905899ce3960e4fb4cfabb0714b8a5c14a19fa7ba5c15f433f9faf126cfa18c7cc347291f7ba6c7d9e28bbf4ca4a8a687d2bcfd78c5c7ebdc8f06d72c7d07698f11c7152631b4248d87f535ca0d4979947d7892b170d31f62b1f247071357d87d2d68924497a690947e4683bdd1ac3)))))))
(br 101
(br 82
(br 62
(br 100
(k 6 9 0x13ea921ef923645d1d7eb7c8e9faf7123778f93fc46b7e3ac11ee7c854c963a18487a463cd2e8ebbdaa6091348d0f12b5067b17495faaf)
(k 8 14 0x11b11b355035ba2ca30f9395aa7eabc33dfa45cef41d3a39498bbd2f41daa60899cfc8ac5caf718e323b150befd3958e20e85b7d2f28a7187ed163aaf1024791d3287ed160e3bc40c751371adc3c913474f354b1c42e7e9799e6f9dec196a5c12f59a093d2b32138531aa91b38cc73065a1c6af2dcc72c271b062a0c385a5c2768bb952e779f2b70811e9ca8d6a8c34b5315345b8c32bee5ac9aa42531a698b0aec77099f2318e53d8684c5c9694d98cedfb0f1865488d578f917360bbca91e6c78a8f348ca0a8b1722e91b1dfa45cf76abec42d0743d2e38c8f11adf1be38e1e2a5ee976187db7ce512e92aa4135028d5790f1ca9d2b6f711d7bb8c475134bb1c1e9071b1161e5ee2355e63917242f74bd156f05))
(br 68
(k 8 12 0x27b0f1eedf0ce87867d553147ce647c6ac3d16b705bc153a30c6ac3c3dd6e57c159a72841addfa7910f5490f8b83de9a210618c89d9188182c5c084b6df57838ceeaf23cdf11e7b99d868d13a3fd1d13af73028a9befd57b244796723d864141ddc29d06a929413bc84b84cacd1fe338c247ce6408a2b346a1ec1a68acd06110c143fe87159ca349aa268793f44e2e7ba463cd8efd57bec8b91b778876f91d0ee633f5ee414a91529d0e649439b7ddf1d10e0f2fb3ba3429a126f88b9cc777d91efd5788f2744892147bdc6a8b25063a7e891308a67311e35a3a47c7e9ace62cabd6e3fc3b9313ec9b3d0c692a741868245e327cc749f90f98865505f66fbf58eab)
(br 50
(br 71
(k 8 15 0xb723af71fa67c4cad9c30b1395783bd5e7b9847b8f35ba2d2e45d064bd8660c646f9868f982116b72341cdbec1265ee63c14608e115f3b44c9a982e34b933469be42c9abf4f961c3c56d354e9460db3d2751d1befd578ef3dcdf609253f552c925a7e99a0da8d1033d47443902fd025abd0236c94c2414408db3d4c8278c6751b4816faac20acd638ff45c82a6a7344d0b3852f22e8fbcd5e3e41b51b0560986fb)
(k 8 14 0x7eb044bb0c4b5deb712e6396e2dd3547491a2e64bf55e3f4c36f9dc4098e304c34b881305be6793223b0927a4ba5a993344696ec325e8ea3687b7cee1829d4b4368813264b1d1866a8813850592b34b3550cf2b90e1f8f61ef2f3fc61b7cc72381aabcc11223060a61a468d061578a34eb248483d90ce35788bbdd86970f36390931dfe3fd1b7799eab3b884bbccf12561982df12e305de4d51b2adbe679fe3541d0c778f725d0f5b9fe618b70ef64abc2455f0f09d848c24395e4caac4258212d5e973b9ac439255b81850ec71cd566498649440e3ab7304c341c7c548976090e3f463b04cf3bcdf0fd519358994b798ef3de6655e460d65e61abceefb))
(br 38
(br 65
(k 7 11 0x23c9d21c70a8c729f24fe3a1cd9e3edee235be77b047c883a2d3e069239524dc3d2e25c8ea0a4cbe5bec32321a6124c8d5459191df238d91d1c7092ac9981a0a2152d04522d638ec64c3414997b854c6c8baac8108b34b547cb361eb7)
(k 8 14 0xdf040a2d6e185be8d0d24282ca2c459a43d9856e548349ec7561a5c308475b86d19d0a4690e40cff21cf76faac368614389b42887a2c8db044fb0c339161cc3d1a8a1c15be299051ff15205f6af4688d31c9d38cef22607c8616dc622c8139abc15e8d7b8f76a9366fb0d2e25c8d1de678d6b39fe6113a535544550a994c48c90e0d2c1469defb559dc0eec182840abcc110271c3cc21cc5b8cee5618733e50f22a4555e2f7d819830a2e2f399053bde646461265c6af11d859ca414e54d9de46b04348a921481309193cc7345932b710b1049b8784d91a85c3dc67c9bec34b91d584990ef3091ad527a8e9ee38cda7db043995e6f8dac322aa9648670a31babc318ce0d6b740871abd0e4b4319471926c3cd5eb7384ee610e15786d1d62a6aa641054681b7d568f))
(br 65
(k 7 10 0x2a46f9748ea749d93a1921d495fa7c93f3dd1733e3a1ef1d6fb042331d3f50f14e2e0e34ba32fd12e4899f1d23a85a46cd8491f236ef43c87b54cf23d16b700d52ee3878735b89713b0f7b9053e4fd1257ea75bec3)
(k 8 14 0x1d46d15e61a5cb710e5baac3258616cc2185562dc79a5cc318627592469563517cac1e87510ab731c36984c14b857b34fb0af059b5562bd1a61c643dd922dc2ba2c611ec85a2ec34b8ef2dc668da6155b8c1b51623b193f49d3bd82274751fa6a9b55e28c98a4cf919221dfa458c266abc64b0c6695587adcf23bc7198e47bf434a7440833478734e8353349d475c6af0396f88bbf5eec34b88b0215053a2b9fe4788ba2daa71abc7b81f38d5e6fb0d1a0d47f92f7ba4687c24728af5b9de8a9352dca0bbe3a66c5c60915a69aa4693a66bec79a2e878637b8973271d77c9556771fa474fd608ff494c325a21442b1d6f0f324f21028b1ca275eec3468fd10a9d1847e9096691e4690f10a8b4eadca920a7b87538d054961e97b0d2e04eadcc7aac245548a30bdc79a06878451418e985ef2523a3fd8edf235569b))))))
(br 84
(br 102
(k 8 13 0x88b1c8895e619940c77c98c2058e8db861e18e325547cb0cfb3aa0c11d022051522e7d9ee651c6225148996e657c8638d42c914a99236395523e5a4ea8a7d995c248c329c715113454747783eb1df27d9c63ccc73ee232d464ea971418a8450c7489a43ecda1bd2e81282204aa9c49b63be4ca2e93a55414f969c5f24db1cb745ceaab07d968fd2462bdc248e3a7c996aa4b4f908f4b89fc6512839f265a28f312ec31f64792e30dc63fe2e8cabcab8aa346f88dab8ff46dee8b9072270f37d2e1bd4745c9b08da6bdca295587a2e97579712744baad455b8591ee6f9f67124a8f9f6831134b96e4fa567d63846b8d171123e92ef73ecdf11f63913878c77bbe51f05)
(k 8 14 0x3dc5452e8d9ee8911278adc4462a1546fce445e22e147512af2361127f1e29727d86113451ef112647b9fee3579f47083eabcb71fe6488338d34f619446abc61b851247457bdd171870f10fb4c4d2e0fa61a0c63a5e0e9d1022ac55addc264830cca559a45d0fa329e2751232169187d87d55454b9567db842bcf61a4929f52e47a0ec94e837cca45cfb21e8bb853147512af16e7b9bec311270a3a50485a2f450f112c74e1328879e28eabcb73862a7d46bf445e0a06b1b8793a5588d29e7cbdc3fa0a43d06b71177b875414b6a62708fa82a761e97618ab1c21c4d2971fa4c5564e9f6750a2b0d134ba0a91905719f48b8973291111e5544882a2f45262979eee33ea355ee5))
(br 87
(br 78
(br 75
(k 8 11 0x136453948d06b1cd1e4d9d4369323f4810ab3c91498a3a8d3b8398f6454d934193350d669228e1445ca37c6b3ee0a8926a8895523532264df30cfb3a887a6497a2ec36a8abb7d2343e0a7110221ac944499228c913691c44fb0b64d9dcea43c87915ca1dd171318596f0f1c69983d90e4679bbdaa0ef0b2dc899ee9b3ce0a7d12321a72c44d221669828df0e247c5d0f1ddc20dc39b7cc31151a10c3b8ab1cc4badc3455c153265)
(k 7 12 0xf1234fb45ca59e23350e7e9f4298fa9b2625585b296c9414ab26c9e23cab2648d399b461897875298951a484f21e466a360a7284d8813bb24829e4355e2710a6394e24da349a14c34835408990ccaa48d36c93e8fb3249907a1c59a7e9cb23329ec4691737c8bbec9ac8d0f3c48e9bf257e843a649aa1eab0ee3ee7239a35ca3c4b745c618619e4d6479be335f61168a3c4793ed360a89))
(k 8 14 0x1d4ab22e55a447d8fa15490a3c64915268ef1c677c8ccb0d21677887c25312623bd349a1dc879e484b24e5414e26d2a228cf2246793b87f3bd3f48d9226d213bd0b789ca45c72c2c98bbd2e7d6aa6421a433b8631ee8ba3c4ba62242698aa1a772682988b349ca251e46d3888b849246513b8f4439e4553c4fa43c9b0afc4e1e77185221dc9b0d27118479937150619c4d2971e27c84d26d2e7d21e3989b1f6896f9234ac61b55354752e45c8f43c87c351b3ee2afd6483a88e9166a7da5c77a6a8ba3b1511e1de1e989f68f8998692d2230f3eb942291637d0d08b33268559a43aa647d9be435ee8da1e4adfe4d3b91f3ec1173b8695d7fa36692a28dc74e21ee351567fbed122968fb94df0ff39bdca347c15828d))
(br 91
(k 8 14 0x973c43a90646875788651026f4ba6c10e47cccc2282651d4deab1123e845bc5363dc7c9bd568bb548391230d031e6cd91830d9af70f6e5878cd1c641def0511e9188948d0370884b853608999bdd9a26c4da46e541d8689c3cf226c48891b34f61ed128b0a29a9ee20b2326b3187b0c99789251c46a90e8b92221447ce322b5612895583ddab0f041dca693890f44a0ae1091a2ce27892344a0acd1fa871c26a8651e2879ca869a4674144745a6c0e24cbc4e5978792620cae5aa9c48913659879032261a65670c3d1ec32227e9096aa1a2fe77c351d136d51c261b964638466c465a31cf72470f829f52e9d)
(k 7 12 0x991061f6f764a74619164f837c15fe4ba344289a8f93dd36d54c8389b488b05222651d45c6537c4790e79bfd1a0fec91921947bc14d2ff10660889b1d12911be1fc9f37dfa434c17791a8724637d12224e520a9937d8ee11921fa6ac258e1647eb1cc16fa6d3a1f6971f6385f235491be4f14b519388674da459aab)))))
(br 119
(br 74
(br 94
(br 87
(k 8 12 0x1aa7e97c60acaa088934bec449fa51982e73ac4e891a2f31455e21fc4797c9d9fe8ca12c1739d65b1123f444cc6820ef15224eb264d2479170d3316ab4c4c5ce1dd4645de61025f478536a9d6ab1fa45c777987522a81098c5c7a71139519e6610a33fa64be0ce438ee997588d99cb2bec7d93138bf4398d230a651204939954711f66121a96a2a389f47da330960a3406b0b926861cc7da1a84b044c4c23eb54ce256ff22f33275e61cd1e97)
(k 8 15 0x3ac3fa4c4ed828b91e970fd12d4cb24fe424c10733fa647b418831ecf34baec244fb0975d9dde63847f9c2970d2eb4284b8dc85479aaab0de53e320decf78a4a29496a2a777d94f13392a1a8a9f42185f919bd174b8469c47ebc4399e26111e4b5159b9258d91b78a94738388dc990e6611f4ee83867cdd333c4d54ba6e62454fb22aab0be8d03ba06667ba5dc20bf3345d1b11b789327d89bc5cfb11f3346c547391b20e4dd2e7da787739c60a5e664bc3791ec144479a2297a5df72d7f8d32475d21a4352d444fb4f03b9a5a61cc33a04ab4bc95d619445d1a8fb9c86bec699cf411632ace797a6a8384ba3483a3ee71a5fe54c9785cb41ba9a49616558c12ac79a3e812c70742ea60fe25e972f42d2b47dfe8dc6612a3))
(br 93
(k 7 12 0x98a34989ce4d612c121221e8ba3499325830d23639e3287a6a19c7397955c24a19ce4192f3b8b8a0c25251fe46b047d1e2df0ce9e87f73a646fa6e45e8afd08d738814b8e7419d63ccdf2655687d362aa514646e2e7984ba8c50e2efd20c793cd4a4944b9ec67a129f649f2cd)
(k 8 13 0x971b48493a69c342248725df60de1e91a3637ca0a8c7ea3c45cf32286947a5d4a24c959e6977c9191c291a8c998fb9688791bcc534978a9398ca2e8db7c2188bd064648de6fd4692514a8b9313e61e05b3719c8cc5d3991a34328348f2a58bbc4338433e9164cdbe79a5daacd07da2f0d46a123a93526246c35321dc34c9799bfdaa5349706b468f29f1364cd0946d3e39d1951bf473a5a4f896ccd2e1cc832323291aa384a63155294d4f47cc34888e32227373bf425c7a3f632329be4cb5447d173088acd523262a2c451b7e9233fcb2cc49ac25458692b0fb1943c8fa63236aa355ec1)))
(br 77
(br 94
(br 62
(k 8 14 0x12d1462dcf341e5a4921a788a941c4bcb7a6a5c922bd0d086cbe5b4f8882a65b1119e9929696b04cd32d54919196693342499bc4e78e9928516e1fc51906c196a9484851b05fe8e88123b37918972aeff1337fb4de643caf34ceb3fd1d889233c484a82e71e62b74d84a5e5f1508351860b255e23a8f6996e738af28cd348cf34cd0b4b93f39d0f27e848819992b1470b96a1e973ecc91528eb4ea622ae771899a8c99995152232d43c4bb261b2527e7b93d0911a52e60ccc8c8737d93f9192369c5428bdd464fc9192f330e64ba47153dd5ed5)
(br 125
(k 7 13 0x3d88f52a5cb18e687aac79b4c670e6235a624d332664a4c49fa2a9bcd43dc8dfa263233fd821157fd5de673abc18c289bd1e10d3342d1f48d2f1fe4452f98a46653b89fc2c34ccd1f4393747d2f739233fc430332f1fe3feae9fa130b4b88d425eea3)
(k 8 14 0x2444c52e758811654648da71511e468fd206aa6512e9899a48b545291f2de6a04d46add2f3ccc18a86712e3dc40a5eaa4752f8aa8c4e9e2478329a471244c1aa8973ad318aadc046979184b9348ea7546d537ccc23c4c6468ca24aa91e814b8eb23a66a054633cd3275520d6971c6f73ad562dce72bd4b3ad3326e4e9524289d2a63ad30b77591e47d235784390b237baaca62ac8114a85106304659b88955cc4699024ecf354d5673c7c47d5651a5b0d30c94969a62dcd32228aabcd656487cec96bc44ce6a8abfe3e304891e2eb3fe1a244cf067268f132982a343c6a9151948946925648d5455ceaf22a4dcca7f9156a9e2d398a644e89354d3334cb20b30f3fe6239c328813cc6e972bcf743c64a1ed312e649a632ccd1e45485c952f1cea38f857c3d3b23b1f3fc47d467bcbe1b09)))
(k 8 14 0x1ec47a5c7091d798f16aa74529aa475be8687b25c4ce16df24a8ea461eca2a24974351afd097266756f9fa919e6cd24642cee8889992e799f44ad2edf46890c7d334cb555ec924a3e8f11e3258e892c8dfa2664753f91a2c476467d23edf12b7384bccd3b788972663ecc53b91a75aa48c11a97aaa4aa2c74f908d919318eb54308fa48c469c4df8e90d0ae65455c248c29c3df222a86c8d1d6aa44185122043cc950f3284dd02970f31929a92c3cb2a566932b71920e755324ca246654266a26b318a89711b3126a535f2115923ecdf4251b0d4e90f192879947d26b2326a98825d474d2adff155288f9f443499919458c899c64df52cec99a1a4851f46446bed46ff07d7d89752887265a648cd3264df455560c723146992ac7b946fb46819d32af64cc5aac1))
(k 8 14 0x51956a51194250f4d41f543a69fa98c54418517393778917425571d52aec9995e4d612c10d24754ac91190b2c952846a955ecd16e4fcf75591b1fcab5290f3f49896e7eb9c49aad5ebd12e8e88a956a55b8fd35484885a65aaaf1334adce456328b87bcd61e3dd9285a9582212c15d8a314179a3aaf6688322ebb2628a90745d338c91d09eff73a8d0f0f77093f3dca6ab2647888a8fa8d878c14947fa65357390f55abd7a8f)))
(br 71
(br 94
(br 85
(k 7 11 0x36d1c52cae8b21e4ccee43bfc42adc2244555e297d854a6b310a399bfc14b3560c4d16e7042b85f6379167f827953250e127bec8e92f7fa7e8b44843c74ff608371467ea4a8b52bdc2de3a4593b66887232a19a51d7f87f90a8b43d4b17)
(br 87
(k 7 11 0x504408d2a513244c7ec3cf7529947f9123dd053e98622ac11b416a62890be28887609f4448c651c5933b0e1e8d24a4848891599a3488a2a6092f0e67721ccb0fab89a9319f9958e27632a2478a95eefb116a68892aafd132d5133259891d1f50f2648ea1f2544d4a1ee85a26909cc52a174b43c4d4ca4cce5820739dbf445a9697bfcb195999a970f05b97a7699c4e2ae7)
(k 8 15 0xa7bf49b18292a62899fe1ee71f664892b2492a2afb1f59a41c82a2a998988ab247d70898c94c342c7d917474ca87bc4969258c9c23852d456be46c7d41d0b0e699a59172269910a4593b258788bcc5f6c922ea78fd183254b6623dd0b8e9194d626e752b1c4bca64151720a46c1e2623482c1dfebb11b4181fe0f132960a2949aa2a993dde25fc9cc4c39ccc4d9256093b0303e4d91952bddce70adc469c2116c91c28305f709bc52a62fb638528dec91831722e8c91145d8210d46d5e2afb7f94b216831bcff2828ba3a968a9a0e4b1910646e4a3854126cdec983899bfc29f1d2888b7fc1c8a86aa447d8eb047d9fea7a165448b8b83049a8b8e8653045b3ea95cea3)))
(br 96
(k 8 14 0xf932416a1eaf0f764a7442e2239c3ac753a10e83a8c43aac26e229a92a8e90f84abd1afd2227c89ac3d565ba3226c0f4611f61eaf28cb745c7cbed1ae50ff6489d4393618426b0921dfe8b93d1a4888d5d90322637a756e40c2351373a1e872268ea455625c90c245b91342c53643094551a9288d25532e709785a2a1e66a8c9330c6992970953c9546c3d5ed52625361e9a8af40c9aa0f25046a8dcf1710b9291a186659ac3c468fa494db196a8fb325192da739f27d27a45e922da4d729f24aa362a1ff0f4d4978afbfe9a2566a50d2f7cc565a1551513c6d29b0b2321961e7da4a55cbc234951661f357e91309a8398e9708b9ee972c84d55c649994d7fa0e638f78bb244f4da1d43dcfe6d3e48d2693b1fb4f297254ccc30eab72ad172cb9e3aa5)
(br 91
(k 7 10 0x22f13264838d518e83d7c6384f61a5e0a46d057888e9f499206475213eb5482a66c373a74224fe4b87f25ce52be322ac476130315692bdd0b7393a2bf1b2bce7618426164b60e5349fc162e971ee3de3a8993261b9d8ea5)
(br 93
(k 6 10 0x22487a769f0e2838fa9512a4b502438de15f64a346f4f8972355625d5ecd22a1947f10e4f91583a34fd6aa646388dc1e0a7084e62f0541dfea9)
(k 8 13 0x3dc43aac88a5c368975590e952744a9124b8fd4461e225ee8d272455e66a88cc951b7b8ab257253fe1ea50e21ad2a2672f5293e223050f297b34d5878cd4649a8636aa94a97bb243ec36a4c994e915494f30d23ea168e90f44d0b474caf109acadfa8ea664665ee752829932e11f47c8f68392e9d28a8992570bf48da5a4b9457d9ce8b91b44d0719325828494b6f125c87bedfaa51061a52e27efb1067d8284bcc31713ec69f452bed2d0f658e0a8b8309ee5f2564b3552c712e2341a4c6978790f668446630f39c288b239c4952b398eb0f31a5d3a39c2748339c1c4ae2e8394d13aa5a56fd414c973c3ca389794487c948d73abc40a5e8e885c3c4cbec7eb9cca22b2f4b47c87a4ec9592c722a475337f8ac98d192570b29a9aa16fd1ce8b8759ac950587a2651c1fa2ec783a5d4ac3)))))
(br 74
(br 87
(k 8 14 0x8c92eff17a48c977b98e1e53f7d9c4888e148c4954170a230f6688a9bc91a7670bed7a5d90f3ed1539c32b85352347d9ce4690d4648d448fb39e2abd38bf47e9ce8a9e23fc7fc557a3ec8a8fb9bbfd9aa321e39d8639d8e07961bec7d18e8aa0ae75284494afb226f124a9ea2ae721e3dcbe185128d5ea6482a1e2752e2944cc3c4cbfd7615c7fa942361f232861ae1e7fa1a97668f75eb541aa1a3e43c8fe992949d9febd7d8c31f6ff0cf0f4b81c4fa8cb54499aa1d459529874cbf42e32d2d8871e8cabd738e72f4a28798c8fd8790f968318a8c27d1438a91139dfa84bec28a357f9ee91c351ac1)
(br 99
(k 7 13 0x3244fb3437885cfd9a97976bd30c41cfd3e8990e21ad07a78ff05618c325d150b2418873e92f0570891c449701bc452f3d926439e6c966aa4708bd13645b24f139c61a5c9f3d8f33c8709198b97c9f518fb19482b24f11e53222649b9c879e4c910b2fa5c359f66497a969fd82a5)
(k 8 13 0x3fc50438c45fe970a3495c24da7c3dd0e1fee751af445d073f88b9bc9abdd078491545cf739c8ac65fec11ce16e1e3dc92a6470bf4fe1ef070aac461e7fa0e7b4b8f70fa45d1b415190b7234b5ee7f1fe2e841c3c0bd0d821822cc3c7f3d8849ee7b83a5d4a0734b8fd3ec31fa454fd24a518d5438554cced4a1063b899246fd3fa961222e519fc1e692a2e7f52c1c15a0e21d171f4f70f4b91511a7d25b2b4349aa22305073cd4a55a1c235465e42fbcca30fd4a977f848dab0910e7e9535ad1b84c3c4b87f64a0a619fa132c333496a770946c1c8a864c46a21ab098cbfd3ebb)))
(br 68
(br 91
(k 8 11 0x465ef5d0457bcd50d11157b9c1fcaf619417eaa434865609ce4d484b9c4cbc61a24653d1b3788ef708e9187373abe0a9d22e0fe9d7b87d4dd761cf4d186a6a362a2672522e829e43fa0c2ea349286b8baae3a213311f46387d4693b535ce41956bb7ea948e919519074d9861375d92f1fe328d0ee7b85d9acfeab09ac75238487399a4ae7528732ba3fa730514f7b8f73f946ab0fe1fcfa40cde51b9c4da5d3ad52262963246c48c74a58281f4fe7ba94428de9b739c24bc4fd766f13f8b9fc09f1d37a1af7558489bc8ebdc4ca6648dee8d414a093f928737ba16898514c46f99b9d5ebd)
(br 87
(k 7 11 0xfd1fa26a731fa8c9157da8d4a72b1c3f93520b112172546cf14eb0c3ec46bccce0fb63a9546cd0abbece2234549ce8a89b9dbec8c8f74cd5646846c55352fb25465f6717e9410fd1c4ca1a536fb22a55515434d2828fa8d21a07a9b8aa0ae74caf4739324266a3de3a86899286750fa2ad328d3edca0e6691ee8c9bc8e8fb7f89b87aac32b9c3490f7287d3a83ec3c98bece78aa357ac1)
(k 8 13 0x9890e70bdc52bfc3e9097384b9ced53947da35197f848d36489fd0f05343b9ca2843a35caff55b044e8e71fccd3d8355167f061175ee83a7d4ac31ee3f8929fc3f93670bdc43bfcf355af49994654a3287887a96124c8265fea34b86aa34ab3252f08dab84b3b8c92350e2652f0f137828fd4b91964891c24c92a49911b6ab0ccd46c1d3e2441fdfea31929f2a455af413d3f23843b551a54846c54d54d48ac74a693183a4b093f89929e8b20e98c247d7ea95cebb12e335525343fc7445525668a38eb24e73ec7d8b616c8eb9d76fd3954a1fa3ecca9b09e932ec2ed327d88aa2d1d26d1b21d92a55e982c7)))
(br 91
(k 7 11 0x137464aea6b230c346b94379073eb546a8f92129757a5e2f64f10599a5c4b89748dee4fe0e97b544bb04de9d10a474e7266f71023050a3ccfcbe30e5e31d3e0fc4f25cfaa518e47686988a3214f70fd324bcfa464245cf034cc53d233d982f737897955266468120a7d1314c8fa99a355ebd)
(br 94
(k 8 12 0x2648acccfb2ac41d46608f10dea7aad433fbdc429f63dca96190308e3bcbc458fb0720641ca22047b8e9bca79f64cbfd46e70fe2949fa8c98a650708641d4a7d648594fc7e9468884709e7d83aa50607e990da3f9ed070e20fb0f1065f1fcf643c5f4c90aa91f627a5ea332b1c369ee1bc2ca442f8f14592531c8ab9cf77d9c5fa266ff1163e91ae72adaa3fd3717d46234fb11a19cca3ea4b0f31c468fb3fe2a32a0ae720af74c86f2444dd217d915878e54d5ee8d31d82af)
(k 8 13 0x970919c53a87abc7e8709ec991c2851f682a74a18a31053db24fa28cfd7db3552c710f82897b341fd2f669ca3e9cf113d88719c638fb66b84e77e8fd4c8e712f0f18eb1c1c7fb54879073b897b9cf73fa654ac32621bce57f8a5a7419e46d5395ee4c88d2aa4ea1cc75192347446546871564260e4d47d232d52122ae671d395fe55d4d87a5c7281fc3d074b9234759248df6c7528d526455e1e395f61f521395194351d7ba355ec1))))))))))))
(br 134
(br 95
(br 80
(br 106
(br 72
(br 124
(k 7 12 0x13125630cff9ca46fd0d33fd8698cb49d8fb4d48789869c4c9561c3c9889cd3e262ab0b2dd133f5871b1313aa5224e6e82a9a0f2949634a6925f0f2b5bbcb59a69509b2af03137d839a865f3bc55c8c956f83a8df3711bc0c4c4b8757ea55862bc1fb4c359267d1fd4f27)
(k 8 14 0x3bc2f822cf4fb595c43f50714a34938ef8e9d49a8efb8974938e59e8cb246ef8e944778a6a2eff3ee664cd238d9ce4b51b7e8c125f130fa73c750781842bbc29dca1edce3f4797dd3437d0b40c9e5bc8cc98fa38e2e6f97d1fa511bf717db043fdcb0793d24968e73ec7392a7b25e9a3fc7da2eef37c28c4d0560ce4254fe17c7944dbe535037387183c9d495a6c9dfa37c6fa6693da44de4e6fc8c69c1ddf292164b52729d17729ce44c72cb50f07190ea20d6df609172db4d72a5b2725ed37d88ea270f1132ac6c6046e898f61fdce1935d94c9c458d30fa9b1bc8bb885f4accc4dcb5de1567dd344cc76858426fdc4a5a4e8d9a63966622dbe5112e93a1e58dbe69ca5fb31))
(br 142
(k 7 11 0x2328925cc126e4dd13698a6a9d3793882a32c125d2310f0781b940739395f4d82a0e42d5124b0716f2381b9c9b87f21e4e4d45a4eb33859212a29724a97afec150c58e930781bb44e55e4ed531a67d2bc8b879515a53112e3987e662bc9da7299a1e360fa9b266a196683a1d1b0f61ed0743b4c3d9174b87543abe4eef)
(br 152
(k 8 13 0x2428b1cac121e1fa61458e30ca634ba1cb592b49df645a2e304ef1df27999cc4587db9451dca7f1f22d48ba3c3cc94388d9d424ce6c90a3c9df67eb94fb1321e3e4e66f9da0c6ed0b8d2df32d34d2e38c2cb7cc945b0c0d68b4687b2263064e99b243b68e1cdfee5328d30df609164bb2444c7f0bb94fa132550f993cb4e512796a46729fe979da999cc188762f9de973aa6c46855c961e8f6ef12a46be4ff879273fc4584f469322647b21c2798cfaef64830666ff728e337cff0aae710b9b92b93a8e7fa1ef90b3438973b9363f88d45c7f3dbbc85bb4eaaf)
(br 62
(k 7 13 0x64a1e90bbc779f23bc9711a7b3b492a1ef93a8a18f6ef39c21ddeb3649237287f0ca3193c739deaf0862bcaa4b9d43e4d637a7c48e9265a4ae54dc9c13440c75a88f5da5443ab7dfa8d90f3f492a7a4ba53277cb0c69ad20a21cd934919329608af3a87f193491db0f3964629347073a4a7ac924e58440e567b0f7cc4c7e905938e54cc7c9ca99c9e9214793bbce78c93704f77d3477c1e42ff)
(br 172
(k 7 14 0xe543c4e61e8dbe4599161fc31c7b3985f3e47b3f8b54b90a750733c90a9f93876a46fb41d0544dca9b29a3e4878794310ed30d3225f67393a0612a97bec9924e439de4d8e569a064c8b52eff04c994ab8f70f0f621d664b9d5de105fe0b44a9030f0879ca3622727929be769d5f272abc598532543acb5f23ec32849ad4eaf92a89b9a6852bddac3)
(k 8 12 0x8524f393f4ed39469872d264e42e726193b414fd3b6a37709a184793a8af0c2ff72981099448f24d5a8ed394991ca39bfc5b9a6c342d3427ce54d864bbd5e0854fbbc28b95fec1135878c925a6992e899d53626443e72b57fa361dab56182661e95174325399395d87a36969d55ef92321ff519c83f9be9b30c43a0aaf59843a26ef226fb1ca3f53993a32ff6092f3f51b017b7ca39ff49b8cb5354947f96b938536184bf22752355f397c8c939419672f9484609921f29f246e53264e9b2722cc64b05de828c943d257cabc719f224ef99cb0c9c90a49e0e1f6e510ec96089ba93277cbff0255))))))
(br 114
(br 96
(k 7 12 0x13741c91c0c1363a7f922899452866593389a6f51055999f721584c0a264de3b3946c142a27d228eb0a27d4687221c4690f078e8610c2391f662ed0be7f9fa3fd2a53c8704a9bdfe439fb3324e26cc6fb29a8ec5d1a4748727693a2efb13641d4346a5eff3f4fac9)
(br 126
(k 6 10 0x26a9a47cbd2329a8bc24a6bfc919174269a98ac43d93d53487ad25996f83d24b7a7b319789ec1e2e11acb21e3ed33989ed0921646e1)
(br 66
(k 7 13 0xb704ac260e928759bd6e732da29e0e928cb29258c254f11f50d27a8c94a7819fe8bc7440e663e9136591d16e8c87d93bae362bb1d49e0f05242a4a4624ecb8988748c8793793c1e3a24f074948ec65217592f40ca71239d94393a5e95c1c99a06cb44e12ed29a48dd629afb659239292334c4bd2b76c3c95bac4956e4f90e16d4f278391d2df3349636e1)
(k 8 13 0x236731d624ce72726c849d6768733fd05116e147692184bb53924ac90e75937391363adda69c94399337588d22e093093b6924d1d62c61295838eb1dad31d64ba8ee106d81a6e4a8f2261fe4e8b88d8290941489a32a19074dc749125e063ec9bc0d17093070e640c7f92c9c977691749c93a2e91a0e4bd2efb70b2c1fcd349c97768e13b41ce6f7526e5391b4d26683ce47093b28f1d83c95d62c4a4d353910325196205339c9da0ab4ed4421c7e4b1d25e06b7))))
(br 74
(br 112
(k 8 13 0x769cc15d224b974135929592f2523645c43d2f072e8970f23692e7527cc992a3c3a8f64890f3c55e6391641c17662839b421e4e7b3990f27cc90ea3d9925d4bb2c324da3c88f1ecb27687b24c3992e8d8f2579d484b264a51caf22cc90f6378573c4f9baa44badf20e1cdf23f8439d52e2aa53156439265d2341dea2469d5be0ea1d6da6d0ba97478f122e7349c61a5cdf22ca48a4d4e6a9997598c3cf6fd2621fe4e15e7f21c7b1e898a0e939fcc73a8fb1ec8b6493e9915621cc3114187354399e7b109619231d7290993d98735438f61e3f441d1b2e8e6872ad09488a990c699ec2d8e683baccf25d3e85)
(br 72
(k 6 10 0x41c7787b658e43d861c2c750ba7b1cc14609be1ec16cf621dbe478e4ea51c3ac2c55182424f69f02b37c9a872e956f920a0baef65839bbc7f10e556f91e21c9f057439094fbbd82c9)
(br 117
(k 7 10 0xa70ab052668490b4dd0f92a3c76962618bb27c552ae6f428879765311b2b34cf70711a49c3d9fe1e1bcab1ed3e1ec630e73f8f653c9576990f64687b4f84f974a2a660a2647b21e877cb044c9052c8298ba3bc14991ed7630c439fc76c64ef0c210a34eadf)
(br 97
(k 6 14 0x43d1e42caf65a0642dbe4691642bb4ff256e707b878e737cea4592e4fbf4d321e2bc3ab7e16174991ee4e1742e9330f11e58d1b579d49f7e84ba3da6f9)
(k 8 15 0xdf3e5470e6fd1236f84b4c9827e8c146df30f1ce779f237d82c9252265f2304992584b8fecb3f4993a8ed3c529415761277cb0498b7d927d0494c902768452c4ed12699878851ec994f86d1164bbbc26482249fc8d64907292df3e40c687a4c9f7c8d33d974928e34291e65ac47693b7ca348b9f22af4d6f91e3ecf61fcef1ed170927ca3582c93984ba049923438d322968ddb51f7c91a76c3c48dbe1fc731ec9777925205f281b250f0912e1a6c17c9968391621e5b34c8b07b4ca0ebb31cfa4d445be43db2c95aa669c1c47843a7cba3bcbb13f2764b04e6ff0fe10e754adf221c5d4b83acc47e9f625e4af94785f0da8d25c4ba1dbe5990f1765f0f21fcea23c739dabb36cc45d87531a4671be4b34c85d1de1ddf2991fe7c8e3212f95da3582af)))))
(br 90
(br 76
(k 7 13 0x18c6d1365f097579ec3b90e7f1540caf94391618cee4acf644c633f9c625c8122d864b0ee4b51b2dc556181d97c1ecda7f3ad361de0b502971ec2fa6c318f67f579d4439161dc6b22d863d87b13c838f28b1d5369f12ebb)
(k 8 14 0x14d1a64d97c939d669c94ed13682877438759870f2ed0244ca8b0c3f90e24c9b42d86579318994cea77b7c7c986144ed3d8591fc789da9b1f5621cc579644b07b878b297408f13b50e3c4ed10ef90813993637d0e0349b4b8fc6f89310a725790e7b3ab2c415d64da1207b75ac50507a3f842f929aed878b11f43f92e25cc32ca063a49c3ea5c3bce63d87335a053e37cc324a971f44e63a77a1c204b62a85310e5f108ef42d0313b052672992baceab711b4f9762930912e0a30f5144dc74f65908a83a7cbb7687330ced116619642f8e69f1d6bb4081cd3e5dc245b8d31cd3eeb3fcc35896916e9b0fba8a36c327246d62949daeb3fca99de6789b1d64dc1cf23ada60ee33de2871de78bae371d3aa142c89342497c3c24d363984b43c74af7689712eb706d2ca4c3e8650f24187a1df20be45093369453ec1))
(br 66
(br 118
(br 93
(k 5 6 0x991beb68993ec2441cf21cd0b60bac49cbe48ce6e1)
(k 8 13 0x9b0f643986b70797091384b7d1d23a55d0ec10eb25e1953670d247629ac137d072f93326d1d7785b9c32f89d9420894a8f6d899d64d447d45592a3298e89d2b2b734d865645ba0e3ca475170c945ba6a979894d55141c4a4f661d361254c84aa25264689b7c9bc1dc24d4545365443345182679861edd7091be75a0e949a6e195903102971c2525d694aa2b716e849092135743b045261ea2a060876593c1e3a591869584db0c67c4c8225c93c1ccb8e8872dc89c3c3fc1dc22ac2fb84358be3d8b741ce69b26aa3a3a39a1cf221c6188991d364113643d9e9196655d2783957515d71d13d3a4750f0c3789d687adda675182819a62ccc133c9295783996878e893c1c85a2cd36188390c8b116c350cd37084be930f14f0732c5bbbcd38490b304a2c1cd3266a3a0ea193385c95d69f))
(k 8 13 0x28edf0be30e0ee73fccf3044c9391ac731864cd4e898e6438d9376091b27d16eb2123ed024256227622bbcf12a3258e8eb10275cac759094d85d1097592e8120e8d43846a0e6b1cc9761c74b220a67a1c6f9f694a6c29a8a6fbac838d3789de4d8b7292c30de78c95d71d3a8fa9d113918919461248c61a929c9774d0c327e6b094c8ef0eac344cff5894d1f5270e61df0f2ed33092465243cc3c9d514a425eca1f689958a4c25639393725e7b8dd349ba4e037099790f2a76394c1c9aa9a2a6bb164910559de4b0fa893507aab94c8dc2fd))
(br 78
(br 58
(k 8 12 0x43208e4499549103b7e8839477ca6cabbae4a26c938994c919494c5fa47425cfa41d0f257688733de24749b3b47d7794d30c115314a68e0a69b10c939bc194a67f8ea572575adc7c92e678d302139adc8d37c7fbf47c94d758734b99e3b9b8c31be7ecc4f93ae261cc18d2ec31be578734b9a6f912ecf41c26d1f8ebae4a8f18e37cfe3bcfd3ec57c8cda14cdf30c22a1e0e7891e26ced67893937250b7769de7d974fd1fd2ecb)
(br 130
(k 6 11 0x1952a6618eb46d643791330ca71f56e659831d2723e68a08aa6adccb4e4c18e9da5924e7181924a551f5f2c90de1140d2925d44dbe0da39974455b8eb1f222cdd8291)
(k 8 13 0x4688a910634694d174f95b996235831d0ef7c9121f439b7c6f1fd82c90912987cadcaf10e912e889226f91228d6089116e4897444e12c106b289129c8fd605f2678f937c7360a3448dfa10eef60b24ab351f25396244cc17688f25ec1234175da23c7cb0613358790948d311be234df60a7213d46b049c9fa5da2be5223b51b042cb07cd25712e88d9cd15558e8b0b2c7cb7c51646fd1cf07135848849fc6f488f93ec8d4d877a346fa6af9438fac16499423cca564ac9156e1cc2e94b34c9722adcc17c8791f562408b74a42ba5e11e391e8631495bc748aed2c61e25240b7c218ef60839e45316f9543e89b6086f3991e6185145cab26a7ca1dbe579959325)))
(br 70
(k 8 13 0xaf10e8eb044c841d76492668a3685d9b48ba2657d15826506d579d4a48aea4427c25f22ec60b2484887308b25747d42522f9a2821e630f2ec28a44425f2c94e66a52470a12f917646549648891332313e48c1dc22445da6489c243be46df7cd141be4cc2646212ef265829c821f03097c828c244da64fb98cd4aa014d368aaf196c31deff0af130fa49dbe48be496a6e1fcf9a4b8457aa207aaf1f67330c91a2cc4eafd0aa6183f9342ee927b8384906f40c732ea456e3fc7fc9d033e5960db390924e5d70f049768af0bb134e5d6bb3e43ac8a49c70be4eb44cba916f8e10eb3a9fc368659d4aaaf0aa4e53e8b086898fa8da0ebb4c83bcdc8792c75a7cff2666f9717c9fe913b58305)
(k 8 12 0x8b23acb096c107adf34c69adc83982bb0f207a991c24c96f2507ac1879070ba930f64ba6576651be0f68b2bcdaa2997050da0f69b0f687076993f8e132c7d16e1cc7d26cf7250c6994b8b709f5b9325f1be6596e8711e3d8530b503474fe9b05f4b93651cbb2e92923a1fe0e9aa47511d687d664ae13c89721c4b842d2f258ea5687adda626c4bc3cbb08723c7ba3b7c21e4e54c4bc9e8ecb226859339787b25e4e514f144c516173320a91a264d8a66fc9e8e2672f87a655e75))))))))
(br 74
(br 112
(br 88
(k 8 14 0x3f437d342b8c1398fe639227e9f430cf631d327526665949609648d9ca28acbc88970673fb2c4b8628f928af4c847bfcef1ff0f3e525266879337d2668489b556087da2a7596c7f9ca94a2b37429948a8c11e915368314587b1b4670ba9722c8f2c8a68f925dfa13411de4f9608a44595e47a36728ff3ed0f608c11ca879fc8b7ecc45d4e587d24c28d0f645a123fe2a1db1527aa3c244293f270f694a4e98a6f0f8390749e363acff45c97a4e77c25331638789799a4efb60c6457a1e49ca2c5451d165dea257c953243c8b21e4595f151f6f965847915429162b2ca8aa6a599fe3622ecf11735048a4b618bc54aaa1687be5faf1)
(k 8 15 0xc713378c54732468ab7c919863fd8e45a2a44ccb4b8fb25d0711723455bea70678d925779f699acc8a86142d661bc43cb397bed0b57907538791f68ba0e9124e1fa7f95a9cf643c618d4769fa46de2b31ed1e18c899f6c9097c8cbe22dd644aac45d0651c30a0cfe0cc5f4bc753f51741d22b30c22e8897e91e598771e273958532aab348abdbe48c9b033544f6499643c86522c2c9e51221e571a5d6ab42af4488638784bb8c87a12631f61165673408f924e7ca2b0f4c8fb0631ec3ce5498719bc9b18ceb06314e6645a2ae51334ba4e49a2b0f468f93aca39797ca04339472b84d1e4a3984931fc977c8f6830199fc3fbe48c8651ea2a7ca0a5740a4475b943d8e69996f1fc97c9c2ea5ddec90839e5d624eeb3382ba0443984998ae7939845072614ba7d66c1))
(br 72
(br 88
(k 8 14 0x1aabd45c3b982378971dd0a3d8215669722e7722c2f4fa7b1166f15bbc305077d8fb7382b94c648ca831ed190ae9dacdde1749da4e2d226619d5f2424c149d0729dd63ac8ba3c89b2de27f2667887dc1c973d83d8e72725d036a84edf6650fa7d9cc6708219c7e6f22d829b1d6534a69867b45e0e2ec7f116849f72917717535824a4949948b9fee56a9e2d314e5e8f63e83d904ea17cbb1aae517ae30ea4c47af99686723c4a4b34ccaeef0b351456e30ee3219c89c5493be5e2fd)
(k 8 13 0x1bbe42ecba7c84d8cc77b8d02af08a444eb42416893bed09a4be502b31fa47857a3c408ba75b7cf132e220e7599d6df24f07829090c359a3c4169a43956df7c83fa05829d0bb2acdf1566f98237d772742caa22e27c871ee12b329c399be3e576ab778659bc939f661acc9d3f8ab1f2cb07d53b54839ec848cec14db243f6620befd8aa4648dbe1be85758ab1a673b5455916df23d5e214fb07319d0a47c6c75c1c9687524e7b7d8ef8b9ce43ce761a12fd0ae15cf610727464aa1ec3da2e577e9191fb273acc33fb7d66bd))
(br 96
(br 87
(k 8 12 0x9712e6324c44c89c55f244c43c9dde9882aad4993e430a05fe1fc8d24ef97d889c9d0b0fb938637fb8c18cc2eb37e56671d67794d1fe7ecbd321275526243bbdaa26aef1094cb8cfb468fd2ae3eaa6ef3ad620ab391472a8fab53ed0910f270c6977cc3c4251a21caa8c83bc14ff0c68591a877586321d110fe994a5fa2a685c444d4c64d62e8d2864b8ee4ce2eb11173fa65de1b479204969334f0e631a4695b7c8da5a91a9693c25f2bb2223fd029787ecc5aa0fa18498a1dff110b52a29cbfcab053ed1a28afd3fc16a3562e5)
(br 117
(k 8 12 0x2cc5997442496c95661069d19e9f5a8bb888b5466524d8a2acc4fad60a812560c27ca0a7326e85a8e1850e28e2bd160a9b5aa340c68326cce0cb0b3e50e19cde18c1961646a0c439ec1053654c7b2aa621546137d1a2c7398599d6a0dc5997c7b0762cd367791a671dd3e9911a2f8674d9471cc33a6d295a85f1fe7341d163f9451bc33916428fe3d97d3227c2f91a9918d298486726e83cac338af0f49d0b11e858f67faecfab1)
(k 8 13 0x195171de9921621e55515f2b527405aef5993246846992ef588fd46c5ac549599258c9df27d2564a45892987bf5c64d45353b45d66c908159ca4b9a5e94ac5de1fcb50ff27234d3166971642ee8e4b9a64f9714a45dcee0e1774d1796493e5dcec20ca64e730610ca2299c64a05661149921e815a8b2877cc248490e20a3e52e8d09f43df294a0a8121e995a88f1164734c2edf29388ba35ca8c9cd62ff21e2356a132b51a6b14a434d621fe4e83098b548d69a7c26a3fcc47d5890246c3c4b8632527f25d664a61ec9778ff26681c44949fab326281845cedfe94ac5ca2d4b112e9cb4c9f1a625eb54e62647c19e8e9784c3c4b8873f8379e4ce309326f86d29e7d26464c248d58846a0c59106d31cc9f0fe47d3246a16675ac9df29b)))
(br 88
(br 117
(k 7 12 0x42c7f08b33861b9cfe5393e99212105e273a1685236919194cd0b7f89c8f1ab99e3e10642d54a5cad1b738692aa7f0a899d6a3f9ec1eea2bb1de852764e72c44949da6192985861ca46316a4a63276d3441c2cf6293274252b1cb392132916a7691684c650a1846711546a068b2ec850be1847d419fd3307)
(br 87
(k 7 12 0x4248f3b47294e39496bf4328ceef2faed6a824d766d16a32bbced4c8376591f31065c3dde265761fc3d1cc18d55938e66d21245a5ccb7e9f7230fd0daef11aed0faf14c8779d52b43c3aa1e6d6591f1503e9064a256498481dcc23699c36aec3092d989d4f11f5320f4619fc932268798c558c68d1cd1e4dd1b0da3f8e658ccf2b2aa4ad55929f67528e618e684c3d96f9)
(br 97
(k 6 9 0x72a14478634291a7310ad31da61dfa839f23f50787a2c8d891a62fd729da6587ec3c958f72739df27f1fe28e7b8392725af9246e5215fa1f34b14738dfa8c8ff0f4cd1e97)
(k 8 13 0x1033ec88aa2ef2a2fd2225662af10ea87a4e4c9a6f91ce5448239c93be65a1056a6a8319bc83af632464ef1fcf96488f2651a18c18cb6becf64f4e542c1d1b1357cb2c72a621ce7f64aa23ec5da1e95bb4e38ca5ad50e3918b898df248d19a6a2e94bf4e7091a64b89db94459a6ef9889726e94b4e0e3bc33917310935dc1c45b3cf90d577b4cfa1173da3445dcad31377288b7ca2e999c6fd39bfc3e5966993a1d5090659394c3a8ef93b2c959073aa1e7b06d39e5a84a64fe1a687c1ce7458833b45360e324e5539ed2e18c44dfad30ef99a5c778f649532788614cc8b1f4f17ec3c87a0e7292f0313a495fa32478ad4f66a93214c329bc7b3fc9cce9b))))
(br 120
(k 8 13 0xa714ecb21ef921ebd18e3f9169915664830bf57a2ad9614e5abe4b36f82a2676fad47f1e533271662cc408439ed670512eed4c56a10659b7cfd4457a132a72ed112cd0b6495f3f48f32c9ca1e4da65f31306a4392b6f87508f34a1ef9224b34e9714444ae2a4ad5998966df46d0f5e8632630f0fe0d2631fc8133ad532af135348b529d7a12e27d3644ad45e8594090e1a49aa753e858884b98c8790634a1c5590e2bcea9d1ce2149d93893cd5de51cfe51e16bd6f91b286af26210c134d2673181a63e6749d3639c4f9065da1c515129886118e6a671bcaab54c91eeb)
(br 136
(k 8 17 0x21440a747f13a75aac6f8977787925a99235d68d8417cad4b8902429450d3714c87588475a053a9f262679f29b8a7020c9d6b510f95acb42acce9d22d3625a45a0c9d618a72d5037f8a1a9c968f641c37e5a8ddf5065444ccb51b20b1333ad5d6234b3264bd1547e9df313fc5aa26f910b5abac1953a7557ce47c9fa31c26662df1f2164f919d3b274d8b50df40a747ec6d862d4977f859b9c5e9124cbf4ff11e205be4cbe55e1ed0712d7f92d839ce33c994cca793ad420a74274c65eb7c8f75cac4387b7f8a2a14155027b7583d95441cf9338f6874caec34a0e4c4414426914e4ba04f61d45aa04599298296a694eb94349765596625ca9a26df14e4b9cb274cd360e518a9d860fabb06297275fec9)
(br 64
(br 168
(k 7 10 0x12523c53a6429dd62cd2b5794584b7c3389b5789b20b07429454b4349ce85af4ed0ea41c15be9d07a2cc3d2123fe4e155d67b838af19c7f07599c7abb4c84e55ef91da82a9a9733d963bd4d09993be5052ec768dea68972c90e20e0aeb6fad47794e21c5647aaf1fd32d5)
(k 8 12 0x7f25c9d34c4ea36769ab131aa83b0c2f5f6769968287d6aabc658b583a326abfc2f60a145a4a52b583846e728cc149c9770b6fbac4ee0e4ad3b46d2f5ea520f7070f6df39d921cf494bd324bcff25dab090d53c829be53a699ca22a67c0c6488794bbc6a8cb5abe62624e5a9a6f939586226ed272949aaef3944ac995a9aaf9578af1aac91f24c996b57f89c99caf0d3838bb4c91ab52529d24e46a7249e0a96a168cb7dd632494c1c71a0eff13e5e853a5cbb64bbd2317a1cccb5abb45a86fcad7a4cbac5a9432ed921772f77a1e4943fad49db253d2364e69be61361))
(k 7 11 0x19c7c90ecb0f27e8e5196694945d76a74348ed2d64a12b6fabdfabd2fa3be5ad511e424ef3ed66559be4e8ef65b24559660b333b555e4583ca6c930f2bb2243b4f27f5aa645d8fe25af902eef27232bb55e2cc1747599d665590b51d5edf14e578672bd66d506ac3d5e995e90f27272bb424a9a0d2675eb7c379760de554190f22661a0c7f07f838ed6fa6cbb1d88724a656a61))))))))
(br 68
(br 90
(br 76
(k 8 15 0x59b0c20a5c9b1e23c536618651549ba3a2c17caa468f1268554d947116e777abc13645cc4823b4ff909133bde21fec31e2515f249dcf250634b8af3ad373715988a625153178a42a89fe84c4e564dc8b0c63be6645a6c3ecef59abd1b0820ec208d343318a29046959bac2a8f94c4fb1082f9fc8d1549b73b0c778fb88945544becc5f27fa6a58493d15595460b139c99c929de769d62aaf13fceb08161966f93beda554b697cef49535848f938cef988d61548b0c33ae8e4bcfe7192c209334c5364dcf961923759fe67318f93b52f3553525e7ca6b090fb90ac3591aa3be6a13a7f7ccc6270f222554898863e636670c65b886971dadf4388b16f0309e42cc64599d3610298be42aa1e8d8fef16181ed4485a6af111a84a16c1564209db31226469de85c45d6830988f6672a8f11112abac9296193a62f91aa9ac250ebb)
(br 77
(k 8 13 0x7b2bef11de34833ce5da46c74a88c35347578c14438879c8c3a8893216874ae62f91ce778e5308b590e6714e9288d3b4f2739ee63070f237dce7792510f77a0645af420bb43493928be6624950f04583672ed276b8c750578adc5b9a625cdf454d3338339cedf25c8b1139cb4d0928b5493867758211046917a44d163d9d4ba9d61fe26355a65797a679c8bd226355a6579d439e4e998a7759e267958513c4df4cd031e25d607251e26fcdcef1be81a669bc4e3a4150341c1860a7b72c448e89ba26ed10eef3fc98b95aa0da8713927ada8ec14278e61847f924ef43cce4b98d1a52c5b8ce2d09d99d1a1deed5b926631d63fcd333906872424466e10f454762692c14d2c1)
(k 8 14 0x2c8e7889ec898b2c1063439062568116657af4510415e9028733819d0677a0469a1e338d2876086198c690527787d89c75391a63b4e63e9e27f0562291d43ce6618d6875ba74778ef24ac331a264451a21eef0eaa893a630e63acc68d2486741c348eb11428671273b4c619dca99a06c326e0ce834dcc62a33977bfc0ce632ec8340c25aa33c43867469df131347284919d0e424ff3bce66360883103769df0926621e63328838aa56c312543c9a4ad2743d1140cc6eb0f12063aac828cbdda4ad3943df29a87f42d3388884bb583135ba5c8988d5350639cc618cce08188976204df2ec87939546f98c3c8ce6f88741dd6414e557a128d10e7f3d87fa4d0a1031d066219ec458f9959f4871a6835b8ef256566127f9195d9f46987f5d90630a1daaa7)))
(br 78
(br 130
(k 7 11 0xfe1866978c6c5397a558eb4f9071107fa88a6c94939cf079089f25667326224945986734e55e29910e469324f49bc44915993e8f24e41842aac9924ec3788eb0cea72bd021149b48b7c485d69c9390830f24a61a7eb24ac40a7d133e4fa1d692a053924a4972ef18e86f08439c8b1148adc44dda20c92c750f0d291759fec1)
(br 114
(k 4 4 0x5547da3c468a764bf507)
(br 66
(k 6 11 0x1f4bd0b75e9042dd32212ed0d299b4b044c8d22ccc32881db693acd2b7206ab2c89b30d063fc5b90677bad3f1129a1447d30dda2dac32e90f27cb8b0cd23b41656e4f89b539a63af1)
(k 8 13 0x830eb5b9a460b2464a64a4bb4bd01a54e78a6eb788c742de2210711474a220476c44fd0ce99b485bc443196e510ce811da2ae3ac1468991fa671bec16485ba34c91db214741f2df8e83b4431d5b85164c44649fa3f5f2911da468fb37d92c132d14538692cc889951e11446cc4819de8b987113b45398630d1d76a22474aa9d7114e4d2f15b8553acef0822d2eb21ca33114eb68fd98bc532115110ce43a64911da3b6260f5de69226c960cd44f8b6aa3118e8df23a511325649f3b46fc74a3310d2c10eb4ce3b11b487da0421d7b213b48f88741dda04b2f56f1d16e9f8195e7dc46aa5347590e5d1668f3f4878c34f8c344461a04889a49f8eadc1f49617455338e74f843cc50699788870bd5799c328f13bd5e9923cfd3059325))))
(br 94
(k 8 15 0x10a6720c4c886415da48475a44289de9740c8d84818bb4e70c633bad169b1d634c6724e759a65f4c28506777a1e479fa7f4d8fd1223f612df10b41d0f3386584a26ed0f24c9055b89dc1e12eb06724672232698791919c858e992ef4bacc1fc454887787f3bcba916a8451be3fa067587e9161239d1682a449b5b8378ea91478e121e544869b0de3f6363f4ef849f69110948bad0aab1de6a9fa70841c25be145051d6419871b04b1ac24d504b7087b4d9aa6199cfe1947b192873c9390fa70906df354fd06933a6d160beeb0cec31f488aa2309169b2aa3bc759872b33865232849a5067db850aa7127779da070c3df7253fd1e1848299d4522ac94c93911546897c95c2fb1c285bac234ea5159248bbdbe5646f89b48a62754d5251941ccce29cf61be2a29c64c95376fb85faaf)
(br 96
(k 8 14 0xb70f31d09992c3c3d87b4d825c991eda470c14795b8551c245558b716e794153e851fa1f50e1f6c9474ed20a9289b899b55e2449b1fe7db847d8fe768454d9fa22cff3b525709b55626ced384379da4de0a459067d9b53ee52721a4797687d1db13092b25de729da9b415663b4ef4f823127130be3edca769de9b0de3be2e8ea0a6fa44719db0955b544cdc21d69913244e0a399067ea6d6e21c3b58e1ca4f758875d9f620dbe779b47084f759be790c68491323683394ef7090e7f11320c6a31d1d159cd564d44ddc36f13370d547d90f9cbb4878435d8eb89c14292ff998738b827b85f671899c15174751f89b955e8d)
(k 7 10 0x1946110e538875d8fe55cc4579fe14db3d14754551370888abca28e141cf6a71365349bc8dfa8394e91728bb1f4888fe1f5768d24e49cef0aa779363f18667538fb3f4ef0e5938f97e913778fc8f55a45aac9)))))
(br 62
(br 78
(br 96
(k 7 11 0x2d2831a41452d92a04339fa8592e77a648492f24e692061e48927515f24963ab721e4950648a22114919691d114849f609e41165de7f9941e8eb41a16aab109b10481418f98781490640a26eb21220e4e87be63ab508a948b2bbccac9)
(br 76
(k 8 15 0x4bc75ac49140c789067796e7e91493bb4589227e992256ed3e47ca44c92ad14758f95892e4241ed2c7787f7ca2276c9ca1c0d063ad032c490bb61e1ad030b122c2475b0d3e5545464eed0778f5d74d788f12625164c943f52e3f94e24c58ade1e222b31de3f9093acc67fac4a6bc50610c2999d3e850ef514824882a8814455e5b8f47ca46d25143fbacef262f9968b30b357a043addf21226226b320c44839277599eb1aa99203192abde27512e32491579233e478a9ca39611570eb3938789f24888375a9cfe3e4888de42bad6f05)
(br 66
(k 6 11 0x121444828822d259155779062230d1310ea7789a43bcfe07b5518675bc4ce39ced1fa535e276acc49eab073fc84b3c3187988bad061fa793fc218ce34bad3eb1)
(k 8 14 0x690f91cd0392ac44ccea913c41164a24e6716a43d1d929fb31031a4e3b11348989e2af648c312653488830eeb30af20ca7939097799c53983859612cd361054d445de4940b7c30dd64b9221d44c4f1928899d4e5889a6693f56641c5162711226759e2750fe8390931df267c95628f0f1145925d433de210f1d32663253f4339927899e72c44d23ec31c1ccf3bc8593653a5d024893e4945a876c96626d16a694ef92c1caeb3c8ebc562cb12513645209f2394a23b43a93b0a3291034dc764a7ecc47e9f22cceb2aa258ea318e83f99f032f6eb7293f1134872c147e8ef26245889d52248c88b942d63a88bac9495724a3d8e922ef24a5856af92267ca3a24abf934a775c1502534aac44fd296ef07f959278e9a68793e81c9562b7))))
(br 90
(br 79
(k 7 9 0x1e215e2226e0a691e23be127fa52b116239c9b102eb83820cd24924a81889ec3a911212792894d3ac75ca50206aeb39c75c0ce358a0ab71157fa6220443c0c98bfdca0e72720f037386994b1ba05f24bc69c9c7fccd0f46dded5)
(br 77
(k 7 14 0x7228b548891d28a3442a4a41c20bbdaa3e4bd10392c7437c82289a64592ed59887c9be75cac75a4e9da071d12e75b96224748eb7c4391711789a424305349253a91a5e8ff1966f8f697cae226124a12ca39f325658f9888ef06aeb22d6e4ac27a2aef6aac42c82d10e249ff1d348b720694b94833bdaa3943c8c23998c26a2c514688ec9c9bc3c7f8aeeb0612bbbd62c1)
(k 8 12 0x850e540adcbb1625db543384099c6a19c925d855171889848b3d88c9ec3d9fe5d98469145aa8d0f66f9aa21da644c474eadf2624750f778f61d4817cb555e20c77a1488a0e7b1fe43dded5589091fee30f92c9caaf60a4c2bc3d8ff6a8e616444bd468d5778fe428ba924b710e4c6163f9593e56f2523a475e2850fb1f7299890f77b54093249d43b99e563acf149d034ce3a52dcb1134839abc89a16670aca9d1a44e167b1f20c4af85b2c1b83746a1677b54418ea3bcae40dcab7408d52167791c7f1162c902b7113879ca8ea358297)))
(br 88
(br 106
(k 7 11 0x18c85bfc9191960a62fd2dc57a4e17dfa3f52726caf918ff24efb4662a1fcbb3fe0e59b9c50d0b89893a4e12243131273fc25325b82f9e53e0f3034ac8aa06d32bd36ed2e62c73144d1569898c4e3622b13878a5cc4c13f445d231522a49c3d1d5787b07b64a1e9327c48cce4555e699829b0a2839638a83fd8cc998a464eef)
(k 8 13 0x41c4dacc7791b789ec3fc8a3294d78a64c6ac209b32ac2a8aaa265e26d929551f2f121219d324d849d069b6095e65a289327c458c783996352ec5d9363c5166995f251c2848778992b217272930f4db04278da0c6bb3c8af3046a998abb4b095d12287d66622ca3215c3391657a6cbc89198a64eafd0c7418329c616678bf6566710f0c6bd328f13fd8e830b376aed321e497a52fd0bd3fa063b5666391541cff6987960a0c8c8b33050776aed2646c77a6426486454cea89c284bf522079c1b84990e648d29849157f96170bf53e85))
(br 94
(k 8 13 0x8f19c972442052e3ad16214338e6eb48a6c789133ad062ea392dc499a6848c215cce810654186778a152e1d4813ec2ba22ef38ce72228dbc522b30d225d153acc22228f0f608e199d4c94bb7c77b55021ecf1414ef0209366e2f915929de4099d322cc3d878c565e99166779d71122a0b25f3acaa15d1a515dedf055455ded548abc1ec8ca2c97408384ce694288115e24d0a5b9aa590758c646619c6319027099e5612e810fe99354178ce611ec1484bb84f23acf124ee13489330a150624d07032c468a8d1312aa6592a7)
(k 8 16 0xfd0e17e82a985aa9892ea72462052e7cabc6f8f67c8659751140c9385f15e755994efd729371ce4a5fa46ccb29f137c8a5cc4f948ddeaf0aa4687ccbe4e27c8d7e94b4cd277785d3fa9daa9121e245aa15c0d30f2ba15da11a4d495ca0ba9708a348a22dcef4ba156624c7da04649023e526d50ef6a849bb4fd09389b962e1da728a4268c29b3190e8d57b0483827d15150c64186d25caac54855986724e65578ef2970b214778810866585abd76ed60889aec3b4f93bc9b1ea0aaf0779f715535070aaf9a48fb426c25c47f1542f9fe77a46af2eea281a44578a742cb3768af25dfe83864abc3255f9577c844ba1e5d93644d493f44dcce17d22f9048d37494a59248bbd5ec109718e26cce9153848bf431bb5765a4425925d944fe44cbb6092f4dc9791ab4bf448616ed3243f87f48bbcf957cc5aa99)))))
(br 44
(br 78
(br 96
(k 7 12 0xef37d551f20f6aa5546587f244c9778559dcc921e266922cd437dd643dda4d41fc8777b24594aeed0696488a424ed44e6af9558b2bec1cd314dbb51758994849de21e8eda5da3bceb3fd1d11d195db0955a14245d642cf9899453b44ce6e89bad5705102779f23bc899de697f839a2c85a0dd60d2b118c34a4d36b5)
(br 66
(k 7 10 0x2ac778fea70a78896e9b20c43877c4461bc4d20c69b40a5c8191d06a815397a34cb2bb4e7394fb37e23070a74d9fe26c779da3b5e2698e8ef242ed84b3c9585ba0a693b6422528eadc1ad6edf30c5586661936474d2a7408df44c338ab3c8b71e28eaaa4534a9e22eb)
(br 101
(k 7 13 0x8716b31187090fe693f48ea6a7ea440a34d90864965589d426b6b58a263cad4819dae53f6626d1ca2d63a49d6294a0a26c2de226920428ac5db070821e275648770ea9b4088730c810516190e8ba12b7262b5414a734a5c14e698e91343d367f8ed20612cf)
(br 91
(k 8 12 0x1f2810ea3e497478754251a0467509a4e5de694593340d0937d029b0d22630f89a12889310f2f11da7892e6f8df77c463a9ca1c23cea398f93f8ed4d5292c422c44e53490340b0ca291d818b14145890235b089aac4476eaf1204b0b9453c14ba20451563371169a8355abbcc3154438aaa7a681e64e40dbe2af1d78a9c8ebbe22eb09b7e9ca474b1368e53f4ef83a0a53455994194e61158669a121fb2789cd445c15f21941166b4d113328ab53974aa893914df0de7953c45d691)
(k 7 12 0x870f164a9c8d1e2bd2664cdcab1186369d6769115e861c1cf925ccf26c7f9716193630dd67514d4b9d6839dae558a3c7c84394f353496a0ea3525c7c8338d55eb512e19d0623b4d5868a29e0aeb40849abd2307589a5d070754ba0e49c8dcd5f31d1e2a5aaa41a56eb30e224447cb2477a224251d3c8ef222f964987350f2b59886517a1146588bac6d0ca2343288aab9abe50714e7cc1522df)))))
(br 90
(k 8 12 0x2a8f242bacaf35441c53502b70d230b7cb17589cb54df06f31be55e8d107618a73483da04b123440b7cc15790a930771aa1452940c24e611639a14468690d65f40adc4286b20d02c17583e56e810ee8561a7c186b7588830539255e29d1333b7c8986523586cb01a30d06b740884b0c2f502789a50a0caaf1cc7f20d829700d4b8ef49d9640c24a5d6e206e515eef6a8cb1ec9f041768d44926224cb716ac41cca2535f229b3147562c116d4758222ca239562d53c8d320ca707522d62b70613bd5e45a064bb2c22e42d537d1a1a473907349be5116e5ebc434a0a0c66944c9f2133b2d31d76b050a9b)
(br 88
(k 8 13 0x26ca724c2e8797e94d60a443c88b1067d9ed2e1173eeae97479d46189715e650f1384eb4b9d4913d8971e49112eaf47af42dcfd0da8aa4c3d96e7ea5d860ef3b4f63f5ca5ba5c1256e33a2d3623c98bb4e506a8b88f3abf55e1e44d986459ed1b22acb2624ce2a29b3172bf5c20ce3ed171a8675ec545b8e17eb946548a348e8ea3c845a667520e779e4a74d8fb2623ecfd968f25d1064c4a23c8c14c5de6d0af8b8453fd4e1fcef34cc17d99522d5)
(k 8 14 0xfd22231cbb3d898a228726cc36a86928ac37e814dfe7b07ba2a924bbf5c2a725e98899a9e2248c98bfcf9263116a83d8842f92ea4b85faaf082d45c20da9b0ca7c8df45ddeaf212155f68183fc5cdf77aadaa1d6709dc708e52661449a43d03419de0f69ac3d1d89bb536b705544dde3fc93a5efb3551d7289f126871cc3bdc289a4e6a82bc3e122af0f8ea6ddaab42b043ac3ae228a8fd1dedf70a0a6aa9cfe195154b94d5448f0ef96a3693a7275c4488b548a8e13dbf55e2dc3ad1aa70ef3d88a9ed264d91eaf13657823cea32abdbe97408371e21a4a22128d75aac3086b2f81b8aa8161897349e223a814d8eb3c50e3fc9b1fc2a8fd46b7c20cd2972225560eeb70a9d0a3541a48a850fe1aafb1f6a2cc4be40cef0be3564edf8a93328e8fb7dd6ab1393d8671ee6a4783523c156e2fd8a8df2666fbbcff6aabd22bd))))
(br 78
(br 72
(k 8 14 0x5bac4599d47588f59841d0539adccb0c33ae6af116922ef19a91adfba9749a8f1829627d8df8385996f357c875989973916e12d5b915d62dcef598df1d43aadc22916eb20891aacb33ac8e9cab723e63110c911a88946465dc5d59a0e262ab37c9894e9498684cd4757cbf45391659829107312a8a737caf0ce49acc8b77867163073ac871b47704d53962f91be8b468c33e48dacc91a628b0da599034595637bad6e990ef64a221165219288916ef37cb73f48da4e08be68a424df0fe1fc871bd5659916262df4e56eef2d22ac9916edfa4be66a2360ac1)
(br 96
(k 6 10 0xff1da7ca1d050d22dd16425314392c46846cace6196ab1568d4d845944469f30f4399c2a9093ad1a3b43187693cf9a4a6d6218d3218d0e830ef4d86fbe5130d220d361a50eef3fd56c9)
(br 88
(k 7 12 0x14976bac41d2542c24cb0ea20a122123ae0e831fd0a234eb04b31a5c4b9f2759fd1e0827ca3c338ea7f5b996c3076cc52e75abc3a8970c71311a4d478ed1db0733d969b20e4c4819fd6e186b30fee541ccf26eeb479096850a69)
(k 8 15 0x2ac42a4a32c6279087928eb33d1e0eb254e56e2dc21429a4769fe19c83148973fc82a36eb2dc829923a1e5da45ced2c22bcb792ca4c909212eaf4783a8ed729078e9df254e56e649a4824d492aac4388b1dae55b87f2dd1e649a4a21170f1662aa0cc910f7587ea5cef579531a50e1a586414ccc4989f210531558c90846f81d99675958ed72992410b51d6df208b737cef989757cc74f2514551062dd8642c3ace55e64905323acab23a4e4924791d207314e56e3f5394c84ba466790596750322dc8541cfd2084de072544e62e508791a0e67b24d3112623ad312b288a631d3c83e5be530ea8f17447896b308a4bc4b9e4960798ec95114e4eab71da85349912c22bc7a25d913a9a45a9f221eeb2be6a97cc532f1))))
(br 76
(br 90
(k 8 14 0x2124ba142f8af31a1c2a92e1555e7b14718d0e5b88b4d986408f67192c1f685abcf630d2e076b31ec599ac26ab32a9137796f39438c3053438d739458870d642c3c3c5660b445219ec8b4d99cb68972628b7593118cb7618410e4b32622098c26ab349916ef578229ec819e28b4d9d44b86337d0b1be87bbcb74380e8aa30be4a28aaf161860b7c671be4328e8b4d8611ac4392e630f658a6ccf28e2c582ef19160845889e23b483d8e630b75a0c31859cc4aa37c498d531c9c899d678c2d0ebb)
(br 106
(k 8 11 0x598bb60a1c6392760a6c1df59909621de76d662a49c9c9fa25241525df6d60abcc336213721c8921192fb3b4f9b089b40c1da63579fabba4c2473961539fe44ca4a9c35b05fa8396237c93a36b124617e2a2c582af778638191454f49305f29113663896b0c874b82b1be550c753a348726d221568d082875d8833f51642d27292e325e14ee737c9748982fd1695d9254de7284bb43388b6488b1dd225883085cb13abbd5f31)
(k 8 13 0x1be758bb43acc4bdc2859d6b71b434959485611a5c2b122a10ca74890f44c9120c368fd262614190a0ce854d8d20bd22ab0c221e7b33992135223f4ed1bcef5dabd8209236b85092ec1b576af58a34419fe19c77a0dd61e267618eb3be12104b10f209eeb2a92184936830f12c58642cb13bcb726dd6484b18499d0a6387920d163f471cbc87861888ef409620a5e24a4fd1e66267242888f14456622c210f6f198b255ebd)))
(br 72
(k 8 13 0x32c6d1be70c5410dc2839f2a70bbbf5113a8cb46a62e52a64a4b74287f845e92e121dfaaf2c3052224453526b093edfa829beab46b04538a4a2285819fe7d894bec3ee92e160ac43bc298d6872055e44c31c5f0940d172668787f939befb22e6f86b93bbd56305312867ec546091649bbc378114cb93becfe08ae537d36247273e5137e91b183270ae439f2df22ddeab2c28d9fa39cfd24e7fe062a1cf3b839271567f12345bbe6249c8d3f461a127f7ca9d924c473a6c7289b05d14e4ee53f93169bec3f93673a6a9bc0c60a3629e468392e131c8c5e2a3053199bbd62d5)
(br 88
(k 8 15 0x2bce10859ec33adc415a97a47831abdaa49434a227b0d3398ef57b54b7304f23bc7da3cb71c25a9df071a64555ed53a8bd1d6630eb419ca848f42b828de483bacc62d9665f1da8485b42cce2cdcac342a5c3192e598e530a7f95ed53c8ff0ed83b84419ca69b0d0a7ca4c475096a84136860b94fe308c11963d8c6b502db092da48e784b54f2384309ec1351ee512e4c4f6b503d3f8675a8e54b95ed53aa6c25cc3838e53ae223acef1f64bb94ed1b4f626ee55b8af6584d8b44d8617db846f0722bc9b84897555151564b8934570a72ed608290cf491cc3fc8dc24e63954f2142d0a8d)
(br 90
(k 7 11 0x6905ba0516871ca4d4eaaf1e2438ff608670416ad2c3f9df6125a72adc43a1434b04a48e53f8c177c25029707b5e8c120c8b348a230420cc63aadc6a8e588a626fa4c3543190875395038898230a1cf29b)
(k 8 15 0x1a48a8fb3e5aa7e915395c26788b98a9c394a9b855619ca48d2184873385b94506ed0ae5bb953614433d24834c40dcc6718bb218e6349051ca6309a2b8c243e92e14dabc459021cc99c4cff4c410887309023b5c30f1f61d6ed2aa6339338a2a2670a62ed105759553e5c2df45c8ba4e6f8ed87a0675c25065247cd144e4aaed0ee0aa513990275c25312127682777b85764c549103b9a2ca4a0afb223172224090570bb5caab46b0423e423ad6e37dc2648df22251dfa671c24e5d619cc94592ea724675a22af308eb26c7d8df83833b7dd6678f68b192b31e41bea73d92647abcb0925579255988eb843aabc41a9dbe29daa2cd6e9740820a6c7582a986eb3854e585366714e234b708d13916a734890bac45986385094da9cb330a0d0abd)))))))))))
(br 89
(br 74
(br 112
(br 111
(k 7 11 0x54d3af125e83a8e99a4efb2226793750a461fc93bec3ed7a9730c99a39d44567a9a8fd4566e17a3d99ccf30e4e3c5091e32319a3c51f1b3ec2b85f1bc9e8e424fd20e93becc130ceb13a67bc656830555f68cb05023f59a1132326a97bec555de83c64aa82f2fbc57a8288f2129761a448c9e24647ca8495bc5058d848c14978388ccbd2b12665c9d0726df69f)
(k 8 13 0x2452b2162f5e2304f126efd12f27dfa1949f1f32b608bbdbd96fb50e4eaf0f13f5223acabbec34bc4a130e561e2bd1fa65a44c934d4f172163e60a26f332649594620cf717788d37e8fd4cdf6cf07f5095707d60c9ceb4949911928d97474185562278af4338714392ecb07d5563217b557db05221e4a7c9c25d831923627596f12aca14f844d1760ccc0fe92c24796582b13e730de9750d1760c9c44522608f122f4b3fa9e4cc6d92ef1922328f1829f326962f5050e666a844eecac98d8c10e6a1464c90959bd46fb1098c8a791a4a8283db24379829f2c5f67f93813e19b05071914f057590922a8f1f2cf69853bf49196397c24c3232182913fc9c43b946f19660aae9f109494a793b252f07))
(br 102
(br 106
(k 7 11 0x42c9f1768cc450f25e43e4625d1721298c3dbefd236212971bf2d838974454e3095e19c4b8c33127a8187be451e0e4c61e0ca41cc4810cf111317ca5e889d4a16fbecb08fb208fb308e212640d842f4c33187837d8425ce3316489321e870e6308de9f0e6c937d42ef)
(br 100
(k 7 14 0x49c3f8b69793ef707ca536140925508698892229c98c240ff233e64e1ce368792f4c612ef3ec2f4753f92e47d4743bdce30708d9c5f2244719aa32244889c4488fe8bd0c45ca7a9e23357b884cbd2926a539221a62f1b2ca38e6b2577a3c8d8208e3077c8e37da2ea3)
(br 94
(k 7 12 0x97123102acc3d077eb7c4e50f409191f479488c23893921497a6a5d9c5311850f5abbc12f2d464ce3f61e888df25c55a3d22f71fa5947520ea22b297b7e621e43c9c485489333de22fb0e28b867a8c3be2e8f8d88142c797e8af23ebb20d1724622f1)
(k 8 14 0x122ef161488f2f7139969272d5ee26e1e10f4bd848790f32ca3b4a85de2ac22a5c797ea0445dfa4e496a7dee3dd077d8b542c4e5356fbec7590b6795e4fbc441cc62446fa0cab9c93ef7348b53dcfb3c4fd1d6105e27ece5031121e1bde227693888fd10731444bb308ab3c41e5567892b7d99c67aece225c32a1c79488f743c9aa4f1b1dea3236611e2912c2584c8ce4c7110ab222f133855a5c8f37d227134927212968de388ce9711b55b7c7e8fd37d3949ec30f27288bec114a292539b094558622b52361167295a9e516227ebc5023ac96bdc7112b96a4693838c24ba94f88cb60e97252b684bbf5222ace25966296c3c12e71a889743d27839465953388beceaf9))))
(br 117
(br 96
(k 7 12 0x3f8f747c5cc31118bb7c9f1de7c8ef41e5a8ca847c8993e67221d06728f920440a0f4b4653eb51de23d620e420e1299236b19a95719c9f0c643a3d2713e6a9765898693c1e5211e6337c9f1de4fc9c5aa6c5a8ca9ca1df30f0de245073dcfe213292aa2d61ef92451742d0e204b113177b553ed30aa4c8b5264c3245ee52ca5c3d5e20e93a1f2b34c914f89bc6c3f88333c9c61c5c2ac3ca3a7c40a45bf05)
(k 8 13 0x21e3893eb529e4453e539ce4ba148ba1ed512e2bdce8f06f418ea4f9223f92e4652b8bb7c27e0a73893a14df508530e29f37d6a15d0b37c6f43d2f071092288513ea317c31b7d02256838e29f14383a1d323bc154fe811da1ce0a9f2bc2a9073995e9950885a12e76a91e1df0739c2fa5ca13c562bb0873495629c0de72a32530740b4c4391f0d2ef5a88599d0f39c9b578ef47c19d0f245df1b494e7428f71df530972d5df0b47c8fb9d460c30f34c5788187c141e92996aaa3ca22ef6a89712d4b9227f1a64456aef47ce70efb896273a630f8387116a3f9657886abbe1e73c5c9c92222448cf50793c14a8ac2958308f2e713d339a47f78831a0c7f25d23351de7898648a5683c45bebd))
(br 97
(k 8 13 0x41c839da9f06e3b42ac9e0e24f077e86f23e23dc683c3dce731fca712f7e8fd38e2e1c49c9d60e4f87db2ce308f3fb04e71c70725e23dc621a66fd87a5c478d513e87c6c9132c8f7c92710ee321e97a5dfa21cfd4dc265ca7cc9df621d430e25ea3c1ae1e4cbf5ceaf107419134b8715085710a4fc9c26c7f4b86b0de3793c3c3892e1bc9f82c1df248c89a5c3e4ea4ca84878813552f17445fa21493a7439a85312bc4252e91444b573b7c214b643ca110ab5182194afa461e734388388742a84418e6c127416c72b526d3e244836f8931fae71194393e40ad4910611d473439021f61e53a855e0e50f19688bec888e240ad44bd0b47d0f6589323e93d0d82c93f92f27c41955394e24fa1efd0648ae861fe5e4097ac10ea03b489c53e87c1c8c8e52455e494fe52e1ecb17a4e5173a9064fb7d2ef7)
(br 87
(br 94
(k 7 12 0x51c699f6711e4378e74bdbe76a05112124dc20632a8a62e71f66fa628dbc65616a6fbc425ea685bbce39c99c7e9251cf7140a6254ce7788674bd8207a60a729892eef425ab0f08f4b9da10e710997e9be811e461738a745ced39c499cedf78aec69838b9cd3478a6a3c7f304fd424f24d90e3bc40a3c40b046f87984bf4d326d2e91)
(k 8 13 0x1844fa04339262d4673ed3e378731d445de267394ed5189f24a8713e3e6163884d78ad53224c811e5facf2c250869395111de829da14df2a14387927a95a0aa14f8a72ae413e49496a6513a19e0a9487519df32b27241543194090f0d63e50b3990ea14cb2c39d021374f9adbe29c939de7eb9d32bb02dbf5ce1bc329fa729daa165b5445d0e2853e5146fa4442519779ee0cb097eca4488917dc150221e1e53eef21ef73946f4144e65e19d3e8592772bed32232e30f2988faef6a83c8de3d25c7da4e4ee1e2d43e9032737c979599c4090ebb06707a614c85a8bd02284ba9f07940a45f2c1))
(br 132
(br 100
(k 8 12 0x43c41dca9f09f93b9c26d270d255e4e9f878a37387534ca9a1d4d4ed3d14d98a5a97a7b2783be4948a7a5e864ae6a43e3217c38a5c38a6aa6982949cc9997a3e13e8fd34a596b54e530732c2f9294fcbe4ef70fea190e8d9274b53151c48a4e3f9773b2a69d96993ca4e21ccbb2c61f67639a6307494874792525f272445a9227309238922976589f07333aed3218c1bc574382b1f4ff272529388f3ea2ebb0de89a0e3dd27338fa8b9cc21c6f38892be4228e32f40a5d82ef)
(br 94
(k 7 11 0xef1dadf12e204ef7d962750ed25efb6f8df23c40962677bcac6f8d537ceae707b779152766992d4b96aef3e90e204fd37dcebb1f61ef4d2e234a14c13f6321fc77a5efd3065a11e6fd8cf2910974793526a2465efd3b5be12298929609ec69232b1495de1832f3f5254a458983357b87e92e6f8bc97bdc3daedcf0f)
(k 8 15 0x1291031b28c3e4fd4652f838978ba4e3b4996f9270e72b0ea509f2917b9612970746433ac5de3dcef2649787f7c9cc9107d7792f7bac4d587b2c4f9073bc8390ef940893a7d3220e6f9d4931464ed294fa04a70c64fa654207d73bf5aa24634dde83a7c87a3c18d0a9758aec9b161778877b867284fb16a7da7d323ec4a6aa25d358c9f6ef10f4d6aa18c4bc5e32f75889f1fb0f6a8a6c3c419fcdf25c9107a0569734cfa4d922810f741ce64d96a9f24e184e64d96a990c21ee45205a628b073dcef4b942204455aa1df2c1)))
(br 137
(k 7 13 0x39d2743cfd33cdf11e6f9aa7e8ef4c8df60cf43f864a3cce4451b223273f59e0f6f12850f414756f8d3738ef37cfd4b9043a9067298224e73648c94b9ce214d516a8bb05a62d4d35d8f93f49939c8f35433961355dec187a1c6983dbf51b5e8ef267116491f6583d9021f5629a90eef6090505e39d05478c14baf5be9125e4ccd50ce43b0499778d543dce1fcd36784cb05be9b)
(k 8 14 0x42ca39baae97a8eef1aa1bd46e71f619260a5e963f4cf3e5a7071f648cf93887b2c5fa39d321949760c3c3f9822d5a64cbdc3c8de2227ba6582df0d228c7f05aa1dde3f9ce670fd7392f0f5e8699d4789bf0f6793e37c7792c3bd7a6a8879f6df415325899ce51f63ecf9378615a9fa50cf921e39a642fb54f29f608b682a9fe0e34d9ef93c4789f6e70999a6d54b83cc94fe7d96a4c8d505a2d50e7d99d2d1254b8fe7d26582ef64833a5cd321e608750e2971de9fa79f425c429fdee43dce10ec121e19d2e39d0ebd325df171de15c4665e87af4cb4b8f9182c9182b121cfe0e583b241d8c933b04754fbec27d9247d96a726a7c88bb060a1e29a9e426a793d9561551f1fd06675eb7d2327))))))))
(br 80
(br 106
(br 102
(k 7 11 0xab41b7c879510a720e0f292ad176fbf429d3e4647f4742aa4e8da5a9f8390587bacc915e4389721c8b95f3d9263d8791b0e622546870f2971627f37d0646c9690e7f25ca1a36af648971023e8c33b0c2a726a8707b3c90a41c7d93ca53eef)
(br 87
(k 7 12 0xc910f4c4e72d4f69909a4c905389ca0f92aa1e8e9c4ba16b0f1fae51ca0d63d985dec932a1c878ed176da1f30f1ce9f26caa12e2dbbe3a811861dce71717ea05323f829be4c32266138ceb1a6ed1464dd963dbbd0e32cef25e65a047937d2e7512e3e50e30c7ca5c5abbcdf3b4ea3f52729eef37d3e2e2fd729ce42c43d134964ef92760f69ee705a32a3224f574dbbd927d)
(k 8 12 0x45d0739c9b90710e1e9390f8d87d23687a4eb569bbc8b842ad51d77853e36ef2dce61050f3f85bc3c3b8794390ad3075879fc77b7ce53ec4c8e87d1df1d5b8e70ff07699213bc475de3260f314b8e516a25d925bc1c5ba0ae747442855097609f59213e41698eaef9384d24eb76fa6c3e56e21e93c1c3e50f42adce64643056e20e8da7e4ef910f2abf5be42cb1c1c1f5f2545da419970f4752ec32320e3274f8a713f1b428314b88ca0c4291d4660e41e1e9f6090769a1622e4764e87a1c9f0b5418df3782aa153ec1779ce1f41e4ea891a63aa1c9f05a1bc7d3c91d1e9a64149dc3dca9720e06f32a1dca1f507053838de873a8794f9fc51cd3474ea3e4ef182219a64b236758784320b1b2da87b04d34f8a711d539493ec14ed72a156eeb)))
(br 114
(k 8 13 0xfd424fb10f6992526e57b3def1d1d63ad7667ac4879ce0e7097e92f7ba3a13251612fd1ee57beccf3a873abd0f3048ca164cbdc93b2a1d44bd5e4da2749426cafd3eb2464a7210e53c749c932af7b899a7dd65d9cf052864be0e6984761e5dc1c69c6d9e544a8c244de16af44d9610b75bdc4ca7c18d32af6084d9ee0fb0787c749784ed0ad387c247390f60bad6eed2160eacb7d87f0fefb2964f87f1f69f93b2c97b4d1f3ae0e2759ee1)
(br 90
(k 8 15 0x30c7b0f66089738821a6c7f42a7c43d0e12cf6309061ec8742877a0e8710e4b8c12147b0f2ec3ac8ea6d0730d0a9f28be43050e15ec110e8384ba1d823d37e1e1d632d0e4541842c7494931424e2ac9be579153e5dbb417d3e5d99a618cd043c75de53a142eccd21e3a618c376a0a71838830a725dd6bb334cf2bd461f282bac2ab0caf335be0ef5792c4b9be8329c7f65a047b8eb4f9de398c323acf18634ce6850854387f4a6124d8f725d86718383f8e724aef43b4c24f1d438f757b3c9751838a26bb09326ca620c9b25ce242b0cef6f87bc24238dec33bc33e3a2ab1d778f289a1c8e9f64ac439c5ee7cabd967508525c7384831c3c3d8f725ceacb0ee608f69f578a6a0b2742dd61ec4b0f63ec9239a7d3643cdf21e38a5c1e8879a894a047b3aabc838e241c872a88520dee9f618e70df37bad7699)
(br 102
(k 8 13 0x7f10ef72367e9756fb847e89f6f912518ef27cdf10f7e9de7bca4838a71d408fb3f5932510e3bcf7659756f9921268a21ef710f779ef1d07f65946b10df7d9d641ddee10fe7db264a450965d8ef0fd92c3c2bd0977c74f74090728a912edc22bc9490983bbc7ebdd92650ef4f9075d9ee24b0f0fe5dbbceb21ef79490f212ef21e1043ec1dde29c7f2accf7ba0c41d2e67aec46dde7ea0e758f23f492c1dee9f58a1427dee3c59e1f6a722ecf51881384f76588791b4fbac0fe71438cf3d82e94e854fbde0e27327464e11fc2ea450f10a464ba1b473174817ba7dbf05)
(br 78
(k 8 14 0x32c829e269adc7889b69b3ceb2bc65818d9e61a146099f25769610fa61a1562424c37c828a6c3db0e6a2267b186205366f20a619093ac6f30d0a1f46f4dadc378652147d5ba5caf25c3c19e5507f3ea16122add62567f1176fa0ecf70907093c1c35a3f2b6f9bca761a0c658f7182ed3f8ee538650aa535392298c7b1c2399756e2dc3ad6edf0df15cf657b0e0a910f7488839fdd6708879ec939237796e25b097b9fc328df95a5c3eabd9612c1c5c2df0f93ec9caf4e44760e9c87144dbe5ba6c856787321405b4893c733dadc65abc2e8655b90a1449b38a5d8675)
(br 118
(br 66
(k 8 12 0x2532b08a4153e3e522c12ec5d84bc3ceb20adf60860c3da63052f3bccf2ee37130b787a0e27c4161eb741d821064fa2695adc879bf0729e3637d631368596e9f4bc8da32979370f7bb0c659598387591f78adda62dd0f6089130c27b0f0769faba5ec113d87c1ccf7b878adca7a6ef721f073bc89b3cbb8dc745da268f8510b18badcbba5848c4c32cbba8c1d1734e4618c39922cb20e97b0c8ba0e53aee3223eb737c1ce5e6faedce13e4392ec119e9a93f1b12e73a2e77b7c5fd064ee929792f4ed4f55e2654ddeb724697873524efbac1e1f09)
(k 7 11 0x33c919a67f304a89a6972bc7094683aec1fe4a145824c96149470a64c15d9944b8972edbe4c95e5196e38597052263adee50e120e2df01f7badca89ee1c60e5343b9c5be9108eaf6190929a899fc87a6c385beaf678df0fe399bf1b0253888725e470926e25d86f71253285d8cabd9639c8485392a369922e3b9ce238fedf09184c1d7675))
(k 6 9 0x7cb2c5bb4c588752c43990ef945d966443a9f29f24e8ba043e9ceb15dc24849071cf27398999c673212978787d1064f9545bc25be539353e453e1e8cca5eec3)))))))
(br 68
(br 90
(br 119
(k 8 14 0xdf3044250e991d6d51aa354bd3395e75132276d3182bd264754d8bd18251a0c8c8696999c977586999d5e4bc8a8a2f90ea21e62d54d59b391825dcacaf460cd4d241dce4c5f2584eb24dab0f07c98d461466aa1caba046fa32933c59a10e4d92ed514e5792edf39c26e22855ec74538a34b97a888e63ad32bb0a7669274d86724ca710e7f1cc29e4e976a8af27a4c47f379564ec3cc1d0e31a6d820736aa1c92a168dabd32c9)
(br 83
(k 6 9 0x37c9c9a4698eb5d9927d2627b9927c91b78841becf75eb34838eb1196aaec7b8f8c93e4fe67a1c5e845dce7bb24cf5183899dbeaf)
(k 8 15 0x10f13ac30a38f8b7b061e4ca1c7291124ac1978728cd2f65e37986759360e30c9acbc3e4eb318fe768fb38b54134637b90976a26c10f73e4ed26c1e1e971361dd86132eb1f4c30bb4c8bb519ee878f88f92593a1c5e9dd3534e1e2224c98c4164e7134c415a6758b6c1e1e4ba6cdee70fa1ef1d11b66bc50934d4649c3de4f094c92655b3c23a2f60a559f327465d60ea770de0de673fa743487b98e323fa5d861aa551ee8ca5d9a1d4ab0ed609bc7f21e3e4a9c1c8ec4d864989bbed0744daa674db7c928729a4bd4e9261265518649d7a716f9271cae70ce3a9dacf0cdaaa047d8757ba2e42c9b2763a9c4d373b25464151d3b44d26c1da6712d36bd04d7bb258244ce71e27399c33aaa47e267383db0c47cce4d44e4e5524a39d922167d99d827ba6c38df65551378a127b9053250f1d509739c532af)))
(br 94
(br 130
(k 7 12 0x8dd844744b51464d506f349518e951669da4ece46693a46c41ce6c20d4cd18685276a27123a30ceb3364a156f78d81fe4ef714f878a73fbae0e1cc69132c32bccd6fc84908c324b1d7b9be2750f1fc9b2bdd6c10c3758ed9c9ef110d31831730dee1f56e7391121f39769f607f22d444e9598eaddbe91)
(br 100
(k 6 10 0x1828aabcd30919386f0a78bcbc53c1dc2fd222609fa444fd0dec19a8af4448ba22fd3a93246c6690270a3cd2a8ac13f51192bbc9a8913a99af7)
(br 140
(k 7 11 0x10b1bef710b4b87d7b8bb102f7242ed17128a44e1a48ec428f74d95e2bc48d25f67116e3b4839fb094ba0c8484ba0df64d4677b9117ea9c668690eb319c9513053587a221d46fd14858e860a22975d8349143849693a227d9fa751f43dc7f559114ba1522ef)
(br 170
(k 6 9 0x2dc8790f122e775c1ca8a226692737dc2fd0df9395e87842d44a74463a214e76199af71024d4d5a88e33dd0f37e428885121551445221230725688b7dc2fb)
(k 8 13 0x10f21225df63864a751ee918f75461e545117d814e6a9169a141fa97878ef7d976d512e73884a5d213a87eb9d762923be6b091da75a77213f4838c1779357ecc61e1a65c4f78795e6910acd9ca226512e2231d1146a24a0ed1e97334bb3a8973bc12bac9b6a8ba9f69aa369124e75c44fd428779faab12e1be97479317e9da61c3c6f8cd4249b4790921f317e9c2fb0824d52250d35a8838c54fd98b9c7a3f4f71fa5dc8c7085786672d324e26ae13de56fb14908f34cd5820f66abbc8bbec9abf6630f32da4399221cc245de97919093acf769892cc4eb304913dc90a624d5237d8786f274871f477a6a9129dce5c4e11be83244579599892260a2220ca39d5c26ada5f679)))))
(br 78
(br 130
(k 8 14 0x3b9c29f0fe288ba914e44085bc3ce5114814d8519bf551e51357883be4fb3c43e63adf70b3c7d883245d63ae3a1d7071d6df45dc2c10e17c91b7890f4e43c92e5d5b92114e92bc53e071494de7b40b3423e0e3f91141d2e445ce3ac3e8e66f39d6e0513783d34932f130434c44830de4b96e6fb84ca3c48e95e7b99c938f15bc3ce516e579bee720cf61ef0724f1b444939ee7f0deb712788a0ee1538e70e63f994c107373add22c3)
(k 8 14 0x70b3c4f8fad31f61d660c3cfb9a902514698e8ab3ac75b4ca8bec4f9d72539622244d32b261c948992240c3dda668970ca66bec55adc61b95c36923a5468a21e69bdc28becd25347db053239caf5244ddee9cc449ac25da48c3299e6fbec7d96ed370d54115c25d467c463a0aa43dda7cb0ccd19a114ed61c750a3b48bb8451b34698eb3354eb714e43d1d3849f5b92745c8f88b0c3bdc223d0f61a666a43c3299c9d902535f28888f4c82e9163ac334c47b364af1))
(k 8 12 0x11b3f429dfa479b43edfa83a227503ab852e23c712166d1f55e24f0f1d64192ebb414b8b25aa992568787a484ca26425d6e652ac87ada4468b054750a1920d2709b5f7271fa76c3c75897769f63ed9225d273ad3307156769f63b47d9b60a30c7d648eb51532f77285d55443bf449e1e25d3684a26fb1bf051564f8f227c5b63adf82bac4c93e10ed343dd63e8874c492c4d92ef6ab048c842b7c42bc4d20a22e9949c9d425ca246ca778a15f220e1fa6791a5c5bbc43bceafb708b714c1fd0f4bb0c3c8653dd6e23cb78da9cfb1ee232f74b8ae974f27db7e0a3bc21eaa23d0f82a2b070eafd0fd8da8d92cd))))
(br 62
(br 90
(br 77
(k 7 12 0x9f1c6c30d34fbe48787b4f84290f6fc1488be586690c230dbe1fc339f6c334ce2519d4928ef0ef308e2a31ecea25cf11c4ce39e1ebd0691c55e18443dde7183b24999f20af939ce6998873bacdf38a423325ec7428a7c144579c6622aa6927a5190b25ded510e3e487c74d21f2df6a92f2bd7a7790f077073ec848f909238a5cde48d6b4395e31bbd92c1)
(br 79
(k 7 11 0xa31293a984779252151d3f925699a4938bb519093d9a62edde8124ac90f641cf73f842bac81699be28c40b4ddf111317c8eb1768139caa47d273e4fb698e715e8ec8469cc55111969c45ded51073dcea41c77b4cc3888f7102f1176779be758e8eb1be37c9ac338cf139e0a1ce7ba0b076490739c938bb8390787bac64bbdaa71)
(k 8 12 0xd238af4669aa1c4d52047b9de75a38eb1cf4b72837b9d761fc60bac57a4ee726e6990af7083a89f2928eaef8ea1c5e90264843853939ced50f91fd9272b055e93093348cf28c93986713a98228c77212cf23a19d86df1f28e8cb1c4ea87abd029d1ce7b882b555e1d40d596429a472b54c90fb728871a5925eb04fe43c8e89242af4cb0c2bb1f26ab0457a2209b090d31360b25de474e73c478a0e414e520cd2c310f82893c1d19648e73acfb6aa1c6a8832ba0a9594e2885141d7639c146aeef64a04438af3ed096a9be425963246aa22cd474b08dec3839d4e297)))
(br 78
(br 130
(k 8 14 0x3349b3e422b846fa3a43c9f9282910561909c249ce72f2e51c24b9a69f889a493927418f125d9a4ac85a5d961ec4fadda68110616e451d6c2912163189f29dc25b927122af122e12dd0f27d869921e25d024192215d1723d1f12792b9d0f0de5261e93adc8e8a64f506df08dcaf0e4de1f076187dcf47ba1f2b12e70c1d961026f1e31d0f937c3ce51d43864e836792741d0f3dc489ca4b8fe4f9493aadda671)
(br 120
(k 5 9 0x1154d1871d0c35899e3849dc74ed264cb550ce4f8ed534b1265864ac87c759e6999b25)
(k 8 15 0x1f2450e14199484a0e7b9f2959d46f893c1df23e4df7e9ca77c8c7686fbe64e474b987faaac441e927cb05de19e992c4f97e81a6521a596750f761a64ed3e430eaa4be4a811ee3291d44dda7e9f2c14b8cb0456699eb13e4f30f0de618ef0deb13b44a53276c961e214791bd3e53477a64939be87be43f92b92ac4a5bb50653522334608df4899e61a64691ee0feef87ac4ca25c49b7ccf709653b452d3ee1728712a325444859c298a4e888f4939c267a22651077c92f70a4a20e223859694cb47baa290a122430737dc23dc9392e77b2e523de23553abec4b9be43cf74d90723af73947bc3d6e57848a3a3abdc6fa4af9938912c472c44657eb9c488229ecb1214ed678850f91ec3c42a7c8eb941e8b139a456e3e50249c7122e1c5ee7ea4a89adcead3)))
(br 76
(k 8 14 0xa733c790e75d8ef12e57bec8a9552bdde4dc3d82ed0f2429621f6c1214f125c739095b93649ce210b1178cacce4146fa1483b04972dc7586560a2a83bbd0649c579e30b03a54e1e41dce78bbd765142a9e487a0c7722a6fb9c41dde9726cb728a6fa0e7396f0548af41faaf7d92701ee14b96ee522e848bb2aac31e44b9317ec9c3ad8298a0eef3b61e28c44dbec10e593a12977d875a0c48509759314f5fabb73927544b08af38a438782b543c888bbe4a2be0a38cf73bcf12a8f724a155113f482af0f785857a13717e839b9c26ccaaf41c9f1eea793a4414993bf55e1ad0b7ba0ec124e4f52e5db85ca23e4d931738717ea5eaf15e25dde4db05aac9)
(br 88
(k 8 13 0xfe789ce9b21e7385b7d9ee28a6578a3c478ea911262ed1e39cbb13ef13ed0f34e2a32ca311ec10d38895560a44bb32bb420d1e4f922232445e345554ca3bc4fc3cfb8a88f0794fc3cb09c2f107f1e5dec992b34258eb418eb1ce668fb466125ba0c3bdcebb0f54619441bdc758eb7ba3ca739d26194f10cd47a8c1ca9c53a12e714ed3488cb5545dc65273c4888f70a2798793b33de2cd4fa143bc759ce855185da3c42b9ca7499a639c3064e73b25360f2cd232649a687bf483a1e41baced3ed3ed5)
(br 94
(k 8 13 0x1a63c5de9726c4790534c6fb9c3c9516fbc4c18e86120e30a5e1e4b1de388df478909d6691c5460c2ef07f609e2692dd2e83216739de60aec8c83d9929357860abd3610e4b12b6986f739d45b1ce47aec8e8b63386a9ce551850e835181f8cf2f22a2ec6f3a936ef0ce69907709111c307778c94da3c7da12494754bddedf0511df193a906b70ca04a8aaedde7b992c11de75a32d54ba043dd115786fb9c8f1a66f87173838c44df82abcb623ce720a42a8ca21263be2aaf3c867419551ee6f96f6116e778df41cef3a883d860a5d03dd1e6fd14ea5156f110b777b043084f35a152e91)
(k 7 12 0x194792220de1bed23b12987994d3768c339494871465870f2d31d2edaa970ea8d88f889ce3dd09838711ec4a61e9f0e214cafc1d3f3b12f48d074b832ccb27579ee757e83b52eb70229da70a5dca93129b0a05820a727cbb1128a5148af92c27eb84c90218cf75584f725a7bc452e0e2889fa97649d44b8b727d0f759f643ca49e5be8d9e20e48caa294dd466d738cc45617bc159a91))))))
(br 50
(br 72
(br 102
(k 8 14 0x272759fa232b744471325ee28c1c56e458289ca5c58a8cfd77c5c3f441df32d4b89693a8dadde25549b1195b9fa2aab73f4cb3f9074651197a5deec30b11fc53d1e97a1e978389321cfd7784dc1cfd26697c45eefb1e2978f111e97bdc5d0877bb2442a3ef9388f93ac94882c7e228b92d3ee5ef73f88ac1dc22acf922e70a0af11628888fc663a30d3382bdd2f5b8f938451975fa3c478a32b1384c921cfb77a9c3a8858c826dfb155548594929594afd1442bee22232973ec7eaadc22aa2d0fd87a6d1f156853ddf252cb6a1438692714a52725361444476324dce60adf)
(k 8 13 0x1fc8c9869729c3dd567894e7db2c6d34c4e66aa29868aadc65a649ca2ab293b3e68a43cab4166a38b0410f5ba15861da7da0b29444559f66d608b73a8e714e8ebdc43abc1972705627bf55e21242e4efd738c30e2997b9d592e508a1f30f0eefb4c87b917939056f9fd5641c8f08f87bdc3f87f49b7c45ceeaf29d963ec4989941b7ca715e789f641e1e0ce991d5be8f0d2659067d8ea539fd86698778df26e999cd82ab14e768711398b8af96e4e6fa4655535879fd86f1136e70e63acfd3c48a3048e9c539768899fc5d53b4d6e9d))
(br 78
(br 65
(k 7 12 0x1f299156589823e49930432d073fac4e7849cc47a3617a8f839270ce736794e09667a64932ac7b474bd6fb842e8823e6227885d15705029209d4759debd38847c2477a4efb3dd62cd1ce32cfd4b8a745d1b12f0f42d1e2c47e91f65bdcfe20a5124e7ea64378ae24cce19c6f3f9c4829e295b85bec3)
(br 58
(k 7 11 0x479d6694251d334678df28cb703192a3cd226ac34ccc47595e44d9a7787db2c20b3cd24cc4451ccb23df617a79264cb3f4ef4b8b769b8428cfe24a294781dbdd6e21273658cd11e9b77ac4124971bce716c4d99a67498fb146578fb4b9241eb4c5799a4d9866704b98d8625dc24f4796a1c229062c324e2dd8625dbe5a9a4619a65aabc5596a6992e61a6cfe71)
(br 114
(k 5 9 0x11161936ed4144458667893b0e0a6910b6588f61a64758f7619f6b116e938cb7d92ee1)
(k 8 15 0x9794e3b9c46699eb11ec8b909429e4334e13acc337de28f1275786799a4c9dc7599a61982b74285d32c669864d982854b9251095e9174c4b1619833522661a6c66897619d6b7478cd4c421482186df21482b2cb778925989a48e847c14ed24cba24c8f163829dac3186cb2dcd21bc8f24caf1fd7a71069478712152e82b042f4cb57897759820fb38a3d865ba64696124849dce5090e31daa89923cc1082b732e6ab11ec3c30cfe2ac7b0f64bb0c8f384a22bc42b347889320af5090ba414fb37e56e13c8709bc2be569311d42885378cd38447b0ce749944428f123c9b302cd384de082eb26c6fb0ce12bd26bd38820986679398b91d70bc4ab256e71e2228cd849da1c47f61c3d620ef39af4cf21e584f121f315eabc2a8df3d91e4d4e25bb0c37d9e61b853267))))
(br 76
(br 112
(k 3 3 0x324579d4ed)
(br 132
(k 7 12 0xed6a4aba467d993310af6a8f75a99212e6f9db319a9c43187125ee70e2af2eccf5a8870e26fbedaa4bcaf72c9c2161e39d2b5a8ea728e74bd929b0bda49354a58243c919695b61ed598bf44d443c3cbb4bd6a4c460a0cbb39d2f5e93125eb564962ef)
(br 152
(k 7 10 0x10b176fd4e46f9d678860c3cf12a8f13edfb350be788832edfa64d149a93658982ed1d63b57624e7e99d868d90b37c75992ef60820bf49aa5c73a6ac957b544b87ba0d861ef0f4399e21618d0f7b9e33510d5e1063ae1e8710eaf1d4bb778751ee3255e739ec51a1e7ba1d36b5)
(br 162
(k 6 10 0xf92dce70b5256bd93a6c37c6f99d7a21c971e2df5ab0c2f50b739352f4bb6f94e5b9ca47bac908bb3247ebc511081d0b9d7a0eaed05ac927272c4464bc56aaf)
(k 8 16 0xf475a5c4394630d2e831aaaf16a579d415441608cf3896ee50ef5a98243d2e304d5339763049cb7c19cf75e9aa72887b7c8760c9d3631a2ee5a19287b0521272f12a8d2bd1d49a8f7649e2769de8587b95652b521e43c812c339779ce82b555e214b51f27b9ca7e904551ca25e1e53dbe2d4e57b96ec10864e4aaf16195502a5e452f116a2ac6ac3c52c120a3e5aa769ca3e56a41e425b86323cb742d211494e5aaef60905d76d0c93bd6a5d92e17a850ce64a8d3621e870828510f7b8ce72a5c8f2dd864ac4b9ce831630f0ceb717a5ab0ce512d85a4e77aedd60f42d0bd2083d192b538d841ca2d5a9236aa0a3ed7a42ddb211ca5ec441685546d115ebc55f59)))))
(br 88
(k 8 15 0x2764659a5ba0cbb394758ed519aa5587111b418f73c8cea723275a8d0f669c28f13b768fb5e8479112fa15d619c939fc0c333a14fe3cbdc77a9cbb669c2930ea3dcef43d091de87c1c8e8ef395aab72edd63ece570816d7d3b2dc42d0a41e1ebd14373a1ee56183fcb40eb0983be41e5c28bbecf116e3e60f0f085378a73ecf24ed2f49612ef27219c7143e0e096a74783aa72c343d6ef766a5c474961fc730de973a84b32409738becc33be0e8896e751924b9f624b07879e59a324cf7286f0e64bbec379a61d5f6ef6a9da9b)
(br 90
(k 8 13 0x109102bb20c308bd17a71354578eb3be3a7cc44c13c86f1923aabc7391f7cc24cd0de579d67899a7cc747c87f66a1233490a72758ebbd02871116f9356a9960df65aac3d86f90d0933abd0219ca742a4c768a217a67144c210509608c120c6692cd22f47ba1e1f27f83a1c21a12429821be7133b0c3f909879ee6fb340cef13dd966a982af0aa99e722f4f93061e28d7613d66d8cb8c24f71beaf8ebbd029717a608871a488c749621c099c44b9be77926513387524c69a22873941fcc177b24f29b)
(k 8 16 0xd521c3485bb0dda212419cac36aa5cb6a723ad2b0c3289023d8d30f768ed3edca9b19a758a708311c29611be518a43ad06879372134888c7429d5621d2e44536671866059a832ecc23dc4316366a0c21d4e61a3c308ed878c34963a9b1063acab26c9389cce932ece21eec32ac30d0933a6ceb608339faab2ee1edf687992af2ec438f7668bb37d4e1e2a594b5da9d5e8f19a3f46491d19d4eaf478e70ce669931f0b4bb214928fd739ab09212779ce1c5e31d43a8c25855648e70c24b518d31a633c7b0f428ea494769d4c93fa6c2f99a4248ca9e561fa92b7c84b9ce13aced3bcea1e46f90c96b34a3c24eb418769faaf1aae741ccd11e3858297a16ef5d837e32f13ad0922e2169299bbc889be61bde3a3bc83c6430bf4b71bed5494c187a5d02bd))))))
(br 90
(br 77
(k 7 10 0x325093dc14592145aa1277791d7baf4c34e9fc51a1e78869bbcf72648ab9cf28725c608961c65118cce1de4b2228399d0e3bcf743c6683b7b9fc970ce61b7cea184670849369630b04738126234b7bb4d3e85)
(br 76
(k 7 12 0x89986431864855e4d1d49d17aeb08226afb3dc2abc4e357857bec08bdd351352abc58620ac32ec1db07a89e25575db446dde3ec3dbc432482ef13af738d5e24efb0a6f105540bdd8617a412ec34cadd759186022c333dee1867b789de7689abbcf11de73354ed41c75aec9a9aa83c3d0f31097758c97b8af33cf713e4b99f319a9471961d65ef7938cb3b4e74bddf09)
(k 8 14 0x810f16794ecd1cc155923acbb428cd3bc83a330b39d0940881102a72bc750bef733c258d31d48bc65023cbbe3a871d6212d51ca7bb24394650e14683d2c3ee4e555de3063a73abca58d6104a36985523276d2d76eb1da3ae0e7bb0c839ce7d8374a5ee778d530529253074bddb09408ef182f72ecf11763a9751eed33063a104d2eb23646e0e075bf8ece3205eec320e759ce2870794a6a5c51b232a1c1dda2ec5dc3ca5bace36ac250a9f06ab0476aed0e3541dbb4831a41da3bb6a56756190f3c43aa0af73bd9a30ced15e61904768857892f7bc74878c17d857779767bc24a70ea5da0eeb1d678a1e5d85dc75decd40a5c33cc176883af41a65687834b053e47cc1182df8ea12817589f1e2bd2b21eebd2a8d21d49f82a1e71a121d4e38ea055e0ea9f25c4b911579113dced4fa04415be7da2e43c757b9fd869d)))
(br 78
(br 130
(k 8 15 0x1d45eabc4e5ce7b895945e2c313237dd60f65b11e3fa0c972569f1d58649c37932af29243d7aeb0fe2ddce07f93944de60cea49c991fd06c32ad64878c16f878b3ccb37d5e10b0f0ce4fb05d61fd0f1bee71ce839be41e4e538fe6f1d4444cb41d0b50c7f95a5d86690de495825e834af5be2f55e1825ec9460b7d361be831d66f38c9b25c6fb9c605d67cc1d871d1022acdf4288f37c41cb7129be3d8788f3c43c94cfb2ac3ecd2a72c2839bc83ac288b7cce174df29c42af50620efb1be41cdf831eceacd28e29e6e4cd1b8b9d629a4fadccb22f119392e107273aca5c8497839472229f2671d46dbee10535e93e5587f1c2a73b56e4c87b0828361812aac7530dbe91)
(br 114
(k 5 8 0x212b12124884158d343dd8684bb44b9a6e10d25453248a223f5c23de3b6910f6599e79)
(br 58
(k 8 12 0x37c9ab34338d329a6c3ee4ac30c675847bdc6fbe61e91898b0d1133513384318df89c9df6494bd738f475847618ed0ed3dd8675c3d2e4acbd1ee9b3accd5592524a3ddda3d698911d676af4848df839fac37386733c73abc495ce3de0ec334c999966786f6fb84839becd7dd548382bdf63d2b3274e420dc2df5e8916588f2ac478a4532ca7790f7d9bd9a29efb41cb694784b9c929fa6fa0e26e5e97245872d)
(k 8 13 0x15104128bb42899abd133a8a643f5f6e10823b8fd264a75598149ccd4e5f62f5cf691062f4c3709232d0cb3499e1871b32cdf7093d25687bf43f8ed48adca8b7d7a244e13acc34cbc476841b0df65559e33c6fa6ceb559817389b6999a37cb70a2c329a997885133c991f276932550d375840aacbd34d365790f61840a6de31d1ee7da22559e2cd1ac946699121f1d588cd5e9351be61c74a8b34399d619a75c74a2811f27589ba1e69c74a2692164d85161a3a43dd6bdb4935474b71be5ea6c39d0f5ea12eb12e4ac6941dce21ef77db0c1ee83ac46987956145f6cdaa91d2dc1a59e9b1258791d1bca73e4ce41b349f04fc74a24acd2105da2a2df11ee75eb0de285))))
(br 94
(k 8 13 0x8f1ce559d46f8fd578751567f478550dea7a76e114eaf0c91931519a832a86f3b4ea87518730de7f1f615cde550fb378ab3f8fb579d536811317392708773bad461cf0f24ebb0e32a9056a96c4ac97cd4aa6aa0a791e29da0a92b246957a64b6a3a46422a9c7f33d9a43c67438be2c5861562adbe1e2a71d5ee5db3449b0d1e1bc750de554ea41bacbb0fb4188378b35463b41e9f6d31f67791376aacc34da1416dce46506535321824c8ed9214c73a1e6fabc9b788c12dc478fe8cb7d562bc5ba1ef141cb58e78b956ef1568c8b722bb4778e73bdfa83becc086a2ac8a8fa2657b7e2a1325591ef704d8b8aeb714683b9c3d8634c986739f6af0413accd558793b95e83b7e0a0af7396c738fb57b24df1ee7691e05c20a3c7f6faacea23c47b4c348c2769ce23df626e9305b8c9fc8f6faad0a91)
(br 66
(k 8 12 0x14c3dd2e5451b272f734c642ae3216c2984578aacd31d0f75586334be4418df1ee454b8349f2df3eca755c146189734871b0d090b7558ab2db0534d3eeb24643da69abe4ef6a884a5c8ea6c4395624c34bad3f0576b043c869bf4ed4f95634c27da673b54ed09f425ab192aca775873a4c1eefdaa9098ca5c95c3d8629c839df2312b4b849bdd06fb0ef498f7067288f3574bc3c7d935558e3222f73bd2e23c4b53c659ab1)
(k 8 13 0xeb1063fb0c4787f4d8bb25d094c8af1323310f30d0b7ea0e974cd22c90c14d84385743ce34f9194bb2522107488f7719c2c94c9b4ed0fe464ed758b712e3c9b6121bc204de154fd64abc3090b414fd3ace35790510b3f6563d61a5c43ce5618972bd76585926d4cb546a85d8a84d9fc3bc8a970d54b9265d3c87f030b24fb519ee8f1923acf996a1e778a39f30726a8bbf4b78497145dee973a8b72ac828f153a2a77b243c95f21ce14b8e1558f98a87ba0e971468f12edf2ae0a5d1460b741cfd8b9143e61e465077bb0c61926df4b88b9ac8ed54b7559d522cd))))))))))
(br 101
(br 90
(br 77
(br 123
(k 8 12 0x88c7ccd1f2ff19a4bcdc83982534ff3dc9c58a3e7f8f9889833b19a3be4e4c5276f87b3e5fe2c49494297187070a194be43d83f964f3313ad1c3fcdfa5855b7c5587d3aabe662847f8ee5919d263c478a6233a349925d4647c4c8853fbfd072b0c241582888c340c60a9b1f938858f6c1579814ed2998b942889d3a89d214778856f99c2354e2c4853f94d305be930d2d52c92b2a29dc144bbc53710728ab24a52e60d2d333884bb5497a4c870f65b90e7f95e75508af47c7ca624bbc45ecf98f95e4b87520e7197951305bf4b15e839824b94d4cdbf373ec74a592e0ce7fb194b253310c24299b633bd2647c3f98329494f912e729059e91b3b619312622bd628293125e3a46d2dc64a53112998a76f941494c749924e670f)
(br 119
(k 7 12 0x4dcdf48c1fd6276a224bc9c918996f9353b64e2bc579ff154b4abcc4b08b18a86d98c9ceb4725a9790b98a768f84c4eb0b9992d2ac55a5d3793ce43e8c64de761bf074ce62849fe0ff072a638d06c14cc2c875aba5c57c8e4ec9137579be20c0ddc69748e4e0848799c7449d31588a5a6691c9c3fb350914d71cc66a4b523455f216383a733b38c05cccbcd5e3b0f)
(k 8 12 0x81c74819e27507b2169715b4de16ed57c9c455da7c9371e3035387b182ed26ef957c7c8e95f212a323a91c0c8ea3f27768591c6c97cc1c1f52e47662117230ce7b4541de46b19c64cabc0c31d3a93134834cd51d4689da547d1fd92977887b30539534a1264348c93e90aa889546942970b12c8fa50addf30f16b989868aa3a22b2747531859152635f416262aa85c9caf40c9c9e29bcc51320e1c58298c75da4ad312c72d1924ae8e28f2d989e28fc2c99877a599a8eaa246c3df2df156458ce2268a9b456e1ec15795115951d5f95a869bcb51510625b474dd5e30495a0f2d6fd2c6fc3df2ff)))
(br 87
(br 74
(k 7 11 0x1c6b13c45be6a46a9af90cf789fe1a5de3c5622c2771fee37c89733c6fbe4ff9599c93a62ed135348e3979553c51a19ef13dce3589591841cd1a3fcac8988d9a9de777cc3c93a3220a8126495a35ee564cf4c5dae5)
(br 80
(k 6 10 0xed3bcf90b74b9321ec719fc970f0ae4584bc75027c9da6a96482840c9d0b465dae50a63d8f70c66514d3242c2d89e7b439f2718e321cb9a5671a32258e6810ca5fe32859ed2e75)
(k 8 13 0x67a047908e318fe3e4ff0c6f71eef10f931b8d1a4e96421d3a38d0225c4098cb721eef4c9621d43ca2c4e47fa059e4ba746a9133e47b25d020ad155891533c5399ca6aade28d2c9dc7b81e98281518b11b4534f63ecf167a053a1ded5091b54fe3d92c4e5e213b3133dee779d42a8d53c6627787b84b24919eee54c8a31ee78b3c55b04648439ac54959c6444e50f653656f743f0289864e05e3310a7216cf7886319f597b9df1d46864934205ee7791d4690c49df60f72911a4d7ba56c309ecbc8637d0f7dc4c469eee34b9c410c348b2249dc7cb8d1a19418cb32b1de1651a388be753954610f67bc4e5063678f6f738cef4e81d4b63991c32482711eeb70e60c4693ba34aaa5287b8c3bbbd2e7d)))
(br 127
(k 8 13 0x20c9d1be3bdc637c39bbd32106399c51a4c4cf3e498bdd2aab26e58ce39385f0614a82b3b8ca3e9427f2e695a32a1b3dee2641cd4b7dce43e6c63de96831f44c9f30f475be931f21f655c9c272758a91d839824b5f277778988c983bec858a3c1cfe18cf7325373bbe5be49c77c54a5c1c3bb043f8fa8e90646be50e256df4dca9a32ef2868c93d54e4e81a162aa694de56f767a8c2f8674764e1c495be5be8191929638e9a66cadee4383fc9c3192146b7c93c0ca68e3938c0cc51a8cbdd92a7)
(br 97
(k 8 12 0x32458519609454ee0e7cc7c38931274954589d1ed26328f9519fc81894b241ec9a9d865859fc1f464e65192787f0ea713d826b948cc74cb2f7b81a4e3350fefb075205ee78c644cd3a1fdca71c9c7d871789ee8d3e61e9716283832a0e8b10f9184f989fce20ea713953243c2892f7b9f4378e513172a3af73c65e4f434bde1e714b90313a37a5c25cea17d06f712e7b9f30f50adc4e9425443fc3c99c2d194b9461d438a7443a840eb4785a26977687f19d310c94c88350a1c474caa309a83899c648e9dcf651d1d32a5dee2861472ba3c2d1f43c48e8a98c1df2df)
(br 102
(k 7 11 0x4649aa6440c450f0995b90548e1ef11465388125297264ab29dbe25e1e52d1b5bbe421f3137d265b885539772529338d0f2dc2690f94a0d2ef70e628441ac46749842ac493a042471d289f2871f2995188326a1361ed5246f910a3a8b21bc752eef)
(k 8 14 0x3eccf1f21dde272a9c3f90f475e21930f7c9c69721eb71f225efb3e52e4bccf76929097c1d17a5bb4a68b2f95b93526449be4979319aa667cb24a314251a664bc75de50ce32566aa3a1c49792e67c9d9237a1ef714e4bbe49492b29b1d43dee534977cadc4bd2609ac94b9468ebbcfb092a63d8ef47df26a8a9a869aa2e8cbdca996d4bbbd9249d1f40c4bc8dca1d44bb3c53b951713d3c64e9cb7e2640c55d464b9837794f3d0f75192e81c1c4e825e227d29cd212e7d3088fa8c974099422d1a47c3a9be5111a124facf305461951337d073dd2e7129a2de0e0f7229d449a86ed44cf96783e4ea652671977a863a87))))))
(br 88
(br 74
(k 8 15 0x3b90aa733c489c220d037fa2655877206e14f8f7539865b0ab7f8851f6124647786f87bc465234a770841b053620c8f1de9f29c8790f7caad22671ee274f7558c91f660bfc70b3d1e7326641a464ec64906ff478691f49b53903276999e29b679868b1c28f9fe29cef33cc98d8833c47892691bbc3853e48becc39389f13e7f8275c30741a467d1cc9107a329e24ca6cc38789321e6491939a4f0911e9126284a6c6490f1952696b0dee7f21e488559cd1549d033ee12468832adfe1b4465fe830738ca468d21e494daa122a3dbc5c2c712d67a2a455de769153ddf24cd1719e3be2b191de95c8c708ef4c6668998671c3d1a0863d1ee610733a88d879164f9b4379f2cf5092d216328fe912664f4e68cc3c1bca69f7d90f44d273ed0b13b929c27da26f91ee95a1e33b3de2af)
(br 106
(k 7 9 0x109465071f4af084a7e1e17d277fb8c648f228d364643cc3d9a7f877122ab4644586d9991ec90ca45d273da855eef14e3f42fa3c969430f10f3e942c94de620a764a4ca126e0ef707d768a377850a2aef66a0e61449c1e124f88b49dfefb)
(br 102
(k 8 14 0x424fd3dc9a8711324e9d515aa826ceaf93fe5a8c84d9c44ae2a7d266928d4524fa851d4f30f08f3c88a9f52222aa323d193a8f70933fbbc8f41bec3a9f67c83c9b42567f3a88f42be47f90f7cc54e2ab0ab26cea2ab2b3e9334949d15e5158e879f646f113645525136275ee83878af3ddf629c92a6caf789563dd3318e7b98677bc448bec479de425365bc3df26504193e6d9a863a4ef10fe32bbcfb918e1246879167f29c1f4e342a7e0ea1)
(br 78
(k 8 13 0x40a6c648ef8784dd35e27d1925783f9b5421ef0f13667a0cc19c6c93c4fa33c9b2bc34922599a9145b9de1367f15e14d36593689b2bc278ef64841789f413d6e3f9ee7da84f60fae1099579ff2b0fa789dc3dc789ee7d929167fa129b678a31cc7f234c924e49e130f24efb30e0e751095b9866790f0fb679cc849a52316ec33884b13e7907f8399e4fa0c6793ef1304fa850f74d88ba449b1cd564d4fb1f687bbced47884b1c4d946ef30c18c778f4f6af91850c250f0fe91a6ce11eeb73fcc3839270fe7f93626e12f70faef40c7ba1e57bec8e932999c27dbc59e65)
(k 8 12 0x13124441cc148888a3b4555646650c74ad0770838865361329c9826548c544589145483918832c2aaa45f62bd1d09b7b95f2515f15789f48da129ba321c28d1c2f13385196e9591547b8450b0d0631c3f94e7b9f242d1e5b995222327d9e2e14fa147c92343e6219ee14c4384af2cd1419d3648d467d136913a8ef156e114e43d5e679f698a2e5914d7c8a3a1f6178971989fe7d8a84f94d7dd548799e92bc4849092acfb386aa13f0f0eeab3c816d651a5b6327120e4a4fa2dd1718e4fc1dc27f90f61a850afd)))))
(br 96
(br 87
(k 8 13 0x409951d2467b9fa42c42d33297d8fd0f74cc9c9726d9219291099649f44893276a84dae50aa37e0a4747ba32989847da2e5572843df298c5490a1e43d1d7c9f69cc141866661922385fa24ee11a5f6e5388fd19c43dfb1509b7b88b9ddf6959fa71b94fa4149a9da670e1455fa910e6245c2c91c2193277d9457b855a32f7888b0c9c1a64e50e8af7829571374920b39585dae532a344b85d7b905384f943877284451868ca1ee14f86125a30d1743dfa43c9f779ee9727639539949f2232913950f70bec4f855729333edc3054090514228cf29f136939de70c3d323e52d1231bc5c778df958e1879fe4e5f67199c4c9c2829fe6192d465f69f0fd8890f70917266553ee0a3eb951a95)
(k 8 15 0x13eef40c4e6a6244774fc9d0944cf922623def1d047bdd221370f4bccf0ca87b849f42b9410eff3bcee40c1a6aa82bdcff3bcc94d922029945c28ea147bc14ed244e224467922ed5086f89b77d4c2ecbc9907764922690d24392241b84ca9d10a474e63f8429fc874890331cf73bcff10a82b7c7c9c2779ee7f8e13ee0a3b388df3bd0f21e67c4c26cceff0df9a9da7ca443b4ce20dde729195261e7f949242a4bb4f96fb84ca8d0ab8281fd9241bdcef3ecb2245421fc38d9276a1cc3264ca28430dda911327d986e53fcfa31d05394911fa4c4e18a8c31f2e1474475eeff8291d0cf83a2e63b848730dca710ef8a9073dd1d729f488a0a32476a464e1194bbdd86654686f26477c9c1fd923bdf24cc250527c7d93e3dd1764a0a4cbfc7f832a5deec31fa7d89bb249f24efb7f840c652377b852aa3))
(br 87
(br 80
(br 124
(k 7 12 0xb69327d26a26b2b3a91d1327527cdf82a348789f26b0f3867a0ae1ce67370aedf041858df7ebdd0911aa70e61748297958fd1ef334247ba5dc69526e4c525969fa8993b192f726f1342d2b999950a75d2c24e6633387a36d5)
(br 103
(k 6 13 0x7127c6f85318c8d1fdee709333d93d14df69d21e28b053c4ea7d93e9492b43dc29544c51a6692b942291a3da261963a4dd2744dca4f9f6ed)
(k 8 15 0x7b8f74751a3eb94cd264464ea3ebb4af9fa1ce1e11719779dad508a468954c9da3b48d264fd3ed2d3a9921ccf73851d729b48ba6e5390b37d17385da4644f7789aa4ae1395fa2049927c265e26fa345389993bb44ca2e7eb947e85745dded52fc8c939fe77a2e21d4345df624ec38790f3ed059983253b353b4234ef4e9da7da32750c6769137db9445e5a4ce1e729de76b566243ce53541ca5729e4e8bbec0864eed47c89a3e5ba1ef109b2b96e8b89d0ae6593bbe467b12777a2e728f1065adbbc87a4efd3ec258e237929252d53f4f6488c93f4ef3e9f62564d95cb4c64eb332187eb942ca32750c27e9eed52644750e6a932650ea4a9aa54dcb2b3991d0eac941439936ed89917246e121e3abc448bec385be93bb48785b48a320ed556d265204ea4c992f761816e17271aa40bdd0526499a1e4fa4685bbdc697)))
(br 78
(k 8 13 0x154990411dcaa0672316c1ec3cc6494348cd36c91867d90521e14c573a8951a3c9c4a59be28677708ef394e21dc9943c3bc95e265073389113bcfb3243c9228e9276493c3892d4f622df9184d9e44bce28d0ea49dcac9989b43b845409be1c3051c30f3b49f3c87e9be829c4a73b51a2044db7c39839904faf710e4cb859211b3927c408737b9c2c97d876a3a4cbdc2ad0b475ee1d54321e361dc32c6e46df43ca713739bede2cf15626ce33c90e19c7316d2b26d02104788394ac870b24671bbc219494a502fd08a3a8c9348ce9b3e89912b394831107d93a5a4d61e33bc51d2f2b0a1e0bb0f3c839c3ce54cb84ca1ca95c44859dec90ef3ecd2648c4326567184b4d94e8122276a3a5398633c753ebc4b219c3c5024fa543bc7dbc4866183723dc6359d44f5f630dc28eb946186930de227a3b7dc14e297)
(br 74
(k 6 11 0x48d052ac79156234c26d07eaacfb09f559f6e1369332464ce5a3ddbeab13d87bec9cbc5f219cd513355be4186d538a22789d49f0e38790f4fb843e4fb9c8f98793e78a4638cf71eef995a052ecd)
(k 8 13 0x12340bf4f12624c5ca1a5fa7d92739491a9dc27c89f23c9b28a7086ea778964908e53092e29c65789f44b9317b8a725df248c6fc9d171e24b93d8a99e9c9a4299f4919598ab85fa1a47eb8451cc51d729c4277151e275388788d25f27670a2e9cc54ca5344bbdcfd11a1b515328fb2747dca3fcf93bc9b3f47bc9c77a5c5364e13c4cf0a7b7b87b184977792327733424b8b0df2711de88995aa9120a20a6f25d3e0f6f108271a5cea2a28d098a352220c3c40c15aa48d3112e98bdd053946d6488bcd5051864c66a3d27217d5622d2b4b8f625d2b1ed23789d493a1282b243243a91b31186948f271a5dee45c6d24e98b2497235de1fc31d22ab21e974148d7cb54e24a455c549d9da77a5d09414ff05f3ee46c93299e99))))
(br 91
(br 80
(k 8 13 0x1277ba14899fc989f244caea4ae149cf71331f34d87a570942bf43a8758c9e2232751947d3f89b20e45cf29591933dee849d52e475071c24ba56792d26793783a331b19e8e9f2f712f0942bb47b92f33c77a0e679663a3bc7b13c769fc8f11e979e277a5c475da7ba124db3cea1ed0748cef48891a668bb84f710a3a89b1943dc8c81789077bb0e1e9d1ee3b4f78e88dbe50f8993146c87a150325a43dee9761897bdc9f93b5483842bb447dda91a6cfd938f74cc53c14a6c3d3748e3a41c51266121fc3dbf5171da33e0a8ea32849090fb3391c0dc2e5)
(k 8 12 0xf90faf74da5c830f753a2eab0999d4854d8215eef93854ef110f7b8977c83fbe60a21ee112e25d0f4b5f25ad3378cd41fde24b9d44b5137ca0f0538a64445ca778c3266f70f6819254da267987839bbcfd25af75588b26432b0d090fa4c461c44d240bf49893b195861f51196bdc918b8cce1e71bbd2e7687bc743e8e538b0c7921ecd44c8b849d2ee581b860a29c9c86d25e3a9b334911c23d9160f6777692e7193122c8ea5d361b43a9ecb6a5d867121e8e8e130eb69383851675494a72449991839a1ee123a8767995e29d))
(br 85
(k 8 13 0x28449d317b8e33edde4da444c542e519e27ccf7f8a71c6479be21d3e6d11f6f867539eef94886fc3cef45cf71197b9171cdde4dc252e950a16f94e49cef384419de538fe1c65943cc4da1943bbfc338fb4a90f3b94ee11be9b67881a5477a6ca74ba7489876c249b287133892a1442aa1ef917c971b4d5135789ee0e1389947ba669b7ca447d84fbf5c21c297789ee956692b26c848e570a3a3b434a548d989b46f9137099a974e8f119a4c91a6d3948288d11ae1474da289ca6ac8c1c60a6a8d5429fe48be542c7)
(k 7 11 0xcafb0f73793178b3498867394829f659468ca9d1ca7b93210cf94a89547c4a88d989f2f73f9173e4ff1aa989437cbdd221ef3148c7bc1d3ac925e1bd1f2d8c90d53f5193790e917b93123e6f3fc1faf737a4f0751a84789c69d88cb249dc1d6f37870c1c394fe1c4952867a57e0e254cd8c936f79791e97)))))))
(br 113
(br 96
(br 74
(k 8 13 0x30a4c45cde7da8c4587d50846a0c8496a7751bbc4597a2341f5de465feb15d8812344886f2327d46bfc649577db85468f0a1bbd6229f0912232612f722eef04d9bd921fc7d24502256648b51aff518c90c93791f0703f6492958a0e5dbfc9aa522132d45d623e91b0f6183d909464ef4091aa370a5c4d899236123248ba351320e7b8f787b0c9158892c3dc2c721c395ee4d5391de235fea111377a1619c40a3dfe972f65a25cef12eff4ec58c24e1067a6a52b58c846aec2345eaee4efd3be4625c4e62b570ef2f23295a22f73843c822d54de0997ccee562c529728673e673277d957266355539ca8eff17a535fa5c519355fe7bcbc4e6da2648d84cd43592f3eca9d564e496261024cdb5fe0ce8155cb1356132928e1e430a5cfb33b861eaf)
(br 80
(k 7 9 0x109132bb0c34266a7c9542e8ab7da3a21c8eadd1a0fef710e3288aa364a747f8ff8e84798e8d64b9452e3a0e6834cad443c48936f75584bbfcef51848b0d1d12b7c9ef2744d6e1642464e49e1efd10f43932ff07187bdc4788b48bbd5ed5)
(br 77
(k 8 13 0xf93bc9d08d849863ebfc5b8d5778af14f57bf45bbbd1b2306a91148a3a8d99846add8684c642f6663fe5a919de81aac6a90713a3fdab4948897162ff7290617d8e23446b955efb12e11e3792ea37f88f2758e275dec920e1148d4b9853fc47bdc4ea5c4cc997f89d4b99d561b43e87f24556bd06147aae4d65e84a355f0f0992f64e43c670fa4751a7125b137f9f21f50f18618ce20a233b0eb6898892355694bfd2e272f94756e163292968325e9994f0de5787d3fcbd07a5c74468bd9795f0f7b844b245e4ce55c3c7ba4e87a0ddeb5)
(k 8 13 0x3fc852863fd1ae53548cadc15ce548870bec655e832c2409cbe394e277bfd1d46a8c779fa4544c995f612218d32d54b83e9cb191154c8e54bc3c7fa1efb46abc578459c47790948995aa454409941f659489557a0deff3847fc64fb4250a1843393545cc23fdf64c9951aab0b23fcc37d863986656490a384ff87a743f93a08d6abfc425ab190977f9c2fb5191943c9192ee529e4c90f245f6bd5791d24e3f9b4fd1928b9223f5554396e9d22e7b9177f9f623d5ebd1178c9f624d1787a344b90f7796e0e2f73bd0ed5558ff26a4d61e18c4d26430c9a266a1b0cc6c97fa26973bc7badc44d32132675e824eaaf78eabd6a89))))
(br 94
(br 68
(k 8 15 0x26c22dcebb3dc439ee24ee713a42bdcc7244ef4d976b71aa42885354fe5d96a458910a67d9e43dd228b478ef22e5abdd6eab1fa8d9ee1ce7f9fc2148fa8a3288bdc41e628888791a0a429c2598e8839fcef206ff418ef11a1fa6941a427bc65053ecce1c44be0f0331c88a2c77c6c4159a88bdd92334819dee70f27d41441cf20df1933916709faff5da9c1e877b9caabecce3bd115d81e64aef3dcab2971107a4ca228abed1e534a68b2e706739bbc91454bb5b9332672324a616670f159928ca45b9caa951959228a90f98bedfaaf)
(br 131
(k 8 14 0x3bc176c761ac40ee357398e334fe70a8c9291b3ed864c9fe53c335251ab9cc90ea9794b1232d7f94555dc2fb51a3c4188b829571214b4df4f2ddce6482ba3cff1bc90b249549c47b1df6619398790323a7f25eef3dc7badd6a9b127379451feaaad490c143dc8c8da42e73863a51c63bf50347451bbcff0793f4b1bfe324b56a2be6f7dc9d0612d939274c446ad696ff48c1de9d9c59a6183e9172f7fb9d7627493871778ce9b2423e96a4a9ee3de22cd11196a4223c875d84d91a43a8c9993bfc8a87dd8c9d93b8592a7)
(br 138
(k 7 11 0x45a2ee73fc2edceb522e26d2773821d8c9b2668bc9dde7d88b23c4e5364317d177fa8c7e96a3c49ca8c43df67093b78bf52a494879cefd3c44aa1efb2fabc3e9033c51eb71237e9277d91b8ba0646c8d95e708bb89bc503978aaa0c8999a73aecaf778af2967ea0cac8339f4af388f270932bb093a972f51b25fea7)
(k 8 13 0x2d419d326aabc2d5de5798ea310648adc1f6a37f9ce92932638995b90f3bcf13ed5e8f1462edce7e857cad2f7d85a964c919cbb7fa9c879762dd272a2b1a5ae72a2ef43d362d44be3689b9c9c935b7c5c95bec4e5461f5763fbbd4e2747388b61a5442837bdc4cb9cfb618fd3bdc2a72d428dce5b8978fee793a661e2a377a3e4e446a667da443892f73c75ee87a6e9a7b14749cf1578e75d8e13d9432adde1bc4cadcef16a4c8b55babd3645c99c445bcbcafc1446e5e938befd3ec93abc8e9793d8878dbbd4f23))))
(br 90
(br 106
(k 8 13 0x7122a8d16241642cd0a18fec97b838bdd9a89831906cd7792b1ee93b24a592149e3297aedfe7d2bc24ecd2357621677b9c7f9de7f518815b839adc0fe657b96ec3262ef08166919233512b2a5cc586519deff4b9310bb409f4af87f3887bcc592cd53a24206593e8b72bcf7348ef1ef073c9321a44756e0dea7649f473a64858a32dc4a2dcf7394c920a26621d4f7097418f2650e6939467b95e7d5889993349d4eff27caf23a30f274b592ef1ce39d6e7fc0c979293f92e4c527395055b99a12f0552d314bd078ebdce29b09b4f87b9d49f1ee834b896a6cc32bd2739428d274d92e25d5ef75b87b23b070fe53a247ba5d0f20658dee9186f4ba7d9aa1)
(br 91
(k 6 10 0x53c74535f27344c9387b25c5893dee0a67f0e62ecfe41a647c9069726c20cca3dbdd1212f8d89757bc48da3e5793ef928e419434bbdd42c3)
(br 131
(k 8 13 0x51a04752c452dde52d3e730ef409629489f14b4ca3aef39c244189f1f57620473a2446a9d46125389f4b0932494a307e9f38a56121fe7140c8195f3d9fc8e87d389294761e9f1557fa522646f3fdce1e4892354e4aa8d36c91de2852e544974c962192ff08964a0a4163a3a936e7112ef518711124d9bc4ee3ab1538a8a764a5fe8e9fc50c2c58a0a265ce9b3bd3ecd0ee4b41ee4e6f0e226e524c976ff1ef0f4b9293063ed3b4d92af72ed3ec3)
(k 8 14 0x778734faec7bb0c3ea9c1e28b3f849cfee74d83fb355606797909334ff23e97a127fa24a1739fd7607f98b2446d9261a54a12628ab353e12b98a468acd5051154a94707726a27270ea33b9cf744b0d5e21ec30ce66abd2e9911b77839cbc4fbbdfe27c4b92a2ac8aa633934bfc589212733153963263033c5093e48ac7c53bfc9573a6d922bc9abbcc945c5a62e7f91d77a5c588ea5789977a533112f3fd925393e77c559aa3))))
(br 91
(k 8 13 0x23cd511e779fa26dca971ee1f5fa1f51e53b9cf1264999336391f276f761a265248344c4269abb0f6368aac324470897c6d86544fa24e91aee127ba15fa20ec772826e6641def1d44c518fe8bc9c4da4e46e2641c48b9dee7d0d62449799abc8d84bcb64e1f297a4425e7b057bb0d036aa848389b122f99187bbe60a1f49126c4c9f28ec25ce0e248a845c5422bc9b7ec8c5087b56ca77b9270bb1d19c32a45f283b9c246360e31b4cdf2112911c4a12431d7b9c272c147391d51c9ca3b2f27e364b8f929b1d15e3f8ce8925c9f7b87b0458ea249b0ea9107f8ea46a793bc5869d)
(br 93
(br 80
(k 8 12 0x26498c5c66877cc5230af7ca553272cbc4793207b61c169a39e461226195e957cc6c6187f818c37c9ca52c9d9ca96d45fe025506977fc24c39389ca1545324409327f92d84a55df0720e56d23429232343acc41461e999a963107b29c41f52e0fa1b83a565258c639ccaf1c44889f618995792949d2384a5430c7173a15f24b527212ff12e594e30f709ca03b398fb0911eaf2443fd094c9f27095495a3691a325461e4d52321f293bd1984a148395e0770915491b787b2a2993ea5458b969afd)
(br 74
(k 8 14 0x3fe12e72bcf9414585fa51a5a39e222ac51a22839df293a91743c2be22e72ad3229c27dfe971564fc8d2d6ab3429932424fa5387b6187fa9c7321cef1fe77b347d20e466064e5de3e9193552d28cf97f9c6c23e4424e2a314ea1b5494bbd2239c3ebbd0324e2ab274b54e99bfe2212e1fe4677b35e2c90ef31d0611b07122f94783e9c53e789563c42fc8c38b9d5e0eafd21e631aa3fcce3e51eaf15b7fa1e23cff83b0d2eb1)
(k 8 12 0xfd35445d568f082a16225452d415aaa72861097fc9d4e224389aaa73bd9a41c225fe49c90a5a425214449193bfd4ed546b242bcab6a9924bcc978a0a384909c29f18e384ef4f8a382b241c6a21c6c21fe9f98b54e54487140c8d2aa3bdce1c438bbce7648e73bc48e6b17788e73fe0acd0fa3887f919312bd2f14ba8bfdce1fe0ad553a647f9de27cf6252fd1faef111ad8656abfd034b866a5d0f232ef839f2b1)))
(br 97
(br 87
(k 7 13 0x97274910954c4da39448e4f434b8e77c9c425d3a6695525c1e8ce72a0a7893e9d448752352a254f92250550a64669fe164cd285127c92a8a818e22ff177227477ec3d2e8f1fe3fc5c52f0f4c89189c8ca1e3dd27a1a5d42d5)
(br 83
(k 8 14 0x19241448be478b25ce2743195f4cbec6a8aaa644693264cc6d564bfe4e7f24e12b2d28658cc94b64e1930599c44158e511a84b25194b4a193884b2666d57f88cb54fb2549d4b4aa95bafa766f83a5c4b51e264fe0f67f10b1b93850bf65e4a51113af908f7db251d4152f83b1c728c910a649fd6f0cd82a3225c9964bfc9f889433ed337e94323a9dc14fb0a1ccd2e1554bbfc3fd7c6f93b25aa1b4216be7e9bc379069f20aa5afe0916ab24f1216be7f8d8c939cf1099649e226493beca139eb6892226a9393253273cc65e57c9d99224e42ca505af9bca1a7c554de0d537b26be2b6432a65b7dcbe0ef7)
(k 7 9 0x9521448d16839266f0834286f20e7ba2d2ac70e221efd428275fe3949d87bf449ce292c1d361ee5361efd129446b6ff29e7f92287c1d2a971f63949d9886325a8b26a7eb1df225a8bbec274857cc6c7092f7ec3e0e1f6e714b88bfc7ec1c44dfa83c3d2e8f)))
(br 99
(k 7 11 0x11527c39cfb7c8e72351291a7444a36112e10e2f97ea847e9f60b6897889573a0a23c46a253a4c43999a893e542990fa3f4f1194fb2be4fa159a3edca214959f47d9093e92270a748ba1e4d46538662464fb83b3457b951e21413d3a43d0ae13941b5faaf25c43e0e988fd91b354224e46891bf493a530739c2439abc1ec9741dfae12452ab1)
(br 102
(k 8 12 0x8f27cb2a5eff1aa26a954bbdc738979178da2d4e1b4a309b73867778479f4a17ba7c48cce266ef45a0605948b55250f2657ba9e620819bd36e7041c64c91aa3c398ef8d929819097b9469f0c919daa3dc673c84899546495234589f2847093938a468342a9e0e1b4d51dea3143838fb10f318ff45d6d568f21e4b49dc1d469b0e208a592e8a31c4d532877994349c50aa74bac442448d4787b85114a84512e40a2295454e22222062a950f23a8714952eb127489478894c4b15189b1cf3148c7d43c7b90f918637fa5487a85aa224989132b0fa970f1389474aa0a3844bbc512751424552a7f92e82a7c3551e1f5429292a25c82a85124ccd58ac3d32af)
(k 6 9 0x48a3c9b1aa48a549d0e224e3da5cff4a832a44459f49b6aa9c4191a4892711e7cbfca74da8c136ff3a913266ff11e990f97f9c2a34a87b8fea314ee14e8a126caf8971fdee4b447c3dde4da45aaab)))))))))
(br 125
(br 83
(br 100
(br 131
(k 7 11 0x1293f4194fe6f9f23e52993a6c408949f448a55621f440b547b9c4a35ac2422a1264edf31d0605f6faf490a4eb551bfc829053550e1be71445215e9093dd624eb3437d9a18d4264e9551b847c882c9c94866c9e5e4fbdd0348893b343fe4e7ba06955192712af741481b853ac3)
(br 111
(k 8 13 0x3fc255c2455fea3232264f2cd232709130ab2f46838cf52a8b0d266a4e25491945c29d10e2c2796687122697b84ff45a24113270c64da552211284c8d164ac6d0ba48cf9328a2910ca458daa11c2368e243a559a17445a253aab0f2448e24f48d0f6893e9614c443ce511485fe0f652e22950433885a896691129af1335130f67c83d99c289e6c618cf94ecc536b5102468f63f43f68b2f07d45d5d370fa32c9c468f93584e91a67055409f471284f733218235164312f7e8a2cbd1a9884f6c3234a64e9a9ec4c88d67a6e260d289086812d4f922a9190e8d2563348d2f6b21649bb79ed460ca40af44dad44859e8aa34998b50be8d97a0a7ca2526af)
(br 106
(k 6 9 0x30e72e5252739ff15146204b134dde63ccc7f98f09112109a5ca49acac8945e62f712a16cf75a8ab34c3695b44bdd221ca56d127b8f798b0d233f8c306384be54727)
(k 8 13 0x7d0ca38abc95384d31e230d3a7b8f73c52a0cd99cbcf13bd03262f73dc444be0626b3113a897b8f74958e4e51348ccd4cc22586939273dc942266a3c64a1c27b12378af4ca043ada25cb2f4555e99222285ca49ce53840ce78a4c9a9ed5e1edc35b448ef22cc708baba4e3c65e2f46264ef139cf6af9184952f78abd032c5196793b15e8bbc62afd117af91e489c24442754b254ff1749cf76186f2c69db9c4ae72f72b63c67226a897e8b7bc6467cc9c5889897d1a4c478a7272a351533513175793329629a8d729f29392b4ace5fe254af3847fa6c2f55e7f99a708f72d47bb94bd2fcc4195e255dcf231ce7b855728e145ca69c2a2a628d132cd5789d902a2abcff3356a890af93be65ea3))))
(br 94
(k 8 13 0x57cff31d0333cef2a2087bbc8dc22af434de26297377fb7c768a3778a37f91915b9a912a29ec70a35bf27115938c740d07479fe6781847166c8c54c8d91b848aa6eff0989c4e166a4a46c9dbf470c34cd2e23dee938234793dbf492a3d5e0f69390c2259a4e9c2632bdbe25c3eb7ccd4bd114ecff4c44a8f20630746b854620ea31e28f22e18691bf5e2af2caff33d2f25ef707fccc862d4cd25cc657b7cce3b4789c28f24eff33c10a43165708dd27b18891c3072c6cf7fb7d072b)
(br 97
(k 8 14 0x3e43890a0e2ff6691a910891953a6726258b9413a599589d7292b20c57b949f4c872c5ce747c9419a8f27d8e145b7cb62e2bdee39dff1108fa384cbc43db864e5349f7b8a107b57c8c7291ea5a5c46c562efd0e59b9fe3fe963fc388ca25df2992864e2de50c9d177b9a6d519a5853a10a589556a92a355429713966a25234889d0b66a9a6894f81652f4b958b0a5c4c4ca9588d385129d0593852e19662b172cbc3dc93cbd3a0a39398e59958c710ad324eff23d06818588654eaaa6ac9cfd2765099af711a444f749e763dd9a6acbc9ca068f2223564eff4884ebe41834296d4258c5b4ebdc468ed50c0d3f07)
(k 8 14 0x8512e9512a28e560b695498b20f29b23c2bf073f91e4c5ee13327778e17f99e831ee8aa6a1f44c5ee6541daa9158b34285ca7c92219c888a1335ab5f27cff098c9d234ad3a20d236a9391aa8324449d22f966b7d561ee67a0c7ca127d25aff2bc51b94328af768ff7292a425130ff2748cff6aa4562c722644c4b51a9aa32ff4c5be8184be0f09098bbdaa8886783a6c45e7272abda60e219e22690616f946f911141ac4958a19ca12969ee99b559ab5))))
(br 80
(br 96
(k 8 15 0x8d25c10a9f4adf228d9232411ac74cd46e54a449d0b3bd6a9f34dfe899cc469aa24d2e7791e1bc63be44ddbe7bc15293b41cc389bcef18c930df358be7f93b5556911ca3e449bb5560779b5f2768831cc774ca7d6a056ab64847b9439943639eeab468a325cdf1fe9f13224652f7193245de6f88d1fd8e15442aad3e4bc9daa9b0f9429aa4c84dc3c9f4b87b12a639bc9951b0c27cba27dda7283f4ee1dd6a9f16ae51f5322647b0e63f8e26d6487bb248ba622269945d31648c722ec9a6b94f90c22429ca2655728712267b1bc7748c151aaf)
(br 90
(k 7 12 0x710e28182d29f43ce3297bb0c33df2d30930fe4fabd9e0714b9d49ac3c949369f61a64699391ee155ce4395ec33a843b4d0645dcaa320a0ff1320acd3e44acd6af67b7cb5a561ca9b6992905f7ba5d861848525c3e89b1ff0f7c89b3db4d3ed5)
(br 87
(k 8 12 0x43c70ab6c33e43287b72b24ed2723dd866684564853247137290b2164ab1c44ceac933c8b849dce5564b364a990864692a2f9ee1127cce58e6684d17c3985f9ca34399273d9f29d24e32b3592a30a6cad393aa1e7284a97c2fb95621ec21939ada3425dee93a7295618e12cb0f6687517d59535a4a7215475a6a24a297f3be3294c8d92fd10242d2510f230ab3524291c143b8e64d8fa50d0e4783b0727e9f5273da74a1889c8d5b7ea3592df)
(k 8 13 0xe51c2cd3f4a3143489230ff2f33d9a224f933c9b1fd3adf1de26dbe459eed50e79284da7ccd7e9f2254993350533c9b10f4392238be47c92282a35be266df4dc989f23fa461441da242e97d23271f25fe1f1307926b312fb35aac71167f99e41c4e8e584a8cf709abf6127f8e70d342e0e51bfdcac739847b948491e9d33d36495c227442b1ca58518790763a3c7b26a0c72f3a84ec2483b8559428770c68321e7ea3d2a97618991652c89d6488b0cf41a6464a8c8b2520e48c92c1c4bb84cf41a14988835195687b559ab1))))
(br 77
(k 8 14 0x7b1be4e92524699a346f87d3d9129d57b244959225c97bdd9e8883892afd699234549725e655185924ec96aac46f8f92726aa643f906b1518f920d112721a662d56988948d3306757a64449317cb7d92b510a7b8d5262fd698948af0f0ce3dc67878f164bf44bc455e1aa9789791923446c6911313d84320c98a46514ccb53b91e4b493a0c468a2678ad1d4667af419eb12f5a64b91348d5e12a91518912aa9392e9d10687a34cda1464ad49f288af2d44bd6af94a4e12521ed0648af65a19eb10f949d4615d5e4ba4494c3cb51275889b9dd2757b24fa25d331564a546919933144c3b8ab26ea358d474885ab4c734fc9daa09c6907d6a8329dd32264de4e8a6a5d1aa31222d5924a9552ae93b250f1333946abc3986f9cc16b4d235aa7ccec1)
(k 7 11 0xd53fc7bb3c19d8232430522d358a7c7c8418cd3b9c3470ea25f312f93342c9e90d2e8aa457a27c33bfc2f9f24fa4484a323e448a7e4ee160a8c10c979382f9aa916f93145497878f149c3552284b7d92ab08aa62fd08669946915e8fd22b396693e102910d70f0ee14cd619c7751a7d82af))))
(br 77
(br 100
(br 90
(k 7 13 0xa721e29e4ed324e731272f8e744a0e99056e0f21699574b8510a738a5cf999851246839cc9712eaf1f22890e21d12d393b5433963ab9374bd234ec87698d348e1e1573bb4c2f50f33abc31a5c879987309a9529a7d224832769721c2ace6919fd0704fb595741c673b8999e53ed393b04a389f858ab41d0f42d1fa984aa7ca725e6657e26df)
(k 8 13 0x953546092e23c44d1e38a5e66cf24613d2725c33cfa7b4e8a699c4a613074a84a9bc609f4fd41daad31a64ba227e87f25e0ea70e64b64e1a6656a92a24b2f4b84a8934ea3f536f91eab26a7e896912c192843444254f69753af43284ed14fa49cbd0670ff3166a6485a269987d7ca3e4a28f092644ba4f3b4944ba4b1329a25e4f332664cc3ec9f27237e86548c1f46a2a93349c496466732af5824cc6742c9711b136f8c144ca5be4970d33dc8c3994e3064a07f919ed332732649c9899cf61cc2bc9d821ed2f3314e938ce4bb7daaaf))
(br 94
(br 135
(k 7 13 0x8a4cd32af262ab1299894d4c4b1478e74cc942d5477693b3ac8fb4cb594792c4d4b3dc5a8771ed5f339a832b4c20aac831f65212e7b91b0456e4f071faa58a390c8f8eba3ab673a995b1822bd6b393f6262df3161c7ed3c60a8f25919394a523385154c425e9b1d08654c814bc9666b7)
(br 142
(k 7 11 0x16b23ed326f45123539115abc45a9e269bdc2a95e4bcd591897a8c88c6483a23233554e123518b1839856a2a71192c9c2774d8c9cf090a3a89391aa98a5e3225c9ca47315a89d2d4338b59c8faa37889ca5c3ec944292ed54c5a733)
(br 156
(k 7 12 0x8315e1bc979390675d8c4b95e499063ac5a9ce7315683a0e4f531da297194196b106a778a6e58c3ad2dce125a3c2c8acbd1f1479ba22eb12d3acc151ea7275aa8c7589d96857ad4ea48c4c49d2e1446112e51cff5366e675a8b50c225cce48cd5e333252609620eab111a3fceaa30d537a466619c195468cc9d317691521ce721428962d50551a4cec125f0744d6ad3)
(k 8 12 0x13720e7f8a74bd2c8ab4c519822474b88a0eeb1234a4d3839e2a89071eca5a8aa38891926aa2c45294ed83272a29d869ccdfa4cd236a9da83897264ed88837b0453ced3dd094b9cea3182ab978f10af25c96adcfb4f15e304d512a6a9bd2e2c5e3330d32ae4e9992eedaaa445b9aa16e7d4251a1fc8f5592d424969194c64e51212938fd579ee75a3475923a5a4e30aac8caa225ea341d622242c5aaaf09a3e891945cea398ad4ea2d52312d5aa467ea12949cea31562c5fa3052351c9d0747))))
(br 96
(br 135
(k 7 11 0x51c94abcd32853b11fa9929898e1998a9a2654ca38555a14a59da6f909226ed1354bb856e24f5525d629d113425319a88753498a2a93cd5fa55cabc9d39769c28d0656984699d5e952764c8ab25434a124fa64449094c4ce5ba266fa366a47d3318d15484d348d137695351c34c6999e4f4d37d0748df2b5)
(k 8 14 0x37c6accc42d1f51d275186a9327ccde66b544c4688d5a8874a962d30f788a1642ea69aa76948b78983dd29a5c7c69ced37147230b1928fa46932246a3768ab5a9bf27aa89bc7cb50ce5bc2cf713596a33270b53548d5196f2344e8e8309db5470a54854b89886557a23234651a4d43db545b9466fa3542204938d54bac5a644ced37c4b9bf2748d5691127428df1beab16f234692a232950ed6aaada60e23b4b4d53ac4683321ccc266517c9da214796a8794ca227328a8ac8c3f9271a4d54290e4688d4ab4d6a9f))
(br 90
(k 8 13 0x9dabc27e469cbac15f1537cea4f8a1225139c9ef310f22be46909cf1d092224e2272511d4857c87128c22e72839d56220c41a1e37d3e51d124c65e91cd497a72f941d3247d3b10e1c52111551ac4eb4722a328414493250ce444875579ef1d0fa24675588753c9329f6ab344f8e243a72448a1093ce6225bc46c8d278e9c60e2723fa467515e8d0469f3279c9230bf274ce3a875194b06775a2a3ad234bcfa1c497a86629f22a3e5424684399d1242ce50715dcc87398a7242c75aad3)
(k 8 13 0x1192ab39146830d37e8f683a4626e91c9c9c9eef151a74564f19c9069527c195466f8e76a839a7c7ca1e48cf6794c8919c4879e28f1153e8ea48d9efd1ce1f61e990fe4e5ce7b92ed503ec65060ea5141dce39d424b92519c3ac24caa358b344e9da12578a4648c7d2ca763a41878c74229c30f0b28e8e1329d43290237d0a08a71215c223a6f37d2939c7d3aa44228453e9e229cf743c7d328aba2d091f4eab10717887d20c1a9e48587a659a22d330a38c851d2dce75ac43ad239092328c9ba471d99a5a9c94b4c5be7ba85aab7)))))
(br 80
(br 93
(br 90
(k 6 10 0x75a8c84adc56d4f518eb83a05350578389741d9a758419f56eb11029691b0a2a337ce6f91f283bb45b9272f87f41c97a0eff3acb73999a99)
(br 74
(k 7 13 0x7f15edf0f6fd0bec128c1cccf1ec8e73a644787fa3460a3ce642cb111ac15799a23d2e67929132c129cdf759944c4fa4b875489091f28f37d5e45d9a45c7b6099e4b47ca8dd677109519fa57864cc5be2128bb2582669d7190ea25f871a694a0e1245c93c24994a5fe45c51ca426592836688590f4fca5d707)
(k 8 13 0x9124e1a7458495e7099494a2670857c9507132c134cca7d26a19477465c20f4714d483a45458487b25cdf23d5e899a675097878e743d1941d290657c982839ce1245d715446faeb294644268b074883b9193dd34cf195c285212425f2122f909249df255a287d224af24497a4ef94c4ea244ff225311174c4ca3bc266a24ef94a54d21e94a4a2266a546330942bf420e81518e108383a04aa0f7071258992549a3c9290958a8cca19e195ce83916812b67e88b4260e8dac50a19e4bc9411ce72aa24596521552992c1d32cd)))
(br 96
(k 8 13 0x910ab3937c28c25314649f16d3f53e0f27320d6a468ca3ea648487d8987e96a77579a62741dad5060d6952da10a7328ad53e2dc1dd465ba749548be44f8875a9332d48babc84c4c8995e7d878771464695e5b92e650f95591394a1522ed2c21ec4c6666327313578432ac6324ad3758df11a4c8fa51d3155bad0616a41246770aa4ccd394a46eb14f39bfd3e2ac6b1bc7d28c0ff275595e0deab3594f519945196e899dc18ca310a250748b5450cbe1962621c55114df4e8279941551a45c8b21c7318430a64ca0b51f0f74b3eb555ec9)
(br 91
(k 7 14 0x3dc4b9f42585f3a9069ca8c3b8de0bea35abac5a8916f9374848cccc878f653d3348d443993148c6c0fbde3a0a33a9232d0f289c3d1d04346d47370e687c8c8926e87a46ab2624fa3a87c65d612ca310e3da460966348d2e650eb519398989f246467712e98946918978ec655ed5)
(br 90
(k 7 12 0x29ced16229d9e10743c743adf26799a9f8da14589f20eb9cbe4425f258b3cea12c4492e919d68103aa4dd63ad5e49d3910229c968543b4c758fa49445439260c67d076873ab3e3aa314617d060b41dd3e51cd59a9908291b7c758a1c1e3a1262fbac16a3a87518a1bad5e48c474eeeb0eef94f8891465392c3090221d4e8343c39a321ce0e3b91d3fd0649a7d9ad5)
(k 8 13 0x104418fa9515b4087b6f82aa7d3227c1f53e87a5c8c9ce1861e4f9327b6a86524ea346d070a7329643b9272463ec654e33c37a0e3ba149d1aa7d51a0c32c3c1163c9f5aa08645c8c4de0e356329199e8342a7d62cd08b538d527cfa23cdf08f11332a9c8b37d22d51129d5587b224550ea4781ecee75112652adbe9d1324d5124b91e48c92914f6cd0273b893d0c9923d1907749e46df2f86b02ba191e6f9dc1d51f194b83e8cb5b5c469a260c787919dc7f10e52cc7193db555ec9)))))
(br 74
(br 93
(br 87
(k 6 10 0x2128c9e2b122439d7a3e5191f5627105f5892e8b9d68f2e6878659b91219b530b69312598d0d1173a6485a2e8c85f55912df1f24d51708e318df99a13194683398d1723d2ec1)
(k 8 13 0xe716b1125cc926429962c122e589115a99269c1c4650225d6a29c4b8e331648c216c8d324469928f34d6211a970fe469a6b160c245e8cf589539896b1322e53d929989f0cea31f244c444cc1d6a55cc9898710815a9cea31024c88f265923246760a7c64840a8ceeab849cc23d3e46cdf558970e73ba8d7a2d625e769f6088cc6c7eb4c2ba268b20e7ec24a8973466124588f3eb0562910df13e4b94f11408ab0a6a341d1a37c5f27d32204519398bbc40a68d42d464cad451aad0f5e9272125ac1d6223c5893546c6582eb0a33a8e2584b50f23f52551ca5021c4409514c5ce216815a92d47de28ca8d7a20f2517aa764907262a30389fd7a272817cad4a7107408b59894ec916a14d3e8b8e753bc532cd))
(br 100
(k 7 10 0x450477f8d50c66aa45629712734e120d69910725b0939b051137d6a9f1aa424b512edf3e9114384cbc4b525edf6692527493a66971fdc241d22a71162246f12743c4daa237134251e0d51bbe43889198c2491b8489212976f9feab)
(br 96
(k 7 11 0x4dc5aa328b932eb1f234c69af494a46cf42dd6465c28305e9f27769a448988ba45095193342562970d66f845d2e4d666554b9cdd6a4c99e722d43ca466b10e97226354f24b91e4548f07a5355d1a6387abc2a90951a1e10939ca487384df4b8e14650624484a8da6264871f24cc247c9094c96288abc7c91a419468893283bad6a9f)
(br 94
(k 8 14 0x633c42d8e6df2c27087d11edf7887b73a8cb107708729b7cd5578df47aac39898864559a5d60def16690e4c4d306998aac1a5be972255e204690df578692c52f1919e5555e555d60f43b884669d6811854658ad446c99669352d77375a62f119e35517579072bc4696aeb51b4ccf3919e1e475a15562d4f146c73c1d1911151e6215502ff1323548f9a478c2e722acf1a3bac8ca5a73c244961641e8ee151a0c8387596c45daad30ce6f86347a5d5e42c4547b2d8753791e41bc4378772fa0e84b4c334f6e70ee2d886354ad9bcbe0df3337d0931a5d4611275a1c57a3c6a91e9712349cbe4b91259632df55a44938918b9093b86fa44854391e37d2e2e629bf49ea9e91b544cc6cac8e74ca255f0f)
(k 7 11 0x106e10978893eeb1f47fb4c919f26a899988d51326a97ca7be489738e13e5e29c840b5440be4e14bb34559d627d6217caaa72f951a0e3c48588d3e5d6a344c19dd63e44091aff51a0c4d546455329f6796120d0f0c29f0997895541a1e544f128d314fbe59ab5)))))
(br 90
(br 62
(k 7 13 0xcf123a39074956234df28312e469e2bb1e2588873ac4b99f4f5189eaf5be5b91b37ce22dcdf8c858b4cbb39d2124f2383c74235061c54d0931d6fb245e91a28b231279192ecf2869eb4d3139e3a34d3e3ac8391775a8c855d91d07143926df64c448a923466aa485234cd1949c978e858b34d321d3e19a98c6c44ccd1308931c9c9888783c8592d5)
(k 8 12 0x204668465468525c7434867a1d09408b737cf28305124dbec92ec5454623a1bdaa814c45e9198e88d6a88ea050a697591d0da7cb244e5d64baf55e28c9f1e59a5911d5192e23a9d0cf8e9064e4835e93e69758a325c8b578eb146d333cd50eb408df28d1a8320ec91a69f4386f1aa8b21c97669c418daa8885ba34d51aa2697a899e2697588307b9a63a7cadc3195134af46f86938b259a28d5e2f4d51aa4e5463548ea26436f8a3699ee8323a8991d388cd1fcd36ab250e89))
(br 94
(k 8 15 0x4096451ac699c64329d666a5ef12aa2de6fc6c70a22a89ab2726333918cd154919553b9351ce55a14979e9647d1232c8df4b8e2654c5e24ec42a77112b684a8cb7354df25e5b9be6acce331d089348fa8d91b66915464235c266c8dbe46ccd19a8abc4c3a7223f15a5a371923a0ddc23850e554b3c764f23518b11c2652a2850ce891e246481aa9f49d4252e25c4452e53cdf46c8c4d5be64e36899554762291bc50775a0c235e24945351a5514685708f16689706640932739ed5e4542a902e71ce8d0ee32bc43895b21547193e9192bd12bb2223e8af9a837eb62be6a8904946d5e2bdbe66c8c889c30733cca15e892044e88738cc442502e14464ac9)
(k 8 15 0x39c4288dc8c674eb3c4c91d146e71258e9c228a42be475b852220d32f15b8852444ed061f48351b9c16e5d488571c265428a33e9fa20c8da467d6aa671910a28c48c6d2532932f158b34d316e0389566af139c854caec7c889a293b0f723276f912297578459f292b7c2a8632c84d523989ec43328454951269abd3a24a388fa991321ed12af0fa41c7b32a6ab16691d0f943c9ca5a26892642468b3e9231b45b60e9199522b111625d022432324ef92ba3da2f3125d1a1f4329b4974c89ebe47ccc49748abdaac9)))))))))))
(br 80
(br 119
(br 126
(br 146
(br 82
(k 8 15 0x37c40a2c9392e0a47d398f66fabc9486d4290227c50e768bc750f4a49922ef3578df15f1d2528bc3cf328a949e27f59b344cd2e4761e7badc4783dabcea0255602c9ccaf0cd8c23d5f379594b4de1e22c83a36734a53ec105557982544af24e57d246219a7f4bcb0b066a558c1227454dc6095f1b21293aadf2c926e596363c4f946c811be24cdf7ca3b833a8b4be4b2a82409f43b6374324e764dca09f31b3c5324b459a4f1b23337798939fc3f90aa737cb71cc9310a2ea2677559615148ea37491634decb4103bcdd9a504ab898818ed4437e6a8ebc62e14ec92cc98a3b370f68ec5c64a6e69c1e52bb)
(br 102
(k 7 12 0x41c6525243897499525d144849178391d129b4a4643d1776994955791b43d171692ecca97ca49ca82a4aa278c75668109f2ecaa3b4bb4aa6484a0e2243516591a52655792f15e7b0f67f25c2c9028da1566c926a4748ca2ef146cda4787f2c9850fed6a1502b1)
(k 8 12 0x474f91f21d65a42aec3ab04bf0b0acd0ac91a65f881305923044eb24bf7c82fd0ac93045fbb6265b52734c5ba74184f72128cb25665b8ed5fa163a8706d25cd35f9352dcc116e6f9f2bf28a8e8bf84b253a3e484a8ab31eeb726a8e93576afd0a9b1662ad7e60a627c81fcea409dacb2dc8b88184a3ac94e8fb1319aa12992043a894cc57665ac45da125fbe42264198bb52aaf09922685a083cd2a58abc2ec5d9d52b0932652262849d49f3cc84b25f22c47c9d4a4a828c93e87abc5157e5151b5dc4dda614ed2a4c916e5f9922756278be4648bb76a063a7d)))
(br 140
(br 106
(k 8 14 0x1412368bafc6488b60931267173fcf3306260c255b2442913a4afca30e61661eb78ea1c6990a458ed474518ed5f9be5b9669221d522ccb740a6c64845874a9c748eaccb7a492a07518d25827d11625c951169f609624096625d6ea521e32ca50d91d2c6a3a669f946cb12ec123a52b251612f1749d131024692b230f6f36f81ecee9391ac953893bcc608c43a8939ec3bc8c17c929764a0460a54faaf24648d1a438951e54a0caa94cc9994e91965533d90f37ca728caf25c2c92a53a7c28e2e83a1e4a9f68da1d6629562cd)
(br 82
(k 8 13 0xcb0f2324af7da123715e5ba9c799965cd8242a2c64a52798975b90a7d2524fd294c6ea1934125e8e9419fdd6da2c41daecb73c4fa2acb2a528b192a72dc13cb7d4e8218264d06ca650d33047a1e67b215927dcc8ff16dbeacb514c4aea5b1d0d31e6bb9b87dced9293ca48b93bca8b7092371a68b1f693a9c3a4a4c90e67b27cfb4dc29b450529b28ed1162f326e2117952664a6825062e505da53d243a90a00b2923f2b71b68b32dc8b873579765bd04ed329642bd1659837214b729c0da7b399f5768111645d9a2569706e9f2bc7d609621f43fe9a949ecb9d057695)
(k 8 13 0x2824794681166548af06a3d982c92ec5b85957992a9468b313b66839b04cd0da83aee822bca93cc7d64a34468bb669665bbb6aa650df578af5b9315352f475764757e2c4998bf76a135551446c7d3d91ec9176c1469d47f9410a27d58839e12250975d966cd64864c248b2128129cb11f63a0b25d06a5c63a7523425812c25768117e3e855a45091f4bac92127fac6ca16409682a916e475768111dc2a92ae8fa1f48d89552c93368a8513e535075d99645c870e658d767d6092f2bc9d8bf2ee8a75949092da48b2c236818492237d5ebb0fa5051acd768772ec970fe1c4855d9f56295)))
(br 152
(br 106
(k 7 12 0x4cc6992e54849d36bf2dc93b06470716610e9114aab6085bddb1d5b94e29e731e31d49d7e32ced24ef31f4a7578a726aaf2c57166c6c0f33fc9cd3558ed48d5e49c58a9d9a1fc9587b3996491a0e2be8e8e9d43b9475593943a457e504af0ea99b7d475bc4c27d4a59894a6a89c9c5e5171d2657e58963226476c6273056e27e8dacd9a1fccb304799f24a9f49aa655f0f)
(br 82
(k 7 15 0x37cb324e8492787abc71a5c879e64a5be5b535588ed425133cc65c3d5e4cb348da1e559dab728a53529849353cc99a569f8d94189821505294d61ec129a73873b04b738d071ec892641ed4eb31daa0cde361e2df8984a8fa4cd34df3e5410df2e9825b9323dca61e1e35d1e63f9db854d63abb)
(k 8 13 0x24465962145768d1768788f4a56216ef94e8399343987f2ed9a5bd541ab04cb18243eaabf46cd4a291d304bf2dc8da8abb769374c8590b248afcb70f3a0821c9e93d0493bcc62c10f9b1a6e227410b31b1fe46d22f92829da6e55c76aa43c3b63687a12739aaed1a651364a493be6363e6123e6264745187b1f2cb3e87caed326084caee128d1278d837c6e3a91a264d88e8c139c4d7eedaa8b123476c6c274ed5f977130e746983094766a7514f0aa9f5d8bb24e84a1c9f5f849cafc6aec156bb8da26397691b684489fe2ccc184ca455a1e2ad9646d7e89be4ea504478b1abdf23e8ed83aec3e9465db04cb2267fa3632d56bf469353cc3e87357966c129e9388387a26bb2ac32956bf4c88dd0d130ab878ea8dafc3cc7db2c9d2b9f56295)))
(br 164
(br 142
(k 8 13 0x8d05be451a64d1412e8a0f502196593253a4d44253f7c8bb838592268b91468ed0de76a13550ed59c3d9a6507d595551887f7c89bb2d094e8b33e4898bb83a6f450c8c25764d99657d55da752122b70f3dd6e1d48dbe4815d94126eed668f9105a62ed412ac59a8b176494122d172d2a0bb4a71161ecba8d5fa14216822e71729a1959a7b578f70df1b44d6e41c43c6c45b4ca69123b60f272bc8b8d345c3a975f869a3693a1c9b26ecd13621c62899f566d514e4581cd928b3b4a71f42ccdcd3578cd2bc7d34ca75984dce6cb212af5b92d4dc5cc891a8fa329ec22e5d96a6eb72766983ee466e8550576a5)
(br 132
(k 7 9 0x7ccac95cbc9790f7ca9b2d19a122ab2fd1a3ccf916e559662ddf365428ab2ca650c11565bd96c72b52d04144ca21c5fadca096ef94299a10e5dbe43985dbe57f812aa16cbabe4cac1468d35444688d2eaf932b04ea32cc10489443b8515665873b18bad8d76599954b35)
(k 8 13 0x29b291326f84fa6e83a96533b1822065a0ea9db2aaa154c0be4c119265982a59ac9c838c92ed4a1234193933a2907275271e6d528acd14f838c9538ee5b8c9a28c95064ea594855e6653bfc29e832714e61666579797fa6ea0a4ea5155a6b366b1b1aa4d70a468a29d42e9663a9e6d51f41566a8d578750919aa34c91e656d7e2458283b55fe324f31921366abb1356493543902b3668206826abfc305fea2ca47998532cc996c9c579825d96e5dcff0ae174790f22904e146a06c5d98410a64b732cd54b1721e25f6564842be6aa49d171f269cbdaa4bca52aa52b245dd045b9925b4918baa62a682d5968c92de99be4c1182b4abe5d9f3450ca5d430e05f260a44648b326b3425d9259830dbcbb2dc97176df32a966b13)))
(k 8 13 0x5042aa722fc48cd64e15f39668fb0f27653df21f2ff4ec1be83279ac6c255da2fc83aca8d25ec90bf918f35996ed51630e72fadade99be67230499be52329cdf17e1f2bf6a982a8992911926a927598eecd9ac4c3e62610f11b46be4ca43c2dc6d0a2ecab17e5da352b2b0f33067ea68ff839ef27a0881534f9968b79852a6f987cac7983f5588d1d49da5e572754448885438e324f2b3996266aa31b9ac244e90a45845962853b40deed3a90a41d965b8730ca8d5fdc5f25c44d56253a148793f41d029ab545984ea04fa44cbb16707769d6a24d41e881146b3668669b487c8c43c1d1a65107469621cc8b40a144b91b919135988783837accbf2ad0a16f5d3eb5682144bb33483b24409f25519a2cd9241d2b5d96e5f8c9286f955a14302f95d9d6131d)))))
(br 118
(br 146
(br 135
(k 7 11 0x9ba944b90b5f83ebcc7990aa55da471d12e4a5475060e608bf5b94a14b2923a4fcfaf35dc4c3b94d8d84292e1dcf74d0cb3f7992903c9ce0f5348cb75fb84499aa8d8651e639a3c484ca3ba32d526c479aaa9917246a9d1c7dccde67b578990715a4ca28297294eef315994c1d761263f912f329e7b26c8d87f79a1cf708dcfe5296c1d66cd)
(k 8 16 0x266e1197272bccd0cd5997e57c5c90945938cf24293b051b2dd1d09969aedf3130f7668cb2dcdf0a57b9467089b48ce10f6bf44d372a55e75a387346c9923657b2cc12fd3e334df384f7959512d22a6a3331c31b8e8e726f3315f530ee1dd0255e6e8996e2dd1f2d1734b53732870ddcaf53cee8cc6d770b2464f92f2d267cdd29598a56096e2dcbf27f132966083dd1576a52762068a3ce6e524512aeb0a0566cd968b71829f38459c7458d1d59b344ed66418b39f6264ed374659abb8d84ae5ac10f90e71d3a93ebf334f30814193b5063679aee4f07))
(br 140
(k 8 14 0x15333cb51638485dc269ab70af4de6266a5ea696314a93d1ccd7d8851335b8b52bd2740d4c9590aab84b2c579ee2ec95976ab84b7c96a665aa4e16ea689db866e103735295693aee1e12abb1766789733c93a5e1c65abb40d4c8999693aae12f31276597e8783999b614795d17e66a3b0f19a4c57685a3b2d0651cd6a21577279b9230855d97e546770f2b689cb4536ab2794c1c798b32dc93a7c598b383a452b65879aaa93c251367a1e2dc70c2ca08cfb2966254b5294b725e85a6873384cf9ac2484a261f4912967685c1d7652c2be168489516b0b5d93787d349896d1774d849ef352c22c867aec8d4a8b32ed4a37c715ad559b1b10f898b2c4cfa4b49691669a6c96abe6227c4bb2c41ce6b72bd4a26aa8ccc4d9961cd6f073ccd38e883196a524c9f19651a42b12aa87832cb51b839f6b307b87abd9ad5)
(br 152
(k 8 11 0x305270d593ca4979aa2dd2f49c69a4ed57cc4c6592d2569d1be52d6e2bd834590a3a22e1ddcebb29f1d8d91f1231b0f617f454b4ea1372d95c84b593373a5a4b97f1d6ac2c28ac114727948cb8e81a932a50cdaaca51d8d848c6c598735b8f738c765b071822345d922659a828929a5d14ea2bd2d1568daecd32565dafd2a25ed320e5bb9cf34b461682c1528c132c95a7428273959072ca992dd7643c6d6a534df065a0b043060e799bf130a2534f355c9c69982535ce44d7f291612a69dd2d6a10738932bb252c17389f2c4bb2cc8769c6eab09)
(br 164
(k 8 15 0x4ec43c9c41e1f2d14a49d178394728ef912f2fd77078984e9040c13a9f62641e4f552149aa0ee110a83b349695329e7b25689c1d7637d6e5cd754ed82a587ca43062653489a4e5a88f66bce1e58c5dc4e172115316f43858a3197273dcbb12725b37aa9c47ba14a5839534dc428974a4a541d7669bce1e173abcb4f732a335ee50491afd3793c1dab1d256879be2dc7d1ccb360a0e55432e9a8124f3504ca95c22951e4e93560cb50721f1da992b2042cb0f47c845d54b2db0860a745f8b22ec9abcd1a6519622e4b64f35609d4448b6d04b7cd51d3986f9a72b2af27475363cd0e8528250c328758254de63099642a3aa55591741c9f19f2b2562972b8baab7528652e56aa8969cc9aaec9f556b27cb068b09)
(k 8 13 0x21e36b0c4c8797653d5f2d1822a4bb8d84f9aaf30a51ede6bb1f2b72fc5787d898a593b061e44c8999b1b1762ecacafe261d5c21ec9966c3c89a461d4a5609ab2783ca458a5632d6a2ed0b3e49691b3a854a365d9d6eb07388bf2825bc3d1313ba08cd012a98d87b335ee2c4bf93c1dab1d14aa68bb27612f0f949571313269cade62570f0a596b3453a5293aedbe3dd4142c38c745a97f27658e70cab514e26aa749e86bb1f2b732ccf17629d4a93a7f2b8d828b3b24dd489d854d27646961c8cb49912d2e70f49d7665887a557f298387ccacae90f7ccb40cb3b8f88f0b752aae563e850d4aab93d040e8fa2b2a51857caba75b0ca4ab94189a862bc73274b58dcd58309)))))
(br 102
(br 132
(k 8 13 0x43c5ad0442a1e0855ad05e62eca38819da56510b573d0e0e1c6375512783a5f1906fa05c22ca8caed312bd414a8a99eccb25213f5547596524e309281255e68cabc5244a8bb073d8408bd32bb5295532d2f41c7fa931d2556b2d0e21c78552a364695b4bd1d58893bfce346d320fee346d2f2da615634d21e7199246d76999885a87f879c264d348e8e3899968da152b1be2d5e61de3699aa8ff38c0ee6267a7e1c6aa4c4b1384c9a6c6e333507a4ecac8f3a693b70aed1e0a79fc8ab11922e9320ba7b474872555e0ca3158a3c579be535e68e896a944b966e14a8e13cca3cad1d0f70739cfe226bb51ca5c9cb141ce797a06a64ac8ea6abb21664a0e4edce950b3cce6b198d8af132bb0fe8389723ce71dc8dc1d766f88157b243f92e47a0e1f47f2555e5749b205621948159c3e5325)
(k 8 14 0x41c2ea6a45c9fad60e7bd245aa1610a40ad60f5515346e4628b399ba821627f87c94a29ee3dd1e26aff2ba4ac2d46266b33ed0f6588f3dc4f91b5a9630b6f9172167bc94a51065263ab128a8ead60f1926a4a96a15f194b446c74814a672257354c88f0e34c88f4a69298899c3cff8ccd42c47b1d8d91d204879f6af0fb2666a8eac4a186d58932b56588729441a1e4fc65493dd312640f70b2370faa83ca0d0f29a9f8cac43d8b5858459ecb24f8b52b73122f1987abc2aa871068ca2f1d859311944d637193ed178794eb36a9231625944c23d623549912eb14f89945c9aa521ee46d55786f112995d8b147443a521ae2ed559c3e4af1))
(br 106
(br 124
(k 8 14 0x2d31349c87873576273108b649493fd82538ff24293c4d7e5ba349892b0fa46d7eb690e5bcc4b695daaca616234aecc527838bf2bb2125664d241f5922fa8d2757e20d6f3189d140f46085fc1dff213e846bfe924ac1d6430b2aa34cc97fa0f1b1a6598b74ad3329646afd5f0f98d347b88349cc98993b42c75a0c3997e60a4f1327eba28b0ba685fc2c23693afcea41c4c608bf858af49e26c93cd3b2514a294b794eff8d827536eb3fe16134df1d65bc2c60c1c5a9828fbfeaa51ceb13b52c1e4a2d4bf2722de56718af37d7f0b04d649965b8cb2d4b7958915fc3c26d7e598915bc1e632d)
(k 7 12 0x9492f89afc3e92d29a514eb969d48ba52915b88995e75226915fc2c07a25cfb4d2449d5fbfc4394d54c3dc8c32cfab344d5e2629d7594a48c3c9a99632cb7ad8b12fca2a2ca6ae25196675ad6aa2bd3322d3f2665c672a6ad47d8c84bd55ee2cc2ae4a295255a84090caf29a798c922b712e1943e9ed0e488acdde62bf878892624bd194b9128bafdff1d))
(br 90
(br 142
(k 8 14 0x42c3fbc473c2443df22ec3fb4d458497f4914e1cf095d92b2def9698775fd5443a362df1b2ecff464e38494d2aa9299e872ec6990f34cbfaaa4b0908739b84516131942c1c8d853936857c8a72053714e4b94ae3232ff5d937051429ff0967bcc589024e481424ff0ff43a6df20ee3ea4c38d194947f84a044b897849f2e15d89d106e122ef1424589077cbfd9ea314a84a0e3c5ee226f146c8116c4290e3a9029708725dc2266818485d495f2735f88ba9452be425e1ee128220ee38ca5e46d2b5068b095dadc5b55e4389b102872c6aa98a4a29483a32ff46c3f96e83b8d4513a465c652421a8b554950297848972aa25c879ba47072fe9bc3cf126e4fd1baabfdf2cb)
(k 8 12 0xc13842c61e7cbc4898b18c839c1d137c88d9418cb84f10c141945102838493e79be6da7d28a8d8e10eb1f68a386370b7c8bb1f27d1f252cfa27cf314ebb32ea68110f1194e15cb1265a639c52b4ca75dc6e1251c9a8bf70a630f78d344be1249d9e9a8a33041f4eb51b3cb77ca745d84ba061646dbe25de64c51906d9ab052506d5ba04928952a627cdb557fa643e84bd76a3928812fce35b8a9a05e6e1848bb10767a8ca690ecb2947185da2adc8d8e63284ac6d76990fa09d2f2ea364e907a2839c2ca9a4f0f1c70960d24384ff24c9f1a8659b67243d1b26e4c5fe83a126d4c8a50db0943c9cc6d835524e4c5275283a95f3117e4f976eb4ac5d932e18589d10233d46659834584c95f32d))
(k 7 14 0x55577092a64669a424baf320e8f097849170ab2492f8c8bb093e576b705d53527073bf835a6d554984b2c5d8d3538c93e839adc69a82bb192156bb3b93646dc6699e621e9392995aeccb34ccf83d5499a0e5356e3fe5e648f722c9765c661278a14596362ee262c50f10ad320e2151ec90acc3de646e0e28b195baee1245de325))))))
(br 125
(br 146
(br 102
(br 100
(k 7 10 0xab23c63927578a37093f2a6ab0a6af1edbe81c142adbe83881013352a58e598a0c4d191c30b43d351519b941a2c5d5efd0af478accbd563e81fdbe67aacc32cc6790f47d0e539ceafa998b1becf1e6a541c6f8f39fc8d8f09)
(k 8 15 0x37c8f11e6a9ec3f91eab1651fb1741dc23ddda3dcab82a046fa0e3b51712ef14851e6aac4384d58c9be294b183842f0a8cb7ccf31c61aa70739e0a8f8e749c8ca16f70fe1051ec70c747b3ca092382a1285b7c67a7e479be3b5ab07a3859bdc9fc1c47b1c63a0ecf1c255b7e568316231e1242c4d58e55a2efd7b88bd3424d322ad1958cd5e21ee4bcd4b36a85ab3c23d2e9bb0c7baac218a99ac513992f46586af709071aa8723c3552eb32ac8b8c32951e20532af33ddb0f1091da102ed2c61eb34b84dac4ed3c59e1ec33c59a5ea7090770ff272ad67056f8cf0cf84cbc43c7ca08f61ed0e1db7719f534bc3c5587b78c9c1edda06e7f0f75b70a9b175784092782d045795c2fa0ad541c9fa4e50d27848a57eac58ef3))
(br 112
(k 8 14 0x3a93eaf192156df426a64ac57a7c51b266e950656f8a78ba8e27cb183899abe1e13937d2757a9592272754ac9f16654d15532630f14e4f92e85618d341c9a8f45447f218f26255e1e33f41da6750f29f1359495611e6d3a923246a96489734d3e855fbf48395e41d9e3dc13ef783d1c3995f0f4ad8649c4c87f6591e3990e83d1c41d2e69a7c2544b9b5e22529703aa5c8778cfdfa28f3f0ea974787922d3f83c3d7eed1175793f0fd3a8da8ca1eaf6584be1f07045cf6733ad144fd0aab1a642885838854e4da2c52e8f5fb948397e1d43d21e43d9e3b94e4fdbf534093920e69be66e4f4f709367b7c2fcdf8cc3c87bcd3994827d3967c6429b516f9870f45de2b5)
(br 82
(k 8 13 0x2e8fab113ec31136392d16660c9e0ef9107858aa3f9a64a4733e5358489926de2b5182aba8e648510db43464559828cb1cc932e7633d2b256c73cc9eb2612324f71ef3961890b046f95e3053f3720e58d3e64a562bde6c793c1431885c1c87b54d323d86678fe4ad2724e9f39c28927909f23e53e396095eed047a2d6237d4e3cc37e72878ad5e1ce34d3e851ee78a52971964c91e3b61eaf6187f252751a61d55f2b1db0f0f74781e9b484a565293a7d822bcc10fe1cd5e439366f8e72c51e750b6cc6529aa2f0f10a1d5826f996304a64d9869f2128792b232a7b287f4fbcd8e39c49d8ea2d244295e39cafa49647391757cd592fd)
(br 132
(k 8 13 0xc72a62758eb110a5885b56257a558e0ea4fbdd865749d6097f2903540a6a37cab2cd0742b247b97e1cc57a5ac732cbf30c9eb252a31c1d68ec115e67bcc9fa4e798bf305bec94ec147394d19ef34083aa0ef93cd3a9a8cf0bfa5be44fb9c4ac999ebdc7b93d87899a39e683a5c7bc0e52b50af638c73f66a06d39a46c7588bf1027d2ac9d11f4feba4b85f9c64ec77c9533f43e55e7d2cc4faac23d7e49d5e53a7592e5)
(br 97
(k 7 12 0x45caf44c5749d5f98e7b93ed513a5494d4c56b0f23e2a50b638d31524b93b2740e0e1a6bf27e9707383a7c4e616af5abe410b93cacc9275f27b84f702559cc14b687bac44aa7e823de6a1f5192fa254eb4512f3113b0f948e74e60a4fd6d64bf449d2e519a613f5fa5c3f4735fc9ca307583bde8e4649383581c1d1f2b20e707356c6f74f95e4fc3052e3564e7d10a839522523d3ed661eed)
(br 87
(k 7 11 0x55e046096d3a8c779a545b5e64f96d3cc958ee5fc2df249e1e24e731e6812760ab510243d6221f31514ea5156d648209d50f12963bcc9f30449edb054abf45488f9fd962ae60c4e1eed1ce2fb271fb45a08fd32e6a2fc918dac7589452daa6a7490a2624e2da0ab27d648c12744e936699523064f137c83f4e655b04859273fb2ddae5)
(k 8 13 0x7c8cb224fd55b1cb333c6a99e7cad4ed13a3c4ea5b60a87878b4c972ca5deb30f768751daf909d7c9593e53176b54fd72afc3cd9e6f9ce729923cce5538b2bf50563878bb4fd28af91aa355da2c5fb0f09d829fac918e5147b769f221d5d0b339c9daae55f9f43249721f473957e182ed67939738abc8d05304819caf933d8e0aa41dca4eb24559aa4c8853553e87992c10733f68a324e54153a4acc1768fd788839cc3f8fa4b947769d45aa7c2061f3f9073992ee56aafc42dfa828414eb2d28a72a743949f7ca0a7d6ab1e4e1073a9a60e6bf0fac927cab6abe46493f40c34d7f137cb9421d3afd15612f47206838d593b957e67bb6629b)))))))
(br 140
(br 106
(k 8 15 0xf10c738bf47e94739dcb6d199a68f316b451ca7ea9a394fd269f6921ec1ce6221d66bf25cc718ec1b6c9c0e51bc9d7e18c42aad8e514c92b64f68a891355f88d5496b3116a3facd0e37c739be3f61e39ca1a2f2706f9ecbd2372afc918bfb957e60b1cfb1316a5f843cfd4d12e5a9f53178bfc5f90e27c4f91f0f398879ecf16994e818ff0f12e2ed5157e7f9d49393f29aed97a7c2e9fa255db0f29d2e51943112a763b0c27e1e0f2834ba0629d9622ec369859648e71a6956087d024a9da6b52ac3f8e75053ec17285d53455a347d0a64789f78898c3c409832779bf44287f7e91a5b430a54458fe7d2148f60b958ea514d639be3c496a9ce711a58b1c82b7d0620ccb23cff31cab37e1e39c6fc1592cd)
(br 126
(br 82
(k 7 11 0x38c3fb2466ac47baac559314793ecb25c3d9c64f94e7385f43c8127dee52c9fcb4d347b0c1ddce5154d38d2e39430bdd1e3dd331ee8f24f294fb043dd8639d1e2527b13373a2e8f6487325c2c97c21a4e79a5464c4d824a494bdd0f28a39a5279c5d5365abc3252372a1e41d3e8989f324a73950a4ec5894f270c193a7c81798255ef2b2de2fc3c61a9c589871744d1e127b694ef32474119596c7)
(k 8 14 0x918552466511732d051b4503ab0e5222eb32fc93aa5922fc63993130812ad9265c2413ea7409523a8f76490958b0eca8510e43c63bcccdba98530c4b9ce3dd27a29d6520e2c732cc30cb30d09a6e15624a49383e8bf2cc732961e141cb35da9524e3dd174e52757a125f9170af47afdda31c1d4829ec9c97a729ec4cbea4659c248ba821f6474564b9437d8e394af836a155694afc2fd2ac132c72b1e4e166c939c37e4ebf38c4a8fac78487512a872349994593b2c4f87346b047d11a49e469fa72c71273daa6c9578e727f07246f745c3b65263c9cc96189ca44c349c2ac8d41b1c31cab7bb259b05))
(br 118
(k 6 11 0xc30972c6e14c5ee1cc3865247b0e1e3844b69ac3939ca66c1c1759e33d5ef325278878d1d07153b0b967e2ac4fb3e66b18812ac61a7c9115694abe4e19a4a58647d1c55b95eecb)
(br 114
(k 7 11 0x514234ab5788d5184a9f60ea2b24468da48c8f0bea357b1c9ea6284a4e1c50563afc649c23854a4e48517e83d4cc736838a4e4b94ee1968c728a4d662af1162055e5590ae1244084399255ea546b2c528ea799564ed2745c3ecbefa08a7d18e93917a2a341f6bab68add0d2f9ea968211e63a945054a6d28a54541aea360ac1)
(k 8 15 0x14d58bcc206724a4978937fb3dbe49de6e11fe24457a04c93052a1eecb3cca0a72c152883a7cf321ca28ff20e3530672305e642a5460a723de0ea51065b5e67186fc9c2aa45030ff93b84a09e660c252a424c124ef340d4b4d2e8bf2a6cb41ce1027d2371127412e8df1be60a459219edf32cb32bdc2950f729aaf65a0e4a4f713d1fe82e760a94da0c3aebdc31d2a7fb7c27d8ef328cfa242f348d172ea9c852bcd5ec71967b84fbde0ec30a2a45bebf1be579060e651272f737d3e3fca5c9cdf41de66254148b051b0515e0da428ab21d1b3565887cf41feb16fcd6125149ab7c514ff8390b6fa0c718cb28adf59a443fd9637e5b0f7092f11e12a42d0556df0a3978a6cd5bf09648e139c3d8c990a4f0732c5a91a31d2223d92df4ae0acd)))))
(br 158
(br 130
(br 147
(k 8 13 0x15efd1f35727e73a8c58d5658646df09539896c8c1951af935442a9556f31f3071360faf9276261f41f626f9488e544d09384917e89529e0e44c55d1c931edbebf20e5f8a314f07959232473f256bf2be7212935647074fb0c4ea2e4a491a74c7838ab1ca38abcc7798bf1569d2943eaa5be514c32949f14f2927e534feadc25fa13a7ca47455641049a9b0ba549f24aa44214732757e7b9f5aac9166639092cc53c8d5e4b93931d061ecc303dc8d3aaf355922fc59b84a531c294ae1ccf691abdca1670930ca504da694a918f6af41d3ecb05fb253a638993244ebe49b8e589b5436a343d88584a7d3620c7ba7cc7618235e77112a55b94c95783d9dcab24c9720c2f956419fc798f69f52827d2a73194578fea52826faac24d7e9d156a087f4f986c72b69b8ab8990a4ab546f89f37cda6654528caf7c8ae7ba3522c1)
(k 7 12 0xc131c9b8fd4dc469fadf32e8aaf09f7ea7e3f4af2b2b1a7ca1836d7eb3397bb0c1edfa3260e6597e166910912b8a73db25bee1161579450bac94ad866f9e64b5fe266cb0a57ba8edf708a5b84abb0428d92df84c7c728c1146cb578831ee91618e54e4abb2d07709fe1237bb0d931711f728bf45ce731d823e47ccfdaa394c77e92d3fc96c5e7218e27f2348ce4918a77eb25be14edf2bc9fa72a8b1de713))
(br 126
(br 139
(k 7 13 0x304b32fc5993572c4c0e69ce04aa3e922a28a6b9592af2729a92910ac9152d57bb0c1ef276aa8a39cf7192c74fe6acd0cba48f35066a4bc53bccb15142bf0ac3948c909793829ac626c72ccf734c879cec3162a6a8a3de529babe72a51399b84a5e6af6593515f2b20d864fdca252913957e5052923592e1)
(k 8 14 0x85949c3450f7618b3186e14898e9532427dee3f9be6489f37d8ea51457ba063de4e66992d51622fcc7988cb70b945897e708f3a692f162b1ca6ca3cca6b04c3156c91e6c7528c931ccb053b2d3ae17289520cf310a4893e79ca498a82c79ac246a94a4eca514a579da589922db4d5058f277990949ce52df313b49899ad59795158d092ccbf4c4a494d728352955e4e981848a3b2cbf98c9e6a32c6183b2aca92fc3eac6ca850af4f8f332d629790905b1ce148161a54c117e25426afc4392ea961b54848d51e6b16385b4b69552537608972765f07e47a55863dc972bc79b1d96a594c3c669861e32f4dc79a6a4e53572c9d5e15f21daae543c6a9da4d5c24d5932f5f86ac3c438cb87cd48326ef326a919aac96f8ab4c498d04394d593a7ea0c8c798df87a46a8cd58f13))
(br 132
(k 7 12 0x2c44a9a690ca4e11024ac63b7d061332f11358966df879270ffad90653a264ab7c87a4f2f6497731c4da6b0f09bb296a31e6aa0c844c956254995791a588e32ad4a235412958f2779b3497a0e4c893a26af21e738ff2ae4f2f24293c1d922de9582bcda999392ef36391f4ec6387b39c9c9b21c26a3ee15f89731c70c7d0743c558812ad5e4d58e52c9d96e5)
(k 8 14 0x5b54116b350a0c5d5e4d92730626c920e3ce62b110a638b10f6c9798a0c9d9641d1744d82a51e6b28999aa5a4c49cc8c5f9668f92737cc789ca5aaf106aa7c28dee2a4a3939c2384a918261c9e3f0725693c5caf1a63ce4f13166838a961883a4e69b0daa294bad25830f948a1c4c3e87d87894c3d4a95b0449d5e26acd49e1e182af29e264fbce42ed13e8fa2630cc18182bd4ac113707878324c79397e699217fc1c63847b1d5e5f829463276093b65c3ce126a3255e48442cd4e16593224ea52bd8313729471cb352062532d274e53ce4e0e59694e79c9e3f071072958e2b327609275f9965989f32c4ea6a93a5cc708569a3d870f0a721e8755c21dca6483eca4ab48983275f91f21e529e6a2ca4e5156548bf4fce593a1f3163c4daaf9))))
(br 164
(br 126
(br 139
(k 7 14 0x30c5754541d863c57e385454c992514f7828c724425de2c36a94d2ccc72c27998eaf22d4b390910f678b0daaa69da1e6d5182ed52a0a29cbf186af70cb49587b0b1afd22d55164e2cb4f12b78b545f99295d148195ea5618b328ac32142567e59afdc3291e2123850bf2bd2266d6d1212a91095b4996e1334c74b8c31d52726465b84d3324d512287992cd5994b29ec734d0f28a69a1e93abd4b35)
(k 8 14 0x63b94419cb6515e2357e4c4a563cd4639ee2fcc7296620f14fd8d2b619922fc953ddc20fec90917b929739cac11834b8b34fb0c38d4a61b1cdf0e64ace560875322e5658914ac9f618e54d4a564abc708af386662bec64bcaf618439edc6bf93c2c9898e2734dc289b20457ce6ca18f414e4c929a9894ae1958ed2343ce8276a549398ea09da619c2a59687d1023e89770a144c55e5f83e95eed12e5b57ee1c2a543ccc949d5e49d8259823ddb072eb4731d86a59485fb84639852555e385274257f4d18e6587b619a12757f3129a4c927649dab31866592e579271458ea59ac3c4d5863b53521676a832757893b24f31aa53e5eb36f8c90adcc5aaf3414879bf35638752caa3c2cb29ca395aa385932f30e56d313864e6395387cd46fc157f13))
(br 130
(k 8 14 0x1334e52126b09266819031be83d74d594a123cd073fcdf909c27d13e909ca19e91a26ab12179996af638af37caec4d095f87bce50761a34908e19191f4a4c36a891b843eb95964a4a7c860e386123851f17e8fa4494a72c96fa74a091f40ce13dd9679bb4419662d5e63fca312adf3558e09ae55f9631458fb95393cd1751c7998eff65a0e153070c748d8d2b1638bce5872d157969439192341d2245e5621455c85922a5171ab2d4ac57dee15761225076f95f239c8b533c25d1f59992df2ae152878fa2691abc528cf54b1de6cd)
(br 118
(k 7 12 0x2548bb551332c9f26a4be1648d0b091986792964f2d83848e62bf51e261872d87be4a3a2e4ce263852779a5616a52a6ca93840e7234fc9e0e4b421d275abcc254b1ad5c293c1c93adac187ca4938bf9593b1ee93c2dca3346193b49e9a96b061e33c5a8cd5793e69c3c304cd5796a93c5de721)
(k 8 12 0x87b84f31c68f8c137ccf32e162944fb0d0934e0e212c141cf3264cb182619c32987be43854a4acc4bce6a2541564ea52562c5e65ab849590f31dbe658aba4eaf282c779cd612cd18630c48d14fa31d39252f34bc61922989314394a94c2c2049ca9493c8d8e25ca74bd864ac3da457e59c5e5a41c93c2c939271a993c4d07a2cc4648bf3fe1640c55c9e2652cd4a5ac624e9731c8f9074e64ebf37e172d7cb54b784db06822bd2727232cb6b0616c9a28b109a20e4d23caa98a3431d072bd1aa5a6889b547999649d7e8d07165a0e097afebb136a85fa062fd3b1fa6cc46387b93813ea56097f27838ab31cbf41ccb87cb5f234cae8e693a0e8d11e14126a369aa2afc8f9453eb2e12e5))))
(br 126
(br 135
(k 7 12 0xc11828344ccb4dcc713e42cc32f86d34d061656d65ca48584eb86de9b9e210358d34385866598e5fdd4608976195ea6a9652951e63cd4a589c2e525eae9ca51c6698259bcc899ef2fb88c7244c33369a18e60a94ae84d7bb0e52d52fe9b929254f76183dca72949d9611f8519a89b546ab2c75638c325243dfca8c4d7f35)
(k 8 14 0x76994769d428cf727d8637d7e6698e951ee3053e6f8df63a94ae98e6fa4ed516663996589c2e51e63ce9a4ace5a08e34a4c331ccb9a83050665a94a994d638aebdcf394a5452962e518e2357e7b98665cd6470915e37d37a695d4ae5238c39e9a9905f98e61a54eb2909f619275f9ee66b84328af2cbb68a2bc589bec715e4793ec128ecb52828d8675186574955fa44c70a563966618c35fcadaa17f2717e63a7cb19c747127bfcae6b0b2821e6cd6f8468ab6a962f326ae5638871da5c5aa9c9d45b571769271aa359a9c2e55057f13))
(k 8 14 0xf721e658cb7f9232cb4719f4d32e0ef914a2b33590852d04b10df536a637c7999385639c73584b341f69a9a936899591145fa5442eb2a99695d42c3fc3c1870f49eda246ba9d0d3939276382764ebf37c3eb1e1683d144a85f9a72731e1658c3a838dae4ebf2d4b387d346196a0bb275f9be30c85c9e0e3fc910d37fafccb1225ad522fe4e4fd4d85b0e1f2d7cb5452865cd4c1b688f41c57a8c57b048bb2c6488d6086aa5a69274b46998e254a75fc1d1311e50d8e15cc787a0ecb0c78f85ae4ebf2947d2ce1e09b9f90e9cafc43d7e21ca79395d63db626d57c96d046dd4923e463a34e35d18ebacd47f88f8392328d8e0f77f5f83f91e639b5974d84b94948cb908af32c7cb54f717f2f858c11965fd1cce98210e9fb55f2e524ef38992b1e2d507f608e251b946698253bce2e1aa5ac9cae9458197b13f2393ca60eed))))))
(br 113
(br 126
(br 140
(br 97
(k 8 13 0x838ea59204a928acd2ca2e25914e21f0a818e94358952850f61f423c9748981a29d652535091f4552cd62951331bcaf16e9f2a5ee89889a5dfe58cf750c94c6cb1a733f83c1448e2649cc17f84f0ea66cfd27838873044aa3a9741e1ed50a216cca23c933a9853c90a504971164f4322da0c57a0e7f93ea694d87b2c3289f3b8f257a9c5398f132c9270974796e8310a43d2e8393ecb15e4ba9d13408c71ce16dfe9710f398ee3aabc3da9c83a7c9f95e6389387a3d2aa5)
(br 132
(k 7 12 0xbb40abb5108525646177230a793bcc1ed7665bfd4b4d0c62a95b15449dff490f36098e43a0e953951a48d6315e63d1cb196ebb18265c3ce552d04546ba236921035d25b850a29fd254a49d0f72c7432d3f7ba265f8af4edff05)
(br 83
(k 7 10 0x113334ff2bc4b8e53ea044887b5f88909e915d98e062a0aed9a194659e66d57a346692ab110e2cd9a7f95ed507f07b36ac4af669033dcaea4eaf25d9658c5bc9c5bcbc368f6e73fd762c442cbcaf0da8f4ed8ea5)
(k 8 13 0xc739c89c1cf74bd0f4c4478a587982294b163913578e55fc741ed9a43827d96b1304bb878b320abb2c5ce35437b2d135b93132c72c751308d8e839b04cd6aa0a6f1135d9829492a4a59a829f55e5b49144c4888b468af22dca95c757f3314a5d90f609aa32cd55b9275f82bd965f86560a3431e0acd0824899a9517e32d5e2a99ad515e46d3f41d962c6265da951624c6518e5d076a28bf31e0a8d20a26caf2fd1ae515e5f96660922951494758226d6e898b725ca4b055e2559ad537839d8c87334828af145ca529026a818d82e517ed526cdc31d82588a53fd76832ba5d9053cc874fd6e0157f131465988757902529623353e304a563a54fb41))))
(br 152
(br 106
(k 7 12 0x1537d4bc27ee54b9377b8c12fca6cddff1d12225c5f9873f8ea461974f2465fb0e4f0b16259853d2f8ea444d4fea55b89f14f23618e748d270de4fcdcf35787310b4a69f274dd7f1b24e7f93f0fb274cd7e2ac39afc49c873719530e4f2357c4c48cb19f55e2bcb325c7d668f72bc97608ff12243a2c9926e43971729f57e54845abc9f23d0732e9712687305870f)
(br 82
(k 8 12 0xa0c2427dcf1b30b1d11b2ecfa4c8b718e8b10bb6a6430499368b7729f27d14cdc1ed7639c9922c7d60883a3c479fe878f29727d868317607da0b04cd57a0e23a5b618aeb04c35b973133234b54115f3710e4cc3d8f1316e4c8b32bd9a27c31891cb51b5b9fcff22c8da5a89a4e7b5d86348d8ea70a7c765a52e462121cc66af93a0616e4f22cff1fe8da16af9b87d18eb12068b30c1e9291847d60a5c968fa25d16af2ae1ecb)
(k 8 15 0x11d2aa259093cc186912ed15f29d0915d8bb25f5f2ac87a09c23cc9186321d82335e644d3746d761ecbab04a987d04638b223d7e58d771d0735d8bf48be6aa0db1d16460bcc2cb0c738e743d864dc3bc6d1d43d5ebb9aa340891be93410fe5fbe51a24483a9a32c57a7c89aedf28da28e10e2b10872fe8227d0f44cbf4c8c156d132465fb1e1221d9617e8953a341b6822a6c73dd322ae1213eb153966cd9a954849f24d4938af0a31daa94c3e65a91d14c1618a9534518bf4c996f92665269a17137cce3a16489a9a6d61a1217699425337cd546397e15ec72dcc1848a9025aa9b443ee2c161cd51a751963fcf7999132b70929c8396f4cee23dd0717e9998e51c8c742dd821957e539556597643d5e41cbf2373743cfb41468f710ec7226bb0ff84a2646d092aa9bc4d1a3aafdf2212bf21ec721223516af29d62e5)))
(br 158
(br 135
(k 8 13 0x48d174f1e27d4cd2f15ed520e9a8bb52d042bcfa999329a9333054b271164cc974b576122975fbfcb0a823e827d5f414e5aa528c72ec2a8faaf4cb34132959483ea5562468c110a4cb366a3fd2f1662470b29544c16a93f041ec6d594a474f12e83c4e0a13e9520c83a3ce749c94a4e97102c72cd1352b0c2969a2042ea9a9508132dfea53968214b2b2ecb346d4d8292717e4cacc28893a8a9473b066a30ccd0bfb181eac70a614bb40a544a991618c76597659a965309)
(k 8 15 0xb73fca51fe5d9297993b6552aaacb45d9867bb9ce51224297672afca19e631d6e25ac70df45186e12974f39470a5e305764b5cb2783c8ca0a5a4bd3f2cc48932c15783f9417b95e73a5f3b12fa094f94c9c8b5296b4cd41247296692f19a9dcd45f9ce95a465fd7729155a7907b193b48e8a5dc15862533f1e723093afd2ab32dc419969ba9507708bb31cbf8c74f860d1d76e741e131b1aa919f248e6a164912ee821772d48e0e46c91870cde6b2712d4e8a79b9c23ecbd6e4d4cb27ec320a41e5abb7f92f48c91be43299596b8414f23b7953352469bd043e90761a6e5d95f056393520a971559ca0af91ca48a0b3f097489355d9caa0c8d7f13))
(br 164
(br 137
(k 7 13 0x41d1d082bfd0f4bb0c9694a29c974b5377f9054760ebb0994b8506d2cb2654a4ddaa829277c93743c528a5a0a3b2d35582af1524de4e474b4cd4a7c165a2ad054dcaf6aadc49a561bcaf9b9e284828aec9a93261a94a9878a9a5d1d304305165387561a965ac7127708e53843fe569389d97d6d122147527f052652e2651d051849328d6082666f2b1559ccbc8705bd066b2708b9bc75f2bf)
(k 8 14 0xa0b95392664fe5215c79d064f0f1c27ca76132e13345d9c266ace6a96c6c9f9561358243d6d057e77234f2ba9fd05162bd051664ff0ea2a5f1b25d4f1d1c2a289c97e9917ec3938b320acd13225682e12822bf419ac9c7385fc9ce69f98ec38d8a53345d9826f0c7528bf5799a9924e59847b1d4a0914ac1535294854bb0e1e2249d304a5a4e4bb5466852d3d27334af8d840aedfe70a9c638e74fe3649cbb1ec1c696977fa5ec38e853a8eff19696bdc7b94323b8532735968511fe8d2657f2709717f0b304b3a0852d7d0514aab3866b0f84cac8294f2e2a0c9d0f96a5e1236313e2c6c32ee0a73c6c61ac70f948195aab729e60a2c60a5b0926e1053fb556e52c52a0b435d98ea70ea5d841a955509793b565a31d1b22c9dbdcbb828530a35387b0e3b07))
(br 137
(k 8 12 0x96c255127e48cc325e7fb346397e5d92a61b86a208dc09c3271625be469f89960c3e133518e5b8b8c149fa3428891384875f8fa85a889f96c9fa6e31ca72dd0b697cc749a8b16693f18e87c8e0a30c939ec878c393a5a9724e91c1dc249d37224876a8bb31c7f8eaaf4cdf3390552be7e91953152e12c4814e9232e22fe7f1d21f3509321ebf3066a5521e4fe6e4ee0f05468b115e589f49a9c2a9182384b25d9f24bafc914a8ad9379fafcb725f032a47ca72af334c149dab41)
(k 8 12 0x139072a66169ac9c9c94f5160b2313ba0a4e27f4166c6c589276a93f43cf7ae8a7236f9b4c742dc9731c6189957c9e1630ca2b35278d9fe2bc1f6829abfc63962cd1763eb844e7225053549d2a4e596c3878bf2d230d0af914e25dff5149c2ba8d32905668aa588ff30ccd6ad063a3346599a2be46f728282bfc858b13865a4fc95a0c9c9988920a972ccc1a08b12666b0f84caca087bb84752641bdc3050a2a3443a56830991a363544abe65a1946193bb8a141f4a79d8854bee3511519da5b0924693865122a7aed063b07))))))
(br 130
(br 140
(k 7 13 0x66aecc70c77b8a527f0311af748e8614b030e71fa6a26b70b730eee47c46a76e79fa462ec61bdd9a2bc5db348fa8f090855da72b1b0e9b1b22e47484d6c61b35ee4e45aa06a57f85fc0cafa6b2c5ba26578a309f5ac0dfe72b548e857cac52c75ee2dc91c763e29aaf11abb7fbcc898cd16e30d771b7388eb1ccb3244a68a8e8cd4de7e9089f25672c37b86196a8bb35ff07)
(br 158
(k 8 14 0x10b1d27e09d9cb0e461097c89b81d363e62c8ebde2e3e4a589adc8ba0640c87d6d2e2d4a72bc7badc9f529139191d0af99a062dcc784c7c6195ef77cb2c8991f0ff0f23e87a267fabd962bcabc3c9abfc87c757653c91cec3ec4d092b70f63bcc50dee3dc9fb0cff2fcf62b6c311761bfc9b09caddee2fcb772a1f1d4b9664e44e9339dc7c3963f137cb544d4c3739098f903176e718e4752214d86579c26d9f829ca6c32bc7bc75459184aafc2d586f751509599031454291e8d0b0ac6e75d9fcb7a7e23e9faecfeb73854b1b0f759846c4c4e4ff1d5d8f71f21aaa7504b57bc74afc4d6e54a2e23f511ca4bad5fe2a71f2e2606a3234e4355ee56e7e5dcb447854a7cb77bc6c4a8acaa5ef0f6192313f8ea3ec313961c6dc307)
(br 170
(k 8 13 0x4751b15e474778db9c244af5b99a9a9c2f723661c3c2363aff1867f8bbb2e1e8596e235e62bcf918ef39188d1f3452fe46b0c738d554b36362374342ce13cc79a36b78ecdc8e8af879fe3e5236589943c31e6e5bcfe362dd1b48cf99c8bf39cb76ac4c599762655e18e429f49d2669dd34bf88546b0c61a8a59b3636176799245da3a61a1446aba61a647c87f84a0690986a7d356e282f740c669fe84d352329a282993e913469c22163af9658c911a8e966af3fc8e8af3eadc4fdeec36ac7c668e107b53b35661f31b28c659aaf73856e0fecd44cff13f43d1b1d2a57611a27642e710f0d5524d8ee379235b8a5242d52151af73fd8707)
(br 102
(k 6 9 0x4dc8b9857b8a31edcf1b1fe918af25e1e52b2c4488947dee56dfe57b54299351fca98791f2adfe2cc977b8a563bcc22d3f9089721eb50f6bb7390f2b323475ee7f87f0ef432eca928c7ba365b07)
(k 8 13 0x9cb0c78986a53fc8da0e87a46e1425211ee2547bd1586898b53ce1220e6aaa5fe70870b2c8badd073cd4a1867fa12951eeb516e799fe3fe0ea512e7f986d526cb430cba0811a976da729072dc5bce41de5a81a165d5280d45b6d116848c331ce552934e11950a3cd1b0a783bdc20ef75b97f3f40dab1d047afcc930e3644cff0f7a9b0daa1134d48d9635457a068e98e8d92c489dc425f2e525d6e14672adcb52a687b0e0e9d1762dc5bc7e9a46d7e32c4c8c35bcfc186559096d8495d8ed34d54494323e63bccd546e464dc16f093868296c7d23282aec4c22d965bc75f231c31ca75dbcc4ccc73091f6194e8badc1855e42b2d4a44c79b1c12d5bc75ee21e1ec314e2951396a4261aee0e8d)))))
(br 114
(br 124
(k 7 15 0x4dc5bcc448d1b16ea096a81a6e620c14d9bcb52ec96a9e4f0726a5ac2c25b27a4abcbf0a38f8af8597eff216354bf49d239896b28b4f2ab5d16d16a75339a8a72fcb6a4f3748e7b13079c4e6a305fe9396e1279ba9c7d304b583c74658bf16a32d233fade3e798bf48c852664e1332324ec92be5dcf60f09)
(br 132
(k 7 9 0x4b95149d76c90752944faee32282a5264bb5a91d32d924d51b474b72c57f031024c84cc9d6e1444754a4cc9d5e5047d0cb231278ec6576294b126a98949a6a3b2311da08e3196393f13d839fd171630f2ac25d315dbfd92f3)
(k 8 12 0xc944c96abb2715e5a935324c7988b589c3cbb95d93a7689889262a526e6b030b3839170ab52b245290760ac3419895ef71361fc2d55f0f21f134c517799071f44b8799f57655b24459274bafc968fa2970f41d132ed1746b05ff210fe123275b9461829129d8e27c7d26ea75d89389b4b98ecb08d57899abd4ac12ccb1878ab15ec11595788d2daa560bcc6095ed546c6594e1f541196b5a894b48cb8d046aa1d6e30465ad633077b85fc7cf716b07031ad4bf9e94d50e623260f411aa49d7e83c3c49c9165936047c5d6ea522e879c82047d52adc8bafdaa2ec5acec870b79fa3f1783c66061e641ce6578fabb1319aa4ebf0c613443a35163541351b512b6a4d0d3598b05ff1d)))
(br 106
(k 7 11 0x2aaff1372b31f968fa2d44dc8fc9e5ac34a692132af2dc8fb0c4fe5a9b9932798c2d3d19214e41adcc9989fe27e9bc849ec9d1b13e8f8979fa363264f2d61c1c418f34688b648c928e9c9933116e4851b55a28bf4ccaf26e16f29489e664c9e7b13)
(br 102
(k 8 14 0x5544e5172d61ef312914e38cf49cc760e22c9ea6aa341dff1910613757878b50598eabc95c3c9f7f929176ff232b10bb8191f9d9512971f2caacc9d2938438cb5ff3d15140eaa5556a50e923fe3270c760e4653d23e3650c7fa932b12741d6a6454944ca6cc54a555074acb4156c92c50a524afc3c8352a8209b4bd6c708f740a2e5254a7f5a86493252c9ca5b846495e8d4acf45796faa857d24b3958832eb41324c712a6053246a830f9e887a64a518ec998cd5e7091ce5893e4c58e32d1d7b89f31c385964cabe164a4619763856a3dd6657c6c6395e4bb2c429299e91d2bcaaad4b39abce1ef1)
(br 142
(k 8 14 0x4d90f579eecb0cb5f8a695ecb879eec320e14ed6a05fe4edee22c972dc3e8e6538974655ecb7994930d830915526d865f87f26caf65884bcc58d55312134d5bbe4226f95b9ee3dc8ca5e0e29c9779b848985d44d8e09a41b0c8bc0c8bc4ca75b88791b50dce5be1443de7350851cf4349e0e534857996e3dc7fd6d8249c4fbcd0f28685a6aff65d5420d8249d2345d3b8398112e5da9c837990f16f1726a40d27a1a0ea6bfd971913ba6883a14c8891a0b05fe48d1916e3fd7653a143fca2c179d261240d3911644e369c9e7351926184e4ff075d90365846c1c61bfd3d39d834323e9e92929e0e89a122d483c25e6b71825160e2464e65a84c1cff26e26a12c1a4c9df2a5)
(k 6 10 0x8994ef328e4a5961c48794acb305fe1194b96e538fecb13e465fe3faede7090cb57a1220c95c256e27e36798f34e4bb534a69835518665cc60ef9)))))))
(br 101
(br 140
(br 118
(br 123
(k 7 11 0x28696d1c8d9e29110a21529494ab529290e57ed0523271620f6b54ac47ac4ab4187e94ab348b345a91b54c6694a3ac2ec21646195e952564a4b2a50915b95ee57ecc45ba5e2dcb104babc7379a5681a98cd0f35ba14752c557091e629e9fcde0e2d53f949568b97f1566195f5305952a93290ab57cddfb1d)
(k 8 13 0x11315e15ea579c9cdf2de15e9f6fc6c78887898753942aca6f35786acc57e2463992ebf9b89bcadbe2fc9fa665997e97334df0e59f8e593951525298e9beaf8bbf4a585baa6ab9389725ebf2de3cea72737e262048e95eab8b895b7c57c9e3709089cfe2e3851d1c243ccd7e23e738d88eafca3861a46879fc7c47a3a4cce59fc5d5e5dc9194f4c5e34745dbf0b13eaa85f88ecdcb8cee5a84a5cdfa5843b948b25b2917e4b4e54b9463f9c28117e24ca533496b0d2ed537e7e1ccbf26ca511d4b8e73712a5a94daaca4428c348cf34b8b12dccd3fb564e0b5aaa0c5196e294e6910fe6aa7c8496e49dc252b963707))
(br 126
(br 114
(k 7 12 0x87bcd1715649d5e42891cc5274684691f1752d048786f919452464babc5b88157a962ed505b57e63a1e2627c8f529238482966693c5cf324ef757c149393f50e2ea889f8de45bdcbfa9835302409d45f917baa345051a65a29b11275388792e05315e42895e5fd04a0afb179b8a541caf22c429335b95b57c5daa0de8122ed529c8b94e8d0358b94e45a958f1d)
(br 111
(k 6 7 0x9512acd2441cd2a1b4ff42ac40d475a2861c8c58bfd0ac91922a459a058666ca4598af30cea153074f8c34259305)
(k 8 12 0xd530d1d1625c63b1312a6a8ea9299a588b2a144fc9761b563b0f11a1167b6a962ff045a9d4a31c57852b1e9f1d2f7138b8b70a763a7c5b9fc18e464cc2faaca6af938b70ea51daa93abc9b42430a4a848af4958e0cac725d16a5878b109f87a2c409622ac8b2c6a752b1c4694e45d4a93abdfef31477986396e2e5990930c61ae317648c916261a14579452bd1a95494a9a5626751204c31862ea5a089127ec328a589227fa54cd2821651615c669fe593088795fa558ca732586a59487fb0440c24c914f849092adfe57916a541ccd0739cb0e0a2a70509fd54ca5c4ea3060a98a346153f289454fe2e244c354a1431c8f3094e3cd1645cc34a52d2969493f30ea6a2e14b245d8510f5b4dd2b40a963af7)))
(br 114
(k 8 12 0x20484a14a08af9c9034288b60a94b51179384b94aaf79b542bd56408af2060a2273541479c244c607411ed4a24b090ff03709b45793144d070a587b5452b85e72d1395788babc8b5292214ab744c45b04aaa5aaea2649e0a53abde62ad172fc8b29cae96ea5246068d23e14f27578973560e84923183051830763885304a08ea4091a23c8152cdc0255ed587875302b511abf294cf0bf39889afd0260d4c5f94e3859e17c5f9837d8baac938ad8feb747d0e41d7e10ab752b56062ac811923a98e9112e45d6a429824788d5598e8724a3060aaf061288c74989329d560e6b698eb9ce62e96a95ef1d)
(br 120
(k 7 11 0x10f1b425e7e08143cfe0625c4b87b3ab0c3dabe1e174937b85d29a812c4f77fc74428a79a8c7216f713e5a98f0f0daff5891f3fcaf15f0f495c2cd11d9391d5f98e6685d474b747cc7859291169f8a94ba6b1d1549893f2d63aa691aaf26e1ed5e27d4d4b98ecd8788711a22d6b4d23a22ca740a243acc5fed5)
(k 8 14 0x4aa4ebf192af14a848c711653a956218c7345d5e83b3440891639535785d312c1215fe3291d15eb15a85d15e9516a9093dc093b999547f95e0c3274f92115e53c9d1aa5286183379987f9547f86d5aabcc193c7463840bfc57a547fa7a4fa964f098282ce3b2740c39b1c8d6abcc144a5cbe6a40a4aaa935aea8a576a2a089aa943fe3a815a94128735668a0a9415d4b271092d54a21c57a547fa95e61b452a129564cf44d95e2bdfe61a34409fe304c32bd1a1348bb0a5927a4de4a5c55b29e726d52c748394a21d66474b5272c32728d2cb360af7)))))
(br 146
(br 126
(br 135
(k 7 13 0x4eb7c79a124c682b119a78a63350a66f82a6d24a9d66237c8130c5ba0e850ea9584832a0412d025d66ca4ca87d41e2693ab64f55b848b32bcab6698305394275e225cc719a4a46af712ef1116578fb37b488530a4e1f43ec6d3772c74476da24cca3d909185b4c753530c31caf4aca5ee2c43aa3cab6fa944ae4698a0e3c4c727cc39f8c72ad5b283311ed079388da6f1d0932ae8eadd047b42dcae1)
(br 111
(k 7 13 0x15e89a2e811c266ac49692ea50c383a123848154891a5d4a55a0c2a60e1c25790e9aa5444d0b5798ea59c898cb463c8d272b691c5c4b8c35fc1e8e8492307f91a6e6397f071c231caf9197e93c2c588a370a53173c656751234a4c7858cd2145284b59a4e81126c783a7c155021ecca2a4ea0f6bf4250a224850b2751847d52956c9)
(k 8 14 0xcd28e254b114ea52d93a294ab43c4c818a9b84e585cdc4fe268ea16283132ef0542d6e1e2ed1ab3fa8e53bcc76c2d3757c9c478c7708b311d4badc2b9628eb1cc9a787d1ec70ac4cd1ca5058f1d9f98658496a6e4e646e115b9fa4ef30e1a09da8eb955f172be25672abe6e51c95abe3649cc38b9e6304b9aae3a849091828e99a28d660c25f52d3c254a53aabe0af72262ddf231ca77099a214b1a6e8db8495b0cc944ccd3789728ab7106c732427a064dd5740d2e28d377b8e129ce5639bc24cb1418b772a524a4a8c8c8dd063a649fe9e32476a745996224ca72c4b727cdc96b1e7e21661a5c8b4a4608e121cff1b25276c0c529c2c74fc1c1129d768c320eed4f91d1c337095709868193b0715f1723a4dcc746dc244de3273a92741d92324649571d1418ec5c9ba36f92464dcbec6c8ea82c78389321c7b8bb85cabf)))
(br 118
(k 8 13 0x55457bc5232361bf1b113a99d68e49c89b3cbf958af4f8cd0b790c9de7051e608a72a1d7e1f48ec9ccd30cc6226e510e93c7460a3af737d3630c52bcce51aa4a4f97887d21d7e52a2f1d5bc0c96a269f9aa8d87f17eadd44515be515472d2562c6bef74d8853dca5cb410f1d27d7f035b95311b54656729e72d19e4fcdc505ca30e3abf93852d025466f2716e4f8b36fc6d2970c1c53dee6f8a0b7cf749c91a362b29754e5a1aabf93a6e75a38af25c6095edf141528c32fd03274f830aa65fb7ca316e2fcfe4fa6f2795927307373de3a4dce12a296c9dcb0b)
(br 124
(k 8 15 0xc710355adc8dab23e8af9685525cf78489f5b53d708f340d0723e3095ef70ea79a3ac71ee858af70b7d4b05186848f728a9899f0b4251325a9cc1d033a89f8ff0727661bdc5155361b7c94b3d06243132db097988fbcc5b97e4a59f0346d3725233d6e9a952f72f69bc1e3ab50a2c2d5e8390b1459ec1d86156260835bc1caec4c4b9930b40cfad529a638cf137078e92d26e639379f91d8dc1dc21bc969ef455785fb3c2fe071f31c6396e8dc1e124fd031b412e7dafb2463aae55c8e26e5)
(br 120
(k 7 12 0x3cc4864e66a6cc328650ca918643afd315a85d08740a5d234a479a527b6ac746aa53132da26ac34e92f3e832a4eaf12eb71f5358e9354a4898559399f8124f311862055e4dc756a57c5895e6392f350575798e4bc9d9a49c7d70c3ca88c39e8950ba6a98655b68c3243273e86ad743aa740e46d5493d54d2740d463a0af59a9b2727cc715e27d670f669270fa67a55c305)
(k 8 13 0x1350b285ca427b0f94ad45596b1d127274cd95893a7430a94cd3563a3048ead4d513a6ab0c608959491e55a944de4ecd418cf2530b4ecc328e9c857c2e563d9ab270cf858a933f0260ada93929a8c74eb0525231c9192949d5e16d70a3a654ad8ecd23a102b758867a5f4b2cf0f94ad6122a2899fc45a6ca933483956c7212528a52530f47d378eadc31d47879777baa60a69d67abc638b7878b78f8b74f87d3545b94f4d2c2545aa63c1cfe5953754d9e2967b50411d4b3fd4ca88a621c9559b54c72ad5f2782bcc5793549d1341de607b4bd5ec9193038493f31c3ec3d414dc40a1642e6e1aaaf87bdc9196e1d4409aab72acf74d810b413fa4ebf2d4a084d40adc7543c0e3a29b0f2a241e6e84c75c2e5)))))
(br 131
(br 126
(br 152
(k 8 12 0x8d07351dda70a5248c549868d0bf9b9718d8bf49d3aed3feaa750b17b9093fc84c6c879538d9cdf213f1b4a458a75da43c5f9cc59a751b1be1f68245b1cff246a770a545393e1169f0794252e30d17292b87bc3ce67f87c8c18e9f4df29c87a2d8ea513e8e870adca72b8f95f84761e93adc46df28eafce611d5fbb487b853a48cc11c2b7246a51d58ee511a4a8f92cc3951b7c9ef413e913394b145913226e55390b0a925e1ef921ebf618b7a4f2d48c72a469718689afddad5)
(br 158
(k 7 13 0x5c52b21e9d8c743e57130e17fa0b2702dcbf70d045fb0d0f829fe84c6c1bd069c99231c49afdcb170f78dabe82a6e3e54f0be1fd673b49e1f2905f43d4a939463789f28e81be586668cd29445b0c649229d6f95122d1b1069d2949cb95c323)
(k 8 14 0x1f4409da4e92a6548db965648ced938c744ca2c6c31e1661a3689c9e0b4118617edf858c749c9dc3ca795855244cd0c32a916102df4eb84f9396473911bb88ed12adfa88953e6129ccb46a90f2fd3fb889da6e87bdc32952e1a09451935384842a8f1b2f34531c76cddf27fc74b990b2a3172ca46cff44e0b41516562fc6fc2e4e3e4a0c254530a6ac9ce512b76a8313968c929ef925a6fa8a82c2d172825966ee10c335f3b53efe93c3ced948d52a22dcc79c91b94c148dcb45b9827bcdc8d963152a587e5a504c12dc519da609be6f3f0fa6a9862cd273f91663a069f16e9496651d4f30e3684c3c60bfc49d5328a8da6e8d70842cfc61c9d037683d94e60dda37a12652a646e0a7d72afe3b49)))
(br 118
(k 8 13 0x2dc95d1491ca50520a48d865161289cb472891bce53270c14e92729693cb68a2d6524a493cfcf79b8e517ba5a829badc4397e3ce5a948bf9ba47271233ed45ab1d1ee6f9455364e544e12563864654d1b93d061229a9d10b8dbe65a2d4939718d9c42751b93b044b56e4b6a28da0630cb53cc39ac49693abf93b54f98e92d07584b7c4d92d8ebdc9197e2fd6e70c0c849035bc6c9b9aa47c9f25d862e22128d6a5f95d295832794d5461923354f74d8a528309282a59ee8dc76a24246aa53030e6f74b4a8a131b5b81b4e582c6d0970820eb31b14b5fa468d9419bc7509282489e68e93e2157e5bca64f3d099a28995340ff2791c251d8d85b8b7a0963094e8df0ff2314b272fc7ba3693ad6522165bcb41cd6f1b186948aacb5378ebdc48c9dab31)
(br 114
(k 7 13 0x438c74d8b7575c3310d5aec4c7c8f94d87ccc52752927a6c845b91a2cc52bce4e555c227b273e627052a648dc25bca6ad4bf8191f2dcb548df309137bdaa22958e2ddaa608b50a72828d0ee147c863bd86056ad52364e215c289a16652962379d1ef37428c742d82a28a8ad4b742daa7da48b5226245aa6494b5112229d02a088743daa7ca6eb71225060616ad579c9c919f281b867b1d)
(k 8 13 0x16e204c748cff7984ed6e93c74948b740895c9d2996bcd6a4a51d27a2765a63bccff66c245393d948bf0f626d537b10b2dd861f545296aa09b39d7c39a370b98cb56a1213ed746188d9f6634d18663894b0e06485312961e242c37bcf442e627f9524ac7bc2d1b61cb5aaf917e9389b1396f8b787851d5636c32aa9ec4c1551b5bc749ca568eb85f24b48996ec716e4b94a0a6b74d95f66c3c2a96a4e94e52982639fe2945994e7d264c1aac9de6304aa8b74f4c152c9caea5a9ea4e16e838f92d87b0c30c8fd250679b344e89b5a8d543d86669272dca09f4a9354bda1693b0eaa106b749d392369daa7519ec75ef05))))
(br 143
(br 130
(br 158
(k 7 14 0xb741992f73fd0f15ea8bccdf18f50dee354f1799be43c5bbcd1b14a438c957bdeeeb30852c2ed819924f9e28790f3c503799becf0be4f90f2365f325ee4ed27505e68e98e47447d45cac11e681a6723106325c2424e126d1d45dca878a51cd033fc55a1eaf799bf4d0a5ae8f71cb333c67618e57c3c72cce2655e3a43e5a708538ff4338452ade12f9)
(br 170
(k 8 17 0x3352151449cbf41226a69daaecd41fd6e5764e67872a6a46709f41f278c76669d8f13dcf93b6521ca7bc9cf915393bce82157c6a74ed5744fb3490d366b4f26a474d5306521832751682304f9908e5092a51f28d0ea3e9c29d1caed11acdb0994609fe3c4ed3943fbcd5e19eb3304a092779a8a78982af30c70bfcd52b84930c8723aa0a6ac1355ee1ee79acc8e946c32347286f79abd4e1fcd5274f13b47c9e678abd6e8915e7c8b3879fe0472ad5f27798b32bcf93045064f0915646b35ef2b07d2958e49c505db4d10f46be446bdd5e61903086f73c4ed2b6a69ca7c9cd6e1f26d0aa7b9be8d286e52746fa12ed60a6c2268d475f24e90b40dda12784c0dcabf)
(k 8 14 0x1474ac99bcd0f276e54750906a6f8ab7b941a69334b4ff52ddc2e913425da789fe1e2af3fd1acf29e1cb414b51a8e92d84be4708e1529538492d424e1474d52e83507396952e10c739a955d1ff1d4687905d5796a890ba1aacc7fa959a3b47fb8509394cd4ee14848aa708f93cc79aa42ab84ba5852d30d09384bf768af3e430a94c346a54768f72dcc71467b98e5995896be4cd8786793391abde644c8995eed72992384e53dc5bbce3a6509b8788dadcc73dcb341859bdcc725b4725b0f1ef1d3a91b14b2915ef1474ff4f8a39eeaf276b7798f73e59243d033dd13474a0b548eb1dca7d)))
(br 118
(k 8 16 0x4cd2146cf12871d0c348867adc9ead5613e523226c1948b726e9f9097e7294d0ea52db49513e4deaa78cd4bf29ae53866222494d2ca094f26d6b551759fa826a9ca60a473d4c4a18a1a1d2723a2e98afe3b0311b7c8af8e89d1e32d37d2725696a8b21a49210836fa4f2d13f1b476630b2863069237c3f94396bdd1b95858682b54c523729033dc32c9ca1a361821da0ad4858a3949bf2d29a8ea564fafc4d96185c8eab09)
(k 8 15 0xa084399b2d43c6693d52c75ef0911608b0344cffba9599c8b116294c3cb329e5ac2cff6683dca4b32964ce1e40c892ceab1d4b4ff12d85a3a7b9294753387cc5aaf118689a065ba1230d298784d9829cdb535103aad0cf11367ba1e549be2fcff859e72d5a89929cae9322aabc9890b5790b1870f4cd033ed3430c2ad1a4a9223f8faaf8793326e63c3cc9899ff3d1524f5864ae1611a51c6dfe4dcb5aaf92767ba621415b9eef32465f9c248c5ba46d5a489d98a1f038e88eadcbf8487097f310e623c5bb543ab1d3546e6225b4d70c3d0b05e66b6d469314cd3743e7a07d9b98f31aec4c4fe6e5361e81c74b696d3e863afe7a8ec25f2e5)))
(br 158
(k 8 13 0x1213b476a83034146a96aff18e354b8c752978890add352669aa12fd475f231c97097669276a9fa1f60af120a608a51f5097e87f6abe4970f27e475fe505170f64d67e52b85fa2dc989befd06d96c24f1769033c453a6efd2061bd5e3c50f6390ed57ca442944853957b55f22943288d9a836abd4adf2724ae1ef9305fac919e8b88719e9722e7e294a1b548ba7e5be467ca6efd1f305638c120a42505639fd2f0fecf1da282d514cab3c5fa82abd37939050fe354848f4aeaf15e5a99a4c94a970735798242556c71fa1fcfa6756ab787bcc8e887b261212e81b3ca4c3cc70f66ac9e0a2bd0f11ebb91743ecaa995c48d31579315fb55fa2bc970ca204875788781926bf12e5755e84c3c3867e3866e879237eb1df2e5)
(br 170
(br 95
(k 7 11 0x98b543567e85c746089aa3487d75aa2d63af93840e68d4e5217c95d84b943693f3a9aa2beb14144bb25be0aa98cd5ca2627b18e3da148d3943958e4592b233fdc21c23acd485ce50921e9ba1684cc454c75f2fd2ee3f41fe4e425bf2b2c9053e44766efd1532e29ad1dfb273aa064fca38259abf505425caed)
(br 77
(k 6 11 0xb5266f91fa7692d0ff09109cabf55f2720a51cb7798b5789ca274a3a6eaf7ec3c4fe6e3050eff1322adc212cfd355f22bd0572b1c84864a5d3731dfa82b7c93a127c8a2c1509769becf)
(br 149
(k 6 11 0xae94184c9cff13129daa5a90b8ebc45a853a3505476daf937c8da4e42dbeed1863e56e49879abca725c60c164e46c78cfdfe0fe4b9f4709630911a49962a7639da4dca731cb4a5dbefd)
(br 68
(k 6 9 0xa2857a35caf918f090f35064e919f3050d5789f21aa3abc4f9a7c747ca4e49e12ed11a4b94f4256e504e14e4438fa84d864e2bdfe54479d047cc248b156a7638b3325befd)
(k 8 14 0x23af128284b1c638f95b92e968af2ddfa72c3c788fd7cbfc30dfa78b7c8ea0a6fa1296b3c245e27c8529f35d334c9829053e5ca1f281b3cdf769454b482a469facb3914170cd4c128284be4ed7ed844d4424a793c151d7996910f8ecfde239472a0a8d0a75a96f1d7c92f49cf31570940cdf769353c53947476d0459b0437cc784c8c8ea46f97ed3c819338790539491bf58e3fcfd6f857a9cb767843b3c1528d7c905938f31e7273e5fa789daaf123829f2354757e8f33e5ca48b1c879fa7686d789f2b713f729be769e26792779a9ec233c709e27e9bea7084c9de633df208791c9cf97e9e2af1c2728e57c9e22c4a724cc17eb1c49dda7c9e6788913ccf187ade9e53)))))
(br 164
(k 8 13 0x5b52d19a4c457c2e5af1266244faf923619f0f5a8a5799ff1d21e325c216e4b64666c3de62d48d5744e61f1d7cc148e882a3b0f7989b96fb6cd463a127d27e4de8e31e1f1d7cb948287cafc7f9592d8e8f9729e64b495c24f340d9e51d2b3ce4e515756fbb42eb69578b9c74c99f85f2be4ba6eb72be4d65a4da6ea0abe4e0f99babc82a5a2be3b4f2822ae3a969cb3f6383dcb47ccd478a8331415fe5a5412444d55ec9415be1f33b267410f995c15271166394a5b91a6f8e161cd46194712737a7a831d87875474e5324709daa08ed14ee58ecfc6492d76b047093776aeaa28ed9acc4505fe26b478790539535474399168d9bbe57efd)
(k 7 12 0x2bc43d6a24f0b18f2d43daaf11373c56a18e8797e8d6abe42bcaea3abf33c38c3d337ca06e50f94891740e3a848b72aedf49d1b35656355037294179bb4968895066e15ee53cced938f3186f17f831d4aa2cad396f8589869fcd51d3e452d04d51f212a37a0d1e1e43d231ff451da06f0f4acd5414749b9e249dda87b5449e46575338e8759ab957efd))))))))
(br 95
(br 131
(br 118
(br 132
(k 7 10 0x8d0c23fa549587f87a14bb1363984dd354172a1e8e89b1cd0f396c29d123c28c290293a1eb52c2959e895c3d0349cbb0b28e99450d761c61e2664e95aaca45a90a3853e1fb493133d8e8526a27e9cd7609b1f3f4aac4d231f5cb45)
(br 112
(k 7 10 0x50d252cd290b322d024793f3f0750f34b4b92b495befd12e9494b23a794091d4948ca3a929e4e7270435868226e810f28f8c8a4ad4388eb5519439838d54f29f8c345a565212c7f0df9490c52c81a9a4e792a41f4968b92c3c5250a07b9fd4c495133dd450243c21c92a161e56c9f93cdc494f74539850525a987f89c3d3f24d1ee5)
(br 142
(k 8 12 0x40c4d9d47d1364f85b43a145a8c34b9764590a0ea9716eb5292852ee6e6507d9495125a7513d94aa6b5119a9b94e230c9b21ca1aa28b3950a8112e458851c5034d85b43a3c6081ea14a288572996921233a96a71226c1aa88b52c94c3c2a58643bac176525068b032764387561c9e4a9d1137592987a062aab51834528ae521e85042aa65325a892929260e6e1ec89496a70f8c9454dd2928ea5a6e754acbb7e8c321c713949d24661aa649cdc4eea6a2c964e7310a30c3965a5c5fb4b4b8fd2a63987ba5c65518791f3f45cd5594d0d2510e505234dd46061e439a7442a5c40d234b8433f8e69b14e56ce64984781a1e4ed5)
(k 8 14 0x1cb2d15296a0626f51758f90e7372835393c9454527878752a53e5dca44e89d8785bc3c3964a5065a94c9d3620a49eab2925293c94e5758b44089d8783e4e7254152d72a524f92b3f44d90a0b69724c874e9170f24a2de1e1ce4e9f61872c945864a9d233370311747387976494389cd3f297593f4b440a6e9693f5052d4e8a387b254f4c6927acd56530f07320652bb04647bcad4d0224f196aa6ee5899f42ee264fd279e84b92b61c9c5d8e582c4ceb969234ac43a57491d6bb136959525da4f55948eb1027d3544adbe2a32b938a6d452975a06750c654aec818bb49e265353b75b964b450f637d3f4b93f758fd16a9b089b7dfa93a96753ae564948191693b0ca291eeb4f84a9cd2911eeb5d9230af251aa494e64ba6f270a6a74e30323c93873126d53e89d43c4c4794d4ed4192badcb31))))
(br 114
(br 146
(k 8 12 0x2693af90c13552746df27d20634d233f43568e3acc49b93a1ed026383fa753d4b5ab277ca6c4e8e75893d3f4c71475b8e29d4edf30914d97bac81aa21f273849413e469a074d1834ee063e5a6639d4cf4d89d13e7546c2884e9d486516270314546da6608c193be43983ed048689b550e27421ce647a36752a2a391989a053775c7497a321cca591340d4c87c6cad953a3cde3a24e7b12e811275bcdcbea9ac746c4990e89a3df231c4fa3c16a367d0fe23eb6a8a149516128b47298de8d9d5fae1)
(br 132
(k 7 11 0x9da4755bea34429920d5f270d74979fe0e2ff2744d5888f114a388a44eca909c5f217938bfc56dfe899b44d70cf4be8710a341246874689d45d624bd3d6495b24f490e23ecf5c2fd242555fa81a4623d4929cad9c440a55f248c7c9cca4c6cc75156204d7fa5f3d215c256d2118e47cc5235151b4d1fa2dc69a9b5b2360ab4b7fa06713867a214709f214dfa81c6ca6bfcc7516931d)
(br 142
(k 8 12 0x2d445eb7452b6d531c48945136d526d04576829f95b8b96b370712a6819350263a9c32871469c22ba653554d3856a6155da092d8b85b9c26511a3d9f5033554f310eb4148121ce210dc2204b1354e18989132481d6e8244c4dda6ff8b8a8a331324c632dc40c0c389f2d30fae153cf42350e6a93782a767085f0eb4291a7e934e10fd3286542a2c09b03415aa609057e9f6821fc8d9fa7d2744693e8510ae131c7fb554e27a3d1f482a74c111381b556b49)
(k 8 12 0x5045aa7b2711e12b4d5746a5342fbfc9b1a693c4daa9c86f06d236268d93aa738cc4a69499797121c9b7c895c9c26a7b535cc9b8e252682d344dfe296d38bc847f88d08d489c34d576828992111b41286a09d72d48e921498dbac2568253c9c8d8534e64ea8c4d17256759418da2ee148e7b05097bae820e646d399e87346bae0a8b86d234a72367d70c641bc1be0a91a0848a9c64a7b171378ca5ad5898bb123411aa58c5dfe21c7cd744de4e7f94f412c66248c4aa46237053e91741262a70c782c5dc2fd))))
(br 126
(br 112
(k 7 12 0x4745907f22ca9aa8714899454a62750fe31dbe37ce61fe3621f3945c1411ec329d092c91308669a132b46c9b937469136389cb0ea71d4a4b1a3684c9e92324a4a831b0f61cd3e54cea6d92a1493a7e2361234c971fcc71be7322e722268ba0b390eb294269231c1ea6469b0c3f98edf22e6211a7f30c25cba2465d46d0e9127e7a4141e974186731be2987ea625c96939d64a95)
(k 8 13 0x14b212489093fd1645c619c461a54cfc953739c6c9ca624fc39d25394c5258ec0c3990a11a95848957faec3aa524a65692885c15233548592a6ad0491a1729939815148cb55252442eea29c8bba4a824e5192754948c162624a9d24649e164da26d598955176954942c50b2984b7c93a3a4ac829751d29e8a594ea1943eb24298713e99d40d45619d64a22c91a37093fc4597648843a44cb4528b1d1418995d8e9bf051d51a37c39855439231303f8789113b310b3452e8a2c95274a439a068dcc4ea4cb0c98a964597693bfc398b1878635d93e4893243c252a2934512d8d8c943e7b2709193c4c898ea6f8b0c3c756188b2bf13136c352c91b7ca748cc5aaf9))
(br 130
(k 8 13 0x8f44ce645c6c3e8accb69254e4a9ea1e2751b8991b27f438e82042a9d53a36d64b0961649f48dc7489945399131fcb59cd1a2453f5145ad232d6a90f1f438a5244e82914753a5dcf64e43caea349e9139fc9ca087f5ac6dc2f9113245be1f43991aff0df48a56c317122e264f52661c7636e71164f9fe29c45977132cd023851b4b4a3d14b793749eb6a3c74bb39873514c0aa3254e40c67e2451660d743d91961a1e1ccc36491b23d3e1f4a740cf450ce23f830d26172d4a941484a291f5d0c38d9fe4795139c7448927878a8b0d418e9411fea78dcf4619165d92224f1d2ec2f9cf0f19468c30c630cde512ba90a3475254a708d87992174734898949c858ecf42c873489923a84b4f5513263b490a3d64ea1cd278e92730d0b64c953aeb)
(k 8 12 0xc31fe236428795d1cc9593cc4b188daa89f49e634510f6194343cb7a06d3899fe32439a47214a49f2462527d89a464f3d13646d03619a65343ea7c3e8aa57c298e69b4eb264f2524e1bc4ec949922d364c44da5c9bc3c8b61843a9c8b21e4592e254e6c348cb4879023a8a910b1b16e438f67325ca705d3a87135a063a3fc9493273c944a52540c9da3749759ff1d84929274aad34409273e92709e1f53ec308b4fa6c39b869a26d274ec9424eaab0cffa2949496125d91b3fc87cdc9d354bb98cb47087b89821cbab70b72e9f6921cc1a94f4daa88db8440c96d3096514f660c9cbb92c75f2b5)))))
(br 140
(br 126
(br 114
(k 7 13 0x1831748c28a7331c9a17d999bc1448f29c949b9f4eb1d1419384ceb74527f378ba46639098d8474a25728a7b089c385360a3627052822da8555804cc49747bb4919414bc73c8d1b938a0c5e1249ca28af0545c5b6fab8cbe26304379f48d21c7b2163ac9266458738b9338184b9f5364746092f1712b235793f16699c149bc7457ae32f263231129192760c5e26d5)
(k 8 13 0x10511e2a4fa1561ede3558e88f989d432491a367f8e2e73b4ea37cc73fc99c6c4488d9ec8926ec1739da1f82a345964e7f95106af18e8911275493f36966e78283db9ca0c8d1a1171349c474b236966e70db09648f1226735883ea126d2825976a143e912608579f4622563101d8bbb63a1042a8eb49227713b42e8ed3acc43c84db8898967713a861dc50a53c74b2d5131516521ecc34249f8af3fd8259a12e782861a1f4d15e848715db9cf144d621be751e22c4eb1325678bfc3aa1ec36a849d867b07389cc43547b3a9767d27c87c25da95))
(br 118
(k 7 12 0x4849bbac7592e214751b5e30f186475e24fce58288d2ae1247455c24a6836c963a18689cfdc2f187adc96870cac89aeceb7896d0fa4cdc2bb828428b69c3254d4953c88545bc61e43d2b1d695aae12df0852088560cad9ee3a12d98947899d4a6c3c4590f2bd2d22c97b5a4aa4c7616d5)
(k 8 14 0x145036c3e7e18875042d35c206236cfe3b0f92bc4ff11e1d46f9666093e5d28a30c9fa4636313092443ac4d1d608a2a1439adc48a7e5db7c438ea6f9760be5148b043e8d738c146cff2369f37cbb26e39c959fe4f9ce858d839c9d3739d8221cc949d372ec812adbe951826f9034793324f2b8d895c2430a373330ca72ba48976df0fa35d7051133995e4acfa4597140c858e9711343a9ff2d1fe3fc4f9feb6d361e30cff3a9f43ab0a2287142cff9aa06448d343c31cfc26c733ea242684b2ea2e970b22de1eb340c75e2d527a4791a8e93f1cc0a6af46922c12dc84c6c1cc8d9c93714f4348d6e4cc93a6f3d073c3a3636eb828911231b1f4aeb245b56e5f47d60a3412f450deab5b83ac951747c74304fa44d1a50c8f48cb745c978eb5606e5)))
(br 126
(br 152
(k 8 13 0x42421e8b259225d9940595b85d4266a65495f29d05dd7cab2648732bb443a6a4e4a0c3cb5a6e5d265f22edda951e2504594688f2da37e6b0f4ab8495a1e4cc3f93f4b98e8da55c28e89fc94c349ca39330f4dd5d7c8b71235168e7ca6b2712ea3cbd1d0e15da8e57cddda75087259477c893a1e6321cdf2c86f1356fa1c53aad3348831d5ef928e5c64eed4ccb897d85a46df3ab549f9fea3a6e21d4e5742c53b092467529e6a46caf90e8da6e7110eaea3c757c93d0fa9c90ea71ff336a87b51c29c8c8715e5588d3551d439633715593a6e53cbdda1da6d22c29d35639fe2c4a79b9c47f9edc2e5)
(br 146
(k 7 11 0x1171e21dc9fd4dc20873ea3aed12325d2ae125c3c25d623c4f94c8f955aec7c8fa46cdf2a50ac902a68b49769819a93f1db1d78842a3c1533f7687b25d2af148d1b708afcbc76d151b584e17c9d41d5922a751768872a30f45e3a293272adf256c87aaca3a5e14ea64bdf2c746dc2e5)
(br 158
(k 7 12 0x1391226adc44690a91859245aa15463c24d59a89122f5b4fc6ab24488bb9c9932382b7c515765861223c7d879aaed0391fe7b829494149aa0b0954d3945d9211255182828f63ed25aa45c9521562e50591225dc151a11e7f05761a452a648950b1389b4979fe7b48dcae12722461e639054253f958aece4a0c243691ae11f65e1865514ec92ec37a441bc9d48971649f4a0aca9ac2429e0a849c23db964ef9)
(br 170
(k 8 11 0x246255be3864e0b7878f99bcac2467f2782d04525924fdc26a9272a32313770cbddb2d19242c3ad15aa5160a2badf4889d416822656526f232ba2bceb2f395f207497b94548f64bc997ca343d9f24b91637cc791a55c339000c8dbe53df220a46b7c1e48da0be52243ca8aac919cac728f1b8493710ea3a4e638874b8f6950ee4dcff4b8c750646848f68570cd43692f356d2ae810e6587d04f11563066f492a5da3c4711528d2469faa210e97a48f685708388f6752d20e2a7328aa76a35f31d)
(k 8 15 0x2bc93b551b24ef111ee51ca426824dd418e90914595c14849ca93cd472a1f1dada248282cd15054e87b23a870eeb4a4ee1428e115b9a969a2bb4ea30c87bb52a10a871d48ebb5ca9728a4d54526e879571d414bb769e270941384754152a1a71d37daa21c7b0e32f24ed572acc96a6a4d5925b472d1472cd50976b0446e6e2daae9c32f2db659c8ff2de76cdd414245d9094aede97c3c61891539327091b84c9e6a514769d45521e1ce6e55b944e87d9bc163af9)))))
(br 118
(br 146
(k 7 13 0x16eeb28a152b74d53a515ab0319e61d57949aa3844c9f51d789531869d1838fa5e93a7e4a499a9c0c264fa255c28ebc4970f2a64cd3f9593337d2128a30531a3c9e1628eeb34cafab3277c86ab4c4d9a639a3c4487354ade0647494cbc61897a99c30524e3aca8cfdc2f13561e750852f90b1fc4c92e755787323dc254d050eedf49d4542cfabb0a99fa42938afa3c47a1d171f606e5)
(k 8 13 0x1051e2515d61d66326e071d1d633c4d8cf25c0e3a524ea424f108f1f6aa42ca61e176f91457ca1f292153511e1f68b094ccbc4d9d627421e06598e89d16b291759e909aa8fb578785788a8d0fa854157614921cd38ec0c9aa8a3e935516aaf94b4a1c14ea26af9415cac12aa9096151529848eb5a53d07daac0c968b29195b504c1aaa7b054844ea52429299a92a93c261e3c48ba521747d96a4e60c1531073a2a53095db7c43936504aba1d820eb210d33a931a1c76164f44858303879ca4d495bc5211473a8afa6f3172c9d032ba1066a9ec3df2d5))
(br 114
(k 7 11 0x40c0c738e74e8ea8ebe4538fa1533d759fe3fca7bad2513184be51f1b11a0fa8d117468eb1d7f81b4a33d8288e9399aa2c8ead41fe3a31cfa4dc95f2c11124c4ad98269c75fe10f271cf49828494aa6516d3a8b23c92238a742755e4896d2635d45a345864e556422d49da5f5d9889b0e727929f5f2d5)
(br 130
(k 8 15 0x14711a2749b391d71d09d4b5d64e4cd91a8f265f31b25a648913253adf16646df25b5e296b54ae9e23c4c0a06f93e8789be7d4a8aea3ac124e2daa98d91ba8a1250672eb302a29aa43eba8ebe4ff3851a4a539139ad873425828db9c6488d5b8734758221471235beeb4ed544693a154619f29d2668d3867210e7310e4a91a84bac848970e3094e91af96084296ea3cfc5ba3a43c73a7f1d51ce149cb20f68d4888764bae360437592c4a8a746a44479e2bb0433db25be2871d2b6474b22dd22f118e57a1e30caf1f40b75d3ea464ef96acf43796e5a9036a9c22dca9cfc228b53dbae1e2d47c9f52d0b51f5c2f11ce7ca74575e22a2eb3053a4a5aa7cc74ea1d6991326f9f2955d88521693a741948f4ebe59325)
(k 8 11 0x6f95f1ed1798cb5292cc94c3c09db4a0512598298ff0b98c740df6da0aba40d2728f41a48af0e687a728b2651a49d2909530e4f312621be4e8d12ba48a0a572798a427da28a0c9c1cebe819f4788c9b68f106f2734d3a75928a71592a863398b8c9c93a9e3d3ec3ca185045a630c67d93b242bb31288378f65b9f65243956919ebe4929c243c15d98ca61f251d630c87087aa903929d45567ee15b93f43d036ac75e23c41f53ac112716da39f4ea87b542750e4d8b152469a925d3044ec956f1d2edf2b5)))))))
(br 106
(br 117
(k 8 14 0x973ccfb3d25e2de5a9ec84989824dc3ea0e8213469b9c9729ab79288753c741567a4954d3020ab414296a4bcf49a25c3f9554529d3a8c88b986b716f250ba5ba9cb524a388fe53a7e3a25c5151d37a1eb732442a7c38b7c928d79d49f5b9fcfa12c2150ea72043f87f53a4e9f66c1473a5a7993e8d8712a61e4dca1b9c42a7d0f05d9f93e879493fade3a21e25a7f4badcdf33466a1ea9928668cd0dea720c873f19a429531b23a2559b2d24a53b9632ed)
(k 8 12 0x1fa0ca51869f060be64e4ac8fb94418f98fc6c89929275db0f5b8e5739cc5294e475e6134438891f592a510660c4df266843adc276878e93f0f769fc3f5825b8abc2ca5a82b7768f31ca3aadc278eac94d9190871d292fd1fa1d492a7d0f93be5861944a9198795140bb59a9716e25c52addca10eb71ca87c4c9b7cb4c828a926d2d47c27cd649a3f276188c9c4a93043787b5493e3fb343aa6ca57689f4148ca1f29039a0cde60d3e3b89f49b0dfadf))
(br 78
(k 8 11 0x38444cfafd1caa71220513fbae0a194751f4850b27cc95da49c488ea7cb7c76a5d26c107f7687b1c49510f4286f82a5c4ad0f76a12df40b34091278de7b5b8e10f6f7538930eb8283776a0c1cd0649bf5be1cc3e8634293c0c9273ae564fd2f25aed8e9bcbda0c7e92637895399c2df075548735b92f24dfa37c3d2ec319a4a64a0fa669fe0a4a4e119a48dbe1fd365ac15ee16a849313eb944d8853ec14df4b48486f4dc95f22865bc4c554e2910fe415253db3448e3a52d0f92824cff0f89a6e9b20a8eb85dacf)
(br 64
(k 8 12 0xd30f942aec3e9f25743869a96be43ea4f09928f93ac7caec21c7e3fb4e3ab514637d4a899360df7c9cea513e8c8a53fbad7613eeb64c14247257b8e124b2914ba987b92bce122ecf727c268652d6a67f514df82b347c8bb6f81aaec9f0f764a1c9b2166f84d03f0f7b94ec34283f27c1ddce4ddbebb529c24a494c947d4143f93ee108370a0a4e6528bb7d9afd13b528928f4a9708529fd198482487d4750938a5c385be3dad46f84b3783bbad3e856184aca4fd4149190f84a529b8a396cf4218b57b8499689f82a13491c27bac2aa93f4b69226e7bcac94bcc968fe9f476a32566945077219f46f8ee3f99e4fa944f9facd1297e8373ac733fc2576ed)
(br 57
(br 118
(k 7 11 0x10908543bdcb125c2492a4947d3d86d1650a2ea7c41a5a25b45759472772d1fb0987896a6e9f47d0f0e2428755b8f7537b88510654e4ab737c1f4e242a7e36c31ee1fcfd439050fe84d2c968de3fbacf75b92d0ea94a92eb4f9bec10529fdbe295092c71b3ad3ebb)
(k 8 14 0x10ac307f4183ebe64a8cc248493e236c3304608ba4ccb4d37cad42e96a8e8bb1869596896a3693b0cfa25c9290a4a98238a7cb7758bb37d0f7384cb2427d0a27d2ac37bc144bcdf425c230c28b7c7b828df13e379293fc15d6cd10514a4d1ceb59e88da0aeb44ca59694514af70c127e6e8dbe464c14fa304608e27d182b529b091a68d9839b9c3258eb941f4c35b846d8666a1c61add377b860a5c30c9eb7978e7394de5d8f714ac91250ea83215a6b745cfe0c37b97685132e51094a94b2d2167ba521f2856187b669375d9f53e0852a92384a94b12644189f42b0c4dd4a4952982b35befd))
(br 50
(k 8 13 0x20af93dc7cb94122a530e0a1870575cf45b8a524acf2ddf233def1d1c27587143b343894e134a75b8defd1c2416264c632232cf4a96e1c4b72ec7f538c31c34b334bb37e4aed0ba21ef90f638c7467bcd6a30cbb14e3790e67a560a42497244539beeb16282bcd9a16f4910e7107f529766fa9c6689761a55fa28cdf244850499dc87388f621c6342b0c244ea428fa3fb044a90a7e8f792b345293238aeddb290b58e90f0858ead5f224467887379c29510a379e66fb34b78283ebe519087539330519ee1026a150e588cf5bc75ca474f7136c11c2cd2eca50aedf7e8b71295b98666bac4384f6793260bdc5a91948b7c388714fc49c3d8621ec31f5829712e4994a53aeddb37)
(k 8 14 0x10509a0fecf52cf4278df21e0acd1ca1274d304c92560a1454fc159aeb03ea7d8610e9f66941415097287f70bf421c42c243948aa527d9e1b4612a454a1443a55861be7b21e871bc21d0a9f28d9a37ca707b18cfea55dbb43e8a512567b95c253d252d4a514adf0b54fb0ca28e2cd828c0c146f9f41f5ca37d6b2d0f61f525305ca494c15ac75f20714fb943fb84b730ca57e84fd2cdf0fa0ea711ed221fd0e51b3c1b4912a5bec30a9245be51b343d9264194abb768f724a34dc24b460a5a7d34df273ad424cda30cfa2e89f24ec32ed2a2dd4b0519e20c5d0b67b255eecd0df928f7106df528c1334bb4abf44893f0b6cf27c7f2ddee3354618582304b5254609f4cd4b8c31869724ca51553aa45be2443ea4c9f5dbb65257)))))))))))
(br 74
(br 113
(br 140
(br 102
(k 8 13 0x4951f0f1762be2a51a3447dfe294b37e9f6d50e73fdaa1ab717e82d57b1520e6a9fa3fe6a6924ac9b09c47f9de23e0e389f6152c3186658b347a94a192f7daf5fa911fa9ca461a481a34bd24b1b9a88514efd49652f113953a1e4f9453dc7ec9e46226fd15e0ea46d36f2ff15e5591ef71fe57956fb4b94b49c53bdd0f27e0e0f24fc3d1f41ca2875b18931a61e4f92f0f6979fd0f27d92f759c4425caf8c9599ee222130f18e3ec9ca5f2559a36f740cff47867236ef04fa732f8a94aff40cc75188490f7fabd962baa3494c7192c30e250d4624ac953851bfca2bdd3eb51223393e236ef22238bdca364ace0ee1)
(br 126
(br 82
(k 8 17 0xd527c51b1cb31ce23546bb2ac24aa323d7a1cca30e66a93e4395e53d9c355ce57d0c53acd76658d523ca691e7f61a0449caf7d84b9ecb35d8ab6587b8ee7b0ca4ba3d86911f628ac72ee52f111e7382f94ef346865a3d0612979b1c47b0d2e59ac4164fbc48af1ce7ba1ec324e918ff48d2f0925620e4e97a1efba68c312eaf0e7a68839d9763f0f249af45da1e41a1e820f27bbec3aa4e7f9e687976971ee87a0e52c1)
(br 94
(k 7 10 0x14e0d26f51a6ca28aaff2cc1fe5659a1e6088d5d87341b0c2062a48c37b06aa9c8f31f637b041be4e1e58244906da0b64597c893485db044ad82a0962411a68aaf15e5597e28c60abc8f379450ab5f89b21c339466f57c9df62c43c8deaf0b33dafd8691)
(k 8 13 0x12b49cff0ce424188ba7d799ca5dabc7785d578b1c9cf35996112e7bb0c586760fb1593a8aaf3aca430e4e24445bfd460de5d186971167500d924fa8d3ed5f1108d3e9361cf0930d661e44088125c59a0a463c9f4999fe25c871c64f0957b5412e91939fe21c5395e918288b1f445afca73ee222471118e7d3c51a282bb6a8ff17e4b996911413fd0748c1430b548d0fa348693fd2f1161aa4638bb25d82176c13cc73a5d1ba28cb0eabf1223ecda07a7d2aa489bd824ba4aaf938a717e4babc8f1821d57e7d898af20e8d20c609765991e87b9c97966bf2527ba1e8387591a5d862533f0bb94a76c13ccc1986972adfe3fc7fcec16cc6799564ed6741055282e793d342edce839ee63c8e12b1)))
(br 94
(k 8 13 0xa522a1cf2b57becf30fb8ac1cef0e747c0c28d22789054458608d7bc4439d8288bec7b9e70557d142ce4a7b95e488528c15052587bcc2bd2239c79a82a1abd8292bee2a78c9c1f62a7792d15f0f798bb22aa7839e31314a818f314b6120e3ed46918a88514f07889aa58846abca5bec39d465a93749cfb122e74a55e43c5582ff29a0f357c9df67783f9e727838a70af95becab1f655c3dee15efb166559257dbdcff14660c0c4794a4e4c360c3e6a14646e1657bbc23f275787f0b393a9cc783bcc05957b056a83867086af1f54eff40e2ae1)
(br 106
(k 7 11 0x11341483c0c93bbd4d3ec5392e87b0c206973047da2f2d88bfc8b9277da94235821e745588bb0fa810a746873d4561176ff38b24819e628ca4abd357fa46c1103738a725c93afcaf36ac69a1febb0bb28dfe32c47dfebb52a04799fe5d95eb123e2bde612e93a8c40abcb108d39962bb7fb065b09)
(br 130
(k 7 10 0x444f3222798f765abc79976ff22a536367bb0c4d986212f34e5fe2c2712055e27dc25fad47f9073fc975193b176810ca9163848a3d8670846a04ff38596a508dc45860e2f7266f384a268390316d83836acc858885997546f77094d16acb4e4c31f4a69771141dfec9)
(k 8 14 0x9728c7dacc9f9e23ec9a9c2f357b1c4ee4a84892a05093daec949fec321e30d277fa0e63a06cb18e8493303996c25de8192932425c9a25cbb4d1925da35fe505293cc1fd0f4b9293cd8e0ba75325cf4d7d85dd05293fd0f3845798e4bbccfac11611a6da788f1053aede61f54560d052d468af0fa799073cc973065b095887114e839821f50792831d34cb14d388f341dfe8bd8483ac5151fe77b065b096489f13e27aef64c1ca32124f52ef312e43dee325dec104b86b077f89399de65f8c911a2cd2ef325e2bd1a59bbd831570ad4ae8c1939ee30431de7277d85ac9c6584550f79abd8283a3483857a4ec17da9509a095d24efb2ee49c5da9e0e2ce1e63bcc7dbdcc309b1eeb393a8a899465fb05921669130432c2ed1ac179abc548c953c4c598af60b0e22e5))))))
(br 146
(br 112
(k 8 14 0x43c2eb24c73c4368f741c9f6190727a7d9759219cf914d4cbed7e1dec141c42be4a71def33dca33ead42a5864f58e1ec8788355552c37b91f43c9f9f2a95f85a87baebc593050b38494141c4c92e83c256a08ad561eaf5048a877a5d6655b24aa8c93bcaf27e125e44fc561eb5798c89e48795612e83d2d235ac25ee12f0f1668789fbcd5e53993097d895bdc5787b7bc441ac9357c3de2cd0af938c187a0e4bdee0a35aa1f0b0ef4fe0e2be1ef38aaf484a164e43ed83097b88f48d052ccbd29e0e4f8af0ce29563131554bc8c41c9754c158e3c47d3ed052cc4acfa479667d99c8590b9ba0c4ba7d7e31c33abcb10c79f92e918936089f982af25c9f2aeaa6b15554962174a5a093e7d2f420d524f9564555e282b14b8cb31d4a1629760a3c18297618a5504a0b04c35795512f5b3057e4fbee1efd)
(br 102
(k 8 13 0x48cbb14e77966c90f27796a7d95742d2364a04afa769186acec5ad352340aa2858f716d649ceef186536120629af311f2942d022c6ef21ef316a2f49b7990f49d3f58df681a06831517a1e5594085e94a81b08fb0b35ec3c525f6448fb59887ac729228fb50d4a81a0bf48b9ce4d4a98795d1673526a9f7ba065d8a92bc34bdc9f24e548791a5670f79907152c703daa58efb39d93110fd87a262d24521f652869a855cd5272c9a6221773f2bcb2c8d294453229d112ac9731cef12e4f867799f6b3648bb44c57c3c8797677c5d4af1)
(br 132
(k 8 15 0xe65357e9917e2d61f05394bb20a398a6ca5053eb247d932175236494a6a83d3eca3976e73de0a8120a14af339c648c9799ce63938d524eb32bcc74d8e78583cce6b57790518f4ba95fa3f499308bb047b0e0a3e5aa9d132b531c41c5364ef33e4fa8fa0a77b24e3610cb7b9ce638b32fd0f39daa2fdca3547cc9cc739c72c1d928ac442cca1a5cf97e8f91b4ca1557ce44d524ef39694d1de53b2c39aecf325d6a49cc313a9b13e7d31c2e9c493bbca564ac448dfa5754d216ac9f21cef916157ca47afdb483d07a4db541172a9abf49daa87514fa3aaa95be50f12e2ed7ed54565a3bc7b9de3ea0c9a93294c3c595a8399f507077accfab5294618fb6aa7592c1)
(br 97
(k 7 12 0x43c4b52ee521e43c4b47d52a52c1216bd4462afb2c67b8e78782cea30f11b87bdcfb38c1442d155f89729c2bdaabf9382054b15739ee1829715293b560e82be4b0a520af20af43c98f4b9cea5408fb11f0715e1d62a83966e717a2be5258c47d654b0f6097e43c8787337b9c31d1e8324e878e6bf0f74b4c60a4ea0a65297588bd13e87d860afd)
(br 137
(k 7 13 0x414a2cb460962fd111a2af4a51562958e738cb162fd3055e2ec4ba94e70bb7c9e21e4f125d057eabef26b15643d7621e9a9f2fd414e7183152f55e31c4bb04c92ba7ebc54a8f156454f95f89ebe5151f3055790515ef931d4b1f0e73ce823ce0a2ec87881829625fd05fa7292316acb236549fa588c993afdf240c7cafcef39d058888fa1ecb24e978f982a2a5aafc5f9fa77aec8294a64b1de27d)
(k 8 12 0xef16a2cc77b56228a89d78b24878ef649625ab0464b1c5562a4561e20ec988af46488fbec73be4c98a81fd76e72ac43c3cb317a60bedfa455e23e4fd256264fd5d9de20a7eaecc3412c41ce7f8a9077eb04829fa414fd63bc676a506b939274b8e71417d9ce5fc9c3e64e5d860d157e49de31b7e8a91e22edcefd47c7d8fd608f3788f139cbf7cd147d8bd7984ace65ab05f278c9e2a4ac798977bb951524e7daf6222f45e9df110a5a48b110ec1a0bf4505faf1878f70bd7398f1b444799415dc7e0aaf))))))
(br 158
(br 126
(br 95
(k 7 12 0x3e48d8fb889620e2990fab1244f993abc4c92758a228283d962971528787b0c2be222c52e444918abfc21d526a91a588af21cc3186b12451e18c4ba4711282f93544b8f124553053e9571312d388bb2642ec3d8257c468a41ea6a7158c24979278a9350f64acfa47aa62610658caca0a45058d93ee1)
(br 96
(k 7 10 0x30cbb14a43d1e1874d2958e43d1122a5064e6f57beca0a52888fb14aef3dd079190944c79a2688974d596843c446aca484922b125291a9a4a682a587a5c4183eac61e5d955132589761248c9922b2b0ba939328a9ab0f5783ea3684aed2b2124cc3d4ae708f639ce44c9b878833cc84c3cc33ed4a3ece1519233ec4b4fb1abcc919cebb22a84c3d5e8d)
(br 97
(k 7 11 0x7b264889fe9484fc1e46971ee384af84a2a88a5efb0e29192b12f11455fe1071b12270c8dee4a5231be0f051762ec834fe368a8cd20ca79febb88b9c58a825287129494a82b14445da68e72bc59eae9741c2c52e7393a8f318af2cca9222d54395515223d628314a6517f889628d4c89709748aa43da949907d549860b0f)
(k 8 13 0xef2349f3c43e8229f46d4e9620b648a5cb152abc8aa1219cd58789788a36294712aae139cd5444265c242515212a540d0447911919ce7d888a7e1e8d26a889352361ef157b343ee2a28c479a499529151cc8b264a59187d11e4ba1c8889b78a6487a9429d1a48d06e1548419cc79c4c1f4daaf12744d2ea520ee158b1c087639df1311146956af5488b0be7cabd62444ab22315266977f95522a2661f4121e9abc51b1949187b48cf19a8ff25d2388a359a2347d12e414a33ea04910ab25daa5198440a654a2c452d04589fe8da0ee7035a5d622c27b5296646e0f0f0c231d027fc1612bb))))
(br 130
(br 112
(k 6 11 0x45c638c7246f754854a46f728c9745593110b38f88f1eca548def1b037c8cbb8a961c7def071923c552cb)
(k 8 14 0x2cd93113c422a318491512357bc5322225b56a78d0cc2528bf166af12ea510e57a125985b52d45022c25db24585928db0cbf1928b8ff88a3652a0f51489fc2d60e2275f65a362ec5abfca085d9f5095a879aeccb52d850219663d85e26a8af0cf2341cd588a344b9665a8c93dc2cde6af39d0f5e8af638b512e8aabd07658c914a61245869b17630e36264a5659aa1871b0f76388725d870718610ec32bcbad54891318ecb788619ec6d07b11e46aecc97f8bf042a29ec976196622a918e3cd2b8f9ce3cd0f1e27cafc5496a79a5ce72a254b1d07898af07d5ab2453464c5622bf13550e2abd7f8ff1ee7f8ff4b8ff87b54899237b95187c1ca89297bc6c4889d7f84a59237d3d3b7b8b3564ff87c45862d48fa2acb46c79e0425d97510da2ac2523b7bacca364c461271))
(br 138
(k 8 14 0xff14a4d91a5abcc25aff5e89929537390b55e846d34ffa49f241e123fd0926acd139acaf4e3611279694d1754a20ef315230e92ff6492f7ca4487884c1dde2ecb5093a0577077f9f219257a947f9f26165834b02bb0519244bad502cd0a72be4e89af4a685d48b25e650cc92f4a51f4798aacd11a5e8af878af5a94a72985334119649c79c3d7af122625c2bc9baf8bf15ef339e4efb40c93cd69216af3073af4a593a86fb40e8213283bccc908d4b5de7d9923ede6a58487d2fc3cdde11a77d5dcea57cb0447ebe0bb43235fe7782361e83a2ef320e73896aa58e1cce757bec5b5522be865e839a366aff66c447c91f798bd27c7fbcd564bcbf25e83a1295bbc49e1225cc12f6824f94ef340d6a28327182c714622f431ae668f9674fe4eff649e2e1)
(k 8 13 0x11b1e665c3d352523ee4e4d47b8529872396c1d036abe412712276f34a45959294a06c2505621f6b14a459b25823e4ff3cc5ac6c2cc1c576ff8385d1765889759b25e6282f365c9dca39c41c24a96b2594b53265213241d1b6491b61a694d46c52859ab6f324d86828120e3fd924ec7f9e6b2b26c2710ef12eff4a60e55438bed4124e59b25e665b859b0920e3dd5e43c648f954982f76184ec5c30d92f941dfe41cef246245f689abc969eec319278b84ff5e8c946c54c3c30e562ecf78b92b7d8a1bfcf73ec54c3eb6971ce5785f193457ba1f23192548c712f64a5aa77ba123561e4f87fa128d50d7707087c1ca72bdf64251b26b0f7989110fc299442a5c4bbcc3851eab29e8f94e244732a51e21cc31ed2f3f93ec97bacd9b11))))
(br 126
(br 125
(k 7 10 0xc741c578f3a09419a97e41c60932c72f44c8e56097aaf15e708f6bf85c9caaa569792717a97a965a294bd2bcc32665fb866a2fc3c88f529c2c320e57b049f94c3c2e8af9b8c30ba60abdce58e0e8783fb9cf34a50f186bf4d4739e69a82351235a0abe4f15)
(k 8 14 0xa526661b9d0921297454ab25a2bc8aa9b3715e5fc4e660bb2fdfe70a2c5e88ad555e6fa09152948ab3463a0a246ab132aae15384bd9caa9cf2b41c8da0e70c15864ad4143d4d38452c1495afe12590e16397a25a4bc3ce7608839137f93e78a94176124fa5ca95d92b25d5622aab3c44891595b9d0928665a5c8a9824ba0a2653752c3d5e6b0a343c9f2ee529787cc6d151458db9cf7152425822bc4bb0c4bc254a8ac3e565044b58e7fa67052acf11323d92ebf20e4b98219663c152f529c24ad2f4cd479ac3e268f2162bd7e3c4218378dafcf739e564551b839330f27392e5fc9c26b2727e56c320a52c261eb3))
(br 138
(k 8 14 0x1615c482865bfc72bed4b4109fa18b8aa5fe14e55a44305f6a593b24b516a83c243249a28249d92912e9021c6123e4c926c84ad582788f322e619073ecb8bccba9118423c3d48b2c43a0e5791e3cc85bec625f6185fe84974fe0f4c74db04f152cb427d0752851c24798c72ec92a5408a5325e2389322827cabc4d879be55e61ad47fa1e4ec837d99215efb47c8779a95828d12715e31e8646936c17d927859e220e912869aa1e44c1568246bee4eaf295e613952a044e546910737d879879363cd1a3ed92c17faf450d2715ecb7f893c1df626499a122f45e8f72726c9fb8a04529929118e31c44a46af7d94306157c9e3e4fd05e6cd)
(k 8 15 0x48c8599b2d1e7451133fd829491f1664b96b271caff146294af6191f1f661c9cc9728a697f275ac2e5af91622c4fb0b193c1e8217e912a271146c11229a974a08a515f4560a35aa1243ce565050f7dcd59a1f2c132c65b34334bf1f2af408bf488cb588a32fc91abd176085fc7c8fbfd76d508d40846be4b15a917286599f7276abce5b090a5c0aba46d222a6722d61235465a0430cbf48ce5353c5454e830996618ff46cc352d05454687cb0ca321e22e3e6496af30c24b94a899fe54a7278b2c2448f50d8644dfe59c1cac90940854b0c1ed52bb424af48b565a3cc59945799f6af30c8d9cea53fc30e5a9c9ef075e91f1ef1b1524ae9a8d11b6198e65a75c305))))))
(br 119
(br 140
(br 106
(k 8 15 0x834ad0f14578af4c917e93b04444f12a56653a1c458f1699823ec64983113b425d7e29c3cc4a975e8b128d8225dbefd98828c977eb04cb09ca5c3aa8c7f7eaf4c993a6c1066245c3ad1d820c145dfad346d624f83f946bd53952ff12525ac183bac4b81ecc4769b49732d62262fd28e0f398b7dfa5f16644495a66fd6f8fa975e8a322c399e6939f420a623ec4582af1fa3b55e3cc612564fdcd3f0f2308b23ed3179a8d82a504ba8de21850f28221d313093efd0837d9352c72545d1b8793ef1598b8bf49196b2ce2e4d64a45bc55ecd)
(br 102
(k 8 14 0x5843e95efd29a3fdfa32c38b43310693ee7252e363ed96f15066a8d14e5d93129b150ca46bf4c222e8aacd222cc8da8cfd78a941c9122c27511e7eaecaf13e43d5e10f0b5a90933d767dd04c214e8d0d2b5388a5272679294b9f62dacd22ed0b329dfa1cd1223cb8bf483867598e751c6cfb16a7ebfce225c2c6677eacc47ce4769177ea8d222149688bc2e728da8c8b955b8bf5e2bd26a2ecb0a9ce2c91be4fd1b425462563991b6fa7c424e68da8d6a51cfb43ca991b4992e8f1f64e616df27c7d91e52a8d5e0c937e6e651f63de0e6f9cc6f838a1c9f839471b033bed96f11474192e3b5ee20d1b849537da3d66e1)
(br 126
(br 94
(k 8 15 0x1d4ab21e514c118259a04e70922e3492f53bfcb11024c4e22cd0a60848d4e7b3052e27278acca73fcce134750e2653c44bcfb96a05469b1677da121e4817685592e9ca1e811e408297408df2ccf24258257a09231be60d144e54f3128309468c14c4a73ec98c25ce1543f9023897c5db04408ce3ba5d620942d8ce2497c20682890e624976105e658a5cd2af0769e4f120853acc7da8c9707f28c8e8f1dab097653966585e667408832126b2128f4c4b18d328e9a57bed82a5262999532c2aaced2f76a52444f351d2f7da724c5271e688d143995e4d8975991eed37c6f28b093fcce1ccab1e243e5237d56fb1bd095f94127651eba96a738518b47941444cfb3893d05f626f6324f3959d162e91)
(br 88
(k 7 13 0x45ccb2cccf28a7fca4598ff2bca5658914b8ff39c948ee8315e973c5764c460c9c4bbfd1346d9e46cff45d4d12357a1f295f95c20cce3f8599f684a5c9f608fb65926122592cc0dd3e419f5761acc122a7d57a041e6a565909598c118489a0cf122e975d8973fd9e8f08b7f9230e2bb23d5e4b90a2ec93b2c6fafd22ab)
(k 8 14 0xcf07d7f936a31160c41ac6cfa8b91eaf1fe25d5e29ea322eb30433eabd0329097235fe4f88ba45662c6fb079469f48b57c44a98bb5799619eb30f61147543d0e43c8b2bd56bf0e73aaee222bcab7684c626bf15e3fcd23ec44f146aa4989e228de658c9f1562ad2240abd962245592e11746d0469b9c9733984988ae910ce5189b94127da66728c8325ece4bce759a04f15d88b11e1f76fc48e4a7a12247457da0491873cdd454248f116ff338831765943cfa12e912c6830fabb43e2f4124a147339891e2ed0f20d413ea2e2778f7dca582a5)))
(br 118
(k 8 14 0x2042bde709236872725189cc1cf359b3c708732ac8d57833a447dabc7f22d624dc79abc4ad57095ab2c384af40911949be55a12bf16220eb148825de6b157889bcca313183c6d4a2c23cc928114d8d956b1236b584aec3ede6222814dcab21e88abe4e21525545611071b37c5da37118991311f07032a3528af46c32a37072aa54e5a8dc46621466912f8db122d52d79839cbd2b11779a0f2db0a042e91b42ac61220edf3cc59a367f0ab7990f47abc838a779a5212c7947956970e623cf242cfb04a9740956a3097538815f88955a368570841c6c28cba8890a2225d4e52e3ca044a51b5190a730e63886725cb12bcba12ee19ca3c2c62e4465a9caad22bd)
(br 94
(br 146
(k 7 15 0xbb2c69fc4d272827d8a0bce4e6044095360a7f4146e271512f60823e5e85d85020b324b24a692f4b6c2812c6ca9ac244b89995d0f94843acc19cf35995e360bf939fcdf3ec33bdc6495379a16999ee9743ca2985609e6af3362ce2e25cfa4981f7da8d022aab507d4192ea314557becbf2aa37e8e9cacce614b41a8c6095edf214a721619e127ba1e9747857a2a59a4d56e1)
(br 138
(k 8 13 0x19c988a77f94d29b612c2914c54184cbc5a824a9dfe514b8d3612a0c6c3385d90698bfd6a43c85ce4bb4c6824894d29aa9cbd3184c1c7d8fb25e7da5a25f4d84d4d0225f0944d0f4782babc7725ca75594d29e365bc54ecf1b161a3945a6c9c1d5678483799c9753cbdfef3051e8b0b5796189a1e1236146c58d154184a0e26a97c244b9470b41dc2df0ce51cb5858f387941282a69bf0b28e978e194c1cfa2054d03ed368b277d92716228dc2b57f9471fe5865e98d9497a5b3512e93927a382ef0f2f79d3440859a2d0612c1)
(k 8 12 0x1131177fa8cfb10254cb528a20f4b1a89254e7765b085d17641e5e515e681a694713659b24b9af22d50bb0a049d9451269a6353bb081cbfde697d9583090734b8b520e4b953609f54612e3f9f47310b3ead62612f4f3ec799067da8c38ad53621e79bec1e52e1f5828d1876fc2c5557894aa74f4bc59a16518f6fb48c448da6248cfb6f93f44c1e6da48cb51b1464b62e53a363cd0b6fabcf78889fc443ed1788bdcff2231b4cc579be8d8ab79c3dc22c470b12851c237d634d2562ec42e9a73a294d3cdfe878778db061335)))
(k 8 14 0xf32cc69c1c40a5229a7d495461f458c95e6989e2bb1f643cfb0e6972acba384b192892cb12e579239e84d20e7990922dc28d08f849f625c79a35ff4d4a4ce3fc49df61e68fd848f8ff938e6134d2da93ca65a1fe166134d0971e546e11fe42d1b41a1f411f64d9e687ca4fac11e613ec129af3b3a1e8d86930531312f19a9451573d2c33119e799f442502425e655d356228c8b11b2060e42dbebf29a12f40c250bb391649cb3a7dfe878cac17090921264d946485daec440af409f6224bcf3586134d0e62ab653e953192a0975353c67a2cc9f0638da8a7325e8590b06f533ea069a55b864a0e211b61798f38389727d82c919e4ecfa17440a0ea7a28f7758ca19662102fb256418c133de64f9f4c99069da265d993317fc465ab5))))))
(br 146
(br 120
(k 7 11 0xbf222c97d9137ca2ab5098cd43ed04aec44aeb856b0f1922cd318795743cb37585d22c4394e9d1f419df22759287afe2652b541d49d5784c57ea98983e596af25f1311525d5ebb58963226087134ae8258e6a9da52bb52bf4a89662ed298d947898830a09ab3933c5df66484ca7c948a54793508949d05320a6a545ca0c8c596aabc4f94abb26a528afa1c3fc5daa164a7a7ad51d68194ace1ecd)
(br 132
(br 100
(k 7 10 0x1111d6ab0fa4b5568dd94384a1aacba2f2813e8e73e6374d4d421d9632d8275a743997623c9d2d46faac82252479642cce675d8475c1d0229655a5cb312e8f215c226ca2aec938ce11d0a4a48f4b91328f0b46ce6b360af43d88f5e96a11eb33892946cb50735d86723c33ca567614088f0e247acd1b7093acd)
(k 8 12 0x3cc55aec2b28f96b0529252176a5409532d221eaa5fa5af91431eca58256562fd0a51664c8673f54b61878994a41e90b4094abb739f625654c9387abdc2cd2165991129cbf95888c2c2e90329879e62630f444f326243e22591312c5a61d5ce54c309332987e44ca21f292522be1e61129b497e53d4bb0a0457a1627f538797f111e6156fb23f22e13c88f4ac55ac21d69b3128e58576c127a5845dc56a68590b87c465abd0d22ecb090f98c6d321f41cd84b297711071889112eec22cd34cd4095334d272ec25d3a29aaf8dd55622fc8120e5194d8db345d70842a24c10f343cae859ce812164b6c25147592f4b43dc243d82989657ab5))
(br 136
(k 8 13 0x1070dfaa9e72d20e6a8bd11f45969f46497a304bd2c49f20e91b24f32c64dd7a79c3e6225ab51069d354bd16a354c1a760ec91270f09d5a8312749b99d7af393a6c6a9279588fc9de67b9760c4d162a112ab25e4ef35e95313e3eec649a4679cc61eaf182176972a62cdab0f2ad7a2747baac40a5a55aed2b2a70f5a8692a47d156b52f42d6174564bac1eaaa2a63d5557e5493d6092764855c9c51883839e71532423d5e4fd570f3dd7ae1)
(br 126
(k 8 16 0x4557b41304b11ce97a523e4bd2c4a39629d838b12ac55af61f3113a236a92ad7e2cc975e899609765644791b0ad0563130a39771346c51e8273c3d7a7c99608939e628aaf454be4e224634a2a37c694baf5024f9412a729204f927c87a6a99608f94542c82dc6c8125c2b4158abc51d4124e815799e4a43c95e4b91b43cc3312621cc7b9f681958af07a7f87d057a276d32ac739136991b2ac824a61f311065592e815d91546cb193efb262d31f252e82972260cb3773aec2b32948e630f60893854d302a9758a9439ea243cacb9e622f5394095912b91a5c1055ee794844af49910651d0f5e976612c2528f30ca895855e3ec7ba5d665da0682cd)
(br 124
(k 7 10 0x4ad6116a1aaaf5fcc420421ccb315abaca6b8449daa0d3969ab311925a9315fc9d3646dc30724e9e8b34e9565489aa7464bcd6a162bb769c3132da4f4ed31a3055eb59383ea94b5898cf759231373691b3ead5c315)
(br 138
(k 8 12 0x3ac96d64ed071227615e8a5589da2b22cd1f0f66ca43eccd79a5e858b0a94b0a5ea996126e168daf6ca26e9fb9c65becd32acbf768fb33411f5541976bd0c15e90b66a0e89c3e53310ab799da2f4ab9893117b0f0024e55585d155e2bc40ad469a1e2cd0f2ee0e49d3f43cdf79af626182e743c8d92e87aa644da70717a4fa1e9ebecab5285da64bd21e4dd298590f79984585665787d43c37ad4b385879a2425de69cabdf68166d041e4815e93946d6a1d7370575eafc1657a2f537304e6505398d8cab5858811532a694bcd9aaf30485af476afc76aae1ee1)
(k 7 11 0x939952d2a693c4c25c5552eb3669392c2a35e92d5d92d1aa4e53b315f85dcc6370b066c6d7617b390619b9ab2d4b86fa4f3125b133857f072825daa214783d44558855ed04d5899291e63ed661ee652f479abcbb40d059a01a554795059aaf0fa7dafdc30f)))))))
(br 158
(br 138
(br 94
(k 8 14 0x1670f33feb3311f655e1eb0d05391fe84c44a08ae28c25bec8739cd3182af478d327288cb5fe286fb0f3bea1e57d0556291468388123ce108f839f63999e5623c7d91e33d02a341884a8a8122657a3d1b3845162284aac88a5aff798af1f4579cc1cecf0933576283534de1e8d212424ae669473ec4468af339981514669c2f33eca9a824ad1b39c99c6c25023ec40c2471558cd4c41848151932830ce28cfe5392ebb29a5c6724b62228dc2f37fad4b183395f356f857bad1b386224cca72665ef1)
(br 102
(k 6 9 0x15e9923639ec33513739c84a06c2f90a9bed4a3e423d1a9957840b9d774111ae114d0a340bce821e623e617fd05314ca7254c8dc1c518e29cbfc678ff39a65c2b5)
(k 8 13 0x15e89d0454d4557a344c87cbc498d04baa68ab21ccf46aa446a2220457acf41033cd52257bc64e48cf93c62643c5791aab9882aa628d1e33508e658bbb3d05feb11a63f562166830879755e8d21e17522ab28248a5d96133092c53124499a9aa995620f7d8d9be87d05375d879a346511eaccc4a9cb447a6e37cfba2be421e2641cb1c251e23e360a66f4111ae160a945d8812093117509131236bb7f8c184a36820ff2ecc4609326f88b5923693d35622bcdf14634e5e65bfc6fbecf326223583099a8579d745043cfcaac6d9608a696793e0ba34c7ca9cc4469027d5dbfc3047a46d4daa824e4c8da2d77098882ce0e6fafc41a2c798ca0faf38d8aac251140b05c2b5)))
(br 126
(br 93
(k 7 13 0x5043d8911f5025d0fa57a64518f358d5e8d22239d26175562acaf4687d4caa473a1e33c15cfa48dd68223c8108f55a36911027d2122666affaa95946c89a373145c41902479f51a3e4af78ac440909469f225c40a35298789ac6de2cd1029b8ff09dd04ce328be9bc6c339412492f398f632c5da629a4cc6c536369bc5dce1034322731559091e731015a6ca48ba52b34de1ea5)
(br 96
(k 7 9 0x26c39a4e45d2f093542ea221f5aa34c8329b094cacc878b38491324f55488972832927536b10ca4c8e7204e621c3ea04d54b84b18c9f1aa25ea6f30fa93c3d1aaf13e46d13699177d89f2be1e0f479a2e849248b10e479851a4dc8bbcc9f1f698c3d2ea5)
(k 8 14 0x11b44469c4c558a59192e272d33ee268bac44461222e832ad4a12ea514a38aac9f2c225d4a811114ebc48d579292443fa6c48bec6faaca52bc46d1757a34ff1238795ef158b2c8b9ee4c4a5425f64dc52c6d292821268330b5425e52818789abe487a4694b55e21c4652124a4a0c5d2e7da04992724d484be4e28d067898949f4fb87bc55ecd1264193e1068710f43c4433a828d3b5523c47d26257b5532849231745590f1119e37df222cab6aa75222bc4db54ab12e5794d15ed53ed543e9174899e4b95e46c4922e30b542b410ff578fa8d0f99393989bc562bf)))
(br 136
(k 8 15 0x2acec46cc179a0e1cd771328aeb20eb7860d54348e2c94b8eb5dc245f93f648f328d9e2647d41d76ff04f9a53a43ccb559768d87328c9fb2c51aedff3115e7f9d60aee17b91b1c44fdf67b8d5e21546fa44a0cc61e2c42a8bbc6e8259244384ab214b2c98487113b20eeb25c6b55055c28c36d041608c34511b79a8a3ce263dcc97590725cbce15fe41cb27d1855e752624598c2608d5452cc24209fe2ec1c91ac92c8f33fc9d389450beff504c33108f2b84b9823795ea615635979173da465abd15e87a369ca6e2bcbb548bb25c84a6341082aa9944270a4b8ab25e6297cb57a3cc8dc4d311be8db84879761ccbbaac256aed13f28cdf968c917e29d16fb3e6260bf1b28dfe7b848a72f93dc4adf2f105ebc6770f579231ff2d0f755b24598976f9828bc3dd6d5)
(br 132
(k 8 13 0x3fc468c14becb610c9408abb0d044ecdf4a507a086120e649e6814a4518f34ec6a91b086497664f23451618bd94b3961a9d046488329609412d4c908244d6647a529921414a44a9869acd4128caf8da52c19aaf4799550ba9109223502a55d9691640a8490c2852cd04b0b5248cb57a252bd5f91f10642aacbb15e16555399072cd7670c6d6aed15e5845eb9c4c8895785988f46c3cfbc6d04c2504295411775515e8db09242edce994087cc3cb0bcc7fa3687aece213f579c499708991c23cd0f8d9c46594627e0e5852e7092d0e287c6d66815a8bd0b34bb848391e2834d2daa8a828559a048391e2268f10a39c6d667137d92cd)
(k 7 13 0x4b51322655d274bc1cb08f3489aa214f3356830f029d4f5ec6dfe46c29d418db3417e4e3ecb3c6c1fd664b95e75d5e1ed594bc429464c9daa25aed669c2262cd41c18264c9d66559315f93907f98afc59b25e2d58985fc1c37d4a4b475a26ab648915f99632c4ca34bf3c47d274ed57b544c92714158dab312c27bca49d07dcc5aa9ccb4262676aa52f1599374a44cc14d051a4bb544c51af357b361ef9)))))
(br 126
(br 135
(k 8 14 0x1292ea78be5350413e9f67891b4ca52af2527c8df5284ba948d3c4ab57b2c1c55e1e6af548651ecf12ac9952a22bb111559131f3234a48d54afc2129f8896d23d322ed1a2bc970c29f2ed4ac111a5289732c933ccb34789b21257b2c47906bb252bf2b89b17eaf558cb4eac423c789ec5595e799a6ee4ccaf2cdce11eaf2749b589351364acbf2beeb29166f117e41e5299c6c7991eaba0af45f93e4b94110ebf8989732d4a5b49a98430af59a2a4c10e2609627d16279a655ed5)
(br 137
(k 7 13 0x2bad513a109a98f6bd5065a9719a2757a6795357beca089b2cd7af1047a5c7dabd7aab272244ab25d7a6085ea453959b4c608238e741558b1166a52aca7698f978aeca08739389aaf4f92c43a9aa2cd7a9f963554893f4453548d419583564f2317a6acbc5795396c44f99c8891ccab5d93522d550d558b4cab1cc69867399e276abc39aee8ebf)
(br 141
(k 7 13 0x2c4c1266538b355a0ea78b32c4bd2aeaa911e23c55e589a629469c24af60a7c998bd4dda655bcc669a619a4cabdce1d55665cac19894d7c8e419419b8a50e67f049448e64f9da4ca3454d5e3b94e65738af2c441907598679ba9477112a7698a542495a64a755aec53a8253ca9d04a713e5dccdfe39c45a4422d624caed5e3e4c10faa0ac48d2f612bf)
(k 8 14 0x1271ee6f99426ea56097e731da48a745f97a699be7b99ad52966169a9aa823fc9daa8a6d4cf95065b0924649d661839babc76a12a0c9c4bcacff658589476f4a4f725e57bec94bcc738bba8d2f2b60873212df0915592b7dabc7f2b653c51dbeaa9c8ab5dd2729cff95a5d7a1fe94b9c9391295a5aab5d9533fc9c9763545d893add56a6c1c9c1ce4e5d8931cd5e6fcac3d9552729b9385f6732757c8d7f111be768b1c9caf3fcaca53333b57e157274ac88a56949fe9929c8b1597f8cd30653337384dcbc2fcac2ed4a58bfda65153726e4792755d1ca98734e66f1113ea9a6f297d837d57272fb332521cc6793e9b7d9337f8d37991e2eca955e5c265064f9227697abf1fe5f9535897b07a08752ec44a56a526617f632be4e4d47595af5e315))))
(br 138
(br 94
(k 8 16 0x1c499182065a6f325a5a8f2bb21c912fc6f86137caf5f92e739f62bcb51ce973ed825712d3a8a32d4d3978426c2531dd2b8d89bad4d39c8aaad4fb2bcbb8897e2d488bedbe4e4a9963a2bec4255ed3799cca38ff738cd12e739d4ee37d0b1d466a22fb39e5642c51d46e7146d337e0e8f1f61dc48c24fb518fb4adbe15c57a252b1129729cbe85f38a82770e69b79aac8d8771bf2f2fc2fa66167d92995936f10fb889e69c98223e0e2cde30f)
(k 8 15 0x176226084fdbef13fd0736d741d627f717fa1e5d88cb41ce0e384cb7f8a39c869a7c8332d2b1febb15f0f13670c1d3225e8da6a7305326d354fbfd8208327ce68db04339fecb1537faee228d1075983fc97b097436a659621f5d2c29691a5d2c23fe5a995d8ff083b6c1c94cac438ff41da67d937879c28d12b85847d850fa0cb582a5083aed32264bf196ab5891141c659a670c6c24aad6aed15e7d96a46c87cd4614689ba36b570a525288db9c7d90f4dce6af216839070e3098dad532cd))
(br 118
(k 7 11 0x49d1346c2c4b58d9aa5f92713e53576cd8386996b1b35626f917e5a96257555176cd12e4ee0e8bcb410636b5b092d32cbf25abd2c441ad69a11abb11b5eb4cab1069595627d76b52fd330911a244d5558a0aaaab12daaa5d7a0e2588f24fa748b24eaf5f81dd62ab5d85ea6c6f89b5ea0c5fa7ccb17e4dcac20aed6b11)
(br 106
(k 7 11 0x554b5c3c8ba274512b2bdfe2f46fab36185885c4d1b5fcb453487cb55e504a796d3c61e8d25c898833c61e8392eb366883b344dcb5131bea693589aad92087bc66a9d24e87d3485a1f2d5fbe42f4c98d8df878f72f64e1ce5f9f445cc28d0bf48a72bd0b1b69273fcf73ad3a46b268a274558df4db247f89b7db047d8df578df53afc8595653af65b11)
(br 102
(k 7 12 0x4ac9928246d7b2d0c98d8cb46c51d969c9beaf19627e369ca56b52ee1629f4d099308b53bc6c9d282599f637c1dc938da656a5dcd61e37c37d662656b2d83be4326c22bd3a324555e729132468935a9ce64c6e6b09)
(k 8 14 0x12ec922f071fe49d924cb04690a6bfe569c9be2660e6596517418cba65d345da722571b41c9a9920be42ad9617467a643fd9660a34ce10e559746f932552a465a35063fc46b04cf4f92b4241685f51bfd763ad2b44c4cc25070e64b976ff64c44184f32e8b387787c6cdf23d324ac69d7d4b2cf1b5045d93b0f60895d2d272de85b25173cc5b613414dc85bec20ec62530b599e70f8892b42de22649ca8c46c4c8ee5fb7ecaa0c2cfb0d24ed222acc22ac5d9ff070ea9da82f32e8b341d3245cb8a9a8f1ce64bfc9d60a1f090aba29174793a9b8fba98ab23c7fa0e4b87960a347b274608977d88f84d4ede37c37c51cfd2f7716a39d9d1b43d3785c465abd)))))))))
(br 101
(br 140
(br 102
(k 8 13 0x839fe879391a58f1122a22e55a34752ce22fd28221f411864c54b297e8ab16a57c3c368fb5a93508a9ace50f5995e69043ace727588bdc2256a3fd4e2ac87ad4611562ad2e2bc43bdd66698888b3a87e9b44faccaf6abc425d4e0de6720c8db7d6a26e8dc1c4b956df23e3c4fe6f887478df55bdd6645c33bed8e0eb390eaf12369f57bb4788a1c54a57f93711e76b7d1759863a34f128652853a362aff43c25d179cbed5ee1)
(br 118
(k 8 11 0x8d1a46fa0e7ba6c43a1644cfb3dd317284b9e33b22de6af0af25dca1fc9741b0c2bd028dc245597e598673dc78c9d361fc8f6193e37c84b1c7f22c11b5563c1dc242cfb08d355e64f9b55e31c8989f93bc42198e831667b8e663aad22b11ee5193f4b9564ec0bd1ab1638f7678e124e638a9ce4cafb16227c7723d020499cbecbec2cc28d1023ecf7729e66a8ea48aac898f393a2e9ba166a91e504917ba5d5ea5)
(br 126
(k 8 14 0x25c25d8643bdc8498672a8c6187bb0cea4f8971ee6f40abc4d9861bcfb089a0cc51557a346188bb0cff6aa0a3dcaf888bf053cc58eff0e225d1a6aabc3da2e25dee6fb0cd2166c30d225d863ac4522a91e64c4df33d092fc31d5678883459be5f9a5fe22d310cf41bdcbf1fedf2ad3611ebf106f7619153ec104daab2fcf11f61555678b3d5e0ff2bcb6f119e19d1e8ba0caa91ebf0ce1ccb36f9514ed4e107312cdeeab48ac45055e67882922af31e2e83a1e30ccf2bc2bdf6c79488f15f45182579623eea693987291ca30c14619226088d58956ff7b894b1caf27c98b543ed9e878c74f9fec12629d88f41ac5e6a5)
(br 114
(k 8 13 0x15e70b0425d0230a94308c97da06d5244899131f6c3425920afc0b060a153316a823d56612ea9120d0508ec1528af192a733cc72fdc25d0c71a49152852c158244cab46ce1649b415efb608c12d461a62f78885ac9c49d3161bdd923cdaa3249890f5c652fb3dd0742d4b2d1f66085fad53643ca717e6abec9ba36f761830d05111f698a22a90aa8291f4c68247b055e15ec331c31daa29eaf22d3ba098420741309864588123df6c15284455ec109f23d830315e27d4a55bedc28d)
(k 8 13 0x32446a9c831d50f21e4792e5590f49dfe2ac45bfd0911a58bed5e2bd33424a69624790efb4958ef31621e73d53622848c9034d051a5150958bcc1f650ec28d9abc5298a843cc388bdc7f915588ff49e22f396ad42d5fe60a122d46096aff1524694ec32cca2abc598ff5a8c960c243249ebec61234c360902a57b8b518e5a91660bfc7b9830911f27c7dbfd82a5182198ea2825d408309b4d249d3e528f7276a0c9ca1a4e7d98ec11c51aaf7993315e6495d93d1492aac4291a286a69b48ba7645a3582ff70c145789b588ab20ec72a463a94b309752abde6d5)))))
(br 146
(br 112
(k 8 16 0xababe2e6faaafd0c37ec1cf331c67884b1de6ab03daa41088a2e90758a734116247957557e96326e83d055576afc0755566832a82ab6396225c60b0c4b8c332aa427cf2a50d2ab2169aac430d525548f0e641ccf0aa0d6233c579e463a5d4a2a4579ac8f29557417ec3c2bd277686528214a6732ce46fa0c1e60e93a7cf32162ae6a504c32c6530f7e83297e57bf45187557b05cafb1662ade6c92ae19251e72dfa99331799ccf66e37d1b41c83ce5f241c3e4af3a93754d1c579371f6ab54ce42be2e8397f2b20e12ec185a7c49d823058e5f98655c3dfa2ac971e48376c14b68cd0af88c9de67d84527ea90f3638bf76ac4c989833abc3e8cf17f417eaa44fc3e164da1de46b13261ef1)
(br 120
(k 7 13 0xbf206a70fd6392b6f92e4ac94c3cf93257e599f427ea78f98e6f89731e1e19d0f226356233f192439aa97192cf22315938f9324ed356629b2220eadf8d87f4ec3b64e25e7f1116a2c64f157983ac143ed0593bcd294bcd52c4f98995b13eb319ef34548a9054bc4c349ab3187abc8191f769aa47c59bde221a457b549b3f61ecd)
(br 126
(k 7 11 0x2ac2a61ea5087a9556c72fc548a0aad4a30c2bcab4ebb461be4479562be1e67a9483310b4bcec20f27d995da21257ca401097848cf2561f6829757a0f054e823cea9721e49d46b321ec71e618d562ac2196c734b9397d8aaaf52a044148120aaf7b8af29ef77c93e0c3879f6f75297ec10ea4f9314b4186f787d050626c7c91eaf5582b2756f9da8bcb57eb1)
(br 118
(k 6 9 0x2047bc2c8892b5394a42dbec311242cca8889b4b89b13b2782abc889023189f3dc7ba0aaf4daac98872a9ca0abc2be0a814eafc4187f1cd0330d135f89b5594ab1)
(k 8 13 0x24f1519b112c4c924e8990b60a8f051f696857ca42be169ab54b53061e2ac42502b5216559524c44bc24cd5a8c730c85abdab0f8880dac152c9c9cabc5295588b0ca18c342e1e306566ac260af707f2a6622bc2ea9562354938d520cc43264e7b98eb1848ab29aaf16d5783ea6c35ad6c281828af1922ac9757a7425e4e26cb184a1e1b42b9629d1f46957a6eb51024c9564d8215a952cd88bcc578c2989231aa93becf31f72942e1249d131275a952af0c9938bf1569d4d8b5152bf61c0c5a86525cab3550f5785350294ad4d561bde22e512b3cc5893657212815a881829aa1cd0b2a4df648bf22a3260637e162d60e205eec312b5aa0a8aabc3950b5f9ee829be83c269a354c93948ad043ea869ab04b19e87bb0c2d60e354b17b9be9b22a588b52fe62a90dfac8e5578c184839236b598c2e5af9)))))
(br 152
(br 126
(k 8 13 0x4a42adbf2326e638af2fcd531e4e3de530b27e7b8af19e919bc45031be3ce4e2fe7e9ba5278c543de5214aaf2cca08a53ca5a789069e21655c9d12504c114114a5ab12524a66679abcee2ac55c9caf30d7f0f1aa37c67bb461c8d2e26ecf27ec70a548b7df62349dabcf9788b11e6c71277da1276941a3abd563c4f91aa46d04c1384579374b8e1639aaa50f37d89784a66ab0f9558e11f23546ac61e3c4ed15e7533c4d47522dc251d377c9e2a930422dc237d27958aab84ea06fdce6ae13e61e48ac57f1315f162a727ccf13e6f98e60a5e4627c4f9626ac8d151eea393f297d8c12cc20c7952ca4d51291ee753852ec30f731c94a7cd54191546d1ab18783d91b4a5861f47f98e45b851aa91862ce45a1f41708e11d5be7d891b849d76ac47921d7f07)
(br 118
(k 7 13 0x57c4442e5a35485ace0e9720e7b86f27c8f599155899e638b9c5466a2b1157bec5784dbdc8ac0c93c263e26d137c8af29494c9ce17daac5789f226ab082af4e91f1094e98f2b0c783a0d0327d62bf2261849957a06f109d838f9424a73dc9712e7b9be5f99e5637c66a1c7b9bec33c415e0e1fdee9b4195e4a45fc4cfb41c2ec25cab5)
(br 138
(k 6 11 0x46c3cb697e55b9443d564fc2bebaa0c3e2625d0f83bcc669351375ae14ee2c49394af34445a8c779cd67a94864aa47fc2d298397efb11a49c872bd32f1)
(k 8 14 0x4925e12f711f55907256df1530f7f8790f3078dbe496879bed3243caf2ac4690f83bdc2a67229f35878531dd8e234c38394e48bee2248c25d6623d4a4f48d92d46c7d5f0f0df208af43ce6fb21e47d2b8da52b51be2be2627b57132b0cde1e3cd2d555eeab7c88d8ab899358793ef90f357a1e9978b349a866aae4e4d8ab8791f14d93b2485c3c972bc41c8f9fc83a9d86324fb5891f5595f117b88da9c54c1c53a0ef715225d6655c3c5593525a55a1e8d8fabc57992bf7c92d25a29ef95793653c7c6484cb1cab968a0be55f1378b543ed4a20f4d244949c497649070fe5454e55bedaa2bc9d2acc72aa13ab583c0c2a63e26d6af7888549f4d516a2be5d17e8d8f9f74d0a98f8fb879ee839573d1aa2d60e8dcb5f2e5))))
(br 158
(br 125
(br 112
(k 6 10 0x7991f246227cb348185064eaf41cbf84b942bd07226cf9192927694c264e235374a5418bbf4579392adbe2bc2ad924fccd0351e3e7f853c7c9f424bf109505caaf4e4b1bfe4f05)
(br 126
(k 7 12 0x26f2d1371becd88a0e61c8c6f94152c5437a765f8bbd15354ed5f171be162df48815d5e58b1de648dcb13424639624e5be14ea0a045054a912c4f1579392457e1e70911aa54fc9c1e2b12bcd5798b13c66a4b509888d550448a82a50af78ac6530f)
(k 8 13 0x13b43c76a132f1aa7ca5a20c81b960b1f19a96a0a83c8c2089dbfe222be46162c74bcdf89896a531322666a2e4b5ff1120a72c249989966c54e34306f9e6b517ed50ab3392d798992be1ecd88933272819ef5f13f5182941273234ccf18aa3466a1e605413c62a828f1267051e31522a2cc38abe1eb1b36224a613350e24b5aa94a262948b8e58f9c60a282918a96224515788691927d12ec3112912bc11469264e2cd88aa45a88fb55e2334c74a4b18494d1925a4b1a6a6b491be19a615596341132f18a9072944b8ce37d925553e83d44578afa8a82529fe812126f93e0ce8d30c9f57b060b27)))
(br 143
(k 8 14 0xbf2c214b4166bdc9f859c3c83a66f366c4444d563fc2aeff57aacb0c3de7151ee9f85ac0c93c1e521fcbf276ab84bb46a84ee82a7abc479aa4fa0e1e43d15384799ee3de1ecd5590343cd55f8c111e84b9496b5592f919a3851326b0f948913542cdee2ce1e63b34e1889fe9691b49c9dc3e2af109b83a2a19d4a1aaa97c8a6ad4b324ebf1667f31c6794a224cf2ce4e7cabd0229729192579f24a4e55a8b33b4cbbe613612123e557878c91aa6f7293e7fd44e215252d51a6a0ef78885397f1325628d922d4c98abfc9f354b33e445527798f92cd238793eaf789270de20c57b0c7bcb98ef713e15c8d57bcc6188dac8df52a12f9608ff1be6393a60a0c4ea7c7fb2481b95c305)
(br 137
(br 89
(k 6 10 0xfe57bcc3b556fd37c385fa25de7051e62c5bef1324f915e33c9aa5df24155120b27788f10ba40a5dfb0f)
(br 71
(k 6 10 0xc917ee514757962f31565fbb42454a30e0a25d562bcb1878b133d7e60bf4468ab648df5895ef11624bd7e64839cad292ef3351e1ef9)
(br 161
(k 6 9 0x1e62c4fec722e91897117237993978abc58992798f357b3c788673ccaf559f2ff123489927fb7c489fe415157892f7c860c14f9729dabf)
(br 170
(k 8 15 0x549f2f118ee107d2496ac11da235fa7cac4788ff3f4d625dda911522c5be7f99e3fc639ad5633cff5a86921e7c9da7899ce511a7c9da810f135a455e304a9244b1444c911a4c8d2408e1729da475f8446f865204fe41511468b123497305fa2acb170867122f1395523c418ea9708a5608a558a2265222529826d1f2424a5829c2888c1335fa8106f2bde6334e13c4b12d4ed338f1649a48e4445796c8aa3440c142a55e6094a971cac925a8aa0a64881729dabf2d4fb610e18292944460c15e6544b1116e1163117e9072c4f333dda43c96cfcfd1931578881afc619630f4cc7f94f55d4787922af7c9c4559155a9352a434bf55e89)
(k 7 14 0xe17ece43fd565abcc579565ab94c91925a95ef115ef915678a0a849f23c4f957c3c638b187959424f93c425d0557952788a95f96371338af2a52d2d5ca204b13e5220b5789f305355924a422d63631164b9297cc3c4b98e1233ba3478c9d5ef30a915f054b89d5f9035ab9425de27cb27167d)))))
(k 7 13 0x24b04a910646ac43fd6a14b27609fa20d523f4ed58854c8cbf70d846f8c96199a3b44bad6127113e2356224d52488c36492e30d095a8b131cc321c9719ab5b39ac6f96243c5054ac12a4e14b887bf51127d1a20c87b0e0a4447bc159215122c9170bf453b9484bb440e46f95f92944461c148d3fcb14556a7d21230d524a4f9334d5294b17e866ca5154164e3f44ea4e8dc15c2b3))))
(br 125
(k 8 12 0x1073854129443e6a30d0f3fe5a4d5daf922619a76c4e5a87bc41868224458d05aa3fd9a37c63a6af342e5b0911f9d87bca5868b872d44df899fe47e1240d2313b3970c14858275c30b4ec57c5e7224f0f17e83c2c4e9831796a0a27452a449bb84f19a8e130c608755793e5fc2c548af708c14090b27d4b0f41470a1f0794bf47991215e65679473f4cd6f9294b61e5b50b7f8cd8b8992445a91ac13c4c907d3bac70a2c491304fd5f92d18e948c17fc9cc33360f15)
(br 131
(k 6 10 0xcd2fc7bacc16ab8b365a26ddaf916623eb125dda729453b56b0921e43e526692776a17151f23e56a5290f1ee9c9c5861db3970c1461a4e252a5879412457e2fc70aa6aa2743e6530f1030538566fd)
(k 8 15 0x19a2d60d6830f8abcc5988d8abc48a91a3c4e55a825e6b0f66be4a09e2514e1ae840ad4a52a4c9394e13e8d53953a324ff14f87bce5a8bc148a93349e5649de62fdca12f096fbb415eed52a8251c59cdc9bb7cc78292715f2d455e230c469f261a94a091599986af20a9d92e61ace1e29d1722b413b499be5564144fdc2a93b4f95fbf47f8ed858cf818ed13976830e1e713fc9166cd42374f878bf7fcb5f2334d5394afa4e4ac66aae82ed848a53fce50fa236b52aeda156712459a969fef92baf110981bb62a1ca7d15ea515eed4243e8c97c8574b33eca46fcb515b09c4798b32d6123e48d3cd5e7f876abd4a812365590f3252d8998916b613555ef12daa69ca7c93576b860b1f)))))))
(br 95
(br 140
(br 126
(br 88
(k 7 12 0xf6b313333982731e26faac399be37d562c72978883bb493a06e743e629b2aa3e9f6a1a46236287232fb9c97a28959f62452b91b9e62af117a29454795f45ca2c8daa6393f24eb32e26acbc6ac5d47789311e220cc67d2bd0f76c4c246751ce2462e8f6f90f769078d90794b0c6aa1e8d8bb43c73d14c64ac915e90f37ce75594103b5d906d58bc2493a0e6091b40e521143388acf455e2ff)
(k 8 13 0x24e7faec2ca8e0eb615da1248abc3e9364ad41126fb45c915793ee52267f8ab0f661916899fe5d4887b10f1310eaf3fc72b0c9f9e21ce87252c32f95b29cf6226e5679a6221a410cb3338ff0cea9a450e41d87291ce958f11cc33aacb3489313d9ff113a8750fa28f1334a1c39b0cab768df1313d8c43b4ce479851aa918622d0639e564ba1e06f57b7c1888289888b3354ff11651d2e19d4e697891114e3c5676d0ce579a4878ff558f2256e7444fb43d5f313885337c1edbe1ede2b31be0e635136fb2f8fb218df59aad22bd))
(br 118
(k 8 14 0x51c408e15898f0b4142a62670bec9489739de29398e12e4fb85278787db0d1320aeb1293c56ae12ece54290f166af2165dc4c87bad1f112b68a9d63ad66a39173ad133860a0ceb11152bdc2759522c4bb89bc498b1e162ad0f176b184b7c43d622276d385661167198870a270f2ec30d6aeb0f69680e4e26921ee15a9ce5219c7f0ce5dac41cd2e619110f7534de1e47cb3759065d9beb540833a5c3ac31a2e7210b5325ee14de1e11ceb5dac4589d62ed0ea927d1e0e658e1e9390648d3b84ac58f07057cc616838632be1e0e6831ce9f0f64b93b83c3d1725a22e3b39aee12d5)
(br 106
(k 6 11 0x55836ac4fa1c489a12c182b9c739822cd130f6c17296243c1b4fac90c764941818b307358b25bf4d16218e56bd8493161bec425625393157bfc579662bd2e879fe10a9e937132bc69bfd62f1)
(br 114
(k 6 9 0x4a4e108582c6c4787b0e7379299f9027d82c44a08b6ad443c45d614f033ad92494b6a7ab527a1eea6fb70c1c888af15e2d566eb8296d8188285b40abc93b24388815787359b85f6c1)
(k 8 12 0x1fe1f4849fe94ac62a51440a8a50cc37fcb622eb2a642d6684887a045361f297d88d93b3985d40c1c2769f4e60e19ca9c3d829ebfe2ae11c21f488cf64af11628482371570a144ba3dfe41c54e0e43e6ae12fa4889db853122b414468a22c48aad8edf7d8b2c5495cd50f1668ac6c2bdf67f89fb84af9ac45e2bd1398995e55a122f47b28b4142d222861656ac14445ac6c245be4fcdf5a89307b2e87346d15536091efb70855a4441a142469a46c46d54bb88aa44253e50c37cac9157b05ce13d24eb5429531b053c6dfe4adce50c7d073a88b58da667b93c449c9764690b0f7256488ad8caece440aed6b072364e5024e4bb061ce4ba91548910aeab64b7c1844ae86b54f8a6cacff578c910e5d24e9f59b05d705)))))
(br 125
(br 152
(br 126
(k 8 13 0x9c9aa136899d622a0d5c89aae10edf488c79593e72cfc578e6618b329f231cd034893e72b9cab8af40c55b7c8b1ab39888aace4769c2e589a172f246425be3b62a1ca25ceb2f31e274713a122d531d625ea56948d52aa78cbc55bb43acd4e11bf41898e7253474ac9f8a8578eaf109158b5491b1d2927e17272464bd15478b7ac4bd4e90b63863a4f236a8e113f0349e53070b16a96b2df2f444c751d0b6f97d7092b15e81cbca4cd5e25ad4728ee131cd313658c1e530f)
(k 8 13 0x3e50f07b265f32d2baf1063495be2bc57b862278af494a224945d53b9a95385b7d7b1522a4ea9a324b11927c9c48f27aa6b860e0ff468bab160b946189f4c89d8996f24a94a6ce131e0e4cd0331caf88bb442d36898a72644fa1e41d229d7c82729d4db7c6392e6fcb50f8882ad22711fc6492245a6cd342de2324e50732ad9243a748d26a43caaa82e54e8ca1c40fcdab12acb36488746d744c87d5886d1324e856821273f9b439a46df14b49cda716489946d3439af47c8f995a1e116e748cb612d5))
(br 146
(k 8 13 0x8522b451564fb1c7c9623e63ed521e8abc50b22a609453c4ea1f31572a22394f187abca89e2414f11aa49de2679c8f115258847aa4b178bb4d58784ebc4a8c14bd4559223cc13e4c9355cb1313e72896bb505a88bd1d494b95620430f88b0c579116f8c71aaf94f83d878812c5ca44473b04b122260a74bd64c2433992729392a223e726727c9cb24e52b25ec97a168f7e84bac4a976c3ea61097297464a22bd0af3a8ce85a124fbf68a16b091397ec1d170658bb94525fa589825356b0f326521750f13e11f0f54bb43a93344cce25c1ec827558bf5e2e1)
(br 158
(k 8 14 0xed226f10a098f2782905948d3163278a80e73b58b9529848d311f93c14ed70c1c1e248c557a2a631ce2c90de4392324f331cd563da460adf25a57863b962a84840b8449e9a3860e6facc4789b47d024c926af82b0447ced94883848ca6269d252c17c8f945c692a23fa04610718988909d53be64e9104da2b060ad52466a913a08e56092305f82a2ee54890f15e395aa63c9caca6a48c4c97a6aa0c256226b0f455e20a955c8d09153171418ba132970bf44b8c740c9689b5ea0a70897b85fa91aa882c4cff1be9111333bf49f20a7eb86723c4ff4ccdf4247ea666fb86561c33309984e26df4251564896d45352dac319e7cbfcfd4261f11)
(k 8 13 0xab3b4609ca0e12d61f07769e32914539460a16d5939fe2a3297690b44de32d1455a92b4d57a2649d1456f94560cace513b589565ea16916ac242ad224fe0e274a6ce4c96fc149ca9a276af24e85a457a6489b192ff4a50983887a045b56246b94a1ca5831512b8a9638b8e52458625b29123410b31ec735ebc4c1264d59394721f2d1db354e50539626123278491345c59a172925289a164a61ea930509415c2fd))))
(br 137
(br 152
(br 126
(k 8 14 0x5a4539868d2b255562d525a99891a6e5f26e75b78b1aac445d893444874e8c9cad0f27483aaa9592d48ee275589414dc5d95ed509b6a98eb14c8b3444578af2ccad0f20c5785d0a6823ca457adf1321647597857d645393257cbc4e532ff6abc434d23163094e473469a53ca4a1394cdad2578808e729927e6ab0ca9a8f2513309aa81ba347b11a5d156789aa9d1765b61e99a0be44e839ac5062f44eac4ab9584698caaa75ca21c55ac576ed26e0ea6facca75e89bcd4ae891d770a72a34304e22c85f304971cc7b550b23095d5553587d056228f0f1e2998f131c9aa8f0f4cec6670c795a729b92f4d61f3f46c55a6e47b9552e1)
(k 8 13 0x574bd08f5eb9c4b62226496c457a40ce10e683af62aeb354116ff60a0e3ae1241c47c0c3068aff2727594381d745149ddbc83d0dff2d8888d6ab94708998a869192995e89b34c6382fabe5b0b6abc43fc84a353d274b57288d1454251a990a0cf5e2648e29d6abe4859762f4b109747a6f3f1630326e94aed278385d93b61494f16f93f37c4ea165a9c32b2765aaec83a4e9ba5ae5888832f45991141ad4789070fb3758aed322c4e5163271caaf3c43988b12db2a1c7d4caedaaed))
(br 146
(br 120
(k 8 14 0x13223c99aabb458bf44fc433d0a91333d8283daa5da7e962152df176fd3244eb547c8c943a3c836d02eac5fa6ad145a90f13705354c99e895db65a7c86f99c2ccce853e44b1d48f34d3a1328791c8f10fb0c7cb109987acdda1d4389f2a92c5fa6913d0da998295704b4788582aa5da4ad0f23c10686aa9f259ac5fa64b847092f5896a08a58532a91f2b12d5062c220d0ea91c2b1354ea2bc9387f4caa4b51da4fdc2b1256d587869a64fd166b1444815d8710b1cb5521c50a4ec15927d)
(k 8 15 0x107083d553b1110750dca6088326660cad1b31cdf82b9c2f60e25281264b0b24c1849072aabd0e781a0ee5888692f496a52888754a4ab23d0caaa525868e7d19222269428bd6f91b4c9828592b73acc9f90b6093a385528f82bac5a9026a8b3649620af609930512764b94b19e8339ca710e564c442d566c12c53af910f11e59a5b533884e9d4bb2a4e51844ea1681b082113a81a093f49c5553ae52be93a672b2ee222a71549d0343c42dab2d2ad621532a61e8f4a4ab70bb45e4df548bd2b2768757cd84e22cd2741457a658254d3902b555056210b270ce22ce59f876ac61e69a3c82a6a58c6c50d5554a1658b1dc2fd))
(br 158
(br 126
(k 8 13 0x91b84f1246968c728327a3a0c3b50e78aec9689d82b947c9c2355e21a47b1beb11aa44789da7c8771edc22640c93538a12b12a44fde21edf2690c72ac6933b848e1526919eb1162d53b47fa721e25f54a4ee1424b355034932f118ee13b47f9e2f95490f186f94e9822c23199e73212a0b1c9d0e670bc4d5589f4848934e882bc5113e443a449ab85524fc9a9da70a5c769c307304cf1da3b656f958a3c388ed0faf930cab549821743c51b2faa5c220a7d6a82106570d24891c5325446fc44919379aa5a6a8f400d04a0bc562b3)
(k 8 16 0x4442530739e232d11b7091b37d035ec54b299223dc2e5354564bb969272a65216a88ca6061d6256b583ca4ab84bb4979aa87a5af10ed16aeb408b0bb4274b3b0bace23b5c24896126641ce247a1241ea2eb16a54b9c3885acfd1524e73bad0a2ccbc95532f11d64e51e54c8abfd32e18d84ca3caa9664793a1c4e164bac4de362a539968b0d4c64c54b38f81c67f595064ef139dbe33c5daaaed2eead8b34b91b17da9c7d519f98ef12ee4a52b8392d6fbac95b9e222bc38b942ceda2cd0f38bc5aa1c4a1a3472906e7264e160c144e8619c60a4d53250494c24e5608bb88894bc45dc3c4dc0c30c8124494d053a60c9daaf9))
(k 8 15 0x8f166d526a5165b0910914e60cd5aaf919246d627c8409f50302d46be4f15a840c1c73bc4ff5ec542d52b75a7e9c8eb2ce5a2148a91ee70991ece254bacb32daf917a1ecfaf1386361c4bb325390af5ea441c5395e8c996bc4e16f89d37c59ad2f13e5ab0526e7c85896b2b50482cb440882db4e2ac9c3294260e4d4834b4bb2164189b87c54b0c25be05dd056238c24f96abb48a97a37c9aa744e9ca7cd84e24b459a7482c543fcf230af4f97890917699608890b3789cb051666faf4cf10e3abe5224ac54cbc4ae0b4111b5491749d1b59a1e7ccd5c2fd))))
(br 152
(br 118
(k 7 11 0xc72ec19d4e19d2ebd11627f534dcc32164ee2aeb4792701536a6daa4e4aaa4e92bf423dcb152aa4693b39c258eb12223ad034fd27388389cc389966eb518626cd21666927c8226cfd49c969f51727d621bc59a462f4b32b2aae530caaa5a9f1d4e29d)
(k 8 12 0x35426d7aeb13a7f92954d03286ff5a9ab111fe25b117588d1fe7d70838ca4e714eff5ec5411aa925ab17f8713fd4114d38ac44eb56120e745126a58a923eb5a98a70c69722e86ff11f0310e1d4b1389aa9d88b9446cbba693a4449b849aecd37fa64df2765a3fc5387323d53411fe4f5630925b250f21cd62b5275ca1fc38accc32449b14e9913e1bcd31c54e9d6abe4425aa24e91ac682929151223f90939c6c58c0c163233fe12bb73892aa70b0ea4c96f5ec8dbe2cc30d2224e7559a7433d3646d2961839c6dfea929a8488db0d09495239689946ac5f24a50b25620cf2bd073b59fe9494b43c17e8b2b46c9f12eb7b9682b11664ac865547318e39d8c95c3cce4a47345a365bc46c6d2572aa5c2fd))
(br 146
(k 8 13 0x1fa2c4ce4f992f9162639aa4fbb45a93d23ed57c8a976b94388b52c458bf459a3e58c9df20a9878eb591632727dda3f5ce69b0c5a8e5588e537c5a8b36ac9c58982d37c85d4a5fa5ec242d4818a95512934d27b0acc548349023959d460a7296d059a74e3517693f47d3b27a9fa762743fcad6685d84535ca5ed1410ea92f6aa4786924e7d5994f5388bac389277e97a5a8a91024a5f2b520a454549cdd67e8b163d54fa514534c38dbe41cd62ed2f63e1cc829da83394aa8411550abf682b10529f3251e1747d0f6b517a1ce969b8c94787349ca3ce60aeb11e4fceb3952eed18225e521fc974792b8d91b27ab139bf566e1)
(br 158
(k 8 14 0x9691f87be42caa243ca9acbb51516213a58c8d1b4a6b2fd2469786f8df87c149dc7c4eb954523e1bc7f59976d57c83e9aa9b4a5db2712630d418d8a922eb124e8ba362d683057291f7cbfc40a5a2f62a2448113693aa30f186598b35a8c334d4e6093f1b8285aaaaed21e9cc14c12742752914effa1cb622eb0b57385ea52eb9687113af906345eca5469ab17286515f38ad49d8fab1768c12524ad1b4a4e2b17ec242aab52c5fe7c95d4441748da3dca19c9f5abfe2a11e3f93f1b18e69841dae364bbfcf948e0a252eb2c72707b5ac243db95da49d1b0e3174dc39c8c47ca4234b23ea9c4e75245cc7c8ece48d29459f2a922e919678dacdfae1)
(k 8 13 0xe3272c2eb5642ab0f5ab84768df091ad6ce2d63e504b559c9c4ebfe5af90f9948e54a5fe58529504c193854d050f2aa8bce5c2fd25a22e363e4a90967116a616185461e30ca49c8b36f90a54c6dd646d1f26eb51f246873769fb3970c1454dfa505da136b117afd938fd05d53682e57f90b16a50e52939ff870b5b0d745a92b58a4eed75c54588e529af96aa2a5e8b098e26c9d6a9c3417684f92b59d05fa1ceff3f44ca4e49cbb6a9faed24693a9a7fbe65b09)))))))
(br 125
(br 83
(br 140
(br 100
(k 7 10 0x3dcc70e24458e7f92594c1c9c859c459a8aa3c2c5a644cff4258e5145abfcab93bcc72893d15c2848814899a28b27455fea31156693624481b36fa22ca6ad68a33488af58e16acd2870529abd4bdfedf06d6381c48172c9d4b3f9162c47d6f8c74e59ad5)
(k 8 14 0x41c79a0e8115e2bca5589331a457cac9f21c37dfe89bcd6acf1aa414f634c9f3fd13245624fc19a3ca1b547b0971fe1764e6b588695588d3dbcd4ac71fa938b10a547946ed48881728249fc1ee62a93b5aa7f93ec31fe0d2ff3852e0e31f9983548aff0817f9c2a39390911ea52621a65aff639154c4458f27d12f9ab85be4cc2ce8b274bc5c5fa88bc48a92da6bfd5e1fe212972d424498de2def131cbeaf0c36393149cff444c34b82da3d5e1ee9b38459abcc312eff5185f146ff146af6f9649894a3c64e6f94537d5e25cdf7f93b3dca349dc26795af4468b5348598f6691e218dbe8d8893f0d2df6a8ff166692adc24d47ebb4479bee111a92a6a31e9b11294445bed51461c325bb8df38682979fe31cdf88aa6276df31ca36a99e560f74790e52acc1a58e7fb0d22cd))
(br 146
(k 8 18 0x3dad457b1cd51fa225e26ab3452a4e49cc345cdf2be82a89e2889510f1b1c459a2f4d584821af447abcb534ccf22284b7dc218eaf1eebd22309127788f7a0a128ab343f5074259a1faf71bf092bd275e9a6e133cac37d6a16d8e2147b9c49961a7c7e96a455a64cd2737c99b843868aaf1532cc257a1e23eac451abd1163bcc58832ac58e3f4f90e2d512932ac447b8586e50c383a06276b14c62a82894b94df1a62e8b52f52720cc41fcfab18486fc249e8df4ea6ca930e221aa3ec4de24247f0e2594b52ae22df2065198ef16690949c8bbc42ae0a2ae1278b7dc2c9)
(br 152
(k 8 15 0x6ac9d0323e7f8d58b844e2ed594bc46f939394f389be4a98c99792772893b7d7a5a8f71948d28c971be4b8ab9391ac72ba535be2764ec90cabd26a5343f9c592cd6ac24294cd2f4334ff38a72c96f8389bec70ba0bab152b242a98e2bcaae74e2bd79c544a4b22c72779a724893e618f731cf327c618ab2f99b27848e119e9119e49d5ef339626fd1520c4559c499668cd2f454b1ce11fac31465798e65dbe67958fd2a4768c76ab352233cc73553e26efd136579337f98ebd7983385d54a6a36b542356b153841ddbe7089d8198e2a43db0cb37b8b50ceab31d36cd64c446196a4e4c94b459a5a3b5871f7c8b531d2d256cd1ee4b8c96f8e530cf32f52993b56124b470bb43ca5a46b34b52f4f30a3639aac98890333476b0d2711e325febd1622f4e261b1cd38a861a525ec54959625e9aa1bf2b63c8dfb07)
(br 158
(br 136
(k 7 12 0xff1e2bd3847897a2f4af46b343fd8e5786f2ccb518e1955e8d668f115ecf12f0917ae106355932499231f2a318c9fb7d1acd9599c2c58e2cc656690333515354fd06566a76f761a447f9c25aa7c22d6a0fa57bfd1337c6fb857a2f58ef32661ab33898a937dc284834d156d136a1a6b092462a1c236de4349797090463843518c73f916591e2558f9518ab6386d15739455096f8e14ed637b9c59ac9)
(k 8 12 0xf317a2d50730cbd76ca447cd583a2664be457d8630d8e0b157b1c70922cd0e14887b2953b195cac38b8d533d353cc589e2a0b1e26fd2727e9398994645cd53fc528e5619868241cfd2264f88bb0dca2a4ff44d9271a88559aac741c49d92df3f451a2e2a2898f91f3de0ec34885996b0728cdf0f7838896fb25c3051c295a5a2d5ca06561992e5146cd4ae5e2a6cd1c2bd6f86997a5358e82c9de627613b416399b277ec245785e992f3a48ab0e2c91566698e619fb71488ff13e4888b64b7c9d9337fa127cbccfd5885d49c5888b64b7c57891939fef333448bf68237c63993273fde315))
(k 8 14 0x194e128b3918e3552309192639e64b5356f857af5fb130d5969da19e913cdfa4d60b1722e4d5fe504b132491335be4cccd7ec5489a2a9689fc4e727e9154b49c9c2fd8b8c31136499a5eb7c48962d5091af5021f562489c2f319a5ea2afd3b9271e70945d150cd8ab7ce119a5ebf513850f737e0a3c482bcce53b496bf626122d51fef337e124e46491f3fd7af318e64b7e2a9b0be6a9354153b3352714a3c55e28cb36698648bf62e3dc4c93566b7c4e9865899ad51c2fd8489da947c849e76f34082eaf5fb710c69383fc9de6b13267cbc452b362b2b03853eed9493b294ff3860a7299a4ec48b0dfa186d50ff95af4e53f612324a2c9c79b1c96c246397aff12276b0c64b362b07)))))
(br 140
(br 106
(k 6 8 0xf1304873cc64a7c648ed47861b34bd4bc1c9f8bd24e73326128994ae724e29a731f431af6121c4a398487c459adf)
(br 120
(k 5 8 0xf324a57ad4fd34c889276f99e0d25742d5ebd126529fa33cb18fe47bdcaf88946cd)
(k 8 14 0xf351c3f55ee725a5ad2f849c2f71ce495c28aa770728e3cc87879634ec8f9270f216d3839470ea97abdce30472cc44bdfb09025c1e5e5b54f4be22cd7ba3c739ee4f8af27d462f45297b417e99e192b5bde22294e133e0e334609223aa2234af5be122c93346254148af4266e737caf5eb043dd7a6491f37d0766c44257255e93f45d9a72b851e1bf05192889393846f9ef4d1f60a5d4b4257257b9ce24eaf798246831541511385bebd1415e88bcad4d445ee799092bdbe9cbf503450cd39d2e0f2444ce8f222857ba4e7986707ea461270af43aa824bd7a26b414bdc2cd6faac709ca2f442a5b2f60857b9c4b933b18e5a2bdc72c3e4a4cd0f1da5e99287a62f7889670ba97a1f2745ced798878977bb0c8acc479c9c4fe4ae1838bd19ea521e4adceaf45c738910def343ce560c9c939da7387b4bc9f7bb0dfb29)))
(br 152
(br 131
(k 7 12 0xcf19efd34c70b04e5112878cd378bd6f99e34d0e21c3f5ee9f1bcdf14a669dacf39cdc889ee768c114160bdccf1870f7eca43842bb0d2e335be03db7df2cd0eafd678c3384ed4fa743354a709117b9ca61a121eee1252cf1dac3424cd7e8e1395a68f1923e4a9878f32c46930c9f43d2e0fef9444fd6f9a6d5)
(k 8 13 0x3f461b54f33c451ca3bcc86252c33fa169745c518993f5860ea8f28ced043915e2f366885bc43f5e247bcd7a38582af0f93b5323c4af7991e21c4f89b87cddfacf1fa27d821fa8597c6f14d99a3c9f4b89f3f46ac9c64a9464a6d463f4c118685cace527d5ee7212384b53262251982535292aa554ca5be56a791f0b09b6789b4f99b1125e9aa222944bccac394c3dfa789caf719ea09376a8f35ea6a1532d06f2733c58d9a67bf4f1878cd2defd13649c89668fd5eb561209d4ddfacf1334b9c2bd26e559ee95b3425d9a60b562226aa50cecf1539a9277ea6ebd3062adf))
(br 146
(br 131
(k 7 12 0x6f37c155829f54537270c17b90b93b0c4b982a89457b9fa6f93b93c247692b354f332622cd25e20d396f9630fd9db7d1e544e52d4cd212a3af68a2f67ba7cd34bd3f24ccf09f5a99a5eb7e6e13f3f0cf7e97a5abde52e1)
(k 8 15 0x544e121293a7c57a4e70bcc5ab948498269c3c3859e87b243cd5e6f9ee878cd8890b44535848ed3348f9caaf212df33dc2115939fb4121ec142464c44d322666bc412ef3578bd6f905679cae19e99469885c9c7ed14f14455e1db0f1ceaf45d861eef10f78bbf487a671142d156686ab7c69a8af749e1258c9bc9c9f17a4268a9b9e2f70fe88b3c99a12df70caca9959828df848cf3342f59afd0bd9399a0df3dccacd21dfa81a09451bf0920a556095926a2d21e3fc262222eed222cf34cd5325e22bc972222f4be995fa37c95bdc85a222339d1485a2e679be4fcdc3f62ef12adc2891021cd3242cf1938ed25c76c44b13c4c18787318697738c115ea2c2d1143c9588525e53097b8d31fcaf0f766c3d9e3f482b0433a224ddc2cd212d53c5be9b))
(br 158
(br 136
(k 7 11 0x2459e6ab7c7e8fa3f4b56792b3cd7aaf0978795e7390f4dcc9515eec319283843af61e8f9bf09078b3c218fe78a5e1e25d4628c8fbc47ebcd5e25c34cdc932f5be2c69b2a4692128fcd4fd7bb347e8f34ce3e24432b349f305be64a2e3b4554c98fc14bd097a3d9278b35eee1)
(k 8 13 0xe10cb0f44c93bc46089387f91cb60e30425daac315e5065acd87be5171919ca5a1c2df19f4189927334949c3393ce2e44c9ab34c319ad53044b9413dd87293c61efd1fa6fa0e2bcf344cd5409133cc4de4f07156df48857c7d1713e47cf74d87f27d222241bde68157c9d8245c91a3ef727c7b93e47c1ccf11f60b7dc30509f799050f9669865edc483b25223ccdf588af26f270e782be48f608df3346fbf4d341c122c19b8c16fc9e8226a93af5e3151e68387ea747c8fd96a0f538792f28edf3dd0539e3e20a79a0e9d15f2f938bd3050516260bf65309))
(k 8 14 0x979be93c3c728f376ca4a0937514ba98261c3df2136f3355e32d256a28bd3ccdf96a4e7285059adf24ec16ac247989126dbe70c1449c175f2b5256bd6088751c9745c3c55e4fc9de64b4bd3344d4f195c9c5059a9b6fc544bd298789ab853b8b9ce0c394c2c489e693c4c6789aabe72798a2a45ef1727c54e5a7887b8f6c394c3e9e44c789e69cc5c5ea4f15425121824fc2cb799f131be939cf1514a5e92f76a8249c97949ef0f4d8f726b271274edce669e315296335ee51529334e130cd357c5d091ee57884d04f16698261a530f95bf47b86a8976199aa2cb5f24ac4fc9c7b9c293ca5fa33c7bb0e0a33cdf2a6cd30c94c9e2a2043cdab2d4548fd14e13f61307))))))
(br 140
(br 118
(k 7 11 0xbd10a37d7637d7a37b9c3f87f6f90a1fc48a128f5d86f10a736190f3dd9e14a6728c709ec488c2549763fa3cd566a0c21e9f5d87167838a7c87619391fc6199f677089f1ec8719e5d9c47f66ad4949221e6e10cf0937c3ddc28f5e947152712150923d8612451ca4439c41d57a8f668cd425aa97)
(k 8 16 0x7125b091923946ac252e52d8c6a9c22f447b849643d2c6489b24ae133d6a52a121bc3e87d37a057a72909136976ac9c2962a72a12097a6a5b096ac3c33c70b24fa539292049ba8a59dcae15a8c93045a8c1928eae113e6fb0e0a848914248f27279b857a3243db7c92a3c3291e9494b968df30d39a2a4b114259af71be9fb9c929863243ea5b1137cb3836a7cdf92b856a222c110f9b8754251ec9295ca07f4b815cfb4f45cc347b24b511ec11825db7c2459260a7e0a34c1cac9b68e7699f4619923e93172cf4a71ca6f92e53cb5aa4a447a8a24a8f648eb1113e37ce63290e0cec91d51ee121e64b559aeb19e21f415292f246df5e927294c33060a34d0f37cbb739172942957687b9ccd6a8b12623050f61bde52fd))
(br 146
(br 112
(k 7 11 0x1397baf4cd4bcf3394a594b3e8c346c91ca5ee1034b75929455e64ac84bcd7ab526e1cd6a224a91eeb56786f8eb4fcf43dce6fd25d830519e4a5fa0fe5ab3ce6182fd2f4e547b4c84a4e23e9613f2922a8f4151b4ddd6c9)
(k 8 14 0x25d0907d649116094aeb1e657cf95a8df3de0a28c94bad92768bd16aeb1cdce15c6fa1f471da205921476d5e9fcc13dd2e9b16a3e4ed678ed1061652f11618d51db11669625291b21e8a94af30de4bbad92a914b76a0a27ccd7b9ce7292d52ced222e74dc3297b0575c2c3356a2a65565a4be1e1f593117587ba05371534de22b53243352e87b55e64248d8971fc9f305aac91327990e5d99eb57c8a9bac9c99e5e87d64d844e9ee50467be4f72caebb0aa28119e275d67bc44758eb2ab060b270cd949594a41cd8667d05061f2c1226bb0df96a1ec312340b352e4ad0f14552aecc1738751be2759e4da047bb060afd21e43e62304e784a4e1bcb1129849aa529fc8d8fd4e6268f24e2751b51626cf7c8324de479c44785582b05d6d3))
(br 152
(k 8 13 0x39479b24bd4a45352e87927968c91cb5112ed375b54948a987923a2864d949bad44baf65a1d684a3c9d729272a4e727a61a12c942dab111864c8ba10f64cf4b526e5acb45aa75ca12f3d1092a5922a52f2d0429d6a8611e4618c36a9be9711b5388dcb69e12738b552d84b2451ad59af912e878cd9486493294ad41bd92cd25ebd75c546a936334889770b38485af52e1fc5ea6c9917a42576669c48a92b94932e15abb4729be3e53a4a484be466b7c7bb0cbd4190b1771309b5890e618cd30d3e1eec32c5bf231ee7ca525dc3d2e4fc47b7c61c3c918d552aedce28270a12b10fe29d9ea51cebd19e439095da65a6fd)
(br 164
(k 8 12 0xeb22666cb42d4e240c3ca8881769aa564608994a56a25dab2724e2fb232d6a2cd96be45e8b17287166891d050f768a19a6bd3e4ed49cb7a4e69b565b090815aa2e84927a08b51ce69af44ca2ec943ccd12e479a68796b29758bb0ca96a5c66ad5db15212a0a2e948205db2b4bca0cb51b1da3dc9761ca61e25ef917ae13dd296993d4ac4bca5cefd1a64b4fa32454c3d861fcd33250f1369f0fa5e8eb649bf130fa7b8354b8e6c3b08bb1761fe1e1f5a68d9fa3f5bf1312e39e1e45cfe4793e6fbad0229cdf1925e9fa6fc4c13f4f649beeb23e8791e43d2e23dbec34892347c8fb4c4c94d9c8334ee7a7ec6dc305)
(br 130
(k 8 12 0x3f4910a95d8fd4b8f9699ce204a8bb476a44e73061e46cfd6fc4c2d536438f309d7cb3cf727d0227c992d4df44d8220c7ca9c971f2df48c9c53a2e6f93e21eed0deb594848b24d3a89514a5176092b14e5ad0ca954622eb21e0e70f738713f53e5391e27c16ce2609bdbe37d0f0e29f23d2ec308f75839c7d2b7b92e48cc16f9231fb3719ef91864f8f967a74c99389f2daa0b04cf4ac9119c545d6c934e36e1)
(k 8 15 0x3562294aa494c9d1519e668f7619be4a612252cf1eec330682fd19a1ee65948b1bde225043fc4515186a09aafd17a7e8eda092993aa309878691d67ca0422bf5153943882aed09f618889c59ad52226086f109b09fc2abd96a5c958831fb0f3ad8654454bad095d982e72527b9555050943dfa2270949df2d306f30daa1869b9e62534f30deecd25a30dd6d5888f33dc47881385ee26ce149de6cd8490f23c54e12eb8ab249c838b0cd2668a0c6dc28a9653b55125a1fddaa89ce39da6812cac110266a3694b861206566875ca4e343137328e64ea6c1cdda75aa452d9a4be6e8ab8622b5)))))))))))
(br 140
(br 62
(br 95
(br 90
(br 106
(k 7 12 0x4ac84860a9a98a430929a8793f157fb8c9e91d43d7a24a98a9b0b3fc9f5062aef1764a4a70be3dabc892cd2640cff2e327445364cc98c3ca6bfd034fa2e42c5ea7a94a9ac308633a4eff1663aabcbb04326cff40cd238c752ef121220a9b93a1e5b52f45d294b883c748391d88a829b0471c5028898230a5e06e5)
(k 8 15 0xb725a24dbe72beca192e3844b8746d2a60eeb13e19dc229c4fa0dd681854c1ca710b70a22ef394931b2228398226d050bb112349bb8494a5e1c4b146e0e9f758c112edf7d94511d9bb85de7323a2129729d6e44d821ec38a2c1bc27cfc7b83873116359c56e9f1035b8b71c50b83a129708b2267b1be0a8484ba0cbb11d899ecd383a9dd64a43da226091194b847094edf7d95327c8594d8494e4fadc515264bb7c42d06c177a042ddde386361d458a4df6e30e18a91d0de29d0227c40cb5d67b8885892f1d18639a7ca72ec42a5a8abbc25c75a6c42a7e2ae13ee0e2db0f1de43c9b70cb44bc7582ff09f8a88327caa893bfc99a7f0f8e9ee220817097a97126b128e444812c61f25163545334b92619cb1a6c9344e1f1d29dbef1))
(br 94
(k 8 15 0x15f151c705394768b34d961548c71369125c61aa4f61e43862a8b1fc911daa940ce307091212ef21eed8a90346e0a46c489074dc0dcab729a25ca93b4ea205092262cac40d65629afb48abc25e56a78a8c4ac2af2a441a9e0adf29e3be3a1be77c744d9621255f553a8e33b60a23c4fe270508741d555494f0372c44768c957876a2caf40cc74d86723c7d8ef5996e84a052e55422a0c40b251d539131befb20e89a2aed4755243d2713654a0e70bec53889a3d530372c94418ce488671cc1751e97598df41cc71df1d2223863663a0d621c67fa2cf106a8f2240be83378ef3ecf62ea45524ccc738cf112eff1ce7fc6c88a0e70b954e851e21e5070fe59588155e2931e2ff57858a06e7102af16657bc481a0e7db95363fc6fcad1d3bc23bc43887f73b954ed5)
(br 84
(br 114
(k 7 12 0x117283031d612940c9606b72521227182c6d2f13134a0a39a363ad1b06f489ce8244c54e7e939d6ed2270524f4127e1ec924f4e254d4192c75030710e0eb310e27b9482e9da61a0a0a0e68d27e30c733aca461937399239487b47b2522fd23a9397121d414edd62273f1ceeb1ce2dc7b40c9d1b8290723d250465f56e8d11e16e87a2c760650c244be44cf6599bc6791a4391e89131514ae47a3a89cfdfb11)
(k 8 13 0xb71025d0a7245d74d2362ec41d34f64788dd55be9bc4433d62244489ccff38c2b8e671ac4ea1127fc460a3c41c705489165d0de46c1f99d22c909f94a7e23c22a1994a44ce27e6945ac50afd20e7ea2a2224fc946f11549e0e44cb12bdfb373991327e21f25949133ad2708bb0c552d38c1c82a52df4087b1c4fd63842c748aa4a8291513e8b83bacfd20e13658c946a41c87428aa2ed1182c4d1e2ea21e23551631511316647c4447916df878c32c51d7ec95e2ed))
(k 8 14 0x88abc40d6e282b34b847c5d2925efb57b942dcef4d8812ec8bb955ed50854f88921e53612185fa60a428d6a9033f42153621e99a4efd46ceb48acc4bdf622e8d11e917ea4a6aabc41ce21aafd46d1aa772b243c5096f8e12a70b3ecc79291d49c23c9f385165558f15212bb838931bec73c449a3d0a2567891f15045164ff8a8911ccea8d1864f9fe06f17ce69314d93a3a9f18cda857e8831fb133ecf13fd1513185864bbd0f7e88da0cbb1fb0f3262629a43e5e632d28310f83a9b3b8490f44cf10dafd40e3a0fdfe931159d93b045484429b69ae70aaed84a7c1f8736089dbfced3c55e20c819642c9d4fe1be1d5ce5127e6fc1c31b0516554579fa76cac145169f1fa7794d78a071d36a6daab1))))
(br 113
(br 94
(br 83
(k 7 14 0x5167f1b08d938e58bbcc12651abe4e7393f31e2efb0e546ede1cf259fc0c9290aef2764558e3cd764c65a1fc51a2a1fc519bde67dd8cb0cb64e5c636818e720c9dc14e19f9312224bd2779c4c97a7f1d72c1c9791164a5682907295ca6190316a102b5a69630711a2be8a999ca9bc463af720e335c249cf78893f6a85a8b09c60e585454c5aabb2423865e2bc672364e459f698906f38aa06ff)
(k 8 13 0xf23c4fb51a1c1e55e911de3ccf757a4c438fb3055e2456e1ec5dadce12154a8918242917282928c78291713334e5548a918ef71e28b3948510f73992c1529053ec3ed4a668fb70c1c41a3ae722a46d0770bbc3c4e78ebdc384f7b691741d0677bfd4643c79a1e7b9828d0b6f110f639eefb051a462ae757a3c45892a7e3ce1e81c1d1e41d2540dce15b5ac1cc13cc83a3c709ca41d6b257b88339c60a34f16391107559a8c879257db04d51279290f898e259bcd5e11c7323ef339c41dca8887182bdd6e504a596e8351cc92223055f0f21ef74cdde9b))
(br 90
(k 8 14 0xa31869b1822ec38b24feef0bb027bbd92b32a67d9fe87b0e0e3bd0f08183a1e20512bb798c33252923a87b84ff11a4b592ef6093f1870f26e40bfcef6aa5c4a52e3dd12395362249322a8d2c5e6af07f6487ba15863fd076a92512e25dee713c49d9c2ef20ef359a7c28dde3ce2a828ef23af740c1c5aae54dadc9784693e838384fac50a11779893bcca546ddf0914a25ef340c1d052424f902234814749242bfd7625d173dca9a0aff1253384ba06e1395053d9624fcbb10260cf6974142352e9b38c1d9245c9789f84bcc1b4e221293aed0241440d364258bfcaf3bdaaa7)
(br 82
(k 8 15 0xb2790da40c2446b94af20e12f716aa365b9ee141146e2589644d91345a04a97e8973f4f714eb772b0c23d2f415fa125a0a52fd878a31367badc56d1a8f29d3e1ceb70b178a0b25105a08a216e5f409e258bf63a2bc2ea9c469e25492e8f7985b93729dfa8d11e97729c2c713e2344fa051208e70a9c1851a45a24833d88110e186123f8be3c9ca8951853dc4468b3091027391241bf45396ee56a8e142aec42a0a2ec59c1dca8da4a3ecc3163096ab24878812587ea3a972c8da7d8a30e6b74191f1fd0f7299239cfd23a831ee43dfa6d1f68e84f25c617e87f91e2a81a043245fad8c34187389a16e53851ec1)
(k 8 13 0x2dc485febb29ac70ba1b4a923d6211e7522a8283d913411377fc1576454b71ed86a90633ce2a20489093c55e69b476bac146bf41e6715d89f20ea748815f1146c4c3dd1a41857a1efd4bb0c59986c9548439e68d0e288936b308d21d178ea8c3cd363ce3a948f788abd82e50ff30d4e39424a894bacc4d8a0c24ff3ccef44a8c849ca13536af60884b9c20d4657b04c92265ba9c47aed62d51116a8e11fb054548f0e25186d29d3ebb0514f8ea43d074bacd2208b110da215fb55176115fa59992a0d1451911ca853c45412e873a9c9b0bb37a3c27e0e3da0cc9a6c947fae220d4e1069f26cda90b556250492ac43de4b1128ac9122468fd14f1b4958e8890746d9257c1552cd))))
(br 89
(br 119
(br 106
(k 6 9 0x7eadc51842bf59246cc91e29f11f0f66ac49e887669e2b50810f6f34da1ec1085b35064463a19a57a5e1e41de6bd)
(br 94
(k 8 13 0xf1070c1e8e87c547d881244af1e47de762a3c56a71212489151956278a147d90784839d2243a8c9b2a697a5285a5e2ac10c92054a12f1d4dd6a608ed8d90a4768a42c97c2446e12838a9a05e72743e2a2d5e34d0a33890b9688e9b4579232d05796ad485aa8fb1e67b26e9d8df9196b59d5b93c768b1116a12f5351443e26eda890f26ca69930960889c5428d1f095892d49ca9c4ca2bde222c6971463cc79c552e812167bcdcaeca464c6dc325)
(k 8 15 0x27cb111e20d5269bb41c5da324e1282aabb48548848ca4429264da8a6503b7ebc433a7c0b3073f4a99491b76a2e7da5e64a3d62cd1065490922a8346d4634c5188f69c75fa28de63c4a32148393ed35d85491e398308b28f588a2fd648795ba94388816091508167976a32154a25ea33044552ef30c9838c960cdcf110742d3f1b7085da050f3c42ecf340a363ad3f2d88870cdc42ca2c4576699be813c63ab5)))
(br 131
(br 106
(k 7 10 0x1130bb47bac758dedf1d6699ce9b08543872a151e1fc149e4835ba94b50e5418f2308c939cdf3b4f35887f1c4fb29252cbb388c288bad6a9f2425897a3244fac4893f8d3325762247f0fe75a7ccd37d6aa71e6204e544888bac38c24fb0bb174e230b95214fd6a39cf329d7a97)
(br 71
(k 7 13 0x2c439d62ed1c22c2973a8b733ca8a267592282b24ed548c960b947b99220a4f974c91d5220eb70a22832c2fb58b342453f34c4952ee543df62c50f244e513f33a1297769761fc28e1287d2c44aede63ec9b34ccd1c28494f136751d94e977baf47d8892057a184f74148ebac30b848169986243251fa185ca850c27e962a929d92a5)
(k 8 16 0x25c4996f0f0b5438855e9623f5927089734d6e26cbd6093c2257a5899a649bc21d467bb3c3a97a3dd6a58b7c939be5e870936eb3ed6a52833a6ca937c20ce15a9229f7b915122a913f27cdf1bce279ad448af4c14b8fd0f730a943356a5ec44475bee11445e99ab11ee42a0a76a4426d6ac132ca4336226096a5889f33d4a2149716348d1366906911493f59ab11c2b53043c9257ba96520de970deb737c51b3c9799ea50f77e94a43d925d9ce9f9b9cc2d5c2948b5324912f454b360a30ca53245299305216e52c5d6123050cd418c364bddfa19a2dd525e9be4fa0ddb1b0a722a972ed5228c9b1bc5b1296f8de8789b79a5d7a2ec51b3cd35289f14e2ed3e648bb4bbac5192e33d3e4a5be3254ef7087539263842b9bd2e0e2bb4fbcd6a81)))
(k 8 15 0x28c4f94afd33c66c445eb7c738fd7b99e53853abc9779888bdc4164ef30af5eb7cfda2a0405793bf5ca1927320476a5c87548f306549b3d6a58867324c32154a26c889c293a8c1e5224bb7d7a204e11ce4b9eebd03aa455e4bb95832907b51442a1ecd44e2243c61c5dfa2a6af276cf7982be2abd6fbc41ce7bb25ca769623f467bdcc352882a1c9112f7b9be8bac47566857955395472f21ef31ee8ba1f1120a94a2670a224bb7c213476f95e2bdce21353879551c309514e57bc957a8f19a3964e6993e3240ceb56197a978783aa8c9773893444939264bb04163095190949af5bed5)))
(br 119
(br 77
(br 94
(k 8 14 0x1d469c5411e7fbce2a5a9e38923a3860e3dd6e28cd379a147fa3a08340a8c8eb4e0e42c51c256e649412c452a8a81385e678d34b290f28dc216f2b244288fb409277fbcc79c3e2ac106d3294f0f6f18e8a32c665968714dcaac756a5dca99e74f24e2ddef1da2c441cd067391142d0943d1d4b9922bc39c24b14451d3851e53420e83151927bc44b1a28e134c8aa8c8aabc88bde6e43cf720f1d94c948390b20c93d2cd34cde22dcb8a62579d412eaf85cac519823052e57bce2ad5)
(k 8 12 0x3f4329aa8115246823d46fd678751db250f6788a3479bf4d1c59a1ec3d8f44ac83518fd578f14f992cd6aac41318ea5c2ca8cf352842bb5290ca3dd1eb16693f0d67919c3a8a341ac5aab721642656879092c529385e615e55102b7067d76831506d918b74a656205277983f916450b2d364a1ea57e8fd16488a2a831a6c94844cd2e93889295332be2af36ab046099233485b048aa22659b91114d8a92d3ce22d30c996b05fe7886d29228f0b3fe9a98982a0927282c179c55aab5))
(br 106
(k 6 12 0x14b21440b2444d1639c6f0fb1b516339d683668668cd1ed16fd649a6b10818888718dfe9d88179ad437d0625ca37fa0e578a346de6bd)
(k 8 15 0x8aaec23a9da34835d845a35622c46564bf420cf334c2c8dac95886311af33843088d34c837ea4a7099c73906853c57611d419fa73aed6ea51222a4ff8a90a708a091ba69c29493f151e21e34daaa14788c9459f620cf147c9562cd1462c5e63ce221ac35bcc7992e889c470a228ea8c8b91d798bb4762345044bce131b408cd78896a2a830836697688a3aa3214484408db113865a1c45d8a90af37fad48a9077088d1e623cc4bcdff153892d1e640a9417681848cd78a36b50ff248e14192712f70bfc8f46de691a5715a690713b4189751a3c3cd468ebfca8aab1b106f142814f41d54ca25d2f5acb449c5acb6a63fde241c57bde8b1d889150598493f7dd4c41d2e57851ad46d8491d424a522684a5e8a8111d7bca441a2684c6e4abd)))
(br 106
(k 7 10 0xf12043092ee50ff418f31e68b21441a7d8eb11fa369511cefd52d16c9106212d379899902c96f88fb4d3172ad43d8ff52c66b7d3ba3891b1cff49c4199adf10709959311ff152467f94b97c24a8819534df84c9d3379825ec6811c5cabd)
(br 94
(k 8 12 0x4ba8c99c4431a66df12648d464b62249494c55456f96431d174788b384669ce495c35583a227888ac24e14a491c9c9fc4c8a8a393a56ff6fa0c82a4a24a38c15112d4e1235bec910a31c89a5270a3e4a26c7111ee14be0ee523e4b88ad35414468a22eaf28d09384df4789b49cdf222af788908a318c8b96d2c159652152e1c54d51c9c5a9718aa0adf7f88a8b16fc24af0f646c9d312948525a454ba4288d38bfd8ef3)
(k 8 11 0x2248b1077688d7eaa4768f783872984f115e817e8f741449d0228caac1d8eed09711652e554b0c7f98e47882a82c754b3434de620492b1c47a15da11378b0c6190a1e45b52b1dfa0ca8f24a8a9fe47a0c3290a9166ac4579e637ca28f782a3d9a244b08b89958e8d18e30a95fa15e52bf49398ef372b24899e624a57648f734c8a88b6493b515a6f344457a26df28d02495117887b256df41ca18df95b344260ac927dfeb5)))))))
(br 68
(br 101
(br 82
(br 112
(k 6 8 0x3fc5bc5479c9492864c5455b94bb3d1e6205155355e8d0f243c8b779f6cd146236832ad6e6390542c55bed5eed)
(br 64
(k 6 11 0x1052da06179abcaeadc5329e0a8d2125783de9a92ad47a1864d1ee47d5f05469ab1d1de6198e4e43982abee728d57884a4ecf21d39116a709242e72af5abb47798e474b75495e53916fd)
(k 8 13 0xa0a7a5d3348d956505eeed1aa2d5da7e94d3c9533111a11af38a96d7285bd4d2f42cc311a72abdda1ab151ca54cf4cd0f34d1ee81c74909152bcab9c8556abb4a68792c855c75ca54bf6622bc87bfc20e0af73eca48455989294c8b3ed52fd0733348b5b9565198e1655eeda0944455522341aaed04966e2348ab18e57bb42e9aa7ec75ca27ae50af799fe4f56b4d0959769b0521ecd1ee8591e2ade67d9153cd096393eed9089f23e4fbb4558795b96a4516a2ac839eeb5455da7e9644e5ee3bdfa4faa6826115621c31c8af31352eb967a0f7559743587badd07098e8ef668b710aab769610ca2ddda511a45b917a48fb54d043ec3a22b25fa91)))
(br 90
(br 102
(k 6 9 0x3b443710b3439264852e5b878c754e691fe7d8f7828637686378a343b46d388b243cb73fc4ed2e19d4e6978952d5)
(k 8 14 0x69ccb24888ff789cad527a4095d889131fe34db42ce9b0982840c25aa6d1352a3053c6da0c4f112bb6c143fedad55543de56e5444d223ef33dcef3c481156828ef51a066fa3650deeff0ee409caafa28504d577c54818c9aeb94f198a34a993d9391189883a06da3c43ed2e7bb0c7893713093bc5e63a9caaf34893c1c53c6c9caaaf12ac4d9cad598955242ab16e38b54798f7aa94e8184bb4818af799111ef4d1cad52bc41d1ac18f89710ef73bc73598d53966249ca733cdf3bc789870f26e4dbdc49e3e98bfcc6574a1c0cff3b62624eef12e4466e55bdce32bcd514e4ba6255bb49d9265790b47d361ac933dd0ef10b2ff9f871a1f0924eed18644526f704a126f788bfc548af4d4a91b62214e092235d07a455c4b8964499b4d214eaf3fc7fc7ca940bc6ab1d))
(k 8 13 0xae855579be4fd14544a37bc7455b847f88755882bed5efd0633a81bd177e9d62210f1d0c7559b502136559848e9bcc3469f617e8e9b463a067da35c2e50ef28a8ebdd5611d328812aa2aaf4691d156579b4a30e1369ee41c858e8ab1f7272bd1d7ea447d9113f4fb5785f9fc40abc9753a35ca2fdaac920a11d4c62240abc14ef319efb578399871d7bc151a0a6190e64097e5c5571d21440931889053f47ba2f1130cfb57a35ca3fc262fb7296d3fc2de1f1d78a0ec36aaa47d9da0ba76995153f475598429dee129c858654bbb56e4742dd176ad046194d77c548f9be1fe598c3417bc1552cd)))
(br 95
(br 94
(k 8 13 0x4524c729be971fa4154e21473aa4e6ff1aa4746aad52e475be0ce311be971ca8f54825ad43d8df8e9927f53a1c8188f3ec4c5aae54b91b3fcdf54b0c212739398e22c6741c8f81859b4c972d50f1fb097788b11e694c50931cab7690320a40c1c544d220902d53f4539317694341c8f81c45ca9b1de1db250d2e546d1e39cef156fb475be51491c94146a21d4d27103cd54ea3b5cb31155514ea82c45faaf12e5794e1473aabc1ac24408c74dc1dda51c9b12eaf29cab156df7d9157fb847d8e1429073fe3a5545b8d42de12ef3fc6fbee2a045a12ab6fa0e4249caa4af8db9ce34460a0cd0341d1172872a3c598b30aefb559145555239556718e51d55e6f15e47531738a972a2c5995e2dc5bc9d0924e8555b7dfa91)
(k 8 13 0x1deab13e2460aa928a5151160898c451d549111fa44dbe2aa22c45d74517575c7442556708b708a4243eab758e73ec6f1855ec182a342ae3a131889d5fa23c75c1cfd468fb3f42cc8baadfa83a4592192709b47591781a0f1d2fa5460a116af3abf44d91755870abdf68d60b945ba42a08c73c44089bc1ceb6d2a94113b428813ac442887ed54eaf18ebb43490e4f8b311e4953e6f86d4992e871de7291a9b60b5427688b54d20e284a047d9e2d53680928a60d042047fd0dd70528a3ae22e514d71915779cad5468eb2ab45097759373bdbe3d982811ded538c1b5aa15538c44c1759deff087a6dbe0ea9b2a56e539fe2769b4282acd4339554d9b5aaf18e861c1c26c33ace0f372e242c87adcd21530f4e622f11be50485b0c40c25313ed2e4c515263331ca88c9c0d663094db55dab5))
(br 113
(br 94
(br 83
(k 7 13 0x11b272f70d2669e715082b349ab693b44e4a72847bf4494af8ec14ffa89c48a869165361fd0e07a7f5298616705394b5454a557a0441d8649cf75785162af37f8af40cff66c8483a06034839713cdfea09362a2aa6ad04717ea9b310673f8f7429ca458779fcbb1aaff439273dd8606732a350557c447980963b1132907222f33de4a1fef38a955096819feab3ed0ae1)
(k 8 13 0x8d2d4933ec8b0fe7fb0c41c70c94a6292b37d91b6196a1fc7b9fa7d90ac7458e73f4f75ba943dcc3222c77d8b3738de779032aa915b9273bd6a9b04f7e870c3dde45dfe45dce1de6f2d4fe45c3f922e74581fd366f3ecb52a48b2827da448bbfdeeab10f7ea0a0f2937b8b71569b11133a341ce357e89bc44ca3f60b411e62cd372537893077798217faad051e64947947bdcc7054bf51ee74588d22a8f61882a2652bcc79bfd6a56d49127ad96538a0a52bf4e528a123493f64e63bcc23dee4bd213064e73c95f6af))
(br 102
(k 7 11 0x29243e6aa522a789c264a121c2a592a3c1fe5ab262a5c458ce2f705154c860a3dc7bb0dc30707385930a95763ed663fd92164fb1d55e3c4839ff053bc789de755aa8c2cd221848d548bb2947baa60afd0515d8c33fd6a3fd9225c8aad44fdf6c327d52d5)
(k 8 15 0x535763fcaa266bb2662eb0945545a08558eb05fa8d15e21d861742bd568d22e578db351464b9364948d579871d6088f27c23d1aa728c9b64b94454bb538538a714eff46aeca2855175fec3548a0c248790f819e6839de45dfe871fa7f96e9b30d82d511b6194120c87b1ca0b262a2a479aec41d76504e12e87311eaf11ec33269b15394408a9618a7282612dd76d5468134d530c25511865d9415ba445b8469ac84c7d763dd8659a0481cc42ecf75b840c3e4af18e88129c2831b3081ae1443995254c6123549f45830d0481539ca57aec79a121469a2ec8d29cfb1cea9a09cac77ea94409920a55dc5452c14c32bc7f945a0b044252e77a6243c4bbfcefb6b551a2ec7f9df0714e7fbccd51e6788677badcaf0f75796d1e62beea8184b063ab5)))
(br 89
(br 119
(br 94
(k 8 14 0xfb23a33a5cb52c657b7c8529443d6e6f85792770a5c6096a1bd2e57a6ca532cdc06c7da9d5e1bcaf1e65bd4c3ccaf328eb451e6b54b86d25c754553629c7f52a047e9533a8f338460c266a122851fa8ea7224c9b889968a41cf342d2f12ea3bec938a828c4ca2c751130434c24cd0f34bb864a0cb0f3247f0917eb4d4a8f0a6126fd3065e34c7ea4a97bdc5b1fd1e0e70f12f84a4af75b8428fe76a449b295e612c7311584a4e7ba45beab11537d2234cb5578af21d4e1db633ccb5324605da9ac3d4b1b12e47551668750871d4d9e6d5)
(k 7 11 0x59592852122e86534dda20c81282b71a673a3a78aec3ce922cb25faa522241ccf3c63a28cd376ad4548fd4d8978e8c97588d86187946b73254ad50d237ca91395ac6c8f76935708fd6493726a245da833ec92a3c4860ec92d44966ab8a3af152824e728e8eab508328ae2a90f23c56a0df4154c3c9f325aacd))
(br 131
(k 8 14 0x7560952e508161bb45b60a4d89cb947317625dd630c217ba063a0814ba36c376ad447a6e7291d1c22167a8ea3c92c6cba283091caa73ed177e833a14a910651b3ddaa50a57e8971bcb51d6df122f78288f3f45aa2eeb648a52a4529373292e91769491b51b0e68d9eea570b34609a63dd4e3b4c337ccd24a72b852e528cf24ea70fe9b1825b986475be972ed0234c06c964898697294ce93baa8ed37e263851730cdf4566e21e67276618e18ba5ca5928a4b19a67110a0cae130d2e5da9d1e16af706753bb636bd021cdaeb8e93f768c30b44d9b443bf5820875d9871d10f46d86ed3f49b5494939481106ed529710ea20ca2a9668a0936fd1cafb3cd7ad5)
(k 7 12 0xcf16ac919214ef328d4a5d20a40844d1e9164952fd0f1678a930d1e55bb46f9ee25c67bccfd1c224ea7799411cdbf454083f1134bcbcf312edf5584d8af30ca51dd246f9ce87c4c44498bf55ea712e4bdee739be8b9174bcdf70c951ebd0a578832a94bd25ee115ec9478bd23dbecd226528da7e872a5cdf5e931768a911753bc40e30554820ca2975eb7d9ad5)))
(br 119
(br 77
(k 8 15 0x36b8413cf1194f723d9a42daa354a37e9e6a50817e8fd55b245068a454fd1568d6ab04a91da3b511699827fa3a789150e288adcc13c478b34f36a88fc7592b50c1579ee114f75b857a665aadc5b8ed7e8b560a0e659b91f2a4af25d021e657c5511222fd7f8f724a42bf414c76c115e6092ef32123f55e3ce1e58d1d7badd5643cab1fc99bdc798f34dca61b4289d46576abc4b9157e8851d55654a0e3f54a888a0abca592b4d1e20d330ff271f65aa4a88b4daabd)
(k 8 11 0x40abc43aa49395e1068b5b850502fd11b7fc7c9acc576a50af2a4ca2a90a788fd0b28fadc8ea3d4a262fd6ab3478a3a7690916e6a9651d989093fc811117f9e71d222d58f8ed0878a97178b5511325f6b50bb25e2aa890a37c47a5cf71fc3f90923d0a69708f74c4709268f1fa145f6d5668ab2ecb71ec2288370a148f528c937c47bdc3c9aa83438671e612e593ecce9319a195027b176498531f6934c4ca52a3d5ebd))
(k 8 13 0x3b49e861205cad50f16aa94618d57685799c98b94354fe45d4d57bcc9f2450752b1c2068a8a93d11ee17292723cc31fe3285922d1eaf5288d6ab242a8c382847b0d4a2e276b0daa709150f63f51aaf64b345187ba98f35586d415fe2948a9cac96a9e21c446bc4b89172566978992d566ad4708cd6f9fa888c73dcdf3fcce1c3071fac744434a2670905385fedf41819dbeb50ce478daaf24a31caf3fdbe8b648e10a54798f0714540bf5ca25c8b20e939456fb8445516a526c45e8a454df479270bb157f98eaf7984f123a391595b7c28a989a5fef318e31d36e521daabd))))))
(br 56
(br 89
(br 90
(k 8 14 0xcd0caa723a1744963af73accd0cf8dbb60e2bdf6788790695e9da813cc9b8eb88c75de871112e9290966d438731768ebb483b0c13d0e6d4285520a88cf42bceb828eb6a8bf41d1537cf3709b4b68df3acf33dcdb2d0a5aec42afdd641cbf34cdf2edc23cc9ea5b0784bb4759de789e67b8b6a1c6ac24e10b61bca999e7e5cd0f94bae0f1d40a7c354df2acce1853e30ce11d4d52fd07324349eebd3f92917ef1222ab3cc6991d3added54395e9b0ae6486fb0c559eecd3f8572227db5466bbca32fcf3438651dad50cb3550e6d1aa086695590e5d8f7649553ab350a0db0510e32d5e6919238cae1ec241d65a0bb078aa0ae1043439d637d07708cb30e12ed1962b909414eb3c45d9867590e2be0c72424eb3de561da789e6cb21e83aecca32d0753c750297)
(br 94
(k 8 13 0x3ec9b07da4d9a3cc7da3dc2790199fc12ccaaf538c31c66483d3c4df455f6af4988a954719f6af07fb195e709da7da1d4639851875379546d1de19527929fcc31cd36810672dab1498494f11bd471d0fe9330d0e19c3ddf6ab11d7b825bdcdf2ed1ea71f620dda78a8d9a0feef20ed322293a0e49ccebf1fa8e986e724e8e98673bdcb74da1470877a6aa38b8939e2af618e31ee571075fa6c939c678a2aaf7d8571d424df63f48f5fabdbe3f4779fb1724e1d51efb22e24efd5f9f6475272bb7d5691)
(br 102
(k 8 12 0x1c70f0e37bcd47ec741751e41d2e42d078dbb47ba0e7d87b9545d479073ddc705106878fd7781d52f07768833bc445270f222df7db5492855bedee7790571b244183f4d87f156df21e64bdd261548a9aa2a8fb32906a91ee3be4285156519d51e384ed12d3a8a932a128f0b2ab06f9a8f73864a7eb8c7d9c61d433bf5de7586776b552eb120e1d51d386aa428598896d554651eeab3c5da3c4ed23678bbc3b50a649be708eafb9a83aaa68f0ba46cca3c92e29d1b64c1c88832bde0e8db8e0a91)
(k 8 12 0xcf20e55afc40b0c5ba3691266618658e9da24c3d8e323d3e09e65538e64bb245b5923f5861751d0c28f0e8fb12efd08f1ab251d329d522e518244436a444d986c18e86d13eab17e4b914750ab11522245113c63aa91560e34ba0586b17e8a317eeb11e2fd2e8db0cab12b4d9a620d764887dbc51b61aa5da8503a1d7098e88513efd0bb2129f1d419cd29783bac4092d3289736a6d621768f1fa789deaf064cf441bb60eeb3ec9b1be538e51cb2d20eed10798bf52ec31fa3c55e3c4cb778b75ec7305d4b976495a6870ed4bb0c9b83c7552d5))))
(br 95
(br 90
(br 77
(k 6 9 0x10740cbd0da2ddda5e8eb20eed2bca421ee14688fbae2217ad325a50e3eeb83996ff1253b4d25e85bb851d4446d23abd42bc43591d789ca24edf22c971d4d37686727c753950912e3acc5f6d5)
(k 8 15 0x54c3da0ec31e2ff0e52e8b776bac758e68184f2f5e241dff1d1098d9aa1a4eb7f9c61de635788d1da39483759f684a04e33c4204aa5ebfc8e8bb7fb5516a71aa699de78876b548fb8e121e2737f893c1d8644434ca477a4f1b3c41ee3a82bfc3b61681a1282adc359057fa3650c3acc653077585f23a204f71110b758817d88d7fa3ac138c409de78adc3388b43d0613c2fa05861e4ff46caea2b2939c1dc29f06abed02588812352d1f6d53bce327aff3c4789293aeaa24e87a0ec37d8d6ed3487faa434a2275a347dbb529988c14148194321efb71887b0c8776b561215e2875375a0482ca4619ded538c30d521b50af115575a62355e2ff8e842ca4a985d3b4b218672ca5f68116d60b8c2c86b5bbc4b1a26718c1a1bfdc297))
(br 94
(k 8 14 0x22d026d11d4555e7f9c28d043438ff38483a15624d487b546a9bf151d4e557a4c2286d055439c27d9fe8b4083cb84af414694688d22cff09383b850aa70fe20c769ca819867f1da789ca70a2cd314e479f6af4087e9f6af2068a9ca70a2d1a29ce11fa7da07231aa5bc544fd03384fb53c1d0a9b0af6f8af7da2a728e67683a9ca1ec6fbed0f133023da0ec320eff1e22acea3fcaf8a8e330dcb312067899e7fc7516414e54942291d428ea7291555662fd0ed87a063951663c1d36a90ea40c9ea0f170e7479c67f935455e28b22283b0c7e8e782b7c9a91349dfa839befb548788f12fc44458da1d4f67888b3ee2afd0ae6191edf578fb06a7ecc47888b9f73f829b499893bedfa58c4995e6d6fc555691)
(k 8 15 0x3f4eb23a8126a42cebaa9a67dbc4ab45426dfa2063a3246192d2baa44f9826d48b948e9222448f14e4d445521beab192594c91bf0539522788a797e221b63aa9097228dab17e8971866918e4fb84fb2df0905591872a060e34c89c550e27c45c8d864a53721ef12ac399a643a3dd6a976a14439367f8971c61ce429ac1b53efb23e12731de165faaf1fa20c3b506959e4da9b58b5414f111ce7f9f7096a8a78a825e06a72bc888af26bf5ca324739fa7da62d516e2adce3ed222baff1feab709fb051335b95e385f6e560839a141cce14296d3acaab849b8abb5628d)))
(br 101
(br 90
(k 8 12 0x1ed6ec30af408c93490320e6d8e9da66a9c398430e6cf7f87337d0e19cf31627721d5e22c78a1cf737c789f63c5e671abc7f9e25590e719aacd53a3417d9a0d2813251641d8629c8eb3c648f18e9caaf0ce6f8ef57a0ecd4691d3941151a8e97c72a3a76b3d0ea31e27996e425ee3b54d1be7f9ee351da849ee7f9e3552c9150c66d0be83a3483bb52d1da1b563090ed5890f88a0acd06e40e461ee8197e7e38d29839831d8f87baa4268da719dab1394f111177a06789da3fcf17ba36629b1aa359051aa78aab6d276416263ecf1619373d10235586ed3487508b619a43a956888af6a8d578a3662324d505d3ee5a9e9ca76a06122344b51b311871716e8b99e6fd0c768779ef11a9a5278d563a20a769eeab38c4451a50e6af11e27d8a93ab559a97)
(k 8 13 0x1948ba5c478c7384f14dadc1b5e21e2e14549a9eeed63aac4786530dca12ee51228a813503531fb37728729a5aaaf46b240a6653a91d19e47dee7d93147c8f3ed5ee526e7f9563ec7dbfcab70c151a42b049495564a0a15e3ed22244b712ec3968c320d318e9d5ca3fc9894e3cca74b8ef21ef33c4ff45abc2dca7918af3da0e2bc175ca78a3b0f41d2ec36a8d50757bc4515107195ef0566aa431c657092341cc327cfb23d0a18641dfe857e884a0eed1068d91e7f8429b55654d54878ed859238491e818f61d4c77d8229f66d7fcd44d5de1437fb85be24c3858e3991e55a35db156689da4c499cc3f9169b1e64f93653abc4193655b35aab1))
(br 83
(br 125
(br 94
(k 8 15 0x16164b7c639073dc9fb1e4e9b22a9f9be788cf48c34c54b521ce59d93f0c764c8e4e46abc3d946729aac3105b68f167a0e648f315e6f9aa698abfc788f126aa9328f32362a20cdf6a8514bc2bef6b2a35ca39443c1d1137d6b311554693f428b52147ec8cce38c47c1cb8bf423516d51ff11105919fe9a8fd88b7d063f49298e7faa592cd1e69292f72a5a20c79ad4f20f72d11ee5468a337c97a529fc1d0ae1)
(k 8 12 0x7282558479b955e8d13e28d07618da1fa76a6c20d2e63b0daaa918e548c34690ab116132864a3c329aac3083414f6c75489b25c4693f494da9a8c741cff23d0a1b5aa8302d8a86d1ab1554b256223497b24719fe21493c15354bb0d22cd06d4c6521c34d1b443aa42062a8d64815ef39e9746d1be57a34ed6791f41c9888b46b25aa156851ec870ce1654619de24ac18a0d5671a3417cff46b241533f418a96491120dbe93b559ab5))
(br 119
(k 8 14 0xbb3240b17eaa5924451ad5131328854d436add22474c9549311269a8cb1b22a9abfc4ba2a328c68f22a20dfad558b343c47f90e48d5e54833a359a4dd54ca10e653364a1a45db84aa93d1c2817f8f2558a91b1fc235faaf6a9150435186b7ba6c10cda87246839eecd0d6164aac1cbb28b850abd17aa691b3ce7a3fc79a051b4d6127b9aa25f0925cab20e75892c6cab8499a475ab793585ebdc1db53475030941c79876a359a88c6c12e67798cd4b53511abd474b2ff20e4b9d6d5aa8a31538ec45152223363679bfe3e27c9b13e649365e8699fed543aa446dfe5b9153b60e88955325aa55a3662b5)
(k 8 13 0x4d51516246b54e52143787b3f95e7f9610aae18aaf45b9ee6689f90c799edfeb5091abd7a5496a9f8e740cf73259a3f425e7ed5455fe18685115488ff64b34e5069938a321caf8e8f37087ba359a35479c55febd22e81a0e4143db35ee41c70a2ac905f51af5feb52cd0c428872c4c36a8c318ea92342a90ab166897c5481cfc2f33b4be2aff3dc82a3a619c23f46abfcf710ae1396f3075ea3c08abd394fd17a20c977f99ad5548ff3941362a49d0372af51a17b2f212708ff334b3072dcd55a92331)))
(br 113
(k 8 13 0x41c8d12e3ce3a64b943fd86578c15bb5441d92325866a9465791141cd558b344c55e4548d5193d19d2221eaf3fc8ebdce745883144b1618771fe87a1c7293f43d52c715239522978fd79abdf6bd060bdcfe0eaff10f60a34f33bd2e25e8e88e8c6c179a355e4f9433ed0f1ee234cd4ba8c2690546a7e0e3c48eb04d51ee81af43957a6aa0a4c479b063a8d5bad411b1d6089c91ac3305fa8287f956c11177f92d3f55eb11fe5baa5aa1eec91aa4960e3d91112142c94653552eb1162929fa8aa0a4152564aa59a22a33aac778fd6093f4ee0e8aa8c8b841c1ce120e8bbfcf7518cd3fce1558652ac8ab9d5e8b0f643cf7136c1559313fc8aa62929c30751898b1c54b9cf757bec10a9358b0d7a8f)
(k 8 13 0x6abf47eaa4c10b7475aab10c64dd5e325aa1da709ee8f12357b556278b34234f751a1e2c44294c8886937aa64a2dc47a8cf7262ab7695e21c8f891214ee73a8ccf2ac2464eaf1c248d56f728e39b55f6bd11a3189f3c91d3cc5890f313283691ae11e6bd32460a22d35594d09fa35c269cb498c74968f3579a6bd7f90b12f5188799d6ebd7893d22a3ce7a6922acd2162f5e288c74222d3548ed454bd46cc5aab5))))))
(br 101
(br 82
(br 118
(k 7 12 0x9cc2cfb4249dac289a126abcc27283348a1a566d1e51f2ccc34115e4ac5592f3930b845a85391e210d51a46c8f41ac411ef733d4619d1617d8e494fd0c247df6829ef3949d5e3cc7dce457b548b9ee8f3f4c74ba044b95d7d915204421567dabcb7146505ee57acdfa91)
(k 8 14 0x2171519b252aaaea5a9a9258ec24d523a5562a3248f2c443b048aabd0f7193d15ea716247906cd305c2ff1398290592870a6b15414c13567a0da6122c4593921c8b53c5428b551a22c9d9feb13043a89743daa43d6248c2493a1ee196933163098ebcc96a3a489392ea8d23a0ab36c74c3410ff9ca7a05147ce63a8130c9e88311e6136b060af724a324f3828c11e75d49c93849304a3ce5e7154689a9df15192505ee79c167a6a858d62f32d4d5969150af58b859afb1295788f599862bcc308d30a1261a3c57bec54acee21a45ba0c5b91e3dd666483d9b5526111e30d5e5b90623d6681a0859b0cfb08a59986c90b32ca86286af2ac7bacee31d1861dd5e778ab30d1e5b9172dc2971dbaa8a87bdd6741488592043ecae3d96361ca493943958a3488d62061f4108f3688a2cb2582fd))
(br 90
(k 7 12 0x9b114418aaa6c475eecd889d40cd20c85da09b8e9a4cd1ee79bb5e284a14308ed6a8729a472d147db3622793048e99a3ec7729d264743b46a8f8b27927e8a9d4c14dac472879a5d5e3c5fe3961221cda0bb091f7119684bb0c4babc751164b90b097686d1267fc1d2320e7b90a44526b30b21dd8641cf11ee42d0977a1c691e2799eeaf59a5e3a81)
(br 84
(k 7 12 0xfb11d4454eaf30c2cd1d6188f649411bec91a5222ac474313c54eaf06f53a44839ee38cf153b0d1afd145475e67e9f62053623453a051125d86234469928520f1124629e8e9d5668399efd23d22e5162324c74d88121e69155073fd863fd2d1e634bf43cd4e8d57881116415e6af3fcb11865792e47966f18eb542cc8bb54da454ea35471a0a779227bd051a588b31f68d11d2c6fb6fd152535622cd)
(k 8 12 0x394348f372867a046d7e9c2af1115791d5582291eab1f635abc558ab30ca772acdfa41cfb3fc2352ef711f468f13f4ed4dadc7e9154458eab1fa3f4f188843956fb708fd1575576acd9a9119257843bf4ea3250a47cfb45cff1c2df21e11dee3de0a154917e84b922777dabc30dfa26ce52a922a346b043c502454f1968ff1469b8e8af2048e98626d0770a345588f6189fa4dc28509318cda29c8590b2341c83c551a91768ab3ec3b8f73bcdf4d849acd1e539e45589624d06850a7a28597691e14ee11067dbb62a88a34386aa1e2f73fe8a1b42cdc5498aa459ab1))))
(br 89
(br 72
(k 8 15 0x204a72dc8390e73b248383fb05f623c42bdce341ca764b94108ba19e30e0e5d8a883ce4f38e8f711e798478b4f3425925bbbc4bc47b9cf364becbb38c2ddee7395ec37ea94838da1397db0cb71de79a1e5bb3d4aed11e41442c45ee14ee312e25d864549cc151153bac2dd2e43875525be4a5714446196f0537d4ef726e9694e10f155549ca948541bb60e3dd2f1114b94e85053c1d2e294b1a9cb17ba3c43a8c4146955962df7d90714e769be5d1da6fa2f39214fb3243ed4a14e676498576945324a58ebf5decd)
(br 82
(k 8 13 0xb7067839aa7999e3bcfb41dee7f1133f8af17aef33d1d2c5e64a43dcce6d11d3dcfe7914e2c8a2af2edfa0673fbbca76aa4c4c4da7087ecc4a1a36799aaf116ee13c91528ced07966adc8ebcc3bd6e504593384551976fd25a7e8cd2ecb736b54c234c678fd7799c6787f33c76778c2a316a779da7db55028711d3096248477a2a288fb789a48d8aab122e83a6a1cc3f24c57369841e9f60f5a6813f8c90ef769a4811925e902fb518585f66d0a243de2691f60acf15ea046490261578f10dafd1ee409841fcda4c5ee40bed528f)
(br 84
(k 6 9 0x11d444538df61ad4174f1618ef758759cb078e95ed512624ed54d8511f629d02d51be53a1586fd04bc45f67b8613544bc45fa1265109b208a24bb5488ac4dacd)
(br 88
(k 7 13 0x1b51d08ec460eeb12f091be30d4e28ac30967d9be11f254b4eae120e854b9aa518355f69707a7f0de84821a5e4a814daf4879255e8730bd83b0d0aed11e7b8ef6f9157da1237c7da6c3edaa41c83c55be9729c708972f60e213257b9e2494d5445f68f3c841bc42f60eed13f9288bc3de20161264bbc37d7a475453390664bdd0acd)
(k 8 13 0x6a9b42acfe53a36728fb26c4d9f651908f70a72090f669e62230c66a9c8e9f6879e6697884314484aac7d986976083bc339befb53abc851564387e9e252c557da9d5e8f1e211cef7d8fb14e3de0e445df1d1ce77c250ea314e11de61051d0d28e8dd097786f3eced439450c17dcb4ed1744260e20df615dee1f6691f6af79c95c249cf725f0f1ce709093ddbf0761a5c1c66f5794628d0a34c69a4eef3c4fe0df0743c768998d4deef3dcc34ba6d02bd23a6a8188acba15ef320e4a5f6df3552610e6d1c288b353619af1444438976a99261304338f79087ba5c9b78982bd428ed1de8ea12212ef3b57a871be2f54e2f47dbccc91e2d557986931d620f09041e3a676fb847b95379abd7a10623b7d861dac33ac78bbdaa17477a7a3be5a79b850960a5d02b5)))))
(br 83
(br 125
(br 94
(k 8 14 0x919ee579ec0fd789ecd2a51e2354d27e8c93362258a343392e4785d2d4a5418b51e2338baa57990e729e4958e1968ed2132d3947298996b84872e852a2c64a8c3699e528c922cf672abc977e8a9a7e93abc4bb0cb18f357a4e69192556226f90f451bea39ca79c24419e611d2733a943bd2f4fd2e9390748d2f6fb864a25c78b0c3da6cdf21daa811be669fe618cd26cc33383496d21282df1be93a06e1418ef20f2112edf26aff7996d3dc90b85ca85)
(k 8 13 0x1133fcfd0969a5fed505d7994120a93bcd5ea50418bd1e1cf2b20c178f733a45fa102976a91116c3da2282a347893172b5552c30c77988ba949112222b0dda2948f6aac431cc36a89ca0f3d1e6478c2fd494d552858bcc798af9cb94478af63bf439586d546b243d9113f55e2bca0bf4d55283fd070737d1112ed528d6231c833247f921828c7c1545062c9889628d54921428f70a56188358a3c0dac955962df0ed6193958a8c70923888da8548b345794a106df0ff8894a76bcd9e1e6811b5923b50a2c4959e4a56689b21c40b2452952cd37daab5))
(br 119
(k 8 14 0x11b1fad50915d8d557aa4b11e241cfd67830bf59220f25282fd24576a51c211eaf1faf1117a7aece15286d2bd5246c529eeb714afd488a324b091296fa430710735a3e47a147fb54c958b3458847d0ecf334f22ec6d1fe83b34874292d3b4e11771d355026484099c76b5445add4ab51fa7fa22578c94d90e424a29ef3f48ccf2944092e7894afd2c8972a658cf710a929be5970c1cd50df21d02504f2fd085408454d8b12053f579921e50f11aa887334af1e67f99a970f618c834bb844092ea54794523b113fca58f8cd26c889116a9928d2944b962889e662bd)
(k 8 15 0xd51861ecaf354ff3251a3259a42aa428cd566ac43350a40ad4385e67e91d40c40bf482bfce19f897bdd05102aaa62fd91af46a8c7355e63cc7b6496ea50ff5d820afd355868d0a0bf51a91548e13556a588b10da3faa4790b151a4430cff48a159a0553da04a907f2ab23889c28d10291a7e3dd3f70a1424711468f3315e92f0b62eccd3f5fe7b08720576d52dd4a590da234912bd525885f25c63aa47f8f6b1669112067bcfc36bfca0a22909ee3ddc272c1d7a2bcc71fc3d9063f8811b42aaf6f22f1aa5e96c872367bb254a8f)))
(br 113
(br 71
(k 8 13 0x988b7728a326c856a986c107ebec6130d1aaf1aa7e9ca5b922a918225caf84ac46487b2126aa229718651c1d621cc579b4912c552cd05f5886d548a93844d95e549b67e26c4284d40a8cb130e0e28cb6a8aff44d310855591ae160af40da5490e3aabd9a43d3915e2bde31d3847d9e705226fd0b14082a4b26da0c958e1174108258ca2fd0af31d167dbc4e15e848aac61384b16488d12d408b315384929f6bd057488ea418d587bf58239c63c94830f17e9fe488f10e64d20c78a2c5f631097d9e30b21260b2586a5)
(k 7 14 0x22b0c6697a29411552fd619ec7e8fd61a1470ad4f32bc2c59a4696a1fc889de7b9cb0711b312d4789fa92a94af5ea8c9c8695e9925a9de39d62102bd2d55ed51462f56a5887bb0d4ab71aa1c27d9fea5969ca48897193151565787da42af47de6e53851a1e65b90e1ef095586f57a343bd0687a95fa1b47e954378f3579c28d294c32d45ba157ac1))
(k 8 13 0xa31e26f87922c85898c75facf52adc205fa22daa42b245796e28cab45545a09921cc8d25ae12466a47d9b65240bf54a15e8d1e6115277ea95316ab04548cf252751eee13b47887322cc2a55b8df3b45b9153b51f390b73cc943aa0ed558b343a94a429da162b728c8566885648870e196a958241c759e4334f279ac4a9304c96aad441a1e7b9076995e28c478fd51a0488ac49b8cf7e9e298aa4c9378a5102a31651b90e2bd9228e168f1fb3147e1215e25d4a812c5da1d42c86360a14a95a855b54c128e2a4c10ae8121433630ee28dee57a1f0b1aa871523398242b25f6bd))))))))
(br 146
(br 68
(br 113
(br 94
(br 130
(k 7 11 0x17c739fc819fa39e1f1321e3f9397b94a54976c3047c0dce47dee5d88f4fdfa1568d95b81a665db9c5594e528ab4796ef7a8c742d5ee2edce0fe5db9c5063af753b343361e2a2a54fdce23b8721e5063a5d925fa7d866c7ca0bdde6af)
(k 8 13 0x2bca0bdd0b41c799517ba0e4d49a98e7bc3d0744cc92fe42e52be8588baec4c53957c2dde26c5db24778ab57a2e63c3de6116a749c6494ac72fc52616a08a0c9de6af7dc54578e143c47556af31de63844dc3e0e41e060b716e9b23e3a30b1d43d5e4dd2f70aadee6185fc3d331c2f712f11ee187abd037dc449b871156c108b47b842898157a0e63cc61e41c9a94ac733a4c527978e185a2aaf7d90f03acd51d98abc559524754ee15f87158457b04cd155c0863ac816a6c652963b31738832bc4e952605063c8565f75557c3c6390e21d4e6688104a87e055e474bb15e30a1e184935952b9c5791e2dcaf8aa3a564510a6379168f87aac228a7708990ca6757afe82fd))
(br 102
(k 8 13 0x27c811024f87f1ee78a9d861a4c327d5f053243f8c9639ee155170aae741d0f424879ce43dfb055d85129a0fb413844b151653ee2a5529a25e5b2abc447cde19c9f739ee1a52f0557a644d4a23f4c2196fd22f15a083288b57986e74083cc3c7bc14c97088343c87b1c9f07f779e64facc8791d7993eaf0e7a18e78b9debb78a944b90620c61a5e2a27f410ce30d2eb32be0aa913225699388aca3b511f74d40a42594f306d176efa6a6450502a52a4848fb98a82d58a879a94813247da8c879de7b95e9978861a6c3f8a5264635db9c33a0e2cdee26e1e970a21ed4a64a9c9c89987a3a1c47f79abe0ab5)
(br 78
(k 8 15 0x3bc45992bf31c7ca3a829e6b70bf65899608b52fd053cd6e3548295d3e5aab70b38788b4fa3a72afcc70816ab04fb091de2ac659fca95f98e3cd0505378a231d5b98287084adc7eb04d27ca0a144165118eaddaa3bc87aacc164a6c3c6821fabf3c66a13578b2c5a9e25fa063a0b54cafdf23ce2207a9907787a3e475eecb82abca490f16efd2890940857a060a78a9443d1d84869356225345a8e59a92b4d5aa52c248bc45f62fd274e45397ee54745fb24102675f9ee6155e57d6eb57c90f0675f95e4b9965bad5e23c45fccc33a3af70d2a99f653e22a087d78e7484825c5de219541879f645d1f09688c3d1d7b9fe0ac3)
(k 8 14 0x1f34d0fe5f976212bf2ecda990fa1571d2ce228a9dec105fbe4fa355321f5828488711e3cbde3ae51054083a986f998857be481a0a78857a04836d1037ccc43e55e4d8756193309a68bf1ce78b0c5da041a4ce3a9ca2bd1379946f91f61547c9e76d84a263e4e54db540de9b4b9ce20e9b77b24fa3cc7796e25c7bd46127d212789f2c31e2799824256e7cabc3e50398a8247d0f44de28485bbdd829b8ead46195270992384f1186fb8a94d159aec54a8a83053848a8659e76d5abe4ae95d8a96a4155d5dbc4fa1f45b997052fa40d432dc83311774111b27ca7648f95d9e6579ee43cf96391f20b171027cd0d6ef18ea943e8bf2ddc20a60fb0f3cabc23dce23e1e798515b95270844ceaaf08f57c3c3ca7de2c71691323ed04a8c15ce2dce73bc8143d563bc39cd7430ca7d15ea978aed4a2a23cc7582fd))))
(br 101
(br 90
(br 120
(k 7 13 0x12743c4ed3b3f21e82934828f744479c143ec3e4e13ac9989f29b20a7da0619c9d166414fb4f1aa4ccc61ec3141326fab68a76a8ea1a4599f60a1855d7cc4c41a265344b96e99878b7227273dc5792f0f82b346fa4e21caf23ef91e68f95e99bde221359fa3e93bdc8fcbc4da8697adc93afc7cb3e061024bb0c3eabc3ce6a9b0a2a9879030b79f95f1f37cb695654c3e271d)
(k 8 14 0x32490a951113512ed58790915933657411030f30e0a1aa6d09d61a130f8884db043091b5450260c144fe8a60c6aa0e968789ad2d0b9bc463af728a9390f9892b43c9da4f1d88834aad2b47612ef19a33459e4e89d4431a1e898813dc9d9395f4182852e3b512c30527ed5848af15eab102296a70929a2a74d4e84ba059a84c16422128110289cf457a4e514a08f6af4246990a74a91564ba6e296699a89b54c7622f32c22bc36cd429df6c99088107b9a66a9d1f6225453107b29d3b116a92728a9bc44a58a998c0c318974d86326e6e57bde3ae52422ae6257a22264d50eb31155409364cc269a30c9895e52877b268a73192486db1b394898acb966226e22d50df2a5862de122436d89a04fa4fc08def1b4dc81a8a60dee3de6e77c463af9))
(br 82
(k 8 12 0x8bcdd1b1ded51fae119a144adcc5fa3cc3ebf5c26a9e43b5be242df6190f46d6e37c6130aed106879e67cc845989f2ccaf8db84f3050ca24f212a90f20cc63b49f3cdde31d21504768f32a881779955e618908f741515a09f2655488328c3f4caaf70bec7e8a97c81ebf47ec16a21743cea6fd123b4c74c6a92ed3e6623cd0f416424f457c3d1d0b744e3a41bb45b9be2a50624eef37e1efda087cbcd05057d05fb0f70aac2be427ca3a778df3e5fa41c37d0aab10b49d0f46dfa8aabdc2c9)
(br 78
(br 120
(k 7 11 0x16eed0bf828b7768fb270fa8d99523eed3f64e98abc8896e40cf782a6216625d6ed587b0c0a77dbb5e629daa8887d15f2782c4c6194e0ff05579de24f0544c329ab0f5bb3493a865b9fa11479a2687e64da43d052dcf73beba4fcd5334af16e43bf4c39a8df3dc55c0c55c3c55adcef16e6155efd445020feaf174ab16e0ac5182b0d531d)
(k 8 14 0x559442dc55bf44d4f384b54a3310a690f7ed44a281194798ab40d04c1087945ee1529715eab322bf1e5cb1120e57a224c44851d4dc0d1345c7bc45564d483a1649d0b20cc4813051148423a72cc4a240a229093f035f8a726313334ef27c49d17798939fdca4fa22af7dbb44d95317f11819f66a81f472ce5270e655b7d5e817eb244dd1d7b8af79927769f62aca919925d0f5b933504ab57bcc3e90643d1d57bdcbf3b502137272bc47d5e26ccf29aaf93bcc5788361bde4237d0f3cc2bc6979c9c7ba1f09888b3282ab156df3b58305))
(k 8 13 0x14113e4588b27d7e7d956e107d8885987532aaafd709231faab8e85d4c430ccaf94d41952e23b233ac4425c32bf57e7d95ee1548909f40fa25d5e757eb0592e515e42cfd4098e28c9f11742ce172a72af7d89aa72758282aa64e55f8851d47da7c72b84aaa831d55bb455897414fb20a8991d5361ef1618e52fcab4cb54289e647493c3dc27b85116ef326e30bdd1b24e5b9be3ecd57ba041f4af7eb860a2469bbccf73b420c6a49e0a2aa1ef11e63cc814b90543de2af29d32cd))))
(br 95
(br 94
(k 8 14 0x23a73a1c23b11729037e9ab50491906445caa3cc5da9b097102a976b0c5396e8595218c4d9ad1f2cd09408c32ce3669828a62ed2828ec1455c87aa9ca21e3a87c45094ebac2dd2e4d95222c9bbad023f4a94789b136a763a36e10df419150add5622e542606204ab2dc7089d88c1c72a1e8dc2450c7da091d46caba8a1288c15d642d312ac45a06579d49395381b945b8a983c3d05769511066fd042be8e2a4af6f9590a35572cc4a189b1caa947a362aac711698c3d56e17ec4c8790f769138a8b370a361670f4cd39454d546e1654513184a28d626ca34123a2ae8f317e94b4c50f47612ef136769c248551444859da61a221ce1226ca77098e679592730c76c4c77c2425d1e21556e18791311f1515efd444a29fa2ad1ee16495113526d1f211c4585537e8ed4d4c745d1e4d5ab3115e2bca945d1e55b85cafb)
(br 78
(br 125
(k 6 11 0x132c916a8799255a1c438ce182ab64a6c3986737d0e5584b9e23599cab4cabc8292f40c6aa0b2742d11338b56a61e648d572b0c6aa0a37e1e30d3e544a8a0447be5cb09)
(k 8 17 0xf91aa93bb498bf4c116a40dab091022cd032594b4c50621dca3383f64a6c5a8b313933ad4b72a4d340d1d325f240cdf43c8106728a0aa976b0c7291d888991533b395da57469aa487a369fd453b42cab89fa094e95c9e0aeb2a29a9da789058e8eb1665b9fb05045a0a9290956ed107828b6a6b03769ce8d898bb5fa7c8df23cfd1fa9d9f2b778c749623b0525682a1e691aa26e3a7595f7c9551460ab716a4c49cad4c654a1c1672b75a721a5e29096318698ce5f2991e2256a1a3eb57c8a9152b37686f424af2167d2a4ed82a04ce3ac9b1fa6a8baab2ae991457c86376b0c6f9521fa76cc44687418a71023e5e3051e2fd648ab3b443a3c24f117cb54fd1f27116a8172c4c2cd6a26c5b9027d1acaf0c6409cc37d6e4caccce50ced26487418874f91d11153b5592ef))
(br 90
(k 7 10 0xef9aa65054249aa8a6ac44788f146e0a37c59a3e84c15020cf093e4b683330e1e5dbc53244c89cc47da0687bc440a62604b0c25f677d35aa6d20e43cbb6f9a94dd452565dbc6223c4810ef6f9d5f27282226795a6c89a9c89a2281b94bb6a9f41460a6a90914e9396e4dbae0e42d09205de3bcb74c5f21a4b73545495d4d90a4ed6e77a227cc4de31d)
(k 8 12 0x2ad1326c46c8b3ec9f70aa44853623a811326559889c3d5e26eb72067daac7da7d0a3bd132aa7583ea5e2643acc43aac5848e43d277d89977a0aaf3a839adc53b0c9f1d6ab08e92d1e0e64b228f14f87892c1ea3cb0878c4caa6727d027d105908eb2269fc74af889551fa5b9ccc77090f51c585be5ba3b13789d552ed10e3853e0eaaf25c7689b81aae263f4938faed156e17d8479fa48dc28ec4c07a7b4087b2fa713a90b0754b948ea123e91539432a0e1b60672bb5054d9390f9619b431e26849f460bb4304da3fa6d32d5))))
(br 119
(br 89
(br 120
(k 6 10 0x87b54c907d6488eb261eb528e878b52ca9da6afd64889a769abf5762a31b44c1fd925dc3cf98ea9493a2616e2166a3fa943f8a59ab551d87917474817e9c2cd)
(br 100
(k 5 8 0x4451d156852261f622d509b514ab88af4cd0e2264b283f98e36a5a091d20438b36a251582fd)
(br 90
(k 6 9 0x3cc9e93a9933460885879e6bd4743686128285c854a3cc79a040eb044d9c57a564a0984814e4c16ac543ea3af903395d7a2aca6b04bd878424fa815d9aa3dceb43d3721caf3563b11)
(k 8 15 0x33c52b343f509308ed06b5140af44293176b0411f0f1571d2ed7b110fb5e887a063a34c22af51d334d5988ed1f647556699aabd88834ddacf09fc261e52d474e485c3e6270af51dbe9446a84c67287bb49d3f5828e869b3c73aed4a708d51524be459a46cf7594a390b9ca1eed28e2a70f21ee760c244b956e126e798ab27f5387c457a650cd5293a2b3510f63890f26b0928cc48ab04559f6e11378e9f62bcab879ab115e9f2791524088ab05aa3f4831ce69aecfb5291d076c55f6d546c10efb3547987a959a34c8a9fb392ed1b2ac455117d956f32467ea371d16e79869102cd1f51d11ea5a98ed4451d1a556594ed8d8976ac3d7b41))))
(br 77
(k 8 14 0x25c991e205152932e725c52a26f16691139daa55adc1a93a13a14dbed514afd55b24226b701eab2bdda34cfb2adaa64b04289927c8993e4889966e192872953a8e8af1cecd788992127cb4c1ae22c95597d19234cfa78be49ea8266a6315127648b78ec45aab510987a2a3ed0915f1542c9bc3cd5989132f70f2ae2243c47a623098297081849824748588aac768ab4c61243c47b4c7b88579aae2251b49274e50f226a393187a3afd145c8b8487a62699cf092124ddee7d8b4ab35387c44ca44507296fd216e71274ad5efb0b7798857baac8a927799aa23e0ed30d3a38e720cd3a98f73cc279a63fa3d570fa088326ac12822be1655a13151f64fcfb9588495de650433bdd0f8ea63115a8709d693c445792e5461e83bf592bd)
(k 7 12 0x99474e71e2226f16688739daab71ce39cf90ca34de2fd52aec79825bf43f9ef415591b42455aecaf738e145d154443cd1c8993a5452e1e49357bcdf6bd21233c7c9f51d3c4d223abb1cf094099a204288cf093c4f9528bb212f30fa57c457a3ec6994af90bd8ec44f36aad422219df3135a8b522ef15295e45ce16697a236a533432abc7d176335324ebc5fac9)))
(br 125
(br 83
(br 94
(k 7 13 0x354df3f5111414859a4d9618495e6199c3f445a6cc321ca57694324713425276fa0c319353f54a47d364b854c5d2f42463a8a49c9d5ef30716f9438a8790df57a04669c5fa88b243b507989134d51790897a045184b947b95e6f8446fa6532457b941a9ca97408a58150915e3ccac4b9eee50fd6f95ec94783c92f84b7d56e1)
(k 8 12 0x2943f50557a74e113e355563e87cb9467bb55e4ac8bbcc939aaab52b1c394fa3c4da1547d2228541552264939e2d54d5051e54a424f72727bbc44e4ce4fbb427dee89837ce52b939530513253642769aae54eb0c5494a1eec30af78a943b4a2a9264619262426526af1529332b3389d3543fb0c37b1cf141b344395e1949fb54a56981ed1378a0a43b559ab51aa37c18e4d909c33d1f42bdc24551778bf54a0f6295136a9027d5a851a8aaf1cac31028889b78c4c146f14456a72cc46a8d58b9be2be0a839177ec9d3a1155ab7c82b8481861a64a5031c4a4ed58bbc59ac9))
(br 102
(k 7 13 0xe647bf4ac8dfa0a42a51062bde64dc696fc142f66225e420979bbf4a323e82ed0ca6f95f076fd528652bcf725dda3cc3b8ce54b7c971e6af3de0a8115e93b247b9be0e26f9948333e5642484abde62bd212f592e1282545273b60e2d45113940c14bd6fb540ce519e693a94978b92714b3524ed5879eef1)
(k 8 15 0xf2618da1c27515e7d64b943955e61a1e39e2623ce570956204679f552ed0da424849f4ed30d8254b545651134a8a4d5e22ac8115678a64d31bed536878a6cc1354a334cfab51217c890b9cf38aa1e7ba12136939f5e223dc243c7088f69b3dda6f885c5d4127d0739c879a60ce82409c278b3dfaa509926c4c9f58219d3b22287a76af07d3bc4c3e8f782c259e39484a4f0f41d1722293b9c414fe5793ef761a74978cf6989b8792b0ab3ac251f43ccf7b884aac338f2a56f86a9866310987c2c979ee2a74726f0b87a6cd337c848908a5e611f0772906e14b91f45484a5c85a66e71e6df0e13dd27958fd23de6385cb610fd79a1242dca64a222048ba3d1f70d14829924adc2455ca6fcdd5ebd)))
(br 106
(k 6 11 0x1fe4e5062a72887c9e12f32a2648aecc62a474b512ed34ee122068234c3893654ad49d16a69af62243c5e9534117626c9d6095266d450b82bac6186f1cad33264e84be45052e305ceed)
(br 78
(k 7 12 0x61bdcfd42426d7a49d4a2f5fa1d661a5ccd76c3c25d362f51d5ba16e71ee3ac9b8894a514cf7cad47e87d799ee76893d64899be075d6a54451d5e9111da8886990e7586525514859a1a461bdca0aa2eb3f58305262828b7295f21538790705395d6d3)
(k 8 14 0x1c27520a769ce7e9c2bd294338f343d2ecd1e67eb2425c679fde6474a975ad4668994b90b738f21d667182e5214cd6488a9f2a5698e503f3f9fb0f37ce134d7a3ac409330f12166c14a520a26ce15e9cad31ca7e94a7cb26c28f0afaf5ee848c13985dc44f91cd6a136bd16a7e9cce569d14384fd2167b9d6c12a5ca2baeb3944dbe4989ee60c74cf5a87d1d690c151d1ee6fbe4418f969992fd5286fbf4972162063a47bdc214c18290f40bac3252e7bb857a0714870f054748289764b859a4e482b04a9334e110243d7a9899a70a5ddb3708730ccd8291d38461a4229cdf5e8cd70aa260c15d63846693e72b24c17e818d92fd0d3b6ad51d7c8bd17a294e141c15db1b))))))))
(br 62
(br 95
(br 78
(br 114
(k 7 13 0x89be420eb73c9036587c96f3134c4427c0c70776adcf20cb0533181adca93ec8ebf4d22dc5bc0cea4115e0a4af47834be5036a93e429fa424ed1d676a527ca82695b9447e8eb838eb16b1d4a4d216f076a9311862896f557689496e499e4b0da5f27122633a0e3b453c0ca9658fb3e45396b07389d65a4839d6b5109209456e81)
(br 142
(k 7 12 0xf14141c43bce2b588865ad4d5789623116e12c6ad44e23b5821c5e2082673c44b349311befd06320bc5626d0a26083056238bb50518d24388a0a62f17e8293c5daa91de332b540e2242d0314943ea23d76856e0eeb828df05a9720a7178a0488827d6eb15a9917e8513f4b534d8240cfd9891378a0af9)
(br 100
(k 6 7 0xef4847d93160c24f10224c4a205193c4d5ef90a9759f214f13103cab2de3051e24a489bc552a4982fd)
(br 135
(k 7 10 0x1670915e89bc47d921576224c498b55e2b5132282b14a552fd089d55e244c7a2a3951a62df2a93c1dd63ac14788a92c4889492c6b2c3839de0e48144541759331039fd44978e22a503492569794fa3bc4b6d05212c626ed)
(br 79
(k 6 10 0x22285bb4e33f493a0640c1c25c33c9c98a8303839c669a3ef91de535f21437c9c44adf3276a9fa50c39c9d033f60b0906916e54bb4aba4ea0c160eeb)
(k 8 13 0x1df111ded528a6650b968a9819414464e78bb4988a9a0bf43a94948532226f13ad523c4e740c14779e21826fbe56a2c47cd95fa1f29f96593c4c9fa5b07768a8a12993c443bac31e4e75a12818291315e49e265260eed1da8591324ec15a962f9113769317ca52fd031b09027588fe05e290c14eb470fe54871498e742cef226f13f489be5094c838be439c14f10eb49e0e85bb5021f241ccb939fc83b4c84b1d620396a9c4769aa690e21c4c64a53b24e83c14d28d9d6c30c6424eb918c318c8e991aa1fc6fc2dda7e9e241c7696b8d7c99eb120e759de7da363546565aed89889be5e21c694ad61250d0b15e556272731e0a81338c13ec23c2c93a27113c459907768c15abe4b092d585f2a4aa260bf4889e28d9fa7d98175913073a95652193c14eb2b))))))
(br 90
(br 79
(k 7 10 0x1cc75a163c5c63be2285109399c203d39c6d0371adc38a063ac708e2498d89b3e4a90ba7124eb124e7d94975b84e622c733ac51612759ec849c22cd53759867140c1c2125593884c1d6e7892719c818b145c1d366987ca6dded5)
(br 77
(k 7 12 0x36b851140ce526293a3a729a675a06f923a3e60e8787540dd61063a887d4e26eb20e43dbea4bec7da0e8498272be4cb290e22dc5bca5c215c8e99d62288b71f2b13a9cc7c8fb95870c45052272987836a630f226f9227038ebc42ce2a1b4f1418ef414f1079b6be5099590339cef8e860911aebe48388760c0dcad5)
(k 8 13 0xef206f91c2779f2415e31d0f6bb1f22de06e5131445d6195f23ac3dc6dc2588857190e44c33b0c34a1de240c7b06af933ceb40aa4778d53c4429e22da0669ac5061e2829f2d537c7b3a86aa9dca39cf15da4c3e5de819d640c8abec70be47cc247d9c241df2579488b196930c2389ecbd1525b9d4e642483c0cfb1c457bbdaa212d50b73864ef940d05718673842190f708874cdde691be6a9c4898fb38481c7486a97886fbbc608f6e11de71adca38e18790641e3a759033e5ca5dd2c7c9d61f217899073ece570d84759077c9f63e5c22ddde1c3273bcb771c250297)))
(br 94
(k 8 14 0x75c1d051668292d4144ba04b133cac13331778b125a677d840c1dd70f1157d8c3839d639ceb8284dac4b71de2c5f682aa477a62618ef709d667878511361c31583bbc41e22eb04b8d50234d1e48d8e39bb44c93642c15075522246e122060a2822a5d6e1838eb81c74778b71f6af2c50220d1d0a4409117dcb552751d6778af25cef408eb4250a819071de328e671c44545d70523d52c9076c1d035389b5789b0c783a9cfb4288f4448d8e14791140c1d52e5)
(br 84
(k 8 15 0x2c489a3a2b71382bc427e36455290444a70f612529fd24ce194326538545b84555c21d4e23f4bc85296c1c5562250563451c3290e294c14e6514a2c1ce10df2a86f8c65a37cce578a70ce752167c9d63d955323d09989a0e94a2226e6f05505022645460aa095138537076390f2a65063a474b0d550570c1ca48c2589573852d2a305a983d416521a62661e959763521429b0c4d1e0878792ee10072731d172bc2b961504571cdfa54c8b26dbe428a8d4c43ec2494c8b11c25899c878f67ca1c59c5c9747c4de2ed192057194c920cc63a20e71768838ba711fa83cc51d7c913137033b49b91d47c1e221941c47aed0e2474ca64c0ca8bec32d071f6aac4ec2a0be50232c46e1e9b94989bf44091d6484d9948f166c99b85d476370725a23dfa7cbedc2e5)
(k 8 13 0x6488f394735ba6ca483a1fc6526e34d2e44d7642acc32927878ef5dabcc77684fbe4f12ba4da4ec10723e612971e252d15419074b93ea714342e26bb22a39e4e555de44c81789133bc8a8f1a39d5f2af6aa6427cb299245ae9070e7252c984a26fb1360eb132be2aef10f89bc5aa44c1cd8269a6c8f1166991763a0c49849c1c69c0e768bc74af22641ca4b8536525330f15e45caf3c526bb11614183b1cfb1faf170a7ddab1)))))
(br 101
(br 90
(br 77
(k 8 13 0x11112f292061fc37a0697a5e0e2071f1bd6e58493cdc528ae3fa5e1e2dd0f2bf271aa9757bcc4ecc18e8b1486120daf34740e51d4ea52691ca549d4ae84172b5622295112421a4b2511c66182bdc6a8c2b2612a08f3879911e636a74732ba90b550f88bbc81854c0ca795fa58d50dee39fa5e0e3cc2ba5d1f19d6e26664c7d5e30c4f2da304b12bca43a9e68ea0ae309e81b55ee48464cc511475330c971c25157790740c30c83c75039b99496c2dbef920a47de64fe064acc97792727e4b9f2f34ac3bd513696d7c9531d4c5ee1dd0520a98a9a8eb2489a4e8eac61ef1)
(br 119
(k 6 9 0xb124c98be4f12746fa4e1b42ba5ca357c4443945888a358a3a6495328ac913171be51d4bc24a284b90f31839474ad0f12ef38a858bcd0f3251d3e4acb0612a5)
(k 8 17 0x205e682a2258a747888733dee930f73edbe212f73959e474fb40cf3539c6164f329678a1d5e630c12b8f76187b9e71d06d394f74ec441b63af1484165074e893246417894371c14d23cc93bc49384f1dd2e51bdcaf29daa19e53a74930cf8184179a5d92212f7146af29c539ee43d9ef158825e12f729df27f0f92aa5063a72a1d464450519ee54e89d21c1ddf67cb7d2641c8888152652a2a6ef71038ea12e51297ba0e1cdbe9b8409dd5ef94b9c70b1f2485e63cd03084ac5e641df23ba9516164412067cb547c9e6e30f95295e475e6899846791d414cf445ee2bd0933dca878333e4cf15e5779a052e44495a224ce1e44461a05caf7020acb113489722c8719d0219d62f34eadc53420592a70f388903a9a7a72adccf45864c85111921cce3529844a5ee4ecdf33df28e8f919f1315de68121e2530f4450561bc52ea9)))
(br 100
(k 7 12 0x209c6a91517987b24ecf25de290abc7c8c33855228a1eec28150425d0261a9cb08b2b125211507589694a561525e2a94ebf449c7f579de24643de277abd3a42479abd62d510a213271114d8fe21f417e9f69d57a061f26113e1417ed855e8121ee141d52e515e828585be5918452652c15042c9294bb8422f910af4158aa5fa4145798442d1b7eac483b05f2a5)
(br 120
(k 7 11 0x7f30c1fcef3e55ed513e25ccf2ba7b3495d4c8ed1fa9740823c9c8ea9d8627c164653f9a42da0431a64ef59a7481a1e31e2649d0f8a91d27c1655ef31e67ba6dda16657bcc9f1367789f70c3d9a1b4811da5945489be4cf7eac48793e49d86638a0c7467ac43f9be26469578c359c153aa9)
(br 130
(k 8 12 0x7c92eaf21e799865ba0e70b342c9064f8590795796f5d8883cca2b31e6b72be428e8cd0721da4726c7b5790f21e67bcd6e9740a741e5da7ba1e8e89f23a93a5c4fabcc220e39194398ed7e89f7dabc2b6f727c30be52eb7408c31f27da7c2ddef2b43cb08c64dbce4225c9f43c40acdc2a512d4ba3a26cf71bc31eb6830af2747a252f7a4d050209bb358ef338caf3e452b0e42052cd8885ba945291e4b92325d8e45bf5c2a9)
(br 125
(k 7 12 0x24eaf0e176acc85111669fa226f320c9f49d0776a74768ed2ab1527e16454f343d31779690b4ca4f3310f787b0423d0687d05fa23ca3a5dc2a5076b853e1fc7e9aa9f266938529661e274d54f9dc533c9611fa9f3852731c67a3cef418a543c4ed06cd2bc8489d93bcce132ac408b61878c70b132a82a58a8106f7a0a94949e6b10ce45b85faa908248428966ed4e84a55e3b64e99608811f270b0d52e5)
(br 75
(k 8 13 0x30c668f71dac1336163f90f3dced5b8f33b5c2990f73b484bbc76bf5663dc399da34a6c76bbc72902fd57911242f31ded53f44fcfdca9291d434c74d587b9448532ed5b8ef3b5829d0b77c863bb616798ed708f37789f27e6fcacf330667c75fa4c41860e554c34c61663982ed1e660ab241df241cafcae82fd2128b88360b865a304f315f0938494a825a439b8eb6818e322e91b8582fd87a94385e641c96a8240bce2238470c3c79cb54a2053a03d879e6a526e6131aa49233e6c2812822dd4ae17e92d16e165871126488a3a8111d9b9171375bc3dfa7cb85caa9)
(k 7 11 0x41cb32122bab766a64a4985889858a9297eac48a9ee7796ed530415ef38a8e145c4c4b32951d4924f412bd597ea94838fd3bd664c48a9361fdde3cdc2cd4743c822a16bafd588c325a205facd2743f8f747c440f6e15bb955216f1d454e10a24a5024a51d588a970937609293844fb8ccfa0bf54a83)))))))
(br 113
(br 83
(k 8 16 0x1cef70f14e8fb6a8971067f2bd4a11d73a0e7ba743dde2a513aa9828a0bedcac324240896a0444de282a15fa2c4594149925d4a2bdcac70ba22c973d90a424409e2a54c952bb069829aa07f27d06c306d45de2425debb4c820d332b27d521e2fd444adc250358b3445caf8a8f3889ce39c54a0cbb3cc4d93fa8c760a77af4275057b858a0c3d9c29f66884bcce70e184bbcf15d95e41c505e715475031363de3a57c157a205f2b527e8892115b8bbc60a848972947b819f23cc388b58198e9b16a8299aa915f84899888a91fc671c5f3273860e0409f30979ad493b55112f4cd3c5dec9)
(br 89
(k 8 15 0x7990efb25e8489b799fa61c3cbb19a648f119a670e6b51927f2ee1e9f10b7d9e279878a74a5216bd2d45eb061e264a53547daf4609215ead64eaf45c5e8fd668839075da7c83af56a214b51f2a533452c9f5a94b0964bbc7d83cb949d27d86204789f6b1668829e57a11d3f94a9b0279fd8242a4c61a7ca31ed6af713a474bd3cadc8287cad4fd60842a947ea0a9d2d5860e70f6491d1df155e8b5294fd5db9c38890c259243c7ba1f0541c3e56ed5069828674091ecd4e8889054eb0c3ccd20f50264b3552708f31c2ef0ef4f857bcc9f3dd0f40b34849f217c61e0e713bde678b24c35a8fb22a24e126487f3bdf2b523afd10a879117bb958297)
(br 71
(k 8 14 0x793547520e4b8739c51182adc378f906d2db34bb25d5e5ba643e53a16e9d6a9f6c13243bdce7d8639ee7b15584c1d9a205fa13ae77cac425d5e07b82a0c973c58e5d99272aa41fa988a47e8735b962e715258bc43d8735ba5d8e50c58c9d87bf483b9c96be5050974d9637ebc5864546195f0f0593290670bec3e5150e9414ed1d145fae7608c710761be4a964a945890764915136af294e17d8ef43dce444af04f40a94a92ee0abd)
(k 8 15 0xc9144810da993c419dee41c388f70f4b8fb1468325c7f4bc9f19ac963aa41441c4f2454f328a649766abc13e6d207071ecc966986b112e3091d3c86f1cad523a8fc153a51d624cadc0c99fa1e97838819eed522a20af7619922dac9819cb074f907778b15794620ef7103848797c903829de8ab556eb51f24242dc822cbe56a1bc7f12eef21cc7418af2da3dd0734ad5ca474949c2fd3961e49d92c12463955e2dc72bdd0b3ed035a8a33edce14ae7474f32dcaf82992bd))))
(br 119
(br 77
(br 100
(k 7 13 0x2c4429e66087ca14c120edf9b911222c14e8e2b513f94a8a4ba4e479c21a5609cc613848184af4589022f4812c6a6cd057aa6822a4f915e8158869a9494c2582fd2be24eb5839698985abad2788b543ed6a3f46abe46aad626474a6ad61ef1)
(k 8 13 0x3e485b9c8e9e60b23a93ed3599552956278b3c25c65408f11e6ed43d3a144878f2af4c9c24249fc1c195e635506fb11e505db0f1eef158b34948a57d8a569890c54fd354b72c869bb416467d552e13af969a9475a265bb55062a670bb491bf61ec10ce514b1699ce34e1e4550743cd3052d541887d04208a5969827318215dc28f4247994596a04d54b8309823da5ce7102214b22dd064c5ce731a60e6594b8493aa3ca0b54a243c4b90b41a4e698c13861eed095cb52e699237b9e64c5293b47f87c4488839c4458d96a643ce7949c30932af45e884cad828e885af4c114af91c216ec17c97a21c30962bd889966e07588a8c20df288b053a34c60c4c4f82f6634785a82799217cc549f8f74f869bde3a95a2a4ae43116a9e2b5))
(br 83
(k 8 15 0x2f52334c8e8d57c8bd3562270ad467976f11412c5fa888cd2d612c919a45452aecd54b8bb739a628b09385113556a204d50b29d46d92354cd3f5e239c739e68eaf473aecd30cf58bc470a223de3a6a94778ad4669aa888b548612529f2c920cf469a126a9e2236cd23640ad4b71f2d528ebd418b31be8f24ecf46cd3355e622ef12b298c257619a5ac25112267cb541654afd6499446d6a146812471d5e96e668a55d889902fd2f43fa64b52429392e91b55927716a7ea2a8488f5888abe4fb22a52897ad4c94093b09a98f727e2059309454eb9488e9f30945429592fd8d913444fb6a8fd2d47e96ac9282bb3ade32b1062c5462aacd458995d92d17acd4b867a95a634c28cbb4468a811f2a0c6c75a964acf38a9f2d53856a2f5290b34ba04529fa5ec6caeb5488a759307)
(br 131
(k 7 13 0x7f0febd3349d10ac111b5e9aa669e454cc1878599693a669529718243e128e976e711d5284ca3d7a6ab4ce10514f340a368ea1d46444c14e9aa334a2a22bd3042ee8b09274f94b909106cf3553eb5081424a524d6a102975e99a10e42d0452d45fa3e5aac9)
(k 8 15 0x10929439e167b9e6b517684b4c8e976f108710afd8da2e39e16c913e426362d5026a8a5788d33c53b0f0b15e8b534c7f1fa859e6a3438df10ed521457b9d262bc87bb4c9354f115ebb4c95234ccd304b74e8c119ab726684af45a9824caed2e42434eb3474449ba52acc3d41222849fac912e529e24ec74788e194953848e11db459082052ebd356223e51d3c5153f682591da8e9fa789453ae2a3c553878e14bd1b4761349b99945a866ad5e649cd35d9e213a94c25271aaf18787bad469c24f18e9093f4a935488ad4a09c2909f2a564844e2a7ea22848a92d4a54468a8128252ca46496a879331b2f2163497d9f2d510f5abc42c9fa889115a90f78a745e0fe2f50ea30c95297a60a3c529ce5aa4c3cd534a57a5b926971f258a74769153e4ed356821aafb43c9d588ed3f4d56087dc25c2174d578d24cb3d))))
(br 89
(br 131
(br 78
(k 8 12 0x28e9f92187bac3893f73a367cc140def95a94537ca0a5dfa758eb0b269828f70b2850dea91063f5cedf1be5b9fa4147554a5ddac3162769417d876c3c61d0238c9d1d82909205115ab3c48daa9487ba042a5032d8887bbec3550228a5dda2a27116f2113f25f0695a060acd1fa37cf77d8eb43dce1be2de1eed1023a9f2fd2652e4444dbe56ac106f4446ac3dd62c5fa2dccf16b4716267c75f2226cf265cad3)
(br 106
(k 6 10 0x24e768df4dac4649a621c797ca944da5c48616182eb3e5a61d67106f75b4d2e4fa64438670fe87102930ba394e2972964e3ace7859a644425ca32110e49d3e7130460b7d36b5)
(br 71
(k 7 10 0x289c32f0593490f25c70936e54cb044b8818291b3ed9e5d8f96988dbf4708eb8eb9592a91523dc4dc3cc966889c3ce776ac42052e21440a5c32bdd3652cf7858f76984ba05c2bd17a518b1428c2548f943ceb6488294490984f925e3fb85a6a5)
(k 8 17 0x33c30aa48530441ac47394a39dca990c21f321137115a94152961185524c915334ed589fa14ea92d4df24c6697a97708e1070a66fae52f44bbb4c92ecfd608bd136b5334fd394a916a971fa993b45e9cac19885ba6c58b3c649ce87a641bd525a982971865899a295924ca7ce737039b05da1f6cf5292e1d6849c2655e99a0e2a92960a43c5ebad9213ef70a26097a43d929b1ef0b0ea4b90ea92128a87da46f7454ae399f2e15aca45b99e20cd30f95aa1d461beb52ecc9498b71fa7cb4d05325322ec58a1438492398fe38ad4994fc6c21c7bbed461366f20d5229d766090b2ecdf738cd6487b86967a1c8e9d6212551c64e0ac829f66728dc29f3056a0de0f5053259aa90f75ba163edc2bd0df325524a4799bc9f2427bb7dc227c8acbcc12530938ad52e81))))
(br 77
(k 7 11 0x72a8c97a5c9f0bd939ce47c9964864c7d824fabc4c92b384f169b3c4293a1dce125d9a1625960b7c788b11e6c92f4b5304ee30c4fb24bd304ce2d50e3b4c11dabd4bc3c84a0a3345e8c194a0a67c265634d3e78830652fd26266c44f1878c32f5caf7)
(br 149
(k 6 12 0xd311534e8a7eabc8b9cec3117a890f37cf754a16cd21e4bc9d0ff297ba7e7e9bf090cd265ee34d9e4f852a3dbee109d186992d4bd3055e25cf1878c34f9be8491737dab27)
(br 158
(k 7 12 0x1090e149d06355a74719ef325e0f5da94c3c609aa94b94909537e9e2c9182588cd304669826498e4e30cc9305fa3b47eb0ccf1e2c9548f7324e56987f45c4fbdccf37dc3611826496229489ac5fa3c4b132552324e543cf7698f94154513a4fb54f1938d333c9713ef726edf3c5c25919a27d92a3a1e4a61271)
(k 8 14 0x25ca2bdc47abc578c966986a919272a1ed31416489d6099afd0c17b99e6fb848b95e6fa1e43ca2bdcaf85931304c3335177e8e543da64a53337dc23dc33d6a9f1be93bcc5a9aa60b942bd17698fec91fa9392e3de164f9a70fc29dc7b9ce1fcbd33de63ddca27461aa50b34d27878d31a63d1bd3e26470a3c5293293abce7648f733c222d35aa7c6699ef313260b946787f579cec92268599a3264e3b5a70f3b86199af725caf0a3318fe879be578cd4ec9c1854a40bf47e99a6f89d67aa414acf419928795e72b4c45d4e11f47395ee798cd2f4c16fb84cb61)))))
(br 100
(k 7 14 0xcd1e2af34cb50b56fb845a9a6708ff271a65a9c2144889f2a91e6d31aaf112378bf4999bee1b9852c9ce54245764ef948c52bf44457ae1b099458909a59527899a2d5c2294f92a4cd3c55e2d4fd424f9485be414f9212df93cf49392948ccf8b8af1fe22162df33e132b14a4c8c76a9fa3359e47c549e2af3d9312c4a52523e62282ad5be9b1be31dfa4c4e1908b5848bd30c9d1e63e5aab53864f07)
(k 8 16 0x3e478b3457b1ccf09b76a228490970af4456961fec66989bd964e70b0c2a58e5a91149ce137d7a6988ab1d270df074bce16199c4c96a7097a37ccd385529387bb0cb52f52723ec733cdf4d8cd19e6aad40ceed4d9c2bd17b7b9a67092ec38383554678b3441d9e6aad4478fe8fb0ca5a7e585be93af4769413c67a1fd366fb1e8e07f23d62cd37ccf0ce639be93af434e0ea5b0e568314a34d095a8fd2c58e3dc49e0e9d0de828f2c70f2a561a7c5286a9c284b4d6a49ca3a2e93a26b12a58e26c2cc5d1f147070e1ada8a97b7cc726e8495e63c9d7af31f23e4be9da6aa74769153293aa9618d55a8a91c4424ca5aa6c5066ea9a52e13557ae5)))))))
(br 95
(br 78
(br 97
(k 8 12 0x127166879cf0524e72a0a73be48e89ac6e4e3c493af61e25e0afd1fa7290f37c8fa133f1da49c997ecc4da4c43aa0af115251e62ed424aa91ea1b952e3b46fa3a97bf441a3a19cfef1425662632747c95c15f3130bdad8df40dce0835ec4505759231fb5b7c93f2a761262b113981a1e2cdbe4b2565661f112aa9892654d0a8fc9ddb070a259a0e1fb2f41d2e0d297102af42503338971332741d3e39c5ebf4535aa94a070945dca28e691e25a4d3270fe94c243f5325e8fd94a2e88cc61efb)
(br 87
(k 6 9 0xfd1f6408eb354bd1ec3c1f6ab2ccfe25689a651e132fb3c471be4eb4099c989e27590b3c63a1c67f1ce4ba4dfa41447bf5114c5f2750fe43d7a23d2624df288902e5)
(k 8 15 0x15541409e9f43daafb13e828dafd0b340bbc9593e204b76a9634ae0af91f659c9743ce741d62102fb3e4cf24e4e41c29c0d6ee520e788b306555c4dda42488dfd518286516a9f24e49c7281057899052890f414ba40adc2393181af4e61298ea0408ea94d48189bb423a0e256b340c148388582af44753b83b94d2eb14785a3a3f4bd2de1e848811fd0f24e67102971d64b498c0dda72876cc4df7e8d52ddf243cf9355e23508b4b9ce18c4b5b84d33a3e26424a5c745ba3a5897a444b51e5ca1a68b3a9ac475f21cdda44dca75a3c930ed37e262f5d67e8f9728d58487e9fcf9304eb21eed8eacc830329d5fa6a875bbd7a0d2670627520dda51cbd0d2588f2ed2d4d572cc60e10b392263f6da3b662752261fc9749d6249902e50e558a225e8cf76c3df69b)))
(br 94
(k 8 15 0xaf1db131366721eeb1fac91157d88aa0c4790f0f898ed152fd61887bed5e40c8fc1dd6648879fb130fd54b0caf11611e26eb2d4c922283b96da4115e29cc33ace545873c1459a0e54bb4ef20e94bf53638cfb3b4eb4c9a41fae516a75588e52527f10775851395fa8b1be7da3d5276939106ed045145fa21ddf0f3ac4d9d6c94ccc4728eb247118390714e852d23cac5fa44ceb82c744d88524c598eb42a6e0e23c931564da0e857e857a0449956852d5f6e1)
(br 90
(k 8 12 0x3ec196121a487b0de29935484c14719e2e122238dc284cb4758eb5495e22a8139472977093c52e1a4f11f638cef3ad03094f8a9176779f68121230e7ae31521a4e19ebc5325d0b6cf481a27314c86acc62a204eb1ce788a7409560a589ca27c75ca45bb8c728e725f4d40b543f9ce759de998482ba1c2ccfb40a5c82881779537d9e29f21221efb7188b0fba6c3de25da65c26d13e26c8493143b9606204708854f92e3851f40a2307758870e70920e8db849b355de0da850bb0313688aa5e31d)
(k 8 12 0x26c8713681222ab23a7dbc4c708121e0e38dfa769f611e1365af940c649131c6513252e4fbf48391b31ce31fb293c9b562e51661262cc8f5ba6c43df673aac49df69f7684d2728ebf426e2224e9b3ae0a10e45a2b1378bb55229afb41c719562cc479c6976185f25c575ca5170952fd11e9b89bc1c72bedc2ed58a1431ceb2aa649686d0dafb3bc8e8daed4d95e4544c5deaf1e27c8fb07aef08ef19689b769942be62544aa76a121a69b4f9b532d5))))
(br 113
(br 89
(k 8 15 0x4251d12e25ec326d623e5824cb943ed620a77db0d52d512e13426a6d9210a9f10a83a5cf1619762bc10d2e4cb24c12edc2b51364ec7ea6d823dc7ec3c265ca11f0f6abec87a3ae713584ad47ebc456d2e3f87f27dee8d8f739e1f0561a74a48fd9387bb0d27394d20f44da74739817dabce52d6622bca890ae72224daacb521e2acb57ba2f058e8ab3edc2bd0de2ac908fb3be123ce3a7b9e24ae0a814b94e414fb21e7b88ea9e0a852d57a1f687a3cef0857b9f61e5fa839de9758890bcc25b0f7dc44fd0973dde695a1f0512e82b255221ed51e6b109abee1e41caf3dde7110f743e22f120e4b8978794f21f117bc153acd)
(br 71
(k 8 13 0x30c1865365a75588c364b9454936618bb2655e60a3ad50ab0f6c92e8d225d0206736a9c07a6db49e2af2a46183d57c1461b25324d51d2764c4f388a3a650f388cb42c90ac93f562cd15e1d58e25c82abc2a4cab1669e260935296f914ea691f7ca226abec87bc434a7e5ba3a8ba0e87c15869d2222745798679116ab2a61e31cef6493923a61a624cbf5ce0c4731cac306d87a2a72abc838c71ecf7888a98ab34428f788b85f644c54b346195e3ec7baad0766cfe0abd)
(k 8 14 0x11c1cf055eabc8292e474bd73b0c7797a64b8428dce12e677b8af78a064c909156f15d8f144592cd186325523dce7324f1162ab6688ab9d7a23a78b0d3a3856b31097394849fa88a0a9d6181e62aaf5e9925a87f1866725641e0a834452f0554c93f54b259afb1e22dc4baa4c9728653244b992a9265aa2bc41c14d50aa88b249c95679863b2487abcaa991561e5ce878f60caab4b9deb1668e50f325d5ecd0a940b1c1beb697a1e828d521ea93fb0c7eb053a1aa5ba0ec30b184b0482a5a84b2441d86648e16090f989e31d0f73555629cf63cd6228cf709633abd32cd5a84e9448ea0eb5414c91fa7ba0b4311187a165451d11d7b96f3f828f7839828aa071f0ef2bd563f5ce40d92132ef5acc483a7e47d8e60a5e19a98c3d5e73bed7a9b)))
(br 89
(br 131
(br 78
(k 7 12 0x51354b53623c8b721693c158241499698855ebac5e832af5ce28ce737c6f90f3fb3cde1bc8f0fee569837d02c116e6f4b8f21a56a9b256879fa3e43e52efd13e4789b6f86949d2f05608eb1f6f70fd73a0adf0b734ab28ec3d1b76b0c485628e8b71e6971e6879aafb8889cc3c58d2f2d1ee87bedda3ec4792ef32a21bcd5799ee7f2924e53fa8bb60acd)
(k 8 12 0xc30fd1b5624dd52e50f98e962192737e86f0619952e82b0432ac5da850f239827e5ebb3b5321de9b0aa82bac3249b3fc742a8c34bbb55260b544b804aed4b994c940840a5d0a192d553443dd67b87f79c44fd1924d821d4cff050aa155065546a9752eed54b343350a38446d9a8507f3850287518a7499311a5321ce1847f24cca85264609ee3fa0536bd25e4451d329c21a51d4244fb84bd9488713270a7e361a4c12268730c9e8c136c24778690ae544ff534bb34778eb27e6d4f92f174f71927f4b94e5eb850221c75a124851d3ca7c325e6758799decd47490c250297109c3a65aab5))
(br 125
(br 77
(k 7 12 0x1527518672a146fb544393234daa55909648eab50ee7b8653250212e6d194673246fb55520fe795a90acd06d408af3990e3396a3bcf749ce7429aabd0c130cd27b8c1354bd9895e6f8571dd9e2c4bd0ce87bb4799ef053559a335053cce53547533e129d)
(k 8 15 0x25c3c662af0e66a96a4ec2454d3a58992cd12e5e8b54ca2ee11317b888a5e1e4c47ebc55e43ce53f4d5848e52f5c23ccc93546a9524ec3cf7669945e90a2acd52c4bd385261b5092153e212b5354bd4c86f16b0919e49e12af0d587b353a21c58cc46a96a4153a6925a4e9fb090ea2656a1d57ae112e28d6a4290b24c415bed54eb34ee44c578ed6197a692220ba9d3f4ed6190e5ecc433d3a5ac243a96a5eb8442870a5d6a4b4793dd62454969ef11355522a4ed2f5054eb34cb6116a182b50d2bd394a9578e71f32720af73943c4ca88c3d864a4e50da40ad430d6a51e0a72a76121b4bd212559e272a65c20cab12f454c44195dec93b4e110244d3af166cf487a4e4d47897b272a4e53f55e24e9d2d4e535612132b52f48f15ecf37dc243ccf24e78abc9bbdc4b9ee58cd58ba3ca99634ee227ea2a70b7d9b2b))
(k 7 12 0x23a3043945502b517a385095a9e2a31fa6a962579e2930b5578c970a129916a4759a2d6129d13f2bd522129928c67c456a769613b4e11ef115e962304bd21eaf4e854b5487bb425d0987ac4e12f458b259a650ca325aa7e89721eb1668c11dacd445094e89bc3c8e9eeab42c4090ac95e84ccdc6497aab454f13556a9b)))
(br 119
(k 8 13 0x2dcf14540d255c45d6222d53250e0ab2ecba81709e2b53f4ed0e757a3a6496a326223ecb570af4768739630925e769ce64d851e2745aac47eb2636194b56a88da65e2cd08f2ad820cac91ceb76a9fa1ce4bb5489bf42c91343ddac14e836a64653c4d525c788da21eed4eadc204ed32828bb5aa39c594eac59a163090ab8886d4cb4ccd156c919af12567993123e6d4f49d889e2d55a855c3c4c616838d34a61eed11e3ed0f34d23899518e8fb20ed30af9ba530f98bf4b524e60a1e5786acc529699c21e6692cb313855642cab3856b152624c62a7599214f55bce4e2ac4dde71f1fd0b878546471d7bc457a9b)
(k 8 14 0x4f9329b09963878bb50512eb1428811ca6d0f71fd061553e72aa5aac333c34b243f9ca4086aaad3626483bb4f90f933a132b0aa3c505ad86f415da8320a3de7684a629f242174f9356123b662e561a742b9aa0d2a96496d4099e1465d7093ab529a9fa5e2a4c911f45a6e262b234b248fa4ef33955e49c3db95861fa93b0c549caaf106548ed4e96a9b988df11e79214565fa54e4294a4f0770af441dda30d32708ab2d428a74bd35431986498af30d326a99e563b47ba0e9d06f33d3a414ed3c532c71aab50c740d07769514ae0a4fe2270af43690a28d113296a6aac5062ac9aac4789aa991aa88aa592cd)))))))
(br 68
(br 158
(br 119
(br 90
(br 136
(k 7 13 0x256b7a365dc24a29314d8a70ce699e68d9cf392628faedfe2a72b0e65eaee13151362cc59abc9b799212be1e9cbb426e0e46dfe26c4088d4197aff9c9451153564a1ed52867895249a1e98a4626e873c48dbfcf72a5961d74121ce706d3495e350825e9aa354f3409f54e32ca926e7fc84c926e47dee4de1ebd4d879d4d453dc2ee831b27737354f109d38897429966a9be5dc3d671d)
(k 8 12 0x9a9330f324438b74d95726e7e739763562627ecb19e5da8c9a8cb2fd02d57fc744d8e72ae8dd0531838cd2951309b798cd8dc3e42ed1fe3fcd21f73526941669024847890f348ff66cd4838bb335ff4146899504813cc46a8321529413ec40a82f346cb8a62ff5e92f51c9893534e569cbec6991b22f4741bfc9a9e275ab30f136205416694af36a8af354878bd2c737a0a430709ad0c5947e822ee62ff1966abc63b150a7a697a294136c1acaf62a0698da5e28d773110f21e9b5eb05219a89b2bea3a0ca192159bcc609218dc3dda47c5394a43d324bc5b79c6c658818abfc4c4ed87a5665913798b75d932aba094d1c49f859aae1f2128632d4355847e9a81a99171cf438dd063b09))
(br 106
(k 8 12 0xc90a559c3c528eb2cc7f34c2464ebf89889878a759ab3122bf87cc45061e46c489be3ec3cf778c7454891cc54a48c78c4d4e4d82961eb7152cd5989b1224d9fe9d5f92715646e6b31608c0c4c8ba4e5062644e3666cd592fd1fa3f5561ce1e788eb0548fe6132a9566214ff5f87da9c2a47da9e62511363ec9b33a37415e8469414d6629b0fb3cd671360c542a9133ac4c56e8d1228e9965f9f6f14e89b1394d99419d368d609fe1a69b2831d44cff5e889b7d1b0918e8a789aac75acd9311)
(br 82
(k 8 13 0x1bf0f242fb39c8390f0cafb90bb453442d049d289c2488d3092bd768a7106b30cb4191b0f13e46d76e766c248382156683878cb2422f4cb17a65a1683093e5562dc8daedcf1d26e2f42bccacb7d9072ccbd1771b739093cc3cd5e51b2c348eebb558f938466952b72ed1a5044c88179aeda715131ac9510990f4599466b31b4830a9c87ac2cb469370a2af11e45c8366c3c166cb488af87aace734ca9a361a71b53aee82fd10a8389d9763a46d170a3510d244d1b30d05fac9)
(br 138
(k 7 10 0x54be4e106d4b87320d6e505769916e4783cd1eaf46cbb4ca348886b10f578c48122e43aa51a26253a64811959afd17e69a365797608b311395f8ff4dc44e1be87f23e3f85426df7371363361e8e9ce8f14e5fc6c0bb7d848c11230914aae821beaf2dcab2125584bbccb71e66099d5e83a6c425ce5057e9191137caf7da9d1abd)
(k 8 12 0x16e44c446e29cb05da8d242848f32bc79a8d1a4e4f91929d0fa40bb5fa5d45ba0ef9192fd668bf4743de3a9cc457a650ca848c121e88bc4488cb22b24229110993ed7f314e86d4c42bd7e0f5094d955828d7e8f111a43d962dd4e99669411668da6446d664eb0470c74878a7708872cc9d84c457b350f78e93516f212ad82282a922227c8b9eeab48b2499425fa1e24f89f474ed48acc195417c889be5e243e3ab7668ff0fa46e8237e1f1d26a8880f711becd4a205159a3c25d223991d47d36aba0c257a85)))))
(br 101
(br 125
(br 126
(k 7 11 0xc737c798ab37e67151e65795172a1f172662adbe8197e394cd6393e4540adbf3731c6f93b110a79fc5d5f2342444e6a157091ef41829da6a99a4ed3545c4f9cb057084e9ee72a44e11c24e51aaf30592166df1570f2723de829891770abd4b27)
(k 8 15 0x44c878a563a0f3121e244ff7889123ea77bc4487a82166833cc9aa44548339555f0f7c8a519440ad612cd23e31c528a749ee2af0af59453c9e2f3927e420f346994a1ad4d588bb4879c232662091ad626ed13b350a731b2429e4ea53e50722e2bd3a8997ee19089d3844d425d5ee14ec9e12e528a819518b89abdc54b950916f55e6681b84f38f9fe14ef30f34087172d84798f35a9ca09f26abd133fd035108d57a124fb044694a37d3b411ca192a7304ab0c926abd3a3949f52952e193c1482a228b89cc4c91b7c91abc72c5c52bfe86414d531cf108fcc5e2b518e505f2cd0a96395ea521e43df27984856af32955eff9a8c109a187354cad5050c91a5315a8c766a347f95e6388d50556a50c79f8c912e51d8de272b564f15))
(br 143
(k 8 13 0xcec7304af2740c6a922aaf7ca221aaf90b77cb0d093cd070f1317c8c73fcaf8a93114af93cdaa0da8d05ba1682a5355daab1f23b5324eafcae8e18a907728632a26aa448d7cb2499887abcc18a8673347f8814d63b117b8a721ef7425ca49c938d581c748ea0ea5c44a0a3a55c25dab523a4e8854c84cc0dda43c9fc44318f34e61e235712060654a263ccf71ee57cfe231d5a8ff3251111b1d8a8f31ef11455030a3cfe26f922aff6abc45994626cc31137c8af7b9e28d102e5549924d4474f35783fbdd5670a3447902e5608a723a4188d0ad8264bdc5396e55bcc48cd216cbf3ebc47fa065bb853a2dc2be1e474c6b5911474af64bdc4d863455fe0fb0f899ee5463af10638e97b2e29aa6e4e87a263c44d49b2757bcc4c927a8b956a0c46121e18e4e534f95b9368129aa91f281b854b05)
(br 137
(br 89
(k 6 9 0x1cb0515e15f05938b54249d2ae1ef309d4ba1e6494a33d172950f55bf42a4a5334d587be43f56e414fd334d587927275bef1)
(k 8 14 0x3c48b8af5396c3f93f578f3638f16f99f2319e3f923638f357aac2d8674d8e5709226199a97115475e27c9da2ad033e5cabf18e788e11825054ac73fd561569d264a5056c95789d234992948794a43d9af35b86fbc4e54248ac3c67a7e2961e88bcd6a6b13a3f44dc155e275055b8fd2657e1dafd60923414f11fb0f474910f640b95520ed3f4ceaf52909454d510a3fe22575aaf123a90b956a1ca7c8d578a6c8d18782bf4e1649f45b8af528fd3949d5f8f34745587d469324854af98788791aa525ca09c26faa476b060a3548eb35151057e9aaa9788a71324694aaf3047e95eab64a3c728c749c2a5f30f4691d3b42be8287bcc87b95564d4a9274d55f8538b754b55e22ac9d3959240c9090f8ebc5094456b31))
(k 7 11 0x21270a747f9aa66a2a72aa4459e661a46a524e22d6e485094467eb5152335154b8c31531d9192314ac3828e13b47cb957e12e3fa9d9219ea545479c24c90f39fc44ff5a9f47e87caa4bf325aa3ccf93254a2a5ca0daed23ae52a56b3113a6a9ca19b373547991d7ca0e1e3846fa750f1da70a960a24442a959230c415ef2719a849fd6ab3))))
(br 125
(br 83
(br 136
(k 7 11 0xff0d2a2b244d9357092340d865f8a9324c77ea7430e8a42bb426297a76f73c5861bebf22e9db0c89bc53a2768d1f2913fc48cc592d5206386564d59210546abce179af4699be37c6fce4ce226af3fc69799811464ed144d9ff311f592b5)
(br 126
(k 6 8 0x15f1334c898913c53abf0994d94a11aa55055ec711a5991757922cd0d59399a2467254517828ab15f413362a45ce137d2f3c626c9)
(k 8 12 0x7fa0b5454852c1d9a18d1f6a8e526663a8a9c8712a64ed589cc4648e11a6ed2a69a9db13798a50bf7f9535e9f2e5839bf2124e3865e3fcc70f9348fe2965f2b668d312761a74b51fe3865ebd72c24519c2384a88c970b7c7ba8a89b54a2bce3e5444e586f74cca8b8503918f91eea88f98fc1c69b845f8e12f4f964b7c204f929592282af5ebcc7c8ff1c6a2a08396a2a0b0c64afd22d593c142359a5a95f1925eb960e1fe1fec957a945348164ad41c5fe4ba4e3fd4531c8f57af5e62646498ea527252ad5051219fa122355e45af5be788df0df3fa2637ec6670c77c8c93fde239d3598cfc3494a1fd92669528b1466397e5eb94b0a622d6f9b892b2444c4d2c92a6c6175312adcb2714a45d1f6197e5ab4dab15)))
(br 89
(br 137
(k 6 9 0x1f2d50676a9fc3957e971da7c9393949d5fb4c829824bdca3b5fa0f64ec9c88c5cf179abc25ced79915609e232472cd4ed7e9153f5ab0f09d5f99e3cdaa4157a528912f4a0b559adf)
(k 8 18 0x19aa915e45d9afd0a34bd5ed31358891f37e0ae12d68a89f6f89f4860e879e72722a416a23ccf19a917485a63dd21425c20e54ec24f91be559e715354f1938853348aa94e1415097ed24728fd8a8c397a464ce0a324fd35498c3e2e1c26fc151743cf94548aa1ed53c64e49c76c84cd3e4669529a9fa69a8a559e214aab3c4799e2d593c54e124e70a6a7ec2457907709fa84a7305a48d51ca41d9b211ce7c9bf1522a9d91f37c9f3ce4f0513a9388166bf49ac4447cdf828bd88b866e4d26e20afd3b50a2933530c9b9c284a23054e93704f9bc15113c4ed5a876c8461c44df2b298c557a065acd2493a1ec36a84ec3caac8517193152d509669c48892e73883c150922efd335ee20ea90f39bcd4d319afd87891a42e13f5156f88725d0f1fc7094a9f1055e99adf3c64e83))
(k 7 11 0xe50df5ec550538472c25350ab3062ad510325f33939c2fd021b1d22709115e8bd20aff549861da671fee55a8bd1dae521e8abf45e96a3f4e31157d6c9c95e304c92460a8a9055e9da156c90fa21556c1728c91fa388fe9122daa3b4df20ad53c52f4456b13)))
(br 95
(br 137
(br 126
(k 7 10 0x671fc850ab7c8df176184daa74690a54447cd5cac908f0b741a349ab55da4c4d5415cac10df3b50a728ed70a62444df0ca11b851aa920a5951124688c15be122a72650542449e6a82d05f2282f90b73e52305445e29d)
(k 8 15 0x139135759e31111b759e3150e213588adc4e87d8ac1ca08ab4466b09758e17faf46f91d8da12204a2adcdf14e55a8a57c6c8da8b11758b725c236e111a723ae22a906723dd6c12651a4ac8dc743990740966eb13226cda408fa88bc56a4cd1b30441a3adf2bca885d488b7204b3608cf39e22eb13241c512456ef93fc445be1a50a8e9395b932f14ec14a2a22aa9414460a41c88c153520a888f18ea1552194258e6ab073428ca82adcaf60882cac78c7478a5e83c3d6aed152908a93851e13626c7b53af49d07d8290a7c9daa91021371d38a42b5838eb40c4e51d3696b0560b944d9fe2dd3a4cd1b3049cc9e0a98898bfd0572850d6b1d7687d2569b1053ea64912064ac918293921f6d8ea753178846a9c2de1e506061c53132422b1b41938b743d032832778a75f2d5))
(k 8 13 0x10b113842ddce0e254a04ff75c544e5927c841b8552fd02063aa911665a28a0aa4c14250aed14e26ceb4284e55175a3a49d1b11e07106fd70aa51a49c41c6c59a3a8d952eb2457a0c38db9cac9023246fc76a2a0be4a890f959278e9824fe22eb4ec148e9fa5264e30c9191f5060b272edf27f97ad511d769763857a2f5051ff1723aed548d50ce7d10a554e282af4910fd48b254ee52621531d485fe186ff2065b9865993f37d371d738c123a40c5438902e50215e902514818ac448e93aa08a71c50249d8288c15d62631123eeb2daa190293c7440c25dab5))
(br 90
(k 6 10 0x17a679829bc743552e1c443b4d1b75c542f4a6a05e67b9cf0912e39ca929cd3759ef1123a4d94a14a8126dee294c344dce888d50de711a6811bec1445d7050fe5055250e224dd3666a12ed)
(k 8 17 0x3348e9be769fa651dae519ad523a7e97a33484af50a2f62a136bd7291d186769c5aa2945b94a72a2a7ecdc505db1b1e67c9ca7ea747e96ed541c3c42873529ca4ea2a5d9fa2ecbd3b511305aae726208f1ec26822162a295ca5e853be441c45156ab4c7c89b3857a7e8fd14ef93854a29f210f753c74fd728973ad113e5aac924e7584ba75863ac3db0ea23e4a4bac44d3b515c44ea2e3e8fea53b50219e9d26475a4ebd1da49da6a505293b2b474d534e1e295fa2c69dcdc3fdbe4e3b46a90aeb8d946820fae53b4154b76186323d4ea50ed47af4539069d488f71db0f13a9fbae2237c34a64ed0714d9bc389ee2f5dac360864b9446da628d927ca94c11027e95245eba33c8ec9df272a75c305))))))
(br 113
(br 126
(br 94
(k 7 12 0xf6a92ac9b0bf2dd3a2bd0f558bf26c8aa1eab2ec2462606b558797e73abe826f0a521eff558a3aac38a1687b9d5e1a438abc675fa2c21c4513b0f4684688aaf30aa57382ccceaf5fa644ea365d95e4fcef558e50fee12bd7e545550e2af1944394a57c6c7973a9c638c715599abd2b8aa0e81a22194bf12797a6a8aabe1efb)
(br 82
(k 7 12 0x1eefb15d3c9561ce8b424a72659aaf282918ab0c251235aab726e0eb0b44de2524a0cdc99739961964cabe1e23c9babc9f7d9ca53b1c1848394f230fb0946801adcaf424875581ed048d2124251b30994424cab69323e945ce0c2a722a9943c7d2a49ba2de2bb)
(k 8 14 0x75133888af3eb049b97629c8a9ca87aaa7d898c729c5d945789f55e1553eb1c328c253afdc2194a32645551d3a946450e62ac55996828e8f3534c6c551d22d243a9414c9b4114559766514755848878af12d55333505fc44fae560a342adf20915fbe4e1109469c28ea2355328774dc63a9e84c8c20d830f29c45bc4fb06f3995e43d1d29d0e21c33abd32bf9a83390ebf0af8891acb72a747d98e1c2c729d1a4550f0ea368f11e2759aabd3259a3acd0a98789f0da8d2a5ce558e75991304b55a756e7d832a1c7d03ec4d095b93e4c9569d5f90910ea309748a264daac4dadc48d6e5d909598f724e87a1caa949a091691558a45d90955a3582d5)))
(br 142
(k 8 13 0x38b249d1823be2243c88982ff2dc87a8253bbe2abd21e2ade6234ab29c9a9f2bf4e8ab25c918f745d568d2fd8213acb43d072f4ff28c4db0592e517a25cbb2f5fe799562ac558ab5b9df117bb54614ca12523ba89cb9cab324f38a891a3535354558223fdaac9729033e45da9ab746d0f3cde2a5182a58a541c9b7b899b042bd8283d2d0f2869ab55fe4e4518a32be7254ca317b996a89726d3550d82aabfc24e722dcbd6a95687bbe2a334ef08d87a163ab2c34adde21fe52e0eaa96f4d08226f6d658655bce5f2b5)
(br 138
(k 8 14 0xf1324878c97d96ad51ca528750ff3ec92a51fe1ff715a895ad4a52dcbb0eb5499386ba7d0fa609924dcc9304c3b685f91164a9c87aa4a32ac7d86155b04b76a8b741c579964d4c9ba9742eca2d5528cb50432cc92ec9aaaa647392139d92c1294879de5db556a8d11b9a90b50457c3dde0991f55e59c3de64e45a932c915f414d42ce1e73939146c953b55f6cd1ce87a2216eb52230f858bf2de0639c85c3cbf16b07444e50a71fd6a4697ed5324ab10f8b87f5a89925ee72ac9cad55ec17f84d8a77f98ec92663fe2eaa9552cc28aae830f798833fc83b9cbf206889e6a715750d820eeff47c9aa832779abdf6bd)
(k 8 14 0x2d4e122e7d90311eff0af93bccca23457a64a70f34c9ce106cb5ac259b351926196e49d458385068b27898b528abf17f4d8d8779ef273fc7f91b7bc3c9cac626a7cdb59213af7aa97745888bf12ea097e5aa74559f25d9e65fa348f947bebec3fc59958cb8793e5da361770f3dde7350fa2fc59904b74e8296094a5d8fb6684fb0c5f9cebb2dd0f2ad1a3fcb89f2831fe7dc3cbb5ad3612d50e250cbb32d4a3ec3ec972aca29d08253ad4bb6a887946ff3ccfb0c128dfe7b89d83b2449de623457c3dfe3fe0ebd9093512744cc96a8e29cdb42fc6aad6268487d32cc783d748da0e24f0941d6b4d7c87d186579569d0caa915e21eaf196bf5488baad82848630c6f761a341c4da26cfa2ac539fc9b1f53a15d5d8f761a9d1ac915e41d4e2fcab1e6a7355fe61af622e5))))
(br 119
(br 106
(br 126
(k 7 10 0x1411e22faa97db3455a4689853aace78d8a737d157885492f5b1beab87adc7987baac55b4c5ba5d36c119a8e87da5d3646c4da5d4e69af42ad1d439fe4c8ab0fe4baf49922d363ec2dd7b413c4a719522bf)
(k 8 13 0xf7193272822fd3a5a89d1f5925b4915ed142baf74dbb50f09b4e84ba1e78b34c95988d226f126b0f3b56e1da9924e7f94589a757e12b91a730b19266c6c9ca8b1130221ca72ac9da294776abb1304eace6b0f5abe49b9ee2d60e17f1b1925768291bdc5f9670f888872cd4d2dd130bf5abfc4e89aa94a9598ab65c3de31d20e4ce1e0eb54adc2a5f6cd5987d5f8b6a8c798b72accaed1a65fa358243c54aba1840e86912946da8d2923ed11958cb879f439c9cbed363ed4aed1397da1e3ec288b30b4d50f9f87545a36cd26641d0fb18a72fe363c5370a99bd0f0743e7f1d5a89720e41e82b31073ee7e60a4e3f9d64ad393cda69b0833fe7e8da9d7b15))
(br 138
(k 8 14 0xff222af149a086f9a8b71f61ce7daccca750b097ecb5786727d368d76b048784d4ad5e0fb0f5b8e734c78a1eb35da947f8fa10fa0b04990d47126e5dc4539469474e42be7337212ab46ca5768ff05fdc67288cdcab3c63ab52823ecea45c79bec51529377085861e73a3d1b4c87d8eb6113776ce439a656acd0a95f8cd538d343c9bbec4b9825a96e39cfb9ba6c1c4357eafce63f4235f6f32d4bb265fe4e4fd41d1b25625de653bec2889759c3cbb0515050f4db4d1e1be1a582452d4799c48f234878b7a096a3ec8eda4b521f41c28d473a6e26caf7d897122b70e648b04af23e826993556bd)
(br 126
(k 8 13 0x17e7511a1a691be4ca9d30541091be522cd0ab9b88f286b3268f31a42fe2684d044b8f3adc44cabd1362fc6a26c75769113c51d0f9489a60757e1448d65982451e260a127d8992acb75f9953a3c4556159a0e6fb0bb29d5e7f8af1a72b4d90e5063a26c4cdbe1e655ecd4698a0aae1219eab1be57bec59bc459b4e261cca0acccb2acbd4dcbb8788d1daab17a57976a703f9861e69a5e769e6b38d8cb0bdceab647c3c2f636e71965daac599769abc63aa5)
(k 8 12 0x11b09b10d348d97630853995e620a6443d663a89b5ab04849f60f44d5a90914b87c2cf332c445294b2c246c8c659465d96e4ad395ac2c3296a789f7137c9473250f1e693a362d4a3b2e163c61ef914a5991e4e9f7099ab347c89d14ebd9a8659745b892f11374d528bac1d371665b9970f3fc7c97e3fd463e4695b96d1fe3565bc44d8659c8ab4de1e2a4b732cbd8d9ff115ac74a490b908512228d4e939242cd27217612bd10626e56484ab79922c1328fb272bd17eab334ea17f092167ca129d0eacd2f66a2dc32e42fb2acd317aa0c254a2970913a7ca1283a0c89a361ce42888595834152e132b1be5862e4fd6d4ae168da0f391073e67288c756aed))))
(br 101
(br 90
(k 8 13 0x41c753c48790f398f91323ac7de335186555358494d26aa6c6d334247b9355bc3df243d1378b5488864a3464b547d78c541ee7e5563e0434d137b6ce5114d48991fa5bfd437c87f2ac3e935388c1bfd0b6aa731f78c744d5f614ea53dc8bb26424d4a714e57bde2247c4d875ae9f4a69136aa35f22a3072daf940e3ae522a51eca4feba26dca528718e90b3951310b95a34a1913ab885c568e49cf742e561dc286acad1d394729394760621d3785a2e7ba131f1f23051d4e50926ee5398594e91b19b3f49dab07b6883c54839f67515e2bdf283ce43991b42682919e32b1f2a58f74da46579567db949a1456d2f715424fb13595a3a72c4c8f91f93c44668df2268adb5363551b274595b9090d5397231193c1c939094753a1c63621cb72fdaa4751b78c2eaaed)
(br 106
(k 7 14 0x474f92644eaaca513648bf48996e3e5525297e31c41adc9b25c369f28aaa4bf14d048496e122a918641d6e838784ba74a93f5f63b4f70c77dbf41ac8726cfd6391f5b92e9d558c32dc43b94995f9447b9f628c998a8f3548a51f6cd7c87db1c76afca57ea3424e55c45ee1b497235f28ab248a866adcab8f8c3548a70ed4eafcff31c5b98655aa626f1)
(k 8 13 0xeafb0fa4547d6396e1d52344488c4d5ea912308d79c4e6a9d20e1d57e17e7511d3aa2b1f5580aaaf46c541f62a245fa619c2751b5f60d3212b2909e23dd0930a5f9f6fd3c48b354ebb40ea89a358e44c7c9077e9d4094c779c561e21ea29fa75018a3533157d93a40d0f2de5b9d5e2cd0c77d88d2ae3a8484cbcc46bee2a0f99bc7c90c8c2728d909432662afb76861059dd60f0f07d598e121ef357bec4246a3e4ed045769f38589aadfaa520e27c9d2a4af8785d1faaf0eaa95f9034249b97e15e4eed43cf9558558fd76b0420f2170a743195244c797e9c2a57d8fd31c7b9135493a60c3c99986bf00a54a9c5498e8790360aac5487d8992715eed1571cd4b4d908e1226af7e8af4d62afb468a515e529cc8fa2643c7d7ca2a8ea3cab061d35f61ef1f88a3a83a7592e5)))
(br 95
(br 137
(br 126
(k 7 11 0x67368faa72cc26a992569b12eaf24e57aadda2bcfb26a4b936ed72b0450430a9cfb46aa4289474ad3915f20cab76d54ca49c2288729ced264caf99a8630fe2450e5114e992349796f7caadaa2bc47a1caaaadca9d2da245aa6456d3c895d048ea1f353541db37c887b87b94ca3eca722c458a3cd5f699b94458f24e95eed122539524e9aadf266aabd)
(k 8 14 0x4bc7cadc4e9558dc44c12b24cc5432907386221bf03236ff8a9f6bd0c7222df7d95d2aa859371d78829eaa64a3449c3aaea745a8b53e8afabb274ed15f2d521225e3dad43da9ce1325174260e5948e8f93fd52649ec618ea8f26e2bdfebd888c90af7fa071d266aeaab11608bd16a4ebfc234fa2aa9bad4abb6be51513b1d6ab94456562ad0672878cbc39c44b1b7c2666f075a85f4df88d54b08675a9329acad1d3953a28ab70b739ad488aacaf2122dd0b959558ea6a9d2aa51e6e39a062dd56751363ad5657b9582156938b76fb044cd364452b1d64e1050b6fad43990b6f8b719c235f2e593a75aaed))
(br 131
(k 8 12 0x7fc44758eb7faf48899d13b111864d9be4ebe4c15ac745d9156f96d12e5da64b521254e3621e632ee4f4d7ca3ad50bd5993a4551d45cfb54838c449d0e63d9034d9831d3e48882184976d55a854a34bd16a1373b17d7a4e9c47c8fa34d3a26d7a8eb554ee5028995f20e641b845bb049d4690337c4d94e63b84ff5e87ca9cfb7284fa7441a64bd1ce7f9f28ea9daafd13623cd51cc354ca728fab36083f4cb37212729c2c75e8992f48eadc9f1d619cd54da3a61a9c2f53643b953a0d29d35441b0c730e64e937534f273a6d6aed)
(k 7 10 0x4d4c14544694d72a2a76b54df1c21670b4be4e8abf4768bd43d0b7e96a2ac5593d3945daa4bc8ab04e51c2489cafd01b8486555a2ad5ad97c4457a728e70a2e53e4bd445aa2648ab54c1395da216bd21287b54ed3844e92b5ec45fa7117a6f84f85a97b27729bf092ba0d57b156a86aaf4a9275faa7)))
(br 125
(br 83
(k 8 15 0x15e9944464823e0ef9a29079cb3449e262943e64ec32d49ab343fde6bd2461211f61bdc7caba9a9534588846b1de2d518e5e8a524ed5186bd289450a228e2e2ce0f4d0be2bcaaa5de6bd908c72ab1312164c1df2e50d547e0e898c71e69d334bd2d64226cc32870388bb44d5e61c4f3648145ca64b54dfae88d08d6ab1c33a6eb5768c71528f0e22352e3fcc749d5ef312e639cad5286df5e88b4e5072869a93f9395eed1aadf66c549a9418992b15ea5668f344479aa49f638af1aadf19e10ed56fa0c5798e84bcc63b957afd)
(k 7 13 0x1110fa45d0737d7b151f223d924e860abd0743d7ae527243c6f99f457c9078aa12cd0bd1ce88c2ce15799e83871385217b92f9a85ac44a3305a6ed0c14f8cd3b4e51f266927a68fb0f4ba2e09784af5ce898f913ac12f5bed520e51484a22cf4e8a944d9a8a88395e6f9944898589b3d4a739ca33c73a6eaf1ca73a5c328972acea95b7cb78df4be6f0f5e860b9c84a2adf0e637d9b0f2fa5ec4daafd))
(k 8 11 0x2449d05e996aa1933952c7464c542468a43d9a37d7a4bcf91bf0f1759791ee752bf46189d5e88f2aac173bb45e8fd1f61e17a8f738fd2f5a6574c12a2a764b9426e3a0e24dc75117591b0fae52225b6731d7c932071222c132cdc20a746fc6ccf76ad4534e53b6121fcb725e759e672a5e1e1094bb047ea64a52a5ce2945ebac52be45eb95a628acd27429dca8491b424d38abac5388eb7d3685bb56a535151cb1d44592d5)))))))
(br 113
(br 114
(br 126
(k 7 10 0x194a323ab70a383a2648cbf88a1e8d1968790f618b71aa6321c1c6d2755f9f69d021e22c34b8f908a27cea2ec457e7d91350431b0c6183391448cdd7e799771146aa48e827d97073dcaf9185b2bcc320c1452e798f20a2a0a5c7994b2e1ea5)
(k 8 13 0xb514ab72a52108d5494a8e8bb16e615a974a087d9e6a51e67daa62a9082ec25920c2bf05d65ad4aeb25f36110324efb5e8ff3cd922f4ff32443e067fa87758e8a915d6491b9d7c9c4878f72fcf94e9f62bd7a43cfb0ff8aa951a328ff2eca52cc87c749b648b717a8493738abeff3ec898aa9a6daf95ab547f9aa3fc51becc9468799069b15e6aa44355f643e825fa34b78a88d40cf71ee32e0e79d4483adc838bf2d5ff438eb0429c9b6497a5793e5b8bf29c9195e7b9fe5fb044b9162fd22c927d1a1970f1917cafc49d86c94e87ba5c61c3cbd24e28a7b7f91749e06bf11a3a97a2deff3dc2d1365e8f75d38b255311))
(br 126
(br 82
(k 7 11 0x19660c74a93e4bb107a793e778b716ea731c6395e93b2d1b2320e5388f63bec2c90661853c8d766398218661304c78eb9c1b57627c8f2a58ef11823c45486d61a3cbe0a2ae9868f8982ca3d067781f916c71828f2bc819526195e9f15e2e2af288c27086160a5d970f)
(k 8 14 0x9b6090754a349d1e20915fa0e8d58891a34fb2fe222a652751541957e2c4b796f58afc3ab1d1af91f22fc4c861a644bd0f5fb8470c45528d328609627da7418824b06235d049d228d8884ba6c4fb2c6592e3dafcb77088d2bd6278aa45f91324552f93ad54b08ea7084c89122936c113e8788b2bd7e33478b2c188c2bfa08670cf0f29687887c2e827fafdc2a946c543eca25c6aa418c32ecb70fe60afd220da970e759b04cd14e36aecf912219d091bd5e2bcb327d2e27cb98de6d5dafd3209f87a0c51487dc4b2282a727cda60b9caa9321e9165544894189a4f712c89107a9908b4f9325136afd6218c488f30c69913ebf43c635d1651ad5))
(br 106
(k 8 12 0x29c8da0eef2ba2748d9995593bfca2a1e5895d64bdc64a8646a165b8ff3cc5bc450b44d1bbe899b69553045a91ec932d0f15e29cbb5f9713056a2d4b8a9c9164bfc5299260962f3094d6eba2c6e28fbee9b0913e878992fe1614a5ec3d1d2edfe1328f282cb798b328c48a9c9f7d8aeab31d0d23085ec74e287bfc3889f5f94efb5ac5412f3d3ce4649c7112e4ae4e9ea657e3bcf706f93a448d29592574b69a44f985291092889f30d356af9)
(k 8 13 0x5eca47d8c97b8fb39cc93ac44a68adac6123dcaf39e233d16253c913dc2c962a297675889e246c8589b21e7daa4ca1df2320e9bbecc9a2c457a32d1b1de485623fd3b45e0e5ba821b465b25822c5f3095acb42a8ea3cd4d43d4a7091b3dc26c9787bc4a1c0c58a067fbe42de0e59b056b1d2e246847b852915f1130d5211157bcc4ae22fb4c9294b4c314ebb1fe3cd8e5d96e1f687984f1ba9247f976789e625d96991c25061e4744ad1e658c6bac15289f20632dff610b2909438ea52c15a851cbcb0c6c5dbfc39ec22ec1c3dbed0f046c1d0f7785d42de229df6991322bdde2bcff2fdf7110ff738b539cef878af21e8f7db04579669398e56de21535b15ea77dbcd7b15))))
(br 101
(br 90
(k 8 13 0xea52c541934d6a9fe94896c3cc91aa85c74ff88bdc275922944dbfc4de0e4ddfe879f6d58a91d136d52750f2368aa5a6d25a8aaa622ef22a2be85c85293dc4b95f0f6a8a687f3bc4e9464bb550318d74ab90f4eddf2113640d9d89aa63af10e646e567887fb2464985878a33c97420cc97fa1e8dc465a1de9b2c4b59743bdfe8dc463a3c44b944879841a48218877cacc3456abe48e90749d3ab6a6e0a64dc450310e4853a8dc1dee325297d94b0d4a2807949110d3136ad751d4b5f2e5)
(br 114
(k 8 12 0x2bc4b91e3ed8e8d0d22ce0e44d270971e6e183adcaf878d51c3072bdf64440f3075bbb47511328a5288bf57e9d1077e893c4c6ac1e4641c970515b87741d1a6915b5d481bf56e599e444dfa9491ec187860a3483b8441e462bc2bb061efd7da9439966444a58f9554b47ec1d2e2948f7d8a0bf4a0a36f9275293ed7e474249378ad84899e67bc442fe6e44e3647bf51aa90f76084ec0c7b9f6c3538732744e9367cc7c39a52fb57966237750e633d1ef916d899e683c4552c9)
(br 106
(k 8 14 0xed132f93cc7ca22424b783a5c3dd6e0ee79abdde294b73bc669ee41dfa5bac50627a335f2990e614d5ea530d1b0f12e4c94a20e4ebb4f9618cd0e6f71078a9fa53e129ea0d62fb1fa22287bf51d0ea5a6528bc556243d329091a22657ac441d2758d5458a648d768971df4b7cafca295d7b94d20ef7848ef28a8d0af48d74a57cb24a28ff538bf2baa2abd221deb327a1ecb64babcbf4e861c4cb31158f8b38787cd749b42ced89abd32f1)
(br 82
(k 7 12 0x564478ff7098e85c3c3061677952fb083c3eeb1d2361dec10ee4c88d60cb52e3cc49264235e64191ec17dbb4a79074763613e6fc8c83bbc8e91d969e7134b8b108ba0c1cc11de7096fb89e67c8e15a652970ae39a369b93b3fd4789825f1b41839e44598e33d52479fe709828d8784b93b072065862a1d61689d1c63a2af313e8589f7088f2069715e589e4c394c3df6fd)
(k 8 13 0x3cc46839afd624e8794f922ed2d2123237c8977894d2cb112aa58be4f121e7d91388aa65a2468d20ebf3c4218bf5253a08a8d6088dc7446c44fb1074e9f646b84f154841e1e831464da342bd1abf58d55fa17e99234518164e2970e2bf4e99a4b5294c9e27cd55da7510f798ff2a659588913fca0916e120f0f3ed523cc41dfa132a0ca4c779c3c15eb1798fd88bed9a4dccd11a1cd3251c8f5893efb0e61cc831c29da6ca727c9958afdda3cde315)))))
(br 95
(br 106
(br 119
(k 8 12 0x8e9929d2443f9229927c235924549fc750f5a9822446f1fd3225c53c9cfd2268ea1ef14e90b45449c3cfd13f85a228a957879fa4357ddc3e5153f5fe21ef92870b21f153b55f4b18212f0b3ede23c4c923490ad4917c89915d918e713475fa514c93062216f652bc731112231d38ad49f8aa6c8e9217685a9d48343c42d6a87c7457916506ca911169f8a8af3049127c2a8a21fc7a59185576468aa9a8e9b5fab1)
(k 8 12 0x59a5c59a7c499be7fa1eb11fa394f90b2f14e8974f89f424c943d622167fc55114256a712663e42cb7d3324cbd34e128b88b1372b244e58aa9c768972ed662cc6fbf49ebe53a5e89f2ec388917eb7c39871246835b612ed2f521588e512e4d9ceff0be51506f95a841b94919ca69beca6891a44974c89f48d3a5abe44a5324e893a65f2fd13226d62ed53c1ca289b8a8b523a8aabc9d728575cb0928e7296b1543df6106475264ad36b125622b0b42576992124ae4e9d395da29c3b54593a64ae8513267a9d24e0c35d72ad5f242cc921e19c17f22af23a6449d5e59a744e8fe4748e9a53693a1e7cad5e20c6e516e1487178a829d12b318eab10da7692b7c94125e3a92231bd95d43e46a3a65fb13))
(br 114
(k 7 12 0x2d44ebf40ab2d46c5e899bfd53454fc9b97a54a3e221452333c8711a6793f11a758888d7c91b21eff70aa5fa40c7fa5c234fd8e89b888fd76a52af2cd831316e23d92538ff13ec93051a2f46089f8d9c31d4245bbe4708e23fe6f115a9411fea0b8447eba38be4175c22d4e31d21e8da3a2451a474ff4ddc2fd0e6455fe53a264553747c455276848be4ed0a25bc442d467c74d21e5da7c9c53b07)
(br 90
(k 7 10 0x713041ec73aa4fb7f8752aabd16e7faa5df112361865d8387b16eef88be42dc7f8bd75838bfdc307162fbb0897bbc87b858214e54bfc859feef1de5ebee2315206575f20e77fc44948b8c6d52e126e43c549bf1b40e9af9838a68718dc1c9d0de3e66e37e371122aff77975535e31d)
(k 8 13 0x2bc525063aa644793757aec4de2284822c2483be511a2ac47c96237c849f32b12b4ca23553291d3c51140c2de2641d14ea9d137778f13a80ca9984d14750df779f7119694506531d069976af45487525adf0ea49df28d18258bb60e154a6c6c46c25117785c53a58bb44ad624ebe4b0c46262742cac40e84507cb3d2220ec723cbb70aa51a12b5b8d2ed2653a651325c5da245620e31316e58bbc77a3b494e838c44b11378990658c8ecddde8d549d6aafd2ba4455e282e118e59589072e2979593a8ff4c90eef0ce53a5e2374143e26e1548af22699226474fd20e4c9966e24c89883c7536594851e4f8e130436c758eb1768e70eb89a12b711b2dca72b871638ed47c1c144351c522df1d64a4733fddf110ba3ec2abb51e0b487dede263a657b15))))
(br 119
(br 77
(k 8 15 0x13acd0a92c59a3b56e535115e992212c11da1f676cb50f88af4cd0cf6099a4c952fd32d547696e2dc3aa26fd6699241d2742d233b57a1bc8d222274912c5da5e995834529a2f491a1269b05da8e92325cd32466992987b05faa50b15052921e2bd2939a64e1669a61f69ba52ed11e94a6ea09654de1ea5608b71c459da673bfc6988d1881b4b9c28f2ae26efb43e2297819c44c1699cd7a78c542de12514a37c9e220e38b25be8a8475a6ff0a223aff5ea8cb7514df8892d3fc5ec4582b51ee858b3324144209a68ab57c91d0c985a3aaf053cfe3abd2cde225cd311a7d9e313475fa20c8d24ec92dca2a3ab524ebd888b72f4859176527c5057a24f7d60916fb2ce14af360b4cf105121d2f106bda38e70eb11958b716e718ead62ad5)
(k 8 14 0x8496a4258252cb428d6a52c74992128592e25a65888878dbb4445da33d3a46d0f52bf46497a4c9da43c9d7c91d888cd7eb542f54576891668a9a228daf62a4e8bb39c4cbecc95289d0e6a33c56a2bc51ac49d294b54851d32511192f96acf425dda20c769c297669a6649094748789996c557a454cf13ebb3254a2228727451a2a9f24d6a1fc972d4d322ac124cc96ac1c2357a16f110b748bf44e84b9f7115e8cd7ed54ca23c2ed325bbb51d162698613c5295dbf54a2ec11eb1669074cb9cfb34cf1107478fb25b071dd2b1996ebd8a92d32428d1d7ca128ac6cf10ae20d2b17b1d3e546ff5a88a92b7391a78b347d9ce4baf444df63c5fe185f2b51217f83c68b137c8f749e22c9041addce5e8bd17a69917155a8f964c1daaa7))
(br 125
(br 83
(k 8 12 0x444df22e516121fef34ae22bd083a136113a48c44cacd17a0af5ea647bc44ca1a50719e63a654aed1865e8b131cc3769292f4b56f85d0a947b34b5888a5099468af389524daf5e715093c245ac1d921536125e715e986e509113a66d14ca444ed1e676ac62a1629f15ef31872b529cafd2121ca9fb1c3e6470745c369fb111323c54b15619153f4d33b41748b8aa227ba12cd0fec958888cac84936c934c4260ef92bae55a84dc24f349c31ce246c548ab957ad5)
(k 7 12 0x20e908f988d143887f1e745889c2424df3857a0e6f913a28cdf9ba27115acb4798f9838bd25a7b99a658894a78bb443d9e25d7a2f5be26ecd2f6221bebd20eed609a7151925b4b52f60e2f4b560b947692b4e93e054b84ea9d18289bb4b1aa860962ed8a9297290f27d1322a3de1e5dde6cf52bf47e83c61ec31cab52652e1155ea8c977387f43c93b0cd34fa264244eb05113e5bed5))
(k 8 12 0x27432d5488d1419622bd0914b86521e754ebf4399466f9767e8c1244bd12d6097a654bbb41765eb9dda668eb87c541cd7637d37454f9878a28fe5dbf5a664a94584eb08f7ea95a623d115e88f24e3992e910717c8f788aa592174756083fd041fc714456ed34eb945b9320c3424fd38a7437dfa83878a51fa9925dce39475a64f96993d2949964b5491861b844eb063a574e54a62284838c541cce26093b1d28a53c443949d389261d4c93949f4db55d61748d8cd384bb4d19f11324144fe49d3669b55f2b5)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [] [86, 98, 92, 104, 116, 122] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
        · exact e6) h3 h15
