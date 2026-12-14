import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p = 110` and all cells strictly between blue,
plus `105` red and `99, 93, 91, 103, 97` blue, has two red cells `217 - 2d`, `217 - d`. We add a
red cell `217` and refute the resulting colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied verbatim from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert and the generalized `closed_to` bridge lemma
is copied verbatim from the merged sibling proofs `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1.{H1,H2,H3}`;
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

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR110 : Nat := 0x2000000000000000000000000004200000000000000000000000000
def rootB110 : Nat := 0x308a280000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99, 93, 91, 103, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 121
(br 92
(br 88
(br 87
(br 114
(k 6 11 0x9720c2b899c1d0f5382730d94a24912ed64748c5448a38f85b096ab4388abbd1f3dd1c6fa2e45d1221d074c96741d1f48c8c8fa2a8e96747c30c3443a2efb94bfc7d9323094e4889d3ecf693)
(br 94
(k 6 11 0x37c2a82a9f6320ef116fce4819474360e6fa2e51c93415ae415f649493c4492c163f2123e47c8d24cfa2fdbe7d932f10d720d2e234894d8731ed325183898b3e9de7d9e4f12652715)
(br 119
(k 7 12 0x555050fb451f22931d41462c36729121a20a9943652cd0a7888829f50d8c8932248d1ec99414fb94bf4445be8b93686a0a11a4398c9b539051aa7b26e663541da5663499f72112e28c36aad0e1125751d3653c3ed049eb7cfb28e7fcccf64ac7da36959652715)
(k 7 13 0x4143ea2f5d29d1b061ae99b3325c398a74193b3d8574d9564ac6ba0e53d1c2b29098e562bafd4855641c7cef03095cf4ea45d8a4f511484fd45e4a5751b5392e828892227d9375d46c97416661072b41424e779596c538a7419073b92c3a4c536a6c91a4a8da6693a5e7ba388314e7d46d26f9))))
(br 75
(br 143
(k 7 13 0xd520a8aaf42f8f6ef1fa8a91581846c557a4747fca5ca990da0da48b561a2ad3b3f5de2522455a93294812846d72a9c958d642c5faab115e9ca45495c6606df1be908989219da4dca126a717c6b1eddefb1119586b4985f58d3f7d9fe5cc0c25f40cac631add60811897ccd55c5c9daaa12679112338d6cd8294a3ad4714656a4cfb1acff2943b9edcad1)
(br 119
(k 7 11 0x10740d1941498a2efd257111fa88a066ac84728873fc4b9d8fd50882c86222927da1a88a0f2126243676fd49ca486a0a7f9453b83ca95425e917236ff58cd710d7dced2733256409fe5e86b3fe0635d3f46ca4c9e222647dc852f1ec3c8e23dccd2715)
(br 95
(k 6 9 0x13745cff129728f742cef3b1fa29e1a225ca0d7578b86b1eda29309d7ca1a68c44488ca475aa82899256df3fcb3c5e2a72af42b9ee4ac39b7cd1258bd2564ac929bcf4d624c6f92e1703)
(br 127
(k 5 7 0x355033950d25288875cce1b0710281b5c83929729a28e9298ba1afb)
(k 7 13 0x20c774dc4d9f621d2788a0649c1cacb5c6b0bd1cd1668a6e04a515268b23a90c5c93bed3383899bedae5f1aa6b8fb17e0e0c28120ad139440bed2635c99344fb5e90b26e060bd75c1c53bec9b1ad5740e2f2f11728a98c0e6e2be4b20640c1e8891540cce6aa9c988d61f86788a6d1721e560890f7312057b156b9371fa2765ecfe2a1adcb59355f6df)))))
(br 83
(br 72
(k 7 11 0x1d4729cc671167c8df77c449b9de49521445be8286718a72b7cbf21c9a21a7518b85a0c205de8b21c7f0315a40c17d5ae5314d54085f394c62b47b95a5f4586b0ae2e8cf2121dde931ca24dee21b391269ca1a1f878fd40d0f42d0d3dd7e29249984484cf0377813702734e4f149c85c0e3e1cb3b18b033e462c45be77)
(br 60
(k 7 10 0x5d25605d1d9dcc68907635a34818ee6f9de9b22240d5a284a50d24dca7116fa2c889de1f7213bcd1395be8723e879de4ec8dc7c45c9e81c3cef33847e0677206ef24a77c84d10fd3be7687a0692b94ba93)
(k 7 11 0x43c49be4d1087a4d0243906e5093858d620d3677096338d64dbbc99a2a3e4f1838773f62e28436a2a4b11530a4d110af031263ba06e58788cb54908ee49b943e93ba5a7246a06fd12b5092381926438a71577825315909a442e42949f2a109290a2b033c40d33b7e892a2b213f53136c45be8b)))
(br 95
(k 7 11 0x1051b4a529e0434cc0e4686a740ee610ca9948945465111ee889fe52c0d1f4353a83102102798884f0f26715e064c892984995ea6c194819dcc21cc571dce20ca5164af93bcd14c85d047388babd266ef2763942b9ee663946aaf64a611fa878229dc471ace3170e5388bad13c8fd1025d1ec3e86545d5a2e9aa6124a4168a5ea652293)
(br 67
(k 7 12 0x8392b1b5de8b10377a44689be3fc368777b9271706d33b4488bec81b7cf23c435bf43b94281898d1e76ef262df53d072768692b37e06274a550bdd169b29e4ddee42df64982fbde0e3fc6fbe5ae1dcdf3443b8a1446b67d8bc3ee6e02e5e8da4ddea3)
(k 7 10 0x1dc6c8b1ac45bfc514d72708b3490d0f245ce49e41435d159a34435cf6069b13248412e8efd49d16ab1fa4c49883cd1cd7030da1ad219b9df11285360fd111170f71156cd67ba6ceedf081498810cebd488789dc93082a4a7d3bc34828678a84997c7790bbd46d7))))))
(br 83
(br 85
(br 119
(k 6 10 0x88a14489d4f92068d92345dfa3e5119392910ad516a36c462a8723a8a9f2e92064c51f7ec1445a4e23b111270341e7a23b1140ca124cd52362a2ce892448d0d524a5e3f21)
(k 7 10 0x484f72571711721d0a499224cc3bc9d032062d46d43923172fd3c8a9038390322dee8f0accad0e9e87cb941cd0e8b205427a8d11f28724e55c8ea4e5f95c85158893d31ef72b3471eb3710b43d3e06df0fa448f74286b21415c8d359b50581895bdc938fd2fc0c489fa8ac5c4b81f97e0609f7742e2f2140840ad43f616911c2468eb3ac847e90b48c15a31f))
(br 82
(br 69
(k 7 11 0x214e92d4819e299c1c92a328e93b86a1678bdc34a764cc07bdcc68f117358f2438b593a063f57721ad54764272bbc439297e8878590d40c43c2e42df0ce7d8490d25322e82a3a85a14fb25875246733546524d0f0f)
(br 49
(k 6 10 0x491294089230bf48e92f22e8d7e8ef076691f68d12e49c746b909e279262689ca125113d5f290a743c9421de67348a11848f8e90e435aa49cdf3ddf2b5)
(k 7 12 0x762590e37bf44992f2117e2849321e62748398ce939087c8d6216871acbfa898442bc49590b8fa2e7cc849ee50d24a433921399d47b97e8909e875a89921d034e86942c4983392c6f2ecbc8690349afc3a8b2870bf8ba0640e3e77a226b4150ad11d6384f77e8fd19ceb1ea6f21cf243c097293590e26cc2fd42841a8414d0a8723d6a81)))
(br 76
(br 114
(k 7 11 0x20e8ccd48f9f68791b3ecfd9acbc7d86b81a2a94d044651f22c141886b43cdf3b89181868c650521e30a2f294294245c7ea071f0a394c3d270b25e1266b3a477415221b4214294218cef41d0f51c7409719475be4152f83a366052949d3b4bd032861e40d1d4a62ef9)
(br 104
(k 7 10 0x650f936bf44491f1acca1cc6b20ceac120a40c8588e4d32860c2cea478750eb393e5ea91049506653b89a3a9ea3f443c0c43a731135a74929032173d4963247d0f45dfa7892f1ee43927313bd297c835dd4aabf435a3f398883aa449da62fd10e85c3e0a85)
(br 124
(k 7 11 0xbf0c73d22e0946d2883710a828ee4d1be26cf47a8ca81a7523452361849ba865245d1b9286298442a06328292b42d0f25f1b48c879be7ba5f3b21687c0e624dc8da8cbf88bf418d265093d42e06578d723e22f1)
(k 7 11 0x2448a9d485a3a8ac3d1109b2b90f244e64b8ce3584f09e2fcd687216244d6573b837d2f2fcae6b26e9b368770df958ec3692e4e9acc703206989ea88a52878358c7190919e84551c44958d625c16724c4a09827543ca0c44518d6a18a81de52c1244a4a0624e1e176773110a988d6a11ea359429dc45faef))))
(br 112
(br 73
(k 7 11 0x44448656d742c999333ed1595a9e81c1c515f23e63290a06f708742e9e1750b24a855fa2a819d6494f957c5c3f50b68952869e28a879204409aa974548588d86a2e8aaa64217c90cae071f21659c46a2b172170340885a32b57c8a33e413dab210653bc749ba2b1740d525ccfb21d213dd170f)
(k 7 11 0x21ac125e7baa487a3efd14654a2f153d44b9ea20e3f210ee40c3ecc6977e86f0ba771ae813c88f4e86b1746f1e43dcd65f9dc47d2f7ea050a13c33a047490a10b15249bc8a90d959217d9ee8198c455218f942819ad5245c8b9072bc3d168d09e4e90a0e642cbcd61ee81cbcbf1dc3ba2e81c3d361530f3f5f63dcbf07e4f45cad8a3a797e770d7038589592d23204919f28594f6ac3d1687))
(br 64
(br 144
(k 6 10 0x17ef72168784dc9b79454d33b0c17b93b979814561e5e547455de930aa49cef5aa8435bd4778a2aa46d268f5aa91727661545fa3d44ae1b3b49cc71f)
(k 7 11 0x504914550d10fa885fa1e7bc3582a28df23687bbdfa45c0f61b3b47cef2862b3110f47d524f62e8285a666c125628e6751868ef17f0d3031f8a860c7d3113b51c349ec5dfb1926a3dc3de7751232abd14acbd55249c8ccccf75aa7a4653d27aef37cf745dfaf9))
(br 73
(k 7 10 0x41c878759f49597e87bf41547a3aa44ef0d07a3dcc61470f45be44de5e2432b1de0e214a8984a1454910ba48c863e104c12849121a8b11a8d9172187aa445a1e474a9a08822a4b53f5423d52207d2abf48fa2ab52a447cc23aa4642ef)
(k 7 12 0x770d3310ee7483bba552a11527ea7a4f4bf416624f5d2911f21887725dfa4349d9eaf94884892d160d68f9dc8a9ea6f22d532115e2850aac84b42d222844f523212d43096a857c886a2e8dbf47dc3d274844295f1577827a3412d0f3b9ea579b44894750a14398774d8d63150b1a54244975522844850d6fa0e8b88394e1e7b92d1687)))))))
(br 73
(br 95
(br 104
(k 6 10 0x7fcbc0e2e546c85529174cca412e568d91b4b851a5d479dc7c5448d9fa994e96a9095b1ad470b24a40d2b8c9652f61a7e91a2660a40c9296b17435f2384f154521304fd33616f7)
(br 94
(k 6 10 0x28c37bdd1f0c257a2e25c569ea6126d23210853e879085869866622285a14914c919485458bbc499931879e290b942a8c20b6855685b4cd112150f1842b4c23cc855e0be97217073dd4715)
(k 7 12 0x21b2b0a5a765640d6af712b948998a8fd24333243152cbbc244d58190f15d6ac34ef518910fd85a068da2e87be4ef4e9dc454c213b86985aa3d42d8f948a6c8da8d323bc8ba3247a648fb8435ca4358615547bca532f94356a810f1999573c62e439f2e5)))
(br 107
(k 7 13 0x31447d5622d4685bdc3d92f0345c868bd8f8af8ba16eb3ec4352e1dc7fa2d2b7b831be455aa48b3fd177895f330be0ed1633517256379fe8b869651f71143517335de81897c64b5cad110d71742d4f7cbf42d8a34591722cef1df2b0de8baa55625c3855e79414f75e9f7151565cc4cd572b14afb22b179f8294c697978ab1524557a82a2f4140e3e47caea66a57791d28282af4f93bd5f21)
(br 119
(k 7 11 0xaf0d69715681a1e15ef94463666b140be775182fc5c4757a7623288c6c35c0c354be66bf53b1a217d2f5289dccdab214bc7c3ba3e8692e8b8cd16c7f99aa38d8d51ca99879391e487a2f3d1327da67050414bcbc87a0acd7e8175ab412773323b170a952b444cd454bbee43291368ba36959f6668b0ccc3a47933537474788dcfc4ca9f2b4845acbd1743d0e1f647242a115a5e9465f3352f15)
(br 87
(k 7 9 0x2a43852b54a6c95af44862e3861efb23c5e83dccc5e99d0627ebd7d897a0e2e81c7c2f843dd27890e99728d52449d1c2958e94d9bc4dc5c8fbed524fc8ac144fde32f384889e2790f27d92b2acfb8fc857b07)
(br 75
(k 7 11 0x17c7715f3b86897cd60ee68c3441c55d71f0c63ad1b1d75b3b91b19a772831740cd69d875ab6779b90520a66ccc5ea8df6ff10e1fe3f21ab39678f9f61d3e50626445c3aeb4ccff3b91647c35506eb4fccea2c12d1dc5921439d72b0a528e7e99becbf07)
(k 7 13 0x53c156a926ce5bdace4567f4719a3ad4687cdd03105549ca5e83bba5560af1531efb42c3190d9fbad4681c1c6897a2a43093368a6c9e47c99a1e9b0ff51aacee1a25b818c6f705a90d560dd36464e50fb8da1f290a94d9f71545cd17f9032064ec92a330343e9e9b1634da170722c37837aa48121ad14dcadee87))))))
(br 123
(br 85
(k 7 11 0x1022067f9252f1f06d278506072b45dbe5e8de9b0de12e4d5488ebe443aa50a508df1bd161126f0df9092299a5d7ad71ae8b93f26ca322cde4cc92a6dfe53c42aa41f6664c9418ba5e3e7720e20b074de928f8989dc3fcef730a21dd33409377fd245ccb635c7e1a48c429bdf211999aa51523ef12447fa2d7a2caaca833720f4753ca7c7e068f)
(br 77
(k 7 13 0x6b4ecc58df9ba5c98891a650d4753145e06bf2324b9dc23d1a0dad55f8d12151545c4de068f4c95c4c8774ac44afe766f18a3a9170756ac344ca1e6aa1a8bd250a20445a6430a94779d8d5153172943aa2e8150891cfc86a433716b0722e4c62a4be1a47d3e06871024692e4acd10ea59d2b25717454d6bf09922e328ea2a8f2b90f1ac47afcdebd)
(br 95
(k 7 10 0x454ad22a5a92e46b541aca0a75a210f3bcedf223a6b256ac9fe8381a6412ef168a42275f28b8359a475a15524848ea7698a428312f0b23e06a510d99a162d9325049904b35a952e56c5b42c91937859ad46bd)
(k 7 11 0x13f11643b5c56d4a43a3c21a816a9074c9dc1166b42d1ebd22a3448b45d1a08330a048b21ca16a89d464d1455170d68ba071f4c86120e8b21a8ea5656424d6ceb8f9ac258ded75e9371170747c27e8b6b8634798447c6f45d7a50a06689ad4a97))))
(br 98
(br 87
(k 6 10 0x3ba849b3e452ce93daa443a44298de6a8fa1dd1240ce520aa920ef9222ef4785711eef43881b34f146aac464f1979151f21ee222ba15468283dbc437e32a30b7054891abd)
(br 85
(k 7 11 0x26c1aca39b919146778f874a0aa919a45a851107682af42d4f966c0e0e8f111448a3838a306b9cc444cc14f9262fd3b90d142fd16b1143bbc45cf9428a111e46a150e1860a11145c5c8aaa493aae7ebe59a24ef90faef22d46d7)
(k 6 11 0x354a914a5e8bd2065e95e0e8f10e3ba2e1dc3bc5c8cb953252b7c3f4ee3bcff4383bb948886b47d05237113b87743bbd323e42daa54a414f909b83a3c318de47cee77b7d7aa3)))
(br 78
(br 82
(k 6 11 0x10720e41d0e6ba8c3ad1f35d060df074793616c264b6d121668a232943afc3edfa909a28b92188890bbc45a1477a0ef52fd171a27ca2f119988b2af072fe1617e6317c6f0c6689ac549a2819ee3e97)
(br 76
(k 7 12 0xf547c29e7b7790e47dae859dc7d8cd0fafb21dbe3e4d13952f40e0e216f96b9194ed0345c7ec44f977888b4468cd44d62272b3481c163e9720a8a87b1d2949dc8f9f68f728fb35c8284b958b67dccdf248c8fa447485743c45deaf06b4392e4d4ef15e41c7c9a84b26b4f3bc2e060ea92c6492bd5033f4759233f5652b85725c9643c45a21e33b3d44d6230315e87ca5f2bf)
(k 5 9 0x454e94360e6ba5c0de4f9091574a06af22e3fd366b88f28c90a5c6b35e523d5118588f4ad5e87)))
(br 68
(br 143
(br 85
(k 6 9 0x40cdf2d4811be4bb442bcee6b85e8965d0bd249ad174bc846093341d1e1cc5f1ad2e929af0511e2f8ae3bcd14150b354eea3)
(k 7 15 0x6fa427b20c41b8416d9a990df385521ec734dd4a81932114991ca1ed528b9faa5418909ece1264709bd5ebf02b4c6e1468a91aae10df1bcfb5655a3385498cba40c85115e8829ca78ab53266a5c999be2fcf637c4b89abf4f15fb444b95b3d896ef4c84f35c3d99c97a3d4aa3))
(k 7 12 0x26425af43790e978b7a7eab47c1c4f452c8556d743c5a8f1428a33b8a58886ba0c484d152a1c97818ad0ae3daa57abf051d3719818af3542bd528770895a0e26d0e57c0c0daaf949e2e515e2bdf615d1e26d0335bbd326b90d1032be0e871ac5785a90c57479270928745cd695bbc4590a57b5d561ac67121828273cabc3ecd67090735cdf45e4277a5c56897548f64c90f37c9947afd7b15))
(k 5 8 0x384bd29e5eb7c0ba439470747888b351523c40ad5aeab0ad478df4385b43430af546bf))))))))
(br 88
(br 95
(br 127
(br 139
(k 6 10 0x7521c3aa5c7740c56ace93075359790772949a4aa3c6c2534b1325741947207574393d4fa3e59d26cb11bab95735897a39ee4980fceb074de669b)
(k 7 12 0x33a6c3895e7b0b646da232e1a93136498832be1a1a4b57291f26c39cec4d9159d9ec2770d7ba1e72a4c9f6708a2d887a74a946da213b25344a925dca15c4a596931527b25e1a77169549224b8a2c6525415112228fbf5a24eccb0b6771fb1186899952d172a7c496524cd117e82f99c4ca5e362633346e2aef2ae16e3655c9f21d9611c7e9a29b95c92a6ef74d8cb233230994bc6cd703))
(br 107
(br 120
(k 6 11 0x931bf0106a1f52b0727ca692590c444aa222549dc543bccd113e87b1de4a58caca2a8c975db0d20e4ee4a86be4a4a563e477969018da3e4551b4cc1f91595d6623172323ea3a174934764a8fa2f03)
(br 134
(k 6 9 0x236a90ef2d444b54549292548a2a455253c84f2049f5a9ec92a52496621f2912a47725e5a5d12a498a93ea2e2062a1069f2556ac1)
(k 7 12 0x46453e069fc953311785a0a809174551981959216ed46503909217cd84a3a422d51f45e02204f92a61625cb512f218889e8b69dc645ac449696b0b16b21256196772581cdc5a901548b58a9514b5217c89b1532d09383c562e4ce232925640642233054048a96b115e84dc044dc462e2e73f55c446db3749485d3d3b47e071b)))
(br 117
(br 79
(k 5 6 0x13b26295cbc4e86af7434ab93d419211230d276231f)
(br 149
(k 7 12 0x6311f3387d2d499344a3aa60e47c689525751d3b7ba0c339a241d0d204e53f515444ae9b12a5e91f4c880c7c8fc352f7688099c99267113f5a2971290aecb8390d0548669a909acaf9520cf212b9ce3e21acb9ba9c62b0e41d4e87)
(k 7 12 0x41c7d3b17a8d94f4712987854c844a6b6d13950d8fa4647c4050d2df118fa5c870f190a1a44529435a30721a8793321b1f3952f37c798c455e2445ca4444652f1f6893b23e9da5f4521683bc44ba1f374464232c3dc1d0f4ec4086b0e64f5387b18d2f1f0d68786d9ca391f21a7886131c1c549224e9ca5741896cdd0d41d3641d214450d4dd0f3f)))
(br 112
(br 134
(k 7 11 0xfc87454971ec9f0f28aa4c4ad4e83895454a9438ed4b9253b454b4485a5d151e2609528aa9f2a4b0fd4a5f24549120c875482e9fc9b0fe9320c6aa1d2a610f62bc957e9228a8cb1da3dabc87549828d2364a8610da48a4cc1ae89524aed788ed20c87a9c8727d5242c933b52e77)
(br 120
(k 6 9 0x4543ec84aacbc4a6173712a8a97b194942547d90a521f5f232e4b0725a2325d5e8ad254f9265269295f1710b0ea9dc852a42d7a29f0b8ba4a175531f)
(k 7 11 0x40454a168fcb44dc3c1f60f210f78389dc7e1e1daa92f62a2433d3dc5ec551f8b89ec850147c4d9970f13d8bbf66e730757e8635a91f15547e2e5a9cd2a255a21cc6b1ee8acc52d47d532923e51c97126879f93795849cdd1f25cee057a3a6ca51ccbc96b989d2938bc6c7b94a4ac910978cc852a474acc544f8938ac857ad5)))
(br 142
(br 77
(k 7 12 0x81bbc3b5339784b4adbe97133455de4ee062a3032a4f14565e27d0d4a61ea714f9da665149f9f53111b0d95bdc81854d5d03958b52667f0725615c9ecacb7a7c46bdce64c490c352e3b49f1f5e21ec7792c87b9553371ee29c819ac7e32d2d27f153c4a940cae484e52aedf4cd034552717)
(br 87
(k 6 10 0x20686b2c47e9a6fcac3d9962d4df9592677d5c4a476658e63dc1ca592d4565677c5c868a737d1f25a5c779be12b38a4e2f1b)
(br 72
(k 7 11 0xa5a564b0a492c5f46cd6a70a781a568b854cecae1e2992d448656a725a0c3b8791dcb69f13e37cee7b2a27c9ee3547ba1aa74b83735425a770d46e0603ba2a04889f31b355be27d1f40cf9434e578a4c9583f1f506204608ba7d1f2df4983ba3e6b10286a2e7c9ca9304dc791b484f79592d4e2d45b4f8f673)
(k 6 9 0x1291a429d061f3213952679106398793547b49ad40dc4699d0741aa4446f24350345d1f7896937d526891f0f67f485ca97))))
(br 87
(br 157
(k 6 9 0xb7d9c485de3b87795d5c12ece40d2b4ba4c44642434570ae95e1d2f1f25247e421ce1e4150f6aa368191523f2140d0f21e1aa709b7784d876df9591b3946aa2294c863e3a529232a94561f47)
(k 7 12 0x24294cbd1b48c4d93395c1c4a65680a1b170b259dfa2660a74a060a9a392e0212c52b7c8fbb523908e945ced869249485d47d194a60e4851f45d2381854b2ce986a372528e97a364f5473b642535478c8e509b53aa6530f18a41c7d90a3251e1e1cd551f6463144996c9b32e2e3bca7c5d2f8da1af9))
(br 152
(br 77
(br 129
(k 5 9 0x1173dd3f2826862e8794f919db450ae1e65e87a469fc34c3a2eabc6c46d11628909e5da4edef37)
(k 7 12 0x1cb0f21a6ac851b10d879ca8da2e13f0f4351b0ae7c9ef172dcb41e416cfe4693dca434ae85d6fb948ba1f15408734fc44878f70770fb393e8aa8e0aef73f65655c46bdd0f4ce2ecb25655d3f8b86d04f909e41852ac11194a9a27ca7491396ba46c2fc5d213ddbe183173bc328730d2549927e2a93117185227286540505435521fe2abd))
(k 7 14 0x121126349fc6f861124fefd2067793e4349f3e64225c8724d0d40dca790cb3092620c574d64ba049f254498931d9cd4e3d89724dbe92a447b8714f87120c6b4b8d54387ba049f65a7440c8bb2d0620a869a52e40d0ea9))
(k 6 10 0x1112168fcdcaf90d47d063e5264fbdc8d87327c93436420f29327c909cd035a84ac967320d22a71112430b2c8346224b42e3e818979ed331761a972b646ccb5386726e7b14e163552687))))))))
(br 83
(br 101
(br 87
(k 6 9 0x8bb54574ef0d3c43695249cee530fa154a5259cc4a92f21a83a1e9525ea3c0cfe35521222f12bb0d3b98c40cf983a2e869273992b1e2f9434a687)
(br 135
(k 7 13 0x5298c259d69329a889fa90a3a1d72129af93f4d13a43193703a2a04408814d82baa4ee18c1e5c245dd657458ff291314a519459313851929642d51075288b7085f345d60ca77152571fc9f4dc3418eb63dc86c7ebe14a4898e5e4dc948c74f8b91f49d370eb45cecae73)
(br 143
(k 7 10 0x9ba241ba44a91021f4c6671022056a20552434a94884fb5c33bacf29316a5483f17cf21af0322e5f489aca29079486bc853e2732b868fd688489ae7898e067f117408eb2a46095293264248ea9540c9e1c2953f8139fd2273)
(k 7 11 0x4ac12301939fb1741d153c4788f22448b8ad0206e9345c4090f034ac7e0ae9329435d6a18ca5242813ca1c9e204408373c8535a83d3693ce72f21a9792f4de3a29e86bc431c844ac549195997c74b79a2eb838f71e2f9435036b9fc1fc86a232149e6e12188a073745488c9de2558c112303266a5a0281c84869c2fd10e21691a28f327202a91163cc562e9f))))
(br 96
(br 129
(k 6 10 0x1051df1b27c3a92f8da0f1d21a97888a2ec54549543e629b12a86a2a55b843c5364ae3e1b5be7787328e6b47e36d7)
(br 73
(k 7 10 0x8e9aef73ac2d4a9a6c7d112629789ba6dbe4c4d546cfb879ae2a4455c27335e3f210be4fa9e1365f27dee838952444fa56eb35e3e1853b384409671da6e1f0d11613ea7b84812f90e6b90d01b2fc7dd626d0d53e1f17)
(k 7 11 0x48476c5d191ee8bc351b3bc0af1d4e53693c3c7b898b7c54c3c9f908f713ed78690f3f50d779373ec8ccac3684b7bc351b0d5435364bbbcef3b10652489408eb2ad3e2a482a4482b5ce110249ceb39a7c9a3dc90c9c4aa2e86b84ef1f1d649cd723a6ba3f2b4f8fb13eeb4c51b49d0f8b88db5c32a0aeb868ab22a9b1129ca4e55e36d7435df11)))
(br 90
(br 87
(k 6 9 0x964d95428f11449477c8931752b290930766d7c893779360967321d2b1b13b778ef26d470d25620c963f936d5)
(br 73
(k 6 14 0x791ca6720d0d0599088c9f27d1221f6367320c6d1f68ca3e812e88318a910d6a5284cf1d0d53e8f21546b39b848728c9b98f9585727c7293e6704fa6cacd528e3eeb)
(k 7 14 0x6720c769cd290732ad3e449073a5194891521f371a245ca4d546c8c9faef3a4458a53bdab0d9d9a41ce6e8da1a52507121339be698e88ba6e9f3bd394351b6b84493f1f43dd647c77c6c318d645cdc408914f916ab93c449e8698e807e812ac7f35906911cc9f0fa358e68b09e4f9569b2ec0c14c89408734184f99c93b545345a363f8df43844bbc9540c9f6b82e91673355c212d1f27dd6a1)))
(br 87
(k 6 13 0xa2c6c43656446367e9e2771ca19d1aa30ee2e9cc869de0d51dd36567da0ceb0fa3a8d72a4df258772b8e63ca6c22aef3c9aa7c9e27295246ce69322e4ec9620e56399f687)
(br 72
(k 6 10 0xf743cf123b232564650f3bceca2a56205ca7e92b78a1b1f1fa87a2e728e66f9e2930ed4f86b9fd2f43c4da7cce4e46b9fb196fc0c1953e525ca43cdf819de869fb11)
(k 7 11 0x10f43487c0c888f222df240d0d092ef3e662a523eeb136818d74a48dc451d3f832bbd4622d1740cdf3bcf31509f4584aa067f6b88fc5dd651a1af10fe408f245c79252939890e24dd6e51034f9be0e5ada4c6940e1e13e9bc3d3337e3a47d0320c174da9328c876b88310d49c3dd6a9))))))
(br 87
(br 101
(br 139
(k 6 11 0x1742ac8c5ccce1127321d2326cae0fca548e9f6f0ce4ace64f523446bb1f13e15cee26c7711a5729483aeccc4386720e8c8bd2a14a83549f21ff2d43c66bf5210ae7cd14913ba3f47)
(k 7 13 0x7707721ccc469131f15d0f1338391f7da329515d3564e35d198fa1e9f12a51e4e51c4c96a2531599a560e57505445472d63f2b04dcbc8ca7dae0fd3316a99a560e879292470f3bc3451e5a90897a46999550507f92ad747839294361ef90639790791a1e53e4e768a548d074bced20e3e3544c93a6a96b070fa4eb5cab29f273b4ff0259b4f631c7e8f03))
(br 77
(br 163
(k 6 11 0xab0ab36ad47b18a6baf48b8dacd0dfa7a568b8669ed3a37daa152d737cef558b57f8bc2f4991ec9d839550cd62994ab3387b2adae9332eb3881c6ca9495194a5ae3e4ff3470377a1e57)
(br 73
(k 6 11 0x43c2f8cd2ae7497c94a67674565617d2b3edde0ec7da648d9d26720271a7c5c4fd7a1d2671c4aa254a91e47e435df071225499a334a91e61a45c7cb36523e4399eca97893ad7)
(k 7 10 0x6721a57e220fe36d743cff1de4b90735c974183eaacff339073bcf7330ce46dde25e550fc91bbc1ce7eff8395f17a25cfcef18a0a71186a7dae16cd51daf13fc949dea79290baac9f97a13e5da78fe2e7f2520ee5d99870c5c8bbfd2b7d886ccd3d3fd193a486ca5de48d332aa94a571707386cbc7d90dac8ef918cd0dab5234892449988cfdae57)))
(br 107
(br 90
(k 5 8 0x2449520e0e76181a7477a061fd2a3dc6c4887f23277ccd063bd124ac343f90729)
(k 7 13 0x24a910ed4ce42792a40b69548a2a54a4b1b20a549221b43da44a93e92aab0932562a23415cf69125448aa4a38d9113b4a94561a3ec4cca177c5495949f222e9f2328bbe428cee41c34499bea90ce8aa56819f286a55e2c509380921818a994a2224281a7de23c47d265053ec9d7c890a7c194fa7d9529325c294937da261acd))
(br 125
(k 7 12 0x1de5b02862f6f2b84b3fa4e2424b27d1b8f9cc938be839ec2f62e4b90e21cef17d3b6288e9c52a9320a29e3f8b85e8fe0e4388fbc44cdfe78b352e83167ad890946f18f8fe999279493a47cad95d331fdfe77)
(br 119
(k 7 11 0x266949945708774a523ba42d51260ee8ba0c94a4e565154f19b578d9fe3b0669dcae5150e49a4e49d0f10f2911993a52ff46d0d9d894c5d0549d15237119596c86a364843ec34728b2295432966840daae91fe93c44445bf29629ec1dd27448a324c29a556a24a2256b113e4fd09529ca58aab)
(br 131
(k 7 11 0x871265f1ca1f41fc5cff2d57a8304a8ecee4b90e267470fc998bda38875a87d061744c96a4b3988907e8349caca587c98ca618d5b2d4aca8e49af50618a99d6cee0ee067b12e4acfe07e7d1c5263d8c54fc7596a8725ca63944aaf447caaa3b14eeab)
(k 7 12 0x4b0c6114c51f92f1714262a661fca3b1444a1acd8b85b087336f9dc3386aa566745d03a392b1d63dbb5174b89718b4705751d8a5b1172d863a38df258bd4a6224ecac4485b18d8a40d9b1b1aa8d876c34df40d8a7b0a9448f151494a8a892358a6693a4caacef1f)))))))
(br 79
(br 107
(br 90
(k 7 11 0x3ec34d8452c0c8ea0645d2147c39c760218d6b42e333707b47e0285902ab0bd4b6025ad4b4ee32ff0f67491f4ed038c838c852d7d83f51c34408874ad4254485a67191e4fa13b32c348fc65061cc439ff5b0d21e61a7f0553fccd3711)
(br 120
(k 7 11 0x4ad110fb8aa031747c9940c888ad8b8fa1ec9945e4acd1158ba4a8c9f21fc9347d3386a0645c730694d8df958f67c9fc3da46221f644c3546c51f6496429587f47c8f9f60619488cdc8cc7e1a47c7f4ae2acb)
(br 134
(k 6 9 0x20c388ef1709129c44a88f73b9398898aed28c66996494cb3b865c85034b5338887b519f49c933808913149daa2c14465a4fc4ce7ec132c95cde42fb)
(k 7 13 0x3d8f93eb348b90b3e90ea910b1ccfa4d9214aa4490a2e45c7da4d8249501414419db150654e4a9466c32165a7448824e5b172bb25475f26092d47d0345e022a4913044daa260b16322043e8c53290252a447915a1f499628815287992b362232c5ec042054b1140d190cd88a068cc9643371822731d45496a2a88983495e919779194dc7b8b73b27b1f818df23288cb43fad2a5c544dcce2eff))))
(br 101
(br 139
(k 7 12 0x42e9e9112699a6c6a96b0bf0b4cc91528b595cb3a1f334dcc42fa2a3f4912a51f4354a52cbfc550376b8426d5618a80a068a0dc2ba6c873f66e444999de1acd1fa4cd118689d2230d55e3eeb2d620c4893a70c050f99881a7874a74a0a3a8185c9c499114667a8aa024064e40e3eff)
(k 6 10 0x4b491b450d293370bfc7d119bc0d152768c9678fc9c4e5333b8b3bfc9d484d593833a943ee7693205111c2336232722268bfc3467a474a999a6e6f0f))
(br 77
(br 123
(k 6 9 0x812ce529022ac5a99a5716efe3520a8b891a64ed8e9dd0d1038c90f4651d10f8ea428c87ed246454c74c124acd40cee1e47d3461b37)
(br 139
(k 7 12 0x9ecdcb5a7e81dbcb79378182846a88dddda1491ad3cfb8a87fd3c969fe98dacef4acfb9e9d67f2d643dda3ee2a779e20ca3991d7683fcfe036b9b8714365693156565e2b39aa8693124286d244f4e5b5cb4206d6b3ac7119b81e97ddf33)
(k 7 12 0x8e90f574cc59d23a7c3c9d933182772067f21e9eff2069987f4387ed5cceef1f688a061271d2767d8609fe5711465be2b6a4c75193bce5575031ca81c35fe0733ee773d3b48edad3117a88866a867a4fcf94658b5b22266840d65398ecce1f37)))
(br 125
(k 7 9 0xdf9b8e987b1487a3a3bcb3ced6aa50d11de6e868c126eb53562ee122e8e9170d562a05222e8f1106b552c9c8f9159985ea5e5e4951147ca49cb1d9b85ec55054753f93852e5a9cdc480d051f0833fdae2eff)
(br 119
(k 6 11 0x11f2ac951dc24f1162c74a2899a2d6aa50f62760a90a2e7ea2a16e3e5088b1de1acd2068a91d6889cc7d5b888910b6b530632ff)
(k 7 10 0x17f3ac758be3ac87bf8d43485eb39432729e5290e455d625b0b9389d88c5c9587fc9e768594f8b9150b59da572725c868815a9aa529ff1775c7c8e9c20e717858a0c2c8bd14398817baad9a434aa9a2ab1ed030a6a7ac7177f9331ff5b15987c2c515ee3361e90a4f3b9b88596cf718237d2762c743c4935eb84929324dd450b693b162e1cc39a05be82b365677))))))
(br 75
(br 94
(k 7 12 0x11f22a236431726447cbf113448fbdc23b170befb2660e1f288c9dde465be91051caf1722c93242fb3460ee10a19f88bcbc86a2a45e3b3f8393720654a2b3177a6c36a4242c4e4c30d446661e49106782a2b212a5da44519414449198dc55be4cb5c399de6b9f62ac979338ba3286c1c55a36d704f7594755c7c49a2e2bbec8a116fb6f89b2730143426de2809531d1e272c443a9455593645c666eff)
(br 102
(br 143
(k 6 9 0x3fcef15d729529922a485ca4155288b7c1caa175895b94a9358f13fdf7171fe0ad95c1c38becbe09a89284a5298790df25a2547052ff2acd646c7f9ac57e768d92c7faaceed1)
(k 7 15 0x8b4188b3bcaca3abe45c869027da8f3f0f17d932395a252916699688ac8440a9529345424dc4ce2f6f2b22862e4850d7d896d652768a3b3f88c1c3a8930eef92a5f6d70812a50d0d6d1222e583868c6c54c55111ca8ac5df6ff142486222a5ae4dd1b47472bfd157d8859dca1137395366bc44459cb1595b7c2df0d9986b3fcee08b266531539542394fd2430512b94c547dc3526ef))
(k 7 10 0x10545cfb12b1d15940c8b1aa9383b84df13f3ba061dd2d23b036f899ced037791588a6c22afb41d1f86829a2c3fbed1f8b8ad81927063154cc34c7ddeff12188a368a90586875818655481fb7c35bed2ad7)))
(br 107
(br 85
(k 6 11 0x1bebd11aa93fc26d6a2d523170f96684157a731ed22519de0bd4a9cc7b5a97c6f87fad4a132e2e126811bea92567e1b4b577a1c7c8f932d3a4c92a5244492b1f092435179299aff549de77)
(br 81
(k 6 10 0x2d43fd0746cef3f07f4094f09e4cd9b3f266ff0c23ec7cee18a7749c34223653ba0a3c49362be46691b8f899c34ff3b87b26cfb182aea428ac6e224a526ef)
(br 77
(br 63
(k 7 11 0x32ccd126f93bd1540c14a8ac450366c5c1e4f9498b55090d13d9648c0ee564966e8b9e44ca4b3f819b462a06499969529e99a1a07da69bef1628969be2b9258241d1140c7c91199a530d0c594a1b17669dc778f9868569a489304f920660a667ebd)
(k 7 11 0x65a74948f70b7035aa546089dad4d2304932d8b4bfe06a908e276061ac60a33037f9de30481ad41a56a658bc4fe764fe0665bdc9e6d1035492a4acf94165e5ec9ba671727688a7a8ac0dfe3fc5e96b3d4a42d5ff154cdde671327da2e2f6660aec1888c120b217791118b1740c8185f1b6f82750e5b1299da468b843b0636276a9969b4305be910a96284960ccdfe77))
(k 5 7 0x24278c7c95a2e1230d2765e5f2ce2462eff12a3b892af4953e6567f))))
(br 67
(br 101
(k 7 10 0x11726c4da956f106344bfc359a75a0e464988da335030d455174dcbcab24a4c6327b84daaf3b0f73b917374be1a2928ccdd672ae7ba8e9b818c110735a749107bd3ed60ef8391a6ca0919434fd949da7da4e2eff)
(br 77
(br 127
(k 7 11 0x11b43c49c54498a3408c13b8c14dd161f4c52d4fb54c348887744494a658ae516a1151fd1e0e21f6b9b8fb077178753fdad232869f170179dd8245622ef21a4de2250b444c69e8690f8a8889f4a7c356b03)
(k 7 13 0x40c4c63687a329319afb18a2859a4a451c8e1b6233135cad1719a81a1a434306f61de7e45c3d0725f030e114a8e9890317a788b27e689170f48d034be6e2049ba4d034ec509d29887786cfc4a716335032862a8c8cd86d3c81a7666b7e56f71aa2733b12b0344515609450fd90c0c194ce9311594a859aef))
(k 6 10 0xc5284a65ccbe24cfe49462c5cd135c1c1c44698ac17fbbcdf0ee7b906275291ca3bbfdf656c4e9027fa849b84393a631108e4fc1645a3655a4ddea3)))
(br 111
(br 77
(k 7 11 0x5ac88cac7ca42f72ae21e7ccb4b5a9a98c45639b855cbeab95a071719a8d91d1de46606689f347a798f13b6a92955a374716b2fc5e5647477c3c4765a7fc5c459670dacd7283fb35a31113b46d9a1fb194458a90c0e6e672667ba3681a1e25503206989037f9378bb14999021d4793fb353b1f8fb46ccbcac5966e4dcff3325af74ec963dcabcec90901819a240dfe7ccdcef039dad1d9bc5d2677)
(k 4 6 0xd10d1669fc779110d71f2b6fb3fceea3))
(br 119
(k 7 11 0x11713f8ac1c56a442d54a1ec9322a676697aa322a4444f67241e2a81c756a4453741c98a22373457a0ae8bca4671f24ca4c90c0d9a9b04f628c560939464408c254926912924a526a390d475fe93b35463e48da44869da82a227ea0640d337fb04485ca525f282835a4ca1948f945c8bca61a81b353677)
(k 7 12 0x4ac819f2cd252ff0eea31fe818773e4988774ae1a4363ecd25e95a2a87bacb48eeff49b2c56e1e9784f57d2f19a8eab73f23b258392919b0541c3b9ff0f0c32f2628ec0c6697a86a624a486dad8b49c5e9e4a49c9e2bd57445a7e8ebe4204ee4588b25c34b9b17039b8610772dcfc8192a3b97a689574be2e0ba389861a93102689370e2a13a5319fa1a571157494553e6262898e54778692e569b))))))))))
(br 94
(br 123
(br 107
(br 85
(k 6 10 0x14b0d454868b5a08694750227d2227e43192842a6664fe822253e3fd73458a92256b0110b8ca3a595352d6029084d4fc5aa3d218ab8419dbe4793e4cc85484de24c959bd22f9)
(k 7 11 0x12f1030b22d271c44563292a16e11278ea2a2a647010daf90a94b63224b2d7c92129e2b5be5664a3856b19818a926c8b23a99a3e5aa7e033711f29e4fe671d80a4a52c47b2d235ae32ff13348844a7e020fe449be9f608810c14d9bcbf0fa459369f12230982809f2970b507e3280a3d530d))
(br 77
(br 71
(k 6 10 0x434929e2152572b69f4bd238cbfc928a4bb61e4f5258a8ad93f374be32e1141404f948a2a4c9195a8771aca3548cb4dc37d3de31d)
(k 7 14 0xff1dd172662d49baa57f6716a2d5f219552096a9789074646f15d3f2acff4b9234dd0345c70cac2791d81a2f793f8e13fca91168d0579b9dd3e7d26e9086b0257095c9329eff1ecfe35487cdd1d4fa849597e7c87f9fc9ba7e0245d1978b141ad6a1cc6f1ed52224509a4a5122f93f89bbac9592b4de668bc748c97eff4b8a917e911825a9521dc8d489553f0d))
(br 71
(k 7 13 0x1271a2b50718caa42a61a4de3283bc47c95125ac520ea7a6ef926e53e6691a77011638f99627e6e978ab28e9e9dbc63a2ac2347c1f90b0fe0e8f9ac1f91d80a16cb93a4455877489464589ca44b56891f2666b4ec48a2c2d64ecb4fe0222b012924de6a9dc7c9b99627d5645c65e2ff0892d94627c27ce75b3d92524a76cdca7ab71f5582d6333724f0b1562fc1c9f9571f3585f49d16e1)
(br 95
(k 7 10 0x12548c449f32112b86bc486a42a29aa24cad1aca97890d12b25899b4946f152c743da6e4ce0213f0d688d14cbac688a9454b5808d79ac9778946ff27e529a28aa2e3c430ab4b51ed2610aeb1ed3e20e8ca0485bc5253fd46e1)
(k 7 12 0x37c20a912d880c35d69f216ab27e244a5559be294a0a7f2b56c45d56ff09e95a2e7fbad2e3ac4ec7b489fe15ad12a5d697316ad91d48501073adb45d69f1120e6eb9faacef1f2ce2f84597c2b96b379ae4e868a9284e1405d658cab202eb0d6a33fc1c8f831a4dfe1e5d647cd1404c0ad63c9d668a4468a327ca952ecb)))))
(br 128
(br 95
(k 7 13 0x68a44891aeaf0612664fb84d128c125fe99428436826f26442b45232d15e45d5944c543fcd2518a33fe321aa6f5795a07f8eabc9ea44694cbc4205a23889bc6447a1af93fd223ac45d36d7449034b4aea3b1b3fc44c5532b51553d91a2b89f18b1d0f18fa0f413786935c30a6c7593646dae7a9fe6b4c8384d7479ac37a6d6a46d314851d3fe2e3c51f26f214ad17385daa9)
(br 107
(k 7 9 0x17d0b2aa9f9559ba1a9f3e454a7e5a84fd1e9b16a1dd12ab9e9ac248869753e283394848b55c145595e384a5cb47095739429210c6af0c2ab0c68f91e9f42d220fe379329f608ab4747b42c31a7d6a95)
(br 87
(k 6 10 0x7713b505531f41c3f8b50c67f4c83490b1527eb544a422cf0729e838ab8fcfc31a3d229520e1d63d9dc55c1c9b3ecf94883fa5532a3)
(k 7 10 0x9ba6c2463a70a4e9516a38419cd6914aa0a4745d4d9393d455a449b3c54620690a4435666f51364ce2ae11393c6823d52168c9c47d2178a6eeb4bc1c1574b4a8957d91f49d3f4560a4dcfb265464e422d529c897264ab9e9aca486922d569506d709e215d52474d548a8d1e26b2726e8f8c5225f675a543ae3e264a97da8d3eff))))
(br 98
(br 120
(k 6 11 0x146a91fe910979f48cbb4797fa3c8c92729546df22e3fe3e8889124df64d851a447d9e60eaf0955794a3fd0b40d0d48902839f241c859fe839f48cbb4df5485b0e3313fc99a6e2ebf)
(k 7 13 0x23c97847a657e519be4bc4dafcdf20cc44bd1e0de8f26c479ae571ed7e6fa04af0318de8f518ff828830ee811ca8f28c7fa7c730ee7b2943b9ca6f5fa4437e7224446d224da8c8eb9533111122bdca21e9f236bf0adafe629b0f28ba3282a1a87abc93b5d52f9))
(br 118
(br 107
(k 6 9 0x13f0b1252e96a52c34408d63c840c557eac852c36431913d3c89ecdd1b4cc44549195a89e9ac7fafca99689ca32ff12f4c6d30d2ae2a0794fc450b2ea92a2a54c3642e1)
(br 95
(k 7 13 0xb523290b4427e3211f195a91f12f0d909191029727e89113178ab8485847c961e47d0f4551786852cdc2ba2aff436322164b21f370494ba6f0d90aa44f89da566fa7e9729b37869331c29f88a8e27c991653c8d2e126e35aa40d64b1ec9f4ba96160f25f15216d3e88b849b2be2e47d31276a5c65fef1)
(br 79
(k 7 10 0x77b04d10ad3c953210fb87a3c908c1445de579c2ab1de2bc8fb84ee4c4e14462f0d10d98a32255c243d278887747c1962e8fb853149e433712248d3149d1545d824951528dc243c51aa52734632ff24e21a88c7d5e1e49512a832069b14b2ba3e1e526fb8b91547c219268fc65fef1)
(k 7 11 0x119196691a20bb374d9e251a7f2f24e28622122a32ada219c49ceea360bbc938ef1e28f55b7c3c92123703445ea46481bd415cf693c45de4f4a30a4bee966920a788ef8a8ef8ccbdfe9711e144505f72128b2f5487f8953b92f47c7c87a421a62e88bedc23fc1de1a90a2281c7c9791f7dc5de2af))))
(br 133
(br 107
(k 6 11 0x4347f13e454bf54c648693e5252a434b5454a95f956e11375a91b4b4ab9ec450512612a5fa44a926f2f96be43e9112944baa4b586854c7c7cb7d5721)
(br 95
(k 7 11 0x3c44fa4d112d446d6a8abd43c8773fbac891e28c85907e9f9f4d15182720e4f5a91247c9ba4cf14fb844c85a92d0225e3610b1725d218689f47845cfe5192c9ba7c3e4798b8911e52e9378a943e94aa9)
(k 7 12 0x7d91e971261dc9fc7e3a93a443592a395153c52751803e4b9fa5a97d8c23d3f2ba5f271478fa5e4c952eb4bc1d0f1ea4ad4a7588b9493c66a88a441f2fb78a1a28d1ea53acea3d447c9ce13ad1229e97cdc489064852f7d9971737d269f)))
(br 143
(br 68
(k 7 12 0x14512f0d09182a1ad1051552bf4bcc15661a184a0aa46a9564fd662ae110a4890f998a515e7749d0f5492f13e796096a4cc6427d828a860d048d27c7ac567a4557f111f62a6368699607b41aa57e4351b12e82905868bf1de36a9578cb1d66bc353e2aa689be970a625ceeaf12254b5d5721)
(br 73
(br 84
(k 5 9 0xad23c6b9153fd5137de2455518ccbc8a8ef052c645dd66f8d5434fb578a0dfdaf21)
(k 7 12 0x4f48eb85151c22fdfe7dbc4b50509ac78a567a4346f9a311305473915e408bf1bef1488df1f4b56085aa144bb04a30ea4b8d66f8ee9168c643fc734f8611969ea7ca523247ad4fb709391fe9f688771a28b9f69f0ea7d9bea50fb419beaf7882b9aa8e93d3edfe70a5c9bb5c8f0ff9ea2243e426ba7d42791ea246322d4ff88a2a28cd76087fd445fceca1146eb1119dabde299))
(k 5 9 0x13d2ac6b9fe55b048886facbc4bf2bc4a92e2bc7fa7cab9cb8451e2245de299)))
(br 68
(k 6 12 0x1454349f2fcf524e6b97e7fc64235fe49c7f839f63fcb5485aec111a3fcbf3e893b0557111fe52d2f2ac8f32d2e4bc954848f6ba1e1847b5f90d1af1b3fc4aaad5e4353ee1)
(k 7 11 0x1050bf0713641e72ff1424fb5c10751a867213ea13c88f3fd072bc9f4cc44579fe1c44852eeb2be0ef12562fcf24b8b52849f6b959266a322e4951f3983b845f8fb7f9de2846fa5c8c97e9b0cee1232779e270abe8e0ec9f32c78bec4fa6c98a924cafcef8b88330455c44285d61e55ef1464506321063dabcf24855250b860e3fc4a88b434f2e12921e61ac11829095647aa5ae93))))))))
(br 95
(br 82
(br 84
(br 98
(k 6 10 0x2bd1f25a4c61e868f78b91d42e071921e4c50f8195ef913b2be1a19e161ee4b8ba0e519358f90ef1)
(br 78
(k 6 10 0x258d73dcde9b07e1178592c9e45cf93dd0b37a0c3dcde31a3c45ce610745484eb258691acf931a5c6581a96dae3ad2e4edee9f12f8c9e23d4af216522065b2161687)
(k 7 11 0x345514943da172d40c4aa6f211027891945dfe828c1a161a19c9721e066b1d6398671cd3608f6593cf65188f10612d2e479a42792e47b2c4852e47c0ca3214d6f70f61ed5e8190a26e7fb2c857b94920e41c84a315e31a2f2f1460cf67579ec758f665a7e3e28c258e412d2d2da1c7b2161689)))
(br 104
(br 78
(k 7 9 0x4522e88c2c96871908872173b3fe2289085868f183842964909c489468eb07af73d51725a879e28785ca44350a4c90312643cc51785842964811f47b92e714fc6485a2e49498a76994993126e9ec2e06335318892d46deaf9)
(br 120
(k 7 12 0x9691725dff290d62b31d818854ee1aed41c4ce1a2632d8b88b9a60683a76f7126434ea44890c0cac93294cb54921b4f3acfe564498c32926675c650a2ce4f51c2c85ab22b291216323ac42c2e520ff2942d124a50b4c93e42c6b4ed471f)
(br 102
(k 6 9 0x237054849592e0fe3990b1725e529311121e520fe8146df245c83102872261b0b0851fe524b525215318692d4344cca48f48df2f7)
(k 7 12 0x14912676c644fa17111c2acc3439a1a75a7609c8785ca48ea1a349f22371f4989920649be5ee4150d449490d649c648926e86be51d9690b2b30d27a7b9ce429120e45c43a2f293fd262970721a8727d0345e1626e8dc65113e49990b0d21ea2a427ca3b295398908f7593e20dff192c24364af9485eeb51fe9490d25c399ff294991126e2ca1488a244692f42ca54ee5))))
(br 124
(br 123
(k 7 10 0x43c95c3492a6f2107f4c8d54c50242c7b18c9f257172dcb453c9e16b0b4f8c627c9d1cd4f9585b2632d8b8d6932328ba4a3363a5a91d28a92cee424ad1d45ca5c95e30312b45cf22248f5a9fa1458ba0522cb)
(br 133
(k 6 12 0x13148c5cdf1fa991be5262ea7bc4a720e53e2e41c35a9d1740c7f0d265a5c96224f66b8a7c0c9fc449684ccb62e889be3c6565b43a049694e819ae4b4a7b2e2e06b177892e9f)
(k 7 12 0x9d081a2a630312257bf4b992343eba6f8cb81c847093b909ea4850f25d960a7908c2af3c5313d496a053a25453a2f2119b3112e6f9c435ce17e8e166a5a3864272984a29fa55c998bbc5272923645e0653ca745c66c45254e91720688a65fa20e44c94a3c5d03445e2c5)))
(br 120
(br 79
(k 6 10 0x1f43c8fa14e2e929d442d119984196e2e9d26688a4ac50a3053111a50228ca4c443da4cf2ed1111d9334d9d6a707d0b7178888fa7f11769ee89)
(k 7 11 0x693f42d9270b2523546ac6dfa12c9385cac3c8d253a3a449db0d2b24ac9b9792b4b51f6aa3a26e5b1329385c5c266162663e53a3a0f31d4b5db032424acb623c51ba47ba3e85a152d14e8e95f76a77118690d4a4355fe10f7f85a1b2d0971f137118b89b2a276cbcd51da3aaa31d4ec5fd06474d688c2e068111734869498ff4a51d8f8abc352f53a06e5))
(br 112
(k 7 12 0x22e9114d90c34f50720938bca4a73ca924ac66c5d124cbf4ed19612242c6485bb5118b917214ed11a91869ea811d21946f3b4f24891f10a488f33723c9099b0d3a8b52450d3f46aa1a85538ff33486a15129f)
(br 116
(k 7 14 0xcd10d9da2281c8487a063b50d2750390a22590989c53a544cd88a1a35c3aad4a714d17489513b49d9d4a71c432a450b3348902b859ee3892e42dda9d90a7c4dd0d8b90343477a1a40e1694a74cda286f10b658d58fc5c4e911a58259a4cb3990d4b93181a9c4c6f61ab312073b4ebb6428122e41ca2a4266a263e2d41b92f98c5c8725d3a484289298893e7923a9108546a3a878c647d3e8140d4ee5)
(k 3 4 0x593fc49a744ee1681)))))))
(br 79
(br 83
(k 7 13 0x55d4f17c911e2488571589db85070b2961dd5210a54cc47d40d157a842902c10c6f12b431aa48770b2c9087ec7c2ccddc27326234982628e90f587b052126272aa5023144ad2fb4b04386d2a9868c11fa856a90323a81c5c7e9199ecbde24848e8a88d4ed98da48d39498c447296b40cfd44662c54f66e9b073a289dcae1a4d8b7a6b3b8782d1530d152f1274729419590d91ab6244f1889ce3eeb)
(br 73
(k 6 9 0x3a485b5c275824ae2e449bc38489788f13fd82ed076d6cf62cf5b85a8c1d90f858694d8ad16c8a9232b1f47090d76a6cf98b9371c27496c7b3fc489d247a6deeb5)
(br 78
(k 7 12 0xad35c4c9524d4ed6b95b4041de1f1f45533102d726a7c9fef79d96c3b8ed59d524b93728af753d1709940a1c976683ba42a92d2829f25b6bc2c25d327a8230dc8fbfd52cb22a1f483548ff3b92e6ba469592f9989da8c3466a888a9615da3c451d5d3f43d327726a1cd52978f81dc8346aa4b53a43ba3e518b6991a28cbb5eeeb)
(br 98
(k 7 11 0x9bad44dd9a47cf15497321f5b1af334ac78a6f1f1f2f79d96c7f8ffad854bfe6648d337b8ada8c9daa63e7b26e45e8a0ee811830d16b11669194444b4b6a96b9e30b1f224499889d240d173e51526248902204ed0fda440b95529b)
(br 68
(k 6 11 0x25c609bc8bbfc8a92b3ade290bb4991fe344ff10ae13e48110e4951f7582d215c26bbb4ee1dc47dd66322ecb46aa43d85756d2f75922668fa4dc40bde162a4ad9f43eb5c3b93282b34918fa8c9b)
(k 7 12 0x1ae205d6f12648e9ea1032b26dc275ad47f90e4d8ad215d6c1344524d7859ea3e8e62433f48d2f1332b27e20e1a9aa4a8aa431f75840e4a4ce1e354daa4608773ae167b9da4848520223eed9bb04102ed6b919709fe66bc442e2e76ba4248cd3ca655a304e91157fb845b6468ba5626e06758eb8fc041ee6e1ed0f0b25a8188f3fceb24474a6e7a51bdd6a75))))))
(br 76
(br 84
(br 78
(k 6 10 0x1e46b0ee25c7131a3c8508a3fcae15cee25c4bbac967c9f4415827492d7c9053e5154bb3483a1615c9735b5c25c8f1d6879dcc62d9f2af0862065b8595b8d8429574fdea81a2a1b9ae4687)
(br 98
(k 7 10 0x1ecf9232439f23e49abac1aa6e8a8123a475d25148fd750f9a9f242d3b26e068f13627ea32029b3e4ae4d4f64eccd4c434be50f1b0eb4c4d7b49466688f10a87334ef290614d90f405299a883819deff)
(br 83
(k 6 11 0xeb1c26310f9a9ea4d4ed455033d4f9a2a042b90e1855e7a82b9dd2b21dd72912226ef5358853d5034d95f1b2ce3ba568b936579f2818c640d0ef1)
(br 118
(k 6 9 0xe94052925a34c64858d2819670fa6b925023dd0b78842d24f547d1740dfe6b2524bde2858af3851f0e1578962a1349b40c695a870a02ff10e4d8773ebc435ca50a21f2d4949ac65154a5ea57)
(k 7 10 0x7fd052919635c874296a82d4496a2e1468527f15a0967949314ae0a1fe7727ea38e9249b9c26b92346dea8bbe43d841b34699487732d034793540c7b7f9031dc23e4a8092d8ecdc3e59a47dae4dca42449b9290a8abc44764a45e2a5450382bfcd6f7)))))
(br 104
(k 7 10 0x448ca3ad3a789f47a91d8f8f1358eb4ea44415118f8a3a6e4f126778583595c859dc7a9bd3acd1ee9b2627a84b3d4ca21498a36f528b1d11142bad8216488a631b7e840d0ef54e91706d1d5231d23e65bade2a7)
(br 124
(k 7 10 0x709e2d511b43dc27a82b8ee7aca43bc6d9a6ba8ca8a2e3c48b93a7aca48dc05aaaf22e26ef58ca4a88841e16cd20ef54765240c8dc7441e066fbd4e180951236816288ca4d2d23c47c749492b40b35eeb5)
(br 119
(k 5 8 0x454cd2d49d0ee8ca524d9292771b5396ac127646d297a86b2531b7f93711)
(k 7 13 0x14546c9693657a2b011c28e89353b04cd1c218d4e37c3bc7d5e6b90ef1042b854e29cad3343bc7d5e202ff5a9013c45abfc5aa1e475e296a2ae135d1108a3856acd1aa87a6d031713a1e29318dae12ce94459a7f8f71ac4192c7481d809fe9348945106124d6f5098a3b1b60a6cf15386b936c123a6b92335d0e6a9370113785a3b115a89d19a6a9226d12b8fbc447cc647e5635537014455f03)))))
(br 106
(k 7 12 0x912543cabca728c3495e1e4a489357c0d0d13a57a55222d5130113625a909da8aabdde0259b5274581a1ae90937f89b232869127d51834a0448c74a489d8cbd54ec1036923214a87d08aa25023dd0b3f50f4aa9d825ab844d84f49153bd47494e3ea2eaf4e8575029320270abd6af9)
(br 112
(br 84
(k 7 11 0x83ad51722a1755e23cee8911e8a86b869364b61695bb47a89b42a9c8a8d24a44294d8fc04d6454772023dabc4acff8aa02cb449ea2d64851540d14a2a1e8aa432921c1dc6343d9643d0a47ccb8a9470d538ff26e8fc348fc2c758f6ae93b86c3c1af3b86a567ac543d83d9dcaf86a527ac85da8d)
(k 7 12 0x1150b4a84aa4d0ac121a911ea26e951158689585b04d149a8c37a2e43a1aaf10a3b4754987122e1b5e2909470b19a7e9a47b0fe60a352aad0955788bb45364ac466168eab439929304798590b174d27f8f69514e405ee7fa36d109e46d29204ba52d4626cf747be526b5))
(k 5 7 0x184514ef74ad43ddae2258af1040c363a40dfe243377ab0426d0ad1))))))
(br 96
(br 79
(br 83
(br 136
(k 6 10 0x3bc55c9d0f35c7a9552045a5129c9766e1761b2109bab8ab32e4e879514e50f4c52149e6e870eba5a3e42ca8a733d52d35434a4aaa8ea6b219b8d72571747de279)
(br 147
(k 7 11 0x87b2ceb42cab354299964147aa2c873ac2b231ea4885f3c6162441dc565f7d8829cdd624485559bc4743d49182d14e62251d264eb558f5245aa5d2020ba5f85873245f64dc98bd4e14591f759963844c8de9129244a1d56ed29274a1e68a063b44d0ca79556423848fc763209a3ca44d7828d78a951525152064ce0b2111f82c65ea81)
(br 125
(k 5 9 0x4343c6571d1c243e3b1711743c754563a82a3e45c9cc7dc321)
(br 158
(k 6 11 0x51481c5cd54ec7ba0674a1e202f743d0509b0348c74989424de3e3bdaaf520a4650b8fa1eeb1324849aa651d9b899475157890382b5c81a42465157b9210ce49c0e3e1dd214549bc0e2ee1)
(br 59
(k 6 12 0x9b3d43989dc151940c98c35360e6b38edc7cadd6f70c53a536709d6515ef173bc8e9373148e9ef0d3b4e94d9d70f2763d6ce4855613b011d2506430d43dd71f)
(k 7 11 0x45e6afd41475a570d0a4bdea24368b1d1fa6f9de385318ba668fc549d87397a66a4a3e0daa96a93b4ac9b9bc843f4d5909ea80a0a12305136d53b476b861a2032b29f1743d0312f4cd36406570d8e90b20285a3a82b7c558eb50a769bbdcef27626c879bc3c35e1680a667bc5c3f69))))))
(br 107
(k 7 12 0x404f7314759418a9eead28c5a88149d2d3f456c46161a48d44602405113c4fd62cdc78a222d6021fca928c9fbed198a917414a38f89ba329b7bbfc4598a2348922ae10693363ac5548695aa0b0d1121bccd1151dd5244a32819a8cd202a34c91945c9bc2c8fc345ac55c20ee992628cab60a9d)
(br 77
(k 7 11 0x889fc9322224e3b172eeff2ee514559fe2e59dff1525e6f8f577a1e7d9234451d27a90c3e6e7486a9e4a2c8450a1c3ccc50d156e98bbb44091d4161e2a5057fa562a446a22cd3a62ec51318e9038c9da0a976c761a2144ca84748d11dd525aa4c4ccee36898a65175596ac522656f7)
(br 101
(k 6 10 0x4cd151023353a62aa42aa6e868ed19a9d4dd5a2223bb355717105809da4be3e8aa2e4048bab5156682f4392aff)
(br 125
(k 6 7 0x1a29bc3c3b4f24a8d1242ef51a442266e1de4e484891524ac7e2ee11498ea2249e2a4163e2562eff)
(br 119
(k 6 9 0x1314344a92266933156d12651744c7c4c941668ab22d337fc5447c51cc5fe4159ac52222428fc150f4541ce6e93c45ea2aca34c5feed)
(k 7 11 0x53c87cec4ce1a2d61e2353d15b338bbac5496a26b0d277057599a53d0d3dc499faeb21d118b9be7acac16d521d73324e2e38486bac8b90eab7b93322ead1daab24e6e1ee371ee28d323dcb73b1ee54cac40d670a6f77f8f709a7ec5c8ba644eb459aab2564ccab378a34c8225463b26a8ea235b6895b4849ca42f776bae3e77)))))))
(br 85
(br 119
(k 6 10 0x2224cbb5190777694e456529b22a14d8a35915768870f67751888c9c3bc7e0aff13249c8d9ec51d6b90c0cff415da25c7ea1d218a834a832128cff2070520682b563ef5)
(br 83
(k 6 10 0x1d6e93f51121c3de3e22e8e97d0223e5f70c3490a4e75a2cf50f7108be5dd474dc5721dbe3d51d414a0c84f73a63f0329e3d60e475030d28ebd5be7583ac1485cf53911d3587582a442ebae3ed1)
(k 7 11 0x12b11668a663852737cfc669333b9ea7f19a40cee5486b15980b34a368c7c3460a4759a2f60fe999dd9ad18fa0640c9b9296882f8bb2c91880b467e5062f0722d0eff23e225028188b8de9b12940b2d0e19a9b3f826e7e26ccb439bc4d850a6e2e7f21a8b9371430d4dbfc548a1334ff1f3bbdc54881a5d276891b1ee8187f68cdc21e0686901668a9205ee8acad36df)))
(br 83
(br 76
(br 119
(k 5 7 0x46cd510f94a369b22e9a8698290588b5d152c210f654be364c51b47c9ac3daaf5)
(k 7 11 0x1eb1f37d051013790e97a2a4906d498fa4651d3b945275eb0f1017b90b97a2a4ee0a4744dbdc8db5ca784b7a8fd85a371f0c6df4acac1b596149409d4de204fe4aceb42cd74763e35d1f509273ec9b3ae1f1726a8290543d361fc6f21c94c3d0b7584da55058e90743c51c7d1b4bca0c151d7ab447088e9b65e42c15e7a97c6c97bc4de257371397a92f98c6c98c75be26e1f03))
(br 106
(k 7 11 0x913bc1253656dd73b232979be879de851da75a841252a549def521a839de0cb3121cef262869de779d8eb1528ca6c9142917484a946475a54a38f83bd533115947ddf1910554a33217aa049b87ec7cafa1e6fc852a4e440a6c4aa423788387bac28e1e90b861a474f541c4add61de431f29e4392120dd67ac3d5293)
(k 7 12 0x9110a5f10243d525a874c342fa052b345231d0578d89cb44a98f88b87bd45151b484a93de3e4348187916eb27621681a782f9f474a14b51d5033c40e72185a563e2a4949294863a810858ec361e1a44e90a21a8b3488540c9522e1654d3c45e1634c3c4a92942886a059609e9b18c6b81cbd0ee1)))
(br 81
(k 7 10 0x5754a6c9b9f624c9983a5c47e7e10e99136d53bbdc8e8954988948417c7d49c35c2d71da0878ace48fc65fe46c9d7a8cd1ff192b7053b49b07f669371512246dae3fd0e4dc449792d76a2a88a824bd5b8fbd532ef)
(br 75
(k 6 10 0x22d6f1214588fbfdda9320e0ee89468777b870a246920c83906870f67b9da99a6daa334788e135d3a83106cb0df418594926b4ea027b9f5320e70721c6fb3425efb1b93383bfc56b5d26a9)
(k 7 14 0x15f1531f70b5c4c952ff1be3a44ab5dc20fed73dc5710e930ff43b5480887458ff3dd1d1fd2a3d5de995a87b87ba04eedf09e808ff3dc9bbb50145dbe77a648e8ff709691a24f1bd171518ea328ba1e909ddbe931fea78ff21ec53b4f54550121e8ca2af74c921434f53b5c277836b147fbb476a2e8abdc896aa1d529b))))))
(br 90
(br 79
(br 83
(br 116
(k 6 8 0x534649e9157693745622d71118fa2eeb2428789d4de2e44481cf63ee122e4550344491c65163ee1642dd727)
(k 7 11 0xce791025d23d3d11d4f4f29c8206925910a9aa23191038ea7255d4b889e523010d7408f70f276c9ce58c91d404509eaed90aa449e3247e1a7a893809fa27a872b6439367988b443ee1e80a228192f3d6168b8f522c80cac90c2e4e142a51031d7bbe424d02204d288885c3c1fc5d0e0e4499565910a8c9a4f94a88342c47a2c9b12742aadee40440cdc0b2734097327a85a066e6726a8f9f281a3cf2e1))
(br 107
(k 7 12 0x10b116b393621c5d62c648190d23e9d528b0c550d76ba48c82ea863a0299ad747aa0532214af435210bf1f13d9ba84f576c049fa2e7f8818aa424d49a90274cdc7ba2aff28d213a9150fd8ba4a8ea43373f8794e43cc7ce92072110b52d3b81a6a51a5690c653ae121a4fd219b8f2939012033d3351f28d212de8f927859de8aba4ea1a4993a5211230d3fd153f8994f44ad32cd28d8b11)
(br 119
(k 5 8 0x3446a83d49e224ed271f11788a4f151277c92728e22c51168c9277487913743a64e9889feed)
(br 125
(k 6 13 0xff1db2f20223ad1444f93a5212ba549d2ed3161e4053347dff371fe8e8d113b213161e314e98a8aca427ca930f85c9c444a4c85da4862a23b154852780870d25218591d25a9cb863f17)
(br 77
(k 6 9 0x88c5d0d21e3fd0e4545acff3d8bd3c8b9fe0739ea071722eff8084cc450162cdc748e1475aa8688ec84668b5bfe335d43e6ef7)
(k 7 12 0xeb4048ccf4a30ead10a69d8ffb9a172720624d5b7fa1e1a2ff9985b56cab8f888c9c29a1d1d3d49385855ab71943d0b3b50d294509c27cc75ef371c280a224846293b279d872a7b17858a9ad86296c759aa5a53da29d31710ba2c9c13a8092745408358694217ceb6abde5683))))))
(br 85
(br 124
(k 6 10 0x474c7a6643c9c91a4f031c22430744a4eaf19a49917275294db7c475174a96790a0e74a9c66a7e27e8723a7f4da4e0df8ea05275385766ee12ef1d10a62e072747bdcef)
(br 104
(k 6 11 0x10719a47d113d503272cd4a60e8f252489174d89349d0b4790edf1ea8ebbc47c75a091f11e95484df8590345c8ca55218e90b47c8924329434d2a7)
(br 84
(k 6 10 0x8f9366f1fe1acc51f49511652a24de51b5c384df4d9fe202ed3d5ae0aeed77a1c669ae51c86d9c839ee8fc0c76bbc40a2e32206f73b49fc7cf57092d2042147d7093210f034092462a2e028f)
(k 7 12 0x1070aeef45ce50d74a91e3d47f9ae7aa048b1ea4d5024c95e95448954748ca0511264d548c048b8551ae994a8f725688b5ca7458d5116d777ba49f82fc7caf23e53c856b95f2b4a843a6c83a3e5acd602c839ac9b7ba7274a1645a3c0930b4094f45a9e06e1))))
(br 73
(br 83
(k 7 11 0xf52248da568ba430110f9089b0ba56c863a43dd6a91de47e76e913745857a2e7323dd224333143293dc27a3df21cc94a172121cf73e419ccb2f68a94318878c8eb7495e244f72bdf280b5445d021f3175791e8592114f85c5c85a6626d1941e5247be50387895902572423ee8a6940ca2a430b8f842c3d212164861e83aa5aae1)
(br 87
(k 6 9 0x4abb4d522220e9b81a643a60e8f9170be33a0e694ab84911f60e69b8b89d3549b0f27da3e0ef910e2648fb54ed45511749f2ef)
(k 7 12 0x7d93c8ec5cce9b22e244709d24aa6dee335de3dce17f9fc529d63f946194758952a5c268bdd36202689c26aa6c8bb2dfe3ec7a9aa9b77a1c7c9464a480a0511136d13849bc0dfe11927aa53f25286a32f908352b450b21a6462b037b88c9c2a92b6f90eb68854a533f70a8e0e21cff0ed889d27ca6dde8f)))
(br 76
(br 87
(k 6 13 0x2523a4878089e9d266b2c4eb5c87224454fe2ba6e066d2220896591ee94eb9476a8218c7491e57476227cbbc34843c051223d1d3e4fe95)
(k 7 10 0xf710edf35c2587fa09aa7cbbc7f9036a86f444f96f82ba2c4a4dea9202956b9ca3a515778f73bc7c88b2bca4404922bc6c358fed52063b5522a60288bfd0e9b23262a02505017b9fe1ef1940552475197c88e9b47aaa47f9ae768e13e5197ba030322a10e6d88bbc83b95368f))
(br 82
(br 83
(k 7 11 0x3bc8b42c8714242c43ca4d540b8472897bbcd232c25a2e16709274844490748a1a8b6aba4279de659ee429361225908597a049092787a2c21502f72583554265a2c6590a814392f3a4e1204978839da2e45a573314257596f731be48d91f444819f2868972f358df1749ea16739092923e42c649dc35ee20e4524ef921e6f91f0b3ad0ed1)
(k 7 9 0x2a43fda2465f2748f94ce1af71de344fe3edbe10ea96b877b4430aa48fa2431bdd1ea311235c8745822b44f94e90d21a125f29093c909a28b23a1be0634aa5ee9b11e41d174e8ed285de4ac44ca5f2af))
(k 7 14 0xd71ee7ca3c404a922c956b947344a9405fe4650722d152a4ff45c8c89d95c0dee9b1017c92b4aabd0b10a10a68917292b835974af214e622d3a1d64f40d1e1bcf923c4a6170f0f94ae52908959ae068ccbd02a711e8ca427c880935549f28ca42a7708eb1f215d529b127818c6af3d83cc0c57be42454e202f9509467f98c20ef77084890734a854e65a2c509f265a04708e120e69142eb53aa50ed5))))))
(br 98
(br 84
(br 79
(br 140
(k 6 11 0xd4b4a6d27256538f116dae87a1c81a4e1ca9126e1ee91336b9fe4889bc0ed22ae4e8791f21cff2441749a9b3bbdc8192b939273fdef051fe2951e1dc7d6b906a3)
(k 7 11 0x11f2168bc942063a8bc54528cd40aa2294b9b56630f2629394f0510a2baf785a064360a266cd3de2e778a8c343b99628a774dcc61ef90ed8b9ee1f6a585843be443bb47688f4dbdca31261a5ee43a961a12457b562af115e7f91514f277484dcee9b49d1f1338ea3ed77b94549c0badf40a2f1d6681cbb47f9ae995187fc9ca4bdc9b29e0b01))
(br 82
(k 7 10 0x47e32979f22ac4d9031925e7cbc4ded706b0f29b1c52687093518ed3dc4750248cd487923038c887b2d0341df24bd03136f742c92c1de28f20a23d220de3da46321274ae67517ca5245d1f0894ab5c21d0749bede2af)
(br 76
(k 7 10 0x3349b90343c7bc0536df1ee4d9be0df2b9dd460de9b09aab0aea38c8cb26ca37cb5c56cee6a87bc64a0bfce93e536870f78087f9a432a46327c91f232ff06174b3422e027cb5d562ceff1fe87a06f735c499f307119414ef014da3c4bc49be503878de25e9b93cdf1be3a4e445e033328dae13b8ca031f1318cc3d2b758f710e7b947190c6e91bcef41522a7)
(br 106
(k 7 10 0x7b146770f6495d67f8ff40cdf4d9f28f3bc759e21b474bac9140a9c8b81ba9e4e28cf7758f74648ca8dfe7ca1c7c8953b94240c83be4f120a91284f63c52653905282ef4642ae4a8bc1c82a8a83cad0eaf)
(k 7 15 0xe926cb3bfc28d0f53baca7a328fa1e77abc959178089b9788728c86cbe328eb5c205fe828eb334809027684fdd63f8ebdc23e775060278a5292941405daff478a0c6420e93c14d3013c55e4cc8b175a4a3e8c9e2810ae8eab285bb5ae77866bdc7b8cb2aef74e4de9fb5cef24e49cfa5162e9292799abdf2ab)))))
(br 85
(br 120
(k 7 11 0x953aca526a8888d1ae76d24d52c8af35ca54441fd4a4951788b34d21167fa56523dc36a22d728df2a123e47c86a2ef76680849f98bdd3675945116cd3ad1783917117a4a7dfe26a6910d42d2429e1a8bbe5191ee49a2dae8107745c51c9d5e45dd626b1f45c72c1dfe116ed295114a486a22f906ba5c5dae89)
(br 116
(k 6 8 0x8b9fc8a89d8bcc487080a768aaf2944760eeb23e4755e2651d3e50b0773fc5dee4acf9132e545e0ecd)
(br 124
(k 6 11 0xaf2069911a4cc7420a51a255e539ee143396ba744f8895793251b94778a798898cad0b4449fa67176bbf41bdae14498c44cb4f87f4784ca4e91996f714f7b9971711da499649e2249b5d02cd)
(k 7 9 0x1feef27ca0885a4bf51739445a0649cd747d2b26d3ecd102565274383d90eef51830abc9922cd724a4587f8ba3e9f66a846b91f255054fa065187f1b495a72850c28ba744ae62fd12b459391fb298bb354301))))
(br 83
(br 76
(k 7 13 0x4748bbac24c3193d3ca94a39883fbe4a33bdae4f9d6fd08ec052a26e06204d70e621e1f397c9de354fd205114fa146594a0c7037c8f988a7410f40badd288b943de062049dbbe22748873a4f726cfd4f95913e3791e4eba5ca91)
(br 72
(k 7 12 0xfd27c45c9cc35aa254f721cfd4fc048ba5e3dc4be328108f8691f8ca554a1fb176a89b21a4da329511665a1d114f946f13bce51458f8254d2d5262f18b821daa8ece5de1969f24a1a49f8ca96061f629c9dcae9)
(k 7 10 0x1453ac299290c6f93392774a9472874a741954a3cbf5f21aa8537c7b9267eb5c47daaeb49c254e98f83c99e06a578a041de87256eb6a8fd1fc7ea1d3e3c84a9fc8724e791021a4797884598430a7a797cbf54aa1)))
(k 7 11 0x9140475bc43b86124d2a1ec8aa344991a4a9e5d227481bc4f93bd422550120e24e06e943522d5103748d54648b8fd6b90e25e49c5df622f2b83bc52a0d750bf5511478ba361ae7931bc5f2a50ae8691f6691d3548c91d4a927828fb43a46023548b9052a2514ea25f210f6f14b4525a8b90341522d57492b12a97a2a88b5cff1da95887455f7172df270cd958f676895659177dc7de29f))))
(br 101
(br 87
(br 83
(k 7 10 0x11749c2e90a3b8f14a9f28d0631ccf9508f11dcf92564492e3b84a9bce91e4c6a946b8443929096f14a9ca12c749dc3c9e26f5491e2b4e521ea2a0248aa48192a7c90ef131a643c83aa448686594c852a1cca17293aa5)
(br 118
(k 6 9 0x8ca2a828569ab1f4be429f13a50c34978952b63e19e9f0314a7489cb560247c4aba54223e9f2564317)
(br 78
(k 7 10 0x1010cd8b9f68d043b95424843ba355270aac748831ed524a8793bb54468a98088d8b8868e4ff70a321e2ad889d29f22e3846ba2ee94663e27c1444b419073daa666a524e41632709e2405d20a980a3278cd44cd9b114f88745451dd266a0b1f446063a5291530516199917948e98fc45ca99)
(k 7 12 0x13e43a84e109b81855c0e0e9914212acd7095645d2b1c290aad520fef126aff4f83b0e717242828da4aaac40d9a992327e9ca45c839ce4255a95111f6888677f95682a7e3e8919a5691f117509d445dfe894f8d50ea6ba2e9f3e53222e9f11f74aad5301))))
(br 79
(k 6 9 0x7f214a53ac9b91f5494214f3719a9d688a713acd484a970c3c54a2a445d6528a2c85c21c288a75372259b1720649cd13f4f18fa2a19b273c602ff0668f2a188a322232140dc229c88c8490c55e2d7)
(br 83
(k 7 10 0x10f2428f8f30120e859679091626cd7819caf123e45e5e123453f5294a9031129da1e9522e42e11322651d1571f4887f7584ad1449c84853f5c226e1ae8a9152b44359213791d23e95498911ee82a048d2524d9e53249c8fc84eb22a485c30f3ddaaa9)
(k 6 12 0x2069b3fd0120a85b444c95210317117211e27faa5261e26f55b5c808f73f8952a4d1132789c28cc1cd7978d509e465aa70aa46bc0ce5444ed294528e11ccf12ae0e81b463e97))))
(br 128
(k 6 9 0x49d1f4ad0341ca39f6498f92a5368f95b1723a1bdc245d4214c9b35d52ab13d8ba4e26cab415ae444ab8f9fe9f)
(br 73
(k 6 8 0x22b171c24ca2b2b15238a82ef1618abec748a0ca5f278a22d708e6b8ef544fb74a225049945cfb788993edc31f)
(k 7 11 0x4ad1b2823fe5270a6449df63bc4abeca946c96a512b86a7c30a5241c9b1edc24f91722ee13bc4a53641d1e585de993ecff150a9909e20faa910346a85560fb3d92974c8430896d452138be44fbc5115288d21a45e57070a0aacde8bc7c9b266fb708a08e2f924a45e52f13844fc4470a220e288ccdf281a3d329d)))))))))))
(br 79
(br 124
(br 101
(br 139
(br 113
(k 7 11 0xdd4714a4c52f89a3ae50e21e4a3aa44296249a2ce4249ca1b55d54cb43689727aa95fc241f5524590510b135e9623c92f331424d925272989be795888b6290922c588ca2058a82a4a7d2f2449aae154c8429a0617444a14df1123cce411cde438cf035e87d37c1dcb20f4fb3926f031253bcc50d5892e91)
(br 153
(k 6 9 0x18a9b44cd72165287744c5361e6fd15628108162a02579da3349cc3d630d17a2a62635d1362843056df58aac6294ed5)
(br 133
(k 6 9 0x314a2c252514a689632d2322c65a849fa16c52a9c4c59a52b14528a5488eeb1a2a04958abde4b196c34a797b84a267ea423152124676ab)
(br 128
(k 5 8 0x10d15798d1455d5d98c0c314b148e1e819cb3914e44d3d3550321)
(br 118
(k 6 8 0x51c988ff9ca44509a20574724d232d2964bcae2be464dd4e49a57090df23a659b8a2cde266a95721)
(k 7 11 0x35c54bfd0f28a879fa9da122a454bfc87a07065714a40a4c7f837a46ba54881a049b95d9dbfc40eba5161e1e4877edbcae0a4810a924676ff49ac4b992140c5ae074540891559aa95a9c2961e48c54c3d3904df26a9cbc84fd62890c94c51223c90f4524296a0627b0337e8a8103381a5a7ea4a40ca2c4e727dbfd6347))))))
(br 127
(br 163
(k 7 11 0x9b9c72d494cd3f42c4df968c5819fa26ab1316971925a26458cb491978990771bac5e31d09ec0e32928851555897a52c44489672508392aa65b0b2d65486322dc6629da5151d52ca2c6476cc5e222cabc95fb132266687dcb43baccbf85842946993ed8a23337474abcc4fb4b44c626245f69dce5630f)
(br 155
(k 7 11 0x297130f4453925afd4943ede2879fa23a889555d84b1424c2be971d4e5e252e5a8192384bb484a4a8ca3a2e70389b8c24b557e897c9612494cd2fd2f818594644295325968a925e5cd6b4c9f72d4461f0b)
(k 7 13 0x14b2e22a64a8998b3b1faa5a1f23145858b1c2e124bc6265f2d88898bc626162fd52d3991a1c8e8eda5858c4c9690f9ac649694689a125fa729ec96765fc9cc0428e6b0b1e27e98a71a029ca128725a3553976a163c539589523c4a9629094e5c67791881c9481a5b554e65f5725a3b48cced231fd1358a128192325f0940d8a13d92c249da5e54cb4fd44e16d7)))
(br 135
(k 7 13 0x7f1099dd14959399188596249d146ab150dab9dc7a8a940626224a7af43889940b14218a526e0ab12be8b470d159901152b11beb331521385023f52f0c50ccecbf86885315aaa72765f9131f629d033b14e334ea07a4ca442baa470b352d344cb47588a39f7131332f2943e932cd13d97c24af629091c266c644b50a4b552425112568166cee1737)
(br 111
(k 6 10 0x9989cd1e6eb111e1116bcdc815891d163212bdda8089094f2be574714e43cbdc70314725b3b52895415216b9e229455a1c99b5d630b)
(k 7 13 0x668893b5094bc2cabade71c0c9d95790889849fa29d3d38e0644c465e3450ca929ea4a94b0912e14e772d23243c0e173718a86a424bc4e53388ac5217893b05ec26de3c4b199cbc4cdca2aa554ea9cac492a6690b15e27ed1e262429ecdc29c4cac65689913117212423fa9e6e47a0347819562142daa484aad0d07b8191149491d74a9848a17e96f11f2f334a996cdc54c8616d7)))))
(br 98
(br 151
(br 125
(k 6 12 0x58435d0f7293b6928a4fdca81a1ea91ae43562509ab3921e93a27511463fcaf3887350c24ae97a499176abc4a2a0626eaf51c848e8ff878ff35caf788b7d1c50a5e1311)
(br 133
(k 7 13 0x49c3ebc4959273c57e87a2e275faa522220699284852267ec46d22fca338d13548bd445e2ff29c40a2e4c5217e841c0d322c48188946cd13228cb5acdfe21ea739838aa4a153d1e78a270926225d32335094ce22205fad7)
(br 77
(k 6 10 0x162fd1fa448fd409634926258a4278af4789ee8ea1e84a42a11fa4351d485ee8ba263fc95bf4e987cec54a1e7fa8e4ad25475ee2649ca42d58bc0c40d518795151c877f8ed44d0f38e2f11)
(k 7 12 0x3f61289a42ef45c2154f0f2ae8188545d0321298c3e7a44e8e2642059a6ba15ee53d1326e538a9499e33d1ae44c77330d26b88553bdc55e26819eee39d92c4453b5ae4e1faef08649afcd72cdfe21d23718add5c9bcec56e12ef5fcd77b95e1eeb3819090a36bc9c93a6e6bdaca88ff71ab699cee267b))))
(br 81
(k 7 14 0x57222868ab2233b51cbf2a626d715e2bd27899277d92111344bc4cd3f4a991926ef38ca3a2642484a1489af64638c2fc4c22e268723a434eed79d94af71de4dcbf16c3ea2c934ce7651c29677277dc3c494fa3de2624cbd528e966c2c425327894b1333b44d337e8b116b2713285109128871f485aeaa41dc939da4699bc64a20d253ec8c8a3c264a890b621d0a44d9a6ba6622ff)
(br 71
(k 7 13 0x13b24a4445497e26d714e415094ce4e2765f89bbce30bd9990115250c94e9317032cafd9182a6124e96b253f4496670d2d29cc4e76f711354a12214b523240d7e9ea3a89aa64a2d481226a17e99a2749fad50949d3388bfc335328487d2951145923285114cd370f0d742484ad62221289c8dfa5493111239bdc4250e5757eff1425753154b5e4b0b)
(br 61
(k 7 12 0x494aec4c21737276fb8891342dfad7123888b7a662f9f73b48c2bca1339f74789bbc4966e09971c9519476660ef093a4d540e462ccd785881136bd1aa4da85030a93f4bf3b89bdc54931848a9998b315d89aa5096a8992d48ec2478cce2244438e6e5ae8f19171a38873dcb19dc94216ae81c8dfaff2263dcbf7f8ef44cf72fcfb6a8fb40d1342dd26b94b2fd1313a2f22643135b49e284a430b4ce2327)
(br 51
(br 126
(k 6 8 0x9e83b7180ba3bbc5594242d3b89a32f714595a32354a3cded70f14e3c55e4de12204f1668af26c999ee5f89c5c10b31899478c858ced0b44e4aff)
(k 7 9 0x4d45496ae31cc285134287354bfc899fe21c735a8733fd9a424e33fc7789b5596b1321ecd42c4477881b34a540903153132d42650288b34c9abe6e44d3b1dc9595781c5d56e910a2be262fc9b143132bde251451226121c7173ecef2123ba4ef710eff10a5788150c4d52d5))
(br 41
(br 116
(k 6 8 0x4ec42a168111787a56516167ba744adee77aac889564ed137b8958d590a633b42e1e2a43e8fb5799a9d0ed77aae2f6b)
(k 7 12 0xab1cc9d15755b5c3f8f74293aff1fe3993a5f9ae44cff6690b0c67fa1c578d755a167fa8f1343d0b1115e55947111aba8f13277237792510b1315723085abcad1951dee263572472b8797755c9dc643993d42a7e99c9444eaf237f89d222811424f6224ad5e7110257a2644d0b3bd56858bbf471a1e7f9f62f48baa6265290f5797e44c899fa90c5c57c9c8995eff14984a2654bdefed5))
(k 6 8 0xa725643942424d722eaf38bf4a2a6e1025d6695657ba49d916538e3849030e70f2be56d51aa48ce6438a921ea72ad9a2de73275ae3dc4187392c2c5b2fdfe99)))))))
(br 90
(br 123
(br 81
(k 5 9 0x16671a267b1c68516693a270b2ac930653a8815f90d71a273b)
(br 111
(k 6 11 0x3fe335b1674b0b307dfe25a4e43aac8191f3b2c70b04b5288766921476765087745c96c364f2b0ff8ea1a9594b4ae2e51d3781898c0c3baba9fc5e769b)
(br 116
(k 6 11 0x33490b851322e85a1a8992355dfc215036a9568699a29c70afe6e55e264b25610b2b40dc22ac8f45d9a9188533503899dc9d8ce979473da0647a2727)
(k 7 11 0x98967372742d9368f23ae321226eba2c92d275660b5425c4386ba350d13a93a7709da3c9d1f251369d9c6898ea494558f44992e9623277127314359a26f2d14726c947fc6426c4cbccc50d1228ca1a969d50afd0833d89324e81a44fa1da8149d01868429234befe4b49ca59221355277406624952724698c4d1e22f69136899dc76c843dc9d42d5))))
(br 133
(br 111
(k 6 8 0x12a9107543a0c1d64efb10e869114359a5293546676a725a92a62889a2ff0a79d851a5f1948dfee3)
(br 127
(k 7 11 0xb11632742451a4ebf40c5093a14cb33ec8cb8d464dca0c945fc6487a07314ca272f25e1e4a3599194dd9a4b54b7d96213c66cb44ca0258a1b27425035f92589c44ab94109997c466e44626504b144cbf928a5a74338eeb154662fd)
(k 7 10 0x12d25b1109e66bf44c9fa8194b889472f26e3da22405373a88f10147ba43ea8c4ccbd3a53c9c3b87b4464e3854728e93cc4a49739893195cbe8a21470a6299212fd07770a56e949c9692b848a6a15ea4ed9a2674d5452d93c466f0f256748e9166fd3390f4b5454349d979c717)))
(br 113
(k 7 10 0x12f232898fd90946ef0ce465624aa66385195192524b032f22666efd898f526e9b3ee5eff09b01ad1cbb218190125ea3c0e3a9186725f37163677fb7c2e875339339784dc0d094c92b2acb183bac5019da6dbf17)
(br 118
(k 7 11 0x9b2bc19d2f958a3d2e267d8a2d1c89b55232ae4eef272889d2485390fb9bc444395e7db568e49c88a6c89a8a3d66e6abee5f0f0853387d93699978b7c9dd214e9899c98cbc33c4d096ac5c7d92d5a4fb49c49df6a39794b2fd033eca144daaff26e2ad66a594e266ff43ca291da5a071729d3629c43d1c8ec5d0d43c8bc9e56df)
(br 128
(k 7 12 0x11e93c0c4ea6e4dcb5cc4b2d749691e4ed1dd2464a2ad7270ea4997e938e153cedaa2fd37354cd88c3ca28d5514cf171627a91927689c3daa126a3a6652df72d16622d7f2788bfc257478c93b8e9379089b11e4ad4e4dcee1e1623349326d1f372cdfe2762ba9988d0d4dcdc65e8b2b8b92d2b690ced3121f471719ba7690c75f6df)
(k 7 12 0x12f0ea6f9462230f137030fb538a54db7ca332cdc5f906518f643cdf7da74339114ed7e4947ed2d0329edf4d903132fd8992f4444db7ca37dbfc899274dcff3bd4625468a0c409ddbe6a9134c8f5294994789b4ac4d94b9bbfc20d46444f6fb1fe20d46ef25615c777d89ba2eff4d956df5884ec3cd545cb125e77a4686b7d4f33))))))
(br 94
(br 111
(br 113
(k 6 11 0x1234ec9d9f64ac97474dc8192b1724c42e6240e3a1252d28d3388843a173104d39cee2ea52567d890cde06af26e829191124f543218190591bd491a2e2a49528c23a1d564b52548e16475f6ff)
(k 7 11 0x10321a8ba1e84bbca5acc978ef3fe9690b5c878951e4fe99a8e78cac398ab7788ea8e7fa456625aff166f17d95d3ec728e64acdc549caab415aeb1109276777793b0ab7f9479dcdd1e1cd4b0972b1034ad22ab5993d12384cdc84aac96a32ff11295c35aef70738492128b094188f27647a948694178a42a2c9cb384797a4a25a929d4a3a264eff7d9694cc99a62ab2228c93d2c64aff4ac54c34c0c85af0b))
(br 106
(k 6 10 0x11323e1e9117e50c844edfe12f48bfce128cbf9684edc3172671390b8c868ff71a6e7790f49e569085740427c954507b50c84f18983851244cbf489f4245128f43612f7)
(br 136
(k 7 14 0x7aa5a910ff44d168b932e53446bbec848a59e93d1cb4b0913aacc244f12265e98bed137f9253c5215f88f0732acf647a447a90a22dca4ba243fd12996bc2c6b858616f584a4e89a4a246421a3374e50944d0a2952778bb4399e22464a1ec8ea65cab122e2249c8e621ced42a465a1128520699a5eff2fdca3bd1778a42e3)
(br 146
(k 7 10 0x26f0b2c48595224e83589daff16b42d66f71170d7589966e226912a4ae9ee7f1428915228cca195cab17f8b311798c0c2c5fee571a64a2a0649c93a5b6f226244d149c86ff0f21e4913a9dad785957085d5c86ff7189e9e41c5121d48970a14586baa0942a928e224b21d4e681a45ee8f)
(k 7 11 0xb3246ef2770f24e3fd621d4ab22cd17bc4c4cabe7fb8c3b4f73d8849d4ed24cb1153138587b9edc649ced1230f1fe72ac5f6474ff0ff0b22e215ee2633d789cae325a988e38287f4a92d474d772ac448a1244de21461962e93d16628cbb5332f)))))
(br 95
(br 133
(k 7 13 0x51cb6912cc4e9daa92064c46d2747d1ed529915213e6e7ba4ea34849389d20d5213b2d24e8499b031a22753154bd5324dc9396c9351cbc20727a2882a752128d4a38525484a294b03548a55950366ba443d4a2c525425229093b1668f4e87a9d546274258ba910f551b34d74cc4423d2652d1721c6935e5a3c4b1296223fc9914a6723e06fd)
(br 113
(k 5 10 0x990e6819522ba81a945886d54a64a39d92c589137e9468b23c899114c83ea5cf7529527b)
(k 7 13 0x12149cf12224dccd7489d6a9fb0f0cd4c93b74c0c969fe498ff4b5211fefd43e222441dd117fa1e990937fa26fd12f4c5330311d2961e49ca581ba67ab104c93153ced23878e508b48b362229c996ac043d89d3d4a9425de5ed4b7f9261ed2b2a61e2242b94e993a48f81bb44c8a0ced4a8b91707b3ba5a1fe6781a129914a5493a8f48489a4ea39289b28f2b48dfa2742da8c43d26a544cb8c0daaf7)))
(br 102
(br 88
(k 7 10 0x75344b310b43cff44cea4b5032bd3197a6419dde4f536598f12ad4e7b895a2e750e7053bbf42770f3b87fa65ae1dcd124cfd77a1659a8c22f3712b9aa0a7d6b8772bdde42c1f4d795c0c7721693539010a73bc3d110a59ba231725622ca59bc0d360b63bcec8cbfc4f69e0af5f9b8f70534795c0d66df)
(k 7 12 0x773bc8bb7d11112255d2112d76f93701102444854889b10a40b7c77344ab7b89545d118586fa152d1d3031be445170799b9fedf48c04889221bdd233c2cea3847491168a946f8df40cab23e7a4f52b7b842d5d114be1677a454e42c505fe29e2f1110b8b90f42d4ee910380917959452ac917bb7d3ab3))
(k 7 12 0xf2f704da449d4b5ee85887a4e914b49695e9d97a643f87f9789d578969edeea321e2765a0f47fa2e8584c4428d3a2767a0ea7928d05718ff588a126c4dcadeedf11358919445c614258bfd138593752c50c4c849c32b7b95efd)))))))
(br 127
(br 132
(br 98
(br 76
(k 6 10 0x6aa147bb043185b6a9fa6f997171057193d4bca4cc5db032961fc7325556ef0cd88b945187da0263429520ce7d1467723cbf26c3ec9b0532d22bd)
(k 7 14 0x44455a8cd509b6f8b3494fb08f2fe931137d175289b0a6bf6a90d11776acd96394fb1f651cf747c9421d1e23e5351c44cb89bb585347b548591d445f647b7c298fb4a95d51b2d7a9128265898aacef88888b7ccb5ea844190d45cbd414fb6f85d0e305659712e21f5467baf440e62a8c164a28c4dbdd2f41443946fb6aaa42e966519f6488f711f1d4455621c44afd1f2aca33bd2f768ef49455cc60ac1))
(br 68
(br 94
(k 7 14 0x13915acb37c4566e809de7d8fb88996344aba22798fd2c24ae147aae659da32ceb8f9debf1c28f8516f996569323ecef47e233d1326448f9452221c76a65821a51568949304cb23ed512aad7093752c3ca6e72c2c9eabb1f88cbc22caeaad1e42d7e455ae1834735536f72327da4a304cb2463f05)
(k 7 13 0x47c2963e22293c7e0a5551f35c2ca3f1756b2c81893b2c97a8c45ab5c210a8fc943463f2f42d031058fc451722247da276b2d4a47c32d4b17435aabf18b47a4a6b98b8f8ed0a665c7c9b35e2e26cbf28c5f9dcfb35e1a47c8ba3eed779a2c1))
(br 58
(br 96
(k 6 10 0xab3ac688f740e6e155468f14b76bbc0b6f75eb5c9792a66a0a47d46cb22a52616809a2fb0a326e8785a024051f7691f48d0b4dc55c0deeb3)
(br 94
(k 7 12 0xf728e9c88f9e89ea0cef1f6cb23251a3de27910a9985949892a7a7911e65a1c77256168092f2168f47deed10ee658b31f5461be493552a4bd360ce872548f88585a02a335429937a3bdd1147a443864a2d622659751fd5aa1)
(k 7 13 0x20ce31c635438a96ba3443b4e323a4b551da97a849e9a2106798ba4f1f3ecd756b2c3d8a51da9109143a850565852cf438d4acd1230514242bdc79688a14c9aab314b8fa7a26cce1c32f4e52544606295ca494d5868ed778ad1659ebf4a54741e67a97c45a2b5)))
(br 73
(k 7 11 0x8fb846593d344975294642c7b48afcaf0a1528636a9a247c9ba3e3d925b3b45c23f4ad8bad45f9f61971728dc220b1776942c110b3accb42847a141052a4553651608a3414f72943dd1e9b20d52254b3bdd421ae519f4bf2849b3dd22284771a2495065fa143ba8c6713747df62b698c452585a3c13e6e2fcae338ee4ee2e87b2cf2bd)
(br 63
(k 7 12 0x38c266ba4943b53d9bc0d5acb222294e13d8710f697ab4df6893725466a1d05659466aacc7b8f7529da42e5e519aa217370f64beced145dc2b51564d9230eb7b9464ad256625f15778df4451f8b91168b042b50651dd61a2eb778532968b6b8d10362167b80dd72f1eedf07975a8d6610ac12447ba02994d8ed2970147d2f01f444a38acdc9b8918f9333d41596bd)
(k 7 10 0x8f296df11740daab51239b8eb599dec123ea58ef2a6bd4d9d72f1368589b1330b979aabf1462ba60a157a2148b28d5a4dd1f528ad2f542cb0e12027ebdd6a3847ec2d9a51866ab5962d4992a454b2d0b5f82160b1733466a0aaf1ee10ea566acc21465a454a5692528d52bf24a345c23dd0d6aad49ae3))))))
(br 140
(br 88
(br 101
(k 7 14 0x19a48b8c81bc4a3bf41e5162a4569e5a2384e3266062a50f454eb9acc40ee793492d5299a132f13b5227e9d61e2993b4d143acc338573c935768eb49da31f12f7692768a3e9bc349692d7696b44de2d72764e5c61168fc0cb638d03206c12a4da2cced21ae347d224ec9dce52747dd638d3b8789147dfb17)
(br 111
(k 6 14 0x3450b1ee3f66240d3f2ba7bc4d8a9b16a6882f0da5153968da468c443d9dcfa989032653b4d9464d43d9379dc0d8ae329685a064d8c59db5c334d25e9ee3de064b93b1829b3b8aeb3)
(br 81
(k 6 11 0x791d69da0c51e6a7bc4c4bd118595620dd67e83baa4979db8c66956458cd75926ef24a96a7e7bb5c788cd2d8f125d7ab3)
(br 61
(k 7 14 0xb31b43bd352a46bc0c9d2d4d19293517e66b465e991c61e57e454a940d6a4ea72d51ee7793b26e0689a6a3bc89bdd1f3bb0431441bad9a60a5a28f257896b1106690c9377888b34c518b0371887599ee2d459b463efd)
(br 151
(k 6 12 0x4fcef47c2d57a2f532499399da22568b5b8e1e28eef434f77ea6cb48d110687cd49a96d3243c3556a230b0d24d57e779358f84c9a56657926eb)
(br 51
(k 6 11 0x3347905b31462a6e4a3acf12d4c588a648b8fa8198a499c68f9d6d52ce4d8b53c8a3c0cf71de268f926c12064c42dd1d15779ee26d234edc616c3eaae3efd)
(k 7 11 0xd11c6b517e245c626cbf136e30bd48ace4a4ecaec15fa992cead8710ef774d8b6599d6d51d65f92d459366bab4788f70e691454f12d64a1b55a16a5b26c4593a4356b6b6a8bd25b113dc559dd2747d823dd411df1138c8b11f77a7e86cedfa53)))))))
(br 96
(k 7 11 0xd52f428daa5ebd5053ac26459b553a204994493643cb528d27151037085332e2e27452d26e15a8eb6889d35ccd4cc7ca5966899153c57a2cc5ead50d2a681b5d257097f0b16a3ad6626e2e2251f0ea9ba3c48e4e14ceeb3558499568f0b6d7156b347c9b5ebdc21dbe2924de068fbdd56c5)
(br 98
(k 6 11 0x524812a248c046a93a528bf45ced35512166ed1964fdbebd45d22f1021522bd4c8518674d8b63da4428bc64a1330b2269b21e2daf5be1da7b0da9b6a83ba2e6fb8d96a9)
(br 94
(br 68
(k 5 9 0xe107d8089da265a4832d70a1445a4a7924a6faa49399637c37945525960291)
(br 73
(k 6 8 0x3c4a31b42d88538b447b8a316b0b709962230b32de2791be518ad4948f37ca2a91a22fd9621acb5193691)
(k 7 13 0x43d514fc1e5974b1524fcd13c65e6f8f165c2c0f251b856a146990aa40ea244ca337e6271405524946fad46fd143c93665ce52208b2496a8525a9c94a42d2f5ab84a296a990208467a4de2a31725354cb37ca338a02a9146494df859133dd36912bb8c2e3394290b5aa220f242d466aad44fe2a2d271968839ca15c25946d16c76a8de23447691692a8c719e31116a78b7c9e8a3a168f78b2d2275)))
(br 90
(k 7 11 0x26aed4448b86a9354a1aa4d95c932b5da55aa44e9c647c49bdd4ad10b36f9456a92d47c7689147b8d5242e22990b68590b4ecae4bcaf4ec8f3a8aea143aab48fc45a223f391db2d1d69dc3c4995e9d8d3153de6a53cb347c71a3e678b89b454872b459c4606e1)
(k 7 12 0xe12649b90e4ab8c718eb6895229466c5ca913a38ce2d18f8e1272ed059709da22f57759fa51c7c709dad756b2c28d9614acd718222a542ce47915a688f252b2c6f94f708e12171132da2cd3f4ea3c456b84708ad4cb2c658997b9c23859a888cb454f2d14eacc768ad1eea522eed788e34943ea4a38e2e76a946690aad7082db5445ab53221432d3a889e2a5688d12a28fa5a7acbc42e4a659c68ba9552bf))))))
(br 156
(br 88
(br 101
(br 163
(k 7 11 0x26f152228ea2a8f91d4550f59d249d95b8fa1e5bcfb89cd41f66e5ae1e3c6261ee3f031d6178e1416062af053ec7dc3e7647d3da585160b3147537496a68991f067137ec5ca29d68790f88a3a47cb3a3f4b44c758fe43bee2a0eb2547dfad1)
(br 130
(k 5 8 0x454fb44d032969dc5d0d1158b81545f5b93c042a62e9aa4a97a46e3)
(k 7 11 0x3ad1124efb3b50d49468c7c3f63e8b88ba273554e0245d1f4be223f447e03353b45ea6a4dda3151be68957111f692a264d602495c624c898fc5f12551124d546334499a53a1bc710b275459230d33735c8fb84fe3f5014551105641c5cf2ad0952658245c2c9f4712550d3453a454a51c5524047d1aae3488bd1540957a4e8673ec548ba94f331)))
(br 96
(k 7 11 0x3ecd70f639a643d9f6456768f8bd1226926495b08298f69125c7f3b9d6b30f6275263ec7b24ceb22cb222cfb3cab4669350bef1899150f73313255c7dde1947b6b9d615477a45f6892261dc86ad4339c4d21fc771115a89a690ee651ed321550d3ec48c151228f0324c98a2a869f73b2924cc44f29b)
(br 94
(k 6 12 0x136f11e25a9ca48c4432856338a61128b718ee444f11f53659b54328ea12469728832ccf2ad1e222dc6df10e38cad2cdd645956a3)
(br 90
(k 6 11 0x13f4d48bc948f8e32ca62fd1c287a4e0b68f95e70a0d461cb131c689c5d156fc0472a2a28e8f9e43d965317eb4433bbc3e9134ccb3a63474da7a1d49d9e5a311)
(k 7 11 0x1427f1563da7426d3b978fb6f8b621cf6791a2448ee3843ab444591568c44f6284ef0d288a3e8322a8923e1764a829dd321d47d47c78a24d70b2b33bd464ec5091644b8c29b5c48acdbe10622932eb22250911349ec891124ecf23aa2d5acd)))))
(br 96
(br 118
(k 6 12 0xef32c8a8ad7d97a869e4a5a468ea1e8f9d69391d7dcbc7aa1a2b48965966439dea30ebad90f24e6e11eab3ad4b8fbdc4969e49dde3ac92c8d9645df705)
(k 7 11 0x45cab1c27d9a23851111e88bd4d14e8ab2f48bc44fb44c7c97899a25de26533708ab0a68d297533f8ef2f47aa4d4645df7150b3af52a3d449af5463c4bd17b17446263d59a2f5333ee0b011155587b07547aae3e264bd13219c86c951d3baacd18985b6b8e10f66f8a6ab598bd1324dd13b49fd36f7))
(br 94
(k 7 13 0x8ba4476c34b511e144b89f50a32c991d665cf4f3150897588910a874140573fcc5d67a9e4a38a88b085988cb3e9ea991d613d75cbd0ad10258282bb7d429171c4422656c95ea4b51f8891335489b2d114f46a91e1fce344d967925498a8e9ba8e2ae10f247c6fc4dee76bc47b95b26d2226de28a96a26448c14394a71388870924891a55a12289a2a82a1d961655314f38c929107f6592a992a54701)
(br 90
(k 6 9 0x22aa113550917769352ac3cbb4954ca23012220e29d52b449a89dbf63e4fc1a27789bf5c676854c4d2726b1f21f1780903254d145c8989b9788726d1e2994f51d1e2ae1)
(k 7 12 0xab4040774cb8d56d11163b4a1808fd2068ba4ae322f0110aed709e2445132541c9e49d2a4a5688a53c476a229912d4ca2e929f6e10ad415139aa3f01071a65563ad013ec71c7dc248d1f434a3c5d1d76b455ecb20222eab8887b1232528dc223e78a229d2840d29d708e1488851469d4cc059611771a947e922e1122ed1155687f4890a2b5da222cd4e964558913b5ee43a642662a89a027b9e5a2b3)))))
(br 164
(br 136
(br 76
(k 7 10 0x38cbf1628787517eb1156c593a06c10c538d7a18a912971d58a0ae518255bf4518bf0da8931473296519fd7a0e71f2d71d0cb311661e596690ca1ecda518ce7d58c54708d7589ea47c65a848306955b14bf23dc6cd)
(br 60
(k 6 11 0x1172f4928b36aa2e3ed1f4557a56bc50123e8ab04978a12b47f8ab44cd07b68927459ae344eb166fb1f632da233ced0e0cac1244671f4e55e9254551f4ce0a0b667033bae2a93b2e2eb1)
(br 68
(k 6 8 0x1253449d20a97bf45e97e124b59b5627ac542be6a25e7d26afb45d8a2c428d4a7d45d7ef10fb488bf709ea2f65ec1)
(k 7 11 0x13d0bf315e281099b8d42cd1176299a529175e916910fa4953a22eeb66881c948b89193d546acfde2b112232c7794e2e156ad458b9a8df697b043be963860a274939830118315156c521e4562e99b8d9a49459b457e0c41d97e3e9167d849689ec8a8f11b94a68b2c988a645df645b056269))))
(br 96
(br 138
(k 5 7 0x1373444d8a34ced6d50bdb28f7217317693ba0c94938ed929aafb146fd)
(br 142
(k 5 8 0x3ed2f079a58bf3a8d197bb44c893e0e02b10ed2a32598bdccd)
(k 7 11 0x1170deabc7c3bcccfb13a9890f2fc51876c9e5f3185bd49a9350eee14c63e87bf485a662fe1ea2a962fccb8b94f45d6b5366247c8fa9a51a96ed5acfb96c041faab8ba165ea1e3dc2f5eb0b3edc247d624c52d3ecf72cc5fa4e3edc30f40c819967dc5ddb2523e7da4e49caec8dda53cfb40437a2ef722e93bb66249c93ccd1717e58c7c4493649cee47d0f5fbb5c30d)))
(br 104
(k 6 11 0xaf8e97a990ed4791fa2891395664159a5e9e32517e55899588691e57b151c68089ec04ed939d63363a2f5e259493bb492a462c64f618ab2c4c83363ecb23eb32fdc2fd)
(br 120
(k 6 9 0x1310a0b2e5a2c6032715d21757969fa99c7c14c9d936c52fdab171275ea8276933224a945c65a663cdadaa18ad57ec5476854b562a2fe2e27428d8a21d971517f26dab17589c325)
(k 7 12 0x2cc28b038fc14768aec9d176588fcb5ab0d21a2f485c365a3b487b8cf72c415d0b7690d47d1258afc869c682b2d5232d1f1c699c359b2515e43444c7d0b65852c7c7bc5d7efd17e49d3a3dc28d7b6b2c62a4742661ea91471f335171f645ec315117448795899a628b15754133517abc9d9701)))))
(br 84
(br 128
(k 7 12 0x1311c72347c708d75ecb5151162f5f64c8c4cd441562d1abc9c36aae87c5c5883d916b126b1726e8ea3e21e5a8bbb6ae3d47b912ab2468ba3eeda6a2a7db044b61e28298ac6261f72744e6a868b1277313b49b9c689cd62e15cc515e65ac63adf)
(br 120
(k 7 13 0x27498a663ed37858a0cbe3e2c4c12751f42ce5312609aac532e272d0fb5e9323bd3f126bd45daa1f4ef2645ebb53f3944cb465f15132534998797daf5174991747cd518265bed631d15a0eeb4a67131131f1361ee26f728d823b50345d7e40d170fb6a9da55a2f13628e126c8993619e2ec518abf1f43eb2d6325)
(br 152
(k 6 10 0xf515e1e4bca9dc62ae10bd92a2a4bda2216f517b154bd0560a4c3d4ad15af7345825fa744bcd52f492afdc21947b22e4c9167d9be9b608c10fa991c50d47426e7d275c31535596b11ee28e2ac5)
(k 7 12 0x14b0d18305474b12b4cb13232d63151ee24f1f4f60a33465b5e1a2d4d5136c12e2a3a1acb47c759c651c962a183350cb8fa4e7dc144ddaa44c71a3f630a165a268fd1cd797c548f92d658fb6aa9b0d1f63d476a3f731483edc70f0db0b22715a391f2fccb82c96a2e1))))
(br 76
(br 136
(br 188
(br 88
(k 7 10 0x45c718c54ce2e77e145a90392d745aa3a968fabd3448f8b0a44a0b364a4cd378e8d73351396b9447dd64e9332fceb5a8fa40c65c3ceb6685ac9c9bc3d3352c99a97137296744c7dd2e5a0e385cbc98d2d1747d3354dfb35)
(k 6 9 0x4eacc6890556b2c349a2bf30423e7f2029d2fe6ab523e32cba628972664f316261de7d518b50ee9d3144095e5095ae323d9aab0da1ea72c2c8b9319bc54fe12f9ba2f150ff51718489f58abd))
(br 113
(k 5 8 0xabc9458cdc2c4cd9bc3cfd28f3107766a6f3312f9b8aaaf66315)
(k 7 13 0x4fc24cb47d955a599b371ca97c4c93a5a7e9de819a33126e4d6262c44ee6f4796a6226e4a5fa4ec50ad928cb52c97a74c52a6a5859b44bf14c9b1668eb19888ba5f472cf5b1de688bd7da2f4b9bc5451df64c66e0a172ac6262c57f332a2a0a9a8ea5a2cf2d25f377d91d4d46698ae5898b11624b503b98a64a13f70a747d85b5faa66bac6630b)))
(br 128
(k 7 10 0x23af13446ac54475e232cabcc68a197618ac5cb528a17ad58a83d91f39b069a45d334b5271f70f455bf3518a96b942451d5a8a32c5e25849fcc62a2c48e8b1968e38b9cab5345be13b2d17a68a3af126a215a243e2f15659515345357b2d2d611553ab93f8bcc42752da688e916ae87ac28acd58389)
(br 120
(k 7 11 0x344a0c7d5e28e56b462acb09b2249d89a3e21d46c110e32e26518cb1a3134eacc8aa4a4d51228d3a3aafc51e5e22e5a2a265c2ced0d54d9674d53165a3f153faf46691f2447d3348b90b356264be3e72e265a17b612b41f57b698a90332d2f2a2bd3bc1426d1957a8185ce6b3765da63a64489d7489899d76c2306837927e3de2655ced8ba2a99da64ab1)
(br 112
(k 7 11 0x44c96a3f31055e2ec1988b1a88cb45c97a6a93a67798fc1426b314b4a39c703898f78b885cc444ea3358fbf45891743cb54ce6a3f53f0cd7eb471325068cdc599c70319681c4e5e939532c72f8f947929375a45997e974151f2067a8d12cd1fc4d1e823f4818699a9aa8bad48bafc5c7123fb0445c3e9e5625f94660b2e6315)
(k 7 12 0xbd1665fa7421daac51d626dfa3be2a8eac482a2a8f9ae7abdc29846c0d2d4556613c93a1d1e4151320b0352c2ba971d3b90b40c24a4a695f9030db1d28a0ae5b1717b154dbb47b8f54158287a3a58892af41d93d718ad768cb2f4651063e8cb89589e458a744e8fec18a81e566b17e8af3f485a2ac12743e91f1df15668b31f5fa8eac682d1)))))
(br 68
(br 180
(k 7 11 0x2acbf0557eac453cfd9687d3462a196b11fa9695b1309ecd5fb1749e82e10a635497b2cad8a8ef22a4ecb8d3541ab93f7bc4c2a99a5fc5e4af120a33517658cb6aa9a60c043267da1b35197138b9374064e3f422a7da09bf3718afb4365e2f44fecf0d1536f8df162fbb3cdd332ba4ddbea0a7e8b8e13066713968fb56ce52bae33c4aac5551414aea5e82cce4b11)
(k 7 11 0x19afd4544ce2e8fa4a938198a84ce3efd23e7db0457c5493aa6869224159b25a8b848b9aa708bf282b13b4628b160c5e5a5049dc0d470d5608f71ab1fa0c5ccb92bc42f5626893a34462c5c9acbdfa21a7293525d0348ac425d22bd968972fcaf2b4c58a947162558b144e2ec50ef3ea2ebf7892513785c9c349f72d2971524e7ea2b1f3448297a68a2e3f52d89ccd8311))
(br 136
(k 7 12 0x1426889d4bdc30b09d2f6624bcad508b31963aa4abd68c5498c047097e555373957ae313f10e8b9973738c8abed339a9558e9374548aced511f733928fb454d10fa42dfa609ca1ed7e809c6870678a9821cd5a71af444dbe3459671c5e62b1)
(k 7 12 0xa2c3459d0397c545a92f11a58c5596126b52fdfa3f4b50a18aae270af42f52f025176eacb8a83544dfab1688e126e93a2e89bb489a2ef70ee14737e2e6d82a6626cbd8e9fab160cc44ee2e2c54522ed5938cb276c198a9a434609bf178e9cb01)))))))))
(br 118
(br 139
(br 101
(br 132
(k 7 10 0x206e11663a58a912b44490a45b049b88725566142850f28b5683ac9aa7136ad60a042b9ae2f4a17591360c344c95a0eb13608858c68550885b04a148aac4089115e99224ad81b544b88923e50a144da42795698ae3)
(br 96
(k 6 11 0x27490c2c51dd2ab4344ca7226e55c0d0b4ce2640c44aac85c364e910748f33144e069b20a51642103217d8aba429d2ab3781a669290b86b8452e1a4e88922298a750d4e60aeb)
(br 144
(k 7 10 0x11325c315d2810beab0c581b8c62a02d50af49d8a38d4270903112810b2ab08b81b8cd5589b4708fb58829305a9ac54540893ac5aa17428eb181c4c20b3958b84eb719e49a8ad38e0a24ca5aa71f7d91525ca9c9e1624e89ac444ab42fabe069d)
(k 7 9 0xfb384d117a689d2851c251dd22cd1f7da168ca440ad82a7491708acac4c52b281a7603452023ae0a749a29695749c7092758c0cd74e91113b0114ed51d251ce380c0d0d48ce4579d62644c9f6eb49e2215e275af697493903f859a29d435c315))))
(br 111
(br 77
(k 6 9 0x2223fa444452278ac4869e2af3a4899c63548138c6721aa4509c6869034dd451c69ec4cd7809032730d35e22b50f25cc77ccc49c0d2d988ab1d2b38491129695d9c789aa44a852522e26c1)
(k 7 10 0x10b0b63fc245e8a2af612834dc5e884aae96528bd1568795bbc8184ba591518d7b9ce56b31625283721e12e31822d4bd55c961ef454ccb638c509063eaa471af4ad4588b12d5aa0cc12aa84af6171321a2ae125aa5a4845e90e16d7))
(br 151
(br 96
(k 7 13 0x12753c8fd8c5b10f3dd1f7090b27b574451f84cac3694f1ccfe5aa729395390a1e47e8a227113a52123f394c444c9d22fb0ce2171f21313419794f4aecb49085b44d24a2883a5c7df63dc572af6f42c338af1f59bac4adde758bfcadee4850f223391ef452dea2a3b2d7da662ab2d55e2626efb3850f44e069b)
(br 116
(k 5 7 0x9b20618b098593abf2c288a42fb21a898b0c26564b44ec85f60e70943616b5)
(k 7 12 0x385391f6b521a5fbc44ad4b9bc2488839af4f2272d14e8fb161a4a32e15a85ac84bf35caf5488511f7083cad542730bf708d750a06122070b15284885a0cfb3ca32bd78ab47ba7210abf081cc62a9cad5c21670b38d0f8c89b11396a72fb2ba48b8e220f23faf42b8b39b8b320d02b5136c58491538c7da6c49e164dafde29920689862c26964448fc26567d931465d6d5)))
(br 171
(br 96
(k 7 10 0x12140d2b1de3be572721c3985355a161cc77dac82d54bf95c242ce16a790543cf195b845148785833c2cb64344ec2d1617c33a1d571321285a0a35545898b37895912645a9c8f9dc731329590b8facc7eeb1ee3c606a99097790907eeb43d0d3c6563547ba1a850a6a92f70326299bc6269b)
(k 7 11 0x216f741459bc50317a629032856a789033c4eb4145ea265f98b0942c4481854c96423bc70b8cb3274ab9c8e312b3984881ce52578ab4819ee7887b99e2640ce344cb38492107f033dc549554d967095a8b13c4399362d8ad7ed51de3550d3bd364c6262d498c255621c9ead61642d0f18a6ac2656e9))
(br 51
(br 96
(k 7 10 0x5152d40c87111488ee4ddde20a912168759c243991f43e56458730ad39d14a5bc5f6e10b33ec77969372ae06166bfa463f1328e35656495114852d7d9254e49cbc4559e37f8fbac29279485f657dee3161e4ac7ba12d525699bc4ab4dc7da6e89c0efe9b)
(k 7 11 0x21485af4c51523ec849523caf442accb19cab47596b166fb44d21243039b875af4c5425c60eb7daf5e3110fb42c3294a89e4e6e3dc42f26385f7375aba487a5a9088b3ec9b819133ede24ac9b226e34cd4b8488f9c70943d013ec4d8e97dc456ad5))
(br 181
(br 31
(k 7 12 0x85b44f11a25493a789091c3033c4f72c672ad242788f1848811e56a52c7da569ea1c4ce9a9ec4c45afd0a384d738ceb44c5ac248abc48796abf4cc44b989bb85098590b142f7446562f5114dd03899252c4794348128a9ca22917d8bd4b454e4a96a4251672fb758429f67f1e21bbac40a1b0f4db043165a60a128a90f18a262735abec8aa1f0b9b9132930b4ad3a30460d261ae9)
(k 7 10 0x1eebd1a25e8bf2f5332513612309404f13ed8ad510a2127dcb58ae92264951326284e057a26c90bdd0f4cc7d9457bb86929388997f0b16616d362c5c2fb96b0478896b14c14e61287a9644c5e91360cb51543df711))
(k 6 10 0x1eebd1c6a29e2244e13c533251e290a1262d7ed514f49c8fd8c70a43137d9563ecc0bdd1f4ce561cd250e69185b045edde42533385c64d8e117b1345456c85f711)))))))
(br 133
(br 107
(k 7 10 0xe13a48c8979bebda8aa4809199790d525d24aceb17a4c9d32788ad42c596494cb37e3254d2f708911572b88cb49583cac4df8c92b8884e966cb222b574c544456a50888a4e8f2ac3c895479bf535e88f9beab2ae3dd5797a233795c244f456aad2f8891f10d3aad5d254c1f556bd4b5be2f4ad1154e92786956b12859721)
(br 111
(k 7 11 0x111484f109fcace30ea58b2d231d2ae5cd57446b63c450aa4809d2b530448af4ab958790b12f5e24e8535597386a459727121659237188710e71b14ad29421d963b8733de8abd95c24285c6444ab85b9593acb588a90f2285d254c34e35a88691e44a1d82568a2a1c8ca3d0d12d1432b4392220d553ebc57b13)
(br 123
(k 7 13 0x4dc9baf4c5132bf434454bd68a3c3d50e2b54e959252ff277d8514e14c9a287599d72f2ca47a3a24d314751511e429272570927142b329abf7592513b4929a5164ae111592a065f8a793a569fcc5ea49c91acd210a29ceaf2b8494d24b5742450c853189b041d63a4354a5f83bcac4286743accbf8488ea434955cb325703285c20c542d5e26e9)
(br 135
(k 7 10 0xa325e871eb35384b31d615e8e4869e1579e92582a3d4e4ad4d4d42657e444e147c964f5309d9087db847ac265e25b571d72129a92b84a4c25823852f062d5e132b40c40d0e16b2170a0b2774d14429524adc2589673d45a8a4a1d46e1979093852f1a24b57b4788b8c96a4e1eb01426ae1515fb864a0e14c90960a1e5e1cc4b5c284a1d1d454959a22047b23ecf27888b316b95c9d1d2ba54a2a81b85d337)
(br 95
(br 147
(k 7 11 0xbd3d460d24e11c2b1c3509131828c18695526295cb5e25150d90a134d1d60f24ca75376890d9093722aa8c352170c944356a759a2908d12272b16b0da68792257a2950d21a5ebc486b043aad5c22d4f53ace11467d4cc4447d52484ea2065b2a521438a2a04609530d70a12e9)
(k 7 12 0x51ca3d15093a503092928ce71a23213c4b18ce3ac5e98f75cfc4544ba7a26146f17599ca7a3878d1c4c54a435c27ad8cc79478fbac3ac4d2e153671ea4fdd69d1965ea9295d1470c350310a54b8c8c8976597389a2290bc50f2f0f1709190e970c547097b094969e4b44ccbcc1425111833f898f5494c14447ac0c7a90d709a260a9274c5444ed24ae8af1097599459591181c250f37))
(k 6 9 0x25ee111d70bc42b454b05c3213d4479823a52fa79114bcc139c24515d242456d356a20a55a450906739b85820b66765c9c19c92d1582eb))))))
(br 151
(br 125
(k 7 11 0xc17088eb85318fc0c40d2d779af132268e860c75a22d49cc741c7454dd7b2570c3c578cb688f74e5830d0b644d96029b2d62d78697af127249d96608b517aad10d54deec132e06092cb2b49fa72c13460a2a454bdc60a9c53c9c60a073787c84aea5a90890abe3e3acbd14f53274d50bd709ea90cde1e3bceb21a9bc8443bc5af11)
(br 117
(k 6 11 0x264689825ec442757e59919485c689c3c95921718b1226c1242a925d7e57915485af0504295c4092b2bd157e65a262052b5985fbc5ae47c244e9155a97a1cd5313b5b608b53063ef7)
(br 101
(k 6 11 0x1095be1a9aa66969a293c4c7aa1a71a26848473d5131329b9b8319f54e53c219f4318992b922af8f94f27b6f93871a1cab85b4da9c9d14f2725d7f03)
(br 149
(br 123
(k 6 10 0x5ac25051aa4c6c75323462909384873d5062d5ae20ac1434c5539371cc48a6e6718a7d5992c708c53066e315e286843c24f56aa0a49887cf57a9b)
(k 7 11 0x549450b6d784c4c4e62a908bd828749834518a5f8a15a9833784bbc21d7e424d59e8f59b91a21ce30ae60a6eef1e289a124c90ebf2586fb550d09649cdcf14d9c3031668695304384d6c5ea4e6e2f9371ea4b71911166204b36095af517e3558a86c254f0f))
(k 7 12 0x4250f28a38e6a6887f4ce1b130ce43e26598c149ddf033dc53dde07f274cc5991e849aef743e46274aaa130d3c6263bd3712187a1dc75b1be58d5b0971f16686b5dee40ca3c9cd777d2c26f7b8885fef61fcb5a5c5452e9277c243a97b0d7b9675ac4457a82b8e1e5548722b471c686c3cf1898c123abf0ff4f2225095e13311486633738454e9e54d45355de38447b04a6c244ca13119b90f89dee069b)))))
(br 145
(br 101
(k 6 9 0x1211093060658c8b0634ea1aeb93afc53a1a51c52a9cbf8190971c7caba8e434416434775b5c24582889d24dca721e1238c95a1b575be26df)
(br 111
(k 7 11 0x93c1471c3cf742421905aba6a7bc4c869097bb5c24f573de26435de81d2c2f6262073753889b15c64b5110a77ab05de8b26e2cd378189ca42f518311475de152bd6b91171aac9c9038e8c115321465ea29c628775ebdd478483bcfc59d5ce389913424a9435af2b)
(br 123
(k 7 14 0x5ec54a4a62d1132f121e41525628f54257a75ce42a5139098b484315572b84b548e890a72673548f7a899898875497e23cc091f5b44c548871ceaf2b8497f23b032630512b199430943c605427a97b134d9092ce9b26284c4dd6c121e4da4e6b9214dc59c0d1f182599ae5c57f2b848c50ce9fd5d2d48626e9)
(br 135
(k 6 12 0x2034d2b6525d64354984a5622693c8495d24a2c2503abb0496a8b2520284a1a9f88fd5e56e90c14c847d4e9274a1208571d5e57111ea4d882bbd1e8f9d648480bd4d1425c60ebb3a4274d5e5739)
(k 7 10 0x11118284a6c10e2668ecf272222ccbf818bf40509434338b396e56a775c7c2f49b4ae22928909d2ab1d30d3c626d70d516ae986a0a928adc9e724e48a8e64e66f212922b7059ca832788a5a5fc90a8a6727a74a3e06ef)))))
(br 163
(br 135
(k 7 11 0xbf439c225b8c19f0649c8ccd6d71316b998bd2a5097195e938aecf480a12305372f6436b899ec9b888a049ba3cdf998c189ab63152515b2116adf71a6c54d8290a2249ca94085ea43391eb2544d1f71859bd5aaeb23e38d453064a49d2d475157491d40481b848e9c27ab06722c53d3a471a8e22fb)
(br 137
(k 7 12 0x47662f714584bbd2147c7b898bbe128fd348a9278c8e160915688c1156f7909c6152a13ede32523e3dd821ea8714d5a97e799090349d1f84a32d52ae939f62972b24219d56a17b909405152a33113a6aa6f2181ba4425ae8f871adf092bb277786bcade2206ef38d3735e431107aa572775919405ae7d94d0abb5c9e06cb)
(br 129
(k 6 10 0x439623dd4b8a93915f4b2ac57b2e433709621d824446099dde0ab8ed64a93a4b08456297b096fcac66ee61ee67959397d850c8597270ea1edf6958a7559631d228642809e2af55d971f)
(k 7 12 0x1112a62df114eafcf120a64c305575726e62b7ce3848a5c445ac254593bbc8899630460c24a9cace37782059628d5b0bf3a97b5778c040ce5ebc6229c9ab09495d71f212416b61279c9ab099986fa6e3a68a7897e6a9d7150674ddd25acbf6a88726ed7315bf0995bdc93a728e84ad36c13a4d78a8f10fe95bbc58a56d73ae22fb))))
(br 169
(br 135
(k 7 14 0x101222499d239cac3cc7c3d5367d8e375d9cb89822d45a91137d7b2125460afdea2d4bd849d211590c447aafdc33718a4d9d622c92bed1f4792b6fa9c8e9f618357959d2f72ce526b6137272ef2feb67b9994e29c446d63f2b653b7e5727)
(br 143
(k 6 11 0x84a4e819ee6bd2c7b849d1e23819ae8895771aac445de20a3f7bcac82a4a7484babca0bdcf6fb10d4255e48470a5df614a244c63fa9c06e4e9babe06cb)
(k 7 10 0xcb196f188cdc999110bd37e128a8fe56ef02fe5b114543ca63213ee6f0305fc866640e6e8c8b190d21b05356ae3f23a21b4184b7e56f72de5a97a5bc65983051e260c046893386a5655d4f115f9331d2a5c243d66695c15de16b5fa9e062e739424a4c75192121dd096fcadef27)))
(k 6 9 0x1210a788c2438e1a35ce384a031f11f27182a58d799a2af723a9f9114866e3bcf719e3e32e4f03057425de52c4b8ce3babe3e257111e30d197016b8fe2b244952c11ded54241dee2569ae4dba5ef13)))))))
(br 112
(br 123
(br 96
(br 73
(k 6 11 0x90c2c99afcb99354dcdd170b541a9620dd71f0d72fc40a9eae12c25a16a726cce4ecac4a9025388ecad0328b2147c9ec5cce4743bc8447677033d8a95188fc0d0b43d1efb)
(br 154
(k 6 9 0x495194749dc54bf9194866f0345c979038c9038aa1e1dcbd8bcac5594bb58fd4e4e945e7611e997a97b1311725ab6758a996c7b4cd399d95323c9bc4d571f)
(br 64
(k 7 12 0x484abc7c84957a3cac426425acb5d1e5699a7e81a3f1d0a7958548cf2b7a87529e067ec2c29e564ac90becb37a91d485378192b3acfb24247d663f2f22a49c53c760619c8ea136b23b57958a2a25331eaa2becb50a633a5eb5a9e433b22a4ad13989668183ac74fd7d9454be3f17)
(br 55
(k 6 10 0x10b4848bafcd740c4bd7a13b3b2f62e3c48f8189d90becab1522fcce1f653b583997c4ab5c4c6b2a720e5e55cac478fb23e5f1f)
(k 7 12 0xad0d59296ab12ac1dd320cb3f42a9c8f93f20b2b6aa24818992147745e564c517898531ee3e9d0cebface7482f09d989dd67958d55f94959889275ae23b7f4bc9d7d8958d58b97f310a69b97ee92f49b8f15e9ea55acc12f2dcdcca495e2d71ae598d5418fe3b93a51bec3a8bd9f92f4653181a3c7347)))))
(br 94
(k 7 12 0x3ec525f64d6274727284cec4987968c2c3b87f4a9665f92f0de7da127524c5b2ad1ea31121a43a9b6120d275544894050a202e32255247cfb0de58ce5e2ad2024062e928891334968e8bce62617c50a6cbf1268f8aa4224c4bcd63e2a448c94a289354c75f6072952fc7da6c0a6fb2fc9b47e768ba24449033791f49a3e12d5)
(br 90
(br 151
(k 7 10 0x12d352948522b0307d09941d4cea53a04819327e91f0a6e92662a1d6329d2928c8f55995247e6a21d2726e068f0c647ceb12d0647842c3d03257092b5f64ac8540c8bbed36d5132909592a52187a2e2767b2628fbac9b8a851c3e32e3)
(br 106
(k 6 10 0x55ca9aa5212268f9f70312d47e2a4dcfb47e062074789cd489961939529282dcd52b8a92555e122a48fc550949e423ed130eb094851581cec8fa0644d1f1f88ad9c5f29c7747ccf17)
(k 7 11 0x25b2b1359888599e57131319dc7d212769085395a3f1512bab93b17059cae1629c852a535558fd19b1d21254a2b3b7190921f3542d1f250ea7ea2a92942909260cab5cac9ea2b030a54e87b49c867640d274543a9139da8e8f13b89a568faae6a55e2ee9)))
(br 95
(k 7 11 0x12b44d154851f03f95c5c4ae162b4e62a44ed3251c4d097893121eeb22c7b4adc6294d124ca947c949b96b25735a98ad2a495c25159d92b24d218592d8bba449e028aa2643c48c251f2151595859424e99081f96c5322e2ed5)
(k 7 10 0x65272754948911f3a871c151597882a167716ca147e4a991c64966a19c3ba66564153b8fa2efd05342484a055a47d2b5242055b1742dfa8193749439a9c8f275d242d094540fead8bce4929324893a7a9472f22e7a8a2c5c8fd4d4b9a91f26b171331540bf5a2b3)))))
(br 139
(br 101
(br 113
(k 5 6 0x10a9548454e72549552a49d56c148490354a22152b12f6722f62b01)
(br 78
(k 7 10 0x29cad0f2b32c493216878af4462a4845792c90a9481446064e51580ba4515034e60a4449342e4296a1a5a43cd150f80bec4488957903112fb2055a52869589665142dabc9c92eb33c8b1242a5455d2fd)
(k 7 11 0x1211f649c7c495fb0b2071515281ac5330a93acfd4493d266a2bad0313d9bbf54e21290ba49e95afd858fd80a048fa1619b0b3a8fb3f5622b2fd8a885b35095151580c34489fa2b515449212fd4e26b0111d48a5afb41533092294911f4959cbf562d5)))
(br 151
(k 7 10 0x88cac88c0ceb14f81a26958fd40ca9b04528b56aac5f73d0b189ccc22425d3a6a9e2fd75888d5444963594ad1d13a889e3397dc7c5696a5f883166959ccde11f2dbf50312d4558220d7ef1ac8a496afd16639ab478af49d52c2c57532569d625b1d484f17da0ae3)
(br 51
(k 7 10 0x14e80bf459a3e4acb375890a4df67321e85895c3c336762deb385dfdfa224608fd9ea9cbfc2c7e8935a9d3017dcdc2d44aa9d0575a0612aa77db549d82931f60bf5d63f6160eac17da2af1040accb15690a40daa21f013ad6ae3)
(br 41
(k 6 10 0xbf35486ba4c122251616f114e2ff3b1832d2848585860d64d78f95efd16244c4ecdeb124ab5c2d8248496b557afb)
(br 171
(k 7 10 0x16aa70b1758fd8597b2b0fd85a06b30b37e8e9818a2bf4f1212d575c7c9dafc788bf88a4a2fceb6ab8c9592b27695d1d621632b2270d9985e9674b0ea58cad138f844dd303808a9ad5253a4275d220e3e899e286b061640cf11e311212d5495c63f)
(k 6 10 0x458bd88c043f9119ea8e445c6fb42c818bd45622f119a203375a87da167f598954e8859f6c12154e4dd2d5f8759f63929562fd1825385abeca4c2ca79b915868a7a27034ac59c2d3ae9))))))
(br 135
(br 163
(br 113
(k 6 10 0x89bf5254445acbc5e90a4955281a2c7a92d7ea5e51c2c4460a49612eb1aa28e5a254a30674dcbd6afb082bf5a24942c672fd3ad019a8f54e642116ad262b12be06cb)
(k 7 11 0x1f6bd3452109b97c0c455ea4d5facb1fa4ddf627e81a9cabc7d82242f54bce95f8a940c759f681a1690d15968126e8593540cfb10e21df6bd44874ad474bed094990b27e7db048b32d4e8f2769b96b53a3e0875396d1e26a88a0674ad5f63ac993d4a795e4594f034cc589d6d10fd9aa22fb65a743a5013f6767593911703484eb6589d2070132c8ea5e47e06b10a958af5f6d5))
(br 133
(k 7 11 0x34456b2c4e91e2fece53840caeaf530775aa4a49c19dd27795890a75f62044ec9d965f83991eb52fc49c52c105340b2d4f4529a929092cf314b5fa125aba1c14a9e5ee317a1a2858891132c689835912b5a97b2f14e3aafdea2d6024ac5acbcb12fc8f95d4b5a35911168a07497e884a02889972b2328ac0dd337)
(br 151
(k 6 10 0xfb1f665a9cad90d8988140d2b56e6e9992b0b4bf6564332d4e75c54898af2d6564dd362a44da56b52fc57b2d337a911758a91aa88cdc2582bcddfa8ead5f6e3)
(br 157
(k 7 11 0x344759f674c051510121cac9ca0a84877485f71f1fa126b5ad4bd2fcac97f118088f26afb445218fcdc6596a4c52b2b7372b8e917f3749d5c2fdea748fb444e91aa60dacce2fc58caeae47cb53ed1e47cbf2c4fb1fb373a48f1d67ec3596a7)
(k 6 11 0x1014fd3347c609574dd271d26e4943f6d7377184e5fa80d5e569394e75854b5459cf6b57dcd44cd373ed2b8089b4ae2a4ae3e4dc7d91651af45eafcad7189bd949aa3d4f11)))))
(br 143
(br 133
(k 7 11 0xc12d47ecdcab0a7bf56a9d4344fd09749c67a90d445e225c909e3474dd3f7eafc66975608c127ee94464e3a5d62d4a4beceb8490516ae932e4212c73294242ad6591d42583571d690c45e24c462ece81a7f37196426574519721149c4c3498ab2888cd90bc5faa7)
(br 125
(k 6 10 0x1051ed111c64493a7496282cec9c92156852a752f2f24cac85b12e8e424a2c84779daa6484849353ca3cb9909bbcbc398eee95a882a433d2c70320a81ab596a7)
(k 7 12 0x3c5471d27ea4b3b2ae7aa5e257477e90915651cb59592e0ce37ced4754d96fd3d55ee32ae16e5e19ca3a3d563d8f1163411d225c74d1d3241612af26a0c72f54de27ea9d97030cd88a1a938671ec74a2280afc20d1e6583ca3c59b2dfa242670ce47d9e12a79d89ab2c2bda25aa4afd0bf9586aa9cbf256e32accf09a39572bc4457e84bf65eeb)))
(br 107
(k 7 11 0x55c65bc478860d5c465168f2428eb2d4f3d12774c047ea6e435379dc54658b51fa891fd058a9471e2cb5889d24e51d6ae980c4c90860cbc8488f4bd8240d973d5393920b134845e9970d5890d2228ead4bd80becab892cf5059390396a2a979250f639cdd2b2d2292c193c3449e1b217d8b516686a2b051524c52b4dd82425154656b03197217489d0e697cad492fc8496a55c844492560c35fb0b)
(k 7 12 0x95c044866632e02fb1019b9fa9f8fd55c4466615340a1aa78294543447a1acb135344ea53c4603277596f19c4492b789624848771d1c3aa1a9725665a9c499117195343465cad3f14e44e6711789d2434d14054752486966a4cadfb3711e80853a042a60b0d445d2344599d5ea0facb2b24c9d460996892d68688896d967aa9d0978c9e16bf))))))
(br 106
(br 139
(br 101
(k 6 10 0x40c3c912a51475890f0129e49d1d44d2d7d9472728094f8fc4c80c251581ba48e9139093a84b8c224e38493a7d8a774897c44a992191897c56230511f8cbf562eb)
(br 117
(k 6 10 0x105079588ef48c44f11323ac247d847e32fd23efb58a127187524a98a12e97bad48292d7ea264bc33c1448bf67a2f2852f50d123112866629c53cc4fb434a17b9114351922639c263ec1)
(br 125
(k 6 11 0x8eac49cb148997b471e2273130a7276296a3cc043387f1f444d5253a458ae905ec06d6a39392023c9031d22a7bcc536c109240d3f52c62cb627111622773d889392728fa92f120688ba58aa5)
(br 77
(k 7 12 0x7f4cc80a321fc48abd8afd1139e913a395716fabbc4df80c0c908b5285337e9314762aef22219c6fa424ed0389a12b580b8c86860cac80d250d25ae98e83e96a5ec042258a5ebc4a91bf0d17f33ba6260cf2b59c62c4cdf4be121fc44d525394ac52fc9fa2ab527254ac662f7)
(br 85
(k 5 7 0xa147c8fa267708759a270324e17af7b5bbc5e9097bb8c49ddedf)
(br 69
(k 6 8 0x17d2b08962906f70675a889112a11f58aef093c45de285eea70a6539090a7137bafc3de26818c58494ae3)
(k 7 11 0x2b93ab32fca717ef747c3054e132c12a4f162bbc16a6389862bde1252b8c488c510703748f1202b36f9470e962abc90a228fa44f17793f23aef1622d50e529065fc4cb1c7dee5b0af7883c5fa8cd1c8c9e333779d24163e0962d61301718810ee44ca65a94e9108929d23091e284a94528f1153092958a4056a244f15e85b10a9147cbd6092def2b)))))))
(br 123
(br 145
(k 7 11 0x13b4cc151311329d22244eb4c60a47447c1537391227a84da847740d623d4c554c847a9368a8a1256c51225495d37e72bd89bc428f395e85fc4c2d5331d48844af44c94ec17a88ea2a98db505484ae9ea98ce53701085a084dc556a5f8c54564a81ba44d8c19093147c29ceeb5958428ef2b40d7e26d2d073ab93b6fa5e52cac3e94b0328d8a3144ca2431a443ea269b0911be9256ea639a3d7b09)
(br 151
(k 7 11 0x5354c248f8a5749e21cca78492c81885849429b21a21a9b5492713695bad0f3ed0d74875152a720649a6cad84ad43d51f8189138e421261cca6fb15251d2290a6e12bd1f62663a4150f262fb7a895c3dd617afb29c4890e4ed072b84850a071d263211f70d2d225925434bd7dc2536c1)
(br 142
(br 157
(k 7 10 0x1011e24d8f184a4ce30bd789d21d49b4cafc1d43cda6021c480aa29184ad44894980828d1c7126612154909029b28ca554b1481931548bd31501b490d16b01a494a316724b496b15d2b11f61d53220a9b26501b494d2576ba48993d47928e759c8b0d1cb0a829320612c1)
(k 7 12 0x15b4dc1ed37133bce3212265095e9425a84b49d030972b29281a56fb1e240df7134894d0f2bf529091f6bd758fb2a2a2a64988f32125709152e90ee479f631542c14dd1c908fb4ad825f89923e4095a738492b18a53b7ca317c5896a6297e7b18a74877849c68f48831c24bf3a54a484c14add753))
(k 6 9 0x758f32127698b149d90d3edd64d82cc85ea8a89dbd63ec123e18b1f2fe42273258191f18262d5e5709))))
(br 119
(br 136
(k 7 11 0x7497b1f1d27597a44c543cb8c5e94e15f39225e23c51574b14449223ecb58f844a4433bac9b53b047e897c0d0f484f18e87e9f63d1f6f125dd638d3d08b7888b2d6067dd1e260f23ec7d9c8f47e9579cb7c92bc4b793d9b8c11beb5a3c0e7615d9cd1d1f2d4f14564eb1)
(k 7 12 0x10f15e608c178bf45898b0315e78a071543499a1e81c9c758c14861a47cf57ea9c26662a72f14c62647c7ac4e3212d1f3ee1a26ca3c0e2b2f2765493b0af90ccce3869ea7d8b58a850a3e51e2abd78c74818b12c3155e85564e2a63ac59089d081ce52257b15d251c26d3d53a1443936bd227153149cc0d1f14e9e89117c9b99bd58305))
(br 135
(k 7 12 0x11321b0909184a220778995f2380b8c32e429595e4449babc9bcecc8c4e0640d2b256af4260a8eba410e797195115ecb549324eca738e1232c40e469920a8942521286024cd3b2722257a5fa448709097c879d93b17c8710f2f49e56a760bd429d824c871c8492b04e98292b484e38496aeb21a81903262c121b09978a3bad1d14a958b19acecf5424454f284af41e56a629d284a1e22fb)
(k 7 11 0x5892380b2cb32d42166e276c5132e32121f5d271cdd2781afc5e92b25e42622af7e89716c3eb2c558f651ce949cfd65abe063f471c24232c13391e48d96a775c7c848c1829ea3c460c265e9fbec598b162890ad425b15c609b5892b19c8762bf490bd481a6a90c062609189a8e8ab049aa070108ecbc81a0b4762a0271c249589b4e63a989127a848af61289c45f6df)))))
(br 94
(br 136
(br 113
(k 7 10 0xf13d5151e221d1645532bf162788f52268ec0d3248c4adea878abbc3ee3a4e53225701494fb247157588b0ae3ef32a10e61b62a997ac3c4ec4cb9606788af7d842de277a1d37899151378a9ca4de4248e26a11329187f89a8e90bc5eadf2023f8a13ed4a3bcf137ccb207018992d394f113182c55d717)
(br 120
(k 6 9 0x256ef1422bc7d3cc247a9691e5be1dcff0b25e2863e5f91f22aef3acaf3ca4c6f94a37cef3ec859de2ccdf1fe7b0948b1457a3a999be1e5f68b88ba8efb7593939626b1)
(br 134
(k 4 5 0x79182d7524ab901939398fbac62962ef)
(k 7 11 0x35c50bd442e8e97bec48e2aef20285859c3dea18a7b26dde1128735df7531129c9538a897c3cbf859be42d1537c8989b58a1703065899624ceb25fc05ca52d57042a64a184b144d8c510e7f39c54b1778c122a11f15498af22ad7589e42d4b4c5562992028a89732a24498a515e938f92f0e70f858909227362c25f737099c4caf2031737dca21317084c4cf6d77589cc4c44943151be1f62ab1315deab))))
(br 133
(br 111
(k 6 9 0x109086cacee23cab425aef70933061a262c16b8a523a92a5a98a3e12fb38c659210954a3c93238e324c48ea4efb2ce9ecac7724e12132872a4939f51710e93c8ca68e354a9626f1)
(br 96
(k 6 9 0x8724e757aa3c166eb28b13788737d9971710d14df6524f1167a3c243dc65661d42d8a3c24733a8e439a4d1ef726eb791e4990920347212909ee937d87912a731093a9268f7a9d6d7)
(k 7 12 0x17ef53ec5691d1228f8c8f5435a2f70d73455a2453212687bec3abd4d128e4dda2f747c248a8998ca421cc3a9617d95d7ba064ca3ceb84a1a424fb0c54257e89a8c9f8fe2fd3558a65e32f11e54c4d62eab809271ae32c24d1485f67184cc2487c0484b45ea464a922699425e2cb)))
(br 139
(k 7 12 0x3dcd123284909788e37dcbc3ad197ba0624ce57d893194ac8ab50ce6124c4e5809153dcfb20684a033978ab42c61a0b68ac34ab779457d88fac5157884dbc60210929bbc14e1a21d56789dc75bec58a3a2c5d689acc788f12c5667d9574be1a9b7bb0495895b8e1a3c50d27271a2b0577a064ec436567703912e1252acce314286967137bb7c849d67d8a3b9602127051622c6420dd03486268ec05c6cb)
(k 7 13 0x37cd10fb60a4c759beb10bf265ee548f510a24af748c2449612d121e1226f28a9b7bb044d885b0c051247c2dbdcd1125849aefb49a3ca287bc8552242a358939808b1272ef2721d6899a8d749bdd830d0b37b8c10a9425de95bdcd740512244a90c18e9aef7394eb5898aab24637dee3dcad37e4237cf54bcf71120ce43bd5be5199721548338a39cc3e021be913dda2e3))))
(br 88
(br 133
(br 107
(k 7 12 0x414292998cc942760221b2114e937b9052930d405f61ed6b81a3ec10f64061a33495bee6e55c4449a624e9561de32df086c9e0222a9d29a97c364288a6ecb0835f852a0acba893b21a55d1f82c9c40a1a3da6e6fc0d821cc306069d20660c35515a84ea6f03729565249dbdc1bc0e2ae9)
(br 117
(k 6 8 0x3a497acc3de5b1344478b8c4ed2f349fa21c3d90d78c9d0f19e22bf1270997899d7e15a748ac809d27e99d4e1d2fd8b9471f)
(br 102
(k 6 10 0xe31be2af0f25a90a3adf445c7012b24484cc45010da8892b629114cb7c98c7dc6fd3063f532888ac84c9de6afd4b51d13560c662ef113768a1a788538df3b95b2b15ab344e32f7)
(br 82
(k 6 12 0xe521a7e97e49d97211be7d8fb196df3ac451917e39832e4f051970321d521454364ecb4e898c0cbf5a8c50919da0513435fa72ba4959fa74a220d233ba4fd1ed7ef1)
(br 137
(k 6 9 0x1471334366e32d1193bc4245217d8fb7e8a949dd24b52f3a5e3170ee0f6cb3a5114e957315c644493becb3a4e95b2c9d887959dd1778b7c418be5f8ee344df96868a1d42f7)
(k 7 12 0x485012070d3945ac443b8bf888772fc3aa1c90a1b4d2ac3aa6596f113a2fd0203ab515da4c3486a6e7d93b254c6b214c3c6076b22f559a8fb23e81afe0a2d465c0c9abc622e910517f1960a224ace36f9ca1ede237c0aabf1bbc59624c7706fced05a2c9c5ad555fbc50f395d31d))))))
(br 113
(k 7 10 0x2432f1273919a47e5e81a648fa2657a8c1e6625a466ce4eb909031a33b3dc51d9b1f8cbf45f862c4d0f7ea4243dd648ceb0ad4bdd7172771f66c444e47ec644da3b216295b40c8989b8ba073b22680c459adf29e56ceb3f43ea7a88c8e1e334989bf2128b0f10e4e90d2763290bae2e81a3ecb)
(br 85
(k 6 11 0xfacb1d222ee965c0cd709945d9aeb2425989b21d1723e91608eb22323519beef19a29e0618f959dec1404899d88cb363e759aef7)
(br 134
(k 6 11 0x116ef47c80939778a92cdf675a8c3483bc9e6612e3e8889b11797cac3b9121ec539c9473b7b87b927392a5f6233110937b9eca375b044050f60ba449dd249dae1170f272abccdd6cb)
(br 78
(k 7 11 0x13b2957ee9182df0ee2648cab59a5fbdc8991116691609252648cab4b31f59aef0ad28c996683dce491a32f76090345cbf74b5c24d824657e24e97afce92cd1788bac24dae48a068fa22fb22e43c239af031be6b94789c5dd249c49c5d2147df62bb27132d74cc21883498c643a331743dd6cb)
(k 7 14 0x1830137c49a06e92b6264ad3f656f70f248dfa1f5d297c7c77a424ad1f4ed823adfa3dcb36f96919a909278cbad96206a719660c3ca0c7d1321edf748cd1d67dc44669d6fd0779f67945ed21de7d9d7315492f1dea71ec8b8cb04689aea31263bd52448b380b7c6b8d714799c5dd67eb2c37d8aa389745cd7499032b51532d4e43cfb8fba6a681))))))
(k 7 10 0x1a29920644a3e4055acb12737d9a3d4df68acce90f71aefd4c88faa49d2bd1174a02c516fab90913644e1648c5dd24550b6f9d6122990914487353c7c39c540d30943b14eb7792324e436775b1597a947819094c50d9d98aef28a3d4ce2cecd22f311fb093d6af2b0a6338a7134e693a762033b47c7deec1))))))))
(br 85
(br 127
(br 107
(br 88
(br 90
(k 5 9 0x4666b670ed6fcfc80c5c44b9419d3711232ef2024d5257b9c27790b3be2277)
(k 7 11 0x11b13a3e47cb34e524d5c5093246c3c572993b52e0fab34e9b4669be1126f24c46de244dee869dd1765aa4868cd41cdf548772b53a88ccc78a323962224b113d84bc4532272f924d113c4b36f92d125438e6b32964e5f3173dd96910cd36891d9de21f427b2d52172df265ca454f12e5de2e436be44c8faa9274cd12644b94eea3))
(br 90
(k 6 9 0x8ebb44c94144ae455d1f77c248f98b1115244909276df769eb012824d53ae10ee495728088cb2d253855284bdc5c9fa4b4fd9a827a64b972a130b)
(br 98
(br 126
(k 5 8 0x11178a12ef434e52924a6128ba644fd324a67644e4a84a2e4a4a4c5e66f9)
(k 7 11 0x10b27f1b28292c4d1114b848cb768b9226f992a2245c2a51f251f30746c84c46f66d1ee4c5723ddf2282e5889250d2a924a83be5e227ae5434f9296ef84d5c1ddf21f294aa4f1478f14f5138d854bc492be509838474f966a7a8588ccc225e252e120a6a10f61de3a9972a1a0ee9913f769323c64a42d055252d13494bdccc88cfdf2a3))
(br 92
(k 7 11 0x21c914248da0ee510e446263f48541511216bd8a90d2361ed46ef8fa244792255c45d2d0b7e87c91ecd998a5ca422e833b47d4693123122bd9291923a3ba2aa92ce7e266df131a7c94fd86845ca494a4652d338eb7c146429335d244c24fc3bcccd649c95f2f7)
(k 7 12 0x2044894254a2245cdf8084c942851eea90e64f41f3dd0e9111a9d84caa4ee9d65acc848977293d42483ce5f21171512a7ba4a89a15c242ce523d4237d572166f8bec6ccb494df35cf43e667130d613d336f8f965a02f75491f19701112848ad7b9be691c299a2284c2c9ca122ce16256664fe26494cb7bbe522bd)))))
(br 114
(br 88
(br 111
(k 6 10 0x85a2eb9202892551122280a84446624545066f175ca369b1679695e5ea224d9720fef127ef93f49cc4543070e34ed1b4ba4eb3)
(k 7 13 0x8aa1cf10f944cf13455e992b45791d5c87f0fe75a5d5a0eab921c86a253351ce44a532264ef132b34b90f1b24a4484dc94d113ab525c894ccf61a244a5d5a2d468abc89966974cc4462a623144cc5d5e29630b14b32e5174391722eb93452efd1a244e221dd552f49ba5ac54352e4e43b9ec298eea3133689475a8595ca655e858a92d45c9428b1726717244942a345d0f07))
(br 98
(k 7 10 0x4f498ae44f51347be42cdf2f1080a7a9ba79312124ccf5de3c4f925e271b27a45d322049bc251345df2fd11e5c91a2a489cd6024f44cd061223735247414f4409431d0af898f19ec95f30724a1c74966a2e518a0a1d0223c7ca8c9f96a23e6713448ef11e4bc4c2385d4bb353311)
(br 92
(k 7 12 0x21c51bbc4294644c8728d052ce364a64a094b366e7f6f8d1127054760f1510e1ae4a3f48f598fd89851cb43b90e9fbe4d144d1d83c2c265f22b451d051d9c8f942c689f31325dfa10ef933505838f91d4a3a66919ac83a8c42a06969ea50b35bee3)
(br 89
(k 5 7 0x11e471dc508de122d12a51ecd0e344da21f29166a5c808f992842a8480a4622549fa87)
(k 7 11 0x819fc8ba4b1324611aa126667071be255321d4a528241e3a99688a09a4338ef1d23542e31f22bc7c9dd1226452d26f9274893bd2a37c23df3072224488f40c050e22480ce4a92644451b80a1628dc6f989ad489a0e404134929ac7f47be509489071c60d63ec060e8f5488f10e38dbf3d44c22d1e24c7f38d0ea35090b20e469398990f0110f3d20e0d68f898df43be512bd)))))
(br 86
(br 71
(k 7 11 0x25a518a349ae42e4ed51a0ac126e7ba222d47ac54b6c2c47e3a70bdd7245484a26e33b44d51d369225abdd83031263bd823ad01107404d2e31dc9b91f3ba4d9ad1085769012924a9d72771a1622acd44cfe0593a91ac10c29123a6f9a4997bacc445726887bae50a234693dc50c75018487f1be68c2d013b446bdde2384125ee9b4148924e1dd017b9a5821fd010763f9a44fd09358d30b3b522bd)
(br 75
(br 89
(k 6 11 0x11589a0a66b44ab9133fa16c12148e85ec251a85a444b4fe37d2270905689a440cde22d2a0735e9251a46cdf3a875244d2b112299)
(k 7 11 0x4daf4445c7031c7170d64a845c5c40e7ad1718cd1d678a1645af60e40c45d7a6b898b1304e31e244cb160851b8c935c965df551a23dc8aa6d721fc358fe9b5e86891658a0a42ae5c7312123062e0d2cd0f666a0ab91d6b16891328c8d946b977835b44309138b9a28d10189a0a7b9a50b22e0e6757891748ac57b1f))
(k 7 12 0x12658d54253134158228d6b1f116488e322cb16889b162719eecb8b884b2c9c972e38193b1da7bc5c4157a8193124b3b4ce2ee319638e2e38d7b070e32381bb8e2eb337b7c9c93559da2262678190359850c1cb3266e38b8a137c458f19292d659be84c0c3b8778991f45dc640d964d9166faf4a492544d3f48cdf96a2eb37b92905982c1c3060ea31ed371822e5fa0fc5ec1d178a91778ac5de7f)))
(br 128
(br 89
(k 7 12 0x244f68715d669275aa2a4ca3d172721ec969ef4d26e3dca63dce53f4392e06705272f70d284b351ec1127478fe4b52723d227bb2c3f8cd9395b2824a5db47438a4c7cae94924499a3d6d2e8bc6c49c10e4e6f28a36a5e7656e36df)
(br 101
(k 7 11 0x37d0d2f4f923e336f659d1f8382f6ce8f938bd1095e9325aa3cdf0fef97b98c21e269187ccec3fc8d139682755ed116af98da1229e5ac4dee3dc1ad5e5308d28a5aa3c6f67939dc409ee24458a6ca1338f95789aad6f714b7cc6c589eea5c9d154250f17)
(br 131
(k 7 14 0x4a448cb451e723c66a7d18246a1658917332aa9a92747ad49ec248aa0a1dcbda2c1a57a1dd833350499116df1c6b59a88f05f4f37c992d496b15414767ea918211e7711ac166962514952c5139a91123a8aa235511d66a0a8f9f83591f1f4a49a93f85a832744d23b3b442366a91a829991571c5ca2a3622c4ce368bce57a08f55491d9d2a58abc99b148b6684790a21cee8114ba29ea96c6d6af9)
(k 7 14 0xa922623d1abd334b108488d7b9de1a4d5052261a48d478bc7b99d1754894b351368850a8c99bdd174257a28c99bdc4796538cd2bd344cd0774dac5050a92f5ee789167a9a3139cb048a95b45533478aeb44eb28e3e33445af460b44f912f17718e189c444b8d1c794f16a41582d13e4ee0af4b90f139f8f98bc6c254489ee59d9a60a3e6e4fc60c3460a6659e76d10c651be42c4c19dc5dc6df))))
(br 72
(br 88
(k 7 13 0x25c2fc1d1f1be3e51740e4a2f60ae31943793232bbc14d0e3d946458f92ce81a2282b8dbe8920e0d63219c7b5aa546090326ef93692a5497a9b1f28684726edf27a8749d1f1fe060677ca3298b7c06f494aa1e2ecb0f97b9be7ea3644488a728cb049c9393dd0b0cb47929478bb2d0e1a45ea76df4b932b3)
(br 123
(br 71
(k 7 11 0xa905464e6d81b04369034b4a93d8e1304d2b3266848674b46abd2e4b188cd25670b0c238d16425631823ad25352a4f15985eae45eb04a99f892accb52a46b11f92ae4750d6505393ab06071d10d5e90328c5ec949bb2e3af9)
(k 6 11 0xb57c86384b7cfd25c4097ac1226819325189fccc9bc0dbe6b20645d2e5ea6c0bc21b050e42489ce4fe45c8ecddbeb31033393b8b889a8e93c0c7cc5d0e18d09226b332e4e51d9bbe4fecb))
(br 133
(k 7 10 0x931168199c7187f224959fa5c34450d560e37caa92a8b71893a6ea7cf596872264a9f244c8897a689f2279f841cea89af4b53051652c424d15e96b3d81a3c938bd3352e13796be50923692a1288d1d0eb3)
(br 113
(k 7 13 0x2d51306765983032e440c5d051054b90eb30e18c9554e4fd898b35959a2ce0a3341d58341889a451885445722e5a28690944505598b9494c12ca82a271124a88c9e067b1a22ccb97e866c9cfd4ce22868d112f052be128d08796a321ad1117a91d5445e4699ce67a27f3b518cb067aac0e26f90f65243459b2741d1e4250349d5e4f4cd40dbe40d13166cd414a32552f1d)
(k 7 12 0x26c578d10d6973bd261df05444bd44c7c549276096744d9651913254ef2cc6090965a1c9728cf626459c24cb4693d44cb53063a26e4db7d1b44c93a8c3f8af44cce37e2e4f49cc5d1b44d0e51b2df2ed)))))
(br 142
(br 51
(k 7 12 0x23c66b4476aa46091122acd688b13dd537b0c123da2508e35ca2c7b865a4af738c24b7b7bb04b15e860bac47c8d0b46da3492ae62a6646d334793932dee28c71a46f73342126fd2e6e9193ef61dc9324af745be4628f53b447a4ef7658cb19b47718b128b4718262d5e260d1a3b2d270bd3151e1ea66a3cd160d5e3f031d626d0a40dee3b42f4fef760894a5c58bae0e47d964dd3d41ca5b2dbf17)
(br 44
(br 75
(k 6 10 0x77ae4779667698a44d631b17a59881ae4b171b7c548e33e5095c89368868b35630709338d155c8ef62966344b3668772ccf1315631118a4797a689ea83917345c62367f19ae359a06c1)
(br 59
(k 7 12 0x117070e35c98a8518a38cf75c9525899aa30e37796a3459a7b89ebbd8a991322643fac55ecb2cc50946c10e3898b98285ca4c50b8d460512d64ab92a4551a43e8ea5a90a1d4692ab05ee30492bdd9a8f)
(k 7 11 0x32c58a548b2cc3e91a4991b24c8eaf1de3be6e1ecc1166df0d6a308d81966cb7b8b92bc44e2a5aa12ef334cb3060e7f27a898e30c1335c6379385eb04b93e4d12a60e0b56fa0430aa4a10b5299eab917a2f6f61fc75598e34653981b05ee8f)))
(br 75
(k 5 8 0x11119ad10f966a643459a78ac438d13688f759a3281946c1)
(br 59
(k 6 9 0x77a8c51943390aa1858a255a2444f71f277a8d730911f779ee3bcf75e8b165bc44a8993451e7b946cd19a3bd115c899205f223da21f29958ad4a48933ad0509368b345a9f51ec1)
(k 7 10 0x22ee3217071f238e2e1622852d89c1dde21a59b7ca31425edf259b2dee7f1de1cc6f99737238a1142f92f4d11269583abc4b59a8988b304b511c71b364e4fc7caf4d1254cd3ac8292d89bbe0e2d4c140c8b1255c9e27ca0618cb36091dee8f)))))
(br 58
(br 156
(br 88
(k 7 13 0x2d42266ac12544e982448afacdfa5a954465823dd96518957ea1a7c97a4650d3e56b6d13a5a8b3455827c87cb45fa3e44eb44bd0b27c9deb511288b07527d10e459be37ca34d5e2b9099658f90de991dda28692e1fc873ad66cd)
(br 124
(k 5 8 0xf51074999b2913ab51a25abb41ad9628d6a5eb8cf7)
(k 7 11 0xb918278c0c23d8250acc7890960af4951422f5e23d50933483c1583770598894b415827888cd1cef1ac9768830ae442a84f10719dc7f779eec115e38d9a89b46ee7b0615e9093dcf15c876a3eef29eb311584912bd608c1274cd68a347b99a37c7bc0c495eeb320a52e3e8abbcada3e7bc35722270310e7189920ee351a0aef02b75acd336092908a9513a719fa5aa2b131d68a9ea9ba26789fa86b35a341)))
(br 132
(k 6 10 0x24ceb3f48291f5e91146d67491199b9578fa370341c9ea3e38cf737d07a0c5cb283bc1487889fa495825a91f51a0eef)
(br 140
(k 7 11 0x334b519a37dc6505ee8b94677ae45ca268f9fa66996f11e2ab86d669275a9417eb4423c7dbb87d3bcb3c5c5aaae7ec0e8222c66c0cd111eb385b046f8cd306ae22cc122297368b91e2bd518ef1f49b5a91f1bf173bdfab1)
(br 148
(k 6 10 0xcb29682b04cd0c1669e2d12e48abdc508eb3d4f1689de46c77c4d827eddc8d8f744cfd8b94b44dde1df153c4b4bd5a3412a219a99b8e2224af78a85578834bc51541dde31450a3e77c5dfab1)
(k 7 11 0x40d2515efd49d1b20a3d4eb8a99a5a917525157ed04969de454bccb53d83896c6c68bf63e89913182ef92bc4999359ba263443ebc4439461f52ec118251ad6f23447ecdc659056088fb459a5a9460bacd25a6958de53230443b348f45483bc4a322a93a5aef5c8fd40d2746c71ccca342c78982598c11fdde65ac69311)))))
(k 7 13 0x5cb84ed0fa46b04a10414d2e35c8e35492a76c5c1ad132227eb8d7238d824ac0c6092a152788c2f7b2870c5494bc43062a84a2ef746af43e881b8c7f229da172e33d8b93051ad122e265da32dee838a92f485226b5265c666be438d7240c32df2af25cee2847d26af1304b55e844cfa9b1dd523e4a91524cc5432d1a8f942fd22eb56891507ea1c8d1dc6157b2c37e2e688877cad52ab1))))))))
(br 119
(br 124
(br 107
(k 6 8 0x3dc969099ec448886f848738b926df242748b14246fc84fd9e913424fd7bae49e93249d46242f14e50988a2e4c494cadfac5)
(br 72
(k 7 12 0x12adf1173f5be4cae44242052e53959379190d444a308786b7d139385799b93d4c579732323e0e44c4394caca7284a4295b7e2ee32b2829622e64244488cad1749cd19ea9c88a2659d0a21d1e4c8af44dd23a48745d6646c91c9d094ac4e5556fc5d135ebb4958d52990745dbe478b594540a4683a5a85256a124d7248c9da4695b7cd52763fc952d23c83a7695a4a496467684d8bce57af7)
(br 142
(k 6 11 0x45c7d06d4857251a36242889858b090b9719ee22f3b48d2b6fa36f120e1ae225849dbc5ee74a3645d095e85cc258a850429dd8a1dd26a91c6aca2628e422729958889ac531485eeb5)
(k 7 12 0x1092122860e4f517262f76fa3674ae43a642494d57887f2e50a4c89310e49a143ea6612c518a3a64244dee8bad48b91345d29788a115783b1488a7adf46e12749092bec590839943097e889bdc4cb156a45cb2923ada529ec9c9b0fd438fa5997a4ed6b13222518fd28c852d5124c9a3093d67275))))
(br 118
(br 96
(k 7 11 0xa2a1c225aaf514e4b87722c242d5211f68e445050f72146c4ba8d137a8a725c28e2aaaa26909f41ed27a3a2e3165687849d44a4ae184812563a62e829ce1244c573dd057aab44f5ea40e2223ca0bd4f74150d4484b90b1374853911486061534495e1b2723e6a8578d83595c8788bd4e99c84121c369eca0953a388dce6fa54d415695e1291)
(br 90
(k 6 10 0x89464245be6a90d4e4d58caa444889c74b14cc444b53b899391ee2a63690b5e1a295474acad2be06e90a62949ca24ea2568da2ee96b888b5d325693b2768bc6d112b5221331122f1b2a63b09)
(k 7 13 0x2a91588ac48a9419c962a90a39fcc223d524e49da3e8d88788a268ba8e44d5a5748c249c86d8ab445892d4291d07d8e9af21548505431b1471d085a486bc4d2150c4446d524845490b1d2c861113213aba612c5)))
(br 130
(br 96
(k 7 12 0x5393253275073d421ca64ed724847f44d2727a7bbaca324647a7af59c8d504a899ea87242838fe8aae46284553966eba39d46f9360949dbddea89853c1d7258847bddd6ad1be539072faa79e87ac9c81c8d17272bd1312994e47ced2b7b89745d0924e84a4af729e3e91)
(br 92
(br 139
(k 5 10 0x3acfd273154842bed64ec3f50a3ba9c6b9e8372bc7729248a9e8e2b4d541d15719313f5ee53)
(br 163
(k 7 13 0x44c34a3c23f573acabc9d0a2c47b48a431108789a0621e5691ba43a8bd4862a165523dc45a9d22d50ee3e91e11ea7568a721d2229c9122daefd1d6688fd45509898af2164e3a63ea31419c9fa2bd2b8a9d64ad4b4564307)
(k 7 11 0x11522248a427ed7443a0ed120e90a2b4f26a21cf729e461aaf731515938f725ca749cd78f8719ef5747e5623b3f2532727295c54fd83d4c25c8655d03499393ad21256fd1cc37a454e1236707f57718fd8f9213f447ab5ef3b)))
(k 6 9 0x8f1ee83847492f74961291222475aa4655a92927122af2a4e56f946b109da4e1223b078ab446b94174a2a0b26d226fd475624ad1d15d23f4945cc2998483b9072cc7474c2552c5)))
(br 94
(br 136
(k 7 14 0xdf42a3ab90fed12aed7304b50ae4e5c6911726290950836ae4a122471b0444ad4ea1edca6b9033d52287272848af2448f1fdc651c84a2e50d5d8a5ac4ca388fbad2649d477183aae58aa31728b9be49c98c0e2a3ad821bf07729030d7174948e912df48814c6448a256ab1)
(k 7 10 0x2a43a94181bc40b2f778a0e40e3286c8c284a90ea8ebde2a4761a7a87537de260ca4948e36fa36304912724762adf7b843b0494c6c5662a15b4b23e1fd432b7b926df316123c48cb8d1d4240eb137888784ca451656759598e9354269660c560f17))
(br 142
(k 6 11 0x8aba457aa5111d229e22a28914e4245ef0d40d114290d1d2f7548e917536952f78a8a3c0c868a73e9b42caa43d50d0da4642b91034357240e223ad190ea3ea6d62b5)
(br 72
(k 6 8 0x13b7bc345cbf4608c189921838c10bf217ea1b2316227a8f24e7aa9c9b22659547938598fa258241c7e939a3ac41b54e2c5be8bc7c18d216f89ea1d168bb8d7311)
(k 7 11 0x22f072d47196b41e2ab940c50927628855c95e53c4448d117e95915f172b244a53137890d26c7bba4995a9211431122f070fa21e229ca53136092b484a39bf1f242a72267ba43237a9191498aca5173a451c348193929d0a5aa2b1111a8b96a285174462b215c9d43a48fa07153d57229e22ad)))))))
(br 111
(br 133
(br 107
(k 7 12 0x4141267d7c82a72148be44aa4aa965ac426a3f54a6914ea124448a127e93566c4466a1298a227ea2e96a15f2b91227b92a2c495ba48f90a47aa5dab52962a64288a122c4459625cc8499a8f19257097b854a9658cb5094c452a12910ce5dd1e4bccca7911c0a5276848c1d2552c85f2bd)
(br 92
(k 7 11 0xf117a7eab48f10e1cc3a94248a1d471f25091e74b94a61420fef15eb94142f93a68a2e68793cad1d2fc1c90843bdcf115afd589030da850a64288b484ac9acae29442a447d2850f2b7c8f10815090af972a9c28511085244359d50ebd78903395fa2c4aba5c35c5d2741ca3131b1919729572b34f59e5683a1df2e3)
(br 102
(k 6 8 0xfed165ab48296a818a9246a77b868c7c56a6445ca5fa29d0372ac44acfa2560e12a915390324c7d29e8b8814888795b2d62f9)
(k 7 13 0x24254bb43dcb154bc4ac95265c04d122221ec64448f41d6af90ed86a2e45a4241ca712ae35a88f5e8f11e2b1206ed22ee93959668c7455ce627ac0bb4e92a4f720b174852b609574c52b0d178c7d7b090f947921539a210794bc424e9171be4f74257a11f7697b09242a93949593145c2a92f2b5ebe454ba596a5))))
(br 139
(br 107
(k 6 12 0x40448a124059625437d4d6a8e91aed2429c9254b6de1b49293d48bb490c069691a529593a2aab10a980962cd1222448549af481122b999be4fd)
(br 113
(k 7 14 0x30488868af4de27b0343478bdc90c1407d6a5897765be63a2ce12910bd344f1378fe5aa944ed661b53d484955a8b5bb582304aaad482902245f33158a6c8189984b4467a6b102928deb17c8a9206bd1362046fb1a76f97bae476901096f948898a4493bc4a952a123dcf128a9e88548dca4f656f95ca1c8c91140d622c59692a3ecd)
(br 101
(k 7 11 0x9721e570923f030af2b5fa7293999a3a23ac1424a5c65ee0cef739487112af80c1460901488955794a24c3695e122642054b091224c936c112240ac63aed10e16a912bd1d4adda06b99abc35926cd8088d21c48e8a9da568eabc4988ea626f9990e915894b08f3b4cc2f4e64250e9dcadeef9)
(br 89
(k 6 10 0x16f41437901b7be44292b8493b8e94aed1d240c66ac4e93b51d9b8749f266e5e567f0cda5876cb41ceff5703f9ce1259d721ce4ebd95bdc6a91d769fa6694b0fe5c9cdef1f)
(k 7 13 0x1ef1d4240e6f740d7ab93343c57a1155c8a6359cabd12b06f99abd6224e02f94168a2d4e53a63a2022d52af966c1c2c43a8af4460294b34b97c840c843fad5da08160bb42366694be4355525ccb57cbde560cd58a52f90e557a23014260e9b)))))
(br 124
(br 131
(k 7 14 0x49c4966f030b59fd2c2156a4fe531b2228ea520ff97808a14f54f2b13390a361633338d273dc2e6bd93a367a9d67227f21103334f4cb445ca4a4a728b33424a2996f749e560b31b27ee31d33d26e93bde3a4ac204957aad4818999f596cd80859cdf3323a93bdc936bd4c578630d66599a5ccf5290c6d75892724f1d35dee1550b90f531728b7181ae7ab10e9438bd6bbde5723)
(br 123
(k 6 11 0x27249e3ae3122cb2cd3735c8190d8ea4e599af5f17240c8f29e3a6b9973b059c26b611f096b9c72316a26e1221ec60df1d08b21172598d70b6a71bd0a59c7335d970da98539af574de472b)
(k 7 11 0xe309fc65c690a3b3b0abb2ddb2313bab8a7b8d2e4f49fc054f2b2a648472cec88c0490c8cae10166c443b70721afcdc498b11367f1da26eee972a6404f5af90e2c59a5ca9e9e3b4adacc8f93890ce52b2765ac7426ebf331660b524622cd486bf0152e6f1b)))
(br 118
(br 129
(k 7 11 0x11d098b2d331113215e58cdc8729d6b011622471f4151506344c85ea4f4245622cdee998eb0447817e42f56094a4395ea90572666257ba45985747d534892b0ad8fd4c9b90f236587b94f4f38c749477bcaca78e71f27a23def371365393b47a1d8309)
(k 7 10 0x4850d414972124ac74a1ab54a84dc046b86b7aad55232d052568f91f092c415d22245629fb5d7a5dc95a3ea72773726c908e9a78f54dd1c3686b4893b132f55a952d759c6c658b3609524e51d1965eb5c9b8a859c7cd726f2115a34ea3acd822cc1fd666bd4d7b2b8486bccc122bd849524758247d4e1af7))
(br 130
(br 131
(k 6 12 0x3dc58c844066610157ccc5ee431b394d7319162bcbd9fd1c479962a5c6202a909922582d17a9fa72d4ce9)
(k 7 12 0xc12a6cb27e2f64286c9c5e953ad9af2313da380cef559d1eb64345990190bd4e5a79013a5af1b27e394b1a7923659ea14f3b7b8d11ea2f4b1989ef3b71c0c338b34fdee6b9212431b1215ebde7640c2b5c69749cd708f8496690a52589ae33602f7a98cd3d43453554deb1b262122d1305ea74c0e8f1f))
(k 7 11 0x153172b14248f9ae24c46887a9a260e49d4771bd471c0c84a022f454a1c29d7254c84a3255ea41dfa30448ac50109dc75c72121e062a44d836c7606c122a5092b548a78683691f1d81ae490a1a48c878a891a3e1253d2723c8783af5eed5))))))
(br 107
(br 133
(br 143
(k 6 10 0xb512246d259691784913222a590952ed16292a124ca0e8bbac52a6a0eeed90a12e905aacd4b435c2fd)
(k 7 11 0x404f92a27299b0714a54a2a4859a12a772cc8b5aba4f51ee266f754901729223e4769f355848952c4a98a905049b0a9a92be4e93b642cb21a12e45c1572658b2c95074449ecb4496defd24a44dca1432544612495fac57c81ddd30d5a865c4d110b5438d6f512384916f9213051225a835cf55221d1384a2a82bb40aee110ab992a0e24aa95a8a948bdd7a8f))
(br 139
(k 6 11 0x32d1312951d3324d1f83bac2bd628098a8aa3e65c148891d89bb4f106d1bede60415c4e5ac273babe669f96f13d57d2c11242b143eb345557cce0ef9)
(br 131
(k 7 11 0x47dd72144ca39cab11154990d7e890aa5ee5881d0f554abc2f8de1bd2ab165857a3e1bc5f2c656950379adee58aa56a4cca9454b507e91891d7cde4fcb547bdd7ae1162334a0b95724598a1ea7ba449ca15155ec1489929478adcacde2bc62d5c5ce7f4ba989142466a3d4f0c2099c79bcd6af9183b9bc8f2de1c44652f4f27a92dbcf73d4de2bd4e66f9)
(br 123
(k 7 10 0x55d21454a33f42435f3787ea54a98f86b47ad42432556af484891152c5929095695f2142ba3c9dc7dd20973bd7c9c8b186a1289c7c8f65bb42f4de49d1e65966434b348e3f05084c9462a66fdaf89e2b7332129dd3d961dccb52c4950d5c91362cec9f85cdfe4a74c8d1ef9)
(k 7 11 0x1092bc8fa4a162a380a1228cb32a5095a850c44b15ebb41dd25a3923404b1264e99fc1455ccba39052f45ea12ed18a22cfd9bbe51e2d44045e35c149394732e429abb4fd26611135d7e4ef9578225fae11d680c14f124a2bca8c452562a0207751aaf5f99be4548bd11da3c6e0211ef17c94174bb67e0f69fb8478c3505090c6d118083312b2184bb63f13)))))
(br 123
(br 71
(br 124
(k 6 10 0x41d374fd570de40cb593d4c89a7e494e937cec52889d3c83c8cce0e25090e66b14bd3a88941c81c8cb348ce462a265a865b344b4de40a46a62bb3912d5ac1e4701)
(br 94
(br 128
(k 5 7 0x91ce4468fa42436bd51247d1d2070948942d51419c94783907277034e6122068ac1d6ae1)
(k 7 11 0x9dd2491c0d052125c8ed42c41e16f12d43b5825090309a39d40da42a4b0970939205e211a9b20a6960ab4858a58487120572355e2414859f4696094710a6f10983a04819072ca4dc31d105379da2a41ac6f1289b1d3b5c24e496b55e241d2527a44a4ae115245c2c9cbb6324dd4744ccb07f59a3f494349ba468fd4d0714a37c761291))
(br 129
(k 7 13 0x41cbdd1d634ec5698a2a47d6088fc25731d1828a88cc04b3305154e66a4e443ba4d528e80c1d3b9192751d4f2731322653d1360cee3ae113b60859d3e4e26c91929278fa470518221260d1cea54cb55684cb04cb15d2213689b050947e3aed0b3a793793a3a51d1d465970b)
(k 7 10 0xa33391336b0466ad47a90f012447087d309075a9262d52241c9ca0f0580cfc9fa4ea3871d1cae901a49358f9eb23708e92127aa272347dda4dd3f0c1768c14963a48d1c48ab616b327260875244c16a8c18083bb05da23ec127307252244b93063ad511d8fbb6a62e42cb06170d))))
(br 63
(br 139
(k 6 9 0x52c609036a9f3131f24d5aa56850e4c7c8b913cacee539253e4bfc0cc14d8b121276a0ac1162214a57cba5674f2be958a55e8772f46ac4eaf1f)
(br 124
(k 6 8 0x10744c2047899e5632d072ef1da9d3c81909919098ea1a4844c51d25ccd965ac8ecdc5a85e98b1d35c8e0e29e99b2d03125429d2122b36592181c76275f)
(br 94
(k 7 12 0x273131c290a162664a61292b8495a3eed9cab459a0a24b4f84a1a8587b15a51b850b899c62bf134a5054fca38fb04af93640e460e66b246778f83ec04ad2249b1233da462685b542e62a26c8b40e420d31d23f058094f788c59c87d49480a3b3f0773e9434f29f1f709531372311d1debe8fb86130715f2863a8289176a1623f531432942e12cb)
(br 89
(k 6 10 0x2b465b043387b19ca574866ba52247c5919d8224a7ac4d0347c8e91b0956b84568924e4b248d3984913424916591542460a7f13434afb2dd2ed2ba284338871da3fabba489c9494b2e9f0b)
(k 7 9 0x20f4f1aaa71e23d626772528f9291171d6a94f20f1f11f3bb543063eeda981ac591f9473f85c3422dc2173059282d5c27727f0b748770f6b522657d2333ae5aa404afc8c9a91d48d1f5a972e18390b44c8ea1248626ed4159703)))))
(br 55
(br 143
(k 6 9 0x954148692a6a9d670a0757182425da6ab2c207078e8a565850657071473b8289cb2dda44c48a94fd8b9c297)
(br 167
(k 7 12 0x3e4474a62f626772768990d354e9b5a6c5e8bda3aa685c1c959172126a886d6224bd2a461898bd9484905ea9529462cf1348b2c314a36a98255c3f17b133b8e10972a4ced53053654d3951d0b83844b1474ad41d626b13044aa4596871723350142dd240d5a2e4b56a9570698ba041b6d685c0d820a70b40e0e26252cac40e3a6694b174cc4b891588a55abe596a7)
(k 7 10 0xa37ca068bb8c2584dd6c4da1b6799a06cb029c04ee3e4809f28eb2d2f1325238d130f9161b5a5cd7039390310ef991c1c3b88688729dae560ac35a8e264ec12c7f2b07ead83f4365674dad4e3a459ce99ab845ea4b05206f91d649c62d052f1d0a7a0c2e0f3f)))
(k 7 12 0x43c9475913284b9439d48bab4214a58499a3b55f24699abeb1aa717bf81964b35d4d2318249ea6774ec7e5fc81d7c2b6523a45ea0652d7e3a2a4bd9db54998a319620277c7d4c7f05153bf8ad15d5fa695f206cb9cbb4408ed0e6bd178bb92b3392ceb266b1aa62fbfc5d2f1f))))
(br 131
(br 87
(br 139
(k 7 12 0xb922449a02136b124dd6449c44c977358b92c5d67e8eb1cab974a3f05162488c5252b12a5d647c9b256c5788a142602d52423572324e72958b92846b33495ca48ea9690a4688a560e33949b167a13d81dbd1b4842656a93808754048516b3594a88c4c5bd3d3593994c24284e5628914e4e55896b80d1666f9)
(br 163
(k 7 10 0x525227b23478ae41f4b5759e2b112e476060fa95789211e2b138d7a32c49c752354b54718e3092914957a4042f602eb3a5526690153c8099b333a5ca1ca4cc0472bf51568c14359626693920335474ee1bc199c68ead440e02cd4a84c8decb335521136723a78b8c44c957a07f9c99c49c74228694a91254933011fa80a45a2e1)
(br 169
(k 7 12 0xf116256d4f484fa48c62c9eb27a8c549be4689e2314930d7097c9fa14578b5458a3e49b848da6656d33c788749be4b32b12a1acb5588f95e9051c3778f8bd17a82ddc37a4688a0b5571a44749623148abd4eb24253c4ef938eee47c62ba47193d4252135a36f937c7444895ab648d27b7926c50de4392365946e30c52c4df337c8bd162b93460ae5)
(k 7 13 0x344f120a1ad7a62c0499b951d2ce1237f3594b49c2e6677bbbbe4316ee2c4bd2ce1ad625fdc63f93af90fb059c893c147eb8459eb690a9ea5be60205e71977485330df6735be499a4f05729dc52e7a8f8d516a50509a59ae03030f1bd8fdbb8f124af90e19297f47e12a09326b0feb72b))))
(br 71
(br 124
(k 7 11 0xbd2270b01d57b277192714a5099a7562a2649ce43a9252d5c65391b44c4286966a067562c744757a4154e918f544c87152938c2b5027438a321d3f4b525cdae61647489a8c951acafa22cd48c9aa224096a91a1d8ae51118999a44c4993391ce48ecb57a0fa48a54a306b7aa0713145938777aa5a81a1c689222151140b356b01)
(br 94
(k 7 13 0x26688844c4e165053908742f37274553371c044163e49d1d8a9391239ca932723b1540d35266e529709809010c1cd96b2746c68a231585bd44a5c249d478886b314e3919290eea31a2a7a1c99a7f131ae16f1)
(k 6 12 0xe9888e991c0c74aa481a54499524d50316a669ea819663a1eb030fd81ad52233453a4e89c0d5a1ac718a37ab4444ce99a8f521e470380b848e9a224480aa44d602d16098b0510e2050a42d26e5)))
(br 75
(br 143
(k 6 12 0x1114142a5d26f15c4ccbe24e6bc7b847491d4ae520994060735474cd708a5af6235f1c25e95b23b03a7d1c4052b2f4f50eeeb51e823a458bc4bda79330b11d425d25e8816689335485af5d717)
(br 63
(k 7 12 0x13f04c5ecac7717a0ae9b21d039f8f132d0346c77a7d4c68967345035c9966a98a6090322670bc4e53ad095ed1c2b52170890c4cd1889032f4eb8ea567285ae7f1d4844765280c6c6590a4c88553cadf35f0ee498c51d272ae4c1829aa81888b14b91d262c752b7c8ad10142e26f109b42be43bbad7b17)
(br 55
(k 7 11 0xbd40ca299a345037097b470cd7c97a5cc5c8b917669c2166268ea4f0b1ea4d52170a3a6a91b819331d3051018da66f9a988da26f935481af62e4a499a4c0eee95cd24f512a62b2e174f101899d63c5173ad0d3a48ecadaa485150bd56ca47a9d71d70893c4c5ecace30b303485f35f)
(k 7 9 0x11d1ab012825ebe52919b93845ab5c2394e38e99b532269597a19a5799c2c296e940e3a3e50b8992d42d9b171268989324ee31e333a99553a4669ea48e3c878591d3c4e31d266a26f91ca8e99666c2e2f4f))))
(br 143
(k 6 9 0x3c5050ea8e92b3a5030d12b70a4e758b566a54f527e484cd25685bf5c2122f53360ad10e9a98671fe4703)
(br 63
(k 7 12 0xa4c14588c5508eb8893f1d262c4475a86428b1728e87775a730d3d4334cb70b44888b9292e982b949e831c8e9e9fc0c3a572668475d2b9222cd4c9aa5a8c521ce141435b35963945c9d28146c7ec150af9)
(k 7 11 0x7ecac32d2ad5090ca53dab895a164e339eaf9067658d57883bc5dd22175707d3391baba4e177c833be6067ad3c36860d543e304734989541495be52742887386073f1537a9264a5963a471b5471b4445c3482b945c949829971711b748cd24596f91d232df303a789d1161cdaab916274ad4d13350321a8090d22dd67499b81b067e5f))))))
(br 83
(br 143
(br 117
(k 5 7 0xab9dab11da354ef0d18a5891e950fe42cb15a982d11da285aa092fd66932264fd40562b3)
(k 7 12 0x1972754cabba4c58912d4be39c8c48d477a8c174a4e8ec14489a258953414b16092149c91b84a6a2f092c59630477245d2ed084b45825c8c12e4e18196a24486c9c68a0303254528c170c8432d4a1b51f097684aa442fa42ad435013351d74884bb4b1109568d666982252cb304d558d5c93a1a66c4458ba5e23c4f5256abb849f89e33cec8da122c4952cd221fcd115d175697732d17959cdfb0b))
(br 63
(k 5 8 0x5cdcc5b2e7372167c88541426d72e9a7c0ceb57ca48f90f9a797e0640dc6259d667)
(k 7 13 0xeb2770b2064f4eda7c6c3b87729973216b994e6e0d33b0b9245d23448160c2c244ed7488ebb5830323a48921748873460223b03236cd7c9cacba797c768536a8d527e19a59cee3633927304cd256f1abd3e164353b7589916642d826710b474b1768cd7cc6c166ed3e6373f818f91a27c8ad33501454e514a91858426168e962ed19a4896f5abe6074f659bd11)))
(br 139
(k 6 11 0x90c243b8d533817b14a713033b54ef1f1aa5bdf2484e924e9e3e4e93b45f1263166e9b3392124e35444ac4d180a128e86b3454748bb4768edb7be59703)
(br 143
(k 7 10 0x35462a3c226722f602146bd354fda39dc7689717a51996f186847af5ea1d44a99dfa4acab99c6a847abad17ed1e0ae31ea32e4638c33bf4a0ba433c6dc20eaf506768bf5258288f0a962b5525272808b5a3a431b0b133901368f14848ea45a274b2ddb03)
(k 6 11 0x5ebd50d21a9cc04e54ac14ab624b2bafbe446cd63b51e5bcc194135c044048b478986b12a90b5505077b7858c0513a3a42ed6583bd1c2d511c3a3c6a9478e836a451d484774046776b2dc703))))))))))
(br 127
(br 88
(br 67
(br 101
(br 156
(br 89
(k 6 10 0x1d6a5075a94ea8b0d2c114a40ca5419e4d722a3ecea809fc938651da711dc8c9f6752b89194cfe7ba8c254591ac92465171ace63b9323e4ed1db1906ef74450d1fcca91)
(br 69
(k 6 8 0xc10aa7927424c7a7d09b17ad45a91a454e21a4594a85901b34a6cfa6720a5e9117c8f9434349f5474d9d4868552d52691)
(k 7 11 0x7d2c2831d44d830d1d061e49333844d1cea4522a154a528e41a755e5904f3f8eb1d64f5a833ad4a29646093d261d553518d6bd1c68a8e316a3fa6c33a4c9e1fa89a6e060ea48a326b106933dce38ba546b82f35c9da0d3a0c2575a8750e368a1a164d69d0569957859184fd4991346c808eabd1f6719da7bc3546154a3be435a2e8195d86abc5a8555ea4d2277)))
(br 128
(k 6 11 0x12d434445f224ce626494ad64e6f8af688c1465e27722a524bd3e65a8c8bd13abf4664e8b0f24b5234a47dc9cf95193b09b35524f94c9a2b31be2d294ad6364a59a3349dd14e33064e24f695162b17)
(br 107
(k 6 9 0x232f71137889da8e5af90f74daf51b14b368ed4dc5c92894bc63646492be5291e29996878d25198aa2eb31ee3f8b59b4911fd6703)
(br 72
(k 7 10 0x12559a06f13f47d92778a5a51e06449fb11037028e3aaa230d17a1dd0322e1a24e6b3dd6604f1717f31314ae9e20ac1b8b45eb3a3c648ba628d88304d96995322ab1b2a6a3a2f2d889450e614a61a9cb49da36f13dc85967039291922cb3c9531255172cdfaf9)
(k 7 11 0x4951521757058e5a7593ece59cbc2f49e28cee7882f345672713a4462a3ee527ec5c578b51eed13e4ee11c85a2a93a8d664644ec9c96a334b232fd2761e5f7158b9318190326f170af8195168a249391b40e227088b78d243ee22284b5a8c958a9e27eca47e98a1c2a359c648d9253ee5a24aa37882ccb5294648dc95fa3ec8b66be4eb47)))))
(br 81
(br 89
(k 7 13 0xb2cd2723eae4792646ba6e2e61a22c9ebec619c9323f2324b6262737b91a1e0c2e30754595c4353ced9d821d3c6b9ee364b4669cb253f51b446160a6cd7d9dc248c2184495118a9d572a10ea80885a6472bee5e45501464f16a8ed28e998d860a3327136299cb1592a22394651727515439516790f2911f48316672bd)
(br 119
(k 6 11 0x1233aca7a231b1362f4ea284bd445ca0b2a16b9fc2227b899394644c4a14dc4453a58331427f7d8b7470f64bea6e30e375a3693)
(br 59
(k 7 12 0x12d3b482bed190916290124462a0c5ab5cda2d4aa3ecd47b9da20c792d6328893741de246d0f49df660af4314a3c2e0e244c571a365749cad626768df495ae42c9cbb48594cd77dbe4419f625a83aa8a9808304c2f76b894dac6bcecd524efb878f916afb3b4304d79dbde730d086718718592529f1b48c50c4e8a1c67dcec89a4a94c2d2346ca649888a6cfb28f132725ac6d2324daee5)
(br 69
(k 6 9 0x21efb0f980885c1d137294c72b8c839470eafb29898b95c6b9222869f21d4e55c9825491529612673012d69dc3d233c488a7291b957a9b)
(k 7 10 0x2da228326cd719a16d6a6b85b35c9b1112da0cdaf90be6b9064d8eb20c9b0b6578715089e7e46c92a0c5a93b88a6c4db8c9328e4990b1fc939fbec9ee509ba988326cd727926a910b8387293c13d1df6395c61477d89c2d5f68393d061f44567691d9c4c90f3949b532463de26a787f4c5ca7dcfd36bd)))))
(br 89
(br 96
(k 6 10 0x53ced0fd22d324a9645e92e751e2758f78b87d235da0ee7d1cc952466d4cc0492a2240d3b42c78c6d173689b3fa1ed722e11c818e3889953291)
(k 7 14 0x2fc3ec8b52cb47d136335423e83f43c8340c45a8437a4a68b94e2fd1ae4462a2031517a833c94f10f419af2521e81cbd523e51b4e4514b4a93ad010d31172871a2c68b94831f5fa1e282afcc5444730359c877889e296af4858bf14e369c8534e6226548a645c8bd43c994062a0ff017892f4e4889d51918b0143cf243d52d5))
(br 77
(br 96
(k 7 12 0x114952a48b915aaa52bd23254a2e28f318193526e89ce4435c31908f2922e4150d4fd033f4c33117b111ec3ca99079fa2219d111c7534586d3bc0427e77cecd245d261f4e13bcdf24af743cee4e48aa36e13bd534057a8890d4546fcfe06d7)
(br 126
(k 7 11 0x4553b3bce30b57c92a4ba062d5a20fab5252c53ad1c3e47ca2c508aed1434955ace48da2e1a3134de762d471868a39f49ea8f31436070f17215511508f96283dc8cb54453998a1a4dd1111b9da233143652e5)
(br 106
(k 6 10 0x22ef10f24656a464444f3153ad0341d1c7887522688af5032a50d5a973392361e51b3c5398ba1b01)
(br 111
(k 6 9 0x25487aa480a22e51138b90f819f20d26d1fd0f0fe78cb55772ae47c91780a0e7d8a96b92d43d1724c83be4528d235d2998c45cab5)
(k 7 11 0x1b41dc4f7290f7cad43962250896ad4ee1fc6d1e494aa54507e5ca22e512d0cf155e911869524b5cab538c1c41e2a1a46d7291525411d7a6d1f4fe454f219d012026baf4c51c63dd0397a370f236e52624942296cfb39385523e4a122641e2a8ca0c819191e8cf0f1ded70c2e5272a292d8391798c0451dca77833be419cc2bd35d0398c456a99)))))
(br 95
(br 61
(k 5 8 0x99444a912e4c95226522ef24a38c549a65a88a2c30848984f13bd324a9253055277)
(k 7 10 0x1caef04bc6cd71724e4065a8b1061a2973590324d1625c45a54cefd2168d925818917795746e2e2f5171df1b40cd649c48af471c5d0d2770f40d16d50d63bc4e9528b3489da2cef1c7172d8359644e9d4913b845c5d2638c8b24606c110f85a365ac7722605c5c49e17030464c4ef1b2d87cc04d72ae773f50321638cf940e462a5c288a44d638c6aa0e88c0433c3c918918d4d5489ad1699))
(br 75
(k 7 13 0x2e419c36459f69320e24df62f4df4598244472a84f6471f64a91b3ece61d6808e27ea84954594c75937859012ae9b982331ee26445177d8991aa9118b111727e8f739305de3954125a45b7cd13ec729c60ce8e94a024c869224959caa717839ac7d8591b4c115281b7d073584f3bd033db5c688c51d6bd4c93f42cfb3ae0e1d7173b45e9d6fb6a8d145dfa83)
(k 7 13 0x1cadf1225707d159ec6f8e55c9019f91b8186f9162e6b1fa359033da0c8a9262a683093d6c86773da3646c3d9224c9a27710151e3640480dc56b50547a591ba9c5cd7070ce51c836a9263b85cc8c4552783d2cd64a523465d617249ce43596e3634525444d5115a3bf51b1a24890766ce4eb3dbbc938ef4c872a02776fa1a265d635b8c3b8771067292671838b50ef0f25a4a64ae54c8929ddbefb)))))))
(br 73
(br 107
(br 101
(k 6 11 0x3f97b2d4e4a90f917e16a58919dd9c7d9ee146f717a7ca3294cb494c3cf19da9677071a992d2f66d3070f9d87ca469717)
(k 7 12 0x25d2925a7899a72843d522f5229b9286d2f44daa4e597a643d97e2457a859f61dd9aad0bd1d8f11ecfb3b8f71ef2581a2ec107f4b87f1e2914769625e16ab8971dca5c5d533e45fb9667070ee3ee3a88a2a7c83b8183c932e51e233aa5032760a27754b0536df1f23b90d19af9394d61be7b9d93b07f729033f24aef2a4948c5928718e9ddf6a3))
(br 75
(br 125
(k 6 10 0x4cb148aae48d982314c128c7b0122e4c8448eedf369d63141d8beb951b94a499b28d124c97277a2e9117217b074c8f64bc7cccceb38a2e8303fae5a2335de0e7153057a345014a5caad)
(br 65
(k 6 9 0x2299c17a678f9df170ce979c6779ac9791f7ec2c394ef4c9da818779c5a27b153358ad1c5d64a6162e53307)
(br 113
(k 5 7 0x4749cd6d1f119395324fe530b07794a32869398fcec13266ce5d717)
(k 7 12 0x10d18250a2d1b3ac4ce1a50891629dc132e53e58a15aeb37c915e9a26b0cd1323db44a90ad3051248af4d62448da16bd2a5030b90bacd4cb948d8b972b45173bc7c11707ad89b85f979ac2451d35ccdd646539394abc467611f388ec22917265ca6b8dbbc689163e48393237809072f5033bc7b568fd06b8dc5c83a2dca2933317a7ca6522bf))))
(br 95
(br 131
(k 6 9 0x13c3f66e157a3c5e5a8fa5f4b0b523b25a992d4f4abca62f1b1e2434ef394bda994b8ba5239427bc51733)
(k 7 11 0xef1a33728e279dc86c3c85916f727626e2e5dc9da2cee06199d6c7ba2f4b1de819938b8ef3b1f8f71faf93bc7cbc4e53dd5ca58e352d039bcbc0dd1d9b91543dee55c832b4309e29122292a1b0f3b86121e3dd0faea2b3b21a8fa028aa234b8bb2c13ea62f4e51de1c5f272a07573b9731ac94c04809f272cc62f1b))
(br 87
(k 7 11 0x4cd1b4949b2968195b1329b719337791f2b64f266ef33d1c56cd62ceeb4edde0fad50ce358fa993f4df4d83f09e519be577dcdcaba3e26c17c6d326fc5c7186e238239ae022e4314d6bd4888a9aabd2d438becef418bd1ac5e91dca38c92ccc35c5ccf07)
(br 111
(br 59
(k 7 12 0x91123073ec54a2e0f945e62b516a81b148eb44ce45c1aad4c140d2253c2ea2eb518b077295a9b1254895a0af4b8ea1e42d192447cc3e763e6364c49124a17e729ea333b4dcfd0fd9b8f9808fb4b43e2ecb)
(k 7 12 0x688fb8385941c917cb2c83a6c3dc9c8f98d82b85f7f59e7717659f6ad88ba6c1a27cc6ea6cb22e0e6f1fa4c6764ecd12f49e137ae973aacec1ae72b3a0f4b8b850cdcc527672d9c3293b988d6509c7170f21fb1962c0d3667))
(k 6 9 0xcf4b15b032a62528ecde963c4f9858eb8fb2c1d88b0d672c6cee20498a1a489dc26267394ad3faf45e91b354fd3bad536ef))))))
(br 61
(br 89
(br 107
(k 7 14 0x124cb17288919609f432d4230546334791a5192e53a3e83b9f5365f91b4ec5c8ea5f9c2611722f9f523252329c9227cbb48995f4a646a9a8e4a6360ee9d244a39db7c4d8fa0ca770fb254e8b9518f20ad22398911cca343e0a4a8df4e5ca99)
(k 7 11 0x1444d44734c9c94a3e4a47d89d3e4263e44593b2923b7e6e1d4e119668a068f94468c05ee7f122445320b75725b372b8997bafc1a5822a5164649aa6489aa4fd4886acec459521a2a980942519643453a2759a609d4948a94594625ab94c936e51323dd37818b1d6ce39d90188a45be77))
(br 75
(br 129
(k 5 10 0x38448b04d7122454d53942b9949d5c9829927627719475c6414e5898f9465aedf0ced1)
(br 119
(k 6 10 0x2b42536f72ae49ca0c8db5c9ea327c931466762971588857c548da5e34b94a9306524ec728e51d9d6b9276cd9c9c4a594b4c872a2b4b3ae52719119d91547e6737)
(k 7 11 0xf9344bf2549b0d266ab4d711113e762846297e6d7c84cafd524a87120efb1525cb7c888b950a65ca05538afc728fd336223963e508eda3530e22aa3eda2ad888e521a14dcacd50a2c609068e922236bf334fb0cd889fac57c8cd445393049d8fb9ba44aabf4d78681acfb6f9eecd15a9cbf5a2236d122d0b20afb13794a3a8db7c4b48e9ca65ca77)))
(br 87
(br 59
(k 7 14 0x3bc5a855226b520edf3eced51a243882a9d4fa9b2a47e8c53954237c7d54a343a9f620b0d3bd1f418fa34a7417a6e80949236f14043edf2869526fa06405ca2d9d8690faf9434289bf033ecea40cb9828bf2a465c0dc2912262fc2d99a7d9fa7505228636a3ad49d7c8f10eacd7793747ca4d1e06404671d4fd688d12848ea3e3a8cab9142b53edca99)
(br 119
(k 6 9 0x2771123efd4cc3ca2b252223362a8ca3a1d6733718a35c9c549ca7ea723f5a22fca92d8d139448c451d173399b99c449424d8fa489294e8711226b0ce7d2853307)
(k 7 12 0x59c5f8fdb38ec99a8e4f23a09cea48c1c8e875a0c3ad32769be7d8eece38452a445743ea6a91368996a7d89b6f8fd5f882d4e0e1b49b4cb94758cb9b91f51ece0bf9b8eea628553274a988a93cea72a660ed12324e62632e3e47c1fef69b0b257cda54932cb4ee6f03)))
(br 95
(k 6 9 0x3dc1855272cb4408d13949f110cea39eecb0674d87d29438a6d6a0b7530c2773bd221a433c1c42cee27b2d52830d51aa691ee86a4e78b2d2a3bc3bae4d14c83eb0487a8e55dee17b2d528b)
(br 77
(k 7 10 0x12d28e839131fb3b2764fb39413dc3f46d3cd1e06671ca39434c1c676f9ee05e610d14c66e7bb7cef819fc6583fb2df246d3b222b5729117788105a9fc6f3c9b606d70a37b911405ca274b5819f27884ca443395a6bb05de3ec4e96ad12aa8ea1e8dbe43a9ee4ec570335c4895223a990d3295ab95be77)
(k 6 9 0x9b8b67c846dde592fb5c778371ae411ac2c9165f509fc38df225345729f63dcb5a969cbe49c99a1b49d4c82bcec6b6fb95ae3149389eb926e4e93294bc4a9094c6d27a4b35de77))))))
(br 43
(br 75
(br 157
(k 7 11 0x76fb23673197ab8569465f0985f8d80d97cc38ec737da8eb3202728ce51849568c10e71748a6c88a2e4bca3598bf2f5364bceb23ea37da0c3045f9b88899dde2b70117f9b8fd664cdf61ca5f0e5369fa56acdbe8b)
(br 169
(k 7 12 0x5e9ac9122c71a36b30ea223173860e1f2e520dfa712363488fa22b33bcea07e8dacc8b0698a94b118b9ca4b5191f6459373711f8d9f6b35eab447d7a9ba8c398bd47d0625e2b19a34879488e71b20c889425ec1cd655c5c9430745a642cd164bdf6df)
(br 181
(k 7 12 0x2229b0da548666b1de418d73f1a27289bcb466c46ae8b236898b9345423ec1fc6cd525eeb88acc49cbf35c0c8d9064d8d60fd162e43c8d10d9acb30ad1fa2cfb508ef26d5e4f47c91659d1c999ab3917ee5226c1a8e839f63947ee0e6e71d562281c5c419f6728e53ad3322c061328bd2cbf8ce9b3ac0989b1fa2cfb9b82fc4d333edbe8d8ef4dc01c4c9ba7ea3bec9889177c6d66bd)
(k 7 12 0xf2711cc72a6cb328c8bb7cada0e8b0d677868c7d3d599131b06f4dd361bc9d4dcd659899cdcb34594613759a2d1b6f8ef41c4d877966d175d6d0309ba0e779ad321cc1ce0e779ad378b8ef45d2c1e50315e6f99cd71b083779668bbec3783))))
(br 87
(br 77
(k 7 11 0x112d12f4a90991f45f0116a7e97a11ca3a24a3369e23e899197033c4ee750992d57a43dfa09e36cdd47688bd1b5de0d5526707144867285113ed321bcb53ed46e51aa3e835c0cda5482da369918a7da8cee91)
(k 7 12 0xbd32c2fd1b246df489121474ccec8ca0248a3e7dc6c8c891899ca8bb7cb60fe9921a8d1ad9677132ad86b3f63e45c6f9ddf65f82651287b4444c048791aa909d809dd967303b7193f23e893ecd60ea896591f44c66bed1b18a404b2cb2f4eea3))
(br 77
(br 107
(k 7 11 0x1f672ad4a908a62933418bd3f8bf152c52cd222a48ca36bd1de4edcb1140d6a991ca1c4e53fab45492278a2a0eee52a56aa3102266f177a2a968179dd2d5483bced1b59a0638511404b59de7dca43391b155eb0470877868773b57a788997c85b3e62e2a64d51e06cb)
(k 7 14 0x22c53226a32cd034bc44c36cb1163c57a6095a20d0313d6a3442d6622d5423ea64b9939888fdabc5d1b2624c66692a268191378a1a8daf47e88bab4b599cfd41e2a919e260a37293fbbc3988132d3a54897a644f0b58bb2cd53f503418fd7298213c5ebbd033948d338810d2d515216d7a81a64fd2cd22bf))
(br 81
(k 7 10 0x2268b0b9509476597a4ecfb166cb378911c61cb3b89a2c5ad9afb1ac7cb2ceedf167278659acbe07efb11b59b2cfe05391b2c24466fb47c4493f48c6c2d9f68d8fb16cb941902125149be5b48ceceed7)
(k 7 14 0xd71fa1249183883a74910dd2ca5bac59c8aa5e5b4ccec45cf28191d43ca9d1d5254d3b1dcf14eb2c276548fd7e51cad23654817aa5821eea9659fa8d1826b88db5c7316cfa9920cfb0cd1ca78cfe361c27cc6d7e17a8bc6c98cedbe7da44ee56d132263def6ada46569f656c80b942ac9d179d9dc2c8a93bb2d161eeeb0c16bc6cfb116d517a2b66e51df6df20622e268da463dd1b51d2350b2cfeb3)))))
(br 75
(br 89
(k 6 10 0x669fc8b10b0d9173b0d66a9be771ab8da7685c0ceb28c514a33acd63bcd73fa76bd053608eb9c90b23aeb978d17e94928ce50e6993f41753935ab6371f)
(k 7 13 0x56af4629f6771ae4fdf6732261be60964ad3b9f68b1525ea060ed3f3bd0322cbdc18b5c1c6f91f2f6675b0d76f912388cd2f55b1b3ac660fb0bcbc5c9a257a068bc6c2663e57c1ca31aa4655abda9872916691fa22532709dc60c0e166b1161c6c55786b35c911d4ee54e06202c1206ad3148ca26df35e763057a9b))
(br 87
(k 7 11 0x1cc4da066717e27638a0d964dc5cada5e137832b7232787d89b3af061b0cc39536df9f8a3a669b32c4dc8d633ee2e47438b94a30757ca6c4d9f683a9c1c6f8992032771a3e106a37d9018d87d27f0737d3628c9d1645f91b6a88dc8dbe51a44e53593b0b72340c4a922430f10ec491d465489ad9677)
(br 81
(k 5 8 0x8b01bbed7a54d9659b7c78bbc4593646eae8f88b1da6b3ec72c2c87a023dd27489ca45cedbe77)
(br 77
(k 7 11 0x2af1708b4545e67276899478b9faf72cd03236839293396b32dee11e067f2760b66b8da0e77262a3a3646c41c67333ec4c62f533de5a316a3d4e0651c4f5fa1229fa0317719dc670e38b88bc0626f79db7c9785ed6c3fb2e460d72d32c80854bbd1794af6360f27f51e067b8a90c1359dc265523be52bd99838c8c456b62f196918ee87bdd1946e76d7)
(k 7 12 0xed327ea066a95b0b276eb10b3ba0612a54de62ecb15b938bd15325339131ee99ab7250d6c140eae7e9172461ace2bd8390745c4cc0c9da2f4713b44e62f7435968b1725f8eb0e36fa2ccb8b8459a47d037358992d86913ae31ad16df3b87889d3fb04adb7c709154ab2c5484965a65aeb3)))))))))
(br 94
(br 73
(br 81
(br 125
(k 6 10 0x1070ae9fabc2bc9e0c671204ae3ca3cef0e2728e3a3a2a59c9798d834ee1e8d88b80a1c508fa0ec4f3a9de1f47aa84a9304be971824451b8093759e1e3e42ed15ca568eb47d2237c9721260d3e3a77)
(br 101
(k 6 9 0x2fc5f17e6f8be570df31bdc4799c3882bc04c64889e870c24f4eb4a43c46f0b9ba1e2b4792a4991f43e64a8c89a919d88f5dd072463677)
(k 7 12 0x1dd4b1334dd1e5f9162f88c41d1641cef25c53cee63e0f8b8d8eca5977129848b999a5caf8f84b9ef0b26625e134b46d7e4244bc6dde6f8e13e4228977582292f53a5c248a8a115cf98dccc8b37c4b9bf0b839ac508ef21dd616e764642d4ee8f0eebf19c11a1e16e3)))
(br 151
(br 107
(k 5 8 0x17e8512ea11f6ad26c8894a508bf85936912663bd3643d9642487ca5f62da16a921e7da7ec1)
(br 75
(k 7 11 0x10317f1b10a18c50c1d06eb2b6244eb354427121b65299ab42947350a663e394f10c5a9bacf942e0e4ccad9d699355de6b1224455e3e44ca942e906a1a386b1aa790da1adf2993063a23e94a65ca106a1112754155afb)
(br 67
(k 6 12 0x285112228aad4b910a8189e52ceb1f73f3bd0341d1c445d619c85304a90ef33ad5360d4791d5968dce4718e36590775a1650a367da4454d033ae6e4ddf613cc171c3c88a0e7897ee5)
(k 7 12 0x42e1ecb0d117536358878edf618dd6af17c659033bd22444cb0f2af1f22d622bf8788f122bf569be15a56dc6af296444ad4da3ccb2962968dabc7677afcdfa395c9b835c7c568d7372791b819151372ea3c3ae6e0db372d51e4f0da5a91b3fbbd36672164fcef3acfb4d8888753e6966b109688b54cd0988a52eb2a66884f78bed5e65c1c9b92520737478a12a68f21e3f98d96f7))))
(br 95
(k 7 11 0x154709b4929a216d0f5ca1479147449a240ad49982da3e764cc8b2b65b2d480a6e223dcaacb50f3c51f6ad5c9691747d2d4269615c578f1a99ad0b1ca8b99c1c4ee121f31748917424879e284a455a224911a2a50617c9ee8aa12995ab2c579331b4ea4c61e252a5728af1e272c7c4bc2d228091539470c24f12628fa455a4548f1f30147c309dce540d6b1b)
(br 123
(k 6 13 0x1be6b060c74f9354ce0d52d66f4b2ae16e4b3b18210e4a9f90a78ccd1e9b153438d7c647cb5ea99d71d35e6e0ff4b0ff398fa4a878a896a77859452451529f0f1f243a72479af2547e76cb)
(br 130
(k 6 10 0x22aaf11f57a64d13050111b41d2e4795ea913956a02609292be1265931404c154a348ba0e8d9299292938e723ed2960c744293154931848ad80982d5)
(br 158
(br 101
(k 6 8 0x2b4f52945087745cd69106736a1e3f96a8f0da3f8b4aa485a44d64a898be61ed725a848a2c2433c5418df2915093554d175aa1687)
(br 141
(k 6 10 0x10311d33bbc7791e8ec1c8ba3afb0fb238993b8ef2b45291275109a29da6fa06a1544d6971de22f073bc773582b90780d4c83b550e9b)
(k 7 12 0x35c3550e9b1d6af38c3bca9a1d36445d685a3e3f27635d5a1152e35c71be50b22cb53ee222bd252d477bad0b3edaa671de87899d2cd621f257d86d0e2a91531de66819ad368f2b6385173e4f1a5835c04f1444f9998adc44f140442a3f09758f94451523a99c25297d95b53e170715b35925475f635d5b1e26bc2c8b4ecb4a8a8abed2edf)))
(k 7 13 0x2b51a7cabc8fb548a8874a62e78a3ecb22a5aa1f0b0fe35d962ce7cc1c8eab4d537c8f1555e1f6af37d6a0ce8f3ec830478dcea339f30713255cd6355062226746df64d5091d739464f983a5c33b2c8aa3e18252b7d074bb5cf21fd0127259535809af191114792d8389ca85971525a466a71710d9d9451fcdf7cca46fa0f0b22e7d91783c6d0f4b)))))))
(br 67
(br 133
(br 81
(br 89
(k 6 11 0xe31d4eb30e93a9e832121b42690a7748a2a524f924ab90ae278fb1926e7da7ab39d7093ad1c9b8ba59d6a919ee7d8c14269f0f1221753278b942656a4292e729e259e123064e4f63701)
(k 7 11 0x1f3073ece310f22675478be3ece341d063c5976720e37dc641997530b6395be5a9da4c90125a7521e3e5ca4f7d87dc445abe51941cfc3ea1e4881fe0e530fe5f50a2c59dda25ae348870b8e1e72925086e3418fb10680aa4f11c67db943c5969b9c649df691628e520451e5ab9232911f66f9daf11f70949cea77))
(br 89
(k 7 14 0x968ea39a948497e788fb25e9ea962234496d264a850849d52e454793c542d5015d1cea3e4e16b92f0a57c9478ccb52249e02cb0a61fc8b14e8e25509465ae8091ec104652548bb4ae16af93b44b5ef09454f125e8346ce530841c251117288a458a444cb46e02184852126d2ce84c04aabac8da5ee522614a2e91c97969d65f93d524cb80a44d699)
(k 6 8 0xe62d922a11ae48a947711235c3aa4447997535283e89192a3c38e4a97a650754afc44cd6a986b9ae067d89e35c89c051697)))
(br 113
(br 156
(k 7 12 0x304d52d69920a2229997a4eeb22219cd548a0226f07264d57592f35abc34542cb1aa1ee92cdd2f2bb27a99110eecb099494ee5b9da8c509462665e1fca3265ca29487a22b90e4692029919d0a05b33a8432a8d8241830a8c9930451c04d50b6519428799d529b)
(k 7 14 0x384409c3194a449d46c124a8192596870a8e2a831c225e88a648f3562a265521528cd4cb1bed466f876bac185651ea6d830f1023acaf116a38a84dbdc4ca4ea360851b0553011464c54228f511170f548b32768c96c6b20650b2e8a23ca34bccb3545ca5f1125e51d176591628df683be65a911137c8a7c550f5192d808f928c2cd3235cbe22e5))
(br 123
(k 7 11 0x89a5ed70a11f25f9d8ed47a8cab8c14be463e4a34590921287a2a80cddd6b32761428b9b830c9444d47393a89ba27652472f464f9878adb04d507551cee024243889981c94b592594894cfe5ec16ba6ca5a76304a3292948c18ca2e78d1cea2ccb9c351744cf124e89a2f194889b424a11f3136b86aad48ca4ea32ce02cb)
(br 128
(br 106
(k 5 8 0x4dc9da2b172770943c98bec8b99632d5b9d8b5225f72727a8ca123147f988b52b6b344e731b)
(br 124
(k 5 8 0x9b17e52d3689c4435c1cfb23283b2ca794b7d94f8395d07f5ace531898992d57f1b)
(k 7 12 0x9b3ac78b2c548992a50994c6c579661fd473930475927838af0d6a98d9962454628484acd173fe24899374fc972cca36084ed092ba8d232d596424d12d53f838fb17e519675d2624e53d84d24386528aa622d6733f8dd94b58a112d4ca329b888988e1265ae9b11754afc5f93dadaccfb8d86b2842d51b9ca6a9b838a107744ad47f658c10a15a9164c95d4753)))
(br 118
(br 124
(k 6 11 0x56ca29094e4910c30f0c6fb97a64899137da8cdf22e84a72389a244de24351746522cb1297da32928a989a624645994731495231b)
(k 7 12 0x8cbc465a370934451889b2c9ac6cc6e13044c61237e32a4a4a608b32a4c19c9a4659e27592d15b8cd8d222531b0da0d8f141c5493c25252968d96665c668e20ccb1de4c9829b122759a260ace72385294dcbf3ac4258268accfb8781ad8435a369ec2447a365ab85af2f))
(br 138
(k 7 11 0x4a46b9ca50c24849731125e354a332d06f14648392e3ac615096a25c878d6995786baa46099c389326aa3219d82b54da243bd5e14cd5598d7658b31c283bac458eacb518572d72f17203657408b5509d475a230f222e52d6d73c5367f)
(k 7 12 0x2a672a64968fb4c522b905b46cfb878a124aa35444cc45caf92371914645d322e3251f2879ae72cc4c222451a66223e48f05d2a68e3fa8ccb508af27a8f25ea337cfb0d29932c92a5a9ec4457b5523090fb88884c6c84c1d1172909489171ad1b252eb44d4f1aa1661b51bec48b2e8ef1)))))))
(br 43
(br 81
(br 169
(k 7 14 0x125b994797afc3b8f759c2c65d0b479be59d017b8fecb11e8485c9c24b97e7585897a23092658a4cc9ea128f809be42c4bbacbf7bcdc7ca3223c4dcccfe11f2537d8a2fc2f9224da3e030712d3b509858f14250123280bb63665c7c8783ba6c9bbad5e4044b49ca2dc260c64592844b522f91c2791c22951676922a9478eb4451514acb5f91d2443fa5f114c5bee3)
(br 133
(k 7 14 0x25c2e68e8f1062125ab84b947d9c1acbe3f86b83919384b91f2384b97d96a2747cfc3b49149c52923092d5014797e359321e5093ec2f9d52eb31be05570a043dce13c4eab908cb8ced4086fc64ea912851e8b11e4950939572205be2fc80c348cbdd2277)
(br 157
(k 7 13 0xe124438922f90a709464c11365952e1e248c257e3c51e16dbe3e5093ba1a65b144fd2e2a448c650f4048fc2465ce6ca494973eccb2fdf2ed1ca8a891579be2cc670b665c9d1e1425c9d4e526459e7249e1a9120ceee317e434ee27f13435095cd3743d1e32e3ef7)
(br 181
(k 6 10 0x14b11e51d977b202938993b6268d8af7d8f7999dc9ba4e8080d9329b3ee262fced8d9c6b322a03652e6e8f9988f0f99b86c18df34789a2c2daf79b8768ef477dacf3f)
(k 7 12 0x10183ccd1b2defb59cab8abc06661fc77a59ee4cd1b52c8dcfc99a2cf72cc37830f714acb8993f51d072028f37df657c83cfc598e17da26838ed65d1e362e45f2121f684a451e579965fc042293247df64dc3584dbec51498f97eb3bb69663)))))
(br 95
(br 77
(k 6 9 0x579d48335ce511243c72d5e2e59c0423d228b932c51134cd3b9287565bdc4950623dae1532f87a02ed)
(k 7 13 0x15a9110a46c568b691234eeaf202659072168fb2cad52883a9430a12ad488ad08cb8d52cb224659121a503719aeb54ca0c384b60d6893c4e33b50a2130352cf13dd2238cb54c889212b91e29118d5a454426966b15344c6d5e38c9294776a0c51e4a3951276a026592f7196cf71c67b9451ef2555e12379da46d25999ad528f2161a442a255e5496610948b1459c0532769090e63ac050b1e2ed3dd5a97))
(br 123
(br 77
(k 6 11 0x23d332731332cbf93f899ae11686d2ca5c0d170b947c4c378319621b0f466b6122f92b6266b89ba2c4fc6aa4a8b478ce661c6b397a2f6b18252489ce43562b472530119697c3d1e32d2f495af3b)
(k 7 10 0x719a26912f6b90f348673eaa48493d68a7216a7154a946086b3ad221ae49542df22685ab51637d322645694c51d324955a8b32d1eb3153a5a068595b355164e437c666b42e264e499cbe3e7589786c6b22c8abad6697))
(br 137
(br 75
(k 6 10 0x20c9989b3fc547d86b4c8e53c5bec522c7c8912531ba3898c551956a5aed132969e260a2a1a263838f511eb38d8ff0125e2789923d66839be26672d5d170b)
(k 7 12 0x1ae80aa42fa8413c79479ae23d229c88f37ccb244feb320e41c8a974fe0cc39517571154589fc04ad549e24050f488ed265153f97406f062b6764f47a6c27676a6444a728d8ad809aa913b872a2a992a48f9da7da444cc051e1c49cc44ad344f107735c047c847cbdc64e6026a84162a4536af))
(br 151
(br 75
(k 7 11 0x14c859d683119769f660acc9b91b3edda62a6c4781b1cc4cace16314a4a0c68acdd601b50a0cb325288ab4a8c75f67922223e12284914c8fb6f87da671f15e9c9ca5691454e1252ed73737d1237c9930498a6e26566910a98f9f6ad769092cc8fa650727efb2b6166b)
(k 7 11 0x3042da94418e335aa47f093a4438d3279479ae6facc43dc623e893987d96c489e455e3e4566e6b47abc5984f19c9140d1e3b5156b8b322b3108a9fcea1fca9338ed38e1e4651128e7da06ed48a3cad8ce4ed039b848d1d667dabc629294254b4e53176b5cba9b))
(br 158
(br 53
(k 7 12 0x5f1c6429aea520256dbeb308b297371538aa3b3340d1e1db538d8036a948a64852b5ae75a6c988752a5e21e4569d542689720daa12a4e5449070eaa12cc99808df20f013ec569beed0ad44c7c8d8fb9f9670b48a5c3c8a9214794790138d3254cad4e51539501448ed475194447dc7c75a32e30f58f90159c6d22af)
(k 6 7 0xd514a8593247acc529320b6629dd22276672cd1eaf20e8d8e61d51f3bd06106c53b456a25f637cad23d6697))
(k 6 10 0x2a419d063b45377888dad1b7d9be122a12a51e142890d6c507535c2c8b83a5c7686b2463e244737d89147abcd7)))))))
(br 49
(br 75
(br 117
(k 6 10 0x5fd6d2f2031b2768dbecf723a9c83f8d67bc565e80cdc46e021de6e3c5294058b07044c1e9641d4641d7e225096a9da7b8f14442cda315394c79de689121fd5aa3c265f1f)
(br 125
(k 6 8 0x25b2f262556526b9f31b2361a4d58a8ad4bc56c463e7ca247c8a35090210ae57889bc25222e4a325a9122622c51222558251c6b8d8f94562301)
(br 69
(k 4 8 0x6b90741ccc229091eaad11ea9809da6f9acf7)
(br 53
(k 7 13 0x12f4e53f2fe354569e27b9151e24e94915378388eda48ad565f3312d898ad4443e62260a648fb451e315014cced51895264adbbc28b3784a665bda272c7c628eabf979112a68acccd10c3916a70983854c4d076fd2c54d666f8898f844bd4b31da68c7cf92f64fe268fc04dfa388aa02b33d47accc76b7daf1b)
(k 6 8 0x8914c44b5c8f09162acc41c86394f58f9da6f94d0ef1329b1f29e2363e89accdfa38a111997bb46fa264c9fdae3b)))))
(br 81
(k 7 12 0x254478a3a45f2771de478bf9799c3b8911827091d3e50748a3cbf3a81f2913ba3c354f93babcd7010995f91b4787899c5f9ac8f32e0e15e851f49921a48d098ea44eec50efa390115eeb32d1d3b8eb23675c541ec04cb839167f0ea44c87afd164351f7593943d13305191d69cc040eb3b47a4596f7)
(br 87
(k 7 10 0x59dbe7724e48a3c889aac50ea091404771f16b13a38f91d47c9fe0f1b1060fe793b97e23e6a99d2a8d901345152a4f118b0916771a660eeb106184ee6f8eb1fc794c8bf91349e366f9dc6f967356030738d2206a850163b4df28a451e6b)
(k 7 12 0x11d1154a9c64f4d11ccf17b8d6a10d142844bdd6a31428bdc6b48a94448d671a4e338e322444a1e809b4b509a62912a9a45eea90ad4288965844b2c7b9ad5222432d1e4c912a92d415a3793a0ea535d06089479326bab43386b47889202349f2e36591535e0ea945afc658768ed8097e7b9d699284ee16c97c9cf7478a1304911dc7589ea5596f723cfeb3))))
(br 81
(k 7 12 0x47c7106660c1ce11c2244c18e93f4e5aa266913edf25ad072ba356467725cd62bcff0109741d3623f0941dd66f8df1aa9741df665b14289523bc671de97978ef11ecb3ed130d6971fdf2ed2a62fc9d953879de8e306fb2327ca1b3b938978cc7ca035383b8c4588b4fe7675aa654c3bccd3b71a329188f26c7cdac4e5f33b3c6264763ef7)
(br 77
(k 7 13 0x16708ba3afd171124aa0a628bf48982d71aa898b50b56b95e4bc55122fd1711654922d725dda35caf25d8a1b0af203133b85695f0183a5e404c12b4914b8a92ae4915a9116cc16b9ac45e2a578b34b9822b4c16b9394a50915a89c04c5839967f2ce47a2e12ac1384e515f0183b8c7c884b5d5a09ad76093f44daa24454a724cdaa8b116358b64b9dc4e67703478d71a35b0ef1340d176594f40e5ef7)
(br 75
(k 7 11 0x3b4750c536bec29932eb0d71dea9c7c7f8d9d6731663ddae8b1aa7b8ad474df2cf0627f1320e4e5be4fc8993f97e6e675b1aaeb40c226afe6dea6f92f59c6c6645475cbc1d50a478b93455a2a4f760916a66b)
(k 7 12 0xf948845cf5537ba9444d058090f628a9c0deea920e207171dd9614a3b96c7bc0cad0b3c8eb62a636819ad1e08384f01358f9449daa911e6b9122666b80a62385c676ab516bf1da1fc40982d74a86b2d6e331501084bb4c2d74c8e30377198b2747acc37ceb3b91f8d86f9258fc9df61c682bee0e41c808e11a479569be6aa548b95a72a647d91b3f8d516cdf3ba44d6af))))))))
(br 82
(br 95
(br 104
(k 7 13 0x1314a5190a976c74318f70f11342d068e89d8787b24d2210e84a0c3ac74f7166819ee911ee26dda51c8585c3d1f2524e2ce160b3a395d3a8b91d28e9145d271b21223c47a16164cca3b95264b90f28ecd08d94a66e54ec44a385718d1e28e630aca3a52889ad3a2b678a131f4a52654c41c9e170724e3e4ed16b0b418938e8631ee572be1e40d273dc9345d22cb)
(br 84
(br 101
(k 5 8 0xf738c378f71f237c5c6741d1c20c7b7190d7b9f30f2a681a2f1d)
(k 7 14 0x8521e8718a7193a35aa685a0c71a3a4d5ee879ecc7875bdc7c9e3474191f314e33e5030e6f748891425313861e3dcf143c1adef036ba3ca383d8f8f93390a20daea315742e8e99a3a8187b4c50b879576b8630ed9696ca8bd444a15462322d4ef41d1c40d8b1d0eb318f685c3c1addad74ccbc43a1e3c5ca4a50b11f1f448ef43d1735d8b1b135395178f878b5ce54e92d1e284a458b07))
(br 124
(br 72
(k 6 9 0x40d1749497946478fd44430c944467692c9cf635884a0596e30c23a89dd4c2bc0d09408f721d670b)
(k 7 15 0x40d2925f2d49465a5a5ac5c4a9661ecb615ca996cf732d461eccb23c9341d115a8e318b4b46d0b7e9170ed57d14cb24a89a228b9119396c2ccaea32623d99688ad48ca268bbf507471264083c9c51184a5a38ca5bb56a296ed3dde31d0a3969ee8194b42dfad70c6aba2e16681a17514265e18c93658c58d8b340c9345dfa2643349d0eab540c2e230f1314985b28dc6e5))
(br 114
(k 6 10 0x1272ce9d9268bc7c99882cbd1b8f89347c849464bcbc49c6d1794a0eb911e7a93323741475178f84bd131f0de8ba7652f1)
(br 89
(k 6 11 0x3ace30e623c7b43887629ee44442bb48790e44522e33dd33090a314992932912d4fd719da3f5eee1043a458a264914e9eef1)
(k 7 12 0x1e4911417ec5c419222646ab862e32cf72660709112246167b9da16d1b8bbc4424ed709ae8886b0539d936d546c8f98a71c44438e141b2cad8b83dd223dd07090574cc44355114186f265226b95af181a04575c6629261c72d2757220c1e5061378896522c516b0933b889d692b8e1220c910afa3922c524d1d789daef))))))
(br 89
(br 67
(br 98
(k 4 5 0x812643d9e220d52af16344522cb)
(br 113
(k 6 9 0x172a33ac3d88f68ce45262210a4d252611d57223d390af889323d965a30f2123ada24c946e513988857c95a291)
(k 7 13 0x6126451e26759236b9a28521e68bd44bcf70313235c9ece5f251c89a5e9120da2cb03f456616b89987838a846b9ca853845aa44f1344fe16a479724d284fd2327c8f91738b208a334692853a86b51c27891424d1aaa8e75659ab0b0abb5d0a43c7c9d5395a8eb6886b0e18dad486a32689321852d46c8bce5f2cb4886b23c488e2b5549e2ed)))
(br 107
(k 6 10 0x1c2ed0f666a749b2a4245962e465946e13c53a5adee2e43db2e168897c9499a1ee223dc42c2d727f)
(br 123
(k 6 10 0x20c4195a17dbe571c27c9eca389bb2d1f758d12168309930964b889954a4475384ad3d8d13d50344c459367a99647dd73924a849965c5f2949e31d2b4ae8f)
(k 7 11 0x113a3a3c4b4ea1fd0b44d1e7b18a4e871b34c54144f53a2a5c67b478459bc7b2b637b140b6632767b47b8c65c2c6b23c9c59c6e1df1b3ecfe3bc76b7c458fee347cdf1725e8999a3ec46b8d1328e9b9fdbe1d41a29d3da64ad1324458a51a455e51ce51193ac3ac2cc5979741dacb408a39d572549ca2a522a3102489253ad3a4449d9532771b351e57))))
(br 87
(br 98
(k 6 10 0x13d84a4446ca33c47948942630cb41e2e778e308a87509133bca0c1cfb78a54788893c450863789d68e1863a87be4494e22547ca52718e8cb1c61e44de251c4aa0a43c24478f676c6522a9)
(k 7 11 0x5098c1ee2243b949b84e98cf68d9de7dbe4e112911ee32e841a750ed111b779a239454a0c3191ed1099728adc1d07294e91b0574495b49903272d18d9ac4a89345da254bee3e3447520c8f0931da7efb1a26b71b3420d17688912a4425523ada2898f9510ce50a44438a325a8748a542c91220d3a2068745c9548b45da25a8720c378f90de9140d0e951062baa41072731a6e3784f19a6340d0ed128dc6cb))
(br 92
(br 81
(k 7 13 0x6bbdc4dd1e7b89b4392638449ccdae8b04623c8720c672d85938cf70c19d51e43a2c7b98d0a38c33a3d261ef2d0d67da4cc5445aef91ea42d1f4498a20dc62525919d260e2932151f6baa43191d3151e17ce34b93a22d0e47c934cdaeef0ae4ed0e84a0e47422de32d1674384f4bca6164e86735d073c49742e3e4a5310ce4b90e839c41fe3ef121e8fb5d26e5)
(br 75
(k 7 13 0x68a0c6ba74c513a35aa41360a22e263c9522a43598c54916497b9091524d628318251888b272d142a0d3a41cd72b46b939689de459522549ccc0d6f9318ef6b8359eed15690747c71c4c27c2c49c6dca7f1c6689ee828d18f939869de41ce34a50572bac24d5a226f91c68b41a1a3e49342c349268ca228b6b88ba17290e384c7dcafd)
(k 6 9 0x4a4e30de33b7c3449e728e51d53a62a3c9786899c49ab449c0c21516754793b6fbdc7b8df3a86a96cb5418fe7e88ba0433a2c1e8f6a940e1e3f44e927293e5ca87)))
(br 98
(k 6 10 0x7dc247ca0623281b2d0628c3087198b2c818786ac0c0de07190c665a8d228f11e1270f4da1c41e3a23232a45267c86b464e337e064da5c878f743c936592d32c18d96f724e3241c49a8de2d7)
(br 90
(k 7 11 0x632724e5a245a1c8ba3a2450ef714d0aee38191238c475ef0384a2244c31a1ccd1022531d43cc2f7445f238c548ce44b3449a1c81ac64a61ef768a3c7c879458e345c4e9ca87688df23ce511e6b9c2ed38d520d44c91e3e63a25f196baa46f91ed11d5ee9b19638c61065659d51e4e8fe13b111be438832d9ea8144843912f93945935d3220dc21da20dc643d12499ca8f08f879ca41a1c46d0d76b5d52a3)
(k 3 3 0x1bf17122d1)))))))
(br 106
(br 89
(br 67
(k 7 11 0x495171f284a33474443c4b54c8690c2b554942ed2a260a1228420a2ab93f888c2ceb3ec28d2f608f5c63b5174248dbe45195241cc460c458b0f093a8d020e18ad1c88949455c6205151f2858598aa35c8b52168aae422dea951a58243c419693f5f30b16a5257260c54ed509d43c421596491966d28d0f4c8750bd4222b311371712a3d617272271b608751f31b1c32742426a656b01)
(br 61
(k 7 10 0x11312b0b1367f06e3c55e8188fab73d44c2611b579e49da8c78a068dc4c3c55ebfa395c8084ac04751970f2d51e2025acf55e25480a657f270995789db8c4c972af518789f2ed28a87c0626404e382a160ea184d24055e78a657e77)
(br 43
(k 6 10 0x1d451b04832e4ad28ebf2a42a42fe8e9d4189b17e9d474a125cea3c4e15683c57e9d2d4a180a043b88d57857a3c3aa5e5e45436c75391bf0120e262e4835188f0d6af0ea9b40c7d20d7e99)
(k 7 11 0x4712a8f20c43e367f1be37ccb89862a74e38296f1fd463597e7713d3a8d6719d6972365790344dbe65a3e08b4c8bf40c6e8f0b6a32be4e26cc12a42a9524d86b4ea04479da35887a8dc68fa160fa6b22d7e993b851e5ec14052e6f))))
(br 95
(br 124
(k 7 11 0xaf2b6212e33dd46b926c7e8f13e9363c55e54484bdc094753bc2d2249e0262a644984ca45013ba1e31823a6480a450f57a744c5c6858f72332d10b3863292a2275a38613b42666f0b13a42d2731878af49c4381ea4e7722d034cc2ca38f649bdd222470f1328895f2746e02b5)
(k 7 11 0x1c28e92748b0440ad4af11d7ba1eb913215d5a32d5e5ca364b8b94d8912e416532b521d17172161dab52bc5c8f748ab6122b622244a2881488f747d26ad78c0c1f5720fab98c88eae6621469d0fa57b15e2ef))
(br 87
(k 7 14 0x10940436b844c876a3d073da362643d9dd36f90f127444dda8f89571a64a181a1a80884a644dd131e2489d53250bb43a8878dc05f246487922e354b2c11f1f4982d62315778e1222ef1228493635be50371ae48ba1a40d72509de46c92c0d17465e2256020a141bc44dae50f7c8eb3c4911da58de27c9ec8d9698ca1283a1d52c5)
(br 92
(br 75
(k 6 10 0x9db8cfb41d1f08750c5c40c871a68e195269caa48e88bb8e722249db8cf7818549c69ece5de38d197c99c7b8eb3b939445de24ee33ddf281a2e20709216f954a4449a0647dde70a12ad)
(k 7 10 0x870f7a7912811277ba163de3e770f23391546509409196f8e13dc8cb8d0ea906b21e1649842bdcc5898489065868f0b7d86f152849fa93a1dc6f922a12681479c6182719ec8da4c8b3b814e731538d0eef09dc0cf606b489dc67778851173930509206fd43849c1c571526745ca48675488b9de7520e8e878a8a3b7c40a1d8a21c709fa84c5c9ca5a92a3b0312643c34488e189be5ee9b))
(br 90
(k 7 11 0x10b2168da1c3de064355226489a1df28f0933b8f91267722d1e778e144d5226f094350128ef945dee3e44cbb5151264c506a9444c10f7459f28dc050e9b13b608931f68780a324bc4090f1938552077284aa8f126205ee7d1ee9b26442cea3ed1341a3259d1387847c9d1b32d1980a1df2444c13e4509118aa1ddea3)
(k 7 12 0x47c438774bc244994640e123c49b24c691f28b8a38ca1d07472a254536546331d11338cfb43c3c40d1d3e51919d1ecb22e24c874d887164899394661e8ecd4255014b83ec3d012451e4d80bd12489dca922c9b43c348c8e388844a1c52e3e770878aa222263e679c8754e4992728748bbd46c1))))))
(br 118
(br 73
(k 7 16 0x52c7bc5c44922244f11468e9096b9f678cbc4b63286a1e84a2e859c681b7c7ca3a77c6d52c5132424f156afc3395a4e44dcbccb1430d28e1255d377087d8794daa451c34cb2fe020f243a6c87942989232f0f78ea2e80b2c436ba989df3914f8b9471b7cad48b9034d9175f9092fc6f9315fc5c20b2934b455a11277245463ec7d8dc7da3e2f90ea320a7b88ecdcce43d5a37e027da6d52c1)
(br 76
(br 89
(br 67
(k 7 10 0x32c87c94abab66bc8ca3c6c9c842c05828a8f119691928834e4c118a65a4460a031bcda3448946244f744cd76594718b138dbe444e02405232033535d9626b3d8d8833449192c2c185194fd6a689093e4d1878bf26ab51adae3d50911ac116f98be475a329cb45232f)
(br 43
(k 7 10 0x48b44c512e2a448ad51e6b8d11a29735cbc3d55251d824dd478a8d12b5e240cc53c523131366f89b6b92ea32d6ad9391371d16a4bc4a912b51e44ceb4b9aef70f5476ae3dc752b4c19291d1a31520d0335e5ebf)
(k 7 12 0x12234848badee8f08d475d6518d61f3134ed9620b4735cf928e367d9dc968bf4e5d65147aa3e2ea44a38da5c11c4195a3a93548a3dee6b91b28e6fa8c4d636879be81c4cb3a1e9cc1460a1ebf13d4dd478992d85847c3cad244d7918dfa9bdcee7b1165f9050f682abc8f28c1e8fa40e4abf3b8608d67d1cc694b8b512b1b4246b43dae6f)))
(br 95
(k 6 10 0x12f232b0a4b152ae55e3af128c1662e81819e5f317ca02b518a3e93545c1f8f70f0af1dab8f128ceb22e68c3c42c7496b5e4a2d4972a681c74688d120c7681c3c1ae6ad797aa420e12809e2ad)
(br 87
(k 6 10 0x142953bc50a02898878d9de22f1b7dbe415b09818f1424a3a2e8da268cad5f23c4474ee631ec3da744dc9d2165e24af1456265721c3d53d3b8f643a45a2cb)
(k 7 10 0x137392443387b0ee4795d36518779dc1f4913ba5c4745751b5c849358c90e7c93b3e6029b62aa43fab44b487849133ddf246cbb8af1727225f3784c0c464de43bbc6f8f62b87b4c5ee0df314050ef94d82baa4549de9b10644c91b2df277a1d46b5))))
(k 6 10 0xa2ab4788b357b2c35cad28d52bf2062eb09415254556611e4dd25a4ab55286b04488a8a75390ea24566a1658d743d7e27eb30815985754c6d6a24426c7a43ccea9122b345d8287)))
(br 73
(br 95
(k 6 8 0x204255a245e365cabc4ca4a2548ca44b943e1aa30ea8089b46e2e1330b45d0f1013bc6df2b5252424fd65a36ad)
(br 90
(k 6 8 0x12507783899344a940d368708338c9b688fb45d2a81abc8093626e8246c08a6d525060685939494a7c6c3bc2df28f)
(k 7 12 0x954a4a914b4cc45c55ae3dc2553665c5d5a23c2c90d43c3c7a91f82ab44252a7aa4a28e2ad754b048d90146d1e12f1b5690623f1b4b5257dabc3467226d06838e3569163f4870af68952869e696152e32eb1f2229ca0f1582847a1e9b7b87b2a4f96b8fb153074343d9077c952d738d46b9)))
(br 67
(br 89
(k 7 13 0x952849b1ec4692a2d5428b9d6751ae524a4a45422442331132e8ea30d72a96a3ca8446582953ac2ca48990a15261675c968e2844ca4672819511ea756090b2d442deac1217036bbdc609394a8cd152993f511232a33051748b8c5090b334a13ecd1266223ec2067ab51fc998d83ca12a12659701)
(br 90
(k 6 8 0x46e064aa6c4a87b688831a29b272a394a748395388888a6e2e41c969f689c6df301092b45172a4a3c0d36f71133ec50c1df30b)
(k 7 12 0x4951542c4d8e31c67b8ce9b25f138788aa6c7aa8daea9106237078087cc6df604f2f7186728e753e41d67228ee341a54455067d8758ba74255a2912648ba4e669430165abc809324890b45d1546c35cee892a63b8af4c88b6090a8bb8d52bf1a2419ae879fa2241fd367528c4dd365fc3c54a06d78a86ba5c19d039ca1e9b7b89c9fa9710f8b9135acce7c9529b28c87bedc6206d7085a3a1ea32fe16b9)))
(br 70
(br 89
(k 7 13 0x44cae7ba3c772fc939051c6c10ae92c242e4c12b92f15a38fd454898f675bde727507b718c14b8bf3f5ee4ea4468a2e2fe16212bf2724fe4a8b95deead05488f66b2e4e32e2a5692a5fa1244c3bb2c4c922bf20a254eacd1fe367bc0465911425153a8bf23ec140dee47c8ab2cad3f90522a8b1bc2bc5d3ad7)
(k 7 11 0x3b8a92255a9728c47b2c15dee2a4819a254ab52eb91528ba1a3e481aa48292b176588bb2d1f1ec7cbec8366abc518cd7c9a21ec22ee33dd07470f53086744c3cd71d625e368b89ec9d0f46d1565c055222d0147d1b3dd5abf))
(br 61
(k 7 9 0x2b47aafcaf0ee5ac044790f4055e3355a22454553015fb44659073dd6a5c89116b552c6f71965ac057e6bbe44555e454e342cc14b9367bc0c8284f4792729256b8d7e0f2cb2fc49e6ab58094117f0b2af016b8c116a1855a8f2469290b56afdeeb3)
(br 43
(k 7 13 0x35c2067f7b88ac5d033e52eb90776ba8c1257ba3cd74dad4cb0cb2230f368759d49cae44ea3e7db35a27c922569521a2cb80abc5684566ae33dd520ce891530168a163dca33d49b32d012bc54c6df2bf1824896a3c81f25d7e518830f28f2bc912b43bb5ca34e82be4f2f28c8495abf455c62bc54e7a7944c22a758dafe022477b11f5b2b697bac1ea92d1d1e23d7f0b35deeb3)
(br 49
(k 7 12 0x1a2971a23aabcbf1ee4895eb31164bc81ab4a94b8b94796a5184f0e6f72fcd7598478ee59a74345393a8ce87b8c5496701579142b52e2742a51565b8c54c055e5a8359059aaa4d15f9012fc4ea3c1dc9775bdd666911b2d6022bccb719094057e28c45afdeef9)
(k 6 11 0x40c971a2af22ab30b58b9a212a8957a024e85fc8c60bdc9d5488dc0566691c62bd6a2fc83ad6021d42fd1eb57bbe412d5a8f754afdf268a0625471afca48d6d725d670b))))))))))))
(br 73
(br 139
(br 94
(br 101
(k 7 10 0x21b2f15a5090e488ad2854a4a427c24af8a99492b8fbae0e971ee1cdf2132185224bbe54a21424562f9708f72450f4051b39612bf27a435ee1c638d379d8d14f448b8e62f95289ebdca2bb612df0650f9029b85f4cc8fadeeb9490926e5ae52f96f93315229e9c9e5f275ca49e879255f275cde1ed7)
(br 111
(k 6 11 0xb51ef0923a2d67694912122590c276a3731435f242c13cee12a510b56962434ad418771ac295e30b8f90383825c6dde9720e769f24de521e2bf1f286bbe36316ef2b676af1297c9094355ed7)
(br 131
(k 7 12 0x3c4f93bc5095a60c747d96356b841b8ad3f90e2b52290ae4508333590a21690bc452ae55a86bac2a4ce4a5093f85099c339dc589722c532489fdde9b1226ba12424ef5c8f95aa1a70858a2ab917242845d155ae178afc7ca121a2eb242fb0eb8eb84779d6b1328f9237090838a98a1c32b0ff3994d14b125ea382f9c4ad16bade24ac9b3c4e5244c547cd72524862afb2423c4e53893242a0a3cbad72af)
(br 96
(k 3 4 0xfb0677d83fcbdee9b)
(br 86
(k 7 13 0x1ee43e22bf25c879de579ee3ec7d9ae5cabc54e226bafc973ded63f0b11ae721fc9bb5d3635c6b222fb579c66742c778fb0f11cdd6ef4b895bbc858d6f15f8ed26c5ca6eeb0d65165276a7afb578a91727dabdaf2f12e1e28aa02af7d881bc478d557f1b)
(br 66
(k 7 10 0x109779c67ca94b535c8f8eb1366bdac7e3e4f1338f93c50947e5eaf0677796b6b9535f9c62e4579ae9b2aebf3de4a1e2bf0674dbbc730ae4e4914acd65fabc57b5e5e9927a8093d0bc7cd3d364b84dc240fe674dcbdde3bce543d0b4057f1b)
(k 7 11 0x9890933bbc81afc7597257ac49ca1233b5c7b8fb26c7bafc7e22409dde6ba6ccf250ce03335bacfb1524cc913fa6dde0e57d9226b5790f424848652e4e315be4ef2062e6168ebc57e0a94dc3ceb3ed0b6bcbca287d0fafb4d93d879151f7830fe21c398eceb4bcbc84cf5de3145aa1671be50126248bc57f1b)))))))
(br 112
(br 101
(k 7 9 0x1a2a7a027eab494a3e1faad1f27da6eb187b5caba662447ca2a5fa78fb26e58bf49c95a688ad40c863e2c44c6033b4cc4ddae9da9e71c2e1ea70f93c90d38d161cd222c49109583bf4858e99dc3d4e0e671be468c2d4a16484bb55abf)
(br 95
(k 7 12 0x26484a427bba4398f710ab9a4bf4af444958fd3a4813c5ee4ac8b2c5c63dce92227e8f774cac36d2d3315d5c588954d862e7a99a028b26c90be6961628fa52fd404348ae58d627cbc4469631595825bc4434b97e92b2b52178d26170721a51d0f7e892a65317c8998095a162f91dcb52b5d31b)
(br 87
(k 6 10 0xeb0ca5c9a2fb35c5c8952d4b97d9ae40ceb16292972fb1fdac3e656344a975d5c868cd2a5d215cad28a9c9459eb34b93b5f71b252748ad26e8da3e953993a514589fa7db4478883759f2a92d57307)
(br 83
(k 7 11 0x819a2fd116ad1528a83c64a74aa55a455324fd053dd1522b0b21d0a4ecad11a8b0d1339e485a2a949498fa72857eae45c88ea16ad3a443d0b569d22bab91f23e850ad5c8e6e92c60e4248fc1c8f90f9b9f6fd23ea7ba51133ad44a88b42c5b2f837c2c85bac3ab8eae0e387a3ea91c68b3ac1fa738fa1e951f68e895bf61681338fd10d75cfd030defb2af0b4cd2b1fa495d67dc7e0ec1)
(k 6 8 0x60bec8f9827199c8f9f63ed0b418eb3c4fd569454563a2742aab4851d583072061bd0f4a9020de2e47fa799dee9b)))))
(br 118
(br 101
(k 7 12 0x3ac9d8b595a1c4768a1f71d13e3623b2f2174f47e428a897b0485a5ea5ad4c5848b11f684c7dd6a71d62b6124ea5a8ab5c5283bc7522205ae609092126ba2c9556840c7486be4a55ab7c3e63a3dcb54854a294ad10e39ad612bf)
(br 96
(k 7 12 0x1ee90a728f8fb81a9c81902879ee958f719df61027f09dcbe067d85f7ba9c97afc4dc8181b7e629b0ee1ddbe23e670864ecdf1b25631a5287cbd4e55cdf14f2f26d7f09085b8d372d68dbec958fb33c7d4eeb)
(br 95
(k 6 13 0xd1153889e2207113c6ae23a78a56a543c52a1f0935caf97a642572f9ba1a589022d53a6bba48a9e2528e912a40cbe12ad132076632554a214995789db5ca52bd5a3e48e95f0143c3e5e290b5d62df)
(k 7 10 0xc481a4497909779c6a9087489e226c4dc6d524449157a142954e29e123bc429955ee90d61e4814d8831029b38d5235d3b21a9b57b7c1b65e19c8da64852b5de42511404779364de1286ba44be124c5d280ab54e3e45892a80a6417c6720e7646d36e9578ef20c38e3a4043b8daf9989d286a6dbeb5))))
(br 88
(br 124
(br 101
(k 7 11 0x1e45499c831be910735a859489520e70f0f26720c37cc6912a676a511617c7304d48aa4bf5386724aaa87da2a45bf1d08da4443536a785d3994b0f538439ac8d903316fb340dcbe494aaa05be21acd26e52aa46d2461ed7)
(br 76
(k 6 11 0xca488e33bcbab52fc4a8d6af0ef1fcbf2bd6a629e31d26e2457ed70910df253292f3f60aaa8a77298ab915e3e9de2e58a415ae729f6cd)
(k 7 10 0x2d5314748e8815cb953935c4ed4a4b81bc6e1b4d873578e53c5aedf11b17f2f7295220c4bcac9b7e81155ebf0a5728e54eae45fa66d72a60e26ed73949d86d9886d1e63a485296bafdbe711ae15c98ad499ae5d25148dcec7353c529363588962ae5fa13737052cdce34dad5be67)))
(br 133
(k 7 14 0x40cc6b7cfb196f7102e93c4e51a2748e9549e272a944b8e54a5013f50d46c4c95af125271b2d4e394408a971b2dbecd0a7728e51294bbf4e20e645a5c0dd16bf345322048b06f45a5c17d4e771d28a9e2bf56ae4418e58f9c61fa6126e3060f3f43d4eeb20641e2a538fb43d96d7)
(br 101
(k 5 10 0x276f743d33152a51d260c74fd23243d4e2b50f19deecd095c3d4eeb21ad7)
(br 96
(k 5 8 0x10d98a6c26e5e83a36fb2a643e3a40d156bba4fd11b43d4eeb)
(k 7 12 0x95c6c2352222c4edd3394851947dfab9206e31d64355e5153b0d74eba44edd31b38d7e033a6dc68f9aedf668bf2bc88a3aa28fb909af071ca888979c89774a32fd5c9c4232cd2a4e57193a19c65a29ae15e7d194611163ba74e55ca644e68a779be8d8a7265c66b87f061458e52627da3f2148a9c839de7b92f41df675a5c66b5d7246c8aa063a63640e76b94749db5d7ead)))))
(k 7 11 0x132952768da9c838f74d82eba446da285538df71ad49099a78867548839e27157b147783dcce2163aef28a4863a42dcb074b8753c48b1a2849e27ea154e1fa8b6bae49887934430cc5116f90f12b7eca4f737c2cb8d0b3884ea0f3d37c1e30795ca437e76e31224a9bf0b12a606531b4cafc9099a43d5225e1d4e67b9c6a725271a62df5a889252729c6791d21c6527325c2ca457ecb)))))
(br 133
(br 95
(br 107
(k 6 10 0x1945c922bd1251ef095e9da749827eab49d06d968ed90861495ee4ae2a17b29275be53c878fe06b1)
(br 67
(k 7 11 0x2e4e11079fa9411f3fb3888cfdbe8390737e8e8326e46cee4dd168186b38e5e1f35b2330726ea3c6c5eb7e7e91070c6c8f9b9bf011c2b5857528a72e4a525432df278af4cd9793f1e2b1b860f2b256334df7c8f5236a537d7a478f507e47ae53781874ae5170f)
(br 157
(k 7 12 0x8f0dedf02ba132b9793f1de3e19613c7c2b4763e65681cbece9707e9f8b995e1e8fa1a3a4f5172668d584be65ea72421ea9fc7cdf5e8a70aedf7c91695d1c489464bc019465f46d4e1172d1a27ca57093a45a4f9c7c6d0343cee3b4e129429ca5708a72d52b334a54cbe42b52e5561e1e4b52b4a31baf4af3729e1dece4191d2f4f52b4b109ea533596458bd2630933656f7)
(br 167
(k 7 10 0x384f911e3e4ed879bf672b2a590d74a562d59a81cdca384f6590d518de16c83978a51ab09335bea71725888dc05022123b1632f81858cbc3bb7df2a39163e4e10df25c257a9728e3855a23ee63d4df41813e12bd3e59645a0625ccd0a598b2e56f7)
(br 47
(k 6 12 0x38cf11ee789d2b11f23dda2a51216aa1e7ca063a9a2514d54952f5eae47c9072457a1225c9a2bd3b4c1bbbd482b340ee6e9597fa98f91fa83a8d1b9f92b0f12b667071338394687cdc9bcfeeee1)
(br 177
(k 7 10 0xa7115a9c1cb38d194f53bb8bbd4e0f1f20e0d6dfbbcfc6f9eeb996749413e43538384baf4d18fd1c7c9ea529a266cbc8fa7e718d543ca5c7d2f84887a56f725d07528771625ecbcf743c1a46fa2c1d724ad3f2ca2563f1bde30752d1f25dc237)
(k 6 11 0x1d2d508b2e56237c425225c8fdaa2c54b4d14e5894a84ca43c54a4be061aab9424a51966fc3df2991be38ca58e9075c94728a8acdd1f7a91f43cdf28d4b84af4cd)))))))
(br 107
(br 94
(k 6 10 0x60ca4569fc8f0ae2b4ff53152464b148666a3a12879dc92905a7a5e2130f1ea7f9baa686a3f2b07641ccba78f53b4cb3ae3e3ec7d1579ba5290a1b2b979314cca79ee97ca49089152c35be97)
(k 7 13 0xfd2a4ed19a2044461290a1aa776b142572f4b91f11f0f1fa459529770ae407f035382f8e647a9d2a368a747c8797c8f54b040acde1f299cbc7f2b52e3e46f2a49bc3d9615272ca5be25c998e6df43c728cb55e4229c72ca4736fa1e3ba98811575384a52a7f65d3c2a5ee1297bb2cc1909332f0fe378f7196f953c3e5626a7cb7d474ac2a6570f0fe334e56fa3e973b94f37c378c18fa9e06b1))
(br 111
(k 7 12 0x2d41b4b54354e65bb435552728a3a9e064d596b12427b8cb78af4d10e35494e83838dcaa741d6a244a93959623c33b2c20e7a3295a973dd075ea9453c8faa5da2b59609781bb58259d4f07715c879da5ecb0ed142fb3c53b4b8a13c4ef1f5ec240467305d7cd6c72c7c548809cc817cb2c4392e32d3afb1fa1f6d180890bedca1f53181b8d62cd)
(br 123
(br 101
(k 6 10 0x6a9f26f21294a3a7f0753ba3c5897a354f93bc3cb1a6f2f22a3b612529521fd7a7a8ad2524eac468a94a91522fb54398bebda78a51295e9fe1f2b)
(k 7 11 0x1ac21c4608735cfd2f4bc1c4ec8fa785f2b4118d643c1c8f9f963978b9d3e1ea7087878bd47a5e29c94a430f51e7e68bec3b85f0e65157ab1c1e7e122a91b483af65e1ab571163397c39aae354b59aab93347f3f0cf0f094c258240cf966853552d55ccbd4f2b))
(br 135
(k 7 11 0xb522cc523646e4297a2223c9bc449fc6d6a42471c850360bb44c8439728b9088529464d0ab9315f2244eb3d43e53182ae521242849310ba47ae5f2465ea8754b54cd1164bca35c8e940e3a22294b94fd0cb288894cbe59a09d474ddd628cc11f232b350343ac45a9822d4cb4a83b8856a8ce7ead4b132df22ae718ac678187ad3451aaed52572524247ba47cb2d52e1)
(br 131
(br 71
(k 5 7 0x455331722a5d64dd29405c272cfc474f553d7a4dc68cfc05d3dc2a3)
(br 75
(k 7 12 0xf514f43932e518a758e911721242f93ac8726572d511f7584c9dc1fc348ea2ca0882c851fa7a3a75b957260ac451d723a51f1f73f548cb869f2e106e20d0e1467d2fa3a8f87aa1df64587dc54f923a7cc869e51ca0cbdd6bd)
(k 6 9 0xe6b922a2e4ef4f06aae68b2f3ac3792b0f154c84d13ae3ee122c7a88e922c12d47ca4275ae5aa3f4f10c120d521bce6eb5891f1464f2423c521958fb56ae4548eb86a427db05c33f)))
(k 7 11 0x8ea06529e2c50ea46dea84b043aa76b51ea305d60e70384894749d61fa7ab052a2e4f148482c2552d50b57289115a51b94fb3c57240c94bc59a51ca6a773f75ac481860e4e424ac76ad4cd3c42fc0c40d2b2447ec1ab90d27f033445abf51e30476caca4bf596e1)))))))
(br 151
(br 118
(br 107
(k 6 10 0xf1314629f695090b16224246fafe1e7bbe44d909959f6a90f5948cb06f84a328acadee0c6af212216569b1ed0d87888c8487be50d7daf486a56425150d67da5d7aef)
(br 123
(k 7 11 0x29e7daa4eb0fb549a29b0d6245f64eccbbec8f4dc0c4d95a1370d3d4d1539d72b0877d852a1b3b2c7094654e4350f3ec8ec0c264d58ebbd3612cf521c21daa4665286a6e56b51f61d71f3ed2e212ad4e50f0ff2b434fb4daf42f6724ed094563a284c10c739252bd94aad2786895a5ec545a9a152a3b0d048ab57a5ac2656cb)
(br 119
(k 6 10 0xb54ac910915a8919090543448c0e76a5272488aea73115a952f5152277214891b55d37455035a97e68c742c69b81853b145194e9dce6365f87f0914c95a9712262a9e5709)
(br 135
(k 7 11 0x1371c623c3ec8e3eca8ced1b5e8ec2b677039babc7aa0695a125689b2bb2b43afc4ca122c490be4816290909e1eafb3193695be4479d3035a9372369b3ed2b136356567d962b55484261a810fb7a90d84aa582a7)
(k 7 12 0x31c2421d962a4f94351f538639bb7c8fb8c3589d96cb19ad4e4186095a418ce43d3c2046d53cdd36555390a72bcd74b17f60cace38f8a7cec40a971d2b53723a277113a54a568a71326aa9439ab6132b5fc0c81878c445ec0d5efb)))))
(br 106
(br 119
(br 92
(k 7 11 0x1ad2b0fe40bf419dfa8ea2215788946592f6728512e3e9f679262ae88698e728191b4aceb21e2ab50de339155a9057d8610ce812848753aa4829d2869f20857ea9c9ca5cb5889050de9721cb520a4fcea4387319c979da9e4291)
(k 6 9 0x3a4a928c8d86388a0678a942652eeb1151323fc7536222f146dea3c43e92f1175af453843c6d0352a8e8391b40d158eafcaaa5688839a4454a2a9b989032a450c45198e854a6dd6b5))
(br 129
(k 7 11 0x1328323a2b6125c9ad3b17a589097b982fb15a1ea87122b90c18ea3dee1f6c16fa6c258be8f8b920d073a4f9358f97191e3c4e94dabc24b638f91f38e3612c9bb8e7641d3626412cdae908771be44b8798ac2656bf)
(br 94
(k 7 11 0x71afc71856a570975c7c38dd615ef95fc3c2a71d4bbeca292b12b57ca5f22433312f2b7aa3a719097d9294552b48454c247d1628a8b9909e24c862d4c8384abdd7072a651858bacf514656c25962e44bc24f17d91d2667dcfd3619c759f684a5e56f7)
(br 124
(k 6 11 0x1844456adf1334d98a7d9964942bd8b092d6570712b8484b83892c256af71461b484a52b50731a50e8295d2a4fb40ae54e6f85298b3b5f8b92fc8f41d5f0f)
(k 7 10 0x60bdc0cd0f60c248f9f612153cac8ea6d0f7bae4bf162242b13c55e242f15f87bc744adee1cdf70928c7e939878a190bd4eb60a54868fb84884abc8488712ac17a9d2a7878c132c95a12e914e57bc48e92b84bec4ad2e34eb957996eb8390726c539538f894ab5964dd37210b99d8b543df6659370d136989257da3b3f24a6091f1f6b93052e484f51cc3d582872128290d90a1eb953cadeea9)))))
(br 124
(br 94
(br 123
(k 5 7 0x28c41d2b3f91d1d51e9b2a6294918e8a195a1ecb08523d3643d5324596d7)
(k 7 12 0x11171a64588a7d1c878d92124271a6f55474a7d1df6df131948e6818bf4ac8da22fb578bf32dbe99c3c4cdf613729848a32627dca5338dbbc578a5a3cf184a423ec8f26d7212e909e2b9589214750f3d53924232e5687c265224278abc8e937033bdc70718a13394c24415bf214448f7d89492f33266a5c84852460e1324790a65b1495871575f66fca61ed7))
(br 82
(br 148
(k 7 10 0xdf21a2d5befb10d6590d4756a0973b52c9b5cbdc4345cbee3a232a2bf52195aaa3f5336bbbc4255e212fb4acfd5c85d5f8b16583ab456b0715537d623ec74cad079091e4c9074dd2ba88bf56c53cad3759cd72bafb37e630f)
(br 130
(k 5 8 0x3dcdf66ac44e91b71afc87a128d8a990b1443d21729073dca735cc63dd21549a2b9)
(k 7 12 0x2fcef19627a5d8790f339de47a9c5892b3ed8ad70d75c96a11eb565bdc6b8b921f1b18aef538a77b92e29ce35f90320e23cb90ed4f331e22854ec5103838b56fb8c5390d23d6af7c19d4445f68d8df1f6cb212b99e895bbc389f70f2a3076288db7cef41dc62e442a0f2b16acb43dee870f74790e3dc3dc1cfb40d1b43d7218477b8d7e38d1b3ed5e29c1c4c6790e29d20e87aa58a99)))
(br 107
(k 6 8 0x53c349f92da58cb99c1cef37c27f079091d8696f32b3f4ce22fb0f62763b4d9296584cb349db14cb7d8cd3ee570f)
(k 7 12 0xdf40c4356af719c32d4e6f93f40d7f0f0f152e0e4960641d2b87a1a122df18b0f9dabc8694638d7e1e32b779f640c9293345838918792b276fb2fdcab920a3960632c4dabca2a528689fd6d2b4f6625ca9e1e4c495c350f7b88ccad1b77b3453e061726696a65a9cbf878bf43c3354efb223376f9212231b778cd1deb93a418e1a82b2dee4fcd11226315296ca472a43051365797277a660f1d))))
(br 94
(br 136
(br 107
(k 5 8 0x4a44da0e40909454975cbac4ac56c252eef37c3a894ac4b990889608975744bb16124250afb)
(br 119
(k 6 9 0x4ac9591b2b90383a6c3ea8eeb3ecdf0d619c850ceb54d87d46cfb51a1c1ea56a84e62f8a123e919d8991639ec24e54b4519424cc55d697)
(k 7 9 0x9b4ad371c664e6efb072c842784f4bbd5d64844295a977dc7c9d89971afc848bf47ce37aa06294a9c749ed1d0f7db7c9096a4f53311d57bec3c58b03848971e29cabc579e3291324093347973157a840c551f2a7291f6b915a3ecca2c5154f57211c13da27d9336771abdd707)))
(k 7 10 0x8f1c6819d6af15e5f8f58789b77a1ca097e6f85898284b7df64acb3beceb455de9726615f292e5d62c24a4e357c85f64a5eb070972b4d607356b2d2b8f8b98689d8be977d90913356a6ccb43d1ef710f57839ca582263294653945499588f7484eb43d72d7))
(br 119
(k 6 9 0x994ec548d7408d786a4ac50df9493a5193286b347d9ae4acd12728ebecbe2aea73dc671f64c8ad3da5e761129723aa326c8f9f6ad66ae49d90e6f866cedeee3)
(k 7 12 0x43cdf21e3a4e55f9f68719a5f8fb6fa5c8690f7e91b47c4ccac4ae62e3476062431d26290c7df6a726623b217d872ae5fa525d7070fb60a421f64db04cb38d5229e065c871a3ecd19a3c946b96886690ecb23a7d94ec186bdc32cc19089d21a94b04e94a9213a50f37dcad7))))))
(br 163
(br 112
(br 131
(br 124
(k 6 10 0x14e8714e29e9e6f1f6658d74d9fc9991d7dc3c424b52e5364f5f68f084af5aa3a4d75c93a7194b479015e44aba636af12b27f25a594110f534ae36bf)
(br 129
(k 4 6 0x4d49fa2cfb26c23c5aabe6b1b15f2b)
(br 149
(k 6 9 0x2c40b9c593e7e52d215de3ea70fef71ae47d154a88752d15909a2bf0fd5f8b3a12eb3c57a47567689671eb25549d2af)
(k 7 13 0x10f14ec11ae21d6b2923e7ac749f8a787a3e6b85cbed1b4789d57cd44e51b8ea523dcf14e50f11f1b4554b9a89747c8f266bf2121ad6a78abea63ac3ae3a7ad048ca2b3329675c947abee7ebd0964951f7ea127b91d7d9052a6af8d9114751b2c68da971f75b44ad87f1ea54a6e66748f113a6acfe962fc3ea5ce98d95f0d6f709e5ca9cb386f425254ccb95eabccb758f714927a9d3332cbf35d1721))))
(k 7 12 0x109172ab89b3ed1f032129285ec6cd6445050977ea0b1b7199320c6696b1b818950b580a2255e12eb12b57c0d4e6bc7c7ca3ebf0de05c9ab4f3f99d365196755c3e8d71aa748aeaf2b5f8a6ced3747bdc2f5f617b3b3ed3654d3b26e9b0c69fc6d5e3ace30774d9c67d99c4eeb69b8f97d90571a8c15e5b9da3c759ea3d6427cb2d4e13c45bdc4596b7bc845aa9e32c8b46e76f93f57f0f))
(br 106
(br 119
(k 7 12 0x1051d67dac422b29759154e63aa720a4a511589e27c8f914f0554abc81a2a4b50f3c48cc0d155794622ab13c5d6bd1ee0913dcee1e83a2abf266839038e81b5d2eb1f6b127a8fa073b88ad42a49993f54c85398292b25696a1429e3f39889214aceb839532228714e2c433a9eb73b13182bac8ea22fb8791d446061d3332b70f1468ea62a7bed0314eb5a0e57cae2ab9)
(br 129
(k 6 7 0x1f680a3c3dd823ed62df0fe1f34f47e0e2c4474d6bd4edbe970f926dbe18af98392142480c763eaf)
(br 124
(k 6 10 0x92c242bc9fb7d7f1b3ec548bf2d61246e9e14e6f1fc8f296bf5c85ea37452e4b5091a9c24848bdb296b2b57c1c22c62d6c45cdcad9bebf9d8b93d636172877d9970f)
(br 94
(k 6 9 0xbf0bf719d6486131f2a6fb276579d70f23a4a45c9526fc85ea2fd211e2af84894c7c71a56b387d8888fcad6784abdd7070489f642173071730f426524dc65c3c3fa970704f47bee3a2e43e9be56f7)
(k 7 11 0x78c1c2be3f093ec98bdc8395e87a120fac1538c1415be32c65cccb1909439e2a79d70715d718f541dd67bc3d172103ae43098f8972673f37dee1ea57c8490a7f1d1f69fa3a26dea4855e284afa7e8375ca60e15f05125829ea658c557bacf726afb3a61ea9)))))
(br 124
(br 94
(k 7 11 0x444af1297db7c82a22ef132519966b9bef72fc2be226f852b7d970f10e7aa3a4cdae315212c48ea122d64329329e20d6af7185495f3309b92a3b4b28cfb4796b1429b16222e6e9fa434b40c35d5e5f8614dcac51bed730726e1bc1c5368f10371862d2d0547abe0e3154f38cf125d7e19cbf12952a1d0901797ee3aa8e347abdbf1b)
(br 82
(k 7 12 0xab95c3390565892ae4cb35e66f712d888479bf1199a56fb14e2c5be57a570320a40d6a4dd7f1b23a53c71abcef23c47aa49d62871c2457ca47bc756a18c90a5c4253290d2c94a131b5f96353cbf08b3fb5c8f26c9f9f68d89b2fe56875cc1c2fd0629c94a2eb623ce525536162df23df61be4798d9615c8f314af2fc6fb2e370f)
(k 7 13 0x3290743d4ecb23683a1ebf1bf0540c5a9523f9f6819de13233995be19c65bdcbf3bc5fb7e629b2524a59646cfb32cae21f317b93b7789b13a3526e7d1ac1f54f1b0ae43bedbecd0ce7ba3614e6728d1b3ee1e818e50995fa064b9374512e81d3e0eb914f16ae36f9117793b2749fc6cb9879250515ab8c4ca7448a563d9ca4dae60eaf1961bf3388a56102df818f129a94b2c4ca749fa4a99ae60ed7)))
(br 130
(br 88
(br 92
(k 6 10 0x14f1f1caaf14e7ea4281c3c122eb5e9fa47d2172c1c5f97a2b5a26b9f681bdc8789b1170f3ec5ac632b3dc7e29d110af22e56878318fbf4ce21c53bad1f5193924299bae0eef)
(k 7 14 0x6e9729cdf0ee3f851596f798a6c4d8a953a3665bac778cb19dbe4bb347d91f40ea6d706a569d259c3343ccd19acba98e94e499b7ccb49507152fb242839d272bac87a3ecd9487db7d0f47caf2fe36651d637cef6697e1fcbf6591547d03495ae57a749c8ef32d4a484bf8e8e52067da02df27651bbc81bdd9a4ed1b09977cad5e29d0746c5eabd2b3ddd6e3))
(k 7 12 0x49490b8c514851860e88a36b94247590e6b92938ca93455e3bcf715a879cb071d6d75cd4c77a76568990ef47aa53641d4a579ae2430720eef3ecd75c9ec4d891848e357841abc8f54875abc4b95e852a5728d10926290aa65225cbf21eef2a6d7408fb3dcef41d0f4051e37dc6494e33bc71a5692c1d731d))
(k 7 13 0x10140c9082b8f4d671c7c97043ad5362853f47d2e424949948f272f1272e357c1c8f84bc7ca138dea8183b23acb28d097db7c9d9c61534c972f58788b23e99bd60ebf1534ac57578672d475a1e8497b8196aaf9e884cad7e5088fc24fb51875c1c48c0c75bc562ef0205d7532e60e819f64a4b9779153bcfb5897ed7)))))
(br 123
(br 106
(k 7 13 0x14e6f91f1f152fb10d7dc3c2c537030be8fcac9fa0695a3e7783ed4633a9e1e204a93e4ef40d1eb51f615afb4ad2e4d87da6d1ebd25628e3e0fe7e21c7da8e1e55d0343c3f778a326d1eb90a98f85a87f8f12a4255286d7d4e21eb54790ecb133568918f92147e0221b4f21232d7b1f1be47c0e3a63c5723a7cb2e1e3e4bd4344594a3f13652b2d1f45656bf)
(br 124
(k 6 8 0x37d0924aa7c74136659be9e1ecdf35ddf3329e132bfab857334f1090ca4df4f65cac1588f16afd4d946294434deb12d5962deb995d7f0f)
(br 112
(k 6 10 0x486666f23b3f16b1726f53cad3708b518c111d54ae54f0f0b9548c14bc7c58a4a74a2a51afc9f89b1f6575e9a20b560c76068f)
(br 130
(k 7 9 0x2fd090a990a1a879098fb0432e72346424a4d19288ec25be23c9b24a8735d82bd0918686fb04b99089fcc4758695cc8460c36664c460c34ef878fd131568bf608fc929827e99c36931a7b2e562f2df49454b05292e45cbf63eb1)
(k 6 10 0xc12fc7d9e31d1d23d4d72f64a4ac75c7e725ac549c9d22c52b14abf2d59607ea723cbf60c345e9961531f40d8247c56bbe3a0aebf47cef95c2426c6bafdd21f68f23ebf4dd574ad830f)))))
(br 135
(br 107
(k 7 11 0x3a494972e54ad03172ef196609be32c8f0f240d625f95c8788af4429393358a5797e6f8612a4abb7d394357a18c28caf111cae925694b2ca9a6e4e652df58be48a8455830d7ea025e929202cb2fdf28185cc7488ca5017db847c952152c52f5be37d5a4a49ca3c81456223e5d2ed)
(br 83
(br 106
(k 7 12 0x3ec56a0a74b2c7cafcada4255e6ea31823b509548eb3ee1a9e9d210c889d397779be4152b3b4f54053d90d7c76874ab7093f49bbee1a1c2a316abf7c86711ee97791f1f27a877519de639095c11737b99397d888a8c464ae4fcb675d5eb6314a93b50195a3687)
(br 124
(k 6 10 0x4dc62bf4853a4bf8b644462a64abae6e92b99c2fc7610e8bad9292e5f6a31da445f68f157ad8cd7d936df1c220a86ac4de3152929a2c532708a4ae47902cb30e0766f1da9ba79964866e3b5df1b)
(k 7 12 0x4ad3139440bbd1b47c2b4e9729deb906a51c346fa42435462448ec85d22373d484a1242a321a2b642e95a8df4457e19d1b2d4a337d6226a94a4243aa447a370d4ad0360bb43b69a1832923c90ae6723ec80d3557658a2c25d2889fa2ae57818abb049bba4759fa7db2e1ae1)))
(k 7 14 0x659dc7c91616e062327cd6d4f3bafc3e43e13226612571da2bad53b456875fcac458ed2f53633bbc8d9463bc67116bf1da47e9c7e5ac7d856e52cb7cb7c11ef91d847bedde81a56af16a84a02818f54349b40cc17688f40c9b0e69eb2ccd2744cab6df28d1b7cafcae5cc5a9fa23d5eef0f9c98b11f91e8dafd0f37)))
(br 119
(br 118
(k 6 9 0x1f66a9bf214b41fa6e37ca78fc244b62227b578e8d519c98a6edf1ee430313653854c850914e4bb163a212b55690e2c6731b)
(k 7 11 0x4ac9ec0c71c6d39206b120659e1275a6640c88c85334fcfd1199e939242fd1724a54e338fe575714e7da3edf58c14bd8fd446ae74909444df7d8a526757223378dbe441490c0d2e1d240e428dc45299b8fd092c44cf2b18a71c0d33ab921257971111f98f94d5c4753986c6d4ed5))
(br 143
(k 6 11 0x1874dc38d1b2b8e346d2eaf07d9bc8298f6a997874b838ef6579bb7c404ae3841a36727c25012ce33cadd61c32127e709aa84a56a97d9caa71963d57ad7)
(br 111
(k 7 11 0x3b603212422c5f28095c0bee631ef93b69e2fee31aa2a5da749ca3b5f34f539019be1c3b9ae2448ac74d527a80be66efb15f55e9e2227692e6e27b056b94e3a49ebe4d510e5fbb480993446bf374d9151ae90d3c6bcddf646d1914e43d3c90a3266d5c4b9f257d2256cddc703)
(k 6 8 0x17b25617c58c06361aa9115f012b6222124265656d5ddb031d22bd113f492a3df221a6f14e8f709151035ec448191e8a9fb4f0575191e76cfdf6d7))))))))))
(br 133
(br 67
(br 95
(br 82
(br 89
(k 5 9 0x19cd706b3f874c0d52132e11272662247be5224d13238c8f489e21e4febd0a9265da6a9e285)
(br 94
(k 7 13 0x11737ced1324acc265a37090e1425da85033cddda7a8491e444915f2b5145909320fa71b7d0719c44c6c8f7c9ea75aa47a9c61968d9316fb8d0d10335a3df29122e264df4187520c849326b488850ce992ba3e85d41b7e56f1)
(br 84
(k 5 7 0xdf4ad0f19c43c6776a14f5097bb53212c7696c85748749c65b35dbe1ae3703)
(k 7 14 0xcb1c28520e9137c4192b2d9da658e1429e2452064450311e912682740c3d5326a91e4d0ea22ee148a06853592713aa3c5c2f8a69119c484ae33cad9646c6a9be14c48a648537c273f25e429e225af96f8df65cac84a424884cbe4a2bc4df968593a50b172deb584ca4433cad0f97893d552b659314adbe47a362c5af032da043c5be4c9aa3d85d3548f22e58cb430bd48ba063f656cb4892e95))))
(br 88
(br 101
(k 5 7 0xa71e4c1117808e34dd4f95c4c4a83bbc62614ef13a5179386ac0480ba60691)
(br 129
(k 5 7 0x14f19c6ac6c74cbc12e563f52f8784b3a46b6f9aab9095dadd2d7)
(br 136
(k 5 9 0x10105322c815abe4908df3c5227eae44c89d3c5f2275a2869671321a435162d57a59bac2d532d7)
(k 7 13 0x24f1b15246e4e78ba445de2d51be7588b748eb37dda3552948489b7d0d788f11da789ec3a64e78c6c78893bc4f9489aedf3bcec4c8c1789aa7e86f709be6b897274df355da5c8eb2a4899be769fa950b97c9163552a992d8f11278da6470bf4276266bb7cef2d17337d2a1e307548814d5aa929da194a2b8c5c922f104778bb532bd))))
(br 94
(k 7 11 0xf92626bbb49127e7c9037a9db01212385aa3c4914b81d6b5424d7010d743e6e47bb4e31478dbc532b31c67688f122e3151425da4d4ed78cbd321325b1314c98a91109428c526e8b9ad3244c0475b5e36404f9202f13d60e35c449725abe448889a8e911758a9abc5bea9)
(br 112
(k 7 10 0x16e023bbe49512224f1b354418c26bbb4e34c8592652ab321a265a220cb54098210b494a8851821fea70714d0f458669a29119a9530596a711e2648f76a0223c4ca4a8286d3b5d2772120ee6b38e027892b35dda85a490111ed120e92be49ba0e60cfdeaa9)
(k 7 13 0xeb4bcdf06d608e323e1e4bacc849ea25687c25be1eb0f1f345979513464a7489d6baa4cb040c25013a68a5b459c3d011d2d74c66eb51167c91e24ef98993110981c044b50193a06f94c9722043e4b611148be572849dc42a543a522cb0c18497274a0e429e28b09193bd54e3144090f7aa542d67616b0120c76c3c6784893b8ced7aa6566d5)))))
(br 89
(br 135
(k 7 12 0x2e4a726281ba45c8a753d0afd10a39c448f28d1b16a1ce36548c526e8482b8da9c97b5d32ed08da8622445326089b8c1cde5ea321262a64b7a52c17baf42e532749820ad1b1723ba8cc1539312644c946b93a4c17bac44ae12948813ac1a5f27dae501304a59d87c9fab91f3098882d4a97cae5424449fb0441aa5ead5)
(br 107
(k 7 10 0x588bd29d84748caa5102f52060f2e16584d7686d18303588b5292a52c4bd1fac1058d24a639b2cff4f1ee65a422d52d3f5111eef570839a64849294c984508cb7c9ea759d57a484425115aa2b372228ca131b132a97685ebdce93b486a428db2c7bbad632f)
(k 7 11 0x2840a6cb214be214fe910f1a78cd7ca4f2b20c70c0429aae588bd0fee1609030fee1748588f5036bd608a12c5fa5f053708435e94a7f0ce163532fb2e9e33450856a52ca2d5d24c93751606e1182f52124892938582bd1223b6125754acb978e9494cb05e74cfcad89e3844f2123fa6b6b0ca51b44a59bcbc348617a8a901b70984c5488308535ea8c4890aa53aa3e8ef7)))
(br 83
(br 88
(br 101
(k 6 9 0x11720e7b9e32b26e8db5d270e641cea0de7720527488cd8091540cf96bd3c988fd0e6f93459a3364e46daedf)
(k 7 12 0x45922b909eb52a44544f458939dd223f92188a1ed50c5334733b9a221e5b0912d8d6b936837b35524aa643ad024588b8891b38d2f43e06c10e52f8c227f0717266c3cee1dc5c8f966c3e22a318a3e439b95724059a1a44892a731724d4533b92c2e516810eeed35ca59d9231255cbe47eb445a93f80b94d7356220dc2b0fd3953254a026b96c4ca7e6b22e06df))
(br 106
(br 92
(k 7 10 0x1bf3f22e3b911117213ad1c9793f3e64e1f2df3de420e6851de2e911ee22cb5c1c5b9f8f7102739787bc34a93ec849fa20642f912f485f3116fcac55ce64ed1630247c9c2d5424ad3188b7c20662889459ea32857c9052b69ba569a9f73b1477c9f6a110a36bd5530f)
(k 7 12 0x87a0487a85010d2405098ba1a196e9426429105d9092120dd605193c850948aa41a52222c49cde225be913b8da45d0d4051913f939094294a4794265be5021dc9fa0c8f3163693b41c3cdf54ad48b88f5490f4fc911c284cad0a116915090f4362243c1073f87aa5eac1))
(br 112
(k 7 11 0x48497a0c1fa594450b2b1fa81a42d728a22e857ea2a0ac8f81a423a442c95530f1524bd032e81fcfc4c52b29c3c7e92b2f0de97c1d0a51c549197c93768c3d464550f21e4f40cd747ad442a2e4fe8e2047bcc5674365621454cbd0323dae4c4a4c5c29cad1111e41c0e1ec1)
(k 6 10 0xa291f090ee911093d6064255243cf568b04889174356a04945b7c9923c4e90f205fa45c61285ca78a14574e52787d197174083aa1516b515940b15f2a5))))
(br 81
(br 111
(k 7 11 0x418eed520e2a5da405aab50ea395c63ec888eaf91ddaab908971827ae5f62d4a3ae4c53962220417e0e71b94d15093b223013ed130a2ad62671b94ee3343bbe596b112123d724c490c4c8a9e2b90fb53d7284a7f47418a946451d526abc4458eef9425223554553ce38783c5c64a5217da46b907755d2378c4c3ec25cabd)
(k 6 10 0x32c44cee658bd0f15e9d51f472de23c85142b9405c222ca1589964fc65a5c13cea1e24f0d80b7d8ce8f5ec1c159aa5e92926b25484d14bdf70f))
(br 75
(br 111
(k 7 10 0x3b4c502ccac71b954ab90d77c86b935ca2048b348e38192a3f48bb34b94441c4fd90b94f940d42b118a7c945768ed4c5110ed3de56a565895a9435916b920d317d88b8393f45c8b917551571426b22ccb78a9f2b899532951b2a43f9f64588b7bae5aebd)
(k 7 10 0x14f4bc3f8a12f46b17207e1f58a0e5f2b1179794acb08b528a1549c233472ae497a1b1122e2e74f62838b948b66a856226420c6ac84bf4f1721076727848b84a58b9d72f099ab83f41cfd7b071962e67fb7839ac460af4418cb909d67e93e5e81916d7))
(k 5 7 0xd713c4c9eea51135e9097b8c128501142ed6b9f2b5))))))
(br 55
(br 88
(br 83
(br 101
(k 6 11 0x1e495a2e3c92b39811c0c1fd2af18f946252a29cce387b8426424ca4e3468e320a7314cad44b340a6776694a708fd2335d4a8139ce061f278d55529129e2342da56521cc8bbb6362361ad7)
(br 129
(k 6 8 0x60acc918e39796e9e2312f1584cb8cb647d1b35c9c5acb574932d710f339574bc80c6d821b42db055a1fb4546c60b8cb335d3273)
(k 7 11 0xd1146b927e5f9ee494e9354a393a4443eae2fe367b90f518e91d6c11229525cb32a4599295492a9934cec575da0b554c9dd2244e98d8e9202c121a334d307758eb35476922c19091b2e45aba4eb7293b1ca59a7eeb384394ad4bae486b35fa4650d39460a3a5cc5c66a3b291aa22582e10eb5492a72a65e31f)))
(br 75
(k 6 9 0x2528bae444972812a44cacc132e5202ad668e32765317c6b5c905599a4719af030f63de3a45d1f2f644b7cf76687b29e8b07edf20e6fc5c6b5c91f1727b6b96677)
(k 7 12 0x87932f91524ea06e93aced09393e3e44c8f9a2992048f972913b88d1dd96334fea3034a64f63f92a41c52aa44a952434969fa952a5226915224b272a6fe7716b14b2f489af031ee3388ea44e18bb2d0609e7b1be2747bae4ef3b24a6aa2e2b5be75cb4a786793c0c75c1d16bf)))
(br 106
(br 95
(k 7 12 0x2cc125325395a690c17a92b106b32d6127d25a598cb2d45ac5d2b23e38d0193acd3212a7f0968b28d5ae104b64ef909d93c0d3206e45c5c95081789017492b49e13035681eb2744cee990ee96c850d5188ba04515ea65be54e910f728d02434e9458910754c91f2d7c96f7aae448441c5d223c823e074d1e232df2e119641c5d0247cf52072745d66a5)
(br 83
(k 7 12 0x1734f0a3314b59fbdc408829ef4f8b840ae4c18391751e5e4648bc750125f0d1724258a35cac4661e95aceae8510f54a124acb31ee59a0582f50eb3f4909d235c5d022444265621502c14a9312048790f4cb0470a423a46b28d02b92d5523f4525830949c425eab9484f11fa78b8487899518e1a3bad671f0a52d50210f4bd6656c25322b4849c3173e5220c510a4440bd478b8552cb)
(k 6 9 0xf90b5a38a95197256a1e8f18a3dc7cbed72df07329e4b22e8293291548fb153075687ba45070fb54ab57297)))
(br 82
(br 112
(k 6 10 0x8329c71b44838fd4854e2752e78952b9048a554e6bb2c5a89d8186bb2c9923d4eb31324796a2051f2d8b5236f93c4a97a847b4486a8c35912a94294745d96bf)
(br 124
(k 7 12 0x2d4899476f9477ba8c4a5ae35c852433b3d57297079818789ca853d5723f50723d6a092811a240e5eb565a9c428854bd72658e92748793a85109879fa993c48f53acc2a62e83927495954150d45c4ca0e4f45b8bd55221073b22ecb2cc93bd68e49c819be65a0cb395881a0c54a3daebf)
(k 6 9 0x73488496296aa712ea93c454842b44e953acc5196623c51c844ed0a81ba55220ca323ce349e1227451cbccb689174ec8b87f53cbde2bf)))
(br 112
(br 70
(k 7 11 0xa91eead097c1d5acb12a8195278868a1449cee9d3c42164a27e8574a0ea925d72a728c7e8e940d823a447d52cb23d4eb30c210ab953885518fd11660c9c48a155a4fcf513b869274fd1eed0d613d4633a9c892527abdc33b2d52bf)
(k 7 13 0x7d5495a9728a789611ee82c5c51cea24f2ba29037191e9505b95a7e8791e819aea9608fd1faf922ad15ca9c549724bd1b5a94528b171e2fd35d4eb30fe5a8489e2a722e2e32c92a36b528eb929df228da229c3594e7aa0ef146c459228f18552204e33c515182808eb2735d66bf))
(k 6 10 0x15a971be8f15a204cb488a97a9d61a3271ef0920aeb04d84a6243da2f560a9c54a5e4bc80b05ea27460a8d2b12f41a3a479d292aa4fabf1d24e9965a89ac6d09599f2d7)))))
(br 43
(br 94
(br 95
(br 81
(k 7 10 0x4cced27e99a6e768993b448acc6f9eb3f25ddc37e8eb38e3454f19ba1213347385da4dd5b7bcec1d4ee25d6648448be68e838f73b4df3e67f13166405a220e1220d6a3b925425721ee62c2522237093c4ed1db1140532eb)
(br 75
(k 6 9 0x474e141c97917659176f8911e2df32c65bd497770ea789ea44490b2dda7b9bf3b2f612e2e47a7e0772f59997131018d89951cb39784f2660eeb)
(k 7 14 0x4242947b8491aad1ee5a8b5244f73da64789ea40483a4471b7d5215284bb4a3be4848f96fa0e9152871a95092e46fa452b41c87a5e659eb3b27e3e4f18ba0f132d6b387f83bac3b56a54b5d328309e9f9663c4df48a120dc5b14c7709e87d1cdf21e56bde7609eb5425032e4f9202205377b9134bdda29aa5ae8f)))
(br 75
(k 7 12 0x304911f6899ab3f1728488fa3cbc3588b0a3c7cfc78a431f30413ece72cbd01939454acabcfd213944bde317898b9106a923ead28dd7072122773f7d8a93ece50b990a5ef128e3e0b998a3b9f23e425973b0b92fbde568391f22e95bdc95bb476a0e3dd1620c6b9f8a51525f41cb995bc626df)
(k 7 10 0x18a1a4d6d72d4a11a235d521ad6aa50ed90a263c87b2465e40ca53f91615a7f32c44e8e17d5a8f7bacc97913838b94bc5697c84a4a97a450f1f638516117274096a27f1349cf152c1d1e51c13ce23aa3c424f92a51655c86c9cf73ba449392744d0754de249d137b93f7dae5bea3)))
(br 82
(br 95
(br 89
(k 5 7 0x19c6b9093e5227f1aa8b9ae7ba0ca38913c49a7b13b9b8f1a39d68f)
(br 84
(k 6 10 0x5128c84ac26892b78a64264a29e2df41c5c979d26fa3620d2b43ca335d3219d0f35e524b5031aedf276a2b2c6f996978bbe4a993b35d1e4bcd73dd1741ccb4192ee1)
(k 7 12 0x21475a3c92a224450a8b947659558385f6fa0ca3a1e8482dc3df213ddaa30b57aa124b4f1768f11e276b861a4ac669d49fa5689a6547226e11462d8973dd073b242d77c86b0d26f87925c9d65a0e2e0ce65a0c2762e4b92c6b35e0681)))
(k 7 13 0x1beb50f93d4215f307479071da4a5f265a3dbea30f7268f96588f1528e9cb071fa4ad077cb7d729735c3588522f2f20ee15a95a05f37cf27495a73121279d2831962b50a4e92220ea123d6a6b4086b204204e63591eb57286b20e90cfc5a8abad4b97493d47c3ccd2063a572df2b516a715a51d0347891067709aa47c7d4e2642f0839797c1edc27f22daeb3))
(br 106
(br 95
(k 6 11 0x2742e5463d54ef9172244b9384a344df2819dc2e48bced063e4cb1229da0d3f3d54e184a75693a2e45a8775c87748be5468115a5193a1b4919f43d496e12d532b3)
(k 7 13 0x1c6f95c82dae42b626773d4fb7ba8c4891d6095a20ea903f2455251a057297060aa4d62a5d20ee910857c9211acf55492e1ace943d16b932d1a2d495ae451a2a76907789be84aa470851c3c93b7d7262be4708ee3861e4ec776f826b8495c363e509972120e1ae3e0d6b949e5e65890ae4ad74c5d02a70ba23475973210b940a8e3e554f545e5eb3))
(br 112
(br 70
(k 7 10 0x107182cb0850a683ba43c9a28f09e2d9af2f5ca9ca323a5095a7a92f0d61d51f1f538cb1fb2f6bacc5c8cd3e5465688f0fead244a3335153d5661da8311e328ed929a47ba36479dc518f638d068520287b2c9fa368abd552bf)
(k 7 10 0x2e48b9969711d20c8f2068b8f56ba05821cc39cbca35ca9c3f5175391b2b2fd4bdae2041dcf593a26f747acc568b9096b57c8b909e3b99aa36887b9d66b2568bb8c43c9675a9c84a2a609d292bb55212d1b091269af111064b9a4f713b8f9aef511b9f9fa23dee789dd66bf))
(k 6 12 0xc132c40a120eee94f52f5489dcf493cbd8256a9c8b28c51a5e1968f7b8672a5aeb322e3046d599093ac8525ef53c5526583ad66c12126888f809e2a92b4b53487b0e954a0c8f3e5aebf)))))
(br 95
(br 94
(br 163
(k 7 13 0x2a44cad4f123a4761242513549627d09993883a04d57b90124f09345ea25c11e4ee324ed50b393a3df218a569dc8395a88a2c8f0d6a90c2b378a445a9ee5261290a362a5370971b7c9c60d7531d4b378a26a50fe244a97c92710635a5c7778ae433921444f146d2e54d46222a33c4b9224ee2e493c445488f0745bac1bf5340827a5e363d4f94251e2c444a2d72d7)
(br 151
(k 5 8 0x913ac4b9ea7ca136343c1b52ed70ce35df2428feb3)
(br 187
(k 6 9 0x48bd4b59359bbc47abdcb92ce338a9478ed2952ecb21a44d2e7b9ae84b7c03cd7879313d4f14250193851c5476c252d11676a12f19bc4409ece0eea6122b12b4589a29989d1707)
(k 7 10 0xf526ef735c9bc05071c6525ee15ab131516598f53dc6fdad07a9a04839017a9193ad1335dee3d448a2cb33ade3352a624ea992bb4889be58448c44eb9b8f13ae0e3ac3bc4dee1331141d1b23cb96b90f23e9718a12e363acf59285f25e23372366fb5c868d76fbdc75ac6adc1c4f8f))))
(br 82
(k 6 11 0x12f530d26593cf509e658e13b61a41cdf09e8286b93e77471af2f7c90a8111e32d2e2c4f709e67418f787a3aa909e28e4f4191e33b447c9ea1d44d3d4a3bc4853392d484b5215ae4b5eeb3)
(br 88
(k 7 10 0x23ae10f2d7234950fa1347c9dd32910fa264ce2f9ae254ee3c84a99c928f94c9dd22831c6569aa0ea70a4433bac3457299968f1354b926e9385344dee3f9d878a46228b1da2e5165488b4a9f23f41fb843a95290a1a913ba5e97)
(k 7 10 0x1dc8ea1eb318231552689a45ab5cb7a4e35c7e41da2205f23447a8eea906b54a5c45ab40fceeb335d1ae1102258898fcb92223b9025cc848789d9de8ef95182c9728b5687512733c244d5327c9e2f509513b8566d5))))
(br 75
(br 111
(k 7 11 0xfc5489dbe54ab93041ca4d3883b0fc71c0c8b5c853572e53e5424a91f2e4669726b9ca3f3bac453df6314ed1f672a84a384883244a9394f152a0e0ec3f12d78c7c29a9efb5c88ea2c1f9de261f2b94a47b9da729f22e52990a8472a95aebd)
(k 7 10 0x2b5771af071f60fe0e2e4b10ad84af5af4f2125289d5c95a6082ea84ed294a95e8a132cc11f2b923656a221e34783945245eebdb7a3c484b1384ee06eb93ae8e40cb118ae511b589215088da86125c982bd6bc7c5c9ee242bd2e5ae3e452af426562284993ad7a4f0d7589ca11ee535ceb5e8e123eb10fe94a1a1b572bd1dc1ece49e072f))
(br 71
(k 6 8 0x12f29e3f12d39a9e1f68e89bb41b55a494fe4caf47681bacc4c8e95ab54398b32a522bd25e4668e27a95ee0d60bd03508f952af5aecb)
(k 7 13 0x2f451e0e0beb10e51d5622a57b8f1525c82c9f493a26913957a668fceedf292162529ce1e196b10cebd51c474cea5a78bd2c48da42ed11b5e81fa75630f122244b12848b2057a4bc4ddeebd12f9abb4f9236b14c94a671199785ca848d95a9120a7ca764a32dda4597cac8e97690921ef7122f55e8a1245c27c9fdaeb3)))))))
(br 139
(br 67
(br 106
(br 128
(k 7 10 0xb5ac42fa62b54dbdc6090d5a92edf1ee1be4e20eb570a1e17342d5c7ba366f1fe12a71f245927819965e878c4c49e26e310737b856238c93c0d661fb2b236e321f3b52d4ebf14e2d8539bced51e3659887a9e5637c5154b5ac1d133b4d626a59c0c28e6b819dd96af)
(br 163
(br 101
(k 4 7 0x4bafc5bcdea71fa9c9f20e9589ae068a966af)
(br 95
(k 6 9 0x41c1c2f183857b7df34b38c5ec58bc52d4560e2c43ca94af245bf2b21e3e5be71cec7c8e14260e14a5b719671b)
(k 7 14 0x1be6b0b96fa0c7f0b7bdcde0aef73f8bd0c17b9fa3f56a672de1f8b92f5152760b3accf7f29e5ac1dde0679dae48cc244ecc5076fa6c1fdf63ed0918aeb20d454ae0e71a9e5ac88c1d27778fd46e1ea70de8796b034c85158287f7d96a6743ddeb30a7628c520e4b18aeb41862942eb37c7ca4e95bbce10775ac1cd6a78a73b475b1566af)))
(br 135
(k 6 10 0x1d6af0fe71afd0317f3b3eca98531fa7bcbc4beae88cf515958aba56f726e95a9eed2325ce6290cf6764f53b18b117d91122284a42ed2627da23292227ecf636a7)
(br 149
(k 7 12 0xa93bc2f5621d73962abc93982989f23ae221c27cd154f4c488a96eb4265215e88bbce11de65bae2aa72123e57e4b5de829f6e3276588ef5e982276abcbc1c294d5e9e55dbf8b4d8fd0fc531312d50a2d54262cbd4e29c5ac2596f7)
(br 156
(k 7 12 0xeb222ef172fb32c779be37cb37e9f2819f73d1662234b46dde2d5f71511b306cb2cd5e6fbb4608c12e49177b8c5c90d8d894a7a75244ed758ef2e5c61d71b293274eccb7da9c608b97d85b4bca59d94b3ac2a572fb4b8a92e428572671d4494cebd4d875116b12f596f7)
(k 6 11 0x75a76f70b675b8d4f41c7bbec3ad4e578ee224e91d290c44ed3e67a3e4c1424529729712d7cafdc644497bc4f9485091f6385fa949f29d8fd4854f3d296849d681bb4102bf37df2779f675b8d0755))))))
(br 88
(br 101
(k 7 12 0xcd1169114e205364893af710509f1b0e6fd4854e7b84f40c27b5c489394a536f7a79bc16c919ca563349b14e488a739ce5ee29daf2f075718cedf206538d6a3880c84c14b50371afc7587c92522254749d67db844a54af90e94de067dbb6721fb079594b514b7a465728a94a1aa78086b1c2a2be4179373599446e065720c3845e3b495164d62da768eaf)
(br 111
(k 7 10 0xee5b0f920b07406962f6566b182668f95c907158c5236af2e4d6970d7514997c96b54c2b8d92744d164ace39d837abd0310148a572717b313b496a06d735afcaa903a29053172b46e625ac889f3536ba2644c40a374728ef71524c5ca80b8e769b)
(br 96
(k 6 12 0x29cbf0e35f9de414e153a2c95a0a709033854e5b2f440840bb6223bd053dced59bac5ea76889531da2f808ef43ceb3dc98c0c7741c7592ebd41878af5371c277b8cce22aef10f5ebad033c5ae9b)
(br 76
(br 118
(k 5 10 0x12f22a0fc792451532cdc2d95e9d17e88b8c4bd255fbc426d522bcd75e9015a9c31b)
(br 136
(k 6 9 0xc5394229ca6289c5fad424572669cb050bf3bd6a5c88dbae2a26d29729554a4e578af4489ca8797ee3)
(br 145
(k 6 8 0x7787cc94a63dd7b7f14e5f9c75706735d362f55e4b57f0720a7c8f9539c238c80af5035f8ef41d5f1b)
(k 7 12 0x11540426c6b5c8bd8dc1481a3657b8457a0605346e76772bc959367d95e336374d7c9492bce31731b0b913a719a6762e636336062e55f6b829294045cc5423a7280bc473122e33dd7a6f1426ba5a5f89157a1e3c5ee718fd8089d1d27d9fab93dc81a369db8d01828eb3ed1b019d3e0ef1404e33dd7b35))))
(k 7 11 0x314cd385032a64362213c7f2048896aef5eaae9b0f96b9c2bf0f9434d628a6b39abc969477785ca85ee1f26b20cb9578690b94ba8482c4503222bf039cacd6295f675abce2fd18a0d770ad5361cab94b88daa48b1fd7e2e4a52d55e3b47e94e7b922b9236bf17e9d9f676abca64444ad2eb91c24a56a9b0a695a7675abccee9)))))
(br 94
(br 113
(k 6 10 0x13d262df48be4e10b6265f2f143c979033c53240cf113d48be4836fa02a91326092f3adee5fa36b325e879963c4670cf2f07f758cf0746dde9b)
(br 123
(k 6 9 0x21aeb25c808ce9b2567d8670feb94d8a99df2f25f0f59a029925617e26df0a5c35139c8869cc3ae5eb326e561be02cb)
(br 118
(k 6 10 0x16d0f296215af1b32c579ae89b7c578576b83a9829b3acfe32c57b7c9b9de899f6958ccd72f1a24894b28b252772f3c5571f64e5df1b4c8af46d2b12b52afc4cb5dbe12edf35d96f9)
(k 7 12 0x2a49911b172b34a4a184a1aef05788bec8495226e0e17f478d99690be45487183825cd70720cb3a3bc42cde2549423ad32212a10e51ad5e5aa64a92362db04e1448730d6af3c475acc4246bb048393236ae5de505e281a6cff1513243dca4f426e1e992fe363942bde31316a5fb5ce1838b56598301))))
(br 112
(br 101
(k 6 9 0x3f476c0ceb10353acc7e9093b5c680afc9592b0cb3d1fa254fb3aca54e14f3951dda284cd809151a2fd3b4e90d19cbec68c053aaf)
(br 87
(k 6 8 0xed52e06b32fc2030f53cac16435cf54e2132b0d71b8089528f1b52e2a275d70710a9e8a71adda11b6b46e02fb)
(k 7 13 0x17cab9cc22aae4ae5e3a52f83a143ddd21950a1d2a7839322a6369b1d243ca95093117c4f1027f42a063b94f20d074b91120e4cc0c4583ee5e9b8783ddfb29456566ba154eb9081b5c33a06f74d9073b878a1e4c5ef2b52c8888b4fea6a0baca5a0f0353b04898fb2654e25e671dc9683aae54281ba4a9a65ee22281a9d8245636b31fa788f18a884c3dda3a51b29288bf60210d78b04609e285405c6bf)))
(br 118
(br 76
(k 7 12 0xa91d64db0438d52bf0d677a1e7b94eb305965abc1b4ae35a22b506121ec132d66548e343cd737d115f95e8d122548f70c998e1265a9d822a56a14a83424d75f8cb5786ba066b21ea73ec95bdc4e6067b9ae5714ae359cbc21ed15992512b2d95ea532d7e16ca92130f6291b28e46cd665abcdf1296f996bf3dd6af9)
(k 6 9 0x2bcbf344245d26f8b365ddc508af2723bcaeb5749a22770f35d7e1a2831ef2b35c9165cbc29c46ccee937d6a16c4d89e924b6df5f98a4243c9a3391ef2b51c5995e9135d96f9))
(k 7 14 0x593445b214879d221f2b25efd0eb1b3950a4ad9655c2e6223355e81a646890944450bf57257a1462e57073ec2be06cb9ea9c8d8a7508fd0ae71578a742596c50ef4c8394feb9428976f884c4451d3b2db7d7e264a71114092a9165b8c3a65625cb33384c92c5b2569b9788b20dbe2d495acd96f7))))))
(br 55
(br 94
(br 77
(br 123
(k 5 8 0x7f304d50b923a972b4a6354fb33dac7da76958ef3fcbc468d54352ecb)
(br 113
(k 4 5 0x41cf1304689f241d1b789827f)
(k 7 12 0x3bcd71ae5f8fb405aa769821b0c52025d908d751dda3b497899de41ccb5f8fb226af25e75a0687b5cbf20e8dbbd62570970fa5f98a1b83838a62b13046777876c248ac34bfc0475c1daf3315280916488d711a78a44b522d3235c48abd5a2c45bd22af2a448bbdaa6b21e425ae23680b5cbf20a84bbc81bc532455036a8989d694a12ef608949de81ac462ae44891b72c04c115a3897980bc60e7f)))
(br 75
(k 7 10 0x1071ee771ee758768d91f276224bef77d9cc758e647d5a70879488ed0ad39bdd4acb2563bc2b6a8458d817a4425b841e48522abc9490aeb838ad4844bd5307658b1899c4d5258cad1b256af6f9ac569093c4f96f9de47dd63fa02b3)
(k 7 11 0x4ca36ed11b3fbbc1ae89a65da62962718995cb7c6b83b4a84c9093e5be4051583cac23ae3488ed52b2d062b4b58fc819eecb0ad489ee3b4f754b7c8086b78c1d16bf1be20e6fac50112f3f8916fbc65641c3587f80be4a7bb63623f090713f91541c1dd6264568ad3b9ac494ce83c7df6af)))
(br 88
(br 87
(br 101
(k 6 9 0x6d2a4591523ec4d8a94495df329105749fa8390f0d7074adf2123537dc6c1dd5246a2a255fa00c3b6725b4899b0d09b748917e9d6d5)
(k 7 12 0x22483a56f9254759368991b7d97e14ad12544a9d680c14869723353af9839c42fc7eae5c235c35c1c3597f1b7c9154a5f676a64898a98ee0e3f4b5cad134d8b62d5d6818b97d8275c2b52fca93b636e90362fcd78da764cc9b95a268fb7c8386fa550f958368d45a9dd360ea9575972d5))
(br 101
(k 7 13 0xa513241b5c399ee308d58187b9be81a4516bf0364ac617ba061f24aea6811cc819531e60a2442fcc5f2e36f8a910286be5476ba6c609521d68107a3390f2b460915026d4d8709aec12a52a07382b348fb849b3a487a7aeb21ed71d69dbed1222ae1414248ae7190d345364086743dd63e5ae79469331cce312a1ce06ed0f7869c69083ad35024753b2f2a58dbe43edc274a6280b5522a7)
(br 77
(k 7 12 0x55c6ac850f0c125daa7c9c26bc6cf70fb2370f3bd4e43dae5f8b94bc977b90105e7b9c7056f89f9c63f1f2749df1b3dca29da5fe664c4ed7bb7cef3b0b9838689fcbf7b8f70cefd0cd3a8cef96f8f941daf2d1072732fbd876d3c6ba8f079183e54e315bf1d14fbd9f68dcc460b5ea68989f9c6568e360a9cd70ed3e5c689b7e7703)
(br 83
(k 7 10 0xfc5341c53d274899b1b2ee3351d838abbdc12e4d39c1e563dcc12528c85370bf4cd0e119c1dd71f1d67d839c14e91d68da023b0e61dbecd21da7d8acee1db1b07760c346691b60b8cb73b166a79071c678cbdf649456a9460c74d73363703)
(k 7 10 0x4ed82d710f9588b9da366bb7cfb0d61ad0646cfe12b968919d8fd031f240d22df41d16bf276759077d8e341c7d9671f0e3399673b3487db84a58191f2e51b0fb669c246d722b0b938e0eab9be8b226939acee97)))))
(br 106
(br 87
(k 6 9 0x950e29d29c4b9e23ad22c509d5f8f9628b3316567891f12a78b15d6384e91d2a965a344e8e965884a9df2474f97690747de22cc81afc59a8a8ab2e0299)
(br 83
(k 7 13 0x9e94f7bcacfb1824897f1b2d47b883408a99fbac489c6808ef49c979faf795840ac6b92cdf626440c14f77594f41d0110f609096296a1ee6b5c94a59cac3a5de8388182baeae851fab195d20f631e35702dc25fa948b94254af7958e92e69e9d357555210b7632cdd71f10216675a15322cc87bacad5496a2fc10aa4e1404fd14a5a98a5fc2522cb)
(k 7 10 0x8d294b92061ad4795b7c2e65a38cb513214a69304ff2d779092cc1fa695c87bb155260cb5be9b077408ce2049b4889b19d824e44db7d66132f7568851dce3030a965af707731966758d71f5ca5c10a7f8d91d54c3b8df5a862a454a5993b2b418aba642765a81996912cd1640d01106a525ab32e536bf)))
(br 112
(br 70
(k 7 10 0x25eb591f152c183a5c42952274a9276e91e4b58412a51541a1572a70e31f6cb538cb81acc9594e719165993614f5765a36bf09d7da364bc9d3a441e67054f474c55723e57e2531f1530114a43552a73b596af)
(k 7 16 0x47c44abce329cf7054b2d127b9fa4e9142157e19c85538952fcb35792e122af1daa72a4e365cbc388af27a8792e48b2c85538cb719eef90b95693616c549632c6979fa334aa0a40882cbd3ac109d9d86b2050ab95396a1577bae47ba3ef114e65b8d7e2e47d96c713e43bc0466907359f69d578d727460972659e2a70eb53b8d6699))
(br 118
(k 7 12 0xe92cc9b045cec9b6fb14d11364255a0968306938a6dbebf15a46dd215a91408b52fcaf15e911c5f225c57a45a2cb1a225c918483a502a962865873828f78e8ae0c7094749b97a9d821dc40dc6df3dd6a4eccb0c664e7665a0c8b2523e478c0eee9b5f860c24abafc6594ea513b6fa6c4aa1eeb1095aa36d759851602b52fc46d6675a1e48b4459bc55e99)
(k 7 12 0x38cbf0957197e2629b25dee274a72d4bf2cc53b1676690a73c58a5a8f75f8b32fca771c0c599c6132d120a7b8d67eae4b553a144486b689227892b2fc95cf4fb4e8831d2fb19d8aaf2a657881102b3242c50e62cc812496a729fb295390d2d44d90648afdee3dc48afdc6cb))))))
(br 88
(br 87
(br 101
(k 6 9 0x1fa447c8ed4a84a99cd7469cc14e274687caa52a768a2bb53a35492a02ed3e50d489dc41d1f6aa1a40c8fbad3a83)
(k 7 12 0x1de674bc768951db7c354ee539064150f14f2f1f22e5ca3be2a2447f788cd4d470d1dfb072663bb7c772b0d57785fa64d52449d839be3e41fc0c6691d6a9064ec1c768f93b4eedfa59ac3585cdd30f5390f7691d23a14f477c8ec5cb846a9ae0e48c9dccc83a1a88b54245f2ed7790d40d0541daf1b23e8384f52ad51aa4c9cab93f8fd41c6aae52eeb))
(br 75
(br 117
(k 5 6 0x1f97c1fc88e3e5f070699d844942b96abbc689ee22507106c56a9db1f)
(k 7 12 0x998e98fa8f0738c2e5aa0eb117cb7cafa5e1a4ed2fa4e40c6697c6fa0f1338527a59ac7188317ee31caef298cd2951133820542b9444cd3850383911276a544dbe8b26e40676538df8387740e9e93893c44284be53e763b779c31b1663f4912f9494ec3b8d550bdca653c9fa9e368f87f30f1f06948a3e355fa90a9c669aa60a4253dfaf7978d525e17d1fa7ae44454982b34474ee5085d81b860efb))
(br 83
(br 101
(k 6 8 0x8b0e6a51aa3ba44708709ccea1cdae4f1c61ae489ce5e5fc9c4092a6713b2f86abece3938d51aa3ee42a529e9db85164e4cd0bae11f2949ee7da946ac44e70f)
(k 7 11 0x5b1aa91a4f1b122fb1d21fdaa2d4fd0fe2fb84d7336e6a120ea58d51cdf633c7c3fa963996b1324bd5a737d9ae2947d9cc3fb5d278dc0c6a85f3e59a4557221f2b1df1b52e4e30482a65af1122a0567719b0f8d8174c12b49939cbdf602377c6c3bc466ba0c1aa892665e732d82bade532428899c5f4fd0f1cd173b))
(k 7 11 0x1da8896443d9696b84889114eae42fa22818b63848b9d8d52d4a91fd4a3b8a91122d8f22a5274ea95966ba0cb591f32dae2760f27d4c8cd2e53a1ac82c451f48b7cee2b448b7c778cd358b67d9d69d0ce2fe5a950ce6ba84feb3))))
(br 106
(br 87
(k 7 9 0xb527477a9c5fbb47694ecb1be297036596701074b2d3a3f93511b77ae415b2d4e13acb768951d321272b928a7594ef110577a1a65a458a8d0a7418fe4ed2b29d7e20ca7658a1256f12a45494253d3978a0c4a9093ca7a88a458aa5)
(br 83
(k 7 12 0x182ef1235cc6cb51c2fb2fc14afd245723ec90a056a1f23dd02b522a7d9fa95922b9b9a84415079587352dee1fa52ae4b57da9f1f087b04b57085acc5220e72b8489143e4f11116398a107dbdd02c1708e92641a502c10eeb54888320a5a88d7ebbc82bec2452b40a46f75c9391728b42450867448f740ad474a454b3b15a2d499848b322c40ad54a3143f2429397d22cb)
(k 7 11 0x28450a949523e5c93b8994a4ab7c16a5ca0d322e5164ad3a13c628cb44a427909a2d9969d2147f52afc20c99548832cd825f8e15685d1d27dab4245c61432b3ac91628fe44a0572107031de184ce2050671ae4b1878c7496bf2b54a97)))
(br 82
(br 124
(k 7 12 0x1ac5b0b73b16a4485f71b2c6f8fb25e6f96cfeb31331c71d13a3fa0ce51ad722653b38c9dbdd7e971de276a16292140d722e48dad4fb41cc51f68dc0cbf748731de87c44a140c8d9727f4c8b51ee1ce530f12abf65a9c2fc7f948cd13a94a64e927acb53853ced1b0e6cb768972a4a132c38bc58aaf)
(k 7 10 0x1c6bf2cc8b0ce3a52ef708a59abc598b3748957e833bf440ba4ae2fc40dfab9468fb3f596a70b537ce93f848a648fb2cad0fe2cd326595b2f5385aba4df2b44890d418e6cb578a72bd114b874d4c298ef74c744b9093c51195b7c8488329d0f9d88fc26572f05741a3a5ab2d7eed))
(br 112
(k 7 13 0x1427bae48a89d7e9e21032f1fd820e6ad65a9c7b868bdcd78facc8b2d44de1e2e5ee4bc95c45c68f91f29e0e152a765afc359074e83f65707539963a4bf809d65991f0d6cb2cddaaf1ee41c56ae48facd2e0ba99932569e21f65527e8b1e49d7eae448b2ccd5393d15a8515b1f09756c449283b92ca69792f3b12a3a552cb5f8ad1431520e20d9643d0766a742659a5c8fd65a9c65bb55e8d)
(k 6 12 0x9106590544d226bb7cee4b462c24eb4bacc608e63f84be7681b044de12c532d221fdaea722c4596a4743594ea93eafc5f87c9ddbe37c5a92e763a49ebbe36758d140453a44d73ad96af)))))))
(br 67
(br 145
(br 112
(br 123
(k 7 12 0x4788583ad4959fa8391eb907e40cd6549d6c12fe41c589943ba75030c268a068f5a8e91e2f90ced120f032a57243c348ee9faa46bc0d821ac3ac1c1ae0e670ee54a3d015ea6c1630f4584dc3c74a0f0135d6a0fd8220eb92057aa322680a0617a532f6a31ae7e0fe848d78ad6d4b16d818e37a97b2b9786716a7540c52d22809ed1eb3)
(br 107
(k 5 8 0x78ac50107b55d662cd971320246dda7a9f30f23615374ad4c14d94e14eabd3d9703)
(br 135
(k 6 10 0x28c2027bada56424bd345c6af15e46cb5808772bd072f5621830d4ad11768af304f544486bf51b71afc7195741cf53e6b65fca9a8d2f16286a07074d95904b71cbc94c1e567591ea7)
(k 7 12 0x24435878ace9165c0c1a516959371ea80ace361c70542465a1a4bc67246133749cab9577e91132e4f0175afc579a23f47e932196f19296a3c541959a2af589031d25e4d63e4a165cf4659361ac9b3b89e51cbf459d46593daa8f9868fb2b5382786b1f26357b2cb92f5c63f42c5a240d2b66abc8daf4939fabf26a4adfa52c9b818fd8dad60307))))
(br 118
(br 107
(k 6 9 0x3a4bf21aa93c426dde5f8a4c250f549962fc573bcf759a64868bf3c6266f90d879ee21ab577ac45992f4c90d889136f87f142b38d8cb13242a6d1ebd)
(br 135
(k 7 12 0xaf1be50929485d2b53448d9a31124a888f974a12bf14a84877a6c7592f4da9d8226cef5a8ef579293e4e944501424e35f92f514a744c62a772942566990df40911226b39492537e1a304f94bd11478bba6caf718b33be36bd12b1d3134968a3ad254be1a889012bdc64ee36b1)
(k 7 13 0x5aa42cb222978d19de36e30a91d73721303958c11962f53f75a072780afcc58f5424f928f034353f8da26306565fb7c609455983aacc919b8609d626212c109b9ae5eb326e56f71664a5464556a3e4d15784e97b5ed1c47ad4ea484979645f99e56415191d32118290a5b112627cc6d2b20a2f56658d0557ce522ef)))
(br 94
(br 124
(k 7 11 0x15e1b4a347c1c2fc8f84c3c549e2ef1ae2fd1187a264e4f1778b534432973258391b21e83ae4d76fac446e4e4449cabe1e6b99646c81a3696a3d2183c0428a995f89946d2577835abe0e65857bbc8dc9d076fb8c24f2f4c833c949e972a2c1cd74d90927739404629e247c1d461d5bef7)
(k 7 13 0x75c5460bbc578a983c045c9463bd1e2df2f18b25599bef721e5c9de83915688f56fb8c839c60e65ca3671a64cbae907688af6f89cbbe4ab1129838a3394f1778af1d6d74dc099789025c9fdea6bbbe2a0ff0f14223d324095ee509b6bbae021665fb94809aeeb37c9ba363065237d72395e249e2aef58860a6c7aa65072fc43c8aa5eeb49cf146d32af07ac6d2b57b7dc711))
(br 124
(br 82
(k 7 12 0xb92fc5f8b2af35c9599610f59d6412ae429a566f996bf23e7aa704d599ae244b55f829b7d4e1c46b1255f9ec77a0edf28d5e15e66c1c40a36df65ac4929421f47b28d5e2059654b1418ce537d96959664bc8d92c7b32d7ee312b41c4290f33a6c96a8d7221468a6c5b40c915a9253f52f25a4bd398791e8511f035998af7)
(br 101
(k 5 7 0x1fa38c95bc55e3c59b071075794795b7c78a6e1e2a383a26d7)
(k 7 10 0x37c9b2361be9981a9c5abbc8186b9ac9296b115f86bc0c689af114d8bf2441ad330353934928b5538f66b8fd226938e38da657e56c87a9c62bbc77b5d4612b539c6444d6b9129adb5dbe7716a2d5366b94e0ea6107d51a7572a11be3be761de41e8e339c72b258773bd0f38c83b7cbf8d8a1027ada2677122bf3d8e349c7ebbc4ca4b071229594783a4adf44cd6af)))
(k 7 15 0x9135c9d2fca913a749fa8d9d614d4e719ee0e6a76f8f729cef37cbf1eee33bcec758a70ca4ebbeba688bf7191313b5fbbdbe92c443bd366b9471acf68d9be26d1b4ad7f0321e6fa0e2743e8d6b937d0d778eb0d6fd41cdf71abc579ae81a0e3f5becb)))))
(br 151
(br 118
(br 135
(br 89
(k 6 10 0xd126ce314e266126b8a94dcac4a656102639b885719aaeb0d1719ee53bec8487ccde8e1cd4eb78b55496260c6c6bade2d4018553992d4f3b)
(k 7 13 0xd72fc7d9839f8d71377bced362c46bcec54c6d4e7193c909678982df372bafcf71ae2b7372da9e762b69b9c6bf27f13759091eb3744ce38d894bdc384d55aa9df6632762be267d9c7030b64a42a4ae5bad8a9718bf0996b91135e6e6fd6c4a4812a53215dd286bdd36264a12a5031325fa14f5384d11ea84b054f2b))
(br 107
(k 7 11 0x254f944c52851bc491272ef5888554b14296228a834a22b186854a6612b52767596abf099848e9162cb7b9de2c47a9deb58dacc4b9292cdee242a12c59625647c250d4b62626d217d86309226542428da54a5c2d5de9b0c25a8eb48a1a90ace36bd)
(br 149
(k 7 12 0x15c86c0d1b2c4a398a58a6c9e8b588a9c122a2af4d6588a92c48d9aab54d850c24d54ed4e71bbc29596609621e4a918a609aa671d44ed5231b15338eab53ad362d484b044ee1ac53ed4e2c4bfb05254644c8eb6591b150a584c3566f72224ee423c4a3aaf094fe2614e446a29ea942235771c4e06bf)
(br 156
(k 6 9 0x17a34597031965e93f38c48b2e36df095658c181a7e23d7a22b3723d2943566f722229c8d932f54258246cd53ed6a6884462b0349ca312e1ed664dc6d7aef)
(k 7 10 0x24e6fc4cfb2967da26ef16a8a8af939ea70a27030bd38e061971b1525ec4dbe16b11414f92230d7793b0133be4232d25a5bdc5e94e598f729cb365c0cebb1a447c88308e9bd2dee49ce38d9f631e8349c3dad67dbbe26294e313123e9e4566ef70f65ed362d5f6ef1c60bd47c4ce393abe0747)))))
(br 106
(br 135
(k 7 11 0x4a94aa744d030575f2a79ba264b0955f895539ee2fc4a9297c93d1c6c17aa2aa717254bdc972b0b15f84dd8af90b69ebd54e07aa759c6c2f50941d5eeb031cfdee21454a8462be4f54454e213112573b3d566fb)
(br 149
(br 123
(k 6 9 0x62af425ae4b11fafb0f240d8209703106815c83ac0d6a1b490942675488516a7d99d7a9b212988a18a9f616b0914125ae61aa7)
(k 7 11 0x671de9716bb38fb40d2edf1064e98aaf1fa18c88a2b37779094542f58a58bad6b83d6c4da36818b9424222c535996af8387c97b075f9112228186d7ea429b77d1c819625c9663d51b206bf57b8c2a462abde27e9ea3e4f58d90917286b7df60b345172444912dcc49e972f54eddea7))
(br 156
(k 6 11 0x29f1b1037a94e314957d9f2df13626cfe4e90d13703589f644c50a22fb62a7646c75a8c8d9526fa6dc61f6b91232726d4eef13b9089b5e833af4a98a8a92c4bd1064d9f6b93061af7)
(k 7 12 0x297111c694c1c575de6f9e3134845f95f0317e4860e3bca714e5ec44f99e87ea1a7cc6d0715eeb24a8d933033edc61d70714ee3121445c7034248389729e4224e6340d96f7b1a445fa0e7586b1c67da2683548e314e13e0efb3ddf244cf71064f17e7d89d7a598a72cc898f741a6c899368abac5a8b189bedde2bc71c6c1630757b2c425722266d5a8df3dcef41a6c4dace0747))))
(br 112
(br 123
(k 7 11 0x12e4dd2c6bcfc2d5a2eb1a241e4282a12fb04f4d94641d0f7daf43d835d1e967dc0c7e8a960a065082b9ea4ca06b50a942a06c10fb2a50a3ee0650ae460866bd4dcac7d88f1a4a117b2b848f54ae322d65d4d43ad1cd71d24c88360cae2a4dce33ec7183f4ccae06b3)
(br 113
(k 6 10 0x3ec489f65acfb2c4d187a9c418f9272eb65a3602583b2e06598b91070f54cb37d8fb0e68526656af22629e4cc6e56132a98794ebf)
(br 83
(k 6 9 0x214a90a91fa758a8cb24a94a2b5543657071e249e7a4dc7e937078ac0c1030f7ca424f50f2e55286966fb)
(k 7 15 0xb5839117dabcd7304549d62f454a225e97e57d2c78b2c57aa69cbac7597e4d9525ecae0e256af2f4f527e3fa6e1e0f64b88f4d99707819671512b78a967e89eabe061155e9a30775895a7aaf7d8959f6af87966152fb3e5ae3acf12962762a1f2cb1f32b789d27ec1c8dbec4d835b2d5f032ce8eb1))))
(br 124
(br 88
(br 101
(k 5 9 0x226e324251ca788392d155e1d627070e34c6067db7c279f66fb5c9894b5161a83a06f7)
(k 7 12 0x753dc6fa9c972cc87afc838976b96a26dbe7194e0e39da444ca74b55fc446f8df889c619a87b7cef35d360de990993ec454e4ec9ea271128eef1be43d33035f96c14d4e3152e26cf2314f1395463953a2629b5aa842fdbe26d4617e4da64a30bf46d325198c6fcecde44d25122d7132e5136b588af44ae065cd3b20c7b8790389825c944ed2ca7d6ca783840d7f2b4edc660ca74a46b1ca95b8df6af))
(br 82
(k 7 13 0x10f11ebf2d48790f5fabc87a76778a9afc4ccac256bf2d8d64dc0cef3ee7aa71028788341c54ce4aec3cd75e83faf4a75086711b84c3c87bed5e4ac7365b1440dbe2e5de6299659859bec6b10731b2d2b579132230308996d326fcac2d85b258f71b088c0d22cb5fb8c2869613357958425674b9692d136b521a50cae763a495c250781826e128ca64a307b4dc1d7a24b0d40d092422ccb5accad96f7)
(k 6 12 0x1270a9359093d9970735c92a4e90beca3c3d1b1ca7d8a32861290a1f112b68d8995f8b96f9f68392737d2b16c72a56fb57b8c959ae26ca314632d2e4d976b20d6b924a95c268ef7)))
(br 94
(br 136
(k 7 11 0x4a4305d70526e5cc0c72bc4519be8792d6bbec5f89b2bca595e879fdea41e064ac1b4d6971311d4fe35d6a9b0fea3778519fc98ac4af1473fbc5d715095c1e12214992845992e5094b519127b778c1cec28e8f0910948b5d0f2bdf6c512534487a655e2366724e48acc89a3656e4ea3778a51ea995f91b0b70f40cef6f96943df6e3)
(k 6 10 0xeb2e45c9d7090897786172c546b92228dca1bc4ae53414c5d62526b51df6b12969da1e21475b06567d96f3acfb23d226589921ab12e4a56bbdc7b93946e5298a1e819d63ecbf2e49b90867455a2e3))
(k 7 12 0x9b136f729c75886539f637dc61529b7b9bc89894bace359a0e7da1a19c9cd4c5fbac90b8ddf11087a654e4b96612c66d4c59b8d0d779134ace34ed7f031fa7588339435cadd22e5f6869033ed3b3adc6af28e7589b2cca52043cb45ee6f8993dc95205aecb))))))
(br 118
(br 135
(br 106
(k 7 12 0x8f20cef0f977b1407790bde26a30da8490d4ad214893727f0d2328b24eef17f299bf2b3ed6a143212730d4a582a718256ca1578a323cfb53a56b30af1de5aa949d7ca564592a51d66868534ac8b3054ebf)
(k 7 12 0x18ab32ea3a532bf29284860d160213a9974a328690d3be37651ae13796a52b516a50a95d22d44ad7f456f8991939e9ea5bd515a94e62aab37889133bcb329e36f92268c9014e47ca56e9a294d2562fe5ae914a40d6a8ac466e0af90a8c93b061a5bc6ba9cb33be36b1))
(br 123
(k 6 10 0x4353740c3b93632d1e819be305df471de588b99df0d93ce432cb189b5c19daa03e6f659d224ea711a9b32d8226c62c24a7c4dbf2b)
(k 7 11 0x4e61afb12b71878d542f623017592b1c64054f033ae6ebf05b4b45fc8515898b32df138db5c12e5398e8e1aea79f89a8e335643014241529badcae262629b1ab2b44c529135897ae381a4edf2121825897e3556b2b8894516ba39bf214b62625a84a731128f13272136c137e8f21819190af90c4509514424ea29d06b517a415093543d8a70d3ed5e494aac35094654e919389fa9e086a7aaa4474b5e36ef)))
(br 106
(br 123
(k 7 12 0x1210f947a4220dde65d1c485363bc92c164e23cc79de5eca62698ce49887cc4cbe6f90993c040ce9b29d72529968990529c4dd5e7e1054d99dde143296fcac4157220ab92d439aa6ae4785c902a72721dd1713272fb3d5470f)
(br 135
(k 7 10 0x8b1162649d5f95c4322677909446b6af1017c9662fd03202b3578b12ccb5779f74721a48460c15d6485ea7e8c54f44f6534777851a229eca5f613aa51b5092ae529312a5215767ab91222e4a594ad42293d485725297384b15f2a7)
(k 7 10 0x3e45b09d7c81de36f91f32771afc10e9ea3947719212b72b899010754d95ee381927137033e5017db7c8da561119c95c4467281b8ece46c9fc454e2570509cd6e22e34f4aaca64e29c29e43273f415ec578a43133ec71c0c116b14d9220b6df5789b5a8aec8495a4b2753c468eef)))
(br 124
(br 88
(k 7 11 0x3ec80888cddc6bf29e5f996d721a53c28ebe9f9be2681bdc3c4fd4c9052bb11338e9227113f4f68dbbc4453209ae9444af3385aa8e7dba4399aea3c44f73d8f74dc25b5c939118c902a726e94bed4617ea730653cde370f0a77d92b8ca0a2fd2b3eca7d1c3d936e3818772aea3afc9cca4a3a6c1ca2240a9e1e2334727f0149e36df)
(k 7 11 0x8dabca922223d1b879ae909d451d5e6b88d9474787b149392d778b38d94f49d1b2a5be4d946e319651837a8e8e879216fbdc87939579f66f91b43c818636f9de465114852712cf54e222d70e9908a17ebbc4255e5089ec262251c3ccb628fb1368db7c81a36bf24e3da36ef7188b0f69b2268f0bd899aea32125eb7c2f65686b2deea5))
(br 130
(k 7 12 0x2bc46d1d1b1d66b9de10dbe8913665880c9d46f72ce206916f9eee30e55196637dde1ec749de9b2ba4a5de6b84c9af1128e1e2fad91b262df1825cbbceb1d287a067d89d585451676f779962fa39033ec4c9014ad7f272027db7c129b5b047e1d36f29bbc32a36262d75188160c3d4e16f89bbc6f89b3dc0dc6136c112e539972713250432a9d8265cac29d827ec3deeb1)
(k 6 9 0x54cadbec5f95e7d92e35c6bc3c8f3ac042b7097795b51d0f7da02c51be206d72be027894735df63ed0d2d5deb112249e0644d036f859a64a126ddee3)))))))
(br 145
(br 55
(br 106
(br 83
(k 7 13 0xfd08ed25de5560e57c9c3c4f71317bd5d0a5260e1c30f1727085b84bdc84c1e3e244ae84a92d32c120aa97a8f11f27ac3ce357cac5f92155e1e1dd0d3d60e304939eb4977c6c3c60e305de244f52bd529b0af95833b049faa484c363e4648fc3d0d047ae5eb05454f177bac849c290895314ad78a027190975854baca6c34f540480acce915e7094a59d225abe61ecb)
(br 87
(k 6 10 0x25e6f9038fd1c5ca5611a5738d965985ebac7b8f8ed6f9dc80a9e2cd13adc9c86a02818f538e422a52b0a958a02cb0c5424d68daf5e25550127478b15f307)
(br 95
(k 6 12 0x38c7187b7c8771ea6faf49387735bbd4637d675b32d2b0997a8f72c4cb28dc21dd130ad2c5137baf4f52ef0332d221dcad2f4f55ca2c8a8bd455ee3d60e2131d406069b)
(k 7 11 0x35c0ca907fa385999c75a263b4c53ae4e77518f522abd40c58c1d3695bbc1eb270b15e9eaef47eb644d1f113252f53e6b72759b7c4164ebd86b7593f8f8ad0f577a7eb923a1f290a026bad9d6bd316265ed3f59d5b0bd15b3540ede9fa3c4765a2e5ea3e4f14757a98a06ef4ad36f7))))
(br 112
(br 107
(k 6 10 0x29f1b434a788983bc4b9274808f97ba3c4c8b15850d43d965c96aa713a788b53e4bd3d61e152c12d43baf5ee3a51b3c4f781a6c769e24e94729d5747e06b3)
(br 123
(k 6 9 0x4fc27ebd89a3c7a87d5e8a92e4569825a9dd1e14b0781a6c7a9071aeb63ae3e818ad0954cb04fd41e56a70f6514939eeb6474a37593626444e4a8f3f426cd647c1ce3458399a4852f47738e56bf)
(br 131
(k 7 10 0x136b108daf503809c68f47cc48732592b0b27740d0d6590d38d368d824562f146c58c34484ee5eb8c1b8ee9d35abc18ef61827728f034d8719e2869453c50d3be3c08b1f78c0d961f35543461d097ec7e56a7)
(k 7 12 0x1dc80acd1f2568fbac658bfa3a4e718b3080b2cae435c70f1d62c6af1f3babc30484a022c61aeb2ae0fd11d3c58abe06cb8f82a60a7c946b92d4c10e671946b12c638d372f0af345fa809ea2c5f22a45751a48ac61a81b2e1ea7))))
(br 94
(br 124
(k 7 12 0x46c38e4ebf2b678a5e8dbbc8d8e377a56df1222e448a3c45b154656c5ca5678ac501579c66591b434a940cf123c9c9e2e34dc1c83907869726f887b2d0147b5c928914583bc9d3b11e7897313518910ff07252a305e488ea8f35d36f7)
(k 7 11 0x8497e719df47071ce55e2b50f6f9dc24636232ef5197f2721e5f9468f9d689bdc204a9246125890f809133dcef47b5c4d9d671a363ad275f94523c47c9c589dd25778ef0ef1332cb32bce36f8b10af90a7301838c140484abc4953639532b12e5ae49cadbbc90a4a345be58afc1ad7271a522c5ae28cb92a52f47a6def05))
(br 118
(br 88
(k 6 10 0x37ccb26c3e8f74dafc7b8991de3a276c520693b05225286975831c7d96a709b5a8eb6597ed71c6435968d9056fa1eaf)
(k 7 13 0xa9122a314e8fba47ca064d8df5995e6bad4d110237ca3548ef749a256afc749be345226bb2c51d665184db04819f2b57786fc15093e43bc0d0122675c9d7e43cbf37ccb20a809e31f5790923a122cb8fc0d2720a8abbc26d8297a3674a1275c3d4e23c94ad44ac84aa5035390f3bd36c111e294ea29e5656afdee4e447afcaf21eb332d1b3bdae99))
(br 88
(br 130
(k 7 12 0xa32fd0735c938f7458d74d8f743c33bbcb3538879dea737c60b5cef3b1be6b8775189dbdc9dbbcb353c7c338d73dd368d84dcbd1b53a3f0312115232c3ce3539076f9d633440bad1537daecb0a7c1ca7ccc39a9d0337c86b2df241cfd37dca4e46737c3f596a77190f35dd6af)
(k 7 11 0x5cb7c265223bd462649dbbd36898996b9dc4d8bf7b89953a366fc0c899137e8e38da4a6b9be0fe9b1ec35c6c950e67189126d7235dc43351b359369983abc2525709b8692940a728da9e1e15246d9aa714546c921853971abc8b8390f0915799b076f840a272925b0d092abe0e89bc5aecb))
(k 7 12 0xf12fc4da06d73bc87859d1dde4144797e4dca4c583a062e44dafdae9d17e93a0e57b8c4d887a66560b39499c8f9d8ef2ccbf8d8b506335abc9ec0e0e314af27a2ce530f38d0365a9c5ca5a23d034d9034ed4e25292a6d7ef7))))))
(br 87
(br 118
(k 7 11 0x56c81b2c9b1036f88dd1e1eb30b33568eef22677c9c3d4a95f8aac4dbe1ac9bb2e0656e1e51c48b14d17795c518ef2f4d62fc89b7c9bbbd0f2b8f140c47882d25326ac3c5fa42efa39dc4ca26133137c8890b31dd231b21e52994730f989a3c9b5e84caf5ded7)
(br 88
(k 7 11 0x11b4344cb945e91f6fbc49393932c9b879be35d1b18a99a0b2f2aaa48df7893a334f137d734783be42b9ca54bac838f9a3a1e46c2caef0747cd60eea3bc597032362654783a4a6f89143dfa2e45c9ca78a2abd888df31430a0eb91369d4360a2fc7f2229120ea3b7c8a9fa78a65aaef)
(k 7 10 0xd709e1d50f2b9ae9d2ce2663e2651f81880a3e7735e1e1529d40465c0c7783b844c9e23bc839df1106e6bc55124e459c6c8fc0c729d644636d71f247a0a5f865b3c1e02122ef122d740435ce57ca0248835c45e30762af47794740cce26c2bb2c81acd3a12c5c8ef509d4818bd838b90f3213c5de91628299dcb31093c57b071320aeb53cc0e02d5)))
(br 95
(br 94
(k 7 14 0x1052b70137cef28e519deed14a22d3254b8c599da809aa8f8b94ddd68d8f9264a38cb93a2dc64544dc3dde672263b61e202991f27aaa5c621ea9759de771ea2530f7690f7c8b175b5c54890be5623953326d0980a3f071227c8d78488f28af941468c264a116812128f83884ab422d224ca8cb126daaf7)
(br 106
(k 6 10 0x41c51c3c3d546202ad28c77146f745c84aa8914787751936f904ac6dc63e480a64b187acc2cdd228d7226d6243cb9608b9568e9444b138d22ef)
(k 7 12 0x3bcd714759b8c92bdd0f0f27c82bc3d523e50d849ae28ab304b59952569a4599ee779a2a50b3329021523b3bcb32ba6c5256ad74cbb434449522b31328b8893b28e1df3b4d95745c14d23e4548fa8b658549f29112a415228b3bac43b880c6d664585719d1f1a27775847c9c7713256c4e8b878ed485ae0a368c060e22c3f3d42b517210eef920e1dd1ed12ae89a5a809fa524fd8facdeee1)))
(br 71
(k 7 12 0x1be265eeb3166b91be3dc9b629961deb318a2d439a45135990f60bdcd74cbb40f7819ae995a982136a595c938b51fd6cadcbd66e10ee1d4ae15cc5778e3152c5838aead4c17bb549ba4e3b47f5986b0c526c9dde314ed25e5aa6dae38c819fc41602a90d6b583875314ad3c4c112f709f2609fd012f6779478187f40475206919e8a59b448aa4ee46a6deebd)
(br 107
(k 7 11 0xe10997c94b7782e5df051bef93bac486bb4b51da52827c3c928cb7c96a769fc772063bbbd6219c278c133bbca796710303af947779fd2f5ea6c6688a9fcf95e92553ca9a2681c7d2f709411037ca0a2f5ee87c944150f339058fa643f9964a57a1ac33d6d473ddf2df588b511b1dd223faf4ef2368aac44b5be87897a448fad4ce993c5dab3)
(br 111
(k 7 12 0x44c5ec1c8f96a56c9bb557243413ac4ed212f70ed48973135e9dc47e96416b60a57695cf79ba8e15b7cbdc60888c9d37414f75eb8c4a6124a5ea6a895414f752a26ed24e265723449552840904b920ae33c4fd3dd22b133890b8c898992bbb4245f27e91d81ac47aa1289bdceeb3)
(k 7 12 0x23e6b10f5e858d7c52a96bd81a6c508aba1ef92b54a33562494ed15ae1405133e57ab30a3a1e2a922d56088547d72184414c2b944d620bf113e424572b1226f711b48bb57a3543e9223d5da82b04549e241d334150f71947768e31f2d53c5eebd4d84cae4b106730af4f93b46a9035890351c1fc1c78bdced5ea6c5e8f92228ba394b17b4776accfeef)))))))
(br 112
(br 107
(k 5 11 0x44cb12e49d304ad2bcb53dc48426e370f44dda589f24dc83a5deebd0ce8a8e93e626b3)
(br 123
(k 6 10 0xa91d62a6ad7d8a6bd2969d8304bd47c7521296069b0c6a315384a0626d038e92717456a04ed23e81a951eb3)
(k 7 13 0x122bd0bd8e8a940d3a3ec7d9749cae4cd58a5c86a067684eaa6fb15a59ddb032f64851b7d8cb2d448a12ed5660686cdd578f8fb206769f7371f667878b94a47490d224f1275965caa4869721f70f244ad4e91ed122a3e4f15895abd0e932e2a2f4cb4763f0383abc425675552775a262bc20e3e4cd5e890eb5491d689595eac4f98386113775a77154cc2bcc6b3bb433b8e1e3d566bf)))
(br 94
(br 118
(br 107
(k 6 8 0x91277392427a8f2a11be3de324dd0d88966b121e9c90a86be47ba1e77a262cdf20c6b30b3a9a1aaf2268f488a9a361b5de972cd4309)
(k 7 11 0x8799e6eb328e40c8d99d3651bbc28e67418eb44d5a1d767153939d6632ce1ebf15a46d2246d1e4d96647cfb2aa818b3213038fa442fcc6819f70f9b88f3ee4e0d6b32fc8192184c7c4de7afb33abc4dca314b84accfe2b440e7a93a44a93ed0f479d6f705fa131f758cb26d1f7b9677d8ad49d1f0a165a26df1ea6891f56abc84a6e062451946c45506345113e52254d5454946938992a5ea58ce5de97))
(br 136
(k 7 11 0x19c8391b759f6af142579722e47306746dde9b0aa4dbac759e2af3fc548388f172972fc50b5df21727d0cb9bc24df788aaa5caf0914852ed77d848a5c41e26a32124cafcd777b1403d4dbbcfe1d6676b8912d4f13bce55f889a36f920ef14149bc0c8386b6ba06fb57809c5e9912975b450326e90bec818d77db7d2eb12762664e2ccb5a0eef3f92741d1e1669128c78a657ee3)
(br 130
(k 7 10 0x83a06af10726dde7589b2bd131513241cef5c91d4848f5490242451ae48f48b14759de44c7cc1d030d74ba0efb0fe4b9beef378b328c9b0fb90a5d02b11de83b8c939d62067f4d9531ac54c34ad4b838ccedf0ced7598a9aa4b3152c13451ef7)
(k 7 12 0xa12e4a939521129839f6af242d70b36f97e1ac7f2fe0e15efb37d2e395216bac4839be5fb8c4d9274b9aef70a3778a92e60e6b8af1f6df2fc99a2677a070710772a42d7588df41dc628c489ae9b7b9bc6f9135fa0e146ef2121d5e23fc1cd76284d9fc23acb489528f0a14da5c86b5deea5))))
(br 118
(br 76
(k 7 10 0xbf304f104bbdd961378798d7ed119689a1e56c6bc4d7ef90ce32c47a6e9b7ba1e194590ca68b2d5f0314619c41c9d7e344bf2c52e56bbc6f87cabe8e238e35f8ef236207099bb7cfb43cce18273252677b9092d5aeb3)
(k 7 11 0x9b44c59a26829fc41a0abf04d6283f18b3b4d9d6971527ca1e26ccb81abc44477a8caf6296a25d7e59b5c408c54d946435ae21a81ac52e6890f23e47aa481b44d7579de54c909a27895b7c98c8488328e4eef5f8ef20637cafa395c40dbe5f8917799c6f8754160687bdc5ab5d66a5))
(br 124
(br 82
(k 7 13 0x41c548c6af3bc1bdbe4ba0e44cb35796f6bca48193d599f64452e2e4b36b9964ed135f9133ed0320c86c1c31b5d5e77ac4818b92fc35abca983911285de2fcfb2bdaec506f6f91b15d7e83b8c4ed6a62818d6a8f25d961fc68a074b32d66f7)
(k 7 10 0x10313228e4d28536670a13dd66206a126ecb3bd367f2225986f87a26d70918893d4d87f65afc838df1aec5508c537d333be22970bf26d3735e1e1a3530d6d77d92923aacbed4b0f1a5d1c88a1a344634e95265cce0e26c65c1c839974720e06af))
(k 7 11 0x244cd20640cce9b081bbcf732d36519fc4a889a8dde43c8fbbcf759b5c2cd22548913f4e588a3e65afc7b8c6334adae5de5fa1a2deb92fc409ca6897e4d8f899c344e49a75bbe222e4672a4f734606970eb3ed723a57e43441df72147c67548fd688e939606af))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [105] [99, 93, 91, 103, 97] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5
        · exact e6) h3 h15
