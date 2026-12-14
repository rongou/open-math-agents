import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR120 : Nat := 0x2000000000000000000000001000c00000000000000000000000000
def rootB120 : Nat := 0xfff000000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([107, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 129
(br 103
(br 101
(br 84
(br 158
(k 7 12 0x8b1165b48428d1a1bcb6a3b4b45acc3c85b58a3c7d9864584fb0cfb22cd622d2547b14889fe469255b891994ff4c9252467ca528e9142dc8b48a3b2124ab3378476f2651ee968978d86f45a45f6950b61fd6a25d861e4a58aa814583cdb49492996d648d0913fd29459744ac74dea12227f894ad6da2468dbec88b0c94a228b094bee3646d16fd4888b2d4c30b64ebee3a89)
(k 7 11 0x22c7ea4688bec30cfb96847d21379872d476aaa109a86f96a2e0e212619172d95888a472d7db141bcb73fe5a2749718a4e9fe8b9084b49d9996a8f58846b0c6911245c749ac2547191621dc8f628408eaa309d45946f75084e9a437a444ec752b25))
(br 90
(k 7 11 0xb10fe9d28c28d02475320fd4ec84e3192469a9095196248d350fd3bca5222353d0ca38c75330108b274fd4251d518459ef3526b1d8089712e51c6c40bdc7e93251a2c0f7352dd1641519409353ba767a890d21133549cfa5553a2328328c8724a1a67a7f5986522440487cf6523de5644a0f3507b4e9018e82e9ee7b2713a1567a8ec6516a1)
(br 88
(k 7 11 0x3ea7c1264a9521249523445294d4fa911193b92a99021e326d4c87d0839292d7d9fc4b5f6b74aaec1964a23b270fa49e1335809430fb352124c9353ec9dea1744c8f46d8c87aa3e929f4848fa6d62a8c3f92a4942d8fefb5084a4fa7f2ddea0b67723ca3a0c7da86329d)
(br 87
(k 7 9 0x95a549aa224a5114592311b299292d84a443c919252919289128e129d1212529ec3e56475074ad1912b9c91f247279ea6a7da784ebdc9143c918ea40a8c9e89a4ec864aa125a4ae3a0fea19e87f12a8d929351279486b91cf51d8092714793c7453e6a93c8dea13b2128e3299)
(k 7 12 0x45a343fd2346a643f9fa234485ea8ca05160fb494648ca864a1e4a38483da8444c1448dea21e7b8c9e5861e48ca8d329d0a12567294a66232798484aca51d7d87a96d16b706d8c81bcf33d46880a4a7aa3446c65463ec2dd133d49422c9990a3a475358782ca6a8d2de46f5146132f590c653abb)))))
(br 128
(br 142
(br 61
(k 6 11 0x2d67ebb27a5b8de1625a9a3434bc6c7e8cd598a12655e58822cfd355ad2c5d8a1264d15796626a99588aaa7a9916689464d14d56a5bcec3dd6afb)
(br 50
(k 6 12 0x4583ecd19da5d4a4d546bf0d122d46b7068ced2651916af146b11f64d586264a596d4616e52a2499135294b722cfd16b503c912b74a91f2254a0f29712e6d25562093369c422e6a9dbf532bb)
(k 7 11 0xa368ced3f2768dc9c26489132d19dbf4479e624d6151cd42769a9b5462256a1465f9b47926a8927e51b454a17e7f0b322d7eb526aa3508b528c51967351464b935449b5636d0c12c44fad4494d16096e9317e5a96ea32ce760fe5ba8c4496a2fcd12dd46b38d8632d4b10fa498c33c912a51a248c9727e9aafc6f36a644ca557757)))
(br 148
(br 72
(k 7 11 0x1071ee773d4d126a689f45d8c5519626d1a25f8bf9ad743de0e3dcee28da22bcb13e838aec62a8cb136d34578fb5885d2356a344b55bcf45d9625a8952368b5bb34236bb30d4a17f1b17e87a2d4646c52a2d6a22c952d55efd)
(br 61
(k 7 12 0x3dca32c47a9ee8d14b689739ad74589463dca3468a312eb136d340a3468aab34c8b72bd42264fb5885b095a3a4ea31f70f608990b63450e599f56b3d12a2256a2bcb5173a3a8d32fd045a25462ccb74a88dc9459ad542cd)
(br 50
(k 7 10 0x588975a95f3b0b14bbec25c875ab0c5299a57a4c314da50e362644c9b4d19da8c24b1fa9a7a264b5346764954d3342d43c9b54b6d16b3d9f87ea42a52d40f283529b47e99a9534686bb0cd5094d3f4cd52895132733dd5e21f3b50ca58b7475183f4cd52a249ea847ea656a8b)
(k 7 10 0xb114736a8c2e91b22d9aa109723c8b348cd44a94304b543845a859a3d48921ed151a34368369a2a3468345468d5a8b546cfb17e5199a5aa2d421ef351826d146d1528e416d822cd6a068b04b68d0c3369a2c55185a9a2970d160a4c224a12656ab302d9b5827b9a2a39d85099ab329a1322cd1ad12567aa38d836986a507744ad4574fd36a643f532950a3469324ab457757))))
(br 145
(br 93
(k 6 9 0x165465888f66c64a689992cfc3ea9a534f546ce420495264ca27eb748cf490899295ee11e3fa652a41c8f5895753d4735)
(k 7 12 0x19ab304d56b093051a62a8c6189ead4cd5994d1127a9a36d4f43d69f35519ac5896a2d55e46468b145b06d345823b0b10db193e9324656a315a26b5193f1fc4f8ce3fb3435abc5795d344f2a359cec4f52e46435d3c34676a7c94a7cf54627f194949fcf5671b08cac48cad51e5b986fb))
(k 7 10 0x4848dcf49fa4229f398dd343449ead63216a9916b19928b516ad116afd90cec4264a8f87ea664222c6096b3b8ccd43f64e1fa22c91a6cee4216266cfc4591a2d4a340cec3292299928689636d1a2910a3b692148bf4485234d9c8a126491254608a11fa99458a55d922bf09123d76b11762fe763f46515e84a443148d45a136da5a8e6b17))))
(br 146
(br 84
(br 89
(k 6 11 0x50d3b20e95a54b113b4ae5a1a2a54ec843450e49846da284a8c95468b1968954e8b12563b4b11a45887236a3509233fda24a843a843590ed12a88b2563b3d)
(k 7 10 0xb5102a3176b10bb7b9c4498bb4ed0e7b849cec91cf4d628c7baeca58b59e9ad1ed105d4586b4989123d4624c7ba2cdec510e7b85b974f7498f72567da1d860b59ea0496ada48a3b1b51a845d9211f6bb242a38d828d21529232d14636c74d695))
(br 93
(br 56
(k 7 12 0x59a5408720cdaf794a949084ac8f9aa9a499b45ac757e0da4756b3550dee5e5655459a9913f4ed3311b949f3431064a5093e52623c48a2d3240cd57e2929143c48d03336689fa3622c775a841ca4f9abcd5437b9353e6429d)
(k 7 10 0x29423ab39ea429911eb114a16e9d48859a75621fc8d1195f9b43691ab34cbd448962122b1264fe294994682767a8117e66a6446c814e97e52ac6327d0b318253e1283469220aa8ec648d4c840afc518837ba353ad10b2488cd4086d58836ac4f905d20d62592a246d7e993f93d3e43699a2736d2c9f2835b8d11517fa651a95))
(br 81
(br 141
(k 6 9 0x24e9ca527d53c9e99453e471908d1fcc52de965b49127ab6a0646d114f3e88b5b8369ac8b1f58a4a509264febf)
(k 7 11 0x4a67a18aa8cf4a8d0e0b1f139829f32713d938a7c5d064cc9ac9d7e1eb394d54387a2c20c654a62e47529878d14652945c599061f4832cd1a1f58b1f2d89498a4756f1f3d88d315192a3171671f35d2c20d62194954c83da74f7688b716e62afc5896ef51eed1ae94b48cbf2342cadc1a47d9e93d468831f53b1940868932589fc9696a60a340dab18c8915f88d252a568b14d73b))
(br 90
(k 7 11 0x23227b2b9aa7c17e8ca744fbdcaf9d93d3dcb77da0c4d54217e992849d4792b09acfe7a4fdeefb4fb0c4c857a444ea04fa1193aa7c4757e1359a991ee265191fe9ac245bca57e9d388a52529d6889ca329d0999aa4e26a888ee2e956333d0cd8c8bf3366b2950a2c9e94a2fd3a2c65fca41fc815fa75a20a1956323fcf41c51622d0e3fca5423fd3b1ac3891a9ea1c2527145afd32b3)
(br 87
(k 6 10 0x11b1166527628659a86967b14a4a9322cc1567a8b5082ccd1379ed3a284996691714a68ced072120a16f5d4a8b1415295acf6252930ba8b95c3c4187d20c6b4989522e82a223e8f746b151691)
(br 96
(k 5 8 0x2dcc309d96cfb0b6a15b83ddf63599c2fd19368f76896d4a930cd5290f2956e8b)
(br 102
(k 6 9 0xf738a4c3dcfe3dd294642a8fe9945a84b1038a2d3a4aadc2ae5b0b27f4e87f8483f9063ea75622530f2525b22c458f6949fd42b3)
(k 7 11 0x3896c7d9fd264648c9333b4184a4de3e5028b05b2e87f16dee9350afc41ac416e969d894c3df620ac523c05d94a457e711f246e523e57e9545adca1a362c434afe7641e962762dc95a76712d91b3fafc2d8591f4feb1ab83dca43dada49c648ca532b878693d4d129642b3))))))))
(br 74
(br 125
(k 7 11 0x24c4991623a9354b0449afc3f98ab10ce4a51d49811291a4a73174443d62e8791709d9ed1e372927b1d45adc2a4a1ade3a3f41fe473d22e94bd4b248d170b743e522a6228ecf494a3af55889d1626692b528a52c49d48d244493a58bd66abb)
(br 122
(k 7 11 0x21e2663ac12bc45d7e23afd60830676d15ba8c3f4af4c93b8bacc7e8994a4a35f91d4a52b5788d1124c91794bf566113171a3214741bd4b8bca56e8b0a52c63a4ae520f31d3e81c6867e96f1d43d164747f1fe8d1438e9594e5298fbf53216f2116f232867e841d0d6f1d1054a51a3fdfa5bc7da250d2d54535044bf4b796a6b49123a4969a1ca62ebb)
(br 149
(k 6 9 0x11d0935dccc9ea649a94a43d5e53d493891a24299cb53d47552242af2958a8b087a2c8ea4d825f8935788d0938eaa576d1)
(k 7 10 0xb3166fd16651aa4305322dda27b1598293d4c894a8da31b0fd4197e17efd3e8fd1fa24d52999e854cf4ac9232d15996905122f99ea72fd132aca72389521e56f1d68aec2527c9f6da1773345d3a0bb99a2f496682462f3502ed2317a4ca5fa22c7b46c0de5fa4516c511616e20d76918bd245f88da2d6e2428b578549a44ce5291d645ba4576d196894bf41f5661f576485174f4ce7b07))))
(br 164
(br 122
(k 7 13 0x5d9665ba74a53151614ac561894a949d68c8430d3a528cd4496214a51a2cc37fc644ecfa6884ad3b0934566618b12ddf614a4cc8f55ca34ec6461a1268a3468add772313b4e9867d8242732256e9d2951617e58a943f51e20a6f2fd16415069d5d9354a53326a103439989194d2ca9a6620e86bb4ed4717)
(br 140
(br 158
(k 7 12 0x3f450a1cea28454966d1469575a899a2cc32d437a76d14ed6408da7986235a2a35088d129619a3571860bab368bfd522668b166c320e7ebed3a0d641a8c970a345a2425e365785d45a8444a469d5a9a47d96a3ec34ad542cd0a790ec15195e2bc5190ec150821e9ea358851a356649c17f4f8dbcc46d4628cc7231464b88d45a1c1cacd6a2467ca8c20d46c513b1668b1edf27fbf53a7d)
(br 126
(k 6 11 0x89314bf4e85fa74a35a9526916a2758a07554bcda359044a8d824cc894a56a0f62ccde49ca4ff4e9f4275293e94b4483ea8cc30a596d4690a2c7fa0d8aa50a53fcf94a512cd)
(br 150
(k 6 11 0x2c4fb34422c4191635d2e2e116891ff1f848a908b52d1b34a84896196d069509eda2a30c37f88b8bc843ec224b12d90745d3a83b6a5733)
(k 7 11 0xb52c444884a250e8d07d58850916b51ff1b1875717645ccd7e112a54245da363d98a7d51a7427562508e22135716b1b21245ccd12cd084ce527518848a5629b45198a7d5881c54a9d908518fb2da743eac438a4e45a259a3fc48d6a346433b18668a12458f727b282b347b783dac4cd9fa4eb50fa4e9a2274a511b26d64519627d142cd5ad5e534d))))
(br 104
(k 7 13 0x16e2bcf62a4d6930fa25b054a47ca534b3d844c16362fcd6a308d5189ea34fd5a93d1c4fd4e93d54acc1fa975a8fd4e87f9233d54aec8d807b24d7743389529d909fa27445d235494a48d3b6d1ec5f84191a9d5da465b0704e9c4a90af4894ac5908a94867a09a4491e598d6a93e42ed1f239688d3160b2b0f751cde4b53d91894afe2efb)
(br 98
(k 5 8 0x28c7b46c2fd09498af2fc5492252c8516242a5242a961cac9e9ee5887ec4445c5d7efb)
(k 7 10 0x234a9152358a92d56641c1c5d8b33e85496f291fa5bc156b1f054ca5358d8b12a622fb1663d859ad63646c4a56a7b16a252b53d921237354b53d48a2e0e0715fa4cb31292a566b50bf4896a26acd4f622275272a6428b2229a87d274e24694b4f496a7a4ec8552c395822e531b17e96a6b1705f96a7f2dca99ec45f6a1)))))
(br 65
(br 140
(br 182
(br 88
(k 5 8 0x8ba123e9f65b2123349d308faa327a274b24f502334a19aad452897448fa6d)
(br 90
(k 6 10 0x66a3b3b02953aa38eccc11636a248109da3acad151ce49d88b99a7f291024494221245a24a15188905b9d916715f845a259b3509d22d121f4695088d11a509a5a222c9d13a453ed033d)
(k 7 11 0x409161f4d146a8c5d899aecde2bc79304fa1b47920466a251619ac17d8bf28da2a50d1608b71f445a35464d4b32bd9aa10811f48b266a3a469db45465793b1eccd11722c7d3469645c52b4676a35984a4ff68a1c409a2a321e99b3576154811028b27e24c8199aec99933388a525a5568ced7e9d)))
(br 200
(br 127
(k 6 9 0x13a5a9474b16a8b157529462949d90aec518a32745193a813e8bb146b34c859a645da94b74589d6894d26b6506945cf56b3b)
(br 61
(k 6 12 0x15312d7c8b53465214f3e96b3d28ecd9adac608688fa6716cb14e909345463455e4756b4b0975abec3f54d474aba0f3d5a84bac44bad5f64845196a87cf5a20fa9d2ec33a8c4f56a58a5c68abe9f3b)
(k 7 10 0x59642a521eb12126897651d160f34f9da8c9a93b53e7ab50fd4f9214e8d15283351da3a7b3b5a835d2c84d1c1f68f3b5193c9aa7a4f44b99a60946991657ea9a2067ab529a9eb46760aa7e902992d49eb457757)))
(k 7 11 0x4e982a3081609627d0a528d8258a643049d51b444b9462dad448e9e4f4cd2469d5a8b52469d68aec2c4589f4995196a276b52dd1625a9cd4d230b7458fd0fb3d4089d68ced76ff26a2d4d19d868ceeea5352d204969b47dcd5621625da6451b442765b6095e4e8aab59e86d27eb5668b5346427b)))
(br 122
(br 182
(k 6 9 0x2131f1f64d6132326b170bb8b87ea86a52dd162dcb17d89c8f69d295a31d0b12ee128b916274b72c5f64f5a329)
(k 7 11 0x949297dd542c4a3a8a6a919353f63a316434f1353463a16ed14d646266433d20a94a6a09184adc8b932fda58b7272fd133355dc7c23a7d2468e8fd90a651717e1e48eb0546d19d88e8b790ced1647c82a6b1727a3dd3d9ac8c4d46d3f63e68ca415e9126471a18a55b853d1668a65fb215d8cd2c5f77f))
(k 6 9 0xb32edfa99252b50b53da84272611f509519093db142ed32459295a8cd4843d9173d509210fd5995e2bd6e2647ea75772d68c1c88a468e87f26ab52dd4212929f2d4f52eb16292327b29475a2fb)))
(br 56
(br 182
(k 7 11 0x274897a89d3ec54cada31d12b2fd8a425eb3505fad6561421b54abf6283de86fb0b57b8af82cada2294af0bb22d7e9d7aca495a7616e9322e66142c11297eaa4a6a6a344a994ad50e1a226ac34b844cd576a511d9993f9488f27ca1176972528b9aad424e522cc8b0ab96da2939d8932521bc932de3a8b9989f2ecb310799a2caba1e4ae66939aa757e3e4449334ecd59b19)
(k 6 9 0x9099b070bf9aa3e17f352ab297db148f93347e42266fb8eb443ee3a2ee4215e7b3ec57a2c1b54a5553abb94bd4498b5459761167dccc0b69d498a524d77573fd7e23c930b59a8b799a2d9b19))
(br 140
(k 7 10 0x14a50b045ba7468aa49aad49a967a3a6616a3cda3591e7679da8c28c4994645a74b59d8a32ec8b99afc95a5a2ae3ee8ea116a899a8b728cbb28e9aa2e66cd08d1f54611ad12249f5a8c12bc68a8c28c5b8dad4a3a6687a2cfb50859a3428e367d916a11946191689548892048db0d330408f73b59b44a3bed3b3d)
(k 7 10 0x1869d11651ad422d6a0cf2b61aa48d8c322c8d13d61aa6562fc5fa4c54b0df6a11ee22d7e8f824d533d049a7652bf7db148e836c74f24744ae3a9ada5120f22ed123ed431d9c84e96428caf2ca4461a24618b77da8652f517e2fd2d838519772310f5091d54bee7a2528eaa656d1)))))))))
(br 128
(br 145
(br 93
(br 91
(k 6 8 0x9d1224eac48fa8c4ec845199a8e8b128c4ce0ecda68a326c4da767a811214d946d12ba27494b364a8e87dd7e7a95)
(br 55
(k 6 9 0x23c9b66a7b7f14d9ca829ed9c13b29266ae276a655dee66c7c90a8209b6591eb19a812263589214ed3440a667b4f)
(k 7 12 0x14d3354a4c9fc4d91a26d9aaf135a7a8c9f9351f4d1a791f1259ad5c62a333f9497f1a25a8792bd3e7614a2cc814e92b250955893b0913d4853ad107d4752e2c53a9ead6be24a0af7bc7ec223e9e2bb5f53e7b351ee12b5f9ea3451a4253e7b194c9ec2949914d2669ea33f8a7a8d1ec3)))
(br 77
(br 143
(k 6 10 0x16f390af304b52654628562182992d5ef3513a4feba2755d2728bdb6962756d12960d75ee282c92db2966c942d66a3a857a54f72c4a34c860ccd414fde71d)
(br 123
(k 6 8 0xb524a5ab0c6093f5aa3c4e9823ed625253d5a9bc425620f236ac58213f928633ce6b092656a9f09f1be6e24a9ebcebeaf)
(k 7 12 0x19d4f1468f0b1368488da3eac56a0b59f9cd9a63a7c2d67e1474d4f490b366e16ab1334a34869eaf2ae2d54f4b8c11a2b5478b54f866c5c4ea7a66cdc484f24ed3d68d3d5e6b18228ccd5a9625b87dd7c3049d5896b4f3793f1095896acd27e2c46b39b04c74fccc62909668b127cfa4c8cd378a149428d21a7c753d0b23695e84b356a29e90a94b50a5a7a8d867f)))
(br 101
(k 7 10 0x9d09ea5d6a13a9116a90a655e6b27a23e8789eb0cfe9d5988d4844847f4ccf55e7903fa749f59848a7d6e0409fe7aa157b34a68a3a9eaf4c87f61a8c274a32dcfe0f6a113549cc6910ee9d0fa465353ba655e28c9d28ec72051e23c3ee8ea7d34a6a829e9d4a79092bebe630faf31273e8da4ea653eb1)
(br 125
(k 5 8 0xc747a7cb71eec309ed1d3e26a8c8c14693562a7c6296a619fe9ea3)
(br 141
(k 6 9 0x5a9aca7abcc303b3f8265825a98a9f24e8c98aaf35a8c16d3e1467b578cd2945b53d33632af359254f4feb3)
(k 7 13 0xb535a7caf11ec313e57847c8f27d8257a0d1a3f87b62830c64a7d1a30cfe4d58b4f47cd6a303da363e27c1ee32af3588babe9f3ccc32527996c948b54260e7b3facc1826b5a8b557862a1e2347f0f6c5a7a0c3147fa784c96ac14f89ad3c3eb15193455e6b51816d3e1ed5e571322bc90946794f9ac2b87916d3e5b8b53d9fd673b))))))
(br 121
(br 89
(br 143
(k 3 5 0x3f652a0c6c5899acb)
(br 63
(k 6 9 0x41d1d46ca3a864e535a5c5c1a237a76424fe3a4a5494dc689873d8dd5c52e4a2134b8b94b5649ba8f3d2fe3627ea1a041e52a932c63b4113619b09448fd4f5254851d68921276a5c960e7b)
(k 7 11 0x8713a6f0892d9969f2869d8fd2d67e27caf236bf19a4e9be821bcaf3d82bd17274dc3f6973fc195c27b190ab213795f472962ae9d2d4c124ea325d3e11b426aea0cdd3b5f9ac31e4a3449f2bcbf8c8d125c7ecfe3a26e9da4f253464293)))
(br 96
(k 7 11 0x13e6d15ea7a8e731b0bf09f52926a39bc6428d4d9ba662be7647c4aabca5a36bf94bf4619164f9332c9a22fc4f9746f51e373d08728c27666bf8c853e96a3136bf8b8369429b8fcd45894a26d0a4d46f44868d342fd4224d354493f47d365b0bf4f8d1529c47225c4ed7e9317e8fa8c4193d4d44ccecd69f068a949924d7e4d53d27a5b4f93d37a6eae1a33f0df4f47cf71d)
(br 82
(k 7 10 0x33466d453916a5f99b3b17e66a972917e3dc8d18a6197e9d83cd452e529aa362fe3e16a6526cbf908c32fe32fd0c31ac61a2c66a6e2e1a3291a25fc963626caf344c3276bf908a331c52cd6c311b9ba76bf8cd3410665578d15a94b63852cd653d373361835937332364dcfc68ced7f1d)
(k 7 10 0xb12368cad42bcb5908bf8dbf499a771d11746d122328da2e89508a79ed5e06d4d9378cc244f8fe23cf67d58d3419a9b588fd578cd27c7eafc9a9929b5acfc4d921296324bf4e89b66c946697f3d5891717e15481a5c943de6a5f9969131c8bc855e1033b24f410bf185274e8b6bdd1b35232909194f91940cf56b07))))
(br 139
(br 72
(k 7 11 0xbb1763f56e1766f1134e99ab7a68bf2c66a892da17e68a74cd9285d9869d9a836ca5357e8275f68d8d6a30895ba2c225463597ec329e5f93544aee9aa505f89b66ca6da17f297e8459362dd77294869a2dc41aec9b4ec5bd064a30c5faee6b07)
(br 160
(k 7 11 0x4dad42d44ddfacd4dadc5baec28d92146cd1465da669d5bd342d51613ab113a7eafd3616e8313abf5dc1c24b07096a3a58fd1fc5fb0e364d46f5d89f324b79dacc524669fa953c89dacc8b16a2757e668cd58a6c3f916c30c2a3648c32eca69fb391fab54c8458a34ecd45fa9e1fe871d2d246eda13fa4ca535babf4668a322e6617f495dd3512a5)
(br 50
(br 82
(k 6 9 0x27f254a464a52cd3f49da66bb89b2ee7e31ccd28c28d063797ebba8c7464971147517e84d976b12fca3b6cd431d366185bb351615c44ccc5f95e1e53e6b0da7f518bcd3ca7ce440a25774d)
(k 7 9 0x136b52ec2dd3616e9b5a93519ab75d82dd36cd1925f96ea30b758aee9a890bb99a42948b109db2536cd9285ba6cc7116af2ee9a18e9b22c58aee6b0724a4a5fa193251377eca6ba11651d1d332ee9a2fcb12967ea9aa316251aee6ac1))
(br 182
(k 7 11 0x4dad4458b50dab14dc1c4091a16f3b508a126d62b311b598c34593e2fcb1335364ec46d3546892662ecbf0bfa8cce3a464c9928b513f5d8bf8da26520da68d36722fc57a8e6aa513e27c2d57e5899a9b16ea3448588c91bc8166a6e0e28c204714fad46694627cb73fa844f946b1598409a2344a8afe671d2d2a1a7f251467e8bba6ce45f889668da2fca368ca45fcd54a39)
(k 6 11 0x8b1169f28e6690a72fd2535d2ba66c940a547bf57e23d622cc3691ac151cd42fea24ed661162ed1e4dccd3b16335608bb26c4da7e7f1d)))))
(br 142
(br 91
(k 7 11 0x4ed33141afa76b312699b043a8fb11252a2c274feb334445a367da5652182529128b182b53445289f60bee774725232d664a53360c7c999762c4bf1764d8f695848791facd0fd4eafc3d9129545895295a2334bf26c44aed6b3f)
(br 97
(k 6 9 0x53c23c7f94a6b471360c9a7a6ccb4b8894647ed349b5289f14b359768f26d83331125092932489528bf59859cf58327)
(br 79
(k 7 10 0xa313552933a6a7eb114a26e7eb523628d1b26a99a7a9bab84ccd4f6c105a9ed6665a9a2c4b524e9eb04ea1464589ac64fd3db048d8a365acd33470b58c88912e51a6422ed251aae9fc657e22cfb1fa9a92a994658227f25182599127a9365fd543f546459362c4fe28c9722caf534c135d3d933b)
(k 6 8 0x8fa8c7d932b106f4592e638feb306542463966993d8a3458fd28d4b5eda2af07bb051e49c93b44f757969146abbdd7e233570b18c97f6916657bf67f3b))))
(br 97
(k 7 11 0x9ea0e7921cf726e83c845a82dd134d41d3b1316e16e9d598a3485135289d2cca6a950916652c4ebe7f26e93a128385ba322dca5afd34afc1e268f0b34e9072ecb72cd0e0da44a942327ea4c7fa5accf253468912a5305470f16a244a52d5fa122a3294b53681335ba251636d34283274cd1707236a5acd3abf)
(br 91
(k 7 12 0x13abb32c5d9bc244895d9476589d28c9b9dad493a1efb1821468d2959a24c7b2d66f4eacca39338982760ebf4fe362cc1c53ac10536be9d89a1e89ae817e9d83a441bd3a892c827ab583a4483a74a590a2c928b3ae88b3ee7a0de4fe1245d9445a259a2368b3edfa950959e91325487a8d1ad1)
(k 7 11 0xc91074fd36b5232688d18786d34536c121e50cfd26cba21f079a826edb3f2ab0f52aec4fcfe1fa9aaec7f87acc46e7e16a9b13b3583afc588c71a27f5989eb443f4de8b578a30feb31a28cabe967d8af43c1a2c147a1e2aec13dd7e17e8b3455f692333f0da49499a1f6d4e82447f4eafe7a1773d7ec1e7693)))))))
(br 123
(br 146
(br 145
(br 77
(br 175
(k 7 11 0x28c639825a82da8d86770516199c318639325a9a2570c563902244b5688dcf6af1023145898e990b2b53d8812944cad43a8abbd47128aa5867f0b51c8ea5885718e63838a9334b5798cd0dac10ea62b1c4266e38ad4f69f0c3304bb33884cdcfb3d854b14b5798c530cc12d60e6f)
(k 7 12 0x2bc31b143fad45793f296af1feee7b30c3d9e65a8c32d4fe16121254db56b3f4786096b4b8f8b3bcd5e5726e20f4b1824d4ee5b51b578f9bc1b454d5d821c4992a56a152c321254932b53f854b1cb53a80db694c84184a92cd58836b04a6aa58a9f16d292a6b145198f51b385a9454d2730526a536a2994eeaeff))
(k 6 9 0x62862bed069f2bc7d8a535b0cb381fea9608ad3458b3b358618ad14ac54fd7df6a30f63fd460a8a66ae9dbfd0655c6f11a28c37ab58a2049954bfd1ebb))
(br 127
(br 124
(k 6 9 0x13626d5ac713626d5251b141ad46134468fac51469d4db0422c9baf89b32e6ec31161473b9a98a31c9d276a34dafc26457d1b418f94d958839f8ad26c5b18a8318a4dafe76bb)
(k 7 11 0x68a7437a6ead13750d5a84ad46289b5a9862264d9066d5dcfc13ac306f4daee7213b350a35f9775117657d4d18f5126a6d32137371165d9366f07aced768354a945f9352a48d959861dd3718a5b18abf51847afcc51a28d10e47aa45fa8d76234468fa1c63b5111a2a63a132a32d49b8dea9a69348e85a66aa0a1d3b3eac41bd1a4ed4d3eb149ca9221d052674d84a7536c1))
(br 121
(br 82
(k 6 11 0x619695f99a4ea64a918a4ebe4314bfb49f33b0a916c5795271a8c74106c50fe418c337b45534d29aa18c725633536bfa8a9729)
(k 7 10 0xc51a2b50fab10792870940929424a7a867937ab41b536629862757e20c8b26c7b5acfc4d8cba589aded4b1533b419091e52918663996a929ea5abcaf94b53e6a22e4eb53789d9ac958819da6d7f071361bca3629963158e196c70dec529ea594b4f9375054f52cdec354893a569da96c55785093b35146c512b4ed5e51a6d7ef9))
(br 97
(k 7 9 0x1524a55a4d89b46d2cfb1367dafc4fc9fa5888cfdf64d4b51f2a35fdac2fd2630507378a5c4d4a4fcc18284ea52a513e4db044dcfe3a17e50cd42b4fe4f8a35fa045091349d3a2ec9b116cb549bc6293a2768294a95f35f)
(k 7 13 0x31c47aec47b0434507418c1afabc1b60e19aae9a236a7e83ca54a07d9a98c3e8f236a6c4d652716082666a577cafc3f8a35a88f09b47a8d82294c115256be58e53d3f57d76870bf3167e1e4a95289327a1b56262a6c9a91a5498aa3608792a60e2b452b0428c9d9a936bf1163eb15f29f)))))
(br 122
(br 145
(k 7 12 0xc513e103095786f0de5b1355253d379246d608fb0c64e549828eb090535227b57b458a9b2767d8fb2a47fa6d823444fbed8aa304aa65099a84eb458a23e9ea6454b45fe2a47120cafd24debb051aa67a28c518814dab4a6a524a6ae0ea9b7faa69227ca30812a4fe378a94fa6e6ec3)
(k 7 10 0x2950790a3e82854b051f0c7b5cae3a93236848998a97db051f0c93892b2b8ea7c53d394f5378d937948a907f549c453d52cb8eb0c0c3a4d365a264c18f8ad314a926a5498aa5908304c6304bb32d33350c1379162ecc14c9869b11632d3225ccb1973d61aa63aff))
(br 98
(k 7 11 0x9b32e56ff29a344c3919f21234fbecc388cf4999f684883c264606f4dccd097f9860a33ec7d0979cd48493b7d93761841d1f3db44c33ee4605fd269ac3425fe247091a31f0579ec8b3892a65c1de72d1214587fab4af6889ca93238481ed36519fe28de6d10a391c263f05)
(br 104
(k 7 14 0xbb2b5130a3526469585795a46d53498387f24eaf08b548a9294fe5fb0e27291e62a65630cff89c8448e3e1829309d2a4dec3898799fe9748e433d1260295165d8f75fa6c4d07619f20f6bb30e4630c50d6d52936bf79cb424e4e16af348c90a7aff4d8bf146c12d4ff13d0f679aaf514dc8e3f05)
(br 158
(br 86
(k 6 9 0x668995aa7ccb06f4593ec307b5797e44d86204f93ccff659fc8992a17d13618f33e5968d18630e6e4a840bccff65a6c498b57f923378f9658ff5b42527c9be269106f89c7586a9)
(br 74
(k 5 7 0x1071f2cd15e518f33f84cbccff4dafc579521f4fb51b04578a34688748cff4d8993ed52bb)
(k 7 12 0x1131f29d11d4093ec112218d46bb25222c8e92e3ec7d47546639a865bcc45b0e4e30cbb0f365a5c89a8d1a4dad48e9f61226f3ed763fd6a10f1122294c4c08b0df29a6ad29fd7e271d61aa43d890be5076583f9ec9f1e691a6c83b2d6a3ccff27c79cfc4f9e7070994d8ff45be57e26c16df2632667d96a9f09f7daa58209a146a92fbec1be0ecb24e1f26f1f2ff54c4d86a1)))
(br 164
(k 7 12 0x16a7d98723949f448cc394a74cd0bf459f644d0761cb44596a61c1448d621f509468fb17e5dbe491c253a23691aecaf6687cbfc7dc8c588af37916f396848eba7d22c91c260a9507b1bcc39182ba6fafb0e264cd1318699a9e9190a122469b1fe79a2c439fe79a470916b79a52918ff89b0e5a2469b1235a92384c7e0aad)
(k 5 8 0x266f989d344466644e9a26c2ece24252b1f91cb409b91a547fb2e568f8931be271d)))))))
(br 98
(br 158
(br 97
(br 84
(k 5 8 0x8891b4bbfc3f8be37adaacbe46592d5186b2b4a3a6c8c1d4933f841eae32cd6226275f43cdf29)
(k 7 12 0x11124c10289a6a0e22c8124df227c811027b1e682a533f0931be53071024fc8c204931023d96cfaf956844ca444c1417cff2320af95ba741e47f9ec8da322765289a689f34646284891128b0fa569e4b6a6e9284f9f46989a75f2a327e3e4977f96d2b44a5a240a74be1233e4f2ad20e9120e7ca764a224f91bca320a7c834912f937a7626bb))
(br 121
(k 6 8 0xf91f29f32c7cafc344b15f88b4fb049287d163250f6d19191947df20ac9eda31f60a8c4d83dc650648d964587b246a314f47e4683a464aaf)
(br 127
(k 6 9 0x5a451976f912e24692a6c7cb2d52204a95d9bc464f94e9625343cc8cf95184653a815d9f42327cab456a5ca94d93f1524853b4d15a5493b233e576d1)
(br 145
(k 7 12 0x12a9b12abb0f25db2c359366584eb2d6e12a790a93cb2cbb37ccc4e97651905488274a93fdb4579294ea44b69294882adb49154b2ca7aecde0f6af09d3daeca312251a7cfb2512e5189b2ecde1fd6e1835f53d3f4fbec47c8fabc2455a4853abb23e1ac5747d5ea33d857a3e9b12a4d8ad48aec878f58fa8d6ed1)
(br 91
(k 7 11 0x41c13b074abec1653f4882ca460e2fd0f5751260a2c1375743c34a8d82d120e608c145a4a21ec17dc4460844d235f534c19293f224b4ab294b05a305226469294e8d121efb47cae8aa4ec96da416b2f9)
(k 7 10 0x485f3130915791f518c11831382895c7c28d5f137cb4489946fb23287a9a1a2af146938a3252d1abafd0f60925838fb23d0f11668abc2bafdf33b2be146fb6083ed52454860e2c497182591168982882a2c49d46fb055458a37d89d28caf3ecedf29f))))))
(br 148
(br 97
(br 95
(k 6 8 0x3ca941174d4b446e9a6d89a245094a9711e3f86f23891398b71bd121bc2c8e293689352dc4ae0e931f2839bd169d)
(k 7 11 0x12b43c324fe08935a2cde0de649b5264846891e11e9122517135292141444c4c1c48982a2d6e9d0a4a4b3f8289309ca4e1e9d29626bb21e4dd253f8cb1fd0f9090f19683a1e8b1a2568a5449fe26a914b899477da6e3ec7d99737494569a22951313af865c652544ca599737478a589329452d1689a6c4e1ea3))
(br 91
(br 104
(k 6 9 0x73116a511f4a86d5fa6c9690f48489a455aaf1214d92d4a8712269156aec47c2773792a3e6dae82257e6da691f1234d26e8fb048fc8e5aa3)
(k 7 10 0xb690796a546d0daad08329658a4c44a8e1e26c4e98248a4d7efb13309192c7d362848d2449565925485135d9bc3e50720e4da3484ab4898ee41a94f228c9510f38a744e4f2a5608ad3f421f13414de266695fa745b61e5fa8d121ea48513569ec828bf7d89d89a247a912a529a4e8595fa42063aacb4fd4ac1d228b))
(br 121
(k 6 9 0x6f54a0a58a6c2b43eac51ec701fd5b37928d18fa8c22c9b28e2e51ca3c1e1241ca5a44c728e4aaf14a182a54d848c944eb4436c25262773747d46bf)
(br 73
(k 7 9 0x11944d0720f250fe28d07878ad41d5e1f2a341d7e8b0fe8784ec1ca35fbec7ca7e25abf83b446385f5d8bb378a3226af4592d3d456d5489a0e41d135d86f18e8f2be576d84882a26bb2261ed0790abc8f857d3626a36883da8df747)
(k 7 10 0x2ecaf28c32d5a2757647d4623e9ba8cc757c24fb136518a35d892a452123ea357b442bc92c1cabc7d3612ead2a42349192abd9624b055d9bc484bf4586b50d1346c48cfefb5191f23caf2fd3611f51a42107b6a257ea55d860a0e5fa2c529f260a4683a6c2fd1352aecdf17)))))
(br 143
(br 139
(k 6 10 0x9ca4af948c92a6a969535f8f94b60a41c3ebe64241c338deb7a593930492a72f948d469b09126ca1a343e5495fa94a3318c111af9226524f990a94de4b441c4c5265b054856ebb)
(br 121
(k 5 8 0x41451cd428eb33304fd37233e60a5fc944153648d46d1)
(k 7 10 0x2129f05698e4ab70d14953624a5ddc451cd4c61093da8c9b17642525519d58248490c945f947357cbfc495362b32d4952a4252532d6214932e1268cb427d5b2551812a51d26132d2ba26ca3a5c94eb230b713e7f8a5a8d6ec117652d4628d9652d3f5bc8c2b2c15b84d9467b91b465a16e7fb0450d6ef906895b495d996345374fc64d441e4b12744e96e51a465b494dc8e4b05)))
(br 153
(br 121
(k 5 9 0x96c1c32c9b918b1136bf83c944782248352a3c549829f5192d588a32749ab057f19)
(br 139
(k 6 8 0xf94b44ecd4c4a929a9552c3358ca42f511625b615552a26c8b1165dafedb072ba17646546f917645c1eaa5ad3914645c869b13)
(br 127
(k 6 9 0x111084b057f2512d13b41b24a69e4f9928a513a51c8deb210f909f51d36424ec346762b4d12fe9abb92861d365b13)
(k 7 12 0x2c4bf8ca264b60e92cec96a26908a332ebe4fcc141e769f12a5195a4fc5fb05079688ca92c17eadc90a265fb0ca6a761d54d10792a424644eab50789ced3e49492a8c65c84af8a928c9da6c4d8618c90d356ef9051a76328389ac644ec85ea0cba7bd50796827d962c5362dc9f51d7c4fcee4a163254869b23))))
(br 163
(br 150
(k 6 9 0x48479b44c30bb8283dabde70927e918952c44fa8e2efb2468b9175892390831d770912290a2cd182bd42bd06658c75888494ac114b3cc61bfd4b4d51852d3643192423cd9645c798bb8bdb52b07)
(br 154
(k 4 5 0x8b9378ca8c7da1228e2eb1116ae98641e2f21)
(k 7 12 0x95bf409f8dc15ea11256c1627391134e428da337227557e857cdccb1fe34868c8cf3ac9173ec186ff9bd2c2d9069bbcd4aa31f614aa38bac43ed3e2a49d28cd17f94b22c45c9e2f13a6c6422dea4ed174153a22c68abca541c459868bbe5fa4148ba9413a1bd22bb7ac8cf9ae87d1fe8ba94458ff688a58ba0ccb41c4ecbb2969da2e2f1313e5787b7fa2630c8b65cae9b21)))
(br 130
(k 5 10 0x46c68a2f2d0bb9f87f879a79a2a32bc3b95a2046d4d9fcbb9198325)
(br 146
(k 7 11 0x3fd231764dc5c1e4fe27c7f2bcd62a4af31de622c9b0ae5b4fe7915257907639ae2f4b0f345cff0618af778bd2d4a6089b0cba7936569fca79fe6b2ee46a30936389f28c79a4c548de9b36891a8d5a45cff2bc4793e49b1c499233febaa33eac49695a0d65dc6428d4ac91476d8b9074fcb6d35354ade631c64a74bb08d9f5365db05febf)
(k 7 12 0x257112468b88bd860e16309959eb350c320efb889073ee4611ba5a9a2ed82f52da4ac1e2f2d1964994d8787f9ac936389b906a57e93b041a962e7fcb43f54dc188ba951148ca6bfcd63ccff49cdd4622f4d0838bcb5624b48325a204f945cd1a6cdd7f19))))))))
(br 93
(br 158
(br 127
(br 124
(k 6 8 0xc34495255d0f56843d1aad1fa9d68db44a895344b612d37ab5969a845a54d17ea440de9d4488b4a919568892b532cd)
(br 89
(k 7 11 0x2c4568fd9c89b5889d68964589a2690d14686f4d9e41651f1bd1a255369a83dcac37c6d1f7ea24419961f49d0873cab64a21c43a056a26c49ab43da75a31916a68926534de079abb44b50ad8d9bd0ea90ae32d1337895346a29a8afc95361e4930d13488d7aa1c7a9bd521f4f544dfa58d6b55cb387da7c951308b8e91256b2e3299)
(br 145
(k 6 9 0x4d96ead0b582a24518a35ac642349b3e890a6d329520a2d6325b92123d1b1123cadd36d10c3348de3a90215a6b254a34c895344379a261bd451c64a24745ac6d4d50512a9)
(k 7 9 0x56d24f50b5408b568c64465325b440c655a2b446a75a23442d50246da3194b8cb0be65c6c4accb54c745b8931bd527ec4c17ccb8d89d2a48b89c65134d2264c9629aa3226c58bd4689625ac652e4ad1944c4a8b7418a989a2d133f))))
(br 145
(k 7 12 0x1467d2d44aa644c96a7f15a164893e8954c8895a91f68a3490a4a4c91f6891f4fd6b1905a9464ea6a8f468ad3f94f122689035f29eafc953615a449fd52c31215488dad5218c9534ac54d9e1e4cc469327b0b3af854ad6c6cb8f88cd34b49f216a9d8c8915485ac653325a79bc57a0e344fb41ebe0b51bd975f87a7e266952826f13ab53463eb7)
(br 91
(k 7 13 0x58bd487ab4d12368e8409531d87a24619a21292cab56a1866896a87907294445ac75133f0a97a8fb23a8122c8eaa5122528ea2451a0a8d68899cfc8ea530f12968c7d2ac1112908b1274b50f257d22ad106892c8b53d4879f6ad16a619f68954887a2cfb4a846a243ecb5afab623072b243eda15e90d1c90d7c27521a39be26099a75122836d19610e2691569bc256b248b463ef9)
(br 97
(k 6 9 0x28d12b52b4689358ca745693f43d12a929e9fd247da1e4febf2525257c4e9f26f8c9fa0dead0fe878f937a255313)
(k 7 10 0x232898b524a7f83d7c9284b907073e6234f13515b197c89ad5c929fcb583afc94a324650220c958889d232832566b0f256418f94a854b054d3e6261253fd7c88a4a8cafc94a670f8392144c8c83fa0d2a89a6490a0e234a98fa274123a8c85f0fe831f26f89848be63ed120e9fbee8e93)))))
(br 143
(br 145
(k 7 10 0x8ea92ad23b190b7a0bd44b55a8c9eaa304cc7632255a20d14aaddeb5907a9fc9b1eaa3318b31ea4ca0ccb2327aa9292919495969b378ad464a0bd4a4a53255bb344b51a5b87b2de7e2b437a6c1f5092d55a2cda28d15a68ade9305)
(br 139
(k 7 11 0x838c1146f941c662d84e96a8d2327aa0b6b1827c890bd52552d4d0612125d0c4fc97075fa1c5f8bf1028344858a0cbf838a324a813fdf2242830f9a1a0e1e546bf5298c438ee4d9073f8fd41483a7f25464a19829fbd506b70bf484e27a95a50d664cca4bf5821a2fd243252829ca66671a256addf26f)
(br 127
(k 7 10 0x1212fc18e721f6935f1ea26c832fe4a990953d9354388ea5b4711b411ea92cd53282acc378f6152931ea96a4aa33a9094644abd4d117f254391317f254c94182b042b6121949b0dead2fe4a27313689352829ac9532f9)
(k 7 10 0x1051667c9527a9bc8983fa55ea8ca648ea0a8381fe0aad7cc2417e5a8e8a33f5f21668d3f60ad127e304ea224ad0cd9688925a92a54c75f0ad378ad84a4a2b5a2877c8f93d45689566c94568957ac2456ad490a265195a4ab4652283251435052ad1048c255a122ad9292d505a2f92120b69543da25acfe0ab7))))
(br 148
(br 140
(k 7 12 0xab96a92996b1196cd26696c4c899962274d5a889a248999ab5838998e2898b856ac42b49936b36468f2bc5695743852cce2ebf058d466621c7111d274cdaaa0d139dc3c4e8ad5f99a0bf929066d58847c9436a0c23c9936b36461b45690e8bafc41b35120ad43afc928b7a6a3ab123a2664a9ab356b3f)
(br 146
(k 7 10 0x82d7cbf2be5fc1c5b5359fa1c44e1e26e7ec321e4d495db67e1fc2560a8daf84693705618df232722a2a54e6a616a9b15a46d355aafc4db367e15a5aafc5f98c6f06f5693f2d57ea5a1c5c87a7e44ce24d866a560e27ecd0b24aac4a97a9232670705b11cb5af89b91cfc1659a89c3d5a0912d67f052be87c4da2b7)
(br 122
(k 6 10 0x292a19fc8f2bc3455eafa5723123b6a861871ba4cfc2cca51f647abe9fa24b3abf23a48a527e89a1c5c5b9862bcb730e421434abec838b83fd7caf9182ec5d7f07)
(k 7 13 0x11341d2327e8987eade0e8b1fa20d232feda89c5c4fc4394abf8b96efb21e43cbf7d88945c499c4424b68798630cde49aa4af95f37a1eb78985f8c71730c8997e931f687ade0e0c32d60b3f22e57d6e57e4645cc396c1c45cde5f95757483cb6bf13a4ab42de8e2db17a485fa3b17a1891d24959585bc84bf12a9097f2d838c3109af8de57d1c15f47a18c153507afa4c37a1e2449557ade26d1))))
(br 168
(br 146
(br 130
(k 4 9 0x50c1a44916c6d266d287cfc1fe9b2de7f23)
(k 7 12 0x21d3a8e8b3294faff0de87a7f170da47831a6c993e92a1ecb71bd5b2314125458cfdfe0de87d3d438b88d294689a48115268d044d8ca68a643684d98cfa1bd5ab10a30ea4ca343f9464d98dfe23a694256e9591d9c2648e132b30c6c10c7378a331a969e4647929e99256b312b4cd36c17fafc08763cad331073f2321c57e997f87112a632324a95a53c6f3fce299918a3464639e4238bf1be9e91a662ecd))
(br 140
(k 6 10 0x2474d17f3b13f7ca767fa1c548f9668d121d173fd7e7122e334bf7e8ff1ff1796d2499933a393353cd19d81b63a1965ab116d44afe2e0f98bcb5fe0cd9fd3646832660df4f91909265fecb)
(k 7 10 0x11142491a2f072464b5358bbec969238e845e932d838389531d95ab48b89cb063a91831e472d8392347656d109cbfe3612a69071369a2272934a9e4a7996a914f5186f588b782a263a25a9ac1d4325b490692a65a424a99ad3c9994f0de7fd265a0decd9aa262ef5)))
(br 153
(br 140
(k 7 10 0x2b42fd1cc311238adc4fcc1928cd9aa5a8727e23d3fa39136185b512c14fd6f1d242898a912d38a949dac887912932dd9af911e1971d23a9aa4b4f37c8c2fc8b23c83aa82dd1e5f8df558989187144a3c5292d4d512bfa492311e5fc1c26acd388875fa24378895fa96db17)
(br 146
(k 7 9 0x10720e4d55f7ca1c4d61e44cf9afb0c56a0e8e95f7cadc29456add6213fa4add9b2302a6273f368319a4792644d92aa95292d2b44d95a9d2bf137c8952dc3e8de9b0b127536bf11a5bb34af94d329a25fc4d82ff)
(k 7 11 0x13b222872dd2322289bfc7e97e13a832fe0f172263fcf99082941bd6e898b94d7fc4e5a3fcc316efb037add13138eab4968fb8ea420fec324ca688396a3ab723aff89b44296422874730cff8e8564accb5215492113254d866b4f1ff4991955113432460df670decd44d262ef5)))
(br 140
(k 7 12 0x2c4919234ec84aab347c9553352195a72fd11713aff90913484cd2426693f3351aff9581f55e37a744c8de23d6eb128c2d4993d86d478decd91d344e98216aacac67e16e830dab116d5cd02275a3139cc74908589f44c93a7108b7f89d1c4a54392637a259b350c77c8c7588f9668ff5188ba9ef90a3a6bfe432d)
(k 7 11 0x1212123f52d8bc1c7e8ff458a984cac969263e50e18e58cb5358bbec123849fca4c865a2232d475f624c82a3447642a99592116e5846f54c7626ad08ba565a48e4222f2d475f6475051fa54c86564e5211829f9122de731d89b449aa0a2834f1fb4906f66cd62e21237cb4a901fd632d0de68c1692b7918a1a4cb74141bd52b18e88bd0c7114a4cbf4529173455eb729e45d668392d91aa642f5)))))))
(br 88
(br 158
(br 91
(k 7 11 0x1972327648d2965c1cc110e13b199d89d25652b318265ccc8289594a4609594a74a9a0892c8c94883ca68291c7c30647334d925224b3153070fe8f90f47e8299c8d966f182659364846919694c1d4233512b50a38e8811464eca4f628c7f9189b0a9276527f8387a90f4a96c87a8d82fb)
(br 101
(k 7 11 0x23a8916a44bcc3f8991fc4caa5fe1fde6b314b20de7070914f96a5195f53c246c71f578408c68f1327da669f9389916a7d8df290fb3d8f54fc9c348f23eccd4495d25533513f84f9fd1f4cc669bc254afc855e51a64b54d8a32d6320997aa7c10cb34a857935ea47529449bd5323)
(br 96
(k 6 10 0xbf43c4dad47d85b28caf1f70f0894b8ab9f4b6bf9da4c668cd448a928dea24c9b4aa7c518b54d887acc23d0799a6cde146f5146892553f230a32fcfa5a92a5249917e4fccc40ad632f3)
(k 7 10 0x464993ed26970974993e16b191329296a9b79c1c3fc3fbcd3ab31064983f9ed235189a9067b41c3fa6a89147194f827e0f3b24a4488183bcc378a485b8cc9479a0d3f234d879a469b2527f16b3f9366f0938c9231bd361233ed25293fc9566cd))))
(br 122
(br 148
(k 6 9 0x1fd673f166bf27e838cd2d6a6b1e8e9311e578fe1521fc9157b2cdf230c9152a55191b5984b52251b24cd4dc5c659662cccb4a89d09d4844aa463e9b15e5490748b2cde244a31fdf6b7)
(br 143
(k 6 8 0x3d983050b760841adca991a8ca584253ab72a52a117a59fc51a12b70994eaa64ab3141828c924ac17f86354e2e4cd419193526b37212950af3349164c94fa24ac122e91b35329b)
(k 7 10 0xc70feb723a93054c5cb62a4cd908ff638a7a1230a55493facc8e89959a0e07b4c92d48abc969fe46cb24622497276c13fd2648c971f64b592a510648d17478fb4f9fec151820ecd4fc8ca19214b535839471712560bfd3611e24292a32794fc8d9733)))
(br 140
(br 153
(k 7 10 0x10f07294c11262b56f2909d52bcc3789d3353e274cd47c8c28d8226cbf32d3a28c37a6cc70fa419969f66cd45f9463ed064d8b72fc7da0c5ba6e7e0f3639ac2dd06fb19a9b13e79b2e0e5b4419354d995832d27e608938989716abf102b72daab8a54fccd32a7d066589320c4fe4a9b32d3b1d)
(br 143
(k 5 7 0x50a7426d6aa7a2ecd1e67fa121469b8bcb42d56e16c8bace962d49d4d84cacd971d)
(k 7 12 0x2cc8b8b75aa6ccb196598a91499fad5362770f518b514b4dc5cacbcc5aadede5717e1be462d4bf7994b8b9ac17e6b2b64a43ca37da4c27c4f9969a2da106a932a8e5a28cb38e8b328cfa24c4fa8c27c87848a38bacd9a2cc930fb29a659687da76838eaa58e15b092d449946fb5b89ab3459c7428cc74fbec23cafa6ad59747)))
(br 146
(br 143
(k 7 10 0x107147232a460a46194ad59adc2d49d254ad5b9ec2cdfe2fde71b13e27cb728cca2dd5a28491b1ca32a448cfe5bab56616f23282f383b2c45cf3368a928ccd142b55287d2a48b9e6cd15a2d8b7a5a8d662c6a5aa717838849b436c745756a518a51e5fe7d608af99b4906f4e8b727d922652966a0b531921f5825a9dc18cfa56a8e469b)
(br 153
(k 7 11 0x1fca9329352a60e9f2fcb717e276c72de0e2fc35b1d4a0fb070fabf60a4c304ca0fea556a8c7996e23c54a7cb791b2c5f8952b43793e5b87953d3f669b6464ed2317e91bce0e2a437b34b55289d47423c3699ca37f9f5829b)
(k 7 12 0xa320ecd2fc8b8b50c7173cc3791e2555f232b8f30df23296a9a4717359571b49149a6c4eaa46593f3cc37c8c66c5d3627e26e2e46de6a513ab35f823659b69f465849b24bf1bd2a50a749db360e1266d146a51466598e7b10e4998e5193ab3569fc2cd465a83facd3a1362cd7e83a752a13a48a4c2c9fd5ab7)))
(br 164
(k 7 13 0x4ac83ccc3d9363ee4e2cd6f290b310f0766891ad4fb45e533516a668b326cfb0524626e2e7dcb460848df68bca53a1f447d365ba760a2661d482ade3f0904d9965bc7d17bb865c7e4648d17839bc2fe522dc9b8bbee5a951464cd171174d9972916e7f91f91a2f2d11f66c14de4cc45d2332d3693ca4246cb8f865c7d37053e87f2dc91a9b3324682c7e12ad)
(k 5 5 0x23b332222de3afb16e4fe67132465060a44c91b2e3b1f))))))
(br 143
(br 73
(br 77
(k 6 8 0x414a9882b05a2b71662fc5fb1df217e9924b0560bfc5682cd5f3d5f8a515af92cd9a27a9927b33608b327abf20a0e73d5fb05a2f3)
(br 149
(k 6 8 0xaf3eb343e856d04c24a505849c44f5823fc57bccfa849050a9ac97ef33fda349166578c163846b0446966c77f8b32bc388c1274af7eafde695)
(k 7 10 0x849a2c115e4fbe489a644f4d16098e146d15bca45687f31d66224f51fad160860b456f05113495821eca34c88c9a2c12cc2b4f5848b30b6c168ade522dcb596eb327a4f512212b77a9a2c1828848af245a30554c9ea12465322cd131ada3477c8fd475414e4304bf3a87b4cbe5ff4b)))
(br 78
(br 101
(k 6 10 0x992dc4260a4cbfc8299a2d41ad6a90a670af30af2d49e96a9779c1c5b8f64f60a2d5e61533d147194c84ccb4579524d89b2a55a1856f2516f053c81fcf6b32de5323)
(br 77
(k 7 12 0x10e82b0415af9a194352d4f1297ea4b5383c5c828af2b4abacd9b230bf8c8c15092a3255a3264af320a0da4aca49e9fa92be6a62be2e2af254f505122cd0b69591adc5f8f9324a5304de324c120e51afc961467b9187cafc51b05fe2cc51a7abf1293e67a8cb042be4ac9799f4378a1495fe1293da8d05919e61b56eb50c12ccf937946304f927a7b7f86f16a7b252a3919371f2951215996a5fc95e6d1)
(k 7 11 0x1ec2ddf22dcff608b716e7f9ec12d3e5b868b04b73dbe43451a1825aa0e325bc8e9616c235e616dfec18da8c41e464651748c7ea325b4f9292530909a38c5c2055a3889e9052b415b81be0ab714182bfc1fc9f5f92e232b510252b44b607f3593751cb78537bce3641c4ca0a9f0d62d85b4bbfc6692af39588cc8c8cbcc8990982bfc8c93d1fc997f937495e6d124a12a6f948f50df0982adcf6b3)))
(br 101
(k 7 12 0x3fc669323ea129f7c87f31c9eaa44f95282a5c1f5094fa8e46ad02a33d4a9fc8d66827cfe46ab479a84fa48e1221f3d31ca34cacc66a7a798cd4150991ad41233da093d8ea12094a3a95a09bc1fd2b096696ab7)
(br 77
(k 7 11 0x4f4a904d91a8da205751c8d8e10755cdf233cd9ab310728e2e4f418d32a37f866cf45293268a8de6bf2467f94b1fb052473d2a4325e61f4d1919fea3a8882c8c26a0aff50851c5c55cdf230a09be929e94951bcd9ac10ff5f88eb0509518a4b460a0df233fe7a4654948cf366ad42559a19c6d14133b34de11d5fa0a6d3f44266e4aa8da21b56ab7)
(k 7 11 0xb77c882adcff6087f9ec16d094f96e3dbe4469522a4b741c8e961055b9357f8d15b47d335e6c18da8c4f5fe5b8a320e518b625c5c8490560adc3f91a5493e25282a345ac64f65bc8e9612efd12e8d2a420b092d55a2fd0533692711323fe1295958334a382adc9ea264c8a896f4182bfc4d57e284a49a351828c12d4959e8b566bce36b3)))))
(br 78
(br 153
(br 91
(k 7 11 0xa317e56a325b094c957e41d2a4644a51d8ca7b1344889a2489be47c8bf94c1d5a8b14248d122b42565289458bf41cf949bec8e90f8391991b2c5095a1c4ad1b45f8de818c85f9b51d14640c8cf9242ff9287fa2c919bd2a9b)
(br 95
(k 7 10 0x369a2c307ea8d8227af3958a324a8993f8ca4e765b24a49479c658213b1c632f3839ac49bec4393e22644e3b4d41d860de8ca2440b04379029ac1e2e3f5fe8b20e4992541c466a692c75860d152c946889ac1d0319799257f852c6413eaab08a5b6c1e2e9b)
(br 97
(k 7 11 0x30542568a344c4c23cff60847c96463f52509f197c9ac232c13e5073588ca1f1d2be7ea32f9112ff0fd21f195191f4b89a2c43854c767a0bf5f15a9f3fe42126671193f51e83a2e272b12345cffa487cc8447c666e3e49bbcc609215288f28df35f07f518a90a35f9ec8c1c4f990bfe4a9b11243e0e204a91ea4647f56a7e46cb)
(k 7 11 0xa31253cd17439267f90737a6c79849ca9464d62fc8d3ecb045cff43b453644c3cda2a50a517da24fc8d4610ef365ad44593d335ea22d124a88719a465e68b9bcff4d8345268f08740c3c3f5ea44d129f1ea4dbfd46c1))))
(br 73
(k 7 12 0x12b3ed0714a568fd25721599132572183b0c26d136196e2b5253d457e26d1598b7839fc2b451b458616cc33ed6e8f16e27725466ae7ecfc59859a0f2128da2af09155e969d884be4ba16efb93816e33570c38cbf67e2449b3ec7ecac488ff3b83afc4ad861c4a92dd5a256c316efb9e8ad2fc569b4a5acc89aa4459f6b792841d7efb2dc89913a59f695b0e330f)
(br 63
(br 91
(k 6 10 0x1071259ed2d1b2d40f713568b346deac30bf41d2a16a2890737cf51216471225ea2442e84d37a24649121bd225906f4496a41cba7156a2c4a8e22fd12285462b48961bec15a7ab0d662d6462d60ecb)
(k 7 11 0x68ad47ca0e41d36bf0b5598b337c8c4d9075f868a356616aa32fd0f1713b32cbfaaa7a45d0716b3f276a5afe4af306f8985a8b627aaa93db5c9cdf13568a3146a528e24eb33792752c4da20e29b059a94e2bf16d91ab444d4ad19289ba94a3a6a52cfc5995754c8deac3))
(br 53
(k 6 7 0x2cc2d516c30d15a8a314a36ad5868f0cb2ccd13dabc4da2e4645994a711a29b7992716638cdd86bf)
(br 163
(k 6 8 0x20e9520ead12e4ad0ec3256b316a0be87618b32328b5bcfc608fd2d56e21ca344d8644c5bc652365a3c598b7518b3344f6232f32dd96af)
(br 43
(k 7 10 0xbf14652d661f7374fd37170b54d8b55990f51c8c2ce7e5789b5fbcc2fd6643d9637836a6ccb5a95f4fd0f4588f2fc519170f7dadc49d1e4dd7e1c489152a126ed18782d536bf9fb0c5f8a32bcb3146b58b8af11b4dafc5197eb532de62d44abecb31f64fc6d5a8b59da6c4dd124aa2c41e1ecb5b8f52d6d1142b52929b8b79ea268932d876f)
(k 6 8 0x1664dc5c1bd66f306d4d9074848ca4b0f2324f51241d5ab545adc478f617e712245bad51611b83a4a9bafd36c308f618b341d6ecb)))))))
(br 91
(k 7 11 0x30c89b44838af89c24578ad878952b57e8b15e2c8af23256c3cbf458af14657965a33b27e23ad18c8af2fc56942549233f43e4a2fcaf186464ad45c3e274b05fb45823455e9b112285f241d521125092b0f2fd82fb)
(br 97
(k 6 9 0x7f43d8e4ad3f2970f60acc87a428997ea52b4a5868a3519899271a3377da8c43a7a9084499e264ac485171383896a6cfb1a256c4cfe0be83a1e7e4ac39a8451a26ad27a5553d89a261ea9)
(br 121
(k 6 8 0x41d1ec730492a7eb31214aa0e3350792a32af0973063234466c967e15e3c8db190ad5b4e32b26e0ebf)
(k 7 11 0x256c7256478fb51b043049723283a428b11d95b1cde44d4b3facc838cd8c86f1ec68ce62646513a58ad1fa952325351d4f552d195abc3367e3458e19a45a4a25ac72a5a27f43d660da689524e4a96387da24d151a3c19b551f76d8ca7b0f609072b51927e83c944f6d27ca7e4b60ed15785292eaf27ab284dacca344b0468a4a93a1eabbe42bd1f3f27a24468b1e5a56c1d7f3b))))))))))))
(br 121
(br 99
(br 98
(br 150
(br 125
(k 6 9 0x1bc44cfea51525288aa1eb252d3f56e2632c8358a7c2674f4feb289aac4dc854f852e2a6b51d337fa8c4f8a520e950da8928e9aa15564cd4f22b4745d46bf)
(k 7 12 0x2c43ca84a524483aa4153251ef2b8aa3249d2f506262a435cd60e6f256528f78a93f08952bde262ac3cdc494a553583a2c2b66b51837a2444a9507559470d6a50f24ac1d171702c8d221aae0a146f78980de6b5497e9315a8b0f22b2714a97eab83b44449222bca32ad1a4bc2acda4acb13dd1c5191b239286f1ec579272b1235895e56b2c48d075788937aacea2ac25582af28e10f1537ab51709))
(br 126
(k 7 10 0x448894ad4b3914e225161568927f5b68cc4578af528a115ea594c5c2858227645cbd277c8a714750b46622bc8b45c35bec40a9d4b1901acd28b24c815282fe57490e3290a78cbe54219695a9c9fa76fb5482ae274145c5494652bed1315)
(br 86
(k 7 10 0x1054251920a8488b3de77252628ca4a8a9f620e8ca2a7310e79559134643de2683c95050ba1642abe50f1545a8423252e26f91ef0710315459052132b464a0a122fcf792c1cf6af0f99282be97258994d8c89184891d2492be50982884a7c911ee8d0de27cba8b091849ee45a1e2acb)
(br 166
(br 62
(k 6 10 0x41c9ca527c90b1308553c645f893588359631953889d6c8b24e99bed4624c8555d248c9154654612b2fe93151f71958cec44c79559072931558b2c82a024acbf89897a8ea33e6322c4499e60eaf)
(k 7 10 0x14b1922a8c8a728cd2488ab28e628511546546232a3689173b052b463222e2a4943fcbf608a59fb4626930fb4f889558989232554848a571544d1953b2c7d9a24654a44c8b345563dc7923241cf28b5788a9a28ca8d132570512b8abdd4e8d))
(br 70
(k 7 9 0x45c41d5f09464849426587ca0ea132d561f30941d5f2515e576264d4f92575d7b8ab2bc44a8c44a56f72d8a12ad0f1514b4fe2627eab2bca791a2a1a3230af29e4660a2b2b0c1959094fcc168c4ebb05)
(k 7 10 0x454849dc97a560ff4fda24fd7f2589884afd2b8aa4c1632384a262a62acb1ee51a2e27f298293b1f22ae0ecb92849a94b10f9a88af9a98465bec2457e44a8e2a2ac3babca3055abc58b2e4709147170a3919f22fe4b1312f226a349889a8d5e10eb165c56ba7d))))))
(br 128
(br 126
(k 7 10 0x149529834b35919455172f0a1658b3292a5306323046b15e60a8e2b2719a4a88929d4a2fc458a77d956890be5f93e53866a2cff73508cd2ad5f1715e9888b06babb066e13e8b304a0abe4e978a13ec5996a57a2ca39929891d4c51249aae7f13)
(br 102
(k 6 8 0x48525084bed621428b32d661963dc8d0757850c8d1d08b50c5ea27f23a0fab124aa10fe35ad60b27)
(k 7 12 0x929fd1922e455237b92351cd41062a14258c54fe45c3fc8ca7a13159a889a4c2c646cb36d745894a2245594e529c47f14b1942899c549fa9713213194999609322542a320e689c465896294b13b8b17d9fc498d6578933c835a94a324caf60849a8d4252cfb58c64fb4d0fa1ecee4d57e8c8449a27f12718319a59ac4648cabe46939eeae22499112a114390ac5971d)))
(br 123
(br 146
(k 7 11 0x99344a10a129526458ad8a8ad2be123344995f099a9c4294ee2c52622d421ed1341d5e12983cd6761f2a141c7faa2ad659fc2bcf65586895a5b8987724c3d9f2af8488115e7128432ca12c909408a132df2ad8a85787919681568ad295a34d12624d5e7183a3449a128a82950768a4cd621283a5483a8556226f94542b48d57c1d96a9)
(k 7 11 0xa53d917152a4968cb54c4c234ab848a929e8d8a8ab045cb4469172956c5456c860e2b456b2c5088d56a2c2b4a196aa627491218388b2a4459532d89b445387f86137a2d5a3351d9a865a9c89a2aa50ee5091365ab4fe2ad132522ad12116a132d5b154689fc4d1522a89915a58ff95a766b113475124aaac8e88d8ab2d5331))
(br 138
(br 140
(k 7 11 0x7125e3490a4bd4283133182fb4254616a5094afb5fd245254b2b89dd5d4b358a311e37a2d09a3c4c425524256a44d2f56b2c60852aa64a1467d2a612931f6a58af32c9e2a4c114b5487d60a4c4291acb3587ed2c509fefb51a9c848fb9693b25699d2405bb7d25f74d3e8a132d5ab1)
(br 146
(k 6 8 0x24494a12b10a529d5e1f2a5499c42265f9fd5e1fcb165ab4939519485697f4349df2a10419b45d49859a345d50832e26909fd5aa9)
(k 7 12 0x49c46a5a7ea4e892fc44d052fdfb2b10e0fa895187d4b5625fbec5f85f9365b07196424a995865c241167f50be45095e1129f1fd96a989905027e7f2d9168da186595f0993c4c425621428b2b27f8decb3fc1e92ad07f598a7548a9234fd43865518fd5f851a26a90fe54c745099621313b688ba8ca0c4e5a8d116538bf44c60c9d3f7dbf512224408fea10a9378a97fb2d5b31)))
(k 7 10 0x4ac95c25192868c9193464f1320a4a97e1acbfa68a1464599525597ed196c1c3ee322544752acb848f923295cbc8992b82a84284ad828ad84b2c56905256568cabe52a70fb20e82c9d42226a4a42cb1294b60e84a0b27568559270711e82a134713f7d9498487dd1e4e32d49196ad1fe83a86a27f25aa99292d24e96bec52c7dc269a424fb96d1c83a3a96cce32b1)))))
(br 87
(br 124
(br 98
(k 7 12 0x464a708d95a2709095a4f258aa3250493856a05ef258984ecac4e95b138482b4fb1315a293054692a126ad89c26ae5b20a455059384aa2cbf8b89f45c1f677058f91f135a0a132345c32c4f9ee97258389ea4c48cc62853e7b13ecb20e1e55a8b899fc8492f49e2a4e52752e2e455178f92545e321f51913a3eafc3a94222cf2ad89a8c49e2a2fd05256a7273178f93914f3d8991f4ed2f55c53c9e32fd)
(br 140
(k 5 7 0x2574747c0818ac957e9312165a9c909fa484a3508fd28cfacf)
(br 146
(k 6 10 0x24c23f3f40a744ea1335226136ad13d5752226d3a7d8f88d0fe9092751ab62ac9044ebe8d2133514b28e6f56aa5eecb048d2e0e28e122da93a860acf)
(k 7 11 0x33c45e5a82c7c66ca429e3efd0994fd270cb53bf63e2447f4860e3f6273d1965fa264e87d1822be9a98c8b65cf5ee4ac1fb3d89b2d4e45482c7d0767a848ba1232ca78a8f78383364f3d15293c562624f214ec3360a8aa2e5b07d29d927b04ccb52166a6c3f91553b2e3ead))))
(br 139
(k 7 10 0x83a54b329c2ae0eb125a909fb1f15a1fe4b1508b83845c1d2251895a268ca95fac51022353e3154609f3b97e7f598c516d232fc5face3617e8125453646cd19a4ab04408feb34d891922955588988da59fc2958a4bd394d582a318295032a0f4b3fb351701)
(br 144
(k 7 13 0xcf4151327b071169384da4ecf829fa293058f82d62a53bf62626cb322e0ea10a709359c7e0a22ca9898a4b248b1972707f93ad60ead14747ccf1025399efd5ac643f4cd27a4edfa8e8a33e8813259ab319e41ccf204c966a2d6a4d48dbf44e8faf713e274cd1367d59c7ebb0105094a56ced165484eacccf8287d1669d24e64b36024645584e99acfa5c9e0e505470816594a54bde2725)
(br 149
(k 7 12 0x1070994ac143dd2a24660a558b0912562a2a5047bc960a13a58c64c52b4628c17ba542c59e51c933dd5a2a58a31460bdd2b578496c212cf658ad5489b09d83b2ccf4a83dc951525a4fd691974b92c1c4ac143dd36495358389f22e2a3d9234d4a967c258a91162284ad24a9b7b83da859e20aa70a182b3d66b52324a919499051829553849d171530453a958afd)
(br 154
(k 7 9 0x13a5392afd18a7b8f6314712a59e334bf59c248d83893a54b3e5f1916a5f892b3d9a4a466a4ea5c95094a8c54948494b92a7def070b24ca124bc9d0fd4096d462644da0f097b90724e48c5b8fa8c8fafd6701)
(k 7 12 0x24f0723e52e0ead17f25236919418f93d93c044a52583901495099388ad5d258fa4c2991f44d270958fbf67a4f4fd28e32a71478d82847d51c664e3f5058f893a12929fc66ad60ecf14950a4a1327ec7c2dc952644c5a9fb1f16b3d16b254e9256788f8cf8dd5c2949d3c92a22d9a5f9fc6697eb50bf898972fe36fd80862c4c628c589c246299e83c95533f))))))
(br 123
(br 104
(br 90
(k 6 8 0x4bafc89a8c82a6c829214269a41464c0490c4e7a8520e4a454c962649c92a6e0aa115a92a6a1fe7a469012b70527d464043193e9fc15371f)
(br 96
(k 6 8 0x27d470111a2666b4ec1d09149808a728d27848a927ca7276a389d3414e3b93f1b80cf48d94e48d3147d4705)
(k 7 11 0x9328c424b64d8a147d4e44d072272d09f96c255224627e3f0509f91a4b0923e4fc4d46c511b41c92c4d524851b0a398a429ec4d0a4150709d92c4d4201dd9ea992c2445c1c4593e27d461ac3fa7e8b54c4e5ac32368f84d9693d4851b5088dcd483a268d9427f3149b4e84d844922c927d8a80c7c629014fc6c4fc4d46bf)))
(br 124
(br 137
(k 6 8 0xc117e6199645d0c5353d5598660c9c0989bd96ada6829a6f56b2e4aa923e27cfe2ac9f2d91629d8223e50997255491f2fc50a768b27d46c5)
(k 7 13 0x17f2524aad0c5538a392c8c668a7648519fc51a6d7e608ab3044f8c6a362c7c5f99632cc5538a10cb53ab43e8659fd4e51b163e2848fb148fafc62a8c8f9860dead65aa64b150cb568cb628ad31462c8e6207796ab4bf3141bd5acb92c241925f99626837b252aab988959e899b04c3508bf30c96a7a90b2d5a1334d957232671f628ab30c3492650afca098a14d37ab4c565aa64b07))
(br 84
(br 146
(k 6 8 0x15a1dcad9684dd36cf50b0c2760e20e1de129b2d299aae7e0de50a6c0ee6d96aae56c522611e37cae2a13c7f1213b91a6f8384ec1d21093a5cad9ecb)
(k 7 10 0x9a3fe272d10996a5441e5a24ca7212a30a14563a9b6091b2ae8523acb23a96cfc9aa0e8993f4862a28d211fe89cfe3aa161cc414e45c552646d0744ca16191329b074544b91d11b1537cad96ad12b22cc38388b30e2609b9590733d172d8489d47c22d970715645cfc6594e45cae2ac5))
(br 144
(k 6 9 0xa73fb242666a26536bf027603355f87d2b4a161826d42995aa7c24c991bd2e2b592294a1196ad61841e0249d5a67b2c2b55da1a923fe7a2873d67a856a8b)
(k 7 12 0xb12fc92865ab60a23b615a64e2fc83aae6a7119a60a345887d265095f905425829b14e24b074149fc255629d82c51091092db04b54d892b34c10ada4942b59390922a84b058a05a982a14c8c344c742664b071825a8c130d131511f5a8c19c9121431d1365fc7d33010c133495988c12d602928c162c266a9f)))))
(br 81
(br 139
(br 143
(k 4 10 0x1d5516498a668812957e335827ca6c3f642ab)
(br 150
(k 6 8 0x1f6d14643f8bf4d96d8cccc2fe6292c5456a4a8cac451e320caa57e8a38d74b7f95b8989aa46455477f9a47fa469122aad8bfa3893a96693fa95f6c5)
(k 7 12 0x4d91a588fe3ed4f291f21f3397eb1498c542f9fe5f9294c5391d4ff010a5cd41ac7f52982fd80848d4db1a8e246b71b52c8da4efd628a6852afc3fa3693acdfb0113346e9a7eb142fe0226cbf62c550a0b547a24bf1665f9fc59ac44c4f9b69227eb14224c17d91b3edfaa718a80a66ff0a5b151e52d337f94b3ecfe5fc554349)))
(br 124
(br 143
(k 5 7 0x2b4d118a7b1a2ab09920ad10c582c967613ed132557270c53062b33)
(k 7 11 0x12748c5258a19e62cc64e18a3157e9319f2d92c24938a9246c518b2f0c35095b2792c540fa6894ec1266c5978c33044dd2529d1e4dd254fb1424ca16287d60966cf9386098b2f1825349f62c9df7190b33064e29a3067b279487f2fd571422b59228583278a88b1fcbf13f372763f97e305094fd5c4789e0fea107fafd2516182934fc9d8b13))
(br 104
(br 128
(k 7 11 0x12329f1b18a7ecbc609fb2712f8ca26316461673d534a3a5efd8d859bf64e465270c5a6c4ca6c8c9ec6eae85093b3d8a4bd3323289d5d7e4dc26a6babcbc9b93b2760a4c458cf8d91903bc654a9d0a527e9b1b5f8690fe93a7c8dafc51d578da4ecf5985293d34c6d130529dece9ac643b8d294a331d60cec2467d474a55a97e3143f636bf2369db04ee13abf1fa8eb053e0b73549c7ec6d671f)
(br 132
(k 6 8 0x4b4930bf49ca40db2549834cc4c111e4fc8e9213345b052396b1459c934ea5a24e99cb6324b64acf)
(k 7 11 0x3fc9c9393749e5ac51334e8c113f2329a96a958b1918a142a729216cb39db3c17692c5988c125ea713b98982c50d20835a9a67649b3e3212f51e3627e4ec58986798333077a38aeb04b39d8bf0a4a24b6c1099acaccc99ac6e3efd12746d4e49c5263693c959e04fcb51ba4c8c34a521131ba4c4d8a544a4992c52772719e3e813f37acb3cc52dc6e3f05)))
(br 144
(k 6 9 0x11f24b270c64cd1b4d85a986a12b55216acf11b67b0e32ff04cafd2a2fd4219eb530e32fd17e6184ec7d9216a651de4e1f4295874d2763223eb316633d168f942b530c2856a99afdfb01)
(br 154
(k 7 11 0x3046091d67861cc4fb8aa844258261a24538a761845d2c225170967c6446d860ff8acb5f684b148c824e3309678c13f63e182890be41c662a30c4ea12bf21252d3b48d273b85b8fb06021871923292c6c4ce322a62afb183010ee4bd274dd264665b0962a7c16a53c6e3e47d1505b2fe3e8c8bf92c6dfe225254661248c4f99f270f62d82dad53693c7e02b3)
(k 6 10 0x23f1544c91c245f88d4251991d2c569233e901424822b453a1289469013fc5ac7c45a12cf4d9095483e94eff426322325fd3c5399f370409f4895a94f1f7ec6c5399e23e4fd060227c44b3e1327))))))
(br 75
(br 141
(br 104
(k 7 10 0x1f6a3050bf416922fe62fd027dfb2d286662aaa88bf988b5acbf63e9d1863f4ff9e87ec154216a60966fd192608fd23567058fa9c7fa124bca77ea0a1fa794158623e6b5a89b0b52694d38c64fd5fb3c4fc634d9214f5662942fcb3a683ead446ace7a852b2fda48bf06b9ead47f97e4face7605a9675990bf63f01)
(br 89
(k 7 10 0xbf1429d2c4a70bf8a94f3113a5894f192923366a466424845267ab58289aa24486324d466d2512b529dfb1f2d2ab96a7e9092d4fe17e66ad63e56447d3646c145ab34a0986538c33f96b3d10264895206b2fda48c929c7fc664301)
(k 7 10 0xc12329eb0c4659e44afc33cfa4495a47ccf388b10e2cf509052930917efd4acac29ca6c063230c2fe0250853c04a145ad5fb2118623efd212c907d9ddfa58b3d2a56829d82224a761cbcb1486323043ecfd978cf90b0d42a9)))
(br 153
(br 104
(k 6 8 0x4063eab23e33d1f4390723f0190ad4978934f8f233d1f4391d47d2ac10cf438ff41d0190b0c84a322d49f359094053604ea7d2b49c65f6bf)
(k 7 13 0x7fc7d071823ed7f010a15a86b6097f1910e7d89d8392a1f61152ea2d972f8c84560ea12b484a567ea90fa232b14488ccb51f163495691d4551919a5fbf542232bf3899633c8f99eb1548611531d25a2b597094acac2fd422fccb8c89fa6c8b4adfe2b4a127c8b19258a542b52622c9f4eb2e0e324bf15665a7c65a2e03211566098623ead65a124f4a491f65ab62a22c9f19ec30652853e53b0632f9))
(br 159
(k 7 11 0x1313443457e931f652612b11a22c4b582a12cf1f63f4cf41c5897e7ebecada48a4ad4c31f2fb9e84399228586a9109499123face63150f95683d9564f8fd59c15324f49ec1c27455a2567055a855cb47e95a26d6a225661fac91669355c15a31f1823ed7e9083e9fa5f99b411422ae3eb54256619f234849dc742fe3a2acbf7ec7da301)
(k 7 11 0x23f074041e68258c5465c24839f62ce7a2cd9a47d094a8b31669580cd49e8a727e2a414fd20ab58f99f2b15a3f63219ab332c8b808116cb83ab6821f50113a5399ea161c846187d987498a820a95598c956d063e4648cc54618fd60cf43f5831f53919142c367be44a9264154e30507182598a72d453b2557058f845bf484a0ab530d9e2d427e76b31268faae02d1))))
(br 69
(br 153
(br 101
(k 5 8 0xad1151fb196791541c92a32f9979074a91541c50b3e42a9037c1c83b3e42b5)
(br 157
(k 5 7 0x1f71519f191f7070455f69f62ab47d8cf4d91d4547cc65014fb04406422853eb5)
(k 7 11 0x13d1822ac9f5ac045a84d2249554b3c22a67bf552c516a60a9c3f58a33c5d5a87ebfca714b43c55823048933d9a13d7ca6a304f97ec6466c1c928f21f6a93e50e30e4315b2a84142c167897aa58a19e243431ff374eb0c678fbaca7ac512f5298652d2f4f4cd4fb04b72d02faac1753e174792559ea9628509124aaa43c8d666a7c50a9d8293)))
(br 141
(k 7 11 0x8ccb451cde3fa841313faccd20c1a4a250a17c54c4c3790e9d2267f50c546089f242a15a83b9427f3fd67010a53f8a9619562142ea853ec51821829550a9c0f22dbf552242525faa96184a94ed10fe0a53b8d3497eaa5823f505254465faa91facd598525218086b68a149a952276324d49ec64a92e93566a856acf)
(br 159
(k 7 12 0x27b2d0c32f8fea110759a4c5687cb0c87508a9324c13f4b5448ad089599a443a84fe0a1225fac149c54335fa6088913ea15a866a2668a4c23526ff05b9d8c916d2624c7b21c7f8f6cd509fd670113e6188ba0a8996ca15686d09389bf55624429b15899fc4acfb113138abf552c52023062a24a9598262c24508fd62c555241509404ff2432b5986889f21ccd80a1480894952878a892c9d2b82a856acf)
(br 103
(k 6 9 0x32e0e849faa908928490b2d52c314e284fe24dfac1142688a18292a2528abf47ec855210750c950966acc1663599b014290141482a0ecd5089ea046b1425497596b5)
(k 7 12 0x13d464d14ec55986a1242cb0fe93112568509fc9f6080fe4fc4d134908f4ea85862ccb50fe224ad4faa5971515627ca132d6a19b49196508a132c66d26be7f59c04618d145cf95686d13efd5591515a9120e8a8cb899fc8ca262274932e2afd54b141ad6a498c1508b31924f25596a7)))))
(br 141
(br 63
(br 89
(k 7 11 0x50c9496b0c4959e4c501494a137986bf02cc85132b2849fe792d88125a8f9426f5fb44928526a226e7701428c91bc3f47ec4d056896c4e94abf8f887112348a594afd42b52926889acf4285fb491597eb463e05b44942fd9889f27a9b2850945c27a9c9fe9f9db44a69591bcc97e8c33467b4980b046894b2552198a4a224ad34626a9)
(k 6 8 0x16a4f450b45829f13e3062e31452afc41542c117e8b9014fad5a23f5212c49f962fb54a6c2b47718a854f94913b2d68867c85250c52b48943bec68c4d52c3))
(br 57
(k 7 11 0xc933cbf33453b0536112fd324c5335569515a2fd1f5a85fcb47ec7cb5559571fea11831f53b447d99e1bcfb2854e0b17fc8c6f14efb162cf4d83ecfd62cfd1f55aa44666625562628d16789aaac8cafe3e30454b150147c3ed52cf3b8b11a2cf0c18c9a2a712127ad15a983010fb3f552c54289094e58ad4cd0fb3458a53b05429f)
(k 7 9 0xa119e8954b0c2aea961a9c2fc809428fad5a214ec32c44ddfa16dfe7db15529b13f6299a47cb56893f47d52ab07ea26025899e28480d5d21094a84ba1bcbf33d12fd4e8fd1a31f1facf5489d17f0129c2929aa25fa49e031f09d2845fa64f6264a9202a143b3d6ab3)))
(br 63
(br 153
(k 7 12 0x10712a41e42a9136475f6d11253c8c530d3a608cb3361215a9b83be45f9f622a30ccd56be45f91f6091f5ab4441cfbac8c333e42a94dcfc8aa122d4c18091f3588ea2a67d64cd16a41d833d16b214d8c52d4455f2c17d856c84cd10790aa5969f06b4f97e6191f23e2fd4296c84a4a6280b353717)
(k 7 12 0xc14a98a2b4b52d8c150a7c5487daa4b1212345f6c14fa4c226809014b4d69fa593d1a27cc4df6c312534413b015a905929056896e7613d27ad152501429bc80a7c9e8f94b66245509a48939290980925509ec8a925678a122ecd1a29d8096e96b31fa8496a405252d5096684eacc84a5442566cd9a8790c30b725599254fa7642cb))
(k 7 11 0x54b2c1f6cb54a4c18a58d24315525ac9501a58b112ac595860a4df69f0f6115829bc7ea134916a3f5831f958f913d3f583497d8848fb8a99ea965a9c6288f91f95b152a53c2fcfd1f6893e3456a494cb484b10de8fa5552ab)))))))))
(br 125
(br 99
(br 123
(k 7 12 0x142928a928da256c5483a2a898cb4ee1eab1070a51bd1a3ec5542226d1969eac30ad7aa2a1533f13f9d956c59693344c9f8a94fceca387144c6695b639faaca3854cb47aa34ad9fb0e4b1122244ca39d9337a89b1127aaa55644c7acdd871d11e234a9315464b60e41d0927626cd1a4c54525254fc46be0ad3fd0cbba1213656c96227b09b4fa3e7f23)
(br 93
(br 122
(k 6 9 0x5fccd0743c9fa0e87b0c30e5616251d461e47666ff19a21cc32fccd9f847ac4c3839470c3a58c39fca54a041ca50e61d2c94a6a5465ab10a3968a39ab351317)
(k 7 14 0x30d0744c536129fc8ca3a9e2fe7e44d864fe461525894b191465fb4451b149544c21cb14797e23e7e5b8b8449625491351c64951524554d48d46c5112588675494b5196dff2d1626697e20d3344c62a8c9998dfe4a489a24ad6188999a254915f9c5563fd0f25a87a66a525a99be44665a28eb2c4ccd92cfc28d8a4955b1543c442c69e44c5189941c8dfecb))
(br 83
(k 7 15 0xcd809fb17113150fd8b8b1202cda6c6407d8c912c161956458ab4a9622ad9a20460b0cb99154751218e32ff51a841ec9faace643c99bfd4625644a3255c74ad5887fccd3f8982b4c60e75f55ccd9b11226073a1a670f55893ac509232334a384d7e4614631d0d1348dfecb13349d0f559861872b147337f8cd28e2ef5)
(br 98
(br 85
(k 7 13 0x254a344cbf4fc49d4644c5753587a8e760a5baa8c9fc4e2e1475f0f251d3d3f918831cc4f92b2344c2253e5fa8e8e57117b185fc5d46899ac9189aa2507294f948d4222b4748e5a43d07456767a892ab483a7f2d8892321e4b6228ad9caf915a7d64a3c4d9733)
(k 7 11 0x13356a2e7f1343c4dc8c226ad06f89a95160c6bf4dc5c25abf1112971543ccd36ff0b1266bf15345c4ca6838f517f1148cf61f31325aa91fe91ac5969f21e9190f2fc878b84ee67112125365b232222965a7ac5d3e276a3c95350898a88ac5c8acecd629b17a3cb4a592d89ccdfea3))
(br 88
(k 7 14 0x292244a1929337aaac9d94991835a8e2e3d49fc049da2e6b0a341d424eca3112ab7acce6a630cb4f93f48d5626b3b14b1748cff204ad5193b11e51c5cff35891a7cbdac69faae8e03c955967aa7c2aa1c4fc65c8ec64450e7aaae67191066591232c8ea5aab4a91728e2acff99c75eaa913e444a14b4f58b8f57f8999158993391a7d967f)
(br 128
(k 6 9 0xa3a6c8c1474d3364617f4d14afd3362e8529a8e91d4a5fa1474d474cd09a915a495e2efd4482262ecd304bf3fa845099a3fd6acb)
(k 7 12 0xc332c0beab458c315256a7c32d3f4f15256bfe5a444cb22265ab6121864fb44468ff268ff3ed2582a31362b6735587fa6ca4aae663f43e8ff26d2546bf13f9d865a7c50b0caba3a4614645d0c96a9b197fc4c998ad6187fa8461a942258627d96a907ca7cff65ab6261424dc5d7e7f)))))))
(br 124
(br 93
(br 101
(k 7 9 0x7f90e5ba5422546c522687a329927ab18378e32f4992344c4ca4c9e98dfe4cc6311b295b84cd0f9ea2487a559ea91135ba4648cde22c4450999a1c99a26496126f97825f4331ade1e263130dea5a1f2f48dfead)
(br 136
(k 6 9 0xa50bf52c948912d9284396e9a936cd9ea549a8a38a88d9eb1427f13999594bc8ccce5a4fd0f2fe2a0873cd6443cf25510e40b344da467aad)
(k 7 12 0xa5c94254c592c5c9fc4c5292f51c6419e9d92c2499867a761227f6d3fe324cd2f3fc55cfe263fc48a673f8a89fc54ff27e3fd1999c1cb7a664ce7e4fc9fccdff1316d2b53d9493f989338cc3eca9309528e254ada896e2e2fc3fd272f8c8bf8a830e97173f92f48c91c1ca396d3b897aa4b72dc5c688a5c5d3f2d927154888ccbc30e971751893067d9c56cbe4b0924b15093a38cd6795997c66672d)))
(br 135
(br 138
(k 6 9 0x25228cbf9adb45193550b449a8a733cb2a4c67845afd2651ceccba6c647f99e15a93126ab05d22516a39d996304c52dc53cae233d)
(br 158
(k 7 11 0x2a72915a4ec64629fe3149313aa7619312a7295b8b74659e3142ca4c6196ea714b49986cfb9a843052607d49a8c9aaad8a0fe930c549aa449aad9f3b1525589798d4630461cd4609868519256982cd538cd2ac24cc360a84a967c442a4aa12954b3cf2126ad08967add16cb)
(k 6 10 0x16f3108cafcc3498cb1134ea856f29030c9338afccd9893b284cb8cb3c5b96d499968cb1413a9313ac39484e89d50afd9e4bcbf2a4126bf9da74226aa8ca8d8b35)))
(br 153
(br 101
(k 5 8 0x19e6692933ccd45adc51952c516e09f194548b3789319ab73f89728d3ead)
(br 91
(k 6 10 0x22a7f98ccf1fe3053e93096a224f9786698dfe24d2d4453ea31fe4f4cd679190cf629a244c547f838c559e93a490746433e8e7fc565a19b3d454c525a4aa7a66b3e228b)
(k 7 11 0x4553b19a51c449da22ab13e51851bfc6892a9f4e8a14454e44c7d1fea309b929119ea548987fa8e2aa122ad114e4ed3f194989ea849519aa767b0413b8a93d88a6c6088ab3d52933f91944c539574923225e9f89a2b3b27b1145829e7b19454454851f67b114b84e91143cbc2b6229f1094fbfd46c5)))
(br 81
(k 7 10 0x127190bf5bc4d1725e8c8af97f2913e5fc94ff899258bb149487f2769f9b92d7f93b16d3fcb62f15116304c62163230c50a5a9eadc2856e165a6c4d0949afe5253525147928bf0fa9fa6c644eca192c5ca496592c258a2149316ea118261a3c344c5428609d53b49a7c49afe2b27)
(k 7 11 0x14e6299e17e9329c60b3c20ebf49982c53688a99ebf4885f98ac30c58ca2a9319aa727a1b6322462acf4b86793d53b0449a4689b148ba2649afc4f62a88b0cff3f1862fc5fa744953d8caa4cd4989282fe329344e9ac50935fc54da2dcc324ca718624d7f15488b744c227475f889a13295ba4c22e9da486895b1596b0cff27)))))
(br 104
(br 122
(k 7 12 0x42428d3e28d864251d0a38b8931fe0f295fa744a6360a4d6e5a46c2f9ac529fe52a38ba1e28d2312351ca612c50c19992e2fc25506b72ae1ecf17e5492309f30e46a984a1ef70b729aff8d87bc1c518cf7bc26462968da66ff1864d5562256e12b4367c3e3a2b6226a3354c41fc3fd1ece5b8950fea928ea32d1062757e4d5232dd2a2252351ca62ebb)
(br 150
(br 93
(k 7 11 0x11b44c51d262fc956794754d6f3319e2556e28cbf1325493a4ab3e8f1d19e534cf196328e8871bc9fa4ca6ade272f1091bc694a5861474d5b93253d3f5584accc8396e9167c8c62a2a0fea3bf460a2a91a8ece48c6f1fc4a932fd26a91a8ea226c3fab48991ea925461a5e4aa269128d6f17)
(br 81
(k 7 10 0x49c97c650903dca517608ab15661ca5175fa744f9261fc9f1123fc5d861129f12945c85509fd6e24f3b253470ff175fc5414b15424fe2121a637475f919031adcc3a6c6e5e2129f9185ba4691061afe8e5ba46690774f97e1a4fea58bb149192f27d8630d7ef7)
(br 123
(k 5 7 0x4ca524b929568cf4bc7f2529154b0c4e90744d4abf)
(k 7 11 0x930935f96e45d13619fc5f9132dcbf4889da2ebf2dc2fe2ec33fc549789311649c9c4a6128aa5c8bc6d2246d177e8b70a561c5cfec522a1fb194552e27cab136c10a931adc39afc3c87f25d7ec38db3c21e5e1194252f2f4f897a6c93678cf48d5624625e5e9f11d3c92a4d92f4994acf60831936cf25ea5143a3a0e97a4c49aad7e252475267f084a0e7f2fe529789512aa967a2d6f33))))
(br 157
(br 81
(k 7 10 0xbf304306321825fc650f94a748b9358794d48e32c524643d1d458b513552afd3a2cf1943ca5abb1d29a8ec5d830105aa24a90ad49b263a1931d0ff173c887214934e84dadc9f2969360c542466327e2af7)
(k 7 14 0x22a1e61e11d60adc9b0f24745fc55074e91513f1d60a4e667f1338ca2a8788accc6b5a8932669b60831ccc9f91947666935fa5c304b72fd264fd9e33d6a24ccf7e8b2a7b2f99849c9c304b780cce3a1fe5bccc4f96e418b749d2c41e6620f3349afe2a4bc7fadc464fd97cfe260595b9fc5a96e4d57e2dd06cf87a2c4d61e8984fa0c67a469b17e56a4e2af7))
(br 164
(br 126
(k 6 9 0x15927e9984ea15465dc4c2dc9b30c62a8cbba6854b0d9f1b1562acc38d8489830109aa864f1551848cd57717)
(br 138
(k 7 9 0x8dcf426d6af713ea30cf536362a4b799bfc5f89d51c5c898a524499a757e7b88924e7b9f5464fc5d97e5bccdfe930cf918ba0fe67ad43f946c122e26c8b9fe52bf3e899afd2317e51c5c7b8911367d5f87d51ca53aa1)
(br 158
(k 6 8 0x1234bcff4d851add0b011239393349d6e49d4b94c4c6797633d2f99860cbc629764ec8d462049d2ec34b3d6b19)
(k 7 12 0x1014a42d646f707ba8d863dc7bb3d6a46c935da348489799f338c85f9ee97b3e3646cbb1124288950a8e2e9d13f8b9338985d97e5ba44b528c5f946a18d89fc5c4d90b1b8088098a46d9ec109316d4a4a51b49d7e9d13abb17667ad428eb7cbe3693a8e322dca319e13f237bad47b849aee5e7fa76134d))))
(k 7 14 0x14d109519094fd767f852d3349d3b4d94c4c1fa65978bb7fc64b39169f85fccdff150f27b9464d43fca57e30c1fd7f152529aa3243c91db67ac511687b3c93a4c4991962a2aa33dcbe21e5fcd4fd10f67c752a4f48da1e1fe972927f15252f78988982ac836789d61cd61f2913a44d8a27b0f67c64998f79187bab49d94c56caa1)))))
(br 139
(br 93
(br 122
(k 7 11 0x1e4122734e932bf1faa98fd14c63a1b3492a3a949514a50e07fcb53544983511129194b29518890fe51cb487a7562a925a4fe6a98858a3c7f11a23d3f5491b3f92d7e9cca5a0e8e1e426b4b36982a9222988fd1fca3968a39aa26a22966d27e96a44a58638d953969fc5294344841d2d9efd11252a8e5295)
(br 136
(k 6 9 0x56afc56b351302b5633f928c59a856afe2a8112d3f51228c97bf58a27f1356aa444ccd9f9633366a5e5132b6a3968a5304b1b3dfa95)
(k 7 13 0x27f1914646d3f48c049799a588fe4889faa4912c4da28d8227f293154a0914a86366d8d9f2519e12ccf30e9656d638dcd412ab7296a594a7211267d8e6afd1fa25e83a9a264bc419874b1864656230e5f7b18afd1314550e3fcb6a344d524c448d31a8ce43c8e22d9fc1cd5348e8e678b794a44304cf296922fc48b3ec689bf45b83fd6d4a18d8251e6291a8d2b2d)))
(br 81
(br 138
(k 7 11 0x2222ad432903fa6d826297f4910a1a4856295ac9069294c6558a49a4855ba2452622193013148098a8942a7c0bf9dc0512404ad6487d284538fe9b2968924e3fafe928116e1fc60a9d4230d5a127a4bf4ad09f358a53fcb58aa9)
(br 128
(k 6 9 0x1125fd3452a4f3518a49e6a24e8da94c17e9dc5354a09db4a952393840d35354c61e24aaea9a653fd833b12a1fa46c9d8e91d66a05123fc5ba5582a1)
(k 7 13 0x13e7f11250adc224c196aa425a7aadd2a22496bd5624645ba245bb05110a5a25235b986f553ca43d66e2de521568ba382ddfa509eb29055bf6371109f0beb77a8b72224ea7d232dad86b1fc27e5b4726a1253f64e77a49ea26b1b8894913e890be1b53e3d4fea996d6d4a4b44a9fe4fc6e462dca91f44a549ad83ba7e8ea515b96bd582c5)))
(br 69
(k 7 11 0x89adc39a26bf16e16e9560a9c6096e1fd7f150cd7e8cd5b97e6087e99a9aa156a304bf226b52de762fc2fcfe53b0543010fe5f92f2fcc614f0f418c11574d12251dfb3f89b141cd825b82eb04b521eb79788314ec1106b74a843cba9d18c5a9cd7e09155afc444c6b509ad25fa0c7495ac6d9acf)
(k 7 10 0x2fc8aa0253854cb4fec32462a4a7ada7ac8cfe17e405627f1ea2c58266a9c6697e40562cf3984059e5f8cf669cd561ea7f14e4f8f53fa1c67cbc1ea9f4e89d6789d3fafd871b0e6232cf183110952c59ef541867c4433d3af514e67aa5870f))))
(br 84
(br 159
(br 97
(k 7 11 0x2ec38b3c3f83f92f4452949cf61e25d0f2527f33dfa7909ec3d26539494b57625b194259e3241ce0e9394894a4ca72eccf12d62a528ad64498893f976284896790f3f54f3d88a1c19d4e444fe4b5115dc4c848933d61e1eb0914315919091225ac1d0f9487ad7436a4b2d0a1224a78796a2848948cf443ab622f7)
(br 93
(k 7 12 0x4bc9ec8c314ad8aa324961e8391944e5e11392a3d2f41dfe93226918cf7f91948d2f3fc2465e9308ca1e5e4bdfe6796e672d0294e325ae87112643956c52671996853a246910733d2b5912a44a467a1fe24b2f31a268724d5b112229188da22952c488a3683a1dfef5)
(br 103
(k 7 11 0x1e4951119ead4465099782552f31bf622c50da48cfe4b488cf66612b117e82dc644f6229558897cb496c647fa469dc544a9339ec4416e7a4ec6c25622fd62a6c22295628b198c4a9cd62ab111455193c9257b9114a90927b0f073a1bfc4aa7b112228792d84cbd8a93)
(k 7 12 0x44cfe4e94e5887ac45ee9f2823f54e4dcf588933227157f87ea9e529313a588f553888a9c919fd362c4f75589ea5488bd48aab526c90a74d87fccca7438919fc91bdc4ee5e7ba0c7b87f3f50e21c634ee5e8b4f887084a1e7322ebf2f12eff0b144d3f3b0fd2f8fe87ca52624cf725a46e461c4874f6233343c5651388bf556c5))))
(br 149
(br 93
(k 6 8 0x46509236fd20e46509979fe932462559e52c914cdff2d0956793d7fa5e2c499aa29515d2c9133d87c4430d23a78609133d87883a37470b160a0f5121e9189183cf5fef5)
(k 7 10 0x99a5ec53dc4bd3e7fa9c46d4e0c531bfe6625e9f7ba6c58887a55ee43d8aab0738790f7b92725c5292f0f629333dc7ec3d829307fcb49ec466630491b15ee0954bc6d0f18af75589ec3c4accc8789ec4666c511131ad5161114accc4a93b4467b0f23af711125e662753d87b1526cf09729c4f622508b533b3e361cccf29e1ec3))
(br 103
(br 123
(k 6 8 0x4749d23a444cb9ea24a48911433b9270f5da548e9964b431ad410e639ec3d86a121e2462a30ca58892d32e12c5)
(k 7 11 0x2332fa5aec4e8bb1264bd0745b150e177074a91918a8ccb48ca4b09275633316222258d967330e7a0bb39ac45a98632d7631cf5fe1dc4acb4a113acb8392330e6e18a9b18a8b2ec4b936224a143b0e5f1b0a132d164984f526c52ec4493d50b0d0e2ac5594ecb5888b2eccb15658c9d659cc9e98a476a24ea4d2b0f))
(br 93
(k 6 10 0x29eab46c559870729f23093999117b8cb24d322230743cbc9191d27b154945293d44c4443c1c83bd66621c9798e36ff22a988f74549ec1e2241cff6593141deb0f)
(br 98
(k 6 8 0x1092528ac3d1b115459157b9074a4ab8dcf46195641c7b9b53e979334edff2d107938ff1fe361fdee3fc8725e7fa4c849ea24d4a9f2ae6624c3d50ec32ae1e9d)
(k 7 10 0x1eeab04ec1d2a49c7f0ab4ec1dea23b1909f2ae373d1ee87946f544ac448c5890f4e84ec1deeab4a81b4d626bdc1eea58eac5eac92362261e1270f94889146a18a91141c4a596252cb4467a8911227e2a83888a5298a250787a849792384a364b60e0c7312950787bd5eec3))))))
(br 79
(br 154
(br 81
(k 6 9 0x23689274f70eeb5112808f5202897bb0c2262a4ed3349e024cc4c9133b7bafc449ea0c7232028cc5596b11113dd1b1478dc6448cfb09589114559210618d97151064259719063296668dc4512c5)
(k 7 10 0x91987271926297e2c5973308517ef5558b1658f51fd871b1924cd7e2ad8a24cf561bdc3d4cb998870633892252bdd863f49fa4e232a199a4c3f542c35f831a251912a464809eaf71ea8cccd06cf08946441c24dac558a5c46d9e80884c95017b84591d7bc050a19f193de2203ea7b199fa3646c8a8639eccd16cf3dd42b5))
(k 6 9 0x62b0c97a9c60a2b272233314e6299e2fd263fc9e97f1199a2c224c5618d62c51549d2645491c651111161c6d9e1265599f1199a5c16a9b212c59189326e3af7))
(k 7 10 0xf729c2958243d7ecf1623fd4e9992f48dee25d1b3dc0b18da5e233367a6c43c87a22c50c97bb34c621ec91077bafc87a4688b14e6ab0c131488a0ebf10799b3d1630460c25ee31462b3ccd1fa5399ec187a4c31a4648c99bfe5a48ccf08d3995131bfdea10e4fc1c67e87c1d56731337f883c3d3f5593526aab2c45dd5f99a6d9e638892d3d494c251d1fe67a0e1b49ecce7f110a52b4b188c3d26bb)))))))
(br 137
(br 93
(br 104
(br 73
(br 127
(k 6 8 0x18a8c91a3dcdead13f52c37d5e3222cb37ea749792127f2506f98bf51da99194951a17c8e9fa892ce7aa9)
(br 151
(k 6 10 0x2245f15e2a4be5b119314fd17d3a3f5523f55e830af276ae224f9b79bc596325789d2bdfa244a32ae9fa758abf)
(k 7 10 0x84c7c4b55e5fc1c0de8b4e95a47d1a2bcafa866f54bdc8c96e1524c9129cc7dfb1d15a598599fc6f4694b47d071465695357d5c4493d5795b3f62857d1c98a771f7e8af47c849133f5bc1424b3f16e7ec7ea61bc4eafc8f95eb715a2b55e4eb14b2c644e95efda389f8fe2757e57b145f95f1923e57bf676f9)))
(br 87
(k 7 8 0x3153a4cc8c3ca32629194c87754ca9b15227b13a7e89922a4e5f29d3789d254549157ea44ba26431506951529191aac43e52174458f63291527a94be4dead488ab10c7f1f28323a969c445d2983c852ab7)
(br 143
(br 91
(k 6 7 0x3d8fe9511a711f28b87cd95599fa1c4692228d121ec7ca7e874a9a421d12468a3282abaad2a4fc8bc852277)
(k 7 11 0x45d3245d4e1fa9d22e8d11a99599bc59887acc59d7d1a6282769d27a997eacdfe7b0de04b569c45984b1bdf28da195228c63cbd1762860cbc9cc5c4ebe5fa304b33e48a89d7cb148aaa44ebf5fe8727e8a84a9de467c87ca1c919f2772467cd7d1a14723548aca1c6f628891131d45c4ebe5faab))
(k 7 12 0x11aa91ec2054625e5351583bfd52870c52f8c748e1e3157eab21e43d4643d3f5487922d3f4aadc2dc4ea12ab9ee6faf9175f8b741480c5c5bc8e7e2a4469527ea1c464fd4e9526f0deb79793f10f4692f7e9522fe8e40a1c4ea7e2d454c8e1eab1019f91d24260cf61eb79d9dc4fd564fd860fd60a0e879792f378992ac7b4bc6f919171bc4889e37cbc54cfd6f2d))))
(br 84
(br 86
(k 7 11 0x4cb2c8888d3bb0c5787732c839f2afa588b9ae462bc8f1968b0f9299de1eb721e4262243cee14744c2429d098fbe47cc44b6870757f9ee849293e4ffa585727e8f97e1e212f92cd1a27ec308f449664bdf3092da4c24af9a996614c4b8b891cb4b642459c7d2d3b91711a4cc8d5e252f909959bfc48887acd1a4cc8d961ef1d21f2f25659bfcaba3e97855424ea4c8f71663bc7c48533a39ff6543be5266f)
(br 98
(k 7 10 0x444a727a32dfe2be2e6f1063f8de1128388b0c22d0925a3e67a6f21ec394884abc7f17c9e9bcea9306f9e8471fe529f3658ca0e2231730c849869344a1c4650647ca51bd114387c9bd09498a517d07459171bd094788f1bc84a4d12ab)
(br 74
(k 7 10 0x2470916e7fa0f17044bfe66538898bbf42dd078b8997f88b11eab1565bc3c4cbfe3a10ea7265fb3112d474ea13a8b3b88728e9312347a36ab95858cb4499569d83c9457d4b43d26266f95b834adc9321dfe41c98be55620e17cca9312643bfd322dd4f3d)
(br 68
(k 7 13 0x1bc7ea1c37aac8e8ab7e861bfe5a5b08ead50945d5622cb55b9863f51f4b4de770de5bb2c5588f8490f3fd861fe3f65f4115d7ba13293e4de9313a30c9fc5d09a6917223337e94b4fd294ce3a424c30df173fe5b1908dcbc49c3c266674992d3791143bfe5647422d26ff4467e0b32ea4cab10ea70ba88b0c4c491ab87b93b31245338f891659bdf33d)
(k 7 12 0x30449995151269d25224cb72ad3a7725a5792655cf74a4ee88cac4565a2ad3b0723a32c45ad5fa24b5724b211f265bf53a4b49332d1199824e1e9d4752d9488316e55a3c55a2c96a1c51e4a84a4e2a2bc37a0c9695e2dd968b12d29c772bc37b2e9a59a344b4cb1bdfe45d6e8f07fbe6ca4cd0965a4ccb19)))))
(br 124
(br 98
(k 7 11 0x2991f23d5657a3445ab49d0ab21e4aa5069116934e84192643c9443a2d4a414fd15e49cf52ac1186848ae985093f4889b556444cb11693568fd5288b843c5e76459a53a8911a1862fd1693568a6a354e1172da1c2f90e932bc1bcbf438fd4ce2e694e86f4cd1f0fd88a1d4a81)
(br 140
(k 6 10 0x1faa522e9989fcec94d5ca592a74919fe3f494a6651eca71498fd57996991266594a4cc7e9dd3a8922243c6f49a2e1969922aa59293d13a458de9332e66ad)
(br 126
(k 5 7 0x9ea644c94a8b2664ed5747d3398a7490a828b93145e3e9994b2645b9fe55a9c45cce7a95)
(br 91
(k 7 10 0xee9d14a47d3a8909d9293321e90a668b23e34996a79ea546592a43c6f30cee21e90abccb4588723e92c1466cf457927150af37a75020de87ce52321e55a4c4552924b3d37abc9ea2a21e8b1be52cb4883bb0c8b14e4cd0f84a344ce7e87a3eab0ee659bd12ad)
(k 7 10 0xa509366a5424c45a1281328c345c44c24b624ccb378871bcc33cab49884eafe4a1097ba4c8792f37b2c24e522473fb28ab47c934ec942cc8b49c555a71066cf52a09da6cc41bd3b3d4492311e8faac9ec3c659266f5689d29cb328e40abca686f2667a8906d26684e364a3367a951963fcf622c994391147d563dc59c7c59abc87a66cb37ab6be8d)))))
(br 99
(br 98
(k 6 7 0x49a44425268929c1fecb378912228943ab43f8de22e792250e25e7f9e437a2526a520e9192d24d4a425230df1744512ab)
(k 7 12 0x8ba228724c56b0c0de499094b4b73144915534b3212968f24096d5a8d11125556112ab5a9254b5322468ba233f126f74b54a0a688aac94a5a88b0d5a7104487d92a12935888713f4bc6f3fe92455028d568791568921c88a2c3e8e244a4c389132d5281b69a668898ea4c4392f3788b7fb2c7fcb533192028c9164bd171568b4b51215344c7c97c0532fd))
(br 89
(k 7 13 0x8b09fc252b2322237c5c3e94a4a8b14255a931262745393f43d3a4252a7b0de999193f8b9c49d93f2ae6f9191f23f3f8b89fc441be0a55d0f94a4c4b4fe9fa1e2655e524df230abcc5254467e27ea72ae6fa4bfc96c5ebe8d1094993f918cb09faae939d8a5102ad438cb4f533250b24388765a22b57f851bfc6f2be2f190994984f52b49464438de29c6fa4a24997f89cc062efd)
(br 139
(br 74
(k 6 9 0x559c411287828ab28e5a8d2665fa0e2752d44b144ca7227296a1cab44bf43c939578919831f21280cfcee48d5a525294260e1fb4913f8e9fb1f4449487f4fe3e1acab10e8399cb512b7)
(k 7 13 0x2b45ba74a515652d6e5285fa744797e13d12ab296a534cec225563145ba253a5687ea254b2d112314895595a3148952c44559822ad013f48396f2152abc2de7e4fe02304a5a941fe895190e5fa7420d6eb11199f89fa945fa7602779d856adc7eb1491c055e4fd474ce222fc4e4da52ab413ab79fa3a7ea263e81))
(k 7 11 0x4fc4795f574cc9286096e7b0f21e99c242bca72ca7222cab29d124cbf43fca72950e2128f2fcff3d879294af425262125fa2556c50e221ead5b8a521e5786f65a458a1c4fd2de3a2d4a50e25bab44894ac5888591c4ad3f44e94a32d33197f89348c2652655a46710ab20e7e3fe4a43cff458cb53adc2fd072c8ff48cf2c50a74e5fe4cbf52b21)))))))
(br 101
(br 124
(br 123
(k 7 10 0x2ac05f51a348799a639fd5b43008b619be62ada68a587fd34dead92826526ff2ac49916175124850f1fc4a448d7d166f56b0e7aa9063a9c2b50ea37f82435f9ea2c3191643a8d8623ca3256af31d56c5)
(br 87
(k 5 8 0xa116ead09eaa51991a9c254a5a364a16f4b43d161ed4e1ecab27cfa2b612c5)
(k 7 11 0x212a9152afa7c314a393e97a4c97abeb70569fe6eafb0d528b1418a8619fe7a9992927a2bf3d61b14575599ec5516848498feb307f49ab49ea12a766c3c47d153c8a38ad7fc544dd5f61ccc499870f4584a51556aa6121865687d30d0f319e424c5687fafb0c9fa58c387a2c4488910e7956c258aa3132464fd50879425521171504faa61245a9d5a22ca10f284aa442512ab0f284852e8e9f45ab58ac7)))
(br 99
(k 7 13 0x11f2322b58b2f12f43c36919315131541d622764265f1525f07109878de89548a59131f43d6693152569094493b23254cbe2a52e0e9f056913318f8af0ae49c3c8ac7c62bde762568cabe8eab08cac5013155e4bca5c3d4e51c53c3d1f5591f15f0105b1fd1fabc253f230a5cc515539013c815a6fa4a3254c5499968ad405164b46281bd129354cc456856d74c5448a31129354c55eeff)
(br 144
(k 7 11 0x10f1171502d56e7f548878df5f45c1caf95f879074f602b322a22c7f166af80837d7dee3dd1505ba2ca912653acebf3d87c7457e0f111461324fc055e2021675f9e9fc8095f9ea9e1f2316224c9d2c6321f58a315234569647d010a754b143f917070a937ace362a519314a6c04549171587818ea6518ad4592624c8b8aaa5eeff)
(k 7 12 0x91a527f13e06f2aea62d676890a93f96aad8f88b7fc6c8f923247094f88ad5dfea314b4e919539012753eaf062a7448d6a4e92949accae91e2ae66539093fd26a9878a3aa44cc59a2b0f54a4c24e1e43e2a99a7443e5e2bf0f7fa9c4153e4bd0f54b151616222cab9bc7b62d1c43c7b91a9d5e037abd56a913154bfdef2b))))
(br 85
(br 99
(br 98
(k 7 13 0x46947230fa4684a46945a84a9988a39197c47d1a54a2a0a74724d174467e2349f28e466d12a468af1ef3b2851145927071fa4e531508a6c1c919268fb451a1e41e516a156be40fa7c9e5260aec94fa79468f91a2a912679438a10af298be7945a94949095064621e8b4fcf7a693922f3f22e88a2dfa1bc52c5d234465a89)
(k 7 12 0x9512941d2a509a29320eb113f8aa3a47d3f96a245396247491c24f98f8f928e8795f6928c56a362a15f2380d0c23ea7212b14555a555312830114e1e48b9f5632566892ac4509263455f290ad3464715a691f4565b2724a4fca79989343c49abe5243caf276f948e2a24648e7f4d476031914e1f2936891d05b9fce48bcb49f9f331448a1344898a84fcaf27f1f9cc5e02fd))
(br 87
(br 104
(k 6 10 0x992445ba544892a6b27e648c93588ac9c518a55ac64a923afda387cc9ca91f2fd8fa742a62a3f4b77c94a9311620d421f54a14b425474724d3a4a4a51061e5472327a7ebe52ac5)
(k 7 10 0x16b2114a930faf70fd528a590b14232b13e8b15089d0fb016488ba84c962a7c4056e4ad8a3dd01256c5528fd25284b151718a92a2f2183a54649071fb1120e92a132345d8aa916e8c866cf52a4f42556f250d649c653a0952d67d93cf5257b8952348787d1ecb651a741a48d9291648cc93ecf449cde8fbf58af9))
(br 81
(br 124
(k 7 10 0x84afc5b93b27e669d17e4f84ed168924e1f1525227e66424bf27e4e13b4595384a4e1ec518a2fcc922ec53c85ba244686721c9f3e89f56b1612192fd13ec50eeb74ec7c6493d5f884a3c4ed16a9afc4493d42a7d8af7)
(k 7 11 0x2dcc52a42dca93167a8c8c556c3c62915458c57bafc889528c9fa62a7c1168927cadafd8a27cbf808b110a4a5124a682c54064e404a52122fdfa9da2210962a7cbf96a266625a892474b8fc5c628ee3f49d1094a8969a51250b143b85f99aae93a4d7e0af3b87844bf448ca544ad45488ba25fac91261dc8ed4d1744adc2953148ea64f9418bb163ed1))
(br 69
(br 123
(k 5 8 0x49942bf15a9eb35f32711264aa42853b445f2c5)
(k 7 11 0x18a1227ea53494457f47222242bf444f9838bf4ed2d4462f331337c8a10c583a4d2d9486288953c5c53be51e18a85285114f899a7434483c8652889292ddf2935fc9c4ee3a2ddf2113111f2324b588cf54e474f923aa9276b58a85bced0517e529433f59229d6f17808891fb0524229dfa99926f90a5908f94466624d17445faa962cfc689268288c8de9d2a6937c8c518a233215b8b70bec554a4e770f))
(k 7 14 0x82a233f152274a92d5662d50568c7c315234e8928ad84a4cb51268fa756629c315264e63e99a75f215f48e3e9d6891f2c44f5f29db14648f962a4d5248cb33e462891a851f24d6617e71234fd0c37ecf461c6437926c57c91d48c91c7c4391f3bceda29d084be523629862469d27a94a3a8968aa4b70f04f99216d7e2b53d66be64e17e3789e0f65b4fbe58a4753d142c312510b4d0ce34cf5f288b1552f7)))))
(br 97
(br 69
(br 136
(k 5 6 0x2fc5095a284ad22552f722e2fdf21fc43a2e9f0879e8837ecfd52c5)
(br 150
(k 7 11 0x57cbf68cbd171422a55a2a512ff06f509a226620e6f2fe4ed131d27290449fd664bcff54889112a12b58e10eaecbd29146498ff0568c5421da241d2194824c7f9bb460a2b489266adadca58bb140a937d7cbf68a3a11256aa5fef7)
(br 80
(k 7 12 0x1f282c5452d2731d15a394999c648ea52a915251df2829178088da4f4724e879be524bc9797e37ca5173fc152811bdf294d96669d11522af94387ca93158289398e6f2fc8c9521f254d2ecb0f94a4c3f55226687b448aaa50e4cc484fd9fa661274d87a1df21bc1a53abf0f94994b0f94840d34fd2962e1475924e0ac5031aa515495f28e94943c7cafe52f7)
(k 7 11 0x10f31c2fe4e99a7ed108954bfc06fa5d7d2f2fda23141c61ead90ca4638a6c9cc768c142949d68912274a5112a96286527e5b1ff4b0b2466970f0aa48afc489526f56be428d3d7fa0a3f50511268bfc4bcff688bf45d13334e8a97b8a32a58a2d4a514654bdcee4cc519521bd5aff0bf1bd5af927e5f93f31e5e87054bdebe978ad266938e27ba757f2927e63c152749))))
(br 141
(k 7 11 0x7f15a62a8c6296c3f8809fd6a16c949fd3ab31461124a542874e888a1c9f6291d3fc4bd29879fea14454e1ddee11d4467e89222ad3faa4234895487b4e9294154628ca6a7aff4150a29cf705b42a52829fc97a8e9225ea320a7f3de5ad1)
(br 149
(k 5 7 0x7c9533d0c12a54ea116654a4c43e520a950a9c5994a5092f54a4e2ac7)
(br 165
(br 45
(k 7 11 0x45d29598b32b5f245c94a2f2768a748b9fa7f9577caa429ca16892929c9354850a9c82a529359c3c949296084fa75f2f72629f88ca85491128d60a5a948a112646542c1808ad1fe94a35eec70936387ca8463a344b512a9315fe45d7e2b43e62a894041ac8996b153ea3)
(k 6 9 0x7f3dc278eea31427b90f51b44305261a244a74feb310a18aa924ed1968ff152f97b84ea5b170c57ca3c415269f22e315f2ff518fd20a9f26296bfd8e6b))
(k 7 10 0x3e4b73049d09d5993e5b054cb62f3312d8b8892b42b612c57c84252d93a7c93c8da2a3091a8c8ecb5114fbdc9792f9686f2532d939fac713a87844a750f3dc3f98a212bf93a1e1fcc57ba8df214a5093af71ee87a8da27b)))))
(br 89
(br 128
(br 157
(k 6 9 0x990feb513ad104f93ad13fc6c7f849c64fd2de7e10e5b9fcaea4e1e8b0ff4596a1fa8cad6428b9192335716ebf17e7f47c4396f0f68a8c5744eb44f63f46884e94a3eb44d7194f88b2647eb4526af)
(k 7 12 0xaf91c9c828849fc5b3461e4a4ff0b768c8d2716f0f5193f20b2748d5e7b20a63894a0acd579054f90f31caf1469f146334a13f8416928d464d1579ee4631ca347c4a91a4f8d6af8bd2c939299098e41482cfd0f5b86f16ebf20eaf8b85256f3f7fa2c0952757e87ca428e9268c156e344b7465ff1b))
(br 138
(br 127
(k 6 10 0x3fb46765b03f87d345265b9db1ca487d2d676a31471b08dd1ca75092618f498281427f3d90e499641ec9d24da28531e768b)
(br 145
(k 5 10 0x24a68c3cc709f2d846a9c8ca74f6af16a23e8795f3d4654e2750f92a122dda2a3)
(k 7 11 0x13d3464f051054fd1615792a3255da32919268c155e10ef94158e930a7424d182833a761e084c1692689fe3614ea106944887c7c82d2d1b5090ad151882a145fa1e9345adc11924d5e63be64a21eb720e9f883afd8e16f5d87a4d1631c7f2323fa7d6a1465494a7f15e204fe9f1524587f43d46b70a93f55e3f4a963a4da33b)))
(br 143
(k 7 13 0x31d271825aa1e48d5e10968adc5bc9c918d15bd6d467b0fd9f83f4f6992d45b8a33d93ad187cec1ec3d9fe464a50924af904f9ac5b51923a1c151a2652913f059391721c93549050c74496a1eda33b0d151c5dfa4252534494a0a224ad0c22854e68b04f67f14e29d4242425c5d120d625a25a2a35bd2c445fa0d17ec153e2121fa9d28e9268c156e2fdff1b)
(k 7 11 0xa992c6c3f9fea309dc65fec71055791b4f84164f5f20b3f1f282c3d6e49d3f43c28519344f6af9187b2dd0f29288c6dfe24624ca72dc3c668fa1f4c1334a9928cd539fc48e1e46dfea358cf445c930b7a59172d441526d193d7cfe45c22d3ab7169485164652763a4d7e52ca592752cf72329616e4652cf69d05bab87ccf4d19383daaf47a5a4d5e0f61ed4f230d129d42b71162644f60e8b9da4e1f29))))
(br 104
(br 91
(k 7 14 0x4cd0f1272be4655e760952158aaf112909931fa59ac2fc62abe8e1dc3f4a282a7e3e17e57ca4214af425f282b142153f1523a5791d5fc044553d7c8639492d424771929ba7e0b1fab953224a7879ec5789f2fc62abe8e13b3fd7c1a652bf4be662bc415fa09aa4a269a4a50596afe4e1125758b3b87a2c8a8a731501a691515f018e91f0fe44afd0f9488ea1244de60b1b)
(br 73
(k 7 10 0x2a4af0f92955ec721257843d1df211657d1e0a0911e62a1e5f2af9d93b1173797b144f95e8f88a9e4a11ee6e28e97abe8b15e4153f4b239014553355c2f87ea555e0f2952253f3b2db04828233297cd2cf70c55265282a2e8e2f7150fd6493aa6c9d339787cc64455f282b1676bf)
(k 7 11 0x29cc54583f53a7bad42353a2a487a3efd448a13fb0412ca53f89d0b6c13de3e324a587b1676870f75a87f6098a2d4c143d190214c6f752d5ec5919ec5f8fd608fd2a47f8a9271f3191155a9825fbf53a4f44ec8d4ec6457982fd809237b9230f73dcec0c2834a922294f948cfaaf1928ba467ca158a9f)))
(br 124
(br 98
(k 7 12 0x852129315aaf11f438af17e56c253e07d6095ec727cff4987fa4c6396e4fabcd74b2325f852dfec13e87b95e635383cab4bf849ec464bf2b64a4e43494b4b29b338b88724c5fa24438639ea3224d7ec13ecec448871337ec5e2221c7b5089f2dd5e17f3743d531054f9192b55e52d7f4724e9b95b8783e8f3414557f2f4983ea7c878859e9944f95e87c6452a245782ca4e1ead0f64f90f26f4b49afe768b)
(k 7 11 0x2b429c9324a9e8932be2a8d0f722d0949aa55ac923228453a1289548a73dd5ac708724cfe24d1a49414e4149cf52a09d9287b22e2b6127648cf61dc411f5273d50811e2a7d27413d4cef68b3ea9e32c1117449261ee8b4ed173f892a4c49c563245c24d17157eafc4a453cf52a11f8ba75094490929cf60a72767a9517e879274ce9288a2516b7))
(br 139
(k 7 10 0x1628098a652b431cc5848b73165a8917b0bf93d6d8a314fd0fd5fc9e022d689112fd2fc56844adca562cb46098b1199a2c465622b6a6dbd8a0b731460bf5128ca0cbf99cec9485bc94ad8f8ad6294d809394a54918a2fe033b47c7fa5248e3e48d5b62cb51215b1f3f416e5a1a5fac51fb01529012521a4af628ff80a2c4051a3fd522931f405fa23e7fa1c368ea9f6296d834b)
(br 99
(k 7 11 0x15e415829348c13949b054eff1fa478c557a5e0af3ea5f4d15a62c153e4b43eb05fe6b03f60262a32af2327e95d62a8ebf498f72327ec04a6a2282b153e3f5fe8b0f756952455fa8c88cc945f95a8c91224c92a32ff609f45797e438894fa2d8b3b)
(k 6 12 0xc51ee45afc116a962845b142be8b7ba3222d8abf49cec7e87eb16229f0af2fe02314295170194a22b70bf7e95229c999170128422ca798a556e2a4928fa9f62bfc5b98a3fd52404c53dd3f23))))))))))
(br 123
(br 101
(br 124
(br 149
(k 6 10 0x7faec4a942af29a969214cd152670f9ea4aa924284a2a879fe47d151270f4692f3fd364251f43c2a70949bfd52ad0ad848cf8a8872accf3fe422ae1e10954b3e66c5)
(k 7 10 0x11622d5b0f21f0706331d5656831cf5331f0c55795215aa94991118a56c55472506311ac77f90f6189921e95315764f44f61f310c350a2a84c9552484a32228a915484de931464de228abfd0f20a848ff63c7d5b43152628ad2ac6192567aa49e27a1964ac30de84a2287ab51624aa9222ad23e87aad8f33))
(br 99
(k 7 11 0x40a573182a1288856d0c419473b8aa1c4ec839fd622770f2244be569dc549dc1d529322a4c61e2be0e21e9395888a250799aac1ea56cc61e8f94d8a94d24b15152568892b56b319d843d12136ad13662a9cf67308954a4e56ff)
(br 84
(br 149
(k 6 9 0x4962a1b6132f1253d53d97c3c8fa1287a2a8eaac87a2a848ab1bd1543d0994a3acf0c64986343d1d4251221287a4d9eff)
(k 7 12 0xff0c715133888a11de1e84c9433cab252c38aa124ec33cc661a873d0a38da864a586892867787cc4a9837aac55916cf998cf4a51b61c1c4cd860db2f848ab1434b91631b0e1e43c61c6dfe24c94a1e8db0e0ef513b87a2a8390f24b1541d562870f45497a37076191509188c95076791533c1353d314c6618a7b0d2567c6dff21))
(k 7 11 0x2ac6324c57a5f0925f0f15657a1e21e9397c1c98bfc1b60a18c9387b3c31556132bb9895315733839331769967827b4309a9967abc1c49b4caec1a4994a54209167ca43eb243fe628393b50d9e9980ad44c60a888938a9153f83fa4cc39387fb0d36ad0979e4c94398667b151721))))
(br 97
(br 141
(br 104
(k 6 11 0x11a4ea9c9f12992a6c852e224aff26b1567a528290542856c1d013bd2417e9727e0f2d143879314f5019794317f079497124a98a7a17e9d9aa645397654d35fe27aa711a62a8cbb3060af5)
(k 7 10 0x770ff43cc694a841163bb3d43250929dc4b516a167c1c23463265fe2a65350e1ef50a192883a6e630c92269aa57aa7c2b2f582a224c5251422fc9f4cbd66a26e64c151108564a7d8a1dc83a22494eec51073bab49892e136ff4959e83a8483a1e25d0f5389b7fbd55321))
(br 145
(br 99
(k 6 8 0x29c539ec25b312223bc951a25b310ef2554aec27d0f989111dca192a02ab10598a4a22325404fe285114f92d47468c140b6753b94325405fe9b)
(br 104
(k 6 9 0x2650533c519dc28e5a304a928dea9f1422a5ea125406ae5b4fd2c2769a948ea28d9e27e2a10ac128e0a9b15a82a0e33c8299e4cc943bc1e5a2648388350e1e9d08387aa5eabb)
(k 7 11 0xc526c1ea5aa6d321ac9b679014fd57351214d9760e27784a1e4f43b92d62826aad433583855a84418831dd56071849dca119f114dcfe4a212a327d4b09a949113fe420da3fc25119fa6c2a6a1a0e1e286839faec09e8387aadeaa925a8789f82855a7e0e1561fd373f27e3f8997f9dc28cb650a7e4af9)))
(br 136
(k 6 10 0xc525a2a67a20e7ca1d29152cf9292131c94aa5ea8b18a1fc9ba7d0e25aa931e5227cf90719baa59e9b27a27cc72a5ea27cc73e467aa64aab)
(k 7 12 0x2a49b15263c9490844a6d8e28c41a7a519ac51a6d52f526a14a50a6d8e29521135528c14db1deb012020cf54a6cbf0cf5493ad11f2ad15233da234451ab5f32d928d12a468ca45493b357ac2431c679566385299e8b68a864a2acc7345eb0f04bc850f458b499f214d863aac9b9494d4f5494b467896aa50655c95f307))))
(br 93
(br 145
(br 104
(br 103
(k 6 9 0x9957915125848f54ccd53a7109143c2466b07418975a93542487a12f551a341eb054a93245451c253a9b11e3b95ea9)
(k 7 11 0x29d1b1f13d3186346bd427612828ad2129d578634163e4152d0a73190194a0b1f122414da87bd51a13a38c7c87a02af06380a0a56c8350e1ef54c9bc8f94e3fd1f5a83ea655e2d4958ee9d0f51dd3a24a96c7c775683ba749957d0ce24fd051dc519094145b53c7c4186d43d4e51bd51a27e7727f2d14ef509d2354e1dc8aa0a5f51c7c4853a0c7154150948abd8a7b))
(br 84
(k 7 9 0xc51219e95a99087c7cdea727a56ad41bd5a6294d47c63cb6630920e848ab2293a0ee6f11eab628579bd5a1366923e4ad5e43cee6f08f838eeab0b53b8af95b3ce325037c3c4193f92bfd32242879bd4e43e12f5)
(br 99
(k 6 11 0x848aec7e028915629d4a4b532569c40678fa9d5a106b51465592a4b55b0929e62157072222dab4529de4a8d1325aa4a808ae9b15620e3b9e64a2343dab447d0744aae124454ec5)
(k 7 11 0x31b3e4b071362aca762c1482a4a2bb357ac3c4795e7a91f3d52d4889abd61f091ea3d47119e9b4c8f553c84276125384ea22a79e847d119ea9c96c252a1158fa22a71361332d38c255a13141502a713a4151a2755709628578a72da3416d1aad25a1dc8a9fe9b15f07468ff4e87b2ac6f1dd5a7120a7f90537855d5e53a34c655b164af9))))
(br 149
(br 73
(k 7 11 0xde2b4f587aa4548a9569097a84e952cf689c48a8ad2a4c78484d867c550938a74454e2ad22aa968d248389b82883b1e121533d3d61e9525e7f8cf4d90704eb3e930943e6a2521c4a517ead7cc5497c250fa1841d099790967d2cab43d5325)
(k 7 11 0x7abfc23f0943c84a1ef95587ca1c4a98a54cb44698a21e8754bd5fe43d0923a969ea84a1ea92367aa1229c9523e57b44f587cd4242a782a124e54d4d453cf4f587b14c7531158f89aa0a958790f1094ac7c84d265e0e29743c21e9512ad157a5a7a98d9f43))
(k 6 9 0xab41c3bcc525125559fef521e2559e4c44cbd5259a8791568b6290f2621bc8b7abfc22d2acf18aab54c842a49b26a4e936549dca985318e86af6784c6a66903791aa7a9bd5fed1)))
(br 85
(br 145
(br 99
(k 7 10 0x13f43c539054a95a22a7d29c3cc258b1f23e47e125361f3123e518849dd8a4dc0462942152950e254a648d3ba563155a0c53dabd3725071234cd9a909969013169a0c557d3428477878de4f861579c64b07)
(k 7 12 0x26c87a12cd1072570f4266ac926241c23c7957c2656c52020fa3693b359287d1c56a4950512b0924a49458bd6133566812b07212f50f5368fb0131cd5924cd094fc4d612af2748aa1290a8d8a9f084a549ea63276491147c5052b0703cc7d252984ce3e6f27e0e9d08d2761292abc84a3e92a8d8af916a2564a42484bd59212da0c1c43d061b51f251ea1b65a43d254ec258aa9))
(k 5 7 0x56c648f2c51926296d43c3258b0595a542a663828c990888a0e639aa7c8793d839256798aa9))
(k 7 10 0x12f43cff16a92b3c628c52fe629293b3fdea9f1162fc9567864cf4bf3d66a4d9521e4c914ea91312950e565112959e8b0fa4051692a7d8b210c526d5e11a1934d62c043f91a122c962c153e22d354544d8bf415164fc9442848eba7d57c059ed1)))))
(br 127
(br 101
(br 99
(br 145
(k 7 10 0x951e4cd212a316a5487f569471516b010225471f548feb113e2131f51b143d8c526844c0466d8cc6a70c54887b4a93651866c65254b451c543cc151a4649698c575352564a3e63351121574f251c0532bb)
(k 7 10 0x5361301454539265362a1473580c3c25ab30ad66be6be3e6971f0b129c544f62a28fd2ea6bb3983f47962aa444aecb1498a8aec4c89954ac5672b2320834c96b191ea87866ad633515d95148441d19b1a0c24e0e7cd2e3e23e90a4a7d62858946a4a4a7d2d456a2e2b3b))
(br 93
(br 89
(k 7 11 0x10e9926b0f089235524d5326f10eab88b264b52391f4945ac6458952465324f24213b218cdbc8cd5d064845aa9f3587cec538811ed3a1627f4a85a9fc87a0aa71526f4689ebe49092a58947354cc8c2d9052c53d3786f8d85494e3f4a937cf458d461f2b)
(br 124
(k 6 9 0xad2a413ccd28e3287a6492a328795a8b093212ada5a1f2b276424a71bcea15b0921ea73188cb34a354487cf53323)
(k 7 10 0x4dad441a329d232ad0ad275014f4cf8ca64919239c8f24d53220e732427ea1e9307b87c8e569510f4653228d6a13d67d4c6328e36254c53d4a69326f1624a88951b3c9e92a2054663918b519e8b2a62324ab3d171b14e5a83ca333d4cc8e422a66313d33d0f4786f4dc8c212891b4cfa58cf87a4e56a9)))
(br 141
(br 89
(k 7 12 0x50933210897ec145959e23e890fd35a9c0f28b509121cd2acf9e962a912316d0f9e90116a45cec9908b5092a22e32cf9087f23490adcfd82a741169d809621cc8b53b34ab9012861fe76cf878809fca715753cfe8cb3e46a3)
(k 7 10 0x2c44fcac28e3e80851b258a30e0e404c59184656a8b67c844f94e0a737d4ce62c4994849f51828e9ac5618243232267aa714715087a8d8653b14c626c31a9c90a2c09d45a84c590b0c9295d4967a236324c52518b3d1171990a8d9ea9))
(br 135
(k 7 10 0x48c91b151524a22e7a8cb3c80a2a2759e13a7f146cf918a322e76b316616f0116acf4589ebd50191c8416a4e916b3162a953853861a128949aa58a1529307b4eacc5996a4f5528b67cac5199a8a8a730c5398684a4ca3629314644ad873d0c38ca8d9ef9)
(k 7 9 0x47cc64dd9eb323ef90b519f213e6322a49aaccf98acec3e4b32329f8a818cfeb3808b31329f8f884a42a90b5264beb367c8c18aa9116cf8c8c5232cf27e461fa9f8a82b517150f32312d1e55245b3e4246456c7df34b)))))
(br 93
(br 149
(br 122
(k 7 10 0x999874b20b0f4849f8cd369199088927a997e8589333d5461eb309b568c5528c5488a529ccd44962c708d5389b2341bc9790a7afd4c87921e7ecf47e98b214eb448d8e226667133072a71b4d830ce551344539a28921e994685b25d3927a1ecb6344a74692e8913d87a65fa9510fa888723c21ea661c6c24d1b07a58991666f588a3c6d079090721eb310f59a0e7311f2326683a367e91b878fd88a267aa9)
(br 73
(k 7 13 0x1a2fd2a49690e20f1f15b115f99a71044cf4c5878ad31497a420de9d5fa0ad18f854ab454b16235b0c784905688fd3164225ed118f098c87ea24c526682ab6234920a9692123c2a4f24151a5a48f07af93312d52b1d7e2cca987c947ea42998828a98ea426715c4d9526521268a369641c5498b210f62360ec7238d147446c2492a1299c44b64cc8fa3a88bf4444f683b1d7e5453d0f64795184c461e95)
(br 136
(k 7 10 0x15a6292a9712f1b27b0f17e3e61e5444a95229df33d14e5496ec67309b2a55a3e52a678ad0899eaa50e18a9712a56b342952abf0894a9f2254ad10e8954cf4c73308f29e1e3152ec31fa294ad254c225562149aea5abf415121c4a719b251fa92a56a208d879fa9516a8914e5aaa67ab3)
(k 7 12 0xa8a7b23121a3aa29eacc618c75989512afd10746b1ea231495998b32a47ea66959e863a7b2309d254f6b312b332dcb42957e2d52e2d4849a2978d8712929e9827ca549ea9c3892a53829df3631827cd2c9b5339834495b1a5ca70c5829ee463e49eaa4cf1f283a1c4ba425244392e9529e7a639987b2429ca6a4b505484fda4a7b630fd9ea0a2d4fd5f882ad4fd4bc6d671f))))
(br 145
(br 122
(k 7 11 0xa72644d53226b014ce931707d1bca7272308de79468b122e46cde53a266a3352127eb18c890c649fa1e56d3d90d7d32b3083d2c33a3683947219994b8f86f0a2c313a9f84d90a667aa90cf23ab7137674a8990f64ca76425244c51a99828952648daa446ca24ca767ad1)
(br 143
(k 7 12 0x146cf146630c6416a6d12ae9d932334c6f90da5a84aadcfe24a6b13b6d0d76351c5c66946293053db1c3d92d4d5394f6c6336aeb30957c882a0e2e4b58e4f5a21522dd2b1718a4f5123352af918a8cb1c58e7ad12292f1f263b34e23e44dc5d3a1ec12e27a35192a5476319b57599a4319f218da2292a319f575984da8ca599a9da0a8d638b7149b1a8c5bd2e2e5b)
(k 7 11 0xa90c29522e7ca2454a7a1bd3725099be67a13d4aa64b520a9eb46621329b1464d9354ac5c8baccd18093d4047d106b50a6a06031727ad18c8a326c9527aa927af91064db442373d2f8feb392867cccc52427ccf44153d598c7629092a29ea652b310b39950726d3d5493d7c883d453d59c965a69)))
(br 141
(br 122
(k 7 11 0x135a597f4926280a6466a244889b4cc847ea723c8fd4c93126a98a645fd262e951321133d8784ca3f5314e8ba8c4dab6c3a59352c5211133d37aa4a6a729a89e97e99998274992a4de2356e7327a2a61e63a984e9332141586d109acf53223458a6a7b2a28787845a1c7ea6a994b8fd4648c9fa9aa657e52531243394d411a3f549352a6fd4ccf4deb3)
(k 7 11 0x2646314b0c66fa9aa411a731054f52e63a9b449e882a5cbf3f692266422a66ab31521133d292bf5993f2ce331117e4da2240480a3321458a4bf498a0e136735fc5d2a1c492a0e98a5453986c55484f59e4f60b531524dceda20d14b9695257f3b4449eaa49ea222729ec05319da5b511a22425fcee62928a99ecd49ea6a4f62234471405259d92596c656669))
(br 153
(br 122
(k 7 10 0x2fccd132265fb2107e99ca341d322b61cec298a6433ce652d13498ba54334c53490758888d24f225a26e3b4b33512c710e4767a9091d48444c5c5f93d4691704f4192f217ea653ad1041d4996c5c4c5471da584d53f8ea228927f079e85a67e6d13a338831e546a541e42a9)
(br 143
(k 6 11 0x99242a90a621d4619e299064d24ea625c56a5b214f4cd31be419f4b2fc5324ea64853d2fcc6d112a293151a31d15233d074acb6961557ea745252b2d90c5c9082b49af94389725b4b33496c8526c7)
(k 7 12 0xa4c548aa43310a4c54a4cd5398bc04549f227a9b6889a8cd9fa0e0f2527a9091731418e4295838f94864b2d22a8ea424f4c74752180843e5e9ea42a927a9097ed1212f921e52b1e4a31cbf1a263c543986295af9b2c860e932922a4f99e83885b25b211c53656aa4334a590b1c2565a46a7a56be64b11)))
(k 0 0 0x0)))))
(br 97
(br 141
(br 103
(k 7 10 0x2fca317e4854a5a94b414bf0a7d96332150a2c5f94e0bf48505a4a5d42d114217d491a22328b50c8450c140e3494b516bf4eacc0c5284d3499e821692d10974db1416ca4a6d2e27a8e9344947117cba9d45a8642224408c6a10a190c6450c9546a9)
(br 83
(k 4 6 0x5b1eab33440ec6345c9ebd552a3)
(k 7 13 0xbf24227e7a27d7e5b28c90946284f55fa2c5369224b214f552284f5689492fe2e9b27a98a322b4549663aa2e82a845f91751a0a891fe92284bf92c5416c5fa0a9724aa34f8484bf4dc5c828bf52a5da216c90a5c27a29b5b909d52e494fe9b048d3717a4a4aa354b1428cbf5285f89b51c5c8c98b215089927422d3a50d47170bf485054e9211434ec14feb314a4c88d2952e4eb45eb01)))
(br 149
(k 6 9 0x43c4149eab653c8453c3d2ec52425a9214b8bf0f6445173d87b3c9691d7a91d43d119e92d4457e2b6fd3164333)
(br 153
(br 77
(k 7 11 0x63c047c8c711d9bc5dea102f531e02a322e25da2bf088bd525548f5689253d451a3b0163cbc274f5111474f33f54854bd51568915445f33d09faa49fab8d11eaa94b85ba4a839ea9d33d01458a70f301638a70c596cdd254054721)
(k 6 11 0x80a7c28deb1727a908f945d462034b639ac80854c7451c5dea494f51eb0197880c5c50b457e142568a4c551d44512a90a98ea2ad122a88be67a2dc88c9456d3a67c1c548a367bd47ac06428b))
(k 5 6 0x679464058e9b0a13d54e152a36784fa8c50b1e034b))))
(br 89
(br 141
(br 103
(br 81
(k 5 7 0x13b2028c88ca4b359ec3cb2a7a2864a4f49b808a18cc8c26536254892856ebf)
(k 7 12 0x2ae6f2432343c54d36bf0a1346924aa622864a7f142344a49c49e8292a12b3b878810719da657e8b27a2fe622fda2136b1212bf9282fe92d1494a78c96c4c9192664227a89274a18282db1945a84995fad42544e92b3126b2513b1907f22c994eb46422549929cb510ad11a27f1a25396c4b5493784acee1e8b9eaa49ea762329d11a7ea54e6071a4919509bc4a91950afd16cd))
(br 128
(k 6 10 0x12345d6ea3276bf1419d85a946991eac99285bbd673051125047ace5494690f16ca35b853d35498cb346696aa484ca749dad5a33d0ba22d9a1a4794e8aab344c8d19dcf468d363321)
(br 88
(k 6 9 0x255365bc7c8393b16f058fd2490a6a1fe92f51465b85b3f9532529251e4a27e51b354f19152334a33e87f10ecd136a32a64a539333d)
(k 7 11 0x3f49db344acf4a09a2344fd334a3a4c144645b4b890a5cbf4c9090fa848df4982a74a4868a33354c4a49a33b08b28e769d5f8d1292891351467ed26769d9e84491f4ed248f8fed182c541fa4ec84cd12ba4a83058f8a90a928c978f8a93f5eac910a2a49d35b44464fd448fd64b367aa7))))
(k 7 11 0x284f523ec7016f178096ccf879152c58e24b150ff011131f33d473b0998f99e9f9154058e9b1114596216d212d59e1855120aa725a66a249287b5391d4b552b16383da9c4ed4d4e82a67b4345b3e1f2b))
(k 7 11 0x304b12fc8ca1292b142256a464f5494a76098aa917e2556e588a927a8f98c8b53814f91a9d2a45ade02137010b554a844d97e9567864a7c438c6a962c845f8a117e95678bf4cd8a2fe2a246c517e50b3d15929354c448e92a1ccdea234b731462afc678672d96d576465fa6c6098a18a851de461829b2dcc52d97f4917e458bf224b633d36a124a9987fa18bf98bd60317)))))
(br 131
(br 101
(br 124
(k 7 11 0x424cd59c3c2ac9eccd5a59a5c66b1c11f13f1956a5e660c39eaa61e63a4c459865588b2ccc3878b313292ced5ecf19e4993e19e6f4589512b61a12930fd679868b878ab30c27dfa4f55a1bc9f55ccd2e246ad2461e666ab63890a9753087cf4fa5b64a84c8d5ec51262659e0b3a5c9433d6633d2624e1e999d856a4c43d16b704ac3d52cf9982b59b0916657a6646bb)
(br 99
(k 7 9 0x1330b38f90f4991199aac2a4b11e66610936a5ab11334269a96aa5272f0c547c87ccd5622a831113cccd3e3f454cbc3ca6b0f2962c6be7f1629f49cec1333cd344a56acd8083f9bc8f8feb30868fa66ab1528c8c69f58884a7c1e4f637abc4aa424ccf2ab6285aa5c84a549aa657723)
(br 144
(k 7 12 0x11f4a493ac4c52ec5da1e931634958b2f24acf22a678c50a19eb3e1ec31662cd9e314a796f2909155a0acfa98c533d871b12e5599e0b737a2ccf948bb04f6790637a2c24cc34593e31461a75529797ccc5890f4e825556a9678a933c4b49d54adc132a98da669f09d5aaccfe0c3948ab27e669d152c54b8b71279e929265ea8cac501282c516acf5787d152b507f67a657723)
(br 149
(k 7 11 0x449336286d4cd5a9703cc8d227eabc5797647c5db3cda12e4ec7cbb20acf5a8932ec4e91acf8791f13a5d927297eacc57976878bb3f4559665d9270fa08cf12667c3c628632cd9eaf08d67a1ebb9290f47cbb26a4ea5ac58485db3e669509192961c3cfd9e90f2bc93126919bc998b69be4acf4a8cf1cc1cd5649c3c67aec4246f91abd6212657d2c61845cf4254b14eda54b125424d217d3b5149c3e5ea9)
(br 154
(k 7 14 0x2668dac4a98cf91abc1235aa666193a8913ac513391bd45d8bb1ea9999cbcd613a1bd8aab08b99a4c92a66cf4a891c6c879094493362d341b58ac913343c9af50ab7aa7562a9132928873356a21eab33cc38d85496a57b3c3f8b14f59f1b1092d49967aee46b3)
(k 6 9 0xcf19eaf52c9296b2706f3f8ab1bcc37e8ab1bccd5a87f2dc47e76fd82c6c4b89d16acf5789ea0b012125ab3c424b580a52424b567c6cfe2d57723))))))
(br 97
(br 141
(k 7 12 0x21e67aa443d3a678679bd529190f9acf45a82cc8b509eb294e90f13eab2a4976290f5d862a14246467726a45d16a167c8411625c8ba3a7427542cf598f54b43788b7aa75a225a7aa742859e969ea8b8bafc809211fb494e89f3458a2844f8fd5988d3f56b4967856b457705)
(br 153
(k 7 13 0x10f33cd119ef922a96c449a887a1c7aaaccf1eb23548a90832ae4a91a1e9d33c888cf49aedf33d0c527480b1d362d46889354a5d0f458c72a4d1044a0d53111a263a4d772f12e31c499ea8b8088b12d54a02976283d4715592f4da5c4a5427a9268b4e8152f541cfc419114bcbd7615641a2c528f54e936bb67c844f8ab6896a4b9154447eca4534cf266426885696e2ef5bb2c86528ba74508cf88ad516bf)
(br 149
(k 7 12 0x3d50f12e23c6f638892b52587a4c4295949d0f5088297f5b1528798e5f4485fa4e8b0fd2a54268a5c92c3c82b1d271515227c82afc445565fcfd161214167e5fd6d2e2a4142bf4592554a4e1ec52429ea0a888509eb4d4f48b87b3c678a9878cf1124fd5a77a4882b44c711582cfccf9688921ec525e87ab62212f3f242cf43deabb)
(k 6 9 0x2a4976293d80d6c1a29155b3c689530f31c5358e3d61e122a925e48b4497b1e5a29a9e9e454a7467cb642bb))))
(br 93
(br 145
(br 103
(k 7 11 0x495350839d90157d344c89b958a8c94b6bd4224ee579337acd426ab69fe9226c7f4ccb62e9511e494e24d52d4f51249445d2196a652aa909d13ab12a64a0a9a59fd218b8a92761229438a756a2429b20d32b30952cd354141b52af54689908d3baa4afa68928959a9dc4d506af11af54e823cf22429555aa4a4895b3883bd883999228d12a2a4af48ade5ad1)
(br 91
(k 6 9 0x4cd2d9294b4b612f91113d52d25aa593d1e294929eaa925a46dea953f89514b92a9a96a452157c5c38a0a7a8a9a684792a489dd5a2a499a42952465a25496a455ed1)
(br 85
(k 7 11 0x5494b25b05689051254b4e2953358e345332fc7c888d12552e3e462a549aaa2d11124a906a92f8793e4a924a4d6129511a4e879425512752ad13bc3c389f26892d54a3c62887a4a84cac62c85174a909265521232d0914a94d4b53590a75a2af)
(k 7 10 0x105334adaa24b521a7abe7f12a46d2d4896390abc43e129089d13b0915e997c88795e9d2129515e99599354148fa6482a42b511fa5899a8c944d54d5899b091332d6388f25a4ea548798b054842329a98a9d90abda27b))))
(br 153
(br 73
(k 7 10 0x1569518eb10bf2143c2544eb468ebf095548bf68a42cf19e25b591173d5492d33e4263c444197e2fd1626b0f5489fa0cbf15a976894d1629763cbc20c7f23e8e4fd1f10e4ac3e7621f3f31c4b97e5e13a7134454a249589d98a559ef9)
(br 122
(k 6 8 0x34431d7e22e22ab12b4a8ab68b3c678b111e8fa1c4a8a3cb562cf4195611eab20c4c98c56962559cd7f17)
(br 136
(k 6 9 0x12abf0ad7c90f5489ea0c45be6762fe2e8708924a9ea5506b714a54892b353d4b52acf1174a9520f996d6492b34e24b642ab)
(k 7 11 0x5293c632dc9db3c19e4f4192e63cbc505498a9495465a2ac20506cfaaa6b170c797921455358b8b71a251df2cf19e5f8cf2dd064bcbc10f6d4699e33c5298d7e21d5622498a545bb4507179692f4d46796e55b44c719e33d56f911223e02388bf3191512a43bf48ccb54d41c5e7669))))
(br 141
(k 7 12 0x29eaf45c844acac5f9163bb455626ad19d854ad44a97e2560ad167d0c10efd5f8cf4ec55abc9a9565fbd687171521fcfd2d6924966a3d45b5eabf8b8a4974a4a42a51a3052769697f170a93b89557cd59eb3)
(br 73
(k 7 11 0x4f4cf19f0f13f8893d1164f52ac50fd3ed248f95ef590844ced5b27a20b3bb691f989ea9587d042a4e24bd8e3d61f0911a52c82a2b574859ed121e43d9e23ccf17c4725e67d2cab18a9aafc84c3cba51c84cbce725)
(k 7 11 0x1112965fc5c5a8f92a5566790f45c7ca2e88aaccf388bf1ec4b97e630af469173b957888af2fc8d68aaccfa48d1425172123f6529e97468a2e849413450987a2443c8b97484c4556734ad0c345253696a2d63e24a6d2d57e34495878bf8b8d1152b5135689c49517e17696aba1e264a95ac959eb3)))))
(br 89
(br 141
(br 103
(br 87
(k 6 10 0x13ad109d3ea125a8a5275a2414cd20a908b56693543492422849d8294923294a859b2513d16acda48cd90c0424721a7929264a992a2e95)
(k 7 12 0x1354849db444590922d123e917509210fe45afda3492925097e82a432506992a544eda24f4bf26b1f929434c53b4f60222c68a7c5fa7490a96921eca49fc4c57e82a2d42b51124853a4943dad5423f52a2ae9b27c9d24a8ba54e612afd2d48c96aa145b3445cb550921688a5a434d3f4e24f521928994947ec5d2aa9))
(br 128
(k 6 11 0x9f84e96a66c7ea62d68eab13a43d16274feb70d6334b58f87f4f868846d256b1f13e7f9d85aa347fa38d15bc144ba1e4855e2d509484ff2317e5793b2bd1517e57db4ff17)
(k 7 11 0x92850c16933b08da4a4a8297f1705ac144f8fe8297f17a485a92b3d16ecd0fd3341bd56b5a4c163e891fa5596e16f491695fc5e2a0d72315e3f9ec334de11fa9a8e7328e8b5faac9292a04ad4cdefda4a42b794a741b437a467f3ea1219c7f8b88ba13492128bbd43e9333d4a89b136509cc36b04408bf4d96e9d12aa913a549fe4ab1)))
(br 145
(k 7 11 0x5460a282959ec3c66b1c2c67b57a1e0d13d868a5d570f8fa742547f9387f8787f25a2ae4b1f63ac407a9ace69f2127f9387f47d8e505351fe1e0f67f121aba4e19a9f1ee966b57c04202b5558fe0e254884cd4d139aae1e52c5a92b2a52a4c9ac4a837d2cfe90a6d5ecf)
(k 7 11 0xd113e45d475fd242ad2e6389731c2ad2e63db4e22650945d2b1f22e9484baac57a1e19aab4b9c484a2e958fa744ba1e152ab63ac46395e25341253090af31e0a8a8c794b44e221e63d0443e53094a887a2c43e52af252c792a4c9096a25454917258792548452ce2b512a92c3d5ecf)))
(br 145
(br 99
(k 5 8 0x10f2bd330cd5095f0129a10939cb45095e9690eb61bd0f99b142c4cd92a0a1e48292ac52c65b1f)
(br 87
(k 6 9 0xa93449516a87c7c6692a275a3010b5a4a6a9092a54ac47c9254a895688a93e4d187917344a6a7a7d25a9ea5642c5242489213c8c554848a572512d48c5d2a0fa4852d16f4b41a444849196a55a2cf)
(k 7 11 0x9d087bd552b116acf1a2152b10a968b153e2a4b509d245a22452b2d1524aa159e1a26f20262a7c27a96a555268b3e4e314cd09562be42558a2559ea90f54eb461e731a21524a9a29d24268c05922b4a9255623e52121f4112a87c24549f24fccc8fa5a0f3217ab458a97)))
(k 7 12 0x3d45bc04c5142cf03795e67d0e9e116a13d66618c5799a64884c7caf629ce569504ea559242490a2d8a0eeb11629ecad2167aa49aa5a12ac533e4216d33cb69eb5339a757ed10c9282acb14cf4a88092a7e88b62d4ccf9085ac04cf23e57b1425d122bd8a12aaf67d0da30517e27cbf6289d94343678ce2846f27cbf13542a5acf3989498a6b066ca521a1b3d5f17))))))
(br 101
(br 124
(br 140
(k 5 7 0xad1865d0cf4c893152cf61845cf6667927655899a628b67986a30ab24d32cd)
(br 152
(k 7 10 0x51bf4cf0634ad86599173d19a2dccf7e8679235399c8b9ea54468bb2a48d1165d9e8b733dfa2ccb766a241b5124a98e27a95538c7508fd09319e61a2cbb3d5488b1dc459868951b142dd9a5191f16ebb1861e90922cdac5828a32ec37986671549795d1556e61a2e7aad)
(k 7 11 0x2b47e95b2b0c7449055685595a48d5e7d4246792a5060b6d95b146293b5d8cd4bcacac723538a9998aca153367824ccf3caa58633c4999e19ea72acaf4a89354cac958939da46631569d84caec50a9c66a264667ace3f3d)))
(br 99
(k 7 11 0x1153683ca12a94b8992134d57494a2b2b4483eb1459953311520f27d58bd5199da4c0974991159ca6564751129b3599826632b11353eb140ee99959ea8ca4e76ab109379354163e0de4a8cd4492956a9c26a892b612bb14e37a12c59884c8795da3458aa42bca79588d568951e556c59282c58b5d16251cd60323)
(br 144
(k 7 11 0x631dc989868b1262ad4e5da3e3d602b327a94862ca5872b29a80880a56934b849cac5698646482ab5268b8acbc24cb55488aadc988a92628cab62a934589d0bb4c9169313ab759cec7a9014669a08b9dca67a4f4548e262cacacc64a1a5ef54e84cbd63acf1221bd8a2a4ad2542a4959eb3cc51321ed3abb9884cb3c3c8b34c8c329d533d7a84cbd45a94e4ccf60323)
(br 149
(br 74
(k 7 10 0xbb1668b1762ed132f088ccd2e23e53a6649ca66209788c7c6693a54ca566ab0a958825c86ab6282a55662a5e3e31454a526f1ec5495e635388d5dc8c62a6231531829357a8a906353849ca535445175d4ce7a0c659abc9d0ee45aa64acf)
(k 7 10 0x16266ca44e9622ec8b49cec53b0c08523556cd53977231324a53a2ba5aa84389253d51a9d8289d58b3c1133d02fd751715498932b2aa8c5ae8c39ea2d9e2ec48d8aab11199b0c0df3d59a2225e5e9304bd874d8c81bd8729113119eb3cf210944a4c47912314f54f4df2318a44b3d62a9))
(k 7 11 0x8b44cf5154cd3b0898f92699aac22aa73148951b0c12a62cf431a2477988a34f47792925156378ee31cf5eb2308b2552f1de6292822d46a112522cca950c3574c645a24929de7a2aaaca2c44ac4a38cb3c47c939d9864550124b2909eb3556a7089669469ec7cbb91892a12a92ba9292384a049927a7aa4a952027a8a92764a84ac59eb3)))))
(br 97
(br 122
(k 7 11 0x2a49ab4453cac4d552415a295aec4151b1215bc8d6648c4be3628e46a720a2749991aeda229c538a788cac28d4e5dc8d533d08d92a864954359862b467a4bc12ea7689673d95b3c978a1c95318b8678991328ba7576d103ca74feb391c04ae8a36485d1e54a224509125d9a85fa74a3408a529c4494abb638a1cd52317e1fcfd51c74519255294f2f689354bc9e9131124654d3d8ea227918a53a8d5333)
(br 136
(k 6 10 0xad15ac715215ac72a577230f95659e29d5631d7627aa9167358dc644146396654ca52612e3f53d43aa58a224ad1c41e55a2b553255d8284c5b69f410a438f2a1225533d678ad4f463c145da1d4f2b)
(br 80
(k 7 11 0x18e305a30528c6898eab0a924ad155b3c33d199a892a528b246ab688ab6387ec65f33311626b331332f92ec526a25e428ba9c247219e9358cb3d520b71be52a72329286f1767acf689012528290ea71164653a4853d54b3d671b1164542fedb294987c9ec5fa7a82a6e38a2d9e1fa4e98f0521d4e2cc0be7394aa494a7a3049eb460a1529d43a9c2d56621c9294f3d5493d3444ea7aa94bb3eaf2b)
(k 6 8 0xd1958415a32b9ea9c29d5213d43cadf2c51127c9666891514f3d95b3c4666a639197c8a72b4bb252b327a45444cf65e1127994aa65693))))
(br 93
(br 145
(br 122
(k 7 11 0x19f170fa8b932849c49e9418ba3429d129c8ab848cf0e636aad33351314262eb71125292a10184ac45889d52a24999a9351e43da651ab31594aa4228c3d956304af424c6959a89e9e4b6a8292a7a51a751a02fa8d3aab6288d0d284a556ed124a4d5315652a1571d263174d54647562908d112168adc909be7aa9)
(br 143
(k 7 11 0x33c9e9ec9286f2de7a51aa45687e1dd461c4f6c70fe4f49f901aec151a1624aa7b292666a4d4de1bc7728d9eb320a4158a28c4a8ad1824ea554e7b0892b6866f12a2754eb79ebe48e95d9284ea545192b1dac8a74967a14653d4492acc37b14574ee9fade0ad1)
(k 7 11 0x3453d0f941512274994a9212cda215244ad459a424e9212752ad13bcc429e778b9664d459cf49a88d2de7a7768c04828b529e7a0e2c72129511ab315a38aa64b1112a1c4a72558a12a82db53d688a795a1c4ab98c7395a542569e9e8951ce5656aa43351a4c8cf4aacc0f6ad4893215a714a8794eb464a29e8ba545293a9eacc2ba953e8794eb4602af)))
(br 149
(br 73
(k 7 11 0x1fa54cf42cdfa4bd53313d49da12c52122a6222660a2644495af92a4be2227c99e1f4ad9da1c4d67667afc47d097cb34e36d097a0b394a44f62294a0a793e87b15d5667a98cbd164c47127aa90bf2ae627abf53284a54828a9454cf19f09889eb25)
(br 89
(k 5 8 0xad26a99294a9222710fa45a5425487889eb170a9688a9ad91744531344e2444f59288b1ed2acf)
(k 7 13 0x7aa243dbe4344be3893d4a8953b8ab3e4cf8f8c534468a9b6d29d252327ea4a3366a7122e67a555e26b1926a7eadac52a3251f33d888a92544494aab45ccf7a98c6895222cc14a8aca1311978953d4254b131c4488c562e22a9e92b3b084ada6f7cc7ca8a7af5044a54b1a8853be67a4962b1155868a4a44444bd52a6367d0c159424b63355938aac3892acf888cf0e2539354ac5deb33)))
(br 141
(br 89
(k 6 8 0x1c4989357aa550120257a221354393537d45eb1714a82a6a29468a74992555e1a24acc51914b019da22cf)
(k 7 10 0x1254f51d4bd110735bbd4449ea0e63ba544ee8689558711123ba559f35202255469790114af511d5ba6a9524a52aa6a614345a4a9567c84256423884854731147013b8b720acf8f8a9aacb71224e9352529a9cd2acf578448ab4aa0ab77ab444e5310592c686778090157a225453b28c26289a89214c603434cdeb17))
(k 7 11 0x135232c73e463824ca6712a28a88b1e6da31d26838c8bf4644550ed180cec9e9466798e33c4aadda20956895b59334989062dd4f3d7cc7c14ef99e8ad31e4a16d4494e568e2a927ec729e3894ef98cc442ae6a4743e9173b638cf68833ce6212b4cd51144d0c54aaa9ac64aa8de52cc62ef5))))
(br 89
(br 145
(br 103
(k 6 9 0x4c5254f49a9462756ef5146d10b59e9ea20ca368cec28d4214f3d4a8a368850cf446b464a34453cf6031b1126883cbd59a2252511a4956f3d3444696ef54e8d14c52554aac1a292aa4b6578ef2b)
(br 83
(k 7 12 0x1a216e564f4f58d9bc235a27a93d1059ebd636b7242262952c5011a27ccf4a20cd50cf444c04f5a692512a66cc47ccf6522c4a34c9293449c8d1bd9f35f27e47df2b7829ec668cd2563e92a0208d50b34b79e8a1688971a25ba75eaab)
(k 6 8 0x5b18e7b18e4f52eab2dc9588d3d8cd5596e9d24a1bd525bac48aa022029eb351b3789ea02952027a8f592a747a8f59289d80c6d6e23f3123ef50f54ec945094142512495097ac04f67f)))
(br 141
(br 103
(k 7 13 0x4845b94b3f12552cac68a4b1d1259fa56285a30504ad433112b3daea1228da214666a84a94ae4b35054912b59ea33112028ca4a3f51914e68ade7a8e8d1142285a359068d667a92a060a2bb3d23ed114f1911d548bfca56557a3f259ad4c98a0257a231705292a892a454a66628089acc5194056a263018b851c651f05d204bf3d405a33b)
(k 6 9 0xb14046695225d124ec7c6688f9eb35464dea71ea156f55382ae7aa7888a70a79ec7e52b716e05b3456f013f9310995891287112b78fcec92a624ecf516ea09fc7aa9e0317))
(k 7 13 0x1574e962ab12a588829c484a54b10e24aa75571f2227aa3e47cf512f11af882963158ba9c24acd8891f4a49c99ea622c7a85f2567a3f653419da4c20a849a2929ed3a5489514e8922e539a2928a74963238a74ab9564d5113dad422484be6ae88aa4ce0cd929dc84a4a930d13ca0a252a1669ed5e12a7ca2223254ad62a234a99ed0d16cf)))
(br 85
(br 145
(br 104
(k 7 11 0xc728c7798b141dd464bc044f4eecf19e33d46629434958e0ee37cc53aa103ecf58a1f49d8093d09d4192b254ad9eaf13d2de024244aabd9e25c2247daea8c4c43cd05469d4f58af523a8089d92a7a564276873d4a8b712ec52a22bef3438289eaba892740ef7da8aca1f477aeb15471f)
(k 7 10 0xf512b67b34588f51eacd538e2c914e3d62eb72ba3b9129e81f91eaf27a9795b1414ec908fb354eb79e89e9e4950958fa7aaf20a3c93d4aa5c5087d4263ea362be47aa7a3253a589253d49e93d7accc4e9259ec7d8a2132b12b310b54492b3d0774ac959ea92da5383ea12a38f8a73166219aa1152b111a4a8ad51b164a2243b9127111f3bb1602c7))
(br 104
(k 6 10 0x41499a3e9d046c7cb782a2e9dc049887722d4a23e4c51f2fa8d124152ec51eaa704767b5b4ac8ed0d5e28d3d2524f6b3058f8459013bd0e76cf)
(k 7 9 0x449ea5fc043694a4cc88d6d12c5112959115fb3c2de0253897202a556c509eaa7628a114ac567c8467911628712dcc527a5fb3e863d43d6022259f438b866ccc8d19a630cd31b3c25e3e33ca5578cf19e9788b1656951624488b14699c5d8a2148b27a2991951a849ea244967a95a559ea9)))
(k 7 12 0x893144a88b4494222d8acf0a962862a2c9529d6e2845397e951425b98a2dcc55fa328b67c842240db29aeaa6c52a6a75b929474a1cd44666a4d55e4dc5f26e6940521233359da2c53a4a4ee024d53d4163f5367b4448cb74d6521a24492acf316764a64a254811a24e5825299eaf14d9094d9ca633b808a72c4908a929aaeb2662c505b4ff4392864b144494eb798c05eb17)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107, 106] [] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
