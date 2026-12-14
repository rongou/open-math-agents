import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1`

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

def rootR121 : Nat := 0x2000000000000000000000002000400000000000000000000000000
def rootB121 : Nat := 0x1fff000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 132
(br 95
(br 102
(br 128
(br 100
(k 6 10 0x40abac722b030b34c55a4ec5d2112e4a9551466b35e0659a3413aaf3d62e554d72e6061fcbb40d2a1c446db5669b27e31e6214ac726eb392c2c6387aa3566fd)
(br 96
(k 7 10 0x294528894d9a7031364493ab30cf42912225fa4cc8969a7c5da620f70b1763dd26fd1464393e1854a6526e34e524de9a51b4849bf4d3aaa5436844d24aac853e1b50b3f56625690a52932bc498b3578d781d352a8d)
(br 92
(br 105
(k 5 9 0x204950779d9ee9bc343dd0226ea3a829b5e92b2b04bb2d0226d7b17123a0a6f03)
(k 7 12 0x17aab15648503359769f156958bb8ba0612e930b2bb12e6b90d7c1268d2253e1448528228a257a484a30f786a0d02103469129f0934690344af449a54909311ef0d40d0681af90328298af45057a852065057a89141978a0cbe7e95a060d741197318ba06da9b22e2bca35e8cf81c2c21a894f8af24d2a2628522498a357afd))
(br 129
(k 6 10 0x17a9d2944e87f52937518529ac35aeebe8d0b65d8fe4fd6a17b230d791c5459c94398cf55469469b0acacd4d9b9334fd37aac2ca0a769b9554693e4a54d5055ad3)
(k 7 12 0x34c7ea5446d574b89b0da85cec42cfd4ba4e7e5449592f4de36fda4acc26d3e11a699fa77a484ba05971712b42d262ab31217335054965b1c4dcf79d8a51ee934d89f29427c771a6368ba5f490b59792b4de52937e84dcee34ab49569c3431c977e91a4dda63f40da8da8a16145fa97598f734c7f2346bbec4d91a858637ea5d6abd)))))
(br 96
(br 122
(k 6 7 0x2668520e8b96510e61a3a54988959687f8bc2c20642518852653ecf19e45ca1c8428d2b35999314b6169d)
(br 134
(br 123
(k 5 9 0x262949944c90226b0324caf4a91369040a6d7227caf4a89f44d0420d321fd2ac9)
(k 7 11 0x44c51cdc89143324fe7e9032bd3669a547e93669ae418cb33e89f2cc25a814d9a6a3448b30ca89a04ff150d340a8e2062a1fcfd27c8ba8d120ef478984da044f8ee890ee7d1a64da157220f652248b90e6114a398289f4c624c873088195e3ba94cb29166164619a857195362bdfb474aaec0d751d029ba2546136992268525a894f87721c83149699954acf))
(k 7 10 0xfb3dc518d744d3e24c8aa5285a25664cc45d3f96c2cf722e7b8f73b861839f6bb13594a167b9f66ba4d2b310f73b8f757937146773dd262bca30a38981c5021852aaf95a4dae19e0fa8d5dcd60e3e5f6b9)))
(br 92
(br 103
(k 6 10 0x435029340c12681698f524df212f4ada6812649381ab4428d37a834e42f57c814799bed0d40a5d7a9b24235cf5a884cc8449cc5fa3dd3626e839ea6bd444b97687cc446c866a9f)
(br 93
(k 7 9 0x1ea8d20e890892362611af97a8972261a771f6868d3308499866225d074a43b9073d90483986429521a7a9073f4c224c30b2e62254839f44ba36429f0773dc44c5e267d89745c4b8cb8b9ee9b22e7b92ed386826e1b51242af135998b5a8b2ca8c0e0e81)
(k 7 10 0x25d36bd09b27ca3a8887a0886a8d03030976597a81c2c25e1a14639c84894a8411fa69985f24850326e6b9124baf444d5e44d375192e2bdaef9858bd10287097a061a971f69593e1857a25caf28d02d78aa4c9292b7c9072065ec950da8913103449a70da085462b2b115a0899d454169c3427c9b36881ad513254089721440b2c4ace64ba4e62f7)))
(br 100
(k 7 11 0x3ed134a4711fc4992e899f70b09d2052a38889aec40a74ee1073ed761f6514ea550a25489a0489a2a7149cc41fca34993a41d762bc4a95e83aed6621638cb48593aaf115388859ec4aacdae9363835a7440aa2bb20e8a90b59b5e072505298440c55262b4a5255ee102991433f849d1c51ca536955dc342ccc249424ca330a044b91b511666388bcfc63ca4ff31858f926442c949466238a5576f5)
(br 76
(br 152
(br 78
(k 6 9 0x851dcbd07b8d6519ab2c24e260fb31b1d967d0ee4989f0c6c765ab42f4fe3e4bd468bd85bd4156771ee937c8559dc93115a1a163ed139ab2d8e71)
(k 7 12 0x10d146f91123eb1c5e87f65838b1d271510a14b653b97a45dea4dcc76589728cbd0fe51a541852a38b1d264b4a50c789a8d130b0c745e261fcd70ab3fc4cee07741c3495428832549d9373735c309f24298f13498c7252ad12e63a9596f715a5184bab4ee5e84b8891f547350d7234fb3c50e1ea3a2e2244fc4c28a550a2541c626c74989f20e94a55ea21ef9103170c29f1073f8c238b1d96bb))
(br 122
(k 5 7 0xbd20e4bc847c93f082f949ca440c2c1c517a091728f0790aec27502144aa92335a3642cf)
(br 134
(k 7 12 0x24a9b9967f1464187f9ba241567f7b831a55762d4bb28d123e43faecf722aad1767e8fe8930d0405596943b0843a56833325a4b6c2a0bdd121777126ca1828e8bdc65a5ad24b27f8a89b0f792a6e3dd964dd127fa8a041067e12b295449b3f57626d9f21)
(k 7 12 0xfb3dc0d6f733ce24b616071a8c74476a2bb1a6cf0fe50ce3150cb90830c85761a70367d560e3dd294547b99e8a8cf4a6ab3525a45c96cfd2131eab0b8989aa2a96be42165d9c65a26685cd596c77dab463a062f51219f512a3491362672b40e17611ee32cbd40cfe4d87db1d2b40e168940869aaaa884dbdd0b33daf0322a8589b915a3c2ec217703156af24ea2c73890b0f61f46b83aec6bb3e4325))))
(k 7 12 0xfb44d0d33c7a8a598c2c988529861af70b5869ea3ed073dccf12651c2d5b5110b8983de26969dc6b90b3de26939889bc851325a98c2dea9d20657849d86267d81fd5a931a63fabe1b1508992d7d9fd0b2ae3f8ee6792d7d9c55a04f936bd24e2a5d9ef410938a9ee20d37a8a061a3dd0b226679ee10b9faaf139d8cf26e6bbdd0b969dc4a90f7d9ae2ec7ea16a389a4c7ea1e85af441d0f5d8a57bb2e6289))))))
(br 124
(br 93
(br 131
(br 150
(k 6 10 0x13b14a4795e205365544e88744a3490a6e7e12a9b2bc878b8af0954395e7f10e579c49096a4ea6d6747038a467615ac727ce657898c950d4dbdc4a84ab06aa346b729)
(k 7 12 0x69c953b49859c94a3b155e0b9a8c8d212ab2906b94c96060b3a398491a62c512290d4448ca5ea8d1a240caf262930932be1e98cd58a0e293247032be4a12273122929e448891479c5ea9d09194a62908a8cc449ca521a69033164a0aa4e9c45a93a8113a53652a8a466aad062cfca5cee4a0953fc8c25523297a85d18c1fe8e40aa2615794b545970d))
(br 122
(k 7 10 0x2163ed218989d0e285a269163cfc306aa504a0d1e460714ed0e422543090e9909da8ea7a8a443b89938a76622870b0953093b4796c3c51e46123512829d9886f26d0b96899234a09e4b6a5a9d1415696d4e89b86a5a53d131734346a465317)
(br 134
(k 7 13 0x3ec4b98e87d0c2cb0f3de6aa890f698309829562830922959687eae47b87fa8a044694a62b047b923a8a4692770fb18f13a393f1fb4b7b8596273117289ca43990f2d878c7454a49734797a4c1a6a8cee1e4a496a534b8b89b29426d231597b2ca888d0ee51cfe95608f70ff155450245551254698b9a89dd22af)
(br 125
(k 6 10 0x4be8a4898e8d016b35a4c6e8e4c61e0ee4ba365e93094aa32f56b2c2930b9f8d14965e28f311473994f51d4343b461f2d)
(k 7 13 0x12da1c2c4c55b2f09512244ad65a4bc8589b81bdd1a2172d02451a779d89b81d7d3a40c81a758ad108d254ad2949a122ad2343de62fd44823dee4f2cc31425ab4fe43b1c29ca54687bd7d3a27442d12949ee91569de760adaa89d988d1629662b49d3f4ef47112688d162b1c9294b98bdd2611a4e9fa9511ab911759ab41668d60b155e048ca515a1a62ad0f798bf59713)))))
(br 138
(br 134
(k 7 11 0x123132cb05ea258e2f4b9698992e5515798404ba365e3fa4d6a24da61ae9325ea72969d856d06267f57a044bcc9498af0cb96bdd360f725d7b3f45c8babc5792665b1cfe910fe204245575ca345a9297d92fa09f5261647d0fa9b13557cfa8d3155ec1)
(k 6 9 0xc530440922628935cabc31d222bc57a06c2182f728c6babd721461661c58e8d57b058b13172234c5608b9698c563bec6395e09d6babd021ee11246af68f5f42d2325))
(br 123
(br 134
(k 7 12 0x16b4b12d398632764dcfd2f29057d75562be9612a419fc3da3452b4e7634d3b52d9626ea1881245a73b2aca1b2e5b0f182578cb304af14657d74c22ac18e52b52be97130cb948a7d2e5b17091529820d1234d24a582935a88d3155e0d3accb469a6a5a8d77ed2c08ad3489fa26caf296695ad452f2b)
(br 146
(k 7 12 0xbd6b8d152b1caf10226da29d0969c4969268114a2f586d11a227a453a31491578910934689d27e86d15ad2c5587123468c2d2624cbd32d8e29491698d1518b92967d12da3a96d73155e6112217aa3275a24ecd324ccb2be0e1a29d246567312b5798e4e90b4093b13b43908389ac1be86cb08385936d74880da8f50d36b5025a95061ad262d48d4da749da8da303)
(k 7 11 0x31c3bc8c12b313153a26aad314b95785a89b4b53b0311a4da0a50e5a9a9177ea5da32b062abc688d162c0c5c98a68af6462d481a3498a74a492298a42ad9a921a68890952da934ecc44e96ad196c1c6898a2e4c56095e2b4c5126d14e9293144995a27da2b517a252d12af3149a749a8c162abe9628c3da56236521473b9ab442f5a22be829ab1424d4a4ed464ecc4c313)))
(br 98
(k 7 15 0x97a6f414a424e83132362657b310fe185460c2a521aa344b4c24e266b8bd30925818730e292c0d120f54e849cdc7a9854b5d13b919cc41d379489d2964b0368b1c929074aea223444d3a61a0abc499ea1eb379a8f52be464dcaf9484a5063b90e33c3c9aa527f1267ab4c6ba8c4a90d46abe963d4af15e8d1ea2355f4108da75ea57cd4c22552b0ee41d5e275eb230a77da571b39883ca606c1)
(br 103
(k 7 12 0x2f626d143489a0e9297243ca368887a370d236fb41ce6031cd4cb5c9a2fb0934692b44895d45030d4b92541e06b509749a064ad354b449a07296883bc6d2b4b495d944c8a346ca61a13b217ab0453891928bd5c88197ab98392930448af411a9194ae5ea12eb93061ad3)
(br 133
(br 129
(k 6 8 0x35c5a95e6389d14952b1da210e63b466e6bc9450e5e4969e1766e31cd745c69cdcfe49451cdca2d3d3af5)
(k 7 11 0x929ea9108ba944de36917ad444de4a4dcc168ca42bc7192849b1da22bca1a8e9bb1dea9d1a6040d3cfef544d5e1eaaf4e822626275eb3745cd727d2c52d7a12696b4497a6a96bd58221efb137518a553bd5a627665b4432e5e9bc9412536d754a1753af56380b3a3d2daf250935765e14bb0cbe4a24b5d22e6bd2e9ef5579849593f2630f7d89d46c3093b171a66393748ca5ea97))
(br 73
(k 7 11 0x2352e81b4430903184e2435225cabc6883ea444b54a4eb44fe29481a74e224a869ea9120e89a3681b451ac70633e897468aea9713688951f43e92a7f26c4a94b8997231ca325e6e8d86b0452c52d2f2b0cb9ba9f0f86bf42e60e0da917a830ae4aea964ba44438615cb061ad3)
(k 6 10 0x13120725063a34ee2872581b4426d2225ad163bd4689822b4d14358e12f5290f0d69868a1ac734cee0b5449321c522c714a4cb4d9614a46a444c922d37a907494f509b6089748c355ea7))))))))
(br 135
(br 104
(br 93
(br 122
(k 7 10 0xee43cc425d6225b0b4a90b4ed6425e5a11b0b11b5131662c909128a8d62c8c2c52e2ad221fc96a630b3f52a18aab18a1a48798a9d1a1cc39a1d3b47172595514894729f334a841e96a793425d2a6117253d451a54439cccab23453a1d3a275130874e90746a9d8b35)
(k 7 11 0x14e8ca9f3520f5520e8ca6a9d0679668d2766a62d7483c742357210e7753c3433c89518814f855a25074e8fb1ed074a95956d4f25d2250d4f183470fb4add4a1ab6255f733147a196d5644ad566b0728e2cd92c543cb44b8952454e2053a0c69d2444753538ae53ecb))
(br 99
(k 7 12 0x9d14ac525c3ed6229452aad8a730b10f651bdca742c41b16ba2c4434f6a74b8a50958cac45194ac523a86a9ce73b11a4e8969ecfd588b1274598a53d9861614b5d14a7362bd44a9224e94a29c36ac49d216a5ae847ac49892244a9ce62943da9d2ecb)
(br 96
(k 6 9 0x4b441bd4538f746459946c53b8c50835295643a75eb4b03dca786cd41dd9f199d89d7aa5c33c9da754a8590b598f729cf685)
(k 7 11 0x10b21acf09198b1442d0a4bcb453931859236292367bd485828662a967683494b62c441e6aa5658574fa62935262c586ced0b51bdc518a7398fb27e59ced2e21667a0c7b19ea3083258913d9f69715b538fb679cd7a42c29d1a1ef35898b18c8cf08d9dbde1a7b19e58bed0a1ee8f09e478cf3f8cf39a7421acf39a9c8ba5d96b5))))
(br 134
(br 93
(br 101
(k 5 7 0x3f69653531a1bdca5ca43d93131c8139ccc3f93e2bcee99a8618cc727c489de7751)
(br 122
(k 5 8 0x48a7d4e53c98d352b33121598a726a46ae4ee0f2398c31912d50562fd4ad1c1679a9dd7351)
(br 87
(k 6 11 0x2aa6353d432ab6751cf714e34d195cd443f8e62c4c62c491528634b893102871fc3dd026360a54235222e52e2454a4a44a91a40d1d8277132408c93080fe61a3a5582b3)
(k 7 10 0xb113e3ba444c8c2465621fe7d21d82951214c5325892313166639437b9738387ba0e4f27d724d4c5898a7429473dc46c4c4668e29ed37b8d3466a2b90874898231592a73bceca3a9e28e87a18c73de260eec11023f8ee61061589cc6094730a1ca190a27c873b8d340a452b2d))))
(br 123
(k 7 14 0x3f526c111329c830a39aa54fe14e5ca44c128c3b98e834698a254b9106611cda644c9a98a27ca533da737183432dcec55d825789130489cc49bd449bb4c46d0e767b0856097a26e91544c1469fa31caf3058aab13219eb53f8a699e98ac4917e824e62b11fe999319da95a6cb)
(br 98
(k 7 11 0xef3132446e62910a558836d2d22af0771f69fa894f19f5d0ee7da775158b4c0933688f24cf2b112691ae8ab3ec7da44e6c70fe41851c6949c6cfb2ad0a0af41926598ef4716da3d041de8f3115e438a73bca696c1)
(br 103
(k 6 9 0x408bd1733b32ea213b53906659cd62b5126538ee29c9ba7d62d313e09f29e9ad34288346441a7c7d8b93d93b419dd2ec1)
(k 7 11 0x131157a5b04609fc63889254b960a34989224dc952e582fd0775c982d318e698c72a2af2e4c930831abcd3409513f5223ecab0f52be327e9ec3d5f663608af31cb932432dfa69a4425c57d2cc62bdfa69b0652a716a32c4ab04af998bd32cafa88af1f60e6c73d8af6587b14efb31cce32167a0cbca6cdd2d4c43ed7a6598257ccca592e5a98e578c765ca5fa12677254a68418f6b910efb42ccda6b1)))))
(br 99
(br 93
(k 7 12 0x38a6262c4d1920e898ae9c50744e625752142e4a1c483a458a204b1486332d034cd6621cd8a0919acc448b16264c4a8ade4b6b7218ccec1fa951fa7d13a0e231a74fa9912d38a4662928730f658a9632cb05466a614695d0e32113330a3210e61859317ea556215a4ed449a921a8a349288798c2c52b1522f5)
(br 75
(k 6 8 0xb141c2169517aa732df7310f67d9963ed3b5885ea76930f649996a521e17190e26587b4c4c12454e4e8fb464fd12625b5d3dc2d62f5)
(k 7 11 0x1074648ccec62af485bd432e4a14a59ceccb8c9eb21091196f714e58bee622749115e14b0b659847d8528f6cb8587d3eda6b19285e95eb1236913ed8a1845287b08798a94c291098a4cb31ee16b114a29522c57ad7425491539ee1a7071faf546449498ca6bafb588ab3ec7da458a73)))
(br 139
(k 7 11 0x4eb2c55996b11a657855a14af60b145e8d32bd0a2bccb162bd4bc2c56e5a0e74353c529135b65aec315222743093a488a1a04b3a8c2c18d4a4bac448966c5578ab15733314418ada0d0259c2d8259d5156ca3ab60fac1a7933a18b1276629524253c43d1d5b4aacd76f5)
(br 144
(k 7 11 0xbb2e54315e698578e66115eb35dc1c6789d4d5ee07746bdc9ad1d763dcd319696aee0f3128e51dee176f7a18b52bcd309f2ccfa57a5abb8392f4dc1ec731ddef4365c94276d367931262d350cad943a8a7ca1aa2b35dbd4579a62d57a598bd1a6770974e962b3858b334c7ab059e14d2872d3bd1cb3a7c254439c43bd6e8e2bcf5b3acd7719)
(br 94
(k 6 9 0x2a3250cf6995ef5103190cf42da7310d32bc978599eb90f71f6cf92a6212f0b33dea48c9ba26cf41d8a9114644cfb4897233cb1286f715ec59286798a911621269162a16af7a844d8a912e6633f)
(br 89
(k 7 11 0x5450b10b609075dcc441c38abd772503ed0a9360907192875db1442d5e262c92c5762630b60bd47a8cf5a8c50c28cc2d5e13e630e20c3658995e7b232971021e4e2234fd30a1c3e8af92a327a9511dc30a1d8ac95d85dc1c388af85c64439069ba262ee0ec509585bd58335)
(k 7 10 0x30460a0e7d9967aa9c3063225c91305ea1ea871ea5c9ce0e4c525172f5a8aec7d8f521c7aa0e915d90760b148ca4a1ea65c94c5489073d465c96a21f6d320ebb9884397319314f560b3c4c442b1626f7))))))))
(br 146
(br 93
(br 99
(br 72
(k 6 8 0x3ec7d92f96d0c499ea2965e4fc659eb51839fc388ee295078189dc1dea8d0a597c2c52926454a541e06c5)
(k 7 10 0x11913b83c0ccb12a4c93ac909920e933fa1640cf58cac43152a5a89d9ea8d8399207d4991e4a9ed622348124c5a9632d15acb449cc3d66a3458a166651031597897a771922a8d132c57fa1c6594f81844a043d9c4378fe43c0c274e230a4c378f64bd0ecb4c83cc043e8ca9d846996067a98457eba969c5922261965e1eb33524e34342c51d3b0ab497fc6562a5))
(br 104
(k 7 14 0x13a9119c20a96d0d67436662758a8721aa70ce2d50eb313e32d034488759bfc244b5046cfcee9db38b50913ba768ecf12225a81d0d310b546d25122d45aa3426c7798a759e27c489ed8af71225a895244b59a88111e958c8952458a24d030dc790ab99954599fc4fa44b54688f13e6b1266598a7323262a1d3b07)
(br 89
(k 6 10 0x1212d4cb2f0a52bc5aa1e5e2bc30cedff671462056a21cff90830c3430c85920fb490c24ec85634708aa0606a48309352051a4ab2424ea2b13f92f11b4725e235194b68e61276420e2992056b07)
(br 129
(k 6 10 0xa1cbc2448ca054a678154ca4898aa533cef6714f9da7e122a5a1bdc1e4914d93b35843937334847f10e914a87123c7f24ca88fa630ae3f8c69b09b1235197a664cd01454919d9ad0307)
(br 134
(k 7 11 0x4dc1cf712f579073dccb2bd376727615ea79789d95f33839ee6313619e873dc4dc1d261370757cfcb39fe2467e3fd4e10f3fa392d7b82e86565a442055e659860e950a5c4c30a425a92d48c1d264bc544f248c1d969f048cd4c5979ee77)
(k 6 8 0x3dc659fe061a1cb5eea50c20d330cb49d988cb2329d3ec1c29c4ec1e663dd465a92f3fca7296659eb0729227676f74887fa94cf3dc658f54686b9686b4ec1e429f))))))
(br 99
(br 129
(br 131
(k 5 8 0x7f978f79b88c9ce66cb0b39ccd3a2aa32b0c5258d145535049abeb18ac64ac92268b14d73b)
(k 7 12 0x1263e90f0b06f0aa93489011270b4cd0f371964dd3b358cb3e8e6f73fc3f98a4bc6bcde0215ecb9992b2adef23256698ab32e664ae025dc489a687858bba4cd310d35a458a0d162a032b32c344d65186b659a70b978c57f8b1276558d6912570114f35946d1137859a6cb7ba9450d3b7b92b42c4c92259d4f50d62cb97c540b19dc55fe978c59b81b50e126d15acde16b3))
(br 138
(k 7 11 0x2f45e9960fe7120238a4ccb52896a4caea1a7fb2d0e232ad232810d3b3a86599c48cc055e990a52349d49823d02ad2349d57b2423c99274964fdf634d1929e1c4972d4983694a650ff7da247d658732323096a7d5e87d1264c9b438a326108138a755eb125a1fc6ba1a8d42cc55788d13ac52270b5e92f42d9691)
(br 57
(k 7 13 0x13f32cbd13f8098a295eed128e978fb9f92d48c7f8bd9fbee864b49fbed8a51d2f69ac42bc62cb4bd03152707998892965e6bad899a7f07558a70d1434da3d896b13dc589a2c59d8ff14b2f0b197c1d9641c2f58b3f7ddbc4ada2049b16573f588c509362cacf62867d9a6b1126589a2c51a2f7528a52c458aac25562af18a314fb58af6475d)
(br 48
(br 174
(k 7 12 0x20d8a3eaf4cb20262abc9795b46d0b32e6e7b8898c6bd10655abccb9183fac5011aef7041a457ac59f9b43d44caf5ae43929344588bd62cfd22162808b162838a65ef2320262cfd5e7b1267a8c957acc7ba1634d130f7afb4526132d36590b7a8b142cf7578d107b58abd8aa5)
(k 6 11 0x2ac59c2c296320daa568a1b3b1266996648d3b3d83693a71234c555a16af20e42cd352966f509ba167b6b8415891241d13156314f73f48af452907232a590848b4e1acb))
(k 6 8 0x1fcd30d332e6f2926e17a2c55f23a3b1459852b2e6f0b24648d621622c55677162bd6b923578cb204712c465b454af7)))))
(br 105
(br 129
(k 6 10 0xcf048ac4da67cbc80962137019186d058a1cdb0b3154b37052cdd621019dc54a548cf2137010fab15a9370da4fa94cf0d72348bdc4c8875885296287129b3abe562bc5892a8765891a569b9b53707)
(k 7 11 0x13b17218a94ab4a74896337256f71622c65e9b9ee838538ef3726707276f7868c52c448a9c48cdc2454af71012c55f0795a5429e5e3144f12d3d4cb489866e4344dcadee9f0af0cf9093c1b6031514657985321e43dd46615c87f0c5579b44489f3e89339ad445457c1d263dc734f9e5624dd010d6f713ecf0da5793ec509f4499e839841dd2ba392b7b9cd22bd))
(br 87
(br 89
(k 6 8 0xd74a48c90738c55010ad8c8ad3898420f35405151af0b38a742362a1c5010e28d4984351a56c058a0ff1542c4694741d5b0110721d4a51d0746b14c2c9)
(br 129
(k 7 9 0x52c2d671361024d9270b8a812ce26d46c4084095c9336a6e7ed718a558811b53626c7d2869d9b49d93685a062a2ac62c04cb52bdc41897a6a93958bd0e224d1a3f9b556266979fd962769312627e6f3f9554ea05363244da458b07)
(br 94
(k 6 9 0x20262b5c3167e7b9ec26c3fc043db144fcfe26e66b16b862aac39a6c58a022458a7b7bc8c3d90146448b169707276a5883d2ece29c1f5625cb5d0721662936f7958315225cb5e7f15)
(k 7 12 0x4fc184b152bdc4890118ab13683891a62bdd4a83d2c4d4936b90b404b13dd4a52e0f21041ea281252911925c831d2e0e61538a5081a5c1dee1ee9fa04a50fe3984ca34c26d80836a6d622c43b8da91628979ae9325ea72768d9fc3f85d1952236a6e2b0d))))
(br 90
(br 129
(br 123
(k 6 10 0x52b4527432562244f9b4a51a25ca4e865b2762034b9a8d1a19ac50cfecb036a0dae33c4788f2872d35a95a30b1724694a2c491202895e90121a6ba86b13684146ba6a2435a946b95f35c8da29b)
(k 7 12 0x205962ce0219e529670b68cbc4ed9eff1a221ccb26d621b44db465208759b46164d52321aa517ab380cdc11957e76cf41867c64244d19da34d6256252d19da3526103154042459e55603350b1266d135997193986b32cfe4543697ab12ab014dc1c9b84cc04fe20cb328c9125226e6685b453a15936a6d62135a7d2d2b4fd9ed7))
(k 7 12 0x58a025e86b93d3f689667f10235da2a30fe2a293468934f889216cf2357a27c4699e4f07f11234a352665a9446996b935da2f713f33d07499964f8cb28d1b689012c451b3c68912a716267b5d7a7308159858a6c3fa4ccb8684993635c7f3dd227d23630c9b7ba257b15))
(br 81
(k 6 9 0x35cc5434bd2e49da16d125a2ced19d89db4456da2bd919cc5ec544de1a62827522d126f3506b48891295a2c59d8b3c8c404d1a78d1b3ced364de1703)
(k 7 11 0x41c316972b0c59693549a7c41d2a11b014498abd10b49996091a6c9e6d136cf05b9692d49996a5ae83145b52cb4418fe5eb0c0d68d528cf6ba4ccba5849cec91af4cb13f4da8662a572d39b44204a1c842f58b014c8859f44db5c8a94b435886b50c32e867f0cf6bc2c5e8969b136c523522216d72469b11e23686574419375962a95a303)))))))
(br 157
(br 99
(br 104
(k 7 13 0xa6a6b13242f51354ea9b1916244ccb5294d48d4f0d135948cb8584e889a4cdaa57b9290a33e8919b55f52bdc9f86d9bc2c8d8699191b0d3239a91348e62c530d7441d4e20e7f465624ac86bfc96c1d8a41d0d7b9cc8c9514d51999846d453594a5c41e5210749ac4498fea56290d7b8a326eb385c0c8684e95b46bfe321262da24b3898398933eac439ad439a5496a44318d69d0738c89389a360ebb)
(br 98
(br 96
(k 6 9 0x4d4a0c34868a315e2da0e275d26a969078e898a8e9512aa78685392b0dae9cc0e63ea8c86a352621a9129286a355f150954dd464f90752537499373dd0703)
(k 7 11 0xbd16cfa328ce5dcc4968bb3c9614d53a711069890d4388c98c7b10e9d14e4555d98c354a6107b29489cc523ae89fa470d41cf53987b226bd21a89a4e2a3d5078184a94f07127135da444ac59c6d231eb31ae84ae7e12e470d27efb21b07398932f5191f74908748c362a455231feb313749c1e06b1))
(br 140
(br 88
(k 6 12 0x529668698435a0e28aad08fa2af52d5350da382d88735cbe169708785c0c4360e2b52d435febb13a0e636c351221c368c2735689d23c4b21a613ecfb15)
(k 7 11 0x10d26a1cc649861b0706b4ba069d089186de24c69a1e0614982a5aa6a5e5f0b0615687d8c246a1d1229d133e865a744c4da4ea4ce229486a3456886abd1aa7275922349d10e891130d15e292a544d267d60c548694e8a8630d27b8386716c86d44438fa38c55fe0fa38a949514d434c28d14e4aa7592bb))
(br 122
(k 6 9 0x9d13a53ca44b8f632d2f52a7f0b22683aec8689fa4e165d92953b2485b041ecb38d9314de4221a818e329a19494fc25d2659cbe16b1)
(br 134
(k 7 12 0x1ee5d993310a73e9153dca744b044dd234c4b1aaf07948a0984fb8a88a9847b7b8c922a456629122ac19a828a9cf72ed15184328cb29cfa20ca744ac47d9039ba46a27f0fe4554e1edee5d8f726329454505ee8a985920ff150f68987b41bdcbb12394a2a5da9d2211249c54af87b9bbdd828d1ee45452a9c5394af76092312f330fa44c54399063dbdd62d3)
(k 6 9 0x122bb41c58bec7ba2a5da6a2eca32ce164a431aecb111da89628ad260e42c859a6b1217617dab45d87d2f4cb8a8aec2c5e997157d84fe6af727f0b0cb5695b55d5d3ec54a388a9230b9faee2731))))))
(br 123
(br 134
(br 105
(k 5 9 0x25e6e1835d2eece18c9f8abfc12e67ac4a516d064dc2ba34b94dc0c33e9e33eaf2b)
(k 7 11 0xaf26e45626a306128cc69f8c128cee12d418cf35d3c41d0d37819fc40d465a83fd325e902a30893052627d5f40921455feb9a084891268a8c68962cf96a6c1ac6d1cd3644c90d7ca6cdd4a4dd4950490a2b515356a20e60a0c9b1ed5e0d68a885456266327c9bc0d464a52d485768d14a538734f87f9b91a3fe8241cc15792d5d8854551d0910d2d189cb546c5))
(br 104
(k 7 11 0x1371370bd4f8ef5b9ac8c274b59a91a3d9355352d5dc1c2949f29eba1264dc0d6a137499975d40c5b1cd3a4152d545354bcac4f8775d8a327455d1b4d13621661519772d9894d14b5a97648cbb0615ae6f5d51cd4fa4ac5d9473503da15465dcb58b13)
(br 128
(k 7 11 0x29b3118a475a72b0a6cc53622b2b698b52b4a30c1529227711e35a366a08d609233562a7c4551d29e95a6f350b6d313e9b4791547453d475129e2466f3535851cdc1a72b36c544c94b1d62c0c2366a69848cd4d6247354549a8cf69c751e48c911231d07b48c558abd)
(k 6 9 0xa6d24185464e8774fd77312bb2b15a485722349b13a5d947359889aa5a5b62a7c5c8911eca362af41cd354f81ad5b4923ab9316062b4b93157b07))))
(br 131
(br 93
(br 104
(k 6 10 0x6b1cc634e9674d435c0d1b2320689cb46594f0d18a5a8fe13e71315231d2ce8187b21aa7998731a4349556b19)
(k 7 10 0x202b525a8e9313d49e3d53a910649fd8a1fc80ad66a16aad15191a328aa345ac7692b31294a95127e4d98a952a29f4889f2a2815a82a8c71909b31a5462a329f99c342b87111b0121ab9254404ae814d85a9c44662a466028107f24652952583fd0cb39414568a5450120286c55029b31933545150a8a6719456927113e4cc7f2d49140c04d703))
(br 87
(k 6 11 0x149119498ff01182c5a5acc8c94b4660262af418248a922676755d731549895861304c7575385ca6ca3a67195893329d8b0d18a3f96b1338cd9d2703)
(br 96
(k 6 10 0x1ad3e13f151193193f3386901233336888a9018cd2d66971196789a9158c98a4b498732322e61a62ccd3610f1908dab9a262ca48caaaa4ccc869332d6322670da4c542ab354e961525558ec04d703)
(k 7 10 0xcb40c34d10938a85ca4d3e455194057a40566232476034b0b3c8e6a27435a7e333368a5c232cf1fd0629315404809fc80c65261a32910315232cf0938cc04e645486ac5014d85262b0d0cf58c648ca6694b445566a162409a2738cc04d703))))
(br 155
(br 105
(k 7 10 0x1010c1ae92f2b0fa7a98a4ad2180a7c448b925d9e2158a2d43ea1497588c57a8b526a612626288947a143188947a5e02bd0b1304f5858c1629233054d80c0c3f9234884b972776789514e679de520a35c92353522611464f90e3b87753a1409631d5e564f85399e4b3ba5c2469a16a9360c0e030d)
(k 7 10 0x2031942c5983eaf4d12ce3286ad486a024f90142d6612eb35ac6c86886a160221443602976892942c628c542e36610b3949018c90d62a174b08d1671980a169760a8c29ad1859354360209b498a362c34599364d491358972325b21b2b08d86a45270125a48c2d8303))
(br 127
(br 134
(k 7 12 0x21c80a42aba6697067ae501256a74bad41195ca4d2e25e02678776287718d4ea31678a89b5893316731c554e2c49110e3bb058aaf16622a632ccd143846acc59cd52e18d4ebb19e33d1543867bed2ed3)
(k 7 11 0x69bec5157a968b10b15ea06d316668a06c16289728c3992ed32cf03678c115eb30af29cb940962bd2cf038a9310b6c112a2b692b314db3c85030b3c84b5468554eb4577191675d859e2ad35e919688631f69f2cc244b528ece1dc519a69f2ceaf2315e59d762f5a62f56a58d4615ec515f67146b3abc666a9582eece2ed67190bb2ce334d0bb98851977678ccd41cca6984bbb3b4e4301))
(br 151
(br 83
(k 6 10 0x11912ad32622024fd36327ac84456024555ebd0b54b9195181dd2f195db443f899c652e3149992e8ac654628c95a5c466b2a6c556a18a8cb04505031557852b148ac657618248a7ca69418aa05a70d)
(k 7 11 0x21a80ad462a32af1158caec819331031533e1ad31018195e435195d9dc47602a1921989430c6d38688099ebd2cd2122b0d8c95f4650b34e5622b012670d10d81a2a5dd0d0b10d2caa0915acaf667191ea19e8a962bd8c93386b4ece97262a8851b4452c3486abd8a21aa30cf4064295a1a97068d9d0d4ad2eb522a90859c561aaf8c867a571925212eb967c35a757))
(k 7 11 0xfb1265189ab4446c352e3ec474bd4bc0443c356a4850d217015dd9c3160225d012e61a4050d5ad5c4ad2e3b895a1a9aa329714ea36885ec043ed2b4bb444ad2e25cff0d0d12cd464cd2b4bc656a0ada4c641dd7289c341de26d15d84f0fb589dc4bcada747)))))))
(br 168
(br 36
(br 104
(br 93
(k 7 12 0x434b516a8119613f3fcf643a5c41e664666297a4d727d067ccd2f7e88bccd234a61a8529a7e87fbec81c1e3a40e1a8918a53462c760e0ef1d32df641d177a8cb3ed2386a444051981883ccc4663b2f4c596485174a5ea9d)
(k 7 11 0x21aa31ee5188c9ae1eca54da8d0a29c9b2ae9fa4c19f1999a52a33994d434fd06399a564648ecadfa931120d3234d8818caf494a463de56204878bb2d2eb526291a563d491b2e6e4655d09321d4a4ebd452b2cc22569314af514acb398466b6162fd95a369311b5293af50815a94acb4b844a0e9b9373692eb111da48976583f90f0d9ba94aaa6e8ca7606c7))
(br 134
(br 92
(k 6 10 0x95a6ed312b26c7b5781fe6b18d2f3312f3769af441c99b2c91c0d769f0a73dd5e4c52b12691cdda622f3148d7677)
(br 72
(k 7 13 0x499173ed235dcfc52e2e91ccc358fe5d8bb98844af491c0e661a5039582ec934f99451976772242f5129b9fc044ada61ed2315f2b3b821e072b63a0c24d3e2bd8e4a4bb3b9077aa9c0b6f79584094b17283079990791b2c4ac46a5d6a2f43da7c4a50a818fd4a52e7769903093aea071b1293fb2d8f37)
(k 7 13 0x91c0cb518e35d6abd08545480a5c9b996f75a8972f4202971865629e369308395c0c3fb2d8e29c9f84d8ee7f91c055e4cc3fc8c24240d1e92932bc4fe4680c0ccb5da64328ee1fc45e66cb5d84191224cf2c50f232877449fd8e22e214cb91cc52b0815d92e4287f44ccc40c972154a4393737698d32256ab1)))
(br 94
(k 7 11 0x314b91a66397225697b4c6998ec5a4bec8b84b966b133e42f515e11563a9cfa31d1262867b4c53abd73190d74b96635cca62899b5ccf1f6629af2307b26daf3f8e89b8a86995e7b234699f66ba157218a2bcee2d4d6fd0c54d8fb3bcfd22464a6b4cfd2569f92b6989f9cd8efb12eb309b25d6a1faab63b5d1301)
(br 99
(k 7 11 0x25c760f491261f4ad65cc481a9298a0e7db1424ccb4b8cb5da2a4dd15476061767d2bc3890b9bc0d93191032bd3a3ec579af1d085a36976b95efd4c95515ab315b313ec81b5c1bc81569cd1215a4ec54699f662c7523011faae95a4a51a0714bab490bf498a429d588326bb310c9aec6d290a0d755a4ec8522f5)
(br 129
(k 6 11 0x699764545dc76925c86d62c1c3fe561771741e669bc645da368c86d948b12e642f508d5da0e474699b412f2b4dda6ad274d627e99abdae33c48a7c4e9b58a4bd2b2ed6701)
(k 7 10 0x41d311a629d5e32d77190bb25d9657c049787d99bd41075dc6501909010855a9a72b486ae2021ef1d49ad4316027db4c4760e405191de2ebba490745c809f6d365a7c4056a1179887d1de463ed051014cbf65f49192f55d90718b1925ef51174854997a46214fd95c055eb3))))))
(br 14
(br 129
(br 93
(k 6 8 0x29f172667ba7f0d464a7967999330fe48c8e7e18b4f97c04a184d98e6621c852764225c32cfa612758e4fc4291b4950cfe21ca19ad2307)
(br 99
(k 7 11 0x56b244792eb118a80a648c8ee4650151a2423c975891246501236559970d4c984558c5528d1234ad40592448f721a6b967014c8d126612e43d366f19256998a59bc35626d18a7a92b1973320aa6993378c891d54c9465a214b4f2bc44a1c85b5e029d0cb839077a895a0c7bb2e1a48d41808a50b165a0ca32027a9a214a7f86aae6e91)
(k 7 10 0x9bc048098a25d6231462a3286ac4da2028d2c4b921a80a64c218b073d519193014e85c98b070cba1a9e83bd462c04629073fc3522af1324f8b11fd2e294589fd0a23280a647b99eb91378c92b12f3786ac4da2e4c5404838c59bbd44ae0e14a6b14a7f9b92b7bc3522d3)))
(br 94
(br 72
(k 7 11 0x3dc890b580b3c97a424fd378d87b98e3ee7f0191dbc62a0234c2033f57b5cf73d8b54487ab4cb567d2c869ea3dd962c4cf26695bdd721fc890ee35912fd34602972567d9234ae1a434b90b544c067f15)
(br 68
(k 6 10 0x13e2c461a7d0ad30539ce0235d3ac70735888a9ee9b25ca7868d726c7da567368831a5c18d2ec31234bd2b4fe2a4ba6c4d92e455354e9ce02b5)
(k 7 11 0xb512e810af0fa4bb4e1a8c8d362a149d08d0f7429a4815184ba056ad1262296a331caf19e7ba5e1a0faa32bc34d8a8525e321fcaf1465798419ed34d95e8514e274b5468852d63a16a8d1867f868771866b995fa9780a647b88cac4615783ed023ea5c67a15a6b9)))
(br 87
(k 7 12 0x5d8bb5cc1c4ec0413b35a5aaaf521699977190c23dd3225648646851b56232cbb46c9fcac3d977234890746c53d77232025dcfc1371720e4d98d4e2e5620ba308c632a1577330cb2e56241d1553cad030d21aa1a56436464fd2f18a8ca0286c8c435019f82766a9fc06475d3088f3988ca1ab120286a462ac72568c9195d92b25ebb808c526a9787f2ee4695c0592b3)
(br 101
(k 7 10 0x1014362e970814bb441230d68bdc4c6028c848c5ca191799a061a4bd074347e9221ac9b99c5d3e13e27e67070a7274c64653f2f0874bc5da2bb16a488914b8b10bb5c96a256f7266bb48a061a21ab116245d76914fb4c99a627d8970e64ba94529029d6888f08736a7c5a8daa50f5ae8875da2a9d5886109643a5c2a8c20c6874ea1abb4c9311f70111d5ab4490a2ef50d210f373fc3522c7)
(br 122
(k 7 10 0xb9192908a525e2e911724fb4c09d68c860e14a5c9229f0fe325223252ed116264ace2ebb14a0e230a353a1841ae7b8594e972ed9223c40a5c4f92e61242aea75620a58dcdc51a0e46cf6611cc3ed4e588a31ee1697236839418baed22c7)
(br 66
(k 7 11 0x1011a67b976b913234d621625a994539a67b88d2d5195dae5030d080a1abb224c548851bdc21e02d32c643aed322ec4ce1ad358a7c5b56a18a8d5d8697eb441173469a8ec050d7b8225670108da474514f19b68cf7eb44264b92453635cf795a370d5a8316029f09f4891b4ad625cc35a757)
(k 6 8 0x2244bbdc7ba1662a442c61a3ec8ba469bc3522d3132315222c4913984cc041b63286ac52ec72325c919435122b4c53ec91c3522bb)))))))
(br 104
(br 93
(k 7 13 0x434f2b121a474aa8911209a8920596b50ff4bc21d2e59c5dfa32c20536b986a1426697a7e65314fb0ca62c1e3a4cd2f48d177e865c5d073ed2386a440cb2146572244fd2d41fe6959b16922373f41c4b967177a85520e9181a34406060d698c5c3890f2f65907071aac5dea9d)
(br 99
(k 7 13 0xa7c6d2b48c13b1b7a9973721a8caba1669d2aa42e6ea57a89d232a565984233074ad2641d177a844ac48ca959673162099c063a94a335b1fa46cac52c6d2611a4ed6cfb09d6bc6dea10287274204718ca9596970ab488a32ad1a1074dcda9325d6208765ccc8691b2b2baa688d1fc8786cdd4a4ac9599685cdd3b03)
(k 7 10 0x3d62e3ed4f35e5e1af179b84b90b2f1ae4dcde3611267d9c234856ba7c4bc5e6611a62937234c50d7ba8c4a5ee13ed75e895a52f7659070f64493367af4cb399171fe6b89f3987f29c894dc6c4354a3993633daea31fe4ad366b89b86bdd0a0ae26a34fd2564dc342ccd236895bf4ca9312b4087311a9b448833dccf29cd2bd10e408818bb2d2eb5)))
(br 99
(br 72
(k 7 12 0x988cb839f6ad0af0e23fb2c359af034e8d35e8859b4ca4dd412165e90b81a3d313ed5b0117a23b0141cf64549bc0e5641d762f5f6c5103196bb05565ad55a26f033ecbb32cca2eca71ee53976654695d1cc5e9969725632e6f036987b2ec95a1d3762c344fd074de1a1972f0a72ed5a4ec1e422953f14b03196972ee2ef5)
(br 88
(k 7 10 0x1f60db496bab4839f6c52067e841c8465976814e8fd196819b46b8e6bd448fd2f46d62825a5c23ce6bd0e62ed1543b2c4cce643c0d5b1907f4c8895a92312e81cad490c56b90343cdccb3c8fd082449fc4493749b14db0d0bd4089ba948ca04c220c83b2c99a5f490875292f373c865c853af5)
(k 7 13 0x4345dbf48c91943903102cb39ab465ad44ad0e35e069d1ae29cb539af4498f65d8ad3141e55a40ccb4e9fb011034555a7ea3b1913749937819970d5290332c81997013ec8197665c350e13a56c64919668a88f2ccc30107f808cb30c355e4c44650d4055e1ec835e9845e9269740dae9911a3f4a5276020f659c048c8b380c0d5a1b48d91b35a1653ab41866a40a35eac9)))
(br 94
(br 92
(k 6 8 0x10b0121af72321e429e465d1861a2c432a4daeaf1313ed324488d23d223ed0d21a8f42895bec4cd2b7b89767c34f2d3)
(k 7 11 0xf72bc4355ead0c326d4622e9ba14fb69b140ca42a6d46262c313685698655a91548d0d0f6d72cd5f0107f5a84992e7326da6434f557ac467a2e21680abc4052e3ed9ed3568d34dc869ea830c228ca2234d30162a4425c29cfe134a74b9ef0d22a30c1ad66d726d2e274e7015a839a14b51474be9265bec8b9069bc342453e5ac05a689))
(br 89
(k 7 10 0x9925ef5026d128580ad4818713ed0d08d4dc1c8695ab1a48b17a83d697170977f94940d0f2f20e2d50f3f80aec1152ee5e718c8bb869172433f1772306d46cbe0241d193d48ca0ec50da2b72f48c2b8c32b4688dcbc36cad2356c0592af)
(br 79
(k 7 13 0x3ee5e4bc5cccdae8b891c050d7ba8c80a1a12e7bae526b5242314fd22e8d46497bec2163b07a492f41c2760f2117317659174050781858923177a839c1c3b9ea4cd971753c438e64dcfe1abb18a4865e3162e256f70ad9898b17809ea26b2f7d842cc52b4cc42a248ba461ad3)
(br 64
(br 134
(k 7 11 0x5c94b46d2b49996b514e3dc95a9d1a46ccb3f8b10a7368a73dcbab94dabc83a7e0ca5cc5c439373f429233b9212447f57899c1d17659074fe06bb1079195732c5397665cd465cc62e41ca0a476717259d5e65c5e66146b92c428d72589dc91a2e919b82e60e9329c39936f733e56d3)
(k 7 11 0x1194045d8d32ee3234cb50d6bb809af4909b6babc579ee097aac7457ab5a61a7010d71915b315db2c6bbd45c83f922d32ec499a623d76b9838ad25685a66af266bb8c8122ad698f741d766b036c748d5c94a2ec6b16d5a8f04d9b499a6a8d5789b4eb5e022373f2430733deb03))
(k 7 12 0x137434264b12b632325ea3dc992c61a107499c48b9ee836290b2349b1ee4db146b92b62b24559964da660221ab15cabc15b378c84996297294cf7a88d09d95a3c52a9a919ac9193247522c535e024dd1b2469bb14f70915398a28f234fd624adeeaf01855a89234855c84dd2e79215621971725665cdd22d30972950a1ee9fa2e85282699e572214539551224626b4b7a9971748aee1a77)))))))))
(br 36
(br 179
(br 129
(br 140
(k 6 10 0x1ad012ec7fcac53617371824de56182930bd80a5c9d26e8ba8cd61a260a0ca38589d149628a34eb053623a9b21c2053643c1d7733)
(k 7 11 0xb9182c515d94a8a42e3ad10d65d8a4aed1a22a8eae5364a495c55a62ab1d1a34562c1c91a4250d3794bd4a0893948893dd76525412c458977291825dc5499a569bbdd3604d92f4197a5715246978c129ab19bca5a627ea58c19bca4176c191d258b0d2822bd760d72328b2b29a95cdda60c199c75290c32be52a2cac4894524d5ebb629334ad2f4fca6cde1701))
(br 93
(br 122
(k 5 10 0x599a32312a9190d90c1c1cc9b25e6234495294b326c9714a598fd4bd2e521cc8ca82873466717)
(br 101
(k 5 7 0x1fac7203171338e9fad1117a18d30fdaa8b9a4c5e6634e5f0d)
(k 7 12 0x10131c4ce32d11a680a33212429792f5041ce0e43a56670d0a726e1a25c7b2428ba1d2a4650123212e8d80c5c4c9624bc8bccd2348c353e4c443cbd235994d266fd68883cc483843c1c8cd1e1b3321a5350d8c8c58ecbd2621b1711d4367f2f23218a91182679ce1b233bd24267498ba4245c99c86324cd2f4fd1725e91ace024a52f0ee242634ac8ca4843c1d3f4acce1aaf)))
(br 105
(k 7 10 0x55ccb28a2bccb7ea54a6860a9cb127dfb21202406923150157901454fd65c5c48d2b398cb3d52e8ab1ca6a2a7d9ea2042659f218c88aa6f491237ea2b4153602bd25210a9b32c3594f41919294565e5accb52e6e5048a89394929505ef4b959310c194d541bc4ba2a818b89b91d2415e6d308b12250a2c460a5e934052e126878ad06670d)
(br 99
(k 7 11 0x1231ee62cac9bc2c42e523f50b908f58c9232867ea17214a6ba61095bdd1a29c3ed2ab1225fa25e99a57018c8919ecfb2632b629cc4a51a24695c05fa3ec7a97a7da7421d374ccd67da57018c83d67e4b1967aa1c3d926d785a5c80a3295a16525015e99715)
(br 87
(k 7 9 0x45cf51830d1217a8952f6329d1217a860a9e1b290b98392145dea32c94a669b86ac42f60e52c4dccc3f6832b86bdc4acf628b2b8c8ae9475052e59cadfb011235e89b8b839b054b8685552a5eac42948d24d2ac12baa2c0656c5)
(br 123
(k 6 8 0xfd2632b2f4a6a3a4f97b070c58394557656d103daf4cb7e851d248eaf58b010b5a58932f40c6a342cdd36504b59594922a4bd05970d)
(k 7 10 0x33c6890d4692b13e68cce324fe16932427e92367a02858951fad114e58c3666f50b380a1a26d193f5a2202b32568cc34d14987eb45964cd1546499b44112fda093f1fb33a4c057ab51022f50b8085949d99c650b688c518a4dd338ca169321a4e99e08186a2f338c92345d8a85bd582a3)))))))
(br 190
(br 133
(k 7 12 0x8cb5e06346621af0395d3c89a56525559987ad3e631711740e9a4c69628a8ca63172027ac0e9e2240fa9740af45db444b9762bca325e96b31ea80c0cadb1e932f096b441a2f731e5ac55547b89363cc62618b2d4c5ea262c77dcfc6985aa5ca3598912c480a057a1fcb53dc7aa5aae90aa36889f94d5554943844d25ae970d77b9975d6392d2b2a6c660737)
(br 98
(br 152
(k 5 7 0x344c70bba490d3450a345eb231466997624c8dbd58f2f0f7428c7136f7968c729eadaedeb17)
(k 7 12 0xc115ec74342034f99a7f0313710181cce3b5509bc35826883995e31cbd4898268db42bd626895d60c367e21a57ac444d37aea1ac1146d1a5cb4608c1405a65987ab05018b89ba5e4bcdb018197a48c7bb047ba8c45e6697aeda34518e5197612386b4c29606224e6c75890d12357af4405a65da7c7aa6ec748844922c72eda2244af13c918c79788d31cd1959cc99a5ebb07d4c8418ef0d4b52246c0d8349))
(br 105
(k 7 12 0x55432d8f3110a45d7640d9e4ae2b1919ef5256fb18e5e8bd40e6e2069115a812f65640c8bccc81cdeaa7d856b1c5d9971798c044be922944faecb9097185265db04504a0cbd264297a890f24894d4c549329723fca4cbd12b199898d2c5c94f4f8a9314cc296b18ecdca0cadee22f3129f332832b0c125d260f69122444922975e92381cde030d)
(br 126
(br 123
(k 5 6 0x12b48c0489a56d718e5352368cc49b93189844cb62e0af60d06570d)
(k 7 12 0xd143448da28da7e97068d265ebb1f62ee321129729265aee1a5e8a4ad49d07da1b2d555495aa5c3d5498baeda33307f0b38d90d2ce56970aba4cf543b1e6e1fc27d6a732bcc718e5995b13e59c6c59d2e4255cfb1663bc6c3bd2e1a56c4997b4b057ace935795a5c9095e24c8d24499a4aee5e1fcc72bc56d4b59a5c2be5e99aee2f01))
(br 140
(k 7 11 0x29c8aa8c8b9374acf508d80d26364ad17126d107335d269f99a5c6ba9e5062a2aaa6a748d8099f0317a53e1a4e895acc99c0e02af12e57881224e615665c0d3a089399af1d13a99d5497a6f4d8094d5062ac722e31e9e9894921b410cb409a2a0a93179994d53c2360229f0d99d265ebb)
(br 77
(k 7 12 0x4047b8468fa65cc5769f08d80c0c80af48a92e406064056a4055e7bc347da1a25d0360a021ea97679175d9134344292665cc5eed1117182448af2d5630d058a5d6ad199899886cbd668ba56978092b45c60c362a21ab145441e6611ab397c06064cd3f0a786cbc9f840cce1a81c1c1670197a62224812b6d199c5d76405312564c66e244b196c34918cb9892396b45ef6d)
(k 5 7 0x90ae4f519e5362a7bc34435265d917435ee3d58f3115e2be2e1ee5da4d3e5357a2570d35e0701)))))))
(br 98
(br 152
(k 5 9 0xd11eec112d6894786a2e25a857ba8c3f52d4aa2e5961ad30f745e927aaec4351549873575eac7)
(br 150
(k 6 11 0x44ca309f9b94ad320eaf14986883a547757ac410b1351b4444d4735d376894786841d762e435a621ab308d30a555e4fd494de06c1)
(k 7 11 0x12b0819e6033f21a638852c486a02915ecdc9593f4ac9fc0e3b550ab92ad30c12c52aaf95895abcf58b9371a6b15e8bb6892b257074de0745246639374bc35c8d465d89bc343692f4ace6c7246af58852cbc7da0b2b09f678c752cdc6387b2360323488224a58eb1c47646bb6895d232fd43456e5e26ca52447b9ccaf958779bc758349)))
(br 105
(k 7 11 0x7d3ec8da468ab1c97a6e2f4c7839ea4de032124641e5e42caac066f0310b8c897808a6c055732d2d98c5c5e8bd6791d7b9318a843a251517acf8c9f62b5151364b9f71d262fd80cac97a564dca5a832b7b931296a7cbca7cae2a0cb8bcc52b2560d66193697216922144d8d6975e94d81cde030d)
(br 133
(k 7 9 0x25a2272da5c5c4665a4851731e6231c96bde574723295a6225a2ce0b4718f5b22e6b9f659d2e932f2024b6264b6560d17bcb66244cf5aa8c77dcfc254b310159ad52e45cb3202215a2b5518bd345ee1ae971975d6395916a44d360737)
(br 126
(br 123
(k 6 8 0x90844d2656d706bcb54995b449ba566bc041269d959134f8cb6391348da33113790a62344af9692d0c1b2d06570d)
(k 7 13 0x149162f5049c06926891735ca75ead4089258e64dcae1a4ad171f6b112b3eda29d998d126f0d6784f9a259a4c59bd42f68251c4388939a4e92b580a5c4cd6235c95a470d2ce02af095294735061a9884c93a8711248d2b4a9cc27f2b3991746ca0a8f2b3ed0e6ba5e02c7262345179990d14186abc688609230d346ca25c63a4c774484b98e9380d265ebb))
(br 140
(k 7 12 0x31cbd04bbd58250495b055e1a2449cd8f0d0d7958658d6972be2e25d8e53c4db5e069d10d408b360899a56c1819415258f1528e0e681a4c81a56972069d6885252696b450360b3c5991d6897a4cd2b4de0625c9089795a4c4ebd499a6f0360917267034ad5e4555512e24c8939c74ab91b9789740e6f4d63c04a39179888194786c1c3d51dadc5e6612b0d2bc7d9663041dd836586d265ebb)
(br 77
(k 7 11 0x2c50109d98bdc98aec41d769f1f67a8fb80af44b9015a91d4c57625b317bb44455464fd2e405155a8b14055e263134cc4bcddef0d10735e024550126ef786c0c33d0139a2a13af54b89d21b1525699a5f018187db445654d86c5497a6655e562f4939f92f48e07015a9073d458c3435e0635e1a59c055e4fc86cbc4365e9991d9fc1d762e491a570134468cc4304918e9134ae8296c35ef6d)
(k 6 10 0x3dcbba4c4c5dbd48984fd772180d544550155b5c22eab7b90744cf55d8f563cc44991b44cf70d18efb)))))))))
(br 129
(k 7 14 0x8ea52c50c199c6480901948c11194344bc051ab518a80a8e664a66e6b1a23447b99f0d4051a5153333e3225468a0c515065155f0162843682f769cac4550114195bdda6cb0da4e8c1628f54dcd619262c1c1b56235c362a1ea86ac49d1625554960b166634462c1c4ae829bc35ee9b27e115a0c3462c065e1418ca1ca4a0e86a6e66bb2aa4851d555a24a5ea52c99a7f55253378083062f330a5a6cde330b)
(br 87
(br 128
(k 6 9 0x182409233518b3307bcd53f918bd31e667b0779a8912764697a66cb0489a70d4092a48d2f4fd66bb2ba34eb22475714a2ce534b9a8b3314d34668b2b)
(k 7 13 0xc511d1a6b9588732cc90a557662c1c99a462c6522747eac4bb90bd42664be5234cc3211fa619a66593691136c15389126a99830693332462a815d8c16295512941a92c525e99b4c9b58c343058a4ae2a0bd22e955896c7b998c14852f21a4accd7719))
(br 101
(k 7 12 0x8119e19e9199b44688773f60204da5e56d11fa4dc356af723a2462a274918084dc1e4226c25666f52163f53f018b9170919a9367ec8c41ede4bcbc8ea0e21e2f3368891bf47bd0c2aa9b8bccc12e914dcbe1abb1ea2d49d264688773ee02892027b8fb8a93348d76919a89bac5fa1eb2f4de16c7086aed722ec5d94e63a1b29489553ec8acc5121364cd230d58929264a71025ea5c7fa7e02d3)
(br 122
(k 7 12 0xfd33c7ec050b0b12469d4dccc12f011230b8ba6e33d0b9f8730c968a1430a02979983dc04204e64bccd0b60a8c25c73978f67d86b90e974a616c70c186a42858c7948c748d0780860c344c92148af59e0bd91a44c162b4c858d14fe460d148c8c9aafa86c860e2168092331097a38918589780cd42cdfa4892e294b3091859fa97a5ca412a7d122529cc9e21a874bcce2ebb)
(br 94
(br 105
(k 6 9 0x11910ac512e4499eb909bc34c242d1267899c358a9109f428fd4887dcbd2b39886a449b25e959cd2eb11324888ba453e0d6a6c8c85455461cc9118648d2b39bf52f01)
(k 7 11 0x506668946435c73678409cc58a6e66d1085a0c9f9ec469adae22586224e7010919338ca15a218a67c349899e99c65014c8cf4890113a80b456aa3044cdca724291936d10913dc056a4cd15123adc0546f707344915216970953d92e449cd620831ee2ac513f3dc2d22c7))
(br 66
(br 171
(k 6 10 0x1ac6b9ec68a1a9b0fd68a323f60286ad433da21acd746602a314a4050d4ad3e29cd6314b53d835c050d3154610595b445aa830d4dbdc4051995835c062e1ee35d2c4fa6c3993643cae1ad3)
(k 7 10 0x26d0b2174b11a86ccc4f8fd68ad4858f64353622e91b450d5abdc6798a2329980917465a2112d15a90d247017ba8c80a3241d018b92f48c488a72c5033386b4c8c92f808b52460e40507908971724f92b071ee4bc062e30499ac4979179987391a446091214b1748d22589dc306665888bcd52308732973338a8d380a061a20f1729b230f67fc65a2bb))
(k 6 9 0x8ba4648d2239b4c858f7182c539a8c858e6c719e52c91bee027b9014846bb1e16970c75888cc5d2344886a4323046bde1a1a6031760852e2e476470129652e6a9790191c3522bb))))))))))))))
(br 107
(br 90
(br 129
(br 128
(k 7 12 0x4552524a1fe3b4304b9668386f44d063b271415666628e464de4a48d431824bcce3b1913352e3b0b19e518837b828d9f4f06ba5c1e4a41c67a1c52e0e44bdc33e3233d12a345cd468992475255892116522a9fd64ea92ac449646f72869f9622467f44b3496246f7468af4fc1b5069b8d191d3d469b)
(br 146
(k 7 11 0xd1122908a368ccc2967f4094b48c54344b39b88a9669d166d1a7c2c458f622d524da424549d408ad2971541d234887b28c9ba7e1ec6f91a6da2f7091418c732d1e4f8d1518afc5464cfd0727e99a5268c8d36b109cd7e564655557e66102489a26f21683a7895d7c839f8cb918a914d54a052125632a0e56a443e8e2b112951b4696cf)
(br 134
(k 7 9 0xaca1c40982a314154936cd051a2e962059a7f10623d965649bd1d3623cd10d68da24a387599c643fd5f9986d3468e9b51ac49a906959964d52b32e46304b14cc51a422567558d1e32cf0959ac4a69695a2c4792ecb54865cac9fa9f2d27e4a582a6cdd364dc67cae6af7)
(br 140
(k 7 9 0x1c4d130411ea327502275831509d688d14781832d536427557c2c4551d4783452e8f10665936af27ca3a8ceab10a36089d688832e485ccc5ccaece28f491628eccc6084ba25632d3a93320aa6a6a810e25cc844151d5c906c11494bb4516cf)
(k 6 9 0xb0c550b2421c4cbb0bdc204914869221c9765b3c858cb7b84d53f4b48c9094982a5d9eb91231627bcfc96da5365983da5d9ed1090bdc48b3e923dc48b3d9611d45bdc9ab3d7233da307)))))
(br 101
(br 99
(k 7 11 0x25e9723c4d4e24bd2199840a26167ba6496949a692b3ec89d262a9284be2af786a4411ea9868832648aa3e323fd12b111e49c93c1c99a6a93a467dc55224e459a47274c9334bd233ec3f91f2744866c9c8ccbd2f01)
(br 123
(k 6 8 0x1071729733c33e564584bcad7233e4aa912226b4180af4998cf9b89b978a926d373191541cb933d1625e9733e570d)
(k 7 11 0x4365f151214d50d2ce5f0104d6332f4582eaa656cf067c3467cad2e4548923286a5c61a3c7f083a5e026f1194091912eb990b3d1733116465015252e0b18c89780af444962a9479252f480a2cb33f89714e4baf4b3099358a92e85d1e4fd29a82d450140a2d9f272022c4cf868a74044cd4b90b3d1612ec913a67a6566af)))
(br 87
(br 128
(k 7 12 0x67a16832ac3d8c7559274bd3533d074584fc8d36f722e8e8b333dfa4e89b1fccf869e42648d609150854dacd9226a939fa6522a5999f1940a8c22a9d4758e475255ea1ab122e90a1a2469f6788f2469b5884dc5c2cd372112e4dc3592cd)
(br 92
(k 6 9 0x43422e2e59c2c8ba5608186c5445502c125d1623446904a359a9c0cd9a9ed3e4d50d20e95a33214588b1029f26566cf)
(br 134
(k 6 10 0x5451328ccd13695a961198aa04c151a9c38895a971525d2211589a2d2b6494b60bdc598e220ca322d82cf2969188329c958c7a38ab9999e718c936b1)
(k 7 11 0x48e2abd33c90b2483a564dac448d27264c91074acf655a4eb1638cf32566710b36093a11ac72cc8aa052117a40831a051612128e668b3ab054e1c40e3354ac38c8516c16789f1334187b47b1c25d064793626cfabd58c648583db1d217b8b367845b1cb30ea4ea2a8112e7b93a25d4f2164842d153db1d22ad))))
(br 94
(br 104
(k 7 10 0x11a4490aa710a9b06f4d8cf5390133d3e2264e730b35390126acf4f9054d9fc35835b054e2267f23e1649483cd45993e6b8089aa7c49c4f9b88313c6ba5a9d9e8b0d622d4e48d36f704d20e0a23229e56cf06327ca59be5f013592b22c95a6dee256a720c4fd2b448ff3aa6d6297)
(br 128
(k 7 12 0x13f3ea5c4b93a1f516a70d67ba6c3dd1e53d073e86b3dd369109b7b87ba6cb311e59a5cd69908ca5d065392741d194789f45c25cea1f59a92cfd36b10c333cb323c9b0a5ab6fd3793531a5c4598f13358638fe85a9c85a5cab27e9b58826e4693c54999fa4fe4e48d371d1564d917357b885a2c86a7eb324686a2e0ff239fa6d9a89)
(br 134
(k 7 10 0x12130489889b054e1e4cd135638ff1344c5427c8f6392e31c3ed0697548893f84fd2efb4dac48d92130516484cd232b14bb3c3d8912c5562acfa1528b25c89aad124cd4b113372832b5392b29d2d11260cdd36f7)
(k 6 10 0x4dbdc4dc54cf11e4f891d2491cfcfb4dac44c99e2742a5164bb3c44a9d022271542c4487d2249225cea3fd16a704cece834b8891f516cf608a71364fc6c958634ad12971063e8ff4487b47b1d6319))))
(br 66
(br 104
(k 7 11 0x2021171b679237ba0b6d16223222e6ea726e1622d9e7bd342ce1614653acc1fd0e35a5e027b822d4f2746cfb13e51c4d9efd0cf0cf3dc9a48e028d9a885c4c85c669a29c8912f80acc9726e93a36cf7e9232c49ac04f725ea691b9a8a391b3e1b570897b8890972a49a8b679632d)
(br 134
(k 7 11 0xc12c445d1b9aa462c667150fe459462cd124dc042cca78d9234cc45c6d1283b3c97a664be961168926e6ef718258844b04b1678a9244b11c4897bcb4608a0a9c45b062a58859a249b808ab28c9b7b87b20e8b059cdcca2cd131b14e4bcad9f57)
(k 7 10 0x41c1bc97859ee538812a49099b5567cac22cb325e161032b539070ab95aa5ee116a908145acd9f490449828b16697859212a4b32a28aa0422a9f45b054e2a49f58c6433d17458cd0cf9ad5d3e23b210d60d631c754735051a259e66d256701)))
(br 45
(k 7 11 0x589672b27e7ba6c9084f98e9d18e8933d8227c47b1d63190ca4d889d0491146c144826e2a91225ee3059e0cf51a251913e9b58c34324e21138aa2d22ad2261cc95a5e661464bccd6211ec7858977b893a8c41a5c2a48d51967250834de969386b548834ba2d9ed1)
(k 6 9 0xa325c1fe1a92a6c4d9464b99ead0974855a2244852ead66b1c42ccf90982b30f733e1a1fc26e1af724a9d38851b05128b19e3dccf07f4dac64a1364bbdc20d464bb3d16d1)))))))
(br 100
(br 87
(br 128
(k 7 12 0x36a349d0fd4987ec35324bd2345c99c0c3b9370d4688326c90c0cc74e9e41172f4ce1a48c3fa758e13acb81bdc26cfd15691a966d4c8fd4288b26d171473dd070314b7a936b34689b31d034ea8c4e93626c9d1b6062758e26e1ab1040966935c87b2ac63c9d0b09740a6d6218c931fc571371709b518db034684d8ef0331d3acd)
(br 98
(k 6 10 0x2c4910869ed2228cb110d418793dd969136c0c1c495a1a89a44da0da1949b86a462a8b126559510dab18a847936b1918cb26c36aae0ea91071ef2ba888526691a5e83a5689aa41bc7ba398682f9)
(br 134
(k 7 11 0xcd19b6d3f49c88b26cfda084b93e4230546174a5a8e52a70e21c4755487928d134691919b3511751a268d11a549368cd050244ccd2358229c9b25e899c4b948c5412e8b32e6652e26296ab9c43889a53a343e4c125e82a9097a0bf656f708314e9320e8f3292b41c36a4c55a5ce228c15c7ba39dd3652d3325c2a46da3897999d632b1)
(br 122
(k 6 8 0x20a1f33351a9c8b9f22ccc125af9978b3304f982849502b33e496b059b0b1221f5174083da058e13640d3f41b3552b1)
(br 140
(k 5 8 0x83a744ce568188d2758e11a56a2d0351c5489a425462a235830b04ea04499b6065487d2758eb1)
(k 7 12 0x12d0cb4e838b35218594f550e265c1c858f724329b0c4c2c4f7ae8f72c6da3dc5990290a4cb1668b305d4ba9dfa484b142c33566858f97bd86262c4a8c553583ae4568a5be4b3121599f275858969216688d1f4ad7cc2c52d1328d1a2059a56c55261f459a34ad538c73e4659f2204f6ad4e88aa0e91a04838e2c709b66aa56325))))))
(br 99
(br 122
(k 6 11 0x55a56a91662b51e12a932b44bace5f0b1271b4c142cba93736ca52a82919151469fa8da57291194b86d9bc2e5ea710b49eba66c0427ec12cc4663685a5e5e1669524c8da5cfe14793a56859ed1eb1)
(br 129
(k 4 6 0x254832b4b315a42d667f24a2ce56ff)
(k 7 13 0x10b119609666b12a434d12555621a9919a955991934455a570d549bc42d667f14e4bc4662a6092f2b42d524954f4fc25e562326f85cbd6656c544e28c91f2b589073dccd0cd93d3d576507ba3c935489908699a934caac4bd1333526859eea91194b91eb13889d12b33552f742c2ad0b9890792ac52a254b32a49d0952764ab16883fc2c988e268bdc988872ac7b68a744392a1ed1e263274650b4bac55b2d)))
(br 102
(br 89
(k 6 10 0x12a670f537a2c97092a627ac9d0337a4c24d2e24c97379ff011034d92143436cfcff4b89b51ac49ba4e43525106f52069b58838c344fe07258a853e072522e93bd61640c459234dcfe027f)
(k 7 10 0x10d3d44983fc2dea1fe06ad0ee097998fef55483d9fe06b10c25c9822b53a10d49a06ad8a927081a2ef540a6c20deaa9588f540e02a30952b65a1dc226f73b95a7aa2c4a9eb173786d1eb3326cfd1267aaa51eab))
(br 96
(k 7 9 0x14d80acc379213f86f8c88b27eb38084b9ee6f1fe1a931622c61a1469d42c4dac52b2d10b59946588f703ebfd36b186a03030f9254de24e8b45cfe1fa3facca78584aacc4d52aa38089728c5192d1f5373f1fd62f5)
(br 84
(k 7 11 0x5994f0d12e85b444b966f5049997417cb14a68a3629a22b44ba0ed115645c35262b53f12b2b1570d0718695af90778698a569a28b96890d347ccb41bc930de8b25e62ad08f22e567cb144b86f1dc7f256973a9374cd2b4bdf21847745c3596f707bab4c57c8f74552e59862a6ccb21658bd48d8c54a5154d996455170d20e42df228e2a15a96c2c9fc5567253f851e1ab1246c521af72828c8a392c55ff03)
(k 6 9 0xb11fd011f253b149699681ab48194ed10ad44df226b0144d2d68862cb61a818d13e462cb46890159bd5faa3))))))
(br 125
(br 99
(br 101
(k 6 9 0x224911ea44865939fea70c5a7862a64914faac8999a408c542c66ccd3221d1348ab48990b66aa44cd41204b188399c8d3e525372674f479feb1)
(br 94
(k 6 10 0x8d88993c050b122c5101b79374f841a24106894fc04c59fc4c29c9f2458b0533420c53c8c99a7eff4f8a90aa2a273859ed1eb1)
(k 7 10 0x8098aab18aa91471fe7e25dfeb115a28c9fc4c54b35120d147ab6164fc4a95b05152cd4e8389a2ab13e4cdfea3628c542c1ed1e51e7f25085a3c9627c772e9d4434fe4cc9388954d1d1ecd28e99bfd632d1125595228e664a52720b4753854a3e16224a91830526e93a7ea36293f25285974a6a168107b3f893a7e7b47d1d62f5)))
(br 102
(k 7 11 0x45ccc998fe4989b24d9ec10fd067aa52f3349845ccd96b904d91e29265a252f330a4a24b9458989317ea242628999ae52ecf54880ae556bd266197333f8434f54bccc32e663d67e7f548938a4b3c435013d5373f11e449732b99a5d7ab110d2e62a8083d67e9b0969270d4493f7aaa562a3)
(br 96
(br 81
(k 6 9 0xc52467fc047ea4e68a32224d146a4c4487524d8a25ea3b1449a2e1a7c899a744fb15a32d025d030d3444b8ca7f0c53292341a7e66f5)
(br 69
(k 6 9 0x13689266b91493587713f67a6c46d9e6b7ea264aaa43f5264bc99b3dea49c46d9efd0d64accd7aa7)
(k 7 12 0x2f4f937c9d4e12f8092abd3d52710d3e4d64a963334f9cc344ea1277aa9df27f0fd5393e3f55225a86ccc409364188344bf57a3d5f224e910cf24d525e93efd13f333583f53f6794ebd8285ec0495c2c3f5ea3f57aa74a8f510b245334acac33e7e85a3221695404f54886798d2b1674dcfe66bd09fa44b3ccd368cc356297)))
(k 6 10 0x9f9a2c508b49ae43167e22c85af4518fe24c438ff479fb15121ea5cca497c2d2e26218749689d4978c52e519172d1a58a3af6362f5299fa2d9ea9))))
(br 85
(br 87
(br 88
(k 7 11 0x711b463c1c4aa5c4a8cd25ce21729741e8225e325d136628c54a86d071869eacd54890c3493bd50512a2558b2d11e4bc657a107151ed8f471075e895314da49462af462aa67e1f48c9b41fc1d8e9301ee6d5ca7c9513a4c9274ab1ce233447a7ebd4d94711f334646399a18e47cce3231e4a71266f512563a555210a9f0da9b1335e92554a3c1b4ea92a558b23)
(br 98
(k 5 8 0x15122a31e0e21a7e9c5f34105192b7bd447b9464ac06463e4899ee71a0a0ab9)
(br 92
(k 6 8 0x1231214ad0d54d0491a3251d050ee95c8dee22b47859d4335524ac33656a92321c6568b4b848aa5214660e41d2b07195c15f293)
(k 7 9 0x969c4a0c04f513e4ab2c82a1a136f74a90b7a8f709ba0a5602bd2021f32749891c05194e92341d2a1f263a1af70c738a75963d4952164950d7b9c59a9923221a7ab352618f25091ccd9a20d2990bd424725639215059a954e891a0e7524231e47252424844ba0e71a0c35eea9))))
(br 99
(k 7 13 0x1073458a293278089d1224cc0642455016692d4dc202c53cc8dee29d1912d488f249d3a829ee3dd9a710791f3050f2f74c896a550568b144a4d118b254a87aa759a7baa69e6f1a2224b18a9ee44d010f74498aa911291127a092791ac57a274b110568962c520e3362e9b93593c05ea1e49126e4ce8218a9922491378c5243339198429cf64cd3535c9d969f)
(br 102
(k 6 9 0x1eaa9046af6021237ca14cb08da0af5ee3e4b30a37ca3d26b91525e8bd2a51e3d49b2a456a627a9524dc8d3eb1)
(k 7 10 0xd13d4bd32d2942c45893d05f2c50893e49f11268a5a49cfd8aa30f97e98a2b4b925a2250ac54f93f18a8b18af916262a02bd10a4c52d629013157a9f4e9130eec510ab92265caf45e8852f572226fd484ee224c51f2a0ae69e6f1260da45cb58a4cc770db2b658b11415ca457a8f1133b972149918fda0a143bcb58a4dd25162a0b14a685da089148646b95ea7d52f7))))
(br 130
(br 87
(br 140
(k 6 9 0x85966b910b3698eb112e33d0b455721b4c7588fd1b4bd60cac498b1306164e59e93841b1c1c483589b68f031255e94d3042e52e60cbe1613b4729225e9aa5cbd9f21)
(br 122
(k 6 8 0x60a4c7b17a81a6c4c8c758ca458a467c982c509fa6ccb919259383169291243474a656cf0cf4885ea5ccf5892b60929297254adf30b)
(br 146
(k 6 10 0x9d14b1bc1c4f64dc8dee2cc7c9be1699102518cf19b0b90ae44adee8589d42d7a42d721033d8bd40d372362885ae41bc838186f20d7ac567a4427e833d99e18a7b206cb4ac2bef781a6e46b1)
(br 137
(k 6 11 0xf99483e97b270524b72b49a362a123273f59e06fabcae16b92522e47ca462a1f25b1be16ad27e5e95a116912c449b0656c5)
(k 7 11 0xf72c4a0a420e290bdc1be430b4c94933d22ad0da94a825392a0df15a49620da7ca3451d164988b37a5582c506f8587c92b295047ba168a99b4913e42d2a3e4812c4c149d5cb631424ccf468bd6296ca49c49ca930b4885868e3de8671292a3c2e421bc5b3dc3e6af2928e3e4dea7315fab9)))))
(br 99
(br 88
(k 6 9 0x24ce24acadcdd1e7b1323fd26b30629a28c9ed1e4fc8c918f51ec91b2d8a8ca0c85a5649d0b7a87129d2b09397c2e3297)
(k 7 12 0x131378959bd22c512a4dc9520d8aa31a2488959bc976081ed8a85a64c15e8308da4ba659624485b05eaa7095097a3bd58219731096d1cdf0b4cacc14937cbd37858f726f0b3148d1ee62a162f4f94590b31596599bc65a16974c8f742cc51233fcf68d1f28a8f62f515459bc9748862cb423e1662c0da2ad))
(br 96
(k 7 12 0x1fa27d1a4844fd5d2e9311b0313e42d663dc5ea5d4ed13146284f9472d68c4c4989f0b937a2c4fbdc5c92a979590b21695908938977e91a930c551cb5a22162259e973348aa168b5ecc4ab867a169390885688089a5b3ece9708967a2d7a17a51c550b272cf81c644fd2e3f8a362868b1495a071912b53c9d9e0b3378fe4d34616f5)
(k 7 11 0x32e4ab12f43e50361996ad2067c94e2457ac518a0f9346475b0c57c862c8d2768891a7e9b81c95eea31ea12798a257a25c7aa06a48f765be55a12f49093a7e9759893a5d7b311234d93e40c7f598f71370341c9440d492d892a93033f892a4291c0d062ccbd0e3214bbd5622cc9388b6784696c8b3f5ee9f127ab9297e90b908f749c24d3e49d0b67d5c67a17212167bbf6569728d72cd))))
(br 75
(br 140
(br 88
(k 6 9 0x8abfccf06d419362029b26685a0c95a9d7a4844cd0b0d12142af451cf66d5cabc17acfa593729e5617acf8585996c96c844b606a33ab045392f3fea24bcff8d847cbe16c7)
(br 81
(k 5 7 0x639721ff0324d831508d166ff099236969f60c0427c8d8fa41c0d82cf)
(br 144
(k 6 9 0x65cbc9591665abc538c79793e5785495a9f2bd969d0b92f427d32fd0de7f93e9d6095f0125a549822f4c129ab957c2c65899a96959b5724dc7129cb912f45b2d521fa8b264811067510638a7582cf)
(k 7 13 0x4ccfd0cf404da2e4cb99abc202c17f836a667eaa59e8719e33c86b2c6793365aa417526b95791b2930142c419728091b4ad9e2ce95af6162cc27536274d6bd4344eb4493570ba4f86b5e89f0cf20ca72e8d68b8686b68ccc165a586b225658dd248dc359e17a59d2602fd6089d167010d6a74ac80b2c2a4c19a91e4b54d3cc2d8f2f))))
(br 150
(br 104
(k 4 6 0xad2f42cd27292c426ea928d82cf1622557af7)
(br 122
(k 6 9 0x18232d2b54c84598c331c4bd26cb548cb24d5f2918e9795f0b15e112a360b3c3aa668590b27d9e1d497c2d8e1669b246a928f2742d9ab1)
(br 134
(k 7 12 0x2b466accc12bc2bd221c49b19a26d46896094b4bca3246958fe304719998e1d546cd54c540de49aa5960713aa6c9ba5ecb61890aa4912257af712132d524dc8325e4ad9a8960b3c83851b36969583bb043ab3c126da3c91238b3536b1)
(k 7 10 0xa942c42d82b10c7266cd3dce2488f742c54b3e4224e85b1c49d0b63b356231c63ac4335634925245692cb83ab4638cd3de7e0c754b34b1958cf42cf77c83fe42a91fef742c4cd0b6098eb14a8b142c33d1242ce22ccc72172158b3448d3e65bdd5b31))))
(br 101
(k 5 8 0x26227d037aa7457ca51518e66c04908f243552cf)
(br 77
(k 7 12 0x329333cc355ecf162242cf4048695b5b543808917aac55e2b4d11a231a069fc05eebd13397886ac55e4342668158bd4d1678b11630307f5899ef509558abc12aa72c61a1633326acf7a8cf3dda25b5434d48d80af49229c9d7cb0433c5999eb17a8a927486ac40b11d4e30d54b3d5e3d5153dc43552cf065869eab11669fc057acd)
(k 7 12 0x13f333dcab98e30480af4d17b9ec5c87f588b1549465983d5a25e858c0606cf17a9f13eb3358cd1a27ab045c99a3dd1aaf3dd2c2bcc7809159a8b131c7aa8c2f4c70d6b380c9cea10d5890151b1cafa8867c3444c0480bd59b1b162538ad345ee19b152c5672b)))))
(br 70
(br 145
(k 7 11 0x33d66a91ee3dd033586b33c80bdd3659b045c97a0cf1ae02c14d915404cf0cf1eb01a59fd66cd0f659b1c336024e98a7b99e0ff1b13a8099e5b5985eb143062a2f60262c4ccd060b165656bdcf630462a549290380bdc67a02cd4dabc14ed162880b342066b54b3cd1598599ea80a6426d8a91578d119f3143427d8a6789f33e3234452cd69f80c0c136c5868952cc9b808c5136cf8cabd82a3)
(k 7 12 0xb922a44b0cb314b45a06cf2362cc9f8189f0cf549360d7334f9672f13f1345b0467a02314cf24d72267071722e61680acc40b3c52445cd59ec197907153150b98a8b980acc20335a5b3c6792b49b0626af0c162841b062a2a4d130424da2b3858448a92bd6660c2c9289f2bd831589b1c33d3218f15166cf548c52cc59a06cf6893326acf0a69f50120d9f031123ea4c12715408cf4d9664cccf41abd82a3))
(br 99
(k 5 10 0x1324cd521378689a5e8da4ed448697a4e886a7cda92ccd62cb)
(br 87
(k 7 10 0x275074550b0814eb2c51e46c510b6294e679214bd261d47b16654a4e8e1facf29685a9ca5a169340ae429c93429525187524e8e116818a399b3c89947150bb0b40b0451a4233d0b4cc931f9032071533c97c2c304cf4d8cf8589d27d973340830553212970d45c8a9365192d9092d36c0e8eb1)
(k 6 7 0x44af53e27cd6c113e43a4223c99a7d6233c1acea45a7d83030d1628b3678cf9988ab16060ea45d2c8a90322e669f1ea81b3d82a3))))))))))
(br 101
(br 103
(br 90
(br 104
(br 75
(k 5 8 0x9acbc99a5210f3348ea30d21a4bc7ea33273589ba1a7143a2c8cc0c829ee3dd059387d4350f2b)
(k 7 11 0x1cc37ae43f8fb43a443ecfa3ed0e9d0de349134e835a2c8752acc4bc23c1d76073568fa1fd66479384de9aa94d4549ac939f415aa99bc35ee9326e2972f41481ac50117a81c6458a0b2b9390d0639386d5493352e072524e435532b7ba3c9b85890f370c6488d32329673938869cc2a64a8c8b186a2e1ea7))
(br 134
(k 6 9 0x8f2328752926256814bae45684388b7bd44e24bd218ca6412e71979ee0e337a893b4a43de66116f79bd4642a9132458f74788ca2d4eb1)
(br 128
(k 6 9 0x839acfd0a5c1d7616c90a932315b4b93acc0b335a64b19392e4d52b7baf44d64615e4790e4b87f25e47359782c63b495564f03)
(k 7 11 0x71579032929aaed0eb30899fd0b40922f91321cd264b853c4cfb48aa43e6c22b6423e5f6206599c47d91659aa60eb917213a569fc27666a8c9c59a5681c2d0220e7ba4f030f744af5220fb032f5622f440cd691206b111eb91262ce59dee9329d22ad54c94938bb15b27a4a6a4d44bcad524ce0625e5da4eb34d4b0aa32b40d0206b45d542b6a21c53ab390845c852b40d6319))))
(br 75
(k 6 9 0x3ec9092181c650d10f3e90f8ca021e454cb440a431913b90c3e1aaf13586a3259e1e292bd09f344bdb3c051993aec82a022a4a88b92a2a93b9515695168c3e1af7)
(br 93
(k 6 9 0x344484d1aac1c8395593bd42ab3583c64979332b6a8cee0e7bc344bd2789a323dcdf0525e12221a68ccccb2f4385688758ccc488fe2447f43cbc10f352a443c66661cc87979e60efb)
(k 7 12 0x414346268c8484ee9327e1a44c27c8f8187745c64243371674d91f334adee6f8283b94f0f7daa440883c35622e49109f86ac449eaa297213160e26a93c85ea15b59c86321733ba0e4cecea92b683a7c1de3238871a8a661a798782ce325698aa91362053eb90fa62ac60aaf))))
(br 123
(br 134
(br 135
(br 104
(k 5 7 0xa564883ad522a71522a54a8f03d902719d845c97515a8c92948bb0d5297)
(br 131
(k 6 10 0x1522daa94992e24497add3449987370d318e45aa69a06f5ca2ca9a8ccc162545032557d2ca8877ada633b)
(k 7 12 0x1528f058a0d5e2c51ea51865a95e54a5c102af7c8c529aa8916c72ec3c992af52825aa4af4b8b1192a91522c5227b049ca5522bd22f90e20e32f4889194aa21e454b256262a94489211c5522a2935ca5f0a770a92c45a8f29125a64cc4f601bd16499c49194d45f2156c70731bd4ed32a24193145b154a48494cc4548793bd452ead)))
(br 105
(k 7 12 0x912c66e9d9fc95a3c1f2b50de4bab441d766286f56a9522176a514ab508b5386d22d2ead6487312e4b26e5392e31d1e6154895a0e930932060e1c54a87116292aca97070ca5aa949ea709b11693839fd622941b66240a6c294da22e4248a5ca08b4cc5414da3d732f15a2a4b12b6622a4ad15b97a6e2a26e4da1c4da3d4aff)
(br 100
(br 87
(k 6 9 0x53441e660fd2a52f5b95d04a698a153414192eafcec2b4e22026d244ee4ad072b436883995227754852a2c8f2458b4b09122e2a40c8b5287129515958810a541a2d5a1169da947ea5cef43)
(k 7 9 0x1173fc41d2262cbc22d4e478d110e8b4b825da26f1a28f9a8a71f252a3c68a5dfa454feb508b9b94b117377f83e4ee913781a27561cbd2e20626ec3459844b9f2839dcfe4a42965373282a5cac3694ad11fa31522369dd1ea9))
(br 90
(k 7 13 0x1634d1ff514b47fd044aea215a7f15190a6c459418a8ea4cd2b4dea2714c840d1525cca22b435455a7f22a41d167117650ca0cbe2a4ba6d220874bcdd4b68da49da8613625e568f12e4ad0740abc9a93620c7154a0e7c8b1aa52f2fa08345f25292f2f2a2958974d94d545a28f9b92ca6aa24792e1a34d15e7fd469626e82b9)
(k 5 9 0xbb2b4244e2af26e0ea913f4e290aa4969512a66e20699a2ea931c26e6e899febe2574152d5eab)))))
(br 128
(k 7 14 0x62b1ca19fa4751526a81107224fe47af4929fad1938fd5c89aa8715204a191547c0c4be2ac70de454fe22444a6d1ebda0ad4a1a620b53887d23dfa9704ae8afd4d47ed354a15e6d27462a6aad8a8569c4fd4ba2e2e25c6f1154e92e7f14d3e84e95b4d0ad36c568662abe061fe478fe9d0de3f91e9768b242632b26317a789098f333f82d64e45656bd24f034792149c4dc5dfed3)
(br 146
(br 105
(k 7 12 0x31cbd18ea907f9ad525cc841bd5a21c21e5e6f1fcff358818f74d41cf93e837a6b0714ea5628a697a89112a53e51e9114e638c7878fe7f92f174ff18ea562ac45d8b12e516548b97c823d52529b45594a589f49a9fe52ab58f31)
(br 90
(k 6 9 0x8109b4798e21ca19fc53e164da3e06891fe26c819fe8621c81a6c81a951ed112240952206a4ac4fa1fc5e855d36068f448a714a8f68c9c53cffa195e40cf93451eb9)
(k 7 11 0x81b348192218b033faa44c552628fec7206638a9a78c7afcb423d2224498aa4ee20452ac414553311515a52214f559466335639074dc22cc7568ef439085494ac729c52a3da30f1364995206d7faa5a22a458952c700e6611dcda6f54b46624ac58c0c1b552d14484cb1caf0ab15a369be625354390aa5f305)))
(br 131
(k 7 12 0xc755845a44a9205675a9154846f16290cbda6ad192192af090cbd2ed33eae449c6f1273e9fd6a0bb3ecd5920bb25cfb3587b4431d5625aa91561dd53358789098f2f0a963c3da64ad351a6f90fed112e9392d24287d34eea964cc42a4a0abc9a873a0b1d564552d2571d26214f3721d2335699034b498cd592c5)
(k 7 9 0x6f98aa447952c91f253cde7f896a9481be51eb51275aa5e970ad15257ae4c515263cc55648454c54f915e282f947ae422e9a7ca1e3fb456a534f91f2b92568a9f2c50ad8789d2a51f310bb2630f53b459313)))))
(br 99
(br 88
(br 105
(br 82
(k 6 9 0x448fa4361e7fa4c498489ac93a328b1f88b23286a627387a9c3163286849cedfe871194350eaf0c20f27d939310ad36b1632263192b61a08e29ccdf69f)
(k 7 11 0x80a048ca4c2454e4053e53c4661e939b5262335b24f017fcc41fca722c93a7cfa29c7f1dd221f495101435227757c8c0fa9f93917a790d9795b08b56ced4f7fc54439fe3fcee43cff18a535153ea7e4e49cff7da2422c735387d13d260e70d8791540c733f8937f849e028698a9126694a555f07))
(br 125
(k 7 11 0x12548c688fe52ca42927f91a53630963f93ea78a543ccca7abe4cd1522b3b4fc1c4084e923019192324659a0e8ad66920a568a02650890cb152ceb233447632b552d251e24499a0281079ae879a494948c8c998f2a54fc9c16aa73d8195523ca3d6641cba4741ee175d4088f0ca318b69f52c3c505435264e1fc8322c3f8b5539ec6294a48a7e460e645c5676ff)
(br 85
(k 7 10 0x44caea1a89c8c5066640e6e334a7c0e470712244955ac91518a3ec1c1f69eb3499491133112266c06472724e0fa611223ec9e469f10d3160e2028cc9d0791abc448b3436b2345254c4c50ef0d9192529f313d5212324dd6683c35270f)
(br 90
(k 7 10 0x244af83a048abfc4790d8788f8ca9450cff286af22a2054a8f8c848e5e7fd0c91a5e8f809a36909190d46454b454a8f9b8b9c3423d4ad1038a951f199787ea32a8c361e4b14952a2a8393743d121167122499d546b22a8f8c94155483d7c3f87f3e94947c8e020fa52a2c9b9129308b52912a712d0d71d52a3da327)
(k 7 11 0x49c21e6e97925465feb30af4c8c54592f232689ed1e4fc8c42cad31489928a50c55289359d75217a89f23da2294838ad52967218c87b2449f22c3e8e29309359a468f08fad929315267786c3c9187aaa491b165e7f843666a93f42b61a7ab161e1164ed26ff11e7322e4e51597915315fe8720a4083daa481ad88199abe3283)))))
(br 104
(br 133
(k 6 9 0x4151355967371377d854cde0a8f15221c9ba4c11e43c669a24c35a3e5aa55acbc538953d895559212554b0f)
(k 7 10 0xad20aab24282ad441d0f0873cc9eb225ca949c7f9089724e92ad452c665e9d0ab528ab2aa82a5d5a24e44cfeab4e90f2552d12705548910e235a94414e649d4aa70a99b8a997a4e930fe93a1d6b2913e2b4a982844d229f21df621e9d25a56a4497a1d2e4951941482d447fa0a7b0979789793a4c4bd2e875aaec2e8ad3c82cd0ead12f25e874ba963214b277d90749cff0a58ccbd6b01))
(br 72
(br 137
(k 5 7 0x176c507f27e4e87becab0ad8692f15b278aa164552722a1fe4f233ee02b5)
(br 144
(k 6 9 0x34c24a98c9d569d12d34dea1530f10f69a9e1b291a687c2c8692f41e5a2869dbd50d879254356abb26aa18a19fca1aecf245cff29298c9da701)
(k 7 10 0x56bec8695a62cdc48ca562a161f669c964e2250d8784352e7daec69b160e2949d4a487aec2ecf2177417d95d2f49ba0f0d69b144c61f0bb3a5412d761770d9687a8bb86a5c7aa1a20f51629e61e0935494a56ca45494a5687925aa57ac2c91854946621e60e21c5390e3d51e6b52b15a615a93c94296520fe878ac34838bd8a897868a50e2bb23c9aa1a7991c056b2f)))
(br 84
(br 102
(k 6 10 0x131105308f255c94988c2f53ec43c92a6323418f54b8f55590f20af522527292a24c65a0e30da0a0a0ff2753cff7dc5412ef54966e4155e26305978f50f55581c4eaf52aa894bcc61f0b)
(br 87
(k 5 7 0x42c69a9c5990b4ce1e20b334189555a745584fc1506479072952ac5)
(br 82
(k 6 9 0x8f2245a81858a8f699ac7aa4a8698a274c5a89e447a6240c4c9d887c2cc52ee629521e3d6523d4ab1ea974e8f52a30d2d57721)
(k 7 12 0x8f2430f4bc9889d90cd44792a6f05ea3e1620a974ea044bda68c84ba760a545314861e9322a2332f2630562bfcb3887d9d4d18a94c1e822830f988435f283a630f102b521a62a622054e1853147b4c4b5ea45438a4e1a23c47c2d158ca5e5e29c4a60e951f24cc87ca60e9321621f0d94a5e4223c8ca5cf92331525e15aa72ed0249d0f498c57fcc60a73))))
(br 76
(br 102
(k 6 10 0x38ab45692615d4d557313fca43e91249c7f568b54c444e8249e5a828ff7dab4e3150fa4a837bed121bc9712e545f67f568971155461ab524e43cff53d079abece2bb1f616b2f1130f92856c3e630b)
(br 67
(k 6 10 0xd304ba4e2a80a1620a7962acc25f194b89d3fdf6bb09d8c9253ed123ee024061ab5097c652e204ff0979bd76b31770d5a84ba74bb3160a24f4f3fdf6ad)
(br 74
(k 5 7 0xd352984294f2bb15e15a79388ad69ca42acd3b0a421566d98c2c3c8b382a62c5)
(k 7 12 0xe256ad46992e5d8714eccc8cc2c25f4386ca45588f1fd6a2745aabc831317a5d93a0df0b2ec55a764a263274cc3e652a72631524ebb0df0b5685697a36a9c39aec57a76324c489a624e9f48ca567ca627362c14388ad9485e93b1915e3e4fead8587121a7d1164b8fead5d8ab0737cab41f6713eacca562891d7490a5e4be4a20f1934c93c8cfb9aab497c360279))))
(k 6 9 0xb51515da16ad14a66a2644d2f1ea8999b0f3b88999b3129455b14c244c5694acd7d8ad043a5e3214a6b24e8ca1d6b2f03fc8e4e559f7130a4a954108f1fd2f275a8a57db360289))))))
(br 87
(br 131
(br 98
(k 5 8 0x3e50d1524a962ab08748856e3a969c45890d48a1d2ad31362a53a162a9282a5c3522c9)
(br 128
(k 6 8 0xcd081b253a669641fc9f55858a2c815a8998ff036492b52c66a05a67d0ad276325a89ad2d4d2b592b3)
(br 93
(k 6 10 0x40a7ca5ab7213e49aa32a8c342747d436e6274929f44dc3502c907b568ad26695aa8813e848d2c3dcce1ad325e1f50d9982545d4f9f2869c61e56c6693b4b0c93ea1b339082047769c352297)
(k 7 10 0x2448696669992ad0ab548953e9664662a26d1909555906a912e48902649f6669d0ad435199090d123294a96a1f440c35a62b47c9f4b31229094b34d0f0d64a9c9983892b339085c9035124aaaa932734cfa1a664ccc2a477ad8ff731365495109630d563221c7b69a061ab1))))
(br 147
(br 128
(k 6 10 0x815894eb53242b59234d3f1514e2b5920ae5899a8b8b93e2b48eac4cd81c8c4e9fa1fa712b47d4399a9709d2b63213a995a84bbf44bab592b3)
(k 7 12 0x5d98a56c8ca50b53255ab31670b4549994f8582b5a73312a54c2c34d2258b154a31487c2d664ae2b250ad3684ec857629c9d1215393a6291d3f562a504ec0d1e62c8e6627658cae2b19166242a525c64acd7626a81a4240cf7230a940d9269a94b317697948a48b1a7c8c4e8c95690290962a50a94ea5e66162a52569712e64ace16f5))
(br 139
(br 128
(k 6 11 0x8164c8c5748191862c0d153688b52847b25661fa69d9c24576774b9e43f56a8c9352665a8da713f45294b59b159269a1c1728b0d340eba772064622d4ab11565a89b25da6cd)
(br 140
(k 6 9 0x954852e0de8152a9c5292e1e52f16721a8aec479512429d5292159c2c324a548cc2c5023d0da8a054ab1)
(k 7 12 0x3150b12a10e915a913071a5a1d922546492287698772ce43e867e93697133b0936c9129a589799b4d76544a0aa2544ee711562ccf2b9296a0b248a87752a458a2e65cc544ada64a4c93ba95630d1529994e1c4fd5da162469d172c52c5562c55109729c9d38952629633325f0b8792f1298994b43e5ea71513895289aec06fa0be4a597a262950e29522c515d52ac592f5)))
(k 7 12 0x4942ce164bd1362bd45398b190b32862ce5e56a9e4a50dea2cc972ec59a9e332118a7abe4295761e4952c58a129546ce714652e1529726694b24951ea8cac54f0d25e8ca1a256b125e2a6a240d63190791669521e82488775881de46b1a8c358a26a81c64a096248a7652d4f0d8a8b1166b50abcbe1a4bc869673b90b2486a4291b4e02ff))))
(br 127
(br 93
(k 7 11 0x112195672546415d66d1233151a301115a595b8c8cd80c5c8c94f6991923233602d32c6a5a6a2cd0168bee4e24e7983a7c2970d5a90d485924850d6990d3250511586b4cfb1a707978d32022263283d2e2e34d7346459bec90a6a68c1c4f8fb59c544593e3ed6626b0768c064e870449672f097c3522657d92120ed141440a1a49da2875a827603211074eb445365e9d8c5a5c3592a7)
(k 7 10 0x4653120b034545247f7da02cd086a32878189323c5890e52ce6a70b3909fe02b517240c45c35622a51e2b4989f686ac53e10d45443cef5b54a3c5492249d03464fb10e48c35629f62886a2eb123c6697a435210ef2324698c5d2758a7e02d3))
(br 135
(br 83
(k 7 11 0x98a0a6f162c920a9712a8987c9a30544cde3d50d464205a3274b8912741f50d908a51f6264f18a7a8918689168974869213453a9564aec4864a45c59c848bac63215b292c61a1630d20e25d4a435224b20f2768ad48b9f21234186a0a0e7410ad4c8935487310d629b593311f28b8ad86a452a4ec296330b083a461b29909194c5170774894a15a3bcc4a59d93b39c3562d3)
(k 7 11 0x5890d699172c59a10a449624c4b1488b152b4d8a45c29f354644e8fa86d44f3070f59a8796884894ad32322cca592935295ea79a8c9d769f1ea8c854552f58b9a2173074c4d10a966c3652262cd4641662257b3166bd6161a3311fb0d095335319a85cc36333b107aa890d4466a4268d55ea13e5e974cd2529534662255218cc9d7697))
(br 131
(br 79
(k 6 8 0x58ccd1520213349e46b13f927455014bb344890e244d19392721e6610f331228a8bd99c9cf225a9121c439fc5c8a543c643fa4225ad148c9d2ebb)
(br 75
(k 7 11 0x5697b212d4cd19a5d866c9d66819fc17a59c047dccd9a4650d13aa50d643b448c88cd061b15054a4d728692768ca45c949938d652d67015a821a90a4d525cca41b572548b94c57b15699191f286a4243b4c43a6c26d1613622ce30d0e2b343838a4486a6cee3f087599fd772f)
(k 7 10 0x3ec459fc3ed1626a8b344b33fc9c22ca91fc9197890c8c21df72f5a8489dc52e1afb14b869fd92bb06d2452a908c9252afac4f9484fe474186425896a7d12a459313ed52ad25622ca91b4918b9f2c5081255921cc9b548319fc6f4888b2665a93c319167f58c365ed3)))
(k 7 11 0x972f4b88ca2c9708b25e0229aa58ca3e4eb509b8c84a4ded125f0125f0d10e52c656a22643a3c97a661231321e966f64aec4aa424754d22a0de9b1628799c365ed30b11631981901669150897ec052e3f499a03270a543c657615152ac42c54ac51335d98a295630d2424384dc8d6248c8966c05a69f))))))))
(br 103
(br 125
(br 99
(br 122
(k 6 9 0x1664dd4e09f9ce4a9156c1468848a9cad4184eb4566345771308156b344dd3f8592d4a5fa4a58a1764bd1e32b1)
(br 94
(k 6 9 0x2266ec3183050fa27698a8e8916f9da671939ac4418f25d95220d2218751204a8a460a12e39c644dd474bb4d62ad12227c4888339a2d62c5)
(br 150
(k 7 11 0x9920a4388966aa421ccd44a0423d52294a944ac43351244d521fca91530526a54c4c2661623d52cd40905177134893f21b191374bb4d62ad0a527c41a2d62c51526289a9f8a99b8831133787862ab4a982879204268fd419cc45a95624fc599070f2ee26d1)
(k 7 14 0x29421ceaa914ac51621e4cd528c32943ca1c4791a23512cd54acc245524de261cca9119a3a6e9758a9c34d522ce260ca2d9a6a925c9f9fc6998ac1465620b6a926a85aa2ad668246528aa32ad11959c4c0e645c640e35945912d386886c656642c4194ed3041a5ca786c655a11d48a9cae87986a2d8a1cca52a443e327ea5da2b111d56b34d33b))))
(br 105
(br 94
(k 6 8 0x105489054f8549dc9f58b1440922204913ca0a25d62ad12b4dd0749822d9b3719b074d91946c229eb2b3fc4ad9a4756337122225514094758cbd2eb9)
(k 7 10 0x7acbc438f52465f35048b150e24d2d97840ae59a163254649dab4476929d88741d3796b145390e21c8ecbd0533526b995aa42d4c55488790ab91365253b53b065e2b421d264bd2eb96693318b2f13756cb40e677569364b895a045a94a8b1128521e7753ced630d02768786ad4c153887a76a96292f335050b54ee5e4ad2f8291b4550f66a4c12e8d97a0a66bd572f9))
(br 93
(br 104
(k 7 10 0x136a28a4c4d233f2270f1294b67e43d6799889cb48cd265e8726652e1e41491d45359f880af4bb89bb3d265e9716646c3990f0f3b8e23d57221c7a89b5e9de2621c3f57289a6c43a5a22c7721dfaa912eb1a4d1c4d51d4b6961528cccd6221c712e421cc34f91d54d265f07)
(br 89
(k 6 9 0x10f09abd61e25a995267e26486cb41c5015a931544b132d265e8715258843d0f0d136f92091325a7aa1d32065589fc43ad693470cd2c68e4d6964352d2f43f9515ad265f07)
(k 7 13 0xe22c64b330b1459f2495135ed1c58923388b192a273f04950248a1e7e868917c84c5294cce24951348be5ea081404b19fa1e0792368e85c4d01489dc3cc1c4fe02975eab44d91626df221d5210ea920f0d20ef912e2a50e0ca3c91b2f83d252627c94be5eab9)))
(br 102
(k 7 10 0x1515251625d7b3313626c931dcfe4b8398fe817c843a4c9754ab419c43c3d524d843aa43d66646c9fbd50e2f60e9b4589b3e47c8fd43c29ccd5293256f529298898bf56212ba3ccc40a6248dfa36cfd36bd4bae4085439b5721fcfd588b53f55251cb53f42a68e678d82253a54cc43fac61eb3)
(br 96
(k 7 11 0x35a3552931ea9f09f3e50635a0a971520fe45cdd074fb1418a8c8d6a5236a9498294fe45cdc87c1d3e46c8c96a54c152ed120a58a362669f975052c5162e51b0a92f6cf33414292bd99ac52e9b0b53f57a3d4f907ed252f0d17a7cc145252b5e8a488ca5deb0d119a4af516b19990d3e43e65e3f52e0fd4ba6c5aac5174925e257193f52e3f5191fa32a6d16bd8d82aab145c361ea7)
(br 90
(k 7 11 0x25c235f2436023f49f20a974090d3f49154a4c2465a1fc9710e21c6b48aa526ad058c351622cf9404525630d4290f08799a3749404549f22a4fda4a45264044654939ac57aa710a21c8290528e87a8c6d0f4087910a8780acc23c834297a0fe33c3c87a1d6610f3326f1b49841a664b61e126ac893a3ccd0f8ca1c968fda4899a57478cc1425a99a1f1910f4fce6fd41ac52ed1)
(k 6 10 0x4643998658c345263621e1eb3099a369fa2c53c3d2629c9793182a5d7ab914948962c518643cee4cc3bc3d0e4b4c32e52ed1)))))))
(br 104
(br 90
(br 89
(k 7 12 0x26e9326e53c1427c93202338932360f4b3ca0a17a9f18e938985ecdc67519f44788b538fd26e41ca7a5a2c44e4e83aed2622c8f81ae49d8aa0ca34a2e8e126c7898459134991396b1c41e9652e3a96c9cd64dc53e4a8092d9ba272751a9451952152c70fe3f51727056a8f1337832c4d07a5aed261bc89a0f4b10b5192745cdc4ee264ee0f0f428a928c4950193a1615238a2e566f232832168cd2e0687)
(br 83
(br 94
(k 3 4 0x809678c91943e1a73)
(k 7 12 0x4744b8e6519192471d3f5176708b8e9fa439475523218e459fab128d2e26e91a1e8b54c342566b14645db41ae4251d551a22d137e91b1170f28c3d8b121d16359475786a1492a5689a6e256ad26e95c764e12e6b15a478c88ca6e89d9c398eaad23283a561a66f1d5481a6435508da4f1941c31e36a5c4e9a24eb924469909ad1a4dcada6f1944dfa2424394719146438879bd5e1a93))
(br 71
(k 7 9 0xf6a92949124e7f8f631e769313b2da1645a144f9275192e48af4a59ee4283eaed7a25f2520c5dc8d1923a8cd2e070712e7ba4e22d0a25d7a2a442a4e4dd52f7498939ee5b0a9499272db1c93a5e072b)
(br 65
(k 7 10 0x10b41c21d2f2b0a54987ba94734f913519644e58e25e064b5ee11a7e93e42bde2640e0e6b23a28cc7276978c8c740c41434a1e329795893215038390f31c5e9274b0f751a16267d103498c721c851cd3e13b42cdd4621c8b25a3f6ae484f7a8cec7b92121c4394ab18ccad2f0d)
(k 6 11 0x4faec2f64e7ba8c135b3d2dee63a4c458b91f5262e47d5d852d2354aec93a7c9395240c8e113495ee818e68d112a9a5a4cd707)))))
(br 130
(br 137
(k 6 8 0x2927543c87a8c27e8351b044f8a346862a8d220aea9d22c54983bcb4314de1750e21c693aa4d52c7246938b3cbe8a1dc59c9e969f89b2cc59af4f5a38c71dc6396542cef3f2627ed1e92bb)
(k 7 10 0xa908daa5262a4c107349b1e3211ac77aa9c10f255493f51d2725e93c6446c957621c792c481ab4439264688792aa58eb309b54848b158e22ca31365eb04a4b1e32234b118a3154e4db05eb3712625d3610eb38187b92e9b0bd4ba9d820f548a9c4bac4292418b68f25e06ad08749aa58f2b))
(br 135
(br 89
(k 6 8 0x21c3d50ea32b6294469a4879d90b2735b0a546cedeac715b898b9838ad9e4a30ef1321c9da2643c1d1abb)
(k 7 10 0x27cc321d4ac12764ed62c710b3d50e2f4295825ea7cc79da8c27c911674f8874ea357630c3dd3ec131c7a8c79d97aa341c4c31ca93d830d8263a0d160bd4f93a549dc4bd3b4f94b4ecad276a92262ca74ee8d5dc1c86a2618af510646af54644ca322c2f546976087321a31506469a49d92e46bd58ea7))
(br 140
(br 75
(k 6 8 0x12f2367706b9db1c17b672370d588a36091b14f3b63cdc4348693a4da1c81a5a5e9ad8208741ab41a4d6a708334ac58f2b)
(k 7 12 0x2cc4848759c0c1dd261dd3e26e8b4db049391e0b3cdd7b394d94e59a06a314621c21e4251d1cb3c9d661213f49d3bd1c59d67278994b4cc4b69691c860ebb0ee2565dcbd1e30c871375493b2124a9ba8d6624cc308b28e766953856d272514f3b89b1c5897a0735ea8c51c0d820ad34cec2c6767308730d3a58ce42b49d5989d95c0d8e83))
(k 7 13 0x1370d13641cac2c4a38683ddfa830f21530d1fa8f58a2c28d829b9b8f72a44b5ee9b958358294b935c0d66a906b4f92144c5e834cc47d31676f74db04568a745852c851359b1c1a54e14e7baf4c14d93b49c9b5986b26c7b98e35cee26a316724e63d256603b2e5524e98e8f242b3073ad96635a7e0e1273dcd69f0de3bacc1ddee9b89aed1b23)))))
(br 98
(br 105
(br 131
(k 6 9 0x79244af2a4b111e296a94994e6b0d63d54e15279498792c55e3e4a943cac5c8869c41ae5a91548f521a87539628b25a1632d95848bdcb15e845aa2b1869f29b)
(br 149
(k 6 12 0xaf28e1f52d1530daca1c3d6a210d53a14a931e6248843a6c2161a435eaa760cbc4c52260c14528a54f85c8852457b014dbdc14a834f82950f0d5383cc34bd10e55e6e7baa536b1)
(k 7 11 0xbd0f75ec044bd0e7bc345491b08f85c6448bd58e7c810e45a9485609622a44390ac110e42ac6b72f86a9c10e614c92220c9b6092d54848bd458c0448a03355e852b04b117b0112f48982f5639f2116b925e7b838d64f7a8aa42154e4d89b519eec113e528855384f116a94dac61b37)))
(br 130
(k 6 8 0xa915226d2b578818f28363ac457a06c10b19588329c48ac58e0c741cb4418f953a7582f51f243cbd21e93549494fd472c55e11af960846b0451d06b115a7a92624cd65ec6b41a458f13)
(br 135
(k 6 8 0x5345c1c2458ea718e21a713c843916c758acc31e1a262a318eb15988c9eaa3276c70f54350ec19b8b33e4bd13e598912b6aeaaa6163cee2683)
(k 7 10 0xa30f71e60220e8b1135ea6d22af0d239922c710744d3e44d5e2bd1326aa4bdd3644d46c10f2638899374915e51a0663cd445936579470d6084345ed1d62af058abca386a06c1043a066110f014c881a8caf6086b4dc9bc8c96a1a9592b81d1c0e69929e76ff58b1d0719))))
(br 89
(br 90
(br 128
(k 7 9 0x1272ecbd0fd4354a851494354a5e926cd14a5199a43c0c4394e14b83a2cbb49a0610e3cc648e92b41d1a66d2d5eb910e164939c55e2bd7a51e061aca5116af9187ea5e8715a5ed1c5e8ad466ce95c9c2f5768195f07a58bd2166e99)
(k 7 11 0x12711949c849391990abc4294b296b957866c8ca39534b8193546446497d869715135a49351e55e4ecaf9792566d4502464a8852cf6af2ed3224d52ad091a2c4595f4b2ee9a8e99ab990c1c97a46336a24648990e5199a892331526e8790f10b3751883c8d9b514087e95b8c9d4137459c5532912b838abaa53b9bd46430d))
(br 130
(k 5 8 0x21ecd12f51e92bb0a396d02af1275d885a4ecd14e41a7502102af3357228e6698f4920d62f5)
(br 135
(k 7 13 0xeecd2ec8cabc26b514848c97279a598e4c43fcd498ced9a0f66690f31545212268c972795dc1c4de361190618cd453246562c71facd1519b91346aa67631c234ef4741d76232af08c9853258b1ca389963aec44b34126af63889439192c49dd44ee0af56c851aa9adc34988ada16cd40852d5b90abc43aed3221c24c8da89e4bb242cd5c8b944c66a0d62f5)
(br 140
(k 7 12 0x1271133886f28f2352e42297353fc1868e6f1353c947238081bc4f8990e6d22a808ea795cabc93a0e14991c9c1bd0f471019aa43074c82da42795caec869371bc22d5f2390b1c2ecc728e6218e57cbc57c4ca3408bb52c45c8cb912383ab69bc3642a911328e40a1c79578458614567681a644ecd27a93b81ac58e83)
(k 6 11 0x2bc5798e0d71348576176b966c1c898b915ec720ebb15e41d7256aa6422248190434aa5470d0af908af2ed72f509b0b645a64f22422c34b5554989c9c90c1d7614e378af2ba654613e57ae59b01)))))
(br 92
(br 131
(br 105
(k 7 10 0x51d2924a8ad242429b6689326d7b3514e3355e0f6af5e843cac83819f45499a4285364295aa446be5261524288566a6d7b311ee6688729af7335f21e4f73357a040d2e6a20692b525f4581a3c3066a55e6225e99c84b1a68adcbc13d3618d7645cce92117370792a4854d8635d9173313657caea30d)
(k 7 9 0x10d57a6c7b89b66a2c66a068687790aec40d821068b25e2a33390c355e4cd03435215dc643d91627d764c6421ea2ee628d7c85799a8319a7b08d60829d45528b090d349dd451abb86c3c0a786a3486aa51643443d769f21a8b21aa94983da7c9a8fa8b090a2e330d5785d8e72352c9a9218ca0e06b5))
(br 137
(k 7 10 0xcd06b49ad427d062d4c12a5270f07e95293878909495364e7e86b54a4d6af720a879052d44351b0f539052d50f498f727f0543c53af44d50e7ba7c2361f0d41955434f7465054dabc26d2657847a4caf548f72bcf54f890bdd191222627ed1df3050a93c8aaabcf50f70d46c3ceebb)
(br 134
(br 155
(k 7 12 0xf7121459eec133440521335161fa54a4deeb5026eae7ea1ec12d65e2529b1fa8cb04418d6b590899a3c458773d5fa8317a9b669ee971214cd3625c8f29cc65a55d1ef5112e20cb110a871ad4e4dd5e5614a9723c7a8b19da9c7ca6d162a4a8a529706d3f5214bac443d523fd2e46d36cd126484fd4dbdceed3)
(k 7 11 0x1191eed309b1acb14b8b15784bd5b41abc978d658a5e324856a12f2121cb18781746b609622bc63adcbda6a715e40c304cd4dd5d2e116c12d43b9361e506af12108390c0c2ca8390cce8e5952faba5e320b2a1d364a53953d5ca7bdda72b))
(k 7 10 0x26ca58d3ae8b534e3a66cac5d92b4b8bb26e3dd2795ad5260fb2b57a7c26d9a08b4d91f3715e2bc97418cd3dd363dd1f2b69af49a91e236468c8873dc516ce7719a7ba3da70314e4d8d326e8315e51d5769890b4e6e9b2c87ea5c24690a5e6ecd2ec3e54e2f4f99b890a34ad334bd95b4cd6093cce0acd0f99b84baf4cd95b4d1ef5))))
(br 86
(br 131
(k 7 11 0x18e6682c676c78ca0c21e7b26d5e1ee7b63890d2c808bd40d2290c8c43a26a8a430f5da346388127c438e64886b90aa52657835906a5c54a5a4424cea9489141c8452d1e52cd70181ad4498f73351e11ebd40c4beb6c7358a716a930cd47b0c0c679334ee41abe56091406068f0919083596291919dd7625a7716248af44352b4644ce1a71a88cd98922544398f2752ab2990aa536d3)
(br 128
(k 7 10 0x18f374ac2c57a9b1ee5183bc4d768d12b10395a0d8f1909f31c48a5caf097a5a3e06b519a7b8c75381e59a77186669369f0b14b94648af45e90b7ab1e6e16b4a5226b0ee4f98e791361ac9b4bac44793e4bb344b9291e506478bd4dbde56d3)
(k 7 10 0x9913689a444dd062c60a1632b4bb3411a2c61e7789aec8789bc2c89c3d022270f2165d929544d7054890f0719591953a5c09d9d92b4bd65478ca0d62c70f26693714e3b92e1acf32b4a64212725e561e66ebd035c866e4152124e6b95b1d22d3)))
(br 83
(br 122
(k 7 13 0x9786ac458af45e88ca1e990978cac61aaf11626e8b868f91170d87843e624e912bd3e60a21e318fd9baf4f90519121dd629b22e460c75b87c34868bda5a6693cad2ec108b4ec204a59d8a595a5d822569d94a975889d2449d8ada8d214bb0417b314352eb1878859224eb04b182b1c4c890a561aeaa6d232519f27d035cde42fd0ca8ca42428a344c3582d3)
(k 7 9 0x484fd458633f57ac1256c715e1123eaf5822569763c6446d3e46e1a1648da7c8dc349b89190a26c749858b1d0d578898c67d12742cfab1162895ead4484895a895cd4c7434264ee49c85820da3e92b57b1c46d2b42c3562d3))
(k 7 9 0x19aaf12183aec6095e5dc640fb135797643851ac451b066f0526622d336085e9f46087158c355e091af422e470d66ac448e7e1235361ab199b066e970abb357a1168094ac108966946bd9b890aec66af60ed3))))))))
(br 99
(br 104
(br 122
(br 125
(k 7 9 0x1290b3a7c4c2cc8f93851aa4a4a26b39f82266ea325a9587c2c2349d55859a1d5210e35c4d4a43c9c8e61bd533f06f52c9d46c513f49d468284b61e8941d2a0a34693ab327e2a49da3a2626bb0a69fb279893326e21e7e5661f0b21f479681c59241a3c3dcfe52b1)
(br 135
(k 7 10 0x20c8f12f4151a28e1aa70f64194e16727156434f6a914efda3ac41c4954794e41caca7692acc4e89dc850546a9ea223c4a93a44d1aa711321d1ab3a3aec2ed1e21d66117478989122c89aad0620c3692252a354ec51521ed622a4b19b83791ec30e75b5388729ca1c95670b)
(br 130
(k 6 9 0x6d59aa45364e548348b3a3aa51aa724ebb1273591e598fab107d8993747837cbd4e0de8d59c2c1b51a4dd1315246ace5ac5)
(k 7 12 0x2750142c86a9cc50a720d629090d316267f14e9f083aa4b39497622ca19fa93ced6242c45b1441cb3589274dd4f899fc9f55cb42272d08f36a1b37548ab12b4dd528f226b385a0241c46acd135d94f29f274dc46d1749ebe9544c42c85cc50d9bcbd4e03ba4c8722d4a5990d4bcbc4354e1f50d8387d599fc3e90b3c92b7e8a554a3d62c9))))
(br 129
(k 7 11 0x7f9d8f712f2f246ff95a0c358979ad2e07d4346b97a5d76404c524e589fd5707058a0b0b9b821cdebb20ac5a79432575131492c2c85cb412e565dc8c26f0b4389395c165e2ec2360ac57facc4ad625d8f74ac46aee46404c542c59a0ebb20e28f3b4bac63221737256859772f137a6a461ec9383ac43da16294f941e5a91bdd6a494628b385cdc3de4659cae0a8f)
(br 73
(br 130
(k 6 10 0x2b6730e71908d21c7d97a4e92acc599221528f16ab343cdc4795229c98aa4da2a4629521be4ea76087fa9d2e25ca949d672b0a9988a9598a96285dcc4c5488f92ccfb13)
(br 140
(k 7 11 0x95c9c1aca72ce4e83d3c85885aa6764ec52cae4e2ed3b83a3c12ebb838e623b2752a7c2ee0e4b8b5608b1598c1106325525aacc4056697438549a4a6a1a3693a42d52c9166478fab511d4354e9752cbc1f4875989d166b5808836289da0c4590d9da5d62ff)
(br 100
(k 6 10 0x8f14aa72cc59a573f24293a770711b49d1337883252b343a5e24e8f2172f9dcdc53a4a8da4e24eb1959273dc90a4abb83d7c4cc8f9b92942d6612758a3e564bd293de0e2ec98a1a6d0d6a52ce272d)
(k 7 9 0xdf2721a8725313059c9eb29090b51e274916621d1e21ed2253213dd1346837a9c3790eb305b58a3e4eb506b8988d2a5064dcf90bb979ef254786b21d6627f2b27f130df075592b09da4f2f94c1d2f2d))))
(br 150
(br 59
(k 7 11 0xa53ec49d1687c4c9387b43d522cd370a959c3c9f9193f4a987bee8eb11661630f7d887bec5890f4ac1d1394aec20e7dac483aace649d2f1662ecdf0f438ab21efb52b142cd134de5e2ccab1f29d8c58293b89bee7e2cc226b22553f58bee1f0b15a4e4735893b43d5244c2751a64c1d76f7)
(br 52
(k 7 10 0xfb116b323c8984a947277da2456952f70f71529583825c894ac3df641c892ce26bb0d6419662a483885cfdf67b0e64b8f754cad1e23d1612e54a0cb30fb2ec39c2cca2a4f68f87ac455847c9d4a1fc4191a8f9d8ad116b1106a30a937acc1cd06ab16647a961ec5)
(k 6 9 0x23d370e652c3c61a863166e4fc21cff3718a5d9630f7d92f43e27290a597843cfc5190f0f7d87b2c44e98a58a1c2c4f6a547c2c30c7341862976871cd1ef7)))
(br 157
(br 52
(br 83
(k 6 10 0x3250516246851d2eb18ca0a4ad1949d928f20a528971064b64cbc7b92b2430d6487b8288b0d658a5e32ff0a328b218c88d20c8b898479224692c46883a62b13992e8b061589ee519ee1b0f)
(k 7 12 0x10f4dcf654a3c4fdf687acc226a356848d1e8354bdc3ed4626e1ed068f568a32956621c8f10e8354b14324a545887bec83518790c254a0c464f62a656c947897a95330fb4655a1fe478fe8316a714de1a21e8323dfb474bac44b8f6598712328799295838b524626bb))
(k 7 11 0x459464bab445946b112e89acc41d2a89aec5484ba9d02193073ec97589cc828bb408bb10d87a9d1a1ec86a2643431a760ebb64a445898a29c979f687c2cc521ef74687d90d8cac52e0b397a9c878fe12e5e3ec8b1527ba3ac50b26e83a26f764a9442cf72a48f9b93756c8597662c647b977138787fac4c542df687))
(k 7 10 0x3fc050b11a558ab0f783a268d5dc8c2952e53825e5ead2a5763fd6249c8f4bcff62c6498821d532f4fd669b885aa4bb89c149b8b19392714a58c041fe4ec50b1254a92464ebba7844cfeb13144154d8da4e2a49191aec7e94d93c2e7e2c5fefb))))))
(br 98
(br 125
(br 122
(k 6 9 0x28d130a310638a1ea2a9051e266f9fa0e21ea3a531352a445588b5289d2460a4fd3714a37ccd2751b0441d3fac891a389da8f2d4a54ab1)
(br 94
(k 6 10 0x37a64791cc2c24a951829cd324498427c32cfc9fbfd4701089878611b4919cd3e20dfeb103593a6f45836bfc4dd5a48cee6f5183da5489107379ad3e91)
(k 7 10 0x49c474fd938ff4f24a93893a8c87ac96282cfc28e4e2cca327eada1d52ff0b3828a4a4b3f588a52c61e182a315d86ac493c15fe2c5130a92b60a8995d5250d589fc22a913054658a0aff34cec0ee87549134141dd0ea938856a8c3fd467748845a951315654c141fe774884abfce61ac7752a8d820c12ce1f470913f93f2308b3f95b4fa943f9464f93f4550e2a51541bfd632d)))
(br 105
(br 131
(k 6 9 0x59e8aa8a4c53a2c29c47aa6b66b1264b439a4d524ad4e1c556504ab57a543d94e45852d3c7355bdc24ebd45839cad261569524d5eb1)
(k 7 11 0x15b0f7548fe21d3f3b03da455a5295b0c33b2b652c64858c2f554a3c55952578a91625488760a7caf41891122ad2bc48a944388cd462a919051272f3de6221d270d72f25af752aa51f2b11a0e6992c6320df4f43cee24eb12a45487d58c54f911958a941f632c149891236ada1624e56b157886a9424df2a91221166b52b05eaa7))
(br 85
(br 137
(k 6 11 0xa51a42c4c1a785069e44acd079f841ce258d961e931274544f98562bd20221ea95892d49c9f135a3c3d82f5091a2ab111946b0506af)
(k 7 10 0x828c1295ef4f10f3f12a24695588f760abc2f53e21e7e4149fac47ba0ac1579052c45e9ea3e4c1819f43b90f4990f7aa1e6e83060d3d3f43a0a127499fc435267ac3d62b31821164aaf49324e39bd562a70e28081fe4e7d126819ea732bd622074f2067324696871a0abdef07))
(br 130
(k 7 11 0x17a8f20ca72cc59aa220e62a911e5986d4dc95a074711e4f95f23256ff41ac48189557b045496215258cad1e4188329cb1106a998853907317c82a506b15992d24453a748360bd4438a32ec59a1e62166af07120d2731548831eab30a949d668aa4c28d7a22d5f2358811e8b378af2f507151ea2bcf54194748c6f458a725683499b52215eb312d3492651d5e27d477aa0d8313)
(br 135
(k 7 10 0xbb4642c66ef50b1458f524577130912c51623c44d22935dc1c5d9fe1ea8721a93a088f22c7aa1c56e1a9358acc839662ccbb898bb20e89af4a710d1850eb34c8bb20e7aa9d220af4a8af21e26b360a347b8589ef4f258a92c49ab06324bdea14ec1244a38f5259845790e3d496a989848a3214e6989cec58af444d82af113489822bb4758bd51683)
(k 7 11 0x2ecc1166a30a72cd162cd772f08b206bb978a8aedef0715e989222cc9592b41d16af60c4c25e89aed1e538ff59844d5eb3608538875692f206ff59a645788728c4f9ff3b98843d449795f5b25e2bc4c9a4877fcecc2a925e21d3e0934a91b4757b042cc7aa066128e49a46a9478734f9475792b03c9a5673b7fac50719))))))
(br 89
(br 128
(k 7 11 0x11949cbb0993fd5a58a5ccd28244c7ea1ccd5a9133352b0b53ec1d92335410ee83b24256fd4384bc9cfb199781f52f197fa4c2ae0e42e6e19ab547812c6b85a4eb50abab61630c8795b265f0309c84eb044eac52f2f8c8a0c9c93a3c49e833f15a4a89749e332f64bd449c87206793356a0b69914a3f53225f0349d267921c56a8c23d5a1c49352b3592af)
(br 122
(br 133
(k 7 13 0x56c6096295112ab08125e5f1927e1bc9740897a7e475893f60c1411336c9d1e2340da95466ca56d139c9bc4c4c12c52a53a5e5e30c9512a899be7e4bc49881469bd5ec90812c51e26295524304b132c4e7efb14e928a33343789329c8936aa42548212a7529cdac99884ec949512aa710e66a250229c2be7e956086691c33a25630f)
(k 7 10 0x2928f0a78787dd251f2719223d060968f4b95623df620e1ea912e2272755833693277d9fc29430a35921bcfb43d523249724efb43d6253c93c142c64efb22e93a0ec919241d52495630fa8aec7d90d10e98bed055495b2ad0527e52bed6212acd19a5114a5695244ca72b682610a93a92a1fb0d3eac59329))
(br 134
(br 138
(k 7 11 0x8c9f6a932420657a35194c9233ed19548a92268d2b592611f62322b74164a1e5e09e57a6457b24a092f969f6a989852b2440ca795693a084b969f6a9669c41f451a24518adcb51935a365e25b2f1fc91abe26c12469699248d2d324fb3f92d14ac914a4b4fb669955214b2f3fe32b1)
(br 93
(k 6 9 0x10f32438cb42d52d9789783844d6c58d3e1e9314397c0c668c92c4a93b84cc3d2681d1c66a7e8790f49a0751)
(br 88
(k 7 11 0x791fb2d48c5586d29efd87a4ca512e818fe21e6d20ea5335524ac772947d7eb243090f25d03334ee25d038c832676611dd0313b3fdf7513f90f3ec3ec879f68c9852a232972acfb1270f36a1c0f70f649f6a52563ec1bb24ee21e930f64ac968f328fb44b355347)
(k 6 9 0x226668cd9faac22582b51823088d2a52a0779d90395cbd1338b24558fd0e244aa6b6234951c446a26770f035b265e87897304b50eec906164a96762555ea7))))
(br 125
(k 7 10 0x9faa50b28e19b4742e7e7fac45363212e7d49458ab6522330f8590b22a85cc438a2a8592742d62ad13a58c64d33b10528ccd0a9569fc3fd3f5192766a262a07f549133111281306162545192aa528e43d13a78a99fa1c44b357621e81149a39475490f4fe16cd15a1528f2ba7f32a94a792552492aa519a3bfd632d)
(k 6 11 0x9dbfe32970f258c8c9dc3c91b34254b12344b976c93e99a15ea9152b1162cd9283192d40caf38a64a911a4b96abb14a64ac55b29058c948999a58ab65a12657c4c81ac63315)))))
(br 86
(br 125
(br 122
(k 7 11 0xab93a44a912e504a337893be4a9828a92259b331270ae37c3d464c45464ef98292710d9ba4f6f94a9c544e22255244c558de8927e87a4e9729522bb1f241513048c4d1337478950c9308e248ca436913139f8324f9226a2a3233592aa64b361f0b04f1ed4187846ea2af95183c3446ea33f3f9292ba9fd1e4e5054743e3205d16c9d91cf70f4fe16b1)
(br 94
(k 6 10 0x911021cd154151354a9c54912488894150287c2c22552224c22250222522bb1225188989c0451e62506028c8aed1d3f43e163fc1ce827fa7da6b1)
(br 150
(k 7 11 0x9d1764eaa48999a8905b66a1644ccd4e8975d88a9fc9d2ed522168a94f4fd77130f94d57685b3512710f924a8982b8ff139f96e2a116238ef3f43c3a9128f85889262f95da0444e2a44d1228d3a5d8bb21f0b3ba447fa9e534aac9c1b6ab0b9f8918e34724a98c9ca3b4c47a7e0ba7712e23cf64396e1f0bae86916c294b63493351d9a714649da9e9bb4e1ab1)
(k 6 10 0xf69121ca70fe49c7f34d19a3ac4899314661f0b266518669c49146482a27318a87f26e4aa268f8587344d051614664e879fea35384567eaecc5192a24563243cff69c356269))))
(br 131
(br 93
(k 6 11 0x5e9517aa3c2a29d97aa723e461317ba273b2f4f587a3410280a3e06b525a91a32264910e28cac67629351404a705d3d92f25a3c5a9ae4e1195e9adfe970b13b8b13349fc4cfeab)
(br 85
(k 6 11 0x1fcd26b0bd90a9c1fdeb294544d54d27c939fc3f9a6649ae421fe263d59b010cd86a62334ee2457a27d4f81bdc7a9274f9032f47722625a4f590ee8197b2307d4eb24feb1)
(br 69
(k 5 8 0x7aa449d0f548ca51516a2f4f569c045a915469a6f71194187aa5b274652e2f5a6b1)
(br 53
(k 6 8 0x454b10975e84bac677191153dd0181ad4235ea1ee58cb45496280bd51e119588ff4bd038aced2ec902f51e7fccc7a91525d7b2fad92f23e56d3)
(k 7 12 0x25f511631914e324a70f553b4ce627c5715f3329c15ef7469a64b41cac1a53a23ca794a0215f330af41c048789799a56a79093325c98b2423d93154059a20c87a4e8c8a7528bd1dd2791899cb5197fa5c3b90d3d54e4b4f547b247fb4d622bc11f039b880a3e46b517a9688d11b319dc3c4b51e57b2439b4dee7b)))))
(br 122
(br 83
(k 7 9 0x44cb122658c9c44d2258cdc0e6975484ad1e9758c644690225c90a35522ac296a28d48852a5d630f069185520dea9368912a52e49c55a44908812166f98aa5f30520a4b94a25d5221a95186a344b4cae95223c8b9390f49cf6116899626152893d44a97c92f49d3b25e4ae764ae4e5d25258c344a65e959cd2ec9)
(k 7 11 0x4b956b1058a5e5e57c2c55897649a701152153379990f025a5e767f12f195891934c8c8fe4fcde02831465da6e87956234c9101a7aacd61130141c4c0a3c14c27b5490548849e8695a5cc9095a5e67195891912a58c3d135d8c94644c52b0f2322c5921494bcfe0a69cac4896225c8d34d13371931385850d2b44a5ca08f685a56c91599bb4e028f))
(k 7 10 0x1273fc504feab0de7f91f1924e23cff4bb4c2be48c5447c8d6a19b2b20c7b946a724e8ca468f649a6af12b23cbb489622c4915588aa0c44962978c857cac8f69af43795e13e57cad06246b54647bb4d1f03))))
(br 122
(br 88
(k 7 11 0x28c23e8e73022cfa7db06322630f3edfa10d32c643dc3c1ee8efb54a0c21aa58c8fe0fd93cac83a4ea3bed1e11ebd1f6fd1fa8cc361e9712e398489827d2f64e27c93c3dfaab0306163064f5d3e83eb04a525dfa4eca0c6425ca98ca63470977eca61ac9)
(br 100
(k 7 11 0x10d4b9d447a0a899314350b4a48f519b48691e458c10966d3588b89a944c482a2671574da1f30544cfa1531386a446191615b4acdac33587b12f43eb6973e54641c85be6268d10108b97a2717a688f2ed01ae83049b331223ed524dc244eb0769ca61a95)
(br 96
(k 6 10 0xd346456e326b1064e95669c84879f630ca569a5456c838786f699f6a317a49d3b0510514a7eb4e5e3ee1f0b127898529ac379f632255a701)
(k 7 10 0x2347da7444d7a2265191b0f3ed3a2acd380a247d8bb4147dc4d5611e86c3c89becd352a449890606b97d6c47c2d2e2b6a3242bb15b51c2e1e55451a4294c3443d462168f1ae5e436428d6984bd0fada5c9088d209514a447a74e2f921643cbb42d1a4e93b23cbb5ecc60a4a4829f32741c57d023792a89c3c096f9898f982d1df6a9))))
(br 128
(k 7 12 0x1767d9a61ee89a64a5559fc25e97608bb489bc46d2e2c5f6ff2564ac9593913254a31464ac9e9e4782c4c193ad495b4d3e25c25c9693ad43e8977e89786b265e25cb57fa4c958bb1fe47c652e44cc10feb155844d824951558c9c589cd6a30c2c4894793f270ca8c92a58bfdf6bd1623dc95a164188b91ac56a256f71261f516b10fd328993693aa36489521695ac5a6af)
(k 7 12 0x1070fd8ca1ab120a898b1869fc16289a261a8cc3c4351951a0a2330d58bfc44d1914758c361e5750d7f9dc464ff17641c4c26319879fea32553220b5110f3fd470d54913448879ff19415132558221f0b14627d565ac9c4651e4661e731164191939bfd62bd)))))))
(br 105
(br 131
(br 83
(k 7 11 0x304485767f1164765618a58d5e2e1734d7c9153dc4bd173308b9fc6f62d5e1a851f63b92118b0d13386bed0f4592112a2434b86847572f7a4cbe569312a4356225ca990840c347ca1a871f22461a950fa86c857623c4a9f45492ac529652eaf0d95abc15a911b64a458fb87864982959580bafb5c9822358b2f7c89508b99a532f868a90a95dab45065e2e6525dc3642f5)
(br 98
(k 7 11 0x51d3781a6c7a92b45e5a1625490f3b9372d1334dbfe1a8721e7a8a99581ee7754cb438972f5868548a52a4e25cbd5f2152711ee4a97301031cbcf75694a9181854ae45c92b314045d8f74da457a8f06d2ed1e4d8930bd47aec9b0ab1525e9ed1e2f5234b3c8f90e254499a574186aa50e434a9404969c43890d43a452a2547722e4b4bda3a6d62af)
(br 92
(br 71
(k 7 10 0x26e5f032f49792b40c4ad372f8aa4c5e84992a43d2ca3b36070108da49ea52c4592a2059b331272f868954bc8796acd7c85a9232f81aec868811dc9996a93a48ab12222d2ba0a6d7a2acbb10e2ba6e06f7)
(k 7 11 0x43df295cc426e5f0d126ff0cd486027b8f724c2f50d58a2c868bd58a6c2f562fb206bb97917058cc5167daf4999625dc35fe9712a334953e8bd2567d12b94c352640cab4acad92626c9799c35625b4ad28ea4a6acd12145d473b9f497a9699c3576af))
(k 7 12 0x6697a3355f01054c855e121a3abe46bb0c9334ee2f486c0d363dc26d7b0122e81848a6d7a7f0819ac9b64976293271629b5ecbc8b916404ee2430128a26c8ba4ac57aff4b84bccd818815ec544aa92245ea1dcf58683ca04915e848cbe06bb21a20692176918197af70915e859d22950815abdccd81c051e4544a99b0110f0953bc85520ee790c69548aed5ead))))
(br 125
(k 7 12 0x2c54a609f2c51ea17258929314b1529121dd833b043ae6666293b4bd82f58690d21b3b131938c597bd5f2a70bb5c856d5248a7d8a0ad93c54892022258a9f17628e022c692975e8294c162a7c629dc56d1562a1c97a6e25a5357aad99a5e1aff)
(br 122
(k 6 11 0x404415f2c50bb7c8f995a9c9784c4c154a1c36982a31761f582954845758a235762544c58b05a78c59bbe490967998c512abbadc354f0f)
(br 128
(br 83
(k 6 9 0x60a7e422161a2768f1829f95bdc5d94b1bc9f6094f16a5ca04951fcaba7d0a28c40ac491a555f17)
(k 7 10 0x30d0620d8a315360eeb93142c4cda7a6d5f1713e0cd3b855b048362a7e5653c819170c58ac0e9e7f0913058a182c59ba7d364345ccac49d239b836922ad2468a92eb995af44ac26ca4ad6473756851e571548d730347bdc27cb15e88ba1a22d7a9717a8f5c89f08b90a2e22e1a5ea5c2766924e1a5ea3d5a2f51722ef709aa3a8691ebd4bcdd36ff))
(br 98
(br 134
(k 7 10 0x4ec8f1dc958ee4d95f17054cc4b13050e27cada3c9b9bbfc4c5621dd822e51e2a4a0ae4b1276c14389f13e989f24b50352a3c989829b9b89b06da78b94da3c2451e3b891305369f95bdc4a69e28cb14549194b37a491b1f32b57858d3cab8bb57a775b87845e9e9b8c195a147c8913066a5292b64cedeea7)
(k 6 9 0x26cad97a81a3c438ee8ba5621ca3146a90a541936b108741936c19ba7c2951795962af0852be2ea7))
(k 7 10 0xbb8babc4cd0e9bbfc043cacdf5742858cad5e22caf1163bcee1ea7045bfd2e07743bfc45cee81d3d362832f4cc26c8b9d97a81cdd1e1034f1124da4c29eadcee1e7753885283652f4a7a8252d2e55c8553cbca793ba88b4ab72f0db4fa0a3e56f7))))))
(br 97
(br 123
(k 7 11 0x176206a99ba6c9797aa743c4b45596b374d85ec3cc953c34538bd07f2d61a62c0e6f0117a64886b255a0de87a145053e87af572116831068794ec968854cfc5e941549fc17b4144a7caf28211285989a30f15ec962c4c3b97a8185ea070d3153e0df0d09f5e95ec5a0881ae56a1526f27caf176d13165a2626898b2d0bb8698a35c0c62abd9217ab90a75db44549165db161f07)
(br 87
(br 98
(k 6 9 0x20a8321e82a9c87a0ab321e2ce4f13157070a589a0e82a448688f1f2529de563e54e2a4f98987106147ab43ca94404f24050d9790189a356615687a3c8d2663d97655a1e8715286a460ec9)
(k 7 10 0x4191ec92270f16a23d930119220d3a43d77070abcad928781474b86b250743dea12e86b2602a71ea4147aa1ac9538324ff0d8a860c3e160ae7921c2b64f4b0b6a596a4b85e906469fa9560c644c91a234a5ab4f221a8d2b4938feb54387f66b2602b3))
(br 127
(k 6 9 0x16625ccd838a3335f7150d14b8d104aa5da2bd7daec25cbb14666976fb2d57b011462948913f075db148c84a946fb60897414fb5d8829f6c123224ad18289ac9c449832f7daed7aa7)
(br 131
(k 7 11 0x62a7c3444aacd3a4be021ac5cc54818bd26e99c0e33014f83ee5e971f70f53b044ba262b53a06b4f91f0380ad443cad09799a1ef54e89732602cd12134490ae49697a2f6623461a345f72f4b8b525a207195ca5ca09274fe6aab27e9395b97bed3e4bc4b4ad2f4cd55ccc4b55625a5ecbdf664a448197ab54789f1a28f079344c54794753af429e4229e6629c5e846a55a28fa3bd61ebb)
(br 135
(k 7 10 0x3ed0b31447aeda32d05cc2df612e254fb47aeda21f6bb62af41724aa16fb18298acd2e2662e52ebb47bd48c9a24c5193440c6897d84bcc4f944da2bb04aa261a4cd0b68b057a4c48c8a6cc616c128e99aedeaa7)
(k 6 10 0x4851317a44deabb1764192e0bd2552ebb47c641fa9728c9b9fd825db24404bb8c9015a8f529c4b5a22ac977aaec96c5428d56c517a7aa06116b3b06325ac066a0c13d5038091329d77192d54a9f))))))
(br 131
(br 75
(br 92
(k 7 13 0xaf2472f1f62969f8c89f28659abe464919226e4627c853d5f622eaf40e3218415c53979c4918853d5f66315e47c661a18c91abcf566ccc1ef4d2869ac35921ec3d93e772624bd4b5461a639191d49c31a14f57da443fc59a86af918cd5350d64842d354510a30c3633211a23351621d661945d49921136f71366517606b51f24d51d688a89c51956e1a4d51919a2e91930c355e49ca8c85eb0f)
(br 104
(k 7 11 0xb12548d21ebd0b32b65e4a96217aa70bd8ca46b39096aff15b3c89f3590f7b93b49cff3887f9e42f53b4f9fe6b8085e90f9d9fe9f4a9f49786b1eeb52469f9d8f713e6b939497f86b0ff27cd7238087b94d90a3486b24f55388799296835a7e6b3b3fc1ac7abee9a8e99296c9d2a910e24a842bfcd60ca4a487cb6da4bd217f9c47fc056687)
(br 83
(k 6 10 0x45c56be50d18226c4498cbabd18264917515fe28ac15785eb04c93f90d8790d45d229521af70fe7f87d26d7a57d0f7a9011f418e96b34355f21)
(br 86
(k 7 10 0x308b390a6449d19a4ac47da1e5786b26d16262879f6f9434ee1217f90e18d5e990933fa1e7fac5667109b07f52985620633bd0c1de870d17a18deafb0c66148a54254afc0c58932b30aa1ac770ee3598d22bd918bd1134528b212d63301)
(k 7 11 0xb12da9512a4887f2441d4fe9564c5ca2922206952f4ff23162488bd2be472122a304fe9096a21cb148487b34978b12d69290c643356214bb6a1e1e2c457a66425ac34e246427919579ff210964650f0f10e7f18248d6219a7f43d93294a85e949668cd649fc5e9fe648318afa5af4ff91c84668c935ad602b3)))))
(br 85
(br 87
(k 5 8 0x8d43448a43730fa668772551a14c95242778690d54d1c7b92ab984a9847107154b24b93068ec5)
(br 79
(k 6 9 0x12d25b1d5045058a68d643b97a2b72144dea1cc7aa1d8a19af55c92d21ef522648af5a33517a44d277a98a40c2abd5724b493922bd07399bd5a323)
(k 7 11 0x21a68a43513b8775ea9c304ee345ea2257a7f18a2e495172a94290f172a9498f92a47f25b0f3b887c3487922f91133f923177a8a4ac501254c51237b99ab981844caab110193a457a43c8cccd2721e3e903489334b49143d0f591269697a53c4d69f1729a9ac9dea3d52d43d2da28f)))
(br 125
(br 83
(k 5 8 0x911334a90e8512242a34b521e3248d4abd42352abd)
(br 79
(k 6 10 0x86b04998f25aae4b13442c6a2244b507923503335c89aa354d475a34916a62840a1c9168cb44cda248936bd127a89250919aa82346b29529a3449b91ac666f5)
(k 7 13 0x2670d3443c90a49d66465a3490c5868589fcb559cb4334e23345eac64a093399594950f3f43440922f93d43c922bd5682d55293152f55c846aa44e92d3d549589c425eb5499eab927e2f5167c89d11a873d4bd87a55a201e4659fc95495892a3248d669fc2c4cd254961e4b992d0f0f0b9a590e66ad5668f)))
(br 90
(k 7 10 0x29687a1c24e6b20243acda20b391c0d729f0cd22b1340887334e23360212248e0303569230e280a1492a02930fabd6884385d40aa40bb4b68a1e930f73347b91c0d728f16622cb3688f929ad11ef0d05d1acf791d250a3457aa7)
(br 100
(br 135
(k 6 10 0x23caf09d9a9357c84394a772be1ac509d96896aa496a751ed10853ea1a4c525545ea184699699a10d4390d3c99b471253cd455eb304693a87254699a9658692110f351eeada8f0d57935435eaa7)
(k 7 10 0x4eb44a72cc3b848a3da259cb415291478b321a4d62ea73fbd4122815c98a2052159abc485fe3f8314d196a451e10d48b14668b940642b35791c4d50d16686bd54e3e466cd50d18a68cb44a8b110159b34fe25522f54789a9f2a699a1dc6386ae424552c5066ae50190acd5f23))
(br 70
(br 135
(k 7 12 0x910c2545028f0915e838a443bb061a21cbd0eeaf226f57cb1427e6a868f94d5211512ec355e505512a3217aae4968439eaa910e9d4781f4733baa3230899dc537b8b9a8cd49da053ed109d97a7ac4ccd07925682609675556590abc4a94a87a38929727921ea2b3131344ad4bd0e21c5d4a626344a94a8d17b8a6cecbd282f57c8346cb2f3de1a2b456a1b472f42b541a5887a3bd642a7)
(br 145
(br 63
(k 6 9 0x15117b014bc7ac4d211039792a899137ab142034da492a5362644dea15aaf2f454bd642a72a20c2a5404cd448a52bd2915f5154982b3)
(k 7 10 0xa907e9121426cc6bd1660dd7a0c6bd4a8b30693586b26c7d31af642ff103978b9345ee1a25ea072f0e65ca54cd99a3c5465e22c7b898c17b87318c318c14a99a9b9985ea6c4588b3d89d31a9c1f8ee51cf650d4b31ace425452118c304c69b1dd22af1a262857ae4c54d8d631481ae4b3248b32e4d1908a72dab9182d11357b90335b15229f))
(k 6 10 0x1170438f29f24cd42f51e4f896c5c609030d2f55f330ad29dfe4f8ad2cd5f2122645c2cca94389f24cd4d1a589f21aaf9985c95a296b32e68eaf27e4247)))
(k 7 12 0x13218d22af282489ea9fa1a7c94d3d57a8f21a9287110ea94641dd52afa387a8a957c96a2b30ee2bc87a08bd48b140a9466a28f27d5b8690d21a9f7a82cd532128e9498aa8cd42a4f70d57ae42a4ee254b907143cb45c92af52f51e25a7a97a550ee96a053ed1)))))))
(br 125
(br 127
(k 7 11 0x9531492aa459cd44cd0e4bc345364ed10d12ce4e2a4d1294b34392e254c52a44392e53c345390e5a437a8c44b364eb324e4392ed142d248688aaa49f62833693270b13499a4649b3352e089a4c9c58c3d0f4759cb4449661234968868857202a496d6727478ad3449aa4e11da34907d2449b98927a4a32950b3a484fa466a4bd4d4d67e66c052e25c31acca90c68292a89119a686525f19a4b054ebd)
(k 7 9 0x23292d94f5135266a57aa1c598f57c8bd68c9c21e1a1e487688b3344e221cad34498a4ebd10e4d64ef54a9191a3275ca5c44e62608e626698d1c93be42ce4e49d2a51c4c94a0c2c559d2d0e89cd5eaa7))
(br 137
(br 123
(k 7 11 0x2545eaacb508b57b2423caf91ab42251e10d449f28f4984793f49123a4aac86c3c3f54a7ca1ac93b90f1361828d3bc8c7cb255eb917a26d3e2f4af1fa5e95f414b5561bc2a4bd449317ca3e1e23d2d116af64b143d87726c96891a497a6b4f82f54e6f09b17a6b91a7d6a648692f46487d469de1ed1)
(br 135
(k 7 10 0x434f92428688d7c9dc21aa93bca5720e2f962862a4f290de3d4ad081304cb0d43860bd50d204ef4759abc166c5166d1468d13483f5a286b24ee11b0d22cc508c90cdeb3578c55e8869a21be4224268a34869a2c926d1deaa7)
(br 139
(k 7 11 0x7aaac599a23b88916a8ccd468c8d7a46426b274fd1b237ac045291249e4624eb7a15564056a2d57a52d270ce3f83595b35b794793c8c4d6460fe45cd445ca69648e4eab0fd0fb5f5be6a3e48f93b25eaa70b651d5b3794a608516422ce82f51721bdea56ca4c50b326c922551666c0646152458f948d36f5091205f2b91f2c510215e46484de11a9b1028f2dacd92304f931556af)
(k 6 8 0x64c0480ab43f55211a77156c1908489fa8f7cae43f5522457a7cb1415a40502571014096e4619c409bc5b828fd48592b3))))
(br 83
(br 122
(k 7 11 0x25490c64c9414a5912528fd29ea309f1fcafadc86460fe57d6d2e26b4f0ff215583f95f5b0c12ce6a1fd2a12a1fd1ab351d3d931728e1a37326268846d4592b30d15984c91ab364a8c38898984a93451a1f41f5824d0c126c359295a793112351e62d1167518fd28f194ac342566628e631728ea088d9dc86b70f)
(br 128
(k 6 10 0x973243456a294978c94f918ab3b8973255e2d4a68a39ac64236ce51a43235ec5c5ea7628cc92d64616a8509528e465aaf69eff0d12f56a21aaf648d1484fd1a27ea428d3245ead646f7)
(br 134
(k 7 10 0x972ac28d6a28e468ca145a8e6147234daf49192e52d92af15ba5a464b96a2551910ec95784a947190469ada3235ebfc2f56a12ea5abd92f713e21d6628cada1da21934f11a64d6cee2049125c205ee3dd934f1660c2b3306b64ac644bab55e15eb33457b0f)
(k 6 8 0x2465a9933b0f746a0a1ce1e1cc9b5aaf41830f9a8af2f4c18b8c111ab3136970b325dfaff24212efd15a7e9a5ff3b12e39a1e11a4b9ac957faf5a319))))
(br 89
(br 127
(k 7 10 0x49c3160a87a1c49d3e2069da350e4b90f21e8725e8e2bca4c9c5c92b1707ed255b3795b87a1d8b190bd8b86f43d0e13f5a8c515f1987d1d1723291a1e97adc3433466c8e2e1a2c914993c645e96a02ac64b6a32d51e57c8ecf01)
(br 135
(k 7 12 0x16743a2e21da3190b921c5192a6697224d0f5b4b8544e2568b98c8ef4719a1296099494aa26143d3c648f253cc2324ca3f52e2a4c5095328b63c92f484c319a39294bd2d8bd6d5f0d0795c91721eb62e496d6c54973212b64ab0492830a1d92184795cd455e0964388db3d1c2251a8588da8ae4484b9a8d6d2ef5)
(k 7 10 0x5c8cd254c26085ca4b0590bd47e8953351a486322428d3f47ab35930124619b235ea5a2f5030bd68ad602046b3603237a8978e23d573512b6b3c063212a6696756e432319ac90953364653d5b335930d12a2359a4850d335930128256dfa16cf248c5b25d2a0bd256cf2390c655f17)))
(br 77
(k 6 9 0x809eb23172b50f5406461830119af564abcb3a0221ac948dea97086a03238b9013251943bfca1912244b52260a1128d2d64616c6f25c4bcb61a17a244fd2f5a223c90a2eaf1a29f468bd5ac8e02f7)
(k 7 10 0x10117a81bd49184babe1a6884babccd8091920323325eb1728e2e6975790d6289392abd688d149424493896d14ba549f912919057c83bc34f916230a54d14bae5eb0f2821dd9287844c3d8a20a224bd878872e56b25688d12f5411a2c915a3f4b568c8e02f7))))))))))))))
(br 128
(br 126
(br 95
(br 102
(br 100
(k 6 10 0x504fb9fa8452696aba7ea50898b98618237986a31ae23ebb10e6b8b986a536c0c9791f7d84bcbd862943d6468d0fea11763f86d525464ba262eb32065786b2ec89a49f646c4390a448ff173ed42c7)
(br 92
(k 6 11 0x3dc81b5d2643a541ed4251af4a6a469f13e4c49f868f75e9bcac90313725d273f8e90391ad40ce4bcac35c9798cfd7afb23a2ac87948ab1acbb0bd4da24de254bda394d13f3d4844aca64717)
(br 68
(k 7 11 0x434bd28e27e46528a594c5c9791b9b91b31c63c347ba36bd5089bc0c236931b599032f6662f45da945da7c4a97a9b0a163976137298dace2e6f27e8b8a16392a0ee63a861a2cd7a4bc950ce69af49fa56c72568d91346e5e8b91b8face92fb1592ae81d052986897aecb1a7f0325c33c8d379271ba4894c35496392b4bc95a2e97d2425e7ea4ab31d0338fe4b4d8c73dd2626e4b4bd057ab5)
(br 80
(k 6 10 0x11321b2f283230f7123a09bcc34ac749b8b32962e0e63e0ee63d1d1d45cd2294639666f3f859ad459bec6949d248198626ea58b824e66610691e5266f30d2a2aca524d8e2347f2948bc8c5aa4d6729)
(k 7 11 0x11f3cc34a09865ac0c0cf97d2d861a4a58b90d2f44b87f52c5df60cf2ca7d6a27e834928248e2e618435378ba94ee26eab2061fcf79ba942ae2f2310355d052b2911a1e53e164791852a15e950a52c8a534d24294ee598af15d91c7d2b298b8952cdf6c1)))))
(br 80
(br 99
(k 7 13 0x4a49bd248a92e5b50a5ad4f30a64fb14e097495a95b4ad378b8a5a374940ccba79f64d53f4bc42cad5f1d2da2429ad2d1549996348fb266622cc4ca3b15579352925253fb6a147dc543ee7e98a6a4fd17a4d2d4b132265aa2e264438de26e6f3face3624e164dc3090a9910a438e7175591b4fd3528e9fcc5f6d723289890cdd4e32435a6f191664bca62ef5)
(br 89
(k 6 9 0x7ac5c35d4a35e3ab51ae7a87f06f294fed75ac0c30e3a7aa5c45d378e891933177a8996ba8c5a9862d4c38f89927eb56b9352950d23689c8e2eaf)
(br 94
(k 7 10 0x7b9866b91548c2931b39a06898ead461915488c33d6323d4c34c87ba2e911dc7b5ca8c4c87b2463a184915c931618997ab4c4dd1f46d3f1327d93661b4e621a4890d291122930fb4dc8e3a0c269cd519265ea97)
(br 74
(k 7 11 0x7ba7e3d4b99193747d1b3dc4ccfcf6a307ac5d5640d4aaf18646cf747e6246c7b91b4c21da62e491518d7294f52e4c227f1b2628ecac959848d91d95a9d173ece614635d269981b04308a4a2e95c74f5538d77d91f56c7b93b314758697)
(k 7 11 0xd330caf1ee518c369cc4185ee2149bd2d4657c4c55855abcde28c1ae46d315621cd61d526c14c987031728993745e3a6b91d35e065245cc749ab5dee1271d4b8f54c51d45cd70a5cd6266ba3af70997aa3a6bc0c9a9ae3ed26976084c987310fb4d9871d2328fbd5a69f)))))
(br 58
(br 100
(k 6 10 0xd759b0430c45cdad78188bbd4207374bcb69eb3f4cb5d66a311721665a56778188ba346ba1a91a6566af09d2655e4dc4ccbd296b9eac7)
(br 76
(k 7 11 0x3bb5cc33d48a9563dabc4b915166978f8977a93f47c8acbd5e4fc30e972f4de0612f1f3d4afa392c818b340d361668ba8cd327f037a8f710ac740dae16715579bc819034d890a2ea334c970a32ce364dc5f5593f34d37037a8ab26c47b1c952430d103574979fa2e8facd5f231a24d90325dea31cb3578a32bc4bd3785b1c59a5c85c0dae93)
(br 68
(k 5 11 0x2f56a2367ba7ebd2cd0328d371d1ee5198e28cc742c4c518d16091f1594baf4acc0d6ad7)
(k 7 11 0x35cc381d652a790ee206a3246af4aca44b897639f62f56a16a6992e81a6cf52e8698bd4ba069b3d44f56a1964dbd62e2d496af91ac447c936b9177a8b5638af12ef53ec57ad5660918bbd44a448d656ad7818d72bc6b86f579197ac5c4ae32a71aefb4ab04304d251451e4291bd46096b490d78d9ee818f511b9ba5ed76387aac52f593c8d71ae60c0c6ba5e32d1))))
(br 47
(br 129
(k 6 10 0x4b82e69ebb4aeae0ee2952e43aeecf2f097a6b5508d266aaf5b986095f33b387f42cc526a6ba7c5c86917264b5358609326b315eb3726e4de36d7)
(br 93
(k 5 7 0x46c9895f232ae90821d334959889d5caf86957474abae5a32f)
(br 75
(k 6 11 0x915e8d12f4cb4fc746393346e2ef5434618792663a45d0b48d1b7aacc5e895a54bd31d4e4ad0b1671b4c8b961cc499a1627cb38db5c23abd0a524e931b9793111549b5e7efb)
(br 138
(k 6 10 0xf728cd31ee9332c1331757acc46d2b3ed4a6b996041965929d12b3da655ec712222e3ee7ea33dcc72bd321a73135d121aeaf34d72bd)
(br 66
(k 7 13 0xd706bb44b38d90d35deeb509f9b9ae2f4f58b859cdc9ba8ed745e361dc1a30b46caf371eb1711b45df6d79f91b09b89a374148deea317a48cc92962e45d8a1edae22f238691759abc474f517ab99b92b1731d7b91d246b98bb4c7a8a344923588af10b3ee6ad74c8a36489922ec92626ba1a892369fbed4ac7)
(k 7 9 0x1ae992e642bd0d75193e5998ef51726b8c76586ba64b95e842e7e12b378da8cd331deb5d05ebee5e474b92bcf591857bde562449fa56951ee6ba7c499ead18d8912942c4b94aabc44af4cb0d66bbd62e73))))))
(br 36
(br 100
(k 6 10 0x4cabc2bcd730d2e6088b9864cabcdb031324eb446b88bbd57622e61a345da655eb313a57857a649d6b9eac7)
(br 145
(k 7 11 0x27cd12f4b38778fc0c3d9561dd77131573dd7627cd11a64baf447d2f038e91f32e629b12a6889b8189f5a84fe3e7326d314b8a712a5ea6da611f99a7ad145c9ec0d76b90ab26e060f695344b34b9a63449ea83175dbd446897255624882357aa75c87b27e2563294c7c40d365dc345dacd32af)
(br 73
(br 190
(k 6 9 0x89a664754195bdc3ec5d92eb91a281c766627cb398c7c2e5a6638f5244d72e4c221c85b5d2e216d781cdc3f8f535d2e4850d5d8b35794955cf52bc4cb5d8e3d51d2e6072f)
(k 7 11 0x3ec99166af2321198fc0cd1a285da549f98ae46896698a4218f2f8c81ceab214663ef51f61ef214653229b21465a2d70bd40cc7224f74c84ba245ca7cc75a93735cc713f399ae9768c742f49f1dc9b8e890a3a8fb45ea31cb35784cb1c4cabdae1765aa7c57af44b92f5db457351))
(br 55
(k 7 11 0x60ccc7aa3b3f13e5998f310b53dda22d4d32bd7a1ea9d2658f4717a27cb3909314dd1f8686b95e99638b331cd74de0759089538b94f887206d730d3a176b921c4bd0363b5d32176d12f4699769f4884c9ec5db04b357d9c3053a176b94685256a698b94cd315dc7c98b2cbd448af3448a8ee65a069f22aa0af52226e4cc81cde2e2ed0397b043d4af97acccf28a8197b154c5337d)
(k 7 11 0x2634f0b398c7caaa825a8bd47df73f18e206d331d321af035acdc7d96a2d56261857acc57b1c67a2a5a986a0c0d332f17a30cbb869374bd8e0916bad497b0e061733f09d68acc98a52cf1a66391747d768908ea62732ee3e34443c5dea13f1d13ed781b06d65d0975788f9eac118647d727ab4c608c34babd2a12eb51867ab4c4babd7a16a731fc5abdc7aa5da212958bd44b89955b5c4cabd8f47)))))
(br 168
(br 14
(br 68
(k 7 11 0x4da645ebec5e89aa7cbd3463e23e8bb44bd7da1ab91172cd766396a2325ac7c25e2efb5c9412d52231c5ab44bd3988fa9c9723e505667dc5cf74dc741f6a34f88fad5175991b47425e6a8ec7da213618d2eb55e87d8ef4924c5aaf58e22f352165355950637374ce06d7)
(br 76
(k 7 12 0x1669314648af426a9f2ce3e14798b0c63b5d7a61172438aca62bd61886a169326685a36bd216465318dc7dae194772cd5e970d231d2657aec3294a435720aea316619ca78f9ee8baec4fb4d362cd5e4748ba365563f5d12f8ca3a2bc90a8cf78fa2f776ba1497a6e8691d3150d35e7e30c9ba7ed74756623f354bd9e10b6ba3a8323a7760859cd6176978fc764703)
(k 6 9 0xe2a534468922690611a53a1a4639667152b2429cbb36877051984ca1f6a78caf44d92e25c4fe3e6b9ed46d14288b9dc4f9944fad522b9)))
(br 104
(k 7 12 0x651465db144ba7e2ec978ba6c3ee2e8f9178c839a06c11238fa06a306b9783bc7c60c5e6abba79032d481a5e2262ea316745d12bb0d249a5c9fa2e9b8eae40da9733d46c308d34842a8cbb5c8b346d1f64bd428c9d25e6e9792118f19a388ea244b90a9923e51ae66a10a4e9e44c9949fa5f1d207194984b912598daa327592d7)
(br 94
(k 6 10 0x45cf71a7314d91f2cd5e0cf38cd5316184991b3dcfcb333d316ba641ef1d4d84d63ab56ba248b9221b435a443ba2e855189aa6695a9d5eb9)
(br 99
(k 5 8 0x23234a949d14ac914a207173edae8929e4395e0838bcd434cdd2f4c5ae99)
(br 89
(k 5 8 0x1174d8a52d5ae8922e439366189728d036b9174fc5dcbd5e99186294896b9eac9)
(br 79
(k 6 9 0x266f535c6b9e4aca442ed4a4393645cfb6ba244d98647d036ba647b8978f9ea2651781890a072f47c8f9eb17519234fd3524d6a4bc486662cf3355e6b1f14543935a7c5d76b9)
(k 7 11 0x10e6bb04438c19b9bc489120d646bd4d76489b35c6b5cc5c64972c3091a6e3e2e523359ae53cd786a6435d82448d71aea32bd3229cc308569946579774f0afa7c5d7213a5188930556314d711248a9e519ad4b1714f5c95e4fdae9912f47d4a67b0e0677)))))))
(br 72
(k 7 9 0x1063ba641852a3b89532cbd98ae42ecee28c9f264d644d24578615c8d14493f2074b4c830ae465a2440c359ef4b3ba66fa652b2565495e85397635d253eb506b51976539039491d45c7ac8d3217af722e81b5d1341)
(br 68
(k 6 10 0x1761f6556393a5aa94a6903346b20d34ac64d1a28d32ee1a1a25e99d3f28ac134df62f53398ae431cf74289725ec75e9330a3999ac99c2e06d7)
(br 76
(k 7 10 0xf711d38ad41ed5f230a32ee9e2f6621a6877a8d328c699ee97619176b9844c5727a90e34ca311f3d8ee976185ead45ea74f76b88f90a7b2ed5f211237a95e41881a9481ae48ba06d72bcee40c69976f52bd0ec1)
(k 7 10 0xc1192176539b57231c7160a5c5a871578a72d58287060b5e3230cd76487ab04d117681996c943a743d4af8c8a73488cb5da21452ce2eaf35d9214ea310d579ae975ca141ea57c65821eed1348af3047daec21d7634cbd519857295))))))))))
(br 107
(br 100
(br 89
(br 87
(k 6 9 0x2352709b90a7a4b93b4bd3daf92fa09e44fd06a322e26c8babe3fcf56a44d1b45c4d8feb543682cd)
(k 7 11 0x4dc6088ad059b27206908d18d88533466a849bc0c9abd62e334a33464e7f1325192e116cd498b522b271a31b2da7ac5cff3f093bd4b521649b351628468a4c428d1498cd5094b4650b46dea6f63852cd6d129d46434a4a6a86d043d636d14bcbc4ee429fa923fa0627e93a77214bd2e49c2849990c0c97a42976089b112559364fd2eb56692113f308db3546453cdd471f))
(br 99
(k 6 10 0xa13d52f116498935087f1ea8f61a9497897a425d25ea350860cbdeaa714a4ba06b524e112a19faac1063bc84f24bdee29d462959aaf)
(br 104
(k 6 9 0x4b84e9133f1131f55897a7f3b40c2ad379f8a6a7e9d9b52f1f5ca8c5191f1ec8191f3da6cab9f80f7599fc7c4fd4690c0d2eb5)
(k 7 13 0x4cc509fd2f4fcaea2a45546455ee2bf330feb566abc23f155195e112a31124d851a2556850a7c54c15181fd46c12ad9aa132c9f99a0fea329d82f50caa0a2a13f55c9d15518c11fd9aaf45c5c4ec26d2f1f518cd4544da5d5e25c8b94b97a3ea312e66abcee14ec11467712f51a4ccb12e28c2e67a4d9e62a25cb9304a566abd170d19a22c45a5c9b5a87f26a8ca6f1f51845a8c4d899c852941b355f03))))
(br 125
(br 99
(k 7 11 0x2ac29512b5044cfd56529dc8da4e45c4fc9c528cd559473fb98a5146c1a7881147352265199b49449390f251c9e32a129e8c82969240a6ab544b2c2751e284992267e264c10de4fa252a08b50a259abd)
(k 7 11 0x2e4b519a5a98233444a8c5385d4f93d4ab054222d9717099628895c99a2768b32d6a28c4b8a551cec27e6645417d47299fa4d830d08925d3f27e935c8475199d91d46526a3608cf25d6ad11354b8ba89899a3693d250d2325d13f1311b9892725e3a9560827e9b44a2c4751b4353f44a5d9abd))
(br 140
(br 129
(br 81
(k 5 8 0x5ca3c93883a78b929aacb066e9f121a3abc9991b9bc7c16c9720e8e10699182d112e2dad676cf)
(k 7 12 0xa3a7625eb2c11593793e67ad41664cd3e831a297608295164b9bc52a3c60a7ccf28eac852a7e77215a9ac5988facca7a3e22d9ea523a5c93d528a5aca7d82116565366f23c2e502306b22766b52a7c0de8b5293b4fb3d6a19e8122e4566721579e422c4dc7ccf11752a7d8227c454df4f2b31f2529db3d6a87))
(br 139
(k 5 8 0x5eb1c5198e57acc658f547d463d4a5b2c55a9653a858e57a94938f52f696c1)
(br 144
(k 7 11 0x5799e8b15ec723f4d04ba7d8209f5c89f60a5da22cc5e93252902af115ac9654cd4a9f13240845d954acf5acec5084bc6cacd2d820830b9aca5d162929712f594fb066631ca318e831334da9647e3697618c71664e9825e849a8d72976888b132a504f97a9710a2f52eb38da764d8a72f4af45d656b2f)
(k 7 9 0x33caf12e2eb046095f1319e4592e608679e55e5ac5ab3d46b32265064e06b529834b2964292f1b97b1c5998e081978a38facc5192ecf5a8a31cd2723e52cde1e5269760863cbd3306f27d662f58267c9eced1))))
(br 90
(br 155
(br 129
(k 5 8 0x9b297170b33f8609949b4fc851f16660c2c44844b36823443c9329b9089b2ccaca7e7b1b)
(br 94
(k 5 8 0x9c9742cc974c93543491475126b09b4c9592268fcd5122263af7139508b326c8ea5d12cd)
(k 7 11 0x4d5725b329369f0a325cabb3512b30a4a8c97b28b99a89b0f6a325eb22ac9b102a326a3dd0228c998be9dae6b2972db445182269290b3d1633d3e14e67ae49b236678fe293272931b37a256626aa4a258e1ec9104dacccf3c8a344d644b87b51ae5a2850cd14e4dc85161ee8d9ec8b1ee9b4f80df4966a2466a6d661946690619a6f45a258ea1)))
(br 165
(br 104
(k 5 7 0x891464facc8db3c9706b9c8f744af44851d4b88eb3d4703)
(br 68
(k 6 9 0x12e51c0c65a1a23acf81a2c5192e49d2f3793f45cfe46d0367acc948819788122735308810d73507f668d74993b1c33c639672f35897c5424f598aa273527f1d7b88f2cc2591d678b337a5d9abd)
(k 7 10 0xbd18e4fe065e8a31166f27e7f17acf2724c9035ca7ee6650bd13567c0e3a4cc86cbe2a304a58b8cb40c4e5423c88b5cc5463a065eb0481b3cdf4f0cb8b9154fccf8194f14a609fc2e62a8f4fc5c99646e06cf4588129541182284b952c5c4c973354f84f8fe67c9c49cde3fc5d673d)))
(k 7 11 0x1131571b081a64d18e8998da5c45c9acbd364c8899641be067968acc0ba359ee912c90d1369f2cc813cc54639a234425dee25d9abd2591723a89cfc468f643957159a84787f599465b09db362a3de3a2f5038da5d023351d22631e2e45cc725eb38dd6c13645bdc4bb357a293275988dcbd276394f81c54de89)))
(br 85
(k 6 10 0x13e688d162a8c2857a1268b45d72cd1125e8de3448ba24994fb1c22b276391747863c5d1b1378dbdc46e628ac9d3e1a2c51124993505f9899b7350b1c44cf744af67e2655f41)
(k 7 10 0x934588199546b907f26c46c9b44a2c9766af445d4126ca487f1be2e8966acc3e93245d4e14f1713653c85163dc8b26d7a1749b06f8ba256614ef722e7f25c8b93d4d6263363a90a2c3de6a994fb0426262ce516183171471ba78b5a2617acd8ba2ca4c6c45c2d122f49092a51a9deac7))))))
(br 103
(br 125
(k 6 9 0xd122a2e56a6688a8cd8fae52f3f1266884ba9d7a10eb312ed15a84baf433acd9b1b11b10eb3a497a236871666899c978faec2e45ccde1a026e633f4bae57ad30c11e54a2cc42a9e266697ac7)
(br 105
(k 6 9 0x4349aa1b2304caf4b16283dd0a45a6d73370af28c4cac58a2bc588af19d2a9930cb55cc7c1632147422c4292e7786ae463bd66e1730d236858b59dc863ea7)
(br 90
(br 104
(k 6 9 0x8f32c45a9c29d37acc7485a76a58cb8c82fa76a3276a4a728ca7cfa29d23130791ae4e7b843aee3e0e71b22d4e29d1f1167bb2d2eb9)
(k 7 12 0x47a2c3de265789dc663e9f1198fc0c15e5909ba4cd6b917257c351622d1b4f97a44c58abd8ea713752986578a512738abe321274dd2657a073d033ced265792781c65722ae53c9c3394f3b24e81ae48714993a7e14b498dc4c8691b4de92293274dd46cd44acc5e82e51990c9d16113275992712745a5e06cb))
(br 140
(k 7 11 0x28c53abc53b045dacc226c5a7b1c27c8b2ecaf5c9662bc8325d4e47c47d2e52deb2f49d872108332e9e25cb332d870317293a061874b40d275192f49d7640d8e25e938a38fb0c46e3e24d032071f60ae52ed1)
(k 7 11 0x26e8f8f74dd36b932c3d5825799623eaf5ea1a63a9c1629b8e8bb09b8fb05ea29c9b136bb5cb442cca3a6e7ba6d7211622d0d40d7632c8b57ae69e09b578f74fae457acd322f44aabd4e0c12f5460eef75dc4c4e57a5dbd425d3649cf75dae5a28d)))))
(br 99
(br 125
(br 101
(k 5 8 0x9cc4ccd1164e89d4389d22ca12c44f9e54a14a4e5428b1e59b27)
(k 7 11 0xb34c91227da22cd0f132942946f1fd12cd14a668c12969e33462a967e770b1079a5c749a9394d6ca1e43f94e95a4c9d4a53c2cd2a28e9e4f89d47c9d8649c52cfc27d3fb99274fe928924f190c13e98622d4b4f8983261b41257392a2a0a6216649d175f0af3f11749ebe7f9cdcc4dd274ad4f528b344855c9cff4966a8412e47c9d4206945a259abd))
(br 101
(k 7 9 0x4742c632f514a296a55a956272a52be471312b53c4a51e895a8892534f91b34448a5cad6a69bdc27caf13e8907f4eb45562bc66912a7c8c22ca75794b19508438a11e489669fc4654a66a3c558cd232b191abd6b27)
(br 89
(br 87
(k 6 7 0x22666cac19b2b50c8c15c93236a79789314ea193c64918cd959133d491b367e3d4770eecd9789312b66d7c8dc8e4ec9)
(br 122
(k 6 9 0x8f8b8959168145c37a9c4a942c397c649aa5623e4e22f299f845d1335187190ba8c86f89d065ec9)
(br 102
(k 6 8 0x2930352926b510da092f959272469bc5c1fc6fa486f86d0512a113749d2f3b9291374be1b41093d2543174492f23e56c9)
(k 7 10 0x324559928525e112b5324ea930a4949596732f959491be32a10a0cfd5627e97a4d6a08b9fa5e93648a6a8297cad1950a1c4c91320649c9d6a55d491491ac9d924ac5265f190a79bcc44e53f9589cd26331326a9ca932750a9408fb3c0c95a864e06b3b83b9ac254dea78ca865ec3))))
(br 83
(br 87
(k 4 7 0x95858cad071912b8aa4ec92363251d95c8cd3)
(k 7 13 0x49ad4c90ab919198a8ab4487f60a845251955893a2444a4d6a1171324d9232493c6443535484c249d2f371378e935595395264e4be2613589cdd23a7a2c938feab50a944a864cbd2e183195e84be277353c4846b649a72b256294c125e4e3046092f2b12f1b97c6542c30b1226899b89ca533750889305a623c4bac40c397cad2e1854aa126e2c6562968397b063212eb1252a4a6aa51139ab0592f5))
(k 7 11 0x14111d45d3cc32bc8c94b8b91d4642f51228d83179ba0c4749bc5e9622cc312661c7449cd7179593785a3c5588b5e9194d53952921324a6c65831315622cab52845a84d35788c8c18bbd424cf24a923465627babd0608b579ea29e8b52a851e2bc57b042f91960932ab09cc8d5e4ac9bd3d4a7a8c122ea58ca8626c505d96a55a24c10b1648935a893559f626618224c13e98b37325ead1)))))
(br 123
(br 105
(k 7 10 0x26f1d4351708eaad1e0c14cc753f2b26e45c9729e6f95853e568eaf44ee570d47ae4868c1214a18b860c740be37c369eb995a9c23a86a3e5653e2ecb17a8b89f13e5ea2f234d99a176a7619212770d0de23d3261af491c5d731f)
(k 7 11 0x1131311f5584cc4d1a26c50d1aa79082bd1b1319a46c7e2e47c8f860a7e268d68c8c5e91f435215c889a24b968ad42bd1f8ba1a6291721a7709748e2e86abd4e47d1368b245a825e2e434eea70978fb4592c30895e88ba5c4492745c544569e3f8294898ba04bd3451f4b5a815e5cd152e23c5152e8aabd17170a54555e0ef3b4bc3430d3a4bb4592cb))
(br 87
(br 139
(br 105
(k 5 8 0x3144fd2320d731f11d3363e3369e9b08aa8c51656b14092aa7162204a12c59acb)
(k 7 11 0x32c66acc65aac29d7665889a8421d72bb1965da056629cbb608a7093a7aa158b2c5994ebb52c6425d4e12e9b29d763344ad9ab55984ecf44b95749d6690a1c5d8b393c4c8aac596c92860b94bd0d1f7aa9e23c9b5889b22cab116c989864a6c0c6b94693d64acd9a3247a93d9382bce527899e49e89ca83578995713e40ccca0c0dea1927d23ca14a440d064eb1037a35720ae1f53e40a84ab58b359723))
(br 147
(k 7 11 0x629dc61a3c256954ba46a725630cb504aa854e5d9bc61a5e32282cd0973c90e66b0c4b8feb56484a99a8d19ac991acc292b310e58c0ca3c863240c4bacd9244c3f9629996a53c84668a15893d53cfa29e575ac0e46cb)
(k 7 9 0x11525c7718621c9765c0c25ca79a879336beb30ee06d4c9de7e29e2a2e4539729514eb1186cd4bb4c2e4ce1ec4aaecee1397aa5e662ec5dae4b34c859b2d6a2c49553c8c30d662c44e586959589728e25e67590a2a56562557767818b332ca3bd45a8d353cee4319)))
(br 83
(br 143
(k 7 12 0x59c9c938957d8fe2ccbd13346e32954b84bc645ebed46c321a6893b518654a9561732f44d1a273132e56a14944acca4af497c5df630cb306f60897a6a46d11824cc7ac8d461bc9797c5c3d52710252ced2e49cdf218c88a92e91d44c344c91c344693a3d51391b445ca26247357aacd92bb0c38685cc5c95a9f0d58840ae4c33d6423d4c50934d9197ab0428ea14b895c64a160b0d2ad3)
(k 7 11 0x5097afb12e3fb24182a12f5f6a322614a4ba7447a2e4ecb24648d6a4b889ad4ab1224494afb097b05f60d6a5649de923ec91c4c5592ec35e9271234696a64c4d961274ccdf19127b395646c8cb3a9e89b25eabb157a782ee9ec109f60a85863048529e4b982a132e3ad3))
(k 7 11 0x17259ad412ba5acd6a167277dcd41ae3247ca17da9428493a5c9e93d5cc0e46cb04d8b968acd6a2cc4d9ac598874ba046596655e9a5a8cb4ba963226ab911965c9c4d53d5c9328cbd46085ec656a1eab955c4e462944894a609dc4d54948af48989d22e4ecb2731f7daec9a8c532e3a246b12259ad3))))))))
(br 123
(br 105
(br 102
(br 101
(k 6 9 0x11f2747c126b55f85ac551f2b1319985c96a8f2fe570d09b5f91547a4e8fc0c2057e2052f170bf95a2a2fe2ef9)
(br 95
(k 7 10 0x5e9bc47d021bd7b1706f818818ba7425681126619de1a8b89320606ad11f1830d3c9f24cc98a3e86c944dc5cc344a7c4a61a1333ca7c5c912bd9291f2670d40d8609f95d024fa6e2ea11262068f24d022e47c895c351f44af5360f68912b49a054220433d42793e53eb5)
(br 92
(k 7 11 0x1425acad26cf0cf95a0e2f4a0c346f13335c5e3e9708fc3449c0d5a5084ae4e0d6911b69ebd20e51d2336c0d568f053e570d40d17438de2570d06d9288b99af50347823ca19595786a2d9e204b513f869338b9be3e9b)
(k 6 12 0x4545ac754244a7c0ee34c75299b864a3c9f33e5627c494c99f9de3f0d25625c9f1de3f1704f96a61a046f16b23136679374f91f693c8a1102b51424fa1a47da51247c5aa3ccf9499303))))
(br 92
(br 144
(k 7 10 0x32c26e1a5093b45d2f3f12e65bfc5149dc144cebf4d4bc7c4d845a84992d41de769713292a6e564c451d16a183b3c4a9061f33b4989326ca739850a34bd27e95a76818a89b1332b06353cec8bb2d2e47c8fcfc8fced764dc102835acee06bf)
(br 138
(k 7 10 0x7fb2c4ae3e8122e16b3b8fa570d24e9184150b450873ea1ab52d2659b656f908b9588b23e81a2847a2c276935f9230b72b47d1e815a848c4ca0536bf21c95a3e9712b9189b40a3cdb0309b23e9712b4eea2a093b4aed28f3688f2fd46bd)
(k 7 10 0x8faf503266a29471719e53853a2447dfe979991f51c3427f1f5ea0610f3d1965ed362e11e29cde7fa248b853cee3e7fa5e1a47cf908f33e3a505078fc0c2fe06102bf6589fa9a818fc5e8a9111d47d3647e2e25c871bc99a4c29e568b9398f9de1a0934ee530d7c82657f1d81b041773f33c8b86865c9495a770d7c883b3c4d88ea0526bf1235163e8690711faec8ccf8ea3e06b5)))
(br 97
(k 6 8 0x2841fe2e9ba6c67c1c2ed2245d8250a9c1429790890af6668b89b81afc236061dc9f55853d8d7617abf0ad909dc5da7eb71f)
(br 127
(k 7 10 0x182994fc7cbb21a5ea2e9b22a137219b86b2425aa2a9b2ee3ead08ea864286a2e45d121155ad3626ca5a7d7717a48bd31c5dc5d2118e8b8972ee426911f12146cee2a2ed158ba6d32bf1214551f8684c94245c557a639150878ad2e2ecb)
(br 77
(k 7 11 0x32c4290d45e7222e818ab147c895958818b93ebf02251a9f8f92191a2ebb22e264a745d2a26486a9c91c5d3ec108bc8562207214887d40c9113ea15a8b5285824849d2846291e22f695da445eb04d224450c84b50ee4ab065219ebb2d44092a33d3ebf20e3da2a6099ec53c90717a36ad440cfe4f97f210b55e9164f8a336c543f8955f93ec1115486462f51595b3d331d)
(k 7 13 0x40cbd4790367883aec2ee3e95a7d8a3e52117650c5c95c7d4e47c8f65847cbf32d32197272ec4085b20c6b5f99703b4ad4435170de8f93f2b13ebb5389f0d6c72964bcad1722ebb16b035fb0431e0e2ee3e31c6786b8390753d1e8fc0d5a40c9d94f81a3c95a2e81c7d7e20e995a4b56584aa926f0289dc8b56cd48192b40e0e8162d14958b58399e24e9f2ed4e6591722e972770322ebb5fc863a91))))))
(br 130
(br 98
(k 6 11 0x12b246bd2570d27e958af0bd29daf237ca7423e6b97e91146245773f15f2b5e893a3ed7172bb1ae18c9f8fa8c27e3e22e9e53e56af7c92f4c457cad8f1512a4c5398686bce5f247499a72af639a2c1)
(br 147
(br 101
(k 5 7 0x19283abc287155796c95a869719a12e69264b990af425d6ad1)
(br 107
(k 6 11 0x8b2ac1164fae4bd14ec12d5259dc8429d82304cd5c8a712616e969f1424899a8b5e85b0cd299ec334a68b5785e99a6f27d56f90bd4f58228d6ad1)
(k 7 10 0x235070cd838cd8fbe4244b57cab49d91f116af132bd27e8627cbd1231f2bdf2a712153890af60e504c12872115b458fb447c97a5a8bd0b53e52145c1d72242bd68b3c1dd5a5ac5dd0d4e2f4a10cd3bc7c3f857b246f318bb4fa9df250c90b0460c7da2c3)))
(br 77
(br 104
(k 6 8 0x12110a25d9624291a15aeb510a3fe1a8f8ff679863e55d46d29122aca77216bb048da464fc5f8ffadced4390825e433b5145c8894fbfe3ebb)
(br 124
(k 7 11 0x2bc919869d1aec11222fd3a2468fb5d82730635a99e65921305ae28721077afc6d1f61a5c2d596246c117b216ba14516564ad1f33ccb5c9862f49fc7d236bc5425c6f97a3627c90cc64609f4c94f2113eb530d318faec4884917b8fa4572998ad3e8d732d1646d1f61865a248f97e65ae56acd)
(br 134
(k 7 10 0x19eaf2ec5da445f8cf578afa2ca730d2e4fc4bd0d77210d79f97618c95da42e6be8b4bad417a8fa5d864fc9f5f88da3f516b94327f1f5db044bd2bb48cb16260b5cc33b8a4a731b6791f32c245022453ebf33d72cd)
(br 144
(k 7 13 0x17a6196ad701a4997faf4c632d162ed3e8d132609966193114e61c7d767709192986cf18256d255084fb066218c9f8fae431a7e4585ab5cf217a8513f5f997150fa9889f8faed3351067a2d961171525d862bc4fb04b50cf4595931a7ebd6b93f2468b27d7743)
(k 6 10 0x8aad4286ba8ab04cd0cd45b3ccb2461af1b48cb4923a8c756a48ca8c759a4ec91816ebeb59da7c91a2e2a304cd4553995892b3c284895a892a851f66afc919164ca4a2648ea2a895ab5e7ebd)))))
(br 70
(br 168
(k 6 9 0x26447d86304409831f6b844ad45fb05ff0d18666835afc4cb2dfe1826918291a645a89f66a25aebd0a7304b57f8b56bb4418d7e658cb668669831f14e68c8daef9)
(k 7 11 0x41c1ad4e458334ef1f7fb0c242b928ad13b890ae60e22aa293b90c7d4ebb0912bccd3d8cd1726698c6199a9f35866c7caf1fed10b99da63215dafc4fd6a66a3e3449c8a77c9a27b91845be62ad70f94cd6a66a3e102af3fe42cb05aa2d7228a7fa1a90a2d5e1a25b1235e9ec8b6b87722c68a1aff618bd08190abc5eb344551622a4bae4cd3fe56b565890c1c66c7c9099a57c8d7743))
(br 63
(br 161
(k 5 8 0xd11a253b0c3e5213446196a6896d3e45b5c3352145516cb)
(k 7 10 0x27e3ec3050b360ec711f61b4453d5e2f5fe2f4b5c7d86a717a6389dc355e0ef1f618c71130d23ef966afc33e1a23e997c88aa64a16387cc7c8aa2c8a9f299b1d6a112bd434f966b2c2857e28499578990c63bbe42661a7ca7c50b1cd160844b045fabc4c9129f1825259aa15e89e9a29f33486891cf49fafd7a9911f86915458519ec8b9fa2468b256ad7))
(k 6 8 0x95abc92839a7e3e90b0c4a5826696a0f645af62a27c4fcec8b90b5c668cd8f85aaf62a30c264ad45abe42cb))))))
(br 100
(br 98
(k 7 10 0x44c30da230e071f14a32e62a5a831705fa568d578bf518c34e8a517ea30c35063e9d2464bd278ba56af15e2358703368c32fc4ad4e8b90361abc4e91753aed0213ad714e47996bb21a0a59aa3497c369e1b656057308f2cb56abd1715)
(br 154
(br 107
(k 6 11 0xaf368aea063d94e7f4ec8431a062ac9eabd1621aa52758f1514615e53a6e91be4c628cc33b8bf2bc91a8e060ef4b63b0427ea3689162bd8e1ac51a0ccb22e06b5)
(br 97
(k 6 11 0x2fc29cbe5797ecb1971315ba084bd6da281c7c838f965ad4559762ae6e45d0da5b042eda22d43f92e9d6597e2eccb538519dca140e6f21116a591731d4e18c2256a5695e8b6591740d7f15)
(k 7 11 0x52cd131c5d94b5ab2c5a94b63890a9d767d23e18290a2aa744d8e31cbb1173698f152268f89da9e4231e2a9d21a21a7731d4e99a2ec15f88bd7c8a8bf17f21afa743191a93abeb565a944548ac4c4e98290aed4e3051523f2122a90c4c8f8f94e8819f2594695b455f87cad43688d5447945c542268b56e4211346c85f35f10322d458ad0596af)))
(br 147
(k 7 10 0x7cc4d1f1f2a734447caf53b0cb4857e2e9d98b2c3b8c1539210ee13b2157a9c53b4576242f9345ae14a9884e96a9740c5c2d54ad165cf42ed4e29c2d67a56a42cb35d1623c57986a706517214d5f3d45b5df315)
(br 70
(br 175
(k 7 10 0x13b8191586abc869a229e2e818d745b0c207151872130481b34d61f290abccd3dafc29caf8b9174356a3fca688b9eb0c5393b4bad440c8ba693d7cabe42cb1a213d57c85964c49da3e98c857e2d47cc541de8a4be9a4ecaf9ec854ebb)
(k 7 10 0x454484ee14257d2e2e45d2145516c3048517155795b21b693e4958c645c556acb0de1dd5e478b9294af6585cad5a222f152d52153aec17e25ca565c5e7a1fe57afcc31315f94ebb90866afcaf35c53996334af5f9ae23ebf35e066d1174794e2e4cd5f9866ba0417261cbcff24250abd966ba2e2b51))
(k 7 11 0x17663a9c3467a29c52b2e1ab522e639aecd0568daaf2d5966b88b21aa7116ad63c54579157f87b22d9a29d864848187b63917156b91518657c859645d5d0bf8bb342947d186ada6c84346428bcf423ebf32c31b5df2142cd0daad8184bd5ecb242d7458cd262ad63c56a27f)))))
(br 145
(br 95
(br 98
(k 6 8 0x3451b512b298d766a0d763a6481cce3ac1142468a745d2240cf2276af1259da9492b5df228ca50a35ea453315)
(br 77
(br 129
(k 6 10 0x284c1454d111e50ad44e982244a3484c14c8bd16f35aba8f2851f5ac7428246c7c57e7aa13791f2856acd13a4cd9a235824f48eb05321bc5712c4b98d6a4f5a2d7)
(k 7 10 0x2842363f1527450a3ecd08535e4266a544e92e2bd1f5d8af286ba2bc4693aa18a8af66be46096a6682651ac13349ead50a2d4cd50a7c8f8b55452142b4435ca19088925d6a1471f22e4f5f29d8a93f27e8eccd251f244ad4449727cc5d9abd))
(br 154
(k 7 12 0xbd5a9ec398feab2ec908a18ac4c908a3494a7206992d63a899252063053f33242d113e81ad676a50a15a8a3234a160868b04d60c1a4a1452463469a576ff11748832a648d9087b5a9820634cc543e4f6b54787cad43c9327cc542551ac18f88d07f8eaad42af16a264b53454634440d3268a8c4f95752e06b5358d1454509a2c11a2638895ead4f645556d7)
(k 7 10 0x31cbd18e476067ca947ca0647e3aaf1f263844ad57ad70f93d8bd3e556cd0d133440cd6b5b48d73364a988bb0b998d364245d031324f5732122f490a135e7af98a93d1f2528bb5cc545d9833106b5d88faed3e5e88faeda2ff0519ae067c9a2d7103408892e53e2e57a45cb57cb36a28d))))
(br 107
(br 85
(k 5 8 0x3e4668a32758a9f16248846a7c92cfd3a3e47ca3414d1a4dcfd9a11e895aaf43b89d4558ac7)
(br 77
(k 7 9 0xf92c440cf95793ac50994f9157c86f266062948d68b04a094e3052168891274999a2c11127cb351a09f9eccc40cde9d13f44a6692b3542bd08dc7515a4a7e47c856883cc54cd4f91d4d52518246a7a9f037cf56944af492b4606b5)
(k 7 12 0x206af13e6392113ef931d5e0ca2e67a9f5a89f6896c818c115f52e06b54f9ac6098a26ad15a84a93e5091ac13143586b4fad413ec14688d5ab467616a35c0c5a86793ec14698ad18da8c5e98e15e4fcf58218eaf13e57af68209957af4c79284fb044baf4c75384d5828d6893540c5393d4f93244af432935839154d512c70a39ab456a7b)))
(br 99
(k 6 8 0x7f29c23d5e6891d2f43dabd4eb503fe2a8ba183193e44d5a8b07f89aae6aa10a58995e12b2b62b133fc8ac7542c5)
(br 103
(k 6 11 0x60b142f50309b6097626d172146ae4518cd458c133536a112b8a89b2bc45936a166c94106af3353e27c22c8383c0d72b52260ef135d844c9b46aee4222641a7c89a8c89a6d82295273fc4fc4d6ad1)
(k 7 11 0x41d1f20eb91fed123e24521a1a9ca08455731f8b87cc7c60af54e3fda29b14e22ab93058aab13e31415f1390ae4ee2e51e2448aa2e81a42b92723fd138a91760b153623eb906b26e72ff12a9089b1ad8313688910d18fa748b889a1489abdf23fd135ec5429b5f898afa1c854e8d1a2344b935840d1ab91727fb451e3445ca34bd53837af43ea7c81a3c4f97b431a25e8c62bab94fc7d36b5)))))
(br 155
(br 95
(br 98
(k 5 8 0xc740c639a2819f29d035c9baec7e6a3fd354c61a2163ac1)
(br 154
(k 7 12 0x11d23a1a33b8fa749f9f24fc61be63e8e91fa28186b630df31fa8ad47f95d8995d8e89f2d6ae9a27740e3ec107b20c619aea3ad8c335c91558b51f2a39d8b534435c4c5473b3d8d65586327d36994286897a1aebd4cd6c18cf9538f95a8529dda33b4b87ccee0721)
(k 7 10 0x16a66c946099aa2c7c668c33353e81c6c2e4358f6a59d9ff210b58686896a6323a5aa7e424750d267214fd2e17b1d4943e63e9f66886c6c52c86069b20640dae334c798a3e2b46bcf64214d81a448f97ab5089506065eb364a14a6b9fe1eda2c10f99dad440e762d58618eb56b99a7f09f345825a8893e4b966a6e1b51)))
(br 90
(k 7 12 0x1f29f0d64dc0c136f98f89b81ae46689399a934088998666a853e24c9f22c3e435c850d49a35721f53d0a541c3415d3ecd53d8991386a4cbd68b3c24acd25313a191d19e2b4bd30c4e6ac709b49da2819278989b49e421a31f2f45a54b03928b4a6c4ee365e95927d3f8fd461a4fc9d93f5ec9e3a0a12f63a9923f510a12069b4cc866ad7)
(br 85
(k 6 9 0x434bd6099a7723e314ff0312726cde62881a74c19aa7c628c5242bd4e823a6d25e7e7caf59ad71862b4a1899ae40ccd1139aa9cfe18313206a535d8ac7)
(k 7 12 0xb907cc8536bd07b23a9b5eb349e9f28197a0f73d4f88eaf48ea7d36c10a323a13e5ea6eae26e4251a6582494435722bb1d5ea2d9acf1f25e8c5868772b467a6e4247c45c85034e9274750d2973513e81a6d8266b0c35913458cd9290da8860c4d254758a11d44cd695b0445c866ac7))))
(br 160
(br 90
(br 124
(k 7 10 0xcd08f0d643c7d72334af08f22e8e876597e8d226819452ee4a28665cbc3351a234cd5cc7e2a1864bc49c7d73151264bc5cc7cdebb1122fccb5cb361a9b14e13f4323c43c7d7261c9c618aec7e2629e4f35)
(br 138
(k 7 13 0x9b50c7417ec335d139a8bd93a444bd3549d16287036b91740c9f13e50cd57e7912f47517435162457a4d58e2344f91f5ea6c8e923355fa645f9ae458bf32e2e12744d1f9a86f8bb2c669864d9139aafc49e929a9274d5162ae7ed75e93526abf08b9ab5e0625f434d58e8915e65a3e0da40a360640cafcbc438b71f206978544b69f8fa6e1ab9)
(br 131
(k 5 8 0x9fa06344b993aa3254d426cb949e06176b949da29ad1440d36197031aebd93a6b1d)
(k 7 11 0x2ed971719a5f9aebd043c5d76d124a214cd3fa6ac70d746c47e6b1d5e831b5c4f8c6b9868a2b2cb98b865a3eb9688bf10368b5c245965c9fea2c5c8b8d781a571d206256bf206d74486d2068d5cc36d29722611b1f5c90d1724bc7d366391d2e4cd23a12f1d508b98f87f2b29ac0e1a9b5f88183da063f0d09a9ed7e28c5f9467b22cab448974dc75af3f))))
(br 95
(br 102
(k 6 9 0x2ac6390244a8447d15818ff8b9f206d8bae4f9a8a3427c954a48f9862f51f8bbe52230d1240c275131726646986bd27d4223ea3c5c8a9f247e7e2bd1f8b9bd729b)
(k 7 11 0x95a2eb93e4c506da8a6a62c74344f938a347c903206f94d861c7c8197cf99a907264f962a7440d3a23ebb5c91740cbb1f29d468818a791ab98697b2521a4c97a1fe8d5cc7ea21e42453e6397a9923ef96287ca841853a8915e47cda274af30a6428c368c6af4c93a475427920640cb1d262e56e3e31e267ca466b15))
(k 7 10 0xc563c4c3e596af0f95198ed729a86ae432cd7469362e463b2e8a910bb8f85ec7dae1b4bd31d961969923ef962a74659722e60631462b5d1631489a0e8fb0c5097228d8ad74f8a122449dae912e57a132c563c543b97a6386f7c8bd31cf96b85ed1c5e9f29317a36a6d72cd)))
(br 90
(br 154
(k 7 12 0x15ec7142c320618e4fc4cd64742858e4fc4d06cf22641d7613e2947d27d071367b445e98ea72524759e44d1a21b3b23a86a269310d418d70327aa152848af41ecb27ca355e3e444af50313e67a8586bf22e8ea0e07f488fb492f62a0fa1fd22bd41e4e41c0c62ca453244c5489be51a30c2662a91226f93442663b0367b2c44c4193a38c75320c267c752744a5227ca4a262ad7)
(br 147
(k 6 11 0xd6a50ba529437fc5416d2e8165c5c45d2519f1d1321228f1fcff44c559645416c7147c7455cfdaebd20e22acf47be44791341d766b91741d96d1)
(k 7 10 0x45c5662b2f2b26bc949ea1b2907cc565e434f945e4a1870d9487cc54acc946b8bf32cd74c863a846baf4cb44c76a27f065cae2e4ac35e5f49869470cb7c8f9a8cbe2a3444ed4a66a2440dae9910d45d5e435176588314a679ae06b90bf32cafa2be64a4f54529513436528d)))
(br 98
(k 6 9 0x18e81ab51d1768d0a53c83ba953230caf7ca7430d32294c37c9766384688d40be4959e55e4ec819e45ea65231511544d179a81de1a99988aca84792762465699da435c913ba663ac1)
(k 7 11 0xc723ac1022607338ea4a8bb348ba3a3e53a22430a6432a447915e3f92263a862a15e3ba64156529fe1a650d6294af869e48b94f2bcff44e1a564998e93aa160cd43e4e227d1726a51656af8a89f0ff95ccc50c5c1ad224a54ad16085ea07250719ea4a94c5d9a1aebc9ac8baf27cc9489cc44a4f9898f98acd53a8d)))))))))
(br 129
(br 95
(br 102
(br 105
(k 6 10 0x2d41bcc33bc7c9f8de48c50a46815a840cad870710e4f8894987ca058611a9b2f4870da932049f5acdc1ad1f378f947d374089f0d68fa6e4717)
(br 133
(k 6 9 0x10661cbc2aca38bd9c8e8d733e4b4f2668f93318e6f18eb510ec397a7e129529f32f06b52ccd3f8bd5445e7a2d4c34fd330b3306b35d9484aeb264acc2066636a964b37)
(br 77
(k 7 12 0x4dc4890252cf4081578e76d91ae41ac7312d023fb24a7a3e23f410af46ccdae4fc90a4a9495791cce0e224a7be4a7b24948917c91b2829d449294bd3364db4998f98f95e47d761e42ec7f91d24f99ed7e2e1f29d234509127c8b364d466e6f15e3e63635d17a090711b44b5e4629489166791127ca349093e49ae6beb50873fa3e47ca31927f8ba0e159449f264d466ec3)
(k 7 11 0x15679122f9324508ab434f2294bd20512295f22666b2b4a164984166ab32d42284f2245417c8a5196a12751220e5990325649bc8b82f53a6b2ccab9bb0c17b1744865224711ac8f7c828d12811b41fca392acd921932519658d4f5dc5c6491f46df341379171e4b594952a2435966c9618839af250d7170e61fcd6f909335976c90d6284af659766f23657ad49b86b8b8cf1fc959ae9264b0ebe8d))))
(br 90
(br 107
(k 7 11 0x48d254ec2e64a0feb313a57982831154e8a3609ae773502acf51d27a4ce3a750f24ec94d633c5b12e3049d519ae762cc8aa7a6b8dc64294fe4b937599211835d266a7a6f6941c2ca088908a9ae76c12466a1628c9136d15d5a69eababf1d0d615c6b9ea464607f9ea844662a90ced4a48c5793a8dc549aa7ac12164853a8d848cf5833713252c7c15c878dcfeb29b)
(br 142
(k 7 10 0x256a19acbc85a331f31c26cde4fc9fb4d1940852d431530460ae66a29eb3c2c07f50c2ed3551294ced31952c5c5267a4ecc16797209e9ace657d2c57cee32122830d65da3c485692e4af95a4da60b6ace93631665cd7c5a521328b39ed5c919699dd553707)
(br 97
(k 6 9 0x22b354dc9a94b17089378891fd0725d4a2cc9bbe66a46d1934c2e65f0b1667ccd5034521626d0b4b8f92cccf11ba0a5e3e58c9d2171b17a4eb4e6f59)
(k 7 11 0x8ca163fcdc2750d9ba5caf84ba763213b198ac1c4560e13685a5c2cd5ac72aab39671703f965961bd3634d1926d27070a34e91a2055b1fa2abc4b885a5e5e3e49ea1ac1182a334c35a5e6e4f49ac560e495414f41a715359773542c69abb372160c6a0c566a456321b5a687a7885a333d1350af31a063285ab447a3e47d2e0c6bb42e7e0a536a1c978d95e8d09b264da0d64991ead40b4e8ab9))))
(br 96
(br 104
(k 6 10 0x4f494c342c8d613646cee1ab92169089d276a58c93b277298691b2768d8d71942cab9464894a9b9eb5c8b9378589d90bd4a4848b146b95162c8cf22649527418aa524eae9baa93b1af334ae331d)
(br 76
(k 7 11 0x46cd41ae6f3d26b0d15d9ba0e2762a4dd079e92f14a48cde1b3b035d751a18a6b42d3a2368d11b2666babc643394648a6d0b9e8c526d291373542c1ae4690cee1ad711747e6a4653a45c69c867af5091858a5244d76284da85a61366998a791a64da86462ecaba6c1375dabb145c936d3aa95723e6bccc95d46331d)
(k 6 8 0x31c908c78e9378cbd453c83858d64db5c41d4a4650b5c9197a93b42c5193e6b6b9849ea6a0de9b6b8574da4ecd42ed0b3e4df3d7a855cd41dd764da9462891858c51129baa9a64d5338c9be3b17)))
(br 138
(k 7 14 0x12f47d920b307192c7379072bf2f0c94d51a56c7d320bb26d0279102f92643169e8fb262e133079dabc8c8465264da046d4c847e9e9b8b86d10d2450226c90a351936a657610747cda99081a2c5da6b9050a6c9140949528bb34d7209b2ecd38b9e463a24de196af0cb57cd45da6cc529e659365cb4d331d12662836902a38d8a794f999bd364cd1b63b5c25e3e0ff4f8ba0e41c9ac5da6c3)
(br 144
(k 7 14 0x45d0715199bd53b0b9a893a1eb1f41d3246d1d0a8ccd3d4d4f24ebd62e2e459a469b68d5c8ba449590b489334dc8389d7ccd48bc65ea474bd2751b42daec72ce142f917ab3928976185e9226bd35458f897c942ab357accc8cb0e0e11af547491af465a46918babc8390747d321f2b920f1d8b895a6b1f4dd86d3)
(br 78
(br 168
(k 7 13 0x1bc83b0c638b318e6bc8c408d707378b341d8627e838a326e471d689e435da2618c335e8250a245790761935495ae1af3f197070776294a23c771c55e6bc8e3a9904c9871f9abe430e3e8b8d792b24137178e9ea09f21eae4bb0da63e44acc24c9b48fa2ea3246839073697b33578f52669bb5d8f19)
(k 6 11 0x20f297a90b3154a2ae8bb45375526a4dd0418b67132978f864a6b418b89ad060eaf0aac95174de162649bbe58ac72829b84babe3e266a531caf83c642248bbe457c1cde20ef52bd3241d86d3))
(k 6 8 0x8ec1c8dc7c2b4c58ba365450b20ec58eb1c41d174791741d8a12b0711a41d366d8fabc9b8ac9b44c9871d83830d5a6b3162e0ad9b9e48d112264c34b92b83d063ed3)))))))
(br 107
(br 90
(br 102
(k 7 13 0x17264c9457c541127f598af9d91d4ecf627e8aa0e649fc8923acf4591565d0c5789ec8caf6589f59835a94b333d0723a894586796d37055576372351c9c27a895995f0b0b1918919489ba46b13c88f2467f0da8d9166f4487f0f637abc8aa2d929b)
(br 81
(k 7 11 0x27ed11a32323e92a2ac908148e2a304d6264c12e67a1fcca22b3b22a8b448c14dcd411db996c2dacc97a0827c7f9ec6e6e1ac164811735d3467b1b91c9c9a89ca4667d3c47d83350814ce8e2bc4ed3e762bc9d9ac56da13a8f1669983e8bab914f91a6ac135a7c998b3a3abc599a248d2193a9ecf9e9334d49da6667da63b19)
(br 88
(k 7 11 0x48e3250a7c8e91d9391d4e5158ca168f071a5a7627a9f12ecf24a19ea3964639dabe3213d8c8a3da4caaf85a0c4662a679199194b0c7230f646465408da31a0d5ecb17a8e89713f689595e9fc1c6b251d2336abc964649fb448aa7e60d64a513a4fc796882c9ecfe12c63578c14fc8e7a9b)
(br 67
(k 6 9 0x86da53d1364867a1164ed062b4320e2251a5c92141d154fe7a4859f350893fa9e8f99f0b099a77155a42e53e67d2eda0c14da2c8f08b46d72565829f1478daae4bb3e7b19)
(br 60
(k 7 12 0x27d073451913e5784b3fa6c345154688ad0d0bae92316657c2e1a33c7f133b4c643f91e1834f5799f0b8ed2c08ca16cf5086f1fd4a8b618469bc266322951acf142529fd6619e8b1163dacc832755e1163d87b5993a1547d274d7270b645891c9cd68d13a1ec5b20d9e304d7194f86b2748f2bc7f27c3f92337b45373d)
(k 7 12 0x20c3fa74324fe20e8ca859e8b0fe8f91967a5c459725653b8ca7c474de4f8d1324fe9b07f33d161bc65a171f23268b3d2e4653e12d3b4d837a94990a54582357a893453a8f13229699678893facc3055f45844a2cd147891344993fa6c6882cd3222d12609a26faf99e972364e932294484818cc6d7226c5ccd44cab252c652760a7e7a6b))))))
(br 100
(k 7 11 0xd1599fc52c543fa74519332c428483a79338c9191074f45a8e2a45c32d74a69627d1370d041c94f61f4774da7642af0b110b5993721136a38f89330c90a6c49e42b337849c8422d1aa32c55ec10999bc338feb14d83fa2d4613651c7c9ba529282dc7e826f2428b92349d1fa08afa6c57e7ef541e4a7f5991b28220e4a7b24b0b1435cc83329ea8b1164847c9833337a6d5ecd)
(br 140
(br 96
(k 7 11 0x16c16d3f331a24ed338e93309f2da66f93467a790cf27cb647c52a7e662cc9f3698e870fa528af13eb90d667a967a264aca857a5644d9ac418d14bc7c9f4ec84679324bac408ba7a0c4d4aa52a353e2648d13d5368e8357868af69b25230cd1a6c6e3e1068b11636a643e942c311a11b3b41b459ea3)
(k 6 8 0x8124d724ec843688312e9990ac433d4209d8ab14cf41a8ca697a2f642294bd2c4a18a8a34e420d3e20d5f2116251c553ac7))
(br 145
(k 7 10 0x19eb346c629ec62a6c4f5229992790893c8562cb0b38d84ea4e629e4b165b1c31852d3e6b999a21e49398a9515e67a8d422bc8b9a2b32662ccfa33d322762db3da2a3468d10d68d146a14db0465889598895e83e9ec4f87d3fb2e4e1fc5793e7d0af2be7f9e9bd363e4379464fb04b919e504de0d69f33d4645d253facc518cb3f89b99abd1acd)
(k 5 8 0x11b0a3a6a5247c9528e6a46d0b9e84fbd49b90b048ba7649e36858bd0de4fb045a56337acd36cd)))))
(br 99
(br 101
(k 6 9 0x58c642b4f258ad4d32466995e2bd6209d3f95eb597c744863269bd42bd6a48632484a79e42bc8f5aac64615f212c5a72724e49d5624e790839fd2750abd6acd)
(br 89
(k 7 10 0x4bd6a23b212d45aa764ea5091c9d4225656c9d921272b24e52e0e7b15a93a1d6aaf13a49c7f5590b49d6a3050b49c5a9fd9224e9d12a4e9acaf0ad4756acf8cb0c24b2745e324d592f524e48c42cde504ff375088389395a8443a1646e4e895a89386f85cbc49d26af15e97a0e9b925939fd92cd)
(br 131
(k 7 12 0x2f4a2ab452d6a48551344c591867d2d21315a71d121568a12d462aae3aa508f3d8ab62abc2ee5e908ab34cd62ada2c30ab34cf22741fcf2ad314d3a29821e4d118655a8450b4e42f50fe2256a6485446b3faad42cd)
(k 7 9 0x6f2bccf29e9795e242d367ab45595ec50cd16aaf6784ed2cc113a60c647c983210ada8b366e830f94ea2a23b4b22a7cb34d15a8669a2b518616acf93b4e561a70b13a5ab0c2a29d8c8d385bd450b366e8f))))
(br 103
(br 105
(k 7 10 0x21c4b95f470b162866a84668c390d1d72484cd569dc5c8cd569275aa3c30d82494c3488579ea61ab49aa8eb99085157248e3a992d5622b424d6ab966c7c588244fa4cabc3d932b55c8c12bc8b2d44d51616a8b95b0d422425a98657cac1265f23e4e91aed5b07)
(br 90
(k 7 11 0x25caf0b98a88b4ae3a8f13542d0eb325e15f2f8aa3acb14590a4a0f2af2e66a0f257973358ec1c47ccb4b890cd60e1a26b2cc9e8f229490a3a9ea451657b2e4f2311b2ceafa29454752e2423051b2350eb91664bb0c5c9662b53d65abe8e23a45a3c8e91b2be7ab327a4751621d5ecb9393d474c113d529728ea2c439724ed4b5994b65abe0f19)
(k 7 11 0x93b2c529ea455215ca3495a0e22d0612790946a15994f2c596af23e22cbb839a2c124e10745ae45464ab346b345c92e30cf22e4c38a879041ae50e32d626d166a314720e7aa4e6f46907928cb2b493a858721578d11461471d4c890946a1619a31f08b5c98668c1d8319)))
(br 87
(br 131
(br 105
(k 6 10 0x21c32d32588c345c4a9634124b4b48d141e4fe21cb136c5465856d151da590e28a6d58ad495a960b165d14f5a3c8426d5a205961371728a7d102b55c861d1cb5129a39fd42cd)
(k 7 11 0x1334b890ae5571922a9099ac90b360a4210246a6d9b230b35a8b33159251d338cb0c4e96a13b3516a90c9d9227ab52ec50a763226a64a33151235dc849389ec9cfeb516a24f21919455663249d929d3c890c64c912393ad5621722e6a22d53393c8d9acb))
(br 143
(k 7 11 0x16266b2c2cc66be596b50cd4d8cd6188728d2113641b35664544bd148aa8aaaa1cb114549ebf2165b245a9453052a2d5625191732c25c9d59996c390c643052a26d62668b133597230910b94bd15214a9454541b5218aae451e2a91b2d622e4a0a2f1522e32c9b5ac8d9ad3)
(br 139
(k 7 12 0x9712316266b4e9e9b192246bbb3acc1dc31592ad34ece48459e473d93891c85ea18af92944e9b469a46910aeb5a7893a9eb51764eb244f56a4ea431924ea7b4d0e324a7c8c648b58ca46a5588b513d93a9f231233e4fa50b4d9acb)
(k 6 10 0xc534c4644899a5ab4e568f0da51a4211b2191921335920af2b5aacc3c9214654a4848cad490b25660f52b666ae87d22d339ec8427a7d286425aac49088d286665ab3646cb))))
(br 131
(br 105
(k 6 10 0x8f9965cd15150cb2e63b17090a563ec30915d827ac348ab42ee3a8fae68a30c408da43ae62a204368c3409e443ae56a08151d86ad24ab910248c8ad1c815cad59a8f)
(k 7 11 0x50c8499c6423eb35592f2331f4da5c2449f50992cd12f335160a0a6b5735a2d3e12155916b326d2eb523e2326b8e8458d72f9388d13d3fa6c99c9d9acb0cd121335729f5a9922d4909216696a9f918c50c30f236ae62a5a99a8f55826b1fb9d151511d93a6ab52422e62ac923a2cc9b608c1a892726e4323090d0d722d51e4544a9634524f218fc652ebb))
(k 6 9 0x59ad452d6660cd45aa948c83b8d6b98f9234d91948d66bb136d329e2c4275eb218c853d1a4f64f23668919127cb35a6cb)))))))
(br 138
(br 99
(br 101
(br 105
(k 4 6 0x45d32588992c64eaf17ea7a969196b52e4eff)
(br 147
(k 7 11 0x9121c7db34d2a112e5a90e22e973ecb566a2443a644c8cd19a694654215a872c452512cd0cd509a5f619a892656a29e8ca8443a660a8b232488ad4c891265562b41a692cd50abc53d23508ab48cfb4485890eb510f054c892c86329d)
(k 7 13 0xff1327ccbc2bcc23fd2f226aba08d7112ff2c423e2e3fd4f4596a2928b15eb53fb342e88966986461fd4f45cff7dd0c898af1129d5f8ff14b44a8ea7c4c225febf7dcd45891311658c8d4202be9ef930a847fa660a0b16bd3cff7db1422c872be26112bd2429d6b825ea190da44c9849abedff19)))
(br 80
(br 125
(br 147
(k 6 11 0x1fc6b9a9f2ad3347c8871223495c25cd26b0d67f5695112264cd464d753a15140a7e571ac9f9fd9b732b2568cd34d128caf4348c12457a8e8154d2891ac459fd9b49)
(k 7 11 0x11b4cc3051b8999a53c2751f1929ec51fc55afdaf47062d3d4635d622569ac757e27222e927f66c5c48c91b14678ff358987f194892fdae116cf2726496fa49fd9b3f19a4cda64c87f0ad98b4d929ca322fd39045d2e27199a8c3182a312228d834f09ac4cfe69a249a8b128e47192366998248afc3fb3692ff))
(br 140
(k 7 11 0x25e83a9e0de35a764ec3135c0bfc45a36d729ea08459bc45a5683116a59ad8713057cd55a3fc5b5af330a79ad3c5186b28d124591e43b0d3a6915aa50a79786b838a72ce4e2cc8da9dfe14b4b24699a4eab1fea7c6dae55d4352c9aa924beb2b524ea3a5ec35044e8c24d48b2ad1b0d72b53d3e267d)
(br 105
(k 4 5 0xc310f2b0ff3591d3fd63070998e8a4c6dfebf)
(br 98
(k 5 9 0x22e265888b23cad51c8c122bd1f29da78f956a0e272a4a44af95c143fe669593235df2bf)
(br 147
(k 6 11 0x1490b323df29d0b144ccd459138d8cd558ab0ad89a9ef94ed04518a79a46b9547f4e8449bc4ea04711fd9ac91ae2b456aae8622445ab626051a754e8b2ae9f2329e0af599a65629ecd649f305)
(k 7 11 0xad13b07a59ac33592184cfa5a2c44e9e5693183aac66cac44cff3597e679132fc53a0e6ba264391351a2ca08c344cffa59acc73519e2cc3eb5d0e47464bfc9ac4cd6246d7193070d63254b4590755d0d9a1ad1b19a89aad7e7f))))))
(br 94
(br 95
(k 5 8 0x1263da3d32af1195886113afb44b5ccd11e1f6899a8fb1fe89a658a91)
(k 7 11 0x2ad3b272828296a7d1f68296a579fe7109aa4efb89a2489889619fe30cff08b418af22d6b133ec645a5f6699133fe321c60a264c22acfb0e30548ab4232a34c8ab22c69bfc8c95669abd621171341c8314644cff41bed22c50fe2acfb38905628628f9939bc4fbec31562ab2d69e838ab14e5894138bec49d6266ad51210a24c973eb0424e9abee26891f63ecbe9289f24cfa47ac632d7))
(br 87
(br 95
(k 5 8 0x13b1905ad2d1b40922f91333350d5288f568d718c7f4eb24256d323a7b4791959a1a99)
(k 7 12 0x23c9120a69a6489906868d310d20507669fd1ec9083ac5566989128c22e2695a32b141b1458851a64b123c5252b349f2c582893a32b15a89594699256b16988f50c9d2b44ad630d64a9c24e998281f526c110e995a90d33412766a3cfead64acc315623344756266c9d6a25ec549ca7be60a23655ac6322c50d14acd0833fa7592d7))
(br 73
(k 7 12 0xb12449989a0f0534c1f3278291921ac952862c1419ec122cfb19326260459f6968dc65fea70b541466b2467c662621ca508964b364e41425cb53e93b197facc31453df327828c12763214b0d112cd27592d70892645258a918e8c546626132c534c9aa4b197f925157336b99abf)
(k 7 11 0x20e939273ec4c5a94d8ca947da0a8cbfc4fe264764e465feb30519273fd62654adf68cb1452922464c534d4626a314d399bfdf6bf0a3448fb3884b3ecfe4764e2c460a374d8c919146bf62b5c2d54a116b58998a46443ad47f94ac95988914f1916305166c920e64a3244ad5ae29c2cdfe6b84eacd0d529844c9922763262a8d7f57))))))
(br 105
(br 139
(br 94
(k 6 8 0x19ab923e28df6ff1f6659362848966a7c5c8b133536af08d22666474cd12eb926866bec66a3a2e499226629b9f8265373147444b34febf)
(br 101
(k 5 8 0x19abf2561b69eaf04ed2dfe8b1310f236d3d361e4b1578a2d2dfe15a792845d8ada2a259a9f)
(k 7 12 0x9f176a71febf1074b8b5a8c7f5384852e3f84b94e3fc74358fecda4a057e26c61a9c5abec306628eafccd4fa845c9454ccf25885196266d3d3626e0e1462d4b19598ca7aed4e53d474ac3fc8c8d9769592b1fee6815fabc2ec66a6d72146172ad28d9a9b5794e1637db0caf1329b334a6a8ab95f85faec9b4ac7fbed3f1f)))
(br 131
(k 6 9 0xb91fe4ad9ea132c2fe662fe6a4c44597265c9c7f95e18d7f339091f1264db3c61afc5c99a5aa3c2e642b496aaf958af334668b5224994dafc36846abc9790ae67ebd)
(br 127
(k 6 8 0x12705cbecbf22d2f0d196628fb23e7dafd2e3ec1f4a11769990b2e4e9f15e4783ee668f45a7e11e6b142569194fbeccb9389f2fc518a4a24b9998b99fbed2ebd)
(k 7 13 0x4ac66972fb05ac16562e5f6870bf3ed7a29c4194ea113b242a15c8b92849b29d5e15eb966be45091e4baf657470bf5c8c30c62c52195ae54e30c1fd12cd0a333ae4669733f172cf0bf4c9215cabc242b967866986892641ac63186664fcda2769930e42b95fa5d7a32ccd17ec317661a9d3f1f0c5334bd95890a8490a65962e42e4b595a3d9e25620b2b57be54f27))))
(br 93
(br 139
(br 95
(k 7 11 0x62d9c649357f8fb8ed44628b9316ce48cc92e6a357172173514fc66cce82334206622066b637d824436ae66a99982ff292a0b36471f06da885284493351488795ccd49b4fb2c3c92148d1a294c948cda23c47cde8d123351f2c521a62825c8e3e9b40831c8d66af)
(br 125
(k 6 10 0x9ebfcc5022dff4b49e7aa709b4f85251a60a8cb17f99abd1357f8a723c4888d439623ca7e4ecb27e5899b1f)
(k 7 10 0x47c7f97a3fccd166b98f8ff658a72ccbd021e6a93a2dfecba5ad42c55e0d648686a717259d5eb315ecb938a713dadacc58c7c52cf29096acb7f8ad11f56a3c9b1fe8f88d57acc4f95e4bb2d9b2320e2ae91bfd6612e47ae4b324291a9e3e18a8f08166a6ca5a9c3c89b66acd5e246a5bfc3e4a7a2c6d2769658836d74973cabd96c9)))
(br 131
(br 94
(k 5 8 0x1ac4fd2123c14a5ad424e7fa643fe7e89828c30faff8ca5c5398aab)
(k 7 11 0x32c4b99e52ca5d344bcbd5e1725694f4b25dff1915e1269733c238faaf5c94e4cd970518a5c843ae56a16b4b12f571ac30d332d572798c8a71fe5cccc5cad57e232cb07d47e321f48d82ae492a66bf90a7c1b457c85322654948455e6a49643194687f9622aeff2bd321b573414b8908da9929d922969fc957e2251f19b2725f210c9af8bfab8a52e697351366694a438a54c97225ccd64cfd6ab3))
(br 147
(br 89
(k 7 11 0x1f682a251904ccf51a5a82d50f3f8293d6493d27745526324fc9e99b497dbfc5c9258ca0a33452a649ea32b95ab3c3351a1f5412b4f21f27907992c86322643fa8af90b9539192b53321828304299e51a66cf592af)
(k 7 10 0xc957a9c649fe25d9ecb23e7d88cc7e423ed8a4854e20a2349d8cc85969f08f47d6a5788f62840a3d1f11eaf5686314a9f01bd0e8d8c86d2759282abd4ef92262451e7d98a1329f2d44c92e5ab3d961f68283ec86329920a2427d8cb042ea254ebd))
(br 127
(br 89
(k 6 10 0x16b3b2825f96b2f16a829f73f0de5a890a6a6f8c810d42a368299232b55fd5c7d87d9515ad8e3e504a0c645aafc0fa8d2e4cda088cc856b1faba5c11323464c92beb525e762c66f25e5ea7)
(k 7 12 0x29c11b4bb3aaecb1925f9f626c47ea2bf4b85fabd4e2971316a64a9c52d575a992cb196fb45c34629056585a9321325ac7d73355f905232b50a0a3335ab90d4d56abf3ed0e4d5193ec47e1a8c85ad5e6abf4b862a32bf234fb09d4c8bf3ed22cb53a7c4b89713e319128d2d54ebd))
(br 143
(k 7 11 0xcb13eb92cc65966cf16a4c8b9172b508d5ca653e26466ad566bf17e23c4fdf6cf135b193b3185cd04fb9fafdf2464409195aafc2e66afb4f8a0823683574c96abf3ed66871415f87dafc3ed7e5c9b45c8b51f6cd5f98df215ead5e8bf4f8cd20aa0abd669708d09d3486d2455e637c844882a252e30caf4696a635e8619574ea368d3ecb94f84b99221d6a44d1a8915e484909b48d5cc6566a7)
(k 7 10 0x3142e50b5714eaf16357862a1a92abe7e32c4698a86abcc6f926290a1a498f908d4c97335435969f0b54385aa1d0a57acc10eb55989921a59ad57e24cbd7d9052d4232875a88ca1d32bf17e65a5e5ecf))))))
(br 102
(br 147
(br 107
(k 7 11 0x50457942b511a23e32cfe895ad245092e459567d96a4cc2cd2f41156fb15e0494bacd12b5a4af464a4a27c8b2e4c95ac842ac9f459462ccfe156b910245b255e2257a27c7da2d9628cfb2d4ab3243ecfea113e3ed4689a4c5c25d7a1463da355e1465e8895995f418289eabc44acd9255849a8df6f9)
(k 7 9 0x64abc4597a4fa84102b57c88b24224caf7cad572cf03ed2e895e844a5d420fec9578a49f212646abd72b567acc292fb5982f54349478b34b8524ab8bc8d054f88ba4227c2d5667fa4a841b62e90ae55ecb))
(br 77
(br 107
(k 7 10 0x8da7c8b2465063e8dacc9988b64c843c9121667913e59a264622d927dc34458bd2be66f90a117ebd3f8575245aaf6363e458e723c9f323266c957c5c3c8b5449f22f48b28eacad60a2845096a4ccb53cabc9c8469f433ad512bd15ef99181c55eb515e8b648931127caf5f73f)
(k 7 13 0x41c48e2eaf092ae57a95a428688d95eb57c85ead45045ead45ebee7e2827da8c7d99d67471f23fa1c5c986524bd0bd9fbe5f6978f933838bd10265a3e5ea5c275025e87ca74c18fa8c32546266815087ca757a7f1723e6461e45191eb93e5022cc4ea0592af8bafc22cc3828970bd4bcfdf6cf))
(br 70
(k 7 12 0xcf13e3ed2e4ad0757ae42251f4b8c95788741d9eb312e524b93e55ecb0892e53e25ca12bd6615eb95e828caf46e3eb523efb15f177c82f62e33c6c2e57a971662ae2eafafafc8d96a57c3fd04b59f8af46d332665a9f645a722d4fb44848a667d3ec99a2d733f5e859916a132c3f8b945af4525424cd7222d92af8b87da5c8fa8ca0a3e5051791abc156afafccdf2d7)
(k 7 10 0x156d733c6b99e2d5669716645d9616a99d245ac85176b992af1236b8b345d7e33cff35d070815f97b17a588ba8447e1a22cab8b9e46b9175fbe435e2e4bd1748d66c95783d95624c40a85f6bf091ad4f62d42cd4257b25162d5f6d79f856b3c5799eb31fecb0895a8b55985aaf67e11622d3eb5326422bcb38b8b37cb5e867f))))
(br 89
(k 7 12 0x23e7f0bd3fc9c7f87fc157a8fa5c9388d6488d49e0a1f632af0fb1f68b88d4bc6c7daae8ba8d3645c86a3a5151ab557afc11b4b64a4626ac38c88ca2e4204d1767a52d1ac927a5391f49d87053f8829922be32a712791c5d464e5190c62bd1ab913e48d2f119a4c6c3793e3fc9d421fc9b8f87d57835a244be7a93c657b593256ad7)
(br 94
(k 7 12 0x9709b4bb3c0833ec65460e2af08b319f56a14244c14448a33ec6586a7272448a111a5aa7c46abc9e9129713d33d425a8d658a6e462d51309b5a92eb17d93916a891425393f4dbe60a25f3309b2bc44a5cc60855aabc974f88945d6426c58abcc633c6b459f632d7)
(br 79
(k 7 12 0x25d1ab92bc8c9277da84839322428d41445c8c8688f9ad1ab55c845ad45ac6d4e4fdf6cf15e5097213628e2e8d0baa10af4193d509724dad64626cb923e9193d93be60a2bc438d73311aa327a4ec845189d99be63227699c3493851cee66f97db5c232869f2a5539ae8b845d422e56b4b1f68d1ae2e4d7999f7194b8fb106c54647d8fb6ba4d46bf)
(k 7 11 0x2bc2bd7225d13509361f505539f6cf04ba865e8b88d45d5ebf14e29cfe4cc99bed2e17e49df69311a3ecfaa15187d14e7b26d5ed7055e3282a6d07038ad4a191a0a8ca9cfb678f908351852c354ec9146fb0fb33cb54d85290eb553a14464fb519193254e930a3649f632483c147f99f1990893c14fb19e4cca397c65f2a107f234f24359228c24cfb218c92182abdae8b))))))))
(br 141
(br 102
(br 105
(k 7 11 0x50abc5695e0bd49a84af92986cf12b678137acb3e1aad09733d5eb93bc7c4b8a7abe2e0775cc94c367a6c4b97a26c95a5cad07725d7aa167bec7f890bfc4f895b0cef1fab8c347c285867dcac9589296b1f3ee7ebd16af9a38b525c8721a25d7b2b1214994628489619dc3c8c344a7c4356af99b8b913e2b435a8cef490894093ea121a5090d7cabc4484d92e6b136519bd727caf62ebf)
(br 77
(br 107
(k 7 12 0x234b521afb4145e9822f459abd3a244a1678912044dd42829235a9f65958ce4242a159ca48b88f9accf86917859e4829f648d6a4f9162a297a3eb5598a32d43392e45825afd6a7daf67e1bd052fcfb06f5ead61a13ea13ec1bd7ab517abf8ba242bd164151f2bc8fa8d66c9)
(br 103
(k 5 8 0x9ca2c92c8c9b986bf147378a322d0e1725097a8b9b92f052722ccf9a29223e44ad3f48af52efb)
(k 7 11 0x246bb0b364a2eaf25630c22566b5ab8b5112a1434618544b6895aacc3e5515ebee8e2422d5729f16b3f2cc3e56a7d8b50cefb9f87da8c870897d99d67470fb958fb59a5e3e2cc7c844cfd7a0b55cc7d3e5999c95844ad566979b8c917a892ec55cb3508a12cd5e3e5ea5ea749487aa45f22bc4f902bb12e6b5c839a84bd44db62ebf)))
(br 133
(k 7 11 0x12f053bb3c4de5e325055788741431d42112a35acdd9eb316a6388b5791731d560a163a430532457912b559b5c618c3869377c80da932bdf25ead67e4dcc31127cad56616b2f4fc9296b376385ceaaaf14f94a6e3e451a06aaf50d67caf62ebf)
(br 147
(k 7 11 0x142c70b52859e63c4c6187cc159f1f1860ae35a858efb04fd497da1c47d2b9c8fba4a5dfe5252b12f1f14564aed5e2ba51a8495c149b93d22692525377c9372730595ad59e2c4a11fe67a2492aba57a92ad1497f95e67cac64bd58eb315e33d16558a317a44ad4224a3a096b49598928e3471ad8e2ccab03bd24f52fa8ca49ea9f1566493d91abe2ed7)
(k 7 12 0x33c8b891a7c95a46af11f4fad4fb67ae41f6871494497247d92416be977f8192c32d52f1f17717579233ec51cdc414fb3bd7d9eb31722e57a0c344d2451d5e5192ec95985dae4c90d3492be2e2d4fb17a7a95f177c94924b2b12eb31862d5722cd93211f65abe459956398579cc7aa4a909dd7625cd717afafca4899ae459913495e85caacb3292325eaa32be2ed7)))))
(br 96
(br 107
(br 144
(k 6 13 0xb3285052fc7902f52e37b460a5a9425fa642ce7ac9052cdc3cc8c68afcc94293741433da323116689e4c94ba6c45e7a4f5925fa0b0b099bd6aa59425deb555e89703ed252ed1a692351e7b19)
(br 174
(br 100
(k 5 7 0xa72be7a8b4343d4bf988bf24f3f0faaf9eacc85a4ec7)
(br 130
(k 6 8 0x49c3d4bdaccdd3b13e579333d1623fa1a2648b5e89fdcd4f21662bd58f3907f25cbf1669fc7da253ca7abd8f29)
(k 7 10 0x31e165d0c7ac9179e9bc5663a34417566a12f67a24f3d4745998e68ca696b5262316524f53105d4d8d12658b1d4a6aa1bcc51670b9bafc4f54e588b13b8bf31d424753d5ebec598d628468a3546344b31667f5f8af2fc7a8995f83bafc8d68a8d8a2bcc70b59eacc9e9a27aa8e4e1a294afc5e9a35927ea8cf53723)))
(br 134
(k 6 9 0xd32f2245e95e414c945c2c0d2bfa4b1452e167d8af4ee0b391f62bc6b11aa391851a34fb15eb5a585993e4d9bc3b95e27cb313e9b42c8c31cd64da957e27e89264a3ce60b51)
(br 139
(k 5 8 0xbd988a13ee734d16a7d9515fc741fcafb483f8fb45895578fb51da64e29cd12f6a33d)
(k 7 12 0xd6972328b29c5f86327d2e46a8cb508ca8c973254e13d64a32976183fe469712ebf68893c756ab301b63339a689ba149749e3ac704ab44a1236460df3713e59c8c91c756a4bd5113f277d822d36538734f8f519e1553f3d4b9acb18caf42f56a7d9a23458a1f668cf45ac764e12316645c157b271f62754268b167220a6d20a5fc7482acc44af49e94d4f51d519230e63dc757e1331d82b46a33f)))))
(br 95
(br 99
(k 7 9 0x951fe52862c755e9310d498af858ff69a44871121a6873d53a868af3d6ba61093216a58e898b4dfe2329d0f31d7aa5c98a9a44e1a34cc58e9194c47f9ea9d57452c34c2132c5464d33b91d29498bfdf685)
(br 139
(k 6 12 0xc552c7434d2eff0a58e9fe062d6d763453626d6751aba142434d09b2952e42c355d9884ec85fe1a68525c699ce3aa11fe2ce8a9ea1a254b38eabc598599a3514d8b38583fc758af5)
(br 89
(k 5 6 0x12e9b09768bd4ae95dab94725d6aaf2ba5a9a2a394948446b452eff)
(br 104
(k 6 9 0x4dc2771f39a56a717227a735288fae4ff2ed1a294f53fd8a14b349327ca94fe7723e8689b23e9da357226e3a7a88d0ee95c65fe97)
(k 7 10 0x13716a874ac3085721a874c9f61a68713655ce626d5ea71f62954e9795a54698d311f475a6a790894d74368f54ea9cfb7c8a523429c998e8aea6662c5172d3869dc434f962a323e5766991934cff4b8869849191d7fa646992eb5098c7ce647d76a7ab88e9ead323269a5e6e9f)))))
(br 99
(br 89
(k 6 9 0x1274648708ec9c37cbd42c31a297a4e29cc39c81bd872f8c95d64bd4829f69398a2754d8cbfc8296a6485a9f632af)
(br 83
(k 7 12 0x7769b0d131a67da9f1714f346921634d4351d528c91bc3593e4e462c169e5f7a8329eaa10cfa6c66261a6771bc2f59e97113414c97a9055e9fd873708ea854a464c97a92b579862bcf51864647a4ea8457ad6722d45aa4d0a4bcbc829f66292f4847aa8a57c4e4972154a6ba6cae32ff0fb2d4c929e9cc1429e34c1672f5ae9055e8accdc60e6e7dd263b27)
(k 6 10 0x34c22d426990555b148c91968853c9bd7516a10579eb479ca4e35aad8b132266194a7fa9a49e3a2958a47495186475fea30a59ca4e4e6331312261c1542fb)))
(br 103
(br 83
(k 7 10 0x1f286abc45bec4ac7ca45214592722d46a12564f8a4a1b234ac8e8a12f64f373ed16b50fb1f290c64ee14a9b3ed1620a9b1595e8fb1995a5c8f836b0d27476561de1a24e42cac82a42777c8429741f25d48a4d3ed3)
(k 7 11 0x9f44c828f98c8c3699dc48d0521e9e23aa19b886c8ca11f2d34c8d30958fa5d869b1f24353241486cdc8ca0b2b45b14508214bd4da2c49936d39b8a511d5ea6c3c92ac33fc869f2b94bbec41451ad6264dd3610a45cddf62ed2323e4dd3f0514afb3b81f50d9ba6c17252d36321dc9b82c7c3fe324dbed2ed1))
(br 87
(k 6 9 0x7722e9b20a648bd2570532586a723229e0a2ae9929d920a78cce453cac8c92f1f13d47ca795c9d8648e2eb3)
(br 127
(k 7 11 0x4145ea2efb16687082b45f61a3052332159a5c7d8b32f52e3d592a720a8c9277d88f94305324a494228d7afb5388cc85050bd242f58ca0b2b1665242cc77a6c863228b2182c7c509055992a68895c657afb4bb0c13f218f9f6d3)
(k 6 11 0x5ebec50b0c91accd319249cbd7d85097afb1eac96195f53c58a141753ea16992b484fb28b0528c7da0a649fc4165648566971218c899a775928a6f82992bb0c33d45da7e4286b4e3ea7)))))))
(br 105
(br 95
(br 144
(k 6 10 0xf32b50b0c2bd8f3f12330eae4b84ccc44ba853e4c49763bfc4398630c4fa46f530863a9c9930d2f3723a7f8bd28663170ff678b9988679867729ce613f575d8b929c990ee4fb0d2f1f)
(k 7 9 0x9f15f5f69257c5c3ed29428ff4bb1c3ecda15e49ae51af91324489892f1f958f5132ff638ff1331d5145e943318b93115f451259bbd5f29d0879fa2e435174f89fd1c61cdc91913175e8509734f4ed457c8af3fd8eb5))
(br 83
(k 7 10 0x95be41bc31a7e4e619371127cd3dea57b1c2ed2227b2747417e9eb942861a7c4e8f95ad3d4257c5c9598e272951494168ac720af94885c95ef927c8e95ec75a861972122778ecde42cf1294a8cf2d61a2e4619dc5d9924fcc457856a45865cb3e431f)
(k 7 11 0x18aaf15a57b1c5789ca8a9125caf5c89125d86cf09592eb967857ac45cc142c4a39caf50d0244bb67b0d5a2bc5753261b3d73213bc7c51e7e4b84f4b1162bba7abe2e485177f84a905187375e9f2910aec7d324dc5d92f1f61c859e9b17a12ea12f5fe2e47c97a9113e13ea143ad59e2f4ad0875aa858efb)))
(br 90
(k 7 10 0x2bc579fe9bacc50bec126912be3abf242828b35fb5c2bd664757e434af2fdaf0b0b361939898b37f9ae2846b9669cabd3a568bf12ed75ec6456942057458fe35a85f64743e4fa932f47c8934894aa112358abd4e2bcd1142689f45095e9d08757ab45f4af4be931d59850d74346931d23244af5af27)
(br 144
(k 6 9 0x414a1324274f2508ad64acc508bd4b992d713a8e95e2f49d7a8b36bafc2bd7e324a3afdaf0b1a230d1324aff176f5568ff2f50a44c508b397bd44966e5365ed728aa6a5e919139cbfd3b19)
(br 78
(k 7 11 0x1669732462afc6294e5987cb14b35fabc8ca0a3151918af95fbd46282bd92a3538f52ac3c946a15983ca851915ec96b8bd7d94f3d415e5ea64c96bcfc3d54e59be60a11962bfc5097ad71662cd0aaf0d1494f28c9f2f55fd443d4975396629d193d5422f4166d72bee6a10d7127aeace0af53f8ab1567a8f57ca858b39)
(k 7 13 0x3ecb12943edfe1634d5295e7a8a52be1aa71568c8691f5fe5350d5295e7aacc435322325f58b5c7f95e2adaebd0466927cd34858b333d4f4ae4e2cdeb5d3e8af216a586a841ae57ac55615f0d3d542c507acdd4e3e60a29cc57d88ba0a9bc2c57885519262b44f9b576c55f87aa9cd7284bd1422ad052850d53893c15ae112a17d9fc6bc2c579f650b167291)))))))
(br 144
(br 105
(br 95
(br 102
(k 7 11 0x8baed3e912b240a844ccc345d5a4fd4660883c9495b0c65c5d42690c33048b986a14aca483a6e0caaaa056a103554c62ef91263d90e41cde11a50af46797630a564a12650a056a1368d196870d68fa062eb9)
(br 93
(k 6 9 0x994fd9e762ae9f99bfc3d6664cd252d67f07086ccc5cc94a74a8ee26c914fc7c103455791d3fd3165825c6d40ae45ccc499bfe3f17)
(br 75
(k 7 10 0xf53fcb9196638ff4f81ae473747cffaea644a895cdd1f3b88fcec5ccacc64dcf563a9c7f91d8588fa5427542810f998a3abd4d8aacc51d65c5c17a4727d320db1f2f57210b4ad2a4fc750d2f439a7542c3)
(k 7 11 0x2d7074fd1714ef522e5a849b2d32ff19e1bcf910635b3d2219e815a877146956088728ca736ae49b87b7fa2ec313723f316189893b67c7d175c89dc7dea246991464c92ab97f88bb0c9ba764fc6d98ae42bc8783bd48c835cd53d4c85e92a631dd175cbfe9661095ad67e2d5237f8579427a96b3f4ac5096a56b1e0e1726194e9527c338ee33cc153d763e47c98b2c204f965d2e2e73))))
(br 101
(k 7 10 0x24459e46af048d2327102919f2cd4f96748c53be55f1718e4b99a3f9450a72ee8a66be493b1d5f0717a53907578133455652eaf49ccd4fc7c47e4a2e4b12ec2653e63a7458972176994f9b6621674ca7c4cb1cb545e4645c66abc93b1e0eff)
(br 83
(k 7 12 0xc33d43d53e3e55f2711d50c5c8e9427a89724c24e6b255825c98ef53789d0e69593621d767d0e625656a157c1c18d312864e4ec45845ae4a12d6f535c9c296aba863a2e61b2b9b83d4a1458a195c9c11da4cc5225c95e304609adea23ac12d5434b83b3c9d885d5502244c912985a56c3252c14a89db3cc14f89db24b911a5684db253a1ea992e4c936cc498a66325334ac1c0bb3b4fb05771f)
(br 92
(k 7 12 0x3d5171bc5162f1f1368388b9ac9da2c4588b35a6c50c1c3ba2f1f4bbfc09b36cfc9994d8ba5e3e22e499769512e3087d5da442ecfa4ce3e6d1239988d2849b8bb3440ad60eaf1164b93f2468b4d8b519c286aec316aaf10d4595751d8697139459324b95e272a125d867724a9b9574959a30d2e9b958cd0b557cf5311169399aa1838bb05d9dd2aaf27e9b15d3697a9912b4d8774ad2ec32d63ecf)
(br 86
(k 7 10 0x9b31c4d88c932bd21ac94bbfc4b936cf13f1ea9f2bd8e2d493b0c619064d8d69967cac9f8771326149ccd4f86497a4fccc7f99b174b81dd22c313eb50af4a8733b9354fa659f1f0f5132ff5e91d3345e976ff8b8a10de35c9cc30f2f503c9ad16ff63891176992d4c3678793342ed2a66c7c1cd8e66a855f07)
(k 6 10 0x1373fc0bb5ea659f1f0c34b99a1333f5dc1c5e8bd30d9e6385eb3e5613e4bb0c4b93f0634ad2ec327e9967af63e19aaf12e679f24caf42f49d4b92966b0e0ea1))))))
(br 99
(br 140
(br 78
(k 7 10 0x1170979797a4e55ec30bd8b8a55f89cc5d5f130cb92a6aa690b15eab892d657b4b15997b2ce2d70af53996a28bd1665395695abc2055e52b2e4b2727255d4b9a86895e65a969a49d2b08359b2e8aff12e2ec6bc9d3e658cb1f29ac4caa25ca125e8baccbf296a732cc6f5)
(k 7 12 0x14253b0c57c4c529624bd8245d0ad71a2528a75089329d82ff2261432f27cbb142cf6194b49d5e0a1a5cd42949733d434d197457f8a525cf908b4bac4bb256cf7a95915f355156aad1fe264a6ac5ae1f4812643ea856a44c2558644cfa7aa9c7a8fa85b5d82bd))
(br 133
(br 130
(k 7 15 0x27f2712f4592e558de668ab1166f618458e6a1578ab30da307064cbd862970757a9c4bd862859a147939bd4b57acc12e5093b2f6690727483a655ecb1499f95e4cd3f66afc57a622be4e25caf16a539bcbf3465ed7)
(k 7 11 0x27e9786695aa16784ea3a66c1d5eb315ea725e23a9ac1d5ed717a5791335ccdb292f1a33f8691d1ae899856a0af9fc7465a743e5aebd142cdaaafc668929a2936b90718666acca721ad73790735cfe35cb2b357e29cbf35c66acc6bc355e2bc6bc349d25e9f9075787f0caaf6b87b5fb36aac9))
(br 147
(br 130
(k 7 12 0x2842ec7f4c41fd56a11f22a2a13c9ad5a3d4ad68c1c3d53a30c7cbd5820aba2dac274af4c9934b838cf34656a719a5ccab14f4b0cdb2cad4252c565475aa722b4cdb2cad5e29c509393cc94d17aacc1ea5e8b33e55f25a5b5c4e96a274f22b5a24c4a5c1d421fe9d28b070d72bc3c9f6ab234c532cb)
(k 7 12 0xd127c7a87956966475a27f0ad41c9d9a845a7e3aa11ae3356629cb35d8cd1e59615e9d14e598994cd967f5588bacc89a0e8b0feab14e3fb2d432320e2855a4744e883a57498e9645e95ef953832a0e68d2dae3448e99a930ada58a4c7656a10793e49927696af5992f3fc59a0eaf1fe1ed5e474ff2365ad429c3fb5d3a24ab3668a11072ce9695abd5ac9))
(br 154
(k 7 12 0x226b341cf922683b3c1fcbb32d325e8ab2ec4c8d2cb4e8899e5290ee993e696bf15a4e97a2f47a97a7f558c323a7ac5c61c1c27d169f8b29fcbf27c60b3e971350814a83a84f235d327c9842f626cf5acdc8e9fe6b8ad2fcab5785fa657a2b43fe0e1fca789a2c3b8feab5089117e3ca64d165c8c15a7383986275ae8989d28a89ab55ec9)
(br 161
(k 7 11 0x44c6b0ad899ae7a8f52b50766a2c5e8eeab0ad3463a2b62e196d126ead89867c760eb50cb668a6abaad899ae0d250a9cb520e15eb556a663b2315e1dd862aeb3669aec91138690d5591349457997455a88bade9fc4c2b4d189c364671)
(k 7 12 0x5f88ed2dae56482dac2931d579ae7fd2e0f3f05fc1d96474cd3d4ffa587aab4a11925aacc4756acb0ad2f5ea2bc738e8b566afeb72f0ff334f5839ae25f07658c923ab543483b2d7f3305d9f4ad2cca183899b3455977315f8af3344cbfd9614e7b32daf231866b85f95af913a569e5ea2b2a1122f93259b37))))))
(br 95
(k 7 11 0x176f91862be2ec90852057647c40c5d5eb90cb30cb54b899c7c3253a5599717579250939fad46491f608970de81578b34c67f175da345e9664ccc345cfe0918fb0c3d45dd5d022ed23177c8b5126af23e1946b8baec0af409be665a8bb8ba6d720fe205371711a177578b986b364d444bd5e2f6662f5332d67e4cc2e56b3f829332d4619672f41cb5cfd170af5caf6970b)
(br 107
(k 7 11 0x26c9f88babd625caac27cb33f88b939334d89b081578af4d8ff1791a842be1627caf33e4e27e8b28c20f2750af4b10d2af0af15e83a2e4eb992c1445d661ec8b5793345c559662767b57c964e2cc8b83daaf3d19516af8582558245ccc1ee4a22e668babd36c912227ca313d50abc4fd0720ecf50a2c4595e9b2c8b327c67a2c4b89757c2d7212eb31661fd16af02c9d55e45a6d92b5)
(br 103
(k 7 12 0x2cc93a8655d2795c1449d7249d43371161665189fa4e83acd162573957a845d92720d074582a936810d28d57ae60b2503491aaf1672712745cdd42c3015f2b15f072ca85661428b2ec41a5c8390b418a142c8d59abd72b5)
(k 7 11 0x45c325668f97ab50f92e56acb0b324ea18291f64b0c50859937235d89b15727659272662e64ecb16a2d5f248d72bb83a7c2357261846a0a5a89764aec304a19c8975c993275982e4a191c9d96ff0b16589b24e2362eb303fa864e0a14fc9e6649d6a235278bb2e46136b907d5c986b3093acd2311694c1d4248d0758883a2c49cff46aed72cb828811dc8b11a20536b91fe92a2e2347f61acd92af))))))
(br 102
(br 99
(br 80
(k 7 10 0x4a5391663ed1215caf1fd923ee724bccf256af858c983c949299229f5d9492333c89956859f73f4ae730525613a810fb4593abd44826eb395d5c50d2b34b2eb232e521f6891dc790aed2d16559967d9fcaea2e1ac7f7d9a6931d)
(k 7 10 0x92a3d92af20e7c929282f98291341c8f64bd43d60a25c3d4feab3ed6223afb126b54494924c92abc2c4952262e204892564af564acc5e9923ec7d96a898e8931925a894a727d58abc9c87d7caf60a162ab07f5991758b25ead710748e0a24c91558529e43c92e897d8a5244295f61fe464ba256acb))
(br 124
(k 7 11 0x11f2ec64abc6196acf08b2d60e47d5e13d83abda634c49ad59eb91ea414b58388bcf48b986c920eb528305578b567acc55857a8c8bacc468bd48aac4b9173f9565187f22eb30a34291ab91f55ec9156fb9e8af15e948afa7a2c51bec28d721fd660c2b957d060ad7)
(br 139
(k 7 9 0x226bb34c2f52e61976fb12e48c875d85d8ff497d87a96abb4f92325691b255eb31762cd0e1572324651512d34f8b308b2067b2357b2c3255e09f91abd961ea7f1163fb245093e17a7f44ad566089598892dad43d516c90c9a4bed462f491abc59a4664bd556d7)
(br 149
(k 6 8 0x5e942ff0c93fd669712ecb11ed316a32cb38299225d0769abc458b923aa5acd6a08f5ca2c50916b3829392b447ae5a6cf)
(k 7 11 0xd733c6b9ecff0a31ec1bd76ff8290764c94648a1324459fdaf413ec33d268f827acf45d7d422828b1ed0b57ad46485799ea18e8af47c559431da08c9618d727aaf47d0715a839131d5a84bc75f7491073eccf5c8b95043794255c94fb09744ad5660892e60a8b122ab3ec5591644ad5ae44c458cb9996a2ac45a84fb15eb589cf42acd30d719512a1459862ccd75a8a12ccd77dc7692bd)))))
(br 96
(k 6 11 0x47c25d7a63c1c4f98efb055c1c51bed8e23afb4fb147f8f967ae47a822cc74ad9f0b0b142943171354fc7eba1f26f0a11f5f2cf09d8ba7e7a18c37c5c619ea9f13535a562c437a56927ab1e3aa7)
(br 90
(k 5 8 0x13ef90fb4f84151eaf63ab420eaf7cae48b90509358abd8e28c2567d57c15f2a7057c1d8ecb)
(br 78
(k 7 10 0x14262992a72bc2247928e3e2be569f0ff4b919256af41d8a65af47d8af53848a7cff2bd971720e20a47a0ec5578f51022ed0e51abd4ef90f55e8af2328f958af15b0515e2bd5b45839f6102449f2f52bd4e2acaf21d051239cac596c7)
(k 7 12 0x5ca8c50962c717645d96197175ccf42bccf23ca35c996bd16214c774acf54a92b82905468f90a12bd4e65c5e7a4ac28deb1f32d7a11a51a0af90f982b1c4758eb1162cb19e15ec747d173691a33d078eb141b47d33d5e3d4af15f077c865abe2eb915e30d9e32caf8b8af32c22e5f3c9a50563ab68a91)))))))))))
(br 124
(br 123
(br 107
(br 130
(br 146
(k 6 9 0xc703ac2d8e42c751855e31cbd9ca444d893d053b0bd3cd1d5e51d8f2104dab46398640d7e7148845b0c3faf4c7508c31f4a1041abd0228cc750b16722ac8186f50b0c3890750af485afe429d)
(br 134
(k 5 8 0x4ac4c9a223f5126d0b48cb49c81c523518f95142e52c123e0fe99304914d81734f49ca616cd)
(br 143
(k 7 11 0x2f4909829517e5e982a1182c519ab90918a9fa19248abea24845c98aa3274cda09f4629822634f5044d9576b3785cb04cd172fd4089d3045455a5cb345e97e2ad72fd49a6418a9d28c918aa42324bd146b91314eb15fa12afd2e495b1582a72b6b587e98b5b649213143f5233d4c53a60b0c4897e27ab92b6bf7e851a34bd4a45c8a7a884ba9cb97ecf582d1)
(k 6 11 0xcd49d2d0a762ce52315a6297231440942af244c153c55210a7b49fad12523465a91a43070bf30dfa6698e17ed1918fd21693b0e4331))))
(br 100
(k 7 11 0x152cb9a8c33465b1f2429692d95c2c30499b366a07d2e6833d9084c55a6f0cb54b0c5f8c756b465b07242334a0c867a15ecd1a339283219a82fe6ac302be4f3d5098b41146d17ec4c22ebe49d8617e23c5cabd173da09030c54f4c6a7282c38f8cb2e4a795c5414ec117e57b345594e29ccb5495efd958cd15262ce49bbf63e15e65851aa63f418a8c315331156578c312e269c553413465b0d)
(br 95
(br 138
(k 6 9 0x12b09dd2462d6c46ae63e24ca313e509ec9a98aab89d048984ed063ec315a5283e98b414e9721366309b31a8c55b1c26d0224cab63a75422ac6b0b7430bd389429b0c796c2d2325)
(br 133
(k 6 10 0x2535103bbf43d9a2c794a4b4b18628450b1c1dd429d0c7a595981a464a0818bda0c9e3bc952b52a75a32d)
(k 7 11 0xc59ab044da6acd092a4448a84d14dcb4083a189d4dced2b92c8411fa09a3356099a2629930c4eb446389b4ec965a50495c96430725a574aed0468bf4a0b3416d232d8f8a8a96c1099505facd95c3427735ae92926a932824a4a1689ee961ec30cd64214155d741429d98d2dfa1fb4b0fd498f64d4fd55d059b13)))
(br 145
(k 7 12 0x58ca19eb04c5345371f18b250d62bcf63045e98b33495364b4c718a63d0463c95570713e5395e182a71423058aaf3d81f67a68b043da85462f4cd3144fd8e62cd42755d2f5532555c4c629722bc62a8cab8987b2ac5593e31c7c5e97262cad4e13655a4451ae415a4d9fca350b14508ab56b1e4b15)
(br 85
(br 160
(k 7 10 0x2e67e334c52b6939bd3f1f04f92554b0cbd31e5a4ad2790c1c998fd334b3a9eaf9585b0712e5529128e3f0d18a23d1f5489d3348f88bafaa44e98ec50578ee45c9ebefd3793f1522457a2459b2715efd4984e952c327ec710a4e952c53366b13)
(k 6 9 0x54d76634d3f466a43350a99589f8f8cd196a998847ea2a913623e519ab34fd48c3418a5caa4cd31cdf0b24a152c348493953258387118e91063d3ce232ca7b0d233586892abe172d))
(k 7 11 0x4886f334e30d090a2c48a6290a6596ad12a568549134112a9186af49e8a942e6286b0cd102b5524ec96424d4638bd57553251399598efd858575824f4ad90cd4518bd2e51610ca322d4e2f4c168bf6262b32518653ca965c7c495522a4975e89b2a58632d8f070a3618bd30c56b1e4b1509b25c9333d7a2a5865786183bd64de49c953163c2e5aa1))))))
(br 104
(br 97
(br 96
(k 5 7 0x89cd494c3444d423f63f0f21a1bc2ec2e90a9b9ed663f05)
(k 7 10 0x19653c3cc910b8690d8789ec7c8f9970d648bf1f482af68a911272b66b12e9b8f881a6d0b5f9076389712f0712e9b5dcb432cbf96850b262626d1b20a24485649354b57f5b1439686f82853a4592bb8fbf45ea3e18abd40d7e40c538a77ec7d9222e85a1ea717e07b87cd63efd5088ba16bf286938bf85c1c25d76358974d91b2069b5fc7e5a9d))
(br 137
(br 95
(k 7 11 0x7ea4c60a8a23f357ea8c284b9518294c226ca38fcd529608750419267d9a985295a89314146d0b499f45ea6d3b5d1fa14a934e8830a59a8a194a4d8214392a522850d294679f66a935ad2c4c5fa21ac104e9dd1b4503ba3662fd4889306924ebab53f449d1536bb)
(br 93
(k 7 10 0x14e4d9bc3b8c13f572305453f5369f0879a8fd06f5389f274ee9123e2d2ae9dd1f9aa1d1b0f0469bd4e08d37a9c9f5c827cd74b43d0e21c8da3e9f13f234dad43b89a90f98a3e9d4383f53187a1c4388f9dc9aa62cb37a454ec9)
(k 6 12 0x5154b28a87a9ca2a1ea59fc1825ea8e1e49d1b2521ac2b50635a442b49e3f9f66b4b1354a4faa30911f66a9f5ab3c43c949fa16d1b1ae6aa160842a2c12252c9467ca6969326e1fe9687b2d6ac7)))
(br 92
(k 7 10 0x48d0746aec15782cc487c3576fd0469fb058fa1a67881cac9e9fb1f141499410da8d9dc357ec123e24d0333c85b2c6788724d7665c1ca6c7e5226c81a34cf107498bf11a8f81a3ebb21640d36cb9282166149afc49a3ebb129ae8a5ca6a2679415dcec47d2ba8b2e1ab5)
(k 7 11 0x5ac1c40c81ad4c92be3f52a27afd53c163e2342b65a973242f94eb583aec25cfd0fd50a757e11f46c8c4e9fa24442d269d96afc47d45488917ec15769b1695a8b58685ac354e16b454b60e12d85a1e0c32d0be47d461ab56585ac7ca2aba9ea8f2911a42d035ac940c7375751a5456b0d10b9283fad49d8387f12e3092520cfeb586cb44dc7f42e5a2864da172d4ecc57ea5))))
(br 101
(br 137
(br 135
(k 6 7 0x9118a54d049e98c2d542142a0c35532911a15f50a2d5f210915391621450bf446a458e0c7a0aac8d668a6c84cd3f456d755331)
(k 7 11 0x4345cbf47eb1c6686f6389599a6396e822a4628fec718a9aabe96ab0ad908a111f8ac3457ae68208992a44234fa868a95cd045799e435253fa8696b51fa909215a898d159a31cb50509f49163c542d53648972bb095579565cb36821fc3ea351511a18f253fad45066a23662cd13531d4298bf696bf055d4f37abe915384554e47c35215a86f23d5245409195c353d3f543390a131683350a19ec855ec9))
(br 134
(br 152
(k 6 10 0x2841a70f52cb45d84794abf2ee5a9112d529722fcc750bf46490f12ecf23d7204a6666f82942cf4d8cf43d86a903791eb9698a98283baaca90fead8794130c4dc5d7ecd)
(br 102
(k 7 10 0xa913654ae458d37548a908f6997e23d6ab9a89844b4d3416a212b55ae425cba1fc8f2587f4991f58cdea9a09c42e43e972b51863892b5caa6821734145c5aab32ba8a045061e699415f84790eb95a89787f1de1e31c775fca51fb18a92ac2943fab47196b0c87a5e18e3e95ad6b291)
(k 7 13 0x9bcb51f096a82a93889912e12cf30f25abf28e8d096b54894719f35508a8a1ea93f42b45948cb4a8ad502282a91faa1081a0a4430ad592133510d32fea2611fa96a049ca2a22c5f9865a34cbf1e45f99453a36a2911229e8bf0c6af17ec730a8430ad54a5442528b8790f2fe8315266fd2522862a456821172947d2ba8ad5733b)))
(br 146
(k 7 11 0x142af0bf5d8992e4a1578b969c845f8c7508b969c5442d5e30cc75591742c8b8a1aee172d0c28185ca3577210da42d8f155f85f9773122e81849afe42b969a444b542528a0c55215c8b948490922ab09ba2d9ea161882c8469d74678cf6194b2d98aa429621661409f430a855e244a110242d225089ba8552cf6190352d5d09b34e2e85d142368315087308d38ac8572b5)
(k 7 11 0x4dc5499b054b49ea5a11a56aa52d336630f28a9e93330e632121e43c4849ebf50264c155e152ad0a19c952c5163508fd408fd4acf58641494bf4416772114290a1e1534f4ee83155c88bc8496a44fd25a4153618d176190f3f5055caa6622ac5052b3d25aa8ac221e819eab48784ed2f418a84d9534182ae42ac96afe2e2a463878ad15aa982cc59b1f))))
(br 98
(br 137
(br 96
(k 5 7 0x539065dc3ca114e4d52363aac9a9152947d8f89b5092b11552d5d3ecd55ebf)
(br 80
(k 6 9 0xaf31c57a1e6798e9d18e618c79290f33c43b1e1aa915e1574151a1e67831a744d82acecc6a35f8a0c952363c5447e7a9c9419893d505315f85fcc58efd)
(k 7 13 0xbf5183eafc2aaed3a2e49b30d52152ab0a92ad0f439365caec3eb1d0a0549bd865caac5193abf5e8b90bb22d030f0e220c9b37972ab1154eafc4e8415494540b255f410c98f85daacbf7e87eaac61b255218e5d9870f09ac3c7ed05862258eab22e61b250b31)))
(br 131
(k 5 7 0x34cbf24a791256195f414c49a855c7e1aa905dabe7a2bd279a85dcee1ac1)
(br 143
(k 7 11 0xfd2748ab04af1fa8782354f0f52853b24a0c164e26d0543c87a0afd988c14552328298c3c609317ec14539fac95caeca09428799232487a853a099c35574121ac908398c3c13759a087798c155220c2867b0543c5ca4e1fcada8eb3418a8206630f050abc9d2ee7a2a4bb98c15fac3)
(k 6 11 0x3f469aa42ec454a13054ed322abf9da9453a56284813057eaf21e3060a414c95d9334dc22a8b1dc60952a12169ea7151549832b69ae42f440abca18a9317e84dd3621f4f53a8552c3))))
(br 95
(br 137
(br 102
(k 7 12 0x8d9873522a11f38d866aad2c2a0a52b92522049145c9a9fb4147857b04aed04fa1fcfd08d4ca2ec15063f3d02ac9b3ea2ec12167ea467a1fc9b2164da46522d23eb066a1fc24c7726e9f8da56fd2369ba0c347e83f93a491845da2e61a44ee1575593e5cd052731)
(br 138
(k 7 12 0x2ac9b136b514a5caec4fb0413a5aa6c86a447d2e6825b0a7a461a5c8b92043eb045aa4a91a58b53044fcc727e1a9110d9a9fa7d2e68293256146ad07d609230d63abc28cfa136b544972242c32d5251fa4fc9f4dd0522bd09b42d4626cb52750216a81958859bc4889da965b42cfa932829aaad8e136b53053e1827d28cc30c13e8b5529ec609464ea6cc6a1)
(br 93
(k 6 8 0x11f254c49ea4a2829398a4447e4a24e1ab51722047b1de1ac10ee5052632429cee8d24e621734126cafa363f2111f9ea1a0eea750662fd)
(br 48
(k 7 10 0xa1c95311432364a98a441434b07b42d435d928af28485d761ab507b17550d2c50d767a07f5085acd55f4b2535d86b0429cc39ea4a09d9ea84b9aec841571f1566095d51a867a305350a13e923418691f0c34e94151a8662fd)
(k 6 10 0x90abc136b990902b51313e95a9d2525052986b04558949f55e495314e89aa62a1275fa07d50e4a2be1a8105ed0e4a24cb49fe1a91094a4a7f49892b3cf6a15a8576527d2844d50b948a53fc35834b)))))
(br 134
(br 102
(br 92
(k 6 8 0x8dcdc60cf48f8999592b8b9374ad6b5116a1f5821dc9348ca4244b58fa56126912063669d045052731)
(k 7 11 0x23ec109a9fc7d4c827cc32d4492b2f453da63f9372d48898a5b171371ba497c558b5498bd16a932adfa2b4a52acfe10261a95a6294b52f5373714b15f0b132528915acee52063528815aced0b96816d6b3b8f941264488d340ad6568318216957b0531a7894a5a910ef316183bcc62e256d326cfd1faab2be8295))
(br 152
(k 5 7 0xa5117a8e048b8a561a5c4daec136bb4c8934b52246c935c83992e9115d9b98542fd)
(br 157
(k 7 10 0x92abc418529864a9114229c8124aa1528a15057211a4da172513ea748c5431c59489420c6834082352250cb4b8c544893730d454a4a420542a0c54528c616d3e4ad03515cad48f93551e529583e94e5ad44ae96b2914f15528408b546c7c8acac2547d4994a2d46d46ca572c1)
(k 6 9 0xa597609ba0a56af8aa444dea22bc93a0ad4282bb1229b8fa5620c730ee910ee579b652c115e7e84b4bd449844d861448f6a111b42eb2815a8fd1072d27f1512d2be968ad3d22c3))))
(k 7 12 0x3054f3d07d9e96aa8a5a48541a2abc4f6522865a90b0c5688fb0e7acd19aa28b51222167d60d145ab36520a79ed1642b913d5154130d222854112150b0d3a66cc45c93b18e52cbb48cc65a102504e29d17240ad4578d62bcfa9112731a283ed145dcc64325)))
(br 92
(br 134
(br 105
(k 6 9 0x7725e9995d10f51103159d88b45c5499b334dd3c116a15283ba9c8b2d526266a12d64b3705aa4d8224ea266a4b07049b34fd98951142334913f527650ee53d5e9e546772b)
(k 7 13 0x304b516a4ccc1252b53f51537a1e2a53ea114154af4325fa5440ee6f55d0552504b5183054dc7c47d522768f0de50e5e26d1341d26225070de9b8fd056a47c98c2cfd6492f46c5aa4b070b566c7e0a41c2369e89ca42343bd755214e8d7ecc45467a546520ee8d2a6831f87aec548a123695d456a2a30744e1e3341374f94b060acf))
(br 131
(k 7 11 0x11f1170f4945ec1443e7a82b0482a9a92ad48792114b45c956a42c5499a8b28a2a6429b82b3c48429d1b454964614598a428d8789eb0446c84cd82829e7b21648a6ca52111e8fc956abb0c193a4616a66a3ca1948932a442b36624f64240cbd20650ad4538a167c864ad3)
(k 7 11 0xa90bd54d050f0c19ea2a7ea847eb243f5423f63e1ac9b2853eb511e5791f2bcde47d3e23c244de2454f1f11e3f437d7d4f31879311524693d7ec8c1bc9311eaf1271f93d055623f4111f2908f499418fc95215a93d3342367b210a722e7b1508fcf642fd64aec90a1e4ad2948450c956acf)))
(k 7 13 0xa9334578cd4191349ad422c6b9687b152436a28357921898710e30d4c59ac721e11a55a45219285285f495222464e98cb48792e55b35214c898c854e243133356abb24a93867a1e5260a910ef316690f49c244a982c7ea213aa126f251933d908549375109b8f8a91069186892aa54359142a18a135c9c6697642cbb54cc65ac3)))))))
(br 99
(br 98
(br 122
(br 96
(k 6 10 0x45e6e99c644d44995420c8b4388344ca749d1ca6a06330f13787a26536325349d82c9ca691329d3a0d15fcdcadc4e6a3ec44e8a9aa763224c21e72a12a2ae8fb9ca947da5e2acfb89a161b1b)
(k 7 11 0xd346caec3d13053a86370d21e989414c45fa27194087d97f1b0872fe630f688fb0818cc0c416621bca5206330f20a4154e465057d9193457f1ba893726f0f105a78a1539f69bc6c1f653c6d422ac20e8f0f68c4e729d0cb20ca38ca1e938419970f10686c64c22ac51c6408141d463298c3e2e0814c60b0f08182b4d4e04fa1ea31b0a15195143c3df6a9))
(br 107
(k 7 13 0x1251831908ccd582bf41489892a8c2b54260c4e462b60a44c5055e50c957e18441aa4116a7226af468af41885abd7e8114d579161a53aa1106106af3e8a153b0632214bd32c5e996a910a8110ac127e1060a53c56cfd0e5189d4fca35fa85f7151313462644d564a418627315f8286625f850cc5a3138293120634517a5cdc41a92284a8a2a839d9514554b45cbc24c16e269ba2d4255c9e32fd)
(br 137
(br 138
(k 7 11 0x558ab2fd2665861264813e8ab0ad2fcb645a055f411253ed525689d5f8550fe41883234de40c9465a9c56a2d5e2766152a84528a32acfa23429516a111a93aac52bee9e53ca511aaf15633d2620d5e7d8c81c526a52bc4691927741499f57ec1)
(k 7 11 0xfb15e7d8d1558bd1a2935f889284d19ca747d8fb2bd42a90bf979193ec49afe8e15f052845369eab3ecbf94b04989a24c4d10afa0a6268d153a142fb0104df6549d04a50835599653abd52294a0935688fa22c9329d4b3b0519267da088b53abd830f0af1f65e939418688115e52a84d19c822cbbaba372f0cba28d1b2cdc2868f278c8a7216ab2fc32e325f85597e9317ea168a1c5f86150a9662fd))
(k 7 13 0x65aa432e32fd1073f93721efb51859919455f70f4387ec646899653c3c53996d39788cc3c92c0c86b042861a929f7155fcec49453c54fd8c9454960e4eca17dc9c14ec1196a1182bf86830a0c47b2ca729a29c9d2fe8a21e97a0c4ee0aa72762769ebf8a92f7ea04458a553a4e7ea84419454697e414bf53b06322a432da6494813c97f450b6d151a5fa1a82b060eaf))))
(br 138
(br 134
(br 107
(k 6 10 0x17a66d048b87db3647513244fcaf09338912cda0896c5c66c8ea2a9056b2e464fd4f55832d5b4710a5ed3c3fcfdf6224932bd9215e7f42d7e9103ec65264654e1133ea4d7ec1)
(k 7 12 0x4bc97d3ccb053d73499f58229ca79fd4242d22bf1967d94611950b2e5e0fe5c4c2a10fe9112653b057ea510f0a74890f041b3d0f3f50beeb2c302da9e7196889276a79c566216915f838aa45697e9165b34284af15f23978224ad45a84c18792315b0f65860c3c22441b3c7f50cfdf6264af16a1f4af30857ad45595e8d984fea11353fa16910a5a82933e850d04fb3fb057f13))
(br 140
(br 107
(br 68
(k 5 9 0x2b4a11133590e5fa742069da092428c96beeb252aa47e916285414e98449d465f8a732e5f51)
(k 7 10 0x11ea50dea9182494939bd52529c497a5a6089f45a8422641abcbf609f450851c8d271972fa88a14584cd1acb1922f4a94188150ced5e214a512e419f67d60a9c5490224d0317eaf17ec13e8832ac2953e2972fa79ac25c83ac94a5d035cecaba79f6bf38851e266f25e4be9f6d12645946439a4519253ec559274f5f9f5429d))
(k 7 10 0x8350c4c4a52d619290a34e98229d173b89c3c9693a5d92d2f55a0fa9d508416bec32954f2714248450cbd4a23446a855ecb0c12869e275f61f4b529d2597813256d4f609f5261f439a854f3b578a10c12b676a529eaf02db0526579f450871204a1578c12854a2bc4ed26c10938d8b7573ecbe26bf))
(br 146
(k 7 9 0x13f42c19e5fa457a14d2a67f1311328d22112914ec9d42fb25a5f9a689869a16a157b2c3ed52234bd2a443a75423244e8ab2a50ea1a7857aa43ecfe911921567da1ca350a755a2849d1222ad422b4a13f8ad156a11f6559c53b4314b5787115ea14ec2d7ed7)
(k 6 9 0x13f44b5cbf1236ba7e5064e0bf4ea84cb097c161623596afb0ab41a74f6190528dae244a39393f1125387d3fc9e2644cd75f93535d272529a89d93a7f132f46bb2d5afb))))
(br 103
(br 104
(k 6 9 0x1070ad1069d8c90f3ed0e5183ed22ad12796a860ac320e828a71672d87bd42cd375aa0a285f68c9350b34391941cecf58784ec65052d5fb13)
(br 122
(k 7 10 0x22661c3c1ee0a879f681098c3d214e91949d2160a9c4661e0c3879f6811f691969052630f3ed9a08361a74a714e9190ab426ea724f138792522c8c9a641e16c33ee5a49c4ea0693c652d6081a76561c3c61a4ab30b2d2d1707187132b69da9e42a1)
(k 7 12 0x16a30c4dd531350c6c89845a858666c3c21e992a4b524296a855e143216199a12757a0751083579872d15e13a8120c98a45872103c9ec61a7683879215ab355b0723211950a1e1e05b16d5485d69a335950a1c5691950c163628ea72cc5489cd1d66a116656854a6335465430f8988925aa9054cc44dd531b96ab59afb)))
(br 133
(br 95
(br 102
(k 5 7 0xfb09bcb4fb48bd48d9230d25a5e8891c526658bd1224ebd4cb8b83e8e29d22444b2df731)
(br 122
(k 7 10 0x234579567d2f492a6e2a31928aaecc61e46468cdc48c96069d08db466ac112234c6f4e8c10ab3a8d65da445590e37a762e25cbb12e9d14252c9721d3ad37d826e9381976910a1c0ca3a86bb2ea75a32d)
(k 7 13 0x1a6495263ed0732d76448bb1c4d14953b2d13a65c844c942fd0fe345254e91b1255dcb521a391943490c965e16a3465b1943441e5a90c952616b372330f16a68cb5211253ecd196a43473d96d0b58dc3496a4325206d13ed0f3b090c1e4a51c4e96a53cee324b61aaf07f24d17a59559f89fc8452d3a9fcc5fb1304f296911849d9293143517345fa12549cde06d7)))
(br 104
(k 6 10 0x21b3b3d65f37059cbd270912766ec3928b332d377a92546456c15af031ae4dc4d5573f20b2f4c626fd13a6189d1121125f51cb5f64c44688d4ece426ea3449374ecb5eb0f)
(br 107
(k 7 9 0xad3d44865aa124a66856c9642c91075092724b2d4855b053ec2a49d8ca0a285fa8f121509130ad92c859249c2b68f258291714e297254ec8632af1ea988aa996a14c4829932519625d4f19908aaa2d31435fb2f)
(br 101
(k 6 7 0x121334f51ea89a3c83abc415ea4c525466424c4af08f54bd5a72f096a26622be32126794144b5222b449aa4ab98b35eb0f)
(br 122
(k 7 11 0x9d9ba0e4d44ec65f75107b11651a466e838a37dcb41fc276630f7db3434c30e5b339b93f09d439470f7da0e89a84478939bc83d2d5e44c1351364c5d259788bd6e1eb325e0de6984b9bcbe364643ed5b276622b751274c18ca8c98c161ea7)
(k 6 10 0xcd2bc30531979133366efd12f2ae0f725a5abe4219a6192744cc35097a52c3a93a539bd5f2156c1c618ad08747a864e1424b55a25a892b547310a39692d61c6409721c4c8ae379de5b3156b361efb))))))
(br 93
(br 122
(br 135
(k 7 10 0x568d123c90a9c49afd3a71113598615f891659a22452153a34479666589d53aa46889d4154e414cd65ccc7d87d87147a75a21bc8717d662349d12d4853138a457e4346491b31465052fc235232153811b3190a44829213caa59751)
(k 6 13 0x2cd13064d3cd1599510a9334e226294d3d5148ab4416bea713ad17d8d126a25b314343f8e2fba8a457f1b20e3456665848a53175fc0c8396623482a454e13f17658a888d13a71a1c5d7f21))
(br 104
(k 5 8 0x1073ec0d23b9970f4889917e9d7ec4c2750a818fb969fac3)
(k 7 13 0x57c93af44c8fb225522630f24b2d3ec2a33187c354a3ec3f50f44c359ab324a21e81a752109d931a7a74e32d14efd8c848cb4fd869192331b2332113a4c54afd899130997ec359abf2427e92521e90890c3c5fcc65a7ec641c5134c61f0d5290f4359acb24a7d8839f665a45215292125afb6185ac3c1172965c862632c9aa5a8793190a4f0710f9aa4f13131544e265bed9aad)))
(br 148
(br 73
(k 7 13 0x3341c55e8999b0f24244d2152844d0d87a0b3b57c1c969377e8fd43e1a4ee0e08d9f583194355e3f59a296aea8531465212628cc6e26bf09797f0d4c61e668cd2445aa2d2189b2c898bf868af2fc97bf632d70cb29c44e42496068dafd22242cb4944150d69a9d522271b4b44dd0796c8542f50bf17ed78c88c8a51f56a5fc4e36d1)
(br 83
(k 6 9 0x4bcbf899f62447da0a9d20a97aa5eb1b15e528fb51861c360a0f73b2bd7e1c468a352716a1f583191f665aa6270f054c4d5a152ad7ac842fe3235ca32fe1afd)
(br 122
(k 6 13 0x23c8dafcaf121558b32bd1a35ca1548b329eab939a66f1063d8a1618379f6871ec6b91320d42c35495e45d19414fb5997e69d1c4de064860e486273516634d7e3ecbf4b5a2a5)
(k 7 9 0x2bcc3242a53344895e243356199aad1134c61e4b55a21f1314f8d896d1e1ec350bec57931669f6304ad942af8c9194848cc6e26bf091c862698a4a2fd4b0a59c54afd8cb5c5f92f2fe2610ec324421e262fd4b3b05fa96332d8782fe3292a94c31465fb5e06d1))))
(br 83
(k 7 11 0x464658d707434d710d6991987bd412fa8bd49d3063206093b19ad84e983197dbd61ea3060b458641d5e13950886a4486aa6a26891960c6c27662699f7277ac1432e0e4dc9b9a7074642b4a895ebd5498241c97d9c7d4c4a14ec15eb21)
(k 7 10 0x1252bcc333450bec26f0f4651e3344b90655c860e46505236cd7d90f08b9ba3c43cd396927176430721e51a0afb50bd43ed4a40d0761820d570f7ab440f5495572183835c96064842ae433526f2d0bd90c9632d7))))))))
(br 105
(br 131
(br 144
(k 7 11 0x9929d252aa951f44a95e5ea0650b0c57b344e84ca75265e96533d3d275433114e5d8a715217f2d4f54abb98898aed9acb0cd2855e2bc4896abf4993d19aaf08bafd97315d885abca6a7aa15393d0a95ecc42a4b5a6a7aa167ae45f8c31f4af14757a84bf4e8b9132059a3a65965cabc16b494db4748d32bf5d85f9769d0de3064e5dcf54e0aaa659a5da6c4dae435a9c51e062fcafa5a859ef5)
(br 150
(k 7 9 0x8595967b0c49492ccd235d99e13ac33044ab3d42f51761c50d28486aed5ecb19a7a8af14292bd42452ec315e5ab3616103619037aa859e24421e2e24d3b3121e7d96a2550d2af318bb347d982494a3c3d234cbd576bf)
(br 147
(k 7 10 0x3ec5496a8f0f649abe1614d5496a8f0b54789957b3576304a92d4cd67ae45493a0b5a49eafb97860bd60a1730527450949284f57db067aa71414c4e22bc9ea9d02256a7a88a72a2af0afa0a621c44ad5e7aa9ea29d2f552050a94f59ea9d82c5)
(k 7 13 0x46454b1443a0a0af32eda9eca459d5260c668ab926e2f6662bca194b0c53891ae4cb2f5762ed3a32d5154cc462853cc57629d82f508f4c57632e52cd19e33cc52fd8617667afc4f5762d59eb924a46502c5a2854923257a84a9727aca59b03))))
(br 95
(br 122
(k 7 12 0x11919f0d0a19f8c39bc2c29e5f211f64f84ea1c488a14e99a77182c59bc6c33c92c2e5e30c60b1453d329289d61c2e6f031193052d3092d8193166848531ae92c8710b9bb0cfb6795110e81b058a14b4715b3ed0e995d8ae9769d0cb9e9315dc848d9f61fc875db054f0f)
(br 125
(k 7 11 0x4bc97c3497a8f0b04ea5c2852ec3146cd85851d4f52a441976b58d124f43f85b43d1d2acd5dc5c978b517ab93368e31496ca62f1b14225d7216aa13342d656b9a38a12e4cd8bc5445c9d988a7c54bd22e2568f2d6189aa52b5305155c80c1bad1d172265b3d4342568e8bcc59b0f)
(br 134
(k 7 13 0x22f512a226f519db044de162d59ecd0aecee524ed822eccf66c3c9b99a16a20452a445a9464ba85873745e162d466c5d76142c31025ab359f2d14e52e16678af5d8916188baec8ba6f0b33d9a30c4899650a9e62fd0b9102af16aa197a1e30d2e093205723054a87ced4e17a2bc7f50d3e2f15)
(br 140
(k 7 12 0x12d1174ec845dbf421e7d2862a206c1455219e85d93a992d4c116aa196896a74126bb4c94efd98a942049707d40a9e2a2cf474ec2657681d3e1e1f48597662a062eaf19e5d890942484cf2ed034d5a88790f3ea4ca11179ec0d8206d2f6cf2f28f0f0b52bcfa5e88729cdb4f8a90f4dcb51374994e40d9e4bd774f0875dc5dfab92568787ecac2f64296c2e2e4842853b2d25c3150b4ec0e6ec3)
(k 5 5 0x1452172d1175d91785c84449421b57229eb92862f15)))))
(br 103
(br 125
(k 7 12 0xb59bb0e1a2d632a1016b5950a1c954158618221d6a931820c6875aa844c52ebd5c99b1b025687a3ad5424ac5acfc5aa85055c824ec333060d1d2f2b66c5410ec3508509ea875c8465168727ac33d54f0f)
(k 7 12 0x305fa87a9c5462b2b2a26096a08b2150ea77e89b2d59b3710229ea20af539369d136bd5492715e21d734f2762bd0227542a78a84d893cf54eb96082be5e30443a0676a74ddfa14eaf0fd4dd3621ec145442bf54eb9256538acaa66ec386b1490a3205ad175d30e42a15e9215c890a8448542af0a190ae65612f21435363042758a27b0560c2d2104eb14c145c3d4ef5))
(br 135
(br 125
(k 6 9 0x30ccb14261860a8c54a1deac50ee29a4ecc50d4494530421a879dae4c38c84ed82a512a49e2a60b0e7a314911428c98612b3d5da744a886d650e09da8b165ea91272a32f8cb05eaa7)
(br 101
(k 5 7 0x98a9cb92bccd1764f52153972176629e4629764854e9557c640eebb3155e27a912a49ec854ef5)
(k 7 13 0x5453dab905a787715943a6e8b9da9c27b3b10a6092a172a982d3d4e13705da767b7356d0e186a910229542fd3052a2a4fd30d5b51a9e32c513d4bd8a0ee45c2c60c649ca631b04cd3a9ea73315d89d1f50d60a54488c54e9315489cb150d60c142a57246d862a29ca7497aa58a46c62c650d6093b90cdc2a5215c8286729d14682aa58a4e50b20aab6090512a43cc457663215dd6d4ef5)))
(k 7 11 0x2748f29c85905628324c582cad4ef51762af4f11546d0eaf53898a6c2edfa86a56af127608fd1575cc350a1fc5cbf5421fb194ad5ea76284cd7666a7c29cfa8c98a2447ec669eaf65852b14979428a828cde9e93d52a145196aa193a9df717)))))
(br 102
(br 107
(br 138
(k 7 12 0x7da8c4baf440913a0acc414fa4142bce290b25161933345c0f2812469240caf65d063e1968b192af8983fb2df6ad15e324ab45a2e99849a2c2ae4eaf89851c8d0512e5182ae7e6095e7d15e6f49d063e1568b19e9712749a8df6b90c19683fc8e82282935585183fa055f4108157c5d7e26645a448b926c10b64cc8b498b90e2ad57d059228c4894624cff3f11633d825867e1827fa7ccdf70d)
(br 103
(k 4 8 0x8fa4213296c7d2181afc938f5434b945c14fb)
(br 133
(k 6 8 0xb964a0a45e42af13d1215cb255f3309b9fd924b8ad2e4f547d564153d12af557c9c244de5c9ea2e42be5af56489ed3c4dc5d7f03)
(k 7 13 0x1eb05057cad7f0d10593c4c569ea4f5313d64e2fcad17ef581881857aac57b264307057aadeb1799a74558ab2be261314db24ab8b8f50cb3f936998280af28ea30d4ca2ebf21ac913f2bc895cc15fa15a5c87d598b951c148282b683131eb054eaae4e1412657e930de132f55f8992b60a2b44ccdef54e8bd0919eafd129b0fe82b2e071f))))
(br 95
(br 133
(br 122
(k 6 9 0x12d4a48fa6e94c5ca38c32666e4a451cc62f1b0910977db065a274c9093204ea4e8c29916b4c93f7d8ab28cbb8ba46630f)
(k 7 11 0x3f52d1638f895abe0e41d8644e2f210fd40ec228d2240ea28922a2368a9b6a25850248857c1c2beab1390ab4908bb22a90a2eaf89a0e7dae48ba0e659fa8d81c6ba10e931de7e0ae4c9c49f8a33b966899688121c449dcbd32e2efb87cc48b85ed2dfa4d52d0919689b25ea3370a39bcc6370d))
(br 138
(k 7 11 0x2940e2639eab491a1e545762355eb907ec7d724fc579f51f2cc47d7267a3c4c32e2e8787f44c1fc972d91f43d26711175da1ecb5684bcad0f0bb28ea29ac7c65c5d72fb12f0fb408fac14d93f2ccfe1fb0f1321732f5a9f6bb21e8f9967f1763f9faaf438fd1667f2641fd022e522b523ec314387bed2e24489236173635da6c52d63a49fe2f0d)
(br 103
(k 7 12 0x40c12651cec7b2ee6a4d5870f16a16a61c860616abb1873587c1c9f9767e9290f59ac84ae98731878770a398cde37132629a8a38d93146c1465dc7d294cb05fb0d10da38489832d4c42cc9d98cd61efb)
(br 93
(br 139
(k 6 9 0x131137297ac6c7ac0c4f53143448bd5362243f934cb2627a9c6a32d0b99ea3e9888d26c7f8989721c489327f13248a6c266461969115eb937a35eb2122618257cf46598257ca61afd)
(k 7 13 0x10d1728988d4d50d8da071f28e51e6a0639a8af7ec3e1a243478987ac6cfd26a89d5c65972389fa9715120687cd4fdab8b91c52246d0f25a7ac0e82878f894a630f11a26d02254cb3fc860e991035c92189921242b98393546c97a3efd86ad44352d12335a3818d0f2d08da5b414c68e0fe98d1c878fcd61efb))
(br 143
(k 7 13 0x13626e2e89a8c7aabc13749c4c7dbd51a09144cd531112b93d40e741545130d4dc6c4b6823d49d908659138dd04556429891ba0a64b501852b47a087148bec558ab9884caadea12b417da74122fb98859d2afb32e82899ac3c30e7a5c89ad8d2d1721fd5b516588d1fd1b26e3793261a2e9b7ac0c3055e21b55415322e56a21b514c512fd)
(k 5 7 0x56c0c87a371313540cc646d0348bd481a3652d3786a262623e967471226094f7ec361e93))))))
(br 103
(br 125
(k 6 10 0x5d92ead049a5e7e12f6130666182978fae419c54936872a22f51f548bd4da5d7208f9c68e9b8714bd453156c6c4d5314552e05b969ea1dd764b927315680fe674a8891128d4e90754cc5670f)
(k 7 10 0x1770f1768195eb521e4856a26e454a3a6f1b40ad50f86acc30506898bb83822caf99c1e0a2c29099c90abca8c34878af90c1d6ab921a1661224dd83334d89b22d732112122d732782841cc52112123532b92ce1ef5))
(br 101
(k 7 12 0x25c1ea8d91aec4144583fab4714c96a975dc1c3d4810fb9ea1a7aa4444cc447d523ed1f859293b91559d8c7a9f69e8fb3b87da24bb8b87524c858c39ea045aa2e4ed637d93d61a25672d4b8ad2e419d2da089712e33a3662891139ea1b1511a3d4f2bb4fc3c96a1e08756c7d073f91f41cf513d48e0e8fa5c2655a5cc14568ad8684f502970de8d5c9074344d682f54cc3d76af)
(br 93
(br 131
(k 7 10 0x2461c4914bc84484973262e14a4a9fd0f7d96ab310f3ecab2d5221e4b540949133312630f4852e25d5ead266829925a88f7d84f8b547c8e062bc4bb061e13d819ea8d12346992af15e27cb37aa3e972d642b9)
(k 7 12 0x45d1f0ee8794f09e9c461478469bd6741938c98babc15682992af8f8af0eefd8783255f1714f8b92e2b51757c3d670d11e414c95995112ac12264ce074120b218f8ab0914d8b326d5e47d2f233262e15eb90ef13122505728f17220846ae55e2b72d485318bace1ef5131569312448124ec14a898c7d72fb))
(k 6 9 0x60cf498a24578812261f0d04bc850f4e8af85c1c57a1e7d88fc3d030c99090f4eabe0ead21e45c9684bcb44dc1643070fb8f87da5d670f4e84f58298c3c29f0f59abe16f5))))))
(br 126
(br 107
(br 87
(br 140
(k 7 12 0x5fa8453d927d08b264bf38894a664bd134cc4197f4f8ab04fa51c5fd3d335ca4c979063e855c9e2e08b97d5c7d0de3ec9e8230437916a3a8441a0666c5206379321c4b932c3e93665a5c5c85ca2c7d40a0e66cf1334d99644c93c865624f2b8293b05d40ccd0620b2b182388e62ec9c2eccd2ea7)
(k 7 11 0x2acbf14f85c142660a5f93a2428aa4f0553a8453e0a2428aa4f0553ae4455925f92714f1582b149088bcf495ae49c8819eb145397262d55921bc990bf4c93aa1968a1172915445990224d2a48572990b39e89749e56a782c7c27aa72e49ca82c56497e25f5d50497a57154e422ca09bc32542ab9ec9e0b1318a33e5a1fc3ea2651a4c4ba2651a9c40b15922569331485a457f0d))
(br 81
(br 143
(k 7 11 0x2e453b14c11872d1334d8a709f608b6d109f5ccce7719093608935c8c153816e7ac10b6c56889761c1426e2e31586538a71262a25b44ae5a2c91316891712ad14da06bf0935c96b62a66314c98b8950939dd92c5618b9274c50bf4167e9309c92f3f49d121ac774eb25a2ab)
(k 7 10 0x6488ad2d7e4b62f0d292304c568a2e20c49942c1083182979dae517998b9106cf45c2fd3a62cde06182a72e42ad8a22cab5ca3c8a98a9f0c19b94ecf93c6451e628a8bf6794130c28662c517ecf9f905324a109f8aaae4f13))
(br 96
(br 129
(k 6 11 0xb6a9e6f27cbf0a13465a6489aa65173457e314b9172c30b99eb460b1f053cde68a6e3e2e53e1a31f5f8a79bc4f441d65371f27c95a6ebf4e882a7cbf628a927654ae59f19)
(k 7 11 0x4550d22b1301fd4f0d64849942a514235ae633331424996628428517194f809f50cf62627e0a27c3eb3e328b9b8c91a22e67b0512653835ae5171937c9c20aa72e62a42c508a75c835c9d2d68c163e22b2f33c4989dcbc1cd4995c7d4e0faa709934526b967c9c97a3e1728b678a52e53f338c94b19e46666a5cee1a97))
(k 7 12 0x1870d26211398af453ae48ba2694a62c59ba848aa164dd1311398c9d8a25e3eab23e898970e28b8688ba3e4bd1350ce489d058ac905386b5cc5450b14cf1315e9864bd8a6599e1ac5099e875cccd1619e5397261c9c619315657a6583590e8b5cccd2e30cc533c61867a2d728713e30cb932e3e67c860719))))
(br 95
(br 137
(k 7 13 0x19c33b2c909218fa2b1b23e8a862a851522b1f87b0467921126b93443aa44c18f849a64c162885cfca38d1485318fc6cc22173745e962f4a78aa8c4f54e62848942c32d5414ac3da564bd2b43865966a12e450b14cf5729e2aaf12f51cce0a5abc7c57acd0e1969f538435318795d0c19ea63578fa9c46caba548d5c90d47d1b27522d13b897a7b574862ebb)
(br 152
(k 6 9 0xcf21f474b4a392e538b92169126e6f0d068cdca7ae83453661c6d2f1f08c81dd731b68a4e5e4b4cb878a5244b914f21e324d94f5ca6446d4e58c1de1e8cd451b5cb463ebb)
(br 97
(k 6 8 0xa73162e4a61f1919e518732455f0d1720c53ca849ea455e25c9d2e41e49f9852a4eb449a9059e8d196a46b31f)
(k 7 13 0xb3d1c25d4e1c491b05771710f0cf60cdc67976d1060ca577178c91f24ccb1264be3e24da31b2330323286894a9e3e8788ca4e06c110e1f4a118248c354eaf08f9491b55caf978c125e9311a48d22af8685393229c43a941ed4e43a64c351244236aa1328d25632c11758c88d9e95743e6ad18faee9eb9))))
(br 103
(br 104
(k 7 11 0x43c938cb618b95a84a88d9eae4c328e1e0bb4b4de4b52ec30bb9ec9c62865a5d773182c7c5d80cb4a93b594bc7c53c9d8623e65a5c8d14e2344da5e3ec108d9da0a16c9397ad5731914b49d4649d761825ea8c37aee0a27ca71662ce7629d7aa303ba1d1abb878a32cc9c99c4193a20d468729d6b13)
(k 7 10 0x89ad4579870f0bb09797ccc4ba5f1b8c84b91a5aced318790f304bb10624ea7828a787abc46cce242675d91957ad626b910325e818a799a055e11f0a79dc655e83183138786088357d3d310af5994f270c15c89b20d275784daa5871f146579831382b1444c8c90f45ae48790d47d2ec35490521a89c3c485524ec6294f3340c655e4850d18608799a6e815cc6457c4d6acb))
(br 101
(k 7 11 0xb50959184bc650598a26bb0a7c657648c9f89c5c9897225ca76182a4b545a9e270f14f29ebb29d218c89ea9c9eb144f646bb89829e773d0bb29d2b1918a9e93d4662b13878a14f444d4214721cfaa19e9fc193138baec82a7a32443c151940889c5c21e7ac350b144b96a232812451a2329ea0521245924151314a48d233d50a9e3eaf)
(br 97
(k 7 11 0xaf45d0f10f25e3e11b828bb28e331f0a38f850b06270f53ae46489f8c85d94613abb28d920e2988a350a760aa78f91347c5182ac6598c7d76a78784ae2e142a793c641071932502464a319252cf493c15431f064c9e824e52b49d431357b144e855aeca3146978c91b27ac18288fa5cc98b8b30bb4bc7c5da3f130bb28e328989d26ac18fa9e1ed1)
(br 104
(k 7 12 0x12f215038cae42cc3248d19251c6676a75cc3c4a905538829bc974d8519dc43acc21c9aa7aa89de1e9f0ab2367a182a34c53d87897cd53d648c110242a8c3792f2f11b3d8c91b3060aa75cc7c3ba2e0ee43c3e3e48c4f60a91c7c236768f8772144f8c93bc7d224f51f5cc3d4f13)
(k 7 12 0x98c3c9b14ea50958788bb2626af15e15eb30469de761755ea787828ea32315e10e51d44c153c644f54e08da898287a7c3e3e10e3bc7d17045446cf51660cee1e24298c6c48b063ea713d878ab43d3248c46922c924248859a14919e9bd4e19291cf62eaf89ae42e5318f8a72be2621e93a9c2be4e8bc4c8b842ae54f1f558814351314a4093b1f0a7408818691729e3e89abd92c5)))))))
(br 129
(br 107
(br 96
(br 98
(k 6 9 0x28c3793e137335794723099a6c9f2be7a1334f93367a0d471908b4f95e23ed151c1445cb64d4da4dd1f45d46bf)
(br 103
(k 6 9 0x11f3d4d111f85a4251a8468afc7a98668c14115519f451a8692242a12fce209d36d3cd115e51ccd0620a8d26690cf57319)
(br 78
(k 6 10 0x26c4d94642d7ea109f2fc9a2fcfa4f4bf17e7152c645181c63f214652e26d0b8288fcfd425fbd425ca39688728e322172d27a96c657ed1)
(k 7 12 0x8ca42b30f5465163d8f541abcbf0af2fe168a81332128d4228c9768cb44a8a37ab24469413453685afc7a87ac2c7aa6d322e4a368c163e4149ea424cd214d9471f0e228cfa25d720bb3341abc90a2a26c5c9ae669f0a7c54fa4c84f4b75728c6d2572d68afe3293))))
(br 84
(k 7 11 0x96bd419ecb4de9a0cf65cce5b190af8598a2c2aca862b2504e99ea16197207f92c551f64a1c1ea9d5086599e47ccf61a865a95115928cf8ca3ea31923255e2b45e993253d4fe11f50af48ca4a56b25263d4a113312f1f50b0c13641abca592b253a494929965cc659f21)
(k 7 12 0x3248fa52bf0718fc1451c6413aa162992216f54960b3909530864d2d052fce233c37a6651a754233c2fccf32d5a50cf48297e65bd426ccb8f99e52cbf85c95232d12299862a6ccb8f8c909b64a8c2453685afe4a1734f4cca38cc54958c9554b98f8a12fe7a2fccf32dea17293106cf1069d8c88f9bc82a0c6793aa122a4eb2485afe4b21)))
(br 122
(br 103
(k 7 11 0x42c48a4218b054652141cac4b52187c1c4650f4094b2332b9090f0f695cb449d1995c8542b30b92329990922cb23e65865c863225a90c1cb30d19694790b2e1e244d182883a44489434ee429909d96b457ebb2322ec25ca3509ac8ca0a378fa4b5194ca0e3e1763151641c3e0e232993457ec1)
(br 95
(k 7 10 0x50c2c8fc848f91f53c96c5e169122e8398a53d1b0de8ba6e3e47ca8c5d4f85a7447e826894124a22e9b21e5ad14e8838a1cf62e10f438fa6642344929a30725248e7a486871707128268a565a50e431f48aec50632504d14d834556711a29b4e91724690a2f3d1721c49b25a874ac7d761333523e8ba6f1962853e6f3526f19049cdda247d378bcb616c1)
(br 87
(k 7 11 0x518ff1f21eb311e25d0f59a748ba0ec50c525490ae461932309228f19223532484de9b8f84dcf491a1e96a54235724dc860e2e43f895879844ab041734193846a64b9a3c8566bb22e27a90c5c828919e89ed1e430f5d882aa58acb)
(k 7 10 0x11f04bc7d670f1214d91f43d2154c1c9698acb1239e84dc7e42344a0922688b9346868f1320878ba5460ae52eb332e1e3049e983233242e49560c3c618973089b23e95609a20fe87a64c11564ba467b2d21e558991965ca7c59c3c4a9731f4bc860ebb))))
(br 131
(br 93
(k 7 12 0x2e443c57b1425e32918b387ae67ac12322e66a48c659730f14a878b960c667b5124a16a4951b2f4f6468785592e9d0d14ed653d8cd1421e718ca4a43d2a2559612eaf30c61a9443cab24e979ea455a156c368cb44649ec9d2a9288d25d9610f48d233d4955a2b4919562cd454bcf5732112a628914f5724649ea332d2d4d10914a68a96c9676bf)
(k 7 10 0xc51a25ca3e24cc5608496769347cc557afc4b52e5a90f48457a1f3d0af90ab4d123ebf4e8a962b0c5c92d12165c3d8630c22d1a5fa7ab9608c308ba2a6ab95a8b332c50a96b508345a760c12d5073ba5841ccd4b65c644ed5a22d8a5153d5c89ea848c98b4565c3d5ecf))
(br 95
(k 7 9 0x216b50b92168aabe5e1a30b9b90b2bc2e69ebb8bc94544915d982495354556a26ab561c7c5d849b4421e16b59b813b4f5dc5d5e2ec8f94f5dc5442e8a8a88156ad429f154693721e9bd3d179eb057247c8a9174de16184b98f95753c9767ad58719)
(k 7 10 0x1171731f30c93a2e49c6490f28d42c38fabc30e0a25641966af30632cf0619731f5d8415764156b1f10525cc18f966c308f232975aae59ed11195d89f12e25e32c3879192a446516b504bd1e3211996a5e3e12f1f1474392f195ab0d9e2d45d98b1729e2ccc5a28a7d1e1e53e2f19096a859e6282559f2d8c8a106350a467a25a9519d1715687a7c7d5ecb)))))
(br 96
(br 135
(br 95
(br 122
(k 7 9 0x9585a1c3fa8ca09f653a4c27632344fb6788326f1909d21da22d2a0a75333562d2c504d10f6a7232fb8f8a73448cbed9e29c96bed172ce16970a7a89519e83fcf4c591829ce29d9089d13ad10da21d3aa79a84c9fc4c97c12e91295f67114f21e8622e7dd1e3285a565abb)
(br 137
(k 6 9 0x3143167a9aa851f14f29e6a93119498fb0d19aa859e24c43a84af62d2c5ca3262a1a7d84d57286a32775389ea6a869dc9ea6b1f68aec2ce8e3145092659893409f4b5ab86327d4f15)
(k 7 10 0x41c4c96a53c648f98ad125225e5a27e2afb17629e2a314bb344a7a8c344f4c583893314970a3d3ca3d6d671514e2568a45e9ebb8c9152ecc529e1aaf14657857c543da5d4e0ce344fb4bcec25c5b9da0d9e0fa27e76a7c644a62afb0ee46a9f0d499193ec3467a3451b1f0ee9dc3576b9)))
(br 103
(k 7 12 0x8c95950b0c13b41916a757b141de267d82ed0594db60e5151523430e267dd36321165dc1d139e853cf51386ae4244a703ecd53d5097aa309d3baee2621b3b47d721170712e4fbec83216a761b44508a36284b5428b2ec9ba0e839984de9641d1622e16a1618bb09f285165dc1c5d9dc83688b9285f61ec4e63e8cc2c25e32fb24e434a13166e7da2d4ef5)
(br 97
(k 7 10 0xfb7aa741f6975dae45d88f89ac7d2abb4fb445667a7a92d5790d3444abd4fe23268831a55ea974eacc9e8bb83a1a0a2af64f190a39383d8c7275e92758e3f3d7d82ae7a86c7c9ea16a121a5160a42e7abd688a3a3e85ce41863e47d3b350bb9aa173d2a2859674f66a41ccdeaa7)
(br 83
(k 6 8 0xc9244a521a62abc12f1f9e9134ee1ab9226939135588724486a7a956488ca542f63f214b8a0c7d0d10a4ea461a2b33155193cf60af5)
(k 7 10 0x1f6a510e82a26f503c91a7111a958385f89abc4a83bcf4234ee8789843905489dc7da5447cfb4aa5dead108d6888ca9e9511944d1ac54355e21c4293245d2aaf0fb4aa5deab31264f50721c689de3e2a30d20b3d7a889aac86a3e89a0e8d57846b441331f9ea1b070f53467a86843b451ab33ed2eb9)))))
(br 138
(br 107
(br 140
(k 7 9 0x9f29c5ea2c3e9726194e970899f526af09f30c458a54ba9e4e0973ea9d5f210fb1ad3e18ca49065ca7d2e14e7d14ea513e43ae5161167d29c90a0c3e9361f5067957ccc8f8c529cb923e5f9f52611a3e98cb319e8b5088b29c4bd16599f55ea3)
(k 7 11 0x12b2568744c3fafc7d936a326649d4e13f3b4ac9fa669b8f9274cc1fe4ea37d8af12731a8c4f95e3fa2e273d17e15ebf3e845c14bf19e5fbed1ab9089a355e2354629c46abc8fa8e0a28d7e0f33308d509272fd26a37db1444df63eccf1fc3fd2d2e48c53b2448afd5e1372313653b24fb99853c8c4db2434926fb22e7dafd470d))
(k 7 12 0x3ec7d851bec2958a43572bb8fa9c4357241453c658aaf20a0b557c4e32116b929ca31364cd0653abc538a78fa270562897314a7226b97db3c53a1a3ec8da9e3e16a1f54e28cb58fc645047f3e87d1fd6a4ac6353c355e0b5468fb2f1761325aa353f1f1261269746bec5d8b55782eccf408c69716a8729e770d5c8518bb28d261f55e46c871f4af59d1c62862abcfa5ad5c5da3657a9e26bf))
(br 95
(k 7 10 0x10d11f8c8a786abc7d89bd1467a3e5dd363224c5399e732ec47cbb33c13e3ea7a8cee1ab9053a8d9e1362e4d19ad763e52c47c9e598a7518a757d758a087598ee1dd3586d1c94a1a3466a90c7d771304d8e3519689ba6c53c84545a24354e4ecd47d86d4854f198f83facc9729c86cdc9b84dcde5b17858fb26497a6f1913a0771f547376889f53cd58af5)
(k 7 12 0xb93d5f6bb3140ff13484233273d4de17268d041fd3e68cceb264c148c9f6648c5344f517294d752182aee3ea723e4357211759aec96a3230ca782c7dea2328fa268d2ad8aaf16a44d058690d17257a271914f056290d0a2a9d865cc145aa324a60b1368829e0ac344df6cf))))
(br 93
(br 135
(br 122
(br 144
(k 7 10 0x4c9870719f13045a3446cf60e15e778fae4a19721846d274368714ec644fd0d32bf0ad5789741d4745857c1c4595e974ca2ecb0afa08468f24ed053221ca92e62eb31322355228e9d11a2fa8d274ad48d466227446ae446aa56611a910b32368f1b12e4d53d46abc469522354138a763ea7)
(br 72
(k 7 12 0x2861b48d1a29d9a89513abf32c4590b2353aa798d144f5f64a8cf8999614689a0a6d4f50d2348291a9d53ce48287168827da31f41cfb4a8a6c2d7e0ea9eafd972d0716884f836cc62e689c57e435722fd963243291a64a8c47e6a1dc9f98afc8fc154f51)
(br 104
(k 6 10 0x32c4d4c54fc4c9529c1e53227ca784fd663ea1a7a794acb4a091a1f6952fca79e5130fb4a94e1dca789ce45f8bf53d466a12e7128c3b91e870978f91e7da5425cbe43afe5a9d)
(k 7 10 0x224c517e4a8bf4f5322b5132d04d17d662331347919234c5538614e459cb51244d1917f2d38a7429d3a5c88d19628d0553aa420b2d6584b88746a754e892e4c22b42965acb08f29d52872fce3510995992a658995395b0714ba5425cc63888746a9c438715f86291a611c53953a653a21c6489d4a9462755182a9d5331))))
(br 92
(br 87
(k 6 8 0x9ec1c83a268c856d055186aa443a3229cb38682ccde4650f418988c9b57f1513d8393d08d53d562644c8c91a9927a46a9e3f21)
(k 7 12 0xbf435131214356b070cf838d141c454c54f517132270d53a14539665f8232872fea2b517f15868469a223d6a45a1c770ee1b4b526262a3516a7898a92da8c8bf17f0da8ad60f3b107484ba21b1513e9111eb55f8cf25c9545b2c549418a907908538a73baa48cc86364542a56b0d16648cf43ecb34b94e3ba8c2634d4f60f2106d8a827a9e7b11a735aafea31f))
(br 137
(br 104
(k 5 8 0x9f13aa70a74688d3141dd1a29d8b454e89ac7d6a8726a948cb2f68a13e7707746a9e7291)
(k 7 10 0x49d410a730e429513a458a9275666589d5fcc413aa528e90abd66294b510e9d2bd7e27ca705292b3d90abd9719122122bf122a78a8a75a8af15ecb15ea754c34868cf9896a29c24d0e5788b14f0d48d062a24448aaa98d7642ad09f13aa722a102552d89d2a5262334542a1c14f154092720e8c984569bd52afa085e8a79ca74aeaa662c5))
(br 97
(k 6 10 0x968958fb443c95e47827c8f96a55a20f34562c1c25a873889d262bd11e5554f12e4fd65a32d4abec46c7d81a60b31629a29d8f87dc6c68a757a08764b155ea7)
(br 87
(k 7 12 0x324bf53b140a9245162a54e4f4e3514855a29ca95158b071414a854532794855a514a72558a0b390a64a531459916ad09e91a4bd1642956588110228a814ea9c1c495598a89c48116721a2a657f1911538951454a7408ad12a504e2b3282cb29d522b7512fca8b2d230d)
(k 7 10 0x9929c4594f3d27a29d5afb13d23e7dcb52a47d4ed113d4558a7d856ca53d2667d85fd455b2d4860e14e658b55fd45218c83893ecb09132d6abf122a8a9e1a3ecc51f6b309546890ab4954bb2c48845b2e423ecc54ea9c1f72d488a72327114ec54eafe62a5))))))
(br 95
(k 7 11 0x2431943491a331f232868918fabc8b92f8c88115e8ba461a22ecb7d881053cee820cecb2bc5a94f3ba8a426d0da4d843d453b46a463eb925e282484919e98b578f9411722e4c55799ca09414c91f5a85a9231f7da1e7f13)
(k 7 11 0x8fb1462972fb32c49df61f64dc4c649f6c310290a942751256996910a3486322a442d0551484ce28cb516a9f8dae63ea70b38ca1a1228f2cc324e20ff3d2b4538b71940b162604db24e225e3256b2c236468c8818284d94e8127a7164b142a666465133684db250548a42b98fabc08789ab5f61f6712459644c908cb4b96b192270511b41513a39338fbed72cf)))
(br 104
(k 5 7 0x5ca271f1730b172116a789b2c21459c7ccb5c9291465e997450cb9a88786ce626cf)
(br 140
(k 7 13 0x5095ead216b323eb91215685eb0c44d02af598b31f6c344d4205991681116932bd0f5128456c8572cf15e2946794eaf978a717212f5961b3e4229c57b3e26cb186579722245793eb9a88579964fae6424b4619731f11b5ca4c29ce6117a8ae52ecb12e858a74ed0b8aabd0227689d348595e61cb461a265c86357c5542bf)
(k 7 10 0x41cc32431317e8383f95329242cf89a8413d7e23f5117f2923f157d854ca60e48626b908fa5c8fa1c599967f618cb4d42967665973511222e6a3291265393b44d1a284af30d133fc557e2e4448b332c65afd022a542c30873fc4d9f0d)))))))))))
(br 126
(br 104
(br 103
(br 140
(br 129
(k 7 11 0x2551ebb8f97e274875989d2a596ff1464b97e08da4aa5662668b25d96c312e608cb2fd6a116478cb4bd9552b908308d205724ed3338840ced06975a88701ae77655ca5d5247d2751d3b23c269f45f97c9d8c1a3a0d46d7)
(br 179
(k 7 11 0x12e52d4eb52ee7a14f273feca1525ab5e668b1575d84ec4c9dbfd8e879dc1ecc3878b926c29c9b1dd82c34b82792e9b43d275184eb0c60ae460a1c25c8f27cb35c99c1bd23ab9dd771f03487999a2c976b8d743d271336b93697608a725c25e6687a4ec35184eb0c3b8954ba6d76bd)
(br 144
(k 7 10 0xc718f4749c54976152694b8bb89a6c1bc978f8c78991f32e4e1065fcbd2717e0ee754bc7eb2c308b34822cde4baa48f89d65aec9db1e62ff14617e4bd653a14620c9722d3b595a846cee53a5d52d713e49d8254853ad44decaa9459511ae32cd74f91b3bcec93a6e49d962caa9265ae8b4b91f3fc2548d3bd1c8fc9d76b9)
(br 134
(k 7 10 0x2a4bb1529714e23e736090f548978b18791f8dced2e2b31f10e3bd1c4692e5fd5d76b90bb23ea32a68e2044b9535997b0c28c25e5e8b998b52dea315945aa4a3a5e2d4bdaca5e36d70b12feae6389ecee1eff)
(k 7 11 0x8d916bd2ccc51665e9e41867fa6566c71721029f172b324aec8e88f9ae975387d3144fc7cd75189b1029f2f62a2814f9169317625e36775cb0417629e4e87899574dc2dc9c45a9c93a76975c834a2c9f10222cd2a308b3493d1d502976bad412646b067649c93b5c97bed164ec3ecd28b62846daf5947430d2e458d7498977f9a4eaa9)))))
(br 152
(br 130
(k 6 9 0x8f97aa302ee3f5151d24a48a317b67608c144d495da2421e978f813e673063f6713e459ef495dae49ba4652d273052d0ef3f8985d8c14bd9c305764b8979f9d41dd829fc3e3ea9)
(br 95
(k 7 11 0x3fc9b4b846a4c87c7d72c10449225e91a6911b6ba3e99a886bc6cf72f84caf43e98629ce71f1234cbd61ea309b58a9244c4eb2c89c348f997670973de3689d25121d4a39ee5f10e7ba5427def134c95159c2559642ac44999610f0f8fa7d72bb)
(k 7 11 0x17629d4663c3449d76638bb26def13030d52d78d87f9365cc364697176588448c38fd54519954e3dd9609d5d947130f6458c351a9c3dd52cb0994398e30c8754853bd48751acd1a28c6394e2c66ef532c31ca39eea39dc4d070f12e27c4aa5d724cc47d2e6bc6c61996598ef0f5490f09f8fa1e97227475d830d529511d7aac49f8bba3c4d8efb)))
(br 144
(br 122
(k 5 6 0x23eb10671dd761325cc352f2310d4ba064bd3f0f64dcdd4612eff51d76bf)
(k 7 11 0x9bbfc2657e15b9691b9bd656ad71ae7f89da5e6e40c5aa2cbb0f27fa5e46b9010f5959b5cb95a851875acb5c5a9729bbfd7e2d52714d52552ff14e27e6f0f254996976185192eb56bd642a4bb25cd217eb258ae60b1f0d22ed225c8832cc53aa44f8419e48551b5c31d4e6910653a443de76b95a828cc2434d742bdca3aed7f13))
(br 156
(k 7 12 0x10d47c25e3e05f5ea8cc70f7b3aee2723056d46b311aa77a8b912ac32ec1868d53a8e3e276c728c31eb72d059aa4a33d8a9658b31ee4e9dd768d07b32d3e30c9db1d662cd467989c3c32d1d3fc9ea5eb9146d78f8a310f3e8cbb3a744ed464756631cd741cfc438a36bcb626b512e2448f996b912ac38791d44cd75a88785aa463f6721e89d1d7647417635a1cc396c4d8efb)
(k 7 10 0xc76184bad497a6aa96bc6c1ff1b5f91b7d85f92ec317e4bb5e5a12ed72a46ba8c619febb82c7c2447d8d8d71ac3e9af1ba58599771b5f85d98f1b7d8a728cbb828b52a45a8b57b98e938991f6895d97e5b13089a3e9ba8c2665abb5f8bb152c70ce4b9465dc7e0a28c970fb051224991b4fd13135a91b25ebb31df71d)))))
(br 107
(br 123
(br 152
(k 6 7 0x2a58a6190b46d82a112109753c7d822771f13b8fa8d730523e89a3642c4de6b1b12651c4d4228d72bf)
(k 7 13 0x192b52e50b13e4d84f9feb52fcf626d8212f3fedb494bc6c2a53e608c1908a4d365a09144a7ebf13d3dad496a5c9f96a192b50939dae52e2e43aa775960c860b1f17e090a5b3f5fa8c27ca728eb264a8227ca727ea3a4ad4f6146b52fc10aa35a89154cb45496a146855fd0464ce512292b52fc5fc8583130a32e57e23e242b99da8ca964959324c113bac992970894b851a250a12e895ed056b0d))
(br 98
(br 96
(k 6 10 0xa340c939064c51f46547051364993e13e5d0fe9351bec28e3a1471da0899093349274ca8c8d89f89aa66209320c8739916a728e49a8e32a111b39a0611b47e8e7b0a3a5e8b92e9681a6481a4d46bf)
(k 7 10 0x20a50a9c49ca5a4f2d4e512073a3afe6213150a5b4724e7eab22651ca7b263640e3e47c44d1f47692bf4489f24c8f9ec8da1a272a124e26143398faae7e2848d93351e4e264898faac8c93f8993f8f9598dafe62a309d986c92ae7227e8faae624dc51c4c45d139c891a0a3afb1397a95b47d3f8e91b44d1f98aad12a9))
(br 133
(k 7 12 0x1f6c33243f8de4c66e5587f22c4be92f564acc1be0622d0310556606539565fd25122b31f5244586f3fc9c4e5493797e4e5493fc0d66b5137598b547864850a1e6e4b450ad44cc143eadaac9eac937ace5e08998aaca584ea4e5e9bacd7ec71035263e5265e23aa940c49c9c9398f319b84d94b53d256a0b937c7c93cc60a31df609d285671b126c708fa6f594d93749c0d7ec1)
(br 143
(br 81
(k 7 12 0x1565449fced2eb90f61b47ba8afc25cf62430546676c11925a8be17260c14b5226a482fd256a54572c92d91b1832d0b92d693051595a91b5cb252e4149fad48b9395467ec9558914c423a4da495b46d5532573515fa249b9375a8b5559515f848cfd925347b8ca741ed6a60966544c12cc8c99259c6d2ea7)
(k 7 11 0x2ac4652ec323624289a865a2b2978cacc4b8753d566c902fe361934981a6cab44849ca9448ff1b0a1a493b035984397e4760b490b31666b8da9c5351d0e240d66329d4bad41fe3681893a491b40e6e29c9ba6d6a46c49c0e321270382839c6c09582a84b949c0d7e254b91662253640cf7372622269217eb32d0a74c97214e992e48998c149b8bf17c712e5261ec8153c652ec1))
(k 7 10 0x5a97e81c749592b4de4225cab2fe631b0c17ac5c1464b97c9f14249a06bf60c644b88da5d8625c8da856612f1b6488da5c28ea255d274593b12e2e567498da148c8b3938918da856a2d44dc6f4664e4dc3f9be36a1040cbe368ca5d822d53105a9926b28e1a8ca5c8d9494356a116a120c978cb0666a7)))))
(br 99
(br 122
(k 7 11 0x3267f0d12b1530d4bc842a61f3108dd266a9c8adc3e5a90a6210e8909744ac48da2ec9a8aec43c95c345da8f1344845d1355a24a9476922ac8dafc51d530f9884194e40a8f0f0ab4490f59c4e72c5096acd9223d3f7d8953057e4dc11337b25672f1670f0872551e0dec943c17c7f89bed673f9c853cdcab27efb087598899b89c912fb4a858a848d538b165c3c434cb34afe630b)
(br 97
(k 6 8 0x262a744c9395196bec64853c14ab959050ab3f85f4ecb6264c43f9394ecb447a4e1d67f497dc2c4b626f7)
(br 127
(k 7 11 0x4851343495ab7190cb878a74b845c64cb4184eb2d7f3104b9acd24c57e11b316588d21d662fc58952cb86837a1e5fcc626bb20a52626142558684c89fd6d530514ea1142a4afe6206954a0c5893e50afc9d8546569d9ecd2a712624d0eb38cb148da429183ec860a52448cbb3ece41f647218992b4e460c861a284539970f0cb54c145099648513a4afe62f7)
(br 137
(br 62
(k 7 10 0x1391065190f45c8c42a4222cab3ee733f10f4fd425fcc4292ab2651243c49afc6f4eaec24659c650a4151949b145589d599824165e24298d2d7e0ee9b9f739082a4d66314895189ccdd0552d57499fc2c10a5dd05394489328d8219650c3c2ee8224d42bf98843d622bab15093e8b13e50a8e46f7)
(k 7 11 0x869f73f21a4499731282a48bf98aec4be828c87dcfe722ec6b176819693f43e624e450a248cb044185f5097f31a3b142ce6e167374165e26337414b53ec25b392faac206722acb513265ac9392a47d8de8998ace7e4b521197315fc2c4ad2d449216088591665cdc519165dc3e62f7))
(k 0 0 0x0)))))
(br 95
(br 93
(br 152
(br 123
(k 5 7 0x47c969968fa6c3b95f55c7d26d3f1310f89a4648ca2a9aa4c163eb9)
(k 7 13 0xb913b13428b944d275704ba6c874a8466ae9b658438ef578984388da653755099a8c1425cc14dc654e1128c99cc103e913673389f0952667a44d9d828d9244691baa87d10a3ed9e33515cc7c899230cf13075a4a3259c33a7d731fab88ebd45cc7e6625c8fa9e36ff2a296a3e275962544a8650ca5f53a65ea0b13bd443b8c143c7c4fb2d730f))
(br 140
(k 6 8 0x12f45c167579787da389ed5c60d1e2f13049b063e2c71f9188bc8c1ee3e49b066655c9723e49b065eb90e2819962cc4b9671f0cb5391f4bc8e7a2cc935244394e4bc7e5eff)
(k 7 12 0x117434326460bf2309796b261e0ff998871be8ec10c14dc8c25e5ac98bbd49e886d5e5e21e1ea3a2e4d448cb5ef130978b848cb424ea32f8e89ac6c265664b583177a825ea260cd4608c19a89196c744d5729ebfe3e04299c772ce3660cbd354b62749099ae44f5322cd9227aa8a5ca8a0ac15cc7dfe27b23025e7b234c88da5cc15cc5c4c9731f7a94747c9694760c5c4898291bde2721)))
(br 96
(br 129
(k 5 6 0x24c524b98fc744e837a658a2433749bd40b9a4a4e3e24d8aff)
(br 75
(k 6 10 0x224690f74989194e44927318fae41267326e3f1d0b92654e2e63ef50a4cad2624298a85497b83d926b91325ca92f72625ca0a8cc6e3eff)
(k 7 11 0x9323ec51511d63e1264dcdc265ea7f9dd8a53c6c24d72f70b98c98422ef53f83390e53cc44398a4e8992e54ef58781a54e8b83fc5c96f514e87c4d460fa28662931132630d49bfc49ae5ef4b0a77a9fe464951ff49236a7146538a72335149ae63e292ff10549ae5ee73)))
(br 90
(k 6 10 0x53c648ca1628c4b912b98fc744d9661ed4e5191987842a244883a9427b34973211423e85c9468544d25ef130f7499968191b40c4b8d2f7b48f71ee8fa5d721671b40c2073d588a6a7b1b8fa5e32ff)
(br 81
(br 123
(k 5 9 0xc91054b6b71f2e453a3e4d97331142988891432d12d48d368dd0450c8496abaaf93fadcc50b13)
(br 143
(k 6 13 0xa719c44cfc64a329d0449231d07b62b0e923149d22464bd66e1196191a489a4c92644da254e10aa71314750332992895cd444dc53b0e62465498e9ea2933f89a8413a44a551329c4fd6744ae6630f)
(k 7 12 0x26261c6446e468bbd44dca10977ac5e363d61e43487cc487a2ef599a9c2262e45dea1433f89a420ee5389e428c2692a24ea6449ae426e5a8998c2c96a1a45e3a2470f24664c5c4de3a132b38bd25ea14e8ba149fd262644cc38c91b085c4d220ba854d8850852fa65eb37246a3c3e62c5)))
(k 4 4 0x10b131fe89c844f93331)))))
(br 93
(br 123
(k 7 13 0x196c914e65c3c30d2e57c4e5fe976486f25c1bd8250c4c9921ac7d1dd733b4bc845c82fae45354e3bd6cde1721325cbfcc75b4bcc60a2769acc61e1458bae44d88d5ccc6471f1fe8f95f0c135a653e07b1bc8faae8798a9c2a6629c9de1e06fa4a25235a8890de47d1291a9d9313)
(br 127
(br 75
(k 7 12 0x21a435eb17157274a4c6c932f63248deab3172206b99e92a4e5624e4a4cf446d672164949099274b935cf44f9365994e0d64c4cf5146c4cb05732113e9513a8d95b2e6a2b18c824469538c15cc84166992e53e2cd1b44d260b1f)
(br 100
(k 5 7 0x8fc9c58c5c275122072f43d66871270919ec8d965345cacc1ae73238f9eaa7)
(k 7 13 0x196136b98f85cc7d1e672264c63e8717a659214c53d263278fa9c32d0e524264eb313788fd24538609175743cc62624e8f1130df1f32e6247c9b6089959a1c59a9e322268ba6cb332c8ca2e8f0ce1ac7b2364e98e764f51622eb39ad0d25e82c7ea2a791844d5b43acc918cb3d66221d66a787a3443858c8e3e505398988714f2314e43ace32b5)))
(br 135
(br 83
(k 7 9 0x2150e32d231310d44992f50871869d8f83bc8cb32468b89864acc1963b5b08b89c8deb390a8a1487599831901bd66b930c449321a52af54b84e89d51d3543c7c4492af55584393a9111f4eb0ca88b321e768fae4b392a43bd51b31)
(k 7 13 0x47c7ab2c3bc4c2328f9de2645c777db0444c5f7a90e10f515cacc65a668f8f52e4899731f173513b8fb44c2e5139ac7d0f310f55c828cb13bd6c5644fa45128ca72950b146c49d5151b04eeb98f84b50e0852c487ada64c92fbd44ee327a9034ecf5a88b121d1b3063eb95989521c4ab0c25b5b4c53221d1256e7204baca25394abd4a39eab97d99697))
(br 139
(k 7 10 0x11306b3787d2e502fb11d44cb95a889a6c872e5f6b315625f5147df6c11517da3e9711f5c9ea1ea7547e27231ea44d6a1515c8c3afc7ca0bd5922a2b930461a5e3213d8fae448983130974c99290bd646a7)
(k 7 10 0x1394849092189d7c59982486624744a90f313055647423485358a8a048551ae49ca1ac34bc6417d7211248c74c3a884bd25212ce36224910ea44a5c4864e2ae5f989bd830511a9884b91a25e3b6714614751b3ae63323)))))
(br 101
(k 7 9 0x9714f1f0978fa161314eb0d4e58c3c40e3eff10f09748d2327538b310f0324643ac4449662333d87a9dfeb5061cc61e2c59222447e0a30e1f31548a4c4c7fa3e89a256a21e45e3ec3098c163e87ae52ef7)
(k 7 11 0x3ee3e1671f0958fa5e1e3251f7fa74c508f9be361058dc7d2e2cc47e373187846e3e972630f5182e4991bc2432b39a5e3f050a3102978fc64266628c83dc65424c5ea8fc3d82a704b4a198c3c5494ec9898548a94da5c5391b4bb249f86f989522b2989bd821fe7746c1d6b27fa6d2f0543e3ef7)))))))
(br 140
(br 139
(br 88
(br 95
(k 7 11 0x156af28ec714ad318207ad454a6b041b05eb47638b9294ff69d2c7f865c7c60cccaa14ad32a2c735c0c2749b648b31673d7f84e92af52bc7f9735109d305ea579d64615e7727c878b9a8a1d4abb12a5e8952963a0bdad9acfb2ec4aa6dea1a66b2ae81a6cadaedfe97)
(br 101
(k 7 10 0x8ea4eb534c5d9529f0f5a3b1cff0d35398e3d4b94f8950aa8b1b499a721428b1425aa064e5f57c8c63acc5454716a8f638b534d4e23c8b27a8357822d6a69a9c9384594e812567aaf318d31a647b1ca590669bfcaf4388315ea11338eb4d3ea5)
(k 7 10 0x954bacc57923558fb1ff512bd2eb914e07d2053ea53fc53abd8a116216ae2063ea7136af25d72d30a57d8459574714a25c832ae8ea70a594acdea15e305eb4711349d5f2312b418d6ff14269a958ac7)))
(br 93
(br 96
(k 7 10 0x978fae4fb02e52b234f84ac8d5e2e52e9b0872555e254874f8b90ff8fa552eb32264bc9e578fb5e87dc9d337a84ba8c698811d52e95156878fa9c4a8b94691d2e5124bc4fcccaa2343b85b1848943a568e0ff4a9d47a9fe711dd2ebf)
(k 7 11 0x10e6f3fc43a046292165a9432d4a485ea44c9557c8c15f1f40acc47c22682a8bd54e14aa7629210a55395f1314e4b92152a1d961417a95f230638da71a8a42a55f85fc4c25abfa892d9ebfca8bd45453d56d0f25d0e1c57eaf59b24439163ecd32bd0f24699a7a8b408699132cd173d90840cbc7f9ea65a7a97a1c59a1a1f64bc7d02a348425ca53b9234fafea2b9))
(br 98
(k 7 11 0x35cc743caf0b3518d35c952610b96984db4cb3166c9578d731c6395ea548c2beb6b354a046b9a6204ff51d8e5f87fb1eb609555916c720693abd4a1fed308b52b1c5fa7a89abe46a113e2971d53822ca37abec5790eb308151dea57a0c205ea57a9d8e28efb26c51dea1bd428b20628ca727e96836b8a13d47ad1c559334dc0d7ec1)
(br 83
(br 96
(k 6 13 0x9749cd30bf2563a99a4e2fd56475277d8d745a84bd0b9aba664d916af1424197e6bbd42fc9b578a325e662e4a2beda71f)
(k 7 11 0x1a71f097408714851669b2c40838a948963bd49392e908cb27ab325d02af166458598c240d45465783ee3e8169ae431d121f6c3242cb4b8c32bd1f59aa45798e6988b28cc734d12043cf5968b12a5fb1c459291173d65abc4597e65894a54bf8eb4d4a21e8b06b97b1c52d0f49e528fa8c44c42a4f3d65abd6634cc332c4a97abf13d65c9cff1f62958e2f4fb5fbd52ea1))
(k 7 10 0xbf2a45fb045fa5c6097ea309732c6092eb95fb4c47d66186a52cdae44d216584854ad732d9217ad731c1cd7abf15e40cc72bd7f231f62f57e475969724640c9718612f3d65abe3eb350863bd4b32962ac8fa669b818f52552ebf09f26cbf08b41936a399b5d829d)))))
(br 129
(br 107
(br 103
(k 7 10 0x22c9905f2668b27b3b4085f099a3a2c4f92f3b90ad44ee964ec1c4b945a7665ccd0213345b2c4593b4bae642a917e1467d25c44ad48dafe922972916b3b4ccbf3884993e5b08b5a98699a5cbf5c80f251d1d17330fa45932484bd2056a22caf0b236902a3a7ced06c1)
(br 98
(k 5 7 0x15e54a046395e82861c55464dd7ea10835f8b94dcbf26e83a785793ea32fe66c1)
(k 7 11 0x5044ad168d982b50cb2e5522e54660ccc545725485fa856a13782a7ab326e41afc4de36a327a4cea220d429b60c7c28315638bf17eaf649332671522c5988b8aabd722bc4cc7c2ccb945c555217e4192b8ad3c1f62b4113e5785c9ad460d66d5fccd82930cb20e42121529f59216a61c7c0f637ad44bb0e3eb3196102a32fedb155093d266a32fc8297e7114f9983e96a9b8fa0c8f89b99cdd829d)))
(br 95
(k 6 11 0x1832b09b6090e3d51d4bccc53d7248dea304306567725e3a991498ead425d42c325a9489799865ccd870f13d8f858977419182d52f1f95bfc183337a835b14a6c7dff37)
(br 101
(k 7 9 0x10e4bb0c628a1588c5618b15ac9c49d422852a266a516aaf58c3c28eb129ebb458af19250a7586414b1162af0a18fa2a14a81a3a1d6aff0a111e50ac56ac711653d5e08145a5d6a52c82a0422e4f2154841a2c43ad562cf)
(k 7 11 0x43ccf30c4392e4ad8e9bbfc166bb878c304bc7e8ebb7f8ff2cc2edff1f1a6305074f67ae48f82552f1f61887acc999664a9731f5d929252b3638264c35dc7c20d62b367bd45d8d3285861fe8fa6ed324ec34f8b92c4c143d274cc50b0d5e0d38dc7c2e55258acd9e2bc8f12ab309ba56b13ea0d8ec5))))
(br 134
(br 107
(br 96
(k 7 13 0x4d9334b8994cd471f05058e45d2c57d5e5e4ac20e832f8a8af8f92b2829f15e8b99a4c5c8892657e47cfb13e4595f3341b1420c9b3ec3ec57a0c3d45d295069797a2e664dd471464852f3b1365195e4ed2e3ec52a5d172f8db3c3d69652d6a31caf378459472f7d863cec97d2c2f4af45ccd064ad4b4ec9d849a24459f4526664f682819797424cfa0f6bd1f5326b099a05ea49a8d2ea7)
(k 7 11 0x59a5c454cb53a2c45a3629d6622e2aa322ac71024cc4c94aa790abc19f331598fa771b4b8456422052142a9c4852e65b3d162669315124e2a2d483102975398b3b0a7456371f5194f12167ccd5eb92568fa6623657c56824cc3154699a2c25d4ea7a6667c6e6212e57ccc2be2a5989dabd1b4ba9c99814e8ba3a76978db3e42a9))
(br 127
(br 83
(k 7 10 0x23ebb036a0cb525d8eb114b2cd461acbf0a340b25762858e550b132e1e48c9743d763246594b7aac58e8b12e6188b87845cbc5a92f3b0f5a5cad8e48cbd47d76c127248c156833bb7865c853d4bcbf15b32e8323b1a1eaf)
(k 7 10 0xbb196af14657976bf19e52ccf51867ad5a7370bf5195e2e4c51871f162cf699dc518cb33d5e4ec5fcbc67cdda62fc599973b0ad9bd6652d7f2f16a3796b5fc7d76871866797630d7212f16b578faed6652d2b2ed7e9708362858d3cc529ebb162cf598c512ab118b2b2ed7e2a41a4a55aac596c7))
(br 99
(k 7 13 0x304cb08522d434f065ac52933e1efb1765399e658a716250ace9e28eb1314a733df73b1155399e2c59628450a9d8aaf12f33d66c315253ca7509760b330a84a8916831318dafc9ba1f4125e0e6891c48d95e850e234aa4af8c1419868ea71510f641cb68efb588b128458837cdd4341059a156229542a73ed8a14e7dac59ef5)
(br 103
(br 92
(k 7 12 0x17ea71dc7daa453ad44f9522a49d9f69f60c3c5a921548b526ea98d8c1262acaa61e8b09f60897beccb4595122c9d9517ab061e17b3114e5a89b8fcee3697046e3e6f236bf236fb1665fc3d0e30cbf3b87da2d2f1970f1828dc7d2ebb04bb2cada9c4389b32d2e56d4ef5998609bc99a0e9eaf0a79d81cc97ada9c438f52733b4bbee5e4ee3e22c97916a72aea8a7277a78a526ca72d48b25e6ed3)
(k 7 11 0x458a7399764bb0432d2ea904cafd829699634c65ad42d47759996a90771a6a762b0676a5069ac4a9539662c596af0cb87982c30af4b8975d853b4ca30d34cd4e731475faec22e662657e4bc97917332a2589333b53a5d82f5))
(br 135
(br 97
(k 5 8 0x989668707aae51ebb08151851a0592204a52bca3508b32bd52262bd2bc9ea531f26697bd582a7)
(k 7 10 0x2ec699421dd82bf152cb176599962ec50962d33054f3b05098258a954e255662c596af097314b16587721c9da5d762ec588c149977315f8544c15dc7c22da65ecc46491a518439dc43a2da73b53ae45f81849760afd622bc9bafd8a2fca0898afe8e771f6599315fa1c2fd8218562975d8a92bc38a62bb10264851b148929542d306125d7e504a3cc53b5db054ef5))
(br 95
(k 7 10 0x3b94ec128c509621eac10fb4fa854ed3157988a72c5ea971426091b58abcbb17229dea14e60bd45894eb96993314ef54bcdc545462c55e69915609510eec15d8af34d1525d86162af142d30a739b044d94d8da5c53aedeb1f)
(k 7 11 0x5365eacc6d869728c7a82ad0e205475111b4bc85723d4ab14a7aa5d82bb186272a8d3c958a7d3430521b3c549f3b0c1a79dd720a340ae430d2ea10a3a6b05ead30b95da664c96a34c2e4c90da4bac5a73b1925c9215dbd54e242255215491b236f550899bd582a70a550b1586af)))))))
(br 144
(br 107
(br 103
(k 7 9 0x12ea72d4ac9ea1c4a730d4a9f16a988af528a714bb2a0dea8b0e26191b4ec8b5388b4ed962cccb0cb38a2d6aa914b46d2e276970819dabca596593a368b5a849aa49da7c5a8cb2bc65ad49e2cb4704d57997591833b3ca2e66b9)
(br 83
(k 7 11 0x9f0978dbfc93abc22d2b578639174b08363cedfe0a39da0c4eeae971064b94645d2e5e4ac0fb3b4b9172f16a509569f2be4f15095b052e5193b4ad5e2d4c10dea91594ed66978dc7c4595e988a332457ae4418619969d22c26c8b9d9965cabd2ea98a8af1066323e57cac57a2c45a7d8333)
(k 6 9 0x1f58ea130432aa45c8b95783793e32d162e55f155492b15e8b14222c79205729f60ccc3e8c71fe8b32c276ff6395f1350850accc38f8c317a5f88b8aa84c915e4f91664942cb1161ea834fb06669d)))
(br 95
(k 7 12 0x5ccbc5cc7c31d4e4b44fc7d8234cc75084f94ec12845da65361465dc7c34d625e93f335c8d361cc431e6f1304bc8e6e12ebd27c63ac469b3e5e12e9b46c5ed1e3ef50bba393e25c8da8caf2ec9787332e8ec75389f31c639f43eb04b90d325d3e59849d1d8ea15a88fa5ca733d862842cca5b1e2a305767d3d682ff)
(br 101
(k 7 9 0x649425aac459845c8d42a731c618972ecd31522b29759abd4f1f08b578b35a8b558893b0c538975acec29d3793a2d52cf0b32bc5491626eb959b3c50b1d6a23eaf12754b3d8606f579312cd16a93244598e246a557a854eff)
(k 7 11 0x3fc5d9272d55ecf0c38f8c323e4d966bb7f85dbfc518c120d5e46d334b8c15d8c169c7d4e0c118365a3a9d8e11647d869709726e833589da5e3ea71374b96652c4dcd64ee3e9753ac44b9335797669ae59ef5))))
(br 149
(br 99
(br 98
(k 7 12 0x52a26579feb114aa112a54b04b8a621ea7f95e8334ca8afd622a4a529cf517e4191549ca937a4c45abd8214a60a4c8318225439a054aa722a608a72554a8b50d3c1feb1a89523d67235ca8942ffa5a4f4114e27cbf29daefb)
(k 7 10 0xa596a52cfa96bfc4c5fe578a72d54acb3eca79f62841adfe972acaf18254a0d4ef5052d578ea94af5f8a70a7d2d2aa1142a90b329e5e57952b17a84992f53d2c5089311aa7ab92f14e49a8696a96bca4539964c57e0cba3a844bcbf5a9f689050c14de5fa4c06fa7a84c9828c12849797a9daf15))
(br 107
(k 7 10 0x29c2cd4e29d02b9065a5cb34e87315743a2c5ea5d4ea114e4553320459a9cc55c844c5d53acd42af1278fa6612657a062a1274b23625e4f1f127a48a757c5566053c152f1f4557ac125245445b16be2848b479154f9fe182a714f1514eaf0974dd3a4dcfb628579bcfb17235a5d4f1b978af15f4bd1657c5626a9)
(k 7 11 0x50a74c146c46e0a46cc14a8a965a5c2956230cb12ce515eac14ab4c46d8a2d596ff182628c1978266a154a9c60b160a589fe2acc914aa1054942a7828b52ad62cb93abc44e2a5997a608b31febd0ff598a74cc99c7d2ac14b8c545429d2e9509745562bd579154dd1f030a9eae2e66e2bca725e3e95186588931f6b15caf5a6bf)))
(br 99
(k 7 13 0x4ec5a9477da2a24efb62a0494a2a62d042fcd78a897afd7645445676a926e2ee5f5122a8153b245f9416b91b1af2f49d4e46cff1f7278a91d24f15113459f6a562a84297416b851b5cfb5387dc9e2a3ed9e14283204294a397a6e93a767d0f61e636990d72965293a2a8b07ad2e5e9ba4f4128e1bc9f93bed8ac1)
(br 89
(k 7 11 0x2bc7daec25e3e22d9e5189ea9cc524ecf5788fad4fb5da0429dae23e81518a7a82d713d45502a73155e21c25d0557c7cbf0bf29e9e49e82ff5db245d8cf4595e18b1f0d79d93b93c55023fcd7a0aa45f92747dae1ae97498a922c6185d6b9fe97236a312746dae65abd4ea1129455ae7f862abc2fd5e6b8566d653b5d2f1b8f8970af24e528f89712e938ab5e4e12f2711d5f9f71f12e12f2f5fbfd76c1)
(k 7 9 0x1eaa70af40b147fb2c6598acf18a24e718a8579168167b5c6795e33da634ccf40ae4618cb34dfe22aa322ad31fe975f8b522a53a5daea10c36789792f99899bed4ecf7a8cf0fb538f5083459334ba259f2f44daec1))))))))
(br 100
(br 122
(br 148
(br 99
(k 6 9 0x50d3cfb149a7a9c2853f6193f7dc2c29e822fcfb15ea75890b3eca7a832f4dd430d17e598294e2bf5d8b3448894bcbf1c54e2bc5197ea7508b329c598874ba0d6317)
(k 7 11 0x59a1abb34c30d238fabc57a7e46c4bc3441c7d662830d47d3781afc578a18d8b314253c6d5247e0608b4fe96a914657d0422d3f5193f5495e9186b5c28c9731491aed7e28dae17e6ba8c5faec5292e91abcee35c5292e10358b2e46af458d73345faecaf598cb038a958ad710e5194258a9d5317))
(br 156
(k 7 11 0x5cacccb0b35dbfc284cb0ea938a187ace1644d7607721d42c307786a0659c3c44d9659c9d8aaf091c4d5e12757c4d1f23f0f5992b0a157d0f5788169c7e1aa70af62a1615eb319a5195f0d40e3ed7040acc87a5ea719a4fcaf89a8616c7)
(k 7 10 0x10331c5398a4d57663c4c5998e4f55e1663ecf5822fccb2cd62166af6288f31489ab6b30cb4b912598bf2cd83355dc5c52d0f6095e13da615e8b116c199860afc1f5829fb1d6219659c3c3b8cb4b94e7fc8c448c122caf9189b96a67175d8d7123b7abcd30898baed8b0d)))
(br 134
(br 144
(br 107
(k 7 12 0x8332c304b32be7699126182917bd044d8af858cb1473b7bad409ed7d5f3b418a565ccc246c2a714e4d932137153055220c106af99a4ca7529642fe9614ac713352b048fa66a0abd262bcb50c29ba95ee32cc713d41abe4f52eaf2522be7ac1539f45289d9852e3dcaf14b334992b2bd4eb9)
(k 7 11 0x15f57a9c9b91529d5e618771433f4dd9a4fe26c714e48d1f5dbfc5d83bb4d4e15ebb7f8972268b4ac3fd2e5d986777bae421c9712e25ebea75791f11525d5f3b15f5391557c4dee07757ac426d0ebb1422bd4af724648d5e7ba9dfecb23e26491579ee244b90778f97228d3331e6f636689b94ea32ecf71ee3de82c789863a9c9689115e7da0a66bb12e63bddfebf))
(br 160
(br 107
(k 7 13 0x13f4bcbf2aca32a4af0af3eb045595e5496644982cd1826589744ca357a9c15f2fac838926a914649a259a4fc8b32c51c0c5391338abd231514646c915792b5a8a915e38a462a2042be563b9c52e2d5121529312f9da3695abd82f712257952c5)
(br 95
(k 6 10 0xa124431e2a2bc9b0c2609f4915dc4c7b85195e4ba84aa2bcbb3e8a11ee5d9f5821ee7748bfc3b824d66c1448774893f2271512b3bbdd42cd)
(k 7 11 0x44c2262acd50b1c28586186a922627e6d14e41c558626ca71dda69157b1461a1e21ca74f48999b175791b154a122aaf22ac316220d12508a79c41fe9ea115b9d8a1a7a26898ab358e25e53ca12259b154f5feb3045626af8791530d137b8b13dc7ba467d07715ea791a45fecb)))
(br 148
(br 107
(k 6 9 0x5a8a554d2c5a952f70bf5195e3153f196f72bd521eea91f6a32bcee22465a074d454519ee3b9273f2bd169123e7b8fb52cf711659a967d9f5263ed4b53852d2e4599ab31164dcfb9d99aa329d12c1)
(k 7 11 0x2ecd32cc6586998234d730f5383bb4ccb7b856d4e5983bac5970f3dd5e14258a5eb32bd8f3b1ee2fcf714e5fc3d222bc7ba3e57d8428cbf5798e7ba8453b069ec31ee244a1698a794f50b1d661dc578c77ba843de6e2843597677a7b057ecd))
(br 88
(k 6 7 0x276c731429422d42cd63acc7b95e25c4ba9c4ed4e8b0a78f9dda6b91a67b90f47d175787722b471668ac5dfecb)
(br 80
(k 6 8 0x14ec314ed30fe4bc8aa1ca35392f44d8aaf0972568b1dd72226c529d862a48aa2d96f70af8999a294cd8a9f6c7)
(k 7 11 0xcb15ed721e7f9ae4f55e66accc50f79589e8ef0f8fae445c5799b1f5987babd8a4f45aa24c56bd8411f7baec44b4caf5c83bb0c69a9c879a620c7761abd8a15f1322aff0b94b8958eec552a2af76593f3dc2bcee45cf428d167b95e5cc547b8478ef3b11e8b1167d97d461ee51d7d5ec50a745a25ae91))))))
(br 98
(k 7 11 0x177397b891ce55f1314257b5c658a76985cbdcfb44d7622a91c7c48e731357a04414ee7ba267d8c34a4fb0a59cc4e2e226af12757891295eecb9592922632c7194a948b8f79592b9492ba4a83156baa42fcff1fe7d896d0627175d8a52a443a5e8112b45d27a0c4d5eb3058ce4fa2c4a38b81c52277618c35f91f02fd86a38fca5af03)
(br 92
(k 7 11 0x57aec69bec44d7623eaf589eecb11647d4657b5c6bc0c578a722a50abe26102bb7d827e972be571512f4595f0b12e66881d44a7518a757c7daeb30cb2bc579058facc578cb4163f036b8b37dca48196622a99abcf70b357a9c11b518832369757a9d671f6b83dd156b9234555e8b14e6b8afa9cbb57ace2721)
(br 80
(br 125
(k 5 7 0x54b0cbf0c145894b0552d724e24f29858b697ed72265fa943fb362ac7)
(br 107
(k 7 11 0xa746c85a2b3916729045b34bf8a9052fe16152874154e4548da2aa97bd24334bf4989b997334e9ee4bc7b9054564eaf27aff53c8419aaf2fe062fd054842fcfe48493c154eaf13253a8c2167f8bb3566237493dcaac84cd54c7c28caf599496395227b1522a54bde8229cf7283155542bcb3a088b8bcf64313)
(k 5 9 0x8ab1c5791510af763c844855e27aa759812ea757c84f7548a90b13dd1545915548a759abe26cb)))
(k 5 7 0x13abb1feb540b2c6595660902d7066afe26304a519abf7d94128ca0b349a92725ccda4b05aeb3))))))
(br 96
(br 148
(br 107
(br 125
(k 7 11 0x42c50c6c978a1147159faa4254c5968a914653a55431712a29c5fa8c5197ea5628a7a54a3117a3afd42c725e29c9fa5e4cd9e9731ca314e3f99ea59d8a318a25c8b67a965a1174b08b529521dcbf11a5f51cfd270d)
(br 130
(k 6 7 0x24e7eb30959e93d6196b0311f59cc447cbf4384ac7d4f3785794e9514e57a2e8e2ccaf0de4ba9c4fd664aae5272b)
(k 7 11 0x116a7549664bd8f0b45c819ee5490359c7c484a9186952cd422672f19f3b86cb42929aaccc750840d67375c94b206579bc538a744b1ca5844b3e5a33e064b55e8b86ad4206932bd2a126b31269550849b1d036284de06935c8b340c25d66264b581cb63e04ba6542b328242d42c798866a4d0316b4ad27412172d18e598a519aa319ab3a4849b352a0ee935cd2e1abf)))
(br 125
(k 6 10 0x10d142878d345ca92ce3ea70975c8b986b3c25c29da61cd2f1f1425cc3452973174a91f4fd1759afc0ee5fcb58a14e9514ebf50853a8586c7)
(k 7 12 0x8199e990d395a9c4757f171a634d9e29d8e14f0f5781dda6f721eaf023e5d3bb4d425aa9c117376984b9a69b29e4629e1ecf5c8a71179194f87abc9794f61b1d662847b8a73de965d9dc43889598bb127410f7558d6993b87ba2f7322e7ba6f5d11f4dd1d2a1ee7947c7ba8495a165dabc49942b30f63597677a7b342965c85f9ba1e8d19b414987b42d2b26e879ee771464bacc348c2c750cc57f0d)))
(br 144
(br 122
(k 7 11 0x11661b3c5da3eb30994e89b254c367b5c5994e099cdd169b29d9f2323e48d4ea10a78b98e8faac1329b678679429919eb98f84c9731f53b4c19ea4a549f176b9998348915caee2e13eb95388fabcd328e9ec6c67d2c52d1b269664fa5c67b348ba664de3e67c0c4cd477f84fd552d8f83fc8c9f8baed32bf)
(br 107
(k 7 11 0x21667a2c4c53d8599e8fb0c2559f0d13d8584dc5cc32663e23e9589f9ea9c8d936f79ba846689998867b0c25e562844fc7ccaa75cc144f53251c53a969204094f3d488a752d24998689f0975993e284af45a9c9eb3d72b50a15aab25044a893a09f517142b5a488599e7ba5424e167ba84505ee5052640d9f0d4c840d32cf09f99a4d72bf)
(k 7 11 0x55d1f31c5262e538579d43ad2c7ba2e8faec579558fb35329514e668998aa845d99e2ecf7142334bb8fa7d7eb9131638bb7f85dbfc4dc9729c7769bdc12e53a6e461dca723e9b69b3d7210eb926e438cf3ba645c92f48d33310c75a8692e54e1ef4148c334ee63d1d331304fccca7a48a599a4d0b298ac4a5c5491a5ea3a3ebb4c895bdccf12ea7266bb5cbfd7f0d)))
(br 107
(k 7 11 0x8f99f1b0b38fc2d0d0c58da3e8590b47e264ccf723e7bc4c47cf7378f79ac6c4596663c2e6ea122a6184bc7d3212ea71273792e9913e7b85b1bd1612b1f4bae657051ee8d8b91730d99889a3e23ea38da7c85acc8d91b7b89385b1c3dcee499eb0d4cafc12f44c6d9e49e168a867c6c9d89f508895ec567e1125cc549994f1b9585197ea142d8e4bd0b12f8db3c4cd3f498895ec561afb)
(br 125
(k 7 9 0x44a5c4bc34618895990546cd3958f587a9c47d2e1162252ea75e8b910f32a9e1acf23e12f1f4a9495992f21ea7066c3c44aecef4786afca484c913475085ea9c85a8ea1618bf0bf8aa854a33c4a8811bd125fc2deac7)
(br 122
(k 6 10 0x832cc599a6ff086b4d36cf0d32ac87a0d8a59b1c8f90d6791f5594219e19576891669923ea90972ed3254c361e4ad0d112c769a9c0c734c6e921431f2162ec978facc3099a29d762c53d4bc3532bf)
(k 7 11 0x2fca917eb30ab14ea1638a70a787b0c87952cf5c8f70ee8f9423dcbb53a7c28cbb4cacc3dd0b4c94e3deba2862ac75fc4c14aab1fe0ee9952a858e678a7698cf21e30cd37b891a6d1367a343dc87a9da6a15c84b94f0f2168a9fe61b1d6606f5ca345e5334111a4568244d47544ef49176998bb4ccb45388931515a489b334639fc53a5d323dd155ca857f0d))))))
(br 92
(br 144
(br 107
(k 7 11 0x29c2a54a4a51d4bbdc998977b84f566a353a842853e2a49f1ad2e22c4f88528516a5236b327650d2d4e08b9bcf59eb50f714657ccd26206b567afc256b58a86b4b894a2aaf47d2667857994458b31169757cad4f05)
(br 122
(k 6 8 0x978fb4c47d2e25e66bf1235fac4166978b9a647d3312e91c5d7ebb0ff91850af491abc4faed7e47da6a706b1366594f0d4b899aed7e29d0d08b29e1b3718653c7da6cf)
(br 137
(k 6 12 0x2cc7793a2eaf5d8777b834abcab538a767c8c5d9ee5387b99b3d67ad49f89f45d7622aa32bd422bccf2ed9abf)
(k 7 12 0xcf25d372625792ed305d92f315f8b35a9870504bbdccf9b8bb14e07fcde669b11657a9d2e5ab3e4610e4b8974d8eeff04dcbcff9b93330cff4bbdc8f8ee0ef374db3c2772b979376789b1de3ea7699231325ab3c5a8d33dd875910a4c87baed1a28c34b4cf750cc4154794b8a5a9d46578cf6992f4cd767bbfd7f0d))))
(br 152
(br 134
(br 80
(k 6 8 0x25c162519dda6a714625da6ff0e61f52e4dca75187d2c4a769afc43d16619474a57e4ec95cbc52ca5a6f7)
(k 7 9 0x32c87aac334bb67bec4a932334f7388cf43d2340a5c2ed2abf10f2fcd33b8d71524bb3c51afc678ff26ecf4bb4d7a21e1f4955faec5f9fed326661bdd9651236246cf4583bb3e1e1970f7b8fb3fc3b8ffa8afca8bdc299125f88b29cee0eebf65c3d760fb26e8b4db3c4bafc429168790f5fa9c6189b32d1625e87abf3b53bdda68d))
(br 107
(k 6 9 0x8da168b13e5eafc13f4f45c1427eab42ccf5ebec2fe3e59a8c2863646d0b4591508933e161474f089a4c9e2a8b09333e2b3f14e67c6df6a9)
(k 7 11 0x87b0ca32ec136cf5eb4c7b976698152f782cae6661b2c43ca75491614ebf51853a1e5fcd5767bc4c27c32acd76698bb0ba51a9c5d9a6894fe1e23ed327c33946455a653851da68dc7d0f16244a173f4baf57e22a8b19b1b116d32cc22e1e47c8b8d859c3c26e3645a5d9a51d7622da735022a9b4baf59a43c8b19c8aa3e9754cfd9efb)))
(br 134
(k 7 11 0x7921eb521e6bd2c878cb33d4b43d6a24cab1dda6f719a519a65f8678ab3bb4cf233cd75a98435cbf0775faec5792369a9c87bdd1a1ae57a2d6a911a6b1053e1e43ceed353845d6253c8d5e14669a4c5195e29da6775f88b25c1e423e9e8b69a95eea1)
(k 7 12 0xa750a06b50a97ba07370b3668599229357c14143238b8127056bcfccf48e060a340daeb548ca2a9233c50b5cf30518b0f5987b9616bad48bc8d051970f0f7659aea154c7c35d4265897143174a8a723687976cf59867a2c6b849cfd9e9114e126976ba8552fb1523ed6613261afe062ec58abc255625dafe2ef5))))
(br 88
(br 144
(k 7 11 0xbb2bd3295098b1caf4ca842bccd18e24f2357c4d424cc5089169a9e62cb0cd639fe16a53c7c5a9a689a62f714acf141698508b31533ca95abfd960639656a31cbb2bd3313059488bb98bfd7f0d117152955994e32c59b1d56052cdd4f2950863d1c53d6491a661cccb13d57c8e2e26ec753ca44b8ab1ee46123a0bfc91d1c25e47175da657ef5)
(br 122
(k 7 12 0xa965c5e46af21acf22e22c0be8386cdd422bd5614b3166e9fc34478b3a7841acc9728441a567e67974314f253d3f50a95f6c7055a364bc8c2cca52364bc8d2abb8b857964a085792f232962e958192d12e9194148ceeaf868a73ec1cc5d98c4b6ae8752c5d8ebf)
(k 7 12 0xd340d17132538af34e2ec519e5f8bf9591d18aa58b86593f12b0f475424ec43c3fd3d16a162a958efb0cf23ea399f2365869a9c43d96af3dc32cf21674f29d425a83cb15f6c712e699f63ecb332cf232d6acf528f70f72fda663a866231c792843b90f6392357b2d9b0d)))
(br 122
(k 5 7 0x35cc704fb5d86659772d0af25d4e19659c5c8ba9d7723)
(k 7 12 0x3fc4fd864fd9a579fec716acf1564b4618c398c163e3dc4899a29cf798c7d4212e5ab3c5d99e53bfc899fe2629712ecf968a53fe6ef786b2c9992b2161d63f31618af0756199b1f55865bdd3325e8f83aa6dee67b0c2bd264dd417baac5993f13f3fa2e2a25c32d2e52a0c4b94a9b7b8975399eb5869411159388124e3a7fa3e9709366acc25e661fe9d61cc542d7))))))))
(br 122
(br 96
(br 144
(br 103
(br 104
(k 5 7 0x4366ea14141730593c0c5fa0e1ec41a2cbba193b13a7b14e83a2c8389d5faee6a22c5caee4f0f)
(br 83
(k 5 8 0x93c3c3d9162858e44c3d9170f5e89da5e1b19116508d69388b8789d828528b940a5c40ce61ad3)
(br 97
(k 6 9 0x4bd050979bbfc4cd770769a6c4b89f25c838788b20e2061a9b69ae46390f45820d163dc3e6a4d9031d50d0eabd18e81a269d8c84bbfc97a072b0ee1dd2f1f08b66c1da6a1)
(k 7 12 0x20cb910350b5c5dafc59e1a839051730766a6c919a634d06276839b9475660e24649e0a8c9a72b1a7075c848c81295a7373fc9bc1421ccd69c1d3628505465ae8b0a13f90d2f45097e558c8bb2853617f0f23e5fc0c5f936254b95dc1da699))))
(br 93
(br 95
(k 7 11 0x9ea54a72e4ac8cd5c90313f1713ad1a19c4264a726ad1878b328e9ab460e255490fa4aa662e7f14e44ca74c881d05055c899133a8d24b97f94103f8db3366a64a783852cf448e7b670b127e925cd445c932cd8ba6c3e81fe0e43a548fa7d324350713f0f53b4c264a78792d254b929e3e4b62f19)
(k 7 11 0x4f9530f157130774f9561c52f07156464344ef0f34e3e13f0f13eab14138a5cd383ae47fa0e0df1f3fd074b85293f43c1da69b117578d14f92727c871728b3447fa4e6f8288c9a30f232ff45c839ff491168ba5442932b94bacc25dfe4163e2b68faa45c89d8c8993faac4f44ec7e6a47e4e1323eaf50d8ca5e1e28e4eca3a1eb70f0994a93e86c7da6a7))
(br 88
(k 6 8 0x10d086c15522047d28f0d8ca9c13e998188329e0a20a3fc51c3632a74bb5c3e87d266861cc8ba5c3e93d4cc0d3645c9921e7fa0647d478bcb4215321cc8553c3632bf)
(br 83
(k 7 10 0x232d72fc9aa4e17a4ec155224e9d0852694b0d8cb1c938bf17f2f868a94360ed309d4357e2cb0d8c8992e43992f192a2a9829192a5392f50d8784f94a9d1025494b0d69c7c47d175f81869d4b90a5ccd52787847d730708b9cc3da73d)
(k 7 11 0x4b4cd0cd40d36991038699ab91034c9332caaad061b1920a285414646f05fb34a14da644db4606d717a548995c93e206995fb4c136978384bc1da64dd0763848d033fd528ca5c9f9a2a16b9030fe69a6428e07195f89f25c30d525092a4fb4c40cff54942107038c8c31069982b5c03bb353ed34c903206a38cafe3e9d)))))
(br 135
(br 140
(br 134
(br 95
(k 6 11 0xc630a3ea70da2e4a7428fa53d1f0771ec87b4d1d2abb1472657625df6cf13398a5ab10ee21481538a72d29941b1424e6e418da177173eca7429173eca7408679633729cfb51)
(k 7 12 0x2ec6299e8304aa5d762ec41b1d8a12f2f2c59efb15b62843ae4955dacc56cfbaa95b9c8d32ed0e30cd347c4592ecf2b68f8fb12f69a3aed2a34c5095244992c747c4eeb6cf132c50994b8de64aed4653467cc4a5883429524bd4562a7))
(br 139
(k 6 10 0x62b1c3158e5dbec56d8a4b61621c955dacc22c835886f2054610652c2d86254875da9c538ab58843aac27c6d206d6ada0d8a14f40ab6b494e838584a98c96a6a7725a4ea1d76bf)
(k 7 12 0x2ec30d9e8fa0c116c563c4c858b4c4d8a25d76b30cf0da3eaecc21f58a31c599f459a653abf07d1769d43852c2ccf2ec528775dc7cb34a88b31cb318cbb5185da7d7e224c51f49cad29d2f626a717647d06216c31724aaed662ec8325a992669b9f57f03)))
(br 152
(br 83
(k 7 12 0x2f45d8bb6288585cf454c7452cbba88870caa35148ea7b6912e3455632aed122ec4ea3a5eda53217aa321d5264cd4858856186f2ea655d8c310e5f8cabb4c88330cbb5493d64c5c17642cf451d466a2ec8294339628bb3248294a64ce5a614b51d8643da48296243d45530d)
(k 7 12 0x13f54c7d0b34c54a16c726661a3e21a8b8390d7db3c5d90d6789c9528363b14314a92557630cab2ee0e10b63976a3186678975da55f631c4e54a42d46cf41b448b90e434d14b88b9a30b156c56381475b62b1d060c94baec6187dcfd8f0b4aacc7d98e33cbb688c50c58f99e5d967350852ee162ed8ad11762acbb62a171726a2968362c353210d45e86b118e1fe2f0b1354aaed92bf))
(br 156
(br 83
(k 6 10 0x116a1050a8e3e89cd48989aa245448f9f75f44b0cfe59cc747c64aed5213240d04651524cc1422d9ea16294f1535b15b82a7b1b0bb4ac7da70d)
(k 7 13 0x1412e4cf34c5c92a4b99ed110b618c56390d678cf216c38fa0c05655b59cf2774fb457630c41b459e1a2cf11655906c762c4c3158e24e4baec62b1c96b3da21a6cf1376999e28eab2958ec586bec46cfb4b89f9d4a1a3e978589f0d13ed3e771924368268a1c1fe3e56cb9689277da5d76102a394149b158eb3))
(k 7 14 0x8f98e5fa742ac30e7b4b9aa4ea711210a995fb14518b34b848d6c954f88296626a7949e0e4f49a9dd278992d49df69f20e5992d49df697061d461aa74485f166871f659a5c1fc8762afc1bd8aa74c827c87869c572bb030d2a7f598b112a59aeca734e1ac9))))
(br 129
(br 140
(k 7 11 0x8b8954cca38fabc29eb35d8c310ebb1a66d0975da8e3eff083628c542d66c729e618af142c7418ab94699146c310e2552e1be0b338fb3c57841abd8a13299a0d9e42c9d33d0e19e8b2649bb0e0a1362bc9f33d073322e3eb1d62029516834f95f3304ca6d0646e6f1f045d3c45ccd06cf51b5c47e8242c4de5b1f4c896c7c96c2e2e09d519ac4a9731f0a0d461a96cdca8a5a545414ec5e66bf)
(k 7 10 0x15162a16bf0c5639ae678598d66bc2c528a54888ea2e5f4cb157f2d1ae5f826daf172670d58893acc64c1c545338ea2ebf5d8d7136bf0bb4b849a6d7eb9266ab9ae34cb1ae89b28c51a565ac98fd0428e3e14f59aec3257669c7dfe34d0524669c7d9e23a832cd8e19e31e172d14648c51c7d06274cf23f0b4a851c7d0b9ba8423e9585b2433caf85c15af39))
(br 141
(br 140
(k 7 11 0x3ed2706d5dbfcd710b2c5aebd061b5e16272a76281174796ac44b5fec57db1c25d665397e6b92f2fd8e31c8fb0dfe31e27351a68295e7f853b151f4cdae29cfb4cc99913538a77db158f2b099d454e099a9ea31f0974fcdd7e27ca326651ac47d97ec5266117053689751a9dae0a8cdc57d1e0a10aa55fa5ea70d72fea2b11167d88553b158f0d)
(br 152
(k 7 12 0x2fd3d0fb5d8ab0b1a8beca13254e15629da6c5638b115158becc96b854536b12ec4cb157f0d0d32bac92cd8e08b31e6ea11165998ec96b8598a54fd8e26f694b5a26927e29cd7689668ba649f9661fe2e21b374fd8ec95fc2c508548892a6a22f52d32ac5f6166bb649a61a22a2bb8ba6cd316628d8e345174cb157eff)
(k 7 11 0x1f6bb0c77d97ec50d74dd7f0b04f91355b158e6b82cdaf0b0853485d93532c55fcb42ecb3649a625b1f5791f29c8fb4c89a3e25ca77daedfe43459c2c3453785a8411f9aa9e1a1170d2ce16c914e62bec2bc97a9ea78590d62c15ae1a70d3ec3ec50aa4d353c144154e4bdae35e6f0b22644c53c366e44d5621aa7699137d88b122408814fbec6995624d42a782b158f39)))
(k 7 11 0x22e829f625c9564acc2273950b3c16731858bd2ce0ad71f64363e13f54a1a978384acac225464e5194d9430d67810e4ba04fb8cc357e42c3ee16bf17e83907459f6c56384ad9e4fc7c146c563bec2a4bd2e52e678c563c1c1694e52b0b4642755218d2219f1936c165641c98c2c4767264a330563a9e4ed3)))))
(br 102
(br 100
(br 93
(k 6 8 0x26c25e822fe62950b92561f0d13648d075fc0c42d224c42171b98a4556c708da0842d079387d87a566223c8ba5c4954993b1d62b3)
(k 7 10 0x2fc2cd8f130d781c345f9ae2830343d662b4d730c4b9416bacd131f0b3578b36b8a10ea495121fc92a2542b3638a32cc6baa42adae40d7e9115e5f9036b857acd0763a865215659b5c28c7f8b966bf1274fd0f5684acfc494c344c3d66051c5ceb1b5fb1e630b1662a451ace362cc8f892accfe57ca60645d134950d21e43c6b91f339390f1673f85cc445d6685889d264e54ca58eb1))
(br 92
(br 144
(k 7 11 0x19634d7e972cc57ac4558919664160e9f1058390559abd1a45cff43c2660a87c7c41517074b8710978ba0e9b22e2549f4c8de8d5f886afd1f11f4c9170769aec40d7e2be0a2fc5091a5dc3c2357657c164a12e57a8457a353220f230ee4cd2e83a4f054581ed5e5d937071054d8af50c942eca18388d286069921a9b947434a183a2da6cf)
(k 5 8 0x206d316220723415760c30369abc22f230d348c1e06bf048942d34cc69a2c4697e69a6606cf))
(br 88
(k 7 11 0x32c5264eb314993b1c9f863cde0e4159e0919fcaf83aae93031ae41d8e67c3412791abd962ad236baa4132d732cfe132d733d3631d5219699196a98789b21e22eaf9189f152af83b2c27e46252548a94cabe0ed707f3e916b35588b0831c5ae994b883b5c41d16cf18e26e8b67ca448d3e22c45c9c9b67a654321)
(k 6 9 0xd70976b9671f0b319707618cb48e2e3fc9b18e8bb2c4bb5c2bda6639236b8559fc9f0c2af65c1e661329735cc32ce3e9d))))
(br 105
(br 100
(k 7 10 0x244a70a787883aec3babe5b0d19641d2e102508a196a146d2168f98a9157c0c25683cb4ad8590b4151b15d436730f53b1c8382b60aaf8f865abc25caf5691ec78590715ecb5d883a3c61abd8a20b2b4344c50d97b1c4c6164ae0b2741c151989b66a0a321d8b3186c3d4ea9)
(br 92
(br 144
(br 103
(k 7 10 0x9720e86a544992e50af426e1a15d4d9374bc36564360e8b08b528ff41d3612b41d1640d2ebd50b0c56853c1503359422b499932bd8fa4456aba43d03aa84baf461c0e3e4dc1848b4bccc4bb0c22d3b4ba9e1a6d)
(k 7 10 0x2940ff1030d30ccc998fa5c5093322e1a40c92aa4bf15b2ae82978fc1c7f8770da978f89523e869b57e2b461cf44992e4c9871f04bcfd861b48b99c360ebb10f0ee4094b1f8691f063409162528d11640d04da5255154c360ea7))
(k 6 8 0x19e5f9170320629cff33c53c3e1a40d0d48ce447d5e207517f8af21a8715986a9e1e414a324a4154eaf20a81c1e52a9))
(br 84
(k 7 11 0x26a86b0c30d2a8290393abc7d889618fb10393b2d7626ec33ed8aff0fb6197623cfb4bd8a6582ed0e30d130d53c3c30cfb4cd3a23ccb3ee1632c52bed8a49c44c3d4ec70ee359424d98e31d9626c9ba3e83b0c83b1c15f0799b2d3a09b57c1c49c99c1d5ecb5d8c747c8fc342448d21d7691c3c1ccd64358607335a1b2f43caf658a3c3d1f5dc1d4f21)
(k 6 10 0xfb4fc3e1aa721ac50810d6a553b1c6397e2fd8b2d12e6797a2247fa5c7db3d8e24a6197ecf81a74132bd11f4ac9acdd7ac36784bc7c3fd036188b53b3d3b21))))
(br 99
(br 144
(br 84
(k 7 12 0x35ccb20a25cb314a59cbc50c1d3f96b44619a23fd3715b0710655b5c828af83b2e669d02bcab99c1ca5659175990d13a4faac2563a19659a0e32dff5186c150f68ac412a87956d18384ce0f052a30f658235a3050f63b8a53790f0f59aec49c4eaa2ff82a1e08d35a1b5143ca589f9ba860e2524368f0509d4368f0f5990d11b979ff192b6658ff2a87b30ccb4e92f3fe370543d2ea7)
(br 88
(k 7 12 0x1c48693ad126ea1156434b4a5b075f94217e65ccca7126d1829a45f8ff40c99c35ae6590d14b039b89740c2fe66bb15a2ea1a65d2e0e79067a1a794a54226668c34cb5f90755869052c0d079990d2968e284d1679e44ea5a1e61b2938d0c1170756907509056b9255990543d9651e9215eab26f0594c9c495175f8852741e5664b9568e2fc21e6e539ae21a615fa5c5f85fa161aa5999371072529d9f19)
(k 7 12 0x12e9d0bd61852e272516689b0c89a9d3acf0a510341d1d4354a915f86921b295391d2872d20e8d5d8a721ea512925a7959a859e1273fc1c83afc598712360ebb046c3d66cf08d87ce45091341d5620ecb5fca53ad1)))
(br 104
(br 135
(br 156
(k 7 11 0x8d11e65aa41ed52a713a14ea32544496713468874fc4a94e659ec3990e892cd52bb089aeca713a3cacd1acf12a0f6a99b84b552872b6a315996a3a957d99632d5b59897d6d4f0b08711252a8df62ad0620c5190f5b5994e25a8d90229d4b5b51e26c5)
(k 7 11 0x14689a265abb0f2b1266147a7ab6a1cb57623a44e5abb44a740df5b9689d2b72d44b141468903db2616b13165a10f514b53a274414b18e8a3414b186d441ec95538955d8a521d8a588874ed744e89521d763160a28f830cb20e66a3a175958cb55331))
(br 129
(k 7 12 0xab23a2fc2cc9b997075fd46529d23a2844365ec912f59c1652a9236859562ed0b64ce412e7f6b99631497a8642ccb9bca57e25ec551c97a872925e5fc2d66152b342ca1a6f29314528ba47ac44a66e42e2ebfb4937094c9d0a1fc4ba3d52b11666597ebb05f5597ec516665937478b39797f0ba68628bf5dd4423d6297835ccd3750d3b5fca60e4ac4ad42b341d9f2d)
(k 7 12 0xa55f889598fb2cd765450b24e859e56227ca52cca7aac52966bf62cb442c7dd463a3ecd72164bea2b396aa4137549f6a318abf21a4e952b1a884dd52b13fc58952fb11a62afe6635d372fe17310ab7d91317e2fea2fb4e8598a7ace3b0509d3788d9fbed5229289afd4f96ca42ad1362a163150b253139685dbfd13053ace5f0b6487faec9b8be4a5474fc9f89b15f739)))
(br 100
(br 84
(k 6 9 0x35c81c9486a0e6b87b568c335c4be4b0324b0f59c2c3ed0f98aec8b91759a1ab10b1989395788ca62a32c6a2263514a4a895198d749890f44e9a8d12e28e62ad0a19cc3636a7)
(k 7 11 0x4c636bb2c446e630b05dbfd0b98826abb574da46cc61ea711b43d76131aeacca185857c2cbb098c2eba8686d23482d7485c3636a748ce448942458ab2bc2ae2ebf102b30898b986a12a2790d75588bca57e91858529c48591794aa2912cd7642c85a8c6b9672709624ab39394c8595a232526168559a2d632d))
(br 140
(br 84
(k 7 12 0x1426b8ff59c946b89d59b0c4c451a0b5146886acd42102a8cbcff4ba9c12d58d1dfefb14a0c5479966bd44a1379512cca53fc859765290b599be4a18b4b14a59a4ab18b8d72cd870318a3ed1329c972cd421338da9cbb1065390ec510e9d9888f12efb21a2ed2f8bb2c62976b318a42cbb1ed1e7d966871662cd763ed8a1feacc354ea3a893319659c5c8e8ff8695945e5afb1064ba9d630f)
(k 7 9 0x44c8da9cc514a4a56642d122958a678ab112c542cb42ccbda8852e26cf9c9133fcada73358d92912b4196661b3e069d22e81867c0cbda88a4a1b4f21e45c5ca39fe87bec459474adf69d1f68ba063ec629668ba48fb869e65ab1))
(k 5 7 0x11313f45e16bf0a7acd270514f96952fb20a5f9055453a54a5b03)))))
(br 129
(br 84
(br 107
(k 6 10 0x28c378fec3314b196b449688d2b447d622bd232d9484ac2c1b51f51b1672c9186368c325caf9989993e8fb0d0e3154614a4bccc3249796a8d6319061a5c32e67234e8bd10668a5d6321)
(k 7 13 0x43c9b1928ca4268c7c589a22426f14fa8c3d0e24e8fa4a8bc855eb3046c8d0f6899248d0f90c1c4f86489f2bc978c9a290c7cee11f4bbfd3647c90bfc8ca42af599294860ec30bb3155e10f57b149505dd45ff058c8416a248abe526882471741d5f291fe27caf87c656248c4f95e94c1c21b0757ac48ba0e43d072672357aee42cb))
(br 93
(br 104
(k 7 9 0x47c7c5cacc96a424eb2c4e61e82905439214bbfc2349712f294e84bac65a47d0f90c1c6582ce428d91846acc8399659c861e12158c7ccb2ce0acf083a364a46e522a325246506a3294e91f43c87a3e9729f1706b9d8be13a64d450f079688fa6c2356667a0f5122e5999e83d0e42bf)
(br 100
(k 6 7 0x2bcff0cb4b8cb4155e22cb315ecb588851b4b10a5a888da09857f2d1724a9362c596838951b445cee4acb57e91)
(br 92
(k 7 12 0x28297246829235fa4422e4f55187a5c4f84b91b6757c8c458459c52e2651acf6589b0ff4da5c25c871b5328ba356625c25c8d82a1ecf8f91f059abd2e46c8c458c33c93d1875146c3e0e10e7fa0f3321e8fa0e99286839435293d91c5d7f21)
(k 6 8 0x22d2b2d2ad0528291aa247d0745e5abf17e33cb3434f248c4cd7ecf4ec6467a0e116974d887c944aa5d6633c0ef4757c3d9620e48e2e9b1074994b4326692933ab9238bc657f21))))
(br 100
(k 6 9 0x42cc51ae2fd51284a89e616284bf1e58a35c9b32c659848b58cb4126629b6524144998b396b8b129658b159691)
(k 7 11 0x2ccbf314cf0c3598c367a7412e83afe8a13245b3c48ca58b932bf1234ca2e45b2e5a10f52b2c998994bafc41996cf196918cb67a763248c4ad1620e8b419aecf107558974dafc35d171af27466461f527838a19ae8ca0d9ecb90ac424d7e314cf9c9070bf918bf83ac44ad074191965a4a32d3220cb310615c874690d4bb2d0745b3e42b9))))
(br 144
(br 84
(k 6 8 0x14b2534468c7c68c1c45c7752a0e0ef4748d0757b2cb3aa251c992a2a3c951757acc59a6221a8fabc9d1354ed6683d451aa7)
(br 92
(k 7 11 0x22d0d14e29c8fa1a976895111f436a29108ed0d0da89419e9418f9e53e5453d4341867983d0d16710ee59916167413c8bed15550da59d04ea12e59d04458d129d66852467a09f6597e344ef4314e68c7c9d8458ee9741c6da0c34a0a2e1a49f6886d53acea28d)
(k 7 11 0xbf0b2b332cfe22cbf116cb389e432c65a74e20fecb2ce4e9912e33d962652545d7e25d2510f1759c642449d236722b6970e24ab3c4f84f9dd9f130b112e9d3b8a1d652b0708d4b90717c7d4fb2c276862ac9d9a83ba74ff46afc4e8972751ab33c8b329c25d9625c87598875fd0c2fc8d9e92217e471f483c7cb33c85398c5f94e4b9c53b351662cd1612ecb2cca74ec9d32d1)))
(br 104
(br 156
(k 7 11 0xb3865a27230f2b34f89544c7967c9c5489d3ed464a8b327b233c83ca7c44d1a9d679dc9a89d2359e50d1e18a5f33e264c44eb3df627c28f3d3150a992a566870fb0f243aceb65c89a91b1f26afb4a9969711a19436a1ac912e8d4890d2355225c44cbe512353aa7)
(k 7 10 0x8d2f50512711a3cd464a9d1665f88f10ebf0be38a5d3a4889f13a48a5d121072ce8ebf1664d60eada7c8f8cba1943ada5cf220e36966bf0b3a18b3ada5d932d097448b32fc9532d3232d921572d19653a5a9917e5194ec948843a5c8598aab0a743a347d8c62fd8a2fd1a23ccb2fe5a994e820e77929969f0da4b5514693a2752a2c5968f1464a9516495182a9d5331))
(k 7 9 0x15b59d2f418681852b2d0cba8ab656cf30d5889dd6459c5c53846a9d2a2cc46a9d0f310a52ce2eb154c6498a6a504a0cd65a10b4f52b311624c57e56d672d8b862d04a08a731672918686594e911631912d22d1e5750d53cc552c9))))))))
(br 130
(br 104
(br 123
(br 107
(br 96
(k 6 9 0xc518b1b1222f6b25cc7c546468fa4f3113b4ba0646d0349d0b9e90b47eba13b5194f5186ca4a6842e529113b53a64b98681353653d657b21)
(k 7 13 0xc924e4dac44686340d36bf2b248cc948b145088d2067f0f2c556962c7036a657e4c59206d4cafd36938b12b45fc2d8f2124a8d89f8f91f4944f91f4852d4b9c68629d1a2fca78592309fa5a07252772142d062b2a49729f10aa711a93a5d1613f64c7ca4923a8a3492c9d461a47b2460c625d4512850de7f87b9f88f1be4656486da5130327e8f88fd6642544b6ab32d449694fc81c351f94a5d36b5))
(br 97
(br 96
(k 6 10 0x3fc868acc857b0712737837d3427ca7079a89429b2ecf41ad3e4854e1bd36bdac8b91325486b26d73414c5ff1f)
(br 84
(k 7 11 0x11b379fe6d19e628c53bcb50312d449372b59ea12620db312254e0de8b67b2c4193153819f599b86fa7a6e5a8185454f312b2971374592ecf65c34534accb51226e7e53426ca69beb665d444d9972d988909dc56cef1b0ee1d61a96a6ccb4bc7c1218688b32e5aa1ac87b14e90a5b0b292908832d66b96a2c9092e45b2cde1598688fa9ccba6c842ed0e4bcb59307)
(k 7 11 0x1360b937a6d771f11fa482a262a8e3f4920f293784d90b10362a16915fa8c4da0ebbac83b90b5fa8d932d10b8394e2fc29ea29393f4c4cf4dcdc2b264d6ea240c4bd453693c7d461bc97a86a712e1fea7468974dc7c64c1d7721)))
(br 127
(k 7 12 0x23e6598e67aa432c40ed247d7665a2447d2e5d996b95a895b1ccb5485c9771f0b4cac4dae57e5dc3583410c95d853aecc729a86b2d5247c5fc358331086a56a94d92b6384f8c14d86f5384a94e5ca349b4bc7d761ac7b24abb0bb4cd44305322f50d5ca6d7e2a409936a3576235515345454e6d54cc44dd2b54b3d9721)
(br 92
(br 103
(k 5 8 0x2360f21098a14216630d4db041172915b21a1a1693ad42b50d21b5d94a422144ae429332e62a9)
(k 7 11 0x9dc344861b4315a1ad1a4ec9b49d6a09346a5e4254886a6c27cd64ed368d60c7c94a4e6088fa368a2a4919268d90c1c1074293646aec23485a1a5e42097499768d42c4b90d44a6d6a0ba8fa6d0b131485261269125298a2481242988c6854dc3424e5626c938f835a1a8fa6e5223e8690d49cee422168fa429398a3582bf08d8388d4b84d92b46a4e975a80d72146a5d52cb))
(k 7 10 0x35896ad4bd45c1c2253148464a54a6a42a78f8c929c23ccf23c960ebb0855f897214cf6090d18b2d08fa5c8fa5a909bc3ab3d5acb5484b943152cb37c843797f0b25b230be5498248d3f968971326f90c7d769b)))))
(br 129
(br 107
(k 7 12 0x96ac491b142fd670b1464d841a5ca31238f9214a48fd25192376da3a6d620de3f9129b09e5a4fe0de7f50ace160b94bd0c8f91fa1a174911685a4f290a4a5e3625d171967ad44fd7e1475105b28536938f84dc7c49afe1626e4de3e8ca8d8a20c94a32a10838ca8d9ec1)
(br 99
(k 5 7 0x4744dd665d854acd9ec315165832d53519293b2fccb8c8c50a959b3e56ff)
(br 103
(k 7 10 0x697f9862549723573210a4972ad8fa44465fe2868cae4ff4b8b91424bb2e4eb510649cff30d425186b5cb042e4ce3fc37b0cb9438952e52e3fc4bae44bb0cee2a2ff29247d19a2ae51e095d250eff12b43b0c46ae56628aa4aa2690469dd164788d4bae40ba671dd164341be5b1f4bb0d96a9)
(k 6 10 0x46ae57630d971f182162a96588ca1ccb0a9534c14392125460a42b94bc7d76ff1215c84bc85fe046502bb24d7247c5dc65fe975a886a3e9126e26c938f91f4657685ae45d98a314bb8cbfd82bf))))
(br 99
(br 144
(k 7 10 0x12b15b0705dc1c95b3d524ae4e2930785c74839491fd661565d3257621485a4e46a854e1299ba0e24ea1959bc5490a2cca99690d2b44ce0e95975435967b0c06946c1ea2938959972746421c32ea26986aa56208d8cafc54632b32a21f49549c1c8c8b5264a9a8b2d762cc93a670723229d522ba69464a9a4cad9eff24e0ab1949d6241c4589929d6610ab314ec149cbc5995649afe16d7)
(k 7 12 0x2567da4e33c152cfa4b1467ca6269107d98a3ed5134aa6925447d8cbfc95a261762cd4e08553a8446acc94bed9ea9a4894b3e5ac314260894a92974b5620852856ab33061612d51942c162b5c838a95891322683c9c83aa5763047faa58a47441d9e3054e2ee5ac309119e87548c14b58b1394833ca74eccba8aa46299e8e854b161ac10c95449122665aa576588a962cb6630f))
(br 96
(br 135
(k 7 12 0xa742cc513e2429f8397e899214354e27a8694140ab313439137f80ee8d86cec2a61b1f5caec52e52ac92714f3117694c4d22153317f90d1771f5cb3c8d91b4ba165d850a0d9e21aa123a86c7c4c93144af54ec3)
(k 7 11 0x13e9121ab90de0e63faac970da6facb0c0de4ba9e3e46490c7d76ff26e26cc52ed294662621b3b2168cc7d724ad2112f197fafc14e4bd64b93fe3e3ed130ee5392f1f9484697a50b0cb98cb3ca89274652906f16697a8c7d4e09b2363e50ca436c659e2cc8b858a7282a8a7e0b729aea8d8ad7))
(k 7 9 0x17b3141d1f24e4698a23d076191f2fd0720e33d0e27cc93bc4d232d0cb4591f41e7e2cc67ca6ba30c428c38fa9ccba888741e5aa90a732ea22e4a7a192d32e4a30c4ee3642ca99fae63e0a7a1b0c32ea32783c84484f63fea2858b9658cb1ff0d24e5049fc85731f08759a5313172949279091da8c1d7649cff196b924e89ca59eb5)))))
(br 144
(br 107
(br 96
(k 7 10 0x61b3c14e9d2f6b266c7c31d7a14e7b99e85a85873108b679265388ac7467b364e474cd85ae49493209af733c4cac44c8e246d4f514d8a70b9429029719e8b1625a972792772985c3416acf5e8aa9c53a9889d2f45e88527432af58f315397319)
(br 102
(k 7 12 0x83a0d0b26e1a25d5a48d074c5429920e4d90b26e1ab509b137390af5e87b63a668e4e455a65267fc948fa1a216ad5a87f26c2bcb159c7c63a0e2c4a159c2e4ac90af588af1075aa2d9e12557c7c4ca4ab124a49516cf93857c9616b9)
(br 99
(k 7 11 0x24cfa525230d4944ccc43e95ac90c992c9c2fe4a0b33e9230d167254c68e29c5797f254994941c488a75ac353116652e0f2564c2c6592652d3b4ad4e6492524c57a9c4953ac98589196685a2a7d4c56319)
(k 7 12 0x24e85ae458c348ac645c9331f23e2c4b967c944653a15ac90af59ae616494534fb19588929598ca8451e1a56ae59eb521a1965ed250d4c5322f54e33ca30cf9c8bf4ca764a2f4409ff252164dc356a15b4909d4acc50d64849ceccb12e8397a56a2c1e6ba20e8b5aa6233e4b2714733e4a12e8399e8b5ac2d72f7))))
(br 101
(br 92
(br 123
(k 6 9 0x11508b698bb5f90b49d5f070c250a622a4bd8f85a9348595269ca42f52b85952699861a97099c35255788b12e22e0ec3495522868b20e959164baa56acf)
(k 7 10 0x17f1f4b916cd0bd0dea922d2e25d7ed307d8a89190b83abd9a2fc4c92aaf69ac49297e2a4d30af93c961e2cd157f833afc2a62aaf0f2579a6978f8a912e4f95245c542355e45b34998ee4a95225d16d383aec50d1945a4a25c4652b4bb0c3ba2d5222d255d82055ea121e9325c95a3283a2d6acf))
(br 100
(k 6 9 0xa983b4c41c254ad54cc44c5530d7bb0c274a75a8b513153aa5ee6990d09d53a5486a4a7d5dbfc59a0e15259c7d5a1f42853b0714e5dace4a14ead8c8f71ef3b1627bbfe1aaf)
(br 84
(br 102
(k 6 9 0x25c9993b072aa8a93330d3a41d2720e3fabc978fab42cd5e638418a3ab2af50a74b183c94578c7498af31d630d)
(br 97
(k 6 8 0x23e4e82552f190ce3b92f2b67c0c19f598390712a22d42cf9292f4dc33e6e33e87593fe1a1bc3798e62f7)
(k 7 13 0x83976c7116cf21a509513dcdea707bc34b5638f72ec50ad495a0e8b6788caec436a2c7262f7539a46980df3153b4e0e43431977317b90334c98bddfe21a988ff92bdd9e9b11d23aad13a53a86aa2cd0733ca10f722a37aeccf0978a9a6a7a4ab63e083ccc9922d5abb2c44ca742cca1639a6a78c8a75352314eff12341d625d894c3d075389741dee4cd9f1d8684eacc568a14e9ff071427fb3e4aaf)))
(k 7 13 0xaf3fc13a5ac9d5ecf14e2d49d11aa77fb1c1eebb12f83853c7c2fe8e8a977073de62d34d91524a8cc9d4521a8c88ed25198394567a0450a3286c8d5e1947d28424acf7ba069b2621f53192c9c5a8694c5762cc694c58f1922a1163ed0497a8e93c9431cf643a660e08727d324ec9662d37f92720ed30495a6ff2c90711f69bfd329f20e133079283fd330786abc92899838a3a661615e41d332593b1d9ab1))))
(br 131
(br 92
(br 105
(k 7 11 0x4bac4bb29c5499acf0bf56856a2ca99884b94e8b3e94912f4feca536673108b99bfe1a930a0ca50b05dd25ff3386abc669413b8bb186970bb25d87454a84ccde9b0c29726692abcaf84dab50dacab6a754c7c5052e25ca915e5f9844c4c23c8fb154988a99aaf25d622bc92a4c549229b13686a2d9ebd)
(br 93
(k 7 12 0x46a44a93343366243c31afccf3fe1a3fd1d23a0be31a5cbf86bdccda4a1422cb58e95a25cbf2329f3ea1e17f0b24b2716b437ba4c4650b21e7ba369a3dca956a1a13f3f3059b1f2865691a12e46d0d4e466821f666928a4ccc8593646c959aaf)
(k 7 10 0x13153c550b33e3a33e1ac1041a4a216b327d6a15937ccd36af05e9231bd429b998b30df0d286a5a92a157a2d9ecd10d2f53610a952f61624a9b05326d52434a4c756a8b679271523b97b0b07554a6c2a43a8c34337a2d86f7)))
(br 86
(br 100
(k 6 7 0xa909b69bfc26da64964eaf03baa5ee42ca72758e23ea72bda6c307f5f83fa8492a758e69892a74929fd5ecd)
(k 7 11 0x2bcc333c2931d26ca4bfd76232ff6392719e9b1320f34931d16ff698a152469c9463a659ab102cc9b92abd9a2cc935a85a936cf136a712566abda629c8abfc2ce166793acd2162cca73dabd8e1dc8726c6390eff1a64cd2a92abc4d9fe514d357a9d7629c34ceecf1a6af0cf508af29da759041abd3a2bc8fb4d4e31caf06b539334db4d9e12fa4c75310d633d3645d65ee6f0cf639a65dbfd86a9))
(k 7 11 0x3043e8af5392a92aecb59763e88aa84a742c4ad42cf6188c99f4b27e29d25a5c2d5ec7067aa4c926e4dd9ea16184e96247c4ea84af67aa4c992b340932f5a7310c734d4e2530d5a8bb21a934cc742f426576950f6c769bfd62132cd0954ccc4474ff25c8eaeccd4cc342edfe57c658218eff10b868639667f18f0b50b3592bf)))
(br 134
(br 95
(k 7 12 0xc71499f947918d39890b0cf5abdc9fca44d95e91a663a0cfa4b4dfeb12525a842d5e26ef74dc7458976ff3353210b310a194c74ff53b042c4995789b2630b488ff6093b2ec9b12e63c2d9ac9206578cf60835b05ee5d853b044b99e1354360bdd360bb42b063205da5e8e5567ecd3040ee358d29733e921de9a25c4b99e77acbde1633c60c7c6099e87182f726267982a706b17d226692b0f76730a5da6b9)
(br 89
(k 6 8 0x19a2bccd2e61e23e9729dfebb0ad549478188588b4dae44590e46c46cee8b9baa59acf0ad89395aa59e1feb11fe3366ea9a88ff8c895cfe16c7)
(k 7 11 0xa709b4b8a760bdc6092e43c25e86f75381dc79205368ca5c25c6f4da32c18faec2773f4b93f03b986764cd3b7fa5e3e2770f27660c7d4ed323225c7fc64619de3e0c33bc0c55d253babc3fe060ef572d59a97057c2d06f715e30d2ed39581d5521be4a50d373fd1617a50aa48561bdcab8978fb4c20475379472af4310a3acdd16cd4d8c12568fb4d4ecf)))
(k 6 9 0x4e97ad31825da2a3063eaf30c69982b90b98d860a6f1f33e06454cf3044bac5a62d49dc558e274ad1f44fae576ff)))))
(br 140
(br 129
(br 107
(k 7 12 0xda63ac4518c3162b348d8e2c4a318ac79ca7422d46256b1504c363c5485856a062a27222caf9ea059e45592022cbe7d2f51232d3b1527a9488ed244f964bd14d3e93a819cb3d4251d0b07d92b3c5ea3b6927ab687115e833ec5562b514212e51ad5120da8b30c8ead4e221633e474f1325ac7d0604d4e98b819b89ead4ab946272cf5ac3572c1)
(br 95
(k 6 9 0x30ac430d969b923495377fd444c8615c9864edff15172284b94ba6e2ed1f33c91a77157fad41414f502b50874092b334dd724ed414ddfec1)
(k 7 12 0xcf06198e9baa4c1a8bfc2d4c17f899b04ac8ff4bad59eb91232ccc193892986a9454c17f85c986a93059e256ff63b148a84ba74b151e8a2cd1525d6a2473313a629626d162b593862962af638508daaf27449d5e0bb2761aa45092e2e4b12864eb5679150daa2a74a295e8f8c52ec57acd23a8a2a0ee8b67aa4629768ab1c47cbb9395e6391f4550e1428767ad5fecb)))
(br 138
(k 7 9 0x47c2d63f0714e4b8fb41c9758bfc3fd621722e52f1f3fc08f45ae6670769af418733838a11391f7233eac5ae14e7dc8dfec715e314b96797e205ae2b2d75e86195e5cb3c162af2e68b1f1965cc9da6314b51427d1962c4c162867c4d2750abcc315a4e8930c2a75088f11f4f3ed62204bd60b5d8f2b)
(k 7 10 0x6597260c7c60b3c7d97e2fc5152758b3e5647e1a1625084bac5aeb51fe62aa45494233caf16667bfcd758cac2eccf6189cac5af0d638939af5916946ae447d4e5c9572bc4ac7d7f4523e618cf5c8132a7226a36d14e6798ab96bc35831b)))
(br 100
(br 152
(k 7 11 0x30c69bec41d7641da6c522a3ecc335d820285f7155f9af3f66acc6684552d335530769862982d72a5ef2b13318ac3838d31a6a91865fb04699665fb361e4ec5fcb4c12a434d726b97ecd7bc340c34e91530d52ad0f75692742d42cd8384fcad13f3fb3543157d91512f569ef0b15a4959b276b82ed66539eea934e1ac7)
(br 148
(br 134
(k 6 11 0x2cccb57986a917e47d3717f3f6183150b57a44b56bc0c5a85c9ae912d61654bdc10762a45862d572d314e3dd8689881c2daec117e122d74d9522fcc735c5c850cfd4f5f8c16bbde162e5a6cd)
(k 7 10 0x1f665849d074ad5ed362aa41ae87cf58221f0724a5ab5d9ab3066a8428586152a157854a859aad838a17d87da8433692ad12d456930b49daec70142b357b2cbf8f90b314669826196b1f13f4e89b5a93f66c95af03))
(k 7 10 0xff43c5490f5998f131766989522a42d9aa163bec315ee4f485b356649527256a4a4b0b638c515f0b2172581b5c216b36386398253d5e1834f81c2cc56b8cb2a465b4cc5878d3186c5152cb0af6089162b5def0d)))
(br 96
(br 152
(br 134
(k 7 12 0x3fd072fc67889a0ec70eebb628bb30d66334b90fe629515da657e2733b2fcd32ec871765fbfcc30a9314d3abae54f0f1ae1bca8a657e538d30cd44932264c099b335cafc4cb5caba9d260972e4a36b89b907515fa6434cbf499fea79d89b31cc317294afd42f7)
(k 7 12 0x67aa46298e5f9871318e5f88b1fcc743ccd216c3598bb30c87acd73070284fe6397b15458c719e44af4f761b5c2ccd731e4e2fcd7146548d733d7a274bd63a8466ae62afb1ae17253c1c2a52e62866aa572cf102bf24e5e8812f6aed717a106fb5491314ed762b1e2a47cbf19e53a0eb90a9969338fb15a62fc266a933d724cd7e31d4f0713218ac753b5def2b))
(br 148
(br 134
(k 7 11 0x15e61853abccd30c6785d53ae55215756d4f4ed4eb96986388b142a743c4c2ed4eaf19e1767722d4eb962c3c2cd5e2e59e2cd8e132cd12631cdf1d5f8b124c499375126f0b14628d32c56bc0ca393b42cd312a9b8e8776689930c698af4d9bc3348799f4f3798653aa44c94e6186f14e93699dd7240c6198e20c713bd4440d2a63c2daef7)
(k 7 11 0x3ec67b142e60e6bacc19ec55482e5f6cf0d34aafc5f99e57b1462b5e3614e5cb5def2b04594eaf3ec29e5fa1cafaec4c958a113a21d435d8ab5d8ac70a123a95216b90bf4cb14629722d566368990dec34ac7daf03))
(br 134
(k 7 10 0x31c14ebb8798eb314e1eea731c33dee9b16653abe3a28ec714f0f89b141a6a714ec587889c3d0367833e6e53e369b276a71034eda72b7bae46794e33d2f2bc57d3e162bd8a2d4cf14651d7251d32c506fa7c2e062769ba6cc542c44a1662c6c62cadeed7)
(k 7 10 0xff29caf15ecf13d5794e67869244a7a5620d4eaf63b149e98a3158e2d448a5444c48c9e7a85a8414eb59e857b3cf74690385ae453853a4446ae51663b1656d706291b5cb3c31636d79584b4a16bb158efb))))
(br 92
(br 152
(br 102
(k 7 10 0x1a6bd069cac5497b3f7db3c17acf4597608b25e66bd69c1c4fd16d719e33d1623ccf698bb33c45946d79fc9c2ee0e19ea917e67b4e1b0f0cb5494b1ae5f9251274f69a4434e9f5715232da70f12622c499bd361029b5f85fa4da62a48b65cce1af7)
(k 7 10 0x18a54c343ec10f074688756aa67f150bb216858684695b0732c6189b4ad9e43d334ad970d54bdc8f8cf43d7a0959ddee0cfa7a56f742c36720897bc346793f83a1f455488d09733df695ab46797e19e7fbed2e12e23ccf45ccd0f83af62ad3))
(br 129
(k 6 10 0x33cf716a5499b1f048a5cd37b99e43caf256cf548bf12ef733d6a166af2fccf66c3418a85a1a8aabd2228c93a1691668f733d2742d6ad7)
(k 7 12 0xf748b4c7d88aa1ebb11f23caf5691f3163ad33360e1576790719ea165bde56a921e11b49d0f67a8493a1eb166acc25ca733c67abd5241ca727233d9a776981dd229733c2bccbb4ad434e7e1a6918399e33c67c2c8399ed345b344d91e2ecc33b91f32cacb0d2e3360e67aa5ef0d)))
(br 73
(k 7 10 0x34c62996a920e8799ab30c514ed3878bf32c26d3166b5def0d04ea2abf08336966cd6bc0c17e17e6d62c5424f153e99ab3898bf19ab38688ac2c1b47d8ab15276b89d12a4554262c752d13b579ae96c360ec7)
(br 145
(br 103
(k 6 8 0x12744cd71aecd15e899ae35d9a4b24e31e262d5ae35c93952b36692744c81b5c599aecd1392744c5ab5c6bb349765226578b56b8b335d9a44caf35c6bb349663)
(br 163
(k 7 12 0x12718f1310331c7765abcd71aecd22618e54b2cc5579ae434ad669132bcd715a86b36ee7522632cc54355e2cd9a31dae6922618aa94355e2cc63b2d9a24e62b1c63966cd6b9132bc598c765b348198e31d8ad7bb887c4caf0c765b3440d3662b5c4e7b22618ecb20663b150d578b318ecb668cd1066591b7da4e62b1dae4b)
(k 7 10 0x1132bc31d96cd18ed724e8995e12763b2d9a40c62b1dae7b22657849d8ecb6690319662b1c4d96acd6b92c89893b2cc5579ae32cb335d9a44caf0c765b346698ed725863c4c49d9662a1aaf16624ec765b346396a66b5cc617649d2d63c4c62a1aaf0c759893b1d96cd03364a5ac0d3662b5eee27)))
(k 6 8 0x62aa466acc54a4e6992d2261f6571562b1c264b56bc0c628d78185456ad77b8d732c544d732dee9b2a59b0d)))))))))
(br 96
(br 107
(br 123
(br 100
(k 6 11 0x28caf4e531041afcc324d4a46cafced461f4712969da0d5e2bcafced4f350a714e19682832584ca8cc3256a735aa481852afca74995f0b)
(k 7 10 0x1514dc845193663a07290d131caf94d2c389a247d12146d146a6a11f5a51294b453741024d1ab9988a8a348198f0b9488d8934c91b68cc4544fe31ca89ed1a40c7b1a263a4e160ae37c0d37291514dc866e22451b44449333509340d465786b5ca34c51a24ed06574cd4aa6e82bf))
(br 129
(br 98
(k 6 7 0x264d11a2459460d68b5c857cf4b111668932a341c644a4af3788331c9ba8d3206d94a0c9b93b94a8da2bf)
(br 103
(k 6 11 0x66a2490a5485a0c2528351c8c46a16bf1125f8890da579625a94f23463519f6923885793eb513b90a5cbf5c82969f0b16fb3a0e10ea3a7ced0719)
(br 88
(k 6 9 0xbf8591d8ca0c53d5e15e9342c3ba6d922769342c9ea6d7e7d10b4652e42c8ec657e990831c67614f41abcbf8593f53d4715ea34f536b5)
(k 7 11 0x27a5fad42e6329f16a9b17266aa42d6928c8bf30d33b689f0b98cafe9e465234cdfea304dafc3da8e3228cbe4644f93651cf44dafea23259b1f232464b53363e12eb326d7f0b112688b327caf13e57d2ca323e47e8223e6b999a29715e2be9690a0e3229e6f1065199aaf14166c7d922772913b137b6cae528d26e41c4cd4f3ec56764dc57ae657192663e9a23984d20c94a555e9b1333466ea7c2d7e93))))
(br 141
(br 140
(k 7 13 0x9f13ebf1732f09b2ce5e5fc2c4d8b54f52e17c2eae5471f15753d3e14a549dcbd459372e4bf08b9996a1328babcbd214b85fdb53b13e459354628cb525e51d3d5ecf1364f95e1a2a5518b97d8a30eea55fb143ea622d54a2fc4fad49b8e2979d89f28c972fac44ad2e10e58ad4378d62ce3e9742858ad40d67d97a5d7a136b1116c91bc484ba58a5d5ea7)
(br 100
(k 5 7 0x4dac48fa9c5f8b328d1f4491f2bd4f35276a78b38f8a75795b5253d9092f53e630b)
(br 95
(k 5 8 0x51b3c16737526a27f0d16784da492a9b136133311134959c2c4493226e4aa6c3b8d24ca8e62c5)
(k 7 12 0x5195ec5146cf2168f9620b1a4a559e52d2f44890a5ecf688a725e26e42cf19ed191a5c2243e94e23ea7449fc53845cbd1319e8fa8d133514e58a6c22e6e14e7f2be970b9c8a733cb92970b90ad44e59e588a4b3d9a19ab12931529e9c88ba4b3d5227ca31467f29c66b3c2f536b1a8851c8b52ce445845a94a346d258afb))))
(br 138
(br 99
(k 7 10 0x51a245391b23226589494a54e21cb129d12b50a3448ff538a5162a75a89da8d1a12f5396a24cfb3b41c642350612645a9432a454e25eb5126b1126a70c346a32a344b244291a4a420d27193e89328d12bf11222cb10ca31512a33485391941ac4bf4297afb)
(br 87
(k 7 11 0xb394c8c94972bf2162349d913a59fc2ce970b1629b9c8a733cb3948cf5cad44d8599064d9167f328b322c66d04e22564d916a92949153b2424c52ac6a790867cecb329c3e8f22e5028b518a5256116719db3c58946a75a818d073b0fa9b2764da7d2b14a28eb93c8539728151a2e6719)
(br 81
(k 7 11 0x9b11acf1f645b144f9223ed9a892822044d94ea964a324b4c927741277192dc7c14e6526c22e7698a244494f4b64853a6c59ca64604a5519da256ab311241a2e5a0ff3328e7f9532d7d9a422c7d25e3229d921f57e2523fc4c44cfc5498a8cccdf693)
(br 75
(k 7 10 0x16d6645d0464b0c679212fcfe58ad427ca93fbec598599fc3f96a89a484596ab3388c30bf858feb53ed061f6935c89d9172f3fd4f4b0c94d8fb2324dcecc64651f9592d59c9fceccd5489b20ca75e88c9867da245485acee327da0c46526b94f8335f61f632cf16a4f99a890938cae47f88cb3cff2ea9d1733)
(k 6 9 0x1929b29c53af426d927d87da6d9aa916a272b17da7c52cfe6784d9fc936489f7d8cf1729f14e4fa0c2e53e4d88ca966b53ad44d89353b243c89b66bee668b)))))
(k 6 8 0x9b99b3d0b13685afc5893385b2427719538a926e958b59d93b99c65624bd190de5294eb509329e5e1f55ec90d149afe16c7)))))
(br 95
(br 144
(br 83
(k 7 14 0xc90fa36c641f46d8c84dc650b570ca64d24a113634d7234e5227a94b4d0b3de931d0504b9526bef747d3685c4c1ae965da564dbfc9b8bba199208151d7c690ca3dcaf2eca3a0a652916ab93253685818dfe4d9f43685d9b53212e51dac6323ebb40ae4154e61cc6b1dd0a36a963223e33cd29487323e6d8ca940db1907b98d26b540ae5a73b)
(br 104
(k 7 9 0x3dd312171d11d94898a6cff7b8a53fc428694ba6d9f37216679ee28e995d852bdcbb94c4c7f91f26e8e9ff030851e53610a9ba0bdd26136851cc49c0c4da5d9e42c24cff42a6c3fd3b2689b36a3576b9)
(br 90
(k 6 11 0x24d1909126d62499ef491194a66e25cc7a4a9425e2a4f88725d9e2044da7deeb90819423ebde7a3dd0b216595889ba865234d0b5cc746789b58951454cf5cbfc3f8f74da1713)
(br 76
(k 7 12 0x2d73f156770f655a76c710620cab6387ba2ac750d4419e5dae67633cbb898cf2edfe8d27e33d4623e89b351541d5e2767fcdc8e9feb181844cb98fa1c8ea624a973075d8254f293172a1aa24fa15030afa46267fa3a1b573417ba6c2eccf528cf23ebb5c8cf172bb988506a2bb2c45cc55ff191074fe622559a899474ee324bd0744e970b)
(k 7 11 0x1723fbdc7f840c74ff4aa2634c8d5caec4ed36b10f7334b99d8b91a65cbdc4dca63a2e45da2b197f8f708db363e8a9ef5f89a4c2ec2e4a14dbde3a256f7172bb7f9bc15e3dd47494093b3fd8e119579469311a8caecb14a842d1928d029320631aed7221667a5469ae428592456922ecf75ccc431d37948d35cc743d8d65d8f733cbb2e53669bfcdf33)))))
(br 140
(br 138
(k 7 11 0x5b4a70b5498bb4098e4ac4cb1d4e7d1364192e4385ac1d3e638850c6af27c3db1d4ea5106539473ec8318ea752cc453cfb9d9413ee9228c31c3c9f06b9d9f6c753bfc4d8a4d3c21c972dcee663fc29cc73b5a91f40c8f9ff675187b3ec5da065f2ce999f65b87899a1e8d0f240ad53eb9)
(br 129
(k 6 11 0x21d370bb8390709bd3cfa4c8c5106cf68d454a2173719e54577075ccecab84c9a3514cd2e0fa689dc59d7697879412d4d183c749b9764ed2b678505729bd463eff)
(k 7 12 0xff11f7fa76a525ea8818e3453f37a8a944dd1f3bae67655c8590a42d334bcde631b06d2152d1565da3f1d05f1dc344b68329ea33b5287db14cf14796aedfe2c4c512e0aa7ba5a36a70fa5b4ff0ef1d4a87753aed5e2ac871dc9f25c4093e3ba4c24c831ed024f8d33b8daa707720c4ecaa7b4bb3c27cf6438852bcbe3689f2d94f2bca8ced1f3baed730f)))
(br 148
(br 123
(k 7 13 0x14b03f9da94af142cd03bd455614313a58912bc2a30f4de8e4dd9ea59d89d8f6950f63ba84af2ad9a7f26e4de7620c9557852cd6559774f4ed724555d89a34668a5336ba575a214b5d63a0620c29d263d8a52bd0695276898935cb4414e6b9d95e24e26c7a5c2c254d149866a568e1275d3344b84faeb4415c6f66c0e6e9b037a55366683ba4d7231c53a554ad3)
(br 129
(k 6 10 0x9b1369911a2349b3e862cbc85cdc85a5c48e6e839ad3218ea52e56a26c83a6e2359e26e7762a95a33b0de21ec7283074990b18f332d462b454b1d)
(k 7 15 0xc70de3bb341f55e898a09f5176683e86b1f67d29d4b3b44d8f151765785d9dd722951d143313f8b92665aa4ccf12a3baec89825d325a8cd4ccb69310ea79d8a73d853d2acd5d98c3454a988834dc99a2ea7a559a899fe6a2ac2ce767dc544985b4394a57d2c5794abb6285da76a51f63bae45094acd1767dcc5a70f)))
(br 152
(br 138
(k 7 10 0x1173fc851065395789a4c51e5a7d8a5418932854e574a0d5e269928e42cfb8b8ff13e2cb3c448b263bed0a11a8928e26e8259499331463faccc750d241f6539545949844d1ac750b244687d21449a3502b9)
(br 123
(k 7 10 0x344a755c4699a4dca744ccd50da446895505261dd41236762baa526ca892e3fb3542992a226ccd2ee362ee2e55d691635d89d2449a8225c9b9dc55e7a87917346a2850913789168a4d1a1cc234e69f1dd42b912650913ba895cecffae83ba859ac9)
(k 7 11 0xd33342c379f61f6b142cbb8ba249f9574f8b9334ee18b570a7abc5e7a13e17d8f3745c224b969b366653c2c42958e99326ba10a4bd254b53ed337858a4b1c448892c4c5348aba14a153c5c52d4a448cd4ccdc1de6e2ee2eb9a8c6c29666a64c93f82da6444d2644ca73bb24b95d8971927f2cab4aaea3aec2eda2cf9a8cd2e5a6176ff2965da645dae6a245c5195621d76d10a355d3ba58855da658b0f)))
(k 7 11 0x2ed030b4a6e6e53bddfe2aebb2aea3922c547c5398a5a5770f2d2f7898bb47d0f136499770306b2ed3e10a81cac498ffa8c7d36f75c846bdc48c547b848d7e2b1307b7b97611329d23154dbfc5d9ee47d153dcfe2ec2262e41a27154db359341)))))
(br 89
(br 99
(k 7 11 0x94a162ad4b48cfb43e2a4845a993151628a98b0f43c4c64a1e7d98a43c5a86b22d1a235926908987a468c9f41a5621fe26fb8abfc2862a40ca7c3d0b1fe46471a790f89c55264850f22626547155381e5270f2358aaf12a9092f25e7f29c3f83fcb513138a8509932f2431d44e16c3)
(br 93
(k 7 11 0xc929c8e99a971726695e3362b171924b8c91927d9fe2a336430710e345194b82bd1ac90975c9471919a51bee2a107a8c8cc90a725cfa22a975cc6642ff10e17aa726289939464d124eb6877f8464f221c7746a7ca70872b6ff4ee324ecff46a5d7227c97668b92266689723572772b7191728ec1c64a9cadc5c03bce696b93c8794a8a3ce529898c966d3d5f0f)
(k 5 9 0x25c3352e43a3f0f066c5e2a0fb4b91315879fc578649fd1f8d823655a24febd47c8dabe1ea7)))
(br 104
(br 103
(k 7 12 0x3fcc308553a944b9f628e6e25d4e4dcfb1729dc644b8a74dd427dcc65e47c5c91d619514ed1d4dcde4213950cdc50a62fb89c6c3b8c3839232d4975c8a52e507030a720c45906b930e5e2e45298683116a79085dc1ca711a5494b3b3fd0e186a75186394e2a57629d475b89c3c4ed06484619fe1ee2739226618972a53729508a8ced072624ee7294c4e1ef7)
(k 7 13 0x172fb29c7fc0c7f8878982829a91a778fa7c839f6975c88753c3c47d7227e2653bdc87a1620f0310e7da270f5d850a331f04f28d7a8fc3d4e46d3148416c3ba8d1230ce48593653ca45e91320c3da9d430f7bb0c81a263ee160a39dc3c8ea263feca21691142465295aa967721538518a797a94ff28e21d4b51c143394b50f5b87c4d8a0fe4fc4c1be162db0c94ad41ec839dc3deec7))
(br 98
(br 105
(k 7 11 0x31c328959486d8ca9c7b92d8388aa854e55d3329d0722a9993353b3c95a2ef74dcc428d8e4e53e27a7bce54e45ccf3dcc71428ca9d4a29ccf1413793953bdd371d22e95a623ec7ba6d9e0d72f20e9799e8728c5183bcc53b43c3c4394a40bdd4eb90bb838873dc97933439ee6f4d92f4b5f6ff)
(br 99
(k 6 9 0x10720c50a9c539f6a508b2ae0e1eea153cc47d8819eea13ed4a21f1957c748394e25aa37dbfc48d4146cf750915142f7558a5dcd4129c9689ca2a96a2e534f878910969427f9ca95f713)
(k 7 12 0x2bc8cbfc81c1cf70a78fa0e7baac3dd728989f116af21e0e10e8553c3c8ba0e53bec7f8a398a2644c51ce426ca39cbde6e40c9b94f31918a310621d722854f331379883ba94af116b9a794f1b20f038c84994699146a711d4c60e0a598a854e8b8788ea271b0ff498b945c3df6cf)))
(br 92
(br 103
(br 144
(k 6 9 0xc313eb522c9588b4da5c9ba568394e26e8b4cca74dc8c6194e29cee22e0f0f0b512ea72ca999d9037fc6483a3e25c771363bcdd074590347c1dd2e45a85865a91d10e2d50252ced4ed3)
(k 7 10 0xb509f2dbdc19a9729e36fb1f63de6610ea75ab4c898a71dd523eca769c3c66a267ba464cdf614e7bd5c3dd1a3dd43336987da343b916a187cc47da0616cb57b8cd20f0309b9996af76983b9168d1f653aa42a28b839f653b4e1f2925e29eafab8a7a1e664dd1f16922b65a7853c56772f8d841cccab96a8ea0f3d8188b0ef1f0875d95145c1c1528b43a9c9dbee1f19))
(br 105
(k 7 10 0xbb18622e13c6d94d3d3627e1ae9e9b95824e9f292833183bdc8a88faee4226c2465f2b121a0a670726690a831f7b84dbdc48536bb7fa5c51aae25f2183840933141b2cacdf4f095ced032f7b96325283a7a871ef4f10e28c874587ba52ada1cef3b8783b9ac46cee4ed1940a8cf74863ea7)
(k 7 11 0x4550323f0f0a107750a331f8da1ea72821dc9f09729d5216c4da8cee0d6914fcdd4227d6a47e1ef70a91ee909de3e4860e136af23e83a5c90a9e4614eff20625ca78a84bbfe431f12a4384bccc798a84bbfe43078c837c743dcdf4f11b1315e12e4f9c4be504ef071198f88b1dd2ea78784ba4df6bb)))
(k 7 12 0x971267f8ff4fb4c3fc858ff138ab1c22cd3236879a6975298626cc313b3b9870f34e5e18e25ad34ba9443d2ec34a9470ef0f31e262668b1524ca5c43cee153374bce59acf0b183a2e14acf9da2631c2f58eb11524da32a37f834e7a98c5c89b3e364544a946c33fc30d5208397b0e32bd0a914b19638a569cee1ea7)))))))
(br 104
(br 123
(br 90
(br 107
(k 7 11 0x9b0d24dd3685d64b909b22eb219f3ba8820d4a20d2e67d665aa910645a16c923e17e67c2e0640ca92969712e7b13f9da8c2a5464b8a967a2c29516818b9a0c9d9c67e9b96ca453903518b4c0d3626c81a0c47d0a81d7cf624481da529206a9324b91922a4c92e63f5f206834b87b22e0f41)
(k 7 11 0xbf33c65aa4c907f41a0e2fca8c1d8e65841d2645cdccb2421a6a28367ca42066d41e821371f40d7e22d9e52d0f23e97253072524a6a290afc136bf21d4a0da38ab7214bb2c22d0fa893790b3e76b91362fcf631d122fc5a43fd757e24d8ea5143106a596b3e522fc5f9ec15d429a57e65a94549721529320ccb52b3e431314e26d7e40d1f5d9962fc22e7acb17e9b0bb14acb5cd44678cf65aa642ff))
(br 84
(br 100
(k 7 11 0x10f131fe1379da3d4ac70a50915391f317fb2c4b83592e41c1d1396a061ac5d9dc50e429ca9e3e11a41d22a710f36887ca4ea1d6629765b0c49897216932168324829e564c616933a9134dc4ba9c63a0c23c9635906a39d890a5d16d7)
(k 7 11 0x4db5ccb08b3b93626c8b4195965b0c06998a6e6e33d963fd8e1068725c9f12ecf11f1170792906658c7899bc4d88b838ff3d8cb1d52e1dc3a88b34a6c45b2d9f3761a848d8f644d9e3fc67a0e0ef3b47d1ab95d850a9c4b51683618a512eb91213d94a67bfc284716794e0909a517594bb0d970f))
(br 144
(k 7 9 0x26d131364691329d4242d92c3192d71326b94a193134687f0f24298d034d93f85afc619032154a30e6e14a53a361e50d0b64842d62d720e3da441fce68188d42a957ec704bd645c947898a77fa361e2444ca6c41c6da0ae57e42d92bb)
(k 7 12 0xa548b0c3162661b1c29d864ed8e44c2b68746a9d7665c3c538c56b98e2e51321e8f86d65a9d76c91362f62609ba1537310abab33142c4d7e56c4ba6c9b8c9a791b42e62bf0bf3089fafd0b136182268926676a0a52bf262a0a6a5053162b25ae2445fb5cc314264889a4ccb1cd035f8a1252bf42a958e2fc648c54886d1e5371312e64b0d772d))))
(br 99
(br 144
(br 133
(k 6 9 0x41c32ca79d8b329d860f29322cb56bcbc838ab598264a93f9632d89cfc89a32cf22621c7b14e89a5a9127689a154a16642a64910855988552a4daebf)
(k 7 13 0x2fd6a54c751335c4ed4a618934edae545fe25e8b23a619af5194a9c2d54a1e4b56b9fe44c44d6aa5a18b50f22954742b5cff8c8538ee6590e34bfc24cab838ab5995140d3b4b4b52063b9d52ed712ea554ac44fe2661883b0c54bfea28caec618792d6a2035ced6aa530e8613b276b559a949da46ff14241d3744e5ac35485acec96ab2c32562cca79dbfe32cf))
(br 129
(k 6 10 0x11d26ec301544341a3e32d73fc8c88794ad419f195893735e36196ff13758b5cf339097ca4cf838bb33d8617f0b17ec514a9195183ac5af2d)
(br 141
(k 6 10 0x44c2a63a898b56bd5c5f8b50c95496ab32fd4a898a8966a916285ad5af3b0a95890b5f898afe7621e2fb162614689b3d862fc8587f27d52b108d4f9562ac7b146855fb15af2d)
(k 7 12 0x21cab6299ea90c514e89cc52954833d4b19067acd4aa9a88a320c438a914ac5518a9588f35b14aa72b63c917139ccec5f8ff2457614ab52a562cb2325498a0a959ced9e0a5a78a5adb144390651976cf8988991354b3d872d))))
(br 129
(br 90
(k 7 10 0x172bb0b95dc1c43847d528ca1c975dbfc4b50b8c93f41e5241e3a12e83a4c4daed0b5c9febf065a5c4188ca0d2e83ced4a21e8ca1c438d64657e975c854c844f517197fb3c08923d52a328e11f232db3f5183ccde7a9b5885191b4b8a345c659e107471bc4dcfe37a944b48352afc3792547d29484fe5facc5fb3e16d7)
(k 7 10 0x83b0c4699e2864eea30f2fc5652ecf90ae4232872fc47d729790bfc10f5caecc383843d0ebb7f8ff21e4bb0c22c9761b2c0ef2191887878909accb4bae59e14631507190498d6b98f8b96791f33d629723e0feb38583fa8d8a07f52a6c294fea30ff418e29758b25aea9))
(br 93
(br 150
(k 4 7 0xc55f99e871f6097389535983a26c3)
(br 144
(k 6 9 0x1071dc89a3a47eb244cf24ec658c953cf517430add6676619ff190770e246a5c98a46ada9e76262a761853af4cb8e8bf29c53b2dff51)
(k 7 11 0x4f94e77226bd32c3ec7facd0e518ff32c4698b134f87dbfccb1665891ab94b859a8c264b959a1d4e85087539fe898b30ac9e5730725e64a9c234c9574ef139d8107439e57359079ac8a7aec4e3e2268b09f5c9e596a910e29c5f90f515c843a3ea711621d673b232ff2729488b53c4d0a44c59aa2ff5e889a2c7fd4596b5)))
(k 7 10 0x5454a8cac4544f68da9c478bf17e4ed4a7fd4458a2d4ecb14e4f81a50ea74586921cbf4b8b32a27da0ccb0a9438a790a2d4a32c2851622d96a58e82a6b2538a943a8e261219d9427b32c2c6324eccb90a2dfecf)))))
(br 100
(br 102
(br 107
(br 133
(k 6 9 0x2ae2fe96a7bdd0311f819ee25d5eb115e2d4b92ad2212f1b3dc5cabd6339099a9ef749a5b311264ba361d4912644ca669596849cbd162c492a6c408fa99a4c52a5e8b12e83a655f21)
(k 7 12 0x2371f18e4b8a0a5d6640d1f51856a2cfb18e2ccad4595e7149898a944089322ce2ad3fc54989315696a5055e2d23bd046155bdc1134146c57c863e15e3f96a712048195e8b8a93f40d1b0eeaf58a6c519664d9034594157896a7e57c8481ca4379162bf2590822caf59994408e2ada09f715498af46c90a826112e479034dad4fb58899a8235a4c8b11320c9594897a0aadeea9))
(br 95
(br 133
(k 7 9 0x3bbdc9fc0c28c9712a7f9695e2449712a7f7ba84638c750857527378d82469e99a4c4b8fea17b877204a310245d427f0ea9196cc4968b3578af4fcee2e52e0af3b8ff254fd8e1253f9772d14b92abe0f21)
(k 7 11 0x9731d0347c2632987a3e93081ae495a0a62bb09718542f723e988488c2a19491f18729818fb12215f1740d2448a0e2a17c952969da0dee40c2cd571f12598a062be4240d214aaec6389a31d262644cc855e18f2518eab24b3b509f71512945e964c676f7a19fc4de065051b4863e1fc4b9498ba8c4cabc81926b90a322e929f67f50ace2a057d05728126248c6d030912665a57c85769b))
(br 89
(k 7 10 0x8fa2445e86bb12e5dc1c5dbfc45a1613741484a55dabc40c712a562283034d458aa6522841855a4488b184fb509fca792d2be863ee627110e47838cb4af3f93b4ac4fd1ba0a634f49aa62a03ba86729889590cbc50a524b66230e433f14249abe16c7)
(k 7 10 0xd307f8ab1c2bdee098c5d2e57c1da64d45095e285f67f2c450a62f7142988af909f70b63ab41dd5e7b9070ee40abe6a85840a42af4d8bb20ef720e0daa0aadee8f1338388fd049120e8fccdee97090a5e3e2672183abda6b9))))
(br 138
(br 99
(br 107
(k 7 10 0x1843f92690a944995e28cb329e628d15e38a42b51f63096a23c36a4e16b112624c692bd06478499d68224e4229c4690647cb43794e9398aa44c5062fd26818832172108b9ad055e2ac4ad26a71ee3dd35a0abce240c9320649c2d1291)
(br 95
(k 6 9 0xff142899ee8c8f7908daa50468fea14649dab244d4b21142286b34130abc818ab1fc85c855e226931fc89c2d4291)
(k 7 11 0xff34c7f853912a36189fa44a922e26a10a114e7d9a5fe10620d52a16189d9a44591e89a8503528acc855ead0b5499422855210e711465890e6d131978fb22d6290cec4867e2d65a45c4d4a3ec7da843894258cb4224d250a2dfe40c45952a16183895a54d6442d19309532108322d4e3fa855eb3)))
(br 105
(k 7 10 0x41c539ee196a998a9443d4eaf15a3dd8a20445d2b40abc54a854ec31ee4b907276a75788f25caf3c8af0f79da9d6a1f70f25621f3b65bdd1632c8f13b7ba5c25d62af1217b9218f95ea736ae43dc978f854a3c971529b15b4dabca1838a17d88babc8f21d96ff)
(br 93
(br 92
(k 6 11 0x378f72dd05191ee1e57e9317f0309b3785f48abc20e8f25c87a42af3cacc3fcf78188cbfd9643d211369157a2c3dd4f41cbfa0a428c8972fd9623283a5cbf818bf0c54d6834f24258c655e6d)
(k 7 12 0x9b54bfd0e2a51e2a54e2044790f504535393621f4183a455ec502aabc49a064855e62a4502bf17e4d8a0955317f858afca7528654648b93241226234f2549c452c855eb31214c95222d6221e8b4887bc854a14f0f09ec3d16f78990743cbf3de622629926c4650e45a9426e62a911e3dd4e62a45fecb))
(br 123
(k 7 12 0xb9a0afc90b5c5c996c318a5c94e42c8da7642e42af5f84ad4eaf135a0ad5ae8112b091a0a42652b535282c5065a08ad2e6425066ab565848b14818d265ad453d22908b90719a91b62a4682af6ba2c44c57a3e83628a153891046ca522c321e9cac445c8497a0e6188b20c7f23d0748d0443d4e47cc5961172119657ca5a4ccb538cb61cc46592647916a78cb83d05aea9)
(k 7 11 0x47caf2263c8a72bd62cb1867f890acc21dfecb57919186970999dc1d7e20ccb24325504a0a42489bc8598a20491518ad2e6428b08728eb25888332caf0f2579bcc30fe579fe8b90aa42b3414387f1125cd05461367f90844a8c1e5469b58ad5af03)))))
(br 144
(br 105
(k 6 12 0x2a5313fc4ad077b827f3b958c38393b8fbdc5d9ee2ee3eff4b81b52f1f41d5e4bc1deb70f41c3b8da1b4a59dc7d4eb915e06d53a95ee27aa743c99bde622bcbb3ddfecb)
(br 123
(k 7 10 0xc70d644d3b3dafc3096acb0976593b578bf638af20e3bae4a714ebf5d89dafc40d5ecb3fd0c0eeaf6591330d7e24445abc41ad5af0b0a761853bfc41d4e44c45cbc45bfceec315a4ed2e1867752a0eaf6584a907474ed4128e9dc2c25e7615e83282775584bc0c9d9dd960eea545d7daea9)
(k 7 11 0x162a70ee65820972af5991f5f848abd4e2cca7548b3172bf15ecb15ea78caec5f85fced5e1666597ebb7f88c95226d6ab123e5a8598b152d1d5f0b6bc0c7fa7617ebb2c45798689ca6860c32be52b30ff2bd3358b5d522ecb18c88992f4fd8644d5eb32264ed1348afc1164995959abc5292e48afe8e25c53a2c9397b5e16c7)))
(br 90
(k 7 11 0x85b5c6bac45398e32e5ad31664f5962bc915382bd46a78c8b932e521a68f95eb917230d138f95eb315e89b2e8214e22d5ecb58c3c61841d769720eaf5c8c32bc47d76ff1fe94a16c759858bfd9642c4b88951936b16bc0c29452986a9658cb0cb40d2d48cd42265a25d630b6b91f30cd312e83b2c12e40d13699a8559970754b5e82f7)
(br 84
(br 123
(k 7 10 0x8987b41e82989313fda61eca50773da0f411423bcc586c50a12458612e83abc4ba0ec3246824ac9709d9dd8a58a967213343d1ea506f4793953bfc7f8fe41e1ec398b2c5889729442cea32e77079682958b6114eb19c92b1561fc1c4ea9165c1e822c43b996c503894f2b498834acee65d742698a3a83b9d4de3143b9d58645cb662d7)
(k 7 12 0xc32be16b32162bd62d70914c51e83841e5eaca26af598a08f289962af658232b341d0e48abd4e44caf2ecb115ea763c3c5391f1ed2914f3119653ce61e30c7fb2c7f9072c55ec596b4c41d5e2ecc561865ac4c57f86f2bd1f42c4a946c52829cac5af03))
(br 150
(k 7 10 0xff35c589962c5ae1af070c558a95eeaf05f98a8715ef7899fe2c54abb2821af0b58b1c2965fb5d0762883b2c628c557b5c62afdee1dc8ba5481b2c5195e81840d7ea32bdeec55d88d2263de630b02ad13357b8892fcab2bcb185b5d8e186f7176ff22e83abc3de622c4f77fb2da691)
(k 7 11 0x3bae4cb0ee53d1357b14314cb5790b314b16bc0c44cc385853a26af11e3b95e53aed8a2350b14ec518a4b86d18a7752abd9623ec526a858a562abdaef702266af715f0b6bb1c14aa72bd8a0ad9dd4f0f3fc4ad1f4b91e22d4e4ad1f3bbdd724c47bbfd96d3)))))))
(br 92
(br 144
(br 105
(br 83
(k 7 11 0x2fc25c8d1b66ecf0915f99e8788b20e2359ea9979074bc33d5233d6b578ea4c14ba4a2e0e41e1e5f8233374acd643aa59ea120eaf0af4ae2a25e6e4acafafdee8785aa9452c650f12e4589321c8b54cdd9f3b054c652e2a52b508ada5cee2675b0632ed031533c5aa96771f)
(br 103
(k 7 11 0xaf23e8c91d95a5d071262ec7f9ed2ebf17e8f8a9839bc2849566846a6cda13b959dc49c1c9b54c949d93f55cf74d8ee4ec4ed2e7717a509233fcee9b9b93383a2c8392e25cda045cfe567711707097a6f598c87516547e7e5d50a6d52c3040a850e45937095bde76bf41d26b5)
(br 95
(k 7 10 0x15f07091928529fe870f69799ac44ba0e25d078a848c1e4a20e6120f1517a9712ecd9987fc1d6a932069f8ee3fd1f4b836c941850333102b583aec16a9316a9b83895a76818a8a310281a6cda1e4b55283fcc33330d2ef7)
(k 7 11 0x9b27f2b136cb1424be63071362c4bb2769bbdd9624c27996bb83bfc4cd6228261cbd1f5d82774195850b0e0f3f141958c35060e4cd4165cbc3e9871f7b8f71770713626c6b5dc7dfe970ff6587f8ff99a5e3e13f7fc9426cbb7fccc49ad60eaf))))
(br 123
(br 135
(k 6 8 0xcb2821dcf25aaec4f8cb458cf27c8b578adcec535418988b1de77435da34658a51414bb2c45b3cee2b6a1aec504ee45b2e0ea9)
(k 7 11 0x6f1af5f54c1c5495e6d0d79fa3e22ebe09b8ecac6bcfc619371fa8a5c5d91f2274323e2bd963fd1347d869b8a91f50c2a5972b10a3688e9bc5dbfce29b4b89fc760eb51fe15715578a19b57613eafa4c65976813fd2e1030341c40d6a50d766d11a40a5d36bf1035457e19f3b26c7f8cf9dd446589b5f88b67d0d6a2950714e9723e474decb12ed70d6658c34d90726cff4588b1ac4b916cb5ab3d5337))
(br 102
(k 6 9 0x83aecaf091a2d422bc8b25d6acf20e16abb5f84cafc1bc99d1c99c8d16a167a6c47dae15e999514a483c8d16a11264b90745ad59ea912f4fd0725e678b59fd557f0b)
(br 93
(k 7 11 0x26ca7545fe52e0eb51fe83c8ca384cd2f3b8f85592f31838cb47d0715ea710e8394eb520e55c17e8f038fa5dff190af48d36858af27e32276a8bfd0781afc4fc8b2bcc34b93f22d6a24a7741cf217e538ee4f453c555f1314f3b0bf1dca79dd451a0aea2d255794e7715f075493114e978afa3bfc25cbf1ded615f5b53cee330f)
(k 7 12 0x2a48c93ebf13ea70f21524653e7b2ce7617e8ca7cb38d89765846ceccb0b88e2aca9d379d95965c650745b3c25dae2fc83a4d6a35c5f9196b8d791a0eb112e838832fdae935788b03ba0e8b46c3d1911661aa44ad52a1a163fd598cad59f03)))))
(br 102
(br 152
(k 7 12 0x126ab25ca36b84b9173367bec998939f89b42d4632d76bf083a2e815f93367b4c2ed0b5f9ae55d9f1b17625d9e142cf54822aa149afc50b3da70f13355d9e11ecb5055632c65aa61e2ac93126a10a14888114291a0a6d7e2ac50a1c659bc45cee2fc8f65845b3d428114f17f2517f33508cb0614aafd2ba0a4da6f7)
(k 7 10 0xbf17e6bd046bc8c41d5e42dae678a127f0b26d7f031ae32d5225c935f8cb1264dafc116a91169b50b3e6e32c4aafc65aa682f719f0f0b54557e544b54560e162af126bf878999165aa8448d16b167883a1c97142cf1424596b5912232e826f16a4b88b8a937116a167a4deed3))
(br 138
(br 152
(br 105
(k 7 12 0x5faf40cb43c1ccf10eff998f714e8787a2c1ee81538bd5fa8c1fe871fe67ac440afe6629c45bdc29e768713b40afe1e29c5fc5cf751a144cc53e770f438cb7b9173dc8ba9d46a91ee8397e25c43a9cbf0874d91e4bd5f43d4e5fbde7621c4b91ef72fd966d)
(k 6 10 0x65aa4bf01c52e47b2d530f0cf41df62ac9710e8d878abbfc45c3e325044d94e8d4657e0972360e59c3c3fccfa3a0efb09140afd2610eff41c83bec7bc3c48afd96bb))
(br 140
(br 105
(k 5 8 0x2fd0f3fc4ccc38f8fb7fa5c282819d845cee1e2c6bf0c2b1276a32a63ea71358f94197a6707)
(br 93
(k 7 11 0x129839e4ac8b59d90f94a1c5663e9188797f4f14687a9c47eb2b59da044f91b079b3afc97ae64ceceaf8f94f10f5915f678788b2bcbf08b2592653c99d8d02798382c697519635f95443a2c8797eaf0bf2d60e47cb2cbd0f4395728d0f4b9e5ff4112e0fba8afc973690f0b332c7187a2c7fbecf2b1)
(k 6 8 0x1416ba2c33d0f43b0c8794658849c3e82087b3c1d4f35e66af20e3fc45b5e821175911657d042fe7653d3b94d461eb5)))
(k 7 9 0x23467aa4678af5f885afdaf030ab5799e162fb8397e1e5132a28d0af368af3cb1415f4fa8aa61ebb0a7a7635ccb54d456a14fa186f4da2c619966b956a9a093b13b83a262770765aa61ef712b508bf4bd0f256f79d93b20e87a4caf15e41cf749d04b115e5399e1ee87a9ccf45a869ed3)))
(br 90
(br 123
(k 6 10 0x12ecb40c932069119e69a86d22448399ea119e32cd733e8e41ccf379c6a28b19649942284cb196aed1c8392e93a0852a0ed320e8fb0c4bb2c8f996d711e6b8479173765b3ea2a9)
(k 7 14 0x10ecf256a7043946b3a88cf698a733c43b4c29e56d650e51d45522cc5389347ccb5d99e8119ea1024e0e9f5d99e08153b4c59a0e2cd079d9072ce3ebb022d4e599f7599db3d0e11ebb29cb35197b45c1ed429f5fd46330f0bf35e1641d762fd3d17e28f399ea859e2ed072bcbf0d64397ecf21667b5e5303))
(br 84
(br 123
(k 7 12 0x8b6b987510c38399ea106ba242e9ae970df0755d041268f1bccf23467a9f69a889733d4253c6f12f47d2e83a4e82d309733d4225ccb41e824ecc32eccf1565ac67ced17070ad4b8778387767b2ea30f12e6584dccd9e11ecb1464893ec30de49d055610746aec22e0ecf0978389712e46a2ceecb87841d1a852b24ad174ed0f4089da6dfe7714e8396950656931fe8392b2669b67a843792b47b2da731)
(k 7 10 0x8d1122bd6615aafaed042251a2b4949debb311079d93e5793b0f25587d9b63359438a751d44539512ae97cc59e314cf1235399f2911f4ed315399f3914e3ed075d8fb678a751d461ed3059c7cbba0859ca4ff35ccf458d733d860976bccc871aea3266878bb33d0e51a2c8799e51b0ea303))
(k 7 10 0x14e29d133ba442451a3cb14504ee5456628c87988791469712e8d4087d9669758c648c919878659670f4655f0312e5299667885936915581dd7691176c587bdc8f9175791f7f87d96d33678a533c8ba56a719e45c7fa866333142a08ff98a8dee08b478eef71f6cf13b296324ed16224cf3ba9e1e08953c3cff1369591729cee23ca74492b47cff4bbdd22d3))))))
(br 88
(br 140
(br 105
(k 7 13 0x4f99ea917e5399632d213684f98e31ca787b2c96afd0a13ecb548fb32ccf0978a836a1d6abf1153690f42951197214e48a8fd1b5aa9c4cca72d57e25eb5659f6c79da940db21454b55f8b56585498f1533c3690a21d6aa553abc32cbf29ca9878af25ccf196538a75aa96731d17e32d160c783a632d8b9392628399f2d277157d88731ccf13b4192d5466ebf1364995e6389ea951543b2d6aff)
(br 99
(br 127
(k 5 6 0x4e4a8c0c4c68e67cb414b4733d6b211965f9f62fcfa1ae65ad496bed4b15)
(k 7 12 0x276cb46d6a14f3b32d032771b9c933099a4c8722d96b59094f46c4b9f65aa2e2a284bf1b4a9054c3df611e7db2d6b3b96a9451d064554e43d1548c8ad1c11f0f5aa959641c369591267d196a530c557e8eabc25d321e67241e5a5a8a3ce42be8e29e9f518d87d29c91a6252cccaca4652ad642083a79b457a3615e83a7a666123657a9c9185451e4bac847abc4bd1ecb52ad44ee9e8dbee2ad7))
(k 7 11 0x276a706357afc22d4a1cc8f1feac94a67a2d5ecb0cf16abf5295e12eb30bebf08b5ab2dfe3fc26642bf0fb45d4a0f35b7facc22e9f22d4a5651d57b2e1ebb23a2fc977f88aa42bf32c51a424c8710f2368c28332e66d757822dfecb1964f95e4b8a325d32d754896a951d3fc21ccf7fb2c15e831c44db2c4ad37acc84accb4ea27c8a94a2965a46c794dafc42d4741abc4b94613e792bd06cf9db5d6b03)))
(br 144
(br 105
(br 101
(k 7 12 0x11548c1b440ad54e21cbf7b8398f6439943c8e630afcad63a945660ecd21e13d87a9c5ab1c2d54e5fbdd4a43e460da54d049ba5e94952b583c7417f49369394b522668a71369f54cc4454f29289ec8d07455164c5159c89f16ac71dd52ff)
(k 6 12 0x47445bfccd0b51b4979f87d8aa460f731cf32512250a9c5247d284f231cd24dca72cad54a12349988a49b47915e48a9c1264dc1e925394b9bad63a1e4911f5febf))
(br 84
(k 7 12 0x2ec4394ac7116cd1323dcaf22c529e4ee2be0e136f719ac7113a3a4683abd5626c24d9a528937fb1c839363dc8b7fa9ccf5ab2c1c5325392d197411234f95ec71255067e24d5ecd558639ee14a9f0c75865a7ba5cca83a0ca705951a6d6ad7)
(br 133
(k 6 10 0x9ea0eaf0c766866b1d6615ef716a55b1d961329712e52936b56bcb45552d5d8a54c49fd65ee23a6ba26b50f6af27e83a4a4fe267927e899af5515e6b8d248848a66620f6b552cb58ebf)
(br 77
(k 6 10 0x2fc19f2d6597ef703c9f48e9313dccf36922995faec7f95e7b8f72073d5f9036bad48399e15eab2d5aecd)
(br 161
(k 7 10 0x55916cd050c4ca56388b66acc67976668ad1dd8e18e67994775783babdeecb0a58188e877899e57627f1325224b3b44cf2a5638a57b8c72ed1d0f631e2a91ced5ebf19a31c45b35663345288b66b1c558c75a8772661eaf04cc3d5e5abdd9671)
(k 7 9 0x23ac715633d42cd0ff638459a59ab321e7b8b57f84899491a0e7d23aa1578ff252284b54cc1d9acb0b59d8c710653996f78e832e767d0a548d3f41e3aa157afc4c94e1f42655a3eb1d7e1467d27e2958e4f9c56ad7))))))
(br 105
(k 7 10 0x153150ba32c4c61ea72fd2617eb54dc742d57e53915050afd8eb521ea7ac8cf91abc2bd9632e7219e63a845f8cf539f73b8a88b0bf33d8efb968a713b6387b21d5ecb04387f3b63afd6aa50a129e7745996cd)
(br 102
(k 7 10 0x7733c9194296a16c7103678a11430363a1eb30839fc455075acbd8e28f1529463c8d5e10754aaca594b8aa0eb57ba1ecb0932bc9b15e4b5417baa55626c6394b0b0ca8390314acb47881a8d361070344aa56ad7)
(br 123
(k 7 10 0x25ac718e2bc57aa5560cf5794aa98784da4c89c550733c85832a3d524da956acb296968a52bea231c52d2652ad42d54a89cb61619f2d2d536bf2662a454b1d5613385cb57e216c7196a90cba8951a5854a0c7b1070b32c9b96a956ad7)
(k 7 11 0x7db3c528794dafc7d8cb2fd6a2d483bee5a17f2d899512d425c85a442951ea97d8a942d6b2d6b8d72846bad4a894b8598abf57b1c2fcb332d7657822cc752acc31d4a33ca541d5ecb548911162854eaf0f2a562c3c2d4af6388390791a1ea5678c72d45292e83abd7e18a2cccb54c3c29596b58e8cf18ebf13625aa585ad5af03))))))
(br 84
(br 144
(br 107
(k 7 10 0x15f3b53b1c2659667895618a52f43fce2c37b90b23e858ad99a4ccf6684b65f0b29d8e9715e12e25e82af49857a4d8e15f472bf3713f5660e32d2f417baac3ca7e09651d2d1647c56a0e8f9fe162454e1964dc55071969709765a95ee1371c516b329c4f90e4bab59eb5)
(br 101
(br 123
(k 7 11 0x1133fc5392e9b30c8ea26ab07f25d360ee94a5d862d54a7f89b02b8c69b45b0c61ad59f3712e678af09752b3e7633e2633dfe1fccf3fe632d14a2bd2e3fc67abc1346192a94ee4ed1328ea6bfc50d3b3d99eaf116c3568c383c3c4bd0f378a74d8c7529fed3)
(k 7 11 0x12d22d9b0743c668ee83abc57a16c708e99a9787897698d344c97a1e4eda6a52a296b34ff63a4c092a968e7741d5e16a910798796aa563aec919133fc50abd8e13c7fa2c5092e4aabe1e43c9b11f41d02af69a9c16aa530caf8784bd3383a8e1c4772552ec33fe06cf))
(br 89
(k 7 11 0x25caf29c4661e538494ee8394f0f57aec30e063fc5668ec318651d0737a4622e6ecd50843c0c4dd0e4ad3741d16cd5a91b4ec5da32870af3fccd929dca741e1ecf27e67a1e4642d59e539a5fe1572512621ce2b552833d432521667867a166549ad59a12d97a7f0b0359551b50a9c5a8429dc87a6e8750b3d8623246943152330b186cf09550a9d5ec7)
(k 6 10 0x538a76397614ed333d3657c74454cf2ed8e33da6ff1a634c9b67b34061ac87b9bbdc57a6ecf5091d3fccf5aa1e2bccf15b57a9da6c3))))
(br 135
(k 7 10 0x5d99e4dc8318e69cc58a4c596a518e599962a2c734d8a2cccb10ea75d99eff1761dc8f20c9519ea76288ad04c512aa733c4aaed661feac9e4a0a5596af02852acf7d8836291f050d650e4ab3d6633d965451b2bc7db4d4ec3)
(k 7 11 0x9daccaf021d42cf59b0c5398ad707dbfd0e2bc559f6878387fcc54e4c4a11fe29daea312f25f4f599f64ecfb7f89dcc51b29e7fd45ae8763c54619f630d4e18e62a94af0cf568cf41d8ac323e67bfe5a29ccb14f1f25e4be630718a7d996ff8ab4c30d8e474af30e0e4742556665b0d9e32c28d86c57f8c732cc511f4b8832a2a0a258e67a1c47d376198a67a8daf03)))
(br 90
(k 7 10 0xd314e7db1c639a631cd38a8d353afc45a0610eb3639a6cf0a318ebf538cb0c79ca2a81acd9eaf17e81c745992e0b343c3c3ed0ec721e69afd1214f6998f150cb5fa5c21d665f9970367b0c2fccb818c72fc63996938a85fc3d4e18e4b94621ca345c3c5fb4c65c0d9eff)
(k 7 11 0xc311561a0ec522a90b3c29caf628c30c385afc83a62c5968cf3fe4243cff0cb5fa3e7fa5c30d170715e27d86a78ab4c5398a19e7da94ff18662a165a18652a9ccf908bf21c850e621d1629d0b3b0833099e2944ca8cbf53abc51883679210d3429aca353b0c34c5f94f4b4ecd64599614ea314ebf7dbfe2ac7))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [106] [] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
