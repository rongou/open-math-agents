import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4`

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

def rootR120 : Nat := 0x2000000000000000000000001000000000000000000000000000000
def rootB120 : Nat := 0xfffa00000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([107, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 101
(br 123
(br 124
(br 146
(br 86
(br 127
(k 7 11 0x41b1c89a867b0539ecc354889a067b468b1d0d4d5b8af07946b1ca3629444253126c8da2681a36be58d4d4dd8a29ab529aa307ba6b1e867518e535431dc48cf5361dd3d548579136395c89a067b46a6463889a075f18e51d0d3618f4323689a075f4690318f435b8a32869db1d8a87)
(k 7 11 0x79c1c3150e1748179abc818fa142a92dd4348a62c3186798a5bcc559e75f46855ceca1bcc559e75f4d851ebec33cc51d862634d799bd5215ec3296f32ad8a2ad2915e989434c5234d28e22ebe875bc4c619e60afa6bcd3b2baa6cbc3783bbcd0221cab88d7d3624c1fcaf1bceef320699a96a1b0d52146792258a1036914343c456f09))
(br 98
(k 6 10 0xab1fea128c1e7451e67a0ff2ccaca2bcc41913515e681468833cca3906113a3d165679a3542af0a344821d4653bfc51e8a1e74540abd1abb0ba106ff14d79a6c4dc8979b0cdaa9)
(br 84
(k 6 9 0x7fa273d1fe98a132d1764194d1e66d848bb3cd363cd861063788f55d346193d3797522890c39e81950767a44c7a3867abc67bfe5630c57a35e6a1)
(br 90
(k 6 10 0x7f2dc9b449b442656798a13ccfe30c979ff2b3cd367d16d1ff2b0cf40d5e7fd8c57e26f3488a3a562bf4552de71311b40d7695bfd1228e79c4c8d92b4dbfda28d)
(k 7 11 0x16e16c874daec5babc1f5562fd461fe8d13524e5e7999e1466d2768d7fa6d7625a952341369aa46c646d1331e8e4d6561029b4d5e67d57a646185bc4cff638155233d0ea4ad9e1033b79a6c17522b710618ca3a2d224d65628f1379a355ea1)))))
(br 137
(br 158
(br 84
(k 6 8 0xc94ad3117642cff1bd5a9b1426295aaf1315699218c4868698a2e1ec306f448a730d4224cb729c50b0c9907f5e9314c9bd5a91)
(k 7 12 0x43ab448887569568d0ff56a6c5f891324ad3bc2c40d7a324c60fec345b144ad4e2423ce8a45a9c2d93137ab462a8d0e4851f296afcc4c51548f98a794d88fab42fe860ee8d2de6221cb78fb4522bb07d47d2247d2a252859d4272d18596e915083fc2c45a847f9e65bc7d5a19256c8453cad8aaf1563fcaf14f85aac1569198add2a30c48add1250c5b9031f122204773f93345cc55acd))
(br 138
(k 6 10 0xbd252f34ac9592928685cdd2ba4ab426d0b9b815a7fa3d0c1fd5b0b15ab794857c2e56d10a32b4fa458c9292a6ab66e23c5688b46abe56c5)
(br 166
(k 7 14 0x1fe8e4996f290f307f48ab4a1d1c5fa4c5d9222455ab794b444c96a3fd1a28cbb324a92d4879e648992ab0875a9564d0a75d946282ff5a9528d0fe4d94e5bb3512186cd324a30c748992ab216a388d87992b53e85bc3c51a1e5faac4cebe264918794711a38ade5251c3791a55adcff449fd5b310a70ab56b1c3fd12a313661aa662c5)
(k 6 10 0x50ca42f437a341775f43d1ab794b442d51228ea3216b53e94754c2ed123a932ff064a256a5dd7d1a42ca7216afaac55add9b3125626c53956c728e62c5))))
(br 143
(br 127
(k 6 9 0x29ca117731314d1054946c9628bd6894956c5484942177539882253143d4c9956cb4a1a561f4489762455a99346073d)
(k 7 11 0x97d8c96bccb192f958ad2eca979c143e96d629a210f1556881102244c931848a1e63799f4d19eabc3e8d15e93b54cb6ca55a4ac5eb4410f2b9784994343d2676ad8a821d5ad12ac206a9a55a250d0316d43d4d5ab796c242ae6a24c22526b526a4aaacb79885ba241639aa05e65389aa450f5593340d6e959e84dcc479aa72d0de4989d903799fd033d18e81add5acd))
(br 131
(k 7 12 0x3444a861ca448485a45864a59b3d5691b689ac29b295689aabda215acd25694a42af9e9f496885d3e7a515352932d042d234f90a1f3d61a84a092b4868a15b2161a12c50d15a98ea2a6629b634ad333cc858cf79b0e420de5f99f631565bb343e94d5695318d92c38d94d2661174d8db0c5bb361f31)
(k 6 8 0x1155ea6d6a1bd0f56c245688d26d450fa46cd56aff04550f50b3e6a4f5152068f15a4ee7a96a8616af)))))
(br 104
(br 103
(br 87
(k 7 10 0xee5496a51434cac87bd52b431063a8831d656a1042e52912a68612981a450f12241cad425d20eb392b216f5a19074ad432d276958631fe8349485a1ef5a19351027fa07251023a8ff3dcad429d1278aa6a244bb43e5209185ca5ea252b58084550fa198c85c0c9a9358a86f3fc8185a0e567d)
(br 84
(k 6 11 0x85a6c2450f5d96f091225da362450fa19e68188f24c9b95bfc06f11e9a96c1d1524aa68fb9ed8d220de4dc95e609d226629ea2e1ec3)
(k 7 11 0x26c4a5867fa744886387a02a30c34e90722a83c9cff4890942d0f14387943979438d88aa6a7d93c0546bd1ea087cae161232b43e6b0909a8b651ca616f508f929099590f46ca9c2e62ff4eaec50d7650adc80a1641d0179901949257f81dc6b48af44ae6a5364e7d28c8aa4a4c48709898e567d9aa7612b5)))
(br 138
(br 127
(k 7 11 0x2fd225d93756a4c5ba0d1b29aa38998784cd9d4956d0c5fa6a0bf244c76349a8618c1227324d52bb2969bab4274c6c9a9c7c318b7a98579274e98c5a95a3f89d5f96f539d8af14e5ad4c43c915693a424c95aa2c2b532c7a1c04568d243cfe404bb4d85d9933b4c61626250a24c95b8911227f1719e9a55313)
(br 133
(k 7 9 0xb7051c4d22bf1061225b28e26af21e29f135d8af27a9115e61a75924f0ad51e26c7089a126f538bb15a274ad84cbd0e49c5496a5ec251e1615357149a445a8de5c5269b5f82d8de879cc4387584a0d5f2b)
(br 151
(k 6 10 0x4266b2b1464ad0115ebb318a34d61222d934309d2b6561fca725e4e0ff53101a9d0c2b53654cae1293057a135da182455b092bea6b710f26b011464bd4e86c3)
(k 7 11 0x3f9f57f1323e0fb091473fa449b5f894a1264ad4bb23e324fead05191c832e94349d92275079aabd0f3b15e8490f1539dc1c48bec57856a45f65fa1f1394adca58c92de9e0bf1fd3ac93191b21e64a8f134589107f2a68e6496f1317efba991b24e54d4e0ac3))))
(br 131
(br 87
(k 6 10 0x4d49aa4f2f25e11648ab49d9489193a6ac30a1252919693b4bc4b92a489432956adc1f4f54d54d9494d9089da4495a865b0b)
(br 97
(k 6 10 0xa12dc9792e43d4e4d50b5fa7425d9212d48ca4f30f392a5296a434f379274949493b21979050a74ecd61ea9)
(k 7 11 0x8f97e97a4c2fd270b0ad53849ab4bd4bbcc92856cc69a96adc0ff5f2fd260ad9892d50a456e1f52706fa686f96aa5e62fc5fc852d85c4c2bead3f97e43821c9156d14a7cb41c49156d356e49c93a6a7d25aa6adc4e927206b756a1e5e16b2714e43cbf4ecd424e931fc6fa686f43ce6a979c242630b53897a4d52063923290c7a6cc51a2ecc92529196aa56ef5)))
(br 152
(br 133
(k 7 13 0x16e5dbfc5187d5a93a5352948afc3cd7e29c87adc5391ec95493b53d675d8b1d356a4f15a0c364836a4c6f48afcad5183ec833fb0d5244d2143d760ffa6c4d6a771ea2fd2d89b1c878a71fe4db1d5a16c7f91e831bc41c3d760f626cdea723c7fa5e875a849ad4419269d02c8db4d4f56a4ea6d7f2b)
(br 127
(k 7 10 0x2dc8991a44d3644d6ead0da46cf344d1a226955b91310e9b2dd5abb21e2b61228689a9d92b514d539363f864986a72fe3630d5d14e8d1333587879c949587b30e1f3584a7479a423cd2b84818cc353b2636494798754f4d34d898318ad39d0d1315192a6aaebcc4f4a1a968da354e2245f45b0e1ea9)
(k 7 12 0x958bfa3a4c0de569fcbfa3992c317623e875689164adc2a4fe8f97ef315a2b58612ead5b93913abb3244954d36ab52b979131354ea9c378fead26a6491337aa5e7091295b81b49d5398c5ba2c469525ba6b296184eaecad122a9063538a713b3554b0de70f04dcacc923ebb12b2573b4dab50e1eb2115364c7c4d92f54cad262a42566f549212431f5da6de615a7310f54bd45da6d6e3cc54c3d8705)))
(br 75
(k 6 11 0x8fade4e2ddea28efb61ca4f3061d365e798b714d94b0c5b8bd2de5ef58da3f0124e30e3695a3e2ec5daf4a9152b718650d6f1b7ac147a8f53ed870f25617b354b45b9f74d93a3f09)
(k 7 12 0x4dc7fd0c95a067fc847f9f67ac2c8596e9490b3e8bf3ccff16e1be4296d4d03a18b57dc4c20ab77a9862748f85ac6e7b0516a264a9368b531d1a1871b1e70f4ec95fe3fc21679afd3a5aa044eb0e1216ef5143809f6c3091a18faff0c37d896a52a97ac2c13afb9386d081799fe9d92c242ddf621679936b52a4de2dd0b3ccfe244f33ec7d5f9257fc4e9a89))))))
(br 129
(br 103
(br 122
(k 7 10 0x9aa45014ac154fa2bcbb4c89596f2f4a4479f683cd53b251394ae122669516ebd94c2c938d60592ed169d13a3292a1169d41ac45895e5da6686244459e58b2117a5d96e948b74488b0de53d168f089a79f4fb588bb23c58976fb2cea791f272562ec8fa7c2d331d)
(br 128
(k 6 12 0x13d26abd14246c418ee2c94262c851a3eabc17b27948a112146b149ead4bd97b0c97a4f0917a51e4e1630907f17671a7a56999a96f1d)
(k 7 12 0x31523114242dd2228497a368914f8d9c4c354c749e95e14262a44f361a13072222532b0b73152295cbc48a5679c9d5e4bd3908b50952f3618b529aa916e4d4b7479f69d26a2929d939f45492f4d53ac58485dd3c9cac6b997f2750c9acadfe0b23692b27095589421fd322d4479f69d44cd42751250adc359f63693a1566b05ba46968f3ed1253d4b5449d50aa63b25)))
(br 131
(br 121
(k 6 11 0x8115e405294bc9c1be5a94a6acd0ad2858617a5a95a50a5cc329a9eabe4f212a2628a0956af938b52fc93abd86534a6a048f857c9d433566c94628549ac939f4c54d64b09)
(br 151
(k 7 9 0x25d352022b6225453592b342ee4a8095156c245455e56bd42f4a1809932714d92a82314fb938b549456bed9a40496b142754d4895b25849eab70a114d57b15220779b8deaf0d687568b70deaf25e0218aaf03acb54d62a5d92c3)
(k 7 10 0x1011eac924e49e023d5935f22644cfe254a957d1c99a8e2d52550893bd5f615b3d15a9ed4e3eb712e17aa12b522404ad2856a2b55249c28553470fa1bd4337578cd274ad26abd5fb0caf97e648afa393324b2715f475b85698aaf2fd8711)))
(br 166
(br 68
(k 7 11 0x30ccd4240de819ec74668b78ec045b89911f0906f30d5329858c308b649774f252fb8d87f8b12a51f2b21654d3e3af513597826ca98ea05356184e936425528113a54cd5e641447c744051d47cbd6e2dc8daec2ecfa1fcb72c91eb50bf9396e1ee8662ab49baa5ff2515251cc911ea9558fb2fc8f11e5f96447aa56e156a917e47ade3a15a54bd4c50a97aa7b1d17695c95ff13)
(k 7 11 0x8ea9ef509985cac3fe6f2544c409fe44e0226ea7c2c1b552ff7aa3c1225a95aff928f3809293fd0b7ad0c7a95a15a7f23cb78ebec4852589b1484a3a0c590b0d091365bc760211eb716e2b4b797875404c961c6c1fd921acc35496f1d1021b55a4257a176569b4bd2053218a35cbc23e3b4f54c2dea97))
(k 6 10 0x1114245596e30e7b1d2428482858679c9ca7a6cb78ec049081bcfba3cf442686b730e524cc5791e7dd1c3f8fb23d534f30cb78e891132bf04ca3c4a97a7d1526f8ed3e16f5))))
(br 99
(br 131
(k 7 12 0x4ae122c4a97a895cbd1f136bf43c54bd6769312926b0115f2ba988fcad0f9daac2ed639d90912f47d5acd99894d3e264ce42485294c501073978cd3d4999cd1394ab6a6b712619a7aafe662ec285315fcae270b0de8598a3e845692928931be62a90a72acfa98cd42ae6ac58482366a7d2765265a9aa843d8de9ab155e0af92a350b07d2264a9892550cd59af3)
(br 138
(br 137
(k 7 10 0x26cad1423e8bf43d12932ac2ed0f4490f56adc284ad136895bc745095a2b549484fe292ad4687f1bcaf548894c52d0df2b62bcc9593715e5fd255a212af628aea3c24c566ba993eafe630b09b2c45db1443ab6ba4942ed125f95a47537314c8c5495315487d0ad45cb4235e73111254c9692ff)
(k 7 10 0x23b532125b85bc258a98cbc9898a10988a1c84add5b3b0a350d5aff2622169dab612fb1094852b9789797ebb111438fb5bab449cae76176830876297ea309987d0dfe264a9424284896289154899242a946bfde7251364ae3a47495c265e424c526b2f7984c6baa49099ad0dff01))
(br 152
(br 68
(k 7 10 0x4bcff136157335b8f37fc744d53b979fe19b35798ff8fc24979fe276931ea66adca1a76ffae8a1a4cff4ecab1693691a66bce6b0f23a14d379571d19a56ca5eb0b0cd498cd2b50f5b8b78e84ad1daea3ca3afe167982a6832d4744c95a5a9534d2822663a9d8b52b4a9a6d75ff13)
(br 47
(k 6 8 0x628bf5091356bcc8797e26494a84a97dc2c5a816652915689b508f554adc5a88991340ce55a16f391a54242d2b43d135493b47c95c0480c4d32ff)
(k 7 11 0x29cb5176ad1015a83e90f66ca5560f384aec95a932956a44799fe5a935558f342c42ea6ff56a642344dc752a6283ac74858a787a35ea3fc1ccf37faec2456f2956aa4628bf4c887bd5522d4b712b3ce124d90f0df1d7aaa51e136992a424c4ca1cb7829ff1f42c126cd3fd3224af554c3d762dc4ad1e1d4a3a657f0b15a54bcc3486f54979137014cbfe266d)))
(br 68
(k 7 13 0x3fd0f42c495e6858f39a91f0839d93579c95ff090ab2dcff0ff9abce4a1573526c99ade0242cb72acfb7ac7416f4397856d0dfe2a5e625ef58585b9e63ccb766862cac5688d5395224c6351d0dff2525e669ff010a1bfe4af58782de1e7fc947fbd44d96f018e8ab055c958af32de5fc2c3ecaba7a1eb723a2b4c59690f92bfe274d)
(k 5 8 0x1fe0b2cd3fe1e286ad84c948e92985884953251532b87bd411eb78ea5650e1f01)))))
(br 94
(br 122
(br 103
(k 5 7 0x14358aec4588f4c88f84848ca51d7d9869d10f319114051d43d16a3)
(k 7 15 0x911fc1f6915bd4d2b8985bd3cbf85ca454c7442e662167d21efb24287d0d2643d862ac536764151143d094be864bdf693222948a30faa190f4bdf6939ac2c4761697b0cee2dc5ba5e87a4cc34590b07385a3d2f10985c3e56972668590b9783e91727b38912edf612280c9c246232f1162b5013f8ab2fc7dadd2329a988097687a4c8088b87cccc39a855a44bb135999767d0c354b16424be5707))
(br 128
(br 103
(k 6 9 0x1e71516b3512729f1b5196a49d1b4ad32ff09aa64a1a6b295a90f1163194394c6d46c31f62452b94897cd5274ad331d11d9383e96e62d4e5e264b128e6a4744bcd4c526e5709)
(br 138
(k 7 10 0x4d5274ac7d897a6e3a8992f6182847d45bfe92690879d89397823e4e9aa449b799272a72f1161fcbf31cd58617f5317f357fa643fc7fd4e4e25e5e09b2689b41cfa991163189b22d1e919a8f34bc5f8f347cd65709)
(k 7 10 0x61c3c2ac7f15ab794c4c5bc741e669143296693526aa1933211369aca586266f32dc5b9534ad2329186998e895c7495cd612971130fe9b2de5224293bcc668a18991b49d87299e84ce422fe4ec33360a0c5999e70924e12e5fa1e8b99b0e6b07)))
(br 98
(k 6 9 0x41cfb14e54bfc8a848aa6221e48890f9a89190aa60ec303faa60e1fea911e23c7f1bde62ecf37fd262b1321e8f92f959130915d95b1f12f3792f3cd1f2b8a8916792b4d60f09)
(br 86
(k 6 10 0x1433ec4d96e06f899fd521261fd22a9a987fd845f9e64ddff493ed162a6571523a4ae122a497c25f69712b499e6899862533344c979e70930e9307)
(k 7 13 0x1f684d24cf1139485d9e7090b7849e689a44949e6cda4c1c43d1d7da56474aca44f310f618a930e3afb01fd5353489e7132272b1130b742e9e5fbed2247de617f1395d262a43c3189361c759e30c7518666bcc3cd1108761cd6b244d520b7a7c4c8da169aaa6c394a4430d130cf8885fb0e536348913958970ff130cf45b0ccd79d260ea1)))))
(br 84
(br 149
(br 103
(k 5 9 0x9326caf13562c24498bb1ff4323c8ea84c54887fc7462c25363cd5f25)
(br 87
(k 5 7 0x87bd4ad31407385bd61e970a749542122f3568f32ad8b150f547ca131556494ad28448b15e707)
(k 7 12 0x11f3324b0f02626d62bccde0de55c2cf347a3e1bc8a9e71d0ad5ac265e9b0ad8486f8591f23a899bde623a56ca52e1570b16210944cde6d62bcd1e910979792f0c54ba630b8790944c559222646f36c2c5341be9b3185a5f0f47bd47a98a14b79d6d1218a910c5a6c3cb5988633cc7a98b4d21e18d764754d89cc54eff)))
(br 144
(br 122
(k 5 6 0x8b30c62a870543c7f8a1c3cc65dcc454d2643d56253135b894a5ead43d8707)
(br 146
(k 6 9 0x1071e6cf19e43cf3509a462a7641c9d95b1522af393856c54cf46c8abcdfe2ac2b62aff29af389a444d90f61a2628f137f89d33c9514e3bab5e731)
(k 7 12 0x2773d489e66293b27679a455b150f34d8bb3cdff3113d4882ee1679a6e624b429f2933d2287cf429c9d9790b9e92f98ab40ee972b6b23266233c6348b15870718a1233d1374f4de25279ad4993f8ff43c9ba7a6f45ab47f956c58a879ab4a1314156915090b2ad8b3d8382753d3f8c387c7461bcc6194e0fec3569363bbfe6313)))
(br 122
(k 6 10 0x10b1f64a58645c4418cda46a4441e2241c971b48d20f2d85b243ee16bb12e478ab25df698c74a693330e0e2ac6318a8f2ec31b0e630f)
(br 146
(k 7 11 0xf3848f318a7787cc44d8ab0913bbce1229b0f46d3b21e5d98c87bcdfe47484bcc53c3d8689053c3d8618b4d15e9d79c1c888c383909b18ff42576534a5a669d425e61234304ea2587311330e661d2d1309878b12842aece30c8a116c39ba24448ee50a763acf)
(k 7 11 0x11d43c79937310b59d931315e7150b5319768e93179bfc9898a0972263b3d3142867a44cc44f63acf4890f25cc513d8e93187a248d844cf63a87b3d86fb1e64d862bcd5e316123ec87cc4989e64f61ea102acda9764915798632368b87b158707)))))
(br 144
(br 69
(br 98
(k 5 7 0x10527acf0c38aa0e56461a44f5679648aa0e3d59e15ac319ef5829e461a26c9)
(br 152
(k 6 12 0x404f31867f9015a84be4e931bcf33fd5a990fa56b241fe9d5f8593256e13264c056a6316e15a993245faa6b77f9e7132263d6860e24a9ea999a86795a812653626cad089bfcb2913256ebb)
(br 122
(k 5 7 0x15a9925e6196f071622fd3a358419769d41458830eb2594ec3e86cf)
(br 128
(k 7 13 0x187071222663acf16a2d489abd3217eff4e88995e619e70716acf4883cadc4c9e727569ac1e62a44c3fbccc32be0e1e6af4b9f43ce4e4d843986579fe4b97e525e7278a913226f30bf93a6ac3838b52bc8db0c79a344dc759ea118643d5e16e79abcc34b9270ad57bcc23464ab55e192acab5872f8a816441a851aaf30d9f43)
(k 7 10 0x49cb750c21f437994356c54187293cc8998679d255a14979c9d1321e5695979b0d43070a19a491678990f222af322aff4cd1435888c5686915687f9e7152266195f79c1cfa1332f3fc93bcc43d47619e70712b50e8a3fc79c9cd22bcbf48b3d4325)))))
(k 7 10 0x325691565bbd47f862bfc64a76260d3251025ba9c53b2442cff43d4e5fa65773105faac31adcf39385bcf52517ebb89887aacbb226b77a85596f531070b2171324ef357c1c2ec7a9225909b14331add3a6992887a3a79abc9890f7aaed32cf))
(k 7 11 0x4d94f1f3142adea85a1e26c55a16f5316129720a1fea75f894a26bf3342527131592975589b42d1356889a1c9311e5fa1f0b0ad4397e42cc518d1353bfd773118a244cd4263e878cd49c49a6c27536f309126ccd99c2d7e283052832925e6295649cc5515e7250c579c255f0715624e7a98c45a6d6221f3542cb11323fe4a9b5d94f26441e8a41d2287c955ecf))))))))
(br 127
(br 99
(br 138
(br 132
(k 7 10 0x91112a92b424d521c50b489ac7988356a1c4045eb15221370117a36c6532225521bd5aa341454d49575122a6a1a1d5a1e725287010b316e3f49b592f4ed76b1216232f30fabb216ad9d8449224cab686bf)
(br 87
(k 7 11 0x44cfe5392562a4449cfab11a26904bd4248b4448ab6262464af915a11aad5388d11a29d5a919284fa1492a0c56a45a2a907f8983fc4da22b4589f64a50d270fb3580a6421d423450a1c55a29d1a2b53319)
(br 150
(k 7 11 0x2b42a52283b14568f950887589521465f90f492a4f948c94588ad2c512285f2284b18ca2c21d5a2256226b195242fcaaf95095218a50d24a924a56be522fb056976872c44dafc9192a6212610e5fd4d76589563299)
(br 69
(k 7 11 0x8756a8493ac42c4bd509a4498fd27d4249cb7568aec954958a242974380a2624ead2edf6519431769b5f92524ead58a6448d2f569f692be4589361ac264e250d1d0e10e9917e5ea84b12a8b314e588d6a114658becd217650af662243454c55b19)
(k 7 11 0x7da333b0c52854e3e9f668cd4284d28c8a734451bed53310c5345522bb2f448aed0c58a0ab34c532224b1146993e85e89f68a84495128cac41f6bb438d10f34f9b4bb5f86d46562991314654e1e72f929f6475a2a92a88fcd41a5423cd1254cc458c8c7d8fb6287d96a5fa24a9988b58cceccf51)))))
(br 128
(br 132
(k 7 10 0x1238eab49aaf41ad7a1126b2a67956d345691210ead0da99598ad122bd0fa5d57a3689baea6646a324e798a2a9b2f8591f4c656bf28a24e869a8fe85862cae0e3cc0dead36a656607fa1d751d1325ecd646b104fa055a4956216f2350c9395da1c7497d3512cd)
(br 76
(k 7 11 0x91a8c5992620d7e2334d439312cc3cc9336afea255113988555994625689a334d41c89cc57e1452ac64839fd628b0770faa391a0e59abc5da9a598b1136bb41c90a72b33e859c948fa5693a4283d1442e728cd355a79)
(br 68
(k 6 10 0x91ce4959f7192268c9139c91d0f5a79f719a58ad2474d87892a3aad23acd93a2c11931b356a2dd62534a2a6b1d08131b35424754914d85ce4a4c655b6323a668bf3356b51)
(k 7 13 0x90a4490ac4a109197e8b538a329caf4887d4d56220e91d3cfb509a42f440ab45e95aa19882f50250a6c519627d10250b3466a6aa6a44489627d9a6462c4ad15aa159ce43ed6216b1d23a1ccaf26c87a2ab445af50214e8b41c5688766acd4319066acd42246839f48cb35622464ae9b2128a4ae9b19087599051234d91ce55a79))))
(br 98
(br 132
(k 6 11 0x4c4b38fa475d1238fcb4bd15248d125ea163e53148e3ea30f992a5a1f28756883244839e57b2f1e6498519e64610e830fa96bccad599632ce0eb12921366d548b33c841acc4ad2a4dc8e3f05)
(br 125
(k 5 7 0x5364f1914b8c8a5c64f3350ce3c8a6a2507a8a2725113a6a462460f2d)
(k 7 14 0x41c98c4c8fa2629b2148cf24491f44df27d087a2836a24a9a882cd1a568ad4d889be50f453c8368f348cf237d1531968b12a496a844dab4aa142552323c95251df3455781e65f630f28d0a321ec657ab48fcb5222bc2c6a28915ef9049acd23a48ad7c9e4fb2523e928a8cc5113483dcad3148490a4b6303dcadfaaf17b515489899c4a9635111aaf8c8a344df2a7)))
(br 133
(br 104
(k 6 10 0x26c6b24c9cc4c578913cc84489421ed3624526bf1362cc9b468735b8f62fd273b12b339225d95a87121a689515ebf8ea648985fd450998898afe3a75)
(br 125
(k 6 8 0x5344c2c44ca72cd5390e731624252d2c8589cc4b68e93a1d5a28e875dacc5e9320cf193d4ad469314b498d0d23378892b50ea3)
(k 7 11 0x232a310249942bf1ea8cb348e9133d67219e62750ce49af44752d89a0e47448e2683cb55a17ebb10e5192a28d7f2d988598f6af8ca6447df28384cc8539568f90935fd46620936690f5111a112cd499364399caf0e6234993d8894d844d448999a6749898966bb112ad43e1e32b503dc8d5a2fe6224c48cb35da542c95a545535da644c8bb25443ab566b10ce4bcbf5d95a4b5554d45d95b4d66a263309)))
(br 143
(br 68
(br 132
(k 6 10 0x2cd234b491c7441ab44d92354a8c2b52d83854a32833eeb691ac44b51d2b5062868ca66472f09996a3a1c46321d5abf0b34b55a8c8991464fcee4acd)
(k 7 12 0x5154b24a8cc8c3f5425495af91357d9356887d2349da4697ab4cd928334b58ca4b3b11a21ccd5b8f91a3237ece433646335f3353384ee334523268cd45f8f981a4f252ad8c9291a20725ae8a73445897eb57e83a9324f84cafcc6988999196cb38e91d10e27d33251f31966d441f27521df641c5f83fab59af910e51a262a6875fcc5332d))
(br 88
(k 6 9 0xfb8caec849098ca0c4a932ad1f6509632c6532c6659295a20c7b8cc8c3f53546506498fd908731524b56e8324a93b184ca0cbb12a4cab56707)
(br 83
(k 6 9 0x24cfb44c1fabf499f70712b2d9f65dacc7dbe4848344b695334a39c8fd2a31d15198c16960c6cd28ec723)
(br 93
(k 7 11 0x28cbfa8a64167514cc945496a246a31f2870795ea5a669c5331912d4ca120fe2d9329f1ee462a4418f7238387f21d66951361d4614c91a24282a34f62549b0c2915b83abe50ead152416a23e84f937232ce3a23234a54a97e8991f291a6c7c9f687568f9166791264f90f63132206f94396682d451ad1)
(k 6 8 0x419095f9b4a58d19584ac2525142bfb1c1c0cd8cd8d062d4a15fbe44242644cc650e2a49927d8d06b3)))))
(br 93
(br 168
(k 7 10 0x48c7d91d95b441324d91d34a5646166d187cc4166952c468aa656f5056d12f3978469f4b39584c92a59b345892f414cd4c9f647250d6102bd2d42564d43a64439468d099a9a56627d836ac44ab356719)
(k 7 10 0x7ec4c2271d4b51225696a3496aa566f50893e495a2687acd1a534f92cd5325054c3e4a96bec8990f4d4fd45a5b3112d7c8890f922516969c6aa3e5f610e9917e43ab4951327dcb6620d24395b2123ab111258b3458cb56719))
(k 5 7 0x474b1c64929497d8593ccad8c8f53ed133f84cc747acb552b3)))))))
(br 129
(br 103
(br 122
(k 6 9 0xa488b8cac43452aaf10e93a8c8e923a487d1765ba2cc310e2ce42d19c88b30e329d26a24623abc919390f15f270b14e87757c668e49e1699)
(br 140
(k 7 10 0x47a74a90892728d61a8c548b34e9dc344c35496a132c33455e1522555ed1152578a111a44b1546c333d1c5a93a2fc9eaa4b54793d23cbf458b524a5a9a4c3425460d14a91d5f2711d4253a116a92744e942b5348a11169557adc27a5546c9e963474c868a8446a655e1774d045d1cab3d2856a18c2d68e8d51844ad45da64d1116176895a9a36d1122cc253a87)
(br 146
(k 7 13 0x62a8c5fa745191ea91662756a23448b155e50d2b55d52771763f8449a31f46a1c1214cabcb52c48ea9aa9329394750f254b1415122cc4eabda228c34932af1a29cad4535228e8b187aa67a2642450e9d28d7f272720d32349e7a17f451a339152488a95acf63e474831530f08b3467a5fa4686b7)
(k 6 10 0x23e7b2723a2a643471322756a524f915e51a652a2648e9392a67ab55090962817f278ea7249c48adc5499e7a8f1214253a8713a7e8958e8909fa95264919eabda31f))))
(br 124
(br 98
(k 5 8 0x5d8ad03acde8b3d57c944dd479e9472848f5792515f3751b0d09)
(k 7 12 0x28ca92d4668324c6a35f99c568c9212ad5188cc6d095aa1c212875aadc1a2b70ae9910996a7a750914ca125a93d5693d68a1e3e132cd0af9e8af669d6330b1a22b4d119a4f8d157c668e1fa4856d3f67b132564da6b250ad264b53468f1912a4d9354b5325691930889112ad51919494d14682455a6f095224ad66922993467b1f4393d1a23467218c87a08d19ec7d6ebb))
(br 89
(br 143
(k 6 10 0x19a9f0f3548991a53a5199a17acd4f8f32655e5710966adc234689857614709588b546c51c251287)
(k 7 11 0x66a7c870ad45adc48dea27c1e45543ab4f3929fc2a5ea10e998cd1c485a2484a91fdea3349f2be324ac89823a6445ad4d18cd1d0ebb14d3ccb11373bc164a1065693e79977251494653a54b0e7a484485194eb0e8ec5087cdc5e933571323366eaf0d1a1a6eb70592b59a58866d1d76878c8a316ebd21c8795e43a65eb0b))
(br 145
(br 143
(k 6 8 0xb11a2bd24a8c91956a7c2c4b59c846aa4b57989115acd4f87ec14326ba3f6725157cdc3295a4495309156986124951917a54cf56a4f48911e4daeda2b7)
(k 7 10 0x3e9433759c3e94293a7c1ecfe54a321d4bd41493a65ea8f15f464f53aa0ab708f59e4a59d192be3d6cf3d5baec2a4af0c35495e7710f4e976b79285495e2be6e2ed6f250a95793e5bb0e7ac505497ac302a4a33d57b442bcb147a65ea05eac6ae8f27a9bade330b))
(k 7 10 0x1194ac23c872dd133d15e438a916afd10ead346262267b7a8af047aaa1c1129966a3e33472422ecb71767b928b726eaf26ea910528f1354828a7d468961b142d521334548875a8b7669375fa2632132cd1525ba25eb0b)))))
(br 93
(br 131
(br 149
(k 7 12 0xa925411b453f5213dabca728a1b6a24f5fa62a7c859fa678a93f55e831324a9a2345267eafc126cf0fda88ce87af87ea4d7f1b18a2b4af2fcc618c5aa1268a1ccf21268abd062a4fd31626344b52126896a890fa8489168a7c4466a2d4d17eafc2a5a25ab3d2619a6312a3e8cd4163e6723e628f6af09e3d909344469f4fd3384acc50531a7c57d164db3e474b)
(br 144
(k 7 11 0x20c4c906b31351638ccbd7ef305fc6516a7aaf1304c54113246a833543acebe24d7f1b12659c688c5a0a7c989311f5268b89967334345494c5524c6328b79d2ca083d8feb3859314d6021a25a933316795f1ea3ed041526b459662628b5b88b2cd4e2f4994fd3e7b23)
(br 124
(k 7 11 0xb1c7c2ccfb96c2c59859cf4bf928568fd59a1c68abcbfb1cecaa8c59784fb4445ad44f90efb8ca3f4b25a2fd264b53559c6c4c6ae8d93da5c4c5167a4f59a11a2667a635792d13145cf4bd5b8a8d152d3f4bd166cd1fa48899a5cf53f23)
(br 154
(k 7 12 0x13b52c52df667852d1b67a757e1a34b296fb4fa4c5f9f627ca910e4f8af21d1719a5bcc5387f26c68abece1528d2f53d254cd2bc3c88d2652a58b3d1611b5727a3451b4b4fc8c8585a9a3194967629caf13e5799b579193d10e4fb3636b3)
(k 7 9 0x3cd234c44f9f452d4591a9c6792f799061fccf91c244b4da21c9f48beca38fb8f95f3ee3649457cfe7ec6e7657c29c9f2be8b6355e46b32464565e2dca92364a22691d5c8fa2b4b9892320a5f8bf8d89f47e973b123aba3645697310f344e8aa5cbe92d1)))))
(br 91
(br 124
(k 6 10 0x988c592a3f1b03fa54918f8a797848d8d2f43d0623f4b17a43cbd26fb27a4c52d21f3d3192d4c53d2629ebec3cc657b2304c69690a2e7a4bd31a688fd4c56d5c9ed2d0e4548b056cf516689e57b13)
(br 104
(br 145
(k 7 10 0x80a7a8f227313ec368fb48d25211224697a2bc914a891234bda4a429f0a7468af4593e44d1f4d8978839e9747d9e52233c48bec3490948cc4424fd31c7d2b5308f2b4909fa9557836a048915a792553617a5aa6c45aa4909fa953490922c4aa0c578f28498d2367)
(k 6 9 0x4ec4c48b9da0c979214553147e7647cfb8da4c8a93d928679ad319095527a90cc49ebee36455313ee5e22a67d2c4f5222373d49bee3f532967d88fd2cfb8a8a594b8aa2c8fc6e6313))
(k 7 11 0x29d0925efb0fb8ac4c539f626c329ea69245172325e898be272f519b19122274a726d025f262464f59c8ad968912d67a51919010f2c51223cab62a1f65acf49567d4cb9ac64c4a941a36898a5c4c26d024684d8d33d4a9222053b2353856aa56a33d2355415b013d647674c51721)))
(br 83
(br 89
(k 7 13 0x9ebec3192a66cac4a86b9e99a254cd4855f231539c866abc9d90a6254cf319a9ebee3e4e49c87e9ae7a4f60ad119a9ebe45199b3527b2191dbc43abe27a66d4df6044a9ea3254fe631024c8cd4d51a6b918a920a66a241526b28e9a1a57a07631b250e4e53d525258299a8d07aa32879089ebd5469937c6c4d44c9be7aad83190537d9c4d4f6414df5f958a307f31a54318decda787f1e67b15e8d9be8f0f)
(br 124
(k 7 11 0xc71f13d8f98b2b3ec7da560e22398a878d85fcac7da4266c6cc75325e85aa68da8c2451a5697a90a7a495452b4bd119a2a4287cf44f4c65ebf52a18c47cc65ed4d4626a3ee7b1966c8c579214641f68da2931466433d12b0f4588b54e3713)
(br 145
(k 7 11 0x3d44ca543d532a31223d5324a99a9f0c527a4f696a9828a8a3299668368af4ca0b450c682bf42d9162bf3d3d93d31aa30f4acac204993e89d6289512aaf1029d13580a2ecf211363d4c53484d9bc828d65f408959bc3e8fe9f1022a26d3e8fe634caf43d8546622a67afd2360a0fd3a8fd3499c7b15e1a61e8f06716e8a1a5fb1f4a8991324a91a459a445abc9a93d7ea44d6d1)
(br 138
(k 6 9 0x8ccbde63249990a7c235462274b43e42a907f6295a03ed2d37012b443c6532bd01acc71ba989d22c8ca628dd4e26d1)
(k 7 11 0x13a9f22e431318a21755316c623262d1d0f89cac23ef34f91f06743cc6415527321e54c4e5647c92a3f5323ef344da2891194865621c7b8f91f1219ea3ea8cacc61225aa42638d88daa4a9a36bd5183da1e2334b4fa7413e53a9c6ca5aa68094552d0f1fb21a3a2e26465211014f517131a290c3de731)))))
(br 67
(br 171
(k 7 11 0x9933c8a899989151e6999aa7c5a88997d322025685f8ca662a237013d4194715ac659ebd1324667616aa7c651f8595324a98a5b5f8988c91b252d44d53247119318c9469264848c9eb354c9be36b317e3155a2d6162cc46d1256ad63218a5fc6e4a166569bc85a32991122cd5ab589be424b151f3199da3e4647cc7c8face162bc9d1192b4f22455e4653b150d63f63ef91194ecc4af89957ace26d1)
(br 163
(k 7 11 0xad3d456a631913a22c994ad9e950c59088946444b15469f0d22b5322f8ad1625a9322b517198a8f51171967af4898ad13a4723632232ad14b8ca766212b4ec659e42c24e3efb44e2ad10955788c98b53568af4ad061311f65a9563262ab52622c628af8c9fb4b0b58c9fa62c6e261f64fa24ad24a7db1546f90f33ee3e42d192629c95f90c4ede15a929ea2429928cb58c9bc8c9533fbee36b3)
(k 7 14 0x67cec62cac80c850b26a928bd34462c965f150992d5092a2d13f56fa99e63ccbd1fa3f6c6d18a83f6a6406c6bd09a98ec679b459e4ac85a0d5f3ed6654c96a7a42e5e3f676254c53466b637cc7c2f4d198966485397c8449a280cc44597a3f5a3153e69713)))
(br 51
(k 7 10 0x8297a67d4c928bf8c8cf24e3689a2c33d3a568af548d12d4cf498938dcac2259a1f67d5185f8c51f69b2119a3e9a34b22a7cc6e269f19e24b67090c659eb5548cf232b55e91312a5695325046a8ccd4495ab57c8f53145fa764662691c9428cf32027ac8e6a7d4f879a2623ccf91d9c4e92a126a923e9d6797f53236454f94c626224bd2429d2344e4f97eaa29591a7da357)
(k 6 9 0x153151f689be4465e63e62622a254ad7cc4d5e8b17e3e55f2b03eb44fb5e94618a3ec546292a66be6269f113ab8cd1f67d4f8a93d479d0479c944eb4446d0b4667a1bc5b898a90f24790a655eb3))))))
(br 87
(br 124
(br 98
(k 7 11 0x90a1f2b083130adaba42519213f60e47d47899f4486564bd352427ecae3613d31c4e1ea7091cf6320854fcf62623ca2a42a195b0c2847951a420839ea8418c799ea5433d0220e8e3ca368a234839f48315b231922363251e0e56c4eae51d218dc944955b09)
(k 7 12 0x4b53db6ab4d1237250fd5094743da221e9da6f6d56c4c569a2344ad898d18391923e9ba0e4250f5318687cac8c9dc4e5fa186919eb44eb0b0fd888fd8f87ecf5159191947d2b859131668994d95c661e24b1507526a9915a87a98c9598c71f8da9c90a364f49ea549eb463e20c4f5424ac3e3211a8358d1b928a1344235432112546a5a95090a850620cc348a9687cf656cf))
(br 89
(br 83
(k 7 12 0xb52569aa84d12647a9438c9194a99a081318de953365668c3c6293a549424393d58d0f4abcc95891c94a1a930111d9ac65464ad0f8988ca02691e64661f453f49d1327d2031d908a488795c059a591a23e9521f53244ca318a2574580c851ac9)
(br 103
(k 6 8 0x1359ea84a290e51a642548e345053bc3c4c92b8288ea664221c83a2d2af31fa8791f20248deb675189d10e9911a4e9a51d2924c94795bd64259119186793453a1e52a11968a1cb1c1d4283)
(br 98
(k 6 11 0x9d9ea792a451a42c913a56a32484419e610ea2a8d5b493c840a7c28d13a48308f289d16428d649532511e242c91e51a46441aa431a0a799e53ac320b09)
(br 78
(k 7 13 0x318ae792022ca928c9195088f98c7f0b28d3c953250d20c690a26818cad451a0228d3e27c80a059a82c247991924257cf366a0b01939199b8731ec6b2328383b0c2327aa047ea329f3c89da0c1e6769f9082d9ec9ba1e7f89b445a90b8793b079c9cb69bc950f9090146485bd54699)
(k 6 8 0xd12b4a14ec87079c95422a4ab93793d255a23ca127c8768c5424f4924b35508909f4a289ec652790ab532484b510940840a8d92484f2ad15a83a84ff01)))))
(br 103
(br 104
(k 7 11 0x21e359212c92b4d835cf522a929a1a448c7c1d5525a4d32b0832ec667a4e5198ea8490861a4449cb63c9d67a9907b20e568fa2a0ef0f8c91f4667a4654b14b8ca0d0e21c9990a7437a1e2449ea731b1254651d3f4ea73a986324a8ca1e465fa11c548d2638e9d44e63a91a1831acf3919ca292b4e61e465397e9d4a48819ca46464844ae1e8ece487a427ec650695)
(k 7 10 0x11d808997a9649aa4e80a0e20e32a10f51e7494654e46c8cbce4a3cd320c67a921a4a32a72369390f9ca332512179a66569520e426320ba91254b1929194748fa4a315869123249d3b92bce42296f3037a564a8488e91a955398c8c82ba2ca59ed422749162b0e56a9))
(br 131
(br 104
(k 6 10 0x4c93e80921859f49188b226a9a4e7f8a88fc6491c9e0248616ad122419921d6164acc953bf43a932296919ac90a0d3e1ac5f87fa59cc834384ee329ad2cf629aa0a769ac042fea691c7cc69d)
(k 7 11 0x4e8c362bcc1ae0249499424919e661a44fd4e923588c30d66193b0962a7ca3a0229218d52a153895858913f414f4556aa47ea12958f8fd42495186379fa18d22a962cac629133ce4a0d69d06b64b1586226918d7012c49d4c89d2c479a9c6294f1921658a652a1e6a7226829324f51979ac4a48ad3363215a6b4cc05161ea61a744cac48f863244f350a9c538850c69161b155321))
(br 138
(k 7 12 0x12507d132ad93c05190795691f939fa4ed2509192b258a30c4ea663213284c05199aa7c6289956853ab4c589887c4cf39290908b53c8632a9132478752dca72651644d372271f4f8c90849751d3f94ea909f3a94ead13549e4221e7d3f94e9901e61e634c9532266343891a27671fb1f4fa74a24dca1a9c48e3e9f28e3f850c4d4e8b09d1fe6e4951353891a75632334b8fd4cf6d1)
(br 145
(k 7 12 0x3151f11d43e7a58882962a795aa4508a153a168098b21089a0a90d5e0244d1f4dd3a21e4cc4d2121f0553b448c8a77aa3e3cd8a2cf0147cc54f8c518b370638794b0c70f4aa9e561f489a32a742c49d860cd1f4fe35d9cb3a9d170114ec59088f25449c9b569574cc0427e4e8584fd5e3e9d16a22d5a1ad3a4aa9da251)
(k 6 7 0x10b31501089aa58a53cac43e268584ad4e8b8093b28e53cad1362c84899214ad138092b2fd2144e16d1)))))))
(br 81
(br 124
(br 83
(k 5 7 0x1171309a8b34345c649788aa2cb3a18378c71f22b13a9862bec3499b190c589c968f1b)
(k 7 13 0xad3257e4fa244f5195e95a0c6bf27d12671195e95a3348d192633f427d1a8cab4b344a1c43cbf27d125687d96a5fa24a10bf44c648cab4ce2d47f16a8907da13433fa32ad43c548ca1e119879dd7e2d4849f6ad43c2c64a1e0855491329b1b48c84cdd12c34f841a248db24bd23622a929f4f21e612ad43b14348b53150e08998ad4ce4251b9285a98a22ccf4743e32cf))
(br 144
(br 103
(k 6 8 0x10b4ca0c91062a4637250695e92a167574186987c6434a3218e360d31949d1621693cf51959c041e5164c86708133a9e46f5)
(k 7 10 0x46c1f53e9d13b0b21693c0429d5264b1431462c3e26858a9116a78d97c17ac362919315278083161e2f5ea2b6333d081264c62326345c054f2304ca7479132bf0cea75e865186ad11a4893ac513249cf27d4f893c05132631945c542c59a3143cc9cfa2c46487d494f2c5438a3a4f0111329f1b31c3c4f5318db254eb3))
(br 154
(br 89
(k 6 10 0x11f42ca712558b3c4c5253d446cc71908a98e325953c3c67884b150e8312343cee0c743539234ec5398ccf9390949d0f0103cbec7ea02629dcfa276b1668794248aa12fb46d0e9f)
(br 79
(k 6 8 0x4e50912791a657b010fb4484caf60230e33152028c87d0fa991eabd91ac4212bd1f684a1d621f69130d52c5)
(k 7 10 0x1127aac484b147e8632663a31445c649918a6387a9c92a324f519878a72128dc9522cf1270ef0f8589d46e3e2330f62899426022c4c50ee93c044f63a878409326380a9e461f6a1315192467d9328c92784c062a29cb526452e9e19d0f61a131921e2663a43e32f52724ca322333b48d2784c059ebd)))
(br 94
(br 164
(k 7 11 0x42c55e3693c0429d365f909568bf1f10b9c861a135749e0240448b1454a329398ab14f8f519cad0a28da4f0153c8c4e8849ea7f589091e58a46d278092753acc349223e89f629234c4849197d97f278085fb0ca71230908b4250e7956c543386753a120509a672a70cec34263214f2349dea2131f14f2326227a6f2fe8e5546353c6c84c9e02cf)
(k 7 10 0x17f0b3148489b29c85a4e774cc048f90b9397c6292780a3e23284ab48fa3693c742049931c054f231095690962a6210e53a4f09808671272fa1c8095aa78cc5484932202849fcc543893c054eb327a62a628491d7a898c6c93a373909b98c26021394f636116691ce4ea729641a0287069426362feae9399e32cf))
(k 6 8 0x449623f98a870c6628594686d10e8d64a9c6299e404c5a090b22a8da1cfa18a9f33c62a1e135720216e4a27c43ab61218c66a7a870a73190ec914d18cfa43a7df727)))))
(br 135
(br 102
(k 6 9 0xa71354496249d2180a7c7a93980af44f96e3fa8e85893a7c7f2de022144ea32a108dcf66a4d4b28953acc7d853c6616f9)
(br 84
(br 103
(k 6 11 0x88a373d11b908829624aa2e572525609d3b94f35399864d67a588c54c445bccb330e43190e65b9370f2a129d862364f5164c53b2114351d1a95c1566d1)
(k 7 10 0x464d112a2ce7b0b0932f612c524a2ce322cdea42e56b1089cc4498ad344fefb618f55883190949a4451c82a4cce485133fb0d8a9f12512719089459f68cbe4d18a89ebe52185adc3d8633f921262a6d2d5d2d859cf6363d422d1b9eb4424ce60b69d22e7b2b8285996c8b0c6910c9989f2599cd2a2331524a7ac8c3d63a7e8c99eacd62a7))
(br 78
(br 104
(k 6 8 0x2d4b31155e8899fd669f09f8aafc286465868b5f9190f28c9332159b3c6492a0c7150ce458e61133d31cc4458ea22d024cb3d7ea7)
(br 144
(k 7 10 0x61c9e02186599a54e4c4a12027a8d2b35b81e566f567ce492822e62bf8089f29cb314e59b3dea9924a8098a27c61a2679a9c89ade62c916a53932116b717e4aa9cd22dc9f102398f6a733d8628e5b94eb333deb19)
(k 7 10 0x3d48ac644662abf2127a861a2e32cf0c64592aa70795e8891f7010897da33155f87ac8d629f0ee33ca74a9193d4808598c9dd62b310b5990b5f893c053e17a9322c414b13bacd9e1928cd353d18a224993267a2352731603050c318e6267afc6487b858c96291967a554f2b)))
(k 7 11 0x7c9a2670f95b88c88e5ba4d7e8b2425fc2c5f97a689670117ab10b3344f91a27c99c828ba5897e8b5089ec64b10e23bafd32cf0c644d6658844922d13e4ce112d10a18c889688fb4adf2bf2c4e60893267a224c980cac4c50934b441d54d2f4cf8ca12286cf7cafc3251990ac516a7))))
(br 141
(br 69
(br 103
(k 7 10 0x46642a11862c5666896c68919909fabf256242d18eaa4509a21a2a90c333a84ba28450933014387d2856212741d865bd54fd2861d53a508b749b457eb509330d42187559885fcc49acf5f62fc30d432192921808538fb5bcf45a9528394e4c56f2114e5bafda291)
(br 128
(k 6 9 0x5b8b13facc8c93226942bd0915386d2457ed117e53899324fe1a4f58c898c1cb35bc844f94e2f52229c59adc2cca6ae30750c6642cd232849322ce56324b7466422fda2b5)
(k 7 10 0x1f62863254c1c24d7e8917a64891548bd4a9212f59b232cc498a7918449f45693ea13ec5aa42465fa3f9534783966b1053cf4bf0c34fc1c61c666a2844fc64ad5e85fc95197c893a0ea9048a4d6abf13623a691129154adc488935fa9da315)))
(br 63
(br 84
(k 6 11 0x1254b5212cd0b2271506348cf40d18ac4d2261a7c318a9b456e30d3e59b24344fd3998641cfb498c34f96747125162f59aa4242ca99f7152cc7db3da31d)
(k 7 11 0xf248d922032341d3f211424c98684af41869f5e8fb56b447a9a2509093443ee269ea0b4927230cd23cc8602568891e4a8a467d4facc10e994260211343a24438c6a12262248118d0ead7c87cc4c5d68831c4c8095a64c143e592112f956a1d66b5))
(br 51
(br 79
(k 6 10 0x2b4a71fa8cc4c588a74887eac4fb231229317a539150e240923311f4895fb0c808a72c60e16335449f2cd1626292629c68a4d3631462ac52222682c5482b1586a9)
(k 7 9 0x67a9c5f96e2dccf53c84498c5848cf618a153af430c6353b444992b2f4f953b3480a12126b119ea18c831a8444a6c50a4c2457e4659aa77c8bf1135b97e9b15f5362682a4da2b523a16ad19588fab498a7b1d5b863113488b15a89eb451312a6390d4c4f6263152a58cad4ea9))
(k 7 12 0x910eeb51529b0bd3453a3e47ca32d15a936bf1f22f53a1330133c56942f95aa1c2b480ad57a043a256aad23e6791f49512917c88297e932a5a2b70ad326426685f99a5ed54d15a866be4d14885e99b550935ab465641ccf17e66be45aaf424c9d0d23aa457ed11b87e9195aaf45f853526bf5ab443184a91ea6254b195aa64ea70953254e242a74e853c1456a1d6a2028708980a9d9ab3))))
(br 69
(br 103
(k 7 10 0xb38c9ea5b0b30d3219282c9e661c8632a105959b443452224a68a126330e56bf0bf80a322fe6a4f484c14b12128cafe5614280a643cd662c83499c34bcc5950c6642213050a13ce3284a1c0b32b49919a1afda2b5131959e6242f320a5892b2b928f34ac4c5e7218c89127b2b105a69faf32568cc75a2a9)
(br 128
(k 7 11 0x2cc1c4d2bd17e59b442e90e8289f5886324cc35f9b4599095e8619ac87689fc265095e8bf68a4416739524b229cc32fcd22fd324c593211260fac953909324ba2f5621433eda31541c8c9f6b3438a9a9c4863284a4cc35fad48394941d7a48e42079468b211ea7959e75f14f233ed66cd)
(k 7 12 0x286893cc68c8cb30b395c143ecb3a486b54c1c7996610e34bce431908e99a59324ad3d42dc64fb5984ad427d92179c1ca09f723192b39eac427a58aa6923cc3cc54a467a98bee6a15a5f9e725131569e7199087315a5fa4cb3296474913257f4348c9e90e5fbeda315)))
(br 57
(br 84
(k 6 9 0x18b0930cb5344b31f6495e6166fba49a2314b195a3c5a98623b1f33d0b68adc3b96619256b4468bcc62a7b2b828cf24a8c9eb1d2f4fd58864cc464c1cb333d2aa7)
(k 7 11 0x4392667afc122909fb3117f0795a9c466564c98622a5fc06122446d7daf45e95a2249594331a9d7ed10fe9085b3ecb256acc29e0a9084c8679673584c045f9629589d90c657a112a11052fd12a7085a2542478894994e6720a5f95b090c929b094386790e49c244ad03195fa75a2b5))
(k 7 11 0x202b530c476030920e569862b4f31f64fa7484a46569e642602cd59d245a858c06123d4319269130c48986f3548b10637da12a933431462c955266b0d3e0f327d3a54cf4425234f9e6cd59cd4919865a8f224a5aa4d231254fbcc1a54e3e96ab3091a7cb380b0d3b21286499e6105799a5663ed863cc64d448290f095a84fbcc5a95a9324a7db0c3c8f390acd3ad1))))))))))
(br 131
(br 87
(br 104
(br 78
(k 7 11 0x7f25664a6a44e762375340d13a3aac5f9929a8bf21e8ec313590b3c9a88098e4e8c887a0d134f887c0c4266a8ca0d9e26a9143d872f242486325352d93867d2cb50cf47d2b0f1278099f219a8a94651315667c85fb23106648ee59929a9859c541eeb32d958832ccc39a895aac3d92b43a86430b)
(br 126
(k 5 8 0x50992515531540448d224ed234aaec3a92d2271510e55c85221d52b0b08b549221d52acf)
(k 7 11 0x9da5e9487f0950c69991aec48e969792acf9a848b3e4e4547c9154a52150915485334d859f4898b385890adc9f2642dc872ea444393e1ad1f5ba5576264aca8aa1090c8d2ba29ea9525e4a83e586a116e85a0cba9167cb421e769796e10f1f276979fc9d8b5484919195146527979ae0244c4663f2330d4e2451921c1e68a9086b47d2a40d2e10394d551f48add761fc3fa429925490a5a4a5498aa4616ad)))
(br 124
(br 98
(k 7 12 0x21e4aab26185da1f293cc4a92b27d43250cf50b0e8b3d27a7d14746e4a494a3d343eaae5a440a8f5787a433d898a727c8b1e6679e45da5c6792514f1979a068a8d29a5b682297479283ed2c468fa45c3e7a1547d9d82aa1e8b61a12ad242948fa0f637c8d4e13e55c6caba8f1312b23a092925691cf4247459ea8586fd)
(br 103
(k 6 8 0x11a991f44c9199d83e8a959d164a29c91a7a542527da68799234f28b2512b42e8a48b0e5a52d0f23285d144866a8ca1687b0e7aa1)
(br 93
(k 6 9 0x19a99094ace8a26509968b7123a2a667a7e81ae7a994259a9510e5b94e06b9ea448c88148e7acd4c9512a294ade12ad)
(k 7 11 0x872642435551542b51fa2868a12948e7a8cd1479cb5324656a1dc5152d50cad867505095ac306f12b454694756bcc4a8fa7e95a66c8e5229aa29457ea85192b616334fd09730e162167ea864679d144ba2632566123130fd50cad8628a972fde75703e96695286466189579c3e7aa7))))
(br 129
(br 103
(br 132
(k 4 6 0x1350919ad3427c9162cb47989abd4c54896a9d)
(k 7 11 0x4d53d1323e9354b5010991f6473d48d3c43c9197c94246922467ab527a8088d8c92326a889ec4a942444fa62a469e4a4a1143195a9291624ac8c316572f92d1411b0111a4ea844ad35aca8a27522c5908ab121a3c3c1dc6f13e3a8a1315228b3c85498a7ea44d7239e893a6a7d04f1ae460ba6387a841ad22c597b0c2c64630c7e92261c8cf294859a34879c491c9d32f5))
(br 93
(k 6 11 0x51c2c47d7aa4a121628fb4d0c51f69a9fa7a1229e9f4cc8c4053221335438a2c95095b90962cbca2a12a3846d148cc3e9ef3)
(br 98
(k 7 11 0x12f13d484a390151cde79a6c8cab232f314594a462a4c94a65e4bc3fa3f4579c9426eb79487928b29919299792f25e7f79c2497890974458f679a389f2842b5424ec8491bf42b264d365e3f64626e6f4bd4794a44d6c3)
(br 128
(k 7 10 0x8b5b86b61d1ca3856d14a3b363ef323e53d4b3f93d51d9a3f535284a59fd1f1417ed1d62465274d430e7a9aa82fd35c8c52652a690923e35909264fe81a88911dca095a554a1409fc91899409ae4e2654d2c43e9ac8486b61a766b2f)
(k 7 12 0x4dc3bcbc91a5e6b2a621cb7979fc3d5325a8ad2846b21eb361d1c505e64949293e99669234be131f1e61e621e4ca7cf39e9f487a5279a84fe1fb2325e9f24664ca4d61fa950a9116fd35bd4252f57e9f43363244d455a9193f69ea1a384da6a939f42067a49cf392a844f4fd1aa563eb1)))))
(br 144
(br 97
(k 7 12 0x1330b1172328e48cd62b47a9ac3ccd25551542d47aca855242c798993ce334759a742748d5087e8fa66a849d14780947798aba8f0164a3566a716a4c91a4e859a36022cc997a891a17454b446448aa67a5d080d649a3ccc64f6528d1529d50b3c2c86b4889f10e2759e818c89d0cf48a2cf208635a7d920791bd5a8b19e810ce879924fa142461aea66f56a4552c5)
(br 121
(k 6 11 0x14792a6a17c4cb361648c254ad59d1d1f8cd14037a354f454f541ab891c669609d59c668f130cf45856d144bcf6d647c53d243ecf68243cab22a5388167d2e4b27)
(br 145
(k 7 14 0x1faf50fa4151a2655b450b1404cf459014a49933d66b515a4a4cf2edea8089527c4894e1fa91678f52557656a028b35894bd448976459353f4bb4fcf49ac04fa0fda3ac4a742c2a48b4893ecf4054242c2a49d2b4f64c93ebb176cf598949bccf12a488c94698c53545949927d15282891678bb25aad1633d96f58cde9112256d16528b62d3c93a7a0b17e96f297a854992ab1222468a1228b7aca58b41)
(k 6 11 0x19e62d147e8a762bd44159f2712925262bd6a659c6c0de4cd155a64897b190603f94e8733eaea119f271275aa9ecd59c2c2025d95a2b54754d8a8b2d56e51e2229e4c9bd7b2ee1713))))
(br 99
(k 7 11 0x8fa7c54e52b723e0feb789cbc5685ba544953e5ba842dec71f588ab26a89a7cb762cec508b32854e125b1ac63e4d453a3f2b628fd5253580c8c12b356291512f62cd4fe1bc5692946d249497f3553bcc25f45378ad06f56a032b4d5324049ac645091348d256b0b)
(br 149
(br 84
(k 7 11 0x7991f558a72c4de0de59c959e951864e87b5d837c7d4ead1762ed0b2c84aa9cbb59bd430d3a51408b2e9233dac83ca533d4168ac367945254234fd37c4d4ea10f64f8a3a3f4543cde1627b33c569237e9bd4e43c45a46408b333cdf4515a919289d25ead848fd06f51e2697a143ca5c67a2c53a4586c5)
(br 74
(k 6 10 0x5241be8a87ca44a68a87a64949294d52748929879297e83f50f379e58b4112951d6248cf35388711ab35d8f512fa8a534549d9e28b2962c945397648e3e3cc9d4b58b09)
(k 7 10 0x50ac44c93d49542cf2ec93830cf2cf2ee6b0f0929f56233e4e424c32ec18cfa9d246b19aa440fb13929862c49693a9184b14fd09f8fa16494ad2749aa16995d90b3f4939fb051fa5a87d0928d4c8b5217453f542871293d85943b354e24e30eb2415291e68aa106fa29013d5093ca644c92782ad59e21e8d1e4a2a058ab3)))
(br 154
(br 89
(k 7 11 0x4f986a1176a93245aa6424b1b3f8c333dfa4ee1e1bc5d93a9f09f878a1274fef3080d153227612cfa59e42649387faca861619e3f98a5dd5e76566362845d94e24aa13fbce968713e314bb91a162642eeaea29fb4f1eb25678bb29cc528294a4a849fc92a130f79a5427c92bccc34e94e13e40a5576cd)
(k 7 11 0xf53159353092a12c5648a109d31916c587c8c1430f67891c3c9162b0c4bc9d8c87950861cbd8a3149d4abcc2972518b0946ea66187e9f50f47cc5212cf09d3583f9f41ae969d3c861b25fb010c5458fa4caee460fe43e3e9d09d84b1491884c8e4e1f49913b2513a3e98b09a5895232849e61ecf11f48d321c4929f4c5a584ea54cd87aede69f))
(k 7 9 0x29cbb27a54b3c9da16404a96789511aa95d85d9e68d53d144a54248c46b2446bcd4e2859e4ead48da5233e762ecc985bf42a71b82892a129f9d99e29c21d42b512d20256ca5426f858336535752c5699a33d0145697277989e909a8d2cbfc6c67c9e467f))))))))
(br 102
(br 99
(br 133
(k 6 9 0x2843f8f639ab46f0cea728a53545b18810ad98be498cd6a2b511fa2a4e13b56be65afb15596816a812deaa9712e539be5e535512528c9e437cb57f33)
(br 128
(k 6 9 0x27c99adc84848ccd6f293cc129a9c954d9993349c50ca45269a8929b0998c8c4b8de24681aa29b0fe31c9ca6c653e25ca6994bd2663ca456f2f)
(br 93
(k 6 11 0x7f43cb320689a76099a8cc422c7e469f125a884aacc9f9abcc21292c7cfb0a4a2495b18e3319191340e5e2a2b542676131a6a2497a7694a541ed2a4b92d48ab666b7)
(k 7 11 0xa4a5e9d9f294adc54d29213335593397831c7c244de9594f4961f2991a9c2cc50a9e4622c509fde6264429253fa855622d6e2ac8b0f29f15a142795553f190ab568569eb7f5553e49493d2521799fc554166529156ade66256a11234c922ad2dc8ca4218c8c96e83b1a7e3eb1))))
(br 79
(br 93
(k 7 11 0x1f21fe12952128cac44051a5f9f2912661951619499a561240c8288d919514ce23490a5a36633ce4a84cd4fa79246213239592f48e0622c91a9d097c822e067993d29c7d91d3c458a63eccc4697f25267099aa241f21f64323469234d8f948e3223f0315198a3f2312a44bce6a99)
(br 128
(k 6 7 0x5096249d67492363f52e4cd273f5172b0fe4cd2745822d43238cc84999250f33d918848655b95a5e9fe5f03)
(br 88
(k 7 10 0x6b0a13c9fb330fd91a6b1f27a7ea329a9238d8fd1358fc95098199c79a3e24735878a113b211121e5557a92d1e54335999354f44492d444f3331e7251ea92a64494fa8fc26067f1120fe7e9e4fa2067f3f54214303a388916e938f59a9fa8c9641752317b1129691cd4f27d1214d4fe7ea86668b)
(k 6 9 0x2b4b71f29a89a9e64a84acc81a429a8890fe799290f84890ab53244c8d464a8a22908955e9fc1ad2a44ade669d0917c9239a889246362427ca270f13a84cccfe11250ccd16a7))))
(br 91
(br 129
(k 6 7 0x48ab44d88b48c047d936b11f64bd1623f2921d2a4daec5ea42266bf47d224044a4b28b3ecfe535554ccfb30e1e9d)
(k 7 10 0x23e213273fab5010914e845c6d3380923117335d88313a9106b99c06a6bd0bb968bb8d92529cc34e85fa74b111b4ce0b011625d92f809a51905da6646d33aa965232945c842631b5388da4499ab453c3d121162d5362354e891234cd4e952664c4899f72f4ce9a4ce5a0c6fb0fe8b9eab576f9))
(br 95
(k 7 11 0x53ccc4cd3ac315617733858bb79844576872129991153aacf32670b95a543f891116a18087f08b9983ca5c99a2d86a14e83da5c7f22c9953af479a161871b538872270b3cd76f9056c04fe545355d9114055626c45ccc26e5f01618ac8bb40a6c4e89b5dcd5e703)
(br 83
(k 7 10 0x48c5593247e5648d769510f21691aed3225ca99fc80a2d42bd07f04bc85498d9be0210f355d88dca54711b9aa8ec32421be6b2387acc84916244ad1571f089569314d5226f8d82ccf7235d8ab06348b0e1ef9)
(k 7 9 0x11985a25f2b524212a3bc2df2ad16a3f86b0d71b204a180843d86a14eaf480842d0e79a263e16a84bccfe1e661a2461a761eb313b4ad0e206164bc7c8fb1f57b0b9987b9183e96a84a1687598459332107722d5af911a4ed0243acde6bb))))))
(br 97
(br 75
(br 95
(k 6 9 0x3449920668a74405020fa9d2250145ad41f49f498d14e83ea6495a054ebd2161e69ac06064b48ca74fd6889890ba290b93cac80c0d7a1294ed1d1617a7ec053ea1)
(br 151
(k 7 11 0x121649e6a9344bd17a688d1648a77993c9f13e1ea9d0f32e93aa10c990b15521f44ea85a21e48b0a94f89f2449ea11224fb157b3309913a53bcc6293abd9a8f39085090962aa4a795c3c2f87d21ea19987d0ba4e97aa1808648baa90be37af58b03)
(br 135
(k 7 10 0x3152b1262676d3d45096699d653a62cd42534562be42f43ecf54e1f4f52528520735262f34e85ed1c7ca532b46d2328e8da56919e58b2111524701316420fd98ccd3d315f2284c5214285457e89329d52629be5705)
(k 7 10 0xf90c564c844858b0310634482af60333246243476287ac843a9930520b018d88598a91082a9e363166685b245ea0701a79bc3f4fa3cc5089368c162a07d559e493a66f3242938f3234b799c1602266f907d64a467cc8421a3699c158a9f))))
(br 69
(br 103
(k 7 11 0x909224661ea12cc4848ca6b0f24e9aa4542bf0e24493d2349e8f39082f643014f5319a9c5322373110fa2a631917aa6a7a1224f0d24099ce32750ad479891918284c548c85058d8b52444ea522458b210ea4f86b48cf6063cd370f248522a3c8e662569a97c3893d09da39239e97543211a25098a28aaca867a7929a9e93d346b21c489988a1a2c161ea9)
(k 7 12 0xa90d1998c581cbc549214ec3c98882a4d422261e244938df2110589ccc89a428285d9ec3c999331ae4682bf58a1ac27a1e834ea7c24e49d0f7ea847cab52626635c0c1ad3250af6022b72b135544fd95c3c0cf4794c6c9492935c0c26a91819193d4a693327909a25e8592f6221a290a4ca4c4438932438d33507190ade521fa5bc84bd82ccd3abf))
(br 129
(k 7 11 0x28e44e66244d6c509e4384f8794703eaaccf33089ccc92c849127afd339ad3e13643ca44d89aaac9b338a12ace7335fa7433824543211cd561e4bf18d3e2850e1424ea1d6a19c274cf3d08d3392211a672467aab044942791fa6b9ea7d52cf)
(br 57
(k 6 7 0x33cb314e43d9e0b390b3c87863939e6bf68a74414de4f495c161e2670f5b879c9c5391b59c3d9ea9)
(k 7 10 0x2cc48d2b59a744e9564ad26a913abf04a491cf6c72141552a710522a62c86c624e6613d888a982cac9593d919e72124699cd53a9f03cacd9e5f83cc843e91264c153e1f228566cf5a8209bd0f21e16650cf4df2121e112b337c14315f2284c582a7c7e86889d5098b5913a629234d67b3190846d649382b3d531b)))))
(br 122
(br 99
(k 7 11 0x6909f5d84fab6024858a79092a7d3b99aa42769f18aab99c445f8af8ad9d9fc99a266f2669dafd563ec44cff374ec89d3d6f290bd5485e95b335389f151aa9fca92a29396f295884d96ead12745848c9e12bd8083cd641bd625395a5eca45454ea915a1e4a2a6a915ec258b2f12d9982b6a2a709154b465e1221f526b12b57f0b)
(br 93
(br 103
(k 7 11 0x1e41e53e4daf41f66a7e88b2465e9f53622c45acc7d12396bed2ab12463f56643d3304f9f52b239a887ccd099584d69f23819252469acce424d50b17e4d6432968a742429b9182f9314dc8e6a2cc3fc8e1699)
(k 7 13 0x20687242b7103918b34d4d185889b4429e8b91c847da47035b9fc4853553935499215bc3c459a29da16bf1218da7643e5634487d1e664852b4ce22035cd6ceb12568191b9acf45e9354cc84a2a42abc4c43e62a2a429e9216293d266a2d3c589339ecee6a4d49ab25fa7d0a9a48fd958a92664248499cf66a265218197c4d4fd3e93d98845aa48962a6e469f))
(br 75
(br 129
(k 5 8 0x12325e5bca43796e19237ab4b79783caacad15a6b24eb391c0421e79267219185497a9f2de5ec5)
(k 7 12 0x1a2b720c4257a6892f7da56858808794258b2b8792b34468c863693101958b740454a9e42252a742c358d284849e426b4cc057a0d65596f01689350ab3c94f54c858b230ab24c6f5489d0f24ea12935e8bd21615a9397aa49e24c87aa44be42ad45a562b44caf4a909aa657b01242c54fccc42d924053e0a74d5927f27e364ad3b18a1fc6980c8e1eb3))
(br 84
(k 7 10 0x9145cbc324f67f059c8d0b8d9bc9090922e5e2ccc591c3c398b314794d4d213f8569927f9383fac60687adc1acfb0833ed7a55a7666236819ac81bec7da1e81d1c7d93a1657a242597eccd624248b26a90c6c90c3c416569a88b90ccc90a7a97c0d8a9f)
(br 129
(k 6 10 0xc60fa793f95a4257a9f13e49d3567afc7da12b71fa17c939fa7d3c96e0fd3eac462aacb72cd9f23099aac3fadd7e2aa914ac5bd1d9f29)
(br 135
(k 6 9 0x48c998b145891aad4e1124c8f33d67cac3c891c9d332112358966132b12f6665397e2465455599c9c5897e459673b1625fa46566665f1cd9f35)
(k 7 12 0x2929aa424860a9f13ebf17e599a27313e0fd58a0d9e46d332a68d8fd99af4d123627c930b2cf99c857e8b0790f32746d6227d350f256853d2603275990926484c6c4c88345ccd7a12933d165914e2fd16691e48dabe27d2393a66424cd0b4a446e52075488be43cce164a51ba389aaae02bf2cda27f)))))))
(br 132
(br 67
(br 93
(k 7 10 0xd140cf91339489d88881cac4669eaaacf339ab3c959a24ce6a2f43fab5f33b27627c9ab3c59e6afb13e971a2bf99bcc4056e8c825d5ab713b196884bb165614b4cd5ab7544c57c8f32ce62cce6a12a4e92e56adc12f4512e329fd5b514d6072f)
(br 75
(k 6 10 0x13316f1f09d68868ca45997b151f31f568d12ccbd3ce022f5353e58b590569cc931a3339d9e6bf0ad688e679849cb74655ad118a4d602bd9991f406072f)
(k 7 9 0x20262af4689cc48880cd4d199a2c7997a44c97a6b333cda27f23e3cc799cc8b5f99e1a2c925ead404f33f8cf2aa80ccc7f5bc0c398688fb99cbc49d26404d199afc6896e38b3d161124cd5af922679897b2445bccad99b44fe46479a5e9d1a32913597c04516522de5f1f0d14eb3e06b5)))
(br 77
(br 99
(k 5 7 0x16e88c7c6289f5dc8c2ad234fc4c58d7a3156e534bd0fe418f2ad4fcbc9da5e5a8934057abf)
(k 7 10 0x3149f15a62a02bd15af91e63153e3e56e1e4b12fd9e8b131a68bf33e5627ccf9a8cf7cc6c62a3e18af920262af65e12b5ebcd7e971314cde627ccf91a5e33c4c4c5918c91c6669f9a89697a9f13acf9584c51f4acb4bd12e3f8795bab5f2bb0bf999255884b97ef35d8bf1f6024bc2f65eb70c95da7d8a16f29096a5d2a58c8c3165a92cbe3f03))
(br 57
(k 7 10 0x43c4eb3c18f1f43d5613b0f21f29315e6950a691156aacf3639035b82ee6ab31e70367ac45893a568d140c4a95ac7558f95b868a759e1f2ad27481c645396a21e31a56d140d3b3579afc16e67aec62bccc9548538fab518eb1262a9a6899867cd61ea91015bc0d3a4acf91bc2fc6f53a044bb24932a67c91f81add5b2f)
(br 72
(br 98
(k 6 8 0x4aa5ccf226589135da7c798b1968b756b1c568ada28cf24697a7ca5ade5b0316233c9f2c65a29d3b35276a986f27ccf12a35a970396903a289f2766abd)
(br 91
(k 7 11 0xf923f0396888d253a8913a5ec044ed765e93a94881cb481a763e950949fc932eccf9685fa0c955eb442fcf618455a9a7117e3c956593f8de06325e59a6c94a6cc444df281d56522f6024be2a106c70fe3d8df0318e2c49d3f98e3ead)
(br 147
(k 6 9 0x3fac45a962930b1a6aac15256a4e5e97097a4cab56889a5ec73469aa7063cbd2631d0355afc899e668a3e2c4d14569a2928092ab12fd3a29a8a9f4955ea7c5f95229abf81824d3abf6897acf)
(k 7 10 0x29c58a7d2f2fc8d8d19995581b3c25d6a559233cd4e3cc79a469f5d891956c707d9292380a7d620b13faed9f4f0ab2c4fe3cc935f8b11a292a7468c544ec053e08b4eafcb109d38aed9f3b24a12667cb5a224d5a29cbb4a94d2556244421e9353ca4a9c5626a9))))
(br 98
(k 5 8 0x25503157350c94faec559922f65e9704f9571344887aad2a14591a7c951e6934d562c7)
(br 147
(k 6 11 0x819162673587a7ccf08a9e53e26aa4a7d6222a9f33d6644c9aacc89c0cd1559fc959a281afc678935fad45f868d3468c565e9722a4557a16a5693e6b1e4bf2aa22a9fa4ac69ac7)
(k 7 11 0xc715aa492b0325ed129af916649495819a27cd3c5258e689f33b03fa1e9f10358b3cbf4e8932027f2c58e48d2f5d89d16a5385e93a9f5dcbc2ad3a27d76950c72669f33e4a0ff2380ac69e1fc2cd3a2557658a7c4e962cf0f34eafe7735)))))))
(br 137
(br 99
(k 7 10 0xb51e4628bb17f0b4ccb44bd2380a665ba2c8a98a85837ab468d35253c84f91579c9c29d1a1bd5a455295eb145e8319fd5ab745879c545b8de2deaa2ac932dda32911648d2f3ccdec513224cab68c2e5a912468aa52858932670b40449ca4f24a4c50b13f93b8797e930c582893bcd2f0f323808898aa7d167d)
(br 93
(k 7 11 0xf34bcaba961167f90c8c79c3c40e5e296913f845c8d03262f987adca398a444f3a58f918b1111c888cebe4f43c845932f99dd2cabc8d364c47992191c049691a4ec944ea5a25a8d3f4d623662d11215490364b152246c20690c06be9b09e33a0640d2164b14648d148646fd3ea7c7ca06859fa132951329f22c4ea053624cfd42d2242c3f4ad7c8fd68a1c4aa4252df29b989033f468c2cfabf)
(br 69
(k 7 14 0x4056f331421a468cc48c8d2a15f8751327cab424ea1949274cc04f35aa1c1fa9f24d7e24c93bcc51d0e3f526bf5a9f4999fa0d6c55e8c55889327c9193d3e61ef35388727c3465e7ea4d7e4cd012660fe46d3343cf940eaaad9489d809644cca3a1ed19490f4cdf3313156e91)
(k 7 14 0xf7335ba745589d2567ca461e29d3318a910ab488999fa79206c93ea753e2069d5f99c1f2931227cade3622a99a7c16f2134503968b73e636915482de531b1422d4698089f59d244a56e858951de8e2a55a48d298093e799233cc4f9f61f210f3938559272917f0b21ef3488933eb449687d888b794c0d3a7f))))
(br 77
(br 99
(k 6 11 0x48d0b13e8589f42d02117335b858ea646c7cb1cbc54a7d2613ec52ed2b1424cc06470524a9495358e3e47c9f2dd299984fd8e4685a54b187f29c93a9a6606d5ad8c49cce16bf)
(br 93
(k 7 10 0x4d4f94851b4ac858a7c2e4225c9f33c4aafe5619e8316abf7cd8c17a54c159e48467cae162dc9f33df3330bd22d2e3e57ef307cd15165a8ad1f467cac5b93ef98286793f3516e3f8c92653ef94ad2a52d454f4b528a9ea642d48b5b93e2659f4f19e4fcce4323)
(k 7 11 0xb393e0c95fa76a6216919e6a91529d908cf2d5f215a7993c5f93b530a9858fd918a979c84568859bd92224c529c9ef91e617af35fcad2e27c7cadc5b8c54fc8cf30f390a5648c6f54b3d17330975e9f219335122f94ad2a47cc533c4f54e6289167a03230679cc5a9fc97a9c2e4213a7e895ccd7b293e57f1b)))
(br 129
(k 7 11 0x116b7252809ac919e65045553ab51565556efb3465227b1b0ab156bf9a89f2de7a9d809fc588b74585e9565acf335a7c9ea4a4a69a4a6aab74eccc26a9daaa7a5153d2364ead4d15b896a5de71f091cf552117290a14596b354457e2d4d109da498a8b5b896b452344556cf)
(br 121
(k 6 11 0x25aa912e4f8b567cac1f56214267a2d6a25254a2c9756c841f56a4f90b143154052ebd05e95a4f9ac952c5164a501494f242e5ac72425e84eaf66a9284ec84cf42c3590f29a691f33e5ad1)
(br 145
(k 6 10 0x10113e22d9e1ae034914e678b13141e53b014fcd45381f4994fa74fe404c54b862a7c9898ab718a80b3d17211294c6c696a02c70a75b9014f85aa2d9ed1)
(br 153
(k 7 12 0x2a45353d49af4d112fa6b1c858bf6793e671a25e85ecbd3e639e4438794f8c54a56e1a30f18b116781e53e5bb1ca93453d0be35af45b926ad97a2c222594a56e17ea16785fa1cb733cab4ad2a2dc22d42935e839afc97a4c4ad7eab0e62fd261cd56cf6887f4453e9d)
(k 7 10 0x4bd0b1a2b70bf2dda2cf1168f91b3f91f5b94e2028b6399e21cab2dc2ae3f0b0bf2dda2cf39d4c2c53e4bc29d8ab105aa5e1721548ad0fb410fa27aa94a542b50c59abed7a2536310131516bd24b2d6391540454e372925e5fc2da293))))))))))))
(br 129
(br 103
(br 122
(br 147
(k 7 12 0x79264ab2dc4c9a2149589f45eb44ce29e7d27287a028ca642f646d13c90f2fca7c8d162c52d139a7af612a317e58a4a1665b16e97252bf45840acd494a4fa11ebd2fca790291a8eb34c929273234bc2f6730514948afe122f44868e4f646b368a744e4fa0fab192891276124f52127a409f487a46b30ca95a55324a4949f4b32523ca544768e0d73d91a65a2af)
(br 163
(k 7 12 0x2428c9e42258aab2dc4f92a4c89953c8758aeca7899344c30b2629668b1561c5765997cb7908619627f162fd2de3a2733d0e62f8d190d0e1e2c458a2c43a6458bec90b0e329d0910eeb14587910f3ca75861fcfd2ce4a6869568897d0d0f47487c6532af)
(k 7 11 0x2feae43ac45ea8c4693248a464d50b4850eaf1090f29f5e9212455e97068a12915791d1f684a453ab7091b0d3d07922587354e88292b85a5e4f6469aa744cabcee25f771cc4f52b3e912c312b4bd43314f24cabd2e23b4348c22d3a57cbd6f0f)))
(br 132
(k 7 12 0x62bec4e89d112879a8af55d526285f9a262a456f2515e1b5355896e0a7a652f352de3a4d57b0123a4451d1120fa44a76670505b4488f6885aa3ccb2f09d448206669d3eafe4a4763229eaac76032718a3153a245521b4bd0a38eaa496a462fe3b191525e87d245462260ac54b8bea04d14650e41468c764e1a223a7344a5c2ed129d1523693a5f8972247168a456f1f)
(br 97
(br 147
(k 7 10 0xa91e68127aa797f3509d44c448e88fac8f39e833c8c5197f1d3ce9f1917a2f4b52cca19e8b52f4a15f8fd47422caf25de73db383eabc3ea8cc50a32467a8ea843f50224516b5142519354baf69f0110b4450e474475a2629c488a3aa19084eccc285a254cf60a0fa9d116b50ce31a857f2b)
(br 163
(k 7 11 0x1212a44bd8a4a51d688911431b25f0f1531d9ebec68a7a4f636314fd14562cac7ea6a2458a50d3e422663b0116a51a4248490aa4b528c246719ea4295abe8a11e44a8e3a2f4242f33ca84a31324753d1e72d50abc4392b578a145ad4284b31214b934753c875518d6a9142478a3338a143a76b319)
(k 6 9 0x2bc3144595f1d929f6a913592840c2d3580a1c44454c75f6216286435948d1d23b3580a5c92a325453d2329d959011429a9a262cacabc652f0f)))
(br 87
(br 147
(k 7 10 0x4f49ec0494c647e8654c8650ca992469a9027d8088ea5d232468ea66334f27a4ac8e99602284b314d4f5e6818cad45491d8c93d9585a9524d5324729a2667b0f32c94519fa8e90112a4cc74ca47421694cf51d3ec0496a7a10e25cab35cf6528ec7d220f254c1656d1)
(k 7 11 0x415098b4f10f3b84be9e8d908818f8234c590d9d4795c044445498b2f3b8775bc9495a3ea782565699142b5a3c64466564acb748d471f4fd8792b978b712b2d1f44aa46fd8fb442d4b7328b59e8b10ee99808a911f4aade4a116a1135a3a6445aa4a7a563206b2549ea46718fa5c4c84abf448aa63e2a65628c958cd1c232835091f4aadda31d))
(br 142
(k 7 11 0x9d0a94b96e338b74ecf425497113350ce8daa4256c6b79ebec2a52e23c972ae4e24637a5c3f9fa54d1c8791b22e5eb77d8a31465599c5485a9c4a9b1a5c5f8ce2fe5ab78fb442d4b12a4ee4f5119384bd2754a5219e3f6346c254bf44a756f2505ead4b74b8ce2dc5f96f274594725eb70d1acc9e3701)
(k 6 10 0x479570b0fa4c91b2756a25c9e95996c2c1549d46e7a2fc43ade5b2968c7c5e962459320819ec6c5fa2d6a16a519573d68c042fcb797a2325))))))
(br 143
(br 124
(k 7 11 0x21d76bf13e55b1c5d8bb4d8569fa8948adc12ad15b92562abc16f55568ada089b2a463b144bc4fc8d8ead0c517e8956ade4a16e950b721eaa10ec73a8872dd76ad0c728d5a21cab48885a1c1c487488914aadd76d118e12f2fc9608a9125d0e54ce6ad5ba265b0915e5ba321332d4f55a26417e814393d5ba5427a9924496a7a8151d0e1f6952456ead5d8f315a871765995a9f10e4fb1c2b56a84add12cd)
(br 145
(br 87
(k 7 12 0x152588994acf44dc941929b92b149e96b191194a5054b98e494b55bab44b96ed127225d3254a4a28e02324992824caa55a13940ad6322644a8994b9055baec3f4e24f616750f64ba75a31d28215b29929494a5195a9194cb34629a29c86756866c0480a32b114682a5ac52b58e31495464d12b56e344ad12a54b143152a912d52f09)
(k 7 10 0x25c2a6c685b1c2fadc8292a518b53456e9b0b1495056292513ec542d2212aab2f4ad09f4a8c582d4ca34d8d12922245aac497c06a69b5bc241622b4fe4daaca49124c8998c919226129f63827632448915697c50512505765a86d06d3796a8984a6d6ecd))
(k 6 9 0x4f96f13056c144ba1d6f091e626aab6388ca741fd3aad0959486f82a256ecd20a4c86f28e25cdf050ad378ae9916a4c9422ec7f569a287858953352721c4ea5de6af)))
(br 135
(br 87
(br 124
(k 5 7 0x14d9bc646888999b478caec16f294bc4649e95b2961d1e26c5)
(br 89
(k 5 8 0xa3b0c51d233fc044f9e64dc89d1d86c524679aec8ca863d44cc668e0d11be0a4cbd44cc669f0b)
(k 7 11 0x51c7727a143193d68eb1113a3c047aa3250d6ebb0997a8cd2d6330b1474be022327ad1ca3b0d8a18a812a4950c353cbf40c04648a9619052fd32f5859014645ba16f55da5c135a7c2c28f0b4c95216279176993e8a962cf5ea29aa5962f53343451e509510c3409a2fd49ecf3d0792667a9ad3e022dcc51fc5baee4b23)))
(br 97
(k 7 12 0x3d4ad2aa47a249a8892ce4e2cc51be66e44c8ca8e8ec514749c3cd3e4701202859f2bf0cd8098a1c48ca84ad1f60fe94a46262059a266bf8ea247aa4b2329a85a0a2329e9a652b34eadc2fd338c9ea23c9ea845fa24509669d0bd2a4ea2a51220ab34ebd6164a52f0f928c2fc868b19232908a93260af56292f25ebf0a7c2e422f65e6f2321479eaccf21e5465fcd60297)
(br 102
(k 6 10 0x892ccb724a9e919a3a3c9f4045f96f0b1ea4a4b792a322dd2380a16671625d90b59891ac5565f9254648caed014f91924659c0444a4659c947cbed6e7910122491a65194f92311e892cc44bed6e9d)
(k 7 13 0x276aa9eade52fb2672505bcf647011762dd3a13b332ee4b1d0c7558c52ec9d3e53e112b7031a3a94a256e9d1295bbe5231313d2cd622ccc58293309a966b13158e18b054bd1d562ed055b9013144bade5e0c9559f49912e3783ca5cfa0f2974cd344c9a2b385849ca93f56213a7d808775d92162d3c1e6161a32758e7a2ecb30f22b6021e5764e9f490b169e972de46f5))))
(br 99
(br 151
(k 7 10 0x7aa02a39015bc741bd6f13202495019a8ad50c858c68f5bc2416f1d29b09808c542dea970132cd1367da8aec4acbb2b4f384b164a085a8cb1a6c24cd0afb387f18c9ba7c760323043ab4c58490931626f9)
(k 7 11 0x252b7212f31e6b31252b4fe13e47c64929fd9a4655f232227c8af4256e2662bcff09919e6c505799b198482b69b09345eb0b0f52b56e494f5999191ea27e32fba383cd1f4759857c66464cc79c94fb16691c258a475090cd2bde6b311d488fd5794f3f59b238085f95f010b35361268bd61727))
(br 95
(k 7 12 0x192203099aa1c9284a55a7f8984253a7f80a16b7113998569a2b74265285cdc1a2c907f2c9a2b79493511d4953ac91254eade6685c9c16f1d7d8ad7a81b4bd85b0cf511ba6c24204c9a8a6a1d4bd5bc7602424849862b4c97ac2e6e13e4747f6196f011425e8b77ac2e4e9707dd450e0cd8ccde16f9)
(br 91
(br 151
(k 7 13 0x2ec56a665dc24488cd8e89d10ebb84bec8494966c04858b154bd44cd161f69d0514886f61a2c19a4ea44ad94a02633f86f13a4fbed77131868e8d131612242c30879e97b2729b09476022130b7aa5c9399a6191d2c421305479f6bb0ad84b164a1f73d31423e1268c2dea494afcf4849623ec8f66d34bd80c8c0ad9498b258499a1bc21d5afb31626f9)
(k 7 11 0x1054047d8a3bed6211325133929eab11867ab160a16b193d4fb28e2acfb3fa2490a5e534d2521623351d80a3e8e0c382b1430df67aca430d3a668cd8ec04feb30b133692334b19e82c51ecd2be32424fb094a7a7f7dac4c57a857ac4cd07f598af508b147cf6032311e578af29a8f345eb0b))
(k 7 9 0x119142b124a44d86c52130b147424c36284896a689ae022650940616972024c82a60ac525301619e625d3785acc58909628c9264a4a9f09346162c44f52161a12c58c9475247ea3a28c793f66b4f16761a8223e9e68cf60323)))))))
(br 121
(br 99
(br 147
(k 7 11 0x48c80926b3252808b18aa2c4551696a1c5352d9485898b25878fb4b62a3ecd14c6160fb8a8ad2c6468b1e602910fb49562858fb15b3148cb380b348ea9a4cd0142d1522a9f95858868a3d2f85d342c646acc569218a9518a80cbccd9ac24628c58c89ac064611a46502c51424cc056607f56d247e95b010bb2516253c662aaf)
(br 135
(k 7 11 0x1355fc2cd115a62a6a3463b0913185b3454897962224e6a90b1224fa56b16120ad54a9c2ce9e56b155e1768d66c946287ca9d5f190fd245165884655ef9628af4643e845ab6bac594858a2c8c83e91b5d62abe2b13)
(br 151
(k 7 11 0x2a44062a7cabc0895ac2e02cd15d15af95445dcd43b8773995ea915e549235895ac59294342c56b144c96a5ecd602474a6d2480a2a4498b358cc241270b84901919394b466a5a464a91270ba6c25122bc8b2161bd8b5d8a88c91949ca4c5056a044c95a6f1529384c2c629194591957c55f313)
(k 6 10 0x5f962153253465229cb34142927f27e46b121d8a23cbf0bf8ca1e17091fa8c92d9488b1672d15b09628989672d11e5fc261713))))
(br 135
(br 104
(k 7 11 0x2744faec4e94e4a52e2a45fa759e17e9d0cf9aa5d133ec248f97609f98a757e2ed2e23e952fc5d9162742353abb22e627cc4d4e23e9f2d4bb2b284afd9e910318febf17e974e9092cc5fa5c44d6627a3f89f130fe31afe629d538a70bf8ca84107192ccba464f229c4de6a9f5fa748281fe6e9f26e8b2e9193caa59ec3)
(br 124
(k 7 10 0x17e568ab1669727caf9eb345685fca5861133566bec8f8ad948bb988bb29c8b1764844abf54eaf9e848e829c88d949295694709531916a79eabd8b13045aa59e539212fd2e30c9da5c5ad4f1749545d1c12b479ea6a97a9d5f19)
(br 144
(k 7 13 0x33427c93acd5e66cf42b4bf66cc45989f058a2a8b2ce8e1669d2c64eaf0599a4c94e8c9245162cd5ea79e854a74bf0954585f9a499324a94ea9e6313045d0d4e234a9a384ea9ccf6199a07746953471668aa8aa75791f4544891607d64ab53aa71661f4ad8aabccf93c944695a5893a5353d2d52712b456789ea048ac4c56d154e42c4b8b30f640cc53aa71374593a50b3d8719)
(k 7 10 0x113312bc4a859a529557cf46795ebf13d225662245fa6662cd044c767a13a952fe628489e9e44fafd862745556344acd9afb15230c3149d59abcf229ccf42429d6667abd2a5f8bb14244acd9b2512e67827d3a9712e25cb32a59e7913a22433ce29d4fafd8625d151093c92acf19e4253a0dea74aacd5f19))))
(br 103
(br 87
(k 6 8 0x41462c242a6421027d84c9c7e9099792193c64978a72864e10f351424d4fb274f85a94221d332759c042ce026290b257054a8a9255358e90141480cd492a03213e6c64145b25e4f1f)
(k 7 9 0x26e9f23a415861f6a710e58cde128b11f5e8bd20ad18e85fa5ed1848a3a5f1961a5c4baae8f9013ec970d14bc7e3a1f224a8ca75a2872329784aec12e68c2c29c45b456a5ec052225d2142d0517a25cb312e8b5ac05860978caf454a03351524156a4bcac0ba9ab0d522757a1f50529a875ab461327))
(br 95
(k 6 9 0xcd8f9194248e99b1f959194fa5c8f8a714f1f7cabc8a91525e124c64249453c75132a28493b312129768884c951313657c65f213b3119a9aa7c3f48c9fa9f1fa9d98b448995e254ad66be63ebb)
(br 87
(br 147
(k 7 11 0x798ac0444e8e8592e24a488a77eaa62b2b2164052e46453c064628525142286ad284fe3254e8b1428fa7e2b212928fa4a2d44163e5b4d425e3e8ca4b214e8a4a7b13040c4e7a9520b254654e3f5350b72b6289751cc91fa4958a21d4e81056a0453b250e0c34255a7f3c856a059b4913a4f4fd43cd4494c30ee4ba653a1928d2748753c8602b3)
(k 7 11 0x9aa429f20228b0512afd95c8c5691a29e562824cd5c4ca5d3f15022682a34df455388c95b454b89d314234ad46643013f6c619a9716a102954653d53bf4908878999b01abacc4b83151a1662549131a9cab9e9154f55b5789885ab59af9))
(k 6 8 0x12a82a5c82a744ad2e4ec741cd3a27515488954bc9cb193d2349199295338d14853a3463a2cc90a7626bb))))))
(br 125
(br 99
(br 135
(k 7 11 0xb1113449627c9f44d5273154689a448e8a922684ca47ac46ba3d499a3e9129a599eab13145897e66a9e6a31513335f2ab05d98a951eab1113134888fa259a11313335f2b70a3338f2166b117e4ed4667232797a84dd3b58acc938fa48a8c25cb350ece2049922444aac6f5189dacc8c9134d589ce124e51d0b720513311621333146513350898cbe59b0b)
(br 143
(br 132
(k 7 10 0x111066d4e3a7c8892b421d5ac588aac2253e989118a8c57ccec2cc7e1475b4ecae4c4f943c2c4a83ca5d5a2271515a44be5223e59ab72161134fa258a0b756ac4a344c4a9628598a14cb15bd8d2212aab0894aadd9b23)
(k 7 10 0x1470b163558a9918b1ac56e4c52385c7442cfa3e50e15a87048d7673233e4f2252b7087a9c2d2396c4c2324ccc458acd56225115b8a312d4d53221d13311562251943ace1614c652730105b9e6724cab458d495ba24a4a6b199188ccb5f2cd))
(k 7 11 0x48d62cd099adc3364a56c8d6227c2f5224f95b2362c249987a95ab79487cadd2327d8b1316215ab184815a7f48adc9f89c5428c449eb1347c2c44d095585acff135b8809011a3154fcd63a1a29f1154053f130c584a2a4d6029116280b364644cb320228d2240451a46928f10e51e261226b51afe1727)))
(br 135
(br 124
(k 7 11 0x45a9cc508b538894f429cad45ca5155ba445351229cbf3e9290bf44e52b742d5a688a725c4bd2e7d62c2427acf252b716394a5cf228e9889f9aa5d7e26e970c6a718a9f51b0c216ad12e30d4e85831d356e899888f99c4b91f5b9e67a0c344a5c9e94d44adc33a9e32cd)
(br 104
(k 7 11 0x448c94d43bd1d3aab30c8a93b0a348d1cc34e9132cd762265e9f276254a35588328e5e13b4722a7f61a5c2ec9712989c5423e952fe3a4a626894887f25d86b70b74a8ab5f92f2fe1225499275ea0799aa7c7f51c1667f9baa45fa5d86cf)
(br 103
(k 6 9 0x2c458a2446c4a8c76354cf4bf125589255f877162892fd2225c5fa5ea739c24589335d849a64792ec8ca757a2753b09d588f34759bd4122a94b8a91524fa5cf229c9728e233474ba7d7ec3)
(br 79
(k 6 9 0x1010896292e2cd3a5d8c52c4a72ecbef51094b94d2f45ec9d3b498bb45462a5c4ba25469111225e0228d8a224bf1e62ac3)
(k 7 12 0x30c489ea13d86970ab30d3a0a322e8f3118715499310a398bd42169998b342fe628ab0d4e0cd2bc2c314f248aac2fe026290117e3ca84c54888ca859a233474bc97c9d3b7aa4c809ea42d3750841bd43c8d2a14e87aa03675392f25e8c9e58ac34baf453e1642dea1192ad3a44c2d9a42cbdae6b1a37471194e912cd61866d1d0b27a44b0d4eb3)))))
(br 103
(k 7 11 0x5e9a218abd18af90b725e5ed1848973440cf478c88ca7d2ebd7accc5b89ea4b474de6a17f474dc49adda23e431562439a3372023463b2f8484899c9717a54d644d57a7ca1c8c9427c9a24d53ebf0ff370bf1fd3e29c554794fa5d7a1529768cbd871b04fa5e6a2dda21a2b70d12f52e5b8d116ebd43cbe122f51148deabb)
(br 95
(br 124
(k 5 7 0x11b043ab61246d134650b66aec2ee1216f1b06343aed9b1f)
(br 104
(k 7 10 0x23713176872dc27cb78ea5c4594624484a1d7608ca3a9f84ccc61c6d2f2f2529a864a8e1630c4f90e475869d23ab50b79489f2de3a0eea385a45124ec5b93f471470b8a851a7cb710980824613678ea4c8a93580b0d2f27)
(k 7 10 0xbb1093d6669747c24d2e27546455872723627d0b0911a63a84adc499016196f1b4b88aa8c27cfd2de66978f87b1865ba5c4252e1c6032f14751c2c244c3122a385861a862a09d518a322d269142436a2a2852ec380cd64ebd)))
(br 91
(br 147
(k 6 8 0x9191a2c970c34e9014b99ab325222ac32d48a85597512913f844a45162032f22a4bc9584d9d2ed1)
(k 7 11 0x12ed12cc2b6365d8bb15a9784be4314952b5764b91b25c25e1227e26bb688d12b41fe365dc4df29112e5989710e254913197abb7cb34368cd19a899b49897d762133346d2e22684a2d1b2369711d5349784a2643aeda222c15b2948c6c2f52a449a2125535764bca55a1294b5255d92ead43c2446d4e14e89255762667f11944e9a46d0ebb56b35f32f))
(k 6 9 0x4fc74cd2264644bab6124f4a992e91c659abd0a32ec9d2a71b89891a168923b198488e9773d2929ac648966acc0fe28cfa48ab6366688915392ab612f9))))))
(br 122
(k 7 10 0xaf2ec2655e405461dca749c5dcae1eb324e186b326aa787830c7340a9d2e4dc9493243e13672cc848a72650993d4d465daf423b375191d4ad2f579762cc59abc5f85ea3b6727966a39384aabc59a8c9a939133598e859a8cbf98a761ed1)
(br 128
(k 6 10 0x4741cd6a51c9c4d54224e9926a975a946c325614e812666a5f8bb5894709127488939cd4e5d9460ee9957b442af095197625668d5d5e30c53abe1e19c4c9cca325668abe4eb3)
(br 140
(k 6 10 0x672d48ea124ad86971532ce728ea8c13a46accd19c859d14c312f4ec26562a4953463aaf16e3451dabaec59895344475a34328c212814e9324a91ab3578418a92f52f2b2cd870f)
(k 7 13 0x13b0930cbb06196737ab82749541cdca787a4eaf1762645793684aa44da12bd0c584be49e0f95789553ca393a1291146579275ec742a4bd9892abba9884c3c84aec548834aabe5614621ea362c242ed0f4c893cac3390619e1f3d508a74258aaf598ab05baad231b0e70f127425221f63a47566a310ebb12a2454612a51c76a695840a748ea648759abda31f))))))))))
(br 103
(br 125
(br 102
(br 89
(br 135
(k 7 12 0x4043e4ce1ce369504abe6622ca5bc264a4945bce5ea9d13913d2774d4d4e241c653a11b9ea03590c246d271925624e327ace52a790f54653ab11353c8f513a8d03933c2c8b9fe72272792749c88724d6a678ca84799175b909474b2881a6cc6164e49fcc5fa3fc9d29c6d22e7fa3a9d90746e8e958c8a112a9299c7aa74495eb391eb0906741d1b4a91b19d4f199a82152a49cc44a93a8dc65f289)
(br 99
(k 7 12 0x81808811fa8cd249594f3524a24a814d63e818ada8e8fcd692bb44a9422444c054a22c851068953ac44e4ce9689ca924d257013c83c9161eca521cce510f533a0442e5a8e85d91633ce6326944a548e885ce53f80885c06d6839174451d2929c91335139a59019fc2c3093f808a544c64ce4951d42de6a1)
(br 93
(k 7 10 0x47c0cf4526afd2d63e3cc8c9b47f2d67e8712a3f91b4688f14a6746e33471193f447e4a0fe4da4cd51223d3a23c7f9fd2a54c9fdac589028f46d371700ba26cd692895293a1fc5293551d1b43a247e9033fa052b07)
(k 7 11 0xb520c8b92b85824d12b58c9fa6723246646859451452d6327e97a8f8bc0492a16f32324760214e4491a8ca2c508a7448898c99d6a22f01292f37ec6c4684e92b478c812b45a3c64ce257071099185bcf6221b444d14b58cd1d062851909aa262f2516e51cb73f632958e819c7f2de8f1d0478cf3b8cc5e0303))))
(br 80
(br 99
(br 97
(k 6 9 0x87a2e8922292a6a7122e8d2228e83cc5e029b095a96673dd3f9893980c2c4792d4fd2e27e8f338a8af4f319)
(k 7 12 0x44491a228ed0c4c97a1e47f58cd42a8554b8bd3cc643f9018c86953939125589195ec748ba3a85892cfd3991c04a62871d22e8cc04c647458c444ed234792317b3b9fa0e4b483d2ca1cfdff194192542c7fc75e68b23a80a6c4c939928794e5ea2a31712b38c469250d0b23a91a6e0226c9520c8097b96a72999019fa2e32ab))
(k 7 11 0x930f731afc809562025896b2323a525195a9222d5498098d1621e80a5d87172324d5195a88ea027f3055621c8ebdc4d4ce3faac8c9114d5223de3a80a2d7e0b52464a246933523a808cf1961c0c96a3a4d4f243c99cb47ba1e5a89722e164dc75320c64dc6d174047b8f73893711a4880ad48eccc41a020f28399a5d1b0678e90622e8b19e03030b52750e4b82ea5d0626a41a5c6749c3e32bd))
(br 83
(br 99
(k 5 9 0x9b0f5459124898c4d62e20eab8fa225e8917a9cc47cbd91919246223d42f533197fa0c48912c3)
(k 7 11 0x7ec6c39a473f233110919fbd424c8d9cd7e24c458fd39c5d82950b58fa22304b58c9192331145824c7360c66660935a9233108fa4d6b198d91147c1c4b749cc4132738fc661ef904ca12f509941c650122e9183eac6328b9f87a8b126632832228e8710833eac6328b99824cc395c648c96a7ec06363d5190714ca4c4190a3d44b82d9c53b194cb0c0fa4a8e3194c9ce1ebd))
(br 95
(br 74
(k 6 9 0x21c938c8e30f2444d8631cc3c9121e4f749cac438fe2266b035da94999222668b3dd3640cf949adc45ce67b8f61ee63958931fb034c8693e49a9fa5bc0d22ab)
(k 7 13 0x10117680a6c8096ac30b5318b539a2c2ec30c8b9a9c64a22c1273538a32bb4e867244bb16e1fc672ec919aa2444c641b63a97c054a0e2a52747a93592a647aa029155c0c0b7adcc45b96b494485da1e9915b0e3355361e9d23624d32b58cbe44d845a656abd))
(k 6 8 0x2ec2c52249409f535ba55771726e83a7e212832452e7b88fc445b9ee4260f23133175daf48892222e892456ec7)))))
(br 122
(br 99
(br 123
(k 6 9 0x14a4ad56c509f96a3a26648ca57a4ed5625a94c5d1114f4ed6f1d4182266a9f2ac8361a842ecc385a2211f634ac29577438b92b4dc5297b3330e3a9b)
(br 88
(k 7 10 0x1fc12e3a4f8166871d31a2c1f66a11ea19ff1d3f96e831194d5163f5064fc52d169fa13352168cccce6a722294a6a27e5a45c95c651112329459090be7fc647ec448b8bd244a7a38914bca506c502ecab25257293e929177357e93b16f478e84ac744aa0c4aaee5ab3)
(k 7 12 0x22c47a0d7aa113659a945997a2ec19d123cacd4a106b724ab323224452e2281a0e52bd50a1c4d87922d560f29b5d8bb1114a4e2ab2228ea6c5583cc1d37599983caec5da9460a9c47d174752968aace60f2ab2524652918245a6e96b741894adcbb11f51e522dc68ca6b2ab81833a24298ce7911d3fa856695)))
(br 93
(br 104
(k 7 9 0x246f72628489b9489f48af421f3d3c90e45ca1c75295f9ee9921e0cf5ba59034382666b174749990748ca57e20c83c8c96c5c9ac3dee9d23a94a960e70b2b29cbf4b78f90f2667e92287aac48a1e7ea766a16ea1c5d3695)
(br 89
(k 6 9 0x21e9d1073fa1ea507fa394783a5419c9aa93075287e99d074aa241e47d5f836a1e7ec5c26e8a9694f52dfb074a907232859b4fd43d0e9907f8bad651c7f3f51e52d2d43c9abf60eb1)
(k 7 12 0x9ac1c47656f720e59c8f9fe8890b48ece970a6f724688a66446967bc1e5695149244fd27d624ac9fa972552408d23437b9514fc5bd2c5bd4c07e73a583b9b4917bd0d2b1704ce324cb04914a883d2c48cfc2552e20e0f335889fc2d1d253171272b212a2c8deebd26626a7ea541fe9529d4c2453a5884b2949b1366307eca5355894a734ad0e2e4fd1f266a1c743de862a335a7c5e06bf)))
(br 75
(br 129
(k 6 8 0x2322462ec52fc5b848ca58a43c61c7494a457e7114a5b8ea2dc9655a546288ca857a1fc39b15622527bd1d2f12a7b881255633b21d6e83)
(br 135
(k 6 10 0x232c512abf18a2c52b2b05f92d163988ea32b1418f72fd87170952fca7318a7398a129d2608127e999aa5ea76183ca32a10792c632c541af42fe3a558e626a84af48badd0647586d1)
(k 7 12 0x4ab04c3142097ca522a14194e2452abd1174653e2229348afc4f8bd2552245d231fc91246fd41ac45291d46511588426228cafd3e2fda211e1cd4e7527c53839bf52b1d13e5f94e9312a474ea48a6c1e6224467a475114244ec64fd589554765e835eccc958c55e8b7688b123abd858c313e48a3abd889232ac8e9229b1625e9227309aa7d1d38b0c628a1a6d622c7295ba0e2ef7)))
(br 96
(k 7 11 0xa3c650b17b110bd8c9faa70bf4fc5c2c5362f52b8384657ab12569553850af4952fcce3fccc2fc2fdfe29d172f98d161631725453af42de3ad1418952f5260f2bd29c55b45870f13629b3109f4dc951d8b90f45c2dc5ba6e4709689111334dc757af708bafe3248d176291d17e4a9b4162832563a92c3d6e12b2345c91c644ac75fb03)
(br 123
(k 6 10 0x45c4f90f68b0c4f9038e9311694ca133587868a4c8ec0d22bf043c919aa868b5f8a4c5d36b108f458914d91d25284a72a4a4606b71360f34988a3a26d1d12652d494da4652bd)
(br 135
(k 7 10 0xbd2dc5e8d16189e99d07599e4284a75e96e8709c9fa8c99d075991740d6e951072dd66b111d26b2526b314c82ce6b25848b7135439662dd265b1865999c204a6204ce730b2af65e0e67721e864c4875ba2e32bf)
(k 7 10 0xa7438914aaf4b31362cc9f3f9227eac48ca162462ebf0a741d7e2fda220f2925f0913584c451d08729e8f195eccc5b8e62dc9e2c4bf999232a2a4a4a94c5ca39518b96f1d3f8c523a8bafc84949556529cadd22122a3ca49cc8d190955265a9aa53171662a3175f8955bc75fb03)))))))
(br 97
(br 123
(br 104
(k 6 9 0x4b5352470925a20238cd57a2450f4eaec43c915ea848189f2445b53a48a0e5aa510f9e8a18a863aee5aa9)
(k 7 13 0x4042d66a9f04fad49fa464a80c0cbd1014b85f96b354f85fa024e92227c4fa02635acd60627c4e92f1d13b0f252b50e29107148d245a9224bc057a2629f1271d13d474e204f4a6971d92a449e91d9289acc427c939acf4bf0f548631525322e6b21e88a16870de359013baac83a0c48a7280a3a9b63a844249d4f880a5e065e896a129f27a96a4a9143d52c5))
(br 95
(br 75
(k 7 11 0x21625648be54f1517a1c53f110ea1c53f1912f4f92f48c5c51e6a0e2a127ea77c92d285a22844d1faa725ea3c057a4c4532029b1494fcd62f1b0f927e2223280a7c4e9194c43193f3d38be4d15091931419c7d1ee6aa112f9ac057b0f25e8b894cfd2b26a7ea128ecbce226a84cbe0303)
(k 7 10 0x1171b42f4e29111768bf413f472d8c5488b32f4a4b45fa6716d5991d8b9fc0ceb328e496129f26a9ebe6221c440a9d7b0f22f031264f8bd28eb32327ea0e9f33880acd173f84eacc9f24c5993ea107338821d324899e02bd8792b4fcfd22e83cd606b5))
(br 67
(br 151
(k 6 10 0x16aa1087a5d8a46c16e7b0f50aa45d87e922c516a48a02a18d88ca7aa2853cfd3598a84c587af4465761424eaf61ed116a549a303)
(br 172
(k 7 10 0x10120640532b52a4a702d9373f9227ec6d52c510b29296a0687ca552d108cd1d6a26a7c97b1909ac657a46e7aa987894aa6063e5032a487a36bd4b93f0d194c3d1129a2f43cd361e4a67f191194ae1e5267f1523285cb58ea1)
(k 7 11 0x10b22285a527118e831032856a63c94a718e46501818b329e3747050c458f3715213a83689420654c91250ad468912a9598445128caa54f0f232858a188976445078182d49188d3e363e441d272918a4492950c4429d7a29d0750cc61f3d)))
(br 60
(br 80
(k 6 8 0x20e474ce48c0c134835e8718188598abd48a5c2d85493b1915283cf4ce27b371195ea0d2f0f2228ea325990609f434d841c651ec7)
(k 7 11 0x1069bc3c819fa87cf4878449fb0343e32a9256418a580b1c1365a43d034e91b43c4768f0355896a7c991269d5d88ca2a4551b9e9fb4912f8ec0c5d98e4dea22ecbf2d5484266b0f23c87acc20d2e5d9350979aa0c25e6b3787a7d7ad10675997a819032f61e40c4dd270f548a90a9294ef032f52ec5))
(k 7 12 0x478ce83c0c16e5a22e84a7d7a888c506754a86062121fb1b40c84c3d2ea921e2a42fa0e3ba4c8f8182f6b3114644095220d7b0f038a7e6a4f52d27b1d549355ec6c38a03034ba845094a40d3a43d0312d8da1e40e3a7f548bd1363baa419d069d5db44bb2f)))))
(br 127
(br 95
(br 93
(k 6 9 0x274c6953e42664d4eb4443acc0a5a2acd1218c9b22e8586d8c9a52b2d444232d179a36236d14b92b3e51929612a9d27cd60e93)
(k 7 12 0xc526d7a4551d68829cb78eaf48eb45173309b2dd1645c1cc679ad1c1a275458ce6d0bd34517334e8499d426d7a68bcd2e1015ea228b2aa1f57a6896e930f38cacd6a26cf30e2809557c90725cb768a4d231b03993d1333551e4a9d598848978caf427662274919abe5261ccb324c6342c297358d9351355ec6ea64d567190e2233674392e18e2e1cc7c98d4f430d13e4d248add170f))
(br 88
(k 7 10 0x1cc4f55226d2a9727a2d48388a2c3e9118eb1c12e9b8083e92a8b8caf42544fd334daf52e21f0b1fc79a6d1614c8cbcc4b56e8363a8426d522444257a834b83ca128363b148ca1641a022a5e626cb71fc8e9e6a98d9254f42dca1928509dcb79e8b78ca761e20e4fd0e6d27e2565a7f43d7627f154d4448a73e92b5d2731d05dc94834498a52542294694acb58eb3)
(br 158
(br 93
(k 5 6 0x12b071529fa1e13254d1e368723621c9711b4dadd7a13a9126648a563ed1)
(k 7 15 0xf91332571b222a1a370f49aa4106a1117118791d43c49c6c8b126a968adc46d2212a8b99887116b729e1e1428b18a53c3d5210679d1420d429114e48c6c509361154451d3ccf2a14194e4accc12af324c835094f0f4baf443d2623293232835e854a2d4e21f1968ad45a9e61527f2d63646cf32367996e9d16e2de2221d118daa61eb3))
(br 165
(br 74
(k 6 11 0x26a96aa448853c661ebd0fe34516b714e19c87a3a4751979a028b5293626ca739b045388ca2de60a196a3ab741b1c8e91d4988ca757abb)
(k 7 9 0x464e64650145af48796a43c87a028b5e88363a8426c4661e935489b63b1443d0120c8faee2a106c71524e89d5eaee32d111d548f95b89322d7a26c596324652d4756e836391d31cbd13649906b726621cb726b0749847a757abb6881dc834e89aa330f54a4c3f90163a6d8a79))
(k 6 10 0x445190a9304bd499670f107968fe48879a0eb3a28bd87aec4fc4597620cf3b68735ed16325153f4e49cdb488d764a0b38cd148fce63a22cc5039c1d065dace5ac7)))))
(br 132
(br 104
(br 123
(k 6 8 0xa541c5424e6e80881aec81ad496add072916a5496e3987723c479cd76276b516ea5418a92eca4adc5da6e80af53723)
(br 95
(k 6 10 0x2d48912ea518a910e642d229d26a4d84d57a7313542c9b5dd253a1e6935254a4d094c55353e92f4cd1b40e9a40e3a1e73b2142463b1f40c4892e1fe0e934e9c4a69038e89712e4da457b01)
(k 7 11 0x10f59843ce648d1d075da74879374daa43cc79a1eb32dd521668b17b0f40d6a26a1365aa91069d20e5baf57612b2458ea52daa6ad49a8859e6c51365aa9252bdaca1c295822066b5a89f5e96e1acbd0fa4bad4b7418a92d4b717a4656a5498a5bced2627c9d07720c6ba7a45762dca6ad44f92625d06bd16a4b44d5488ca0d3abb43937304bd12eb709da48bd4392e122bd5baed372f)))
(br 98
(br 94
(k 6 9 0x1f53e1067326d2eb10932694e11b4998e6b29d0e18e45cdc4cdee63cac4fd16f34daa424d49404ee11649aa421cc69f358f74053626d0691)
(br 150
(k 6 9 0x4bac4f72cc58877438b121c9ba6e6624497ccd2e2ac9b7baa42c506256835292516e8348c0c52922548f327c3cd03358f33ba447990e48a0d622c4ab26c58a0deec7)
(k 7 12 0x40d4963ac431cf79192f1ee63c94639a67621ea91527ca5c58b1e3e2249110fa5a5ea949841a9458a460625c4bc0c2067b3cd62c73ed74818f92075d206f7608494839da06f763a344d96e5983b93653aa50e10e4ad264d94f35978934d479926f913551e362232587acc4f89348c0d7e0779287726e6aa908392c0dee9d)))
(br 95
(k 7 11 0x9d2f45ea9c3e495acd3a3e4fa7113549887cd5e611d5a91b43d3a71598499e6a725d7a81c647989b499110e2b50f33b87149a766a0b751d271b024d22714eaedf246c3e8e70f13f43e6ab52569fa6a039a74e23ecd68ebb5985b9ef1d232274e29f07ba266a3e9354bd0ebb20e2da717b8715ba4607251e65989a93b5bc76062050f0e6b52457b01)
(k 7 11 0xc12f5371b07c9cc92a028ca2d6a4057a8713647e324755211f85c0439c658e26a7316a1cd8e16ca6a6ab5459f497839cd61621c9f9ce324dc057ab128a2769d2f61e808491fd0f21e99202bd08d44aa42951a4648cc0e9a5ead45da1e4ed2d798bd14ac70bd40ad60359438c72a46d18e41cfe4d9f42a606459762f61e23a4965a6523e81a767d63c641b48fa067d63c0562b3))))
(br 142
(br 77
(k 7 11 0x29c68adc888b1548a12557a4bd3768a5c959015e9a227a54accd11524baf66e1fc688b34acb439af62f1b1a25e868a5cb78f8952c71f12abd8baec5ba6e8091f07b608695bcdc4c65a3cacd2ac72568b97a2a480af49991e5bb1d42f7)
(br 82
(br 104
(k 6 8 0x20c81a4c3590140d264a487c6506c113b40d06b712e40d164cd0343c4bcad8216e8b63a548785aaccce43d193988bc6c9dc3d033f90346d2ebf)
(k 7 12 0x2d4b10c1499565b91945c0c465629f12b60a547b88ccd5624a83bbdd56c7088a2d62256c14a98ea71012266a43c44aee321128ba56bb4a9191223dd26287175dc9436a6b0108ccd5435da5606bf041ade328088916e33c0d1b2ec54912445163c88996b1d2a1124aaa4bb0f22333b45a5ac75884d64a98c3c44a068dad4a3aed7eb3))
(k 7 11 0x116b131c4d4f78189305f49bdd521eeab6393542c40c49bde7aa95e8832f43dd06c71ee3de021eea92567b035ba8479926959358b8f30f780a4d7a12e8b9c47b95980cd424e5efd0894e9564950149ade06bf1521069304992f038d9ad6a25479c7c808e24a8957e953035d89aa7d291fb595e883284509e42f51f318acaac54a2e0641a556e27cab1354bbcc25cabacc0c4ba4c49add7ed1)))
(br 82
(br 157
(br 99
(k 6 8 0x344c52549b0ce7bc0c4f8ce48896a54f7689cc4b6168a88d1634d4b632465a2256509152dac58af310e4648945a0e22a32a568708b95a54ce4a50b43c438ee2d8b1255171914958c55e6b3)
(br 123
(k 6 8 0x12b1825ac5d0309f92a02bf08395895923398b8b6c45014960649495cb552c510b0b741c3e5220d17535358087324c304b794a0e2ad1)
(br 129
(k 6 10 0xc12dc96a32d104652549c1cb7a5b144390f4aacc43e522464a2db0f8ca02bf18a12b4652ec541966b1)
(k 7 12 0x2c68e314b34388a922b18b8a29fa952d44ac914aa5ec507ea0d8ab108aa32d149afd2f3f17e19c43bcc4e91707548b71170725e83897a5d0679c645fc55a333041c653e304b14592a1621e4b18ca0c8ca7c95a5494a32a96288c92a935f87313a830b74392a8b688d14643f8e68cafc4c5197eaa48c9294c42dcb639c657e58a75670f))))
(k 7 13 0x27ca9182a10b52de3687b445498e22a8b43c87adcc76889a9a30f46cbb12b878998aa32c709aa922a47d0f858fd94d2d668728a53945b6818ea18591f87ca6ba1671b18f1f7e91948c598f32258e5dc2d1796a549688d16a63d752d50bdc5da5a0bb44cd53e1766313f46e92969ce2e1f52d0f72fa1e9d6881fcfa7ec3c798388b639c7e1e9d29221e9d3f63e2548996aed66bf))
(br 123
(k 5 6 0x12b46c639a3150b72eda2246a163c2c536c69da5a31c63add4317)
(k 7 14 0x17e1295fab291af60e22a29e328baf4455e6b322ebf9fa2c598913cd7a2cd2f3e51722f554acf35f8f3142bd5482f6468ba7c3f57b0125e53bcd831b12a3e4d15b899a0c1fb1b97bcc979fb0125e4aa457a244f30fd2457b015fa5c97a2a8d92f46c9d8f8bf4bd2e5b8952567c9353e526bf8384ea5abf8baec5e9525b91927f0b17a2f4b750875135531fac88d2463063efd0e6bd22e91cb52ac7)))))))))
(br 104
(br 121
(br 97
(br 94
(k 6 10 0x9d22c29e0a5fa5c9394e5d8bf4b85397f2f49c8da428ecdd47011214e89d45977070791ad1620e794f94e5d87910250afd2e2b3210fd4790f599e420e1e818814bafd3a28ebf16740a9c45cdd4719)
(br 129
(k 5 6 0x549770712b4e897c0546bf0f25294241d254e90711643cac2360a43c9552b3)
(br 80
(k 7 9 0x24e4dd8f0b127459274b89b8df0b2a58f050a309b2ccbaa9828b313abf87c945188ea5b376392717f1b12f2131dfe29c548794eacc4eafe1f1907b7b890bdd3343d162423cd34359372452b45cb58f07)
(k 7 9 0x1210fd97c645dc1c54c2c5295259c6c539164b98e1530512f09ab852ccc22e6e53c9d0f14d548b34ec860e851522fc62cde1228625d7f2f49c31e17378c8598b31ad528b25c2a566c79583590559a668b0859dc6b54bdc478d654966c72ee0f2d))))
(br 127
(br 93
(k 6 8 0x12646606bf0908bf8cced0f43acc929194852646459c857b071214e8ce16c4eafd0e1366340d2f1f)
(br 89
(k 6 10 0x16d1b23ab290f40e0aa905b26e4240d7e9d13a2a5194dd07b2a0210eb59e8a982a2c1e6b646507b2a022860ac7)
(k 7 12 0x41c35a9c6381fb19a5836c960a931257ba6d52c523e12f1f35883d2cf720e8b52905236f74d91943c7ea3a9523b0553b0420d2e20a973dd363043591f4ad334da5c1a52a8b53af46391624b03414f7478f74e49ac2431d0343c65064248753ad48ca3a5094e42446d27195a87b87bcad194196d3a23e8d91b95cd48dbf40e6774ae364ed2b81c652e23e8da5c8dbdd36bf)))
(br 132
(br 94
(k 6 8 0x20d3b19232a710717f013593713e51c051e41a444657e1ef014f89ba0c4d31449d6701519f4146a7978bf135267678ca8e6e4adee9b)
(br 95
(k 6 10 0x14e42b048e849c64fab50c59291b4944ba3681c669a1194bced038e91931425e333b1ef2596a944b50395859d5d2d0abd9d2b9da4d038c84dcb446cfe629363889b7ba4c4bd3b62c0e4a9d)
(br 89
(k 6 9 0x27481a024d89292d8cd1c59e4a80c9c42a5b3752a8c4dc144955220663a948cad495a4aa9368b53e90b4b48540c81a951a87)
(k 7 11 0x9d9ad270720e24e568f126a7096b1e560d645cb60e49492bdc28cf796cdd3624c829468d2754ec510e10e7bced4a21cf79588b116a58392b10e82947370a995bdd362334d4749d53b0409121e5a0e74d21d1aa908d48a1e9d83aec24cfa24cd631c970faf7206870fa438a6a3a7d9dcdc49c1d064ac9d8f63de0e21cf795a4c4e8529ae9a1f4a521e57034788d107a6a6e43a4d4eb5))))
(br 82
(br 142
(k 6 8 0xb34ed1f13763a56166a38fc2c5997e2fe321672717e9731e5642e3f0311f518a311651c64895a86b1674bced0312a51c7d8212f3b47c4bc0d7f01)
(k 7 11 0x2cd1f25631d0f3dd211ef2d45c1c31d4228e3e31c99a3749a693741cf731e5b0b24a12b4956703046529459ad6a1172159c1e9a23d0b1822546b63c1c81a164950b51ace5b270bf9292b10eb32fe320b32feda4ec661e0835fbdcc747c518a93b94d4b50e25ab363c66161465f9ef6d1195f91960d360216af72067bafc3fa32274f75a8731fd82830819acfe63acc5a92d2546b6390f59a2e0f3b))
(k 7 11 0x6b969fac511b3f5073591eb5116358a347af41fb1b22d6a22c83a369362a9c24c81a3c46d26a747d6a1521c52f1f5d84bcac1ad2e25d7642c6b51c7d7a0bb28e9e4fa652917687a0680881a3f017e851cdca785d657f1d1238f946998909465fcdc5fa9c9b89aa263e978d9230875d8bb2f4c14bc7e0a4cc28e6f1b4fcf78593312f1f17a2ec5ea5e3f0505ea8e6f0b16660976146995ec063a9b)))))
(br 129
(br 89
(br 128
(k 6 9 0x5aa3a931277a83e90f09102af5a92747440bd48fc257aa30959e58610f0b10efd2167e88b93a8dea21c3e90aa32463da567957a6451ada296a1a764ee8ea3a686926444afca1a76a3a8e3aa5)
(br 146
(k 6 9 0x28491a52a52749d93b7fa0c3d4ff1ea33c9e7a21d0794cac94a467fc3c08d54a1dfe7a8a92755ebb16e1534b528bb2d449e121c6528ca757e2841b6a2a982824ce244aa424e4eb52ae93a767b1d)
(br 65
(k 7 12 0x2749fa2e45e86147679d89d2969eaf14629ea357c7442c9dc5c4ed4747b391d48e9f090a7cee422bc9d9ebfc338b514252abd0e2bcff63cac0fe7ecb5294855e4b52984c1c9f88bca4a3a2e5b98f1d22f21a1923216265fb1d1ff21a792d48490ca60e18ec542e56f5)
(k 7 12 0x4749cc8c2763b4f1234eece4744eaee9f1910f4398e23aa94668f2b1762fcabcf63a4747fcf63e17729838a2c85050cf1d4f42fca8a1c9d8ca529e86731e0a8edb65671085d3d094e9092963e7a857a84a50791c6429d2b291a5230d0982aa6561fe579ea9d13d23e877f82ea4c9d57aa57749))))
(br 95
(br 93
(k 6 9 0x564930874ec2447c4a5565d24d2a4752942c8ea2efd4c8acc75293f49694394c2d3af509ebf495c653aff)
(br 81
(k 7 10 0x17c42d2b1f11b34a52849274256f252324cd3b8485bc8496a53177aa0c8fa4a27b21495eb0f27a4beb250e5220e322870b8f884c9d191424252223f0944ade4b1d030c9193c2e7a264bd17c2dd164763631612912949394d4f6167e89162b0e5e5348596e62bd44096e24d8a911ee8ea967701)
(br 85
(k 6 10 0x47532f50674787341a9423e92c9d170a4c9e5307488c33d61e41c85c9e5624e9307319eae93d6495892a26868fa963a9d)
(k 7 11 0x233093d4ff41c49492c1e7641c13affa1c96369116a52c044649749cb79da371d09d25dfe4892724af71ee9d25d4a4151d10e4bc656b2b1191647fc3d1d055378ba91509254051d2024951d4ad3b09216424a19290f4ac838cbfd6a8b12b52887c650714b46d43250714b848d247ca532550cad3ac3))))
(br 131
(br 97
(k 5 7 0x37ca44ad424a4ee4a480c8cd7212520bb2fa2e4635bdc294c50d6a995835aa5772f)
(br 93
(k 6 8 0x6b0fd4a9223f53a830915e8fd2324a506bd4a8fb451563dcaf21d522d4914ec24242fd12ab791857a5420e869927652f5)
(k 7 11 0x4a448a033b09194c6c4852d2922bce32916a62c95222d4af809ac1bd4a0c735c2552294a95a95f2b2522961252d2b57851d2957c66768314a849825e9270d7095a84051e41a956e257230f24ac3c97a7691a1e7710149448be6964ac7ec044b58a7ea46466b25a4657a485fa8357a2c27612244579ea839689125a94a56af3d52a1ac94abc2449d94bd642ab)))
(br 143
(br 53
(k 7 11 0x2948e8ff4758ea91212464e7e854d2d8e4babc416368ea1257ad47a97a2855e2bd223d5252470b8e83f5eac11397aaf425616af80a8c528713f5ea29484a456a04b4abd48490b8e89596a4485833a563aa56389326495a5449d0b3e9fa9157aac54897388ab28ca9848469237ea54a37a93d7f87ea6438a44908e2548977ea555ebb)
(k 7 12 0x4e45acf5ff1b057a563a11246c161216f254049ca522bd6e9518e4b89557d0deaab13a2d49d244878483ca5490a75ea1fa90a7416f1d32a54274e23d96e9157aec0b72a4b539c74ffa5862aa454b1cb59587aa3b254050b518b5294404f22552e51bd44b96a91558ab28cfd42ca92c6b7202388b72a52211aa92750f0920a235462652af50a98282a8f233aa44392e9d9ebfd768f))
(br 149
(k 7 12 0x25c439ee465094752ea518e4bad48c850dee9107fc2dea84a1c84a327d4eaec3d58eab09d416423de528e87fa1c90d1cc78c8a7bde1612287894cbc91d1cff53e429712229642f712ac762abc2129305b499eea5608f52457a14a9728e93b05560791b4ceab2949d20a9761838b0c8ea33470f23d4ff4a90b4650e0def5425ee9d0f77faa57620a9749c425768712584bdd6a09384a3aa923a61a958e8f)
(k 6 9 0xbb1395b85bd2cc7529ff1d051c754a20dff1910b5283caaca312a51a963b01156106f75d8ab2ec5dca62e146bd2dc28d82ab091218de63aee3af5))))))
(br 133
(br 97
(br 122
(k 7 11 0xf712d4c8b64e5faaf28c7ba0ebb081a6857a0cbb968af4ac3f50951c044e91a28cf74caee6b170bf999ee2645b1fd5e405464ac28e02a56387ba647b8f783a75772914611e6f1d58e0a337ca44deb2794e929528bb31ca34489a937ac9e4bf1358ba8d331d1394f6ae438a52129cabe6e19c8731d662248728d4e23a98a757f0f)
(br 128
(k 6 7 0x31c518fd0d67d4887710ea72cd32af021d069129643a655e1f48d07d4266a810819388f9ba2d46bd)
(br 131
(k 7 11 0x1210a527642af2921ad4e286af4191b17a99a368b10594a5a2ac8390abc96b1eaa9126e2fd21a4896aacbf9988b1051ac7922e9aa108b225572d6392d0ab20e932157cac1dd521dd5e23c775589d2bd06bb)
(k 7 12 0x2949d90abc25e9ed5d215794663ce46394f4daec275665384dd3abf26e8316d4e86728e7aa75084eaccbf033cc53a20546a75ec3c1070f1064d91f5731cf25f95729c3c8fb3751c74508a75e85fcfd0f4dd27459171174188343af576294a929d571664489b2d1374585f0bf374d91e2c66b53a858e21e8b0d6a710eb1a4226f5987890a7443890a0a49b1a84438ce91aba0d5f2b))))
(br 89
(br 93
(k 6 10 0x5251d08d5493a0878fa9ea35ec24438484bf9da64a934843d32875ebfc21d5220e7923280a1d32465214eabc2fc8ba8d3a06d9fa1e969a532f5)
(br 128
(k 7 9 0x10ea729421d324754a7ab1c45e9a8da4e47cbd8e8a6a151f137469020c28d21e93a066abd84842697352ae4e6971f1230f31f9ac3c4ca3a5ea7b277aa8c2054607d40a8d6a28d1d5291d4ac15c673e9e532af)
(br 135
(k 7 10 0x294a92ae9ba74519526908b7fa84539464eaf4428ff5097b2b09d28c878487319ca34754b1f0811ed3a5651d0be33a8d32439052af3d958a3132bd24251a744ddff3d1324e9471d8cabc50e6a5a4579322ae794ed667a286a3988af31c3f98e870a717eb68fa8e72f5)
(k 7 10 0x14f4b52955deaa325283853e96a348632af063947098f89ec9c51c7dea27a5aa4251abcf541ce421d6a4849e97ab59386f20c9ea0ab524641c855e11a96c843d67f052127a99d8f2b24222c7f548bd284a55a9370d7570ce538a74deae93c7c8b94e17ca720eae29e4ef55189baa428cb59ba844dcf69d146a511f29c458f33751a655e294a1264529424c97c4593244a9c2bd4682cdd8f1d))))
(br 81
(br 143
(k 7 11 0x6b93a55370f5878bf48a3aa71351314d8d7390a7a5aaf554887aa12bd3f6022ae9b5d835d5c5ba0a294b735d2e3b171357a9314242027d9cbd6ba11e2f8d6912ee5a25a44a72f57e84a9ec4da644aadc4787d2448935a963ac7)
(br 122
(br 95
(k 7 11 0x26680a3b3743c2ee52f70de3583590952503672793d4d51d13d34c040bb3535a4517272529aa0a294991fc529327d0fe43d2d25af74190a6914d7b9be6253c9147494a6b0107980c9cf73584ea450f4050317)
(k 7 10 0xc12bc4394b55d6f5316e7ba2c2057a5b95f1707ba0d018b9011352062ebd9ba3c4a46f08e7ba0e2e2f4f748c5ba67171175e8af4b494c256e9118e9194b8bc049c97a5b87b63c766e9b22e4745b98a91938b3a2f318788b1064d69717a78508fd5766262c3c4798b0113a57a12911168496e6095743d8a57a0e6ea7))
(k 7 10 0x9ba0c9ca1ea525a22ebb4dcc49b94e17a96c5d0f21f3741c2445d365e943578a723c9bab88326cbd08326e6f2d9885f9f457a0cd71d16e4785bcdc8ec5d3623a9123aa55f92729b094284d4d6bf1331d08ba6c8fa78915f95747440abb359bc257a0bd9b98e10637d3d378ba6c3166ea1a9d5f01)))
(br 93
(br 65
(k 7 10 0xb716f194c4243314d9195784aadc9aa5282c5c245364c93af77ad0c809173ddeabf1ee3489d26d7a55d173ddea43c43d5d170951ecfaf757cac24298a757a26294a5aab25a948fd98a75ea13ba18fa91121a1a755f07)
(k 7 9 0xa4a742adea57a544a95e2549927448c734aaadeb0723e47d018484a9ef237f87b92a9d20a4cd2aab7aa3c55899bd53abf0de5fa660b72387bbd4df430809be2e5b98f1f398988b712af77ad0c425313d5ef2b08d1e4910be955b89563c7e469b))
(br 85
(k 7 11 0x11f11f39a472711f8d8912ae4145b87391a563f1d63a6c47e0a5fc2443d01468a129d16489060919692b0cf1f8eb1d2a1fc831069d2457ea521e49d0f5f829d2b458a739c9c5fc3d8214e83ccc8289ac7d074a9cd8ef51ea808992ae958fa0e12b1f1324a92295c1e462dc5bc5c8bcaca5c1d06af)
(br 99
(k 6 7 0x405ea8ecdc474f59bccc475ea2551d2463e15f432971f809cc12b1f9c8a92be56426024b495d5c828b74ac7e3b23)
(k 7 13 0x8eb04bf09127e8bc04e71b10e304bf2f4fd0c12f6471b17e5ecce6e3148ea62bd0c59fbd54e4749f9fb015ba2c2f4c11231bd8aa995bdc45e3e4651f8e83ccfc4ac5e0212f7ebd452c953dd2f58dea910912556f1d13755c4aadcee2dc3ccdd170112f55def2b9190512f3bd2c90a9c1d4819787ad2d63a1c5c2069e0d220475978f6c53b94f571431ee56f7232244fd2a7579b91d23b210ba91a1add06af)))))))
(br 123
(br 97
(k 7 10 0x50d16a514a5484fc6d425d891c25177a8bd0bd9b98b1b17b4380a6c87884a764a13aa140636bf152578a93d8bf20c25ac5578771226b5e92d43d53234589f1ea20e6a9d0774fa344b4eea95d8549422a4ee5fa2c968ee5f8a69f0fa628a64a5254b5353babe3707)
(k 7 12 0x29f171825e98b01127143174893e80afc10646c5ec851780abc5356d11a4a57b054dbd6865f84b55211a7320d3a06b9aa7c11e734687320e6a9d7a82549da1952771324a9226b1354ea0d5f238385ea7c3ea744ebfc17e464250743c83d0d3af5071a18950fa43e869d41abc4995ea90814b8de3d4c63d4a1abd064241f68a59d2f8493b4be631506f98c6d2615e7ad0d2f0d25e909405ea8f91a6e56bb))
(br 127
(br 93
(br 149
(k 7 10 0x122af2d49517e4aa744b9393e52a45cb32fd074e98c20c8f4e88759a3418e43c0566106955788f255212fd3b1905ea3f1b4b94b8b98e9b27a10e8f11b486bea5c1d261ac3d90eb35784aa35354151d4f63ea9)
(k 7 11 0x7121d21055c955bc8d1b8caf44c91a479178dacc4984cbd666bf0af1662cd7e939aa762544853af508f9aaf45989526a9d41abe4622a5fa429d11ea999c1c136b70d65fa5ea65985ba6c2551e2dd374b16f3d27b059188f0a4bf53abf12e415212556e63a6e671f))
(br 97
(k 7 11 0x20c95aa441abc8c880ace361670f95895abcd73d0d6458c74d880a2e0e26ca7117079990129d4f12280c1e3614554a322853d404d34918af595c844248931c913054e5254228446e0e2933d95a455e1371d14f0f41c12e33d6d3da4cad530514319d074589326c8b8d91d46c528938678dd254211e6319d1b5ecad2ebf)
(k 7 10 0x202af16f0f202358c72bd064d8b741d1721101459014dc145390e27a7a9664e2a443a2e1e43c41c148e907215794d474629530563cac95a0a24a45a757e2dca79e85fad602264a92027911d5495e13d3234c850508b4eafcb31b)))
(br 97
(br 141
(k 5 9 0x26296c8c28693294d4a88afa6a5aa4880d0d374a442d24509672dacc14398bd4a516bf)
(br 149
(k 7 11 0x284f509d9aaf48297e4164e083509554d53abd87a2c3160a316424dc28a6b1bd8b23b184be6a9d0799aaf61e93abc4b6465365e2528d10a4692d49aa60ac707925e834e894a6abd2429d388bd2ac485ea9d46952bb)
(k 7 11 0x629fa9190abc9685eb1642485fa1355ec064e24457c058e5461e8b21e82aac96835a455e275355e88d2a60a0f54d53a8390aec5498e17b0f20a8f1422752152a0cbf4582fd1620d8ea111663bd55613a559f48f11917b2f1eb214ea0d7733)))
(br 93
(k 7 13 0x4d5229d0fa5487d4ecbc0e6934eafc24d3a5488c97a8399a1c4e8fa47d354a8a92649d59813b09a5821c955e93a832ce1f35166a995859aa43ea643b87d41a44485069d25a4d5fa1c52147e8a9591abc4694b9a8bf2425f896ca52a82aac4196d5f45f91f35399210e2bf94a76664b44e95f3507ea0d321e4b31319aa0d3b214144f93a274e21cd1a265597e96e043cc7593c933352dcfd57a5646f5)
(k 7 12 0x5fa4c938919da94256935fc242766a968d690a0a4ac914aabc31c96c854a13ac584882b05ea1ac4ea0c41c844ad161ac8348c141ac834889d4b6569557c8c07939aac7aa2e1e6390120c406966b21e2f6028b5789d1ea93a2c315ea52b1c49535314848c51f48aaf68a79a58a2c8e4249cc52a60aaf9584eafc08533a757ea5202275013fa1e9089f82abe36b3))))))))
(br 122
(br 129
(br 89
(br 76
(k 7 10 0x10f20e8bbf48790f5f91790c949084690f0f23a5e91b2110e1ecf2fd808bd42c8d216fd4aabc5e93a24e8bc051a45c8bc05fa43cab94f8ba0cab93550d3b8ba4f0185a8c53d438b895a3880ac4bf2a84ed07170da2aa1e161467d22eff12aaf1257fa1d1a0558fa1c91c1c9d92a41c5dfabb)
(br 146
(k 6 11 0x63891d2d3b51a942330fa5a76466569d18e4b54666826a9396d9b5743c2da8d3a8912a528a51f5462947d5d85da8c3ea7d9a4a54924287c653ab108cabc9d9f94a1fcc723ea3256cd0c3aba7652a1)
(br 97
(k 6 7 0x233472474f0a16693a0cea163cac0ce83a76564fd244a507a389eb364642c41d4241cf2af0f252b1e5701)
(br 132
(k 6 10 0x9ac5d2709d23577232172b085897574e87f3154a146a515751a750223ea3414cd44891c1c9694791d3c5bc7c63cad62830abd354a5e88fa8cbd3356301)
(br 139
(k 7 14 0x25a47451cb696829694aa028926a2767627423b4f47e96a313abf4849d88f639764eac50648d3543c9aaa31d0bb2396f474a93f4d4515173b19a519761cd7b4380c644d6a26293a242a54d6023149d13a9f12117f355292b01409012544f97680a8d05335122749f0fa66c0448d2d348fabb58d2451d2a287210e657d2d0619b3f19a1e54757142bd8097729)
(k 6 10 0x10b9cc7d231025890ea398e146c52c47ea76924ac643398e4ac748e8b77f90121cb787890a3b433148eade8e4e42ecfd83c8c1fcfd4a8fda4c8443a4ea3c641fe8e93c769e8b))))))
(br 95
(br 93
(br 76
(k 6 8 0x4852908c9ae770114f47e6a3de872527e838ff45e9e42d437ba2c404719aa7c9fa7647e6a3de863dd26529fe95)
(k 7 10 0x27c4fb0445e928487fd5d1725e324852910f352866f23a9483955e6a7f9f4f29d06b8ca12464fa47c6b23a949f4f2a507fc843f50b4d53b17a48f728c9aa744963e7ba965222e83cd6129112224b43529254f88f05d489651626a8cc94833e87f12594a326107f21cb27fa2c34a528c9f52ab1))
(br 69
(br 161
(k 5 7 0x274990fd3b92e5bc74496ca2329d39c3c3dd32594f7a487310e1656e5d3de5291)
(k 7 12 0x8ea5424652978952c9430116287895286024a5221092c65f0143eca18ab1398ec28d221472714258cbe026b1358b92911f3524a8e89194ade7e42cfd12ea4a133510e39ade5e2130149485d264f7322e49d174f87ec851722e93c25221fb2113593c2c378a34082f922a39ac5e0212e7bd647e947190fd49d0b3784b17c919a9fe998ed3c5e9094884fd449ac062e2e635a465307))
(br 85
(k 7 11 0x950faa122e7ba6453c1cd2b438e88ea5220c9f9ad5cfa6184fc944fa0d329d21e45d2a4049f5089f4cb3447909428479334d5066d37925107351358cc74fa2327ec750b203354cb04164de848714c9490e67bca4fa0714ca13354f94924a8bca52a91)
(k 7 12 0x212b723a509ac4eb0c4a58a20c41a3a26b09809ae2e20d6ea3099426028e925a1a0e26480c24494c2246121fd3221301408ec62a0c8ed0c4c840a9480a64fe45d09629ad473b122a4845c99a1c752a47cb745cf722e1e4912663b4f418c115593927a7a644bd27408992057b09808405429727480a8d870b))))
(br 98
(br 131
(k 5 7 0x129045a465225735849c49a83c92258cd61218eab30c35a2e5301)
(k 7 10 0x22c80c643de0214701252914590155c5c2ae122c487a9eab24287922af458a525eaf618ab30c94a12711162c4ab84987014784bd473dd16a508b19e8e2748b7b98eab1ee2452131e9e2c49131e12af41cac4bd058490151917203090da4b9468f5584e451c669e7d1298586395e51ca557170af272a32c882aac2dd4aa3368b15ec25071f))
(br 131
(k 6 7 0x45c951161ad2a265072119a30e7a187599ac043366a3041fd5645b3533250bd63841abd1633492abc3360295b1d562749ab34639c49ac058729)
(br 143
(k 7 10 0x35932bd2dc234b70c14c8b720494af62f0b4190122e4c883475393caf426616c122e63abcd6a318e518b74895e4a63a4a59a27416f2141abc2756e95378772544e52919b353389a97d46c73e8c11463babd32ab)
(k 6 11 0xc19293b8b91785a8cab08e85d80c5cf7519228b17a2c487922af1228f4588b18f4f49460a3d563349721612b478ca1ec10ce459194baf4af11a8cb1d0619a6755c8cc8497b1c4650b63a3d872b))))))
(br 133
(br 89
(br 93
(k 7 10 0x2ae8ba0d49aea948ba54a492a297491075d22e9552a2431e7e8788352495a7852a1cc78484d90f39cd44e935525366f12aa4a962eb10f24a86d0de52c7cabbfc55e570f439454ae0e1e4bf0de52a0c5f85752a562e99)
(br 135
(k 7 11 0x139099579172b18e12ac7a1a4614a4ab1e5612a50ce46693a895384c4be53a743c90e3f51d4aabd335d09ad9e9619e7ea188b95b0c9a8999889529445caca6cc4a18732bc39b34b3a8eaf358cc5c93ab60a3abd9e325145199b398f8529334d988af2744eb365709)
(br 99
(k 6 9 0x52d1f093a2c6755cac146a7508a7588589123cd745591f50e97174ac741e52a4248918630e9679528479e4a5a4e8b0a737cfd0958895a2e9faba7d0c3a5c749491f9c86f9fb354301)
(br 81
(k 6 11 0xabc7c29e732be6a47e5a29c2e96ebd94884cd5294b6af1723e93ce4ab935939271358c86b94d2e2f1d0448792e96739cd62e15d9ac7c20c23cf34b9ac5eae0de5fcd440a62adc5c66c264f01)
(k 7 10 0x83254bf23a419fc2c4bf8ebf4272677e8ff272729592948d2b8089529d2b21245d0945c064ecd24e19aa71424a93267ab82849541d5e562548ba4e1be7ea12644f4aeb354221c794c88d4ad5e024041062cca69e8ba8449e7245e3a4fd2745e02793f829c6f8f8a791a4f390679ca3a256027912380a65faaf)))))
(br 99
(br 97
(k 7 10 0x9bc0421556c107ecbd4b8092b08f4322576a509ba8d7a20485608cd44a9c878ea45c8ba3e0217b0108b1e57a8f9b95d4fd1d0d6204c1518af4fd9b3753a0e06b4091aae9294e57b2f2730511657883a2d562348953b3656a1)
(k 7 11 0x16e55b34f78ba6c538a52ac9b956534dccc47483ccc5d8b72960317203094d89122e939358fa0eab539cc8ea72072409f6022ba8bd0c2b31daea2e2450162cdd1e12e7d1014bc5c2af014ba96406131f11247666404912262e24466c0613374d9314d52f49c5748198c3c988812450fa290f9a881122449035d9cc7c31437902af8783e90a4a9bc1955e8180860ce4893a894abd0948cdd4ea3))
(br 94
(br 97
(k 7 10 0x8308cc3d069d28c0fb354c90140afc59d371324dd031751a6c4ad2307d668cd579464c49e9f61f354c899a5caf14b4dd0f8ba8d02a70a726e8314e4ad3741ccd2e475ee09a9e52e12e7945cdc4b916bf13a4ba9e1e10f9ba2c40c5d46a1)
(br 81
(br 139
(k 7 9 0x2ab19048a0c7d34cc45d96d8087d1e491106a1aaca44785da027d4d8489ad1a20c7ba6ca71eebf14e274879e57e7b92d333512246487977313489194adc5f84bd35a5a6719aa884a32bf29e1e16b5f836d2d1f0908f84847cd45f91f4d0db55a597da8c660281)
(k 7 12 0x47c84a6c24612bf04388157a0e6e476cea713284a3e47d374d97e273232dcaaa1e8153d4c2dd8a1ef37478f72122aa48d26667bcdd3643c20e7280a3a4e51d99a4e4e61f3724ea5901918692bd074f538a72dc53a92204998089ad3d09adc9c8ebdd7e8b))
(k 7 13 0x1cc26ea19762e538915ba0c5b94f2327258e2e48d4e204b1246129712926a949ce2e1d52320d4e2568fa0480ac44fe469184853a0f234cabc398991570a647d26570991bdc8e84197e95c5c41a933709194c1d164752b7b9674dd2e1026294d2f41c95a5d4f3306991a5659c9494991c1e662529126ab18b8f747e1241cf71eeff48d32bb)))
(br 139
(br 64
(k 7 10 0x12b1ee530af809cc588bf9f884d8c5fccd2e232849755e1093c94b2b7ba0c1f6325b95e11c8c8dab716e42562912125b95f014d8b72bd0143c84a454e2921069d84a444c612176330f14a2e99b015fa8c25cf71ee4be32af62821f2f57947195089721e80a949d12f80a8d7e3f4bf135a5a6e87a8d4ec3)
(br 74
(k 7 10 0x10152b04459ee14d2eb11627b86f264e6af15e7badc3dd7e122bf2be6a5296eab05897498a94b741829d0d2e2c44ccd429906a55faec13653a65821ee4725d1f5d80f24753c94bde6a9913294a957e1368fa2426d131914e5086f48ca56ea3)
(br 154
(k 7 11 0x80946c12bc7baec28d824bccd3dd0f28d86a129c2ad066190f978ab7b88f1ee9b29d46c5094a8494a45562ed4f286f74cafc7b94929e66244a739899294399127b9bc48942629365d4183e94a48a3c9b29d46b1)
(k 7 11 0x5fa8caf234948a19692dae95d4b692b10bb2fc4dac4f7418e618a8f2fc7ba6d466f14e26ca74e8a70da7e9469b44820d123aa6c3aa9d624c4a5a7e7b964a7146bf1628f146c548adc28cf79889b29e3a3dca709194b14da24479137419014da8c9685b25c6fa6ac692a5))))
(k 5 7 0x99a5cf7122459334bac448abc22c9957aac41a469988348d32bb)))))
(br 123
(k 7 11 0x48441d5e23c954d88391f0920e47a2d8b2b1325e83688f48a2c519f45ea662e424bd4860e48c83a644792382a0f2505ec1e47090a6a8a252bdaba3e4618d5152c8348e87179597ebb242638bd2872111620e67358385ec1d8a27c2857b1d0bb8b8bb4f91d28650c049f2ed7b234d850a2cad942629369f14356d424daf57ec3)
(br 127
(br 97
(k 7 10 0xa105da6cbf45c5c10741a85165d85dc844cc7536bd1074db1c26e02242a145841d16a129c4b901519769b5e845abd0f59c8c485425992120a31643334b866a96a13148c98b21579072f57612ebd3145ea9cb38788299aa71824854a9b09b9c819d16cd8ca858f2b)
(k 7 12 0x1362dd2745c744588b9e5464fc8b9e44d90745a049957c041dc51a9c58add170f0ee43858c654e9388b94e9d0ee53a2e1e0b290a1f39464539218ca848b9e449d1990a655e202a12c4791015088d4a9644698a8363cac4047d2651f8b8bd31c4a97a6389990c1e6608b99a5c99c5c99c1cc795883a751722e4ca557e41d3f11a1e54a58b1c63a2f0f232448a323d6228c4aa3d321e4a2a429983c8d66bb))
(br 93
(br 89
(k 6 10 0xaf11243d328d09992a969b08b4a8ab894a568a90c5d093c84a9fcfd2129b58945484579fa4da553323)
(k 7 11 0x18631d5741831c5e972b08b31e228b898c844c6564c62e950babd31d07330b1a68da334b19a8b6cce922c498a8699908a6c5c58d24669622c6af351454cc853e24a6b4c4525298b9f495836d856928b294c62e994a9332667d30c4ce6a2be52988af90a6458c257b2313527c9aa2e4213c731314d8a539a541e4994da7e2ebf))
(br 97
(k 7 10 0x2fd211565f8bf8ba429f4ac6289f20d42bd0b34855617e91cd521458a12ccc50794196662a2e570f09f6295621ec54592114259d5c22d424d5670f07990a1ec595abc10694af4ab508448f29f4d8892842432950a34608c14288345921304a53ca6e56c7)
(k 7 10 0x62c3c9512187a2c9098a3153e244a5a4b2b4aabc424494672427355a747ea2e1e4041e61e1334b80a2c80a6d5e29d0924a9d15187a2c33612485420bda2c24f212b234cabc8482359b29508c558846c24f226ccd44b1e56b3)))))))
(br 98
(br 131
(br 97
(br 87
(k 7 11 0x4fcd5050812a4bd9792b9e8bd3e5ef452464dd2395846aad3e1e4bd80c849193e80bf42e8f25ed0e8d88d55832aa4379e4908f25f45c3c4acde2f4485358087938a2e464ad0b1093c8d31b9b94e4848bc2c3ecac9b87991af491c0cd691)
(k 7 10 0xf90ab13ebf33c6c378f32454255844ccc9f2457e8b13e7c89f5ebdc7c97a29e563e5562f4b31421c57abf45c3c2434d212b6cd45590f59cf4e23dc95afe4b03026af4de2f90b2ac5e9fa59a2e4e4b42442fc865a8b2425599e3627a828e71b2ac5e9668b8784d9573514743e7aa144448a432d21e4f9363cc38a450f45af5ee2568b26af71fa48a1f3d21e48cd64d52d7bdb421e5d9e8ab7bc9606a9))
(br 121
(k 7 11 0x116a90a145a9c22df224aa97ba6c22d522668b95893a569316645cec4ad172d6384ee4ab32028ca4a8b81a9429cb363bfc3d8f94d8969bc9ac8d1629f3521ef95384ae5a4eaa4a5a8af992abc1233557821e6aaf468f7495033e443caf439ee3c839c0d7f354e858b1c22e9622c9b7baa49bcd45f8d70396859a6f4513748cd57b09)
(br 129
(k 7 11 0x17e54a2c4ee4a4949db1c92aa56643c60c05564950124a3de6a58ced16a51015589f0379ace24b5111fb214aa45014584a52280a2cab8b89592b2454243c7746a2c3da56ab152b392abc0bf4f9236d9a8b311a6b1825493a57cac588d65fa464a167351668d2f60309)
(k 7 11 0x63ccc31c4594f214ae462a4c739a4445d8f0115263887aa480a56c7528c717e7ba761226a909f32545d0942c9090987884cd60249438c26572357aac22e5617f0987884c3d524244da170113622c6752a132b63880c6427d1af90952ca1ea921e11b09809e55eb3))))
(br 128
(br 129
(k 7 11 0x12b1fabf059cee323f57e28cbf4ad279288ca3c42d1ea311e95aac3e9fa831fabfa7a941f5564186b12263a0c3dd4f3ba2c3dd072595849e56951e566af10b5197a2acb13b9062aca508b3c9062f4d6af08b3b8bd4787d2f506b1958b1598bd5fc2429a909e4ee12fa2a4279578795984ad4a50a5c4a535519297e9355ea457ec3)
(br 121
(k 7 11 0x20d227daeabc8fa3209b46b061229509186848913eabe569f16212bae9fa950c34251a7e9e55eb31fe1365fa45861365fcd61202dac6574918735122519633946458c255ebd2162332b5794f14ebd939234ac95c65fe4ac15f2b58d7448af612c7)
(br 133
(k 7 13 0x41abc51af4348bd9b8b34ad0f28b3757895a9527049489fa95abc49d4620d5ebda7a2c57946242af4581fb1f989fe9b1fe574fd57a8d8e28c46abd662bcff5ea9c2369717aa331d3612e4ed16832cc4aa3ea352825481a2ce4516324ed3626cae9fa952f69ea314540acd5f17276578af5189b23ea36381f58eb11468d5988508ba6e9b2fd46915ec245086b2568b2cd5e146a115e51a457ac3)
(k 6 9 0x47c245f87d17a8b06998c5d371b0af908bf8b89ca469b5eb0c22e84a6ca72fd7a2124d9e51b1368d87995abc2c47995b1d662bcb314646d0948af586ff))))
(br 143
(br 121
(k 6 9 0x1030f64dabc49d6642e06a31063fd7e4d8a53fc9b51ccc5989b54852636b33e48dc0d462cc8d9dc9b57c9417e738da1e236ff518829fa9aaf4828fd54acc7fa0b2b1467ebe55ea7)
(br 129
(k 7 12 0x4652507755c5c3e50559a6692c9c48925499661847d1193e9ed0b4ad06ff256518519f5561532b105928e2ab3b828a7149526915f8c713a448a308951ac6726727d6618e42d466d216bd1565295e42cff21665225462574921719589173fd0b4bd7f2d1625fc945190b2ace63e8c75795548c150709)
(k 7 11 0xbd3e45492a9112d63906b30975589b5794628c41abd6611b4b87ca0d5e1d49163a6c638952a55eb324e598af63a8d4e26cc714aa3136598fd1554ae5252d639c8bd28e334541abe2e11ea931c959062f522112549d49163a6c548a726c48a0d175e89b11a48a9d8ea315e225570de22507395192b638549474587ace130b)))
(br 121
(br 99
(k 6 9 0x4acb31faa71661525192ab3a790f3f50b53abc9292b53bfc53841ac458acc9d88b52cde5a1e447ac57b09)
(k 7 12 0x425330c3989fe84c3c45cac2fcbd61be4255660832dbfd7f0310f84a567c8bf81b041097fc0d1e1ff2513b095984ce6e8b4d89b25a7ea1e87618fd21258af54ea91fe4de12236ff1479683e9e57b09598c343c59bfc499372a57b099a84e9375eb0df253cff28f092fe06a3084d1d1621d8621357419574d8a914f2cf09a490953d06791fe49cfda7a55661fe87cd493be4a2cad4eaf))
(br 129
(k 7 11 0x2c527106ff12a295162bcff92845ac612485863fc4aa94c34784e92ea53fc9098eaf41cac84a9e9593e0b18ba8c1e69eaf3fc28e9d2f4f231d6309418af3fc18e837f8794ad5f4f4a8ff4e451a7d0f0c758a532b92acc8b93e879279588ba0e120fa849124e9091f52e837f80cf254ecad86bf)
(br 133
(br 135
(k 6 7 0x22f3b1662cca7a2abc51bfc2bd6626ea308351d157b091165985ea741e66eaf418a315e19d3a810a343aa54ec3)
(br 149
(k 6 8 0xa542490b0c96a124dd873310617b099992d2f488a5a19d7b3361a5c419666188ba1283242b325e20ca790b0eaeaf1094d90929d66c7)
(k 7 10 0xff424c3117989873322e53a122f66614321143332f58697117529fe84a8c9f96648517a193f4869eaf2421029728d7a6384852e51a0d4a083107378bd145e94e485062f546514a29e5674f57820d4a14eaf40c5c4854557acc5155e4e89728d4215f453caf5864dca7146b331c5987958af61339)))
(k 6 8 0x212bf29c8303ecd53d53c3d2b12515251a9e1e2bc2c906c795acc2fcb38d8b32fe1e21e90a5c90abe56c3)))))))
(br 128
(br 89
(br 129
(br 102
(br 149
(k 6 8 0x1252131d28a4fe4a4964628436a24958ec64aca9a9195751c84c9e3a712129188915e41d16a194a34285575756a61a130b)
(k 7 15 0x2533f27b2728e9f9452b33d9388f0895191e571dc8583eac6327e99c45ade764fcfd4f44f519a39092d67f2912948e7e4667725b686749d3d4fc8b93f5a8bf1471984ceeae4f419d43195ed9c8e92946451e528ea256a2248ec664a11e22c8f5ec6439a76939165d896898bd0c8e85ac6450afcb191b5aa1289949292528992c7c9393b92a2e534abc9461cf646112a52545e87f3da865307))
(br 132
(k 6 10 0x28cbf0892fd475723b2b0a33e843a3aa344ad43ba568390b2176741d2b4388d465465fa6455d4a112c7368c7154839fcfab11465894d4d57ebd)
(br 97
(k 6 8 0x91a8f0708d4388d3ccac11d959e53251d2741c474f32b50b1c24f3d24f2b28a9ec1cd641c85a532b4394b1168dc9c93cad7eb5)
(k 7 11 0x125838b12fe2e079b3c64bf51844a3483bf56a07daca92abbf64e16a8f8bf93c94255122c4a32563211b5acfc46d6a5dd5d7f178ea943ca324ed2583a5645d7a21c8ca8d6a1ad0b4748d1ec154fa468b53dc643dc1c4a46b20e959282aa7a875acad4247c938b58eaf4858d63d9dc1ad6a7ea4ea2c1c91a1e16b3d4964e1f4ae90e4aa368a31cb58ecad32af))))
(br 121
(br 87
(k 7 12 0x2327d5aa1c524fd2f44d63eb39f6324da8c9e8b5a489b16b2b9c92584b3442d2b53a54334a4a6a7d07d95b0d4a791861a49528d1a1a5192ba7918e95136a33e8a32563a1863fe4a7726c50e430715749d864e5295aa4b2b66a84474ee8389adad5d9e88d136422168da566f25616b354860f4b4387d26d4617a8e91c45c8c46e3283a564d9bd2a99)
(br 99
(k 6 9 0x3fccd1325a887294b5335275714d3f54a4259b49052e56c33fd273e81e5872b8e845c1d2b27e95c2d9aa1)
(k 7 10 0x2945fa1c475273fd427f14a618c32964e0a593a84ba264a143a2c16b2b939fa14c8941ca4c24fe1fb37087b38ff2565ea6e6f3f1124a9265e8a4a2492cac92c1d432745b347f817b3584d5c33509a4c6e6e42c9b1fe669371b8f8426931914a84909a4a264ea30a53b90e4edfe0b5ab99a670cd5fa1e3e49466ad491c260ebb)))
(br 133
(br 87
(br 76
(k 6 13 0x93ad42fc84ae85cd5d30eae770fb079a92b30d5d9e8838ee4d909e408daed163e8da56909211f4bd8c92b4860e8717a469353e8a28e7174da8c958a59d9feac87f84795d74fda28aec8e3a95)
(k 7 11 0x136cd4243590e0fb1951ad45199aa519a53a541f495529e44da328394d187352575dac895d15278295d2ba95232a320f054692b0b5cfd29a2a9c204fab50872a8ce3cb0e7a1eca58e89b0eea18a78f93d50e0f211368ccfc1de731724e9f95d5361e07f7babcad9aa1))
(br 99
(k 6 9 0x2d46192384a947f91d3343362e792d6ae85212574fd2471d4c8991329b55844a94995ac7c26d2711652cf2c33fcfa12a9fd5e3a4a53926e839fe93a2c3c93933d448c93695cfd9aa1)
(br 93
(k 6 11 0x10911d52c5c2ae6f8b8cd11295aaea5338ff2d50943c7c848a4aae19a5fa04790bf40a26771725709529dc409364a90910743bfd32bd)
(br 81
(k 7 11 0x6694d4754b171025291b49e93090892fe2e14a84c5cff49e921e49ec6c4dc26ae85132334ce55c4a89a993c898bf4cd8d84d9f48d43d572af1d84c7c47d1755d361e51b7f826cde40c5d9aa11174d88ca4e8b46dfe284b52535d10317669372fd1d1365fcd612bd)
(k 7 11 0xc308b43a9c44a942f64e5f88b2144d1febd43a6446d86294873f8a50ce19e1e41e4ec345a845292a16b3f50830e1e908875aa84958d890c7c5292b572f447d4e464895292b0f3988ba133b22ea114284af4fe112a52548ba4e9f8fe0b3274fd6aa113f1fcb550af516cd)))))
(br 127
(br 141
(k 7 11 0x265051422fd32b51368c97ea327a4f52b9c893236121633d53632cd0c3509320d28d4764245c5ed751f2fd462fca1a32a35a85251957853a0f192d516a12324655e45a544689eafd6e53632a3669648b93b4f60ebb)
(k 7 13 0x99578cd12a4c8b6af1578c8d63f9095ba8e765245d1624cd8450d424c962770519fcb72ca244f64e9fc644d53d93c1d162aeaf27ec74d91f26cabc64c741d77230469b52110eb524a4846d9b87b23cb62857e334bd5ac9c21e770f45893b3449c8e334b64fd074523293c848299ab52862d4cd3dc3d5e33428acd389371f16212a7166d258e21f1715f0709b8fb1d772b))
(br 145
(k 7 11 0x17ac34240b1a6a4a7eced4a292b12f612bb18653612c724a848953484169246e53174250a49c4db1c7f22d421fc8baec348a18ca2c45977095eb345e96a5093249e0a3f44f461cd4faa126a90a64f24a9294848da1282a7b4924a84cad9aaf)
(k 7 12 0x426526690f4580f35743e76a50a594a2ecd28a94a6b095d893a9482b0c84a6c2865282b358e11c8ba7c19b4594ad55f2b1fa90a7a4855e524909fa8b06f50abc255fa676693d485495d8c329208b50d6642cd8289da949da1261ad4af08d5aa427eb362f1b))))))
(br 95
(br 129
(br 102
(k 7 10 0x22c488f244bf44a9131927a4a89ea165b96442cde22d6e9548aac22445a44818b8814842448135c2e4e49d2f08197a776747d6ea311d4a67ea4a8a2ac8ba128cced2b47885cac3dd6a8b89f1b48184cecd6a524a495170b5acc744598729938ab102a32429ea5659d2b94a2e1612b3cb0ca322e83a2e32a1)
(br 97
(k 6 8 0x95a948591d959e612fa7c2d2b9aa843f4ca3f46d35897a4e6b5287f26a812457a1030b18c9ea6abd50a8c938fd97897a2c50c6c97a4f0b9e90b20e41d1e49d2f41d428b9a88f24e83a2e56b5)
(k 7 14 0xb28b5a88b1295acf57a28cab16a478b535a2dfa09fa4e85d3d3224e8b5ad6446d6a7ea4caa88baccd45a916b78ea444662e4c88f1adfa1b41ad77170da4aa645d93e264dab58ea9442c8bcd4519825890b1ad4b4d36845ac444ad48596e9aa44329559a8a323e711466536a963a4d4b528c51a457b09)))
(br 121
(k 6 9 0x4f51d3f4cd1ee4bcac335ee5d92b8c9fa14b8c85da6d331d30c3dca33693b8ec266a9f1463fccd5a834a5c7ba36810a18da45863fc9b1ee8db0d321469922a28e6a8124612bd)
(br 133
(k 7 10 0x45d76951fe26ccd9da2cbd13b14ea14593b284246768fa544899a818b88b11b8b89928516266129b33484916915ea8c026ad6428b50845d46810810d68b518a5a1e4bc71a88359944d45cd56a9910e4894646d2e0d2ff2042d5333545a857ac3)
(k 7 10 0x2324da0c7ba0e9309b3f49889524676ab8b97a19a7fc84bd4984dbfc05945addff2115519b31429315e8ff3345ea6d431751c6c3f662465420814da862e1428b9584b9324889a99c8b50c3c22cff989174ad494a44ba6c4adff1950c6d7ac3))))
(br 121
(k 7 11 0x3042d5164b9454749157cac7e94661850a2d6a3f55f210e612a2564e7360895bfd090b184c9d164ac30e6e26cc395c6d2e11d909fa9509b116959089098e56b157821337a594f8d98c8c8a5c65099ba2c8d935919638f88b9ba6d46bd07e9095ec9d1629246642a7cbc908bda7c9c8c8c18ecdc2bd7b07a5829ab13ea3a5ec64254fa2bd7a7195861a132f49c3058684cde16c7)
(br 133
(br 94
(k 7 11 0x9fa2c2556240a5ca18ab96d0605b9fd5d2127efd91abc4d48150ce625646c71328488ea4ea1a2e7a1024699a84c5c424ca8ba784598eff13535c7447c263211b9ba2c4d6af1713240b1d36a309728d4221c1b4faa34c8aa9fa63a8d02c3)
(k 7 10 0xc3212234fd57a8c5a9821f56228d422c4554a1a7a86a357a2c26d2e304e64588b0cd909cd5e19b173048babd46952122554a2859a3050523a953353619aa12324dabc4748ea6d1957d0c1f4fd336c2474cd8c83eb05371f51848abc55e3a2448966a8586c7))
(k 7 10 0x24eb125450b345892a0e2a166b1c5892a16250c85176691f14218e871723ea19435b92305baad4d361429ca634f2bb4331af5471b0bd66845e362349995af55e41452855a8646cd63895b1c0d6af31e56286a38daf5fec3)))))
(br 95
(br 140
(br 129
(br 74
(k 6 7 0x12e969fa176978ea945191b29e974592512f4f0c7175dbfc858ab1470b29e8b8e90745cff5d8496aebb4ae36cd)
(br 56
(br 149
(k 6 12 0x13a2429d2ecb55299a6188b14a6743d9c4754a2d49d8489d61852a1c6766d5c849fe24cbb528459f51d294b50c645a7586970a8a764b27)
(k 7 14 0x2d41171d3cce69d2764fa1e4ede613a36ced762745d9b63aa509722d6a3cd1d1e687a3ab34eb0c24e1e1273b5db342768308b8e9e6734e84f96ab313a2d4e616b5725d171824ec1e76830b320e76bb52889132831428b6688b25d864f08793e8b1669d618a12759abd12e4ed3a12e8b5a90b8e84d6868b8784ecb69d25de612eb50b545e3f35043acd4a4eced76ff))
(br 62
(k 7 10 0x4248fbfc619fef30932ad272386d2d49d31cac296769996755e5630d273fd2ba497c8ba7693821eaebb10f45bfe86274bb5992921e43ea2438cd274cf6711da8861a74bb31d5c2763a276a32795c948ba3a4753525e127f8b5204c60ff40a744fa64aa83)
(br 80
(k 6 8 0x339e73353cab8cf2b1165292b668f309a5a8676689099d3b2b61d2452859a74a322dfe236b51e695a3a9d6190f2566727d9b25)
(k 7 11 0x28c9f19a2669d61964529ac2ed3a1b4b52569d8489d6189f13a7eaed4a18659cac4e94abb66d24274b522e5ac754a22e85cb54d4d495aae39c761218c529079a954b766884a9452a1245a744e8b32aa644d6120aa7725cb745ad5fe830ff29576475821b43fcdb1d5a8ab2ecc31868f0732ee3a7fd0c7f94a61acd3a4a441976ff16e1febb4c93e6d0832ee8659cd59b25)))))
(br 121
(k 7 12 0x27cb32427c9cc7cb044f966b505b4f90959841af5863fc50b0e427c89f0e6bd1867fc84f95a8f960c3c998a50fb09142c34f9674ac1f636ff26684a6c878ff43d42c35e8c37ca5c09b7fa564213659d86a111584842ecf099a9f57a26ec37c94710946d373759a8c237257fa1243c3ec244960e879fe41d0f84ace6a13a3f52aa50874952aff909f2bb)
(br 133
(br 93
(k 6 8 0x3fccd4c8cd5abe4668835288f8a396a053717052a25062229d294e22129d11245cfaa5a4acc3fe5a25e9e998cd2962e95)
(k 7 9 0x30c5eb3426586b50b52f58645cbd99a5c5b9098b91799a8c335662f45097a4456a8b61819d7ac3212668bd61a2e672b16a2d5862f51730e66286952f4c31114a8c35eccd2e26abd0bd35986254bd99c5d471d095668bd1f25ed4c3ea2c334a59dc5d4617b091fe6694a2850eb55989d2cc4b9662ca5a9c516a114628d4e12f3729d422748b38af5870f))
(k 7 10 0x8496a27d9ab30b513ea10b53889f50af5162f45e824e630f4e96af98db0c3e4935989348441840a745593ecd0cd4c52aa5398529c42632d40a75371799aec8790f1251661eb38d85ac9c5ec3c22d7a2d65687c6d8625451926f90b553d0e24e0eb312659cad76ff))))
(br 80
(k 7 10 0x99a2d37310ab156495170348c9c2cc9145bfc858b340e7a3dc8da4e8599d7a2f44d57a4f6924f49aaf6527124e29a9e9c5230b45859c6cf707cc964f032424c5275a925292949f2714889298c26335949f27187a2d3ac30914588b27d5646c46e4b0f5984fc6c4fbdc2d64e49d3e42c909c5228b6190f256f779831cac6b0feb30ce3faac2d6562227148a2e06cd)
(br 74
(k 7 11 0x46c79ccd0324a499334955659c9c45bfc79a06c125a4b64a22e9d1faa51fa0f94ec9536939884dcb4fd0b145859a6e4a0b6a76669b08999bf62f490d249be5febb05dbcd034c9115a4819e6445774917b319985593f030c60d333398febb2365dcc62e22234aec4a636b326af31565b88959c0e4acd)
(br 146
(k 7 11 0x1762d5868b266225861c43893b35225269f1e62129313a9b5dbe42949f8d834a259a4ad0f0ce4fc6d3a22252d579d8a549cd455e561fd4555e769b5dacc5885dc24cd3f84f9230913e48d244ebe64e3342744e8c7552ce13351864595659c9c4188b48add122d44185d5998248976a51661f291939113e5861669f3ccbb0939aa44a8cae129d0891e65dc254a2565dd25094e85d917354cb34e303)
(k 6 9 0xbb1354c90949a7c4e96a4cacc5a8b549be43f96abd18621ec359894a6acd30e06334c37c9350c345a3620577170d28b91b24e6a2ee92b30632ccf330d3a49be66289)))))
(br 93
(br 74
(k 7 11 0x23c668aaf28a9ebfc4b48e41cc43fe3642d3544696418cd2bcff2f64612191d147ea9434a7aff25a5ecc53223691cf50307f9e57a48d5f353ed3c4b63210646647455788cc8dfe46494a5a9a96f55d478cc8d9a1a4bd20e631725a4e88d2469dcb54a1fc4ac9ec8d1b45578a8cacabc8c9ea431b7f84ed3581a259b25)
(br 146
(k 6 10 0x2628489957cd446be44c9522a4b57fcf44ad1b7fa6213a7152c84449530512d3fd0932ac44e895d44879065acd61213665589234ac52c0ca5a46236be48e334904720cee20c5293a8d81cd512cd)
(k 7 11 0x2d4cd4244696a52c5ec8cf226d627d11b0d226c8d9a294cd45891b362e3356a52c9ab36128919a2d52116a8717acd9882bd099aa7a792125a94f2d5099aa06870fa52e2e5aa134908952b3632711323fccd19aa54487f95e66a7484889458cd5a8b13ea94849237fa663283)))
(br 135
(k 7 14 0x11295b347caaa2369da1e3252846e32a112b338678da259ab509d909435160a4d52966923246ab103444e222d0653cac4d6b31b19a899e9232ac338bd45cac66c6e620cd9a8cd7cc6e32c309aa259a4ee330903cd23a2abd09a5a364a527426563ccab26b1b13594cad9b25)
(br 121
(br 99
(k 6 10 0x22d2b4ec9292525a79415422532d4aabc484b1a6889284a7a552596a944b54211aa182b0c22aa1829294a8ff425627d089929214c4485174911294c95424952acd)
(br 87
(k 7 11 0x7d1325acf44c952524f25ad2c2d4e252d4f212429e84f6528cad50619a7f0859348390b0c9e99ab5a48a5cf5052972153a843f899909294643e91653cf491a527fa7a5449e562c693cf493b367619ab52544ee327ca849092a9922a4eaa69725)
(k 7 10 0xf92554914233692b5425250c329642524a10693fcb552294bd525252544969290a859a07d49c945299b490d23e94a5259aa15aa2c2d45aa2e324ad3b9293b16a8b1632584838a4b2b618123459fe92a12541433549d1649d3b3fc959b03)))
(br 79
(k 7 9 0x399215290548586415092956a16b274644abf48c92a7366c6c494b1849256193d5a85ac644662e952323fc959b0313d5a87e9f4f21e5324f4b5554e219a336aab5294999284ea331719a52c947ea46994a892a348a92530cb4929326196b3d24e1fcf2184b58cb3542af)
(br 65
(k 7 10 0x3f4b51625ac2450a32464fa11945a856a8493b26b2b92b3452d039a8a51215293a7916a5290b4ed3b558c92b42cfd0529fe2e794a88cc8c252b53dc0c9088cad6970b129a2a7a92a424a49ec2d6b2b50abc276cd818cd1fe6195e544495432966a3656c7)
(br 51
(k 7 12 0x515528b8e25392792a8466a542bccd3889d294af3364a3352a47050aa586668a530c45b358e14e92a8492a555f230a530d524252546d03668a530ccd63a2449e1611b26cf55224f2124e57c14a5a1c44b34e2b5)
(k 7 11 0x274908dacd13d6199ab524e3fd3118727091a4f494a542cd90893a06c312950b356a8b19a9ea4a4952a29a9eb0ccd25525908a15aabc9692966a123fcc342496a52cda483362f2d4a8509530525494b3662424cd4a64ac7)))))))))))))
(br 99
(br 125
(br 123
(br 97
(br 104
(k 6 9 0x535ea9ac5c51a7e4fc8c819ea136a53e852db4a6d25030c952bd51a56ca4448a9418894895a05f54cfd7613644922a52b4fe5342fc5d3f2d)
(br 86
(k 6 10 0x1374742732581c8c5b91394d3c8b9234de062528bbd48ec0c94a2b11a79fc3d4bd9ba224b5318b883a85032f6469f2224dd2523a29e2f317ac3c5e92945c3fc2e5a5152d0ff2588898c5c3fca5eb3f)
(k 7 11 0x9f05eaa57645d3f3f2baa699a3e86688d4751311928bd80887d2c2bea6a263a32653371358b8c92f6533f7aa9c147378e85bc741eb13949398b8a926cb78e97e9e1564e54f0b046a9e725f9f92d08d92a5a294899a9310be44cb56f171364b56e83c8c4d925449ea26c8aaa66f1d4f8ae99a8ecc483913250a72264a4e4a54c44194e898ebd61ea1)))
(br 122
(br 133
(k 7 10 0xad43a2cab0ad2b90e5b85495b3f99a6c2baad294c14791d4a52d5f85689cab516295772d9fc4c4445094e9889529d5b299f92b4745d95653cc61e73182438528f7294b53311db3a2f3b5f89d9438bcc61ea3)
(br 139
(br 68
(k 7 11 0x2a69f09e4faac4f9164d9063199c4d55627d376b15d898c68f2922f9254a4a7ab72d8989b818adc7c3fd3cbda06b197d06b708797c8f47e7623c54891324c64752d5b97e9ea31762850623d4623d3608b47c94a6ca44594641cc55b43)
(k 6 11 0xa31424d946b70ea4d92d51aa4648c9539295688723c9b24a9aa5a8354856ca42b4a75469a2b686c924aa1aa6626d096b1552163354c59211e5f94f4d0c73f4b652a514d988a992898aa63ac1))
(k 7 10 0x1314fc51d1f84a262a71f83aac107078f8689424897656a9626b70839f841cfd0710741d4c568ad9dc953e49492b0420e7619256d4e6707559392772520f295bc44448fe225361073b548892267f2a444a065bc81d7e769b55841aa70f23f0327655a526094754d3b44c4d6f1d)))
(br 142
(k 7 11 0x11309b4fa2e55a9c4d54626e3e7d2542c68926e2e919238889da24559fc27cb69b5fc945e881a957e17eab40cfe5b923246bd22f034dc045291727cab44841c5c9f2acfe54a1614641a24a55b89da469f2dd3716f0b4da84668e657cab13248cf29f4d898a463da449b5488f0894cd3b89afc576265188f2fe5a2bb13156a550cc6161ec891562f5163d906910448f2509ae2681a9447a9e8f94d81a6d6ead)
(br 102
(k 7 9 0x91cb43264648e5b11088c8d4e48d1150d248485697f2d8589916e898bcc45366226e470115a4ed6e10e38cfd561fcb726c2ae22a710755a864629c294fe1e56ead0ab22d32bf14a2b491a66a280a6c10f1f40d76244bb21cb74da262f25)
(br 132
(br 133
(k 6 9 0x53428e767d4b57f3117a888bd8a89fc543d9d438a6e21e2689968aeaa61135da6cb662ad04d94b2d5fb141cc87a8e764fc5b95a5da3c52afe5ad1)
(br 145
(k 7 12 0x46c443e9494951b1f2f452837a8c9f0958fa06ab3e8ab20c7729d1a13f3b12a294e2ab96839a549f0ee915eb144794a47d464fb449d8834954d8197a2767b0f67706f558613daf52227644e228b206ab28d4a11f3f151315571f0ab88a064057a9f39ab4569565bd1e3f81d56e5b15a62af53e9b)
(k 6 10 0x296bb253448fa0229b039290740cbd56aac20c9b8192d40d1f68adc60a0e9282ae7f2d09b9d89fced0e51c41ced6e4ed474fd5725569532771508726ebe9da8e4fd5b2522a8389f0e2ab9fcb58b11)))
(br 137
(br 133
(k 6 11 0x29b292631518a6884e4da448bf559469111e55946a513f3fa6d5a2a6a1afc295164393647cfd772d)
(k 7 10 0x3448aa62ad2ac4d92d535a24548aa9a9126c8f93647a955ab7054cfe5a27f3b032d754b4792c44306529882b6065eca69a287112fc44b144d88946a842d2a6a45124e4a1ca54aad928c54c4628c52dd36314b748a24508a36895a5e53962a965b170bd508896285dcb5a24fc5ed355a146c53e8ad314b72ecab11f6885f62a8d4a1564f96f3927e29b3f8ac053723))
(br 82
(k 7 10 0x96c44224a98a89c97cbf1529f96b148b887db65218c73192a38ab4418b179c8bf0bf55a852210316d1254b149ca853e26c88a2e7307b4d93e4797f031362fd8aa356c94858c62ad1a22e859cd5a22f25147159d8559cca348c23ce62b547178f9171561fda25f8995697612aad44c2e5b31)
(k 6 10 0xab2dc80c8ca19012528097c80a26c628c2450131d0d022851f4b6464b496a84ad5bc5c244bb9aabaa695a2ecad28e2a204b748e5b0b))))))))
(br 98
(br 137
(br 150
(br 121
(k 6 9 0x14f14b371234880d6a1a7ca44f9293fd6d4b172b2206162ed2222a7f2ac8b079224be45aed4b3f2baff)
(k 7 12 0x576aa9ca3eb74449fa3f2301e4ae8b176598b39c955888bb2b53952a1c15b71459566f9fc2c5f837a8c529ac7f16ebba780cea59ccfe1615552ce5238f881146b727c2dd12911165688c9ac46912a34f91922cb75da96b71709996b53489464a69f0798cab5360ad555133341889554ad519112928cd3576ff))
(br 159
(k 7 11 0xab11f4464a4451f9cc5c4cd364e5170b149446661ea5653912355569fb118f826d4a872ac26c91272a556c5c4394a8b9fea109156c464a672028589b7f85ec0646246a1246bd445574305596652bf672293238a841ab64af3)
(br 96
(k 6 11 0x3fcf32ac8784fa6eda7f8f38a89b92a3426d428183ea8c4fa029b20e3e7ad742dc8127cff4d9ea22d4a13e9b21e799194fa951a4050b3cc1fe9e51d7e51e1eab146ff3ed3427e6e9187f22e4efd)
(br 132
(k 6 9 0x3e503068c7e8a8a9ea8d0b742c34be5238fd7485a4628f257ca22818aea9493a52b37aab47c88b2a43793e5fa462abd)
(k 7 10 0x1154e4a58b33e63e2aca3a3e8787ca49988bc7cf948e72247451425ed765243cff28e7fa471f9283590f272468fce47a94514b4b49d7e3d63e147a6a8c8329a8787ca6ea790b73ccfe4943f97f2914f2fe5345222a78a53e53f398b8bf27c4f9f47e8f9568fd14fa4d35e6a122a7caf494bd64e2dcf317a9dbe61e8b)))))
(br 127
(br 81
(k 7 11 0x1250bd54885a3f6344cd48accca69f2515351019aa4f4d8c90f2851f929e4536322362a2347d92b04404f391a4e49d23455259d9258888d2b40ef259dd763e123495142462a91cd57b0914f8b9150bb1ae2f4f083b0c7d2554923255258482969b178c91945d0b08c91287a38915d9274cde71522e8aa66112bb246174d17679c8e932d)
(br 95
(k 6 8 0xad9dc65154b44ace67991199879a94971129f96aec9aa4a958bb96a86455254b50999a6c1e50e40495aed364b95d4a87922497568ad0974090ebb3ce5ab3)
(k 7 11 0xcf3529219cf38cd1447e136d07792d74bd0e69190641d235d88321d672d0f3a4850c66021f31127f194541562b1f0918acb50617b114649f9824660f2d4a834c642950796aec45e5a254838ca029b3cd2c3d44b9e42de76798975e93f4550f09418929e75d12ead15a0fea579cb566b1)))
(br 122
(br 139
(k 7 11 0x15a52a2cb326c4494a59a1c87894a94c13785694f2729e8fcb529baa8c15b293190355879135ad8be890de2b4f22b49f96a94c1518592b566465350ba1fc5f45a7f291462445f5bcb506b1052a8e5a17b5b29e3211643ab41bd4645a4652bf)
(k 7 8 0x4fc56e3e2fe0eab23283881a8e3eb726620cab27e87959074fe522ac53afca31531073b9fa1e3f110de1cc2ee92b34388fa1e7321eb35889ca6b5b2ba4666b0f5192910e4a6da49e933317656acc8f94993a8d7f0b))
(br 132
(br 95
(k 6 10 0x5eca441e065ecd51112d12abd17b1155d1c4b4bd4a95a2ac87922a524aad15ab3439331123e922a340d3f3b17a43e8626c4a95a44a1d6647d2751c2c25292a54ad9d82967692cfe5a2457af3)
(br 88
(k 6 9 0x4fc0d1f10f9da061f63f5d1e62231f8a91f40ebaad21e4f8911163cd3e7d8aaf420f231067fa785590ead3cc859be7e1565bc8d0b8f90717b233cd3f2d)
(br 81
(k 7 10 0x5e95b2717a17b277992d2f50391d3c35848af64e9f2225ec3c5b82f53e43d1df22f4f98891513ef99d8a394b5b4b6162ea7b2ac20c9b4695a4895c48a76112bb2b4913995f24aa4d8d363f0bd3e88339a7e471f)
(k 7 11 0x4b479967271e61672d858fe0838aa5b114fcfc8893b528a5276a9598838a9f31f11fae848a5d7a1670b48c9fc4485a776b2dc53c9db467ef32461bde7079690b27cb721cf3276818b78fd741be1643891c7d6e48d3f2d2f6ce95))))
(br 147
(k 7 11 0x872aca32768b24640e2e0f28722c4592e53011420ca44cb5469f24a246859cd4210eb328e3e8183c9b445e728ca04d196ab428cfda3a16116439465f1fc9f9d8a6939525fa8b5086b2165f27c8a9fe5af314d2f48ba172d5190b11a692848aa2e85cb485a028a92394af51691)
(k 7 11 0x24442cb321e7ef322e4891145c2864ab11e55a455e67f0955581e67295598f9224aeb05461e5222c4929e4a356c7c21d6622d6219c4591c256528c9dc8c97d470f1e61829b4a8224b650a2d622b48940c4a92d4496d469f10f949179281cd5651c3c9f25292a328abccfa0ce27cdb19a68949c48f9073c8ab2ce7f255691942cf31e64fc1c51c5e5abf))))))
(br 88
(br 122
(br 133
(k 7 11 0x22455883aacba44ccc449564fc8f3fcc11555751e9f9fe8945c4c5589fa0e95568998ab9a93f949ed4e731121ecc15395b21f4d56a8ca484590fa685f256a31d9d927948c92ec93a967924e1fb2b4661e8b4266a2544b0b32b12aad14b3790ebb9689a9354b52ba6a526f15a1fd2a2b69a949ec8797656a1e7eb3)
(br 148
(k 7 11 0xfd2b5673f14a7e9131174341cfe5486495ab32a8599fca90ad3256655438b308b154fa112c97ea9c2965a2cab4c71714e2b52d3f429e6b4d4483fab52e47c56c9d66276fd4cd2d49e0eab0833256611656d0796a555ab7)
(br 127
(k 5 9 0x14d072cc226ad20e8615166c94a4cb60e7f25ab70b38e8bb96aa41ec41d0e8e4b63f19)
(br 139
(k 7 9 0xad23c950bf43a5c4aa2423c953992b4d4154df2d43acc39927898b7464bf5d8a78be5f94d562dc5ba5cc14188f1fc3788f96aa492a5ab759d1c888a0cb56e4b5fa4951d2dca8bf4a8a7f356491d16f2d548a8ced3f4d428cb7adcb6331f)
(k 7 11 0x47c3063f3b10344dfa4ad3b1563254d1c50c9a954a9998c9938c94d4154799aa76b3192c18f88b182732ba25d7a2ce6a551fc4aaa68eab0b3a38b312ac18fadc0fd59c7d339f93b2b49ba7e9dbf45483ccfe32bd4f89dd1c576771f5b9332829a93360c7c26b3b99c1d5711)))))
(br 86
(br 140
(k 7 12 0x5521611f0b3fe5a8f9238189fd357b092768f92528f4d8184ed3f9193f89d357a7d27e4b53f2a8557f8ff84a1c2265a11689885c4cf32d4081c8f2970773ca1c96a228b3688b4b52aa512d8ba1628f2d7f90b4451f40cdacd)
(br 133
(k 6 9 0x4541ed7e2551e3f9233fd7a0e70f3fe2228c3f8f639acd238fc746688f1bcb710e7f9b8a5272ff1fe1ceb6444f39fc252a19ab32947fa26261225299b370874c93f9cc4ec32d)
(k 7 11 0x47440e034f212872073b1e68b92d4467f1311d4962222a8796bfc1cc92a1e1247443c959b5113729e3a47ca12f62aaa850d6181a3f1d8092d1669ca850347e4b2725a459fe22b113fe1211f439e44a92e43aec968899e6228b5284a5064a62220e3e47cff969dc47d07034888888312eb38f848c06071d07f889514263e24484a3e072511147cff45ef2b088facc912c90344cb59ab7)))
(br 80
(br 102
(k 6 9 0x79cb47990f3ccc620c7fbccff2521e2cc4fe16a3a2cb218d071908fc5d234adfa047cfe474d8c893d663a4664b01)
(k 7 11 0xfd598fd2f62a1664484f9e7498aa2c7e885d3632465498a923928a4c552579cfcfb13216476d6838439e47f5b8871fde611742e330f14d4762e85c0418e3222f1929a0e9f23a0fa7f9292722a96c2e9229a9da5a81254a6a5b498cbcd16a502ad242acd57a14b8ccd53923259d463a16ea49a479954419471fde6b307f79a965aff))
(br 95
(k 7 11 0xbb2cd133ce172d109244da49e5a23e81c9c29567358e884bcd2a1e67fc4d3b0c959c7c59855424c155c0cfb25079bfe3a528ff036bce5aa50f3a3bf52a2167fc3c4ed671d2265350744d7a81a7c23e3e81aec3fe922ce76f33ec64a68528e6b340e3a12aa57e9091fe4aa2d7b01)
(br 89
(br 128
(k 6 8 0x9fc4d090faff3344e5feae88bc4dfa52c79296c14263a11e794244662f3f66c7c45d478c91d335fa424fe3356f03)
(k 7 12 0x898f3848b741cf37fcb41b4368919ff2d39a56123fe3a4753532496a554a11f2ac9c8fa067f3e93b40d1f0b71fe8e18cb78fa259b2521223e96bfe3a5290929485a12528bb3cdff2d09cc7d2d7f84b68e8f52c74ca1e6a51e6ff12d7f94b1d079cb54afd4a879c4d093fc3fc4fc968f85cec4e63a7ec7c8fa8f033e8a3a3c2dcf2971467d14e51d0621cff5da259b19))
(k 7 10 0x1e648a26122ac305131f8e893c7cfa44455c7d9b25085c4d273fcfa6687d1831d33460bf63e42cff33418e6a53617095ec048e94913ea5304459073f8991f14d3292a4d49fd34fabd8491d2aa9f93f9aaf5fe11e7fa2c7fa0d9b19))))))
(br 83
(br 102
(br 132
(k 4 7 0x25557251571f216f523e7aa248ca3e99)
(br 69
(k 6 11 0x119038b264a8cc467e83aac14aa12f603171ea8897f0b2322f616495194688ea2251a0f3317b01319113d4f6ff)
(br 51
(br 159
(k 6 8 0x11923288d444d4c94487358d571f1397a855c7cbd186f59887aa26330b119529923f5254664647cbd859ff01)
(k 7 10 0x48c8ba3f3922e4d5fe2730b3fe3f4b0c32ce5630e628084d6a6ab8fc3c22efd25628647198088c87aa266a46672ff1192266a17a7330e630f8593942c9a89a98e72ff0f99aa8a2649118c8d26e72ab8fd8c48e0e0c3a5d7c599112f49b9188961dbe2e0469329b31c5c3e523b1aae3e13247d13351f3394ac5dc8dff51))
(k 7 9 0x30d1ebb0bb3188d2256626489619b422576809661d4bb61a5c91956598f561a1455986379173fc4c59237c2e0e3d5113d8c3479cc4ad01a49434cd01107518c8a51ea8d64965041977518caf48e9199a9075464b1f4c8a08c99ac7c59c2c5989ac1d06ff1ea7b2927ab0d1255))))
(br 95
(br 121
(k 4 5 0x44d093fc899fe8ea8420612bd)
(br 81
(k 5 7 0x4c5371f091304df271423d5831714d988999a94b1924c97b334d8ad284990fa56a24c6ff)
(k 7 12 0x10b50c1fe8633aac9b2868b11f8e8992266a03ea3b538fa6450a2c8fa22895590750e2e28619e669b0ad998bda1a2dfe630f61018cc76a641d1f20f270a58f91f7aa3b532327e9093d4f6a1d1d5606495b3f94bd45097a93a3b438b86f1eb4d287171d42b60e284ada198c6495a2247aab4c626cea3d69a7b115a1af5fe73)))
(br 137
(br 159
(k 6 8 0x44c2c7d0ab85ab47fa164062e28511559015ed0c91a168b8bd61a3c85846bfd164d9175990b48d1119d5695)
(k 7 11 0x1ea8ca97294e498a72ff296859fb1f43c14a80a3e2e284bd798f34f8f3878bd232f3286405e6950bd858f348d1a2f4c6a37fa2c619e64f8bd938f93d61e2ac51c2e3f090c3a3a2e798449eac34787ecdc7ac9d3e3cc3ce32bd3d61e115a49155ecc4a6a173913618d47337f89b2ac4da8e3ec1))
(br 81
(br 127
(k 7 8 0x8cc2d431831f2a2a191f9cc8c47ca6af6122f5832710b989354e68615a8d8f8a2c7d439191f12abd0bd34a2c3eb064f7526a8c8f54651f9889b2b49ac64898a88ccc515225162326323aa920264a6d834b)
(k 7 9 0xc9afc76461930b45d1d60a6c11ebd9391942e1e26ca39452bc2e3f0904d4aebd879394d464a729a95e3e1134b23ec18bbd41427ab04849833708caf5832747856a32bd444f51195e9eb091ea44b061ec3))
(k 7 14 0xff1febb09f3fe0e3da6c4451d3f646424f5476162b4889eb1d7f8324f637c2e522167fc7d3222445a9447deb0723a7ab062e25c7b09f4db057a19c4fe3e7ea4e14b1f8e9ea50d0784d6556731fa8e9163f51d33883aae127f9273fc39c5cab7aacc7f87ec9cff47542117194257af3)))))
(br 93
(br 95
(br 127
(k 6 8 0x9926292a6a632d687043b352a4648756c44546622966a32666f5095103190cd8ca254a21c4388740c655a254ad2a7251e65692a28cf344c65332d)
(br 121
(k 4 6 0x29485899a8b362e295294d43e54a66c2e7f2d)
(br 133
(k 6 11 0x14a5f26c888ab136a57accc529324fd3611f4b5119fc253114a4abd50eb30f52f936a314b96a3e4c421c9156932528ab44cb67f13)
(k 7 11 0x8ec7d030a5448fd4ac44f5066c467e1635292a489cc878f8f547c89a3e88cfea64b51f3d47ac7424451a26890e29552c468eab0fa568b30c7638e8794fc3190f6366a264643cc9494c4e224d5014a44d59b518191d2941c632448891569514699a8b35139683c9290db5164a5426e529113f94a95eb17))))
(br 104
(k 7 10 0x23b1f4b454bd427f2d61899c55fe25a94aa5ea43c599f31faca1c53e5a4c5294b5ea3d61e2345b89180c74f5123a4a03098fa8c47e168b898a471f8e8b3cb50f23a85a471f1e707849237f85bc749fc2c2dd124bc5c2de3aff073859ff077aa54a692981884adcfd8f81565bce5131d4a5ea2164c51548d6f1f1152261679cfe5b13)
(br 86
(br 137
(k 7 13 0x4e52d27294a5b4f06690f194a6227a9298194f56e5a8f23220c8f618f54a42457af95b9e70f2665e9337a9534553396bfc2a4ff439565143e697394b6160f3391232454a7ca2b0908998a2a91cb56f1f10b3f90b379233fc6190ea90f57fc6488a3f0b33852a467aa227f1ea45d235e9be860fe378ef2d7984b48cc33cc889ea1b4f95ec2d1f3f)
(br 102
(k 7 14 0x8947c5d3f3fc4d881269fe4c501494f9464ff1670b4384c92a43c650b55898d4d1705b4dc8c41be56f1f0f93c9458c8599e64b1122223f2d7c8a3a3ea7cb62e26cb7466470311712b0b3fcf22dd0b0878cbfd12f5)
(br 74
(k 6 9 0xa533c7c7991f85a2f2d0895b85bc7d4a4dc744b67e878338cab30a5acaac91ade3f090892cd0b439070e70f5588340d6ef5107889195e9192dc59a1deaff)
(k 7 10 0xb30de1372952a16f51ea3e51e4650b4467e3d47aa3e1ec30e241cb74650680bfc8f9314b45b69f116191516e83405fe1298ba227fa0c88a2f257a894c650b4447c9198890b7ac3c5990642e031faca1c7a888b0cf5478c324af51f309878a5122ab14b8ba16878f898af51f23292cb5fea3))))
(br 89
(k 7 12 0x96a8c958e843946a514643aa447a55ea47c194968f25a7a9be261128711f44871a8a343891f4491f80a941931f3391e9566c5c254cd9f89fcb4de08996a233f12d849016696d4ac6598c7d0e2268d0dea511254a1deb0b0a99f93f05fa7894a54899fa9444b365af3132439e60f243c7c8c912264a9a7cb5463ce2620247d12a50f58b9e643a559aff)
(k 6 8 0x10b12961896c4e173f2269896e21e171f0899f8529fc38a268f9484aa24a9a8889cfe3f1711f41e9614b2d14d96d2d334fe26ff)))))
(br 128
(br 94
(k 6 9 0x30410f1517f1d509a433a7e4b982568915fca50923222a818487fa6c85a4e9490b84a457e2fc8cc546690b3ccff45a5d4222661ca44dc748cbfd826b)
(br 129
(k 7 11 0x3043c9831342444d5ab72269385787b0c2fd4a2fd8251c7f59947112b71565bb063f1d1468997e6692e0d69b1363f8ab14244b0cd6671862055a1fd365f9e54a1bc8fd043368ea5aa27f5992729b13475831723a7e87ed3ca8a131f518449bc26d6f1f23e3aa3ca7a4a23c9b849fd9b23)
(br 143
(br 102
(k 6 9 0xa31461fd66ff0ad408635286498d461fb491fe7f0ce18cff3fa0567171464ad41598a3859fe871062b4a0a2566b727298a7e4e6162cd318ea46ab)
(br 126
(k 6 9 0x1665590b43c4c5b8a385a462cca32a6bf0c12ce164fd2e3a4fcc12a691c56269b22655855a2e7344ca35f8c91e44c51333a2566a5)
(k 7 11 0x60a6cab28c43acc5f889255662d53628cab11344acc89a84fb5d1134d9561224dadcc1518b52dcab044a956e42cb760a8da226ca11e4a5a54294b726d2a42c9b2dcff518672de26895982252252c2c0f6ff29512b30891fd4aab2a23a9350d250aa731b5a4a9b5fc7444e2e4245994689ce6160f339147097f8ff8a9093fe4a08958d4a488954d99c4894a14a5ba2566919e4919665f95d51c263aad)))
(br 80
(br 164
(k 6 9 0x9386b28d8645d0b2661e67f4d456261fc51d35fe7d21611f4b6191742c35bccc393893d1d0b45e26fd27e938a6c65fe9185f95c4b9122e2fd5354a6b1565994d989fe2ecd)
(k 7 11 0x49d2340ab44d64e48e26fd089ce5314fd5aff24e2167f94d3ccab3fce64692b34898c3879131fa9ac9de622666cfe462269f19a5f26abf8b94549492a62336334d4d5fe2ccc3079a26629aafc9abfe1622629b13334be4c57f1724e2fccd92a629abfcd61fb2705296d40a9f398bb349389cbce7f133fcff73))
(k 6 8 0x2267f0bf7f8c114b3f89d3410b9fad626112bf52bf42fde67f859bfe322ce2ecd14d1fe461e6bf3fc6b8c9231661aca39fd4af33fe260a559cfc52966ff16a52afe1677)))))
(br 133
(br 68
(br 137
(br 127
(k 6 8 0x4e6ba4e69a2465a25b4b4ce3a9b0a125a7a9bd5a324911d4ad5ba2c2b4b74594d0f5338eb5d60843ab4a6d265aa3)
(k 7 12 0xa55999c68896d2542f31569114a2956655ab4648619e749509ea22b5d568c9284ad9393b2b460a8453652f51393cd424895b2d8ba3c4a6969688b2aca393afc338648b748d2d36559473242f8ce2b90e650b78e8b7968f94b59a9151c7c5988b3a9924b5e62849696598bccc90f94653150ab62a2b41bd5a8b26ca6a5a56aad233f))
(br 74
(k 7 10 0x2ac5b95653182326a2192c1a58c9475fea309b5b8f54755624498bd448c7d46d123a4750f7a91d7f9314248fc744d94a43bd4ce3d452deb1d64acc4394a1bd11489191471f0ef2d0a3aac45fe0de3d9cc8715651a443996651bfdeaad11d0a37fcb51f3d55a4b4569923390f1f08733898a326f56992f559b3421d5629464a6c8cb35661ec6725a8fb3498a92913fc7f8a49ed318fa6d46bf)
(br 95
(k 5 6 0x15ab313b3fd66294cd25a6897d475b19232546425e749)
(k 7 14 0x5496e61a6c618c97a8c952acc23d862447a9ecb330e6ead004d52cb4cf312b56615b2d3d586284a524452bce928712d0ea64bf63e3d61e21d0f47cf55682b5eb171a22b5ea0478bbd6b70f23a424a53d51d338ea26d9256c7cff269370918f9fea11ea23a96a463e49d4743c339231fbab44bea30c350823f3152942670fe8f9eac95987ccb51923e7aa5a28aff26d6c5087f968a330dea8fcdd5acd))))
(br 58
(br 104
(k 6 11 0x13f3d65226cc35248f8f330e6e2fd66628aa1c0e731ae839bd5fa1cc7aa2d2316ec18ea543d55679afc4389fccd5645cbf47c8ebfd3f4d93f16abf3fd1713)
(br 86
(k 7 11 0x4546192d47d9b5b08e94d3626d464b5864fd1f66cdc2f49cbfe467c854cb62b132528e91328e3e41cf927f2b136669ec7cbfe5a21c9b44c4dbfe224a51d5ed5430ca325a8fb366e25a8fb34bf3883fd471f09b549ff2d2f52a1fe5e9b4f989cc46194630e6e3887b28c9f8c99887b3fe0e734aa26f5)
(k 7 10 0x2f4b528c51a5464956212915e9522543265289a4460a8d7ef504dcfcc18982fe5aa37f896d651311589cfc44e5aff61830e5b5925460936a3146bf2722ac9b9f8a311ec360c4e6228cbf0e661c1c1e54656d86971462268f61b05eaa1)))
(br 86
(k 7 11 0x3348717e18699668445667cb0c88a3e871423cc874087b30d32cd9b9345998679a2294888cdc889eb7f1671f4391107993426d55f32d6689395543acc9dbcd7e711232ce3e22e2a50e79891a6d324d0f648ca65a25243ace221ec731094752d4e63e1e50794a62b37aa54536124fd3116652932272a51c9ff2db29313d44b62e8fdb430c8b52a4652344949297ca862b13)
(br 104
(k 6 10 0x47d0eb330c4b62e2ccab9fa3e7fc4c8487344cc39487d8aa445f9173fc8b08b52a4452a528aa6626116a52dd2b1d152598b35f8734ab242cca14392a4a51d1672d0b32965b3f899134757ef3)
(k 7 13 0x559665aafc3ccc923a335e664cc5669509b9887e8fb611949b898b3669fe22cab488b322e9b254cd2fe3a2b3274c51d0ab2cec313166cd2264fe6255afde6a114a1831350929087a5c7d6617ea52a44a626a116e5489496566958e85fca52212aa52acbf09a2957e6691f47517263294aacd92f5)))))
(br 138
(br 63
(k 7 12 0x92b24a394f3fde6a104d64b4488a3e26cb330e6e47e4aad0898e889798599163e9fb47152aec7425b4fa49fe149599067ef3508ff1272de9a7ed1c968ab8fc75a230d270a979cfc4d8b71f1529492927f257ca855b1315a3251d28747558295928e95b430a564ace2e14a8523a89a85e6bf)
(br 95
(k 6 10 0x64a6c52aac4cc56993071225691164d0d56730ce26ca56491f4655ab30a58b947326923247fc649b92a8c4f94728d5626ca3465ff131191fe52d250a2267fc6489bf542f3)
(br 137
(k 6 9 0x1191fa5bb4468a14475a256cb49f93b1f2a4bfe6627c609170f232ff2767fa463f5e73f2b8f313e2b56f3718245d1c609195265aff35a84919fe938989435d4b428cab68c74ad5b898c75fb1f)
(k 7 11 0x56c4426ec33fcce9fa84619e69f8f3a79ff2d192419314ed671f21e495fe424c12148e8854fcb5a226e92c455a1a31d1e6439868f137305870f116465255265a52582ff508ff23b7508b9565bd863a7fcb48e9257fb04475a216c4d56c263ea3))))
(br 102
(k 7 12 0x33992b528c272a0a94ce5688f26ca364acc28c294a1256722c95a494fd64ace2e870ad518ad20cc9092a955a6498cb58c9235468759bfc7f9361933122f391928b9f28e9941452a419923e4f540d5b4119212f6356bfd66b7)
(br 137
(k 6 9 0x8709b8e95a479469f49c106c121292a36ba3d4419570956852accf51ea0bb414db063a2b717296ff48e5ab7272919392a7318e9493d622fd)
(br 95
(k 6 9 0xad11192a061199da95469f20610ec92b566163324ad5298d471705295a73b589b15a73838a5464fd51aac96a6632493ab5662544dc9546ff)
(br 81
(k 7 12 0x3fd0e25a9155833bd48ebfc4765a915ba843d90e14b1d48d3e1531d1232d3f509558f542448d174893f2d3f42949126d2a2fc756ed12123fcb78e91d2947b1524edfa870a14393652adcce21c43bfd063f47964acc6893b16f177a89690664a3ab74d9fec11fe4952d424f512aff4683fd4a958c87b3fc912227fa1d52ad)
(k 7 9 0x9b08321dfeb308e9fb234d89b0ce873fd66b70ad2454a2ccb78e839d6c96c1deaab026942ff3d56e3248323a9f23a7ac5c4a8a941bfc7f9ea10660a563ab74d82b54a4dadc1fac90f2ad528ad32464a54837aa1d674b)))))))))))))
(br 121
(br 104
(br 137
(br 98
(k 7 12 0x17d16a50a297d4a43a8c46845a9c7ba8e9a29ca37ea144a40da7152c949fc151a152872444fe4aa525e519f47c982599294954a8dae8912947d13e8b0bf4394a3fcbf3eb0492cfe9a1663e57e871467d7ea4c568ad576522ba879283494ac12b69a10b98a1dfaa11765193e41cbf4982f97f0b0bef74383597e930feab2167b92f53cd68b17e22c8935a8d4b2d)
(br 133
(br 95
(k 6 8 0x2acb328c599473b0fe2634b1133f55946a111d60a124c47d7b91d9fa4c98891509761133f55889112a559891225472d)
(k 7 11 0x17c6b07d49acc4751629b2947582a104595635a954210745d1a93912a559cb414e508c152ce4294ee0d6a51f52709a69397e8459ac1fd4a52512a196cbc968a907f1bd5a8b112932ec4b4a24b5313694a4b51d44aacee2ec9688950aacbe14a9318621254cb54a7f12701052cb51d37a25673f))
(k 7 11 0x29a7ecc454a327e9dc3f57e59a4c5591622d0a5348b475421273eacc16d4a49d6a0de6b54cbc8cafd261527720e598fa934b57729096a76a5498a5a9cd64b446ad41fd421fe5aad458934b41dd5a53a3576262bb2426b14b21ca5499432506f27cd72d54bdc978ad2969a474752928b3f94d0a5a6a142969a2963a938ca4e30449accc30a3a48c1499f5fb01)))
(br 128
(k 7 9 0x15b2f25e91c2497a422ce46ff1fb27052d35fe850a6c652549e121667d7f859c9cff8ea4c14a8f0feb361891d74979174a52fa2ab423c3facc85afd4a2172f1fc85a3d5b4d84852a3c52afc93ace3b03)
(br 131
(br 150
(k 6 11 0x1570b0952fd7615b2f2fd8a2a4628e6ad7bc249797e4849524c8925e6b04b9dafe1622c4ed2645956950fe39afd8a2528f224c52629322c3797e6b7ba9413e6b7b8972ad76c3)
(k 7 12 0x42cbb3142ee324ed0994afc528a59abdd052128ca427b8f74ec909eec33fc7bc266a29452b1461bde4a177093fc9190930e6a24d0392bdc7fc16da8d17630dee8590b24af79d861aec92bde0631449586f750ab4176c33fcce848c312f618bb315fe671fe4a54a61a0a42d2990a2c5dc24d630cff1870b314f218aff2525dc257e2d45da761068d39aa481ab449a129da942154e4fb0def4d))
(br 149
(k 7 11 0x11d4142a65e5fc2484a9c4aa0a224528ea44a3e7e13b42526a529cc39792d25a9fcec9ba7f1d14e13f52ced27095fc2c27e9793b5fc2d4a25b5911e2ce7e4fc1429d272f0a53e8ab27c39a965abf848bf0bf41692a72cdfec50bf8589f09fa4d5256a3ca70934b54abf848ad14e2436935aa440ca141b145494953a35fef7)
(br 140
(k 6 9 0x2fc23a84cdd1e4b5094757f0b21230e5259439c251d11ac385a9c2b4a712e4aafcb3848a761825cfa4c92abf7faec5693b40e9a9689ba7697a06ad26e5997f2d848952cc7eafdfec5)
(k 7 10 0x97c2425f0917eff498c33fd1d50a9c4be1253844c24ff5f966bb081c3d4a414b32fdfe24d3b1670312224d4e59c142b5225289353cbc40d3b5292296afe12c520629d8628462afdfe0bb2067b5487b56862cec9d96f81897ced274352a3c116ff91926a70c54884b58b3b52afe12f7))))))
(br 128
(br 98
(br 132
(k 5 8 0xa329292ac424d62126a72fd22184a7a8c2c6562c646773ed74aca5e5788f24606ad0bf45522bd)
(br 127
(k 5 7 0x22628e2e2cc3d976a72fe2b491464ad4e4d5278ba4b19)
(k 7 10 0xa30dabf29a7e9a48194220e8b5e82869e8bbf54b272168c8832cc7795a0e29f174bc8bcadfa2042ce2e85a0e795690520a8aa0ebd16695bf64eaf29224428e927da688b7e8911f4a725e9fa2d2615d45ab4272a4a2d4afd5082734951d3494a575d0f228b1940ab4958a2cae3229672fd5789cbdc8ca2a8b0f722e2a9ca4424f498a87d206329cabd7b13)))
(br 95
(br 133
(k 6 8 0x2b4fd13f48c74a2931a58b59fc4c29a69a4843cde065ec242ad032f62e5a8bd84b348b935a3a5e2aa931ec3d8cd49ace7eaf)
(k 7 12 0x1425790981c942859a84855af6631725e2bc4caf62e81c743fc4960709369095e8913fcaf2064895f590b62bd1e35967098ecd42c612495091c54a3fc53607092bd5a4d52b2bc40c257a1aca12b6304d6599433503ba4d4b2b1febd256af40e3b1912b5799a4dc5acbe3a2562854b1d1295092944b362e4dd2f12624d421275759cac4ccc626fd))
(br 89
(br 87
(k 6 8 0x14a7708b1ed9b0704ac8d02102cd21d924943dc8d273cab466a968c8fd3fc7e8b566c9e5683a4c2844c9f5462571d3f52aa7)
(br 127
(k 6 8 0x4bcac91a262c4ad2bea595a2c45d273591629e568524e2baafa2ccd95a4c24f49458a696c93d2656a1)
(k 7 12 0x26e83d8ccd1434ae0ec311d2b54212b3c9166b24ca75296741d9b2710e6193989887206c315b139b8a1a860e3f4a0aa245a12cd20645542ad939fc44d0915ac349c8ba4ecda492724e43c24c320e95a4ecd81a3c1274922eaea862642d2b112568a0bf657134387f29a225fb4916a4761292a4c959122f9133fa854a50509216504fe852160de8989a569307f55a1695a859b3f)))
(br 83
(br 94
(k 7 10 0x49d3922b193dc978fec106918295c64d60a33ec6438a3228cc66945935464a8a6576ff08325d421aca33dd021fea34cb0c938918b12569719458c141e161324a9648aa4e899f493a3e56af26e17681232b1a6860897a6cbe1709)
(br 87
(k 6 8 0x49c56c1ca19069191941d1d2b6968b1271c4fa2555a0f641ac4957ecac44d4a50d2b6086f2b60f0b)
(k 7 12 0xc31fb2724689931959563f89528c9137d3c25c6f3e8c3294971067f2122a9bd5a0dea57ecbc958649f4ada5bfc5283594645c4cff069609634d3e8c11ed0b4ae3a162a57ea1483a4e149899f495a94958fd859be5e0db09292a54787ec4c7ec9d3e52d2b7fa4c4aa4e304a36195d0a38c9834d899497f9193050b05f25c7ba943eb04d64acae3a22a44a2c4ab048986990855588694aa9451b0dfaa1)))
(br 80
(k 7 12 0x97418d620e7fa268ea2a8b091cfe26ab3fd0ca4a3a5652982c9ca688b40889c569211589a3a7fa2d624551d20e8ab0ca5a56ff0f24ad16a535c649f882cc49ba7f1d4788b2bcae9573f899595243351661d360f0b)
(k 7 12 0xc30d622485a04de22d2b7f8fe26f0b47c2489a3284a1745217051564b9060ee41d145899b4d07f55977430489bd564b892c24fe465274f9ae0e2870949c2c6561874b35977192130b47c0c49d0b8990b1fe0e14b4552345c4c244f61e49545c1c4aa0e862167508b528f616d0b898a4a2c7b839fd1eaf186578d65884591e7d0619b51e8129a93a169184895093d663a7fac532bd))))))
(br 98
(br 137
(br 87
(br 69
(k 7 10 0x48c7c92960a2a5d0f2a5053528a7609672b14a4e60a84895a4f498a90b14af7969942046f8aa121742fc8cb3296522cca53c87120494a4a797cab40df15849f229a8d94c1c52d4f8a917858bd3f4439621f2bd3cd368e29d4f1065994f4742d0319)
(k 7 12 0x84a4a930de17e6f5192f49c5fc25270b1255297e4247d13b51cfb1911ead12d494f24a4fabf519293e4164812a62a7cc949f8ad7ba8f091827cc5d06204a49028ca568d2324252595a4d665b0519f492a84955f8519e4464fa8d2f86088d7cd2c7ba8d06ab))
(br 62
(k 7 11 0x22c2febab311e14f2f91e4b0fd16a5115a794f262bfaea8c3f5664f8831ac8b538f914f93d2556524891fa7c9e4f751a141e51e182b12965e87925282aeb05095f87ed264e2cc7cd5c488f260d243cd3422c79306575d4690946447a244dc48d761260afd469308b8c8a32c4498f7458f751cdc7cc2e12213310534acdb39828f72328b29248c262abd)
(br 82
(k 7 10 0x5b4795d2f87e8b08b538bf2ba8d848bf5343c9128d92a4c928a6a4a7924a539fd562bb290f756835ab6bb251f23e6ba49e931526253d0b9c91559632fd45a8429b19147394a4538b89349451cee120ad9e5465f28428903253795926e97d24556133f2ab171ee3dcd34f10b3dcca204a156d75172d)
(k 7 11 0x15250a0ca329c2252617e5a1273f3dc1bcff53def2d928fd152409ff2d10b518f94c556a18b850ac43297c32acc40898a2af950ab5160a9224df2d0a396a4e12871165d94629ca314685109359065397e9336845895d25ee84a9d1a28c43a2d5a28c56aec5dc5c82a62839598aa2c4797e41a16216a320e8b9bc257a91))))
(br 131
(br 132
(k 7 10 0x5893e25557030ab4a922af15e5392a0ab92c0caf7ba340e648d160617e7b22d5ead135359252ac4ed2645cdd62495371529a9c5ee5f8bb2acaf4945fcec0de69528f757a2d2b2d0f645a5a2bd152292324c7ba2d2d4d66ebd)
(k 7 12 0x27c54a6e92a4ca715a0d6a11e57a8b11a5354245e5a06ba694281ccca71f3259381e526465294569e7d26e4aa2c4fa963e65e2a4f97b8615fc9676a51563dd160f25fa0a7b9c494a56822ae2e4143797f455392b2ac54a2b4b0b2252933dcf2235f21ecab54d14ad9261edee1ec935fcee4aaf2a2494b33583892a53d2c54c14bf3d89313e53af576ff))
(br 132
(k 6 9 0xa715e53cbc1ff45a48a957a06ad1311631525f5b47847a966e2b28f2bcff598692b6790ab2b4a53b946895fcb44d6462c62abd)
(k 7 12 0x7ed3c369522a8ce49517968a112b50ac5168f10393a1e8b90f1a503a7acc8b93349676bf14208b50bf64ea71474590f9295b42c832cc5590651afe2e22d0f29695c9c8bc2d4eaf2562fe7614659ced2b358b35d84aab6b30afada0e2e10324cf22555eb314a224fa2bd5a96afe4a1ac35d2cbb296a8cad4eff))))
(br 131
(br 86
(br 133
(k 6 9 0x1166f2ae7e5265ec30fe294aab34334df1345913334a55585f12f459bc82a3d86a11161176b4888f61af41d516a597e1d439a9cdeaf)
(br 123
(k 7 10 0x1ec610f6459dc5251640d3b2bcf6525152066694a57c96a27f0fa40d3b35942a888a9f4919027344c458f6af10213e6bb5992c3a484099273116a524455b0c618f945956a198a342ed225784f9ad86a9)
(k 7 10 0x5448b2f445abc90a5224acd20709a8929213494964e0e7093fc40cf645a9632b112d3589113f8994a7f55829692449ac7f94ab14593f484a71227f8bf2c61261d2445c657a1534b2fc52d174907395916a757c54528a4c24c3336a24652530c13325a8b34464d694925a8c260646450ca9a48ff8cc557abb)))
(br 95
(k 7 12 0xcd2f6626108acc4c20fa66cc440e122859a57c96a27f0ff5084ee528a9f4cd2f6624ecff1eeaf15e5db364b350a6a5b130fe55b35422ac559267d0a10c2933ea5aa50ab50b36630b26a9b89ac2666182a5126af9d9092c4a50935d9122ec2a95e25a4d6a42d424253b589f69a14abb14a8492e5a3fc4989385abd7b19)
(k 7 11 0x24aa53fc92b34898a1a68bb9688d61846a544aa9d5e424af44d052c42bca18992758d34fa0974492abb66ca41755e23457c84b18c86188d52c4d120de498d6589253fcb429d861ad4a8d508850892d626932bc1fcff35a844ee3250ac4fb151179f8de23c4a88d1174d14245cb6266f5293f61845cfea1668a7254a5c655f0b)))
(br 140
(br 93
(k 6 9 0x933ea5b1308121d5a29a8ad25033ec241f50f4981f4f284c3e7650c99d3e061ac7cc5e5aa507d97a061092d69a7d2b67628e5aff)
(k 7 11 0x1f433a5aa542416c6b9dbfc43d4a8995e1f3134248995f0f2960fb0949676ff8aa4c142a4cadfa2ae26256932f6127f92b57a9c40d3b5287ed1d5e2cc87a4a932ae26304a5454524bd5689dd34fb47848a2a4a9692d7ed1dfeb10b545e2623b332760f73ba6a3ab525b175292f1433da5eb545d5e132bd2bc97a1e9309da8e990f68f21e933e93b4aac489a061ee762b54a5349dcb4ad43a26130b))
(k 7 10 0x2cc4c6528a850cc45094b257b830c5498a4af738a4c262929845b1fe2aab0848912964a7707bc954a934b4e2bb044cc62afd2124a4fa4848bcb4449562d5273f13f5a96645d5622a7d51d254223c4fe12771ee2ab2d112a19faac438fe579093bacc96a92a35682f53b84cbd171098a909b2856966558cd49c25133f0b2cfd4755884ced4623aa52bacd2ba7d49bde630b))))))
(br 129
(br 98
(br 132
(br 150
(k 6 11 0x2568312552afc15f37858b7a3acc10615e4dadd2b61082a6cb30f677216a31bd245d957258fc8c9d96648c9116ead4d844eaaad5585492aa526c4aa2625cbf38a457707)
(br 94
(k 5 8 0x2445d85dc7d2b41945465014dc8c89be4b2891137379a8954de8b07)
(br 86
(k 7 10 0x1565bc4eab290b37aa3e272b389c143de764ed660f691094d75122fd22a55d8a92447b9fe41cafa5ea9be56e794d92320a7b9cc7b87bd7512a50f29b55c941366d156d15289d9373725f2b0a32acee4192f1a2f74dc7e462dc3c9529b0e2ab8386f11f55c4cbf2c56745)
(br 70
(k 7 10 0x4bc7d07465350b3a4bd49786b7bc942acd7131238fa0e3d47cc7d4613ebb26c4d60e95aadee3e4a3ca4a2c5e264cc4dcdca4cae0b6d166294979fe9b2ce4a2c2752dc55966d141459848a73234d9562cd77258f894c94c117627d374dbe44ae8e8bace275d)
(k 7 11 0xab2cc609a29b1a4558ab2dc9f4da2439ac428e469108f1de561ac9b4f8bf48a9447d07949079a8a3c7e0a7c882c8cff24682aae4a16652957233d48ba47010ab94c4c9498228d05919f31f0bb978bb26e467f91f55c96ba7d)))))
(br 104
(br 127
(k 5 8 0x246a69e4a6aa49595a4edfa25683a6c6454656599761ee4894b4d2349987b7bab53725)
(br 122
(k 5 7 0x53495a3f0b484858bb8b8a4c5d13a6a0f2d22617e8999cafa685fa274d1135dc1e5b29)
(k 7 10 0x519eead22e16f234d92911f4dc8cf60f72395883c5cf912b2355841bdc91a442b4f7190c149956414f73dcac49c1e76af09695aa55992b29441e5a91498ad12aaf55c9c5197653456a95360f98fa6d6e1772d28eaf176a3be47e85fb04afa6a5b2f18259c15261053e4f2609f45365260a5aa5093609f252abd5713)))
(br 62
(br 146
(k 6 9 0x48c24cab3cca4f9252579ef3b12655c9c379561f35d4985592b41d2729578ab25e936084e5f3177bc4c535233c8a6c4d128c856a6df2ff)
(br 139
(k 7 11 0x5fa2644df26b06b8c8c10c64fbe6273b1eb0b2762bcf585acc465fe1674917f297a8529bc9f89aec234ae0f230546a50834de32839077aa268d318912253e9b14f2fe328fa0e4652929e5fd24bd7a9191365991f7c91260ce444ca626ab)
(k 6 8 0x41c55983273fc83a9a46507a8852c85ee4d51960bd43fcab60c4c29495a02af3d91326c7aa26bb2bd3e0f27cc84556769a8bb1eca3a6c65fe29b1923e89be489c15574f)))
(br 139
(k 7 11 0x11ea51fe898af7c9ac528999ef4d7a8a394b4d15e2254af989cec8f86b7ac2c8c8b7234859bdea2355e28f3b0df0b52acc225467a8f544d07489070deb31023f89f1bd12bf52aec35a325f86b8390725c7f2328d22641c3f8f74b4df1356a254a0be89a24226264a60e6f7aaac9b)
(k 7 12 0x55a94ff035a4c96aecab52c4c85906464c15f81ad265d956a5898ab83bd47f91f44c898d65faec44cbe5faad4a3fd0b2edea611663e4599f34557856cec9dacc1134497f4d7f8bf9daec3592a44aad4a1eebb489233e44ae0f2920a55c9c2be522ee5f130b32fc915dbfcdf25)))))
(br 104
(br 93
(br 89
(k 5 9 0x12345d3b44c51894a168d24d52f526c85854bd45fc4e2e8708d414f6ff)
(br 131
(k 5 8 0x5596f2d1f45351a5355a2a45faac4aa26b7968ab3ec245593b5b8b78bbd49785bab51ec3)
(k 7 12 0x232ff3d47aa33092021ee913d47aa1c4065e7ba6e861872f1eea8936ff9587fa6484ad57e4bcff152559ac7d10e5b899379563dd7f4389d341f4ff0f7545fe9b2124d9868f958771222dd1f093fc4bca331909475015ba6e3f232865fa3210e4dab411a9b92bfe3e26c9115647cff4da34991434393648ab626f9)))
(br 123
(k 7 11 0x2865fc9435c1c2bcff35c7c6094a46897c253b106ff54cac5f8af1fea935c4c2fe570b05fc4e7685a8c1ae26c324628725a687aa4a49586a518291abc3fe4a3fe262363eb79c84994aa6cbc5797f0b089b491a4869aff0ae1edff239589296e495fef90b63fa95235692f45c84c8e029b)
(br 128
(br 142
(k 6 11 0x9b2fc47a9e8997e14a5ba6e5f4d028d129b8fc8c1564dc7c85afe660d69b97851a3e8609525e6b5797e932ac9b49e56c105bca52b48e3e4ae4eb3)
(k 7 11 0x2a6ab89c1d1721691d742258244cbf5591317ec1598bf2cc2fe2e979ad4a2ac26e2e97a168711742c4dcbd4a6b06b4d93785a8cfb4d24e84883b0c89adc166ab26cfe44cb341cd7171372fa2844d37090f284a267f14353d09137138b89b979ae9aad141559362bca330c60a6e5e1673985a46fd))
(br 133
(k 6 10 0x5f91d25f29a18932fc9b9bbd4979fe18252cdd1e4dcff599370d6a53057e3fc7f91f2317ec13a84dcbc8eafd132b26e4b42fd264dc75821570947447536759192d0c9244ad2265b093fdf31f)
(k 7 12 0x495192322fd2f7ad0c8ecac2869b4ae5f130835a448be67657444df30525ec34d88f2bcbf11b5d0bf2be274d95cdc2fcc9558244c935cb67625e8d95c1c1ed6625a7ea3ab71fa8ebfc7ea127fbe4848958ec8d3648c48d2244d932d24664bf45b99228c9591c7556414ff14b92c747a9fe3f4ea9589b0559ad520966d4dc94448eb138eb0497c1c928ab849253f6267fbe5271f)))))
(br 122
(br 89
(k 7 12 0x89b2489c2464a7695c1c89a4a84844cfaab0faff0b7a59571744c7c9d856c264e0feab8b8952dc95bfc4a4c255c5e3e4ad131191867655c5c9d96e6686f1855b092262acfe7da3ac49d84ad1fa89f5257f94f11211f4726a92d469e8702a66a92d469e6f8baec43d1f49e825b91d4268e618226862c489a0aacbb23e2fcaf35929184ff4b8bc0452e3e297351923c95f29a19430ada4a032712b1f849870b)
(br 131
(k 7 12 0x3dd2b0bd809426b30c225ee808af2f52606b569e4973dd869b09b125508bd5fced260839daed6e14a7f0714892abf092a6d538f95e1acad5f9f45081aed727569bd5613647ab417a9395a8587290244955fb256219a5e8b72a27f569334d57eab14b3f93e334792243c9ad869b8089720c8f13e61a6c56935588956484b9f44eea27f52afd7717)
(br 96
(k 7 9 0xab17a928fa9309bb0d1f0b1134ae3af722e4bd2623d8630e564ad1755861a3e170107585899bfc7bcec84c2d261628712737a4c37a147d55afc7b90b4bc8fa5e93808ff2acc94493726ef705097a6b23a8997c05869b)
(br 166
(br 95
(k 5 8 0x14649c2c5895abb1226496226e028591750ca79f5764dc89a6e26e4a7d2168f0715dd0deea5)
(k 7 12 0x42cf72ec85b0c46656a1a0c619561dd764047faecf7358c30fe809eeab0ab43d4a3796e7faed1313101359ee14a37d0e162166f1ee89add7642c7917685a25868f20285849b0d4a2273326e95a272912f4998630e5655c0430e6f0b44a845d884a272f14717808ff15f378593722489a6ea57b897ca497c04a5bdc859ff2b19222f5111f0980897a96164bc9f7bcdd869b))
(k 7 11 0x2c4bf106479173fd362167d193175fd44949361771742d7f091762c4bb42c61a84ee21693202499eeab26612e43c5e86bb5f845d764651725e5fca48985881284794de027b9f5362ec4a686771092bcf7899ac1ef135591361a844992942d868f09f23e2e7f8ad574897b885cdc9bbdd869b0939484dc5e0245c94a667d1298bd0d764dc94d0e164dc4dc945d95b437bafed2a5)))))
(br 128
(br 89
(br 139
(k 6 9 0x9b28a8ed2c44d0ba384da8d13336862273914735a5db43f89b42c66aed1e21e3e5fd5c19b435597615c4a9466b1567f26e9741)
(k 7 12 0x15d534cd23e5064e4247fa3aac8999a92a12b711987a26939133692b7e87f5684d9f4792841fe6e93a1e8966b0c11ec39587f2fd56264ab156b78fc7441caf2b935504cd157098f8c326c3ca12ab3f8cd425772324e2471f8e82b50e5f8a1ca59aaf5a92b2b266cdd8614a569625fd345797ecd49c569438ec7e130b))
(br 95
(k 7 12 0xbb26c47d4a60866d4e0e49d1f8eaac4ac294af2d63a849ad264d452bf57647460ad44f96949c25372f0579ad4a6091f1ac89a1307558a6c249115a27e0ecd08753cd6a55d8508d6a506b23d4a60913335098392c212894ca8d371723a22efd4754a11317a688fc758219aa53049bd36130b)
(br 142
(k 6 9 0x47cee3592b4785b284c91e4994da949788f4be869592f2bcf789d3495841d442ad6f4125ea0a6e3f23)
(br 166
(k 7 10 0x97c2e561acf783897a469ba7b0c64a528c826d0b61cac9288f8bd0ec626d19a7b342ec979ae0e3348bbdc3acbc8593741e2e32483a065e6b1ee18e5f434d85ba86bb0f78b8b7978cd3de469b1679bc2d1f0908f5b88315ea150c5da3e2e50e5f13)
(k 7 10 0x4dc5d0b05dcbd0b3b92f2871735895a16c34790b1573fc5c618b784cbd36a5084a95564249b2ed6e3dcbb0de6b618bb1865ba6e5e242ab1418f8b692cfe1e430cf28135a6c47aee2f0726e8f8bb2129b9788f0d63fa6e2e30cb717630cb74dcbc1ad8666c5e0e10647936cd0ab8f8bb478a7a3c7ba5f1f4dc264725)))))
(br 95
(br 140
(k 7 11 0x13655c5c4dbfc7f8609f283cee52931fe20f3b3fd262ccc115b0755ac48f9fe224ab28c938785889b44a563a21cb12aca356c2c47ea61e44f87d49c1e762131f859091334d612899f406344a05329b06f4c8a344b3420487389093e849536630d69f2ae871bd12a58b92b2775147dfebb)
(k 7 11 0x127558a149527291fa30415b4392be5560f9a9a25371f22e2d5fe266aea5a84c9429556ada19fabb17613e176a550e2e1f5437fc9536f70fa8483eaee2e27689a4c4fa2e9b11199a2eab50852aec6692d8995584a4eab5683dd299da4c3dd093366a15b1f93aac19b3b9aaec8f8558a14fcedee2c7172533b5da6e4b07))
(k 7 12 0xc943c2bd0f9d892cad86931095b855b36468bc7c4244ab36468baec425562dc47e122649166aad6226ccd2122cd9a7b226485135289197c7f66aac8989992f4ee4a612d59a4bc998ba29acd30a3d1f84adc978a4ca53344c92a932f47b0d762420de5b95729a2ad496a9a55c243592f4db0c2469d91148cea9f4d891a767f26d562ec6b25e9b6194b4bc4d9073b5bc95eead))))))
(br 123
(br 137
(br 98
(br 85
(k 7 14 0x2dd311252e8de3d56e8902d95f094e4f5aea9a92b04848579aca79ca944590641d4e0c629d345b4dc8c91923b69334e5ea112ad9290796c4491a4298a2a1f426d4257a364a49531a6925222890a592a855af915e1bc88a2d7f0b)
(br 93
(k 7 11 0x235f28713e3fd0e344893fc205a29b08937a965a5b2129883e88b46cee2a4c69a21268c2c5b94b173fe5a69123b695a12243a364a42448edb1796c449ca562baa5908b72945b8de52c2cff96bd496a0e8a9f206f3ea3c40a6e46bd)
(br 77
(k 7 12 0x1fd5a2b622564a511f3910745c453e5bcec4fe9a4ec54af4b493946d353f231314697a48d5a0b657a342dab64a1475709f2dd6e5a2462f5f252a845097a871f29188d4089f5296eba4852d445ea2b4bd0f94797e4b23523272a511a3e55a28c8d9ca02b7a6c5c5797e2bc9fce56e052cde128f43c2c90a4a96821da2a924aa6be55a5a44699e565a602ff)
(k 7 13 0x24a96c5c449f21eaa53e44fa24bf8b82b4d157d3456af6468b0d12b4f53e83ea9e652b4f5478ad3d5065f87a87d4495a68a1c4f9127a88756a3c449ea688449b444a7d5a8313ebf2d89f10e3442da253e5f0894fa3c2453ebf45857adc41a6e9f106ff35cec5f87aabe722bcff15e6f2fd5b0b))))
(br 104
(br 133
(k 7 9 0xaf176bf948ad294498af9194a7d90891a96ff0995d8959f526bf98d342ec5fcae9a17e9328c2fd272b126bb3e89b28c4d946a156c54224a124c2b4fe9b0debb9f89b24ca68c98aa0e6b578c92ed7f2d)
(br 91
(k 6 9 0xaf41a2ca6a5252e2e11b172974d7f93b1bc27e2e57a0d466b14624c4685f96a0d525748ba52f52532d4a95abb1ea214af4fd3ba69691fe8da593b13e57c5c9d8a14853146bfd063fcaf47e469b)
(k 7 10 0x1314a4499473b0a152c5c143574fc8c1ea892864a8a819cee46ce4ad98bfc52e2e9481be2e6b518919ff2b1fe91ab53628cc324d170ee8fc8c33bfd76a92762b446a9c7f917262ffa59ac202649dd4a1fe771fe6b56a2d8615a8730d2315b1724a7a95a80bfd3625b2323e9da1c969eac324d7743)))
(br 122
(br 133
(k 6 11 0x23e570905d916b1528c383850d164d9433f3fc8491637a3d132d08f2d3172ad4a0ab99d641d5433960853d343e91e509573944c7455d4b0d75350c54d354a4ce0f29)
(k 7 13 0x12913e9fb0c4492952c5c4058228512ff0a6a769fbfd17928a53fe5a06f5d8c34d956898e861c1e524ecff1365dc5c475361ff2d4a4d64b444c752950b0ef6a914b358830da1bd128f5d9564e4c111d3fe7294b0c2262eab5094b22f3f11e8b27ec34dadc45cff1fead1fea335845d29529292948950b0d162dcc30529bd872911f172fd762dcc327280bfc2957680c5d3743))
(br 95
(k 7 10 0x126bb0fa1f45da3b6944526454894f91117680a95438b92547c7ca92a12568094b5363b3150dfe9b11e1132d5187ca85562527d20f2d11e28cfaad12d4565656a86921a45394a770bb528969b25aa393b8ea8cbf8892447d51a0eab0c92449536864d0d9a51d152574d3e88f276536a6a38ea4e630b)
(k 7 11 0x222919235ba6c1c435add1648d36c306b5baac61a630b22e2d91630d760d622e7fd151622c8ba526b3fb0c91aed5a186264bd5353f2314a23caf51c5c5195a50891d3686ff4d86b2842457abb2469b23e23b3350aad6f01)))))
(br 133
(br 122
(br 131
(k 5 7 0xa730c4fd262fc9b2ae664ac2be5ac92eda214ec925e9fab58729)
(k 7 11 0x4d487cc4519871d2520a78ea4c56e76a398afc0e2d19493128e2e2b417d862eda329052ca55a5dc5d364d451cc52d07b24d36648b12957628d5b295fd0c2b50e15a87998af129579bc849a24da1d46193291371d49894ab51d0c9948a9204a10eaa6a263aa761cdc2b4958790f478489126f538528d12d8f6734cd3614f0f5588f0fa9b15ed11822167e0d24492f949f4304ea87a3c6ba6a9d272b))
(k 7 9 0x48e7e9797e57848d8b4d7fa6c29e6229c968fa8f84860a2a7d579fe22a7d1fe5794b4d13b52cb57e931a2246ad3455e29a9692b25ac968a4c4cc935f82b96aa156a6e6217f316692f15f451433114d9087d2b6529693717ca798b458707))
(br 97
(k 7 10 0x1092845794220aa19bc8c2ed4e1fcff4dd0c50d5a117a5977435393714aa1182bd1fe5e943234dc0454887cc4ab111a79ac8b850aa4898ed6d4e45d1d1174455a80d0c829018ea23374dbd42526f43d4e17aa1106ad4586f27c20d5b2f3590f2b49aa9d5625ead12f90c05362ec9b116558a4cbd764dab4405165db464707)
(br 93
(br 149
(k 7 11 0x156ad0ad8499a2f5fe24d37012464552613e43a471f4b445446cbd3654a4e1224c24e6291c7dfed10a1a24a58b9fe41d0511e41c5cff46883a0ad106f4494b171a21ec8353bfd5224c9f45c49bfd36f511f21e5fced4a0f6979cc439568309f9d92d13f1f2f4e64dc8e1251c8308941c5dea17aa714f230d2224a943c7b7aa0dfec5)
(k 7 11 0x29c9b15256936524f953bfc1f51e419632acee18c5b4dc241dd360b739a3ca707b46bfc2360a27e1216dfe9b8fb44213435e8c534462d8c314ad41bfc4f8b7518ee9b8fc0424aad276c55285347d0b7479ce92ad15a1a5525b93ed128a9692d2f66ac517a4fa6e12111a4ab59b07))
(k 6 8 0x14e730958494ea51093babcb1a6c3163e5391f4dc042f61226d9a4ec66a127326d5a20256a949b12a2b52d38c258b07)))))
(br 133
(br 95
(br 73
(k 7 12 0xa124444d01424d148a2489a32b52125a9a215b84c661e1a27125b1348871254668fd773b18244919878b5345761c5134894d80a1c2c4b53686d2c9332d50948af42ec2ed1313988472d4a6a568e964bb8c8911131d68883a9abd23f1d80a6431489cc50123ad14488ecc48eb45014c844a9c4b4d3332628ab469220e1f62731345f275)
(k 7 12 0x223073d41e52d439171312d3a85aa1e261924b4bd90a23073d45ec0423ac1b4a231399a6c4d94a3d84a9ee7643ca6c044650184ab43daed0e08c9ee7621e3ebb27621c7b8f91944e5a894cacc648995d8ea8098a40489ccc44d1f4c4ea5ea9c8ca0309b293323280c24ba04acee1219cbb4cc648fc044cc4d12a3))
(br 104
(br 137
(k 6 10 0x1262ecfa56c549092b296bb9884993659cfc3e9ea8b246af9cbf422c7a9429b24e7254ca59dd331d09dabe4214b21474bcce44e58331a583ca6c50a2e474d)
(k 7 11 0x1232864749991a6c98a328ea4c474ee53898a3a9b1fa2663a938f89383d2c0778fa0e53bf415e809ae0e53d352606ba6c1c2448da6a9d86080a4cc3a6c651522a203354ca9b234dcbc48ca6a9e5614a938f89908b618911f475265274d838469e4874ec5387980a656721))
(br 98
(k 6 10 0xa337c4c4d86f49c1c27e60bd692988f93f6420ea93182a3a68bb28c935ea9c5e8bb2b5362556653859a1cbd808a329c91a6cb314691cb63f09)
(br 122
(k 7 11 0x14ba194652e269b12e2561eb30ad8394b44d373322622483a268d569654e4528f251c04288b2153135da253615acd5984b53989a0ead14d968ad2a63a9b3a9072b4809464653989a6d7ac3272998a9227391871997913519394659a254a306ba4c4428d1344c744a9462ab2b47d9a1168930627393a845c4ca30cd4b9194e5829312e498a34093946b0d7aa7)
(br 128
(k 7 10 0x87264af10e4ca8454d3651c7c57a3e5ec7415ec328e26121458eec3838c32124caf451abc4ca85374d0af5699a2131f8e8a306d8fd74ad1232c498a46a38fc75322b461a848c95a30626a3142cda689b1366092ea31024cb0c9ca1e2d92e4fd1360a4d7aa72562256a47e125766a11f15e8f9f6bb3515791c75320f250879568794cc8491a8c5693950b369ab3)
(k 6 9 0x485315249d932bb3244c83ed244ccc4ea52d4e29c99136bd44576534995985e9334525e48d7b492428c86f3591966d3586ad))))))
(br 93
(br 137
(br 98
(k 7 10 0x29424d031915a46be416c6f20dfaa9111489113488d29a818c88d7c89b06f46a4cf54451255d2f534ad2f5533f0a68fa5191a939294d2f6422b4bd1274d8c9e45293e51919244529e4892989f29454d4c8d0f248a8cdf2d)
(k 7 11 0x3d4d127e98d94889a27aa24969eb1f17e569a31507951c042f55a47d334fd2d7a92f41c6768aa49fa3e2f50123ef556931262933d47cc7da2b71315f88b4b5ea4c4499ea8b68bf4222bf3d51629cd12ce7e34468a4cbd4b62a344abacc9c94d9fbd497a729faf60319))
(br 149
(br 98
(k 7 10 0x14a4fafc4892aa7136534bd53d4c539115f82f53f05484a7330b62f54f2317a0f24d0f2bd568870d27b54a0c4187d424d14d891222892957e931099691f44483cb57e464a91ea439e64211a790874aaa60ab3)
(br 128
(k 5 7 0x3d51f2f429d7a4d4a9d163e0f68329cb37ac642457a12fa5c7c90a96bd242a5bd6a69b)
(k 7 11 0x5ad36762ce5a88d4458ea62d52659c7c1a506446663f5262c7490939286911a934452b515991f56c1c136bf2cea206d5fd4454967494984850599cc439c1c414f72313243acc56d123f57e83966938fb444a82a26798a0d5210719186a956899a550503da359247d12cd53953079908af9d60b332a641e97514d844a34a90f296c7c12afd2a5622548d66d4566f5)))
(br 145
(k 7 10 0xa314ebd3446292f28d4f011a22352d40566628a4a9a9ac0429cc6c55ec1c1c5494688d5989b2544fb344da8c419364e57aad146b38088ca129513653cbc84a93051050b6b74187b59a8d8a0b74da552f1512354e3248d4d88d59c15a31f)
(br 153
(br 131
(k 6 9 0x9aaf43359252d5244454c15214dbd43ca0a4b48354883234a4c4441af56ead1353e95a494a5a0b1f4851ad125a3c9093e5054852ec51ea3d6d2889694466a0f649c258abf)
(k 7 10 0x12122a90a9d7b01054c842a6423242548da8aa60b5b53bd43160226c3cb15eabf20a669155e8b756882d44575124159241553317a884a2b0552c26e0a9724225e0a8d688f9424849a27aa429b0fa5395241612155097ca0d8a52409936cc6a284a5a9b11596946888ad84b157f1f))
(k 0 0 0x0)))))
(br 97
(br 128
(br 149
(k 7 10 0x35b44a7334244d6ad14ebd011240a969b1935a84a5a6c536322bc5e99aa72cca114250cee93ab4e208b2667956a8482a4289af41e60a29696774dd24508a10f2ad0f21ea963225c82ccc5694a538a53bd2ca594b3b9e536f5)
(k 7 10 0xfeb31425ea6c4da9c0b7419ad421ad4e1427a97b2f20e5097a41deb0517a7a8ad3cc8453d7a7aa8d373314e27298d2cb7464d614a59899569fc3d55ab70bd3d67319459394c4a127298d2c3d4ad9ca66791424657a52dea8b14d499424e5ea5eb053713))
(k 6 9 0x35af4152a8d24a18290744d49284d6d10cd153053d8a34d890aa49795b82a0f5112f8e88582a26c135bd41171356882c1c538af52cd63248ea4c56a3aa14d851e925d2966b45c4da315))
(br 89
(br 149
(br 128
(k 6 8 0x48449c14ad126cd24a4168a9a89b4669aa122e9a9213369a3160b490bf2c5328289a9c484b16c61331d2830593c7c6695a45c539ee3224a68a4d361e58af5)
(k 7 11 0x11912e53a32f52a44a99a3d8d116cbf1ea83a0d2641c26c4cbf4b26495abf20ecd44856c1c20c4bb25fa54bd5631f0bf0d23eac487276438792a64256c8fd8e0a7b4189526c8d24c9da9a84a0a7b17b4992a1e4af46d1c29e3225a9520a8d8493b416931f2c97b1ec9d95e7ad6c2133b3dc7d5ac5))
(k 6 9 0x649a31f21ec512a4c8588f65bd6d16415370111224e2a5888362857a768335864a2464c54c5247014d88e8d14661e16ed16487cd0d192bd5b15272988b791c051713))
(br 77
(br 98
(k 7 11 0x1f34b12b8c93f98a435b23251c0451a233329a5ed3f4cd554ae5a2467956c948aa3e808ad2bed23e46095e99cad1a18287519f4429193e55e22a99a7f4d489254cd2b54842a7d82a72660f2a12bd5a4fd4b4ce56085a6c6602d1)
(br 128
(k 7 11 0xb515e7a9431d182439f457942ad2322dc8f942ad3c834526b71325aa867e4e41f57a29cb549df45ea841e5a2b760835a848ca72bd13f908b72b4bd9cbd51753050cfd061a27527ea79185396b071266d0d1a6a9431926c1a59dca1912358c915e99132bd1123eb054ea3)
(k 7 10 0x1113445e91160afcaabd4305ea11a7ece51d688f91f2af3054e0d17ebe4ea0c98eb052d1fa8eb4427c538fac960bd5131f2426490624a99a8454d131d112c95f87d2b4264a92da431d03a902af53b25a315)))
(k 5 8 0x11f12d22dfabf0a7458d65bc045f94e1a4af1f44f97c448fabf9d84fa0c306669894f96d2cd6c5))))))))))
(br 121
(br 95
(br 104
(br 93
(br 127
(k 6 9 0x12e4cacc7e91d7d84bace7b1f13646425e328498d3a1193e9354ec1c974f91f23262d1c3091b9eced669309b2ce4a4ee3303)
(br 132
(k 6 9 0x7d0aec4cfa1de3a4ecec244ee4387d4b83ec4dee26648a760e9323a83a321434ebdd0792c0c2ac9b28d2a4943dd36a34e90744c62c95232d)
(br 137
(k 7 12 0x27e8745c20536f70ea648a723a98a24de16d023dd221bc4c9ec7b96cfa2cd3f12d9fc2c4ea5ac53f50f1f1ee122ab26e7e4b62e26ca3a6566690fd4a8554e88c8fe7ea547ea74fa0814ec2cfd489dc495314867e1f4c50fd3bc7eae3049d2cc9098b3fa393f13a62a449fa427d8383ec2c1f53e47d319fa6dee93)
(k 6 9 0x7dc5c22f2d2764a0917ccb49d3f52a3f54f1f20645e027d91729c7ea5e3e25ca72024b94f1f1f628cfb8f88181c5d371d))))
(br 81
(br 77
(k 7 11 0x2070125ca72064052e474204da4297a4ecc54f1f266b39132024e98a1ed1220464a6a892bc6d662328da16c326685c26073712511d9791d9bc0636465314a51f062d365e17b5b47e6b01ab8c12950147d3199c5c8489529d018f91f2773124a98a5ac58984ed4b2547e065153547d2528a204a596c4c4ea9a13a8196cc62ef7)
(br 97
(k 7 12 0x1013ec7d87740c8d937818a5ab66b8bc04fba89fc538ada67174dca74ec6480bf429c891fd373dcee3f47caf452e272d8b82265f014de070b03da4453a6e3dd1789992859883ea75f213781a5a8f2064965a91528968a581c9496c4d12c5)
(br 82
(k 7 10 0x21f1f3dc4ed1f8ec047ba3e4ee0240cf71178ec0481a031fa89fc8e880a27574dc8ec7d264cd1f0d7574ec644b487a5a77a390311b498fe779b881d351d1123fac689cb62e7bc2c8991f1ef131099b9ef25ae88f9ef3b1138fa061f244bde77254e84de333b44e9a464fb44d1f21681cdc89c5c89bde5ac5)
(k 7 9 0x47d0129e24d130b1263e4a3c3dfa8587c99d176293b315ee25b1725af72368789ec7df2fd22ec548c4c7d8fa22f013ec7d3f89d406323ed131f689a461617b0f1358c8a39ef45899f44987b98a458b09))))
(br 75
(br 77
(k 6 10 0x10940c819fe848a58c9f7331335ea9c7f881c74ff4e87fcf54f1f17a40cff45cd64ecbd40d1e2149d2f56645d3f7d89fbee3f0122e7fa1223e024f63ef7)
(br 126
(k 4 6 0x11f1270112b53a02c311b5389aa7a98c6e3eff)
(k 7 11 0x1214b47b11d7fc7c424ff9989347e06424ff7bcacfb11d424c3ad9039d9f621e8bcc447e031d2022d5f70930ea27f07fcce123fd097b87d2769d0bd848f733186f78391d292ff8f9174751f21247e672b23b3b80899a369318684a744267f017dcd45352d4754a849fe14d23693529b461af602071266839da94294871ce670911b8fbfcada8e99b0d3a47439c248dbfc4ad1b5091b5eb0d4f19)))
(br 90
(br 123
(k 6 9 0x10b10b499f4498f63ec24499093dbfc3e929a68419274392a6aa522692892c0c84a26932f496424a2c051313b4491e24d03a194325b484a5824fd1b44c4e7a9b)
(k 7 12 0x27e8bc74929f7090a514a7f5987fcf44490947c3daccff370ff174d8ff213374988f93e9b1fc8f9cd4f1b23a52841a96162f53a13e7b53c3c103093fc874e88cbfd2609321d3b1923a43c2d4a23eff0809fc8ea249d52c5c90a32849fe3fa1d3703))
(br 96
(k 7 11 0x4c51d14b1f1564dc5c8f8a5a3a2e47d4e2ac5594f090895994e8ba6c47d372acee8ba94ff1b04caccab3e87b0feb32ad0e2744ec754b0f22e8491f7f89bc649998b2d0ef1d52c0c848937f86d2151f1139ea85362527d21294d343e88da4d1f4ecd54af7)
(br 123
(k 6 9 0x25a9293b9a881c952d6288192e16a513b4944ed1b3fcd498a270b52a4c4f9173584fb163685b0c2850998903205122044b2273d22684da5f226a96a4b0926a96902f91034ed355352d25a254a9b)
(br 129
(k 7 9 0x3fcab13661a133f25692a6e84be422e9b8492547dfe0ff17216564ff3761acca791f2790953cfe1664193737339014644dc950e4ed371fe1ad3b94c949dc051f3ba94398fe4658618a910d649557331fe1307)
(k 7 12 0x47d0b24a7dc2507131b4c5c2f53e44d562943f50147d3f375988510b371425e90b4f14a894d84d632771ff1f1574729c7e93717398899dd1f0fd89d1ca707ca853661861a2489be50959cdc212bd809f7173fc6c16e765e84c58a859f64951e53a84859f6bd6191f186528a58f8a530e16670fb529867f598c32264a4bb5707f61922bd23a89c7d570f))))))))
(br 140
(br 87
(br 139
(k 7 13 0x2f69612b294bd35abc045e902b128a5992a4bd2d4d57a2cc9b40b142acabcae0217aab589354b52b2ad8b4715155e3a16660902c5156b1a2c7c3e50639a96146814da9c9a84b535a5c742f58a58d14ba16641946815a8256534514687cd69f0b26a2049512ac10c24eaaeb325af9a783e53a811f23f5821847d52a54e6bb)
(br 89
(k 7 10 0x18492cf44851b4ae8e9d1478488192b1455e764d521a3aec12e8e53e160954968f356287d425254994f28f255dc3c909fa24d2a8084ab149d26a4e8874aa669e4f41073d40a756b1f28a909358493b928ad1f56a48420676b54e89da8f25628ff26b092761a44e9c47d24261a3c957707)
(k 7 11 0x7fcb4fd29c9728a7f93d5394792c1c4994e4b94511fabc748fcb453bf5832b23e47cff6091f4b85a9773b83c0c0814be136723f2b256a78a83ead485b0d09256ff2070f14e5ac7d2e30d092d4878715acd45389d6187d5ac849da3f0383af45a91b16b578993507d49a16b530c274bb9ad3c51e5253e6a97a9e1e21625a89a65255dd1d2f16b3b838992d63ef9)))
(br 93
(br 129
(k 6 8 0x1866629a9d5ac1c3b84ba6e3e0ef4f26a4092a9b8bc7459c879981f49d4d88143cce0f09059cf69e4f63eff)
(br 139
(k 6 8 0x1f4a54244e89d4d94526a7ed5d338e9357fc7c4384aa5d330eb574d9252ae4abe54a1d51f071598da3144d1c502a5d45ff2d)
(k 7 11 0x6d16a929f43ed4a5a9a51f11f3ea5a9dbfc8ea127fa0e24e1e3fc8aa0f3b07152c3e3e4eca79f65ac7c42484ad67623eb58dbfc2d4a5274e23ec9dc252a92c3d673520e41d3212a9929c87ced4a41e2629c83c942d63e495269f096d1e4a5aacdff211573b9261262665b071322754f1f4d892cec92ab4fd20ea7a4a7dcb54af9)))
(br 81
(br 139
(k 7 11 0x55c29f032f6166288197b0139c247dbfc4292e13a96d1df204ea06b75740c6288185cb512c30ad409030ad35d5c99aaf1f1028789f0b448f94cd1f296a7c0c35d5d3a254c11fa4e8771a65a8962a94a78a72035b1fe98c7eae2544b512225824ea044250298af6669b)
(br 129
(k 5 8 0x13330c9dbfc25d367fc7c80a16628c529a4d94b0b8487c94ac51025ec2d8647dff37)
(k 7 12 0xc326f0913b8abfc46e165a8c584a3e2248db15feb310930cee136a7314792748a9014bc26ce1863ec541f68952c7c2754a61c042754a618a560b153e11b84c2c4dc7c8591f2168fa248fb154b0f101274c59da36ff59cd41315ea9d360f2930fa9d52880a629ba1ebd6191f276a5c04a714e9b7fc849b844c7ca3a3efb1122253a56a5b3b528539f4abcbc42d6a53cde2614e858bd62cdd86f9)))
(br 75
(br 129
(k 6 8 0x2d53323e28699a6e2f1d16a2d63eff13b358b14d91b4ac83cee0259c4dc5e170912b8089b9985ecde16c3)
(k 7 12 0x4247c9ec528bd8484dd42bd61c2c47d3a49963538c38b85eb0df2fb11f5a8fb14e9b988a72564d566b5256167479abedfe4dcb310f59cd52b84880a7cb32021f4a153af5871b1864d90929445d6229d4a9b4a8429270913a0a11f4c27dcd52149a94c34f88b9cc212b1274a740a6c3e88ec0440a74a750b0d7b33))
(br 96
(k 6 9 0x53bfc4aa127fcacf909d3154a598ab8b8499f4a57cc3c1acb59ba0e137178e8a6cdd0b0559cc9b8b92d83cce1223a9ac7dff03)
(br 90
(k 7 11 0x14ebd095a6b1514d95a6aa53e6ae23e3f542a53e66e9f17a296168facc3da6a30d7a2848959850a948597ac37c84993550a7c8aaf461be4e70f13a6194d849331070b212294f94ea6e2e2744eb0ca6a2f0923eff4384cd3b3b09b99c260f03)
(k 7 12 0x7fa7c849ff2b1ff213e426ec34f91f598b31864daf6561fe52a7c8face4244c9b30df26721229d862669ba3e5b12653bed3e47c1f71f52986675987d24aff24aa517ac3908ab9267d14e4fa9e7da944391e5397ac37c9292629aa8eab0e6bd8bc3c42e127f84d9064f21c672162129322ea7c2e9a775290930d170c39b99c87a768485b7f9dd6626ec37c8c320226c6199c260f03)))))))
(br 128
(br 129
(br 132
(k 7 12 0x92a3c5292e4960e6b26eb305ed4444b362e25d1715195bde3a1ac47bdca888fa689daa92a36c1c9da6eb392a6c20e5293b5513a5eace2e41c9bace4b3502b46d48d1499c75358bc2c9a87ba94b306d1fc914ec1e4ac5)
(k 7 10 0x12109d83c94839071176291785ab425e3e47d4f8bbf68aaf2161dd4a2cf0b4b862c6d0b9b91b7b8fd42d3714b4f8b89b83b0c9292125264c94b6947174d96747c2d6533708fd165317858167599bc6d212531f0b3254c929aa2a9653177eb344c8a5618c33b89aad4c34b851a649712b42d32778f89fa5e99a246089b9f94a991fa42d4b298b879224991833511e12e60cf5428fa6def1d))
(br 94
(br 132
(k 6 9 0x13146c42c0caa398a6d03171021024d4d847a7e9162c5455c8abdca8c5c59cfd364fe171d0c34b89b5188f2cd5e3dc972d447966af22a15f0b26e2ea340862ced2335)
(k 7 11 0xf730c26d02a314618aa38d8c37ba448d9ee46dfacd06196b154089dc5522af0fb25cb38d8cd30cff908c33fc338ff8da8e624cc7b95f179a89b3345192e57a9c46d4627f1f46d2efb1318d8fd4d642c3ac9a45184ee7e7f25cf728d2246cf722e7ba8d3622a90a2ea30ff1b1159abdd863f44d4f73f26b0711fa89359dc54ac9022b32b4d4acc851d49acd5e99))
(br 89
(br 87
(k 6 10 0x242a5c1c8487f92cfc92a3690864c963e28b2947d254841ee4a7f83dec486768d9254860e19b252663f650a1428a5274e2214714c90b1fd02b5)
(k 7 10 0x9b1371f1facd2d44d94a30484ad66e262a18b9fc858b54253610940a6c5ac2cfb6690b1861e5fe4250264a6c6189366bf6369708496b498d815eae9b315fe294cd26e9b18a2649aad537578f8cd0ffa4c6c3fe6a2958a0df3126b1f4dd5e2ea322e33489a1292a4e7e4d52124a2da9ac94d3079d87f95a7ea1c4e899519f69b29222e5ad5e6a2b51d9f8992d676a52929da822d557137419fb363ebb))
(br 79
(k 7 9 0x11d4f49ea2ec1334284b53367af72ec244da27612c526e8f92e19a61cbd1f9088e99a6f2962efd13a7e877214a18e91526250c747d9331fac89ec548ba3efda484b9466d1463de771d1462eca39da761335)
(br 74
(k 7 9 0x29c994fc9e9313fd3a1ee998ecd4838bb2bd3253c2c47ce6fd11d335fa274fd628a526c84a744253ac57b8fb1fa4da9d2e23b352130b31453932fd57cac47c66abc4fe3e57c7616192a32758a3fc84a751d9a91d156cd03368f294d582af06695f459487f073539a489a4a95fb17)
(k 7 10 0x136970f74da8c6289d3353628c25d469b50d5c28e9a14abb216a3568519429b66d244b84dc54a51369d51889cfc294f2ad4749291d3fea29d2669fb3576314a314a62aec4749d51a6def1f23e274a34d91d8598a19284a766aaf))))))
(br 125
(br 139
(k 7 10 0x23ecd23e2247f8a8a112a9b2ce17310fe2272d526164b4ff17a96b0d8aa3050c744d8ff319481aca74d8ff318a892bfd8b1b0a39285b1fca398827617315ec3c8995166866cd53109d4d9258984d9324e9132566cfe3e26485a4a8919a85ab40ff5b40848d25fec52627fa4a4d50b66a54b19362630b66be65abb)
(br 124
(k 7 12 0x52d251509b2566266c7ca304498b3f8984b613258388593642d233f1222566a42e5acd02d96a879fc4e3ebb2524258a12562c4e3f1b1359e8276a27f0499c4954e94351d762854e2742752acd8fcd449942274cd8fc2e622db2908794c4c94b0c9789d9ac258b0f)
(br 94
(k 6 8 0x3f4c516aa72628489d314a79ac3c4a98a4254e42d1522ac5a4a8c43d4e22a5f29c8ad25425689b3f50b4252a97)
(k 7 10 0x9b314fd1367ea1647e6626cfd8da5c629fa4b8bb23f0f0958fa5c5d91f87a9c8a90987892c2577079aa7c3168e46d76334293159a90b335139faec3fccda3c6e3e0a1a4c5484987291294b449c967e3fc43a929ab363ebb8392905da1e167ecc462c945084e8fea1314e24a466c7d2a296931434719b1f92cd61eb3))))
(br 131
(br 98
(k 7 12 0xbd3e513425570f09b959095e91f23e50c95f2f70999224ecff2584c0c1f2ab878f97ba06c122e1095293b3522e95c4c9a903255984967b2907f96c252a25a8ad649aa5b095e852e4a49626849fd0f12a5ed15f2af12d8484e94a692be4a0af4ee4ab39a87f1851f12a40abe2e14a4ec9452c7c84a4c8b94b5164aaf7c89dc944cd3b92c2606bb)
(br 158
(br 133
(k 5 8 0xa730c3357647d2b14f21578cd99a54142c34b89689790b0dee29cb530d5ebd0a5abd6a2bd86b3)
(k 7 12 0x2bc57976b32564ad5ebd09594c8466c0c25cf761be45e91f4fdf233425576af5992f4ec40b36067f0bb2d5214cc99c959a4c58627caf2edff3518613f3faf66623e90a5447d2a1fd67255783eabca119a9b93a2bdf244d3190a5466a7c9091350af5ee16a28b3f92acc3e9354ac84539135164af95d9212766188166c96069b))
(br 48
(k 7 12 0x6695f2515e66a5461a4a9899aa124245c94a130317721568bb176950b35d942f92f66212e7b9773113b3fd3a0b349ced035d9036693b57c966a7119a25a84c5c57c855a2ecaf20614a4aaed66cd92850be4bd176b3989fc2cd5e45c4aca45d8952cd5f21568bd186973dc3e92a2553349aee630b)
(br 37
(br 133
(k 5 7 0x618c32cd5ea105aacd175d9294848b9874957ab48b8a12f5862429329d175d9ef31)
(k 7 11 0x425312848f90945e62f92124264b030b32f529578ad4c5ee4a5214c5764245dc5d033fd0c50a2a45e3e0a14089d5992b2557836c9498a4a952f5ee4948913b92acc92be447d2512d8fc5eda955d8a127e4a68a3de761763fa046da8c96069b13b87892a555e4949381898a862a495317b89dc9449527315d85ecc44c4af4ed3a276bb12af766c9466a86d335))
(k 7 11 0x15ea70af55a74f72ec8b925819f217b319a9fc2ec7ba84bd988bb284213334e8cd7b86b5dc0c4a966af92a6c5e9ee5d8aac855f0b24284a6a13695334bd9893312e57c2c66ca49d9fe27529668bd336633517b15508f72bcbb19a2a294c0e12455214a55e7f568b340c5a84aabca14e8f7102af2859a9b038abc98a76a14e84ee0657aec4ed42f766cd64b69)))))
(br 137
(br 98
(br 139
(k 5 7 0x4242be4a224a52be5af724a7e95e1d430a065abb1298495b9692514b2d7b9251667cca696a3)
(br 124
(k 7 11 0xa126e539fc538a13390930cb70f27a2866213652c7c31a864af714e2aca52848494e93879eec114a3dd0929cd22128749aec505291023ecf53a4f52a4ad1f4a4618fb3d439254ac87ace8e4ad4e1022948131c94a2883abcadeeaf2126191f3e87da394e274c146d099b89dc953127deea3)
(k 6 8 0x182af09dc25254abdc339825d95e95855e8eaf2aea3aeca38a3c266ea3a4acc4fd157b8f726e539eea3a48af26ea343c8abde12bd)))
(br 126
(k 6 7 0x75224968b315ef9908af25a8aa8e92a11122bd214a890d5c8dcdd6615e5dcbc4c8bb2bd4f1f7ccf4348bb1769f4c8a32ec8f8a750a75f22cc5d91b53be51331)
(br 133
(k 7 10 0xa4a5a4b5219fc5c4c5f2142205132d8ba8c16b3f485661318496b3f2431f7c949293312972d8baec2524f642f90f649946bd5689094b485f23e4fb3d2121f3293ed252a4745ec545ea2f2d27b215090951c53c844255d49851d14ee50be45194296c5e62f7)
(br 77
(k 7 11 0x254a745c47e6e1f25ecc45ecf54f1b23e3e54e8ba8c16b3f29df28baec3e65228e5a3e460857d03217ca567a13e7ccec24df28f0a54fe2e28c4ecf5f31f22f43928a316928d024fc940a34cc557a0fb217ccf542224a10896085b5da7c4e851a66420cd448ea2ad3a5b2b6a38ba544fe7a274d23349d4989d50be662f7)
(k 7 10 0x484f924227ac10879ea75f25b1155e84868e5b598ab8babc45cb6242bd19a5abe4f6f705694a777c82055a9329443a5566294af47e2e0a726294c25253bbe42428787acc7b9294847bc963e57c5ce2bb)))))
(k 7 10 0xfd3e54f1b1f2f71668b9f2bb0c9599f25ea8c948f98a8f9928b345c8790f3f57645d46f998a942ce0a7c8f98a851859a8e2af99288aaf42054a949931724a17655d25298bc0c94a82928a54d452b245295b298bace8aaf2362cd5e176b39e91740cbd0f21f512b35191717645d46b324a59c0d92ff)))))))
(br 97
(br 104
(br 123
(k 7 16 0x98c1497c265a5086f4de069b1064251b379fe28c9d50a9c5395a6094f818c545d2112e60a9d7b010a36089b1fca7a7ebb569214a5255484c54a4a5215486b08d11a549bebe7fcc4c553d343e54f3d428a728cc128e548a74ec954206fa6c857a062a6d7654cfc519525341def290d7d1728662cfd4a7f0549363598b4d52a7e5b130f62b4bd2a5161064b4dea926a97a9e160a7a18fa9743d7707)
(br 127
(k 6 8 0x12b26c8f243070892952e0fec125d7b0117a466062f53e214a154b146092b4b91b898a5c9cd6a70fb41c83a3c9710735a9d7abb)
(br 131
(k 6 8 0xa12f5031355e90f4cd8a266bd80a7c2ae1ea724220e664154e167032f6029713f4851a5685692e4f9de5a23e0621ea721e82a3c43d219aa7d7abb)
(k 7 9 0x4bc5da345d946ad122fd0fe235464b8977ea144b90b51a849083faee261fc8d12f351014ba0546bd18a99a024ac7daec599f6c505d5ec066a29c51b150152a7c28489af58a5d8bb3ed2e46c46a7b0b09d4f6262750e44d46a11461667c9833d89af54f0f))))
(br 98
(br 87
(br 131
(k 6 9 0x45a6a81a449a87b94e8110b45aa68a117354ad03489bc468f911abd2a68aab1ee559251f3290717b8f243cd5770f)
(k 7 10 0x438fd4787e9e50b41caca390f8590eb316643df251a9c2f54e24f152965649c8741567011ee5e893af52b8a83de9a4f82dce4418b71940c5c7baa54a43c45a164f4b6116650b6ada488b116fd95c9ca594b458b71759822e8f2945c2b440cf64af723222c870de2d9fd5a1ed4e43cab47c9df313))
(br 123
(k 6 11 0x50c5c29e2abd26f03051c9414aa9204fe4fcb62e28c9d4f451a85f214f151162f9364fcb57b1309b24a774d5524245493f355e822d3f27495f215248c960707)
(br 127
(k 6 9 0xfeb310f8caf50313649d0335a0a899134154ea91134fa0622683a3c40a9d7abb03bbed3e2147da7e2e44c899f7155e8a5cde06a3)
(k 7 10 0x7d8bd899fc5eaec5497a3e54264a8c808bb7da26143013ec808bb7dcbc225f6a39a903285132264b5f6a352a7c3e4a12f6267d8274a37ca84898215f3193ed46bd53c3c548fb8792d09bccd0f50835ccd3ebd4589143c4f4d69f8189f11a0f30f4793ebd25e4fc0d7707))))
(br 125
(k 7 9 0x43ccd44a5c879fe7f0bb839fe202a322e83aed7aad07c97b0f28d1e4053e1673d21e9d07928ccd7fc0498a4e2f4b387c2d2ea10a3af8c11faa9978a37f89eb04a34287325c43c3c878818b88ca7b0f7ca8d4212f5d9ac84a2a4be324566a4661e3fc405194ccd45095a80a32818ba8d7aa7)
(br 128
(br 89
(k 6 9 0x25c2963681a7c4793e16a49d9a8f0cd35a7e070711b3f890a571b4bbfc1fcf29082dd2e262b52b6689ec6d2b7f92b2430b838cd10b909fa7908d43a9c14a770f2ad899fe4eaf)
(k 7 12 0xff1469f09b98a42f71fe45dee49cb54fa841437ba4f130ee22cbb23907079088f07bd0cee4191ea541e2eaf0a57b87b89d35a7c22d093593a49d9a5da3c5d8deaf83c0c2edfe839ee11f151230757af44b89728d4229485a967ba0c975787ea853e20eaf25cc10fe60907103175d9ac164a14e8815d9432852e0fb3560bdc37921898f726ac19b94b4dc978ba8d7aa7))
(k 7 11 0x82a5c8193e4fd0f079389bd1519b474b892cad5e9d019305335133f4b91957c2c14287c152e24e90c2d5ea709f5089d42d162328f8192110b56e92a913f549f22a53ea12f49089b2d66b92c0dee11947c0c2646d2448c9e51ebd5d92b14345bdc1ce56a708b2ccde4a5194552d17a54d149e91629e8aacc85070b2863e52187aed5ead)))))
(br 104
(br 127
(br 125
(k 5 8 0x97c651d0b3a3448a766a9e8978ec7c9aa624660e41d17479192333d2552ebd)
(br 143
(br 158
(k 5 6 0x25d131eea713e1ac9b4b8f753c8c5385e95b4929d2eb3)
(k 7 12 0x2a2a2bdc3d8dea713a7e87d2457a9f0de2da1c2766a13b218c919415217ea5c2b73514e4abf6721fa9727592484871faa2a563261025cce7bd7e422c69dc86321828392e8ccbc4b9822d49191bdc4b967219a89191e6721c44c9591a9c4aa5dfa4c54515341544448d221c9f23ca75484bced67498287b9546909d4845b7bcc41a5ee4f86953c8c90c1c43ace4a8d))
(k 7 9 0x45c8ba3287043c0e4af709591ab62353d25632a709d8c9234fd3b8089da1d018292310f2512e5384ba1f3b43c667ab30b3438f716687498989ee9f27a27a98a2cd2a75ec4c4694b4392e2b48ca2690a3490a5d2648d310358a731c2647350d29ac84a5913a287d90c657b07)))
(br 137
(k 7 11 0x1fb1f1f41317ec7d02870bd809314fc3eacc7ebe63e1dc7d23e5ea5a9b91c5c486030713648a0e48d7a1f26f13b230fd43e6260a1c8da463ea7098a4a9ea9a91379235e8989bc91d153d0c913d7ca34ee918f84d8bf3f0779f9bc2d8f937c7c2a53f8f88d2a4ef0f438772466b0ee7d2a45e9254b53147cb61126096e469b12d4d83e937235eb153ef7)
(br 132
(k 7 12 0x5ec0456840a5d231024a9cd7aa717b0f081a6ca7a2a5225c4baf66a14e47d0e46234ad2069d06f97a4653c81a3c9f44a6c91a9e4af721e3dc95478953f83bcec80af53e1019aa7c8197a25c9f96a542d57a4f94e4bcbc4793e0ee3497a8f27e4687bdd222b43ba7c9d9261fe5a9511e4fa1ef739843cef3b25e2b4ab92a4c2ae4b0323252cab92cb50f07)
(k 7 11 0x12155cde8dbf437c2c16c64a5e6659c55306ae9fc144b4bd47df27dc5c53d2d378d22d92682a160919294e6f25c504919292a5b10e908992dc163ef70fb4d848cf20713ca552f1f12efb87827428cdec14dc7d4f1d))))
(br 98
(br 127
(br 129
(k 4 5 0x22eb30c91ee6f4d9671f)
(br 139
(k 6 10 0x2cd070a8d2d0efb0871d4d3130b67e891a6c1bc87b1acd46899155142da3c9b7bc7c4647bc7d0724a96c4d1aaf12222af78f92d899f6263133ed5284847a0632bd)
(k 7 11 0x8942440c6483abc5b11f44cde5391510f2513b3510f2d7daa40fe57c960e12d37c4c37a1f2525afb438af0a3c951f3789ea5b477da1c4f63ea7a49194250f0fb29e3ea32923eca78ccf66ab32267d8ce44d1f7b87da13358388ca3c5364659a0454cd54ebd)))
(br 87
(br 137
(k 7 10 0x14eb322a2b49b4f646f70495668787884cb454c960f3f0469bd4e12a8b2325691e8729e1e117154e53d04da068b257b90927b2308da2ca407b40a368b2583be48ca4a96919167291028492322c2d8deb3949298cd143247ca0e81a29232509bae95a40cb51b17)
(br 131
(k 7 10 0x1230e24ac3c948879aa067d0f9a590348c9460902204878c8817c9032f49192a80a2c8188d7cc95173c8f92f443aa49555d1492a2a52c8724695968872ac4695a5e9e68a24a8bd2c516069ac8d2217af94945b4bda3cd61f09)
(k 7 10 0xb31f2a71365994e59c91c24879fb4f4ac5ca782b68ab3438a548d0953d2a23691af5030a726cada2c5def011ee51c8717af73e92517a81cbc3ba4a950ee43d668717a81bdc59a9c978c14e4c97bc5e8b1f)))
(br 123
(k 7 10 0x2470715228df31f0549f281c960e26c2a4f9929dc1b50f7ca9e3ea52065e9032f45e92581a450f83c243481bd1226e4652c9447881116a548d372d8b88f2829e837cfc4fa8e4b1f7c92311528b099184fcde9b96a3c1bd224da7d7b13)
(k 7 11 0x47cfb0bd7dc25130f98f9014da1208d3f52d4dc7c2a536bd89c5c246124242062f135e8b33e446aba7ea545ea2e325f29b040a369b0fd2748d34a95f218345183398bc4e3ea714e27c5ea9e46464f91f28d1f2a7529353e49a9f22753f3b166548914a93f2d12a1ac954fc0c254f2bd84884be51709fc95097ca4c8b93e53af62707))))
(br 125
(br 83
(k 7 10 0x89d7c84c1c89a132f0a34f5fe8988c88744aa4b30ffb1a363fd3a959a89b272ff1829cc4c7f89b3044dce52b638b897a7a9d237137cc7c8b933267318f91d9792f43e1252c8dc7d0f8981f4ada293d999ac26e0256846d664ecd5178ca8c9a94b43d458ca55febd)
(k 7 11 0xa54b48ea271f0b14daf44650e21e3e12a975ec3c4d892cfd0f43896a1c5ea561223f3523e5ecc4254ff2d1358fc959b07092cfe0e17b3f43e2e45d3e1498cac423735a39359fcf44fe022266acd4b93f20e4d4a94668e9326a524a94d49e8bf19a3c7d0eff23e5e91f19b250e6a90cd8fc5c4949521c96b363e42526f908f84af60e4b443aa5170a914b96c662e4baf5fead))
(br 128
(br 89
(br 127
(k 6 11 0x6f25c9c9394f44a9464da0f355e87f4855f2312f3b1199091947d239a8a8cc53909f2be47358bd5c8990e4b9314952125e0f3f)
(k 7 11 0xde929dc8704692b45a0a5c52a262555ea71138f88fa6c48e3e233235ec4d3e2332514b3bcd4a1840a36968484094a776685b1326f89ce447cad6689b2af192b4fd89c8d5f1723e0c99fc4d09125a590391b351e24b3b17a4393b528bd66d2c4ed4a4ed9a55d37234f84567f0922ecd4b89493f52e4a49642470814d68a90a5c55cfe90c8d5f07))
(br 83
(br 94
(k 6 10 0x3dc919831f20e28c4097e3f311eeaf2464860e287217b84e69b238bc4c4a83fc8cc151a2653535839ef0912a41c359164d84a9473531c8c8b93148ece6f23e974092114690cd532ff)
(k 7 9 0x1213dc6495752d4a2343fab6122bef789c5c2ac971dc9f9088728c4e98313136f711db191d7b93a95216a8936304f78e923899de2f1f2968392e918f741d1614b4389b11a4e95b437ba04236460931f103434ba562eaf))
(k 7 10 0x2470329e0ef238988ca52a548e3e48d1f1708f1368cc7e2e25d7aff0bd40cbe40d178f91f3b85ec7c57894c5d258f9dc8f4688b2f4479435797a11a994a63f17121a19454763f034dbdc3f92e1fe998f8ee4955e47c4ba46af8b8af252cd11e23c7725481a288f1ac52a467712e6311e81a6c260615e4ba64204318d691a6c257b07)))
(br 86
(br 87
(k 7 11 0x4a51f28a43c64414f754c944fe8aa0a4b212322134911e1fd67179683faccf922e2394559aa64a1f4a72cca29fe4790d2c45c46d268a40c9ebe44684718d523cd24fe2a48bd0d22117a2a7b4327b1990c8c3ca067c90948686469210ef2924281c95523e5218cc3c848a717c634c8f227af9287213892122e84a469221c849e63297)
(br 129
(k 5 7 0x25c48d1e24655cb5253fb340d72f4b8fe4cc99c64a6c8c43a5455abe979495355191c951f09)
(k 7 11 0x2cc4b96a53be44bc5c8b96629df2a50979087318c878bbfc8b8975992d0ff3d7cb3416a8725c4bd256621c979082ac974ccc443d1f1311f097ca4c25cfa44c468f3252a67e29e42244a5334a77c8a525b131564bb362e21ea93e43e5223e53f3fcb44b9ee488ff49849dc4c879a4a3212f197f9192928cd14538ff1584854a168f25d223dd2112153c8c48a5d36bd)))
(br 146
(k 6 9 0x1f4a53342a4feaf0549a67e26c369a4cd4789340d3e484cd132455534b5791c26ca53b83688da2a3cd21024693ecd81854d2c4a831a551b4557c8c8fa061f464a345d0a9a29e48ca543cb355f0f)
(br 74
(k 7 11 0x66a13351172d48428a8d578972bd9b2912e548fe25d0f2251a8587fa5d0f8f89394cc4529fe43d5e84851d5e8f91294a34bda286d96c643fe322bccd3fe4225a7f4850fa089f2bca5903919fc57c3e9f3d)
(k 7 10 0x87a1c7d23e9aa46ff3348289743d0e0fe8d27e471f30f8990912f17669492f42f549a293d90c8c8299a266429714e236270f3ecc47f95e1e5210afa58992d52e4261e8738857c8487a1d4e13e57d2c5e9294f55f2325290c3e2719))))))))))
(br 123
(br 95
(br 133
(br 122
(br 104
(k 6 9 0x3052722f3508bc3c9eb254629c952657642430d4e994ecc424d2224451a657628c51a95932d14620ca71c5264fd365b8a3648931ec990f6838da9126283a757729)
(k 7 11 0xc32dc28586970b7489322649164cc42acbb26ca64b51d4a6262dd43418c126a94a9452a533151a5444c9ad0e12192973069220c52b0c4254aa398a042873549e122ec4c97664a5ca5968a1ab49b82dcda91a1a5c1925d9226d15a95a1a96520e22ac8b28d2a266a31328f41d3e3b030a39e62225c48cd448c9e1206192c9ba4c81a67614ba663a2dc3e96e95126710934ba0ead27e5bc7652bd))
(br 104
(br 149
(k 7 10 0x8f1ec3fe068b0a4ad4f61ee260812969a571be069b2065a94e50c7b4d94a1bc629367b57a0c5a8425769d2d4fa1154b626a129d220435a9ec5aa3d3616d9aaba96cec94d341b4714ea654a1ff4316a8f13d938b53062a1ed07909f55e93)
(k 7 9 0x324af22a94a621f64e912ec649264195e4b53145b0c4989897d462ed3625a64a4d4a176932529692d4aa8e121929328d86fb14d988146993dcf64209990a628b8a87729a9329a49ca44a895498af4cc842552622e9128d02565332d5d84e8915195f3d13a529075793151cb59313))
(br 125
(k 6 9 0xa53349b26244c98a8e762ecc328e5a12d48a8c96c4c96b0e931708a8938ea644d91348987299e895a5a9ac258a09330d138a8a3628a34aa4692bd)
(br 131
(k 7 11 0x9326caf14262898a4ca11267d0deaf56c4c629422455ac322627aa4c85262444893696cae669522644d262bc57922935385087d2b527315a86d18a5093c5aa424f54d48899a3a2d86f9113959560fb2b226910993e54957ab52612e44d1662d1ca4ab586bd)
(br 94
(k 5 6 0x28ef91618a92b245f2a125642522c51153e52625284c546294248be546ad)
(k 7 13 0x4ed3d4a51d21254d332d14949dac264c9b0a924b67e2be2a287155083dd34ab156793258a14269156c914299988a50bb4ccc52b2124294a62524c54c69a13a44943318e8ad10252a845269ac50b7449924a881a6cc65b1707d90823e5650c5456ca6924858a4ac56ca44455a62891508a12bca3a8cfb219e8a14ec50d143b87d212ad49d3662f9))))))
(br 97
(br 125
(br 139
(k 7 12 0xbd0e65ea9c5ba7c48a6c29c2264a96a62b7409a27f0da52880a6cb744b345253e27d014dad429dea344be20496b4462af62a265290fe42b254a4944f93564d24a7c0c92c442b69e56e8f2d44a8c9a8f58e88125268adcea1c522262938899ad253e2065ecd60297)
(k 6 9 0x92c3d271331b24a13f929b6521132553c5b94f52c4c808a6a264b278ec0c49e3a28c38a447aa029794af45092287a0208564a1e6340d4626ca30ea7f43d3ad1))
(br 137
(br 98
(k 6 10 0x27cb64d87b57b444dc0cbd044aae062457b1124a096a4a9f44a8d564d8535926d1468945c5c5697a5089ec0ca2c451222d5e29a9ec9d214c42ad5aa3c953af9)
(k 7 13 0x1033e4bd3447aa7a40cbd51d7d2712d8b8a3a4df2475361f268a4c68a156f311565e9032f4d194a2e27b470559eab5f21a27b5b88bc049f8a32062e27a51d7e425ec7536a1149569ea8890f1114a516ad5e84e9ea8b15e5b89d45b24ff6891b26c1fd5a4e96a5b15a8d8eea309d326928897a43d421229093c6f24a9492290a1e71126b72928897a7f56a2df21fc94b24909921d5113d55a8b26e2f43))
(br 129
(k 6 9 0x22d3a4d91b26d2e4dc5193b2552bd4445295692555a363153703153f25b5c9cd624a914dc1c9ba3624e6b25c895363a25c1ae4aa58b86b26e0f01)
(br 141
(k 7 10 0x4840e3292c693d254262af4969424d58a928a198be4629312bca18b93d5252922e94a6c45692c55ec043c9924c8794a4ff0f29f9083c94f94a5c3253ea58b9291369708b94c1d7af521e1dd174889d988af628af2448ba754214d5327c5097a5793a8b838ada6283a7c9aa630f12952b25ea2449d2f602d1)
(k 7 11 0x26a5b98a56c1c7ac04475215084cd6cab3149b7a88284ecd5571183a7c040502a5ada8c4d8ad45d0deb171363d8a13149b4b8978088b1ea80cd480c9c9b3160ebd24a9090f0b745c1e5228450a2c9b09127e4aa38289d136a313a5ec062ed1)))))
(br 125
(br 139
(br 81
(k 7 12 0x92c9c49e9249d92378989bc5f5ba440c6999a8a76496e132632dc31b24be13263122b74b85b9933113f251519dc7582f515a6490127cbb26217c68a0298cee6a93b24c62256e02249531cee6ac962a942628118d761314c96f3b8e9354c44094a5bcee029b)
(k 7 11 0x27c818713153e113135ba4494a6218d2ef51253d52d5691d404c93189708589a06895bb34528f540d3e111668977ad0cc644d8abb036982710f59aa4f1b398cd224c11924944a8db01a0922a58184059a48a3cc50fe45ade26ab11d335425e9ea2f45e94a8fa286f2045e93e46d57354886698c5e86d7a96e9104c52a637aaee8627c7aaec66c048093b92c76062969fc94aeca452cb4a1cc6269b))
(br 91
(k 6 10 0x246674947422c459275348ca44d8635288b48b444ed365286897a44cdb4d13645c1d224946694aad326221033d13a5a89b669232525c9d88951956a5040912a6cec28d13419284da04959eb063b03)
(br 85
(k 6 11 0x6326c4993631c744d8913d4489077aa7462a8e6a9f09ac96127a94d12b071b52240525528914ec80b053641c713262224cc926a495013685198c9b4aa942769b36b063b030da3d60e3154641d9abd)
(k 7 11 0x115939ea84a26294e2d12f4294e241d3615b2544d07193110c1535471d81949254ad2528ebd4a6c057a425130c98ad0c64c1da33b13b498b0c0525818930bd39a06499c47a851ced4a639a89912681b05361931d24b0917a28c9d54cc6f51ea898224a59aa8e76c526e229f))))
(br 129
(br 127
(k 7 11 0x4d5f29b13d7caec4d976535090c5a6c86561437c9264ed4d4dcac8f89d62aee4ad107ca2d6e2872547428d32b49a2a509f92a3ac113b50e4af94d91b0b4d36569b12da6aa626e76bb62c4cb485d9c53247592136993254a1355dc9499c7582f5)
(br 91
(br 77
(k 5 7 0x314f51ea1a33d8f8cd19a9192d8c47e4a5088b7ac748e91f28e2f01)
(k 7 10 0xf5a1a0e4fe273b1a2669ea344b589c6c50dea80884b162614b01474345231322e68bd636a320e305ea22e8ea44bd8088fa94c133436a450615a80a944a8c147b3420d2a36a4626ab08ea44b3b36024044a5230915a80b360e4951d0c9a1a5c2a69da455b077a844453513293e55a1b4f914d56a251ecd11147494a3b4d44a0e7ca46268b))
(br 139
(k 7 12 0x2ec55884b157623aa34dc7c4597649456aae4e28647aec4a902479471d4d8a48bb0a3aeab5f32514b2d09b2ed225264a90d358b131363244c9929f5d813335a1aec9f23651b252e4744d8c55186d136a35dcd582192633142b4c9244fe4e98aab1464fa6c107433891f50d3662aed4af51560daab52852aae4e14b1b14a8f08f47d4aa34d9214958a284648c184b144dc7e6b01)
(br 85
(k 7 11 0x2228ed7c9e949496224f5257cc9c4aa262746d92899895a0c7ca893b4f2524ec963a169324fa4d5331d60bd44f64e4d88f2244a8da504a09b4fe4d8519acc6a53063b01149324a29419ec064e57d3627b4142493c95f24f44a93f25888cd19a84d2464bd501048c9cd613ea19dc966b070c121264c1e22243134245d95a177351129595aa59dc95f2c5)
(k 7 12 0xbb12784cac9b894da4a530686f527e1375759e3b010a18d91e49492a94ad3254d3e687130a112a25da2a5093b4522af2b4e22b4fe122f50b69f4db254f5364d4488d15d95df22b4c988c1c84a027a883ceca32261c5ea4051e41cf950a2e4e2d3010c13e54247c4c92a23074d844d1613628d4af992cec83a568985da244eb049192c258a9f)))))
(br 137
(br 77
(br 139
(k 6 11 0xc513ea12f484a52f52623455e1031d5091d7ada4224a58fa623e4a54785298217b457ca3d8aa19012631d5b92c11e9f5dc445141033b98d3602112810b79dcc63aa3)
(k 7 11 0x9f222bd3e45e9f24c480af4d127ef92624fd075e9f24c5a32b4996918ab48bb9ebe47c98b114fcec3448b80850c863ab7092a62bb405a2062d3603490c645a664229a57a5a5ede45ea853125a9d857b44bda6b165627a9889f9daec4ee4a4c45eb169a9ecadf2ff))
(br 85
(k 7 12 0x524f53e94298a2ca4901a9af45ec446094614b2d16244c94a49ea5ed351f1704ecc6564f46693b316485324ca31175364a9ea449eb355af914a489164c498a8c44a2e2e27e45a2e915e898b2466ab5f2b707d6494a5e851a24c10c951a962e1bd113245d8568fb3b5193b18d3aa525664abdf2c5)
(k 7 12 0x12915a8b2f4d121e56be5172427c93e192638bc9c23e98c5d2a5e8912628fa25a28d8d11313494a630d13e6629f3d8f511764cc44a53b689ea5e91d0da4ecec9398a4516b70c91929f2f5fe4ec6322c9f7c89f23e4b6124b0a2a7d127ca2e2ec5116688cd2b4a57c8f92962e0fb11256256539ec6f7c87b68868a44f54fbfc2749695e81294a33792d295110faf54fc5d8abb)))
(br 93
(k 7 12 0x13147c8fa4c3d5a28bd0c23e934f931404a1bd62e9b11609164bd53e8b89f7fb14848f942427612d19d860a2aa6abe2e1ec8fa7cab1fe8326292a124ec4cbfe0222b3b4248fbfda2931094949893f0115ed19d82549d57d0e2e3451f7f98e6a3fc41e7a7fa4d3654cab096a56121cd3f3b15626c4eabca9a86a531c5c1ed2a4f8af689210f753318953e4d141bfd8b2b)
(k 7 10 0x4acbd27c5799a48be498894cc5eb17062a54f9838b7294cd808bd20e98a2c98c5deb5308fcd445b15ea17ab7669172f4428992027966a7d3733095c1d2a5e898d4df2930912953e27c45d2214ac54fc9427c4da462f3168845bfd1d31494a3a7faf49db445b93626d426289129440a6e6317808b722cbd080ca56ed10c962a7c5b95b525365098a43cad252c9a18c93452998c5deaa3)))))))
(br 97
(br 125
(br 104
(br 135
(k 4 6 0x1522a52e5bca427c979a89794af4f5)
(br 63
(k 6 11 0x15a4f6031b0774b4f540d4a3d503325524b4f540c97a0d6e27f2d0a589c0d5b290a92b67e28cef0b1522534d8189496d9ca94a914aad9682a65a9f0a5a6a6254b25eb17)
(br 79
(k 6 10 0x27b1b152429427a92d4c84c93a6295b2d146f5a69130bf154043148d3b88524537095ec8c4d42fc56925e8a37a844aec89a44449472fa8e5b17)
(k 7 11 0xa92029720e1d4a14e92f5487122e91a5e834b84b9c56e4f17625e874e896a2aa914a54a5c7aa5a3d52d97adcda1238a8a52de2e972ee8a46d0b1294d602262f564c5c5d82de9b176493580cbd465f048cfd0e29481d7cbd918f52264de2a83a1c771494f56f031522a60e244bb4bcfc5d92e2a454adc80a5cda2f5454b52244c7751d3e5215b2d5149697a1ae069110981a8c28cbe85a133917a81c065e6f))))
(br 94
(br 98
(k 6 8 0x1ec87c5487c1c43d3a5190f5497c43d465d89ac3d52a7080c8d151363bc252221e852468aa0e9154a7c8789143d5212f4da461297)
(k 7 10 0x13f474609529f1295d92f8e84ba7a83cd61e3049f1352052e60cbc9ea6b0f80a9c17d2e0de974892f0be97a5e3a4a48ea529a97c9aa3b2f809070f59aa02971354b97c7a92f27e83ca48aa0f359ea9e1e0ea43cbea923a46b0418e6a1d552974fa844f90713f4bd32a75d9153d487cf552ad))
(br 129
(br 98
(k 6 10 0xa6a031b20e53523250bb27e9280a4a2ec80a5ca31929fa68809fc8093f92a7d57230be898a32ec2fa7c5ba469212f358085195248a7c224a5489fe4b1727e928a4d15258b87f22692a7d5711)
(k 7 10 0x274a5304afc8d2f1079faec1527faf8a8c965f1d1234c8475126d6091d1fd529f10725cee2527524a914051d3789aa5c4e96ab70978eaa4be304a92448ead53ea11521366d24b072dc9e10e811366d1254f652a937852a045188e48d360f74d24b23359b40f69b9faa4fe12536a0eb511aa313796a4a9eaa53ead))
(br 84
(br 139
(k 7 9 0x46c95111354962253e5ac527e9892d49622ad2629a89d2b64a2465a1832529f318ea846285f27d364d53f23b2f538a729e544c56497ca4a7d4625ac51314d59252e3aa727e44ab4fe14f3527ea8c9414c835693f53cc61ef5)
(k 7 11 0x4bcaf9fc9f0da27c87a3b114488da7c64cbc18e6283c3deaa71222ae3a224b54f89727c8393e4ba0c4f89d7a97c9484ebd4c6a787a848791525a48a1f074389f1070f55b145d8fe22325252496ba3f92f87bd54e14758d119ea5a91083a764a275ea25e83ca4ac94f119ec3d424d4a4c552524a3249143e7b111065c53e5d9232d62929252a11223fcb492a523fa1ef51253d4fe4b4448f72543c455b3f))
(br 79
(k 7 13 0x22226436a25ea44420e97a366316d1241d1b43d32f54ea9c41e5a18cab88851b248da1e897ab145aa841dd8a161a2a2689146ad968a49254b626c512d89ab622524a4a3ac12d54204e976a79884db049d92a24a08c14d8538a3ada249fa766a990544b736982a798b244e9361468962d25eb17)
(k 6 9 0x44c44136b74e9495387f2f31152b143b8fe88ab416eb52f880a5ca787a844d90f5087f56860a630f3254ef5))))))
(br 104
(br 137
(br 133
(k 7 10 0x10721242146773d6526f123538c14185dadc9c9933748cbe2a49b272a7171539d434ae28737cfc9894d90bfc20e42988f525a7a94e9d28e721f2484ffa6a2a932f52d569fc4dc93cf62a15aa115d45a2e7d9493945491cf6422846b1168ba0c50d4a839de5aaf)
(br 127
(k 7 11 0x1172dd432873d09b16e8b26422d5f4d136bd91c54324bb539365346b2855211a569aca15b85d936792ba9ea9aa914d4f55ec962c842a5124e94d275363b859468a92b48d1369d5087f16c8dabc569062a4ee8b0a74e95a9ba189d40c4e86b488bb41abd8b250fe21ea15389b2dd82274ad13b251164ccf54d5497731)
(br 124
(k 7 11 0x2789127e5b37a1ea714e2f58a9f0832952606f35ab6065e9fc2f9393f8a18785e9aca14fb044c5920f2bd3f8b73153e284bd87a8c50d3117c5e9bc9f4d96e62aec568569ac9ea864e24f1508b90f39568a31067f4ec958aaf)
(br 139
(k 6 11 0x1fc62a7caf12d4f85ba955e14a7f17a1432d3d5523d4409132d51a7ca6a8a92a5a485251932d52abeb66b139404be3f93e9b14e3b87d14591af4f502da24d63bcb53e1dc833055ebb)
(br 148
(k 7 12 0x9b2a4304a350adc1924f5387b26c8b5484d952ad116c95189d2a56717c46a9c4693656931549dd7628e64aa48b14a22e2aa30bd8aaee9e6f0f5a38bd2b4a93792d3d54a20d6e035d354b0102fa2e2a17c779894aadaf9fc3e97a29ca90f6b750c3c14a5b1eca98eebb14a41a2e863052d2f481a748394a1ec45a9686ad3592d2741ed525bab54259c8b0b64594b35c9cfaaf)
(br 94
(k 5 7 0x404bb0f70f0ee45850cd68b938838ad2fa2d8aaf11635a4e22c84a726b629369f)
(k 7 13 0xa715e52d3e6b15e7b14e1ad3e13e8d3baec4fa6c57a2c53851a7cd62bca33d88923576152af4587a8eebb2fe9f40536511ea80a7e176458c54dcfd6e1768d26ca91360ee8d2dca93598b2d1164da1431546f54f8489174315ab7122a91763d86b4f864d146945b155f4d21e22cbb1ad271eaa91ea50a6d3e1dc8b12d45c9c3d92135aa55e99)))))))
(br 131
(br 133
(k 6 8 0xa928450a5ea74193c418bb3b9161dc8ba7a7e5f0c92b5522b4a74e8a92b51629d226f252968359072d14e41cd5222b641a2c3169a969de42af)
(br 141
(k 6 10 0x10307aa7caf629435b176488bb4f862a6b21135308ea62a455e7709ba822f66ac5ad836a42489bd0fa1a9c324915384bbd61e5352d4d5373d50f26a1f69296a455e0c52865a9143d3e53)
(k 7 12 0xa697a91578509eaa9274af07d264bd579245797a914fc8c9fa1e818314eeaf919ec202972f8b7418838785eb14809dc2450f5496e83092abe8e809ac378be28435af53e2b45b9524858b4d071359210d69162af55f5b91880c8449c93a455e6b81a2c1ae5e14ebd40c7743ca0a6a26a9927491358fa22c77a18972742f4ee4b535514d69162abc1f4d61adea1f490a34ee5ea7e46bb)))
(br 83
(k 7 11 0x4250f0ad84848d0cc55789d50c8c31445d5a4ecc6923155e2349d50c6c2bc8da46bd6288d2b4930a58b84bc5d3aaf2da46d0f48eb24d51584af6870121e3262e27cc514d98a4a3260a1bc9f1394e89f469ac57a5e234854fb16135b9184ed6cbb3248bc3c43c9f9bab6a10ee2027727e6e32505adb16364a45d88d1b59287cc616f5)
(k 7 11 0xc12bc4b95e7b1524165e1fcafa1a2c22d5214a8b57c2c84a464c6362dc6f1fc3f87f7fa4c77a1882a7d4228ca13148b94a7f8df4f8190b3fc37aec4bc3ac8e06859fe4fcddea090c0cfe7f93e2428bc0e9e7d17a45e0622a91af66ec525e7f8975e9233fcee25c7a97a7f8bd0e029b))))
(br 98
(br 137
(br 124
(k 7 14 0x1362f8872acbd378893fce49e94281ab44394ec91425ec3c2d90356a0e27b1140d129f131a6821d42ad928c929c90a7d0f2065e9fe7aa915a2b4fe325fe87887214a92062145b2fa253ea30872ae4a9e84953d409129f818875eaec274a64960e5342064b3956822d3e41a8442af427ca69d21e6493e7d2b227c8b3eab67aaf)
(br 139
(k 7 11 0x20c7f0ad3d4d69f0fe4fa6c2dd36204a93254e26c54a9dfe1e4a315aa93f8f520c9b2227aa9d3e6d08b579092a4fe2b4f54f857ab44268290bd50615e81538ff1fc9f2a536a508324445902ad15aa93f8819426b2ac832963d61241937674fa245699254912428a92bc224b6089a2a7caf91a8d164c52d859014e49ca8c48d3156aa5365f)
(k 7 12 0x41d5f4d2ac17d0e57c2c165931102be9a55c8cb210b4d2ac42bfd1164a7c1932d5348785f4fcf50a1119ea7d424f4ac922ad578ff48dea0f67f2ac5d936ff14743c2c19241a1cab9ec467ea909f3593641c9b55844aec48525a69ac153254869a9b7fc0c4fcbe22d5e17c5789eaa53f07888a4c55fe1ac838a92fa2c0f6bb40952a715645939405367f2728488b0a67f54a7e46bd)))
(br 131
(br 129
(k 6 9 0x24a80aac9aa4697a02246ab92aec3d9012b4bd4583ca2c9aa42975d97c48848a7a92c8d762845ec849b93580a4a91579ac918a6a7e6e92890cbe029b)
(br 124
(k 5 7 0x43d4e9d10b439571113e8793a4955aa1282a6a8a48d219eaf49093d27b0528abd919254d636af)
(k 7 11 0xbb4242ae468db24569768085dc8d1b64c844be4a2aca71569b889110a63b8bf2d85855a7c919232bd56bb0c643956c911655c3e6a3249f29a9eabc9aa5a9ebd43d8ad1dd1627cd61429f4dcdc8893e8dc940df5956a7a21e4b922afa6a9e42a9202579235d85da5c48646af3c896c2c8aa235307148961ac9eb2113e48d763d61f355482453e6b29ca28bb9ac8e12bd)))
(k 7 10 0x9b508ef2114a2bd76246910be4fa85371712e2ed0246d1548d36bd17a52a4648517a7c0c9092327f0b5488d9012ee46bd152106a98292f80c843c85f5497680c5c8197a1fd5248cb1c6d3f374d8c927c4b88da1691a7f3940af4908978b843e6b178588bcc53712f5b8d9374fcbb91aa54ef5)))
(br 122
(br 83
(br 94
(k 6 9 0x226c125e99c1c4c913408cd28ca92ed1b232465789b42d2e608ad9772318266a6c87a0e48e03351359e93f94c2d327d1372370713f5b9a89fc750f858811ec9f226859133dc3d52a1)
(k 7 12 0x1932326c2b4c9adc6c474c943e630b13685c4c20e992ac98c6e6a22499c4c4c94244cd59a142918a52863735608adcc51313526a9946931131adcd513235da7c8393d45c3fd1a64a3b67919213fd2921e7fc7457cd71720e8b93694890d6d772326a121319215dd6dfe4d61e2ed4f8bc6c649768794f43e2e43e7f0b988858f61ed3b0f18218d234fc9fc4cf64dd5b44e360933f85c7542a9))
(br 77
(br 79
(k 6 8 0x40cbd3041fe465091b98aa448511999218d84d4da909e490aee4707054d5d5f918fa1760d5527522e89b388b97ac12a54313)
(k 7 12 0x22e90aed130975dc1d2f17a81856c0e0e24301a18274a956885aa4bd5dd0c2a617312428e854a429d56a867e5f15a50a5e1768ea5f211768ecfd524dd0940480c1d135e8a1143012b44be030723b13819bc5e952a1840c5d035bbfc5e890891a16599faa454af440d17529825e81be7f6754c4e3a14352c5c52c0c89a86bd808529321e503170819bc0cbd1375fd3fb393f9893fa1aa55a7f))
(br 80
(k 7 12 0x1210f643d164fe16a923655820e7f3326b0f548ab15e4e8ad406868b11a1568343d3a4a55aa99085f24a809ae064a4ad2429f2429ac3c949299ac057b0720e4a55e2bca1a2e2e0f6b7818b74f8c127d7a4cc1165f09e419ed3a5ec849f25a90a52ad09251c748ec3d5313)
(k 7 11 0x28685aa44a4893ba1642c8596485889549dc5ba0652c6f548b752854c8451af6466bb3891ca4579461ac5f15e8345c5c5d9160fe898b83b8bebb22c909fe7ea907b13245947233b9214a4bebda1c4c2be865b8b781846a16af5e88b1294852d2f9213bd0d312528186f909ad5307))))
(br 128
(k 7 12 0x50d5f071424a523579ff1326c48cff899369f28627d421434dd342f93ea114aaf89c5c2f927359421dc84d34a9c56864d8a1abe0ebd1422f8d64bc57ca44596e5f24e6b8392322e8ed3d070fe4f9f42f93ea14dc0c5094317713578cd304932853e41ca4a6f2311546c4c8d9366091ba7953485358387f306267d11360a4767236a7a26485494f53583a84a987fc6c40aecee26c9a902bb8bd0d7aa7)
(br 129
(k 6 7 0xa12268d2365daa49e87d2864a444afca6265f0e246857a446f24b09549ac2de4a8895f949259783aa7e469b)
(br 124
(k 6 8 0x1bcaf8590f5dcf442e529683795e919e86b09189a36a192dc43b8de2d4bd16aa14f92d10b49d233d57d6c1dcde26d3eab)
(k 7 12 0x12f0f64da844dc444dcbe284de98c2c46a4e1bc37a46164d96e0831ad23292169949448d255e48c264d727079324d6b726d3e535254f42526f14f0f14e35abe7a9120a97d6497cc5532107990887a434342d5e43c4ccd7532b648c855227c4d90b485274cd0935cbcbb06b8587912424a2c91a1abe92bd))))))))
(br 104
(br 137
(br 91
(br 77
(k 6 8 0xaf47c37d7c92a6294be5171319f95f0b27e27dea5ea3e0f2ad254379069157c8cb48629e4b59e8628878fc941a647214c51aff)
(k 7 12 0x6b20c5ea9c44862a3e36a354e11c7f9aca720d52106951464a4da892fbd44184a97c6b21e7fa0d521ac4a97d5a1f294d4d171254a4da47d1af524294af54e871060f63794c4f8de5f29c29a6d1fa0dea25a9ea0c2f906a323ea73482fab52612a1bd5a5f5ea4424d5a17c919ac48e7a96a0d2a17a5697c2e95a0bead62a0d22af))
(br 133
(k 6 10 0x13120cfb29c3ec94a434f4397ca6926969294b5ea6f26253bfc2443ecae2a2b4454c1ab85f3da0e7d9495741e5a136418993e9a642af)
(br 98
(k 7 10 0x13a5197caf15e5ea7c5e8f62f420ca997d227b5794d26c838952f936af2763a8faa6bd4254be1f484a44d64daf53f2304c4d28d2454e4c444d34c10afa6be50e137570faa34fc5c418913d8a69ed4e1ac8326c6726290883929ed0e2bcf52f53eff)
(k 7 11 0x43df2ad29c20d268b8a99167b91abc87a3e274ad28e2e7f87a9bc8f9ea1f2c943c5cff538276777ca44358a67d4fa347c8a34393e3e4892062e2bea327e4648d1b0b48999ca364b671273111f8a91f9289321c9990a635f7fa6c2be8e41d9220eaf4987a9bc116a9d0d1f3dabc4b5ea579829f91857a472513f2d0de4c4f54f95f4d8b91f0ce8fc9435a3f2113d534a73488749cc5fea9))))
(br 122
(br 145
(br 77
(k 6 8 0x6311b31bfc29cda25d461f48d1b5322af2b2ae51c7c22e03435e9bc1b447cdebd4885d2868f9f66d4486f23cff2071f46adc101aba343ca54892d8b746d229f)
(br 83
(k 6 9 0x2dc7fd9c4695285a0e8f15f3986d274be0a9a69b44ca74534d28d7fcc44889f1ed3a46b14548b7449329e84ccd53a16e952657a56d3f28b633fd1b1f)
(k 7 13 0x91274f6af1461ed5e28d3e28c3495e955b8378f6af1469f3bc7c5b84c93a1dc83489ec4aadd5e1526291a911227712a4c93a5e96e5492d4d5215158a5f4fc1c2256e1dc5f4fbec3d85f379fe216629ed5e274494f66d23552424abc3c60aa4c54f846c044aa4aa9202c50b6398d6b78f852d4755d5e368abcd61e7b12aa294587a7c3691ab7838732165f7d93b152495013796e7309143cf65babe868f)))
(br 133
(k 6 11 0x12915e2064a86d41ca51f43252fb10f3fca941936304911b441c3d1e578c520d4f2b1365186d11e45d6e9128ca1c3d063fca1c3cb721e51a3d2a22e8321f2b53cc427efb11e578b79fa0e5307)
(k 7 11 0x10341c8da3e11ea92be0e9323e839077d88f3ec5791f070be479371f81adc1532b41d1f499531364ad8a24a90cee3f1b4f94347c47a3f035bc145381bd121bd82731365398c6091e1be1e57a0e560de1bcb70df2547d0d1f8188916e9708727d1228d2e5bcb45b90e4d9464a887136b741cc5f7170c524248cc54e27a9aa63538f862a9c8f0a8cc448b154f5324c87a0e5647e06ff)))
(br 127
(br 143
(k 7 11 0x9acac5453595a4c5b89f13a5e91a973194528b514d49093d4d5231b53d4c9e91a27aaf27a468e2bd219314d45ba6a910bd4fd14e611ab522a9aa729ea4462a6a46d154e274bd0d248a3448aa42be8ab73593d109388a2c953913580a0b572da353723149829239289724a9eaa4d627af90b792c8d3703)
(k 7 11 0x40c316465ea9c549364b93d478b3a6c8f498919ac305367d0871ed4e25cf91ed06c50a2a04751ee465ce1e8f5781f56733c8c46923358f962a9c49884d44c510928cd45dd35849be468f5e8a92430b15ec50fa6292133a369b10992a3e072b))
(br 132
(br 125
(k 6 8 0x12d8fadc4893647d0f2f06f23e2b0b11e2f53e224974889f398288ea5e9bc8197a8fadc8fa5aa68955ea7d3723)
(br 149
(k 7 10 0x56a4448cde9b09b919231cd7aa72065e92d2170309b91af4de2768197a7d3d89b0b4cecb65a9f5268f1265e84aaf4fa2349308d4794ebd3989308d5ec8d369f0712a63e4bc46ad481da5362074f2072f43d062f54e24d0347a1c2762a25e9d928bd2766a13f2318b2d1234aaf4919361ec8762ab68a06b3dc8c3168a6126a2f462ab68a06a9b8ada441d4d220de438f6a72468f0879da0e1eaf)
(br 143
(k 7 11 0x4149b0f941c97478a935848be5372f25b171451ad3e13f45314714786f18aa1a3c538d617ac52dd1f6309f3b8b747ced2218a770a9378c54f96e8f10250d3a5ea9ce6038a5d5a4ad142764a8a8ada28951c65a915785e8b54691713abd519bc2d8e2b725a5e84a96c7146a7d3723)
(k 7 9 0x29c3793e9b04893a7ba1abc4bc9793b4bd1eb7a1c0c4b894d0e9a4be4a27626c9a8b7a6a3d7a45d0f16e3da455f4391c04978839d90f0ee5ea065ba3c3e8a2ced2d3987d5ea7c2749f9a8c527cb718e5a2dcc515a71a2abe4707))))
(br 87
(br 162
(k 7 11 0x87a2a83cbd1710f4557a45d0f41c3cc54fb351f28a93e1271597a2e9b087a0e6320e5e107538bb144ad1f4b9f231447d2e41ade0f0328611e9b11e21e71539374306f1ed4e47b165615a4b9221c5326f25e9f1033898a7b2de3e1211c57b3512e4fb145e96956ade0f23)
(k 7 13 0x8ad0c45e4645e1e4851548d1753d3701135408b49827c8b4a462b4f4382a6912c8fb15498143b4c55234f3d92322a85da485843a0e2a91a442ca6b0f4784be2a9327d372b077878415353d96f233e4a9849a47499ec55231f26a929152db3587847e53050c55693b2512627e473512642cb741c54859033bcb52307))
(k 6 9 0x23e49cbc9789f4bd260ee9f12b27cb72dc7e47050de20e564b5f623c96a7c929455693a134952765b1f91c5c3ba5a4ad270b))))))
(br 98
(br 137
(br 139
(br 166
(k 6 10 0x1bcc12948111e3e55e2b607254c41bc9f44844a7c519bcd615a91294872bd062dca34d9490d2548f5649b440a061b5ea34a251f2d1222bd4a0f2549f26f568f9123a4a44579e457aa53721)
(br 150
(k 6 9 0x6b20c9b2228f1221ad3e4385255a913d51e2926916e792a5366d1224d9571373f4389b4f9490ad48a2c56a04a90872d9ea34a226d47a2412a40add0627c5196e6f53cd62dd36a5)
(k 7 12 0x1210609f28f57cac205113e86b4c488a727ca051a9b11f40e1208f91db62289040a6e467caf44e4da52912ad28a5040fa9f91d162248ca990bd45598252835a345794df211aaf958206ae21e92205f28d1f253d579ca622b6b89a4f9306929d0873487911e812d95f5d4d82ae9f1b50e8d08f1369f2da075d08f13e5b8f94988a069d448a910e892942d90e29d4a57be55b25)))
(br 124
(k 6 9 0x2bcbd11e88a065e92157a2c1fe699e93d888875797aa712b4c4bda2c244f89f0b634846d155eff3a857d1c2bd173b08e418b637bfd0e29446abd5725)
(br 127
(k 6 7 0x40cbd08910ec94f953412564f97a29a7aa7d9250498d351154a9c4da562253e0b6418df4d818439bd5325)
(br 133
(k 5 8 0x95a622be5aa914e0aba7aba8b57c844d94e53cbe2ba2fa2ca74255e4b491c251ebd)
(k 7 13 0x1568f2bc4d89b5788f26ca7425ea9f08f349ea2ac6f57aa43d53e2ac458de55d055e3d54f2128a908fa7a8a94d8146912f9366f15e479e426cdea9a083e8d27b121a28d26f2a54e27df611e7907b27cd647a4612bd25a22d530f623e4696cfd7a16e81324a90be48d5e55a2e4215f92ade06212bd27ea4a42f512390921a09237dcf4849f72d2922d88955c953f11)))))
(br 122
(br 129
(k 5 7 0x48a4690a2c5160e28b238fc2423d21a194323c9b25a2a66a838fc5c20d362f84dd262efb)
(br 84
(k 6 9 0x48d2120f0f11e1dc8f38852abc5353195a1d07170839694687c2448e7a17c4192236946879a843a44a396bec9588d93187a432b7f860cd48dcc62e4c52b858631bc47a7c909ee46a7)
(k 7 12 0xa72bc23cda3ec57a0d2223c8387d0c4789157c8c8b8af29e4626d073cc8421e48cd54e046922c953d4e5647d177d8a4a2e7da4420f351f74948c2441d0945cfb0daa746828b17539f7490a78b9f73548b243ecbe8991a7c478a34ba0e0be9723e460ff95c040d66f808378d29b23e2e7d84d91e35d053584c8d22bd)))
(br 125
(k 5 7 0x21c43d0ea914647d2d91883cd6229f1565b89b4fc0c9792d4d5224b53583a2a13e4ba4646bd)
(br 131
(k 6 8 0x42c4fc8c1f33b3991f4ee4681a944589192890c8c92c0c49606494a791be68aaf087a1cbd979454b4bd28af909d9da5a5ecd6460e32d13f350ab38d160709)
(br 143
(br 132
(k 6 11 0x8aa5a9112f25ec93fd2a5ed149594e4acee4d84ed46771469b20a96cad2a28d520d24d8eea37c8772a43b936915ec8c9ca5a0eeb68e22dd060e323a4cb491c95221064dc8e8b03)
(k 7 10 0x4bd054ed1720a23e2f231f24064648e2e27c3b9071713f259da945e93e9285b91f230a7154862e4048a9931717a0e3493262f2324703a2abc1354f643535388f152515927ca9c45d2a549f283958a713b7cc941129596d1e146495f25b4d8549f26f1f2b741c5e4645c419234d93d7cc9606ff))
(k 6 10 0x84c8d3b14391abc26e467fa12bd037c5c37d3d370307727d0352848c5c3b8954793f3b2470309f25e6abd84829cc64193f2f077234c620507170f64790f2448aaf613235784f9234252aaf2f5ff2b))))))
(br 122
(br 83
(br 84
(k 7 12 0x3fe6b1f01be4248947537fcc443e2e48448a1e9089148663530f6837fcac5b8a4aa7314fe2efb27e8889fc74a9ca56e22290cfe2e4f49293d8ecfdff1326a9593f7d87fa0c41d069128d0f98c2c7f91e7d84f9ff4921e95d36622570f2bf219e86b23a43d3a574da46cc51f3ee6a1bc6d1cc4a4da4a56148a1f1f24a48bee7f23)
(br 94
(k 6 10 0x13d4e53542416f234d6129522e44d2b7f8519bc4e53dafa364654d1b0a38bbecb39074a5395863e7dc8e6a3fe1699)
(br 79
(k 7 10 0x2423ee6b1b1179acac4d63e4d65611b31cd5f75313627f175bc4c037b04da8912b4fcda90a653614589936895b847a441c52a4f52246b243e8ff468fb3fc4e9cc5f3888d4da6416dfe3feb67d91b4da266b23)
(k 7 10 0x36a344d4b787a2411e9fadc89a488f36a6a912465bc844d6a62de261369aa664648d0b0e24690e2373531bfe562ac959f6858fb5bd4c7da8c46a164fd6f1308f5591f3ecc61fe5798d1a11f448cd23532634d835c4c9b5bc8e2e95))))
(br 77
(br 79
(k 7 10 0x2431f1272b09f9be3f030de1f51d23f17afc4c2273f8bbec1e4ab91e890cd236ae2f51e992d84054a4a9e4a923e4860e898ea2daa6a3602990de57df612cb6af28d22683da4fb4ca24da292b12a45b97b410f254913170bd47c248f8bda2a3629aa0a7b035160e990bda49074fe9a46cb7afbed2323)
(br 139
(k 7 10 0x16f433ec40d4343c7c44d0e5bbfca19462f56e50d133fece2bf4314331c6ca33b95750c5161225e52bd146a98f9bca18b78f8489213cd0d2e25499077589327d60abc919239586d28df609991a066d0dea99283796f23097a19f70338891c0d2b11625cc15e8db438086917b4515215a6f2de466d15289036a6488a1cb7aeb06268f)
(k 7 12 0x11e17a54946998fa1c2be8614636c7e0650c84a0a81a3d5223ca1a2c1471f80a2741226fb28a48947095ec8c41c83bed0e378993ec899bc4592b48e92388fb42626bd2130347881d0c37cad0757c2c2bd1611f849f6915e885d0d1f2868b06f91bee06b711f256a92f4de14621d2b032f4fa21c9094d52e569faa495a2691af4b3a2655e3f034c9032ce17a6d47c4d16ff)))
(br 84
(k 7 10 0x878d62fc4d1f1164cc1c4c91a8f16e2dd1629b0f848b7112878b8874ca0c5b885a070743bec49606287238f883123579dc5a52287a3e5624694d0c247259497c91a7f1f11f14690d0e466b11792a5a94a3e261b448a25f66f)
(br 91
(k 6 9 0x8b06d489127d848a248f89853122244ff44a0d2b17045cc236c7d06244449b51e1228f7dc0c0df29478711bdf6bd)
(k 7 11 0x2f43ed2f0344440d0f3b17b2314a4b8731dc6b20d0f170f21652222e9121e20d5e37c85163fc892652a23c47c8c478954063e4a5f69724649c1d7a8d1fe579398791e11a8f4c8af23e1223df620cfb44c4aa3e2e1b4849dc458954ca12a1a3e0648c2fc4c17e53073ec848998e8fb26509918792445f2471394a3d7b0b)))))
(br 86
(br 125
(k 7 10 0x10b47c9309310784a26879faa49189b2a5460da44a3e2608740a6c91a624e502b723a21cb798aa63e0a511e8992c4e231716e25d234d823b2f80a5e122526d89af44d849a6d1e45d110a94492552c4c14b2597c250e4bd1f1124bd2384a3a89a3d6f03)
(br 131
(k 7 11 0x24c4dc942bc87468934dc24216934c9231330b5788895eb742e272112621d1121e47a4e2624d2157a12a9087957298988989191d2612bd2864862648ccd44d314c93d0ef315382acee49cc56a2472d848439567723e47a4c89adc439269196eaf92be466a0225e88a1caba785153d5bb356a27620e5e8713b4bd1e8fade4a57cb75452d2462dcaf23e4b4d08f2bc88a1d1a4d830a0c2e8c28f5bd161303)
(k 7 12 0x952f50317a49a072f12a5ec8c878a557a3e22c812f4df1715e1133cc8493242af458ff29491abd2a44d1f24641abc89a128f8182be468bc4c8fbfc2462b095ea347f87fa469915e8b908872132f3fc4ac4cd750937c8d7a0919bd031f2bc4b86f91af62e04e69e8fa86a58b9bc9348e069b048d13a1abd1624313048c8e3e9502dc8e3e818b82565223e2f4322e849174752340c7e0622e84a457ab7)))
(br 128
(br 94
(k 6 10 0x8f226871f484a3a7f96e21f099aa5445cac91a4d96f238992344c95a2691d25fe1ff2b11a5b9372384a044acfb1f68fc8d364ac95a0e4dc8e1211a4dc8e2624689a3451a6dfe99)
(k 7 13 0x12f2272313e4d5238484693f4d898a1b259b170c9469254ea3a274d2246898c952917669174adfe8d1237fa6c3263a0c64dc8dff350fb48e2eb74a92b2dd351358e99a235fe19a4696d372322f134fc7c7fa463fd23909230cd31d0c4ca6c8989591a362eaf))
(k 6 9 0x1173344962f1313592a161074ea7e4709098c748ecd53e44c92c244f96f1d5488a9398ecc44da3a668a92de27258bc7c27a89a992544d1d5484d9132513692b362f1111325e206469ac2692bd))))))))
(br 125
(br 95
(br 93
(br 139
(br 122
(k 7 13 0x9f9fc651f09f6083fac49d1363fa5567510a8c0e0e0f29f12ab1206994b9035283c87f43cfa7eac4588f29d2649559cd43493a25d221fd62528529b4fd12ea38c9194d5472270b4ccb4465431470b3a90b4648fa16994e84a9a4c9a8cc49f8b19cc43c0e0e4fc96a369fa554a18ca340d2e2751306d5693b2507f3186d1fcfd43a556729)
(br 129
(k 6 9 0x25c494a1a56524d602a50a1c652a2951f18259d464a54e029b1492565a2643fa24225929b929499a89ad249ac649ac963e4be02cd13f9295396a0250e5313)
(k 7 14 0x13527f132364c5254d6a280b3451892b3566496260a5a2ca44663a66cd4668aa8acc6c61376314ab30b392b3492c4e7f1f07f9b6324a4634d9fa0b1256a29b28b193f49798ea613608940a5440ab59a5ad0752919315ff453f5662629b2943e4994a93544a32cd14b3198aff5188f881296173f89cb4a29458c9519284d61eb308cd2e5aa37f88fcfe2711)))
(br 127
(k 7 11 0x18c4451b3ca3228c634cbd49312a267073189724a3898a28eb6ccd2b0749cac3d53211b49d343d66a994b92b8389ac7c5ac6c46e6b0f43acc3692218d4642cb61d49798c46d668788826a895a946631224956a878f84c92f46ea6972b68d84f264464da63a5c1c97a3683a1d26f912e1673d20e9d4388711d4665e8da5c46d154cd3b074984bc75ead1)
(br 151
(br 129
(k 5 8 0x4750909b8089f84a5d0712a26d5192a0226cfd898a8d24d1135529f24d55183c949ac061287)
(k 7 11 0xa9c448898c3b931212a54390983a4c8fa224651d4249b4991f2224cc74888c5518a541c9749c266a9f09d85a3e0a73891131a1c4b90f464c64c9492550e9366894a1c6328c31525949254c94918b2543a4e1210b464ee9327ca709d2b6222375549a1e26f904da4e3a27c4893693126878489327c4fa1e26d1))
(br 133
(k 6 9 0x4c47ca1c538b343c4468bd428d1322687688a344df20654fcce47a1d671f043acc308fe9527e959f24ad2a9b498b36692921d490992449d94b45eb07)
(k 7 12 0xfd0c584c1c628be8982929a9fe12315357ac1d0eb323e0714ec1dea89a3ad125a1cc991838d8a1b067f3160e8784843d0f1966a26f9053c7dea19d0f8e90944c62a2610f357ac4447c4cbd5a22666b1da3a7c538f5438878f83d66a9f1ea21f1f8eb468e24c18a9584c44399264fcd4499ead13e47a8f50ff0943c0e0eab)))))
(br 81
(br 139
(br 128
(k 7 12 0x2cc4ed3aa514a7fb04599124ec8fa769d528dc324c16689aa530b18c4e9833b529867f182358a5274c18f852d348b16652a74ff031864c57a53e064c42754b359dc3c30e5229aa8c765e29eb726e631b26a454cd09d45522244851a54afda484593a9123a6089f18c814ea948ea4acd9d87f8188a96cb31228b0cd598998aa757b27)
(br 98
(k 7 11 0x112c30f925c852258652c3c4498625a8952ab43e98213a96b0c88a9216d3a96a3ea544a7c4d889619ea13a7f11f3c9253449f1dd3a8952b2451d0b12d2de4e4452d61d6d1222464a92949dd4a11ba4a7e2a91)
(br 133
(k 7 11 0x1132d4a63a6488948adc4663a6492225aa55683fa95ea572529a889a265ac31229d93125244d565a0a54895b2925298b25ea1f42dcea4485596e894ea44225fac9a4c9c6698614a5f23a98a32959d93526b1912a53cc5eb0f)
(k 7 11 0x939bcc32dc8790f318f57e9365705f8e9ea61891939ac1a2c9528752b6267a83d4b264b45867f16e26d7a49c977a986a714a2952d275662747fcb5f216e751fa4db249f6083064b1d25b131ea8e9414b6269d81c7c324358fe5f688891427f988295129f16e344bd285274ea441fc27693a949a9d68b26924c54e4451f1f43fab48795a48a864b15))))
(br 129
(k 7 13 0xfd192c5404187116291d80a5c8e89d1131d182c994889a44c962894a76c10b214a89688a54097b4d80adc30d2e4a494cbd3325280cec94a5ec35bc3c25e5e4bcf90f931a6d6f1f16e475822dd4a19252d7cc30feb70569225298355898c9a4a4e5230464be44963a4f5f2b78f959424c9097488a555846e9a915b864d2587292122b54a1fd86f962897a764ed924ea94c12ce0327)
(br 124
(br 135
(k 6 10 0x858c362a4e592761fcc5a3cd44985ec249abfd8a465311fe66cf466a229dcd61609366cd63e9512629a9ea4e4e5b849c9e2a284bd24e9362a3f130ff978a12f64e17b31848994a49798e6a51e3ea7)
(k 7 11 0x11346c51e1644cc58dcbc7f884c9462c4e8e13666b244e92944a456e2dc2f5fe0fac589d1e371f0899e8cd30cfe30d8a27a8a8778fa244587722e7a2c689a4c2d222f42f45e9f69a4ea4c44844a947d4ec7c3e98229512c54f866a173d29a334919ec4c4997aa70938a8a16294151e3f2556885cec858ad8aa4c5284ecf52266c7d9327))
(br 104
(br 147
(k 7 10 0x4e9131d3248a97c326522763a950bd978bd4ecc38ec0430c44add225359231484a44c917b0197d242669d31612244c927c48992a4aacc38a88aa444ea945eb0e0335166324be09a4ac74fa25a6516eb35291340549618276625f13aa508b5b8849dca4a2d2655a25230b)
(k 7 10 0x4750108ca7d2e4245368eaec4d1d5bccc89877618c318a9f4b864b15015bc6c2769f4b9092948dc4e8e19280a6c2263aa51296287744a456f1f09d0a53f98aaba39013165e17b47618225224ed4b4730e1629424652c51099d94a61a256f0f))
(br 154
(k 7 11 0x9d1322ca9c509ea4e884a5c8ac9d8a9113a6292f0bf0b18a454c6ff0c662b0d4f0f25e424697f9361030f1024c93b27618849dc7fa1e93a2d23010668ce89314c940464a026f9390f405feb309d9e54a64a2a05f93bd4954e9271272fc54488634ed4b1f4492f23e7fccc4ec3c5e9663f592186634ec9e0217b092120a34d18dfe29a43e774713b275290f49d86890a530e8e93b258a9f)
(k 7 9 0xa594adc5bc2ca3bfc47c9d0894f992c57f8c985c9c454b388a1646c84862b0c9f8da5e5e46cb311b80cc4808b713ec548c55fe0fb0b2dcc513a9f22a4bd030113a8a835d8c9d8085b9d49d117018588fa1684a5c4593f1562a464ebd))))))
(br 75
(br 97
(br 128
(k 6 9 0xfd46c13ad193a369307ea7c7ec9e6aa12a2246c68481553234cd49ac264e464c526e36bd22e424849fe5f03)
(br 83
(k 6 7 0x1631233f2751b0a13a91113aa1878a148be47a8672628cc3cfa12762d147a98a316330f4091d0fa3d8991a51933c3d42bd)
(k 7 12 0x50bf68e670a13468e3f8e30f16e750d12f4ea1c5222ccbd87a4c14319a39263f8b345cbd23645c7593b46b645c688755092616a7527c91448ff1b09111232a7d263fc9e9315142246927a850c3c2864f497c86743d6610f4e8eaa15ec2ca3a1628a7ea84ea4648ca0445d354bcbe7ca84a2a247ca12714f850ca41d652849c61e27c6d2f4689c522c5)))
(br 89
(k 7 12 0x895bc9c2deb63143cadd0b4ac3c43e3e6283361e629131f5b92708943c3e16670fa4492613b388fd4a917264fa9d2263e28484a54879faf5588f928b1943c3ec6c408faf50fb0962a7c2dc9311f7f88784d74848b724d9af93881ff1f43a247f86d43ac52aad10b2dd174d94724f0b8489fa4f0b16f1766849c6dff01)
(br 73
(br 129
(k 6 11 0x10f0a54f88fa127ca7c629b4d148884d74f9569c43d53e47d0948d245b8a51fa46d231d11db3c265f01)
(br 104
(k 6 10 0x8cbfc25f270e23697aff8da12910a5939ea4be1227424ab699a36bd7fa7c56d1f16eff998849099ad6e4f1d1199fa3a23a5ecbe1246cb723a84cbe4e314b749c5ec6dff01)
(k 7 12 0xa523293c7449e770918a8cbfc3d5093fe9a2132723280c3c425193d94d274713d60f339dcd44a61e0b5cd5430f8c8f54251d1d4ad25243d3f8c97eb624e8dc747a942750ff4cab54e2843c9429f1295091b4258a91a4849e36912368cbfccd1024c8c548c2602bd11f5690b47d9a2b6123342d4918fbfc1c55b098d91f27caca7a426929114ead938a1142991c4a714f1f0c553c261ef9)))
(k 7 10 0x62962ad16a5b95a4fccc809072032f202ff9985ebfd4e6313e21c7aa129f2129a962ff9987c8bd31bfd4e731011492130197a7cb799c0c808738d84065e4749d89d8fc05fed11421fe633a8319535bcbc84bfe022dd22bd99883ced0111d80c5c475079991d8fade069b))))
(br 69
(br 102
(k 7 11 0x11260c9cb72227fc1c839fe8891d5e919445277c8bd99a9c29d26464c94ad662f517898f90ad499124e92ab322e7cc4e4e2f6670b12624cb781a162f44996f039785264eb32f5fe1cc93c4cb30b73fc0e2f01)
(br 90
(br 127
(k 6 10 0x8917ab11f259a270b0f98882fa2631c64f95ea9c93a222030921e9921f1918e6a405090fb195e88dc6493c05a209b195552712593c55f293)
(br 132
(k 7 10 0x3f93a1ad3e49c9c568ad3f93e5243e55b2549c1c2f53a444bd538b12329d29c599fd0e10e7f0ad495f28ec9d27471a2819477cadc1a29320624da25eccd3a52489588bd539032f6032f1a215af98996640480c3c98a9297c9d270b)
(k 7 12 0x203172dc4392f2dd1742e9245cd13e6765e8894a50b22a92be52616e49ca50181c9c9393e5b868c9d26818b7207174dc742dda23e63642c499fa85d1c5ea9e7e122998feb7818931f2a70bd8ca527ca1c68a06123297cade1e1f491206b713a498630da935e92912301292808ad94a4e072f22a165a697a93a3be424501a48ad7cc2e4e12256a072916f0128e5bc2e2f13)))
(br 96
(k 7 12 0x10b126345574729c64c5c27c99c9e7614e99c9c55b168e29e5e42c29b2741d6242cf953a4c5344ce071d93a0e1fcd1a3aacfb0906d938d19987109d80adc879f268c2cd2126a109318e92a72c4faff18a858c510f49e3b0b6884996f2f818899fc53b148ea1e64c2e2ef510b0b19994e9f8393340d6e27ea71fe2e9b)
(br 127
(k 6 10 0x9310159c9c538b7498a714f432cc3a95a4fa0293939b4539261a27ca4e4e912262f4f9318b38586d16eb316ef949c3c22507958994257a41da333)
(br 135
(k 6 9 0x931f30316e819271d1a216f295ea064a4ad8b7aecbc8c94798d35157cc4c4bd7a167258885ba0e939d8b385c2484a3242d17988b75989ac260ef5)
(br 147
(k 7 11 0x14713e93133929fa81b248591798a2a325477ca1c9d9265e824df2872d89f2dd3329c2b4e64fa4d0b368931f281a1cff0909f2173136a0e3f4ad59bd45ba6621c5ea7c7aa66ab3985ec2c4b5131717af9898b741cf91f26b20f33818949c4346525d2642b4ba2dd3e6d0adadbe52691)
(k 7 13 0x11346c51c42d474061289a1c89a9e7e6d13e5ba2428f1b898b729c49a274784be44042465b0b8992951d0b7a8bd4550147494966f58d894a027f81c5c8596e40c932067f27697ccc4ce060dd26918490b4a4569fc94bf499917398bd345262ab2981a45eb07)))))))
(br 129
(br 73
(br 131
(k 6 9 0xf51ea879fa9d18615b2584ad4274be9104f369fa2b471488f58791f46c9d0ad92c256a424f52132b32582731297a892b26124256a7f)
(k 7 10 0x628ff2f0b526a7ec04449f24054a731fe5e334529197ca761e87141608fe252c119a3fbe63e252f919ac187adc336022b6523f4ad2534d3351209daf99b0115a5aca56647ca0ab246eab010a4a76032f21e649015a92329528b0929a6aa29d7c89ec75291332d676979cd8327))
(br 97
(k 6 7 0x4fc9390949e0e6b16e3d5138b9135264e7f13f83a2e12307358f924ec943c913fb148b92745cd62529ac5d2709116f4d52cbcff01)
(br 85
(k 7 10 0x43c4064e6b2828791d7ec7c41ce73306b1fe4e8bb345b843e0f1f20f333991f2768fc3c35a3efd14a83cccce2dc0ada6d7e532711b246025353f94c5c4964e495924a53587be4929274ee1e4959248c1cfe9d)
(k 7 9 0x16a3253a336032f0fd4e8fe16ab13153f070c131499a74ce4ce0e304f91827c99e3eb706b13a7f948a519af9192c10c97ac1e3e4fc731fe031722e09b4eca42756b39c5e3e0ad4e90143c5c4eadcfeb3))))
(br 135
(br 89
(k 7 10 0x47c6724c2254a1127ca1d42236a1499fc24c499424a9fdea22e33a24559fc3ba0e933eb04508871ed2a45e024ec19d430b47d122dc5b49b3414b474f9262b6ff13e49d1d174788f13d4c5f2935b8a3a224ed4a9f1f2b742cce23d071079d90755c7ce618641d574714a559871725222266cf5317cadcfe9d)
(br 97
(k 6 11 0x3d4b69d23ca71fc0939294f1104ca9e6af54ea7c252714e88ca5249d299e8639a85398e629d5093d14e55cd622f91ead116a48a166281ce8e9f1f2870e68f4e8276027349840a754ebd)
(k 7 11 0x27d3b3344c8989d44da27f0f59a92a4d511287475e909071a3c75a222a80cecf58b898a95097c853af48fbe59a73262839822248fa76736691124f3b232ff052a0e634ecd53e4c46d3344e838a444ec644bd4d8094f09368a73d9cd7a16ec10fa2f4e2227193150e4c427e5f3d9393d4c56e9d26241e76938594251f899fc3fe368485f254a3a0e939c53a669cdf293)))
(br 63
(br 89
(k 6 10 0x2dd0710198894cb63a7ac5c3396e2ac3d5094e9666a4a62e1fa8910ea13042ca2a9d336024246196b292761ea9d94c5c4b5864956a4b59af9568932542561680b359327)
(k 7 13 0x8091d3d5014aa6c3d51540636c30e6898910954eb2485a128aa4a59626ad49889ab5490714955b2d6187344c41ea629ac95565e0ad5ac4e8e932929692d8bb0e36f91ea16f338e8a5808a3a0e0998087cd1c5d4889164a964e9330c41ce641e6649d0745e36ab4e822b2711b7c91b94c4c4ec268e47d278e90980a4d6ad1))
(br 57
(br 147
(k 7 13 0x46d430a58bbf45097a914cc8391d20ed194a326489f11e38af438b44da0e2d1528568e26d245f2930f95e89f142d1142f90da245f2bd358a12f54e1b526c30fd8facc2549d93aa6bfc4ccfd8e94d7fb44a3992f94987ec7d66c10878f82f4818fa7d3a2742757b016188cc753505f508b1286324249d80af47fa02d122a51e9a455254e92556be526b5)
(k 7 14 0xf92f5262f5872f0875370e4f9f21b4f95ebfc7f9331b53a22533668cd30c33bfd6a2ac99b34214bd4f92655a7424cab9aa445e966b538859a4a7cc24ff0757fb0484986916289f982f530ccd7ed1c424f55598616b47598ab13a5aa4da23148499b1f7c8f93445aa7cb37fc1c2ad3a8089aa44c35388897a7aa9d361a280c74cd3d5fb17))
(k 5 9 0xf94cd3aab1015a8d1136bd0315f3472da7d3a17a7ea749153b0c23efd4e96ab3)))))))))
(br 135
(br 83
(br 94
(k 7 11 0x97cfc1ee327aa749e8831ec7d25e94a16327ab044690647aec264818c8997a836ab445e62f51ea3d9f273549313e50720e9926283a057687067b3893cf4ad24f197c84c9f4811ea8c9ce2ea31317a838a7632212f513fa2a9aaac66163e45665e238a9a7e7c9c4e7199e84be9a9ec6602cd)
(k 7 12 0x19ab3112569299e88c912879aaa42b54666be416df24f4549f29d438674d59a1031713af951866acc495299e84c4899ea32879aaa410e51cc53af9b2a847c93a224aa90992ab5192b33d548205831722ef95182ad433d3e59b111462ed3e26a1424499e16cd5992f0c15462ea326a8b91720f2fa88aaa333f2124ecc6162632f20f119ea1d52f5))
(br 98
(k 7 12 0x5e88dbe626294bd9788717b2f12f89a4c2b48992a26419fd5241d130e25e9ea875d8d11f488c54f91f240e4a17e6e8951a7c5292f4f88740c9ba265b67af92cd3a40cd11429bbe546b70b334512237290e311548a144450af5f2253371295e9f285107819294657a7acd4f23d48ca129f40cd11264a5099b9093d506a90a91e454c2506bd9793529f2920650c046891258d1b2fcdd4697)
(br 104
(k 6 10 0x8911e4b88f25d7a7aa069d0bd8085ea5c8744ca34e95c7f1ea5e8f55bc2c25e714b8714051e20e8f20e8711e41a5d7a1c48344deabb)
(br 89
(k 6 11 0x66a5c5b85f20ccd4ba74339113352e25cb73353b0b0a599d1e036b049d818f3295b90e23643cf4cd4ba4c8095a25210f3744cf525888ad4060645dea7f)
(k 7 10 0x40c4392ebd13e54a245b8bd2a52e0e33f45d1e9d13d7c93e22a2de7af91294789acf52ebd4e88ba6a9f12ebd8095c18283a3c4f49ac04aa975e883a1c1c67a5bca5524953744c5e8f3014fa4c438b78b88badc9e93d4ea5d52041d449d9aa5d7b0b05087f46526f91770311741d76bd4788ac44f5047a75422a68749be449977035b9112f44e946932065ec053ead)))))
(br 127
(br 81
(k 7 10 0xc6a727c306969381de1254b153e21680a84808910ee79a4b152e46d2725e4064e73203232025dcd54ebd01d65a778588acdd5a0c7275389ac6d2709f29e4ebd62be45687aa9ea24652d08992be4919f35162853a8448d4f27e92c52b49b94f4b8a84ba8426e2a9a9328caf60317)
(br 93
(k 6 9 0x19b1112d6292625b137aa7c41d176296e3d54ea90935698af923a95a36534999788dade2644dead11a222e83a458a2b43367f0722666c5d1e3352e27a5165e6b3354ebd)
(k 7 10 0x2f5229d2d42f58a28497af6029f12f274c15ea9c6893da48ad969fc7c966cd226284bd8098a18aa92d4bd4996e149809e4628b35bc4cfe0f5549f27f3354f1b0c55e8fe18abd488a9202d112b50a021e58a53af65e3e450af44fc9fa857a59c2c465095ec059a97)))
(br 131
(br 93
(k 7 11 0x25a88cad0313f1b15a455291118aa529b10b7a8bd62cd4da22aad315233f088a9cb59f856c0c569225aaf51e12548b1495a369fa9d3f3d048c44bd539032f51ecd22e425a223c62a7c28b1153aa4a4a5ad114e4a4da4896abd9f89752462c96072f)
(k 7 12 0x34424d8a9f0fd2467a0c9a4aa65ea714e9e99b1b142628629eaa927dfa3152213a628b32a4c54987520c50a46173f14262a7d0e24c1fa5ecad430b0ea4f922c529c53c9e5e3e42cc3aaf67f0b66a5c5696a488939ae5e1669723c2d67e871a256cbd26147548919ea7c4889397a5d8b03))
(br 91
(br 139
(k 7 14 0x20244a9cc534444da26296156cb4ff2714e18a53cbcff1b07f25a896894212d689fc4690a4892d3d5129f628f511260cbd4ea314662859ab41dd46c51662ccb3013fc0c5151a7e99a534fd688a34bd8a27c4787cd2cfead226978454fea928c8f0b69fa58244d32f4db465a2251913e97b148999a97ab62225e7725ed11133fab48f10197a6e062a42b5254b6968923c89a7deabb)
(br 151
(k 7 10 0xe280842546c51470b40693270244c9a4a8d8a3f6031b13d23684d348c8778dbf69206560ca4629134895b4d96aec28c68a5c68b0526182930fead0fed1808a325c4ba4c7f62847a24a50be424eec52128e8c189b457703)
(k 7 10 0x4a44fa5c94a167f09692f2362a0285862d3444cfe325472907751c2e92d10a12b53a628a35391e244c92b4fe31423d0a4994253c553ef913e4048089d56ca4fe0ff012027ca52c53b82755b131233fc051f03)))
(br 83
(k 7 11 0x1eb1b1ea7f0897aaec4e9824c4f58d92e2f5115dcbc26cf5224c14e423d834b17a496227acfd771324e8d8464f54caf576cd10a2b62246d4b7a88111a4086920582bd4784490264c9c889034b08940a7432692889eb1b10b40b065ea3)
(k 7 11 0x15aa3060d2d468d91b25d421472746d7a0ff131132b8d6a1089295461fd3aad81c044be06215033d49792d89aa4fe4b8a53e491a72910d6a90fe3b90ac910a818ad2762251416d37ada8ea59695b7aa2546c508d535353f49a936183513bcb489a469aaf4f56884d60292a8c808a932481c068b2f1124e53a3d49b9f88996c4d8abb)))))))
(br 128
(br 94
(br 76
(k 7 11 0xa70d12853e538a793b0445d1e27e0e1fc4ec8448ea33353aec918a72ccb6af07ac3c26e668797d150fac11769710b26e265dc8d4ea321e5a8838931ad66811dd5e2054646c418ef0b4b88326a711273ba4c93907999ad16bf)
(br 132
(k 6 9 0x41d5e6295a274c117681539ac4dd3653a8c59b343089b42cc548859c7485a674d1464ba0e59cd502bf)
(br 140
(k 6 10 0x234af25c2ca7446d665a8479a53a17f0f4592351887cad0b46c85a36694ba8443d7e13a49afd6a29d7623c2cd3a6b20e27566bf5789b2568dafd2e4548da5d468104794f0f89887a859a29d46c1)
(k 7 11 0x28c5fa444e976518b34555e81142c10bb5385da9c5397ea340828d02a72ccc52fd3a0d6d114657b152222c8aa4660a8c8da164da5d42691a2509360f551a054e29c489a250a6d2e284813356629cd107aa3d421f536c11825788166accb212ea109751897508a11f582a713a50accd339))))
(br 104
(br 87
(k 7 12 0x8a96655d27919acbf4c9093249913248afd4b1d0d6488932ec9ea4e44cee49d23839ad327d1928285160e59925092ae23e96c929699132913583b86b4f91f2311e7b24229a6b48a8b07132b33cab44e4b264825e7a8323c87a261ed0b26a9990accf21398bc4c90cac1649990acc9393590c1cd646c35cac59c2d7e9d)
(k 6 8 0x1058da5c5f88dc4d056092b20a4257f1b4b83156f1311b075da4c958792fe362dca72949960889a248ba1e7917e994e9131928d046a9cd6990c61e62e14e839ad134ca7576f5))
(br 89
(k 7 10 0x20a4b916a10cd4f6932b42c9584bafccd266170f099909171164bc854221e4bcac334979ca7b217a8c12ae4494ecd09ea4e9d5fa2c4ea7a90a0a4f5929709790a0a899fe931b06b22ecd486b645c1eeaf21899352af2117e55e4299858cd2fc93a729e913414ff4909942e7b218d8bf334509326b49cb523262a4e51e37210cd53c3e56af)
(br 79
(k 7 12 0x41d1b24e23313579ac5da9c8da4e13b1b8cafc9b2369392312e4994f1b8ca84a694d2763220eaf64b1450899bd533352362266b226c55785791660d2c9b17e305371b5090f44c4597630537330bf98c6deb1727aa6a0a12e62c6cee43c9724e6092f49509070d6c55786d0c13392f330cd5098a3344d512bb53c3deb2b)
(k 7 11 0x2847a92b0b7358ef1341d5ead0ada4899132b52b55e232997a88392e9327542bf14b5688f14352a0e6b0d6bf5783349d5fd25422dc5291f4b26aa108f46e0a90a9626f4b51a6c4eafdea28c56b34116bf4e99a46c9b5185fa6d2ea109d3592341e2614a6b10735c255a0a5a5c4ca35391b5fabc46c8b5f92e668a5243072829ac8d5e0a791d2d1b123a5a369b51bd50317)))))
(br 98
(br 137
(br 87
(br 124
(k 6 8 0x5545e8fb3d1473d9768dc94a09079ec8c1ec6ba591985cdc9ea9a879214fd3d7e93d3f54d2f68b2b)
(k 7 13 0x23d76344f645c9f3454a0d2d127e2a1649f0f2ad59d241656623c47acd7a40c4f95a2b4c6b302bacd26479152cd4e2ee0ebd07ed554d516b717408fd17b4513e27c93a288352d341ecb3498b34fcf5a31922e10345d026b4f88523c53a2e8d5988524292a744953a54dfa1ee7a9168b248a86745d4a4dcf60de42d5e0e5988299d174182d8859e904a59ac919ed4ea9))
(br 93
(k 7 12 0x13af922e8109d28cf2bd0ea2457a40cf50933d552449d452d13053386723e2e48e0e9f0449a4937c90309b99c5d02112f524d3e1069327c468da488f29b68adc52d334fe2e2a5ea2348110241aa57aa7)
(k 7 10 0x3e49f1a25e93e8d89f51df27f0935f91b53c3c51cae136bf338569927b0c999a6d6f030819ac9ba069b33a3613b0f0fe13e852dc6d4ea91924487911b3aa2450a1e224856498df246d521f2bf29d7a22432489969ac5fc6d3ea3)))
(br 131
(br 93
(k 6 8 0x242538f52f4a795d7c20a9f7a890aa22467a6b5789f11e4f94e2467a6b5ec8c0f2bd9787929e422260a97)
(k 7 12 0x5fd350514ea90a7908a98284860a735fc6c415522a5122331b1f2136bd20a90bd55253cacea2a4bd1212f6b71b4f8a917f091527129d222a4d14848d94c446572f64a5c2453d13e1e52264c84d6414a3ab72117a90aa29ec9c515412f54d908bfa88913f44fc8435c8e7b63959052b721081398a7244f62b49149afe36534d12f45997a3f5f33d1f2bf0a2cacd613d516c66b53c8616af))
(br 122
(k 7 12 0x5f8b3578d20bb4bc145f8754bc6c5792f211235792b4b9465dc5cf34913e5ba2e2ce0a4152e12f055d93727d468914e2fe0642e1e0f2bd1022ccf32109f8da06bf4b85e8b356e4242d5b5fa042b717408975e966795797627c4baf547191035fa0a13e1034959cb55e4157651b244189320d664dc9088382cad3e48495a0c64acc4ce0a56e4264a6d2e48cbb4cc485119990f4ce568dc148da8d4ea9)
(br 140
(br 81
(k 5 7 0xbd26c2255a4f91b92afca59362a44b8eebd85cdc24c87a1552a7)
(br 95
(k 7 9 0xce2f53f1b0b70f2563592685c0c2b6539d63620675858bd40c9691b28a675ec84294f229d42fd14e85c3e569706897aa78d83e4ee8193759d341dc973c89740af6162cc56a94971ec2f54d5392128afdad94d12ebda39ce56af)
(k 7 11 0x23c21e8f57cdc4dd5e8310b5790313787c2cbb4793613785c3d66246af2ec2be6f0335cf49594d5487ed35a229c87a748aabcbb09b4ad024acbb3ca5d7b2f15e106a92ec468a541abc8da16ad92d27ebd58cbb41a5e5640c56e569712e5baed3646c3cadca911a2355a46d3e42d06af25d662ec95abd4f21)))
(k 7 11 0x11b10599a36a70bf8da069d09329cbf8dabcbb21e4b85397f1b11b5fa422860a972ee924249ebe47c93e3e54ebb2427c90584a5d7a424f914584a0a25ea925e3db2643730bf849fa48cfd8291b90d255e24a8f29a3e55ebf0718289b90a5e072b)))))
(br 104
(br 93
(k 7 11 0x11922e4baf44bd3d5e9232668dc15eaa715e1fb2f2173d1ea82c5d1e2429d2429b27a82a3d2e1fb3d13a48836a0c810da8d5e83aa7a9927436a35ea6b53cac2b54d3f55e4657a17a831926112e53a364248c418b33382c1c516327e921858bd09d2354e5bbd44653a53abc81a9767358bd08eb391983abcfa20f05106b70992344191a9d53af66313)
(br 133
(k 7 12 0x29c4eabc4f44e55f132fee293234690a7548bf40d3a294ad12b7ca755e511424de065f94e29d8241c45c4ca7548ad11e9d0a722e271525689be49fa32536430714e47b055e750f253847a0e599e48ca56839acaea9a3b859d5e7b135789bc0c9a90744ca723abd7e990755094e4bd3d20649d0745afc5fa9d3a2fc598ee5fcdca713d2fe3af50d69ea425fcac26eb31deaf1326a22c8390c1d5ebd)
(br 138
(k 7 9 0x57d6c6b0af35a9c4866e29c9b5097e1ec90a0a8b83ccc4156653949838fd2f519292498915097a9d1357ea4a8cabd7f1b14e29d3a29c5b89d539ee1e43c4f9669314ebd3f9371fb0720ebf126b7458498fe83116bf0feb31ac9fa968da9d5f13)
(k 7 11 0x831ae430710648536971079791d9ea3c359fb1324a83884a94e24ad25939077e85299d1721264a5d36bf25620b2b4b87a9527b1524b8e65e9eb2b878599ac3d8509ee971314b8297e48d4b49cd72b578a14c487acc3d55264c141dd2b4bafe3641cbf21250c151307f898a11429d5f864a56a982d245f884afc6b4e91360af43048e942a98289d5f8c135bd666a7))))
(br 122
(br 133
(k 7 11 0x2b44aceaa10d6a701bd5f132728cb367e8d8cd2fca7879132fd32b304655b37479374d8cd598974dd7f0309d2656615e6b17657c4c60966839e43066ea34790727495a7e1e53a831d44659ab31469b4b8b341c9720e4b9d44c53221e978ca929d5f8772cc46cee59cd466a6687cac5d91966cfd4ebd)
(br 93
(k 7 10 0x1192a4b7133479212f52e11f172de2612f1b12f2b2432313e2f52f3383a6c648a8c14a8a329ab35122429accc8c86d16e6acd4c8465356689ab3666121468ff5f20f359ea657a48c4191b2b13d4860e60ccc27b079983d8ce83ccd2b8293351cc552a7)
(k 7 11 0x89aa4257395ea3c54ab445e062857a2f4a1a56a94ba6c2c88b97b073c93513efd4cafca590f0b354cfe260a97eabc2f59a1ed530f9584c912cd19266acc147354caf451aa63609b4bafc89a8c0898d96c7f669050fecd60a7c262609534ad4339348cd30498a7532bd13f3d9369591751825cb699e5705226a35084e9827f35aa666a7)))
(br 131
(br 93
(k 5 8 0x8f1f247a4c41882a426746846a7a99244469e51ebd10941a46af)
(br 133
(k 7 12 0x8b2bc2251627f1957a0cc912e578af59844a74b52847c9d4994591b25a97a371909145a857abf0b32a4cd398484f95269ab70a6c9df2a497abf4591925a9ebe42f68a2f5234901be7f6b14f6356d579e94d2f6922fc830ea6faac855ead)
(k 7 10 0x9b27c3e91250a2c25c8ba4af42dca93989f2dc9396ebf45ab424cc98d8122a145ccc2862e5997b1b5f845d212f6668b17a2f57f1b1168dabd5b152560cecd0ce5eafe361f22857abf4b86b0e72b19a5fc6d5ea7)))
(k 7 10 0x2b4a108b34cc425a88a2e2e26e06892365195ea708b9097a13d50c85257cc54284ce5b97a292bd07550a62f9518f957c2c13ebd8d94b2bc7c97a45c3c7c8f92f55a214a124cbd29d3f1b8a89d21eb315af929e25e560cf0f0a240ab66f0312e4dc97818a3274a6ad45186745ab5f27512e59851cb5f210f2b69b3781a6451a6e3b9153e4ea28c87cdc674e89d2bca353833a9c750eaa14baf61719))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [] [107, 105] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
