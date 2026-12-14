import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1`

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

def rootR119 : Nat := 0x2000000000000000000000001800400000000000000000000000000
def rootB119 : Nat := 0x7ff000000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([106, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 97
(br 133
(br 99
(br 86
(br 68
(k 7 11 0x1390c9294b794d146691916e52ca68a0b645c4cf78a8a32ae3aa112b9494d8ca3b03094aac87a2c44246ba1d4872ac99368a322287548a2a1c52a8ccd8c8874bcf744c52a8e932d10e4ad564741e4cd28c669a4cd3f4b54b5343c99a51d6c2acf27b99a51d5e52f5)
(br 58
(k 7 12 0x50c8f7aca4a68a19432117b1d0c92668647cb6c20f34d8083c947214152d20a94d16932327e2a45e9e68a1564da842191677908ab26caaa2c3ca3e5b0725219b5596be4578a12644690ea9b08a92869315)
(k 7 14 0x17d1aa328650a224a5ea8b055d0e5a20a5590e44d332d0bd9bc747fc849a2731d14a59c84c2486022ac6f0bda1c8c3791ab33e4688e23353255c7cdb4f248a96521327cd843e52254d262a7f051a048d295633385e9eb053367e334a3578fb0fb490e62dd0deea7)))
(br 104
(br 142
(k 6 9 0x93244992943aa84578c92654a7d16fa1a8e2267eabc4c2a4af9b849aa4992867f0515224d325281166f50d0d376794d51c9bd5d12a3)
(k 7 12 0x3d47b8855189fca60a525578a8518a13d6864a535abaac489154cabc87992a5ae9f44c99e55887922a14c6525253182864ca5ea8d15e549422248b1134145ccc32146a842bcfa2dca746ce4ce264a912134939526624a5ea8d1f4ea0af3ea644652951a42a580d346791226444a8672454aaca4894884c9364d11e35ca40d7295291355a25932d))
(br 80
(br 58
(k 7 11 0x44d314552124298be44d98244ca494a0a8a95d989ea8d2b2306624a5ea304932bc579ac33a1c57982a33ed34608c198895d262a2eea6c8e52bd2562b32b26848d64ca4ac5487a28d82652564d988f906a218e655c1ccfaa8c1113394a5eb2d055cc4be1fe994e45191f59679133dd131d)
(br 128
(k 6 12 0x439468288703d9a902a3139253451566a79a692320a51ca6ba0f2a541e427d24641e3223c8760af444945828abcac9b90c749494a25e98a72671e6c6485194e452ca51621d5ecd)
(br 72
(k 6 11 0x1290d6678a71ad1a5e8fb1525233e5a8913f3de2a949154a4fa8e99a19d7a4548996cc47c8a5136cf41e5355)
(br 51
(k 7 10 0x8b1299c9ac26e2a2f5f24743bb354a3354723a87cfd669311a234cd475323347d2360a3057a14a7d13252a148d94a9c989ea4fe322333f8e96325e8f21c9fa2e56cf2baa693322e26465296694d87896a528d0f59fa26949f48ca52cd9c87b8cd52b3c66a663a89)
(k 6 9 0x29c5191ecf08f28e329594e0a3a694f190872f4c2f51ec3c4fcaf22d1a184731e57a2259a0a33369b193d61e454559434591ecf055cfe26669317ba263a59)))))
(br 83
(k 7 10 0x325ee324c13ed24204ce60af428d321acaf6089c99d0f4686743d7a22444a8e3a1f48966c64499821467d5799a0faa3146815ec0452d0f5e88f215824a4336528d648bd2671d4a4989d4989668d5487528c3a992f733512f5)
(k 7 10 0x8aad4c132460af44ac913269247475156913265a890b5335120cd2ca265605f15eae5355733a263b1908960a562a4898e8ab2a4a514a55a2592f513219c8b0fa793354a3249ba4d035a982273633057b0106699cc9448990cd44c3c44c76321130f20a4fd4b94b25ea126b52424a59aa50f243a6602b3)))))
(br 87
(br 98
(br 144
(k 7 12 0x3c90252d1b590933c893649f4a7a7a83a444693f0f23ea941deae8396e8d9487d116a52462e2452d3ad6ca7c0c20c873448d3e843a748dac94aab0ba20e913e8529dc40653074683a9529cd34518a5a5ca48394b170f254a0e59a1d5b45)
(k 7 11 0x11532539115a29154890587cac9e9ee838911228f122a35e8a32b2a4c569a5248794648cf4508f248ce60b2308d156a52493522f492a445d4ac9a2834c543599241487acc1ca548829522689a4529e5472d1662ae879e67a56421e1f4f1063bd5e0a50d7e4dd4351887cf487922bf21ea39a84569ebf0a3ab82fd3e1f3d44d0a454a2be44e90e46acc28c91aaa0287a969729))
(br 80
(br 58
(k 7 10 0x16f2143ca30b651894b44a288d1f4d3491464788143c648715232948831cc41883b18e65f2529f90e4255435102432465b072ba5684de3281242ffa687f8811dca3acc644dd07ac9ff5596be4a6a5ac1)
(k 7 13 0x27241ca594bd456a5ad10d1252f5418a5488a51219a877a59f45290243b36026b1f252841c850f5986728d021214ca52a58e9292949925287668b326a94a951aa7242878595180e75758e562055b4910e40b449495643d0f198a820646559cc55a0c34ad49183869204a490728da252c9aa5a95d6632877c8469cc46a0d669d))
(br 104
(br 161
(k 6 9 0x4b5212422744ec848ec3c8ea8e4624251ab50f2c31d8a9444d62e22d0f4c92d0d264cd5561ee8b0d6b794a944a52d3f9464d43ecf61ec1)
(k 7 10 0x2c6abcb53914648aaf3d2429c848c8e7a2165b4727255d471f2919e8c92465b4b25a276422f4ac92948ab5f22572152c9692b9092da59ad4b5512660835a647ca447c94a43a74ce22a7ca644f5f2916588aa44a3a7e9ac860e2473d24687cd43de47391154e6b63e59737519f445e964166e0870552d2221d05079abcf61e23b471264ecdd468f))
(br 86
(br 44
(k 7 10 0x994ac519eebd11e11e7316d4e1468b0f28f3a94428e32a494b48c45945a5cdd1e16c54a527311a549022fd325fa1c542462a4643a92729a29454653d556430726e90a520f28f8a88f9e828cea2467b214a6aaf913a47443ca4abc8526b3)
(k 7 11 0x12941c879291d696f908b2f94a525212f43a8fe8b24690aa46a2a5494a42394e28cef2322e4ca52a5a5d0c5191541cf95e9071f294a8d16127293e428cea5e90e81116c92180eb557c94a670f9274f240a8c52d0e967d1233c87ca04c92194717a5251940c5494a94466b289be6968f15751652908870e24090f3721921087548f27fb094721d1727696b3))
(br 122
(k 6 9 0x4b502a513a5493283b2c43d1e8394a1f42657a8f60a9c46aae10e8b8ce7923aa922ec93f84c97e3cc749ac661eb3)
(k 7 11 0xcb27aa713f83996107072954f5516a87a3ca594b55e7a4fd4baaa3a0e6418ce49d5ca787acc5391e2d453c3d66650a5264ce4dd468388343c19e1e9d5990f13aa321e529669921e2d946c1539f4478cd5160e6094a2dc81122485327713aa2c1d9629a81243075f93728ea1c3c3c843cf29d266422349366d5ca2d2d6701))))))
(br 81
(br 135
(br 101
(k 5 7 0x9b8989d491a3298af68e6726220489338d11a244cc4fef7)
(k 7 12 0x60ce4276321829caeabd98d1c5098a68843a848f60cdc8c8c5226629b93527b2315a47cdc628d14797e26481274c153cc57a0f99eab46091319316222634b29f23183377a94c4d53952e329488ccd45f94b53cc57a0a5306534b08756cde22fb11d448c53450a3e45f91689305424d5150d153c8d1d1a20fed160cc57a2465590ead316224c45bc745bc8deb43))
(br 123
(br 86
(k 6 9 0x11d10288cb54d252a525e51d439694515294c766f152067a97a4a489194bd244ee53c8c90a5a4f626f9)
(k 7 12 0x2628925aa125ac51126898a50937ab87ab04a1314ca48d4e4a44d9a252543235e87da62890fa98a8450912c50bd91bd4eb3912d11654cf5122fc4ea5a891365fbe437b3cb6a5b3150848e93354c48aa473d10e5ed1c4499f396283e53a5ecd44e97b1528f2d1294499e17f4748d377ccf5a2910a965aae055d1d12cb989422629eccc5095613240ccd7f4f1362657e2951250cddeb1d))
(br 171
(br 96
(k 5 8 0x11f1907d8c87d23dea1f4f56887d22542232a73ace43d66a19e6f1d49911a3a8fabd8ca5301)
(br 150
(k 7 9 0x22433dea50937688344a59b99d131d1ea1dc8f448a2a3b191295b99ef55087aa258a7519e44865294890ca44b3d8a295153e4cf68a442248e0da40c5436a24f94794b2ad4d0f262912a50ea44be4eead)
(k 7 12 0x1bc4bcde455352022955a44ca6977506895a7f17a1233555a3e2e294b1c5456be41a280a734b35996cf338a512956be4ee284689124a4eec55b9e4284f52b4205ea50a6c67b44de284ad0e6224b6a714a348f53a8ce8f0de224ce9b0ea29d22809ae961fd5626c529ae6e9d)))
(br 129
(k 6 8 0x21c4cc3a9134b4dadc2864607562c8cee0bd33c8d97472520d7014e64646529528a5969390ca5ec058337)
(br 153
(br 51
(k 7 14 0x1f4a160cdc5e9ea96afc13af9224c14b4f5a59475fc4c28e8ec54f92244c8eac14b54248c3291d8ca848a9f2c53457a4dc60a9dea1475ec54a508150a257e6b08d448ea13c3790e594e85d2726922475b28509122269b1d2b65a2d73745d677a85b4dc53c8cbf5ea6c48c48912bfa3919474a6cb66ecb)
(k 7 13 0x1fc872fccb14d8b90ef516f630a14895a112c5404912b69245c877aa2c539967a8bd050a9e4659808f51f4539193d4bf27a84ea0a72dc6f2c8f927a8443af4cb488a71967f56a747a8b7689422dd1205f50912b73a81959f612fcc5079478bf33cc5328d6d117e5b90e894886f45c5662a7ca1d5b2d0f55384394ef50fe4385b53af602c1))
(br 86
(k 6 10 0x3e4a50ce31423a75f225e9ca526744a8459e46454f93caf44a54a29e467c8a7116878ac444a54a4e52944bd43b9592462a1d47f7c8793154a23c8b9fc548da2845b4099c40a1c51d4a489dd132d)
(br 128
(k 6 8 0x2d4a50ee539194a4ce22c676786716582a114e26e678c8a7949290996794a29d83358bbd41464607acd62ecf28f233384d94e7f0a1348f53aa3c94a1d82bd)
(br 72
(k 7 10 0xbd25a4b454c467a8925a4b6c651d63272a3cb6621dc2394e4392d278cecfaaa844a53a33cb1a249da48f90cecf5e8a13e48bb3c8996b444e88b22f630b29da4887888918878a9e48a99d7a11c894e444a628a99c35b3e5ac5)
(k 7 9 0x1316898b2d18b110c52256e19b2f53bd43453a608653fd126788d334449029d53a847a860a9cfa4c5a233d422358abd2324c460c657a0f930632a1314899692d119a6a5aa10893056e2748ca26c153bd47a8fa628679834507798cb4f550af67275)))))))))
(br 123
(br 86
(k 7 13 0x13d4b421d364989322a872d8909228729ce645489222f93f964a49599ea3a525397aa044393629c8324c6f308ab21e2223b394a5f66d25a4a5ea24294afcc224d039e88788a2c649121932145692b50368b3374f63a0a54c99245204f99686d0777c8b33d94b349688ad248aa4294a273d4894d20f3d1227d88762cb44b6c24a52da4897b2e7b15ac8abcb422c7fa195750ca5ea4f4a126e9ebee3aa9)
(br 98
(k 6 8 0x3d444adc7ca9c29e72832424e5ea32e630f0a1112b7438bf45a4455b24419162454e48498c3c96a450ea9)
(br 104
(k 6 9 0x214f513641a84a505e90b3d87a9c4388b5f8993e49143c96b254a06b1cc9896e6aa121ef553a7448d159e89ec849ea63152b248cb68e0f54c4d72d0a791cf5924a4aecc465cf61ea9)
(br 122
(k 6 11 0x14e4cd433909922459b3a6233d431d14a918a529e630f08913136b254e0cf3943d42cd16e4c5392f5424e42259287cc54ec101fe7a23662a76489fa6c6b14f312863a47465cc61ea9)
(k 7 10 0x1169d22a8889926e3ab50b245922ab23a21c8188843c44816085966a9c1ac65bee3aa913a4d94e51d393245594a54cb51216e9d11544ad494aa5973126a9689d9c8b69169d26a8aaf4b68cb2d488a50ab4899a41e5b474e50f47662a1)))))
(br 129
(br 91
(k 6 12 0x26c8f3144d91e5088ca7a9b2848f4e98b230a14d89ec1487334e64154d23a47a6d16890cd94a944053625a7aa1d42c113d448aba1e8ea25523d5822528cc3ca3c853ab3)
(br 51
(k 7 11 0xad06d5697f3f08f56c8ccf17e67a9487a4223a7919f21abacc5351267894a333f48d5a13267a854a0a14397b4724294d5cabcdd66cd11e21e8f1392da1e8750966c10c52e8c535926174792466b2853619490d5d662244499ea12cd0ea9)
(k 6 11 0xb34e9fc9b658b51e51e5718a0d6d12b444a844849145b165e1acc5658a123c3e91e50cfc569428091e8b5a8a12b480a959a771011a2a928444ab65e304879cd1e166cd2759687)))
(br 135
(br 102
(k 6 8 0xa39126714ab70b35ba4c3d55a113431126750a1c202449ea9d59890a52cb3d55a7f14a1ce7e284f52f53a21c892322de62851fd821671916693166a113136bd423298a668e49af4cea7)
(br 96
(k 6 9 0xd1284f515255cf44c54217aa6cc53d7ac14236da2369a26b0146482a6ad105b539a33d5e844cf62214e4e985114f5ea87)
(br 78
(k 7 14 0x82a9c4150614f4355c8cadce628633afd16a1105538a721cce1f28ab44febd26aaa8bf21e3214e5bca4465f244a1e7b110573fb2c9ea028c95503cd5e9b195093d466222dd150ceb365d64284cb4455a2fda222265a267a2ccbf8cc7462921414a191622ccebf508d1414418fe33afd7a0febf65cc45666a0995f8599be0b598e887247059c8bd2a48711719d32bf98898afe32f5)
(k 7 9 0x142b70a12aa1c569fc5289356882a4c5fa2542671125088ca1e228b14e4c42ceaf3d339162625999c22d124f53149adc499ea3d4dea78288ca7a89232931a27a9fcf21455688da6a849ea3219e62bd06722e62f52327a856a327aacc899ec450ea9))))
(br 69
(br 153
(k 7 11 0xad10756afc2256a192894e8d152898b44c554841d5abf49d2445d055a9175f89d2350e1025297f170b5419230767841d9e8320a41d9e19b0743a440df075f90eadb2a8427ab72fd1229422483988b735aa5a232467aa58a20c33d525f99c19d9ea1821d9f5597894912bf106aa8cacf83a45425b55910e2257e912331d18aa906fa190750b355b2d0ce8399e41c8999d4a48d0727e83b355a26cad21d52f5)
(br 122
(k 5 7 0x898287543aa421d525696e5b14a2b59a16f0521cbf4e9b42cd520cd21e536d3fd5a7f)
(br 136
(k 5 7 0x569e4bf077a38772fe0eab33c256a13384ed54c54885aa2b59153450b262a455a87)
(k 7 12 0xd13149486f90ab45a9214a55abf0b516acd9c8bf21c8d252cd489154a52156a846899e19c8297f4d16b3d4498a0bf629a3214e882cdc5b95abf4986717f0708d16a9d3395a33d228750844a84c508941e8aad112b53bd24478d1314ad36864956529528906744a84c510521d52ada28b313ad12b45f99e41d3aa107754b16424c4194779891ed111ead152c50ee33d0e414ab4a48983a85232d))))
(k 7 11 0x2253abf11798a029b20219c81305ea132f524cc168a9427ac91131d32dea23a64a6c33a0da2a905fd251214a7ca74c16883e5a29d1394c5a233602c15e80d66694646529129d20a66a2e89b05eaa719610e5f964bd252f59f891bd4455973d4e81bd0f4323e5aad))))))))
(br 123
(br 125
(br 136
(k 7 12 0x4a54653956c111d27d4648a1e9d22a1dd22b52a448d129484eb3e6a245291af371af238aa8413aa92265a147231ec2acb2899eab444a9228e7aa2856947459782731744a8e6a4e4890fe4888751aa65ac503ea7c3eb5c4ea46922850f35c2c95d514daad9489118251a7caec3c94ab44fd4b56856d768f1328f1d448b0cdc67d8ca58a3a1e7f134755325)
(br 142
(k 6 10 0x4b444cbc91ce5370bd918bd247033d8a943c28cb5a68812a6470344cf413753ec2a331d1265cc4a399649c44a9b2f81c944be8a24e995e826b5b44c9d9609b5299f2f48e0701)
(br 139
(k 7 12 0x12fa5c94a28b52866a1934594853b04912d4a918a3ea8c4a6ba2453a1129166a864a51c9aa862b4910158468d264e146d14066a28b234d652bd14214b135151214cb718a68a8e8e28e724e452d855b2d)
(k 7 12 0x15f28a9ca842ced7272ad51cb45b94654a6224d03928a3c95420fe63a94a9136509524894d4b58eb71225352d285aea368851d343d9133d14281c955b290a9568ad34535297255094d3057a1533165c3c6ba6232c9ba8ea1928a12dca314a28d42d710e17b4f4dd470f6894f0fe51d0d3714265c955a53451922c5146d10892a4a3628d76895b2d2d2aca5233d29a4a846289f6889b3460228cc756af64715))))
(br 101
(br 129
(k 6 10 0x1ac519f4d744c7497892a44d7888a32742f5359ea4a992a44d64aa18eb3c324ad908a928464a74ad28a99c96523142268aad3262307)
(k 7 12 0xa967cbc244d7678628a992b3e4f112b26b95a35cad9492535c2a4f65251692ab6220809ae8b44ad4809aea30d1488896baa44493254a521beb2ad97c548aa624c5f30f14d0a3694a5124a6621a2c91597cab41fc5a9526f2dd129899f1d828b70c926ad4a91479b9295fc960e1ae226631d20e112a998ca61f33))
(br 77
(br 145
(br 107
(k 6 10 0x13f2fe40c7a95a113495ac1515af99c8a8a15260a88cbc60a962b6067b0284549d6b72f06d82a2b5f338fe1d482d7ceea3)
(br 80
(k 6 9 0x2728ec9498931274f59c89899c9aa4a98cbe034b04d24b151f27519a48a26c68e892ca4888cd7aa24759cd142b9453393a20ab728c8297b07b1855a0a89113519d49d9c8518a3678ef054560349)
(br 152
(k 5 7 0x68c15072b668ce50105b8ecb42663a3049d1464ea9602f5)
(k 7 10 0x33cfc81a227ad8c688bd5686713ab7226a37ace44f62228d3d818672dc3ca26a37ac747a9a2489130f259e26f522681b4672207250a34c93a54bd63a40c8aa3abd0a3235324088d2949d3cbd6026b2965667a2c61335d8ec9455a973d81851b4468a53015e8911a289ce48187f5e8eead08aaf6b301a484bcfe9915a7912956b34c114e3fa745e8ea164898e95a5054962c90a735b80a8dea7d))))
(br 137
(k 6 11 0xa14cc8887d94899a972950ab48894b05eb44f5b39113d4fa50dae528bce4448897a89fc94ad27ef52c89fc945354a44a7ef53e94f24b3f50a631d)
(k 7 12 0x1ea50c45171f29a8a2ab6522865e14d80ca47aa032f1a2808a4a0359508a90faad285ea2034d98c1642143251325491233d42f51ea508a13d5533126250856942c7274a37a97b018e8f50c1295ea50c045356f318bccc40563978a2a9a808a6c054b2f9081f55b2f8885351252cbe3b03)))
(br 85
(br 137
(br 98
(k 6 9 0x4c4c92942b4f53da0e3d4ad2843fa25472309c964f62748b649254b53d548a328a92a5a6d24a592a5131102767ac92b4f622e0e1f4bf222892b546f9)
(k 7 12 0x2232511d42cc46485b34cc73ebd44a5ea52e4a21444a8e62bf0ee444fa475494b44583bc8d1151cf512d708927294d241f8b6224ef251eb673e8a4a3a91cb451c45aead14a88a3a2b4f526292be42349d9295a7aca46b95b111239ca7e2a6631d3d8a4ca51148d4783949091a263b45112609f291ce48e95a2fc8e9dcb6495151131d23d1d46a1))
(k 7 13 0x24b1145c5697e92a3a15a5098aa30ad88c1e4e20ea1314d7031127a877568776b854cfc879e58a314a11ae8913a48942ad1aef51af3d0ad15a3ba868a444a18e887d1d5f7ac9452e0a14af587cc46b95a1e60a314d72860288d6cf6111449dc1ea6b1dcf244b142f444c74eea10a6284238b629a24eead5187acc41aebead9f45153d3eab44b68e51e8aa108b528a0c85453cb160f23))
(br 69
(br 165
(br 86
(k 7 11 0x4047725e830f5239453d4ef4314248deb0f0ee4e65a2bcd77c8a487b7ad0c819ea7d14aa135e53130a2c8cf9a4852b165a224a57ac5c50d5e20a8ba53434bd4315089adc92a73434be2e153234544fa260a2867b2965311)
(k 7 13 0x7aa9440d127aaa42455e3e4c9224770c98bbd54a22e8899c3b9ec649af2f43d52c50f540d4a18b2d1f4990ee41864ca4faa557835e53134550f54b444f93210344512b74eafc1eb17454495398b9257ca531317e7ac4467dacce24633c7aa962f0114a44c3cd7a1844d7e91404d713b0f3d8cf0cd5aa248a9ae80a965ea1))
(br 173
(k 7 14 0xad284f582897a0af58e8a49eabf8bccc10748abc64aa4f20ee91404c95291145d154e51d105a4a73015088ad0cc5284579428887f7a93914715284a1a0f2d14582c4488a0a41672f52f8829bc993b9e4a29434ca2e22aaf3d69aa55692115b2d10135c542a5930568c8c1a32118a56cb59218aad2667215a7ac846495b2d8b827b214e58aaf285f228a2b65b17888ad2669ca62a117e4fd3950bd63b13)
(br 181
(k 7 11 0x1f294c1ca1c155a2530741542a4856ca50f1525152f56c151d7accc99a5e49c8ecbee6294cf14b334bc4a6030735c0c9ea9a1429eab64217e56abca192887888bf2244e53d3e93922b3d6bab4a10bfa6bd63a0da4e8a53eb444c93abf0bf3e86f1eabfa1903445496bab450c9cd3c3e68a446bb47928a3a8aad7a8d7a4a865313)
(k 7 11 0xc52b48ba8494a2ebf105978853d4a183a0c8b8b74be0a0f52865347839ac294fa28a9ea927d56883aa4a51eaa2ab58a4bc474ad30d15424451515256c1462adc2634d515a219f4951543074187aaa480a0e7aa947a8f54b60e3d494c1e8a40692a11ea2465aa2a2a648f580b44d7232921a67a2846292950ab68a57e66314a1142f94445bc767e1f2d123a88ab48b8a594a3aa122e88b169f13))))
(br 61
(br 165
(br 136
(k 6 7 0x21e64a9cb59052f646274faad0ad3253a32552494b748b1453cf59c88928e772fd222454556a1ea1)
(k 7 11 0x2f44e99b490daf50d1a1abc5694224592b710135e47151ea4c457adf430d72864a98a86f591c3c9690f35e4a18a4eabe9a1395690f68abd321a30f4e57a49ca4943311424e55f257c9314e4c9192f50c92bd321f522bf14a244489f55e0eac943d5250d3110f579f53ad135c454fa45662a4868a764a7aa84a49ea2c8af3e9495086d6bab65313))
(br 173
(k 7 12 0xf506fb595f5ba860a14ef51eaa117a2dd43018eccc2864214e85286622f6224c4ad0a3274faf52669893f4e5eaa18ec4c17d5a50856cb51120af5285ae34496a3aa12b501444405a3053b891404649f4445152c891264faad29a2457a244eac52722b5014ca855e29aad18a509d42455a164d150c156e4445be27391427aa22d720e82a22c92227ac754f23)
(k 7 13 0x344ad284f51ea515432594925878a1a92404ad7ac84284c17ac960a404bd3d492a02a18eccc93c0c4f64224c51a864a496223242be1f253d47a992324913eafc16e8621ea310f64abcfad103d4dea30de3e5253d55f2c96e86ad12548a7228ea7c961e50d49514bf56a842b4b615a5951b5e521255395a7d35c8aa863b13)))
(br 53
(br 165
(k 7 11 0x1235f27c53d0c3454f2f27222592b705ba242dd42f9a4a4a7a8f5224cf1eaa580c5c4045bb14a1142890da29caf48a8ad191c5492864a9dea2253927c27522a3c94f55088313a54a7c91b249199e4954a9162c443465a31462898a1d4267a38609f2af2464a582a79c894bd448e5a29c52abe527cb442be5ac5648f96b92d15e6292950d1c4e89d50ce42a5a262b256f13)
(br 145
(k 7 10 0x4b5113d44b51144911415eaa30d732459e7313295eaa707aa26a94f864a7488a454e1929d28683a455e202405ea790ea911ea88a2546c50ea489394754e2f448d843ca268922644e3a80bd546182549228912f48d8497bd49aa8a96c1d3ea111a5e93a48552284bd4889d1528d1ae852454e2048528683a455e12d6b88d264bd9cc4c2f5226bc545e9226bc145797a7ac0546d1)
(k 6 10 0x2fcd13d60a22428cbf5297a22543018e853bd42156e1130151afe2f330a38e864cb490be44cc897ac76be474c50f58ea9da713)))
(k 7 11 0x7c888a2515222f943ab44bd0ea12228b9113e626b582d59e60912a197a7c4a6d610723142c1a1abc43d0544982112ac8c164ca44492560c462643d01143652be13ad12b6ef4921e80af51117a2f54919a4ebd60a2f6232f91a9c5f89d3054e48c3e5234356898a758a11a41b0441be542b7))))))))
(br 103
(br 129
(br 149
(br 99
(k 5 9 0x2ac3ca0a40529669014a4d62234719d2f4384b4791291999cd75f2424a65ed349956a1)
(k 7 11 0x142b521c5a93a48aac4f8a52a48391eab62818d228f04890b4594c1d42d318a334c1274476b29c88794a444fafd42122cd07922496304d69f19a93528c51ac689216291d4152150a4c4a542875499c5086d244b54844851150a1c66890a84c55499e8e0ab3da84c532c8f19633afe4e284b514d4f643694cc4868f4529a2d67b638381e596a913d65ad5ae8b))
(br 101
(k 7 10 0x9191917b3d939e450a2c438d1224a13164e6bcb42667a232233478ea6447602a145ad435e522434793848a3a8b24a9f97833912a323283a3a6ba2e6611262a7c24f2d24637a2cd6911a22cd131d0a322d8a4451d44b5e7aa90bf8e92f4382cca39199e8e48e0e246b31d4628fa9f0bfa4a4a9ea448c8689f4712267b1d9388cc9c1fd6651c8dae9d)
(k 7 11 0x3148c8b9c9d46a1142a907d35d3a9facc928d78c8d741e661a25fa1d07979191bc284d6d30a1aa9114f9294d602bf93a2c4bd3e5191628525466e648d6635c4b4491d496c95aea3139a48c52860292cbcd74b0778e94731d07918c5146a120a51a3cbf292a783a922d19e9294f6d66b13e80ace4eab05fa44d78888f0516334747b364628ea10d1a3c765efb)))
(br 105
(br 80
(k 7 10 0x27c4fc550125a406328a87b2026b93bfc19d467f87919c29cd61accea380c5c8b82ba6d152b618f214dc75fe0cd41a2c48a6e0f3324251866a3c9ca3aa37f8ab12d35a460e33419eb6297193d4d64da8e032303cd64a2a42678a92118e90bd6224a47919a8f2ae48a426399e024bc4b5224b4bda2afca2a6680a52cd1163c89d238f92e96391c860f2b1473398e10f119ba2e28b114765efb)
(br 98
(k 7 9 0x5fc4422ebf4891144a8c415072969592f7dc4522a722e83907499ea0bf48a566913a96a2622a51077a895c150744aac51a0e14b3ecd72d10735af522297172ab0525efb4f87cc5496c1d1110e1dd1655d2749c1656a9)
(k 7 12 0x10541d529311d54c448ba2a4464a7d17a27d4a1653a3ec7da7d1d54c643fe3283a2e1533d88a2448e0a55cc748e227f852cae0ef50f55592345c0811f6967f8ba8d7b011019592f7d888a0327203171127accd4613e9b0fa44cac8bbed4abf22e609055488a917abcc50a0a982a032b25efb4983f54a5489f20d3b1923a3e91d4ec9622107414ea4fa3a30603231322226d609054e890c1d0566cadeaa7)))
(br 99
(br 125
(k 4 8 0x345325492b50a32286234b232cd)
(br 149
(k 7 12 0x20ac108b0fa7980a94466aa98aa4404f54854a24d52d1111a587f9ea8d90868aa4c182907415013d59aa705e9638ecbd210ce458798eb360212396c849994580a52cd8392152d294562207922cb233de4474d6750c2474eb3316352cce458f30103499c8ba4835a348521d53152f6a5821ccebd608919dc6f19e7e45ca60aa1)
(k 6 9 0xa710523aff41d428b20a344f52864220e0e9b1424d89b82a223468e594fd03aa6d430544672224d12f5118e8a5079136a33ea3a20e8ca2c9b66a844daf60323)))
(br 81
(br 145
(k 7 13 0x314a114e16dae9b32c17b0165880a867aa3ca3a7253e022258a688677a9ac9b8b91151c7e8f582a233917a1d4815087d22583015387a8b69b1ea6b0f28ab2c6587f0d66599deb0113632d12508c1165ea0cea168c15af4b232809ae101124d6bd6883c9acab0d196a228b6288ea326b262474d768c148e9025e86745c05423451923aff18a5091268c14458bd33c059727)
(k 6 8 0x7fa0a17e8b1a244a763a142652fc8988c9c6b9197e868d6c509a244b2e0a1425f9ea8b1228e9ae35dea9b8b85f94e7b0ce19d7e6ba2c5387f13c5b6ba6dff33))
(br 69
(br 153
(k 7 10 0x1170ceff0d21bd2209e9166c1c8389b908f209183a859aa508289d83afe9217ea4c140ce20c9f494e96566c1d42143051124c53220a9d50c1d96b520e18b05449074d8474d790bfd071074f93713783cb6568ec15422529787991c1c19e4e83c1596a9)
(k 7 12 0x90a84b514766a3aff22a2a4b59b850ad5af050a913aa1908a92acbf4889d4553d5ac443fd11414ee284cf2316a35c575488ea857e45c628cd415132d44443a0a66854c14cd4891190847a7480b356aa116acb10106748a754252419d3b110cecb5aafe5620a47cb447a0e1ad0754b1480acc9ca3a23ad182891838cd80a842449ec75524c53d23b19133015ab2e4727))
(k 6 8 0x4f94f230f623cd74b10a88a0eab0892ccab4e952cb0891e5523fd054453a18a6b2ac4489d62a02cb9189f2a47b1fe152ff6b8bd4c4f58ba6c7c8a982b2e667f))))))
(br 128
(br 129
(br 145
(br 53
(k 6 11 0x9123c274b2cb578a316acb14ac525e90946a13b85eb2cb31292f596590fd1474d8ca7b4b33d1c4f643371f6099b0c75351325ecf59727166608275328f5a89d30546d727a17a9f9989f2be4307)
(k 7 12 0x793344f54b3c84e942505134d297296695c22cea5e89d24556252fd2431d2961432b90d344c95a2dcab2cd3b3d3c85793ecb2849493ab323d9a1966715a6b9424498a7751d1c19a8b0f645a74a36585b9e45ba8ccd146284d73c9d48396e6ba753733059a74a52b434cc75694a1ed3b4d12156a64275963ba4e63aacf23ec23896cb26cd7518cb3ecb34dcc7167292f59a7f))
(br 142
(k 6 8 0x48ca45f936c9102890cd63921142cda392b19a899992b3ec9b31c31d92b4a265f4d09d9e84c9573d3368eb3)
(br 151
(k 5 8 0x1169316a4e9ac324995a92719d3a14d49cac50a6c7e93a1369d31d2ba69ad4b21)
(k 7 11 0x15e52d142959a5fd5c92860d66af37066d1d663354b271593358333056c9d6649d3728aa6cad4b210af4c93a2bc8ca8ccd5095a4486895a2754d44a8ccd1f6bf5283fd2c56a7a43889112cb66d1d6623ca12748960c3c4e95a598d65153349d0e1e4d306ba3abc4693d7aa4e9d908ad2bc9e88b9b959999354f465d564e9d5f93726e9595c9b9ac45ccc95916274af65d1d9b07))))
(br 105
(br 145
(k 7 10 0x82946a714682ab495831e968f56848c144e92279122a362abc20e9d629491b52131499a3d5a1466d0a34c902fd0d655a3d4ef51464e88f359173f83fa3d5a28d8abd127478f615e7b1fa2bc79a6c1e420d6bd27caf11a4fa9d9a075638ef5b0ee63a6c938815794e4854b3b9ad46a1)
(k 7 11 0xa12243b97ac129a5797b1522afb0a12f63a2f62b3317a2b4a10f6bdad8ff41515a592917b15475f7271425e8cd449158e87aa9c56b1d2755e0b2b0a15f99a3d45694750d16421ac579eaa7242a2a4e0a2b436a4256bd4bd17e9099a485fea199c1c1f6893054e3155a182670812931514e3bb069629a89305f6a319a99c1d42066a84912068b0752d5e2663fa6c4086b1fd3315136c141d7b17))
(br 87
(br 145
(br 53
(k 7 11 0x1354dd054f4489329ace49ba7a274599969919662a46c232e6b2129255915474595a33d29335ad89aa8440a748e8fa4ea6597270994849128c4e9224c94a40d9d4e564f5a38a114aa79eb4319a8f29e7aa8e2e415354f64f4b)
(k 7 11 0x52c6592923e967f05b1ee96a70b231e42242f5a590f1963d855b1517210814855a4ed2cae49cab15a8b0b2117214164ecb08d275ea1ecf55987b568f51dcb0c9d974b3f9e46583aa3ca126e93b16b60433ba84338eecb0f6205969d0ee2cb168e0f6a59e4458b2c528e93b2cfe2347d1ed4ea3040ab51e1ec3c902cb4e94b0f240ab44164ecb3f8a12352b0b3164a1a59ed4ecd))
(k 7 11 0x829ff1543c8a88f17ea1ad92755c285828ad2e8e454a50cd47935205435b0a59387ba5d1d3a0ff908a5456967920e2448352afd05629052fc23d9aa50836690ec106690e832fce70719243887b242ca859a5f9ed4e20a8ed5d0f17e82c1c1e60b151296697ea54994b11daba9652481668abc7642a53044ca0a10252d262f15117b1917abc1cd72b))
(br 99
(br 96
(k 6 9 0xa73ec64f504cdfe91a8ca4cbcfa4bd237ea840919f546a74c8359070507547a8c2326b95a1d42bd)
(br 69
(k 6 9 0xad10556c8c3454a59a4c33505838a52250712f52a2a484cd4160f49958a3252cd91a844a60e1e52952844ab490a9656f5)
(k 7 12 0xbd14b5088f26c7f296a75ec8c2d4a5498995e8a57a86b3350514b2143c7a94b4b50cac2241d5425ea6e4611ead126b519aa50d61ae0e335122654aa195866c8df626c2f4935a9124148ea25421aca152cac8ebec415425ec8cab6315a26d4a295262cc4dc1ca59260bf334da95ea4a42426b4d8536572149a94b31364a4d65586b26e670729244c8d4279)))
(br 81
(br 145
(br 101
(k 5 8 0x4a4464ea3f93abd1dc0f2459dcb61fe421ac8f1fe5e9fd3b270f21b49f2053ad7)
(k 7 13 0x13d20b4b26a1ec790d243292c1a586f1a4a59dd164a49922cc114f7314e4a5050b74dd366693d24b2135536931726502a10a68ff17182d7ad96f45ca735d360d64784d4f2ff194224994586b3cd04ff1715b14a6b338fed70c1264da40a9e962ae1ef513607d53a6c284d12d9ea6ba58b1a9df63448f2848ba6c26481358f67d936a74e83d51ea126c4e87d3ed324da9d82bd))
(br 125
(k 6 9 0x14a524bd60c646086b29c53b05423057b1710e1131d1425ec5ec629450c54f245d1d22e8ea6aa4c553a0b2a114ebd60c9c2f68e3c93a60853cd453af62f0f)
(k 7 15 0x13a7f20a49a1e2b2743cad915a4817f1517e894dd8c8a9193d8694d87fd244dab648cd5121ec2e89a894088aafc2dcd68915b3fd128aa6cb29d040a262e45e2a8b5085388b8a1a5c54d63d9174da757a14e6bc750f0bf52c11e968b26d4b177a84e97f1528e6bc3d962333522e9b22e8b09d335124da32591a20d74b5383fc5d36bd08b1129b8bbd58333)))
(br 135
(k 7 11 0x32c499f66599c2470565a2c29d0548ce60fecb142498a153cacfb33856bd494926a12521fe46cb3cb342fca726afb48d57508988f629c7b33cad233ed7a09395c148299a4ac7b3cc8dea2cc5bb3498afc41c6795a67051160f33351cce192ac9745eb34246ce35ebaac9e4ff2365a748285b6688733495c144e4f229d9b237a84154253cacfb1063354e29d0e5b0f6559fd7ac1)
(br 147
(br 69
(k 6 8 0x2d4ad19aa514a95a4c94844d2cbf8b88ed65350cd8bd26564d466d954991a84448894e8bf22b4b48d5a2b523598ff21c474ff5fa647f9930508f1327f82c8d6acb)
(k 7 11 0x1428f14a932462f69610ea1958bd24df62cd96671f62aca710e8115644a0e592cd4223c8aa46a7284b322a59afd7a12f4156a59a3c8aa1c43926bf65a745594e2743ee5e43bf54209ec8d1e6b06b47c14875eb047d92315a529e59a3ec68af42ce3a1d4cd91959525258ab2d3a2f5827f))
(k 7 10 0x82c8c35937177a88aa466b1ec9b5e9969d22e22a8ba9c8aa2e9b5eb048ca2a838ff20b2329a438bf94a0b07136a597f175091d16a15acd0ba668d69d5bc8c2d4de4a482a9b2f5f84eade47076587b41c1748bb3646252cd83ab43f8ce908ba3ca95ea8b))))))))
(br 98
(br 105
(br 131
(br 149
(k 7 11 0x28eaf0775494a1655a2b512932462fc4e95248c14e6a7039afcaf4988d21439a454e4b0435e94a0ce93a1d521cd11192f55388745c42a06516af47579acab8770f264a3eb627e8710f21a38a153aaca3912558ac9643c9b424d7e895686b20a9ea42775494a8b)
(k 6 9 0x4a54e17b2357a444854e57b2453c81d1e2624e6615a8f24296a522452191abeb67b1fa52877245521eb3324291a222fe5282d6d5a8b2461be521e55a27e969b4fd48592ab))
(br 138
(k 6 9 0x17b1314efb1f217ef9508531955220a8b226ab0bf33946fb44a7c27c7cabca72988729e5e27d1e2bca70f2a5043d1d177ea845e8a736aa4cf2b14e29aa17f925285f6ad)
(br 139
(k 6 10 0x3ec25aa37da253148c14b4b3388889b9d4d74b3ed46f905093b4b28d23295f20fea57dca422523146f9a59053e65733)
(br 137
(br 83
(k 5 7 0x4acf513f888c97a9b4889116486d94a944ad3d4e92b579423ec7ecad0af9)
(k 7 12 0x294d75b17e294d74b1054a511449114a54a7c89635cac929254be9a7c8f93a8af29aa50f544ab6522bc7f0ea9499c5f89d25291a455e7b111918bd988f94464a1b47caf6528f2bd1c19d12112ad4582b9ed5e41433be53e15a52ca40f244992ad3697b0517af947c9c548a3c467e41662324a13d4559531144851ddc2a4a13da56284a37dd1df287))
(k 7 9 0xcf2b94a941acf72303b927498f953d6e5615a19e56933d66612298c9c325eaa791c143e4d63e64e2fc3b97f3f8184b52951cdc538a743cbdf61dc8729c891563f652a528e9ebe6561473d9aca3146ab0d624546bd09153c164711)))))
(br 87
(br 149
(br 138
(k 6 8 0x1174a41268b48c144fc8651549b188758c5fc9d16fd0a724d52294a724e530f0409274d87853cfc3ec9c33d8dfa27c415fa2845669a81909ceae2a49ba8e43a8596f9)
(k 7 10 0x2b3110f7231223c9232ad521fa909d453c3d930724220c5f9061ad569d7e8abaa69329e1ef92227c94a40d57358851fa879cc3d94b4b5391120e7cd5d031f252c3d27291577c95749d1724eabbe6261eca5a425fa942fdfaf988893a7f132fca08ea55a5249e9b2183d6c8192344c1572191c44f60ab90c451324303528909cc5fcfc08e752ac559ae4303838bf2233f0bf444e757157898bd88d2df347))
(br 137
(k 7 12 0xa7a2c48d1793d6c49d394a5233d893be5172b7234a5160c983c44f94a493a0f235596448cf620c15eb72314794c3d161927b3e556851478a89f598272673fa7456a7ca37c92745cb716e2b51f47459233e464906a55589151d1527a7aacc92a5a94a949c84e97b479e892d1cc94e5a2f9358829fe7c95f94a46ad067ad92353b2448d4e5bce4444f990a4a0f99ec85252ea461299ea4af9242f59cd1cf74b)
(br 129
(k 6 9 0xb341c5599635c8c4b646888cb1ec919d43da0eab90d1c4dc878d74b529274dd662aca39ec3f9494f4a3a3b2c5253da39ae4624c6b06b90d1e0f29)
(k 7 13 0x82a2b2743c8a8f58794741c659563fc3c4f92288864bf491839ae7a21f4320e6b11788a1e5156e56e0e8b222839ec1e69a49c8d94b2c87877659473d94783aae4224af91fa4f95b151231114f0f518910cb56a726492243196a59fc3a939348c93da9e0b23))))
(br 81
(br 60
(br 135
(k 6 10 0x14105bc4e067d9972910394a94908fb8b8a7becab97b1394c54558d765c8c7daae2acfb5e891b5d96f9)
(br 138
(k 6 9 0x7eca51721cbd2466586b7dd8c51c3e4de1750f33508ff3e4fb5e92724e8765ab4459494b69611cab20a7fd2e262b73349c7f9180d7173fe5b4b7d8fb3fc3fc8d96d7)
(k 7 11 0x6ba94a39af2309eac3272dc358fed791c1423c6b8d7ada8e770d7a497a7a9fe9613948cf935d2c7cd6e660ce6b1fc4a46bd254a7cd2df71708f1bd1721c670893e66635ade7249c52a469e9fc8ba4f5b06f3fe9a529f3335682fcad9482de072944d34a517b230ad5090a5ebe68e4e4892945090af948daf13)))
(br 78
(k 7 10 0x7d22691a4e8797e691167d8ad6586f919644547b3485697f152c9f2a11232c8bd16410b0f98a85f2d10b72fd22222875687ac5c65c547ac4d0311749eb62ae8f114f83592d7da67170a1919964a43fc9df71514296a07136b91332c81997470f540d1665ccc659fe1e89)
(br 150
(k 7 10 0x9134435e468a81adf71548d232907b48e7248c81a943da468aa85ae26ea51f71548d22690919dd2248c6b22a919953e45523568ff0caa51f71548daea91ae272614f833c5499c5d11207471f681a27390fb8ba2a8885b89956d7369332264304521d2248dea52d2d5a89)
(k 7 12 0x8926281a4e0df27ad854922284f516d1329a5c4c14a448898b8910b68989d2e52978a6a24f917aa4c564efb07cc3d962249bc948ac9df763065c147ac5e662b4fd3d465c54a3949516b655a531115a5252224673059185f8892fe4e930ce568ad225aea12b62fc892b69711266f589882a248a9123f4ad7ca46a144491bd44cdaecb87852e27292241a49122652a50a93f8d627b29a3c8e068b))))
(br 78
(br 129
(k 7 11 0x5bc442acfe891134d2227facc88c1cbcab235cd6272acc9cd73fc8c839217f85b9af4d2f64619c89ab2b782ccc27c7f90a224457a0f7210ff1155d1c295222ccce568449a21bd5b270f28995c9f94a113475999cfe0b34599c558914ad17075f8bf193073d4324673d93352d17135b849ab4498f645adc3d8d645a95af29)
(br 135
(k 7 12 0xa71eb331ea41d262532115798c14bf539cc4a4a1252bd899292f66248d317a96c263054a6261a48ba5282b5c4d5314a4d2bf50849cae2245c9ec15ea8b2262465729d47509354e489ca4439063fcc57a8893d7aaac4d5f22dc5b9132fd27652f65228e871fe22fb0fe48c3f96f4b9481ea793fc8e4224c35e467f13e5bcce0acb)
(br 147
(br 69
(k 6 10 0x1565fd342d97e558ab50c551717f111a2244c919d7efd0f9438ad27d560bf48d565307246549922b4bf498912b4d750895d5622224a93259705)
(k 7 13 0x252a117a65bfc94bec5e8b20fad14f95a6bbe43e65648d5665c1c9187cafe5692c444453d4565623c9f29e4628495af4cb99c142253e6b9922cc48dfa89a0a889acab0c92260acb25a949298bbeece52cab20acb22efb928bd1ae6b192569ecab22649bedf27f))
(k 7 11 0x4a4f917f070bf49c145fc452306f20cbf7ea4641cd72dc9348d477c8d71fc938282ca1c5f9574788c4c1296b96ef98989797f4d0ad3797f29838fd20f2d26a94bd62e2b27aab444992bf12665ade0a17aff2470520a29d4735dfe24cbd7cc4c4297a56dea52cf92d8f545c5cff33))))
(br 69
(br 126
(k 7 10 0x1eb074546b90f1148c839af132228291145c35c165621c839c4b320aa59ae26324cb0d69f105489927791c9c50c9ec1ccba3905498cb3fc3c2572390a220d7234bc3bc167a1ae839e483a566b94c0c19e4e4acf58b8651be0e1eb176b9073d50f33)
(k 7 10 0x105525039983fa6687c15973d095cfd338293f095d1cef238192b27c32a45338390341c9b2d0e2408ea8b8d7899172e894c0c41e52f53c8509eb13267071427ac3ca5c450e05943a444fe42878fe99bd60aad))
(k 7 11 0x5ea9c9f1f2870ff9595665c1c5e95643c4427ca74892b49c14a59f62267b2ac8abee7e1f665a4cf227cab29655c4ccb2b28992f8bbee5a4fc4154b358f72d32e667f1268291116d0e3ed21414ce1267314e5b13d88a52fb10e3faae7e252871fc90a0a94a4cf30f129105339f6774993d24288a0a670898292311133c1cd72d4f849ca494a5e91cf42ccf67d9573f1297d95651cf665cb4ff03))))))
(br 138
(br 68
(br 101
(k 7 10 0x13d25f0710723ab745c144397e2fd16494fe11e3fa7435e0a5fa2d6a27c4f531829fd532711148d521fd6d2529da58932627f2d498a760a129a3a757f0f23a3f8fb4f8a3c3c82c8c4c61e58c9d2929ad364e1ff4b9bbecce4392743d3313593bec1e49d4f86d2a4ce3fc8daea3)
(br 136
(k 6 9 0x519f448a747da5613f34e0b2317e459a663cae92ad0fb4ad7e45cfb4ac21d52aec3e97250fb519233e61e515a73d)
(br 80
(br 81
(k 6 10 0x4a53115a6bd2444d2226689a747d6b9230cf1356be431c17e66d7459334d8a493a91116d72b696ff2864949290b294c6270f25a4b4a3a752214f4b09d53c9dae14e9d8789356863cb63afb)
(br 105
(k 6 9 0xa72267da1cbf11e2fe0e252bf21c7cccccf2b0a3c4cce97a7c9788f8992f41d7ead04399e269792f9595ac7)
(k 7 11 0xad28efb43d2c4eafc98c142fe0e6b883cbc4ca0e4a5af1320ebf22e5260f0599883cbc535f3132c3050ad19c914eafe4e8b0e650cb63c92b3ec276534b0874e9825b22e268288b14755a757f0f1f67c86b41e5e21ca6b04474d7429232d0d67d99c968ff6087ca534b27ea3becce5b0ab2ea2e26c7)))
(br 73
(k 6 11 0x3fe7a2642b51707978b52a45a9533111d54b4445ab60b3318e16d0f24e879e52d519272dcc716abf0faad21eb320ad745c4c82867878bf35d161171363856c15a72b0bf879274b5462b4bf28da6fb)
(br 66
(k 7 11 0x3fe2682aa46b8d7638d751c641fed7549f33d05b98e83244d628df63e5aed108ec4d0528d5209d3e6270f0d789b1c968d74ea8e3221ea9226c70fe87a7427626a36890f3446ba82a92c2bc95251be67b570a37fa0a14e5293e28dae7da6826a941fed7898b382aa4488fb4f84d6ba8e5a35c89a0b331ae7f0fa7d8ab6ba8d3a48c27d3a8f2cc0eb4751bec3f8b54cd164cd2351b5e7b49)
(k 6 8 0x18f2b14a51a4422d3a638ab27afb51b5c24e28daf23829312fc44c51d2d52d72cdfe0fea934cc70c7a3a8df65b))))))
(br 104
(br 78
(br 135
(k 6 9 0xf72b2467c8a751d23949294645fbe66aa104a6267ba58a7958a3a847d55abc3e67a8e92998af44a66a17f29a3a46cb)
(k 7 12 0x89a1d071f2292ff3e626d726e838a14387f96c43a85ae4a57e226f90f96b89b4986b5ebfcff3313e478f9438ff0bd48be67a284cb908a19ac7d3ec94a3aa11f6f95f88f2fccb1529484397e917ca85163fc6bbe4cb1964b5f2fb3fc9c3f465c86462c6f926a9ebf521959273fe9624e5b12b49d477cd2e26af1174fa3a6b850c5d277d8911f4525223ebec4a53349d23568a13ee8f131261ec7d50b5df2a3))
(br 63
(k 6 10 0x49ca3c3c5487d6089b17e8b49a5a13ec15e8ad2a597330c78e88311d57a9cada18934b4bd988a3d2430546bd24e2954794abcfa1f2a52b47faa5af130a56092d32d5215b2d30546fb)
(k 7 10 0x26610ea135ca593a2c1af2d22e261f2797da8c90a0a22e2625e2860aa995b1c3588b3e835a4e4720c48afe56af126508a18794b1432b09323aa182cfd8e0f6a12f5464c47b21c2d90e752149ea0a87946bd6082c66b91d6c1ee1f4b1f226491a193d247054789a9027348d1d50cad5ea7)))
(br 86
(br 73
(k 7 13 0x2c90e5fc9cb5c3c4e905698a7518b08b3431075f90e82a8443d46d7458d734d364bd053e443cbf4593b2965ccc8793a1655e35d464d8872927d20a93a1eb310ea120a87b5d17130872fdf282833aa482a5288a761e21c489f449d0ea110f43a0ad74588f1224c9f44461e7c9655e4bd0569cac5493a2a489a761e26e9d0f94ec9d4628da6fb)
(br 83
(k 6 7 0x87a4448be49f93a6b8d321df6a9132518264b73f12743946fb54af440a46133230a9879ee96102751112ca330f3e656af)
(br 63
(k 7 10 0x59aa493be47cbeca5a52558591e4a98288b9e5a6059879e487aa4f97dc44548792a4f9b08a91f291a49a6bd093d84699662623cf9ad863927b5c4c5498e43cb34345845bfc9280b7573cace26f90a9208b30fa5abc266c249c3cb5e461af4b287277f82ccf26ba4b231321646f3cd0e1e43c54c9df6cb)
(k 7 13 0x51b2caf0d37dd84204875095e21d965907b508cb6b9294b51132df74b1234ae222467d1ec40cad5e1e59608f2fe4e698bf57887a3cac8e94982a5297897a1d29a3c4c28dae5bc8d424314221e221f6870a189850df2a143a2e4e46455c444c8f2cb8785fc44a169891b2c3da1f2b10e1f4b643cf74b5795c21c44d27439065b02abe50737a2c23e967b1022e9a635d469b5090f4159733))))
(br 80
(br 83
(br 140
(k 6 10 0x10ec11ae9d2523e4876088997f2910e5fcd53b0f043958b3a5a7e1f582c71f24e92b4a5234bdfad30fd95abc52cfb6094b3ee1e0f74b28ea5bedaea3)
(k 7 9 0x33946609a69910fb289d256c15eca420b579587b8395d474fd32aa4949f212f32a0e95aa51a4a5072fd3b2524658e9635cf628c60c4c3e9fa9127cca34c7b2ae0e2457e1fa9d2421f5221ccbf7eabc91a0a1f488bf642c70fd4785fbf4ce1fa7383b4e5749))
(br 73
(k 7 11 0x49d0f1363e50f8c84ca92ff43d7e4bca4c160f3309b6386b97e7b51843d8487c6487c1c43a0ebf45c4c09d89c64bf8784ec9d462fd3769bec1be428297e10e88a0ab52a4549052fd3a7387897c14d71118396a872fd1612421dfb2f4841ce0ebf6991321c5ac8457e93052529783eca49990a958f2b)
(br 140
(k 6 8 0x10ed32bc3e9d416a677c8af49c97a1ca3a4e677ecac5b8b799913a39353ed474cdf30f1294d61e157271f6a3a3843be451ca666d7)
(k 7 11 0x256879af0510f16487af4de136a325687afe6a5bca48e93395845cac9b6b92b41e1ea9099cacd743d5228d071078997f0f9492b35c95922bf7cc944d97e838af1f6a32664a62707156bfa388f0b2bf07e964914397e8b1592fe0e47b4c828339a56a5b5fa10d3516522af958a31172b0919ff3351a6daf49))))
(k 7 11 0x29459a644d9ae44d66a914644ca3548a691359aa4c1428b357a9c488d76094e4f5494e89d14a7922694a445198e9949887c4cab21f4b1322442ca654f2b578990ff4c8ff3ca759613a9ea6a9909d4ca4c13a934898349122698a7608d317f0f4caf40595fa7652146bf4cb2e6227cd71475710f60a9c518b328d3a5a8a34ca4c52d664ad2652d2b53abc3c8a3256af21ec153af6327d)))))
(br 148
(br 83
(br 105
(br 125
(k 5 7 0x51d24215825289d2b513190c944844d1ca550c4c4f6265154a60a7f11)
(k 7 11 0x11d20ea10ea20e8d64bd4839ea444f589854bd53991a6c7aa4282864a2464bd448a3aa12b626ab0c944923568a17e856c45050c9368ad1b54a44c4deb4b20e47907414335f3192628920eadab9454642760a41d9a892b692888359b44484c9524e9ae0e7520e448dacd7a91114a888cd4be32485eafd18e54a424853a3d5fa242a2d24909ea4b66c1d432b))
(br 87
(k 7 10 0x5699243cb2284599c868c3d0a7b06b93c8c64925879432726b09d6495a7b828ad1f4508fac12cc918d13d592529ac20cad88868c3d4a524ad344f56493943c7ab2447ab6467b89d2c3351e415075088317e7b1aeae27b5712685879053358e164909faa10bf248bf17ea17ed5c828a166b1c478fa50c3ce61acc129482957879ee972b)
(br 96
(k 7 12 0x44c449a2399f727226889f652c44d19a5becea2967da85aea3222518216921f66728d427d0fa50af6260835ea860ac70bd142858991119a19a4551a8498a7a8c8a368af49e868a848c9a29eaf6262f6625ba585ec4d5619aa12f51131e562f444a8df70f)
(br 78
(k 7 12 0x24659344bd226f517a888919ac82aad4b398bd285f7272269885097b130a12f626438bd66d2cf6558a50f6a1142bd4465644cbf17ebd445f70f1197ca1e1ac44a6c879ae569ee2615b27089344ad3d4b74b26e461131343c5e88950c9df6a3)
(k 7 10 0x16d2319b4b3ec508a12f696284bd95c3c919f64147ab350f9591148c8ca630f166524d13d54a3d51313a5b1c264a5a84f62225b296f5448939ec88893a6a25f62f4464f653512a13d646a30fe52d2b3ee1e2467f0852f4a195c3d9a26d23262689ea929432b112649ea4d8c9284f595b358f3f)))))
(br 78
(br 135
(br 101
(k 6 10 0x4dcfb2624c5272b07d6496e4496698d2c838a91656f331f6224ac99ab341e074708f1127f35e7a1ae35cce3fd3e4a28e6323)
(br 125
(k 5 8 0x8f2dcbd444224f643c0c23cb78990e5f95c56889155a3ab4d1819fc5994244ca3568a32dd7e93)
(k 7 14 0x564344ad3f90e2b48951c4c3fcc4494a3c6606266a3926a10a19cab44c68ed189859a24998ae448a6aaa92d1d338ca849eb445991950a2281ab6967b05fd1d269193348c89a4eca888a6ccc8c88989d1d3f0ad89d2e068b28e91889a1ca3c1e06ab1421a27d2248f15983a84d781a221ec8b998ad15983a62a10f956b5d272b)))
(br 129
(br 107
(k 6 10 0x12b0fe51cf499854b04a52cdfa0b34751c64529672115a528d1609570f74b598b72aeb329422cf695d35131309b9086b1fd4723)
(br 86
(k 6 11 0x4cc3f99a335134724c1f66789a4ec90a13ecf68eadc99cfc1fc6f93c8c19b4755e4e51d2128e49d5cce24d6eb324e44cda2569351e4219645afc91a6c7aa26669be6707)
(k 7 12 0x48c90a66555ea48533acc1c2b8de9f96f1d27e6095924c1ecab509974783899a3c7f15e4611920f55ac9ea8ea856e75196284893449191359bd6721a32112183bd4a688983c4e5616e8c94268868a94b744d344493695cfe3a670fa1075596f3d4489b2241cccbaac1d422952341da2911334751244c1f6261f60e8722691a0e6b06752a7e2ac6b83afda2c9)))
(br 153
(k 6 9 0x1237a91d15945946d78cbf45b8b724e4a0bf33a95eb131463f851c4c9cc8cce43a4e28465ab56f050b70cd37ab41bd225b8b724c509bd5abf458bf08ba3a56a107b26d4249ab5a707)
(br 105
(k 6 9 0x64a2443a0ef520e41dea44afc21d277d9238b88f1ed2389891bd62251c9f8f590cae0ea124689a0a444937d85917e6d11657c860ead)
(br 147
(k 7 9 0x325111fa9c8d1649056b865c155b2314b488b6344378f92d956ad3f8892b46b95af9518c9142911a244b5c28e6f50a221bcbf49ab5171310e5f88e9aefd8c9491126889356c4cfe2b4a12f46895a50c4c2f68e1eca549c6546fb)
(k 7 12 0xcd41424e0a838fd7a856942872fe232b04d99c3d97e0b35b4dadcd78991114b1703fc15af2307f21c67142b79c889344a1a387f223475685ba85af13a5a8c0f583c847a93550bf65625655a7285898344fa3f51e24aaec45432b9f8a3a0b2345c3d94a4e5470f6ad59947294b77cc4e96af))))))
(br 125
(k 6 8 0x21d13127598879fc0c2cca1224f30f21e978f9294899388cc9c5094d44c3cf2534226263e489296332796a8c284ad88856cfc5094656c9e32d3)
(br 149
(k 7 12 0x15a0e6771426752c0c509ae35c3d912a1338d787aa45090356844c0c5692121d426bcfc6bc3d528b0d128481a2689549111430308e9ea7350c84379171312150c3c43d42cd52b1c52852c0c3f54b111fa5ec1d4206d66c0d05039bd6422fe8b0756b4c8c8fa17b0717f036888f1f48784397f4583ddc5f85f9ce0e7c9655aaf)
(k 7 13 0x20a878c714226d5ad30872fd5a8b83ccc35d072bcd3359664fd0720e6b27a8ca0e93acd16224cd20ed3063a965e9bded370312d6395e1670321ea90d75685b97aa11ae893ca5aa306234672af3d85bc0cc74d93916e338de894bc508f92d96b37850a44c9112ad5fc9c568b741d7f331a21aea5449660cea550b1c5b889107998bfa3a847c912adb5c3d171322241e66cb)))))
(br 153
(br 78
(br 101
(k 6 10 0x1230bf8e8b735cb68f74d0ae6ba64bd91c0c9886bcf428daf251ae66cc6470f0735f8bd2de470711d5b8c92dd1224f0f324b79885ba5e8b43e0e1ec7aaf4284ad3dade4705)
(br 77
(br 129
(k 5 7 0x83c4d2116e35e42ff16e90c14a694d5b9af1d0ad164a15b8a319c90d35af23)
(k 7 11 0x44d1945d0520a2362e25656d350583a8489a5e668ff11256c167a46cb441e0a25f4b5262ef50bd9e85497b1d29c3d54f238292f0bd53bfe263447ccc491912f58b9fc44d054394e263578b85d2448bcacc9232ad83b4c1e4339ae897f931474538a15bc8e0a0b25396f053e45094e09ea15bbfc5094e5bc7626273494c429632fd29298c14a4a9a96be42ea4644bd62ea3))
(br 69
(k 7 13 0x1f21225982ab416e6bbfcf98986892634d360e8b8ad82d243fd0735d1244d07688f941d5b2d24e1a60e49d073190721e89a0ef9439193e47e9358394b7cd262e262a4a24ad2930706983912bf82a84414569a244c769a3451960925839192274d48e9629ad7484939af1d2d70541e57030ae6b90e21ca312341d9a43ab498a0ebf35d322d66721c54c1e0a52452cbc3391e83d1c5fcd62ef5)
(br 61
(k 7 10 0x44d05338ea0a937c161ef521e067a6c4dfe41d132330f7c822546a7043ee3138cade3a2dc53cac8921f07152f582a844785ec3c64c4d0e11d89a8c5e9eb0f53b4423287a26f90df05498ff21e51be5055091348c3fbfc3fc15ea29b0516f1d48e06ad)
(br 53
(k 7 11 0xa113ebf1177e8d1465f214ef582a8c4650747883a84f553b4c449a24151d45c8bb5dea7f09f35df23e4224a56bbd62e142449a27abfc509a2f989889272f58288cb0423daf2381d2c8297e14a6710533b05078187ca0a8f1134851750c1da72b)
(k 6 9 0x3d43d61e24e6f32493829cc2d6acc151f0320e47b4c1f287508893e55a21c7d12d7cab44f90e896b87fa257e20b231ea3d53182a243d60a3fe268cb054e1eb17414f907cc657a7ac3d065b))))))
(br 105
(k 6 8 0x9ea0a891fa335f319089839072260a9311960828e26fd7c86b83a8414b1d89925484668c935c8e0e0da91a6491a2436b249891d35aa60af5)
(k 7 10 0x1472322e83a6c8799a3fccd63cac8292b878449234d9fd9a09bb2c14418e6324893d9234db358f3f23282835b1c46546fd146cd5084c4ca8390595a84899238287b27a9896e1ed11136385b8790f51c657a19a3f547171471343c95a7228cb59ec3798f2b8786d64c15eac1)))
(br 105
(k 7 9 0xf988cac2bc54bd60a11eab88c8c6495223dea152f560885246f544512464891574295e2ae227d7cc4c4452f4d8915583249190a6c90aae460faf90913ed25113d4a2a2657070857c93f4e4c13e632514c13e622fb)
(br 87
(k 6 9 0xb32966b17e49ed649d113fe967b09949cd6344ad44d1115fa19463dc3c9c89923c7b64c16972306b2427e9ee46608bf48e0e564c91831119a334f72387848ab487b44879f5f32b)
(k 7 12 0xbd20b2b0fd8cbec7d97a9d3048292317b052925ebe6267f1822629d304102c12745b8f6a97a84cb04cd2a57b23a586bcfc5eb349a97a7aa229d15342893828f95e8a933454c15ea8899e5613a549f2bd13a60c45f70f0ad7c8f544893be48ca3ab1a22897d91114b4cbd4a59197daf646204d124ef91112da2444512fb2227a887b457b234e888c8c5e8b62f4f5089ab96e726bc4c2d9117dc3d82a3)))))))))))
(br 105
(br 127
(br 128
(br 125
(k 7 11 0x29aa128f1f28e999262369d3351d50afc668bf335199d8a32368cb3493a36bf5089e99b27658a32324e52544b363eb308e99a81508cd4982b927276589522aa308159b363ead2769a86099f258f85198f3927b274fe324f636292659544e9a465a927d8a88c9931f24ecb8eac409726d6226d46698a850cc53d8d91b45428d431d4c84293a5ad473d4d632bd)
(br 141
(br 76
(k 6 10 0x20ecb06d65ab4b3065cf55e4f5666b1075794259a1c24c9f5e96657a5455d662857a4c582a301dccf9da7f5d92a3a9eac42434d9da7a24682276bd27662bf)
(k 7 12 0xad2fc4f5625e89eaf5365697e2b43a90eb115a47d66cda09bc33890ac4ee438ad4b8b12f53e4c54626c5ea5c2f53707998cd192af27a5199aad0c93aa764f50eb1a09f45694244a626788929b193b95355e4e1629314158a6c3faccaf83c944c5124ecaf648b30a166af6724e4cd15a50c8450c569317))
(br 157
(k 7 10 0xcb32464b155a3147d5883fc949959c84485321f45752a58a6672415212c459996cd92c7c90843142cfa78ad17e24d9aaf09fa390e33490a74ae2849967acc274cd2d8b333e421f4cd36ac64b1919a14d7a579664cccf5f8ad19ebf0a6b34585899c224ce2bdac15c793ed5c12e5358b3d3717)
(br 165
(br 139
(k 6 8 0xa119e5f97aa324683abc33d7e8b0bd6099e2bcbd358b1146c12bc9aa723aaf4fa8f82bb042f4ee2bb3d429b)
(k 7 11 0x2fd427b19a3586097b1f41d3615b1fa09bc18ccf5189f11947d82a32bcf63246397b1546483c8ca0c7d3647d967d17e2fd5e2fd424651503cbd60f23272a0c7d361dcb11155088aa8546bd17abf20e3dabcd65045689b589462bcd7232831f65a64509ea33c83a9aa15f8bf28463a4ecb588cb18e47bd4a6a855a8b))
(k 7 13 0x2f483a4ca10b0c7c3eb14a158831e0af53355a1a499524f5132a15f9ec41d622855a29aa15f8bf23a90ab5ea8b19258982132a15f91722f39142995ea6c598995783eb24cd31c82ac4b32bc7a95e50a64f613f59bd45994958a8516414a7a8d391625eccd210b1998cf31e723d4a1909e48f4fd3629e4cc842f58f3949d9723)))))
(br 98
(br 100
(k 7 10 0x2c4d62c4f697065c14de7d865c8513197055685b32d1127b05495629f08f27c9da368725cfa21ca928e46d0e839fe4a8b87f10f117dacc7c84ed233d90a2e11a529222c9633b0f71f0fe48e8a1968da7c3da74fa1970748cf64aaf)
(br 86
(k 6 8 0x45c3e9227b22acb06f3d9250df15659e424e9244489c9448c14f614b2d28a96a7b117d8a34145198c7965a241230532cde245f6a9)
(br 79
(k 7 12 0x21cb148c2d67d5887d2857f1511543b048b8b165843c55117d844e669291144d053e9ec438fd58b2c889254462652bee8e096c45f61ecfb32e4a9d11547cf647d967db8a2420a7b32cde4b52513343c55f6a914749c43a671729899dc48724b110a5a1e8f133da364947d65893a3699c9427b254be8b110bd24d7e24f471fd3343c55f6f9)
(k 7 12 0x1f2a11257cabc1f6922bc691f5f2a31463ed26a9052cdf651ccfb32e924cdf20f590a2b334945491245df23dd2c928898b8b13e9251f4f73b0fa92b2c19689598691128729546fba3a0c19ea32947eac51226267a46a31f64c48db3d461b54abf07d828932fc7d928939e97ab113f48e4a8babe921bcfb0fb969214947dcb68e6d22e7daf55291))))
(br 103
(br 72
(k 6 9 0x9b12a46d1d4cc4dc5c8da3afb50af40ee7d9289eaa44dce52ab108b9647d9993d8d86b126fb52844c95621179ac4466c8499a2e7dcb49a9372547542bf)
(br 65
(k 6 8 0x4cccc23b334da76a509ba593b26cfb50af423c31d327b9d843cf4cd7dacc3d850cced622aa11461e53645c669618e999edf6113114844c9129cc945f93f55eaa514691f4cd9cc6676b1)
(k 7 11 0x3d932a10a350af45e94228481a2d32b316631d369eaa4254f6519161fcab95cab9dd36b11823d57a22d6206ba5b0453d462d89945cd67daf44652566a3ab150851916995f99c11b50a8d8226c9989b8b9f6a15e847546a10a1a28a324a7f3e919272a18ea6d621f48710ea128c8cc757e75)))
(br 88
(br 158
(k 7 13 0x19ab312341d925f92341d9610e833242b90e9f599f4548b307d9196699166720b745484fd8c93b1671f20e59b2d9295079338bd2660e3ecee4b832d669f26c90a7424e428b20e599fc1e57aa33e89f28c9dacc8f9f69766865c8c3b97a49997071117da5d22ad27264835966fd438fd2476747c88bed223f44f9e48524448882a7cf223f397eb2c2153ec93e91913ecb27643acd9a89)
(br 140
(k 6 11 0x1f4bd17aad08321c9335925206993d94922f1140d16658b30b38bcd4fd0cd9fc967627c5f93e4fd15439b4a323ac77dd1c48d3628ea5a8c9cb1df71f)
(k 7 11 0x11d4ca3e41e664444e97b15a4a8464a3e45c3262f1f8882ce42cd1f42f6ab332831f8287b32cfb1425eccca09920f29b2267b9cc7e3a0cb3791632c6592659196793ed262aad07d2cc2ccf73f9d91349d3f7d883a4c31e7e918cd83a866631c9f16627d36c10f6658c90ef394dc8e3e274a49f46593a265493ea7c4cab62b25)))
(br 138
(k 7 10 0x43a843ed42bd2fc4c9422a4bd7db2c1f57e0fa2fdf7190fb49509d44e89d4c8a10fa99578a1608a11f57a1f45e89750a4c1f50a49996266fd50a257e9f1431d11614699a851246c93bed262647d942896387d1269b3ed7a464a912f2e2a498cfa8913e27d12524fe790f21063d9267d5fa6596ad)
(k 7 12 0x5089b6493ec109ebe52a26d42bd1ea13e999884fbd4ad226d214a44a4444a7c2cab692bf0a5638ad1362a5197d933315e8c932c5084d99739918fb32c7da6e62bd1925193e4db047d99632d063d5194facc649661253ca7c9948d96ad4e83f98e7d89f31d96ad0ea648cd26d3ec1040b347b18ecb5687f31c46d9a976489dcf5131370524a82a2ecd4facd131f))))))
(br 103
(br 122
(br 83
(k 6 10 0x4cd232560fd60a5460b34a5936a391c046691f1832b0916298323348c144c144d891938a127ac50a33a93ec191843b1443a7ac195c444865e889292249b99860a26561fa5165680b0494b164707)
(k 7 12 0x20e3ea8483882a0f2344516c5232157070fe369fa49c9b51c06461372324aab828275432588b04464794f9235184dc1507998a326c838a380a8532bd11d415119384dcce0e0fa20d333b2528b81afc8ea4640d2341d1613e9d2949192748e224a60683a864a2470108f9383ca433b3390f0341d32b3))
(br 102
(br 89
(k 7 10 0x2c4891f69528483a067da0c81a0a3e62e9f0fb4a9624943fbed431d1171f68b9a6762063e48e06136225471f40c53a15621029b3ed7a494a71f65f9371d28a0ce3fcee8e4849dd15031723245d36838a392c8d4301)
(br 95
(k 6 9 0x1f4792641f34b4062e26e8bbf48bc0636a32364c5015250a4acfb11d7e92980c6d26a720e819174651d7da942462e4663a11692ca6061163da460e41ca712b2514e46df71d13e40c5e02a1)
(br 94
(k 6 8 0x1f56228d33191f64a44086f2c94d3ece62f012664ca2e22efd22f0151a542663283a02119519194dc062e28e80c644d52e49c75f6a1)
(k 7 11 0x206951064fa848f91748d42a304a62e91c050a45c41c1d01508418894fbf501113058fa9c45e023e9f64650524a8ea32fb22f018f8829f628f1748e0349232829197d9591f74748e031f53899c644ce331d24b0314f0714e05d4588b4fd1ca2a062e117478e91b25c9b20e8b10aa7081a6a4aa391c0542b1))))
(br 142
(br 77
(k 6 10 0x2f47e93147caba5f2b48e0a9520a88c9417b234c92323f33588a94e5454ccc77dc6411b8bafcb13ddf6a117e31d6622e8dafd424d49ad5d3b12eab9471f58856636fb14255cf79da657b01)
(k 7 9 0xfb29ca107da571f8087dcec80c7c459f7034aac499a2e7d9173ed42bd0bd98a4a276b11327daf60240cfb0a73eeb3010f649ca542bf08cc0d2a5091911981a548ca85624c52514f819f71959881cac81ced1b1428cbed7ea5))
(br 82
(k 7 11 0xc74590740d2a2554ec12c41b4d6bf24e44676c520e10a60c1e56254b37d8c54942c5f67ec647b9fb17162464895997e17e692258b119da0c4b60e589252067da54a15f822d3a24c8b96c1d11276fd62a44465fa11950c5df63ed25167198192d1128c85fa264a1fa8962cee229f)
(k 7 12 0x4b440e7a53ac4223250d7179696213a9ec150753b1482a060f992a2ea1968731bc5acbe8b22e8d96d3abf2664ac398d6bf8baf44293a45cf741d056091716d7a4158e1055391f51b048b8fb50af5062368bafc83a2ebd4887bc5cfd4147ba2e82c553e23e4288ba8d42b32fc8da3e4aa0a8ba6a1fcc73f48fa8e46c124646df648d324141be36a38baf6029b)))))
(br 139
(br 98
(br 87
(k 6 8 0x101146f910f0722640429be507a2cad1b16627c9780a4610e537ccec51945276fd1013ca8ca628e80d160eab)
(k 7 12 0x82af5231662b46f5192b4e4f93254e558113397ea14bd4f8bf1472341d221a4a111264cc4429fa2633b2e92d409395154955622c10ce51acc55a5e2ccce51be44451655c1d0f1312b296abaaaa2a93132467ccee22192b3106bf1f2648b12fe92a72acd21ef2b2b4bf1faa72923f5f29f2ad42a5))
(br 128
(br 102
(br 100
(k 5 9 0x20e771f626e3ea723ead0a29fa8926d578f89f41c9b42acc4695a4d966af)
(k 7 12 0xb312b50abc142972bc9395ea723ea391ac4284a35f8971fd664e55e81089598a72be0e518bf2ccbd2e8bd2fcaf06b9c912b340a1c305425e889053cad3b25916c12ce8e1fa891391e4899dacd024642b67251a366323679232fd91a7c3596630451afc83912b32367d9de923ec599829b8f8bf2529cacc246520fe8fa8c9116691ac4c19ca6d7a6f))
(k 7 10 0xa12fd0512e5fd551d5ea444e94213abf3dca360921648358febf0b217cd65ad573fc157a284409199aaf42ad2e55d66c98ea6c9d95a41c7ec8d2a5990752d1b1673b5f91b13656c8d0709f56acd92af))
(br 123
(k 7 11 0x7c98313182cd08b538a548d36146559f450a9427e269b0879593647ca14fb35822767d13e52946fb2857f251120cd53cac53946fb2ac4ed5795a729b608812ae51a7c51a957f311224d8c952850a7c4d9234fd259aad)
(br 138
(k 5 7 0x14b2715f2514751a0a13ea15f89b5ecc45295ead)
(br 143
(k 7 10 0x262c9304b32461929d98a6c2449b64a54516c23369259ab4326264c459d259a8909daccc1508af304608a126d62304b32929f44b3632fd0952c513064a727ea24cecd19aa359898a6c2853ea51929cb3582fb)
(br 148
(k 7 11 0x2ccbf1665f9928902ad23315e9929504daf4c10ea41d22bf438c155a845788b26d9aad05e95b45898a12cc9b66945475fa47448c9df6b10cd8c8a510e52b04c9334ada48a5292266a2cae0ecd5084e95b13889191669519aa12b55ea7)
(k 7 10 0xcd91982335672512266ab4182872bc53b34458d6a58cbf42cca63352751bec44ccd358cd458af55c1c2629b2858227ca10de9b5e898c1498a27075f866b04838a533582a1539492333b04e92e9b4a89b56af4534cd83a856333)))))))
(br 145
(br 79
(br 83
(k 6 8 0x8b23e4962244d8a9112b88a94809fa1fb1f64a6c9984dbdcda26dfa62845c4c459370564bd48283f4b664a6e3e14fa6c05421133f5832b26c7ec6deacd)
(br 123
(k 6 10 0x2c452b0489a0250479265eabd1824cd7aa1088a66f5295924cd2566ab414ca0a668f7a9115289d97a528fa7ad052589b1449606508415ea6f2627a99a996088f1223f9627d22658a657a9b)
(br 98
(k 5 6 0x7eabc4454624f3382bd48a92588a06a52829287ad064f13)
(br 88
(k 6 9 0x19ab319619acb508a559d1c2663a92c7c1f52a3355a15e66d1e4b0511f32d9a4a9338cbf449d9647d361364a9429914749d967d57892acc31a4ea11213f4ce2f66e939f59b01)
(k 7 10 0x11141592f51931320682b345095a44c54568f515665c963e32c66ab6669d1322f5362427910556b24a3a4eb3136c12661fd32bd7a8990fec913295132a33f42ccfe13a990fe7d659e55e0f223d1f64ab40f2cb26cfaaf0571fe4ab318250af59b01)))))
(br 85
(br 83
(k 6 9 0x192a5101609929b19248863a232b1254f622c983c4d1d2026287ea5c829ee7f22c7e8633ea4483927828a5a3c8b899b43690748a5592f5)
(br 146
(k 6 10 0xa58af80a260a380abc65bd4ef47202202a3abd221eb0125b473f857ac68b07036c05362958af7081b15014a9015184aabd624760a8989129483a6deec7)
(br 160
(k 6 8 0x3d456c5441cfd4a8911f55ab1262193074a89130483b25eaf717a23d1d6587bc7536164649f495578990debd1fac97ac0456992404c957857b254a22425d92448f27d0a3449073ca2deac5)
(k 7 10 0x628ad7ba943b98e7bc4c227476290144c4498a3f91ec97bbd49ea622bca3a7e9dc7602227393f44e4fd4868e4f52f01192f77aa643158e25c8aa02c7218b115f0104bb258a8a8971de027d358c53248ac7432e0a819454860f471365791b20f4b18b217ac04ff4f))))
(br 55
(br 83
(k 6 8 0x3149b29462c4c59b344053652c20a4f5fa5b58a6d9b1f095c144adfa750fd4ac05821d441d0548a034b0a93acad8af5)
(k 7 13 0x29462913568c5529968f048b155231562334f50c57aaf47a99acb56a5c405821eaf70991a45f7a99b015e8cd1ea89af55a12256c4c5693948a2617a9130602f5629013342f602f565a8c23ecd5887bcad01608588f523ecd80a5c80c1c56a0220e80ccd417abdd7a9b0cd5889d0c792ac63a44c8f962cd23e4150762bd55a28292bd44a4bda090792b3602b3))
(br 76
(k 7 10 0xc72bc9113a2f5ee33426cee57c4d63390929f49528562142bd7bc744e9eec91666687d8a89b33562415138f863a6deead08f568c717a7b98f1d4d89b0a126d46bd23e658839fcf74dab4b37a87f11e509667928c50ac4a3890d1dea939ad5f01)
(br 69
(k 6 8 0x285012c42c592ad0f54bb146295a3154ac71223355a58b2c638f529480b34c72b8c928e83a02cd3d4feb3)
(k 7 12 0x1eef531c56848af5429723c33441d9a529fcc7599073dcc74d8a92449d2c4cd41c6291a4e8c548d1cc75786291356a8c5094a4798eb30c5192b319aa14691e314cb48abcc3251622273940480af4c5518b123e5ea8c9b6389d29463ab51e404c9099a8602bd2b52e142b1139488fd2c493a0f1309d9ec850564b1458a4a19a58bf5471ae9e31d2164c055e7d))))))
(br 85
(br 157
(k 7 12 0x9928f2518e31d3245a4c568ad4763231e4a2b4892cc939f67a26456967252061ec892cc59c960a7da3ac40f2f58287ccf5258892528e8731e26c5121476068d88ed0460c964f010c13b92e22297a08609de4b1f0cb3263a13647c76064c4659f4c547c6587d64c760a2b6f522c609f3258880ad649f4ee4d9ec608ad648a28f990a1d8a53111609116294164a3e26f7)
(br 163
(br 137
(k 7 12 0xad24aa11164cc0c17b453a9925295e48c1c3dd921074398e8b628534dac953bd42b4ea2b4524fac5458b318a56c1e4a1827d294911836b192609fa56a3c2264a90c1d4f110b14a88f9f55a08731dea8b19241c87449f58a32422d927d2442459260bd54e2447ab0428cfa57b1460966c792c143e87d454285ee53a958e2c44e94aad29d9218e7d12153bd5671d)
(k 6 10 0x11124b057ac7c50448593258291949623272225291541d5e29690c0490c1c314abc960f0511649d4f117a8f5454649eea58ecac4654f5064e22c65a65057a8a52ce3b03))
(br 169
(k 7 11 0x22b2b47c09929e0b15959058f8c914f013e6373115a22a80d04fa464ad404f9415321ee88ab4915390592c9c41e4a41c839eec94c84f6370753836c9ca094e92c7e0a47cf7043c9e0e8da9e22f50cb9581f49932602978d9154064e15a9726ac7505258f880c6d4e40c4acfaad29c7a8facb285ef1d)
(k 7 11 0xf78ec0c88a071f10313d90c1c4848753c45ea40480c848aac453cf63b2b2027c8a7445ea4c47745464c04a78ec6c4fa5614f3d0a798bdd9218a53cac52ab4113573b8994954f8394e1dcad1eaa77bb265229c2b4a764bde3a0892ce7ab10c94ad0ec547c6490e4fbdc4f95a6081f67a9d22c1b5ea3e9129164a9e2313))))
(br 79
(br 151
(br 98
(k 6 10 0x4148a87ba3f3b8892522cfb81a94989030c95894e851f2bd3e845c0ca1528a12148b1f2fb43c4c3e87d22682a9e561927d29e364459644421d8210f2d52c4d16f5)
(k 7 11 0x11f4548f88fbd447e2647e0acd4491f222f752b2489913475f62328910a889f33d539312862abf09b8f8a18a89b7b8445fa9b1faa50fd4163e232fd50b3426d1f4f6262ba6d889131431b7ebd54ec11ea3d47dcc4c18f87d8a88aa6c8ebedeebd0a1325150fb14f1f4db0626232414fd8fa244ba859a149495927d47c3263a44d27929278cbec3f4fb3c8fd4951966a854ab1))
(br 157
(br 124
(k 5 8 0xa549cfb88a3615e3ed5c458af928bd214fa7dd1e26c52224c45fc9626f7)
(br 130
(k 6 10 0x24c449834728f030649f5330fa59d1d620fb572662be4b4762c4c80860d1c939292599c9c495824ce631f1364c6ae0c67d3151f3d8c52f488b051ef7)
(k 7 9 0x1f68fa74284b3a39197e852d1d277dac42fc50b3455e9ab18c859ac4bf4c84bab4908fb4aacc4b966b164c0412e98a657e3ec7dd357a0fa528a57dab592f712514afba387dd6d8a0a560bee3e44cfb17e54c94314f63151618a9118aa57dd6c26c4693b6992b05ef11)))
(br 163
(br 130
(k 6 11 0x33498ac23e64b270cb8fc0c669ea4c597331822987524cb119aa72247ab14ce3d458b34af658cd24d1f2b0539626292e56458cd1f5270b14a87d3355a62d2cf713)
(k 7 12 0x2a4538f6c90bf5084eafcf2548a70fa7dbdc57c05922ccfb196929f4899f6a158d345095258a2a7510119a5fbdcb13da2a44d66990f789a56202cd659f6bd1ea496263d515304ea24b270c195a4a7dc4c95bd50e3ed7b1114e49e2249e2a166854447b8a560a84af0fa0f6a12150e4ad5ec51ee62af626f9))
(k 7 11 0x3f5030bf7dc542f6322f44dac44d94ebf4c8952ccb115a5994ecd64c048a8f67dbdc7a8b11e57a9291b5391f3ddf7110ab94e7b99ccb95899915314cf2b0f599a4a7b266cb9381eac5304cd33cac7b098d5cce3054e9b15e2648966b2e3f05))))
(br 73
(br 157
(br 125
(k 5 9 0x5e97e58a622b52e52c7415a9732d623357a49c52d1497ccd7f190c52fd4b11)
(br 69
(k 5 8 0x7eb35426288965ac46696225d96ad07ca451d8891d8091d58903162474b3054455abf)
(k 7 11 0x80a84324896694aad14a7cabc9f94ab11ea4057e5884899b0556ccc2bcb19e9ee4163e476022b4af05d0fc639ee7eb10c77ba944f55ef992858c043d9123dc9756c16667d19a4655e113195893d14252a7f290f54f63a31cbf92bde063dc7bbd44bcf53109b5695e0fa7b225632515a1ea569ec899fa631f828b11ee2c4da2852ebd14298afc4babe0299)))
(br 151
(br 125
(k 5 7 0x5ec649ea33271318d8ad2f456a4eb18cb34142bd2fcad4b8c909594afd4b1d)
(k 7 10 0xa72328fa2aa5048afcbd7ec6c81905ad996246372712e9887b9b5150daa74d8ad125266564db1cbf52c745e87d588bf08958a9e364c4bd112b12568fab60a29606cd0bf29e3617a7d22c628bf31636a788845996972246395a31cc553cae0a2249717e62a960628a31cc590cac31462ab516193254d8949554ca4aad65cce0ef5))
(k 7 13 0x20e871011eb0535c9c43898c164ecb117030cd5f94e17ea512120f0553bd45f94ecd3988896b1ea66da60a6d0cd82a24f92964e14ef51f2cd206839f288a950e24b1524a66a943354e4a8fa62be55f2b23a23abf528938ad3689952c759afb)))
(br 67
(br 157
(k 7 13 0xa1112990a1578a3a857f2528e5fbec07c965f7195e97f33232274cd9287f7d94d0fd3eb04b39e8fd04dc4d9305998b33f4fb24b0524a4fdf711a3ac415e59d1e0a24f253ee222cc0b3253d85094a7b22ca69f29fbed7e1f692d152159d1c258b12cca54585299df6c789b1419a5e8cd1b56660dac7dbf6328da0b0116226e2624aa115252b1622f7)
(br 83
(k 6 9 0x4643e626c514a12c7eb044adf24e5fac58987dc644a6570766a84489928d8fd4a460cf47da568da72c589c44419294892b4ccf72368ca22756088b20e88aa58a44d113f445b1592f5)
(k 7 11 0x28451df6bd2562868ebf20e3eccb93850afcbd898bd106c17accc6585f97aa195c5426d823d57af713322cfb5f8459f71311b60bd54646cfb07dd1d47133d5523ec7dc4495a3645bd54ac52968d9967d8a39367d0c94d8fa7da245ea545eb149c88b3ee8ea1898bd112cb20e4cd478ca859ab1)))
(k 0 0 0x0)))))))))
(br 101
(br 87
(br 133
(br 104
(k 6 9 0x9daba428314753e43031070713d549320eb3d7fc5421cff41946f912141d322647b2ad3a4145a93987cf4eb23)
(k 7 12 0x21e9093440e435521e1cdef2907b315ee4a8b113ac93baac5583ca552e1929781a464dc975995c5992181946872027a897454b3ac9152ce8e4749ba8ef59184f5eb232cd923e4819ecb37f94725ca32ced624215e1e9192f031924852e0f9aa95e1e7328cb3a7a6441cf9aa859cf490d555a48c20e4291c1c43ace020a155507073e440a5c43ace32b5))
(br 145
(br 98
(k 7 12 0x163293e490821a7d62c90c640425e569e9eb0f41d5679035a7d9241cf9414a0a6b01454f252c8da9664962ab94d3c4f87d20e96a44fd9d894c1e8a4a5ea18f0543c16f2981a1f4520af5ae90741448adc809922c46b414f90d6c94f8915bbf42c50593a9625425486915bca69e8b14b639074884e95a29db44f8f69128ea793e52cf67d6b91b1461ad23637f83e56ea3a0f4b0f9478f240d0794cf68b25)
(br 88
(br 146
(k 7 10 0x43cb55144a4797a92a5d2024e50fa39398fc749496a28c4ca44b5358993f852d0347902b543cae9d1394089b3c9323fca39ed42cd0c70b24aa8f41558c90a343ca2794f848c1c48c0d0f132c73d8b496a63c045a98f0306311e43558993dc3cae7d)
(br 90
(k 5 7 0x1423f4b31911e4c88123a7710a3a9033d5b88e9643188f2c9f55701)
(k 7 11 0x10f6483caae8e94bd40b6913d87911e51965564fc044059215c15d477a857146029f3c86bc6c809eaa30b2430b2a59ee534f0591adea4a83ca7cfa1647ea7d424a494bd427cfb01a08b7284508fb01202222879fa754168ef5aea2c83a3223b034150f41c82b5d2916190921838289ac7b81a1f477a83e89d1f69f3513a13e793ec841dd3a1dc3db5cc73ed760299)))
(br 128
(br 53
(k 7 10 0x12e5ba324960ea11295593e4099224440a8e4a27cab14681242c968a744e9424084eb249155ad49096a4851b58c68c9e3a1a2911a2a3179a787727da3213e907244b51fea30913fece5e6772117916e4251b453a99)
(k 7 11 0x47c4cb1c9ea929cad421f252d48643e3e9d16a7f11f31d5a7e89095c9f1358785790a6415d1f87c940ab3ec84ae8fb453a4154b0a13255618d3e7d0639ed5a8b26a4085b90a64fe790b540932099275ae5931c773455624a68a74994fa8c103254e81fcf640c95422056acd))
(k 7 11 0x3e8a392a8482a521ec3ea7cf24cab41eaab9483ccf51f464f54c8ad4f5195a83fc151b40ca7c3d150a90ce6b83dc3cae7d9e87d4d89f1ec1fc7b8795d5b1f92849e4251c0c508fa3dc3c4a61e1d4997fc548789528e3a7fc7da29d))))
(br 127
(k 7 10 0x81b1495a8e1ac8ca56838084f6a72562c1c266322d49956893cec3fabf1b80879324548ad2428d64c958ab323e8d841cf5214ad1b92be407f3cab48b15a4eb46920f6d15483fab417f1d244c6d14c84f9323a90f3d2c4519220f2ad4047ca44c613e489ada34b2fe3715)
(br 91
(k 6 11 0x13d7ba3e970405076328e62d2c41bde4a3dd0f94c1c7c93b23e7bd4ce71b07bc3d1f4b88e99422cf254ab4d18ad0c1648b346528e8f747d2e0d1a3ca60f03)
(br 85
(k 7 11 0x1013dc82c9c80c3c7b87aa64d1a3c0c31501346763dea631468c06863151f3de069728a3de7646c51e968dac4649473254592b14f7a9864ca494d1e0707050bde563463a52c628d1509cc1531d68d0e8f151ee8d888c943eb1676f9)
(k 7 11 0xf7b4a5c82a02b30b1192c5404d62ccfe1cc2864a837bc1c4963e83a363151f050a0e4b0727a6295b117bbe458a2a6291d18a4cacd0781849d2588b1459c7c4962247e0b15a9862c1ca690f47df24950183a0c49499808879fa7d13d2022495b21414fac962ace769f))))))
(br 102
(br 88
(br 145
(br 69
(k 6 9 0x51c8ca03273da3ca3a0e6f07ac9d1e49c83ccece49c82ccd429f10750894c155a266949fea11fe7dab6320a33eec66f20aff80b1c2c936165ea13347a6d1251d3d2ba90ca4fb4cd5ab7)
(k 7 12 0x27cb711ed70794d89d16a9b5b9254cc994f85b8b6792669d47c0c4053e15a7aa029f2069ba096946c4793f0f9289b5a99ca79ea9e89f9394f8188f26c80a4a9f3c84c9ec631323ea7d3a7f2521fd664044cc651ec70a7936673789299c99c9c8db5d3ea3))
(br 131
(k 6 8 0xf71257ba0c117014a47bc965f03037c2d363dc7f22d0e25e8b4f8c720a94a2d6f3328e85a523fc9d27e4ab3)
(k 7 13 0x3ed3349ca396f032664ed262756f0f1262b63af721e8198e7bc2c8084f68e9f2de06495017b893bed038c881947472f2a19f646676931f6b787899a7c879f693126b78d89328cfb8594313e22d6f3316a46d274590b43d8e9323646d3e85a8eb68920243c8ec0cfba390f23a94c0c80a531b5b8459f72743d1b9d847e76c711610f197dc9c93a8e8fc0d1b7f8873ee16b3)))
(br 123
(k 7 10 0x41c4c6028789385afc80a0a7ca16276476025353182a168910f44be526b510541cf943825d331d13237ca6164754d087a249194be526ad0914748da3f0120285a3623c85cc63a2066f23a7cad63e894d880ccc38c3c83a448ea1e48a253a4cc3e63692a534323a829f31f0a6a771d44bed5ab7)
(br 133
(br 90
(k 6 8 0x4c9133149b1c4c5354f49a970894e449d8d8e3e4890ad2852644d8e1e670519314652e750994652e598ad7ca4eab1b)
(k 7 12 0x28cbd23687acc90a52ad09312280a1d4225218f2930a857a24c2c98e870878d850ca4f90b289968973c9bd5a262891122449330ab42d8e69d5bccc232975e88725d5a5b8bd13a4f5131d099a756f198788ea320e68996ab41cd12b328d8efb0974989d46d46274638f6838834ba857a09d1f291a0f2d99a067f0de46cda970f2207791d48996b1d5a99))
(br 128
(br 90
(k 6 10 0x25cb30cf2346c7f96e59127190ea828c722ca346dfe11d81a668b46c35d1f4d92f635b8c725c25e768dacd2625c6746d0e89)
(br 94
(k 5 8 0x12ea11233e8a17d99c4b8ff51907049ca4fa97488919269750c6c2de52465f69d)
(br 86
(k 7 11 0x12309749c6449859a4d432911f2cd3e3ecb35b893a2d1b7f83ec8b9ca049a2cc8d9bc46e5e7f8c7919f449cc750a2c23f3940becc622e528909f2cc8b31dfe43cc7918979fe8723e59a7cda41c7facc4ce9231c7f9cc8d0279)
(k 7 10 0x1fe7da2420699cbd0e40d334f92524e4b98f333ed2624e8da25077fa84999364a4974984d965121228b3ec91891459f703112919f70f10238845c8d072c89722d13334eadc14748e1e3f9e449dfe89928932dcff7d821c7fb1e4a48d3b0879393963bfdf6892467fc1d42b3))))
(br 78
(k 7 10 0x83a068710f59c8c87a4c12348a2e062549387adc568b70b781a0a0f2ad7face4a1464bc647facc4bab487addf71f1264f87b25c25e814393f0712e16d3f235684ba4c871ea9f5e81ee1e4a60e950fb3cab41652983a0a8187387a256f33)
(k 7 12 0x56a4f0546d0f23256882a1e992d4b7988fb31cb18f30f46d6646c2de1e95133192664f61e8dab5f2414ff13f230ff96a0af910e20a7ca4c4ae0a26b197ca1c63946ffb18ff8dad446d0e0679dc3d1b4990520b414f8c72067924a7dcb46bc6dfeb32064166640d0f928ad08356b1c977d90f18e43cce4bd8d1b5aadd131f))))))
(br 107
(br 90
(br 103
(k 7 11 0x2029701ae46899ec0c4cd2e0d23ed2d335199c4164e999112029ec76068b1050b181a0b393e9424749891f9ec15123f4ff23a23e47038ca74a6880a22899e83e9424f512a33190323b014442cd424c946ffaa84b9ac4ba1c3fd12a37ec6c2a62a27b03133018e9492260a4f622f7)
(k 7 11 0x1ff3d146fd27aa48a4bf663050ff22c7fc6d1315091c3c4489764c1451a47155590f40d6e21cb340ca308da1e33157fa744d9568c8a3508a4a847f93b198a9190635191b26cf512b11125589dc3d2782899a36979785184ccf5671b7f89709b829625199c1fca331c6c55a76470120a888898a89745428e3a88a2556f7))
(br 84
(br 125
(k 6 10 0x10f1235b881a1eb794a749ea3247512b12522ae364b622c53dc5b9fe918939ee932de5251c51c8d57150c52c519999157b8531ce3646d110b196e7b2347606cf)
(k 7 14 0x31cf71ef1109d28e470f0ff4558e1e4b724a494f323878c50b1879a5c96471f4a4cf8187ec542ce7a8aa52b133e362c45bca52f21ef920629b3d87c8c81b3e66454ab33dee6f0c54f827a8999c556e22af70f79dc3c87ccd2646c92a7b0304492afd8da06b720629f2d12efd88b159e8b07aac6464652306f4ac759e1f2f71eeab13b238788e8a32ce7ab10a38cb3dfe99))
(br 78
(br 89
(k 6 10 0x40d3d20691a36cf07991c5455ca47f90346d9e8b11f4555a7a8f534a322b4878feb1948499f491a0a24e52f53cc949094649e0a48c91b3e062430313ea37f92324e1e99)
(br 91
(k 5 10 0x23c47e96ae9ee470f12967c0c48e0624e1f33067a465b81bec1270587897a3afb43e6633e068b)
(k 7 12 0x1ee93a470543c48cf264c9487a02991468da1e7bbec4a449cee1e8189307b90a1f4f4960a7f85593f470a1a667d96652930931e546ff8a843d2e7b1469f12587aae46ad1017ba1e818879ec464991e546324793fa7c7da1eab91897a4646dff252b213e55a0b233fe92496527d03fc8e928ca52fb8a91b1258abdc4960a1ea8dc95fea3092a325b478a11ea7d51c0d9eb1)))
(br 99
(k 7 10 0x2249da4c47d2680a6420a998fa2a48e024b44ee0a7c892c1646796283d61f3b21e8acadeeab0ff25e898a8a322a8711248d053caad8a1f28aa1cab7bab491925598499b69a0df233fcce22282a767facc58c3ed764b2320a8784cab4808de7d91d34f223b4d09397c55eeb1)
(br 81
(br 88
(k 7 10 0x2972349cfa99b3c88a9a598fb4bcff8a89940d33678929f65d1326d122ad08f1dd562228ad759e404f54953e7d919e455879454879787707f3186b4cc7f3ca7e46264877f81d4438cea1a79f4809fe992467fc959f1b043c6d560dafb24b2f8a91b23a994cc8e8fa36c959ef7)
(k 7 11 0x1e48d9419188ac8d1b449f446c7991bec438ff24646dff014c91b4948da2c8d91d48e067fa659eb31231f691bfcf251c0f27d4fc8c7d916ff13d3ec7d1247c8f91b7fa1c3e9ea9f11247d4748cf2ab629152adee21e8b4cc8a9157bbed26ad))
(k 7 9 0x23701276a9bdc878879e4f72471b3e887a25f6c50898fa02508829131f10fa0c0532b30f99ea0a13e27cff238a86f25e9190d1f13e43ccd8a445152530f21f054983ee228aa76872ac48487ced1622b6b36a4deead))))))
(br 122
(br 78
(br 104
(k 6 8 0x10b33c6788da072983aac9c92346c91c3e6a46d0f23687c2e6221e17ccf51a663a40c67a470b41e52bd)
(br 76
(k 7 12 0x21687a06911033f8f72d97c73206998cf518830b2cf58885cc499c1c4ce1627c8324606cf5f883b3d0b59cd421d0b33d7e42ccf59a04938978d82cc9e0a12f1b4ce162b32149d1b07f4184f5f8ad4bcce0e12e839ef3b0fe39d1c5992f0b87a4c2785715b073f9034cd2e1dd0725cbe1567f28c94a5c5895b3393c8cb58b32fe362cc59b3e0610e1fc050b33d46ff)
(br 69
(k 7 13 0x33c24c879489f44ab47f99eb3069879fa4485fc04f733c8da072948adc9da0a2de520b349049afe6729838ff2dd6610725e99a5691c1493c44b34914b49d0320f332cca481a4e99c659eb11264f9213f49dc3c735b9fea9)
(br 62
(k 7 11 0x3ca5c3c8cf51ac440d27678794f92eb311d49d9ebf21e40d0742c9cc3e6a1fc97919271fca325c48bde22ab1ee21e570673dc7fa4c1c41dee8190394b3d621036799c87c1ca399f2759894c1ccf5fc942052356890d643cd241fd272902b9e53f2325242d23a4b3d6333)
(k 6 9 0x5fc1c9999e43ca391d9d3121e93acc4f97e19f0343c43d12f75b90f28c94c1ccf5894733d2959894a0a85b3c3ca52bd13ead25227e4620c94a328f67ac66661)))))
(br 84
(br 123
(k 7 11 0x29a98a4cab20eb725e08f8ed348ec1496ad3298590f4c44ce5297c1e4a6f098c3c4ce53074995613d47c752d20e4bca53185a6451c988ad83a1e4bced262869dc3c915ba2c43c6f8590b2770749820e770746d0b08398c3d6ed1)
(k 7 12 0x12720f3313383c6c16c6728e7a20e26c33a3e466f9984657a790ee839671b4c8b73fc2cc9a449039490343e8e48e671d07591a8e11f23998932de52fd45ac42c6979193b20f2f2523487b27cbf2345b144b8a31631d4b69a9484b98f632c641ecf2d828572367711d4b6c22b4de974c87741c2260687adc2263a4a48996b1da30b))
(br 81
(br 103
(k 6 10 0x2f491404f327097c0d3317b273c87e8fab145a1c2657e4443ac2d7a9708eaf4b19983e91d68af447666b19399c316062665e963038e8bd8884cc7616f7)
(k 7 13 0x13346c4ce4e49cff19c8723691ca44f90f334492359ac48d88b0ad2f52f1b978989671b7f81567d265625055a344995ec9c568379371b5ea5e470121e25e461571112f233fe3643d23a09162372f12e4fc8e66c508898a98c6d56f71554a63624531225297b891aac949bc873c863af48925c589bc87998770fa5997a9721c44a62f74c83dd32bf2f5a30b))
(br 99
(k 7 11 0x7b88d1ee896290b68aacb320e2448396679808999293ec1dee1033fd6683a1e859e58a3150b156f744ab411d489bc42c9dc3d267d4485b87d55a4424b633e84edee4ecf27d99a4e0e19c499e56610f1bd267fa243fc5fa1f3b4992f99c1c9dacd16b1)
(br 86
(k 6 9 0x4cc2cd124c899c6e524ec37cbc90c8cf3010bd3c87921c6f4c85e9f6670b13b2232f4593242cde216889e4536924cd7b293ebdc44887414f76493b4bc99c2c3dc8c4ce46859bcf2c5)
(k 7 13 0x67a64889e481a4629ef7216949e443cf2c512342cf28d92a24d037bb24fa1e5050fa4ecdaf74c80d7238dc04cf68aac7b9162370133cf768adc2f446e7691a660206f919e4326368790f82a258a1e4c92ae8d87987a6616b3))))))
(br 127
(br 99
(k 7 13 0xb31f223283598498a5be50e51d8c7d8ad4ccb51248c56acd631f0a37d84c952d18e8a1a468b10e21cff2d56c54968f2126675a8b3286a37d8a923ab72b4bf68c2c8a859d1d2b14643ab49695a91928b32b448cf93ca8cfa4451516621c9151cb5f6c513649a4648d462849328c5092621d3255b19431435690758cac2b4a12e946265632345858c8c839667d53483923828b341e8a46521a6ab4f301)
(br 81
(br 67
(k 6 12 0x1151122324ca743ed5a79282898a85aa243cb15f31f23ecf16651d9f0346c314bd2d4ad8a96649480ad59e46498c7c1fd3e808b32f68e56c55f727)
(k 7 10 0x202bf18a44858c8c3cbecbf3ea7c08f8c9d5015a8bf92b3c93834c8c893e547629270992d4bd98c6c7d96b2380957859dc85862a031b42e620d33729a24d7b2742ca98bfabc6e2a47c2b62a62c6c1d56a5ec2df24dc80c9e460fa5ac6d4717e232449a47d5ac9d9e67))
(br 129
(k 7 11 0x1a25496b0b089478fa628b5274b78f85aade17231325a84195c9f116b74eacc2af25525195888b5f96622d6e46c8b0a1224d19c8bf1a4878ca749287322e32995a92b1a22cc8f3467b1d24a968d15b93d45a4552cf)
(br 141
(k 7 10 0x1a29f13e43ab427e4649ac43987e8da83a2d26bf13eb303cc84bf398b624df62cc44c54598b648c0444b3d16b7141499662ddf64c8b31fb1523a48b3d1624c122cf458e64f526b768aa44e99e5987f4d95519f211533d4989b0fe33a4d621cc8099e49d16935f8569427319e631163f8a1224ce932cd0eb5)
(k 6 9 0x918d1499669d1665f9a22fcad2cdf633cd1126fb5489333c3ed266708733d1e5982cafcfb49a756a7319e0bfa1a47155687da4d23588cf19e5f9157da4d6a2c49da0a7f202cf21d668b)))))
(br 142
(br 77
(br 123
(k 6 10 0x92d3552535315a9011012256b319da4c8d8afc04adc4676ab2361133112e44c066681adc4c894af4b52648923e7a15251a64b598c2c2dd161470b0df014c91b9285bcc45894254c1666cf)
(k 7 12 0x85882c8c274a39bc2cce03aad4ae37c2c3457acf4b90113b0509d2260a22c9d8085ead616975bccc33da24a5151a216ebf44952cf988c90c94bd5caa9a3370b55ba6f31858b528c5aadc3e8bd508ab64a5e031b2165b84ea168fade464cc91a5f010b74493b1f0bd2b4fa2756b0b4bc0c2263e4cd238a85bcbc90c8e0209348e5a990ea44ad4b18ab0da9317e8996b4616c7))
(br 103
(br 123
(k 5 8 0x5e96a8f1f4548ab2a52afb29e3e94f85cc44e54553e072516e588fb5e96b01)
(k 7 11 0x17a5fa5cb785ccc19c48d625fa2e03270a324cce27c9328e6e2b30193895224bf16a7dcf4aaa842857b011597e8519be02d14b868a5c8b1166317e9317e735bc6c9e83393aa36892727aab27a485a21a33d8da5d6a29e4599c44a0292c9d620cf5716a688d14ca5c9ea53275f90112a9797f2512a275133d1162a4a1909634a93d225295fb456f03))
(br 123
(k 7 8 0x298e631adc3191eab0ad4a45596e8f9e85eca602971f62a455952899e8ab1269980c54225265f8a9a4d6a4aca9c6ca9a8ea7c2c49ced562542752b3d09d4ad3c94afc3188f12b299984aca463a9a256f31)
(br 138
(k 6 10 0x4aca79f4891fa2f652bf0b72362dd3aab2a5133d15618eb12fc934c8c72dcc694ab45e9564489f23cbf2369731d33011562ad5228c24e859ad4649d26bf4c89342c8dade52d1)
(br 145
(k 7 9 0x2c70328c5590f40d1f5ba742267a28c2dec73d478b72aca368c2c12eb53581d6364eaf5470124e8da062a61e15727254a9448649634a88fd8d130f23f039291f56833c0d1b2dc23e6626642c70abacc9e02b1)
(k 7 9 0x1f48f87854c3d1b7dcf4878bf28e16d10c72de530123e25244ab456cce8dcf616252671595585eda442d47774996f1b80a5c9485fa4c5f9564f4bf5ba761e17e5bccc5f8932ad2e2fd6f1b80851afc9717e4aadc338ab2fcb74ec3c2dcab4a94624ca35fb1c4994f4b8d15bc6e1731))))))
(br 77
(br 123
(k 5 8 0x11511e46d1568c2d390d18599e559522c69da4d0b5acac2756e4bd6b01)
(k 7 11 0x82b3c9d5e95241c9348c3a8c924c874ec2d6a4150116b0b4b49d09d82a024060e8b5bccc406464de16a3095c163e8a92311248ceb632464e49168cb61626485a46b522e02c70958a964ca42fd22cf838934ec4a522cf19f237e8b5344948b76889712eb512ebf2deaa911565b96ac985843af445adc9796e6490eb50b5aa8b585a52bf1235a92342ccf5ea8e031b))
(br 145
(k 7 9 0x2a4404f24bab44f51eb11624f4c513d8d8994ec0480b457a9f1f60893fcf56216b3d2b4d18a8971fc56a7a790b53ecfe9d80aac519322c5160fab12f60240d079993d12e45c056a25ca31564bad5a2cf)
(br 103
(k 6 7 0xd123701243030735fc1ca79079992d2069d20e8190151af5a32917e4a5493e8935a83e97e44a764b11)
(k 7 11 0x1070bf1624397efb8a8bf4ce1e203691a3079da4c8d9eea7849ab53246d1540df646c224a3c55073f90743a75a2ab0aba7aaa24d3b45856a4cab5a91592c447ba622f4ad0bf2d4ad2f6b3018a82b5ee9783813b2599c1d1513a5897b0140d3e2245aa5d1115a3452e264bd80c54404bf9285e93abf99c1d272f))))))))))
(br 89
(br 133
(br 135
(br 122
(k 7 10 0x11116f2308963c74a684aade7643cc42be8e4b93143a64a38de2ae6f4b9314650e2a448e222a63a2a6624d262a55bd3c4c92a4e60a3259a1948299d5e11633485398bd414ceb723a28e322ae366fa789fce498a73190d28c9531b43a9c4e9625a4448cdabc666a4ecae889b4d0c66c6e6317)
(k 7 10 0x56ca6aa2fcb5808c7276321f68bc663a10e9312a46489438c72757f3b47e62a51195a89931cf62d49e97a933150e3162e3145a88753cf4498f6bf0f649ab42e68753c668a126ad4663aaf0f64b9292c489438a121c43a24578ce8da4d6a284bd232af1192f56e284df4f1313291228caf8ca1d4e4e5292b42267294c0421e769c8449cc429beaf1907321d7b318b844c741ce77191428f8739dce5f6cd))
(br 100
(br 99
(k 6 9 0x4752d2689b3347d948cd4752d44cc49688b88a0657ab4989fe4a59a15a5fabd5740e3b0113f8e91d13f66ca54ef5)
(k 7 11 0xb74b43396e8514a4ed9a931fe4f63b1114e29cda3fbd44596a265fe0de852026920a9da4d9a22ca7265ea9714a2b53d25c9ead63a7f81567d9ea5ca597e6d0ab5394b8b9fdea55ca712e5acec4d5eb1766c6c4b87fa5c949ea80b348ea434f4587aa5d324056b0308b94a0a8b89920ab549866a9c538bf8b9fdea2349919aa719b1727a829214f59ab58088b29c4b91644d2146c5d8aaf))
(br 86
(br 99
(k 6 8 0x10e62abc2c50e55a8496bd47fa264749cbfd62992927c88aa1d5244c8733512b504cd865a28a8ea2caa98a295132d14b3f88894d2c94d1445ce53f4b542fb)
(br 87
(k 6 9 0x9d097908fe5721c2fd0e498a3121438839e6534562a2c90a643f88d4843091b452431b11a4bd5caf170f92749340932b5)
(k 7 12 0xf54843150e7fa3a7aaa43d51914329a2b3466ad4132bd2c5217f8a116a7da4d9a22caba65ea971fe1fdea548990bd9e9f51d0feabbd52e09390a2d1766821d26cd5ac6c1ff214b87fa5d325147fc851613794a2d9a10ecd5ac0c55d4723620b4f81aae6f3392e19aa1062d5e5af58b8cd25af51130319a117397ac6d0ea3)))
(br 128
(br 87
(k 6 10 0x23448d214a60e2f5297a95717a66d2e32a727a29cff21d469098e99296102cd9cc5c17e8124cb2102570d6930d6388c2878c93d3fc35c7532b5)
(br 102
(k 7 11 0x9d3048b94e0de9b33860c7cf543d2c24d6a7d9291f73b0daf545cfc9c8f2131a5a8a46672a13d516252a1253571371f252f59fb1c90a525ac0c8b96a45c6d2d516465462d4508da5aa2c1be2e45d6e5394b4dd0ea32c89cc5ca709344ad4cf1b)
(k 7 10 0x21c4bcfc47ca13eb1c8b9325a97b1b11b5194d63a76a516a55d4640d574fd8e40c9da6f1b18e5acfc4c96b574dc7423a90a2e7e4751f28f21123a6ce490a3b3f638a32fd1d1462656b3d8dbfc2fd03339163f86d40c46d3f36a2c7f6093f1328bd5d2e13943a64a5aaea70799489b21c3c9cc5eca696287318dc5d462969fa9d8ef5)))
(br 142
(br 99
(k 6 8 0x94afc968fa5084ccb53f25a9f99d13310af9ca5aab8892df391471365299d132d7dc64589124fd4ef5)
(k 7 11 0x3d4224f5465062de6e9d02dd13193d62f2d2327a93d4659aaf0b533899112b52587b264a7232b5578bf1125fcc42a48988cf4444da5ac643fbd5173f06728651aae974c8cd2ae6706f33a5e9e1124bcf56b0329e4d8b55f92128c44b345a946bf98888adc66a9e7a2ddea089668b72f5373126eabcf42fcda08b2269eb751bd4cf1b))
(br 65
(br 156
(k 6 9 0x1424498a21d573ea8c29cb745946484276d65ac6606ff09d8c98aaf0fb4a94232931448af0bd33eaea38cb343390e4b897146b74593229e8f95f4b19a45cfd4ef5)
(k 7 13 0xa53fc4ee32cd3d417b3189898a242c57b196688cb36aea31212fd8a4b5ea19aa78cabc628cd9e85196aff336324b5197ac0c7f9196692d7a8a745cb55792d07d296522f66296c4ccd14e5b92d43845ca52d8bbd41f2c543abe961eb1f4b42be9f2116e4595e7d8cd15e9d5ac667e13b192327aa2c7f9ea9909d8cad60755))
(k 7 11 0x508a34eadc5192ebd112c716a21c509f43ed5d462246516a4ca6c438de7d63c4c4c94217aa7276321958aaf0b1328b545caba2e6f4d896aae899e89ea54c10bd4da848d98e8998851a74ab98e31cf65089dcfd1334926891425e94e8bac632cd12e4fc4bd3d161a489a048991366a246798e4e9134a4936697aa15389755caba8d32f5)))))))
(br 125
(br 102
(br 128
(k 6 11 0x67c7c928cf2f47b8ccfd2740c5248caf54e29d9f1b24e9c93f28e25e77278c9394f636ff0639c8bd0ff3b878aacec7ed24bd938bd526371705bcee060f73b13a33af64e4dc5ecf6371d)
(k 7 10 0x31ca343d1256c944753581a1e639471909340d0f928ff8c85bc0cbd8e88da4c43d6b46e32bd53cf440c19e1f3b49887cecbd18e87be56e162c717b039192d1472710e64c6dfe2249ca32ad8bc7c8d8818b12858f19418892844668f0346e3acf))
(br 127
(k 7 12 0x88ac51e5721c5890ea7202cf25c458932b52e3f84e97e7317e8b3d8bd2d4b1478969427f09eaf602a716b18d7b1f51c9c8e9116291d67896ab62a1066495a9383eac4ad9c9e4c110608751a26893155b2d8f8a349c49d393c89960c7e02c711d2b4fe4051f5189333d7e4551f898bd1927f28c4b94e43ad67b1b)
(br 82
(k 7 12 0x1fa8799c932527f2c48db3c43dfa96b1493844c3cc5899622027f19e675fa748d8ce67a2a80a2619e675fad44b58a2dd3a48d173f88718a2268e99d12b78fa8c9498a112c92227cab63e202589ec80a8e4614c6495a5f9ed5623b1f2b422d5a0f2ad9db142b67622e3ab15b84a5192265a58c759ec7)
(k 7 12 0x1190ce898793d648c513b45a4c49a367f56833c7d155a8276673251254c7cced5b1f12981917476391f096a24ad8fc5c628f245d1d461119ea9c2c51e338fe116ab53b0493a2e5389f33a744e84a51f31d2e2e91a8c55a46c73ec4c8b93e6491b0c74a9471f45e020c7569932915b151172b5461928963c7e2623eb70b74e96a3f9264f4a967c6c192b78f8fe67b1e3a9b))))
(br 141
(br 103
(br 107
(k 7 9 0x1291134949428e5291c64274ba2d6229d85a8cb4f91cf4226622a437a645ac467a044cf56b118cbf4a4a628c92326cb287b22d3b19909494659a116a92644e9624c9f4919321bd52950fe518b65a916899ebfc4c8993c8929f4b64649b5084ccf49ea256a1feb51e4b112522d43191429b1462d5165748b9ff492da259b01)
(k 7 10 0x5fbfe6292853bfe7a4953d33c7451850a956a40c8c912fd112f966a7c918ab97a9b8ba4e27a284bd9ba6e3a2fd3950c5ecf5fe45d3b4749097e224999ebfd6a14a4a94e4f9cc24ca17f8a1538a714e5aa84b28b1fe137498b84296d6226ebf1fe91c654229c872468b9ff4927d12a324a5393d2263a16b072f450a9e46292898b99d9b01))
(br 128
(br 127
(k 7 10 0x1ea8ea5c266629ca8c9da62bf23214e49cfd3b5064a29c44ad4a6a8e72cd29a5367203cabc9392d367e574a4917b9d3677210935a946334c92d4a9a1c64d342d52f3b2f48621c16d164bcecb52f4bb3d)
(br 139
(k 7 12 0x2dc8aaaea116ebd5185b97aa38ea6c5fa4e8e9429da945093b0b6a144b5c27293b1696476425fabc9d837a25424e5295e93b5044dab7572f4ae4ed4155c94af4d60fda4a254ecd0af25c7f9492548676112b7484bf33440a524caf466a9e62f5)
(br 145
(k 7 11 0x973d4af26ecd35d25504b509eabcbd9ba4e26c9941d2725c2bc9b9b94193a7c45adede6b15e7a9ae1ae7b9495d494928c95aa7e762767ac1d27558b55e9fc252a11279ea32bd668cd285ae2b2aeabecd579250a3a6a973152428ea6a5cf492cfdeaa7)
(k 7 12 0x334972948f93da0b245f9214f4bf5799a5052e9314a25dea6baac27a9d1eaa33364a57c335264f6df3b4584e94628ea6d753adc0c99baae5acf55e5f8cd4b9314f44c9214f5933b4f8b529cd725d562f466947252be486768b1ea44a9d6f1d))))
(br 143
(k 7 10 0x1354f43e4a789a4e445ea6baac35d31335121ae5191335ccd87ca64a3346b9eb114a54eb704cb5e1e7e8b58886495a872429f13e49b35277ccec264b6232b52652e1bc975686f14e5b05aa1c994ee7a976483fa1c39a645b0b5439214f5329da5daeff)
(br 138
(k 6 11 0x31445d8a92a32a54c51328216255146a517a7da4a6221cbd2667aff1462dcff5fa7b1d22e5285bbe6268e85a95c5e9fc3f96a937fab48b9fed7)
(br 148
(br 107
(k 5 7 0x1171ecab116b712e438fe7a8b748e06b122e579177ea224f48bbf5eaa7)
(k 7 10 0x45ca724c7aadc4996e8e8a724d5e29d9b0f226668a714650addea1317ea06b78e8b721c8b9fc8b96ea7276938799c5588b5b8af12eb11118b8f55ba74ae07d3d53aab24e7ac8c7ac5cfe12e5052583cecb714244b3526ad092c0d3652903668971fdea21c9707f43a2eaf6289390e55d2e27a990ff2583cec33516b74988999a62abc44cb63f8da4f5fa2349566bd54ec9))
(br 98
(k 6 8 0x1faaf1314e5f3132627e864a9e22f517e9097a56890d3592ff15e4d531485fe4c5217ac5c4ed5e192a77a89f0976493e53bd6460fd3ea243eab429d5e10e7d4bb25ff3d)
(k 7 11 0xf55b9af0f40c55c445a60624e1e35e233b0b712f0f1329f16e4f92e55b25ea4ecbd6693b264ab6bc8c192b7458fe3252e2fc97439325ebfc27c5eade1e43c7aadc6baae2219a64abc879faf526487af46baae462f466a7c335ead707f3f5ea57b25fea7)))))))
(br 129
(br 103
(k 7 12 0xa39af234742252d63835e4694d2c948fb3b669521ead70fb3b13e8e929465ae7b1eaab4ec94242677a9216b95624e4eccef52d92535d523fc24b236bd2d463fc55c758e9911223a899ea022ca10f192fe033b2ae7e35d3ab513b48d3a4a5420fd4860ef5119a3b34ff418f50f649cb741e46cd808548896699c29444b3676b78e92752cb48a7c65fa464f553e425acedae8b)
(br 128
(k 7 12 0x8b092b1c8b275eaab23e3d4cd9286bdad16b714145860a1c934c8a2a1c9319a4eadcabc1e4b3b19a4c8cd2d51609d9fc948b5b93f49d47558af1ae45b34bf25cb513a9f12eab0b496cfd48516b79dc7411f4da7a7b6b9ea334f5458994ecab19abd5a8b133431d625189b16f3b1ed9b4d03fbd49db360e6b8c735cf74b928638bd3fa546b18eb1296a30b73c93b44b368323)
(br 143
(k 7 10 0x7aa3a990ce275ae7aa0a4fc9d8eadc4950e50d418289d22532ff1ea44cf59283149d225eab7828cd1255bbd45b87ac94f6d791d2ca092547449d05fe2d46ba8b255042b56e2d44ec95af4b91a6c21e64a24ad18e5bc162625cc72750516f237a897099a3a46c712e92ade3aab)
(br 148
(k 7 11 0x44d55112649ae56d248999a16e896bcf48c9ea17eab4e82bcc7b5d1c8c9579e8af41cc7aa93daeced269906ba3a47516b71af239e845aac51d16b748dea11655d21a4ab420f3b5788966cf4af86731caf22caba388b9dbd527410d73258241c60b1d562bcf521e64b34274f6d79189d0daa2a1e8b1824598a4e95d6e116b70c757a0e2c5052fca2aaecd9fced2725)
(k 7 11 0x13af582a3ab71363e9ea669ae25cd733422516b78ecec23b3f49d1622e76ff18227d9a6b866a7c52d46d735827e765eb34ff2327a4151d5694b2adea2470519b3d23a31e42f50c13d957193e93d13d7fa3b19182f54c89399a8ea244849ec759aad4648ca3a33642f545d1c7fa4648415f219d9ec63aae8e1217ac1416f3d53deb234593b2bc56bfe4ac5)))))
(br 137
(br 69
(br 138
(k 5 9 0x9693f49adc5090549cc743d2643d5f4723a878af56c8c6b95a126ad35e7eff)
(br 98
(k 6 9 0x22e27ef55b8948ab90bd68e8307d296224988724d5e48d1724e90d1c45cf244ca5eaad0fd7a8a724c8745d5ec915e12155853ce60b237a883a4c94a1c94ade770f)
(k 7 11 0xcd92c144167e93d24928ad3fd8e4661f3b056c951d9fa4f112424451d4842b6c2a4993259f91d4961e20acd93bd4475233fe7e23a91bd61e9388ea9687adc4759a2bcf564834bd56f233fca485a9a6227aaad4f3d089192f5538ab0b156993230c97ac5e4e5043d68e9310755a9d8e24caf4ee1f29)))
(br 81
(k 7 10 0x8f8af568df1718a2248fac59a6ba7c5b93e91896a726bc5ca38cd9c842c64896badc5e95e9fa59ac93892d5d6e2534b6b9253f92713a58c3c9293293dac3e932444af92d2e8e16ec52245ba4e304b7a5c947a88744a663e21e3e99a2ddae9d28e1eb4b9c891d2dae4a47ac8e1ec105098a8c9eb4b91abd4e7b11f8ba462dcc78e88bac55a9b)
(br 87
(k 7 11 0x1feb51ff250569f4b527a9916a2b533150c93e933292da4ca589f253172d936494993da7410f4b3584c9fe9196c5ea72494f5879ae41c4c91af564d2cf6a709fa588d3fc930f58ba7cb628e939233d54e5b13e20e56d1e4a53d2cf6c5)
(k 7 10 0x2f6969f0ad8b9172d444a9d3e5b0c13353e919ec608fa56aac5898a49894a46a719a9285e94b7ac8d4e7f3d853a7448cfa7ab05562742759a3e99c55926d70a1669471eb234e88fa7a9f2467aaad82a72dc3c47d294398a2d5261255bd2cd60992d49f9f6769307eff2d88e8b526592894a5154d8b70d72b513152c43eb14838919f582a70d7448c97a86ba249b4b4c11f96d56c7))))
(br 165
(br 87
(k 6 10 0x53ca51515a64b149399a147417ac0424f01358939acc583a7c4e8668d74119a41deb2580856a02c728f0762894a1e3d602a30f5878f59ca02265ae64c144165249450992f580b354e7b)
(br 107
(k 6 10 0x33c3d9fc4956e0ab9ec7c9ebd54e1ecff0f202c70678f8fe3349d0f582a52c15393e09d414f58bc7c82a9d6e274b1136a13d4894a43d4a13e9e43d4993cc059ea3)
(br 102
(k 7 11 0x4f458ce632fd1313d525292929eaa79484f95aa38f92527d3967c15071251253dbd56231cb78f9254f43796e3dbd54f0f1394f55d2f56a28d0723ec79291fa085064e7f22c4657a505eaa38b851c7ca4a3283a849ea0e8caf4399163d86f1ec6951bd54f01)
(k 7 10 0x10113e31d5a41d924c61e49d3b80a941fca76489d808b716f0519e53ce4ad0a788a0ac90a760c05162dc6293a45c559f5827f16e2ac7b2dd3a53cb120e3d87b4a9f582a78789b0bd3398239a9cad18a2de3f0f04d9fc3397acf8b87d1166092c4e9827353c0546f5))))
(br 135
(k 7 11 0x1ea57d0435e3e990af9e89cc7d3d7aa9c18a2baa693e7f80c5cb6264f73b2229d95e2dc379fc2c56ea77aa2c29d2a27a892749e93aa76b84b9e453a2c8f8fe6294e58b043f9ae4b96e13c9553a75eaab)
(br 99
(k 6 10 0x10511f5199a8920a6692945956a7105a48990b7259d882b34ff45956b1041516af56b143fe7222488c65258eb3c2bd3219a3359e7fa8415b0528ccd3dabd1635d561fc19b2550b3d3701)
(br 147
(k 7 10 0xa3222829467b1463d5ae2869abd54980c5c44501a0857ab482b247a9bc6299280c5eb64747ac059e8b1079e98a4760233c48692c54062f3b15a64a026b853a74405827f22e40682304d73254e972020ae7eac41f562829fca764a2deaab)
(k 7 12 0xd64da74a71161fa8f41e76c507d2d536404d75589b1ae539ed5e3d41eac51297aac6228a95c4168e7f20a55a9c7a853bd4ff9c93d3d63acf0af8e8a72ddfe33ca12bc6796f3b6686725c2dadc4a962a77ac05173f))))))))))
(br 85
(br 107
(br 141
(br 103
(k 6 10 0xd1549cc7e8889cc4a5117ea2d5248d114bb143ec8ea47014bac4918e612301909627bad447c2fa86021a32d47dfa0fda4a25194f622a3)
(br 98
(k 7 10 0xfd44c43cfd4e95e43cfd4bd4c225a223e7a9f480b46a6a3064d4d2e22d5214144d4d4711044a95314544f8bf5b262506b62262a6b51c5c1ce1e7b8879ccf75488d2546b27a92bdd5e4f4809eab13dc9e94d80c847b94f0f4b87d9a256e2e4b5114069e6b1f692bdd4723)
(k 7 11 0x2761ad5f0147c1ad4628e3e47c8b9167dca53a48c88ad54e112247214e9cc4aabc7a92a5094f35a3ea380adc8890f9184ba4711538af0d157a74a7948af3f51316a53c463e22c7a93b8ea5caf1cc4e853bd52e1ad5f23808892b41225aa267a22662809eb530635a9f614f3d87c8deec9)))
(br 137
(br 81
(k 7 11 0x12d0d13cc7c44aae25a8923268913294558e9323e232a12ae55cd68fa256e9d15eb116248cf21e55a29421e3e7d2752d1268b448af15e6b2ae17e4e930fa1e50e3dc7da2c50a09de4624a77262892b68e27b1124a7dc8d8af7)
(k 7 11 0x9ea5ac92d44a83e47b4e9f5926885314741b458aaf1ee3b8d6a1856a448929b1c1bc9311f68b253a112b57b87d2568b893254fac5126d1578d112624c794b4f7448fc4994d8e5b1920dea58af4ee1ec90a6c7948224a6c70ad2267eb78a892cfd2715b2113d1f2d12267e93bf49495e15e770f08929b1d8a12a4ed1d4b49dad65acf5124b51156b244f5259d93d88b15ee8b))
(br 125
(k 6 9 0x58b3c2d62a8b064a4d16324b539c9ca18e65385ba2d270f22a315014a962c71238aa1e0a96296a6393d64c8e22f721e31c8bb144551762a764e48deea3)
(br 123
(k 7 11 0x25caf8085387b2480b1c13d87bd511275924458ea70244faf58883ecf4f5879010eea363888c84c707aabca947c3c448f2a362d045189d2a4a362891264a363c949890f9ea4a9f82267a98c151523b01494192899ea4b1147946b5)
(br 81
(k 7 11 0x8aa1e2350f80882d2d0f4eadc87a2a2be02494495193eabd62c70a5d1c4ea5a1dd5f5b2971f3d62e21494a2440505456927aa3e793e87a9f47b20b471ea4b62a4b60a6b0f5a5915b1c7da2c51ea2d4f50c596b460a45cd12d64ecf)
(br 99
(k 5 9 0x4040794a91ad16294f0514e928f257ac4163151631f8791f12aaf29a8e9e60343)
(k 7 10 0x68850c84d14eb1488ad4504d129d8a5a8b56784896b1f0b1162b580b3e7e9718a58868c7c7aa3ea711f9f91f3cb152e47cb15a8c53453b13962bd43c92a4b9631f4ec3c41487b45922556e0c295344528909a27b4eb24324488fad135ad602274b53d424447c3dea1ee027d5887a9a250c4e9ecfb210ee3451e11e7d346b6504d18fc3d8aaf)))))))
(br 103
(br 122
(br 129
(k 7 10 0x12950b1cc11194e63a94a7431dee252bf4e98248d1913b2457e63c769e7d0a32de4650e3a13ab13064a1eebf07990b169e8b1824ec48a3b275fa64419054b94649d7e4b48fa5d6e0f251c8c44c15822730b13944c7448ca58ed1)
(k 6 8 0xb71228b8c1538a320a51b05a32722228c4e8fa36b064a31460a3ca3202b78bbdc1a2b725a4b535a5c5d464ac8ea574f147177b91d4aca712d1398fd2ce62731f51b458f0b))
(br 82
(k 7 10 0x11b3dc639eefb1425f8b731da30329a48dfa24681bf64e17e4d46d7bb04b59d881a8cb531e3b010b78585aaae7741c6896ab7818494dac12d5ee1575b9ef0b16f0351a0c24af720f2150851a24968898eb1d2a206c70a18591d81c848da1681a8da2206d11034a90368a8d7e91)
(br 77
(k 6 10 0x4e92248d82274935fc6c42cab92249c6ec624495a02c191bdc2de16122d141e46c709dbec4956f237b89302ccc5253ed3ab72c63605d2dda30b0790d29568c8d8f1d)
(br 142
(k 7 11 0x80b1c58c6c4294f818973dd030f781b1e56951031272b63a848594642cfb7b8f74f6368196a4447bbed031470b6391120ca31170358a244447ba4e363f501444a7a84a7c2d464947da4af724a7dade06bf16e85a4e518485593492650adc51926bf8d84ece651c2d8e484548d3592fc96b1c9d8b1d1d3b259474ec794fe0250d3d8dade06d1)
(k 6 8 0x12ab112d8b8f93f66a284731a2934453abf12a50883cb4a168c8c929422234f4957e2fc9ec8c9ec15a303)))))
(br 99
(br 133
(br 104
(k 7 11 0xa68e6499f44898b2d0c994a422b4c996a9409a44cb5921273f12264cb5373114b98834a623e9d43e94aada692b2b62a244438a53fab422d12c996c4c8791f9ca6214a45d36521071b5129114a4a91344b265af50f539a2615f230952268f033d8489d4932256e20b5340c4494a9344eae11252cec4fd2db3834992a515277909cc3e93f45c4c508791acfa2957e2952aafa188aa4c51d3948a25471d)
(br 125
(k 6 9 0x1ec136f7399473104494b6326ca60f296d0c4ee62f739896d0c5688952d1d471d15a5b9111232d2989cd1d4713)
(br 174
(k 7 11 0xb518a809f44ad8a31481ab54b3b1222259216e9348d373104c8a152d0d1f253555689b2fc51a843aa544edee5f946899890326c26e46af80c7422c7d555421f52b13628cfa750bf22516919882251675629294b43e96c2965a50891225233e4a588a2ca356c4c3dce689850e1f2b2871d08996c4d16f5)
(k 6 10 0x2469b0f7a697a4c5394a5ea22cf78e9cc9c9ee45c4c8e88ca0e7d8988a8ea4e4c95351d44cc42f6628ec053644d5ab5))))
(br 145
(br 77
(k 4 5 0x5bc7d1524298c048ea6283844ad4b1bed6ef7)
(br 87
(k 6 8 0x20eb1141243438ec0495883ac501a783ba8d0792a844ab4495a0e4ad474069e53c809dd2b41d160f930a344692a7d92852a2c808ea41a55a2c5)
(k 7 11 0x5696c8b256629257bc1c3063e224ad7ba8c8a8bd808794b4f715a254d1349428b1627ba8e2616280a54a11ee106f723ea3b18f764a24224f72c501b190190ab48a90380b463a910ad23a28d13569931f44895809011dc83a849d8a33bab5ee20e88a3e953dd4e4a4a311a445163d0d23cc043dd12243033cab58aa5)))
(br 137
(br 163
(k 7 12 0x315fb3f18a29c8b7ab0418b3f3692b07d68cc62a2c445939438d146b1583050c52b54a14e314a756a94488fa535ea89458c50a33eb4448992a55785314d62a8c68ce4688fa896091514257922304fa2b54b2514d52bd43ea9b317bca4495193e8f7988d18a86896a9329c35bdd4a1262994668964ad26268b2464a947b9929106b2847d7bbd5131d)
(br 157
(k 6 9 0x6088b838959ac2955a7f21e838fe8b62883c0c8b49ca47c9829f8b7a5c7c4a5314b456c960e3ecb518a56a2d6ef7)
(k 7 12 0xf718a4495b1f414225ef1d272569161ad1f449261ea9528445ab5ef292621f60a4c464b051127e9893f44c7452d3f92be63e1272b15a92be4224b71d8a8f941c929f624c910fead324fa891f23154aaf18a10664922d13ed128acb44483eb167264b06523e456a62295077aca428e62282897ac75ef53)))
(k 7 13 0x87b14f721e8a8a38f9ef31286245472723e9685397e58a2e86406c649d1f51823ead3d9cc4494b6323ea37bc740fa68ca54a8383158249496b460f290a592895c960ef79d8c547d01057c06824b5a27dca64e15a92ca429b25949f44b652d17a84ac508af68d0d4a5894d4b5132947ca685f92aa557c040614a8fa509122b489a6c951f28f2b52bde3b03))))
(br 91
(br 137
(br 81
(k 7 11 0x18246e628a9eea112a50abc50bd414a57b168e3d63e2bc5a87ace5a357858f508962943477ba0c6883da2a68abd4246c68d5cf70f741a95131d052a0c89628a122526314d110e898f89528443a25ef0f0751f298a752a0c2f724c2f8f69d5089342c8dc7c1a4611b48e29bdd1291)
(br 69
(k 7 10 0x10f24c24da256c5444488a4442c567e87a9c15e952b4d111d6895ab506924d1224d5a2bc9368a467f0b10f4387ac3d4a23441a949557b147a891448a50fb4ea443ed233d09d4b5233112247bd52a0a6479f69156864abd8af7)
(k 7 10 0xad32492c3c3d5923d61ec12a431a444495ab50c990a1e5490f6084dcc5231b0fb4e98a3ecc111256ad5ef030913dd4210730bdc48a752a484c943d8a1eaf727464906c58b96a236930a5a0d424ab15a2af)))
(br 122
(br 129
(k 6 9 0x13b1f0a391bdc3dd134112a56912aa91e28e225272942e864852362a2c489821232330616237074991b14701182489470b1414b91b305471f448c12948d21e51a258ad1)
(br 141
(k 6 8 0x1012630b0d696a62f725240494c2c26e62f78b9bc50d2a50d7e1c48962a2c26cc62929ca4489398c94e53d60a9c94a025f90123b2990844a5cc121ea911229e46919e88d24cc511f4f4be35a2546d1)
(k 7 12 0x68ce602344c962abc4e8c12bc891129d809054846f14690a2c5195ed16294f0f04ea929118251a2487aa64a2548322444a6c6095248a3c3a98a44914509124d9be2e244a52bcad15e8f112c54589c9129d2449b53bdc2964621f438e86d28d0f262a54a69e272c124460c3d4e034a8d4387cc47b9472d2967bca62e4b4948919ca5aaf1239e8609d4aea266248d1d9cc3da30b)))
(br 142
(br 87
(k 5 8 0x2cad45284ec9646952841ad0314a0f3595052b23808244f68a9d616d1)
(br 77
(k 6 10 0x4c54e0d19899244cf56a17b010bd5a9a27dcf52f1b0938d844cf5318587d94d92a741a512b591bdc8f93a25df668844bdd6b03)
(br 82
(k 5 8 0x10b1212fe170f1019097f1b11b2af0b47d12a323e4ec0c5097e28c8b2628fa54a94495af7)
(k 7 11 0x23f0f404505129e95a808692851192bdc5184492f6322f4f12e45cedeefb1114593d2234f878bf4f54f7b8a7a545fa847d91689345470b1ee5088aa4da224d5a0a33490a49cf47dbdd1227a98bdd4e2853114234a248096493262216d144a8d7f1b17e2755a24da2404504285073f7bc944e96a689f73d1412d4d139c7d1303))))
(br 87
(k 7 10 0x952848387eb45063461e64b1434602285ee0c991c944a8484ea41a5646d162c0c8c94f62830a8480a543b906c58b9015ac2c5a8591ee35ad6023dd0120241def25508931068bc2d03048c95ee13a9180c8d2a48d03139326471711a5292a8b62829487a564625606c50957e97b0127a96c2da33b)
(k 7 10 0x2d6161f2346176348897244b5275922fd212d49097a4aa5e031b07d98d3a1230b09d48c8e722422742dad4b24ac8e02f71f628c91a170f10f9192d85bdd061ee8ba531b23e7bc8d0b488246374913644c7e020894895b0b21ec521e566364960646d0390c047d96a48a1e5360256bde76a5)))))
(br 81
(br 123
(k 6 9 0x52c5c2963a0dc472962f2740c5262e4f63a305ea2a71d3d4808992263aa598c6c8b949a387acd5294c69f0b09127a949f55a8789e9f4a127a894c63a315271493e9432918a508fb250a18ecc68f13)
(k 7 10 0x11b1271300fb5787a762747098c3d4a2955f0b09911349d04d19489f475138aa02454c520a88a745293a8ebee8f271ea1bc6b1ea7f9491d8a81fdea52cc6021ac87a4ea57d87f1274c529a3b162623a91087d3e6af52369694b43c917aa949690f52ca4a325d9aabe1717))
(br 87
(br 133
(k 5 8 0x3dd1c099a3c4cf6f71ee3de268d92948547a1d3c44d43a392d244a5c860ed128717)
(k 7 11 0x41d1718a8a8871fe4e839154062e254c50953e916a17b9cc4edf23454a9320e0b245c1d2630422e8f075895f0bd344593e92947543478a824ca594c3c88a4a3c94b949114a4b34713a52b258a252f514b419232522a908f59483dd1e4a96a3aa110645b15ef1313a62a027b9013dd823dca0a4a43c915149d688f70d6879dca60f03))
(br 96
(k 7 10 0x1013dc2031b3987320dee4050b24af781a9428e53c3cb613aa128e87b1488a1628a7ec454e7d4583f64f47083ca6770f3f8628fea521e6490f3f9f5ef1307ed1d16879ee1ef178da06262f71a298c3e16f5)
(br 141
(k 7 12 0x489ea8b1ea252a73de3a4c50126a98bdc8e9ea4762b438b883ca5013de76244c924f5b10e4a62e7f1013e662325118e9297aa9c98a3a7a94af7a99cc4ec87bd60e3453b9382449b989b498a95ee9327e3dd4a49c45a0256bd60f0327a4762a14e8b20e43a767f94931263530fa1927d2629145cedef13)
(k 7 11 0x3d6870f1ea26e6283bdc1158b9ce4e0e7271114ece70f122f729bec1f24496d225684994e29d25a396e1e07d2996dee0f99f84c5927d1f2917b94c0fa7a92347938989134787d0c42d479f8889f5ee878f52844960a49e527ca4cb5c45230745c4c22693ca4f764a7e344928c9245a3434050b3dd4a2267a9164ee4a49cf568ca60f03)))))))))
(br 125
(br 107
(br 81
(br 91
(k 7 13 0x14ac522440d8b2d112508ee9d1120eac12741d489338be31d254227aff48c9d1fe4a646c59688ec8e07330898d93320262c6c6898a44c550a22444b1622214692742247b48cd252b165a6b0f6629121ec52cf660c6452cce31a2542286304ada267b1b88a9c2846d4548cbe4948ff96a324b62a29b2d8ea266618a6d3e48ea261e93)
(br 73
(k 4 8 0x1fe29489949f2888ff253278aa1ec5)
(k 7 12 0x45453b04b12221131b5894ac51011254b51550ccd8246ca49f252ccd8aff1114b5ee15af7236cd588a71e44a64e81a7451e9a456bef76293725a50c9c24b13456924f622f715f51cd67bc0d8214ea7c6c8da323062b4b7f9ec25f4d8d91b3dc8ac5cff5a933639111118a9f252c5c4ce2a22b494463696bfd8a8708ba47010898acb42763253603031627bc45820fd49636772468bcb5031237bc458a9f)))
(br 73
(k 6 12 0x4a50f1ef1d444043cb53d12efd9fc444cd9f1543d52c51ee334fe4748ab152eb10cd44844c659e13a8889d3363acf8189da744299c9da2e1eb7)
(br 77
(k 7 13 0x111222b167cfc67888a9c7fa22cf398b51ac16b3d88a9c2524ccf582444a1589fc27a7f60911284889427f58b3e471b2028ab1c46c6096a9686099f4950c544953d6099f1191bdc4f52f3fe028c8ff8a86796f199d9234bcff13a6792f7ea6b1947443963155084bdfe4bc3363697a959ec10952259e4eade5b332761ed010571fe361fcf6b12363dbde46275292470109d9189d8eccd6f03)
(br 69
(k 7 11 0x1037ec44464fd52b047fa6a4d6328a93b40e3a1133d88ad440c45e3697aa58a227310679e542a5609152070126681b3c455428193d45622f75aa7c335826291721ccf19ac112a32b15423fccf21d0f0e71b3dc4be369fc4e22a71134458a40428627157fb1c5392f8984ececa787913455191fe20c952259f2d14a465822151214a2253b1967cee662748eccc8da22266958eb3e06b7)
(k 7 11 0x4544f6228a89acce32b51038e8a18a85b40d338cac421460a8666111465828f1ee064749d12f62aa44f622c123a88a2ab57ba7c4551744a3222b494654225ef788a9c5887b918334cea77fb1c3c8a76093314ac529cce11958b04cf18a6799e06b7)))))
(br 99
(br 81
(br 133
(k 7 10 0x344bf22480a6c5f9a2399371d25acd2869991f4b696ff19a295290fa75a48c50c54899a75969bc4a98a44929528c523a89345222259a4048e88da6a2480942754dadc8ca3e15b291f3398999a1d489988569d43a92256a265a87)
(k 7 11 0x4052711f44962538892b49b7bc74cd19a2b562245136294e206b08bd56c75137b9bc26e3e2f6027b83dc345ef4d94daca3c8e2628418d4289344a51127ba6e3a4b4b111226e470166adc227478a8c1286a4a9b238092d1420d2c59690160c551399898d2ca49f363087548a521d5a62cb47c9e41f4ea80b063eff))
(br 77
(br 103
(k 6 8 0x246a519a50af4488793de3aa9066c74b1a971f23b3b41880d8c80b3498a92f7918914e47bc7666b7)
(br 91
(k 6 9 0x12b230bd4b52b3123a4cd0b2732366c048e89c8fd64c7d0ba5864a3b0b25a60a3a64c7e2658cc93e51d1238fa070142d9a8923a80892a02a4c8d151394a943313a8a6a6266ce50147512f7)
(k 7 11 0xc919ca9222f72024059a57def2314d47d2d2f42f6671d17acd2994b3dccd2ce9fa967b8a2a971f2028ccfd9a573985694c1d42965b1556a1e270b064b0496982898f8751e5234cc1d4a7138580fea12f52d89ab62a4551f2fe02ff)))
(br 69
(br 91
(k 6 8 0x2463a9511316244e167bc45224b59aad202404b18c8cf3dda26293b44c66a45124b4226167bc455aa5)
(k 7 13 0x15a4454ac523289ac45891123a9dac408932676ad88bdd4a2c626232b11430166c8c4385695c879d9112843de76a58e821c752255b2d246a1a859a2945291129ab45892d569bc5a96252894a94f94555a8789c2c4550b4449140458c754a42c48d42285631966b3c33a024054a10e33d0166a856a2fca4b354e08996c2c4550b44a843990e21e268ac455a043ab6225313b919ed62ff))
(k 7 11 0xcf19eb10ad5bbdc18a671e48abdc9692362962314d1284ad225ee915bc4c202ad2c43da9e462322328f8ea84a767840e467cab56ecd1194059a07c99f1f6699d4e276cf2c615b2da5c7c3c8ad96ccd6eff))))
(br 103
(br 102
(k 7 11 0xb722e8ca9c2656a53afc9f91747499c64bf31a848ea3216f1d5fc0c23f0147499c654240489207195b8399ff192333323a8ca2d4e832062f44494228516b512f3340e3229c2252eb716f030959e90380bde3a25450af44751247542b523a405febf8da4c1014bc650b9f85bc742c4b716ca1142bd4bc66664753311d48e02fd17a588935ba463609192c5c5b9625ec74284bd91a2e8ec05ee9b)
(br 127
(k 6 8 0x5a9622d491ac5173f05fd1e2a2f4b12fe3b3316a2556e5897e25c7f48d330bd39a453626648adcb516a4bafd271b)
(br 142
(k 7 11 0x25c2c52a68adc7bad48d9ee276975fa4c40d2a68844bdd6a46d3340d628b17a3449522d6e5897e27a5fa4e362dcbd1265b97aa111b49afdee3447bad4b113d22d2a1e49568adc7b96e236973dc4eadd26bf81a4423e50ac45897e97af52e0da4b51f4a97a68a5d6e1114aa5c4992ebf222b107e8e675245292a52ebd8d8a1142b10da4a94f4eadc80af5ee9b)
(k 7 9 0x27c8d92aa73dc498934cd42bf0910a18dc052ebd09199848ccd2e45c60c04917badc459ee46c96a3e953dd8246c8da16873dd6a24d7e12224e022d4b145cfc27d478cccc3168e106b78cc0c20e2e1232588bde76a5))))
(br 95
(br 81
(br 133
(k 6 9 0x4b499ac680a6ca391187a5a4c4a526c4daf6671d1195ea5acd262968a3ade664c4ad2671d7bc4c97a622de5a09697a67a3c545ec7666ff)
(br 127
(k 6 9 0x163276332716344c6c93a36c528e2dc9323a48a9e360fa52d3429cc7630c649a764f1505ea93632929d938a6d24bd131a5a5ea724e370111511d5ba8f2d449014b532405130c1a3c569333)
(br 139
(k 6 10 0x93a74c5454a4c042469296bdc246528aa02245eeb7049d15a4a44a5628a580889d25ee9f10f94856a962a52602295ee63)
(k 7 11 0x4e91299c745ec9c6293a7bc4c274f78783c93b294cc16485244a594bde261e52d3dc6684fa94f27bd3422a91948da528992f4757ca764e9311d2960262846d9a46e3a972022465244c9f2b51da6891404f912948a953b2749cbc24d7a9491257cbd1f294a76261ef114bc44c74448914eca54a25f0125e57e671d4d88ea244cd1b97c059ab7))))
(br 73
(br 75
(k 7 9 0x2ab2f11b979019391146427633273de76a513397a52276f74c929206939e51b2b24c6a6f748c7487a324ec8ca372f8093f4cc4ee3a8cc3e16cd143475199385a9d440468cf6a6ad8c517b01aaa4636ff)
(br 102
(k 6 8 0x4fd0f1131b044a2d4f3325a8c91d0f644a2e664751987c2c9fa064764e87839cbcff8dc042b5122767352a6227b1d4c616f7)
(k 7 11 0x49cff4751b2dc4cd0fa3a4e46dee5bcc41fead438ff93894c4d1d4c5ee475315b9b48d86d1fc919391387be497a362629da4ec91a2913fa941cc7f9791d40d0f0ff3694a7cc9d3a23a7f9b48abe43fe4e9796e8945913474ff08945adc526027fc9e361b489898c4e3a89295eeb5)))
(br 77
(k 6 11 0x2271b226f70bd5390b3fd2e7b89da2c18cbd8089d1132d2f63a9705851298a9b3b2f63af75bccc2032f439ee4a497c0489a3b33044a9b3b8ebdd6f03)
(k 7 12 0xd33b9993b39a06910fe5894e42ca7217154e8539ec5393a871624453a9f3e9171313e50e5b9ef3b1ec2769250a5a88c2d231303d8c6a742e868989d4ec3064a29b498aa3aa1112143494ecb666ff16e44c5b9ff335388c9fe2de773340e021131340d177b93315b2d2324ce3a2b4b796c4e16cd))))
(br 81
(br 102
(k 7 10 0x2321ecc12cc046087b13ac180a9c24c9d9c89d7c8a713d7ca75223e4858754ec650160a548591d818a499431a45418f8999018dd2458cce31c7d4e13d2971985cb5030b19ff39466be8b8c1a0c7d2a89)
(br 127
(k 6 9 0xf619d12a73148ec54a78bd5365f0147c53a2a27b6355460ce63e254c529b39246174b0ca152245f33d4a86924491a9a793e58a1228e995422845ec053624b3922a8fc048fc751333)
(br 142
(k 7 13 0x10b404ea5394f4ea54406e624ca7274f7b0a9ea10ca03f7ba171140c8547d2a11f1b97d1353d4289085cb50347d12d11ee51541449a2a52b29e94e8fa1657c9d40c4494d4ecb43a94e4eaf6662034501946e898197b4d1425ed3dee9b)
(k 7 11 0x11f08ba172d47d12d122e85848c2eaa45c8bc2e7212345d2f8d9ef491027e9554ec7c4bd298daf6029b0989ed423dd120f67ca847ba6233a26721336299cf7418d12848918a4489da3be61e14b53a3e999ee85ce53622468b14f718a7ba7c94c3d4a27a7ed7d172f44548950893225a262a1c9692d9992d7bc2c7c91f2f662629121363750a752313))))
(br 69
(br 102
(k 7 9 0x7fa252680c6c8092f51e3244d1d11260c667612256a248c91256a765a25444d4e891f2ad49ccc4e491449175684495b179284c52a56cee3a112648c9a2c7491c5e02f707ba944cc9ba6a263a26656ac4575334dc044dbde4703)
(br 82
(k 6 9 0x4895a47501919154a6271b18a2029b2328eac6763450b331195888988c3c8ea2623a809a676314ad88bdc47562449011a289b14ae44c80c75ef03)
(k 7 11 0xb153c6c4ed2a2a5a3332326898a274f94a8f95683e52a6895b337fa1c4a95a6884ea54ad3d831c447bcec7b8792c4f79da4d034489303ca24b149ccdfe24a8ebdd2d1dc225ef111a2568b51e4b144a4d0389a442c49893d8ea026b29c60a528ac4e36217130b14491d4b92325c27a253a44d833b044c753b2d99917277012662bb3b91c7436913137b8b14042c49d2ceafa263b330898ebde069b)))
(br 77
(br 75
(k 7 12 0x6b47c28b1d9d8a29012dcee46f70ff448ea45522455194192945519568575591ff458fa5466a52979fe9d95d8f98c9ea2a94a32bd8089698d4d2ce12a809a6bb3b25b290ea4e9eebd8eccc59cf747e3b03)
(br 123
(k 7 12 0x9894f8eccc3cb349c81135d5264763a2889c950199b044997a06398d253a910d20599dc042c8db1d44ad41b53a60899a744f512b58e836a74b55685ecf54945450927314893c5a92517a28c059a1229d2d6622468b8a4c8e629dc05825b)
(k 6 9 0x8713947513130f98f92380b34112a7097ad6631f23a97a273331a7498a3a6688abe489a3a66a256a9308e992892328eac41232333c059a202cd1012dac5824747ea6667252475239993d3b03)))
(k 7 11 0x182cd04c5134b18b13528a76699c334c533c0c3c962314b152880c746290a3163f3d2c5fe4b4c10898fc3d9a97050858a5d5a44c7522344b52a4a795a68a5d4a0b301224952061e4b6ad66bdc8191b274b53389ec551d16a1a52f1b7f897bfc226bf131621ec893e6270f40c2c55a6892d0ad9e9631b7fa5c15b3d44e2a22444a8494b4662f748844a9cad0da4491f7cc3d0315a44bdc44a327ca5d9a93))))))))
(br 129
(br 103
(br 69
(br 95
(k 7 12 0x12158c525fb01415292ab1124e53dee554449a3435bc744a52f4ec5ae522529d97a769190a3240491466164ed430cea1a84a3276b78ebd4474918d9460fab1284ce4cc8ed0d6eff0123214a4b28cd5501b589292b8ca656a1fe23a914e9656e41c7b99c9124e339ef1d1129f24a85a3a94c0542cd)
(br 90
(k 6 7 0x11949c4653aff0f7488894654b1d1195891246602cd1194054a485057f89714ab78eb4434642334a38ca0a3f43e92b44cf6224650111b80a845b946d11469ea263ad7)
(k 7 10 0x1acb637bf43793e95a9468a568d8fd4f622d70acca5116b88cccc62a324d602fd52850a1d272228db5d46c1232438fd7a9195287a91952c749d0f721deaa31192d947359062334751b354212e1ad2b93a9490bd58ab10cd276913fd062447715259688a53349cbfc8e9fe7aa440ba918e86d1751d52b451e40468a0c20e42f5629114749fc6c41cec20e328eccdaeb7)))
(br 81
(br 133
(k 7 10 0x62c852d4646096e16aa7c65433912a508b580b348c89d17e99346529687d264d11a21ee99344d6c1106b79c8d117e791234c9a2c180bd4a18bd2dca12fe66274f75a82f4f2a10f27bafe9e1224494341adda31d)
(br 141
(k 7 9 0x1254044469e9292948da2910b749d7e4be02cd17e304b728672ff16e50d252034f5093d26b255f89eafc9eadda31d08ca9eb13e8891127f8a79ae46c14c82c86b40cf49ea6b1926aa126a23a6b9ea256a304b716f1d48da2d7)
(k 7 11 0xff0d12de7282882b05ae4953d4e5ff1f1821017aaf4c14a8cd1eabd1ae7a99ac1509251f58b2714712560c05425f92f18e20d6f2924631c8760897a46d15bce497a4618e43cbd233c983017a91f465470b723e5b4188f9f4c735ce5fe3d4ff0d1828b57fc7c0f2b12d41ea991f4d1339673449ec135c8daf4b)))
(br 90
(k 6 8 0x58492c1d192428c89d8eb444064288a32202994663abf2029f93a4151d7b9075f8ff475a32b24e7f8f78e87b96d9a294ff475a212327334ff0d19ec757f1b)
(k 7 11 0x95c949914a4adfe4ae3ad11fe6b8ff35e4a1aca50914ae42ff242d768b140cd3de571d19b195087a98e4659aa14c8f721c43a749ca528ea45a2bd0c74cd4225c8da4446e3a6baa5a2b70a14c91d4ac42c6da223b1b07bc74ff2dcad3a0e66b0918da847d2659abf))))
(br 91
(br 69
(br 98
(k 7 10 0x254792c49190752e524a6164853d2b42b50748c94528f24ab4676af20e6088909d94c1d2220e20da2569132952c4c96882d249dcf64690848912a309194a95a2f51258282769a7b22444a945193a52b0652d7)
(br 107
(k 5 8 0x569ec9da248e8609c49529aad2668994a74b58a51fa87b0676294518cd4f6669da263b01)
(br 71
(br 133
(k 5 9 0xad2324a51952cec88a32ff20a9690f68bd426c914483de9aad1b4b5244ea1224da260b1d)
(k 7 12 0x911fe294918999b330cd91a3a224952b88ea450f1ea57949191294659aad2328ea52f5a39254651d2545283c9132547444e932923b1966ab666b107eac45892aa59d891a52b17a9290b51373391c659a4ec9dc8c9dd1c294cd9d937338ec044eccd0da08c3548bd64615b3b8880db4d56ca6260a541a7a25ecf3b27a89dae3af7))
(br 44
(k 7 12 0x5697e4da745492a24cf720a8ea530b0eb551627bd355a7b1ee42dfe232952528cab59a2b4246167ba6dea464f52b49b36c8c44cf5569334e93d13366ab4f55884d92acd8087aa029526c4ee46888f52fc9b94ab5ef0707aa56161ea955890b4cc99a5480a6d3ac11ea28d9a2fc3b0f742c6e42c7e83489291928ecccf723b0b4d88ec2c87946f515f1ee85c15299fa4492a3a94b368689)
(br 161
(k 7 11 0x94a167bbd4668a3275228913d58a16809ee09d89a3a912948ea52cd448ff192f5182af112cd1298590b44a0e9123a544a8a93061625d26244bf20dee3d451a44a512252c7512d11294cd3a4cd624451d1a32915294d34a5858c94a488a4244e52837b90b0de42c7e830f742d9abf28e859dd12514ff10b5790b48c7480a8e7ba16f50b13c99246d1d44b348ead)
(k 5 6 0x2550b1ea488f64ba4c388f5244cd568cd2452a9d))))))
(br 77
(br 104
(k 6 9 0x25c2551d8f9af230b5a689ec76470b048bd646f718e20cb59fa4c85a3a4051d4787ba17392171d509ae32464851c8e72f53fc94a0ad70954bc763e89)
(br 90
(k 7 11 0x6ba7458c644e89d64ab4495214651d4e891a3a9d2c63e29a8ec66164951d7ba848583bac4f723ecd0599eb5e468ec0492885a450128489c7c8fb5e9211f82cf5012171909d7f99b2513f8c89d92a7b1d2c91d35cda89)
(k 7 10 0x97c044eca44ea7e4a582112cd28c51a76471f23e245ea89a0a8e8f54765e2d2cd244a391bdc246021464b982b123a1cd9a60a263e0f544c7def4108ca852e41d3f3dd9a4f5190a18ea8c7bb346bb05624653d304cd448c90c12cc0413e46d744c142388b34daac753b33)))
(br 73
(k 7 12 0x25c4b96c509ec485fe66c2c106af8385799a48ab4bf28636192af33494a0a9db5c4ea84f7250a941c8923c59569013dd422242ca3ead23aa18d8569429719a46447cf63a8985ad46b8a3244af899138293f8e91907b579ef4d1298ca273f0f5106af94c1e761464bbd4af4051f0a32bc977a8a325c912bc4bc063a7fd0c5fc4e363d51d2d4af1fe8e8a323aa97ad3616d1)
(k 7 10 0x669ea247332471f6bb0448c7ab0444cf5a1bde4a2267fa84c59983d48fb5d1394b14949ea47dae8ea25a27b1124049cbfc6bca5820a1a246285f44ce5a2f5475ef1b12a4489517ea114a898e91d7f8891557fa3aa15a84289695f2941b14258a6ca50689475a30b))))
(br 95
(br 133
(k 7 11 0x7a9fe252ad1435694289669826f12e4058287060a84de11d44d34fa14b4d4c831d4b4d68868a02a5095b454b2914f3e96b119784f60264cdc8ebde369b1ee5a8ff15a53542cd4482d6ef1d3252f13726f5550d324756b1b4b8d11a33b1a34d1a2870f5346869952a4c2eef54b835a654a0d19490147532a53788ca64972b444c75fea3)
(br 127
(k 4 7 0xa198a970a4993214ead22748b28d8333)
(br 73
(k 7 11 0x11b18a3d51d4ba0e25d0726e660a166a248e9ea970f556a564dc1c345558d8c795a965219b212571d1121ad4a3d52f1b80cbc4765e4f5012aa9ea872927ad18d84ba031b137496363d525a1bdd4a22449d3b3331413242a5e3657c0459c9e9f63af7a6892ca5012329289b80c6e7e16a4589d3f98f251257bc44345ea1f4d1528f74b58e1b43e9a2a54e83ed042b68b2518ed157ca60f3b)
(k 7 10 0xb5ccc46e7e0fe8b83ca460a360ba8b83c049983eb2449e668b588284d6f53343d4d619ab4c95429b80cbc4d860a0e8b07ab050745a766623a4ea2c9b12147536a11ea25e3a6b808489ea8b6285a90745cedee9f))))
(br 99
(br 77
(k 6 8 0x24a99344265fe1ee471f10e3da0e304a514a93979251f46bb4646f712615ed791c04465013d58214b55465014c94946466c056a3d51d3fc4b66ea50ff3d67280b048ec8da30b)
(k 7 12 0x58890ccd8aff48c2b56247d33628c535c6b9ff1f919eca6982a18ff359324b529475a30b068b14d742c1eea9226939aeb195868bd4ff33616890991ee7d588f54958a3fc9b906af689ee9a3350f09743c99b5e3224af7688d1a6cec5a8c53d87bcec8792d1e1bc7d284d11fe1be4a68b147619caf26ef71426296a3dda34d35cac4396a2773768847c64d14cc2d4a44c2be52494837bcee0e93))
(br 77
(k 7 11 0x1332323627e999d880a527b9ec7b93e990ce8d9be46b11268f89099b238089313b3347d5a3fc24b33406767f8489ee467d58b248d8b14053e2433347dfe4cd1f19a8d947013de46b5068ca499ac5010b588bde7628cb5147290a335c04335624eccc3d92551c7c28d3228da24f91b37bde461254153a58c7dfec1)
(k 7 11 0x14a44901649820f70562a7c1ee9a1ec44cf6ad6488b628314ad46490b4676a526e879063d490ab59220a8b628c920c7b8834858b3b689ed5e932463fca39fe7b0a79acf7232471b5888dc8d6a27c92a36ff24a46c7b3e94b68c8d8a47d1114b3588f92534492c7c80d3cd74b3dc8c8ca660894396c6b0fa225327b8fbfd82a3))))))
(br 133
(br 81
(br 103
(br 142
(k 7 11 0x4042de324657f2d14e254a75b96a29d8f1f1123e94e5aa33112328087fa652abd1555b97a07b552f69e4dd432234f5f889266abc64bf0b52f6af4f6688953d19266bf7f8bd1ee5b9526f22c994da845f83dd32bd9c8991e4a6bdc4584e97c7ba6cb2b1132919febd99bd49b9ea5a8a56393711b9ba6ca194a4c5374dcb51f25250d1228672f55b855d372da644cc8c4a86948add7ad1)
(br 128
(k 7 12 0x11b18ea11371f040a9c998daf4918c1112b52bb358f8a10bf26662bd0b50ce2da9c995ecf636ff0a7102b523660d5d4246c4ab063e4a41f494a9d833912a29d368ca531b5eb345b94e2558229d8e0a73463ec114e68b1e722c49cc7d1718a25291272812657a2559b750593e97e790a75897e63a2c4e63e17a9911ea78c85e8bb358bb0696f5)
(br 156
(br 122
(k 7 10 0x2448d274a7a2c52e3e23e993589534468a8426b348b4188cdac7923c91a3e35a9ceac10a799c8fd5d4e1169694f50def2968adc4a5423dcfa284f74c8368c2348eac12461ce5e1ff4b0d3638f99d4e1377bca5a2bd)
(k 7 9 0x25a48b444b49a68b044c8fa2dda2bd08fa9e324645a96f3d44888b041d5362667a8caf52a18e9b0d71929b2150bfc5e89b8f84654f1f4492d47c8bb044a67a26632bd4a86097a63a6c19eae96c6542cd))
(br 72
(k 7 10 0x9b3463f4b15996ccc4d98a4b57e25d7b1b0c59089996bfc5e8f91a4bd4a85fca542cd23e8882dd3a1754f45d2c4582c9a52f4ecce521a329252bf96bd42f496afe924b58a2fc5ea5453b167a1f244cf59a314449361372d68adc96afc45d7e68af6621122f53331247110d15bcb5eb63)
(k 7 9 0x2dc688d14eaf44b4d2a5050cce429694b8cbfc4a8bd4b63217a5ac6542cd25a22ebf23245cb245ac4464994e839c5c873caf44a4a5458d196ade96174730a52657e5897b291322756214e9d5ec6666f5)))))
(br 91
(br 104
(k 7 10 0x14e44ce42265a87a949e9179697a9115e4548297b3d48891ca44b69b5917a20d0f3117a2265a919cc4c8095546c44c3e6211291c0452d2e521129196827b5391ca420492bd017d8a59468948f5421066d235134d9cbd44a9295291b22c4a9ed4e0af40af42f523314552611f9894d96a731725aabc142fd263485f906911429b2e8a1cb51f52ca5131d)
(br 83
(k 7 11 0x11f10160af47b8aaa3e47e63394d89ebdc509129d48c4c4c6969190648c893060246c9d4891548d4d2f4ceff09b3d95747d131d252989f2465622f49560957139a592987c7d12cd27294847652912367baa66229729143392367ba1f313d88310650a15124c43598a4645ec7ed62848389ce582f5)
(br 90
(k 5 7 0x183012fc5299a1651123a4e51d2cc7d368917a579455554d7f95518339898972263aa1)
(br 139
(k 7 10 0x8eac48f8b298c0480afc1371d2264dcc65a8fa248e91d15e8ec7c2259a8ecb6321129151d1f13648af662951193089d9889697a83112918984ea444dc544da5c898ea848f95e106892fe26c50c1142629134d968a9224f71130f9888eaab1b0da4a952a51438d9ee970254d2618ea2652f5)
(k 7 10 0x2fc1229d2627596a544b626c513a2fe262749b8ea842265a5e95719a529232d1827ca62bd4a8899132d2f58a0ca4497eff0952f5062457f1350984294c14c602295ea23b674c512304911824d92213199cb59a895f87ac8c7ab0531222579eb291eb054a8af0bf225231316248898d3cd29484a69e8344bd58a8b)))))
(br 99
(br 104
(k 6 9 0x43c96a444395e3ea5a263054b5222852d21d5b13060ce50143d0e4e50194bd415e7b539121cc892fc52abd271d)
(br 153
(k 7 10 0x8b23af7232448896284cbfd7e9306f8999a1d4997f8cd44c9b43a841d52a3054224c755f8914751214abf6283a9bd5b2d11d32a325687529d361ed7ebd01bd5a80ca47f8ad284a937c769a06f5497b1d4a66243d82f5)
(br 83
(k 7 12 0x8995e9328e47d317f9ec7fa2644d297a9bc899ea6691323b430c1378f72bd27459494729645983014750f9888917ab1c8c4892f7a99a8b2267abdc48cf6af17a534fa2f5eac19cde43fccd3d5313d912262f922523b187b2251644cf57b84c9ed5e1365e8fa7ace494c05835d)
(k 6 10 0x404f51829512658a845fa62899eac5089ca49ba1d8a0f6af3d4ea10f113d562ad11349a248ca02405360f74b57e52a4c1831f4b662754a8669dd192fc9b50896983311fe8ec051299))))
(br 73
(k 5 7 0x2365aa667fa5c7fa1e8d87b57a9c56891989318e93721f437a84766698d1e26f7)
(k 7 14 0x7bc4c998609f4eaff29692142994cc89a3ad10c552c5c4894af7968993044ca2ea5013532a58ebddea6f26a1a2af3fe5a9893187852cb4bd998669ea4d95e7f0fa15f473fd327511b7a95e7fb146894a4b59a2231d4d9fe89236579de6e0c13e9334f3fd2e2b44ca6a98bfc9aa63472631b0ff334f58d9821f4cda3ccc4d55f0f539133d4989eb0f1334c6274727a4dc264fb4f7a94298c75ee7b)))))
(br 73
(br 99
(br 104
(k 7 11 0x14d4e4f53fc3e55e52cec454c94e6267f9ea5b129234529eb4d2272d25a244a5224739fc755229b134756a6f07baa5ea3d51d23aa92d5362548725664bdd4a4e51d2a72d25a8ac14f757cdc998918a9214548a9b6ba0b53e9d501a68224ba3e55e4a53b52a444ed4ac996850cf73f2d49da263abf)
(br 153
(k 7 9 0x2c4a50ea4cbfc335427a9843fcf554a34668a57a9312847d1eeb54dcdc8e99a58dea7f89120e5b92d4214e29a458a97119669051ee44d353b232877ac3c2647bca494a252223a891ea7d6484d94c4d9fe7b41ea63fccd2f48ccec14ac994bd4c2bf)
(br 90
(k 6 10 0x4b29c7ca44c911d5fa243357a4d9152c4fa2274d4743fd13a6a3a4d5455359a6744c64414fa5e8c94648966897294898ec0441483974448fcfa3fc21c4d7a132a52328966890a947ba2666a263aa1)
(k 7 11 0x10e94a943d4952247d58afc449ea17e7b5794ac514a19c33c4d1225c24626895fa84808a92f6620a55fcc43fd6257c06ba991ee4591d262cd17af5b193617ec5404cd4749cbd55e3dc8b8994521e22444ce6c66714a23f4550e529cabc4bd4394a0a1b497224cd9ca2c7aa863d65ef7bc8879139f889b199c43e727c94aaf112a691394a0a8b13f7abdebaa7))))
(br 95
(br 87
(k 6 10 0x973dc4752156a3246c8dc1c8e121a1ab4f57ba643de56a391b3dd0fa18c511e7ea720e286539ec90c1e7e41d378d8c9107296872d4549dc85eed11454649fac7218388ea42d1a18ad34636b5)
(br 123
(k 6 9 0x16c5ead49ea621f4a14c6269105351268cc56a9b0d19d84b87d3f92b314ca949894325296c1d313694a4dd3b11b43d33434cd2ef523a1ac7d9e9297a8c90955293389a36992ba99ca662cd)
(br 75
(k 6 11 0x66a84b1252ad23a7aaba2327aa636b50e1e2c636990cd3d67e8d9fea716e474b2b353b11966a1e7e4c53b08ccf59a873fe36b50bd669ea5a4b71eb079d82f67acd3d50e5bc5a6c680cbdff33)
(k 7 11 0x2624c94ecd0d18d93721c68c1c43b36660b24c91383ccc266622663b1b5a9fc5762620e7f1b5ea44d223d4913fe36878988ff8aa1c388dab712307998a7048a84b7ae88953cfc9f8b7988a744ccd9a2927ca448290ea119a1dcfa6d09dcfd9a7f91d0ea4ccc4569233389a256a8b))))
(k 7 11 0x1429715a9115acd21e7f90e6695e3fc2c67f5d1f2336675510e57887489655a3d456abd8a8b0f5878c92626d3e48fa259aa719a4da023e49750911465211531520af90ff54a5c4399a6d5684ed627ba0b1d2628e9171323298b3512b50ff4756a26e914584c56a277314552d48c4c96bd5ee16c56c8441a4496a430723b1512989be55ed1)))
(br 99
(br 153
(k 7 12 0xc914a3e96a972fc52923295322a464adda32d1928e8a70eab533eaa4650108d8997ed1358b53451e202a53e8a5234b7d353b16f2d98a141f66219f1d8c8a71ee7d5685fc745b96b3180af49ca02569296488733e6e0d6a715a7d4b8a55fbd42b45ae6e43438ad4e47319a972ce97a0f23043b4afcae2247511d448ead15b83e9236890d9ea1)
(k 7 10 0x264a720298ad45bb4433d4e5a8b76896c5b867d8c3dcfd4e3342a7313aadd6a9714a525014c56e23a751ff0117b314c8a49f48ea0a66c7c7b94b8f9635ecc54e0ea33532570669ef313aadd6a4e54d29a9c88996cc433e72a6c75a32314953450cfd164fcb522d7e13f5393253448ceb3f29a30673576895c56a1cb62763465a264d129e52ad0893054e304752256a2dda339098a5b073e4ea44b269713))
(br 103
(br 153
(k 7 10 0x20c9108ca2cd15bc745f889116953456f2d1065f895117313456e85052cad820f795ca44bc647b92f1d58bd48c8a77a84ba9e62275a23043fac4fabd04baf4b78e8b107ba457a7d1825f96e7bb448613a4b916b112ebd2dd06a1)
(k 7 10 0x8da9c539ee2452ebd1a23463a33497808f519a8b19aa734522b702c5ea68a3d6e16e752452e1a31d182304cd5087f5ec045e9a2918d85ecad1d345ef230b1539315b8a1262a717a7d4b8c11eab111668addee83))
(br 91
(br 153
(k 7 13 0x98aaa9711db389daa8c112e5fa76628b27a8cad44756ad11ee1d4475314a91d56a7448a24de232aa8c998a5448d9aad2251668cb47b8a7aaa274a527ac1a4c04358c998a543591d4794912b3b98a25164048ea7a895a8ff44c60cc5a2851015a85fcc4f7262c168af47b8e6609022628ebdc21d3a3aaf56a3dda2a1)
(br 90
(k 7 10 0x46c44b34474a5cc444b3636578af1b450af52f631125e82267731458a1142b15793d0db317ba0ca29111dc5923657b467a284d12b457c769a3dc68abe0a1a3394749fa37015ec8caa9194c6768888b20d57121aa8759cd2d5e475ef13)
(k 7 11 0x142335eb1b2bc252f5a48832466289bdc609221ea916684acf4ad3d4245eb317ba9c404892b68a14b012b6421bccd489554c5062222bef298d3c809ea44448bd6ce27f01058c1522f54787b94af598d764623a486aa4747cd548f4c6bb3f12247a62f789a2c3d5ee808246ad9088f94323489d55ed1)))
(k 7 12 0x2d4fa45cfc29ca59f4f6af0429eb31b1bdc5788ea848ecc5ef13097528914756a34443ad4205825a88919233b447d52d250a4c4d19689d25cf710112f199a9feb55e8c905893b595363af77a88ebdc438f622c7bb44ba5290d4333))))))
(br 81
(br 141
(br 103
(br 107
(br 136
(k 5 8 0x9ea24952849eac4a487d8c84492a8b29e459f67ac1045cf4fa5087ecf512b51123f69e29e7ac5)
(k 7 12 0x3444d9a2a10b12de7aa6a2e14f4d91a3a8f818e9f4d081a6c5c2e96f2907f2064a1627d16481a6c8c4849b965622256f1d50c04689354492f5b98a30499a2e52448cbd1d68ade5a344b54dc345825a96c2d6b2974a63efd1126098a27a9aa5e3e1310f33da79372316a9742829d363e98a44d2cb618c54ad265224968b59ac642658258a6d42ff))
(br 142
(k 6 10 0x26c88afc329119e9364457e1327fcc57a951314f5fe88a244d844a9cb50b2995f89b244995ec044496e808915eb4417f317f8b70b28926e5ba6ca68599bafc5f9374daf602a1)
(br 127
(k 7 11 0x4649b27a66a243356e5ea5444a322f4b74da8447d124a889465426709eac5124952d2f54226cbd4a89e8d2652258a1254b5355086962d253d0c5a48593e6ca9ed557e912629c89310e2daf67a304bf314988a19caf69b01)
(k 7 12 0x16e5ebe4136aaadc68af522fd17e2924a8b2c114e4ca5229e461024cd362ebd4dc04808508a168af488894a92a745cd17e8d180b144c48ab45257c9558888ba235527a8b9f3637e9174a602bf48c9c988a4a24951124aa7dfa14d5e9f4b517a3488e2d8694985e9643e9a4a1aca9c45a4a2d66f0954297ab717a9353ca453d4e26ca75e9432329a137394a57a204378bd2fd034d50c5e02cd))))
(br 107
(br 91
(k 7 12 0x2d512ff0a0a9b378bc051512a4491668ca4202895a82548994b15a22c448e9301252c5202252657aa262f5b1124d89b13645a250a4bd1934489162448892c9a29b50ccc4bc809017a8fd4b5113d513179b8ff1ea57c06466b08922a44c056a688b57fa220912358a44b46531f1824a489306024a4ff1fe94bd69645452d0ec11fe7b2d89ea25114a47ac5e1e07ba6a52a127b112025367a94bd646a7)
(br 127
(k 6 9 0x23e80a2491ac42c5ea2644e91252e62878f852d133108926d434929b198a92509998a72f51423343c8b66d7ad3602c1056c5c608873c9f42ca9e9214da09f5174486b29d52c5)
(k 7 12 0x40511102404f7a68c14c853563010f5539014b9eec1141454fa26ef74594ec543cbc29e0243c4467a929a2445eaf704cbd52a29e9213337ae8af3d5a30160853c443b94da78a77a8f568c058a4445a8990fa4cac5ea0d74f57c053f232024a42947a93f23589292955f0166843ca5152927ac0582112f5091948f244a949190a44ac43d66a5294f4562287149809ea2935b88a7d8b17)))
(br 91
(br 142
(k 7 11 0x4a43c9025e8b3011ee0f26b166029b0b25e84a53d54cc5eaa727a949ee2f4a1ca4798088b97a691eb29252a998a545292a405262a44da549153b44689ea1174aa147bcb49e9ee4bbd66227aff405111a2f5a1a242fc897f936225252268bcc5ee1e4898085497b313462a2749b0ca3b9126129cd10933d91250cd14bbd652a1)
(br 128
(br 127
(k 5 9 0x4c44ba466b3145e8bda6a841669a5eafc53d3653d7e8b112b50bd31859334bd5f923304b6a7)
(k 7 10 0x10abf2249e9fa22ca7a69499184e964959481653b4913a2769aa18b89d1acb529d7a9b1298f881358c148cb21ac594c57e48c4eb054e182bd17b2345d294a85249542927312531f44b344594e29497225a229ca68c15eb465e184575368b0bd53d2f35b444da9ea791809a2ca6c8929e6349089a68952f66212a5fa1ca62ef5))
(k 7 11 0x23e4a94214f4962bfc9ea924f622f511f14e62c8dfa13a9b47cf77ccc43d48fcc5fa8885398b317f866a9df355131448f71ea89688cd23244925345f31f3dd2a3e4295fe45d117aa258a9f1ee669293e626296890df2f050a242db054f117a84494391a9c44943331425a94b53c7dff3923e18b4d0a1314f21f2c50f6a1225272989823ec153a548fa259a27aa713d53c8c98c5deb0f)))
(br 127
(k 7 10 0x2b44ca5d31224b4a6213f318b8bd3d54953ccc938a12b62e449194991d2b54f151261ed5a22e894fb142949930445d4a4e9337935949149204bd0be3d966674d50949505256289d0594ed34bd224359261b49d7a97a4da666301)
(k 7 10 0x45493c0426662f74448a88519abd17a4cbd6023e4f5628cd474f527a94a2b2714f13097132a58e8a14c59a7a8d15254193c05272f0a12b51d8a8a49eaad1431d7b8a1304204d6a50a6bd53252cc60226315052a26622f44cbd4d7011ea344f529662f714a7ab153f17)))))
(br 91
(br 77
(k 6 8 0x274b12528a9ac4a672aba9c1beae1fe91ce6971f182449622fcc13e45fa2437a853b330f9b5a46494aba3f3123ef52863af7)
(br 69
(k 6 9 0xa18c5579eb0f096a262a588af1ac57d1d8a4e4d708948c449ea52f553d2c8797e3148920c48afe923146b93a8996ccc112a54a8f92d729688af4458a48deaf7)
(br 61
(k 7 11 0xa143c7bafc6b8a1a3a3f4b05ea0d424a4ff5fccc244a14e8f57b8913d58a6f19a139a599a6708750c3cd74e866d1c439ea66ce428489abb5c2557a21d427ac3d822473921deea7147a5a1e4b6ae10e7ad2c439830f8f848c1533498439aec1538f94144a6724155f20b1f6b87ca0a79142c12be8f4b20b33628bd29a43be42fd2287ca5eed1)
(k 6 8 0xf57b9bc6894a7ac8c629a218a7aa0eaa314d11a2a5112cda3860bd44e98aaf12a44b367210a215a2c525a890b544a75af4b))))
(br 107
(k 7 11 0x7ba7c9348c47d2d12c7e9f5822c4919f2af18262a0a274b13162e2c4c547e465b4f808998a1d8a2628fa1d825b7fd2c4555e22a94a66a143856a5ec518a9f25862c5cff31882a5ec549a2c918af58895224d110fa0aba6888fa647d29c4eb46972311514244c7e96ff6087c85b939117b8f9a5d1ca5bfc494a7a5c8ca38f791b458a7b)
(br 99
(k 6 8 0xa718a7ba2c8708eafc31489879153e4895fd1d169323e538c54552d18cd61273311d50844a855b1545844c7c56c5536ff)
(k 7 12 0xa199a8eff0c699818ccf337f80fa853d517334fa743e53e111449f488a451651c3e86922666a3bfcf6c50c64cdfe2bcc1495310a144983333da9c968ee53848d1c7706d45448a1ef90a4d355b3e92289a3a9d169312252942242f93ea622853114dab97aa4a3a88890a62591bdf27d3d91d1f2445167d1f2c54fa2ef7)))))
(br 99
(k 7 11 0x1267a91aff096afc7c96d3349ca43e55e6085bcfca5125999394fcb6f94983fd0eb51eab71fe7ac745a8b51fa8ea5ad15bb25131f13f05a952d12dc75269196e0d12dc75ff1517e23d0e9183e5a339474459a28ec8d6ef7)
(br 95
(k 7 11 0xa1588b74454eb50b5438b55ba7445e6645e3a7f0f50f5839f4a1588b72862a0fb115388cc1cf52767a9f41928ea756f3109f83a86668b067296a7455fe8babc8ea2e22e0d2b724e771d98917444226d249a2e5bc7542f7)
(k 7 11 0x23e6f1eaaa9114c54e8a86b29caaa6329456362753b1123253a8599a2c4596a116b124e522b4d12862a52c5095ab53463eaf1f2117291f2948f28f0af3ca5227ea5c953d7cc7ca1568c113aa6be441ced17046d9ca6d6d1661c915a697239c88b0e2cd0f517b3d37a744c4b4a221a6635d44ad63af7))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [106, 120] [] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
