import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4`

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
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR119 : Nat := 0x2000000000000000000000000800000000000000000000000000000
def rootB119 : Nat := 0x7ff500000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([106, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 107
(br 120
(br 100
(br 101
(br 130
(br 90
(k 6 11 0x1861fe470f2bc2255f470690d2c34e90f4483fa74af9192ec50c30ff2387a4f010989829b818b757891aad2f1f12b9389781b3c4ad5623b2b67845d0c45a7586f7)
(k 8 13 0x424992cc3dccf4a881a7d8ab9087c263e207096293b286425272f7bab44a884a556228e878feb13dd5ac109f48d62247013dd0a3dd5a1569720691a7d8aaf16680855bdcfd4291f11f1f32b0fb3b55bdc4293d8488592ac52a12f2b47c2164a4f612b10975594d49bdd5a07d4a92eab1564fabc0fa7f4f87942526b11164992325f094bab58ad327627c69aae3a87894a032113e7f43e466789f1264f8d340d0f3d90367ae481add1612e7d1ee3993169a241f48ea25564053eaf10344adc7ba462ca3e15649bdd1f8eab44f8971ed2353e421ee1eb94c869a1e5bcc42bcfe1ee1f23304cf9282c4ad36a1e9324e7b8b787d0c5b89aa72b967c0e1213e7f25691c3d0310fa1bdd869d))
(br 98
(k 8 14 0x40c4baacb1055bf6364ce1281aa449d3b698ad27cab13efb13eaf186a6ad51224c5aa1c43a769f0a9a0a125aaad2e12681aa45893b50dee50e3681ad59f110b72ace627e061629f27622636ab69bfc09f21ccf4ec36662a47fac49f8d91b40446d6b0d4b88dac521404489f618d6b0d5792524b014442b64b0d69824a913dabc57a7c9996a978187f0b54a863589868f25e1f2304f9f6427b82aca9494fb3ec85a60af266978fcf4578549573d69c96124bd1f48c569a61267513e37ceccf54cce1a13d3ca127baacaf1235592661aa61ef9)
(br 122
(k 7 13 0x599821666b5496a4cca6a830f035c6e7ab5918979ae3b011864ec8da1f3d2068dca56644443cce21c7f0ce3f87f80a668f8dc8d6a0ff0d13647c3cff23687c45824ad1b4752911a1fc86a449ec3cfa13651d1eab5ac8d5eb110f4991b2d50f559036192f1621f5565acec55c6e22f70f740d33609231627bc444cd032551640c8f7bc756acf)
(br 90
(k 8 11 0x33c1f5630f0fb01087999612373d21e021827f08f55abd6249d0307f32c6d9f0d2422361f5830d588b121b1b40d9e19e9dc6ca6c9def11059cf6024f4956796212acf8190333dfaff0ab1325bccd3a2749da9e97855c6e7a6b80855a548d95f0d157010ab87a0289588b3166c37b88b42484ccc8093a4a9630325e11eb91f67a404894bc32aaf3d3588f588890658695355dff3d4ac6c3185861b3347bdd9f1d)
(k 8 12 0x1315345896e654944cc81a66b73283fac64acf133478fb0c15851e5ccce6a26ca5a1e0feb199a3c87a667992c8c4e867926fb585623dc81a66cf13a6987d60ac4ee2a4971569d0b37bc4434d622adeef9163231824591b7d860d5c11761549826599b3e7a2747c83f9f582b12462c666cf4da5458869ac49d956f7428932c449bdc4ba469d4a84e9a6b11ee7ca46750931d5ee305624ea561a34c43c43cce469d24640d332470f0fa3fe127f609471fe4fb041fd2ab30fe99c8da6b192ab434d264e82acd6858081f64aa907dc75528521a1f71d5ca759efd)))))
(br 105
(br 126
(k 8 12 0x66cf44be22f51373314b171125594a1872b22ecd568ab2e49f99aad20a8ba963e931128691345c92c75055688724c7cb0d1f5ca748f8c111e930a588a3e14b1189aae8e27b2b44d3361861c4446e22f50f5416567da4e5e495331831f8ba9c2ccb96688514b42accc18bc0423d5a222c34bd4e226c355889ab4af0ad899258da3eab3d84fa2eaf0ffa0a2eab448ad2aca72268fc143d97255bfd2e44d2112b90a3f050674995f1718612d1b3ec7b22eee28f21b0a3f1152810b3d88cac2962224aab4289f57c4c99c5df2c5)
(br 86
(br 130
(k 7 11 0x14e2ad3a49c744b86f4d84b94d5755926b11219d818325a3cac92ceeae3dd1e9f0899c892cfd494e65212d919fc4ae226d9e9237bb0c48e7a127391271194927126c34258a2432748dee52d3d8f8629634727625b47919fc931829fa471f929ec8489fa389713a9b8f85251e4852e7b27cc37b852c8b36bd54e45c4b8b6424da90cad272f)
(k 8 12 0x1ea92c0c29e7a8f85b26e670d23e6291f23655b165a4cc5993655ac41ed3e55b1459956162c148d371f9291f7abfc628fb4852947e4a0ee49cce1b1712f4a59a156972948b11352c9481926cd5387b2144b8f63ee5e4ce369513391c953a24c97a0649a7695294584da1bd2a8512627f032c84ec7e1a4ed17274854ac956213e3d92644d56953d44b87a9273b86cbdef1d0938f91324b210ea92cf54e12d2133d36c4c3a8c33ed6d4493d3e822e5a8952c858a2126d10b1d0ea45d4a62c342429b3c8b32424ac4fceeae9fa6c52a4cfe42c95624744594d4ee1aa514a1f67d4267a4265ac515d9dbd5ef11))
(br 96
(k 7 10 0x21e6725097ccd0ef916299a3f170b1206a79191f8ba5426d621373b45e3e7ba94425625388fa6ca74e89513e3d9254d9ef0d52c147b845d129f11f8291f8ba6d621174d913013dc2253e47d36b15988ba0a9f2470353b3424b23246a980882c8c9dc45ee30c36cbd110958691110f0d3e8a6a7a491d4da46c368fe9f66c8d4ef5)
(k 8 13 0x7b99a126f70f71f82ae4f5066bd54e48cab3d905274819eaa7528f529d661057aa9c414cd3d6470124684923828579f313157099e855c2452c1656c547c942c50a94891c061a202b32bc2bd32a713e5c91225c44a7e02b1668a71562ac998fe9914f52c36cf53266a9e46264ab7fc05ea2bcf51eb0125a7abfc3d60227c92aadfe8ba158b1b07b2ba8ec7cf7090a6e3e94c94498fa1f630c8b449edef0d528a92949196655a5e82c7c8288f48c3ac6e7aa70ab9dbddea12d438f74faa4af0fa928fb1f4c3a69093ecc39eac425eae1ef354b53d36aac4255257923256919b54e29c95916a56184295357186849b5568f045b0d4a24c868da3ea7c975884f6772542448676fb5784b87d42d5c4f4fa44c846d559ed8b11))))
(br 97
(br 123
(k 7 10 0x5ac750525b0d11622d6af503dc354a7a855cf52d5358a3d455cf42267a485274be1a7aa656b1125a7a90d4b5f23ecab3d52f8e83dc8e0a08b52a0a7ab1c4f50e55916b588ab421b03828295113590f3dc8deac1)
(br 99
(k 7 11 0x2b497bd42254a445ea4950524a82c0c88a0af556ca441482d250392849a228f14ac18690f444c17a88520688c340f6a74683cc451e42c950525640e5299bd55ab114a414794bcb54c9052d4f5609fb01)
(k 8 12 0xad21a3e5fa9d2d42ae22c514e49c143d882cf482a22c5958609fb497d90d3e4a50f94dab44854a22e9d7cbf48ba1a163177ab06667f056c149fc458a1177e95a3e50a4fd262b455cfe22c58983e5fa56c4c3e5fa20262bf62e25f1786d242e53a304809132f52842a755a62cb44bdfe4bcc18bbd6668b15a3f6661faf9628ad15ac51167d8c595882bf5361164a65705266f956a75262b43055a5acf411e45cad239eb162244426d6253c8c1fd830111d48d52058aa4ce9b1631760ccdeb0f0a57e9235689910e4eab65280810ea756ca501608496524a58a80bf45684da95fa9d04da9d5a24aad3d66680b04ce07dc9652ad0ad94a02fd04e92553ab65280b04f64451d092a755a7a88962ca491c0443486ad48921ac14dccd6f03)))
(br 125
(br 73
(k 7 10 0x3de2252c34c51f2ad14a4cd0367bf4928cf3e50343d6e206879ee7b11d23a92cee66f95687b18aa5206cf7ea7433dfa589333dd173e55a3e43e4b70f19f035bb34669fa5693d2b49fb16220b14851388b148091762bf512494fd18a435ef11528cd2b45bb15f2af)
(k 8 15 0xfe63ac4cf097a6e1ac121eb710116ec533e2efd04eaacb762880a6d9a56c44c04cf7ea146093623b332ae1e638ab7b8679ee830cf868b733e3b330b72158a7bc4d173b0b59e8ab628fd314b567822c559cd6b3d2c45a93d7e827aa939a54b586b3c548a1b3d16c58d82ae7aa708b55b161e2ac899627eca58e0ab9ead455ab42ae7ac513e67a5e4591b55c35ef1125262a02938cd8d9ee2363db1501062c8e22f74f92911b91c04c55b82256ab10e6358a50d6b591c0491a225b9177eb149190d246c588bdd56af04e9ec7bc453e3143d86696b3144c756e0cd539ec6299ab70c12756e2c6521825bc35250a74cd6ecd80a6e462223f51d33512a72dc2dcc57e88dc34fd888b513a5a89d262896689d2252ab78ea2d9f03))
(br 129
(br 77
(k 7 11 0xff2461ea92ac5fe6723a434254cd4e9632591adc3f4ad4991b1ea1fc9d29e4a7b918ad0f6a5a9c3064ab17f9494c4246cd53891a553a49c94f55bca43060a14b3dc964614b7ac6cfd149828c158c95fe0fd60bfca5c147a866a969d0ceb192c8d6f1f2765b829d253db04539254756b1b09fa9d9a4fd255aade4701)
(br 69
(k 7 11 0x8e98215e89b151d7e8c5889ec1eab315a8099c7b4982df05629ed3f3b07a95b2953bfc88a3a3f47ec447e9671d3384ebf47ea9cb33d8fd4451d0c594cac1fa62ca6966521a485fa4a59a25cb32d63a898db3c2b53a448898e905628669fa5aa26020ee950f6c512a62a24334f6167258eab47ebd652494f518a7aca5054442544e912cd9dc759eb7)
(k 8 11 0x82adcfd44420afd57a242bd6ef50f78ea52ad1fa33d6e274cd4c84cadd12132b77a8af25c5b1ee7b56cec5794e415114285797267c75320b7475687ea234733cf72b066ca59e19a7aa9e4626224a93568ad264b77aca4475eb010fda79252dd9a23afd4456acf9d8f733c7b8fd5790d3f58233cf74a59a6521a829017e8a714ec1202fd66a24495295b8cd7e92720b1f404f760bd4414cd498c71258fb056248deead3d93b0f5808cd7bc8c2b4f594bfc2256a16192a62949945396a8966b3e36b3)))
(br 89
(br 141
(k 8 13 0x2d49d96f0d16af509ead5fa7a99aff1fe2dd1101ed0f0f7ac8c265eaff9e8fd33427a914c96e52dfa0f6fd66bd652a71255691147e1a4948547d9a0a79187d888857fcf466ca5eab122e26c90abd4a7e89ebfc1ad0b1d5a842bfc3594f3d16e91a2e9b246214b57f8858ba259a2dc52c92cfd4f2345c264972d67a29c8b25d9aff7ac048891d3d48ead5562b4b50b580b3414eab1ee1ef591bdc42895868857e911222fd11d909ee3fc2aeae7fc767a855a848c9445a54fd20284a468b88b7fa159acf)
(k 7 11 0x1572743c3d622f719c435052027ba1ef5608af1eaf7888c743e4a7b21e8099e7b8ad5587f2c4539ecab2d814f053db04415627bab6974306099af553adc578af499ee3dd6208b5b888a9d8295182b514e4985ba4d161fa935784fb34b57b9967a435052d46696a2d60ac119a45adc45c55ad63efd4488b96c7b0af2d95743e529312eb12125abdd5b13))
(br 85
(br 141
(k 8 13 0x809ee858e93d3de229712e215621f5eeaf0578085762a3e4454e1ea9758888b148ead49ebf490a2d9e2b4c51fa5a95a25d8b2118a4499e1eb0129c7fb14cf4ba54474f54b95eb131d0c2d622948a707aa9e7aff629173fe0243c5698a7ac45ee3f40f74d595fe8ea144f56b11679cc2948f962b5868a77e85288b44abc84a5c4f4ad4b8b144ad58a16ab129c5293b5abde3a16aa747c5a94ec57fc4c929ea1f4868fa7aa3d6a23ab516af55381f4ad58bd6524947a9ac43cfb5b15e29f11358630b186a3eb6b512e25deaa76291d01f6233d5ac359e0a72da7442a5cb51623149ea3ab535abc3986b2c55e29d2e4743594f3d5abd60211e31ad49e85acf63a29cb57ac3def23)
(k 8 12 0x9731c8fc3c474f587bdc4152e25c9d8798f431ea8f90110f2d56262a3d5e1eca72c58f250b5878cf19e3dcfc5891d3d54e62c3d2e41411f0f3e88f5aac44787b0a958a3cfa1628f5ab155e15a50d2aa7092d0d5ab1638ad31421f413ebd4505ea0fa8ea3e7ab57bc445a93a2d4808b544a745a844ad53ac557adc14e7bab58e20a9d112c513a62c955e2bc539ee63853a12970fa44abd8a2bc8e88f9ebdd6b110894e8a0a5c57a2e2bd6a8962bf4929ee5a8a763896d0488c252ead2d9110b74e94a24d5b2927a09387a256e24d5a24d1714e4993f49eb6f97e856d1c42a133f88b142b4b525ac588bdd1713))
(k 0 0 0x0))))))))
(br 103
(br 102
(br 93
(k 8 12 0x24d330d4249a8a3304b73292af91499a9f28688b305fa7ac5c226924767a28428d431d929eaff126588934c8632127cccd832b24a18319435f24ac848b796cce3a294a124d2d8bbec46582465fa2648c9333508c9f66ab1928f5232c10f54ca66fd23e9da562c4997a95f256f78cc9652304fd2863d67e95c960a2128d1a4b128c4aa642c4ca3892a1f7314f45a9f74344adc44845a2532fd8ec0c5894a9da5a40542125294d250d344b86f81943357f859c943f512a52027ea54849fa770df0314a256ff4266a1be4aa19492d0fb5b9fa770a7a24df031322247b51a863b1b)
(br 125
(k 6 10 0x858e9fa4c88ebf526b913214251e071d45ad44b892a8536b114e26d4a589194cdf2c108eccd161260fdb3cec13e674745c7606b7)
(br 129
(k 8 13 0x1fb0504fc748e93f057eae44751e47636b50b64a66614aa77eb040fd9f8f5a1ddc2254a4cd94629ea4aa36528293b8eadc7e97222d6e9326a9e8b116e46212379ed238e929465090f64a51d48e36a712594a0a4ee3a8b5b82254b29414235722d54f44c75fab30836090982860a0b274584c6127a913050b18c85896e3f2912d0b133b04588f59496e4b23a594d1099ea3252cb73527a44c745891a494a58c89e94a409634b328a531513290892642d54a58c053da7c8e36a3)
(k 7 10 0x22499062ca45b7fb0416e6a52c62962970896296e531f044cd51d5a9092470d14d9c91d4f6130120248c29e465b86a25628523a23291c9562292629368ccd61226a4cb048ead48e85b4666ab17fa8425a26c9296e0b4b518a3294b10fd9a9025896c2464a4a8406768b5290d424ff519a48ea127fa844e4b9225099a8ff1174488984cd5624353914eb906f4deaf098ea1636b3))))
(br 90
(br 136
(br 129
(k 8 11 0xcb95c1493a32fd093a2d3e28d862ecc158c34132894a946435631d24a28725a691b17244c9d197e9258ed949a83b98a2a4cb4d29e8c9f64a49d3f1073b86823e770d495198ebdc7d94f8da4618b1b48cd216645cec2169eabc6d2b4f8851f49513eb90a728cea892369fa3248d3f4a8bb2cc8b5c8510a38da7f4344a663a4ac5199723619094fcc32862269ea305b478a7c6d46cb04796f3f4251b44aed633d)
(k 8 13 0x115aebdc448fd329eb272c69382ed62837bcec58d3f5d89fa2c27e8f55aed872b21a32cce32d829f8c324a28e7aab7bc8c25f3d418a19a49ecbd162c41628f61cad2f5d8bb2868309f97b0c5853d8a93d8ec8deefb22a4ddfa27d2f868bb32cab9e8485fa9e9a51d10e4f52a2c4c6cb12a7b962bb12a25d62aba191d0b14767f3d27a8690d4f63a58b2e464548aa548e88986c844766e9abdc8e895156853493e11643ae49510e33a25333d5984de9aa4c544bc89292696292f8cbf49bc741d53532939065accdd624e56314a3ed3c32d665e53ca7a263b0d0811529f2c4fa314952927d1fa893fc429634f21a6291f1fb772c4fa4ad64d20fa2c48936b16121f4952ae898ecf5471b))
(br 130
(k 7 11 0x30c25e9c8896088f2dbd696a30f53dd465baac5d8b1305872b1159784bae45da263e51d159386918233a24274975cc9e46187273dcbb95b2c2dca391844a8e3e23cb747527458b1204479062c4ee8eadc2256f1f5d909186c195844a12832128f25c2052e293352133d13a4bcc5131f09ed658223d3b2304ec7484ac51e2351d4bcad9703)
(br 142
(br 101
(k 8 12 0x1270fb146fd99857e7b2b054974549bf073381a2c7f8fd998fd9385d89e9925444932a32c6069d0b19592711f2b818143593a932a30a95d91eb199c2440532425019784f5129727aa909dd3d2f809572245d9967a993593d0ff9eae49ea245989755854a2d6e69176448abc0cff9ea652a4249e93d468eaa90ca9a9fe5da648093d7fa25462ac3195781a3ca7a7a509121533d27a8947a8d631b2569da66256a14644ee0289276999a8fb40c8198c81aec998b92a4752c42f8969981a3e8e4ac5098c53d3d8da56bb14651e061524b99a3eb2f7)
(k 8 13 0x4a9ef031431fe73abaac5287f9a67a295eeb312a7b8bb40d522acc340c8492a54aed620de50aec3de76ab0b15dc0e368f1f65d88f819031eabb4a847906bb588fb11f03256bb7b845b0c20d42bb97853dee4a9ff03162918e6ab04b9ac37a2e06bb24240e7a7bace3699059c0676116b92368981881a65ea30cbb978fb1569dc6c22d33034abf47d850ccd7609fac49541aec54912264449592a67a694aa2e06b70f523f095da4605f419ee84aee0616e2d93d23d56a914a89272328bb23cb12667a4c5434f49ea865f44c0c3a854a1275264ca44a8636a3))
(br 154
(k 7 10 0x10320699206c11ee4c82c61a8555c6c52e0286a06a32368089728d2725e565631b868c31869909e9ad2e51a341f546b181b2c4ad863f66623e990c33bbf5764bcb18d858a2484a851f51c5c5997622519425962ec5db2ca3a98b332c8f88b8193965a545da36425198188946596a3468cb14281840c8d96a3618ab1060fb0347a36bb1762251928636a307d23709518835db2d62ff)
(k 8 12 0x1527ac0c658cb3593f279470d10d9d9eb170c390a7a45c98c6c1073181c65fa7abfc48d2f8a851c8c46d472f868773d5fa24b030b328cab7ac54819470d11b8691b4cc8ccedfa7a88abd5471711945925465460a992d94c390bfe9aa5028e370108f659470392865c0dea30cab10a46d427aa8c8d946cb8a8cb08f65c6c8198655881c6d4611e7f15920a32329eaa365d361a2370d3d47d8bb46c5dcee1a28cbb7ad362e232f514665a373d10365956206cb46d4626632e76832768f5dc95feb1)))))
(br 98
(br 81
(k 8 14 0x897aa527ca2c969117ba9607d30deb4b3dd57231292c432be62a224f582858987278888a93d84be666182b1415114948287f23e4ec34ce46cb0893d652495098290924a84c143291311939294451607b9492542484a4a5b82c7c418c135c8e961a51111288a7cc32468d07961911494fa49535434f525288cf612b165c0c8490944891c0c21b17ac9a54a29315494acc344369b173fc448894f61335589012134f2128914e29dfe0b235c0e133d044d2cd281a949aa9a4969e449090fb039eac6521523483aa5d633d0accdd433294950d13170a1224a92ad1613ea93e93d3a94a4b4fd25f0d14e45cf4d24f421c9753c35634f054a2416eb64bcea459f43a844d8c75ad9166d9ec26231b)
(k 8 15 0x5bca5050a98492b53c44295fa6096e3f47eb04b78285b20c4fa5e228b0b13f52e3dc9729d825b8fd0a59488accdf2c10f61fb2f1ed4e50e367b89f1ee0711133529034eadd162a42a622fd16f33095486230349bec445ee143908f6fb3f52e22c27e227324639a7458a469489f0fba1ac622978daac27b0312355bde224cc82c0c22e6644606a97eb0c2069f8888b4260a21b337c91b1298dbec7cc255625c8b1333f8fb4cd2e45a7c998849b491909436667f4fac58210eb920422e368195729022d86b9939ee22c91b0c3d916b781c153a0c381cf42ae36fd086ccc84a1a16e4b0347ac4848b161897962fb426361094f9873d12547ac6062acc37bc441264bd1715436664550d7bbe552cb))
(br 96
(br 126
(k 7 11 0x129136564faa516c496531f2324f52b110979792a1a497518b92947f8f98f8a57aa8c8f9ea9599aec52a5a1594c83ca0d4b177ab0c82882a75724447ca555247c88c9c4965288c6c8a92a565f33351b2c9688094b3ba949594a22fb2329a851c9410ea928e4a8d0ee1465d8ca9440525a5a7a52cbb32e3e95948958891f4960b03)
(br 122
(k 7 11 0x36c141626b9184263f4b22e0aa307b82aa618d6224b05818b199aec4d491c1491c45462065b24e919fd33246445233ea8d62cb06b9a86d8289d5d92313335444919021972382a7546099a6cb62464550d99a6cfe4cd23519f420cb621c8f5193f3f89b20d029d588445153faec52d47230a391c0c8a92f86ccd4ac3)
(k 8 11 0x7ba0c4a963331433f8ff99aec998b92c4fe1fdeec32028fa22a312332c5cb0cfe2c44a962bb10e58b0c58b2e662847f8697caed231431b11b7fa46cb51a742ec348a33ec8d6228c2c59651c8e6a424b930c99bedf2197350837da4681947110ee4cd962ed337dbe52a30c2c666bb28c3f9864d91b51c8c8d9ee5d8f7618b18180cb4f97c6d0351c454b0d0aba84c63dc50a8c172a5458aba85772b619093dc24e91b0d3ab912a4eaec4482253ac391a8d9630c4f94247d3a5b252274959e9291430992939869b49489d84861cc50944a8e0705)))
(br 126
(k 8 12 0x1654553d34a147d84f51a8b65a06951867d9033ed2b11196f911722d66266937d88b618c322cfb81a942da2e8e843a2d86415961268dc75f61ec8b16c2d94f255f71d0c36591647cb70581a748ea221273322a8dc45f612a88c6c7cccd9610a53d4a14a8b4ac75111170581a5c97a2a828127172ecd4196431d3e5054e84b9fc348ca8b06f8ea241dd2f2f4154a40c65ccc2cd3246d2c2960699a5cab23a88bed2abb)
(k 8 13 0x7daed03206b7116618f77d845c0d2e207571f7215dc44a1921818f7558909ee8b5987f1bd771b12e5d8ab30c974288b5b845becc308b24df6972ee222ecb30937dadc0ff23588950fe47976b1126f78eb2d3b1516e659f2888cb4b89932c819f7115d8215171b44440cab8d90388a5c4763697aed4a2ec99a06b72060f6854ed1748d66206995dc6c4d4b13f92e4853946d57425331333ac6425c93999de3acb4ec348197640d6e22c8d2ec23a9ac24c381a4621261cac6193584c9d233f8a1a074f29e44a56c390a759705))))))
(br 97
(br 98
(br 124
(k 8 14 0x50b4c4ad42bb12321436a4d121f43ea4c84a15625b509415420da869dc4989354893215633d92a8c91899c5d761f449546abc250a2aea905b899f6a31092ae6f89a0abb4988745c4e9165d9474d2945192b5dc1424f134cd167b899a2c9323d7622699c25472550ab4126fb093a6a2e1e4cc3ed12266654ea4c868b94c5099ea141f6999769a4ea854613a56a4c53666127139289f9b60aa15dadc34e2e14d45c9ec3e561ec5696cab22e269d28c28e2e204b989b4d0a3fd0d45d0f0652b5162b482a2e9d5dc4c8295241576274a987cacd349845e9690ccc4790e9089311ebb82cac1335dc95214e55a2726795c4d42fd1561573d87913458ab7b85b1eeab48c9ebed4627f2124b1308f55cad76147170859ec4c9ec8ca688f9e8a57ecada71121222ca6a4e1e7b884bed0f4cc87c8d46cb)
(br 136
(br 105
(k 7 12 0x535370f64f5773f0ada3854cf445952ad9f94d2b54a51d5727e42d344be1a4fd2782882cbe5b5b44c4c0894562ea31ee8e19c5694a509ec9e95a4b53d53512a39ba5e0f642d3458ca42154254a1e7efb08f20b2f398b92a4ba4f422e7a22e0aad23d122268f1fb5b4a54a214fd0459b55a7ecbc414da4bdfa8f8acac4a5055182fa8ca13da5608f36a1449eb6a3a8d5723)
(k 8 11 0x9f2ac438e6218ff0f11e4fc0c5082e61e2867f2b8a8ad2ad128b1424f92355bdc4accb2ac4494a8b9386722cb125691cf61e163298187da1c91996ab7baa47b8671fd0f0fe43bde2a224939ec9396c25a89939eeab89816d373d894a2d2d226f744d360658ca3cb50928e21d4d9ba5ef77d84a68f030f68285c9134d7d8871dd56f791a8c14f96a8e2e978142569125b82cfe0615255cfc2acf652ab48683deb6aba7f219e95753455d6e5a8989957142fb20a47c3c3d86d47aae56bb))
(br 130
(k 8 14 0x12340c24e261e4b18190391cf4274f258923296532b112939a629cf70b9969ea6b91923294930f7919de4a2748d1b424e267b26a2275b49a247b8f51fc819eaa7a58939eea1adc8e72a310f4994d818891fc3f9e455bde46207093d421c9f2d8f6514e8ac9eea11ee895a8958f71fc91919dc458f61ee73032560f33991bd42c44bd168995a4da62941b67e8a94aa10ff9fa2a4854a7905d958499432b44e5e4541bd2713a1a2576ad03d54e35d2d4645853d2c8b818792244495aa140d76b728296a72568690b23c83da2d72939e887a4c3d8baa12d45289d295724e5214552950aee561261729352cad136993115a4ac7b4e9e4b926252ca606fd07ba12b1162aca12ad8a92743d12818b90d6454ff3f9e6460f25ccc44a64287a2493a1e7b90f95c541ad460b2b93fc8d3a256a12571513b23246ad8ad8a96b7ba256acb)
(k 8 13 0x246a314d56c5494bf487915246529dc84a2a86a254610d45696a343c4494abb5b852c344694a58c555a1063c9423ba95fb4916e569fa0fe5dab4b71f6848fb44a8d1a2672f16e56c44d352551bec4ad4fa6a52fd52cb4879765b8296972f267435182eca32528ba5a95faf51255d9a613352e2e1e4898ad2424b498a96509518cb212a39a890c0c3c844d356e173211525cc4dfabb15a1e4b97eb4c92913968a98a925908448f3210fb499eb151157a8770eeb92a65b4ba6a6aa352892c0c92a121e5098aa8c246a32ae4ad35885b9fa65c0c4cc44c4d6e1ea819e45351313569037eaec2c52f568ad2aca57eb4c7e8a92269a52e464d5092ae9aa12a59b4296cb8a9651a49456c55621f6d34cd031ea3f4ef4b52a8e52ff))))
(br 90
(br 123
(k 7 11 0x1230a9529472a646a3052a6e6689a0628e4699116224a54d89b919f72f0a6a25155194d81a66cb05095a44c56d61472524ecb818f550c358f5525372f0a5a6cab4cc96470524e06344a8c44a2c878a9378191d496264bc52a9b1d28ea194d608652467f2514d21e6f157d87aa8ca69328e85c912a315a51a1e2afb26e978671332f9fa6ca094151aae4711)
(br 93
(k 7 12 0x1fb352264cd138ad3490a2692c0c99a56f51120eefd52892ac62a294b17ac5c7d895a7e999084fd1e752662613f41adc8f5889d425462c458a652b7a9311335b93a849134d11e0eeb15bcfe071d12f508a13d65615a5bcfe070511622d09449130559330d89a244cac67e264b9090cfe262862fa648f19e56899e93f05d4155a2c423572449430547cae2b11)
(br 128
(k 6 9 0xfd1faa121e3f666f512365899a8cb17abfc979624cd4614622d33337a859a2a13aa391c9c4cccd961173124b2381c7431d421ac7f43dea0939ad4643d273fc8d9705)
(k 8 11 0x227033d47ac5c15a44d341be272b26e0625628d2f45a65ea264891332365c743d5460f599a8dfe116b732c84a8e3a28435b2e0a27e45c847da8d0521f3d8891d14645c148ebd42e63a1ae0acb4e90524b0920ac114a7f895bf63af512121c27d73059590f28df711042572758e90f88893a1e890b0967234eae60acb3fc545b9031eb5b14b1333f7a9fe46196671967f196888b71fc93d6e12a34489905b43c0c87a8c215ea1fc93a46a344c15820cb4358222612a313247982c72222dccb8ec0e8e08f659364444db044eb2cff0f11147982c71194e844b2cf5608f525eab91193a24a184a8e2a3fc2dcc126e1b492127f851a6e3aa105ba6e3b0307f4c89d4254629b1760bd484b2e66b1))))
(br 96
(br 130
(k 8 14 0x6b16c4db4d0f28c8981b612ad3d656938f5919fc81a1e43cf5173034e895a470356a9c1fe7a2854a19698a2416d2b53a853a27489222659fc2966d81a9d5b290cb9882571109b2d3fa940d6a3143459fe5a21f3521f2365a757221e51a744ad3aa75090914e21491b2cfef956c54698c71464e94a7f14ea10da28da61fe1ef512713b0f3fb2e470109d294ad14a11a5b56c4494a862613ab92b41b55b1111a94a84f59590f15a44ca406d4ed7e7b2b81aec0875691aa3a1813656a36d29bc9465c9e06284f5206294ad05b2ca744e95a4bd4a6d7ad2c19e4a98ab2808569649f93f5354a6d7aa6e46f7)
(br 122
(k 7 11 0x4044cd23519232933358c5428cb114ba6c061e21eb15d83f916275465da643c80fcca4ea6cbb51a94a0a6a26c5b0ba52aee9ab199c5c43e56246216570f5881fe1f2318e1fe1e1fda72b8a82667b2b5d84c93f27a9927f4d4dc8def11)
(br 126
(k 6 10 0x14abb0a5948a4cbc526965da8e6aa1135296664d451a95772d226283139982969719949354a4cb8abfc539132957621e51a26a14ebe493a5656894a954e15b1516397a957711)
(br 134
(k 6 12 0x8d10ab11623ba942962a295772d0a712344d3343a7452ac44d8f6f742899a74bb96851ac4f765be428c81a9562295764949ba5e93a95ef11)
(k 8 13 0x1968126651be44f5f28193d88a9c8b83a94aa1147039491744df24f51388aec7fa1218ef94284d8f729818a33fd9611e469548521e8724e84a2e43d1c3cca622b109b32e660f685286260fe8d4a44d9968788bdc808f91f297cdd723e5191eeb94282a4feb128c4dbdcb9888a72ec4dbdd421fc94a2658ccc2843ab2e6a1974b20652a30a39692f43ca350c5c1472d55cfa28c7b90e855c83d9d4f721e8708b22687b08a5a1e324da8d42f94e8a121252cb48996222651ca542234b165bfc1fe4625691a1d1329a91ac491bdd0a1134790e23d46755088726687a46a3146b13dd96f912751a1e13f7b93f3fa6ccb9184a4feb11294962e91a6ea324a94bddf631c5890e7f95c455b15)))))
(br 130
(k 8 14 0x7f2b43f926851f291a8c88a069fa12224f969a9caba5a4ad2648cfd819272470f65a747ea220f989bf53a25a978879165689256f956aec4993a428a35b92308b6998f2b0294a73db1e568d888328859ec4c1fcbb8889f498699fcbb24d4a29c9334d0a06f1ed76a1047833339ccb24fa4d3b2b7e9233e47c92b48e928524605987aee57110bb22e2610f1bcb2bb0b2d395a4d5a246ad03fc8e4e24d2387a75971502954663cb6460651664609f3fc8e4e87a7597011235190348ca1a1aa58889fc0ca1957235688ad0c49a7596f7)
(br 126
(k 7 12 0x69be4a50d388869a15f33d0ff4d44cc741272b22e3a8ba9452a6af999a748e88ea2e9d9a89d7c89307b90a2c19d169accc0df1d99d94819269d52aec11a6526681a963b0122e1272f4cd35293175284ae9a9329e85099d86268d8e895a2e43a4c29687998699ac37a1e56165a3a1cab89a14cb7c8fb25e908d343cae2315)
(k 8 15 0x2ec4eac4f7099c4eca25e7caecf796a063dd96750ea55a660f9659d4ab7b8630f6c71b42d956f958a145d903266a322d6e2ecd33ed333dc99aae2665b01978ab4fcd322c55a24b1113a0a7e146fb9ba5ef788a948e9f2476724d43ac765e1d499c659632c8ecbc23465ac63a1a6b188933445f28556824cf769cbc28d2f7bc454b0d0a18e9f228493a690a22f1d3e41d4b18e9f34d5b81ee7516eb1a6c759607934e9a932142151621546b70ab9185d9a7213dc91a6ea37d863a4c8b2ac8f1767b95c454a2dcaca465b9d491be454aae3dd414694d24286d054a0ab8bd25620f75348737828cf7a3a46752d957437ca14a0a9a8b8592a43ac863a1d51707d28823a2ca93ad35f2930b0a12a33dc18d46b18e89ba6691a8df2cb1ee2ae1e0f751aae464dc9f87952c85f61572121c5d9a6b195c455b15))))))
(br 124
(br 98
(br 85
(br 101
(k 6 11 0x1fb114550957884a4da67bcac484a7c554b5798e22a7d69c8c4455e7b8579473d146ad9289731c21e7a56a8e131f13d9584f6be79426861267925cf72be7615e3c9f6470f)
(k 8 15 0xb62067a91abc49840cf626bb0a99e95f2135795b4c9e9133dc7bd350d22669cf4a644c869139ecfcf710d4f62691abc9e93d27b2542626bb246c727a4f62691b4cf605b9ec4c5793d7bc8c48dee06b95d5e7ad347c448b88bce424e4a88cf62643d277d8fb45c86a7b1149646a324287849aec458f2a311a4eabc29b0f485762728fd2d5751a262613aa313d9ca4aaf91adc44d16204932dc3ea13438792548dee084c44b713222a1c8d2e4843990514a79a191749cac4b86d8888b5089d22d0949c4d7644c7bc8c8ad0d8e45c7bc945092688c24fb07d8f9ef2351ab452d2a9089311f17828a32768b2bc5388b1f55221572532b64fcac2ed3a24d16508f2ad1269f95e2ec934584e63f4b49e2e898985790a48513132531711147cada6fd))
(br 91
(k 7 11 0x48c4f54e849ec35d2c87a968b19a498934cd160934490f3bd24a1445464dd230938ac5c51a1f2957bec48d5ecb066cf5290a392a43174bdf62844987957cf4578fb49845abcf223c9350ab445d4245d5e3ed0949a262647cfd45449d342b509499155088957e3e6314f8aa2684ca43f4ee2b4a0a928910244bf50d8fc5e66bb)
(br 79
(k 8 14 0x1230f73e92f849ec2d88bc250a4e456c955f4b11793906af8afa5a2c0f64ce5e8b07b89abd5a22727084a1a8b97ccd8249c24f2f848a560d24af44546fb13b549130fab13dc36cbc29cb645a3c4f6263ed627b88828656a77e9172a486a128b9dc0f697c256245d9a45c5ae670d9d90927b13aba1445e4a8a9faa11f64ecfb3ba56257099e9fb116093d2252315f4b22c45cee4995e51d2f88bed46d3123519235788b0a99db042461fa61aca1d83150ea43c26664ec2133d4ce4a90a2afb162849098889283fac4a93ed1e2b2b0fa99c8da6cb)
(k 8 12 0xaf116930a110e89c44935698224caf22b1151bec28e4a24a8aa858208b29e268ba84af22e4551795a4dfa257151ef0d256fd88b4c8aa226993f8987da8c44e4a8286f44ab443d1641489a1f3b37bf5262b424ceafd12949c54569fb117f8929fd1543d330a621b333190f2428949ab41fda62666341814e6677242a137829a0cd30a6339bd26fd0999dcc649a8e2ebb02cab448d5f3d15b25424f62bc57b044b95e93097c24af3d897a23094389490f092bd26a37d88ba4c7da1c25c937d9ec4ee667d94ec10f62127ba593925e7b14788a1c4468e4e62e49e5e937da8da610f332bc424a5a8efb2133343a8c879333ed4621b334258e1334bd464ecfefb07d8aa132b69a4d96b1))))
(br 102
(br 91
(k 7 11 0x8fc3c48c539ec1947b4e88558d2d4624d1713105424ce579262bd62cb10f9e849a2ca4a5aa399bec5888f23e96a444b5f6935688ba531309945e3e132892b65b335290f1969688498d17106998fccc4ce3a4761e8bbec418ee4852945d5e26527134a8ad13a15e9d4492956c4e0abb)
(k 8 13 0x7babc20b1f4eb0428e26b30a73dd82d3133305095190957b2c7d91f12a18e6f44a4d320de3b8971127b9bd26bb1f624cf75988fc5c25a7ba448937a4d77435682ee5b191a634d3a7b9770d608b334c116898c9173b95e21a5692a991a634cde8949aedfaa50935d88910544a4da648cff28e3ed332271f24e2f0d1f634cfb42884c4cd33ed26126bb8fcbd461f6854d44e60a4f53932869cd4fa5248fce62f0d6081ecb67da8c2d92322f3b42acc5262e0df178faec898a52128bc15762428ed95f693568aaa7a91c3c27b1f7f84d5473d97c24aa90f9aa66127337dc649990f3ec43cce763ec4d50e49cce5e2c33391c34242b94353284c1596b1))
(br 96
(k 8 13 0x1f459a14197099ec141969545e1210ea313d65891a66cb4da54fb0d26647c8485b929ec92a2afb519170c728e4b235988fa23175d821e669b084a2b3343a8d96ad1f691a2e28c9db4dee34cfb53897c2517588f71462aeb129da648c69ac59695828b9254a77e851bec99a46cb166f729c3ed464547da66a365ac55a109264f691c7c1ed3b89acc22b2d51bec1dcaa1ef0d34b4d3a9f21e08aa4aa14ea8e2621e1431551a75f64142862a82a744be1a3f43bc36261172d8ef0d99a5576b721a2764a2be2a0b728c4ecbe670d117879233fd173f98e26caf51c55f608786ccc869faa72c41373b86bdc97896b1d0a256b9888a7a564d9fc43b1c7fa2e53bf543156991310d999a62c7151472d22a96a1b3331c5c9991323e18d43338a889ae489a85faff25a1fa8fa2b254a6262332d434a199add76a5)
(br 126
(k 7 10 0x525128a8b79e88b21e2da754647d1555c4c2de66cb08ba9c95a4e6610eff24c95c5c95aae2ad31a6143332673b13a1bd12997f933266a393a1bd12994990f2764ce92969bc458fe19d26d38b89544d2b08d294954cc7c5254b8ac5d56bb)
(br 130
(k 7 10 0x49ac451aac4b5565050945d26bb109ab89ea4e4e1ec6f0994b8de9312156946a55d8f72c49310a4ad269969cbc14b8fa2a9e83dd5c98d2d3aa389adc4f646908af87a124ad764ad238a92d2bc9695e9916e2dc5da4d5b098f92124c958d39daadeecb)
(k 8 12 0x13a9399bec8f9ee4f546ab09d4a84ea55261b49555aec31d625d909998ab7bb2c47d4645d761f6a322e45d2645d4622c7b1124e9ee934caec13b333dd32d39787d9a6bb47c9d956f788a9404ba4ca399bec49849ab449a654abb0f752b4e5e4b4ab14a55a4f1334c2ee7efb888999dc5d9ee25f0958ab5970d16e658931269f22622ca314699d35f6b74e8899a69321445946b70d31a64b946ab9190f31cbb34c459a696a8df62acbb34e57115285b2bc9314657891a8e22444589474d49bec45d4a25f4d06f58c5d26bb24629c93a19435d849d0d2351aac246a34f842562a331cf743899a8cb12de9a55b2d5b15))))))
(br 127
(br 88
(br 102
(k 8 12 0x31c14b2581a4c226c120a7ac8e96424c17d87b0f58088bd24f59981adeb4f94c8e36a31461822b456cf64b3b8185b246a325243a5e36b30909ed5a1ed821ee361831b0fa46e124c8c1929ed3e0ff250b692aae494f6c115a21d0b1b5984bcf74b14a60bec91c6d46d316a9a92b8291f1093da849a94a2650982a4e5e25c266427b2cc59bd63624c89906699ec24d5aa50f649946b3929350993e90347c9423c9992bd582bb08dcd50569863cecd324b0326ea1c251b59894c0c4c8428f23fc953ed31358fa522368792a8d8247cc72429c8a392b4c9e92992c0c4794635c6e46cb)
(br 98
(k 8 12 0x2dc49606932220b57aa3c213439ea147aab63611542686ad63aac2d44fb060648c9363b2c658829059ea4b231f652cfb65c54f2067499f71584894d2cfb14b43b2d820ab234ada0c54292ada0c942831548d0e22b4148d573d22e3d53d455234391f55cd47aa6a9e94b53d3dae9214d55d27a6db494f9188953c50ab4f58aca636a311f2163665909608ab45d093ee2232c9491ac182842c6cc11f71108953cfacb8a9052345591565d3e4a25c27cab88a144462a91a8c8da461463ca1c8da46ab8ab2e7a1fc4b9ec7d9960fb213da8c44515495f665a4c928930f27d90aad5ad3)
(k 8 13 0x21469976951465d9969d1465d9964fd2634d57210bb34cea8ba9424d461671b428519a6fb888a32cccb4e87b2ac46d4669c44699f65da4c4f94643956cb56c546392b2ce0613b131394f69723518a313256a4c56ce41ec67468675692b3ec457609991a8c4ed66bb246c7658ad12e5192149cbc47d1a4855b110b38f89ea6646cb69c142767b69976659394263e999111133dc0c519dc5993651b2e52146445367d2528084d9f69228e329d22218e51a1c4aca596ad8a93911f819a709092ceda62759701069977295288fb2cd3196819a72584ab60a11f81a36b318ecb12581a66bb2365054b46e3e48e2a5053599a8deac1136137253d546559033d48ac44224a641a648da8c449364791522a92a3a9e9eb3f41add761ea6391f8187f8dc8c47d46c118e5d90911eab51c5596b5)))
(br 82
(br 98
(k 8 13 0x12b1ecfb2228d83cab58eab14b40cf62971f2aea5c4d5614353cfe525253d494d3cd72314d4a4fa971ea52d4f358a1a97418faae3624c20ca64a4a932961448a7a972945cee49cb5117da8c2b4f5518a324c88a36f5358c13f45c9f456c94f624c928584fea396b0494ab42b52e63896d1d47117d8f522f1108912679a0bf456c9556d3111a7855bf4c195933415ea24d2b2b4f53c8ad13395893569ea5d1f624d5a7ad94999a646d461f6d320d42484a37aa234f94849cbc51c44468da4ab043285d95a9efd5c8ab20c37a4cc1126a3548fb0d27ac6c3f8f697ab420e2e7dadc0df3345e9a4cd1794837d2433a4cf5a0bf43f94646d2d8b9350c7a7ac32d7dc4512bb)
(br 102
(k 7 11 0x2b52511256d24464d71f0895b8ad46d4669881adca32b4569471b59ca411260d2460ca54225a47e3a9924296849cce3a8912f25f1f82863a265b49126485422243da8444a4e93295692b594a11e49587b24d3347d5a992560ce458f6a11a637a4d5b299288925a49cbc81a5b1d0899794660cd49ac7c568b35093544ca632bb1825a9661334593351adcc17d8349131b4cc99adc99b057701)
(br 96
(k 7 11 0x4b6271526652d4f031338a92920a9d81a6c52e3652c9b445f67a84a5372523f1926a8fa2ab93d53a2964bbd4fb80a8c26d4244c5694b7aa8e9231c9aa2c955c82a64a9b464b93d53ad30f22865214d4a4ff132264a46397ccc999f6a38a851a27030fa44d72692264aa85fa2b4a122a8b91340d164aae60a254349113dc1499a8deabb)
(k 8 13 0x80aac4ca2c339ea19d520cf138c8445128b20a8c94d54a0d6e3f51d1127ac14465fa20e4b1314241cbc41942286020fe41c85ea5d4c91924b1140c98a66f551aec1a6998e913829212431d2572d8891340c44d213fb4dfa146498265272f5dc744751644d1b5188b69896927134851d4d576fd9984ce2697c74a48a3147499a91d98bf481891d2c91aad464445853152512fd242ad5d917121a0ab45594659a25a7058f85d96e1f73351c7505059c842ad0aa38ec6e0223e49b4cbb13347c8551adc0fa45a8e9a16b358f94234cb32ac5a949a787b2ad12a342c6c4992f4fd3389897d34a4cd636594429268953da6fd1760f6a334d0a3ecbb34d26ad12f8d89ba8d217dc462ab9))))
(br 91
(br 93
(k 8 13 0x14d119408834cc744cc147aa222a48fa649ecfe3a829b44ce122271d4455315098bf48fa42f5a08349ea46e133d8888323699a8c8da0640e672114234c4e3a23f030cf1382a241ec5091a48c4448c169244505848ad0693694b4fd093da843486d3aa449e853cf53a56a0429d093d8a70e2533d4da8d949154248494d7dca489c145a9f684c4512c523a94932274910814e87956d34f64a51d414f50f594a0a24e3b5b065cf56a3ed8a1331b7ad3512cd1464a48a8a192a3494a55fa1424a9468d11151a258a28503828991122758a4a8b7294159a415eac1)
(k 8 12 0x5c96b150cd305f73313a3f4f56088fb2d6a246cb095809294e94eb3668ab62c6c534d222b1b0998eccdfa52d23828999118aad447ca5ca63699bf505236f560847e97130a714eb3304b64cd011eb2991c6c99899c7602fb66810a6ba59571314b94a22fb112244952248d948fd4b53d035a267a94a36231b62a8c6099a5a9262124c96b054cc4aa0a1665b32c9908da4b3f488c12da2d9b294e89ec1452dfa4a60ac111d9e88b999334fd1b1125692a7ad2e52cd5388d2524996c4a54e7b2125ab2d8b03))
(br 98
(k 8 12 0xcb13da4c6c31d965691b7e93148d461eaad07751a2451a84f618ecb2b48d9a6fd18e25cbb8d9a67b4091b34ccb1a6fd11ba69faa334ca48aa5284889b4c44d233ca12a392869c559610aaba26970851b4d6d30dabb226b51125d85f2263e2266a55d4f3d4bb47e52a38da346992351851d0cd34255a17663896d2d471322645e76d37e92327691b1c274a09e51f9da46d365c1444d764b509638fb18f139f8a714c5a95227e427308547d2f130a0d5d4f8a89ed3e9aa38d9574fc84cf48fa4a8bcec5688547d1744c4da711)
(k 7 11 0x11d21a250109d5188944444d06371f29c8f884c7d11538cb80b1c4191e222958d91b2371f08e97e3711898889ea4794152cbf1b51aec8f8955d8912431d27a90c462a32c8dc44227119f8a78d9135dc756a28cd31134b888cf636a708da263a14f1b34d1b1513d9aa2212b138e85aa2b1346aedfa44c22e2691a2a80a5c91a8c8892622245dfa898f8cb80b4c23ead6996f4fd57224889fa7b89aee0ab9)))))
(br 130
(br 91
(br 129
(k 8 12 0x14b2124644ad491a9d0913b32e3a32e42b10b190884ab498a24569ea9894344ad63abb28e498cb24a8b116936288b494b5c74a5c8d4e474264898ecc4226124b484c951ac525a213434ee4ac15dcf44593f8489d5388b17709176a7469621694fd5b430ad2269298bf42cd3f48d5a7ac959a314b10894f69652d36a71094a93abb60ca429c37ac5664244ea12b90a353889848b94a44e92b3d3d489b5b04f62932311258b053651d435049ea8f310539330fb58775acfc20c6f4ca124f529588a7424f6224424b695a0b0576019cf69d628896696b3148d971f)
(k 8 12 0x8ad0c2d686af125589093348b4991d18b315da3e4c51f456d61768f9268919a2256b312ce770f24a334c119a2c5825b539561329d16244ad5962545ab144c8992256acb57850d4d4e6b70f0f5334b92d53a1127aa358a3d51f588cd1eac153d2d47230f606b44b155e22a62cfc49c3d1605c99a8953a127b1122258aab0892ae3e22eb70f1425391229c8966896c5429cf71f5c89e91f44abca16290929c2e4ee428b92255e6b58d2d464fc2258b1518a1dd2a5092d44b041313bad4cd4483bad542116b55685915a9e9e45aa2e8962d3446879424f644884ab4468f689668771093da8582112a1112775a895284ad58a757713))
(br 85
(br 98
(k 8 14 0x1534445c96a4451249a3c1e46324c734687910fa1a26820ee890f297296a6ad0af9e844a7e8b0f6bb31e222748b2bc792e425d1e2bcbb3dcac579411ed7623c7b45a25fa2e4b128e4994b2631f7e92d2af0988a2546116508f35907912d22e82892d8892c5267d25a3c8a122516a525a16349508971b5261626d88c255b1325689a2e45d4615b3f4c456a94b19288f112224db1354c9091692cec369471788888cfc92d5c2828927e8e8f17225b4144c4d1f14a8ac5dfad315e5a8b125c3d562b514e5798e7b8889f1257b9ec53a5c8ba4ad331c3dd12b55691122251e73170f788ad43cc9547231eea3a3e51c16a84a25465792f1f43e86112d31ee5791f24d8e1fa896982d509399a71f4bd4e560da3cb1c44abc9729e4964e4c63ed39d8431ac5198e87c944e91f57ad646cb)
(k 8 13 0x58c4d2307a8e62233d3d4a689a195323e8aa8f435691e212a32647ea22891098f90988ab626bb24643d151498a83eabe8f235881134757c8e0215a7e9329d2c44b93a57a12898f844cedeecb2262d4b13de4624c95a2ed30891ed7625cd358c4c7bc8c2c54614e9728e4621ea3a2b2b22a9fa431f5dd0d5a2c48d05b46962ad22a49a3c7b22e4f51f15ab145656d30abb4ca35892d5d81ed225acfe3f1322e2663e7b8d328c699467d147175894e47ca707d9ebdd6b23888d30a3899a68909369895b4e2f150a3a2e2645da6a715308969d1e5622e2623a8fa2423e57158baedfa15a43cfd44c7d01276f728e878898fa46a312e3dd1f44a2a91abca39151214492ef7959534ee3e26646d30af8fa027bad596b9))
(br 101
(k 8 12 0x31c42506bb12a4db4c05ad0cb6639a645546f797a1ca98c14ad5e519472b68a88a9f68f2b24a4ca131f6991f0514c83caccfb4781a7c43d7651909485a611d37c3c28e8669c9c7b98e4850f5d9a72ba68bb24e19a6f87ced664262a930a34d53d5c8d3a48bcd34bccf49090f8aa5e88d24f294921404b4cf5291033f890a7d5e10e65519016393d405a75d4c8a4c7ca4ad231cd30fe639ec639be534b0fe28cc7a3ce50f9290331c639bd6b23)
(br 105
(k 8 10 0x13e49cac3e9254258a7b24624c919ec21d2e2ecf61132b49cbd729925e18a979ee261ec494f74b26e46a31465d8a72cc9b12f8fc5cde28c5b24651d239ca5ecd4f84959b4724b3b23e88cbc92c8cf611fa08a592a2f3b0da24aa5ab92545cce1029122a5b0cda0a4b2112166a126d97cad26ad07ba6e4a2a7272131f4ac4c93992ced3e4ed1f0a76295b1102dc7c859e89592c265e253250959299c2cc37a6c999dc0646177390669fe730115a86c4484c7e2ec1)
(k 8 12 0x1eca31398b91f3de4a4949d51b349d94bb68d26687f0993dc3c9ea8deac107b668ad6387b1333b18f116089324618262c94a3a47394fd2c4255a4e8af25e92c2456ca59a246af4258a31466a24ad609ed47130c15982964aa313651b053e0ad264c14d99c4e58288826ccec12922929b94b34c7929ec6093923f25a5a8e4619a95d1c3dc56b164b3b49c0ca18c10b73f898ad264476724fe4b131254fcf74255b2b121445324fc6d2cca52b49992cec479254255a25d3211e569333f89cbd26132569826f1112b512908b39ca1e8aa4e2ebb)))))
(br 98
(k 8 12 0xc19ea2df648d970f0e611a735584ad0d1345c6c4a9212564646c45a262646c5ac8d9644c44e1a7e9ac937dabc28e8b8992d4a496a24919833d4a8305f65acf448d9649c9563032268192324648c4a559329132da3c0d0f7d8a6a1491a44950956093d4a646750652d67a2149186ac47d86b45a948690d328918f6a72526b9e9297aa341fa86c5c3f5eab5ad9098f9172b6fb2ac28296d6d298bc8cd6898da8c18c7b489033ed122948d12f7da24d61dc60cf49691f7e8fb86a7a894a88d2254745d2f40c3b9223d51a4bc4beb71744c6d4653491304244b284ab47e8fb45e1a9e8a3bed17a6a2626bb)
(k 7 11 0x42bf4a52c414f1b8691729dfb1f097a2ca78d8af08952a8df7150a720651ac440cb652aee1a23e9513d4aa9c4f62a5292abb7e89e9624f5471b2edeac11963ec8db2e2a13d51c6c08b449a4759ebed4e2bc9b1ea46e1aa304f4872387833c8d158da06cb588b14948f8959e9631d3d4869427aa944fe423ee5e46c9fc74f54363e43d1b24243ca755e374d22681cfe7a891f68dc5576b5))))))))
(br 102
(br 124
(br 105
(br 121
(k 8 12 0x25686a2e9521286a2e890a34aaaa4862e82ae45ca2e262bd09f29666c186a742061a4354a434a56087aa744ccfd4492f4cce22467f60c357a23c9313349d05731507d91a2e45d8222e90abd9217599c8c1530d1f69d2e667150de3e8af7dc9c27c9b8ac5d7b01024e67498eeb95183ed02af5288121232d418aaa49b92386b053ec524e1f721829218ba1a31462ca427aaf4992912642cf5464cd3d4bae43165e554aac752999c36124cd2b1734912313733868931ed72af0499373386899a4c975caf41554dcce1a5cb2e2ab1)
(br 101
(k 8 13 0x12345d2ab32027b9fe43d3308bc061f553d425e671549aa48786199826723b09fe893062a4643088b9da670d7b8232fd8bca49787e9be2f0d1177e89dc6642ff5d83893360c550f1fe3062efd1173288145e5224dff2162a94548ff6089dbfe020fd1962f37117609530d22a9089ea832154bfd8a9f12345e2a22e932128ba7d8a4563218aa9c5d0210e4051949ccd090ca52a2a24d8b17948991174550922e94ccd0ea313b4bd1790a2a4ee1e45c8aaf47799a4d7209b4393e4bd2733119556662044ee1e939cc5e1a4d53d12997c2497a2e45e467dc55feb1)
(br 126
(k 6 10 0x1ee5c88cbfd7662a142e54e182c54f8bb25243517a0b14435768552cec4354a4fabc4ad175788bc348cbfd765ca4c489721124aca48bc34ff5d8999331925f0d2e5ee21b412e44ab062abd)
(k 8 13 0x9d2bcc51fe48cff45d0a45c9f5787fbed26b112153972275293fd763fc8c9199a9216284888990ae60a935889d1194dbdc82ac4415124aaed7a3144f612998fb49ac5472f099a75014f899a74b913348d3f0113329c4fbde1a27e0221a4364e9f62cecd21feb12323de1a8092b1471762a7cee0a722ebb3de1aa514e8089d3fe3255c7b8a725e672f86ac43de3214e58ccc9dbde1a2768bc358a49d2345e029f428a9095a3d2f43a9c8c899c354e257096292748e02137334ae2a9f7a9232667dbfc879339196b8b89d22a86ac65e9b0849ed2a48d2f4d89b4eacc435621364a91f338a826e5f0d7b88f45e029f21a4362e2548f7faed7ac1))))
(br 125
(br 101
(k 7 10 0x3142bd6e58ae45dbfc4cd43202f352b1c97824d62f317662ade662ecc785c245b97614717a59236385d9163fa4c112975e8551e50f230ea2c50e25d7b0b15e63889126ada3849ae69ef399c54162938b8831625ca4e1621a8324d6f0f)
(br 121
(k 8 13 0x1214548a9155686493252b0449ac5362b462a1a425155cb3c968938aadd173349c4cd7a2f48291580a1ab1126ad26690849cce2ab967a5c5ca128a8a52de5a4851513a6297327065848b72b42b6aaa4ae62b3349a8c16cad8a899c56020c990cf4455363dc0420b2126715809155698b614e9331554989364c844cd2629238a4d1b155c89183cade671586abc86886ccd6285927629210b2a254b2d80852abc4188344af62ac7)
(k 8 12 0x2433f49c2e4b1126c54bccc2452624e1212b095e92196aec21c631dcaf588848af8b9177fa5eb149a8c32516176cf9687b57890aec3f92e5d946b121e45d5ec902ab214bcb6665864f2f058c56ca242cf96d0d26ad10b2ee5a435211772d978a32143dabd6210d45a9c3dabd9243caf21e9b2164552d7faed7a48490a5c4650d455364551733086ccd7a0b9379fe9d0ff99ab65abb67b047fa2a84a923fd2f202404c18ad343069acf968a4ccc22b4d99cb5460bd8eccc0f248913335ec552113354d3a4bc56a5f337fa1b2d5d895c552d48490853d269d2e55f8accc4ae66276424ccc113a99a362b3957884a4c4750949976bd042a4c8385cb449896c2d179b91d4b6a61775357c1775349c5e1b391334989998aaf23a96aeea64cc6716ca35c8830792da4ca39bd361eb7)))
(br 100
(k 8 12 0x9731e6643c7acce724cc750f599a1f1721e2be43054984360a7aabc9ea0a7a92d3d42167a7aaf49cc15270f5b9214cc7ac3d830b117588c18094e7b8c12c42b55e6094b84c7ccf1827ebde2619f572aef707584b1c9cc3c6395f212dc579197ba1ec185acc82a2e0af2b58f0b057ae6174127a15eb9aa92d80ccc9695f179089b2e50d21acf7e9654d50d262868af9e93331d3d7aac495a262b43d916b93d64ecf24216e952b44bae4f59982167a9aae55e26ab92b4f563c2e12f3)
(br 130
(br 121
(k 8 13 0x12731c28d6e5e9272bd7218f1515f27a79f48990142e4244c4e98e2bc6f5cd3e2a40457b145c84eb0449ae6029f16612e935cb3e4e8b15a58857bd6524e98e42c6f5c8568a35cc7c8fb15fa4c4569eb2947c638f551b164e991729b98e3d4b7057a65ea568cb4ad729315a5799649deab194893196b125e24e4e2bc9795ae62a2f460962304b193bd45192d2c52ead1162274b093abcad2eb9678c722ccb049a355f2b18e4ad5f13172588b17a89f57c9d8a1eaad2e45693a4ad7244e96af1269886fa38ad9bb1e1709)
(br 101
(k 7 11 0x4844854a63c2c8596f0f0c13154af716e4057a484a4cb4f713eaf5c849c3c1fd26f7589f424e568b0a3a584d9bc47adc968b13ca4e1f171624f96e2dc9f10f5892e939589707f3dcbb31d629327e17090a331e3e31e1628cb131428eae2dd23a5ca44bae4c7908934a41cd6f1f0b73998e1cc935cc2e1e50c398fe63a1c2050639c2c5686d1fc46616c758a4dee99)
(k 8 12 0xa59ef4328cc12dc5b982a745c2f45ec24f6212ad6788aa43434a56e3d44ca244cb14ad1092652eb949aec49d196084be2a4c512b97e8b727c9345c2be970922d5a4242b612cf1096094b9c9fa6b129315322754e2e529849ec4a5155b9268b5187ea2aa521abd45c45d464255a7ea4c2b612cf13a4250f94a1ab75dc4c21293638b9425762ec86972937b8a186f5892d4259ebb0de1bd624f99e57accab84a6aeb1245ee252b12e61e212b12e52e9356857d2c86bdd0f1ee3d61e57acc4350625c8397880a3286a0c869eab13784bab49b20d9ebb60939213574848488390aec203399484c8da0ce57a3502932ce6e5cc3d6f0b)))
(br 135
(br 91
(k 8 13 0x23413a53ce646b3252a99554691f3ca5a8a9ea0f33726639ca499a769a1cc9ba5229ce68359899ca44c54f2d8e6315019ca34aa88089940cf52a62a2a13a5b132629ce862c440a144092d9891780a542c633150b6c5a69e5270b0c525a7999884a728e8c17eccc3d4a6425263d4e64e4f32b2024cd1f2da991f2a65262e7ecce1a13284a4c4189949c2c4c501a68937eccd1394aec2f499859238693753d232be2be9f33948224e65dcb448e52671624cd724cd2394abd1a1418aa24b1132c52025547ecc52a528b18a88f24c9962ca491c34f2cb)
(k 7 13 0x5ece646b31323ddfa09347947393f5438baec2cc3da4d62404f517b4d0bd2992941aec4f5357a97ab360c2c25d320f2bd1627d07aac4f2992b8949e52d131404abc354a435625cbdcde2649c9be46133949331cc99ca499b1cb95e9329314a4c95c32972638994ce524a54a6f8585298c8d16248d36599bc2e65a2a4a51394a4ceb13ca4e2ecb))
(br 140
(k 8 13 0xaf858af89c548a82f6971549cf744d664ccc7132f78584999f3319e58ab412d99a0c53af62ab714a42dee1fe8390a65772f24225e662f5ee518898af85c545ea47272462f616f75991522a25a8f99994b90999be16455fe05337ccd9e970de5ba262424c8aea51ea6f2de16835db04294b724c49a5c434cf2dd1624cb7578cf2dca560ccd764cc51b3c5e8b931d27153dc498a5449eebb89bf45293211625abb4cbfd0647c106a57fa568baec5d87922c9749ccdfa22c5896e4984b9bcb124c869729f3a8b914ac118eb143860c8d7b338a85289aac44b98ea549ccc296664d52d4cc2deecb)
(k 8 13 0x25e2f4997f8568ff435833367aec27cf722a26715a0a4280a4e5ecb15e9994a678b92f499a95960cf7ac2467a869789f2959733608b920c9326a52b2d330b23e18f338a84053199a742b54a4cb1e1647c2e8e2568a533d83338692917a4998315182cf13d94a6e63c2e12f31622f5822c449d7ac1599461330b05caf45ca7d63a081eaa92e454b04debd21a5ca7e67156591f08697263af62b410cb8085ea6c528b94fb2e2b33798c124e7b96eb322e45e2aa327a8ba0217263d0451c5ca79ea28cd62f4af3d537338abcc172579474145e966382bec28f4a457ae4c799b2d1b23)))))))
(br 130
(br 100
(br 121
(k 8 12 0x26c4fd66931214dc7c93c042564dc252e0855cc845a9732745b3c25c2ccb2ae6428b678928af7dc86026915a5c94f42525578599bc938b9639a72f498256b944e1297166143095c95b2740d9e1f72724a2bdf721809ec2775d52e5228f394a64e13b03256c721ad312b3d936af08941936b51a657bee4225d0326231e4a4953190d1c3f902284f54192b1ecc1578db2984ac416b5724b475782b4a145926992bd8e3d4b90569434b94972af25e4c4b39ba8ec7848569724ee1a92c8455d69a18af2ce9729067accb72e5162849b848c72e45c912b74ccc6070b)
(br 105
(k 7 10 0xb514eb910147c9424dee424499ef394082569397ca64225c9b097c7e4216cf79ca7c9c85b1b521978811b6529358ab425e8912f44a4d7225eb97b8a71724ed2f2055a9394bf44255a5888fac53620240d629b5986f21a809ea81a1d4e1ec485624493b1f2624ae324ae12f724e969274b5219dc053ec1)
(br 89
(k 7 10 0x92a2eb133cf71012c62e43d2752d4ec113653adc4263e67843d4ec12b6531314b679293fe8612529cf729252cf7e8b12527fa9d8225293172a728e0f248c9652b10913d916cf5bc0c2534b848931ee8798e7b9c8c733e42245214945cc3d6e1fc94c8411329a1c0c4a612f710294c3d830b)
(k 8 12 0x109608abb0460a47215798e14b2de4725878f743c63ae4af2b409d2e6873187add270b09b2bca7948a70f7232961642c4967ea692b67a4c52891c2cf69b56893126142a73dca445b3dfa1fea712953b3c5389d4f94367c2c8f87b94852e1e7b2b233d5e169b6091f1093d9632933c264a7a1c2c2750d8f89bc96160913d9832594a6c4c5260b74b539318e85ccac95a3a9d6789294322652c1090a24b9a1cc6168b5bc0c2de0624c609262756f036794331c63c261625e57b0460c9e021128ca9caf25e8b0e646467ce55a25f197ea4deefb))))
(br 88
(br 132
(br 121
(k 7 11 0x1273d4a396667c94a3cdc25cd3499032bcd328f272d947262a4c554615e4bc2c69d1e42b926256a5625e1612fa78714e6571525e9bc2d2620c20cfa7b2cc419254e4b693a3b1c5195e2bcc73686d0db0328d6e56d571675d0974c913212aa92a626d498f52627aa2459a6260b2d3940ca42932f4de3a90a5252d0331e561ecb333e4aff)
(br 101
(k 7 11 0xa340c7c8f92131d7631c2d98e871a6a19bdef2f1022ecd337c5c2cd421c5064a4b931cde29a1b6630324a7a9822ee62831424facd030b0d328cc7978d38b9292527f0863fbdc0deb9a1aa6bb2621fc67508dec785a4c4989d5995e5d8a5ca455e173781adc699662eca323ed36092f09351d0e2aff)
(k 8 13 0x51d771340c1fcb55db3c17669d1c63c2cff3d8fb25cc724263aec25d72d397a64949fe077409ec40a7c40a52cf25212e77226b61dc652257693898949fecf8184dcf74724e9b93f97a4cff7da8c81847a2489a067b1365250347b3c42e86975d8cf0f64bc4cfb51816d3a63d24679ff0324214c653f88f9ea6f8792e25d8f0b59851c4c378b7030b387c2c338fe43c44c84debb206fb2267d92155e16974992904bcbd26b925eff69ab4378a31034d9be6e15a20deb350fb2ed06599bd3a44cfb0a367c0d1e26c2ecb334ca38f867a8e068920669ab421e8385bd5021465dc0c97a3ed37fb0424cb3858535270b3ed5e4a4fb51856d0c569eb293fd7620c9b0ff95a423d6524a6634326e7fa532510b9bd3606b7)))
(br 144
(br 105
(k 7 11 0x8fa942b6766f24cfb09356a6421c7b6089f2949365849c7e5e9191f79c34304ad539332913b499235187d89995a4e5e2743da642665622676936589312647d2e99126fb79ae423e49cbd254c92f4943d92549aecfb5684489f2d8f612e7b3bcecfb06b62a658224d4b4ecfb7983da64a31324ee8e20e3e554fe9f0a59da4d96ff)
(k 8 13 0x9b16d97030b93fd967f1e697035d2c9b799967da8c3ed4612343a8c93658a324d32c719628e7228d0228ccb256294979daedfe28ccb2ed721e6a324c996399c18f4920c4b98e9918e28c9db1d072518e51936b5798bb12e63bcc7f8f348cff508f33fd26a37dcfc20d9632d0b598933fccf1bc79a1632cf32ca3283928b328c49b2cbb8b8bb28c2ee731d1961ed4749115658cb2c849b2e32837d8bb1f679a161f4713da46831e624d76974ca7451886ad44d90649976fb5b8830f6639734d2168bc548589945cb5a3c8d9631d0d2e49192e991072518eb512685bede6af1765195e32c4ea4eb314394c0c2069b36932bb378a73ec51976994b90b1298190d275766f10b40e1aa70594ea644061a1bccf4ebed06c1))
(br 156
(k 8 13 0x18f0b44cd32164662642cf334e9e7d057a8e2631e1669a9c4bde62bcc7232ff65ad4579763fda7171e64fc9d5185d9473f34d263ccb7578af34c4eb1d96fb19e0b77348eb648d3b5993b4ade62475b4ac166913d8b73b69863947471a649857c8c9351c05f6264d325e1bc369a6993ee8e9320317256cf5d847d1c919eca3bcc48e0216c8348cd3a3a7c1e6c7419f669a4d97271968a8699969309389adc92c8e5245c49cec60b4c699964dc8e0232c2bd6e65931495828318265accaaa4a4960229c9998a4e170f12317ab324e1633c9308324e4a20c98a4d330b5d92b040a4d5a0df0d60cec92c8da62ec4c93b60a0cd313256a4df61666990e20cd337cbc1bc81419670b13b87898c34da253473f9314ed2b63a4d96f7)
(br 148
(k 8 13 0x10308f99e06879a610d52a2a497bb2c93a1e196798189369ab440e86c10f29f8cb5a69e7d1035b89328cd3568f743ca32cc44a870334d82a710b5d99669820e1a1b66291bccc1818d348c65a4c48ebaf3938b787a6412737a98b706f659a6a50a37f96ec133eae0b726e630d32c3ea3e19ecf23a58cf3fcb73cc4985920d6e7fd9424cca568b74dc342cc9b338fb239f8528c18599f5709b81867a0d761ec56a4da73f1a634d0e2ce1626c8f18e7b918b367d2dee1ed2b0f69b32c5694f65c2c89a462ec9395ade1f25)
(k 8 13 0x1967ba3ca194e40d157da2e890bd1650632cf743d034791786a648a859c3d035b8a334d277990f45c7b912fb658fb2ecf313a69b2c449a7031970f1a64989365bdd32b91826588bcc52324665c961e022502cb3ce822266232cf392da423afb799414c596b99387dbcc98b2c09393bede665ae431d2365831df72379d262b010b9699f6808fb18e47d1e4a11e86aec27d3ad323ea36083d8a34fd1c63a4d96274abb0427e4e4ad6faeb2c4e87fd5c33d75820de43ad45a8de33d75971f13a27448cf6c79290d275824349d10ec70835286f60d5d970b818fb1f618e935d8b969a640f6914e92340d1e40d0b48d8f2509ada47d96d3a24648c0d1ec120221c6f85926cb7b87d8daaf13a9bc0c50a3e5ecbc49df62c2a6a3d6acb0a73ed1e4d5417fb062b19)))))
(br 96
(br 103
(k 8 16 0xf71214c54f031034f8a594b55e56a115b2434b96ab483106fb4bbcc20d422945ca7c2e642a17990d11948a429d09aa4a988fd1b65290d2ca3becf650e16a721a205729f81a2c7988317a20e5afb212f34b8fb7ba6c84a3e2127b508833d4a10ad2258a227294dcff509eb0979856ca4a726a98a4e948a123697092528c919a5a2e06a321650d29466062071915a819bc9ca52a1232466261029d1eea585a0e4a52c909b62e12ead274a12061fa9728e275f09d8994b54e1683849090da7fce521109928fd98af44850d41cb4a3a869fc0df6bb)
(br 91
(k 8 13 0x11af31e6899f6a32328fa0212b45bccfb6284d9070948616af09d29d6613ab385c3c2e44c52145841a8e127da262a109505129b8f8a3a2c9492b47e128d0fb13b09a39ed8a22c224b98a9ed410893dca54e31446a7498a830d14e0ca8b6284353645d5d4344ca45985396d16b985c0c4565681a262066f1121dd8a8d4e88190b5e885c0e3280a24859651328981b16521e4629128d7f8fb44c9fa76a3c0e1abb)
(k 8 13 0x32c7d88d65a8c1972962b4c314ad286521972f2346586f819ee32bb22a628ff282b91ff01242485730b458628815c9ff1509aabd730b84886cc48a9f70118a4369e85ca54a146b90a3485721462e6434144c7c2e55e434b981c2c40ca123e773d546c54cbcc5391f45c5dbec5da16a74489d21f0b216bb4c84093b0b45434e4619659cdc69a764a42cd386bde720ff1525e4fc7c87c2c3f8734491e4e9fea111e50885cdd12409031321032541c2cf34ebd61229c1bd1e7faec478a77fc545999685891bdd1547a1a2edfe891237b87b1330b27eae2ccbb27d229d8c8a706f5d93a53c645992f2067b42d4e10bab9faa78c84ccb61a8910b8186f10f40d273da16a7598f740cfd2170f1fd9644cff0cb0b5da865213a7ba16b31ee87b2c85aec4e9274fb4c599965d9a71709da5a16a711224f2f8cbee02bd)))
(br 92
(br 103
(k 7 10 0x3ec849264889714349bee42bb13148606b71095d81ed4f4b2ec8b818bd40c9f9ee2633f81a4df6fd01272b2dc24b5818fd484b52920fb2bab8fb4ad27094b842a932112e256595f72150cfc4c52127c84aba90d9526242652cb2b50c9c13f2b2dc0d16f3)
(br 91
(k 7 11 0x46bcc2d88112b79d5e2a7ea42af07939931204b624616e76a713b0b598598f69d0849330b39a4d970f02bd26818a8c51f69d05b849167da4c2451655e130b091948c5226627ea9cf214e91123190b70914e43d1229e2b410c5849f64c88b53cc51b03040c555e45606a3)
(k 8 13 0x81cc44bc844244ee7e95c8498c9d2e2631d11295c85a69308b24d8e51b147e89728e620cb69a241132b6999635a5e431f031d26978484593a256c749a5e430b057c863e1162d55f2123a40caf90c26162068b2bcb55042ae519466a11e5696ca340c262a52caf48457931455172780a7c69828e5b98a9c8ca2afb2ccd37e8fd42c7dc544e8b0a565b4989d6389712bababcc785c243d9f62244f95f4f3ee2b017987f21e7ea247d10b40c24424653f884ca487acc87cc48c87d95c5526a110b455014b885c25013fa7c21cc77d8949ed318484b9a7314ca7596bd)))
(br 128
(k 8 14 0x19e232f75ebec4fb4c52c9b67a8c5d98e276bb909292473910f949239ca6c939ef19096bfe2a4a47d96a69a3c9d9393b2827d96b2f7ba1e43ca79f469c5c479feb59ca257acb2462bdf62ec5190b3ed5e3ed7689908cb0b39c8b394857cdc53e732944c2e1eb717a2dc4fad64227414e929cbfc5eb1e2a08f4fad44a5eab39387a96a57c843ba7294c9d422f493abc5b9275ed045b890c355efb12f25a9cbfe2a16e73216819088f93ad512f3)
(k 8 15 0x40c65c54908cb3ee2abb1237b8859770317624d8ef74c8bb2744ec9c5a89d24df715126f76591f13294a2a932067da9c8aaec7dbddfabd1035d881acc7f93a47aed5a0b58ac4d0351b3c7a9122ec4093a63c2c65a524bd7621e9d1ce16899890b2065d8cb2ee3e19689a07319484e92939cc616895b84bab40e74144a62c5039ab52e1b4bd31e630b7985995e24d8f0b0ff4fb147b9763ec49c2c97aed323ec1ee6259aedfa23e89216b3044a049d24ea69490343cc785cc4639fe9c90b3fec315658c72062628aa4d8f0b79af481869204b55d87da4c81acc484d20f685ce52f40aed5a10215a32a057627456a04f713518499fca311240d3f484a39487b0f6672066f4e9feb3115409feb507bb09318183dd2d2ebd79b3d4309))))))
(br 128
(br 100
(br 121
(br 77
(k 8 12 0x4248b12318292ac4a3c2c7b90abc2bd12528732752912a52c358242c859630d4bccc5a85a95e3e45d1f7ea123047b07d9ecc1aa96a92ac642d3242929211663d89d52c966e485332ae84a66f53f499a7f25948529747b276c11524492a5a8f64dd4785da452982294f66114a7786c0c5e8cfa494142cb1998b14bc69c95412b2a0ad63e116b308d398af58b04a085722c739b8b5918bd2bdf689092af4e6cf5b8af15f2106fab9a642d2f5eccd3b1b)
(k 8 13 0x3f6822a4b92c6661dc2ca8558cf494a36f5848f525e85a0d6a971237d8b11f6a53d87b25a92c2d262d516c709524e06254653d44a60619636cf27516b711f12158a830d9d85061b337d8c18585b11e4bc6cfb6987d4943e94a4b5130b13f90a4efb4992549d1b24e8d95c8da344a5830b12f414589491b96d3c91a4e8dd0413b550ca8da9642fb2365052d18242cf4a0bd64f091f646e9a52a47253dabc4994a12e46cb56a2be4a1172710b84a5c5cabc1ec3490a8b4a8b11ad2f1b9e896a4e31e3649d1b45a54fd237170859e83395cc796ad5124fd4b27ea5da557296fd3fc42497a8f2d85b1c5554b458b54bc6deab3))
(br 126
(k 7 11 0x14a0893dd2d4f030854f96e4dd9e1ed1b0f6204b99da4c598b544adc8db3e0614e2255e23d4a9320644adc8db3df62e48d8b39da7da71d06b2255e22446873a999e9b5e88927af5538af0cf39a6c93a4df60ce52c42943538d8a129c9f9dacc539254fb05a717)
(br 96
(k 8 12 0xaf2535715f2115e48e431b24b0f0bd9e8a5969292f64a45cbd7accc4cca721e99c964614b0d2747533ca18b7abca486a5a9493714abd067a9a972992a6e170321a8591b266ff42d1646c97c3499a2e91a07254dbec43d4e46c8dc5c87a3725919292532121a496530343c2b9250ea42cf55e4f4f536c6e161eb1b7facc3d93e5393329e3626687a6c599ec8da7e4a13ebd21490c9410a574cc6f4d84dccd3e494a153c6e2e4cd1b25a4ce369f1219d93f8dacdfed3)
(k 8 13 0x43d0910f91b4c17b2333d3624a9994e27d6b233fda640c45c4fc2c4b8bda9c8d6a0fb3dc8d5e9b04fcccb5918b12d499a5dfe1129f26e2ed309f5a9417f8b54862e242b54248b92f84d34da3dc4fc2c4fc5d5e1ac35cf49b16a8ba24284f64f936cf8eacd0b1b0fb57892a6ca73ec919314952659c2e1e02a6592f50a734499e16a3199c2d5335e9cca79f6af91a6c1371d2d92525426e3a859082f62e85a6c1cdeaa787ace3646c9da2c2433b4fcf612a8b266fb13b45936b5449663ec484b59da2d9f1d24a225164953624b2143d6620d4367c2c29d255989fad4539f74d16357d538796a57cb7254dc8e06b7))))
(br 121
(br 105
(br 88
(k 8 14 0x90bec9ea4f0905193e4bd05658d9655061a12e538ea144d891a8c9b48428d733d3e84d9593fd2f1b0a6abccb32c85f609f26e367b266939593fe369709b65b0613551094f94624c3ba7ca386b148d8936591b4353646d27044c6e924353665cce121ec930ff658f69f1129e9494e69e272812a682a31338d94186a6cfa26c9346c4992f272b25e8ffa4997337dc54436624ce2a2849d1f6935785b246869fecb2467f9267b4f89fa2a919f451cffb2bed464fc790b2948f323212566365661a48d3f949b481a36919ed372511d56457943150d72310e7fa7a86a254648d3e48c4485d8a89f21c5791c6c91c3536b5)
(k 7 11 0xb508f32c6d25d531d1ea455125093a2844551236aa5262a51d08a9bd534124e8dc24506364ce2a2a63afb4b89ca12a11417a88f28e46eb2575aa248fa3625e82204978eaa53611e931262748bc34a6ab31b2b91b48cf6891f62d899bed2649d233dae55e4c49cc8c4d9093da367fa84ac8cb26e2e3fe12c129a48e8220d3a26c36b2d26a9212535414285b1852a46dea46c2da3cff2669d8aa253ebd))
(br 125
(k 8 14 0x5cabc44c6c14f67a2c44a8c28c4a8a92062aaf44ccd6f1d1496084ce2a8dabd124dc9f92157c3434a16c715f1bac845b1c4cd16518a31968b5a886ccd1b578b563a24a193346d2da791ba4aa63aa508accd2622b494d9094551b23646d1550a6d2e4fc53e129286d18e2aa11159f9822825ac348ebfe1210b41234b505b8aa863749518448eea302668931c5546a111593b2d8e214975352503da95238ec9c6388326eaa508c75a892a84f627692d649324e9993391d5454a953f32c844d8573dc6c1027b26cae48d173f92620ca32929b24e671557ac40ae894d909224408dea93991d09d2e63b2719e939673fe671513326ecf4dc6d2e4350b0c12a48999a6c939fa7b02dae64e2a4891130d2e666935787b0d65885c9ed3b6123a3da24af1525893a1525cd84d644a5d8ebd)
(br 90
(br 88
(k 7 12 0x40c86abc8487fc252e49d8e12d5f4b20686c2c7a8af4dd0d3fc22b09819ea6ba58204af9cd64194f5226b28ecdc24359448f5548a12be73232125486b0b635aa456cb66344d0636a31270449e6470347844c8d8e23d5ecb09f95f238a84bc2492c0e6e40c9712e91abc8492357a8e1a2242dd1219d4b372721123898e829727a2bcf21741eb75448da49a48a3548af9cc8e369b)
(k 8 12 0x2a4b9081196a944adc1468d9372325d52102a322d721949527a549234dd462551a26ea340a256e12d51a245c87f96d128d67c7453c9b32d524b463d25121427921623cc746d378ea26b2a525a26e3625ca0a36f52369b9c8a090b12ecf9cbd49b508c725c3d51e48c8e9bd2ecb14a2364b4ba6d5215f3b42c16cfe2052eb323a9185b939fe12f2d63b2c25f092be1a425039b847e2a236b66f11e5b94b2d09cd6cde52949474735bcdc5663a4e51b238da6d12bd))
(k 8 13 0x32ca30cb26e665cabc4f96611d65ccd5e51c9c59889548fa28c4f93a3f95ecb2529b998598b335996a94a64b030a48f594a6d22214f5112bd18244abe66183291eaa91825494f818b17a933579f5471b0a51364693e8eaf4b1063aa42a4ca1966526e52c15288909b37aa57b2d998af0d6b90898d8a92e62a2c71511254cb45c9531b37af4b1a08a93043fd8224cff44af612970b349860ca4ff46899ca445b1d4a196ff1664da671b0cb295122250b49b1d7a1fc3da169322c58a8c31d262c546474a545dcc22d4a8911d4e57a2cd0a20651ac48184533e36bd9290346d3352a6c1f41753e1ed03095884dc7d1746c18f4d92c257af59b8b10af929ec4b9295798ecb1335287b0a563b2c28eb645d671b8aa240af28e527d5891b5ebd49485717a58ccccf8da6e46a1))))
(br 103
(k 8 15 0x4849294b1923ab51424756ab31259492d4b896c756a4dcff4a42c4329a47b9bc7542a32362947ebd428424d225096252a0e7e2a677258c853d6b1b13b9293b7ec663b030e64242d56f2d5d88c96a7316ab38d8c114a5bc644ed435bad6070b0bd284978d85396ca123ab5206b759823cff58860a3453a4ab194d2c9b0851259f8b1a7c0d1a1531d14f4fe06b15a88d4742d5252dac5431b51c8c5a96e3dd0326c8da068b6091b42c8dbfd7646c4dbdd0322e97a06bb588f72dc7ba0645d2f5db041cc91919771b3f57a1faf710d2e56e7ec0c23442a956a5c9035b8b10c647a85764dc6e3afb)
(br 127
(br 94
(k 7 11 0xa12d42d50a978daccfb1f6266fb5b933266fb60839bec318634cd82970b596a327da3e36bb2124258e48c3196639a84fb0bb47ad636cb031a3a9727c3ed334b844a74a15da3e362123d46399c6c8dbec8dacc50858ccc37c6d2e2351ebb02dcce369f60886ced23424a5847ad6471511e55c914fc6d96d3)
(k 8 11 0x3aaa42cca38d83d4d653a8e468d176196898ead45d90951851c6c28d13338ebec7d84cd76fb5b8bb146fb6085096a7daec7db1d96182bb16e176a160bec7d96a5d9233ed8ecb8a86318e45b2c4b860a5cfb99aec45942116cb5aacc4ce464b919176890d6a97d865a3ea95aa8e36a51335d8bb04ec5492c250e8ba8df63ed2311731e471516a7dc259648cbb0b6918854bacca4a5210f3f1175c4b7155a82a4818ad051d7d887234cb2844ce52f591a8e3645d294944b85b4f93d5993f455471b13b9287749652c118a5aa4a8488715b9ea7e364e44f953418ab2da6b1))
(br 133
(br 91
(k 8 12 0x5ea6c6714f4dabca089192839a6e6703176305232ce364dc9123b57819032bc94b04a599852c0c495229987922cc1abca507190a1c8576294bb2be66fb0abc0c8183ac74bd3989b91c6d1208b9b95786c0c458894dc6d4ab50f620457976952a51259885106b5282f51024ec9426cb38d89326d025c87b4ed3562152495034124b590793293a5a50254d354a24c13659d54e657889305768d033a25361768939ad48486716c739ba0d7a55cabb042cc934ace4ad89b99a132d10649881a54f34d14a4987b30454a94b33cc96530f)
(k 8 12 0x508a09bc874bacc8da06294578875352981c94a6bd6320a6a53039294d7aa6c7aace1e21aaf7db0446d4a2bc94c0c37c6cc78c8b510f1b11b4a4c7378875ac0e462ecc77d894a4a53e467d0a129566107294d9bc94a4e1ecb246529125d857c8c972d56612640aec7d92ec7133143259196b0309791c6c4964608940a6ca52b8a1a66c72ea92a672949c3d961314e61ef5207471f69289f268a74cc8790f2594c8c21e838c88394a9582bd))
(k 7 12 0xb70a78784f96d42224855ac6c285262d56e608225666f06094c732ccdf0f8daec0debb46d422ec16ea9224e6599594e6471b5a8bb1cc9b2cc2669d46adc9387b2c4d97643c29cdf1b3992549d26fb1364f84d91b44c5433a768dacdfa10eb309d4a6d62c5598d90d24a99ca499c6cde9b0a61553f4ae99d66369f60829b1b36894ac58244a6c19d36871fa9983aa461a1dd3a9f1338aa4d96d3))))))
(br 132
(br 100
(br 121
(k 8 12 0x95cc4af11ab72b4579425c92f56a5c2342b64e81d06d62b6b6b3065102f55786115b2d9a6811a6a1568d34ad727b086cbc50d9666206b90b990942af3d84365e46ccc3e92ab760a74266c1578ea5a82e50a9318225c429ed72af9e8af31cb39290d46c639ec2d8fe46d8eb313d8d85d43652977aac4284b922d8e15b49ae53115a98cb4569733d1622b42eac652f54b93516e57cf48dbd582075a5972af253030f64592f1b24a4952d569437ab1d670b0b99ea622e50d166133215cd95261f41ed0b4b89b60ab65a09b25e370d2e57a1dc832cc95a4e0608d2568d9ec46d670baa91b4a663350ce459030bd99a97653fc954249c4588b93cdd0d093a16a59fd425b8859fc732164ba855a1fc9758ca5eacf)
(k 8 14 0x2527b9295b9ec40d627bbec13ead5884ad2658cbd2ed30b7818b18dacc04ac7d4ec1698304fda5b4c0c19ebd54f1b59c5c4cd82539f625da640c92a3e9e93d58c6d66ff026d7a4288550c6d6615b293048e8a5cacad3d652b714b9492959c6e0624cbd3dd1b237033fdf6cf08798e5c9ed32206952e487bd56e1729912949ab52e16e8b1294bc968817aab4b79985ecce369b67850b3c4297a1b5ea3d6061ce1eb721e8d83d4a1378a13d9fcb12ae87a4e524a494a4297aae1ee37354b446d5f3d3a83fa7c9b67ab56625423f6b44c2ce3f291334d8f746d0f59af52b3d13726681a749ea631b4a5364dc8ca7b1b4a5673511b1cd362d69b5e9332970367857ccc2d881a2e663f95f4b1670f94c9443c81a67372669ec6c87a36b326bd5830b))
(br 103
(br 125
(k 7 11 0x9aa64a11827b8c12dd76bd27e5d88a850af4b192a3c49916b79985ed345e943358dbfc142b5046ccd26b99a8aca5d6216a2b2a6c5666975ebcc3dc54ccd264ce0646c5c8c52e65b3340e420bd4dbdd1b11b2668f5eaec11f3392a370358849526f70498f75ec951f33267033cc99a0679c6d431d)
(k 8 14 0x7b8e9671b10646d670b0b13288b236a362a4a172971fc4b8c53f8812dd5c8e91a56d1b3da8cbd9a828d02b12f5eaf3242799131335dc2c9a97af360822ca362bcc2ed8213a949feb37985dcd4a5976ff51a34609722e5293fd76990bb6085dbfe4a45442cff3fc95e6bd50cb451a26819032ee162ecff103599770b58899aec5dbfc20d6f0b5e848576990bb51844aed3246d7aa12064844689d5eccd7611581a3546c11664bd214cd7640d46b19a850af492cac2c4a192c0c569335bc2e3b192364756e1ff031622c5422c5fe8ec6d4640d0b0bd50c6d6610297262056d3616ff23697ae642408f520c98a257a9907fa253225e8f5ea8420d321258caf51e3fd46b15d85ea042e63a116891127aa0d33210834c822516998e8b35ea843fe961ff4b24a9ea6f1b51ac5e6b5))
(br 121
(br 88
(k 8 13 0x1966531451d3f4d87f28cf62b49b59c94a690b103294b8813dbd44d88da8c8326c27a8f65823cb70d284f551d2e2a10d4d91b5196c7fa0c3fc2dc35474b08f658f54f481a374d4d83d69b3351c7ad6d4737448813fc4da849e9370d083328c746cba2168340bd52eb51426585ec6d334b845526454f6b9115476670d0f71b5787d224868977f9dc3fe4a0fe818aa84ad8b799abc1961a90a4a8aa4e194972247fa1b1599a4d4651c62c743dc94448f62854649d3365c558efb12e224c515a62ca42b5031b01ed0a815192624d2eb91264851b4bbfe7a4a48da6694a5c24d8b310974294128d8ac18691b4a4a389394cc64a13e555364b97415f3d4495a2b34929295d55428112e146812f526b90939989b24e2e24e5f0d0a1368c5225522850256c2b53665ccca7cad27290978d89332e5e16cbd1f69399bfe2ad3)
(k 8 13 0x8aad4d30b35090b31582304224a1609731511260b16828d22a628c55c8891a71508dab4d38ab15431d11230446d4715040cce2b1d7dadc17297475f62bc3d996ad304a115e25d315cb4e52146a12826986390a7a997415a88ed246396b3550a24519f61427f8a18d9eaa369b058a15ea111b4dad5311f6c10931cd5a4d5724a5ea3d53d5aa5e169912d5093525cc17d8d33ec69cc41f68986d0426693a0893133a0abda6b921a7f8af7d83fc7f44a7da6c10d31a847b4cfb8d9337f8cb6389b1334dbed3a1cc9731cfb0ff3688f99b4d260c79588f4dcb47fd2cd33fa862a4c44d463c9444bd66ea1112408a0a2542b515e63bee16bd))
(br 127
(k 8 12 0x60859c7d0b456828d10b28210681cf69abb10b4cb2d12b510b4cd12267418a982fb1762ec49a5df62cda61a65da3c69976990a6a53032ec5db4d6624c69a6e894662acb5091b32c998fe4ba32bb08688f92ccd76fb099c551228576d360af451894c548aa8d9605b8ac6c4492ebb0a38ab2d6a13559c6c638bd5dc2c32e6a27f358d91d2173592c0e3232c9296e65a0c4bd2e2f576931334f41ee4b659f98227e938aa8df632d1b0bb1ee5e1ac7b8da5c4dd964f55b8dacc4f92e498fb1434b46d4628c518fe9f24d971514622f4923665b15199a87b10ea323e9987b97a5e1a28c21cca9f92b05a6b1)
(br 133
(br 94
(k 8 14 0x21e5a902b30a1236890b58d8b563cc5361027b5d89520c63a4aa10b99a9ea9749a642864a27c99a869a1429d2e6622844c92ef5a09312e4b1099988998c8b392a866a16a4bcdc285364b9670f3ed0213a949291eb41089548f5589734d3cc3c33976fb2329890f7a9315ca5c9886d9a9198a9190e69998f373eca7966a6c3e4aa149b2c8c9ea46c8796a73448b31f7155c8b33ecb5408f53ec7a9730f0810bb4c9cd12b598adc2ec9acdd42106f551c41adc8d8509064bccd3b358c8cb0f6bb16eb31354e84e977254093149652838794709b92a0441addf6c1)
(k 8 13 0x49a24b3115449132ed2a62b042bca6c3d2659ae43ee2a59824e9afb1668d5cc744496624e6220d83291269485da348c8bb1ce1e831021ce36b54484d9768d23287a528360a642dc4a55e1030f7ab042dd5e13a408814bb05eb332325ac0d3612ead264c121e7b102b75d88ca4ac70879774d0db15509294bab47d87ad361eb749863ab446cda63c6425e360b71bc938eab6aa2b5579a89347c56a864a4c5354951b7ac3d6631459c94a6c540ff2981a3626529ab89363cd43d90e18e6f59837b1d2627c9326a49a75071923626e6e63ad429a814a49d4189287b9aa856631c0db3733c5c62a4b2907f3293a196525c98f4d49c3c2750622abb49bed96b1))
(k 7 9 0x94c3e36b321e44d315a90f2d56226459bf54228582bb1664ccb149899c55420b744aecb35ab2c16a5da36894c9fa112225629b133509628711558a7c58933988a6cce2a93658456369f22a455629b1154daed82d3))))))
(br 122
(br 100
(k 8 13 0x43c10f45e633d14b285fb29538ff4a5627bc6c47ccf5ba367f8a0873204c73d962ad14e67bf408d4ca2d9e1259fa369153891a085b24562b794c0c13e86887b067a94c6d4e7b9fed30b18d899a972946dfa2824999e58ca6064cca08f70327e9c844c0e831f206cf2624ce528dac61af324a7b8c12ce1e15a609e679968409833d11b5999e38887a6c87acd824d2367f98e1e6599831b86a267246c5b858d5636b333c8d96646c9ac18c8f30c14dc3cf731c2470f31c44ad45a87387a64a9ccd362dc7b2965714e5e9e68b9b5671b988cf2bc67ab492a5a19e8babadc55c92d2d6622cb367bcc2cd5af713148d361b41cc8b5ba44c759c6e530b)
(br 88
(k 8 14 0x10b11b85c3c2362bc1063fa66b33f86ad5e646cf31e68d976a111b519965dad5ff2121640d217982de072546c8d92e5bacc4960699b2c99a36297254ce06f3099bce2a19f253cccb24aa1818152a74cd1a4cd42ff8da8e472905184887b23c835dc9492a8e5303678bb454455296584fd0f4127f2992c0c32c1ed8e4bacc25e924ca8e531b7f8831273332c4196632e669d31c3d883244b55b90d275825046f264418df332d59703093578c11fe5c5294ec95061416598283488cb5a98e176c113e5d95e63b2e671516e6584deb29ac953a63c3c4f8aea6b334d97659c6e1719)
(k 7 11 0xd32dc2365209181ca616146bb1293fd769967869996ff10343d6e126911333165c2c3fd7669867c0cd31eebb4c85dbfe3616669976ff7ea857b191a667881a169187fc0c536070b8cb3c85862c6cff509a6f34c8f342c276072304dcdc4bc6e170f1338ab4c0f30b9184fcccff6991b2044ca761f3922e2ec8a976d37f829c9d59976a114ea093299a5c1f49981a1e8385c657ac1)))
(br 100
(k 8 14 0x79a2eb31664b93ed3097b4e2e2ca5a95c8d79a6c698d38b90d0af34e1a595732179903282928af8b93f09922c619fa4b4186bcc508995797248535494958da45a955ad394a4c226822e642508b98f9212842cd432594860a36fb13d8dacc5c8af2851b4354a5990d4a582d38b8418a5a5ca42772981919233294f636b37fa9c3ed4215a93b0850b4cfb8cbdc4dd228c88ea164289890c75f60fb90a5222cb54b860cbe670d0894b96610b373ed3694c6de623a6515f52cfbb2ae449ab4a59f6891ff1915a2b54a0b73298319126ad92ca606cf)
(k 8 13 0xd3049b4d431921e7d89b2eda6252bb8cb0481865a956a29ea14845d98a19632d5a1ed42bb31450af652c16991d252456828d2e49930465946698cb2862a18ea149860c0d4e534a6d1ca0c54a691b59ca44a54265b0576a50cb34d8224e521a71b32e2a4a5152a625d1ac15daf632ff2065d846a3ab311a4caed723044c8bb8e97b1317a45451966a594c6c484c1a68459665c8a360a365222c5aae63b038c85eb0422e067b91b9085e8454f29322e07312068dc85731d7db3c454cf5a88eb3df63141328b67ad424d7a628bd1272167bec449316297ad35c84c889294bd8a89927d8ad317a62852c84bd67bed82f3)))))))
(br 100
(br 126
(br 123
(br 97
(k 7 11 0x202b94a51627596a51161429d3d84e9ed57131354bd2752bec1ec63a2c528f6ab8993f43c5ca532f7dc441ee3e1829da18c1274b90a14e983277dc142746b0b931cce8b21a10aad2729aa853a7b04293550a74f6ab898116ad4653a21445a75726710d54b2e66f9)
(br 85
(k 8 15 0x3ed1b1535a94169858e43374edf6424a7097a08cf4fad44b91e3da2c9f921a3a764ee5ad3898852d53b05290a5498e5727d327d8892cc93a5d6b538dc44119446a6b56589dc7c8ca1290cada64ac8cc9df705067a0d6a5251f405a612e93047984a0a154a4fd2ed3958930894ad0f39d4df6214113215aae44b5214e6c2117392144b88f30ad692ad25a9cc64524a988a42a0b16260fb2d692404449614bb1683538dc742132b65846682316132b698c734c3167a9ac242bc7d23d4a1f50a49c7d0a6a962d0626f9)
(k 8 13 0x8e85aa7c7b9784de22b567c6c638f60f6af2d44650544506a53053e2d44050a16a5cd0e228b6788290a4ed4aaf1215c95a54b3d26fb0a525ca7888a77c82f5f3190b62e4c7459f7110bd0534eab52e599ee5e03090a45cec90cacfb52ae448497897aec4676959f6ad49852a9b2b3ec80cec4dd2f7d8650c242a3e771123e465f69d860d4e57052320bd52cee1a4bd2b62be53ed30d35293a5a9110ad86be52e0855ca94ad14a9d10d7caa44e89709d8ea957225c9d568a55485290ab921aa97cced261531d1168496b271525a92e59c6c52862aa5218e886a32a97cccd9ecb)))
(br 103
(br 96
(k 7 12 0x99889c4636fb044a74a9458731ea8b538465523f8e73327a97a6a29280a2d4b1b4d87a9334bd355ea9c7a84be669b22e1aa5087998f6ad0869a516b54bbcc538a720a2de52fb419290ff8c8a594d2c1ff19404ca0d2b544c848cc15170314a4cd5254c29553334d92713352a2d034f815a8ca75e72746c969019aa530311a296527cccd2ecb)
(br 90
(k 8 14 0x25e9712f4bd2cfb11b429339d827a6939c6e2225c46a5ef520290a22445018da1486a361c444a463215286a9cb92664651bb2a264246e22697988eae488a3290bcc465114851d9d8ff47666b70c522642476031b81a2c4bd164ec4591af38189907343cdd4b26e2f4f3a59ac42a2c4f5164888d539654053d4f96e36b314b899213fc2b6431d0569127325e4218c9f89c4636ab1224151e2455623b2199848a0288cf488a1c7fa3b218d84ea3b3314a4691b8eace06485112671d24e25b1f81c152ecb)
(k 8 13 0x11b40cbd2429d23681a664bce23e9031231b22c979c47db29d459a064b90332d16a527a88a42484ea12e4bd171116665c854b0d0b38d90e8988999481a36899c6c203b8fe414e8b3116cb5299643251f610f1b5989092ef3087b093d888754948590c6d365851109b9291d42c8596ad24e7d92f79854d96559cc25d36f310a5294eb38da07012669d91b889e611b8ec860644c89c0c43511979292431d99a06fb498444e71b44d564a50122e8d92288cf41ad3e49c8596c5)))
(br 128
(br 67
(k 8 12 0x214b5699f70f152504b529d6669c6c2ce372f1ea658fb87839b2ca52a4c11965392f5e982424a529cf554ace3632c5093b0ce0c29b3fd2d7a52d96495354f50ab313622d425385ed2d3b32c5656b1b23665a74c226f1b39b05a7170a925e1fd86c199845a94a0acc308e6c114ea0aa6362cca5166b50b69f937274cec18194125e4651ba0ad52e0d24447acfd4f3da831b242a585296a54bd6372f638c113a4298ab909f9b636ab0c760ad5a6f3)
(br 60
(k 8 13 0x11b16f031f6698d3628ab5acec539867dcbc8782ccd39da7cb78d84f92f1b236fb97c44282cb2ad6a2accb30c6590f4cd86a90937d93365abd4a32c4294a53c6c13644a14cb29e36b5236af598f5196619941cdf661a9d820cba9a7632e9646c4fd2d0ab309b9cd6ac169c5c92a2ea68f59491b45c8dd35114a67a14a7aca459c944294a49485294f7210d314e15d0aaf25e373dbb860ccc60c9d860f54690aaf166b51523d4895ad2e8214e4d96645ad42cd162ce36a925c25d4a84a367ab1e5ef3)
(k 8 12 0x2dcab30c628b35a9a73b19632e662accb2ce3632da7170c725d5614e9d25cf614e4b9521ed8ea513659ad6ca2d4458fe63a9586f31125b8f68f85a96c97538609cc998a953a2df66188b2cc538a793b046193659aa4a0a129987ad2c5e9eb1b53a5ca38b3ad87ad2d1b53b1de72f0c1999a68889f166b710a5c8f512ea560888a345992f415abce3630ccb14a598b354c6c99abc52d66d38b857ced1b09f2bcb59dc0c658cb8d859c6d5e69c5c4490a22e4ba4a9d18263a94d210ac725cf609d2e54b3361bce4231ca925cc33ec39842a2d6a1671b548869733352c5a8a92d5eb1b4b8a925c2a49d296334b14e429523d52f1b63bce5e6b)))
(br 98
(br 105
(k 8 13 0x50b0d210937d8ad2ad8711044d86a15c89922c3ba74732228555879bed5e48490a26a11218288f898f2ad0f37dabc26636898998faae7e7b1264151720af357882abd3e45d2922e5ac448bc844ad1b3990a9f91143d131ff1badd05568919621d4245e829094115e65c8422c79a0a434b27855bfc3d9972127b1130889c4451d3e7f92b61c8606a520a2271155921283110812572182a271d9d92109390c14a091b8494f119789e98c6b1421fca09112861290d6d1f569ec4de1256e82ab7fa5c4e4a4cce2e27229e6717408bd0bd32cc2a5a088bcbc44a5713508852571314f2f888ff0ff899ec4ce2e7fb2e42f9)
(k 8 13 0xab0872ae2279b0c1e711558ab2422ae228b618a0a228b099a371745c8596a50ff54d13558ab27d1d65a5c4588b2ade652c55c9c9593d55c3c339e68b6186191f45e7a90ccc9ec3d96f9088bcc88c0d162429d6588d9cc445212273fa3913ada2d562225048fc4626ab156cb4bad42dd3b90913888a716e8b828a52dc829ec16f81cee4244e2256c93a962e49d3f4260a937d91113e529f3172221f7119d9f21338ed34f95b899a7ca5172f98bc8440d6e49d034fc15963e44fdf68dc4447517a189dc44adc5df68dc849591fa18937dc144f6224b9f21ed1b8f911474f911f0ca44d6c6b88c6d0b13558409ecf95049c8fb116ab888559f73913d849f7113d90d15b3dc6e822825b27e9ca7aa0aadf3130ab888bbca4419567dc44f647c41957277cc15e6af))
(br 83
(br 158
(k 8 13 0x7cb0cb307fa231b59bd421e8dc45f644c39c6d5646c7aa2de60678d8f544516f3528ab088a2d1b349eaf34b819c7aa5e36f359ad47d8fb236b38b941234f91ec0b540c9d124854afb0b55c85aae6424885a92c7b408631027b8da5de6af0b32962e25de646c5292e4adf2f35789708994867b7a1a4ba94ad4990d1031b7a82961a2ad12790ab44ad42ad133916f558892965244d3b868892cca58d98495a36732365592f49a5e22d31f64844852f0d46de60fec320a21b334bbcc4353e52d864a5e6d312e69c6e3e43cd31f6295a70d13e438d33a8799cc975a94b1b8881cc571edf6434f911b569ed2ef35786991779c3443e226994b79c6deac1)
(br 148
(k 7 12 0x81c35251a634ca961a82f51253d56630c18697036095969a1c46d664b8f530c46d42f36388ca1aa5495824945090d25d26a5222f569cbc52cfb86a6a25d3f30461cd55a05d3ecac63a244995ead1867d89340da6b90d34995e52e070d52c84305f649cc71f693abc63cbde60abced3f52e324ee4ac128e7f96f1d818930ad49cbda61e46d274a534c40d5a1cd4f52d4350b058705)
(k 8 14 0x1ff2107fc0cfb2828c95b90bcd6a46443438d256b1769a2440dfe21a8ccbc568695ac85e697030c34ffa084b91933bcd031e6498b2ae542d322e79abe42a5061698f561881c85191193ee4225e5f1b025a5e5e2be972a4af40e430d79889d0481c85fec11552e52545c4bc650d799862329d0af89c3424c8ca854ab969be487a368190330d17a58c712e445671b1424358246e22d3978f90b5294e30d2222ac7b9c8f95c8931ec556723e66b0d0b53093ab9166609f325b09942d67288a24156f9b09822acd388ab62612e609f3652247c9824b8d3449d48da1a24cab30d8e3cd5e45c869565cbcda6a509797855966ff23655972f3b289b2ca5baad12b518634e2e7c89729b1912e49d835579a764211231d571313f4ac60d2d8ec309d2ae4ef31829f92b52e430314a569124b8ad6393a25c895cb4e0b1f)))
(br 78
(br 148
(k 7 12 0x284569433f0fa4cd5a50a5c5c95e2850e3ed092127b30e43351432502e4af3dbcc54e4a7dc0c2ad1247d1d5687b5cb4c061a4ab64250b0e7e21234d73212852f051121f640ccb61c3469899a5d9640ccb61ae642a50ff8188294a92bfc43a5f17698ff23669a6681a1d960f697081a670d52a0a9b79882c0d6e26d0332c8fa06659f423c65a2e0a32d0343ab42a50e82a8586c1)
(k 8 14 0x8ca5c5aa244d51252a444665e34c9330e26a10f330d5227c3ed0332d6ab706f3ed6ef344869bfc5692697bcd2e1e69b32c8b9e6af1a665ae4464cb3e972c352c8415a5b2858621d961a640d3661c85fe2b50d4f45492e434a12a5035ba5e61c844f51a2a497979871979b0415f2545d0d14f565364b95f19798c1125466420ca8b89a85862bcb91194751350a3c50a144bb05a6f90f31e697414fa41561568465e6b54151222461ab5f218679cfc2ad12a51e6f948869cbc3d91730d568487b2adf313187055084155a50b0c8ba0acb1a661a2e4f44bcbde640cd330e0b1908720a7f31d86f96092740c92b4c659564cd2569bfcf90c169c5c16ecb24c4b9829b1126095c4bcbcf999827abc579564da94f99287cabcd38bbcc56a4e5c8a5306063e58e1850369b0e431f))
(br 73
(k 8 13 0x3ca270f40c32e1a55a5c445e621a5cbce423cc5cc0e0a0f70d08535ae4ab89abc89a062cca561b1c79830d4a798887931c979784cd2e81a9642196ab2ca6591744ae60ad31a6618c332cb33d4ad116a51f61f68d505e6af1725688b21c7925d4ad39e92725c2a4a1295e6c704ba857a5690d31c9752b4e5e15e30c79c358e436062e50d2b45c95a9721b0369a96421e6a51e624a1edf703a98fb8eabc8c912265722e43086590c752f30d4a29453e7697a5c494fba9a3a979873f56b4e0b29)
(k 7 10 0x2ccab113559e6af12f4162229642d30f39aa0a3cc799a7117ab045b921799824bc4dbfda7330f332c90aad5e26c9f2ac4d8cb2053e55c1432d3e4d956a569c5c1fe9725e8b897799ad6610e57a9479a5d9646479c8511111485e71b2224bde70d22227b6590bfc485fec74d8596728ed8469aa682a27111a634cf3b2c8556b5))))))))
(br 122
(br 96
(br 123
(k 7 9 0x4cd74b58dc8c8ca46272bd10f3da66370b07b97886ced3e27c7b8890554c2f47d3dcde46d30b3424b511e46d0f1197847ad4a1c459e07b4cabc39a1a8da5c418e68f85b2c818c78fa2213f1985a46c3)
(br 88
(k 7 11 0x18665ccc65abc998977998621679cccaf65cdc07f99c5de70d0c3858952669779b1c2470d658c74356607f4dcdc2b43fcf69642a3c85b1d0d61c3c12ea727a5788cccd092d52e9b798535598ba3c859fe21c9f919fc18e2eaf6594d4d49e98e5707f31ebb4959c6c46d6a31de626d1b09b8cbfc859e6c723631de74d3e9194251b3fc61966c756879ccc32d6b311334d92e48891247413ed7499c261b03)
(br 103
(k 4 6 0x99b2c2b440ad52e86bcc32c8b7f845c161b03)
(br 128
(k 8 11 0x13343cf30612a61ec30c3798969e617031233cd3626ca96193ed3095858cb082cb4c2c38790f1969bac32369a3c23eb582bfc8190943d0361919095294a73dc9de62135d1034daf482cb616c70f35e83f96b233cc25e4642c3fc8e4a95ae9250a7989b41b6a74d10b928ff48d0ebd1e685cb6965347996a99cb65e24a5a94e658a91327b27da7230731fc4492f3e92aa759c5c429524b87f2f6462f4e60d6a92f49f6583f8bd4b9344c8ae4f8f67959c2c2d52e25d661b44b916b5538a52f442add364abce7b1b)
(k 8 13 0x30c4b5e71b1fe3ceb282c0c0deb54d8ff599861e5054fb4c868ff18f05819118d94b1a72f9c863c0cd346e1225e1170d8187ca552f84bcc236f38492329697bce1ad31174aa1e296f381b0e663cc435870f12f3ce128792f48cf386b4c4262e2d49748d0f8884fc45a60ae3dc4497c25e71b9ea9c296af12e57cdc9a14b82abc5e92b33478268ad30c144b91e7563844cb427298bcc9617ab34e4f34b18e5952d4d4c22cb490991d6475d88cbc4ca2e999252d5332664626c970e6af0a69f658a70b51fe6e9b7988b95e3f92e4d2227959cf63617b251362a5860de9ba9837ace373d08dc8d3646c3ab1d6631d8695186137534089eb0d1e63c161e247414c45ec94969d496a2421a575755ecc44c9e72d449530c7accb541283093aa542047b639314e61a18f2d3a9394dd0d44c16070b)))))
(br 132
(br 105
(k 6 10 0x129494cb16698cbc4b8a74be3711152142c55588d2846291a8b5388dc04c53d84690d978a5a5e8d94a7aa724e53637014bbcc9592b21b337982ae4ef315297c458af9)
(br 99
(k 7 10 0x46c468955ec2c3e5262d5868f07b2ccf961858be450e523087bd0d413a962b385ab45995625c95a3729538972cc7c966253414bcbc0ad309b66e134751868f058585e96a1ad532f2361667b93a5602254a6c9d0311a56acc93be44ce1a1ed1a4a53356a5d62f3)
(k 8 12 0x46e0258d34296b34698658ca45e92959c2c8792915697252b385bdc598a9a7cb7818ab2dd17658931277727c39a66415264cd964cc99a4d1e08f629635324d56f9296264cb2b6524e43d8d73d8dace161ec93a168dacc4992b46d4e85a5c4cd27b0be42cc833a87b538f96288d80d2c1227d2b4959b6527c92985c1421502868854b9f2b179abc44586798ab20262b0c2ad8acb98862cbc315968d858d0d570b27a4f6164be02434ab58bcd2e12f4c53d8dc2c85bdc32c2667b1b8589ec6de7015990307bc2d324cd1e4ad114bd0b4bb2c22c979788b20258a5e6e86bcd9eb5)))
(br 90
(br 123
(k 7 12 0x86a1645b0cad2162028521e4f50f4ec992ba8580c8d5648d0b59c6c81869ced1b559016784bcc48123267a3c9d896cc656ab828b48ab96d0446d2e5591f3185b2c32c149535628f91aae4e246ab2ce3634d0b10b47b2c34e7621e8f91aac27a9dc8d5627cab59c6ebb11)
(br 129
(k 7 12 0x262cf12d448224f2cb98c2c5b9e70112342e3620267a556e11267c2d9647cc533d0b46444d050179d648d8c533dfe123a0ab4568b34cc6cb78590b46485d042364a5065b0179d2c8599e43445996cf1030b9c85398a67adc294976798acb98c1426d6e14a4bc650d7983ca369b2bd96b1)
(k 8 13 0x22280aac558ab59c2c446165752d80bcc7991b7fa0a8891b3cd0513d8dc454e1571b15a10f23659e70d1239cc141533d8dc458a32c91bcc157233fd96415e72d24679896bfc96c8e960ae15d0e4fc8c4f93626512ff11af39ec6e02d311b41622415115589c8d39eaacb753845b0c46e6288aac9184b9573182b2d8a46c92834cab2bcf52d8dc8c055c8caf1b9ec4461c16022471b1334f5114796ec31569987f61831c6e46cb5891b088a3689989cc2f637230894c4e6cb04e5113ca243ccc4e60893c9ce46ab0794495d4b51e918c70deab23d4ac323682865a366f3cace170f)))
(br 84
(k 8 11 0x1394a9630b0f3559012c4a759c6c79a228792346cf32371110e9ec3d4e46c5692d7993365c350f4458a25488c3c133234467b1b1fe3cc48e7b1b4391b3cd2b2d80b4c42cc3948a7186c598a021e71f046acc6d53ca5014381fd323ac2c52e3e85ce49692d49846d2c56c8d4f291e7014a9630312985859a2c59c2d5a216b316691aae364050f2033321eab0a599b0c379668ca5212baea6455b0e630b6589334cb308585d3c91b0c24e1631da624e87a4d9661869ced1b11f2355d7622f7)
(k 8 12 0x10b3cc94886a46170511b59a460fa7b24e162467d5599624d2316649a0b0b12287aad0af72164788da9c8dc2de615a978ad82c2c42d6642c3ec6d56f742b1c3cd4e4683ce1a415113ce7aa7156f73e91b434f31e682abd8a25e82a4c4fb146589988bdd7a4bc87cf487b14475114155a12263c4491c3d56f742b4c0f6998590b405e642d2982891a1648d571b2a610b4124616cb7b90b15642d013dd671b0b3858ab2948580bcc28279858ab142c37bab58e4f52f414c520af709db2c7fc6d662472520af346d5701079cf52f24b058f9ee62a45a72d)))))
(br 130
(br 96
(br 129
(k 8 15 0x20e329d14e84ab44e4a30d09b1f6b73d86b6185754b0d0c34a9064da74ad588136a58695ab110d528651b50f12ac75e90f31d3a1b55a7b0da568991f62d8d64acf66d4eb0d4f2904dbfd6a6190d2b56218e6d1fe63af50d0f619d36ad5385b1ac15a6d619ec4953e61b2c3ccb75aa122dc7b9295f61a6d3b1f14e13a2de1a274b794bed062b4a9a1ab513a9f6592d1b529262928a72848927e329d43516cf12984863a543d9963eccb61a766213ac309d6199c5e95a30d3a7b32e3227cc31217d9862b49ca74a27b186cb86bdc29c5aa257a14f41b3d3a252bd1064da764a19e44af40f6459b4c7ae89ba987b22c8367a76324a461a4b391259cac21175794c255a2772929e13ab73ce973128e4969f390f344cb61b0b)
(br 123
(k 7 10 0x27542a72764dd0d88a7caf0f6638bd5396a1398ca52bd85acc17b2f14f3b438972ccf627701276a70b6b54249da5efb4fb4c29509479664bd090b334e5eb5438733ec2567a25d5b0911e6f85841ad4848835aa3d9ecb0a79e93d2526d528871fd295687d99621e52ad398a114b80a5443ab58e32e1a47c3990e418f6a132d3ac3)
(br 135
(k 7 10 0x11f21a7f10d31cf6a791acc31a024a646cb1628094e494a7919018bb4c889965384a95b1114ea10fe1fd3acb949271974b808cb0ad6392752d3a7b2969b8fb0c52e4a65856a7a812732915ac7598ad2744293a47cf5870b)
(k 8 13 0xb13ec2b6522d4fb80bcc275422863e12a4b54a4ed2e02c316621a8cd74fb79850d2d870b18621a4e98e7b13ecb588b12f427cc3ab98e9d13eb58089f8f85a95b1147d4e1971713a52853becc356ca465c049da9630c9f9392f1f9084c53b1f24a598a5b0c7f93a47a7d6b0196b4c25ac7252888c78f91f9ea9c698d331cdab14a8a11274a929508f363a9c25d42cf5e88fb1c3cd2e3cc47d3e79b2c65b0e4e30cf363a5421667bcd2e07b53bcccb30e4e30d8ea14e88993d79a16970cb4b8fe45c9c58b4c8f93985b1c5389ebcd2e30cf36384bac5a75f14e32cb311e4eb0c679cc53a2e4e1e67dca51f0bd4b5199cc2d8e29da66d1297987b166799fc22eae23e967585abd5b09))))
(br 90
(br 123
(k 7 11 0x2cc214d645b0c206122ccc31874390ab44ec47a7da615d47a0cd37d88b1324fbed8623cfb12da991f2355c44908d3296b310659a5e5e85893a6290a54a194381a5c465068f6781fca1a2d3252ae445a758611254d0b5299e8330cb32562632b0ef27a988929676d325d56cb)
(br 129
(k 7 11 0xf327c2263ab713e1ac8321a9b7989b5b886a6d96b10276ca8b2c5e622d6e2949d1729765b3c5b9e610d27642f34d89d2c426d86a9cc49899f0913a6789b588ff2e49d61c85971f1665693719e9cc356e1394eac45ca1b212123c9325293633d2e2dd3b3165833e4b3919f1918e22c975c93b86c85e70b)
(k 8 12 0x2022ce16990b385ab4216022cca585bcc539622acc3222f362862aac5898ac316262b2e6218f0b5984bd8acb25e44562f31964f5e70b4b8f31e623d9727111899962b51979a5d9f09222127a3b2d622648495b90ab491a12f30e62b455a26722ac5589aa3d3f5b93c4490851e5693aae624e52791b2d8a3cc4fc452d24a9795a2ad961f4b91572779c8459c263e32c3ce3e23c3990b1132cf391cb427e222ad9679c9e02d30989631316256d8a2c6024463f2355911222ab69911404444b74dc7d8648c55b4c98a462dc4baaeb6c51a61fd8701097559871f658a52cc55d4355986ad07398a46b707f6187f59889112b31391e6873139b2e170f)))
(br 105
(br 132
(k 7 11 0xdaab65bdc479e6a727a3680ff533fe7a8565ac44c65232d117baf411e754f5ee1266d2156212b4bd272925f1f242f727a8fac52e2ac9f10a2153e4d92eb159ab45e8b136895c4447d56cb1961fe499b52156cbd2e3cc5597258b2df2c5)
(br 144
(k 8 11 0x1268f9ef0d2e48912f15f3b7db146288f9ed3a316223142e676a58b94bc7c31d4a12e9d5ca4e5e990619b436a65565386d58886ca43d962225871f5288fb0cfb2028fc945c95e6197447caf23eb93d91f61a653af30ff58929156f71728688957ac54a25caf2acb11566d6288e93e9945c3d94b251233d862d1d1f4fabc4062e27c930f79d9edf628ea592ac44bd0e1174f3ecf612e4912e3da6526b94eb2c156c5a3853bee5220631caba5c9497c5e3e2acc31864fbedee53d1707dcedee8fc3462a3eff29624e9e29caf25e937dca4da3cc4f90361a24799972314727691ca4f7a78a5a7f1f9295b07d9dbddf67b0cb4be5232d2f7ba5d3aad)
(k 8 13 0x10358bcc2e5327baf40993ce7a3dae4fa15e8f15e7b86847a7d7ac509356855c3e7a43c9ec744caf4446ae63a1e1867dac63aad7ba142b4f323a91a2ecb43c7990f45d9731057c9cf6916283dbcccb0f68eab42e4f6919487d0f7030c740c61c3cf6ad2629187b87b2d622f4918fb3d87d9ed62ad0b14c52643d56cb7ba7427b117b8cb14f55bcc5795725808c524a54c9f8bb2c61a3ef311e23e87a469953c98a4725658a7a4a693e4494d2af30de7014e8bd17ac518b251867b852c5d8b110c38f8af62bcd232d)))
(br 99
(k 8 15 0x425270b2168490b7bacc5390107785c854a0f6b94eb0c8f92117b09538bd04d2f47598cb459c245992d0c30d52c861642c1674b85c860214a3daac53b0d3a25b0b1863e6170947c947ba42156589b61212355bdd0196815e7bc0cf70d1868090330def2d5292f1f6819ed7b110b185861c2d034e8ab2cc2ac7b2853ac37b844586f712761a765a40c818b385c948590b3dd033dbec53a3e3edee4e52f85891a167da92f7428f91ee8f9ed3ac39083dbec55c4d031668f9037bb0c3e4b39cc2e12ad12d276522f49d4b6161670b404a72c42c486b0e52174a5a76a3c361615f0d12f2d1f68580a941e56224b3b5248585ab457857932b92b448d5b4ecfb3b95b0d9485d1f7238083ecf73b0f6295574785a764208cce4f69d2b43d94e588971727b4e8b156ca49787cd5e6e2f456be4b3a3c2e12f3)
(br 87
(k 8 12 0x3cc53d8b1103da458a3143d89387a745882864a9d1f6c53da465248ca79b42ce4b0f1e65ba46173910d538436227b2dc29516cb6284ea4af38f8cb2dc4e962f30ad9196efb948c519679a7414b47799970d0b965d3c52c9617210932ccfb9c859c2c14a93a1bee421161950d3dc0c0f73b48e42fb8889d4b5212424c89dc85f6ab65bdc7c9668c859c4485bcd7207dd34f644df2b71ee8f92ecb05c943293d86d51c92ca562858a12e5f2f34e8f31e64fcb349ca44d96665c7c3ed3ef715352cfe87a4227a9ca044ea85217cc2d5a13ecb15a559035b85ca45470fb48ca449ec2558b1949b5e73f216568fb44d6e6592b28f2779be58b09)
(k 7 11 0x24e167d916c304859efb4990b24d23558499563dce450e1222e72a128650df72161ab41ce868192f4e50925f214385c95a47c2481a2d9e08b52895c852e2572167ae4b1121a68fb67ab5263ec808fa56a4c43c90a5e16735589392ab12428912a5c9573112145a9586cb))))))
(br 124
(br 105
(k 8 12 0x1627bc44908ab7bb2c275014451e405097982a667094044cd529694af765821e67250b13b9333dd969526632deea560c345090d7985292b0d608659e621c9592cb410e7d10f252565ac1808c121e889338e93386a12cb7baf479996879113cc88bdc3dd3d428a91239eaad970f9c8888b0c7454cf62e5c92545d562a5fecb90850cac234859a92b8e854a3c4f95647a1e2aeae859ec448683c91142aacaf15e498ab42ac67af326e21a6597a567b8549630d9983c93142aac42ae42153e1728549ac44f9fe24e2e12647cad56a99eb2e12c5)
(k 8 12 0x266f30889f64abd22649c4eccde605e9e63dd2ceb2585ab44467a27b114961613949a9699addf654c45d3f336594115b35267252222ad633d79b1425ac316267b2e6657832e6657c950f5e9273cc57c4c255e67d8b165ccc2028fa556647d862468bac5970f86b0455843b04f32961a0f342e4b095e89089b4ebecf309b4eb0c13a84c4d5652d13485871f08fa6725908ab84ac422658c961210a752c4559f69d90c2d5ac70c55592142626424485092a67ac508b96c3616315862a4bd11684acc8490a48c28613134eaac4288b2267b42c28626314a6ab26a90d0d3a18a86a2d52c35681ed870d6086794aa911e559338eaf455a422ae1243c9cc45211871d54b1442c254c5295861d4bd4999f335488fa54a560c3596f7))
(br 90
(br 150
(k 8 13 0x10342c34cc342d825ba24426163fd0b6085ea1cd33fd9653c113413cc2c559a6ff8d8a50894651a67c0c4ab4c9399f0979d2c79859c8c52c2cf35e8a0bcd0b84815ea6ab32cc31361cd5665c8c55845a14a91327315339aacf30b87843c6c12a858d91b48d96ff0cb9195d8d91b35c444fd23304fa84bcda73d23632c65b4e4618e31cf34313a5c89963d5e164ed0b18685b04b709969c6c69b2dfe31c3e912d3136ff0c7abc2c69a06c379c849389b4b8e627e67bcc79c9c11e752744191ecf79a5e122cc4cb0c858a925cd645bcd8f2f186246b3085a98299128511ebd91aae360add055754e36b330c9d98623d3ed30b0a3e4610b538daae2223d1b11e8db3cab19e265861a73b55c4596f7)
(br 142
(k 7 13 0x13659921215571b19610ab11962ad0b3d8d84d8b348d32cb90b4c9296e2cccf11759abc9792abd8d893b3c5599e9765c249199e2c6224844d93b90a6636264cf2c5961624ee428913b46d16cf5bc0c61805bb0aba8f55c8c91b4cfb40e2233cb310a5993b91aae360d39da36ab2068db3d96f7)
(br 134
(k 8 13 0x217214241e617031ef1110b63a132f111558a54d91113703216af55cbd59c6c4264a45d0b1a6bd8d869bde228f21e13f495372344606b7058d65a6908970974aa5ebd8491f2965a68258c8c33ca5a7937251332181bcc504b1918a5135506467712191a6e06054cf51e4dc8cb3699351324bd04678cf3992f2f8489dc6d277bb2c918f3a38a59d9374ee4a2972343d1b163273de9224685af4cb0a7c6e47039881f59691a171b0a58dbce7a484ff23690c2c46ce64ed1b32e4f1718e458c746ce6938cb4bcbefa49c928aeac663030cb30cd398bde221e691c0d0f4266ac1)
(k 8 14 0x88867c25e61eeab1ee972469d6586099679c0c888c14ac3c2ae2265bdc6099645c9579c257b351666086593a32c699f4a59e820923439374b0d33e94b3d5eda46796622e85d2d8298891b4c32e2e32e16c1acd76361972330c4297b0b0cb9191730d0b59d761e2f49d10b1e71b468952169b5eda42564623679a6d661968dc8c234f30b6095967d76062cc7fb04304fa2bccb52cf440d823cccb1e70352a764221440c954c8730e6819ad7b0b08d2f43ccf6164f4bd79acc8d93d859e681b3e1325))))
(br 98
(k 7 10 0xa533d1119f1b3cc14ac342d2314f4bb3e42cb091adc8587dd344b93b6191b2e42162f32169784abc25aa9618cf2ae362acc3888cf30c30d3a11e81b3d531d65bdc91a36798f78ea4a46c2ade695222f79691b0589b69ef325e120f64bc6c3fe624b89d0fa9f266971529991b2e42d3)
(br 94
(k 8 15 0x8d996f708d9e74b4bd8e236850a93ec9421e8510aff8da2213b2392a1c2763679a55a6206215a71104750b5348d571b0932ad3a126a554b2def2d24a494cb10b1b3cc6587fa2e858d9e6d309779cbcd624ad331d0e0ff45d0b1b3cc79b1d2a19ecb7bc244b98e1ec738d93331c4ce5b1b099c2e1213a34d5211e3ec2d2339c944cd2ea524a5ba16373d35892c6c24a7f266978db2c46c87c94c791a2303088a165a2672345e6a26cb331c9f92b4d0e1cc39c250f0c739bec25d2d8dbcc85896a7a929ce3642e1eb314e31d065991b25a8da4b0b09d92d6537031173fd6622e7da748d9fd3ed34a8698cf65cd5eec1)
(br 134
(br 78
(k 8 11 0xc734c4d857c8da71b10b30d8e818c7978ab8da6481adc9296248490abc54cb58e1f69294d4ecbb21156579872d6981ee968da4b0915f2d2b291861a654a0f677a6c8606f31e626c6504cc864642521a6abe067b94d4d44855658c95a6cb1212c596486064b4619a64dc7c16efb3ce9b034a8952c44390358a3469890b4e3e162a965a074d9290319630c9b32e06b19a896b0c12e45a6e36f31164bb2c42cf390c0d4ac1)
(k 8 13 0x23679aac4caccb72361b5e65bc847da068d96e40de709025d623dc8439a064bc25e6d320633cd342eae3de2231e5e2ac9b8d8ab34d1e25b090c33b8ca25d37032629fa9a9d8589dd2ed37996ea903daccd39e8ca448a94d84b96c890cf5492e9b8f821d36a914e7325c1cdf6f7888d33cc679a64bd864853b22de6a92dcee2cca72175712e459864d9662249b539ec33c90a9e4629f3185c6c45adc61936225665b86d25d6226d4ef381b04799ee40cf363848d0b4cb2c92932f325e4949740de6c790842d8f2f1671b13263bcc459364ccc37bb2c485967991132dee4bc8f46c61a4af363cb5520f3a588b9ea1e7b984246c743d361e6af22d9622d86a9266659e69707b246cb3ccee1e68330c90a2e9e52c4b917214dc0d82a5))
(k 6 10 0x27597210264fa4190a45b2e42a90cb46d0a46c25d0336b2d3a1571146c55a66cb548559671b11b194ab548ab30d3acb90bdc8189b2ae361f6558b329eab4cc6e42c7)))))))))
(br 122
(br 96
(br 130
(br 132
(k 8 14 0x206659a620e16bd146cf18a7b99e3dd86102b118a58adc7bb0e0651c4f52e51a4ecf24ec5798419574da045895e12e57a0cf340dae173705acf5863dd9630da651cb7176c324a9595393b3e060b56796e2dd7a7325a368bb5ea0c5e858cde4b0321ec385a3c3dd0e4f98611f87976c39595307b8f8b11ee8eb716b27d165d9963d8bb32ea6cf26e9586f2de3ec3818c33dd0325c5b8b330cde3dc37c3d064b9344d44196e1b4df25818aba96c387a3ca18831166f4895387aee1651c4bc2c4fd9f2128f2779a74859e60f70b216f35e92b3dc4590e47c2d86c7)
(br 129
(k 8 12 0x7fcb42d4c318633d069596d642eccf3165a33d0b5e8a7106cf14ac525a8986da4216811b53a47d0b5ea1a216bd436d22ec7f93b1f11e4ea1b0b96a6430c95a86cf4e8c30eacf314b13c8b721acf30c67a3ef350d1212d8fbfc2deae47de70d0f65886b1ee3e7b9769d4cc8430d76538bd21ab7a3865c8c65d4cff24f0d678c37b92b18e2de6f2526f2385ce45b8831456220d3916a45d1d9e2dcb12ecae8bb8697a4ea6431c9d2f5425ba9c2d8d64dad4214892748228cb548532c38f87b13f4de4ab12569f06f4e895b2d6acf0a39f9398698e32ca39bb0dee21ab531d5706194ec75e93586da41b4459229d162c79a8b10a5369866f5d1474ece61719)
(k 8 12 0xb558bcc44656c31390f94c9870191844b0c14b4b2edfe998f89d27c4e825d32ff62976a50ffa59238092b5db0e42314bd14e63bcc7ca3e08b2d67665a760224251be58a9f93b4c32c48e02d32ed7a45c86997235896e4dcc7125b4a5b0127aa08b796be49a8b343a465bce61629695a9c86aec95931486965dc7c23cc7276965dc049c969565313e5394e94b4e58f0b61c3c23290cbd962764610631d67198593912524a87ce616b3232bb111465399793985b2c92939979252d5539187b133394fb4d7a32c20e16bb0a323d96b5679594bc4ed0c4e89d9c89ccde330b2724c49fc6521297394ec8d86f7)))
(br 105
(br 124
(k 7 14 0xc52742332f439e64354e5d90d62832cc60fb374344d9469d32d0f2307597a4699bfc9994628c51cbe1a14f2f63bce2aa504ab2e46959373fe02079246872949599c354e2428aa13373fc4cd0e51c358a434999e651c553a9f047c8cff06b2548799a762a48c479ff3349c91c3e025daf48788792386ccd2b5385e9e6a512a3ea8c91a56a708f919e651a762a0ff5193a47c8c91c3e0210f47cad76c3)
(k 8 15 0x11522b2f0fa4c95391bdc979232a71b8089ccbc4daa7237ba1c8aa0226c6523c47cedee9f1214566e8684e5ee8acdd0d4d91518ea72ee56c323e23e51a43014ca224645054688c544a899504506771190aec22b413c9524c9419089988b154a4548fa2a46e025d88faed874b03f5129b8f899ce5118acbd7aff14690a1247dfa404c542428d8ab513d8da9e222728ca7484a32a70226435b8f8c795c45862230111151b1462862a7b093f54e29c9f13ea34047eb144fcf6231b202222a362bfc35a0246dfa13d469d4c8169aca7afd538565faa762c6d0d454618a99994b40d0d53a2b210c328d154ceb246d214cc8d92fa6c554f1909ec6d4e62c454a1425ace4fd2724ce329d2824be660d72f255361e4a0a553f1508aa369f4ac057af3))
(br 90
(br 136
(k 8 12 0x9e923ae90131440a9e7248e2ab721a3dc43835a1d2f2f27e36b31ee8d8bd878f743c91a1f1b59c2c10e894045753d8da1f0b0b385bdd7a455272369b2bca358851ac410b41a5ca39bbdd9ecb067a5dfa9388cc7e1a27f217f8b16389c98a4fe2b2305ea7e028584fa8d8b374844e6022ca85a64bd4489f28d8a14e9f91cf44b8a6cdc4b9033d51ac636f319e26ef348d464ac8ac2d8e087638aba9aa4c566f0b26f237b92b0864594d63c2e1ec3)
(br 94
(k 8 15 0x10312e25e06cb1150fe39c06363f423e970908aa3d370f61826d630f65c5c9ca325891b5984cd371511f036184bcb180c6c67c0d96ff0a4889b4c6e7a504c72934b047d2c97296734cad303246264b3a5c6c639498ac3e6211f4d2c50f04dd2e061ad2e39c6c29ab12599f152922cc9ba6915a0bde324f45b91e619674b0b71868fa5c0c9788f11e872ce971b08f439666191b54e7b0f9c89b9cc832dc2052e18ec32cd0e3588121e9d41dac9b9865b89bc0cc340a3e130b2461321bcb744c6e7a43452d594be031b11b918598e641a545b9ac5794e509e697159c8a72662062a63a361ae4f2f13b8184b97e2ab18c89b9f44ba041bd374d840d3458d052e49136419414aa848dade12f3)
(br 88
(k 8 11 0x9d4346b0811274789e2762b2351b2c8c957a087716d1b5191b2830365bfc9e87d4782c92b3d8d840d6f492553a0fa8f3fd0da083ea3c8ca131b1538cc369a22a81a6c48e2a0b68733e064368246d0f4251524a87c0e9a8f65c2c28e061592062a3fccc4548ad353626c99a8d970f8b8a0c0dfe10e47c0c4ea1af727aa6c3cc785b0c0fa2bb234dc6e7a0b7aed049ba774d2b2a6c6c28c9720cbe4ad6f158c91b3fc41b1c8dcf48c89927703aca746590325c969e85f2dd470d9090d10e4350609728e6f4d21b4140924959039b8a38dade12f3)
(k 7 9 0x10b2167bb0c4361662bcc18b0385887a070b3dd861eec30a342e12cb08b28dff0367d3422b0f4e840e46c3146818a38bb2d9e2429b30ccb0cb67a8dfe33c819417fa6c232f767b2c63a1e33e06265197bb0e1646d151018d98e22a819a53b2111567853c6cc713761a169dacc65e6a5))))
(br 80
(br 94
(k 7 10 0xa733c9cc2c87aecac88f7ca831508f99a0610ba5c6d660b6478f942d3b0f216c761a1c19f3746cf646d6613b0f31d8630c3da751b5da5413784bccb34b88a91585b0d8e25c1cd238584bc66669b088a9d0b8cace372f1232ecc388830c7b87cd511296a3a221124ea6c3daee6b190c34668e2ec61c3e6a4653788a473907b1cd3299d0616f7)
(k 8 12 0x36a431b0b38d83a94e62c6d46254a35dadc9bb3c9b8c743ccf3dcbb56895b1cbac3062a8e365d8bb8590b2ec80a167bcdd864dd9e12d8099e62a8c8098afd23e8598a484fd88c6de64b42ee8203b8fa8e9b0323e5d98afd7fa64679337b833d16ff81848606ff5d84654e29cc5459214dc6c4d8cf45bfc8cb1de6067c85ff0320690a2c90aecf711e4d916c761a9431c7986f175865ba74146c579a173784861cdc619335d899b0d46ff1e661b1c3cd9e484c7246a361a762a0b34eadc2026d2b51e6382ed0ba1cb45d90f3510f394eb0e1ef9))
(br 75
(br 103
(k 7 11 0xa313a869fe4ce16a5115196a39ba1a7fbe4658f71625297a5d8f765cce1643485962ff8189da9a4ec9c958b19dc0c2c61242cf92c53a2c5ff4b10b52886cbd7a565627cccde719276163334d94b26d4626486ccd9723)
(k 8 14 0xcb46c658b38dcbc9f23665c8c8d89921c2131b599be1e4ec870debb18eb38c89cc0cf7169a7c6c59d973314e4c88384933294b343c3c8798e264b11ee9f14a87b48a7bde23195ec2c099a1c9f2f62acb918b110d99a7c32d4a8713391af5090b13790f0f85be413622e4303242bb13312d62a663646d335da8d4a2ed7a236b328c2cca3538a34cc6562ff222435f2266f94e8a707b538ff80a167d23e8587b539f29d4c863c2c4b6169921612d9793e9d90891c6d3731c9d808c72b30b13e9d8c84b58e26d3b157cccc293214cd3627b213d9f24848d98e26e672f8ca9d4a09580a671b2822732f27d411523e93af999c548589921709202a706b4dcce5f195e91b1fe4f5018da9c35a2a8d921404f94dccc4e8ff0c69dc6ca5a569db1d4e4bd0110263c2e120c72594a31d7a4ea0c4093a9b99c6562f3))
(br 135
(k 8 11 0x11b32c4ce1a4795341aec5d9065bc44434b75d8629765e90d58c5d96f926e6380868f3e95a9b18e4cacd6211ebb0878dacd7a4dc9521c5292ab703cd4d024793a1e4479763cd4e7abd1154d89b455534087d196bd478a9aae9b13d494debb4eac5070b052ab295196b199a221622ed1e65ccdf22c54b436462caaccc44c6d3354b4254f754833dac33a748f588b11fc8aa2d4b3785880be4809771127a445627ba042962a8094d29452c04a6ac5f28885894a40a6c8b1628f85cdc0ea23d7b41564258894e6234d85b1cf2c3)
(k 8 14 0x9d84ca4ab165c0c588bb5e8bd30dfb1744413665947238abe427cc32dcbd2944c94aa3808a514aa36783ec0d622f45794b81946a7146cf2661333ec55464ee06b186897a947cc9c294f6277594f9630307b529627ca8d3a13b53af432e669dac58ef317633c67a94b12f66609d5dac61209ea513233d4a5ed2c5e93a578bd338479f42af334ed3567a74b648ac6064349d09e534cea508f204fa2665f8685dcd53ab102da6a5da75624d5332446d52b3def0b)))))))
(br 98
(br 124
(k 8 12 0x1111624ad56cb04f9572782bcc28e122b6421474332e0a2874132c84c1521050b0e66a387aec454559622ae230985855c244ed5685c3d9615682c25e6c7079c1455a8c51c3e723fc2ae4697a8c9ec445594a4c8ff27cab07f9be3a3ea6552cb90855c8d2f18623c61a8d5630e571117a558bd2ad52cb15e4f94e558a75193d28e4e95865916a918ea15065ef38a8cb18611e549333d55c442857b2f25618ebd27aab93bce12d3)
(br 132
(k 8 14 0xcb21ebb1128ab0c2dcb50b195aad960bb509152ec8aa8d6ab721eab8d82ee56b52570f6188da1cf710e8dcbc8a92927a8f44b0da71116a2ec4ca22b56183dd43370874ba630f5e855abc44556b50bd498b52ad96c758c2c4a546444a3162c79b88da4ea3162af1274dd62c75588691a89086d062ab113d44a2b115a89ac6d1109ac6d324f6225ecc4888a15ec55a6f316e2dcf308b61cfd4234c5b8915eaecc7186818c779cfcf609fc45865bad4af0c32dd7669ca4798d32ecbd98a3c5b921619e69d1214456a699762ecd398aad124bc568b565c2d2f05105518659e7050f39bc456acf)
(br 128
(k 8 13 0xbb14af333c82adc34dee82af43cda61e7593c879a2cc348452ca3798d361bf65233c7e851b4d1af306d235467b8f37ec442dcc3879ef0510e828ab2ecc37baf672a111b32dee638af1e6c78a8ab28ccf1e71525c81a2a23cf328e3a795aac425d5648d860f346e471d81845d470f0ab96c15215d82ad97052425d9234e91148d6ac311d4456acf7b8f32ad21041522bd9ca427b17a0f3217fa5da628c69af452a0669b0c2ad4669bcc3cd6acf7ea64065a965ac70998db4dfe11eab32cd35e852cb50f16a9194a991a67fa229194aa321ecb618a598eab162b511136b4de6a9)
(k 8 12 0x48e371d11b5197655996264cb69a9434e521d497a644c94aa314afd16acb8eb0c9198e40d1b21e31e0a1fea30fe3fd46995ab2e42b118697855b0dee3dc43d86d34c8c73dc12e995eb4d2230c25d562acc350aecc734e4215679b1c63887b0d7629c519e648656c369a862a1ee0f64b90b1b51aac5583de76975e98646c87236a379b4c518f75d9e66183dd7a79a64c369a85fa176b733c103154851234e72c322a0ab46cc7a4c541572346d472144ac4559862ae4215a896992746d0d1236199f217b8ab16ebb30cd314622d9ef37ea656a3f461bdc61a843f5e661ad42ad87230ab7b8ab588459ef372ad870f04550ef35a8ab43c959e651c5455a572161b4d5311))))
(br 132
(br 105
(k 6 9 0x97c7cbb25f1546c2ad2f568449ee5dd4c24e5f294cc1424d422ed32456224bd96f90c298a224092f548c70fe9509f8d956795082ae4e8da5602f3)
(br 130
(k 7 11 0x87c2d6699162cb1862061640d1e40d6e25c4bbdc67ac5960cf92c0ca38cb67c9de6b50b7818b32b4b78592b28f2742de6af1220fe48ca4aba18ab2644890b7c8b528481a459e8f928a1073a5a5681852e1729a1a456e4a44baae2215385a644793ab165aec61a061f2ad8587cac5960f9a3c2de6c7)
(br 135
(k 7 12 0xbb1122ee7a7b962ab13d95b0c27ab75d91f4458665be48d996162cb9991b32e022232b1fa32df3332a6589671b5dc5c47849967113c888a4d622cc186b1a688dd36228f12a58b2cb75a861926b163853632cb16725445ee2dca1aac23c7ba1b1c284b15688f1ee225bd4c8892a58c6d770b)
(br 140
(k 7 10 0xaf2ec5da4a8d96e1671b0976598649b1e5e17663b2c4c52fa68bb9ac6c5a95e1ed8e5dc956233c4de4a9924a9aa9aad156244814bb2def0b2162869aa088d85d4bad4858a12a602284549ae2ac79794d2569288325e66af24ab529a11f1592b1d62f3)
(k 8 12 0x136619eea90938590b2168f6184952641ac5e6c710b2d90b24ef3489fa257112dc5b90b88a44fd5d865c2c93bcd8e09785bdc2dc49a3e16af1867c8f7858b179b1e6eab1fa5b8a0aed9622a7327ab38d867858d34cf9bc944de4a8da644b902a0b2c1ce065dade1649c9ecac44a2b0b083858b142ccf3dd963dd87378884e94d58a5c222b1a69112de7a890e64bd2ecf20249d622072b15727448b12844b9572710d4b8cb63cbe2b41033932b3143152252a244a1113413c867a04559664b99e9108f25c922aca92655992c04d65342365d479571507f47b3c9758d2de6b5)))))
(br 126
(k 7 12 0xab22af330c81986870a7989872f3dc46cd32edfe8b9e6186ff22af33c8f346c24d86d3979eea12366993743d2a46c2d4c38fa2ad39782cd6b1b1294cb4def1105ac6c26636d38891b8b8ab1e645e8246d17a5ad4266362ed1b8bc3c47cacc6de6d34a80d6b54658ef31671b97843d962d45aaae3669c45ef01)
(br 138
(br 124
(k 6 10 0x37a4465895c94479973358c641e62286c3c618928c324e66b11272f859964bde6c7123809422ac358fe8f4ae225053324a99aa59624e9589d999e43fa669521a2853a2a4a163cbde6d3)
(k 8 13 0xcb15a65a36ab196579ef2308d8d996979252b4b74bc2ac939295a65bde164c48d9a72f7991b1a6f32362dd1b5a98e69a1c69cbc2b616f7508ff16a4e9ee29cb557c2c999ff1b0ff5dab4618f7548ff5d98e48cff5ab2c9995e283255a9334ad1b05ad1d1e9d63bcd631909385923558932ac87b2c87b0d5224b57244619530f5d8f329c19cf750b0d8e2ec8946c793dc5599628661a3d7648cc31ee8db2cf344ac415661ac61e5da3648deea95a86396b2f156f71e64fa5e10f2f156bb3dd6a61aa5a71118e8d889698ff07baac44952d391c445d9563fda71b478bb40d6e21d2f3dc4bd8e0ab5ac8c91bfda64bdee892463fda6979eea918e4e91748d19548ff3dc7fa471b0b238a756ab1658b12a44e91d8dad452c52e4eb14bd6a4be32c7139033ce56a894ab4de701))
(br 90
(k 8 13 0xa68819ca244150b2dc19f054ebce062eda63cd0b8da8426d424bd1b4c996f724a43d96799238d83cbcccb196f72171bb4ac442d3d23eb18d85bc7c46ca99ec2c6198e55855c8e36b1878699962c557272471b18e48c549122ae46d347859957238dd75ef112227991748d0b216b7162cb18e55c461e48c33e46992dc8589d91b2c8ea32f38188f08f91c448899ecb7b869a6519153310f7548f732c35b4d33230cb54932970564c2874cacc85a3a2629dc3cd310e7b9632388a263632c35912f32165b996465e7030d3889112671d65bdc3dcb18c9232dc559a6872c4f75481633b2de628e9c44ed237bc45131bb48ff42d2f3cc0898da55e613d44a1e22d30957994b50617032ca2468f2dd0e30d0b15659c6cd32369588c3c7993e42c42d1f2387c167301)
(k 8 12 0x1031e6c7186d324a6193265bdc87be4828a13ce064650f4158e0c34abccf9415a621e997bc0482846e027ca224060b0f5d90b3cd112162ade682c04f96384cc4488a1ef90993e5114392a26455bcd0f82c05a64150b0b348e0b0129e42c87aecd34cc45ee9112f2c63223701445a611f111a68722218ef965ac61e16250c2d0113b878ab918ab43cc769c45ee061a1e46216798cc0c2acc38890f0f222979113c8f94450ed305598723859192ac559270f34d230ab9b9a68789b2ae46c388bde72a9)))))))
(br 124
(br 96
(br 126
(br 105
(k 8 12 0x222c50957b94e4cd154e92f4cd2b62a7c2ed424ccb91724aaec928ba4cdfe44e6aa14eb0c7b9768a853ca515276f78696114e5da5b4f1861bcc35dcad72125309055dced8a3fd173cc4a479c55160878aae656a72764f9863dbdc3d90f44d174588b23e56c51868b87f1ed722332144dfebb5088794b8b827c879ec5e6625e56c504ce426f8baed96a50a125536958c345c4652f332923494a496b3154e897c344c9871909b9789d4dd2f4ed3e61c95ee43486c5c23e5625666c321a92a32899254abfd76bd)
(br 135
(k 6 10 0x176a565c5c899130775183b94d5554f41c352b335dadc5c899a0c94a3e4d666a14e89b4ad4e4d5290a965ccdee2268692a831494d53a1ed7294a8576c3)
(k 8 15 0x7faec8699679b3c24b331471f618a509599adc9591f5192b90b0d761fe4cc20e42a5a66a5629eecb11162bce6ea119e234bd5d84cd9ecb256c312e94933142a325d3af30cb678a9b0ccf5d889aedff553a84e99e7bc4c5e89d266f750b0c4cd9ecb0ea5b8f75e8c3226bd418ff226cf2dd1abb928c3266f32bc1d452cf794a9a3fcea2ea7586a119e46b2cac8999e66f106c348af62a142c312e5e857a0ca4a7a9753bcccb19644d424b91341aed4b1922e5b837c9c2de96252a114a4eae4debb6190930c4f9872b19e33d77176585b13a63a0c18b3d4653a30d8e12f3d5c97428e969f8988c841b0e2a2e4c38fa744bd8e464972566f93a9c5e8cb4a884a5d5a32d72cf12b8a84fa864e8fb15e705)))
(br 138
(br 94
(br 99
(k 6 11 0x29c9d24aa51c4285e62a49d12e7d285a62c5f665d3c79986858b165823cfab17dc644b8fb285861fd96ad2163ee460611f50f2325eff69848d0e47a85869b)
(k 8 15 0xde8f1665da34599e6971863cd2e57853cac61c4cff5d96c426167992b42cf316665cdd4214280a0e0a2cc568a1accf332cfa97166658f74da84832be460a5388a53e94c14a711f4a191a6c50cada67f07d919634184da972307d7bc2d661094bc35e648ccf232f76590945d0d226ff2566f5d82b4de41c14275ee23d76a161879a164a59e971e6af21a7faedf69119642c5293af33fc26de643597234b847b2c43a6cbb5089727479a6cc332c5651e244a59492f86aee323cc67a5c7996eaf1e62dd5e9b08f6784aca50d5b94d7faec23d9e3cccf4bb2df60f34b93e0fef34dc34298b124aaacbd36ff06f21d3626e5e08d254de3fa6de69d093d1d592958626e4610d1f65e9b7fa3c26c9f2961a48d1ecb69ccc44cc356a32465374789b4f461a470121653587194e85288f226832966fb5b0c7d9971748e1b0f))
(br 82
(br 101
(k 7 13 0x61c3c61bdc8ba1ed309743ccc3153e3153343a8c4b90e25b194198a2fe22efa6f21e66316da15e45ccd0f2bca49989e9f691246a343eda8f1867989734c45aee4245c45b0e1e22c22c97799ac69a1e661f41f5a68751ae448e52439e648c51a668709734e66f3b1c343ed4608762a8da6ff0b1414479be464161628dfe0a723246d3246a7ccd0e25c8722de6c7)
(k 8 14 0xc30c3878ff5d98efb256d33cc618c3434ff5d89779c7c6983e95b217d8fb34cea17651becd38b8c77991717620d870520af38f845df6619773d1a72f1a64a5177da8c80c144e899a5cd31fca38698ef3969a44191320a9b2c24ea1a837d88bc34416168bae418df6ff5d89695b0515a7921a836183f92f0d11a4bae4415192b516c7798a4972f31727f43c1e749a7a324db1da68507b6998634cc326c698a7799868b11a96aec6193645cad4b576579487f1a68d186ad478c324299a26bb16126cfed37f8d310ac30fe8b0319fd1abb5c84151ec30876998644c5d21de68b0fe9b63a8423d0d4185bbed462dd0d5d83ec64ad2321067f28d337dc343d9163ed1350b1de6af))
(br 86
(k 8 12 0x4cc918af85acc4b97286bcc21a9762891cccfecb11648cc565a8c578f349c79abcfe3fc9b3cc79b2e6607346b1496996579fd46fb226919e614628d8efb888c71e6424f621f4985acc7faed0a4145997618d4628d8e8d146fb65ac42852d998a15184b54b8493697136a5a8de60ff46ccc1be671911384c15762129726ea312e9b86f8cccd961974b25a25d9733088c86868992d32e66bb7db3cb5a9a949592c265c8c4b45dc7ebe6f8283faed0f31ca310f31caf11146cb7d87ba0a6f1ec378ba87133438f6a326e266a5a6e871ed46cf2521eca37f86947aec4f90f31c65a8d0e43c18df691a8cc7479d542c3)
(br 78
(k 8 13 0x849c4c519eb90873e9731904b906f38c841bccc382d5c41a6679897599a634c918d2fb518fb3cc25666bb11979a8d9e1e63cdf73313659c3c99aec7d8fb34a8d6e1942ee7a9527a519f43e92a50ceab90fa5ca1411f01328a33e90534d726961cb491853cf60a13e82c4d664b505465e60639ee96836191720ac3266f34d8b320c7f9ec82adc8cb3cc35dc7c44d335d89b7991314b8cbcd4621ca31163d94643c0443c9421c22d0ea399d84398954790e21ca5a0a90a1e6f458f72b11e519053dcde3cc45a8d0e4ad132ccf7190f7378f6438871ed469b618b326c4aaec4da8d6ea1)
(k 8 14 0x11f18ecb2bc7d8fb9bc0442cfb32cb733e6e4798ea10b75093e57ae446a5a4de7a13e50d5761cb48d5c9010abc2cfb32e6f3d4189f11e5cadd5e3cc3fa7c26d76b70cf2dd763cd3644d233ccb71f1a613e67cb55709f33e5b4f208699f7091767da44ca3ccb74da147987dbcd3e136fb5babc34cfb5899eb08b130ccf22e9ac267a33c4cda6b14db2e1a9515e799a61f4af5181f50ea365832d2efb6788b17657a54a112a50a8d6e1a73d0579973328df606599b2da70d4f81173343d5eb71a611eaf65ac45788b98d965b8cb67a8c459337d8af659a615f4b22cfb21a479fecb51a7d1ac5)))))
(br 130
(br 132
(k 8 14 0x2c4cf09f2267db3cc341a741bd7a47cf74f8f747d86274bb5b8bd106bb2be161ee58cdc858b1798736196f290b75d92f65887aaecb30e1616e5b4dd0b7da3c899e6618da27c42b0c859f679af5069d9ea5485976968bb33d1a3dcbb31d7a146cf0dec32dd3aa117647c4cb2caf9ea5a25ab32bcf71e6cf2ed1a4a4799873d087cf50a3ba653ab91291d4e623d0a4b8cb1871f0b1a1a152d3784798e752c4509965eca6ea23e5ea9cf71865ea3e65ac4799ee51b3c5e833c4d9e28443e568f9bd86bbaf8bd09d6193e67a843dcc76592779894bdc2167b0f47cb096b9ec9d866f368f31ee9f57ab42ddf65d867c9de627c42d1ab7578569ecbb8f8146b94ccf425d9e4fab596c5)
(k 8 13 0x4051915ab124629c9ba76fb79a942853a42d5ac313e27cd2464b94f431d624fc050a30c48d473d8d70107b1ad22b122e61aed7a3145c8b99494a5da74cb90861c3422ea586aec29e99136c391c065ad31a691859a1c12d28686bb32d4a6f8582eccb9ccf469997010df0b8b9131670b226bb5b8ad47c4acad8fae48fc349c8bd32d2d17a65ce52a23c968a742e725d9bd5a1772d5ccf42ee5a4b4cb5290b2eca11371f4e92d24e5dcf491923acce57b0161c3c264a50c248532486768733d96196136869bd7b2f2569da7da6405431a6a70c7a589d31c26d3a4798ebd69c964625e33a0c17b4b92c8c5e8e6464509bccf41aec50c83928528e7434cb2c2f54e2f532b3859430acce66e17b29a1c2ca5892a7a80af6724f450a742767abd296ada1c8d86f7))
(br 134
(k 8 12 0xf322696897c9d0a49c5b996245335eca42dd772d4a8992c4bd12f658c75eca42f68e2c5fe2ed6f330234655dac666cf929331dcaf26697b2d8afb0852f4619973385bdc146fb18a4cd62cb8ba4612b0948c539165dc4ca985da54c5a5a6e9989531672fb5b84a91f4cd0b4d32c808a525652fb61c3c7b89b5392d4ccf74e8a3276f710a45d9709628929e72d0f380976956182773932d2a9110a32d2a7d07fa5e79d5d0a4cd2f2671713ec565c256227a948799d93d8bc9c9d996f712f0d64dbce664f48ba532f5dcb54a25aa50d64d92a1ac4be5a9b52ccc43d0e2669f4ac0487a662549ea666584ac42462e23c956190912f4dccdfe12a97cb54abb1864f892cec3292a3e9372f379258893352bdd7ad3)
(br 98
(k 7 10 0x1210a379c247bc8c918bb85c3c49d2b849091f4cb58911529134253ed31334ac84ab59691851a5633d5b097d8a7a56a504251f2b9b9097f92144d3a9f69c942bccb4a4678a35ba75f628c5191ecb1465d841c2d1765a94949294194654c578ef295dade1e4248ba1e27e1285023e129f9b973112428b9178789f84b2da73d)
(k 8 13 0x1338599e2ce46f710b6184e976c317651b3e1226cbb27c9bb3c4a62699867c2e6e91b0deea10519d42172d3aa52c317665ac432d76cf84bec274859865b9febb4a856aec599868714a9491e30e0216e61a3d762ec5db0d3a958784bd4b190ff8c9174aaec9190e4ac05a633d0b2ed370b757895142910b1678de5b9ff335d8c308f56ac58efb0cb99a26598b3919134cc216736590b598cb0e70b61cdc52d661849d4dc8d42f71fe80835c0430d1ebb938b12ed139992931c99bfc7faee1208fa5c8c4ed8f1111e63c4c4ae5f097bb4e4abd))))))
(br 98
(br 126
(br 105
(k 8 13 0x1050f345d5e20b175051113389cc53ebd141485118a9413086527490a82ff5da944ed0f44c3ecae8222220b5349cae12297298baac21442a8c1950598a429d619114dd291059dc8444d0a2270944cc442a220e305485272b5584dd2b2569993d8bb2e42989949585e99661988cb90c154ab913b1572b878c73fe263fcab8b895c74958939dc3c55d3b27aff428ff2e57b139882ee7695a4e421ef3b055d0513131fe2ae6f3d26e25d7255cae2299111538899760f29310b1195a9d86256a74f882aec8babc95a660debb8bb2d4a43ca59419dc4c5388510f11619111970fa0caca5a7652de6215971755a041948997933264c3267097fa1e156f34ec295165d9574b26627caba5b2e2e4bc8bce47f956898992f1562acc225cbb2ad3223d86510fe65a5f170a5439e6484876199c3cc5da64a712f0997a4e56a1)
(br 130
(k 8 12 0xc702e4b655c7e622ad42a30a151b0c2ad262ae3e16f4b24eab50893a0c93a568faad5e116a11324dd2655c9c22cab56c4d8ef322e2ae1e4ecf3578f363b2c529214996e28261485561266f2ac4a93ac35c85e98424c89898bd1632763e84a4e5731127214c81dccb37c5cb71268992752c30d04274afb0ac73944e2eab409171273b2829c89d4489d56c4c8b94a5596e154991568b274b18514ec25260935c99c8f06f478f69d61cad42bb)
(k 8 12 0x22cc728c6395e519eecb1095198e579ee23e50a22a331de622ecb0c70819eabca393bcc9392e5794b213215d9ef2b093a24ad6389356c23cf34996d5e5191755d272bc93c257606144d647d2a64345e9775329aa4a37bc4e82ab04255a95a842a4a3af8c71ee8b9dcc49ea4e95d05561469309dcc50927a93a574189aac286662835389add7624c126a99e9092bd2a7b90945d46ab15eb765931113459560f25319e5621245a54f765aa423ca195931504a9a862620deebb2223c894a22ad50a8d870f)))
(br 132
(br 105
(br 121
(k 7 12 0x32c51a4d3254c7499a5f0d15e8d0a4af62a10aab14655a643090ab99e92f2671786d044f50d42893aacb92a5262a59626e9f2ad7b3114b93a6e97925157154692b18e97c957a49d2b4cd370cb63cbe3aa113d949175193e27b3731c97c36b214657ae48aa4ac7a387f253330ce4751532d8f2f13365c5c0ef3d558b97dc9c5c93d9b9152a6532b49ac493a6e26eb1958abcde7b11)
(k 8 10 0x9ba7c2863a86b0c86c5cab0a318e51a4c55e7a4347dcf54685588934ccc75ecbc5e8619565ecad4224cab2842ad633d518559fe85256a113d7d93d51d2f95a4c2851e7f98ebd4cc942ae6a9e81ec32a8e7b374bdf644c4f89f5ecbc55a1e27cababcf48ea8e4844f957579ea6413f5797854d5e7a8f95c441fe8751863cbd174989994197a4c958acc5e66b126697a564ae3a4ae4aa15e858c553d23c8bc3454a5e4bd17a5bfd3e45c43e227b90f4846d49cad56cb))
(br 125
(k 7 12 0x3d9962233f51aac28e9613b292f666b725624e7e274b9163299384ea7c949724eade66f324a2865e1fea165a222b511126253394954288a8d8644490d0c93a8688a8d5626687cf50d1c51112665c844cdfe1474355893126774ea844351d87850a76664f642895baec519965e8a322b1110b9bb2d5632c2b4dea14444754288a642860abd2b228e8e88ac5e6c7)
(k 8 12 0x2b52b42cf3186518b75790b3cd8ecb1115d81c52a3cbcd5e444ad908f311546a7a4e61a56c4d4642c5195b1312789bcd8e2230b09eadd1185abc43a1679b1e6eab23a30cab9a8c311355986a12c428586a39c84690d3c942a1aed6e2ec2a6bb9ec2e2221a93286ab176b7146c30c7558ab2a4bb9ec2d970f1865199624a5baac44caba4d6f0b16ecb1298984996c4ed5d4b2ae562c49f2ae4ef35780bd97a65262642857a9365c2cad89365892d1d37858ad898ab93bcd8e21e50e42b716ecb2e4498c75e9962f49d988cb90a64519865e895aad6e21e63af45596e484ab23d86ad3c86596ebd2a861ab489a56b74ea857705)))
(br 138
(br 105
(k 8 12 0x1432b02ae3b3924d624489f14b8baac55c955e3ec4ea4ac32ad42a324e0cf277d86d9587b2ac93a66fb1424cec258cad5e12642ac45c94a215625324e52c52bee668906d2941e55e8db094223a3e8da93215632ba486f30c809429d2670d15eb92564acdaab29e44b1d7af307b6189ea3c44861d6e7aa35589ec8d277993f0f62242a48932cf547377d833cf52f172f325e43a3e571117a1ff410a37f9e54a2567d256a5c5d56246958a5a162eab2c20db61504e288a95720f23ccdaa52ac1e5f64acc2bd508379c44cd271711e88bcc2826f4792e4bd26bd0ff9087f8cb1751a7c9b94f4f64645e56ab5492f5345598f3913d0d74f1f64695c949592110ea3a5c5c24251d2e2e27c49bfc43927179bbec31d0e5350d4f90d2e4c749ccd62cb)
(k 8 11 0x123246ad24711055916a12a55ac314155850b0c50a8215b3ed062292aae46a32166790b55937156a961b2c2d279a1a422b62651852c5c56946ab14251895aae22c3256899338694b44e52b78785e9564843693aa161ab424c8babd022434344d2b50adc94972cb828c32ac578712857a2ae22ad1262858644556a32168b9fe4cd7acb1064750a1434b121b1c4449a66af4088ec3c7fc844e9ff3344addf6bb0a1568fb5187d94287247056590b0af51bec91a667db2d622ecfb32d7a1eccb0ca5692748e9f0519622d425e83dabd62fb79858d0c2c489919ec2764622250a1cb1a1ab449646285112bdf6a31eecb13f8993f918a327eb193bcd56c7))
(br 144
(k 8 12 0x18627686ad09d61a8ccb216476864e91d94adc918cb21665b0e1e186bb28c2b5465cb2e0a41511246ad050c8d5a889ec44646a30a0aa676cb55bdc495117d893444ad5d91348cfb51882ab51d658a3146fb093879f624e0acb58911246a3246899235192307392c2e86ad20a123829e55a3de3acb55b1c50863ceca9275262c43fe3aa92748ea865e45cfb24a30cadaae3aa11264f92555abd461f71d093b087dcdcab3fd473d0fb4952ba682ad52a39e9b6220a5639570522e7fcf413e55c44408fb173fe7a22ea51fe992667d9328ba4c329fe9f27691a2eab8eaa414b3d8b845e7aa55c852e2f3d7f917559b596d3)
(k 8 13 0x1f6932acf250c9427f018ebcc85a3a34e1a42c47947230ab91a849da4686a26d392bdc1874d1627bc74989633d65c3c9ea3a11742e633d15389c7556474518b73ccc61a22693146c32ad520a124d86a32024f50d1870598add3a48d0b143569963ed2351aad8e44482bcc8993225e89a162279d5c44d3279ccc3d87b589115590579b1c4f8f630c9fad89f30c4ea4df656d56a327a0894f5f6c32ad4648c2a62e9313d42aad970f6992312363880c8d46ab1864048e9f5570f1860cb8ecdcc71970d58888a1a9f5e888c7487c048793d889f556d321634c91aacc3828c324699988d3186519572380863aac82ab50222648d46ab23a8291d4155ac350a7491886996c387887111459469f146c369831e22990da87a3c85a1ecb032c7646a355aa5ef39)))))
(br 126
(br 105
(k 8 11 0x9f24cc24296c89a2e86a326b1429b08cd2dfe8b84ba94494c2a126225d3995c1527291fe94a324c52a44c46626710f65588f61a552229452c4c8987b86a5498c15124944952b84a1e19e2e9508f7fc4d42bb2b23090d8b8f344c3ce1b1721a61a0a224ad334457222e7fd2d2f44cc350c544463223286d051144897956266a661c644965e296670d4884365a30e32914457225e89c9451e4b0914a2ee4a9930d42f7)
(k 8 13 0x11955c4c1ed42c304ec3e9633c49d571511f4552f2f798a09431533d9643cab89892d0455b0c464de4dc86c3e76679255593361b2deea908aaae262ac8fc15e6af11f1259dbdd9622a7baae2628250957134bde6c715a4aa1a4ac95bdc495ef13558a0ab49da8298c3488a1af706196e918685bc249d98a561e09d48ccc4c9125581bc9399a62712ca44a453b130a0932932ae56f78c884ccc3fd096594f586661874b95a54929194ec4c2264cc650f4991323d561ed86f75083086114e9d13a54d570998a241272b9493a232a4ab484a2e8955a444996e618899bcb724d1e6387b23cb7558c31254252661a3c619ec49a26b74ea860abb))
(br 105
(br 138
(k 8 13 0x1f6959594d9c50113331df60dac34247f959094da8461830d128f558c71868f4d81ed63377d897ae44494221d728f95c445c8b9498a14e893a56ab2e5621c44f6c29d20a9e9234ad62ab162b93684dc5c50cacfe284712021c489254a1b0a743ea125295224d0958c34358b11012c50a6b4b838ac526b99985051250cbc9389724e6697ac58ef30a12a45593e855897652d231fe5ccbcb09732b09ea9289888f7508a12e4aaa4a7d58cdcda24a79cac1f56250973233f8504a12c6972f0fe4496323638565272b48e1e294434e280aa44b90e184a949ae44a893978b90c2c743a844d93e434c710ab949ac666cb)
(br 132
(k 7 12 0x434f317212f445768919688962b99e8b13ce1a851ee5897608558cf458c35962e50d79a5431d6218eb14982e529958b931e5eb165863d1de70512f50888a443d91e10e49cbd96a17b83fd2a9114795a26978cb1268f11eff99a8576024cdaa19498e1365dccdfe991fe9792995a66cb0c7a38c799bcc7f8f7558ab3fd2a15349cdcff3dc9bd1d3332a156325)
(k 8 11 0x935dc647bc4480bcc4cdeecb099ac45594b63c05e62ed01479234451311e65ccc89b1def2509d4a865a54808cb999ee85868b121af7247011329d2460a1e6b113d47aed011238293386855a468f89bde4b3902965e9165850a1b2506b8c8a586bcd3a46447c9486a2e245fecb04795652a267b115d83fd23253cc18655a464711091d2d1e4cd23658911f70f88a1c2470d79a541ac99919960d6449332379c160220a86c9427b3b878a924a99a461a4ce02cb09930d4a18f2392c45ef2d)))
(br 123
(k 8 12 0x82a4cb32321bc9382aec599865d8c79189d31c37aee0a1365db1d421429b06f4168645626bb1198984fc862c696a991aad1f250c7559152ac156c38aa12bb588c31871521f0917655986c71254d9255daa54221f3921250d872d29e24739618ab42e130510b8492350d87150a14d96661889a1719186498c337c15760debb55c9522ad0ab9290d9ca1213d49557230a99ea1a21abb4c8bb61855cf612284abaae4b0b96847aac87850c266e91c2e2b1121e28487a6447a465a2866f8a850a450f8484951550a0a8711a50c2c1630b8293b878494f32d24b092171550a4c4952d9daad8e232cf22a15c309ce4a434b913792a865a12f338c837cb50d27b0b87a4c4a44de2a92a4d42c302bc2c92ced2661aad52cb)
(br 99
(k 8 11 0x12d0bb30d0142e0b3944482b2c4752d79899bcd0b2665da172d05da3c5dab6261ff3324e5d92236ab562fb928992b4fb0b94989351e4a56c2c1429385b2c92892cbc49d1e16f382c2444e322448cac5f630c9b50858aac97c2c48d62fb888fb1137f90985aec588b191a26ab16248843a455621c4496242d768f50b0d5a10f23123ac88d266970fa99a865e2860b2d216a1a67096588d21a8089d8ca5c65a845055624e897d8932763313232569274bd72464ad50c1414e8d3d95625f4f2b60a4fd337d9338cac5e715)
(br 93
(br 132
(k 7 14 0x89c548584aa84fe4454349425e172f16e4b95695488ad04d96e9d3fe4aa199cb44352a0f325508952b44551221b314a942b721acb0ad588792b44d8f233c6f24d528f32c308f24eadd432599888a542dd2b0d12b88c544a8cb50865a859f2548bec2dd112b67a1266596e54e233d4a8cb0792452ab786c3c568cb2168f3f943286b732e1e10b2ae92ad15694adc5b9420deab56c952305)
(k 8 13 0xcb4444a89996289a145ba561a1868ba44cb21689ade0b390a54499656823d86ab8891122ecb1113c9224ceb2b74a8c350cb722ecb82cb4998797d8ab21a5594a79a08cb8083caacfb889132ac92becac9337da523ee1a112b755d047f88f55c4497c05521870522e61c3c50d5a4951147996fb589052a43ed533f2aa791264cd135b996398879f71d47ca4568889e51e256899f6795baac4b53f7d87dab4b799bfc43cfb21f131264dccd6e9d5087d87b23e7b11125859437da26b72aa4aa3265889c64fb928ab25a6f30cfb49c57c4d5b2925e8b9865b8c385a267dc3499889c96324fc23e7f257dbfd2315))
(k 6 9 0x10b21624df655c9422a92aac48c16164cdf6b704ac3e1642df689c44225132550b2c55624eb11231542c868914a89358ccdf61225cc54a3ac4a3c2e0af3))))))))
(br 98
(br 128
(br 59
(br 130
(k 7 14 0x1970b14665c8c46a1a5e93a48d6a2c582187113cc88ae418e51c8c9198491a5d3a5aa64c1968a5a46a313b4c962cb13b86b0642d30b5305962ada6176b732e170f11e18e55becc309d3d92ed34c84365efb1f64e557235189daac5ab0ccf658fb33d82f7)
(br 126
(k 7 12 0x1562d5471b40c2ed4a60bec1772f7d8af2ee2ebd0d3446622ac25e49d4b94994ab519174a576fb52b0c8195620699207115a88ea6422c97a5d4ac112f8884bcbcc39491b4bcf78eaa5f6cf2966394b8d849e82a32374b5593349c57891519835917a31d4a264a551d2c46d520ca8da1aa551cbdf60e69ca0660d64559325ed2da6f3)
(br 150
(k 8 13 0x40c2469981b0c4c9a68dbfc528c124660b4d32f31238d91b85865b4c2655629460a65461acbd69c6dfe156992f44c8f254a94146a6bed4ac140c2f55e60c24468c14c8994257ad379d2c5e83ed4a4ca8ccf14af31f71160879b044bb3e132f0a3548c394861c0c32d52c704a546fb7fb054a1a6c3091c6d82236973048ead606cf07da8d8225c8daad8e46cc369bfd33211562b7233eda60a991c4586474991034cc4446c52b2e3a88aa59ef7)
(k 8 12 0x264918f3699ee2f61f3914633c879a755132b565c8440d9e34de6c10fb978bd6599e34ccf608fb22e60b4de709182425562072323681b3d6a1626d2128d274bd7d8485ff3f1525ac8cc16986099eb518232ca381c8c88855ac4a585c3c2a48dc25217f939425e6d3a7c947b91b8482c4ab90b1c33d96c191a1e2c43d92e67ce47fc842bde667c24848b72c440e42a56794d425e64bd033de22c17d8c318290bfc1ee721f6b1608c184bcda62dcc319f3512367a16197097fac434e3628cb1819ef115ac3446da6246cf7b8ab162d3186588b167c0c46c8dc8d9ef75a87fa5ccf8482656b1b28cc30b163b2c5182bca342ac5965b867c0cf731d32fb13265b4e431d))))
(br 50
(br 167
(br 130
(k 6 10 0x2ac9cb0d46fb156485155c8c34eb2c22b117d82665b23658b979b1c25cbd0975eae4b16584ccb51579b4c16e272b157a0c5893e5ba8df622de627cb169827d72cf2c48aa5a2648b90a9596c1)
(br 88
(k 7 11 0x123294cf65c8442d2f3914665c2443d9669b04153314a58242e423cc699ec971e6c19c8ff28294bce130d1695a90334e42146cf0ff8da5e131d03fd46a18d9390c7a6a72a1798a5bceae236cf13169a46f381891b3c6995624c43a858ef32829abfd961568dce45798eb929a3ecab8eaa62315)
(k 8 16 0x18667a6430dfa5065aa50f36088dbcd8e1fa8abcda60a579b1c6588acd5e6d3129295e6c1129295e6fda5a1c33df61cc8a99e8b25d6a0a145bcc4d52ecb609151f6b71fac32f576196bd08b50bcd8f2f0c12dc3053231d4acb7f8fb2d411b4ba9596c1236658a56089932d6b0367c847e8252591b4a996c6c5287b4749f4cc845c8a554c55097f90f34c4b6230314a3ecd38e90f3ee22fd6188d1294e5099a9151ecb236a842163a3f622b91864453ea9103424fd3da644f91a2230d2232d207354cb044b5823ecc18a8af444309532d7ea06a57989925a65911222486532d8db045abf446e5a0a5549331b91c0d9ea3054b2c99bf41b5f65a8a554c458610345a6461aa4a318618655aa65a30455916a97dc459ef7)))
(br 185
(br 130
(k 7 10 0x1465b87965ae469a643d80dafb51bde47390fb5196e133232959721018f239cbed464e46998eb11f6918bba1ae59624eb917258b1de71513a49d322ed0b11f6997665a648bae8d38b91513e69cb45bc85f6c1)
(br 88
(k 7 9 0x10334c639a7212d4519970910f659a6c1129608b53ee421ec9716a34e2e7db06723fccf252f384c342a47ba064bda56a908cf2369784c7434cf644556247117d84dd9ea32ae362d4a926acf26aff6594d05f2858f4129a86ce5e715)
(k 8 13 0x11b32cb71216084592e5dbedfa2f4f363888bf4459771d5acbc5596e3065a33dfa2eca91770d19efd18e7ed046199f4d4c9211e7151862972979bf479a963fcf3a68bb61a832d528b708b5a9772f8e9e43cd822ac8da12bd0ab8da2af3638ff4448da2af369a1c2a55632c5a8ab22d531161888cb432c995ac759ef70fb7e83ed4b15252476422ad531b12f097f9031ee81893bed0f7ea947fa3a244b9156a988c54819ef236189ba5b1b14d96c0c658b5252c123a94aa6372367846a2252bec0d315ac8fd9488d9c91533e12a11153f6222148aa7e8b8e94ab907b27e224b54a1f7394251ac123a7e90319f099a8564befd40e1a9907f348ea4c8fb52aa5e6a3)))
(br 130
(k 6 8 0x32c3ed96197233ce2ac7057a22a37d84eae44ea429965bdc2f4cb9189124699968cb90879996b98ab4c34d4e968f74547dcb4d216efb3cd5e1624854afb273171ee90a6596c1)
(k 8 14 0x10e7baf440d3284b3c60896a231b14e4cc0d461463ce6628e2ec131d9661c8c5d8c31522a5471b3cdfa12d8dbfc90a130b13284bcd8e223237baac1e67fcb5322470d5885c9332d888a91e6619568113754ac4970b16595661c8c1d55240d6223665bdc8d99645c0d32cf8ead433c29696f396896bcc7fc858e054a8dfe52de72d11a1e6c152962cb4462a0cf94c34679e6234997fcb467c74bd848c323665858c756a60b3e06054cb622c325a88897264a98eb3dee296a914a2a59f1d17b1710e4b546f30a9518a97bc45fafb22e2d509242992f432e4232e2ab17f8918a98ac458627696a228712246911475524b532a32728e8a6ccd398aac5e6d3))))
(br 167
(br 41
(k 8 14 0x236cf3fc31c9784863bcc51c6e2a1ff1b96aac2ec4b5571b0ab8db2dfe1971b858c112f468cb58c55e63dcfd237151467bcb622b50ff16a4bc6d9632c2c62a90aad8f2317a8592361c3c8889692d32e42ff3cd8e162f325ccf84830e5b1111d54b3dee33cff28c5dadc67a2e2ecc77fb2c5898ef30a9519627bc462a25e8baf42eca352b0c8a8639e54af311b4c8f746d52cf7e85b99f2912986a2a908f396a947bc447f89da228386ac582fb115589236189917a455631b2129085193eb18ab2c4fb05fe30c8d2643051a3f52d4ca1c549829c8c1848a70fe5aa669f8aac5e6d318665851bec4e83ca5d72cb7b8fb246cb09245bcd8e52d2326427e4648d3293a2af30975596a12eab13abd5c92113e2ad1b1558b2da60b757a2296bec6395e45bcc58b4c7f8a56393a48d275cb2d8305)
(br 53
(k 8 13 0x86a2a81a8c7f88d9730367903182cb91a5c3cd8eab081c367240e4233e1233cff1464c8f748c44f39691b2dc67a2e7fb2cf316223573118a85d916a519e7911d67a5dfa2530d4547e91b110a37989f67cb582fb051c0c8ab2d864345199735091a8d0a28e0665c759e50467c74469332d18ecb099519594e51d58c0de610d9ca5a3cdfa9920640d234558679ae622b508b79852962f3638c37bc144159622acb197055891b10e4bb2cfd5e8a33f58649cbd237571630314682cb5e6d3)
(br 83
(k 6 12 0x1571d42d03156f35a8c342e1e1471b2ae4622af3698c342cd322af382dcc42e1e162a32ed6a3ce0a22279b1d5743)
(br 56
(br 101
(k 7 11 0xb50798ac8c2c63ad317a8a9fb0f1e6265ff2d1214c8a560c145062a968c79a836ce50958894a94b16085acd51d2425ecb5324a5151ef1d14b2d54bec234ab8789d5a8b148cd343e2a2d5fa48c58b4e3a30c52a5ef30a5a5a5e90bfe5a16a90a644eb060a33ca52f49ca12b112952962c109d9aa3aa69212f65a992528a8978e8a596aa5f62f)
(k 8 12 0xbb859870f414618c333d165dad416b0b415114b4bd8792d84aac8591b559113fd7661915425e646c8ea2a96a0af369d6c5792e42c54b0e1e3ce0a46c2db0c61a2cbb5a88daf4c33cda616a90a642f52d8d9e6a915e96c25562316e6782b8c6795297a22b3919f0958869a4c7ec45032f53219f1b12967bf4f35483da941ee1ab115f05608cf294bd1159c8b728cf384ac45b8b78287b528a358b042d45acb4fd888d34997a990f394a822f5fa8a8c13ce5a236cf8eaa45e4bc67c6c5dadc16a99968919ca2b1108b6386d1eda6f320696b048efb))
(br 62
(k 8 12 0x103091b3e36a316af316ac316abb34c429094853233d52ab1fa5b94610b090a33dce56228c2965af319efd54867bf469ced1124233d532d15284af53244488c552d60bec6190f858b728c96aae3646da62d5052acd3799392151121218e7b9cac414b2d79aa467a1240e421ec54a94cf96a64888f333e5ac17d91c5056a40d210f27f98f1591855c444bc2e1e3fc43962f3698cf2f4c10ab378e6294ab31a644c86f52aa65a2660a1835913558c2484a4296a642665aa926a2c62a82ce44b58e84867aa5fa60ca5f6cb)
(k 8 14 0x43c79c14970c133de6234995188b61976b518646c8b1ede6d316e1cc7fa8cd38d90979aac31e4642cc387a0a28cc32ed6a12da097b0f425574356c33d4645481ad62240cd36096e28ca0a3a96aacd38d8ab14655916b51823db4de619ea30bd4b636ab1febb30c8db4c5a8b58a8ab8492325a5ec6da6f3ad91c2ed2e2dcc3878f38285b96d0b0b6c31868b2ed6a30cf369879c2479aa4888c734e5a995588c67867c6d323fd462ed6e31c8ab4de60f786a9b391232d173158883d8dec30f64b46f52bcccf7e879abd030fd9488d9cc44295e667cb5824bc67c6c4555e5dadc57852cb4bd6385e9eda6f303dc354d9c85aae4919685191a5aae62b112064354d888cf96b048efb))))))
(br 105
(k 7 10 0x32c90a646585ac8d3305127a58973067628cc124e8ab2e464844748da4973157fac44c91a32cab27d0e2645593f274560a305392a436836aad1b1558bcc1f74752e2a91b0c8b9152a64648dee4e44f92f155889d89991cb45cc560abd)
(k 8 14 0x196859eebd33c33d4619ea325d96639ef231ee84879c6ca331e2a46dfa3ccff2167fc84a313b88bde5a444a324a539211ef2d4cb1e46ab08daacbb146cb7f91122255c6c91b2d9e6192f52cb179ad44b6367b87fcb4cb1ef112f62a4a4a1a669dc75112f5fa424fd2128a9fb591fe60a2ab14bc3053b7f93f67c8448d862d43caa491a5d9ef70cf7b86099f292f51d849271ef2318f338a81e54a67c5dfb67358ff22a67c24559e6435625eb1c295865e99efd18623ab567bdc28d4a25d62c1388b10b1639831522a19f0d0ea439472d94a3a5ec2443879a951d3c946fd2222d59ef741bec14a4cb2e46246fb3ccbb08b799f665b062a4949930c1a4bd4c84c93a48c8d4660bec25e5e9db2def05)))))
(br 136
(br 105
(k 8 11 0xcb4f9771712e22576990f618ea513e971ed324245aae48e93e997faac5591746c5585be767f4fcf50e10a226733747c5be6e2667f1b5193b0ab3493f2b47e0af322a2252912f4bae5f60f7256874ba8444cab27e6210f535044bcbeb6898487b093448f6bb0f69f0731ac870f7569ee5e7f93e974caf43ec56c4c90cad42226850daa71222725d42a8c9fa72988ee48656a113d4ad16a55c82167f131f72f47c9e87f22e065253d0ff2b5da9532c3)
(br 125
(k 8 14 0x3dc8baec9ba8e9fc24a987ba387b4cb1c07b42aad722ad8e24cab4bd7646d1311d4b556f71772f54af481a2a40c49c555e25251d56a10ca52a645284869e44cdd398aae5460832ad12992528d94789a5697a8576454a391621b472cc0c41aed82b72c696a2a28f2b818a34f61e43d2f7b85e895949563dd0e97aa49492997a8e7ec3094abc2a652a39f882cb49fca5156393744c9f8a99ba8c2d5322dc4dede9f60cf636f323612f45a9c7ba7c2e902975c88b116f710d968b745c0c398733cd0345c6d321171b2765392d4fc0c22e362e4ad3da5e9760824e5e8b24230e530318655bdc4f89f09f329cd033cd1622c7355c6d52cf)
(br 85
(k 8 13 0x34a8cc7112bb14779a2c4a5399590544d76a725244d2b9c976c32424a97a638855197631ca3368bb988f744c519b45daf41deb72144c244fab63ce2a2f489cfe122151522a9f10f2ec2493a5a87b0d460f70512d95b0d7610a1ac734ac774a97433d0a448a3214f34a9a465a36899e661a056ab9079a24cf45867c6ce610b134b9392828fa133f1132719e8f84fb3d0b1b1319385f0c2779fbcd4607b4a9168925c82c7c4bc25761ed2b113a0bfc26341a3bcd8e9913d3ce6e08ea8e3689b3cf35aa2e26f1d11379cfc4fcc49733e1244c898a344e36ff27e2bd1bad9318abce8249d2b1e689a572d43d86a9)
(k 8 12 0xb730c0ff52912bb4c852b2c9b98ef360c149692626576096cbc96bfd32bb32d7a3fc4cc6c46d1682c0c8193b8da12cb67a5c20d2d5d8cb2267b92f1ee0abb5e826636a32262650982a1ebb5b9134dc938a34c94e1ec9f45c15e644c7f9725dc148320695c3d86a111b56ca0b054622c9b906c14f88aa845da6440d1621f1b5191b43d0365820626832370f5da248d93746de622e06c15b81a552224690ea34aa42a48b32a666f1b0a7c6d17030264a99bc6d4626f2713d9bc6d16f323a26ea334b2d9e1fea90912560ab91322659e8304090f155cc3d86b5))))
(br 96
(k 8 12 0x2ec4a63681976658bb50a9432e9e266622423cb2e822eccb196a394b4c659fe5a84cd164b9960d23da9c2d93b45ade07297db3c05393f1bacb4d4a3ecd31dc256874de12a1a089ba94518a39ba6429ca34c8a122caf15286917434ee57a8d4a2968b266a35bbec22d46296695388fa06a70ee4b51f27a8d32d394bcc1eda65d837ca5961ec459a4658cb3dca49491f40d4e44d1f51a642e62a8fa129f7985045c9ed4257bec4fbcc7da26bb24a4ad3e4ac13d167dcdd3b90895a9cfb94c0d6e42427e12f33ec3d9161ee420f6a72868b3ee5303081ae53e2d66284881a5ca394b2d9f05)
(br 132
(k 8 13 0x46cd314669a8428297a2552f30bb50adc4c5524c542c30bb13d55c6c8db4c46d56296ab69ca5fe282ab284d3051aacd32d68221c25a8d2950a25e6990f350828e8228d42f3448d34bc74698fb34c79aae822ecd3226f33fd4215631d42f39f8d34b8ab31c97b4c285a6ff98af4619562dcab0ff51b0d4228c61c8490ae4799865ba441e6933fcb7518b757a84f6146699215d8d35ea64698bd5da44899e65184aa425ecad76a11a628c55b1d426d98879adca0889a8caf50a42ab03fc9350aed7a5043bc845da85575b0f332d46126ab6994154c49a26b70ab2dd3abd5dcc5120935d9a72f3fca98d3242934caad2f051f63dc8dc84909218d9eefb8e97a196b5127798f77da460acf)
(br 92
(br 148
(k 8 13 0xbd33c32dfe40d86146f39ba84142a3798c396aac61c3c2ec4854aa36186395e81244296362962aa179861d2c91236811872167bec4995629428cbb5294b55c5c50a65fe22e81103b4942117a5a2acb40c4586753a84f2a511b47d039892250a65e621a81a3e7b21a87cc429d024ad4f50c5443d03b49153c90328642a561b4c5588b658a3a9c4cbfc3dadccf818ab132a107952b1c55abde606952a9c48a42996985299e25d02509e45599e284913d8af34c9d2863b1516e67c85f648481997310cb150e22ae42a506f4eaec90a624892152b4d8705)
(k 8 13 0x11361b4c5a91b5591b44da699196619560d655b0da6bd0286368fa2aa5186bd69bcc5a9137f8f72d4ab618cb3ce6e87829e5ef325e8991395b0da71d1e640d462ad764ac5ec4d0f6984558ef30d28ea1ecb2b695a7645a2a87b4e9e0c72ecd395d24799763cda6812f54e26434cbe1bcff449a447da634d9681196cf5a881a3e9d2443b8bb454388ef1f95d2465849b4e5647cee9509d8aa3ebd61c1430d9e1f6285a6c352899a2e61b4c5d9564b8c35a8c369a65fe284b52ac5092665956d3095a95f62849908b50a95a6c31324b55632d03265f630cab5ab3e3a32c25cf703276d30f6658af28c57cedf64ed2b69aac29cfb81adc24df681b3c698cb299033b82e9a6a595b0e0b21))
(k 7 10 0x932bccb7da949b9f60f73798efb52c743ed4a12681986fb9490330ccb13252c6c4b93237a6eb50a58daac61956116cb5292d274276870349bee3acf19628cbb32d4a2d58614b96a8ccb23a2955ba0c6d56ff))))))
(br 103
(br 130
(k 8 12 0x2b4894449385ac9d13311872911f49d6a8b986b929609d84c7d11519192e44188384a25771308315b4b51856e133f2125e9974b4b8bd17a7b2228b1724f8b54bb2e4ef30bd41852a5cbd0834bc467e09765cddee4b498a5b130bda5cbd76fb24220e6216f54d0731448a5a87215c85ad474eaa68324a93aa73d125a5847d2d86235162748f7dcfe3227ea5997250f60654e92a569127ba5a9c0ba7b53beca98fb9f84a95a469cd1fa5b0e5303)
(br 125
(k 8 15 0x1154588b8d9151171b3489765a948c89703ad64a54bcbe36bd25a6584654b2d5d9592ed7b170bd32d0346830d1aa9196ad1864daf5ee152569ee8d15abd8a82b51acb09915a8d37c0c30cde106bb25c8d9cd36bd4a88b08b8d93386cb411b32a6cfe7b8f34592e0cb2d5d9dc20d2e18699a049725e835daf4266835d8834bb2c11695484de25c8ba5c0d4b2914a1066915a7b4b9134bd764842da432f1064dcddee12a96a42598197712e4f9364f5e74f05b9ea2612ef390cfc26ce626c9ea5de7374be3711)
(k 8 13 0x11b40d133fcf32be295061a47b3e93311086972a590913485fe25f1b12f52c36533326a3a996898651126595a7579c242068aa06528890313abb5e8f3093a7d163dd86cb2a697986bb14b94aa64fc0d4a4a5110f31e72faa8a78aaf44bd7609b99cbde626cbb5e894ccd96a54b8cb23689a063cc79c0c79a2ecb52d347f91379af45d9863dca365a06266cb1462b461aa4a3a5c0e2a2968b30cbb0d65d85d45c0c5d92e4cd4628c19e96b945b2d4b2946c648c84bc6e220b696c6c98a33030869a54912a998dc45462071909baf6334b29a2125b9a82553f1b88a8c0692e67a44c85198188c9729f1279b9a6228b79881a2c2e5e622dff4b61884b0c8d0b990a0228d173cd598ca944baf425cd261c4596b5)))
(br 121
(br 128
(k 8 12 0xfb4ab0c10e35a44b914e5a9377da553e25587110b74a9092e42e5a6c39a8571f6939278c9ac45e1a5c9039b8b78dcf6228d051c44ea28447c90c0d3ad39a888bec50a6ad34a91747caf1225c84fc6d37acc456a99236638539ecaca6d2e31c236a5a6719aca6a97358195f65ad6431c7398a649ac252abd136186c709f1372f4ea5e5a26eac9e499065cd696b95a94b25c54ca42f4d73712e25c8b53ae44594ec708317a97ac897a6a7632266a34dd1b31c51a7420c7b4b95e24e7b6386312d16a70692a4ca15932a7cc33c83f31d2a13788995467f12e19499a970d968a7a9aa4c6d0d3b84ea5cc75e893a5cc76589ba7b1b889adf6a5)
(br 83
(k 8 12 0x294bd17b410c33aa224c8978c712f1bacc557a07b509bc27e068312f5253b52d3d3da5d4b1918e0ceff31d298192740c81ca48cb1d060a1978a13da94bd4b88ca064657b1507b30e064654329a5c1452e0a4a61a24f0511598a32a51864c83d9176552ca5421063da955e31d1b889194ac63a373123625c7386839cbe33335ebec81a3e82a2240d112858647c464d70313d81942954c84ad870325e12e2cb2b45ae49dc3642116b9829a42e642456628c8c394a854ad3)
(k 8 12 0x8caf51709796a3228da6990955cc14415594c97a27b795645966f49888bd8cad4242ad284d212ead2854b14a568a550b4c468a152bee9214a5ecc5525045692a50bed0530e524450520aad232505117da34107032be825aa0a4444a666af7dadc25e99d663246c46e833318efb98af513150b53ed3e6187d899a2d6ab952825d036996ab94c85cb0cfb0b961c7e0a29430d7aa12368f9598ab4cfb172172c38fc166219696cd4bd8484187b26c83ac9333b93d1334f9875965a948a89b25e6689af42f64e95a5e2b2b530e3f058c8b328c4492140d1f5cc141064b9de321ec8b1a6a35c899a5cd3136518eefb8689765a9406534a2ca37d8a594b51c64fb2070546adc40d332066590650d2e322843696c569426f23e83828b7146a132df647ca12564d90f0369b0e529d)))
(br 127
(br 93
(k 8 13 0x4a4951092652932909264a7ca4ea265294ab0c0ff094aaf490a262674994a9494a665ea5c44d4a5e861d2ca5a8c2f62b13468bd4bc64898971be0622c6f6593b125849039888d8c9bd7a25284a54892124ca76a0a96a15b9130ad284b937cac8f9314657a44d434b61c1488888c8505348a14c93353c7f29e65a2d1129f315c8a108b5cc85051963da56520f644d16a1116cb8c8a3a964a5199dc1437889113194c88f25e132f5e8465424657a8b87f8fd2c2234956a33131094a4ca569214dccd86d3)
(k 8 12 0xa70a52f53a9b28252a8c4256ac312e90b4c598bd658a1465058189b2e50322ecb10d99a4a8baf5a646481c1412a5ec3519a589b81b4d8630d0318612f3f51c30e334b50e070553ca48c9094656a2329d224998281eca9a6d6f030995aa331b5190304bc6636bd5990316aa320640c9fa5af596196a3212b5028d3b4d4a6071918e5360611926d3b31a5c15862e49914a8297a5c9333122e4c9872909f8b83dd2d87191054da25a71f0a1898ad4648295a8ca2c829194153a9b81882c0ca36589b44503149465164da84cb26294a928ca75a62971b25222d1247d1b52e324dd4b4dc0d6e46c4151981a6c232b5a5a0acb29212f5098499a36528cb4d7a2864a5315cc1452c53c167e22c8297b4b89c6414a7d0f2ada4972525290fb194eb4d8715))
(br 130
(k 8 13 0x225193dc69a07290a73ddf65992918494a2494a329d69931425191a7295dcbc46577170fb34dee09969a2b3112e7ba063dd4769c653a9f11f4562614e8aa84af7d87dd1c5ac7c2663e9091f8c9253ee529d1194e9721424a97210512a3965106899d9ee52a781889c244ad3b46c644ca428491340e329d12f7d89dd94a0a2607295dadc4662a265311277b86f2de3f0911f4fe4223f3f5ec653a465592128ca74988a78cc547dbdd8e15a5292a1a53b2114a4ec653d20618e8712a7b8f91f5391f7b81bd169d29423cf6294ee952328d5dd7c5d83faee3e7ba657206facc7c12b4b20dee93d0c538a7699762948caf4aec45ee2942ed426f93bec53c7332d3a31c509ccd35385096eab9cd772b2325685da35721bcb729ce62bf3565c0e52c3)
(br 136
(k 8 14 0x8caecfb1ee5db4d1720621e4045a9332f4bc6d6612f1b40cf76588ba24f709b8bc05a68722a25f1b40c8dbec8db4e02236b33ec9db4dee9f07525515080a55155088929e1e404a74556aa38da2616b0116a87a9e061639ba36a328e9b106136958192f51c044bd46405292534781a9df644c3ee1aa51537da5421afb51a2640c869129488dcf612fb4aa348992aa15dadc89a3240d6a17713419034ae1e184bb40c142a55380ce8b1fd4ab95dcada60734aca497c0487a42948296535d97bdc4be1a5c890a6e52434b940484cf47b937294aaec95895484f794c55f6c3)
(k 8 14 0x11abb2d50f176fb34c14b4b698b509b8695a5ccd4a59989926a27a8696e9594a34699063eceea55dcb40eb414d4a52e5764ea2a4d6024d4b72945ba6a2ed4b4f94a844657626c97aeda71f05ad66663ee4e8788124e52d6a87cd443cfb51a953acb0950d39ac35254e8d38f90d4951308f61a55768a832eb29d09d69c7cbb8c84aaec5db2c39906fb1f632e1e2b2fb5db0c438438ff4b599865db4e5230c39976fb34c30e1e0fe9b32c2753624a8aa6e3627c9d65d65a68718610661ca5f61772919c4ceb31b69a5602bd))))))))))))
(br 100
(br 126
(br 98
(br 67
(br 122
(k 7 11 0x43c80c6ca0a36ff0911850252d2d0d665dbe1a141898cb2ae0e81132bd9c85ec1d2d0a79e8a799c35e280c8c6193f4e44bc4f5294253d2c978f6978689929e37290b591849cf43ed2e562d43493ea78d829de29c8a529e974943484af65f11)
(br 132
(k 8 14 0x14f1965eac292cad3d15e282796593c5097a495411173d659849b8a614e9e2bc8db2e7a25e93959cc2e6761cc6592f29ae69e2bc9332e7a17b1b17a5315b88a2ecb95a5c4de768b9173fe9e56c85276af1fe8bb2e7ab325e4bd139697a29cb1162ff25e58ca6765853d88b3c909251969bc5c92a6f1bb088dd9490a4b3b22e8db2e9e12645d96a512697996b12167a0a19c91b4b9c48da5e4b92650a143e9263dd3d8bb2c215268f95be4a98a5ac846d26f93feca173173fcab969011fe9128450aad7a24b53296ff256a993da5a6613c9749c5d9707)
(br 127
(k 7 11 0x8f46c0b178a2442be4a68da7c2c50a132595087cc5c995e8bd25c99215664cc7d579ac59947578c21e2af25cfa2cd327b1072428dcf4fa484a0cb56a2933d51e4a10b3d4a62eab16a3e92528e1cd4b3fc867620e7d2d646157418d86b1f36f20e7cd1c58ca62ecb)
(br 137
(k 7 12 0x4348690755c5cb797a15e812f60a2245e97255a5cb3157078bce52115625d7a2c48ba5d5e274971254e6de33985421567128aa113a55c950af90aba59471575b9c95b46cab4b8a5c342ad1e3da5b6f25f1b9e8b946e571122215c4b9566b4295e538bd20f1717af999855a14449625295653c44bd06b1ed0a2cabe8ef1)
(k 8 13 0x32c8f2747caac599964793a50465be5566114232e42a0925485f229cfb889cc299964e956971261952b22e535ebc48da221f70f14f1b7987d2568da9e4627b2b3cc9e92e42c6c2167afb2724292ecb8b9233e54712e4291b789f428281449661cc857cad439a9c4852988bec3387c94d0a65c5e76af08b29e463e61e4a4f98d9234bcfb8881f46f65d4c4b9672f22265ac478be62e22f392467b2422165248c90a731765ac446e5224e4278cbc22e8dbc61a22ecb90be69e22ef122f394448d9217d9ec416428b9173ee232f1969c865c84c232d17788671ec534b84ae2f394a51142ac4918618b9e21848bbc61a3c6224ad3d90be676b910d7992f888f61eca1256368a62fa5f2d0913c67b119188bccd231e647cadf2256af15e7b2ae0ec3)))))
(br 123
(k 8 13 0x9d9f71d12e27b3b47c242ce22f51ea898899ea8f59c8c12eb3488bb25ccb2754a23a589f23e4dea71f25894d266f9338bd97996975cc5c4dc4751748d16b94c911528b9246f544c2c5163dced2ecf24245c39bee22056bee6e95a963a2cc9dbe4458f648c3427a95be6768f041cecfb9b8f9959ce120a63dc441f2a4c44fa48d149d9f28bc3626277410cf9dc04424732128f9dc4416d1e4dd1640657237aa7c3e51d958f59187f23c4ae3ab925709246f5b187c884a83538ecac2035d0f683d05eb2339941474a0c4490a467c847c063ab589732e2eb922e88a4232c8fa0a944792e6793d4adf3099d885141428679f253212a09ecfa9f05345a9c4090a8394a0f7113ea5c48c84cb6222947da0a3e26ab15a3d54a558a10a191aacee26488a7483a4691538732968b2ed2324699be53ec3)
(br 88
(br 75
(k 7 10 0x4ec772769311740a14499062133b3b9ec8688b4f93b4a4f61edfe22f4f05f7887186ced26a50d6458775588dced263fc931271b1273b0938ba2cce24ca129e4cdfe9d9dcf60d655c5c51497cf5f309226918a6cf5294ce2e8b42ae48d91b5592b0a635c6c3b89f29cec3890aab8489da4d4eaf)
(k 8 11 0x7f8d27f1e2af22219e0665a2c86a5230c61ab68b1727f558fb10742b0d5ea116622507204831961450a7721a3690248cee30e0e7b57a44618ce8ba0e08a458fab90ce3d9e241e06c33b895d1c3e50b1713b46e7a4499ca392b618858bc1d5e930f915acf848f948c89579fe1e255c4c65abcffa388b24444ce452922611fe52bc444cff9199e1ff3d7ca162e10a2162f1b1133ebc4ff19ead2221e33b45d5e28e22e2ef1898f97fa24ce147819170cb919f33b78abc659f2ff3ba7c2953e186790f24090338abd263c46790336ae4869724a60678a951629e89a76cf41d22a7))
(br 130
(br 120
(k 7 10 0x3bc95170f9a392e0cef98ba9491a3e9989719e2e0af27a973dc8d17a7ae47c897378af25cf629d561134725c5688933c5ca74fc4c25e469085d8f69727e661dc65c1e4a1a433a7e2eff113528913b84954a7cc4c47c8d4e8b89124e0ec3)
(k 8 12 0x2e4ff474c34e48b8b991a3af919e5292b4b825d4b1f369f30922e1ee522e6267f87d96b1d0f98b88bce63ab93fec281083b0ea624683c76c24bc83c74c32267b5c9390adced2b5ed86122bd2f12e838bb7f99f1d0af3ba0e2bd2e7b06d538732ee0ec394a4429df62acb98b88f20c8925c7b14e4baac1f51e30cce4b8973dae626257294e41cc9736cf6122943da649f23e7725e4ee12972969da5b177fc443d94a4ac8bcee3a2951d42556275861dc9732c673e4c30ee4ba0e7b2469584999e764adf26191f48c4bcecf7615c9234ed0913b5ca132f1f61269795a0f1d14e83b0e5241c670f6559dc9da8e1ecbb99a7c53e528f877ada669da5dff21))
(br 137
(k 8 13 0x9c92f44a467b10645a7c52e22112529f27da08f992a128f078a94f9618225e25dabdfe534b33e53e30c618f6af11e44a7ccfa399c558909e2a0bfd235784097b23424f90f99ca6692bc448de246d4b2edfe1e485185574147c1c558c3578534bc959122bc859ed5c409e23c512674fc5c40a82908b30f14195622d3ea58887d11ec31164ed1eab7c86b22c4343ec4696204f99c83caade28f9185cc84274fb11082444d69167883ccd570a5102f941eaebb20e33d2c579424e52288dbc88a668fbc62ea712da09f25063a2831d3e47ca7e762ec5095a265722135b222b95e9ee5e282ab141ada3e7b9188fa229904ca8643330af215760af3a9567dad89999d05fe4849787d539454f61311678531772f2565686383ccc4f9562acaf244b942cf62e97)
(br 144
(br 127
(k 7 10 0x11283a648ba0ea107b4cacc41cfe16a3c90739a643ea74eeab0ae8b8c3508cb24a619ed3a32c78a067b48abc4ccca1967d9e87b32cab3b85d95e7d22ea544a7c4c95a29499358a528489142995d8ada3e99558ad2e44ee12af15e568f94ed72772124ca84f697)
(k 8 14 0xf927c3e9ec3d85aa2e81284891f53e5d09f33e6e3e4f22bccb2852e25e7c93f1b5392f1e29f137a39372ae7af98ba94099bba5e468b88ba4e5e24ccf45df248c339174b94f2f13d8bbe676b908da76734c94a4884f853aac9f9ea944ae5e9da5c5292227b1b39b3e2246c55c1d2f27e2e12e49ae419d2645d96a50935c956a17cc248b8ee48c81b3d17a7a564ae0e12f3320e538ab33d2f5b2669f94f9dc063641c2ec9da5e034f1177dd244b95a65845a949755cae5220e5c94a56b3c67acc8499e0e7093baac9f0fe55abc2664624e764ce2e2b59e0ee3ec2556979b814e930ba974094212e7b4eae450849a9c81ad50215b9d956973cabc3997611765a2c7f308933ca943d92345ccf35a46c31d016652a75288ba952356881a46773d87cc5cce142a7122af20695a4e0ec3))
(br 151
(k 8 13 0x7a9727fca45c91761ce45d867a2d4e3fd2f0921a8b9867f8bd286127ad0422ea55d9662659e4788fa7a7a8ff4499d174f89ea94f513d3d516cf30d4e27b0921a1ed7af5212ff4bc441ed722f53e20e4ba2f0d3d420d2ebd52bc43d5663fcb31265ea952e21a8da4cf55387f986ad0cf19d2647d294ba947a91761a9de2790ce3c54a2958614a670c352c5c7f8ff142c347c1d765048bc4488a65662f4a1444529430927a958f1a7ae467a22508a15c966f50ea949114c9091bd7aff4b8a144495a9eb904ba4d4212f2b88c24498f167867c35e6f5081ca502529094a51136b0d4e6b)
(k 8 13 0x3fc7fc1c3ce6e99c349699614e4bd044b94ef17a92d32c65bfc9c94ba09e2f583c8c9194129de641c57a5dff1b29e5049184842a5c29682ab7f884a4484d0424ce240be55e2149313a48abd87170f917e2e057116a67cc5d5e14e5aaacf333d1b07d53c8dea46d2b15f173e6120ee53c8d17618a5c5c4bc6dff1125248c5c95f173fee23fc408b32bc9748ca424653093d92320f1761849a95f248cff14e578a555c5c5992346d175792346c39ced4e48c4ee127fc6d576f2460ae4ed57098b91748c57c6dfe97a08578ab29dea61c8cf9236ff7889729ca09f3172364e6464e62e2029dd4e52b905594ef14042ae0f4191bd448a0279891276971a42ae0f418b8a57cc245c5293e43dd052e4a54155bfc8f8778bb0e9679))))))))
(br 128
(br 102
(br 121
(k 7 12 0x109429ea970892b9473d8970fb2ba2e89468429ec91a428ba3e8d5c88d05946a256a24667c9446d375564212f55408871dccf11697869d4b558a6c6788fd1c60c5c7da3e869dd3623e774791b23d1f08bd14eb0d4bab42be42429ea2bc5897a57c8e4aa1)
(br 139
(k 8 13 0x2e44dd82a113b588bd2369759860c6c78a1ab1539d456849ab59e23ea72b461a52a1608af19e60a9cb318224d9ead3ad144488391215cfab11268f90757a343051abd4d85d1e2869f4891e28da354e0de9b23e9f24d5a46c224ce56accc141d43250af33e365260e46d4e29c2f60e9b1364faccce27c9d9f69356ad45152e27c975682268b3b46c5da369f598b32bc971668728a8da7d4241c54d57b891dae9415ec945992e838bd2e59f55166474569725767d153685)
(k 8 11 0x4963683a6c92ab45893b40d1b46a9c4788f9d8ab9dd473dcf64b8a125c25ca79dacd3e41d862373f10a5a849ab5f7371362c48d91eb553849bec36a3d5b3b67c7467875618b31ea8b4b925276b524a9e8c6678973de76ad4f8871669f1415991b4f9f43d91e8b10e47b0d4233c3d4af3dd1c47d3e1ec9fa399c3c606164817a9332d57a8708b429ea9713330c7aa1ccf2c93330d0221ccf2d5335ec1d362344791246d0d5895aaa9d41f4795888fa7d5a47c33c0caf469432511b818b357ad48d89f27a8d2293d5052936bd54f23)))
(br 122
(k 8 12 0x236f3237111661e242a655651c5996b074d8b92cd2e30c452d461a354f231e614f1b8889b2ac4dad430d364bae446861a34d646cfaa71364b91b53ace4611e8da3e679871109729e228dbcc5986741d360ee5060e7f559414b89a9368d50447b0d4f23a59e42e445acc83a844dad45c9353e8ab2d4a7478aecf5294d487d056679918998a7286971916a3d8d246c6de6079aec8d2b16a53c6c2c8da5e88f284a7958a78dd2e228711f8890725c9f2ac61ccc3d8b923cab4b99f3b8e84b8ab3eab44f95661a845a843aae82b3055d2e0ea70a7348ab5c88b2d4be184854387b15a8b504a739a3e46f7)
(br 142
(k 7 13 0x5d9746b0b93d9969d2b44d8fa7d9664e8fb5690319655c8c919233d9969d35cd4659558384cae59e4fd3b59ad432d3a15e61a9ca10973da6ccb08babd969d18e619e24bab4aa0ab83b2d6a08b638534b8972fae425d72508a183abd0ab116a428cf458bb25c8550855a5ccf9d85155a508bd4bcac508cf56cece633c4fd5667a4633e76276ab33e8a8510a5d93baead57248d86f7)
(br 132
(k 8 13 0x2e483a3e9b0b14d8e6ad2f49e8e652d362cd0e7b93b21d62851820af2863665a5cea1362ed42c10932be3633a5c3dce6196f72c4659d52eada28b333d0720e67142c10c1a58b37baf495a76162a1a5ab425d5acb9a8cf13643acca0a6a304b332e7a909cc5999ebb5a8f7172671431b32c9e9624d543070fa22d3b5c93d4db3c2646f25c9f3c90e2e487589357bacd0b1708526c9b90a43a863614e509acb121d82085948a79dc6d9e17a569625517a32cb1569d4438b12ea152ef3)
(br 97
(k 6 10 0x18e7bc7c8f863a8b2b47de62b2b529c2971fac8f1a2ab44cd357b90ea18bb050714b50850a1c6b9692b52e062b4a5c7c20f354dc0eb323)
(k 8 15 0x972ac9f07d4b94f2314e4bbcc2d6824fc5c25de7210853c4fa1ec25de68d166b59084eb2ca716665ad465c5cf3aca1c45e6a9285db2d3a0f1659f50a5aac440c97505e62ce2e358853cc266cb4b88d59c5d0e29c25d4ef31e2428854bc5d634510a5a858abc358b142a5ca7065c0eaa1fc6b2c50a40ccb5aa1c538854db3e464f49ead4ab8fb90a9632c855892152cd3358b8b2a06874f494ac5e623287246678ce4cd2e53a2ea991148d17438cf48d171969d19e47d2ead58cd49a91754e7a4cc7f33c59cf50e4f52924622e2f35589ee850873cd1710d43c8c8b8a743acc539214cb3d1ab59d91f2069d93b33d4e33df71111b47cf2274854388c9f445a1562f3065d2e6a46c2ce7a7ba14f31664ad2ecb468670f74bb2c5999e26ccb2ba16a612e6799c5db2c9d2b44b99e21c44ced668558c5e8ab9))))))
(br 123
(br 122
(k 8 10 0x1094cc59956b08615093315667a44a18c95330cc72ae824ad3394c7429d2214ec340855a9c45956c3508b09568f17a44d0755a844094b4790755ace822ae5216c479ac569662857247a2c25c89a3d5a54cae985667b0773d95d5051eab8cc8c19c9b850a1e1a7d9789e9422d4a786cbc979564f8f627c7b84c7e7627f1d15661c7e261cc45986a12cca709ed75165388b61ae43e8f6ab16a2d57a1ec8b2ac9dc7c45a761f5573daea3e4711)
(br 92
(br 130
(k 7 14 0x4a425ea7191273d2928c847e928ca0459af65e618a2c65f219e55a3ca4a5a9ebe48f9f6c3b8a4491a3e2f430a063215651d272b48c7d92347cee3a48d8611f2b7cd84524d25265e619173ed2f9dc44225324ed76127290d28932d4a25c49b2d3a1f7390fa8fa5d5b2114a484fa568aeca50a3ec90c7ec22ac972669310ab310e49beca28939c9f632b1)
(br 90
(k 6 9 0x4bd9e2069a91a3b1914e8e8b8cb46590b4948be48b8f99d8991f2933093d4ad2f19f3b5dc841fc8b9e84be929ecec2ae3e96a5f4b2792d12f9dd24559673d4293d11e2ac86be4cf3bced7711)
(k 8 13 0x5e99c5584ea5e2ecb11f588ab22c9311665a5e22ad1562049115b115391916691ca54224ccb4e994232b1156619333ed9f618e9074a5199191d1564cd87197c88fc2491a5b138891d212f90ab2ce7a8107c8b329c5d569112e48cf9439563e586a122e7ca52848ab3e5232ae65c5e32b12464f61212e8b2ecab156b38b8f9618b3225f711a2a14424c38b8618e91d30e5242447c753d7c841e5af928e8ea5e91c648ea8aa78614995643987295088ba771d4244392619c8545c643ec43acd0a17d272923294b2d622569d9f6930d650a649d850a2cfb14f3bae850a2c509ad2e4ed76670879d89ecee2ecb90937584b0ca445847aac8b3eccb94ab45391f8b91f4bdf63ec47c367689a2424c644698633c9330cce978ab22d09479171173b65cf622a5)))
(br 86
(k 8 13 0xab48c2c68a8692155c5c3d8cf478cf8683090a7723c9755c443aa6a8e867a3cab88a0a27b351d50526e1ee5e8bacd0720a4accb2ae2ec12224bdf611f3d43676cf39c24459964b51db08c19e8869571748c3088b58c76321ecc1284b11474cec31d16223e47aae3a3067a86cee524ecfb126658b09ccab31d0d9dd7455886ced2650830ced96979080ca5592c739ec2445e3e23df61175d0e6fb45e1a24c8689f7d9cc7da3cab9ecec4191e4588f3d88f1ed571388a9444c63a1aa51135162246543234582c5428b87b22e231323e41d43235592f1ec498e641a944467a97a52c17db0c9aa7a08b9aac48ba8491849b3cb38ba0a819c92308b86c5d058c87b33c1dd2345b0c40a4c458f661a8652cd)
(k 8 14 0x32c5851e3e68a2447d295571308f9492345d1f59b34446268483ec756a08f4764697c441c48f959f6935292923d9a30460a7449a95862942acbb4899a5b12215691528993285ac8c7db3512bd12f2c50e102589127b2a6bb25efb4f88bc4d568559832a2f0915621e2ea565c644bd3b08f3ec4e223e4cd2d499a7697a9444d3b9a935669095a89dc454ac18b85eb341962f135987d1c48f1f26509710ea58bc25970d17a9a9173290a28a9f0853eaad178987b23a853e49491744e6ac10ab8ec1d8630c9325317668c323a5e8fa1ed8666d143350e5d865aca87588524fb1355855c8d07266f961a144751730e5a17a8f0c345b1c8eaae82186f9116558f72311255c5e8a2a67dc74c394a963232c2ecab8b997350c388a2e0f6c39a9948b897a2ef984986750c3968448737dcec44c4e224bd29304cb8ba961aa1))))
(br 103
(br 92
(br 88
(k 7 9 0x8ca06889f48b93a3e89726d5b1f19a4e8fa40c53c7ccd338892ac3ba6c3ba5d5b350978f82263e975683e9ed3b0511626c3fa5c8b34835a9c8b81a942cc8b338b32468b2acfa11f35a5c4ce7a8b2ae2e85)
(br 120
(k 7 12 0x11d3344cd0b050a797bd426c995e8fa26b1b47d1742890c7486cbd4a25e82ce43d65e82cb43350a829eb1dbc9847d94e4bd2123acd4c853b344759a9925e90a948f92d8d8cd8ea14c36522213b88a9452c3488bd65e06924ccea590890a2f491ff1f8291722e5863f354850d66a241f31b439171371d21b4f978fb0ef551ee420f67d23d1f82a74a791132a0a13246c8d117a92347ca7c6d0b3d)
(br 136
(k 8 12 0x3d50507d2d43da1673131172650a12e4d9e55a52deb2f099568910fe3b8f543a656a4152f1564cc4d0b652422d50548419c8fb3c4eca10afb3d9137c8f521aa391729e3f451ea9d9452b73989d265e8903cab4853d9093d44294952cee5f292265388f24c8b2ed6a3e52f8b88713643cbd3b11e3dc4c29e2690c75f69d23e91a2612e43c4c4c90945d5d52cee5e1ea42a641e55a4ec8b42c24f62128ba15f33d)
(br 144
(k 7 10 0x4d926ad1362b526cd23e45d2681a74aa89347e7a24c4cd553d66881d551f3ed3a24c29d1749bec999f68bc7d5b3512219c7b448fb4e89b24c44c7c49bed5b05276a387d99c35a6692a786b47c8d1fc8b15a33a24d21e48943433bed26a514e2248d2ad5a27a47d12a7338ab2ca9eacc774c93b13b53bec9913b8f94f4ed657d99d26b5)
(k 8 13 0xa53698447e7b0910a5a88ba6d7b3923a5e88f47dea425172133d428bd4760b2909da671d42be44ccfb8f88d8b824c8f30ad6325948fa2f3d848ad214cd13d4291f8299a7b0f53c90966a365226b1b45df246d172333347c96a6644d199192d27222e333382d9447c99c8c46c5e733d1053d8795691f22f3d267054288bcf51a20e84a3cb32670d45d9b29b8a045e846ce4f98991f44c9ec5c9e9eb2917b19226f93587cc6d130813e56b194384be262253d8bce424cbd978f64ed337cc648fa2e23d4e59ca59a4a53d11991a3e94c1491a3294b344399a48e2648d2945ea65723e8984d10b3d8ba1223f3d3d6528d13d3d5fe154853d6524cd1347e0a7b23245e5af9b8917334899134a59b6523e89a2e84829e3ef594a34215fe19a853d65225b1347e0a7b24622f3b8992966c76c291)))))
(br 86
(br 102
(k 7 10 0x23a3da6c3da5c3ee3a9312345e7224c43666586128ba6e5281042c6d3e1031f4d90d1371f4bac43d66a26c9f1ea414ee9720a8f8c83ba5c9b0ee8f94b0421a8953845d0244c6d3e22e7f4d8869dc4dc7d2e12e94c348b8779bbed2721)
(br 88
(k 6 9 0x24b395594e274850ab42c253e7d10a53842c6d3e47d0d4ba943ec8bc349a87f3a984ee2ad4b26b3907725eabc5e729d8f8538ee7d0573f8754d44f41c5e221dd2e9b)
(k 8 13 0x92a2e5ac7c5a89353c345aaccfb136265667dc744d94b0eb1127b3b39c243d92e22e9d26497558a5276b2c9536ff20611147ad4419360eb1147b1cc223c639029b4e8978f6c1484449061a4fa4bcea3dc452e0c13e93aa7112428f6ab10d558f6528fa970aaa930d30840ce48bc450a1ec42a053a9b27c4c13a55c4463956a589855c4463956a522e738484ccd23ea5c4e92e1b4612149747aadfe4448bc243ecc33907d48c9e1fe8e984819ca7491897d2e2e732c245e22850bd308bd525213491723b232ca5d37050d24a4697f929848ff11391bd51d1fe23a85529eb2909b8f846ca51d9d93d1372940c26c26091d23a3494b3b12e45d354153652c7c52c0e424e41ce127b276898a5d5c6725e3e424a59ea7c8b9f61474fd16262949b1f68d8b27384853c34c74a5eb2f0fb4ec762279)))
(br 89
(k 8 14 0x2d4cecd0b56696c19e2e44ccd83a143e4d66690320e8558810e857fcf5e2524bd20642ac46689dbfe06334b7210a5162857f89d8f70322e8566bc512334b50d666a444ed2fb2a5244a0f0320e27cf9b088741452b35e241cf958a14273654a6c2bd38c9444cb14885d924459843396245ce2915291d12258a94cd818891f42ad1b53a4429d22cd2d8712648122421d0594833becb544a457b1903cc7d3627c89a3d6a2269b5e881ac48b9124faf59a44497a264a488cbe06334a2cbd7a7152c3425f199188533652247070ce7fc4d1d2468ea5f194248190e48e0e19ccd53ca52214f1f09ed2e0f237891f14f2314e63cbc9794e63c4e22f5)
(br 83
(k 8 12 0x23e25e231311b8fb345a90324d4a46cf16687da3e81c4c46e3e479f6cd44913334f91f25598eb11f2c11628ebc4fb250872447d60a3a46c8f24463a367d277090f948c756a44d3b2770322290845b1d62690fb90a4d4a0894f9f2c1252b166c642332f6084ba228c9a5035891f14a5a91914a7158cee122236f40c4ea6c1c52e81a94588f96084dcbc4bc6c8f889f62622eb10fa4d51252b059b0d0799191112e918990d244466468124623e2697c456a14b4ee3f1110e668674fc8c8891163853632889f61a2971178cbd82f5)
(k 8 14 0x4943992e66c6425d2122e7921e768999b0d23e4764683a264651341d6b4c91341e4a44d0723294c36664a4f384bd46089712e1cd3a44b04918c878cbd131e260b361a4cd25424849ac8744ccd7a8873347aa1a611824890a66a253ebd0c12162e83855cf38fa2677182788fa38c5c388fb0792823d22cd20a1f699c151e9d06125ce260a96322268d33489a7427a3c511979c62e2f60ea58688391f137aaec1c64a45c47d8f25449092961a41442c4cfa0978fa0e91cf44b9254250b137aaac0c13b9f41f5224ec7e4a0c13b8571de3e889f6324941f64a9d0fa8fb3425e3e8893a45c4bc7d9a7511788a961ab1)))))
(br 143
(br 83
(k 8 14 0x3d497c4c608bb52cec5353b52c74182f1978528cd60a3e77051054492b0ce9b5289707919d4a9b978979628299a8924258833b1cc266a94979da4c1f6269d83ec4c47cee0a44c15a6189a3e3aab030a97114791d444a5a565322282895ca59a8f28a63a5286cbd4a5bc869f48c89f56c1582c3091334b620af14d9391113fcbc52ca5d64cd35a3d8625cf11873913e8e8f116a3ece6262526d61a3d572309b5284b09f66a6cc360820d4b190974693b26d4a294cd60c345794a434f166a246689b2ad4a26ccd30d82ad299293c4234a52d5734d48cce2e4cd25c5c92b52e52869e2a50b99dacc66888c36761e26789878a7d361fd86c197c5c979624144b94ab1578529745cc1490a3412d732f14a12ea55cac676232912c486c84588bb88d14a2b05862228d30c5091b60cbdeaf3)
(br 88
(k 8 14 0xab2467f9e69b2461edfeaf11d4269a55a7c424949653626ccb4f8929ec92b2d5f47176558568b2c14d8a12ac9b5985c9234dbcccb578568dc569665345690d3c59ac14dd5c3346696a52c34f14dcbc578a52746ecb4fc5c45d662cd361025cc5c509735b1424dc8d5e1f48cacc3ea6c4da8452a2e14af192a2432c9b60878c94659371791ab53e671822243fd174db06ae24c26e469f3385513675091c95425ca740aa9b4eab430d5a5ca14f60c14dbfc8bae49f982c311260b35e67703dbfd6628556186b949b1c868ff3ce723fe420df3b8c84d8cd448ab5694c2e5760d26f4d99c2b49ba2bce2e21a9b10d52a848b99a4ac9cc64774290d52ae42ad3e86ab61297)
(br 68
(k 8 12 0x27e7a27e5ef544c97a764f53b44d56b525e0ee9314a9f9da26fb0afa3893978f14f85caac9f3b92f27d2f0504caf5365998e44c7d113889e299578638aeb527231de32555879414899113c5ea9910578c944e5e2cd4fc8c44488c152157833bec4852e7dced72305110ce26d2f2f7a84b9a4578ee4ba343ed5e2f4b54d95d9af32222be4225f117a83da5eb94f60a29b3906752a0b219988999b391139c8779ec44638ee2bc9b33c856a242c748c5964233652c192bfc978673c53e24255b2c4ec27d972388855c44f182d155e3ec9b3cc2f8ab57b2c599372f09765a5f3b5c8214b5296c252d3b88cf45356a1969f52c8432cd252d3b14d48d36671829094b88b2d3f057f8af25c46a6c56a7c4b82955af14f99c434f14fcbe2609b4699c4851af314d30536598b34bcbc19d19509820b6ff908569834978a7d9b17)
(br 78
(k 8 12 0x3cd23242c12423ec609dc7db1d1732c647f9233064a1fec15a860cbd86226c18bc348b89715e4bc5e1a3fc908a54fc5c8ba5cfacb136579114843db1d8646426e2e61d8461a2f1107792a2ef19181bd36f145d2e25c92a6d050f65593f1322e44c3d9070563b0d82ad1257f88ba4aff908ff18291c94fb45e2611e97b1d86a10f3998f37d8a5a3d8629a919ecb53b814b2f4d89fa47114792352c41537213db0d8e26ccb137238b8f33fd232767fa46f1242a11e665c5d2eb9)
(k 8 12 0x242af0f23090ab928e9099a20ab919aad2d4ee4158f3f04db368e32cf5284b919a4d96a65d6cce13f2f3cc6732e2e4158ea505f22eaf22f3b5c9053355a2945dd3b8bae49dc2596971e61729ea95fe1eb331fe4fad69a0ff4d8ff50972a503dbfd4226d3ec1a3861a42a119a3cd42c13b8cb26c5c9fc659429f05299a9f4d8559dc9f50b042a69b3f86526d192a69d86766cf53eb38b8a12767fa329e8cd7aae42e60a26ccd3d4a1232a6ae5e626cf57fccc416a69d8b94365e4653d7fc2425e79a6ccb86929509534ac7992197885235974d5cc5d2ebb)))))
(br 148
(br 83
(k 8 14 0xfb23e8aaf30c61a840d4a7a773d9a883a8444becb332ae42e4c34266b0d0389427897681b0e0e2bd67251e61e68ba352f5ca3a434a121a819430707521d42c161a74498c14753611140e6a7926ab111e7dc157221a7dc85055788f48d071f647b0586ad0ad0eb0d28586162af0c192a862e21a9722526cd27630c9dbcc8ca1b59186678182c5193591b59a1a7dc5c58bcc35a1a4fdf6c357847b0c97962f31624bd236199c3351a97831d3d622349096283618af0cd959cc8dd3e3b17509071cd4f29f192e4578e666a3c53cd69096266a844492f51e0678861cf49fc850527f2f39bec999033ee5e9dc3526a510d4454179911619411e68d2561e646c39e8572350e0daa514b61a3c30cdaa12cc25ca579c365e30d9af5)
(br 88
(br 80
(k 7 14 0x95a149d8ea22e8b12341d175c99a7f9848ba4683b0d0a0af1fe2efb18ec3097117a79fd5a6152d8430d0a6685ca1463a94c3190b341c9784897334418fe63879a2d2e6d04bc767b4b88b43825c9bb79268bab48bc1cfe6152c343fc63a94cd458852952329f0761a121fc8708759b3420f0d3f87f22c9363a94c325)
(k 8 13 0x2bd1915f2527a83ae44d92ead1075c89b2bca592b2c0a59e8cb92bfc49b351217c8b3349acdc82836c5d0a2149332d4a30c8b91cf4097428cb52c5c65c8e7a21633675c9ac295364489b126c3568499128522e4398ea55cbec4954a19642a9442b35123343ee0618596a50fb6390e4252e8389721e2e855c87fced0308ba14fea50578b8929fe069b56acc0c236ae4cd30d5a658304ee57a6c9d334ad9287f95e8483b9ed9a9b1fe84b2c66ab4ea45d3b0879d8224ad45d75417f98703087a76611ed722769756a4caf09d8a5a66795c8e24f43b2d4b0d))
(br 93
(k 8 12 0x14ab3167250ff4d89752c340f6a54ba4aa12e45c8a13a841d1759ae43f89741ca5c5e92a10a17f8a197a0f0d52c848697225d0745c4bae50d52829f0710a7aa5dff1b12e449962bd6627459a15721125ca14af32d4b179e90725ca512eb304bc450ab90f61ecc341d1e07b52c352ea1979ac8387dabcff44895a5e9741c83a7459a0e1652ea55cc14449ea2961a3cc932128ba1a90abd723fc21a975e95f17598236f54b93383884ced1b41cceff097c352e46ccef330c338c33b8994ba4c2163286a4a1848392e9919c234eec1a4c5d42cd)
(k 8 14 0x1f69b19657a3c1ed5e0c2bd5288722eff65c34639fe24a6b23d0d3ed5e8908f13347a1a9b7f89945c3dbed5e26d0d15efb2228f61ab44948b7fa3a2bc35b1c8761a844843da869e23d0d21b2125ea199857b1c877d891d1442a94a290aaf24250a5e2e45c2147b4db1c50a3c40e0a2850a8761ae44490719a894c88923d0d558c307ac44f1979078299abd105929ea86b1d4a11e86aad9645c9144441e0a30e2266a3c4e99a7a94b0d0af4490548497a1d4afb5c84ed2ea5112fb20e26ca57dc144089745e1acd56822cc352b1c2f5ea9707a9857a871725688731c9730d4b2114a0f6bd308f506d56a2d2e61b354293))))
(br 153
(br 83
(br 122
(k 6 10 0x3c52f12f3344790723cfa87869079c8878c84d5866b46c335861f50f0d78c8c4f61e3052f8c84b9833d4be36087a0c8c22cc22792e1849760cbe1af3)
(k 8 15 0xc3112568f13e99a619073e5721f3133361b17172f30f35c879d1479ae4fa7d8919627c8cd60c5c304b13ebce1a46c9d13a19b4918325466367d1e6fb0c156a3c48e721f4fb9088f8cae466a424bc87182cd7c92f0c13ec845a91952ac5e62b452ac43099ac18bc34d33b0f95c96256c5cc1c86be67216b1b11e849870d12f41cf95a87922d4ab9308ad10956c345542c55b0d9dae52e30d1d789172e48bc347cc6c7ca3d9a9314a7c8b11075cc142e68ef9498a541486be58616c6b162cd30e462742267b1b246839f2b907cc6d0738c362e10d90a9486972f913647a1a7d84d9f50d7cce41630d25a5c224b943642bb79abc9191344a0e4e4611e6bb7c8873cc47982c34e91924289962242f35dc6c21e5e30d3b918619ac872c5e62c62f0d03fc8487309094851958ae54a0da9321a8ca0e8dc8c8d88dd554983c5d9aa1))
(br 88
(br 101
(k 6 10 0x3e507498f94fc244ea1aa5084cf478c94fa508f307784c5e1a9b04f868a11e62962f0d84a1c928fb8c87d3ed4248cf31f220c8752c5e1aaf22e10aaf79845caa829dd260937ca1445a950eb9)
(k 8 11 0x5a9f6af1fe798f941d26416ae59cfb2aa4e9e27d9dc94799024ecc14ec6479a2e2aeff45c4bbcd5e1ec79b04870ea52a5c5287760c5e770d19a618971071e2773ea1a93ab891982772469f2ce1fe91a2e6986a5e76ad0f314d89c5d2e10d3ba6caa8a51de1a979d87d12e7cd550d1f241e0a21c7779d94869f73b4988bcd44e8fb050f98b8933e9f68557ae421c799dd3a25c7109b7c9122ee0e6713e3fcee4bab4aa274c32ec4eabc84a5cea184cd24a86925435767f086a6cc2669769f22e4357641d1766abc909215ca320da8b0d64bc7b1d9861a9752856a575541c8b84bc76b69187d30e0f3920f091239a87741eaa41e4af90b94589f3087761c650aa1))
(br 93
(k 8 13 0x13d4151d4843fd4313105899dc8e83dae4a18987fa86434714286866a26a143513171fe66840c247fa2ef114b215c889a3aff7a92f3fc65c5e1a26d0d23a8bb352122f133d542970f30a190bfd051e677ab850cbc86a32f311d4857248542ff4bd6c19c977f886a5c777988999b0d8b91714b0565886a5c484ce44d214bbfc1de2625c7766c5d42c10cb1134d95e6199a8f8c8f11ac899fe66a3d1225c1dd8238997178688ca3c5299c4e9dc868854d8cb4349d3b88d24d5f171fe32e2e7994910b552433d2c9052151e2349d2961a975c892a326721a8ca5d170a58c8ff92c841853e12e33985fe6181d6aa678bc4d42f920a2e44157293978772e490a845cc158615e49ae4284eec38b90d3d4c30f54151eb902ba0c6b24a7b89939668a51d41d4ff2590a85ff07)
(k 8 14 0x15a2b55e5cce40ee9b30d5a1dcc324ccb5c87fa2e56de68948cf941d5f2108ba6d5a5c95e2bc9ca3d86a10ad3e4569055c9ecc14d8c110f48d079c9f2b920ec3478ad4f886a32c132ca10932858641596b94398410eb91f2af10ec350a140af26cb2ad0cb2c9671965943482b99083fd1789ab4af08742ae54245cff196a560a5c44d7a27cff1fe45e3a9b22e83b0d5a22e9b30c1ed367711748cb3be50a1ed076199687089be5074294a226871f30782a3c8b91789a3a1f44dc354a21b23475179a88f136459965982a5d72f1))))
(br 158
(br 83
(br 122
(k 7 10 0x3e8ce9113ea7986813042970755a1b4111b479668688d99d1a1568f4bd0d41d1b3ebc448e1e1ac4f868c18dbcc3e8f31569da3c479e26708f788ab0aef3869f64606d79a468d27e362b63aa770d3c47893e49c6e5f11)
(k 8 14 0x12b414a2a1a7dc5c43d72f30f95c858983453e9f648c919f31786cec8b8adc365e21a78cbdf611f0921e55e2f45958a6b3425e12f38d8cd11786a9486a5c8691ef99da4c2ed8630e5621e764ec95b0e0a1e52b4ed1b256c3918909f258ae50d1f230cf9489024ed2b58d144eccd90866d3c869673ba0897335631b8b8a29f717117a2cac514a2c35372312146a8225d631b79abc21d17236af30e4625c8912e8d21a4ebe4b122e589f22ccca8288b93d2f2cd6ab912f2deabc5e1a46c97adeaba2f0d30976162f30f939a1d5e28afb25f0d49a9676294c1059d2e2e294f995a5eb925e4ed5b1b84923122529866712e3390d48ede554b3436af1708f9192fa291755c9fa3d2f86a361d505789f62711))
(br 93
(k 8 13 0x10f15f132267fc64f532c8994a1ac8f7cae490921ab91197897d14f10857cbfcb91f261a5e7fd5e2629aff3ce3667061ae4f58893b3ce1e4147ca0ac32ae2677055e5aa7bfe26157119585050a7abfe3624c2cdfe3fd12133115ca165e971562e586172c38284951e7a95f130fa1967da0c6dff071f2608a520e7cc94e225cc11ff073e8ff27457d9c54d5efb4484b99a5a893529c4c18681c47d2253f111367f8ff4b840d14ff46d3e850679daa653c66cec66d4e36af5990d21a3ec243884fced453e89f44abc9d87122458a0a7d4fbfd96414852d4a541c4450af91054b94a3360e7d0a4a5e854b888a14cb528a525e857c9ac52c345290a14f4ecc62c4de854b88d57acd7317)
(br 101
(k 7 9 0x21c45e1a7d9392727ca1446e7621b4591bc4faaf08bc354a4952b46d173e89f26ca556c24448875992324652c5e1a41c42be452c84a0a424167278c8c4d9564f90f1b3ebfc7883ea760a242b31b41ac7da5a2d4a15f172463e62e7d2cd0ab9)
(k 8 15 0x891173a96b0d0c2668ae41a0e415e27d1178691214a570718691215c9d2ca1c9f057608f67720af13ec444ecf1334fa338e293212869177d93a3cd1722e756687119a895a85a93c33bc48b90d79b34faaf0ff8b8fa3fd175287fa94559f45591727c977fa250ab322e1fe9f3e891a7cb31563c5367721a42a5e7627c1664b9d4ae78a6c8b8eec31365993e4ba962222ec33342769786a9526ad12624d2e579233389325c3da760a2cc8723611b8ba5e1a93528932ac3d956af11906d4b9f317ab8368ff229571722c36b0e222370923717579ac439094b86b22cab8bacd0ab9))))
(br 88
(k 8 14 0x591071ecc13e9dc930b22eccd3eabc24cc3294af639e2a70f12c9f6474ab3c483bfcfacb081274b27d8f9164810ce9f0fb3d8b56099a772bcfa15e22d4ac7538af164fb65c644599615d074d8608ff83a6cc3336aa41d2324c9c9e33b1fecb1074d926539234f88b63c6491997553e9191869d23af1186c77dab49a88bcd428b1132e2f372227ccac4294a95db453a062155f193589ca228ecdd2b1395150a2be0a2149321ca752c64fa14b1d22f3506d52c65f64bcf3226979ec66a4288c8c45d7624d9a24d0af9aaae488a72033d16273922f3510a3e54b1d0ea52c86c244c7b15d88a432306732caa4bd0af90ff2eccd908ff10aab84c1eaa1555153a751724389f3e4fa19a9f1fe5cb1c874592f0af3dc8d073e5868528a5c8930c242a2d8ea58c87b3cc90bfca0a73230597fc1c08b5298445a158e2147b4ebe64aa1)
(k 8 12 0x1f43360a8b9fe89a2423e2644d12f90af2f4559de27071027f8c14e996186445ff1318283c14225f2cd47847cec359f63351f612228299b4553c642568f47492bfe26f523aa2911465257f86195e9d0ea277495293b92bfe420f947b0c479ec908a541e3a8baac3d93e479394bcceff8990711283c5cf324a464494ca4494d8c99d0797bfd9aa110587a5e485354be26464f125689a5f1109da2f05464fb214492d4ac88cbd212561e6a1908f397a9d4a4bc97c4c6598623d272b7c88292278a427d26a66a5e0fea590a84669394d62682a3e0eb9))))))))))
(br 122
(br 123
(br 136
(br 157
(k 7 11 0x78a949f2ac2aca5788ad0adcbd5af12a6ba8b0b942843d1f5d548ab17a504daaea3d821f41b5419ba268f47de29923a86a8a18f5d5492f08f56a7c23d5a3eaad82a719655847c9c4798f1db48628ab44d068a2acc72b4b9156cb25e5599e4bd0e2151f4fa3ebab526aa6a260a962cbe7a11e9f1425691e7b8f8ae96a3e91a1f48d5488f4a4daa732c9eb166309)
(k 8 14 0x2848b2650929cb519622d4226509404789f5662ccc75494e152b329ccb18a8b5aa1c29d4710ea387da29b415cfa912d64eab0994244595647ad64e17ab306d59a64b522c7d97b3c152a70f1529528b97b0c264b529c1b4a953b0cd61e2b32ba78a64c33d8a2a44a90855c91eb51665395230d5af145885304f11e21e27b23eba8b1e224e7b23eba990ad1f5e228af136a9c23d0e11e8b93ad4285825a8c527a7d78952c355c8ca288b7885993ef129cb591893c2427e4eb567891a7d1d272538bd8496a5116a84aa49e96b9c9099a923a09f5564d51f054dde962868f2916a1b5e2a2c8d8713))
(br 101
(k 7 10 0x1ee762d6a693098c3c4264e7b9d92b21221d6b27a9aac434f14b8998daa947909304a52d50e3c53149cbc5992221b332668f548ad788913c49da1e99aa498ad5261013165a788c55acad0f0de23c85628fe5aced571d)
(br 131
(k 7 11 0x44c2ae2695c253324e979869992b87c1433d7628327558cf226a09015aaac2a48555b0e5a186bb043d0a48d1e26ab9cc7452d4e2cc306727899aa714ec3358f6474c13c4ad8a1b483e9823cce49ca161f4121ec316998a8223c7f96ad55723)
(k 8 15 0x13b9ca5a5a8a778c745c8b39485ea452d2d4cdb08c32d4cd988a711e8fae5e3051665851e294b35c9e233ca5ace53090ab1ecc3828559ec8f9184f90f4ccf70526644c99c3652cf26723409090cf1ecab42c7444cf644d1f235090d11621a3e9ee771d04cd1e9f1ecc382a27237892919a5ac1433cb6184c33d88119a6145c345999e38c2484a8423cc547e0a84856cf7395244ecacac28b30c761af197ab497a262ae1e23c7b0919caae32095619ec27cab53a665aa3e022ac67847e128f559a4559763391fab8a6a7266d4d470cd538c33b276ab066a9d099daed1e9f13e31c93a3d5a2cd3249d1f849ec2ae3e15af115aab91b0c86a7a47e122ce720f68f4345994ec78c85396c7b14e6b0f6b333898bc50d1ec4c4da6b0c2c754cbe0ac1))))
(br 128
(br 102
(k 8 13 0x1050f14f8f7233fc1fe1293a3e879332a7270f70f828f116667c9d337f90f91a3c13f271334f92b61c3d1e2b5e211f2713330d1f0f7c80c29f9990f61a3c78861ccd0f47c964627693c6499c95fec10b529e7613e1ec6b4bccc23d0eb51664da1e3e56a43d82304ad4fa9e4624e8f0b593a7c8713d4a666977fc6c948f914f29678bb24a25e665ac6dfe0f6af09b3fc941ed5e2bc7f152874dccc1373343a9c6786b2669b43ad44794e2a50f2d536c391c1c266a15d9334d896a6c3eabc4593626d5f33136b5918bb0ce48c892d4c12ba6c50656505772711a102afa09865056b2d8f89ba53070ad2e52e578a15d96b27848b549c871f29390eaf27a3791a7c86d84a5e36f3)
(br 130
(k 8 14 0x59c9479b1c888a756d149da6227e7a09da3df325ae84fc468ab50ab27ca7a28ab9a9452ae7a2545aa257a4d44fd155ac1091a3c3eace22156639ecb392911a2848e7b110a3aae47255156a4d461d353d15b45085b486da2aacc760c3c91a1e2bcaba7a6648d338387caacad798ad15a4fbfc56b1c8398eab9284a9867ca3c7cb2cf3156184bb619238ec1d6a31cbb0fa8f0ffaba4acb1fe4a6462ed87070c73d9f261bcd5209f32cad26cb39189b2ee3eff09b4c94783aac215361ecc34ab1c92a661cc5da7d2a27c4dccd5a3e49f5a8a5ab5868f60cb44cd3e61a9a9192b49d331163fa6723658a91661ecb3549f43495749cc73d93e2ecab24eb38ea549f8755482fa3cb34aab64a30c61ccc2a661aa4fa4b52a2663f9ecc356c960ef1)
(br 74
(k 8 13 0x5dbfcf919e475664c91d24ef948d1eb51337f88f29e464b4ab7caa50924648ccf0feb331e3af105ab3e4e1868f8787b23cf19192724e1874b96c7dfec1025d7653bc459ad53e29c9731d562a642ad4a9b05f21e2609f43f93e43a6443ad44f56a4f5e260a9e4610e9925ab515219c8725cb3788875acf5ff1b0c119e55a372d7ca3a2372d24af17f8ab0d6a91f261b042b4b329cfe29c9b99bc4988aba0a7a96ad647072361b48d2368f9ecc33e68a11b5151b254f56a24f1947d1b6085daa4b50c75496a8316b3d968970da46d2e8d24e31d067b25683b0c9398e29cbb31d2e24e4931e0e236a7369a612f3)
(br 67
(k 8 13 0x10f061ae8977c9e71b03ebce3291903878369f4bd16af93ce36c1099a367d2d5e709133838bd23636f111b96888aa4fa1665494f1b468a917ac1424609527f8c114ef191c1e661e260a12ab11162aa4888c1425e6a736826446a9e46f1425110bd929328488d53c6cfe3cd111e63fcfb1b639250f9aea5a84bcc3e64a1ff413e65b0724614ef33fd1a2a42f52d18e852a6a69b7cc6c6794e468cf5e854a34bd8dc456b4b014e7f91d2de22467f968f1306668885594e5cbce121feaf036b2de260af4a910946ae45491aa70da424feb38d859a14a91568db0483be423647d7553118784097a54a1e2ae4f070a9468a74f9671b24e8dbfc40a128dbcc9595d8dc456b3d)
(k 8 15 0x15648d662ad824cd520c32ad1f235ac1c166538da11a7f96a672383bc479c2416b0725c5a91aa7918a77982660e2652ef112ea97fc6c8d8aec461e08da9d1a5cbce12246b332c91c1c2cca79188d26454a927d7fc6de21870f46c61893aadf27d6088dc8c2cc9914eab8dc7414e5dae937276a78dc4429e4e8d98626ca746bcd6a4443e4fa0f655cd55ac11f20919675da09f2ab28a8d88ad491c0c5398e48d1114f530faf960888aac79a3446be56b1b11b7f9330ad14e8d0fa56a660e7f91bc42e4a92d46791641ccf4792ead1521ce6a8d79c269679)))))
(br 98
(br 120
(k 8 13 0x25ead266cb8689729e261fd2d5042ae96434e256a9cc3065a1d2e6186b53cce0f2319652d332672d1414ce5b138384b93f338dbfc25e5229c7f55d33a486194e5b1fd339c87b10d3895aa70a7359762a4ad3dccc368ad2a666c38382a49f91a2d0929a56856c9d234fccd970506d51c5ec7e269e893a8f134bd160faa291321cda8f226ad5390709da7a52a7e570525683a1c2b46d5584bced3f13122ab935528a5a1e0f2f0919e89f2957acf8481b68f13116a5cbc294fe4fcdb2b0fe1ee7e23c2aca7479b6961528ba2c8d8711)
(br 132
(k 8 13 0x9189c1c2b61a24435a857b2f25e4bc2ae633d959412ae2665853cbc97a8497cc636f901ad7b6117b312b65e1274bd1e55cc5970511b26aa0c9c939f248849df2a72ae6220e7ca9c95a4eaba0cf4f20e661a4e8f06b46cda3e4a533d16a7978f924494836c9d573182854cbd0f09ebe67695a96295964f54b55c9c9e8539b4a9989f31b43bcc10e7ccbc514b5bec4d1a25305252a28c333d1e22c9755c4d5a07f2450f2f44c9aa722a44ed1e9198c1447e5e21c368fa9789d157a4ac8da4c8d90a25687d8d4b55cdb3525e528b7a96a53692f42be46188f4ed1b4993e5591b4389f21c3590eab3eaa44b94a4f8f943d5221c3a9ad2214a4790e73236a591e46d969725e499965851ea936af67b11)
(br 90
(k 7 11 0x4be1af30cf2ae0e41ccf97a271d19e1e70d48813e8f91dc49391d2b6476140c1446ccb86a72f921a43c21e5f131e64391355c1e5b4120648cf94bc264ab4793eff21e7c9fe878d92b46c619febb11b4742a51e3cc8e7a23d2b52e0aab8384cbfc43d2782a4c8727a21e93a4c8f8292746d0eab65cc40fa45aae2613f4d828369f21b5534d4350e4ac9ec161e27a6b1564fc4ca6a1a27ea99ea1e3711)
(k 8 12 0xcb0a0c354ef321a3e94f1125e1fd3383a228788e95a8123a7ca85118991d52c41d0d53cbc79a5e14f2f819ac2f62286a1c9da5e29e4629d9f1315d3e9078e843d66995e8f386c15233923610e79838a1c997fc6d0f989614a45390f6592f21de73110e61c468a15661c4c7995661c144450e48d11898379e7278296c979238990d439074a50d82a4479a264c60a10f1b7c82bcf7233ccc34be0f3328ea9a3a186559e64688a26065cc61a6f21af382c3e72a920e87a2612389a0a5b43d524154f4891320e8995241d0544d22991fe86a268392f43507b0ccc898a183843bcc44c8750c1d52c394883c8cff20e186a97991b7fa1c41cf34ccc354c1662434558af48c1c87859a460e8707facd22568ff2ac949fe9183c4e832d))))
(br 103
(br 132
(br 121
(k 7 10 0x12913731e4a17656b36530719a43965348a1468b97ccac25c8f5692b11e3ea2d4e2e494b35432718211f615c88f4a446b1c5aa0423e32949b42d6330d5388f4344db055a21c6b0d630a3c19a6d56ca5432f)
(k 8 13 0x17b312043e8da5ea44529725ebc41847514e308eb2f40ab454d65349134ad1f2568f4f8f62948f9792d294cd2f53625c9b1371f2563087b1ccea8f56b045a9225091315695a9c3f90a48a6c978c789a860e1133ea9c978c718e7589a8582f90b34699a0cd4787f3da857a2f4142cd408da2966d5983fa84b35ea665e4f4599372f0da6388d2f5221566d2f543131365387f2ed42cd83826c9397c348989d9cc9b9789b66a0425e2620e9b4bc3f84b369ed9aa156ca45153d1e35d9783692294aca5ac9c2446d3dc7c2cc9b5e8fb2fa583ed5c2f4ada3c145e8fb4b16a5c8bd4d88f2d5263e5371574fbc4fb3d9582ad29a59b43e94b5ea44a6a7ab506725e3e94a5f4517a56b1e2711))
(br 120
(k 7 9 0xa723e3ab90a72ce0614b93aae0b2502b67d53cbe1a0a599a4a9b06d66a9e0ac1086ae4b32ac434ea66a9e462ec8283ea44c74aaac0cf4b1fe46b392c1c2e6469592f5287d2cca5a964a4ac59cfc575732f0f697d2d320db2b25f4b11e4c92f609f54f11)
(br 150
(k 7 12 0x2cd33206267298384cca626a10f3828ab83cc44a542143075c892c1d6623207b30cce52a156b3444d720f623d7655bfc5256655c14f9929e6494509773383a442e3799c9f220a7ca5e8f1567cc1cf34888f08f5d93d55c1e62b5063c4d055595a27d6a3ccff16b059892f28ea9bfe322d49b285f2c1)
(br 129
(k 7 10 0x5c88ea656623489c747d508a11f55a1f489c742e532bd48ce479897ab50716547d0d53bce720ab91c1e62b50f3988ad1769925e56a9e52cd14e33495a56ca3fc5eb1d0d4489f18e670ad7f9ecf38c886a9c5ea445590d53ad453b1e72c1)
(k 8 14 0xf30fa5ec44509721733d4747d559072269931c639f5660f655c4c99c155a22629e0e95166509074ac7489a3420f3d23a83c147cc4d5644d667d12f44d421f566226b34caf5233920e89a1a23c1f51d4a97a9110755916818289126440ab44be0af38c9073cdf21570798889a7d2f1665385b2ed1e610b3418ae9751e23c93568fa43d944390521eca7c88b97a2622b50ff92840c15194a55a7987b1324a542bb83b348c8ad436923fcc718ebd3345ac367212b0d9e8828cd2d4a586a2c33542bb20a23e26abb787b0a782a228b0cd50aecce21b310cd7fc648996516b0d97c441ed424ac8b5391355be4fac1)))))
(br 93
(br 121
(k 8 13 0x514b54a6222e42a51b2984c9c2350d53c6c60a228690d14f118d898a23450a788ad44354ec18791b1f255c9e124cd1f08d53c6cd73d24e49e322ac8f2e61e43d072e51b3fd0d99886a9c304ee1dcb98194186d663e2350d1872d23693a0f09949074343b8c153c3c87a3693c267a9510f49e1229d295491f23c99a125c9ec49d3347a1af94891f2127b30e221f261a5486a6c55a1aa760c14282af5c90f12f1f12f1b4d90743d0d21e86d05311824d60f090f68192725e128688d1ecc383ca542cd)
(br 127
(k 8 13 0x12547c4c88a264c51125a254cda0b063e14af112d89b0666264b544c2d622535e217e633d0a1a69f2cd8d9053c4cb14b1125a99b068e6721a16a8f8884a52298c6ccb9e84c55248c94b53043e5414e67a9f4a93132c2cc894fc4499b060a284b309927d2250c6c1ed421b5334fb059b271227899a2444aa14f13366624448cb4f1142cd4c842ce48da26f188866d0489a0b3360a5c9389112b294b62616b1d08d7899a3c51333533298d850a621529b78d354125a788c3828a166ca66707)
(k 8 14 0x12a8299b271054788f4162243c939e305658954160f471393c48dc3e7a28ef18989393b878c189a3c4f64e65c351b7c8f11e32b43c9dc6c424f1a3c4e2213b272a9ccd8265c3451460c262624f3121e1b64ec1a98a396f8fc2419aa760a230f222244889b583279d865cc44e50d9daa6c199a3c24b47898609974795866a9d11131abc963e226c10f63358252c9666f182a7c81a2614f313c60a245f244c78cf4f98d893a36a727b056089751c89a0b271137886d4f5825a89f23cfaa788884a5b1323689ca4a5a0a8e892a13114a423e731d89d1e0eab25229de21e3053e51e44d0f0ee4ac47ccd1f53c158207d1b5e32b43c514b5a38528fb4778c4e220f12731da386d94c4c9689ea3d727886d94cac5ca1a82cce0ec3)))
(br 83
(br 148
(k 7 11 0x79a3425d0346d147989961888a64f3468f30b6c34455aa911b4bcda2ac36b0d1e1528d1b60e282ab20ec3568ad0d62972f86a345686b12e9b46c1c61a942b88b1ac97a770d4692f4ad866d79c2441c1ac8f61c44da2563a48c88a0ec34681b60a93116828f223d2a23c7336aac2ad1ec356bc497a460da991e2ad0f136c1d86cd)
(br 158
(k 8 14 0x1e26b2125a9e2ab2363c4b555cc4334f19190f1b586424f12d5570d20a5061e3e6120ab91c4d0578866b0cf11ac474b59ca1278aae0e2768799b310cd86bc49c9e31d8d8296ba4edf252d1b13f3b2acdb091235591af12a455827ebb3b8d843aa612b588a3c2acfa46d5216136cbc1f6ba548ab46cdb118491d23441e46828912a6227d20a84a3648e0e1d6226d7890f20ef146d9a9912f78a360fa66bc60e272ab13f1b879074bc2b93f1b50427d2a20e97a36872acfaf186854a1c93886ad67211f2f849e29f12f849e2c38283693f1b01ccf31b4f956b521e2a636788973c5565150f619f62243c669234bcfb451459590943e768f24e91c3443c83c9cfaab7cb04889f221a8d21a55be672435075048fa37115a855c3d0d11143caf1b6092b1f32508b5c957274341b51a97c6e12f3)
(br 143
(k 7 11 0x44e72c11e3254bc157139c84ccbd1378c74789090fa6691ef19290924af156849e3223e1278a7c849e2ab26231c8f84b0d83050da5061a549862a4a5a766d136f146e5e3c51b30c5a909282f1368f125cfaab898a2a7c2a6bb0f09da3cab36c244fbc60b1121e869390b530537039791125e61d160af3)
(k 8 13 0x12313b8499af90c3988c378c14438877c835a1e471b21218697c15e28da6491a0a84a8244d2325e2253e48c891b5870578ab4978f1335864c449586f1828789ac5a931668c378a6e470712a1f50e46d9a10ecd83a2684897a274d4ec2d4a512f9aacaa09f4c212f3e96d12878688788d91e8730e274d27630e260de519781f4a9979850f0d12b84a3221e3630c244954fcec8786b35f24c44398630d5a27c8730d9a8f15ac715a2628966bc43e48ccbd0e22c9b4f88961c360ac10a91164c536958793118ec18288d2b445a3c97a56458d6c7102369f2b911997c6e12262a93050904b4aa0a3065f1916a1ad5210e6160c6e1af3))))
(br 143
(k 8 15 0x12512b81a132f46c3d84ed525acc51e15a9797c148d8d613b4bc248496b1b97892bc427e770982c4488a1a2a68a968792567225d9a5abcc505e6888599f493a06bd92813eb32ad1e799f448d4b247134bd1e4f52f79af49ea5e30cadcd626132b32acad4aa1672187391fe79a0b3124a979254bdfe79d042ccab929e6919688f19c55c952f09b2ae724c636ff4149c90349e82f323611eab9390d2f67220b0f27a97c6ebb115a8af2ccbd1fe2e65e99282ad46c28672988204ae204b98185786a6e8226d86f3668971e67f96a9b0f625a8999a577faccc31322b60a19d0343d3346d7a9f05a8fa61c44f249d2d8284bc8c7fd051189aad823fc898ad7fce44a54156cbcaec6c2cc9f2aeab828af2cc63aadff2511a52cab5694505b5696652d5755d0456d74fa304af07dae9fc6d4cc45e289)
(k 7 15 0x46d030cb3ce1a4bcc38888ea1a4697a9131d3330e0f39236868f346d3330e0f2d11e569968392f30e22f111b9e92a2e44b88f63aa4a52b65e1565ccf431c6d8394a468c73da5426d1a2350d5c95b2f79c2488996798f1839471e72741cf6494cb41e3a3c44786126d8ea925a2f612b921225c8f78ab65e41d87050af9295a8d8af414988a14bc2456c35e6cd))))))))
(br 130
(br 101
(br 132
(br 98
(k 7 11 0x12f27c9daac78cf427de22433b5592b15b2f3990e485735b056c8511aa9339292124236cb413f5b90ceec21b5110dab19ea9447d174be962c31f9d8f7a788b9b452cdb1106d43ac44ee3e93bc67ab31532e5613c6562c4f19ebe4958952a4a9a56a79f49d8a52a53e2a4a5a99b65a1dc1fc6da9cac4393e3f86d4bd3d7a1525a9742acff549e25a9f43fe223fd4a23c93aacf14390f49d2f399b67b31)
(k 8 14 0x49d174c4a50ad5ca5c25e8ea957214a4bae57a0b28fa5d5b2904dacb3105ea3c54bfc813c6633d3e822e81a99fe78934754a42041450a5aaf66245c9f609e33d4a859a54a51334854a975caec38972304b521447cce27e4e8bc7415678cf50e6d4a82e667310ff428da7896a3fd4b3d3e8c12cc8f89e9f64e08560c7e2e9f1827756ac455902608ab25e7321de2134b115626cb45594a43cf4789562acf19e8ab589f66254c7323c8f8a58baae321e29724c23f534ed2eab5689891eab12f43acc4f4613e4b143a9421c93a2a423fa5d72f7))
(br 127
(k 8 13 0x11f047aa66245e22c5125838a5a7e2ebb1259d8429fcb591c0497a8e8fc0c97a3a21c3fc1e468f8819fd5792bc4979579d8b113b2f55d079492322e2c46295a2b4c2549769fabcee02033ced3f178f858c5c8b3cc4c96a45c0c4d92a3b90e4044aaec8fa7498892aecfa52b153e1012e53a494fb5d2b5633ba3c842755e4ed3e264fb2d6b63ec16a8f15a9f44847b05314ec044c5527892590843acd315ab142750e18298c5c98a72fb4953eb1a382768a5aa3c274568c5a6c85f692a7e3e264265253da3c9ca02989012633db493d4649ec5c60bed01a289294a951f4369254c53a8990a7d7727)
(br 92
(br 90
(k 7 9 0x23c6f18a7ba02ab26283a4c316721272788849b149d9887d2b49d909a43dc7f498de13193a42c511e52c8559bdd0f2f27217681da45dce662156498dec59090780c74908176c249c858a10a9326e0208595847984859daadeef9)
(k 8 15 0x25244a943ea1ac52b44354a26d5ab12625d8b32049ea3b317b89987d8386f8ea5562584998f72ee2f3129e99c065a8508f1dc97798406ba993ed332bd0724e40531879014c6667724e96a66973d9313dc43e624ce0e7720e7f25e8b90199a5d26222919fc97a2f2d12748d2f3ed17888a9c9c44c5e0245d63450d280963334386316245d33838fe474569332f4ba4c4ec4c92745d1cafcccee06145cbd2e7b26648d3b51d333d8739787b28e7ba66a558a1e429d2027b93a404f74b893cec43cbc2750f234587bc752312f1f13a48e3a47e5f214c818a97979ec4d91f9d87793a4c4e89d9089ca763a9169d91a1e66f1))
(br 87
(k 8 12 0x8990aec21e1ab104fd142467f4fbc602ad0ab80962b51f6486668b9454cc8fc863210793c452120ef11e28f9072772199c34fa27649478cf64e7b2669e91749e3e49df69f4484ce4247c7d919ec8fa7d5a11722f2386a7c3ea46b12764f62e8393391c9c45cfba6d144ed174ba0e4cd2791c76029d1525a81f53f0144488c5e5a4347f0a5a3a3eab9084fa246923e7d7884792eab2668728eab9013694790886c86667b03ec065a21e99a767222e91a750d909e29f9382061a9f11eab2d45a92d8096190a763ac5)
(k 8 14 0x24d561178686778a7d763056223e998fe5db041f576a91265dbc57a21e8f877589767d0ee43c941ecee43ccc5590f174e84e91e86a4c40d3a870f98090f40d62ab5a848d1f78ab4b520e7886745d075496a931527892a5aaec788ab5aac4247333da2e16a7f838ab4ba763a9b24e49e221761f53b3117613f1723e7ba7a7d4ec448b8872227d4eac68a1ee5d9122ec1c4f6a993ec55481b4fa7b0fa9f4ecc43d862a753f1196886a32989f2f72c49391127a4e913317ba3d6a4bc9721c24e7b21c8399a7c8f89f21e670d02633393c353eb113ebb10d9988bc350e1f699c351947bdd82314435ee6293b2f3e4127278690d1eea39f53ab10ad4765221a7d4e8ab2670d24e8eca58a9713b93a3e316664cd1f21a929f493a24c54ea7e42a5)))))
(br 121
(br 97
(k 7 14 0x2225dc1e5a87857aeca2a9e4f3d0c5131436068731c486b7079f90940e5621a62cb46390e53c0e5e29c5c8774a93162aee4f2925a11ebb29e4f0119a4287b2ed2b5786286b26d3a20298a3d770715ac796ccc33425711a6ad51e2ecab22455d8c7f97230456c852d5599b573b840d3a54d1456d565c8224bb4d4ec8455a1a49d214cd3a1d50fa2b054f1f)
(br 88
(k 8 13 0x4e486a32436623150d94a2c3895a60a9d252224ee32b513d4351f10d4594f299d88f8fb3d4368a13a9b2727d182a798c3c31d0d528970d2c12d419dfe7d13386a023ec3b9f4f69d4d83ed3a86a6c4ce1a434c752cec22c7d3b99e7dbfd2a0c77da75720c30d25cc714e4bae44d92eff56c846096a294ae8ab538c77d96a95314da2acc72e442855ad4859ccf429d5619e53c6501638915cd74fa3ec7d2444e4579ecfa2bdf6b94e825c8b52b045c8a73ec855b2728a9488725c8fa6677868434ee9b25d5a1264d8933b89b4392f33056cce428b10efb5cb34388cd4d8ff0ab38a9cfa4c47f956639f4559ff3d4a88514a7d1364bb357224a7d1fe558db3d628499dc608daa7116c725d5b09)
(br 124
(k 7 12 0xc186a6c8c8cd9893190ae4639723061a174c12bd3a15e9d15f093067aa721a5392733492c85121167d94f3113114e7dcf5232713392a7b094a85793199c8572bb16a2a4bd4d94e16a4e99a4297b2748572cf1525799a2bc3ec5d4eae42bd72cd9084853a5a99ab993c042a4b593855cc612c5)
(br 61
(k 8 14 0x1254eaac19b0d49423277999f4fb4eabc8087d9dc8f9214c666486027d4eaa4678cd80af44a460a744a5194c47dc85fecf1370154847a744ba949290799bfc9ec2576212bb1fe3fd1f90a4f0155a5419ebd488fb244a59094f3ec98a033327a4ce32869f640cfb21f33988fb88ce44ed1f21a25cbb98d966631df7214e899933294041dcaf26e667dc859a0fa66aeccf84ae43eccf808a5444578411a4549f5ff019684dcccfb6089731c2bd5219f495551f4bbfd2724e275ff250ee2bd8efb9089dc3486a4a7db3c86a9e92ca425e1a494fb908fb93c059a1364f52ecf84ab42ec4453ab909193abe7224a52854a3dfebb0a7aa5feab2662464aaf9693144498c9e12c5)
(br 52
(k 8 13 0x1124ecc4424b90cd90a1347958a72ec1f48f8ca628b93b3c9c9099690998b1448495c9d4e4c453c85f71f11f7da5a075a2a9e4f011094794e514b92562e516c724284d6d9e3042edfe3fc53cee1b219982e4ff4b93b2e54f218f90962cbc6089b1264dab44492eb9908b99882b58e5cc85313054e3ec9b2ac4d9729713657972a78f87d1fe66a248ca42123453fe6295242b95d8b5176ff266435524c5095ea6c938c784a9c26dfe25d9aad2622d62220e99a744992ecd90ae59e33419afb56c8454853dfea94a8cd53d5b2d808b5098aadfe4950157cb44e95e444b55cce467c258b65)
(k 7 11 0xde8392e43a6c4b897378a92e50e9d3144b8bd25d3612c8b09645a5c4ba6d4a40d0ecf08f1fe0e2a45ca949b338951213eae52ebb14a5ca4e8488b116cf47c33d8a4e95b2981a9c868a72e4ad94a328489d18aa9206a7988bb2b44252e67a6c81a9d8225c4b99e9b12e25d3625d72bb136274ad5ca9c5c84bae5322e4cd56a4e4245))))))
(br 131
(br 150
(k 8 13 0x1272b26c126b9679febb157958a4d6e463fe964c480c768eab12933d36404c533d5631460b3e2648c2bcf655b14f714a89b3e974f07884e91e7b66c8cff80889cbcff5d87ccac5a89b4e8b3295e2639574b67c942e5f23e67b1702e5e29b678989e29b2edfe09d334b94d880b355f230f14c50d4db3c5785c95b654d976ff3d813b1733e629b043a6e4626d9e2629b8bae5f23fc789ec60a4259d6378a6c899febb97ccc3592691823cf63588723c6f4da766610e4d8b547d6c498f116b5b47cac4dcce020eeab7b89d2a4549ac2446d2b6b5479722b48f78cac958a910e6d2d6b6ab628ab26caf12a57e5699a3d76c3)
(br 120
(k 8 12 0x27aa4a8eab05eb3d36525112f557391868894757c844bd31122a3c967e29c17a91a3aac2b4c56194f5b11748aee731325e24e753e4cd53867c9ccd92a2e19a56ca5011f2628db3d61cac33d3648d56428c53dccf5e95e4bcf7243014c8cf4bc8895e753354e22221d5f2312280913a3aac9399acf928c53e49cac5018bd2c3fd366187b1c5722e4a723c716689b30d5a07b5ca5cc308761a022e59e9b428b921a8ba6c2b6b93dc9c1b5656288f4e92b5655ac34986b0cf3e64e66a267b2267faec8b92fb38cf2e47b6690d22f317ca6d7b33)
(k 8 13 0x4c51d093678c324d764d49ac45012962f6a73155c9c5d9564d95a21a4d55b2788855c3c5dc9d7ac1202678cf5d85a986852f5ee15ec38784d89ba4a144daf458a02af99b342e4ad2f4b1999862a6c5126cf958a7222cf55891256adad47fccd761314d83eac4f72324aa98a38955aac488a9ca3ab6c591aac539265d95399b0e1e3354f19b3330def39092a6cb94e886a6ca7669321fe61aac4cdfe66a6c7f9865587f99b334dc355a24acf30c62bfe22314a526c1529563b0c4e53ab903da7572990b55c8a94dab42544e96ab93163a2743bae43eb1d862e4c356cad261332b4a4a5a574707b91a2e31d8618a7b21a9b7fccd5f21)))
(br 96
(br 86
(br 97
(k 7 12 0x22e7f18e4781e46d88a5ac73fca493895a4e8f96c0418e8f96ccc36901a2a06a727a40e1a445f6f7083a285b1fe4e98e9b08936aaeae1fc959f68314e1fd8e9b97828a9d4db1cf618f2d424405563dc9d1f1f)
(k 8 14 0x4bd290c23aa7a9489ecec7b47bdc479f6cf07dd16022127b67884880cee429ca669f23c7da1227290a4a9f24280a5e667b11e47d0136aacd2ff09f5394528af158869679333c434a74a2ac445e5a99b3dfe27a2063e9f096a3f2f4089745d0acf11f8b8ceb184a6c25cf64f88f558ab4bc23cc29ea7d4e12d84a3c0e7094dcbc8690947a7d9e1fe0da83214929ede29f13b259093da5c4ba0678a6c3c4c788a068b58a944b94e21b3b3ec9dc04f721b331371f378977f8f726c3fc34c3666973d88923c2af333da5c8f8811ee5a9b6792142492bc41e24ed5eaa4951929d1e4e52d86ccc4365a81b3c4e61a8cbdc4367611f254ce5b011254be7623c5366629d17a2a433b2d88f19c78c5ca74dc7d3ecd))
(br 74
(br 97
(k 6 11 0x45cf712ba28c73d86d0bba6bfca6b1c93a76ae3dc4ea9c54b1e5e29c938eebb47c7c1533347d3a55cabaa60213f1711e775dcb44e9764bd4e2ae7731c97a9e3e275310f697c35ef03)
(k 8 15 0x27c4fbdc4f53ebb0bd9996a40d6225f035392d40d9e2f4a72c6128713e5991f538b14585893a9f7d8b133c3991e21a97c5cfb3686399a7d7616625abb4ec942753efb3d93b47c27d3a8baf4588f64f99f030f62753f2d8983daeca727ab10a72ee7a58a7e12910cf9487b4e88727c7b8698e27de22072f13a81ac48190397a1c58b3c2f68a4b61a2ed0129de29f09d31e4a2f5327d9ee6227c3c67abb1e2b184a6c20d9e4f8f131cf64bcf10f6c715d5887b4be530d81897b3c1fd3e3daed7aa516619c974d821d372f1367b2663d9337da7d3a24e7b12d939093ecabccc893389d224678ba7d7611f5163245e629d266267218fa070d58845936b110d58899cc46389b99c95527b67896896a6eae1364fcb69b3125a9983d9e29babd1602ff))
(br 77
(k 8 15 0x12d2d4cd2f427ccf5e99a47c3dc0d334e8b5334bd38c6414e43c953d10e4bd4e23f2f8bcc53a485031872d46445cde43c94818818f9344fa159a0f64f89f7f99c8fa7a87a67175ea244ce6247c9788bcc6af33348a725e34c5d1231c378f65398ea945cca2465165e22cfb29e76969e3110c729e3f031213c63e47d2d999a54a2431f4cd6a1178f87ca63172d697a1c7b99a7427c989be2ebb22e788f14e666cf5e8c333c970bd9999e87090cbe3ea703f8debd97aae8fc5d9b0d25a428b12ac43e22871f67b0d21dc88a1d62484a931cf6ff25ac34e834cb4ab95731e4a788bb87cc57a12147cca772144850fa3a2f2511758877618f621a47a24854fd5d9b01)
(k 8 12 0x3690386a1c13e97a2f2786a44c311147ca64451e09f32c3489978f94bc23d129f13e7c91140e5e878990d07e47c0456d4b298bb47a243f9254186906980ab26f44c7c439130361a7425e6d06d93c44368cf038c88ca52909e2651e290a331f24e789459ec448cc0e1aa509d23e323c49d23e0213e9c94c2253f5723d2f868a7ac244c3423cf111e9d92c04d255c8f48d2f12247912cf27613a4cd1f3b2d88f12197a25769f21a4bd3a2ecfb47b0e3e3c433cbc94c943293b190cfab8832265f0d81b347b8873fd128084c922bb047a7cab4888f4bdfe895e813eb132c343a8ff19563192330111f8b91f40d4e40c47cec4067697c5c80a3e5d9e3254fa259ab3))))
(br 136
(br 86
(br 132
(k 7 11 0x6393eb13dc4bcce8f89ed141ce7a6d538a731c78a7d6211e2ad16612aa9e9b58a1563dced450c24288f2acdb3d7ba942ac4bcda734a6562567f0ab8ba5629473979b67a8fa5c1ce7a2ac7b9ec1a56a56d474f4da9f6289b25c78a7d62b307b23e8fa5a560e6a5d6e5e52c3dc4c97beece23e0da8f939ecb12c25868b2f3a895d1c5ad2e4acf)
(k 8 14 0x33cf721a928869f66b2709d6299e7b8f724e7b99e3fa1e9d18a3fd9eb53e89318ec31867d9ec7db3c679867da1467ad573391727f8ff15e7f94ac524ecf928a533cf78b89324f0112ba9aaea5ab6c53dd872d0fa162c7435291f6558fb869b54a2744eac5720f7869f48690d36a9445d3a5aae64e1867dca42968eadb147db3c536771f7fc84899fe49c8f8559b54f131628fbfcfa21b4d06d53a2f5549463c4c62a3eff07f31e4a1ee9f07eb18bced4a13948563175c852ca424f5b3e94ac53dd86f10a59795644d27678ab24c9f5a9531265399e808f1448af44d3a9f23e42834a5ccf4e94747de2b119f2f8b81166d86a92f716b53c4c80a3e47cf752d2c8f8459b64f5b2528f9ef2361854c7c97854c644bd9f5594c0c5c81ee3e9fa5e6d61bddf745))
(br 61
(k 8 12 0xc747c86ac46192e10f589f4fb3b90163a744b64a7da12bd10e6390d3c486b1d625d9097b8528fa851127ba44f127b095eacc619f6638f221b2947e42849e23c4fb27a67c257a48c9199f273fc86a029ecec63a1e939e29091f23eff27a8fceeba990b7ca493d6d014389b1ad0147d8ec33ed3ab9186187274e84eb0cfb4894b55c55e4e1dd524f54748c965a44c1deaeff0fa5296148c9c8995b93b0de223f253ec56e1a4343ba764b27186929f6ff9084ecef2d0ee2649da46c2bd0bd488a927689af6ae0ef4b17a9da275736cf612c5)
(br 71
(k 8 14 0x47d6a9923ebd09b98a4c559267b8f142495cb59e10153a1c9312b29cfb5cb3d3a4b40db2778a9c2a4a596c258a690c72d536598b55398a1ac8490959bedee049d167da757244c5dc9d095a9d44e8c5548bd1e284aa5368711626c789ee4664e8b9192d49c95bc49ec2466a56787ba944ede2b949c26d9e26d4b0949cbc7f94a09d33c48aee5b253ec33e7b095e84267aa71194f54e425276793d24f197b9f5015a852cbb489522949178c941c477488ff3ead42f6c233ca50f12a676a59b67a29448952cf95c258a9f17643c44c9e0221e9392363ae478a1ea74e893a131f21278a9d4a0895a93b391274e8711f4ada256a2574d14b4b36cb452d578988b1566d93bc436c258ac3)
(k 8 11 0x19c5ecbd190975d9627b8ff2acf14959e7d1e233c9727e5e3fcf133a2496896cc56b0116221278ac42c5019da7ca61628733c9f339293fcc797acc25d2611621ccf29a74d22ba7d08b8b9f69d5889d224a53c5862752d57443926bd16a21c97276937bd244998667bc65eb91267f8b307d59912bd2745592d24284cec677fb153e2e49d1b421c8b5c833ae56a8918e1ee9e9fd721b49d4f54ea5121424a75289d44b158618ea516a78a2463898b0d3aa718e2edfeb30a525d262d4bd0d69d4388918e45a9586b914a4890e6185ea4459ad57221c9f14a44b0d3a1212ea7c877fb165e99))))
(br 86
(br 151
(k 8 13 0x1273dc31cc394cb4619fe5cad4435eecd0da12f1f2cd2b0913619e8512667ad57233c599f6f7668b3096b351e3352631d36cf84a0412e931f70317227cc73ea16724cc3ed0d7bce42046d49ca59a1272919e4bae44bbfc4bb1e12b10974e94e3edee43486bdcc533e5a1ff493145992e53ca4959f6cf0c38694f7dbde06186a71867fa7c4f98e7b14e212c767a6c1fe6f4d9093da5e3e30c4bb348f8cf7dd144ceaa3dccf7da3eb919e4fc1ccdaa5539334b8fb7bc345266625c36a9e7629c39a5e56294cf15236a9df72949c8411f4b94e9b379091167d11f3dc96458f710d7b9498fa24b6cd26c22dee4496222d8aa54f8f71ee8540d8623c7d25cb11095eb14639094bc7c5299a61bdcf620cc322c19a52c364f5b044a3d9a49d173dd4a26684d6d2f3b23e8b94e9b1451866d539094bcad26f1)
(br 146
(k 8 11 0x67ce52d3350918e9199e1fe639f50a21eb4ca45999f39668a518eb333e12b123a6184cd3695c3d9a1867fa4e549f4136a97fa4e69127868a5a566947b365b01186668fb7f87fccc639571f5288098a9f2c56619b27434ab077a3a3e152669dc2769b2799bfc4eb1cf618f09136ff1fe27c7da4e7b4eb359f210c33e899b0c9f668771fc4589f4d99c4f8c761a3e463144298eb11564f9fd662c5334a427d3655c7d4a5348f9fe24e9a7715e598ef472d2998a3926cd90c9c58b1cf6f1)
(br 88
(k 7 12 0x3c99a1f53a42b3c48de233d3a3fcc348ccf66866a24b3172668d2979d84cd2e67c5cc32ccfb2921ef494f9f50a5309f24c972ce760faf116685166cd459366707d4e90f4cd9a2e47d3343c8fb4e87ba7c97669a676424c32cc4f98efb11348d33a49f50a424c313a679ee7d8185c88b668fa849f73b26693b0d267b)
(k 8 15 0x25d272929c84986c507b27d9a18e7b61bdc5ca1224c9f1ed9acf14e7b98a2f8b513ecd449471fc66bdd661f631e669d1333ed5ec53dcf610ab9424cd0a723e267fa124d99a6909b89a124359a9f13393a268491349d9a7b678a716a45d238eb145c99af712bbb8b53eeca668abc24cd4f893c24f6cfb0a043dd6623a9b2e449b359e47466a7cc30f73493f3b0c39489f99abca61127b9f4b33144eeb65999efb3386299e7bd3c629eec30fa628ff29b3b86ccc30d8a3fe66679eefb3dc841673d0f7559270d8e87d434b323ca71494359af7212c54f8a73dcc50ce4cd1e62a1a89618a4a1a49ccc619133ea12c510d61bdcf6f1))))
(br 146
(br 71
(k 8 12 0x8ead4cd4b4598c57c8b567c2427cc389929668cf3e65a33d192a6a399ef9938f925a5eb3e121673917acf19f2d11d2f56667c26c2910bb11327668cf1124dcce7209bb29f4cd17667af4c5848cf3145d8cf2ed3a2458a7713a6696a2ecab48a24334a92ee6624cc713a778f8c767a6e5b3111d938475f26789dc76d3275a8cf2cc95c3d9a49c5489b3e89d136a934bfc2748518ea94dcc433d474db365b0127e53a4e1fe57d1ca73f8cf47c6299f4714b8fa9c2ae3e67c9d222a43baec8fa9e662a4af0a96299eab1362a4cd255766714b4ec4ec4cf6315f24ad9e770ab898f933e56a7ab867acc4ad4e67a958ef1)
(k 7 11 0x1010f180976951e24e99aa7097a7c53b0d3a55b142729d2d4cd988c311f61aac61a5eff909311f44bd4ecd78a2453a6212949a55e22ec47d36c729e5e255172bc4db1c4f51f4c61213b1f909e2a761a945ea3e484f180931157213c43c5561ac9354c044faed2a176ff10e3ba7430ceeab629ec78863cb5213c602628485014fbfcf15d90948462a443ebc54eb3))
(k 8 14 0x3149e8bd6291748dee8fae4112cd5c9034b58b294249c99a848cd7bc64122b9122c59699a3342e59af78c859c749133425cb35d8b37bae425cb38eb167229cb313d59a5447cbb3d92e1ee4d2f566b90b35eb16136117a8f8937b8f747d29818bb206c513a274855c84d2758ef79c91f3dd2923e21ca7818891bc937bae59a2e4a709749ea67f8cd5caec66bdc3696a2e4bb4285aa3cb9498a99febb5ecf4ab99a24d7b290398ce35a457ac584cc43fe324a4ff448ff0a549b1d2a30c61c0c4b94e930a70738e93aa549853a75872912e47c6b2ee06ff6288730c7b1362ce767f98631c973dc7c166f74392b26c896191f3dc0c5398e2d463a74639854a13ac73d89d3352e935cc845d912136bd117449174aaec81881a3e8966a9e6219a4e97b314cc2748998bdc2c92a5ecf43793d25c89243314989b25cc73dc7d72f1))))))))
(br 120
(br 98
(br 101
(k 8 13 0x435112027ca2241cf9122a2c8e4a22243cedf6af133839332432d808a6a2e1a484a7a6735435f224c36aac8b3ee22b9097cf6b659891838ab21a4ae7a7bcec25d522f4874fcbdf30924247d07a090784850642505218d92d46c9dc86227d11b059cdcfb2151421d669188bec3e5521f43fa1d3e10e9f24e43acd073e52a27c49d3e43acd0748c267a156870872c53e4e92a531dc1f56290a245493b46d660fb4526e9dc25f291cf490858a7d6691ab42a67f12a878dc1e4aff)
(br 86
(k 8 12 0x4b5250f796c5c4b94e25ca755921097bee7a6d4fc4427d661569dcf52e8b82ae5af739c245ea0625c4baf443562938b87b94f2114e4b5ee589b48ba269da5a1b68a971172c4f79d9fe22a507dced3e25d47898929ee4613f134862eaf21a8187b2ae0e3dd23295078b856d170d4942bc8b3e8f60ce891ecb615696bdc8f29cdb130db090b229e26534ab45cba22d622ac8ba2def4588b0c4793d18d2e49d174f91315e61921243113e8579d53b84cf41fd664f847e772157c94f61213dabc25f45486222434d92a7df6096c1c90c44fb3d242484b13fc9556ff)
(br 131
(k 8 12 0x932bc2bdf2548db4d2f4425f22123fbe55e5e821d231312246c26233d236888ab91a2f0d035926a94b88bc6d661866b578ff30d7621c971b44ad2352c69439ee7f55cb4678af618cf8d8a510988a9c7fabc5295ec335892bfc89b0d7642461cd5251872d2127f12744c52e5affa08f922711849866d55a3c57966498af618932ccaf25849986b12127facc8b92d7f89161abcd62e51727a96c24a993d7c9f4c322e25c6f84844e233d3e986499b49893d2c5fe4b4589f33d849fd5685033e4e97c24c388911226a58a999cb5fe15e1fd574112390b0cbe14f96848c4e2229f2d7f9f42272d4f6224b5ff0912d91b0cea444af10942926227095e8276427d4255f3d2664be1261c35f21867faec215fe2a49167acc0ee9d908ff3faaca987cc4e8e9192128f137fabe4a7b)
(br 136
(br 61
(k 8 11 0x25ca3a1c4ecc386a5b27186f715e8498610ec386994369221ff25152c33ee42424fb11b2512261c356242455b0dee770fa7d98644e5a51cc31624388728eb157cec43a4258c9c51d1f90bfca3c4e4a44c8b226fb0ab7bb0e1a891f63ecb99d8b92452528e27cab7b9f43dd3e57bee2627655c4f92e55c86827d1661f454d149157bedfe48cff0a94394757c4d8646d131535e9567fa76b31722cd2212e4f9b5621cc7d24552cf26e899451535797be6133d)
(k 8 12 0x95c244f95efb0ee95a467c8b12ad12c30b313acf2987cac4ee1f49d44c949788989855b0d137bcb44ec4fc4c27caba0bfcfa2e5161229f3fca2abdf61acb92447d10e3dc874facc55e5697be43e55625d624bd3b2447325e8da1d3ecf8489f122af1f287246ab61cf433e12619fe13d84a7cc3052952cf849fe619ae5e4ac6194e1b5574b1221f30948e8b3d43861a2496cac17a9f21d2251ca7a28319f43ea7c3eaac7cb0eaf3d8989f11f9da4e27a7d89aac91a9c1f33b9ec25ee8f))
(k 7 10 0x3fc9d93b14e3bd2e470d1666793327b2b14b8687d2be7b3b7cc2451d577f9f215ef99ea57130af49d3b91a024cd137c93d07d9ec95fe4d497a764eccb0d1525e8bd7fcf6124f43fd224b5724f612610ca49489cb51229a2ae82ff9e9f426af984853d2f0929e99cb42acb1a4c95fe4952d8b94d0b1b)))))
(br 102
(br 86
(k 8 13 0x2771f43503588991674d4edee2cd4d80a7c818a54051e4be3e46c3de7f3b8687ba8ea57da4c494478f77dd34f6206b121af752b0c20e7f3dd664b9015784963f0323e53c348d86307f33cee4b014f90740c3ac3587230ae4f9332668b3ed3a2cc848671de4a9f23e975884951e599ec4295f1b23e57bee02ff1f62d9164984bd55071073b9270d99883d54b3949490ee49c35ee51427e762cd5e49c960226c7d99c21a9b60d5c4d8224feb37dc94498c14dcbe3f17)
(br 131
(k 7 11 0x17a9b10392acca710a5e8a76182f6669b29d9ef909ac0d4e047ae53685136bd99826e1aa7618a709b678feb32be4b230855992a46c4aa66bb96821c42b3e36b315ebb92bfc578c12bd4e59880acca735877166bd132af5d8954942e65a2f61b334053717)
(br 96
(k 7 11 0x86a027f22e9d5ea7c679fe1fc778b889cf492bfc404892990d4052521a80d5cef174faec2370d7c8588bd67c35019192509d5e87f55e3f0d0b1a2c062e9b21a89a364350116280c964613f2524a44c05fe27c809769511a4b8f724b014fa2455e3e4954580a6e2eb3026eaf0d4962e43426a89258a54d5371720286b3e3e21a92c8e06a7)
(k 8 12 0x8914e45ca72267fcf576950a640d4e47ccf4dae45787f99e9545d760898fc5d0924667c0d4e10d3fd9ebb2bc918bb7f884a1b3b3ec9dbfc86c8d9eb347c9486a027c8b929c53aee5e26701918b32bc9d2ec2cd2b017f84a8ff424a7ab922b309bb2a6a3ed2ab907d869f629612bd678af22ebb10392a9c45ca75da54538ff9ea3e207352559eb94c901202cf2029b2bcb10895888bd5e0222e91101424cf5767acc8f858a5e6648c579334bbfcaac5e0245c9722eb322e9b67ae50b1b))))
(br 134
(br 86
(k 8 13 0x5ea54b13dc2952632c29562295ee93a68f75ecbc4be9a57822e9af781b0c46e027ba3eab1562552649d3f25d3a07b9f9dcc725ca55893f53449a95ef3b18644d4e1d4a5156a70a59d84eaae27258f89d9f655ae445b0c2968b28afb97897a2d863ee76a57bc44619112bd4e0cb58ae4a530e6625e7d29c4be3a89c963e2548ec9603232924e852d2483a4d6229689d5c305372f8f8af24ab124a9580888926598c36092f450a2bec8b97a95ef17)
(k 8 13 0x49497899cbd9e7ba9467a468ba542e4bd979862e59e30caf20657ac64613b449eea51258f99e9b13a52ae6227b0655e9133dd4a2ac5dceccf4a89d126a547d0133d139284997a9d987333dc46d7a2e52acf7c93329c9999f0709b2ae3e8099f259187512f679eefb19e5387d99e755c9869d0a78993b3ed9e3ed3b7ba96228f26a495353e98622f3111799c4d3622ef725e8988baec4265ecf274ca9b5e8679dc5d93a67af4404cf44d37230f74389ac0443ac6124b4bd4051f4dc5d2a20688995071172c33b4bd9e40d629509d5e93b48c97c5e3e222b123e1857a1f6232f67a6d4ac112f5da022adee1ef3b0b999a4b231f645891ac64b1d4e8772cc9717a558ab24d319dbdc9789d93b43ccd622c5337bbe42e66627c8758c8d2acb))
(br 94
(k 8 13 0xf909b91883a36877fc04122ab084a3d9e9b274ea10799a7446dff0113646d119e884a6e5ecf16614ccb1f291c1d56f74291f09b97b3c83bdd4ab9039c2455ae4a57bab4247010cfa7a66ff8d83fc8c67a474f2467fcce0e2ec9d898bb3e6124a460a762e95098c1d174252a20e1094dcbe22cf5c8cb04ab1d339184ad2e2f0780cd4808cf19f1144c4e8a5042cf6128ba6d9f2f0fb2ae22f75c852a4c52aeccf19e949173ed3a2eccf2767a25d3b80c6d2a11b4ce033d13d5d93a9513b8084050aab5cbdd963ed01276515013e89312e47aad721f76152bdd5b1d)
(br 86
(k 8 13 0x40cfb25f1f20647d3397a4245c978993309799c4d0a08b99a3eff3ed2a9d12e4a51f5290344516a723e3eaaa17c499174dcecca1b50a1666729c8fa069745c8f9f6b94a95528eb312f88a76fb2764a5174ee5f1f52ac459884a14fa6181b55685156955c88f86d7d889a2d3b88d854af7059ac4f7658f7428fb47c3facd2b0114a848c344d1d09b7f89b30e0f334e897c0c478fb0722e1131388bed4e24263bfd172268b9fec14fc1fcc77fc8e3e52c9994e3aa96a918632cfb2cd1f7fc844d89b47dfe958085588922d4e48d3f1313eff04e8ff1f9188bbec7d22e590777fa2e956092107f7f9660e11f3e9174a9fd669b10324cb20777fd251140cfa14ec17db0c1fe8baccfe5392613e429267d222444f6b327663bee8e27c939983c90a9f2129d89b7f9fcc78fa956325)
(k 6 10 0x4dd957694962950cf4d94e4a4b14ac6d111263de0612a9b8f885206478b142b3e3647ccf3dc89a427ba749591f3d99eb188ae431d36538a92cca7388a7899622c24da271f0c781927292c52b25))))))
(br 124
(br 98
(br 132
(br 158
(k 8 12 0x214bd1661f5564ac2ad0b6549842a1d170e25051e42aad5e4c57b070732e4a54995e24c5c90aaf2ae820f29329442aae6224c55abc55a1562f30a915e24ce6858e8a52bc99a1e2e10a4cce317a08ab1565297243c5e6210aab13eff294b92bc2162e875892b2c33b2c3170a94f8bb4abfe42cb08b2ae9723d4a3ccff23d1a0af52d2c4bc9323ccb9da564852b45e96973687d242979b424cda25c9f3eb2c45d962d89721c43a4cda879c41f513a2a1e4bcda8f5489f2ac8f1264f91e7f0fb9ba268b8fb97d144f9ee2a449aacd658d5c5597647c3d0b11)
(k 8 12 0x10a889f4958cf838a17995f4ec873ce228d07b23e8e51c77ae8ff23c799fe2851f474687f87f444a147d1c4788f50ccd7b2512f14258a16364ec9bc852f3de2207f9787f2bc77588732a643372768bccc558ab95bdd962c52126ea3cae0f1d04ed0e21e5f618d91b142a0ccc4bd419983caf4a1a5a3c506662ecab2be967183823493a7a9c4ee9e8714b53e67252aea2a8252ec31779841c5ace50f1b12e5c95e45d0f330878bbdd970d))
(br 144
(k 7 10 0xc318693061a768e1863ecf44ec95feaf23a275860a98ecddf613b44e8e9d929234ed13276a58a97dbfe7b11043cdd1b2ad4a22f1d24a8ec6c2a53e4393d8bd14476b61f67aab5788745cab0978bcf4b55c94709554c7445d5e22eab3c97654cf5fecb)
(k 8 13 0xb32f44f9f63621e7d55c4c7da2e3f889c6e6644d3d87abc10f9e9eeab3e87baae3ac30534ae02214812849d90e42c06363dc7b94d1b24a61a3c939ee7b88881043abe370127b117982be0e79a0483913579073cd86a122e176838873dbdd87119ca743ce4e1e665c36663ce1e4c51d267258d90d46c8ea1a9ea2630def572268e88b9e6af30e1b33262898f78691132e7b0f9c880c351320214d2f2c6c3113cc23e7a4f59679c3c5790e11eaf21a5ea1ca656d33404fa3cd4f1ba2aa4a6a0e126872bc2628789a7e365150716289c6e4a44d2f3dc499134fc6c49957078e88ea57011262ad5f0710e988fa5ca3a2e5262976110f0157c6c21e5e0faa721c2ad9f27898b921def114790143511043c9e22c3086d650e58abde62bc4992a8743c8ebdd96b5)))
(br 102
(br 96
(k 7 11 0x5dc24851070e64ec5d772d22e13ebb84af4678cf11727d769529cee095a69339d8b38baecf7429451664aaec51566f712acf5ec64133594caa73492d29c53a5a953b83da7c21c969854a9b13a5283d93f3313f174aaec4ed2f177174abdc4e89f4ab3d7b0d12a266955e9271365991f0f4285ea561a236a714e770b38ca168a2cc27e6661a565b01)
(br 121
(k 7 10 0x45ca2c3c46d7622f4558cc443d622bc8baec45d5e3bac6662f59f0d22e516424b5212d457d16370108ba748bcf48da2f0d5d9172a486a5ab580a5410f3ba0e8ba7576484cf2430120e27a858ba1b334252e2670d085a2c04516669a8bb98c3c67c2449c853624e8ba42bb0859ea8ab12361f74d90c055eb9)
(k 8 11 0x5eaec5793b49a9c8c92a25c875c9314e8972cd6285161348a749854a66712457a5848caca44cc56a13659cc4b0a6a5c65a4d61242662b942b3c514fa999f6538ca29d2d24cbd4a8af4b4bd17a5d21a26ecf4ecbd8ed856a2cc950fb45d2b810958b91799dd44d92ab509287a665acb41f4b59d84bacdfe12a2cd3eb56789b8bd150b0119e2e5762ccc3808a7067a6d725a8c35dcb4ee186a726661a2ebb0ff21c99c5e1a4d572b10ff30e5a5ac055e3dc7faec2d48da456624536cf13699a2e5ac057a1febb3dccf19e9b0cf5991730d76950972cd627b896a6d9e0b596b3d175dae43fe668b92d5ac050b07)))
(br 94
(br 123
(k 7 10 0x4890a4ed151708525e8f9ec244351eb505cd3d3396847a4f2d5a93d12747c3613072128983dccc3ed14b593b044b61a45c8891742cb5721d45ccf412e4892677133b0a1e2f0d848a111e8b90d49956914063acb)
(br 128
(k 6 9 0x10a65bfc88ae449e4a31d330de41d1b3ea152523626e0e65ad65a8724a46c5c9254cdff074291b25a8ec1cf35a98295)
(k 8 15 0x11b41cf3254b909579883c9d394951e91092a6cf6514954951ea108744e1a495422449b4ab048488489f7fa565a1feaeb05392d48989144911284c14ed144a9ff2d113479fe11e913052b0992803d9ae1a92a4443582a55091d465250754bc35372f18213ec15089f3fd1f1313e4b91e13e914e849cbc93a5e9f13f178680a70d495829f7fa56660ff25ab3929c44b52226cca30483acccb52c3448a724e4610d69196a2426d0a4e83fd3f17488fb13f1760898a447991723c734fb0612959eaec3061a5a88990e91304176915a982951225aace4a44c4c53a951112868a26d525a9830d041eca913052a1654db1e27258d898a2260a6c99a2e3064aa11074450ab913a5a942177074884dbfd829596889b0448acd3111e60c3421536b928a152489ec1767548a3c8990ec192a8612cf)))
(br 90
(br 101
(k 7 11 0x10f13657a3a024c5cee9b2bc13e128786ccc798b9024a6d630d8b92d47496ae4ffa3aec26d6224c17662174fa9b9091b1370d1564dcb50f010894654a10ea524c45e969daad7217247a4c4783e9fc8f9daae3a12fa5a1c12655c5cee13c6143cee1af7)
(k 8 12 0xb909567a031b095679ee80c1c4a898a0e95678b917225557077b85cbdc4ac6c2ad2b0780cb47f895999335892f44cb112258a559e0ff4acb51d80c945889d99a02424934441f66680abd4e4ed2a40467a029596a1af322287a122563a1e69596879a0f2d0f35792f49c3453824ca29d2266325999134251d10949c3441d2246d0798cb44265e4381525b539f62621d135cc459e4345d94b48d572d1120fb1d8c9074651d5c9134ee1b117b88d857c6d1186842aac8890a9b96a1c86a3a3cc99a970796a5455a3a14b5591d9dae622f780a3c4a82b93b7fa6cfa29c9da7666212899f4956783ec9e0233c2427d4d8ff30d2b0196826d0e4aa7426e76b12124ab3c8888f9dbdc4798614e7793c061ac1))
(br 134
(br 78
(k 7 11 0x15f4518657ce426d76579872d15e4ccc350a5a4cc24d7257c6c4acb5e64b4808c37ba84638c393a5ab9889ec79a22494bb222b9678a525a9525a2ee4a2be72910a9329393a8c34a92f2551392a866615e792362be4a8725602445ee8f276888a5968f730c1a47d9a89d9a64b13222a55384d8bb2a9393e922969dd2a10e61a541dc9b99c4c55a2661bdd42c1)
(k 8 13 0x4242ed22404cf54cb42c4bb24e121263baee5a712123dc3fc9f2acc396aed222ec4b66250b3d0154a3c5d9521175db0e5a0ee4ba7ab122e4bd1799aee12f30a984909136a99985cccc83c244b93e26c9727e7b175d8b9139476769793d156589dc58a1e2f097bb2c27d765396222ebb1ee1e7099ea02a707b3ce8ab110930d772d3b861aecf733c23cf361c05423cd1721cff4f41dd1721e12b13dd96c1057c25e60f38baeca78888bc2496a1e2c3092232d8baed962125db2d820933a90e8b91796c1c28ab154897142bb2c612f3276798388c3098b8a942562cb14222e25e76cb5d88758b06664b430cf647c4445e8a25e88cee5a0e33d41c0e230a1e2f6184b2c5091765b05eea5))
(k 6 11 0x46c84c1c4267a7bc44589eecb03ed093dac484cf4f7888f765cec99a7a7b92d4853d83890cf490a369e8af99ac4f765c5c8391e6594e2130727647b2deeab))))))
(br 128
(br 102
(br 121
(br 90
(k 5 6 0x504cf4990761ab44389eac4a247c8da3d0d449254b60e9b)
(k 8 13 0x4848905d1c61ab105d1c61aa912157ae446e1a43422e1b579690d1074db0c1dd26fb90ab40a63b9ed075792e46d2d25a8dd5c3f82eaf4b14bccc5c9622ec85362bc60a844ce3645e121ecc190a6ccb5522e8486d17199a7636212af2664cd76a110222ecaad96a14504839ed2e0f6975484ea5c3d90a9b5c89b10d348f69756883a8412e3bcccf69d5d87710d43aa447cfe47ab58695043b0d52162619f7211f6a096261c7c25d5e58c6c2bd1215e854b8b160c5d361ec9712eb12368b8678fa0645d0a9b2c21f721a690aaf5c85051e2bdf71b2370d04da5e827d9871f09b6091b26d2f1756d144cc3d9fd3622e4ce0ea15d883b0ccf5483bccc5d88933d17211767f0869fe121dc67142285127f9087f41e069b5890720ec30ee3d8b14db3d5a49d4d21a2c97a890f64dc8c2ec7b5087b4dc1d5f25))
(br 131
(k 7 11 0x254a72068dc9426caf29c93a5a8f9584da1493a068dc948da9c46d1eb567c744b93626d4e2bc3d936bd0f72d9983591e53a549b6188729c8f12d43a6d6a0959497a9b15e4a87b5ec6c9bc0c5853147cb64b2304a8854daf67a1429b2ee4225c42a4aa110ebd0c6af8dc5c4b8b547861a849eaccd61430930c0fea192acc84a6646e4aaf3d84bc84b552c94925254c3a6ccd76ff)
(br 96
(k 8 12 0x81d5d1b10b0925681a372504492a50c6ea61126558a9c25c9fa7a665398630d1e4cc4c53db2a9e361868f33c9ba7c878a126e6687236a792c8c4e89d298ce0f733c7e8a09f5ec3c8fa772192859ca494c94938532cd764da762ec5393ef713e4dc3e57450b627d7645898c25334dc36ae15ca7133486aa2168a970b110a5e95d362854e87089868955e873508569365742a7e371712a2328b22e9dc868a15a4fc24c34cc2990959cee5a4ec22d5a4cd0a13e9dc24c34cd2b2da693313e10a50c5d2f458d899a3c23c939ed42bb0a12bacc9d8578d9574ecbd0a74d99a7e4aff)
(br 141
(k 8 13 0x17a57c94b50b52f453acd3e14254c947da540f2654997ab567c742f4af998a12bd4e9289f33c67af4af5ac8c0b654accaf93945425334b909496ae19f1f2f4af5abfc26c6d8489b1764d91e509669f04d96757849f613e955ab3e3a12f331364fad64627c2ccb547923176b34fc9c871661b4fa172539993384a5dfe19e932663686da2a5c4b8bd2ed3e950cfa2a842253e4b85767a6c4b8cf2ed3e27d121ac9f33d36b38ba144b8972cd3e2bc9724a5a94e9f9183dabc9f0f63aa5dfe10b2529c4854e24e9f5ac8c508854792eff13e5392e494fb499251f695126b5478fb13eb542c759e24659a7c99a5c57a9c4b8970ae9b4289750b3c509f667a4e2ead)
(k 7 11 0x243173fc819f627c9d9f6af7f9ec27e2e0fe7b14d484fefb7facc4b4ce1fcf7230909fd624a8955392923e86a567dc75264ac39a1b3b4f842ca52d485363ec59ca4ff3db3c05e9525ad5e56cf169464b4cad9f278e9271764482bd7727599274259f3b29a44ccdfe4dca743e468f)))))
(br 90
(br 142
(k 8 12 0x81acccf1673d2c41324ed1eab132cf30def1115623dfe23c5392655ae49b988ab15a9f27a8f15ea70429e48f28a6e461374ed5b2117a17653a7e760fe858b8a755cf5661e521254569f449a4213219d5a934aae59f1b24224cab7b8f7599211632791b2c45c5e95e65aaccf8d86792525554b31566795549c6e1221424d572709fa6d5667c0c4a8952a5370958854e4eab1266792755ae4c37b95b1334915624cc55697e4307)
(br 121
(k 7 10 0x1092e4849ac1b66a1b67a136ff4265a8717249c96bfc86ae64643486da443cb5120957fcb496c260f4121214f0921ab90e621a6d43abe9624e7d2e43597629d9e60c267a29cff26cb904c9b50eaf90a344f52d838870874acb582c312324284c1c53b3e4a187034261ab1)
(br 136
(k 7 13 0x49c7f88dd055649d3f0d02a4bd4dcc45ec9e4a49c53a3ccb28a2a69b98c6e1a5042acfb275148697a429533113141d364c50765bfc32ea6a091ab912747b0e5a87262a294513643cc6362bcb924683b0c30c54bfcfa2a662196479b4855ca1e5b3d2ba32d526282af3181a6c93b2e1ab1047d153128b278693149c46cee5a4b5452e483b1586f7)
(k 8 12 0x4b493c342f4cb2bc31d5ab913e2bd1e43c9e1a4c42151ab931c43c9e5b1b1219a8a0cc4af0b3166cb26d0e55ae4555564d91ec396c1c5e9962f63632c5a55343c1e06968872c55e1314a9532d40d8725098a4660b2c52e13079a8459368db0491a621368760b2e1a32c6597b1b1972123610e8d27d6683abc5698283b0e4b1709b2422c48793b2e1a12a8b2429b10ecb141a588729e21e969b2ae4707047aecab26c9f4a94149cc743c6e5a1272a50e7d1674516667c2483a624b51ba28c141e1295099304cb9d85d95ab3276c14f9864eecb2103ea550a2eca965ac64aff))))
(br 98
(k 8 13 0xf330c79a228da1c4763679a5430e22f70ff659e646d3343e4a3de3a24e21cff8dd2c08b61c0cf61f4a78d9961b4cf79ac68aa909d83952153110fb1ba28f341e663fd1b07755986f31235c8a0d2d337f987074a85598630e470717215b4b2a587117bcb42b56667898c5c9da96ff658ff45c58c763610f4f0a910eab29e96589b42a50e58b3de63ccff043a4b4b79865d2e2f3512a7bcb44292a7b839a54f73fc760f090b333d4d7f8498b99d9431d8d8534cf7d857cecf6ff0734ee3a7f88ba355f1b568ff05798723368ab568c34ecd430e4615f4b296ab132bb7fcb44b89940d5630d262f8552a49d50c760e29a83abcb922e3e89d264b2a5d732313b3e84ba757257c74265562748d5789915e9d4387d12da5a4e874fbfd9721)
(br 94
(k 8 17 0x9199f3d3dc5c83ec95fe018eb94c93d3ea163621487a653383a4b2310a2153292c4453d3342a4aff439233cc91a0eb9474a7a4a99bfc839e63fe4a9d4a81570732d0ab97bcb42668521f3520631d0b2543892c8cf30bb4fa1f174a92d24a26c599365d9f65a957fb04799822a44bb04ea3fc8d997173cd0a26c7face4a1fe8522e6591783cd47fc950e20f1d0a12ccab8b86390ecf2ae0e65cd5ee1770712e5dbcc4b87face4a25de64cc929fd0f83a14235fe0febb7990d2ecff4fb052b09)
(br 86
(k 8 13 0x3fd3b17261975e72114d90927658f724e2be3625d96798b89ec6c538eb272c4678c161bde224ec536428f91f45ceaa09e48192eb179d14589ee968c36089daae0f29765c5cf384cd423e9b8489b7f90361849c5e361172d242690c72669790ae481b0c638a76086940d2f0979a542168a19e81849b3d523fd1733d2f1b1667dcd6421862cccf4d6122cc83cd6430324284a5c27ccb41e128558883c242cc9765d14968ab1570784a15ee12e3ed9e4917c25d7215667a5d36479673b167074ac7441d868b92727467aa5fe43416745a5aa447d0361b043f98e83967091862068fb0de61fd1f51d3b535ff213c87918e9d059a0e79c25361e49d30587030c1ae8ff84a156219e60c34fb2cc8f8e68396641de70911b599f647c7da15364b4a94252134bfc39a0654a46838a5c7d0360b0d2b25)
(k 8 12 0x2bcc329c4f4872c68a90a6c45e8ab91fe30d3d3de2215e8792a3c559760f6ab12ebb7f83da1d5e1ed0329b215c8af2421ee8a9b2e56240d3361bcc96a422672332a6a3ed1722f311e621d3d3de2e97a293148e4acb117a288722eb1928b13de6a9392545c7b94593c449abcd8624a495363ed2565c85fec113a5491784884c763617261c0c5d9872d1625d91f2c4bb7f8fb0da5d5c9331771f61c842c59e3d8c7485fe1ed86a90e654a0621c81b1cf62370328458ced2f097988dc8d1725a81bcc1624f94e76aba361ec9dac5e70904b98e9b8f87b136b13b87750bfc40c63d2c81d36468b92d47d0379b0d8295))))))
(br 121
(k 8 10 0x10aa695e4bae44bab4928a5869211fe869fcb54a9072ca90a5d7224e4b94783d942964a8690d4d60e6109786a4a2ca96ccc3fcbe0f2950aec41d1b4a64a21c972bc45cca929de1a1dc24e1a975687fa363fe8f211079294b0d5089326caf25d72b10b19292f294b1868774bcb10ee932aa1ce7a1633b86a5d5a15a9325c24e429b2c5724d492a6a611fe5ca361fc8d9217faee4a2af3b86d9452a4ab10c19a9371633b4be1a25f331627f92ca542cf)
(br 127
(k 7 9 0x5293f2520eb90949ee0ea10a5459174f88fcf48da77554bab45094a23d6627a90c6d2e09f99a548692992a858227b4b17225296d545365b2550cce0ebb0a9479720853da5d5a14d8ca1aa51292ed822ee0e8dd545684b667075dc9542cf)
(br 139
(k 7 11 0x131284b905ecc67a142cf4c4598cf5c92b3d42c6c50a425893d8d90d1271b52855e96436768dac56626ca1050aaf354dac447d2990cbc499431b67ab49ea624a5421426b15e9b588132529fd425e8569725e9fd0a9b678b9434c32f42d5732d5dc1c25335989371431b12d47d5a33d4329aa88f99442acca713e2ee5e950ee33d0a16c9b8fab67a04fced5a50cd443916a511f5389f5da561ac1)
(k 8 12 0x11e2a4a76099441cc19a8c1aa821c7b32b061a3052f18242d5c60a5f332564cd2b839fe4aa120e41d2f4c8a12671b12d4dc1d0ab91824d5255082da363d87b20e771fd36a10814db06a607f1ed432597842a5c8f9429b58ab43eec28c9724654208f53853ca54258a94b39285292f2908f4a54aa71864990250bdc2e69a14ac394840a1a9f14a4ba4e76b1568254a15d9629f0ad2567a11ea1252ad528ad4ba4e3609b58894cad4e4ad76c383842acc42ae4498932a50d9eab456c842369726d5ab1139184b14a55a13baba664acff2913755d364ae4e24f3355c7f9da3e4a07f4dcae0e24a554ca7b0ce858da859f1d))))))))))
(br 102
(br 124
(br 101
(br 88
(br 67
(k 8 12 0x29e83bf43ea023143f4ea7d4060f332523ce6e7f898d1e0a4f4b931479cce0e2564a667472670780c843ce1224e66574b08ca838f3405373391c34a3a8a14a4c96b479085cd1cb57e85a9232f7b844bc48699448ae66719024e5e2733391cdcca09b4dd4599c8c84a672f86880899a7c8c3acbc4d926f35c8fb3f53909fa7c8c554fa49cbdff1513e426524bd378a89127e6680c6c27a9f4084e6964f6769f7f93d4ad4a358c5295050a32bc8b4529a949fe51573150572058a515155ca32fda385b1ac35ae46f0b9aca6228c913cc9fa2c8c55475415364f95551a044d9553cca635a96662664f11b9891b4ad8a674987ea9aa2a04a69fab9435ef17)
(br 79
(k 7 10 0x4650f4ad1b084bc6568d88c8c590cedfe7720a789ff472324ce1a46c87cf499c34329232f61b153e88b2368a9f43a8579d9e709121455fe9962cdc6289dacd219e895a770f808c5232629966e3141025315eab018d901276112fd91cf5fe454555491dd37330fa4cd3932cf61b17)
(k 8 14 0x11b8097228b012e6623e94b56cf70b638ccc7b86a6c4c47d26e8ba670d4dbcc8dbfc5a90f45e0a4de1a4ecff6293b0c579cdc3152987d1c4ee428dbfeb620a8b2367d062a1b3b87a36b52aa629014356a4360b17a28fb0b52e662869f73b266909fb17236ff8ca4c4c484c353628c869324a4aaa0ab9082a5321a785ccc47d2c70d99c1cde9b9183e891ccd2f1093296b3786a6de648c8ea2a997f84a5ff3721a4a61290a2a7bcbc9b8ee2530d7bccc4d9f626e94b144a66f0d799471298697262cdc98a1af79dc3c5c887ae4fa2773751d8b2b499fc838fa4ca2e314449368111555536b92668bc35e623a5d93d3fa64475154c9edfeaf)))
(br 79
(k 8 12 0xa90f53e91e46d66891524c8a9265ff210ff7a92f48e1ac121e95a2a23686a5e66232f143cffa384ed673d46c486324ee7aff10a4093b4cd230d8baec86a5643646485237f8bb22a42a9e7d8d8870faa91578da1abd11e86b06662bcbb2cc99c34aaa2aff032a44a9aaa2a10abb2a68a0af55435831b8bc04247157f9091863646e624251746ca0a124f62eff909234247ec6de243d1b21e8dd0482a023e9773307ecf547598892433d0b6909dd7717408ff4c80a3378aa1b4109ca061e8dcc41be721fe7d8a88f1f6370122e45e6e1f63645c997fc85524cc7fc849b9e32b2822ce9e99c8c21452a1e121dd331b29e9e90a40840cf52a485474f486903333bc5d82c5)
(br 82
(k 8 12 0x892443093248afc4a919434bf3889ea1e3ed334acf3b09c49ec85131528e8386f11238a4e2e276ff0e22052a44c5d5e45c205e69508bbf522266f308137c5d823cc37c5ce30d4baec87a2e45d122770f10244c5e622673116a8f11f2f09130653178c87121c8e9772f1822ece25f90f1786bdc4490e4ad1e0f637aa479089479866212b43a249990890abc99082c74f6498de23de6a93891b4cd0f105b093321282998878bbf5024ad2345ca3a1e95a3c45e5679a1d82c5)
(k 8 13 0xb547c543d652bb0879dc879490f4789ba3d6ac510727b175d98a22ebb316121bc7723cc511e3ba4e1e2bd1726a2be8e62899ad52149a1c49a5e2ab90c2788f5488612644cd7291518611ea915483fa649bbec43d7211f2310f1711ef34488697317172f349d047a966c18a83b91e910894bacd7623286a1c1824e5230d4d8c12450f171722d4a916a54cce1a937b84791246c4389137ccc42c5d729b10705c9d666879182e6668724e2e46dfea309723de628c9b1338ba46972468f378a323dfe46c3dcdf33236fb0f547ad51749aa602bd))))
(br 121
(br 98
(k 8 13 0x294bb24e4cd026092780a7c264b1518b109ea67172032740aed3e2c487a362ee4e9f9d9dc404b9065439473bac546102b52764ee4640ac48d93d4064e0ee818baed3e85132549722365da6451ae4264ee43e761bc9928aa6622e45ca8c98a945550d45484cc59ea93884559ea9256448995f91b456c2b540893ad4b90b58d88f16acf93aa6020ca871dc2133746cfa9f58a4c5192b54851c250f16a339234ad0e2ee4f1517e28d0f1b4c915131405155488f22a815a977272124087d549314c98224f15103015ac6d3ef522a849f649d8623ca910d54a7e8230e0205b20c7b9987b3e96a9f22e45e6611f159584e68b0122b6193b0d02234c311595ad440ca494a2e91c347d87d49ae44a487ad88949c6d62af)
(br 92
(br 103
(k 7 11 0x17aa91f69d0f54c9071dd3abb24e4c9150a67ac3666214bd3d6122368aaf5f69711ba491b4050a1091bd2f1b4557a267150d6aac85ea9b115435162a61246d15485f612198c150d047c1662456aa86aa42144096d0e9b999094553219c8f242555498aa656a93)
(k 8 15 0x11a8515eb29318e9fa954d48489b87d54b515584a1ef52121373187a430526a43dea48449cc47aca60a9d15b4093d55499bee829093a0d74115e5fd1c9d7a93d53c5ad248b90e4b8e355147aac849e8afa791b45d27a488f7ad05271510749c93a5c93a3dea3ec9723d26475294d4479277dd04479337da047daab2157aec8ea1a10782a3c97989333ec49c9c23d365792e45c971372f1f72749d062a1f71d2aa21662a091d505271b09736927518939ec93a3c3e912a6a5e671580af45545d435364149398d4651449c98c3e8f05498a30ca8510a3ecca5260a93439050ee3daf4a2aaa11d0d3ed020d7170d73391a148ba6286845d14d620b33455f6934b81f62a5122a3e9f68d0ea1dd0a3e89321c7a45c7d3ed1b55049cacfa7dc155eb1))
(br 74
(k 8 13 0xa511e86abc6089893386cb4f52bd8613e9112386b057a9d04d9f68157860a757a204713048ba4c38abc608c14baf61a1024e9f44ed9c8f435eb1510714b1714b29398af1acfb408c345cfb4e8932051e4250f46c9491f077a8fb45cc317aa522e8da7e6227c1c54a4fa5c5797a52c1c1dc9727d0229493388bd60c5e1abb02d5eb218383069e95bd62a2a4711075d96a811294ed021de6ac186b3c2055e609175d845d2649d76815a860bec46d1d4991d42ad59e49d471768122af528e25a7140abd8622a9d12d535f71b22e45e665ac348ba3a8693923b5950636912464e85652e4fcce3645d2386b057b01)
(br 95
(k 7 11 0xa2c5c3ec3d0917a4ec548a85ec553afb0935d90946d9f3105d8b567c1e421332984a1e8d82c8fb2f13b2346e2af507ea965217a891ea2ea062a2f4a90ba81678a51299d93acf60c345a9f686a4607acdd523d53ac322efb2d6421f72b45e2a3ec4997b170922ead63701)
(k 8 15 0xb1162af08f8aaf413e8524d7620b3b1f63ea0a93588cf21e8b91725ccf8da257b3111513b3333d5219e811174fa44a55d8914556a2055e0ee71454cf052cb5059883892f15a0a2412e8bccd76915e80de45c9752ccd7a9d04090b174f837c5c9752aec0ca819690a1bd7acf6085151532a0a812952310932a0a5acec8b8652d6b21fc9791af48ba2a8296aaf16a3b90e14a8aaaa718ba4d630d05ac1e3a86a2e1056096b2d16a930fa7dabe4217a970bd9993a2be8b470715797b178a80df335ea5c1f693589555ecdc24d625155e554c15ec5c4f9458b89343ad6370122a8084fd469d33d8208f15e2a995784c6031b202608ce224c14bc557a2249124251e2a8dc056a13a94d1c19e8d266670746d76f5)))))
(br 96
(br 122
(k 8 13 0x26e669d0a308d93a47a1e469b99c04bb099d6d2b4a830ccd3a13647cce0221a47d5c8691f2712b44d1f471219da4e99bfd1b5d897a7451e5649d0f9d88b91a3c93a5e91c344067691c6d4e2367f9d4868bb8792b4be120a2a78da14458c229d333488da9ca20d33982a74586668120a47a6e7fa369962a7c5190726c2f6668f4e847a743b90e8391e95808a3a0e9b5d847ccc4dc8c4e831d4d1f2b53b0c8691e4860e2ed2b28e93c4d3e4ac4789983aec9792183a6d7249c62937332aa555059cc4d46277272724e66a23e8f1307d4e86755c42b148f5ccad4ecf)
(br 94
(k 8 14 0x871627b9766f122cf2aa8b84ea3d862ecb113acf7d9946788dd1515589f46190e2ed9e2453e1065da744e52f589f44ce2e913782c4ca871629127e4610e61a2e9d3dc8baed4b0d06f48d0d41d3987a5a8d9234292d12361a2f398288f2748d08f9ca367d8ac043dc37aee2e2edf62c4fa27c7b837c5d76852748b9c47b9f61a52d3b46c4b5fefb80acc4ea26878732762e27ca52ee1228b2f25a9d0de91a3e2a2cc6b22e619f69d13ecf19e51d3e5284ca3c9f7faee3220c8b88b9bc3da7e669d1175292f45d3ef733c4cd3e4b412cff1752aee1a1f696a2b4713b3ee4e21a9f998cf4ce366f08dd562e61a67231338a8c323683cccfb96bfe0295)
(br 66
(k 8 14 0x29c91a2e7f8809229759880c6c465018dcecada569da368753ac4047caeaf1922f0d53b0c4056222c7b2ec21a818b85d9231b96a029b5c8a4bc5132561bc95cd58b092030d2028692b123559ac6d4ecf0f75993b535055385dc244ec5c53977194a8b123620a591948dc66764ee7aa707749ca79d8a54ce2ebb25e55e2ef72768996b8b89aa9e36cf8688dacc99a5691a36a7808f73c51712b9ac3c44de223d134ae6b0922e4ec99a7b17ab85dc5e5f0d1495852b9a93345ca4a9e1a80c6d8a9f)
(br 59
(k 8 12 0x1f50d2024161b173fc1e232d550520a48c362ea71467f91746ca79db145392a3fc9dc5d1b23e024cc5da371720a5385dcd4814acee1a4ad1b2568dc5c848849ec86aee4e29c426569bd8e4220486a029e88d20692538ba373b62a7c4650d58901968754d50d5387da8caba2e83aed2ac321a4cd2b4a68a267193a84ac3ac6d4e7d226958bb8d8eab99a85393f17025ac52e4d54e4d53f1b6287eb145cc4c4aaaa484aa94d8b172ae909557ec648c8bb556524666b0d1555ca3280901628bb27c814d61b1b9d886a748da0e8ba5426e020eb19435014aaa48b92baba0e2025da54758dae65acf)
(k 7 14 0x958ba74999f70112b55cce2562ebb17628cbb4db0c868a9809174d91b2eca926d72cf07daa4c327cb3809014acbb25623d769d5c88ba9c7ba7c53b3c0caa74fc04a2a1ab910d538bf29d4a24f0d4ac21287c9c29c5d2b9c9fa49ca78dd2484a1b2f4fb167669)))))
(br 126
(br 94
(k 8 11 0x2ec8db3c16675454e25885aa445a9366b16b310e248a3c5a99eb344c64224e211b679cc8f4882ce52cf788a31474f98649aec898992d636cf98a542665acc427e2a43c30a7dee1ef3b4bd175dd051222e94aec97a6659899c654a5abdd2245c22f553a96a9b58c340c2cf989e24148d26226347456aa991464b92628f5533a156206f67a6ca32aa4649b37a4c1accfaa898ac498a4e0a9919e515ee94c5d22b9)
(br 87
(k 8 11 0x93186bb4aa045d94e11ebb102479e33d4aa648c93b9ea1a2ce1e24e563fd175d889a2ef11f48aacd0d4fa24b928290902789094848bbc45aa053e0ee1769583894a3e568161b148b9027f913788b51f478a9e322373b2768ba6e1a1272b2ec8b88ad5532591770d0f649893959f5721f4534f5072671310e23aa53d9275b12e49a1e4fc6c56c3c6428bcf4ce1f4f62728ea5c9f29cec0d7174b8534f91714e6749cad8ab1)
(br 73
(k 8 13 0x26c45e1a62aec35a8c5898a5c9ec4d9768f1765a9625c85cac4fa0aebf25c8727ca714eb1628b12af312e4539623c478ac586c5338b50f14cb0d1f2b13e8a96a5d97229c8caaab9588990b540a7c2d4ee8793e95ac58a122bf15548ae417291aa83ba6eb93163ab50b586aed9f1b1124a8a58691e11b44cc47bc344c51240a3d6a2248c9f44654f0d589314348f19c45d36bb262aaa44aa8f7828fa2161ab15c8908651dd3eb52945ca9c4b9063b8b94351b53ac58b3b)
(br 66
(k 8 12 0x1eeb31173888bacd12bb0758688f2770d7b8f759848c344ca544791786a257607faeca3413c47fa644ac775aa058a9f04fa2e955d88ca5286a448ba2691a56f15384ad6a812527fa658ac323a17291204132bb26d722e677318985557291172f18b848acc27e62b51e255522b90b5555728695798aee36cf2361171733e1a3fccf27b175984362e9719ea75c88b9fe972968d94712e569f62886a5c22d722d4978a7554661aa712e8b86790eb953acc21a78ce4834b87fa1a534bd3e4351b53b1676b1)
(k 7 12 0x4ca9cb52e4bb1124c8b540b145d90d2654e22e7fa658ac311312262c6d4e244bb11a40a6d7223c62a36995ab3c4d50598a1a4798a3154e2656a21af712223d12bb08f5a8f14488dad532c54f853c6482ae48c9727d20a5a94e41573310a73a96b0d0ff33a363d90d46d4e58d3ec558827d2a27d1ebb2e42825aa04f14fb14d33b)))))
(br 131
(br 103
(k 8 13 0x9d14b5991ea9119406968da8c4a97299048932434e2b1065434e24251e4cae53646c99538bb2d423d364cae65a770914048da1ab104b8dad54e24e8bd2c2d6031b59846c96a726c3291a5aaed721165dccc5a9761e26b1e24b53cac5a8aa92d4e405665dc6eae2d42d636b316624448ccd36b996a142657e2034b13248c6ca58918da55461e23dd2c5a946488b580c6d661665a932955d83b9d48723695a6626684ae68e4b08cb0c7da28f124501969742463621a8311982a46666f4daf4206264ad0113a4caee4e2cc30cb59c9222d502a32125d94e5c9c452d7e51cff5a9722e4ff5da6642f5)
(br 97
(k 8 14 0x314588c529de228e421eaa71ea48d5ec59c9d44a8af62c7421b4953a44205462bd1f012024057e26614493a124066679adabd8a7b0f580901202f55f848d52f562a2c4c886ccd625a901968f712278a9d0a4cc7886f48bdc3c6321bd2386ac4478549dd292748f99c057a26227642a721e43e67017aa6c47962052d5e624aa144aabc90bd54e2fcb12bca714e8f8088f096a711e5494ef512a1cd124389d3c50a204f14051eaf62cac4d83da74204e24ca555e2948692285262628f5949e29953884d1c78891404d2315012e8674b532132af40cac3d5192327acb68e7fccd1ebb)
(k 8 15 0x1eebf2cc2662e2fdfebb3143dd663fd768522e1e2875390d4f44ce128b932ff5d83c612ff45d8aaf04a6a73321c869c4991ed364ac514b537a6b1b539fe45cada36871fe22c6b8ba5c7faec22d0ea71fe52cbb46e2eb30b3359165d8b32ecc6314b37fd5d0a18a6b18a3e9327b172434b90d6c531c5c1f50d3d9011ed8aff57ac43c5ee10da99bd623dc48886a75e258cccf65d8af2cc9b202b515e101579ed721d4910f7014780e3450cb0d588b13a88f80a1c588b11524e8c23f9c4ea23e020ea449ea4ea3d226f4dcce464e4991338dcc426e66f111b59846cce1c5393ac8c94a8e55491999bd36b1404bb8b859c04465e258933809ac4249931aedfebd)))
(br 141
(br 103
(br 66
(k 7 11 0x245665a9621274516b354488b932bb2d52b3125a9a92d4d493959172aa19c935acd52d5d8f14b424692ff1229895578a4e3ab92622c2b127c539272b9a8b18eb145a9622e44b94eb18e8bd166f11615aa042996a8b96653ac53e2ae8bcccb55dc3458859a6f450a64a97259937558b8972ccb17d8aad1493539274ed314748e931a9a7745276a9cb453a2e254539dce56b01)
(k 8 12 0xabc24fb0a949a9c20501a2880d5cb648acc4e922bb149424ee24533969012ec29e025b49ae47f8f124501378f14044aa8a917da12bd09f5489313749d850217b194891d4b4a2a569ba77612ae9b97a9da5a5d077a9a773980ad45557e17e81224695a889112c5122bf4993111d4dac4911364a96b015ea8c5a85896a5dcd5158c8bb0bb4997b314a83bcd42d5579aa4c25526bb0779a8952d5271d1fe1de6a2444a8eeb549d557205ad253e8e9dc959218e85ad8419eaf21aaa4d8a99))
(br 76
(k 6 11 0x13b53c64951552333558ae453bd49893522e5d94e49d55725548ecc4a72ed2a7aca42ecb18c955093aaac5727ac543fcee2669729c16253a4853d26b69f4284ad4e3bac5262b731485eac5)
(br 66
(k 8 12 0x1578696cf55a8a745d769f112224b94eaf41668909149ae57b290bb28851989e245c9cad502c52324f90e22e930658693b8ca1c86a7c8cca54e2ab1710e49a9c3b90e1537da2e9122ebb4b88724d4f335c87721c29a5ca712b53a4c3b94e29939ada7d8ab118a378fa3162e45d6613659c5d7648c9353853c8cff22e93043a3c932ed8a59a056a3fca08935ac345193e24d3648cff59a4426cff45d26b95e88d4645192e49d554510e21d264b9391f4aa94d3ec52cc4f9262931d91a9d6301)
(k 8 10 0x14f294543ab14bb404276a78084ed4e49c056a2033b5d8a72d41dcf55aa047aa76a962a7c7892294889245768a92324cff152489bc919267f8df3315248bec9c95248cff48ad602bd15e315260b34485abd503151665a8938bc048b952c54f826d03173fc45c875c845e72896288753abc8c91911721ccb555c8a721c772258a935888ba54b9048ae527294543790e59825c8799d5572b106b09b43ccc58ad6464cdfe0874dccc379ac938bc057aa3))))
(br 151
(k 8 14 0x21a62b3c4e99e5896c4f913314b5678b93144650e7d1f71729c3ea2f5758a144151914f0d1725f9eeb61474398a53ac5f69318a2459ef5098a2a86a132719e4bc4cf627445cde43ac4cf4d91d266a3ac5f6bd1623c57a538f117b155f8b1131232f167a2abf3e85e977412c4f12427888f5a9625e8f13ec78a3d77190bb4997b3144840b3c3c526bf1022332d24de224c9eaaa9f7f92d24d1ebb0ff23ec21768f988679773d78af52a1e290cb4538fa44d1767a14ad9764d90520a47aec9891f1d9d83ec850945656242cf155908bb8c8a78eccdf69309382a2a2aaf14c63a1627bc1522bd5c91d2262062e2629e90eb94dcff84a147d9768e894c164223b3b3ec5aaae476432b84a2a9362909274a7226cf14baa91e11e9fa087d17e5cd5643152125062a4dcaacacff90b15ea99)
(k 8 14 0x17a9518667a1e8bb14619fef548c31462ac55e2557a7ac4c61895314b38b9fe214f59188bb14a71dcf589a2c434a71054995e7ab15864244b5127ac359e878629ec1eb35538225e2c5a3b0c5e9eacf898b130d2d0c5405863dabc455014aaf4598876294ef591d6c8a8c515e5e9eb15918bd30cb1186c533e260bd35cf417a57cf4d7554345897a2259eb30f142878b0cb157b162f4b0589bc40562875e843495a9a5a6f13a0df0d58a02bd8b878a1aa722e774b422f0d5891780af48092353bd5863d4bd081428f15ec5d9e9b24e87a268689698ca3a4e2e255fe14745d4f3d1174a94f1526e93a2f01126579178693a49d1778b1586fb))))))))
(br 121
(br 128
(br 88
(br 92
(k 7 11 0x415227d0da3da129b0a0a9b1b23f5b3ea8c259fe315268b08b4db3c1962a4489d22c6d4d849d95468708516d0e22a7d3d8658b6871ed3a1332475b3d9f4fb518892047d9ed361123dbec428f67d49abc49ab226e2a2bcbd29890c1450c5448dfa85458532b63fca6852824ce9b15848a0a9a5363a8513b90c14ac8ada08932069a95c55f697)
(br 98
(k 7 10 0xa1434256cf81a0450a1c1ed2b1dd0750abc3b83b9752386843d6494d1d23329290ce43a52592a483982777fa8c1dc879f8871167798822f334e4ca95abc1c53953495a66cb32a1e2a932128e843c8c3ba4e364ec3ba4d23868989595262b2716acf408c129315425fe9f)
(br 101
(k 7 12 0x41d1d1131f20e194b544c5c0ee9b21c938b8938489310e8145ca44a491c75252470520e60d164e51483c94263273b90e91a0f059083ec9caf1fc878aa7448d0e4549ec8e2f0d18283a4613ec19393b8494b28f1f48c24d0e4fc9e2aff)
(br 86
(k 7 11 0x28c9b1450db259b8bb47c9322aa18b826e4aa1839fc415253c88d86d949ff255087922e61ca420576898f892a8d1b1e492c247f902897d95720ac133c82a52accfe1a7722e243593e882a04ff20b0d4489b1fe93a2cf245492a2aa12830d84a7c45915436124249ea82ff23686d65f697)
(br 80
(k 7 13 0x5b19f0d2727d30c84916205fa212949297f9dc426ca8986a144dc4f9372333d078e88948ccf86ad420690d643fce4ac87fa6c243d8ba83a469d9b85794643926698d9031fd3f05aceeb2cf48e1a4dd07136679744c5fb4748c45a4e5253c3d99e7729ea0a244593f5dc1dff25133ac88ba6d079c927038d65f684a5c95a1e3621d2345e1a5045051283ce5ff15)
(k 8 15 0x40c339831f2428aa3e47c97472068f9748fc8c5a8fa1fdf693103358c34963e174b24c51f32ca426eab9ae1224e2e25c877d8fa21d6a4948a88d92cc51f0eb5527244bec49941556b2919f436912b52b86721c5e92617aac927259ba473117a1e43c9f6b291927550ba1dc8749bec3ecb5496b31f32c6c8d9214263a23f394251b4a5fa424ca10e4bc6d171868bc7c2bd1f8b9968a2bcbd40c8bc7e2a0ee7d3ed2982a042ea461dc82a04bd9c8f210f231253b974b21dc91a5d529d0ca5a93e2f59e0a27507b0fecf3066e65414ee253374ed2324d03438fb2124edf75948d2e3051548e2f0d))))))
(br 94
(br 92
(k 8 12 0x49d1f3ec2bc35a8e72690cf049cc6ae20499a4e6f4d8da4648d2728f338a9ec2167a3f499c16724e4fd1ea8bc2491a562bc9799c569a8d27e2767a23684cdc91a2b33b0899bec45e671526f09a689724d150cf3ba2e4ba55fa3ec8d4148b9f75542c7444942246379ad2e45c849dc8f23eaba2e6f0913786f44a5d3626c8f55c47ccc7a885258f689579151ec4f64e84a2a379ea6b518939ec5494d3d45b57a2447dea9726651c552741)
(br 84
(k 8 13 0x3da4c474ff1dd26cf0fb1ee2a425ea97182224b63da7c19d2647d254744fa3b1b1830d1c88ecdc338ee4bc6ee21263d9124bc6c4492f0da08770ae9740a6c96a2a9991d19e358f7259b91748e1a455332972d7f8891eccf2129996b37113172127da5e36bf0ee4f92e25c9f9985066697868930899ca7dfecb29a7aa2a82a3a534a6bd6124550522a4999e33eab1d7d93b1ff4d51c0f65b99947710d6679a64a0f69b22a9322a82a268209ba09b5071412ba248eb3d6a8f)
(br 68
(k 7 11 0x8f11f411490af4726f4147a340df4747b0c3d9869d0d219c84a3d1a275373d88f6187f23c9711ec38a8671fe9ba828f11ec35a9312ca5ace4998fa46e134d2134111ec37aa843ed1a86926126fb22ea3a6cae2748f6191b434f6af049c5c12527571424796cf58d9178688bc8c7aa4a8aa0b594e892d647adf44ccf62dc8c19cc2939b92d4f53920b49099c5e2a2848f84d35fe9f)
(k 8 12 0x4149f2d441d8648d3e27d9648c4ddfb1f45d0d12f1b4dce45052d25abf5187fa5a954f9a43fd3e11a61a8c46cff84a7d2a4e44291b094db046189f186815a8ff16a61a062a30c4ce0f1521a4dc33e6f2724667c6e4a4351b8ad64d21dc4d9767f2661de8241d2a0f52b93eff3f87f0f599a5c7aa8cd27d28233d3eb521a455074797641d274e90d176ff67b0e722631712e25c8f2e8cf3d47ad35024753b2af4d09749e2b4149c6c5a825d274d7a9590ff4d92cdc496768e9072671520f25a6bfe12a1))))
(br 97
(k 8 13 0x2a62b472d7371128f23e8b92745e2a8112715e50c5e2aff15e495526093141cc1258a324e8faa4de2bca91077a921a6a4aa1305fe0ff1be0ea910723f4d54893a1a8f56a244391f5195ac13a8c512a62c35453d4176af3d60e67ce4519423d4c554d34fd28a33d8a7aab503291274dd9e2425053784a92ff50893c543b95f0733c3592a50a35520819faa12a58b3114293c544ac5a98b375095f0740c741525d958ff21caca520d645aa5297fc1e661fea925247ab64f05)
(k 8 13 0xb52b44baec22a4baee3686939425fea1081142ff4355e5f87725d1722b275da241feaf2fd124998aa93042d4bf2b4f234a1216a811e425d1540c243ba5612e7753cff5d84bc257e48c30c54398fec5569a5420ad9396c3a90293b2c568774d99632d266d1333b8c59ba4e7b15a9754c7425d2640865a5e3e274998b596c3445886ccd96979193b29ead8c115a97abccdfe17656a243fd8a24aff65aa4999fec193c14284ad3145c95a2b50a7a9ed658482ed4254c9441dea629463fc8124d4254c251a1f6ad2d494a125f83ba4c9f12a92a364fdfebb26e9d9f6bf34a84498b58f8bf46893a4c7dafcd2a9090cdcb54985ac8c50a3eff1573392e9346890a8425e6efb34ae63a0c560a8c1a43d93e899291f4b5f6ad17e1fe408ff34cb52762aa424d524693eb523e2d642126b593ae60acf))))
(br 132
(br 88
(br 92
(k 7 9 0x3da6ca38a39eeb6a320a62931434c544a4c498931275b51a1c4f50d53512594c5838959b4a3071498cb14d0f338aabc21c774db3c14d0a142674087b1dc869f65321aaaa922f67a6b7f856cd6852621ae570512f51c552697)
(br 134
(k 8 11 0x65204a524c2be2e43dec8b8bd2be0e2f52e5d19ead879929332af3b45c98ca4ca770774983ecf53e22e1fe0e4cd0e6107f838711950f3d0c1329dd36cb14a8b8a31969b8399e4f4cf22b174f88389f67d5483c94ee22e7721452a2a934bab452a628386515e3b92e43a14a59491d15b97a77591599bca59e45c25e8221c97a5cbc948ada0cce2aa1142529172847f9dd4628294a255e4f46520ca0a2445913172827f9dd3e28228e52ff4389f45c448ca8708b989dd26c5)
(k 8 12 0x16b1e55529432e2ec50cb9993b07f4daf68f250933ed5a243335089f62c74286aa294fb097aaa863a03fb2eaaad9ea0424c40b2e6228c9724d5a0da196424851540d5433caf25508aea84a921caf1129315e1b4a951931499958b290d62f5f624ca545662454cf9282ba7c9289b27c93aa9dc97568cf4c44b94a67d5467c945252e43c55421dcad94aaf11252a7c56cee9362c6cb2a522264a2769f2ec8b32c9327a8aa0a7d1554b996fb5688ea4e99c542b7374ce3a41e2b55067d254f41ca49216786b83d1eca94c954229221d4a20d52af15e45cfe438eea311227a6721cda3ba4c26715a492549d1d113419ea7d8aff)))
(br 103
(br 80
(k 8 13 0x8a9259ba3656d3b869210d244c9440834cce9315a6a947a84dd1b99a254d25e93a1a8d8419a49d9fdff659287f9734728f59083ccd277a9274ce9246e4b4d8aaf4176ff2e4a210f1b186ff25e61c354a49c9b8c37fc949bc6c86c557a18a596428aae44cd1556d86ff05b4f89f628b2d5cef1b4c92111b98a1a7aa249588da66631540cd4294d21063fa945ca6423d4a4cdfe69b28b94352725e95c1c52cdcc21fe8d9dc95c9d072b21fe7fadcdd8a20f4f24f498ac744ddfe3152623ac50fe51c942fe4a2fdea6d06d174af212ae938851b53953d653d89b95cadbfd87354c819d46c12e490aec51afc628bfaa8bf2a64aff1721728b3ba4d1a15a4290d61d545d8855f95a43587352c2aaa1a98c549097e0ae3bab586f54090d10e2ecce8d2431d18a486aa92a1a6908b33b0d4b29)
(k 8 12 0xbb11b98af43fc71929297a91b1eb2998afc2d63a1eb351557aca50226a8e8471ce535525afb90ab41fe598ea62c50a58684ce4a8aa0b315e887113212533123a4ee530d5f894a048ea0a94c855a1164793349c744c90382cc58aa9097a052623ab54c84697a4be0a8ea4d52204415267ac852e4749491a4165e81040a16523f5579aa0a46d155ecc41dd262352f7ac8536b911b989ea1133529497a6abd86882a249a94b0d3d57e27c869fe7aa8d8a10d96a6c46d27aaa7c25cd242a944d8851a54b294155a10a7aa5c9a9324be0a46a6d72c1))
(br 98
(k 8 16 0xa383a64828e6479154952d2671d54a942929ac6d3227cb90ff46e9245d967aa662b4111b28c82a52a92e53223cc32a54b310ff93a6e83855e6a8ed6c9aa83151359b8a399e5214933c549ac1dfec3469494d48d9722565246d292367b9acc42fe5222e9390f494c66b1508ebfd2a1fc3d5768f17e5ca1e6b074c84ccf6af27c8ba0e7f4351b06b93a0e8f0e647a1c4797e4f8feadcdc45e9207b4fd6e6f1d24e4ce6e10f338d95711e7f86d64578fe4352524b4f4c48a23cbf9b83fa347b22d0f2952a84839ea46cff106a95f849cf643ae494a6a3ee5a4548dcd692ff5184a542bb0693f906bf196875289ea6aa510f0d12721c739a88d21d4b1b1152350d4de82292a7ccd5b9abfd3ec1)
(br 93
(k 8 14 0x1212c22c2952264238a947a827a95a0bfce2112b0cf449d5b4940c5427a94c855a46dea9723a38899a8eaf32e424865216a8147c1c8da533124293a2e1032712a2d45b40d062a9883dabc8f838fd20a7ac852eb90992f60e27c7f25c4866b475292717b471354c97b070fe41e668da1aa53092522f1b135a4a4aff05b3d57a52c342434d4d4a6c95ff4744886c5c58d6b47c9c4792f33a4eb51257f8bd2961a5545297b0d8b9fc0b6358f6584d3274783d96d5e10d3fd7a46c1d173f8bd06b1ed4a5e9645ebd52f338a853e625b48493a0ef511a4353140b0c0b27b579073f90d4ba9652a11365081ee66971fe7f5e8571bc0fa3dc55294b8aabfcfea14c86710d8b90d2860e7f2620ff99c569232e7a4be1a9752893a2aa11431b0ee2854a113175ec353ec1)
(br 138
(br 63
(k 7 12 0x57d1d0745c4a9ea3d55b29057d05614a8659f67156bfc4091a117578a3a96a7a057f2913556bfd322532b21ab50f686afd4a41c1372f83a2f0d19683bfd7aa114209b5e94b52cbc5ec5e1a2b44c94a5ea85fec1)
(k 8 14 0x2f45fa84ad27c95abc4f8cb2e4a0abd321734113f315e87da4ec312b57a34534f547af4a38ffb1857ca5ea99509b4608d27a95b30433a2e93b0d4251d5ea314a2065eafcaf30d021968d94993a3d0da082051ebd264a550ad4608b530c9f45cb623449d3e4790e4ba645a916a550886d05297a89b12750a3c93a7c7a936975e8a515a52ca49a97ab96583da94811864687b4c94a21b35534408db2934a84205427d8ff1ea814788f9e8812f61b4157ccc28d7e3d4a0a555e2bc9756823d12815a88708f5e89756ccca32d5522664bd465aa04998bd51cc446d272b72f5196a0a965c9c57c5c870d638a5e67415c82b53f1716a2f495ad53f2711e5c92f27d6a6716a52a1c97a5651895ca45c97af599a5d4293))
(k 6 8 0x11298a64449ea86a62bf044a3d32ad015cdb311ea9712b1b52ea55fa844d5059890d20b314488dab6a33f52eb9))))))
(br 122
(k 8 12 0x20ec31871f4545797e4545693635943070ce56a25872914222a8695a812866633c246470541c48d431b0a7a554252683154c9331ac414a13d9054ba4c469422846ba0c54938ce455054b8972860ebb1121fe82a826b4bc7c4a43d9394d89b25d5b059996a09b1ad7e8d2d483833c1e52a14cb3e42b9099cbc9f678cf47cad61844c7c2ee1a7f9214c53b33172103311fe5cc8666cf08744899a1d3a1dd5ac38290f0bb8dcc450a3e2d707678ff46c61c1d772121e10eb98ad042e642989762e531628b98fc153213647d3e8913e4c9869d1154d90d50b3c225594f932bb20a4c9864363e1ff2712f1b5d99e13651c1c3fe66978ace57ac1)
(br 126
(br 96
(k 7 11 0xa56798a589e44153e2669f5e905315628908aa243ba545da8428cee43b16369911547d054cae44f84c941a4bfcb98a84cd1744a7ca51fe5ca65762548920aad2e59e20a892367fab50d58c846592a5c85c97f0332e6245cc38f8a330cb110e8ba961a17e9923ea36288b9fc8722e8b22a5d84aafd8a9930d4329)
(k 8 13 0x49532495121127727c975689950c6c1f51f5543b93e9925d5a28e9fc9542ff28222a5ad051226c4bab440e825aa26b30d079ac8ce49a2e26d961ac91c7d25103311170d4491f22e6793f33cee5649345d2f0d5688acc4518ee1dd0a52c34a3a2e29f17579473b95d4350f255088ba8ccf22eaf0932b8cb40a1c578ff5188b265267762ca410d99a053620a62a444998aa14c89e9aca147c1dd4657b148a88b62c356222a47e0a97082d262a359f62d44bc163e8906745e2a266a5c55054baec4b8811f68d4d96a23b55126b54cb3c4ccfb57a2e2350e2bc932852e3ee0ab19093523b05105999f68d0c2448978a84bbed9ebd14246d159789aa2acf26abb4688725c8d1265d98a7b828972eccf3163a990c528e2434749c14ee40c49b2d0e20a992765663efb4bac662b9))
(br 92
(k 8 12 0x454cf0b648a662bc77126870ce4b98a83915a4a1a8b588c112f1f4d497a3a3da0422507878439862b494cca425ca38a87725c4bc552611d37ccd3a24c9b3ec2f4a926d1a8eccd9e47c8fc9c26cbb3792626d0e2ecf70f0a324d7e4b816666cb24d0f154c8205467711551a1c9707d2661e9392e1f4452050f4350e9358cc457831a5e3e06b43afc358cb1ad3199a3e974e88aa3e694752f0ee7b22a948694be3e9749883abca4a6283a3e975d89b2668fa8c4587b998894ca4c51838ccc9949a1c3e9f61ed3249abc8f83895afb0d63ba6526975883ee3e9710d99a3e9b12b26c37ab6665a8977da4d9f21)
(k 8 11 0x67afc7da3e67c944d97e61a528f8bf67c3425c9f20ec34e897498971dd9ead03bccc4bc7e1a28eff20f0d658499454ed130d24a555321167725e92ff568578eea924c438eecb24a86996890a326d9e24cee1dc9924d2ead0774987fb0d5e2050ec594ac48f8b1658cf5f8e617afb09f5d97e9930d3a2c461aa6521535507f9dd871f12efb12e0eec38fca55a03ba6d626793f2773347d13210cb99ce422d6225b33678ad61ca61a22a27e4e9911221d530d19e4fa1b39146678cf45881afc774cca58ac1))))))
(br 103
(br 130
(br 96
(br 122
(k 7 9 0x212810754587b30d769d13a4cc9b23d769f2724cc2758b39489094090926d12a307b3790d8c87b9089f92837a3c478f74da061226c7ba743ba0e8f61ab4979194e4315172f3a89d2258642478a1a790ea894f895c2422a1b3921a5c88b4ec84d2a7)
(br 94
(k 6 10 0x424872670745c3f533448719ca1221e532508f44883bdd334ec64233335da730d147968435ef259f92345e7301)
(k 8 13 0x131404948a72b6724cc47cae132524a80840cae631725214e5145e7280c342a445d3e8198808199a7d12bb86883aa60213992a128f1294e536253335dc34849479c90d25e8141a66fb5688f07545aa426286a2c7b5da74428f14ccfb34a5c408772051a44cf69b5c83dab4a927c5192b4f96c549394253e26684d6c89a0283d2d466962cb4426567d854902975c88496c4bd2efb13a618774b88147aed5a23230e034b25e2951efb1e21ae4e0d28f61cad4e14aac9314097c54eae6f085528789bd621cd3ea70b94090a9713e588b9469022e481479dd371f1763154a2fc5f98a8b23d52212bb25284a3d5a2ec8b212ad11684b153e23d2f094cbeaa2d731a3a2c4865efb1194853a4bd7211e8730e5218a6d78cad4f03)))
(br 131
(k 8 11 0x9b56c8426e42772f41c5364855a4281226f94a6d7ab11333d8712143baa4434e2429eaa74588f07b99a75761ea42a9c96a2b171ea908914651e4861a1ec48af42451a8598ccd36b912d9392114e14ef545861af4f54dce4224692a51630d372d91881136b914e245868f95c045994a101a5acd461174dae4b10e2a73b84da56a712229656bf2c449501a5acc2032311b174dae50a2ec91acc23425a466948a9c1650d4d848c8d214ad4eb97a8b3061c06461c41fe73018ba6c3d837a45174dae57af1)
(br 126
(k 7 11 0x4a49b4495a62825d76ad315feb1053c0d1f448599768910344ac64a12353c0d1f62bc44b91353842a5c4296256d1346a9c1174748d1a24d0a9b8e84a51aa725e478f69b0ce3dac52225c4088142a6d7623e7da4d2112e4dac44791747cfb499174da055ab9)
(k 8 12 0x5994e5a89f12b539a4bd48c04538a5a456624576f109bb8a1226e624acf749e02a913111f26e1b215488fa52893150d1218693b19588bf17e89434f50933d516c5788914049b129589298084488934acc8fac5e34b928a93c4c32c4ada3211778cb51224ef17aacc3c49344829e46f17ab1454962203175ea6e72a31294245992b8f92f7d92f26c999ee1a7f840844cad272f94c85521d4811271d093909a44852e7d89789933939ec08f84a06c21f67b14e4acfb34a4c4acfb499368190cbd724a46921a93a5a90a2424e7e1a65aa90b33ecd29091748d21435121ed722567724c7da5669548b53ec4d85dd24d24fc5d03398083fe121371744c45d032b13a869ff253bd24172890ce8190844c850992c7c9093f55e5229d0914f2997c0d62ad))))
(br 120
(br 142
(k 8 13 0x43456cb18688fae48ca844a9724c57f0314221535555724e5334852afb4ccbc3ed6652946252a51033fe52848d2bb28d425887da9c7da847d8853b936b109b5084660757206f745d2abb1fe819f63ed2a2669dd947fca542bf4cc942157a52a0255d334a8819f69517e5396701488a75887d8b186ce4808ff92ca41a5462c50b095082ee067fa545d9625942164b295fa853225424d4e750819fe49d54ea4aa6445c9eaaa9ac26ae12680a9d17137aabed224350912eff99a15731b0bf4c89916638a94b18c85f94e59a44538594dac6023ec4caec277190d3558b9f646532bd1175e9173cacd2a1942aa994d899538b329d623eca780a14308b380a5572fd)
(br 148
(br 128
(k 7 10 0x3f483aec4260e7eacc5f986a309392a0e4958249436b1495518a324a83a36c55389ec6c629ea46d0b071eafd0b2448a31ff0750c95668d1174292a214f52554620ef550af429d07a2825a46a7428a72864a41c4bbf483a8d8ab1)
(k 8 13 0x5f966589331b09992c0c1747b0bd2ea6e66132bf2ccbd2c6370708fa8450c96124bcc1818458f5285373383a0c928bf17ea32c481a9dfa26681a2e0e0a1315824ce4b0940cfd061a2e670741d1c2c4b3928bd2cd2a41c24c678491b83c95420a358c248dc1d8a2ccbd28c5997b077ace42fd32494c1618c1182c353862c6c508c3529632526a0cf25508b10daa562b061221c45a8418a50ac496a70a15f84ca857a58a6c296067a98a2af172fcab99d42c383cac1fd3384a3626aaa8451b64aa112581a5481bd53222481a548da2e30d258195508b2584a85824f4f547c58897a548952c642cd124ac6c44859c652b177e881a2445d7a95132f511730e5607babc96364d44e4f6609335517f250831ed32f599a860ebb))
(br 127
(k 8 12 0x2fcb90a1929eabb18a49461c65062cc89045c95196093383a8576a50f546d4646ca1165359f6a55f848a657207ed25394091b41d1a9159862a9483a72a161854cc34cc644c92f1f1fa60c5c8b8a14bc6c1063dccd1b50c1d77351ea4643d60246576a1609197e91748c99aee0e464509664f51951ce44a88f50aed018daf48da3220e315473d172fd18a28d4325b2907122fd11b51b145192541d06a10f641acc5c90750aee6ab1)
(br 139
(k 8 12 0x10725ac10938ca1a62bf4839398693b4349dc04b9315fab10e224c8544869628c141d42142a55544ec9326ca15dc953248519495621833b29227cbe2cc7ea2e768580d340febb8388cc1e8a236a38683a92b192025c92b397e883a12a12e501a6af450860aed1241cfd5c907628bb03ad550d4d886a6d77332571f9782ed325198289182c51462f4629128160c344a8b247d0d52512fd4f84da044e97e2654e7d1823ed328914a4092b2944accebb4c8a34ea84c5618b913ec50c5609fb3b09f435124e43393f09629728518251a1a59972bd1074c946a11769d9f61729b7ec7d6335)
(k 7 12 0x4c51917af54ccbc29b2b4e632c146c538894652b5293219d1b58c94928a510ab12f6370d11b465222f67246c5ec653efd053b0cd62ccc32c5164d8a1204751869912550ac44d986bd9c850b0c5c96661cd492a06b106f30d36bd4887aa4ac395c1c4f9862144e54e4293962bf44e6ca9dc956301)))))
(br 128
(br 142
(br 141
(k 8 13 0x1e50907f9dd2a488c516aad49aa44d8fb29cb5478ad2d454a42a749ae45a88524cb5126c55383dc0c8559853ca509508bf11eb354849bf44ddf6848931dd6a8f1234d92e2bb2353a15728d16a2ce524a45a8f7095088f0934da1572136a3045929f65aa3d52bd0bf5195a45cfb5995952459cfc59ced4e45cfb14647a9c7f83bab527095084b8a749ab49ba7ea30de539f684a3d5212e9bbec4790a2a52149a9d72692aa7d8f25147b508aca46a717a2ea469b0a750a8d1a53d3b1eca32b52212e59bfd0ab1)
(k 7 11 0x6913b8cc9c4651f034244664e0d28ca3e0611e23df7371260d29347cee12a10f651895936bd2127b9457da566947aa4284fe4292251ac49da6e2771913f8caf45395a694785694f039493b58849cdd031372322eab846a9d57338f626c7daf4694781dd4e6717a8f49ced72fd050a0696a2c9b918a1142428bb29136b9246284a92ea3e5707))
(br 148
(br 88
(k 7 11 0x11b2368494ec122ea681dd1f6095aa78d9032860f4512e15b1b5187ea5ca3848a1459073f45546b12e3686dac2ce367ec8d4e85182838234852ea9e364ed3986853846cef3b4b9e5fac50a35985ea3e654d88d0cac128c32a154e46c5d91653a148da8d422446d4343fa1a1370936a855b25)
(k 8 14 0x1073f4ad0fd142ad22856d14fd34c5c839467e95a1fa9b28ca12b50a09b28e5a50ab5eb0914623e9511e49b148f8a350bd55ac31525194228ca1b2889285ea237558b8a303d99536a9036914694791b5190346cf6a19284892aa320e6092b246f740e4aa161af462840cf75da84a928e4a1532518aa722e45d6645d4218a59a44b924c5ecdb2353a148b94e4957a5149521433c957e2858aa38d8428f55ca6c24b0359aa4849094290940ca2c6e4aa10da8d92342a9c90a5a21253a8492af636a383846d22bf23661a9c929ea4aacc3d536237453d54eb97e90945d1f1034a90324a6b5faa43292a62a8c8498645c7fb0e8a1ee8dc8c4fe36ff92a85828d))
(br 94
(k 7 11 0x525471b1464dc1cfd16246d6646d3e41d3611a9b1369f478435629b46d472511a58966479464e4fd08f93c6d3eb509b83883a6d4609bc953941d426b20e9b47b0c52c1c6922c469aac6d461154dc6d824942264b374e5fa41cfd0a37ecdc7eae4ab9fa2849b51c6e9b170fb5090945d4612e3ed1e51a858210951d2cbb83823c9392d5c911391537147ad4a9949b290927269a6a8e36ff)
(k 8 13 0x4ec136779d94550c6d0d14e4dae48d91b9d9bc6191f4da76276a726d734713e4d84ad16a11429b8384d98b3b7e89f1429b5691f46d46810aaa6e3626c45b1422d4e629a426e36c10ee2d86d9289f25d8aad9d84dbf4a38f85c99d2512e454b5515031b08915533a0636a31724089b958a326e370750d642e5fa13b7eae4ce47c7ea050d51903838a72d49ca928505b29e6b53c0c5690a5196aa18dc8c1434b51982284a392893a14a18382154243acc21d0a4e542a325e36ff))))
(br 132
(br 142
(br 80
(k 8 13 0xc52ae3fac424c8f6296a69232a30a52c55a03fa42a556d86520fe3d927615c83093762d25190b5315263ec8b26d4b614787da524d55958ab61b2f0a3588499a4b128e1a4cc978ce3dcec5686d2147f978cf2b948fb7f8991a43ded299984568a995b1415236a4ca59d95751d3795ca51f250a7cbd475d9291164dae44d4ba1b47f2d54a8f95c1c468373d937478b11ed364dc4c9367b25937554264f64292e6a23435a148f5289727255e928f7f8314d24c9e43152e7b176948b5629dd271b)
(k 7 12 0x2fcb516aad16a236ff2cb144b90d3fd162b499946c5498c52d51ea911e498ff24d1a454c52d532b90499c58a24d5a1f6b52527f8770b53ba4e36c54c8629fa8d2aa5a89362a6573210b326e367fa3228c42a9c518e29b8689f26c972952946c4bbfc1dd364b90b0d5689dca44b94683c34ff14e5193e0a6774bc6d8a05b1ac4b4288545a9c314ee5e8fd42a5c45555a38bd9aa6d72b1))
(br 148
(br 86
(k 7 12 0x1ea6287b46cc3aaa6423cd242b041dc3d9fe6a1de4224c9b3689323c99a4236a0c2ec9ba986d4850d979fd4aa125a50861cf50d5293d1830d2866a176a5cb44e54752d2b4dec2a18a88da0e9b182509a446d07328a1429ec4860e9cb0eaa0f741d372d20f5508a28d86a17aa042ce7681a3e0da409673b10290c7eaa147351579aa435526a26cdb25272aac3542b1)
(k 8 13 0x62b04929555c87e9e58ab113b7a8fe2248dc1cf551a842fd421255e94aa9478a53d4c523697ae445d7225d7a22d864bd7ea14c8b12842e443af4abb0d428f121628b15c85b21d3555424cb623d0f2518624d7af550a642c4a56288d5c93550b04cf2b0a52fcbd988a77a897c858a4bc5552b83b0c3d88151acc8a9ea928126f54c9fca39c87f1074e5ea92a3e56bd5082167a869394ae4a891352f64a4e55551892cac9986795d560ea111697939519fac5588a514653a245188529ca3589034ac22e6e6952b1445495a8f255e834cad4aa160a0c9098217a29566895884bd824bd0a41cfd10ac146a6c42ac4429ea995c8c124b2f0bd115824950d978a3c4d2b839fcaa883d55259a824cef255ea1a17b077accc554f54c8a560c8542bb))
(br 127
(k 8 11 0x11ead20e3057622a44d4cc356a845c8831122062abb5083ed265dd4c999f6c307dc84a19289340ca18a9ed5a990c52e49698a40d86ad4c8b90fb61a42ad408bb096a3d02ad608b520e8309330c369ed3240ab49c89992a36106adcce0ebb50cd45c98213b1471b33ce42668383a4a609254d419c7f92d351ebb50af44f47ea0c4b942bb17224b0750ce6ca28d3918a28d426720e7ea0c5c91b0ff0750aec5d8774b94620c338fa7b50ab66ab1)
(k 8 11 0x12f5691531582136a14f60e7e92f095a965b071625698afd9b85dac455562ad8684ac26d033950c5460cf63759060aed12508bb11f58a6d5a11250a7c2c53626ca560ab66e2ec9ea24aaab4306aaa18d81dc933a8bb24d6a3062a990ea569768aac5734d262589426088925ea116260942ad408ad15a5d82d9557eaaead9dac427d360a1aaccd762ec1ce72aba7e76c1868ad3144498a5555ab111a216aac125e60a8636304ad2f498a4250a647e9212853260a3422cce214a15d84baec9b56ac57335))))
(br 126
(k 8 13 0xad3153244c6d0d0995a5555698aff1032f6468e855eb33b48e1a7fc64435472ed122767914653d1c4890a46d3b3cc758a2cd0d18a5989729e1b3b10d53c0c61a331f56ca490824d6b214c57625e5a8b54089ea44bb46c866a2457a123550bb9e9038aaaa8d08548cc51958853ac43d50745d3622e8fa354e48c4298b179ca447aa4245c436668ba6d0229c9b58ab44c507436668b88ba6d1a2b4855891f4548525490bd532bb948b0a329122a1f69b5e915214b50de3b8c2953153331115469152aa9507749ad4c54cc8429e065e8a725d8a17b3142ac63ab908b27c86a9e062e5ea1f662cec5cc7e2e173352c5fe1870317244cd4b12f44491b4ca7e62206953d4a52c45d94645d3e45d36bd8c89522e53ae453b145e94b19103628b1296328310d9da068fab4232bd4a91f2648d5c91f56aee52c1)
(k 7 12 0x12f29aff1535d8a361a5f291153dd33619395191525f29272ff4caf44866a07b89a66522644e54248844d328156ca44cc865e26407b4e6669b4884ca6d5a1429b958a12421b47f2667b50a65772983ae428e320a151ce4bb7f92b27d39173132562e6730728e30e429c91948576ff061c1c61bfe42819a89f12f27cc38ca72a113e9b0975d85d986a19cbfd7ac1))))))
(br 97
(br 130
(br 96
(k 8 13 0x7b97719404f50a97ba0e3d45ec045943a745d9ee2c8bb988bb3ddea48e02f11074e9122346f5d848e72bd80a3c4050e4051f8b858cccbb8387b41cb1a732f7bc3498a321744ea53251293289125e834e91f191234e91f0125f0d8f91911f4a64a0c699176628925f0d819094848f93991bdc2ed1226486a25e21acbb4792b2ec9f2a53b3311e548a94ec05eaa7054a7666818f740c7bbd4b22ec22469539eef540e1a7d8770aba96a2cbce64d5594ea9c95a7c4a61a4ea6c7d936a38f8bb14593bed2323e19d7680bfc3d66694a3e3d4775dcd4a514e3d9f61b4ff273355d9a51ead)
(br 120
(k 8 13 0xb12470129c48d6244b14225ee2261a1234ca9dea24cf562cbc5d8895384fa25295284d95744a45292470151848deaa712b2ed13290f62ed125289b91bdd33250ee24d4e7b824eb7273dcf60bbab9dca725ef72027b889ccd1e62d3495a26939131eb211270d97d6d1214f334a4f7529171014a65616536a724a1ee92f791ab4989494a55a2629192152a449cac58afd0f5538adab4f6294b110a7a9eead458f5086a14f5538bd5887aa9d5b330f52f646f717a91c053656c5694b330894a501a4901579211326d7aa9e564a480cac4d94e3bccd7707)
(k 8 13 0x5698b410c552c853119452a2a314e214ac5206499eaa798a3c45490aed5a494ada2b4962bfc4853a4a427e42ff62886a9c869217fb154629c8689394893315ff4123e2668fc9c91a9e1a4cd1f7f877246a714f2f94c855a17af70a74ae5226d6b0569bdea57a74ff99c860ea913a0719997b0786851c354e25e9ca0f0d1461ddfa83bfd8a4e49ca0f1927422c999ed073bbfc3394e3fcee29c7749ca55ab107da9d124cc54e4e8bcc52324e26c898b8a73148f91ce5462a499a25230ff23cfb4351223cb12a62a23e4739569214b4adce49485d4e85ea251f2b1465687b0875ea6c5e9747a89b5e9bd3a524bd2925ea251e0f645afcaf1128f7fcce0f01)))
(br 127
(br 128
(k 7 10 0x94a347daf4a6a462f54d7d88945450c8ca6bee72a314d48e5245491c9562ad0775188b5694258851a541dd193d54249d7624b3749df68f5eb042bd1e0a12be53333d8102ad28667292c5161ec94a3d7707)
(br 120
(k 7 11 0x41ca123aad13a448bf2b6935088124c819077a95b49a2d5b291061ec8310641d253dca55e083ca69281a2c49bed5ab10978a57e894c4d8347338893f4c18b9294ce0e252133391eb29a39299799d1725257c1d5abb08990a1221289ab4bb94856d3456bec52a2ebb929297e82675551e527b2ee0ec5)
(k 8 13 0xcf150cebb176bd099143390c52864245ab652a91325e88f2f576c1083c55295d893265194a4948838c907265194a4eea10ee296a31de52c5588b108f8ca52bb60bf423cfb56892ab5425d85dcd4485294be6aad24a15afb8f892a841028f93a2ead5dd35122c494932c522c3163a47d5afb2ec5d899908891f6c52ed4258c942ee2efd528bd2322ed4262849d7694a864a9922e33a8c5843d9f737409410999ee6f291f63ed265dd354224d62ad8a8a10ad3db1456ac44189497aa147aee0e27c8a88b94962ad13347aed8309)))
(br 142
(br 120
(k 7 10 0x58c650d1fb013dc405fa3dd32bf0b1264da06d4cc948cbf54aa70a717e36836a9d4a999790114b2912358a8c7b85fccd4a2fd0336a664a132bb1478cac44c6068bca499a8e8ba47017ea84265298190d40c89a0624d47404f77dd34f6434a1142999183ee8ebb20653ac428a40cbdf6f711e2ecf750ca54aad)
(k 8 14 0x538992f5268f17a2f52629cf75354b2904994a40a8495902c594ac43ed5a2b562494bb26eb15087d91e4858a9910d56ac431529568c55f94e29cc547a8423d324a5422bd0d0a156ca563250c558862a3d2950bf54a31497a844bd0240d624bd42ad8a8a71628b26cbb11f2f09923d4e58890a6f29508a714214aa194a2c8f62cae0f092629183dea7311ef332d6ab91522a8fa3cad1711f237e88b102bb26c2bcad1623a8a14699c8fa38a92848f2e8ad1dc314e256abc4a50950a3d032b11e5086b1ed5e5ec8e0f01))
(br 120
(k 8 11 0x296aef74047bcbc9298a4e61a2472580892c05f6a308124d6213325918f74a494c954aad1012857a4cd2912b94b154afd07721abd5da5221abd7ba022c4a5568a516252d254e0779aaec7b976990594d53a135469dd76bd29542c10bf29e662c4a70774895b330a2a05425ec053614557aaf4717a458ad26cee43ccc58933528af0b236d5c99d265218b294ce6aa795880a8f2b26a6295a515352953733132528a526542a70a1315634054795abd7707)
(k 8 14 0xa35e8a5a9a6752ca4a912341e1a29695b1491a56a194ac4459f60a69f5d8949fc9f568bb50850ca49d4d90d1432953b045184554262a64ad979fa11f8aa24a717a8f9769509b8fab4a1608b1838a314b51ce495cbc4d8c595c1e6e3f5073048393560cc44c946839079893160a543f6563045dc1eaaa11fa4acbb83b148a8b12854a2ab212c4a1838458a38f9435560ab65222aa313e142a556cbcfd12fa5976c1058d5536555770786c248aa52928589025e99e9a4c6ae26d230b12f62a1625ec564a2f52917a9d1128aa069b4b2822c4bd928b122481a6bed462b228d02b1040a6d7b237e83ba848f9d40ee9b8fac44f90e2b29f28d2a48c4ed65294daf58213a40a845dabc4ad230877ea054215b2b57ca4205294daf60f01)))))
(br 127
(br 88
(br 128
(k 8 13 0x48c94a0a2bcbd8a9434b20afb2ca2ec45a5c93a2eb3a2a2a4848b2ec9995b93c34b30eefb82ab48a9669188ad1c5ecfdf605095c7b9dacc2ce2ebb2769f56c941ec8b4b9464f87b28c3da7d8a1059cbec2ae9721ca621cf73b59b0448c97aa825cd73d428bd8a84fd0ea327c1ec6b328ee4752929a5d8a51443a8d424fcc11f61156547462ca4da972768ba7d5a45c35851af4a2a14de971461ad0a8759c6c12e51a84b335859a149496543a85161668512543892a2e52a1062ca612af3d899a844a6122862e9713394a0a7b5dc1c9c9394a6964e63e21ca0a7c51c8ad050efb9388ea8222b418ba7c2dab6244d68722a938d88fd142d47d3ee430522e15c83938fe284911fd0eb305a6cb2512593a43054fb06760f6af27293a7c4a67a2d4919c91b4348dc9515a0a1e46cb)
(br 120
(br 86
(k 7 11 0x28494a0a83a2eb302ce4b291ed42bb26e3392383b2c52a4c3d93f499dc22d0a117295087da145dc7cde252a13d84165f5b2328f9217ea5f3b27e266b71b3ed269715b4990916592a133b2644869292c14f640ca14591942484cec990678fc15969f)
(k 8 12 0x8510a97252870fd4f9f44b887489764f422e5b8fc953e890a324e5221cc148d073e87dcd4424fbb2894a14fd176999acf4489762cd472471f4fc9512cb252212cb41e6a4754512f32d07a3a53358c88ca3b1b32c3ba32fd1062647b5dc1eaa27c1969f91c7c176999fa0f4710724d0641cce1663dc1d772992a8428cea4250a4e5fa46ccb1d44b96625cb35ea163a28e8f99c519961f6972cd0a9120e519d44b9127e99683aee6a4bc2ce728fbf4cb2665dc1e0ab903bb0507518fb494fd32d063f4b323e499073ba8c49b2d2232d053f432ed3250cb82a4b4927a92c253ec5))
(br 132
(k 8 14 0x56eaa8fa5c51c550712e8a86b8391b8ea84c50939cb2c838438ef3941d4618246e0ea325d8a26443a8d9621c7da3697599d43149cd2c4394792a72fb5189db14b37e955272aad2e0e41c43c549365a0c5c94265a2e32c99a860e284cb41d5e21ac10e242bf483859a15fab920e465557ea852ebb1821ecfa23685304a34493d08759c648a9f49e88bcf5664953d8fa259612546e2a990eefd14f4662acb5083f512c108ed253d979fa4164a7b0429333daac6c24b15a79414d52544941475559eb2d8a9f1428b845e924ceaaa18390745c252579da2ea1598cb518cb2952625260a8cee177491673b0a71f1660cea14595c3b89924329509ec4a4f65d8abbf52f9d92f7d8778da4d2e1426714caba06285034c94940e0a49d2520b219d9ec1d8a659c6c9aa3a828991673b45e7a2948bacca0b063e4dd178ab2d3ead)
(br 126
(k 8 15 0x19612648b2c4553e4b9a422d3e4b9655a20f2520f151f483ad54224a5ace4750cba3a1c9ea733b2662735f5a64a10e9da2f699ecd41dc97288819dd264f676284c524a9eb2d0e1973d8bd0428f3b4ce4b054490324d1f115a0907aaa848f8774b8609414496c509ed3ec54c88b9328d2844ca2f150998eb149d92683c1573210bb2cc5d9268f9673d435120d648e3e6720a9112647d3d4352ebb5c89299c92d1c92c742776992a0ebb508cb20e25cef1d6290d28450996a32cc4589dacd1f378a13da5c32d8a26461508971de1a9356ca42770d47d2e51d1f4f8b54748ad044c8c329508508bd2ba1c8b97a50a5d662bc9b8a1a39238ba7c35a8e4993d4a42f543472ba1d96475294542ce722f6aa4e447d2e59a44bbaec157319)
(k 8 12 0x4fcce7665ab44489ca8c4cb2d075c8a3304cb12665a658a12e4353a599ec81a764beb665a4d5b291825c95a2bc869669f1064f8ce49a1d962b451b2e528f82ce8ecb8189ca8cc141cad1553ed0ecb8ac6446582839339289714b3ee72a30f657977075c8991f64cc944b93ec141d8a23e972068b206bb0fb4b8973ba067b04968f3b40cf69f2b656d1625d767da4d5a1dc5dabc48d465d9bc2069da0e8e8722a2967693112458fa47d328b93b92a7d9721)))))
(br 94
(br 128
(k 8 12 0xb31ac2264ebb16644bec91a2a4693e4fdf6a311209135a5d7227c369229721d660f5509b45093e890b593949abacc2cd4d4ce124754d7da5d1e48c4f549939558bc54498d6970d6b351c6c5984ba84af2cca98a6a548da58a12134b31a8cd62cca11428f5dc1c2126b3ed420634b91ea15d847c6cfb5184b90947cec4252e43c6c4492efb598b325a4961256d338d96c12a5323e7699aed3ec11223f8873089321e2e245f61252d4ae8f0b52ba2a935491707f9cc5429b099d9659cc9423b191fe5a9cad5420fe49cf5471230ff0745e72306528d08bd2d239c9a54648c60a4e8da472524e8aa731714225a9da15824ec92a5b4d44c253ecb)
(k 8 12 0x115112bb06b8f865a7ca38a84ca3c971054ca7d76f5132509053f5221fa86aed832911f2ed22176b509f25d769912626576fd5089d1328aa7c4c92e45c50912994faed83191723f465ce5124548949976092b2d3e8911d49ca428c3fb2e7224e3a0fecb4fc544c99608d8ad2e0e264cb4f8fd4b89741d1ebb50875065c7d129f052cc7075091e284b34b89528442c644c869a4a66894faed83090a147e367d99641c5ca642860e3d67246e3b331825b1eacb23a8cbed3a23ccb132f512e60a0e951094a4ca3ec9f25d298c9190974cca5ea20c6383a8576f1))
(br 120
(k 8 12 0x494b34492a5087b56ca43ee3250912608fb3f51b5982ba2eb324d5b1f1f68f849a3a718c96615f074489942459ca44c9073066a8fa53194a9494648c9199ab048494b1093fccd3530c1c8385fc76f20f73544a64464bf4c94f25cbf6087b2360f2950892abcb325a92a5e8ea84978af929194265afb1f64851d42543330ce4bc7c4954223e93166af0da90a84c32956aec25a90de428e7b4f9772544822ebb60a372d41490a2efd1470f69f2ed1208351d1d7e1ecbb56c96921ec830bf41cf7470f6ad0de46aee520bb55d8283cb428583351762b49f2eed2266bb83c9612c5)
(br 132
(k 8 14 0xad2a425afb56b048384cd4c611668b3ed5aa10b32bcbf418af32d1f031c7e9a0ff15a0a52a1568cb28465c7d3e890894c96a6597e32c659c5215688eb2cbf252ad50a4c7d9963f4cba08fd2b4cb908518fb46d2665c747d9fa8d997412063ed1b49997214c865a0e1327b5fc749f22e5253256d3b2431b3eccb9a93b3ed1b32e8228eaa9eccb94ab54225cbf14247ab415b9da84f621d969f60b149993d43456a1b6140840ab49524e8ba2497a367e9c6824952f25e6712f33c9ca4a3e65a371725e31636971964cd4b57c1e422fd19135524fe90ab41ee669092133c948c91f24a8cceccefd2325f894c855b270ce65a37172524c9218d9297ea5c48490cd69620c46aca6312da6a527b99c1d4218a4a87b50a7c2155a62893a527b50a5c47d5a1a58a509fd82bb)
(k 7 12 0x4eafc4353a44b2cad09941d253da367d88ba7d96c52ecfd04fb2e3e8a9767e91f4a42fe528fa4ca089918652bb50c644648cafd3a2b49f15b296286295a4a9432946576284cb252c51322b465a54c510745cfe4ba8652252a18caedfac1)))))
(br 94
(br 139
(br 128
(br 101
(k 7 11 0x29ea31225c9624490d60a6c2a48a2e69a1fa8959a5ca0905496621131b2e69a25e32931422b849e4aa18c83f54257609592747eae43064b294688ca843f63694a2445672a6ae68224a4ce2aa1266a33485a89d435829b0c145666a311b33a4d62871124c4ee22460a4a1f4898ad6421e672324e36214a92448aa46693061a9f)
(k 8 14 0x5dacc21c6f59dac1be532324c46d331fd294d83c696244b58d9ac5a8f13f90a9b43c1c22a598789fe0f394648da1a894d8af1377da369dacc1636b0b1acc1cfe9b43926237232364f89737acc3586f599370742849abc9f091a2a59589129b0935785651f46c55554dae4455234f926a11629c889a08894b92a137394ecb15050e25478c64894facccefd22a839fa91841c40972fd99d4cde23441672929fa8aac4469394945cbf5626f0b95891549459bf440c1ea66ba58933f5f61dc9b0b54d8b929a1c1629b43ccc25d3693a9e6b12a938da8c1f65da36975987f24a57089aca528d11b4a64a8a9311e33982ac5362cc4e9592b89d2251a0cb2545486c15629b4388d96cbb0f146cbbaca545d8539da36b32368291baca6d3ec1))
(br 120
(k 7 13 0x50966c141c41d423f5075cac44c5466089ca8cc18686b26e0e1aca32849184350e752460e60a6d6212a4da64232869bd36c141d773309312abb28c98a6e5e23250966bb10d5d8b14fa6d824e4509734916249c65fb1f166257073f493508934aca426b191365dc3582f7)
(k 8 12 0x5988727d96b12625888aa8e5e4560e095c55334393343d273165ae416654c9d5d90e32d3e899884fa76321124e5373313e9cbde1ac1142284b94356207bd051294a84a29422530713f2386882a1c935cac6322cca14345989f4489f5d90d58c6582fd12a3f51b23e59b2d1246ca30972cdee8a91549b2d720b995a6426d3243d964fa249594612b0f4563643c9f65a4c8daee6228c5d9eecb23e4c89f65a2449ca48d90746e6251895a1c9f65c55424653122b0d09f42946b311b4c946a103acd44d4ce3a9bd363f51b49ae44986713149cad0e0b39ea2b1b4353ecb588cb26c87a8eb311b14b0d4daec958b3435ee32c9b58a1c143158d82ed2a215133586a7d8309)))
(br 79
(k 7 13 0x22465a746593ab116309048c4cd1d97312661ee6f51e1242436a648fa666f988338da9923e999ee939be328f448bb2668f9ee8913365a75ea06f9ccce1ac10549128f928a389b91c958249444d8448e4a9d246609530d65c043dc9ccce1a3dc4ca75ea30491ce602f1)
(br 73
(k 7 10 0x14754c051f252324c4b14483d88719e2b475cbf449d0f809e25287ecac43ccc58c9d0f9890110e33ae62a1e280a5c589e216b3925e035b133a3aae55e1f319db2c38922177318492943443b2d622670d3d5e24fc4dcc426657150f69593625d317da45732f)
(k 8 12 0x6b0b1404d6a32fc6096280acc60a02588fd4b93325299ac49688f2c66701838fd03eac667074bd257ba6c19d621629b41c99a5e02cb025d72b13dd321ee4bce45889b2bc8f80c1e6609d15e8f83c044dbde4a19c891827893348a74338b94bac421b1d4d89159bdc4e966bb979ec48d9683a5e21ec19284bd0748ae44e61a8c996c13c6664648cb041332b97ae62a14acb033cbd7223d0d609e29b1e248acdee4650d1ee1028319e5e13b254668e21b0f1e26791a6c3c4fa28ccecb25e3e891bf44dcbd0733ae56221e892c492966c124ecb058a6d461625ace5960a7a8eb154d3665cce0e1829b28c9d2a44d996b192c8e0287))))
(br 73
(k 8 14 0x1ec628672444baed732f2b60899cc3444bc58a4bd72172917da8c7888fa56f162812ec5979552428a912c533cac94a1225c8990c7c8f9f63e88fa5c8a47c7d90c6495a3e8189b29e5e1dca70ce893de77315cbf419e5653c3ecf633a6c7dc9e8e17278cacfb26e2e1ee53a94972b68f8f16299c43d573b92e21b257b90d25c92a7e4e7b9d8f118a8fa1b5749c8ac5cf72124ea1a24aa4c248978a7c8fa1a7da5c435ee257214352f2912124f5b868890fa38a2d7278a9e5ead13ba3a4e1733122a98cbc98cedee8b93b1e34727633c9c4ea1b174f93b0c53ee8f2745c1f687d1c92bde762333b0b98c9e34793862ae62f4d10f3de760b990cac949335cc3e8e0fa4e973479389997e2f313b862cac7b886a62f74565ea3a0c4c6564553b938678bc050ecb)
(br 79
(k 8 14 0x60a25254650131426e3e819019dab447e4284a4a1f66262a324cd3b2771748e02cb07e82dc7d828998a328089db058a16662a3f0913b9ca4b015681dd8b31464495153e8678f98b0913993c0597530a38ca02246a3a2f1922e91c059616451d1fb0c849c8f3011174ecde4bccb28e471956a7456d3b9c897c84ad9ef1913badce55a47d0348501262a0a42a92064ec52c5eaf1926615b939ee6f22e819dce58221c4e491c6667272671765c341829b8f88fa767e99c7b28d6648cb33e89cb061a272c18089dce49cbf49aa8249612226819cb058a26509113a3a473925697a4749102868814367628f1345d2b27299c8e92850b3305232dc7c939257b949a3c0d5a18b2b47c8f9014247940c9c1fa8962a028ea4a8fd1c4e549999392674927325a390193c8d96f1)
(br 67
(k 8 13 0x1367da8cc13f44dc1d2f48c19cca3e923809011f6655992f3f445c1d7285107359f63152b91abc7e8f62cca3a6e5f0309b2cc812965e434464b280a1a9b0a7328653c68e80accc56084a58a8110f98862a249795a32b97ecec9da468b87d1ef3b08199c5c94a6662c8e722e45ccc4999ee7d3165620c7519c26e62811063ea748391248d8af122e28cf1464ea26cceb9a3826c9da389b2cd4d41d031721a48539409170b3335c883ccde23c50d4d8592e47d4ec8e02cb)
(k 8 16 0xfd8f90ab92ec7d87dab63e9dacc1acfb519dc2ed5a6285da057241c5dab6920f75c98afd18ac10f152a02ad9d8ad232fd8fa5c9d91f7891f1217eced72a721a6285dc1d72af080d2d2354d4657b2c47c7e95b3b4b881d2c5cced4e18256cbc5c99ca341c9794633a0e4d0cf034d85ca1a9b29e999664a44a4b9a3ccd3707658809ac2cd728b3ec5c95abb26c4cd4b3ed464c81f4f748d0d99a6cbb5690122cfb2ed0b4908cae5fa137231e2869ee80a5ca3acd5a202f12724c45d937397b8599373980c35833b2761ad2e2b4fd59946166ad5d8992b4405e24061ac11e2fd4dc7c4daa626d721ee9b86b2e2e6f1664289b81892a67073dd962b456a152e4ed03092a67074db2cae9329724a4c90728e673eabe467b))))))))))
(br 98
(br 124
(br 122
(br 96
(br 103
(k 6 10 0x44c9ecac7988b9985d274559f43e8f34ea1e571526a4bd0944eba18f3912b1e7375ac449b8ab28c51956b53ec569a20aa72aca39e899a769f86c9c2667a27c43cad3b21)
(br 85
(k 7 11 0x4e6470f26e4247d9a84c96a9d2267d9cc6c4469aa2882aee6a41440c347d9cc9c27cbb4ec845764e28cacce63612e4c9f49d90c045364e4ac51cdd394e93743d2b4e493bcc3ce4e44c25a1e574d3ec544f9e629c7d87853c3c5486b07f43d4a873ec26562a443e6e7d909052732316bb78793ebce4f3d)
(k 8 13 0xbb53ae51b13446d467d1465fa0a2fca32ee6a29cbf2ee7a9d113a39214ad0f91893a669098e65d1c54d379e93a8d93365cac9d9168dc3d0e2edfe4550d0878693aaecd45f90f2671549d4e22a93dbd0d4dccb43cf5e6a5105939358d9132b6958bf9bc3c959fe9bc5412f42a9c8aa64b52ec6e9a1034513b3ce1e8a8a584cde7a3fc454f345cdd1b10f9aa2224ef310e29de7458adf44e53d1773587899146422645f90ea78dda446d139c8739086917e7324679916878aad449e7a9ca43054e88ac8c43d052d6772726a5294e29a815ac6c57e261a4a92954627327828f346ccb1e6511fe4094aa943cce1a9f)))
(br 132
(k 8 13 0x8acbc27e5e838558da4694b3d79c9c8691b1b156979962f4c322695aae0e27c95a4eab7992b14b95a27074bc468ab24d0af35c844d57070a72d4a32ae4ef30fe5196b2f4cd042a5e64f61e41d2f0bb4c94a5493d55bce4e52cbf043d6de72f8dcc41866787155cf60e43c9f27aa565861957072bb2f46d3321226146bd4351317b2b9792f0a54392f49af45190a4caac97a7e36126879770d12b2ecba4a53251c46d0e939caf60e46c98c9c31e5e5197e8d25698861a8e72bd2729a824e832f8a852cbe530d79a8412f4f92b798f32aedb5b25e21e571546843a8f2b14b23663ce50e39cbc97d149b8a4ab28795c557a25630ea68f14b372569baac5194a47842a267d55a6409f529966e27c874792b55aa489a1e9786724ca995ae67b11)
(br 144
(k 8 14 0x13d1f451e2691b0c5d9012ed56678a52848eaa49d618cf15e539267f8a9275866789d0bb61aa5573d022c6f5493aab33e9e126a91769d61c74e3070cf8989ba0ec320ecf4592327c26f3941d3ac333eb633e961370faa0d6e473916b11558ab8da8c9193b499fe438812a53e13d3c939549f451ad556cb11132d2f9b92f32dfe19e61c7452cdc83996ff0fb1b0aec04faab3c83785b1d25e8d93d575fe7d548ab1fe37ac2732e44e4732c94746d334eec22e4df1d5a853b0c4696b1115630c95a4cab2c8ab30d77070735d9271b25652d2b419373fd1b4fcbd3a99)
(br 138
(br 121
(k 7 12 0xc30c32be569799c55a5e26481157419e855d0467a3655d25472710295a4e999413c9275191b5f8a52048b08124e9f1b23695a854197a9c0f6af998899397e20456d4b35916a15065ec7031d16b0a834b978a32acb5938294f635d2d5b32e661334b0fe528993d8b75b16a2d47dad8712169eab14a5ab2e4629d331595396a4c94d5094d80d3e3629b01055d356b114bd3d1113e8ba4ed665687)
(k 8 11 0x4ced713142a09376197a55c8c45a962f49fa087f98ebd508bd043a2e661fe83a5d847f89f3f8ff5196b414ccbc4f843a7d4e08747a7d6a2fd4b23a5553f2f4c8bd27c43ad45353e21556a711a29697d857a99508872f42d50e51aac919375f8ffa5a66031b0879984fcdc9721d3203fcc2994fc8e824ac4b89943c8e02cb08097655ad64e28ca712f4fad636146272a0c050eab1565a8ab46d4e9f26e5387b23d0ec3918c316b2f10a618a6d2c2ad1f595aa1e5711))
(br 90
(k 7 9 0xab32c8ebcd110adaae46185011568182a273919e558999788ec048eb3e0e2b68726451aac89833d3696cf8885594711475e7272028887d214438874792f42a844355221d139ca045fa2697a653e10e51cc451c4423447a1e9651c05571b)
(k 8 14 0xab79a03074446195679a230f14f1b0cf539565051244ca343c53c6c43e7a13d3ec9d4689aad3222c9925e89a9c89b0d4213f2346c518a33ce0b0f44482828d0549c3e6230c8d8880a72354d0e61a8d0580a6421ea7798ab14ef3468f382a046791653986a14ece4989e63ce1e13397d85010853e94e1fea343d33318d8f309ecacbb61923559964c5e70f14f1b18711a296931c91a8c16d3216de651879aad8f0520253888926a34cc6c9e8a189879cc491c060b0f13a8e848cf623c91a8cde4990f3110ea1037a3e4648d4648d0f015e90d46c47a8d134153f3312b415138394679b0e72a9))))))
(br 97
(br 136
(br 149
(k 7 14 0x5351d27b390718e88909ccdd572aa649b937aba14ab88fa9c3c479526d9ec24558934e828e732a66f1d16a9d4cc84438874285390eb94dcce52c43aac2b2b543ae5e62122d6b28747c54274ab9e8a6ac513157424ff3d4283f8ab1aeaf3d47bc4538f31e2674f6ae8b88f2ae0ce8fa5d4c9ea2690833a3e96b909f33bc68efd)
(k 8 14 0x45c27b6b15242d6e13371254dcb1b5c9c1ee42099339473d0ab8aa4228de3258b8f14d48aa8b7d1942ecf392a24bf0f32ee8abd1453c49f112f32c2bb92d3480c364f4b28e27b218b92121c1fd6243939476427b3cc484ee2750d44854bfc8a9949d13ef19ea8e6efb0bbad88327a7faee7e0f75d90d9ca24bf099ab9ee8bcf6964e4fd2e42a4f61ec995d9317ebfc1ec895d9f74504e98c879ea4e5344f946549633d92bc68f1311d3f53223d01a585e932591169fad8429650f22b0111e52c288d35b51a7d5723))
(br 121
(k 8 12 0x13e51a24992c445d32fd22a7e8fd4361227b2745eae28c848a34f61e8bd5e6227b1743c8bbf445dfa9ed25022525cd1c8e9177ea928158a144750d549154250d25255a1aa9a0a022ad6228a5ac749ec3c4f62e95bf44ce2e2c2894f64e4042e91f6195c5502af04ae67177e92b22f3128eb18492b0809634b928b0a266695c5e2a494809631d0b923cab9ec2411e55a26831511e23c6f4ec164ebd1392b2b58e91d8789397b251592fe6f1d14b99c361228e2ad29a5a6717089a48a719c87a7c9c5e93a2756a10a338bb4d36cae2a53cbf14f94a6717109a5cadfaa1)
(br 126
(k 8 13 0x27aa4a4a98a1492a62bd0bf92a62a11423fca38ff42ac442bc48397ea192858bc44e60e5fa86421434914d9e8f15fd5e63132ae55c93102af9e8a73dd1722757262409e2932f4a59ee89a84ca43490a3aff45cee2727b14243d0a78a2c254ee4793d44d0abb83ccc559074083dafd07508ab10e56cee5fa8c7b23c8ea725153955c1d7b2315e51d3d42821e268578ad60ee7d1e20fe4fa150317ab8932bc2fd4257bc41dd021dd26bb2429c976990b94383c54f572be7a85839470a524d6252cb5873a3c854329162a390e296a1142b18b849ac6a62c4a5a42a194a045e94a538b14852621d42b90b14993e24d4a45d2129a43c4d42f133867424409e298a133d0bd55e6278c14408672f57219d421437778c4d1f2b)
(br 131
(k 8 13 0x4ac539e3132743c5392762621f312c455bc6573d0a3ce6271d0d6ad88f5d90f2d5390b19ec2482a3a2a69a4e8792d49d4cc842c69a1b67a2ed3af1162368b14294d2431d5a9214ed965693226486b64e5210cef195913485765150f2565dbc499a565dc84da43d012ec5654e4852780977254e855c3cbb869270857bd15394243d91622e46274939769995c863aa1078cf50d3aa024263a4cc7894748e7280a3b5b3d90f48c91a028ed6d561572742455aa4206029d2128f09d2ae264267a8509084ba2d1e9a4e89d23c939ebc6564253d41424c9da3c8451d1e1e3473dc4c23cff9ea1a4153b335dabc8788f5d92b2ec5dc3d521ed2b2ec246a343d0eab1562a4a3246ab38891aad62851424160223d769d9c89ca3a7b2ac3c95210e4991e55cf50b2b0ee47aee124a44792655ce424e7b2b2ede2bd)
(k 8 13 0x13d4343dc77b5a2c2a4b12863a4250d1e24ea1a1957b0593d6cab27a8689e9ad7b4b20a80901202789f51da486b56c8aa3a5320a772622ad6278cf57b231e25797a47467508f1162af1522ad622c5e2bd9e8f155c86a844f50d2c93eaf44c4c93a2e1271d9b849a2449a861a21b2745de22bc9310ea14ebec5a93a1feb1429095a57a2f4731374245ac9d217dbfcce21349284549278a93784af480a74f644cf70f78e93ab50ab27627391ff21226242732ae5709ab88ea02ff3c49d0f1a3c4c286268b2024053a425131133e93b3927de34b22e13e8ecf6263c4f791aac9ba4e0ce84d1c8acdc284bda3c9dfe484a14053a49d3702e99d434778bed4614280a744351350ad42ed2b50c544484f9768938844ccd134ad43090af19c9f0eebb4494b4aca3a571350bc51f25)))))
(br 82
(br 101
(br 126
(k 7 11 0x1e737033c857627a5dca61f3b13e4992e8789f25d771b11511e439864a13e6d10e63984793e8f306163d749bc55164bc8c499e625d3e27c82bcd0f3309f3ccce23c45505a3a7c3ca2a873dc2adee973e8bb25d272b11625576296a3bfd461429f176835782e4ff8a8ff30d1d2b296f3438a7a76bb0c19e941515ef2b10250c752f17)
(br 138
(k 7 12 0x2429743cbb10ef312e3cd0ec113d88a42589423cc55c5cf22c45862e799c49ec45520f3458ce8d1e67d60d1412e43cae5e10f3310e444c19ecae2e21d2b18f2f2671779c2431d425882accb372672b132559e68ba673d3092129e18e99a3a2e9bd8495a7b1154c74438830fa54a7c10f617d99e6e2968726e8d888c86961b4a391a7e2e4bd8eff)
(k 8 13 0x11d45c2c63b1b252a0a7a98c3c2c63a27a714461f4509dcf5458b8bb8d8868a92ee7b3b87b044989741d175d90f27cbbad9ee3e91743c4967705ae820c9f9b9ef3b41c4dd3f0f1231774ba292352e9e0ca9f43c5caee77171522a53e45d76ff9e89922e31d326518f058ec8446cf7494da0c750c957a08799a6a9499479c1e1a0c7509ccbb0e250a5c9b9ee99984588b1486aa82aa63a4cc87cac8ba1f312568792b3690f9881e62e5d1b6c2710651e6764749f4edfe4cd3b8bc84878da2648baa6aa12b5ca5c9591e4faa4cb1110d2768bbfd3e1e4279b46143ac49592b43d1e4348f4f89f1ee99cacf343b067b09)))
(br 136
(br 158
(k 7 10 0x8bbfcc254c544ed171f645d76ff22eab46c8490bf41c48f548ff45cf32ac8b9e655a3513090995062a2e4ab19612bd0492a62a505fa0f73b90838932226823295425cca6d21e3685d1b6aa28d0f32aa61293)
(k 8 14 0x5dc845d93ef114e7da74bd0bb78c34549f63ee424d53b047c1cbfaacdc2a66f4584c7428612a0832943095047f8bf79cdcce194a1257414394128273282bb3c54efd1e2484fb3c53a2c32118e36a8b0924e07f31d125fcec224bf9b90f45b6bc64a2a44cc849797e0f6bf9da57098e89882fe1331a592b4bd215da84a597652e574122e50656f17ed1c789072fd3a276f111a4ede29d05da8612bd9293b0f6bb8694513b9b8bb89d045d95642543317e8fd4263af7093a1c27d26a3a4891d252522e45e6e26f1d7d996c249c5ec947f95e7d88ba74fd2f53e87cdd1245d2723b23237371e65dc949aa3afb5f897a967f49c1569990c765715))
(br 94
(k 8 13 0xce4c9464b9e48d925a2aa4265253ce1212e9d21e877e88393d4cc251509f2ed12fda09843c905133b0c74829ef25262f323b1b262a0d155213e5dd04959763c84f9ecbba0cbca0c6c63a2e9391749cf2f38a8791766f24a8e984132733c93330cc427655c3d2b3c895afc9f2ecab30d05fa71063c6c3f98f2f4c92731de641c8ebcc7987f31cf71263d8febf8ea641fcc77989919c8f958c72ee0e27cf35fc96120e65d99c8f0fe4ad2e5d8970c725afcf2990ce8b9564393e10e671ed2e46c439ac799ed7e617ea843d9f6257158d8bb8384f8df330bb4ae2a94c5dfaf1)
(br 87
(k 8 12 0x224848ab78cac849171fe4ed1e4213f155889f12344d17a5d1de2a31154265648444ac4f151c6c5485da74558a0a96bb7fcf51d9084cd4b5dbfc9ea1b1713d3093d474e250aae121257fa2ebb78c1c3c90224e99c94584e258d155228450c942c255cf64e9592723a6115679a49c62a414368ba7910d4a90e4750d31d7ea108b90f334ee1a113334ed8eb184bcc3ccf2a0a4229c9ec148389795977414087b46c46d2b3cc544ee3a95a5d6225cbb09da924b79a9d4207b899179dd1c45e76bb14e8bcade2fd)
(br 80
(br 126
(k 8 12 0xe69f11eab256970fe4b8cebb12e43afc4ad073f98e4ac5745d075d883921a7aec8b9272b4b827a4c7f2ec4bd7695a5d7e991e25d91b157131e25dcac9592e5dceed210ec11b5720833892b3cd3b339b4a3a66a2890c6e9e505498987f1cc9719e5625e76c125a9c79843bcd262572144c4ccbc870bb25e5687a273b22af333895a0e79b049913b789452776152572678ba2c4ad1b98a424be3a1ed490f73112e58a263bb785dbfc9f13e95a76870c79291b98bccce26eb8d3c9dd844f97655d044591222435cad0f498b81fe62f327c35a1c3fd2344e8e799ed7e61)
(k 7 12 0x17eff454539763f97e63c2418ebf84a2a4ad1f251e24ad1d848bf454126795398e256a7cbc7f4b97f214cc6c18f554c828a715dc349ba8e51caaa2c76122ed0d78c1c18f5d9283f98f2f2c4bf8e85f974610febb86879125a7925939b436b1c4391d5fd262af322e5f821c9f5fc2487a2683a2c5f92143cc7b9c5419d1795a0e0ce8da7d7f254685d93e79dbc4b8fe43945459071713e438f33dafe1ac1))
(k 8 16 0xf324a8d89f2fde6a913211ea938c2427cbb2fe4af12baa286397f5d2765243d1317f1b9a84f94f1309f4693b053dc5d9064fafe4a29cf320a7ba7c3dd06bf86b04608a72043c9ee82b04e60a6a72acc214e204ab7ba2f414157627cc778bf421e369d8bb4edfa23a929e683a1e4c5418daa4a092546c95c1c4f50598bcce64b8795d92541d1d2830d20e6d54c242fe361e5e7150ca3ca2a4ad2e5dbf4e24951b1fe4e84de771d2569d9783c965aac76369927a1c4998e8bb23a5dbfecb071762ee3617347958892e47127a27a7195a5cbb9dbf6423ec8bc6c84917415530712531e4e31d52124718abcc45cf32573b3c897276c782bf5623ec28efb51c9495c6c5dc1c5da36237319588ba252b9dbf5e293))))))
(br 87
(br 85
(br 132
(k 7 13 0x224a311a7120e959e73d08f9283c4ea5da3c4ad0e9ba16364749dc3d2b6595b21f3d0b287a1e0e10aa179cd490a7a4f55b4f8fd41d76ff0fd9594617687a252b8d823d6c3f48bcf4e32b838712c5e69320e4ae6e4dc43c1d1a5e887a57377e883ac5218e9274dc58cae2a2a444952750abcad1729a148392b9b92b3ce2e4e4a9879f439895a3d13448712568b94c7758a367b11)
(k 8 14 0x4447fc1d054047883d9471190cf488a36799114e50f24ef344c5412640c3c95a7cf344bf41c4858388110b236588dce414d0f1579d3c909e24e521809273fe2a3f5151153f6828891527e9dbf5622ede36f10b0113b888c791aa4a62a4fd1ff2112b3a93ef112648cff4f9e71522a454f2428ff54c04fb2509709744aeca6203453c42ee7b2113d9c976fd8389ece414d53450ff153f5e64543cd0780a7a7d1113c68a36a1e44c9dcf5fa534287f0ff8e92320f4b809ac935180a7458a84ee7a9f3cdfb6f65c5c83842a73412727990ab18da1e0b19cc6d2786842a72b18e93909358c75fa23b3743c1631d9b92b44e72fd0ea4fc9e2220ea390843ac45899647cac3f4cb4461e21c40a22638a38bd152779a262a0faa328a1dc6b8ea148e99641d1e81242223274551e5191d42ae602b5))
(br 79
(k 8 14 0xff22b170f6318a68744c89aaa4d4c6499172d672b11f65da7a23663588f10fb7894d1b8993d03ebfc9d9092748d131f5e3251219bbec2c63a5e87fced139ec24f7111373c65608989a467d3d92b0ef338d9210bb7fd05052768da464f65622f3b48d2ba3bc43c67651e568dac4a6fd2361fa3ed6a771f73d7f8851f5e20fb8aa12ff0ff445f69d2d689c6cfd2468d9fa51e26f144a8c3ecb540888a2482a053a4cc7ec8c205771786893d642d8a6952728aa127ea8cab849ce5338ba4eb18dbcc2c63a84901525379d8578b8a9869172a42a5f630c84a2bf50224652e2e2a430a266f151764ec8ecdc8e8fa46cf4c22247d1773d54c849d9239ebf452d5b9ba77097f89094d8abec425fe27a7d3ee433b46c51cfa84cac27aa3a9e7d7ec8de2cb)
(br 94
(k 7 12 0x46cacbf492a127dc4483901928fa3f4f108d25d6288c7449553013dc8c145aa9acfd8da0e3ed47170b92c5fa518b115244c4495bc61228df64542e48f88c2441e56f13ea4c88824d531d8d880c6c4ddf7118a8a2a7b1184888cf5e210e49ac494bc4bb7ebfc7ea2a0fa84a4e828889d13a4f50aa321221602955c882a3c808e2935481ecfb42a8c319729506d11279849177d89ca2ac73ea4d62f3)
(br 121
(k 7 12 0x77256204c799a0c8aa72a290d31e127f08d639095cd1c3f95c4e656454962d99616a84a15425188ba8ecb46cb91fa4ad6a814a98c8d9098687ea12a11f6a3638610cb42bf488c257221b390b71551465bf5028707d3eca3c254622a6128f09509ec27a53ca5279d8892fe36454fd0718ad55050fd53a132915953917aac6cb99584550938a1ca7c5c5cc9df693)
(k 8 12 0x11d23b251f441d1b428a2c6d461f5013d85a8fb45658530fb3dc44298f6fd21a7e8813c52acb9da1c081429ac538d881838fb51851d46b928a8165825d2b33bf4788d7070977e86b42c6c20f458da8ca29062154651d154ab2cc717078c1e561e25cbf478c1ca33ec80a728e9394a85ac050f1fa16d1a2d63b55a2c6e2e21e8da56fd9da4c1ee228d8849ee0e65865a1c7b24dfa0f711276fd32d0624aa2ad42a64b212368899715808fb32c468fb4b8972a4ea26efb949ec7da4e3aff)))))
(br 92
(br 94
(k 8 14 0x43c478fb51bcc3ce0a23c19546858e9113cc79c6c4393d51c3e8aa90f695829d842c5272b0ab24c99a7a57018d842ac42c46142d8499c3c509632b14f99a570165844a7a9945cfb4ae222569398e9328c4ae4e8f79c548e94624d0f08558c76360ab95cf442c760e214a1085558a0cf50549cac559270f6585490a931273ba8c51952989428f798a2c74879e610aab2a49795cf6230902752e55a148f20a24c8f25ca7a12878ab2e56f10246889ad0f174b88ba132f415265580de7f4a9849d1eeb48934cd17aaa163a28c8716282a4c44893428a32162eab87842a4cab1333ba8de6fd)
(br 103
(k 8 13 0x4844f6268ba42c141c48453bc69a484f19ec448a9093c411a6750927158d8a113d93a4e0e28497a268aa0a2167aa70f72167aab609093c42aa852a61278cf51588cac509094852616b6113a44d6a3fc9390a64509264c6263fd62858d92116a54a842c6128583855e6258a141325ac6e42932425892149cedfa2267ba42b525e9ba762d657092128aa42fb88c747b94b4ae2a2d44ae2315486365152183886c9d152b31b4858301142438d682888a748ea128aa85161dc1ad319788aa2d62850d693a124cd2f4ae2aa123693c454e25e851fa8aa742865e82ad44a90d4565e82aa526f3)
(br 85
(br 121
(k 7 9 0x4294654a125ac9c51a0a4158228cb14149594b8ba4f3d8492b2133727b177e9dc82895a9e93a1562a71014456a29eadc3c94a7b276092345d2b27b270c1a49974f8a8cb24c2347d60cd4a5a7b118489fcc484cdc9fcadfa87)
(k 8 12 0x1771311f2b1ee8790f93a433b24e4f62e4a53d8993d87846c1445e7af795d5c8791348576226bb4062a43c60c061a454a907751ad489a163b1b21e8e95b4ad2653487c3442c75430721290a0a9e9ee2362a20a21563090b19ba2f151523f93b48d174bc84408b537a2e214a99dbde3a4ac5ac6c91a57151825aa2e4ed33218087bcec919053de76770f79da3e1ecb212788b25da0214d32c0443cae2a1825ac061a2421ceaf0921253bc48992195a2ebb0c12a6764ee2e1cc874ee130f9e8a909990ad455d21958f79dc263b1108525e5619642a5e6e196f79d9494ed23276931ee9ec44a493b98873216528a88524d1132e7a4b87824e373122f3d222499138bcac8492a4252e4154e8b842a5c7723a8f7bced76fd))
(k 8 14 0x11d5a45764e49e0a21e3bc9e7ac10bb29d1a829114163a21465a22c124e42a8e7b092226594628d8e10aa35389ed249ec44cb43c5453e5229c8728d05a49119e83ba22a313d42a9cbb98bf44b9466584052b509271b1462564b21d4e10aa75088d49bcc3fcf345c8ebed0b111267f87fa8c79a4d8e1e6851466d43b2e2a24c95a3a850f62150e7f9271b07b7f90d475424ac8549c1c429321bd163fd4610e8549b2c4551a14e49cac49c3e7a24c638ec441dc88a1d4622d1109643a154e49cc715553a1526f3848a688532e7aa312665cade20a132cb31712e19d4242a9c4b897214f133a4c32c45a84c20959d9dc7fa84934b84ad2e5389918d171ed547fa2ea142c749d9964ac46d0b3b43865c548549c3c24d8e142775188510aa153bcdfab1))))
(br 127
(br 62
(k 8 13 0x2c42d6122c5fa444cb6083b996b12f5e2a311149546a90bd84a2a27a5fcecfb9293126249ac5fa51c4257a5489358cf41ee96bf88890a2f3d45596830a9889092a57a22265c85135584cacc4a932ab0ab5e947658eea30a35a8a33c90a9358c7488a0e52e3616221d471132c5e8b165d3e2a14683a4c23556499152a532cb90c044c97a425217d884cec3faac908bd51bee4a2c5211335529f018d95b22a1dc9390889c95e2849eca58fe2433749eb6ab28a25f45788adcbc9da5f3d84851cde2a24d5b90bee222c4589ec9eaadfa02235558cf4c3090a34486158bf4a38446aa7eac4b59fa893fc547ea143f9462149ec449ea8f2528efd58bc41e3455894615d4790aa5969f)
(br 52
(k 8 12 0xa9132bf132b30fb1fa8ab2e8e196a11be3a45602a31321fa99424899bd1ebb113599090f72746cfd5f94b2031b51b3c455092c9453051b053a5c560220f4b0f13f4789fa7f83c4d76ab1524c8f1213315e88ab2d1146c65bf4339532f438b5197150bb97a362ed970924af10a0a24c23bbf52a093bee8e9990e6523688a1a7e9dc5062a7e8fb52e122ade2895192f4d421e3621d827ed3c8a833aedfa176fd78a2626132a92d45db0488bc492a220bb9da35830911d938c180c6ca5bf57e9f)
(br 67
(k 8 14 0x3c521222444cb588f15ed1432cb550865a8d62fd27a7e8a3588fd28d7b0917a7ea22444f611f113f4889fa7b9d8a313d4be13117d9154243f612b165a0c19c8f92847c9d214549ec262228e537e93356e362142a4a1999847ea648dab63f677093d8fd1fc88a375b559090fe9985ec545ec268f2546c4bd37ad84697b4545509a3c45f63056f182671fa236fb7891b264fb8a8a5cdd2f4ee127f65a7c9d9457d84e96b4588a0e4fd530bd54ac460a8abf8d91b1430732e424cd251425ec6c4ddf71132e2b01)
(k 7 12 0x236fb21246dfa90a6483a36474ce236933aaa4486767d893127018dad48d9f611ea919647a861212f8ec548e97709176fd4caf49097641ccb20e950a1839972180aac29a4caecfb50a224253d9d84caecfb5e8a93f47db047d976999088a8fb4be12990ce3bb043bbf480c6d2a3f41f68d508812362246d099db057e9f))))
(br 132
(br 67
(br 136
(k 8 13 0x7ab12a44c828e6e95c5562651528f22a4556254aac92a362971595bc446c8f3c449eb6ab3e907b78c70e75b5f8b111e9f3de4a1567da369f3cc237555892f46cf123d3e2b28f55cae2a8d0a3152a1a389b9f68da7d390a1399e25591f2b8aaf42156658946146b1aa859a6483aa4e644c89cbc3fcade2256a921e43e568bac4958a38ba34afa771355854d14a5a8d0f47cf455855cde4252d5b4f65e03b945448a15fcdde75b8d8a3a7c5093e6546c53a3c4483a9e737adaae56fd)
(br 73
(k 7 11 0x4ad1e51c9495cbc95957070992c4fa56d0f86c6c958368ce63a0d62cb21e20ea978856e367da8c51a56cb25692a654218e9928c9cb2d62bd10f5591b4c8bf4bca9a76ab5093b46c8bb2cc72ad62fd08f28c7e8da7155842a9cb54c89da830d5489da3c549c45d0e6fd5085598e8a8c7829f4329573d1463890b0d15663bf562f3)
(k 8 15 0x95c951b3ccfd44aac46b0445d2546d4679ac48ba4a31de67ea36991e62369911b12d3e23d1b3cd56c112b97a3655ac66a23c51bc68e85182798c10f62c5e647d1e4a08f92b049bc6cf39a8c12148f4bc3990a19562f39e887c6c8db0454962f3868b113e53963477ecec2fd2b9292b97a0e79847947390fb67956f3868c10f131e4b470f62fd325189f2ad0a27cab60cd421f1b41d0a51ab2565e70d2cafd2585fcd4fd1e6434fd9da7c5fa76277393ce1acf2ea843053e2364f9e64f6575909f8d87d959e735558157253ea7a3cd39869177ed640f30d9ca564ad1b4bd3f3558b2c2a5e24bcab589253f4789625091f2b13e549e21e56228c46d5b519754339ac8638a147c9492c1c12d42fd2963c5257da8e8ebd)))
(br 57
(k 8 13 0x47865cbd8eb510747aec444e2a71320cb3ce0a97a4d5251cbb17ef30c797a4d42bd24e7d9113f4c11ee8f9589924c24c5d3a91b4ca849e97e7b93746d331108f5487ec4532bd9791b444445eefd2364753d88aa41ef253f47bc466e8da643dcbf92a36256f77ea1a4467ac19d90d4553d41429c775095960a5454888a3582bf79a7c14288c1ccb95890cd5118d8498fe1e4fd4b86f1e4fd7bb2c9e91d7bc1c4b9594ac6ea646ccb1fa8d92b43d96791970508e9fa5388888c3d96f79d8286b29524e24d41305119bcf495a4f0579aac8889f444bd9791183824e5f5b1274fd2de61825ea232f7d817f1d8893d11abf609e72717a1fb213c5264f6232f9d85a9118e849a9de64fcbc22253d26998ec844fafe36cf)
(br 85
(k 8 13 0xeec107f4f8c14bb2c2c64a4c8f760899306762c48992541dee9e92d0a0fe4f92e4b65cd4296a9cf62e12ec127a474fd7ba14bd2b609725d4deecb959174d4bd898a9a3a79a142c64a42af64e2ae89a1e93d6d3d27a6091d9c8f1928857ebde766f16225d0548532594e247897658f12c5218d88f1179eb2e764f42ba2eb11632779a4c2c65623a9ebde764944fc54acaa6a4c747ba3e4e3f53d0fdad94b55e7b2b2569ea7e2711)
(k 8 13 0x8f07f88a3663a8ca705d14653c446f8b853c6c65b1de6b12224463a2a4a3a3a2e23c8d98e47a8de6bd14e2657a1e6bf1dc9da1e79c6c65bc497a3632e764e51549de6c758a4c29cb34c8bd548c74188daf4a72a5e628c53c6c5eb1d622c4a72144f5524f54f3b6089325ca32268f11595893a8de65263a264b1aac6e22162a70eaa909693a36a378b3c32e4217e2fe2a167634ee7a7ea249eaa622126f309628df63dc4499a2a0fe1bcbc3fcee7acb5882d4a99dcdd1e4c5212b68ac44599465fa2490a22a9196499351971532ac6362f493a27390a99dc948ac6c45d1b4ad13b692b5e92f4ad3b44e7b1120a589375e93d9db2de29f))))
(br 137
(br 67
(k 8 14 0x5aa64a93c47b9e28d99e4d429a0556c10cf53956fd13958956204a3bc53e43c9ca5e8d9fa9f32860a7cb1272ab156789f67a27ca7236b1236ab95878c9492886a7de28790d9cb051b05aa053e5593958bf676850a298e78d1ee63c6764a49593f1b31d9e146f129e95a0e851565fb051a43c30506cf4e83069e28d13392370f8692b29cbf096638f131e4645c6740ac48baadfaa10fb45e724f4fb3f4929f67eb1c9d8a37dbc68e3c65646ca5a572528e9ca56b53ed9e45c484b53f6b72b5588bce41833d42d142d53aa2a1b2713a9ec8451deeb7917a5bf44ed4b7b8a2c952b52cfba3bc4adc6d3f110c70ab8b89f3eac48891750a76724951b1468798f390a358871a094288d1552147254bc4fc6e2a0c33118e98a642658e55ac417f2330a85117e9171f5471fa830fd55cac9ca3645dfa45cfb88a7de2bd)
(k 8 12 0x31d529914e31d56fd095bdd56c13c429de26389d276a09631b27a2776b0f751d1e9a7ebc53e2373b14ec10a320d8eb167878c94fd1e33943c9c9fa58c7487a824ed6260cd47ea0e1e2a34ee732355a1429de24e4fd1125890a54d151b0b3449524e9fa3f53d42bc53e1524e98253d142fc5acad4f1b6793d1e225c789fcb32b085538cf12f5f7bc741e242a9eb69e8fd4f51d7ba7d571118e48d115591b19ec70cf2ad8e8dd7498a8288a1f455489f236ab0a363ac62a2a43da8cab23688a7de2bd))
(k 0 0 0x0)))))))))
(br 120
(br 103
(br 136
(br 97
(k 7 12 0x10b5b1074f6b22c68a27a6bada441ad224fc9caab270d74745957030a323c7eafc51aad3e1468f0cebf1254f4ce294bd47869519ac448ee5f9ed22116670d68f1ed074b22e1ee6e10e5fa4442a7c48d6496a7a9cc265efb28e9ca9a22c919e819d166d1fc294bd35a451e1579ec249ebd50b2b)
(k 8 14 0xfa2449f4ea1b2724e22e5e4e44f54997a449f918871a49f95bd42fd822a4a493e8913f2b13a9193858cedff2511b4ac4acbf60ced4a12b49cbc1fa8b42ac5720a32ae969dac5ff170bf608539d4914ad7220c224f6917fbec5891b4f91b47e72122b117e9f9b88727c43ac6564ac5584f25e3d9aca5a56875555221d467508955891225465095514647a445fa7d2b549a44dcd2978fb4f84397e9f95a965a1ec549740dab925e91539462aa7b12251cbd52752563dca3152873a83990ea92ea7c4ed1b4ad0e10a9f28cfa28caa9ec28ec6630f6519b522b19e88f244a92848da8c28d225489121c7ace5427b0874b92221c9151ac4214a33e8519f4b3843cf6768f548959ea5f9f4772369da568f4888f50a7d7b09))
(br 130
(k 8 13 0xab4ac55a244f90995aa4458932f64e4c4b1a458652e127a94b92844b0d0924e116f729d2791bd672a309cc9eb6558c39582452b34a9455bfc3dae44e6b65589195b0e5a45cc31ec8b9872b5e85188d272752454e4e5872302346953ce517334adeb070d24f858a45724bc2c5170745c2f52323618ab2c4a5a0c3da45fefd14a2574f4cd175c89f1568d256a9296123fc53ae414a9fa5a57098f92b257313fc1d54eb913d93a3e95c26062949f12f27e468b0d25ca9c5193e0db2d52c25eac1)
(br 148
(k 8 12 0x42c6c5e91b2f50b070bf4ec949290960a0c92852c2582186b11f69d86f47cd258986a57e92510345c1c5e85f9a483b0d4a53c8958bf523470a7838a7bf50341d8620e928c128eba41e6a8d08dc1d4650af61217b0911655c1deb39182838b10e2235825ea949d8855ea1e127a84292223eae2c4a54e4cf0761cac495fe16246d0751a3483946bd8488488d53c1cfd7a892a8c58a5a2c4a3468a35ec1c58bf58701)
(k 8 11 0x234b120e7ea66bd20e5e91b14f0758ae42360e28d7af520e41e562b2fd12dacc1d2228c22e1ac146cfd4fa94405463d4b12f5fa4b451ce45ea450109aa454a58a2c80aac27cae0ec318223484a8d22305726182466b0913b7eae42ac80d2d467eb0d624250713926b1b84986a312661bf57a24cbd21a8390746e12a309dd36922e4969a6b2fd05fd2496d64d22ac9f22c8350b054b1714d3f6422a4b1929070a358c9612162fd41858c6c2126b5e87b46e6b073f522424b90a3a592d8daf441e6a92ac602ff))))
(br 127
(br 97
(k 8 15 0x3ec1ae967d99c938ce7d9155dab451d5620a895d8892fcab051d3e89a689f8abed4640c1dcfeab28e8baec4254a589374fe52fb56c9423c23eb6913582868f4b15594a0a910fe1214b529a3a869629a44e52a1adab4f622e7f24e9f558294bd97d1c338913d8b1568ad2247751cdc518a35284fa8e2b177d8892b72f25e49627470ff175dc441ec8f27e264cc5293f130ada94d6252a129576284f747338ee2671548e2efd05ea45014782f9423a884ab51e2527557d6cf644d5617a9ea0a204bd89a3d7707)
(br 88
(k 8 14 0x1ec359963f4f6af1fa658871f582495294860eab0cb3f5821ecab32e0ea324a3ec1f67aaa9ee220d252ca5fa10e2f5297dc55968313d8881ae0ebd08988cf42ce7b25429073ed1b4147da0e8da233d20e91c95463ed092524a61241e233d24683c9596197414444cd1790ae45e55d44997297ea446084396c7b2aca328ecb9282acfb8b9179b95b9dc44549692c8cbaec94fa23610efb2ae4aa30fa7da13110fa1f55255612cb9e91b22a455f622a59cf6131122a45612cb5e9412d3477ea7c08da08799ac55962347d608b942482a6a7d099ca5099aaf60e0a6a332c32e9e839f453d079490784a364b01079a4a120f3490f70907755a254616709226197417ea253e4fd092252608324e4afb05998e36c96768289724cb3949ed4a2368889392bec929259484bc8447d8eb39d93b494b3829ec1fd6649b2d22ad)
(br 94
(k 8 13 0x41d1320e97c5427e2a80c6c25d761ac8aa52bb7e83a8faa92ee0e25d071a5292b50112ebb27e37331565d8bb4550120f0528b11a98405565dc1cad4691b444a94fc5c56856c550115a25cb348a03298d84fc559611fa2acd3f4544889797ca4979154faa448ae622fb22a7d95a15b3d8d89aa8a8acdc5fa0a8ad2413e9754847d1b4facd233d8882853e4dd5b1513e43acd96514244cb2acbba5cb4809773511b32d22568915dcf60f09)
(br 82
(br 93
(k 7 13 0x12588afd2115a5fcbc7ea4b1317e7a9091e4445259092f40a255a0a69f6092911399a4a892e5fa112609fa2f28988d0482913608612e5fb330631fa9f4495294c96ae67182948c13f57217ec12b612970bfa4a22a0a5213e893386514cbf60823513492230911b2956c5c8987f26a7b24e66142234955c9fca0abe960bf99cb61307)
(k 8 13 0x41d1149492a227d20e41e4a4dd253ee221ecfb2ad832d051a4c8f348fb979251f4fb3dd3455a5218e7b0a6aba4bf47e91124a426227ed1cf6112a37da0c849f60fb94cb6360f68dcb60e2248d9f6a323707928a4a249287b8485197f477dcb6221ac7b7ea4484a2e22282afc8882764b113f68e890c182a2247d4792aa492a5a82c24f628e8714792893a691f51e22a317e50b05f69f282495053d88d5055614b4155e49d05110adabc93a0c843d68288a0a20a7b2acfb90899c8499b1e4b6922e24c92a2a90d3492c44a3c14f631d57494487b22e37aac928a324e8e24eaafb94824ca136ca4225460f7495fc442ccaba4c1612ad))
(k 8 13 0x4151112d4f61365105849ec1f64a8b90720f2927b111830584a3460a9a224b92a67a224a92e65a225fa22507226c13e87d4251b4125a28e9a14ba0c1d0232c7ac6c90c944269707468cb15291c944b69ea094145e970782c041093dc4444bf47aa26c14b888a8246cf41f4f721414234fe47d2c9288f25e831383aec426221f60a21244c2ec8513110e6224fb05082a24fa81a08849cc48512848f21cc90a5c7f28e220fe4b8ee89125a49e60a7d46ab445e2251a0a45c9e91f90a272511760a3692cd4a5a429ea3e8983ec850344e4a1474923f138bc44227113f4fa51d2740e4a28efd0693f69689a8e2f05448cb0d3250ee9e9eb1154852d469ec4488a4a81856d13112b4cb1124695ac19dc16129f)))))
(br 130
(br 97
(br 131
(k 7 12 0x8f24c499d44991f010933aa445792624e66133808935697c478f5499d6b67b09c95af599867274b112688a442a4f591c04888770892a6666f7a92f49ab6b68b15e7a9214e52d808a756aac9f93599aec4894a22cab2bc5786f54a4c54a9ce21dcab29c1cd523d512930f53ba2d5a15a6f0f2449b43caf499925abcd51f2b)
(k 8 12 0xa7274a52629194a912565595e5da24ab8bb4485d95e8910f23295224bd271224ece4bb3dc444997a2491644d238894b2973148e4a25e52e228b08ba4f1144aad3e4c5238091744c8b9ef232463ddea48cee7b24e8b911898adc4c7bbd646899ca8c81ad6498939f9332bd03528a73de4649cb592745d26891561ea7944d462247ad24bd478f7239c853c4cabcac539ef2311692c9c8ac5e2245c499eaa724e7b9ec498938b9ee8b14e84aee5ead04fc4cada532b528ee24458973134ad0e091a44d2589b45d8792e656a5538a4c562efd))
(br 85
(k 8 14 0x3ac9c7acac3ac4c609967ecec8f8ad938fd32d07958fd2b4519fa75898cb1ee8fc4489bf676226ad1474565693a46cb1233a896bd55b07a79f451d237a87ac8d4644c31e273b40c899474e64693bd58249d13888a3c4dfa2e51328ef583a2c1d60e2947eae51e0f2a556834a94a088b274d2f51fab960a9c2a68e2c51f2223f4d3473e8b114da3aa449d135368e8948d07579472ec49ab54b2515792849b2c7527ca0a7292ab64e0979591256b2c9ec45258f925206292898989f95c4411e3ba2463accfa52ab4468929b55240e5ac1a382253e5a51f110a08ea979593ecb25a11f2b1529f3688f08a772ba5346b049692655d693e86d52ab6770914a55d8211f44c4cb97e8a7ae49caaf13838a39015ca134b08927cada3c4d4717)
(br 88
(k 8 13 0x11708b8ba46a322e91a56fd10191b2ca59114588b60856d16932955a22292d1c15b5b4997a81cbd233d828d0e28e8b49ae5972728e4f4fa29434d1e4a53449ae44a656a5093a39edfa1667b2b693112a489394a955a4a5820fb2324622526b965cec44572a4a7228c2d8fa52ab4de4ed11116a309c9534788b050e0b645a24ad14ac114745a8d3e0d243cbc9cc8c5e4a9525394f93b43d1cf7131134389f5988992f9ec4459ce5255182aa599f64e43a7d9608d4f67665a1d820da9f24d152cc127ada25263d966912955b09)
(k 8 12 0x9f1727a87b2ee272f48c89a4623e7b2ee5e889fa65cec44e5e23f119d844cf72f25ead1233dc1c2a4a32b49f91b2e9e7d1394f8fd0f5569464fce6462724e4f665c9c3d92365bd427cad4e4f65dc4e5e1c53912f4e5237a83dcbd2252ab4528a556bf6773313e9d95a25648a7c2453e56cf73b888549274fced9627c6b2ec549ec3da8c24c88a7d52cb0da2927b3e94a3c87b48ab65f0910e4993e5d89ca7d3b126b97e9464bc5d95e8d11a97a449f24d5b17))))
(br 97
(br 136
(br 149
(k 7 10 0x2b32d29690bd419d4afd29a23d4a4b47ad35124d52d83a8489a13252265f8bd849099a86d25e7f0ad55c85ea1b45ca95fb5b109928449fc9f94da59b5217a8a57eca49791e23c5c9533f369474bc670fe48a3d5744858d5784c9456887488b12acda8b83cf4478a7979624382b56252d130910ef53f8899086714d50a9c50a1dfb15)
(br 93
(k 5 9 0xf71ef0745c5e94e7b9158b85ea3e0f2f0a74794a0f594a4b473dcf651cf745d1223e0f13)
(k 8 12 0x1390872fd4292d1c534a1242a6c968f130fe4393e5694d28f298193f10e8389f20cada6d1e268b08f1ed7a3dc47a842c6528b5693e28c8f2249497a9127e2b69a49d4794a2c4494227b29142bd4887bafc8f1ee5f28e224f75f91ea1569ee275b2263f4a328e8f9187bc9c7b94629c7f58c8c4251e538893fc4d5aab14623d061462f51f2313a869628911e4497ea5488852b42b69a27c8bab62a112ad5299c898a594a3c2b4da2528b9a51215b2913e56c5d4aa345844d4647a24478478ef2745d46ad558a6a849c9251eaa1a39ee8311348d0e2fd3d948bf2857a9125e9b857938bf1dc0cef589a8525a38ab7bab4f74b0f64fc92d1e262b45699c589212c55e2850e7b27a3b8a6a7d1219c7f1dd5aa39b86728c33946a50ce2b492d1d3751c562e1228710e8914e418bd4f90956a965efb)))
(k 7 11 0xfb10d252fb44ce455891c069645427e9aa57dc945897a24aa3918a34a4b10a1409265ecbe2a1f74d565494a50952ab45892f4ad7a06b51af64625a690a38ad24b90a319e9f2952bf4a3a0299a262ae2735735a9c3395e8716297ab29317e2fe5a8b9583b90f47404ad0afa3c4cabcad564cc45c4d7707))
(br 139
(k 7 12 0x22a670d65dcbc4f94555d56531099990927cbb8aa031b059ce51124cd621289a7d011233bce5562951509fa2c45f64e4919268ac0636a30b3849220a38aa4d5e4a4418f248c254aad09325884a8c0eb412b33984a4e364ac1d4a143c25132bcd65d84ad0e38abc1d68e10b1580ae41fe9e57875296a343c251355c1c252fb4ed5e1a44fd245988783ce62628c59897a5cd68710758a5e932ad72fd)
(k 8 13 0x5787b5262613e91a44a10a321d2250ce5ea594a49384bc8cab27c83a1e267aaa420f473a887488ab95ae447d2f10f2927ea9152a59d8971529f2527ba8e87899474ad72fb20e9aa2a2e483a467a9b8a32a49ca84ada45ea2a4910cb839d4a3a2aa10a12a5ea9eced0e27b2b45495c1c3e8a9284e64acfb43cbc2c6b73b498839d425c8728cfb531ec8a92b83a349d97641ceaa92849ea5656ac55613744e5a0e6a9236898ee47a467a1f45f94689a44a17ad6c2866a17f5b96a949393d8f92717e49a3a760918fcf562b310a59c493e819d467d1b5521cc8750c553f09))))))
(br 128
(br 97
(br 131
(k 8 14 0x12699126b109d4395947a844e84557aa147a8c7f93991abc4151113396ca50e19d2651aa415e6b819150bd8a8bd3d4af285e6485157fccc4b64e9c92d54c8eb67b12d12d3d59f39919053d66606b938f58abcca2a8f03b5915272889397a92926451a6a37ae449c6f94aa65b23ada2c5154f938265eb210614c972555532d054c4662ac8b52749a8b2409e45ea9aa97ace64623aa9c9c88cdc2c56a7e94d53d4790c8e06ab11d20af39385ed64358ef173fc9aa525c9ff0599aec548a99485ac0c3cce4a9454fd5884ec0c5e888a1d3b391e68b85dd1439a463b0911da28f3444db15ac85495e586062e49dab8b90e729a68ab24caf33d2da2c76420b996d045da2a2e5534d1524891a968ab23d5a2457a2a4912745ca3c8649d5767ce60b2b)
(br 121
(k 8 13 0x163034cc7e9531f2968f8bb2a66681a4e0bf2c68b0311154cb42c63efd1255e92740d6309368fd2fcc452cfb84a3e4e4992a50909611db4a9cd651d17039585ea234b0911e4b5aca962e60b2b93b3c2845a4d6579ea50d3c50ccd1f539330a6ae545a58a12f6b32ba38fb0ce5797b4f4ccaccac92a729a935a48812c55e20c7f5e92b88d2e2e0fbb1a662c481444bdb5d842c68ea2a92ad4ac5e8bdac85390eab58a0b4f0ad5092b2b49d5e85cd84ad16b2b88d2e4f15)
(br 126
(k 7 10 0x2c423e967928c99a571d14b8f94b95c443388897b4b5194b67c5c33d329c94710e2e5ef5b07735d2c3d62a10ebd33e7221c77a5aad460bd7ad9c4593955d641568788d2d1e1dc9ca968713a55bdcf723)
(k 8 12 0x3e91a8695ab1296bd8aa8c45d23328ee7a95a263171eb232b4be05ed6e4f233dc148b8f59183ccd4bd2c43cc5c519033d4f3291230556b3c2fd4b9899e9187fac62a414cf48c7dbfc3b99e91aad5211d9199f2b4787faa4588b17fc549ca521b5033c88b54c8c5890917a829a52948882a4d52cf568bd1417dbfc8ac8c4869a8a92d456467b1fe425214b503488ab1ff2d549233fc81c756acf4cc949383d9729d10367a4417ea5c9d9ea9a292324e2a4f5919ec415525ab3e724ac3ddf62fe4e7b02d5325c9534b9388f95b3c3d84a4992e6b7272a54651cada972747c8e5a10e5f9ec8f2722b4d2a30f651ac421d3a4151e1b546b911e3da1e1ed4622d0f06b2fcf6a3308479143391e815aa6433a1e116f72fd5a49c439b45fd14f622c8751aa62b11))))
(br 103
(br 92
(k 8 13 0x3f5351079aa347e9079a87ec6e52265073f57a1faa7256fb2d6222231523626646fdaca1c60a2a7e8f30f62071546c1e6a1332d132fd9492d454fd5e879a0f1513279ad45ebf63a9507b7e84a5568d6083fcf72d12d94bf48396a2ad828d13f4ee3622d3b7ec75332122e22c42aac5593b4cbf63a25ab53ec691567dc7622f709ca5ab51ee0e2a4b514f157992d05acb5568d60c145592e48d4e27691247154c821aa142ce45550b15889091229906d1fd56475168583850c544890a4548ec9c8ea1a8545a9de62ccab1162468b0a63bced0aa7091a1435af69e0f33b3ba5dfab1)
(br 122
(k 7 12 0xad40ce5092f4799fb1d1e611f239cc1428cbd848425e683a351d102fd53ca47e96b111234760e79a224552111b395396a41cf384a843f4d25a8b582b049685fca612608c11fe55c55093f911212bf222f748891b05290c191aac96a2aff5187bc756a2771d08b9b87355c8c91a0647e97297e8839571d3fc40c73838919cd037eca64299)
(br 127
(k 8 12 0x4747d879c55621218ec6d220d31108a9f5464bac5834911b8b82b5232d484c17dca42f62a1ae5a20eab2628ec6e2e2433b17a58c6e4a12655c7451ac56a24c96c4449bcc96c6df6a923a5351d8d895107a5a36a31222529128cd2bf968ab2929fc6c5fbec214bd3e94d3486950d2e2a234838559668d2b4e620f2d2b523350e74d13f126738dc7642991465694228cab6094b24a79ced322763ce972d0569ce4246c4295a59ced7e2ac9aab6968d9491b0698dafe3a1424951d041cee4a6948afc8da8d7a4942f66b0723a93bcc94c6c17a852a4832ccab92ced6309)
(br 132
(k 8 13 0x2f483923350919d94646d0d12763d1d622647324450932879abcc4edfa2fca396892a3693a9ebf236a34682bafd7a0779dbf4818ad1967735588fd0ad46c8446afce649d2b41d1b236fd14e5188550a34434fd9dac44c865589524951b41d42bd43ca493a765492b4ec9dbf45ec1ca97b82f6b32b4d45195242917370fd55a373b588f72364edee993981ccd75b1377e9e6fb06322c49e4293839e72b17e7b8f77e9e73b157a28a12f66e0739b9739dafca2a6e39a772149c6d231d)
(k 8 13 0x4449caf458894b04f341d1a5e88d0b6b12967b56cd4103392666a1465fa665217e9f1a41a5532588cb49c9112f49f1ec569a51e17ab11ec6963853e5a8b94c143cd07444b4ad64e11eb5818f31527dc44444f341d7e495630320e88bde8a08ba7c1c3ddf71196895c0e4240d5b26efb08f7bcedfa4442d53229c99918b53ee22bf099ae824cbd4bcdc3acfdfa2c495a2d64276a727e9da66462b4750ea39a769949c86371d)))))
(br 121
(br 88
(k 8 12 0x5aa7260a14a294f7f8af8eaa49c952988ff838bd2462ad7aa92d47fb060a41c82a0ea92d63b27083ad5458e8a2a9d722732529c18e4683ad55f0302994f292769fa530307d3dce55e22c4e6468725646d170ee4ed654394f23a7a1422cee4c54f035cbf42f47fc34fda78ff5f92945c42bf440e5240d7f2536894c35824a4a28852a66f1d83c2449d5611649d3ca3a8327638a314649b1c9994b93a7c24d49638a94f9f5fe43486d04a4850d243cb2e8288bfd0e053a16d2691fa3e91b391268688d24d567f88ea85027907992aa41c66695a7292c255e214931428b0f617d26af11a1e52629f4d428889b516a71333f59629f4d4291136a1d7315)
(br 76
(k 8 14 0x17b053d51d0bd2366a8ec24ac9050e643cd51a4fe3a1eaab1ea8b10ecba0c541fe695191d1a454bd45da460a3d4ff5f8a343cb48e9ea3d6064164e13f051227aa1c4890ea39688710ef5146b97e88716a5dc142f64a28e5a8ec260e28c7310528cd239bfcf512a51ae423542878a944849ea2acc720e73152ff2e52a13783c244569eb93d422291c6c2465a84d2cee4fc9c41e128a91d54bfd4648c4893b390732ae639a5520b651aa5ea3fc4f9772741c4eb1d232d20e2b58e5cc560a46c2369bcee5a7ea129105daa65a848919772d48bfd7e424c73f44e9fab90c73e93aa9439ec5c854a8dfe7e8ff4b4fd08dd25faf5888bf28c7d1469d14696d9428c93a1d3a9f09fa58ff51929176ff5fa366a27c7aa3f5d08d5cc540ee9f21c9129eaeac2697f89d7acb60ac1)
(br 94
(k 7 11 0x9cbd42fdfe39c241a5464fd7e11d4c57f497e8af27c5793f051278391b7aa8e722fc26a7b9b9eaa317e51c1e1291093aad3e27c7b488506972742491bd4534a6cb696ff348ff31c92c1c5060e24ac73dc9c27dff158287328c8310648a7c579ea849ed7ea91070fb2fc555e2a49d09d63c560a11e1bc6541d0a691153e91549cde53c8ac9df651d41849ed46b9)
(k 8 14 0x3d436ae48b8f62bca6ae4f5a0a0511474608659eb4127335535728d17254886a2a969fb414082d57254d945c8c72d55341889090da5aae45a97284b051a173111153f68281aca1c425521b5722e5024249aad51a2bc7eae63a9505c953418882e4a9a0c44d222a6922ab92a63a0b284a1cc146a8c2bc8729f0711d3aa4ac754854bfc8e843ad51ab98a851c549d11a8ead41b4d2574f65054f8eaa446b064f0515284ab2103154266a3f4b514e9130493d64a29225aaa62224457ce44754260c252a2123d622c10a5bfca5c9e22a9518c112d22291bf522609a48a9ea8eaa43051b095f891ce43d672c10ab296ff93aa60a9f))))
(br 94
(br 127
(k 7 11 0x4948ea4b1b1291a5224cc65bed7228ccb25d0717e518bf8da0e690a392aad5228c9715a46d7eb32365d92352d97074ccb40fa4904fa8cd212e5198ea143985321431b087a7b2c55997075c834a8cbf1465fa844ce0f0554c54599274ed4b659154763651d53055996879ad2e0f09)
(k 8 13 0x24457a3a7aaa4499152a4fd559153f50eb9153251153f5723f5ea17f3b4993b0bf96c9c7bbd53e4ed254b5153f48a9fab913a43e2a505faf543a644f8b910efd9dbec41d2214f91c1c7dc457207b4fc8c4986f918f6b91274f8972cc2b64e7b9d851a0e3d4f73349646919c87dc4455a632509dc9cf649d2f39065a765688727deb339ca4b230871ee464e487d052555c1d52152af0a7c8d960c2ab83ae62b0524632c972cc5694683abc4ca0e21c4ce0a976584c4ef0d13b0551ae67227254abc33a36838876588da734f41d46b98a848c7432e724e6763de3ab97e865c344355a26b4b65a367eacc518876583f90f590fa50a4e37152522ae825062a5063a4cc5c9574b9ac1e1317))
(br 127
(br 88
(k 8 14 0x4450732c8899683aa455a2265a0eb522232d05496ba32c32cfb94a4451a8a6986b044a50a29e9f8f294d75522d4a2a7ea98ec6c50837a8c876584c9ed251224f932328c1494993b89156b2d079393b1f64cc6c8b8a14cc1d2e0fb051970d20e65c7553211293d8869ee7649d3b65890a5e3608736a14a9086a1676bf15ab3152276bf2b50ac19282ad1a32d5b4b10a54c951d83c242fcad15ea4c76362127b0ab5aabe0e132429093695228c9941cad3cd043ccd5962344cc744cab62315)
(k 8 13 0x115424a30992a44cb065a8ac1425c774684f8e699928949728d11a8e93e9965a0f2120e41c5c9524ca8c5aa4a264c10d6a9a7c165a28c9a963a094953e0acb4962a132a6b2ca7c1e432311a23c34a8d324553525a90a132924211a4cc852d608b98ac144c9158bd3596182b52832d0cb17254a8e2e2a56a4cc562225a88888cb682a914d05f5aa362a908b50c34196ae47a94211acb3d64253c1a4c34196a6406b50a366b0983d2c94a22424b92129925aa9a0a3a4b40d72d4cd0431d33291325aa2f11a587d2e44cca431c3e9724ca5e9e2d4999fc76431b))
(k 8 12 0xae95b2912351911609970d31c90a2b1d123455468389f65abc5199641c49b2e4241d11126cb8aae428c2d6468ab2c8ec1c8888f25d9683aa55e43c65a0f2d07b28ecb41ce7212d49190f2732365a2254e0ea90f25488b349274b4909cd32c17a84c8969eb4b51c1c25d32cb0f58384692f1711746c55967920e25d9641d1729f2351aa411e8d8884396124e8bce51a5f1eab36592d0ba2fa34a0a7e96c760eb50972e8ea4b5321fc8719697242879dcb5a0e8b12e3f95d3bc5c4391e1cceeb546b0572ab))))))
(br 122
(br 136
(br 97
(br 84
(k 6 9 0x91afc53a8c91a568727ea58ad4090552856d9c2765e8b4cc849190595c3c22c4faae461b4b5a5bdc4a55a28aa143d7b09)
(k 8 14 0x5dd2d0f146878a32350515344c3d3a2256b391059c97659c8ba58bb52d6b2116a21483ad51a2d55a2ed7b09296459565d91f44cf715b233d8673dc22cc2651ff415289fa7313157230f6559174b67bf427e4626e7f2d65611e5197e33cdd073dc90902a7248870ce484bf91cdc91bdd074592b54e1f150fd8982164739147158e8b516b153f42c8a533a2e561172b3f421e571579891aac5390f2b878a514b5728e83a3c95a0e7706d4690aa75dae42965dbdd6a10e1ec836790d19d0af79c843cfc5f9561eeb72317a3de3e19e6f4b0675a84ead50f2b8a8b92d3291ee2268717af72f92f44cf73dce5fa4fc9faec8a956adc8c949295688aa2c732ed324a4cf2b0368cf21d3a7b28eb25f82edfe9499ead3f4cf4b90883a15211b4369293cce64d51e1b556ad14b52bf421e965daf612a1))
(br 132
(k 8 13 0x43c98c7d27132548ad60d1c07336b044faa67a0d2c156cec2ac8da4ea34149ba768dafd1a4a527252bf0c74a6570556898a931b4adfa43c558ab4693f2b03da64a514a8d27eae29460a7e6f1b9ebcc264b90b59b9567d1564f94a1d4a55c905489b67a0e655d2c23cf628557130ea4851350cac489422ac734fa5f3b5683da771f28a9ca4297c4dfacf0da25c6d4491a0cf0f6f351865236734f95427ce621e36614c8978f628cf74f99427c9d9ec87a1eb62acc798c15524bc5f9ee9f11b4f9ef6913e196358f675979e621c39afc4fbde77410e6438bf28d267993e8d1e667a5e44cf68788727c47972639ee77054888399f394c443c5420c871fcaa990f32fc95a7ce6146f32269f25e4e62a878d8876398542bd)
(br 90
(k 7 12 0x28327132bb27254c3c4c9529f1724c95223d762a53eff12745516234da21d02036d350d3f50e69609521fa9ca2a93b048aaa53e5248123c9f2468dafc46e7a46dfa874cbcc25e8144849d163cd0ea728cab12b8aa4e9f24e8a84e95a8143672a13488108a9fa9ca1de669142489272f475723cc9e95a7ed2ca592f7e92b8a91d93d2493a722569f8a889a7d2f7ea04a58fd9793e8ec8532cf)
(k 8 14 0x13e43af4ff3cc7b8f333cb63dd4687a7413e5b28d9e8509f2367bcbd7a7999e911fe272a6c9d9e24f6527a9f79b0452425cbba5d548e8975593f3d7f822d3e3da759f2125e4f90f43890cbd272432b6783393ea37f849d4687a1de71510e46d3e22a55696194a19ca1e5e44d9e19c559dc97a1c971769f7f8771febf27cb293e8779bf49098213307294fd102236925c9431513249d393f5153491b4fb04958a545443b063628d0593dade6284518da63a1ac112791a564bca19d84ecbe972112fa5c54fd063cad4b9092f4ae2a43443543391825685b4ea643693a86ae64f6b67a9c455e65e8fd538a32fca72940d2f345889146f33eaad8222af3036b05e6a75c83de7687af48524e879fe79b052109f3f946879fe1fd0f1fea379c540e6599b85f90f377992f27651cbb2ae97217fbf53341))))
(br 132
(br 121
(k 8 12 0x13121b0745428e7b41c9eb064e4bc23d17278aa6441c93b3d4213d8399e60c9c4f6621f5831b4ccd418e86cbe2a28443b06360979e4bf56a8449cf646d3e10f1b97b066aa52764dd1b4c84797299a094717f3523693cbc28e4f414884be2b5928f3123693cd44bc5198f278ad0542bd1324f4fd2a662234a50a32c8f29913252aa4e225b0714e56b3c4ed7e1536197a7a1472719c3597ea70e687a5a952241c9a821d9e5d24e1a8d046a166a990bf56a5a7e85390f4b86a9543292626089ea444a53d4ad22cf17a4c953310f651d5633ca563b064f05)
(k 8 11 0x95c1cfd2b43f6623f43cab6429904baf6562f60e05512d073c946bd9c897a942f4a53c946c356a844684bc4cf651899294a3a56bd9785697a509ed2b22e0e7ea4448941449669888995a9167824652244cf63ab49882e5293da45315ea665e10e4993f2710f2a51e63cc44c53b939214c61eab658a91526d0d23694a2b70f47ea6a3cb43a94a4e52d34ab45649e9d4a58f87b27c96d4e4e25a751a463c4e724d4c72e49aab435916a597b3d8305))
(br 96
(k 8 12 0x485391139c92f90a644be42a508daec8dcd53225e4fa66420bb27e429922a3c9321bc3e9e4b90fd5da6642a5a0bfc539564e53e23687cc40faab2e61e2e4ff8ad053221b2f08aa2d469797e6910ea926418e43bf63618f2f8ad654af314d8f8a91e769938ab87879a94679568913ea9868ab0bb4f94a22cb5559a45295327e66a92665a27491a1a9f1478984f64f6f13aa92b656ea629e6921e8f2d8787f22c87a9c5752d348814fad646ab1333a92f11e9f45853ae42acd2c78988122e1acf9c89f5043da644c91f4ad3ba085da24a92653eab11622cf64fb3e4305)
(k 8 13 0x4e446ceaad0ad4094b0732c40e5e157374a60e8da64177076189f30d322b483b0c3894665aac46d561572d3aa663aff20e28cad2764595a4e9269932e5e13e5a932cb296a3c1d5621a7fa8d2f10d3fe670761c1426491152ab9c9153f42edfa48a65fe4e5152449591622d4222d230723a47522fd67903067c760a19ea781a1b391161b5022668221cc728c9798e51a9c9950c5420450a9516142a5538a14cbf5e645451ce4369470728a20443946a18abcc52879408a71e479a8c8750bf5861235ab2ca7a82a3c1c3f63a3f5762d5560a14bc743faecab4cbfc7b8ce4394e56d4b12382ce5461164994624d4f1d2570513a99838459024cc75fac320608d45ca486c14565171d252829138e9ec2766a25a919492b2ac91a2e3a998382468b4ed331d7eb3e42b9))))
(br 136
(br 97
(k 8 12 0x4bdf6146459a456af696cf0e622e965da945594b868b5434ab9c8ab84a52b10bf97a562fd2f17e89cacd24ac5697c47cee569ee720489dcbfa5bfc52e561245ea457f31948959b4bd11f3997620c8b23e96a584a8422c28cce489fc4292240a9c8732885117799765f1055894a8b081559770f9e89145c246971f0a31ed23233b86723c4e942511764e94e484a723d426d11ea595ae45f92b33a2e3ed2b439ee4f4ad52c47cac3baae4611695a0c4acce8f1063fafc2ca8232942a752848e268f2fc67094a2e467724687156f73d9492921ecab3ee7e47d554c45fd26977d0f627d562e4a3a73297d83586b42cf43d8cead1febf08f569315faf697671299793d8b93d91a2d9e99)
(br 88
(k 8 12 0x812f53917a9913b44825df73b94a9418f474ad122f4ab256c74c816a8943aacc71230d9cc4c25d3d12f2b9c8498f65292efb9488a9422ae0b170f39dbecb544abc508c7828ab2aa979081575b44abc2fe6e224bf9894b51c55d6e56875ec244c9224292e4847da2ebd1e8931e6ab1243e9123d22627643a2e6795a5c5387a1ec5f08756cce3dced2e91828f312e79cad42b922a26290d553d505321323cd733d4a62e4dd31262aaa0b3d262bd09ed5697218484868e79a256aff)
(br 94
(k 8 14 0xff2944ae5eb92528e889898af28c932568725c2150e4ad2e915cbec4392e1464b94d0a54d2f4492b4bc97d15310449ae6e5987b1ef3b3ed136791d54d2b44c9bcbeb64ed0f98cb47b90f98887a247990e8f10e5f9ceb74125e4f93b3dc152227c9721c558f61ee734f83d8e69143a722457647c4ad0f5b4b8dc2acbf4489f528bf27d221fe3dce7374b83dd1c338ab9697f5b43985430909ba5c4fb3c4bdeeb38488f0e67ba5c599aca32267fafd220aeff2b24acbb98873a4cbc399ef1d0734ed27410e6898f79d9ed4a24cff04ba4e572f226519ef1d0e69da267b5c84f89f4ea2451d3e4261ebf14a2129dca489a135b4bcad0e99)
(br 103
(k 8 12 0x9f146568fb52d1b4ed4e6912e5193d28d664bc90c6d4e7527639a964b92f82a942c8d2244a509d5f949569a42d68e89898b57f834ab4519564fa2417e9f3992e9109f3994934a9612c11173ee762ad1b4eca3a5e9ba76fb8e8978879bbec4bd219bd2c4389f31cab7bceca59559ea929dc6e121ec4faac4754f1b15a8e90ec7898a315a7b13f4de431d7fa6416b2f4c887032a9d02126398d645995332f1ed2224c7d96a8713b32a9de613b4c9567dbdc4cc863ab9)
(k 8 13 0xaf23e63c4c27cea225493494b0909f9d91747cc7898a51cc52982691ec9f48612991171ed76b906b1ec5f92ebb29615aa18da7619c975dd05320bfa59ac43b2ca9949a0aec44a7e2e17e6b22ebb32c4f4ea4c5431b13d2e93d224cb43cee12141448adc847b848734c860d2d13414d2ad1414baec89c741831744844b061228d329f55bfc7fa3a8488ba2445d1287149448892850f09608691ed1d5c90512b4de12bf11b4de127b4754a2fc7fb048da6221c8d9cd83094f87b0f6a523629e569b937b184509f95c14e70917f1d4ec31c9f828c72967727d462931b4dd7eff12b16452e568dd26127fa1d32f3)))))
(br 132
(br 127
(k 8 13 0x1075dccc569773b058666bb83c5c50883a54bf4853d5dc6c9993d9d85d957078b93b4cc49a773d8da64559965d91715b1fa5a760a360aac5589ed2c43ced9e990a1a58452549ec8576a5a384499e60a64658e22ed22608bb0cec350a95e729125488a5508a4a865e90c740ce4b8ab3bc7e9652c2949f3da5c4baee660975da943055a5d8c14faae770508da7cbb4c846d4b3992e790955d86ba5cb492a630548925474979868eca542bd26e8f9964f5418d85593f3b26299931506776f30894cdd2f20e21c6badccc2ac9f9899e59cec4f53179a3a1b495aac6d0a12a5e942bf0875097a65a8c9ea0e2627721de6069449dd5aab18247e629fa5848ab4485658d9658fd548dc752eb1)
(br 130
(k 8 11 0xbd122cf122c32422f6622ccf314ac314b8fb3d22609cc5994a30cbd988cf17a44d9e6f10e4ba952260a3c5292e5990f2a6a3c7c5292f2b98a4207d9899f47079a1d124ba4d6247c32d128711647996a560aac1c54a9092b2acf3988a3932ab33c96996a56086125ca39273958b1c2ad2a4c8cb33cbd4b88baaccf30c65ac42256225d22bd378bd15eb10a32bd62559ec55b04cfa38589dc8723e87cc45e8671c49122562971e648b3d261c5212c44f562cb1e687af54ab9)
(k 8 12 0x15643a52a115741252588a5a0acc588875090d142aba0c1c28e964a6562ac9ccac3baee0e4cc55c5cd1e432b05dd1e43078eb0c9d8c1969262ab3b5897a4cc58cec1ce424bcc325a69529622c57b4703c946bd48861c7d3b276bd58ce65226efb2931b14b3b09990ae43dd2f7d839afc49c8636484f79da444867630cb95eac63acf046e93414c9654bc3995f415e85790e49ca56246cabca4216524a5960a742a4e76b125e9da66a3af66225421e3612aa194a6430996b160829e771b08da6ebf48c7446d22bd0a727e7646d7ab16793b24a958b19d91b4365f650b1678bd16260cee361832d8bd6421d426592d2bc21d62cb278cb1c434996913042fd4b34986a139850a9c60942675dca49d850a9cc7a792fa486117e739bc754af3)))
(br 96
(k 8 12 0xab09932c69988349973b94a9498a424a5215dae452972294b127c5cc16622069d9734794b3c8197620a692c54e2ac06b6393b539a51643a9410ea79da65724143d8a197a0a9921e32d0e2528aa2c349429963858a0b3b13b1a4f227c5f9a4ca53e0b0317ea153a9662f31765ca821075d91579d053213e6932d6213e5d9e6891765aae447de699828cf2e421d9632cf25ca9432c7d2069144ac4559222453e2e57699908a32c44bb3c92a2eab17e359961ed9e28d624951724a4ca2e7555d1c4b89755aec0ee43aacb18b8a314243afc518691cd56774cbce52ff)
(br 92
(br 148
(k 8 13 0xa124450ac4285631d0993ed02266623ed224749929d564ec19c979dcac4ed560cf3b49c3c22e3a28e1e3394f0f6658cf3b499e44387b9189da5d0749a4563051338e837a9481a7650a6576ff1029094f4ed6222ebd2c5050b153d1d2220b3112e42ac445840d4a799dc844c88558a463acf11d8b94e24c4bd02a76784ecd3051024eccb7d845c0c9353da422c8729d0229e627908b21c19e5ea73ca854a20ab4cc467a44a14c8872bca115e4ed0efb12251a642592632d0e43452a463d143156399e8b14f1173b3c93b10a8ad3d42a758bcc99a9ea5a7241d1720e8b99e5641d7609167ce482a2e83aec29e3e8bbcece042946fb8ba0f1d11e43bcc52aecbe0ef0348d2b12b49a5a33c3bac607070f252d2396c5d1610583a441d8a655e57310be4ad4eb187879a1c23c67408ab2ee0e3694aa7117a5833ac499909dd42c3)
(br 144
(k 7 11 0x61a85fea50918b9feb1117265266594226562265563dd17102a71033d903839dd860e29307981ac43b90740d1624c9b9de769967c7425d7625645e771d5583ed2624d4b1d67883a4c2ed2b49a943da65861dd071169d84ba7659276cb49cac41e7224cc39585292f2b9d99c51e0625d03499fe2626712e7b9da456305)
(k 8 14 0xbd2268d850913968a14ba9576ff08d9ed2f30c8a8d28f915658a730e07595287b0773da8d2f0eec35e8770a321c93142a78d87787d348da3e8a88da3e770eea781d6562f3132659765e9562ae2626491588266b6c714aa7798a7cec979ee58a2d9e21e4aeae671dc40a9c9682ac8b58d1e07071075597641c7745bdd871d1123d899aec206659274f6388153bcd4a1dc2063aa7176a987741e3ab5558670f6913cc81a4648d3340e3a8b6789713b3388724e1e79922995e88b25c932069103ca4c9725895a5cce48a044888b4c8971268b33849a2d969512e1129724532bd5891f14f0311629e563bd248391f3ba548390f43af58705)))
(k 8 13 0x2071d4346188dc0e3acf2629d9122be720ad9da94af63c145693e48aca4ee0a2850332e3a2d4a3da4456c6a3d04576c640e8f054487d244819319dc151d4cbfc499560979da4cab828817994f4ed9e40ccb1271d09332d8f3b17e4394f21d3b53849a9c8aa2cfb63bcc9d83eca7419173b81b3d4a2acfb0979dc1431d2a529238b915096a553863d3c42cedf6f3578912147914e459264909322e064fd477d91f45e9620ea11bc93116a595a465710a454850d6538ef033c9071ecad22a83a6267215428123e95a2e3cd174091d10367a0f39a38f3ac8acab646ab61824546244f665c8d330994bcec264c33d99647d474b0bd2851f32e969da07470f6494998d93f51e071d1228a90a297234562e1dca333c9121d3245c81a967761bcdff29)))))))))
(br 120
(br 94
(br 103
(br 92
(br 126
(k 7 11 0x4bac453e369d8930739da5cbf7d8b11ea992743da548297e854d89325c9521499258f91633b33c744c8c32645f91747e0a4a9853623c37a6c9930d1712afb4e87d917aacd44dc744da0f3912b1958a448d9377da7629e9b07f4da544dac44db0e4626a992149aa562f01)
(k 8 13 0x7cc549aa465289731c4da567f49c747aa2a7d8fb8e8f51ef159599c3ee6a7aa447c8ff475f63e51d23b3d14b2f8483ee3a911224cd1727b098e858c251780cec5f9174d9d48ebe50a09326e2b2b0872c53b9aa4445d238ac044a89b2cd622633b0fea15fc743fe3a8abe5331b23627b1b4c91b3ecf623c26e7a7b30c9eaaa9918efb1364553d3ec4eb0d1e2ae9722ac722a7a9fd332b2c92b414f5257150c3549333d1324bac4ce1627b0f69b08fa732f4f4f74da3d17136499453dcc747becea1873d0ea0eafb8ed548b9867dd142653a9e8959373958cd43d9870511d17e4dcbd32f548c4445e0226250a4c61a3e56444889d539404f624661a668f0f523c9ea2b312ccac22e91a64fe45d0b0109a05f2846f2ecd6d63dd0547a453707))
(br 80
(br 96
(k 8 12 0x253151333512e41936106fb4f92f21b3b5da944d8955d87d46c9b51bfc16c9f256972e8831766b52825cc741975362944dd2b8a92f1ee6a9b7b8464ea41a027d13580a6d460d7470eb391ff0109b1f62b2b43c243a94a0eb199788ca2e919d546445232961a5ac91d6c8b9178087928c9d8cd2c97aec2526743a5f2b9a92b26663d2cf71365da572f12380a8e2ac322a264c38c93925e7d22a8093e9906b4789b43b0e464bd1523e4be57090c795b0e22f5)
(br 131
(k 7 11 0x3fd231fe7a87b1f3313fc26cbb94bd4c33308aa8d3626c4da8dff17046d3735137159889b2ec5dcd44d93352d77157f84acbb99c55ea990a323c7baecea529172ee1a51c58aed01203371463dacca5a3640656879a87b1464c637010fe8d87fa0c9b99aed2b8a8bb4ac97a57117ac245193356cf6274a313b3924480c8d36133350794c8cf1525ef595858cac58ccd76c3)
(k 8 12 0x2121d5357fd2c8fa2e91a6c47e128e94b7f90191bd426c8eb0e1a56c9ca6c9aa8e9cd2e1214b194d41f7356187dcd5360d64daec4da0d4b1d1864ad7e4c5371523a949474ae1207ba6cff2b8abd5332f0ff4cc914384dd372f122878491d3fc8e88ad3dfe7d155454d24891d4dc5c4e66a4062b095185da02ff2947da127fcd42fdfe1fca34d92f26c3fafd4b1d10e23aa5202875f83fd014c4ff17146874dc55331b23a528a511b51bfe2e21b1d7d92f2c44da571584863cad4511ea52328188f7d88f95cd4a4a571561843a5f2b0a397dac4ee3e1394ccbe57090a39188f1b4c795b0deb11)))
(br 74
(k 8 13 0x465391fe8e9f31b2363d91b518914d977071ea7f9f2c116246d3e5187ec74f53d87a8f57fb048da1a7abf5075d882a1b3946c98a728ca527cc1c489394a4f930bf482a32949f2c14dccc5989f4754a1faa52cc7f87540636a33584891952bf420d4ac15d842c1c38bf41bd22a32622c632949f2c14dc5c3fc3e5fe3e63a918d894a94246024cd3b4be331d7ebec8a89dc6e0259e0e4ed237e8fd7c93b1065dcc54a1f67ccbc9ba2f1b2b28b98efd0fd9da963a20e26dfa8307f58947012371d2ae3f62e4ce0ebb7f8b32ec609075dccc41e2a7f27283a8c13701919012ee528ebf5ea99)
(br 89
(k 7 12 0x27a8a9f31b176489f30705dbfe2a4754a294b11f69d0bb9aa3a7ea64ca51427d1d4ccd40f248a64a39aac45da0f153ec6451a0e4ec9b8b8fd7d88f214a384c340a9c24ff073f47da12854d88bbf52226c8d91746d0b095188ebf452c8bc6d47150ce3f50e41cfa854cc04838488939ee7711848bb2234b2964dc8c8e8877eced32f5)
(br 95
(k 7 12 0x8ea2a7cc6c51923070918884ed22b1295154c91146d461fa751ff151fe8e91d7ea94e31914613b42c44fd236a34f8426368528e3b0d22e24e3a28dfe252829314daa4a3838c31f71d7ec047e9274bc48a3b335183e92497a236709f88ced32f5)
(k 8 15 0x47497c550520e8292f8ad9d3b20af9084a3a8f28d5228d622a4a52749f102bb4ad823dcb128c639ee5b23b3721d322a4c128cb11d483a2260d1430c913a89128d63350eaa512f4c8ffa68bb60c54fa0913ad545da467c9ff1525e518fb7bc74e3192669d83aac672212424b2294e2c14f888a5ea92c440858c5cca2c452cbcfac103fc5e5e515ee715d8fb1631b25e52a468da8e3b0d11d8da0e2a50e7b88aa641b43f9f66a8ab042663afd5888bc6c8ec8c9a8be651328ba128511b7f9394d62e4749cb0e46755191711761b04619314e62f0782c045183e8dea3488a5184979f5822468e92380a8c1023ec465627e46c161880922a312b52b061220f2f0fe8709f24622f7101474fe23b331fdee43a8d32f5))))))
(br 139
(br 128
(k 8 14 0x1670529648e6a48ca5ace0aa310a4a92b4ce2a1eea5a6c950bb30d423dd6b4dccc2553e5d93b599863dcb14dd5c52cc34da8e6a1861a43f93b5dcc5373982b0442875518992157e2cd2a2b4aaa14c18687f282b10a62bcb9569334c536a326642531474fe1335549afc5da569894921e67598ac6c176c39985990f090b1aa8d655976ffa59354c41feb32b0c32ecce2a04d97243d2e6aff09b2ee66c307f8a861a6cbb99cc60b0709558955454067aca1d1a1f66f0cf3b58cd572142838a160cd49a87dcd533acc558646c952fca3276b31364c8bf267595cc563afd)
(br 138
(k 8 15 0xbf17f1b256498b35dc1c4d8bf1827ea6d3e1c4424f960a6d770d2b22edf22ee1228c4f9771b1770798a5421d462ed820418fea54f90e61b04fd9592f19c3fd313fa642567f439eec123aa34d846cfe9923aa35f861a6c55d1c849872b0ff3faee0ea117e3ed468389b85fa4eaa98c6e3a0aabe4fe88a0e8512e9991f285311f3553fa6425ca4aaa7f24cb21fc9333bf656b925a99a5e46cfb9b8931525ca127518684a86562eca526ca29fa6713655a8c295372f8f8c32e4bb088a6458ca5fe6192b23e9b236ab5c9fc8393641e5620f4d4de367da4eaa2e5090935497246e134125a2ec49c6e5f59868296999fe0a7b92958a6c91aac99aec889fa83cac3f9465f87fa129b58c6e92ad)
(br 123
(k 7 9 0xf926b190a3a95358c84da7c26df29186c449c8a1272b95596b1724da944b68f117da8c284b326cc38c8950a530a6ca2aee1ac1051c4e46598c31372f5294d2cc7d9194da963a0b1a2d34a6888a6e8ac10b19cacc4ce9aa586825d7261d244367248e92611235ca7248cb3a4ac60aad)
(br 148
(k 8 12 0x60a0e4bd2658d54609fa41cfd38aec7ec7444507aaa6a5892b25efb49afc48a3a58976b311b3f63a23a7f5d81626761bf4c128e8a1468d2c4339824e546c39a85db0499a96a323a58c6c24e366089351be4559763fcc399a362c4c39ac1eaaa1055526f9979318d9822ec8d2c444d1baa9555dcb60e1564ad265dd15fa950ab48d36618ff30dfa30489a5c89acc898b38ed5455a54979864be3aa55d91b2aaa2beca2c1c28a93cbdf650a9526ad)
(br 143
(k 7 9 0x162b328c51849a64ad52cbc5994541647110834e53621a9b589451fd3319c899057fd5c415360fe9b4fcbd76c112ba494b54d3b13e9d2324d972b159959232ff13aa5609395649f15a565365cac646fd)
(k 8 13 0x226a10ce4c519ab8f97e89383a5496a3a305072ce0aad021e33110fa4ab042ae97079a8888ab83ae483966ad8286b3ec61ab44393561a847d895be4d6b97eac43f4c18c8828c2c1868fd1fe89987070f289b054224c9f4a87f98630cef0712a899fa8ea0a1d61a975687c9557ea6c7c860c14f998a5420a7ca0e7ea6cb23f47ebe4d6b914660a3a183557e9073066aa1052afcb91869b4287c9868ea6d4614a5da6d830d4e841e6a7ea6c60a0e475fa951054747cbf53648c7ebe4d6b920e91a3a55483a474982ab484a0e1264cbe63a2467c8c32e60f39465faa11365c95a136ad9184da8df226a4295a5dc260e226848a325c3e9fe8a9b60c356333))))))
(br 127
(br 128
(k 8 13 0x177050c391a8c14b849d5462af094a9330b13e87d61c6493c266a4e430e97197a85095b332961f64699a8e2a26c999873982b0427b1d22a59cd5f626afb8f8b33ed1f26b094167610e63a6646cb1358c9154c9350d65d8fe51c561217e29b4b50861d35534d94d5dc566608d20ab14dccc4cd362848f35b0e470705192a7f20e6b2ee9e41e667d8b1262bf084a5ceb3d8e8fb53d3f4c4a6a3b3d0875fa0f338a8870fe35a8c5fccc254bf9d8bf50a65eb1b)
(br 93
(k 8 13 0x3d44665ea1113509138c9137aa3c8c9f6cb25e14c831868f89ab44a9421f4a54555a7a919454249f24751550cbed211ec132c7da763ee5eada29192b4f515ac37e882bd4ad9983d6528fa7a99232c3056a94f98d89ebe63b33ab99c509090a197bed1e07997a8495226f5115979f5824649dbd42c6327aa85321e41eb39468ab8ec4c84a67051334ed1b48ac48fa32212368de910999e9f48a284991e69b2f56a5c2d3153f84bcfe31c549ec6d134c87f46e1225e3e93f96a3d862b45a56197a26a11ea4a8589f55a2c513509fc468f99e92644d3d61a3e6707)
(br 88
(k 8 12 0x3ed094747db2c4393eb3083ace6a27e2a7d252849f24260e2bc839fd321f24e6127f1f2916586b424fb0917db2c4fb0463a643bbf63295123619f651e124259612e36c65322123eb2c4cc643e9864cd562a25e8dd548da32a332e3a043956aa990cec37ea84838cb8a84ca0e88cf465a2246eaa998b3a39232ce3f354891f13248d4626e0e48ccf0526619e3efd9c8559f62ce368513650837d55f2991fa4dc7ccceaa46e7a48cb39ca8caa8759eb2e3ab92aa9e9151473d659f65551f0fa1f5970522891c741fc75338fb1504f9267d8ab2c8abee6e0fe9b20e0ff152b9f566ad)
(k 8 13 0x1969528446ccb8eae413295132a14f8255725099c9713265b1e3a9b12a1f499425425c8cba3c1c28c9b27e6611eb96186720c9f4cbd499a124c9860ba5727cc34d90930d562e5294244fa6596ad14a8e9f2236ad28531849863d48ea5ea1136ad99850c451b1428d9971d097c754a4bd2ead7d87aa64b92b5051fa658fd32e6e3ece27acc48883398e9b97a360ad4bcbdf6a58f9070ad83a6c8490799c6c2b7274dd9627c9eab636fb8aa4c1ad7e7a97265852cd641d36bf13628d7ea11074d8755c84da3d431561865a22832228da448dc7446ccb4887751c7c10e5fb2cda1268751c55f61ac8ea729b1079c93d7ca547ea7217d073e52246d074e4eab920e136c347915136f941d4660a86669d))))
(br 124
(br 138
(k 7 12 0x3ec991868da5e7d0c348c4da123ecbd3e5dc342ed198d83054a4dccc609f48ea269910e2c4de498bb86c265e44dfa9518e1329b1332b8e94748c3e9332f89888cac95983470bb97c36122571104399e56fd61a843ee223ed4f6592f1873726e44c9397d544da2211f2365cf63a2128724c559271b12e43833b0cb0c24ff110932c8c333bf44250e5590949b2e56b9)
(k 8 14 0x65cacfb41c98c2498c6c83a12a111d4c88ecbdf661c642371d7d883afca16191d43421a8741d86a111b48a3ab910d47572a50b9839fa8684d9bc9f24e3a9520e13e9126d2a474fd257075cc16669d1965086f24ca346ccb2aa4267b115c8cb28b118c8c309526e6661c6446666b97e832e3a899bc930b33389b999073ec8c93a5691893266fd32e3ab98291d49c4fa127dcbc245872313e26cc327cde49c65c75263f49f23665c76473386ac44c865d1d2f7d98641c83997338683ee5f1d222a3c4c44ca3cbd07a2c24898849ec9f97a940fda3a3e2644e0ec35082965e44e8e9f2ac849f68da0e934aaec61a124f62230e3209365c2511097a569ba4d9627b0930e22b9091b0e23198e849c7483c8c2569309395b2e3ab982897d0493849c765f090de5288eb2d2612f4d94ac14fccc889821369183b0e1af7))
(br 130
(br 97
(k 7 11 0x11520e4e507999ef0d020e67074e9075d91d07fb38fb237bbd448d822672383c044ca227e92b83afc14699c8c95c1d620c7888c77ea0f2b8a91d4e455c1dee07d1ec872748f91c1e02b9202137331fc3fc4451936998ff235892b498564ff232228a93d526467d24e9983fa6e5f0d7b8899dcf725699c1d76ad)
(br 132
(k 7 14 0x1153dd5a4c5972b12658c9c658f588c7c94a2a32dee3d531938cb8faac44456b0493470fe4ad264f8935697617658a6a52a7c8724c58a2a52ae45889749ab449bd4922c44d8ad65a4c4a95abbb3cbc5699688849962b9111309765887d47d26ad1265dbd6b612988bd54a444bb598bb0f7176739eab447d76f5608cb2ee633b)
(br 76
(k 8 12 0x1272c51d1ed67115958f7938cb3f5118f8809268e9f2268e87d24424eaaa55689f274930fabb988f70cf15089d551f5893a7b22a93a3a935c8cb2fc439364f93d4ad1e8fbdc8fa4deb2f0f7172b1959313d53e568358f53fc1d39808809ac7b90e4fa6c21e024fb2ece2b4b91074e5722729b7abdc8e8915683d90e59cf572b10f549e0e3d6730124c8c9187b21c9f09b27e3e617b84fb2c27c8765c043dae53a30448cfaad23e91c043d87b91966b958898a02445ea9f5d8165723ea5ca525f3114a4f5727ac4488a5e7ec7d273b)
(k 8 14 0x9f20ea3aac2ee267a8f72c5732f23e93a5e2b4b12ee2767196608ad4051f498ad43501196b947d62404f52aead5d9ef3b1fa83907263399182c4bb4894aad2725d95b132722c55ab93d65e1fa65a7c44cf54d9965dcbc3f4ad4e5362e4f565c8ece4751348c7a972b4a7e52cbc91b2c56936274bb7ab04568b15cbf67625cbb0ad7a9729b196931362e5968709b6095a246f565a7c26d7227cbb1239ca6d822473923efd1ea4897252cbd5a48c8718291bd48ea3e98a46b965cecc3332269191d12658c9d13163235687a936f7173152c44552644d155d85cc552358ab65e2633325e3dcb19dc744acad5cc7c2b5731513958c8d962e42ce7abb1ea9ebdc59ac5158892b44c48e027b92358d3c45493a26b12ee5e404b191cce0e7d))))
(br 136
(br 97
(k 8 11 0xbf1f6ad28a9a8c72fd4aa13d4508837aa745f8a2c8d075c90726e97a474556895aaaa12b6522aab3ae4ad07ba28a2c1e6aa1a3ac444dea26a529eaa1a38a106d95bd60ebb14a328a53e93728a52cbe1a13f237a8a513f0d3d57e41c58d14f529572434434be2c529b3d1491a52f55692d0f694d144658252a0f352261849d91bd542f703fa1e563de465f9073dd5a17cfb2b47e8b16385f3fcad7249c3dd5afb2927ac8c21dfa4bcb163cad4315)
(br 125
(k 7 9 0xbf25cb11424788f56936f706b94a2a2c68e143477ba1c26f1512f1f51d624bc50d1d761431d28b1f44c2927ba2cec4654b2f7ba7c4568e9789bbdc4b8a57bcbc14aa139d1e3a08797a5c5c95aa5087a3c5612129a2a5c2b652a54fc27e919a8b912eada290d52bde7693)
(k 8 12 0xb13dd151074bd7644d458f9132269dc75ef0d176245ee8a8bb3dd152c8f704f9fe47153cbd428d5a4f4757b855a445590ea320e93588ad8aae44766a3dcbb5289da4c5d9eea54555a4d48ec54475264b43dc75ee4bd76a55084bd3b9aac452bdc8ec5572274bb0a1918a11228f0fe9b2ee76f713b276917ba1c5091f4e87f2749b13b3b7b9133dd769f1424fc43936565431523e8ac6e5e4a51f0fe97bde76937aa644ed134bd1fa2811b9bc7d3e47d5612e479cc9b0f361979d62a1eea51ef4926e959270875587f4fcae9315508a511f4b96620e59d1e6ab11663aa3af70ab1272f56858aac63a4e57155c92f0a14f8a143cac25ea19589ecae2a295158fa4c4f65619c978f8a127e26bb23e51e2649c4795b3dc7e7626c27eb73b97bddeb09)))
(k 7 10 0xf68a8a14050d91ac4a398f13089a465f1d4a13dbdc809ee7d8f78985c93650bde46a322a5897656cfb938b12ec4c577033ecce45443546568a350ac58e3ec8c9f686a6c4d8a5869f6ad03d99c5f4d93ea17bcbc97a26177131f62c55a750bb97a2624d7e58a868e28444c935cc550109350ac58efd)))))))
(br 96
(br 103
(br 122
(k 8 12 0x809f4808ea5da2aff0a38ca3e17680d2d1f3d9864ac9f40480bf64610d3f53f2340cd41faa722e5e22d864d9079588b1ee9b4f84a97ebb7fa943e94a4e8a32ac5fa2c4e65ea73a83d9f4a504b8fa9c4e8fa36a85065d89f0a54fcbe761f428d422b72f539d43694e4da7e4608f61d2c1f42e9b5873d0ce63a7a29cfa2ba7f1753b2f95c446193e4b501558a692f849b42253f0d5389ca8ca724a53a7d2a24a4ad4d849b44ad1f84cb50d5288fcb418699a6cb33913e5da2416c7b22cea5dae53b05)
(k 8 15 0x1fe7d12b2ed732d1ff1f17e0fabb4ad731117620f4b4bd1648d354453e4a52a08b33cacbb2229f1b8bb27ca99115665e7d1768d3f90713e874bcbf252959992f25e30ccf2b63a84618752ed727f90712b2ec955cbe42fd76ff998c33fc8327d469d1724f899b0c2fe6ab95d8b1172f94a9091428b40cfb1633b444509362862e4eca188a7c1ef3b88aed4b0d21247e6247c719291f80901262bb8681365923e4a86b0cff083266bb4dcc53a083949b4a91770d528accb51f206a52025dbfd2a21c0febb96a1aa508f30c8b2965623eab3a848d872d47e0245d032671f5da34349f261888a3e47cacea07b98a3f335da7573050999a9019484ac7e0a0fa9509a9f57e40d2abb7f8bb4049d29d864645f85dca52b0324a869a54a06b9a91f828bf263054e8994a9032928fa626952aed72fd))
(br 97
(br 86
(k 8 13 0xb12948a8f786a144694aa114a94cb43d4bb52827463a862b1307550a8e522150358bfc2950d3d525538f522f2f14a2964a495eb135d8539fa4dd172347aa042e964fe792967d9ea4e94e4dd173fa8e2a4a4558a4c5c3eaae8e3ee5325149166aa7dc550d5888bd15150ab91a5ef51361f4f61e54a2850d0fe3bbed1b257bc444a4da22d524947accc4be233d24e8aa67552c85ca744492d99a02452269192380bd51e113112945da0688ae499bd61b05)
(k 8 13 0x7c8ff3e692889f4888f94465644576b913e9998ea10b98894211ef917645d073e5732d2527ca86661f2b92850127d469d14b4ccbb9a8bb7c89f2ee2245c539ee9f2228baed4b0d016d769f275123dc52aee1a41c9d8090d2620db2543606436229d53845aec7b9331fe021dd768d1332672b3a88f809769d5cc141f5621dd0721b175da0244488a954e29c9d4043b8774d8a74e91140d4abb5c88f296834043e51189aec348ea538f943a7542fd09f8a89aa8e0213352a83135d92f48c7ecac9185293a3e9fe571522614252ca13e93b470bb3d95aec9787d1429f91bde2244d230a936cac91a6a54a1b333dc95a1a29d767ba942ee664cd0e4ad23494511d501246177694e4a992ccd4e13f237ba760af5))
(br 124
(k 7 10 0x43c34438873fd969521a444ff7e9f4173053f4ea1fea111782ae576ab07b9770d2851a3fd3a28486a6c7ebfc1773b32e7a1762fdef3b45e1b094aa7c4acbb5ca1a14f153dc4f9c429cf74fc344565645576b934853c947d2aa8aae429d3f0d4288310e55cac9f10e4fa1a28f137ea9c4f8fe639174ee1af7033cb6661c48d3f87bced17868a3a2e9994e717eaed42a5)
(br 127
(k 8 13 0x8093ea322644ca0972a38aab4508fa47d3e44529568b95dbf444c8b044c7cbba09f62213a9f147012ed32f51ea23e893d53e41c9d5d8265ea0ee92b2cd29d03b9a525659365ca360220247e2f452028fbd44ec9b8fc2480a3eb956c14478a14f8950714092b094a45593e4a6261f51f51d255a28cbf27d3a24a711f44b93ef5079889ea4bd054bab49793347e0a45498c144566696a3ef53fae4979114a6264bd2e44c794fa842e5ea3d52e4fa542b93e454fd07b3f5424d5eb334bafd76a50fa465014e884a545da349d23e468929a53b0182888996a328eab1464f8fb45a9499a3e32cfe3ba6c49529526222ad2965c548494b055689f0fa44aec4ac644463294ab5fab1)
(k 7 12 0x10d4042a529b6a8a952b409f91db445e3e65d152a27d5a9b13d19646a7a874a88bc7d5b0923e47d5a86a948483dd1a9f4053652822d76a51ee8f91780835a5c8f22e775da357227c4fa9c47c8f3a90d2a53ef72ec13647010a75da9451cd24f8de458a39649f2cd3253a75ea5155925693a2e445254ee3e3dd1f45d370912b495ee505250eb098fa02f521a47e1294a948f84591e752c8a723f1786ae55aab)))))
(br 103
(br 126
(br 93
(k 7 12 0x1332145e6a3d52f8e9354f5157c84d8ef1f5893345e0a8d11a4ccf61266520ef54c83dcd447666f507b9acbcba3e41bd16995f88fa2a7b58841d1f3345e0a9d2667d88f99d6229e9da5c4ed62678e896a3f338283b927337c91d3e5074c91f24c49a662e9523a88a2e999179da5e45c9741d321a4f54ec3ea5c9327624cf5998fb4653197a2ccea5)
(br 128
(k 6 12 0x2ac33a9c1166b21d153d51a2fd35429534aa6447e6a8a93b4a853d3d0ab113b5888f90ab105319e768d9ac5c0ca7ac851a4ec7dafd0a1374f45c8ba8e9bbec3493258ced2b1d)
(k 8 14 0x1171179aa64a51fe9dac42c50a4e94b1126618645cf531919498ba3f053e41169923d4a05daaa6cf51f3050a63bac4bf4293a53d333ec23e664edf697276a79f6c72768f90b174a847e2a7aa340bb554da0a2aa98a657e8522a0f631d33794553640d1f58a548d9334ec98aab2f23d163d446a148f4d8b10651269baacbc25e9ea3afdf69d2c853d1aa710a9097e9922a951f653d4745859c8676a523e9dac4cf1d23691a2e2752f1ea459ac872368bafd3214ef51372f254bf0f53597e998e85f8fb30cba851ea2fd329d8885591447cf69508b3da749ea360a4650745c4a92f256ab1b7c88f8b326c3b9ed3b3523e4451f3dc1419e3e1214651d33a2cfb81a5422f619a9618e95514f3d8891d12e33c7d179ca156291)))
(br 136
(k 8 12 0x45cfb9d8fb8e9d4bb2367d899958ea4ad2f5d87dc748e9d4fe2967d97624e56991ee431510a4788b979623d847a45870520e91a367d8b14bcc382a1a18667456560fe4ae42995d89ba567f22c4b9eebb10d3f916751f63dcbf9d8931fc8b9599c5845392e63a6e5e7b97e850c73a90d1f7197ba3e3aa507b9d47b4e8bb4754a4bca6a961247d274bd2307536a3a4ecad4e174489769592b2453d979b42432baec749088b4acb247445cbc7b4892b5da75320cf2327a23cda14267428594ecad86f5)
(k 8 13 0x11f23e50927193fc95a3e24e32aac245f84ecc51f3de568cc0c3de565d8bb4ae3a1eebb4ec550d4144660684a0286a6aa69fe82853e0682a032b4ed338ebd47fa128191e4ccb10dabf428f91f2584eb1d1f28baec5d85fa641b57e858ea962a07726cbf8e9d47caec7ca3a9529414c7714e9b14e3bac53d14abf8ea161b1b2562c4995d92b12d2434d4d532bb5284cdf2bb8682ee429917695a945388f6188f4c94b237a84d91f2345d2b0f69d26629b3347cb4618fa4794d4e48f14a1653a869c666930c347a4286bd44b62e22c9b998914044b522ab11a45e7280a6e4623c5248b349f33195a160b07)))
(br 97
(br 126
(k 8 14 0x52c5d1112241d5b0522e63c742fc42a1c7748be48ea0a1431d52905294959229d7c889a462228595be67aa711d45e6a4365e19cad23286c450391935414284cea50da19df285959034448895440e470525e9587d436462232b7ca167a23aa10b2508f942d5e66b109d8991d4166226b1707799c160e7c861274b11eb330a195a262665e28666a752aec0e6b2c14f9498f9509ea31ca78884c9622c422ac6a77ca14539428d22222ea7509267aa94ce22e2654e2658ea112f2434795c445392b63bd63a10782a2e9308f8ebd497a4695c455a0a1444f54ca3c82c1c294fe469113ea9d175dc54456563d64645448d0750cd62f01)
(br 86
(k 8 12 0x1012034d2c43d47acbe8211ef524c63a345fa669b1514a25e938ac5c49a5a1ef232960623dea24675454a513a539ee58a1452a2a9314e246752968e295ef0308f8a8a6a6deef597c7448d152c92d22e3de468ad25033e913203234548a96491a2b494791314b2745d238687ba2e3dca791d245dd9c52a2b550a748e928f0a7999767bc365e214933d4559762ecaba490a56c538ef2b499f43d4b226723456928f08528a930def599c360f051ea8296255442c3441e5e95a47059e90507f91a5ef5097d253d829f45892f44a0e22d4b0d14afb7b84acfe7d1468f3ec31e5622e979fd2baa8a34149947a2e2b11)
(br 136
(k 7 10 0x89d949d2c43ee6e28cc78cbdc146a57b9770d256488a55d93d41d0d244bb7bc148ea562ce50c8c264a191c75ee09990c4c8388f2868f2b5dbd45253d11ef59183f91e4ecddf631c1f4fe63a648f18e3d4538fe9d4c87d2751e5908d7a91741452cff21296c75299e56257211ec3d6564ae2e7f11a4ea3d7715)
(k 8 13 0x2025d9a48524d034e94b050539ef2382bd44563a1ee534869d5174994281c754a0f7528c729cf73ac75ea13b3918e538f7456d624c3dbd4a5adc752b2ee0a14ebb2327d84f4dbdc96895a4ca18e8ff4ec5429e7a1ed2b2ed3a3dd2b2ed4b050f7828a73dcea958f708f284daa78ebd5332f2565d8bb5289d404bb7f93922ebb86901226bb7a8274853d5164dccc538a724cf5999ee11e8b0f524cb29b4ece422c91cb53a11f237ac044288729d3a10aa713242a4cfa455012751f2b1333b9333d49d47aee0b07))))
(br 124
(br 82
(k 7 10 0x10a4b5328d89bbee2315434fd08524e0e25b1b4462a4cc45e93157ecac8a9ee093aac5426c4b98bdd32274a71365fa4c265425550a4fd3749c563610a4999c5093a19d2653ccc29ee64ad27157e875049bec5fa666e95c549d956f788c744b62a1fd3b0fea117e938e8558f6a124c49c563624d0d8387f17e933dc7b29295c550d8884c532ff2ad17132265fe558b14cd158ba84459324ce6286a4dfabb)
(k 8 13 0x23a5dc34214f72ee0e4ac23ca6ad67d95bdcbb65c144cd4e14e4ec762a25689cf453a2f152748ba5576fd0992152b2ee364752b2ee2232c8baaa851466592324cab45d0b1d196bb868aa8939ea645792b4992b42c1c99846aed1d978499f6564ad1d91b2e0a15e3d996952148a9134ee7a4cc8ac5d2a22eaf25c932cca74299c4e93345c2ce765792667266cb4a94f29c4b94f3345c508a7aa9666742c749a93a829174a94f29d17428852aa86a4ccb9984292a6b049c5e8a9aa0a7d10a65d568e9122a2ce7a8688b24c3b9ed3a12683a641dd2733127174aaedfab1))
(br 127
(br 88
(k 8 13 0x1ec55c8e3e950753d91f4bd548da2247d5aa510a4762205dcd596990ea265175dc453a22cab2369323a22d414c956cb13728cb225cda638992ad1712e9fbee431156c549ea3e12f550f64291549cf46392f1f23ea39788d2751544c3ec7c2c8fa59a3f3d888b327a44516559767d8393d2471d20e48cd64053d3e9012ed668fa3448d074595d5553d4ca759622b494849192f48e9222b49556427d27a998cb8a9642427b26e5e65c7d5b0513f8e91f5693b5d828517614668e255059c82860e6724499aec8bc7e6a2666d24215a998fa5cb326e47e6715aa8852551113ba7a6619c8fa5d075dcd4164b3889338a8672b6468fc167afd)
(br 82
(k 8 15 0x889ea7ec7c428933d69a4b4f54ca36214a124cf5839fa0fe5f98e472251b0895197e90bee231511f7e9218884aa65ea18565237154993a093b08997aa364de231513688c7ceb1d1562552623c63a2c4d9568d882d250a5243e9f7218888b2ac997a9fca48fb9091d237414aa4e2aad23a8297e4b84860a2fd578e99c8aa5e5e4744bbd447c933391547d2f2f56957047e42ad224f5a39158b9fc4ea2a9788890a268d9fd3307d2852e0954ca84b32927d3fc545065a9093550666f583823e50c85495353199850d3c45a268e6712f4d69e2866707276526669ac5cbf131526664c51f2e8a1a7a5dfabb)
(k 7 10 0x244265077a9d4111a0bd4a091b0544ab446883d05ea7e8758e893121a0a3a4c87d17c909651a7f56c548e9411968d8909fe0e997a88d2b49da4ecb29e2b48d2427507d9088d2c9fe970782c041154692afd11b44d3b4cbd44467e242ad3f677054b8fd047a5532f522e1ed3189c160ebb)))
(br 85
(k 8 15 0x45e027b97658a548d2942e8d23d9623e9470f6bb528f747d170f647a7a8987729e3f4722a23e3f2b12e29d663da449d88fa3a2ebb46c442651a454b124e8fa8e9dbde3a1f4919328d8088fa2493a571548ceacb0a723c44521296f27d9583ea632b0fa1f4b39ea6313a390110d3aa9e4613242a34b113195c55018bc1c8b94e47c3ea3e8bac5221dca741c8aa0f175dbf48989741cf7959013de4e1bd098f87712780a3e970de1966f4b94af79d9010feb147cf7918f72422cc1c48d07bcaaa8f8f67721249d07a0a3e8e0b30711f4494a1652183d1c478631660f235384bbdd0147d152027ba3ea322a80c1e2ead)
(k 8 14 0x8fa06a514e4ad2e458677ea0e8509d9aa4648dfa8388d12e9d88a644e94aa314a0a33ea3f492aa8fc850d88ab4cb0fd9d8fd8f89728c35a2c83acd0a65845936ad0faa312e5394659a144d966338677ecec26d46136677ec7c338b363b2e466f27a3e89da9288c4eaa1fcbb19733868c725e3e525011f51f2030d2cc3b92e5858f5d1477e8b365d3e467b0992165e1ec45a14af838f71ee910f641c9d295161ee77474ae222471327b3b2468b89589a76910889ac9d9f4cf2b7e83ad1d2b4053b202a3901a790199c8d9687107998ad19d0732e5647d0323f2b424459363dcbf1d21aad997279789b2ec4c8677e83ea3e5f5697983cae2e2567d47d0d11f3dc44908b22b7213ea3e12f2f45e1aad23efd21a8f91f44b2e7693))))))))
(br 122
(br 94
(br 132
(br 121
(k 8 13 0x28297a36990f23092b88ae48125e20e93ccc49e364dcbe9a25ec7a389731d3315727a0a8495a369382ae4f411278dc44f22bc6725cc74a833a4e8f0e64da5c2566b47b1e5e8918e2852b83899204569465a93652b044da865e23d3118ea1a39fc22b0714183c36668d85aa0a9eaac284a3a44358e6b5a5a0a262990ba37a467a8f93aec608f2245468284dce6915f92b0ae2952f2f4d83c9228f0f635a5c97897c65229b5c852e4ea32fc25e3292a1a0b635b1d0d4490d30cbc26e9a93a564ac5cd2e5f1550b3c23d565c85c98f3314d9b8c752e5699c642ae0e41e6e63c949a857ae4ab31c2d5262d4d68f156bba0c9c304a1a6c6d2a4dd250932d66ba0c9c4791a1a5431b518c746463c9498c6d7f01)
(br 124
(k 7 11 0x4bd3b46d474ac52e8e284a3b062626f1115649a849f8d85a9261e4fe8f0931fd1ea1156478ab50b065715055b0488aa68f93899b0e0e20f2909189887a8586444a149a3e8ebb14628cb54c89928c5197707488912d43f9154a49397a649ca8c52e8e52e729597707508508d64dcbc9b8b9a5c9c97a4f1311e285732b888638c73a8bb44d2b8aa8582cf)
(br 130
(k 7 12 0x4944f87b55c4430d1e12e8f55b04959034ae6228f2512725eb7118fa4c4c99632c3395b2f40859cbd254891f4bc47eb73b889252a623e771f12f488ab959ac10e9b63984a985998d562569daa6ab4bc9f47a2582f712214747cc64a4c49f658c327c4f9868f2ae2247c2c26f9d8449bea661a3cab60aec5687b888a325221d27a9a3cc792847d2b88ab57223cc723e28a8947ab582cf)
(br 136
(k 8 13 0x25d079cad32b0674d98e12f5f227410f623c7b9ed4d564bca0c4d3e2731311e578ae0f2ad3bd2d8623c3398e4bcbca349c7c938a38f98621e5e30c4d90e61cbcfe0934d87543cbc24e5ead0ea4dd429f8d846aac9ea7c1fe96c30ce136675a8fe63cbe571511f6194741e7a12250aac23e8ec389aec2d64e8f8488fe47a6c286728797856cbd862be8d5049f0bba5b0e2627d5b2824fa5e9708f4fa5ea50fa26e3e4783ed6d2221f5b548309135b509ec558878ea8f22692a850e47ca10ea44a3d3ec19dbdc11e9ba7c3dd361e55a9ccbe7628cb92b42447f94a72a128e9c8a108750ce4f611e94a85372f0a1418792855a5db0e9622a8f2b2a114b13661d5d432915a50b1c2852e61ae656cf)
(k 7 12 0xbb328b32b4f2992729595a810bf569470105dc1cfd2c32f3c84cacca31465fa3e15d66ad46a442468e40c97184c3958f780976202959fcbb07f19e721fc9795cbd3209c98503489ec185229b18625915185372b08f1fe26bb8385b12c7ba26bb26c3ca264d857489ec5d8f2c3166619262d8c3244f61fc974dcbd5a2b29b44d4b40546a1)))))
(br 96
(br 124
(k 8 13 0x23ca4a730d18e4392e54a6c9c8c261a848d84f91e999388f46c46de661c34ff99aec11e87958558874ece64606b256ce2ce0b392767fa8f2511e4ed2359cf64e1e69b24a95266929332d4c79ca1c5750e127aea1e22142990ff3f90eb59c88792d2e370107b5186b5a87fc650d06b5ac4542cf026e5e7f7f93a44c7f99d1e13a8f1562553e1964dbfcce4bcae7f2564db3e6e2cc19d3e9521e5186b5aa3e4e28c9ba560ff50a665e14299919fc509367991b32c295e69b978a123c3e91ecb26e46176a11013ea6dff334b90f143330fa46cc2b514a5a9666592a09b979378d95cab509fc2d52a2d447946c350a7450a5625699a8536cf438a50b241a748d8ff33e66979f499a5ecb23646c679ff33518cf3fd478988733cf397a858f15)
(br 136
(k 8 14 0x2ad0f156bb1562ade715051ce44dc3d0e51c3ace50f2ed56f719e8f851a7e020c22a6a7012ee1e21c2ed1249cbb3eaad2f0c29f7b81f542a92241f51e4f9e62b250f38d8f71762bbfc5087ea6cb328e022cdee87a98284ff15122f722acf97843e4679c5426e6e43d0ef72ee82454455fe47e36b319e7ba2a3dce6a110f46d152e8cf0ff15439ee9b4fa64264aea2457809ee45426d0f017f823d13011ee91558559e71521e24556f7a0826cce7ba1c51b3e5e47c679eea11ee9b4fad44ae025d825e9198536cf2ec91a57017e8a314b479e433a0e638891f50e9b26e8398e48caccad0ea18a81dc9f448ab56c80d2d0ea124a8fa724be962043faac9d91a6deec3)
(br 130
(k 8 12 0x2b26125c27d972721ea902d4ce54d15131f1123fe663fe4a3fd3261aec2d64ecf09f574f39384fccd3a51c4cc9d7630d271773367895a675713f2f1564bd8e448c327d3b257bc6421c9f6593621c4f8876197c61b1e1e49c4ca4a61c3c618c34ea1a7fccd762d53311e26d8e4ec959e49491b0c4e98e1526f4784f986a986ccc598b34e84dc8c9f47a65ef3909cb0e664e6468f92b4ec55c8c9f266c39293331c4ec9f09f288d353929bc5593eb513e5989f197234786927dfe99939314d491986a9c9417d3e4ad23618136892ecde61d4d1e54d56256c363ce61f01)
(br 121
(k 8 12 0x33c61a831f0973c85a9ac4ba8d3641c99a5cc74a89731c7f98ecf12e63a8d431510f61a82454cf97861a74cf518bb0f22668315658ac88dd653f335048aa1ec31fe8d91b87a652a1fa4ec7c8fa36bb33ca091b186c7acc5543310f27e89393299a5e2a1464bd2e2553f3330d3a13e955d84c93e31d86952668aa4ea30c326dfb2f67c642643b98ec323e3993a7fa369f4a899932a12669a87d1bc50a66467b15a9f30d4701)
(k 8 13 0x35cbc404d6a30f7284b6454f795a7c9c88fa5a56c3050c1c50c567225c4bc54478a361a5ef78c827dee8f80a6c47caac553e2557613652d1344c7ca5a26bb13651a9689b3c618fa4c8619fd330cea33c8359373312f6392f596667d14663b0ca68bb19e6651a65421367f16722536675ac567230c9d29230cae4cc544f8c3a5a26bb1462b8a326d86cf8c89cc6c99889265395ac54455321874b9ca329515665865c8c508c761d2e2a8da8e02ff)))))
(br 128
(br 126
(k 7 11 0x31d0720ea3083ae646bf3dc8394b30ca38fa3a1466b107488a34c9869b91b3c6791b48d7e0733d937237b8a988fa0c8d2b2bb1b4385999f190b38ca845999e9909b91a362832346e9648dee895a92b0ee283154e54b4389b2e49ca85ef2361c448d8612d63e2ae96b393709facc6cb93384f8df334b92b46d8e0772e4c33731c4ca5d4613a4cd73231322654298c6d7ef3)
(br 138
(br 121
(k 7 9 0x9d112b51334bae4173334b8974e8b9186a163941282a399c9cc1cc75aa5453e36558cfa582e69aa0cce0e1565cd047f9724dccd2e46c18683270a1a6a3aa0ccd8ea3097918492a4408f625cd6b91862f9474da8666bf)
(br 127
(k 7 10 0x8f32c991724c9fc25ca947a0f3304da651a1124ca6d6a09b5aa3c4da66962644cad596870c34790746cc21331b41d6a952224ce0e133aaa663665afc92956658b5d3553998aacfc50a7b531325c9434f8d933264998ab5494d4ca345aa66f930e96a3)
(k 8 16 0x30d32b547c94256c383a371d1123dc63a1ca3a46a9aa64a246f719e2fc4dbdc87919fc56c4d9fc26cb9284fe4ea1c9f9199ea30f71368791c3d3221c4f8a323d0ea908f558ab7b86594b47aac2ae83230ab478ab65d4d0e8909b4f99e32d2b46c9b0ce67d2d0e995a863a8c19c2a4814d97250a1eaa19ca5a1d1f2311e2968f43cad871109d23e4654d4705ad4d1f2b1461462246b5aa1d1f23928c32961595aa1d1f2b0b9338b9274439fcf621e52d6a874788f132b90a143a75472388821d1e4cc995cc8d9612a51aac9394f4cd2e265251599cad53343c8e36f9)))
(br 90
(k 8 14 0x414f948cff2464891224532549f28f12354a8c23e4609b2ed1f532acc7878489528f156a5a8e4f1104988955c9e22225fe21e467cb2c6793233cf993bcc465fe15259912871669f88891966992a63a12254d2ccb0c23fa6450952a315213130a1d3252465cc522bf7cc6c2a63a41e4615323888a5be4ff28c8c9562a5471109d23e467f8a922557070f92252af30b38c847aac935489321c4790eab44b2e4e1ef1d41ccb14192a3a4ed378cbce0648c8913d4c55244bfc44c442fd5213b4deab1111e5190f2550be6376912379a2211b83bfc8389126636f923e9199e28323839f2f34a88dbfc4f5369389ed4cb38dc4452e0e284b38d835ab31b4788926596f9438ff0875994254c8c2ce361f55246d42f951907204890d65da6426676b31562251e6390ecb19648d5628cb3136559768fa98cb63c3e0b39)
(br 84
(k 7 11 0x46cf944446df288a1c88899d35e6099a5c6dfe29b331ae46a3186f70a34ca4a197239990704da3e6651c8dee4ec7c8f644d4c44837a3d3b2387c141ff1b21f114388ebcc8dc446583aa5cf98dbfc8f8b9999270f637a5c8f35c8d461331143c928f9379554cc6d7e49426646cb1239ca2213b2392c3e0a27292c149d83d9328f91c45ef5d)
(k 8 13 0x11b293e51111a46e96871fe1fe55c1d1b7c8a14644fcd48dbe41bc4f8df27b3d05e69511b7c8378aea3e661bcd6f99191b7984b95552df31b7f99ea3142918a0a6622f71465c95a2ac47a8c5dab4de3fcc718eab3e8bb4c92b4ed3311f230cf27d1e5598f257b85da3c378f6b920eab31e1f0513e919e67f8f33fd127c905146f92464f8a37f9e6146a17ccccc20a9c960e24b2351c1444972f3112f93787b2467f835ccde69728c27d0f829ee519113fd0ecb15e379054f8a37facd3241c7c92382c3c4460e91bdd869d)))))
(br 124
(br 138
(k 8 13 0x1e46589f24ef3274bb47aa465985250da999463f8af21c6d4cc2bcf27f28cd64bd1b1e6b9236bf0fe43b2eaa1b4232a91e5264e977330f27f47a6411e63c4d239283f9269997825d13236588f2e41851297a5cc711e559732779d047989b52cf331c7991e3eaa64a1f4256876592f12b52cce8747a256a08947c8c2247947cad8628cb513e24d7e27d0f4ad0f5b2361b4b510e9d91a56530971726727c5ca1e468d843d2e567f13e26c9f3f939555465acbd3311123929861372b24ebb0bba5c444bd264f90f1b0f2338da9b98e48d2b88b0d1e1fe670f28f091a567fa5c444f92e25c9f3689f4ac2c9074b10e33a6cfe5acbc0b32f498aaa2224ec32f3fc9f3f9771b4c8ff26f1d43c5592e4bc0d7337fd2e6e127331f43eb0d8f39518b928e11eb5a6a832707d999414ad329724e9997e1ad1b97b1de6a1)
(k 7 12 0x11b142146a148ce414339266361528f434910a39c90746c54bcd37310f625de624cc721d461268f10ea35a8479473961a86669d1e6888f330d424c86f113a395649d1b798cb265fe49ce52241c61a844161ecb548499868f11e79c9c8d9e66586195244cc449a8437a451f335aaec839e6888de28cb3286723cc7b28c6f2653a264599e65c483cc51e911321acbb47946a113210e9d5088f44c456acf))
(br 136
(br 76
(br 138
(k 8 12 0x17e7bc7446c9d388f639a7c91a561247ba6ea1a5b0c4b95e498bf7f8bf142977986707b2c9370f438ff1ee7317e9d4f92b0f35f9244f9234ad0ea161d6c4f90e6792b618f33fccf17e47b0c95a1c9213f2326f2b9284e9ef233ce1e5312b678af26ccf08d2c8812e4ce8727e460ae46d2dfe2847fa9695c1d4779895c3c48c792d64a87d1c95925a5cdc26e3ef7619fc32d2b46c9b4f9411398da964e53626e56672484da7c3fab4575593f96b2b9292b19c949fe21e366103fa0cada59e47e87f33d4621c9b5ace5432f)
(k 7 12 0x9f93aec43d1ef72264f92f67a3e26cbb8784fc7e3648c4e91f270bb47d75eeb507b4893a618b525c891669d8f91b20b0f5d92f6790f1665c92333c9fb3a1e2e5299da446587359a75ef391131872326f2f6797957426cb333cc24e5126719e449dc44a5e3e46d2b050a1d2e9ccbc5da5633e46c3948598d6245369dcbc27672a59369bc8c4ec4c4ed3e52cbb61c7deefd))
(k 8 13 0xbb11222672f70f31e6ab3cc5444a524e8a5a56799e4798f3a587f31e56618a94547c8fc3c14d3a4ed235592f63bdc4f8c7978f327c4fa8a51cbc3c90e519eeab3e92b13f2317ef329c5553251764e59e7b8cf2ec7b97667c648f99f394e88f21c4ad0e4999e5d93e1fde6798a87ba1c43d04498874dcbcf30574d99e8a9ee5da3d122244f51e4faec9e912f70ab1e6a991b20e5e934785594647d4c959072f438f74fc5552b513a5d8518f7392ecb57b843a74bb246f724695977297e86d2744910e3d9845192b439ef3910e7ba244bd2b3392b43833d2e6e839ee798a887ce43c8794e52b948f34ebf43f9021ac7b4e8492570f284da13733d2c3fcacf3155c851c7c24687a1cbf3d95a51c541029b5689b05f9c9ad4631d151468798f393dbdd52c3))
(br 92
(k 8 12 0xcf19e81063a4e9d798fd67a447b8559464992e798ad0440d9e2453a3dc48b3dfa3fca0bce2a991ee13363bcd3a3fd2f18ef38a89333c9d7eb0c32dee9ca2a454a93f44e9527150424cff20a89a0ecf9c8977ea4483a4656d07498a17f8ad2859e1263d8a5cbd1d51a862a23aa17e986661059da441fc3f92f36b3d431512224d42fd4c82853b390ad18e4c91e51ce46394707408a3146339563da570750c5423e468ea3e15acf4084acf24e9ef1d50bf58729)
(k 8 11 0x11f20abb27265a0af709930d5a658bf4bde71511f3de722b497bce2a81105499767ba444c9e6414b510f4e9768aa659731051ce5156785d99f3912e4bd4163c55e60f32f0bb36946ff1fe9392ef312f499ee5dbf532274891064f93a49c5444d1ebb23a5d8ff4bd3251b3c4e912136bf49c4bd26c78a90328e97c559ef35a87ba8cf30f344ad431de69d2469786728cc77f87f99c47946c779c5421c8ab1d3a5d9237bbf586a1)))))))
(br 96
(br 103
(br 124
(br 78
(k 7 11 0x8f1fe2ea85191e70d27255a565d9473ce324d43dd1e262842d50e519f45dafe220b59da7cbb86c9c5f8c34d89ba571114b4e44f45c1ca3c4c61aed432124e978bb9984d9774789850cbc8f9585dd1c51ca74d845a86972f4ade715)
(k 8 13 0x2ac47915486aaa710241ece47a5429c950a3938958aad4d64645ac450142449d337f845ccd8f15508909378aa54b99e97492a269584f1ccbb90855ae4a723ca112a4ad1e50d344a853c4d0914f054051f3d939b4559155c8ab1222e4ff4cafc55a3d6a2e4ff13641cd65dd9c2cf018ca2a8f4a9274241b4359565d9d66a2ec1c638c72ec549da0e4ce2aff50cb499a2a0a79ec9c89a5f154b50a2ec93a5e3ccbb99c5499cb52b0d080bfe328692f4ac6392b55c4e122849c88cd953d7995344602a30f340632a70a33aa7a28e02ab939274bd330a129c9ba392f52e731318e31c5194e4da065ef314e55cae2a7d))
(br 136
(br 97
(k 7 11 0x1061dcc73d8369ad1e51c7c0f69d418830fa9b56cbc9b95b8fbcc1772114339a3a5e09d4dab47baee7e11f472b4339eebb089568fa4853b39a5c4c3e89b4f87baaca5ad6021219baac292793fa6d5b230b936850a255a1424f2ed3a31c9bcf450ab6120ce43ae5370ada5b1e2b2b)
(br 79
(k 7 10 0x89c2447d369da9c4da4a4bc82c7e12ad276b50a527695ab64a142a5142ad8492b22d6b370f75091353890ced1349d6a1d442c9447a9c40ad55aab0d23096a2775749c93dbd4e2468b5fa7491a4e276fd49d4e24e7bced6b0d)
(k 8 14 0x2d64292c1c23cd71f0d61568f7b8a71428b43c9c938a73a91f49c5fcdd32f302e696a73591649d561327bd75254dc8c21b218386723d051fea38f87d4342451622d769d08f55ab64e0a790c7c45c9de60fa5a9ac28c8f13b07a5898a1aa779a2c39a4eab08baea4a9b9185ac550918e84d6456a13050a72d55a47c43a853b2195811721b5a13370d613abf1f5172714b25e6e29e3e0a1a6a2c45aee4ef30ad1f49d13a759cc4c2d642485152d58e14e2853b21b58992d412cea5a86d45b1eba14756b1e132bbb9a4809098f8509f49d13784ab64e49d097985095a5fc9cf7426761729915b09899ec29c9911545ad6963f6760a72868b4b14e75a38c74f4fd1275fa744266e7d4884ea1a7d2e4204fa63a1aa71024cad67222a1b612b91154eb1e560c741a564b14e425025b10930a2a40a6c514a1849ed5b2f)))
(br 130
(br 132
(k 7 9 0x102a70814dae4ab0ba40ad49989b25eb99684da0483173339ea941bd1e4092d5588f5a8ab25e96a9a9ea3c45936c7529b49384b937672c8a3c9c97c4c49475a3cac49cde2ecea52903334794d5144794a59c559d5032d2669284b30c733ad663ead)
(br 156
(k 7 10 0x2e49ea1aa708f2e67a18e47a8e5a27ca74b48b86a5422d2a1744fa067a2565a22e1ab51214b49b348a7176b9238bb0919a516b926661a6cb22e418e755c8c32c9442c9a51e44d2f1762ecbe45cce1a9d0691d4819993329e9992596d9cb21572725655ad4c312b3aacf330ea34c951e44c26cbb2fcce1aad)
(k 8 13 0x10d13b590ba968591a44fa053a3ccbb86a2414e2ed86ad13e79a562ed7e164bb4d91f56a76b211facd144d91f56bfc4fcbb96c35123cd071364b977330bb999ec2750d458a51d48153cbc5292a448ad3a88fbcd2b2ed3ac35cc8430e461872347c23d8630e3eb9968b92d492ab64222483ae64f010b54a8b58689f30cac8b9289ed3a43495a7c7b0c7959eec341848936ad24a7b20693a7c7b8f3535554364f2f368a531c26c975c83092e7b6392747ab44f88b185862e49392ead3d9769d14a569e65dc366719)))
(br 82
(k 7 12 0x15b0d41c27eb23390d518459a4c3839370d64d89b25e56b94365f2109b5392f4b89b7b9274beaa116559366189b4fbf427dfb4da3892bde57191761075db0e422ec2bd9419e8ec38cbfc4b533868c73fe2a2e49f30c274bb3498631e0625e22d86b9256c78ad664212f370d645b1c8aa670d26e22e1a9f10d538ce2668b63b0e324354d27c95b0c0766b5c83b1ac50a2d8e86cbe12f3)
(k 8 12 0x25a892e41872d449732115586851972c396ce41eead3e90353889a74a5cb4f740d8699c6430d4e49d464f897974bf28d5b090b51f49b972958aa623dc5ac0c1756b15075a393e5dbf632848452066d17295808a304aa8e7275232bb0958ac05fe465210fa4ece490c4c276730713e2749f90bf426c83aaca3a993e618ab2e5fb0120e849fa1b4fd5c921177074653af3136519195d840579a5a0719484276429cc4cf644d2161bfe6a99)))))
(br 97
(br 124
(k 8 13 0x23cf315c9c9530720e798a94e61e872724e61e285e6c72261570f9187d0faa995890bcc86a6c3e885479724ecae66a712d5a88f4dcc7528a58690d5c8874a855a1cc710e953e889a3c28d1f3714743cf62854648d0f4ad1e13350d1de6871338793379b1d3a24b130f34dccc19d3655c8c3393d4794579cad4f15242153211464798f15998952745594e7d242838b933a842d4a39fe2a8f958aa8f29b284950a7559f49d16f8387f296b526ea38aa3e4622c0fb4d8aa6c275364e557230a113a4aa3d4f2b87c0444d1e1732b17247c4cce2544ac4cee0ce47c4d33042d567a4e86d2751f2b538a12544ea1aa713d276561d49999a3e0ebb)
(br 130
(k 8 13 0x4e423e5f0915623e570f1e69caae2a5214e60e17254c8479c64564ba3488f28ce58e1ac4295256ae456b1c90a7454a1f0d53ccc3a87b26cab5684455a7b2328f20d8e48455ab4f315b25063a961217255ab49d909d454d5695c3d4f1f2661729523ead3b90f121ab90f479e71f1e63cd3a3ce1a47ccd4e43c479ff3383aec52d5a18e5c9525dccc6386f5ccad234e9074ac63c7c41d1f2396831d3b3313a4aa9c4ae726115a5553aa9266a9aee1f0113e4cd234d84e892a7603334bd23358c7246ab1573d0ab2ed4e4bd234da76620ad405724d4a54bd8e9b20256aacaba961eea6bb8f88ca72512429ca2252aa61af7)
(br 136
(k 8 15 0x4ac486476749454e570f02eab4ee638a0ab6128789f142777988f27c5a9dd321e65731d3a09d4193e9913e1e55aab21e56d2b90bcd4f1f12b43e7a0a779c7c55cae4226453c7c15a4ec84fd558fd4cd1e26bb04c90f4b958ab13a8714e99919392a443cae1f0110f2b5e64f923478ad27ca68fd1f5328f3385a9aca313a9f0ce5c890aad5a7f9ba0e3f4850812a512509f4408b25490f4acf35c8593cc2c975429d4393f0aca750f2b0a57e95a2ac35bcd3b4b638ad957231fa908692045d6392121e1f2b20256a568fa5f4b53c545590e2665e4fc5dd2c90a4a275434789850a026b1ec409722e49d4389f10242ae5329b04e964a91b6020fa7f1dd5a4faae46f7)
(k 7 11 0x56aac55a745693a19d075da9427e3e41c15e8e83a3c6729a9f8a847c4c8999d075d92109528e3e2562b4d80a644e431e67194e8436333312181a1e2e5fb1f539152ec3e9fa5ca9c53903809760ff809f49d8c853aee1e1dc81a1e7ea9e3f354c8c708b63a74bb21a8aa1e4ad2f8492b21f351fb2f2b3338c94727b3590a9d4af3))))
(br 121
(br 82
(k 8 14 0x15663d641a56a4cc44a390d97c24558974be1a2858ef90b54fd3d10f47908bf988b9264b588a3e2e463aa4ac87b5ca5c1ec9faccc45652e4fc66661368dafc4389ea1a6b4b89715929a1d37337ca74989150aed662b4712ba4a8e9aa768f8974552799d964246c63c54ac90d454969391f4d48ad657321030cce1a2368fd65fa46cb95362b191156386b27b3122aa18d93d4561b099791911f4f5371b030ccd154f53645c353e274a4c342768ea4c5410791c8482c9c49e4299c54d62acfa4561b3d7ca9c8897e4c60a51c5f8fa46cff3f8b93fd1765908671fe2464e9d927849273fe66973d8a746d1f14e5092b271217fa1a29d3b334f90f06b4eccc53835cf57250c9d1b03c92a96cd50599c35f2bb)
(br 76
(k 8 13 0x53c6cab20a4a89f15d6a9b20a29ece3e4bb29eaa415418fae44056a29cbb136ab2aa8fc6d3e06b53976b97c9745049a2d44da8cab3e62a157051192e89b55a36f9809052fc955dcb496882a231f172446373d5388dc444fcd4939218dbe4559728dcf47ccb6022231b12b271728dcf4505ff2d5d9b45da5e4f8ffa0843c55015abf42fc21cf980a8cbb1fa2132f9e8bbbf46321c4e49cd2d3db295e22455f2a78d88aa02a32edfe4544b8fe1fdf3012ec4d4f95f642115918f2f99ea9d567d17e2e4bea9c5da628090f8cafcae2e4f621c43a9c80a665dafd3e2e4464d63f636a79789729cbf16a872ba484872feca571ec539371773b5fa7e22176bf29c9785dafd3e59133908a79784bae4873d9ad1f828a7a7a21d7e4dc9992180cd48acf5726b2428ca7a5f9f5f29d)
(k 8 14 0xa72d4d629d0e1428b1224490ea71162c9f4b52e90905da4e7d90a9c21e568fad4d228e5dc9d093d87d0ad458895a8813ec549391625cfabb06d22a44974750ba7d9088b47d0f1d67a0fb1543a9e83111412b57647d0123e809a54f052aa1ac9a3c9275d8a7a5b1b10e0fb3d53c8c53cad278a89393d53d3aa72d44d99646d2b27b27539f602f9056cce3e17f0d2427e92a3cc7c90a133d539012ed090bf4ead48aa7a45439cf4f249d0e48d1b5fa9e224250d21a4647fcc49ca330d4eccc3fc56a76665a887a6d4f1f0a790855a9e4e47c2b67645936ff99c0429e3e14e6d9385d24e9d24eff99aee0a10f0d16b0114203b30a6c91cf49788b26e471586a9c20a4acce1a21a958d89593aec2ecbf08799a2aa786a75f29f)))
(br 124
(br 85
(k 7 11 0x41cfb2b4840fb2342c3c4e94a41e4641cfb2722687a0e939134ad2753aec96a1a4ad0f0cb43c8cff3e831e7287acca14e92b08787a4e27a7d95a3c89c6d4e2848f25693a36a75dc542472d8283594f232471549d0f9e853c9c08f8390e93c8cd72d5a8a70d6b314653a853a1469d2369d89728c87919217f9fc4453914f96c1e4641cc753d378d93d2864e6b24e4f521839218da9cfb01)
(k 8 14 0x48c26e4626e7665a1cff24287a3611e43cfa9d4344ae4e87cf50ea710f14e4ea1e9911e4b91b539d6461eca326c4ec451b32c929972b43ca389d95cbd0e7fc5490a5a8a84d9424acb50d99aec8d9fe2ccba3fd2305ac8eb6878693b48d1b242ff0e647a361b52d7f9d6021b4215673d20214b134ac2568b3b9ea3ca6c6c91a5e4be362772721f239e92325f1b8ac354e2552b14789a0a49c87a4e89d1d2a8f2031b20a4cca74a92752c34406428da2699bfd761765f893ced2f25f1b53c3429cbb4aa3c40676277018d890a1e1229993ced1b5dacd3a9f))
(br 127
(k 7 11 0x56c14b520a88a7341272a093e9904fad4998884c9ec9f82a74a093e0b55055b4b88c5425c1f52f2144e2225d072b60abb09f27642a684c96b4b8889cc8d3b03f8d74f91cb49296a4b43493e9d4cc9e0b011724f85c8f311568cb196bf2449f4e893d1ca0ccc8985cc8451e428ac44ce444889215cd060e7f0fd2332d19622ccf2124333a3899afc9593a7c44490d062a4844564e309734199a5d76a5)
(k 8 13 0x22691a5693898dbd2d2a61e9941c27d4e8392b43d27a98a0c1c1a51ead0d69891e83a9e8ebb16a15344ab6125388f0acc94b54255a7731c84ab2ab8849a51ea7368485572e8daa714e9d4cc7c22491c6493a1e958528ea56a3e7709369538385d27a6d09f59a75322d4448ea5d9b448e7295a1e5d93e9d12591a5647c4e65692a3e76adac8448ea6d27552f713a568ad9289d11ead5396a48d2112595a46f717654c3c22cb529e232704f8def749e4a43d212d727539a4da2a69195a969a60e2d44b6a628ccb4f97490a1e575217b8a7939b44ed273495339a753301))))))
(br 103
(br 136
(br 90
(k 7 11 0x2144791d4c90142a2c8391eab12249d5623d771310e5d8276d72748d16f32468f86b22cab939072b467116f33489199cf31018f90119e468f618a693b277c84ea44ad97d2c2645d4889356909485f28ecec29de64f443c55794c849cce938f822c7f36c549d5089ec242ae9697c551f2b)
(k 8 12 0x10e9b256939eeab2847990e1c48f3a9273da7495a427ea947b8a14289aabb194e86d8a81fd426d2d69d90897d9c8b4eca50ca852262cd5597dadfa9913a20a850b645a7672474798ce6d12b2fde69d0ab26cf2ad9092315a4e98f2b056c84d2274ad97d2e2a4ec8ec8c568ce8ec4c1e4a533885489191e55b2f7ea9c48e0a5084d917392ed3a2b4528a53c9426d0935688b21de622c935da7642132479b42fc6791a96852b4918bb1ee96142871e6569d8a8274f647a5f4b07f4c91e5290a52cbb4ec4c2b65e338528f42055a7947c8dfac30f92054e4c92b4bd1f0c38fd34ba554a13692f7e84bcff3d15552d3d959e66d3f54a1e48fa270511e52c3ad260b2f089a591323f4bb3b0d5b09))
(br 121
(br 144
(k 8 16 0x8685d50ccc50b0c4588b8a9764b897849152ed861032ee53090dac3508a126c8b080a446d2e96b30cce6b53a3438883a1a9aa342ec3092e9b2e90d3dc14508c725e1b1d12617542f9998564ba9b538828ea26c872ed64bf61a741753a0a12ea4e3a0bb4986b43975f2b513d14e309432923a61d64ba13b2f20e53a125aa340ba794d916c31365da7645c76c221c6725e9b9ac3c92f30eb30d14e29ccf1f7ea9410946aec426767b4b89110534a5e4de3a6125f0929c8ead5261767715d090f25db0c27a9caca5d36ad15a4e89b4696a46448a347cad4d613a5a86d2750e2948ead4d68b16af9aa861c05292325ad663e2344fcda5ac754299)
(k 8 13 0x20a81a442664758ea14e89d23e8d475233908d3686d4083592ac709599986a79326d50c548f91f4350248bf45a823eba9d102b5828266729d12b4e60a8ead60615a812862a2441ed2f30e52817ec6413a5acbc18e5ad2e5e1b4b595a862af925e3e64e1b6524bd1949d050b593be44695b2925693a53714089ec1519488454f997d345fa5f3511a4be1b2950c2453848a3672234f94756a4741326d214b595be62a23b231871f7e9354a61301))
(br 126
(k 7 12 0x369074288d30d2b01061c351f2ee42a506715aa509b47d5a8120e2967b17633b0dfe999089923483b0e033512a47d1a47c308ab26dee23cf2810f641d364cd3b8694b8fc855a14f4267699c85762148494ead0b390a3e8ca644d8d659a3e8d488256330329e23d87231218487918e9561c7e03292524cd1948861a669b103469034ca2c899ac5288b4ed32b39084d537558994d89ba6517234ee031d)
(br 131
(k 8 12 0x11f152042352d4c8be1329d235169109998491266bb96851d4f99aeca6cae2a2448d0ce96a145d8f69d9ca845aa5af912b2b5022348b48846ce52b11abb5092b2565dc4df30903de572d09595c563a25a8ead6470111a4f4e22d4459564d83fca5355da34a59772d4c820b3349aec5a986ab15999a969b5691d2ec55846ccd76105a4ccd36ad86851e2626c8b91897be696995985dbe461c74276527c82acbb22eb34f8e9c452cbb9685d9b4b58ea654321)
(k 8 12 0x4e49cc4c0daa19488ed85f3152729592950923092129a895c244b52227657039492b7c850cad038ec84479fe2029544cac9023fd33219a913434a71ee3dc241e513b3b0c1e50280886b0e42424a748a343093a3dc468f71348a66521231316b218e88d47490b0c999ec484be3a9230cf13b396499c340f7138496a48a028f8285ac14898c396829cf2818a84b6268aa3e322044ed032984d843da121ed3253882a135b4ad2647c6188124d4f0d4dc865ead)))))
(br 97
(br 136
(k 8 14 0x47c0594ece6028fc8c416022728f9ecac4e95207b54a346d15249ab41fc932655a41de69d9483da7428d5a79a249314ea98f8a519c47d1a224f9a39dc44a9d075dc84959134ad07949130f9a3a0f2b5d8aea7aa51774d8fc2431e3e0f66390e9d29e7e23c6731c4bd2ba5a9d4a0ce2b90f4b0ce438fe2bce44050e9d094a14daa791bf4978bb0ad44ce6262b49d52c52c592968b4e8ab22dfa7314e4388b5f86b284ce852422948751aa646f711e978573dcc729c1e6028f8f8a3c3c53c7de623c5f8794795c948479ad324a451a666e671160da40c7cfef711a26e1e1b436a34a5a7602870adad9012b69655a9e461fc2645a91a50d1cce4854e534f3639ac28e6741d1e484a143d4e7913a16a264a94699cd606735926b514e8d2751e2349d50a1e5715)
(br 121
(k 7 13 0x14b193e666a72ec13352c644cd430d7ea13290fd3b94f1f2527c883a3c8731ca718447a3e2b497a3e879f28553a06822fd0731c87031cd72f5294b2972b40a9d4315052b1e1a8f845b1c1ac999484c9052ed6666142f9a3a1d3a41d7623443d5a811430721a893e419d1a44a954f210f99082860f2102fcce4394e8da0a3a7cc5666264f91f252d478aa3c8aa9651e42a19594d4563f01)
(br 126
(k 6 10 0x13b291159089394ab4484ce83aec3dd025088fa049797e7ba8652129a7a8ea522a91a642662b550a74c9334ae52a190895d1c5d8a78acce031d)
(k 8 12 0x8a93b333aca49908999c141fea1264639ee818ac74203052e8f78e91d1ef052653b2322a4a4a0c548aa3f01a5899ca54614619cfe63ca6262ac994d42b8ce3b88b63ca64228c51c9d3da2b133dd218e923243333dd0182ab411252d049194b2182833c55090ce53c8433ce490cad321ef2d4e447c5414663c5652a12468a82d62a673dca74cc863a3dd1527223e2b2942431e3e538a399c45b1e2b4110d8e9153dcbf29d321153389b63bfe52112a73de0b2156cbc13b3994a462b4f724c439169d2ee4242496a13292268ec5489894cac7c9ff33a0aec456664e52d918f91762aeafc3e730595c051e14e7ba2a20b335dd049c8f78e882ccd5a5dc861a2732945490c0490aec5392d485294e92d4860244d215dbe44065a23ca3256c74062a9c89d2569329c89a56bb90c754307))))
(br 121
(br 82
(k 8 15 0x8fa66b5266fd4542a481998539b4c750881133308975d8a7afd2f53a85fb29050ccd6a12f538a321e667104cafcda5aa862af91279e87cccd2f8a8a91b4f9948469f2a7408bb454869fb2950c244f56a264b52525e67aa77e92b2649ea9c52e5614f1d9ead62a4f51520e1b51b2984c4486a3e25e9da8e9bbf4ad08722a9730a64a3c2421ac71f2458f697308869fb2f21b1d3c953330671474f4cf112662ab54984389322a9e9ad1f4ba646390eb5027a4c2fa2d8e21b2f0d6f94387c89b4eeb27b13626cf66f22c1f26b45a652f334e93351c93267072764ed3f45927849290de1eebf654748cbe666975d88922c1ac8ba3ddc1e5265f8509b4ce8d0e625cb52590d4d9491434b358fd2b5172f2921ad0d9ec74a3891a4e6b9ebe54f21)
(br 76
(br 138
(k 7 12 0x6d2548113aaa91b211faa104bcfd3d80823435a2d2e53d54a190c742797e4384ea1cd23d93d12f3f8e833c84a3a7ebf28eada1d1b1116a17e852d63a25c3dafc47a555a4cc85112b546890aec13e7a6b087358bf5d8204d67543d4f5527a2ed2a43a3c29d464aa431f2669397653a3aa136d0449d234852f4f4da25ca78e8bf0bb5f99c35a5c23d12870bf4f4daa7468a3c8425ca721cd647cf53af9)
(k 8 16 0xbb2bb012221ed41808ba4051a0a34bc7ca18ea148090f88882a4d2f9a88741c99a5cb29d0892ee2224ebb7c91d06d2bc8cf911b3980ad4202f935a3e20ebb4045052f1f5688faaa50c0440c9746a9c27ab6c1e82468d64fcbf236aa509418faecda043d75f3012ed6a1dc8710f073e49984595c93659769710e448f64cd010beacf05999252e49c877c9ac5386b4bc7d3b21082cf41b65280ab44857680a352e15a93252bb10146a3ca18385567a1b49ea151aa7242939331232924f3d46aedf30917e5790e21d3a0bf2b90f010ae4393a405114a54f23368214d701274bb3d880a3c90c7d1224288cf43591e50ca48895990c7c424a1446eeb296523f354451a4fd3b8ec052efd))
(k 8 13 0x1213f5131f12715056c9e8a9c86d0ad93a8e2a909fb011054849593aec15e021432b498469212460a14d2b275da2c2b91a4b90d15c8d8388d7c92b147278a84155a15c7725d1b275d90706da0a04939274a535a589790a3603090484af113e51241c49d0788a3c49df28722241c8f21d02938a8889f3275d82b90e8d26f1d26e5064ef980ad41d622829294450515b213488acf44161f0d10d40ad484a2a8291f90ab45a929848878a8ad909b6822d50512f218e87eca436c048721a14d1e4386d35cf487c143692e25d261b49780c851a10982a15f2a7)))
(br 85
(br 124
(k 7 8 0x8f12b84a430723653ca490a4e4863625496a42ff83aec9591d13253a863627b2349d370d62d50f2b88c548895222ca711b90a64da4550f21e28e2b1141c5194f1b42851c4453a4e28c8f9bc6c53d4b96c1d6b01)
(k 8 14 0x48aec48a42a711ef7247010f791a8c0f3412d495a1f09485ee214a910f9ca4299246b580b2c2d69a2b52e599215287bad4d23d8f726490a9c8f9eeb523e7bc251a122a70f78f90193ad49383d9534d8fc26a616a84a3446d3484a9a7b08d84a9449e027b92743d4eb3a38a7202539eeb591c444b50a548a7246f743d2d4896a122a725693ad6221674790887d4d23127a9846ce646b580c1c8d89ca427e92299112b58f894a42994449ca0f4122225c839fe82ad2268889390c762a264b51113f51627a914b5153f436c85329708f899130ff214c88f5ac1d7620f2d454888a0d2e0e8b10725d394554614715484da41c41e5a8da429748a648391588883c9c21e9715a091b8ead602ff))
(k 8 12 0x99aa4b525687c2446d0790a229d04ea66422370f20e8da4e12a72361218e98c871962a49d388a1429d44ea5624c49c863a999784ca4c8d93d8790995a1e231512188a3683aec9096a7ea3e4453a3e521197410a94596b118a85a9331b2665a9074ca6c4ca0e7ea228b32c484b58d88d9fb295047ea372199a4c7ea365a93241ccb3f516266229d8e865d05111e5213f44dc7c3d92149841d3665d04de4c849d0449c851145c555a32c4859688c9c889fa67133499170706790855ccf217e9213f4b5888899f32d133458a09b5325ac860e7f222505074462a0da4ea644cc44828ad4587f4cc1e42285194449493b45933217ea5d76ff)))))))
(br 124
(br 94
(br 138
(br 80
(br 77
(k 8 15 0xa3087659e6611e6fb11b32d2f3fa642e4ce20c873047b23c9ca8e8a1254ea3c23e4a9ca8c47a2ef308f349063d8fac1acb0c0fef332e2e4a5372e4ce4b8c333d460fe6d1e67e8c4a95f826e63a641fc7349c5cda5a9521965a95cc730d565e156cb126fd187237bc744766e1fe564cc0d5962e4ce47cac6392b4ce2e5ac932966f1ba48bb05d8dce42965e12e5d8bbce1a4cd1b28e7bcac959e72f92c241fd964e555404ce10e9916a495fa6710e24a5a99e6ecb588fd46c91a6ecb5f87d0fe4b98ecf10633a02875190d4940bb2b93e6d3053249533308c7266571332b926675ad565eff08727d824c843b04998d81fcea25d06cf0b925a1d4651d230b59c98231c91bdc61d1e4b592a51e4bc97a5c4ed1cf713)
(br 95
(k 7 12 0x6199c7f92b9787f9ac7f27c35a1c2e6021e63a938da648d972186849ccb98889930dfa7b07b236935ca8c31c97a5673849864bd2b5cbcc3998e4bcf38487b25680a1c4b5374ad2f30a4d7227c4056a8724dfecb)
(k 8 13 0x24cbb1727b0734f98ef312e24ce65c88321c9363a643fd2e438e663b0424c87638877f8975cb2c6088b9fc8ba4e9f12f44d32970ab608934ca1e362948730c84986730fd4bae4ce274ab2e5e60e62ad0f091564392eb965893a94b916b130933984996cb543c2493ab289b0d1f2b1322a51e3e88f32c4c91e659a440549659f5fe1ec8f3cd8619c63984799967952827e367b2368f0878b9fecb162f31fe558ab3ccff3f8cb438f36387f9e67330c5aa1d1f250f347c36128911e8da5e1e5e613ebb608f31f493a6572182cf02d8d7592951eb51729914631d827d8984a6364fd4792bec609462951e4bd96b50f28093e29576997f9473fd1325693d6421d823d8792b28994b93a6eb531d1e18e0f26b47d1d472511e3dccefd0c70f28f93bcd8719)))
(br 92
(k 8 15 0x32c6145c993ec46ccb8b91b32d324dccb7dc7419717266aa2a499478bf7dcac4e952309274c8938b93349df6f316165a1e133549bc35c8c3089b4f6122a461978ab46c8cbee4e9379d0409b3f92e49caeaa2ab1d5183094f42d5424eab2b8d899a5e45c30d866e8783fc5c972460de9b8b9864999e57550f70d7e82aa3ecde3a8787d959fc21d464ad268565826646af10aa3091a362e33a6c0d6851ee46970613d86138895d251925631e9f5542830abc8cb1cfa9379ac414717498639321ae4f41918a3ac92d4cdfe1360d7234b8975593349d3cff6588bcf5414ac45e3aa7ccc28e8223e7b2779c0496a4e2028ed866e4269248c1f69b5897f374bc3ed365faa6aa1328b987239e9170ce47b0cfb1493fc265711)
(br 68
(k 8 13 0x4fa3e8e6390f130f3ac85991f231057e9e7171e6fba2abc1968d196fba2bfc4cd173ec924ccc7548c21860a32d0d2cc4cde6fb3ca9431c2ee268f92917156479234be1b137e8599f64251386a7c8baee3665845e4a869f693abc434ab8ba4ec312f0bb1786c25e74110d4d95e618cb15ef32cc18f2345cc379c368a1fe7996649d3721c79b1df7251e70d8488695663bcc4e53d525fecb3eac43f8ab4de1ea29174bc478ff2b849fe45c4f9e72328e8b89bbee8ac328e5da5679c9c5166eff07da7e6e979472c33795c264b1108f1f6228d9e610e9ba228f1598ba4ef36188d91e27323659f5ff01)
(br 74
(k 7 12 0x3fc61127424e6465134251f4111b9385fc6e3a4e499a731b7fc048690d4d986087b0aab2f24a8c842c5eab1b2aafd0b543b2dfe25c2163679abd5621afd15e4bbcd3ab109708faca1c4399e479f6261668711e1f74739a7c3f91f3d4361221c7f1cc45e8aaca749b9231be4e8f6184baec869fc730c33fa3d4a2ec994cc9989f12ebb20d3c1fd3e4ccce80a6c5d8bb4cc65fec1)
(k 8 13 0x79996bf0612d4ea4e87f8dea323c849ed1a42a6c11752a467fa1536c1226579fe32cc152a663fc7fb04cb3cdf63fc899fea54c8438d2ff2bc5155ebf0873dcc7ac86d2747daa4a3a462edfec1a2a6c608a9899661acb33ed7ea59287db2c4bd238984e952b1176c17fa6e1a710c21fc8ca4d323fc67aa6223fc2ae267facc799867f8838986720e4a1572b7b8f367a6d8226c4ac9f3cd36ab13e2aa8727d9646ccb5f85719d36ff0f35fb1c31cff4c851bfd6624a97bfd371914613eff6587fb2d7e28ca92d43dcfe43b05370d589f45f860d64bf23c6391e7d618bf0c74ca6c47cac2c66efb0aaa6d62136995fc6c58a2e46cc75fbcc8b8c73e91ecb8e8b128c2654b4386746cc1588c11c44391e7d51a6c4f62e1328707d4dce443cf646cb11d4cafdff01)))))
(br 128
(br 150
(br 127
(k 7 11 0x1112670732c3ee22838856587dc443ed8f1b41c4898ecb08f88a3626e0e1fd96b5a5a1c232914791960a3646d4b4ce0e9524a41e66444c320f3313665ad69654cabaa73316b4b8d8a5c451b7da8c5aa4a5194b838a9a96a32aa998d8a911249ad596bf)
(k 8 15 0x11b41c8da0e9313a6390787d1c92a3646d0e4949da38994e443c958e5548f31c35aac2d6be9d83c8c7d8993ed0a0fe63afca3928cb0ca9928c329264fafd6b111f64ed5351e4a1478ca3cc15a8c108f8cc951b41c4ed539296b1120e5ac8d6646d112a6a3c957e33cf311e79d1c8da0f234ac9c095ad8d69911b2acd6b59189311e86c8d1b10d4a97ef316a494b55fc4676af1f683947579474d848bec39952b55f891c1d117b8f329f0782c744650fa3a462664c85fd3d8f238d821527470de4cd4f4289d4cc8e0e15542a644999efb88ae42ee1e3cd539392541d2649493a1ec13cc4ad5307a390f3ec52e4f251ee4ad27a5895937a5cc4a5c9d7eb58888f2aa47c94a5a8e4794731eab110a7a86522acc7aa92747c1e46c3))
(br 156
(k 7 11 0x4abcca33dc54e4f07162999465a98e20f599395e21ca9aaaa7a45ff1b24a2162e10ecb23ca35a95e4cd0f618a9a77252362a691518c360a542551e51ad64e7fc346395e45c4d88f95c3c4c53647c8d8611eb511e9d11e23cab4293aaf1461ac9d4788f5788f4192383a4483ace4f05)
(k 8 12 0x137aa955c1c6c137558da8c55636bf3dc11f338e8a3146bf9389b8c765ac40cb313fd36a30a19d9fe26c8798afe372521e476667991d49e4b050a98e81f4917fc94398bf488bb589531d8d90d1464790b1d08f50839a54851ee358cf1ace68f48c964e24e26c4da8c88932bf8dc7423e66618ff3cc274ff7d956a311252e328f9389b136a303fcc536578cb48afc2a66254d3b9389117f317fa1e3725aead49e87d9673d8291151c4dd3b11e5dd2cc7aca8451e3283ace4a24a4a937331525dc3c18e2228fa5d664a2b32511e4eaeb3d4ac9d865243b90e93c95fec1)))
(br 123
(br 134
(k 8 13 0x11730c8b84250ecb1ec9b9791730e729109b97a7c4bd174894a0de52cbe1261aec22e5acbd363d842a6c2130f4d9ec4d972537e8a514aa10bb97a6d820a184ce426c9184aec22529849830f2231d47848ce48baec2965a8bc3c8b96a13749ac4a184c75973b272938aba152711ebb276b5ce64a445398ec4c2d848a8c3ea7c932944986152a84f61431d22e4982e4dea361a44d624c429529f122609530f24b1d122284588a348952609bed63f4b5a3d27394d85c84bc5d2223a48c5d366f21c43a9487887ced22214b52a4abaa6918ea4d9733)
(br 146
(br 80
(k 8 11 0xbf489771107b2ae962ec47aad4b2722e8884dc1e662ac54a6e46c314a8885dbf6569985493a6193e9b0f65191eab91c74184a94e5365d8871fc438fec15587eaac489769d3d8a91369d31cab51843ad4a947c4c4a48f9786525e731368fa3821d866b27254a6ccb9993911e63d1e2609321d3667156475394d9ec3a9763b912475474dd368f05dda5374995643b2e76127290fd338a7a1d967319e528871cd268f14a47aae5709)
(k 8 14 0xf69f2ac4faec52b2c4cd864ce122449f2ec489566393b3989a6c56460d145598f13474e2658a5a56715f82a5229c97613a91123798991184a6ccb4485593a7113a55a4448a1252b052a6b0b1304a2ac68ec4407bb5a6ccb5898227ce7099b854923073049511795b2d5602bc4d2260a6c2773984899ac63acb639f427e264743e9531338854a7c84aec54c762229427cbb4d94a1d4fb130a54ac258228a99c7499947a5c2452d9f1314189852a5489848712128988cec214a94e6265663b2348a3c51d4a4891120f4709b5868f2f8484f8a5a459e9d07b26cbba3a3cafaae2652d3908f55c7646b3))
(k 8 13 0x12383b0d091458ba222d50f45c8bcae1289bf47ea1242823e230907b889f4839fa88b0e8a09b4998e99136a3126cb23d6b1d414245451872d14b098388792309659095141ed7e659664251ea58894142430e724251d658ab83a4447a4e6188f8489d8bb052b3d0bb6091148911969454ac47cce262845da5b0712ac1176428735f9451ad2a19c7352cbb50bf58620e658b37ea44b109b6187d5ac442d60e658a2b0c47ad622176b50e65db0dfaa18ec644ac91828911371d4ae1210a24ccf14137c8cc39691d84a6c388829f50a504c396a12ab8391d23a184ab4ee1e091a2ca4a58bcb487850a4e3b096589ea14849d49dc3c215860facb2143aa3e131d8884b4c210e9784a84398a14b8a130861444b142c7418673185430f10945e8a828c34cd5922e61d163225cb2a144d9564796705a4a45fab9)))
(br 103
(br 126
(k 8 12 0x48acc41d1741522245822748ea627f98446aed629b1222c4992453624567191e65d82ed1a555193aa6d630d0d6868b59888711b899fe91598b322691176b11762ec9748c6488c3425a612464a42830c1e0b314da24838918d8b128e46cde918e90d24a988de9d2b2a3a1c4c53a47a462621c26c47aee670725235a1b17618c1244b32c458982555229b13146c86cce0e304910a69719e2ebb7fa54828614a9052c50a2c44cd2e4e89758c6de625c2c6aa8511361a2e95131899338bc1522b9)
(br 132
(k 8 14 0x838ae638735f89b41cbf59a44c11fe24427cca8559854994ff4dac44784d97e912a426d524890a5aac64a3ce0b3126208fa2cf6228289f2a4b5266488a943a0e63a6c444b14296a23d22b392a242cd0a5a8a32ecf354879afc1fd45799469b5887fa347fa15830d0f328b119894511eb58e87fa3c9ca8c2ee8a5d3061a4ad2710f1b23c9db1c14643c6c8f349743fa4c9dbfc44cbb3d9825186118eb591ea92ecba0a947a1ca3499ff3314619ca37f89b44ca30755a92254a1d1e26c47bed8f470da1e8c244d3b3ed4b488b12fca38e89b4ed1b44d4b9c94b184a995833d1d075dca64aa120e798175530711e8ec44f3a289ec44b142a0ab9)
(br 150
(k 8 16 0x23cf305dc1d1b4da14b516a4e91b308b52744a985fe992e47991b3cc79cccc728d365caa483a367f91741d1b988991ff258c87fc6c3fd314d967074491945c177314ec1c566631b1468393155636ff4a83fdf6429331b0ba42933075ca448d8c77992528c61bce1a236a38b84cc7b23c994953661973472562e49b8da4c1532b2ed862a4912ee625d8391b23c466964ce36a37fa843e83aa6c3a89b23e7a7d54859cf4a32aaa2a367fafd2224431e4a27afba2a6c3cd524896abf4487d9868f00cb4b3db0e4a9d1f6c72967dbfc5a89d61d6d420a923df67525e9ea1573110b55087d1272ec738ca1a952328b917aca22a161846d46a12367d9361fc915da55fec1)
(k 8 13 0xc7898a35fc94186a12a447a464a2ee0e2b67d2b6c388823c7d30e0ab979d142c45a64a914a883c341ed3b25508b109d98a44b382ce428c8f8ca0a0875089159a64f328c888875083aaec4a9ad228f9288f28e1ab5035d16321466b2ecff928bb86831e334718f113fc5dc3542c116a4a838a44934449cbfc7fad54244cbf13a4892688d157212a5f8b52864e91117489598ea6c253454e60e14691139b5a6d8f1302a536a11462a536b18e8b15d89b09b63c4c4d966b12fd22ff9289f172f3162bb2ca26e66a905889d50a6e673910eb53061b1b))))
(br 93
(br 74
(k 8 14 0x24ef321a49e129f30c27e126713d4fc5c96861a2f394b522246126084d95ef327d171429289f98a7461a3e67591420b527563174d811e849f73d79c9d072124c86758c5d5e13d4cd1f0761a4c30e0e8ba5a264a11e665a46120ce4bca5fa3cc7b1e6618c38b9fc22f0d99a7d82a5042c1cfd3058611760a94c33f8c115efd142658af798618258ea674fc5d834539830d829f20e79abd3a14260892c9d229f14257a4c84a2621227d83259388cda53d83b0d1f4720e4963613392c6e724958226665a0f0d0fb33c9448cf61241ccb27a30a644651e6593383a848d99630c9998e0e9124a8c8c39490d99b065a52ca5a3483925464cf4710d4ba2e1635583ccdfaff)
(br 80
(k 7 12 0x52ccc30e6611147b0c47c268f2505ac664e083a252792a3e1249509096a3cae4b42264b0933bedfe24c5d26c174c186a948ea1a11f0941e4aff998496125d12584a4c7daaa11e33c264aff12d4c90d609fa304fd424fea594cbc23c52b061a23d1b1867fccc83861a3e8f099288bbfc3fcc347d1dfb1307fb2c9919d6a14b3fc943f92533ad6121173feaa24cff0ff4792984991fea3ad5fa3f586b1)
(k 8 13 0x264264a54db04b119647a4e2c68a12260cf65a22e5991f13136b17e88892f2c5fe8991944dfb47237171823fdfa12f99bfe5b07182489178d8ff20e8b9ff3d969fab3929c441c4fc5ce22444ba95961824cde6970fe162608e3337f897ccde60b13bccd87072963ce1e20e659e69114ac19684bdfa65d2e521c42e8e2910e2b11fe528a52c50537b0667174dc341e70992a0a1054fcc5fa8692f1631b27af322279a124c6361adfa678b81be1a9ebcd2e30c93838a508f9ec242c53d8bbfd9624e24b45a3a7c3f54a0914ecf53f17236849fa96bfd6689)))
(br 88
(br 153
(br 92
(k 6 9 0x46d073cc868ba23246c3483c150a910f32161a244cb0671dc9721526f382c24519052549e0ff55263053086b0d6af232aaa8c65955868d6934291912b1d4ac98a1a8cbcd2efd)
(k 8 14 0x424b52760e8d90d609fa870878d89186927236874e8fd304fb7fa7c798871ac938d91b41cfd7f8f31acfb4eabc1230d8d9e6436121454f555465230d608aac35fa971465a824aff51ad4518b51eca392c241adfefd43851ad421e4b09051a750efd61a844c6362d461232a945c977989d8283fd6a79c243fe126111227cca26e653fcfaa9928c33fc54d15091867f8b5244a9a28329bcff84a8c424c228a77549094bbcc1f5524bb061a0b5339e63fd1d2c9432546419d6a0b3394ecc44e96b0d11d2aaff2ca622d49d1379292faabfd422d555869848c861508aa9d61a977ea6c21a617e90d5a90d5483bc3486a32c71fa4dd0d5a90d54a6e3a1374353e1dc1e50a5731d267d24a9884fc95422d4309526586a6c0ca63c96b220b3949a1e12cb))
(br 163
(k 8 14 0xa32568cc44a298e284b3576327dc942bd3a63973052764d9f630c4dad4fb8889b838c72e59613b3d18f312e60b0f0a3509112157231c24d3227b2779ae60a0fea118628d0e24c9f0674993e79a6cc32567da1e6e651360fa50a6cce14ca37dbfc799f650b1e4b091962d505555361368913a953589b1874b09e429ae3205ad2d7e65a1cc305ad2dfe494b54ea6e6231c65bfc63c245a89d25eff30a6c52dfe21d3a63b0d422964f23a98aaa4c60a611464993146461a2f5535a1572fd)
(k 8 14 0x22e1ac7d2ce4a41d113cd874507d598ff1567fa1479a752a86ce41867da752a12a9186b049385597259c8cf3444cb4291128acb54861a74618a9214faab4367212b2712ac360c3cbc97e5988727c7da4d969891224d2a2cc4c596599f424d0a955584fdac794e51d7f860d147f92a65a161a4750f28d0708595b2d1110521526f35cc248b843cbc93b0d171365ca126187eae4aaa6e2e7f1224395641cfd61d6cde2730f15e43d722630f4e586fd9181231b92a1b39097c25f62aa751726f142578dc75fe23b1b28b0f21a50ce432c475732f82a1a3eca14e4abcae4b091314361e4c498c3e3655c20ab94bcc4a195bf52729)))
(br 78
(k 8 12 0xfd418fd87a2487ae48e90f5c88dc3c4c986fd989c487a3641e5a1470d9c8c345c46a0a617ea4423b454e5461fe957e87fcb51b7d89cc1c23c7b91917a5bf5860ff30e72a311b7f986fd92a84488ff2456630c8b986914a9130fb48bfc1d49544d1e48d0ec350b042a5363f57221cc31e612ef354a6c185fa46cfd87882d14308614bbf5e6b998886a8c20e79c9e8a1370724ef33f60ab913e438f31fe98c1cfda590d07b4f883c6d47319c8f324a83a3c92a727da8e4e95488c33fd190a92961e79c344f886ce44fc9d224d86b23ca292748c3586956091d43479bec5190d46cc17dd14185727f8c11ed2e9507714649b1d221f6a3438a90c143985372518247841a1e8751ad45189b1827e9ec4da8d0e52ca59071831952cd644d1d95c9c4d84dce60e4f47b0d4333)
(k 8 13 0x428872959651c2461bf4255fa992e441512225965caa442498bf52a1faa51f692a1b0910f7ecc512083c3d0b2d282264cb82c244ee1efd5c9840a3414c2b942a722948f2e50d0f243c87c14c3317e9454c4639fe8e882c3e62cb1968384c5471d8d8a320f0587ae552711fa8291b92905448fd28e1a3f48d9faa528d7e3f525212989f6892129c8fd425399d92f99c35962fc96a132f25aa2c1c8e92daac6cfd12b8390f41dfb055ca4446d0707130b2c61d1486ce52548822936a2c5cfb1ff2524ac324b2f5485865f1d11e4e5964e5470d065afe763ee5e9c851bee8e95c96120e64ba732f22e9d9fe5f90d4c48ea56a54965e6130dfaa1))))))))
(br 134
(br 82
(k 8 13 0xf309f3cd36851064f9e6a10bf2161e4ec4cd2e43ae4bf79a7431c9d90926f154ce2e9f2668a8b5196128765ac44ce2e8a91128494a7a854892714245d0b334553e24e94a2aa123621d0583a161e2932910942cf416243c250b33149464c226d1942a7a94cede6a71566583dced3e2853b32e1ef712f7b87f25c798791ee718ba9c899ee4b60a45d4e45d073fae50a1ac7f1ec8b917839e76309d9e69741e96899299784aa5f158b9177b9c542097a6cdf171e60df4b54d338bc248bbfc4f9ee3dc4f4df174bced96bb)
(br 97
(k 7 11 0x7d5397214b89bdd2788879a1d050d2a32ec80976b996867a2c8f1ec488f6478c74dc4c8887b9abdc7ba0243d019188f28c87c1cf39aa1d429d122405464e88aa032d1ef1121536404cf3dd42b505d9dc8733cf679a0e13ebb24ecfb988745c9c93e79a0e9d27279c047db3c8b87783aee5a95)
(br 103
(k 6 11 0x1394d89cceca1444fa14288c6d3b10a9b4f8a12768144577131e65d858a14bf2856b0913b4a883a6c955dbfc93a3612d82a348286f3fd3546a7440a557646c9acbde6b9)
(k 8 13 0x8089b7b84057e911058b9ee9b5da3465a024edee0818ba4449d1726e670924e405338bbfd7623691122a1136848b2ccc93cf50148ced4e950a125a9b29e2a4ec9b7b851bfe02b520a7b8f74154e4a9013dc3baed7e154854448a9a42ee7688a46262543ee025dafdfe9d10122e45d2245d3e80bdc45d055caed1a32ca713e87bdc7f88dcb573015a8f720aa71eea109b40a46122f72ee231322651bfd3aab1222d4fa0bb4e96a911f57e424b51e64e96b3b4d91b3cc46cf3a2a1c8b9e646cf343c247d20a8c8654b976914a88c9fa7d202b58887fa5427d2b0908759913539f44054e3fc8cced2a91428488654d95543a542ad221bd36244f343ad41f4878abfd96b1))))
(br 126
(br 80
(k 8 12 0x4ad2343a9699b0c618b9528a54b8c30ab30c87a2825bcc8730e9e9da9652a714ea788b94e87959567989f2ae2627dfe25679a1c879e6c7226a761c544561e488ab2225aa4b094f865a1cab117256ab89c6432d0e3d830a6d3e55c954a4d5331372352d86f71721ee4ac244abfd3e3fd1326af75584f91e956192f129a7c5c99bfc3dd0745e4a20e321ff2f293178ad8c94913252bfa48a78c89f29c7fafe4a71296a3a76b69474ee3228eff92c854abb)
(k 7 12 0x5da6ca72cc25abb7fa74a51fe529153dccf0c28aa9cd233cb115661a76a73b8f72947fac5967d09f13647aec917f8a723d863fcc35a8cf44451d9eff0c28a94ec33e94b190c35d8cf186bb0615891f3b3b89e9febb176a5109408bb465557fac596950ab8799630c913cd3a41515256c32d4a4a954e32c32e2a2d522ab30dee2768d9cc594ee9727688bcd9e33cc319e4ac84a3d568d196950d665a9576b9))
(br 130
(k 8 12 0x2950903ce7b275289d3dd87194048488f28a9d61a5433d014684c987194e8cf30cab0a76199e5596493a266b1868f9eae42453a3dc9ea9c9d5289389b99a76321ee58d342c4a5a28b314efb23e133d0914fa752a4f429df65991e9d8089d1ee4e847cf50aa50f72ed1aab5ccec212bb4f99e5285d9cc9d23d8630cbb33e4a4ac61a742acc383aec83b3d7224aab33c8390767ae45c8c72ae83ae53a11e7d9dd2ac380cb47b8f327c8745d258481e68ba42975da9413283a2e8d8092b7baad72cb)
(br 90
(br 138
(k 7 12 0x2e453556588f3529f441a56136ff30c4d9f60221e2fde7494044e85fc9e9b2b5cc442acc34d97e3fe3226cbf80816dfe9f33cc34a8ab0ce47b3c518bf28e031115680c6d2f5ccb43fc9291e4ae5e8da1c5c88b21d8ef35293e1f421c43b1cfb0914645bfc1e72b46d0e4ad1e3cd16b9678439f4f705191f4b96879a1ca33eb3c21d461d51e9d61a8421cf75584acfaab18e5cbce120fab1405fecb)
(k 8 13 0x2fccb13a951274e8cb6389b32dfe7d13e1f41f54e8532d6212b3b11e43a853b33113163091bcff4441a64ebf3e92a3fc3a9f47f9869d50b3c30d4246867a3cc70cb95aacfa30c888c350a571307d55c9d3af70ab3e855c453a444cb4693626c5991e4d92a8d22250a74589f5fe0753e93aa161c0411ea161972232519f48ca544397e4f8c78491724f192b695c1d863edfea122297a0e8d90744483d947d9d497a0e9d4591e55ae59e0bf4ea7cab12a5fb3c41d0e5188dafcab67ae49d936445f655d278d87f28d5617f3b17f1b3ed9eff043a8433eae79a0e953985ca8c9530b0e032d))
(k 8 12 0xff07d8cb0c61ae44047d7f87d255862ec5d9ec8f28c5da031b4bc47946c35ccb426d867f85fbfc9592d19536c38087d97679a56cf2929ea56c35cc4421c7d526265253940499aedfe1ed1b4ac3daecf35c843946ff55890a664461e8729cc70566671943bcc8991399a1e63a3c1d69243d013ce324da8d86a109d8c92a5c92b43d2f46c4a972f33e8b90c79292f5ca165a4ac849fe9b1febf17e10f2d17f37aa83cd1abfa492d959234ac95a46f39eae6221e7211374be12899fc525e6c712f3ce42879133fcfe29ef363db4227492fcfe45c9f0ce3fafd768d12f4b97e878ff10f2b0f68d9e697d3c3ce12bf3fcb5423dc7989b8baec7b8f30de4fc5d774f18e2e65a4ad2f45ca322f339ec245dbfd96a5))))))
(br 127
(br 93
(k 8 13 0x14a4fc8456a32b144c1f54a5893ebf2324a5199da264c498c4e664cd258f85ca545297aa1142284cb52a2c1a492a12bd30d5a8f0571bd4a15a6f15d6244509465255e88d2f5869b05ea6d125097e2644cc644657a8fc252a9fa399c4588296357162574d84695c659bc8b5f91142452d2450a3f194f82c61b3347c34915508ad224b98fc84a48a12b6ab11125435622f51f2852b293fc5c5f8c6267056798644d4b5587f2ac3a93289b0d426585f132849868f2664ca5252e127f5ec1c0995ca6284a33058f8b92747d112ad888bf2242ae4222690a0acf4e85d12198d3d4ab92b4d22265f8bfa4a1a4a9090c3414a4e229f291f49922e42a55088926250a1b292648ca53170892561aa691b59c257a97)
(br 103
(k 7 11 0x1564b57f192cab1a62a4895222b9aa8952fce62acbf8192e91099988b130c45c365230e32116975c86b1ed7e162771624b51130a2a870a64dd3b848b145a5d36f30975191e23c9993b1d612973d9351358fc144151e86ca45889123d8711558b920a69276828b15ec649a9338293558c248289d9a4bd8692d45e3f2916227ea3c4c96d2d861cd0d8bc4536ad)
(br 88
(k 7 10 0xa32accb2fc32d7f190954388cd1e064ba4423e32c9ba3c64e228f194c51207716e62992664163f094652a9f1155e909136992fd2a4548ac44fa42452843a34774aca61a47d4712f3b0d688afc2d50e4d94745b2c4392e1ac43b2d1f3086b2074747cee958cbcc244456829a9f51288825cbd86cccaac7e122f44d91140cfb471099dc7e320ee4baaccb28e61a4a8ca6cb304a9de8212ea579c3652ad)
(k 8 14 0x912b43b9224a48b96b114155aab099828a4c5e2232cab0ce9b5ea7c2ad2e8b96af31864c93e7990518e264ef0325e425bc9730ca2aaaa4c5e22122bd27cc30ab32d3e4bc5e3227c4fa42979994940c2fe324a8ab11ec3509d418f4b40d86ad17e22d722970d558b94c8c761bce529d023d865597ea1a488f2fe321427b0a194a2e9b1428b32c5262222c40a6d3ac30cb8382827f4689788c843fa3e8da8d13a4aaca48829fe528caf55a46450a322748998a6432d4a5e917569121128d2948caf50e2cc34ab48ba25465fd253e08d86a62a10aaa6d429912128d5a23445c9946c845ea8d4349222948bf98929266329d07d63a2e4f9315e898d045097b494ca25e715))))
(br 97
(br 136
(k 8 14 0x9d16a338ee21f15438ab7b85dd16327d0fa3489d22ea52cc343e85dd14aa2744e932bd32854cc74ccc56b01080a1a4ae926912b52e0299328818c9190ca8cc354aa7043c0536454fe1dc3ba6d76122f710e469330108723c35a2d32cf5a90f3dccf0811e5e687a9c3f916bb528a329695a1c21e959fc8b25687329645390f45d2b43bcc458a72568781a444787d53aed3ab929691a5624491c044f8b543985ee31c418b22f63245656874e8692324a656a5539354ad130fb2f1ee95c5420d4ea55da845568e5567e9a9291f6a99195553da5c5cad9f613a509ec8fa5c7c3d91e2c68b2314a2e66b132b8794a42066a52ae42967b0936847eb329081279631923e588819ec243ed132da42794184d529a5c5cad88bcf529a5c7c81cbd2b0c7434c22d5354ec4e92ad)
(br 130
(k 7 12 0x5a94a5893a5ed2d0314aa70a5538a78185da744e9c57b1913111f092b28bc647bca487a56c78f93111567976589171768fa67594ec645dca57a29c98a3ec70bbacca606950a5834d2d8f1fac89fa675940c479625daf63227495bec1ccbb14e7bd2eb31f94852d9e5d9eebd0759ea965153d52c7e12ad19e45d071dd761fcf714aa721e1cc7f1ed5ac71de3e23c35a1c3baec6390ecf0a54ca9e06b9)
(br 121
(k 7 11 0x1771710d9489acae02678a52b43ba55772d0aca527f8b8b9162ad26a94a54753b90121f314a494c654f1f0ee4ad8e5684851f9a9dc4ea1d721627713a58a1d364a490a5286cbcb1c7c8a8eb2b53c0c58a0225f178688f9dc809631731d5a404869dcc74aaf4a0863af421ca74aca68e2e443ca48090f94a3e29e2b310955dc266a10629715425219a89594a9d4aa1)
(k 8 13 0x23e5e8952e6073114a1dd624c44ad6606115aca6d7b19131297358184aa665a2629b5ec042954e2957223286a0ebd47d031073ed7a834a92340d0d109a5c7c818738fbed5a274bd2946513a40d4ab929647d627bab45e9ee3ba557615abd2069511f40d25468a5a6d7a296bd47c35c0d2b2380ca49487d4366a21b354a5021f7291f6cf14a2955a29572252774aaee5a26c9a94abb14a4252a52eb29a92b9494c568aca52ad21294a6cfe2128ca54ad4f92953cbc081589de96a38f8bb13a205771921294c34aca6b011024d5564254186891246409ee9b10da59f6a394ab42526523281275362527f07394a1a775d88ca7c777da557a504a0a46bd09520c55a1a8ad054ea503aaecf7848bb48d2b172339474b80cd47b8f72557613295106a55394b4ad2343ca54317))))
(br 103
(br 92
(k 8 14 0x952d48fc5c8a92abb03ed357613b909a5e6a50b54c8799cd152ed1a2a73b11f809e69915a8091b47de623f175da34ee132f34845a81ae9f2347d330181cd45d84d91e793dd5a3ec99a6c8fa652a22e84aac9b21242536ad2ec809e65f25a81a2c46d034351f9a8fb23e9b4aced1a1f73b0f74d91e3ed3147d761373b22de66952ca484a627d8fb569135d8bb1ec94a4223612410349ec774dcce3e465134c6070523e14abb3cc9bab47dd94d22ec4149b25df6ad3d90358c81d542054eb509b2629ea3286a2d4abb08f26d020fe9b52ab65f11)
(br 132
(k 7 12 0x414b112e8fa8cab202589e64065292879a2501202779a89ec7d2582a6c5395627844c44bf39ad44d9251e70d34a943ce1a495054488bcd602bd1f68f92d3cd4a09b8fc5d7a22e409627711e0c29b1ce1abd9a8fb47c46846a6d7b2525a13b54d370d5ecd48697aa59488f28e63bec4792f7daf427d4a4d92d4f54522e33d2ce71f828a509f399d4588733ad5447d3e194b597d2622ad)
(k 8 12 0x2544a9238fac44ca9248e3f351259da3e2ed011768dced1f4682051a8cac45d83ba36031f4aca42251a4a863c9492a74958fc142c49f539322c5f711105448aca02b1378839bc2260f052024fc8e4a12eb1415f60e663a551508398f0191c9532bd12a1a55a8683ee06952b490aae96976136539a5e70d9481e53749027cf317a4ab6224bc4d906b118e3ed4f0315a4aaf6322fc651e67d28e2c5e64f8992528341d2a46cbb5fc0c94a0a14e5fbce1a17ef33e9a44f897aecf327d36bd98a945894a47cab8b85aa4a4ca7c47d0344c16622941f62e81ac426e2ebd07da6d3a4bd8e27d1e51e07058c84ea6c2d49b2953e5dc343a9315168e464a55d9f4a289d5da249aa42166b2435121f52d4be321a47529497c5cb5a4ab62313)))
(br 121
(br 132
(k 7 11 0x1a49927a9f1420bf50ca4d2a513e53929338cb43856c44cb26286ca42b6225ed1c9e1f49eaaaad10263a5452c34c21a50d44443536bd4bac422f3546850a55354c9622c412e494d89f39a557b0117286a52129589567729e1e14aa78d84a54aa12f65e294bd222659f4968b16584dccd7b0d0992957e4aa862ebb)
(k 8 13 0xbb29c952ac23e81c048daee6a82a2a1dd032ec8192f94a9d2a9922a233154153a48d592b31b2743ea052ab10952c50599947202ac95944a5df6163374caf431ca75694286853cf486ac62215afb176588b14398e53c344b98e4392f53a86521f64cd3ecb027d2b334baec4fa9c538c765ac6322fca3a5e5fa844b8711f59640c3eb2d7e9d25257d7727c7dcbd2ebb17e348a38fa99a1cc765ac4868654f91b22b0d4a49f11641ac6062fc8a9f4d22532f22a9f50a9e62a514e5a847e2e892ed1a31c99a5c53e0653d170f73365a1c47d174bc509973311999ced2ebb06b4383f459421f44da04909318aa6614c6b94a2cd2a752905294951764e9ec12b2950cbc889122fd3a5da3414f1546501819011772950d3c1f6974e97614a4860b2f53ced32b9))
(br 130
(k 8 13 0x32e32a5233131969291222e4fc7c8bb2d2a27c8fc5d5b0913194898a6c81a4465a96329d13b3d865a550ec704fa763213a274c758977198984e9629b0b14554743d365d9ec99a2a58a1c4793a9f9889f063cbc9f92bdc43a3263ac44f9198baee12bd2528489f2444f996324ad4743c9f17621c9114e9f2ed47989472ecbd8cc4c87a2e26cb528e4c676bd8fc2512233131662f43dca7a5875224e66d8fc255a2d43fa34910d22650945d1abb2b572ab)
(k 7 12 0x2c66b013dc5095b1513efb1153dc54d13014393eb521a2ecf75095aa516a5d84fbee3e4351948def1309f8f9767b89f21c97aec21e7694a5ef75081ee5ef756c242ee328085dc348faac25dee5dc66262531f23e514ab156a17bd2439956156897b8a52557629b1f58c64267355889b22439a4453d3b0ef4b9aab50f7b87f1cc771354d94a6f5dc34948b30af3729650aac21e970d9ac061317)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [] [106, 104] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
