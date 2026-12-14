import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3`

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

def rootR120 : Nat := 0x2000000000000000000000001000200000000000000000000000000
def rootB120 : Nat := 0xfff800000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 131
(br 94
(br 122
(br 133
(br 104
(br 156
(k 7 9 0x9fa5e3f859c8d134a5fe870be2adfe438fd979ee10e772cc619022ba2d468f11610e7ba4d014894647c17ea7293fadc4a99a46d2f44c4cb34fe4bc1ae03134890124c9d13acd5189510635cbc35c4dfaaf)
(br 148
(k 7 10 0xabd0452cfc4deaa5063e17f550d248da66a54d5709d254fe47d233fba97428eaa4ac868f88fd043fcfeea711462ed4217e57d4d2b4fd22244f714251b366b4d2022447b9b5262fd2f4e9330954795e43cfd76454b3a573320295cfcfe99)
(k 7 11 0x176990c9938bf0832ecc9b2a3e6695d244064e9583fae63e15e47b24abc7d2b868a34bc254b9b38529d57f338ad043f45d9a69232c8327ebb4ad3217c24d22b764cc44ea02b494d124c13f69247c1d51f2b24e28e3f015c87ea3c7eabd9335)))
(br 97
(k 7 12 0x16722cb908b5f83b9e43b9651ead14597a461de362b6669cc34949314a4da4e5297e88f4e4bb0b936a0ec33f02fa84b9978369fa59478a51394f6aea1678359241ae8a7eab55f2b1392f9330d533e52cd2732f41939808a92028f202a3629015f88328c418ea8f5ccd489833cbd139ca022023aa3d7227e97a2c3aa3d5ac7)
(br 125
(k 7 12 0x256a9a969f96532c4d52295a764f3105cd35225687b20ca323c51a4d924bc8f10eaf28acf95c34aaa665567e5568a0755cd153f8f88731d3395c44a98c79f86d292a331e4e27e7fa1c9fa3ccf10e56afcc7998cf2bcc795c5412695126bfa9a5e17d2f1ee20d42cf25eaf9592b8a864863b2d2349938cf3dd2f2aa56afe662ec3dc955d92f254f74891f56a5c872bc56afc0aead5fb1e7f29)
(br 76
(br 154
(k 6 8 0xcf19e952fc5fb2c4a9764a506a10873f9394ad9e2e4834ecbc0bf99b2cb9b39162fc1750680ccd4293)
(k 7 12 0x59a4483405fe8710135a3e28a7bd3cfeb70a3419724f5391074559b3c4155a59abc9891b123459492949d1fa08673fc8799afc10f29b2859ca6d224c87043ca6cab6ade8227b114e53125e98d069614548c9c64cbd011228dcc43265f11456c22dc5796f418fcfc43865a1cfe0b31324c87478933355e4f515253454cd9f2b))
(br 69
(br 167
(k 6 9 0x131455294e486a6249e7219e832ee2b6101ad6ead2ce92152b786d2c051a3d525cc046791f399393312a50aed010f750ce65335)
(k 7 12 0x1274fd3963ab4bf127478fe31c8f629295f9a4438fe478ad638a32b57e791274be962fca30ea8f9a8a52b58eb919e1ac5f23d5a405130d689a028127a89c454219e40543393485f05f22a88c4cff3fab4678935087f11e979137fb1d5b393c85fd4c56d24629433514a5f88f2fc2b97cff569532274d2275550b1e5217c8095aff21a4066a8f2fd524042f99ec50cf9ca5656c343a8f6679352ba3d7333))
(br 62
(br 160
(k 6 10 0xaf28c48eea88a448aab456b0469091628ea348b332d0124ce4a598e24eb39e9338a8c59c9e42b67e97a3e3f89e9b51e6393d157134bd5ec9)
(k 7 11 0x5988a6a3fc959fc97b1ccf5083f99ea166ce45f8752fb6756d2443961524c721e5e18a877f8c5478444f6439d57ea919e292aacbc7f3fd2e2266d47b244fcaf23c26b013baac8098a87548ab2ec8a8eaad12256892b3a49055343aa3f359c9390c54b8911fc6d47cc425c955997151d5355cf423d829ccd5934f))
(k 6 9 0x439264bae45fa94438be3f8c96293924c3fc057218e9108163c057ea31fe4bcbe25e9763849a5cc73f8935fab4535355c88724c3de6a959a44aef2b4c467226b4f26a24d8f4d09363d5652a1)))))))
(br 127
(br 97
(k 7 11 0x142cf08f8a8d51c4b99091b44cfd1c65223d2933e727515b142cf458aaccccf4d9217da0c8d92962ab451e420d6a30d622c9b67c864626a90aa64858e9b0bfa4897909219a8b92858e8b0754b98eab99825c93909dd538dc044d8cd44c20d3321508835792348499a6d9e4cd1b26a1a4cda4a7b2344d1ebb)
(br 125
(k 7 9 0x2ec20cc9a9c7c9a945274a297264b165f111465f8a32fcd21233d28d1a4fe5f290a3a486d4ccc728cd231c63d251a4c443a7a5fccea715059ca4f234833b3d322533d099a9a5e0cb49cbe5355488aaca413649d155594b155a1c47926a94a34949a57721)
(br 104
(k 7 12 0x1530a1b488b32d7255aa74725e26495a9b245c91b1226b9c83c899ad996838aa52930b990a622ad1f9c88f47e6a1972f236529d2522626b2ad92c5052e6a1fe66ab3489da983369b291964ccd45b86b19d562ac993fce51b01129898871844c9436934891cc44cc84479333512244cfe48d1343ca51abb)
(br 153
(br 69
(k 6 10 0x48542cf0d54e89b2e46aa859e831365c9d42fd3a444355432167a4415e2aad29a9a891a2a9b172c72fea6265ab01090cd54227b1544c4b90eb5c8443c8d36bb)
(k 7 13 0x47d94d50ea62a8c1d476930754ea0228e80aa451b258a0f23097c62a027d0aa3e9d55a25c2feb680cd4b2cfc5fd4c809391f526c7509ac12380cd455652b286991c84ee33c5955590a6a7524c499f58e06f62b246ac067e1729c9927522205940a8cad3a984549929c9f4808cf4054299a9a6c638fa4d4c746aac4d8ad2846a9f450a6642284639a84db567ebb))
(k 7 11 0xbb1158099f530a99ae0267894a7b1b5dc8432c46aae02324cb2ad8a6788da469fa429aa34d55d8a993a67851a86026b16ecb06321d1a10f216aaed3233d1506f31e5313135486024d494a6b215dc8d174f)))))
(br 145
(br 103
(k 7 11 0x9964d2c52d22286028b11a2644cb5566bb091286725d822cbe3b8de91292469aabb10e4bcfe3bb2537330809ad461ee22eca9112221ca34cc0566116a6a6b01508335328b5c848d243250151d4c4790151a3423d22535356494595cbc5d922d54dc2423caf958b92562433580a85161ac5f23d7622d2b15351c0423d424caed36c3)
(br 93
(k 7 12 0xa7a1268a3c424d147a9e872dc8f91e56cd1579314f4a5cd69e7b16e10f0953cfe10e3f9f443a64d14790957a342ca122bc8f3c9321a2ab0aba667d3f899478b33455e871a2b764d0447859a655e11e7d11e8b559095bb5434443b155e27a791c44e95b4914982c04a2c4d1ec3)
(br 123
(k 6 10 0x22cab25e4895a80a6c2456622d724d89b6a8b72ad934110e3fa922dc8710e7f23d922ac55ab440497cacde9b6ac243593580a562dd92d11564da5ec3)
(br 98
(k 7 11 0x27256a2264a3410e7f64d043a922569932f2023ab0c245522b294a82ad3cb545c82e66668c14d548861cdd135689ac16024ad3526a7d156d164a3c48a026483d956959e4b93268228cb92a43f9466a9e46aa46120f6c968847d1c3dd6c4e9ad86af)
(k 7 11 0x973f47f0a14adaa7526606f4dcce0a2ddaa910de136689f55e1a26a90d33479358f826d1f3330c3789723cd24cb553a0996a9bc378beb70d164909265aa2646d22c9d28d868f1a24c8fda0848c247ea42996a986af3592923d3314ba08879988d54ca6cc443d053584b24a0a662bd322929aa54cd84b54ff01)))))
(br 130
(br 97
(k 6 11 0xb926d9e5697711202569069f8839789d2b5015f99f211012ee671317662abe9798e4782b5761c58b294055e2e59f2b047ccd8a4e52b27a9cc05262bc4d54999a3d771b)
(br 103
(k 5 8 0x12117611669528445228b51869164bb2229132447ce247ae53733)
(k 7 12 0x1aa8714134492af0de2428dd3cfe31e3e1f462b455e2368f9bc2cc7d22e9e305a27f10e89a3c68abe8eab25626ccb998cb22c4d997336292b7b8c92b448a744cd921227d345332f889a44ad45b14f618e45824abc992e6574115e95b4421cd6172912b51613c5f21d9632433d9d373349cbc898b91278097713a09414bc8dc85323dcbb4048dca5a2b7)))
(br 136
(br 97
(k 6 8 0x43aee7f210c53dd5b2f1771314223c45936cf9c92f23cbf568a129289a3c48542cf5dccc638c79791e0811c492c5578c513a3cae46394d4f539aba859f2b)
(br 103
(k 6 10 0x8fa42fb1362b7354354333116526121494dc2656122434a141a2c56e7264a6e662aaa52844895590a66a2a1c9599248a6ca2922af7dcbc26b4b515f628666d5)
(br 151
(k 7 12 0x13264a6c1d52e57a745c9921933d12f5b17264d86668489fabdf6c5084b1d36f7192959964ccfb4e87d99747267390da488ff2b0fa7da6651b258a32d39196c97ba1c54e1210ef77dadc2e516455324d61247c57a643f98f099585f292ad9ac5fa2c5f98e9b05693ece0be912b51663b2e664ac9b266244c97ba1c5191f4a642a2abdf693)
(k 6 8 0x2fc7d8fe478fb32d7e8727290a56af24e8f8c547e5623e664593347c57941356bf2b54e12ab14b4c8f793a3e455538484f54190c7df6b7))))
(br 148
(br 103
(k 7 11 0x4f60297a8e8b2ec404a115e9b9083398ea16189b09941a02a184cac192a36292b2ecc94853605fada4490861d55aa8315b419ec2ab2141a6c498ce6acac24c6790aed433308312abb2a66aa5e19d2a5fa468a4dc4a8a126def2b8a850a0c174f74997e911361ae3e99aee42fb)
(k 7 10 0x2fc50a1c46e12af0fb32cde9588b3eccba388b26c4ca132b32c4dbed272f1133a99a458ad2a495aa60d6f75695f53d969137aac3dd52274af2a58a5f847b14bb3dc9097e7ba4d5a116bf08b5fd1c2fe033508e7ba4d42c319615313458a2a8e32ea691848a125e24d7e7ba45f6b7))
(k 5 7 0x4c430d422b4f210f3318a7bb0d5247c56bdc1e506cf4cc847b99e244a92b58b09)))))))
(br 98
(br 97
(br 71
(br 92
(k 6 8 0x4ac157353c842e6b47519d48994682c044e89d82841666ab3c84dccd0b51bcc21687509054d885cd54691)
(br 128
(k 5 7 0x4cc82c8c42e2642d295fa0b2b40c0dabf15991a16a3509234e52335)
(br 137
(k 6 9 0x1091099ecad392528c8a350929464ff4dc95c2cf2ad11a408f944542222a14da12bb1119c9292731181a5691)
(br 155
(k 6 11 0x1f31b4ac8a90342c349424699f2ba289584d9a911869ad232f0551f3454254219cf3212ad3c84d4f679142289ad233d0a1294ea79879568889ad22bf0f3869f221679cd516a3)
(k 7 10 0x3cccc3c8795dc8c919233c9234467227e81a44bb0cf2b949f2712125194d4d495d157e4648cafd0215b2942484cd4f241484c343ccd5221b49ccbc48ceaa307ece65e8120a519a4465292367e4d49ac66662b4bb919e4be1e70d1e4519fa3ce1a28e222460b392572928a48d279e8a34167219cbb94be4e35b)))))
(br 95
(br 128
(k 6 8 0x9aa444a6a67b0914983dd34d54d92e8125682a2e85a1c95a422b25f99a16829192a5099a8a391c9bd96528b)
(k 7 11 0x4d4a2ca419c77372527110e2a517130a2cdc43917135084b93659428ce1e49322ce32b0714dd4625e9fa575b0675485f4090b374dbcc54ce29b89b8e285498125023cc6423ca4428dea926f0945ab419c7b9a8d5898ada8e9ed649eaa445ac646c8ba3a57293889b28e8b7b87b216a695a25759889ae1a91))
(br 103
(br 77
(k 6 8 0x28c458755490b2b09c9ee579b8855ca445c88ca74be978589ee779b95795bcc9aa9a355163552254d4701)
(k 7 13 0x7b414389e4ee4043dcdc7135a442566b5493a07b549d4674041c4d69150a1cad8a98d8917d8549dc5095719d5212339579ae569314226aa180933798968750aa33a44f3998711e642244f3a2aa4406b695a84ee071799019087148aa4a5121809e63547148a84d68b079ccc809e68b1170b2f8489e75b139469222345745c2cd6a3))
(br 87
(k 7 10 0x2b4439c43e642244bb8989128e021ec7ca1ce25302b501919eeb62349110a48a8e1623438a45767711a28c9785976177454997c4053a4e4549022a52938ab50114b2b498adcdc9fc2c8992b80d9c0f7358087b26aa5949d5226b)
(k 7 10 0x4e4bb139509365d93c829f26f202275765f0a61ecad972674d8750a189aec9e48cfb4ac5ca02770915ca029b3781d9dc7d936912ec2acee4d9ab017f885a8c9992fada166708ba6cab26b0ba7855a16a37fc046aaecbe97)))))
(br 132
(br 158
(k 7 14 0x2e421e5621cafa9aac2268f2c69b2be062bea617e9b2a695abcb932d264ac245975343cbc93a265d88f9595364a8e09b3f91e0d647d1d5e752ec23cbb4d95e9313657b24958854a97257e262ecc965a1e5ef9147325f23e43f91f2b888166819ec8b23e8f115cb3c8d9767c8a32ca88a4451b24ad32ea6ff17232c4451eb92284d95f353e44d95f2b64851936cf0b128536bf1225c8b94da3e6ef3)
(br 154
(k 7 11 0x8b1d4355263559f2b08b42845ac5ab010cf4594a5095b5192f4d9aaf319e51ccf958955d88d25452d463fcb1aba160228ea9bfc3c8d6b387b15d16cf48acc458ea214d5958ff3552a33c99cac88d1d72354ff6592314b42c5c21696ff08b99922d580a1c19f534d92f11b48eb6a35792345e9e12ad10f2b99c887888a79369725ea78ea870fa28d721a5564392f4da3c28d36cf17280abd0ac9)
(br 150
(k 7 12 0x124ad64923324cb4dde70d1e652c79d165e58c5789547d2c4ad3e4629e9733c2546ba7a3c254d6afa3c0ca39396788f162cf136bf2bde61fc8f12a588d6af1bccf19e6590147a1e472b12fa2911a586790e57a566b2529b17e67a2eb20de55a96a3252853552a24651e96a35c8a7aaf394ce2717)
(k 7 12 0x2467facc48ccf95848cf7474ae6eaf15687136126af2269b22e6e4ad1343aa41374ba6d5a4dde610e57de656b122665891cad179ba444444dd36a7c5e8245cbb043b565e21c5d8bcacf3a2c54678bb12f32c8595d149599242d0467a5f397c88ab241fd3395922852b62e2cb4f0cf45923478cf2fc7ca8c8f22c9b9bd153911e1728f2bd922fc8f17e9b9bd05e70d))))
(br 127
(br 104
(k 6 12 0x4c423d5a7d294692469a23c2cd22859ac642b6422ad1598b244fe0a2ec912166a11abba2ca45da62f9)
(br 125
(k 7 11 0x1191924cd37a69194868a516531516da784866e65a46aa53c97d8552354cb8c851d1d732d07d1a4b917287519553544ce52216334f10ecb48865a1d762e42be5e4b448d2d3b1979cd46495e43933484aa26cbb0bb4396557cfd530875dbe68a17651a1c973e89fca5194844b81ae527143d3d2223291325973d)
(br 139
(k 7 11 0x21c2ba8caaa4c98ac23252a4a6021bc80922cf12d37abc808f957a1c8c9f293a59ac1be524a55a25b6122b4d2a67cd55925554d15599a97358093f2fde69b0ce8fa663f85ccb545203352ab29589011e6b9469f2ab1263552e2ccd53e50ebb)
(k 7 10 0x11525b3f246858f332d0b5c848c2cf32ee33351562ad2e2ecc943c8464be456992325293a9560b9909d44bc8d9f915a9b253609ba98772a69b3ab24558c93cc754dae4c21764d602a91e6b922226ea6c925a9a972649d4fa0b99eb2443aedf333))))
(br 137
(br 139
(k 7 11 0x2aa8b2fcaaaae9729e26685ab52e1f4b927294a02c73f84b9aca794f9c97d5eab051abcd62e491458a31417e9ab014cd364a5332c4f931c2c8ea80a52af559bc8582e53675244c94290b5189ca8e0a1018ca728528dfa2aa75245012edaa87)
(br 104
(k 5 7 0x872421466b96abc9194f51e5264c14a08a397e877ebe4968519227b09135a1d5e1ecb2a1d7f0b)
(k 7 11 0x4bd050875dbe44b90f0b0acb564682947325f21ec7ca429ca5c8f0bb1d64287859f43793f829214ae22978579bc4f4549bd5f219189587b9fa5c10a579598e8f16795a7e8712e6388531d1e5fa2e161fa6f0a3ae67a752ec909fac97cd041acfe4787b0bb43be65e25c9fafc1d4c917c7b3ea3c22d3f2f91e05daaaca8b5fa1e1733)))
(br 92
(br 167
(br 121
(k 5 8 0x22c29936cf03ba548d558a30f28d0be913d936af07b206ab3e8f71358aa465313334a6d168f)
(k 7 10 0x4d52d1f28f08b8589b23eab42e2f391362467b0b36787f33e468b829478b88ba1c23e462bc8f17e6a7b85a44116cf48e0a4fc8f3f42f91f3519e47a2e1622c5310a8aa0a9b136fd8bc041f6a626ca99ee5e27a7ec85f20f623d567d9187dacc379f69b678559dc55a3c7d93d12e48c14fa7b8584b28c5990b29aac67a6e2ec9))
(br 147
(k 7 13 0xa324679a3e2bc255228f2cccb859ec578f33252b47aac1e72b46c244bf0b9c996931233cd563ce566f2467988f85a2c3cd962f8de18e7b2ac55a566f15679a2d1e1e68b0f645a3d9f33091326162bde6fb)
(br 152
(k 6 8 0x2169140437b245193663bcc559f232646859e62567992b7ca4c79a6d9f33236859364fc7942828cbe8b26d8e24c8b26d9f17)
(k 7 10 0x22cf90ea2bd2245c2c4be7223e8e4adf217c21d228f8589327242e56a3a2c9b67ccc25c97a1c95abe164ac9167bec8f91f12f0b9c84989159936cf23eaf1598f8ce9795845b3c19ca68716629abe8f1714617d160ee2fa2c45a6d9e2ad330be8b26d1e1bc499371710d97bed5ef3))))
(br 147
(br 87
(k 7 11 0x1234ac95a550107b79a4626ea905f3cce4c927af985858946f348e022ac8092f3e6b6599ec809226ba79f4252ad12249946c9858a31269579bec2ae0a7c88f28c124e24e4fa21a9c97d22931227ca1e16d1)
(br 82
(k 7 10 0x932fc870cf46529489193e5e628c9764885d8485d3c2f8d73311ed19ca542fe1623de611e79a2d9f372463265e85891216ad6387d15691a168b2464e5457c828e6b2985b451e252499a30b5f847a2d9f5b)
(k 7 10 0x63a066b3ec689f6444f75b10ecb08b478d1439010c745d6cdf2308b638cb4b83e9f697116c72f82ba2c59b451e21aa94a57f0b085cfca32f8de1aca347bcc5985f06f519acb34592b17e4dc82a6b5b2fa2e66cf)))
(br 152
(br 77
(k 7 12 0x12f2025d993233cc459e61fd9280b3c799233cd527c8799bd934120a7c8a9284f932480992ab19287122569be46414bf799232567cbccc967ccc489e67c95233d9221cbf33e6e2ec33cd29108567b252a4fd2105f64c55053560317)
(k 7 12 0x9333c25afc8f53c48976649f287117358f37c8c723c79b3d173710b5199e47c859e6c7116cf25679afc961e4f93243d95679b1c59916cf0c967a3e9e3250e950a6c5d53859171234e516cf2aa31e730b4890b045b1e167956891aad0b33d925d9330acacaa69a4f999a16c7266bf13345b3de65f))
(k 7 12 0x94c8c95a46f912b38bcc88911799214e616486467c835633233cc8ca430b06790be69e7d08d24e5224c8d7c8379572942cbe21a690e2a3a1739035b568e85c645597685a572912ba38591c652f94a83ab3c939bc5c388bb7c88747cbb256938b8911f2870a95697695a4e161c4948e24a69e91678498f62f8934ac2c95a5e4adf27179bec4e52997894a54a33492b177234a5f2d1))))))))
(br 92
(br 103
(br 77
(br 121
(k 6 8 0x47ccc9794d2a452a16664f13115242c36664151e7704c98757989578486d11e912168b2b22a4ad23a28999096b29466a3e668b)
(k 7 11 0x14530d3145ca2c444c5fb230c391a2e17c6f23e67050a5c5dfa10a4abf499a2f05488a51868f3ace43a94a8a846ccca2a7ac382882cccf74f441a950a28b3d27b351ef154c8fb25f090c7428fe48cc51f2b2a69a89aa62fd424c391a0a455054d62f011099799a4849508596a6acd2a91727aff22ecd21af98d8b399a99274912467ca2e859890d1226f06942c5e0ac9))
(br 69
(br 70
(k 5 8 0x7994c2c672286024889aa849d24de65f16e3fcc6435fa831fa41922b3)
(br 31
(k 7 12 0x485e73751c45cd2425632b14b799018b97c88886c45f6445238494513951663054550d8bd8c455219ba2e91bfc2963ce9a8f84c9c48cf3348a911e998589159d3c5f841a1471868a53e93525620de7152954241495afd1ec3)
(br 187
(k 7 13 0x1ee13d2c4757cd15358ca2a284b390d1c9089a94b338884ecce0a106c38b8a520a9aa44106a58691e7585ce463885cd452c1672415ee31c3b8e24788f619d61b2b1218284a96223e0b331f72108f7bcae2a4bca6a8b2b093a4a9e2dca50be93a6cce1af3)
(k 6 10 0x12279d14348f67ccc4489152c4ce3a8a11e70d222fb14b312fd8c88a5e828914066213c999f653a3a1c3ecea294ce438a52fd3c80a724b5154d68e829053e56598bfc1c5423ce1a2fd1ec3))))
(br 125
(k 7 11 0x1924d522b319225522630c92456619279c544d5222154a7525a446924bd2d4ae9a9aa74c68f2229a84acb43ad15354891515f35649e67b10e989fe262f33264209d2ecd5227e8852452b0be4ad5ef3a2a4c25485cac48d1e5a13a3c93c59986b299c48abcc79a83cc84c78683cc844e9b44ab1e2a12db1986a3c5dfa83)
(br 61
(k 6 10 0x48acc8f1924553540e22595457c87cacc8fa7a64508c71dc79a0a5f498f35f8c747ccc46df21674527aadcd51588c245490d2068f4e8f344542c3)
(k 7 10 0x414f93785d45cbe932bc4c93913b0d2652647b0c2ce2e424995888bd148bc141fe8a2549342c35f20ce936192c8496e4251e4250511b171fa86a0af949847d3c2c66a7cc2517598871fe7ca0a8f61c6c1fe2e122874c92b0f24ea3d8613a5296f3317e28a5d5783fd3caf5bc5c7e8fd4e9454d5223fa64508793f48f4e89d52b0d070b)))))
(br 88
(br 130
(br 89
(k 4 5 0x29e7f2026f07f51d0e404deff)
(br 143
(k 6 9 0x12f09b919bcff2163e8de24c6f2f87b9962fa4c6f93d0428eaf3e93223747404df4f10b4987e9bd361bc4d99c5697d5717)
(k 7 11 0xfd24449b1c2f9063c8569332b37a5c42c9b4c996872668b88742d327f27a5b47b927619087b0be9385833cad01438af0ff6397e8b2ac5690a3fd969319687b3833abc7f17e19d5e3fa642f8fe51d5e32c59378ab22dfea31414e53d93917a2a4ef27d10a17e223dc2f8fe37ccc49c2e720c62f8bf1fc6f41a165644499c8de61846311749a4693a9e5f17e516664852b7b9bd5b0d)))
(br 138
(k 7 10 0x5f95e93cd453d062fcaf3ad1c24d7e3f8bead08ea786f4365653e025344994990d655b171f6338da658ea1095fb2e56186bf23f4956c4422d963ec8b32d064d60256bfc7d9369789b8f88fd14be1427d917497f899274418f6970f29326d7e28d2157850ac3113fc3ea4d8ef3)
(br 154
(k 7 10 0x1330af558bf61cacb5a662fd861f6bf2be13471fa958ab4ae3e3ecab2bc22d7ec353e8e15645d3e031717e4acbe19445a56bf4387b2655e1062fcbcbf618c30cb2fcac5f8af22cbf019389730c909fb470bf01a7c2c46e3e30e161870b1663a8ceab067509668b32c378ea41bee8e1964ca84b308b4ccfe02ff)
(br 162
(k 7 11 0x1ec9797ce4b3a1a8fab45fb0c6193f8cada66d1c9192330e5607b5792b5f9f4a12ce8ef917e22cbf3e92b508851672fab61a17e8b15eaba389b05f57aae3f170bf2bcfa17e1a8f90d3f67248c328ee2fa4e5629e7f0f6bf1168b9865f56832a5e8fa5c969fa7f10e11d867eafc3d8ab1ecfaafa3c2c1f51f5785f07b4889342afc45e16af2462e8c31165f42a5e1af3)
(k 7 10 0x5d48e1af30ad96bfc28e123e4959f26323e599f73f9689ecac61c4491a3ef3186a7c2e1a48d4712386bcc7e93f96bfeca8524653e8e282b0dad13859478b94706f24e8ef926651df7657f8a7c2d170c6a7bce1a4b48bce5fa95)))))
(br 78
(br 130
(br 97
(k 6 8 0x21af309597d0a591fe21b3397a0c872564ad0b9888586afc9c90b4ce5607bada9f337988b4ae028f)
(br 139
(k 5 8 0x1312630d19295c5426c8b9883f9bd67010389bd371f0be077b1cc5131163fd3d6e0b3314350f0b)
(k 7 12 0x2572f13695bcc8dadc3dd220e3133f8913cc47c069e8b11e1fe627b8a380847cc44551f42e6242e6b4f12279a0341269311ee8fd3cca24f692dc8b2a67ca8c44d2b9892b8f849c2c7b22d2b479fe7a992165f96e24c876586f4d8b71fcff0ca3ccd2bf136658bf959666232c9b17ccd0f665ade3e21c649e6971e6bf24ea7ade1a42d2b1ec8d93f3d8959e6554d9bc3787b18c6f48a0279a2d1f33)))
(br 138
(k 7 11 0x32c88a846185f98c6f7fa2c26a8fa794f8ba2222cfb32dfe7524e44e9a21b598ba232b030d164d9974d7fc042dc2fabc98a9e8f8590b3ec43b2c9b7f857a8cb78bb245b91e1c479186755f8f7106bf3687b264af116b7106bf908a7abc51d4b98afc7d91686a3d46f3)
(br 154
(k 7 10 0x1871114317030e334f49d1ef3088a6d1b479f6ff0fb26e2e1174dce5fe1ec9fa4ea7bec4bb2c99933379f69b79c7c23cbf17ec37993f1174f30e2e30c469868b32dff0113f52cbe4ad014393f6192147c64cbc4c9a2af2fc4c8751a5861d5a21d4691b5168f939013243b90e2ccfb3dabc1a25d3d90e3cd39405868fa78cd22c45a448ca22750eb391862fc8768c05ff0b)
(br 126
(k 5 9 0xb745c959925b8c947be448992ff22e7fc7d011314a847b254a4b5214e6cb0b)
(k 7 11 0x42c991f2b2ccc7c9337f88b30cfb85842da27f0ff42e92325f28ba8d0a42d330ffa3bed1f22e7f8ff8f8a325c872628fafe168316d47b254a45c429eef90a4a15f23ec64b46ca0b234a1cabc9c5bc4e830b4acb42830b6488fa674f799114ac2fe624c546f3428649214cde7654a92b23e85a0c47b249c94d9085f96f4d99bcd4b0d)))))
(br 73
(br 138
(br 101
(k 6 9 0x54d4715a64cbca3a5f110991843e97cd19792b256a9ab57f0b03ccbd2e1e57e63bcc4be9a3ecd1b3916638c717ea6ff)
(k 7 12 0x569e72f30c3c8ea3ecd138c2c5251e34497cce3e51e622ac8b146fb11a4a90b0118623d31998a3485f6ad7f8a11867d9d47d85f9c662ad29223c5f98b26162127dc9c5f91f33146638af2fc8f17e17350e250c843fc9b999217dcfde76517eb184797e2fcbf4d958d1649591c4c90bfa68bfacab62e1f4851c456a9a38d1499a5626e5f0979c349584d9fcc73ee2226d2b79895a4ebf23c5192ba297e16f7))
(br 128
(k 7 10 0xd142933504d14ac2cfd0959394b234c38b899a2e61a6cab32dfe2bc50afc42a3ca5a7f3111e23e66215a2ff85cd417c7f2bc61bfcfa1745f2663fa571b4792d4d41de17418f8a0aa73311a4c98721087a9c2c2fad64e65685c5e6305)
(br 123
(k 7 10 0x14b194852127d9d464a56f90ea17d5a9594593c2c65875459f626cfb6192b7c85f1dc2f9d442a561dd5a3ecc33ad16164bc2584bcaccb22cbe4dd15e70d12113626de71f05f97a3e9ecae8a08fb0c2c54e3ecb0bfa9cac95cf64f05)
(br 133
(br 158
(k 6 10 0x11b49c2fa5e47827b2d7e7f895a4ebf3fcc33322c4a8ff23e6a2d727828329976ba2a647f84590aad5f91ec3)
(br 58
(k 6 9 0x3ec7dbfc568fb30cba3ed97450fa2fcaf7d9863464e174cb187397fcd4526ca325399a8af21d3322c2f95b1712b5f92b57bec5fb0e8b0d)
(k 7 11 0x910e21c54af386d147995a9c92f1fe6213245bcc3fab68b050912660a1165f29485388ad25b2715a79d14428d13fcc4ca1f66893261cd49c91f1fc8f17e63053f41dd326188fc155a1dcfb22de74526d942fd4a4aaca2fe6a23e4e4b3618293f2932f31c7dabc56afe1a4d5fe2ac418bf2f08397afc59505568bf959fc106999aa84488bf95a1e6261)))
(k 7 9 0x4cc7dcd45065a868869d68a9ac5c49cbf2b6af9094145c3ab461af31657e9479abfc32e6254c65cbe8a1e74525679c9e822b48d50490a6455996d1b2855cc498cbc4bcb7999ec93d04c249c1bde6979fe5bcce7b05)))))
(br 63
(br 128
(k 7 10 0x14f429414acb4fd4d4504a7d662a26c4da1cab9ac5c91a5a59490aa61968d54d0f4d8a8952662baa6a315622b534d996879abfca79fa1a2851a2a0a565a52c47d1f4f1a2ff9ac2c5b8611f50e28c325568f26226d0e345668510e9934847cb323e7eb748cf60fa2faacb70be871178aacd1a2969fa1c9fa629ca7a174b7a0c4c9c93547d3e1705)
(br 138
(k 7 10 0x445170b7a9a262de9f0b10e1c465a0d6e426222ae2e22cab32dfe12c8b096a1226a794f98adc15c2c92ece22e62ad14628ccb3e88b3451e509d6174705991e6954d5612f65a1e222fc8729aacc362e45c991565289643cc41eea5a6c4e172b13268a162dc872ac9b8b9531533dcbc559318dc5c255a24c9498bc2e9e1664dd4ca0a9b1784854ecb3111f23e6623c9568d2465cf5fec9)
(br 133
(br 58
(k 6 9 0x4f429429627413e8c7459458bcb4a794f345ff352562955a458ad8b88badc5ba9455946c916e8bab69f0d)
(k 7 11 0x868ca52d144c44c9168bd3d5a1333164c141c5224355a2b490d3d132726495b314c896a9e7fc7c4c60a96c4da365089d9672254a5988873fc4c55b1312b43a544c55aa59689514f56a961a5e4a0a734f12356a5731828c94ae6a6107b5694221c4d5225690a1760aab3e84aa0a9112a82ab5164ad3f12a82ab5333d))
(k 6 9 0x14a51c55ab4505568490d459d68b11123559234be560b3438b7658972da3be426cab96a722dcab1569b26691a5687a2a9f05))))
(br 58
(br 123
(k 6 9 0x658fb2f97ea30fb619561dd46870859e6b7278de42d7e8b1869b08b5b9562adf29192b0a74f22a93a2c379169b798a7a2e168f)
(br 133
(br 71
(k 7 10 0x2448b3ecc3068917272de5fcce9228b3f22cc72383cd17491933fa7c549e852b0cfba4a7221461b1e9a2de8a15e559e455a448b28e9f0d146458af7d8bf618a307e8b21afb156d114a51b0e4e22c51bec1e49155b445f946c37f845aacc322a61a8e9f35)
(k 6 10 0xa32bc3442fbed6e2447da8d7e234344fb2f8ee91579ec1e5425188ba8d7e254a357a0c3fd8e5fa2c1427dd1c9e53cbe22cd11474d5467d3edfe2957e106a322e68c3495bed5e87))
(k 6 8 0x3ccb2aa6ff15e4796530dff2d26695a428b89fa5a28e6e28c8f21e674d7fc5428cc38b851a3cbf798c72fc8f21c47b0dff35)))
(k 6 9 0x4244be5629616214a579c344adf21dc48a1cbf85cb44590e24e9726c95a5e8b79c5437861a5c52a2cab146873e897a5c772fc2ae4e959bc64a5687868a30eeab26e3f05)))))))
(br 104
(br 138
(br 127
(k 7 13 0x8f34d24b287da6a6b1912b091f7290ea50875286162fcb330d16659f6174978d34b22c5b9662dd5e52c2c26642fb07f5093acbaaa0c478b725c90abd261972f42c4ca12a4997533fab44e937524cb18465d4cfec926e9a86930e6701133459334384c9f51b21610e699ad2c90a0b33106ad88765cbed215e43d2c4fd5e43c85f6bb)
(k 7 11 0x404fe57d2f5da1c16e995689364a9454d564acbb979455babc404d6404ad46d2b498995db0c2dd32648bb578296a7a54d610e955dcbc5b8ab1ad0e1ad5f538485f2845da0c4192b35abc3aa0241afd871703ad1d7e1d52b0fabb4383fa0cad16751b2428d1e5fc9c438fe5fc4d4a2d2829468f11e4594628d4abf618a3147270fa59c4d5f0b))
(br 128
(br 130
(k 7 11 0x5b9569308f558ab2fe166b216af0af64923a485b8de57967499483796e579ac21e1655859a456e7fa0c4c264d21664cd3f559a6522ce6aff14623cab1234aeceaf4888f569350d649d0532c308d08f0d6b391cb69225ca9a8c2ccd28d08f28cba910fe5790b51a1652cd)
(k 7 10 0x254af2828494d1476566986f315e2bd46255222fc4396eaf2562614657a148ca529566c2c0958ca72cd272c38b85f95f1333616fd0254d6ab2fe160bf48a4251c2d5e10e8f0fe5f91ea32cc8babe121bc2664251abc51a3c22d46bf61885abcab0bb2acd2122ab2be16952fc4cc85ff35))
(br 78
(br 154
(k 7 10 0x11e5fc2c0bebf858f317f0b93a941d616af0af10ebf85847d3d2779b3424266a5f332bd062333324e51c2d1e4cc4192b93c2c8cbcd7ec32929c85d907214c8cb26423e164ca46324848bb34a390b48afe52ff)
(k 7 12 0x85b3479b0c579863e4833cd9a8521624592122af0611c49637b35f29523e94933418af2fc8f0bf23e324ca0e1623ccd11e5fc65e66488f20c6511e5f8de4cd0b4188f799c5f2a515e564266f3b2c64f961879d64b2be59a165419230b11e5fbcc48d0b47b245f9277ba66f952c344390b5793311e4c57f0b618aac8499a1648ce45dcc5fefd))
(br 123
(k 7 13 0x529672915a42cfb0e2899ad4a1e6a3186ad2127ca540f65f25e619ade632616565397ca94c20954899648d76f9292899866695752c2e532d16e5298617ec33349c992a58592f334c329e9c87f28eb2a2835a5745a6a95e70d12930c5288f4894727858cb42485b342fa4ea51425fb0de7350bf308f3358ad9ad222cc94a959a3ccbb2b58705)
(br 93
(br 87
(k 7 11 0x48c498359d52b1714597a6aff04a9865a22691d944991e489d4957e8ff9a866a8a4d1851382d1c3aa0a499134c93541482c4d2226acd4ac2c2b499194cda28912666a1742ea441845d48ab499829054d4610f991a16773ed2b29)
(k 7 11 0x8f28a9a95b2f0fe94a6a9521c0b73fca62e8584aadc877e8ab262b7059d95294ca1e0b130a2c4d420ea94cbc94c151ec320a227051638fbcd23b28ea284b394855bcd231f27510e559872947882a3c7ca1694a544aa656ecd23212a8d9488d12a610cd5167275046a1c89a44cd9c8509d643657e84cc84b3095859668f12a59a1e6a1332f29248e8a8d2661a6436515a61196308a4c8ccb46ca60aff))
(br 133
(br 58
(k 6 8 0x5b956579a4c90d650a263feaa66ce49399b0d0bf7f865848a551eff55893a3c93afd4a17c830fd47a555f35)
(k 7 10 0x24282984beaf21a0beaf9a9655550d82a44949054352921af957886a457ea520a146c3478519429114620c5f48a957f3110648848c85faff121b2848a562fde6f930a520a57c9325e5655bcc49fa9f296684aa042455ab70619ca52a52cafd25a98a5305899312aa33491b2ce48da4294cd5fe7f))
(k 6 7 0x4144ac245f9e63260aa520aaf1224e49932e6a82bfc57a1246cfb618c317e90bfe6a1872b1ff1b32e0b29)))))))
(br 86
(br 97
(br 95
(k 7 10 0x8f20c8b1e62128b27a916a8912660a3ac044450542d16f70404d6990ff4450b8aa8516b11324248ba854613c5f092464beb14291142c9fd6c98943292650945841c2c8508385a52a51ee808591b652d52ce45c152293)
(br 71
(k 7 10 0x9ca331302bc4e92a328451b04a29e43054604ca467ad5454489330535c046090a3692b42e5e8290b51a4c4c846666d53c89fa1b5b11160909444f349978ff133110994d891b56134d09f95c772cc2e262642ea44919e60abb)
(k 7 11 0x2fa8c7fa2c4a50535835a2cde4552d22a2460a6b7fc042788b03cc860a94a5e6b3788520a91a6c948f24e4c28b2fbdc46922101524d6ff2168690a5f5183b90b35bfc359bc4662a82842c668a5f45ac4105489ae0228a77264418ee915d86f20a8314a8aa02859ac217455497d26af)))
(br 87
(br 93
(k 6 8 0x859e74f16e1528349c5c97a2e19e167993f4bdfefb0c67d86b9fa2e4843fa545b9c68a89a6459932355153c8a529ad5488915347face8b09)
(k 7 11 0x7d079a2c5c99192b386b5bc245162e4c87b45c325195293d0794192b19106a9a2beceb0b0fa28e1229e4162e91324991e67fa2a6ac24fe0b7a0c8cff45c3fca6c5d22484ff29b174cb544cc2cd7010d642e8a2528aa6446e2a8087d85c9e822528a85f2a6519ae17458b91542c8aa7aff0f33fd178a835aa5198590b5943d97653457d88bc7d01202d54548bc361293))
(br 127
(br 62
(k 7 11 0x5249797aed01155999f70b11663ac480899243199e85dcf44598eb1a2b542673d5d88d35602156c758c14a290baa90ba688cd142651185963552034d16349bd87f2c49e96285dc431cd65d8a49e4993fd369e22c9792fa6b1d9715)
(br 82
(k 6 9 0x54c2648baacbc42692a9a2e485092662a2cafb94a4c7d84cc843c91684d249f909a4ade5ebb0d61e51918f294582ed06458d65724d324642b91949c55f70b)
(k 7 11 0x408ea8b1059488b264fb8a89980cfc8488b20b17426025d8379165512137d14a4aa70958a5c4c898c54d580b1c498972dc7f5d96245d0142c849f6b14286342c558deb14a8b1233652eab290b45e8b297e90b15530aec8fa5aaaac47d9214ccf435a129ec05aa2ed010d658d3c1ac8f45ccc5256280c5e0a91)))
(br 82
(br 133
(k 7 10 0x12c514d6995bd3ca79f68f2523c84b8fe934cafc266619485962a5d956613c9925f18e5b9294c50d14635d251e1f7292657f271494a499272948bfa492cfe29294acc8f117949554cafcae5248ca528b20a5262a7d0ea94c5cbf13)
(k 7 10 0x2dd1713264bccaaa931304d95e2e4bde70910695886cbe122b67dcbe4e45d2f2f864a8d1e22f291e68ba4e990a18aa1b095fa4c91a2e799093ce5e18441a6497c2445d0935c4c5f5baec117113ce1af7))
(br 77
(k 7 11 0x37903173cc99132c920a0ff05132d59187f799154162f012ec82a4c978ab1be460de5d9ab291aa82c062f130f323e94c5d2a86858a3e94c5c5888f4bdeef3a292f0de63c5c4acfe4bd1ef38a8b13dc949ee58cb48ba5f1516248dee15c7b9bc9397d35ab09)
(br 72
(br 137
(k 7 10 0xb72ecb15545b855d1417d575558a03171675556e5942bd9cadaceb7a087b95c30aded62de2e2cb39265fb0b10b1293790b3faad8e42d7e535114bc5dc8c4cc2d1e404f70fe2f91ebb5bb542dc8baccfe2cd622dd760ba7f2465f0be45c5d17cfe30ade1705)
(k 7 12 0x9189985c143797e22c7b5b8f311186c2c9ea030506f23c8b2ae7a4a602d535bdc3cd0b42880bdd2f6a85f828fb17d6e10b0b10b4cc144c8fb54c8b94b557e930de1bcbe2466f20a919e68597d8e1aa9309949c2d7eb11627b9298b8b12ec5dc5d0d4a8979ee58bcc58a5317a291f4a52d1627b87b8d647c8c3597f1780d35ab09))
(k 7 11 0x202f345c196f72c5e617eb12ee2f452922fe2e047d3e66938cb97d35e715079a491549d2317f171627b97649cbe9a12b79a2e97c54b1a2b547b9aa82847aee5e41447b56461565fac41fe0b018b83252f53d2e5f20a20a91a22aba49327f1493dafc2f8f61aa8accd412ba3e1713)))))))
(br 101
(br 127
(k 7 11 0x2467ab10b741c2c63c5443aec21e8ea9c04588f38a8989669512ab75d89d2a53110ea18084899ab7162356162624f5d8a154d3580a1d32237474543ac2c35a163fc049a9624d932bb22a1a4d52c602c73ed3c4584a4be50a45262ec4ac544ab3422d7649a456e51ca3ac48aa8e931230b0992763224497c852abb438b163beca9a5227279cf5623ce2a2844f52a875d88aa7b5302ed632343cd60309)
(br 102
(k 7 12 0x5dcbc9590d47de659933425567f14f142993f8434faab1e6a17b9333ec993cd3a10d998f72f0a14ca9f0b142f35d91f0458fa50b564685d3d0980a5c0e3333ed3a122f72ec9d1fd2a011335be50b9e9fd76954cadc284fb266161329b79845ccc4aa656ebf)
(br 132
(k 7 10 0x3fc44868fef9222266f7142bb7cadc0a15b9fd7635603231aa3e6720c71427f4da4c7ba1e56126972dc875d90d64cbc3790d284fe404a15f8bb2c71522ac71566f29e7f095cf5628aafcfa1ee7f16250afd36f3)
(k 7 12 0xf923f0513a22ac7499772f07f80977232665d9335fbcc2852e20d6e25e5e1f485bed0d0a17d9011ee97c2cc73ecd422cfb508fad52f9110fa7d89ac05330b5fc9c5d8598b3a4a627f2fd2a4cc7550899c144cc2e0248c3a9925dcbd360993f97f01116a11337c87f2fe16951564cd6e1165b9fcbf1bd2a22d42d54887c9fc3560323087589772f07b4b90ea79113e52f1574f3f8755fc2cfb13))))
(br 95
(br 128
(br 132
(k 6 8 0x3ccff2847f9e72d1e61362f152669592bb38a5bfd160bb592cc871172ed354335117409324cd314a517a683face6ad5)
(br 97
(k 7 10 0xd72125a3aa2a4cd0b9aa8c54c8b828711ad5e910d6244fd2cac48b84090e6b23c9242d2bb388f1c46545a649a9273585daa838c14419166598aa442c66ca5172067e9d6aa3cd178a89323c8707b798814da5c94a668b1470d69394a45aa2668b2172725649e17312561ecd5999338bd666aa1)
(k 7 14 0x176172720a85c4c42e26414f31430b66854cd4116a99a975ff330cf054d2159ed69a96f6548c2e4e0a122d0e16548cfd6f0b8988dcc44d9172122a9accdfe990999a60a2a40fe5daaa662a284996a88b26c35632fd2670589899a631515398c14a5cd5fe29ad54159b17)))
(br 134
(br 121
(k 7 11 0x1e5263fc551f22e24df70b09f97ca6c5e168a94d99854c54cf4dcc4858cf7d84dd2666cd2661ee85cfc478a9244854dcce9209185cfd2b13a48953334192b0a52a4a3a2c2e6ec308a99f2f4cd2b2148a22b2f11550cce9a256cf3de6f09)
(k 6 9 0x11730c9399a61c2c6190516317999178f9057b87522e7dabc294d63ab0c54835b0ca6bee932712a4088ca152652d8e169122a3e59e618af30e1622e61d64678838590b1073361aa48ac250b2b))
(br 80
(br 121
(k 6 12 0xaacb47bcd53d454445213dc99a429d2233dacb340fe9a984cd30e161fcd54d53d5959e22e99a6c27f0b9bb0d3a2649b30e2b31135524c618d262cb4931d1735936ff07bcde6a257492562b09)
(br 72
(k 7 13 0x4a46695589c2c6791394b546a86a9c5260eb13093d565a9ea8a718593528a4ae7a7167b0d0926e8f86a9ff33089ca6ab170d6c34e829a567117c952571313dad92afb26289c5c27475aa8d59ea6ac3859350614acc49586b26c8b8b987551167d98684cf59e5d252968f942d1112961b567a33d0b30e6af7)
(k 7 11 0x1ad17146fb0f68bc4c499214a68a9b8fd28ce223c7b89b0c94a2a42526163334a484c5484a4e2e09922ec21fc8baaa1c35926a513221c8b94b36164c44cd0e3f88b3eccecd26a524cf0967838a4c275aa38a1c3f53a8f1594e92e1269d3891e751626799d872b)))
(br 74
(br 121
(k 6 8 0x1152c44cc2c49bec85a2a27537311497d81fd9e9990a2ecd22e0d5499634925f197dbfc132452c62b09)
(br 149
(k 5 9 0xaf425aa51df29313a5892717262a49270b04ca966245c94a959acf19ef7)
(k 7 11 0xb133c0ff2f89d045b8b782905137296792926458a2dff331fe12667a64b14dc5c588d21f4a53ca820bb138b8ff0fea5335330b16244cff458792c4899fe66a661622e7db348bc4c7dbfceb4722e7f9aa3547b588588eafb45e1626c4d8ff17679173fc7fac426afb45eaa3ed317c89d8cc2c8c9317d894cc62ecf2e8cf24e89c2dee91)))
(br 140
(br 62
(k 6 9 0xa528c911867fa26a90ea1d6168aa4c548a3418a91473ad14598a93acd5221477b40de6cf0991750651c89907551162ecd52220ca2a4c9ba6de6b107c88b85b0d13a389bb0de6f7)
(k 7 12 0x6b30d3147cb2a74a2acb0b3dc8590b999334a50b8b90b619172667da3661ca44a5338b9fe61a74b293a30cea1d59b0b07566b3d235510b8ba66618a522e7d9869d28acf22622d86f748845c4c4591385c5c899298d85985b0c28d8628c96a8a917fbeceb4711526e6245c97bedfe33cf713d99a7586f3))
(k 4 5 0xc30b14652a7acf226146cf4185297de715))))))
(br 89
(br 128
(k 7 11 0x15f0b09193b3c85aa64550535642ff24693891a168f20a0ba7d859fe260fd4cb54204c9266270b57d0454cd53f8de414d5678d52730589815e26d9f23a6b542b2899fcaf13648b3e730566905139829579ac8c2ab3982c6dff170af3587d3f92a9a9652c49eca5150b191cd59e33d158b89ac8c9ad4dfe099948b191d343fc58b3eae3fcd5ab09)
(br 74
(br 103
(k 7 12 0x137311932727aff21a5885d924468de792a685b24f99ea2a2524553585a9464976ff0875dabd3242c7fa0c19e46bb2164a6469145d3ca98671fe164d95e0de9d0d633885a04fe37ca59a2ec3fc6dff1709a3f49b2466223264c2c4f52290be59a10664c844a4f931a45fefb)
(k 7 11 0x25664c5cff0f94a5223e913a091309194a1e2f0b1062167fa3c3ed1e3fadd229d09184845cfb43a45feb111e3f87f33847be50b4881ee127f64bdc335094783ea3e168b8af0997cd3c3fc2444d31a09f61f2af252cda7c2c2932957c5d0e3ec2471742445cc51a183493092118df61f29911ba79f6d59ea1dfebb))
(br 80
(k 7 10 0x8596f1f2163343561694c4e2e45cb7849fc85858bec7dc2d0620d135dbfc3ea2e244cd294ce6a845d9b4521aa525715354e21fc9aa466e3fd352528890b7fc5466aca4a6a649c19d332133616a50fb66b5506cf)
(br 134
(k 7 10 0x42c6091e85a2e23d9ebb04d9fc85a8e2e3e4cd3eb24858f70fe5188f52b3d933712b1f59e116a50cf7db342bdf225d9a7d85a0c8a8a5334af858c97b857c2d175d8a514f45d4abb0fe518cd52b259e71)
(k 7 11 0x55a44c92571511e23c6aa1dfebb1763f885a0d463e5454d50548b3c678af1feb121622cfb2730b528fb116a53353a2967daa64e616a54cb3d060fb47a74b10832c66a38b3d223fccf2bc8f0cd2be1614b4f13a48abd9e3544cc2dfe831fe84a2e4c90b45cff3ec4c4782650f0b45d5e23c8a8f93567a877f89924452cc490bfccd679c57719)))))
(br 103
(br 134
(k 5 7 0xc7256979111864dcbe4233666bb14d8499a294c33364230d8ef3)
(br 158
(k 6 9 0x10620d374d833cac8343c247987d5dbfc9587919e422433525715514dac3256799351024ca5576cd0ff424c39a8c36a884ca49a98666c45ee91)
(k 7 12 0x14b1234753d063fd2b2d12630c913351e3ccbe54c7fd6c4ccce63d3d062caff4acd44a8873350624266d3cf75dd148a8c7799154d5762532d12233d1c0f266cce6a31e5a1623ccce2af308b2f8ee4788f22ccd33aee9e454cd1225db0def490951c5764548ad64cd998455351b8cef322a3352abb9082562af3638d54d4a28959a9752331)))
(br 127
(k 7 11 0x4f49d0ea418a3274934785153d3593495126910d54993a35562834bd1c4e93d588b14f4a48c3a6c84b727e8f31e2af329e4d49aa433dad866b069218d2a18d1724c8ba0d6e4b48b0919e92a66cfd1ebb)
(k 7 12 0x799625d84ad5b61aec66ac5062ed36970798f329a549399a8326d2e106915bc7c4390b66897a0d8633426aa2cbd06c32dd764f1ee31cb7858859311274597a5cc712f31e16c3958c3145525830b2dd7629aacb345667f3114d2ec9c52adcc77997c26c873362224cbb7c94711595935a3a7488aed862944c67e958a32467ac38585199a4acb45d8c38593b35212618bb66cf44cd7630e170d0a361c55e68f)))))))))))
(br 106
(br 86
(br 99
(br 122
(k 7 12 0x7f14f1f29e4aebe6f0c50fe8b1bcf264c14998898fc4424af7828cb1bc8b3ee52b720a2265223d2125699c1602444a7a7f297bb0c22dee1ac4dbdd872f25ea58fb4cd8a29b3380bfc186a93260a2a69a3ec44b0e5a2ae2211e559bc2acbe52a2c5f8549acde55a9c2fc95258e6fb15e4bd124fd1647b0e530b)
(br 87
(k 6 10 0x3249922e1cc94b2de61226b61a9c4792a3fe3e3fcf345ca4a43233f8f330d4e3fc4a9231735c0448a2e32c9b7f846b2de63fcf33db14404e61d4f61ad4e11a738b88f29c489ad870b)
(br 97
(k 6 8 0x11306b4583acfc3a8d74947c2c23cd61ae064a485a3c98a8aff50c04828aacbc8f88a9c14329a7931494a14467e2865ef7)
(br 127
(k 7 10 0x6b1ec859f67307f4ca6c8f84dc9445d266685c441f50922e021ec9b3ee3e859dc1cc837d917262fb29a4668a18e927d3588c932a4c544cc0496a8a15e92b1459171d4994da84ada5e8fa161063fa64fa113484fe8b202b74890131536cb)
(br 132
(k 6 10 0xdecb40ca9c7c54e3f1123e47e0654e22b722632c7f5888f7b8ab1497ba6e3f2307b9bcbf65895afcf781bcc8fa2622d7f171164d8a6a4a524fa204e6f32dd972f)
(k 7 11 0x324890f655a6442d7e7b8894a4d6a113245d2355a6c314a740646415e632ca1252fb1976b8586f2231f558954bc65ac56e149458ab9294f1140c17d561ce163cd0b35a854b270cb94a5e3dd01918a11562aaa1459224dca42444096f4550c062e22c4c916a10a132e668ba442ad42659f61713))))))
(br 144
(br 87
(br 84
(k 6 9 0x4b92648ccb48b142458b250c52ee8b1713a498359ec935da6420d3a6285d498835d893244499226f35b0c488245966f24c37b0cd60decb8f8244de61a043aa4d8aa7)
(k 7 9 0xd701186c50cd8b96f1f2ec47e824042caed864c94747d017988aa9491202cd1328cd162e8116e8c8a714ef345d292c8a2c5cf24b4658591ac318d6795dd145d86f859178fb35329510b0c6ff3e864d04a0c8d0b3788f976632323c8cd649be2e565452747faed32b3))
(br 95
(k 7 12 0x22e7f14e9524c618cd30e0a8ba2c79a2e911260f51ed868b508950f50368fcb3274985264e933d47aa26cb37a2d2329045b0e9a79845a862f1921642d17898b31968b7f9ea22d86791262850311665d8d9a7a89132d0b938cb45e261eab324c245ea8b116cb7f9031263d4932ca2d8699)
(br 91
(k 7 12 0x45c32c93a2a628b0ab42cbe5551f5399624a7712965d55310fea189832cb28b2a5fe9120650a9422dee0b28b29e521ee94a2c94a3ea754bd41dd228c8812541dccb29d628b14e45d293b92965a44b225c9564b341eea97aa0622c913b8ff4c46b05f979fe59498771293da1635aa542c3)
(k 7 11 0x3242adeacb0a93253625e444938fb2c22d8aa59386f15648c97b2cde790dea90a7a46979bd96997a858c643e8859de2ec90de9966917116790dea922e8890b3bb2445966997fa5c489926199a2cac51eec34991330ccd32462986a98884bd86a97a8919297aa26669bc8999a859574f116319360dea9265ea66cbd9625e798c98ba6c4aa9454bd445d3264b363ea7))))
(br 129
(br 63
(br 132
(k 7 9 0xa6a8b230f7919e725162293237b9410df49293178fcb451d374887344d12515474dcb22fd1323e5f9cc9b36849d1d254b42ddeb451e65b87349d552b29094d154d0db519287bd35517a8a8aec79bdc38c7e932f)
(k 7 11 0x794a44aa4a94a02992468b880c5d2f48e4a22f49888452468bace5213264a932d22e5a5499199325a7b342de4a4965e8b892adc246aa2dd131794c4c8fa4a524809ef259192316f131535b8a2b34f791a5f253ee52f5))
(br 72
(k 7 10 0x11f1166191f8bd245b9e623caf9191748c7ad063e524a94bc47a93237bc945064a0c3a4cf6468bc0462891d36024b491a5f4d7b896c5e3f091492a67a2adef110cb378be17c3edee6f0837d8be106fb32cdf1f5b8559133daec978bb66a26c30ab3ed123ed3a1747b5dadd1e1ad131135d89930cd6a90bb5ba555e30c2cadc931e66196e0fc2c9f66f17d266d0b13788b5ba557f29)
(br 54
(k 7 10 0xb18f88fd15ee97c2491a5ef50b124e524bd767b839c247ba5ef53363eb722648c89d1d2f8497625e22652f55b8a6a52f716e79aed9a314a4aec9492980b3494c4d868f23e425012ed1f8b84ae027bc25e630c3edeeb718a359ee20d76a51867aa4e52bf)
(br 162
(k 7 11 0x12a54c948fc242a64a8c8af495418fbcca38a3cb454cbd7618a358b198d76af2de3f17049a8ea9628a49532f5d9492adef111121123c8e28b2ce920f2c3166cd2bcb21c4cd0f73794a5b9e52a26cc312f5d926af54ca448dea12b1f12b2f849171ee6f2128bc7c3ed1f8488b94cbd6e254bb1e65ba5c61a2c4950997861a2e52935f879a2f1f1ac5491740b14315e62a6529315225f094086b4caed5e49)
(k 2 2 0x10922ebf)))))
(br 139
(br 87
(k 7 12 0x1492a496a043364a96a5426e3e1cc838589b628a92054e16e4caa429d014c936811298588126602953584ca54a7818e5697c24923ca044a9322cd1aa95dd1446915424425364cd1444c9b276932d4092923e808f296c24994a9fca28c59686b315522dd2a91)
(br 80
(k 4 5 0x162cd08152922b71451fd66334ff30d16bf)
(br 59
(k 6 9 0xc98fc1416f1f4a94547c8f96f2d58c242ed0b5bc4c82b0c80837a6e3eff28e10331808b794894d1622216972442257694a167f968a5c942dd2b2d12a538915bd163ecd)
(k 7 9 0x25453a6c359762ece625d37091f620c735d8954dbfc224fe13655ca44ba2464a527f4a85d9664d9fd02cd04f45866a66ff4b9093344095345538812668b5f8849365299ab319a84a04fe1337fa2c48916bf2122c4a9a2a5ca71fe899fc7f11))))
(br 89
(br 63
(k 6 9 0x2227fa24889fe85b2485ca45b9fe9190b48cfa44d2d4a4a7c8d162dca787d8993657c8c8aa468dbfe4a48c7fa466316288aae1349)
(k 7 11 0x15f2315f0b0631626fa4bfc5d9f6264fb19a3b9297a95e6f8588f15f2317e579f70b958ff2467fc7c5ba467fa026b1054a56e47e467fac4bb42e93451563350548c66c2cde414cd7f92b23e2ee93231762ee92ff0fa52913255eb0b478ff5f8cd2746694ab113a58a3e85cfd6e6d))
(br 84
(br 149
(k 7 9 0x3cc24ccba2cbc498c532cde29c6f2fbd4499761bc97a3ea765a446282446d65a9d2629c93196991bc97c25e69b0629055398de626497c252632ca2922c537abc0df059f8f59782ed1a4c92f41527451054f52935a455ec3)
(k 7 11 0x3d47dbfc79a6c49a9c29dea12f478df3329d36c9226445fe265ea53aec29d8a26576af01cd4e6d7a95e0f537a24889297a90b8fa9d22b70859dcb205982a4c948fb9784d9b60af51f71153820c7385d142ea455ec3))
(k 6 11 0x12f47c294f5649bcfb25f091ea06f97cc596324a5244f533455a5e91c263ea712629455b35928f0cd658a549afc9288f976858711665280d15324bd233ce12af)))))))
(br 89
(br 128
(br 102
(k 7 12 0x6fafa7f6b09590a36b729295b3c9f8cf95a430506f9f85590e67a84c990c2d2319246d3f5146d14581a565219f2b919ff2528e494a4d36467fc2495a06494fe4a450cc44ac96ae5544693a50d3642485297e9494644291a175421cd2b2910240d2a4a4bb52d2ba4a268b17)
(br 127
(k 6 9 0x13fa4aaeb127e9aa64899492660a516428d090a35921966d197214c89944c909f5434d11b3fa4a197214ccf44797e46d251058dc5cfe0b23c8bb34c5c57a66429d)
(br 132
(k 5 6 0xcf17e26d9eb112a5891f33d12163351634d919f45799e4392a2be268d)
(k 7 12 0x48c8f97f170854cb3c1b50542c919f54e28b292dd23a08a4945949fc4dafe2f1309d379134c8c921c9384ad763f4d76ba2a661623492a849e92b25690c2e8a996783f48d4cd162eaf0af13f369fabf85895c859e1b4b733c5bc1494837cfc358c9264deaf33ed70b24323538b70fe7ec8e822568dcf44c93b05135254fe20a4aa3ccf36c8e4af5))))
(br 100
(br 98
(k 6 9 0x1fe9711746abc4690e3d52e48d0b478952168f20a977f9b453925254cb25dfe14e92a355f211362348bcb6127a92108d9292a9ec6cfb7f9fc25dfe44dea2bd4afd)
(k 7 10 0x19b511973d08d5d8fe3353d0af8b9217faecb13ec9441487988639bc5da168f8987f20b314f5fe25c22f4922f358fa9d9a891624951a3fd0b08b9fdfebb24ab19688bc7d0b07f8b94e1fe4b296683ec7d3fa42ff2525587f42b367a950c7928c74a88d8db051524aca44c86d4492aab16f235384cabc8da464967eff5d8fb20a2349512acd94a9c7ea6616f5))
(br 93
(br 103
(k 7 10 0x4f48ba433115e4d53152898a94ff4ca0c1b55222d4a4e89d3e86929434bfc46c2452b3513491212254a48532f50a2afccd5287d27426acd44a956210e711094388752a25524c4f51f3451b47f9eb214cc944b54a52448422e926d969a5fe14a4391740c0c9492196945929a59a091d3e7a991356683cca68b1724666923a2c955e11f7d8a592a2494a169592591a65ea95)
(br 127
(k 7 10 0x12a4b4f54c9ec1ed335711348d1a48d1327f053d89544d1f27ef54ca3c349ea13a469324a9a4c69713daba462a49d3d890a7a4868e9f9ed32af09ec4492bd67e196fb4c41b44a9fdf72d4844c92d7dcfe1648490a5b4f29e8b9323d5164f64b3f899212429f84a8a992cd6aeaf2421e4892a64a7d9254cbd44869eab9214cb2e3687)
(k 7 10 0x4ac2426a731f52af53344693a32d254d4f948532af19a14e4ab34a522281a1cfe294cd0614a93214b29818cd0619699aa588a1d7e2a2952949298a8d264a88cd94899928928c3514a52a25296d3d8a8757c5c2fd4a2fd9a17ea51ec5fa65ea2655e29f1314a4ab342a54e2562e46532af2524a67e95844cfc9953cfb9abd50f0b)))
(br 65
(br 149
(k 5 8 0xa58fafcaf044afcaf898893ed9a4fc8f1bc877ac2c31dea142b12959a132f54395ecf)
(br 163
(k 7 11 0x2268b0f5829098b92526a7cc251767d2c669fecb1fe6694e284a50ce953359e334ff33cda33cff3fbec26a7cb345299a6d8c94f9083d67e57a9c3fd12334dafb439210f598a9e0a13d7f9ea96d15214c9132be2f0b)
(k 6 10 0x29d1f0a520665b366e8fca4a59f7171538fbfc2131121317a583363e8119b317db3c7f87a99b571194859f4b4fd4e26b1f26b194a45b90e6787d3cc869e27eff3d48cb35f62bc52d7e57c4e2f0b)))
(k 7 10 0x14a2561266c7caf0f5424de47d621966f53c8c5391e314938e666a9e3eab0cd8f843a257e29c9957c2c4c92a15e952e8f524a7a92aa53344c92aaf918a298ea518e3692af51425154a21d2acd44b3c8f94e2655e2fc4e98aaf8b865a9c63c7c3354e8f558bf11e7d09d47bd49f97ecd0a13350e8b932af8589e9c494a54af1254c88d62c242429d928fb253254abd4539254a925908b136b359e59)))))
(br 98
(br 84
(br 78
(k 6 9 0xa7053d6586cf2bc26ccb7f98612a9b1368f29c538ff96a1e66f30be909fe21d4e10f3347835a94f557aec8988f7f98625ca7136528d28f998ff30c92a1c61a4aaf10243a9e42c9)
(br 150
(br 54
(k 6 10 0x5f4852b1864dcfc22e9fbed76ff12f0ee6f49936c723e3d4ff30d2b3a87532c7da2e5f4886b32c32cde3dd867764a5c24ef3928c94acf384a3c24c9b7f89326d372568784895a6c95a1d86cf)
(br 38
(k 6 12 0x30c6195e9589b2bde62530345d131e6b117633cea951f645de653d355d90b33e56871bd143a91e444fb4392b67ccc1fe878883252e6f22c408e2c33b87567c8491a2e2129323c4aabde6c7)
(k 7 10 0xc32bc618f34d8c3578cf23c2ee9e871bd149f9fe0e3114792b67ccc4bd4f7b99f21014e7ec37b843aed1e1ac870d6930f79b86f90a6d9e0df250cf9594728e679ae07091034d4d6c30ee4d867d3cd71757a444d91e4987b23c3da6c65a4d2221265a4c8f06f4aabde6c7)))
(k 6 9 0x4da9c29c82b0ce69308f898f733d87030de1e66f4d9fecb12961bd45d889c450e2ec98b25360cf2ec4392747a2c955e4acbb12e678cf88ccc4b888a2c9b24d9e25c9357c85873d)))
(br 124
(br 93
(k 5 8 0x8f11aa72221fe067ea9429c4b90e5f10336a3d8624dfe9d0fd4a93a45ca74243cd151aaf)
(k 7 13 0x32d0e84986a7061a4b459e86f22e61a85faaf136274fd6190332c369fa33a3c4d88961b3d5621511226cb13a4289d61a854e23cbf14281bf54a2353d0aa42ccf48ccb3c8592049345125274a1a6861d167b210a7509174aa26fd57cac11b0911ec355850b0d4e49ca1186a2a4b03528951fcc711a40d155ef30c31964b9bc7f0da7ea3d5611a4ec4446b2d4e27a8d2127f13d4693d4ec8490bf55ec9))
(br 99
(br 121
(k 6 8 0x29c4988d5387f55c24ff109468a74969a509254260624a84a4c588694aa2e5aa5212a69094151a495170714ac265aaf)
(k 7 12 0x2c4425627d1175295e4a50958cb445e124682c4db29a68a52bc9489584ac65b6314e12297109659eaa72067aa9442d2a48abcde4c45792953bd50914a0e72953c2d2629c49916a514e9b212af679091bc29dea52936cf252494f284abd572b1565789322d622c47da6894c2d2345dfb01))
(br 129
(k 7 10 0x19eb10d67da4aa508f55a2f131764855633df6f509117e6d0f35fa565a51467cd4498799b5361b4a2a8e954bcb56212b4519335064bdcb13692b2d55c2425e5f5d8913cc36aac4eaed1e0be8b23c95a02ab678f31ee40a4479a0233d0124516a15fb0c49461cf4a2cd4f20fa9b25c79a456249517079468469e522c3908cf3cc319233a901679e6c309b8cc5d020d6cf3cc516532545c8b9e696c252aaf)
(br 139
(k 7 11 0xa15f92e1ad5e29a9d3f54e405361fa4ea9d77191625384dbfc90a5b1357b24489fa1766797ec344c33d63099682fd29aac4c6797f0988a2c48a320ab4dc7d92156c996822d7ea18988f9929b12e43aedfe1571f17e5d93655cb612256fd44c7ec642368a96c255e95)
(k 7 11 0x1332248f88fbf54b2914ec91e66794b270de23d562b294c2c65cbd0f132524a68228b2992abc23e57aae46798ab17e57bce5b0903c922af091a467aa79487eabc7ec04998f2bb8c8972ec37aac49d139ea9d923d44f4bf33d22284cb2fe2617ea161853a445397e4b59ea17aca42858632ca15397e67c651721))))))
(br 101
(br 99
(k 7 11 0x3fc50adc7fac449492a52a117f31a68931f64cc2c4a52ab19685bcbd1f0bb29058bec9996c2eaa910af8592f2c4bf49826e6284c7caf55cac25ea912a3eac6122a5fe2648d2547d14ea157bcc2bcfa15e793f5422470944cff0fa1f61248d5f4d3f56301)
(br 124
(k 7 12 0x29e626f1fc5087f99a890254df3166a9ca1488a7424ff64adc2444ad322dd22cd53848c4cff50afc11b311313ed0e262b748b354e11a36a1c85a46cd4c85f2dc9ebfd52bb09e99a951f4a14c866a5421c7998e7a7d10b439e6a15389e8b721e4a0c2994f4fd132cdaaa5576af)
(br 129
(k 7 10 0xf51eaf708179956b104acbd0ebb17679afc1ea47d2b41a3850ac44952abb9782ad2a50ac43589940c04849323eaee4624458d1c7f25e3eaec8089112b45a7a4b1f79abc23e914aa0207f48a75ea4a5011014892966d551f2864a3342a652f57d896a448fa5266a5612b7)
(br 84
(k 6 9 0xf510979a9c1bd1f9e8bb7f8bb7aadc2c4bb2752a2edea50847cde953d4a19589ea5479932bb1ea799329d13a46a9e42af)
(br 144
(k 7 12 0x24413a49a465e7fa844bc49afcff4eaec2c84a522594eadc335fe3fc7fb34b2226bf02ca1e92ff3e8cd3fd42b12268f92f42cff3cc6692279a9d7e0fe4a54e47c591e48fca53a911fec95b892a744a4b221d222753d515e6a757843afcaf10eff1fe57adc3fd0e4a56e40b3479a267fb249e99a514cd57a65764f4488fe5fc4c9393da2abc8c9924cbfd6295)
(k 5 7 0x4250e58cbc4254f1f25e21e16425e6bf12d4a5322ed2947e822c43cd42a72ee4a47e12af))))))
(br 95
(br 99
(k 6 10 0x14b7fac42865a8b8b17f87ad342254a589432d85a445788fcc50949891126a52be172b04cabd177ec043dd153e8932265a25a3eac4498fb96a96122c47d926a17f850cb4859f55ef3)
(br 124
(br 80
(k 6 10 0x30c859faff44c7b99e42ccf0731f67a4f53ac39091714ec342dfb2b13a1369d1fe62f30fb3d87b24c5390b4f53a8707b3e93a2ab2d24b3d2eb3d1691)
(k 7 12 0x24a1f6a4a4aff4c5769d09945c7d986f3859ee2ab17425251e65462f310fefb5da942ec5d98d4a4acbb4ec443cc79bdd4a44c8b9e6a55dc0c30cc12454e0957faed3a2a7292441844aa6662113457daec12a4b85a5253a4a849f6f352a4c5d93a3cca3a2e97aed329290b3e8a2a129313daaa9d0b23284a2e264613f53d2128bb36aa2128747aed2aaf))
(br 74
(br 139
(k 7 12 0x1841b63284ac48fa263ec9ac65fe9d085a86262ec459f74905dd2e3e06936aec43bee8f197f852a242c8d251e329d988b113330aee132d101959768590551c7d286264cd1f106cf2edfefd0a7404bb33d364588b26c52aec8e25c8b2145dc0c3f9371f448cf0fb4850940c7c4ad0e40c044acbb438bb52ca4e6cd)
(br 129
(k 5 7 0xfb2364ae4a7db3c94a3e4acfb67892b3513425772f28292852c959a33612f3)
(br 149
(k 6 9 0x10914e5d89eabd09498a5424af8fcbc4a53a52a4e13252ca59acf1134c69215f2d4c8a54b666335f70b1324f54e51d29928a5988a12bd9a2be12f3)
(k 7 11 0x1fe9324aaf12619aa7578f51eb33b3964498489769d34cc42c4bb7f9264f5e68590b3cdee7d1e633cf33fe664148d8cf5dbfc66bce4b1f0a50797fa6e3e176a5499ea23e7aaed9a51430cb4fd08718d255db355e99079c94334fe993d9338587a99acf42c679624cbfd16a1))))
(br 129
(k 7 11 0x13f0b244add229d122808cf3eac4678f71352eb3d2230d1780a8467888cf467bd65e2ec84c7e2e4850926f19798c342466c5e02811133d53a0979e70944d122ed173ccfb2521301588bb45c84bcd291ee7d1e719049ca4f733d225dbd54a6d)
(br 69
(k 7 9 0xb12744645da253a3ed632d07d588914ec449699a7e8fd14943902cd8088093a8748a844c8931f50119e34a523fd32f54e8ff1f56219b2f19b0b1294eb0c6199acf1ee21d3a1269d9499e910f57e87b0e6693fc67a059a21c93204694ec054321)
(k 6 10 0x13a8929a2749989d8fa6c57c2d062c496a7485abde613a730fa3693a895dc641ff1f2bd3a2bd9b0104b68b494c6561f6ff0a74e8cd3fcc5e62629d33602a1))))))
(br 83
(br 122
(br 99
(k 5 8 0x3598685aa4c910b898c97ba0a7d041a2656129898fb7bb0d0b64a34858a132652fd)
(k 7 12 0x26433df6334fd4ca12c123e21e1691aec2ad9a39847d56cd488ab5b4dac9101262cf459865d86796f1f07f2756e45a86522ed3321176324bb2dc9230e421294c6567db0c7db247da3ebb07bcfd6e91468c3186bb095cbcd65b895a3d3f5dd34da1872b48442d0e1559fa5733485868326a26ac348e662dd2390aed3aa9))
(br 128
(k 7 11 0x3343eac442d2366a845888566848d62cd50858c244e90a50c4cc30a1249224693a26e90c4dfaaf40c5c8995e47d2744caf4e913176af9e890a46524af2862f137e8a14ad23142648c995c2c1bd8248d5e554358ff1f5b9931766a545886b21248e26b111350822e471309385a56af58d34fa48c2c616af30c8592191c4dfac7)
(k 7 10 0x21cf70b1c7dfa950f3182cfa48c92a51731e3e9b12263c9c2228754888cbc957c98f0928a548f99e8a293cf925e2467aa9438c77bb0c1fb1922433e9207334d25193263e958b8c31868b9452459e77445f2cd)))
(br 80
(k 7 10 0x256532512a990fd81952c1152b710167892b3c33e5729242242cf94a6b01818f71128d057cac4b95e8390a7552c319e4b5222ac4a494c4e16c305f55a4a61b3e5680b1c12679a5c7a9fe4db3d8219e8127a439224f49ea459ea9618f511ec304ac7ccf25af78184392b2d19f254f5f2915b83d4c367cac4a8ff58bcd8efb)
(k 6 10 0xbb095b3d5e2661332948e56cf5da54404c9558c9579763dca50da47aed87031925791f33d56c70c7498c730dee15e3eca6a6b3343bfcc35d883256c31fe61aed3aa9))))))))
(br 100
(br 122
(br 99
(br 133
(br 86
(k 7 11 0x12d0f289d548a959969ac9c8a723ca3256830d093c354e2232f35d242827da8e4e0de6b30e5630e5b712264bd461acb34a88f998a30e6957d8a31cd4e112a728c8f61ca41acde27f294354e030d265e9fa3d8705282504fa53986ab)
(k 7 11 0x44c9509544cfaab12afb0a3998a312acf7d882a3c3aa8d86b915e18635a9459d6e9515223c5f519668d9489ac344894a4a946294fe1c47ba15272d82844a948fa5556d10518e329146cf4683797cab1124a91acf186254913594649cacce541454e2758692b19f2f4a5faa7))
(k 7 10 0x97a9453a347da5444cf76186d67853cbc7bb0c99b3e1a29cb71ee97b0d1a184b72ac53a5e7bb0d5b110de8f96e21a3e8da939783ec9492cac869724347d4dccd9e0a73789329c53a6e5e29d1f3361c141ac9b2a67da549789b2ae261ecfb2ad2a898a855c4c56a8c5698652d133ea6ca094196a56021534dccd9eff))
(br 104
(br 127
(k 6 9 0x2ccfe8d0da4bcfe1566d1fd33808b32bcab62889244919f425c6d89a35774d0c54bd2e47c5dc942ce83154c956fd)
(br 133
(k 7 12 0x28c5b9223f9476d94a342cc3e8ba49cda4aaac61a0a25556a34783fa64b3a8c244a31fd328d11e489463fa556e0fa529fc176265260a911322cd4a62a8d5f2d0afa0a7218aa35589fd653519653cc60b0d08d538899133aabc1ac44e82aca365ab74c91331556fd)
(k 7 11 0xc510d3f4d6a716f1f0bb2ad2e1471f5b851a348fc348f98afd5397c5b8f68da5640451b15563f46d0369fa6943d2cf725a955da3c2ed0e2ec1f52d3db15224041ae5ac5518bb283010a396b15faaf06da685d8feab2465b9ec7b8af28d8b2f10a3dc47cccfa4cc6d28d8ac39687ba9456cbe534a35395938b161b05)))
(br 89
(br 133
(k 7 11 0x8691e3faac49e9212733cf52acf1464a88f1fe7f0fe7e9bd574106f2dd1a1bd9a4fd4f7e819b4f519be0a21a66d3d5619b5752c11f352494919b357ed3d9ea707f7b94629c7f4a92b67bec3f4de52d5367814a5c95cda489fa8f039cf52acfb396e99)
(br 127
(k 6 8 0x227411463f88f1fc3ea1d7667c949e97693bec122bb928992023f977258d8c51292450ebb27a669fdf73f)
(br 145
(k 7 11 0x1eea79fc5067a62a024c8c511e234953fc0612871762ad4e2ec4a91aa723e7ba524b54d809fe12cd035abc5691a4a9fe022bc3e92a0fb411328d57a1d7627a7d3349515214fa5cf6928753c948f9093f83fa5435a354eb70a4a6b4b538cd849324952b14e1cd32ab2124ca6ea61332b26aa48cd244a384a6c4caed1acf)
(k 6 8 0x2268f47c929fc3fd4c1b54e3f9538fc4493a7e8fa0ab7206a9880a365626b254ae0a52ca3cae22cf))))
(br 129
(k 7 11 0x25e66a9c4a8ad254d66583dd2ead26cc221c3faac62a02af33cfa26c3f95f0112a66aec35bdccf4c8c53dd8647c254d6cf1ee358f73ea1a9115a869fc658c5b6a9a8688719e750e25697cd66d1223f898a52ab1866b36b3453d1f0d6cfa58679ae5e66bf54f23)
(br 134
(br 133
(k 7 14 0xa3122a714ea914e49d6e9511f53946244cd28d5e7714e28d5a2b493a5aa33b89ca9cad4adc40ad37a5c37a3e6652d6b4cc51a660ee4aa8c6d2f8712b4ea669bca78449b4919fadd4e28c7711e6d61c1424ea78f8c3578488da3f8ec9ca661f64e77a7aac1dd4e0e651a9d2acf)
(k 7 13 0x1f48fadccf30c7d843cbe6625f3361aa423e67d4c21cb7488932dcda95cbd4e47c7f13627e9723cf643cbc53972528bb3052acf9993d27b1b15a3143aa9d533361c144247d30d7621c43c249791e57b0d8a47c6184f4399b331fa237531b4fd3a99a0ae7d559336185f53c46d2d275bcf54e4cd0921299a9d9f23))
(br 84
(br 159
(k 6 10 0x2bdfe29d6f530c548835b14a718a9b99cbc7b98a314a799882a9c4bb14dac312e4789992209e378bef70ae5b899379ccdb3d5392d4ccaa8c3969b55b0b)
(k 7 10 0x8fa47012ec07d35c2cbb57b2c8589ec8c37c2c99b0cfa187232224cc2d1aa702ad1e43a14fa2453321261a8e5a17c53e1632e5e61a5c6190e4bd96a707b91a5e85a3cdac50a7858af61a6615ecb0cb46a9c91a1697b152223e97a5c8f8a8cf54d97a9c91a1697a3cdb2b))
(k 5 8 0x4bc27a7d23d4e2828f55c8c1bd5a15a6f539570b0993ed7221733495560e2913054ecf)))))))
(br 98
(br 87
(br 104
(k 7 12 0x1354b51e49c1429aa52b492a75fe7f0895293a0f69724d5b2120a4e86b24a8722692c165a21d0545c1acea1c60b0b86a444490a21c8ba2485a461a1c4892b645e3645e169121646d0b8ba165a212855687b2ad0b3e435a27174ea8c4852f4e90b29c8b9ad222172d13a48c84a0a7217e5b23ac84486b42a5c45d0b37956438f69d24448d2f45d0b4290b48a8e2650448c944953a48c85fefd)
(br 84
(k 7 11 0x24a61c144f52d4090ab124a3e67a96c4c26cba3e5254e91329f01137253e87d0fa970f69d6585f0ff3da6c42cde3da5c93a4d5b2120a41525a6875246630d6cf4167a424c322621c6b388be92c8c4d8875d8d74f1033d8decb9690b1e70913d38b0e1a91)
(br 89
(k 7 10 0x2272521a94c244d50d928538fb3d7ca1c37c2c42cde0cebb4393524487236a38486b0d6630d64d8fd4b6166f89c5c7d87ec4ca38b8cb1f68d0f651d1b25908fd172848fb3d7cbfc14f8d8b9496a6a59ed365293d59c90c95220a58dc9421b1b46c2546cf)
(br 124
(k 7 9 0x49c353d14792867ac66a51e7a8d0c67f88d11b350d70d4f6127f2b64694711b5ba69054953a2e44e9f67b2114a428cb10d84c6d1a46cff24b134e8892149d3ba8c4e53d9194748491cf49ca7ac3a78659f51730c8dc95fe2b7214e43ecf428d3d3589da392345ccb5398e26fd)
(k 7 10 0x13526a2465a48d177eac411a48d1d8693c8424679d3cc329679c265a30c84987232568fbcc245870bac9092b30b8bc3430e5a7e8933ecad8ab859e6c386825a9c489ac4884997ca7405fb5912380a6eff25a7ec4e2e81)))))
(br 103
(br 132
(k 6 10 0x48a9c46885244a396a7a1231116246a166ab326a12b479b44da44a39681f623359eaa45b51a10a51a364a24c1466b42c467af913647926294fe24c8f5486924d470d)
(k 7 12 0x29c0d72549aa48b94f4963e81acc3e4fa07d8fa5aa925a8face4a55ca38b94e9b0a951847aa4955585192325598952cc59a069153c9c4e84e8f29ba78ab29e061269d136857c823e668b9f69d2668b8f945d0aab10a9b4a8f945ca71222454f270de3b91e3387b48a5a1ee06217353e50b4f59ae459936888b3266ab3b821636a31524a88d42a6c99842cb562ab8b9252669ec45f2ff))
(br 71
(br 124
(k 5 7 0x10b30c9e9faab11b18757988b930e4e4be12930ab4b986899257f8548f330cab42cf61311)
(br 104
(k 6 9 0xa324c79896926a5859331b4a355c9c2ae5a1472d79c2414705498569772f15b052461a5568da16a396b0cff)
(k 7 12 0x29c428969a50b36aac14b0b9392d446123cc96bfd1325b0b23e3fc93bcd0b96892bfd13889f4a79f885c9c96a231324679a5f0995aa48882164b137f8969fb4129e1648c4b4fda0c2e5629e92a132329f0b9aacc3789b499232ac5394b0b939334943789549cc42ce460c72342cf38fd3d7221cab13655c7c1de5af38485595a519dd870d)))
(br 83
(k 7 11 0x42cad051a547eb46722ac9b42e1a6f25e2170d3e4ad9fd941b4a9898a95688712628d0ea9978f93fc449792f92861cbdfa17648a344ade70d18689bf4e2242978ff253f55b030e23455a0de54a8c54ab536494b309b818ab59d3d722e44889151c2c81a56f393852c3895a4dd061b1784c7c9785f91897c352b40de6235f221e4e40c7ca166f1f281cbe262b43cd2f7ccf421e461232f12a7f79c3612cb)
(br 75
(br 127
(k 5 8 0x12148d0b0f6a0877999a2504bb162ab8bc7c5853d549f31111b2ae2e689f285)
(br 97
(k 5 6 0x26c889372f055c2cee819bc49a222e50a2ee065f)
(br 132
(k 6 8 0x11b3fbe447e1a1ec254ea7f96c8c53e5a215154344a8bb469632d3f8bb2ac9b8fc5c32e1a68886b2df29584d9972d4360626e2f2f)
(k 7 9 0x17c2fc7c8bc0c47e463792d0df1f40e2e9b15240d2a2ada206f32d5259c2d232721642d66868cb2ac6f7c8953e66632c3bc3485acd032063f596f9a788728c96a1421aab8f90b42a074f8bae4345172f92b13365be50325b1710ad197842e5b171faf940c8590397b2cdf13))))
(k 7 12 0x2e4b3212ab156919230ee751765f96884986f9226a92ce222cc55946f96589b1f2ab1f33d156fd16690842a6cbb09528cd2ab14642ac44aa362f2d1259f93f485f612f9ebeca3a669e9f5524cc7da673d7cc4417e7a1f6827d89128e27a7d5da564a3f4215664d9564c5473d7cb2dfe87))))))
(br 102
(br 89
(br 146
(br 103
(k 7 12 0x4444281fe46869c434a254a4d4a726a454892948d2b651362bc85528339140ce8522d251f4883fa52450df570d31f4ad4c40caf8d9494d9769581a5471b485fe146a7dc5358b8abc0503256528d1213f4e6294fe2e535524454894b0d31b518b952449d125ccd50ab1)
(k 6 9 0x2367dadc4791a0d6ff1fe7f4ac0457a2e2bdfebb1560bb34a1cab9185b9571f2bea610e57c8c3f94628d5f1746a9c1fc7d9be2e5587f0fe8d10aa30fe915b8910a3a4a1dfeb1))
(br 139
(k 6 10 0x2eccf4d423e42a5d6212b1f4b4af85ab44b44488547d634982867a166ab917685885c163e1dd03067489461cc9b3fa159f3115e2b32d4e5358fc344c60b01)
(k 7 12 0x177231058fbfc4163641442cd49591b3c25d562559f0b11b5b87d11e82a44a5255564444a92748d22ab111414e32b091829358188d57c6d9e4340cf44d866a86d3d1114a46abe16a714a4a880c8e567c8cf03fbdc95b3d0a4abe67a48e1a21a5cc8c21572cf9ac2488a16255fe42d1115e8f90a88cd59efb)))
(br 92
(br 74
(k 6 10 0x2151f1233e69e4acf9998f9848518ff518bcb467a162b6cb0d23e45e161ec47d568f5d83a88599a2e4caac4ca6d9f350fe2dd3a5d8478ee3da747f26c34aac34aed9f25)
(k 7 11 0x14f0b22f2507b798a385cd47999e54e662a7338b827491acc5c9fd3e170525a1365dc5e4a51c47d32a715e265562654ecf9ac0c4b61a0f742cab33e632d131998cf84cf50a11f33424fb11ea7136578a73387747847aac9b42b3e6a27445d33a4867aae62852bc5594e5266621b2d10b318b9de0af9))
(k 7 13 0x11145c869258b8235318bc9603031119e8af86be44950d8b89aa1b0b24a86c5e3e4950d81a544153a404aac2d5e13b0b0f747cb73ccc38284dd25338b8a70a7b2917aca743784b4eb598ba5e16778691722e8521a9781bcef3316f1785cb492a1a12c53a6e5e45c86a9e171f4a81fd3a1fd2ab723e80abc8684c913179292f4aa9e06ad)))
(br 126
(br 127
(k 7 10 0x5dc9415f15132a4c2c9ca931f63ab423c4e9664a1f4859371f63ae4414fa2648ac5d72454b10fa4cc2d5a24291aa71f10a65a3eb113d8db3c5794abb92acc504a4ae45cab62a22a992ae165d85ca141ed725d9571f32c5064a4550b47e421ec3eaa66b97abd3ad1)
(br 137
(k 7 11 0x15ead2030320207d3b91e11e6b57ab447ae616c7085abcfa49429e7a29e4a7d10a29cbb92a3d72f920a24abb406464062e14a6f23c37abe16b3216659762ed5e2744ea1c9115a48d1742d3aaf358fa4544288557c2d66d1)
(br 97
(k 7 10 0x40c97c3457885abe1a08f85cfd2f48d8ead09d1f4852468f7c824e173f48d2f63a06b913a4bc57a5e9d5d849adca714f2f20a8f0913a9174eabe164d602d12062bc57c34c740d5a13a42be4c714f035c86b11e1227557c2c2e51e1ad0b57a748d84eabe16a708bcbd034eaeda34f)
(k 7 12 0x86a42a509d29cbb68a1a4f6e32515e4792e2ed0e67cd4869155991f33d360ff1526b1f22a9ab3df619e8d4bcb10d258a5e875dc5c67867cd48529566265a30b0b39086324b1758832e66a3ac4a713a52aed0e10358c944348f92a744da159ef913a23685a7485478cb3e83dc7ccf63847c2c47a24a76887f0de588ff0b33c85a956705))))
(br 130
(br 86
(br 97
(k 6 9 0x47a8c6d13f49911262935389357aa43dd0a4cc579574ccf742cfc98cbd26d115e29d360af95a9c57c2d1e11f0b3dd0ac7)
(br 92
(k 6 8 0x7b0ab26e9eb129f0b2568688f929322151f216b78ba545791f4c54e126cb9789322a7f3d92d065d3cff311463fd2616d112f379364b48a89b8f9fc8fac4f611e429bc98a92731ee16c7)
(k 7 11 0x42c8f196a7216c70ab1eccb9892f12e639ecb13ebfc97a2e0f631e02589f5fe14e4c8df1f32c9313a498fe639ee629b0d13d8c78587b22e6898e3fc2eb224c7b18f2f42cfaaf14e8b8a749d261fc85abd660de6b1ee7b10ab11494295f0b6384295e6b24c7b9267b10a4991357c2da2a5)))
(br 78
(k 7 9 0x47caf092abcfa29d133fd2a2be1acb0752de6633c7b42e9e42cb78b893d953333e4a1868f11e9327aaf0fe23e668514e17485999310bb0d8b847a6cbb929ddf208f4367242ccc5b90b170cb5b8b726cbb6785dbe52b47c952ab9)
(br 74
(br 134
(k 5 6 0xcf0ab33e4b1f14ecb1624e6662de2e47c3fb3e4ab9)
(br 150
(k 7 13 0x63a15622c59f4f042ac5fe216cf98c5c28eff8097649cf91a59e49d632512b899217fb2c2ccc76796212b37a16662ec2cd2b31d0acf12131eca1cdf258a5e6f0cf31d627d9292f18e3fa670b4c88945444a270b1495850ab18bae42dc939386b2ee260cba79fc7ba168fa2572d1)
(k 6 8 0xb32952510a214cb92ac41fe7d1367fc7d6624a4cc7c4ca4a9307f4c8ab2ccfa855c898a6cff166b92663f8ff369f5973d)))
(k 7 10 0x1ef2d09724c9b2166783ac2d868f9688524cfa29c3a8c28f06967a6c30c61479369386b1c96867cb46394f1f3e8429f4859627ccb5721f41fd766787d58cb64a14e8ba4b1f0d257c2e1ab30932be16293153de9a2bc42e4f1f86885826c550b5c9fc59828eeeab10ac34791f2270b57a242e61611f0b9392b31caf04f3e8da8f61a4e5ad1))))
(br 134
(br 82
(k 7 13 0x1ee30d178599ec72167bb448592342d9eb307b28e7219f0b216799ec4baac33d8e9b348cf1fd2d5049c8a7a0c5e121a253aaccf93c7c23cc75c96633d0b2ad4f1121279817d726891f4ad4ef37b8832cc60a9d9f0315360851a5442d1e45ccf4db1d722168ba555a3dc9792b7ba3ef322a8fc5c28e2e55c2da29302262f1542d5a33d6622e55c2da2af)
(br 74
(k 7 10 0x65a9c79a2f330cb79c54cf2172715a42c49bce822174f21679dd4fa12f438fecb13f799f2937d92f23f230bba7bcc3f92f4d53acf92915097559365dc7e2eb907f4bd263dc7f4bd960873fb2ca084da5b6592c7e4629c65a5a7528297ac4f725a1627f65cf44bd2612e438ff2f65c55e61632d4548ac7e2f09)
(k 7 12 0x28d5e85c9c9783bade4e42d5ecb028d570b57851abd86d1103344999a2772ea221d43a93343a3ccb0eaa39aa2a33c91a2e798f399921679dc3cc5dcbd1e3d99632d46d192ae442d8684842cfa24cafacb0c0a363c2e4e1dcf30a33bc2e9eb901629b53c7e2f093a813ab926cc3a6bcc4d91f232132f04d9e68bd3d7284c7e4a2e4c322f0932c638c7212a38b823c8161d6452e5f0979abe2aad)))
(br 138
(br 86
(br 87
(k 6 8 0x97b44aca1211a85c5d660c342e9f1768a8c234c3293595490b4bc7f6887f59c848594e42eb627eff3f94b56d460d70b8995511e3d8d6d14265ec7)
(k 7 11 0x26c5bb0c2e5262e4ff658a72352f42e5611a9b214938ba545ba120a384c5c84bccff4d893222a761aa445d365287f4849b295feb314e4be1216e8524d72618b714a8f18659572930fecb8584cd1e4b8953fa141fd2acb7fb444bd4b7f84bd1ea52e4535539292f52eaa294c3a4bfc97c26221fe9b113266ff1be9211f0b3fda2a511742e92379f645d0b68ae42166b8982fa254658879957317bb0d0ac7))
(k 7 11 0x9525a03fb3cc78bcb52a1fe46d318ba3444dfe8bcb64ab311796867a2e8d19e2c4f7254fe51cb566146fb23c889178fa349a85f2cc85a3cda2da994952b2d63ae418e3fabdfe156a3236a5d052f0d6c308924c7f638ab4795f0b96b442bc579fecb5487fb2c256f3928a32162eb94a85ca3c2664251abc5c98657c5c6584c9972157bfda29d))
(br 99
(k 6 9 0x1172ac55bfc91a224bc57a5f1394893a42ab8fa9c61972528599f72922e7fc7d1a4acab14b49428a52e52ab12126195e47d318b8b930caf7986b2ac90a6dff01)
(k 7 10 0x4e926a92cc6194630e5ed11a2126c313ab99083fd2a3fda2b93fadc2c4fe1e71f9082362f314242127f819210ff178fa952a4248b9e64253197a6c49a2248606c35490332c2ad4b1f68a9c47e420a590bfd015991323e80c855248cff4bda2af)))))))))
(br 102
(br 124
(br 101
(br 91
(k 7 10 0x1e69729c3cd0a1fd2f2fc98ae43cd5594b460a991195551b538f71a2869fc1a286cc4fea742a442450e4c9e63ccfe4a44ca2694cf52d435ee147319fc989bd4e21a871234cd0e44c90a5345121a7cb5327f28aff12f7d9a225a7f4c8d194abd7695)
(k 7 11 0xbf0ee95890ae576af0f34d879b150d2aa555f64cbfd0e18a7da8c8c92b2ecf35ca655e434c52cc8698a18b4721b0597a1ca7875244df0b53ac4068c2cc5a7ce4f337829e570d2e4d10a7959e6c53f84f4fa255a30b13d4d612c55790b315feab))
(br 87
(br 98
(br 121
(k 5 8 0x48c91d6c1fca39c8a39e82ecc6a5a29c451a8ab91f684a2e95)
(k 7 11 0x4798c4b07761c2c478ee7b05190aa7589371fb294d54a6b0b13454e1a2ab30c8db3cfa435558b9170fb8b91734616a510b688a7c2e2eab14a46cfb42d12c314e45cfb4ab3ccf3907152851d0b33a950e217170e247b455625c4a475a3a3c4790aa7618771f6849fc3f9c44a99d9f2b0f628a8710f17389170fd4ab45560a5a287190a2586bb))
(k 7 10 0x10b21cc312acf119255322163ed769552afc858a38a3a1e2e715d87da0cbb094a1b173ed029567acc3cc1ecfb475892b117869f6f3858448992e841a161b2b24e90bcd9e45cfb2ac3ed1a4ab3c21cfb23d2a995dae42cc4c9ad4a4e8991f659a9426487619572b186554abc1424a1d4a831554c955528fe265fa758584792d4a56e9527296a0a12b29a2967554fb9aa6576d1))
(br 129
(br 103
(k 6 9 0x1769d11b4beaa4d68e22656a713a14e652152246d2b1f74745d2ab309112b4796931257479e85bcc43ed324acfb53d1e8a46d2b1564ad4f31176a3bec95a8eb39aae44e956243354ad4ec5)
(k 7 11 0xd1172b11f62aa892544ad56d19487dd1c7dadc95aac448ea2fd22c39ea9c27eb730c5594a5b97c4c56e7f538b709d68b0c9a84aca5a2ab4788b9e6a55faec30d7e2fcb72463faac5b9572d1e65b957455c8910f32ed6e2fcb352d15a2f70ea1ed7628abf798a75883cd4a8f10a47a9d8614e7f1355d91148d2979a3d56c5))
(br 136
(br 98
(k 6 12 0x1461fccf53ac49aa944b94e5298625ca72f88ba94ab3f91e67ce4618c3538a514eab3f8ab4797e1729b13942a9c9aa759f2b11a17c8f4098628ac128a7152aec4789aa957e28d9ef3)
(k 7 10 0x135a3a459eb31324894abf0875896e6792b6188f256cf598912957f0d08f9ea1a12e5b95667c344b867c268f3d428f333c79976970a75899e59e662ccbb8b853adccf7dd1e8a2fc8f0bb2127dd1d0e10efb2edfeb1176ab1323ccaa29c84acc5390afba3b3e6ab9))
(br 66
(br 171
(k 7 9 0x216a706f2568f53b0c256cf539371e6a30cf959193ba9d6219c4799f2b3cd56c5062a5c3150d85a9d6246d2b67825a9c8f33cf355ae41a27f7b94e22e7f3fd620673fcac3f88f53a455646c93a568da9c95c245553148c5d9eb3)
(k 7 11 0xb721a8c90e8bb0c8bb3c538554ea8da56a76196ed10a7489e62468f24695bdd562aca71e70d3ed6228e95c5d1b67ae42dc1fe5648aad4e246959fc3ed22ff588ab1567f7b849c9a99d231b22f2b67acc618911067f10b4190b48bdd6e16267a0c67a8c1ff0b419fc42dfe21717344fb3f8fb67a45661fc3dd22b721a2ddf61f67fa4566b103f8ea9b2ae5611e7718cb348b3d732d))
(k 7 12 0x2dccf19e4e94a28d6319f5519efb2ed331914660c345f91e3dd5611910f557dc2cf75b89567acc28d7e1e6bf10d79adc52acdee11eab5db447b95616747678992ad76b9047aeda23dcbb5c83ed22a76187facc86ae5624145cac43ed22a709568aed6e12ac111746d22b30bb8ba5641484cd636b96787fac44853a48b3c558bb5bb447f8f755834616915b8992968dd1c609332b67827582cf5dae65a77))))))
(br 103
(br 89
(br 88
(k 7 10 0x9aa9c9aa4494a6b0325a50a064d511849f6142ff4464a7b20a2068952a020caa522f0511681a423ed1ba4c9522b712241947888c5434416928dc948298b013492520d0150a8c5094e13588d2c49e1b0b3ec36a4f2b418c514e8914eb94890929c8488b29e530345c849058bd260285)
(br 70
(k 7 11 0x1250da3f91f3514f051397a9fa54c4aeaf479285982c04173358592b82880c2d2b94a0c6296b3f47918b3928e42ae66a3d47d2569a8f59ca932518a80c5c28cc6a782880c5c115424e50346cb32510b46d423496e0b26b42a9e529109ac94958d85ccd51e494e2bb)
(br 82
(k 7 10 0x21a62c44489770314b88a46a122e436228292b948496967dc4448977230bba4ca6ca69212949122bca19c894cacfb418929a4852852353121539f64b529485354897628b5921a44a165614248890d3ccea7296a7aa6fb044923578f90a0896299d5e50c5e730b)
(k 7 11 0x858098a153a29fa4529f0b4ac5c2a68580c240cf093eea6236fb3d8911f68309ca162e29f397da561735216559473d8a72742ee4a7aa848c98a7aa4a91348425063290aa112b7dbd448b15031103888340c2c7b1a53a42c7b14e4e9a572216f52927d11b3d94934c948590134c5c5b888ce49ca574934a9d2305))))
(br 129
(br 136
(k 6 8 0x51c97a8e95a8428576284c395afc7d9e62a2a2cbd76958424eb3d1f7450877dcd68eb913d539e623c5886d61a2e5611ec30b59f74739a9d22c5)
(k 7 11 0x2fc36a9c29d22958c55362e4bc35916c579a9424b235394508b91d95721dcaf22eab246a762ac45895761976045ae4c55887da9d874717e1dd72bb8b861afc3e8bb4cae5e73513226576246bb40586132672445b88558c054e18645a841b64a2ed2a9912a30e5620d76a55f8a5067529628b2029592aaf030d1a4ad14235874780aac48a9d8b29))
(br 134
(br 136
(k 7 9 0x1721e5629b26e95a669d0589875995861d65e62c576a1182618a4a74a55f826d4a55ce58a3ecc31f661a0c7d986f328a52aed4281182304b15389d5f8f314b396295920cf328a529eabb508799a442ac42cb334e94e15cb14d9d5728b)
(k 7 10 0x51afc9c93957b145f98641899a12bf799395da842557e12a23c8b34bcd8a11661bcd422fcc510b30de6a19aa942b2f3508a745d2b137acbcd8a45d3516e42a2d72b114e204a4a257e133a8bcc7a95f39628f3162accacadab2bb1397a83490b33a4a2d7305))
(br 139
(br 74
(k 6 8 0x2bca125a4e55e4b4d2c50991465da957e09cc2ccea51828d62ca49cab22ed2b4c8af2ed022ac95a84a3a56af172bb469571dc40a144ca8450aec5c85da6632aaabe1735)
(k 7 11 0x1a4c12c4bf1624cc8582ae44c8ab2946090ab16284286955937052c49aa65732d1624957e1f699073979d47dac5720ce3aac49ca458b1118a495325142e929919ff25588a7528a4d14b1a47258885ca34b124a1dc6d5ca666aa109a976a1143015f89115f3715e1fb39559c45589b57c058a81))
(k 7 12 0x4cc2c26617351329987a95e8d17e57a964b2909931458932b9968991f6b90b25cb1622314828bf888bf316529114e891114a4bb5fa643ed3251e223160ab97a82e5767b18aa3172990f55d9624a51162911083a3ac5726718662885a46c549563011024cafd422bca131411aaf4484e55efb408f32ed723cc79ae479afc7a95e12f7dded33278613d516bb4ccd4538c57e89ea845da56f54cca52b21)))))
(br 97
(br 104
(br 130
(k 6 8 0x1768f08f62a947994980a8c449322b6927717e17ea52b5ee42c85a532b53a14234895394608f53cac4cd1e11ea79faed32f512942d4a4ad0142cbb4481ae570b12ba2a6a9faed32af)
(br 148
(k 7 12 0xbf2bc538c557aac8195ebb15e2ad8a2bd76ff10a81bcc538d65d9e67f88f29c81adcff4691706b81bcd4b2517e47946538a329c77a48798bb3ce9e5f1768f12eff0a379afd42256a70a3aac2c4caec2ed023ab155f3513252897176af2fd424789f91e5fbcc5b67f0b3585795a772948d62cb42850a5192f2bcbf4c8a1274418835da65fef5)
(k 7 9 0xbb092abcf55dbfc17f2d428757ac2c5388cbfc96a065fbcd8a7b85f88920d5f2d85a94538a7628a7132af5d8bf122c5242265424795ebb7f8a112d478a35fb1452bdc50aede60f326546bf08ba945fa6542265eaa7146528398ce3b8d6a74cabe1735)))
(br 129
(k 7 11 0x24a6d4d54e57aec3155f47097a9c5dabd5a2b57f290a2ca55e5fc0423c1dd76af948a50a53690329176af6284d5023dd4a9b5fbcc5d8a39641333f36aec47a454e1254ca9c5d94eaf14e5da3d5a3dd7e214910bb4692940abcbf1291a4da26ef34085d94e6948a3d8b11)
(br 134
(k 7 11 0x176a11ee28c8585afc2bde69cb145da6615ebb314f779850d648b85a943b89ca5d8a5388b9e69729d4245cf329c29e16959e6c557ac46297e16e897a848962216b744ab45652244b14ef0511721d425685d92297628b12b491538c52dc5098a8729e5e102bb1594897627e999a5e6c547834b14bb2c43ce165d95a4e58a815792b244315e6a4a057f11)
(k 7 10 0x284216993b8997aab45092f88b144ca0a49547316224444a5024ca8616bf0ee162a14458a223470912b65a508c588ccc50c2d7e2ec1ad5ead2662861680afc0e2a1444854b894a85115f921137404ee35d149ca52fd57b150317))))
(br 88
(br 89
(br 127
(k 6 10 0x1052528ba0a912128bc04415169f91f8b88b41517a4ab496a127d8ab2ec16b89d16525260aad20b018ba5c51df6237251498dc5c88bed225d917236a9c960287)
(k 7 10 0x8b9f6b93fa448f9173fab4227473f889d1cde53e4621b2d13f80a9c28f4b46e7e58c3fc4e93255b8a4d1d01202969bca5a571f8bc14214aac5c1be267dcb421df7119f929414fb0b9acc5e3e22f0d1bc48d214a4fea120aa2a6acb0832b4de4a5055bc7e9f0b))
(br 129
(k 5 7 0x10d21aa728eb908b2790d3ecfead19626c86a4acb3f8cb5b890d1ccb3155ef3)
(br 134
(br 121
(k 5 8 0x1114bc1dd36565967f212216b22928b4255a415729711622cee5c89d65adc45eb232d02af)
(k 7 11 0xcb0eab92be8bab42e50e29d560ab17e72c508522e72a732c1d4bba7875244bb8b916b99a845ae465841a84b925ecb43bec5594f43916a705f2bd8a568429d4912b54e244ad2ec8b5cc5eb30b163a490a5250b06388c5cafa16b73b88895e53ce58a29c2ed0e5bccc5392f45ce59626b0b0ab88c5c85adc51622446722c733a4a2d7305))
(k 7 11 0x7dae42dd11568b71f572173116290102cd3d5a53e02b765c14568b914ec58888729d430b17250996f314f55652a48598883a9474ce0b2d0fa495f7115c82b65a80a5d4225241602b765bfc1ad5a13680a5c3389b79abd8a2149293342ae4539053bab43fc999bc48adcee16e3ec15721bc8562cb4293450b30514f255683f9ff470fb335c98b111e653896aaaa2a6a977fa851717))))
(br 91
(br 130
(br 104
(k 7 10 0xcb28a96a669fc0447922bb0fe5d94e4c879bdc51c050a0fe48d1c2cb3f4caec2cd2251c05ea2ce9965a343d51614ead6587f132af13348532cb5dcbc2655e6589fa643fae44cbd448532cb988f328c4695948ae40ef310ef1f3f8bb3cd1227ef30fead35a665a2674f1ea23e9180cfe530b)
(k 7 10 0x2e45cc44f50b94051a29c44aee5ecb1762e51a12d2bceead2e617171ee9984454e7ba2c4eb2cbb978cb22e224489454e770b97aa2e170d292809ee03bc94f54e94e9113f92a2f014690d048bd67ea708996c5e16b3))
(br 136
(k 7 10 0x3d42cab4b9085a655a7a972fb17e24b2f56973170ad7b85c95af7116a72ed1e2b42b65ebb15af77dc0c4694a1f6f714792a7447d7227f479293f7aa9d22514f52955ab309d7d845a954e1fc42d16750f53aa744cd0b458f252a9d5a22c9d42de629c40ab5770d)
(br 148
(k 7 10 0x2b4cb17e56bd4798cb85840ab432e1699aaa3e9506924a8d65c0c56a02202a785acc202b31458f84be269bd565aad0598a6132ad35d163e23f635565a9585c5c1d48d808af32cf55d85291fa28591ac5da3d1fb29a43589555843a557665a35e6244a327e8fa5479a945192a4c87f52d549c8bb4c92f0bf4f2369cd4c20d333f48bd616d1)
(k 6 10 0x68aec5c95a2e496ab62e25a831d498bd5a30b0ad0349adeed17982b2818bab457a54b315a3ccd245d5f0d15e224692bc1a4ff5996b4616a5))))
(br 85
(br 130
(br 104
(k 7 11 0x4a53380a34468691828d3f8ea44c3bcfd1f23eff5d83c8b28d62a5c23437a65ea0de9965856529858d29122ea3a560fe45a98399fe169912b51ce24c9968d8fa9c2ed010fe99a3ef346880a568d7a94725679b14439febb1ea4a63e524b996c04d28f0a3a3d768090b528959d447aed32af)
(k 7 10 0x2e4c5172a710b5690b405720b91e51a771a411b3938abd8b170bb314f6858629ec539970b3c822c8f9cb14d20eb530ad2ed2f0b2163ce9e8b5cc344e8a7a5c8f6292d172468d27d091348911fe5946aa72521647e03173f85c922444cb2ca348f8a53387f1b549486021c438c7c8f489a54eb3))
(br 127
(k 7 12 0xb9265290bb5ca2c40494b151b1715a12551cb28d80acc6287aaed0b4c879b14579ea07d23ed2992e4d21ac8f46aec6583a9dd5f0b9a8991844ea66770956284ca3ca125576690c57988f5d91f32c2cbd6028d0bb9ac2e52d1)
(k 7 10 0x86a067b42c888af8192acb0478266429557aee6a42c3b916bb88ae44250d3f888c345ca521a48da787184c0d1e234234699494a9505f1fd458ba055ec50ee6588d8f825b4f21d1f9a93f14d34d3c9fa1e52bb0a112a2f9a484a366a12a92a8443a9a6994b151ed1)))
(br 82
(br 121
(k 7 11 0xaf15ebb1ee0f6972bd7625c4aabe16ad07f21d760a4aee5e22617171767b95985c35023dc90a1a484879a86149652bb0869d6b222e99d56530b4aafc4257e495095784d9294aafc28d2aaf8b89b23cbf07dd650b4aabe1a45c51653251371c4ff0981b1413a976088fbec359f6691427b9ec418a143c2d7ed1)
(k 6 9 0x132bb2b494b144c8a126652bf0915f95a2fd762ed8b170fb8f88fc6cfb2367dab58a4a441a1e161ec3dabc13f7da127188a1d76b318a42d6647c8323e4a616915f83d95ac512941c2d5ed1))
(k 7 10 0x12915f0b1725d95e10e3daec43c2c50ca57f2124a569352175508785a557e0af5da17355cc5c2e48fb2d5e3dd7e0a19ab2c21e6ab910e556529522253e6b255dc0c47d055c89aa84a35f843c942fd962fc8f50cd465c1576d1))))))))
(br 98
(br 103
(br 121
(br 124
(k 7 10 0x13324a4d51a2145fa8444536b1222a79e84dcae1b09042a069d5389a927a284da1e671154888a15465649d4353d116a3212496664f64e6d50b0c5393d12a43cd54228a8b818435534509db2cccc74989b136b10c34e88ba289b36a1e22b91454265e42492a1b459590b4ae4eaf)
(br 134
(k 7 10 0x25b05125348a795a162669340d5945a94958a94464a7dabc20aa76394d99858a6c8b116c7a784d92f49916a514e45ac68ab920697a6ea7946054dae228b4bc8195f2ba2854cb4548a945c4666c30719789bd65235888730c519574b66e43a366b09)
(k 7 11 0x7d0b999a749695f2f0af274f609e174ef334d9f61ad3345b0cb38c33b92d45c2c1ee6e0a15297257cbe9a29484a9caf20ab946850a9453ae4af85b1c3ed25578a52e443936a7988a72228b93845ac497962a98487125a82a245793388975872b2123d82c68a4f54b48a9c2c4d6c3458578e3091225386b478a68eeb145b0e5703)))
(br 128
(k 7 11 0xa985d3d1730ca79868b8618c38b9e67240cb384887255215ca34909033d57e0a95fb0e5a29cc37e8a32127ad6429cc37aa5b2146ca44551a2e4c3a6885c5c8bae481b0dfa42cff4a65a47c85abd0327251491949722ce128d22e3e97261d344e6132d9aac49a85ccd51a2e4a926a95abcf5a68b94ac90d3c54b0e5b05)
(br 72
(br 154
(k 7 13 0xa9152bf2bc2be4ab30fb1630988836ac64b5502fa4ac75796739081598528a940a2c9b4ae5e3d9331ea50a9e162949d61a3c949528c89d9290942e221fe84d2c84c6e8e3d49511a96b1c46ace72a314e2bc61aa44a67aa7409174ac57becc7029e966b46d2b3ed5287272226aa4f6530b212928ff7dacd62424b91470b33953ca51a85)
(br 130
(k 6 10 0x4c4a6c953906f4d911172f5458a7a72a311a7153888a2d862a4a3ae53992c849298614e54ccd2530ce32b085cc54626359388889c67317)
(br 136
(k 6 9 0x7aa7436893ac552909eb4d1f661897a8ec33ee062c4a5a8e2e2c4c323e572d116619092c4c3958b130e073d)
(k 7 10 0x10b0d64ac5c818c38bbf424a7181a567f9218587112657a8e2f4d1039e845d460d71742d665a3fc918c39cc5c91c0dfa24a7ea1496c2c5192d4950b17a6ac42167a968a92bca7a6840d0b3d14642cb562494494db4d11751cb54a27238c84ada6f2d0a2a9d6606b42a9e073d2568ba072546852bd4c31fe61c5c22d4e2fc95528c358c0dfb29))))
(br 58
(br 149
(k 7 10 0x10d2c53524a9ea1af910b868a758a6a4947d94e38c35f2af045c36225c8af4444792657be64a4153d12652845c15730d53c9c27a86be5053892d4345ccd492a1a9ebe50ac30712c61a4dc879a8b14f62255c42abc538a75086b5786b49a064cc7f1b6233d7cc24414e257871529351171113661c1572445054849a86d2162282c354ef5)
(br 156
(k 7 11 0x88cf4fd0b1ac88b52851cb4af266f582845cccfb88c34849865353d3f54e29e230307ea9d024a9455c849abc8522ca36190d84c5c4354d8b9212b30d8590b06b57c5d62216af42485ae4f59a8999377dc3622216a529eb93d60ac703e846c85f692a2f4557890cf50d24afd61831c4449c3612f9)
(k 6 9 0x10917261a132d2374d172494a725ac354852bd517210b93fc3f4d6af588b94692d2367dcd5871708f4f5722233d53c0c2bdfe495864cc49c6cfb22d723ee7a2bdfaf9)))
(br 51
(br 149
(k 6 10 0x88ae42ea8457a543e9424aac47a90e14f055c8ab29d8629c5357a342167acd505468712e69a12ac796a94549627a8935c8a9618932355e2342a60b2d52a24439ea5c94af7)
(k 7 12 0x7dcb453e167d2522e5093d47ac2e6ac707dca5119e89347cc32e442e8aaf252f5468812c47aa95fb212a67da363ee230315941509528b324c1f4695291a58a2c414d25891aab5c94d4b47da16fd28a8d5785594e812a685a2d8717043c951a2acb31113ea9e7a24aa16184a9f49390b3ecbb3d10b3ee8a8d3f55ef9))
(k 7 10 0x2b2b9204619eb29087858f59785595e4dd3d549725d61c444f5862bca784886cd431cf572f91862bdea2e440926af14254a1c4ea1a1b67ac388927172275861fd5f3d17257c35f224c44552c33d60a7114e1a421d42f984882aadeac1))))))
(br 97
(br 124
(br 121
(k 6 10 0x13f1424d48ba06814290337a9c5093309d36c0ca19ea0a445468f28a5189b8193f50afc21c9ea3e8a49d46af)
(br 93
(k 6 8 0x439c44b93d818af90e719f97c4f48bc4d42ff1424867a8693a0e29d285faaf06d448558ea6d04dcf4da7ec4d421450521d3a8f)
(br 58
(k 7 11 0x15924b4511eb90a981849579467d11e12623d4325a39b45c8da5f92642c479b45fcac95a4c11f2b36a16ae0fb2128d5e51c2ec84479b6073d1424aca357c3412e42a9e0614e97578af24d4a2944091f473fc2f9fe42c53d1d5f1724c92a521274595afd42fd)
(k 6 10 0x1bc21cfd50afc434fd4393a42abc4795e11f0310b90885a374751abe722fcaf16d5155e3ece69a2b67da16af11e5f95f2b9e852942bf14a29cde2951e42d2b57ce5fa67))))
(br 104
(br 130
(k 6 9 0x91224a915951879a3d4a21d526905fa454a2454e1b52d5495a9311e5385f23d4628d1252851d34959c552f50970e29354867226bb448a923d5a0a91dceb0b29e56ca522af)
(k 7 11 0x3cd7ea12ac40522af10a4ea9c488bf2ac2ecf350a9cda14e57c4c872fd3a44d5a3d4ad3aca428d2e24a1e55b2f28d1e2ca81a2651ca50d0a147946244a342cd451bd54e8d1179c9451b50d3a851a3c4b50d3591751abc1ae2ebf488a329c1be321be5284abd5a1aca31eea7085a3c8951afde6a5))
(br 84
(br 87
(k 7 11 0x2b64b3f20b350f32b5121d52e415272d04499c71968f34f4ba3ce1a24d5a222949ac2b65288c4c88a52bf25a86ac493451473aa0213a6b12f4fe225f1dc1749d889c5760df4d22282a2422e5d88a0a9356c849a83dac69a42e0a445059e894a22872c4bf1231f84d949aca0a7aa6ab2a7c165a24b0556838c155b14d1c4ad35c2e1a91)
(br 95
(k 7 11 0x9eca479cd4489194a4ea22d621f69b22c45a4e7da444590a3cc918ba1aa334cb429de626a8bbfc7995a8194a849a9012b65282bd456833a6de7030e2224ce0f64387326cb4408f67d4352221a9128c9b93733a6c7b122496668779842a2c459ed5b11)
(k 7 10 0x12d4d4f327e7ac143cc919fc44414b228c94a0a713a8829bc89875909623d60aff8087110596a066f0a14467a96bfd229727a5689d10b3d1eaad075244f342cd50210b035883895af5828bb04f40ab4339225d88156cbe22a7)))
(br 129
(k 7 10 0x17729294b11fa2f8bb97a9c2f935358b13babc1272956a02bf11a588af1e5024585fa042c69b0d4d4921bc4347940a3caf2fd224944a57695cbc1e6522ee5e8f27a948b14a536bf36bcc44d76488bb978bb244852b440cbd4e2126d24436cbc51cdb1347838a6e89a045888135a442b65229d13a3c855e3cc94cac4889156a2d7f11)
(br 134
(br 64
(k 7 10 0x56d4f162c1d64aca1c9c95aa788f2beb2ab272232af4897615e894655b4d14e5f89ca334526e7e9235957c5c5f9194bc8f2bca2afd5a56c9795b5791f595d8bf23d23110a0ab28f2fe5a12243a3c4deb2bf888ad924ada455ef3)
(k 7 10 0x173410bb5cd65173cc3a9225695e15b3f122af859e6b10af48838a3c5dabd1228c47a4573051e6568a122576488ad1e6b9478692c485ab65da24ada455f110b1798750e2bb4b828e5af31e71110b3492d3d51225b335cc151e20a88ab57e8b))
(k 7 11 0x1eb05444969421732d25ef5828bb4be2297162508f582894848ca562ad88afc279012f824d5ab115b115f8508e20ea48ac50a971fa8884bde6852b4ab8a1a7bf4bea70e2136f32450a24c88a2d5abf26a9088513935a272d488a124c7d23438889ca51942cb4ada285390b290959dcceb17eabd0317))))))
(br 88
(br 127
(br 86
(k 5 8 0x1174852eb31013d9213ed0b32d464047dc94cb51485cfd661f556c7)
(k 7 13 0x14665aa44b95e3ed4665be44853f5485caae2f2d06b12aab8b8a12bccb7cbf432eaab0a222cc555f7174283ee8f17928cb1293b9969aaa62bc859faa4494ee21d0a49596b39e8772bccb24ab32aa4a4d64dc5dfa910c79289b10ea39a84263e65acd1a0ee908928fa779faa44fe4ab32823ea1292b1e5b0124a57915127251f72d6392915246c94438937d84aa1d56182874dcb62ef3))
(br 121
(br 132
(k 7 11 0x22e2b53d8193d7c84590f591964990e4f86a9c2854e4592b49886a4d96c714f6392d254539370345c3ea7af914e49893398a7529370d9b9171170d196f9439fc3592b399372969ed8c7c8950ba5691656734992f45c868bb374d892c34f943afc19d263f87f2ae8e0ff2b2a49ebe4a5a5691c350eaf)
(k 7 9 0x1f286a1d1718e45d024652a24b11549257c9f421d4d9594d10ba3cf5f22061aa721a27b0328af94354e29c931163f17c7d91653d3d8e31cf94344a8a7495f229e1b4557ae42953d08b2fbe50353814b2d2ae7e5f638535532b40c53946f90931f70b968fb494a7a6b1d5f27))
(br 133
(br 87
(k 7 11 0xa92727ebe42a4c70c7809bcbe2a44e5013db1c31d0a5190d25e89b1d966f3ad04639f22523a90e6b1f286a4d0a21a911f28765849b1d46a7051c9cea27a31e5a10f595361b2748bec0a73a9226f2ac2f9f293428559266b1dd4717)
(k 7 11 0x1164aa5ca731d2b12637ab44b98e53886a9c56445ce61a8731cbe1f645cb486c457e47c4a8a980cb4de910ea8b86f45d2e214299972f439114fd1f5386394e7514e434c72f90537a441be5b0193853891404ee59d5c53c7ccba7ae45398e31c4b62e215119fa1cbe4fcf93f445d2e08d9fa158f2d32cde06f565172d1f243c457f13))
(br 124
(k 7 10 0x25f1312546a7b0928e978fd8babc1fb178992f25e8b9970d8483e9f684cbd2345d5e25c7e8de1fa8532d0ea7142bf0f68b8cb2127b9e925196a745dfaafa39d429d26444cb4382e50e8514f030a789a12cb3783993643c244287d4bd97133f8935f87f28e18d4553a12cb094a8e87928678b8872ac6389bf55f2b)
(k 6 10 0x1dcb331c4a921639671f18eaf18ecb12612156a4d162fc49972c72bcf665865a1c6f0cb53abe461466f14663abd57271560a765a1cab958959165590f112be2f13)))))
(br 85
(br 124
(br 121
(k 6 10 0x414cb40cc705c87965a074f5398e6f103528869c42154e65a1e127f08d4354a494939c48784887254439b4a35ca3c92a7a2047f4392a51892c9e0aaf)
(br 93
(k 6 9 0x53a94b90a71c54a4157222684c450e7f21206d88c4c85a54875ca3c45c3590f3388bfc7fa12275a28b891a7295b45faaf)
(k 7 11 0x8f1bc1f67a45dfb1303fc6d1786c244f6124f6461f54f3461642e2eaf22640d4a11365a067d3f4de1faa511b0944cfe42d1e46c68c2c7ec5d5e671092e50a81884a26a765810f3d8487ea7acb89d7cfe088cf61289d7c7e99d1e3f49ea2e7f0e28ba4c3449ec26ee2046b37d6c8b8fd68c2d5f2b)))
(br 130
(br 127
(k 7 10 0x1e64b4b6cce82a924a0fa6999899a1c9da0967350a99291a2ecada0c8412a46bce521a49aa82a69f4504faf354b1c3b95e5485d5c8b9348b946c5c4d53f578449534d3f4ada0824c36a3d534d3f4d24a56547c80bd51ad1)
(br 87
(k 6 10 0x153519fa952a449d133c87d54b1c86880c855263d3c10e90ae52a63893d4d532528e8088d89c5c4a46723e5680976d1)
(br 122
(k 6 9 0x8f166638a9aa4c7998639a42b58e792e54f1f10154817e028b0a745ab64229c8b14ead8698f4f03ca360225ca78f846d1cfe4acbb07946c051ed1)
(k 7 13 0x31c79a3c2367e47a4c23c4693a7e8bea734a5254c7c3ce7e8b8a91e68b9a65a31d9613a9495301102ad152f38fa6c1a254a3d2623e22252ad3ce3f272561bc7f6393f31c3fc5e2265c4c075969bc7f9f8a0a2e97166a78f879aa447d2a54cad354351e28e691e71f15259b2e9eb9))))
(br 121
(k 7 11 0xff12a51cb4ad4f4217175055e09da0cd5fe8110d4795e938af21e1221d3f45cc77fc444386d4783ed155e252c7345fe2630d262819b48b21643a82955c88f28eaf1034795e7121a68a1e128d0a396a1a1467bcb43fc34e229d3a1165f29cf71166898ea3a68ac8af549a33f1ef030e281a2257b1cf62bc8f21c639a2a30c74e4b9a6a234b0fe47bdd1a29c2558e5f15249ca368a3c8babe16a5)
(k 7 11 0x2e52909ed050b9aa7ea912a7e91b172527eb442a4d1a684ce6b2d2264cc7b90d350244d2123f1723e485ead146c0489a428b8a091b130f53aa222254a4cd1b216388d295a2ad15e2bc9fa3d5215f412362e4a447a35a2bb))))
(br 121
(br 124
(k 6 10 0x4c48195e88d1493a62b6881d3c81cc54792a0a0f753c0d112be8a8d2068895e8289340caf92a7499a4a2feae5649aa73092b2b2cc54288848d2f3892b45ca785d155f0d)
(br 133
(k 6 8 0x23c47e2e415a24451f86a9c17e5a3452645cd150afc4588f2fe225086f1a28f096bf49b1c8b84943451c5d2a548a707353d158eaf)
(br 70
(k 6 9 0x142a728aaf09553894a555f171459c97229c8f2bc8784c345790d52c358de31bdd4f0310953b44578b9458849727b4788b53893ce47fca47b95b97c24d6c7)
(br 61
(k 6 9 0x8f12534afcaf11e5f92557cfc57854c96222b72d25b371254995f4d9ab1c5352d4fd7ed111e4257e24d8e18f0957c34254f7478d63dd3703)
(br 52
(k 7 12 0x4ad0515e28d7e22d1e2bc4a62ebf0d645b1ec623c47946c718e54a564dafe6e2a42fd26d10a31feb27d38cb4409a224c9b23ca322d52152af40c8188b6395268ddcfa116c7116a9344ba23c8b8ff92afc95a2e81a9cdb4d0bf14f350db258188f54a7428d1e10935a4c24d728b6392529b334257e29aacc0d6511e45ae5095392529d093ed5f0d)
(k 7 12 0xa7459092e53703081344c735936458a7272849fc964350ea109521d76af152689370d12ea734d1729d9a9455345c9f75986a4c1fe934b6324b612a890949e722b72d9484594231e4e57cb45691f9cc36b22b695b1cd107f6888b24e6b63a841ac8b53a4f032be9a45))))))
(br 127
(br 93
(k 6 9 0xb90fb4d47dcfd0e424fb57aa4243253d87b4d57e26a88c944fe22849c50eb3088972630b94aa4e822551b1724a4953a18c4bc5c932bdfaf9)
(k 7 12 0x17ea9232548dad112a1f6579466b22e7dafd532d1194a8932bdf2fd02be4ab30dac714758e5224e32d11ea49aa69a2549aa7e1ae2e2bca32fdf6a90f68583dafc9528df6c70909c4957da4ab3969172cdfa91040837a2642af598b32fc31a8ca686f94c2c1e4de495f68ca122bd126b1664249a4955e7b14240a6d8e28482a4c94abda2ad))
(k 7 12 0x42c9490e08f2bcc69321ca3c5e4a82a34a2a062e5262168bd155e28495a16af9cbf442d5e21642d268f9595b0972b06b8bc2c53a728195f137e9d4538fe5155e29c872fcaf4e88ba845fa4c45e8aaf86822f455fa849314e8babdfabb)))))))
(br 104
(br 130
(br 82
(br 86
(k 6 10 0x25cc72dcb329c6188f1fe168504985abc85895abc8f61a4c5992629d0b57a64538479861625c859fc8f0c655a9e3e25c86a3ea706185a3d26b9)
(br 121
(k 6 8 0x31cbf17e2246b61bdc2e51a86861cb5ee25b2949e1685060a36522fcb97ba1a25b2785a4c3491a2e4f627eb72e6171f)
(k 7 11 0xf685afc3eae44d4859983d56ef7a587ad347acb430e9a49e1b5585a0c359663dc3a9130ba6847d272908f8590b8f90b5f90b61855c7d0b59a265a564f986a442fe162cd0a09185afd2642d5e23c0fe4699d7223ca76098f1f2bd5643447ca45789396c544993f4354e1233f478932157e58c48cfc96875184fb5757c2d872b)))
(br 97
(k 7 11 0x1012ec56d7624695abe0299086a9e5642c2629995a9dfa8521642c8690d4988f435eaa7958b705d1bd525bbdc4ad0aa77992d0d65194e6f3fc99a5651a3e0229d2f3fc3b9264adea8f5da347b976051548a72ecf28d17648e168fa485ca3c3796ef72465b8ea4acaba7f0b37a9d0a13cff10a5f05f4290b4ae5e46d2b37a9c8d929264b9958429733f85a3d260f28f244a9a5654d529325663a655ead)
(br 91
(br 86
(k 7 10 0x404bb2969302fa368b1f17642d0a2ec85c9e3e1298597c1de3eff49a44122479ee024993f52d1312fa5d157624f5924616af2928a93348d1b4b60225ecb7b9410fe0f23f97d1aab04997c77ad9ec1fd8ecb8f8af47d4d4b431cea3fd054914e23c5f498990ee5d3fcc616b9)
(k 7 12 0x10124e98c2c42d222922a67f0b80cb50d1315c898c2d22fd0a08c71fe17012edea236526170128a3faed5e217015c88111f448fe5d975222168321642e3e911fe57aedfa951764cd3f8091f196bb27e99a8b017f931434b347d2210b44cfe24d1f488eb4712665a3ef30b365a3e24c899fe5b015c87f1ee8593147cb3a3a44535524c8fe48aec59a3e51896c4d1b3fc05ea8d))
(k 7 13 0xcb56bfc47ccb23f4556ae431cea2bc8f5d8bb4c8bb09363885c055e23caf5dcb442d5e5c843bfc85a565050ba3abd76fd4a832cff132021174997c19cbea78f8bb25a8fc0453d1cfe42cbb0ce3fc047e8ff1f24d1eb90a731e3e0a74cd1cfe2e4bb47bd48f8c147de63d4cb536021ea6b21c8f5dbfd1a197130c72cd221f4ee49996ff23e08a46a4c3bc2d1e09197d1a24ceb1f53ae55aab))))
(br 124
(k 7 10 0x21616518f35f8f317c6f2fdeec3146978bf15e87272558bf2bd0e9117e751595b972618a14b57ef385848a1c619d4958bf49965508c396bcdeea516e0d71310e5391e9d61844d5548a1445d22951fe2452a3aaac2fe6a44d0ac38582dd253fc4cff15e15f1361a7442d5e2bc8f7f865bfcaf5ba5576fd)
(br 121
(k 7 11 0x7bb0c8f90147dfe2ed8640490c7d720a17bb0e528d0cb7f84051f0332d1f5c92f3dd8699023c619ae07092e5ee30e52a51422dd354243de064b66ac34681ae5e1ad7ea729eacc7c6188b5c81ed7e5ca4c9596e5f98703a6835b04bf30e6af723e15153e3365988a71fc53b1c1a52653afc34942c3126b9acc2d4b0d)
(br 127
(br 126
(k 6 10 0x216c7272bb4aaac5d8bb5b84a9eb0b2ec216679c88f5dcd5568d2165d90b5791542c4952146aedea2ec419765cc545d85b97e5ca0cbb8abd69a2750b242bb0d69297211ebb4aaae6a99)
(br 122
(k 7 10 0x1215da02404bb9a93951c44d67010b7908b389aee528d0cb2427b949414c91a2fc949b42bcbf4cc85862e4266423ee52832454a9d085a8454b0cab3a90b2265fb0d010832ee2a44e027d4c8262915b9570b0b74a626bb0b72ce27014684890631d13122bf94c2c5f9722fc7f41c554b4d)
(k 7 12 0x12f2acc320244e528d1764863e4860244e52992942bd762846d13321618af212752ac44ceac315e2dd9630caf32e52186af32e9a995687d8a4bed7e24d734d11356c5f9734b0c32fcafaac2cfba686197e930f6af4ea0c5792954c90becb93f92149ab54b15)))
(br 97
(br 133
(br 122
(k 7 9 0x4e4c11569d08f1fa874e8b925ea731ca39aa343698e5584be574d08f2fe662732f63c34eaa50ab9472d0af2fd0afda08fd4c480cb515a693328c5f982fd9aa64266835292b256a5368f74bc9cb1c80a8d1a1326d28d3b29)
(k 7 10 0x1468112657a64a685fccc57c850625ec723c90abc2bd3242afe56a50ea2bd3231c499bc8f24251abd4aad146147354682fe2e9314e4797ea10d66397e5194d908832ac9098e75acabd4b0d0acabd3a0a72e69e11eab29eb335468484eb5527298a14a6c545ca0229c5ca028f60cd532fd))
(k 6 10 0x1024cc544e9151065397e1f4fb26a6b57a75321339aaed0146bf44bd266384be53254550d538750d69957ab449a1a0d72f0af7dc841728541afe2aa5))
(k 7 11 0x578aaa247f96a0c5c81fe52a118eaf52ab420cac9d4579223ace457ab54b0d01ad5f134cbf41fd1225a80a44c75c92d25a4b6268abf42465a1dc8aa0c4be2a7525b0142d3532057a2546454ff4d139869d42265a2730d1132da6a454a0bf59d3f48a028523649d06246c65d9b44fd322652a5549fa0d4b2d035a0cc728ca6a46725d8a380a3652f5))))))
(br 92
(br 130
(br 89
(br 103
(k 7 12 0x91a362ae3e7ca4491a2c52ca7c2d1b9ca0218f7995a9c0ce28f2d3fd628523e96add2a2dd3a19c5dc2c22cceb15289596e4ad0b492971f10b52cde5bcb51b1717651c48d4d271234f8d8951eb471eb391eabb12146c06964f446bd65725)
(k 7 11 0x216832ec21e5a8f92310f172464b5118bc4c1eccba3d3cfe2143fa8e4fe172d0fd95c7ccb378a3976870cb809bdfeb111e23d221bcff5885291b213f49153822cb28d294feab0b129c7fa5847d2d5894e05937a345d3fd1e1629c236b13fd1c2164a93a46f713a3d4ff0b08d53c7d222349d217170b5cb4398c7378baf585cfe02b7))
(br 134
(br 103
(br 121
(k 5 9 0x12b48422d2b5392b61d14a4aae1d449a3e889e449a228b2163d9364591163a168a21442c7e9f33)
(k 7 12 0x12642d5d1115644516f508b9394f8bc2c3bc6c2953613b1114af54589523c3d46945a9616832662167acd51709d0ee85ab9337ad4d599c8abaa7339e8529247f31c2a48b31e4e1fc61a66c77a9d69a1168d14e4d96285162952945791e23e85c5d0a75a2cacab92b07746c5e8a29a930c1498c11653e4ba8d3bd143087b45bd666bb))
(br 97
(k 7 12 0x7724c91a3695a9c5b8c722d4a1dd5a1dc5f2fd0a15a10e9b42d2511061568a9256853abd54e1e695aa449a2d3b330bf4598e2fca716251a2c5888f3ab1d0a22c47b1d264b56523cad3b8ad27f2b0eac77ac2c17cbf569564bd360f59fce4638eead8588527f1179bdc444f5538c1438a79791ebb)
(br 91
(k 6 9 0x29c65ccc49c3bd3cde1dd4f0b14e22dee45e3e15f4b49c23cee165174f8586597c1de9b2753e67711ee2b71132e6615e7ad2c5791b7ad3c3d69f5b0eb5985ce492a4632d4553e6653e3ef3)
(br 88
(k 7 11 0x4ac95c2c3b95e2bcc72f8df1f12347d2b42891a562ac9326e3e5f56a9c3b92b3ccd24bcc623e5fddc45cbcbe44495a150e0be43a1491ab4df3308747c348419bc932fc2d0a1265f47c378932fc2d5b170cb9593342e72216c72fc49956a756c9c9190b146429bc42a16a59c8a731c85a467756857c8de74f)
(k 7 11 0x3dd0b2ec889117b8938583794f458fbcc9e9ee15e3b91675858428b22bceb0b0fe5384a97d2223ca73ac7e5645c8fa9cf729e14f479d4b22e88b1dcbf0b568242929bdef3f53c3794e2a477a7c7de621c53c7c8f24a8babd76ab)))))
(br 99
(br 86
(k 6 8 0x10b29c85a94808cb7b85251e751164c9fe16b729223cf714947c2cea21442cc485a3d4ec308b3b899a2d9648cff214cb3e845d6f4519685d0485d263eb1)
(br 62
(k 7 10 0xa71ee85a2a9379a9422dee21455d0b0b53880c2c52cad26c31864987fcb49345849ccc80c7cf6091429466f0af47e8a7b1f293a4e161e69528c939fe9365ac4498962bcf62c5162bca714e52a2e16cf)
(k 7 10 0x216a511667986217010f647e167508b2691ecf23eb14a8f742c23d9e23d872b52cb45292a858b195bf44989b6787724c45926cb5883f94f0b04dc8c9af7136b2b3c79c56621870b0c367cac678f685bcd1e4ae3e8d)))
(br 124
(br 152
(k 7 10 0x10b0bf85a4c49936cf0b733c93458951068529421d069385997471335392d1568511e9332e162adee11e9d05d8ba159f2b10a4cc90bdd0b26690b3d263dd96f31862759e0ba9d19e8d3b83f97e991e699c951749996bb)
(k 7 12 0xcf0b1969fa9509325d625d865ac4ab3f8ab26d9e8d0ee30cb7136cf42895c9d269d12607f6594e5f87b32d5eb133e8e1dc55837d5d4e8514e5fa4ccb15624ccba38ab85abc4b53d42b3e562fccf247490a34f4b0c8616af0f72c68acb799f491a165252d8d90b899135d90b0af85aac4eb0c2a4851fd1a4eb3e5613da2c8c928931269d9ec9de68f))
(br 84
(br 103
(k 6 10 0x750859bd1730e5a4967a5d101348ea3ccbb529f42ecee2923dabcfa2acbb52414d7695cb6622ac930ab2ecfa7729e3e2ec2154d99a4b2b47a344c5254447b9d656799494c5765251f1e65dcc6429d)
(k 7 12 0x9d12622d254ebccbb06f799221748d49880bfc29b4780a161f63eaf3a80ba29a34faaf1332672546a3d76ab2028f898a2e165394108d45bdd1f42ca7488932152d4451f998859d485a74499973147e424550147c968ad98a3f0b8badc2ed1a2ec93568872dc6f1ea5f2fc404bb4adeb214e84ad26539768d0855390b4ad26ad126404f32ecd21a6429d9889d2ec569dc4e94e850874e94e5dc44fac3))
(br 74
(br 139
(k 6 10 0x27467a145696e7fa4c10abf25685976af588ff22a85a02af5585588b58a159e7d1560569233f51e5b0b5b885cb45ba759f31202126678cfa5a0d764849d4d9632765624cab33c808ea41ade171f)
(br 144
(k 7 9 0x9919ef505b9fd5a4ca4c5b8bf1fe7f58b2c99892916cf3487faec7f1e6bf196b74ccc4528ff202af55893126bf0ff5fb2c65932af589f45b68224cab1566f2dc6796efd998ab0d2cf282b712d2b49d2edfeb19285dafc559e6af2dd331f)
(k 6 9 0x2be162bd0e9907f498bf65842996bf0de26526af3e8a2d063eb1216438932ed0b57846a82873d4a0c2d1e123418faac7aa723d51f6083eac50a24c7d23c47bd64acf)))
(br 144
(k 7 12 0x2dc49a5c499fa96b3c2c4c32dcf54b83badd9e9d17e17eb12f8ab24cb14bab42751a05f33cbf34a748d2b526274a51268d0f733d4a33d3a699682751ab765cc44392da79fe25cbf6187f196ff29e2b622a702c8c29356afd6214e9312e3f94e7fc454a7d)
(k 7 10 0x16e274ad5889d679645893a67895c553333cfb1111533cb1468b74e8b721699ac55a1feab0bf998bf85b0c53849ab57eb109d388fd42b3cfa42c13642b3d1b330858595a8910a24d0b56c544894699a766349))))))))
(br 122
(br 136
(k 7 13 0x2ecad2a4b315ac712145aac23446a45661324594e7da349d9088d638a73ee1a14e7dc34459f72108b7bb1d5ab71474e81b656a528e9d5992b6383aa9c97a56fb86b3c2765e7f97e6782ed1aa109d43bed521ee99ab44cd0f2b27ebb10a36b3e1a4ac23d4ead33d8ec3)
(br 127
(k 7 9 0x52accc7122809564c94a04dc7d5aa5638ab0c78f8bb59a945d9157da3e59a6643411762ed161bc8b23e90bed9e484c7618a13ec3f4bb3ed9e9510b3ed9eb34c8c728e7523e7da16830fb2a47da2cb390aed4b35)
(k 7 9 0x7925495976551165db0c1dc8781921599012ec5d9537e91495cbd2a991862548b2ce8e19cc3958b330d76a5122808ad868ad15a75638369fb0d1134bceac761880954c36787e9228093567acd321662b58e95cb4638c72a4638f767d665715177350ea22d5a31c4598e752ad8622cc367c354b0b)))
(br 126
(br 124
(br 93
(k 7 10 0x12345c539213fd314ccd451d3d678cf1434758c9446d9e21d8611ec325e17e8fa3b3e4a9d10e2fc50abd322bc8724e2e23d5610397a374f4943b90d49ccc59a1b1767a544bd472ce062fd0d4991725ea72fd42a5)
(k 7 12 0x30ca71873308561a630b0b392a62cf045a1cc3265178590b22d4e24acb07b18d5e7d5887712681a2c47c6d9e0af50ac4cf085285622145f92b3167a2c92b2c2549990a2f0b41d1c2268511342b0ca55388525442b0c8ba961645c0c64990eafa3c9430d0b0d0579974792c4d632b))
(br 127
(k 6 8 0x1212cd0624ca145cb35da94508cf6392559ac42ad9e4956222f4b42d062643ea3e59ac52224ca132c3e9431714a589322c28d246b0ac62e951325294f58acd7735)
(br 133
(k 7 11 0xc705da798614f8f95f1730e0229e619dcaf5db3c33d6663a4215e63c0463b0e6a9929a8b9866795a5da949698e2566d598bb142a59089ca14a5868c723e8a89596c5c5292b2128a619225d82965b1756c36b243461a2e47e022ec8fce61b451861877347e1aa390d4897680d3e6ab1)
(k 7 11 0x5da948a94a1767da1aa5456b2b112b97ab23ecbba79474057f3518653cc38094f30d7618e59898a2cb343cd480a553220659aed4a2cc59a4459a1abb16622c9b8083bacd774f07781a1ac35885da034505d5d90345d3c08b4aa5f4f30e6a990c37d94730d0612a694bcc35da948a896acd0da29612064d9767dd3e6a4d5151065da94a3a025d8b3a2a543ed0648a0285acac62ecf))))
(br 134
(br 82
(br 121
(br 99
(k 6 9 0x7b4b916b1116448853a88f61c2c45bdc31837a148f398588fd16a70631cd1e0bea144516cf0f642c85cace633c95afc9693)
(br 54
(k 6 11 0x29c2fcea58c2ccf14e67d5c5897629eb15b94e4797e07e8b67a844792b5159f110accbdee0c3a8cad9f0322e53853cd49fd669f1f)
(k 7 12 0x28d2f3dc4b85f439455faec33d0e21d4f85837a4e9a23e5d85385c5cfbac8cf1f70b8885fc45f233c67a66bf61aa4b285f91e4bccca39a8a348515ac885cd55940c399466791e0ba7343a4e8a950874993f4bd7624d1185895d64b2cbd9e40c4de4b117b86792f33cbe939994d14f59266b2c44cf9091124d468b)))
(br 93
(k 5 7 0x53b0c9794e24d0e21cfe5fbe449917ac8c3888a7a8b2f44582cf)
(k 7 10 0x1171112a2668b88b3c3f94619e47dccc34585650a49916c363c2c2168f2fdf256488d343f91e42d159e31c2c50acf23c42afd872b1868b9f245c61d345891721d6645d17398584ce228b3ec4845893b59598a14b511565170b159508abd3559429331b47f55e2e1172788cad9e831263ec8b14f271627bb0e222ac6194d17e2fd662ec724e16ad)))
(br 124
(k 7 10 0xbf6183fa673567cac29c8723d86495354cd9ebb2964d5259f8b2cc666f311717e579094cd0ecb10a47aac99a4a4c5454289351582cf9584bd968745cab1263d92545d332e982cf5d847a629f917a2c2c92bdc53d6e2dc9347ccc2be565153199b3de695)
(br 136
(k 6 9 0xcf26ac314e4782f95614f1f2fde745589331632514e7b88b29cea29c2c8c68b58d156e2c4a6957251ee17d629791e5fd1586ad)
(br 88
(k 7 11 0x1dd26ad16e95976cf1769ca2a1d52b4295909fd650b2b025e9f3510e55a2f599fce4a0a9e65aed2a31c7729a5f25417c9332eb31519627f59558770ba2fa4e2e1dccba6d155b0b16e24315ac8b7049a9cb7278be8b20665b1c257599f853a2f458f9dd5a29e92a132308522d262be4622d6e16ebf2be122de9f410a495f0b47e2e4e53f18f15a7d652af3)
(k 6 11 0x22a23f71a2877a7ab44ce5e4d616c310612a8f27a4e90a3191e831d65614f4794f60a5576cf24661847a552642d152668acf521116f72164485f49a556e30d3109cd3d3167a566af3)))))
(br 138
(br 82
(br 121
(k 7 9 0x4453516251d2433df633c7d888a697cff08d33b3d43210932b6b217623d268d9aa5421e6aa689d08f4693b358f85f91f4d22e618a32fc8799a576d88aa45653585a9a12ba69f52608b2f97f4d5089722c8f11e8d2b622c7)
(k 7 13 0x1212544b5f62fe3ea9152598b3166fb07f28d21a699e8b7f859d36162847fd2c42a5a50c2c43962519594abee2e8312f2fd86534ac86797e8523e9b4912a6391e30d7e3dd9f2d8584795263b0e232b1212a5862fcb30fe52cbf99c5c3ea4a389325b6222ce9b217f9351ef2b08b2b94b4ccce254ff1709d4cc859ebb222a487dc464242d2a42cff4458ead))
(br 86
(k 6 9 0x2adfe22de7212424ac5c8598679b1c908f363863c2c90bcd2a990ff0cb47e42f34a89347e2e1e6cb63ac436a922c4ab0bf589f47fbee42196479f6b754823deeb730c7dac58f11)
(k 7 9 0x4043fd52484998bb0c4ac47982bb2666acf12a264cf5988b19eb37f8ff11641a025dd3e2eb11211d5fe30ccf0c354ccc67987215d836a42c395c448892a4448f8872fe233354861c44aca82951423fd963fccf88a2e42f3)))
(k 7 11 0x18e5fac48ba4263917202c74c91f528fb1f68b45c65b1d62ff18e2ed1f90863afc2fcaf5da3f211215da5532528a717e9511f5397f0307fa2d96c758bcc5f951588f71e62fd627d3ee4229c23d86bb25e2fc8f7992f61bde061971f0f631bec29cbf7db0d520fe7dac47d98679bdc28afb5bc7d8f11))))))
(br 122
(k 7 12 0xab2642ad8ea525640e4613661cac61c04bb1394089ca94994a98f0b9ab3c187011664aaee6aff0c7558b331c5dc356e29c4c9f40bb2fa1e669d2b420e5f0d31d862664bdf66194a832562fe66bb31d9f110368cb4eaac1b616b70874e94e56b0d521fc22cfe9d2b485add6642ccf30c42d56257013dd0b61ab58e28217e16ad2165dadc14a832ee662566942d4ecf10629576538c756b0e1b05)
(br 86
(k 7 13 0x4248b88d42d8eff18e4dc141f626436122543ed261f516bf22ea497eb31663ed0b5252e558ab3eb1dfeb107111f63a1b0b82845d0949a54c718f05435e6254bf08b58a16c77fa947e905548b141441444cbe8b11868b14450d3f60614528e2282c351e42c468ff554fb23c7fa84eb2914e7ba942954e7bc444354e1dd4642d2d22a86c4516b108d3dca7888a73dd0b42c158ec3)
(br 126
(k 6 7 0xbb67a94156cb82852a8443956cb7cc4c285f2658a51629514265be465acd76ff04058f293e542c3)
(k 7 12 0xff19e9514e4457e65aa47f9fc1e680bfcc38ba8c1fe79863d6616955081fe84c5e5a9513a444cf28e5aa90a11f5e6c75fa947c96632cb34484ae629310b528ff4dc7c3fe3eb30f34d8b17fb2d2a4b4cb16246a6c1a4b14e8b346bfcc380c144159e0cb43aecb70638fe2057e7317e9b0b75fa1d62f3848f928d8633cbb25e50bcc82a2e678cf95a16212cf5d90b1a43e66b0979afd4b0d)))))))))))
(br 125
(br 103
(br 106
(br 122
(br 136
(k 6 9 0x1432f314bb0f25090948afc9ea5f2b28e3363e95850a1ca79facc439eec70a4afc9b4892f4a519166794e93f4ac4bd3f190c7959227bca542bd)
(br 142
(k 6 8 0x5fccc464bb4acaca3acc489fa12ea127e667baf4508b3252a52dd594a9eec727a5992a2cc5b8b363a54bf8f8bd2fcb74adee12ab72fe5f03)
(k 7 11 0x27297106b717e31d662fc48a556f2914a639665e86098b2b40cbd97c24272fd5982ce72956387ea7eb314a1ef3950922c71422cc25cf731e56a1b596ebd94c2c1662857a2858f4ba38b5af6562949d2f4a396e955d8b32f4c717a5994e63cfe162ec9aa7ebd31dfe0bf369fa9f10e5b93312afd4faf65f19)))
(br 98
(br 127
(k 6 8 0xbf2c43b92e43aa45296625cc758a0c928bd31e228b8bd45e36911664953558c04232879a89b5e98ef3)
(br 132
(k 7 11 0x12b0f72c66f2512681a6f1b47c2a52681cbc42d114d5624951b0f949a072f25f1fae9f48198e539668d182448bf8198e10614a44a0cda9f13e5287748b1d625989712244b1c26a6e8710f2f24a26bdd532d12d4d52220241a1c4bd0e4d4fa9f26c4d90646e6a915889591f46cee4dd244391b3b8f34dcdd52bd)
(k 7 10 0x1472fc874f85897e9f8b94c47d174a9475f85fc95ee672068b84192b179c891516572f22a21e3263bcc4ac9fa29224448ca232f45cf953883444a112f031177ba7d4a079a288dca51148a857a4dc5262a9692dac9b488a4a96a444450b43919495294450b9e821d3f1197d1552c3)))
(br 80
(br 102
(k 7 9 0xa5063a79eebf07f2c8c3338b12060248c5c2451d4057f0313745e722027b1128508ba0602792228fa2e67a281373980c5c9cc74feb30a4a46368b897d262226a7fd3cf78e91d809011068097499d3e32bd)
(br 97
(k 7 11 0x12f27a8508321d7a9d11d9791d9eaa43392b97a064452f17e3c87997c5d3e2fdf24bc24a5c9592f4ad1d9e92b8c9e57a21c29e8e95a3b3d12595a3b2f54d148e92f8b93d88846cee2cafe0621651e368bafdf223af705d88a373d549172364a62e88d248ea370123a27e221de373d22e4f6228ea02f75ea4423e328e89bcb488af50e4450b13717475eec7)
(br 127
(k 7 13 0x254203454a88da2f4b4f5f2b7010b3f1fd1b80a1e7ab308726e9646c8fa3b454ce7abd1254d50696a3a27e8323a7f5991b4fc4bccd7ab122e8d88bc748bc068a1e74999afc4a93d7c896a3b4f0bb3d5e9491171722e49636f95fa444b632232f326c46506b7a5935494465e72d26a9cc7562c7)
(k 7 11 0xf312e63c6446d7b011ee245015fc5c3cc9f8a858a7c951473facc5889b7bb1e4a5352d13e79b1e324b4bf17e9f12a2556e5fc5c5f9163facc4652a42d177bb1e62a51622c53e464b70f23fafcb14a88b28e9ba9e7f598f72329563820e9e5484acf606106f763adc4d5592de9e4d4889dc6b17d017baf48089526b013c9031eebd94afd22152598b15ecdc5497af70794c9622cd4b1708f7bb1d371d))))
(br 89
(br 102
(k 6 9 0x4768a3f9177ea540ff1746cfd4a88ba56028108bce53a4d8539f63226e02b10a29fb1f858bb23e837f88daec4ac04a7a7634902494fd5299e2e89)
(k 7 11 0x4dc80b1ca28ff1708ba54b12fe4a45cc728a63d1e320c73f63e9528e2ec7f8bafe62a512a5891b8b98e2c48ca4abf2766386731e3e47d4781a554b1d23a5ea021b4c7294a92f492a033743821d324954b475f84493751cfb2518e26e6e13e7da3c05630916231d2a14ab128a63a55062368717f175d81fe769ba7eb128a63a648f90a5ea5602ff))
(br 95
(br 74
(k 6 9 0x14f1917b1712d8c91798a943e6368592f09d9b5f3478c81fd76a512280ade2ecd11b7c94526292a462eff16e2666a097473de5619a52922b74bd1b8b8b11eea523e9ea5e9dade071d)
(br 128
(k 5 7 0xb12648e8918ba7c0b748c7563030fd4c843a7c849fe971169b588b12069f11728f1d4f9c522bd)
(k 7 10 0x3e4bd22e8fa9c8da2246c27636f9052d25764f89f48c5e62890815288ba74a52f84fc451f5385885db353a27d4b4926284a9d124451d0a5a49031712b4754b031324ebe44f93abd38c64589322dd221229d2c48b9eea5818b10369f5622c523090c38b8819f66a9913a61a621f4979b612894f853a647fa75f325)))
(k 6 10 0x294f91f222e9b1371d4ab048eb1c53512808c73e84893639a54c7233118eac4232a9978a943b0c465392dc449865c46960963494462e45d19445f2cd))))))
(br 98
(br 121
(br 99
(k 5 10 0x8b22a888246b25892a7785abca7a4a29f152b30d4465629e32b9092a5b3758c248aa32ff)
(br 83
(k 5 7 0x86cbc889119b90d9788593e46cd63f450859a93d1119ecdc92a7b2f7c8b29594d4a5a4cbe1b09)
(br 155
(k 6 10 0x17aa51120f67cc24eea90a2c4552c32122f4f98d896ac4bd27a66be62225e58c24ac96297ae4445f25283fc4562cd0a94399a97a8a2c4fec386a6c868889758622252a1c88ac6129f)
(k 7 13 0x24b0d19b1128a7e99b1f23eff1f286892c243e6667ec647ec36ce30d1b1454cdf31529a4b6b30d152a299a5cc444ec99c961a2bc5297254a667ecee2a2e49292b5ca145794a549c623679f9fe8714a7c8a51dd7a1ac871dd5213a4465aa96181872b2233f548a17ca1d7f47))))
(br 96
(k 7 12 0x4e52b1fa27d0b2fccd96c5c639fe22c31e569c99c3c9ee831ee5fa7e2f4d029a7c465fa838b89f20e5e8485393717669feb118e7f881a0d4b2914a40c53b1c5f9729eaa4ea13d66c0c1366952c34c7418cd18f0b0ff2f0a725c9b8489766ac65626e41ac4f7102bf1474de5b091ee5fbd53f1117e9e888ac66e1cc9b979fe4bd7226c4450620d2eb103ac4484a4e5e8da9d9af9)
(br 126
(br 136
(k 7 12 0x21c4097b2f26640d0d136bd97ae444855506819792f5292f5c937294b913f2f438b926e25d727b58cec27c3da467ea38832442fd229f0bd48d165ec326617a7b9ba3e13e3dc7c3dcde4227c5652e539930d12264af65ef504dd2f86a2eb19c90322e19d1759ce522cd)
(k 7 10 0x2428fd6440af447c679ca944e63e97a42c92724e52f33847ca7390954f94f9c99eb24e49687713e4a94e73595884894b1924297ae455501578692c52f5c92d4bd87595e8670891074f26c5397abc9096224c9b97ae593170b331cce45c4be2f394045997ac957858d3c5394a58c0c2c68e29e9180af58621652ce4598af29c33a960651d7a9117a81b25eb29))
(br 136
(br 61
(br 163
(k 6 12 0x2a45fcb47c8f940d6259881a45533d1523994943881cf522bd0bf5489159bfc2456254b0c25e9f27494a7ea15ebd45e8bd2a4c72cd0e25d62b903b906b17c966cd)
(k 7 11 0xa4a7c244e2419733f0b93d5399783d53f354863e1728328a7aa7c4f97a66a467e97054923211feb19fa3ec70cd3d67e3265ef71095881dd5ef9172bd2cc4bb1d061eea91624e59a7bacc484f72c65ac71eebd488c74842f64243d14968f99e9354f57b092424257af54f8b90eeaf2cc4f936b106b3b848cf49fd150d4daa59337))
(br 151
(k 6 12 0xbd48cf50d21acd1024890d5c99b3b25a1b5331525ea444db267b0921a6697a1ee53a7e1615e53be4bd136752448697a9f9b891152578715e94e9f438bd64d14424893266a28aacce61af5)
(k 7 11 0x58c5c6393e2fe2f4725a928cd53cfc27dee09f3f9233d5899b3709bc24af30d625f845d37589fc6966cac9f8b127e2e1fcc7958c9136549d45c92d4952b618f72fdea20c7566cfefe530f79da668ba3e2fccd9599c3b94e8b8a7a3a6e488916689aaf4cd26e10e9f30e8f3d848b127a2c6aa91325ff1b)))
(k 6 9 0x32426d9286be4949f24344897b2914e9a92b86be6b2c304bac522435f2cd1668197a2730d4dd477cc24548598b1aacd4aaca5224b496ca6024f592ff)))))
(br 102
(br 89
(br 126
(k 6 8 0x5bc7c46d0e294b1538b18f891236c99bc445b8b94066f1d1355d84aae63a224a524a42a6d92232612c48948925136852560317)
(k 7 10 0x3491f64c744d451e6af92071d4884d5fe7ca3a40cf945cce9142c6c29cf74885914ac9298a1294ce2463614eb92449d21a8ca951e27e8d8929ea914ed1c3289fa850d42891122c992cdcf7110f942962494f54691907f42ae43fc953a08b9fd93252168b8698e9f3394a88910b44a0c254f31d5291b2430b0852c69a92c5c8ba36f9172329312073d8d88ca56724ecafa770392c748ca4a7ac4522b7))
(br 83
(br 124
(k 6 8 0x49c0c40e3a40e5ec126e8b91940e5eb7051e06992166a214305273386c6ca2842cd4b29193ad15721d495a161b11)
(k 7 9 0x12125f0d1214a83bc6cb70c922ecb2f868fd1fa8dd1cb293d868c92fc4ccf4e72f81c741eb2f5b892cfc5169292a7b2f818b70b15b9dcaca723048f64cfc4e51d28ac945cbe1b1112f399354484291d609331b21ab73b86490a33bf44e4ce3688ecbdfac12dd16272fd0af4ccd41d499609635bc743b91260b252b17))
(br 92
(br 94
(br 126
(k 6 9 0x262bf464f511d359263d51a1ad324052aaf11d4052e44480c766e193514062e9b13510a834b936b1)
(k 7 11 0x90a328bd549acac2326749c744d9eac90851334853a658ea2e2454721ac910a1d4a64c87b20c9757c765eb7031a45477fa2e8684991e752540969799a163a17e4da144de3a8f9ac6c16285126479174d9d66a474c91d68a2570b13a39992546572f7ac44889094442fd2f0b9a91f09b4ba573726eb78e9210bb2f2dc1d4854dcde1af3))
(br 74
(k 7 10 0xf30878589b4bd0b8ba64233395b9822bc9b4691b3ccfd22e299214eadcd24ac7b96f031255d9faaac5d331d10a47892c5d03434f55b84cc5d36c911916f1d4c90d4758215e99126c126648a163628a99c35e6f9)
(k 7 13 0x5b91e9914f4284752b96a1447a3679cd53a22e852648b91788a6cdaf91257b873276f7888f3445371ea7e91d4d5e63d6229726e324992c65eb79089d2147516eb113a4db245b8b14b89d2c442a1e7e2148f7b83aa6e6f118689badc4d4934c91d4356f2f21af30859a937b29474dce65153f0754dcde1b117c89a839a9e4dcd44dd565e2fc9b92a649289b4468ac1162fd12f4e4eaa2844a64b192ade2e8b)))
(br 80
(br 94
(k 6 10 0x4acbb0c326e6a52c749a9098e8bb475331b12e4b5fe5162e236952963ac113d23e6a5293326b2f47d371514b8cf2b434f77ac4490a3a25e1a528772ce672d284906a4a6e4aa5e6af3)
(k 7 10 0x40d1711d5f9175da5440e3a4748e8ce22d77174cc94132958e8998bc6c8b892c5d4a264928994ac5c294db0314b0d8eb042c45797e2fd32959091d09bd650ab126e2c50ea586bcc5d9494962e17e4bd76f7818b11ee9bc7458a0c439253b8acac66ef316252a5e4bdee8baee1b11))
(k 6 9 0x2f48e8f58884abccc17c8f5495323cd110958cc744be3a79be43d4e2123174864a09a2424b49c752a995b8710f386a04474e2bd0f334a5e858758ea554abf)))))
(br 94
(br 92
(br 126
(br 139
(k 7 11 0x97a0c97961299558c8b14bd373b193452c28c92f4d91b19c8ccbce71d0d6418809924194d2f2f85894d1b3781fa0c4d4b9d64a58e93b4d602534b8378d68b11590a5e835b89726422cd6a525e9aa54cf4f)
(br 151
(k 6 9 0x13b112dc1ea7388a44275eb4729e4d9eac91318d8bf90a1a29632f30ce09d3d66a52d3ca98bf3d606734b87aa336553d6f1d)
(k 7 10 0x91274c3276a3922b10bf90a6e31c9723c5f88390ade3f0b23614c9b2fe42638bf4651ba3817f0ba288f26e76972de3e46c404a64dc866ef32a6254b1638952fd6e23c2751e53d6e952c45ba6abfa389d101aca542c33529936b11014d8996387b14d2e14c4bd3cf55bc866f1d)))
(br 121
(k 7 12 0x12127f1f4bc23439c2e3e4265f6711a6184ec665e1ec4bb0d7f47222595012029b90cdc8c93746642c717e8fa5e267215b94b4847c965406428b4ae6e11158a433763c745f859c8326e66b123e4cd2ba38318f7330da39d167ebf13b8f85fa667f214b9214ec3c92a23c935fccd6e4fc17c8ca5e6625e56b123253e569563c542fe661365d909459796e515219b8359114191f2b09795cdd8f0d)
(br 136
(br 122
(k 6 7 0x99bdcbf12195b0c4de424dd6e2fc9bbdd1f1d23e5666e9993747e427b122a88a126caf244ea4748eccd2128e7ba453b2f)
(k 7 12 0x233474ac4e8831ec855886394c7b18e8f2423698e2fc9b4891c2fe8e733ad5424337aa881cbc90cdc8e4ed1f12f2f16290cdce6465ef1d0c7554ea4284d9d68b0d13223a959372f2fd0a0e69917e8f1ed3a1372f2fc639365f9ec26e5e5fa3cea13341a5c910919faaa990c78e8c72fe8e7b58cd4484f79b890cdcc91621ee43554d9555fa5715))
(br 141
(k 6 10 0x244752169f47434648ac8bf3392f4f95c544044291f4796a6aff25696a6a4d52290c5c238ce2426b0f6bf4b85997e670bf99922974289599c99922974782386b1ee9e65126a7afd6f1d)
(k 7 10 0x4dc8c93390bfc48a030b276484f72a686afe669bc747ba6e988f7968f74051590c5c4848ba3291aa8914acc925664c5e6a4d5ea32417e9781a2f5525681a3c4ec7330ccea58e85fa44f543547324818458f637a788cd4d0d263030a649907179d84c92a429ac7957c756f2f)))))
(br 80
(br 121
(k 7 10 0x564ff4247f96f1d1fe9529225cb78c9218e92f243372de1aa51861226711b3bb0e8e25e4ada4405524cc866e4bc3c97e4accc5f909464ba91202b3880aa4999bc852f3514a6184fd2ba6c045f8b14192b3323e30cff9fc852e48447906a55bc548e8ff9084592f155890d4651d23a8cbfd2ac7)
(br 136
(k 7 11 0x2947fcd44192b9b947515fe17745245873d095c5497a2a9ed15864bd1508f9b86d41cf61247d2f28e9bcf63a9f1375261251d2f4dd8625f194de3af709ba5f456194b0d0c78fa5e4cd2f7b84351f330c74fc7ca3cbc3398f2b3884ad0e63cfca5a7a21e574713f1f12e5b82d92287a3cbd060c761a5f2b4345663a48bdc4792b84915185214ca7e6ef5)
(br 141
(k 6 9 0x5da949110d528f945e2a9ab0c26ef98aa6b09109479222429723d764851580bfc4f55353dfe0e2c32444b92301a38998b84b136930974ccd4a59b8a52456f1d)
(k 7 9 0x474f511e7ab1c475eb3d137849010693ac748c8bf80a7b157f8ff42d174345fc754a4ddeab71196191f4661221c9b24248632c39a8b74ae1a244485332b7a8f526c7a9379ab0c2b94f3392e30c9b23deea50c326c99bd526464f526d4ac124220d4a22f4f48ade3b2f))))
(br 95
(br 128
(k 6 7 0x91048d1e3a51d1715247522b77fc6c4d8b1133214b9474753554826a7e4fcd522f302de8e918e986fd)
(k 7 13 0x236266474ff48cd5452962214a9717de67d1fa5b9e616ef3a4c3413e792641eeb64bc4bd3e7ba4a462251ca526442e92917e89da3e97a456ef522a122475fa75454799fa52d453f53316e918ea963213e25e8fa7d231110e4cd2fa3bf44e9114bd22b77a9c43391d5b848c741cd22ff8d84ba942c6928ca3a26642ff2329aa3a91798f3244a3a16f50a5a796e8b87ad3c5296273a3c75fa95))
(k 7 10 0x1378ebf49089f439fe31e3e133219b9377bc4413e2213cae4392e475ef2f1224354a1ee917a83fe026d202914844396e3fc5bc7522958d91d1fe8ecd432d144ea948e8f752c348fa7e19c87a39eef58893b4748e9631743458c045da0285833abe2e2de3a950b78fbd5fab3))))
(br 92
(br 122
(k 7 12 0x12107ed64952cca6b1d4a3f66a4bcfd64c2c5f9037b9030f752819c759ca952ac7608f74349ca77034856e030c7d374ab1c2fc4b96e958fc0d217e845a6622e430d122909fa265212452a1925bd8453a8e2dca7a5d645b9fb5136c0e5f1d23a4ddfa25ebf4e8a529c3da1c1ee4337266f711d2baaa9d53a5555952cbe1a28e87484f75991d2b2873dc648959b41a4db5d43447c74ea4ad331ef4733a958f11)
(br 126
(br 74
(k 7 11 0x2171510d485e62aa5d057d3d06b78bac48b95e4d94a10b80c5d3223e05794d06858bd3d633505bcde420b780cdd3b2324dc7d8e555191622dc9b3491949cecaaa329b83fa6429ade9eaf0ce0612c5074f464bf5bc7e2e2c4a528e4b96e264a5a79942de2e23cb78fc645bafe071d)
(br 99
(k 5 7 0x88a1c25e9e44ac41371764915485e626e3a8d09bc84b18e85323e6723d9223a88cdde6a5)
(k 7 12 0x5288953cbf4c963352762265f110a54ba322dc9725ea732853d33355fc744d92d24d114e88ecb49326f115284694a215633b14a42a5b0b16210ef3529932f10a52c461a474097a79944eafe3b2f8188eafc4c89b64a1432a9e4da343248916f153ca942956e29e833250ab18ba2c2349a4285ba2e991254562e8d22285a3aa59090e4745ba748ea940a717a7a1562b3)))
(br 134
(br 82
(k 7 11 0x25e5fc744edee1ef1d20cc997a3c3dc818bf1169bb2cbe3ac11392771741897d9497c0c4ce5e90a325fcee3ab70754291e2565bac5219ba2e4ec595374523a5daa49591d4d9b65e4ec4dd15ee256753258f1116f53845d24a10973b4b8894aca2a6690a2e6e25e909119597e972228a911858589169b2244aafeca879f88f0a6872564452144cdd8ef3)
(k 7 12 0x4d416f3b79b244ede65b8f35f93597be44bd4f2fd6e4bcbf3de4a3ce6a2fc7f1ef3342c743a8f799a423dc4dcde3b111ee7c88526f1d45e3604dcdd26f9608aacbd3b2764e69ec93e49d9392992f8c8486772f5fc756e2422be8a99d9c64a6a292ac9246d7ccfc58935565f22c446cd65e972dc2c50a5089b49cdc50959325359fb1de695))
(br 138
(k 7 11 0x11d5991d6393b17f2d8badc63a425362f250a92ce3a2144752a7f8bc6c588b79085bac4f7485664acbb2571d5492b2c295c758f110974852a1f48d4755216243ccc8cceca7cad8ef317e7b9251f27fa3b1b26a95a768fbcc29a571136864a54b312a46cb75892b4757ef93f82fe3a88aa44952a46cf32dd62f99983dc4488992b717e22e768f8979fbce429d)
(k 7 11 0x1e4b13dc444d679832cb5115bc842372d5ba561fc3fcbd1b1268fb049da3eb78ba5423cce4b89323c97a22973de564bcb746e2e2dd1190aa42dd2a2dd6226e9da9eb7909117bacc29c975f89cade3e4bcb4a8b257b85b994888678dcad19a3c0c6093751e223051133892a22f7478f74844865a9da734f117195b84ae6f114ede6c7)))))
(br 100
(k 7 10 0x1252554b1d23a8485889b97b054a57c34979018ebf44344752a58c954a14580a168ba340af9b90a9b80c749da3a86a95fab32222be5e4aa1a2bd8e31c85a3a4ab04b7036c76062dc1b52ac186cbd4e47c8fa543fd1d4ac941327d2968e28f2b439ef110a78fbf566f5)
(br 122
(k 6 9 0xa6cac9cb1e16a51ee4bd2a1ee29e5e6d25e4bd7e47d474abf60625e9ca961a08f26d4af7014cf33952a558f1d09b8a599bdc52883538a529d3f2f8687ba958f11)
(k 7 12 0x1ff330f74463a6192b0d0c78e986fd0b1928fd0db1d8c91d1e48eac61a3f44ad198fa071d4a89f31c9487f7998e951ee1e4f78b86d8184f8d618c6b47936f76391731c63a4b2b12e7ba068b98f194ac741e64da3365979ef0d50846e2e9512a3eaa488a2e9f036a853e4948ba0671549473dc3fc5d034ac74292714f88ec0d2afd22e8897614f2f7993328a958ec357ea5))))))))
(br 127
(br 94
(br 93
(br 91
(k 7 12 0x4653d389ea4ac544c9224abe420c959887546465294a78918ca565a25a44d219992198d3c89a43198a87ca567a7aa848991b47e7a133153d4959885093e46d2b1d456660ca304ea0e2f93052b1d97b440f3454b8d50f29748889a5e8b2664752197a0d4aad)
(br 75
(k 7 11 0x13344c3d542284f56093d0f32144d5a2273f47c448b8cd8fa66d50d12b45692ad523d22314a11aa952b49b23e66464569429990c6c2929fa85623459a0c691213334a8a4ccd3f90bcc4fd8652519798adcd4a54c8a4d15826288f26a991555163ac16887929b531ab3f4855b2f)
(k 7 10 0xc511336982a12cc6a982950cecb25e8999a182a12b466acc9e4f456cbc3d6228cb35139f897a7a3e52a9f33a3c26de62c5131e7211154fd314d5e6954fc5c29eb323e363d4c588897a2a4bdf2c5236b36a8274b1a3c54a3962f92cd9687)))
(br 98
(br 121
(k 5 6 0x46c4fc44979864cd1f4f89f146c718ebf96a9449a2e45d5e5353545d3e29ea308399a7d8f15)
(br 101
(k 6 9 0xa30c951d46f914751893c2d22b31274d4d22a4fa42d474384393d42b2443a4e915992f485f29f2025683eac441aa53e4a5f2c7)
(br 106
(k 7 9 0x11b548b18ca7c28e025f880a6c5693580a8d8e4643ec24a94fc544f8871e546b3088a373d2232f549450f248d2535848938819689f9aafc54d3fb59473d14951cbe3297089a3345425464bd0612fa292f9eaa53ef9)
(br 86
(k 6 10 0x31c971334853e638a14b94c2b697326426722a454c990a8c4995e4f52d4cd214f8a9424a994d90c6431927294bc6c26eaf27d4a485534fd2f2f)
(k 7 10 0x28e9fcb53713a4d92e4f94c266f94397e6710e28e9f266877c8912e45c923554bcbc4f8931268725c89a7cda27c4fa5e6627c404b9a6a5cb348c6ca39924d4c94f88484aa44b18ca7d2e7c88727c5f90e4d53ea528eb314f48a0226ab31225cd368e973e636087418876497451cfa0774b91f51d674948841d2c8fd8c5f8ef475488720c7764a7e22a3)))))
(br 88
(br 138
(k 7 11 0x1491335529946b917e27cbf3e96b18e4ba8d42d517e2e63a0ea9714699a1e021f4a12553f1b126254939f53e27ab0a32832161f68e9f14793c050e2028b20ca3a028709ad84fa9f63b2c5f9363e8c74a89f292c727aa4a5d4224caf10645b1c90a5d72f310924f19233214f890a6c0db5588ae52e0b94bc858ead)
(k 7 12 0xcb0aaae622569e646ca3a7f1159846533550830eab9aac4410a95aac6c51d0e5553e63b2df21970125484ab5832d0a9ae50a12d97d4c9ea9eaac855a4451b599551724aa64555728526e63b2df20c765c0463ab49560c741425ca652e1422b69120d7297146b38885ca5c21d222553eb38d901119aa8f29f65cd41e68dc048ca6a969198ea849ba5a9eab52e608ad40449e3b6915a4050e4fa8d66d5))
(br 73
(br 96
(k 6 11 0x809dc8ea0212a9f3cc66c0445e9697c7632a126c2553e8ebd44f92a28a99c765e0b799c759ad111e4ba524a946ad)
(br 75
(br 86
(k 6 7 0x54c54d3f35cbca309180972bf11bada323d51522279d15522ab2f216948f38ad1532474f54557321)
(k 7 14 0x5191579c644896e6a932f50853552251d5306b48d6d33012024054623b45454f55b88dafc4be228da2a514915263e8cd1cad919a9c75016a8a4c7c6aa2a4de6a9f89990d6c979359ea431979a843360240441cbd3223b2f10b4d5b84921456e3a9979b447aa4228c79c8632123353d448d544863ef32f6a995599c765eb9))
(br 82
(k 6 10 0x41a649aa128f85ca8e33470674cc7484a328e8d14fe52ad11d38843afdea508675c92128cbf56c445fa3a28e712852245d5a23e8a9c4a3a2a954fc6c19e3e4dd178e851632a4c7c50c553ef3)
(br 124
(k 6 10 0xa12546892b1535485a3288a3625b0b6586897f1b0dacb8a9ab4709f97a4288a52344b98ad544ca224c6364556e0d18acdd971d)
(br 54
(k 7 11 0x147b2c64569322fd1742c74479324057e2644ca850165cd48ea326589f19c872524c95a8eade5e23ab78dbd46595a2b65e204995fb542b53e2233d0a1a390f2f3351f3f1365687d658a313f3d4790e3d4d12b56e2b443b2d1b22ef32dd7f15)
(k 6 9 0x3448d93f2e5e6af09f9e9192b5468f15a518cb93a2ebf121688f35cadc5ca3a47442d356e2329f47501658a9465aa4648eae5e62e44d64e464b9a6b2c8cb548e9ea5cc44143278c8bf5cbce2a5f))))))
(br 78
(br 153
(k 7 10 0x9ebe4b91e69b236889aa870ae9390ebf1aa2e622554a98d110ab931c765e10a6b18c319d636132d1132428bab979a5c5360247515087a99f2d55084591e4bc74a6c54117538e8f38aafd72b70b74c9e68d92a445ea0ef1b3cda29f)
(br 144
(k 6 8 0x79c544d5157999701142689ea444cb3ce2a46c4bbce026b1554ca2265822d734b5bc2c4b86325e367988aae42fd224fbd6231f)
(br 72
(k 6 9 0x11f5991b7ca5447d7e3cda2a50a38d901799272cd960bf52b44b94ca233523a93a7e4a63646c5c91f3f88bd447c2fcd3012666212750cf5f2d5)
(br 81
(k 7 11 0x202d53d441a024fcb427e168d90127e4e2e54a28f1149ca3c6d673511b8ea3e2631d4d6031708dcc63a17e3b90e4fcb6169ebe4598b9478a52e57e3d4af9b8a4c64f52bcbf12a7aa7e4e12a5ca2c5f14f5c9ad6e3550143843a8443ae49b2fe2f15)
(k 7 9 0x4bc46e3abf1278e893c65ab0104fafcd54be4f0b10e4ec4fc9d11087a3c6cf35fc546a93e43888cdc8a9ab3113e80cb62632cd546c8fbcd7e3544c5e73517268c7423cea5744bd463af5978b732c80b54798878dcf4659aa7993528f3d8dafc8ecbed26d)))))
(br 128
(br 53
(k 7 11 0x4dbccd52369f85198f65a684797ef39a8996a9b45f96e26d8e5788f172b709b408fa4ab1d460c76a8f3232c7a6a8463aa46a9e6a6a8cbe27b274fc4591ebf0d530d46c721cdb1511a3a8a9ccd0a18c43a43538d890d94a6a6f1d798ad2648ca85aa9724e9f8a34b8d15b845a849b2558ec1)
(k 7 12 0x66bccad3546389f23c875185f9b521136c70ad28612348cb5ca8cae31c4789b2e4da2fa8e3e2e4d51462e57ef346e67152323361226ca6a8c2869a9098e3633490cd499a6f1d0d24ee334d799196aa5c4a99a25c8f2b463b2d46c1))
(k 7 13 0x51a3cd122651ab47a90931d422528ca428ea95a223aa55c8849218ca94b956adc4f9724b8b91728727df20d194a94c95b896a3cd16088ca533f4855b2f12e5284f91e43a9451a5dea21c7316e47a7d4228c8f0a3a3a1cb75c8a313f3ca5c5cb1c20c8b52adc84a329f56c44a49f230497087a292263be5421b49756b5431d0e21ca3b1d4615a6d31c56a8cc113d5551996be53ecb)))))))
(br 106
(br 99
(br 88
(k 7 10 0x1351665f9972511f80a321969f40452666f38a8a132c8f88aced975d929f48889cc7d66133355084cacd971d28e99a160cb2964a89284294874f9e6c58a8a3a176b3ce7f2d08fce63a54c9c9159dd753f9291514a48cfe5aad)
(br 98
(k 7 10 0x5494b1f27689c9460966529f48b8a52844f9e6898aa4a112a32849f296334d1e659a3451843aa506294a94888988351aa48ca1244afd3e22a60a8c5093352afde72d11f23e92d75462445764a895f8a946626ad)
(k 7 13 0x1131ea167132fe4b5d4b49ca22928adc952d4c626ad024af9a3a3b135095a043a0cf350996a30b3a3993130a1146a54f8a579afc14a4d32d7e89ab5131511d50889cec995682869a43a44c916e3d8a32fc5fb2c8cc4e9a4cab5123d42265fd265a8ea8444ec244e72ad3ac2c2551f599965351d50898a0492a724e6bb1f1398fa2693b2d5b01)))
(br 124
(br 98
(k 6 10 0x5fa8c9eaa497851acd0e830a32367f59b2446d2f43897a368749996bb1259b88ca233d3a849942bf14265c4e9a2329544c25e8a3693abf0faa39d82d947471fcbb14333439150ee50c962e9f)
(k 7 11 0x659665f8275124ed26bf32c3e91a998bf498c12dcfea14f828d3d59a25931512e6196e21d9628b193256625a9517996a8422e22276629694993a457f0b236089a3a1d178888ccbd1b45c4891311097979478da4d7e13e225194ca1c54add96bb))
(br 139
(br 143
(k 6 8 0x3144ed4679ac459b3489962314ce2c5e614ac551a7c4c9122953e4b56379afc2cc8ea858244cbf98889284bf2b62ab7)
(br 128
(k 6 9 0x1629f19a224cd3f87f3bacc0d29d98a6abf033546b32b451afcae1468999ab324aad3fcec438ad4f8971629f276bf2b85ba2497358b130466acc514b258adcfea1)
(k 7 10 0xa1135b4afc1a4cd5192d147253facc5f836afea2464ad2fe22bb1494fa7e04fa8e774d8ca22041a96334d9691926a92c442fe8a176bf34cb6a2c515a0d65da1d8a3154916e4f8ad284ff2558864a245ba84ad19221d522153ec551844cc42ed1228533251474f9e65dd257f15)))
(br 89
(br 159
(k 6 11 0x25c8098a87050a7713142cd8098a5895c4794524e8cc050f0b12e0cd44dea6d43aec888c98a84968e8f89a367f)
(br 154
(k 6 10 0x991fcb114742d0e8311528b199da6e25e3e1324f50ea393c044e843a258a27a58cdd271962c4c551cecae14628d4a894ec51a663e225091114550ecb46cfe9f1968fa36bb)
(k 7 12 0x10ecd10b19b1f5b90e8326e9d887a387d808369473b8fa7c8d93d8aa161b49e99aa38fb245f847d3f1311f4fafcda0695ba4f0113b8fa7d469d14725493afc528faa34f85f9469f4b851c9c1e4a9225474742d0ec5093da4494da2dc9751c567619a4b4db4742d0eb1051e4b3b4de2a22ab728e9f4062651c519dc9715f4eedeb78f88f99280adc43d1e367f11b47d2e51ca3c6d0ebb)))
(k 7 11 0xf21ec975085f32d0114b1f44919424aa8c652a258a4647905ba391199a3e892653abf12a438a396d7e132bf7a88da1d96bb0ee4fca52d97e659094653f085629421e4bb65c550e1dc5b2848ab2d32b10a1619764ec51bcc3cc9f2ee2a8713b21d3e48a5d8a2744db04c32c4455e64cc9b24d0e2e33d4bd2ec51113d52d62aee7ea9)))))
(br 98
(br 100
(br 67
(k 6 10 0x1173e4b322e4f43fa8f2559846cfe998851de8f257ca8c68857c562ef322a27b1b4549ec856626e27ca3a3c95f2cb22e0da909f451d4717599370a38b8fb250b33ecf5f226cf527e7ccf55311)
(k 7 11 0xa3599a228df224aad90c9c484f628ccb7c9a228c496424967a7b59cdc799462cc8992c5c4862228c9bb2c65ab64a4bc7c93d90c44a38b30fef965947575460892ccfa52c855b259d893911455f2a325e92a6f134869a056cdd4690c440a51a5128d1123bd354648447d4aa356c962e9f))
(br 88
(br 121
(k 6 8 0x45488cb42943fb065a13e3f90f4110f298ac5c9985b21e5251c8aced3311256cfe4a1334fb042d94753d0f1522e88cfe5ac7)
(br 86
(k 5 8 0x22424325243119da52b311988a531708ccb6224fc48acc123299dd741fd199dc864ac7)
(br 101
(k 6 9 0x3e428ea328f012456628e837ca1c2ab3526e93c8426f25484faf99d93d4b490a6b1510b1fd473ebe50e9f1274466a49d4704893e89aecee4a2768093f153065ac7)
(k 7 11 0x25cc7152639d45992d63a447ca5a25a6d1f50e9f12e19a59a5cc74189faa4c727e5554796acd220fa8745d3e27c48a027c93e871224face368522a4452e1dc45e22837c90128f2512221e8f115984668f2d2669d8f9a3c958e4d4f910e4b62f1b07d4b50e28f2d8bc447c9170faf9a39152943ebe6bb254fa8c31e5a45cc78093b45c3a8a58bcb53ec1))))
(br 82
(br 121
(k 5 8 0x21c43cfc23f274de6a9f1199ab44469861474947d3f1710e133889ad464ec88ccd7ec7)
(br 86
(k 6 11 0xaf23226e8b8ce3f9468990a7c44527909298bacc94b448c844c4e2247c36aba8fc4c54cf644afc56d1f13ea144c864ac7)
(k 7 11 0x6310ea9122b3122c72265f89bc2d3351d0e9f0cd7ca2e4958e153172cd062a45790eb324ac74888ccd4f91479a9f24d62f1b05fd74af24df32513a4dd2145e5b1128e99a3245c49c848592517f11a3cd4a3b1d134d4fa8c638548bf63cb52e2529712e3fc5d76465151264e91b2505fc458e8bcb44b57e24c818cd353ec1)))
(br 97
(k 6 9 0x45cd113e5189f15e8179cd4798a313f3aab45fbcd523ccad68ca47995a22b1722ebf122975494d3cc28e8e28e2b174fc444dd474f8a314751a7cbb8d89f13e6313751c5e22f9)
(k 7 12 0xc12250921245c5dc542ee9b1940cd45d8ad3054631d175fc44a69131528728eb88a1a68da28ea93e8874e9ee2224a8d9a4494d2bf2bc9e9113eaa5462748d10a4a93a1dc9b46c95820a99ecdc8d0a3c951a28e9a6913b4dd120af3751d66549f43691a1fc97c2c3fd1cfa5da1d96f9)))))
(br 102
(br 124
(k 6 10 0x59996222912cccb8c8c95c8b768c2c8c85ba8f1965875554aac744ca228d88765cd572b110e46d2f2e4d14c85ccb58212aaf5b846c4f5332f4aadd96bb)
(br 104
(k 6 11 0x1831d026a812652ebb5095a2655ec30f525c42e434d4c88fa5c9315a608af47d2e752548f982998eadc8588d9e7351322ce7279c763ea5)
(br 89
(k 6 9 0x1114744ac2c8ec048c88bab441add12444b72b6165da945196e2dd1792a1614942a8c9580976c91358b82032192cec8fc5d6e25a9aa8d1b07f2334751c9451e4a9ab2c0cb4792a7a2ed478cc450eb1)
(k 7 11 0x2e4588f35c83aa9452ac55a972fc659723255a324b10bb42d334d4490113288ab4b93d52e52adc3cc3d5258fa16994756e6485f96f1f13956c2d4a951e65c95a2b425d4abf0975097f515d82731d4ab063e474b13260317))))
(br 122
(br 100
(k 6 9 0x2ba3e4f4a3446162dc873f913236875dacc49e362cc579531513e43aed9646c98c7c256630b4744ac556ed122244ca30a34695b25147118a8a3226ad11356c4616c7)
(k 7 10 0x15b114762b2115a8e9118fa16c712e63b0c5d824e23154583a8b790c74bb5487f2ed6623e2dc22e3b11859d4535118aa16ad63a94598c30a4a22524aec4c959c9d616a563b048ea1622697c758217f2922690aee3642c9d2523693b1d17e938bf4bc6c27e2a1fc4fccd39272c78eb054a48449e9b1511b53522236722368d5dca424cbb4885947c529334b3f91363915236bb90c756ed1))
(br 86
(br 138
(br 104
(k 5 7 0x44c49a7631c93a772157adc5782dd93418fc6c4c83fabd92cb)
(k 7 13 0x15ec91862bd92a91373f8b93252a172b71414ed6e8d9e62e6227f5886d5f8c329458ae41bc8127d5ec951c5c3cd4d4995e2645053b45ac59612e4ecaacdd6e8b8885bc441e68b5bb2c549171fd661eca6a247f09d8f8ff254fabd9321095529136188d17e446424aa6448622a55c88cced292230b48562254b110b1f1e624e9d86b9fc851392abc4ed21aa83fa7e296672192c4592c7))
(br 146
(k 7 10 0xb109d64aa4445415356e4cd0107d4fa62528af2c47f59c7d93210b34fd629493f07f648c14fd633b80890b24295462268a90acc28d3ec18fc5cad94a44c57c85922648fb260248499ab6a507d9dacc8fa8225b17a3a6607b5f8ee65d7676c10ee5093388cfd62c7)
(k 7 11 0x1d4609930127247d1132ebab105ba566260893528c3294af32c3a96f1f978b714aaf32e2647ca292b3d133a6cbea6d116e16e9518e2e56f4d3d81d55e40572b712ab14b8c959850ac4934a493c2d4b2112d94a0218e29546c13ce3f17)))
(br 82
(br 142
(k 7 11 0x24e931478c92a8fc5c4ab1c2562e24c5faedf2a10b192b244b97e25cb72a4799115ba2e4217e44516991112fe2a25e975d98df25992d25b150fe4e5471f8b83ac2d1f16e9288b8893379ac58eb9182121a6ade164549cc2d5e09f4ab046091779afd2644c27cea5b9534ccbc5fbce3ed1)
(k 7 11 0x4fbe4c712d4ed3e2ec9f8b89f3cd8ebf2221fcb126c8ba264ac906d25443aa57e24aa36385b9132510e22ca64d913114187cc6c5fc44c15d88bc6c0db174398f11648b112f2125421d0a484bf88aa458b1de6b917e266bf4f83fa7d6e0a6ccd7e9f32636d1))
(k 7 11 0x4dbe5330892fc9f8b91d27df2a30b345e3626cbf888872cd962c451d468f2fca961917243015b88f947170972dd172179ae42bc4fadd122dd2a5342be4a88be43e4af5184295ea79ac7f5bc5d72c90af2e59610a57b0c57b2636d1))))))))
(br 139
(br 106
(br 95
(br 82
(br 79
(k 5 9 0x224888b12265b193e47c862913472eca7a4c54f70de1fa89a49454fe331f)
(k 7 12 0xfa9d29c4c850a56527f18e53cfe4c4cda4831d0f4706d292812550f0b069a48959494f7c9fe5a0fe1fe8a9fa563ef304596a3a314da409690898fa17493e4096a15394629c96a1c98a3a7f2dca52a9101c6527bc0cda46444a3f31408871fd661fc4b8fe6327e81a1d2abb1462267f599033688914e99465025a48fc6427f258f87f81ca52aad))
(br 102
(k 7 10 0x1e72d4441f2954083fcb49ac0d121fd034cd447996e8c8c125d3228c58d02f3262b744c7c4d49697b6b0994aa243b97af99896b4bc4a91256adc56a8e330b24aa4ad6113254c56ef71125aca32de3301)
(br 97
(k 7 10 0x2b5eeb70c52268e4454e2645ba244ed25ee9f14912e3cd132d859317b93113b4940e024044e8a350d262a8112d4c5254e8a3628a2c550b12251d1d42f914750840a8e16454f925d8a28e9780880a8deebd)
(k 7 11 0x1f2226932d8585bd242253e5bc95ee2b4bd8096b09da4a5a28d7a6f0a7a6ade5225227cb780a5e3a9124a18259a6602102c125e322245da043dd029d11d8f89292abb3de5a9909f102f38aa3e7b89d80a840af0147d3abd98a6c2649dd1cda6090b7c87ba7ed61fc5d95b0b47e5e1ee378f74f9f437a454624e98c0422d127ca456f13))))
(br 83
(br 143
(k 7 11 0xa998264a6ca3125304c70bec92dd4af7056bdc648a59ce529ca329552852cbcc709552b043065ec94dc74305364055a11a3ed74fd2b51251e72294c1a5a7f131822b463648c90c68927244a32c15b85b947391453f54a519135ba2566cd)
(k 7 12 0x528a6cbd8731272a39fa25f39a6c4c3de5e3dcb14fc7446458ce54a9ab3426e5e7b89d18b4d12a58a964e28c2328185a532f13e9fa5ef76191940497ca44dede97a7e93d3452e527bc94fd8989aa244e4fe9fd1cf70fe1dcdf0166d244fc9fc95ee314892b65e28b2927ef78987f1f3513dd9b11))
(br 79
(br 98
(k 6 10 0x292b128c4a87e94d6251d1c58a5e455471f1392a64af72027b9473dd4b271761fe5e444c9295465144494b257bb0c8ca4a8085251252cb44d8a697d13257b83eaccc124a28e925555d9ca963f13)
(k 7 11 0x899f492a32a5226476a2bb11192c54588952c48c912a3528b10a59696e519fa8989c7c2f48c9f6260feb12d7134dc044952d3f6264947f8a85bc4e0216713474a3a3ea55885f30c4baf4c11151848961adc2dd12a57ba842d218ea116e9b3b5287f28c14b3b92ac62a2f43fa6cc3808892cc58a6c2546498f1328d1228cc758a963e2248aa629b08992a62c30c941a95eead))
(br 91
(k 7 11 0x89119589130b095225062748966c7c11353d0689528a7a548f9928908fc4d3b44c059a7f22a8094a85852cc5ee186232952fc2c2625f8ebde5e2244492ea58f947404449f29110b3dc44a9f2d3f6728ea94fea107ba3f311ee58a5d221313fa24254feb323e976685d9628323e47e066f10b3dc59c7cb19c8b131c8140c989319cc7c89c451229e95949fd4aad)
(k 7 11 0x914052ebd146c1048d25014bb0c28e264d8a312d54a5c9c9927f528a912da7a5e971fd86c51462058623e5e9bd2ead0b12270b14a0a5439874f50bdcbe44c81a9496a06b3048a8c975eab4de3ccc50a550ac43254a58852a9e6789acc276b13dd4a6188929494ace26ad3f818d4ab326c15aa531a8e3ec7)))))
(br 94
(br 95
(br 121
(k 7 10 0x12eb98a931809ac4b531618c31354c602734bd1cb1931a79313e4ee1724c92c9fa8e530cd9f9ad2f0b13a9f8216024aa6cb98a86b1cd4a11db19ac4eac6734bc7c15e1d5730b314217351f32b5cc568a2025562b4b8e90b4044d93f5cc566293)
(br 126
(k 7 10 0x21c85a3e9f29266a4c8092f8590144cb9a392911d5cc2d01b490b227472265cab48dc067e970af3348785acc525268f886d24b94a6162448f9474acad949e58aa50a1405864d52b5c9010859aae63b15)
(k 7 12 0x9d1ac476962527515a6b42c2ca2a52808a2ae62a9328a6686b52856a3b155cbdc948a2a424ecc63e1265f25c1c54a4ba64b74ac49a6a5b82fa8d4a9f12e1ad4aad85cbc51586899353168e949358f92d0cd30e3289d1dee52456a56b98ac445c947629494c51d94931147490d649ae428d26958a810b474b89398c749389398c56031b)))
(br 79
(br 98
(k 7 9 0x64a94f912e52ab452901456b27c8598eea393c6c8aa3e4551f146a59d9213dca36192d89c4430e2a30df20be47d06a32b28c9f29552bcc5288727e910a3529a69215e61922972cc8fa96322cc59c4c43a9592fd)
(br 86
(k 5 10 0x2024ac54145a6c64a58589b7b9d4908af295464a91d2963e294957b8958089b3262a93136b1)
(k 7 12 0x455018d982255fabb1462ddee80852a6aa38c92a9d2227ea6a0faa33f61a4d6024aac47ea3e7b87923a9525e9a8b78992b515d89544d1f1497e9827cc2c60bdcea5891d1fb35808f30c7609fa8d8952c5e72b0bb528bb3dd86531fa2c63679a6e2aa1182475e67e8fd4e8f9304a51fa304a5978c3295e69d1e6609fa758581d68a710eb1312e60a55760bf2f7b9351fa952cc8eb06021471b1868ebf62ad1)))
(br 87
(br 138
(k 6 10 0xa30957eaec5189b4ac94ab264d3dfa26c4d9074f79b147e895bf61a46c21cd6fd0a32c63ef3a7ae424d062e4d68d89511d4ac85fad10f312e4694e42127455191b3cd2aad)
(k 7 14 0xb1097cad1d7e96e25e9aa8a5f79c2c8d93f799374ec954d5fb0105dcbd325356e47c3350a5051d4aa6b017eb448084c9223cd157623eb911fa2cdd2149ab44895a10142d35fac523e1932f859190a38ec7c16e835d92729568a7992fd1192fbcc7e88379c7c56895d1461d3dfb2962a9428a5f7989523a475265dca50b688f362be48d94608121e16fd62833656334a8a5287a7bf576b3))
(k 7 11 0x15aa30be8fc44254b95282963a1274556ae52f2f22218621c6f5cc0422c97037d3e2aa35cac44b86f5c8ad52b15fa06f5cc0417d72b11725294f51b15e6c71767b82e4d7010a556aec5cbdc80853572750fd5ca761625ab97b97e9e03a97d721f22fae59256c2cbb12a568a55cbde5e10614649b459ac119a4765f310fd4a9a256849ab4d15cc563eb7))))
(br 100
(br 87
(br 138
(k 6 10 0x2e4d10870899da9ea359a345c8fd1faa368a7428c51c348d94689599a2a5145798b17e88924a8da34a78fd276a5515129f13b7eb4546c50b33f84fc9444adc2ebce4253d454dc1fd3e49ced46ad)
(k 7 10 0x4ee034d14556a170d25251449cee022c52f44e7efd15a40b34205e61454fc94fd1a329a6b1462be492a028d92551889429250a392c047ec2d5a234852b42b48985a02a3668a2ab44f89f43bf486848a7dfa11242a7d5a494496ba56d151aa362acc4a50d23e86a25661acb321b0b089599254fc7d5a47ca910e4855a42d46b36290d2168fc75a2a5))
(br 79
(br 98
(k 6 9 0x89c444d88ac458644488892ac4f79d9fd4aad0b3489116192724a8aced1f0ca51ca3c4cc34493b56c454aa327e2448540d66455864ed1f2c4872762253b8fa8d4afd)
(k 7 11 0x254d10951464492b253454b15052accc12de7688c3430e2a60925448712254a44c80a149288fced12a55988f90ab368bf459a8a928fd42860bf52512a42849a3f4549583010fd8fa23154d890c94f71258ac45861399dc752523a7ec2c8ebdc485fa226890a389ac64b1f012a6728ee3258f8519627ba433b88c554aad))
(br 91
(k 7 8 0xa7ae45c891126b94ac34599a207f42acca788953e77155cbf4262893f88fcc44ee2234479a563f155cab492a624351f3b9032631f4482f994f911aa69f2895c88fa9a89568539bc43a7642cf7a79fc889fa11a8992c7d66cd)
(br 99
(k 6 9 0x29e06222f7868f307f5cc462a23aa38fa945989b23ea35c844a2ab95388923e86912a706f1fe2a85a3eb952bf43dcde3f852a4a7e9fe061867f888a526c52a8e3ead)
(k 7 10 0x62c442961a435114bd8aa31725295a44566276a529e9dae4c3519fc314e219dfa26c619fc7e98a66cbd4614640526cd60898a4acd19ac127e23a6d97ab49f8c597bf6061fa86a9438946c507f4bd86ad0fd4365f1328e7bb36221130fea556c9479c544954a518a5608c12955b1d23a4e48989bf4569fa494fd60860a565e51b363ea7)))))
(br 91
(br 102
(k 7 14 0x4ac7511121569a2232aa8bb92a64aa8ad92ac5134d0b93451a10a4ac2d1f4ccc42331d4a81e65dcb485c752a996889d4445ca4a1ef1d4aa657e24b1153b048c9122040ea5b85a557e12f88bdc139225024a9fe5a57c2c1fd2a409131f5689c91d534ea535130b2724b69af768a94474fe202692169a7e8bf96852d14b7c74fd8f8f747e22b30af4aa8e1552bc7f688f35fcb616f9)
(br 92
(k 7 12 0x18e36d348fa948f84aac52e1fcbf13b1a32d3f97f0b2764bcbf96a06f747d4b1d29a5691d3e52a2771d2b4f325e378d11a4a13fce54a07f53ceaa5222ad2771d7b8af4ee030d12a13b85a563a23b0b59824d2b1d6088d11d85a0285a6896842a24f3a694f8ec2d1f52bf4222a7a3ea509da2622fd41a0249d31798fd04a9fcf7a79a21d57f2d47e3a3f42fcb13fcb4af47ca28b19dc455b15)
(k 7 10 0x2529785f4ea84434fd8c825c7f8e9c43a84b53b8e96cfe955f84a9d442c545da5ca789f8ca0c869133dec221a793dc86a569e3cd1d5f9fd42a508aabcc31868d475fa25c3faccaf22ac35689c9d496a72890899cbdc418a6ca45093757a3f393fc743f92d1133b0ff49a6c554ad1)))
(br 97
(br 98
(br 124
(k 5 7 0x9f0ff1b0af9c93928f25272a3a6f114fa8c28d3e285115f852d155ef3)
(br 82
(k 6 9 0x569fd02a7146568889fde6bf0359fc8aa5e835684b20de60d7291299ca8da254abc20688a24fe7e9e64549ca3224d5224a9bd35132d28e1f4898ad24a3c45469f)
(k 7 11 0x435290925cc4451ca7ca5021b48158bf44fa8c2b4fe28cf32b57e444d11e68157842de651cd428e27114fa2428e7bd153e488918d8a8a7c29d03292c5fa4a44455e3f93e89568a926c9aa229f102af79cfc1fc9f162ad28e3653cb17e8b10852857e1fd5e81798af2fc15b455faa4a492baca7e2315)))
(br 102
(k 6 9 0x12f34492a224954aad02b5ef2f819f2a712e7c84094aa12b452b461680abc569fa294529c5e67ba02bf)
(br 86
(k 6 10 0x1fa14f1192cfc5fa241727f96a231518e1fc969ee8aa7c8aabda2a5024c818e9fb2f0fd4954597c454e1ee5552563c44fe11596a071d25a495ee8aa947bc453ec1)
(k 7 11 0x798f951b4449a22c122221636609e613ed151c5440442ac488c558e2a280a5d15688b114950a7ca760bf442d1521af74f892a3227d431d25e948792c64a8cbf458c354e1fc40cdaa713246ca33a91542de6bf2167b8673fb1d722fc13996a7d46798609469f2fcaf8ec2cf70498febf8dc55a2a5))))
(br 121
(br 102
(k 6 9 0x3e492d442565b0b136a7ac66096326e7f1f25a222316b2694763e10e811315652643b4453cfe4b90e9585a9442d2a929622552e284ad292c513f316b24d45f98b5985a554a315f2af)
(br 98
(k 6 12 0x9aa228915240be44482fc566a7cc9c15f4d13e57cb64eb111f31c42ca763895a335921646ca4f94a85323e85a0d5216c3ca0d02afa28a321c0bf2d85a7c50a9c2fa1653abe4ea5)
(k 7 12 0x14ac7024e168fc754abf085454958e8a104ab44a18ec7c4ac5422a953f962c711f8ea1a2848ec7d2a58a9c03fd3e2a52e172d163a2c7e3abf52b0488a3a2b4958a84aabc6092f1d445fa4349292afd127155887e98e37843a84935fc2c28511638f923aa14457f150fd28b1d5fc7d4ab9)))
(br 124
(k 7 11 0x11530428c28cfb258988892668a8d5ec5029cfac18689f11b579730d3044d972578454faaf4fa8d8a10aa7053a8e72c566ac42fd823056266822249a7cbf51c958a2fc4654e4957ec10af51b16522fca719a21ad115ec59ca8c968bb0a2cbca34fce61ac1858a72fc142954f97ec117e24e9db14bf4fa8c28d8a2fd73110a327e4e17ed18ec6e2aa5)
(k 7 11 0x6f27c66844a7c4facd8a05f14d3ec52e54aa3089a7d8a66852a7c668935c89d9fc6f27d4b0d56cbc4550d47456a4c29a2a4bd4d86a3a9f5299ac114a146af1214b6b222425ca529a7c569126f9cc4d8a2bd9a4b49dcd4a50bf9695e6f24d72fd))))))))
(br 123
(br 106
(br 133
(k 7 10 0x1bc7acbc60a3c49afc629969791e23d2f958a515ac318a6492d36bd43165a2ecc39ea467ea9176256979789713f48a845db14be28484ab49aa562b69a60a7ef547896a524b5299fa4424652ad1ea3d6a71d4ad7ebd02850eb7cc495ab421e8eb7bd51e31447ab41bd5a226ad4792953bd67e4251d2268e92998a444ee62a52528ebd57ec7)
(br 136
(k 7 11 0x9da264abf186a10a59db14619765fbd46289f25ec37a8488c543c4c4f522c309f60992574da2b522f59faa45689fcb58a30cc19e856cbc5697f3b0dac10ad9d9873f92c0c2248ea8496b144d94aad27624aad9f982f54f852a848fbd44ed1352ab56e5dd474dd3f61b1c25d2244d3e0ea5f40ca98e93f45461cf55a1ec4fc249f89797b0d8a47d2f15294a5f3f13e2a71d50b05eabd)
(br 142
(k 7 12 0x8aab4f516e17d3e29b335fc047a85eab452a84f59d93b284f55b87a94337618a526f154c4f51969ba3f01a9b1c186a18a82fe765ea7cc380cd4182bd4ed1e978671ea4057b47064a94c147ced2f4fcac4f447c4d4f568bd4044996ead2564f65ea7da52e296ad276bf11e2766d5fd3425e9b6192547d6e26c8f6393b12b295fbd54a11ea12fc9d85bced7e6d0c3106b750b1d8303)
(k 7 10 0x27ebd0a917f03202bd84a4c899ea284892b4f56381ecbe5fc4d1f81adc29f136385fc4d7a1134fcfead2fe06c3141305ea1eb352930312a629035697a9689f40cbd7ac7c4f84f8da52ab60613ec195c96132f))))
(br 136
(br 94
(br 79
(k 7 13 0x10930c9b9a94aa107552ab416536c51426287b294c14dbd44dd2f61897a6f0d23e97c663a26697c645f966479e43d9265d97e1d5361ed8aa9325ea5f21a29586295158e84e94c2f9372f23c26e6612f47eea61152752767e7b0c997a32a509b9b864cee3f157a9c415a75a2864c35195293712e53122a3992a3091b88ad64a8e7b6291f0f65191f3313254c85eb13)
(br 95
(k 6 8 0x42d1316e172978587ab2c48c4cf73b30c61861c665a9992989d1c9aa763d497296661213a9ec1eceaa589a3f1d)
(k 7 12 0x89aecad1928710e3d9766497c1225da84cb2e47aa8aad13732cb926e3a26d5a4f4b9453241ea54e32a114ab94bc74bf2f12614aa12b48ea2ab903daccbef55bc7c524939d85c95a8fced6e4b48c9eb351eb3705f9b90d9ddbc899195c9194a5eb3f858136c14fd425c95b4511d50cd45c90d56a94525829fbd65e8f)))
(br 100
(k 7 10 0x8a99ab90b3668b32254b0d0b34f68a4ed4a40d9a31c485873d8a84ee7a448eb4513e479454ee5ea586ab46193f4bd0e2b45f30d0927b134fb145294e23c4ed5a9f056ced3f2f8684f95a4bd4e2b51f3f5493f47d6607f23d4ab929c27e6e8fab58ef5)
(k 7 11 0x10d0971d48786b34639475f92d12d8994b3b4f89119a7b4bc89a7d0ec50bf86829e5f0d276c77a91d21a25f1911ebf8ea9431e76276c78fa5ef522a459131173b86a0623d8ead5c8afccd3b15b2f0bf9da5f0323eb366adc5f862a7cbfa387a95a534ad0bea362a7e6e19a7aa9c1fd4ead0b97a99a27d8a1124ca7d5a530c54887f2fd5a7b9f85c99a6287f0daa756c0c7aa3aa927e5ec3)))
(br 133
(br 151
(k 7 9 0x32e6ab132468b346189f2763453eb7528a521d4d18a52a573b58823cb75c89f52ced930d0a586986056a7e770d13f549a256ca592f50ad0a72b4b8bb3249e4acbe0c95c9194354a325ea8b4ad1e212465ea8f24e7a97d3ebd)
(br 156
(k 7 13 0x27ed10f560a7c3d5823d55ac71215c8254755cc749da961a14a0758e94a8b5cc34c724e94b45ea53c3d69ed166adc5687f668cb0a551cb58a4b53b0b3a78a54fa8c2548b2ce9eb7304cb86ac4242ad8e89884fa8c8f529829fcee1a4ac86c9c5b93e5bd8e4cc7453d669fca5eac9)
(k 7 11 0x16666c749a8b94762ab121a628a9344b37ab244391d1dc8e915a3b1ca3acd1e51c53ea71d28f155faf462a1a3447ab1d862123d5669f21224dea425293454a8f5e8c713753d4731cb34791d51c49ab57ebd65859c84c723a1ea3ac75730d19a24e997a8a3cb4f552b4449cad4f85264f6f11659d3d1e1ea54d731d27c5c885389ea910e248890a2d72ad5faf56f4d)))
(br 97
(k 7 10 0x27c1832581d7c31e734f1422b607470fe10d7a97ac14fcdc5f829e1ac14fc9c0a54fab4a113960bd61a0bea113242ae4305362fa7d7a0c12fa843f94d11e4aad12eb914d52852ab4568ad6694a99988296625364a7aa7a6d60a9e072f)
(k 7 11 0x10d206ad30486b2c3d5823d423e76a50fa7a95f4ed4b3956a7c2b4b3668954544a97ab35c893c3489a628fc0deab7052cad5a5c8a72e41b66229d4aad818116a5a6ab414b4d56c0ca6b2c24c65b052a52cec27a956094abd868a727c4593f4d1265b93f3b2f44c56e29a6d53c0deb2f)))))
(br 99
(br 121
(br 147
(k 7 13 0xaf52c748cb542be4a2f4d58cac48e9aa4d51d5ec043454a135509355c95a7512a8eac57a29c52a84ad15b3f6ac2c112438d658d351d5c8af538cb162a76a895a545094f465726b172b15e82dcc95c94a57a54b113e42c6494aa757c855b1509f2f66a4fc2c512af03491ca497d3e2925f57a965a25aa53e45295e4fd36321832d84851af4b121c56a7c4097a20562af15e0dea32bc4aa7ca734a962ac5)
(br 155
(k 7 10 0x10d1215289f30d5b110a530d5a5c85cc74d5496124248894b1d86ac42e62224a96ac44ce229f84b1461a124b417cc14a96235af63b0115a4258a56656354fd94861ab4d12968f0a59ccc356875688a558a7e3b0b)
(k 7 12 0xb917b01314569335c843afcaf2e58b111125f8b13144a962ad07b998b1354f93fafe76579861625ea226b12a314a5439622f57f335cc542f85f6288f569a2485295250d22a869115865a90a525b5f83450ebf15a5fa26622b4438952c4e64a4f6c557838ab4d1618888b1296b30d0751929510ea5868b1225fb2108f2bd2a588a54c4ac95988cac8895e89438579ec5894a875fc55730b)))
(br 133
(br 143
(br 126
(k 6 8 0xbd32464ae4af15a648a49d68ea50a37a94a25c52972a35e84cabca714a44a8d92571923d57a9f08928c44a52957a85e9928ed6d315c832a84893d4b92b54ab7)
(k 7 10 0x3142de3a4c66abd1925884ed5b5d3454a27ccb07b32ca33acb58a11356946c97ace411eb95ea3a22651b244787b23e7ebd7ac445f962518b139851b14bf2629fab5222b5292654a2545694abf26aa37a853c4c264fa4894abf1922f8894c5222254aa32b9312944abd56ed5))
(br 159
(k 7 11 0xb958cb44a592f513e568529933b8682b562a530e5a5e8c92f5eac11723261a162b91870d56823e26ad07b23ceab95e88727c588a4ced4a245727b62847a52ad3248988f1ed7ebd7ac445c92956827e5b134ed622bc314a69f10e4f9313dafc8997214b494a4ea8f5e8f52427b23d92fd04047f509664057e8729880afcad15aa5094ab57ef53d8c33d47aa54871ea5290ebf1323a90e61c4d1ed5)
(br 147
(k 7 11 0x9f62ac42b4f54f83acd57ebd0c1528a15e95a1722e5ea68adcad5785b8f565af4112b752b443c94e44962ad089589f2c54f852996b107b4f8692e4eabd5fd3432464ab43a8852853e57a961a27c14b0d196304bf2d4fac58a43489b25eb3906196e7550891324a144a02192891d5ea56891404f912252d2418a44a465a1d5ea6f0ea32d2280a1d7ed5)
(k 7 12 0x2e4a515ab130c8e92a4ecc321b1d58adc618d52dc4a47551b0c87ac8bd354354ea64bd45ea1aad21cb789a3c2b4c53d62230c9521e2a29c6897a758e92d0ad8ac2456c756217aa118a8917a6189696cbd52ab414c891d54a629fa65b4403acb69aa50eb1d609921d57af589a7c648b931562618c518b113f4ad32d3e3f50e1a2f50f50d6895c95a254a5225a32d0d12b4f60ead152c756eaf))))
(br 97
(k 6 9 0x146f53f44fe2244582ad12751e26d50f588a260ad89b543f94e2f4ad90c466e15a53b564f151fa50892be49fc457228ca74dd1156ac44966e3f57a2b51d49dab01)
(br 91
(k 7 12 0x2b4f9243112227c8a12b5aa7f056abcd58ec0429422ab9295133fab6227c8222a556c24142569fe53130a556c75aab10b14051d6a8b17cc9c4493156848a24ad52889ab4fd7a84c5ab01027d4257d3b4a55aa56aac63a0fd7ab044ed4614aad58c56231f)
(br 79
(br 124
(k 5 8 0xd517ab124a5e9aa44cbd22210ebf92a968f150cb9b852a8e4e4242f4a51f5aa92c4e8ec5)
(k 7 10 0x3048fab420c7d9dac48f9eaa702662a60c7c899fe020bfa9c7d4e206ad284cb29c509973722a15a50ced4b1f58b54314b144c5ebd6660c52b5627f29e6e1aaa70d529512354a55089da955ab11ea899135eb168e3d489aa6224b19dab41eabfa98f5456be314f52265f9633f1362b451b154b159db545687a9ec7aa131562af63f11))
(k 5 7 0x44b24b11118a97a19ca332d8af9192549475f8fe1967f28ebf5882968ebf1fd8ad5))))))
(br 95
(br 147
(br 106
(k 7 11 0x14f0914a4cca72769347d3e4b6172b23e0cd8095a89162264de5b90e6d202a4a8e16b30f5236914996e2b501619011864989330e032b8e858a7d354fe5e32c65a450115ab49233f4ac8087b2dccb48d2616bd0c515aa4ca50149a3f030cd5388cb354624ca70a533c2e562f42962a9329d3e0b72867aa725a5e89d226921dc932f4a19ec2d22f9)
(br 124
(k 6 9 0x2457a66adc4b59a2172d514c55e83052ab121aa78ecbc4765216e4fa84bd09d4994928d7b478a8534bd4fa8d8b1b28e274a56096230c51a7d8b25)
(k 7 12 0x15b4994e972951523a5888ad9c86a6aad9359887d8a89d2123ca4dea9f5e8b38a4ac5353d5094faf4c10f55e83aaf4a568856972bd17244b364217a911731d05ea2d72ad86ade9a2f4668a52c61a16e8b4fd7a9117a908acac4bd86ab47a98a588a4cb50d21a84bd44a87b65933355ea7e5f0b)))
(br 151
(br 91
(k 7 12 0x111354f9216bd05ea1b0b3691135512334bd7ca2c2f4d594c0c7a8899eb0b5e8f96aa7c44489c2d7a4a4872f42f616cd7cd1c5e99a534bd8685ea5c5ea96222528fc0daaad0974e9a290852cce1a182a747c528a761ca606132cd2c452ca5f31d)
(br 83
(k 6 9 0x4f89f88a3ac31fa14b09628b1182a586bcc21ac15284fc4c4953d435e7096289966be442d1947e628ea12465112964cc744763f092221ea6d8ca13354f88ca22cd27e1233d2753f1329a66c25f2d5)
(br 75
(br 106
(k 6 10 0x88a13490be275973522284a3a8fc0c3363284a16f923a8491d2f8c56187a9d4509624258a913cc58a7e9214256a4c9d65af42564b18de64651d1625dc253e51cbb42c99a165dc650e95)
(k 7 13 0x2b4898ad5cc3489bf45095a5c89f4e8489ec9f2127ad6c4f8f713628429474932c4895ab94983dcfc126b945913126b99fab47aa269f22213efd4fe274712635cae16bd1622a49f033a868ebd62a3a2229f09f29af616c32164354a12b0b66893132b12561d4b1aac2d7a27c2968ac128d8af909f1728eb45fa0b985a945cac61a1a2991a286a959a242b923a9d09584a3ab1093296765785361c2d7af3))
(br 67
(k 7 12 0xa12c68e2743f68ec552af49593e3156209f1224fa667e6d03acfe8e7b1092645cbf65616d3ea55ec2c1a29966881628c558885a3284b1485b3485c348499a86b454af317627cb1368445769f17703448999769f40d4ad51aa4458a1e6c519a44daabb9e884b142752d52b56522945562252af41b5e6c513252b342049552942d5859111424b54ad50cebd11152b368ef9)
(k 6 8 0x6a99a991e6d127c629aa2233f5e93e7313f5e89f7cc4c14acd14ac57c8f914d62a7daa1eac55e8d12f44fb158667)))))
(br 121
(k 7 10 0x112cd1728eac44d88925d9ad51454754e18d2ea505ba64a566c848e93b26b1d52a7c2c51d5298aa90b78e82de16996691d52b441fb3f14633c54cd2968e454a55b89dc6466d24cb1624ea542b254cfe624ae3a1a59b011454c5fa40435c2c4c4ae9d9a92b8e8932c449963210e69d8aae52ebd)
(br 106
(k 7 11 0x40c2446da3865ced2ebd276539354944d532fda3895a6b5f0f544e8ebd1154fe8e32d2f3b88a7c2947b4a48ea6a7a94a519fa995984c6c29327e7b2cc7a8936693f48a5d7b0b0cd2a64ba457a0c1a9c7606b7)
(k 7 9 0x196971724fcf6528cb4bd1c4b8a53d513a3a7c2cca54557ab70475474990b315e82bc915994b4843a98b455287b9faf6222ccd1172b105c9eca5a390115f2914b490d63dae52e2e529253315baf5fb0b)))))
(br 91
(br 143
(br 104
(k 6 8 0xb3454978bd2963a264bd4759a27d397a87526459b2498af5fb0b04ba563a24c89475725296542c90a03414759af3)
(k 7 12 0x2e4a50b97e93b66c4489a7685a5266b544a99a254d508327d76a55089159879d3c859e7195c92f3f46683d65295262cd7ec2c5095a1fa48a55ea66b541aa52a84ad2e4f232d9b11a9af4978b3668bd1d45ea545ca95fa22aaf294454fd4a9155eae442d2acd7984555aaf15aa522a3f5665eae4598ad2cc4eae57af51253d566cd88c841eb2f369666085989556a942f56660c7460cbdab03))
(br 151
(br 124
(k 7 11 0x1a32912a5c8a5318d12ec32d2ac943c3443972578b94e8652549e92a20d4aa1113a291d4252ad15daf410e4f5194ca5576588196aab128a648bdaac2d724b5395542254b4252abb6889e93d869942149565c6444d4565a068953b3425489a252266812266b2e2688cf489a12335962128788a244e94a66c654e2523193ea51250c73d89a4542d5)
(br 106
(k 5 8 0x2749f244bb1ea971828ea84ad112224f514ab150894c4c5dc2458a5c5da955b03)
(br 133
(k 7 11 0x2953ea11fab928e6489165bd42b45292a2b57ab97e84b6aa5eae4ad232264bdaaa559b21096d9d216688517a4a8eb217e939146b3c9d297ab44306222254a554c115aa5588f52427acc4c1648b1444579eac925c227114ed164fa94ea1a2295728b438b90752b5722244e50a7568a945cac69a0f54f8ad4b8852754b5519a52aec27cbe60b257b0d)
(k 6 9 0x5d95a5c8cd294c153c0c1d576d10f51729d5e90d05f94c0e6260b24172fd334ad81856ae45c94e56b34509724ed5aa50f560cf61a3d47aa742954256aed7b11))))
(br 124
(k 6 9 0x43424542d53344548f5c82555ebd335a2931222f442d1ed55089124ac924a8abcd729d19a5094f2bd72b11aa8aa1a4750d35481b351e2949eb553ea7)
(k 7 11 0x32c80acc2449347c0c498489dd625381eac99ea9c29c9548a66b1183018693912653d36431d19a2e62a405a24045e95e284ad4fc5642f30c97a8f521daa0916a9eb4f0912cd1ecb1424a94d7aa7d7a1399e852a8e9af5196304754faf48a8a6bd53f67688af29ebd2946593e28465ab4d157c542759657b36422f457b24528adced9256c758ece4524bd17244bd69e57852b443caf4b14fd361b0b))))
(br 87
(br 147
(br 121
(k 7 9 0x14ac514acd1625288aa048fa16a59aa7c1631514596a958aa90c98a99b211726689d4f4cd19a9e93d8a94d8cd144f8a742ceea362be44fd2185825527218aa0247535049c64ad908ad51c557227a9aa54536328ad1452a448a93d7ca8d8abd)
(k 7 10 0x52a4c2954e4555a455a2c30c93164a19aa711551b444943bb2494ce546c561866a9c3248da7d46c597be40cdadc85920a56898a9f2cc668c362be546344f5242ad0bd6898a4352156a7e5e27c8a8ad59b25970b))
(k 7 12 0x5c98a5692f2e4ad4ba4c46c58a5d8a56a7c3444c9215e8c511590ab677114f86893e53a965ec90cb28d8a7e8a9196295464fdfad119a276628fe9f15dfab311114afd26566a764856a5c9f8569d497946c5a293f11e97d15214bc443d4ad5292f4bbf57b0b1456299a454a55384a945909152433f5caf41373f5eb352ef3))
(k 7 12 0x1099eb14cd13efd2062a50397913226f51964be5644c954cc753e3144cb344ae5e27e22f509959bf616c911d28a1ce3a7ecbd823d491262475832f54839a532f3f411e97d14a37a9314fd22a906d28cfd4cace16256a9c747aa124c48e9fac14da272f4fb54255aa62972304c52e4b122a6287ea3aa560a56562e642f3)))))))))
(br 127
(br 101
(br 104
(br 94
(br 128
(k 6 9 0x27445adc5da16871ea82a6a9f2a629b539da6a13b211fd3f150ab478ab439354fb0424315416763dd212af139c8852448f10b4ca1c9f2269da367f9e8909224ecfe873de6ab3)
(br 143
(k 7 11 0x1152cc499764e86791875474bb608b92ecc924f1d8a89d3dd668f22abf1053f90549a461728ea4c8e899a99fe2a142489fd66b718210b1509566b05261e48a98230531ab88d7ea42675d8914e8cd2dc829398e93634b04288b0cdcfa34c54fe9f)
(br 122
(k 7 11 0x2cc8da42898ce48c90a53134396ebb0bb2751e438fd4f98227a6d10e9d2ceab1223f9fa9f9888723a949fc1fc771e53e9d59c2c44d66f7064a7d2a1eebb23a324835b8b3cc44d90f3d4dd3e7f4c86d4847f3f53b15)
(k 7 11 0xab16e4397ea10f2429229f1f26093d4861651cad27e2a930aba433585841afc8727e2a9d09ab3467a389507519d9b474f849a74b343854c9fa292b233e43386997c556ebb26a2ecad8a9154d566f709f4749c89598bf61613e43a745684c9f33d4f9fe2a116b70fa875d894c55ef13))))
(br 100
(br 122
(k 6 12 0xaf2dc439fc3fa542ac9f2cca9166559f67a2bc9f898ab22a98add2b0b2462dc4dae4358feb39e9273e8b70fe89acd1b0104aa7cce44c454fdb3c8d0e44c4f662955baec8a90b44d664a53145552f7)
(k 7 10 0x4042ce03251ee36892a6eaf2e4fe24eaf27c80a1e4225435a2c26642af27c80a3e9b91f5b9ee7f56c545ba2a7b9134953116e1f53f3d5d84fc04f756c142762a0874faec3b90e9d8989f2bc244895793e6709f56ade3efd))
(br 91
(br 102
(k 6 10 0x24c6b2028f08fc1489a4b4d4ca244f49289ea65eb675d88f8088ea0a9f8fc8c25291859ee2528ea44ad80acc2ec6b4a9393dc4aaee26f9)
(br 86
(k 6 10 0x1012024069a990be234f63dd67293f429a859cca6ae53315098a473d5da1624e3e47cb38091f0d689a3e998ac747ba0223a991668d8f9154042662b1f578f74044a9264cc557305)
(k 7 10 0x21d764fcf45cc747b97623aa92e63e2cc2aa6490ae6028d11a2164c63e8ac7444973051378aa16f94abf41ac9127c8312227c91404ba36d35324a45dc145da2a1766998c752a1299ca3b0b3dc2626d4c88f23b3154aec0d721919212447f59c051af5)))
(br 85
(k 7 12 0x4e5353aa7d9a7ac2c818ad1828a9d53f4707f44d2312144dea44c36c6d218283faccc166d1e0212a9ab344768e476aef5859dc2467a16746c060a08d60c059a45489579014544059ac111f82a244887790a753f2713a27e2a26acd252f585846bd494b3446c16028711f414f5468475fb0b23b154a83a9331522a9289982c055ac7)
(k 6 8 0x8fb345d9238087f8fc148c8cd0bb91c160215a3059a93c743051a54a4f058f89542c21d2abb23213521d2b195db35f29f)))))
(br 146
(br 124
(br 98
(k 7 12 0x28c93aeac4599521f463a268d9d5634711a44952bb03f977154387d89a4646c9da273dab85354f554aa3eced5b6393d0af6a98457946548aa95c1fceb5b589f66e1f5190d214d0e2a4b13ec54438fb21060962534388d348a92c4fb130d22a4b13ec6e8e9f27624626c530cebb9dc550e46c1ae273dab84bcb1484fa9f454ae8d73d9b8a32c52112a28c34a7d131513f1310e4fc6e8ec9)
(k 7 10 0x5db045590e2ccb9468875db2416f3d91a361dcb3a1cc79d864c566e1f5190a23a822a547d43c4c4fc6e8eb115e5983f9f53e5482bcb22fd1363d1d4264843a641459ea650e5ba2446e5a0d7452467a955d91312f5ba84a388f5daa5eed5))
(br 99
(br 106
(k 7 11 0xb32462b52f4845895305ad913a3b14416470114d213319d8a3cc626f704cc4e621ec264f6af0ad2c53282a7c2b512a326e4626441a244a87d468b14cab5671f043a24ad1499d9f562075568fb49509520db3b15d9d9f547404226b15983fcee42ad4c8a115a21cda3eac457aa5e715)
(k 7 12 0x7bab42655a8a8f523497a76ad7b8ad80adc568ad46b04235662128e90e956088ca54a3ae5fa23f234543eb043eacd5ab120a0ad27d131109b54c1498890a26891e4fa8d5582b6133b02bd1e768093b21d222455ab310e3eb041e689464ad9dc543f53e1ec9f21ca79fde68089156c8d62c5))
(br 129
(br 123
(k 5 9 0xa08b33063a4c4c18f8549228f93aac2b66215a8facd9ab70cd4897656982b116e1ed5a2dd52d5)
(br 143
(k 6 13 0x15ad5324b14c427d6264b042bcb36a992588995c4354c5334b12b64660d8c4cd4d3f3726227d83270b912a4c9946a89966a0a890613d84c90c633fab6462b662b7)
(k 7 10 0x91adcc12ae97a6ec90f3b383fa44ad26e9f5992f48c1fd5b3794ac423c8d9383dabcb36a9624dd922c4324b13fc153d49c1f5aa6496216309324ff374fb14334d53065e13a4ab24b191882a7a9f13a4a87d48cb3588892cdaa87ab93107ea26a29ec8d6ebb)))
(br 144
(br 89
(k 7 11 0x2b46698a8708762a7c4693a8099ab716e15b4f51e262243ba444047d2eeb6cd202a39768715a274cd80ade76b127647d2a2bd150b71dc7f9dc04b15688d15b2ec7f3e87748a7c1e68e5da3689a1d8ac91425684ca760209543b258a1325b90f150f2668693356f5b5885693257272649323ca7cb78f84a96753d32875d8770f2b7176878d9152ed1f0774689d4c93e132bb314b143d1e26d5)
(br 138
(k 7 10 0x16e8d0f345a6427d1ac5153167a0bcd2a20256cecf3458549f53eb10b92dd3a3cd5a2029d0674491ac50991e68a98ab53e15e5bab55221c98a3eb74ab242fd3210e5f9f5622fd422fcb7568c91624e91f569e456a64a114749cf251cbccdd274c9f53e132af2dd52d5)
(k 7 11 0xab23e4159ab71053f4c54a916b112ac911b3ea0a27679ac447d6e47d4749d625dc159a4ecab4158a9f09d5c8c9569016687bc4daa2ac548ada8e8964a7d8b4d04693af38298a2dcc52b4a11013dd5a21c44d16f75da64a96a82b53a9f13a6aaec2ddaa1273e8f29f56c042446f1565d9527d4fb159331)))
(br 154
(k 7 10 0x1823cd8aab2c457b54414b911ac58092212a2458a244bb669fa875885da3480976992c462a025da1daab320247d054e8bb66833512b30794e8a35997f0128e46d0ebb6a821d6647d3d26646d5111599828d91f10ebb91b349cbf56244454c14aa8cd938894668f1b2464152346eae9395d3353d9bc258a9f)
(k 7 11 0xcd13e9d4143153e569ee8d19ab720a12343a44969053ea7d8a16e43a44bb222b294782a7d9a0ab4159a9f13eb756ac451821cfe8d08746aedea23e8523e89a35fa1fa968fa8749c9387d46d234394c776285bc544fb143eac55ac91273353e15acd5b89f3245bab62a09f2dd5b1f4e9472b45190e9f0794695a254fac96284aa1d760ee939f43499ab713e13e5dc551b44cfa66a1d62d5))))))
(br 132
(br 128
(k 7 10 0x162334a356b5427cb358855d632349c58acdab3522a246b1629271324e563236ab1c968a160891cb43047baccc75342843c8cb362833647394c5aa24f4b297314f4a6aa73b8a91518246567573dc3b9152ce7a5fc9c3f98e588abd3c55e9f6743c8e6abd)
(br 140
(k 7 10 0x2071d08dd566ac523a3dc3153e59ac66acd19a2ecb13166a2ae9bc2c91c7e062a4ad15ab116244858ced5ac563b546288fac4bb07731c879ab1646176870c78ec7c8ea6af7608bb1225d8954d4d54fac44f88727d22c559851dc450d34438b4bcdef3505cab56e3149b21d3f5315a79b1e2abd)
(k 7 10 0x2c50518a5892a66849e769f2dd5ad51394797648d1531851c8c88c544ab053e24e5bced662cc62a622ce7a1e4b326d5a9f12a454b356adea6bd10556a6e0ce318d5414f6ad5b8c9192c50c536af6621ab3753c669ab575984f9558ed5d83031154c57a273234c5aa12d6a97a911aa5897a26c7d82a7d8a2c4bd1631d4543d8fe62955525630507b112a391885d56628a89959b555ac7)))
(br 76
(br 122
(br 129
(k 6 10 0xab91b48c66ade7a0fa3dc4c89a1e8ebb10e1aa64cb529b38c9354c13a93121c98a54bf5b9194a59b0b0ad44a624651d608872d7270c943d3d66f7)
(k 7 11 0x80976b7093a370116f0b989b4859ee147394c602c109ea1d762dc87809eeb30ae5f87f7b83ea7cc92ec3eb047bacd0e5149890e359b4989fd6f15182669ee2468daec9eacdaa19b0b176f74048590148d0b438b37bd3d7b352464748b8a880add6648c91aed9a4045dc8c438bb20d6e1f53f152025b93eb35e81853d59a1c918af21d67013ddab21))
(br 128
(br 94
(k 7 10 0x59983551399191f46c439314e58f23a98a7c8c3b95ab390c14aea420fe93a7cc7918a323c90a1d66d50bf21d463f94b54d316387f53d2349c93cc45aeba1f4f7a6cee431523e13db3a1cc7918bf1dc8aa1c8fbde7622a8595791a1c4ee2af731e9f35)
(k 7 11 0x9f64c842774d31e2aad0ca4e97222c458ee1f53e2cd729d09fa7972ad9098f05246938870f79da4ebf14759cee2ed312d6aea271543a4e9f90857c849093e47c9cae96755e427707790a1d6613136afc93a2a0fb5d91ac43e912b3123a092347e7298ab58ed5))
(br 140
(br 106
(k 6 8 0x27c5dbe5031159089f7ccdc8ac9c13b1542cbb9094749e068708f858b32f48aac50b1031b8598deaebb4388fac58f4f)
(k 7 12 0x2e4ad18e24c255822c56610e42d8eb17ccb6aa2c4a9b0423c873dd762a68758acc245ee0df1d588f72dc875dbe68a1267bcdc5d887588b37bd3e6a13643cc43e51e4f8bb4398e551e62dcf75d9a45198e569e6b98aaf4608c127e6a4d64248c53e6ac18189504fd5cb75d9ee8f1475884aa1cb75d8ab9dca7a1cb785d55f2cd))
(br 137
(k 7 10 0xb1262bd112d51316a83e9666f1727f22e2aad23a828f747d5a11260c7c3daeeaa17a21daab39e8bd1770598c0c4a93125255e17235e99a09f4d97ebd0fa5cab62a22aad2468a8af21d673d22a5693a7b977316ac844f9767b87f07f9ea7c9eaee2a05baed2a3ecf59a1315dcf451d3e5dc55aaf9)
(k 7 10 0x16eb33042e57e2c27f56c545bcc4508d52f6622f57335082a7d9a355664d505356620835eafcaf26e93a7c349921fd72b78ac845c97a6a8b756818d5a82ade462e58216ebd0c97b96f0598c0c20c755c88aae449cc57a17e44cc5aa1ee58c7458c144764698b54a09661fd3b90c555ac7)))))
(br 69
(br 137
(br 174
(br 88
(k 6 9 0x8aae48aab50110e8a9f22de466b18e15ac7172bd8a9f35520221cc7918cd3f5f21fa27d7a2e50f213e491a5e2b676c78a9f4255225d947112d5808b731d5ab3)
(k 7 10 0x56a022b5ee0ad94a03212ccf966adc27cad8a89f2dc485664862b4728ec7808f922b012b5ee3d4ad1f4348f27ca1c8a9f2f713a4a95a549f2b75daf43e56e1f321a3854ab62a274a90892a662ad7b89117a4e53a6914d48d39569e463a2602d5))
(k 7 11 0x1aa892744e8b731e0210ec72dd626b17a354bd2b62a16e63b548a982bd808d54151540c2b62b2113d7ebe5627f2422c47ab243eaf4d54392112af95baec455623d5924557a0a12b643156a8c92325c9431d334d57cbdc2dcd512a5c9294555a80ac4fe202c90fa80b54948d5456423dac68e3e5210c94a9ea6aa1c908957cadd760a3acd92f5162cd1528a9f298b55ef41))
(br 128
(k 6 12 0x2f43566b150b30c92f6634f8285e9934d8a8569625fd1c1f4a18a8bb98966872dc1636753e2af76ac8431e2b270829eac92c43f976bd43a4e0f3aeaf413b052c4d5b3a9f215b8bd0f258b558f23)
(k 7 12 0x26eb12742cd62ad059ca4f95b93758b343dcc7ada462c493166f79baf46a851d0ebd354b74e85b8d53e515438b71aac7978b7919ad6217a275aa870f95e9216aadd7619ab11f259af5ef4f1665e9924645bc8459c90d3d6f235d91d10ec90c92ed0e1ad6e6387f0fe63cbc90a5e63ced23aeaf62a2cccd15a54b548e9761f55a59af481b25eef5)))
(br 62
(br 167
(br 99
(k 7 11 0x454829625e9ab012421f25caf42255ad515a4fac62a0fe354b12355b1524347628b1272bd356024b4319571d7bc4c51844a8daa162d53d856a34608c19c99c4155a6297d5645458912d5115899fa4553154b153f1f)
(br 123
(k 6 8 0x121054af4c98ea42f51521e6633057a324c1819671f14d6497a5342f56660c76064546497a6ad364235418cab9ec75f313)
(br 67
(k 6 9 0xd520a7eb24829ab0316228ec564862acd156ac842ee5a2ee42177498aaf417a58a7e2a0533fa7d8af918a2ec62acdaa4549cc2cbb5e88dacc4faed92f50bb2c6424549aa9aabc8c3253e6d3057b01)
(k 7 11 0x28cc6bd08aa3e85d9d7a7c8c581aac7c97a44d62bf0bb6a882aa58a11555c8491a2a90c7c4164301589132c50518a8f905356032164854992c52627aa032307a90d529bc557a2c4c57ca7c90882a7e362f4c946c64c761651cbf0fd334bd356430b8983faf410b54993235e8b12f462c2c3c962649127f90a7e0277))))
(br 122
(k 6 9 0x1231137bacc445214484fa24439ef495990b44d8ec518ec10b39c880c8cf2226b344b5493a468990b3de06c9)
(br 128
(k 6 9 0x1dd8aa90772b58a18a49e0a9f21d622b59213f27236899dc8da1daab3089c148aa4656ac58a22691ac444d123cab5aac7)
(br 137
(k 7 11 0x4f9aa3f4d564a246a9dc4553e3bab48a8b110ec90ab4495242d1f51d929f6288aa7c3b95ab36ac84355761aa87305627bc0c568ad628b920a8aab42429f7e95ac5588c523e8aab5aac71aa15e4db2455e16a3a7d8af9)
(k 6 11 0x3cd8a58992a919a829ab030ae7bacc2259a20a9d13b3fc54b14e48aa0a89325aa1364155a5920a4562290a2451a0a90aa42ce42c962a7c20a8aac55a2aab1414ad628b11123cab5aac7)))))
(k 7 11 0xc5166ad0cd19a953153e41515908cd19aad8199c8a95225606f70c75c89566859ac457b24c7568a91ee950b38fa2a63ab5aa1675496651d3f210bb6a931649474fbe44885f4f891a789156b1d8b1318a6a83b95ac53346690ed559827cb191b1424646d563c048a92948d2166972226c762851d671348daa44c89c0d92f5)))))))
(br 137
(br 104
(br 91
(br 93
(k 6 8 0x4bab45e85ea7e3e9523a5697aa117a254ad2f66211aa914d7ec5d42830ad2ce8fa555e14d8bbf54211d4a9853d1fa6690e8d5e8992849524250a3eb3a35ea6b)
(br 128
(k 6 9 0x8d7a9154e57a48d29099235eb39b39ac56894a0a856689120a429fd7a09c9fd22bd1224e4fe8d24694a15eab323a0b3a0c149da83158d85ebd6731f)
(k 7 12 0x6b66ce41ac8d7eb243d4264d6fd648ad27a2cd1f5cc74ff150b347e722f419e524c972a51428f9d63a15e53542ad0febd8a82663a9523a64c548e9063591d5f9d5fa3252906b91a3e94ce49ca7f1d7ac2c1667b948ad8a97a17a8fce48f845a956725668c907b5983fa94973588318e236ce6b33ce5eaf7)))
(br 126
(br 100
(k 7 10 0xaf0c78f81ee3e85579562168d23e85a15668924a25caf358fa1dc9f22a978fa744e89b1f4b34f84e9ac7a9f4abacd0e2f4f51ea7d132b307aa34e23dc7d2ebb12226e674d89d2ac42a6d0e10b4d2f51710a17689244854d99c19d764893a42a1d3e2927ac54a0c849ba3e7a8b342cf52ec5)
(br 94
(k 6 9 0x2e44f8872727c9dcbf3ac2c17f1513f31a388bd45318e842d9428bd6729d13e464ad2652e1333143933099a2ce62ebb29a7c89f3e4c2c5)
(k 7 10 0x167151670b07b5093d51d5ec515e09b3a99d1750aec7a8bb1663587ac2cee99a0827d131f13ec522e1a4bebb8289d142c54e48b8a12faedf218f0b12e3ba74bb2625c91731c979cc7e3aab07aa645795a3e54275858bf45c7ca6250a5d3a22e2fa84af103132f53e89950a5d7617625c9f50be58ac3)))
(br 96
(k 7 13 0x11a9b56b1c7a8f55da5c6698a8a90347e0a2669cc75ea31446c14f54388aab48095a46b158eab07aa668fa5c8f9ea2e69ac72fd393a8c71428f9fe3a1160a1a6c54c54db1c62a5d5aa504e51d359d4ad0b38daaf010f53090546aed2e2ad012ed0ebd0a518a2ae3e8d92a2a24acd454232a152b14f5a6925455f20c3155e83348d348ef3b3d45699b1f2f60a1dc7aacc45c8d5da845489d9cc7e3a9f)
(br 86
(k 7 13 0x264a50c7528c73a88f9235ea5d764ec7459e2a0ce6b52915192c54f89d2ec5e89b1ad92c54b9153158f2f082b15474f9053b8c90bd3258a18aa523ec92f62a2065eb160a8ed3d3922a3258a9f4bc6c265296187713ac918aa55784d894a6d86f713655b158e1929d3dc4688564b153f25)
(br 76
(k 7 11 0x4150b11f8e91d7aa748f9ea5e84baf4bf2f6b931e3a17a31d736764c546684bacebd8a8971675ea1e0abb1665f85ec54f54f8bf1ea9f338a6a3a2ce52f5203053b8cd23e5286b5ec545d903359664a466d053d8fc1490a524754d9c8c32fc649ac90922b39ebd52f1b13e6499a51cc98a8a5335ee4f427c877aa345793e5fb35761dc4e5474bd5e6b0851dd7f3113eb30775797e4fc7d3b25)
(k 5 7 0x2f5224044d966c9ababc529015e8f50db1516644c1592970c5406ae405153147b2ce8e9f))))))
(br 98
(br 97
(br 79
(k 7 12 0x24a569fa2bca1a68af648919d4579434d6a8648a3449374d2ae2321044d3444cbc8f5d9564f482cc488cdcf74dc0c34847a463212e2fa8d52bd0c97e9aa4fd478887ea624ce9a9b33947172362229e94cbf09745ca6850855099dfa08533a6c44512bb28f1b6a85dd1d374788f23655a2546f9)
(k 7 10 0x2b43f936d512efd07b5797e325113f52e354a6c4456ca51e2b4bf2222edfa972524a55a4c456ca68e25d474a5768f36c0c285fa2bdaa8889488592a3c5288f508d53f55e83a39112228f2bd922bc2048ba85fa9713a50911285028f5dbe4223373d86745d062b47ca2ea35f8f5193114baa45689120d5e20d7e354f94a485937374781d4914790b1b1771112242d065dbf52ebd))
(br 139
(br 81
(k 6 11 0x31be5231333dc63a627ca0d0e0c97e9834f4643494a23e575991f4ccf72fa253e112609f29f5fcec5697a494fd589332b491a33016a84ed2e6f27691a6299a1d929b0fe8f919192892b4d6ab)
(br 106
(k 6 9 0x2bc14a89464a69f080d5d0e4fafc6b1115295e3f90107f191024a9f2bf14a5499d0e4faecaea9a4ccde1ee999f6222627c99c3253e4394cb59bd1a9b)
(k 7 10 0x3243e4a614d369f0ce29aac5889b4f8c9468bb26c234b14baac19d369f88ab421d7626d6226c8c9f25d87ca3496c454d4d94d3e23256899d347d4d99c639053e5114f94d56c102b4bb44aac59b2682464b90b34bb2562274971922f49d8dea52ad765309da95764d956677c8c9464f91f26491f5597621cb66125a8f82feaf4999c4455869224c953444b04f94d99d3efd)))
(br 146
(br 99
(k 5 8 0x1aa8327c579ac21daa1b4449f2750c17c9845790a7d4fa6c10a60a6d3e13e46a6d5aab)
(br 123
(k 7 9 0x54967110ad59836ab606a50bf2b566b1047aee0654b54598ab09b43b5576f915a2fcd24441ee23212765c53fa6c0d122c451e7f118c8ab26d522fcae9ecab0a9a6836ceeba9b02fcd2539daec2fcf65dd1df29f)
(k 7 11 0x18c31be43e5562ecb15fc0c60a62a6911295310ad4dd36422acbb05b9d8f6559765f2fdf29f13f548324c6af2fdf22fc8fab4448af56b5456b2448ac5660fb1b4fc8d8cf2111e5da362fccef94fd1c6a8d51565d89b64cfd5226c1fa3ed1d624dc853e09baba7c21536c91926aaec2c4d58c97f475982665f46eae1847d4da7c44a7a4db24354debb13e2ccf62cc5fa7e361666f5dd1df287)))
(br 62
(br 160
(k 7 12 0xb94446a9fa96855b36ae21c978d830992fd4451b9facc568589566489756acc569ea9f888a52c426c2faad129f325fa2cc9f1e44f95ec96ac845698215aa52f2b17e8438ea9b1e4896ab1c3568e152852366a9faaf055a26ab114f857b545589b2af3d57bf592f9)
(k 7 12 0x85c652d3e413f21a693d4b60a7cc6c96a0a1ad8e15b058184f97b157ccbc1ea34a7cc7414f9528c75884bacc90a7d92fd1f218e8d0c79da8e92167493e67a19c2f5f28731e3227a7c93da6c0cf52327caf642d50b8cf6223544b90e4fc46421ab3f25c32622f72366aa2214a4bc4552445929f5e84da0c4bb244c50a3557a4f6229f7c8a4ab4c109d9f2874db558f33))
(k 7 11 0xd514d10efd25aa695711449929f12e17e630ab26d0a6acfd0e0bf4bc4469106c94faf42ad1e2952e17ac94f46489e31bf4d543890bf5154f42765e97c9b7ecc53ef91050f94fd35823d6226ab1c7c8bd0d6c7568524b127d2ebd17a1450e33be4528894f99210ec95982b512a51214b512b163863a7c4d99cbf7cd05fa2a49f1eebd09b5ebe4c705da1d6647caf0f2f5908448897a9ad8e246af7cd05aa6f)))))
(br 92
(br 94
(br 128
(k 6 7 0xd69922d1710a30eca30c91d35ea06b5bcfc59c5e0b390774b96653c4b96e20a8d2e31d47cce7f1b)
(br 123
(k 6 12 0x12d6483295b2d45e3a6b0254eea323c51a5c51acc5199256a965a22e2b52a971175bacc5b91e56a963a11e5b945eb391862b43ac754a2bb1d23a9930deb11)
(br 88
(k 6 10 0x35aaa59a4416761555fa830fe4b8b32aa2cec305488329663f45fcbdf35541497c5506991867c96621c8ebe6aa47cb38283f69e8318f1d8aa8c4558e22c8bc7d2ead)
(k 7 12 0x1f32f0eb471163f66e20d2e2658e22cf55bc743e8c7458c7619214cab43d51e5b8f5488c30952951645532b74193322a9930d5a21cb715a3e51e5bccc4798ec33ac2c3e4ee3e50e23d2e1ad6e4e43d6671125a5fbf44cd2214592b7458334b78e9f26b1ea4565a8b10e5bc2c4890b41afd322221ac8ba3a3c4d90697618889fa9b47e2e9d))))
(br 124
(k 7 10 0x2c48b9325faec11f334de224fe4af71552eeba8e88f2fc2164a83132bb474c94ec543256e888851ee95163558eb3444a3a214af64889244c985825d1761a0c910d63e92547b253a46464c54a8c742550664cf44f5922142c8d6af2868f2510a22e5d4ad556222c8f14a4a99c8a94a2ad2a9724a4e8b3529034aa1c99c5d76fd)
(br 99
(br 88
(k 6 7 0x16e29e6b51c745986b5b8a352835add1b050fa858adc9505454d6ad15b35916859251255562a8306f64ace76fd)
(k 7 10 0x414808758ea54ad2347ba028b0ad459330b09b7e9050a126e3a7513650a35ea105264ee8b0ea469ac80a6d5ac30b710b96a8dea1331f42dfa0893ba2c9b0a6bd5125362a6b56b24359360c1265371d0d6ad15a7eb262a06b7a9d47ab241eb4d35ab43594f2cd1622c56a643a8a14c4cec34dc75ee264ad12d7a88b8e9d616a5))
(br 129
(k 7 10 0x1ec5f92e5ba944b96ec920a64aaca392e3f51f5288510e993f48fadd66b11054c95a254b33d87ea1c4392e7b648265ea53d3151dfa875287ea1c7a92a970f5414b28fa3d5628e23af536a3d86bb060a62ad262a58e8c916e60c75ea10e47aecad0b311ec1a788f9fc764af7)
(br 139
(k 7 11 0x1635512a52c74304ad545762c4ab2de3e2851f16e55b348e8c38887d47d62ad7bc94aa8c94763e294955d92514288a94b325562fd11a8e9620fa8910a0fd58a24c13bd542dd3b31998c92c4548893b966ab2de3e0b754d34518b73b8b74aaae57ce60305)
(br 144
(br 89
(k 5 8 0x5296264bf4668956494aa31921eb1d325012c516b710b7e85dd051d405ea2de2a99)
(k 7 11 0x88b0c569eab71465ba948e91d5b8972fcb724a3d51f5b85fc7d5b41528ad3f5622b4b76482ed1f3de4a3dcbb7a8ad8ad045783b9fd6f1d4ca54668a5265ea324b11414c8ad5886728cad52bde4a23a992944b8eec9276254a596ac5fa17e7b1fa7aa24264ab7aa5c4392ea5889312fc3f512529ac64a3a4744c92afd85a02495627715a9294aaac4412e597bbd56e8b))
(k 7 11 0x176a530c82a0222e3ab7101474b15b8c119221d62fd0f796ade9e12acd4545896f0512d10b015bbd6824542ec9d2c5230523627a649b47ba456ef521658bf5320a543aec5596ef70fd438f75bac64a22282adc5b976a50871eca3122b7928a32de0ab1045cb5ea4b59a47d0b2edfa3f51f10ebb16eb192b2692b3)))))))
(br 95
(br 94
(k 7 11 0x3567a7aa7c4a516ad4044d88f4583f5870b5285b92951c8428daa7e9338dd262a1aac33ddf27511622e9b22c858b645d36598e86195c3e5aa7ea548192e8a966f5418f51163562f310f54cacc5092af9488c32647b859d24f94a8997a96c7b9ea8b4f84fc6c8a8d24c9218cb56029d0834c9163f52f46e2a55d1b599150a197cf47e88b20e5e8dd55f2b1)
(br 106
(br 124
(k 6 8 0xa3a849894b2451230c4c92aaf284eb0b14251c7d2864a294a127662f713d4a88f13245a1e5e15d55d3a8f27a45d3ab392a62bb)
(br 164
(k 7 11 0x639431513ec10a32dd168ba061e4590b260a2d3e1165bab445c049f59a744a8b226c7b8f8a5508c1454fa13e7d22d66b11ee15a7d28e8b5984d9467d14697a2d8e26250a3e4edee80a8e2e8913e458f78184f6ae8759a2ebb)
(k 7 11 0x4956280a6455547404b689098a2666136898f91f4cc44cc60213645c944593a4ed13317b92d166405314392d4c4df575dc5c5d9252663e49426d3b92b0417656cee4a897bc0c22aa128e85a7455d3ba3ac416725ab9578baee3245450850a767922d66b113e0c641ced6645a748b8b3ab83d53f471ea11d67573daec4d9168a8835283e9429f1428b3dbdd3321)))
(k 7 11 0x2744a90b0d28b4eadc25501829033e47ca32957e95ab1085a8c7b3a8a31ed5a45c81a2e7c9853e2844f92e43c0d175da9444a2e819292169947d1740c3dd16b35b8225429f45c8f9ee20d77030b72425ba74bb3de4a2ee2eb35288c8fdaac2c60a22f71124a94a224954caedf2cd)))
(br 122
(br 89
(br 76
(k 6 9 0x9d40672bd080a7a875db54929ee8a9414951280b246493a2529707eb567a94a1d7623ac125ac97bc0c7b97646e0210143aedab21)
(k 7 11 0x304a516e4398e8f8875db2421d76d517a18e5dc95920a543aec4fe025dd05aa6f12e7b83fb1d11609392ecf75e8809dc184894f57680a1c85a02c76a94142d01091d047ec950ebb222f7649f4445ee245015b90b40480add8228c8f2dd7a16e4453930bdc51c92cfd1ebb07bd3e5a2dc37b1e4a896491d4b44850ebb2725067e90c05aa8b))
(br 86
(br 99
(k 7 10 0x3ba8c2f8fe1863e9dd12ab0c9354be1d4f74549cc041e5aa893e87f225428b11f80899af4d513f50b0dee9b0f75287d112c355828d53334bc28cc17ba033914fa6a2b295e892a5e85a3e890a6ca586f729b0164842d01a6a25aa6b)
(br 94
(k 7 11 0x2365bd24a79872912e3b91145499987293f87515e4b96e6b9fc2c2329ca534f111a4a53332652e2656ebb11e27323304ee22d6e242a4ccc549335d4bc040a39ca52a1458ab3b87d04b94e72a147d36146972dcd62027d0d64da641f5019c9aa88a2d1ef7)
(k 6 8 0x858b77b837a3d76d50c34cdeec9186888bb1131f13b114a5320997bb0cbb0d650a028faddab212522eca0b063e4a4c13244ee724767e23d1d11f25a6b55ef03)))
(br 80
(k 7 11 0x1032522ee06c323a52875445521b49917607d63ce5ef1d81b041d58603dbdd86b79085b982f78181ae72f73049690254a258ed5097a3ac72ed826a8fd304d50a380b1d163553f998c113a80a3c4e89b3a976971294e5ee80b1d8620c454fe9f4044793f40d2e5baed32bd)
(k 7 10 0xf72a43dd4ac713e1ef3b818f727a99a1d52bb1761fabb8191f4058ec91928097630d1f0a5276d592a3af78191513e8ebdc8ec058ec11019c8bb4063228d520c78aa8cd510e4f9162ecfac122a9fa3e6627c8aa7f0113e305aab3aec5d93ef74c860a5c80b1c6096751bdc4ea025da3d86bd))))
(br 86
(br 106
(k 7 10 0xc32653ea12bcae986770a49dc64abe824cacc26c59cecee1369f2dcb35085dacd5f1716630e6242c9b8f86b2cd5e0b38b9334508b44899a04d74d50b1c6196618e8b28c6d8c87723c7b98f152aeb329a989b532bd)
(k 7 9 0x22f1d1870520a414852be9a15f3f48636c911f515626483b96e4156246d9341598609428f8c92c56745273058bb34b2898a652a10b4d25264c6e3a30c25cb3a4c6c1866b38967398283252e5bc6e2abd))
(k 7 10 0x26498a3f1760c146096e485324162ebd1055356e037a5d1210ab13bc6cb7a084fb043bade2ecd13627458cecee5e89d07d3bac48da7ec923631d0a8fa268213e26d0e3bc84abb1d322244494d8ccecbb07710ea39da6e2ed5)))))))
(br 143
(br 104
(br 121
(br 77
(k 6 9 0x2f4b3a0a294bd7ba3c7e97a17ab94754abf20a4754a4844f4fa7e95b056484e8ee8bcd45c86964c142b64ace53b1d5ea5c1ef055d90512afd60854c15376287b88528c8c30a944a9ee82b057a9f)
(br 95
(k 6 8 0x5cbf42e52ecd1fa3049766adc3366a8e8c525c66a24c182a7c1ad2ebd2325260a0f7299290547572a5)
(br 53
(k 7 10 0x23c6694a1fab9334eeab1056088d474fd2c681c14cd5591d33505172993248e8d22550146af5764145e8bd324b98289caac9ca6a8eaf59a77ada5c336524a60a3f42a4cd2e4ef05b285695b5cc14adb368245e3ab7)
(k 7 12 0x1055c9ec335825ea7c33460c1636b70bd90844adc7e97a974a9231fa8920234972c109322475ada5e0a2742e60a4e63a524b99aa52c166aac5b94a0951728d8299a52adcb60a97bb14b93d8fd18b3d262918369123f9dcb725eb70512ecd559032dc81a5c8185eab46697a9fa2bdd768f))))
(br 91
(br 53
(k 7 12 0x11af5052972998aab4132bb92a02cd080a35ea4944049346ce42364a236732366ca456d233aa162e515568349321fd2b532357680af45154146898a52918b9b2a342ce37414bd5a26495235770508da5f155697a1724acf44a92f54d32bd099a9a35ea2729eabc692724e53d918892662ab97eb2419a7720ac799a162648d0a93258e952e6968b898bf44cc945ecbea71d)
(br 89
(k 5 9 0x234a5202bd909ee46e0a0a59cc2d9a7f1ea46e0a415fa14a9127d9a89)
(br 95
(k 5 8 0xfd335052f4a51056697142d7a9f1155ec0449a171d)
(k 7 12 0x1310c97e97a7914b8e89eca4c926260af51d7a8305271d7ea544ed456087b0e65cb05260f6952028d192fd44c144ca5282823a7549aad82cd12a3255a528c95051d415729e89533480c14ee474cd2f480c14234cd2dbdd3e2f464bf4a090194b3419a893b898a47574fc16922948d334fd19a82a02ab0cd3f60a5eaec4a9fb0bb38fd1529121649ab4305271d26291aee068f))))
(br 100
(br 126
(k 6 9 0xbb242af18eab4142260a9704ec765e9e84bcf60b2313d4bd2e156692bcb94786720a90aa69712f1715ac74dc54b2965908a9a5c45d3e3dcee0ab3)
(k 7 10 0x2e56712e56c8aae55e6b22a63a6c23a9b4a91a5293a13b2f2473d0a58ec151f2524a1673d7a8266bb2f4f62a27a93a7c22a855ea7a9782c6c1155792e6b0ae3f8c53390554d034b98e9b9789793f1508aa7a7b4b93f058d8415667b15e6b2ac27e669084f99d173f90163a6e4aad))
(br 94
(br 126
(k 7 12 0x1310c14ad444be3a9085da56637911e4f8af2369f08ecdd36670d65fa5ea64c4ef1912a1768f1de461ad21077adb352e42ccd59ce4465054555a1828aa6d3e5d92117eb3488c12cd9a2449f9884852ebb22a9f34d242b62a17e4b91e6b26c914e835a5c56c5526b9)
(br 141
(k 6 11 0x915f9272e51e0a4cd64e8f26d3ea51214ca7a23cbb27e6a2024f9de0ab326a4a60ac124f151ea8a8609d491272bb12a9f9a890915a4ab4bb24294c04a4a7e0a97)
(k 7 10 0xbb27a6b2165da5412667244d624cf74d88abdc975d817d26bb082a435b4b9ac173154766e7b92e9b56cbc23c1dd9a9f9984751a8f3f84fc741ea9b4fa542ee6af70adc749f559292924acd576cd1564d9295dc16ae11abb12e6b23a1fd5a5d838a6e7f4fa6e5ec1)))
(br 82
(br 86
(k 6 10 0x1ac9784d98f2f5cc545c8cd0c74dbdc7b89b2cd8e8d94c9449a720fe4b98e9b9790b66c7425caf38a426396618e514c74d9c4b3848b34c84b9ac90a6d7305)
(k 7 10 0xc723abf06b18e9b8eae44e99a2fe3a13e8d2745fc7435956cd47c945f8bf668c52fc5fb34ce3144e99abf19ab34884eafccd08f2cd9b054fc6c25c8f18ebf27447b34ea136c706b63a4c4992e40d1e2965ca4c7b42d7e758e90517e9d22e4260b1d2162db353ec1))
(br 126
(k 6 8 0x25460966cd19b390ee9e99a11ebb31d2a9912211e8d5dae445d2a639722cc99a5d9b1d11a4f8c53484f9dc974483392e63a34774c823d7656a5c9199d7305)
(k 7 11 0x4749196662a345d86d62854d5c7f19d1b0533423d764758e1766718f054693a66a641724aa6459ca5ea2533d2358a4d4b36684c91a2659a974544bace0b1b0999288db3466c9652172753344792e63a55258e863c8cb32828a89759c6e0aad23a4a54117625e0228299c963a8d0714d972ad82855d3a3f9dc48eae4d636971259489951480ca4928755cd060a0ce8d0be5c9d66a40c81a4d018ea3d9ac1)))))))
(br 98
(br 139
(br 77
(k 7 10 0x2b482962454a8c1667110909bea69d864ccc4bceca6d5058a5e764cc10ac94fceccefd1337e9336a99e27582304d59885d93e56b049492964bf480992d591d5c33e962f4b1356762f459ac46397aa5569250ae52cded580852caecf1fa6f64a8c60a622fcf79989f28ca093eb12924ebde46f3)
(k 7 11 0xc10674fb54fd03eaa56264814a894fc54cf888831314894a9f6a88ca7c59b25faa3088bcd3e3f4528a5aaea531b55061fa6f12ed527d66bb2468882b49f29d5ca360864ac49f7e8531ef3119ac17984bced66ab))
(br 132
(br 129
(k 6 8 0x1768326c5d8bb828c92ec31e46ab56c9423cb12af299e8912ccad82c6c4b456cc60ac104dcbe8a52cf72fc828ea951372f9692333e4ad5)
(br 99
(k 6 11 0x419675d9dc94419362cc9b166b120aab92ab4113255882b6764dc96522b60ac110b26c8ad255b110ad829360b3a4936ad09520d463da5e28cbf0af3d99e8326cb392d76764bc3acb616d5)
(k 7 9 0x294b11ee8dc1419aa52c48299a9f9dc446784f9b44049f51a341ed4658ab67625e0ad513626d49568b345411eb32b693058d818d673d19e33cb382858ab4bb14641a7e2b498890b20c9b0f2b316625c51b3cb3858b34d8f725cb35dd25aabd)))
(br 146
(br 99
(k 6 9 0x2c4a527c3e952d53f4a4a52ad162529722c4d53e86aacd5b3b0ad5283c9f5aa9b2024f8a514c7d4a55aab)
(br 129
(k 6 9 0xd52b49f3246793e59993270ce7b8ad59891c14b14a498b24eeab26227ca5355eebb2523cca9c1529326621f4770ad529626a94579bde469b)
(k 7 12 0x19f052c4d519eb93249e8b6224c148d9a236893053a111414a556a25312226ac56420ce9b2627764a7c9e8772fc9b4e81ecee4faacb107b46cbb5f89f4da943d962cf3e828d4abf0fa9f33e42a90ee08f4f95aab7b82b4f7210d52c62a2c4d590d1c15e7b28e427714947864b3c9f5193d2b4f7279d8c94a44a56220aab13e48ac454b568e770ad3249fa4c9e36b3)))
(br 153
(k 7 12 0x4445d94a6a85fb35824520a444c17b9113059a5b1aa60a74404bb609aa275e62c43baaccf1271dde617c8388a7cfaa914a648977e9aa354889f5520f782ab43bbf4d507d8a94b111aa0ef113eaa4c94fc844b8888d2775586a95a975d9373dd36136f317633c77798971de3633cab18c25e2a9f889f55219e770f33baac37a6d721ee5320c770cf3b92e9b64af48a95a414ab26d82485052a49b6aa22c7)
(br 160
(k 6 11 0x8ac44d51624f91b559e6a913b8888acec4baac3b92f058dacc2cc9f8d851a24b92a4c9888ab20a44a7ca93255a276b31e4c96ac846093b6ab1c524c94f89f2cd826a9e66f)
(k 7 11 0x4f48d9e67eb249ea2a485922f50327c2ccf64d9dc9097a9707ececf6c78cb54988f314a2cd62fd5c898c0c25dfa2cdab216482cc71a387756c6c4d89b81bcc4ec8f3d8c923c599e536d509b8193e5987b27d8efda4c1485855aed820f6405365dc65aa136559dc54bdde735))))))
(br 122
(br 76
(br 129
(k 7 11 0x26c1ad5a5f8c91924fb05373719e5b8b76499a2cc59b3daa8311e5f8bf3b8bb7b8d532467992609d4cd23ab7ae848c7b5d966d530460ade829528e3d91ba99239792f4e4b78e87b8ce8f2729e852a865a972fe9e1574aa5f2330682b909f609921ef4f19f57559538d8a0b053112acf0d54793ef72dd7725)
(k 7 11 0x4cd195144ccb388cf4518bb26d3e4bcfd46d7e4756f3104eafccd17e4db053e13ef719eb927a27d7ed5598ab93f0b1eebb23666d743de73335ecd45b8bf2dd4a8a99e5985da7ccf668970b752a2a67d2c4895a25e024f9671b19e4fa6c7b92e4f8835baed7a0a14baf44b936bb17646d2e2ed4a176974fafc4d95e5d8bb5eb3c404ee4b8cf9dacdab21))
(br 146
(k 7 9 0x19ac10cd6aacc3e9aaa90b35299eb919e15259a945bb3d7233c8dacca96ac842b4f62943eb54c94d8c9558b90adaeb247d9db1c678cf5c8ab33c7541431e72a5609390c19c8de9b1527b96ebb6a89b254cf2ed9303)
(br 62
(k 7 10 0x2cccf141818ad1d58e23ac755828c9b8eb1d9ec113b5d84faee422ecc18187713e9759826d825990156ce467c658ed506b2edaa8da5e2fca315a6b2ed52304a32b42ed2e7bace72223210c135906808f740537352025daa666bd15a136c110156966d53f58e50606c9)
(k 7 9 0x33cd527c26c4d992a560852b05723544db255ac706b8884b9ae6a22321568771829f0cf51897d7582c74d833c9fa9a6d92272ad3f51b5caf4549722e4d5909392e52115a28d724dd4d7a15a59ae497b2481b042ce7264b56826f))))
(br 128
(br 89
(k 7 15 0x3348ba5a9aaf445d9b392828484d6aeb1415365d890c5c14717a2a429942415b455896751917669632ba9990ce6764e50985b54354ee354cd448d54d94154d5a41413ab128c7b3b83ea8d124d89d5f8c91365f8cf274ee9990b545189915ec990ab42b642cd9dc9484905a485b864ab4d5a3c96431b)
(br 86
(k 7 10 0x9f4c59325064cc64b0507b4f89932662d51256489b6ac54b2a4660a3a5252129333828f32931b8aaf48a88ea2af313f255590535482c8c24ac93cc542c64a52e3a5160ac14d858c95151831d24b0522abd136579314a848a5d7ad55dc5c42c7d5897a4a67256c27299a59eca29330b1233ca6daa2427b132485929b2ae4ac7)
(k 7 10 0xcf928b74cc14325466088ea82ab5b9e7171253cd2145e0aa924ac726a1214bcd44d4eeab1328ba6de64144dc5636bd04ca6cb9608b12644c93e8bb053a27ccf668991769d1322653a66c8424b3b5194bab9e7172164950b5890b8eb1daa2769913757136f3252989534259e8ac6d7abf)))
(k 7 13 0x31c8198eb98ea948e8c77eac458a3679af44f97a818ee0bb81b3d2e63b541fa79c0e3a42c9b28a4754a8a9ad7a4b51b3f5451719ec0c96ae32131daa4bc5c97af313b334c7418a2c2c9b2ed2ad59a8a523a95098c760663ae49793e7995322b1b42d6ebd13e29485a3acf5e9352af1d81b36ba9923a4548ac6d7a4ecc716267af5036ac248e8cd889e604ac759f4b7e879aec15796a0d9f4b4edab17)))))
(br 95
(br 128
(br 106
(br 139
(k 6 10 0xb58975eccc0d7731476719ea19a867af4b5a9aa12be6f4b0812645dd3e631b12e16d0e99822506225665b26cae4553111550a628b26dee2bd76162599b450b34122509a43492299a68999aaf59f3b)
(br 144
(k 7 9 0x5ea2aa68b316667dac9da674d4584ce9a791312857a6961d242f61619ea19d87aab49d2c4334f65999ea1928ad2743cd2e116bd67a85871915b1aca2a9aa14b8bd4eca18a89dbd4a108b358b5a2d42bd678632ec9da8b799891b2ceabcec9da7d6699)
(k 7 10 0x4952736a3b091099dc649ba4e46527496768dacc8a898b0e3624e25e671d46c4ce3a98c553211b4cd03152662ce3a2ce4f3584833d1561a1226467b0ea73722a2058628e13358caf442e4e17a7a89950c745ec5666c7)))
(br 94
(k 7 11 0xadc544550a456133b2670b26a9082666a6b8e91d0d64dc566626acf4845893f159da2ef313ea9a2e11f4710ad124e1ad6e43d4d178a89330c266aa315a29f186555311ad3226c6b315a353263174b8c3133211554cd4c29f1d98c5d9e4a4d142433e76992428484893f3d68d6d671b)
(k 7 11 0x20b1734468a428bb347aa5245e3a0cd9dc5e0a45d9e26b0945d0547562c10adab499909a25b89d2b4c718ec128460b156213a56a6490c145c98a66b3c4e95a1b43cab58ab19dc9418a56b0c66adc2cd5ab123a99908b11631515a66c74455262c676a7c162e314499ea66adda31b04cd3a9f60899b0c8ca7d8a1329513ecd908ad22ac56384753ecd13ec5688ad17661962c50c18eb362ef3)))
(br 122
(br 93
(k 7 10 0x3f454a06b92168da6646c62943334f8abc6e06c113281859c4481a659a60b3c44415a9145a672113e59c6e922421f66a9721c2ce37258c91d2171913f1b40c27cabace8e4c5ee27e6624a9eacc9f8dc8532d5)
(br 103
(k 6 9 0x1aabd09966903485aa40d7222a9909985bf44ed378cb55115ea0c222cd45850a2daa599194442653394a4f0b5e92581a44265aa59a0613228d86132b745cdc5766f0b2164d91145ccd7b1d)
(br 98
(k 7 12 0x11942d1b1665258f41111548c12b51163ccc60b4485a3646d113f48da2254a7c3ca2298a429491b42c9fa4ab6662428abf5a2bd01e64227e367da48a39ec569ac5ec2e32d52b64b915464d50a55ec466e2523f57b15446661d48a9374be32bd15b2985827eb6ad05ec85350ef29add1e36c3)
(br 123
(k 6 8 0x3448acec266321f463ccc81a663ac109ac76661a2a59dc944594a638c727d826682966e9930d335ec4427cada4881c74ada6252c8532d5)
(br 133
(k 7 11 0x2dd7a3f5a28314a6a98e262994cd7a2dca568a443b916262994a606ad0a5609a21fa889e5195ea7c6194a1fb034c84fc6cfd6884cacdaa133889196a845cddfa8307ea2cd10e241a666259a448aa361e471889354c488a2b497ea7d7a9d18253c8da948eb06061f4d56388c9f4519aa4a5fac322c3e8fd61a948da227e87d22ea663c557a06d4be2a8eadca391d5bc6c8eb048ebf5a275)
(k 7 11 0x4bd1b61af48db444a8b9638a12e43da36a514a8327c5ba371d6885bcdc6891663cbc979a33b4cc2b6a64fc6d7b150979068ea648db0d7a23a61c6da20b72b49990cbcfd1a24457b3b17a27da31b8a85284ba2dab211322663a2ab2f24a60c751b52b446a8aabf62a24636888fd12f4f8eaf41fa974595b8da7e669d))))))
(br 140
(br 155
(br 121
(k 6 9 0x45cd12b468bf41ac9b7b88e94b61cd59ebd0d614b618fabd67b5452d5b6184794b5b4f83566b090f75299ec35e861d2d3b81a2e2f4514f7a6a95a2c5)
(br 133
(k 6 10 0x116bd1a2c10c35ec445e9f23e6960574c87761be4ead525e294cd608c31453eb345eb16229f1aa5749896652cb451c55455e862a8b4d35606ad2226a9119a9a31d)
(br 157
(k 7 12 0x6aa7419d3e6ab146a91526d3a2f45e9664fb54ad588ad28e56a944895ab127c51c5c5e8ad6ac2460b458a570d53a8c548892c5435612305a2c54f881c251756a4c315f22c4cd316229289707d279d5aacf)
(k 7 13 0x2f4c517a45d8b111172e91744b548b89922d7a68bf46292d608c5146bd88921186f925aa6c5daa0a14cbe462c5c45af4d17e9d42962217a7cc459a4458a3e433d1dfa9106aa4c49af62a335117b9093446aa6d8a9f062ca62e16249c543154a4bcfd8a9ad7aad18668a2e3452628562294f91f2c17b8a5334d52227e9aabd67c7409347a6d8a2b65218b1130445ab5ef03))))
(br 173
(br 157
(k 7 11 0x93b5427dab211aa8ad3c5e9aa17af30cfab8893158ed59ac2431e2a13a66a7d825b9e6d1242484c752860be454966cf145484c7a6a9479ac58a2ccaba4ef90da2953a3cc9f2ecfb211125885293e7d62b1daa33c911aabb0c1355769f668bb24ed52c462962c718a4c8b3588a13145d962b36ac855b25)
(br 141
(k 7 11 0x2f67a2233d1219ea4b4d17a79cd58a9f079c869a31662948b1334bd18a9f0d162bce6a770d1aa93e79adc2a6bd568f922a3467abd4fc9c7ca6a33c88a644b856d7526bda98d10d590af5291420b67d2f4cd3a8b13344baf523353b892b1490a6a08548cd5a2929d46aa22990954567a0b6959aaf53e355291a3350b15693e48c956747)
(k 7 12 0x26a53433af642d50bdaec442a48aa12bd3455e09f85af45e93f4b17a132bb318a69e6c5222bb4fd5cce216bd3444c91579c852e4548aa430b5b86a97b1542c35525798aac557ab11351ade65eb158f2f0d57ca42848b719a8eb05a327)))
(br 167
(br 157
(k 7 10 0x3547c9aa9d12d5297a31daac519a628a52dc5baf45eab62a20cad6ac2c314cd7c8cd4c8ad5885cc540db2d6095ac526a7c966cd5292124212e615a4da696aaec52848c94c13cd8a2952918335182f966848c6cf35e82ae6daaa0c81bcc418929b52134aedaacf)
(k 7 10 0x3565abb176136f37bc0c3cc5d99e62bf6534b063d2cd612ea15dcbc9a89ad249092143af5aa4d4d55241f24b9d5164d433c553ebd97c2c40cb2af662206d521635af67a9485d86acf59f4d19e59ca6ae4c4b31e66b17b0b17a79b3d6e25e2ce534925e94af42deb2c54cf5e84c8cecf908bb33c7e97ab17ccb68f1b))
(br 157
(k 7 11 0xd524a6aa746aa4ac522a628c52445898a315aa83599291e715125aa9e6c54d95c628f34965215b253ce2a9329a2b5aa4bda30b0cd4c8c579852b14cd60859a94b15693d20659c24819f25995a484f92ce8f2545daabb16e1b5316a946495221f31149428cea33b568e334c111e33b557613584af45eb55e6cf)
(k 7 11 0x3552f24f030fd2eea23f4d518aa3a39111aaf39a852c44519e6c533420d8a33d2afd948d52dcf733c488c32c4d5569ae4f4b0999685ecc5350ae43a120cef961cb5aa0f96185e98ea54ccb62227c09566a7e5af922ad1132a6c845b90e339354c4f90a34a96341c553ebd17a4f89f56b1e5f0b)))))
(k 7 9 0x3e576fd15e509ee26576cd09f7c88db0cf34ca742744ec6df2414f961b1419af33093b1066d8a84da37154cd3a40c2128f2853e2129f1ede73b7b8336133b40c9389fa3c6c1a49d4fb049d93b66a2e8dbcd8aa5))))
(br 89
(br 128
(br 141
(k 6 10 0x92cfd49042b455a132c9345ea23d5d424d15e867c94996acf449549346ae11a58c945eb4522cd1325b97aa484bbd44f5294b9293baf4b768c14a3882af5a220a6a9ea774c8993456f21)
(br 133
(k 7 9 0xd142b34669a2f51a24d4f55e87a9a2b71a25ecdd9b3918a2551d23268cd57a59dea424d166b045ea3a277679088eac451cf46390f6718e1ad5e3b83bb3c4eca687b3c853213593a769bac4cd05ed5e6a4d64693d9e12d5)
(br 157
(br 106
(k 7 9 0x494b5a4b15036ac436b34ab9473592c6416e950ae33cb6a3b39194959b0922aa299a17667d14584ad3fadc4385f678cf2da8ecf170b7b38690d2b113e4396e7912a56b264a0fe5319f1914628d9e5ba2cbb2baa2a6b378b8b115cbb0792b90e3bb3d3321)
(k 7 10 0x1095ec54f5117429eacd242344ff0517a2f54617b3558858c659a82b04232a39a945669ea56c56d33210569fd6f1782ce4478fe3356e6782dccfb3bd4ad4c8a34f52103fab62e90b359213e4649b51b1490b34484ee4856ead5884f91e12a909a27f5bd9e0b25))
(k 7 12 0x1ee8f0776ab3c2360a6695a5e9ea3d50535692b70f71fd1e334bd08ba169a8d19a7ad056eab0bd3551ebb19a1fccf6a867b557a3052524255d9ed54dcdc828bd3d42c49abdd7a66c2423c66d5d7ad1608f55048aa0a4e5ead15b8bd24263aae9950455d6266c25aa19a63abcf51a2354b19ad5e4b5b))))
(br 122
(br 167
(br 141
(k 6 9 0x7f2f49f17a2655a2f52217b0b3153e42cc56485ca644cb54649aacd0fa265ab215da5c8598a3544c8952a47ea65ab3d485768722a4550b4c866c2da2b7)
(k 7 11 0x1ef1d18a152d55d8d5678c519a1a47b488c76ab3c6a8bd19a90b550ebb8c828d923256e146c963c943ebf62b3b03fade2a3558a0b927a995bc7427e8b5bb259e08f325fa6aa5d77230cd7e91d6a8d50fd94b346aa8d2e17ac105caee4694bf466976d54383567a2732966cfc28294a3a959fa645499ad15b81f63a244ad94ce5ef0b))
(br 179
(k 7 10 0xd5157270d162911494c96783550f195d89f21c2ed0e8f12531d924fa8c1fccf64ade2b3b1ee19b2567892b3c55bdd6e156f74f9153dd5a1ee8f2dc5b9467e8a30feb792c559221c3264a7e9257ba3d77231763551156923648ad294b711155a52c9a086a85da1dfa952e53230491bf5a30b)
(k 7 11 0x5bc5433cb7928d58cb345bc14888bb1a29f33d323155a33d6e33cbb6ac84266ae7e8a93456e6a919668569354cc642667f1d49def0b24e305257b91911d92bdd21ab899243412af250910bec97bb456f232423b96e49c772de4a27c415824ca5c4893e772dda31b)))
(br 104
(k 6 9 0x17b213343348dcf57abb09f8d9fac514a3356e1765bd349ace57af705794aad13e9d8a82bd5aa51f282a7c84a36908fd2b60ac9628c95d856adc4d9769f15a5bc0def25)
(k 7 10 0x11b09f7cbf48da8e26f032f55a5d81a46e1fced06d5162147378889f2ec5dca5fa09fa3cecbb6ac5c4f866cd636276832ec27d62bd17a2f562ad6ac24244f65593e2ac448d223cfd236a33ea7df2122669ee8f11b4893ea315ead528a3a8c46d0e51ca367a449dab44ec57b793bad9eea3a7d621621ee8f3b146609629f11214aaf3c962ad13d43aedab25))))
(br 155
(br 122
(br 77
(k 7 10 0xc1314324fa4c84cdee9f61aa427dee8099e1ee8b30c7ea22cf5c8245aa7d30d8b2105693ec1354c37bc0c294979fac98a847ae4c18eb4435602355ee404c13f4d56789dc0427e469dc547b91567dad3219f211aca304599c60a7e4681bdd864548abf427e2ac1688569924fbf451867b564223ca17bc749e9467b8c52daa190c4666bd)
(br 65
(br 133
(k 7 11 0x619925c8c930d8aa916e3e8b72e5330315a27d4613ea30cf50b54ad3e856a7ccf12a5cadd1607f50a5e2859a9716ea50cd28d42cf4c8ad354509ab3d09ac453f2f33586bd0af7e90306d94a2a8722a50a62953356ed1)
(k 7 11 0x649ef111928eb446aa2a33622bd0d1314b93d8ad3546199eb919ebd45c8416ec35487d1155ba64c35e8cf054c457256b0c5e99eb74588aadda34b1722e4c59088a88cb559e8b5e8b92f4498feb768cec629ef03))
(k 7 11 0x314648d5325164caa44747ec54808ad888cf4fe3a8ab0e9619f1119e80cd516264c327f4b0791aca3619644c8794bc4fa8d873585af46198a7b8c12f48b172990b92b4f2252ad35b0e17031334585ec0454b247ea7e764047eb269622c5b9174b8e91512ab714a4e5015ea3ac123a5e8af64bf616d1)))
(br 104
(br 77
(k 6 9 0x12940423d2952bdc4ea031d057b264a295823dcb91427bb0c57b255b1511564bf413f15498f37b87bb04f380af452992057c8593255689f608c97e852c951713e5e8a5498bd7bc65e6c5)
(k 7 13 0x2e4bd22a294bd628326769f2be4aad11962a166497afd0a55c8f7335864057a2329f62bcc17b312969da862a0b2cd8091d454fd85adc7993d27a66c64f71fa5ec553e22abd8091540c4552662cf442526cd3dc0fda5c5456b352619aa53cd8a7bc64476962b5ee1e657c759b013d850a765ec545ebdc19285568b766866c75155ec051630460b144ac75153f6168f))
(br 128
(br 98
(k 6 8 0x13f3b13ead09f9aa328bbcc2329f5795a29b195eb5454919212d55ea3c2c4c35491922a8cb557a35642494b5946d53ce2e9b)
(k 7 12 0x2a52533430eca53423d9b1d4556e0429333f23cd623d1610a4ccfd371d061a8d1e2552167cd5e6bd057c9592474c9142358a14588b9d8c94db56422772519315354928af285aa9b8b861d94799860d647bcd2b1d14b35c545891d85899478589329723cd60559ec642f8574b909264db1d133154db557aad))
(k 7 13 0xf928e3dcf69f1225690b4f9e67d1e64f8f35e89a952bd6ac2415a799ac6ac2e0628c9f7c8a31221e491568cf56de66b5eb0c1096aabc67a8c11148af51ec3212619ee9627c354a55799e3e4a50f6b14fc9440cad2f5ab0945e7635440c4b99ebd6ac242f55a6ab0e1633c56cf73da7de6832226a89f0816a85756cf75e9f45e8f74fb0d5a30c9f186bd45d0305299e7d5e8c381bdde69b))))
(br 128
(br 94
(k 6 10 0x1190ad82c5c9aa3a8a8d182b047b8e2464288da9990834c55214244266b1962b54246cf3b9ee8bbcc368c50c5829b4c112162b3cee27d3f4382b6a66acf50515b214b834c851d45467c162f1b)
(k 7 13 0x6090b1734431d566089d11e8d09963cb433e2e68a15730508f1a27d82860c14103053f8d6c99889f22e4c58ec942942ad18e31d42d5092a4233cc9182b13e98677182798c9182b13ecfd521256495a559dda22c42a4ef050ee6ac84799aa41582874f8c133cd56389f3547995a6091b6a8d542d2458827e92536aa845189f5689aac58227ccf19e536acee2ec5))
(k 7 11 0x6b18e494c13562ecf1aa609faada7c90a064857a2f58e25c6ab1cd67bab445c60a1d3e2b48bbf57a45c5ea5c876aaec3b9ee21d3e1dcf75e8773de063de2ef30c54f84f8a964b14ee13e2a59279b1481aed0e3152913f158b8fd2b44152156b158e081c155ac30618f703568c530de6a57b8c322ebd13e2f55a14a5eab4f335b1425d863153e45c90a5c7ea1d7abb1e64bcf35ebde32d1))))))))
(br 123
(br 101
(br 121
(br 102
(k 6 11 0x8ec044c60668c94202c15e85696f056888f0aebf11eab2dcc181c7c23b3347d6e0fa5cccd09256d126e978d195da57a2066247c4ae663faf40fa9b24cfeb16092f13647a56ab12b3fac5f30d)
(br 92
(br 134
(k 6 9 0x2569bade8f1624dc7c8a2a4d2f2b127335eafc1526f478489bd2e588f923cc708568a5d2623c99916688a2b455a9764cbc958c96898209b9dd062b1f)
(k 7 9 0x1112562de0663c748ca568f91e7caf48197a2adf2444b13e64ac517e4792b486022662fe42890c79786f17c8f99be64a3443468a504d190a5c81a422dd522b48d68cc468b063f051418f88f495f24bc2667656e831f9087cd3c9712a25532212935eafc4c8931bd7a275928f9585f8bd47cac47cbd8f15))
(br 132
(k 7 10 0x9d8fe97858cad930d0a6c35624359221ac968ab48892b7c90d1252ea227f588a910e488a947c3592c520629eab14d3eac44bcdead6386f23c39b1d52256ab0de47aa5f249c23cbf95b1e02d51330bf1928f8acac8ac9e020a14bcbc50afc26e97cd52e18e4ad372f8aa3e3211e5fccc4544abe57f2b14256860cdd3624d8e1fc914b8f9454a947cbe1abd)
(k 7 10 0x206d50d14baf486856c15a21f32b20b1f6282a4bb90c1448553156aa6c869031332b4b847c35f225690a07016a82652b2b3e48fc0c14e9558c344565681b544cd2b2071f8084bd168f8c82a52e609f33386af5371d))))
(br 133
(br 95
(k 7 11 0x40cf934468a1acd21ab103e9331d4aed216e4ad26b928e4ad267d8a9f244cf9454a387d8abd62234447c642b4913e9a30d0998e8b7488991267d56bd69abd04ccc58e4c4a17c8c72528ea06974c5ead5)
(br 151
(k 6 10 0xb723cdaa929deac91a20ad4baf43695253b2498addeb0315a5e8ad8685495ad515abd7ab1c66a1a20a13ad186ae44b9523154ef56481f4e62fa5c8f21c2859a455ea26a8aa8450a3e12935e9ab2b)
(br 167
(k 7 10 0x166bd094be59a27a5088762be5aa4acb38e8c915a64acc3f8de2c4d50fabd43cae2b1315a15aa6ac58a2dd9a17268881122304b343cd4b784a3d7b190ea8ea5215b0311e4a53137aa5aa11ea90feb32522cc59a567d47aac478fa2af2b549a2819bd9207d55929599fc0ce2db24fa2041f566c93da3c4b895a3c7d60a2a0ff2b24f3559a1d7a1159484f98b442732968acd6ef5)
(k 7 12 0x55b24bd8684c6670d22a5ea0ad15c8d513386ae63a1375ec661221ac903eaad92c52ae9692b8a932435152bac53eaf45598e4f5f2d5898b923a1d656c11a2b710954895aa4c798b5449cee2ae560914cd1d66c9282a6851952c12cc9ba8f153e8abb054d45532455a2bd7a893b4484c643543ba32bd84c4c5e854b54c92769baf6122cd034c92722abd166c968bd6de8f))))
(br 91
(br 124
(k 6 8 0x2e4d54648a9630d1726aa323242f4bf1d86ccc23b5f53cbf5e8a124a2867a916a9314e498d1c5fc759b13)
(br 130
(k 7 10 0x7aa6213b3186cbc668c72cd731f092b44c7479219892117266b4447572c78f87a9734d1a33186cec1170d2248698e235a3315c82fd170d0869ed5ad166ccc92a1a9890d0c92b4a254aff319785c8ad66cc63f03)
(k 7 10 0x8fc0489c848fc0c24d2b0d12f86a06f50c78ea2a26297a3ec78488ec844495a8eb1e263d52544d1f81b54212b98a8b92f4cd356263363218ead35447d66cd929130bf56d14a74961a21a8f4bc90a1a6395f59c4deb11)))
(br 85
(br 143
(k 6 11 0x2f4a9a76952b42b58e4563ad518a4ac3f92ec93e9120f273569721672b2b59a172c94c4324debd31c54a4263c9677051525e8bd31d8259863cee2b11)
(br 71
(k 5 8 0x17b3344c6a83d69f1d82cac3d5136ac0c257051ea95b55528692b5e88e993130c537cadf33b)
(k 7 11 0x1331aa17a629aac97cc4c898a77a880c752b44daa18e3d6420fac792ccc3ea6225c8945444c958b2b8293b4652b1aa6689587d90b258b137cd3c475113e41f4c98888ea6df30d9988e9f4d53e6260c78e87a94792b1e0a475f3331ea17a7d4c47aa4a8ab14b3829f32b18e8e91d2847d334d5256c57cc4e9e7f)))
(br 151
(br 106
(k 5 7 0xa931d0917a63a131525622515638bb7cc94484c742662f516240cf95d9ea87)
(br 100
(k 6 12 0x5cc544ac6295b03346121a3155cc7c568a92c4d14885e95b0905e97cf925e56568f968ae5264244a916959a2b943c34688bd45886a069756903256932568f5490d21d4ef5)
(k 7 12 0x3145398f1f0cd60c344652b6289b4acc729c95a1229c45a6d2b66a1e1af921a22a939590d5d84bbd447c2fcad2e935689e8525270956b045d95b150ad999830d19a62c642b5828abd6222851909b888bb4450e4acde244bb08f1373784c741367f23e132b49c35f2bd)))
(k 7 11 0x10118b2b434959828aa22bd17251962c9115589155eb5458a5686895992c50a7c56b24acc93eaf4d589be42228ca3cbf998bd153053e416293ae60abf95860c351f25660a2a304f50ad8ac7e22bd21a4c5158fb2417f054269a25690a3f05426622fc5e91d63c7e2ad50a117ab15fbe67693))))))
(br 122
(br 106
(br 137
(br 145
(k 6 9 0x29cc305da3cda48c94152ab4787d2841b5828f1414794e84b153f2b16e08b5098a5f26d3e44480a64378f24cd0495c251ebd14e18a50936bd3f8559765e9f44d96e61a842f8a754b153f21)
(k 7 11 0xab2dc5ba3c2dc8f2fe064b447d346196ead63a948f91e6196e176648a15b9873f3d8c919263aac40cfa13e6150b0c5488fc0e52b75285596f1f16e8f1034ad3fac82dceac79ca85831d044cec8eb058e2fc54a7e4207d3d97650533113259da7c5494e23d16b730e7f110c1478529828f0c396a3b3f548c14fd7a087529828f2fc18a8b30e5a8ecfd8f0b))
(br 143
(br 129
(k 5 7 0x60aacb704fb05372f1565d91e2acd62ac48a7c4fa642f52a50602929bd3723)
(br 132
(k 5 7 0xaecc55b9db1c5393e9d84aa3ca712226eae9f91837a6c5498ea70a72588d4da7e5f2b)
(k 7 12 0x9da7c35af46495b13e559e57a7d0c16389fadcc754c942ecab4f8ab63a9c314f6315365d96e09f2b4f65d89f253234dcfd7a27cc515a4faf4b72ee420c99da7cb715264cc48e992c163860a7c5154f231264f9293254f2f95c146388ea7cb7a98ab2dcbd1924fd329ca4a9f9d8559764e6564d4306b33f4da7c948914ce7223c1fd3e9b4caf64701)))
(br 149
(br 133
(k 6 10 0x31c50b3c17ca925454b255a22d09212a9628994257a2b58e8f1565d9820debb30443b15520df3f4bd8ea7)
(k 7 12 0x1bc4994f55a3c3053264a7c2f542cf14a1369f9199e18e9f13e2f65e9b13e67a842d32333d7a2646d608cf63a3e3b0302f4df23478752245e977234f8bd978bb2f59e13e55953216288f246ab08f55a46979bc92a7d5a27c6398262cbc378649f4324be8f3153f2353c142ad3b48d1e224c523c5fd574d8c5539670c54dd5d1f234f8c12f4c5052a6d3e47ab46398262a9e5e31cbd15652b159f09))
(br 95
(k 7 11 0x4eca113b17c9b4f8bd61ccc9095b31c948cf5ad024c5332199c142773593c244f97a142cf31c2b58667af48489b56cf29f99c444ee4e294a7a76cf90892cfc0d6a52859f4f8ec0c948b48834cd3e3a26aa4c2456ca419f4f4dd331d5e82955b294758f0b)
(k 7 12 0x1116090b618c722285b0d5a24311628bd08b5498e5ec4433c93cec9dc8d7a63c249da4703045b155226456c257a21d8f0b478c719ebd06793ebd91c24608ad33d8e07d67ccc91c257a17a7f33c9f61c440ad3fb0c4258a9f91c0d373725e4458e18e31cc590c15090829569fadc46660fa4793762c24a909fad976262bb82a032191894b24bb0ad2493136837ab5224c4a18ecfc8eb1e16a7)))))
(br 136
(br 94
(br 137
(k 7 12 0x3ea3e8247c56936425667f29284875aea3cf7230519f4fe47aac2cd0e3f854a2c9915d9f9f51e28c948549d4a4a468e8e9ed7f0b16656454d751e2457e1fcbf23d3284adc3c847b159223cbf31c9b4589b14a8f0a93a8c9629f41dcbf3c99261999330bf509664dc845997e4d9849d4c891d26129f050aec3fab67e27e1dc5330a84c507f91a6d3e116ad27d7ec3)
(br 143
(k 6 9 0x13e9b9da47393242ec9b9188f0f6bf26e769905fd6c5f3d95624cab0a9388c24ca7d373309a54d7309)
(k 7 10 0xcf07d9f94993c2c4f5724246793e7da48cfadc8c2133ba4ab62771d4a4a4c9e1651c09d50b0c4fd42cf8ed6e66bf14185867c9d414590b4d5322a4ad2e61233c426769f0cf13284a7e4f0b1424f87b22d5ac35f88b31c9f13e848cf27d872313e1fc8f0ea294c26291e9f91861a7c8691f1d67ccd3737)))
(br 100
(k 7 12 0x15685a9c6191f23e6610e20d3e47cccc36282ec9eabb0b3692242c8b99cfd4ea9041a7d5a6184f9f63e13e47a2c4f9f4c38989f93f1310b4fc9c27eb72f16e55c7d4f0d11f1168f528c347c4fa1261c4d5a42d1347d4ec719e94949938b38a097cfa11e7d53d264648e3e27c93c344f8f647cfe26b3)
(br 97
(k 7 11 0x1533f4bc4be1a4359a4cd234bd8a9f23a56862aa50d31e5e21ac121ab931486ab4fe2e46290d5ca0d9e10d5098b0b10e5099a29a8562a9c67a469b4fcdc9aa5221b1d2b666bf08ec3456b1c8e98a2dc9ea99f9214357e0a99fa850d33490b153f13)
(k 7 12 0x27c2cca7a9a464ed234fc7c8698e43492b1e265f85d9b44fc354e27c4ccf50d4744ca7566424a70869533f8997e8b08b89b1c4788ea2d0b9f93952cab8facd7229c539724e91a40822e7f25216a748acd9ab70a56389b4f84d91d52b1d722670d2169990b4cd9a62a7d7e2451d42c1432566925424995cc8d66cf))))
(br 130
(br 146
(k 7 11 0x8f13f8fadcc320695c8c47c8f4a88f5498ea50275170331d1ecf1236789fc0c8ec8d6eb30ad6199e2fd6e16ea72b4bf4f92306991b3c4e91240d22b759b342624db0cda09d53b0c8fa7e6a48d664ec568a333638bf17e4eed25b23e2fed22b6126d276c78188f16647a7c4752a4fb3e56c117e48d664ec9daee3e262a72fd86d1)
(br 96
(br 143
(k 5 6 0x6f2469f1775384fcd646ab13191adc358ad0c29f4d96e29d932f)
(k 7 12 0x4cca31924f97e1b4a359c2c216c953c3413354cfc295866496f0d24eb3ad89920614ac32acb786a9c8698e81a3c5bace9f1d0cd3153e68868a7c4793e3fd9d67231234d96648c49c2d1e29c24e3a85a3d92474b329c2669a476ae14e5cc2e9e8f5588093364a3c48efe16cc747ce49898a2a61a0862fc2c848a7404b72347d5d3e1598ea6c6392ab917309678679728f26c17ccdbca9e5f2b))
(br 151
(k 6 9 0x16e42d924742e4a986adc918c78e8ad2de1ac9ada9c23d7a24c4f926c956cac099569ec9327d3615a930c7569ec23e769f64835ae4a710364b456f1f)
(k 7 12 0xa7a0652cc98694f56c23cb348c2da32710913eadb456723031c9f61ccd2724e30c51b24b7a7c2d23539270cf9388f1fc4a4fe4354919d22b70b72f87d67a8e9f0b1465756e212b7b3c8d6624c2468f46aac3f8ab478c937c2c48d92998a584a7e5739))))
(br 133
(br 151
(k 7 10 0x13ec3252c9063ce429a7c3e93284ab57a19e8b27cc764a3c568994f8c16784a55ac90d12f8d1388cf4a972bd47cac3442850d60a7cc79c863d34994a55a40cd12b70d5b90d1a29f93181a569927a6690331d2b56ca592a7)
(br 96
(br 166
(k 6 8 0xd12cc4354e5fa942657e4354e1a49959c74344c727e260fa4761b3f13786a7d4ec313e14ac727d1e204849329f5fb3c5689cc4d093451e11e7d09f89a6566bd)
(k 7 12 0xbd11f3744c4f59223d7a8682551ebd33e6b2b0bd256cf9ac643f93e12b4ab3c9f4193f1564ca1a9f5393718f1319f2b478bd11e9959c744f9a21094f98ebd478b72ad03192953443266e9f31d4e14a47cd453855ab51ec90d11f6aea7956bd958953441f4fe47af45e9418690d8ea7c27c8f8eb1e260fa4cb24a78d11927d3faf56739))
(br 156
(k 7 12 0x31c8184b9bc7f0ab45a3e1a4dd2b44d3e1fd6629cb32268f63b2425c7f0fa1e4be9f898a79fd6653484a4f370f74f099289190eb1d3ec4d1ebd06393ec933c5299ebd9b852c34d109f86b244f87f23c52a469f3eaf62607d89a9ebd29ecf59a8c4651d9f8a529a94b469e3445f14e68c9ca08854269a8c85f4fe522e4bd8ed3d66344c711da7c344291d3f92d4892d63cfe26b7)
(k 6 11 0x23d0d21a0752457a8b31d1eb93448699a49d2929f3168a9c1171d8699a2644c68ea56889910935c9d295eafc6697a2f498a5ad1a382457b092655a2449929e9fae63ab3))))
(br 103
(k 7 12 0xc1109183014daf4425365ca4a26c97c55250cd4f89b5ec25832b16e324adaf4b78488d3364ab30bf81966425922cc4dcbc8497eb75eca49c84ad372f4c8bf5b846951574694acac52917032565e92b5992f81a64b75c8b729eb364850b1c9dc3455a66203574c84cc664a31c4a98e8f435732b133869154cd2595a6c1333b81afd831d)
(br 100
(k 7 11 0x17d0111e2b6b75993747c53cae5f1525e6895b5988b1a28f9b9394bd3b8f847a7c0c3574fb052f95c241acb39f9154258227c84acc2ae9f84af48f89f51b46731327656a0618f031470d89881acd1f08b59a0686c4d6e21a89cccc324640c819f50d6196e23f0331d0d55a9c1f4a75596eb36092b23f030c30d17a63a0630e1ab92564ad8e4ae0606bb0b054d86a9e5f1d)
(k 6 8 0x4fab428e264365e9b2fc4be062de26246a32dc5e93281cbd42226a314d89adc56d4e56d372f86ae440c9995b97c354e40497c366e4fc31c9caf4a99fa849cc3626c1)))))))
(br 104
(br 121
(br 143
(k 7 11 0xbd08d2b46291a56a7e0a9b0bd04bab68ac9868c92dc1ad2e64926ad0ad9ad2ebd1265ba360ab905c9ac3485c97d1a4fcac2349f2d846cc5455ca6c4693e3d97e2572f2349f4dcee0a2b32b25e9b1723d8b95f87b1a48d27cb94dcee1aa5094a3d762f4a54d8b74a4bd808c117260af417c711aeb2a58686b2b435a94529722e51a9b10117d76112529825b4da7e0acd)
(br 134
(br 149
(k 7 12 0x3147cc24cd15a126ad5cb244b8b95f84fb044fbe44bae536bd172274c54f88d14f438de304fef90f99bab621c6f5ccbc388c12fa7d361825ca1424d695665f03538536069db1c566062b30b2365ac5212bd085d660625ec751676b94794d0b617c9b30a7c1725d216b2a784b20cb99dc2c92935494ba2a3351274560be57ea5)
(k 7 11 0x1031fc9d87f1728f9992d22d039787f8ba94bd0a19788ba9445d4aa140e9ea721266896cd5866489793e90a6d7a2768b10f0b0b6284bd3dd6c85a9c22c30cf75b9789f9d88f27e168312140e5e13c5f16d3e9b52cdc6185cb360a24a96c5df22669da6e973e57a4dc534f61ecc327d373325a7c9334dc5c99a7e30e6e4d481c669f0b0832e69a2e4f992ced4abf))
(br 130
(k 7 12 0x12f52d3d4e13e61ccd7f2519a1bc8f2fd7218aa92b425d5ab964890a6c6097e62c24cd4f8a709b29e62c112e25f3153ae4c709f2350b6394528b035ca3c47a0627e5ac509f9089f1064b2769385afd4a26cbf17e425214da7d7b2b)
(br 146
(k 6 10 0x1872905397f097c88ba06f961b144d9315fa12cd0c50fe4fa0c478fe4fa6ca718b2b16766a56bf8488f18a9b08b871a2be58aa713b7cafe06a5)
(k 7 11 0x9d52826ceb379aa3c35a129aafc48e1226cbf9ac043e61224e8f2fd4a2946094b099acac0bf96a961609f2fe5aa53241f29b4f97ebd8489ac26020a72fd86f91364797ebd17a26c959390f6ad9ba3c4dc83a6afe5aa58cb1414b2d5f8295264fafe1617ea509f23d7a5fcd61217e95c5e02cd)))))
(br 91
(br 130
(k 6 11 0x2b656e1a80a15030668f64fcee4abf12340e4ab308d5d8246b92955a6b1ec66aed3b92835a94324d6b90a75db365f1f)
(k 7 12 0x47c35c4c89a3f1511396a2a9280fe8342a94ad3261a44cbf9d8668bd86a4b135dc5c0f65f1ac9c9fc9f2fe262fcb3095272a596c4d9a294bd15a1ad7b138a84e626bd0b9a685ed3ca717b139ca961b0b059c965a5e92f10b4d28a2f6721224fa169b136684fa144b5179ca9489af61af9))
(br 100
(k 7 11 0x47c45d0b27c95295471322627cc38b92d8588584ece29f42c2626f9dc5e5b1351b1425c7f5283fa961613e8fc5c30d8a1fd4b0b51c34479035385e8bd5cc5423d730520a27c29e62931271511549c354a09782a4d72ad958ad0f620a5b5388aa0aa7ab4d6a511549ae63f2f)
(br 97
(k 7 11 0x11514a2ed9a2fe0b2502fd3ef917f05928a514a7cb140a585a7e26bd9ca8c528a54d85f4944da962622a86a9c5e98a27c7f17b0d52c4e1645c4358f2f09329442c8e4aa782ab427e1643497a0717203054d8ad1254c55b051354c94a7c85dc164a80b34416070d5384dd5c6694b254348ac2c2949f66be42f8fe2850d4faf626c1)
(br 94
(br 96
(k 7 11 0x435052570b4787cc3536a50b3858b3095cbd173fa6c9a0f942c3aa7d1f2b20b1f4a8b30954fa6e030909f8f90d4151e4350509f8f89f9590580c5d3645d0b21682a029f59b34438bb8b8a32ec7f858b34550d42c86c5d3f13)
(k 7 9 0x898fe86a5c5290d4da7c14b2b4351e2953f0b08d27e262266f4d91710d4fc4df22cc18a9118a7d0bea54fc4e16a30975c90b47c41612669732b4790d2064fa2f1f02cae62a2e60a173151154993f0556cad372f))
(k 7 10 0x3145dcbc2fd2a44d3a11a5090b0926d8b25050936c5436260b346cac429132772546b145090b0d848316af054645988562c4c42c359ac110b45e1a25686ae65e14647ae42472d45d3eb312b4982753e8f28e7628e2ebf9291326a8a82fc9fabb360b2b08bb151a24d034ec94978932fe7628d578b8abc5c4d9064784ec957f3b4fc3582a5))))))
(br 98
(br 137
(br 136
(br 79
(br 146
(k 6 8 0x2b49b42481a2e424911f6928915aa902faa6464649b528ab27ea6c5d12c30d2528fa14a53537712a89d1f4a6a14a361a8ef9)
(k 7 12 0x4487b2fd7a1f55a48d173e6da46549117a4a32f966d1405f44b264226d4b2cc1514597d5a4dc8e2e137170bd5fc24c909d956a38ba26f213f56947178ccb448d7a2e264cce7e8189c952d51422fb0c53986488ad2ac56af4fac9908a894e61c8c53936618fb21187337ccf44fe5a2a4bf1929697e619990b5384cdf2531562fe76a38b89f85ae8a859394c5fa8d870d))
(k 7 11 0x294d53244251e5fc2c3e4fe3545995256b24244a93ea12bd478b11f2d510956922bd5f9ec5e9924953d6a933494f6136bd354fe35484af4c947a1c5389729e3e4e4225aaad3f8a39d440e12bb3244257a64ab51eab05da1cbe112ad3f9172f445853516bd3dab57ec3))
(br 106
(br 124
(k 6 9 0x31c7f2622949b92a3cbf22a4ac64cc69a14e9b30c7d9ea145593d908c32722fc8f27e76a592c0c8a89b2764a21cc39ea8423e5623d7626d3d13661a853ebd)
(br 139
(k 7 10 0x4dd5e47092af31272648c998851a6e461934114f6389f1367fab84f92b5753d473952cb4a3a626084b52a1fcc728ebb392a54a4aca4ab4ab9469b91c9448936518a72029b28cd2304a59c90318e3f97e0b6534f9472d4485f0a7939466f17a9f5494f17ca714e15b3b2fa7d934d)
(k 7 10 0x55a3c53c842ad1ea904250a495428f958a190a7ca685b4f93655b1c23c9f1f42ae6f54a6e822b2ad0be9f6184fa6c5695248a3e12bd25a4fd5253c9f94aa72fe4210e8f29abf6385f2128f0f684afd7b0b)))
(br 124
(k 7 10 0xc95e9568f1122f67a9f17e2fc854f85f8bf528a928646234852868e9f14a91aad1f250fe5f90d21b390878bc954a136959fc668fa5294d3a8679c9768f5593d2570d22e2054f4d27a10251c5e1b3928e17ea12770352c953ec1)
(k 7 11 0xbe1369f528599fc970be9f5e89721a9f6481be5a8f93b4fb24294de3fa3e15b3b2cd3ebd518a5929831716264863a3d7a2c4c90918caf53e27c31cde43442d353eb10854fb240fa5f4f909102649f51ebd56915435830b))))
(br 143
(br 121
(k 7 12 0x24b3b4f844525ad9ecab4793545c88a1a92ced7e464951024aaac81aed4ea517629f4155846aec36aad4eb917624b3b082a264abb4f8c117252a3d56cd17a2c42c505445399193960935415129f6693512a409530508d9a84496e0a9f13e2062e54b566240c4c60a2e45c9861b3313e54c944c5593f93f1729d4a9b)
(br 106
(k 7 11 0x125414808ab27c378d2a9828ab27c814e44acdea98ba6c2673b4962214ec98ba9429d568888f2229f9d85eaec5ea6e5e056ced8e81a3c5e87b2ed229d8e67713e538bd0b73b2ad1f2b0b62b49f2ad8e13e379d4ab416064dd7a9b9192332498c144fc545da442542dd754e0972b2ed3b41a9412aa5147232da6e2f09)
(k 7 10 0xa309b2e6662e62e15a5dc5613112764255a28309608b1967093d8b9424939721ee13115e8cd0e3092e426a52a3e7615b094ec5255a47a6e472514e4788bc255a292cd14e598e3094fc4557050a528e2e28cbb2127b97845e76a50a755ae48bc2622c9)))
(br 128
(br 121
(k 7 13 0x11940c2c4be26a98b54b13fc5c284c14c62ea71039285e9dc9b9aa1a2c49aaf633371564d8d553866aaca717a305629b3f905102334b9424da8d15654972c91155c846c5612bd0bd84b551e4fc17a8f91a2a60c2458982cd1224fcda4fd829b4f8b119a48c5ed653584a7c234d52c69e2c64a434acaf4d54d6129b67cac4f9aa2b4959224dac495a2abd8499a45d86bf)
(k 7 11 0x26c23e6ac1163253242f4c9568b12fc9b60c5ca7845d2366ac4bd30d5a48c58cee4a0a9a7a6cb160c14828bf8b923091d24d3174d9232065fc5d8617b3702b6765ea3d3e1568f26d9f2b06f33d362f49f07726d625eb3e562b4bd5fc5e12d5))
(br 134
(br 121
(br 149
(k 7 12 0x9f99e83254a726a29d3b0baa17c867d6562136f933d7a64c24478de564a6ab29b6788f29d92b91424f8f955841a7c3f93e67a6d62cd2762b234962305f27f0b69f17a60b3d3610954909acc0c3793584af4426b32d1521529b849173b4789ac244ed1e60a548b93b84a0c27cf99dc957e26aa694d5f885d3c71acc0d4ea5)
(br 95
(k 6 9 0x30c4f94a5898725041a9ea592cec528c32965a27ec39a8c32966317041a7d9a53d3b5286b2228361861a2e2c64a88d9d373314e2f49da961229a1ee234b0d76b0a33b91141c2d8737)
(k 7 13 0x1f26f23ccf295528c9054d65b3317a45a072f10a518ff170c35589f4d8c314aa19789ac6450cbc528b1326931740e9ea70c9424a5518ad4244ee12a54f8cf11152a7d8614ab914f4ed4a8b0a97c97a6494b094784263233c9f928b113ea5969845e94a4b4a94f96b4ed9e8b19e4f87f14a9fadad6c34d84dc947c96222c9b4f885c0d1152c654f37)))
(br 136
(k 6 10 0x92afc45a2e324ab53ae447885a3d3e6791759892a957e085a3d4a9f2ad4f270a72168bacd622ec9994e8ba7df217e8b8bf99a7d9ecd056a7e4e9787f4bc419369f33e6e28c52ab57ec3)
(br 96
(k 6 9 0x14ecd09a94abf14b2b8bb3c5f88f2c4a59585599f2581c1422ecd4244957f3b4f92f5d827e2ecd13f0914aa10fe379063b8a9478a55fcee56f9)
(k 7 12 0xb995b3c27ca59dbe49da5e2962e8582957f3b4bd3e0cf9dc5c5e8bd5c98617ab352c2e724ec2f64e96c2d1714e5ecbd92a317a648539bcbd14ecd1174f9665f94e6497aa51035397ec3858bd26c8ba4a496064b57aa50779c8a749556cd052c0d4e5fb0e0aad))))
(br 136
(k 6 8 0x3e4bd0bd3e51e79b3c28ecf3ce4b270b122e538a758a7df23e44fafc48acd9ecd25e3cc5e9e69b4f93517a549eca3678ad4bc3e50a56a7d4e49c4b8f656d474722e5eab44cc819f337a2bcd7ec3)
(br 121
(k 7 11 0x13f0317e17d4ec32068aa9a20c9b2fe5ab122a4266a2fc99a9e9bcd5170ad5f89f2130b47cae5a29e30e6e49e4b4d09f30e6e11e53c2cc333e9f3581a9426e9f81892c0d4a14b2f1bc40d4a8f33d722669b29c9f33c40e6ebf61be40528df15a7ae4454a54a97248ca54d66f09478cf30c97891cdd3e4dd9f094d93726a2952a9bc257ebd)
(k 6 8 0x4257aa3256c11826197b17081b054a4b43369aad053c0d9ac158842567392b57b0b0cf49cc39285599eb908ba7d0a4d427d4f4d81b3582f9)))))))
(br 128
(br 106
(br 95
(br 97
(k 4 6 0x48422d43170d622ecf45542bd14303)
(br 102
(k 6 6 0x33c84bcc8ea129f0a194a12bd16e304cf8e837c9456c25e7031471436b4f91f285314083f8b645ced6f17)
(k 7 12 0x9dac4bd0b794947799318b84fcad0345e76ad1212f60a2b4bd8b91722ead29abd8488b29b178991f027d331f116a19f9ec3591f45d76971179488bc7c2753f3b4ccc48197a50b3e3a91012d3284c753e55c9f2f45ea8e2e22e8112b45e62952628e9421431d9ea7c84af5e60952f5331d42450c5d9e9b)))
(br 83
(k 7 10 0x1132964c49f95c5c57d3f4f6272306f13666a7d825b81f647134758e851e63ce569322e48d17898c1246cd95a841a5761e72b2124762630536324b766c5d2a19b2b19aab2128988966aec48cf35d9233cc429094ac74cd60a6d3e4ac48d3e9b2ad8f1f)
(br 143
(k 6 9 0x1254aadd05109a9c745b93e4557b3b11d5e99266bcc31d369984db1e4a11e9f13703156478ab2927b4db1cbd84c8c5b84c63b133e8bb2dd220de9727d9a17a3b91a51c8d3717)
(k 7 10 0x1be3abd13b8ec0c9892e2f8bd37c5c638f330c799032f6469b3f91d2469b4f86389b4fc8c818bd8ebcd1f371926392637850b343ca6250a6d3e24cab0bd325564253f3b1925ebcc17a993263a668bd84c8d1f2b16e8ba4613f2340c1327f91af4fa45e622f455b1cb70c39185f8ba7d422dc5ea071d0995e8bd84c8d1f13))))
(br 121
(br 95
(k 7 12 0xad0b14aa6c0775690a5052b0d58915097589325b926ad1035b9624ca563a435211632b0994ac7e0ab922e4ed3224467aa51722a67a653627695c542153247c47cacdf1d5c8ada7695a5c13f3595b3c1cc9b95c56124dc82ccd86bd22e40c95091254a134a7c8ba125b986818e827e6695c360a17284c751f45d7acd)
(br 83
(k 5 6 0x1824ad1f64c34a4a4e2e6562e63f050b9429262570d29f1d81858c74588a98eae63ead)
(br 92
(k 7 10 0x12f2b26c31d625e92b6496f4f09dd3c86a9ebd959bc47505334bd958828992157b2b4db3c95a1a21a8ecdc86a3a474cf8288d4762b2b5e886af4a7c76068f042d061a17a852563a5062a2bb3f515418288ea824a97a6b5b91d2a50323a2de0a64c344fd238ea0a8aaf51f1f)
(k 7 10 0x7f19a9f23a6499a8f08ec54c94793e23d2212eb107758a0a9f66cac6193e21a7f27d621627f20a9f60823d5227c8f4cc744792b8ac257a9b0b120a9f132bd4d8948815bc74c91173bac48e92582a7d9b1f))))
(br 130
(k 7 12 0xcd99afcb3186598adacc2049f2ce2e45c5893f2b86ab59a45ca72cc46837c356245d235ecad733905fced6e1271711eab23eb730d124ac63c7e465988d2dc91a56856785bc5c619626793b5bc34a391f9196eb366c94136c74352345c22e53a7d9a33562152b967caeae27cb929e5893e9b16ebf9d866acd7a08d55c9415ac94f97a92b342ad3b5bae63ec1)
(br 94
(k 6 7 0x24647ae48bafc8b91789acc13584ace462cd358bce4257158b88a9f49b30e3a16e91c242563a8a8424ff2b9ac5d66c1)
(k 7 10 0x474c122a9290318e81b063aad0c1818b7305258bb3408f2de4ab98e824d4259903156599a5731d12a4757ec108ea5566b766b3c599134748ea7445c818ee49c752acd09548c4ae8b1766acd8245ca2c344283789f23e938bb352b1d10a81a2a20731435158b86545440952858ed355ac9)))))
(br 95
(br 134
(br 121
(br 102
(k 7 11 0x34902a1034a545b9da16b715a20542c31824263a25692a260a13350b3cc188a7c2562e95be452495da4b94b82d8f64dccc5ca132b6792b7caf4448958b8831f244cdd864ac8ea6a951f28ecde122264aa5)
(br 92
(br 82
(k 7 10 0x42d17988bb0da9b92cfc85cdc6194d28b118586f2543aaf53733037a6e668482763a1b5627ca0c9b92cec7c8a2aa2f99d86095a2ed74588eb452e2b59039290b16d0b518e94f2b6b218f3b12e47af69b2b)
(k 7 9 0x4cc8e9f2951035690a88b0c0eb0b548a7c2d3b4e90b09d348eb1d3e52ab70418ef252e90a22a9fa0c9727e93568b722a7ca4d2ab11334dd4f85890b3cf9456762448b9d461a153622f590b6848de8f11e42a6c2e95a42a4e56bd))
(k 7 12 0x2c48e9f258a54588f926650656b14ac249986f096679f4a7958a79b81a461b2ccc474418d70b8c8d2a745e623e6764cd3b23a9da6b2b29a8ecde12a50a12327ca443e68a52cdc33e327ca563a4cc9d8a5163150baf995a54a6885679f21354b37848486933f042a6e93330812468a9a8cf17d0a42c7b1ac9b52cdd86bd)))
(br 136
(k 7 11 0x22661af44ed33a48f2245f2274c1244b213799a76cf50b34858b9172a545d7a216cd0a785c9d3b2161d5163dc4d6e2267b112a561ab466889ab5625299ebb10b58889a7c9b97289c2c44d3e8b5e92542c5cced6e24b3b4cd9e4fd1315a519533dcdd871d)
(k 7 10 0x850ea42af5731d05eae61622e0a17ab98eab420640d4ab98e82dd731d6785ba24499865b92b67ae60a33ca32ddf32514a0b98eade0a2dc26d2a4ed2b66a7c8baae4ac419762853f259da95f233485a944ee2ebb1622e60a2e495335f21094fa3c2553e41a0b5752cac267570f99dc953a4cd2b1f3254a858677251379d84aa0c9f23e575752c759ec1)))
(br 137
(br 106
(br 152
(k 5 9 0x1869990c74908a563c2c2649d3b9254ad42f9147518bb06320e565d936a5ab90b22d6f17)
(k 7 11 0x444bd111424a55685d44444a964b3b0f917a7ca4516b70bd5694b0b10322e90c443da2abd22a88d255a2f45ec2d113e67a3e5031f3111f2c30bb4454a27d2b7cc5e4a7d23a17a7b5b8ad09f60c962f1f2222663a8b92d4557a2947b266424b515a48a7444b71034863a94b0c5ec2c6192b27cfa03ad1e4294b0d22f99e890c452914a60c5c3da560489ee8e7d4fbe64aa1))
(k 6 10 0x5cadc222c3216b78e845d6e22ea17cc7582a510b5b93161ab459856ace2247488a4b1761895294b7173117cb342e6162b5665149f0f65990b1ed4aad0b93e4619727ccf43ac668a1f4c352c7622bd))
(br 102
(k 6 9 0x96c2c0a52563b036789ac0df2c111d67c945157a7ca3e8ba0614ea54d54512251e8ac38582859e9f0ea4f8b914a718eaf66711)
(br 94
(k 7 11 0x9952c2e3a7122e85ae45c8589f4a11c4ad6192715ac352a6a2644d4be5c87d529373313554cfa4d4a5508cf2c4a129450cd6b6c38ec4453e562b71f05097e6b3314f3e8f92949b4ccac26c3892a5ccad4b178e93545c9a9174dccc9acdc2963a9a93542e2b2b8489ac5c05f50cd59e0ea7d22e6b52ccc4287da287d1ad4a1d4a19acdd86f3)
(k 7 12 0x12b5cbe50b3cc79830d5263c448ba0685adc8ba062850347e56f38e8f31261f27d8888f19e79cac25757679e7318184ab3c8b89f256561266b63bcc79a2ef9508f38fc7582a510b5b91747452c458644495c5481898d3e2e2e4258c725572a595c75e6ad)))))
(br 92
(br 134
(br 121
(br 143
(k 6 10 0x2f4ab1bc528a53e897a3a6b26cdf3309b4ae8b170deb71925291d256559374111d54ab24ac9b226835b454de2acfa8f11a5896e649828a94aa7)
(br 149
(k 7 14 0x2c4a514aa727e29e874d8ee6389b2b2a71364b8ef3f8193c1f452a2d2e2f4a508b52a1d36116a50b12f4a5acab6aea5caba9e5e14a9b03eab2a581a9e9e5f19229d4a2b4a59d97a6f11d416066484fc2a47f4f8e863d3eb3032baa6ab2a8a8a53d8f3b5284bd050907c9be2a116429d49d52d3d7a8f09da94774b89531c9d9dd2629aaca1d4f0a52d9173b479590772a60a84d5c7c94b3b26684af536cf)
(k 7 11 0x23ccf2765e9bc28497c0d0e40d1ea511e2965e4946494b3116e6494b331432f14b03a7a9c2952e116a5538b1294c714a2950e9b10352a9c9e30d1124cc925e43a94116a543a6c498ad6492f52a9cbe19288a74932941852630e22184c322d4a9b6793b44433e22bd19e933240c7adcbcd621e162763f33d161848b4da951f37)))
(br 91
(k 7 13 0x2c441a9459af41625297b4f5993f17b4f89c2c428ea22c33d168311641c654b1111240ca7c2d670514e2547589a3e17a6b23c1ae2f1f02fa151f9ca1245acc255425e94e9e15245a143ad6c93a2eb322f1f8cc742f6268f88d5992a4b51f2262751e59af69e20acd11347e729544b2401fc9d1711ad91115635a2b178f85ec5c52a9a1ad7b0b1160ea8b47d0647c529fcd647c4626ad)
(br 136
(k 6 11 0x2acc310b2f4c32997c59a26186852b54e3f0c13b9135691723a56b0ca6519fc29d5628e2f1f18630d3656d4e24e3f2f2764ed26166bd0ea6495aa58592547c99c2d568f08f26d2530e6ecf)
(br 96
(k 6 10 0x4acad26cf1264695a099a2f5749cad9e61c1415767cacde08f10947d5d9f2b49be48985f9594e30c95b3d364bcc333d0655c8f94e33d372f5d95aa5)
(k 7 12 0x156f9024e9b2b7c9031272b12652cee3acf0f95e85994abd0b35e88352c2c30cab2f4a5a7967059c847aacc31265989b97af461a3230d36a58e8a541455a771706f4786fa7c2c8fcbd92a314a558bd40c5ecbd863248986b25e9b528a6a6e2abd8b853cdeb111ebd324538c72f51ea50a6a9d624ed176497b2f858a745c3bb24bd10b478a797a3e9313653d4e159a7c2d1e8faac529254bd0353b0e0aad)))))
(br 146
(k 6 8 0x2cd1d0d68f8c747ab41fe2245c26d4ac70359367f52c0e3ac316e11f3b0de166673f8ab47c754af9)
(br 136
(k 6 9 0x15a7f19256a3c47a3e2dd1f07d428ea7f0f93aa3d7a1fd1f099ade328f52c7425c8f5e91f17a7c9fc1d57a7ca3d561ac8b0d6195667f1671f23d6ecd)
(k 7 11 0x23c1ad6f170fe2dcad47c2c478a2ade2e324bd12d8b97ab78582169ab77cb342b456af6162f5f31508ba559214626ca363a958647c45cfe53d1f37a8c8f5e852aacc360850a9c9e88bce6633f052b1d7a50845eae9697a7f59d3c6393f5ea0622cab7ca3c8bc7d6f1d))))
(br 136
(k 6 8 0x17a67cdd1f14b2717a67a4e42ccf9b8b78fa2ecd0854f992568a75b88515aa5858ad23e4f95a8523ea54962f13)
(k 7 10 0x27c23e3a52a270b0bd29616c911f44d5682905206c9064a3cfabd858b10fe2953ebd0a53353ec98bab5251f23341fc8758843d3d7a7d858ab0814d6ae8fac4438fe12b4acd53ebd8b9092ac66c2c2567f5e8cd8fc5d92c122682892c7d138e91d1fd1f11655c4e2e44d4f19aa7296ab8a10cf1fe72bda7c5e16b7)))))))))
(br 121
(br 143
(br 104
(br 95
(br 82
(k 6 11 0xbd252cd09b96a4b2f47426c9729cd23d8c522453912614fa3a47573052769294e4ac90885accfca8b05730d14e3353b3089ba7d17518acaa30d475730b)
(k 7 11 0x538a74fc144d5fa82af44c96e2dc997e93a1599f9ec65a029712e9b5ec742168ea560a28cac85b90a89988c1217319a89d8ebf53220a7e93b3103ec146521526264854ea5d7ab91425b9034150b16e5da173f4c83bc14b72064a43f94735858ada8cb915b85ade0a994490d08eae57b0117a4c8b726573054b88ea4c3f89551c2c9abf424d730510d3f66a8ea0a9f1124a93e173050671fd2b0b4cadd82cd))
(br 91
(br 102
(k 7 12 0x4a52aab2169904cc0d0520a4ac2d2627c912345ea52955dcc425a998590b9489f82a24b2a8240652264958e8991328d2029f82b04224a516e3612f015585ea3b0117b0d2c7031322dc15768f23a14b1d86899182b90c13b8992e67f1d0ee8d828890bd4748d4bcfc2548d559472312946a3ac18089328c5ca6445d67989829fa544fcfea5859ac264c64c4898190141531177232253ecb)
(k 7 12 0x8d5593185c149290342d7a51881cf42eccb8193f25e0285d652a156858adcfc772f4955da3c85a9e0b1d2023261a146857e827e6b808c185a563a02fbf662932166b5e8ad0d6bd1fa9e98217b270d73f98c2c24d7a24d2a304eb1d07732d121dd260be33aad4e1827712e8ecfcd68d82ae44aa3a8690d4761627c40cfe5393f35c2e0aa5))
(k 7 10 0x9d4b98258d7622616cd0c18e856582fd4059a9b18a3260a2542b67a4aa0abb8e8c9314fd1930524640d2a27d76255831d4d87ea428d23a1aca37ea64918ad868a7a2446c8dfac90c1264c9568890bf3105f55c8d1b055c91d2430d0994a58264842ccd215cc154aa7)))
(br 98
(br 83
(k 7 11 0x4ad2aa50964a8a367c2c234ad2c50254b247ea6a469032a60a45ca96a90508d2fc0d9221682885bf52b2b08da2c5c9595a4d831d3c64a6d2a33d7e1c4c955e0b0352cc44f89eac480a5448c165610b67a44a581c9c5899e608a53250519eb181952b9)
(br 139
(k 7 10 0x12a9b2624d5124d51125759609350c15894b59040b0693114db34918fd8a814e46ab22a3bcac3552a5891548d929b14b0ba289b13e58c8ca566abc4ae2a4ad0b528bd06f1468385a96624441a50b9487f1372f27d0baca959abf)
(k 7 12 0x1033f50552a2a67105448fd4164677222868cd0de93c167e4050d919278ad04ad89c9fb3b9193f5168e93c944dd7a1dc894555e26a95a064466640e4a675289a911a4b0482a24a566afc47811e6b0b4f847cad0327cce26c3553580891829faaf3b81930d444b113118537055c84453eb1669dc95a0b2799888901548669de1b3b1525f8ef1b0549be1a2a50d9ba6e4acf)))
(br 101
(br 83
(k 5 6 0x6982a6c2b61a45552af20a2b49d2563ac109120aa90af7ea56561054dcc642d5)
(k 7 11 0x6aa5c4c9aa2027ecc57a9b2064c8975e86aa6a82a2488b0488a5d3ecd0954c9151264cd153e9214ad03257154ca5d7ab919a0cd81d1e464ad270ad2764f2125490a7e2a32451606d52022428966a7c3353e81a652eaf17a40d5e2544ac3431af498933035c901082a7d1241663212470d24a12755e82894c8992c72591c0d9ab7))
(br 95
(br 102
(k 6 8 0x2830345ccf22e82a7c819594fa2ed519e25ccfa49415caf44b912505175e8895b888d2485a76b760830a5434d2489528a489d25c9b5cccc1dcb75cc959f0d)
(br 92
(br 94
(k 7 12 0x415154d425e770d09bab96e4045bc56826f0972951533e1a7d1033f49aa76622754a40cfd67a2a09d2446d16e859fc7490c14485579887b1b67e67cd43d90a36c56029909352a2a2943890b154d93551435cfc41a961717)
(k 7 11 0x16f1d16e4ac6d10b354c962fd4144ae3aa51055b88bc754aa922a2c5fa12f2b0b74cc0c4d97685c5e3a16e6f2660a950c127f0b8290b12ac18e84ce3a9d1254ce3a956785155a2dd0a679dc4996e9558835906a709b2ed0b8baa44b96e2ed0b8ba554b0d))
(k 7 12 0x13b8ea5440e3a11d38a7c957e84ae67190a65bcee1aa509795a2e8183b93e995667e27d03678a312b80a2e9519e9f10160c0d36256fd27ca7ac64a9fb1740d4a22b0140c9557b54808b798880a22a9257599f880a659e27f3725d1704ceb2692a4991431780cc5361014ca2e972762652e4ae2f15578a4ccc8ec5c12e9945d2645d3a4cc859159da3a9967c654abd)))
(br 92
(br 134
(br 83
(k 6 8 0xcf2dc8d15ac9242a515a4ac9b52ac420aad5b91aa912333cea2b5921ad214681d68aad16e5164610b4567a360a12e91ab467a156277)
(k 7 12 0x414b11762757a1f5921f5632329e5883d9f592890ee26cde9709b91a2b1713605b2e8f6af13547505498751928ea550520a614dccc4d93b20a8d10ab1b3c94ee0967712b3ea0c54a6d2ecf0d68584a8ec6791285a0c5e895266a0aa69e6b123a78a7aa4ab2767e224cf579dcdeb7))
(k 7 10 0x51467c9562fd16e67b3427eb724a53b3e0aa923a4960a45d623f4828449ddfb2345532133211330311a8e8fd47617175b8414c92c643250ce3ba659e9523290a622aca312ecd8e91d50521828909ae2a1227ea433f27e28e6a829fb2316251a4315578910fd4a8acc751558a659ebd))
(k 6 10 0xcd08e90b64a5492c0c2d9129f1122168ea54d71766adc4a84ca54a35e92524b0522ea36488922e811129f246d512335502c966abc9584da46955d9050ad2752ad512b33e8aaf64905105a8c7582a7))))))
(br 95
(br 134
(br 139
(br 133
(k 7 12 0x18ac310a60b3457c7425572315861823052b2d66be41235961a3a10a4aadc935cac44a9519b9f2306d221d724d52b57834b042166a216b2305f2b9a48a5a5615b779bd665aa50f2274a2a4d72152c30b74193149ae62a2e6b5945b3973b1ae41ad72cd2bc58c3ad9e6ac34b824eef1d1699b8a941a9220c935cd354a4bd372dc20c7fa78954dcb9a28c598975f2bd)
(br 138
(k 6 10 0xc114d84ab25c884b053e204b961a9457896a958221caf24d72f9099c24c212a935cac45298624d720ff4f8d8b94fc428ff4f293334d8c30f23f95a42c241628549ae656bd)
(k 7 11 0x4dc3f4a361d2ca799a848c307f61a94bd3e6631b0c35289b2bd26304a553cac304b125aa5a7aec61a3a0c54fb34c38894d30562314358b14da5d7a1094f9873517b4d1725ec7426d871152ccc0955bae49892b4bb342dd0ac18e88eb04ac849a169ab9589331514ce56535598da5d7b01)))
(br 155
(br 133
(br 97
(k 6 11 0x2047568a0652843a848f28d8a18a815142e4a9679454bcd4a55ed348e8c55883bb3c975e8a752a14225625e94aad09128d8a33458b3ca58e8b92c44890ac507762a268b11)
(k 7 10 0x34468899a7499a559e1453b98e8508724e8a95588a2a9e7d0934eb457ab92223e4bd3e91d3e4bd68b349889994d444f960a1cfa13330a4c690d64195ac547463ae54e2149694f5466a5963ac1041c0e625963a5455d9dd35a2a5))
(br 103
(k 7 13 0x14a9f07ca864a2c4f9474fa1531111e3faf58618b09092be4b14e97a4d52ab923a7c91d44542cd30cee424a514a3e4a5445863e4a584b142948584986bd23a1e57a52a227cb353f1b19a5c94a5e9338884cd72669f5092221627f5eb0cba1f4a71451fea2c30bd296af090bd5ca3a88ccd0a266529f4a726a52c25832b)
(k 7 13 0x8eb0495be45389329d72215862149584ac446d7a42495af484a56a5a6830cbd409265ba7424cb75c982b11265097aa58e84d98652c76233317a4cc8da7699b4456a9d4a29452b459a3e49aa66a58485189b3fc6d2b29a889f33d29a88ccd86c5049b3460adcc38e84e8c74298b4d14d84b05620ee7b25630d098da5d7b01)))
(br 151
(br 99
(k 5 6 0x474b9294cb0b958909126b95e93b52c5429d4a564bd14e68a95730b)
(br 83
(k 6 10 0x629a2344c14f99e2e527050cb4f926f910a475822bcc362a0431502474b949ac44f90b81885182bb42ece4854545656a5)
(k 7 11 0x186c5304cd0cf668cf54854b3d730519a2e5254259ef910949902b10a4906c1292cd998cd9283059e8384884b3d0b0c7335c8819031b4855cc2da2a5066ccd3e23a7c97a58cf50b0b9618b984c56e6424cf197330b93e9870b0b1294bd5c84aaeccb84c56ce186cf45461c2e5697)))
(k 6 11 0x2e47c99a4ad72870223679dd254a668b759c8e97a88cad733312b21d725bc942a4cd1114eae50e12b5ea0c28a5d28a8595ae52ec322a99843926b914a688a51a2935ccae16c7))))
(br 128
(br 139
(k 7 12 0x8a9312863aad182142618429763a9906d4284bc752ab15cbf4618c145562c5186204b726250a7e3acd040d36124d99a14d5895b0930c205464fb36924fd374d606102c326a25c9b40c7440b354212b40c555ed519a424fd26e95c7485cd52e4243893217c9b42849ae4994a9ab1d0931fd3630c5450642ae61735988b946c98a9e9b1327ecae2abd)
(br 155
(k 7 11 0x4caf503081ac5fa4d57ab904b6173540d8a40daa4c498b148cb5490cd57ac318a2369f40c4fd3463a0661ab5aa3542859f355ec2468a0624aa1485036a8988c3346b25ca131b5eb3423d3e262355429f908993467e31c5c8b968cfc2657a6a97261cd61612e2f59e8f13292a6a29cc36aa86571d)
(k 6 8 0x84af5626a846d214baf5872b1aa26c8aa3ab95e84aae412ad55093ecd928b917a5c95e2bd271d14211299578bd5cc2d8f3f)))
(br 140
(br 139
(k 7 10 0x7ca4a6a94f7ecac2c5aa29622305fb3315a7e90306b1faa752be5ab291f205d7cabc7cb0c3554a60c265628d112569bd4498ccd36c51fa267096a87cbf4c51fa4b5f281a948195ed5a7aec4dd4f528f926e1ad31a7c744c4be508eb355e844b0cbd0835e8baa51032854ac1262608a352cb58a17aa30969721c4b90653cde18f2d43a942f53a11281518a528450af52ec3095252f9a7abdab0b)
(br 151
(k 7 11 0x2e4639a23457a34676578f931ca79a2bd5c89f14ad112b27cce4baf5870b18e7c8cf5e86792ebd345862564f98ea53545754af90c36795730d8abd988adbe46392b2b8ebf45892b23a4ee2ac73454a4b4368a12bd8e96cd44b58eb16289aa7c294ad8587d5898ac76a8c72bc63c548aac45253559d2b33a6e4d58ec51aa217679a93595b3d7b09)
(br 155
(br 98
(k 6 10 0x10312d8590b8192534676a50a59a8a54f896a95a22564fa957a4ad458895728c8897b457c8529366b13f0b14aa781b0c2853b528cf19f595e895a072d6a92d3546aaf66b09)
(k 7 11 0x16288ccd2916527d8e24ca168c2c958b192ab4688f923a7ca64a533c40cfa3e49550ac572fd222212970954c986f9588993445368a9ac24265093466ab90ea3453aa514a1d52ec38590b1724aa6a2570b52a6428a9785b0c9ac259ebd07c98f0b40d4a1dc5192ebd217036185694a0c7a6ab5130b1124754d3eac49a8b15eb3e12d5))
(k 4 6 0x5eb0d0917a7c858b14589866aaf6132b))))
(br 146
(k 7 9 0x1ab093e458c0c819f23e5622c58e27d9a09f31d13094545395e50be5ab2f0bb47a624c4f92edfa2648ebe53a098ca606990995dc159a2124be0a18f2f45d3781ca54a3e47cb0c253178187121d2d3347c90366a5b3784a958ad1)
(k 7 10 0x20b2f3e59a8ea94476067ea744753d829faa71868ea0a21c4ca849f6689323ca127d7a0ff3507f8b89bcb50ecd13b9098f0522e9b9731d52c2c5399a29d864fc9fa96163e4bd26ea5848bd25a10b96b0612a53e62ec5)))))
(br 101
(br 99
(k 7 11 0x21ab117a6a8a92b4bd10e9f62862c348691162a7d630918ab92025894e09154b54bd478b121c2c6026a8a6ac58a914f9014542b602d51158091592b155f270ad20a2c61215256c262ad522a354b12b612c5928b1044aa4ad2c612d517258af47c82e4509ce6abd84b16320f957b1415b335c87317256b1612bd212578935cac61b2f)
(k 6 9 0xcd80880b3642202cd17a66a3e0615a5e89f66c05a2424a728e2a5036294e4862b250c59a895c15522c4cd818a790c055f27))
(br 104
(br 99
(k 7 10 0xb97e87f23d5b010a586c2c25b0925f0d42d4ac520a20aad17240e5e8e83ac9d3f82a96161729509f30d1ead809052ac86a162172782a958b2b15a2b63a24a952b4c5848ad235723f442a0660ab586035cbe124be07250a18492b1273785a071d0a7c0c4749f93a4e5705206061a16b72f35c354aa7)
(k 7 11 0x1f2c52f6124d586234a352c2c8594a14b0b4058225e52c2d015e8a562cac4959a4a83f9fa99a1c9511a529f2cd628c13144aaf45eb36029b050a963a25e24ac9a7ae43e65650b0dfa304b915ac910ea586881a6c3e61b091354690364886a14a37cb0c92a1aa562a9c8e9257ea1a4164e19a86c2c3360285a3c8e9fa86a9e6eb7))
(br 128
(br 83
(br 103
(k 6 10 0x12713f0b24ec743462c0c10b57324c18290506da6b0c2146da6ac48d1399ac9d8a30c30caf9ea3b276acac8e8162858698eb97e88591b353f4215630d6285892b2b48484a3a61b1dab37)
(k 7 14 0x4f96285c2458ae46ab0c256d510a81ab58e09523ac78acad5f2712a2850318a6491d58cacfe304c510d474beb118a60b54649627e94530cc92c58a4a4bb3f5aa314b11fad542d24588c52c4d52fa8458a3a305fa12ac92c58b03a784ac74919022352ac5176214a14ab54356128eac53e0fd434c564962176956ac8c3149b24f49a086aaee6b150c9314d54392a354c558cad5f17))
(br 155
(br 103
(k 7 9 0xee8b0c758c9422cb18698e2431d4abf4648975892a19258c3516cd1624c98646c5899b1d486aa434fd0fd5751618e7723d331d4a84c98721132959aaf45c93666919435160c795936b1928b92a41233547936bd09f31d0643536b18489aaa50d13551af586c5)
(k 6 8 0x3345e98266a6c418cd4db146188f6688f5cadc6a8d527c5e9aa8f8487f27c51a3d86162ad2f46a847a8d7a58c258a2dcc90fd31542b10b18ea1645cd6bd0938ea0624c85a8c6b5ea3d72c7))
(br 149
(br 103
(k 7 11 0x42d2a2059a43884b558e1e505334953b936af09f30e9630e0aa913e49509578a1618af14557c24c33b8874dac425cc78e8af828c9414578ee4dac58a3251d116b16685d26a2ec9c63d3d3f20a9f9dc9b0c3a3a4e63a3d7ab9)
(k 7 10 0x5cc149a99a8295a970952f51e90c545e9575259a2a4a125493ac4cd628950eecd10e588fd24d0b4a87766ae48ab155f1709f5889541447b552223d862255e2f4b127c6a97a58c24355052c62aaf6284a8d6bd0a1588975e97c448c92c49341abc81a3d72c7))
(k 4 6 0x8719a3357628cb133444aed5f17))))
(br 98
(br 134
(br 139
(k 7 11 0x1870b31c294c310e618f9669dd3e4550b1f22aea2be6167757cac4a8bba784459b339b94f29f1557a6c30d5a4d8a331c5454b529fc468c37c962852a277a789b13e871f2294b1a8d3eae0f93fb0e224542997620e164dbe49797685a9455d457c88131c9552cad5ea7)
(br 99
(k 7 12 0xa5424af14b4f20aac92557857af485a94b15c8bd15e84d6c2129319e5cd654a5e909ad94185a3c40d4a33ca557a9e5f2b13b4581432f358f3192b54e19e49a2c67962a75c8872569f33c5299f59159958a791ac42f4833d847af4a535cbe1337)
(br 155
(k 7 10 0x294b93345497a5284cd529b5c8b9294175363bac59a8b09f9581fe5e51af51e3e4a927cb13b8bd162771629f0ee2157a612de99a2d37092b2548aca84a99a851d65621fd4a136b111ea35e851d140fe9b8da575988b0c8d83bc6e9246c51c64529625190a9b0b1428c126a8584caeae30e22a7)
(k 6 11 0x2373f23677099a6d725795961845911618929454cd725b1b6cf3f55d0f2b116aba0657909232b930caf10a9bad857a9f031364395e5e50942d5e56a7))))
(br 103
(br 155
(k 6 8 0x30ca29871112d4f9ab09186564b18892d84cac888fd45851c458628d3d3553584af45395d29e1614e58ae5fa1632d0a32c65a9aaf612c707ea2c498fd4391ea75c8a92c53d15988a74bd28d86f9)
(k 7 10 0x2361f3314265e0b95095ef912a3e50b3593d29a8599d6303a7a9c848a72bdf22944194eaf6a8a71528761884b1c61a1c2d8bd31c9141abc53e9aa75882eaf5113e430e9ab11724aa3c11140cdab1a6a9e4e22b0b26a5ec265f2b))
(br 99
(k 7 11 0x23caf1aa58d3c294b97e9352c4d52f6132f1099793e2e4a7a662067cd2c50cbe4aa51355e89da94ad2f5ab0947cdc424af58827cf99ba5f2525ec1528a52e4819f69a2c48895ea55692f09397962b92bdfaa7)
(k 6 9 0x24ef93f429616515f212aa52c6062c4c37ed3c52c99cac28d4b0b4192f2c49bccd3610a6d444952c4fd53a7c08fa394ea53e5159583f5629190b528fd7ccac3f495528a35142e69efd7ca9e2eaf))))
(br 103
(br 155
(k 7 11 0x63a2c61a5c668955493a9308b9d825e668b13a52b0e16142c71865893310ac35e8a6a3b3352a5c4766684a4e568305e94a8b9782f51161a767a5147cbf5334a8a16685085d216959ad4b2f21653e5e22eb29563a3c21df246d622369346843d5c43c453a2330b4ac95a2d4aa724a12a5e984c39f8952f44aaa65629475256a29fa99be5163344588ec84b14e99a750c3aca1430a54ee9b)
(k 7 11 0x31c2152a5491648cee55caf40d4f4f0af40eceab8aba8b0930c61a3d2e1e51517a9d843a94b681a3d8e27aa7c0c528f942d5d4e4ccc326661a6c61a3c4e92a368c3495332774f4d86d2a51e870875095e14b3b186bd4451ec715b2b351a794d4466612e5490abd6193b445335442c52ac7929de7f2b))
(k 6 11 0x53e160ac9de172b5782149e2729a94b0babd3c9990babcbcaf53c5c95847a4c49ac62a4ccc3057ac488b0e7e4fc565872f47cae1653c2869f2f45415795a948195ead97c2d4ec7))))))))
(br 129
(br 103
(br 95
(br 143
(k 7 12 0x3f4d545d2f06aa44a126493262a5abc748e848899abc75096a899424a797cac4796e04c8a56aa5c67a78354b94b92ec683978418d76312e47d3dfb0b24a12a9929452932cd7e86694afd20a7a8676689719d4b576089142427e2ecd04ba66aef56aaec0d653c2c8497305a784061682a464f1b)
(br 128
(k 7 9 0xcd1aa8d9295bc2c4b94e5bc743d4cd928a7af52910930d7a18653a459b1d8d866a7b6b46c619095e8a166c2c458c3958a1a7c75ab271355c8fd628b70c32e66afd5e91d3f4254a18eb0453add9a1bc810b12852261cd450addab17)
(br 122
(k 6 9 0x4945dca42eeae5bc74949aa9d8c135617272e648529052c95aa2dcb95ec252213294c2c94c86aa17b2914f4f4ee3b2f)
(k 7 11 0x13b42c42d3b5bc5c4896535677271fa4edaabb2362167cb35827e8a527c6694abb6a8cd15752b04a5bf49da16d58ed3c858d50c3b3c96524451d93cac13d53caeae7e89f4752b978c32132f05cd5d4f1d17a7e8a7426ae9f8d85cc950b18711111495731d0bb5c895976b943cbc0d62dc7572888a53348eae64b274785d94ea544414f575cc1452895274b121253a96af1d6090b4756f0d))))
(br 89
(br 122
(br 106
(k 7 10 0x486574707ea54a1339234142752b190ce63c74fb4f12a47d9a8292323f2950c941e54b090fd3ca4253d0e51c9ec9c1cc90abe8e939aca3a1695a1e0221d2192823b4f9388e9b4a7c868e6728e9594f2af2b85a1d2a99)
(k 6 9 0x2351d14e63c149488fa4e9182b34c91095e992424cd326521732582a16105474c9a5c963eb702f653013254f85a3a29cb7046b364b290c9a5c743254e0b947a9c6499a67a7c2e3efd))
(br 128
(k 7 13 0x8ec7c5885153b3bc951a4752b175cbf49e92a5b9fabd12b8d8b97eb1425229d1d95a1636214469632524a955b829e530b25211b2953c7c2de7e9dc5dfacd059e2e950778ba84b391b3b87721c6b95a655e04d1f4ee95a648711228f2b59cfa4fac61228f2b14244c9495c244a54225632276a2a849544c5d9ad5)
(k 7 11 0x4952a444f966a3ca7bf407d3f4ce8dd3d2a19c93c9433d3d4a2c612d50a742484ca5058d92948c64a9f0b06785c5dfa22e92abc82963096ac7c53a362228ea17274786697664c6c64bf69e46c14f4f85bf4335928eade3f0d)))
(br 83
(br 122
(br 96
(k 7 12 0x63c9c326972315612a3698f2fa5c741ad2a2d901325194740d61d8cf35abc9d2f36835b251d7ec2c1b60a0eac70fd3aa545293248cea6d8e89ec741b6ae63c15564350533481254404c99aa5e6d15752e72c726a2563a19b3564bf6171f1861ac95858958e92f25e872d93f20b274945349e99b3585959186848d24499e0a414958ed5c14a86d5e6a64a0a4f4c35463b2f36897c74a3c158f2b)
(k 6 10 0x9e9b63a31e0ab909586b8ecbcda07320e1630e572f66894b352f64a6423f350a535a3f1d5c92f4a58a48c66c7c8f94f85cbd92fd192252ab0da4ac2d9ab7))
(br 98
(k 7 10 0xf920a3e64a8f10b48cc9808f98cbf413e85a94b113566be63280b041628295766aac5289f20d9b0b60866aac3360a19b595894f529930b7e8a54d4c921266ca41934f3889f51d1e60c16371f0b93362220b4f334829f288c9c4092236b0d1e294b914acd21a668b4cd466c44f9414da63c9d832b)
(k 7 12 0x7523b1914a3063a14b0b419934f20a2a29ed5e2218f1147905295832b04753526b4f58892a42a59dc48cc98da1645d3d1ab97e8b7024d72858d853d1ab97e885255825bc742924acda86c6d0a27a94a15256096eb104a64a890959aeae9560b259b01)))
(br 143
(br 98
(k 7 10 0x3042be0afd3546a866aadfb170c9558ab6691b57c9412e4fac44fc158211a5795305122b16ac2410584cac4fc2eae6388bc2dfa45c8bc2cf515e52897cac5b42d63096aa0c4d616829aa2e44aa945cc144a556cd92879252cd13e52952295221ab2b63c16128f)
(k 7 12 0x264bd03692aa5212bd0a53366a495010ee958ea66ae4758ec10ee419394894b4bd8e334bd2bd322bc4ca4694aae4ad50a5608af0eeb1295fa324b123c5791e6b0f56396e1dd561dd771d0ee7ac164a3245b90b47af42dc9323d9a4bd4b1d18e5ec161224acd08315e4b9ad6225556fd8b8214eeb10779a8a5a16778ea54478d6bd12a334398ab33a551e15e55e3a6725e5ea5cd642c3f52b1d3bbd532b9))
(br 98
(k 7 10 0x12e63b0431c91589ea25d4a51c97b1d5ed507cae4a7a4aabb348296309608f51525795d4b56309090c6e8ec36a9dc6a852922d523280895416167da7882c9e4a25cc725e6a8cd9dd1c82c9e122850120a668e2928cd80aac92a947ca2282ae5868f)
(k 7 11 0x12141af451d01478478a52f441cd4cf5785830c4ca0cce3bd5e3a25f1d63b0429e675e95e4958e15e6199cee132bd30c4bd86c747b5419c9731d8221697bd5324443d505abb051b3b866c75111873d12f61c2c46c1a59b258ec0430e3a31c9997863c750592bd51eb9))))))
(br 143
(br 106
(br 95
(k 6 9 0x4d97665c740f54ca129f60cbc6591b32e4a46ccb84adc474cd202f553d321bcb729463b06130b26a2ed4a0de4253ec19796f17)
(br 101
(k 7 11 0xab1090ae9098e9957c2c44a4a84adc5896e4d858882aac4fac427d622649782ab4fa2a43dab482aad36c7849254259a404ad1453f52e63901a09f45156e63c9425e8a1631d63a64254c516e4bab68a2dc4aa5cad4884ab144aac4ad63c255f23)
(br 98
(k 6 10 0x10b1fb234bc55b1c97a472510b5987b28a48a3e464152f1670b11e2ad66415372363c242940cf39528a92448d1f5929b4f89b1664bd234da7e124bd5f17)
(k 7 10 0x11728a8ea264951766adca58b76684cd063b23099858cd3f6462130b212ab63855b356e55c66ade2eb3050d1cf68594a1768f0f6379426b0f61ed3237a6e4607b3f9fb230fe7ec2d6642c3090b2acfac1638529131320ca5acc9f941598b391c9491866a0a8959c256ef5))))
(br 100
(br 91
(k 7 11 0x234919829521689226157252252366ab4122b106f82a248d9570166acc4949fa46fd3b8fd4151245c558daa720d1356ae415f259190544891ae55acb2268297a29cbd4a859af489ab49287f8ea544c4fe4994e25513055c849ab55ed119a19b0b419252f909106995c8828415133148d134a9dda22164960a89599051221670b2ed052acbe952464c52f8289594b354ef5)
(br 99
(k 6 10 0xd10d152c94344f585a2e9182a6ab98c5c5587b4dc8e4a1ee5ead0d10f641536b991bf42264aa6e0224ca709f4bd4f0512753c2deac1)
(br 83
(br 101
(k 5 7 0x263534dc14a99360faad122958eaac4895f0b15e629098682ad36958e82b53e9b82882c75fb23)
(br 96
(k 6 9 0x21a12b578e9137e80de49a563b5723a94bf59b0120a24e5e05b37c2c16e0a9f0fa6688936aaeae19b35475faf5)
(k 7 12 0x22f132468bb34629730546c91cbc558cd858c53d54a34466bd646670af2e5138088ec145152546bf5a207d8299b230cd918cd85bf43f498b36171b1fa36a6291cbdea991575584d9568dd4e0a13e469564489b2ad4b2514afd8b9211ea6694afd0d71b8590b24c26d3e26d273197866a0a979fa9b20a6689b33aae46ad)))
(k 7 11 0x1250854d99afd131136cd92ab48994a14b2514b2f4d8ab26dfac522690856c8c7b928b906b91b4491ab65e1053352185ace3625e414f69724667247250774055a48d7259a65171053d90b5984dcbe46d17e851e0b0b12220aad0633eb168a414d17ec8d96af))))
(br 130
(br 91
(br 104
(k 7 12 0x8d91ab93345ca3c3f4e6a732c4494a57a2659853912fd55822567478d87ecfd23093b19fb312ce169119a528cb16665c24fe498859973148c55885d5cb6a553ab40c1ab9faa75585292aa71315cbf61629d971d0a94a8548a97a97d134893f5788f11e3b94e9114e8d11e9908d4ca259abb)
(k 7 12 0x122a74948492f66a16bf1328490924a27d41848bb53a244fe4a899065f8399b54e9966820c859cc5b53d5cc760bd42124e9234cab491836a64a086f12c634ca7e628966b2c8482552256a248e85f46a9d5645c20e5f098593f2b48494e2b53d89d1e3617e568ad44c242266291a6596b9))
(br 85
(k 7 12 0x4f8ad295a2294cd25284b141e45fac89933bd4daa7131629a2c7056cc4a50dac1538c50ad52b058e262678b826eaea71a2c791c942265ca9d176282e51f231362659a05f91a3572a715351e62c768bf41fa52d1da22e43368eb314a628913f59a14a75334ad244fd5ccfc56456a4cda7eb054f1b28a7e84d8ad84b141b5234db042356651d821624c91a9b91b354e51c2b58a85a8f31084b153657c8d8ecb)
(k 7 13 0x56a5c42d6615d7a909629a25ca452f1b1a2fd1969789785afc34452ab4c1978d1314b97ec5c49884b2d8ac704d94ac15f87b5c8898a7669254f4919674984ab4668abcf612c16285398e3353ec10cd2bc8e93e9b5389f2e4af63c8d96b1)))
(br 133
(br 94
(k 7 11 0x11b2fc65880ab4f59c863ab4bf5cd042dd72658579729716eb32957e1fabf106b77aa642e5fa3f58a5fc5c8e88f6297e246c723aa2a7ab76585fa645fab4c112a254cd419665faddeb0902bace36979232cdfa24d7e4c45c9e42ecbe3fa54bf0e6b307f98b2d6ed1)
(br 88
(k 6 9 0xcb0ad304cb55c3453d175cbf415a60aad4e5160229c9f13ec11354a54eb365b341967e9bc66aad29538c10c19eca61219ac1077acbf62ec5)
(k 7 11 0x23aa50a7528bf25532f522e0954cbd6820771fd328ba54bf8eae4075a5ab4a5139528b92bdfa958e8bf139406821769ccf65205f24ce4fd8ea55ead11a27aa022fcd1528a71664ab2c6094a4ab45178e83d6823f63ad107f91b2d3215a5396614efd4ac04256124c82f91259a554ef51234a966cb1263b873234919d4f54754e14a5692357598b365b4652cd)))
(k 5 10 0xd125ead18ec1176172ad345562729a98a9f246674bd362529aa5e9b5fbf459976b7)))))
(br 139
(br 128
(br 106
(k 6 10 0x8d897284bb1ac6089f5892390b169e9b0b744983130899bc89889669fd6e236cd0ce2d9561933b5d937134f96b46d5eb30d623a814d57619abbb588714f8ea045d8d66f8d89dacc9f9099bc2d6ebf)
(br 91
(k 6 7 0x4c45cbf485a36cd23a285fb1317a0feb944dfa1fa9515a4de17450ff2566acc23b0b7e91d669313f57abf)
(br 126
(k 7 12 0x2e4c526ac153d3c5cafc918c19a9354da265fb0c334359355098b4f4d8c18993727d664a5355faf41763e8d625d8b4f4d84fb3430c872c4fa30c5c9866d25cd629a8924ac16698b4f5395518b21898a7236af1256692189a7d66c9)
(k 6 11 0x538bd5f859b264b1b098d3e3a2fc669632305f4d8668cd486625f2628953966c992ab424acd64892b24b1314bd6384c6271d014f574ab26620a6cc54e59b264acd4f97ec1))))
(br 137
(br 148
(k 5 7 0x16ecd25e5bc746496f251364bd4e11a61ab459936d557b145e87f6a95a8e976bf)
(k 7 11 0x5fd5c618c9688a52c57f2f14298adc7e87e9315bb45774719217c449f29b0f94d9fca74f8ab05299aa72ee0a9f608a52f42c4de2c49f40858ce54b050a74f8a50fe8961c444954ec95682b4c9589864f8fc4e4c9589f2619374f99c5897a6188b26d3e29d921369f2f4c313e53b25772f7e84c60aad30457812cfa6720d3ed513e359371f33953bf68ec5))
(k 7 10 0x105186528fd57b242cd92bb066a3ac35fca4494fd5791d24acd3f54e42cb329d6e3e4d54dc2f453cded5578c13f458b55374facc608a52c55a30dfaa7628bd304d52b46aaec5bca44749b966cd5b856a3ab76ac2d7f19)))
(br 99
(br 133
(k 7 12 0x404578d51826ac151f2b16e4ad0d578bd4348494ef54fb2c88852613016a8d565afc868bd3446a97af5658cb11eb929c47b0c294fd14f0561b445e8509c5865c99615a60b0d4ef595cbc1aa61a3c9f8c861a3c3d51eb92cc6ab2c7a9fad1438f5324bd3f42be12d54a857c0453c3457b2d621965388f619a30d19230ccb29e52f59786acad0125680a4c84a7d7f37)
(k 7 11 0x4146aa0a35632cb1aa2c4bd24ad565861a271d04ad86a797c15a211d97b0cbd0ad53b2442450b0e6ed57aca42569f1ec27d5aab15629d3ecb2121971358cbe0a13efd4944bd474fc4df24642ae322ae274709f24e5f2519617e9f9b8f597913a3c25aac51fa1832b32e3a30c56c9c5f99659c74959214d96665c8dab01))
(br 95
(br 151
(br 133
(k 7 12 0xa553c14fd19a334b982841a9c41b454a0b73aa945396ecd10ac52e482972ad618ad14ab930562186a91965b95a5554f4b8ad52ae57b0d09eca5222dcbd0b724e94af6626d0b932cfd5e9aa97122a5aa94d17b3129aa4a8b2714e65aaa9bca55af5)
(br 148
(k 6 9 0x11d09949af48eb0c6a96e30c8eadda3252aa2dcc356a3a25c6292aa56abd4438bd354b72b8bd35495a3a56b0c45a3ab73f865adc2d8cd31536c35397713)
(k 7 12 0xf54ac7c91161c4c0956694a62c4df26aaec4b8cd2dcad1a27aa654e30c5ec4cc18882a48956b1484af40c356982c5898ad32cc186ac42271b32d4eb78281f4c52ee26891620fa875d9eac16a8689aa62c945089b62812a996688b62a7cb75384c91153b344e9fa275aa875dc4df33d)))
(br 147
(k 7 12 0x2f48ca4a62be430602d50f962a029f162809960d57aca501498404f5a9c6ccb53adc49501359111ab3d4065625313404b5a7a80a4c47505368629cd221f3132da9e36c30186914295b1b304cb18629aa568ade1a27c8732c2154a106a723a3461a75368a6a9e8a17b3146c32da34d48adca7852a4612d57a87a98a5e8b113da7aaabd48c6c4383789aaf53d43dad326189184b56030b)
(k 7 11 0x49493059c967665916b70b744b0c588a5355263153e213295b84aeeec561c446196e1aac3196b79492b30c24e769f62be45e8c36a82948f8cb545897a6ab2c2e996334d53d6022b430daa7ac0632b7a69297e895b0c61c6622294bd0975e9aa3450952bd430e1a7aa7ca68c38696516f4d7aab47a96224c35a5cb35e8f530d096ac06370b)))
(br 91
(br 151
(k 7 13 0x42c85b44264c306aa9a949755b090ead11322669a438cd32652a715568a0e16f50d123af50a9829f28b539051f282a9c4a94221b053e67a12b31286525f5dc4c1a2bb5e825576f9668b119aa70cd4495a4c5a2bb82845a25aa0c9989f3291a25688f6a88f1333166aee4a173050cd538cd17a82cc5a30b8684c592a70bd47a1a2f44190d48b469a4a44487336a6423c7f4caf453b24d198c2deacb)
(k 7 10 0x202a70a7669aa29c5299ad1868b9a3c5394147a54cd7ac2c212d580880aad4e19ad121a5e99a6ac042555a648d580bd616b32528083d459b55058d9dc80a3e8e28e80a448b2ad4f1316227b23808af2028f3468e3349f538254bd47bd4a717a669aa27c5ea3deb0920a57b4616cb))
(br 72
(k 6 9 0x435626acf4355eb29061ab60a30e2244daac50c548dab010c311e56a9c56b461a1631b11ed5808b34152f11ed57ac2c628494f6c56490b10985a029718a1333d80c8daacb)
(k 7 10 0x3bac50106b6a9113e64a6892b61b143e586a7097b24d57a8d580c2c6696242cb129cc56490131480962996ab2c226b934485a9cb34c8c5202c930c80c2d5a12380ab489b1485acdaa2c448d3a29d5a4958ac910116299a389985b559721))))))))
(br 143
(br 104
(br 91
(br 126
(k 7 10 0x44cb93d44e59a23c6b48cb35c8cd7ad942b4855793d5557244ca311b2d27e215673d7ab24669594e4ea2f5ea0f7392643d8bd264fe4fcd6b94ac749882fe7f3d4c6262264a9133f5781dd3244cc59a48d314f4b32241353d98ab496859a167ac94757305)
(br 130
(k 7 11 0x19a9f0908fe8d66acc2b572c702e6932d9186694a2f9015ccb47a85d93e89669734105f7a9733d60d5c7a89f6694a4b53d6089ea9c5299a48a242ef3d84a767f5989eae4f519a6d1594a5eb57127a095b948f54a5592ce7a9119b219fc6c242a8cc62e08996bd42b74144b34a51129ec24a8cc5214f85297257a3c579ad8f2f)
(br 122
(k 6 8 0xbd09996d044ac744b53e63cbc1672d12b31648cd4f53f94c6c4f4cd3f913335226385eacca50a52f6264f43faf45287f3dc752a2f49966cfc9339)
(br 142
(k 6 9 0x4fb3582750fe6389131cf6ab82f52245d9b310fe3a9727b9c8132a71aeaecd60a548b93e44c8ca54ea035924ff130fecd28e72a5)
(k 7 12 0x9389589a444c43fc4c98a8d0a1fd2ab9146359233052b0921216635ce626a502ce13655e9392b41dd769ca549f9d6522541129f2b4bb4aa64404912b50a404914fd233052b290609667f429233052abd2722465213f35967393fa965acd0b9648cd10ab92457a1d45cab45ca761d626acce54b0d)))))
(br 100
(br 99
(k 5 8 0x86a94ad14a15e4ed1e53a960a4c5eb2f03d93ead5784c9ec935c9eafd)
(br 87
(k 7 10 0x1132269e9247f4843d4c55986b52a8c27e4614e35ab44fa2ea352cbc3d453c167e1ac82a9d4a13e2baf451b149e946f525a9ea4e53c15671b09f2cd5acb27690a2623c35a2644c628eb053b9ee7e23c7a9ac670ab9e87517a3abd626829dca79187b1bc8ba7cada6566fd)
(k 6 11 0x2cca514aa34bcfd0b92961a2ba869b5ea14a6d8291746c62ce54629446cda4754af54c99641486a0aa556862c4c9aa0ab90b34cbd5faa7)))
(k 7 14 0x479271d2b54a66a9c132cd538ad63b2c528b332c992b456b044895aa5122cd53c6c15ab91225c932cd44d4e2658e31c7718a66c8d5efd1054d5665286b44c909fa7725e1ac51e26777ec8c0ae8bab4d649ca347a946294a276ab8c5a39350d6a5ad95d460cf4712251a426695c52a6a9f8d8336728127c9aa65fab3578a524e0b94254a59dd459dc68e27693ace0249d3f1b32c2bcb93da6259bf57ebd)))
(br 139
(br 126
(br 92
(k 6 9 0x952f4b30992c566a719249b1c60cbc29ec959982a305ed55452031d2c3059fadc1de5a324a50c53bd66720ee44c366a20e5e564c912a0d695a2c056ecf)
(k 7 10 0x294b1acb34578a35295966b24aca922c4bd86afc5b97e598bd6784e54ed514ec91aa91898b715728d92b316264966cf57851566c919e588b32b593590596795a598b36ace408d2059e95a2ca59b0104fd65624e5aa25c9f6492206728d92b32b24bc6728d92cf57828d9282d2420e5e27ca725e273909f1a65a908bb99ca333e73590ce51ca54a1395285394c2cccf9c9dd63591391030167ca59ac5))
(br 106
(k 7 10 0x98adcaf048af4955ba5c948958493f3062611d4a946cf578c966a9c162738489f8b733e8b5766840ce49099a4d6735726aa357acc3a932378955288ea545ea456e46495305312aacf97afc15b3953860a9c9733e122fc98a9c9733d222fca725c12e952cd06cf0a34197e4d54e6f52841946a52ae11ac951acc424ee255094189ad3c2c66a52ce4ce2065e51b3d5ec5)
(br 151
(k 6 10 0x35c141ac8367c341615756352b061a66835a94cf5eafc3266215e52a0d9e5688319a930518daa541b3d82c5)
(k 7 11 0x9ab342b49584929414539674566c0444d4a29ccf66b145bae45e8af648abb35822945be8a48aaecd5b864abc6797a44d622c48964b344ed9ea55189aaf45b8b358855ca359d64bd86b36023046497a52a8c96a3a19f550ada0ab2a586add72244242b364abc33a944fb343353e106a53359e09352ac58ec11662cd7a1722b55eb36489f13e8315e15c6f19d3eb352837acc5f45b1d49aced4a8367a8d8b39))))
(br 132
(br 99
(br 122
(k 6 10 0x575921ad7aad19215a4788f518a389d757b390bd67c44254ad8284a9f5922832d20a67a775d5288f5eb04979594bd2a07f4b52ab3146a7a98b3122cf28f2d25f310f239879226752273b3ece6bad5)
(br 106
(k 7 10 0x474910f6ad16e4ae464b4276734ac76322545e9f45ba466225c989cc4ecf65ba44af56b2c3987533cfa56d314a55a257454de3b01049a466217a67d9c67ab73b0ba499824ac47ab43995f619188f679d68a2b49119e49d9c11f61919d65ac5)
(k 6 9 0x2e4bf15a3292a173233ab2c5289cb2c3aab4c15893914aad246cb5eb146597e529010c165ac4bf56c74141ae8ada4cbd8a0fa4ad72bd09395b145587b2bd3e5bab59705)))
(br 94
(k 7 11 0x1dca2922972947a83d6227791ae448a8a11e3d946779188f52b1420b49a390112219d46c54f8f50d53c87948946c52bacc56a0227c66d4c2b4feb36588309594a626094a6b2cdeab71aa12b41a02a17a895a3d7212ed520a8f0ce444a54791141a8d8acf057dee5e28e7d26267a45aa8891114a28a97498d72f0934bb2e56bf)
(k 7 13 0x33c8dc14808ab0a358b3cfa113014695a33e5a2b60ad5196334bf09f56882a9d82c517e4f836b34306af0553b2d623144aa5ef514555d97051eacd19a336222a454b165e166c565abd921eb11041a958a414a5335ea11ec554b059e0ad82a9c2c54ec515ecb176575578287d0e652ab48da2a3a3d59a0cb55a5ca557865a4d2f5fa545388f14ecba28cdabacdab2b)))
(br 83
(br 103
(br 122
(k 7 10 0x354abb04628fd648cd4d49f9b4648cd44bf5829f0cd518cd888cd19a6d132a36a8cd1325c9922728d66d3c3c92a3259b3f7eacc628b73f572272812ae7ea7d8212ac107d564f266bf4a364c34295826a8c13f5920759aa224088ed653952b044a87d9c912d51fa12a7d60b26bac7)
(k 7 11 0xd533426a46abc5989927e952458f1d6a831d6264abcb97e86aacc7ea3a4adaa64a559b011465285b9fa8d2944e56e6083251a777ed3d7229480a7288880ac5fa85304325123252ab70c959a8d9b0d0bf6a9292fdfa19c54b54a35782c6b294bf44fb059a4348506f2c4c99ca8c2729f52b042cca3578b352b54868cd4f881294c959bf69ec5))
(br 106
(br 89
(k 6 10 0x990509333933992ab294465014c8c919305264deaf112808649130182895a85192529c9930155b34112c93796e2de0a2265195d321326712a44b2556f5)
(k 7 10 0x294f51b43260a3d51d94a442bca5948f54cbf4448da17e99528829faf560a4c66923294abb25ea62996ab19a2bccd4b891132cd989293154b210ad2571d488ad2528292eaf6284a95782cac2dd5d4a8368b65bd5e0b3f7aaa43f626247454e63a4a47ecc5397a852abc98a031d252112774c9571323a25c3eb06728293955bd6bac7))
(br 100
(br 122
(k 7 12 0x2b4c112a66a0a3f466a644a85460a8966b066a9f0ad958ae95d2b4db3f8d83ac8e222b47d60aa4304994d6362dca3336724f51328ccd888cd1333f14666cd5fab30da4494a12e6b28c95b8848cfa5292a8f272ad12ab72269e99ac1558b71c4ad12ac182c349ca2212e6b27294a62a327cab56897c14a2aba756088924d3f304ab4a5fac7)
(k 7 11 0x4142648f3ebf4c720acb060a745cab60a4151b668af2e4cd7ec041f6263f4cb2b55e0daad5c99a528950b732d2a912e45b9822555acd29556196713044fe3697ab60b0d27a86a0a888772cd4606f59abd962bca5568af294ab27c4f529a7acdfac5))
(br 88
(k 7 10 0x21aa51fa112919d5055698e2b2a7bf566b91466582b54b0d93832cfd599bc183053f4ce9f898a35cb14828ad559055b882c8cc11234288321582c520a4d49aaad0591844cd582cb4f9012367ec14436367e9822349165aad66cd)
(k 7 10 0xf532cfd21a599fa2cd96cd166b90cd3f56655c4cb353e63b0420a55e3aa9435ea07956a342fe228e9d50521a8e93f3060aa914a3d5323f60ab35c894a0b01065a260a27e994a4a54a8a541567210254d31d295562e48982c359ab7)))))
(br 76
(br 122
(k 7 11 0xd517657b3c2fd9a64a7c5b97ea91921467eafdaa2227eb2410679ab83c9464ad5cce93b559e1ccc923a1b68223d2ab95bacc669113f51b2367ecd488a367ecfd7e1725fa5ca988f4f9393f5664be56672ae59ccd7e9dc20277b38fd4457e28d435d678771b447a45452629c8bf94bf4a29fc0ff01254cd9ca23410a2bf69f532022555a4fd7e28c44cee41a447359d756ebd)
(br 101
(k 6 10 0xd517206b66973350a1669729398af4355523353e0aed559abc2fd72669051052544c60a894fb3642b720a1fc91a629115ab95e9132bdaac7)
(k 7 13 0x35522c720a5e8bd31daaaf07eaf4274ee56b555eb32466787f19e775b8fd5987748c544cd15d2f35a5ca38aeb30ee4069eb71facf5e83baf4ad63ae43f4c75c8b719e9f6693544c1730580c6c476331126226ab92be02fd5e84b966af1475998f1319a5794a33d7a2bca559d3daabf)))
(br 160
(br 55
(k 6 10 0x62966a30978695259ab42256212959b1592cb182bf056973216684fd5259ae60a7a859bd4c112a4f8ee5f895658ab41566cd056c6d399f875415524e4ee55d3959ae61ab7)
(k 7 13 0x111246a362891a7d96b10569dca93a862b2d56c90ee8093f48d7227b1128d8a24459b24a37a9451fc9304e4f7139f94a0f2c55995c485929f4bd5abd22227cb9569966091b262cb24e89c443152e14688b154a98aa49793165ae57abf0f55e81dd7a7ab167214b0d1565eb142948989992f51924ed313d4b944d7b2f56864c34c508f2cd92f560862a0ab12620ea56c8e262fcad5caf596c7))
(k 7 11 0xfd4be0ac93548d8c56aa5ebd0c56a996ab056b25722e4b1196d54a8cb5484ba0ac9599bc5985ea0a52b15464bc3db255a7e8b112382b25969f1827e83a9eca38b12260ab36a8cb28f1b4bd7abf09ab143d4ceb39c9051056699225c775cc363619c474c94a9525ea5d822bc57956c52fc0399a8eeaf6297ebd0ee28c12b357ad5cceb36a8192b93bc34314b1324b93bacdfacf)))))))
(br 95
(br 151
(br 122
(br 79
(k 7 10 0x4347eb44509320eaa54158a454a568b0c23284cd58a1554ccd59acf09bb0e361c4ad3464e13a798889ab145ba6a8b30c4598711548cf4c89a9b49fa44cf123110b29aa8c62b1e3256c8895ac533e12bd)
(k 7 14 0xa730d5b0d093a65094895abd1863f5a24657a16ea92f44351909761ae4995e9a254d55062523e932bd0ae4396ed148861aa41ec932652e5baf55b3f1aa5e99e264a95b83f5a2b73542e4a93aaf68e0dad135427eb736927424f6bd10e5bb3d221055bc344a50920486c44f625d2621ab95baf55a8b222294adaaaa332d2224e57949849ed5a14e52a5284a443792952ab5aac7))
(br 134
(br 149
(k 6 10 0x196cd182a519621e221833b4454a578cb19649ab572b115a88b0c88b3c2aaa2a9ab97e945479213459629b192e55abd)
(br 93
(k 5 6 0x65b3445d82a51112957266b3c44d82658b94b91314a5cab62eb1)
(br 86
(k 7 9 0x3a92a45c1482b3410a49ae60ac313e2062e2e56e524a718eb982a94489195288b6191710a4152688a2c37b1d72b12921ec3dc4c49cc52245d5e45586186a7c654a2dc619165362e93072498d61868531cea25c9330a9572bd)
(k 7 11 0x1a43caf4d1304285829529cc30f92f52a53b34cb1f253d7a45dfa29abd65a444eca720d4a1f2b712ab116e67842a2c659177ea556253468a151152a0d721730520acf10a204d1418892dc53a153ea509da269f5196e27d96f96693f18e31d17b49139fa5ca522e68a9a7ea22f90c3187139f8b7458b90aea314ab78ba0c6685f20d8616e52a22a927ef989a7d7b55))))
(br 140
(br 106
(k 6 10 0xaacb4b4ac74d29a968a12b4cd90a2c9e856c5e5a9522a529172555e25a9525a8b66be46698644ccd424c318666d550619a61a136948656212af22ac356af421289a76a52bd5ac7)
(br 102
(k 6 9 0x90a7cd112a2dda3292424a9a2a544427d328891167cd46584f9f55596be45289d1d66a32c9f0e29d14a5bb3c22d175196e659d6aabd)
(br 94
(k 7 10 0x4fd09056c5d4a294c5848c527f5589cb4518cf19e911d5725944e89d48ae44e98ac3989674f4cf142b114628d0ac584cd44ce8e5b8fa26490946d15784ad0656a6451b454a13a35b44678d74f1a2752b5720d69928cad15a4fa5667618266ba53c8730e6a9f2b4b4cae1315)
(k 6 10 0x9961b44589f2b91862e562ad18e25aa9254c75c94d18f554aca6a7da2a514a2271125a3e94a4ee12c122e9098ead58909679111114fa8c44552908a58bab586c5))))
(br 137
(br 170
(k 7 12 0x12d66c5c222c554820652cd3f5058bb0c8b8ad414fd638c722e63ab48898e8bbf58ab102dc6f4492a4b4da52ca62e2c4ad10e8925aa563b5432d0e4453e11cc714a88a7e92295159593113182a52a58b9110a1309629922a3160a88aa42dcda529333dae67ebd13d6a8a34456f5e8bd32d9a2f46289f5ec45fa31415c9f3e94a5baf62a314cd142d52825296ebd1aa7ec467ef9)
(k 7 11 0x5eadcc7263171f23f4b13562ebb17a638d53f505a49052f67e5350515d489113a9312bac54faf5f3470bd628c5829117e93731c5084a5ab693e58a3e4d532c3faf66387a2862abc2b5626aa84cb10252af62a2f45ec5462a63054467f2b))
(k 5 6 0x294cd3f4669fac30a52e62a17315659311264c4ae43ae5fabd)))))
(br 139
(br 141
(k 7 10 0x294b12f45ea149ba9eb719a53d46294c3069acb350a60a7cbb186528c3126b95897aad0f2214c129c955481aed2bd1512456949dcd731d05cd361a19e5bb3457a145899e958e9294343f8cf3a9272bc2dcd74f4287f24d2b1d5e8609673b08925cc19dd3e0a555370a39da4294d3c4c93717b4fa6cc5ab01)
(br 126
(k 7 10 0x266172bd0ba5296ea18e86a97b3390858d645e9ab6b14262946a514d5085ccfeaab796c4c30e6a57857986d5a493f1731d0b7a7ca48e94f5ccd57b01067ae57a048ae57b35186529f226ab12f4a55ccb4a63e4968489734f9aaf54617a568f9618a589cb56f0d)
(br 106
(br 128
(k 6 9 0x9dc746190e379494ed034d187350de30e6a2f4c30bd61cd46f0cf2267681a6a8c33466a1d4224466b3c59a1d7a57dac5689123a952cc2b502225674d9d942284cd12e67a457ab7)
(k 7 10 0x2b4a125aa514262863a9456a05124c46f1f2a5b0a8c12289989312cd5a252449fc96a3b6150adc508f94c57a12ca3a4860a84c518b3115a204ad51a265b6b26a274a72b4a1a68875290910ebd10f2db58cd5352d12d5295e83226a7c742bd0252ab546089a6b342965a5ea0c5293b4a8c350c744b59a52ab56f19))
(k 7 11 0x10d25ac519acf18a4650110e52c3562334c514b0d19b016794c4350167a8c3460a3453166896acd5a2cc56d557a0ff1d50820e76a513a3a8a5172899d65abd0911d4e24495a15a850d67596b363210abd0855eb34336770580848ae44ee66938a18ea9449ab45293349d2207f52c769621c68a44b942af61ab7))))
(br 147
(br 106
(k 7 11 0x7b50c842867af91169f949639314f49f98e1b517559085ecc42f5433d7ca44458b5cb4de2125b2b2a6a9e6732c98a7b6b43cac117290f637a66421bc59ade92ad14956894a2c21d35948ada4ccc49a6a99123095e8948bd2b6933317a56c258ef52d62caa4a9c9912e6784399ea1b5a2e423d465c758e3d4af23b095989aa528b252c30cf61859a1ccfb5a6433cb39ac257b01)
(br 136
(k 7 9 0x61d54cd06197b2b96b14212a4a7d9e2a6b3b2c3c9524c94984a7d7af518a52887608b928a972957a25c893056e4ad9e10eb11f29f1f26094ab723a4face95b3d4e1dc6915a95b146698a871525c94a7caf44188329d3e2e51e51b3d870d)
(br 141
(k 7 9 0x8ea9d092cc8293e41529488918eb44a4848cfd354c8ada7d498481dd22b70b34889351a7da2bd0918e96619ab7688f519e59a6227da3531a33f5ec04539862f6022f42950ad13053e2cc618cb68a7d462f4588cb5ba9c27c7729b0c5e893224755bb45230d)
(k 7 11 0xc596c4c5893b24d4b0d0994253ef520a5699a1a2755e8b90d22e53b8ea942c4eead1722e5a2bd868b31294c494cfd3284af43a93e27d460ea2e9b4a52cd22d117215a52ae54e5a49168c35eab709966a1a0da48bd44c532cd68860c35621f43d52709264848f54c8993453b311094392b5c8791f44fb44a9a65eb151154f8b11a275898b91f4d18687d3448484893ea368932937ad357acb))))
(br 155
(br 106
(br 128
(k 6 10 0x19c57a3c43932334af84acc24dea57894932fd43b1c14f7e898a1ed72919a7ac651619e98d25356191330c6199f4f4c94d4d612bd)
(br 122
(k 5 7 0x4a5472364ce5284a448493f8ca52ad0ea6199e5b9971d23a21e6653a12c7)
(k 7 11 0xcd2bcc352484986bd14f6695e61be4618a726453b34284bda2b0df27504cabc9697b0930d1e2d74518733338cd65cac424af5994d212af0bec35e98ead07530ccf2dd7a31cba65c746094a21c5b90e8b14d5688795c244b656995987d4253128f1515ab34ac4656f3f5e8752458e45422ceb4528b31021d129198d549f844a3ccba2cadf313)))
(br 126
(k 7 11 0x2272b12b668cb44462cc6269f1137c81d62af544cf90b9335331d68adc31d725789594f5650eb9868264ce65caca6ab30d3e626b1202435eacf0b7244a5898a5445ea948f544c3d52295a034d5c85cc345c8b98e85b90f0194bd45ba225856b29286d95727cc4d161f288d545553b310b2ae4af8e96589c04476624a531a59314a4b29abd5324ad154c42dd478abd44c68e5bc4c5e5315cc75a2bd)
(br 136
(k 7 11 0x26661d144b54561b1427cf962a6a18af9a2b3427d4a4cd7a2f4a561c745292b4754501fd4ac396d557a27ebd3e59a5246727e7b152c32aabd3e58b1325613f5157a7d8e852c742b4755b97b13998a28ea43ac45299ab719acf53856a56c519a62a1c4f91e51b3ca2854d563abd61c3427c8e94b0d6184ce3b0d6791b09f48cfd455042f88aa1e8e21a5f8eccc8e95a1323396ca34fb0c33cc54fc257af5)
(br 141
(br 122
(k 6 10 0x8ec3413ea5a6a3ad118a1d452ab61a0eaa53353e29427d4a7511d3b93e9968b0c1ec4989961a5cee0b2488b780a6461ab67e0f2d1146c309361a3ab893259424689864ccd53ebd)
(k 7 11 0x61b147cb343b8c34258a42566bd02866b0926ac35e8c362852be44885f30d473566a7c5897aad0d18e91d5ec045e90a01da157ac314a5e8c17cb353e1a261af602186b12622de9e61af55a172b4af42956e67a9cd117a5cb0e3b0d))
(br 166
(br 91
(k 7 10 0x1f2b92328e83ac75a2a52b42cda2cd172294854c9a28486693f8ea15098089f404911a27515a3e4d1a58d1428ad849fe26bd0489534b0cf22a8ed7696994257a4a51d23aa123b3168bd415aa517a22d5ab98a848986ad8c8bd3d43a94a5ed142f5525cccc3d54e688b961d2e3b0d)
(k 6 11 0x1423eb1462b340fa86a5a8762831cfb1913ec54354ab123a4761a8089f7ab3c26656c3562244cd21a8aae4f516b5c99a18ea1899ea9923a3e47b898f58a9f48a91542a6ad115a8ec257acb))
(k 5 6 0x11d2628cbe444e2ab1099c76627c8b929ef50fa5bc4c8989f7aa1e2abd))))))
(br 159
(br 99
(k 6 9 0x294f522615ab12961a7a8f513e3151f135ec4443496c4d623d4b911e2e602995ebf40a537a3e26292ad15b3329dead5)
(k 7 12 0x8ea84b719a5ec6c28ab930d1d5e94516e91668c362c444754a142971124aadca7668a12f586d514e334b3ae447b0ca7888c333453ae5fa11195a1c8ea9d821731d5bc346a87e83f69e995baf5722dca766c0429d3e4cd294762213ec12e48e89794af5fa4044050eb36a89129c4757a9923a94d3d6ef5))
(k 0 0 0x0))))))
(br 103
(br 122
(br 89
(k 7 10 0x1017e88cc05ab6708caf60264adc314c9336224a5fa233010972b6aa9c1f44c8fac933622325fa48d1d18f2b6ad744a50e314cd3254e2649485292a6d95a1c66a3aa76a929252911055c9ab1d1324ab256f4f14e2f4cd8485e99a6717a20535669f69e122424995e99b4d5b82f4c9ada8c95b36224d451c249e99a4f4cd51d3d1d0954ca9e336132b1124f5322f4cd84c05ab27)
(br 83
(br 99
(k 6 8 0x256c12524ab541930d475820ea95d351d6ac9c21a9f608811d494a45aa3059221a3e986c11863e91ad595cbc3a9fa0d72f28d8a28d9227c9aa228e9d4528fac960835a54444ea40a8dab37)
(k 7 11 0x9ab54528ea35b042662227e7e86797a666a648fd6286719a5b23a82a126d0f233882a743cb34b64fc2dd5c80c9c52a848cb14da255317ecd5829f08512f52bf4a362822e728eadcfd5c84ae0aa512f416568114a4ac742951912a7928a7d8225efd11a4aadc22d2a254fac128d930d))
(br 149
(k 7 10 0x106bd17ab911e20e5e2bcbb12f41af59a12f6190e8f62863b0c848c761a3c4b90e3ba657311052932955c9370995e8bd66c9c2652a2229ab357b5714a133352af115ecbd4220a43a7c19e5e4050ebd1325ca542f5421872f4154ac747b040839989ea0c4961af497b1d42d5)
(k 7 12 0x60946c50a5608c36288b30d730d16e2dc6096e51a5f6f1824cc3ca5ec3426227d16f0113f8c93330e52d5508fd18657b54848aeb55163ea8d8abd18213ec504a8eaa545986b93261a23a7529461b54c521261ae58e1869d0c79792aa512fb78c36a8c3424c780a8414d8ea30849876f186c797a7d7a8f))))
(br 128
(br 89
(k 7 10 0x84af410ab12f66ecd1095e88ba149566adc4264e2f445d0acd3166f1b05eb36ce14eb92bc2bd4ecd9b8428955eae4af0899bb362efd08d12b8ba5493a2ea106b9b89bd14ee21c1e6ae6b95a655e2f4a1277371274fd42a723255e56285131766895cd455cee4dd0e2bd46992561f6920ee6d9dac4cd0a34caf612d5)
(k 7 11 0xc1084cf56ebd3348bbf466a0b2b1aa7e8bd17b19518b917b090a35eb0d1e2e4cd16230d564143ea54bd0ce7757b5656c504356eb93060a1174f042d3e1b1b3058a1374f6af0d12aa32dc50b059a19a5ca14315023152aaf17266895146c757cddfa2846695e474cd2be56950cd4a90930e92335421ad2b4d4518a3469fa8157c5c2c4fa6195e102af0ea40a8c8495eb19bb1daaa7))
(br 134
(br 89
(k 7 11 0x2727ecdc9589f32444c452b938b923ab115ec92367e8a30a14fa1622cd9ba9c3264e2f451b34bb326362422f5059cae45eb345c99b1d19ac95b89f2ec3bb25fb4f009537ced9232464a9422592cd9cd3d4609cac50541ae4cd0894a89566b256e192af05eac69eb9335fb17)
(br 98
(k 6 10 0x187110c34f84459a28d4a8b30d073911e5c95ec90856188566851d3c3ba6e28e2f57446722bd92a71862e4cd538b92b2c347888a0a97a0c88906b911153b35832b)
(k 7 11 0x254639d4c914f3e8b12943f52a52add1610a5ecbcaf3045094a3f52a2945652afd58ade2e294c161a0c2d647a5e852958644443a848284ba2cc397a948294a8f60cac22d6e31d5b8885092788a2c7e9055b9dd060ef1b20a638b73bd5c3366f118e8fd44592294668c752c4656a7)))
(k 6 9 0xc333429e3629e22212b36ad543569e0bd5184eabdab4f598a5146bd44445d5e2f58684b566f390889594bd42a51f288ae44454ecd608bd12d41a94418d68ba1253abc97852a0ca790b0dab2b))))
(br 99
(br 101
(br 151
(k 7 13 0x2e4d12b60a053438ad37ac58a1233ea7c3e92d3147d4f9944fcac2dcfe4fab57a1f2a1314892627c86f44a4411aa73790f2b098a2aa737ab5ab13053a12b162857ab5aa22a23c9f9ac257b19056b456e24495ae47d29c5cab5620ea489134f95a7d5ec34235a229c8494ea916e25c8937ab5aa0ea4893e1fc9f56c245495a4c5154f9f57af5)
(k 7 12 0xb13d513132688876a8f50ea5bc4d7a8f0bd7a9621097aaf4b1438f907d21d8ab1050ac532454c50ea62bd61228e9194cfabd89a7c3456e44daa35484b150d58abc20b0d688a09d47ac24995e85ec042a61253bd5aa0536267d15b0958b14247133e880994ad84af4d10816296e0f27d12a4793524cfb095ebd53e1322b43ac35a2b710929d8ab11010f6ad84b555f27))
(br 137
(br 151
(br 83
(k 7 11 0x1110de88ac4c956c342655a64bf44295b0520a15aa58684291ac3325fad10ea4f8569bd6211a6b22c579bc57ab5aac5052c34ea6886b2727541582252a53041bcea896a83ebf45691f0d15b2913f2951e3e93986c1592f5)
(br 71
(k 7 10 0x61b541aac33aaf4354de1d46f1ad6e3043262a3254a609d4354c93aa528961ab45682f4d6ad6184cab4c94485e95b1515b0511217ac356c3422d6e29586f53aae43a93e212425f2ae8579530935a1cad6a845a7d7ac5)
(k 7 10 0x1d582d516e3aaf45e9224150d2f45b97af53a85ea8d92b915e214c110a6f5888728d7a28c7c89c9228752abdaac515e5189ca8d4a5b8a364b443d4de11120af52f54ac30d1529052f572b73f8892955ead)))
(br 159
(br 91
(k 7 11 0x35480ab42b51635444992ad61bd421a89569314c8fd3d4ad618f50eaad1121eaa50f2ad3aa2d1e11d3fbd5175988f15a6f21a8297a22c6f5691d1172d7ad041d54a1fc3aa3d5ac31fab49053f6c31735ae45083fa85564047aa243251d869d4ee15a529fd6620a2a5ea8d0f59c9fa9515a4e51d3aa94d6d1)
(br 71
(k 6 9 0xc54faf42726f568757aa66c91ea43a66d50750eaa56097a6486a9e4892f5051aa82ab2415923067275568a51eb113f44694a4c97a1ac6f8289690b393aab572c3)
(k 7 12 0xa10d5305112b57a5894a8b1a22b46f62aac3d5fa314f5608c588a7c2f5727a98a14ab33d45388ba9d86b90b14b956538534fb14509564f88564b45fa27c3e8b931562a713e1f54ec318aab162b30a75c8972bd925e8af6183f559ad5a186971a23d4c59ca02871426894e62a7c808c35c8c32e55a4148ea95a230dea7f6083bab4c50629bcb6a70ad8bacdab57)))
(br 87
(k 7 11 0xa3059ab4569a262a8e734b15a3f5a2112a33e58b571396aa9c414adc34f51eab70ee2f87723cb65985ba94d6ad9c853bd6222561bd5ac50b384bd5ab270d57a83fa9515569a214af51f2c518b111625e9014c9a2fd06b62966d54393e2e4d10894555a454f95c9ad6f37)
(br 79
(k 6 8 0x5e8faad182568c9448c12251e53bd447582569fa18293bd4fd448fd53b44588f55e85e9f45097aa5568f923cf50693e672a5608a53e40d28b5e8d17ccddfa3d45897a3d64e8b1f30929e22c5)
(k 7 12 0xb117256af4d505e9ad0d56b0c3f5a214a6aacc6194a5f56c5c6285c9d4c55e829612c56a80c13aaf5421d4c952bd4284bd6a8a50eac17aab41d5ea568751ad7ab96186aa1aad07556916f50a51d4a6b0e1ab95b88283aa961a5eae45e884a1daac506f6a96ef521a3d5aa14182c049ca230d619335bab64e8f)))))
(br 89
(k 7 11 0x15a4ed93371fa569ab013d42556e354c54385b9930d1ab01021e57096abd64e8f0c96883452256adc5b9824895ab10ad3ba22c98691d22e9699221a7ea556eb935602095415734134430445add2a29e0ac910553b55eb3f0fd4048bc34f564917424ad3d44ac874a9424cc05aaaf)
(br 83
(br 122
(k 6 10 0x182c920a57b54578a36193f370c13552a1318ea56c11860c94a4e69c9be56d582cfc1d5821d5294155a12b5688f7eca4435824ad5b056482b6334d1fa568fd5365729415ab2f)
(k 7 12 0x2bd5ad5057ab62a828c18e8c37eb444151d609217e95718a2ad6311958b13242950a57ab42ad4a82b0458c464e8b8af30c9f9b8a512b2b572b11112b5722b55ec92564455a415a2c397c34568c5415822bcc37e93f2bdab01))
(br 149
(k 7 11 0x1aa2bcf5568f52b4fd5c98b3f0f56a8c1182c90af15e8762b56b21ea6898ac1354809015c98a3f5a33f8285eb0c6aa12c50c55ea822924a972bd848bd1c49497a455293a905a4ab456ae586f513b5c95e14982a948aa0aad1eab961b465e8f)
(k 7 11 0x4cc1d55ac317a4cd098cb145e857b558a324d515eb711da283aa8daac356c046a8fa25ec9354172754aa941d57a9f12ab7458b721c6a993591aa454aeab5395e9932f848808ead5101359293aaf4358811d4bd4a4f21d546ad035a355a4397a1471d3aae586f507aadc7ab0d8208752c345b992f59c88eadcc97e8c52629dc346192964bd65ed1))))))
(br 139
(br 137
(br 87
(br 89
(k 6 9 0x55cabb241ad7a11a4493e37b1592a314a0be35dad7a29f6b28a62d5d92fd0c5b5821cee56a046f10ec5ab8811bca795a64b1546d5)
(k 7 12 0x32464ab4254bd7e8a79ad6eb91fac529a14656b261a1461ad6eb93460a34468c14b117268b25fa324a316264bf58a8917a4f9fa0ad19e9b39464a9255aa2f5464145390635ab443506474d6b718a1929cc34be16f4d35a8da2a520a0eeb7868894ad217e85bc3482bf5a227220c209ae9e8cb548c93968a8d8af9))
(br 79
(br 98
(k 7 10 0x324f919285192bd1660d2a52ce5a2c4c93e50a464a69f2d15ece41925f618b16685e94c5ea5ca3528c928452af65ead0d2434accb4cd58842b35f2106692854ac10d2182529a60a0a556ce451a25622957a2af3f648a12f48517a508a74294c14b21508b329d0a6713968a8df2fd)
(k 7 10 0x64bf4c10fa435312ae64a14a166ab45e957668b1324ab84bb7af5462f4a7a5aa6842ab6aecd5b90d41433aaecd608449932d142428955ec05fab313a448f986860c74fd4a83faf45eab4b713ac10fe3244eaf546224750a19c9fd6e60c342f5461fc755b869434a160c754a3344c4b33fa1459a5a14b0dabb044c4c23a8691928544cbc44a5a3e88959bf60ad1))
(br 91
(k 7 12 0xc11aa429433f14210acd9fab40df575684659a6ad5e0255d27a7acc1d69a225fa3f6c215a7ed54aba93690ee969fb610b39c84b94a59c7676a4d3cde5a4ad12d7ea0b611fa2cc869675721a4a89552a8459a9abd8ed3cfe3f444c34435064e4c92b4d68521aa10569fcd6bd97ae444a1a3f52a27e7f1514a672ad0a89123a9fe730d0be3792d55ca7ac2bd284ff1d5285ec9c9694d5861a98cfc42cbe0ad1)
(k 6 10 0x18218ac32fa04a5172628b17e87cb15aa6f21a9ccfc62a1b2f15a3045894a64a5ead8687cb0ca527ec97e81234d3f69ec56ad2497982204f92c4315f28ea95fa4fc52b15aaa1))))
(br 89
(br 128
(k 6 9 0x668bd43a769fadc2f63a3149aaf61241422582692367eaae852844aa0abd66a7c3366e19afd649454adaaaf)
(br 134
(br 91
(k 6 10 0xb112225592244ad52a3a2f4fd669fc529452f53b66a7c3244eaf5221fc3faf54a4549d2367e88525441a96734b10a5ec15721f3391313fcec4eaf59a1dc1129f2b59a1fa9caae5f2457285285634f)
(k 7 11 0x14a589934f042a947e94660ac4c9a7d5c589468e85e962ad10a5ea8c5ebf54a0a77c91291272a31924aab429c64cdcfe51a360bd3e52b4fabb043e50a50858cdc955ebf59a9f19213595b35fa2144dd92ad8d834672a52f49cb244386f64d3d46af))
(k 5 7 0x3353ec109f66bf45e96e17aa33058a14fa2a4251abdab19)))
(br 83
(br 128
(k 6 9 0x6299b3119ac14fc668cd608c56a8cd434c15b89fb55090ad3f58a6ab0e92314cd18617d62fd0cd2fb55434f10d264a312a44bf5620cd44bf592255aaaf)
(k 7 12 0x2b43e59ac109aaa4816190915b4557b543059a16ea58e9053348aab46691d82b04415868e8f966bf656d10ad528fd25ead28d864643bab47c96e529622b50a20b3946cfd3bd3d7233452ab497b048e8855284e56e85669350a55ba8427e6f3e562224c13e56e10ed152a15734fab91d1a2911922c50afd2b49ba8d5f0d))
(br 149
(k 6 9 0x7eb34528aba5ea5609fa3bb142955a7e8a5564434c5abc14529054550d3f5872f60b4412f5eab417b2f86bf57235482a5efd0f96a8f97e9dd8a22a1732f7cbf5a2af)
(k 7 12 0xad28c53dfa1d442a24b1978234755097a5312a14d625eab4fe4bcfd57adc6a93e578bd3f4af5cc042b4fd9783497aa5518fd14a8a9f2a357b14306120c55ea8d4a4bd860f95e99252a8c64bf55e1122f62a28d391554e4ff2f52c356ed1)))))
(br 91
(br 151
(br 101
(k 6 9 0x4c9fd9af93d425d5a3354f0d1a28684ab5484af49889568a1acd5d8264da29e1a5ebd5924f20a5e8d12be1a20b312547cc64aa8f941662d11625387568c359a14f0d1153f8bd48b45ea9f)
(br 104
(br 137
(k 6 10 0x4b45495b053d40fd45bd672648fd2f464bd6ce6b1fa193053f50a0a27f5ecc4529fa252ad8a89fce5eaa11422e559568f52f592112564eaa50fe14b4d448429234d3abd6730d)
(k 7 14 0x5290e5e8aca72a53ac3445922255920c942bf53ef519a8a9157a91586a0c6681ad4a669d4870669232749c161a20a8508ad3505554ea4a5054893d649b494a0a1fca31b450a469a8d1050ce36a6662cd139283154c992fd27264c35eaa7))
(br 122
(k 7 10 0x6d24429cc3369231326252c3fc251e1ac8f26451cea3595b0989af44f82e54a7f0ea5ea3d162e456992c3127514ea1d67264837a24369d4448b93aa3c3f9ad5a8b898cd21c52d342728b5cc143691211f2309193d6d1382b254f0d)
(k 6 10 0x1d51e8b082ab5521129344516a720a11e8b06b23e673f5e8bd1fa6697b5517a23d5582a44c97c8c322c5e94c22d0622cea891110ea5894c29cea8945ce49da0a5eb244595e5eab61b13))))
(br 134
(k 7 11 0xb91131ea2f4478def5a6d3d722f453512f559a2c8288315a770775694d3a90e82a3d72c310e4a94d2ce0a5354944482992f59f87ad34658c9225eb054f83b966b90ad5c9934907529572a123a2e4a9828952a592f5a7a9c1d6724fc51a7c51abe9a2f4a6a72874783d53e2b5393ad362619a29b3952a2566085a78cd4fd5c28d058e992f553854c141d5229f0913aabd96d1)
(br 122
(br 104
(k 6 11 0x15311f672cc4a99a10a4acf50513ecd538af23c66a7d965b064a2566474c92f8c959d1e1933d0eb4d9f9b46691e23a95414cd53a2609f66cc5963348f27d669122611a5f53882a7d66a3)
(k 7 10 0xcb0b366d3c53d1e0d62d8da489168f848c132436922254a34fd044fc24649096a97a326534f59d244784aa3d324e54d5062650499282325326d24566334669aa6d2442f882d344aa0b1d36a8a21c4c5aaa6c149548aa54f3f))
(k 7 10 0x84af42559a2bdab212922f4f94795e1525eab53919b119fae46597a428ea3265a15b4d8a865a7caf4fe0ad12425989915b0918259b4490c757a13f2bcd6aab442f53eb366848acc27d972108f19a9f2259659b460a13f2fa9ccb196bd2cdab01))))
(br 104
(k 6 9 0x30cc9538cd59886a9c5e93eb348c6c436264352b5296629522294954be42ad1921f29f9b886be42261a20d8a9f898a51012b6f59caf437a72c959a8c454ea1d5121d4ad21a8aa7592cb)
(br 122
(k 7 10 0x4ae124cb2c658c50fa1f58acb19656a9d5219651a0aa78685199aa721253c149959b2465853b14cb5484ac249910e66a9ca7a92a359b545995a518751aa51b169e256ad0eec511595a3c23cad4894f51ace121dc8f2cd32bd)
(br 128
(k 6 10 0x27cb32b426b095993d41521254a356af4414bd9fa1a146c959c6ca793227d624852b4348698a9f10562acd92cb25662884a3c61a12c55e864cac56a6451c2566d5)
(k 7 10 0x1ab2b19a2cdab210f96692b3e60a2b54f147091113b95a995eae42f4d55985eab67e2cd1132c30d3e5eab4d59086acf41869f51a25f22f4abc445282da9c8f7c966d510955b2e56c51663255a1221dd4665ac465a0ac95391b2b45e9228f28d870d))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [105] [107] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
