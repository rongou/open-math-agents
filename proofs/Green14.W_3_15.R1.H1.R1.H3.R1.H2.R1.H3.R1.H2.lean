import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2`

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

def rootR121 : Nat := 0x2000000000000000000000002000000000000000000000000000000
def rootB121 : Nat := 0x1fff400000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 102
(br 124
(br 85
(br 123
(br 153
(k 7 13 0x888912468ea3e811fa6591e4cc467a98a5483a1623c9f8892d444fd8fab48596584a224463a4751147dfab910791a3a8f82b4654fcdcd323f4188b14889119689f4b437c7c54af453cde4fb4e3b010cb9484f93d2b46537b163a2ca2b46562a7e2227c24e3a88a3da64d5922bd2947e8215269a169315ac92bea7c44a505291e710e311a7cd65b0d)
(br 132
(k 7 14 0x98cd50b34c3b9112e4b14fb14103612b45f91e719582048d5c95b1524e9515b353162617e2e53f2b11a62c4eae5b24e9189398b3d4d62610ab9105b09c4b097281105a4ac65626e64cae1a31464cd505989b442d5a8692362b1c18b119393d282c515f9a98b31898813249f2bc2e47149afe56fd)
(br 76
(k 7 11 0x34c3163a9aa1a0bf7ed2427dfb3d88cdc88a1b2d2564ae1a5249fd463f05123628c546a5a4360b5d0c7969374b61a4d6164b62223f3511f40ddc8fa626f82d3c226fd4a9055c8c7256fd86895a4e88bf58b41)
(k 7 11 0x1130952463f7b0913f52a1fa81629729f12789a3e770e248d8ac7096cae1a25a2e60b2b8a81bd232d18a468da48c163e4b62244c2b94d4457e378bd2153e910c589b1c43656fda09f480a228589323abd89880c9cafaaea5a7f1310d9fcae820af369232742c173154351e2050557cae9e8b))))
(br 98
(br 126
(k 6 10 0x126d310938abc4c6831121268a831323a28cc78992b88cdc4466e204d14ada60d340c35111a6cb099cad3d40abe83170be3791147845a049bc453e5055f271a222e4c9a2a39ba0b1f)
(br 138
(k 7 13 0x27c4ace288a2c88a54445168d089d5ccb47e824e4999ea6b80824cbf4aee6af11ecb24628e831f14d99bd4e210e5123e80d0622a90cb3d44791aaf9187d21c8f18e8d8884155e6d31d26b1024e9288a2e4e22d1715efb36816e56a0abca0a2eae22c2568f8889f11f4f7ab4c4acf5478f538abe664cd2744ca7a7e57bec3ee6693bd58e81)
(br 132
(k 7 11 0x9bb4c689632724e2c5055792b45c9ec9d37699b445885a7da62569324689d750557d5c0df5724e8bd2438bd427c8fa0c4516292658d11c5ea88a3c91a222226d1be629f6995f332662229f9b882962af0f53589bbd6669f9393327cbf2be2e13d9b85186a14af21a7d86789a4c9ec467ea30f54e8714451a32c3d507111267154849abc6588388a7d624444c5375fa4c4de9e4fb2d32c7)
(k 7 12 0x89a4c44d02af2831f131504d1858993ec5198f4123ed189819caf22cd146d044ae82999a2d388cd447e0e34d378885462265266d380c7406d45a0c4fcde16283498b84593422cd399a3c6984fd042653f3745b462242d1148cd350602f511e31cde41d134ac53e72a0c055e09ca8281578993793f0b7a94128e3f05))))
(br 88
(br 138
(k 7 10 0x13eaf31c34d722027ab1cd3102af3eccc12e57cad7248e1a31d277ac246388f1eaaf9389731c4b9469309b3e9724ac9b38abe7efb09b27e9323ce223c519f457b2c2bd1a444fb4912d103335791e717a8a331c47936af1363eb4e0234c4791aaf5c84fb1d5b17)
(br 122
(k 6 8 0x9993ea331c95a521c666af18e556668f822e71aaccd3d57c842f8914cc84a2ea347890a53334f484a2f495794d4143c9093469b1114999c8d3f27)
(k 7 10 0x479c493a1221a712b65b2313d84a4e1a3336990121b3396c449695e8f90915e47cce22c92162e49ea5b019389eae50107d96c35a6850e2434fa68880cccfb0ad6395e2049924da7179088523c658cb216469f0d342c755cabe13551a227efb908af42e1217c8f14f80abd1f27e4f05)))
(br 78
(br 104
(k 5 8 0x85a664d4b64997a31d337ac2442d01968715ea3e2f438b1deb27)
(br 128
(k 6 9 0x12312d52a0a7ac842055e2bd1f8e8a59684d19453d5e7d828282813eabc40a7ca09a654871489bdeb27063d3e461c4f507140abe2e27aa7cb4af29ef5938a7bd66628c5792e51cce3f15)
(k 7 10 0x28c9734c51a422dcd3ab921267418fa045b9a69112d85a3e0e2bd47c488e29bcb6673122a939334550bab864c84910e285cc65a28e3ead192488e226a2bce33384828d0248ce453d3f49a3ead0bd9f92b4cd5e28e3e718ac3486a2e0e3270e3178a9278f87118e69a4490a2a49d33a091f82a0499a4299268d316d3324493b1cf24c49c93349d5a912c2a783eabe7256a045fa6652f5)))
(br 73
(br 143
(k 7 10 0x12b1dc6f9983bae53220afd68a5c3e9323f5a241493d052d3b85c95a688fd5fcfe2ea317240561434e225aa0a5482a82b94c84848e7314c5f17a3695cfa21a711f44ca5aa0a5499a8282ae6563f5212432d5062eaf)
(br 87
(k 7 11 0x3ee2a812268ba224fd179093f27f2b2431740cf453e6627b2716190cfe2653c398fa19d024fc9f9cc99d3ce31526641642415fb2995ae4948718a894a0471446664a67e4cc40ca44cce3158bc348a915446664ad491062052a454e34f939114842fa044ae2a4550d999c62ef51339f933273218b8409733d0da9987163d3c0ce81a7bd64f01)
(k 7 14 0x254ad22e86ae4d116e17268a8e4e2545cd2b1724ed169c043252a24efb4ad7222d5b1522a4558e22a96c5da610b989a295122ad1c441652b9404949ea1c48580b4c22a7180b1e4e6f07745e4e15b159f830c548acfc3d62a4ce032769a3c8b84362f159f88acfc80a2b1725a9bc2d8ebf)))
(br 128
(br 53
(k 6 10 0x28c6887da2aa92dd473f2a225a3c9a29f4fd2f330f54fc9fa67154b552c71227da66689460b5bd5226f27d8f27037c9d33a7847c9cee12a429226f8b85eb44444bd6897e7ed3)
(k 7 11 0x32418f4f45e464fe3e47c1c4d32be227a8718fa06671527e9988fa0469b269a2bd1f26d0a266a52672338c848889fa44e211f4b92271172853787134d1e4152d14663d04216173d22a7aa7b335788d2a4828a9ba924851a22a4a0d75ea8a90b96c453f27))
(k 7 12 0xd30f532d2dac869b2cf51232d9a8898c7989eb274b44b58e1faad344f593cdcd388a7ca5a6ebf2831f09919d0212b38c54a0bf5338687122a5064e8124f117a855e57090819ec9ca092b82c844f55540ccd72af)))))))
(br 125
(br 99
(k 7 12 0x7ac847ac250d12396898c14f5939094444795f1d0cb0d222f599ac4548af294bd17a52cb457853d1e6b5ec164f0115a4597e45c3dc9d5f0b13228caf93b14106234f6b94e88f0de83548a3088a3e027aaa44e893a8d12af09d2bd462bd16ad64824e54d3d1e5fc0424f2d4e6028908957b14968449ec8b57996ad52853e5a5e841a93274cdea1473291a7aaa5968f146419273dabd6315)
(br 134
(br 138
(k 7 10 0x22ea32564b5398babc1ac931fe560ff4f0ff2b8bb4c498f51525895a931825687932502af3f85e92697488f5192af24d473f0fe555614789325c2a6c252561555828b67818d267f17a182a9679494b56e8b1269589aa0516afa7869d247a95b411625e8cf5793549d867f33)
(k 7 9 0xb70bf5287f5b8930e28957c2d010939f849cf52f2bd4653d3f45cfe15d9fc452f99ac44bd3f518969eb473f891a5ea3162af6283fcfd9e324bd0c14aadc519415bb1423c7f2be46595558eac48eb3e6709))
(br 92
(br 138
(k 7 13 0x27489444cb47ccd6e53d3f67a2c1128f266b724d5217e9329eb0af53ad325699a4e2f4939f8b0aab3301c5276199cfd9e970d22248f2fd26a32468b88b24e4e535619592719e5556149cfe421272bb24b714993a4d464ac222aaa4e562b5174f1a6468d3498d32b8b09c4ad67cfe66af)
(k 6 10 0x10b4c408b1b6c2af85cd42dca32be031d15e23c9724caf9382bd9f3536857b154633c68aab1d99c2433cca1a70133eaa17e579930b12e57b3e6a2fd3f2bc4b97e5555f0b13f57b3e0b21))
(br 155
(k 7 12 0x1fd9f3f18aa313f3f93f8084d52f3f67c849e8cf7aa02197553143792e648936787f23d5233c7f5888f51bd613330969ea7f2028f4587aac424cf532b142b96f0151c9c5295223d7a11f015b88ba24888ff0109fa8c5290a7f96b448eb1562d3)
(br 78
(br 176
(k 7 10 0x56b266a52a0b210a54164212789ab493b14d1b2a4c89889cd449e270512640c555a126a91068aa058a4851580abc3464e4051d4566620a8990af4999314d457a0e4e20acf90841c9c998bd91cfe2af5)
(k 6 9 0x8aa2422d13131925e93349d175ba544ce3a4cc99abe2ac511796b448b9171472727a9ca83338a867a2c8ba4d3f90bd469946458a7ade5a4552712f2113653c5bcf517335e92722b3f0d39ec5d5f01))
(k 6 9 0x15b053d48285ea942f4af52c745ec16032715e5e99648c2f5162f469abe7f3315e2a4895ec9e022a41fca393854cfe66b17a95b15))))))
(br 105
(br 134
(br 123
(k 6 9 0x5eaa44d88f498de222bd4581c65abd256bf68a944ccaf8779f9fd361fc9992b3fb452eb10839b8bd978b111616d374dc766610ab10babd0eec117c2f5fa2c50a60cdc60a56569f)
(br 126
(k 6 9 0x2942e69e5065e2bc44af4cb8bc544a912224d14c57a13e9325e20e9e8b45cbf5294f14f40c5d5f0b02bcf3330cb3cc5d4ac5)
(br 138
(k 7 9 0x9d8bd305eb3304f9fe465a4b9958c117a4f4b95b9aca49ea8199d3c2c6121c46495b49a8e820794fb04388b92758258a5c50676305ea8199cbc1c56e60962254998fe710a3a5a6749498a317495936715787112b499164dccc608b7359fd7a4cd9717)
(br 132
(k 6 8 0x448c154b1424d9632d3e12e7f12eaf0ba9f3a93745c24d3e3fcac4b89bcaccb4fccd0a07f65a6caf2469f22e97a4d8ab1)
(k 7 12 0xc93447104fb450a294e2bd08b1ad124a922294e2b706f20d4a5b8954fb0445c9d60891304d15bca40b69fa7c0425c7f609525b8a908368a957e267371a248a67174f91757c2c0ee4c53e65136711113a90a7d998a31d485996851124da962e28c974143f8e2a51264cc7f4b9234ad0b1063baa3334f95b25f3b51a15a2b1)))))
(br 92
(br 128
(k 6 8 0x2072345c6090b42c9c8bc8440da222ccb8b86f23caf99c745053193a43051419194f938cb8b888a3caf32e6715)
(br 131
(k 5 8 0x990b184a144853a9531425d627b98b1d081a751a64cd42be167ba4305)
(k 7 12 0x445171972f22e445179f97c4996e6f21288a3c7b8fd25e8bc8616bf088a0a8acfd6e415154bd2e153094449988d54c551e2dc9d1ee2429d49a657e2549d264223332da3c9722a8492145458c268e4851712f092427ea661673067848711023e8e26317e661330590882a647d7e890a2a7d0ea23d0220b613e899c54a4881a3c14e3092da4d5f2b)))
(br 155
(br 122
(k 5 10 0x16e2a58b090a962c445f896afc4c9fd6e0912a4c1328a9408f2106bd68c9d3f0b)
(k 7 12 0x14abd10a45d4ab722e27e12b116e4e9ee2fe16952124ccfd8590b8b85bca4f716e5fc2d2b3109d4d9264f81fe16819eea55f84c52688c2c4b616a55e8950fd4b4fe5292d4fc2d6e0cb1125aa522e84d5562d10bf2224463a9f5490b26668c45175289b28c9f58b1423d164b51d6884f890a3a9f5e96e8b17a24f0b5b962d1b292140eaa27d8b01))
(br 148
(k 7 10 0x8390927f077aafc4cca362aa43a99648449c2d2a1964ac2c4a997217aabc45d7e102af0cb83b052a17e579968117e83b058a2070709faaf2b41e06bf68a944f612485054c83fa6ca32bd8a8087f25c80a8da2b11175288192665c166222c9941c4fe06849fb314a8954143fa56b112b4c94a40d2d4ac2da245d3311653e169527e2be4f0580885a74a7a2c54c24d121224f4f85a65eab7)
(k 7 11 0x88a94bd1053d64614b2b41e3a264a0aa622c50814a845a958a2dca97ac54345338e9413442dcbd8acce462bc8a9eaa928e4f0118a6884ce9f157a9054b493a671527b172664ed33a791713f333467b1d80895314d10c5828a7c752181cc4a78af999a3070834f8f268a4690899d3e2af51418287aa7e7a4164649d338e8a7c8d274ce2a90c06c29d)))))
(br 100
(br 69
(br 134
(k 7 14 0x5cb3c504c1978891d55e67bf44fd4b8b8c1404549367e8af8593542cfd1faaf49d065e27e5799ec19594910207557926ad38a02609eb5519e5ccac2554960a034f99c54529524455a44d2b4bd664bd3344c5ccad5ef7)
(k 7 12 0x93c0420b2198a26454a325a82a2ab780a747b87bacc85adc899e8cf3dd0b0cf5ea266242cf7568cf7a87aa0b274b482c86033710b22a7bc4d5a15e1c55b157a82254aaf80b1c8b8aaa0a7ecbc486aa4d50511297958752167aaf859312630929a429fb214459e42513444fd415ee49c42d0b21416022f49315aaf038abcb64452f2b26688c062ab9))
(br 132
(br 92
(k 7 9 0x40c3b967131fb0d1666394624cbd40e966b27a4362a44caf40d27679ec498b74e8932ae49b3d2e274970c2204b61d4851352d9f4c62fc9722a3a96ce29357cac4e92626a9e83896e56935781275795abc98a6e95b3d2f0b)
(k 7 11 0x13a3dd0b4f66e9511120a9db0885cc513638a32632d26b1140c40c95cce9e2169ea672b3992b7ba4e6ead0549fc1cd5a51b3c25e662a4fe27a8151ac66e2c44b8714dd270b63bd49a8568af38d045193a56c9b137174acfec18a8aba672b6780753892a9395aa44ad26255664b55a57cd5ee1d41c62a9307538abc0ff3f263334dbd5630d))
(br 139
(k 7 11 0x10310da58f59b9fcbf052e57155c8b713338c2cfd86abc7e87ec341c5278ac045491558bd6962242255ef52fe16c720624cb95787f12749c04404f5a5c542fcf549c2d8eb30f58a8fd11f4497f153d4c243440606969157a9ae96a30579332dc56020fe7accc7ac0e6e3f43d666a30a4a829ca665b2666f8aabe1a9b)
(br 153
(k 7 12 0x1729bc4457c2c2bdfb0d20e809353f61a2bdea831014e91f3d47ac0e6e2be1a9b1ea5b886a755e10d4551ec733c42d155c93d456022573542e1a52c837aabd260c77a88f808833f61a21a83cd4fd5ccec47a3e6b5184ec04809eb370a9295823054651c8157c3536611155496e43486c2d5e17263c550d0b963c2d2640c9bc8425caf86c55366f)
(k 7 11 0x44c7ba071f04d8fe7eabcf7868f707146a42af5c90d24f010ad93bd58f151ee2fcb78189740d66126b92b44992eb36387ec3490ae4809eac757c2c9389d26e0649c7ac0c49a1a7ab1c48572869eaaf85927808a926a7e98e5c83fa561ab317242895c366aaf7b882cac7b13a2e55f0b05cc7d0b9a8c796c0c4465a16657c2d119a85cc7e0a42d3586bdc2e6162be3e1ef2b15f1f86bf69e7d)))))
(br 95
(br 123
(br 104
(k 6 9 0x2cc9687b4d48298a9ac365631e4616c86a6cfd8fa7c98aa242c88a367a44d112268fa228d9a88fcc48f95181ca60a23c264ff0d21a2647185a74499113db1e5aa5)
(br 76
(k 7 12 0xa91fc31552c710d9da9652e066b2521230d96c2c254ad2830d4dcfe388d614b510e29b93a86cd49b8a0cde1a5cbf65631c2e58f294b4a8cae169311d414fe44488a066e2167eab6520fda5c4c3f98a7e8fd9bcac40a9696c2e1a4358e7b0959489898b039b8a0a0a969348fa7e25a95959fc4aabe1a9b)
(k 6 10 0x103245371f2463063e9f05cc5496c36564457a434b905cc4522639fa9fa09f416d3a63896cae1a224ad25505222c59b9230fd95a4d7212d3d92b49ab449ae59e434952e57b09)))
(br 129
(br 133
(k 6 11 0x50e5298c5c20e86414a1cb53a29e835cc7c20c48a4e521822453b1f4a6ba0fe27ca52dcda9b14a568fe63a4c831024192699a88990fed109968a444cb1e5b37)
(k 7 12 0x14349ca5370c591a2e94a6283891b4494c5e0245e6e6b0cf3e8933141072951b3c548b967937629ad321fc295113fc043f946c568cec4e83fa74cf849a223e254b98ad3c4fd5723e90a56529b9729912a949729bc24948b98fb45272b22a8087ac543d4e24a9a31f1a3014e8f53441fb5188a2e8fb15019b82e982d104f9b90934656b72c6498a362a66529b))
(br 99
(k 6 10 0x849fa934043d9137eb147a81c5ea80cbc4ed2713a0a12126809eb4b8bc5434490a65093d880c844ccb44c9a23d6132f25290a6296c5c266a284cdd270b)
(br 87
(k 6 9 0x93434484f522e90c053a26d0b2a42ec24fd86921126fd5caf49593a7a895a4c7b26e424adfa0b97ea4c90a6e3e1ea5ca1a95a4c5c9ee1699)
(k 7 11 0x3f442d3f150934e90b415722174b7ea64d1082b3c2e527159591517a7ac2c7aa2a3d44fae61693038cad1356827dfa932f5727ab3e97090839eb291ea9d2e53226c4a5eb4b8b90d0cfa5c4d171a24dc7dfa226930f5a5c5e2a3d5072527b19e9b09309f9bb149bb3eb7570cf96862c351726e948b713498b74544cb14cf7ad2e12a3)))))
(br 130
(br 104
(br 123
(k 6 9 0x10d4a49ba1aad2f494a1a479293fac420c4dc8c1cd371f9b84dc7e1a2350b3f5729f08fbf66e47d020be8f93e9123e7f8688fa5c9f5cacc1be162cc3da7e46c7)
(k 7 15 0x14627ea39498eb1137518b163b150b0a331e26858a38fbf428d628090b25612b42cca7f4fa4c4050b3facc23a9f808628ad40a7e168b09f80a3ea39b8c12c4102a358acc44e965189345ade521ac1269f85a028b12958a028fa8d7227d01314405729312d2593e23c9da169f49ac58f2724648d1d628518935bcfc9b9fe528581bd37372e63f03))
(br 132
(br 122
(k 6 9 0xff3731c31d3793b149ba4ecf1066389f31e6f0b15e2055a1bc832056e0cb37885a967f41adcaf4c9430f2ad10631a656329)
(br 152
(k 7 9 0x859034eadc9b893cdd9ebd1964c92155c42a0649a8e6eb112731e167b8a34a442e5ac758885cb49367ab432c639bd3224e81a3c9d5b93706523526c758b1424e5222c9f126c70eea36286f24e819274dd8e9f8589924c9f7b89f17a9713e4b9fa90a4d9eb9)
(k 7 11 0x204b10e265a5c2356e57849cdcaf60962c50cf4987322d3e21655e525b5792721721216525eefd12927d268587d24d9f574bae442ccf183295799633cb131e921962dc8d5784fa9b2749c542dd5f290506ae9f4b89f639475555f0b1fa3f55ecf5c8a331ccb1725692944abd8b13)))
(br 76
(br 123
(k 6 10 0x2929892e47d3137ab49b93e6592363b14196af1969b238ad26e6e32d2e196ad19638abcde10b49ac5070d13e57922246c542d8e4c5fab9)
(k 7 12 0x4dcc741c845c8b95796e48c81add622062e58e830f593a5c44d5e49d726f49ca43d50632d2e5c8ad12e44ae5fa10651bd451ae64e26c5b95acb2e6071f24e8190349c8191f44d5e6f25d5a13f3720c5752d9b841adcaf94c0dea8684b89d1d4dead63849b1d31262aa9070308b98bf5215cc2c4dc49adcfe20cb951893638c721689a3e8318e6f7e895c743fc8c1fd961fd3651c7e06c5))
(br 69
(k 7 11 0x9f9b85ccecaf172bdb0c9c33e42f5434809fb1310d579274550b56824e271520693c2cf75c8af454f7123011268a9ee126af27e16b95e895abd372273f0ad31626103618090142e6e1bc892169f5cc9d6f411012f4cf2e61a256c533c67c0c5e99e408c53f572f78e8f518a2dc9f7acdc244fd85ae45285cc2d3e2e4c757c064e2b415e5b60ae4638b72f4af93c062b4f)
(br 62
(k 7 12 0x2744e87eb1502af11f314a240ab442dee15f1347e2a90ae44f847a7caf44830a7c24e16af5caf48fa565184493a5cc7e0631485bd50112b57ae64eb7202869722dc80972868b9958834eabc2bcb9938b981a7eae20d011730313659bdd222e5fa12349e2a9f24693ac58f4f)
(k 6 10 0x404f593a069d1ea62912af1214551f21662c9d0249d82ad15e63a3e9090142d1f202af9391f7bae47aa0240c4ec9c86bdc86abd1223f153dc4e844c055e7bc9d72bd23e1124ec7e0642e4eb7))))))
(br 75
(br 150
(br 99
(k 5 7 0x86ca486a1268ac4388b17ac542257a588cb549a3012628689bac5ea27e030b)
(k 7 12 0x1073444ce2a85a0e8fbd43456642d3e52c04099909a250d63091630b7a8f5294b13460e155609a2a580ca447da24ccd1888c115a7aa65338585893342d3e2b59f2b10b13acf6092b27d62f584cdc6097a2f4ad2c445a564f94967b0666153572967f06526d6267a8c4dccb9584993a67b066b33848589a27f13268a445797a42c9b58ccdef0d))
(k 7 11 0x7ac9cf70359967d8a8b97b9013dc5c98e434b931cdf155e8f74cd04265062d84ea1a5ca7cd621abd4d8c745597330b62c44fc04d6445357bb441370d5e9ea32c7aa1abd8a8af22abd7b842c3422257cad7286c5494bd56309))
(br 99
(k 4 6 0x41c47b4462a626896c848f7839ec62a2acb)
(br 92
(k 5 6 0x4793f03166f7206316127b87128284d5e2a32e66af)
(k 7 11 0x3d50940c81a12c51ea474f581c042a4a32be82314f58489b32c54bd6671509ec0d8a40e6a314578bd2bd0326e67018a9034545193733424d17aa7499a4e4f535818b12f46097a9f1a2b37bcdc23e479eeb14d88fb042d909297177aac5463dc7ba067f28d6647c4dc0c26e0651bd481b2d6e45c408f760a5420499b04fa8bb150115226ccb4091742533588cb4cbd55f29))))))))))
(br 128
(br 100
(br 99
(br 133
(k 6 9 0x8b14293acc5a8a545921424971bd262969325c42926449ea6f59cbc24d66838fd4a5412832d44abc49696a38972568221437a55564c5254cd2d2244b68e4865e9ba668549890a1295294f6bf)
(br 126
(k 7 9 0x83938a322e373f0897d8898ba4e48511243659b9a492a521f688a533f938ab2d47da4aa59b9ec25d6a126b325d5224e2fcf55995d421022bd7b2744d04152938b8a324d25908938689728c92a94f65042b9ee2cd274b45845966519d45187b28e9e284a3a0a26372f)
(br 84
(k 6 10 0x45c92c848b8f553ca7a4e5f1507f5992549c9c4b4d23fc8f58915a0890a5a6922eafac48ad06966b17e1ad2e51c6c91a4e9f92d0fb4d04bcb61365348bf17eb325e8225c49abd62ab14afb)
(br 147
(k 7 10 0x3785742a2c3496222caea315e112af45a4c5a83ed46572f85994a93378a52827da4a9d24aa791293579eca38ae4988924e820fb2d54a8f2bcf611efb5898c528b34a857c545acb51228c970f68f588b122aaf15e8b16652962579eca795eab499c4598529a44496741458af7d85aa4b4b3ecf67f)
(k 6 9 0x22688cb458c944bd1640cf60af99c5c30cfd564cdf7151151a5167d8a5444fb3d890a2a22e5a6915e5a923224975e92548d674114f4954a4e9eea27f)))))
(br 129
(br 77
(k 7 11 0x1318dd3c8dd1d3f0b3928895acdc4596a2f4c222d461248127e3f66e5759d045a8bd2529bad4fe1024eced1b579ec529664a58215d6a22ab522a92d7c2d5662752960c7cde19ca35f9291418fc6d5e8d06096c673e96a167091667d2d4fe213153d43dc94b557ac41fc9bafca3abd6621a7f2fc55e1a6f52899cb5830b)
(br 95
(k 6 9 0x48e5a1526b929a47e953410675486151a3421ab3a091145428cd72546cec2145492a40d0433ce61b4fd35a35471b2769b85493a52cdd062634f4dd270b)
(br 87
(k 7 9 0x20f25504a09bc20d46b525a48e4a949410ca20512b51724e94f41d03259d9ec33e4a235411ee5224a3d8b3226833b86a2ca1955939438f896c368e4969f0b0a1274f62148d5181968296dcd1629e7b0dea5a5aa0a2d131b)
(k 7 11 0xa92e43f83fa168324c60a2c45b3d5224c3fa2d3ab71ea3789bc2e3e2a454c24b510b7aa2d9e52d0b1ec858a5bd6823d4f69ba0444c34feb308d26efd458571ad6a2d63e07b59984a5a5a84ad415d0653e961a4f59ba2cfe23709065b293b868898da2c0f646a5496a263623446a0c951fa8994ad59ea3))))
(br 139
(br 105
(k 6 9 0x2a45ea744691f85a5417c898d91624c9ba1a7f14990bfdf6a31410eeb17f8de24c928818aa8485a54beab17a469151fd629b1262349d24d7222a81509360935ca1a8daf419c7da8dfa38a0512af)
(br 87
(k 7 11 0x22a9b21613626e2a815882dc9b0be7140c5682ab12742d0a2356a29a9ea25fa928ab11a8b8aae45a94d7aa4293840a25fb291821257dcfc52ccdfa4cd2f30525266fd8ac34978a6c553d1478aa53552748a97a59a251a26ca958859d561622c51acc598713f5025ea26831b)
(br 81
(k 7 11 0x23d526112a2f9273f512598653d4bf1164a97c8da4e7ea243d6968daccaf411334d845902fd126a9a58fd28423d022a4eaf58d860bf4937dcbc7da663ed6e26c8f5491b2acfb93ac44cdfe3d61219541266166f5a5ca5fa93949036d3cbf8a8b32567b11112598899985fbf55135bd6368d)
(k 6 9 0x16e3d55223dfa85aac23d2f5ea6c42d2a0b75ea245eb0536731f642d7e5987ac2c3bac5367f2369f8389fb1542d562248aa350b5b85c8578dcbc7e9eb3f0509eb4194a1a7f3fd668b))))
(br 134
(br 133
(k 6 8 0x2aefd579a6296667711b25ab54b95712590d2d5eb30c1236abace5e53d9e25c7130460d1c33cc17ed3d5e8b)
(br 105
(k 7 11 0x9ba7ea92249b8829f4fb9f823e76a9146951f689b29a42e4ab2d4bd22e6e17a57cfe364244a936b5919ec2f48b254772f8b91a52e2f48aae455a545192a4dad4f6255150bd38ad48dbf5134111f31a7e2d4fb1f49b5489724b3318292c7ceeb1)
(br 126
(k 7 11 0x117371094948b54cfc7d88f294975592511737b2a220cf45aa4971f6af1167da8e7669226224752f51112e57cee367b24a455521373f25cb35a857c6d1341054936205f6af12e1cd36bd9f815c754dabc3aa8c2bdf6a53b849936af16aa325d6614a7714a59a4c598574daf4ac88db3c9329e999d6aa1d489a085724ccf7dabd172f)
(br 91
(k 6 9 0x26c5aa8c89a2c558b55193b2831345cfca08631dd63330282bd4dcfce6112a0a04955196623caf26eabb3ca7a7e57d05171b)
(br 84
(k 7 11 0x4590ecf0a64da4c28caf4d8cf3051623c9b3dd1b1376791b60a2c24e1245a8eca2fc3f8849d546b3a095c46c3ed832109528e121dd4f45cb43f91b4fd4725b283b97e970b63f946b3a09a42955e1d423cc1579961211e3ba8c1de5e1967eaf7d89b3e888a3c3f8714ba6d6ab1)
(k 6 9 0x88ad48b0fb60a4a8492530642af116a087758ccc4265e2cd1f0b522e2b2f579092d43eceea31238496a7dabc8b9f8bd14a770af2f4c197a2e676d))))))
(br 144
(br 69
(k 7 13 0x236cf2bc69bfc4a43f4de3f5255792567ae43795eab9385c9566f0fd5ca52af8982268eaf16e52d3f3ed377eb3e360eea90a39da36b707f9db4dff6524a2bc7715e7da25fa2ccaf33d524cc5795c7db3d372f0b3978929ec8da14c1579251299ec9d9f0b)
(br 89
(k 6 9 0x12f1ec3f92e57c2c9695e42d595350a1bd2a1fe951fe85b28fd1368589b97a156b090fe25e15cb9b29842bad54646d5f25)
(br 59
(k 6 9 0x559fea512f85d543fd524292942eaa5950b4bd2926697bfd2b0920a49d5634dfefb13a28cd31cd2a28c3db4dff25)
(k 7 11 0x2fd52a334c978b734d3a1cd52af09b2dc7fb29330d35596f253e89b1fe5f9fcd37d8855a821526ab26c3ed06559a44991b4dcbc559722549b5a8a11fc57b4c559a68da6e4a1cc7e91b4dabc46d5ed37d9ed7a18412665b2c24b51fafb2761f69a2fc9bb2c95533f1367d89b8d93b1fefb15e51c6cd226c849f626d6a953d96263))))
(br 159
(br 94
(br 141
(k 7 10 0x97212a0abc849f61f727459b44b8978ae9b2dce64dcfb4584b9ada7330d3358ab398b72a51612e2255f2734cf64548907b479ac3d912574dad47d84baaab514faaa2cfb8aa4a1346512e25d7e6b08f50a2682fd)
(k 7 11 0x1333f44551f99a7424e7b5056a7ea66ab2468f87ad048496a7dcf64e2127f157330d6458f64d8309ed56b596855ad45ac9c1ed233fc24fd92d8492a0a9187aa4a8d88892bf68337212928b7999f605bc451b2d4952f4583bccd56ff))
(br 89
(k 7 9 0x3f4234811fe8daa547251ea7f8fd898ff8a8af15c6d3f6368b1ea928ab3fc578afa0c6ef62e4ab3fc15d5f1bb291b15e9b3d6464b4fd455ef09136a087b235072369b88883bfc449371b4285495cff46dea1ecb912e4dc6d5eb5)
(k 7 12 0x4dc248b0fe999f44cc7f3e91695116a509b88ad49392984bd41566533d079387f9465ab3e13250a6a833788a4a1eb0916b1f94bf45066653511505563ec8b44455a8445bd5ff150af84850a8df628d16137115a91f284af9284586b4799423d46358e6bf26dfa26c57a2cb11465a88d7e8b5699adeb1b)))
(k 7 11 0x1330af55c9c96a66939fe26e366311f49d33559337f9dc1ed567f8fd898ff8a85298297a6ca89528f3fc388c230512af08d4beae5a9facf8da2c51cf71facf3fe362ac3fbdc7fc5413d46c55023fd471b24e2fc42cbe36fda08fd1ea1c4fd4492a5491f4dc6c4f6361c62a237414a52f7ea04939278faad6ab3)))))))
(br 88
(br 104
(br 105
(k 7 12 0x3c93aab10a97077969374351b4288d9728588a8c93a2e485f6930999dd1a499071b446d0a5f1dc9da36895186d225360d73f1214cd568d9dd2f1f117222226433f519292067b2253615986a533f4b9fc45c774fd33275564fd261c4852365549fa7705909dd2eff1564d9212433f079ab8799fc6c7bc8cf6085adc6c834b84b8cb551fe2b65b8da1490c15129f)
(br 85
(k 6 11 0x9f93e13f5aa348f33c6c1944fc8c4fc1e4e23c9f25a8f87b1b48d889273f62a8c4251a47d361d4b51fef55484152d3b9671f27c51d1146a3c479c64e9718a126a9315fe2a48da1296b153ec7)
(br 75
(k 7 10 0x2429d9213dcf67dd0c968f79d8f51232d88f25cb6964b5f616a7a94a8f27cb38daa418e854f896b1c9327cd64b53f2cc4e8d69f9d92313eb38d8504c6a327e937dc9c4ce5e21af712f51ef71b4791b8f91f23c3dc6e7e9b)
(br 125
(k 5 8 0x7f2120ef2f0a952a3e3611f239381954aa90ae49c9c86b167ea318a14a3dcb51ec7)
(k 7 10 0x2cc47a6c2f87ac247ac6c529130347a8c7b8a491f1b5193f18e0d73f51c9c1fd3e4dbdd060b64fc6c4f88f4351b4dbdcc73cc143d9035b863c1ca52367b9ed3e1fc9f2068f13f9dadc1ee12c525a9f93f27e972711e27eb64de7e1528f10a9f91c6d4608196d1ea521a2070d418f740d1b9bcfc7b93e17a2dc6c358e62dc0cf747c8d36b5)))))
(br 90
(br 99
(k 7 11 0x9f314889f6195073d64e62a3c15efb52a24628571745492c9f93e57c9e96314f61528f2bdf6830449fc8350852aa5390f613931c9ca952d3cf512d7d86b18c3196e4e8947b2c20d524b8a910242b153eab)
(br 79
(k 7 12 0x489025b9249b956316365d24e2863669851cfcaf0c542ce6314f71b1233db4cb33910b8688f16e33e168381845441cf6b29c995a679216315461566d1ee4e21ac542d9e42cd33fcb79ea0e1ecab12791c6deb090d31eaa33e92740cd312125a5b32a0e7aa8d060d6a31cc5299e5b47aa41248dce4a520657ade7a07b2961a792a6229b)
(br 129
(k 7 9 0x52a524461a7f12d2a454903093f843c6c44cb454d2d9ea31065193642ccb3f92320d9eb70e6284f6518a51a6318ca1ecdb294184a6466d4dabc519961964da257a16c48d378d86ba5a8c12e4652a6c8a87f91b2d528f)
(br 94
(k 7 10 0x25caf939237b848d1e578af4bd1f4ba6e3612e57a6e1a6308d08d57a3d562bc3fb4c5791f1b4dc5c2ca12509065788d25c4e4b219ce225d528f5588f2bc4b95e1f71548d1f6112e7b9a737089578fe125114bc34449233383aa3c7b4b8fb267235787b69c6d373f)
(k 7 10 0xd3146629a6631a6428d357cfc23c73578af15e8f5582bd127ac9c83912d351c5c34c67c6c1a6a38f8d326e2265c34c65044d92e22547291a65188725c4ba0e8f5588f2364b8fd371111b1ad110d62263765519114dbd67e2ac7aa8c839ea65a3c46d4a88a6e2ea9)))))
(br 125
(br 99
(k 7 13 0x2a65aff2bc7f07f5792e4788d94396bfc54848b14a9888975ecfc9392d444a554a3c4788f9fabccb611fe0da52aa42aca18db1482925a3c9e7e770a92662965ac5438fe4cc570fe7b578632a41e45b939ed1f4f1fe518a49498e94796c9ca94781ee2a812955e89)
(br 94
(k 6 9 0x67a6cd324e979476788db3c69bfcee2a44cd1e22a82c859e9b2b22e622485fed39fa5c45c26e373f368772b214c5f12e462a6233f9982a67e9722e19f235667e9b10520b0d9fa4e42af)
(br 84
(k 7 9 0x32a4e66af0978d9a66325a4451d99857d3d2f8d9dc3192f3fcef2124e11f118d9a64e54157c5c4b9a64552557849a5c49abe424dd0d3fcfe19446e8e7f9dc4498a32a4d4624c24ce2af075868af8aa5e8234d2d2c25956132847d851b4dc56233f)
(k 7 10 0xd349c295461125757c6c28d4234e221c48f28d5f150fe5192e22b1711132a0a26d8b3f5789da2f1522a90cfda615f2f20b3f2670927e28e976793f57816e9eaf5b8a32bd8b1b13325dfe4450522282ce5599fb4cef0d))))
(br 62
(br 105
(br 79
(k 6 9 0x416370d484908329031b44d348291246d2520b213dcfc4f54fad909484f73d899d3c3ccf55649d3d65836c4537230fe1969d998a95184dcce4315)
(k 7 11 0xa69dcff2bc5596e24a777f95f3f13657877558ab26c49abe420da48aac9b9faf42f95e24ca331905304ee2bc48aac1b63e90a6693222ac8a9a088982a8c57925414ee9b9fc34628214c149af50daa8a926d2341e4a2a4af10eab24c35952a30a3578fe9b8ac5c4993611236a6cfe136499b492c855f03))
(br 130
(k 6 9 0xf71fc41a92a304da447f9fe7246e92bd1ef0d04faae3653e2a859254a42ae7f3993b1c9fa0e2cc9fc1d7321)
(br 85
(k 7 12 0xee26ca93153e16617b153d62e911532133c6c8a8283150e633c95529117a96cce7e4549b86bdc4d85067e3d49b8bc5426e2e4fc8e661372390abc25a7ac550754a8c24649abe4e858932129ca7d8a4b4af28291a7d52c7)
(k 7 10 0xa3092c254648c0cb30af4daf440cf55185b5990365aa433e364f89d3fd663fd7a1272720f0b63863d0c518cf1fd664f87f4558f27081abc9f8da6e4631c4f96663d548589f31e9e4dc945e93e63bd66ea1))))
(br 132
(br 105
(k 7 9 0x99a468bc3432a4a0ef1b5ea1a53c94d1e0648d0714244933388714dc562eaf1263b83baac49b2e2eff146939373fe7a26e6d49c455027fcf54222f0d3fc4ce9f1b3b90d45d1b1833748d3622eff1370d13d29c6d129f)
(br 85
(k 6 10 0x4fd2ebd146a904baf4b34684b995522a58aff2428684daf4908daa99f8a920423d7a40c8e2eaf05199552246af4d8851b58a9f027d0665548933fce227c8724d8ac7)
(br 80
(k 7 11 0xb3167290939387aa5e16c7242ff12742c9b4f92742d666383fa7cc72cc4fd7a81a6e4a31d8a2f4428ba9f31deb3713e5987facc62a7cf6215153d4c58d862a3c819fcaf24e21d8ac7658f5494c520633d67290bd4793e67c6d3723)
(k 6 11 0x10354a8c3facc2be0623d7a9b21a4355e0939d512434cb652968dc557a22abd4d89faf49f2cdea11e434ff3b8a356c94a6e7ea90ff3b89b9faf42a4869fe89a5a169f09f4e9feb331e5a97))))
(br 139
(k 7 10 0x1fca315ecb26c0ae31a6d5f1b23646e1640d1b4d86389f57b2c81903948af27e369b91a842a4479fe678d862bfc9f63899c8d5e1425e9377ac6c26c8f91abc93b1c8aab1426285ca52286b26d157079289327ccb126b90936588755a862a11b36c949c95227c7f3cc55360777f88aa04beab11a44abc2f4fe4455e9b18a4d8855081023296e37552371544a7ca6d3)
(k 7 12 0x1427f0f746d1a46d42136f75597226c57ae5a6bd01952236bdcaf5586d69aa426dee18a54bdcaf558772443ba7c9b69c34508af15eb9828af27c4fadcff69c84a58529272742cf246ccb42d4215f2742c3cb144faa556c7)))))))
(br 94
(br 92
(br 130
(k 6 12 0x1272827b8d39f9163dda35711ba0a1a27c17c674993a13f5f35a348d88d45adc4eb4e7e9113a5752685b1c6790b13eb734e4a4ec57d0c69cfdf612e45a7da321)
(br 105
(k 7 11 0x48912bf22c11b1544a4c113412362a8f09f9ed1549a8424c8aa3d7e4fc3ac5481a3c11b338aa2d6e9d13f4862a455420854552637ccc8ac853a9726612f2112f333b88f3fd1648d0712645c562e0ee2f88b479d45ccbe931227ea4225c7799891689ae7eab11e1252a3ec5b42c7b4484b2dc6f24a7b4e92140c8ac5c494f67dcfd26af)
(br 125
(k 6 9 0x1cc999154fd562256e67a2c3fccf45888bf4a08f646c567e971266794f14d97c851622c93a4e2e282a911599a3441832c851219526fd9fabc25d521ed5ec7)
(br 95
(k 7 9 0x424f740c2ad0a45e2a4cc672be4b511414462a1ae4a49447c5556a9206b707b6389b95e8381c2c45666426625649392857a372f1a33f0e65792f33aa90331c97214419563da5420cda3d8f767c966efd)
(k 7 11 0xcf31cfd499166519e33d0b9ec945993e4cd090d6d10898aaa52e1126793ab72cc39a7c68a5c8d881a74f6af46c8c4f91b3393f424d14b9214cc7f8be9345888a3a8d0cafd7b88e8754faa4246367ba6624e7bda53335a364624e8d9ee910af9186b4b8538acce82ab)))))
(br 84
(br 160
(br 68
(k 7 10 0x9ccccc749d0306f5f9f6fd0bf7e85fbf6361c4fd5561a212cb2fcfb639d4699f634cfa2065b4689f4e8973ec8b27ed38d8bf266d33ee1a12ecb3ed8f1511e2345f8714798e462fc65a3d0225c81a6d391638a91badbf471378d322d6eb5)
(k 6 9 0x13eb511e4f9a61c4889f55631d1b5094c488559c51e274559c506bf0ba7e86b1d4c749c4989b2fceafdaa84d27e651fc2e90d8887d24893a3e6f48c826b5a81d4812767e9b0ea40afe2a97))
(br 90
(k 7 11 0x46e7f390719fcb43694a67c943f99e44c84113217e8639fc15e7e63a267211e6d928e45591e1c4897f833ce28f116895b836c947222c8f25c16e8baaa25031d276369126793f2472d0bf2acda67c951a0fb1b25a19f1b1ae4b234f92d494cf858890cafd06340c8b4feaa7120e5299e9fc963b7107f4952d33e1625aaeaa24de7e650cf47916718e8831f44d9373e97435a3d3f11)
(br 125
(k 7 10 0x1072d09735c8c3f4999fb3f8aa4a8d24b0b0da22d0b19e49cbe424bc97c845288b67c95fa42d8f650bf8aa17111178aa4e49d1b3684499e529c4aab064215f2708b9bc6dfa5550d998294d68f2258f1d)
(br 105
(k 7 10 0x4492160cb44590d99a2e24e3a1164fd2199cb48b8c199c74eb550898b91736a4213f45eab1d0fa50a7ca6a2e535619fa3667151274589b9b6124553f13e9fc466659642f507d4f8ab3fc9d8389b136479ac9f9fe27d3f9ba4cdb25)
(br 95
(k 6 9 0x15e4de0663c942068da5a170906d42517258a530884cfd9e45e229b27e3393f5793308d2064b3f7b84b4d69120d8eab)
(br 85
(k 6 10 0x19cc709f23e4af7065aa9ea9711ea50c7b291a106c78e87d20c6b23d3f2327e4fc90abc51d1199a428b122c78390914d474ca1f62b334b8184ef3322d4b2d)
(k 7 11 0x26652e069f0b6af206cb0653fe4226ccb0fa5c4ca0ba609954a1f62a88cb6663d48d18e434c78acb612970cf19e4ba6e364fd257f83ec552563823c424fe9f63b2c4f99e9b9182e9336099e8b23a9b0f74d89b67c944990288893638c14fbd66ea1)))))))
(br 68
(br 90
(br 156
(k 6 9 0x2044b93663063c9c69c6eca12c22d1b9fc9e82571a693a6e8689b2be36639ec8b8cf2be1a63c2c59891cdcff11f1b9fa2e8d)
(br 126
(k 7 11 0x26e2958f2126e46d273d89b04dc6cc72be428a9ee5f590fb1334feb3558d92f63840d244b88b45d3f4dd666f1d0bf23c93a7e979b9372fcaf8d88b88d8dd6c8698e40c99a4f498dc54de0feb3106af24e32d1a974093349c9fcdd6f41)
(k 7 12 0x10b34cb72929e88ed6425a7b418da6c528ae25cb3319a6468a53d96e25c59823e2b414760611a236672bcf7232de7e9b24d843f91622d5e0fe47c750b10216d1e639ed4a47490a3a40e5b372ee1bcc234caf7dc341bcae15c598c75125a494689ba7e5718497a7efbacc6d367111b4d89726cc609fcf6364be1a9b2b8a5123868af8da6cf631d411ecb72961610b63a9431cb331a5c3ee1a17eb78da6e3a85)))
(br 130
(k 7 9 0x96a2a26e374911b4d93e57ce48da3a4551ba4a1a8b0918d96f4dd1b9f826e3ef746e1b412922467e16f1b49cd31a64dcfc9789b24e7eaf90bec479ee475498d90d09f8dd265a0caa50ff459498d8ff69a7e42d1)
(br 125
(k 6 9 0x4ea2cd30bf1fa69a3e367f845bf58ea108ea6c4ce3ab742c47bf5161fa85a2d8ea51159f9214e92f23b3310b97c8497bf61a34c8d4749fc845067e2965efd12f45a7f338d8fd42d8eaf)
(br 105
(k 7 9 0x7f8aa168b0938b91b11aff8a93746cff23deaa126640c8fa470d2929fa071ba091b237038490d1371b8babc2764e1ff558b885c3468a74ff4b88499430a12f52468ba2b0d98884949688913f6827b06d184de9b21653c9b9994128309292d1ad96e369f)
(br 95
(k 7 10 0x10b2064fa6c40d3646d0d16e25447c55370321a167498dbf6826f2066395e0e657a6e37171fa8593d2ca614d88dadd0b282fd4a87b2368d26cb78ac2425cea27c969371ef0d46e7a9b4284fe36b74a9033dc90a3a969fd4ad1)
(k 7 10 0x19e069b0feb30ff32cfe9f1174ce36af037a6e5a3fd234f88b18e9318e869bc205664f89b37c8e8223665c9c9f99e9b234a59166591d2353685cb6121fe853d491a7da29713731e0648c459034dcde66a088b1039ba369b8b8a4c6c9fbfc93b1c65a3624ecb63c8e2a1fd1718e4750b2ca8ebf66e8b5284dc6c137174789b9f9417ecddeaa1))))))
(br 132
(br 80
(k 7 11 0x1ec46aac9ba6c7fa2c858bf23d253d51a11f034fc91bd44767f254da742060e71d9fc947e9419fbd66e42d8e2428bb4dfe930f5459fe216972cc9ba2c45a6e36cf0969fab514d48e7e566072511ef59b88b09f91b2d8e29a929828b32dfe7f)
(k 7 10 0x12726c3fd2a26d3b2d1162555efb0650ca96a553ed31fa7f826e4669c6cff8aa340812153abf0f52364696a5d6606b289cc1ece6bf08d91a5c3d885236956091b4bb4d3e11a7334c838fd9fa2c6991a7ea5d560d65987f9fa6c358ff3fa7c49e7a96a3a971564ba056ad1))
(br 52
(br 172
(k 7 9 0x92afcfb34c388ee3f57f410fe939a70513e8d93ac117e2fc975983fc148687b9b9418db4d3e1231b49cfd12a27e9735b4d56d118e1169d33e4e2fcc71ea49606475257ba4f373f89d0bf929217acdc47c6da6a1)
(k 7 11 0x2344acb4454bf3d557411167dc14578836992e46b045f87fa5d664dcff1a62cd1a82c6d3e16f1b09f4592f2712efd23a25cd6d355b443f556458bf196c70c145996ff3f87fa368b67a8445a2e22eca1dc22e7ef5a085593e6f1a638a2e0a34c5293b05608ab22eb324e46a167fa2c45b1c3b92e47b4c8b8653d66e22ccb7f87aa2a49e0a8b639fc2431b45b3d4339))
(br 156
(br 44
(k 7 13 0x970de4eaac4fd56254acc94f54fb4c1bc7f33c55a350b18e7b9a69f92c1442c8d559a71710b1ed2e2cd3e4d8b31a68da4e7b1568d42c48e7e63a4e236369f3599eb508ba7da6c103fc167e3783dcfccf5a84d9fe2ea113a3d452cb52e1fd6a49c972755611a4fd22ab27488a2e4ea7da6d1)
(k 7 13 0x15d3e8df0513e99a5c1c48d8aa4a8291b3dd364b492c160e46cc77aaac24b3f45d564943ea55054fb4c5992734cf68593e67ad44549bcfdee4b9373fd3f45da649d0b638c734c3bc5c639bd3a1254f967373fc41d96c721634d37173f8f73fc4dc6d9ea113e25d6a2747325d5644455c2c4fd564bd0448c97a0a7da6d1))
(k 6 9 0x46dea1eeab8aa352d13e558cf7dc14b29023f48dcf449d1b3d891bdd1b4fc56b2b509713ed396b0446cb5679172d4fea1)))))))
(br 82
(br 104
(br 84
(k 7 11 0x24240e1729051c7d11558234d64dbdd1b0ca556161ad1b46c0d7e40d115ac940c75fd5c7d851c0d7e65aa85fc0c35c6d1a444a48c723eab035ac7431eae13f713288f46c358fe4bb1cab3485f92ec70a32ace2658e91d0779f8c181a344b86b5f9566918e86a070b9489f0bf63d5c5a98e20d7e4f85f9f6693f996232d)
(br 68
(k 6 9 0x28c24e7f28d030511b8292746df6b70194b6a38f90a476064b51d63ad42754625b0b638b331c8ea8e36234afaa31d29e9b98f0b8192d4a5eebf)
(k 7 12 0x10b5fb045ace417e6560cb40f6f708f5a97f03b48b71754d908c542c81a344690385a448598a7b968b323eab1f6969ac4b5f64b556c59c9644688da363a2ac8db145587f63c765a31c116ab62c6e0a11b5bbec4ec6b18f0b819ee31636bf23e1964e8daac12247916c58da4e07f5f9948faacc790c16b228c28c939ee7f31d670525c908b73165aab23646d8a1270325ac785afe5269)))
(br 84
(br 125
(k 5 8 0x13927f2d0652fe7e8d42c5562e52c50d37329835590863bf48d92d63c5490a5a8dbfe931d)
(br 90
(k 6 10 0x12d1128d2364365a6595581c2c93a5a4b5490e3558189b22c970d644a3d971d1364352d8582fe5b0b3883fccd434fd2d4dd0b0b69c89b20e5a26c839ba7ccb11)
(k 7 12 0x23c94a1a9f93ac131c40d1a2ccaf46d0392a2f2321a2350b030cfe228fa2a4fcc71ddff1d9990b47521116578af468ff8ecfe4a2350b4762eab11a40d0d3f48a93f40e5b113095152d554b463a364fc84236522bd1b29cfca7a5226f4d2972937c0e4a47c55abc4da168e95552e530313e46c462ebf)))
(br 68
(k 7 11 0x32e465b894c344dc0cc724242cfd949857f3307f5995e22cff23a85b1caf5087f1fac72bc31dfa949857f1710d3f917434ff5187fc750b4588b9faa35f845c6d171fb0d5787b07b939fb1d15f0b63bec2724ddfb2115f0d3291d40c97a3b0d479662168ebf49f88d9c4fda4acc1ed0b57c348f88ea8c8b57997170a7a6f597ec0d020b332e4e7ec748e9fa9391d7d9ec4590e3dc2d8eb5)
(br 96
(k 6 10 0x4dd0d03293a694f8a14588b4a49d8188b09b42e52bf86ccc3fc4e9fe694587911d3c8af28c97349dca48d2474f28b86bec3fd42126af28c4e9fe8da2df640c9b0ee3fa8d7f17)
(br 80
(k 7 10 0x22cfeff1ee7eca49488b7fad47ea4e8dd24578ff4591b3fcab348fd4ce53210c54587eaad5e11f293fcff171365989b1030b5f8cf316362bc47afc47a163dad6530310b06947a2cfe10eab0ee3eccb14e9e83a2d8a156859dc8ed3c97a529295685afd26c7)
(br 148
(k 6 8 0x1672310b459670510b4588b5998eab20663a1a7e90d29703928a5bf50b8bafc32d1649d0b6385f96566b5)
(k 7 12 0x4fad48b96ab31055ba7459b3cc50fd4f8b3468b56789f20663afd8b4918e15663a374932e2e818c70ef0d8291740c2dd3e85c344fa16c7888b526e559118dc5c31636315ef0d24e3b90b88996c7086a7a92c2d7f03ac9e49188b2ccc755890a1ab731df62ce0a25a46e2282d247d91b8b88d9ef0d06b42e6e8dc0e4a4950590d657e69)))))))
(br 130
(br 104
(k 7 11 0x8d6088d44c6c13f94c9ca49131b46a8c18b1b2ccc13488daccc106b8da4e2b325214938d3ac91ba4c45eeb53c8b3236b712d86a367fb051255d0b3dcaba4a12e51ace83272165b8d3215ca7c3693f519270b38da4f1f1ea4a692908d39684face4e6b2422ce4e934893f4a44467f494847aa3f27122468f32d5a91116e69c848f94188c9d72ab)
(br 99
(k 6 10 0x1ec691475fc2c24e3a8591d42d021f73f34b1423d6a5f98a14f6596a7f045aacb52475d9c91b2fe92c55086b242aea4c24b2f90c2c9f8ca46e9e83b15729f)
(br 134
(k 6 10 0x27cc12242cc579a6b9928d34fdf62ac9f2e45ba256b211660eed3116c55c8b330451a1657a256e2e59e34d0b2dc5ab14c108b5b8b562ae422d6e69a82894fc6c4d956244c12e45cad53ef7)
(k 7 10 0x2adee912e412e8157522204b9519f43f8b96789155a2c7f9025c8ff25e4693e812e59e26d56b50f746c8da2d220f64693e8109b8d9eeab5ad2433cf61fecf349222bd7211b3da16a128c4baad6a2bd3f34d0b0935c8fb44a16b71822cc40abd42102a10e640a256a2bcb71430b5cb3d1624eb9046eb2af50845c9d1b14628c8b5bcfc2dd02af5cc94a4ab25090b5cad53f21))))
(br 136
(br 79
(br 92
(k 7 10 0x24e753147ba36bf12759ad45597e8185498aab236bf8bc54688d14a845a858a3de4a2cc3d8a9315272d6fd35cfc8d87b22e7ecf5acdc7b8ab27b1b435033e855c5465956c51ae2e3dda240c819eead9ac7b1eeab24e62c6d6b23)
(br 84
(k 7 13 0x53e9a9f99455a36bf25c68845a858a1a29713f45ccac17a93f3dccf92cdc1961a5262a7a88dc54f53e88dbd463a37158b8c70d64d9970313f55bde4a46da32309b06b8a87d3a98aab1fe55a2e7e1d61a18ea129ebf819a32d0653d4d14993345cd13a899a048ba4a6d0ca8b9a2c162b4c3e8fd11635c548a2069f9963a0caa33a91a4fc53e062ac9b1ae7f2d12f4127e7ea2b391fa8ad24bab5)
(k 7 11 0xbf2ac8b916a12364b9a6558c70d662c6cd35a9822d4c7057acdfa18e8dc8cd38ac5d4208d9ad6a81235a33908dafc1ee36ab4a8ab24a46e2ebf48891235823fd1b1669bc0c2668b5588b8dc5c65830b155618aab45b1d426905d45d665b89b5f85f9a71722d823fd1b26f0345c5fb1d4218eab1a6c16888f26c47994598f67f236cf1ac67902a124e48e362cc7e9edee1ef2369b456a79)))
(br 103
(k 6 8 0x4589bc956646d2381a842a5ee81afc102a12e566252a12e6061167547481c2d52b5034aa6362a67efb)
(br 85
(br 104
(k 7 9 0x8f9398a49cf5314d249c4bccd413aaa45051d9f9234b5419383a98b4d2833f11d9f98f238da544d9165051d1ed1e23c8e91d47b150226c9723ceab51134767e27ea328296a5e4e166b53d49fb1636173253d49fad49cb15a68d)
(br 84
(k 7 11 0x12747e7f2508f9fad45f967411662d67e2fcb3a09d4479163150217e7fb1cb316b3f3ac7415f4753e1b0b11d9f8b39b92545e464fc8aa5df61670d20e5992f3f9693f18e9717eb3a09a47b86d22a5aa5c5a916b39f8f50da59c562e8d)
(k 7 11 0x11b3f51534a54628c52fa042d4f58d9fa284b927219d72950ce5f95e368579a6932fa062a8d1164fcf63488b85842cd33a98b1b3dc3168234d6b3f5cc345a91622cb53d64e27e8b9169123e7fad636504ff2fc7fad5eeb30d28585fa4c36a924089192d9fbec9fa0e8b34b1542c7)))
(k 7 10 0x4cc459461834f57c6c8d8609a3034d8b3548692a460a2e54bec46d2a40b4546bf060c34d15184991f153048122e83868a4c8b609d552d30a368823cca810eb0754ad44d9721fa46d238aa558212ac12e60613f2d4d6d31f64a94f45cfb8ab05522069b11b2fa8c6992d51c1c8d9727f8fd4b49b28eca0d2a362b05a228c7f0d151afd668d))))
(br 142
(br 91
(br 64
(k 6 8 0x23f1522ab527e22e81ae62ad311f27c699f6af5c97c519565facc9f9a28187f1a2a35f88aa2c7fa8c8ba2aaf7d8cb14645abd6a89)
(br 70
(k 7 10 0x17c69b0428d2a8913f3f946b3266919a6236952d5122fcd322d730323632e2e197232d60611b3ed131522a7f93f69a558222c5ac0d9e1fc7fa8d66a914628cbe1fcb528d1228d663144aae4ff0b94ab4d82d1)
(k 7 11 0x15e952ccd10af4a91659aa48188dc0e2e1370368afc21a89458c10af3fd16894a8ff33c33cff459468954860a2da2fb040d218aa0e955c8955483452645aa47d8d14fcd68da5582d30b619e8b54833caf51a2c51aa512b511633d5243517578ff112655189088b9fa5445aa44ab44b3558255a2a3277031471b5f9070a7c55074aae427f074aaa449916429554eb05a669)))
(br 85
(br 104
(k 4 6 0x95314246c534cb44fda64fe4f1f0b94b96693)
(k 7 11 0x34a548b10249883a2c8162c5c4589b3f5eeb31072058ac71fa2bc579a6cb13369c7e2e27ec50eed3868fd0fd4fd2ad390ae41b445acc97379419189522c977f94115e6d23e7facc974989326f3f1269712eb3468b312e930c7418da598754bc8c83893368c759915116954bbfcd23149fabc486967ba4e99b2c2bcbf388a18a96a62d24869338b8fd28cb59fc7d02a9))
(br 103
(k 6 10 0x1090af2e4a92ce468d11690a064247fc95660ff84acc46e470346a845c95218aa12a42a451c6d0b81a3612bf1724355e24c45c6d52fb08dabd0d1fb032cd12548a90b91531b91c0d1ab5)
(br 90
(k 5 8 0x28cd10bab91a240d728d15e5090a2bc48c7ec5667034186b8f9a281)
(k 7 12 0x9b32c84acc609525cc0c304c551b44658a92e6824588dabc31d525cb2c548ff60cb61223eb9305a29716637926638b37f84d8f75998b1b0a965b1e4624a1eccab9136b33166ea118e40ca331e2e1526089d214c1abc0cf7172c73788dbf428d82c518f0b216811fa3691b6092e51a36121527ea5c5cb1c468937e88d62a8da2bf102127095095e11aa36091b32c6d25c3a87562b0552d3)))))
(br 148
(br 70
(k 7 12 0x147093f4b50da67c94f525a7a9fa15ecf3dc2bd9f1b3f56a22d09212f511f46dfa7bc94b59facc4ccee4596618a5acb67e03fc1cc1699dc969828b146b323e848f58dcfd6ed120e4cd1b5f857c6ccb91844abccb698b50bf5195e0a957c8e3693bd457c94fd55c5c9ba0e15e8fa6c5988354b2e462ae99a769b0e651c6c59c2d7e22c2d512af182a969909212bf14b92c8c3f546286a5c94fd54ad59f03)
(br 58
(k 7 9 0x4cc81a36d11166888954ad44e8891fe8b54b4c81a36254a91828b345a66911b1332d66f035f907305a70b23eb291f166cb5a9217a97224d1f21234e42f5688b31217a8b3969a4578b559d0449d218f97e57c2d5216b3f22d1716a7a97eb317ea0aa5faab)
(k 7 11 0x26e0614695494c58d8f5698895ad0483859a9b035f8f541c7a96a8969c2c495423d446e7e81c957e146b3121a5a2c7e857bf642868fd819ec81c2d6acf1ea5b9fa3d5a63f58a255253d4c51362d5a67e8b531cfd62916823dc35bf45a9ead31fa93b14f63d4bf21a63a2eaf24e90c7e16ab)))
(br 104
(k 6 9 0x46d46bf2d4b914626e5c9fe5b7b8a38dacc519392e4a222ed340c51c6d1246d66b711ba4a3e167277a831636792a65aab)
(k 7 11 0xfd4547da3689212b7a6e5c9fe558af8d8ff22a8fa124587fc54b53f5eeab1272de2a5a8812ddfb1ba4acc4a857c25025c84fd249ca545b95e4e5568115e8aae4be454b53d4578ff46d469522aa90bf518b732da657a7d121ea8b1fe22636a32bd67172928495e5a9522bd1242489274a491284a0566175722a48aae422a814d8952a4b53f6162d59616a9b152a38da256f03))))))))))
(br 132
(br 88
(br 99
(br 98
(k 7 11 0x10b32c36cdc4f853d278aa3d9632d06b529216c83444ff13e4fd26d13d8ada8c7fa7c989254c5061a3319ba4cdb050d1888ee5784962249527053689f9887fa1c3ea4ca4a362a83aac0ee8d22a877f852666ff51883a228d2255efb057bed463fc869a28f27c38abcf60a1439069f0e241abd560ae8da7f509069f2b699a3d9723)
(br 133
(k 6 8 0x3452513749bd40db3749882cc4f54bcbc4951522331559132e52e1117aa5c569eb311427aa266e9f1053ed72928499c4389edea3ed12af)
(br 84
(k 7 14 0xfb12664a46a3821c7f919924b9c44ba64ea1966522421c9355891abccb7d832a4c8f649c62a23ccb5ac34419264785a9b464acc649567da47073e84792b49b2448dfe57aac83bece3250a3cb493aa896aae4a3ecab5ab444b89722a94a9a930ab38d1e5a28c8f20e4b9c59212e7113f11f474bc45f6f5)
(br 147
(k 7 10 0x1554c424d96f51079287da247da5deb331a298a92257554c60a05ad252e7113f7da0dea2ac3d4f6fb92d1c44ccb508c9205721731114f88996712b66220c7db2dea2572d28efb9283d55eab142518388fea14792efb0cb508977aad69315)
(br 70
(k 7 12 0x4acfb414839150daab2ce575508f8aa0a455133112311efb8a92b82ae42d65a4c53744c712571182b442ce363d819646af0bd9fa92ff55850aac4089325264abcfa24d727b06d38ace5625655c8cfb1575f83895d7c3dcb4444f73711e50c8cab68c9451d5b3d8a39edf64cd564444fcf623c7b7d8839bc94446921eda271a8899a5e38c549984b9c6571120e3dc96bef5)
(k 7 10 0xa3d54b51f655c944b8cb2ae66f51261ecab3ed0223c931fe97a4c542ce4a3d4c90e2b53d891c951512350ad596089344f5a39edf63d42f6467b07facd425a8f511e388b350c95932b1375aa0a2d4a7a26a191b2c4c87ad1cf665beea27f))))))
(br 134
(br 105
(k 7 10 0x12d55c3bbfc428ee7f20e44abc1fe620ee3fb15824ac2be2e7fccc57cbe2a931026883bccd2b45d233f81c65f1541d2357a6c7f85d2b4713a895d5c979ff334292f4ae2a9715a4486545c62d06624cc65089a0b15822b47d25f2520c99b2e2a15a4dccc2b489ada8e469f)
(br 90
(k 7 13 0x41a7c579eaa332c23c975588a92e679125b13e2da37033d54665aa4658d11f47da2546b7065aa51e2067aaa483a7e4fd5123e46d1518819d48307aa66466b4fb14978991c67e20e9fc0caf1123a8f64caf68e20657cfd6e648af07f819ea57a8e469b)
(br 100
(k 7 12 0x4b95e51bd47acdc579ea4ccee454c181a0c81c944fcfe55d5e598972bc3d475494ee7f2064947557a8e8e272af678a0abd03282f522e33e4a77999c415e9b1b62a136713a88f1667f1464dc0c498aaacac14d91eaf328989c5eaa90a39684db3d5e81836ae42b5262bd36718a84dc0c4dabcea2bc7f28deab7)
(br 125
(k 7 11 0x4799e9b0ee498a49dc930e2a0bd536659fc4ccca8a9ea51c4b4f5344969c68f334d8cf1eb331fea29729e3165e0ca54c847f9f812e9b9fc8d1d18a2a4931ea819fd0666af097998314ef41a492f7a897a8f333442a4c5979de5a19483a5e999dd5e2a45498b2d18a499446880ece292a4d526525a8a854cb4cb591ea3d438906774d98a4b49354d067ea3)
(k 7 9 0xbd19e9b0ea304718a8a37aaa40b6a3a5a567a8ea0baf50ee418e26515a389d5372d1337b92e4b523578f72261dce29720e1c62a20c8f28e999c646af0971d65a7aa8d520daf726636abc15e659187aa7c77a08852467596a8d8aab)))))
(br 104
(br 127
(k 6 9 0x554aaad438a6ec518a2ad6a25df73d097a3897949ee7dc14828f79196e1ee0b6f73fc15235995627da725)
(br 79
(k 6 11 0x92891b14e629a8ea05113fcdc859468d8444ff377bc143d862a167b8dad42a488b1546ab1119b91b2ae4e54a5c4c5258d832cb4b531424d113dc966ed3)
(br 71
(k 6 9 0x7da8cab0829f67a9c536137370cafb51a2429292a6f033dd6a3f9ec2e4ee2d48e9eb33b384b26c9996aab1ee7e222712e65697)
(br 63
(k 6 10 0x973ec44888bed4645c536067b29a8ba3a1b6233f4d88e8d388cad2e29a8ea2325222a4a3a42ccb0559cdc62a4a7a8b325e5a14b9fa8c9fa6d6a25c889061272b20e4b3f82895d3da729)
(k 7 10 0x7746aac46e0a7d9565aa6c7a93720e0a2b7375a87755862c45f6a325a51eaa2ad6a3de0a4dc41ca51b7aa5c415ee48c82bdcd34d89bd2cfb0fb3bc6c69936416367d93d460b3a59a67bcdc287473de0ab916b1b16a3dca1d1e0a969237a93d2f2f)))))
(br 94
(br 122
(k 6 9 0x3ed2503ed252557aac4d8fb4141f4894dad69241457bed2392c6c27860a7ccf3988da6cab3389596c4fa7e95ccc33e7eb509b9fc852e0f69f25c4cd373f19667a3cff37)
(br 92
(k 6 10 0x4bc550520a7d98c1cc3391ef75593d45419e7f96e57054b846e4b2312599bed0557a349b9f62af2b4860b0b1564acff4b90714782a2b2b12e83a2b3d13249c955ed3)
(k 7 11 0x26c99a3c88a7c9185aa6cab9f96667cdc479234f8fb29a67cdc9996b234dc6c5591a3f89327da6ff0972bdf63fda626c11f474dcdcff5a90346e62892260fe2aa3cff65a621a71b3fe9226c673dc971fc4fd039bcc60a1fcd326c4dc6c32cfe4d9a626e367fcf56a42c8d1039b87319e369b1fe3fd1b4fb4c247031234dcfc49cae6e20669a46cb7f9fe4aa1)))
(br 129
(br 155
(k 6 10 0x4f424c9f9eb14a4841a046d2169f98c14548aca0a20e9a9f3d856adca31233fa6caca0a2b44199627e5d4da869a9f3684d9fc830573fc859369f509b567250fe2d51e29a8923d520b6a12d53ef5)
(k 7 12 0x32c33e0a69862a846291a508a12dc15ff49192484a089f33e925b829a6b913d948a3b4d730722a53e0a10669c54ab867a0d0236c1652296c934e37310a94f49fd0c2a56acb9494b0a3a34b5a4c8e36f51727f9334842a6beff96867a3698d3c59d0c41cfe0a48482ae45aa7f1b0b59fca6964cc26e7f290cfa7c6ca785091b2ba4bfe4646d293fda725))
(br 89
(k 7 12 0x2acc928450b3c32e52242a496b95a850516b95c966e7f12d0db050ab8a8559b60b3f9883fa849b222ab0ff2d88d26e7fa84ff2b92816d4282ae42859612392a84b6ff1725693e7faae92f717255e5e7f87f082c455a46d425c9b4f59f90546c4f9eaab0daabae48dbfe924fc85a7cff1fe3fd425cd95053d6429727a7aa2e4c441bd5259f9724b454693054966e7f9053241374967a84a4bd636a3)
(br 84
(br 122
(k 7 9 0x182af25c4b91b4a55f33222949fc8d92eb5038abca3558af1fca36491b26ea35ac5c30497ac8af59646888b5a3a532115e648c926efb3f825e369b5a87dcccad9372909b9952e46889086975a84b91f3364c6d473f)
(k 7 10 0x26e7fcb47d93628d57112364846d55abe7e253071b464b3e5633c55c1c2bd560cb119b855abe3628c931263baadff3f136698ff2bd572b38c948d8a37f89b1119fa8c47b2d6a4c53715e2231b4fcada61a657c1c41e6623d6a24cdb2b15e24b115a8772230751893222579272536cfd56c5))
(br 79
(br 144
(k 6 12 0xb93d435a0a8d9fe2172d4155a7a9055ca5c569723e8af4da16ab07d7aad425d7255923236af4d91b8590549489a0482c8c95a27113fcfea126e98a4ad3)
(k 7 12 0x579ee5b1b47f1373fcb626e5cbdce657911204ff3fa847f882ab482a84f59b915217055ca5c7ba16628979987b172972d8c523a88cdd0536aac8d95e2374962893cdd1b7a8409ec733fc4dc6d42b519656e3604ba863a9ed5419582c54966ed315e3f81458aa31b556524a12369bbd56a183374c5a717))
(k 6 8 0xcb196a11426486d2bd562bda7550a350ad483a6234c5095aaba4836aac24da655abca35cc544dd423049b26ea36489b8898da8d6a23d56f5)))))))))
(br 103
(br 92
(br 69
(br 125
(k 6 9 0x11128446846aa66642d353f52ebd1fa3f67e2351d99a4c53e6624cc924246ea3359784bea224ecafd314a92367eaf)
(k 7 11 0x47525256c512b4fcd42655e4d6064d60e47438943359584ca845493f119bad481a42032d2ecb210fda5a6ebd2be53e97039288d9ed2f8694707157d7c16d1a5b88d0b6719ad2c49943371331b66a5aa5e56c91fa5a885a76424bd0b525033f485c86620e34715e4fd2c40d244e84698a38a4d4226ac14fd5c326ca5ba17211114f88150ad65705))
(br 89
(k 6 7 0xf6a113e8299227d6b0313748e561ac4693e5ba58c985bdc1ec8d0714869693649611214ec9449c8d2dcae0aaf)
(k 7 11 0x57af453c40d2d3185c0c8197a5bcbf9a891a6b0335898c0c53e0a5f9579bcd6169f08593a9711a7d89d82abd7a8182ae512060a204a15a850a5d7f350973165615b9aa5e6f114f9ec3f4af3d857a7e3baf48e8bf9a88acd52182a7c9493392c0e961ee4d52ebf20625caf5eb242dc284b68d5e8974842aa6a2051a6296d3f05959351338eaa49fa662672b11b3f57af5f693)))
(br 80
(br 94
(k 7 12 0x22c55234a91033d91624c5b326567f08b1fe4a9b131246f541a263dd2108f45ccc4ce568184dafc8348e7e40c99cfede7f92a7408ad26668b7d9499585b1fc8b92bfc7da622467dc54b508b4dc1692898b326ca5a2e4b1b24a2cc9f9a87b20c9f87b1be6a7aa6d2e56c9b27c82a4a9aacc9391d4d69699cacfe0fe85cf4486630505d98a7b351523f890a7f334dc9415e7e47bd51737)
(br 89
(br 100
(k 6 11 0x1524dcbc9aa34959254ad13a8a4e9a9ec36a423fc2c0f7357b92b4589a9ed47370e295a6e1659a9ee264864b1b12b3f851c9552ff)
(k 7 10 0x4de42651213da749abfc9189fc966e4aca5a47254de3a275372b6ff09d92a6f2742e0a6926e54a5e4952726cf62434b4de1613f92cde2242c8d91324b295ad2d2325e4f87f22e17379a8899eca48c6938af4dcbc3fa7c4be4a89a569bc2e0a812464587152482a53032528da6e4adff352d8ff2527f90524b359b9ecfe29305237232361ee6f3526e8dbfd468d))
(br 129
(k 6 9 0x1074c482a6b2b11d41656475057f92b8dd2414f8da8c8b1ec7615e26b4b5aa2c475295688ea527f5fa4e572510b10b40a755e3fc85a056a83)
(k 7 10 0x834dc24b0527efb8dabc32a364d5fe94ad45a916314ab96b0507b4b917110b53f9372106d2d91616a813dcd66e2049bc45353149b26e8b8da7c3fc62cdc94a6ec995844535474ff337d91b4dc48d5e4a62a1fc929f6af9aa0438a6e12b99a7e7f92b25363ec4c62ac91ff490c9af894cae962d5f725032c458a27d6b3745864c9446a6e8d9ff351358d9158991b92cfd46a9))))
(br 100
(br 134
(k 6 10 0x4d5822641964a38aa6634f0714d9163053a3d4af2f5333f022d3ab72a68e121a3aa6ca692568d91b4a5fa15b3115a38b066a7b0c17e87aab460abc3052157af53613645abc1d536bd0ca38a4d532f)
(k 7 10 0x8197a1164996b03408bd2d43ec9b99aa6222bc4989fcde22a91462a5337fc0ce32524a24a939792b4de161ec8711b57a6c7b95e935988d8f685c9606ad051a055a26aa34685ac9425d6b375e8ad14b51a3441a6606f5))
(br 96
(k 7 11 0xc50bd8689f7a84dd7a890899d552ad3d49a9355ec365a970c5868c54455227a8912e57c34f55ebec408ad10246d1aa381862c75110836291256cd53e2648123488a6d52bf13e8197a40d8a28c81a421373720d7a9d7a889957485359ba7d5b05)
(br 84
(k 7 12 0x1472515a2f61a9711a0204cb339298b111378692d92af5362624a64a11b3f8dc0c96c4546bf21646862d2499a4c92a36266714861aaf8e8ad0cac588834a3b0d117255ebec44895a1a7124227ea5ca503258184dd4b929f4895e9491373ed172513745b1622b5)
(k 7 10 0x3cc35f6af086a2df6b716e5183686d8ecac8328e060f646cd6a34fafc7a925112712060608390a24f5314418e30d45886a0cad20446d8b114fad420d1217f3586a4a21a895a8fb2fc7926e8d11e4f50644ad5eabd))))))
(br 98
(br 76
(br 96
(k 6 9 0x26c4190346adc2e60a22d4269a7c0feb74a8d34f87f21a8354afc4f8ff27d176989f40d1a3fd423fc254ef1b1fea945c9ba37030fe3d8513b8f541c357ea3)
(br 131
(k 7 9 0x1a70332c5f956659030fecb8e9c47a9963d57e698ab14663afcd39acc440d2b2467fc752a156951568b27cc79aa8434cbf818ab11f23146bf3ed2a1472d0d37f9571d54851afcab173234f8fb2c62ad3338cb58f11)
(br 68
(k 6 10 0x10320acb1354f8cb638b72d451ae45ab1d2a31cb514663afe1b411162d45acd58e20665ad4b74a87aad61a711ea13f03829a627c869dc4693e85c0c49b1d7f3113e23b4922665cd58ea1)
(br 61
(k 7 11 0x445faab1963894217f1b88ad4918fd5597e24e8dc456a25a7a98455a37110735a856bfcfea10fe51cc66a9f07fa8d561fc127419fa62a35f8951c56b0d1426997251891a844790b4fc456b031fe3fcee498ab16a5597f2b17e3fbee2240c5a95acb11e3f8710fe695fc46460dead13727d96ab2fe62c7)
(k 6 10 0xb53dc43b4c20d7ea32567f8cb869fc1a6819bd3621c835f88751840d7ea326ccb3faa414fa0a3a6f558ab5fb1c8890d3d6824d60a18c738d89d2147f1ce624ac95c4498a570332c3fbd4d69f)))))
(br 79
(br 130
(k 7 14 0x98a227b282989119a944890cb44cd20e63fcd4a222c7f40c3faba818919fe3ba232ba487f2d66a693d8af44893292ff0fe4adef2305d24e57590adc8ce656e365592b4558e7fcd441a46558f756e6f1136a849891b3fc1b54246cdc16d1ab99583994689c6cff15b51a7446cb651ae66ac116a519ee2b71105acfcd2ad0e6458fea13d8458fea10a39ba358228d12d1)
(br 136
(k 7 11 0x495495a97475083919449b9a624b234dd6a6d1155588b2ac5a9ed319b836a3646b91ee2ae0e2ac69ab418f3f968f72375b9ba46b53db440a32341ce62b71b3d8929eb2326b3736839b44918b99b9b51a4dc83a46550da282ff15b9fcdcf6ad26e91c6cd2a123648c2d8fe25a9e995160f79a9748d39cdd421ee51895cccf739cdc4289b9cca346c6d7e56cff1364184692473196d67e93d68cdda6c1)
(k 7 11 0x2ac5fc6cd24488d93746ce65d28a8442912d10d348e367fa6e48d72c111b237130b94de663fcad834107f20ca2449720892367b48e561fc892ae7ba67239b88b2accb839a5422fcb52848907350c8cadc1da24dc41946bf0c29ea3686b4c46cb99586b9ba35831d)))
(br 91
(k 7 10 0x4450515e8ba068d17e2760a14717036a8d7e1b53182c0d1ac10558a35a9a6222368982881946898e827e739488947c0c60a464dcf59fc6c4147fc44daab222222bf8d81b6233f55881a2ebf0519b9eb3f94a8d1ad1)
(br 104
(k 7 9 0x85c444687fa360a10e9b9a44de7a82a36233f2268da5214347828bf8887fa842347e25a95348a350c467e7b27e2568f69917142106bf23cd33f5191107346a858f2312d3d4495427acd51a1a4a18e8a322c4d52d34a3a951a68f1a65193363a362307)
(k 7 11 0x46a2c46833a2e8d88a545f923578f77f88b888511ec4de226d46851a3441cd246a2e2e48d071b50526e1bc871ea838a8839188b839a41cc679a8670ee3990733cd4a248d050e649afcff36a358ea11150e3078e91d42c4767e752564786d9f88723e46839a622a9)))))
(br 123
(br 100
(k 7 10 0x4b5130276730545656b926a254b92ad135e91326e26abf89a845057ab92822fc5f9fd4260a56573d05ca4c5c907032a57e2fc36aa5562e4ab126abcbc9b956bf14b42d2a4d66e7f5995b1725485ca4c7b5fcac28552ab0b94987b1374a972935fc2d8f3126234a5e0e315306822d5fa12ba0aada60822acaf2cce34112b38aae2ccbf81cc425c3fa556657b066b0d)
(br 94
(br 104
(k 6 12 0x26e7b5093abf0fe7f88d4bd2e25a929fd3ab3040cdc91a764a4952f86a6c2364a3fd6a0b31ee7ab5227354966e13685afc972d65a1832b495a60a496e6f3508d35c96464960a9f)
(br 92
(k 6 10 0x167251fa2ce4a45682ab16542d1d506564de4abf0a924a3aa35572312611f074352b5586d3f52ed313a42d022069231e822ce4b05)
(br 80
(k 7 11 0x16523ab518e5ae6e7fcd426c144085b63c5432c8b63c1c969418aa6b1313a5588132c65aacff958b5183359b87f454b526f3589cf45f9565466e0cf3759a2a2fc9f4fc91967371964fd5645966ff08d55916c730907455230f6919470372b87e8159cdc45996c71154599659bfcfe4cc838f63fd667f31d3b25)
(k 6 7 0xd32d49b840ad67a234d360a544a85596b1154c942d51234cc2282bf11254ad4d340826d2b4aa7d830d))))
(br 85
(br 80
(k 6 12 0x8b2269f12526e6d3f5533f1414a43f6529a9354fa645793e7fc7505308a94ecac24d7e0fd2dcadfeb31669892b8a91505fa364725092a3647351374c4db053080cf3f92a3498cd53ac7)
(k 7 11 0x83a62253615053195a549a9fa5255a12a614442755e499c64a3f449cd4ad17e7198b1c3696a2d4e21c53112a15f2b38d05fb0d05998682888fd1354c91ac798846cc48e9c48113f99834cfd6a4dd2363c464a27c34ca459a2b412822d4e31d86aa427c49a3482a22fd126494931d622a99f88d42c3884fa7b5711a7e96b4940c748ed050595825da71d16a69d061ab9))
(br 76
(br 90
(k 6 8 0x12a3fd429f136284b94fcfc478cb7f8af32d025ccac2e6461ed2392838c7445ae49eca60f0313741d16658950e288ab4f64d51d44b1c57996474e2226830d)
(k 7 10 0x4341ff3569a0aad105658a14153eb9092a6e461294dc960aaf0a1369fe4e84da544dc955249418d425ca7c4a5363d885ca418d831d49a565615a929726b05ca4c8398c2c496520db259ba6e063f492a566b1134adfa7b26e1abf0cb50896838c955e7b5f83d84455a7b91c9456cc60ac7))
(br 130
(k 6 8 0x2b42685fcdcc79887f9fc26e224d18e6192a844466e6393715b49958ad2d41fdfeb392b447e8fd49cd650d1640e1648c46a04639faaba4e56b9)
(k 7 12 0x152bf34c68ad4224a4c9c92a273d9ba849ea625c85789b5f8ff59a849e9424ab04224972157e5a8ff5993760b466a8d21a16a815683f6922b45d81a0572254ad2e469c358231c4dc952e5022d69e96b37254d32b2469bc95431d0d32c2a4ad55a4dd8231c5a93f9286124b512273d9acdd4207b63cb52326a9287b1d56b376882ce4b3748d7311))))))
(br 133
(br 79
(br 155
(k 7 11 0x10326a5e9fcb9222d111118e5fcd532414828a12e66b5126a829d4db31102508bf14288ab43f53250bd66a284b956e56971a22567f2e52e086812e606b325a899fa6889ea84ad2e469b466a2b4b93460a4f4345a67517e829a29d7ab0434d32689412af1daa8d3173033f55708b50b1e6a2648d14d2ea6a69af5ea2decb1a35740e0a89)
(k 7 10 0xc145e06bf12e9898305262549a225ca93453aab05f9a69598a4b1b2627a849a847b2245552b4c64e9796849a84d1828688f72f5fb1c818972d6962fc9724f1326663cc682494242979398e81cc417f03a7935abcae0ab9))
(br 95
(br 68
(k 6 10 0x34c9bc0c57a56126af8b8a79359bcc60624d8e991264acf61a65792eb946d379e90334d1b689030a96992eb94dc4aa6f1b31e62bd)
(k 7 12 0x12ac9264265a699d3c999a6174b381cdc4ca6e59b1c4ad5e34c7f2be2e34c5992aafa79331174a97a68b4c2526d60c0e6e558d312a5eabc95a5d724c4579a24c8971b5422bc975ccbc59a621c62a454bb474dd8e931214acbd34666638b397850af4a9126c715268a06c10b93d57a63a5cba40c3260660cce9e9d))
(br 87
(k 7 12 0x31cd31c434d3255b2c4b95669a5425d922434753c2f52e60d5e0a266932249769ae44c8a9648c9274ab9e863b255a4543aad413d32a4d668ab242735795c15731325655897c8417b61444c1a7cad7263bec34c64c0e2a126a5b25672511bad98246d7a598ab9a7299594753e063258e12638b2438aae2ef5)
(br 151
(k 7 11 0x26c3d552972624c52ec713625c9b274f626c31cb99a90526e5ccd50216a813a882a0489cd53a971f89b9729734c5493750b1d26bd1823d6361d49d4b8568ad4ea5c4949bbd55225d7293638f5126b946c3aa5c255252e4f549b1d66c9)
(k 7 10 0x55b4c4c4f564acc8d996698c92adeb1702d516b3559a6d109bacd930318e31e267a893ace4a15a7aa5c22ef55e96e8922ec1064c0e4a68ace6e0b581a6c255a68b9a2b70509a3375e93764888925415a33724ac981ace9e7f)))))
(br 138
(br 100
(br 63
(k 7 12 0xfb207250959588b906a118250a0688a56622b6a908d4ac5d0312b2b7a8889432b40e4b291429e8b32f50392bfc40cf6508a091aa115b3dab66256c3dbec2b4a93895f4acadea254a12344e93f4a9ee4ac70f653c2a5467dcfc711665e95a7b988831527126622cfb9f8f695608b320c20582950f52be2e2a4af9187dd54569375b999c6830d)
(br 73
(k 7 11 0x49444e7e9587a9c62eab256304bf1825fa5497ab6624fd0392881146a924e2b66651a55eb2915e2bd662bd172565fc0d0255c95a073328d2a0bf2be575711f335eae495838cad721734f0a947cac234e2bf9883d87b46afc2e4f651d2f38cae4a0ab38a8495166204369c55e8d08f95aa5eac70e21c4699ee6225471608a3172adc5c2fe7f131822b4e333a08ad2a49b15e5c88f56b4e5f0d)
(k 6 10 0x17b272bc4fd315e8af959312e60626cb786d5c2b5163052a1164baa54225492a84b95e8a92055e11a9b81ccc4a8b78693116f0d296998b79fc9606a31063d843a84835491ac7)))
(br 94
(br 80
(k 7 10 0x999a693b2c2fc9fa4a271b19625c8b7dbfc4c4a965b1c2364e1fe972fc98a066fab88f2066f998459bd8e9d0954945fae6062e49f172979388f1cc4fa2c5ca5e664bd2b1274bd1e7f9b47f8959e4959b51f3369949141a4c4c4167288cc5253d58e931964592734e5681a7e44cf54949388f32e061a67f614e896a0a8b2469386f83b2d8e495fe7f)
(k 7 11 0x3ecd32668f2ad1b1f6c72232509f988309f689a0c342366253446c950288bd49894d40823e664fd8d4d12eb3a0888a5c34e563ed2b938bf07d95c16ae5b0b75f8af32c95a3da62bc977dccc82b1d2631cbf20b3107d97ea92343ee66b7288a92dcc3414eae4868f5436468284365a9716e4b95efb06f5492e236894fb4e663d4ff24669c34fec1))
(br 79
(k 7 13 0x206bf182d3089b061a9884ab06922fcab5cd04b5226498fea11132558230542246c15c895182a12e422d49b0a37133d6828d0815c8bf6087f508b9172206c224cba1966956a845cb06571d0cb44d5a18e931fe7f509351964d52681cc408d2dcb69340cad730524a196a163869aa463a8426a16ebf2b82ae52711)
(br 91
(k 7 12 0x10d3a8559f69340d044452a40c9340c7488a2e59893276068d1124693a2e411a9b17e41a8d125cc0d021728d59a1a15540c7446cff518fe8d4ab042d4ea34cb53482acad968f52b56a69263418891b0b5959f6ad1263eceab98e859c44891299898211e55cae2295060abc7dc450399ae44192a23d3f88bd51aa9)
(k 6 10 0x8ea54b31353891ac715e0e2af32e66282814748d63aa4598a0a0a710735fa358e23446a2c8e91a8112eb35c8ff256b90952e43ed253d6227199abc889423890da0b1d5293)))))
(br 78
(br 153
(br 96
(k 6 11 0x7daf44be5ac9121192951f6bd9e8bd688b71525bb261b6504aafd6e204a94341f73f43503b2a55922a468a3446afd3f5517a26d925f93e2fe562fc1fcbf1bd2ac986cd4152bf4c87f27d7af5)
(br 75
(k 7 12 0x12364cb43457b1d0950b928656bd4867a10abd68d944693e0b93453f2b8ed54325365544cd94aac75530d12a4f8e2509074ad721929517250af49f32e7a2f5a22e45e99681126559c45eb461b3513e4689f04fcb642a94c8d110665a657af5)
(br 68
(k 4 5 0x1ea8d2dc20d7e9912a9a9eabd)
(k 7 13 0x345310fe32d522f536173652556f0d03ec9b57cfd5232ca92e53e2bccb6389b81883234b71fc3fa061ac509cc7f9fa6d7a27cbd68c943f865a649f578af1967f5ebd42fd3e94855aa4d11425c8508eeab68cd51a2ac7aafc5584f9acab5f91b354c87f125509a32d196558a14dc8c6598e57bed7a1422a53586a0c9aae4508d297a54156a16389b5e84dc865a11a9b81c959307))))
(k 7 11 0x2bc2a5962b4b9638af7aa5c2be062e43dab58f0524a829ea468f554afc468c726c598671dd8e8d50828d7e8d6883d533211a22866a4a923929eac754aac5689b4d61a18eb917286a5c56a1ac149890a2c3fa549aa4aa920ec7508a326c549414d8c146afe062b4b943431cf72557b24ab87aa343261a3d5524a944829ea65a04fe3d4811929517e64c35461929517ef5416421929541582b7))
(br 100
(k 6 10 0x4ad13263272573f0b93a8939fc5fb052a12ab37ad042a4af7a9424b87f598a117e9560a3481a2612a569fcbf11a56972af959ec0daf58ba421825cbf4d386897152c720a7aa4a5cabc60b4e572f)
(k 7 10 0x2a4c7065a569560a842e6062e58f0512e579315c8b960b4c3d61a1b6061fb2b6383d9fc638c72be56fd26c30656d34aafc4684a936414608fe9595c0c4aa8d7e17f311724ab05a6b70c75f892cdc31d4268c167e3447fa7eb94b89731d66ab)))))))))
(br 126
(br 100
(br 103
(k 7 11 0xfb26f354a49fc94569723fdea0e25c8af46e533f5264ab31367a9255c8993d622bd1497a94b92c0c08754966b5137331fe21c7b8dc948dbed5a1253ed5e9325c8193d45a6573211029491b0ca5ca2c25d5a42d12b512f57a369fc9497897a0c41a2ebe9bccc9f84da2c44abe5efb9093f4ec8b1ec26c7b9f9662cb1b45cdc9f88b8dbee230d)
(br 123
(k 7 10 0x50459888acd0a82a2a26b419ea844551fa4a6e2ccc788ab488a2a4558e22c88ad566b922a4549115e52b065211659cdc4bccc99a9f3510b4c916a510b94ad62225c48acc5993f2ccc13e8af44cd45595e54c548a8409f52e12e715989712eaf44ad6830d)
(br 133
(br 68
(k 7 12 0x2f51715e59ae43d65e3ed5ec72c30d13d3d502166f59a8c186ca446d16598ad3d58e22e8da2b550af8bcf49b98ef54082bd8ef55e89b12eb511663ab48d92eb32b658c69ac68dd6e5e4f68e2375b4569e1263ed6d13ababe1b4102be26c7aaa7a51d3315b44d5e2d41deb6af97d04fb8689925c99a2e7dabd7321)
(br 63
(k 7 11 0x12b45d0311181acc47c8ba07375691740c4dd4b81ace4a1431712240917a5acdeb2915a284b325dea28450a94a5a4e9bace4ac7038ab5262067b4d9222b4d34b84954f4dd7e7b222ad1c54a26f03117571174b59921297290718a9177ad05830d)
(k 7 11 0x15e9b15e8b25644e4263a5c8a8c7888912a49729eb394bd44894753e222972f51e420eeaf5a44b91625d5eb31361c52e2fd2315a0c34294f557a3e17f2b45d039b839ab48b96681c9495a2e81bd6524acbf15e5fc94f56393318f354841f717578408e2af5e888a42af458af63c544b916a791753d5eb35c85fc0c60a6697172a097ec709756b4c2734f7d8a3c86aa2aeb31eac114f2b4e315a0abe1a93)))
(br 138
(br 68
(k 7 13 0x2d5173ed7212f2b3d4fb63d4422cfb63a845c9497a845b061b290d24ad133d81172f41c3422d5a51ae6668b8af4345194215c939ed5ec77dc845e98e4851b2422b692c7898b331c7f949638a1cce062b65b3ee2e812f5ea26c63a06a318eaf08b31cad2ccbd2be5f5917abf12f4cd465e9330df5b57c5c3789b56e2e2bdf64593f89a4e1b41)
(br 73
(k 7 11 0xf52b45991634a849f9253d62f41040a864a0b345cfd2b142a0a8f032961034139c5deb29256504594ae46a864a0af208e28d2a42364a1c516a17ab1c25245cae6625f2b8b929032a46cb21928194ad90a2c57af5f6b9122244c1948aad1d2f0b2c955a5ccccfb90841a446515e2cd22549c42fa2640869a7e57c95331172f38ab6830d)
(k 7 10 0x12b3ec4a6567dab445d4211aa1638a3166a12b5ff25166959255060616656d03418b85996a45cfc2ce830345dfe2b488aa47d8a8a834f4e516a163bd42a64248921348b5123253ecf62b4a940c5697e54ccc28dea5795b4dc5e830d)))
(k 7 9 0x97c142e69e4ddeb110a5928b326e897ac5c3066e4ae7e29e92cfc9bc0cf649459859a44619fbd682484928ad15ab37ad04c197c342ce7240d0594859d955612b57acd7240ca314a59abc52b4c88a4234cfcb2a4294b061a102b345d0d22e2b91b290b911bb295d2f9989b8bc85131f)))))
(br 104
(br 98
(br 76
(k 7 10 0x34c88afc8da3a4ae22ab11d0c7434fe51d057e8903dc44af9334467f4155863c4c3dc6c46d471d18e9ba37115f9372b288c6da647c49ece47e7e42e07372161dd113db1e0b3123a88851cde0a21a8dadc86a8df61dda613351d0488bfc3d87b51c6d7ec1)
(k 7 12 0x2d451afc98850d2582d3051afcfb44adc3c8f6ab06554834cdd6a0f71b152c15f88d9ec50b05a63ed6e07b40b4c11d3da84b5565699f9a49faa55711292989824488593e895b888cac1471b6568fd24d33f4c55705))
(br 123
(k 7 11 0x1ff1346c5256a4dc22dfe63c4c2ce931b46cd45a935236bf11b598f6b59b9a71126e929254184d8b37fc7c59c6e924c5115cc14262b9828a12374123e8dc148dc457e9904451b3da857e2233714144c6d0d4d90d46c9aa0a8923688a1a97111435a682b053e4942268246e92b5086a36899aa4abf11f1131ba4c1566bd)
(br 133
(k 7 12 0x4de22b52f45faacb913e5b89f6389927da612b69c7d561524cc6c0f3372e5270334c0da934cb1d7f3117a4f9162fc5e953372e606244a98d98eb302b49569a7eb23ec81a36bf5489f1a6498ea7346c1fd7f0d4c8d3243055cb048d881afcb58ea0a2848da6d7a1fcb911b8291b47da6b709b8d97263afd3222d1b31cbf1728dc144156e415824351b5eb4d3e89)
(k 7 9 0x977fd244ba64b90c140d3605f5191d4bcfd573708ecfd562cc97242c1090a5ecb3f5cc1415749264da2ad2e26f492658211aab1569581a6436582a5c82b0572d30bd8d8a346d7246c8e90346d7a9b9b8c12d4b917e5ca64285264b93e13f374daf5a62069b3fc234249029fa4c6c69a369f8a327e621a49f90ae60a89))))
(br 96
(br 125
(k 6 10 0x9fb1425c8b90b3c264a962898af4415115967e97c859f1b09924c82b3e42454c533e22b925e9885b95e892668253c9fa668db3ca0b16230d)
(br 105
(k 7 12 0x10d2e42257a8b91b2e42b93ea1415331f21b0b18a2931f7f84fab4293334f932f522e22f494f89f4cb166e1ee62d261a265731111617a898d91129449af61a5c91f2070b31485a06b92162fc9f62c6d333125621665a561a21a65a562e18a49c351629445c8946a16955b905284b9206c505cafe568fa553329)
(br 130
(k 5 8 0x40ccf9898a4c65224d0b1314fb14cf5ca2c2f5039b93150847d0b81cc5215c898c0d8a99)
(br 95
(k 7 11 0x4448da1a8e8a59085b94a46aa44ae929f8890d14a315522352b3794ccc52a2243424d4a28d8b3794c5c4a9126291a42cf708354b1622131436068910385a362170324d1a953d44f92ac55bd044a903629033d4af1ec2559e62a8e360f69528294b1490bd5fe27c57946955c86292a216831ed3f1118a1ed2a12a9340e972910b3dd2a06b99a36a362d061a99)
(k 5 8 0x2f4a52229f0f55ea24265178891185a529317a27e6a52bdc458954c82a5164cc453ec5)))))
(br 92
(br 136
(k 7 12 0x4349f13eb35acdc5e93f0523e2568b8a8b32544c8995091b359b8b322a8b2660a2bc95a2e11abd9fc55f69322e0f69f2654221aab2169f5a9a60c74c9ec47e9e9f828af12b3dcfdf6c504a952970a8aca39c6cf69f2cc9ea2d6a2d48b82815f4f45ccc53d171b121454d215f1b3dcfdf6cf)
(br 148
(k 7 11 0x819428d12a991034c99eb511a4ccb518b174088591a895b92b09795da481cc532d30952d53231c95a1a59aadee1314c84cc2d4246cd440e62285672549845d2b40aac5a9429962845966b567cdc2bd260892fe629915ecf81931638890509e4912be4a9333d6705)
(br 144
(k 7 10 0x2f49909526b0b4cb4c2bd7a06557af457a6616fb216b50bd1170b7dc14081698817dc563a0f64ba853212ebf34c4b95e495a62bdf70b1a649d3f7d943155e89f42c9fc560a9313226432abc255122bcca5faf5f642c9f13f1d13e15efb4f516995a92513eb513f57bee0acf)
(k 7 11 0xfb10b1f7154999e8d0ab6297e6989333df71d0bf67881afcd3858c721669c0cc58ea6412e63afc4bb4e1629e9fbec999f6bf8a8d311a85bed1246c990a94592efb67af433c6789a9448149a7e2a27e162070b3dccf206c59291f42cf74c90b33df705))))
(br 136
(br 76
(k 7 12 0x45cd34142fd4269a0b291ea4de1a4dc5f9f70d529373ecd31a68dafe630b27a27c5591b5fb1e622d44c66ebf86bdc5055642d1b5f831d0669ad4958c725636bf10da0aacfb09fc3485a7d5629f1b5fcc4f63fc8198ebf3ecd318e34d16a1146458f70552b1428d5246d7a28c3d9471b4f8a30f73f0f6858ad8da7c485ea8b5a92117b3f27e99c340f70d3c88b5ac6df6cf)
(br 84
(k 7 11 0x10d4c42ce1a98bdc2b51646d7f1513f45d56c522e45899c350313e8b21b1b858954d486a9427cb3a4a1ab57b84dccc2b69286ad59e45cab17ea527e22d6acf62cdc6395e4fc9faacc746e2a0db3f23aa562843517334fc8ec6d9efb)
(k 7 10 0x1355266eb3262c72f42d5a66383dad4b39b88ac153718efb20a9bca54a4dcf72627ac557a7f166639152b4bf3484aafc82acc828fb8a9157aaf4f20ff458f58bcdd0594a4c7d81a67efb63a2e22e810d3117371ee7e8a9a4267435596a8bce53e26e8b1374fc5c1173963bed4ac5)))
(k 7 13 0x21a7aaac5e9034fc5ac6e6f1f05e8a13d4bda59573f1fe3fcfe8b5a87a94a5ecfcaf5f84fd26af7dc5422d1b5a886a4a98c6c4cabd7e0ea63a1aaf7dc2c4a91246d5a4fc2f66e2f6ab1b5f886a2caf0bd292af97c6df6cf))))))
(br 122
(br 100
(br 138
(br 99
(k 7 12 0xaf2823dc9c5a89cbed5e8d17a5595e9388f2fcb312b88abd1a49497c5d529310223e9207b24d032511e499c42d69283938b307b2ce92612d446d461ed5efb4684a5fe57a0c2d4fb418b538a3d52b104b1849fa2e8d49e96093ace826f06759ad6764942c4e29395927162568812355f250ce57ad4f6284af2a23dab5162bc56a2df67f0a137871499162cc928de9322e5e1fcab1ec38a4d7e22c38a4d5f0b)
(br 134
(k 7 10 0x42c85a442bca38b95ab121642d2260ce44bca7c2d16162a38b87b0fe54ac4d342df73118240d0615ebd3887f4a85aa7e60a8caf22e9fa2d6e17f33133418932048b38abe161fc22d46892d4499464fd334bd16ad08b3ed5a559465aa55a741)
(k 7 11 0x11e38c9cb308b88caca08af859631724e2a67e4cc49552af22c4cd525ab4e5614657a3428d6654ac44943695240ab55f0b8b837a0c9516250974a0941458b15ad34a490b4aab40ff4b8b85ad2e7f2581ca456c5a9f6951f74944851c5cb324a1c53647aa5631b1661465a9f645aa45196a50516b39f88b16222c99a0495a0a8e2e1eca89428d0ada4a4ab11424a892a049516e8b51d0606ff)))
(br 129
(k 7 11 0x4950d00fab1609129b86c7c1e64a869830b2361bc9bc7c3c90d31d261bc993aafe165899f311322d499468449674122e8d1ed2628c991ec5aa4a8d678a8adcbf22e92acc4cb3e162447f2bcb331c4d89b56947331369bc5ca0a46a58a5aa6d220d4b4dea325106225464dad56329)
(k 7 10 0xab95c2c12b418f8951dc8b85c344a60e2c463ca60a166ab0abb28f72912b0faab548ab1ed8eb126ecf88859a2f292624c4ea58aac06f49917319795ec785c9c8688bca453d1622c9b8b98f311318698e137318ba26160a398c5c25cc14daa428e2e28e4ab32229395285b1d631b)))
(br 104
(br 88
(br 141
(k 6 11 0xc72d6169f09fad4484ce899b9f627e469b26e888a6a256a2260a2b2a6a247b7d817d4246cf4444bf334a646a320a28e46b304797e6223c99a7e4659aac525114d848ebb119389bc455297)
(k 7 11 0x3ec9fc8e1a888fb2ae0e16e9fca60aa313227e933892324e0a1532383854cfe22222a97fa5c4443edfe41527513f8b53ed52c71264452e0ff29599234a51113f94c1482bed4641d0542c82a6f116392341cc72468293723e7188a5d572710628c19e9a9b1ee6e2dc4b5123da8c94a7e9b5a863d1cff07f4fd1f4d91f51a24a490b41ace0a152b323ea311e8fa6e4703))
(br 133
(k 7 11 0x26e9f252b723eab11634e520bd4488b122d360cdd3e4a566638315a66d31c27d1663c1cb355c9c2f5365b8c5224969a682b046397e245a7314f8488da63cc5562ac8b31d671b1662dd122fd322dc13641cdd32bf9881223fafe6259ade5303)
(br 98
(k 7 10 0xab4344f88d265570515683a0a146b70c19ba7c698d2a088b34d1a34c8b4faae2327051afc34891a6c8fa8d1ab794c0c2848d11a56cf6bf5181b4894d92913f2fc45468d5b8369312fa34a78b531e8e4a5fe7b55935099226b7052460f7399bc453f1b)
(k 7 10 0xd31a6ab24e8189fc852740da6b712e25cbf60894afe7e2ac94c164e2f459c14bf818949032533f36adc4caf47fa1ac1698b51470549c2528d4dc0c2dc9f82c6c21a9b2369f5e86b46d6ed344c7c5051a051cbc9f908d340e82bf4c90346ca320ed3091a35fe34e0eab94826e830317e5584fa249969c842b91a41c8d5592321ad34fccd7a9d))))
(br 136
(br 141
(k 7 12 0x2648b84fe6f394f84e5429f6090b2b634ca12d66e9f5485a9ec4fc8cc14cb14998bd2a49f2ce9e2f44fe92a927d6a16b755345085f5ad64a3a675d11b6d15f5b8b8991664c9474fd6b498293f2644b96e31d8a4fd37490a8cfca4d1d2ea97d933315492644baa66eb1)
(br 138
(k 7 10 0x22e90bfc58b1c9098a1e562ab13f5485485aabcf2b155855aa45588bc9d3f5988ba3c4b9373f12eaf54ac6532313e1e47f5e9824ad3f57c22d562acff4fccc5253eb554b4c998b109758aa67e0f2579173355854cfc2c57a08f46d2553337f846aa44cd5e524a99fac58efb)
(br 144
(k 7 10 0xa918234e7e9914227ed34cca415f3f7d8459ff3f0459a4939ed6b2950894a845967e94ad49fbed32cf1520c199aa52e9398e246af1f6c7318b533d234165225c92a563d936a109f2a5465089daa5062a536b50a4a04fe4d98e2ca9754bee7eb1)
(k 6 13 0xcb5eac41515ab3c50b14b14d53e42c50932cf13e4bac57a0b54fb14b112f0b54cdc34c798584f91e991234f91ea9628478af3cd251758aac9b9372a58a414a4952b558b1c69a7e5990563a2f29))))
(br 96
(br 144
(k 7 10 0x206d31130517e698a12fcd326e7fa1b4127e4fc163e991424b8ff698d34f826d33051364fa8246cff4cb4e3e153332844f889a0b4c578977fbee2abd041c15164c8af0af9fc15f6cf08fa0e0a2dca0917aa8af25e92aca0426d2ebd091abcff99aa5f6b1)
(k 6 8 0xb127e32e069903cc2d1f81cdc132bf41606152fb1a6bd8ac3428532132d316efb5e8549365bbed631b095c2d1b4353248c4ce2ad35e82f66f2709f62c6e0b39))
(br 88
(br 144
(k 7 11 0xc716a7d8fb9f9fc27d6ab70c72bdf631c9b4b89b5584b9c431d2e4f936595ad2426e2e15e8daf4c72156a11b57a041c55ebd1fec77da245092e55855a6c8b99e2ac55a6e67233fc5aadd3e2844fd1b4d95eb525d7a991fe4949922e48d074cd555641c2653f233fc519373f5a857c8c4fce2ff161578719fc55f6a915a206a12ae6613654aae2e31c14297639756a20c972ac20d6a4baa53329)
(k 7 12 0x10692cfc8a9058dd24959232d67ea9096bfc9fa93058d87faac20e7ea4ad62ac7152598b326ec7508c713665aa56a03e9428d7fb1caf0c5246a97fc6d2755c5c31d6b0d22e45d021672513357b2d52102834dd422cc9ba7e52d5140a932510699828af28c47b1c27e835b8a6a25462971541c519972347aa56b03))
(k 6 10 0x34d5a9f0cb2fcab17e55a7e0e991331f0fb8389f9189715c4ca469f24612ecb83cbeaa106999f827cb544b4e3e0ff699c517494339163fe7e44ad4fb8aaf448c5f95665c1c4b65e972d53329))))))
(br 130
(br 104
(br 123
(br 92
(k 4 6 0x18eb112ba08aa4448946a169f)
(br 148
(k 6 10 0xc70f67f2b46996626e2fe4a7f24a41a6c92b4cf622260cdc831515fc951a0feb331c4d9264ed06bb881d0d4f4dcdebf85a944190b638c70f6859fd660ef3f16b1f16a8f24a419fd36b1)
(br 164
(k 6 8 0x16b2316a58c940e69b8fa23370bf2a258ace4a8fbfc112bd2464bac53655c314f6b54f83da245a8894da7cb1235671b07b5687f2348d8f6c54f88d09f3db1562c7)
(k 7 12 0x1434feeea513720cfe69886a6e8dc458a9f1253f87f23e889d56624a268eb115a8b327d7a18f3109f24d8e24dff25589e44de3e27e1a096a7d7e599633798a244c41fc8d1be6ebd2b44c4da434feb14d81ec9b88ac486a6e0f6b188af53e0c54de4a8f0f68593f0d3fc1b4913dc6d7e1ec45ab44987b41ac58e99))))
(br 133
(k 7 12 0xab23f290a527d129491f5585fa648fa4d7217e990934ccbd0763c8456566132b70ca9f4588b24c3796e498b73face522cc69a4c839829f5c89f1074fa2d561bcb90dea52ccab24c2ae0e52a7d8f270a52644fa24b98689b0736088990a7c48912b38fc6c928b39b8b4972b324a9b97331a7869a4c2964a305319ba6c37ace3e53c4d84cd452d4195118f2d49cdd7f03)
(br 98
(br 129
(k 7 9 0x3d98ead11f4dd7ea3146545293d94909b9b851cdd8329468304b7298ea9494a3e09b8fd244d8ff47cb64b551146c19bca51ab709926f4747e6248c7fc9423e468dd1c4dc7e92106b707f9fa3e9b27e8fa8e52b1)
(k 7 13 0x20e6926444c349789fd6e0e8fca49fa562533f83894a363eab09f93e9322c32a8e6e24c36d1d1f55898aa2996388b162a3116b727e8faae532701cd4699609134dd470b727e5b5b44826a9fa8eb69988835cfc978ab34c3ed139fa8cc758d1c638bf4d88d0c73da649fa5eb15196e51d3f18eff5589128c731125b4fd6e924ed3f117132232b9487316c338b127ce69b11a52aac4689f44a8e3f1b))
(br 88
(br 148
(k 7 11 0x4cbfd4323e9fa6c8fadc47d464856926e41d44fe4fd1f4d8599fc9ba8c5b136b513b3fa0d6f0322628cab2ce4a12f1f4d89fa8cb55bc6c9da361ac9327f1f2634755c9c2948925e3e93844c7e422649b8183ba241ecab9fc1d1f9689fc7c3fc0c8fc9c9f815b6d36cfe561135b8fc8526d3)
(k 7 11 0x26e4dcd34365621a98a5a8f91c0c27e995589963855c4435957315cc9c2dcd31365b9a67d04f25d365b9a72da4c6c9ba367f84bc351b31c2faacff4c8ab31d1b1a6ffa48a1a5c41d464bb4d7321099558ab15651ae64e26e06133410890ce96a5da7498d8d3214699c48d849b4dfe34d57491364b9a655a6449d2e224931269769ae6431f))
(k 7 12 0x1a62b65cb4e5e0694767e2e65ed395c844acc17f88d26c4dd1ab721a95b4e7f032272703bd6e5227cab0bf2e4ab3493f3f156948ff2ad320d29730572d39084a67e59aac485564f9460bf2b69ae64e2529b8184f8e30d146146691fe9f132b969c845cc9c5997226e8d4dc0c5193614ab3132a33489b292a3468d328c5cc8416d4626ca316da7494fc6d131f)))))
(br 92
(br 144
(br 133
(k 6 11 0x15b4b9662648b60a4e5f0d1a6a684ca7d2e5989960c7c579a627cb38f9438388933e1ab52962be8e22c9d17e579ecb313e4e91650d5ecfaac9434caf5e92733c5555f2f4583dabd8efb)
(k 7 12 0x9396e2f5a69916e4fe4e27f2741d5e69c946996e16e69a656234c69cad272913f24e6b0bd9f84fec2af93a4df71515e818819669f84ca24c74127e6a24c55d045999655ac42d5252aa7e4e089a0a7c41ac56e1a42268281132448994eaf43e819c6b4baf532b169c7c24ea124e979590346c498834eabc284b7b28712dd3a8b92815e7b50acc24f2b24f075092b4ba2c31a7d6a12f4fd5ebd22df6cf))
(br 129
(k 7 12 0x26a2cc3ec8c59d0562495ee4d44596b2b4959e19eb58ac44568b35b8b10b7315473f2cc1063dcfd4b48b3e4a11a85adc48b3d1628d230bf86b05322642fd4256b3d6b2911f5b90b3dd3e2459e5f8a353c102c5a79ee53e169f09f5a69e3148348b3d1617c8f47c7ba169f0d68f9ee85afd3331)
(br 123
(k 7 12 0x149929294e5410e288a2c2ae7f2511b49488489432924b1111b495aacc939a68588fd252588af42ce529888b55c919c8af2ac4896a9f6283052645d5c41d56912d5a70d2624a5318592308b4fcc58ac7)
(br 138
(k 7 10 0x16d0219e5b88a2c2bd8ab5095c45314591347e820af95b156b350a33e92b24f3126aa4a44a345822d42102a157b3d6ab31a693a567d898a2d41ab822cfb49cd48dd2425df64acb0cfd173148af43150b83929444b59589d18a858328a69f49a2e62262a4ac5f6c7)
(k 7 10 0x4588b2dc450b47c888b525ca34c63f35067a2d22518cf5aacc989114c63e12b48cc61626288a2d9ebd0f6989111273158849cc507949290cb24d3f3185b1c08986c2c4fb145e96acf9c8599f51f26acf05ab3e566388122c55a649186b16224ad355b52528c2859eb516248d8a85b1e531b)))))
(br 100
(br 133
(k 7 11 0x31cad0cf81c9452dee4de070d2566385799ebd0b341d5ec79291b132a7bde1b3923e56856d3251d3b41d7497bee1a28ea5abc2853abd156c71265887f50acc4d8ad4e8af22d1b50b3ca38af9d8b22147f22d5a0fec750a964b2124e7b855c9d7a496423de1a29e274a141c9453d375fa66060934c9477dafd8f31)
(br 88
(k 6 11 0x3dd0331c888d39cc3426d5e8d91f698af3fc9f9fd1f146cf81826d2303252939fca359855c9d8f2518e28cd326e1ab50a3c9d8efb)
(k 7 12 0x40c2b62292a1a494fb909fc5685997acf92c9c86b4c7b886ad467c948b3f90d69ddc40e4a24e6f4987118eb50a15e98efb8a91b2628b2d4fb12729257c6d6613b2746d7a4ad1b81c943ed1b4dc359e1a6889434916663cc469c35ee7b0fb98a4a4548db3cf738833e1a7d8cf92c851b4d89323e7bc347baf5a72f)))
(br 96
(br 134
(k 7 10 0x13a40d36b710b3dd129f1129c9034844fa9e57ce616107392259e24c81b1420d5f0b12685adccf94a2c908c515b51ceeb123657b3e72fb1038589b2fdee2dcaf0fe85a5c518a3819ee832168d91f42e067bafd1207394a6248c0cf723e5fa8d8a99)
(k 7 11 0x8f99681a049099681a64aaa7e89af4266072927e90a073710394867a2c27e3e9990844af467a167ba4281cdd2998a849090b4a5167dab444d372271b458f746c47d47354c9310ff2fc409471f94865a7465a053798a6606c5))
(br 88
(br 144
(k 7 14 0xd244d2444c344b8972bcc74a50b2369fc7d0750a6240cc72ac0ee9385a5e1a9917a4f902638cf41c5192e4fd327125628e0e7d09f2c8af4ca6c2f4e640a261ab512e579364be161a657a257a42d8efb2862b5a61fe7f106b713f8da6c5195651ca54d8a54fb4cb249c7726d0713e41d5f0b10646cff50b3e722dc63d1c5e98e0daab8fcfc2acd3a3c1d3325)
(br 148
(k 7 13 0x1f52d0ef514d87d33c8399e77859a6f712250d4b3fa363eacc56841c353110e69a6e6d4c89b13626c8f95b144dc356a525431069bd4467d2c518f6698a3358774196650cc52dcd3568932ccd39583ec8cd34dcfe4b030ee83883a654224a41d96a11137fa46839f44bab4fe2843fab64e1272f2be1615a929f447ad453e4683a658ac7)
(k 7 12 0xad8187b26c36aae7f250c7628f72b6678715a8d33ec6e1b3912b559fe18afb638b505998e7b26c5a98e7faae7f257b93116b2b27e6783dceccb21a9b7bc960628495936c53ec31556698d334859a6cb734cf27d8dd24257271373fe4af746d7a0f791c9447cc60624ea124ead26283bdca891b3de92c56395109b3c9564bc6c3d9961b496c1d3662bde1a99)))
(br 76
(k 7 11 0x6921b3f90c7c5095a246af2b4bf4c60641c3d8ff4dd3f255e87b26283a8432cfead638ab2fc9f0ad2fcd212ead2fcf620d3e7f0b52bc8dafcf61353e9b86bdc5f8ab2fdee2347b8182fe46839a491a0e8d1264ad0326e5fc6e8e20eb52ac8dafdee7b638434ff2318f072375b47c6997e5592548d075abdd3ec5)
(k 7 9 0xb31f6c70c7a4af4a498e9f08b3ee2a1257fa2e52932066388d1ed7a16b494953e525311664a67f254982d6929f10746b1c1ee92bd30bdc8188b46d662d50326e3ddfe8dacc3de6e8daf4f62d48b1ef3709ba4c6d3ecf2929c9161fe22e36695a87da342947f7d9a44ae2a495ee9f6383fcf64587b679514fc944fad606c5)))))))
(br 123
(k 7 11 0xb33f936bd2c40f7414b62225ca086d25e229b58854c454a26d7ab503cad4b92a62249485a0cb94c8b31673516959c2c9b5e8548f620e17292d226d3e0de9b0ca9325288a0e16222653dcdc20d1ebb93e4a4f65455909388d1e172d52afc2a4b58888924a88cc4428f69718a9296a9b58860a7c5ca5d7a25288da49c8858f6bf94939889942fc8f94ad42f4b19c8a927e698893717e8394cb54ad3)
(br 129
(k 7 10 0x4754114a30492cfd6f2909b94a3a496831f12d4dc519a53229696ca54a8eb141328326e6e608bd598566222752d306533752c2c62a165e894c2d4a1528f1594a67ea31474cd2947e46505299fa6d62b509fca52647d0b5497a0b70d693348f72923e12624b2944507375fc2d4a27e9313f3fa6d62d3)
(br 141
(k 7 10 0x2657e5ad0427d7a52b4c4c94a26cd35e852b4e3e9d16e5293e53d1f558ab14ab35f82953a2f5129f69c2c4796e4d91f23f2555852aa52e27c971528f11e4ba6d6a0b942912a326caca664ce5e0db598fa5c10a5faa94a5aa4a9f69ac48e84c523588bf34d4b2dac834ad4b72ac478a33ecd344ac40f63ba8d7e99a089f29452ce4a918e518a35fa6622c5)
(br 144
(br 105
(k 7 10 0x4fd26b707549c7449c445c8b94e89f1d4b544af412b4fd7e93948931fc898f92f47e16a51364b87f2a438a5e824e475aa89d2a64a15938a4c8f89f25c7f2533f49994ac84195b3f94cb54a112a31069f27e8fa6d6ab1)
(k 7 10 0x4dd94bd12652c742acb73a89b126ab0febf5296b2904da64a52d452aad462f4990bf52aa49b4bc7c4fd46638498eac7558a9214a523e47d362a6a355252429292a54b2d4b89f14aa312d07e34cfd46a904fcb4214d73f51adc9b5aac42dc52a7d6a5585ea23475f84f845a254ab5147528ab14a934cafd8f0b))
(k 7 11 0x4fc2cc521642c3889f42cb634b16b20d2c58888320e979ecada6e419a44ccfe45c2e52a52164e89f1371f13f0b44af498891a7ca329497226b24954113f1154852a6c9718b570e244a7a8fa8c4486b52ad6720693f93f41a945a9361ad464ba2652b1)))))))))))
(br 104
(br 126
(br 103
(br 90
(br 69
(br 136
(k 6 8 0x23b01202a92365ca7c8593349d3e8321a7f89f475738da5c27dee93829a5c34aa6364f4953de173709ea429f10e4aa5e662a4a3a5e36fb)
(k 7 12 0x7f9721f680c2502852363fc3ee931b4290b2371981c1425e1a8d8ff2768d9ec5963280a3486c2e0642d0d7a825e1285cdcff2025192f1b42881a3620e6ea309eae63286a5c7fa364bd3b868a8acb19484f59ba9cd2c91190b701819ea26685cdd1b1219badcff34c74484f74e93349d4b2364850593cdd4e1ee2bb19aca0b3746c84cd53e086cbcd2a720c434d28ea244492134a552ebd))
(br 81
(k 6 10 0x10d097a3ec986a6e7b23a0f6c93d5034e84151d324f72d3d66f4b11f40a3a43493cde220b635a047aa34691024e9ed933b10221234d260a13b9fa064b9a5922767b0699da7e2240d111a63b1b)
(br 89
(k 6 10 0x42c9d02f5113ca7c9d2a4ff1b08d548bd4e840a148c91baca6abd2365cc453ef715252d4e4e51913f5fc753b03)
(br 65
(k 7 11 0x4de229f14e27484a5a4dd7a1113ca0b37859cd3f271351279ba77114fbdc5c9fe1ee7f88cd2e6e4f0ff90cfcf621abd1134650d5ea0489a1a2e50d27b265e2b27fa22751a63a2f44cdf6869731112788a053e971821ec7fc752e193210f68ec653b03)
(k 7 11 0x47c85829015e90910b499a90204053d4ad5d7e7388a7c4d4812768d840a166f114fbdd0325e9d919a5a364852d4ed4b12d89cfd03af846697372328991f4467e81ae44aa06277114fc6e9209f373fc4fc6c9a875256227fcfc8fc0e3a97)))))
(br 81
(br 100
(k 7 12 0x26c8b1667b0bf3dc6c465099b85507b96c24f58689dc9484cd6368d07b24a9aa36364ed3d25e1a09a4293f34a6ca5869216367b9bab44fc88a2e6e25a92cfd334ec81a724495a7b3e4569532f86842cbc2d93f5f9ee36c513f52c52d0e408f65b40d5a24d1f40d7e9d)
(k 7 11 0x265113e4cac113a23a8d9289b93a9962c64204b71f227d3f3e55a4b51f46b044fc833985ba233f32b166e05f568b76296c5b98b372925245b5ba34978dc1413f8fa229b13244df20f9969ea658ed2e6e26481be53a25e99a6e1a292848358f6854ccd453e071d0f64f892a54d22dd1b0528e0d2955bc4636bf))
(br 84
(k 7 11 0x19461a543a82dcffa5c751b191864dc49ccc9ba9ea4c6e3a4b4329726292b330d24f9871b88bec2368d10a2ab1b8f9d66a25c96c6c2674f8593f8dc0e3a40d1b2548d90e26ef70d31b4db143dc4fc6d367588afc4589d2366a0ff46d2284a349d92834a127ba4c9fa369b1558c8914264a4351b4266a8d274ea1ccf722c92bfc3ac6c9092544e129d237014291b21a97a4c4353746cd28591b97a2d8ac9)
(br 96
(k 7 11 0x652543292aad05ea7506172f9202bd4b9033fd1b20625c8b9b9ff653a90d2758b1913a2070b46d2a26d6ebf03c96e5ca2c8ea22739990d4dc88ab4b94b91d242978974aaf41d53e6284f53e3297e734a84fa552f118dbec13e7b4b85ea9d1625c5ea2d020f94aa7c93a9c4d8fb49ab4e626e7327c4bab49b9033792ea78d88da06a71318183d9d52ead7f888a544f8469cd263e452df2934bab57305)
(k 5 8 0x2f44c8a5c9485c857a44df2bf05ca4df2494c55ec641de5a49972c9)))))
(br 123
(br 100
(br 89
(k 7 11 0x2bc34ff256c711f868918d95a11147ceb0d46d52424a587f9bab58f3541425e362372f5c9fe06197a37190935f9ff130c2469732b63a14444bd538871168d548b94dd1b518811032f23e4457222c5b7fa352eb5)
(br 124
(k 6 10 0x29c4b51956b1c49d334ac45cde32232ad2e50a2b4a79a884a9d8a9d15a8283dcdc8cae50a4644ec7d8aa3)
(k 7 10 0x12b2fc2a4d645b0c9b98a82a8c2fd46274b553863ab48fa269b97ea308551ad67e7b041869458f6b55388d972853144791f9f90a93ad5468911e22721425194e89d24288a32b94291b17a56c348d8bf142c38985fc4d2b84a766a2e4bd05cc7c4f5732b69ab60a22c7b17247886cec7b9fa8d6a97)))
(br 94
(br 105
(k 6 10 0x85c948f92f8ca744987cc65114d9114b8acc64a6a6b090c52ac453f3709ba5e32ff0854d8c11599ba5d5a4cc14d174b0559c9f33b1f30b0ba49a6b2b1f244a6d3f0d2563e516499194152eb9)
(br 90
(k 7 10 0x1851126ea713ebf02765b134ae122048fa4a5c2254e13f091a52e8b1824dc889fe854488ca748cab31b14d4d52f84ab30d3fd2e9b1364ad0d3fc49e931b4f89d2369fa585b1ec8b26c26cfe57d492da7e6e13a2b9fe9b10a9f5f89f2344266a889197f9d446a052eb3)
(k 7 10 0x1397faccf91f3250f94d9355984d926f924a9aace6e2ce32a126a44d6d564405139a92b09969092964dd64a6ae6329712d093a5c95f225ac324d354b91923284a14a0ab3250974ca133559afc1a4914266a4dcff8c919232ff14e4986111a7325d36204931fc8959cde0ac1)))
(br 97
(k 7 11 0x27426a993e53a9709721a8d885495fe8da08c58894b4cd2747df31909927e364d51b3fc858b38da3511548286133508dacc59a633542a6496a3ef94eafc8c90d9787cc96161ff338889aa235b8fb4c6093f2328fb05fe5253f4c493a3f3d0b342a9c2166246e3e615c88525e9fc9485cc58f05)
(br 76
(br 95
(k 6 9 0xc11664d5434b11b889fe12c7ca4d3a9711b3b88f9d66a26ec588aa45192e28cf626c639ee7e2568d9ac9b11b519ecaca6a498a988c2e6227c930934e98f3521a8d98f1126a4ad1ba0bfd6685)
(k 7 12 0x4351b09312e6a9d051a54c56088591b88cdd8ea11f263849943251f2274c73e463c46ca8559982142c1106f962c648d98a2768da5d7228c49a0449942731465994b4f8de4bc6c25e2259bfc2cd1ab9608b324a8cd2c85893959cc2629ba564d111989d5668563c1488911222a762850c651147d8210b194444c49a25e7a4ad1f44c1572d3))
(br 130
(k 7 12 0xa4a9731232f956b1c1f337af84466e8d46506c10972ce924451e20c0c27b0b6b39b9598dd2502232c16388ca0dfeb5060a42839d8b528e3e4ec9ec6e2225c60a544c53d60a3526b9060cdcc7378d323ec1232b54091b888d32d48cb05fec5)
(br 124
(k 6 10 0x27463a841074b4e94b63856cdd825c8a162c6495a328892b46582d324a4ad0b47d3a42ca5c4d1f4a98abf)
(k 7 10 0x4bafc4953ab3232c10de409feb51a652459943095a82a51246d2ebf11254a12c10c14492d84acd1b351822a49b9a6c112e69ab66a2cc8d98e54afd0a11b5192e155092e582bf4a80e654cdd82a111b5187360952bf0819891223e7360b4d8a23640a1447d3734a133f23649e3284972b32321a4c293b049d854cee1a409197f949566365ca5d6b11)))))))
(br 98
(br 124
(br 105
(k 6 11 0x31c4ccdc86a2ea325e274478e7375f88ca750d17e2630b2ea23374faf424a8cc0e7699a6e20a93959374cc9ccae2e24ca109f8ca1a8597a9c4fe5627b391425ed2e2eab)
(k 7 12 0x49c9d3e5bc1423a730e69f093c14e6b79ba84bf13e23e23d262de07378286089b5bcdd4210392a328fa7497a3f0d16e24c8f9ed5b376491347c978939bd2c9bc0d7e1273f27224e9699c5c4cd1e4fc9c3b93e278c905f5ba233709f059f93f13c9f93c7d56a313742c9f50881a269393185a660a5f93f21649a233749d56c7))
(br 96
(br 76
(k 7 11 0x4bc88a7c63885c9c4aa321cd471d24e28e07119ba844f98e49d1b5b91b1267ac3463a371d27e436668dc4546fb23a8888da3e8893d46d318e5188d9378ea228fa8c9e46cc728d525950b18e4ec7606bf14616e7322ca3939111ed0b81813e7350cdcfb14ed32fe3623b0334dfe2828c94b40d2798a9c89a3298a8d8f05)
(k 7 11 0x50926c71a6ff050a4d8e2fcd37f9a40fb89d256a1ac4f44e32812366393d699462848117e7d9423aa54e610b9ba0e4e284fb106bf54c4451840a2ca321684a32739388ca05118d9094658e34dff0509b2541966e3ea8d6a21c9528d422568d9cc0fa9b34c0d7e28c27d6a508735fc6c5fbfc2556a818e8a3050c2ce72740c8ea1622c509cd3f1b3fe0ab7))
(br 68
(br 81
(k 7 11 0xb724e8fa7eab13346d7e20c9b93753636bf0658dbed6e25a99dbd3f2832723627e668fa4e23e9f5051d9f975571116e2261a64e4463f3f55c14509f611b88a15035f91749c8ea233f47d56992364e63e46c1a67eab8984fe6ea08bf3dc6c99a3e93a7eab888adcf54d25f3911746eb609f139fd061ac9)
(k 7 10 0xab23681903418254bf8d9114750581a6d6e22234cfc9fa2d56b5055d2d4a8fb5f89389c7442d2a898a95fc4556c709f888835a817e62bf26246c17d0b315f91b4aa0a9f5e92b12a82c6c9fc5c82c7d56d3))
(br 61
(br 99
(k 5 7 0x28cfb0ff3492705217111027fa0a2569ca5622ab2368ea2214f0534c88aac46d4642afe6299)
(br 105
(k 7 13 0x1220bf4b51b4e66f115aa7c9b9398faac8d88ea54bf9b8bf8f8fb97af48ca5e40e362aca38fb245093e27d3246c82a7c414e699568aec7d5646c4e89f30cbc566ba26e071f5ecc464851b25058f8acaf482a6455946c98d8a33fe3a25a8fa3a731378f8bf28e368540c51ce6233f)
(k 7 11 0x5251939c141a50a9cc44409fe8e96f4253988cfc889119faac5395629e063ed032ae7ec915646ca3aae0a4345f93f1b2ae2240c88c6c8da1a445573f4c92d4bd1f10a48c6c0af0d2ae269790d40c8695713929372ae3e56511504429234d8dcfd92a3)))
(br 152
(k 7 10 0xab34c27e69558ab6990b63c142fd4255af417e559a6224dc93aae0a46c4187350cdc4dd2f8dafc9fa3e5064eab4c90b20a5397e99095349021ff5b127a0d1d1142d32ab6384ac146920488a0a9f0f288a0a46d1f40aac3c94242d3e23e7955af5a65f)
(k 6 10 0x54aacbd07dc9d1f51b2425aa95584465ac734e0a5e855a362ad0db2a8d926904e61aa364cbc34e0a11b519534915255ce5923ec4aaac7d89521d56a914650b4e22c3))))))
(br 128
(br 96
(br 94
(k 6 9 0xe69f7d8a5a7da62b29d5a97413e97979ea2256a4d484ad61a11dacad44256a69cd53a6b2b24b4fb8485b87384ad42964c9cd3ed31124fa5e6e23a84ad41cd3efb1594fb4e3695)
(k 7 10 0x2a5092e416e952d4619269d3a8bf254b712a5a96f1b27424d2ab946c7407539a4e9f5a89f46cc713eb94a90d17f1b17e46c4ecd69722d3eb946c44206bf20639b4d2a13abf2369bb4dea554f511b237035fa56222742752ebf13a6391f5cb4e6a99))
(br 89
(br 90
(k 7 11 0x1733513a5cc744b85b51a045c8978dc448f83da833f88aac52c4f9573f2364bcbcd62ac566329d2e89d13a7f13b0325d7ebd1164b82bc6c26e6e518a3a5c5c51c9cfe25c4389b28cae3d9fe7e26c8d25ca38f88b31c5c902a310e35a5e5ec9)
(k 6 10 0x17e559d42825066a9d4b97e9911b8c95646c975fa344261ac90970854eafd321eb1b1330d13e9d4687b2127aa3592a31562144990b42afd320931ac7fa0a163da1592c7))
(br 75
(k 7 11 0x4e91d13f114aaac2a51a23f353d53a4d4849531d4452ac31114f8a946863a149d4cafc8e84fa56221262fe3f3513f2fcd39aa153223ad346ae444d1f4e83ea12a93a88da35ea112b942b2413f1b2762e6b31f4a9351f68da7d7ebd23ea0a3a23b3f88847d1b3523a810b99fc453e12f2ae7e4f9ac8891d4484fcd51d84a54468c64f93f3dafd7a10951a34afa7e8f9ec8d91621c6b63cbd92b5)
(br 68
(br 90
(k 6 8 0x26c46d1f64a8c4d8c92f4ab8d83d682c90f5a0a35471731c5051a137378e88ec7c46a3b115589b1a6ab15695136bf5e83590e9b10eab0f6594ae46a8d933f)
(k 7 11 0xab2dc474ea2dd1abf1117d89fa544a90afb5b84fd1b4ac444450a99088c6d2a8d5f935234f516e15d2f1ed728564a8c21428d0a995f89d2220e62fcdd274fe3a95558445355ca1496a069d64b1c88842a657e214955b80bfada663e46cd42650b115c8851eaab08fa766a2368fa8d0ab9648ab27c9f9ac5593e9513a5c89f8dafd7ad3))
(br 61
(k 7 13 0xab2e446d2a46afc7a93a2e50ac902457e46d2a9f5e89d21572d314e4f8ab4a88540d3ac7088a15321ea8d64842afc955e87d91f40c9093789a368fa228564a8c2228511f42b2546d35c85e8752563ed3222c723e5ea755647c204c31d23a9c9731123e474b988aac2c89b27cbf84af43ed0310ed34d91f558572e48351b256b3f)
(k 5 8 0x1a6b905d12d4649afc234b951896cbc3aafd52c92f4b2911468bf12ac72f63aab))))))
(br 133
(br 105
(br 124
(k 6 12 0x8bc34a7a5e5fcac5f8ab2e67a2fc1850347adcab2e52a53c5951e86adcb94290526ebf5e8bf13ebd2acea08f27e9697af4206c3a5ae42f69681afd3b25)
(br 96
(k 7 9 0x2554ec305e9e4e68d89541482c7d4eb707a92b375b84b1417aa754e255055ca6431df6254a723e564bf9b9d44349acdd7b4b2789bc242550263d249a92a82cc4c211b98d3d1f1114388ec24994acdce69f)
(br 152
(k 7 11 0x14f4dd324aadc5093ebd23ea7ab4a79378f9374357e2ad0d4dd7a63972930b99790530cb98f888a645598f0536a9c235865f9722fd3213f4b25f392645fae57a9d10521455a556e445055c89f137818b942a657e23eab0f28292a9f13781afd7a89)
(k 6 10 0x274754456a424690f284a4d115ea7c8faac5bc5cc7d562de4fa3e5fc442acb98fc156e2ac7a8858da7c48a125cafd7a23e41a9c4b5398faac2ae3e7717e55cac4bd2164b1eb689))))
(br 99
(k 7 12 0x28592b31f65a92564a0a8f0444f24e952ab4484caad0510e132ab4aa0b37988b541422e4efb12a5091112b1d5a89382cdd8225a938ad2649d9baac988999bc15f29f1327c859a666e5a860ad41bd32b306737a9c5997293828a724c56be44984f9b88b29c3ea24208fa9337acd932f0854f8a11124ea65662a452d2a54a24192a996854a35ea9d5587930497a0a3e69652e6e6126f0321526bf)
(br 96
(k 7 12 0x3f8954fcdc4b54b2b28ea23374fad41fd3efb2fc5a85e9269f7d80de7349c1449bed720f25aa0ab30de8b12a418b50cb055983cad45cc151620cad3d488ad4498933ac14969269539a7e6f2709f4a84fcddea0792566ea5a7d6a8297f1b26e7a96a0accc66f1f8289ba0c4d906b724d7f03)
(k 7 11 0x103619329d02ac73a0a356e40d7e891039ba3655886c0c3ac6d921227516e6494f4dd1a7f14f8d8c92366e2653b035facc4743f8eb494fa0608b8da069b23681afcc920640d0645adcab4484e9fc17ebd26e558853d4dec9338794154b2f4828dec93fc6c5f87f1498da1a6f64c0d66b5))))
(br 143
(br 105
(br 68
(k 7 12 0x3045caac2757e5ca643d93e19c4f2369f25e5e245313d50313e9712eb9908a4a448dd65312e57ebd0b55c8a725e5e2148dad5395184b8ab25d72bd0674d94e51ad642c91825c8ab5a84faf45393655ad6421828d07b5ca145b956b55188dcdc5bae57f110914ee924fc7b27eb227dfe0bf3f25d564ac1dd2babd244c92f3f17b2140d7305)
(k 7 10 0xff50afc36adc4de6227d0d3d9052fc6b4baf4324da2f52eab14628cf62ca6513bb2a149591d596b69dc152eb92b69d84ad25197fa1a5cb0482840eb31b6188d2b282a1572234c311ac94b8951a4566367512a5aa3282a040e735566369960a9c5c9191865cce63a0f64dc954bce44d92e3bc645647b4bae57a1727b06b5c97e9726e5c94ec14c89f9ec9085f29cb9aca5d929d))
(br 81
(k 7 12 0x3247ca3264a5cbf04ed6a8964842a4c24d0a1ed6ac9044cfe77054b8895fae4225922ccc19d8b732464a9d37371322cd1a2cd923252e12e5fa651113e2fc974cc140aebf2e4f65a91ac944c6c5a8993e57e2074d07b9b8c35fcfc5c97ef964a744b9f24944699446a228e9f29511a8e9f3059f81f24f5fa34414bf7c854cfd6e9522e2225f4767eb5448bf474991863db245f92564be53aab)
(br 90
(k 7 11 0x81a9c8ca22566929f09d5e992972062066f206bf206b723681b25120e71b16f036090d46c9ca32ff2b29d1fe4bd594eb252e9b2364b844a32a4c6cacc0c1bd3646cd6975e88da9c46a5d92b31664151246c46a3a82d44a891a4fe3a8923264a752eab)
(k 7 12 0x18659a844e97227586971128d8619d52eab222468236c32ae628d09759a653abf10346d662752ec91358d827e6a88c6d033d84ca22f54d91b09d4c8955e9f2979688d9d44dcff46cea978c8992dc8ea6a46e228d12e256069323625c934ca757e13e56912b904b9ad732709bc6444cc5fe24d73030de4b89944c6e0ac1))))
(br 83
(br 158
(br 105
(k 6 9 0x11b20a6d22e8d91b2ad6a4bc81a35724448dbd5928911b4291a4bd9246c8dcbd869725e4ac889eb1b6183d63699414256739ba37114fb0425e939589bc6606156a14448540e2ef9)
(k 7 10 0x7c8b71668d20c5ca5d0b1926e5c8b730cb325e370524a8291712f1b7ab244c9f24e84ecdd1b8c88112e37ae51b82b04398693f91b5985ca370526e8dc45822371141427e3682b056e0978dc455622445a369723646d2f1122286a2e224b325e978dbd592b5))
(k 7 12 0x464ab0a124cf58ea22d31921214be1a45eb683116ab5a90d46d1712b5ac45a68910d466de135475114acaebe16b1d16b217f91b08b64c351997a5c46525648c312f42ae5a6f92361ea4aaf5162f44b9d63226f1123a22c8388a7ca5895117219b92f8caf56a1fd2f11130a7da6c1))
(k 7 11 0x25ac32f42a642c913e2ac969ead3618990e63fd52266071d5f9194e4855ecc44f8f55a842a06995f8ab2368bb4d7a46c5596a5cc359289186408bf2e51a2e4bf4c85cc6d0d4642ac9f84a32b55e9092da849730d46592971ea61919409194744b6133546869a8cbf12e5fa4d031a65fbd532109465069f0fb24e4bc653e6b12d3ee12955eb04508a38c9252e59212f9292abd232b969956f9))))))))
(br 105
(br 122
(br 144
(br 128
(k 6 9 0x2744e96a3045b9a5531d0b728eab4a8ab27d6b0518646cff60851b0460adcfa1fe4fc74bf26a7fb0d3a9911b6096a2b6732469dbfc27f593992f1b4f85653e892653a2449722556bd)
(k 7 11 0xa506d7fadc52d0352afc4354a1b56e43582156792657a2a45292ab72367fa1ac115628cab52ad425eb612a9b7fa362b31b2069b9b89755af5131f038b0e520f64e587070bf54c742d50740e3f590449ed6a5f88925a7161ca54a47c27a062aca97fb0c266fb83a06bf4c89cc349c932ff0bf4c93741c9ba8303acc7d7a9d22282a1a4453d4f90d979114f49d16a608ac9fc8952c363ea7))
(br 132
(br 98
(k 7 9 0x137284889f2a72a44f62246e0a24ec72470d7ca7c829f227b1128e93c1448cf251be51e1f2a34153eab08691f0751886cbc8f5493d43446c8c3686d46be54e06d54a3d56c911e48d115f9051fc914f8479e556bd)
(br 128
(k 6 8 0x5fa346188d5b88d5a85ba357f290972cf2341d1e2d4fec923613f2713f2306b478fe4fc6d2a48d7ebd)
(br 133
(k 7 12 0x97952c329eab04f52ac94169eb72fc1fd7e55af41119baf53e31d567b0a12a586255055b881ca4ab5a89f5ea244a97e28424e6d1fd1e955b882c9c8d09f9ba4e955583a9128f13d2fd2f9ba7c4faad7af916e4dc938829d6373d4b53e0959ba7d7ac1)
(k 6 11 0x4bcab2dcbf12f7ca1a4bcb5222c312ec94687c9b497ad48284acdab731c91ad69e0dac32d65e8d9482251a4adf2b72560ff478d8649b65ec321a20a9f8db0460ad67aa7))))
(br 150
(br 128
(k 6 10 0xc3324b50c9369225a8f963aac2d6527c8b564cf4a5a9a9187cc9c559334b8e863b26362663ea30a9468972dc28c6d8e86d94aa532275f2bf13260899304855b8c95a844ad55705)
(br 98
(k 7 12 0x64aa4434c797a94ab094a9454b261a872829489cd6427953295284e51ab52a5924cd4b094a94c9869c40c74fcd6a53249e0c39ca9455b24bf5b83a8c468a92174908720d5281ca54a41c8ea53034cafc60846912ab3256b05)
(br 133
(k 7 11 0x30c0e6998291b2b3374aadc2958e618449b49112a7f5b882a956a8f04cc143fa556e24444ad5571f07c9849d4a8f99e88982a7c4e84a54a9d6189d3044384391ea5324d6a96388f3249f5acbc609224f88563881a647c87ca5337818f94a58ea53f894a94bda064fa6431d4a4fbe53abf)
(k 7 10 0x40c2dca5272c951c346096a46d6e55c1431c46a5f0d54882a07290a95b9830d2ae3e9305aa26824744ce0e81d654a2fd034c861cfc2fc639ec5f98f2f17e97b0d4b0d0875a986294995fc0e5220e86b0c86b044cafdf29d))))
(br 129
(k 7 11 0xc32f40e2a59491d7cafc4e87cb14c747d4e2457a0f99e9fc42d2a915bce46388d4050b4391d0b6c32168eb1d2a4748d11d6294f4de16a55faa48d91d20a5fa958a13a63c7602236a72fe1611d53cf4a0afd058fb04113014d844a6c47e46a76485fc2c8fa17391365397f2952882a2446ede8fa9d6eb5)
(br 141
(br 96
(k 6 10 0x31427d8b1d18e535352f49cc753f0b1522d53525ea525ebd9cc3505216132a31465fa7d8a47c82a7d4f1116e0759ea7e2213f3d8283cc75394c8b727d7b01)
(br 90
(k 7 10 0xc514b0b0f227e9f8297a64c0423c9b27e0253c4442e0a234bd13f9eb260217e8d18a85d36220bf28cb746cfe53690a36496e23a5e9933f3d92927f0544853c154b511114053e31c4fcfcf618eab21ac90ab2dcd64a93f51a344aaf51227e29e5e6b28d4b39)
(k 7 10 0x2245ed645fca428d124349ec454e6287f202a35b852946b731486a16c921680af5223fc17c9f5592f28d4ac507f31d4e518a352b0c42d2a4ce5eaca02bd4ece46498e0c935b1c29cd6c5979014a82361aa70a586b1464c05461326d202971294e88f62a957ea9)))
(k 7 10 0x47cc512f475524e8ab5aca49491d62c448ea7a2f51f1831d4a91147c9f08d5496a60c75470118e09f5ea7452ad44fb067a324a509f5e96f390b783ad41f29d1cd3e63b052a4a42757a123416096a9f2bac797c2c2ac53b24894a56b05))))))
(br 130
(br 132
(br 149
(k 7 10 0x1735f4bc21442a5d7e3f8b912f1b9eac4474979b4488b1369828d182ad49ca49785ec9d03a7c2c24d4e5a94b40e5230636126b1638989122f5f34f55b144957a08d5895a939486d3058e2f47c95d214979791e932fd72f7)
(k 7 11 0x5a9570b23697ac4588bd15663cb5036289b136b112d3da969f7bc8c51e4623c85a7e4e2c4bd97be47b85eb0616236972168db067a2c460a4c4f8854d9824baf65f1903fd3e7c851a435b4bcbd622372f49d8a13f2713f2f85bec0ad4f8bf136ff58bdc2f52da5b164618a9f25c7fa145caf65e27cf7216a7049c2d4e55b141266d8598ac720656ca64f31))
(br 144
(br 90
(k 7 11 0xb19dbfc5ccbc7fd1c3e92b1f12b7ba021ee8fcec95a4b475298491a562c4589a4bda39019f84dac42c67eab2dc60a7e9f8f9cc58a1627c44aad7b4b0a55c89f6384a9131f55c9c5f8f751dfe28ea726e3f03)
(br 94
(k 6 10 0xab0f6b91fe5c9568916e5f893a4d560f2932253f0b27e25cc19d856e5e9fa6c1853f3b7f972f71364fd5624e892644c912c14fc044b84ca5c937f9560897fa469f0ce97131559fe5ca4cf2b1)
(br 86
(k 7 9 0x4c53f0b132618c74fbdc988fa4d8c73fd2eb1081b0dee53894ae526910fe47d4e29d8629d3e21634ca4b949b04324ff2ad262ae1618649bfdee1364bbdc7f29c2492f6496e93948b716e9526c4a4ff3fa4c498e655a5d626d)
(k 7 11 0x2031d23e8191f173013e885a3eab96a4442c9dc063a16f2996b044756e5889fac4e62dc51d1f4bac63612eb17f8b1404ff29aa38b19fc7d566d23e8191f2acc727e839038fca65a2fc8fa5d038690b2dc43616434ff7bafc47d4e27eff7bb0c8f88fa5e3628c4bd3f94a3e9786824ce288a5dfeb13684f9274b49d032326397286bdc7fa1a5cc7c95a0e4b63e4fc539274b86ca582a5))))
(br 150
(br 90
(k 7 10 0x8698e55b145bd0b47d3e3dcc52c58e3150b11a58c7d574911a11f34b15561c4831fd4a2544d90341a95632921a6387d80840cf69b0d2ab62a1607b55a5452a6d62c914a28e3626ce628c85a951e4fd1f10147e7e95c9d5689)
(br 96
(k 6 10 0xb723e62a8cf911262a031b08b809264a98a2556e5690712b1f20610f3f25d03498ff0d52ca441d4a2547f2b61680843652a504f51a658ac7)
(br 72
(k 7 13 0xad14123556186a52f4b712b2f93eab44c7c4987caf53e25244adc4f91ec313e81afc5fb1d4a31c94add5a1124fc7d570b17a17ea520ead94842d7ea52f494ab61a2944c90794ab58ef711a47cc7558995b83e61a8da7c9f869a49f2ab5ec045661a8d94642d0d31c2068f27e3663d2481ca54a28c63a6423e3663d246190352ca55ac5)
(k 7 9 0x2f4b714a4fc2c5bc04406d25a5322ae4914b4fa48a325d92b11f223d122256e106895f95a1ee80be44454a294b6890a5449f27f5e827e6252be5630d09a568a8a9464ab5ee8089d96992aa29920298aa2c912652be562c7))))
(br 96
(br 129
(k 6 10 0x4fc23ab95b67f2b09b21a9352b142967e8c84da76a59882354abf95bdc24c4c54b4f5fc2c16f294a885a4d731f18e0e649c2c9ed449ea6251e526d2d63ea7)
(k 7 11 0x5196b0123ea714a568ad4891f294ad5196ab912b538a527d8a8084750b529bc4c6169f49b1c21b3b94a462e63e435292e65629c3da7c53a473b2562e4ad8ca4cbda585ad7451ae64e48c85a4c86cec8caf49dab71fa8bdc27e16215110c3369322653f1f5388f9eca726c7f14e9923e88a7d8a4f4266ba4fcec5b91d4fcfe031b))
(br 129
(k 6 9 0x2c424a8fa527b4dcfc47843ac53653d1f53c8c9e858cf6324f50b47e922dc8f26c8fa9c9da7ebf94a941ed362fc11b2952a6dee12952a354e1fe9b256a713d52afd622dc9ea9294a961769)
(br 147
(k 6 10 0x172a79ea1680a145691a4793f1110155af49d855cfe3e112ab5ed4453a3229c47c0447d573f368b12228fa9d4b5d)
(k 7 11 0x111202bd0b142d7a730a54f93d588a527e164fe028514a398a54f87b1fc8f27c27e3e739f84faf69611252c7d3514a91d245887b27e033f42d44ad94e31c80842a8c9b58cfcda31c559926289b58cfc80923445621a58a9f3d88ca7c8f90aa713e4d9193250ab152d749d847af696294918ff8ca7c9490a4052b9192388a3f3fae823e4abd24a1ec4dbfe468508151936294ff4fc7ea2f7)))))))
(br 134
(br 90
(br 129
(k 7 12 0x23512a929cac89f97f011823dbdd36bd1235387b4db242fca7948a72425fa6e3e07faca9e870d62bb3741afe1609ba969fda52d94a347b11e5fc2deea514a0fe1fd0b41a956e0d6a5539234fc46d3b3f9ed36b1)
(br 94
(k 6 10 0x22444a744f93a7921620238a248f55892c7c9fc05366b0a5858898093abf1561ed3648d3eb114a464c11ed3e21536f7)
(br 136
(k 7 10 0x1ac3167e9da8c9cac4bf2ba2c4a527d1f202629633f9cd64234a59eab25f85593e4fe767d0499ea94ad95b9fd65632d1565ba1647d4e42c3e94a8727e09f5b3d8a952a6c9c9528958c849b84dac49f29aa599852a6c3d9594d9594fd6e7e574295532115d52cb676f7)
(br 143
(k 7 11 0xb1139214d6a511b1ed0218c4295f476727b5288d9ac2e6727b64a8c1ec309529c9bd4a0b13fa94571bc9f9ed929b14e2b66b51adc1ed6217d464fe42ab15958a462351d6083095242c645188558ce54a9f)
(k 7 11 0x1093dc84a828d1eea52320c54f94e51a7b598da12b104fa7eb1a883895b4947199ac420d4b0b9092919252c85ee2942953eb13dd0b3b20216e89112a9a088ba7eb79483d93397ca42fe524e5251a485acc2caca52f752851b150142c85cbcf714151a167b9a5921921c6b33f0be4fc8c0ff2938a4a20e72a5125529a428c9f9196e52a15632d)))))
(br 98
(br 132
(k 6 9 0x246b12661b4859788ecdc4f97f2b262608857ccbeae93046ab592495632d12358c0c4d87b4dd5a14b479e5561fc9113744a462af377ca153ebd)
(br 150
(k 7 11 0x7bab4519ee5faa46095a55a344e54656883a8c6d54b24ac84c5233493144afd3e4c53a3dc8c912bf48af41a6b2273310d289089acc8d3e2733109f2ae5f44d6526246852b24d897a8d0e499b498a2552b1252418e2929354a4308e251d6672464439ee51ce45fc0d224e428e96979035fca58211f2517e4451e1a5468313e3dd1e27711439c552a5)
(k 7 10 0x15917e812f4a514b031626491f46d4a1d4216467f926b10e211f378ca96a2a911a888f9445ee2a447e3254bdc7b84de52835fc0d4ac125e564a58f95b566221629f2957a17a9123ea513a2457a3e4bd13b51ac50b590c18fc045899252aa5ee09d2a5eea52c60739)))
(br 82
(br 144
(br 84
(k 6 10 0x831fe978adcb67e6b092ac45fca65a88ccc27e5f0b2764dc45cfd3b8889b22c8334bdc3e89f1bd131f1fe4b8b9276c13793e93)
(k 7 11 0x49a444f8de5ea740d3293f91921cda4bca6ab2aec7c9caf53a4f1598c9724f53b6492d2f456a4a93a5959444bd027e3f594753a939c9842232d5894e2228ecdcff17264ccc5c8c11b65e7f87b5fca5264cc88d6c60a5a5ecac32a5a2b47b64cedee12624cda4e9f42c6524ad3b564d2649fc9dab63886d5c9ee3e971ee1ee85b057e4dc7b9633b7f9595363f03))
(br 150
(br 123
(k 6 10 0xad0894f9193e6664e5593e4fe4891912ef94eaf415a8b48894d2d5153c9222c3793ef949456e7e4ce965f4eb0c42a6e445062a4f992afc9c922564f927711428929ad52c7)
(br 88
(k 6 9 0x44463913594e45b97e4cd3e63c644f8fe2484fc2d8ef908fce5256489c97d3b496b20be24a0c719489724a20e725b106857ca74999264b8972dcd61ad2518e714392f2fd0b25288ccd06a9)
(k 7 10 0x2fe6a97c64c9182496963065ef927a136c130e5e5f93f4de0631c9e88397b0420d82bf49ca424a9b978c94a4929865bd65465fc7c2dcc143827506c113e5646b45b0c448d6c7979074bc549f32514b8ba5e832aa4a4f9a58488fe830d25490a6daccdd7f0b)))
(br 156
(k 7 10 0xbd97ccc51a671f09b27cfa4cd3a4cd0ab114e4a50b438324fe9d21563030c3146b90e237903444d6c7548445521728d49d74276a3246de5495582304b92571f2ae4895f63c0c27c9399af53a4ed2b4945c9f28d29a29c839ac650af7)
(k 7 10 0x17a5363f190b12fe521625fd5cc78cc0c23e16565518f90b08385afcb18189dc9431d268fca49990aa6c649fa77110e2468850859b66f4d8cd45eea91194e92f53853cf41ac839484ed07294992920c9ba4e16bf819113e405f49cdd514694b42d2b4443fe6e21c839fc0ed3291032f6964dc24cdb4b4ceba4cc42e6e95d3529a8c65eec1))))
(br 94
(br 66
(k 7 10 0x216226669f2748593655d334e9ac4e9e44cd7210144a7c9d9689f84afc267094984c498be6ae3e6672d1233e667094f92d42434a127f0f99694d84ccd2eb113a56891173334b9360893066abad5c7c90920a448c9f22444b9f27d9c90184ccd3ef7)
(k 7 10 0x2c4448ea92a7c0be7556a5c4b84d9fc97495624bd2515b357bc2499a5e40c979086b2fcf79a890a5b0b17f0115af792a4413ef79ab04486b24863a1658c9925cc84ea2732f25abf0c18ca72f79a81ad317ccb44cd622e5ef391593c9925cc864a9d))
(br 78
(br 100
(k 6 8 0x1254e41ee4a15a752cb254984b9d44995d3dc963f2102c4f7259c8f73fca6c7e4303137568ad2aca32c64b2d)
(k 7 10 0x1ee8d3e44b5f2bf07baa47ba066a8e9f2c1049546f996aac9a9ee90854cd49a90af99693f27f292040d6ff5ca3606c327e9189ccecee499210b990c7c5cc0cea4e4aca471f1f2accb44dc0c83a3a9892140d7293928549f4596a29c953312a2272c73c9535925a3ebe48da662b2a324c499fe979cae50ab1))
(k 6 11 0x13f21109358369727524ac9908b912f84b2546932a242a228fa0660a12444c90c94b9d642a7084cd5821d53514d998c12a67f116184bc8484cd592f70930ea9790896c96122a2a3464a6c250ab1))))))
(br 132
(br 98
(br 158
(k 6 10 0x135257292571125210ab17f8c914281ca52a4441cd4288b254f3122226f118db04538a15f8bd55d114f83fac65208b1e46d5090aa70da174f24faf51e254479e493a8d56f9)
(br 142
(k 6 9 0x12a46d5c559474b12d18f254deb67b15b9c896aae97071461fd622ac575265ea67373c851a663fa84aaf908d5f94631c958a19b9cd2ac1)
(br 150
(k 6 9 0xa33dc30e6ebf18e558bf88a528d2522b4a347836a5556c9246978bf9b956bd262949560a3a549336897a8e6d46c941fe0e4487f36a858eb1)
(k 7 13 0x156f90639fe933c87f50ac47fa524de222367f98eb12acf61ff4940d119187f98eb12ae0e4a48f0bf58b1c88aadf28d16252d925243dd1e22ad08f5683fcf28f1031cd1ebf509374bc3d90b233e53648cf94f852cda08da5a3e667955af42ad9217f112445194e852d47f95d9ba36c14689348d073055a20e7f1ee5f87b4f95a9113126f234fa157b35))))
(br 94
(br 123
(k 6 8 0x895acdc4ad364b88925c32b053e12f1909f4dc8dff351235095a5a89f26c4fc8c5895d4fbe66e7f97325)
(k 7 9 0x9b9fc1ed5a4aa3c4993726f253fafc3a91249c449f34f9eaac889374989bc95f223626b3739a55820aba166e8dcd5129f1362253e26cab3587fad44b9225aaac448ff46d8226a494ba7d2a26c215129f5fc041fd2a26c9f5a8b52ae5a11a4d926ff16a4d88549afc9b9fe7f042cddf216b373da7e4ab1))
(k 7 11 0x2544b83ac6582a71830b2468392e1fc974aac41fd621271d1871112624d073fac4da42c61bdc6390331cfe4fac4f72512f46d035888d27d2f404f710a8187fc0d1ab19186395640d1ab18383aa7c4fb050109f60a9c88a06918952860eb18e894adcab16e8d0fec9088afcb74489b2dc4de06bf94956254ab27ca163ac65ab5)))
(br 124
(br 98
(k 6 10 0x589471145d25162c707928e3a4f60624e95a7a4ccc792c2c92c5c7d853cf6071d9ca74276329388893a9f1034ea967a27cc713ea317e63c0e3ac1)
(k 7 12 0x63c9c5fc0c8ca06a7119359624650718333968abafc29d829ccf6069d052ccd3a2027ba4485a067b89f99a764a41c8ec0452c649993352861bdc95216bf1ad232509f1fd2a5f8bf8089f465117b89713185a229f5891922e9517e465eea515b8590bb4a67254ecdc13338a752a58aae5abd))
(br 98
(k 7 11 0x8d8b136cfcae97a47d112f5ee1ee58a6e07230bd9cc1c8390b6091f0b52a6ba9cc8c4ec1c4688d4fb05ef35091a65465f952445035a893a8c0e2a393a7d831d13264864a233f5885ea7c918d22a63aab15255a1c468931529f8e992a30be48d3eb1a588ea7c8d2364e92348af4428a98386947582990c74286d54ac57e2f4c90f7371234c8c364a7458b1def2d)
(br 94
(k 7 12 0x304b516a60a544e9196089f5abdc91a0e1124abfd8242cc3232448654ca7d3a26cab27d6b21172254f7488bf02fac49f91a0f394e88fa7e83a742ad726d9085893f590f683a456b251725f96a2558209d5c832a7533552d6431d0895a8c10f68ead4a5a425f93b7ba7c4289f5aac66e2d45a92eb10894a97e58a7e362324d532551ee449329117e8cc74c94e8489132104fa246948a544e89f5aac5572d)
(k 7 10 0x13f11026cf7034eb24819299f9039e848d37034eac4244b98f8b98881ad4e325372341e068d07d4f844d0529113114689d31c4d9476d1362233f559f59226c9f274c71234d91a44db44f89f9d96e7d58cb493a5a2a67e4452d0ab28c9b5892d4853f230969cd3ec12d85b94e2373f4dac6071d))))))))
(br 123
(br 130
(br 90
(br 92
(k 6 9 0x8ca148c9a459c2c8c9271168fc665e2cc8b468428bf81a0c8b85a94a5a1610a87598464d246a5d16cf29249e422324fe4e6b8f89711ba0c9e229f)
(br 99
(k 6 8 0x1ec9522281a9c41e76424a6a9cf6b11034787b42c40e528d59846a1516a52920d33b524c28888545883cec8cd2d069f)
(br 71
(k 7 11 0x52a7c9da7e9593e6114a64a1a33e569708cc8c4fc6eba2872d46d094b89f93c445893e2b52ea10c616d3e5189f458a54d867a7c41ac4ff84a1427c9e445194b89745844a1445a5d36bd1363d91220c44a46630fa849ed6211a58a17290f68596242cb1b4c654a2c47b42d9f03)
(br 64
(br 132
(k 4 6 0x13d27a40e9a2067b22dff19059a9d7a2c60725)
(k 7 12 0x1290bf9284bc6d278894927b190a5538a5599472512946a8285c360614e8b11249d4e4bacd7b692928c91641881a0d7e40c50d5995a067b14a8b538bd10b67a845e91a9703dcf63294a95664d42fc50b3e37192832751862d6491a168dd243e90d1f4aa1851a62c653f5d0b3519494f8519ac5193e4b9ec3e95a9e92986cecd24f542524a48c936cf4ad1378cc350a09753a2c538a74291b4bacd7b51))
(br 127
(k 7 11 0x5b13e9da0c184b114220d2ecf27e3229d295a5514251a27d8a7b2221a59e0691e6baa8a12a733d1a8b05eda45897b514b8a6d5c1ee4b69818791d4528a1c653e610ceb1aea6c5e90e4f93b4182254ab319e97212186324258a9f3d89f0d2cf458449ecae8858ccbcbd119aea7ca0aa210f29aeac53649)
(k 7 12 0x2948b2066496252a8c294de9b2326483da5f195283da6d621163dc659e970295232c7113ed743eb16322bb630aec66476da4a7c21687106bf528c92c43da948ca1d462c41ed06a5096aa33716c8352a1c8197a6f4d8c933c5e9629b0bf3da5e6499e5ec652e15152d4a88c653f0d))))))
(br 96
(br 94
(k 7 12 0x49966465368107f5385b42d2b1fc914f9190cf8cd45094d9cc3d867a6ce721025ea31fac95129e3226e9dc86031b12b2573d4d6d21271906f25d231fa889ba764ed275190c349d93b06f4ca6c2966b26e5f19a881ad2eb312e9b1361fd668d212449329f29650d368db0e6aff)
(br 70
(br 99
(k 5 9 0x107294645b5099a851db6824669a5119c5190640d4a4fafc42e524a5099590b4ae3293)
(k 7 13 0x4989384ab44da8c91a3e7c90b8c851be519ae9034d55d2074d8499457632575f284a04619662073b5184da94b3276a3408ad28ce729222948a32fe3280c6c4988f927515995d207512ba4dea3193e54a2a31f2a2aeced1b2362fa770351c3430c9326c1265fae86b26ea319529095686b1b47f12e4f96d66ff1114f96655d5f498a527d0616647d3e6b05b4fa4d22b9))
(br 86
(k 6 8 0x25c3fa8c4ba6c3f8e25187ca1536cf23e4289bd64fe0b6854d98a9f2b27fa2226d42216871fc9b37b0c9b8ff1cc85ae4de1fc86a52712e52e93)
(k 7 11 0xa32e42454e2051b5190b5ccf4262c35389949d466d14e4354614281a8d9e1468dcf4449230d4fb1463842bfc42b1e32106855c83d867c0e17191379087b4bd0b13693c7e52286a720c4d8c749947378cd74da1ec1ed0b4c90b4181366e9b29c2530b81a0cda810b649d46b99e8c326c26cda42a4c24e324da5c42d262366b4acf627c7b3e5014dafc217219d8246530b81a0e1aa5))))
(br 99
(br 132
(k 5 8 0xc30b136c2c147251f43dcb562c526e919474de160f6b10e2b395a343165a4dede4ae06ad)
(k 7 10 0xc52528d1cc294d60f69962c0c40c4f8fe58c2d5a0fe49acc91a22498b323c9398ac51a1ec48e62b1629e43255a545015290b2cd26325493e44ca3751404fe3e49194932637511f264c2d62852161862fe17035289942c7f0992948e3fa455a46c5691b56d324c50164cd45893e51d4a95c642d8ad172a5378935fc2d0b21))
(k 7 10 0x79889f2654a45892362a3c9d8859a8bf4d87126d5a1675b4ed1a1cd0362c34619625696d4684faccbf4c8528a546d452736839a4e81a458b1b17e232972fc418b14b91b4ed7f0d2065f919589954a33c9f0f2c32768d87f21c734dac48d93746cfec9569195cc8462881c96525c89f40c8b18a6192d4450358a6e6f09))))
(br 134
(br 90
(br 94
(k 6 10 0x23230cd6969f2bea71099a896c251a8ca5ca588d4b8a511a9753a2c3d88b1ed3a2975f5382da368506b9ad2d3e13f352341d66e53c652eb31212420df03b4d0480cb5124952d8487129e329b)
(br 100
(k 7 12 0x97484599462b4714b82448d2f916b328ca0a5cd32d05b25d665353f2cd471f03dcfd4646447c2eba28c8723c9da168322d5250459c6ca0cec8b11e7b4bc442350b5988d4588d22d5a14d52acca6a82a725cf64a49bd3496cec4ecfe2fd054703)
(br 88
(k 7 10 0x3144b94aa918a1848da596c5297e678cf818a54453f0b2a22a32927f599693f40e82314b6232972325b8da8ca08a08a596c2cc5ac91f4b45fc2e524b61253495c7c29e57034b496c46327b23e4fc972965a2833f26ea394b4d8181e6b2349ec8925aa525a8ca5e229b)
(k 7 10 0x25cc123e42a0442a3eff10942a3e25b1925b0946cd48588598b59348975490b5c9374ce331125a4b446c0e5242c5192e7b25a8ca7e22cf2424850a26c7b8f82febb0b8193520654c2e220bf81ca6960acc2d1242d53112172996851936534f71f042ebb37a6c0c5453d1d69a9aa149b8a7d766696c4632a5))))
(br 100
(k 7 12 0x1218c8cf85a744992e679194a53114e9bc855aa912254844caaad12d56c2453ce44b99ea94ecd41273917e4785fc0d8f2d4889ccd49088b535359cc64a388f2fd4b20c81a665a30c939cc2d3a0feb3236a311e95a1693075599866b103a58bf9d8bf23e1683226809068b54a9456a3e8197e2f5035384450643b0c67a2d5211fac91b4ec8b54ce5091223d83dcfd032f8631dd039d87f23ccf45cb546c5)
(br 95
(br 98
(k 6 8 0x10a7b424a50d656441a654a9d1194d906c113e4289d7c9414d51146888cb5034c92d25b0352a8c264a55187f12d6794b250a596a83014d89b16252cec998a596c2d06a9)
(br 82
(k 7 11 0xf96088308325cdd526511140d8229a94b0c1366f9b9070b445536911110b515492910b52e527cda4499061ec8326e6f5160a342e499a0d52256931ec95a665c9ac7caa29b1038590b99a0d82085b2d1c95d3643191195650a206912321fd0baca158e4d4a5c2c2c632aca1424c586768385a65252568590b92be53a20c889244d9073b06d06d9da0eb288c95532d)
(k 6 9 0x1272129a17224e16992c6ca850d6212b13e5361327ccb61623441936b11069954c947c8f984899132f996cd42163251d218585f24b099a87cc9536bd)))
(br 140
(br 65
(k 7 9 0xb124c4853216d0b58897a1658cb5f2851666092609927e96b396cd430c60a6e661872d08545aa44fa06c1a589ccb490a1467c0c2153e81b043791e4faa616a509b998b126e9f4b503a58c108f52aa616c5)
(br 75
(k 6 8 0x818b649a74bd1621f3334e9335ea145989d60853ccc915ecd410a99a6d864cd215e8a923695c85721245f3e48da574d1274b29a47e527cd4582a5)
(k 7 11 0x7c99e52cdc599266d0b9498b396a445897a14a71598a55c96c618a71fe8b59aa44dd3627c9b398930e29b1269f0beb32e4b6c1162609664d427cb6a53894e46c67a6c4252d9a82f9849d52ace6ea312db28ad2a4a72ce6a2b4a76290324d5d20688ce46094d5496542d443d9663e4e2162852fcb54ac7)))
(k 5 6 0x46ac4bd1662655a5ecd4a8906125365e8a90f94da7586a5)))))
(br 146
(br 90
(k 7 9 0x1290f711234468a9564b988a7cb689dacac48884a4f73d566062a65aa513e29d1613ea513e91598b30de47c0d36bd1371532388852e072911622d3e3da17116790b28c3fd0a28e067b26d6229c8b14e4f9fe4eacc81a6d7b09)
(br 132
(k 7 11 0x2cca325ac70a91021fd629d5992d1464455337618b316c8b63a846393717ea911ac788863a849b98e4eafdf21034da8c22296a34f6c758b145985b52c4dccd9e19e37a6e46116a72cc19c6f45b0c37a3233c2e8def99ba469b5086b12b3fa16932cc9181cd039ba466d7c99e59a6d7ebd)
(k 6 12 0xa94b49d2469b89c859a46325caf53a54a346393a25acf09d31e5aa5549210b34dc64b95eafc4665a23410a8d58cb58e42c5097b2320e8c8cf8589b08b26e32858bf35986910fea55ecb53af9)))
(br 150
(br 90
(k 7 11 0x9f09b4793abd21625cf6c90f64dac43d93e1ec9b5e85d44562a11374f8a6a74c74689d31d9223c89a757a8b10a0f7295282dcec2145b9da8c40c859194a7b11b126069b5888f27e4591b2829d81a8c2a4aeb31663d916c764822e128ca3c326c29d2928c8b364c6d7a31c5e9621195192e7b678a326c7b22d1e2a53e7d0f64f9161ec5f22d1e63a962301)
(k 7 11 0x41d0b14b191365f9923e4c94a939464c99a87ca6c7cafcc952c0412e8b44d379a89a9fd0b26d2b09085295922228d23699324a55f833d3226d6223d4abf11e8db255217e992f45fa9451b253a1325887b52afd8e284b1324444c99ba8c0dea15e8a322d929d0a158b1e12c5))
(br 154
(br 94
(k 7 9 0x12f1917e8c993210ca4689f1373fe96978cb044652e4f9194d89d3fd663251945ad493a2616653cbd0b0f645c4e320b54da572314b6094b4b8a1aae9b91a57197f82352248eaf4d0ea4ac7b26d2e1ec4b96c7350b042d8974d89752cf622693d345391267a151145ad66f09)
(k 6 10 0x9d2321475d274c75088fd744f94ac72757ec11522fc7fa35824653b1931f4e91133cc95ac0413a51cdcc750a2209f60891d5d0a2d6233709b6096aff31d1a18651a151107b50a759309))
(k 5 8 0x4f8a32d8f640d37378cb045fa322fdf28882fd425ea749ba8d9309))))))
(br 99
(br 132
(br 98
(br 88
(k 7 10 0x12d1f244bec3c8b516f96afd2a1e4b52548d5392d185114f9ec829110f72d469421129f7da8c1432315b114f8234a136d74929252ea22732a57e4752523a92c4439a85feab24a4661a8e91d1ee0a157071ee5a54937206bf4345fcb4938e67c888cad279fc14da93)
(k 7 11 0x22450b045a9422d52a51839a357f1d0b52b4f6284f524e9fcb583051ea2b542f92465a83291aa37d8a91cd7e0f6fb2fe17112220a12e9471d0ad4fc444dd3a24a8756be6b22229f89854c44389422864a88a34b7891a36baf95f830cfc5f9fe9f9b4938a12b66e284939fbe60aab))
(br 122
(br 88
(k 7 9 0x4b440cf61765a1c54d86ad43e4e249cb52a69a7d05f9f7294b4e242d475653792a744b5f20bf4eca52d3892d26e96aa4b5a682ae16f92cc819ee4a4c494d54a3a174924e3ee663ecbf859525ad36228d)
(k 6 9 0x9789746b2412ebf468ab7ca7459846cad5255882a354e25a7db0d3b2917e17eab9485594e49552952d5930116a13f3713efb3252a16a8f24e9f8293716b05166c997846a4c25b4351d377ca757f0b))
(br 130
(k 7 11 0x25481ab48d0ff46a4c25e89a6e93468fb9381b69a96ad43ea5aad0611cd424ae062fe222562ae4f2596849d03259b49298492a567349a368eb129a53549978ada7cb10c14f8c23e4c139a846089f46a4c3d96649c0e6e11ead0e67d97eb12ae8f0b)
(k 7 11 0x564c954c947ccd43fa32495291625597e4bccd1a193251d5529305fc95624cc754959303156949034b592193035387da5427d423e4b36493755c961623cab25a8d28450a2296a5c5592d4b91a9543491a5a42c3dcb5036483facd4211a93a171113f2d55c9562ad10b889115581ecb392c0c254ab25c7b8090b40d3b2d6487b234a110b3dc0c48e065350b88c750d0ab216a39ee4a50cb562b5))))
(br 129
(br 130
(k 6 9 0x7fad461b04256a523582931275a88c906b52927c92b93cb68e0ad3c88d9fd0b2da8ac43d94a123a39ed621ed6a14e9906f9da6e29e569360b141672d9b8a507b3cac452ad51e06f60a4d7f0b)
(br 122
(k 7 11 0x54d1ca50869ac259febeb12164854a484428f916c949f24b42d1f2d58a843d9070a3cb51e7f9ed62b502353a93948a9808969ac96982936289385896893999ac5463a2ce5a90ced1b25a59c2d62bf1254348b91ba397f2d58858bfcbf9492d808b32fe16c9)
(br 134
(k 7 14 0x1926b0992948d3249617ea51528cb24d69d0c94e8c90ffa5a354a5a8c11521079d9ad2b46a757f290bf5285fc6d53011259681728d91d448c8b92a424cbf3fe7719b2a141667f2a57f254e805b47d46329d2532d12daf9fe970ff54b24a8afd4a4b47123c23e327b5aac42cd9223d6a21c2cd314e982935fc2c518545071911f2d2d56228c528b12965a60a4d7ec5)
(k 6 9 0x10b14a2fc2fd4b194ec74608c15fb142457e14a9d5a81b56252afc123479ed621627b52ad65a25c1aca7cb54abf07b52ad63b01))))
(br 144
(br 122
(k 7 11 0x7fb045d30c7faac930b560c4422471156a94ea944e89d618a91275aa9c3ecf66195238a754b290ab8e8bf13a2263ab525254cb54a2953549e0b0109d4b60e88911222fb044a14fa25d294ed44fe47494a764e1c4ab27655ad452a227fafc888857fbed52b1)
(br 130
(k 7 10 0x24ea529c3e95a10ab58c8ad4a64eb11274983f982979692a2367f5a9351fc529263f85f589f50d04fc6cff2d42c04a3a0e0a16088b528c149c9d3e0c24350a2956b475f9073044594b21a6f2fd22a524e30ab44f96645ad41ec8b24c8e24c49ac4c1294b6116599d45ca4ca7378b12cc935fa165f0b)
(k 7 14 0xa917e9312e54cb4214b110ac996ad40935f9f69d588b15a9594a44a65abf11234ad54a0599567724d321668524d2d5887724d929d1924448558ad44983fd5664a4e523ecbf324b5097cee664cebea8cb5624b602a554849a74c91474289d17e85528855aac63215649afc49b2464ab40a937cbd924cc2b32d42cbc488c25490b475fa94528c910aa59d842a965a88ad6170d)))
(br 122
(k 7 11 0x4dc8ea6a9d15224f055a861bed3b2917e4b60a27cab3264e0eaab1565a91d5fa9496b25530113e1829f8282926b52ad5050a54590d2635d5382145d469bd66c99789f12f3d992b313a54aad7f0b20a1827b5f8a318305152214f6bf4f8ff2fd56c518a2ce4e4b851e0b4921759216c94295925b294e84debb0b10a5252f511124baad6a1f6a32ac5f83fb24bf96acd52b1)
(br 130
(k 7 10 0x127528a53fc048590b468a4d448693f0b42ac4488a327cab918bf52b145762210b512ad6249d112a2a4a5a85808850858c82fcf685a4a94214de5face160693da7c4faad8ab5142466164b60211aa31293fa2c4587b51a6428516285328ca7d8ac1)
(br 134
(k 7 11 0x2d4c54d43157e9906b5a97ea52a25aac4264a53257e233475456208553c6456562b5119529513dafd8a2c42956a64cbc1ac7b59afe173b1415f941978325132f15952afe16152c98084e8c946953252b2850f6b509da4aa942eb2a5588ab2329ccd4519565f8ab2fe6a9915b28f23acac42feb2a562cb4548b199a020f6a3afe162fc4696a55ce42957e55aa58b11)
(k 5 8 0x5a849ebab588c74a7a5e5faba2c458a5e3db245f96297a956a17e992c42fe46ab2958b2d)))))))
(br 129
(br 90
(br 130
(br 103
(k 7 13 0x13d475214a48497294c9494c64929ec949094a64a2364e8b0fe212183437fa5cf623a46a94a129c4669246a5d172b11fa482de4b299f8b1a3814f51d67698c88b2c72594947536128d2da848f6b108facc767b1b053973099e91ba4a530b)
(br 133
(k 6 8 0x3f91e9b2fc4191f39adc44906538a7c348f4d92d46c835fa941cd6e5fb04324de5f8a53244a6d284a04feb3)
(br 88
(k 7 10 0x46c8dcfca4cb417f1b8cda416f4d8d87b7fc2449d1e5f8aeaae9b14e7b7f851969425362129b3d9fc51871494c54d9ae7f2912946c96a4294c34fe26c539434b9edfe5a49192d8dd24918f5b4ca48d8f2b4c644b646a6c251f4711b5185fc6c46e9294cb4a6c85371f)
(k 6 11 0x28c24a6c1cd36b71197f92307b528ff5bda6366088123cff2de122948f119a5a86ff9489b11aa0c6c26d6ec18fa9c448a76090913723136892128fb051a28c534fe2527f47d461174d539ed92c5))))
(br 122
(br 88
(k 7 12 0x92a94a70e29733c67adc33c979685bb3e433b05fcb54a67c2ca5a5a0fec5539ec278fe1fe7e21223e5b4d4488f0ae479cc9e87122666a398a29d475b93e462024b6928f08f9692d4e93c9693a7f5288f0ff47cf64923a90a124cd4747e5a714ba6c9986b949094b435c8c52cd7072be9712d94a951e52c4a65a90ced1b3f89b46e3e13a94d2c9092996ced9ea3)
(br 100
(k 6 7 0x19e3da9c4254e236022dd9e870894d87b5399e95046ca58a234a0cb60246ca0cb63e276a5ca59ea3)
(br 94
(k 6 9 0x29c9d2244f52b0119e3c87fa6cb71414d9c5132123a86a36858ff1ae421eccf216566367fa252a42ca73cce44693d5393d2fe02678a6cde1709)
(k 7 10 0x28c28d123054e23e80a8d031d0894d91f404368be44ca5468d216254a32fd4b46896ca42dcff9ca363acf10b8d8acc2c51c767233c9d0ff67c764242c4b6371d8085d2fc4b59ea314b438a95f8b6cb5468d0a32fd4b96c7496887a19ec0d72d43847cd72d5fc2e52a5))))
(br 134
(br 88
(k 7 11 0x4b29c4f54ab710a538a512d5296d6e4652f3b19f0b0971e509539ec20e1ae468f12535cfe962bf2d0f241ca596a3c4cd014a5062a4c535cfc1e52191a3256488ab34f96b3e7647c2bc8c6296f3f23251d3d91b3e36a328e9688f9599b9eca394a64a749bc6c9ba66a3c269a5749996ebf3fc3ca5b1f9183dd055906329083a091b9bce509129b6911506beaccb67e9b)
(br 133
(k 6 8 0x29c26cf2b716ec123e29cd62b34f29a1eeb31f43a9413cc9378790de43a94a5b24feb327a4f69ecf0fe2b2a50a560d3d06304bd15996a9536bf)
(br 103
(k 5 7 0x90a2c8da5656676629ec4ed924249ca7b19a689da8c95afe528d2569d9219189ccee331d)
(k 7 12 0x29cbf252af8a78c9ec4ea324062221ca32fe528d11f518c15fc748081ecf253d1f35cf54e29c7fa3f214d8226029b5faf4116a726d0e56843a9c47e429b314f618a94a028fa3494a028fd0546c914a5387fa9d1608e91a898098a47d4e7914e8710144846cc1a6a358abf4d846a3a8fa248fa9c5b5092971d46b1546b7))))
(br 128
(br 142
(k 7 10 0xa312d52d464dcfc4b42bc6d1f230bf908a31ec9d1965aa520e27707304aea833f9493f8dadca5896ced4b9482da3490a957212d51d3c388314b7a4a8cb659cfe36cf0be478de5f8a1a9709b08b742636bd)
(br 150
(k 7 11 0x2965f94628cbf5ba8288a34a08f61364b93a7b908a333e96c9097091a3e7a9b35889325094a888c65095faf44e8a33d86b21cbf85a941954a4ec7b4b87f27e52a468f4d8cf2832520e52897296a54788dd3d9f3b518a311252a6d6eb1)
(k 7 12 0x9b58888b3c28c9b9f89567ac422c4deb31b859021ed72a59e83fa7e7b07f51847c8d36b116285a953a297295043d8912e4f21fccf458a0db67e4fcc9506376913f94a2264d744fe53094684d9ac952c44e8cf136bf8dc644e92ac909b91c257b25)))
(k 7 11 0x33cb1094a345b946c962a1627529678535119ba52a12dd632d0bf859195390742ca75b91941d623fd070973d85c8e22ed2d172b67c7448c7b4d8a3648b32532353894c8d070f6c9628a597e64ace1628c7fa528da6c1fe6e9f9ec3fd3652e532341d624fc58a7a9497f2b46c2fe9f0b2ca2369a58a162e428d1a3a9628f2b237a763a94d2d9f25)))))
(br 96
(br 130
(br 103
(k 6 9 0x4bc6cff07120e3212a8b2168394a941c52ead046cc53d2da4224c49a869756ae4a3a864f4c520d2212b7cca494d0c8588386837c2e373d36a9c868952351d0f646b1636a3)
(br 98
(k 6 11 0x9ea9c1ec939ba8c8f836c34de1bc9b91a677f86942cf92454e2044de168324d7e17d1f236bf51a94499f28589b11a50a4cb613652ca5191ff0911f94be45fc2cda0be9317f0b4888dc7d46b7)
(k 7 11 0x2dd2b43446846ade7ebf23a4754a568911666d46bfc235665188d26ebd2553628c398ce9b5b82dd732b0ff4aa6e9b49c7c8686d8d8379b5fe0db5d4847b07b30e325bc6ca88de4ba6e3ea70a56196621a33899399b54e16e5b0994889b1363d8e6a724cdb3712a24e6e0e66d4854e6f8f89ba0c52a4d7f0b)))
(br 122
(k 6 10 0x17b2124c6b4fc4da1a8da6f1f3fccf1f25ea367f890a9490af485a3ef99ba84858ff46d0d21a96c2d4a14b4909d52aa44d89b9990190946998e91d4b48f92d85cddf2bf)
(br 134
(k 7 12 0x2f485a94c513a28d8a52b3c6196e5298a274cf3145b841b3e32a59e84659ea519ec551a344697a0f229c9b90af50a26c67aa48f99f2d1218f92167c654a971321012222a2a6aae4f46cdd36b71124991d4c92926f1146a8d8a33c41b144da4c4189b4b8a91379dca5468d08d359360db194988cb3d574cd2141c749b93749849d4448893b4d345449113e334f41c2d4abf)
(k 7 10 0x11b2424aa74468f29097e19e80c8cbf4a85fae45197e9d11a4b94610649937575f89713b42d06bf5cc054b1d25a23e29cb7918b729e32f99e846c045091b112468cc748f8cf276329bbe5460a128e3ab708ea6ca35ba344693220c9d46d4a0e64688d8d93aa38ec044e93b51849cdc49a749d93a4ee6ea39ebe57ec5))))
(br 122
(br 100
(k 6 9 0x7f8b12fca394a3484901314b18d8c57f85f91b51a3428ea2c32c6534d2522c6372d2521c61218ac342e730d)
(k 7 11 0x51a34c304aca56e0fe4ae3e97618a523d1f58cb48f9326296e58c8c8589d2431d6190b16f0110b5bca51a274858a38ecb5324a44b69a8ec6c8e91d30e5ac50965451a2527f61a744889ba0cca96c2d4a11ab748c4a44ec94fe3fe6624a86a966f510a512effa593391c84254a521642294fe136a59984ec6b42d06a50d6970feb332cb562bf))
(br 134
(br 95
(k 7 10 0x9992e3fa3492867d9467d650ab107f92b244856641a648d93a56480a64216832193b4d0831fcca28d1b25a8885a651122226f0bacc965aa50b132499295360ae8ea64a58919fa6ec35189923296a9506c5)
(k 7 11 0x2163fd62a516e599862cca8a5aa5588cf25aa551a3430cb13a8c325ab152a5c42e6e12325ccf3ac854e47d0b33e4a0c333e427519f254e88586f25c4e9fd87211214b4fe4bac48d92d3f99ea3528294fe67a8d8ac9))
(k 7 8 0x1465fb24b1192324990dab1276a55fc0448e52216b312951b3d9217ecf19ec92c58a294b113ac925a4eafe03251865887517f2567841d7eb117ecf629214644e8b732cb499a42274519965abf096a94cf5fb16031d)))))
(br 96
(br 141
(br 130
(br 98
(k 7 11 0x8930a7c52899204691753e9b14e2024fc4f9ba356e2fc2325daea842863284ad44ccb53e7314e11a7f5b8a529ca1678426228d0baa1111849351035934ad53e8b07b5f91a4353f49c1ec8d4bef35d142734c89694222d3f889ec8d6782e9331d27e8d5b8969eb7925a8f96c9388d39c453ea3)
(br 103
(k 6 9 0x3da1b57242bd085908852f5225a9cc2d67a8691a4857a8b2525657a96c742848511a5b9cd36234404ee4aa94a129d162dc4d9a51f28461c45466d)
(br 128
(k 7 9 0x2429ea5a9f1661ad3e9713e2349f3594e8b13e2dd2a2e54a4697b1d14e28ca76189b28c3f9fe37a2d4a6d07311a97216a22f67e14e7308d48a5ca310a4b86f399feba28c8517a7309793e6b8ca5e4299)
(k 7 10 0x90a5a990ac9331f3d53e1bc9f4591f09b2fd330d3fc2c8889f5690a7a87327a8b5e8a317a8b16e2553e1fd215e9cd4225e7fa2c39916bd23ab713d39a3a9f5a89dc34f507b4cc7c4ad425e93d7a8991b63e733791d30cbd07f1ed4a5ea652ea7))))
(br 122
(k 7 12 0x7fa9c529275e93f012032d12a9189f0955297a9aa2c9989f85c244e67a27aa7908c551c466ea10d242cc5888404a7255163150151c756e29c7f216809ac80a8d4a2129d121a8893a97099ea9c4bd364bc9f9396f0113e4587fa5c2d7ab50b725e9f14a2649f88a8d8afb13a444a36290b1531d5b90b40462a1749146a9528970a962a8d32bf)
(br 134
(br 98
(k 6 8 0x9f2dc5ba22fb0889ad3eb516a2832d47c226731146a8c264a51514f91d4456e73223014d82dcd28d294504d23ba645a51216e7346c4546bf)
(k 7 11 0x235111212fd3288a14486a23ed6e29e32bd09d97a26518a72269d12d97a26cf4b8995fcd44594606b459113fc0448516cf7d91923297a26476429d0d651c0428e5e4b6264b51990b3d2e0fe80a6c3f93a1fd9ea35fa9447d024051f146b7146cf468a325c23b394493653adc235729f8881a485459acbf13a67a8d4a14b3f8b9ce54b45939425194b9ac539e57ab5))
(k 7 12 0x16e678752dccf50ad419e8b099c654e29d1367a5c4b8a73a8a5a9ccf45ad4538cf898a74aa866abd04fa848d05552a734f91abf0509748d4fbee2217e8d17e2848b46a7e6a13eb52228d0b74a97e51a863ac50a544411aa32dcbf94a22c504fa2df6294954b96abd9684ba5425cbfaa91a96a940b688a8d1a152a313e735fb14a48ac9735d88825d12849ac5ba12955ead63b01))))
(br 81
(k 7 12 0x1052d43e47cbd53b3316f2910d46c042fe523e48d868f90731a63a56e0a7c86588cdc0a29d235f30d4fb142d4284698e9f288b145a849ccb2d4687362c1493bd66e08d2de5ab50a950845a365ac515a62a2705948c51f32d3d61acf)
(br 75
(k 7 10 0x1f30d3d50523b0103fe0a95538f54eb0c97937938ff1fe27d3a959989d434379354f8b522691cd61a233357f9ac4d53e27d3a7fa5602bd05693346cd47ca161a21b6513744c9e35cd57a23a5ed2cfb0bd8c92b9aa7e7b0bd4764e46a2d6a2f486cd435c9dea44c89cd45a89ecdd7b190b53fcb9afcfc958b545c9e0acf)
(br 69
(k 7 10 0x2f5290955e82eb3d8a2425364ebd7acdc8e88ea358a4343599f355ec642dd8a7a87aa7ccf5ebec7f8ff5391d21662c453e1029f11da5a9d9e27ccf12a27cd7331f64b51db0a6f275ead4629372e59e0b54fa9c5396acf0de15b572b2a6ad53e67c2c67ca44453e67ae64f05)
(k 7 10 0x1eb37085cdd7a9516eb507a98a7fc451d4f96efb1425bafc24d2a17ab35a859c2d298287ca74b730df610b50adc254bd5096a42e0aa705aa0b379e90520cb53585acdc9bc16164744993d16a954eaf5057da7ce727)))))
(br 75
(br 103
(k 7 10 0x3d4e33f07a9c67e4fd2c8c93ea59359fbec9f84088d9acde961033f27e36a309fa58f525a9ac4c4751a44e6b5b2529abee7e4d488a7e3623b5125b191429697b350ea476a33f23a8c8bf9ac6e567b222428e21a48d358a5cbc7dccc64a229acad0e49cfb2371923293cae0a8b)
(br 88
(k 7 10 0x3ed27149478ff1b1467d89d4d84dccd27479335fd9c1574b223334791b9790d07ba3c6d335f88d9ec5eaadff2b23a9686b1fd279e86b25afb08186a8cab99a7ca58969c4a97d9290d6a8c3496a5286beca89431b5191d4b43a9131c6a27f0ea1c6a28d3d91123a969c5561498dbd50d25b390c97a9c42ab1d4b6567ac45373f)
(k 6 11 0xc9284f51564693ebd046a564a61a9ebd5924ac95bfc7f8951ad054665f1b11e97c9c7f86397ccd7aa70854753e1172d27ef5648b3916950de236634fd1e4f9ac0819ad450a24afd7b01)))
(br 81
(br 103
(k 6 11 0x10d046b261a89cfc4d66e9f9ec9992993882a366e8b1ea82a3a4941a47b82a3aa12329387b9acb4f59b8a94b46288d93bd6534b20a436ae214a950a231b)
(br 88
(k 7 11 0x123325ea296f5948f555d4b8693ca6a0e8b9fc429422366359d17435121337ac360e8f11b4290d838c53da7ca896e88862bd69616d25296b707b92c441fcf6f50929b4fea139832c6d299384dcdb2506d51e4b2d112f554882bec444fe7b24a9e8f71b0b7acc350b3f)
(k 7 9 0x929a48d88b143d51162a3c3157e4743492923711468698eb167eb70b32051d8091d2470512599855d6e0e46cf71162a7c2351e3d4fe1663d8b397bd54e1ed3a21a4f11a8f0fe2ad1f0725a2165e21a4f1fcd23ec86a7a969b51a1cc853dcfd8ac9)))
(br 69
(br 103
(k 7 10 0x27e6e4293754cac18b3d88bec3c9210814f9e50610baca1d219b92d474889029f7dccc4bee64749acbc8e9e66e2229f7d84f94e8582c6c5e8bd27529968a764a6e26ea71061766e9f82c9c11b3d27e0a27c9d968814154229c9d7a82753713d9ac6cba9f1fe0ba4f9ba9d7b4b)
(k 7 10 0x9f2746497a2f556a70d223e161a50b5b8b724ea5a9c7d92f9bc2d7a890853d4449565b93ebd808888d2ab06944adc88a7d8b3f2026288ea22c55b8c517b014fc1c7f835c050b5e87f1ea5e90b0129d92b3))
(br 141
(br 57
(k 6 11 0xb118a80a7c4797e2225bac4ab9f9b43ed235895653826e7eb15f84d8ff4d2aea7404a7c2c82a3a9a91d12b3d88b153e7b13653888a3cff1fea72fd6255858c5c58cfc8297e58cad6e890bd4453ecf)
(k 7 9 0x19e9fce4850f58b8bd9faac4699212a895e96232444af50a324b154a6c29d9217f010855fc2d7a10a7b67acc5884e4aeb1448bf4fc9f0c92c5362f5114fce44d8b14fa14f64454b21705040c154288b3c8288127696bd13629d4b46b25667f))
(k 6 10 0xfb13f5b9b45896e891114fb3c28e7fa22b144a6c1fd6e4f91225a274fe9f02050539cdd3f0b6790142d2917a9d598894fc40a7d5727)))))))))))
(br 100
(br 126
(br 124
(br 134
(br 96
(k 6 9 0x99b3c49a3e9e95a29d1347d3b3525a2172d1ee4cd4f353088991fb0cd53a23e9b8a7b79846597e3dc9f4b26689a5e7aa50489c51a14e691953a282695688ccf499d254b15)
(br 136
(k 6 10 0x1522fd1f15e69a9c14f5f8fbdd1b350a346853a5d2218e519ee7325d5a1f552751398989c92eaf34e7a27a9cd7d194b5eea513927230ccd4645c9ca95a61ef3950552c5)
(br 72
(k 6 8 0xa0cad1f282224b94ecd48f83aabcd3858b94ec9415cb957846972af5e82be82892e53b150f722ed332912a5)
(k 7 10 0x92892a56a962d2c8fa8c67c4c95a6af727a1d48fa8ca95691f297254e8d31eeaf13b32e967baa58a81057c5d2f2766625f3325e5fb1c4eb4c49502af85895a742bd3b357b93311256cbc548a92bd1a4e8af569a4978c728c4bcf2af5693b598a8a72bc44a8c0f27b8baaf40a744794623d963dc5691e2eabd0228c95bdc97abc24e570938aa58b41))))
(br 99
(k 7 11 0x57c849a94157a9327272554ada0cbc5f8895c8a4d055b153dc2952f50822e967f2755a2849d5f8af4bc34d371434b4789d57d8452d1e1ce5e57ab44e8a149afe17250a7c9676304a0a749dabe4e17a49d2c929414952634c6f53cee5e141a5cbdef19)
(br 92
(br 105
(k 6 9 0x11114b210a249a2e0a52750f51a7c548590b15e51942c5276c24fcaf29c81a7643250a8a2a29def4f9587ba3caf9993b2a32b14e7ba2e5f19)
(k 7 12 0x1dc8b50cf461c845399e29e2a6284ec94c52e91544dee2757e15a42c841425d42a2b1311744afeaa04ec849e7b97f150ba1268b7ba1410327898ab22deec58c84ea841ed3a9124b2182abc47d1744882cf445c65ee22445bdca75686111f99a2461bdd4a0ee45a2f3d22e4f6671911529e7681c94539868b8ef1f4e92f112888a89867b1f494998c30ca8b50861a16a217ca5a768f13b8fa5f5130c658aa3))
(br 155
(br 98
(k 7 11 0x1565ed0446516a123e8b92f44cf75085fd864a3dca18c9270ab32e32f7a093f2fc6595645bde22a923e22e53c7c8190b19a8884a1493a084d9571729c5595a4294a54a2d09889034cd1729c3de268ca2d0950a8c2f541212a192899a3e32d3)
(br 146
(k 5 7 0x23e85c9d330cb8fa170320633ce240c8fa07655689d29d42a314e2f616d3)
(k 7 10 0x45cd31178f86f2dd0a9d1a64866644d052fe1613d2feca1bcbf9ac4dee414bf20a5fc0c97166f714ea38fa845090990829c8b7bcd4486ca226cb1cceb55548a72744593b65206cb09ec9d4e7307b9f93d9590959bdd8247c8b42449a06a751ab4245ee678c15687bcad0319e8b4e91f08b55966f742899a7469a9c32cab9994e4bd16f75289ea06a728c4ad4e29e9d45bde0b19)))
(br 85
(k 7 10 0x4249292562c4c4cd464fda64cc99b155f17232628a124c9d1338ca7a8922682b155e15a44c54898a15064ac551c9c52457cf64e284c54fc84afe560afa0c9d2b0852947d3155f338cbdc4cc27a9ca97b8f727f2517e9ec5d5e4cc224c599c5c4e88762b0d471f)
(br 78
(k 7 10 0x3149c88f942c345e7b13040e669b2065193340da73b53c642fc9b52c59908d3102af21703a0881a6caf28cd32fd43250bf85a2e2f48298aaf12782a854e18625c95c9d0353c163e2bc4fd279a87d4260aa1127828f79aab62650429e4e29e3f3b0f753cac6294a14240b14a553cce320e6ad1f42fcfa629845795a47d0362a045197e4fd4b40eda152bf3e90b20a28e974784a864b61)
(k 6 8 0xaf85c9c829ee2fd8a2b488b155269cac7b8cf152f7938a30cb6294af799c648599e2fd8a22e9db15461d44ae0a4197ec5579a725)))))))
(br 99
(br 128
(br 151
(br 95
(k 6 9 0x42492a2e276126b28224c5293a6b8b89d1ecb305b1552635a964b4b10a42499518993dc6c27444a1497498a0a15670b)
(k 7 13 0x2f5492122a452d2e4a7714e224855185b498a0a12774b88924c8b20d5e1154e96a429245990616677359d42ea84505123054d328a12262a8b37dcc1665954b210b5599825297b17a5a3719115ad8508b95ec545094e35b0424ca72a9864353523286d24d6a5a590d524af1166f8dd3c22f49529295255246d0e17aa1112308c322e92a5116a4a9cba14a42d527735861a9546f5))
(br 133
(k 5 7 0x2cc49d2d89a3ca38a3c9e26af0a59833521292cb68e2ac9314a4c9ee6ebf)
(br 97
(k 5 6 0xf58b921939fc898f58b91593a3c2762a13a7f6087f23d4b4f)
(br 61
(k 6 9 0x44503052afe8e2166e1bc539eeaf22a8f2fe9e11e652245295942afc51bd67f1b1213c8558a77dabd4727)
(k 7 11 0x12da7c6c608a38ac9c215f622cfb2aca39388728c991428b8dcfc8b9f62f4f52954d4466e4265a3ec8da132d4d44591b53911485f73714a2acba3c8a3beca751c9eca6917e40e4a23caf28e4e1471749dea214bd2d4f52fd2e15e55a1456d159aa749388226afb18527349eabd1133dd1649d3f2bd56b54485fa142bd127aad56741)))))
(br 123
(br 134
(k 7 10 0x26e7b11156acc2cc2f4c289a0a222349d1a47d42583350599134117ac1a5853af4c254ad49c92b30d0b9484995f296084de775d9091b44c54a733788a949492f4ad3b908bd2748d0ab5e91b4ed5e49a268315)
(k 7 12 0x10b415152428490b45692ad10b94a122964212751484a7d262ab926a1f50a8a85acb5355255a4ad215cc4c89814e52af6a260942306934b9794f524a7cb45ceba216932f059a169228485186bb378d88511254ad40b9498c36542acc4996ac117e117477fa5e284c15469ea517e9794929cbe947b2942b9a7c565719))
(br 133
(br 95
(k 6 9 0x22a4c90d4bab4869f692a9452890c950d4c93a454fb143172833744aac2248d3f8972265e234850fea122250a266eb31155c8a12cca5928a144860a832f0ea92d1c60cde1a93)
(k 7 10 0x434f549486a4b2141452c1ad4a9322a8b899512e4a4ab452a2aa182a3c2ae1a51cab28ed3929277d89dc9492d1e0a0de8b11520912224b693112ab89abc4568230c8ba49174257212e60a2b41568aa9552ea84abae65652d2b0d652966ad928ad15a5aa2457acc3895b151162cca54992e44c8494a9214eb5a0b061a294a5acc970369c54a1c52e6b252a13045396616a7129d2e608a78ad05eb2f))
(br 138
(br 122
(k 7 10 0x1390a52b6a2235432915a292895aa4b412365062f59092d2e2e2827dca5259f81528d53bfe762931724ca0a9e4ea31173ed1a234a11434192afc9c88910650a9d8253d1724a8ba4c46946a7a88ad2bca321a8311a5ea4c86a9e832f)
(br 140
(br 83
(k 6 11 0x1058da3c236568dabc82822c9d34d04a091a61a851e27705182a30553da561edf72157c9c4ed2b82d3c52e361a47b23676ff1512a260a95264852b46d5e234b95e85caf48d295432f)
(k 7 10 0x8f10332a0c4590e3dab244cd2ad28241ada44cd2a11420f7253ec7fa5ec390ae45c9462ac93d6428cafaca2e824ed2b2ac4191655c4c81a1caca9e2f53b979ad6a4ac51c9c525465097f477da249da4e898710a1aeae5132bd1644c142bf95d3d272ba52d3b90cbe4a93))
(br 134
(k 6 8 0x9792f34855a2446d12b515e45d2f34ab45e92681a76b3410fe10e45ab4ea20cbf2065053b34ab43d8d2b94e93b2069da274114a43bed1321)
(k 7 11 0x13905d3488761db461a83132825f85e91a52a24b691abf7d869234c395d2453a2229f052fe92485f62434113f49e834989ab42534f1432f438c31271182839a9c57ad4c39097e4ac61c86260a5a4a8c4ed5590a744451e49d5ea77dae45e91a5f94a2bc29d161fd4a5953b2108b5e8415793b415685ea9c9597e93085498498de4bd0e3dd953b215c897c845fae45fa5e61a954325))))
(br 78
(k 5 7 0x1370b6c8656b9054b054b1910352c9420d2e9296a4dc8195eb51f661a964228cbf206b5295830d)
(k 7 10 0x166f59791949457bd546494598f6f55fa3486927a7903928a322e95afd1a24aaea57192b695c5d0d97a942261a9a91992860c0c3ed82af569050ff3dc0c3ed12828d397abd6a14b7fc0caf1268d20650b0c608d3579432f52949186a0c5ca0c3453c9dbfd1aa30c2408a5aaf490c30da09171b4a350cbdeaa7))))))
(br 84
(br 103
(br 133
(k 5 7 0xbf17f614843ba061fd66ad206c525e8989b9097f0126e4d8bf4dd662e67dcbd372027bd3d170d)
(br 151
(k 6 11 0x18b1908a87722d4b0d8cb049b8bf14a9b0fb4dd16658685a9a48ca1a8d9373314657c9457bec92c255b2126a8691b4d40b71b45c369e2bd3f928af46df61d4a5ca53510a17b1b3ad361301)
(br 70
(k 6 9 0x12584ab41972960c347b8f740c654887d60c649ba5aa69151967692892a3c5f9954a29b3724a94cfc93a27358491b44c45bdcfb01)
(br 52
(br 178
(k 7 10 0xc548c6501045c458a213619293724b1b80cfc465fe14e45c650120252d465fc96370311b9da6e1953780892cec9dc6cff2665a8737da4b3756c848090917f2522cfb9f8c117e7dc445295a22ccb2199851c052127eb708790d9d2522226e428b9b87bc044e83a8ed5a26e8b32c86770d)
(k 6 10 0x62c66724065a4064246cbf3ee4a26e81c649cc348684dc353724b1b56c86b3472069084594f21869196289fcde034d12d25ac5465fe4fe361167dcfc62cce1a48462cfe6f11))
(k 6 9 0x2648f21c80a2c9391943666406962265fc3525253019fc242fd3652d37459f48d843916b58c84fe369b22d8a91)))))
(br 138
(br 122
(k 6 12 0x8d5197f292769c853a349d846d3cc33ee7ea32fe537125ec1094bee7e4cd7f1124e0b39fd2cbf117a6cbe3701)
(br 82
(k 6 10 0xaf40c4bd072132c643887125e838c89b25e4d97e8313685996430d23628d2f30c8f26cbf868bf22e2352f4588b61d34cb0118688845cbcc352602c5)
(br 72
(k 6 9 0x8dcacfb2821ff214a446e9e1fd7f4150c9457832c6c8dad54e484236532b7bc641eeb508b3dcaf46996830d061bee522e2c38ca220a386c6437afe82c5)
(k 7 13 0x5262692c6d29569416288dd0461a8303486321162fc573acd5250f728c97498972ae8157cbc274ca51d1f4ed3f4bd5b2186d64207410871feca4dc864a32cfb40e3226e0226c90c65560ad89a4b4128319283018d9214944ee43197f8539364bd3f56c845e569a793701146116838c8935698227e7fa5e9b14e65a26ad4bd061a69))))
(br 96
(br 122
(k 5 7 0x44497c6430c86a372f8cc7c96a930b0e62fca4cbe3701)
(k 7 12 0x949134eab44861a8ca3e0fe97c84bf47d3a4bd09808ad4344693745c066a650fa2fc90c7eaa4a49bc844dccb8fa273526eb2d243ee4284a3f555689d47c959ee23695bdcfb658c91b0659ac24538ca7d809d430d3a4adee4ed0b3dca589da168332dee49ca420ccb3ec45906c39088332e529d868a32bc8b1fc20d864d97e9d0a326c8b30eca2348b25ec3a68bf17f4b147379a99602a5))
(br 89
(br 128
(k 6 8 0x24a8690a214cb5ac247ba6a928ab4291b12f4bc649b5a9f455a949797e27eb532e9652d2f8d956f5)
(br 123
(k 6 9 0x2143aa42949379a88109b9f4ea5a95e92ad0a59481dcd6559f52107da6caceb190af4584b916cb5a87f0af32a2d4a16a91294889133b95e4ad967d14989996ad0cb4456a529c4eb0d)
(k 7 10 0x4bc7a8cbb195e48497c6636a711a2be5e46428d4b32c3452d2284c948194b868a38cad4978939498dd3d2fa5bd54f2917e11696a13370fe35c6d5a2424a57f032bc909372834f5fc6e4a25253e36bf7a8f529e9093753d7f0312e458bf484ff1b0bfa7865174a0a426fababe1b0b)))
(br 82
(br 128
(k 7 11 0x1bc7f0febf17eaf0bf32c9b22cc3ab90b08ba6cbd7a9d1479292545eee2fe1661aac3d64a495174beda22d2542c628d649cbd7a8f28ea5857d4ba3d948d9f85fa3435c2c2fe2e81b0e5228caf3dc4591a97cfe6a4cd17037c6e5e8b2341fd2f45b0e9a65)
(k 7 13 0x23657c2ce32910b30ccb4ec849493330d3a18641997217bc6457a524cc7d8af92cbc65b0d3a0cb9088b889a48d0ee22e224cd96c37b8f72441074f5fc441bc7f2fcaf928af89859419972185c34948610d62457f292371185bd424e166181dc8fbbc648da1b2f42c1ad162fc869dd46c34888b44cf729296afc5257f0b0ee418fe45b0e22c5))
(br 75
(k 7 12 0x4fd0111f42eaa444659f47186861c7c388faf78c91926cbf1f44d89d434ab3b89b9fc26020a734a130d4a4869971f0d24366af72570b569d48da1246c8b8592b7b81c46b32c833abde320d31b4250b196f75690980ad44be3e0ff94a3ea34bd4e4bcbf85853a349fad45faf602f5)
(k 6 9 0x434ad15a555429d0c3568569d61af712f94bd444e120fb519571134a5e10e51a4455906a110e28d571161b144ca127d8833ed5e1ad1b3ed7e18a5f9a55701)))))))
(br 89
(br 87
(br 92
(k 7 11 0x1bccf06f1ec37c2cf29309329c53c4c8ac14f61124962b211261e54e679ef511ef019784ca5e16bd13220aafa448093b8fa8cf6216973788c9ec9967885a5c449bc1bd127b53ad44babe4044499e5d9785d13c8d9bc5b14e49a5c8f91580d7c8a99e8bc66264a52b23695cbc97d7dee8d)
(br 134
(k 7 12 0x10b27637a9ccf2521253ca4c898f9134bd9e242409be16092a57bce490885d3d3f5fc0c56982808ad234a5388c1116574496d06f56d6451bd5024bca7ab71720cbf2569d8a797c649588d28e775f48c541c51a3d52623e7ba3480cbc9d92fa0c2cea25e45484c06267ba349782f8bb2fa0c2d0297)
(k 7 13 0x494f51279e93f40e4b0525641607192327a9193d62a42c8d1be0625e85ad47ba352e810f5496724ad2f8aa4e4852f3783d62a3d6068d22aad5f95c7b99e5062a16aa314240c560250501071525124f4f511b1953a032f20642ccf42c851314f05378a7a029b0574c9ec234ae234de7f226454ae895f87bc043dd1a97a9c5385b44a052f1b)))
(br 81
(br 70
(br 134
(k 5 7 0x33c4094a48c7c295ef1119e8fa030307f8ba3e6794b07fa5c5d4ef5)
(k 7 13 0x11f33cf7404679198f9ee65202494a148850c06122066b11735d2dea207250cf81c645f81fcd74b8bbd4ca40c48c7c33cb64b84bd272bb3c7f40517a5bd503292067a8914266e2d83fbd62e424f55f87f25c4b96d0225f194045f94240e329142427f01a597ef52bc6c244a53d6921eacf9f93b22ea7a3292c544ee32cf26f1f81848d25eeff))
(k 7 10 0x24e8fa3640e6eb51ea8a9ee2030327e93bd47aab4af410837aa3e294b58095b46dee539212030d10d7aa059e2048722c46e3e26480a05eab52bcbc5399e47d013dc112572056acf2d8b92027ba94409192070d32881955122a31f29d015c90d3fdeab54194b46c42c2442a657e7b))
(br 96
(k 7 11 0x21b011ff150fe4050b20a7f9bc9c1be1653885a024162a9b1eaa7296829353d5155fa84ff1b21a538f51269097f0d8a9372fc61c143d987218f8bf8591b434bf80c0c9785ac05322d4ad14b859f48d8684be36a71869791b157f83ec348fa16f540a5c4dd323fd0d4b83fa848ca024561a974687f07f84a4c468ea97568418cb48a9c5ea641f61a16dfe2f4cb40a5d6af7)
(br 123
(k 7 11 0xfea5a6e22c7faf9193fc8892f42e42b922265c3506a508552d0e19e854590d1fe485728541a644055f173499b91141a9c89a1a1193389e7b30e3e7faac1f44391a718691f20286af4cb40838c7d5647c8fcbd724f53f0bd45c345ecadfe97)
(br 75
(k 6 8 0x12f1fe46a5e46cff151fe23f1346840bd65ea708d9f91b30e3e1ea29e12812e65f01035c6e3e20442ae65f0b)
(k 7 12 0x869fe7f40497b3c1ea6f8594e3d490cdc65ae59e33d0b4047aca4ff2708fa648fa6e0247c4d9bd122254e2659e14942c2c5ea9c225154057a4050acf45837a6f3d12242c854b414ff1b07f8587f9499e33c7f8084c9366f202495014dd36569fc3788b2e8f6a714e277194c95acf908a733cc31730b8291f107150f646b3c3fc050f03))))))
(br 94
(br 96
(br 134
(k 6 10 0x29c34c8b4d8ab89e8b5388ca8315579010938ad045399e80c252f2f1011019ac25414bc4c8fa6680901202895a94a2262b210894b9015391529526f7)
(br 127
(k 4 6 0x35916971334bd16a72328284bc7d1529e5e9b)
(br 141
(k 6 9 0x9d80a2ca115a50a5c2028b44abc958af25e06065ac93780b3c52432c659e278af2bcbd16a72927a8cf4ae3222c9f9ae0206567c6489037a2c7f328b544c064255497c660a9b)
(k 7 11 0x1130978f882c0d9e7b87b93d1719e82c0edf1924244cf79a897a9c97a6c97b7c0425e26829ee1cc67a6c26cfe224e645a9c84a5d5a10581c7c53bdc3992e4bd0545b3e324bdea16590a5e5d0e633c9d4ba066b12e53bde0337))))
(br 105
(br 123
(k 5 8 0x2948ca568f10d466662328f9b8b58f91f95aac569154251f5c897cae320b952ccd0986a0297)
(k 7 11 0x2670d14b252567a90d494f5a0c544253925d4245484b1497172849e6a24644352f0b15ec504d92f598689724deb15a0cbc464b952919435124352e0f2b914225d729d22e5aa263e12f2f12f1f858894fc9712e9f9ae02093569414ccfb44c345691744bfc1ed3a1e52622d173ed12b98ac847d92b4be322d5258f8b0cad1f2368f9ec2bcfba8cbd8a4ad1f28e90c961705))
(br 87
(br 95
(k 7 13 0x3144051a4e880a66fb449cc09d15e7f0127ec522556202889333ee42895c8628b944a027b8da1485937030f62029d84a5c46a821ea80c6d0d1564ad0b49ae62e274791c4b9232434ab46e82919285ccad170573d8ab2e50d49cfdf715)
(br 123
(k 6 9 0x2e42951525e1a455732b16a4051b2570d3783bc04ad4b9ec8ca024b83792f1912f018d89733c46657155c84b58b3928237c54809029786a2c86a0242c4051695ad486a034144880a2d8a4cd72ab)
(br 130
(k 6 11 0x13a5395a5cc544ae2a9fb141373f8db3c44a7e22692a127dcfd8a24e7dc6453d26539217dae62a26aa4a4b1b679ec46ea246c3ed9eb990cbc4ad7233e4a84892ab467ae6430b)
(br 137
(k 7 11 0x19efb42c679124b93f8a8f29308aa25013153a4252527efb5c901314628754052e8ad5e1a7b21a8090d4067e20290d5d3f093406af0d8aa2c202a0a262a3150b506ae224c52127dd948098b419faac3151e22a80d042b48967becf6404c529d171b)
(k 7 11 0x49612b946c8d8c5224499071525e1b4121a33e3229c9d22a7a91586a244eb16825d2728194a40d9e14ea527697b3e328088bd347da36cf1571540448853c568256447eb29693d6a7dc35121f6cf2244b9121e62b0d568a70f64ba7416f553290a4d62e49c85a15f6892322764a4fdf6cf15a4ed2f8c8ad1272b3cc557321)))))
(br 90
(br 128
(k 6 9 0x1151169712e22e8fa7e9b908a726e5e5d1033da1627e978989b19e8b19e9fa5e5e6b14e6589729d164fd56f7)
(k 7 13 0x26ca733c25e3e29c52827a4e95d3512ab122977b84b906819567fc84819fe8da4453956718a839a9c9723629ce2102a726e7fa368990a2c4188b2754e32d2f0367c645399e113213f853a250b272cf2825664229ce315458a719e26ca744c860622741226894b88a8f645a9c4591547aac44a5def0d15124f41538a8b3c46636a0a9e5ef5))
(k 6 9 0x137b6c8414e55ce45597f4195b14456424d4c5456830d14d45522a08c5455160914594f4d958cf456431914155884aae7e24297d353f282a7c551701)))))
(br 129
(br 81
(br 69
(k 7 10 0x19eff14a28280d3e2a6099e6b24a1729d3161a4048089362c34be11514b3392a75fe6796c1fcff5b8ff2033f29e404f59fc54c12b893a7e5720253d0d7a94f49cff8ca359e832662f93f202a53f88c9125c9ea50ca5ff37)
(k 7 12 0x3045ca02928974d9a480d0462a028f9ec5c87b62b0c2bcb5808b5448b54b82bcff86ca4569eb1f60860972569840f68d4192ea712e43525465013d506b509b4b86ba5b0e2a46c569ec29c20c6b9dad63229dea2327aa0e4a3d6028d67a048d8809ea8d27e4e88d60cccc22fc8ca1a809017aa345c9ed32235371ac3066e7b5392914b94a668dc351f12ea594f5fc05866d))
(br 95
(k 5 6 0x46ca788ad3d070b26c9592b21b0b09d85a0cdac1)
(br 130
(k 7 13 0xc111692abc6299eb513a24acf45834e9e8f9ff2b4deeea715a5c8c509d3151533e334f57893a9f1947c2b29d29632c1538b922a88b151f19e0fa9740c656a47cc533e4a7b29e1825aca63e29e106af4894f4eb3e4b0b13f928a7c550b9584e9b63ec3)
(br 144
(br 90
(k 6 9 0x56906b71a63d89d41abc4568233e163da9c5c8fa44a5c8082261b0b15986973154055e2e425d4b99a9c92a33157f901202890f632cb946cffb2c659e8b)
(k 7 10 0x898aadc3d8ee7fae447c9dbfe2aad14e5c8ff47d86a509b9ba023fc8cb3d4e1339587fcce6e8fdb55a4646791f4ec0433e6619e8b5389d29d870d52b0422b2b5c88aa74a58081ec8b20d4b4786a4a2332747c5ca5646cb98c88386d1c9e2e48d8659074786a941a47b506328697292a74baaf))
(k 7 12 0x52c945ca1a40a831515a528ad15ab79f9ff29173010831eccf5391533c455fe67a9d0145ad4252a786894a9e02c11821873f14eff9482e51622d6a61cfc618a7a0d3ca08a77aa32ff8a840ad6024a5254043d91a524815ac659e2dcb914e4053a47d4ac12528a8b49fd3f8090143519678970a725e2b41172c340ad6b287)))))
(br 134
(br 69
(br 138
(k 7 12 0x1194846094452853d058a24497c85415ad644e8a35c96e14e4da95830114628d222b43894eb526651c5e8215b4160bd42dda66093f1fd46505213055a67a4c7ba66679fecb1467b95a3d51a11a56a047a8f714f1328c899ee519c6b2b5a08fb2367b88dd665f1911a4f5175ad05220a3a0c5c56a4d8251c9f89b97d641f6a732912a513b4bd3fac94aad908a09f73f23697bdc7da8c998a5979e602af)
(br 75
(k 7 9 0x1eeaf1565c9829d1ee3de7e60ab4578f71ef3f569d44bd5e29d0b56bd48994d4fdee42caf1965ccccc3908a72be021fea724220e5ecf242808c34ccfa9d60a943499653844eaeaf8591b196874bc5c99644c859e4bccf2bccb809011c511276889a45a48933e8e4eebeaf2be67b2deeb5)
(br 103
(k 6 8 0x25e7bccc5acdc528a531546242979e49fa5e4f578af1338ca229093d6b5d1460d33f0a334997335a90b4bd5f39)
(br 96
(k 6 9 0x1ea5a95f2f0f515e9ead41a64f9ea954e295262d6035d09332d3a858a58090124ccb1fe97bd54f4b)
(br 82
(k 7 9 0x42ca722457b14499962255f2118a29dfe3f90b3dd5f111963d4cb5a9461ef19578539a42ad3a7732c53abe423dca70f685a2457b147bd76224f18665824e6ef722280cfd463fd0b4bd112669ba72a5ddc88cfda661)
(k 7 10 0x559722058a9d1013dd1a62abc1033d5392f6294b7bad4979ee3d40df2f9995eb51ee51917578a09f6af97b167229d2f24c53bd69689156222f756850501a58919cb15462dc7ba032d24c2e58b394e87ba728893c50511629ee690f6f55a8fb40444d2f9cb155f3f))))))
(br 59
(br 75
(k 6 9 0xaf0c284982ad2822fe0260a74518f730e2627612550f72fc40a029d579410e309569d433d5e1467132d5af50f68598627448a42809d45c8cb60cee66a5)
(k 7 13 0x2fc205013aaac186a57bb04182b74e8890b71ee7e9d5585ccfc4e93c449e4c156b4c8f9ee4048925e2e67e8f9ec4d696c14e92f47d171874d202489414069630d2f9ccfd8a3dc9798739226999213050197848b15874b52a8c7ba5e3166611ac133cc50992359e204916293eba19e8d0a09f67b2ac40bdca39a8cf92a742ad121ed214e8cb67a9422f11505121ec3d8dea54891740b1672af))
(br 87
(k 7 12 0x4696a7b33c890ea23494a6d9e2458a0fb3db144d93d8ba244192f7db3e724f2369592b4fe42183175183ecbeb5494225a64d9d444982f52827db165e7b9cc849ee3a88d7a82ad1295c4c8c8c695bdd6a9704dcbd33b3a5612f26c7b9dd9c49cad4e46ca0ced0b0c69fd64276428988d505463b12fac8a35cc056a1774d67b3f7d94104da0cbb2f0d38d8893d5567da8e2f15)
(br 81
(k 6 12 0x2b67e2349f98267a2aad0973049d999ee3fc4f1fe2a2323b67ad4d33b1592d517978c115a34d371525d871f2528f99e5047fccd1b47c13b53b4cc127cbe2a4a416a878ad067e23ec10c1a0c562ef5)
(k 7 13 0x3d586659fc5388ac845694f4b3fb04538a74e87b14e55c7c304cf27b2d6af71561f5821ec8d8ab1ee7e1edef1f11267bd49592b7bb2d6a971364b8b525cc11ee97c554e2ac6081acd29d2362aa70c153a6c609565ca5e3e0f756cd45b93a56c5453b15262d45ab0455972976588faac3cab43069e8f8972564f49ec197a9dead3)))))
(br 139
(br 69
(br 96
(k 6 9 0x14265a749e8ff2be822be5ea7093569423ed1357c2c3293a236af5a82bccb939954b011425692f80c5499a7e25f018d9fef5)
(br 138
(k 7 10 0x11b444cb053c6e9e0c3a5ca67e50494d2dfe97bd452465943259493f4bd727fb4c7f8a7ae71b8085f1fc2254f8dd248dc45f625f1b1f697a9f29129a5bfdeaa321625e7928d7215a53d46fb948b99bcb9aac4fd4f51bee36af)
(k 7 12 0x445f67a9a657b142355f010cb5a9212055e24eb54cc267372931b51b15013489994eb516a628c5408c55ca36af979294f4f50af2e4aba4a22505ea89b145796a7a8b52be5f019fa240d39ba375162911486662bc6995ea7275014693314246ea2c514e28d2657ca45a95f01978cb25a7aa22445a6c507fa5c05861132d3d4a494290b4c2865289a022ad1b90abe16a5)))
(br 96
(k 5 6 0x57996b50af5ac648f8d36595e4554947d46ad15a1fd4e5791f45546f5)
(k 7 11 0x9d1561cd5f0115657b14f51962851f046ca6a24a68280bd54631465ad48fcfda649c316725d226909515045ac867a4f101202fb9a8fb5a929203277aa8d5e8923e236ab7a8808897dd2455c7c469867d94b2ae023fcaba0bd54628c2e5f695d2430d571f69901504504bb2f14155a16284b9224ad7dc8434e363d55627294a35417da8d5f15)))
(br 103
(k 6 10 0xb715ea515e3fd3765ad42bd4a42c8d996a75ac042369d9a4af1fecb4056a196b514a8dabdf6892027d8cb4e84b9a48532c3ecf6428fb4cabd6ab9)
(br 87
(k 6 11 0x1ee4fe027d28442e2680a2427efb9e893996fb568a580ca429d01ae90a25ea714f014bc6c4b94e10b7da144bdee80a16b54483ec6f328b2298be9314eb514e49ab62ab9)
(k 7 11 0x9b987014545595a44c89b0d72f7099a02c19b9fc2b4a12e5334e89294aa14a42fae62a2b4b97b8ab1563ed725ad96033f11909b1277d9954b01609015a93756850e32c314eb50ad49b4c456323ee02a35ccbc4966625d3318252a84cb5382d4d39dc945691253c4e2a2b4b90b92b586a0c4c214cb4e8975a95d30d4a8ac65eeff)))))))))))
(br 122
(br 105
(br 138
(br 99
(br 151
(k 6 10 0x2828f28295035a63255486f2bd062f5423052a9315a998af12aada08a3618955aa244683091640ab4989b6ba7c9413061aa7)
(k 7 11 0x46aa47ca94478ab44ad460a523fd7d1532998927808c111a93ad682534939ec29e628d42c5596a1826f23d4f41b393b4fc958ad2a4c3838a512653a3c7b0fec3a7da4262a0ab4fe1cd4efbaca5429e362be0e1f68924c3e51aa79393322c46cbec30adacbee7e4fd3b04f15d0d44ccdfea3))
(br 134
(br 96
(k 6 8 0x25c5292f47d2a45a9c528619f2a59e9fc1fd365051f09e13d172f53ad4224a74094a12f53a048b5692d29c5065a7f23e97a4d2aa3)
(k 7 12 0x9e9fc1fd2ab523e91a76a325e116ab07f3787f45ab41fe9ea73c828d6e55a5453a34a52b25a4fb4a8c3518a397ab4da03691aa727d3cff4fd2f18609f2f53a8d53310a72bc4bd673c92f45ab666234bd254459594aab4fe09329d0245a3453916ad0f295518559461467f4a92f53a049788b4387f22d461fca74a9c56b41))
(k 7 10 0x28e97c6c30df624d1b2908f3688d439294a8b59784790ec50c55196b2918aff9faa459e665a91642e564fc4b93f479e52f097998fe4056a958d93d2552f7faf45382354f4f438a7da45aa352a1415acfe520fe5aa55ff032569989528e4ef9)))
(br 132
(br 98
(k 6 9 0x48af42ad7a81a1a4365e6d2061428f4bd522bc80a3d7b2317a8182bd22cb296979c61b070a39384f54e519fc549468f9b86d2f55607198aa61af9)
(k 7 12 0x6d468f74f14656abc2bcad86cbc3698e978b706da7ab4fe256af18f2f4b8c760831d1ea91370911b4eb4f47aac1d55663abdf30b21a43446ca4638c7af856c2c54a369e434c797cc4da28d2b28f0328294a7a22e5f0d25686a528590b2ba86c6d2b97b1d2e31c97c3463c2c4be1b3d6088d0c7978c74692f86ccc4cd571b65623c47aae4f3d7ca9c5197a24e956388da462d6967f2be0701))
(br 150
(k 7 10 0x415565484be72c10c14ad061a416071f07ca2c2d4a935b1e5e28f033e423d4a5696ac782831d824d10d0eac760a9497a3f290b53f8ea8f4ac2c22d22818979868708b10ec386a8d52c50c3639f240c5a86d2d52a3e4ff51aa4608955496ac7a5a7a12a5ab1e0b01)
(br 129
(k 6 8 0x26292c2c92c04548af29d6b290aea7e46ad6028711f85853ad65223663b049fa52b580a543150b29d2215b0b23ea7608c5217394a56b05)
(k 7 12 0x859822ad6abd18a2461660be48590b9789894e3aa530b4052a4bd1f29c979f2c511b0151aa44454e304b52f60225457c14989827c853cc6bb2f85b1c608c525425672b521614f47d2f9ca554ec18690b31425f334b96ec10959ca161373f80ad57a1119592f42d1f86a9c1ae7f0109b0d68f9793f4354614e61901ae9b49791f0d43b155253c86cbc579354343ad765f0b1525e89714653b04b5aec058f1b)))))
(br 99
(br 138
(br 95
(k 7 11 0x48af435a3685a34548fe24e165042f90638d5485a375146c5c2c6660fe2c50154c5e96162a9466361ec86a4e165312250926216751fc961518d9063d9fc4894293469bc17a46c5ea22b48da088495b8ba228d1174251aad9482b63250549469ad0b9987c903415b41ed1a236859027b47ab42a50649af64a6105693f46d1a7b588af2949fab4fefb)
(br 88
(br 70
(k 7 12 0xa321253a4c6b14e7b038a4c739593b0ff2b2132f358a73dd7c8487117c598afafc94c246c8dcfd2f618afa3caf5a96c5a83da5586538951c6129716da885f1c4b6c94c223caf5a895061a497d862cca324ca89ac7b53d2c46d094784251f433d93f1531b425461ed5efb01f3759fc5d3321a2be7e7ccbeb619ca721a7ccbe7623c6196b2d0be618ff3d99c29cf6afa59092bdf683)
(k 7 12 0x18685186950ab4ed2b4ce222d44a9fdf6254929065294c4aa9c525062ac834aad64e1f6850915391eb58c893a545294c2850a4ab0c1c51e49d2ab596974389821c56a1314a552fb4ac341fd2a12a3fa9ca307b53a5d8214a47c9447bec858fb3fb0d0a0f69712529cc63fa3cc2ad))
(br 81
(k 7 10 0x24ca71f64994f4d4b47d8fb53ab41867da254a22cc33ec3ed1211d02a756c6423d261d4ad53aa47d986292a0aa3173088f2bd2646d2712eaf9f73307b7fced6724e8b88b5451b7fd2c2461a7ccbd4e8d)
(br 74
(k 7 12 0x8924c888ad7d9fc0a73d8e35f52eca1565acb49faf429cd2ada092916a53d065f2714e15d0d2b6ca12727978c10eaad61aa425cfb52d1e49e5f0b14e14ea114288accda14f414456a24cad11ea1445528d)
(k 7 11 0x2b294a830b1863d8af41852c05168928220c56986325764e53433917390f645d051aa70ad8c8bd14eada88a52b423c83a8aa452e62a08f9a8a9d1a6b1565a95a2d47ca94889f61bc970974b3eea2ad3f82ad12b51337ca5ea52b6322d42869e9fa5eb32b51a11e6d2b459a343891e8688323cda56d6480cbd5287)))))
(br 132
(br 128
(k 5 8 0x11b3f9534d12f93cb4b50a99790b1dd274a8c140c2ae9a47aa527589f4359274a8a12a57ebd)
(br 133
(k 6 9 0x2c4c125cb320a5892e28ea1a66b17ca3c3068e58abc4991e1ec9322c8e152930fa5691aa73784794e499b66e23c9ba5a8c935294bcbc978952368e55858a3c9508d25562973d830cbd26bf)
(k 7 13 0x2aca115693952950b3979461ed7e8d09a478ad1f24ba3546495414665e1354ab0c2564e7b0af51a344ad5293cbe52a70b59683d9f6f9232c1152938732a6334d4b4fa2548f15639a5d5a46c5f92eb33e4a692a7c9ed1a4661a1528324e54aac86bec8d93f9591986a5c25d5a3e92a4b4eac115629b257dbe6662343992e81d0c88a4a3ec9738aa48d9567dc9e52b1)))
(br 129
(k 7 11 0x8c9ac2bc60d7632868831f27d11b3fb0cb59682bd272b24a868c18c9ae66b1107578244fa61ac65a23446a9c7fb0c538fa96ac5521fe57ac56b290608bd54c5c17af953552969334dd8319a593117f374b6370114a25a6f598a3c148bd2d5e24d7f0b)
(k 7 11 0x3fd5260a8d2f0c32cd52255054bd6b290a6ad4aea66c18c9111f446ad482cb6a22cc5ad355d1863e96b2d26296a330d54ac41ee6e4143dac55e3048f0b629a5ca48c153860a9eba7b26260a2c4352da4a2eaeace5e167175fc2c4b897ae88b2334d0bd98a335d60888aca6d14e618fb4d2f552097b05865aa5c85a145ac9c30ceaa90c12ea0aa6d765b01))))
(br 129
(br 90
(br 88
(k 7 11 0x83115282c133e1aa68831ed1aa708fa52b786844d054d46a8c1ed4e1750697046c34ffa09272dc5b9fe1226c93a9c93a3e7fa5c30c833fadc20d6e4bb3e52951460a343ca5fe144a53f94d0ff969c52ea9)
(br 130
(k 5 6 0x89102c50959ee1acf19e33d22409872921a9499e13994b3d0215e67ce5830b)
(br 81
(k 6 10 0x272c505f468f65394b67ca46791b4fd3b8a8c394a048c92d8f919539274659ec110daf90d23f2d448ff0c17fc5457ca51f53d048c8a0d2e5a12d8d91994d2d1b01)
(k 7 9 0x19e33d013facc6288349616af07b2358a29eaf33e16a72b21b48144860984549168d53836d752d1528d80840917191193d91b2916f0d67a1c17d46d062a1fe4b61b4112da0ca5123fd0911a93d0493ca54e4a59e05ed64fe67c9467cb496ca60295))))
(br 96
(br 134
(k 6 9 0x3fc4d95f234651f1524a97e15a22d2a9315248d2aa751c548c96ecf0cf4a867ce60a0af49d3d7f0b14e25e660c719518c316f094a9195288fd049dccc3ba44fab1)
(k 7 10 0x11942c20e171f0bf80a166d0a52fe16232969f562911174651f42cde1629b42d7f332028fa8c30e3e14682c7d4e52c8fa9f052fe162645b15e5f9b496a8e021f4a4ab45f95f2d58c6c618a38a90523e8a91956a8d4e4647d07d4894699cb5622dc58c659eff))
(br 84
(br 88
(k 6 10 0x4d92265ca494c2494a32848858a929455519291932d0925665ca41fd8653c6e9a8d13153986536130d14b32c3e9ce5222ea79867f244a38d894b0c718687f4cca3196618a551d2dff2d)
(br 95
(k 6 10 0x4ee52496368d3e4a892998b0c8ba764da522f41fc57518d68d0aba9e7fa6b0e3701099a129b349f22368521a9b61b142b66ea7a1b0b)
(br 81
(k 6 9 0x18b1b10d4d88ac3676202b34dc8ac8c978d886b148ba370129e86c544fd1a61ca6967f1513091625d8648c94a34a6a9ea5c545992f515385730d8aff)
(k 7 12 0x2cc9724ca704b9b54eff09320cdaaf0c59ca5a94861b14618962b51b15988cb2b471a8865d36027f14e8f8f930c8a94e0ae8d435294056615b15405874b3f9fe8723e4b50d8586d234c323f0b9491b2343fd5a0fec38687fd2d1b318a88aa374d4b60295))))
(k 7 12 0x4b4ad23481136bf2c45f8bf2c6123c9fc99917a5a8c296a32fd2b468f62fe166d26a42cda16636d2cbf2b88d1465f9634d40a440f70982846acd7e588314a73dc14bf3687b14f85c144dafcb1489152030925a9cd3c3169f4b51c6c58a8226622d47412c62a20f4b0a5946a71468ba6c55394884b51aa32fc94a82a6ac6130d))))
(br 132
(br 87
(br 134
(k 7 10 0x11aa3038d2e2a0ad519c48399a4c999228c86d4688ba575f3c84d8e246cbc8da971751a9c4a65e2332f408a360b3c24c8d11a5acbc46a8ce225e6d1970720e7b48b1455e5699865adc5a9c44ae8e99c6502574973b8c153552b1)
(k 7 11 0x40480a4683c5c48d8a4f54b859254f4c51964bdf6a799be49585ec54c542c4f502b18b90524e99a4c3eac4284dac57caac0a33fad4ad2367e24446a166d9a897cfc9fafc1f67eb1548811625117e14e8d51acc95916978ad2ce166d8bca45892353846c5602405161b4bf2c55242c9fc04414fa46a9d6631525081828f2a74057b1b))
(br 90
(br 134
(k 6 10 0x51adc4cc99d062a94a7a09ea322a9ea529711e8b97a9c4bd46cf13f33d16c512e2be972489ec6d6eb1)
(k 7 10 0x4a4cf12e3f99f3314e9bc9c2ccfe5465f1b2562cc83a59272dc36d463611a5ea3c205664f57a7f8089712e8da6cb711aa692996aa56225ac36284dd2ebd67cfc23c955394d1673d162738d847a9c8ab15162a31b14e8118a5393c2a58a5894b53a3d461446d29651acc4553d8dadc599822534b8aa2cff17))
(k 7 10 0x808a79e8f958c9c80a8c1fccf9585189b58a167f0febf8bccc1f25e9527f99893be59e80cfc4546789558cfd2e04fe467f4ac54cf51897a9c56b3cb117e67a8c5884aa8cb17c9fc67a2e670d0809629729e5e4044ba9cde5f82c5155bc342c50b9ec5d350e24a8b329aa92de022a49558cfcff1b)))
(br 141
(br 128
(k 5 8 0x97a2c93a5e7facc5a95216e954152f5ecfc06d3fd34bd988bd8a885a2c458fe952f67b17)
(br 88
(k 5 7 0x1191371722e9ea6242cb7a4a54262a4a561aa914e28c8695a3e9fe92b3)
(k 7 10 0x2f44aacc9cc342de1a4bd7a146b74a8bd4344d966519a4a896a7d9ec548ada494b3ed2ac33fc5459a6a8694b22286cf44d4db053484d67ab30af47e0abd434f60929722ea30952a65659a2e7f619152569a8a986ce45997a12f1f0c222d471586c665ea718612a53c342be1a7945825d4e262793fc3425d4b2fd221bd6a2b253e96793fd25662fe2f0b)))
(br 134
(k 7 10 0x2a452d414aadc548b34acfe30e7e42d195aa5c45939504fe22cbd4890b2c56aaf2824fe764650b2a6ce1bc4ab3df20a93c902f95789dcc485d0452d5a5295f4abe4fe25e4aaa45055e678a3bed4b52c2c2965f1945ccc4c499d9c5a8fe53cec5292af9af813696504f930e7e955b84994b392cb31548a6a040baa7408e2ad29632a3)
(k 5 8 0x97a6633ca396943568ad54cfc4d9334589b3ec4dccd4b51c5ca5a5ebd)))))))
(br 130
(br 99
(br 133
(br 151
(k 7 12 0x12d15b150bd2b54ec11154e63280aa246e92b50bf34c3b95a24e0f4b90c94286423e4598d31bcbf52c864a1632d4e49cb045392e609665f82449d18532a52ccef21868609f28a98413aa5909de335d02755e969bc928bf5ea5a7b25a3693a465314957a93a389d142bd17a57ab6a309)
(k 7 11 0xbd2844064e6524e9bab5070d3a391b9b93128ea89a6f993892a032720e8cbdc569f683a33151254668e3e66f09b7a3c4ee0e20f550fbaaa4b3b22680a4b4b9390d4650744c5ccaeae0c12ce430d44c5987b2b5f3252423e5159a8772e6731921290cae8eaf2762067bd452d0bda8c266e24b1b4b4808a5868612164b21454968975691524d3a13292a4c7b5ec268ebf))
(br 105
(br 128
(k 6 8 0x2165b252d415e992d4f625a7d29d572312da78929967f1b16a2c4b59697a1f2bd1627cabc9886fa7cb53b27)
(br 123
(k 6 10 0x30cb511ead2e418658cb52a30c8aae53a4555913a42cb55b3112d486764865f0d05cd2e5f190da529822d67e588a722c455095ca4e5f2b)
(k 7 10 0x5cabe4a9d12b2d25613942a94f98c842a94f915e7b929f44c58290a124965aad14e5c8a75a92f21aa710796ac52a40c81a4a98a0e952724ad0790ae53a4bc81a5a9d12e4ea5ab156ca44993a116a52754e1632b16b07126818c39697b314a88c9199088598a75723ec7d9fc53e5698a9c13b989fdf67b14f2f12b3fb0c4a9463f92e53ac55b15)))
(br 140
(br 123
(k 7 9 0x20c7d3fcbf91aac0a5309735d97853c54c115122e5eb538d2c2fe7b2c68e434294b33ed765e23e6e2baa4cbcaeca45e93a3ece69f1b06f4592616b6512715274d253c770fa2b4b538984f621c7b16a8f29e84a4d632b)
(k 7 10 0xa72d44955111f393ec6c2764a0c6529f56b2113a56c24608b55887d2853a2b458ad461a760729059ad4c1ae83ee9a8516257ad435926bd07b3ee469d90c042454e3ec3d916a7368b129aa75a89c98223c97a2ce2a71f229d0997a4d7a4244787ca5eaf45a9d5a11649a847d986830f62475d53d0ab90f62ea9d3b15))
(br 147
(k 7 10 0xad55531121a68ab2767b4e92156a5b25083a75729883fac457a9d5b2925683890a757229c7d9fd5a25496a74bd2b6631508887d57d3d6a29f472c4930b330cb14a96a7f9685f18229cba6f1264954f3dabc24c7b589867f4e82bd263054f538fe7b12653cbc608a72ebe57b01)
(k 7 11 0x3ed633110325a81a75632526e3ec5e93a7b918a78ca5f9ecc38dc048da0617f03988929ee0e1f309485157dab44e83ecff234be021874925e61cc4a7a2683a5f018a9152b44e8bf1c55b311830d40480a6284cbc80a1a29d5af925e8db0def35)))))
(br 105
(br 124
(k 7 13 0x9529d250a79d97a57c064e4c519496062247d25457a7f012065e95f259093d13f27a8b93c044ed4f1925b25b7a7484884a5a8ad3e562149d1b453a449697a8f202af9387d30c90c967eab2024ad3108595cf612122bd27e57a7642b914e6090b3dc9896292892c8e029d3065b0d)
(br 94
(br 133
(k 6 9 0x17c7f14a5aa3c84a5c4b897264a52589d2247728ea7c0cf64844569ea3c0d26af11e485092bd262568f4c890ae4a7cc53ab715e8f931a788b42484a042451e3f9a8b50eeaf202849225aa3e8eab)
(k 7 11 0x9d5aa6c8f93a2458a80abc62a027ba3e3dd1f9592522e8e22d252d67eab2722be127d8af5a9164242fad48b55ddc55a365c9391254ecb5154258a243230af90c9d1b11baea4a7d96b3f8089faadee25aaea429912227643251364fd56b58f9ec908b58a8b52431f4e84ad7284a5dee1229b122af62898a3290a750d2123dd1590ae5272f))
(br 129
(k 7 12 0x7f4563694ab42c4c33f94e4a55ec50b518c9357ae45348aa174f1029087b5a90b252b136d1d5e4e45a93a629633b7fc642758629cb9a78b130dff3113a0774ecfe5285c947fa2a254ad608c34949ac644c98653cc53a4d4a3a7f295a95f263570a74e92a5c8b75ad1e431f2762d421cd63fb0e7e056a2c8794b0c53cec58cadee4b5218f860d3e170d)
(br 134
(k 7 11 0xc5254ae93f9cad4c112b5391112b65d2d6a256a730c528cb4ea2e72f70913e93111f9fa569113f2db05860e73f4046296285ce56a40480a6223eb148c944ad1f2b582c33b92b12224d832f42d172d1ee306162174b25d5a4bc4050b9dbec85a3e4fdf6771fe3de5e85a2d3a23f2b22c85a3f2525e80a16fb13f968bbcfe3ec34a93915e4bd4e51cec57cfc3dd0b9da3e47e7e951ee85a2d6b21)
(k 7 12 0x1872d4548d8b58aca42629d304b12d84e8fab13f87d1ee85cb5224a45cc550b5ace4182589b5264a59696c245c8fb495019f8a7494cb4a424c43b2d3a56ae65e1012b4fe7bcedfe494c32e424e8dc064a24df63dd873f24a24d723ee363ee532f092d1d623ee2a7b89d9a43992e7780bfc4ac8ad248dcfd862d4ab2764a29c9b12e609dc25d732baec7d2b21)))))
(br 123
(br 90
(br 134
(k 5 8 0x4452f206a5a0288b0c88b1456458a227dae9374be43192ba2cc67c0d2d9484aebb474ee430b)
(br 129
(k 6 9 0x29262867c2d732b26a5366e204b9276b225c4ea9c8330c4b922b31fe67a2cfa216830b64190eb310217d3a7b1727fa2e8719)
(k 7 10 0x1272e5011fe2e55e65c64838a722c9092196aac4b53d8494990b2e5695101465fe27b190e32f2922bc7f9ec2d0249c93a7aa89ff1942d56121a6a7b271213ec650b5cacc2c288a567a2cc8b13a224710fa63479567b8089709d3da9c3d92eb30fa44aac958c68f2422a28929c4bb3cfa33d1538a2e32bd)))
(br 78
(br 98
(k 6 9 0x2854f391961ed43092022c32b848a7284919caf41dc8b8085e9968b30d2d9cc34848a728c8cb0e720f6a7116c398c0c808a7285319c850cc612f9)
(br 63
(k 6 10 0xf942484c841168914ea14257a4ad1f425377ccf43e503538b11825fa8453485d86065855f7cab6123e48b1970361cc43b917011f240d864a43e48ba7ce4a3c86170d)
(k 7 10 0x18309959f33d116424da3e49cc0d231925a29e919cc341170d10341a552253cf925b0d40cdb3113128f1984abb21061b2e420ab4a8cb5cc24a79888b809394846797e40e9f3125215e919ca6290c361629c773e442d322e4bf849861ec519b54f030b98494ebd1562857a434f914b215ca2e3255)))
(br 96
(k 7 11 0x20c7b32a9cdb1906d9ebe41fe80a9c80b0e9a167092567ca9c7cb0e7a9506d959f22626d818859b485cac95a32ff2423f94628c4ace69336cde122cc1fe869561ab4578ff59828597198487b1fc810fe909cc9e87b8ca031b3fd4ebd1465e8329ec5f9270b528f914b1929e49c2d4e0eea5255870d)
(k 7 12 0x1192e45088f5698a3e4bd80a1b2d0da2845ec647c97b0145c544651640cf931423cab38885ce572bd4369e910a3a770b8684cc0442932b95ec8419638d855a62845922c55c824572bd8cc24434f626e41c649b9070d404b94585cbe45cc0d0d6192f29e55a2ca74248097ec312d808f99ec9d2a098a76a7c0e2aa70ee81916c315b369038cc255a22c3b92f45ce484be422e2a30d2d0c396c352284c0d8aa3))))
(br 96
(br 129
(br 134
(k 5 8 0x16eb50ff53857a9d624fd872914f8c96ecf2421865f8c8c35bc7c15a5a94aafa39394c69f0b)
(k 7 10 0x45529129369215e93b1f2425b6522172925355849218fab4678c38fa1614e6d16261a169d9485fac51f42e6e1329b2ddff3119e42cb126e949fea716244ad4da24c7ca9c9bc2c539fecf5e86d06d53986a51866796285c255a17e67c2c5295d94cdc33e1647d3661b2c36a4e0da61bfc369071f5187b67a9d3b19))
(br 141
(k 7 13 0x5295aaf53c6426d4b0123e8084c867a3e61c9cb736d543d96247d862dd2f2fe133d95a5480861a161b522446133d243014a83fb0c8895f0956acc486aa07f5393669135679093f9094d9ed0b9e9592743d916cf0e62bcf60ca38912af45a9e3216f3d2ba4fdf72180af430e2230d6e47ccf17a2955ea78c8a7acca7a2e170d)
(k 7 10 0x4fc80be420e4e9faf41f2349fe028ca2c4c52a1865aab5672914618622cbd7dcc445c067eff09d5e893a26f919e1bc45b3c7f4e9febd5089d25213a58cfdff311f2959299f894cbc7ca166f26e949fe4f3d4a83e4e242d374acff4b04bb3c8a9febf3f0a732cfe1bc7cb3c55df27f0de3fc2e6e1fd2194c9c978b385abd5b09)))
(br 129
(br 90
(br 133
(k 5 6 0x21a2ccdf4f0b390c7c8f890c368e454b1a7abc8f949117351724953a86ce69ecf)
(br 88
(k 6 9 0x1361ed4e8fb144da3e16e9567c9462a9a0f64dabcfa4ec6452dfe9f8af06357c649b2dab7a39194b5218f895273192dd9f0d)
(k 7 11 0x25719233150b328c9b90c7c272a74092d88b144dd8a6791f08b8cb3cc57f8ad5c9214ed948c88ca4eaf286ff538274b957836a9dff198a95d13b190b94e89d2e4ea26e4b218f852e4aad14e578a4ae52f2b1431f52e2bd224e83ea5c9d2465319678a72444592357a0429ccf4592d4352b11629ec0fec59f9198a8914863ec3)))
(k 7 12 0x9d22a42d298494790ab48d8488db0994b144a6128a95d49e42b912d9489d2e6431f0ad22e2a314b142c18aa78d973154888a962b9908a3a9ea722a5888ad1e16b98488332c53d0941a442054ea314e42e13214ec648f8b385856a14916785ea4450e3f215ca520a184a044d862c649b1dcf6910cf409f2a319e8fc853b252525894f85862a169129f110fab196852c2ca3c7e430d))
(br 87
(k 7 12 0x10b33c3ea3242d724bd0b21626d9f1b56acc8599e16a90a9c26d024893acf8c8679354854f1b5689d02df3f3d99f254e8929ee369162867b1426a9ea459e26a4467a9ca458a7b26a90c2d72bd0909dd3a44d2550892a755a17a36aac8987750a758a44d2b095cfd4b6798a85c948592f89862cfd579596193cf572f9)
(k 6 9 0x14f118aa2c2c67e46e2a7f0b14467a9710b5ca4a8c99f2121632d4e28d9eb321642c9fb3e4a33e32bd)))))))
(br 124
(br 138
(br 99
(br 86
(k 6 10 0x24697d554912315f33aabec9992f2a2892751623d862fc8f2bdf6182bd40c22ca39d9f6af53c64508b142888c25524b422cde3fa85032bd3b2508722c3fa35830d)
(br 94
(k 6 10 0x10d0d7013dcaa9557d8459a65d29ef71ae02404612461a8902ea255e22d2708ba3abe2624c274f62e4d66f0ba35a2c46a9e5e4bdef1909d97a2e849f6234a9093a38a535a4441a764abf)
(br 78
(k 7 11 0x439625c851a857f2527e9782a4b147cb41feae819969e1fcd34487d9fd7f0111e2028f2e69e0ab41abc935f880abd130d15e5f857a0cb929e5e53c53cbcaf2fc9a24a1ad0ab92254a29c8b126bf14e7da4aaf8985095e49e5b4b15efb28e4965e99c2c488bf21d4258ced1f19)
(k 6 10 0x99a4e22e5f191f60b6358f6b11424995ebf92899a5e93d743066a4948b97db6328d0e222cc3809010e2b114635963190e2bf92cb496926578932bd622a6022fd830d))))
(br 134
(br 96
(k 7 10 0x29cd25923e6509b4cc714693a26d22bd04992f331ee7f04dc8d4e7da8cd2267410389fd5f5f15e65cd612ad0de619f6b685b4cc49a8c9e87dcad262573d5e9967f8484d96e53cf4fb28d2295116186f72bc8b4891f48c7dcac525a7173f8fb272a4c5d4625e4b92f459bcaf292a583298c8b0ca959e9fe66a5)
(k 7 10 0x1365ca742346d58b143c8abccd02ad045cb6164fc548a353acc53e8280a2e5e156b32d71930c5ed3a5489d235224ed47418f884ac484a4656f70519729d2f44985d28d5e8109b2a57a26d2a71a084da949522e9792b45cfe930fecb12f13717518a599abd6253ca7ccc578fe9294999c5e02d3))
(br 92
(br 105
(k 7 11 0x8599a348c850962854467a53c5369f010a342a9b191565391e57cad8a6d25e9ea56116f7368ab25c95998972be42bd011ebd2493342cf449ed299d3e022c458d45219589792195d3451a16324cca34864a9d)
(k 6 9 0x2569e9b4bd27a95a4a9d146ad12b369462fd7a4953a4848ca8d5b03045a44e22428b428459b58a2428b568808a14467a8cb148cab54623480b15192330b4ac9589ec9e0225f4119f218ca2d3af7))
(br 85
(k 7 9 0xa11254e9131433d4acdac513f898b34fe3e142af40449d2b4e97b19101283199393f8fa56c5bebdc93a7e2c533a78bd24e999a6020b199d3c51a6645c9e321b44295e50a743592abd29e998cb1c51136b1656d3)
(k 7 12 0x13344d1f07d9fc48a267da544cdf689a8582315ee69cf4242a0ab49b27ea1a76a0afe060fe51a85a72513328da63dc51a66d3278a744c51b4c2f54e89bdd1649469a9e07190fe0fe9b999460ff3d4649b2674f45862a2dee28d1725a14e6f9d95f336994f15e5194f1915e51a249dafc99a4251a6e0701)))))
(br 134
(br 132
(k 7 12 0xd31a64b496b1c92abe8eb10c09d55e4f5965e84f596d34a8c725a1fda6955885496e2569f9fd836515f25183354eccc2766a4955ecf0a099696aa4d34a824d824e8c156cae6af7196144712344ccde2833347aa4b16989d23539047926a9a09c4aea7a297479cac55ec5)
(br 123
(k 7 10 0x97a6e2bd1132e671947c8f869a74a94a90b34c1f5629d0c358aa54a0cb28e3e4cc65a2c34a62a795aa58b3907d4ec29cfb1f4e94b4cc3ece52a2335d2573523e95ce54ac1098aa55a505012b66a27458b4c446822ae9e4c501504de53d1656d4b2b54f61aa52a153112228b15a25c2ae9ea988ccc548ada9f1118e7148b0d4b2d)
(k 6 9 0x2544a975250835286f4ab0430c578ff1752826cff1730d2a254578c152cfea599ac43065e11757a956226e8f4bd2b0b029e77a5c953a16ec12a52b01)))
(br 98
(br 132
(k 7 10 0x152579f45c94657a3408739d5ca35495ead0ad48d1350a629d0ab44d4249d115185091342aac89a740f7272e951146a1256b142a22b9578af1460ba6d28d428f15615e51a157317445a73d07f4e88d2f4ad574ab2e451a755e17aab15e51ae41fca35093d88a3da725)
(k 6 9 0x9eaaca31399e91945d469d1461564bd3b3328e4aa9125548a30a39cc953b031311f556142a74e8568cb368c32b485d766e4cd5d186466ba6d55aa42ae3e4661647d139ca766af7))
(br 94
(br 146
(k 7 9 0x2b42ba916793a85ae4484bf5482fcd657c853b031722a51e2e55e11e6b485562aca948602245012722565b332025593f5b95f214eb4c9092f233214e9130ad57c848493b2f24251e12bf85842c8602c7)
(k 6 9 0x1192544a94b0110b40480a55a6464711a69512a4294b017baac406425f8cf404952758211e8b40480a75ee42d0123252bdc8ba55a7371214bc8ba12bf85852c65ee1f4359ee852423dcfa45a9602c7))
(k 6 8 0x27442c378ff3354851cb499c24a58af3cc853b0313a84854a12a721281a7666274458af4ec8440e6e23cbf4b68e4ec2616c7)))))
(br 138
(br 99
(br 78
(k 7 12 0x5353529546227355cd2c53ebb1b07b5e95efb0a73d87b2f94f174de28d5f271072fc96116498f661a548d8f6b193858abdf67f0bd40cd67d94f0de52d1e6b498a126258afd5640c43a8586a9089a09073f8bd4b5fe1ec41ac55e464f749d074794d1f62ac87a08f6890d63dc1e7e0c198a6b731627bcb437c0e9ed3)
(k 7 11 0x71304305122066d3069ed317ea92324658230d52187354cc54cbcda0f697a2c1fd074a912c39684bcc27130423e9e5faa61aa51722254f11e44abe1a12b09016d634f41d1e44512a596ad4609261c51628455a2429d0645c4c3d91945cbcba41c99a244fe6a8cc4c2e63223d532f35853a243da5e930f68f2328d94f97a2dee1825aa243d8b555c1d2a12ea9061a5a4c4c4a538952ab156529ed7ebd))
(br 134
(br 96
(k 7 11 0x46a2c2fd1a9a853e0665b0c8d4bd169d0bf0fefb9d8234c34bd06650d29086997a6d16a509ea5e9b4e89b388f716e5a9666b25e9b4689b29c4bd164b8ff3144af497897a6cbf9993b9a86196c9728c3ee767f0fe41a2d4a4ec30e6b4b0fefb242ab83f9177199d7e621fcd34d45e9262f4fe8b0e23793d3fade1295)
(br 105
(k 6 9 0x2f666146630d25ea2e76ff13da583faf4cb2be671715ba0a66226771f0af2f67a1848b3ecb54485e9845497afb22cb54dcfc5e8bd249692468fa8c58cce9a12ac32c45e87f4a9ee4b4f)
(k 7 10 0xbd32c2dd3a136b53893f2972f92abc18a6d5897e29445b154622c538b1388c551d3c908c5295469b141234de2de1253d86bf5488fa6d4f2b29aa94a7c245c5595069f255ac0c979091245294653d6a719a903206af2d44aa8c4be9e8b6292f18645d3428e3655a7633d174f2369dafd52f7)))
(br 94
(k 7 12 0x1368dafc2e51b15142a4b095fabc8d845d1e539365d1564bd3d8d9ac46c731067a83881c95369584ad43d9134689b978953f91744c998fe979ac1fd6e958d87f25c2352a97a2dfec10697f89fa74ab1334eae4225fe5cc84d623c6725d2109b849fc559bc5c956235fe8b2d52ad320646c60acca7c0d4e1ecb93fcab848a723c7facc9faad6a1a68f226ab2e4ff1591a6931b27e90cbd16f7)
(br 78
(k 7 13 0x11e3fa2c3fd1b849f626d173f27e1f73f54865b0c65a76ff4bd172109b2a55e47c8f996a90fe65a2d820a39f97c589fc54abc908954dc7c2bd52cb69c5c45925be89fa83252832d1463dca32fd1a2048b254f647d873505891a831474b3f95e0c135b0c9b378a0a6d7f332323dd1a58925a0ceede1b498d5caca82b523e136af0da4ad3e465fa8e3703)
(k 7 10 0x13561aa457845d35525cc0c2be2e15e8d819171464daa48b91990a2dfec1095095619626d0a32f8b936a35a64fc4cd3f69974237093ee7e34e2e6d5494d09b619172d1a62126d57a3429caf46ae606c514a45e12084cf67eb3058cf48d57c5c96c0e361372d13d26e5ab34845051a9ec5dfe1464a9ed11111319a73d22e52cf781a3572b5)))))
(br 134
(br 132
(br 98
(k 6 10 0x8f2355e2bcbf81822e5a81a8c948e2af9f82c69ed32a6626d12369852e4b3f57857c8c52d5f3f819ec25a58d1c519633f5784b535a7c0d6a4d52f1364bd174713645cfd52cf)
(br 90
(k 6 10 0x9a936970b34d99ea90f645966698cf28cb13988d2c49b4babc679ee1827325d2a34c679cca927a305369735af44ba7a4f696cb14615f234fccf32891d7d471834f4fd3703)
(k 7 11 0xc13b9169b1163aaa4b715e81c9425c7b5787b48e061dccb07b9fa46af247034ca4a60cd4175523dc549a61ed8e44d826b2fe6a4fd2f07b5798ebf92af4698c1398c1548c7304b71369296e1fec145aa453e46d3968d31827318e4d58269a5d7a53c328ee4d96e7f0c15bafe0695)))
(br 129
(br 144
(k 5 8 0x14d29b2524abd13b5b92530d5269a169524a589862772530cc14d94785a949ba7642d1247d36b5)
(k 7 11 0xf65ea7e28c7ba78a5314579469d0ee0d69928d7ea9a589d84cd2d3b5f8cf2969ea914a9d7bcb41324a9472333cca2b2972cd3613f0f74fa0c8ca3a6e9fca49f8cf2969f25b493f53c518a5a7d2c4d4d344bde5ab526a1364b69e7d0a36797f314a9294b54a47d2321634d0b44937292972d2967bcd56ac1))
(br 123
(k 7 11 0xc515b9a9356987722d8a9d14d4ed2b2114a4eda69ab044d58233cc12953f31cb33082db5b5865b354bad42d6424bd41166c352c62c6ca5a5a5a98acb248519dc44cef4b096b0d4a2d566ab1671b1333bb2cea1ac6296a16ab1908532fe5a6313125c65946a533e5a909de76255212d4b30c31462e91f4f96a42a525e8db3d16a9)
(br 105
(k 7 10 0x9d8af2f6b2b512ac1123a78b19f860a54458c2b59e85d29eb09249fc94b527e53cee4baa44a96ac1a5cb43a93f4ce9a5353f92854bed255e82c4a97dcfc4b9522e4f658986ff0774bc7d2a4fd253056b21)
(k 7 10 0x254a50de3fcec4a94a8b0bf4a8e6b71165756a2968b52c2c5792d25e5e3057e2d4978caa78a52557e75495524cd4b1f73f0ee496972f266294b54969648d567dd7ca592f13260abc2cc96a964abfa3c2e42c7)))))
(br 98
(br 129
(k 7 9 0x61aa43d87b1465f918a367ad4275ee2bccf518a32164ca757f0917a246839fda62545eafca34e8bd0c35fa75521372333d075ac945f8bf28c7b34d4b948a326cbf8d83da8c5eafc46986083368eeaf3dbdd3b2d)
(k 7 10 0x2d4a920e52c51963079f97b2d1464585ad046d295562a422d573f5e845a7428cc3359962946d0da5aa833f558cf45aa66af717a16a51aac6d1fecf15624abf57af65a8b8af0ab9693a2ac853699ea913a23da63dc9fa4abf57af66b09))
(br 94
(br 150
(br 99
(k 6 10 0x13f14a549ac22cfe50912294a916a8935c841d5263051622cba12eb52a4d71314a848ab22c5494a295126bb68b514a55a14a93ebdc42845a95821bc8b4e855c1c895aa540e2852a4de1ed3225612bf)
(k 7 10 0x52d134bc4aa661f56b2113a485fe3fd2a44c9508b4bc844b9564bd373f5a84ead4bf57c2415e5ac6c4aa76422a44188326d5e9d5fc0c4467e4247b42c4ec944dad43fd3f5496a449ae421565ad2c25e3e7fa7f214ab4c7f845a7e855581f50a52c6cab5788b143091fe4fc8b55db445835cfd567d08b47956a5548155091acd4a51a6954e8971169fa3c7facc1ee7e45aad6af7))
(br 146
(k 7 11 0xc781afc40d7ea91a681ad413a9b2fd4a6795e41ccf13aa55a854cbc24d4b0b16a318fe2957e7b63852e170713f4e9eda7210852469d578956993f4bc97a064be7e6b07f9f8839fd3f81a556a0a935c1c2556a4e9ed8f09)
(br 123
(k 6 10 0x32855c7cd65f8cfaeaa48c93f8f87b919230a555c7ea2b514e1ee6e1ed8ec10f631e5f210af3d91653493a15562cc7b19e8b2ae6e41d23304919ed8f09)
(k 7 10 0x26e9fbec35a2f2f1ec3f95e214995fc2c1f66b1ed0b90b4c858c10f685c852a31c1850a4ca7431e624da42a95fc0c52d6a4585593b212d55e3058e1039bb04609039b956b50fe47b4c3d8a947982c735847b4c1fe6ec120e4793f23cf64c90b60b1d2a4dc4e87b4c91359cb942abc3d87b4cb1d7f09))))
(br 150
(br 129
(k 6 11 0x52c93a86a3a7e41e42226961f465c1c4a8fa8914351e429b2bca44b93652c6c2247b11257b4cda1464d9ec4d96ed34aa74a78449ed5ec7)
(k 7 10 0x1cc4b9564d96e69cfc6795e2bccf136ff4b8ab0fb1b136ff42a2c32dee3fc9b9087bb3d1641c9b3dc83b4e7ea907d1536d46ca0aaca38ab9fbfdee2ac2a4979fbfe12b309523d5225f194b95e41c892c4a7a0e4b10b2c6321ae0e44a950a3de2223685cbd1312a4b90647ac64ec7))
(k 5 7 0x2a4c70a35998e2a4b365c2426eba2e467c245cd751a26c26d2b2329490c1d3b03))))))))))
(br 122
(br 96
(br 99
(br 88
(br 95
(k 7 11 0x4ccb54b48b8faa922ef927685a67193ec9ba661265aa67199d91785c0c1519bc456a7d8b53ec7dc3498a5e9bd763245d671b0f92a49993b49c64fa50c20e77195a9f72110b3d8c542c920fa85cb5f309)
(br 90
(k 7 9 0xa4a4f1d4b4a48bd4490b316365245ea264f1113f2c8f229c97448456b2fb11311a185297a2563b4928e8ea264f21292a0897a5c49d06af24c242455e18c830f64ed0689538a53fd2e04742a9c4cd159da0d3f19)
(br 125
(k 7 12 0x1331ec4b58a2769bcb5270a535ccd969f0939fcc63993749cf6a714e1f66626e8962a8c5193e27ca3909e414b274f86b1fd3351e7e50c90aa4a3c65fe97107ac84faa62224f4715e205114fcce1249c274fe2053f5524e1fc9f9998c2053e2055e51d113fcfe2a83)
(k 6 11 0x2bcf917c8ba12cb0fa53cec939274be1625e7faa47f9fd0b618538a561a132f0f64ed4eff8ca5c26f514ec4bc6c52d3baf92e41c86327c90b6188c927465074742e1305))))
(br 82
(br 128
(k 6 12 0x51996a921665be43c9f2c30cb9992f53c648b92f858f90fe629fa90cdc7c8f23150e29e43194583ca5c8b61a8429c8725e6b8c845c74f2b516a61a37052163590b28e2e4b56abf)
(br 98
(k 7 10 0x4dca714e232fd9ba2c4e66e1bc7b1193e4de9315945c6d4f0504fce60a56c3cccd46fb1193e50e1f288a1ca399939272a37d9114652d2173913e37c9c97c551642d1d09f3e64f0512749891359172f53b4c4de3222a938b90b4748da1719446664b5f6bf)
(br 133
(k 6 10 0x4dd4b4149b9a64b4d33ed2a0f930c0d1b2727cc9e0a9f093a5849ce60aaf0c329da6828a745496c9e7206b9994ed37c89d06b53c6c6594f158ccbc4cd0e3d91145d26bf)
(k 7 11 0xb53ec27cf99086b97c6486a22d31f28c838a4f214656a28df60ff9c88754c8486be41ae5f1969869c7454c85195fa7408b2e9fdf628e1fe7e97c85a60a75a8b528da669a48d33ecbf54854bec658fe4cd2653b4e7249ca122ebf0cb29e5e93b4c99a4efb7c8bf32c3e4e23e4fa9313b7c8f997a9e3315))))
(br 94
(br 130
(k 5 7 0xa71fc3dabc9f212930c32d4a7a589cad4a793857ce63701)
(br 74
(k 6 8 0x1fb012730b09d938fd52e2a3f493d2e0213f3752e16b510993844bf62a24f0985bec4367224f2f26a49a7e16225394262a2d493a7e02d3)
(br 144
(k 7 10 0x20ca124e8c912b524e7fbec8896a24d278c8ff7d9e449d6a7da3224da620c93ad4fb34cd69d097284fe3f5275391114b27c9d124ec9592c226827cc9e3227454942970fe44a7c448fa50a4da628454a0c359332ea247fa4ea77dc544f889698a75a87ea2d1b5092f27c4fa0c49b4c44ad4d701)
(k 6 11 0x15f0b21242c849fa26684a5cd701202538cb29c6b4b835d74274de3e94ef941c5632272610834e88c9754e274a7404d7275a86b1fa49cf30b08b3889d225961129f4189d35c55a72f))))
(br 97
(k 6 9 0x11923269c74f9222206323e51169a9c3ed521fc54b4c9cbed02256d327e518fd4abee224cdf3150f24aa0a4dc3ed024de22950799bc153e4165f0b137508a969a22275f225e4666e9cc6e0b01)
(br 130
(k 6 9 0x7cc9d032728cc6c84840ce6375b0a79c94d848f913993a36812375924cf30b0566bb3729f391395acfe3701)
(br 124
(k 6 8 0x83202a129c858bf0fe53bee2aad2324fca37d933242a7699153ed0b5fa7440a4e81887509f64bc22cfb4ea8da642497c557ec5)
(k 7 12 0x12142485b4d190fb96a8234d0b17e69c04f228445642fb44890b4cbf242fb549392fc3c8a754b4c9c8449531590bec40e6685c65024052d2d4d31422b5a64556a0ba7fc55f7211a6315f6a321662a02bf34c743ed8a34c99bec7da56ce2162d58a8c9f64fda71b085a55f669c5442e624050b9bbf6b22d4fb0f2d31a64ec3fd0d337dc564222a8d8fb99b144cd099bc2d7f11)))))))
(br 141
(br 88
(br 75
(k 7 13 0x6196a890a72fc5ebed2d2d4934917e2d65e998bd57c249097a869473fc5fc46921f75925b494dd44848b380c9c4461a23e9b819054b5670b0af2647fd2606525662cd2d2fe1a25e631124092f31d6431c057b1921a26df6435864747d91f2432f3fd872d4a87da241f755465029b5e895a7f332cc3fb0d3aa9)
(br 95
(k 6 9 0x9f07da49558ba0616c4896a734f96d2dc5bc243fa652a13a4a83f3e9cc4347d2767e8b9fd529b0b60f254c5c9fc24feb3)
(k 7 10 0xa344501484c321a9097a9914e245334f8c32a29b3f89fa6d5e2128cc3490a1a9faa5463fc911fc538fe9b21a14e3fd4552a31514dabc2f8ff2669bc46a29f3cbec5785256e7d5192b15f0345d4e29caf0fe57a6c4dd3f3f936b74a83fa9c1ed514dabd7a5249521ac528c578fe27eb739a6d3eb5)))
(br 94
(br 130
(k 6 9 0x113214644f95e53cfe8ca130b15e398a11e5161fea7ce49ac24fe4251927a5455f395a89790a9c4e56a1a63fce5322724ed374cd749bb0e4301)
(br 105
(k 6 9 0x4042a53a80c852f0fe9513a48444cbc9a142c3272acccd094a89580a5c264d64752ab71122770190861a24f21098a9fc891339c933aca742667e9089b14273acc052a9f)
(br 125
(k 5 7 0x9525e13e979092a9d1fe5bc4f978544c72f4b9164bd5ea7)
(br 90
(k 7 11 0x166425194da745b9fa8ca9c4d859a56972328b53cbc27d3f80a3e25c9ba029b1093fa9cb71014d92791a7e7a27ca71013793e97979ac6194b5991209ea7d2f9ba968b539e44d927222fd42d2e1fc8b53909484b5c05594453e5b89ec9cb791880bf457c2c85ade9695)
(k 7 10 0x11525ea725e54884a552f93c041864cd3b4fc06422249d06b90c04a797c6422c9730d3a22c39a7c978088b25d4e4051913e53916425213f52f37979370fe4b93745a9cf22743f9faa730c8b2025387f59c8d2aa1)))))
(br 82
(br 128
(k 5 9 0x8525d3e3f49d16b1d23305459532111622d6a5fc5c4dd197e93d368bfa68972fd3b03)
(br 83
(k 7 11 0x414fb95a54414fbaca7c4aa5caf04fc14fe1e5052552e9b079414fe2552ec3105a7a3e25c9093e5e4e5211214e65f2b4a8630d71f8181d81d9e6a29b076634fb4c88a429c825d399ec452152d6a18a21ac53cce60a2bdf63fc869f72f0c54ce6e7da7e328b)
(k 7 11 0x4f9024ac5d390d23ec811869527cf34908ea55f65faa45f8c34f8bf2b28297f1981a2e27c6997e82c35173fc2c698b728c51cde7212e61947378c890aa46996a7d8b5416b6475339bce485a67194d84cd36a9146990d34c9524fc844fc657e9d1464583fa6c20a9f9ba2d422bc5255e1ad054fa2c549194461aa37d85650e7da7da6232524ef0d40c4d90ea922240a2e7da7d7ec5)))
(br 76
(br 128
(k 6 9 0x1fb3f2465fc5c4bcff96890d654245c91c0c919fa4dd6f215a8971fc4b9ed7e0de5fc0c1cd3e7fa7f2169c74464d328f2d16e69c7469a764305)
(br 98
(k 6 10 0x105539e4a10b7458a4c452f26e3f8e7591399fc153eb521a414f240c86a929f5a90350a8c29c3ea7ea35489acbca34153ed30a93f8a9698194f69f2a546bf)
(k 7 11 0x4dc8ca5a7ea5c7ead44ab4c4b643050a35f921828bf99a747e92e7d890a7da60b32a52f191217eb4c2449b9b63290c163e2cc4fa06919faa10958b8734fbec9c9031433584c144e51f818143099adbc424da7ed653ed39ea9c13798c5d031173f88b9cc8b9ba55424456a27c3793f03699171fb354457e1374f6128cc0c3f96a29d2e8cc360b0b)))
(br 97
(k 7 11 0xa72748593a3f509212651471953b4c598ff5490b40480cdd4212b1512a51aa5f6153016989d2242767224281a9cf228d52d33ed031d14e42d6a8c84fd2a7f29df6224a72a49f83ca9c899ea429f69c44424da04fcdeb29fc85198f836cdd0d4d6164de0305)
(br 91
(k 7 10 0xd2a30958a98afb14e28d024a93eb51524fb4c4a93e8598abf04fa9c7d94e956989d25480aa57e2fc449392a4faa30a33aa554205fa153e4352122aa3242a7459a4116a728e921ac9528e72815ac7480840b1429d8a80c64315f6894253e4dc9bc649ea6f090af4dd4f9cc361705)
(br 130
(k 6 8 0x1391a61bcd39ac2453869a9e221a6a78cc7c2050d3cc2c29cb590c043ed12102a78c8fb29cb51125089d5a9742de6b56d6a819c93d0a1adcd612c5)
(br 136
(k 6 9 0x9bcaca89fa6998b3f26e102c55a8c57dc5c26b37508a7698a70ca50b15f614953975090fd539494358a695acf4285233ec8fb4d4f2111742cea2a44fe665a8fb2d4e685292912058abf)
(k 7 10 0x243553f54ed31094e91962afc859212560244879a48bf485522fc549fafb4849197e69c06b2284d313afb18abf142699f64fc795ace4698d33ed4f2110a2fd3b0134862afc2a47953b4c486aa3cbec4e835b14799cad5031d)))))))))
(br 127
(br 129
(br 140
(k 6 9 0x9382cac8286128e6e9b146a717b1504ca6d7e265460ce51a9e0ac505396b053d92b32c8b8e84bcad86cf18619d4e2445b26d7e30ca74b851d056ab1)
(k 7 11 0x54d2c54ac45188fa652aa122a8fb4c09da6e66b13089b294cf37932bf18a4759e2663f05067c74509a62dd6b15a58992948ea844dad5464760b391425a8fd2a452a6d3a143354144cd052b8f8a0a8e2a2fc54a5c54a94a487da88bf549e5622dc5fbf59f21))
(br 105
(k 7 10 0x10147c4651f9a91f405338eaa447e0b0d23efd0a4a8e3a88897c661a272954bd7b1512e27c52aaa8b9c8a54fd522f49917a4c986771419d9369f8f897a669fc747daf45267e504a0d267613f5b2834999c462a27c31b0c5a9870513330d524dd3f153334cc7427699a2c44ad4c3b48c33baf60321)
(k 7 11 0xb513efb1334654b5a84754a5ed2c26ca99fc85f68b26627c8b0fb45d2e1a22c458fb54cce420fe67ad4fb1212f44d9434a97ab17dd242c5f6a99fa5c246a5ce5195a82567e59a6c53a5aa9163194b9112048ba957e2c5174cc0f27f31692445533f7da8c90915458995184859e8aa2c9ba96a35a84cd17529334b5f82a6671d454a0a3a8fa2a4759f211379097f1104dd7acfa5c652efd)))
(br 134
(br 105
(br 82
(br 98
(k 6 9 0x9f3f8f94398427f495f92d4e5331f33f4f8f93fbec1b48704f97a06327c89ca04f93ca9c29e9e20a9f9f87cc565e8b)
(k 7 12 0x12d29a2674d9c933267237cc5429e97c55163f49da7f157d85f1bc9f1f33f0613c9f27f22a4999a4c9088fa67350459f56b1d107059c897c2c2aaab8de8b97853e5e832fd3f332425fa0a51c7e322fd2f25f331194b667157ca748ea229092f222979e69241482a222063a4bcfb8a9e67253d1f22b2f8c89ecbdf2a7))
(k 7 11 0x424fd27a5a854a76431d0b58fa4311272504a72d60690c14848953149d9985398a4e92b3313f4e92aa38abe423f054491d414f94e90523f1107f9ba5e4851114690d05198fa04f953b0c41512849f2147238a8414f94a97e4d3f6160a990c4440e33058fadc27c958a89b27c4d9f44ce5e47e42a94487ea671f09e9e53e7e84fa7f41908951e4ff154991f3f49785ace4f94ac5454c853abd))
(br 129
(br 130
(k 5 7 0x29c8918a2fd4f85a646789b8fc8467a173925651d8a679470c337859414d485cde3f19)
(br 95
(k 6 9 0x5051d24c8eb1424d8a4cd525bac419e995b8996293354915146c533c2d4419f4b6b18ccec4e84ccd51d62899424b5132504c33358a6c0a541d3c5886129b6952cde330b)
(k 7 11 0x2642955f4b057a3a7647cbda0c8427ed6528cf2bcfa33ca35394b5b8cf9dac44d4fa4749f2c552216b19691542ccf14190c7c678a78fac6329707e9634790867c6467a2a8f92384a32bd067cee32b1a690b12a4551f90822d2ab79eaf491a168c93f18d6eb1a09391464ed3358c663ab5)))
(br 126
(k 7 11 0x97abca30a36294a22b210ff4b5e88cccc51cde22b52222227f19e242a54453f3f45849ccca544546223332233f1335e94b2f57bec998a923e27e664665ea32bd4a2a48fa66a5a8caf4cafc4cd0b4d53229719528283338ccbc9d867a6467bee5e4543c91293a0c857a4fc27e6e2deb3a7df68ccce2297)
(br 132
(k 7 12 0xbf0a38c97ecf26616a8b1065fa8d8a28c4ea5cbf9aa6425f334587d2a44ce5f194b8af2428a9533f097978a73592a12f2f8c953337d835ccd150d7192dd6abd1462bd6a5f8bf464a94b8a317e5aabca692d2fe8e4b4bf91a5cc5248a5ad41cc635aabd6eb11529a84ce5a54ac6460972bc7fa5cac9fc8c1fcca2895248d4162ccdf645c6289128c7f8ac8d7ef9)
(br 124
(k 7 9 0x14b052cbd17330a5aba8ca0986998a0cbc1975597cce3213f33152a791a5c216af28cfa244a38bafc0f3174fd5e48c95d2c27e473f3f89fc8d460fe9f0255029f41abc5494162cfc4a818e927f58d1e66fb)
(k 7 11 0x8b1f52d5a8972bc85a2ca37dce42fc45cbd5e51c64908fb998b7918bf3ed524bc3193f3323e0a54194e5acee5ea325e998b595abe32b115212344a6cb7057c2cb7a5ce56a12e3c953330a99fc85f64bc27d4b4bcb199a5c90933588a7a66cf97abe32bd))))))
(br 155
(br 129
(br 143
(k 6 9 0x4144c962409e49c8b5186a38c86b19c4f90a94fd09e51be4588998296a574aed5cacad4f227a9ca335d244b55285ad65fb0b)
(br 133
(k 6 11 0x264fd16a2d34b8c91982a942d52d3c8b51b4812754a7e91923296ad562202a53f480ad5179e90946429c997ca128ca448cad60a9f14a49852a0c9e264596665aa9430a0632bf)
(k 7 9 0x24227e32a51862f9214faf42f93ef90fd9e8fd465212468b8d390cf53ea70cb20a2dd6b3d4f8934ec6b2669b5fac4426462c4f98b9053e4b120a9f27635936bf8cb1416a3daf4c323226e42f937890a2c90a4673035ad4a7276433b4f8a53e4b14ec1954a22f3d589177ca6d7f01)))
(br 105
(k 7 12 0x4f61288861a950120251c9c8fa22fd1114f58a80a17099aa7c24f358592d4760288880a16405473584aa48489ea7c2b53f1f8888b2a4c327c4fc7603210fd8f89f0fe4fc2497bf61623e27e4e9527e2765d4fc8602bd090c449ec254e13d4fc258a13f278084f97f2d01b5063d8e6954fc9e16f9)
(br 126
(br 94
(k 6 9 0x14223a9513e67c85173310ba585ab3d1f1170190c9c2b31124f094a9199789d27d1f0b2d2d338c89aa7427eb28984b3c2d59e4fc064297)
(k 7 10 0x5a9f6a3202999334067e0fb5291d0894bc456acf90a2c42d018e9116790b4054a2d48b2822784f8ba8c5088099ea35a9cd32951425f8fb2fe223ec972fd3214628d7f4f32d4aa912b3ee7e22ca309d8b919133218e92b0a17dc8622730a38e8fb284bf88aa44464297998a313584cf44466667a3e80c864e9f))
(br 159
(k 6 10 0x2c4f98bb14908c58b82859ef929ab193cf47d84baf44ebe43e4e6246bd246f94bac5362229f27af9628f92461fdf6b12fd53331425e9595356301)
(k 7 10 0x12119e8b4ac45d8a9e93580a8c0974fcf6225064208b5a91150a7c3fafe2e2429f33c9599e4853e971fd7a1469f123aa8b1319fc3f8cf51a8442d9e25ab12a50b4fa5df3331f25e96e27b5f22c80962633f84161658af44192b22c634b86350be59e444f92f54d4040e74d58a0b0b24224d7a82a9a22ca37c839916a19acf53f27)))))
(br 183
(br 129
(k 7 12 0x43946f91598e81bd7a8909dbf50665a66424b49ea4f4184ad47c8f98f8f98e9434cd4b4ee42bf15917e998e91d7cb4c27c6f8493d8ea3e47e43050529024393b4fad4b617c4163a85962cf2829a88b99959485059da7d0613b82a7da62954127cf921c4d617053789a833a96173312620c6b52cec85c7d7f19)
(br 105
(k 6 8 0x2557b150bd27cb78ec04296160a393a7e0227e33352324042460aa713e9513ea3938294de45a7e1f6954fcce2af9)
(br 126
(k 6 10 0x17f1d424216995fa133505ec256a8c9f61031951c5c8ba4e282a5ad4bf46546424c325e4d9966193c4bd1f4c986b316a8c9969f4b85565e9713e25d7b41475f721)
(k 7 11 0xbd5a9f73945c4da4e5b8b7a597e8c84f94b2714193c5d3f7dc842dcc328e7e1247f1164f53f33267194b97e09390c9ca309f3596227c934a947337dbe44be4209f5655545c8427d2e22df6f913e3fc5e664bc3edf33312e45854a4df72116b179f82f5064ba0a8b0fe4f8cf27d2ecb13d90845a54a77cbee4f09))))
(br 126
(k 5 7 0x48481ad447e42d32fc529f608399a957ea94245e8bd8191d5062f19)
(br 159
(k 6 8 0x4848fc14247054f9f30122e80a7248df30312e5a9a616abd9c85f9f6b11f6bd5488ba82bf14690a66d314648e421acb128e66fb7cc542dd4148c90bed7a24e90bed237c92710691b160b09)
(k 7 12 0x47c4fc9d1542493c5c1629b2a6669387da3e9f69c8427ccf909464757e47e0a28cbf416fe08b67c848f99ea329e67a3f0553851a7cbf0d6bd0d651841a657f1d808cf19f0565c0c49d3e3ed168b8fb24e27e67197c84f9530b21682c9c5491545893bed3f21042d3e8329e4e4bc4fccd198abe5a6a5)))))))))
(br 98
(br 105
(br 124
(br 132
(k 6 9 0xc71e4af0a3889116590d38aac27a7f539562ad2951a649892748cfa54495a5e27e47318683c97f315eaa494a6e05fcdd3e55cf4da1568728c98a529bafd1a31c4dd1e792fd7aa1)
(k 7 12 0xf282a0453a330311d63a1a42c3ea8d5642c53c1451c041e5053f98f034ece43688f6389f29cc797852a3c80a7d462fe06a910e5f8bf5494714f2327f2b27b270a6a9f6153cbcda4a427d4f234acfe1568109d23d7a2748f61880d3d567908128501a7a7e8712643a822bc45a7d024a49d50cbe662fc06ba7d45520e2a529d0214e8b50cbd8e2943ec8c558a94fc9c50cbd4715))
(br 128
(k 6 9 0xa309982cb44de470913226ac32657f0311b828bf50956c723a0bf96a3a990a39ab0e0e10361ca51136aa43f50912384a447ea648a90936aa57ebd)
(br 132
(k 6 9 0x17f3544447c14818439115fa7e6aa104fa8cbf88aa41fd1228c51a14919a907549054a606991161e4a8afd5218e47cbc5055e7918f0504991afd2231c419e491afd42bd)
(k 7 11 0x12f2fd7b312072318617e41a057b150c721b33408bf0fb97a166b4893313e8b30c96a666e264aba668120691418999f72f65a9463a0631cff3f430d7f039b87ecac52b1d0353a848a9fa5197e2d4fd4c89f11f0d18686cfc4f8c327c8927ebaa963614b3f8aa8c30d4a0fb4f9873f8aafd5311))))
(br 99
(br 88
(br 132
(k 6 9 0x1f2871f283a3c11af9434e2234bf2ad5b4720a2350d38a4c44893d060e234492862a14794bedf25d17e7c8f94687dc557b11)
(k 7 12 0x2acbf112fb1494348cd74f681ad43fd123ecb53d87da44a95292920e7d0f683ad6072d06108f42a9ca1057be42169f3b3e93b53a0e323e43e4faa9558a91334198420e327c9f57e2a446855a350229cab235fe2848f2eca4428ba51c811769b191498e91b115a9332932b0a720d02a39fe3194b1914e508a320d221f5532915e29241c9d339fbe5f715))
(br 124
(k 6 10 0xa31531914f0522ebf0af2a49da050621ca3509275593324e9fa8df610254ca420d532f5fc5428d56146fb156bf5485d2b424e0a5faf49b946829375faad4309)
(br 132
(k 6 8 0x20e5091335046ccd46244a15fc443da2250c14446b211aa15fa0aab22a5084f8de8b0de889ec9fa860a23c3da4449a857ebd)
(k 7 10 0x147391465fc54fd2068a85ebf4b51fb3125a7ea966e20a5ece451bf41e5faa51471553c643f4819fb4d455022252f106bf5e8a31573732d4a3ec55899a7ca57da8c7e8fb8aafe22a917e29cbf528bf5e887414bf0fd45a945faf4ae9fa2fe2aab508a32fc8aaac20c8accd7ebd10e5fa955301))))
(br 126
(k 7 11 0x2853f1119e444cf45a6446c8788a0281109404f2206a52f57eaf061a848988932528912653e112678a7a2c5acfd1b88a661a264528a533d330181a8c30d4230cab988a5808b5284fb978559872915711156a54391d2648b8fb9fc440cb117d8c32031755a9546262bd20288c5428e6e2450626f1b1f73f8889f9567580a957ea9)
(br 129
(br 90
(k 6 10 0x23a5349cb3e0aa10cf2a53219e9112936a860b0905fcb5322fd1a09d46e4696a663b0111586a3a4ad3719e2a51547cee9a969151238dc752d809492a50d848a714e18c8a92d1e51aa652b1)
(br 84
(k 6 10 0x3fcaf14aa312227c8f214b629546b11863fd46a1115419f22029f2c6660967f2148aaa2253157ca0c46d4aa38b8b115abd848529f28314a7ca8d3228c99a7e808f99ba6d86bf)
(k 7 10 0x82946a71461f4a7488519971729c20ccb8b94e9194ac42054a23446a85464b5624cd7f01133197231625197f298a8a314f5454f052fd3af904a5468d2f4bf2461ec95ca59f05489292164f92967c144ea52f9509232470d0913bca56309)))
(k 7 11 0x20e9926e9f905938588da8ac4636146b10db118ba7c2dc33d3f52ce219707a0a2d3258c34266222a30d58aa4869114153e548a92822751b828932367b5fa457a0a332d5afb2ad052a42dd3a2de5228cbf41556a17c896aa4bd27a99be49e953291115ec6ca5a461e4ba152fb2d4e21fc91a8cb50aba393f41246f942c3562af)))))
(br 105
(br 128
(br 95
(k 7 11 0xfe1f28f4e863be4c23f447a75865a88d9fe12a116a4fcf9909197e84bcdd2314940e9b1b84a443fe4248c358f73f8d8ff2744fc6c8dc248dbf52e42435a747ea1248e433713635c6e069911a4d9066188327c9726e6611f2530c994e8c74fc9b0c7988f99b8b59f8c74fe668f25cd6a9)
(br 74
(k 7 11 0x12347c828d7271252894282c6c7c93e504f937847c2d1661a74414d27c8f91bc8b30d3b2107f98e614484fcc3393e5431509f8d98e13e57c6cc628435a451f091230819fa467b0f64fcfea19c83da846b8484d8f635c8d074c92349d1b2caa091b9ec0d211325b8f73f44ad4a09154851f237095091b4c8184b5acc7ca6c6d12fd)
(k 7 10 0x509a45591247cff50933650ab8f889265fec33e48c9f23e49da4d423fc65a75324dc25e6a26e61acccd0944a7c224994e92222c8aa3c2249947c0c265373f5a8ab266c71fc46e8f1f0c34493212e6354bfc548b75acfe426b0d68d86f1f24e5128b2651b4e84c93944cfc9f93244c9d6a0d2495f2911868913f8d89da7e9f7fa664305)))
(br 138
(br 124
(k 6 10 0x38a233348499c34ab31c11f3331d51979254fd2f5f8ab0fb44b1e42a91263f88f1e42f8fe9524623c7f92a5e9fafd3a5584e8c32f14792afd8ea1)
(k 7 10 0x890338fe49bfe427927ebf0c73fe4211e9d5f8368f29308f3ca5e5fa764b1918e1fc833c97e24c959fd2b090ff23cda5a81429347cccb584823d8f099788144492a757e0e2811968b24a15c9f38a0c7f93397911292ff1fefb4f9868925e32c713ca4e42a9))
(br 133
(k 7 11 0x4bc81afc978751ad035faa43f57f1113a2a66e9290524a9d25ea993be4639474dc5fa84fe1269113e5fa84f62bcbf4bc509fc4a8a19e8a111e912065e754b8175113ca7cbf2aca397e97b1c54942488ea0eaa12464a88a3df24dc9ba373d13e8da5456e370509f8d91963cbd1309)
(k 7 10 0x9f916718ebfc918718ea6aa0c3430e6a30eb2a0c1c909424bc97c85f67ec642e92a83a1a41e42f91319089d5f81ecf3212647e941264a0ad44bb0e428988820f25264c34e888a7c5bad4c344c85531f))))
(br 99
(br 128
(br 95
(k 6 9 0x103052a46332112f4ce331508aa367b8cad4fd23242d19488ab50c248c86f12e961dc832669ba4556a9)
(br 130
(k 5 6 0x25e32b503d9fc4b9ad23391f25a88c94b7cc952321)
(k 7 11 0x1229f13a46522ab2d4619f29f9fe46d3ea10892752e4249cbf48591545a371950845a856b2f152a589112f65aa52e2749113e7faa5562663f66e93a7e89037a2481232a593cbd6a6b1222727e8fd84cdd4224e85a2250ce4a0c24388ab1edfa895aa54848a95582bdf32112fa6c249784192e8f93c563215281c751923297c548cc8454c95112225060e1563dabd0946e2a9fc9d6ab1)))
(br 88
(br 138
(k 7 12 0x1524fe222352f0f623d972784ad45a91154897c5d257c95b42e12bf09f9c5522448d122890e22bd12a98893b28f274cc274a941cfdf24c447cac47ccd3f2824088fa3c9e12fb25699a4e979fe1f48329d5e8d82be8e71174ff5a93a4bc97c24af12f1b31849cec52e4a426669582dc96374728e49c9c8da4e2129346cbd1f19)
(br 132
(k 7 11 0x2fcab04bab68292855a5e2222497a6cdc2a622fb4648ca6e559f62374d444ad24e8c9752e11e93bedf2414bf23692a352709756951a6a4b193dd1c1f6559ce8ea89479890524af9446924c68245cfb4644793e5fa67370af8ccbe9b0b)
(k 7 10 0x892a4ae8b51ec9994e97a8c6412eb5b4aa222e8e89d8cd45f3030fbac9268884492eb52fcfe4453125f073e64e12eb52fc226227fbed5213a2bd26f98c8cb0933ca327b1565aa24a8905938ad8c9529717e8c87b24e0a65be68f21)))
(br 138
(k 7 12 0x834884ec944ea0ca750841aa4f9152245f28d35c6449ca1a45f6126918c82255665a764ed2f274d7192769989da753f35bed52041bf53b1950c843ee129526697a4a09d92a4c49527095092f1264ec9442e4a2350b97a45f22749d9194ea0d52bf)
(k 7 11 0x8cc842acfb464f2f912f2543f9e5430925e0c6fb23227c897dbe4474f94bd969790aa4475f617f0317e25c4f986a590aa6321532111a54a332f15692afe124bc20e32559f7217ca749797e549052fe062fe2212548c14bf7c82244588939926a19b9310933c8ba978ccbc24d2e1b5420a1a3c95f3051f24dcf6244a149afe130b))))
(br 126
(br 84
(k 7 11 0x4c44766223c98bfe2b191f645632466032f1194dc27bed1223b373fd2e28498c64979554fbed3a09b44ad4972ac98c663e11b52ad44faae022acff23e5789d27e769793b7fc6413b274f8274898ed0d5e9fbee2b2122a22b19213310fe24b150c33341c853a46cab28e4fe6a6d11e46cce578653fa944266e8da5e02bf)
(k 7 12 0x404488974c91b4065f1924297897b3e12fb12f4ce328488dc0532bf0b311f3fe4297c544bafd3a2caa0c847dcbd4e454891320ff67c751321099b3d32bf88850a749094e891664ad2e4bd130b24e9792f4de42cf84867a644ba6e8dcbc19f3746d324dc7b13f33e6f1d449372b29fa42a4c6e5e6b0894e9561129d2acac93fa4c6e962249727e47516cf9ba543f888c65224fc4bcdc3f92f1b4cafe02b5))
(br 129
(br 90
(br 128
(k 6 11 0x11927e91a64a921233d234ca542a4d64da76bf232b11328489da83158c91924f092c48ea469390748e425893b5fa66c29d2325289d13a84a6e469fcdca590b9b8952fc4dac46b918b12fc9dd66331b)
(k 7 10 0x1422749f389e457a245792e3fa4e4da648f88b8a95958aa425e4244823cf2890ff45b3c2fe2a20c8b1ed9e9d5087b0f723242b4a5c9d93a57b3c5085d09e719d89d46cff92c556319093c1e8226e462853d5384957e9ea4492a9a29e82a18a82266f4d50616484494cbb0a445653aa16784353341137565322ecf48d826d1e3da866f4d137a6ab291c956309))
(br 84
(k 7 11 0xaf998a7b486d46c6429cc37f93b4f9194dc6f1329f47cff4b8f913a5963e3fe2a275f31919653c8cf32113232d1a1fe4f91e57a0c8f9fe47932978cac490826e4b0908330c866648448e424961333589174cca59339da0c4ed064dc962a30d1524a9bbe4a7a6f098589fa6a6b42d3b1329d2173711e3787c9c4c24ca6c9a8979bb0e02bf)
(k 6 8 0x2445897f0109b464bf4153af90f64d919869478dc849a8b14d880a54b146867c8448ac63213620e169d14753e1658c6e0a46c9a899a4a93a7c2d7f09)))
(br 87
(br 141
(k 7 13 0x7da469b17e0f67f2dd233ecbf46523151495a92f8c88982c2c7da0a88a4254a9c91892aa4995fc0409349918fb449234652b4bd3f4b892a3d5614d40a472f119416929090546657471f693925a8cfcf6b1)
(k 7 11 0xbfa59fc4ba2a8b9f30b152a712324d7f0123292833e5f194d905464a5a0b2585897a7f257d8549228f1527c8f67d917859e423522548f6415234d854c95f73fb0a74244a92251e1118aaa424d224094188c2cf22af2b11e23447aa69f3311e41a03271213e66627e4e107274ce2f6f58aac33d152833340891a66a8a3315488a733e424cd2b1534b09b2a666fb0cf4553f4cd3654c8c99c65630d))
(br 141
(k 7 11 0x17e244a1a59fc23d128bc2c12a92c552245c4d96f3f50a743c92150a9c5b88f27cd65fa5e2469798e428b80fe9991d944d96f599fc0448c7b4f87b1f6a5c55232a248e4b3f4782a3174fca5d262a8f2fcce2251548cfe4ac9f111a8cfd2eb1)
(br 147
(k 6 10 0x1528bb2c32d4b35c0422a91cbd52a729665897d2e92cf1962648f459668b8fb9f859c5c599064a94180cfec29d2462c69a27b0529658d359f3713e116892c51eab)
(k 7 11 0x29a479322ec5c224cf9bc45232464fccf9bc944da8447a0e4347d8a9a5a3e2a4659e07fa59f7152969bc04cf9fa2c9788ac36461fccf9087f23ccf95863204ab0c62648945a3c4593a31c8458932a6c3467cae6625e95c5480933210cf9bc444cd628a99e80c8e7e97))))))))))
(br 98
(br 126
(br 124
(br 105
(br 149
(k 7 12 0x990874eb0c4453217e49a228f0f74f911479091857f3750af450840b049ba853e4e5031264750288cdd32a70951f5021c5115eabc608810c2a14794b25e5fda53d949190cba59e61a1fc30a2250a3c5090260a7c81afe6ea52220de95af89ca555e4551d294934467eab0ab10aa7378c3264ab14f338faa50c350a142858649a751e2ad5eb9)
(br 140
(k 6 8 0x1822bca73cd3c52d1e4f97f370bd2ad1e4fccca3a6e27cbfa5865d64a310aaf99c5c435361825ca4ca12f696494429258aa4c42a2aa7030a94b940cce772f)
(k 7 11 0x14b2f2bb4f12681c75110af45666294bd978ab10aa3102609945e8af2f4cb529e42ad122bcab40d062f0d22e53c9340c81afe624149da069f90540e9f315c89f17a8588f2bc9b84d1c578f23f9374bccea513d8193d26e5e9325e9e89d2e69e1fc9f4f54fa5c5ca5a2a8ba0623c43926c71269d85afd4325)))
(br 95
(br 99
(k 6 9 0x2f4a51829314a131a5aa57a305266b14a1e4c1185327b13251c3062b2f2073749c2c9f9298b89310e49a84226124cc466eab)
(k 7 11 0x14147c61956a1047af68247e62958a0af455a85119b9310c3a5ca498a233781aa40a94da6441a7e6e0834cca42dcfa4187349cde06c109f9b89922a93226a14440a14ccdd36264a955c7e7e2268ba4c126ab8ba8696125a5cfca5cde06a3097a57415e895a4aa094288cfd56af))
(br 85
(br 87
(k 6 8 0x8193cf42a2a4c45ef3311993913286ba4ad2744c939ee89a84aa22e93a5465a564ac41c664ef727e42cf793c4d03411251433d2df41939131032b47e7f05)
(k 7 11 0x9ba56989bc8ca04bd284989428c94d82c7c1bd2a1134793f272273f4582063aa12b2a6cc49c90998a9b1126e23ec34de9b190a132d0224e9bd7cde44c194734fcc42666e47c6623417baa45b8ee20aa0892c144cd04bf3f4988f5088cccc7ba2653633270992791e132f74cd3f378883089f1727c20e67190a11867f058fa8c7b91714682c9c40a2220511859ef374f8f7444509028897e7ec7))
(br 130
(br 99
(k 7 11 0x465134dd1653a4aa5146498939ba6421c9f6585299d162649294c49ca65b0ca8ccdd26a112613b8cc54f740931126a15e9274951328e49c6532830a5cbe3a42e4e0a5a4d432724f4f079a588b93ab64a09397865a94bd24e6f4b22a93a073b8c82f4a197a2c9da964dd97192b6266f)
(br 96
(k 7 11 0x29e568f9bc29e4e8fa0c439264c91647c24e81a05164cc650647d2b2568c88b9ec9cdeb908b2d9031331f4192b1172723f0337ca45184f9971913f1f7b84f9a420d6e4f89f45a841bd3e1fc5356b399be561bd169393929024e9ea53789909ea74fc660737)
(k 7 11 0x29c9f13e61c7ca0af41bd3661a8424d039b8b924e7727f1f1724cc0d062e4c324cb750a8c23c9da091f2566f5c844d164654e92a0c9393b8f8a71ce5613665a771f44ea22de826f4084ad27848cb23e93c2d2b37adc47a9542af)))
(br 80
(k 7 12 0x1031864fa2697a2c29e5e4393a21d72c10cb2e55230d3af71135b88f52abc23e96a312f44e7608b5ed1ca513e44cde93a5843bdd96c71394d92f44c4d916f710e0ae2b49a2ea2c506ba9b7ba7d5240c9b065a2d72a50feb7111438734a88326dee9f6083f8bd37a4c87147458892ae8b85cbc9ca624493120a3256c4c295964951914a6745bdd8e17c7f2dd4737)
(k 7 14 0x47c2644bea2b93dd3e132408f33b53b1c2dcc24dc27d73331732788a8c8188f27c4f9411bc9f205274b32d8e26f134bd1627d4647c4dc4461b2deea915231c93a66b92a6223dc7b96c3da7502af0a724e7b8b62665d3de6e43a7d021d426dee43a055240c3dca38f8a381a7c934e851c0c9321c4994b81cdd3232c8fa8c65bdc28d3a32d4b28e6f032bd4ac1))))))
(br 96
(br 82
(br 140
(k 7 10 0x172948bb1712645b1c4988357c3432d724094b4cd2b5484587d41ae454a7465a06060fa9306b37a2d8f1d14e7d91653c9bd7465b4cbf24efb6388b0de2bd06a70a72be7a519372060b4f819ec3a90345d0d48822ecb53b4d0e275030fb9da230d418659ac40e0a6f26649b4c4de064461a8318e43a851618efb22e1ae06830cb43b4d029f)
(br 125
(k 6 12 0x45c8e91d96b1d0d18e2e4c78a895d24195465fcb5531114ba7857a2c0ff4b8ea5e85d3c57b2e2e0795791537a2ca30f6bf63a1a1fc67a2cc72bca314620d5f2f2fd5329)
(br 105
(k 6 10 0xb929eae87f29e36116b98ab1d0d13e2168ed3d1f5385fc2c85c75330322a414bf81c4465a2e46d1532c24e969f88b9797f2b638a5a9c8b4561a2648b29e0729)
(k 7 11 0xff4ac0c4c916c708b8b84fa56062569322294a2d8f3708b5ca2216c6f1974b94852cdf29093539274569f31638539162548b65ca45c847cf3370c73c9bc835391d42d333181c1431e521feac90d94c0c81a6e1d65aa999852cef0d10651aa441a3a85c0c4450b4996f574f6c74c91d11b4fc44a594ba790b86ca62ebf))))
(br 76
(br 129
(k 7 9 0x8ea7412b299ba8420d6e2326b4f8954d84fcdd46b509f9e885c752ad323659435a7e6e53e1626c8fa6f65152419270b9489b24c8d98f0b1069d8eafc10b4a9031f9489f2045f9143fc6fae95d4fcde324750b27c8f93e8e95985a566305)
(br 99
(k 7 10 0x22c7b0f64fa0c868d39887fa8ca996851becd30f74f90e832fe226907fb4c1ee36bf127a3bed46770e6418fb5187f105b2937a092b97d1d0b45a84465372328ed2d0b508262b937cae0a1cda628d7e93)
(k 7 12 0x46d294444466e94a36bf2623786f7d8732dd425a847e52a76991b5f8fb0d2b511621c9539a84bf236d324f114f9114a51b2fd532b0fb20c2fca18da6cfe1115fc6c5c93e54bed4625a49a22fb25288ad45ca851646c952044a8959689322c9f206934b1428fd75a7171467b8a09a5115a9112827f06927d528b027d2ca994a22a37d8a90a988bdca59522668d9dc93a08a988a8d7f0d)))
(br 79
(br 130
(k 6 8 0x84cc5192221bc7dc45725748f849ae62a818c89ba4d1114f93c2c7fbde132b0b926e5ca9e621b448d74538835aa063303)
(k 7 13 0x12b2b1125bc6c2561244952c71524252aff0f7399165496a28d2b31df628da628c73274a95f9a41746b3de328118e8695245d0310f33408f725483043916a98993d4a8a97bcdd4224495204508869ad221ccb94a91911639ae50337093a071940a0d6a4fd1b2362a67f132668d98e9527e06944dbca99ba66a37d88156486bdc3ed3720d12a36991516b03034d254246d0d21337489094a9cc41aa57f11))
(k 7 11 0x1a511474bf0af5a93d4bdf62d4bf12a54bee230d0f68e89ea2c9528d6a28c935f853a3b1908353cc60b0305cabe162bc9316a8b8e84ac442bd168c9112bdf6811030b1724e850c6d2a15f1940c762e15eb5296fb4461a17e6916a5fc2c5a97f1123252d6a5fc7495a329893185c1606b7))))
(br 84
(br 82
(br 140
(k 6 9 0x13e8b13ea331caf11f2bc7ba3eee28caf3de3a22d86ab13e9992f45c45a7d46579ee11e4fa8e06830f78e833c0d364dc75495463dc98c0d060ee9120d86bf)
(k 7 10 0x1314044acce99a2e23d17111298691d9f895ccd1730c8b88cb4a69334de3a5348198f1d98820cc381d2e52041ca6074b92899206c327eb8c965a2568e9acab27e99bdd1b10642cc73acb622bf03597f2d25a3c92d5f94b45c97cfccb290c7a4c760231d3f2569fa6f1b2369f99443a2627d4f09f32cfd4651c63d3c298933f5fcb622fb))
(br 103
(k 6 10 0x47452d0329045c65460d28b23646d173f9bc443c929237118688092f40ca5119fbec252a340d322624fe029b5e88cccc2172d7ba664dc96a6e6909fa7cc6370d40c0e6aa9d6362531b7dcfe22bf)
(br 68
(k 7 11 0x103190f750913455f63ec9b20d7f1113f84a624093f465310a6a93197ba063a23a1f682f71f63dcafb390950889abc3ea7d165d1ee7f895578a33ed7e1967d4c53e4254127c4f8ae27c767e7588aac6393e5789f4592f3dc4fc4d425049f9ff311415784fe834742d171321223b1922695a7f09a0bdd560af2273fa0c2457c45f645cfb26209689d0543092124255641c457ebd)
(k 7 12 0x84c048ccc4811f6c31ee3dcc350851cccc37d87ba7d0930c3ecd215996ccd093ed3e3ed873f55c44508fb2fe022acfb8888591b97865b1e26a12ac92a1261afe62bd2327da061734b2bd563ec1ee815597f018e88e8619173f98aac45c7d55843a8586bf25627cc39f97efb888f726c898c722e5e505ee22c40916c324f415584595f134bd0719057c6626fb26248a022149188afd7b15))))
(br 92
(br 105
(br 94
(k 7 10 0x1bc2569799d4ac30de42d2f5088b0db255283dd16a12959646d334fc8ccbc2862a0d66752cad868f0de06fa5c752a2631d42e0a2865e9311e50a123fd1f1873f9888f1ff313dc80a550a23c95cfd16ab20a5465eaf)
(k 7 12 0x217054748890b47503170f25a8f647e1622e230d04794f038290322e22254a7043c562e81a8502c327e2628f81881cc48193f63c45129908b9884990e5393f45a8440c65118b8a89e465cc4a7a5e40c651186861a3c45a9e061e422e56810f2a10cb4084790e45cbd431908b21d4265a064bd1d42c38c550349cc445c458ea5))
(br 90
(k 7 11 0x4440f72b88a54888af4461a23aaf8ba04257052567dc452a22e81a8502c31194091904540c560a1ad1f10b47d2b9ca4f4d25614f82cadf71588a7c285039491d80895cdc95bee222065598f1144a644c89510239a7c8ca368b8894b0818cc1606cf)
(br 130
(k 7 11 0x272bd1865288b2dcc3988c35083da64a527d06a30814453e45492b3e062048ca447d8913dc457aaf0fb88850c644fbee2a2042167922d4e508830de7b24d3abd2163da666244430a844a531459bc204a19488b126a7989e54ac7)
(k 7 11 0x28c2f66232c95a2d4ac711d8b9114faac29488c3423a9927c4589d4fa9507035185599f1119e43517a6a0422f4d3dd56bd578bd45449845d5d9ccbc476baf745a94888a321cf74c898a2b130d63dcbd7a8363c644c94a88911869114f89509f5192b4ac449591289a5e8127e2252a4065ebd5788127e4ed2b8ac449fa64226264ac894aaf422cde22ca34fa958efb))))
(br 128
(br 76
(k 7 10 0x4750253c9b88ad43b90212a7bb1e22ab1262368588afc6384fcbe4fb1d5625a88a06a315618485a22853db1d7e11b5faf5a7310309565fc345fc0d463ec9faac17b254c4c281afd8ea517e2325fc0d6acf)
(k 7 12 0xb717ecf1f628da633d6a2bc952928ca7d7f1109cabc4555f0d7d85662b0d187035fa94255f61264fcf6af5f89f9314fafda6bd0bf4762a4e5192fd4a25452d86a325252afe062fc7ba325fc444c6228eaac3eceea78ab0f29325e4fa2e320da3ca4d7ea56387b83dc6c30cdd7ed308b97865a3c1a52f4762a52a2dee4a88f212935fb1d7aa1))
(br 132
(br 103
(k 2 2 0x15ebd)
(br 68
(k 6 11 0x34c5b95695156adc5c27c938e89f8891124e8e8b52fe23491310e7115596a954cb1c07f93eab296bf5198e5ad05330d089cfd423ed5b578fb093d05118997ea163888cac85a0a88cc5a6bd)
(k 7 10 0xc70c75596aff24cbd0955a98f1121a2fd3e15f05368833ecbf5ea447b87f89f88ad52a5e827d8f051565198f110931ef1163af4daa1111698252bf51a661a44442d3f050ab2fcee4984aaacbf88a658e2b685c14bf08b97a16a126e8d9051e4bf27d2250b4d7b31)))
(br 136
(br 76
(k 7 13 0x13eab2949b8a7a6f1b5fc0c4fdf63fc4e4ef3f27e9f5589ba149bc0d7f0d22e8694911f8ea55031133dcbf488f722c5de6f1b40c71acc345661a4091d4aa267e25434a7caca2c8c97f0367ad45a97e21a6947556214bd1a5f62ac95afc2fcfefb3d88307bd05fe4fa16ab11b7ba1642e06bf988fb1feab206bf52b1c3ee7e5e9314de0622e81a048b98e81d244faf512272c70c79caf45fc0d4ad3)
(k 7 10 0x21cbf24e8da5427c45a9445aad2aaf17ed32722457ebd09f448d323630e52fb8a8bf27cd352c5c8291d30d4630cb55fc0c2f6265f8ab4767e13f052fc3489f8ebee2a2f43dd3e5ea9e6227c69a9c44d05938f744e728b1494a62a1fc4fa168b9cbed4ac7))
(k 7 10 0x46cf70ba7b97ed314a8dabc184af52c5c5f94628cbf14a519ec5197ec3948a32fe3a45461a8c4fabe0b030989fe49a7e0a2824fa3aab4095d4c89320a7ba2c1b52645cbc1bca74989bbdd171d1169f52b1c3fc3ccbc9bafcf769853941a3cc425e933c92f3dd16a51164ed4d4fa8220ca70d28b97c558ebd))))))))
(br 124
(br 132
(br 99
(br 130
(k 7 11 0xb2a4caf40ca78ab5f885abc479323daf68e40c81afd26b129ea3a7e5394f2fc2e92f4dcde79274a7a5e9ba7e26e8ba39b57aa1216818cb9184e8995ea4e4f311470ff3f91856b2c92af66e1bc9f2bc51e4abd93bec23d424bd9623d7a2ad7e4fd2f49d5b13)
(br 125
(k 6 9 0xa113e4fd5ea3056a7cbd2be4e15e88ab67f1311d0835e9432324a4ce3b114f8aecfd5eb128e455294d45ea2250c967ebf)
(br 95
(k 6 9 0x58a4c4de4abd0bd1375e95e49ac64a7b24aa1a2e26b3f898b1aaf5b27ef79192523a92af4934466eab26251e4a4966f0b)
(k 7 13 0x13ead4742f59622d5b2515e5e889a7c898f2bd106478ad475153fac48765c8c89a2a44e1a0ad06d56c951d88a7c7ba266f9b87b9bc51836b2d114fd627ba269f162495ee89abe46ab09ca5f1d8385ed1c46a620bd27c9321d972f508ab08791a5ecb58d3c28449ac69f0792855a244795665aa432c939b8af524cb91ac61ad3))))
(br 105
(br 134
(k 7 13 0x7f2142550a3dce2ab246428bf49a8caf11e5394657ae4a7893a59390c3999c6a224c4fb2cbd988174851c4de5793e2f51f3328e82a92824a891a57574291ac117e4f92b0da5189b28cf32fac8a7cac3c8da3f8d7172662bc9fa5cbc45cff374985fd4432e6f5d2af3111a2fc9b3cd2646b1)
(br 92
(k 6 10 0x7d2f46d559bc2f44694e50a14a999850b0c445ee4467aab36883a6eab51a3c51a0a4157a20b2b07d24e8f2514736cf562af)
(br 85
(k 6 9 0x125999c4549f4989b44c4f2bd1274ad373687bc7424d4288cf66651a3ca7a4e29f2349d179887ba0b7d959252ae659433527b119ba7caea0aaf)
(k 7 12 0x2644682d9e57a23495af62a0fe36cad331272f0b649c9e7a30c9797a499563aa10bd92a3aa9125474bd17b3d2569ed5d3e3dc31cf4bd1030c73d4ae4a8eac4fe4f4498ff1d0fe3695250c957e27cbf1173f97e45c55e57114fcf42c4fe5f8aeac4a110a2ac453f1d328a31864ca9ca911d0db2550af51f3709e9e47f539525181b57ea161849893a79fc81aaebf125aea7aa3abd6329))))
(br 96
(br 95
(k 5 7 0x91a8d0322251a07370a1a5aae55d5e1273781ca4264a5a4d465255f0d)
(k 7 11 0x26ca317286abc23535475729487ba74a30f74f946ad19e2b53e49cfe1169f1967f28e273d12a27def1d9ba848195e13e4589f2dce649c8d49d5e6e2845b93e53c0d3a12657a34206cf499034f8951268d5796d721729f284cb2be270513e6784dd3f3d13aa49fe4e27c19688a7cd68b23a2767a254a4ac61a7f998a12553320ab912aa093346c355e14249a227f2229f25286abd46fb))
(br 87
(k 7 10 0xa32275d21a5c9291370d5892923a46ae49d50895c550d1ef5d55c8c8686d51d5707ba5c356223a7113f8993f92d7556bf24e3693d1270d51833c38a4e5e91cfc5c8ab28d424f56327ae89d435112855afb06d2844aca5c94dab194816e56f71272dc2c2af2b7ba1661093588933dce21634f859b5562de3e96c3ea8d722c26122658656929c49ea4a3b96e24a4555a853b05)
(k 7 11 0x388a298aac49453973318297f0320a5597e2fcab28af45f937247254d8bf6781366e89a2c45b3cbf618452fd56a1067cdd42284b94de0a2233f26e5264645446d049e95b3788a7d5615723207375fa8c8ea6a4762213e47af646436824dc9ba4abd5f94148c55d5a11ebd9284f9fca38ecdd4213e5ea6b3724a4c4a5c953a55e52187359bafe06a9)))))
(br 138
(br 99
(br 125
(k 7 12 0x20ca1a2d3e57c9c0ad2ea2c6b4f9573f14a4e88c95aaf408cb4ec6589fa2d5ea5608af2ac8120c53e4e8b13e7f50c1419688ccc99aac444cb99a969e156854445595aa19fa1c5094a17234d522b5833b4453e224ab2955ea30fe08342b0499b4d3e14242a8c7f07d2b50a2aa8520d7a2145d2b5429f9f8284fe99d3c2a9028957ac427d024491a14a890ab9fa355e2257a27eab28d42bf)
(br 140
(br 147
(k 6 9 0x1130579f5622bca1529012846995e7d10a50a2d7b4b0d353906304d624ca6982a78294658cec28cb144d3e4cd5eab)
(k 7 13 0x26692af4a14e8bd459a68f1624d5235052589abc42d3b92afc51e260a185997439287b2ae46f72e62bca12f51634c45a8457982282a145c4e161166f15a5cda610abd41d6596494a6aa2931255897b5924aa59dcbc5f962359471824e962a79185599687998930c14989d5e9ac46906579425ea2c494a8982b94994f3b0a95e962508d3142609bd4a184c146b2e5f4f))
(br 95
(k 6 10 0x202898bd24cfb4117aa4a03170fa1566146855a0c5897a8f21ca51f55240c3dabc932743093a8d4093b1270b11a13a5540aad4325)
(k 7 10 0x182a324a7b14f58982cb11251858abd96a114f4fd0e444af4fd46266af4fd62495ee1119fd649fa4ea33dc2b67f13a0aac4999629c8b5095a08b5092f65994378bd27696918c193d3e0305141282b91eea106d508fa1ad1ab1a78b12f49d194266875597a24c49abc93a7d634f808304b197a766517a9d8a56088717a6b5c835a35634f035c5d1a17a6b154b9a0a261ad3))))
(br 105
(br 81
(k 6 9 0x22250ae458a6cbf1365fc047b88b2bc4ea7e4e4ee5f1917e57860a7d3a224af5cbec8b8fb4bc7dc5d5e4be770d)
(br 153
(k 7 12 0x14265a9c3caf449abc88aa4284c152ca423d4225695578792548711940a7e769d15e30cbd348a5a329d996c152c3430d1e4994e11ec32bd2a14288b0d0eb9222408a7a7f4927a40abccb3c865d3c88cfd0e4ac205012869f4932d2aab126658fb578cb86840a7c2aa3a19cfaaf5585393c49abd72b1)
(br 63
(k 5 7 0x9fc942c64a4fe1b2324a94a1a7dc5c5294e6193a53e522bcbd32e1b2b)
(br 54
(k 7 11 0x42c274b98b9119f8b99dc948b89f2ac9da7e9b92c8c4793e5f8b090a38d469e126bf27c61a3e7f2b12514f195c91713a5caf44651ecbb0865ac61b2f0b929f299d840e7b4f2761ae9f25918bf3dc388bf1868f5094940962162af23d734f95885a76a73ec4051e8b0a730d1f2b0a94789d52a7e4e4345c96195a1b4f0b95885550c965f69)
(k 5 9 0x4ed2b1f695d1c9da461564f9c4a3a84526c2811f6b195d3c5592b4792b5789ea56ab2753f27)))))
(br 96
(br 81
(k 6 9 0x1f51728415b1345c144194e3e81f51a932845cabd171922ebf14b8b89f0af86c8c49ca67e24ca12be4efb)
(k 7 11 0x2bc5b88357c6440c934eafc27d5f41206a7113499964190b4ad132d8b7106093b0a35729f0b985a2627494ac2b99596e0a8b09f4692b127539134ad169d8297e45c48e1a94cfd277d9fc5793e27d964353613b030813c962af13a0cb5286b5cd2d1a13aa50d6b9378529e44f9ad068b8c8a52742961a7921a9e8af95840abd36950cb434fe1cc465068157ac5f733))
(br 123
(br 81
(k 5 8 0x4d916a120c2853a4651f5cc145097323186bf089a229f9389f8f89f49646ab)
(k 7 12 0x20ca124695afc8f8b197a565fc3447847c64dab91024ad1622eae4ac95a2cf241495c9495a328b36aac36a1a197192e5422065ec94a0c357e4648c9b556a90bf27c9ea7eab40cbdb091f2f49dc0c8b8089b2acc322d4217a8fc1461afc67a84fe14a20d3e1c556af0e280af45591945a86d24ac9f2fc50a4641a9c4060a50a2c8fb0c0b71f4094247d13a0aaeae9d))
(k 6 10 0xb9a7a9c508f2589fc4d99733136a30a3a9d622c6664a4b91429d51c64958fe51c1436946bf09323caf33c94ac4a38c91713a94c9494b0d7ea9)))))
(br 123
(br 96
(br 134
(k 5 8 0x13313354a0c28d324e54f0514a09b54ccd3e09b4acd29f2954ed30c723e959fc9da8d32bf)
(k 7 13 0x4688d286733709927c508a326ca727e0620596a59b8a31069f5cc642fe3e89a3223ebf34c81c654a29cbf206a333c0d6a34c8aeb4d4e9f051c0eba4650240d3aa59b83e94b32d4b1963cd42657e699338c851c64d35c89caba99a6c31a8c31a9c2fc9bae94e99a7e6e0b63dc8c99a0ed34dca5a671963c7427c7f136329724ea8c8eb1d32081a054a6d28c4f90352a74b931d4f05))
(br 84
(br 134
(k 7 11 0x32e5f4b23e65a23331968f84f91e6588899c7d2ba889b23e65ae8888778fa8cc7a0937282446a3338caac9da3e157134ac5753337a8afc4f852a3c9f99865a3ca76394606f27c8f2163b3314f2ba888ca7d3b0a547b2ebad3)
(br 142
(k 6 10 0x223371139ba8440e6231e0ed3051aac4cb1d7e17265987074c43cc05a631d2f157338cd4413f33698d32fc4da866e1ac9b27eab918a1156bf898a3137a5b1c5791e47c433794b4fcce335d)
(k 7 9 0x1973731c67851cdd86a10c35691347ebabf222284cb8cb4c619193e9132831f4e89fc7c51c4c9b87d80a2719aeaac5e857a3e9d26663af55620ec76982ad7f1317a508c75f8ab2d2509b4c769c2c67956578ab31d335e8c726f3365c66bb25)))
(k 7 11 0xa19ba8c49432e6f1d50b1c27c4c880d75253ec8c86d054623b3724a8ec8d8eab23a4451d2bf3328d5620f1d63880aaca714e61ac61ad320204fa0606a70a730ce248e02bd08340a02af82842a06a72f5a6415254353117a57886d063e7115e48c2dd063e8109f28e3f0155826e4ae467b539054741be67254daf41bd1653946c315e2265b21680ccc92a3ac737aad429d)))
(br 129
(br 96
(k 7 13 0x236468ca8c31c9d4cafc99a3e5189f2bca30fa8ba36464a5175f9372e5296982954f290a32fcfa266cb06f0d69f999475d13e27cbf40da54b3708d4f82753e8351ae6333d1726385b28cb912632d1a41b1c9d8c8a727cc76984c91751a7441e76c75fc7402da7e9eb90b714a9f28ebb378c845adc42d724ea7cbf23ea328e85a6ec74c91f0d24f54a9d0a58ca3f3728c9db1d4f05)
(k 7 10 0xb169b1c8094229c50a0229ca19e9fcc76993724669a9c63cc431d0231d4325828a327a475471902054f3d3cb4c8c91f9a95728c4cb1e3abf18e29ea79185694e8107b63a66328fc16a29d08f2bd6227d465081ad26c747461a548eac5a633c20d3a9930c18f014ca2e61c757ea9))
(br 96
(k 6 9 0x1f72f15c931266f0a524c83cbcb18e88ca4e0ac722213a932fa8c4667a4cc4a9469d050d74818cb1e3a55c8ca8c8cb1e0a9f)
(k 7 11 0x474b12173d202a32173723ac726224a98c14e24f45794f054088bcccc71f68ba8d4214251cd4518af40c16024f48392f29e3280857a9e7a791179e9198ea8c38a0253c16a29d21688863897a842969f6931e164be335d92883a56808b128c35cbe335107dcbe3211e5793e1ad8e27d474b80d763aa9))))))
(br 129
(br 95
(br 77
(k 7 10 0x2d49f8b11a69f13abd91c2427e36232bd488792354d58c5434d1a0a146903356189109f91a6aa95e8849525a975626d06145ca8b0c479472521a5ea5a9954a944453e5283cad5624a51b4750d4c8849cc475293c8e6952529a9b51ac1)
(k 7 11 0xa322e2f4b1848b15aa0c4985b93e46ad44ea654611554c944e982991222a8c133e3ab541cec2d4b727ca52349bb0c3f92d474769951c6c23d8618ec1498b12bc5a53e52aa4b50a54ea1a4b66ec141c2c4249969884ac58e608489329f5a84ca3c36899609172654a835481229f528c1469844f91ab530c9b89f4ea65466b))
(br 105
(k 7 11 0x8f1fe3a990a727c7b22ee627cc33b8c383899305369508f31c9d9a8b531e3a11e9b5e89b6187b22a456e68ca2c4ee6e9b4fbdc12d48982774d94e48ca7c549321248e5a8a8b516b113d8b52530936a6cfe1220f739639f48aa9ca5a8f0908d254e6455064d89b3dad55e26d2d0b61324451d5acfd371b23216c7b0c6cba7b1c849115ac353eb1)
(br 90
(br 88
(k 6 9 0x2524dc8ca5a346784a4da9b91d742468c9f6b315182a5884ca44dd66470d27627c67a7f5922a83a069623d3b1373f91c742134732965445233d8c746d2308354c45ee08db3e9e83c8e972d)
(k 7 9 0xcf19e33d871d0994594b838994da5423acf30c566229f3a90d4744fd2d1a41d1d47c839fc2326b91a0e9f296cf4ca8c2665a2344691940a7c40b0c33d23488c743445a7612999a84dd253f20f4b30c4793f5cb3ca589b9189d96a663af7))
(br 80
(k 7 10 0x63a5aa530c539525798f1d2363d8c796a0e950a6c662a2528ec8e1296891a3b094552d63ac426e4688a2a18f11968305373731e6a1371b274c78ebdc619620c7a7c45ee27f7326b4f41e962c51d16c9d1874d04696c45d3636cf8c91d33c8d18e53ac499919114d447c6447a6e6ea3)
(k 7 11 0x1325ca747b8f75c85cc550958abc5b84dbdd3e25484ac4f7578cf2bc418d69f51b0457824e96af588a5a7427d3a9bb05465349ba8c4fb048e8c19a829c7e91a6a75ee15ecf13223cb92754a2a49b8992953ac14f99ea31154789f638c70db0b57896ca4c760ac4535525c98e304a59b8a6a3aa54ebdd0719)))))
(br 99
(br 138
(br 88
(k 7 12 0x41a7e4627e4e5b07dabc9f29e4697d343e8b586a1c4249f558a76989692d32a7df610a9f1968f5a8b526696bed095f92420d3e478834889121b390af7dae4ca28cab2d60e2d57e4e5274b5338c97c699565a8a934c88ad69e0a94267eab12a1f526d38392317b4715e8dd363217aa94257f250ba5e85ca32831065b212712329c8835cd34daa1)
(br 94
(k 6 9 0x8ca2c1ad3efb20c27497a2e0a4189506f478f69d69ae4698f755aa4978ab4bdee13e979763214d1285d3de868b83a843ed093d8ab5088da3cab29655a0d52bf)
(k 7 10 0xd3284358f622719458a1525f62fc5fd263a8114f7d96a368a92e8fb5fc445a888a442ea84b214ea10a74eb04d2204579967d12665a75730521220a88a9a6d09fa1e0a9d348858e89f0d3110ba40c7552ab1962e51632c8ca2c3d90e5189f47516657d91d558175169f12d45cbd1d5087b103192a57ea5)))
(br 132
(br 94
(k 6 9 0x32cab2469f8f712554afc4fd26b1969133dc50afe6a6d0d34893211f235897e7b0bf2ae5a1565fa766b07)
(k 7 11 0x2a41754254956284839d5831d1073044c5969d9a94124c2a646cb86828d425fb04858bf49996551431b8e87b96a7b41c51b04bf96a641266594250ccb8c97e6dae87f86d0ff36bed42152ff3acfc2e6a797f23369835d968bf2bb2341cae95234cbf4ab063a4e46993f7d9dc46da62bd562bdf74f0fb39afe1ab1))
(br 123
(k 7 11 0x111929199a8ab8394aa905c9625b10a7b222ab91a0eb505fcdd314be1a232a5196999a8a51064650a9f15d3d996998eb04575625297a34c55c8c5e92344d5652c666a34e1a4bc3d957232922ae1b1b82ce434cbf5e94a22c8e8d2ab116bd29542214910f27d2d56229445a447913a3cce47311d446622acbf91a0e854c855af44c53f92ac41ad3f55c1c2648755a95532d)
(br 141
(br 96
(k 6 10 0x86a2c3d87f0f68eabd16fb25a8ea84bf0f62d4a1458691f6699dc8ea854625aae9ed7e991f65a8b52657e29da63ec7fb4d46b12221f74d4465a254b5284bf8e93943496d760a9f)
(br 82
(k 5 7 0xfb93cb44b4af3c92d508af55ce45f87f97e7721d56a9)
(k 7 11 0x162d313aab132bf16213eb12d8b92a45f9529910a9c952b15185f9fe992149d2a45a93a429528755c8c5aa5a4e4a1829052a55625abf4157a09f9fad52d16a27e7225459646a6a165aab1253ea8d626d20a4c84cc157a2f45897a34e230d29e3c8bd4ec167217ebd0fa29a917dac41e562558855fa665a17f2d4744750a29eb157d742fd0b0d1274e5624750a4e51d88cfd6a7b)))
(k 7 10 0x98a0ebd2162653a5ecd49198242c919829f4e90b2729d5ec142accb9184ecfe0e2ba8ca0a9f60c743a9321531d13e50af460a0e43923246ff51a66961a5112325086f3ed52bd1f641cc185a657e48d2713ebd30483855a7465ad64624685d753f60a660a4c4c1129a7c8c85a4e416474926e91c34264b52a5564949928c49c9e96123117dcfd632d)))))
(br 105
(br 134
(br 96
(k 5 7 0x4d6128d17e7bc450513b4d9095f8bf54899bed093b8b525aa9032a4623394253eb1)
(k 7 11 0x8f9ec91882cb4d21ee7284a7c3dcbf2be5a1ee7b9c85fc8e12bd2126188f2bd7a0f73915f093bae49f894a465a22f3f08da45f66196a7b9c82547727e960ee4fd3cbf42c8e12b12523de222631b2470922227c87918fb9fcb562a9172468af2a57a276999338bdac3293b5f94d5645ad0454cee9e630c6535418b9e43c9525c8fb2e69a3ecb5accfd6315))
(br 139
(k 7 10 0x48cc113aa312317ec141d1a5ec2498836af6372520e52e1213aa32fc526369f2364cdfeb160c744f854b0c2a5465fa7e2223a9523aa4d2cbf4089527284a8cbf212c12e51a2e454afd7a2bc9f0f25f15e8897a53cbf26d431b28223b4154933a4bfc578da51ae56315)
(br 94
(k 7 10 0x26f09414488b14147fa36bf988ff2ac8289b7b97e8f91cb45f8630da42a7d620831f53eb113e47afd531515241646838a97b87bc8c549223dd3b079c8489524cc8c4c89d4895307969270ff7b97e9bc8d07848f72fca92e62b351325f892bdc2760b1b9c89109d4dd2258ce44dcff4893a999692d08dafcb1928bf24a7dac65a6d548b12a458ae47f0b92a5625fcce2b3f)
(br 84
(k 7 10 0x1029f1ee5a9464749d1ee5fcb53228cbf61c1c91a160ea2e9dd86262f709b7ba053e6d0de7f9465f8bf3dca33fc9d4fb044b6520d32d88a3a4d47f97e2fd832d475320f72fe2b3515b3ecf72fe5b1117e22d831d4f85a9b43ea9b150fb88911948929b556445ff2d16a60c75633f)
(k 6 8 0xda7fc54468da5fc24b525a8c9239ca129125a8491d5a93a2ac85244b50f665a7646991ee9391d2352784896a65097f9390ee65a644cc653ac1)))))
(br 123
(br 134
(k 7 12 0x2740c388cb4daa913942515a09414d44c8c354c4454a965aa308dce52226429637394e84453e28cee9960c14318d6619564548a952cf458479533f15e424b69f19e8b2990910a9922a4dd9ea93286d454215054fb0536b509b27d6a13e52cb4b52b24fc543dc25222150914a9d08567ad5321e50926477131215324d6129f6083063a7713b2d504318277514b4b58897a6b1829b4fcdd52bf)
(br 94
(k 6 8 0x17f1b2e4ab17e558994f8849570714255c551626cbf212ab9fa7448d3733d3641ccf4593527d3f09f9a89f25b3f3693f22d4b3355836a664f884a3b379fa6c9a8849b4a599aad7ea9)
(br 84
(k 7 11 0x9f19f1d0b18a8992c65a8ead4889378e896a3b374dafc48d418fa22505118a8919feb11151fe6d34c4445a965a3fc96a963aab22a2658222d4a102cf26ec3508458da9f30c6193745996cf5a84749d4c94a619114b54b4ed3e6b27e4cd3e9b5f8692d4a693a9694d474adcb546444cb0eb2d5ac1c618694c498a053e6d0a38e88b61a955735)
(k 6 9 0x85039cb5155fa4484abc4697e2fc96aad329d23a8488d2752224667a0e6128440a1532b5099466ba849052d484afd1916a82a3216d1a9b7f82d85fa64b551ced3ac1))))
(br 132
(br 87
(k 7 10 0x10d1525192a20e952fcd31d12a5192341cc14744a97f158b9291eccf1464d5294a97ec186a343ee365591d8b852d82bf23697a7efb08a11ac1494b613f4f11a7738c8e1ab107dae52a11b91a34fb0daab5888506d4786d42aa44993f3da457ebd)
(k 7 9 0xff58cb43fc8b67c746199e33d32214a14fcd4509971704fa8d622347fa4622d9e990fe19546b1429970d050afe3a08b5a9465fc762e19e8b0d63f893cdd162d4bf1fe8d51a7e6a16e7f2528e96a5f8b727d1aa310a4d4cb4c93f2971d7da2e1ac1))
(k 7 10 0x4144920a6914719146ff0b54e882a2d1ab913e13abf3ed4a58aa42967da8dfe22c7da8d73170b94f91628c54afcfb528fb58c347d91d5f9110fe17eaf2854626efb2d5171d8b851a6488ad4272b1a692f8ea22fb2d2a88458ee4fa665a1174714f2dcec9ba7e27e9f110a51728da7abe73050b545c770b1444e69fa48a34c8b129423a7f1dd469954afe1b1b))))))))
(br 96
(br 126
(br 90
(br 128
(br 94
(k 7 11 0x2cc8b13a63a0c4d848d663220c7f4c8651114fc66264d45993731d064dd665e5d06526e1209f48d651111b31eb32f8c827e6e65464b326d321bc59a649b06346d0d67863cbcde97449aca787f3284bcdd360979b9ee3225f5913a63c74a589726e6f3544bdc565362b34f2b29b4c91d564a593793cd61213a5563663c748493518e6f979371165bc6cc78ed651295)
(br 82
(k 7 11 0x1271731504ca5c65d2e524e973210af4bc344e86b3795e46d0d27a8cae59f031214d66e8693a0f3112843d82cd65065641fcf4d7035ca7c1fd2e444a7c0caf2fcf6658af2974f242968b99a9941e54e35c6516c7)
(br 76
(k 6 10 0x5b919aca3e1068b67885d657e37c0c12f1b5985ca7cbf818836387b12e9186c4416645c849594825d3e9498f092e66a2369f2cc8c9125fb1c958ea844a8b34b97e27c9531df6af)
(k 7 11 0x2bd6e46d9e8b1429f13ec714b59851abd6f2910e51a365ca1a4a96e2e4c7619374744a98e9bd64206918d98f191224aa6ab94fc4419f292e6062e429937294461a2371d4443ea128b94b1f51d81ca457ae52a4a5114d5662e4950a59cc819ad73352325445fcd53d5cc453e8d))))
(br 140
(br 103
(k 7 9 0xa51970509bc16b22bd4a9f26e97a7612f99a2e5246d3322c99a769f88c3425e38a2d4e2ab271164bcdd0d41846ce6a72bca58b2cde4e8b0c645a5d12bd09ea059651d4f29645ca52d8d8949728b12f1b0b94a52ecb9388ea528b17a10f2947516cb998b929c9090e7b28c205464f9ac468b94353e4357a27c8d40a0e7703)
(br 123
(k 6 10 0x29a8895e7d0cb4e9361d5424bd2e444ff2bd32b3087528af4cb1c2069a8e88dc86b25794223749436229f15e1113da254e0ca4ea227b4f9360ca46c9d509ec810d61bd3665a252ebd)
(k 7 11 0x15e20cb959a64ac8af11b40eb29b25e46a5e3ebd0acc0d4a4c89f47c81a646598e1c44ceb3034fa9642206992961a2530d4ad1726627ce29b91f27d070304bc7cff61b2d0249caccbcac91a93c7c619598f93e97ccd7a9d10208b31d424553d81c1446d039e8819748799c453e2bccb10d57a2c2bd16c70838188aa2d429f529271274beb31515950445a7e422b2fb97ccd7aa7)))
(br 134
(br 148
(k 7 11 0x1f48967a2c4ccf74b94612a99a5c9fa5eaf7d82260657d0434d2b0b5b903296cb61a0447d035c8953f91f32d4b7b88b2556e28cfb1f63e8af5ca545c8a68b67a344592a2968b8bf639a5122fd033ec81d2d72990f728c65a5d039b8a37d90332e9625e8332c8ba9c4b9f625d039b8349fccb0d2a7a59f48199e27a97a966953ae5161c47d2fd8ea5)
(k 7 10 0x1a44babd03115a487d4acbf5ca943c9325052d44af43de8232ca7196f715e65916cf9a88912a1172d4ba74cf12ba5bdd7b090f733d32067a2cd27da484fa9ca88979e846cf69f5fb3d722f45ea3e8599e5f9cc1170b67a5c2fe1667c0d1311))
(br 92
(br 136
(k 5 9 0x1219ea7c2ce3e85a2420639cdcfb4fa9c5792e459050738da4e90cdcfb4fa06cf)
(k 7 12 0x8195c151d14e67cd44acad1169d4f881a9cc326ecf4092b42cf714e4ec7cc333e0a15e8fa240f6971ccb38fa069d33d322769f0c75093d818a140c81cad3d45a9c23e81a0d3e45b3c4acf64393d47c87206834f93d32d0345a754b21206146994152a4156614ec72066592f3fd4e8b12e5f8a140d6625c6f57a6469a96c3958af14a204a567a2c2bd9e9512e5397e57b1df729))
(br 86
(k 6 9 0xa4c743c86f348af3ec69c7d035909bc746998e3de6e69a4c440eb49859117bc243486988869c44859eec7a490b3de1252cd347cfb94b0c40884cd484a6e4de93114f840ca606cf)
(br 80
(k 7 11 0x994450911b4c89946e223dcb720a25e229f274889331b84853a9442532b307f425329594cf44453e4c90b5e899294898a7226427baf47d8a747e428989f5f9ef118d8a512b47532952ce5222d2f09f5f8bf7d8a589c549597f0b0c288bdd8f49)
(k 7 12 0x949a4cf222819038d833e426994a648195eb315e15f1740d6e67a042644cc6e2232d118482bd0385adcc322e3ea128d23e81839bed5e99948bd2644499f111354467a4451d16f0944a042f51229e1225c5bafc5bd639e91f33cbf44cdc67a2afb88c6c15ebd448bf4adee256bd8ab1c11d44a056e679032bd1d4cca69295)))))))
(br 130
(br 140
(br 124
(k 7 9 0x29652c70a7ca51a4f532b90c7143370d6b94c986f726e5c986cf19621c9124cde4b87331d7a1947b8659960737116b9276c752a9c9b90624440d734f33d1627ab94c850907271071f6188325c13d0625c831bc9b0310349d06bd12b3797a5ba854e9d)
(br 129
(k 6 10 0x4ca4c1734f3fd1661c54275729b9594f5871f0aea357252d3d61b3c8e87b679862b2834f9324749720d022055a15ecb27a40d3c8fc74c304f2e441996b29f5283da369bc7c98b3d7aa7)
(k 7 10 0x4bd372f493a529325e9bbdca5893ae852d7429d5e812f62a2e4c324e236bd4b9a6a78f849b1ca0a7c57af5ef2b1097b8fb8a9866787b1f64554e9f1968fb0d4a29cc31027fc54a0a6ef7045d2e6e8db3d7a2f47bd04539f62f5ee8f865a2d9e7b14e7d927679ee49e3e9f0715e9968fb0d3b21)))
(br 92
(br 78
(k 7 13 0x18632d3f2711f59cfc859ee8f91faf8b322c958e91f4ccac197598ab1c4189f85a3a20d4e47c46c758647d33031666391623445c2c65b0e6a3ec37b0d2b291261648ea565622ca119e4fb2e6b092068f8998483fd2e37cad1f6185ba84cb0cf4590b4553e937dc8453d5f1ef1d95841b0e3e42425eae93c4c20d864cc7e7af9)
(br 74
(k 7 11 0x28e7a9930c989847b9f63ed6e4451f2bc486aaaca17034ca242bb2b8e95e0df4f8aa162432f2531d14f94be437c2d32061458e657cac3e4a195bdc57c2e124a48ac85f69308322c658ee3e67a97619f6cf)
(k 7 10 0x29d092424862afb2067cb3c48b0c2129f449114a4fb13d95a6b094990367824f3d4a6129333df28d049e168fcd66212b47ec2f90a7959f7210fb29d3e206a724d1624d8f318a853be44ad26c71f233d968b9491109f53c0c2652625c8b53be67aa5)))
(br 86
(br 132
(k 5 8 0x4acf9197290de29e7f2bd7a4dd3123657cf53f0b1fe4f8bd95bdc98a6e9a890cdd315e9f2cf)
(k 7 12 0x262f7242cf0bd26e7fc0d114854e42cbda092b485f689098b3df649c47d0b93cde6a1ee85cc58e47c34cdd4123ec310b9389f25e6efb90d644ad0322cc73ed961974b0d353b1e9e296a1c0d9e222c740c59a071f0de53da72b3ed872909d0c78ac4d1640c9ec9c4f5ee24c739391f4de06639bc6599e49d7a3993a63a5d4e23e5b09d8f9bd86f9))
(br 152
(br 74
(k 7 10 0x8114e37af47ba170929647d0b938fb47cf79091f9fa073724e2648fb0e7e1a64bd5c4752665d2e5623e5fa64c381ca427e55e071d94a1247cf74cbfc5f94b7ba2a19d5902dc769e3fc859bd32932fe52c7)
(k 7 9 0x14e7b994ff0bf85b1c13b2731e167bc2430c539866d818a50da932fd8f291fe26b371eeff5989ba660633c9392725d32b319647cf79b9157fa7c33d164dd3227ccf12eff53c0d3a49d031cc19f4b4ba4e81cdc4252e6989981bfd7a89))
(k 7 15 0x266427cc7c46cb3848b314f034e88d93b09061c7e072914a424a5948a74248fb0d3af95093f40c4f9123ecbf4cc6c4fd32618538d32fc734c987574fd4b9587b0a78fc2cc381ca49f89309327e4e7bcdc9fca51b27eaba36af95c2448a124244f9971314f1f9b85395761a9f1f94be52b3d)))))
(br 82
(br 140
(br 123
(k 7 9 0x11b4a450cbc499973712f5391b27e6646ccb61c848d8639ec9f9b91b0be5ed2e5e15230c452999c342f463a4e9613f334dd364cd96f909d8e8af948f927cc228463a4caf3e849afc9b2841dd26b94c8931ec7c97a970c749b4d4f2b)
(br 103
(k 7 12 0xff11b458bd22c45b2d860652e516619f63ee775908b5c8fb8dd353f210fb32c4fa8c54a2a8b25e979982fd3e61d35110c315e8ba6cbe370d0bf5c8bf4e8a70b941a2d3e4cc203293e91d5ca2d1a27a8b28c65a5d8703)
(br 83
(k 7 9 0x13e8b31caf0f657893638fb13f3745a842770d5791d15ef909e9f81a0c7ca3e2233347c47e1a284659ba373d4f90d31c7c93e63a865ed304f908af242ff14257be4508ff4bd26c70c73fd4224297d94cabd2e89d22c8131d96187214f45e92b22cc749cbe1a97)
(br 78
(k 7 12 0x7da2f6f51c27d2e27cbf54ccc34e564fa2f1f28e26c9f28cbf17e97998978f9dc5489f90a2e45529868d3266971176998e4bafdf29312e25c8fa66c308b939a699a7d06bd17213f3330d2e1f4b96994f13345a7d060fb4f23b3345d7f0323a40d1746897618c324efb1599ec5c484d643ccd3ecb)
(k 7 12 0x18703484bd1164f86f27e066b0bf1169f81ae445b1c40d7e25ca997897253038f8af17e40d074f47d2f8a90314b86a2e22f4b81ca5157f92f2fc485334ba0677146a925e08d8ba1b4b455fe8b0fb4b9173ed4645a7d7252c958ff4de967d1c495a2e2a52b0ce3b97e0d71d37d2e9eb90ffa5b2c1f34f3ec548bc058e93)))))
(br 125
(br 148
(k 7 13 0x7f2be2b4f0938cf4bc044ae5e952e9972112b5252a19602274cf2569332d72a927a29e5e1fd7e5789d12a809fc93a79971727e1fca75784a9fe9e5943fd3d7ec711608b13a7797ccc638b63b8fe1dd3a4996d67cfd2e2fc3b8779995f2f548af48457afe2a31c8b0bf968ee65a74a711622d2e9326e45e16619fe970d)
(br 128
(k 6 11 0x11700d76597a5ca990c6c475529d1154762e27c93284cb90ae4152654592e4c53d4b62217297a6c34359214764e9b827d7a889943fd3cbf989472744b9166b1163d9fe5ac7)
(k 7 10 0x17b3f31c9999f1b127958bf63c2ca6c34ac8c78ec548690d2e53a9e88690d2e53b2f0756393a9ec9e1621aa91658d9725361a9767850b1d0d19650ae62b2127a0c30d31e1613d4bcfcb94344b93d45c6d9e2549fcc53d262c714e67ae62b11)))
(br 105
(br 134
(k 7 12 0x135454619692e69b2120614eb99e85fd24c3110c23287b98445a4c85a5ea73c830c5c49a2d1a22ca740c14e37a54f212a8b46a4ccba58a70c2254ad45a4ccb14f03b48a5c5c4192ac329e97a2e5b2913d95a2e4bc3c97e4ba4ccb94838a669d2969797f0b9693345d2f57e2af9)
(k 7 12 0x14ba797f2914e0cb3ca9c8aa55021965694f4bcbf50ca45f91b1563d248888bcddf294cf41968b4e822d432f5383ca54818798ec851117ef949ae49ea224b49ba0449bfe922069594829e43035cc7c3dcfe32d1f538f72751b18e5ec2e9618e9318ea72752e18f1146c27e6a9592f2fd8f0b3091f4a49d13d4769e8fa9e063fd5918e1fca724d0332d2b290c749996065acd3e06b918e256c75cd7e2b31))
(br 95
(br 139
(k 5 8 0x274869fc40d3a3fa8c2850d3fa6c8694657894a1a80d2d1563a0693)
(k 7 11 0x137296548936392d1274b86ca42e6569b92d86be495898bfe0640c23652938692b1849f06188aa494a2221b2985c0e6e12e9f1497fc0c80aa442e530d96ccc3fc85b1c8da0624d8f312373d4a8f940c85b1d423dc518937bbe44e90b49b1c67a17035c84fd3532aa48da3a4dd4f85c0c46cf6c7808a931c4ba4c85c0c4a4f949d2c4a4a5a3701b2a5e3d90331e167ccb61a99))
(br 150
(k 7 12 0x101203290ff1b12981bfc24cc385846e974f30e02c709320e1a2033709567a024fc6c67bfc32c9f80a742169793e6b8089e95a49499294bd3d67897aa433cff4bd164bcef293e53b0d998c743427c939fd8f0120246cff4a87f9f46586b3c4a4f98685d80a758697)
(k 6 9 0x1113e53e639fc27a9f5c93112f95ca58e9308b26cca63c04949f222ccb3291d40463ca52fa79214444b92f63a07299587b27c4453e8b2164fc0c81be67aa71969597a26cb97c83da9d3e24d8ef7))))))
(br 74
(br 125
(br 94
(k 6 10 0x10d2742dea5a24c7a4a1b0b222909318693152636cf12b26e9218f5944c542bcc71cd322368698e6f1369f2be124451d0b72be36638cb59065acc251301)
(br 136
(k 6 9 0x1478da66a70af2dc9f9985fd1d8f0b09f99a368b85ca7e7e27e9925a9f63c0499a361cc97908c31729f2a67ecf27e19e4f91b3318646cfd7251c6793f3f45e3627ea7b0d8f15)
(k 7 12 0x10d31d0b4248da1a9ea169909d9091b6785be4e63d261631cb94c62a2fc5c8e69925e9bc5c4f932c780c74658bf2bc8953d6e19e9319ecb10d8a99eaf408659fc578af24c49d3c57a24b98b8af86adc2be1acf468b733c518e62e47369a4c5fa9e24ca739a8422c939394939abd3329)))
(br 105
(br 94
(k 6 8 0x8593af90734f89f31def091598b9864cc7c3dd157c89acae130d13e2663e1266127489858792262b312124c91d5b88911b39a648ba6e8dc253f01)
(k 7 11 0x1090ee1bd7f0121647d872929222b498e839a4ccb8485254e94c0c94c7d864ac47e1661ca56e8116e505125c8b980893284f726b018487bab4a328495a0686ade528d053cdd3e4a49d5b8b729e935c87732c934561af916e1ccc746c5fca54224d724751b12913e5fcd5430b98863c2c50c5c475431b8088097214e7350cd496ca63e46c53ca427cbf98c2c98a3aaca531f2163791d4fc060699))
(br 95
(k 7 10 0x30a7c4753e27c9bc2d2930867c74de445293e9d48f897859097b88fc0d6e67be44063a5c888a53313081ce031d103a0cc4b93787f24c869f2cf3e90b2de128d13388a3e858a38d851b3c95a363dcc785986ba20c9b1dcaf548a316651a842ccb97b94621b294050b63a4e962528e9271f159476370133c4d90649c2e0699)
(br 80
(k 7 10 0x4a48d98f0b0c339a9e30c992f636194bd63c0494929619f25ea745e8f742d3214f113e451adc84af44590b4069e99328f92223dca77ca7c42e5240e227c91f9aa667a3dc9d05cd7533290b712653a7df288cf442cf727aa74c81ce4e81c2c4f612f74fcd44c9f221341474f999d565737)
(k 6 9 0x2227cccc1d4f985c2442d012766613e4e98f0b1170184af44444faf662234bd869f2cf11f598f94f8c73a91126a752f6020e6329fe3e61aa9679092a4bd3e53ac3)))))
(br 138
(br 125
(k 7 10 0x24288a7c88a5230d8e7523a57863a2ea34862281121548c7206529d09f2062e4c445ca61a4c51d1965197f2917f115494728cbf63a345393186850a25190818c95a50850c9d3f44b1d0d9086395f2714256845b1caf44cfe26bd)
(br 105
(k 7 10 0xb731c9f2528ca0421d7224e1a4cd2f8cbe440c8187fa8a6d02458146691463ca06931d03ca0693114fab41fe8b31c1e55a44a7e92948c71268b5c90d7ca344d834a629f449191fe793dd420ff909ef49564acc655abd)
(br 95
(k 6 7 0x19e2753e7507549917127414ebe494a327c9032369fa08832364b91b51a7e662367f106a918e8da7e2e8d)
(br 94
(k 7 9 0x13e7fa2c434ff4c5168d1131ff2f25ec34696c4065e505ee4847fa3663cbca0bdd426f10132e664cc44c9d2f4c51613aa1618814c49998e526375953a5c4cd2790a0647c4c64333266a5cbe1a49c4598653cbd8e83)
(k 7 10 0x2041d52e4cd03266931664f89f81926831478f8873dcde5ba853af909345a664cc99c0d9e3dd0332d861eeff292c712f499970d0cb7fc0e821ee6f2dca5891116b94fa4c57a064bd27458459f49b146832e4cb99b3df28d)))))
(br 154
(br 105
(k 7 11 0x26e9f4040fa44c35ee27e3e80a8cb9142989293e61a27c998092b1dc9347c7f8f95fc0c8f88781b0d729d17220681538f723ea3089a4afd3ead08928497ab61615b218f8a113e65808ad2130d405eebd)
(br 95
(k 7 11 0x7ca4c89216751125c9f225cc78589ea622261b41143097b884c34b980a3480a12425f29d0ea425f2cf03b95e679961a2cc418bf03216c744832a96f7508650cb0d80972152a59dc1f28da8d7280c0c5ca4d3a99)
(k 7 10 0x21313129a5a5e8989d33e130d089a758609f33caf32a2c18e51dccca7584c04484a38f8c747e262745eb1e0206d7bacc8f90322e024050e7b88b47cf756a7c2631f136424cb012e884d25017baf66ea1)))
(br 58
(br 170
(k 7 12 0x54c8450c248ba065e997191f2699f612f5ea76329ea9c5e89faf5039b97e142565a6bd9088dafc8bb4e2211d81bfc30ca75ec6e322b5f31f0bd4495a40cf95f88da22bd11d26f1156c85f60ff0a74bc6d7b2117a8e85fc46364c53b7fc0cf98cb3c81966222652fd5217e5bc74598bf4f953118d82fe421acbf54c753a224972b2466264665e5d1194e91d1a55213efb449ad7b01)
(br 140
(k 7 11 0x1031ee67be4458a12b54ebd2067c97a650999eea99591f2fe067cca446a56908cf13252cbf8099e8d8183ed4997c044f92ecf1165652ea712230ca74bbdd7b1b1ee3de56908cf818cf26e95bdd7aff11b21cbf3dd525e8388cabd9092110e5faa453906bd8191f12e5f9c493a6624e5283142a71034f99e5e8bf2848eab47d49cddf29d)
(k 6 9 0x13715259c6cff1ee7db1c216fb9088ecddeebd1668193b3d10b7ca528892d093a4b4cbf8e9371f32d8f929445f6ad2920fb948bf8dcfd5234c9ba36bf818fb3dc2253f7d8a12258e29cfb9bc857b01)))
(k 7 11 0x977cb3c2fe069d0a9a088bc44f98f8549731180889a32f967a34284fb404d23ec80a5e263e5014665e3ec69c7d1927825d3254c34894644c8d297c04d612f20c7b4ec6422469a66422663301ac91926e8c9a71f13340e3244d3746df6cf097cdcba2247daa469a6e9935c0662bd))))))))
(br 134
(br 123
(br 130
(k 6 13 0x2e42555ebd136052ae50b1fd2769a592f47eba4d50b9c9294741bd1a26d4b1fa8a648ea564a44f97a52c7ea2a7052d463ec3)
(br 105
(k 6 8 0x214378fa932669589f429962665392b84a7d26951261bd364cc9993337986954faf48ea5626ac78c92f4ad4e6186f2567d14f57cdea914f3789b4fc6666a5)
(k 7 10 0x1848325d4b1269d04d1e69625d355d666851358f8a79f4a79785cabca795c54548cbae853cde9330c4bd275da591f29f2f4ae2a4dd2b09f47d2f33a8a948494b4253a2329314149a762a2969950424e57094a89bd4515093a589ba5719a888fcdd19aea654abf)))
(br 132
(k 7 10 0xad15e950bd8aa74555493f89557ac433cb11334e96295958a70bda5a7454936b191a5c226cf2c4358b758ccd0a27f232972b1461947158cce2a1624f8933fcfc9493f8aabc15eb124d52126af1fd6f334abec33e6a15a932be2a2dcb10ee7f091a6d62af22a934aafc27d2655c9332d4e24424d7f5705e6bf2b9e92b45e527f12d554ff335884a9fc254fe4fac57ad3)
(br 138
(br 105
(k 6 10 0x277331493fa671712a5e93b5249ecb54a08329c9552a7c3e87d24d2d529fe66172a512324cfab12fd8f4f13a1f56224cc7037a6e764f597335289f25c9b31d7b2f)
(br 95
(k 5 6 0x13f49bec7d8fb49a8c23489a167d49b1c85a2e7d885c5c49bed4aaf)
(br 125
(k 6 11 0x9729e2b94e4fd26af04092a56c5d2ba58b125aad136a524c5692aaf9f9fc8b83f9a4939f95ea313f8992d27f2358b1c2c59e9f85687f529e4214933f95eb108524cfe57a569f33)
(k 7 10 0x97a3f4123ec327a8fa57330a932c9b99826cfabd136a5538c715715ec758863d3cfe7d14663c5c9d93b5189f359962bd373346c8c9787912f3eb3c4ed2b49ac4378f2588a553a455e09fa7d2c5c99641cbc418bd294f2106a558abc20c4fa765e0d665a7e3e979987d2951f12e8fa4c52abd46163231726594e5b435ae437b2d1a0b13e94ebd41cbd8f19))))
(k 7 11 0x2dcb10d6828499f562bd17e20238c15224d4fa9d05b9fc61a7461ac52242c5bc045f8c33fac4fa9527e8b8639be5e1bc7f4a8fb5f8979c44ba9620c9b97ccd3a13e0b6953fbecc30da519234ad173f9f417e7e638fe61a2f2904ba0d3e0c67d25442d2cff335884192a8ba7c6388b31d2e4642da9d419953f2f2928bafe16a5))))
(br 130
(br 92
(br 78
(k 7 13 0x932028ca16232959f69369c8413f3b47d574b895a3321049a7d1a5bd5d1624da62849347d461271963c54679264fc2dd175728c5088bab947279ec241673d4691f938c71332b8c93b4ada64f449c6616f725219e4f97f099e9229092b42e3e30c8b07baea6422ebaa517e67ca63303)
(br 70
(k 6 12 0x42c37bdc7ba7c3dd3e4898e6b22a40c23a9f12ba792aafab91963c55167d89e9ee257578aa7c4f6262455795abe129315e24f194aeae45529135a7c66067d89ea449ea3a22c4d4e29357d5e12cf)
(k 7 11 0x405867dc8413261c9dee2af0b8182be270b3de128acf428e2a40d155b8f724da71d11949c8fd75ee11f61bdca7c2ca78188b8a880c8494a3f0307db4d2653c5452e324ad3d69bde3aa513e4584fb0dee1bc97538408eb0913e5f845c9cf7242af37c55263dd031294f522af2127da5d9ead)))
(br 99
(k 7 11 0xa730c85a2a42e4f09899270fe93c542be4f0b7dab425f0b9089d9972908d2fe6f0b81856cecc322641a742bd16930a3bee4e918a52f65e2b44ea94bd9da9e2a0a7978612366f0b09929c9397b2def1927e9b8459f693d3e5a2fc650dea126e1c69e69cb53a46497c5497a7e9bc8469cb46189d459f65086553c9d7b01)
(br 78
(br 128
(k 6 10 0xfb09fbee42488fb1f7613fc9c3ed3ea325e4643fcf54f17b6193a2c4fe0e9186f09a9f93b4c5f94b5994e47d86f7)
(br 140
(k 6 9 0x48413e8b28e26244a334d4e28c9141c544a50628d219b89f214a12f54ef714e9b853c744194e919487109132a9d4b03)
(k 7 10 0x7d986692070922a7ba061bc7da5c379427f93c749fa06698bd40d2220669a9c8aa06c33ee3a4fc49ca44997b138490325c8fac223f618e8c37b9134b6127f1ee81a6d5a23a7f2445991345a8c47d86f71164dd8653c0c2447f93853b3cabafc938b79f8a72feae7f9587f89c25433d)))
(br 155
(k 7 9 0x4fca32ae4997b271272f54e678a724f0b39a8452c67a17574b946146abcf64ead2120eaabc2c3693d5e8caa750884a4cb12424850936a9d5a29445932932c4568194db5d4854aa78cc0c14f578493942423a935e9cd4248432b0c939579ec255a14ebd186ad12128d5a810bd5289f28eba909963214e4daf44f54a27d215e99602f7)
(k 7 11 0x32c0cf71625b9ef010f71fccf518a32dce6a10f740cca18c6d808f729c7f22d42a5085cb44c94e61a72f723a8fc0c216afaba7e24f0b7d85f95f5749e27099e88ebde029507f7d94e4256222c871fc4591f3f9bd8606f61a443b8db09678f712657c9c3eca7226539f6cf57c541bd4f03409033ec32df65fc241fcdec32061bd868493f7db3ce6ad)))))
(br 138
(br 99
(k 7 10 0x13ea114ead2fc5e9465f97208b5e87f5793365d844cd4e1948b25c4fe268d3fd555afb25a40c58cb4ca4b421e5aa10ca96bed4a1a74f5e97f0114e234972fd624ccfb29ec312f0d73b26a269f4e82b50b5906f508b12bd069109725e8353844d1aaf499f57a4bc4ed260d72f45d3c85b0c4592e69a9c539621bcd627c53cd66f4eccc17a9d938bfa3bed4b19)
(br 92
(br 86
(k 6 9 0x2345791633c27e6622d4ea54bc645051949afc088996429f45899a7c2367ecf4b8cf5791117e932bd46fb)
(k 7 12 0xd324251bec4b849d764224c87999ee23e9351c6449afc4b9465f93369829e766598c9f13ea793332e5e8b8ccf47d97e1272b69825e42952fd431d1554f66608b27e7a4accd268d16e2353e09321e672b699210b727cca9528df634ca322ea09f6935f852c8443cccb313321e9e67a2c268bf3dca3147334988d1061ae66a581a7e329d))
(br 78
(br 140
(k 6 10 0x2062945f99f292da0c49cf7898a734cbf20cfb52c845386199ea120d162fd298194130ca720dee9123e3ed2619e8b50a8c959162446b26828d16cf9482e97c9e8654f4ba1f50e6f5284d2953f33)
(k 7 10 0x226bf142fb17e7d92d09a49afc5eb4c5ea5afb4a8952fcb707f4a91f51dac2dcd33ed2b3f16e5e96645c4d433d16e519864cd2e27e4fa8d336997e29e22ca31fc9f9ec9c1366f5e96e4f54a4fccdf61368d2fcd33eec301))
(k 6 10 0x2267da84818c64bd1613328cfaaf40c6446857d5d3333eaa1fca72be463dd23898bf33c67abc5f95e40c8167a446194ea325e57851a059f338c851afc659fc9f89399b3c24e9e9f93f67abdf6ad))))
(br 94
(k 7 11 0x80b4c42bdc285ee3dd0169a548087d12ea12b4ea2030321627e02d34a83fcf47913e3fa9469aaa8cac4cf0fa52c04cb2d01c5a6a58c8a580884cfd014a8d33dc3dd4b012847d81ed2e7f2dd4245c3fa843793e9fc05a6958ea7456a32285197b8fb1ef19162d32860213a1f55558c64b689752a5e25c9f294d61947d58c065ac7)
(br 82
(k 7 9 0x11940c4de7a8cbdc998b128cbf8194b7b8a593f192fd0380a744f54e24ca7909199991f29c51c64d30834e89945d26bf818bf2848d20ed30774993e95837ccc9365c65eeb90d35c8d3508a5997038c834d3b199980379acfa93a5c65ee50d270cb999f697061c1e427ba843dafe02c7)
(k 6 8 0xaabee6624efb9e8a1d56530913a638b191884b3d7e29c2fd724eb3cb18cc0c425139a863a84b1236464257e2669326663a144ecd632f7)))))))
(br 99
(br 138
(br 140
(br 151
(k 7 10 0x7b24c8309f358b1294f634ca893e912a26d0da48abd267d14b498a52744eae4a7a24f629f512745493aa7ae74b358a89a6931a6893dd966f13a25ea285996a70a7208a510a4e9bcd62e465b4c37a0d120e23595a8d20d223f437bdc9389db4975428b)
(k 7 11 0x4ec24a7dced6213b2589a3c484b19da26af08d2449312641a764a12d489edf6bf14352e2691bdc1ac47ac4fa5389d9984ed4e99ac6474f2a24e8a71746b4f88929c5d5788b0d620cba9d2be2614e49d060a14e34cfa9f0faaf1259d92d2bc9d7da3d6327))
(br 95
(k 7 11 0x25e932ad091419787b1fe470d25e156a934e2f0127e3d92d4eda6fb046984fa10136a3c93234498714191a9d5c89307f47956499b449a754215a8d23c2b34b4ecd61b47d13a71a3a0d520f6559c43d8a395a7b0de6bafa3455aa43d86b49c2d2325)
(br 86
(k 5 7 0x93c152308b508b1245572512e2c5570d11e5789fa4f13448a95384b90a9f23d62fb)
(k 7 12 0x499f4418973eaa4829334fdf623c9d69ae44cd3f7d8c351e4aa104f9274cd1eb9588589eea1152ab0e2282f75c8f7508a12e44993e7d58b4e4a3dc7d893468499f4b969ac61a1ee58d0c3dd567daa491a66d30911c60a2a5a64180d3c9192d03e9eecb5485d93a844455293aac99933a7a4ed3808ab25e309235cb4c69a5a91a361a2869fc049fd544867e524a0c064f1310196a1227da657ac5f689))))
(br 123
(br 130
(k 6 10 0x12d2832112369c050d0d6658bf4bd3752c3d877498935fd1e162445ca7449ac5a62e430a85fb250fd9b9215465f19)
(br 146
(k 7 12 0x25ab114e56c8c52d19498938589ba976540437a746145837a2c37a4c1966e3f4a98ca3d96a1232859fa0de7d54aac1853252d0b4893b297471aca583ed0d3b4deba29661a3c2d2650454cfd3755afc14b0bad85c9428b2ac9ba5f0b2994f4bd9622c888fd4e43ac254232d524ea3e8e27d862945ca744986f47aa4d6d3)
(k 6 8 0x4cda6918fd9bc742a6032d04b63ad38088eb4e1a27c9b87999aae32852322e47ea85014663a133a8c661a4dc559c444b2c4cd22226230d116659565fc065aa5)))
(br 128
(br 144
(k 7 10 0x698892664755294559f6852fc8595230c993eeaa25cab3ed0a1acc33ecbf52cb47d89f24c9d698a5a7ed38389f29c4fa744894742ac4244de4f9ae324dd471a63994754d6c4fc4d295224ed2d7f2513252d474fda6284fe4fca53890714b9bc650a17f3726ec30d3ada972526e9fbed2305)
(k 6 9 0x10b9cc94429394ec1493a8e9f91d48e9e2bc3ea4b273ee961521c523255f81267d42ac441e4e2ae469182cb407f19672d39294750d4f52e5a4b57f03))
(br 133
(br 130
(k 6 10 0x92a5a17f257ea1337092a0e934fc9c458f61418ca6252e4b210bf50972fd0a1a4a6292c25272f1094795e5f84e9628f1a6af2428490958afcf6142818b969a128f242af2424c52584afd2747)
(k 7 10 0x12198a32852224850a284ea4c498a1449a8f2158d5451e420e2d32865e1ec40d271728efb5fa9452955588a95fc3434e5e4be1a0b69322c9baae2621b2f25b3704bd4a934ccc57efd1263a8a14ea261a655abc93a0e9f908d31374fc444dd42558af0fa9f69a4c2bda74758849a844789d5284246ab111e35a7526d39789f1fa849ecab242262a12e521424c20d73781a4d7f25))
(br 153
(k 7 9 0x11943450c944650d495a72f20e8c95511256cc63a3ec3c90b190a3a443ecab38a96329d92c848c83288556cc5552b24988332d1e216ab19968988fa854261a32c65a8490c648395e888a984bec84aac7d88d559262335d4fb4e4ab1)
(k 6 10 0x44517424fb1173eeab194341231996857c64d30e6bf9085fb4c4797efb84c943eccb1c88ca4b21424cb12ed3259192628ca4b2721a92cb453a4b21424f60cb8ca4b214252705))))))
(br 105
(br 134
(br 126
(k 6 8 0x2552f0718ba5f1522e22b4f123174a895a634f12e30cdd7e244a597c2c99a12528852552525a8ca952254572f7)
(br 138
(k 5 8 0xaf37926b9a0cbc9187d24709589fc224f24a86f2125ca4e5e25e6b388b92560248c4ba4d6333)
(br 132
(k 5 6 0x12b2d0fe85125534ba48c3fa4d0b332669792f50656f7)
(k 7 11 0x14a37cac4294b33099ac63a2a4b114a82a465607761a0a9192ce4ab9054bd4a25505808aca7ca57b87f4cc99a953a1749f9c424a8b9867f9883fa4c9f3ea156255c42d7f013dc589252ca7d295ef33548a5a544a94f1868b9fd0a25454c9441a1666b122e2fe6e9784aa7cbfb594b4dd2f479054bcbf52c2c8581fe0a35d3e470106f4a86f30d0a828b11acc392925888a7c1d3352bdd232d))))
(br 92
(br 126
(k 6 9 0x17e4be321bc6b2fca7a24544a1a7a4e5715057d3e2a908bf988bf2bca58bf4c69e9d92c2c90a2a53ca7ccd2f8c8ab06f2fcc28aa4c49a764af7)
(br 138
(k 7 12 0x1232322748522e7b270b11ae4b2f27a29e9313a8f29e8bb0cac4b91e5883ed3a8f25d7e3dcbf10193a46274a12948f92cf45f9632b24b2fb49b4a7a7e5292e4ea5e13aa14052a10a970714992eaf58ccc0de3ea56979789325cb79f89d24c8ca0a892555e13a8325c7da4a24a714ea4d7f21)
(k 7 10 0x4cc4cc23d1199c95eea90857b83aa3c57cbcbf17e244a147bdc5f95eb1929313dc4f55eb10bfa39257b85791f2585a460b091162fd264a8f75289ba7f01aa9471522fd223dcb13693f4e9cc97899a8f195789d0739ba4cf75fd764a505470af2fe167ba0291276a095d4968e9fa760b21)))
(br 155
(br 146
(br 88
(k 6 11 0x1362f97e4fcb5090fe5f87f2ac48a12bf08248a1291a7c3de3a48a1293ae8bf1fd876909b424fe42485a335d4fccc27e9b3f8aebdc88926735f849d753f21)
(k 7 14 0x3a8d68f27e7a9c97e912a42452a0ea8f0f27f508915fc249794b1d52a0fea12457efd17e3f91e4f89f2ad220fa9f136bf2ca8f548bf08d7ea3c24d211267f84952116931265f985fb5d13ec350bdc1365593ef72fd2208fb4afd521fc9f12254afe43010bf859638c92717f010a585bded211ea78f72553f0b11e4fc666612a9125e4a97e7ba85fa17e9fc06429d))
(k 7 11 0x4249e93d4fc2c4bc952fe1609f2e8a90fe8549d55631717e7b842ac6ab1110a4bcbf13338a748889d4cbdd4b1908511e918ca4288c0412b2142424cfe284954653f33589197b89f2fc2c50af72a4584bfaac86031d0a1256160892849952c65eefd))
(br 85
(br 128
(k 6 9 0x1234fd2724e45c495633f8aa5a6d035c9cf79284f8df2782a4493a7f2125a15261bdc5793eb111e9f9ae4a15944a541f55e4fac62b33)
(k 7 10 0x46445cfd98a5483c9488a4223d4213aa14aa4a4ad3324b278cc5416e52a544fc964e12aaf8b823d270941450c569f0b13312b3d08a9f6671922e82c955e4cc8aa4b114f91d4f50545496a42446668ac967eb120a968a79bca19588aa0a892867a24471091a7a668f1414cce29f8c88f0e2489bc99a4e4164649c3e9233f2bb3388a7e4af7))
(br 78
(br 176
(k 7 11 0x10514b15047c762aa1071999fa2167b9c60a8ac648aa3a3f662950a8a3b274860a4f48bc8c9ec9d3f4ce2b0102fd53012c4ca0fe47667394549fc84fd13f0bf82ceebaa53884fcfec34a87f13361a3c3f91547afd4325)
(k 7 9 0x22aa12543f50545497a675d1fb6d38c642c52a0bf3dd2341272acac4e21165f16e7f0fb22e8e42d3361a3d43252322563a11247c9e0a1fc99a724d0bf27cba5bcfc2a6d29989f1bcb74e5228f9288f45c45912479b47f12a58cce2b01))
(k 6 9 0x2032512a9281d5432585c2436a021fc7b9255f9b48c8c392a7a127337d9e54225e99c641a4a535c950154c548c92b24b0b14792bdd42fd))))))
(br 123
(br 78
(br 130
(k 7 13 0x4b1bc45461c860206f90a849192848cb61a9b0b9284919e83f93645c56020e24da464a15d1bd37010bf389372590d0c42512488a717542584914857212637a841bd427f242719282653e539ecc32cc2d9435848d4b84d30cde8b06f38aae03270892e4910baa19e8934b61a51c28471489729314790a964b0b1252bb4324a9b9734190c6426f418c87112a912c2b928e26cab22cde49a864afd)
(br 140
(k 7 12 0xa12f8e32d14242bf438838cb4fd48a94286662c44ceb2a114230c2cc8bb7d1ca538a465a33c459366f21695afc4894aab90861a8e7124e5ca4426c8ba3a85fb2514224280a24505567124aa1ac8715291306f35c94509568b20289b0d22035cacde9310ac30de4ba2d7315)
(br 80
(k 6 10 0x21695404b092b1d3f44589b2fe02247391365d9ec541bd365584dcec49c2d7e2430940d0b9b8ab2662d8fe9b9183facc0fd3791f099ba6c3f50b4987316d36bfa387b26c26e9b37a2d8725)
(k 7 12 0x1732512144972254b18684d91e52cb6029708d42d120c35892271928fd4b43f4de49d061a4b4496468d27e9b2a602ab22a2164da452a187155c92d18715809155042f8fd4aa032d868a9234242a98099461a543f526b9048a430341d0b9689330d47a0915484fdb0885cb481c84fd9b9c64abf))))
(br 84
(br 85
(k 7 9 0x474a0c5496861d35417e891d062b192662965a1173f8ac04506561c65a2568ad05fa1c45057249a228525aa599c349c88cd3e660de9f22e6e3f67e23c5c86f38a441c682fd09124e832112129e8ca46ca27e0333358850de9122d8725)
(k 7 12 0x3f633151474fd7f25032c76020eb2d0eafd8c847c654a24ccb1264d933484fd4588b28e56a6ccb398fd5950147a841fa7f23c9091d7e9cd36bf92cdc54448d062a91822cc350633154b88cc541bc8f6593745c954242c975fae4a08ad0cb4065aa525b154b89bc2c5052d92a6d7f0d))
(br 85
(k 6 9 0x8f22a92a0a7d254495053e8912152ab128222680a152e3f49529f0182a243686d8a88591b4141490c650a4cdfab90b925a7ea2b19093a0a5b0d2a8b9496ba4552d0b192ce449d060a71)
(k 7 10 0x3f47ea5c849fabf09b488917e8fd123158c83f858aa2713ccb42346fa789b42d3952e4a91829250f685936910c2495231542495bf57f0d0245261c49145c544adfa116858aa5e3222b2b3f57e244246570925685a8224e77212569dbf60ab9))))
(br 87
(br 126
(k 6 9 0x2452b0d21a5c841ae6420a74e9731589c6429d414953a2449dc85730524a8687b5c95b4ae2a2e50d85afc899255f91f4960a2752a415721278ad044aa269741512ab)
(br 132
(k 7 10 0x495154148a91382882d852a92a742af1382882c2c489633d4a90510b8292ab192aac7d8bf127a0a471324e99bee2a12258a364a2449285b2467b2712167adc484ba4bc498f74730c2e0ab907f4ce2a456a22824e8fe15b23a8c55222a44dcb4a395191a35630d)
(k 6 9 0xbf548da466671517e828b1245214a84da16bf091484e305929232544953685afe02495332444c94f218ca74469150f64592541c86324648ca562771941c860a42c90a4d7eb9)))
(br 129
(k 7 10 0x32d2524a9d23292cdc80865c7dfa47d019284f99f19067a2c7992a853a1424ba7ccf5cc844b602929252748aa3e32b124a4962a22b194042594a1fd3661c953a4050b216fd121808c32968385c966e1cc8925c92a628f92585a0d72bf)
(k 7 11 0x13a8303794a834e89124e97a0e2a67a2c4653a5c875116274f3259ba845c8791ae4a4549b91f0b45aac8fa164bd21998ab26ea11564ec64486caad15b0d3a8b9528458a14ec662a970c38f90d85a2abf))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [] [106] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
