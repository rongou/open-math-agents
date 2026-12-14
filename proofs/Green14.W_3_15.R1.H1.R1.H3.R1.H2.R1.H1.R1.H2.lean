import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2`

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

def rootR119 : Nat := 0x2000000000000000000000000800400000000000000000000000000
def rootB119 : Nat := 0x17ff000000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 126
(br 128
(br 105
(br 102
(br 139
(br 100
(k 7 9 0x11f4ec35abc226760fa44ced3eb304facd0a09fa6d5e3e1669f57a6c4391f10f3b3e859abd1f46834ced1f44a9c4f94e1ac9b579124ed1b3cd2e0854f90f1929289598a4a244f90ea76095514e61d260ea1)
(br 145
(k 5 7 0xa0a522be72bd29a15e9b9cc7ccb045ac54e284b34b834a9c9b67829ce465c653f3b)
(br 64
(k 6 10 0x4ed2b22426c578ff0725c895088959d2457a562bd362c52e12e51ac4b54499e136fb4ed67390b3a2a7a10e5792f2bb493d4ee4228c9b0fe51a243ed1fa686714e769723e9dacc4b91f4db3e72b9)
(k 7 10 0x4e49cd5c53936678aac65673b067a8ca721a9b2ce5216259d2e7232c58a3e5557a9b999bc196875c86d5889f5e83ca6c46ae45ca72a4a848f9965ea262a17ea113b50a7cb19f6a32567d8879da9c5e9424a63e9b6084aabc95a9c32cbd438de9b8384dc7cfb13617216d626753ced9f47))))
(br 121
(br 75
(k 5 7 0x123142b10bd2be468dd0420572246b94584dae4df3312b8a9598d840ae4b14ee3e2c49bae63afb)
(k 7 13 0x33d625c84e4fe5921a895aa6c225369f047d12b52e53626c8f2fd4247c50c555f472562d6368f84d94217258a6ca12be571511267a2a26df71fa388f1725885ec8d6a9b2fc26d626096a9f9b99c9b8c390861cac7dcde3a172579f451bee364ac5189ca6d62fb8f9dc26f039082934750ccc1625095f69a3cae2a2c4b92d4af0a1589725acde3687))
(br 145
(k 7 12 0x25cf70cb5895c5c8cb589431d162508b10f6af3e8af838cf0de4f99e7d4bd3c598975897a3255e1fc971425895cf74f865ac4588599b512bd37d04519364b8b1578a30b92c5967a91f41cf75ea6cde2bc50996973dd3f33041d12bd4d91f1fc9d95cf74f99eb50bd4d85e99c94a9b073dd42c31ea29ea1192f50b12863216ca1448a164ced3e1eac12444aa52a161814e9e692764dc7c465825cbd59ea7)
(k 7 11 0x59a2c8791e8da9c37828676b145844cac47ad298ced4e930468b949c6d4ecf192256a7488a2a9b0711ac90f69350b0c14eb1368fb3d8af2d4a71f653a5e760a4a862b2b2664c4b35ad4c3c8b3166b18ccec50966c94f883a4453a0e99a3ea1618a32369da9c53ad44f9364ed4eb10938d9f614e939dae59f1d))))
(br 97
(br 129
(k 6 9 0x12909514747d2e531f06723e8e51d8215f5fc760f2b11e4f4564d6951ecee28ea13389b2558e0afa3c860f23)
(br 138
(k 7 11 0x8b469a4889e4a717a31cf78f8f728d4b2bc93539233ed315f91f2f58a9911729cf78f94727b234ac7b94e43a2f4b888a35eae49891999a46464c729c792560439ad3e2e87a591748c79caca4a6707908b951445c74a4a23315f91f45ca0c8deea1)
(br 57
(k 6 9 0x7d8cfa5c5cad8f77d87aab3294c6971f0b92fa0e1424451e1e6a14454f4b60cac55a5609928702af0a1a3a9ef59092115e8f9ea952b6f79c8284a735a3e9723)
(br 48
(k 7 12 0x54e631f182adccc5c9832b13e3d42e5ee63d6d46539560d63ba8c8f17e7b9ed432317a8ba3e918870bf509ee676f2224ccf6678ab3dcada8d1117228d2abd2845c94ef591ce41831195931263298f8cf8b8889ea50a3c1acee8b94e63a8e474b)
(k 6 10 0x4ac2547f1ee911e4a394c7c28d9f1702463e7aa545594279478a6af431e63112631f14ef551c8c5091f446621471f44488a3f59136539460ea6729cf750bd6463ed4b297172225e88b7ac8d9f39)))))
(br 122
(br 83
(k 7 12 0x12643cac41c8751e5621e36ab33c4a864912609671b438c512643ae4c17bcec172973064233ca389b4ae6a9db063e2245c992970de648c99db0636f3033c6d35a64a15f92928440a42996284a9428912b190da1cd2a9e94f4ec611ce6a25e424863299608851948c9b4909eeab0da25e428d06b7986ba7a05723dd9323)
(br 76
(br 145
(k 7 10 0x2bc7915e21536bf172578855f8b90f6af09b42afe8e670af3c8c12bd2a2be425f93d18b212fc851866e77166559215789b2bd7f070ab28c964d89f18a3da82ab39bdc7ba9e0b33a9435d1667bcec1ad7252d7f4f258792425e9425cbdce627a6b2fd5e97)
(k 6 9 0xb32062e676932428daac466068fb3c8392e6785999f0317e974f9213989f2accf7bc7451d8233c978e8cf306322e45c9829512ea38f8af2fc9dcdc9da1c5fa5e36f3))
(k 7 11 0x142bf13e247391272950af4439263cc8751ae42463a8789c912bd9183dc9751af41ad2e79879a5d36b9999bc4d5e6918c9558c5284c957855a0f23599f440d566783b92e24d2a33dee43ae4b39d85cc645cc75e609f50afc2858aab20eb305725cf63145712a97276f755837a6c97998a3a7ae6468b)))
(br 92
(br 157
(br 123
(k 6 10 0xa712e24d4e4d99c4d8c5435565305324625e3a14cdac9558934da6624ccf7da3c284b5224ab21e6221cb4c5d2ecb)
(br 67
(k 6 11 0xb34360687a2c99236a712e9f9334fd4b86a1efb1f659d37908fb8c8a78dbcc9594b4e55d5a91b5389b29c466ce977dc44b7ad20fe9b4f519232bd59869445823ec5e996b34351317)
(br 88
(k 7 11 0x993ed17136cf1328babc8b95e6799c4585ad56854ca2e770da1566d2cc3bb3d0aa71260cf23678550ae48d21679b6ba9988910a771b53221479966318ee5d1e6679b54e23e8ea32f37d94d55417d564f4c71b1166799e2e97)
(k 7 11 0x24c1027f8ba6c1fd1a49a9c998679566928493538b0ad2818ba5c578cf24cce15649a2c4999eb53b8af0fe9b15e3faae2e33c9319f4f4ccfb061226362999e46ccb55c5d2e791e6225266785599e4994747ccf24d335d1374f3b9333eccf4b8b32bc46d2eab11a4087f4c9660a69755b3e2e95))))
(br 142
(br 69
(k 5 6 0x11727ef309779d5c91c44919e64ad338bb2ca78b12fccf9f8ab33e8f03)
(k 7 12 0x12a4c9b45aa2e791324a87b17e35a6455a555e53907454cf498950f31516a7dc0c7ba1536214f74d43ed626d1f6bd4848b9170bd9bb3df6954b924998bd3795610b371f6977993516b3767855a54a322a42a6c9ba6a99a5e2e5f12e4568e2143e9e56213253bcc7b14e5aa4d7e24cab7b9231ecb31031522e55ccb79a5ca3c0e42a1))
(br 167
(k 7 12 0x41c8db3c5e8a14d84caf4cb5f86140cee1422856235a655e27ea140c94b2c2846b4caf52e1ec6b28c9b1364bb2cde12f0367c8c95a46286362862a48c2f9431b3b895a376540d0e455231431b53bcc8a9353195e06353cac4b9ac839e625e568b21a50a6eae4a43dd373913633df7355e8a326c588d6af21c43a5d9717)
(br 152
(k 6 10 0x10f23eab33c7d92b0aeb514b1b6568da9d563ed1b67c4499826cdf33156b5658a7156b58884b94f2b26e3f2323610e4bccd96ab85382fa5d632b13225df653a6e3ef3)
(k 7 11 0x8941c46d1f53aac8fb3c5384dd36cf7dc44998a3cad338a85f8d851beca78fbcc8d8459374b46c578c52854f2bab8a710e8b2ac9b15643a8c7b97e5190efb46e220a77d8af9593667162f31f655a8e3e09b58c1c892cc3dd335189b244a344a1c378228db4b558999b50e40a5d9717)))))
(br 87
(k 7 11 0x1924554ef30bf50831b2c9cc54975889764c5c456562d60626695c553e264b555890a662c5931b17f2b8b863cfc588f24cc545fa5de61622b2ab5a9e499c642ad62c90d68f9664854212eb12fc81c84ee51a66471d1924b897659661335d45c5098a59c0c499323162e979084c9ec62a5c8bacd0e2652a1924c9ec5a5415766e136671de8e07742b2e2e53c8c3162e126c553a5d633b)
(br 142
(br 72
(k 6 8 0x50c844bbdc285467baf432ca1398cf41e06132857bad41972333c5593645c1e060bda78be9db152eb11323a8be50867a9c8399eb50f683a46a13986b24649b148bbec7da852e48ccf41e06bf)
(k 7 10 0x16b2109f5a97af713e1e526bf0bd2ce062d54648c50af4b57b85aa4c3ca8433d2685247035f891a847316b0390a64444cb3e8659f51fac8b31963dd1c2d541a3a47078187da42691243ed9e794bac43e94240d6a5987d9ecb341c8ba5d62c9))
(k 7 13 0xfb0a79dc6c539f71f09f21c31d6a53aae562d4a78d8024a262a9ca850f470b143cec0f562cf7dc44169a3cae2a142bf276c1276bd8d8a309751b04aa8aca5df6b18fbcc1be9699a72284b14e4b2304a11164bac458a9cd24ec83b2d1106f5aa671f449074ec588a151850b04b57bc7d3323)))))))
(br 125
(br 102
(br 142
(br 123
(k 6 9 0x91afccb17acf0a0af53b91864ceccb2f66647ccb1933b41adc2e5962f57e17c649168925d6e2d49dae59e9329250992c3)
(br 141
(k 6 9 0x5f9969119619432ad57a8917a33e061ae6f25cb724d96b932424d42324a125697ad45a96626cb324d6e7944879afc53b3c4494e4dadd2349)
(k 7 10 0x9b1cc4d942539fc539363cd42c71423ccb744a8c32d1f93861926a10c72de565a65e8981895a77030a4a25662458727b199c59a6647d8e2fc52b0ccf2cc4993b4d8894aade06791961ae25d6ecb99824d7e599e7494ec498b32c449ae5e6cb93849afc9daccd733c95a5e59d5f99a7667ade068b)))
(br 139
(k 7 10 0x1190c32ccaf4118659ce4136f76796e1b5673b1664653930d467bc7c24ec121f4d8c889a0af427b691134112e51917199388b3de72cb1965984094a890de52b054617e22566571accf29e3632cc31222fd1260a8c1162052e57448fe17a42a254eb39385fa849b29c4db0def49)
(br 121
(k 7 10 0x1433f25cc718e142c7918bd1164bb2c5a9965eb5e66112bd06d44897ac8975cb2c59541509674993c542ce4e33ccb4b8c351c7c8f8a48bdaca252e5f93713644972976785ea6ca36b8bd06ba4a858f1b)
(br 145
(k 7 13 0x1666389b0674d917635bc0ccb08b5f90322d6e0c39ca858e53d7c1ee9b1366393351d8d6e3dd8612abf31cc3508c70b12c6894d92ab78190328cb714a58d42c729e9765d341fca759903272f75bcec339ee16625d6e89ac88dcc57246ca72c4c11134109731cb18f6a79fd3632bd2327b89cb1e3e0979fc657a12b1908b5bcf606cf)
(k 7 11 0x52526bf08953accc30c37b8b3186f79cc7c17b2725d2628dae29c2257a53a1d6640c81a2c4ba4c30489a4a8c2f52e33acd6e0bd598b949d642dd3659d259f1b0cf4ba662cc5f9663697a930b39da2ca39f8b3126cf17ab717ad78d85fa4ca31494997ab330e4f19)))))
(br 99
(br 97
(k 7 10 0x8facca5166a11322cd424ea1c4ad23818b348cacce63e232a140d3a48d1129eaea4ea287914aa1a5ca5829509195542273231553248c6b3c91f14327143234e92307d4e932265422652b2960a8c254bd2865214a8acd44dcc5398f850ce646f7)
(k 7 10 0x46d1f1ee304a9a255667c448f9465f85bc7def230bf8a8a13ce3648d9648e3e2842ad426910a398b70cacf2acc289888a094265c8c348b16594950bce4ea519e3de6e95844a8c95afc51a46f78a9032565f2b2a4cdc88a0665d3e3628eab3ce4e2f447cf25f9237baac207475196348deeb72367bb3d371d11d46d114a91549d464dd1b7b8285472710e2f52a102a151c6de6d7))
(br 96
(br 107
(k 7 13 0x17b1526719186292ac8c6971e68b17a731425ba8e3625ca30a7a4a844baf6332f050a9ca4b0ca393c5c5b94612e9b29cb79d87325c7928e5ba8c61bdc3ba55421ee9b21e7bb0cb75e8a3a66b708b52b3e072906d22e9798d4628d2f0ca50cc4b24fc0ff5339c6c35c0d3711)
(br 97
(k 7 10 0x4a453cbc14f4594c5c4c62214f4b94c3c9191f1cc284c953d2e5221a1dd318f8a788d2e5ef713d9182dd2b4794a5f031428183de931727b2314e142a74aca44a91e598a12f54f2f3991717b232928c8a794a754614794c7cff27)
(k 7 11 0xa4a850317a5096e918b73cc5bcbc5baf6368a8cf0954bade3e2ccab1ee46d2eb70f7b1b3e229b0a14b88ccce0614e3fbcd1114281c9d7e0e71b06534c451f1ee25c9791e733ce973b24694a330367a94a284596495a692328c7388a0609db44954bc7c8a9234b84bc6c4bd2cf739c4494c0d9e237230979dccc22f458fa8d035b84fa5e7913e4c96ea31273da5566b9)))
(br 81
(br 97
(k 7 11 0x43c9cc7c5c9325094b271415e9332307d5c9311ed235095b45523489272628a94b4b4c9170da52c9c2853323b199c8f83f9270f2dd4a26b1f19650c9e2a1272dc0e467923e4c517297298792947d2f48e060fb494a4d118a5f94e9917ea193a748f91f14aa7ca531879319c91f196a59391d2844da3e50ce6461432747c32ca1938992866b17081509435ec8e2af7)
(br 107
(k 6 10 0xab4bc8ea923448ea262a52c5cf30a54c893445a2c522227cab13e559e42f9564fbde3a11b4fe228724e53d4d7ba7e939791132e2e4fc8ca85e6b9044c45152163699a06b7)
(br 92
(k 7 10 0x14d91a2e7f0b14d87944c7c22f4b4fd2f8ca9c19c98bde8e2ac42af6c62f4931272f12ef32d84587b24cb24aa84308f742af69abf24e23af749836bdd564386f1351be9e97157279191b2cc62a1c9c90ef78bb2c11f99d3417e07478e89ba628e84da545994d1d1710a81cbe8a4bd39253650be43848c6d2e8a8c59cc44204c246cf742af69eb7)
(br 142
(k 7 10 0x27d172ad1245c50af4ab48b2c97a2e1ee7ba38b52654a51c1ef47499e65b14e3cc4cc8cde3dd57631422ac9f28a7522bf1152150344881a662f497d25ee5f11b4ce522857b4f4892f0be44bdc3dcd23cc547ba66970aaa74508ca3c93a89a3c0d36b7)
(k 6 9 0x8fa2a42a245ba22bf23e4a61e91b2c48c5e942f35f91b0a4a263658dee854556e9b1568b89f2ae4624c9186b55d8c94a757e206bf0489acf78bb2d4b27)))))
(br 90
(br 123
(k 6 11 0x32d3549cb913224cab061acad2a50855ba6d12222cf32d7331147499495b8ab24d314ed33658912e59f1d23625e6320e224ce3ad71354bd31a584999650a964e4f488cc43c8a14ccd62ac3)
(br 69
(k 7 10 0x13f4cc6599f4b246226233119640c931e6cb48c9c19e573c88bb2c8aa328db3d0e24d7eb90b329c9ba4a6693903122cb33d625252725e5bc0d335fc745399e40c65bccd629479c5481b3cf223645e2b434cd0323246d338abcd0ed7)
(br 75
(k 6 9 0x3cd2343c978bd91ccc8b86ba0cb3979e74b0b9439ae2e4d7679232632f3cd7f3f11252a3a2332f6ba7445d239392f6b859cbc5ec8e62555595244993626e92bf2c63b1b)
(br 63
(k 7 11 0xbf30cb333c4998659843accc3b18bf878cb9999c25eb9439ae2e4d767893cbcf35fcfc5392227247517a4a464e246062fc5f8f343a24998aa748f8cb998ab18665a464e1af33147a48cbacc9e2a4ec97b0c48c9c30cb393c74d7819e42cccb25f49939ae48c59cbe622fca4cbe3b1b)
(k 7 12 0x187231866bc54b312f61a3a6bb3c4d94e49d0e2257e166871e6bf9f923197270c32cca793cbc24ecb44a1c3cd12bf4e8679dc97a1cd7172619af0f0a5618935f8a526b1565967273c897a3aa745c27c87598935fc9c7999e97b5e36730936594748c49a958645d2f598b730cb318659a1cbf87827aa545536d7172918b397cc4167495fc763667)))))
(k 6 10 0xab24ca52469b2c64453b5284ba6c454974da84c98eadc4c42ac932de3b15488792243db254acb08dca450c757ad714a98a4648cb648e4e23e7b29523398991965296e792862ac3))))))
(br 121
(br 95
(br 102
(k 7 10 0x8aa3b0314663c8c3256631d431b03fa850e1375554150a1cc3331225651d3c9211271d5c941524a4c6c5049bd66370d2b24de931d44ad481a6695b0c26ccb3052e224c151821d66970912e4d644a8e361fd5f17)
(br 87
(k 6 9 0x32eae3242cb2e67171419483d9275745e671b2328aa3a62cac46d4e46c65ccc2ac7b4292e9929dea2829929e3b23)
(br 99
(k 5 8 0x14928532112b5264a794e097495aa863aa508cd2e5e252142619890b4f34636f5)
(br 81
(k 7 12 0x4fc48af48bbd44bc0c132475225caf48bbd6664de0640cf51eb178d97c4dd23628bd40d364a48cb0440e3a8c8a725e368b91b26e4646d0325c96997a88bd2c99619d44c93318299d3d7229c45503a794e9112e9b8e84ce6e6f07625c9699236a714b3f92f177a91722a3dccd86a1)
(k 6 9 0x2850330c284931662e536851ce360a14dcfc4997a509671b4b8a0c6d3f81c7412e25e37315089a9ae0609b8ba5c68a668cc0c25ea745ce626cb34bc6deac1)))))
(br 100
(br 102
(k 6 8 0x11f4bad425e42486be23697a0abc2428b116af50b1c50b0c24e369184dc848dcf56a49d861427aa2c939ea9727aaf8b84bc8c4595f17136126af9ec6e82b3)
(br 99
(k 6 9 0x2bcf529ed71ea6194a52cc314af53591b4ad2f49d0e3d52758c6446d2f6bc34256a13464e46d27345af21)
(k 7 9 0x2368710f2717212ea593b2cc322e8d87f13b90a5e3e49d962328712e59c8606d708ba5c4f63621e4ea77a850c9c4d8a143c0d86206a52844b84ec86069b1422d52eb311652e36938a14ba9daec1055a47278b89735e361672728e8b9334eebed790893aaca09969743923147506470314191c9d62af)))
(br 140
(br 87
(k 6 9 0xa114a40a745ca4c4cd06285564ba1c48d8e6197248ca760a54a393a499474cd0623f470c12768e49c9d562748da9e46a3083539235088b22a52ad596b1)
(br 99
(k 6 8 0x5256aa5162a092746d2b53bd42ae4e29ca595b0c52e4e0a7295174b9785596a6b09797a9e36d723a49c29e972f46dae4ac529834f167417a83594b4b1824854b52cac5998252c9d86a1)
(br 81
(k 7 10 0x4b897d2d4e25ca721e2ef514552d73270b126e93b05eacf12fa591514ec19985b14a60aae4ec314b28493aad8628f1f08ba3c0ca15a8a3c0c972ac49a85724a452c4393f334184fcccd14bd643ba94938a1a5d1d82d7)
(br 96
(k 7 9 0x5093b81ae44b853a2c9793bd45294e4d8d14bb3c5094b2ac50a2e4e12b291564d90f4781b0c398b30b59da7ca3a769b818a1143331432714221c963d4de09b5ad64ba52c0d1652d3b13bacb445282da7cbdacccd2ed7)
(k 7 10 0x32c4eaac5c8936789b1cdaf1b0b95992761927679414ed0e46ccf13627d666796daf030cb52893b0c2e6665064e97b5e2a10f030d64994f275992732c6b86555e4f0367a2caa8cba58cbac94a236b9296768e8a4a944593b4e89996cbd8dd65ae97)))))
(br 90
(br 145
(k 7 10 0x97658a132d4a2cc4e5593cb2d5f2718e2065e99759448c74cc7427697358af53822d2e6b65812e6b81a2c4bb2d9eb914165936ac84097a658bd4358f4116625d97594485e89b50acc4598e4bb2c58abe721accb33d72cd)
(br 160
(k 6 9 0x1ae9911d46d9a6582059b1d45c56cde40c6dae89052512cd8d8cd8eacc9789ea5e9123640d13596b8d72bc3c9127d08b2bd969193865ac63a1426b8a4c9d96599e42f5ae6592759a259b15)
(k 7 11 0x35c6b9673b81c8495a4e53c5ccaca4c9e6a08ba7ce41ad7b5997c54a48b39dc6c2259a61852512a119abd6b86ba2c9765c5c2259a24e8eae44d912cdab846d12cd5e8cd1422848966c758e1471f4745c8b38ec6d9e09b81c8428d425ec5c359365582ac9b16eb26551c7cac93b2075990a7b1b08b26eae214a1328cd5ec75af37)))
(br 145
(k 7 11 0x26c4b94b53bd425ca75c91729c52d4e977ab042843d5423d4bd44a5e82282f58bb34116b9668a326d82136b912760a9c2e582d14bb3c33893a84fe24eb113349d42b9458bd08b99ae52ecb282508994b92746e2e284a35394140c8b12f3345d2733422d1749d42b165abc0b145d3d4225693a9ea157817a89a088ba7a859ac7)
(k 7 9 0x51ae44585d0f735519214db0446d17668a31168ba3acd4dacc4ae3a14f2263a8b08966d048ea6636c722e24da2264d162881ae5823d49391b6ba648eb458e3449924ec313f1e5159382f51268b5e36c71155093246d171972758abe82ab))))))
(br 97
(br 145
(br 102
(k 7 10 0x53936f719e94c0c4d9eebd0b79ca52cb0af8c88ca52953c86d2542dd2a59c0caf0673dd36bd46b0414b53d345ed063249cf71eaaf256a79c87b8953c9ac63a9e52a111746857acc8f528af2354e14a94c0d3645c5792153d3429d1a3dca542c9)
(br 87
(k 7 11 0x7ba8434557590ab4aeba0a17b9ed2b9089e9acf52b27a8a13253dc0d6e662ac1e556d108d2ad322b6f750bd6727314755a5641cb71229e9294f5593c9474765c0c282f74c83e9431917e90a669e2ac99acc544f54135a8e0fd2911f1715c628995f9427b1322656a4a5354e5426bad8638d1a1a6a2567a9cd6d56324529e49108f6494248aac4884ea44a13cca59727)
(br 99
(k 6 11 0x9ba59e452d9268936f728c474f22727955a544e92a67868a749555c444e966478264b53a9e5360ea4eaad2b0312a4caf422cab9094b484f24ac791569d22d2a2654626deea1)
(br 81
(br 76
(k 6 9 0x2d43dcf6bf0d74b1ee9b0f755835afc53d2cc2f509b3387f1acef031ee3b94f1f1317b859338513041e91f308a2f73b94ea1)
(k 7 11 0x33cab14e55ce490ca43591f40ccb4e98a790f55e846b3cbd2acd22763233c8f922c5274f2d105ea6d1a9488f9ea5ecce322545b8ef1f137033d4f2c109517a915f96a22c4a916f755ae42f54d19681ca57e197278c9172dcf74d8a77a855ae493c663a0f69522c819eea59dd8aa1))
(br 96
(k 6 9 0x2f41726b338fef514b4ac3c4a835956730d68b508955ec9c599362b28f33cf241c571dcb74a8478f67741d271675c992485426735c0c2854e17a508a153d2cd63d8a15585ec5536f7)
(k 7 12 0x4aaac4dc7c2dcf653bd426d1abd272a103d1fd962657a32cbf878cf2ac45a842ccd65faf4274fe0d63cb3d16cb938cf2849926c23cd623d325599e26cab32cfe7912b8396e9d0ea5587741d321327749d0767a2e062ac9b2968147cbd1164da85eeb5))))))
(br 129
(br 151
(k 6 9 0x11541c83acc24245b3cee26ca12658f4b2962859a07f4d87741cd67920e2654b67a2d6a41d4b4eafc5989b528a12be3fa959a2cd6a4e8b306731e964ea6d82c9)
(k 7 14 0x4ea1abf13a2fd5e294a166982c9059a0e7922d42107509e58e294cf518a52cd074e91f49d33578b6ccc55c9d831914222d194f4bf4accb5296651cc73360e0f6955950d60c3c4f6521970f18267aac67afe4e95c448aa0e20e59c9d56156af266a314a4cebe49b36324ac50b359220f6b32c8acccab96e83cad7f1d))
(br 149
(k 7 11 0xa12fc50a22c11118aa0e4397e608a70a133ca59b0f04e8d72752a0e24ccb09da5a862a22e88d2d0f608b53245fa96a166a2c2862a326422ac6094ac92d422c7952919262a7ca443c4582a1a58539193263a21ea594a859ac719229c2b926792561e476421493258b272324cc557e052c663a2fc87a42a594a844191a1ad425fb259aaf)
(k 7 13 0x3255e7bc5c45e96294b527452abd56295932724e519ee8bc3c988a132cb1a6e2a8388aa6c284b9b694a60c5e960cd8bc1c8e849cf2cb8ba0e1e422d6a57a662b411ee8b85cb2ca4a862b4b5f8f719632d6a49d5e4751f45d9aa519b0709b8b866c7ebe14ef547e96c16488b22ea3334af454458cd45d5f07051af6b28b89512aaf2f652c18c850d4e41b046095e7b1ea8b10794b2e1f33))))
(br 101
(br 145
(br 102
(br 139
(k 5 7 0x13e8d99ca3232948b72ccf24a636972369988ca7c4f95e4e8b10227d422d4a6a824fa8562af)
(k 7 12 0xb11bcafa8eb7122588591274f96e4b9ad724653113b5cc8529508488f24a542b10af46857a0f215094d4852eb93ed3c232a15988b57883284948a3639bd620f2b1206915b88c9136323225d131b5ed042c4b93f9162847d578af27e4e2848b0fe9f2be0e0513795f5353eb92f52e17a9712e8b2bd6f330c70ea97af84bd0531465395e84dac44da256eb5))
(br 87
(br 88
(k 7 12 0x50529253694e61e4f5412835d8d9394f42895d31d045aaaec62329f08b5cade66850f250a2e8ec54a3a820af471927d27ad17a8649f43c992509ec9e98e9f030a14f88b9489f8b8c912317122b53455727)
(k 7 11 0x12eb90999ed2e4ed0ac929ea113e24ed155a445a8b548891214ab2d5722d49d215933d22a4ba061a303266977a94d5745855d99a5e7616a68aae4e4a45a8b54ed64359ea4cd2e2764ec909f3e96a2449f25c8535ae42d4aca44d63241ee064bd653ad19e9e4938d13d92734556bf15b938b94f893c5cb534556a3))
(k 7 11 0x3c9fc9755c9c12ebd14f51e06b14863a9b24e206b72061e49193b3d164ba9425cde0f28b13b8d91697679211e556b917e1e4bf1165aac54ac70d24489731d36455031dc8da5cc78e868a5c9e94f87a9699c5dea2f44d8bdb19bc43cde559dc9497a2f53e34556970c54cdeb175c85f9b4294b98c8b95ea7c285727a917345221b4909eb172d4d13c8914eaac3457a5285fa2cd148b3e4ea3)))
(br 139
(br 81
(k 6 9 0x67c9cd75ad2c93c3c2934b0b3294f22cd13419390f21ea594c6c232814b8bd37a9a5050f10f1952837c3e2b33)
(br 87
(k 6 10 0x4ec52956274a53dccd0838aac61e43c8349c359cc909417ba5d934312164acc22d6e21d9221d02029cecf2c9a6856e8287b25195294119b198385cc3e2b33)
(k 7 12 0x43c2ad4ac91364b89743c528b94b9571b0835292ef79d8ab22c2e4cf4b8bf528912971b27556730e6458575cace4e2fc4bccc4b9625fc6c4ed0699bde3a0a5c56668b2670f0b3137339ea431b6bad45a97e2670f0b922666bf4f88743cbf11610e735e8875a87310f335fa2499c1d422d439c3cbf528b92d45c96a8129422666b74b91b13b4fc3c5091b44a5d66cd)))
(br 142
(k 7 12 0x276890cd266f744adc25649e76897baac16b31126252a10b598a2444a5291a9d06360935a916a19585ca7c449292f522aa972b799afc24e81ac48392eb70b124e9d68aad5e2dc9092b4edeeab5ab242fccd9592b81868aaccf4ee4e2de6719)
(br 136
(k 7 11 0x95abc46d2740d5ec916e3dcb1579470f21e49e56456064ad6e0873dd2eaf9d99e8b067c9dea5c855ac48aa755ed124e2922f45cc54a5a3c9c3dd1b44973315591b1538dcc56e43c21d2f1b1622bd4b25d0f270b998bde762631b0558c691a5c9d9eb5)
(k 6 10 0x5896f0f0578a12c58eab8d8f728c2cd9a51a4c59a06b787866c3cf71ae166cd5bc6cdf410a3498cd2bd6e2dc5199a5bc3d195eccc8c883ccd7e878b3324939d881a36c926719081ac55f0f5b99e8b)))))
(br 129
(br 90
(br 142
(k 6 11 0x31cb315f4ed4a8a8a120f555f883ced669f1364bd661672f5fa4c4ae7e0e657cac6ba2ebe2257a24c9b9dadc167558d85c933552428cced16cf123286a3d5642ab)
(k 7 10 0x26ccf2cc2b28b5f9672708b439554989908b35a1eb25988b67ae45f9666785f96667d667a16667ae459b264209b449670d1665b84d9675944c5682cd19e2948ca5e43acc5cb3e7625ebf2cccf938a3146b72368733daf110b12942beb22864256431d75629b5b867a2c48522ab2ce4e2ccab20e2fc4c9ad1659b3d7241c4ed3eb331c276b13249d97a894dadc5190745b3d9b23))
(br 104
(k 7 11 0xb70939ae7a33e425f8b988aac26d6e28251d371d55b1c33e428a8b935e2219ea0afd198e8c71367aadc90a3a25cb77ab3e46a317e5b85b8bf649cd563253b21e4b992b722a60aae22064b1441ac51612e3ca54648f2b14dadc5891e30458921ac9e4c94e58a27f1d4e63e35aae46af)
(br 69
(br 103
(k 6 9 0xb93d4a3166cd18a1ac35a5d734f05aeab27488446aa4f535a7ae45669653e46f56092948d9abf0c12c466ae69f19)
(k 7 10 0xc90cecd49864d7466d050f3b08764cbc49cfe49cae0de2bb368323232648b93243255e21d66cd13ec19db5c25c4ba0f330b9998509fd9a870b366a4e5e49c7f4ce46bf10f948b3ceccd91864ac422592cda0844582c919a5793723064ac55e66d068e1f48918b2b2cd26464cd35d2f21a87a333b033507679dc8c8cc7666b7))
(br 76
(k 7 12 0x9f8ea5e06b37c6cab26e46bf1ea8c8f549d7ecf35c0f535cbd234d927558f5598f51273d646ab678cf6bb049d9560ee36a826b0ae27cd6b391abc97a4648ca0a95566b89333ca0aac55855d1d4f4dc8e3ac7)
(k 7 13 0xb717e5ba8c2469b5f88ea6d6e0f550afc8eadc2ccab7a8932365ba46b30b3254a13caad4a6bb1c638a31234da857e16244a6d6e2372f48d66cda09bc10750ac58e1731907b6bb255e48cd721e8dadc91b3d46182c711d4dd921128396495476324753b918b1146a119ac9a0add360f597a46c71264ed6e3265e2844d93ec991b3566254af19224683a5491a8d423d4af58b1d567d)))))
(br 89
(br 145
(br 87
(k 6 8 0x9ea4216d6366cec5059a3267b1b05393a0e4d89b9199da7aa09ae369f0a32fc939ad3228456d7e49cd699a0850a8c50b354e7b)
(br 102
(k 7 10 0x9caf44591f3d494a86da284f6236895e89dc7cbd2841d592f553d744f8955b89dc3453c649b508950fe53c3dea10f338b725c338b639a9e36895ed043693d0b645cee4e19ca322cc10a1bd6829c976964a63717)
(k 7 10 0x10722220eb52657b1b31c2f53f5a98f1d18e52d155a99246c8b24e5ba8ca0b1d0a19c7f24ec750a94136bd4b89b5094b43c8b94f1120ea16086b5b51514b889421ae76a75aae45b8974c8a5936972de82035af4de224991e59f4b27b1b8b89fc6c509122746d18450a32554c8a15cd2d4e52c27ea13254e47d3f46d2e93d7490853d2e6a9e9214f53593c5d82f5)))
(br 139
(k 7 10 0x41c6b99a890d733457cf6530f2ac8e9115281e5824ccf5ea5780e6939be928966afca0a7a449322dad727693a945fc742948144b36922233d5cad49e9822fd3d57825cc65bd6d9a2951d17eaf13635ab6cda093d2929ebd4b52bc578469133d7ab354ec9)
(br 151
(k 7 13 0x50a8c64b1c5181f5ea5c99b5553466d25424b87ab040ea5bb5b3592a71ae35d8e284bd1125254264a9c185422fca13c8ad9b49da4f49435929366d0417a9b8e8b93363227666c851126e9da4cbdac8992fc0974d99abdaca266244449a667a0bd4dcc51d19e4292ed749c5ad1240992cda489da945eb5c5389db248949b3682b5)
(k 7 11 0x10f276c906bb1d5667a649d86694255dac509573b8c866ced92a708928536939ae5195e324a492a5eadd9b411562dc50855a84f216ecd44d04995f8b72bca094ecd648ab26ecf19b3b5ac74678afa08a132449cb960aad4e49d3114157d124c6969eaac8f853a1e969ecec6b94b5cb3d6b11))))
(br 85
(br 145
(br 87
(k 7 9 0xb123a7ab14564a3a3afc1ae4e2fc8fc758e991622fd4228592162c7324fa24ebf4cd041ae7a4e5ee2464227b1b0b95b923217a9475064f170f28e972b50f259c488f2974a9397a84a9593ccfc628d72125c51973158e84e9f48f2b2c51ae4ed1)
(k 7 13 0x14b16f17296909ee22e689e43992f212baf75c84da3623e50a6def5d9885b22c4845bd74d19d936972365749ea6b177b9cdea2ba68c443f916f51a288847d743992ed17ab3e4ec11a24849d9e4f75c92105ea2536f75bad417a50afca59382f4a15f9413456e918e8bd132a11a2b75c84f62e1ada2a0c9c8b932a0bdc52c62c9e2e68b3c344e6b77aa8c3de3e5085fb04a1266622d464d051f095a0a854ac7))
(br 139
(k 6 10 0x6bad4f716a484af6bd0c17e50d26569d852abe8214260afcd7a9a86730d750d4b9494b5064e17f1d3d4448d667b5e6ea3)
(k 7 11 0x2e4af35c63893b1d2649cd75186bc3c639aec9aea64a718e4ed5e16ea36bd0433d5f14a2fd5e6bd0516286c131d4e49c98a6cb92864f44bbdea62928951b5d6a4ec22b459bae44bbd467c9c33d46d768c442fcf72c49916f410bf39b455e113431a21e4ba4ddee44a4d8e2921733b13749989aef70d7a4a77215a84c913410d167cdd471d)))
(br 145
(k 7 13 0x990cd184ce93828516689335b7b94e3f0d63dd172c8594c5324747a9369950875122cd2857a6f068d351724e997a8b95ea7c3354e37b1c53d7229e3a253314762223a9b14ecd14e2544ba14d64dae57a1724b9431d12ec57a85c92a629435b1429b29e5a9ad5eb70a72fcb5988d12fcb58e898a6c8cb357acf)
(br 139
(k 6 9 0xc122a3d52e44adc8e9325c89bc74cf087448cf29696214cd2c68ec566ed7a4ad494888cf44469f296bc3c52a221427ab04a5378cd142aaa6f1d12ef55b8cd0b2a5252bd4459ebf)
(br 151
(k 7 10 0x99142668cd678f504a9f52ecd5b8909a2972e450addaf1914944a3a668a5840a252e87265ae344a4a2466a96a767ad42152e9387ac9c4548993a9c19a5caf50a9719ac7499271a297088d552224d9aa767868a145a9a29717b15089868bd2cb356ebf)
(k 6 9 0x2d44764ebf05069a2e4695eafd378e8a5244cd0de5f92f1915d6b93153d0a668cd13330b5ea70f94adc23ecd35e3226ebf8e8539a2bf0d73c85266ed744ad622cf))))))))))))
(br 104
(br 123
(br 97
(br 125
(k 7 11 0x91a845257a9d04cd0549222b94f89f29298a856ec122a4b62e9792f48e8219f179c83165a246839e9a4b988816f1f48ec705087a5e8741c4662a922e8a817d3262c8cc122298a9226a98d1cbf154f91512f43c443b8be08535adc5f2862b179c897c45ae0db3145e1ea3)
(br 145
(k 7 11 0x63982a713141adc1d451a36723e4a123ea72bd222349d12241d32af64888a7c3254e9d1922453e234835baa6966b11a5084ca9e1e234a12dc5b8bd50d6e7223e88a74ac9117aaa4485394cabd927b19e4c95e4e8f54451a26542444a19c854cc47ad2e1e18aa92bc2be0b43034aa49da6854d6d331364a2c88a3e416624c68e2744ea86729b)
(k 6 9 0x64c7c64c5c9887f7cc3c2fc4eb262e0c1a59369f242c9829310f645906f91f2cb87ccc6ba2e26c8b297475f8a12627b22e1e0915794b4ebe59313)))
(br 101
(k 7 11 0x83ae482c55110c98284bb262208382aa448ad45a890a228fb252eb949cec28b2b4cd5e2a57246c4b90f98cee22266af7cadc88b3c4399e4e44e4eab70ea43b2487c54998759dbe55e2bca4a721bd228787364a5c3ee7287a8d7243c4bb25eb17)
(br 125
(br 107
(k 5 8 0x28c98c1425c41a7c9b5a820e629f136cf24d524c49321c2e4c543cbd4711)
(k 7 11 0x5253ea324c51d1191a6c4f88b28e468bc4c28e2e113239882253f3188ae458e3e8d94758d3988a2a4e428e7317131a38a943843a8e7264c46264451522c8aa4c4569220a9143e624bc2fa9b2329f179ca8d72b71472747591811651d1e62871372389b1c8a8b12a6222368acc53909d94591a2c934fc45720a94fc4414c9354ce626cf))
(k 7 11 0xa11498b99ebf091bd56e578f90f9a1a62b913191bd57e9f1354f5ea2de630f0b5978b567b5c968b90f7475f898ade1e4e50f16e63a2e4614b5bad4284a5cc68e8bafc90a823584f215153e941485424eca1988c7262b7958c716ea19cc8d3713))))
(br 103
(br 81
(br 107
(k 6 11 0x46c8db040978d9e71f44441a230360c645b89fc0d8a52c8fbcc90a330360c145b911222b78daaca588355845cb51f7992d22a4494f4908acdcfa2933744c463646c8c92182d2e06b5)
(br 142
(k 7 9 0xcb40c9b0f2c30bf48d3618f2312263c0d5648c549132d65d9c6595632ca4c6e2e2d4bf33905106ab6397c79861c4493b2cf591893afcb58d86781a2c4cc1bd3655cfe2627e8faae0626f1125b3111248d2636b7)
(br 121
(k 5 7 0x11f4651b0c582c9c47e0a40c5fccd278cb0cf511b2f84fe6305465f313)
(k 7 12 0xfab5246f50bd29e46c31177a9191354c69642a067d0853e92398a6c3ea4616e7d8ca5b3989a0c8d87cd2d0e13993c8dea1972321c1ac7d2fe971720a32e4632d7e55c9d869f10344ca4c6d7e26693a36bf2372d18689c85398b817f2d93c6d137c865c6c899ea49e0665c845596f399191318681c842de274922e4f53189be60a91))))
(br 99
(k 7 10 0x30cfb16a48d56227317d84d8a72ad8723226fb9c9d4818c37d87da74266db2d13b152074789a0c54a06136a96192340c91b0c4b6068dc4d562ac4e96e2371354a6c4c89b54b0df71d23282869226871f6c3548972428ca0d6244c1073b8cbfd6af3)
(br 90
(br 101
(k 6 9 0x4ea2a25d7e4e425e2e79d264e9107d99d2746d260fe8193d4864e9155896a369111b49c744651d45bcd2eb9098a2c93549394651b2329cc0d3aff)
(br 85
(k 6 7 0xd3270d68ec6c90a0a8ec0c8189ec6d3e1271b06b90c0d22b911d246071311d09acf5164bc4636d7)
(k 7 10 0x20c2cc648ec6c5c891232837fa3a4451d10e82a5dae8b11d3fd2e0205af199da5e0606b4bcec4bc6d261036bc846ba7b1b08f9e8937f869267036bc649ca331d45bcc8182063288b5d2e2268e91d4bccc51cb78989d8ec0c17e978ec6d2646d1913f1122241663151111e7498d8b781c744cd038c92f8d84ed2f0388b5d16fb)))
(br 96
(k 7 11 0x4fbd47aa464e0d68fae47ca46918da26ab12e5b8a39fe2623e88a7d724c48da671913e4b937116bbec0feab9387aa232345b0c47c2664da5e3f3104da5e3f218286bbec969f21dcbd23e9e9ae623fcb935e42972fe361ae53a4e7322c6b9724d8b64f47f9af4b3b8d726d7a978cbcc172464fb6ba2c828d745b0d523d4832455703)
(br 85
(k 6 10 0x10391b0c247272231b5c8711ad869f0a3a2b0346c9f5c84ac0c41e468b61c74486aa2548996a2e40c8dcc48d8d72191898c8d1330c90c0e0a9122616f1d44636d7)
(br 125
(k 6 10 0x1262068b5ba44458f34ba6c2071d445262068b5bb5c8aa3a1263cccc79cfd2e2dc25e3a0f31d6ba4e0635c9711d49ade3625f1b2cb194449992b1d1312160b1545ae4339ae4bd0ec3)
(k 7 11 0x2dc1ae8b8cbcc3fc9f3cc4f93d45c8d72cb206266f33fd1620640e0e8b91b0c0a72d9373361927799276585b06793a0f230c347666cb24e09b2dc851948e66f34583cd0ec31e648a3a8b1865bb2e07051724886b22e3a24cc56b88c91b8fa6c81a3e485312ca8b82823517658cae5e62464890548d3e1ad052563a46498a4f0579ae59697)))))))
(br 138
(br 97
(br 78
(k 7 10 0xfa1f646ab08354946fb1234c9f2bf24e246f95f8a37d83eda49ec447d8af629ae478a3a26af3ece61e79088a1f31548fba491729c3a956c722248d3589c3c31e26fb9c89ca6b0f13989c8df2a11ae2be56999137f8831aea31428b9786731c40d34bd264578ce9394e7514e28483264ab63ce64719)
(br 96
(k 6 10 0x489af05106a59570f3ec5044cc15194195620a51a3c4152f48cea2ea0ca595e5192b52e1e870a37ca4542a7)
(br 87
(k 6 8 0x3150f1054888c9acc554a0c26a7d4c889d05054898aab1224d54f48d32bf2660f723ad891c1448afe562829cc3c3c8d248a57052827ca7290c8d8aa1)
(br 99
(k 5 7 0xab04865655cfd4ea10a1978a13ee6226c7da0c49a867ea9)
(br 84
(k 7 10 0x32cc50cafb20c40cea41483214499d48298a87b1a844ad4e4d9f626d5643d060ea82a4c828ea3da9c244ba3aa5e314879a6228750cfc4bc4396f053ed26414fb43cfe7921e1746582819543054990f48c32c158a8b)
(k 7 11 0x26430a849997e7da1e9110e429224c8a1538fb3f865a46a124e3fbeccf6310529c935c8a74c84cce49308c984f6a75094924c5f942a748cfc2fd2617e990ce439aea162a2c5b87d91187ae4bd3f819e924cc74a0a730f16e9135d8a79))))))
(br 101
(br 127
(k 6 9 0xa1207051164988b26e9d2dc878191d8dad45488b46d4210eb52fd3ac7105a1841922465393acde0623a9cac646af)
(br 87
(k 7 11 0x2a70524e49c8ec0e8eab087aae222ac9cc3e2e4848ca7c9ca32ab91a740f3478292b44488c9c9cc7556267051431d5b90f4854121f398b88b8ae5ba8f4510655aa43ca42b909f829571922e55ce646b1)
(k 7 12 0x9731e0b2b46c2d45aa769291c9c2fd3a10358ce448d7e82a256a518a350490c8c45c155228c50512bf48c745589f24c85828ab08ba3a4d6a2369f0611e4898292655905116fb43d1c27d632345d46b9)))
(br 125
(k 7 11 0x21c8ba6c9322e91a0688b0417a9fa39272931d8ba8c8890324c82b04a4a669c84ce8f0598a8d7240ca3ccd238989111b22d129b11b22e2641572a9266ba889b193152636a38eadc2732389845adcab1565ba6e3ac71115181e572a3498a331cbd13f51a4c46d462258f115589b40c8b2a4c1133a4a724451249a8d6e2ac83043956a12de920ff1b88a8e2ed7)
(br 129
(k 7 11 0x474474b949cbd2323aff12b82a4689893246a084cabe72ab8e91d4e5fec711f5184cd1f49a570557822c9b99a5e1267d12662d26570589845937397f889ce41f6274112b82d263ab703c972af8290f21f1d08ea6d120f2af49c156e232828635aa6dfed7)
(br 85
(k 7 10 0x27ca08bf7ca44123415fc749e826f1144c5d46d71538d93f5184ecc4a9ce61e4d49cb1cd72569caddf214649b1c8fadc31c6bc65274c5160c143cc5474782c4c938b70573ea3ec78991f18e5cc463a0fa990a1458a141b1c4888363a74548799cb155f23)
(k 7 10 0x5ecc4a3a84919477fabc4592357adc5b97e13182a82935a84e4bf20e5e871065497e93106b750b1c938579ec935388724d8e2969f24dae20a5fccc8ca0a91cfc35d425e86bc163f4b0a15e9398f9170f5b849afc2e57e9f1315256e4c51116f495fc745b8b705bd2e92b58bb5e36a3))))))
(br 98
(br 97
(br 87
(k 7 10 0x325571123f050c92acbf8e895afcab88854cac549231f829ec2ad922ad52206c92ae43072722ae4e4150f99889ce656f928e44c48c8448afc4891e998f645b26b64147ccf481c848bce65624f5b27254d1c8888b8ee959cc7d5723)
(k 7 11 0x48c55c1c52e0a559f67f20a7d87f55c0ca0a2229e4683841cac438feab98c3c9190344c81c8cf648d0583a2c23f39799414860a2ae220a937c14bf14745c3c43d1f79aae6240c829317985ba8f3f8ec4c8e91d7d8b70f2d782c7cf61e4508f255ce43b94ea9081d1d1f3b94e999190545c4c60b272631f24e98a3f0f15687c8df2a3))
(br 85
(br 107
(k 6 10 0x4744b62e88a8c88b1c4595e3e488a258e141a3b1d4b02acc44f448f71f51c4c22497ac96e28e2e1164baa456d1f51a26231b093c4d1746c4e4be7cc7d4627298a5b1346d8ef3)
(k 7 12 0x23e44add4647c44a0b036388b21ea3095a2539889f24e5314b5e6c743c4c4750f44887a25822643cd234cb057e12e790a339aa450626894448d8898e913a3bcd8ef521e2a63a64a7a8f864c9c2eaa47cce62628f2147460c460611112e54d061e1e4a98e8751630f9c9935b2724e952589210794a93b592a4a188b89ce58f472222548f9cc7e46af))
(br 81
(k 7 11 0x4bd230878990f7abcc3ec265232337848c74f61124b9e482a452617b233d493a8f134f829d231311da489943e62f579afc8e89cc7dea21ef508925eb71d8d93948df617e52e0a4cdf74712d48cd23c90520b0344c747cc3c91a1e21df73989adc5b85bd2e0a8781e48982ade061ec52e268fc15e627c50ade364449f3cc88a4c8ba22c11174755b44840d131160addf6d7)
(k 6 10 0x3ca5d053255eb712d12f056383d93f418a94bc14888b782b255e5fa4c5b8b763849aa4b76bbec5494e5f822d5b988879cac487926a921e1cd1d5f88ea4ed782a9d8ef3))))
(br 143
(br 101
(k 7 13 0x49d1b2367cad4a32627cb1c0caf3276794b51b5ca5c48c48e72889e42acf34b8975ba5440e93055c8b924e7f9e44b931475367fc14938ff81a1d6a474ff638499562450e23a9749d3eb951a2446d034d88da6d523fd8e21eb90cf1d51828ca940d338c95928c3daae732357ac44d90e559463fd1da685162eaf15f1d4b8ab474c33cc24d6aff9890328c2ad36c725c566325643ccf4a39cabe469d)
(br 97
(br 78
(k 7 13 0x7b18e518c79183da9e1e8d2727c91d35c8ec0c97cac51bcc29cea26c7b6bd2e322227c9ee1e2bca731e46a124623a7b0f7235492b0f987a467b57b24648a34e51944443e72f39f9134448ca1ef39884cbcd1110349de7196087325a87ce49ea5a8cc9d4b7c91729c3db1e46ab20693927262875191148d8efb)
(k 6 9 0x10306b9ee3235e0aa3192c72bc4fd46fb20a9181ee1e91cfd46156828ab1d6473f6383a9ec48e56246a93db255e43c3f8e643d22ab122269193092115f193aa8582a7))
(br 99
(k 7 9 0x20a225927dc4c2dcc1978b5224c17fc0c649134487b4ec8c2be4643d1d2c56ea310589895c149ba5a891fe6ba5e06930d744e7e1d4d71af13988af21e64c4c98b5e0a113032624b513138e887a73137c85ba6c4eabe46ab)
(br 107
(k 6 11 0x82abc305fe9b296879058192f25eb78da8c142274894ba6d8220a9ca24474de43a5d6a25c8292e7c89a9ed42c112eb551bcc57856cb52de5a9fa249d518898d8485055aa5c415125aa8de6ab)
(k 7 13 0x11b23a58c0c40d12c109cc8e06af1823049110f47646476069744aac899fe399522d606236fb0b18e9ff034b91323a5360b0357a4c1571d818f91f2918d93144c96c75f648d4b43d1b538fb1727aa7c9ba464b89ca1d2345df63e5560fbb1cc60a911ea3e6270f04e5570f89a0629ab1995f71d4485c95e9f24682c3c3dc7562a3)))))
(br 153
(br 88
(k 7 10 0x21cff12e3ce069b2bc23a977d88ea4c3ea2c89a3a9b819035482329ec8d3703578af23b0351adc247314d9313d5521729f22e875188ca4220e2f072728c879214a9a093d2e539159b6c65415b90f46490c1d053dc8d5ecb)
(br 78
(k 7 13 0xbd103438974f843a5de6b51fe4f92110220c97acc65e6c109f518ff81919475237d8ff0a34ccc51979afc233235e89b25c9321d6a20f172428c919484f72357b2c24d527c883a7ca72727ca864645c4f94f231f21ecc13e4b61aef9a58579d646a115e838c88d1e691aa48e8cb91ce48ba3b190f24e53150be61e21f3f41d2309ebe65624687cf4f648d96af6482069991c85310cb0d6bd91c657ec3)
(k 7 9 0x2fc3050e4987b5f8d724cbd2856e2de36a318264850b06323fc89172285eaa30a17ab057ef30f61eb0f9f90f48c43cf6bf08ecfcf6a1518c91054860e7ccac2fc87a46a99e9ed5e4151924291a1e49d4b8ca8582c3)))
(br 158
(br 83
(k 6 8 0x444f50b76b8c135d571b0a32be8622ca30a388afe6216e8316eb52adaf13146878f54c636042c6d2eb5305aef312343c2757ef95192321e7ccad5e2ad82c3)
(k 7 11 0x7fa4c81a6c8192640d361fe7ac0d5244cf510f4fe267aa0d46b719208398c3cc97a93609b91a62ff5a841c8d46cb0c98d8832ae064b80f29b5bc0c40cf242a8c81a4eab02b9e44850a93b243c99255ce4fa2329c95249d924316a1e61e43d276495d1e464831529f1573903d2ae8e5ba36c935b2e46af))
(br 87
(k 7 9 0x257070fa5593f3da0f13082c653f3d9195060f031460869b0f27b81841aa48cce421c0c6494287a4e9f0479e4a1819ed962642bb24a924e8188f54c4493c64548a11ae07212322b28eb1e8689ce55723)
(k 7 11 0x1eb03020e630f325ea4db2c458475164dc0d6e43c8e9ff0365ad48784da867e7d91381887cc41bcab5cc8d96a31312763ee2281a245192628d035585593179a849310636a15167d89898a428cbcc2d46f20c93afe62cb7f8f32067b055d063a88a25eac7)))))))))
(br 96
(br 98
(br 125
(k 7 10 0x21e79879c345bc3e76a516e2de5611651ade1e29de6b90cf4b8a15387b25a50bcd462668b0a1a5a8c2751651c0d6ed70594189740d6e638a725c9f69883292449f46796e81a4626524890a35b89f59d3d2b5c87b19e5ba2ca0a1a9e9424183da2f2d4bd465931daf11)
(br 105
(br 122
(k 6 9 0xa32ac919e6a721e3cd463cd568901cd4e43bce3687a6427eb246d034c8875c848ae446ce64b87727c9781a66461469127cb928e47d3e997fc845293e44848ae54f11)
(k 7 11 0x1e6439164bd233cd32a12229790f918a14b5e66908b2aca73488bdcc53d3c45d2f2b5092b53e073b08b29cd24bcaec8d3252d239088b9a45262e8988852c448894148495d254aa17cc4c25c8b1bc88a1d4e55891a52889f2ab8783799e2853b4450ea74888710eab2368f8879d898a1d42a779ae42227cd2d460eea3142974888aa3ea379888a2499be41dc39a2a5b98a653eff))
(br 85
(k 7 11 0x1272bd0329226642988892a683130f7439117a88b57cac152f77a8a3a2d5e152af959212bcf58183d6472118e45cc431e475514e57a067b9472dd8f2b89a0c5ca46888a745e5246c5c95f2328a9ec4df20ee3e542a5038a95f254abcf5a0c3c888a948c54c45ea57890a231726290a65729f12389a4e116af2929ec9e5224ef50995284cc6d0f7aafc4b44ca854a7ab1e62f3)
(br 89
(k 6 8 0x246f50af132b99194b2bd03828f55fa7c578f52bd7ef30a0c8d5e3cd239886f2dcaf94854bd44fae6230f)
(br 121
(k 6 8 0x20c94a2c4594e28ca76b9316388b57c144594e578a5a6f2914e51d164ccc54608acc52952a2d8ea11ea14eaf95898c4c8a9ac45d4a4f84b4cc6d464551310e2658e4a4f9262a153c6cf6bf)
(k 7 11 0x123444f54fafc35e522e52999adc6b97e35e0acf0d79e95e98848d2e223e61e112d70a7a5add420eacf27c4f8693d56e8b1322dd27aa890a22592234ba39ed7e1237aa260fa2fd33217f850a65054a5af4b1ae5b8f535d9e8b818a11034459e26269165635b8f92247aa653ebf0ff4c917132ff262a094eb750b5c3e53e2624c6534b0fa975bc3e36a3))))))
(br 103
(br 107
(br 125
(k 6 10 0x3dd1514997c6c22c4d92b33266f78689b0b996a2cb78d90d81ca41955212f3f1e71b3b92f083978cd99a5d7a14a4cd3b20d6f2981c6440d164b89fa068b206832c88dbdd3711)
(k 7 12 0x8326e1af3041c86670327640c45b0d721131b30e6246d0330e22b51462e5e64a461916b981c140812da5d292a6ff8fa223fd118994b117336191b1523b9ea8b266a582dc6e3e7aa8c13db5d245ea663620ca72d6961369dbd427ca9206b25b2f6669779812e992d5124a5333ea8c3cc9f28c8fa5b0cab93da7a7e938b527aa7a5e7619b2999a2c3cd323cd6a9982052eb59d894ccc5296f3b45a0e0719))
(br 121
(br 140
(k 7 13 0x40c1f4a53d546991eb3314a4cdea8b09731d4afb14640d16c30ee81881a96994cdeabf206619334587340c4390335a2d3e22cb54ccfb4bae434d7234d86106c7186d31729d9fe973b841b0d7a4cc97a96939ac1ed2e20da73b13b4bd334b93341a2deaa71334588f97a7accd460ee7aa9ca397b15698a4c6d2f4ecfb2762d8a5205234edea1633b5eccd2e9b)
(br 152
(k 6 12 0xb926c2f63626e5a97246948992e44b85eccc3ba659a9b15d1574ba6e76a78da2ad323e5e8772364567e974d83363e975c89e8f45ea3e6553bec2a4bd1f653c7d124cd7305252969eabf)
(k 7 10 0x9904dbfc4d94f3b528bf66c344cd36538a769881a657ef513b3d52e1334dc7e0a13d81a2d6a3d5035f86b22c35a5c8f89a8aa6c9da9da6b908dc7c61c0d2a26ca730c69b361a04b94ed386cec25e0a29da71f035a2d2e5fc0d73290cd868435a73b47d72f9)))
(br 79
(br 136
(k 7 11 0xa51a69b0bf34c9e9954b0d136891f63ed869518629da6f503c92244d0c448f23dcdb2344d561e48c8359967a4497e8b8185392f1b09ba5f494dbdca3c0df608f2329e9ac35a9265a5ad43c922ab1317bbed86b9)
(br 124
(k 5 6 0x4dc4c99b0c618bf34d9b0d0a3898cd698d361a549a88faae262ad86b9)
(br 140
(k 7 10 0x172fb2967db0c7a99ad323e938bd40e661f6b940c14669723d5031713340d4b49d8629c35a559a34d3640d1f5cc8c116c39391351839a2a9b1364ab0ca53d42f4b24789b8fb35a61acc33ec45ae45cc160747)
(k 7 10 0x3348199b232069508b30cf234c359362cc8d32f5123558a18f52fd23414d68b81891c14a5ad491aad86b911f3d5a647df62acfb34c448c33ed732d136bd47c0caab4cbd646246899f6891f68fae60b31))))
(br 72
(k 7 10 0x1a71b1a7130ee48c668b13bb4d371f44444c39bec66b4c699050e7117dd8e62890fb40e5234df2222fb4a66295045afe064455609953c8453c45a6f5098a4288a52a7698772066b29d8630c2251588bec416624482d9cccd94b4d3627aaa87d19516224db111279a8b794a43033d556b9)
(br 65
(br 170
(k 7 10 0x12f8ca22fb1338c933230a76987cc7c69c44fa31ca327a1f53a4f4d88c9f60713119296d353b0c909f23ec81a8c1ce5e91a9c14f3b69ac632cd09d2068b8ab26e46999092334e2230d1323e29e5ed340e32f5)
(k 7 10 0x45a76d322a5bbec22c8cceda612a73223157da06a521a4493122319308fb34c4daf62a444f913226d133122226d7b19a59193ee071308caf5464660647d4920b3117a5194a53c65a648d0512f5896e34d4f197db348c8a5840beda7195392ac311348cc740d56445a614ed340e32f5))
(k 6 9 0x4eb4c89a8c265eaab0bf2acc33ee6234dea2aca330c4398605b44c7d9a243234cd2f7ab4e32a70bf40d4617b314658614647cf553c65a60d3668a761c65f695))))))
(br 123
(br 97
(br 125
(k 6 9 0x16e5653f058fcc4868b93263e2557a13b15434a7c3cd70ee86b25432904ed265e43429ea164d26522567a1af05136ab13650a1e6bca66311)
(br 77
(k 6 10 0xab34c54a0b3304467b1f4bc97cc53e45c98c4e8e6bd2c7a855c467a2ad059893d28490bd488cc68f23)
(k 7 13 0x2544fae43ba84869ea82891cc529508a13d592a7090d7d92829a613d5ca44c991894b24d71298fa229505aa0a9f35e3e88ae4648c929298a52873289f324eea1222f5a59ac6487ac3d2a6b90543c64a9298994919dc43cc991bd5427b14b869237a891a7c4f622915c89890f3266b131ea98c8d42ab)))
(br 105
(k 7 11 0x1427c850b26530d2221572950886a233b12b8fa23230e64be2a9f4dcc4888b19887b22e8711250aac9e3e49aa7b112473130a2b131314f8fb4ac64c7c113314353e43ced4e4353122e21d4f2950b34878a728cfb26e2e1373b21f1143836a4556b92422ac4d9563361f314864621cab13e23f3b2432355a9e22f5)
(br 125
(k 6 8 0x24e13651add726bca4978d721e89ade7625258ccd2e60ab78fcc42acb1a6e620ab98d1cc98989f14951546b75c88d92f4da7daf11)
(k 7 11 0x5bd2c5ba2ebf27a7a9429893195c8c27d7e8790f26e4616ebf1113d57e9f13e4c56e4b9530f13797b5e36a32927aa625c87ac5c98a1a2452b50d04c9398912630f5189493d88a42b923e224b98895d2a543310aea24992a6621f464a9e221ac7d28642f5918f91354c68f1127a90a6295c8c435313d4484f54ca868e4c6574113d7cc3c2fe1a09e93d05ea22f491534150b2626ab))))
(br 88
(br 122
(k 7 10 0x2cc599e62ce230f087a4e81d051f59aac88855a2e46798a39e7213c89724699c0c48d338196479cc532bf166558b38b92f296a3c8c3ecce1a116538faab2361f63eb388b2448d5614e20d2745b1de6818f324679a9d178f830bce6719)
(br 140
(br 87
(k 5 8 0x1033cc5f94e7108b5f841992b7334959e7154d9f422e0622de695)
(k 7 13 0x31cd31a6bd12b1140c28f4b49e22819f47994640d66255a62fc64acca340c5991651b4cfaff08997e5995311459463cd2e10e3fc9e8b10e538ee33cec21d7b1523e3b8895ea5da651cff81a6c7d9462fc1f676a76993b0ce2cadc69a544d906bf818fb28c7d92b031e6c72fceea51f68f83ecccfb8192b0fac904f54d8bc7c36af5129f25206744a7e3ea76993b45cfb1924fc0c2253e87af566cd))
(br 152
(k 7 10 0x99a1efb1567da52c72cc6694ea38a3a6cd243d0d2470594b4c4a5660c24da529504fb3491a5e0a5aa25a6bd0fb4a9293e8831132ccd3538a5ac69b7dc148a8ab34e8eb544c44879567d899698b3132d30fb598fb06f66a9da6898283fcab69a256b1f)
(k 7 11 0x2ccd366ca41172b81c44819f6599035f9a640cf357a5417f3381826e36b1a8f234cd5e1035f964a907fafcb254bcc2fc8195e0ef3b69a6cb2c9908a91a644cfb40e8e03e985a657c4e7ac9888ab3ec4ee830f19af30529c429da6899d848aacb393b26530d))))
(br 83
(br 148
(br 121
(k 7 11 0x5cc1461a4e64a32172d39d9dc46d278c8559f727828c387887ae44ab0d3b69c7c46506325052552e4357eaf06b28e9669a1e21c8b5c88dbec99a36a5c65ae35cb92424aa94879d82fe2b5d0bf8d8a32fe1f3510e5197e61c34619ae950c743d86a9988fb20a8fcc4a7a9a5492b192327dd264ea1)
(br 97
(k 7 11 0xfb34ca59f652ccd95c3c35d0f868d34ad04699ae878915cc14698bd0d38fa55f617b3352d063ee1e3edae17b4b33469a56571924e3999a132655486b21ccd86b2429e1ae334b9991531c63b250f9192718f05122a312743e32957d89099aaf29682a421ad2ac70a5d248797a424a8838ce7766b4e56a1)
(k 7 10 0x2bc2dd42d719218e9b91aac0b74be32a16b88c8899eb5c50b3592414a117a50b343dabc66b2646b30ab2dd36254284e6bf52828d6e9143d72147170a5a8546b76bbec439564ec4bd0e9da854a284558a143cad0f5c88f9bc19295cbd4246d0f236a19da1d9ad3)))
(br 138
(br 140
(k 7 14 0x246fb2ac91b4c4e90221ea34cb0c518976b9a6f30699872f48eb22acc37c923246c33fd325b2920fb2b26644e574512789d25f246cd309921cab618ab699f74743c0f6a322e268d9f6d70f952489a4f213ebce82a11869193344de624679acc50b0cab939231af05246cd7d87520546bd10599a567f92b9189b22c1ec875fc6c49e9aa2cade6af)
(k 7 11 0x3ec5a9411a6b5888b5166799a70516a3ecf382af42ae367d9a71144cc444a422be8226aa4ad448d1b57d05f30d1560cb310cb21829052ad213e56a095a056a5fbcd5e3ecd345c48aac8b8d343956b50fb34d030588ae43cc79a472b26572888528d348ccb61089d057f0d7c87d9e6bd0a5799fe990c3828f3a0a22a913288ae6623cd17257110a38d8a3898bf79d048b92b88852cc5e6d312b88bee92a1))
(br 143
(br 140
(k 7 10 0x97b5c91aac2e4cda5a7e3fd3b1af2f8dacc528b35c851add9afb087518b94b94d4ee4e4f55e25e378f6976bbcc204831f620e469d6392b578ada96a124e8792779bed462ac23d8e99d2c63a4f2b2969f8f393bece6c313e25de62854a13b40bcd721d44aa7cab2424aa669dbcdea0c24bce651d2d860a6a26c71712a12d3b0ce9b44a7c4a9234cb0d9ad3)
(br 152
(k 7 11 0x799870f1325caac2a67a30cee4d972fb156246cd30c7d4c8994eb4c30cab8789969891a65f6156d34499487a466990f18f2334cee43d237a869cac3d4c391aa53a3cc5998f23156d319afb44a844d8d33ed11a4887a1c89aad1234cab5cad435cc326c48d86d30ab3ccc395a85323ecf32cc31e56c326d525c8f312779acc4f95666b4c69bed1305)
(k 7 11 0x4ce4687cd48789b2ad9282cf45c844d12c97a849e26c99a861a26c9095d2d86d33ee9210f8da8ca5844b2636b32ac64b0c449862e54955b4cfb9ec44a49724ad4b0ee95d549ec35924ec284c9618997a9d49727697a2f4b0ea4ee2ecd69826ae60b21)))
(br 153
(br 140
(k 7 10 0x7daddaea317210e8b28daef31725290e21d9ad3165274e61e74951b0c12aa3668f36b873054a967550a8d86bd14625c3d9cc9b0de41825cbca34bb5de6246a36183353f231162830d3084aced2ef369bd45190f4ac91a2e82b24669528361843afc43a0d2710e50906a925de6af)
(k 7 11 0x79cf46199a93a261a67db351386a844ae1e2fcc38ba263cc919e6d307f3099ac386bd42bc8da26a19aa7a3cc64b0cd386be45f813e89265a6f52f6460a15fc6c49ca97ac3de6284bd82cc47990d698a33ccc35780e7494c57ef320e95b0c5188b21d724b96566b4d4214626450ae5e6bf17221af34b92366b4deb21))
(br 136
(k 7 11 0x157230ab9f8a3a5c4c87b0c35d4613eb508744b25661674955c6c25687448236873e912c9a584ed92a5192f530cc215697c8d2b1174ee931b3992ed319228c976b98634c69a945190664b5c87b0cb21573f22f1b4d82a56f3130e96fb)
(k 7 11 0x3262679c340c393cbcf38cbec2ae36236f36b9664c50d3eda73b0d38da1e153550c35490d46d0f4c996461572323626646d39081cd5727186559e70f21ed30ab3ce1e89a08d343d2764bd446e2e919234ad8648d1b2468d9cc43d6b2724e8da5de6af))))))
(br 78
(br 153
(br 95
(k 6 9 0x1fe79cc48c8b745c45bfe92a112345a26525ff031e63fd2327d173cc81a664208b4fc8d170c251bce32f5)
(br 107
(k 7 9 0x1193ec44a067a9035ba2c8a9314552e0de7310e9ea5e321e72113d79c660622a4f632f37da6c44d164c56a64929878819ac5b2529b129819ea50a2e32c31f613e40cf579a0e3210379a2f195a845a1c45936c30e64aadd42a3)
(k 6 12 0x44d42a30ff818a31cd03489929b10e4f8bd1363fd0ea18a88cbd52ed3064c0e327a91920cd34a851be498ca4a3a4664c648c9f241454c84f921f290a9949457cc64de3e66a5b592870d64dadd42c3)))
(br 143
(br 97
(k 7 12 0x694dad44f52b26c63a0e0a4c498ca5f669a5488a624842dce66391127d2e920d2388c93e906c718ed340d36a11274782ea4683638836b8c740cb3256d73e854adcc706b1bcb264a3c63a0c939277992981a1c6b98e7d508699f6753cc9f18e834ac64908a18889fc0c23cea6b8c741d2e32f5)
(k 6 11 0xa31196b8977aacc18e699662cdae89988bd3e428d6f49508989fe9b1663fe0626caca8de6d78cad415713518ab0f339a2a4ba6da71709ec4e228c891294559e65ba6e62fb))
(br 138
(k 7 9 0x2ccd35a9f60d35a9f68988cc420cf34d8fb6b879b0c9bbfc29b377f9e630e52d781c6488882b0d115485bbec82835cae96c39483ec4cff0b794a9a1465bbee8ed729aa2a62242f94a68ec38c8fb49d133fc22719226fba388896f4b95b0c40dfe8b9867db5e92a1)
(k 7 11 0x166699e610634cb7489e69b7dcc40defb0fb48aad7e59c9c29f19798f38b851bcca58a381addf6d711e40dae0d781c64fa1a67dcb4445039ec143a907194a869c5d0740c52e564ae1e4ad0f91cc481931a582232b40d0ea90ea95308953ec6542c3))))
(br 138
(br 68
(br 136
(k 6 9 0x16efb49c2fcd3a4bfc20628df6b7292ab488ab878ab45cfb4fae414951cde362d60609b8189b51addf6d7)
(br 140
(k 7 10 0xd31e69b35c5c99a7f8f36b96c2ccbf79a262469f266459f6b766854a0ab72562b29b05baca8e66f36b9370f391d05ff03149898599a69f48d9a34c34d329f07da0bcdfe0cda0aa42de53496ba844bd133fcf34d8fb1324fb4c879f6b3669593fc8d96ab31364bbcc79bedaebd)
(k 6 9 0x34c43bce1acd2e42de063ed42d715659935798ff2523fda67d9275d682f3a48d33fc879f6f316a998d32ddf7058f85bbec7d98ef32ac8d87f25de67dacc3ccb327d9a4bcf34d8f37fb4d7b31)))
(k 7 10 0x5aa6c6189b2fd57110d72465aa6df216a9b5e9133cc79a6c9ba4687d6c5fc6d5f0d0fb618c31f661c44af4f8af0ab9e9a67dc461e2cc87a0ac33edaeb914617f232471355889c6c91c3d6627cc72464a62ebf7d898c3c3e4994d99a9f6988bbedae282f94a4948659a97e26cbf3368235df7490d321e7dace9e28efb4d8294932921a995fcc5e6a1))
(br 105
(k 5 8 0x4c44f826de7194bccc7f93155ad42e4cd79bec26dfe0aba2bcd7226c525451374d4fc659b17)
(k 7 11 0x2ac2329b81881a6c66a0d2efb1f6206b1bee8e3ee1ea3064a6d6a0b7989929b7db1c284a93348c96a971e694c0d36414b544494c0c3fd323fd6b1b20a2666216b1b4ce32f351b5c4ecf36b896a0ad712782bcd0f9884ba4ef340e321fec92369d89dc65317fb5c7f89714d5667b036ba4ef35aa2e09779a6c93a1e0b69779ae41025ea5de616ec98cb35f6b3)))))))))
(br 100
(br 98
(br 105
(br 144
(k 7 11 0x14e3ea5d030c229cf7398a723e7d2852e81a944b93b41d4e40d2b22f61528a745d5f1d1561f4a5245034f88b2454e40d5f1312e2656625c4f52e7d57bfc8192240d42244f941d4e27a7d2648ea85562575d52d0352b0c21c9959850a2c995583bcecc3498935789924c59861528da8b20e91538f756d330771ae464f4f78bd3c1dcf64f4d6ff27a9583eabccb2989329cf73fd1f23f173bced2eb9)
(br 136
(k 7 10 0xa52bc86ac45292b48dea5247ba26f93eaac5789eabdf213f4b5288f9f4a55989ebe48f9ef3b236ff4bc5c21c9f59bec4e8b93d455a9487a589113b9ea947aa1cc24bd234744bd2b5292341052e772f52bece647455bd4528b1559273b4ba9c53956226af226ab3d87b0daab9192b7c8614bc8188fa5c4c9ebdd4ac3)
(br 160
(k 7 10 0x4ba8497a464b88724ca183a442b6997f891a1e89a65eab311d48c86a85ea1237ba858628443a1626ab27a9787924448d2f86985ea25c911859620e7325c910f74be1a6150a941174ba467a21626af21a2463a8989f25dfe24c91ce48511b8ba5d5eb1)
(k 7 11 0x8b9267aa9c4babc4f62eb309748d5e1ad4e910b997917103237b88989a848f89729e462cc18e76978b92312f17578a7a063a1ecb322626b10a53c8a507921c919ad86af12e3690748cd61eaa541d0ea748853c6c7dc34539872f50825ca79da9421a8b4986d2454e1434f21a53ced2eb91225292e1b49753abd632924617257c5d0204ea9caf89ce542f9))))
(br 87
(br 97
(br 144
(k 6 10 0x22caf97e244489ec3d96e8b91d6c939079993d4cc508ef2791b2c0b239c9d7e91cac48d2b20c7d49d3a22d4a23a8550aac95a7248e6606b959972319683aae8f03)
(k 7 10 0x9190e7caa422e91d8672812461ec5fa95072072394a445244892342afe5248c95be489a46f72467cc1672a10e6938a51ef1d1078ea055221441e6691bdc49d0a41d53135097717e3ce273f0cb8bc8c87c1d234124e16c93a2cab89a062ac5f9ec5fa942a67af99592b28e7bab68b32c5fca454c145093a429051acf754aae4711))
(br 69
(k 7 11 0x5f9ee852c51348c4391b8ba46b30f9999330b39b92e879d87cccd6e50c4849dcf5f3332ce2e2a4911278bd8511143052b69e93d99ac64149f93c843b84e61f1749cae5bac646cb22248e4216e91a44a126e95c84bf0b751e56b194832adc5bc8e6703043a467a8294189815e473924652ca562f3)
(br 83
(k 4 6 0x830a15f9ec409215284990f3b46d52b3)
(br 62
(k 7 10 0x129485110f9498f6f314f88a424449d8799ec854ab31233e62290a82ab0f748891247395894549d390b258d3e2207952ac42c64683a46821626d214970b29d2444e8795291705129a573b4b9234929e939278b9fe2148ba5e762152791cf642cb)
(k 6 10 0x4792e23c8525ca6ab27625e36b310649d39071558f74f50258aa51e1dc6320d22106b72ad2e1629f13a52a0c52a1c2890a3c88738a5c838b12c32191a44a6cb)))))
(br 84
(br 97
(k 7 12 0x29691957211e488a7b05222871663d9560f3236583c92329505f61ec7a9accb999fc4f89153905499053f8fb20f2b43c3c41d3e1acb33f888cbd0512655c84ef030f9998888f68714ad79588995c82a7a8999c9ea264454ad7328a14a443c45ea15b51e232b48c8ea0a7c83c8b22ec854b2725614b21a3c0cee8b2964b5113d6464cd233d94110f117d9960ee3fc8d5624288a9499be450cee7ac8d16f7)
(k 7 13 0x459fe8708b58829e368788bd43d50e3ed2640d113d516a509f9189383845a2e99c84f71f60a6978b92345cf345c9c27cce10f499dc9f459174b9ef3b528f74a45290f25c9f9d89f918b179a2c4b91688c5dea7fb2c7d9e612144516a511679be4a0a5d563dc4ce2e79a2c55a5c8791799a427bbe596d7))
(k 6 9 0x2fc4492388adc17f1114b21899aeab16ecb2c2509f220b331571348e4248d4f2261cc41d2d4a7ca473d1f291afe22c3))))
(br 123
(br 122
(k 7 10 0x8b94f112828b9521134163c4c2827d5f94254c8c5494241ccda09411531189941444a70ea94a844e52950b344a542a991b0c4ad6e2c4978b98622e61ca48b9871154b2c9492314b4b538186a186ca421d4e29587115c8a14a48399644d1e8692341d434123e11e6d91c4556d3)
(br 134
(br 97
(k 6 10 0x4a5117da9cab15e4c922549422a6227b24245cab2273d88933142fb32e52a50ab32e530709ca971f07b4592327898a72e4458f6a132e66f9)
(k 7 11 0x49c226a6d718e5494e2956a8b93949df31316e8b8c794852b1c29552d788bec558978b83ed56a5049a5d7224c612c54ab50839f68221e665a84f5737c9d4b18babe761f65aaadaecb0ca4494225c55984b16588ba9c44942ab8988ba9d9a22cfb089978534b9973b1124bc5c1f2cb9da4c23ea72d5179daad72d3))
(br 92
(k 7 11 0x2928894a932464c91348e2e227115aaac45a66266978b91145cab1f288a4d6acb14988923909119eb0c21c3593d28597174b845ced2b3ec6f1119788f9da1d4e25f2b3ec4ad4247a3e222f965888a25f73b498a5116a12967da9d862276724695a26f91498893d909f465c7c659215260ea10428db3b949137c89eced1388a3d56d3)
(k 7 10 0x19abf19ab722666b4c2d54acb24e1f7112d4d3898899f2911f68da27116baac579ae214af274a98982dd56226ab6399a897d883c74d709dc1cc6458f98babd9610b13699114748fa4ef923a3d95665c1d86a1))))
(br 88
(br 122
(k 7 10 0x40c87a4eb31e6c7246939033cc8b9e655c8e8e3cccb99abc998c7308659671729d3354c646582ccf566116ab13d91b2d5e63c441e6972468b40c53c6d660a722cea42acc29516cb548276a759c6d0323622d3f86bcd8e48d03246f31272a5228388f21c8352852a142f94a791412de0e913e8a50a92b96f2345b2d5f29)
(br 92
(br 105
(br 148
(k 6 10 0xb39ac9dc34a10819e54a284b3428b33687912e6d86a2c245364f68a116a132cafa7c5c8b859a146d43bec449222bc43cecdaa7)
(k 7 11 0x225232462accb2be2f3d0ab2469b2cc79a5e2e102970ce8953c7c538f64b853a248fa5eb625c79a9e473309342836a7a99a2c9ea6697309474ccaf1123cd1740a5c499174cd2e859cc648b89da5d4e45cfb29e8e29c5288521a5d4bc5e7b1114e22d421b4af8c86daa84dc5e3e244a7a76971264ba9429d1629d22499f67a20e9326c52a0ea70d650a5e6721))
(k 6 13 0x4cd16fb137031e6428a73ed214663e45c24e36436068b236a794acc12e91a2e0648d175592129f297984a52249c206b715e8e1ee535d4589f2de6649c45a162f2322e99c1d96af))
(br 134
(br 102
(k 6 11 0x3eca08379e4af22e530308b4a5e6c715e4b923091cce4248e82f3283170a145ca5364ec83c5ca093f232772953b4c8d9e643ca140e5234c69c5e3eb3)
(k 7 12 0x13640d4ab324e7fb2c4d81f516a565ad422cfa7f850acc9da36930f394a2d4ac706598503438b3638b51b4299854e2852e2849b0a52454e5098503899394cc0ee9d93c974d89f244a565cf5fed320e4b8bf2b248c8c9712e751b5160da4bbcc4bb4d4e41c975a8d310e8b9175493d7f8b51428b93b2d4a32d1b4e441c94c8d972714a3692983c0cfaaf))
(br 140
(k 7 12 0x69bfc4596a9b2bc23e6d599a650b3421cff0a145966a5638539431307d5396650a9459942ff698d3142b3669848f859b1c4d9335096626e3a2cdfed30faaf40859b3422d8e579667d36ce449d035788fa768199ad319aaf4d83cd16c719ad324e66abd4e40cd331d662267fb4c528d3539273eabc2bd1f4cda6cd50c8426c23ccea5116af6587d94f1b22d66a9)
(k 6 10 0x23d3993b2c4e49321566cd09b7f92e4283fc4dc5cf38fce52966b4c10e42c4c9c91f4cc6125e42ff6988b2729d0ab9093345a155e26a9c895a0e7d90b4d9aa1)))))
(br 83
(br 158
(br 105
(k 7 11 0x43a4c5293a2227d0c2a55a88948c4c9c92e25cb52949186abc245f252b0c23e4ed266140907276973e52248d1b44c59a3f3b908a527697276b512e9188ae412359d04c25044ed2386ca52205d4ba446188bd4449ea25697a2e91d04e222e7721a8da4cf5488a52650d22e49ae642cd)
(k 7 11 0x22e268907dcfd1b88845c85115288fbcd2ed72361e68dae5262273f43c529731b88acc1168da1cd75990d2230f61887b0c88acdeaa907f619f630cfb33845d12fb2cd163ec9789724e42b38db340a9408e28b2423896c1ec8b38902b1c8c25dfe43e2e91c6d662d4247275992e8114a204fa102975cc8491798a93353317e1667cc4cb658e475b4ad86af))
(br 148
(br 105
(k 7 12 0x618c3a5a1c296768ec8444911528a5a1d4319013ccb21528a54388390743a4435a95870d06d8882cd1f436768d266421664bcbc1dd2b9d8931869f21509070869f73f41d0e6d48ae4799864bd071671b43bd4524994364223e49ae52223497a1c9307352b0d42cd)
(k 7 10 0x1ae21deab313a0e719434f59fb0c5080caa98c93b0e6312a692a18d87a9433f61b3430ce230e222fc61b348b868ab3cc464a4c6de6d73343367e4eb0d4230c8dbcdeac72328ba460a9509ed232327acad8621b210915c943050a1398a14bafde6af))
(br 143
(br 144
(k 6 9 0xf334c799a67712f2b1662acf334cee25e575516a46d2e15f9daccf357955584b0985a6b9186799a630c57bcc79b4ec225d370d12f4ed6613b8da5c4babde6256af618cd4eda719)
(k 7 10 0x439278999b3515e698af34d7231caf34dea25caf08bb3512d3488639a72f09d638b31ed5e69c4c22566cd50ce46983ed6661b35524bc578b92bda705408639a72f18e24ec33cd5f051a659b35431904ec8759c6e5e2a47d92361a7491abe0a061aa5427a893236ab44b1c1eab32da364dabe26274b3294891ea4e6266198482a5da711))
(k 7 11 0x2256e43454c652607b45afca950bec23290afd5ef31427a8a10fef56687b4e84861a8c9eb23066964a92063249c9d3343a93aa9509ec2fe923e6327acad5ec30878c8f3112875c8cd19a61c6486a721164ba06325550d90ae5262768999b0d12221cf390ae55e4bc44a0e7cc4c52c6152a0e2e52f2112e83912cd50825d43191e661d05ead3))))
(br 78
(k 7 9 0x25cb735c2c9f25fc4430cb79997e4cdaf2116e34d221a73d88a24242af34e2e2dcbf7d9274652324f0761865abcd316efb1054655e31e467cb0e3e1f283a1c1ed86b707318c65c9e4248d2b2467cc64658d70761abc0d70761afe66a1)
(br 143
(br 68
(k 7 9 0x4dadcb31960b755c0c599ae35e7e97b08b72ac8db2c8d92eb388ad416689c456a22666a85f6c70ab3599a2cc2ae2e3cd177dae4b5b088bb34ab508ab14a3f92eb314a5cbec0ee63d75562ae267fad622d3)
(k 7 13 0x26e42af0c7276af90acc5bccc44e2225e9dc8489c44ca49d9648489c4536b519643d526689b6395e69b0c66857cf52f4150234cc327a82ad6222bc57ccc659274ed66b512b6395e69b0e4319152528f330dae59bd425d964f43cc444391b3392f2159846e427dacd9a484f912e485669913b90a22b5578af29499a5da6b9090a0b3f6198e485a634cc32cd9aa1))
(br 80
(k 6 10 0x1eab335c25f035987319e0ec311921a5fbd45fa95e6294f58d92b61b1c25d7213b53d164cae4c390b4c236f35f9a643d0313b81a2c15341a4a320aa8ba7c6d662073f2068b34d86cd)
(k 7 12 0xd31ae40d1b59986186a56999a30c1f4b35f9c55e166cd4442be36978d743a0a7154c646588b6184124445a95ae1036bbccc3639a609da6e425fc0cf330d5e1662ce1ef30bf528a9225670334d9b0d0ab11b5fabca9388cb206d72fd2230e22f50990714ba2e0625de60fb11484f359888a3c2951661c34fb699212cd9ab9))))))))
(br 124
(br 98
(br 105
(br 92
(k 6 9 0x15e22c8553c5c4162a9311342b0c284855395e5912950a2230c6f1264393d57555559428598c3c409295090f46e62f3)
(br 97
(k 6 9 0x4ad233fc93295211235e92344d0b310859594a22b2b57a049494f41e6623d0791889a468898491a268598833c4c9086789c54459154451e79d2e56a1)
(k 7 11 0x28e91a6662854442050a09651a644ccc57a0c2518a725d1d42224a188a1c2644bced260f33b658ab25c8b1167909f2573ba090f27c8dbce626150a9499a82798f35391525c858b8873cd42af05e8f74b22e90ceccb4188745c8928450a4298a653eff)))
(br 87
(k 7 10 0x2429f91b2c4862eab07119695c45054180e3330e3234fb2d2e24688c5c93a269587b2830732e46c355aa44588b30e1e22ccb4ac79c150622e99a46cb4ba04246ab20a9189f48e0ecb12b82a26f34592724f130cb83ccc56ccb2ae82a2a7323272909155f86982cad86a1)
(br 99
(k 6 9 0x43cab13250afc829314857e24d2328289559f445929143312229dd05560ab7bcc596262bf25218662a179a94ff089558ab65849e26ab415e6d7)
(br 81
(k 7 13 0x8dc7ccb9886bb2cc388c3c79844cc6266b89511f98aa4796189f30cd765c145c90f33e2644d230f789a3e938f791a7c93bcc88c3d8643cf328288c4daeab061889133fd21030b0d7b314cafc5c9fe3cd2343c91cc4772268793179afd8622e61a66cb22af308b1ee729088b44c4daea1)
(k 7 12 0xd71114c61e5fa0a50b0c989ae03de6252d051622de6d755852972f31265291b12688a2d730f5989e9ee98c3c45a367b84f9e68b3de0a46c24e0a8b3de1eb93fc999ee2ac9387b5d960ff273dc3f9161ecab7bc8c48e6248491a3f313f883b2c93a0ea145898c8def051119e91141d56050c4cce7999450c1d1655d0722c679587927a82a2cf765c3d86a9)))))
(br 80
(br 123
(br 97
(k 6 11 0x14523f2d4a445e6626693d1cd74e6274924e4d426d0f3989c345a8d743d5241d1f48d1343cd730852c9b89d1cb1c8cea29665c3e5228e87afc91a6d3b31)
(k 7 11 0x22e5b926bf2630f10f5b97e246b722abf4dc4c146bf4893e4c61e16e63cc64610650522b72564c61ebf131879aec789aac2fc21c9f4dad66213ebf2f44fad6264548b9498a99c4ed2655c3c5586149a4572d30b722a5252287a4c4ae1e8bd157222e8894143e1aaf10e1f48b2d526b99d8185725a9529da4cab1535aade62172932adaecb))
(br 138
(br 140
(k 7 11 0x18e5fa2c7f9e6b516b8108743c3ebce267f863947133cdaf410fa1aeb7999133fd6a10f35cf33ec9ca497ea58faa2caca48faa2ccd869d1214158635cb51522fd16c334e5625e9f8d8a0a66d7798c32d46197e6ba2c5b8ab6ba8c7994197a42c789a4c2ae4615e51d23519ec8290e8b2ae2651d4d52493a274179850626f38d8f30a6a8aa94855ec318689b4e56a7)
(k 7 12 0x1af374ad4529e95ca444e464acf35a94657833a9c43bcda7611229b83ccc36ba8c61ad6960f35a8b548d062615f2b2662be571382829d175193f1b44cf308b8998657cad7e17f171e6b930c99bfca3a72186a751e571369d24618b315622ea327e36bf30e4e246cb07fa594b4be72d37f88b1665bad45390f5ba8caf1393ce82282f39188b87b1c43cf3638931fca75195ebf25e6393953b4e270d))
(br 143
(k 7 13 0x14615e51c654ef32f411b54857ced1b8ca9d7244cf31124ecff4c6331b26d6ab30ff918b528cff8d846d3f3094b46d3f43d1243d3aa32be26b71fe55a3621e8912646d56a7112247394dad626c70d75495e8b843e0a9316e415273124251bfd6acb21e6391932c65c3d4631ca323295abd4e52ca5a0aa4c9caf26c79a664ccf3519339390f31ca3a5c653ac3)
(br 148
(k 7 11 0x99a6c5babcd70b7a492b4cc5f873a5d1cb7257238cb0c4cc9dc3d9611651ae4bf21e6bb1de643c53d8ef38d8bd2fc799323cd0f4ec90a5f4f30ae5a6465074ad0f61a4c5590f46d664648b46ca32bcbf17e6b91b57b1de611999a1e91a8cc7256af618bf2bc24e1e24485959494ed4f79ae495b0da6a7)
(k 7 9 0x2f48dadc3383dc654641c164f654c6487cad5ec31219d89f0c251a1e263cc9148418de653d3b4990e615c890cad86d30c234d7a1368ca8d6e22f4b41448e0e41e1f3107da4a6244d4b1a6a5cad0fa2c65869d)))))
(br 92
(br 105
(br 72
(k 7 12 0x4c50d21a21e9398a424c60a53d4926286a3498c16520cb55235059ea9c94894c5d11a489b22645cc388a0a6b1f48f9e92986888a7665a1c26d0ac310a65a22ab27695a4e62f720e4f5558b9494c5558d853cc430d562622e5396a894f622cf)
(k 7 11 0x98a2a9314f9088724e62f724288aaa98a9c4d84c96a57c552620a872231513b43b354e590334de42a0a61186558ab21e76a71864992355a7665bde6225715262f788c3c4784cd059898521455264549ea2a8113d2664cd0fabc150a10a5d2fd0510e82cecc3312624f67721539192772113617e42cc52153c6d9ef3))
(br 123
(k 7 10 0x2d4bf17e21e45d3ebf8da8c9891348d3e25b0d4c51322f23489aeab09b4886b4c552226915f891a8d562627d2044c4c28aa450f5ab0c20b1fb0a424b454c1441526b5988ab22ebf29251c49a266218649d1e5ab5488ab415ae09da4e7a9125a47e7b1105aced26558ab28cb561cc61ecb)
(br 103
(k 6 10 0x116f322665899a2de7052668d9ae1598d89545ccc999170579a5c44e2e618c34f9136baac46d6622cbf79b3413216d02b38d899b0c8db2d224549117e8cc85e6b5)
(br 83
(k 6 10 0x16ab330c8296b3343c2f563919052d666a315628d873f08aafe262270f5989335de68b08c96af32530f599155fc6c2fd4643d662d490a5c9089348afde6af)
(br 73
(k 7 9 0x11b1e6af2364150f7990f41482a1ef38aa2c15ef34b851b5d5615ef35fa645197ec31522a59621e43d9acb2bd1a10543e7608b54c15e6cb4bccc8784663657c85e643d861e73313733c6c15d130f658911872b43c29b1990bce2ab5)
(k 6 9 0x82b0c8288d91b2c2d5861ff3748d969113d88c3cd710f147376596a3cc5994655b5ccbb091728cb588879a0acb12f1709765966cd16e6b9e645d56a310f3cc9165ad63e89))))))
(br 68
(br 152
(br 90
(k 7 9 0x89a6c24d4ed332ca588da6d6e2dd561570f5993331ca30932dd9b0f19a3365687c6d971f0a595b69c4e7234ccba3b3c8d8c72dd3606189c3d2b558911369d8ab89cac459570f6985b95649c6d472372b2765b93b55c3d96f7)
(k 7 12 0xf31052669779b3c46d9acb0f722d9a08b42a0c87c6d4620c28e269135d5635c8d9057bb3596b709b4650f8991f3dd967991343cf3226d755b1c4ed9a23691c3c66996f394849e32f344d1b6788da26c72328293a43e36a78facc46ccb2364e91b66bce5246cf36791b12688c4ccb7bafc334990f7498f765a948d867c6d2633e22a75f92933d6633d7ad3))
(br 136
(k 6 9 0x2ac6b99e44d6e43d7ea31ae44d6e35ccf598ff21ed714a6bc6596a911953b1c598bf528915eb4c47e7219ea3a3889b3e32b5)
(br 160
(k 7 13 0x1e646d966990f59b3449d338c822e76cb87b5c1aef3276b3338b5166cd45866967194363644c5a966cd69a9c0b34c9e655c4d8e5b8a310f35e3255b1d1b0cd6397ef334d2633479b5c6392f26da6489136b86b966f309779c6c4fb4d9b0d5e90f3fcd70a96b9234cd9b3d65c54196cd226b79e85f9571322613ebd66b4e1af7)
(k 6 8 0x799564cda6226ab5b97e1eed35ac34232a7638bd3fc65a95a61a6a766863c655211965adc828cb8c9a6b316665ad50361))))
(br 74
(br 123
(k 7 11 0x43c48aae26b70af44626bf34c4ed5e1a717669aecb15e88891c1496b4cd61970f485113e905122bf14654b2e8643d058f865c3d056bb0c2accb488cb548cb14666a657e2a465afc28e46ab13a1970f23f2354c148990f96b4d873105bc3c50522bf8993b16e5fb34d76585356354b2cab122bf6180df415ea45a70d)
(k 7 12 0x19a9920a32e1ec31866b8c32acbf578bf66931698b71aecb20a87b0d532905bcf62e2de662a457a448f91f968bd47c41aa60b3108354c65869d10f5997a21e26c9191a36a32ad6e2ad8628c9eabc915f821656c327a40922af69a9c2fcbd4c8bd2fd222fd9a44c79acc6bb2c244f337956c3548c311740acc48af5a6cf))
(br 134
(br 72
(k 7 9 0xcb1962365957afc579a630dae46c66c3cd3658f310f79a37155fa4c618b5699ae1471b0752ae63135f91b16f3345c9aa7698ad45a97e2d666c365bdc48d1b5b98614966b0c4edeeb569845c87459571305957c8c8ac6d7ea7)
(k 7 12 0x34d86f729c33c7bb2c3ea9cea2148da4caf1168d9a657a9e2ab50bf18e44d866b8a55f99a9323625cbf57a9c2fe2661bde82236a70f346e322fca396b3c5a849c4d7e4b586f798a6491866b2c4659a20a4ca7196618cb266c36bbde821069b294c335e223cc619168da9c6b9e6cf186f798866a9c6b931335e6970d76598630c49b2d4a2cc49b2d9a29c30d96f798c3c3cccb21f134999e32cd77baace2a9))
(br 140
(br 84
(k 7 10 0x13b4ccc38fb2c3361e295e6b30f34a6824c98630e66d70f3639ae276d7126cd5993f61a9c658c34f9e63cd336bb3c639662cc8fa66d7618bd1e6c7236455e6b30ff8d91699b2c8793341b0d2631c6b89366acc2bd06c3538d73cd9e71)
(k 7 12 0x1e6c715ed30d31a6a735d861467d59a74678215a6872954e24d1f1e6cf1662bde633d1569a9cfab517e988bf3e866b4cc711b3cc4acf390c54fabf11387853e2ac7282af79acc59986d7498c3186cd1e691a763ce36c70cd25c959e6bf90abc4c57e10b3115e42a9586242af66b4d4e1365f986599ae66c843085ab4e8e1a7474f9ae34ca379cc59e99))
(k 7 10 0xd31669d0d32cd3ab50f72760a275a6558cb1569d5b83de264a636931eecb2757e34cab32c618cf3dd967504f4d88db3d7e9d5aa448993629c7baac44d2353b4d8631c9d34d661ef1b087ca6364f5a62268dd05057ba4d7e99))))))))
(br 92
(br 136
(br 90
(br 103
(k 7 11 0x7da968b1f6a725c4ed02d307da4e9e246f7b08935f91b152f711b44c7bbed266744c74659a66187ba36cb40cd32367b88d9ef4940d12fb4989a952415133de928912346e629da273d55a448d9ee21e0640c81a5d9621ca703fc6e6ea55998622cf71224b9171b55b5c8d8f222c7db2861bdc8994b59c6c6baaf039e94b117031eefb13715659d2cbfa4c6e2a9f)
(br 138
(k 7 10 0x27c55c74d7a1a5721196819a658d3f7dcd454dee186fb34cab2b8bf236b309333b4ebf312061a6ffa5a46206b30a724cced3af8cb2cc65a36ff11b4f956d757cf41a667828fb257054f895c15861869114e9f11b26ef77db5d561eefb49c8db5e2f49)
(k 7 10 0x44c8d956d71265590e43d4ad313f46dae46e1eb309f4641571b6b93f3d5993d1a632e1ea525c4f93d87acd2624d1d43c4990e48b2c49922d314628d9643ca346d56d744c7c12e9f35c9a2ac971869f1866989365c3c44d566590f61b5e7a292ab2630f47425b1355b5d12f7)))
(br 105
(br 72
(k 6 9 0xb11625192e3dc3f92eb155c5c25d264498a2fc8710e8ba769758bec8f86d7b83b86d43a8d8ac31563991f415121053ee769306d9daad2ea722e619f625d6230c8ba2d560c52c677554154ecf)
(br 135
(k 6 8 0x55bdc5590eb10f79da4c7b90efb146314f745557170a5216761b55627a368f742ced0ea71f61eefb4ad2628c8f21d8a4ad4ec3)
(k 7 11 0x1633b44d230b19193d26c4dbfe2a67c5c7b84da1d126287bced2667bec7b88ba6e2a6798ac312e4692661882a159ea70a52acaf25d8a21c2950e55a2c975886728e9d92efb22a52b0d2628e574a525e769330c0e6492154a2aa87369654f2b0795556228e8a93b4b9157ba4c162f74d93b4bb3df6454c5091a2e8ecf1564991645536f7618cf1b445556679254f1d)))
(br 87
(k 7 12 0x91a8c62acc4dd0f8a8c5142b191b2c35e06599237b881a5c5f9564b8bf28497a7c8d6220691a5d8a13e8189395c1495c3c2ce7a2444ba7cb7a7c8e2a8b19628cab1276585f15c9f0c69155ac413e976583ea7d56c5918bf0bf49e46ab20a8788b28c3cac646cb8a88db15671722628e4643c1ed4246c8d66a7)
(br 81
(br 125
(br 123
(k 6 10 0x115087a3aad17042a249ba286526c3c89b214ca89a3897048a24cb3109198a7315a7adc3153e3f9312f898994da5289ca92989949b21f4f8ab0c4c52d4568e879318eafc0cb37b08c3a7855a1512d7)
(br 98
(k 6 7 0x7b48849a452f4f1424289727c42b5d522469f22a8712e93489944f89f245960cb390ca915b8a9215ae89)
(k 7 10 0x1393cadc2cc97539195890f32c4badc3292e9f1495ba45131f0b72c45ba4ca748824ca7a2c653153e1e1233f0879fa9daf2902fcfa910899fb5e0a14e6ba147d5083393ea90ce2dd17391495b94e4fd1b49a44b093f46e62d73289f35c9b91ba4adcb12468b8c321e8e6b9fc6191b5b93f6ba4cf315)))
(br 97
(k 6 7 0x2fc3cc3c5fa1e931221527b50a9c878a122c5f9429b2ae46f7091a5a1e1ee4610f0f0a991a2a9f35d56c5)
(k 7 10 0x5fc4c5bc8c5b8798787badcd75097f1b09f5fa1e41646cb1624150f48e2a43c55c8dee35c46d6f0f10e598c56ba8427c932de2a236b77bafe9e8b1622fd0f459ee3de260d755942c513d87bdc6bc563651d39224508aac6d2e55ac42c4f74b9566d11b23ecb4b956c591c5c35cb3122bf89887922bf10f35d5248a8636a7)))
(br 97
(k 7 10 0xcf24655b1441462a869629ccf3164613e45b3cc555c9c7d9050fefb8a9231aefb2ad8a0cafb24e3baad9f030ca9e91d4994e2568762c3c8787aa2c50a6cab918875842629f24cce29298a7ca739898d8cfe6525e58c8733a6df6f7)
(br 125
(k 7 9 0x9fa1e2ccb78da2435d2635cb353ca45b8d74393f40e0b15093538934b90e29e4aa5d9622a9f27e932adaec506ba2e7e4a41ecf2891164752e5b9ae658189ba2a8fa7c8ac744bd16d78db3c2c3236788911d35ec253558736592309e29c4d36272cb0cacf112d70f28ac7526f7)
(k 6 11 0x32cb391c5455887a4d96f704fa5c8eaae46cf040e0b1531443d26f765882a1e91c54c55989191581a5d9f4f08935c22c9191a26cf558cf14b46d2e31517236590f59c5c48d0f08d87c6d66a7)))))))
(br 144
(br 105
(br 121
(k 7 12 0x66a7632e669710d458a523e50a5d33290ce4392f4fd334bc541ec6d3b8934b8951b436a5d3213649afc5294257a7665a1c4995e8f84da2d4297998cb47e2eb12528f89ecec9494b998f59ea2d4a28457ccc7acf498c7c86a7a99a3f3b4b88b23e8ea862aa716a618a54582366b33ad5262648b1326b4b8972464367608186bd6668b2328a92266a6499a3ec34d8491ea8b0b52361a8fced4ecf)
(br 72
(k 7 11 0x4c49795b7fa76970cd3b8994b8a183ca448e724bd3b48d174bbdc9191f30923948cd839172369da4c49aad2ea72064b8af2468bb2c8bc7eaa47d3123f5582ac43d851bfc5194f05988a32bca791850d2d038385563695a4c7a996284f723142ff45c438f629d273b4bb148189b2c6aa4b53d2c66224c29e26f50aba391b48e7b03358aa89382a9d8a22eab1eaa722e3d8cd8da6e3ecf)
(br 142
(br 51
(k 7 11 0x4598449a5c20ea149ca422c9330a721bc934bbdc22ea1264529329b3f94e28f2b49c549196612a8b29d1750848d16cb4ee62aaac449849a9c9930d424bd1730d161ec939db144ed2e4ed264cc7aa675b18a58ced16cf)
(k 7 12 0x13b2ba66a06b107b276cfae90733e06c519e48d393354e4bd2345ccf4bccc66881a2d3b6293b598a720e9350ca422cb1988b13e8a728c5293b67a2c9da5d8af714d51e5651e0624d9612661cae93150814d9322aa9b41c77276aac5d6222ca32bd8a28c9b1ea3d51645536c37b8b0aaaa4c5d3b30d4e1eca541c51ccb5265641e07154983d4f29b0a54ecf25aa4c4b4f599a069da2d9e59))
(k 7 12 0x8b58cec508c34d92620687266932fc541021367f4cc544cac5fe7b06b49a2e2c5fe3dcb122ec59da5c9791f44d3b8bacc1429b7b8f54ed4e25c50997330faaf0f69958c8c4b85aa65661168153b3ca7907618c3828879d88a962629ee87262a489da2d4a36a9e5e3dc9b2bca7918c516225d8b3b20a0c5a7a5e5e2944f66214f0562a3e979da4c6294ec316253c8ccf2b))))
(br 90
(br 103
(k 7 11 0x3fd1d4ec336364de76f306ba5b0c1af4b8184f9af650996b93f3d8dacc8d91941cbf1c5236191522b1923649d37498868d66b9a6773d7986bd9452c977984bbce473d12e839af1581a2c8a87908b81a3e7123e994f891cf5074891b6baac266489bc22ed79ea051621c7993d6ba2d4a22b1d3cd2627a83a45562448ac7445bcc79b5d2ecb)
(k 7 10 0x30ca5a0a55c0c7fb2c59a062ad5e23aab65c8c25d962769f15e277194bbcd661ff0332c959ff1920e658cb9589781c145f8a12bc59a2e32f38aa4c43a2e519e612ef314a4baadae277190af918196328b79c549193b1028b79cf566a711b5195622a55c753b45d9647441e670561848b0e46f7))
(br 87
(br 83
(k 5 6 0x4ce76f313b4cde70523a12f3d79c8c3fe269183dd9c3da85e6bf)
(br 139
(k 5 8 0x12e91bdc45465c8d4232cf35f92e246f32aa9155ac45085b93348d3ecb4b91348d56c5)
(k 7 13 0x5fa8c5f87b58bcc3cc9f8285fac4c591b2c4a5968c858b2e0a5f8b30a158b2e474f20a15e462fc79c1413e489af0382895b5d1979c55261571d4145b957237b8a12ac2dd9627cab0cab781c144896e2853e55c8d8a13e7f9e61e65791a84ab25c91855c8e3a4152348afd628b1237b89d91979a5d263fc55c8c4b915a389791bcd6299)))
(br 102
(k 7 10 0xa733c53859bd42cd170367c8c3d59e659331aea733cb18ca5c40d194994e48c94a4c4588b46e2eb1246a7598455168da32932668d91926691c1d16b165a8422d9e35ccf818a13cc45c0d662468b04bc9d1625e669313341d164ccdeb165c14658f31034589779c552611d8da8d4e04ca7d17033cd9ebf)
(br 81
(br 95
(k 5 6 0x81ade2a9309924d222968da85e6a720a44e3a4744f93255a4646f7)
(k 7 12 0xd73d9668b1ee629625f24631606b70f348d86599333dd966f1038e93e264a7798f36b84f8b13163b1b5b8c520a21d8b1765a5c4558645cff658a72c499918b129c4de362c4a791adc314a791b0c9192ecb8e8cb22a91b0d22296a730de63dc25d32c5197051324a4f399a2e126cba7cdc46d4f196ba846b9321aec5197153de2e13e6bb1491bdd86ab))
(br 97
(k 6 10 0x4f9e6cf06b7b94e13ecb67c8c4a98a47d29454f7468cf23f270cfaa92b3312a41d16c5196f737c149494b48d4e41d0341523629072870548deea104fc0c8ba0a91a2d8a12303679eeab)
(br 83
(k 5 7 0x48d168d116466369767bcc22de622e4648e36b3)
(br 139
(k 5 9 0x45891a7d2e5988b46d56c516622c9da3aa1a46976588b1af1b55b3c48d56414972ad96f7)
(k 7 10 0x8dcb50520648d9646481c15271516613f2365956c50b72765bc1596f720a24ecb9192320a27c9191b2c123234691d1fed74bc0e9ecf1197996e2468ca0a8b09da4c24ca66ba2e32f326d9e083cb56f2918b230974984591f4ba4d6e45448cca83b153f0504eccb052767920a8b4bbcc9189f22c22e9e4d9be0a029b169e4dc1429937234bb3d9733)))))))))
(br 152
(br 105
(br 72
(br 88
(k 6 10 0xbd32c7dc7c3feae14d2b14e5b1de76658408ba36a6c778fd5449855bdc9729c871de763ee3e10f333ed7b05)
(k 7 11 0x23696b3c49a5e91bdd1f12e4144c88b61957237b89dc6d131564bc7d9e4bd054ec67c7d4f3d105499237b8428ee5ec4d1b678ff26c82946fb2d45aa0aa78fa248da1e8f89dc3d2624c8da1a8f8cd87a9d1a52453cec7dc7c8f85987a4cbd8292317e21e663351661a4c83a9d432911621d862840b66d9da1d4e264459966f12e7b12e932268da1d46c5))
(br 121
(br 83
(k 6 8 0x22ca195c5453d431b23214319958978da1f5727a58a1e2c48ca8d431f0978294743d0e0da3d0a145a1438a5d633b)
(k 7 12 0x19e19e8aa6d7e8519a58a2c4666e448a128cc36297e24c8b6799c668993088b12729085186322648b87d1d6228e8b28ea36285890a66a6d9e30e3e7723610ab4d1e2a0cf42a6e7626719036d1e671565a1c658b0bee3e2253d146829845095757535434c3290fbada7eafc552622d3b0bd22e664edf69b6785ea6417c9baba3e9dccc97a762b2898fbed6297))
(br 135
(k 6 9 0x25243bec83a5229cb5a3aac314a714f05899f624ca795b0c3b877225ee20a8953847bdc829ee58a9d562c4a73dd0f3b15641c77628bf1bcab588c311e2775d3baadee4ed4f23)
(br 142
(br 51
(k 6 9 0xcd1eea114e24cc37b99e610cdaba7624ccf30c49cecc32919e4ad263fd42284ff6592b1269b8fc544b837a2cc2285133dd0ac512b2729b8f8ff14ecd1969ca2eae33e76b1)
(k 7 11 0x61926f729ccf14e24dee679846690a13252b3c329429330ca419a7f2fe8e33c93838cf24dee2851f53c5433536499425187fa46cb4ed16b11560c32920e4bc55262fd0710a51d167712f8fa7697588772469da5e976292f14266a73471135598697d5c51a5f1f20a3365225c5b58ced4e1fc972144a90acd2668b226669633b6783692a7f214619968119e49b3489a5a25f2b44eae8b25e65cedee4b))
(k 7 10 0x464aba76a3c4c47c578c8cf89cbc2d63e5262aff0c37b99e4ec815389919629e333358c8c4396220e439ef154992955c61c7d3b5388fbdcb129c872763093b8285d6af190a766c6c5ac565e93094a5ea153b0ccf2b)))))
(br 90
(br 138
(k 6 11 0x20aab0d747636b307f87882a4d167bb0c33cf77d8fb4ac3ed2b49cfc619268b186f782d241af055599e41586518b3339ee3fe371f0bf6787bb0c45b3c93829fecb)
(k 7 11 0x7fb5c236b39dcf44d88da1e939588d98619c9165a4e7a2470f474919fe48b2c65956d744c7c09f2dd2d8625b2344d5623b337d8488cf2723a976587d8cb9190532e668919620b2d32e473d4593d27a1973d4397e8b12635c9f59b3636cf23e46e5e918ab23e978fb8ea46c3093878c3152938eb2cc2049c3d9705187239e805b89aac938eb3c29254c7556d70ab102938eb2d12f7))
(br 81
(br 101
(k 6 9 0x12317e50c6c455fe316468b12362b0c43c6bc6e520ce45d1e2afb0972fd3e6188cb0e522a69f30e0a0c54ba7c6f91ccc878a12acc38e86f2fcab21e8ab0e0af7)
(br 143
(k 6 9 0x1e68da5c8db5c48cf34b942a71fe91a0a6bccc246b64d90548c62d2d1926d421ae3bb1491bdd56c30f78a92f27cf315632add12162f330c22522b74d8972c479a9cc32de32fb)
(k 7 11 0x53bccfb2325fa1e2c6462c4c517f15799157d99d3f17e14ec55bc6c1eea18d8f32671382826d43290fe498b74dc5482a25f63dc7da3646de729142126a12667bc1523155fd2446c5fbecc38e8fb30e4616e919ff1b4cc44d0f2ae3a284ab91b0d8b2d)))
(br 102
(k 7 11 0x22ccf1167bafc117056784ba4ccf5fbcc798978d90f06787c8c91c6d4e33c9309379a2aa145acc142b187a367b851d42b11e7153dd161cc919fc49a471b1e6415261e6a158a2c24e1e24cb782bde66cb16e26c4b9964750f3cd66898f8b732d6222cb712e5f88b11297659aef38a88fcfc9da2c798d719c2a5e648a5d7a8fc6d9e4ec2156e67a6c46a0a5f89da25ae0cb1d67a4c1ae9382b2deefb)
(br 123
(k 7 13 0x89a46ab13b4592623b2d4ec8294754d3b25c6f11b9b8e2658ea4d9e33d3b23a9daac87a5e4b444cee3a936bbec415262844a5270f16e33c25adcdf05998932dcab2526f0b72ac25c6f82a4e3a897db2c4a61e087b2cdf338291f9192d32c8fa0a9499433a6df6c3)
(br 69
(k 7 10 0x1ae79c648dbec2852b0f0f35990f61997051ae1ae21de72959a9c1aef37d8b330e0a30d132ac35bcc61c16ae0de46c15971519632c91b0d421e691b0d5624ccb07732b0e0ac513379a4648c659338cbcd2e5591b252870cb8d91d3ce32957d9072672322a96bec466aef324e2548d99b2e0acf)
(k 7 11 0x3cc1fe0a1fca72571f87b0c538cf29cd7398d73fbec21e4bc8c4ba1f0565895c3c99b3c5095648c43c161ec56186596e8933df72d08ca1e9512e1cc7f089b1c3cdf05658f30f350acd4e284143333164f0510e24ca73160b0f618cf0f38ad2c414f38ac9c20a936796e22a8c89544c15973325279c3df66705ba559612950acd4e47d1504ba263acf196678a1539ae2cc935bca5f71b)))))))
(br 140
(br 88
(br 105
(k 7 10 0x3ec599f72947c29c9767ccc55947948a721e768bc3c87a56254c24bccf3fe7233d4e43c9799f3928f2ba793b4bc9cc8c29e3ecf9993343c94a6625c9b8fcac47d2e47e4647d6622d9f398b99c6789945d5e28e67d3c8fc5cee22e99b2d032667dced0e2044598452a141e9b54e4eca28879dccc4f5fea2c5c9dbed2ef3)
(k 7 13 0x116fb116cf0ce4591b21efb4bacc43cf245b2c14281a1c97a79f68b8f5252a1538f345c47672fb8f850c4d1b40c81ccc949334fbed6e2843793e43cccfb13e87a671765a8c55879a14799267d5f8559f4a10f350d3c9192f17b48ab25e724347d091a7cf345ccc13365a7cf391c5cf2af))
(br 80
(k 7 11 0x25cd312ea312a5498435c4c90339828d397c543084a985e6978bac3cd712ef35184cb4cb3196d7668cb1ae6f1966ba2c5b9ae59bec879aec354ca44b8f348d1b518b357851bcda634ca9309070a579a0e27cf391d96661034724e9989f91d15492567f869cad33798972a4579a6828f351a0647618a87b1aeb314666da4611ae35d467998621e6b9e65d59aa652a7)
(br 64
(br 103
(k 6 9 0xfb1966191b7d903266fb45a7c4592e7db5c4ecce8d88290f3345bcc27cb640d1b2f86bacccb12e12f3d8dbce7627c81b5c46d339ea2af345ad44ec8b5385acdd331f73b1339edc5e6d3)
(k 7 11 0xb31fe22de6d734c25c9dacd6a22e4f9e65bbecb551851bcda71f0d71f6b75195e698fb2d5123ec27b0f33ad44ed6aaf59832eb733196b50d3798b782a5efb4b834df705093a66d72cd16f38aa4c8d859a351647c6f518b357882acc3cdaea34b88abcc4ba8c79a2a46e3eb35a8b322f0f13b4bd2647d3d8b986672762771f44a7a8abcda6a7))
(k 7 11 0xf37d8b53363ecb13e79acc459334bb5c4394a47de6d315261894aa4d37d85fbce669316a1f62ce7699b5cf34b9294cd163cd5e3cda6a704fdae21c9333bee0635d9a1564fc0d6a2769f20699b5cf34b840cf3a4a66b510e35d9aa94585abcda6cf))))
(br 88
(br 105
(k 7 11 0x47462cec9915f1704aa2d9657d3c21c979dbec3cd1d41d0f435161973d47c95a3f1d17a1ad5e2cc52b15974f8b89b12e3cd974f1ee4392f3b7d9e441d8a7da3e43d1f3784569ec53ed1f4993b0f335897629674f91c142468b10e790a5438794999e564ed4f8787b51c3da944ac772776130a4e3a2941de1b3b0612ba792ca1a4ad3de6a1)
(k 7 9 0x48d2ef32dc25de60f33d87acc26637a4e0a1fc91a2d42cb23a0df2387879285e641424e1e79246a1122ab65850c8c81c148da070f1362869efb5ba8c5f9422fca181845c0cf322a3db2e1e1e6932de0a16e8b28c5f942cb12b2462eab0851f495829420c7173cbce46af))
(br 80
(br 123
(k 6 14 0x659a687196931f6b7028e2ecb1f6c337851d46489524bbed1b1a72b498fb4ad6f15049ccd962ac93698d361c1c12643a54ce14e43a2c439e4b2a512b2da6e30ec24adeb23)
(br 83
(k 6 9 0x43e7ec311648e7e8dacc91b343d90f52de622e4635cb32fdf61e6bf48e36a3123599052fde6af0bf33656116bf10ecd8384365e9da4d2e1e72f2fd4a43d66d3)
(br 98
(k 6 11 0x25cde24d16cb12a1bd234592643b0c5b986265616b891b0cee23635bec91b0c25c7b7db5c91b2e9e30deaa30f691abc4ad2e48c9305952cf33ca951625d3241c7721d86d3)
(k 7 12 0x11d43c49d4f91b2c8ea1eb329e8785fa963ad335c618b37d883b2c45accc3828bf1867dadc81b5c29efb5b9966b9e6970b72c2d7328b75fc554640c25de6bf236cb26e87acd9a4dc97a5c8da2a87a1d0710e4b88aa1e875fbec25f2b4e4f34ba64528872fe2a4352e83a2c3b90e122bf83b0da693))))
(br 72
(br 176
(k 7 10 0xab1e61039bc54d622ccda1afc3cd17658a31ecb75f8cf29d1a29cc345d5723049abde648e06538932dd2361c14969ee4b4f72fcd7196455268b23a18abd24e9eb751bec61a9e838c33ee3e33d078e86b314fb4762ed3)
(k 7 13 0x10f07d96ea334d1246c3ed465fc3d261a6559867dbde46838ab3ec45e8ed367cb42fd268a861bdc7aa9e462473d3343363ed367a3434d9e8aa0e1369dc7d374f6470516e37a1e5f877698d77d8b73ecd36291721e82bcc7999a3ee763ce1e930fb49add2e2fcab30d05206659870f14e4998ad38388b9872d2070513632bec838fb8d92d3ee2e17d3b8fb4d9f71))
(k 6 8 0x6bcb43ccd7459eeab0f335e9619e61c74d77bbec2acf348c79a4d1653abc29cab24d169d851d3b82a149d9e63a22c52a76459e5e6d3))))))))
(br 88
(br 140
(br 105
(br 102
(br 80
(k 6 8 0x2952f09721d4b170f723041c84bd97a4c8f8872be8eff17a7f8a791923998a6ad49929c91c5e3e0fb212f68e9f)
(k 7 11 0x2d5234cc843ed5536a1a7922e49a466791533d234f9f46793e819268681be72975ea244ed0e454a522f234f91f2f59e5909f8189f47d0a45c4bbed7ab322e24c49cbc99a7aa394b1733eae28a27c83309b48bc341368324e5e8bc863e2944390d49883679c447d26a3a465999e7d08328e5b36849ce61a899da9c4d93e22e9b24ce224c36a1c999168ba7d12cb))
(br 127
(k 7 11 0x40c4450324d3e24caf40de6bf16a41d162cc6b8bb2c4d8bd5099624d3e14150cbde71518e1ec3dd2c446968b5f93b2f53917b1540d3622c9b96479cc498ced9622c21d9645c1c4993e43a24419363588745a94459327b50d1c2d9964e4671dd361239c92e9b0a54fb2e2f1f12e4581f533395989d25c81a2d2a1e5151164e91d264f33925d36cf)
(br 87
(k 6 9 0x25c2164652a544a9429904194acb26ce24544190ea550ad435a728a92ea717e8692a9c94781a2a7d)
(br 82
(k 7 10 0x7db2c79c844990e8791f32d114f93347c43b2de66112345d4288a071310e32ca7498a74f8cf29c509969f030a854ef3a5865a7cc729d0a31ccf8192f3b05fa15033e8b332c3ca850240cb240c459852b1d)
(k 7 10 0xab63845c5d7e45c36aad4e29d1522b330a14457f474f8a74450367897a2ebd0a7a38a129cb340ced03053ce59e29ca12268f1143c4c4ee8e8a88acacf34b92323f2f454979088b25c33cb29d0ce4c8b244ad6721e467ce45ec54a3c0e261e4a713ccf28f030fb67a723ca5e3a9b)))))
(br 87
(k 7 11 0x2664ba2cada365aa8448d330f2cd456261e491ccc8b0b24bad6069b147558a30a545516f328eab50845852a2d4245506f353b1c44c4c9168bc8d56132ab8181f68b2912b8ad1c44e4291cf49eccde6bf083999474cc4ed233ce8e2de66832fc48eb625449d4b21246cda38a548cf399a85162846696433503a388799c1c3fd422cc5486921508ff45cf32ca956acb)
(br 99
(br 125
(k 5 7 0x48cb733c9dbcc4ede68703dcee1e8e8a3b2c4e8f251d173b79a9420e8e5ba3a1165920e46cd)
(br 160
(k 6 9 0x296cb277030b340ccb52c3c4ee071d3cc7fa268785088b116a17f9f5e7151421471355a062467922d9640cab93148d1550a067d3d5e747)
(k 7 11 0x48c7a9fef344c79c6c9ca8e9d9133fc51d429da4c2968e8aa2de65584590e2728949bfc3fd4222526cd23aa3a7679a9596b508b50a3624e0643c2849366a3b2933d661267d3d4b50f24ea0c2f4f53d91b49afc4552614a932cca32588328cb508552a9cd6a116a3fc3fd9e42bd5062949cd1c52c55428b79850a1c8aa4c798872952a4853949c28646cda38919e6a18aa2d974f)))
(br 102
(k 7 11 0x3ec25e768f9ea2668b3ec16512b509dd1e1a4ccb27981a6c20d1651845bed1b4db3c508f529d174b8a13d51622e2613e37d048b8189714f0f8d88fce493c750f7dacc5b93e1fe8f21c4491e4dadc99a7e0651d0f46d172d4ce21c8b99d1b5185ba4f2310da0bfc4f89dbfd073d0a195ca413f239388f434fb13e43a86074710e0b2a14f8895bccd16cb)
(br 81
(k 7 14 0x9b11f3cbd410711899134a4475f71f40d6620c7dce4971f68dc7c51d338ec0d3624287a069fa2a4850399c4c40d1b8fbfc89a067d9034dc754245d297aadc137337984bbce360a79fc4d1b8897a81893c4d0312ef37ab3c4753649c5a91741a254a0834756a8914743a85fe4cdeacb)
(k 7 11 0x458a57d91321ea53d566b712e10e52bcc7dc0d16559660fb8e93b1579dccde6974db3c26e0620c43d4a4d9bcce0832fbd41be6641a6c475277d887d1c7dccd06a545b2c295161fe93819334551b25c15c5b165fe8ec0d3645445bec8792ef3079bfe7a47667035f9032ac3fde681a2d9e087818499426945bfc8d88923f1d81a6c5b82a5270f33849e8e2de663cd9e5945a9596b5))))))
(br 148
(br 122
(k 6 9 0x67bcc8b857a5679c5e46206c7a0aac49d5e31c99a46af6592746d038e846cb3c0e46af79afc31e0615f038ea562fca0b1de6a1)
(br 98
(k 7 12 0x82b3ccb518cf1bc4ba0e9369a441170f5988b65822df71d19645c3c1e57e22d42f363865c3c32e4efb51849244116a147d032e9960794ba84cba7c7418efb8192b4bceda6a50a0a2f235584156e8b8185b9e50520ea110724f238baad9647450c8c9ec3c91c14558f6bf7994114b1d236958979da9da6af)
(br 134
(k 7 9 0x22c65bdcd31ee69cec8392e559a6af0b332e1e43cf369b3479a1e639a620e52b2d5e17e65c3e4e1970f0f34db4d9a790f32761853b79b4d4a15d919a73b1969dc3c52bcd5e34d23166699970f08b5988b53d8e5788b69bcd9aa1)
(br 152
(k 7 11 0x23a79aac32cf363afc598cd2fde619a7d65c3c4ec63946cb52936fb0959d8fb65b4c558bf799a6156c734e76112d35e8bf0a587a2c28d564cca387bdc879225f9571b09b2452ad365d041e6cf2fcd3488cb3ec5b996a319e13352cdef765aa45e92325d2ad34d879acccb17ad31f59b0512312345b2cb33cc474f34b88553821e568392516254c2d35285bbeca30f345b4d362cccb0c2d33cd9aa1)
(k 5 8 0x21efb14e4ab4c8297e65c9c48d033cd7e6992741c5f9a6a565abc0f2b30decb8791f2cda6cd)))))
(br 136
(br 84
(k 6 11 0x1172cdeb0f0f5598989eab745d9632c7f95ec516665cc60a8320621ef559a5c44c59bd62eab10343e7a4e53d18e8331626136ab11632dee839891b1124dbdcc58ebec6593d09b65cc512b5)
(br 156
(k 7 13 0xb534c5a9a6ff2bc32ca71968b8292e55820d6ea331df60a7829f5a634ccb08b7d92722d96575a6895acc449e068990332d6a1ee63c4df619e4c43cb3cb29b16a8969c34519a62cc7db1cd3438b318e5ab2cd37f848cfb5ba8cb51164c56ad34d9234355ea10a12ae266384ad0e29d2244c4da625ca12ac454978bb4d5ec5)
(k 7 11 0x15629d2e6989734df755067a628386ad42be4609757a6ca58bfa3c4c5fc9e1a08b91a26bf2cc3e97e9183ea2ea52ce1ecb7a9e41f7312460a50859434cf1eacb3c8830a73eed2a11e58e28481a1a7925681c4ca39168bbfc51c4d9ff1525c7fa16d248cc5a626b4b43c27e21da74722a8ebdd07690bf32ccf34eba5ea4446d0334d228790333cbf32c7f88798b4d073d14e49d03a3c356a89)))
(br 80
(k 7 10 0x839f51d0cb34d4ac528e7bbd42629b1561ed2351de6af5f891d1c81a463dd23bcc7448d572b066d5531a3bcd8e1fe5992e66d544393625dfe28e9f48d9b3169a643e8d3988cb34d9a40c28c57aae46c722648d5e47dfe66b4cee1465796ab708b3dc91a8e62cb19a3fe1a2d49998b4d3739)
(br 122
(k 6 9 0xcf2cc79a2e32ccf91891946cb31e82ab0f3638ff48cf315e3cd2f171eea3a2c67a5e919e7593c881848aae4625c4d8f72379abd32bf)
(br 98
(k 6 8 0xaf1236390e45d5eab07949a0657afc40ccb7f92240c54b2d5f0510e57941415221267d4748e93b95a948192325ccf9ca44f221c98a449d90e48bfd32d3)
(br 134
(k 7 10 0x2069b2fc66a7627667a6e72d313b6597e26c67a54658cf4d965a6ff19a69996578d332d2232eaa40c57aac2456acba3c8c57913558af18e57b2c9b5a8531dc9e8eecb276a70692aaa0966725a8ff3ca6da618e57a657ef3)
(k 6 8 0xb32acb519a2cc82a9e76414b58fb4c31cd34cafc5a87fb4c48cd37fad47f8ee958999ee594dc1672cb0912bd565f9a612363aacbf1e6136a965c145a5059d8994163e20b3965b4e6295))))))))
(br 84
(br 140
(br 103
(br 107
(k 7 12 0x46cb5116fb22616c9b999f68d8f346cfb4cd164ed374cd2f1ff3d0b38d917314091313d4593f7dc0d1b88832d0245ad64265206899f6998f344c2bc6cfb1e62f5f665cce6216b1b16b03206fb88a242ae364cc5b252fb81879a0632e66b5458f332d2e71)
(k 7 11 0x7db3451a06c31f661a9c0ee9561b2c9b0b332dfe4d828e6295618619672166865bfccd1fe3ed9a9533ce44d99a29d869f1864a53b818b530e662272d55d3f18613697659f73398844ad4c309581bee231d29e5a84ed8ea72d4d2206b343822d26b312e45b2d4a46c974d881acc4fb2c9b0de7da540b6b3296cb938cb99a2d86f3))
(br 83
(br 97
(k 7 11 0x95a341474b18e57cae2aa129693a667a94247c66a0c4ad8e4461e8d24628d0f94a22fb0ea48e2a19b0f21e8ea8e52a19f8419c49511387a853a0b28d25691a66a1579ec2bc57c8cf3ad879c3c8fa52c7a589328452d429d18e87cfdf6b3)
(k 7 9 0x3ecaf08324df646caf25de6bd27e4583688d28512d78d8b1a3645b3422d12d77dadc24e26335f646d3b284d72bc34a363ed1b6b8a157c55e6c711b7a91b4389da973d276f32527f89da52a15bc6dae46c94ced5e4bd2327657cf491c7c16ed78dca59ab3))
(br 78
(br 97
(k 7 10 0x35c63a6c979174bd4b8facc48d0610583ccc41abd963cc63c7d6620c931071f107336b9c44ccfb37875558af1238fb1d069524697a8a4bd05988f351d234143ee4e4ad8f2f28e88a465bd2e522970f0735b9053cd0f0310e6b906c72be3e4151d25282cc490a5e828939bcd71aeb794c5487c1c57c8e66a1)
(k 6 8 0x9b2ac21d3655926fb15645d66294d77dadc2948f8aba3a6c4ed4779b5df6c716e0a16bade661af4b47c35d6f338b93d35df6cb))
(br 73
(br 138
(k 7 10 0x40d06c70af31e2681a1e10f1b2bde6b311b668999f6cd30e0a799fecb1e68192f3ce662cccb4589499463a0d867db5c16ac78988b23665ad5fe1bcfb22dae0c795cbc41e4e4396e63c15862cc459f6d711b5ab1c3390e63b0d9aa1)
(k 7 11 0xcb2646391b236cd598ff1e61e51b9da94cd65ad449c97658cd5bbec2ce0635d2f4166643d2720b3f7db0c35c6ba2d6e334d708da568299638cd066c74d7a0c0ca0bcd664cc3356e6ba2d9632cb77d90f35c43d67030c743e626bcac9fa1efb08ea57032dcf640d6683a858729))
(k 7 10 0x3fc2acf35a9f6c7066d06065153133542b30fb40d6e284bd9791b40dfe46cbd79b5c52894adc20c9fa089f50c8d9a2dcf36b835d9a829e7417fb2c658669aecb5b8cb28e2e3cc8da473114659851b5d968107928d968dc456a11d63a6c2cca35b85b9571d63a942cd0e16651d8d1b5bb35f71f)))))
(br 136
(br 98
(br 125
(k 7 11 0x25c953dc7bb3c2250f130ab27c3de7697658899ee65244585ef1d67887aad8ea527e284509de0627a87878244ca41a1f3d1424fa1f2d13d53d06329433907f1dd5667c75eec315627cab1ee28e36874b84bd469330c46eb2ab9f82ad168da8d3d15661bde2a24c49a5c45a5a30e7e30c877ba0c7b88763aad4a25b030ab96bdc1951655c6d9ed7)
(k 7 10 0x6ba4c9f65a845989327d9667a5c598adced23658d755d0443ca18d90559a9c598a1122529ea97658af29422d4ad715522e46f555c5c7b891a96cb10f2b8787b4ac41a570510e8ad2c7aa570f0f62bc8b3dd3e15e7b9ed4e22ca59163dbdcef235092743c22e7a7ac4c3bc0c1dd2a4588b0f77a9fe1e2bcf74188b1aca3146f74fc8c44c83254875787b45cad56c3))
(br 122
(k 6 9 0x7bb2c2ac3dd57235b9662acf765c5c59850966b791a9c578a15389527a98aac55a52a17b91f0ab91bde1ec3)
(br 80
(k 7 10 0x3ec7d966a7166918fb48d0f98b0c112b35389328c49a3ab3082cc526cb5a85b90e31d37317d8af24c43e624da75871f14e5a8d77d895c154b10395bed861471b06ba36b751a0afb029d0f4b14e4ec1656c398c5424df613147422662d755bed8e3ed6e0fb8aa447dc744dcc596474475f71548c948ee44d234dcc586f7)
(br 134
(k 7 10 0x30c16f036bbec1226ba256b1f18613645c4d1b5a88b46df6a702d5aeab899172d5962ad8618e5bcc41068763c4c25f3f4c506c305291b44aad8e2257a4bd86d77dbdc7f898bed362953e186ab0e240d12b50c37b89dca606137498dbedaecf)
(br 74
(k 7 11 0x44deeb733ca709d3dc8f9ee870d726c13dae897baad8e35c2751b44c7c2448744bdd6e1ee0f68da6d8f1d67bec48c35deefb0f77da570f94b0c35caf6589135ca71f6498fb44dee832bd6e1eeab0cb87abc4c5237ba0d873d)
(k 7 10 0xa511355b5c9499eb322635d66a706ba1ca38d8b332c6ba1f1b8f8912271d0a38da26d767855b5c24d2233daecb7bad487a3635d9610e89c6c439aea35b8ab44c35d478aa3e876389b35c63c4c8dc759e2ac44daecf2dc33cab4d827aadaec77bbec1f6d75a82accf5aa94ff08d9eeab23ecf5ab5d960cefb20c91122ff10f3dd96a520646d5640c8387867c0d1b7db5d6f3d))))))
(br 98
(br 85
(k 6 9 0x12311d529ae990a4c754a475af411ae20cd7528cb48deb1711328f2b8ea2e44d2ba092b828f72574707741e3a7a9d47ba0c839ea7ba7e46c3)
(k 7 11 0x11d35c6b91d1fed767c0c7facc24c67cce764753b8bb2c0def52bd6623aa513eaf13e2059e37a45972308735d4647449cecff48d176587f9ec22cdf070a7958a32bcf740cee2bc48a2e0e45c95ca5eb2361a84578af598af658509bd2340c37b2c81a46772463dc8b32cdf0715e1bd161069192737c753150cad8705))
(br 80
(k 7 12 0x14eb51137f9e69188b22ab54991b48d4eb322a7b8f71033ce2a935a89312b8abcd4ec711f49de63cdfe91863a36999bc8b1fe3ce2ab54993a35cab45deecb0d799a627a855996f737889c54f75a91b2cd4eb7083a07299692b40c1a62b315560a4550748d1d0af96f0548e6663cc481a66a793391bd53a1dd0718e57cac3d4ce4e95f235385050583ccc8ec4c4fd437ac8deec3)
(k 7 12 0x7baac28ec37b8ab67a7665c8c47d666589699620d3b332564ad3b1f246f761c147f8d714a33d226bc5d5614eb732c55b0c30d229da0624596cf91cf432ccf6b8cf798cb15ea71666592ecf9182549b35d8e990d78a9ef4130d5635c4dc0c59936c314e35d6612da3b0cd74d996ff19e53c8c08b66c5566454cf6594e45536f35ac345991765865c5ca39eec355899b0c61bdc598a32bcf761a9e46f5)))))
(br 80
(br 140
(br 83
(br 138
(k 7 12 0x2dc51839cad9a1aea334e96c30d77d85198e57d1cb78986ba8cc72bd870523635c9cc4d6644ccd698a306f204a595b1c439024ad4ad361cbc09d3dd2d4652d1614951b5e36ff19a484a5334639a6c32be8e44ccd4865631cff17acd18e69b0c3dabe732303db0d463ed2b0ab6b88161a7429290975ae7f889d254a8b07d7f9ae5254b1b63853d024bd2152b0da62fc8b46c90a265fcad5ef3)
(br 148
(k 6 8 0x2fcb71498db5c4e82ca167ec31e63cd234ad86af24635caf12aa57992b48d4b61b1c2554a2bc870c21ad0aa55f8254e642a9586d31235992b21c936992309552cad86cd)
(k 7 11 0x4baf497a4645d23518af79afc1131335d46b70891124848730a956a4bd1748c35bcd7ed3030b4caf5288ea46a3102829e691abcf6c308da8d6e3ed8e12152ad45295ecd6987d9846ba7491abc1858e10a616995ea56189db4c556969f8a352ca5cbccd9cc8c51bcc9d94b888a5a9aa4b5e5f1b18643d1d66bed671f)))
(br 78
(br 153
(k 7 11 0x4990e25e79a1da6b505aa1c97699aebd1078b91d9190723b2f49891bd451d364392f3179afc21c949e74749cd798879c9c94d1cd78a84db4c57a0d0f8384795e7520c6791b0c5195e0671660a8ba8e260f635936a31234099c83a6259618af30c7d946812f4449663a4c5aeb7)
(br 143
(k 6 10 0x34c31d36fb0c734c51b2dfe2f52122331475361ff1525d5e28cf316e28d0ecb6b83fcf3578cb6ba049359ad43cd466998e2bc88a1cb735cf635c6bbfc2be8ef34be2a2dc599187db1c65abd66c3)
(k 7 12 0xd72fc5b9f4799a7170bd4d8bd6bbec43ca3bcd2b428f3938b72ce9623aa3c1cb38194791b0c7f9e66b97e246af2fc28e26b73e8813fc409f431caf2de2613665ce5fe4bcf36b9a5315a8919e713093828bd79b5df624634e5e4a52f48cb7958c749de66b1fe19e5e31e4615e48d8e6718e579665625ec779d6c8993f49d2b8292b9484858e69cae5e9313189913486464e53179a5e94d1d8715)))
(br 73
(br 138
(k 7 10 0xbf2dcd716e6bb0c1e6ff5f8ff4bd86d323646d3244cf34581f5171346c1551646cfaf3a091312197a0b2b61b1c22d8e12e9f5f86ba2d6627c69a643cb0d7acd0c79588b89a364c5a60ce4fb345b98e93b0c5b67e45c4e0a2831b7f88dcbd2708b63c4de6b5)
(k 7 11 0x1aeb72642cd9afb097cad8e66946c31fe31c3398ed32369797893bcc5354a4b8c759bfe42224972ce0a0ce8966ad479a36095ba9e51b8185fbce9e618c312e45879bd4c261afda620612ebf79bd43ed6ed724e81b0d46264bf116b3059c0e3a878458ce7b18ea595b0d9b29))
(k 7 12 0x1febf1f630adc89879932bf2f5fed30d797a4651cd77f889a62fb1ae438813ed05e6c70a3a2d3e10f86d05662cccb264fb5eb3428cb334e5e2cccb2de4640c5eb2c334aed335c21da7477f9491ae93d354179ad41e4613ed6e2f5a61f6cb34c699f6b3668873358e31c639ae35cf343acc829466681af3b146ffa5a0a8143b2c28dfed31364c43cbfcd7415963fcd751add6b1f))))
(br 148
(k 7 12 0x2dc8dacc57b2c3d57e3155e439261aec755a2c3d4d724e7ac8d5618aa324e87a46af35d9635d6669c5c1aec7559662fc95a1d3b276af24695bd5a6a710f10f5fb4c34cc724a6c5f8a35ba4662262b716d1473155b1daefb1f6918819f6911317db5c53c53d2e630f13a5389162c8d4614b87cac21f314e9eefb14f2363895c150f1eb2357895bd49192f25f4b958bf87cc5a6c3)
(br 123
(br 156
(k 6 11 0x3d448c63a25571318e0a344c4c52ca358e621473186a6d6efb18a5eb4c5b9162be2e7db2c7a8a33144da76620ca4dbee2a4c45ebd646c3)
(k 7 11 0x6992361bd45b869996932fc1af538d9ea89aae6a5e8ab1f65aadc5ea7c4c58e34deb0f236659f6186271d055bed8e5ab5ed28912211653aae3a6b863a2444ad42ad27448ab98afe262bcbf22c24d228e9aeb56585ac7444c4da631cbf2c6b744c16e851cd124b89b47d378ac7413144aad8e27d6ad77d91d18a4ecc41231f7dc558749))
(br 138
(br 164
(k 7 10 0x4ad5e45d162dd175ab2c2d6961fe22ca755c757f1b15e5b91d3fd7e2bcbf4585bc756b0311b17f2b9892b2fe3a8b9177fb4c5ba0a519475f857e36bf8e8c70c75591b5ba8daefb1a68191f7d869afc11e5954d174ed2c5786963c1656c3)
(k 6 12 0x16acb16a5f9471b17e2acd751bec4d82d65ea3cad0f439fed398816ea331df631cb323a6ba8c2cebebf18eab8d95317b2f3fda731bca24578fb6b87dd3d2b61861cac61a0afb08730d025eb4e6339))
(br 143
(k 7 10 0xc22d5a6bda5cc4659a634d4e52ca32cc8da4e4c696cb13e29526d35a93f4ad4b34d864ac4e91d449e46598630d4624c9f3144baf4c369a45f749057c8d4e1124dacc3fe96cb5a90f13b2361844d6e31586a311343986c77d849ad48988926d67170b389bec918773db0da739)
(k 7 9 0x17e90c74914c46390369a942bcf530e4635c91b0c91abc44d867db4cf7390d70d744d56c734df621aab45a24518bf45849d7eaf619f61dc97afd2b6983ed234934d12123519a6a71ae69bec7da465783d6267b69b0e735b))))))
(k 0 0 0x0))))))))))
(br 102
(br 128
(br 105
(br 127
(br 141
(k 7 12 0x9da8216e66a119e43acc21cd60f9439ad2a3244e53d35c5d334eabc378af0d64e549679be2e0f66b47c50b3cce1826b47cee43a8c658fa59977166aac9c7c98259d5cae27327ada66283278fa7c33cf9282928cf3e56a77ab88cad47cd04fb93a4c304a0ae4d647d66284286929e949284af272bdaa9ae2e0aeb31667533c5ca4c569727b0bd5093d599722ccf26b3e8a4acb454f4b2ce4a9ccdf697)
(br 144
(k 7 11 0x975090757ccc3d45cabc5aeaaa6a86667b1ea2c54220ef5918a4992a12e5e68b0ad7a87d30d5e4ccc3508f528a45c7a8eecf9c933a6a85162bc57afc1ec6f25d46b91071ed5e22ca6ccd7e45d4d518a4a9aa361a84d74b13e578a15f8831fc9f598ad12eb90b1339e6a10ae33cb129acd1604bb255a5cc3425d5a7d0cf5364aa124ab33dcec41cf98b858ce4b97989d24539919233e44f90e3face76cb)
(br 138
(k 7 12 0xa09862bc83a86662f4af22ea090723e6651847a8d86a1a59ac2b699ae55e48d25296c329333509ec48c58a96305e74950a2c102ad47840a3d46224ad2e52e2b4b1272b94989ba669717e5ca8d7a5ac409335ed348fd042063f390c62c89728d6210ea323c99bcd128c97f4950bec17a8bce63e27c8b9189d112a3126b50f2a488936d041626d449493cd164ecb)
(br 156
(k 6 10 0x22c5995e6b56c162ad2bcb33e8af0b547accb62b43b8a6b119eb50aeb345cec21c8f22cb5599172d646cb2928faca10eb325e76fb)
(k 7 13 0x86d248c89124733ad8853d47b0f94e89d489466ba588cad596245f73d27e9188f2ccfb3d5f3410cb8ba4a3263a14c95324f9a08246770d476935d03ecb59dd5632a09335047dd263a27c97133b5a0e892743ee3b5b0cfad917a58b37da76274b922596532d67dc667a32cfb1824499e1b6333b92da47d9ea9d99632d0744a921ecfb2cd927c94122e9296b3b0569b5494498250bee3345)))))
(br 145
(br 101
(k 7 11 0x19c839fd3616240a6d5e102af24eb5478812f48b4bbcc5f91e28426cce7d57857cce0e142af15e8f938bd2e48b4b9ec518b12e423d6a81a42672421727f99c1d174d890ae4ad4b9bc8a925878b190941495332b8a12252e15c58a2c9c8b1224a68ccce4e2c45895a59a2490c662e9f)
(br 141
(k 7 11 0x3d8de45ca4acb2767a8c8b91767a6c35936494274a12ba4e839f4f6af0b12d45733844962489f42b93967ad64e16faecec60d262e9f06b4cd7a7a85995e9f3cc579d4998914ccea1226f35af4cf3e8a12bc4a59e1226f35af4b7cee2e972daaa9425782d48da4a144286b46a859e2ccf5378a13d53ea7)
(br 77
(k 7 12 0x8ba1a324faf31927b22e9c917798c35355583a8441e6633c9f538a161bd4524fe3027d23cce4b84fcb2b12e479578f31e60fe7d5e99c9c949a6cdc97293175081e56240d242c85a99d7a40ce45cc749289f15d6a4cd2e53d663f150b5479e63ce6e1f46f0a15eb0c90cdcce1872183c0c7aa3e52c50c548f9422f4a1b4ce4ce17a7d284f617a50cce0e1254cd3e224debd0f5266bd37ae44fad51ef7)
(br 61
(k 7 12 0x284619eef512712e83d3cc3508274d659c9cf75e8a32cdea2ce062cc9741c3e9872757d2c22c7d508b37a94124f335e8a161907142a7a82479f450b0d5f5b07d4b8a143d274f89ca2c2c53e579f6b625c5f93e1f55f2715af729941495673b)
(br 69
(k 7 12 0x33d6653c9c27e4e49c5393e59ce5213391e79cec8a856ac446563399082d63260a7cc34788bb0ca4b3d460b1678c3a6c860e29ecf25c9f79a842733382a0e23c5c987077b8c315a5c967613cc5994e61c1e42f5142598ad2853e27cc3479e630e0f03)
(br 53
(k 7 11 0x24ea35ab3c2cd2e53d27519bc465075089523d5e1431549d46c31394a54e2858625caf0f59084692263a4a9e0e17aa17994f30cf52bc9cc547a8bd2bcf5b0c9d460f593a8ca72d4af14e93b0d1f4b1174b92118d4e30c53ad51f2b)
(k 7 12 0x90a1e9f25c3184288f50a7ce6a713e4854e16b394856627ca67988aa427ba7c41cc6a79592c4862e5794e166b52429ca9c938aac5d254a94e5694cf34f8928f75a8731828553a7d1e0b53cd429f1ee8f09f47a9e565b)))))))
(br 121
(br 100
(k 6 9 0x8fa3618647e2e7720e41d17589fcb590a6c46e82136b924286ab66626c359428fae48fab62e9724a12c5b1ee4e1b4973e63624c4bab4234b24087b3ea6c24f253da8642af)
(br 73
(br 90
(k 6 8 0x21d4251d273c88b24ea3a057315093c75395091d5cb3c21e36039bee7e878a882b3c32d0f1593a2451e561f64228b378da4ef9)
(k 7 11 0x27ead17ea117a8915e2e43fab4af2b857ae50f330895e9292255a07725eaf1b09551937335c9bc24e8aa84f92257a0da79225620af8da2b410575790e4bccd727d12b2b44564ecb5884ba062864f1d12f335ca2ca28da27e978f88725e6616256973370b9bba5e3612e65ac42452e47546b91594bab64efb))
(br 64
(br 144
(k 6 8 0xb123aaaa8445d625ace41855e5f8af2fe2e29aa1619a42544a9f55e32d6af907b5792e28d6a554af32ca6c7e2eb9)
(k 7 13 0x47ca29598282bdf33d5562e22c509965ca5c35c1e3b272662d63a3e62e1f24495d331ad1fa09173ecb12bc488f2b92d68a28c5189745d36b12663ed174cd3651ae48babcb59cc6c9c84bccc8b9f67f28cc30fe9587f99afc41c871fe6695a4eb5a485091f274ac5887922e7f50ccd5e069a489b9ca844d92e8912e51ae57a51e0646d2b1462e52efb1391e4b94b8798ba6e3f15))
(br 55
(k 6 9 0x506363e53ebd136b520e67ab48da2e9391b4cd1f5a91f46d331f72756a244d88ba3e9b0f58da3e9551b044b95b3ec2f4f5939ad4646c46deb33046c86ae4568e51e7e99c7d36b9)
(br 46
(k 7 11 0xbf1fc45d46630b92f44e4eeb14d95c56844d0542c31369488da6e76cf13b5044cd7f2950899a6ca35ca1c8a9174485ec5e7249c65c5df29f0a3938509625ca6e4217a8914226d7b393e62b47082a448aa257a5a88fa1a895685e90ea326d721969f0bd7da5c8d99625d155e8671dc978f89f1de069b5892547433c978ec9c33d362253e4392f1b14621d6a2f667151720d297588b54393e61c854359)
(br 163
(k 7 11 0x15e26c60a8cd68d1155c98275116b11154db3c47d465795a28c47a84af468af2b423c8b8aa84d2c315e26caf4689ca6d62570b12bca1908af0b2a18a9ec2be4e2b4c10b54d9462d55eb907d2d536b110e30cd221cc36092530cf62d422cd2c367a864247c98a3e7da6c578fe45cfb4384d9fd7a256cf45a862a4b)
(k 7 11 0x1274cd12ad08b67a841f697508a325cc6bd146578cf21a895694126e93c9493becc315f33509ec57857c9d4612e89568cf5a9d449d461dc1b47b3b99f37267074d89d95a3b8895e942fb4bac43ec65ccd722bc9fa069b32d6226d6a2568b22afb113332d54287)))))))
(br 139
(br 100
(k 7 12 0x4393f3b0b326ca77d8af3dc162a747cc721243259d99c908871625690a9f9d95e524af09523493a254e26d0e49d3f3b33dac1dc4b982a12cc6ba585395a9f14e4face7614ec195850b053b4cd37570a1a5c1c4b8875385aa6c59a5c59a7d0a2cc31a5c9f1121cd0ea75086b41c53acc86be55f1b)
(br 64
(br 181
(k 7 11 0x4566f4d2422bed33d15f3904fcacb628cd652c5f9668545931485394dd5c4f64e998f94ce424ce62224f92ce72cb09eda51b485395993927b69448af27df20b629a7c8b26d9f3b0b3142893e45189f22536cfa28f92cc51b3e720a69f1f267a6dee1463fa6c4393e15a791fd362668733d46a10d64dabe2a2bcad33c9dacc2862a83966679646793b599a64349)
(k 7 11 0xa148450490a850e67c6c9d89b2be3627cf9659632964b33c65d4d47391964587f5991b32d5e3ec67c6d46630cf5f8918d94b06bafc6e4216297136b3136cf9c83fa5c9da364dacc8db3d724845799f1b7cd549d8a13dd0f339961667c99f274ceae2860e0ad284b32ba663599f498d8569665313e4b93b1ad5e5999c4b95e598a14ed9f1b0ad59b2e7279))
(br 55
(k 7 12 0x14b1671b12990a4e7d833d6260a6cad2d6a78d88d9f6a72cd0b4913628df71f12e5189f12a5c8d6a32ce362cc8f8d6a37d84c6d7150d6122abcc5294e59f1b08926aaa94860922448ff31b5ccd36bd08d4b9334d899a0e751ad2225c9b15a59a7d1227ca9933b5a6d62cb)
(br 163
(br 37
(k 6 10 0x1ae96a31370714626ca728ceacf1662f4af12a50912b3b58a2a8521839460b2a128c9b65a1c678b30cecf5089b2d72b0855394259cec796084daf49dacca332d129f)
(k 7 11 0x29ca31275383f4d946751360cf27539468d14b5393626e0e0d74b13934bed46c30112b333cecb60cea14584acb4d4e2a4ee42674d8b12cc893e444c65969f16649d4e5184ee42771fd3641d5747cbd6189cc5507136bd09099d373b0b94d94659b2d0e22cabcac8faae9b05091256a2c9b2cccf3b2327cb2d3e5d))
(k 7 12 0x5f966538a75882968b509214dd14539464dce59e2cc90966a14fd5c4c5394d90e4e53ebd028d7244a1c449f29fa2b2c4582ba2c6353860a9cb343850a2caa96c7c9125311242885224b6b31f2cb4f8609f259ce444945555828733d373b)))))
(br 103
(br 124
(k 6 8 0x122a72d6422e4bd8acac21493538b52ce969dc9c2cdf64ecaaa145ca4d4e126a70855388549ced6b1b)
(br 130
(k 6 11 0x1469b90c7c2ccf61eaa735c9c0d727539213dd36122a72b49f13ebd0b121d4e4d8794fd1c9610ac12d4ad13653843a9e42b913ebd2e825e2afb08f4fad5022d48f922ad121538a7338b547ae5272b)
(br 142
(k 7 10 0x2f424e3661a9c7dab48d94e56ad4958b58d8791ec9bb0cba232564f29f1f67ba385a9f77726c5ac7c2d4f31b49a848fa4e1162854f2b0ad29d231b0a725e36fbac89d96612c90975428b2d4fb1219da9e8eb111b5396a4ad377d8b112cb50f647bec93a42a7a38de276a712babad481a2afb14e29c775ac6d26b9)
(k 6 8 0x9d9871f08b50c1cf706db585acdaa79dc9c598a1498bf142b32c5162569351cad61c0c244a14d9664989b8388d2b4554ee5550a1ac4392d436b112509215ca4d4f1b))))
(br 97
(br 124
(k 5 6 0x2f4af15e539373321e28ca793bec4889b5a95e274892454f2b)
(k 7 11 0x8a9273d92b83a8440e0e29d2140e9ac91334ad4e8393328e4cd267b1365388b1ec9ba3c1d4228ca715a6f11f56d1c5e94e56d5a51a4d1243d1f28ea112b8f942a760899a967b060c7e9620f2195a9c47d0d44a0ead64ca44d91f24d4e83887bd43ed5a53c7c9988f4faf49385aa3e560da8f99a4d1247c489127aa9d8229c1ed0799ab59305))
(br 157
(br 73
(k 7 11 0x64ab4b9284939f45c9628b23afb023ea79fab5922529b32c2331b9fa9d626d1167d9271f4fb3d8ad0fab965a369711b5391f04fd6e661f76936c9c3e96a4c48f53c3e0a890b59385c96b458ca422bcb529c5c95e5a8b52e54e858785aa9c2bcfa5a94e8526e36f9)
(br 79
(k 7 12 0x599e4524b2448f28cac4608cb1e513590a76091917b39495125d2723c88fccd12810678f9ee5361e4964ec90b512e59da4f22c6323dd3125c53acd931d0c92042ccfa5a9e61e1f48f16a53acc29e730d938b32d53329e36f9)
(k 7 9 0x12524b4715e3054249d676b21e8da9c22d42598b92cc86a36c153974579255996b0e636c6d4ec909b7b847a9e1e25ca71f6539b459abe4f0524e65a8e14f2748423d4f392e857c3c9996b2140927485922d5332665aa044db2416c9b64a9e36f9)))
(br 79
(k 7 10 0x53ac4a1166819431907b9992b818b52ce36792062cca7a990312e53c6ebec922a24a7b9389b32e6622a7922a60a3e56197271362c597331821367d29cce2c59616ac93051f2ba9c145e87b26ccb9992145656f9)
(k 7 9 0xdb2b40cfb07d9ed72751155caf4938bd7ba0632453ac4da1970f44ca44d8f711287659310ad29e4e890ce102b547c56561123256936c9c3696a5e8bd5c88729d63157dc145794e4d9960cf210b547c565617b0f16a5c8b95ec55f6f9)))))))))
(br 129
(br 100
(br 89
(br 160
(k 7 10 0xa39ccc30b663bec2da2c38912b513b1d6467988d9492427e3a919270b74a95731d375d0da30c2badd2b45948338fe63a548da3e9b799e48e92f3ce8a47456ca49490e79a8491a7eba610f348d298692909327cce5bcee3b69)
(k 7 11 0xd69f1253987dd152133a6c3ecce930ce485e64856e8b0f391a5e48e321e73f2d32f20f3b928a2b0ca388b9f86721cb79dd76536d2420af0b24cb794a3a484a2c2c26e42f309f9dc756a4740ce9b3c9822dd1729618a6cbd0b28a2b89b5b9860c28b1e527290fe57cce4f82da4d6f3b92d5c909234ee3a2dc5bab652297294dd86475f624679a17371e685d0c79cfc4586b24cce24d5e15aaf3fcee4a7b))
(br 97
(k 7 11 0x1129d0fe49a944aca2bed3a126731fc3cd0d3ba2d4a950f65352345a1629a9d24c25c7e56475237dab44bd23339ee608874e92912b8ea434d304a6a53233cd160d7073cc52e5279a467b57a8447d6e474f6242949e67f1293cb1c8ea4267528c718e9099c22c673a9334853ab7918678384eadd829b)
(br 91
(k 7 14 0x948b544a4c5691d4aa7e3ec9d9af332d5121133b2749da56462749560a2c8fa16a08739985a6672310d578ce39a1619c9d919ec63a24908319cc5b99b04fa4cd21091ad30d99a2494a4a9090d99b051643486a2d070633c8a998d123ac8d6a2242758e22e672308b99b05f69b)
(k 7 10 0xf73b42d2625292a428b133948a51ee4a90a0de6af112339231bcfb3f95e0de4a5e73329e928f399c858242d232d292bcd6a9b0919eca14185aa9526246ad3ec97a4683ad536c70890c735a952621693085a84ce83a6cde12797a4df622497a16c10f74fc8d16bf))))
(br 125
(br 142
(br 103
(k 5 9 0x1191e42767bb4ab4a2a94b917e0f36956a4423d6645ac451cce6b84ad15497b98ea1)
(k 7 12 0x51b1c51afc63acc599ae63ac44d96651af42767f598a36b8b113a59a258e7b0b12e5ae2766728e9d97b2759a4c49e32488f20752f4cf471664ec9c2764e23e56c729a4dbdd12c30793d8bd8a94a09b3cd353b13b45a949dacd6228c7b454b35c8c30c69b2321474d8dd3b3c92b26d8e2c74117a9dda522672765a42c369a68de664ed225aa2c23665a6a8d12b7))
(br 145
(k 7 14 0x1374d1276267a2f6822f69a8912b1163f98e652fd4a2fd4617f25508cb2ccbf17e59a5467a842c5ae638b15ba6cf227eb0a373d1374eeba2de672513d28ceaa688f1ae6396e2dcce9b5ec5513591ae22ca35bae46785b89b589227516f3b33e1a0f263982a508d2d51e16e9b3c9d46b98e4cd635b98c4791b23d42cf8ad242c49d28cea67a829e85bceccf9286b96f6916ea3236b1b1e9b19)
(k 5 7 0xa2d642fcb72cccfa4c6cb488b9f9824fd271fd6646d9f0d)))
(br 90
(br 92
(k 6 10 0x21c91a7c43a469b28cf312f3ce2a9312324635912f351b5c2bde643b2c0ae8f7991b26c26de66b4f82bcec9bbcd2625f1508b97d050eb312f2331d0d647c8d3e09e96e369f59926cf)
(br 68
(br 142
(k 7 10 0xc72cc6b86f24d66f312bb4b0c5a5774fc4dd7cc69d97ab71862fcc711eb34993f0b28b4ed6e1473f22d9e5ec6417b3d0f75ed06d2146812370d0b74daf6b246cf327f8109b3794a16d6240da6921ae9b32ca30de8f05edfd3651adebb23)
(br 145
(k 7 12 0x16e79a6c2b96e8b4ec67c6c5ba5e35de68dd0463966619965b9468d8d731de61368daf42cca36b98ef3a0c549daca5a68219e61bdc47936c7276b7acc9422d7e5193632d1e28cb1a768b17a86a6d6e16e798c65657a9b6b85ec1cd713f468cf5295d673d)
(k 6 10 0x5242f42dd370db4d049291b22c9daccb4a6e1a02d9253626e96bd0f731cb74d9175f8ad644be2a5664a0b3acc966e06f59c6d0d06d3c91631e3715a0bcc2cccf26f699293d516330b)))
(br 140
(k 6 8 0x41d0b17b231669323646cb6518a3a765945b3c4ed4a83843a9616116cb0a36b96e9b0792c9695ea3e4628d9eb1)
(br 60
(br 172
(k 7 11 0x5f8cb21a879790d858d72fe7632c9b18ebf79a943cd421e72508b52cf5961ac659e6a15f879b5cb74dc8c5f9362dc6597e87978f7136d70b14dade4614b6597e8708322d5e4f836c8d36d779c544389da4c87798f34dacc9392fa59150a15f8a123e571d4f646cf)
(k 7 12 0x141065936f74f5418a94186cbd0b0f3a0c8c23cb7166f3a08c31075f96e8b282b30fe35d629b91c749d8b34568216667c365e09b588f3a0c3479c56464ec3cd668ad0456936236633cccf5088b16e9b58c8e3b49))
(k 6 10 0xb10a386b3c67c74639668aa0e454fe6789f9fccf48962f30409fde628c7f1ee83a2d9e3dc7f07ba0ea145b3d220b74d9975f09b5bcec07f36a6dae2bc8f65bcc51b3d6323)))))
(br 95
(br 97
(k 7 10 0xcf21a858a352646690b2359e435a466786b52ca4475195189d0b2a5358f722c459ef41868a0cbc85cdc9bd2d668926ea08cf4cc67a4e83cae3a4de1624c525163cb3ca0a265e53451af419d4945b3e461168933c338675999e2668b839bc2d91633d46930f25789b33a9422d9622cce51c8e52a1)
(br 69
(k 7 11 0x10727c59a4c20e8aa850e284b93f889454b349cbc93a0e20ea17b89dc9d073dd3f2326e304b343c2c9793b8e9664bc609232751891d244a52fa2a969dc1d42cf13a41c4ee66c133eaa33c8986851a2566b7)
(k 7 10 0xc12254665c3432cf352889519ac4bd0e1e53e5186b49a841fc930d685a1d421e71b0cf21e9679ced0b44acc454c12d893858a318e43bccd627cb70894e94a8765ccc6583fa94a33584d947374fe1a0cfa592f48d3685a25664dd2f1964dc8d0b27f1d26e9f8452568b2950831d2651c2c4f9eecb18235a1a50a6e6648c359e446d159791579a46a105ba6e1a32c9b5082dcf29b18f1b59a26826f)))
(br 80
(br 97
(k 7 11 0x6399f2b4cca39253d69628eabcae8a22d4532e4e41e67292670b10e41c43a2495a4e530f20ea48af858691e49d225e60449bd8283d64aaa9aa594cdc4669a11a28d163dabc8f9489f0ce19cd618e33d6493ca53a8f5e863a3ca3256a5a2d9f23)
(br 69
(k 6 9 0x10b3cc8aae4c105795c2bcaef3141525e72724b0791b2c1fe4635c3f95e162b51949941799074650eb31127aa56928a32c4b9a78c124251d3e32cf)
(br 55
(k 6 9 0x216918f348d7a60a6c46546cf12333d46c725228e4627d5a0ff235eb2c136f31130b9b90b8c93f9184dca52f48c4d9ea1fd1216c939fcc73cbce82b3)
(k 7 12 0x2cc6095e1ec9f1ea8ca0e8719e4f87943975675919621c891fd66a519e63863c65669313e33d4614665a349f1ed5e33c9ba7c578fe7b59c8c4994624d8e0f6af2f48727d973316626cc70feb34999e13eb3978cb31c204f6af10e57844cdcaeb333e16304c715992acde60bd4db5c3ccfeb31e631b1c949e6318b30ae7ba66633dabc53d46cf0af4d966504b3484524f34d65a7e467d))))
(br 135
(k 7 9 0xd72ccc312511b3d505125c95950458ad34d3cb2c35c3e912935b966274af1bc578999e53ab76582b4a5196b33ca243d966c161ca42dcd728c4e94657b2e6628c0e6b744b2c305062dc9ba972921cf2b3928792b4cb1573cacd870b)
(br 140
(k 7 12 0x99af4e651adc28e4685a82b30f248d0b4eb0c4d99e0bd99a6ca36b835c8cabab30b598a6a5499af455d3349d2b290b74ac2d86c116626c9f33cb724d16b908727cb724d661666731cde19eb31666badd1624c5d16e679670b0da6394690c8c484ce6f19652427aa49e666594856e67a2d621af331ae67c946b96e67a672927a35e9a14ad7242b792c2d8283)
(k 6 10 0x658790b3294dadc2d2953c8af26cd724ab31664db0e52c10cb5e87328d6e0b63f9bc479463f96e83c95662ba99ad32514a93ca45b97a59c5586891662aa9f33c32c9b99adca0acd16b9))))))))
(br 141
(br 89
(br 90
(br 68
(br 156
(k 6 9 0x8d14ebd0f333d46438bd18d2e810f34fc91a7ebd4b8a12f536284bd539bc0bd4bd6cae29c97368a725ebeff1160fb9798c154c636cfd2e57ccf3cd8e42d2f4ecce93)
(k 7 12 0x4ed495043fe8298c54a4c7429a33250973190e29cde2f67e19d4a25cab99d273d11f24d3629c979d9197f84d1b48a99d0f4511a25ca7318a727a977f85159e670bd47cc697408ff3e53f0c63fe7ea717a9b378a12f4f9204a0bfd0e282a4b1c4f545318ff4ee7e972169795d9d99d264905e98c2d9bd4e1435f19745438674998447c6f4d8a1438c719d2679))
(k 7 10 0x4f86349ab427d0a33d074089320449a6e7227c456929cb3c4bd3b5257e933c89da7c4faf4859fe871712175943b3c309493ca4e32a111f4f8af4d8cb10eaf10f1910e9b3589f15e875388527ca16791d1e6af1f3190ce9b49ae48f8af47d364f53b08747d3741358458634690eaf5393b2772f15af3232568794dd5c3ea9d26c9))
(br 125
(k 7 11 0x1164989344a9c4985724de6970952850e214a1538ff3cc7f9e69345879c7c4a942cf1e69311950a9cce2dd1723eff2a67fa4c1feaca263e2e526f34bd1427aa78bc3c919e65b92f16343bfc2250ef38f9490a1535fe9196b97c64525428953a8c3fd96272ff3cd423fd4e1414e50eff8f8791194590e4da859ec7)
(br 100
(br 83
(k 7 12 0x2933b4a42427d256e6a4d3430a424a68a2927cd14b59b67755121af95f2504a9cc975088d57c1c4592e25d262942ca355f3d0971b50f9d82ca93455089d9b5265aca2a4a9eb021b4c26098ca4a3e9d927292da242baa13e8a4954f94488b469190e7250ce39cc487cf52a53454d2a46cc44aca4daf5)
(br 160
(k 7 11 0x14225cc7498a2a5e3e6f2dead8939b4c749a2c07da2a5e3e26c6b5784a65e798f94a4f33ea5cc707d79abd2649157ad93b3586b5786385b2be8a9b8f8af1165f9b49396d0f08993b1d267913e8f95e28aada3f5d4354222caf31d2661)
(k 7 11 0x15d0b18e93a4c9d8937993b4a53d85d5c909239ebfc13663044ca68a98a7a5715ba28a2a769baaa7b0b1453d652556629e9aeaf1707322eae45cff4ee4219cf5116a18587fd7e3e2955e31c6393baba2c7993bababd2725)))
(br 80
(br 83
(k 6 13 0x4a55f28d0f21f0708ba532111294cc52591bd4a287fd16825349dd664a164bdb693b29b2f12a2cca6f211a378f6498676793f7b2f485a5e16dfe9196491a5f21aa92f28b291152dd069319)
(br 139
(k 6 9 0x485450df0b28a51a426b145485161bd46cf21e28d0f3792143d4a4303599f494de8a9083589b2fd9f4951a1e5d)
(k 7 12 0x19e2b5e685cdd2315a48c35bfc938c85712e8798f5f515121ac2d98e5712763a4d1629319153234b6a2a247f85b25e7fd15131f1194b9195198e6b08ca5cb6879531e72763a4cde2fc5152b190aea29194dc8731ebe8930d04116cf1219bbcc8787b9bc2c8798f23ac90b3fd239c8c741d0f48e5213e438ae90bfc9324651b3c9d9599bc2e3325)))
(br 95
(k 5 8 0x3d4af0d649d0424acf3998e1265ec9449d04c219e8524d16892167f8595b8af42e2e2be4ac1)
(br 75
(k 7 12 0x569ea9ebfc49858d548d91a32a70a7908f511294d6c32cf537c2c37a9e1f1703fe8b1927b0f0bd378bd53a7e24d45949248f9960db0f5ece51227e17b2394a251915a14f1f2f513395882f4cbada3e891ac224c6a724c1b50f448bd8cce5722b68f8d6852bc5ba46cb24cf341)
(k 6 8 0x929ec872768fa7c9328a51849abd722264a15eb9538af29c4f62e2bd4f2111260a8e4642c35c8744d047a88744c5c44a9e1e8d)))))))
(br 101
(br 145
(br 75
(k 6 9 0xb50d61728b2d486b72421ac750f535af4fa112538ba7c27d72284915e8810f3174a42c67accc9a94af51212244af4ad2d4ea6f)
(k 7 12 0x22eaf0a12b8a5284dec705aa254a1123890d22b70af8b8b511aaf6b8245168d0ce4f56222d12b55b98e9b033ad4c72bcc6162c737a8c45d1635d3124f5d5045185c9133187a431705ca34a18bdbc8622e29c3cae1732741c6716fa7850dbe2f2128cd614c1728d458b6b715f0735e669f))
(br 73
(k 7 10 0x21d314549d90e44a944497297276378aacbd3b4bbe43e54a2e491286522b68aa850d3c9294c46392ea112eb918e5abe6aabf2663e4d61bc8aad63e49c22d4a44b1c9750c6408fa5d6af99d8794949dad44e57a9d9b463cce170f1f228c730ea2e4896057a979792719dfefb)
(br 81
(k 6 9 0x11f4cc58912b52b699bed0f2f1221f355408912c45aa254b1718e2e4b1878589be330b14a11243c64fb8a8b53edf2ff)
(k 7 12 0x4b9bc2052e2fc9dc6516b712f45d3b4ba7c17a97378f9172bf12e52c644bbed0e2fc44a5d3e530bd4b8a12b4a503aad52f0b378a1112b50bf3ed5a4bd0b508f95ad644cd2f08999c5d7e2256aa54384e94a50a1c50abdfe3e443a24868b9aaafc44c6445cbd4bc3d6e7312f3fd4245c9f87823287a254ab72bc47ea69b5a83393a22522224f945addf663))))
(br 81
(br 95
(br 80
(k 6 8 0x112810b2918818a9826f216799fe48cff539ec0df2f9489731de69311644a520de590f63786734a2c5a86f8ba0692cf)
(br 68
(k 5 6 0x2d45aa14639e6930b55052625eb5a4c3422e855b9e63cd26fb)
(k 7 13 0x9d1ea6b1e69333c5e87999e650f311a52c5cd653898c5ca75559e59a49451eb3117b410b21651a45cfb32a83497c82f4f54685ba0cc442ca522ef948cde19495246539656e3e47c9952617a5967d565291122254917a88d57b0422e2e3b936266bd98885c5c77869f617b33266fb5b83ecf685538a0af42f56e850b73eeaa813584a8bd489bc13194adcff3d92e8512e9bbcd26b9)))
(br 80
(k 7 11 0x24c44a1e8cc2c1bd2e449331ac897dbcc25e9244a32ff10237c8c2e90218258d2444a062e2c43ed625d05aa5c7b588b544a05e62bcb53ed1716240ccca79191926614ec1a496dfed725e4bc37c5e6e5744d95b179192f3fd4f2d6321ec931bc44c8e3acf)
(br 90
(k 6 9 0xfa17a42b3d4e10242ce443c65aeb11f249a3e2467526f1721e9210a49a9d9e0c65296e21cef4922a7f94179c7dae891fe2bde64f90eb9)
(k 7 14 0x22e2c5aef505b8d667a44c13e8cf4a97253af429d8e6bc3c4d9825c8b9304fa35ccf53c641234daf4d76082f41bd7a7a96536910bd4ab04499497aa256e12ac157a345e8bd7f9e63ccc16b8f91fe5365f1f13347d365bd2f53d2426d2226623491a4a6d82194aa891a0a6d195caf56efb))))
(br 121
(br 95
(k 6 9 0x970d630d5c57b1c4b8872948155c448a52052e57c5eda234fb4ea6c102b9224fb4b849592186aaa50ee224c2a114244ad58e93)
(k 7 10 0x58916a12d49192522d92af04baf423666af91844af5f612eb1115a492315b5e9be72895a8b123eb5246af64a6c4b84856248d728b5085894239a6c2c6929c8a4c75222e68a977d8d725644a845254222c4bbed72935ab3c56856a755e1927dab42d512266fb1dd6253cf52d4d64ac892d59ea14582257a648679e4895aa8526c7))
(br 125
(br 73
(k 6 8 0x6d22d2725c1d4bd4bbfc4b8bd8e83197a977f83392e6312e33af5f2b711d3e5721f2b92d8da5653d292ff1598abe42de925ec75222055910af927a9cbfc42c756acf)
(k 7 11 0x19eb52dcbf10a31a9c29a8bc8d7e48d8e16a63c744891963c8d9ea111f25d6e4f51d143456785eb3d1d63852a3e5eb3ce617af90bd6b96f2f9983dcc6b70b748b3c7b9ae6399ea11ee1bc3186faca2499c65ae4644ba459e141525225a98d6e13f44850d25226363af6469b))
(k 7 11 0x9717264afd370d74baae5095e3e5ea5ec6417acf12eb78c8af08b206aab7649cc678b1234b929e63a665a9d492a664869f295783a9af337a82456e639f4a72d57b2304592b55648893245b25c44ad6320b65792e7d2d4a78789fa2caf0a7112b542a5d7e1372927ebf0ea4397b3714e508bf578a143c3c0894a9f3459497a26f25a6c658e93))))))
(br 123
(br 101
(br 125
(k 6 10 0x12661c9c2dc3fb0d131f0a54ecc3938a6a24b9172164bd44ade671d1869982b4da5656140a268a534c39c84b84598d4b452d3338e8972d2a586cbc1125b22cc6284ad294e62b440a858717)
(br 135
(k 6 9 0x94ccc2e494ab498ac4fa28af95acec498935c9430b333448294b33394844927337cadc4cd12245f214a5096652c30815b8c61bc2056e739998717)
(br 130
(k 7 11 0x1725686320d6250d6a51441ad6768711e4b8af18e87170b141841d1676455570978bd14b5a1adc8f9275a87c9fc589b4b59d86d142c70b98aad6569313a2bd42c30bf98a0e1265b8df3141d621029b41c47d26975c94915a589b45889d5b9640b3694e49a2e4b547a04b4a0ebd448972d41bd3649ae494ab5f333)
(k 6 9 0x454998b79d9731d13330d125cc5c86a2af921a8a90d455f2224f96185298cc38bd2c5b898c3450931285125cc76661725bc767618637cce2ebf))))
(br 97
(br 125
(k 6 10 0x93a2ea7127828a78ea4c272ad2984dad43254e1cd4b454e65e0956096d6f1f12f449234bc4152f44b054ebd23e136678b93991893dae3a0a7a29cc26e928e96e5ea1)
(k 7 11 0x5ad4f431832f1425f89f29c82a2e3fa59ac7a83d513051eac9569075f8bf12fada24a541d428b050c350f94844a9c86ab4649165e8a72c8bd37a860a15ec92b6a18e9ec112bd5a8f50febd1265ea447a97ac182886ca51d22e8d50a6c5788fa7d5a20d4217a894a54e25441d3ea114229e874b3588d12af52f457a84f63d498a52a0a9245539ad915414f5a5a85162f4608f24885b96d1b1f12f67a853723))
(br 73
(k 6 8 0x2765b112b922a16d338e91d5caf44cc64a4eb5cee3abf21a8284592f338e94747c8fc762ab712b8a8449425cd163acf)
(k 7 11 0x45517025ca5224858eade773314e162cf2de7633d43230112bd8e85b57e3eb79982e549122504f3392dadc5b97220ab79ca1418dae639494bd9ea108f1ee2a58c8a85bcce3b690f65bd65125054d5caf6469b25e26e466384dac53b22a8e89ca931591a859e0c95163a4749542cec488913248a0b69b2c85b272ad409394ac7d6e83))))
(br 135
(br 101
(br 87
(k 5 8 0xa2ad47f1863d88bb0d0213f233fa843d9234f96eb90c620e812dc1ed425193f233e88f28d6ab1)
(br 78
(k 7 11 0x27c9320449ac44badc4a479588298b6399e56e24c82a7cb730ccc5b8932de0a26252966930f61e4e6b78587b27cb716ed791c949c9712f632fb08f3185290289166794f8b316c97216999cd6f172468b8599482e97e5296e590fe4faf48ba051223d42c3)
(br 60
(k 7 10 0x93a2e7cd0d2b1061b5270b13e27cb72316e3e52649cc31867f4fccc998c395893266b7142c38293330e521869f2cc225669713e4bcce2e252a526694a4c2ce2e99a5e162846ba0c8f27c9706f4b94d4f9fe477512e8588f6187ca945988a40a5d6e4945a5624cd73053e52763)
(k 7 10 0x4ec4badcc31125cc8c2252631d464b94b0b09da4cb74b89330d464ed4af9098a262e126c39585892228ca544cc452cad2985861a9b311727ccf541187292568b89728d6a1fd873991830e56f90f949cec5aa826183fa264b230917c93d2d73112651c951252c2ec667))))
(br 125
(k 7 11 0xbd06d9d844c957ab308f29d7ac30c395945534b9326621872b166535871f9c818651a2473187398fd36322844488943c7c4e8b760af64b0b10a2ce764fc28c9316689a699c9e8b7a6a745992751b057a4e421c935988f28d86224c1263635bd363ef9)
(br 97
(br 133
(k 7 11 0x2869aa51ea29d7a20d426712a7a92624d42791232cd575087315a3e494a254e5b28e3e14e892ccb58f2f97a88929a8c9559ca52a15ea745087f5985099c23e50ce531b5a525b5385ea54a151b042fc79a683c8b741a55821cc59a3459a4d92102529cc8321d42af)
(k 7 13 0xaf1f2f50a7a18893e4af06f53b0546284aaa52a70fe53d0c4a54ea3919293e429d82bd192609f2f50ad2349d2855e19cc729d7a534bd29deb233dd2c23d423d51f24cf247c5e8a7509ed3a2843057a27cbd0f65950a9c93338ad192a724625a858e47c53b040949f4f68fa74935683b4788d1072c8da8f53b243da4648c52e5248cb27b53a855f2b))
(br 133
(br 89
(k 6 9 0xe6284c19cc64a2ca4649ea47c9fcc464ca5135d0ab9bc9ca1e7e10f1f2f493ba91957ad4398f5378852f4f5368812955f1713a60851b04da13a539ec94a4d5f25)
(k 7 11 0x579ec2145ac8525a182da54b13e853a14b1988a78fadc1f53a19d4e1f23d9f464962a757b5c9f95e4c450913455a86d2be4a262bd0a63dbd666c711f2c97a5c84492c30abd2a4a45e9eb3122e2bd4f4d26250c957e2fca114244c9457a9d8ea3))
(k 6 11 0x9f02f4f5338f26fa0844af43e67aa0bd62e2b4f592857c5c448c14f96ea79d96c9e9ea4ecf50c93d54eafa08bd0fe53bd453abe4a7b)))))
(br 147
(br 101
(br 87
(k 6 10 0x8d5cc143fd463cd4ab52767f9e661959505192ccb62cc7b20e813fc6196aa5a5a845aa2e79a5c1ad86bf12e4683fa34999e53e11eb5589594a53952456a325b23c4e60a94b0d4323)
(br 69
(br 145
(k 6 9 0xad2945f91e2b45696aff3f98c56879a054223d4a11947a85625714a1667f5093a7b0a1569392ba90a856220a5b2329cbd48b881829e7215ca7c9ca5223c9f2669ca860ac3)
(br 125
(k 6 8 0x9a3cc1449cec16675415272f0c71715a518a1c552621d630af3b59bfc294d62ccae0934cd4b698e9412245696252d647f926b916a1e56252d262af3)
(k 7 10 0xb34749983cd25e71525c7f8898b890c1c2e9fe52c55e74b0a524d6a45d1d24c94a2f3308759ced42276934bc648aa0e454b315a4f9626d22b332d89f2c43d8ba40ccc2053e7fc1e9616679a042d65e2e4b579a4d2f0513b498a16187b0892e9029f08910ea12e902c3252224b982a4e66bf)))
(br 78
(k 6 9 0xb3166790b356a0ea125c5092f1912e1ecbd998978b8a11123c9fd872313e43a4a28e2e204891fd86bf0ff4097a45d053c8590a125ed2bd8c83dc8cff22e819c92f48c18d4751c5c50c7692fb)
(k 7 11 0x14a8723c930918637dacc9323d427f0ff5a9865f9f691a8c49852bec9cad5e6970977988ba5c4b8b351ad6461e6a125c45d0ea37d82d4fb79a46a10a4c55fe17ac391a8c49a463ec5c912b579a5ec667296455070b627e96b3828a15f82b5e715142b37d83e9869f91852942b317e93638f324d2325e9191579bec59c5d2e79))))
(br 125
(br 97
(k 6 8 0x53d2479c7c529495085994b1f11e438d6a13c847a8447af53ac71422f4a13388cc7450d253a47cbd28582a3)
(br 89
(k 7 13 0x15ca2a9c7f94e971fe3d9fc4b8875391d3f8a31463da7445cc6439e63d9fc1be2e43a9e92850970634b8b68f13a60a8dfe16c56834d65122b2892da5c0768744a8de71f117338f6455e65143dce55a495458c9590f3415163a23a86cbcf3a4a847f85b9782da25e64645894e5519c286929d11a8cb0546bd0f23ccfe3ccce2767929297905a3a769d2d8979d50516a868ae369698ececa49498ebcd1693)
(k 7 11 0x45c4ed169304556a60d25e625e79ae526a327614e5aa14a19193b1fe1e44ea165e970829ecf99d9fe474b2c165e8b4991717aa4bfca497a4996c4bd17a4a7546bf0c622c50a82a4954a4a3a9d518bd9185262a8e94951a8451af5e6c7)))
(br 97
(br 149
(k 6 9 0xb52845286b509e41ad421ed929d0c924d5a5f8506971726f1d414b5a0ebf50a2c23d9222e79a0b4b06b82cdd422957eaf)
(br 69
(k 6 8 0x414c95688925e94d257e9317e1668d60891ab592af1053795b5f88bc5505a5886ca41ad1317a48b2c1494a7241eca1a51d45692cf919414148291d9b85720ecfb9dac8ad2de6a1)
(k 7 10 0xa32be6ea111751afc23ca35e8a157c8c8297a5097e284bf579e61424eaf4af919ec146c120a9d5e9420ce234bf4e88d60af43c919224c11e74951a84d615b1f112488892fd3abd29222666a12d827d66c92842948d11e9d649427b1054a523509ad5f4b)))
(br 121
(br 89
(k 7 11 0x5560a12f1da095d1427ad0646224c915a8386f7a915506e7051261131d41d4337b5a2c3d60a0a18ea2e8216ca115ec992832489b18d6972bc4151d4b8ff4f42049fa0ab55e5b10715dfea0a2d6b3b0d645d1a50822cae16d121a45b3fc5d9250444993258286795e50a2c4487f33e0a5b17a509ad6b4b)
(k 7 9 0x7b0a15c96a8b0f628e49c148bb2516af08b82860a2d420d6b90d6895aa8c2f4c151882a46b113748c4ae3b5d50ae5160d6970f25b28c12ba4c750750a2d6acf0b55086b5190512357b24f60793e55b053247aa0e1a6565749d4155a48d5ea11595253950ad516c7))
(k 7 13 0x7b0a37a95f1715e2f4f52bd4683845ccfa4a84af04291ab93252f53bd4478449eb75339174e95ebd2d857d04f74b14e45c3da9d5e5049cc5d071ecfe0d6af5a89ca3c509398ba74324b5b0abcb73b05aa3d079d88920aa122ea0bd4de4ec3c864d85399da522bcf582d74f62d48d4ecf52859e8b)))))
(br 138
(br 125
(br 99
(k 7 9 0x47c48d96911399188795a8433e46272a4c8dfe4e5334ade616252bcc529437fa9f2365a2c619fe48d96414f946448d33b4a32895e89cbcc28e66ff48d429d0b309b67c8c48e92ff2569c859a24bf4ae92f350848a0c91a6c7fa8d7b3f)
(k 7 11 0x1172c618dfe274c161c7c8f9f247ccb8b9fe79a5c24df22f441b3e462cdfe534cf2925ec8ca69671f798ff139564b2d259f231aef324d1608943bccff081378d71665fd254225cbf17ea75ec8d473f0a37f82052ea179844bcc4ea8d7a3fc28d625abcc79af5ae22c51c7c2258230546bd5b8919e69712e7917a9d1262de4621c5ca5cd779a2d9733))
(br 101
(br 145
(k 7 10 0x30c33c5cd706fb18459bd6a2f69e8ba5c564c25191a16ad70f317588ac9af4153ca0a72a6c5d7230c5a95c9724aa08b95ab5c5aadec6af0a12d6720897ca2e8211657d047997b250633f8af4fa5b1c3f92e1364fb5c973c89f1ae7f25cc74e87f11a97136a7b1cb3a1ab745d161642ba2e6393e3cd172ca841ecb246ae55f33)
(br 130
(k 7 11 0x17297a598f2f0b751d5e2c58f2b1462f4b92dd2e2dc2e86137926a10de51ac445c4bbccde498f95bae51612e63a4cb1046a5d6e894e8468f64393f47172b75789f16249a1c7c8b6b705927e0e7f16eaf15e5c88b5ba5cf333)
(k 6 11 0x3cd1e66f33fc5c889508f32f172448973cc5c9782e5172f799fe0f9a2a72a4ae28b1fe52abe2eb50c779a3e52ca5abe2e2ae52c5caf116791723cafe67411f210e25c9d5ecbe6719)))
(br 121
(br 145
(k 6 9 0x5aa2ea325ccf1462252e1338ba8c9750afc2f4b50a12f537334b89b0f64cd36a151b5c5192b29e53e928b50b1c9e95a959254ccf615c58942c74585725d172c63e47999b5d36af)
(k 7 13 0x5eb5e7e57a6c97a664995e8b27e3c895a5ec735c21daea32e495a5ecf4593f5e82dc5c1e5425cccca3cad5f4b25e2e4509e666256f91e4b917227512bd13344861cac3094733ac97245e92a1a5afc286622f44fd7a49a6c9c9268b978578b59fa6e3e2bc0d3494e542c795857c1c2f5122bd72bf045d253950b1e6705))
(br 97
(k 7 13 0x2fcc123a82a845a91947449c1542c704da3d7a508a11432b22e608a745d434b5785ea2495936232524d2cf45a858f231fe82aae63882a5689304ad20a638c151a6e3e1122257e9d11ac15e95e26c3d8a72fc7b14e8b9ae9645d369d11245d362f632c110e838a352e2e3fc5720b0717f17aba2c90905a488c8d30548d3ac706b1ee6e2fe4641523349073c9238cabd4333)
(k 6 9 0x2d42e57a50a4aa319e8b22e495175188ba5c5062ea35085aa5c45d47635ed2c18c4db3d42c727e22f63ad92545e96af)))))
(br 101
(br 87
(k 7 13 0x41c7b29666690a599987295f81e661d666694c1e0a2665a9870b45c95a76ff8c88ba9f4b27261d8c27cca41cf73391a84233235084f8f7234b85ac2cff1424696b233fae422e32266a508399c1c4587b99a2f235091941c26ca32cc8d6ab1)
(k 7 11 0x1231ae43a8c2d562524a6c6542c70935c96a52a5c48d462849589b91ad58e67091284b91fc91ac6960b579cbc3cd4249cac2d5225095d1434f28d63236391722ebf22f19061c1d4241d6221c839bcb724d73050ca48c8c16e61c1c97828c32de476399a2c5b92e1fc9731d42146ad18e51ac60a294556670726663c8c4ce0e4b88130e46a15f849afc8baccc311641ac6329d))
(br 97
(br 87
(k 7 10 0x95a75552d448d2a246b346b043043fcd70720e7b9993914b294661652c79a535714ec10d2415594a66f07232a595894cac4191aa72967b91a845282575735a757e0c641d232ca742ce1691a354e2468b10d0c67d999ec459270b0c229523a1a3f2b5690b18207e6b83ccc7987329a1f9ae0f2b14b95a461848d999ed42c9)
(k 7 11 0x64a74c117e7a8c12fc8720b07252f518241d7f5750a2c11f56c14bf4889b2358233d234745388ca9d833350a8c29cad4896a2b49529449a2c8fa759214a7328c85a566716642ca4aaf2b52894cde0e4990742c52cac408de34c8c91c659e8b0a78390b598a391a7542c7))
(br 121
(br 87
(k 7 10 0x4cc2848d4dc5ca39fe91a5614269928a199c145ca4a1cd238bafc91a561427b142c7136d799841916a52cc4ee7e9989da59ee4a26e2ec913e20c9b589f20b3a5a46a32469b166935c842d26b307559a6d92b5)
(k 7 10 0x971928b07b50a8c4b8a151ac4266a151ae42e546294c94dad406950ac4b9458a1116b95ab3c6485ca856a45c5c9429fad52e2461a55a7aa8450ad546b31924fd422453a6085cad52e4cc4e9571fd83170935cad546bf142648ad13a64942bf99856c14256b12c92b2ccd2a125659895ac67fa855ac94588b067cad16a124d6ac7))
(br 133
(br 87
(k 7 9 0x12eb705aac56e8311912f555bccc3d828d544a69e7d2d56f2305cade0a20e322de4614e7b5fa8c23264d5cae20f4b232ff4384654264a9c64c94f6b313f5c8a711659ae6322d429d2eb10b52fdf22dd4355d2e59ae60a4ccaacfc92ceca1a67291667c8bf9fc159293)
(k 7 11 0x67842adc82942cf9fa0d231ae25d575b8abb5d433312e465ae0434a73345cfd7e931825383250a5154249ad67eb31234cd42324b547c55d3f83a85662669fafd1909b99c1526c71420a16789b5bc145c98227ecf4cd4319ab85b96626cad2ccdb050da27ea741c663ea3))
(k 5 8 0x4fcc72bc1eaa74b92945831bfc7b578a163d7450c7aa9e9717))))))))))))
(br 124
(br 144
(br 122
(k 7 11 0xf32cc82b0c57a360d320aa469895abcd379ae42e5a69182ca4488d711b1ade6bf4c83cd06c38f828cf356b1c41b0c6186b578af4db4e669d21e5f91943c4f49b3eafe2648c87c6d6624699a56832fd8613ec120a48c91d54eab920ec30c38992383cf422691a56c3359672969a9c13f51afe2604bae66705799052fd86226bf1861ad82a72268394eb92cda6cf)
(br 92
(br 103
(k 5 6 0x26689a6c8dacc12f338289322d6af31072452b9693326526d3)
(br 83
(k 6 9 0x2668b2bc8d91b57a6c09389a4655616af5fa8c93a1e2331f41e360eab520e42c2dc6e1e8d13d46b255eb3097a36879d92f4ed26d3)
(k 7 11 0xb58989b69abc7f84c9af6191b2c43c64abd6613d99cb45aabd96146bf146b3116648f328d7e5aabceb0b13f46cd35a90b17e87bcc8ab4cae34d1b25643e7af317e64c2c7985bc16168b0f38a95585ad55e2169710f5a90f46d2ecb2263ce2a11b4595e8721e79a5e16bf0f38ab4d32022eab0585a5cd720a5a92d1e7054bb2c8ab4e6693)))
(br 86
(br 158
(k 7 10 0xaf61a749323ea7264598af4ac55ec70b618b1a4d970f1ae7990b5983cec643e769365a5c1fc8b25685abd861fc97126af799962bc3f9165195557c2ccf4093b21679a4c43cfecb48afc6191349857b0d4e2667f1ae59a5c1e68149a2c4598655e768b87b79abe16c9)
(br 140
(k 6 8 0xc31ae8fa4ccf23e42d5e2770b47e9a42e5a7519614eaf32c93a689332d331525a2cc8fb0e9a1268fb0d3230d929d)
(k 7 11 0xb511f4eb24919930b196196995f92b47c40abccb5ac5423e9333d6a1871f64849b2d0b18665c7d33051021ec774c891948619dca3166518a361c7c45845bcc5a992c33b946af3a8619d42d5e6828bf35d32264a90af5f9c4eb0b10f46d1348ca52646c64a0b0b2168dc7c4ad8632616af5391317f1b27e5ac7c8d84cc6d7e1330b4bcb59f55)))
(br 140
(br 100
(k 5 8 0xb310585a4c1d6160758daccc38f93b34caf9ea9c6991f618a71866994d1a73d28abcfa9d)
(k 7 12 0x8fa9c59b3c3aa4c618d34ec24da6af1871f539ae106459a429d06af10b4b9069359996710d32cd4e32c4595ec31062be1eb3858b332cc38f859b4d9e9518e57824e26a308318f0f49c2d7e22a67afc21c9353abda61269b0af69a9c42e5a42d5ebf618c734caaa3f0f35d9699146598d326cbf2cc2ce1699b5c599871f4e93b0c341abc5196661c7d4e12a6bcb461c7d9ec1))
(k 7 11 0xc33cccb27657996d3186599a629d5e65c1c12b53abd7e648af69c4c3d8f330d264ed4e65c3c2be462ccc311729d1aaf8793f43c9594e7fabd7e1669743c5bccd930b196598c72dc264b549afccb2ce162fcb34e882adcbf10b47e0ac334c6988da4d7e991262ccc38fb254e05b24d92b71929193b8789369a9c256c387c7c24da6cf24624cb330e1e0c3969dc4ca4ccb5f88bc7d3b1872d64c2d2b31)))))
(br 96
(br 122
(k 6 9 0x30c4649b25a82a328f69ccc48d6621a9f21b3d6989dacc95b0c4f656d38788693b8ca1d1f8da9c5f8a764847d4ea309cc7d4ec325a25cf2b387c2c1464351953c9da6cf)
(br 92
(k 6 9 0x15ebf226cf11f5393312d48c6d9efb08abed9ef32160915bc7c4cabd4ea3117919f646d0f8587dc9d1b10b0f53acc11b9da1d4e29c9b7b89691746d2279a6c42a9d9ed3)
(br 134
(k 7 10 0x7d96635cfb34d365fc54414c961826d7a186769f69bdc919ee8d8d72fd461932746c9da370f59893b250f6193b21ebd7d827c8742d2423d2f46d0e0c27ba7a854fceda6a71ae89a3620d86152972fde646df6254a70859a9029f6992d1a4464d34aaf546cf)
(br 140
(k 7 11 0xa315e518af87acc3ecbf2ce3669893d1cd7518c309f13ebd4ab4cd79984fb4c5ea3ec322e618fab387a74a68a39e857b252b3ee8a27cc98d8c334c598fb61af44ad862ce16af0855989f215a73b10b519663ed871f878599865b0fabd0faaf8aa9c30cfb17ad3a38c334e5630c2f52ad34f8fb28daecf)
(k 6 9 0x3ed9f1717e699f630cd383a2f2718669bdc4ed4e2cc7b93b53b4c7bb0cb617ac33dca73d8a322eb30fe1e4b6c38589cc2df70f)))))
(br 152
(br 123
(k 7 12 0xbf05b9af339685f8c79dc3c2de53051055b97f2d49c2c24c43cec49a6d121dc935f83250e37a9c48a6c935cb4c69849aa4429262d916b76488fb254e1dc935f88ba0f3320b2316b134d82d5362957f2d85b0c24d222e45fa456e43cc310b4c9868bafd4a0254c2835b8c71bd26225870f06f5c9130534d521227d21e47926b92164ae2e2dc3fb0c9387a256acb)
(br 141
(br 103
(k 7 11 0xb74492a5ca329726648844952b363bec518a9245363cc1dc971bd3653a457227d66d30d33cc9313e79af68a14eb90f344a74992d85e92699518d30a38b9f6bd24caacb522bf0915f8a9598b334c48a4d7208fbed4f3909369cad12b5)
(br 133
(k 7 10 0x11a5aa244b96a9111f3d54e2d5270f2a67ab24648c90ea49a456a23287a4d4ec721e0ea2f512a7c3c49a452e1d4892456acb146469e629e1e22449c3d6a276a764acc59887132c74985aaf4cb06f8b86f4ca8c31e1e4a6aa9348853bd4936482f46f51c5c5554649a65e6bf)
(k 7 9 0x26cc70c94dadc5e8fb4998e21c9f3d49369a9c699262fcd395831d26bf798bf2cc69966a71665b8b3132bf79a4e1f2907d96a9365864a1e9327c449f6f35984db244a94e659670f14d2f52625664d353a18e18c49c4cce43d474d44bed6f1f)))
(br 135
(br 133
(br 78
(k 5 7 0x126b716e16cbd106f553b0c5e8b6518c34187d1c526bf0fb30d123d552b3)
(br 150
(k 6 8 0xc31eab32fc3cdf625586254b999871254b94ca4c126cb548952e546254c920d667516e59861aa4b72cc9a09351afcb730e7e2653b17e61bcd4a89)
(k 7 10 0x14acb16a5494a9317244a8c2dd4e5f8a7618a749830d136b41844a8c26aa4a56584c8992454ef50a329d7e5b966951e6658b5498a7618f532d4616a4d4a4a559a26ea6706f5187aa9c0ce8553a4d6e28c51886639e6935f85eafc398f5378f533a9d873f)))
(k 7 11 0x28c17ab715f33bcdf6b30b1cb5f6c316e1e6fb2d4ce2dd2316ec33ce5acb25614733accb77d94d2649dad45a9f66728e79cb596264c34fc0daf35f97261b4e52930f32665fb4cb323e7ab0cb630c3d52d61cccf62dc5b88959c7df69d12327424d125cac61ed3b3b5987accc6492933cad8624cc3139a3a768f99c51cb75e8c38fa75f624c9ebd4fb05c99d2621c9342ceda6a7))
(k 7 11 0x41d1945c256518b333d1e2ecf1052fe26699e62fcd335c59a0af30d35e987334e849afc2748b91acc5f992c3099c16b64650545e56d308ba3a1aa489d19d7afb538fb1f6b30a359bcc28df6c38f9052d4bf296b316a4ad7ec320af314b4f913489e62d71910b1795b4d9f27))))
(br 160
(br 123
(k 7 11 0xbf6587d698d38a847b4c24d5257986286895bb2e1e21e64b0c27d7a47b4e273d11714e4d9276722687a3da635ca39af150bf5ba8f1716e23f3b49c3d96b905f8a5c7d93136188308dd8d6a5fa441865bd0e7a133435fc3c43e76d7658c314e9c89f4e65b3b45c9c84daf53e64cbda70d)
(br 138
(br 92
(br 101
(k 6 10 0xd728d0f246519233ce1e6709f2c6b735e668b0b7b1c6c878a979b4c87a5e0b369d1d0f0c7630ded7918d37f9fc8793343c94c6d221f7331e70f46c79b4cc293)
(k 7 11 0x12e87a36b316635cb77d9a635c87a3679ace3e5b0915b8bf5184bafde65990f3cda6bd0bf26e2648d1b5987b43da679abc5a9ae4fd275fa1e2fe3612259a669fd1d0f1fe5bb5df63ed0f699273ec8dad457c3c8dafc21e668da5e4f64ed335de693))
(br 86
(br 73
(k 6 10 0x46c8b658cb2fde61fe35de6971fc8b7ddbc79a2646d134fdf6a90f346d6a46d7e17f3f22d1b7da0432c5fc6cfb1ae5fbcede91)
(k 7 10 0xb317e599aef3286c31ae9ebec50d865253d7993d7d9fc2ccc37d936226b33cc1fcf2c31865bbec5996f1b2dc7c23d862fde60bf4cbcce22a54eaf0d710e99bed2e266fb458d70c73d4891f18e31dfe43c5bccec6fb13e4592e5189f99b5ca21bc7b18c99a1c48cff3d879439c4fecb))
(br 140
(k 6 10 0x619a657a9c2cd264cd962bcbd1967d9a632e1e3edae9338aa4599862dc8da1eb321e4f9ae614983c8cec321e6b8f243ccefb46c4fb4d7a31cd32668da7cb596e4cd870f08b99b5d9689)
(br 134
(k 7 11 0x26444cf33ed1b4986bd8d96910f3498a71363ecf346d7e930fecb4884d9671f25221eb379a4c7fac6cb549942cde62ccb195ecb87893152cb18ebd7d854bcda67112e8d8bf0eab31a66195979ad46191b59c7cb61665fbcc99bec4f8bf79c6c978b579b4d2611387acc63a1ec31ae63966f321e4b58efb13631de659c6c25de64fb4d7a89)
(k 6 9 0xfefb17e1d5665b226798d70f396c3d337d8bf69a4c2ccc33ee4e35e6644cc33cc5996efb8789f21eb369af4518f32467dd8e661669f3cda62a4a512341acc999e75906761a4679d8e1ecb)))))
(br 83
(k 7 10 0x17e69ca51723e34deb051f6948fb8f8b330c9db4cfb9e87dd8529a2c6448d7e5b95e15f3b5988c9eb331ea3255e8fcad862331f23e677d8892e48509ececf547cacfb69c3ca495534cfb8c87d9931308926e76d38689b28c27d0d448c98cace3e4650f122bf2cc8c8935cb4e531b)
(br 143
(k 7 10 0x12b3ec2de561cca32b4baaccb77d93b27a4ce32790f335d5b2d65c3c4a55a4d44adff2d5c85997256a5c3a8c2b512e5b98ec986865966618cc6c5187f9e6fb599190fe51bed862469daccc3047946c32de32fb2762669d987193c93d96b2e1e25c9b28c4db1c7fa32cb21ea4a3221e79a5cc913b3cd0eb586ace3689)
(k 6 9 0x4348297f130f32457f1b15a1f4d75ca1a4ecf332c9d9e689276799970d2ae9d97565c644eda637857afccb79ae4c30f)))))
(br 72
(br 184
(br 138
(k 6 9 0x17e931867daf45fa1e4cdf6cb1867d8c32dcb6414d73ed264b46b8fe49cdcfb65ab4568c323679afcb72d879a36bf0b78da6d7a2168dcdc79c3c8dbed260f78bcb53746c87ccd970d)
(br 148
(k 7 10 0x1ae5bc2c5bc5c27b0b44c659870d7b867a1649d5636bf1e68990d85c145f96e2f493618c32259630c9d8b77bb2e1a0d7859e69313349b2d730f12d32e2e8790f45d2a46dea14e37b3c6794f4721e935c879a4e1ad3)
(k 7 10 0x3d430dee29da66589eb4ca49394eda6f79383dd0b44ce6370d15a4351713b86a2ed322e86b0dee172d30fb5cc6d9e4fc4987524e3656d542dcc314635d6e892e61f3d3d416ac72dca18999ba2ebf8dc36172d)))
(br 122
(k 4 6 0x4b6170f0d353a3e858bf34e531b)
(br 134
(k 7 9 0x524658b729cc98dc7c6497f0b061a4ca787ca4859e665856b2e1e1e6c7136c32b2a4b2d6a2a72d197390bd9fd6424d37497d92d2875911779a37495fc542fcd72dc99a4e1645ca4ad5962673b4bc29cb1a6e9317699295646594e4d95a32513390b5416c664d2586f7)
(k 7 10 0x2369690544c5fc6c8d8f30f78fb0cb644cf346d264cc7fcdd2365c5692ad23646c8b9a6f710f65c7c46eab0b9690b32d1b12665c3c899e687b4e5224ccb0bf8d9e614f1b2f48da4df648cbf2d4fb65d262ab9))))
(br 64
(k 7 13 0x829f71f10d69a0acf0af30d2a44d5a828c9414d386bdc3cca5acd6a0f7a5ab5862dc51ae463946ad7d82d55ac342c5a895ad55b050f35cb4c51859947473ccd72b64e2e4ad35c45ade662fc79ae5a6fb498b517e6996ab91162467f6190b3cc8b82844cf30b3233fa2d2b5aab55f15)
(k 7 11 0x34cfb053b1df66189da9d0d69ccc5983fbed871f2324650d69b3c48d7e64a0a324d386bdc0dab925e95a46ad6595e31d0b17ef329ecb12b3cd72d34c82bc8b82c4c57857cae0b0b07b57c8c918af95b4d4e3cccb2161e48b2bd971917a3cd5e51c5cbcd96d39985997f2716f3334c599335b98f1f067cacf3698a92758ebd056a2d8e698a90f2ad99b2df715)))))))
(br 122
(br 100
(br 123
(k 7 9 0x9128458942142bf9fca44a57e5b89dc3d4f310b14fc5ba2e5303172285295683053182cec1825b22e1b2f20b2353b4c91a162254242d82112a14368245d2314b4fd4f0b9889929c42d4e42c85a9d533126219e461ae0e2d73348d133da8652c3)
(br 133
(k 7 10 0x60adcb30a748942c70d7244a149844a84c1618c3494a112e53b05670f0ea166895090f1668910f599d58218e54d1563190935396e18eb318e935089b24c63acd6230c5bc8c6b98e58ace072916253849a9d7e24453a4d6e0e6a714e6d5989316658a2c4ed5549a9d8e1625f96e4ed4e9306753b0c3d91b5389724ca736ace1f31)
(br 88
(k 6 9 0x237314a58ef30c73d867282792d8ff15cf314e63c4d1624af30b629cf61f5e7314661e0a787cf51918f298dacc16660c7c5bc8e1a51d338c8918de9b13624516b731c4fed224c9ba087f45ace5303)
(k 7 11 0x93c341428b59c4d1b0b3868b7488c32243f98eb350c0c206b74d84bab5a6619294e4c121f3124e1e69b8193b87d05662b46198e69a2469a5c30d1b5090f40e82b321f3149c7c4585b22c7b9189d89194c350727298a5305698a085b99cc11ee632313d60a6248cf64f460c7e56c323e4d4a0a629cc7e76d3878c1043b4d821a6c18fc6469cc43698e698a189ca636a7))))
(br 96
(br 140
(k 7 13 0x93a1eb340c6b905698a343d8628c25f0543d0e48c98a1a47c153ed31a651a1ec3539633307fc6d4606f44c0c3fe36a745d663fc999324e890c150f53a7da634c95c0d0f61c7c6192344c14f214ec143abfda630c4c8a120e4236a668b1aea381b3c6b8b716f2b1164cd36d78186f0de3d9e414e835ba8c378794384c99cb741b0e1f0b)
(br 144
(k 7 11 0x28c4dadcb334c28546c31862a49b285a622ea35fccc43c5bc4d4648d6608399c150f619070c31529f99c144f8ea0fa999ec8da6a7082bcdae43d0559ac451882a8c5089b284b982a2c226a35f942997983cd46a16180b2cbd35b5d5516bf818992549b13a61932a124686a2682a9c0df332653620a7553ae5a6cf)
(br 152
(k 7 9 0x2ccf325b0b1ee678cf83a16a11e685afc6b9664fd331334da72c37bc143cc5397f0b5191751c9ea36a724a8d9e71f1174ba7f0b598b3284a71ee7b4ac29d0650c2d870f19e7b9233ce0e0f69d3dc318631bd32a70bf4ebce1e13254a9c4c91253c7ccf13226c8f54bde0ad3)
(k 7 10 0x30e1a30c9d3dc7bb3e2633cc348d2d85a8428d9e1af2319e6bc94c37bc1414f0b5192529c92c2d663dca7123539ee7b4ac4189d22542284f30b61c3c27c86bcc87b0c35a36ff8f90d4154e24f0d14f056790f4349581329b92a3e4686c15eed3))))
(br 140
(br 88
(k 7 11 0xcf14128e46b3266cb09f35d663fd0b4bc6ca387985a7e32c5b9aea331d1235ca0adc6bccca3918d747d0b18f4759841a74569336ba8c27cb651a2d9f030d731c44aa4bd28c35c4ccc506cb0a749506b385c3c81841c8d96284338614ea0c2dd068b598b38f848d06cb9981369d41a8c81a2d9f21)
(br 80
(br 103
(k 6 9 0x2cc5189588399b0c51c4d3b211299986194e9d28e26061a0d3b217fb4c6b8bd4ccc32d895b0d8e0f6931253dacc568cec34e84d5213396d161293da16ad35d4703)
(k 7 12 0x619ec61a248b9039181ee430548d869d13b46c93598d32468bacc59a46c34e8d30a381a1e3790f1ff1b53a2eb321ec344c7c2ccd3938938d89193f48d869d1ae30cc7448ad19cd731d669381ca418e51acd3a2ccd7146c7448c716663ab44d837b1d66d78d82fcf69327e49accb58b330eb230c539873fb8a745982b99ca361a261f0b))
(k 6 11 0x1331970b24682a3e9497135c5b933638b7518b724c6f6596613a33a0d870f85cc4828c39189fc15234e8d330c61a2eb38fc844ccea1670316624da71f10f599a6a7a08d30a759c7c1327569b3e42b9)))
(br 144
(br 88
(k 7 10 0x132d73cc50652b322e7996626465bcd070f0c70ff45a0ecf79859bce1e4a45c88b5051729e52b31362654641d0345b3e46a11478b94e4a5474584a4de45acc4a4de20d16cf81897284948af20c974cb5c45acc928832844bae516cf7988b4a441d3f3313a4595e48e5215f0799a0d9705)
(br 92
(k 7 10 0x20a99698f31a634de70594a5c45acc3fd231363da0f135f815e8d3a93f232370f5990d2cd072524be0a9311b2369a9c5989fa0a971428685092f3382a2de62642ce464a54227d7e8b8189721a2b49183a6c2061a8396641d428b1425f846a6ca183a26992d686891a66959338fa460a1428b83a9da6cf)
(k 7 11 0x4b50f34c698d330e7f051424fcb3828af30da72920a659a6246cb4ca2e1232cc1489a0683a46a120ed3618d325c79a0a8b986b38f820e831ede6c72462bcc725e0acb01be533783a462841ed428d82b0c41d86414ff0d63dc8d5ed399a7413f99b0e0a11a1be52b3106508a343caf46b0e4641c83ca44ad0761c1461c8da6a7)))
(br 92
(k 7 11 0x69a06951a70d16e40cf35f92b126ad3cda66114e40e0a4b9236590b3cd0367841d96f746c4999f03236f35f826e46f713386a4c0de9b8381be669b89b3c8989348e1a8399ea769a44599e632c24d1703196f782ac4126b333e2624d0334e5624c4994ed320641da6cf48869a4c99b3de6a1)
(k 6 9 0xa331c49b5cf31af030b335e3620ef740c3ce3650606b32661fd3328e06d750c8c599e6658b748c6ba4c3793383b2dee24c1129b37adc2d34735cdeb308b3796ecf0b0d2d4992c8e0705))))))
(br 130
(br 140
(br 138
(br 80
(br 107
(k 5 8 0x5a94e65c8c524a49ed4645c4c95a42458cf5a893a0c0c4195f0b10e4592324d461fea742d8efb)
(br 86
(k 7 11 0x117072733316648d33658a322d864ccc34e845b2cc75893328d26147332d463b0d9f4909f6584590e5d6193a2067d893a7e5d61a1d9e4e465d046949aa428d27618b35893349c85cfd2626661cfd9f21)
(br 79
(k 5 9 0x15741c33c93abc9d1657b0c247334595ecb1165784595ecb4392b035bfc93abcdccf03)
(k 7 11 0x10317e26687678a49ed4e8b10e30d16c70992be1616156d8ec314663bee46292aba8caf0fac78989b31ccb206cf0fb2d59e63a4c19f5781a4e5795748c9363b0e566709fa9c53d1d4628cfb8186714781a1c49a5d96618671759ca8c971233fd6261a2d9e484a957857c0c49b2ca6bec26c8b8999632df7390fb67847b3d236193f49cad8e83))))
(br 96
(k 5 10 0xfb256418894fb4c26e95d344f8835bd055253541909af031322cd52af14e3ecd72ccc334d12bd)
(br 88
(br 101
(k 6 12 0x1f648d2b45a665e9e416e8b31cd32bd061a73123e562bdae710a0b5c9f3c8ce5186711e9f1f636add160db473fc9f69a24998a37d99499893a2d666b9f6ad)
(k 7 11 0x146fb1235392e4fb4c7d9663eca36b90b6384b94f1f69a4c5998e2c67d51859a0c9f1464f9f5a6bd1ae126d7858ff47c27d367d69abc3399e4dc7dd1d6613aad638b5d1d214dd1f227330792dad4fb5b83cd2423cb73c946b53ec4d92651d05af03))
(k 7 10 0x47cbd16e9491ecb166618932f5a6818672dc47a7d97410932624be8385418cf29c49b2e5671166272b35391f98859996579d4618cb5b8af31d26831969fa099430cb78185bbed961f71f5391f3ec7da267149881acd1f09b8fcfe42ad16a9b88b3ecb5958d75e88195e27c99add962b4659f66149aa44f9aebda0869af6620b335d5f0b32cab85bcaed7030ad6793325f2b49b4e42b9))))
(br 129
(br 103
(k 7 10 0x8b90ae42758e2667915a2cdae9d3d8fb1454fe52c33383da1620e669d1066ba9685cfd46121598895ad1c51ca443ccd16a106ba8e7e51c22d435599b04699253ed664fd335191d4aca696ba2d1d16b1)
(br 133
(k 6 8 0x1232ccea3253b211661bcb31ae7b4e912a124a2ce8a166658b55b9e53fa6ac43390e4954d1524493b595b890a2daec1)
(k 7 11 0x63c8cac97e5bb0461a46608a918659946a149ca43ed66186a12cc7d986c14e82574d1865bcfd53410a3618a31f66759a846196e6bb05131f09fc8c7dcac7dc9e9a1674d90869cfd2316b458fab3a281ae6d9fa4c1b4a308b36a4e7eb748e5248d3f11d5b9ff414849f8a59bd664fd235ad163e1163d9064da4660ade66b1)))
(br 144
(br 133
(k 7 10 0x5545989332e66970838f8cf306aea3049935426493224c8b588c9277250cbaaccd3ac71662ce8e9189330d23958932ce76143590c919258a0e0e0f70791d5666af2768f8cf5093b47cea20c59ab4c1186c929e556662b4c920cab99d86a14e8cf2bc41a3ea318e932cd633f)
(br 153
(k 7 11 0x41d5e60a9c5698222d42cf11f569821ed2764891ab431cba8324ec950a745493248c9741cc13a99e07553aa43aae5262b456b24c14e897c7c91abc9da4d62d30832aaad097498f6a14e898dac1bd166988334e0e27c4595e8391d5562cb)
(k 6 9 0x8395849d1657d5646cb09f13e7b9d90748d5e1552ca7caa8b287659312632b49b4c524c750a464ac9369b3c2bd8615eb11869d658b11fe52d9e61a0c67963978a79da4da71f)))
(k 7 11 0x15e7da8c3ed7a1b447b1e76b30fb498fb59a46cb093568c14c4fb538bd59898a4caf16936a1c2ca6259a7d96d30c3579a628cc334d8232c64a845eb053a15a27c934ed4ed31234f926cb58ccc499660c943cec2c6769369891ac42b6669365824d42ad2aec961ca4116aba5299b0d42182c318258b4d7acf12b6193b1864f8a92c5272b6987f926b31fed3146c37d89f112ff30c2852e2c4b569a4d971f))))
(br 144
(br 92
(br 103
(k 6 8 0x48c4c65a50ccc85acc1829b4b96a55c9fd2483860a85373345bcc5a8a4d3c7716a0ce9f50caca18ce4fafd170308b5988b9dd1f4b91f5383dccc5a86b47d4f2b49895a2e7724c53c7d36d3)
(br 133
(k 7 9 0x26c9316ea316249a5c4b9668b85fcc6672d14626c4ba4c96a8d7e20eb520ea759cfc28cd74c8b353b042fc49ade7e12e9340cd74c90d554b5a1a1ed03aaafe662dc79ace0e8b09fd641ed2f39a78ad166c935ca3893a79ae99166a7b0899a462fe7e7b13350d4d4fd269722e53aceaaaf)
(br 88
(k 7 10 0x1231461ed5ef30fa9f8a112ef340d16b30ce28d3337907107999bd16454a7a2e99c8c949e699c1d5ecb091a8c8ba6c99a4cbe28c9b132af3d848cfecb2be0e28c8ba6d66133290ad4ad2657ccc569e695c7d2ed3)
(k 7 10 0x117492bc4596b57c0ca5a0626e3ed309f9786f27cd729f619188727c4fa3469a65fecb1a6264d309acb4b9660f337932d31ae1370d69cfc81ace5211695a66cb2564dc0c4be56d30af338bf34d0e16b612fc578991f5a72b4b9aef38aa4c41e524551f1bc9da1c47e768aa4da6a7))))
(br 80
(br 88
(k 7 11 0x12e45b3c25d8e932522b58ea31498a8c79194922d9f031364b891a6d4651cc948d5e256af0d685a8c4ba4c3fe0e3fc4b21c3baaa6995a2d8e2d44acd294a928b67bcc81a164a4c93e94e3ccc92b448e530745acc8198e4595e267173fc31c8d461fe31e1691a8c9d24e8b22a91abe7241c4ae62918ad8aa0e8b15591abd3222a83a468b2be52cb)
(br 103
(k 7 11 0xa71e681a2cc34e43cc86c0d1661ca43cd3a40c4cd0720eb2d2516f3b582e9668b30440d6621c6f2b4676188b2cc9b10726cdec379a76aa2cc2b4de3d8ee4accec307b5688b958974dbce7e10759a2c568c10ce3da76aa86b0e52a9)
(br 78
(k 7 10 0x859e63ce52bf1e63daccc31257987b0f383a3566116929ec4b98e93658838f75518e29cc79592521699d560e8d03dcad07aa883cce4a1ed5b2761aa4498c181856b1c92abcbf79842e0e4ccf75511641c5395f333dc9d86c9)
(k 7 8 0x46d25030c72be92f3083a2d1acb0bf4c93f5487b1bc5f9859248cc917e5998e6f94c2c32d2e325661342cd8f3f858a4cfe5210b6384da56c761cfe2a930c749853cf683ca42bcca3260f0b5993306763cac339470b10e1ec9599d1a21c7b64abc94a668592795b0586a7))))
(br 86
(br 100
(k 6 9 0x116f340c4d92659b4c24de621a9369849b4e9e184a724d872904ec0cb229c9d18e69ac693330d34b89326d671f2b24fc45d3eca9289340c3b88348d3f30abeaa18e9915e8b116c348cb325ec30b)
(br 84
(k 7 12 0x32cafa19669fc548a93a30c49bcc799864b9fc7c799864e92653ca42d5e61433d9366f618b55991f2cda6cf2168f8d36788593669b3c858d367acd3b2514e116578619fd66162164dcfc4db4d9e4b48b2bc33d26d394c344fc8b1164babcea2173f25c85a52b34984cd1f61926d35392330c30cd332e4f3342d1f2cd3a4fc4987b8192e9d12b49b4d9f55)
(k 7 13 0x19681d249912625de625c4ba4d673f1320993d937032c30b378692652e9d0f36396610348d326f65a2c584d232cb2117519264b849ced4e691175193e1dc67a46999bd174d93351c774586f48ccf539669211653c8c939489f29c29c93368f627f47929f41ec97499230ff0765d544bc7d32d3)))
(br 134
(k 7 12 0x2cc4cc2c22caf8598623e9169a9c0de9319e8b32894a4d964a4186776395e7527e94a4c61838b0da6cf4d826d8647c9385cfc42ce2af0ca33c9338b4d4ea909759946678b330cd31324d4a54ec115e48c49ceda60ca4fceef36b9070326c31f40d8225da66559899c1c4cd4783abc438ee83b4d960f38fa06c120665a2c799074fe1691abc919079993b3ce3e67b4d36b1)
(k 7 10 0x3b88f9dd36d32cc9586f1dd464f891a8c5568e3bb4d36cb09d65877126a70fe3bb2da69916631cb72fcb3858c32cb0b23ed3538c329d3a13645acc4989b8fb4d62c914e34c33d3620d669d54857c2c59a9c3da0e9d64869a9c49acc859e635e0651da628ed35aa6c4ad07699364fdae0ee3ccd34dcc41e6599993307658d320ecb47d0b116c9599f56325)))))
(br 100
(br 152
(k 7 10 0x49966698f334c49942c3948c3186a11a69399a3f2709d5f87b4a51f598509272947d8623e49a9da6142b314ec316e539ae2047110289b48bf3b85ba05729385c3c5c98e4a57e6b8c711f49adc5093f49afdf622e9da3e2572f4ed26a76989347c216935393abf182838a72fcf622c7b91a16514c77da8586f7)
(br 148
(k 7 11 0x935b8c334d4f0d16e126a769ae42b64367e93858c77982b516b735c92a1a496466ba6e0622c92c3c16e9b45c0d662e49b116b306d22526a769ac424426d6e5991f53a261ac109385849afd2308b5fb06062bc27e9387afc91a0ec77990f24e4961e7d22c1ed0787a9d66127551170d1830f0f61dc60a1d1249c0c3d87b91a0e60bdd86a1)
(k 6 9 0xd31ec459f62ce4a2ce1b270894884e912c3508c717244b4d6210d4493aa160ccc59c2c7d9a648d5a2dc56b4c48d42c3a4863bec28512c30971ed6260b4e1af7)))
(br 96
(br 152
(br 80
(k 7 10 0xf6fb28c8abcc49de651b5c41e66899ee3dd337d84d92e136a945ccde61e73351b3c4193e1bcfe519079386f42ca787acc678f35187993f330f399a8e4e5ad1f0f69d42c3da5685a9e1e27242e1f5948deec3)
(k 7 13 0x10f0995399e7b8a9948d734c851a6bd58c3429da66196e2cc21d4ed30b77d9a6f79d82fc7da2eb3409531542c45d4654b3e5a18630dee2ccc3878d32cc87ade8a6d1466992545c79bed6681096a66d343cb6a98f8a71ae59a5c61967270971bca742d6608aa534b42cb6a761c3c45d076787d9744d8a86f45cfb59b4d7a891a616e21da6f79d84d96651c2c244a969b3e5a112a322a7ba669b0d399aa63eb9))
(k 7 11 0x274cf0d37b8af8a8cfaaae4679862f5a642d6629d0b33c7d92361bdd43250d37b869af43ddae599a6655884eda73333d0b1f62f5862f44393f3b69bdd130d13b47da6618b781a1e14e852a45894e91103a38b7488d314eb330e1e2cde62cca3147036ba261a30c61a9c61a06cf067b5e062ccc387c94619062ccc3879e70d508228b38f8cf2de275d1a634e5687899b3de6aaaa42dc7b879ae79c357329))
(br 92
(br 152
(br 105
(k 7 12 0x47c53bdd15246b1065bdd157d85ea6ccb998a714e4dbdc5e996b1919bc7b0f78b92b8aa1e87196102a326e3e1028713340a5d62f3099a6ca714e67958858e899a5c4691f40a6de62151f4b4bd48b3c2d45ac56561f64d92f95c7d2219e97bdc38903158e8539633b878ad9970f24e204a9438714bc55e693)
(br 123
(k 6 9 0x99b3cb7286123335b9ae9312d2a4a16796e0a1979234cd1ecf12299add360eb33244bf22a8eb3c4499ed749bec8590e26cc650c4592e23d53335b8a94e52b10b3fa665ac743fb5c5890254c3d26cb)
(br 135
(k 6 8 0xbf3cc2fcf67994f25abf85a8c2d67685a9e2533b83acc5a89f24d3225c4b8e6b723e663cc4fc1cce23e5acb)
(k 7 13 0x6796efb2cc5bb2c5e996f308ea4e167d8cf0917da4de6216b33cc7da1679a4d173f04f922bd4d926798798899bcfb3fa6c7d92b79a4c7d9e68b678933ec8b5b87f09fa3a2e1bde68b65ccc5090217b0b25a338bd48bed6e126fb6b826cde750de7d15289658a3c4cfb42c33bcd7ea307b5f88aafdf613345b3de65988fcb48aa2d0709327cf345ccd9727))))
(br 88
(k 6 10 0xcb116b319622d6657bcccf10e29d9ed3196266cf698cb436166f216819961ad1f435a640d0f59a4c879494366632cd32cc599ae5792ef3136cf1bebb2320640eba05b45c0e9232c65c3c45c0e1ab7)
(k 7 10 0x20665a76a3a1cf31ee224a754adc43da63ccd39f9133ce2a610931270310386c2c24e7ef35f87b8f7a790d99c2c3dc8aa4c8945c0d6e42cf340d9e24ccf1269199e5b10786a1da6912461af231be1626c3793383b2dee42c9186bc8e4e87acd4e091859e66bcfc3cd96525af15079d3e1eb3498b329c7992381a2c3dd361368b79ccd9ea1)))
(br 91
(k 6 8 0x11342caf32c569464ed0b5989365c3c4953127f0d4994320f3365bdc959ae22d12136790794d9bc8b86826cf27d19627492a66794d9bc598da1e69286a2d5b03)
(br 145
(k 7 10 0x45a846995e63ccc81c945994f659362852553eee6321e93831d9731998b0c36ba284af32cd73dc4fd4b525af03929ec4954649566538a7a85161e656d2d2b22c9b31b3c2b5464d856a8d8e6b92729e92c3d035989b2b5a634d966f)
(k 7 11 0x819034ccaf13341bdd9629da6870a1639961e48b5995e26cad69bcc7988b819a6cf1666b881a6da6262f76592715ad302ccf6adb591703678a32cc6bc0ccb859bc508f31317ba1f0b1128ac0dae1ee2261f311493e95b156586588b79c9c858c779c3c3793f9291703598cb29c14f0f9890f3ce1a8923e86ab5a693))))))))
(br 100
(br 123
(br 105
(k 6 9 0x5385395a50dae52c32624393f3b14e4c4c12d92913f3b4589330df72f1310b67db054e4c49896c8b4f89d94d2f17)
(k 7 11 0x11b5fa5b310bf63a5b290f68d8b72fd162fc8b94c0c4bd2613b98a4d7e6382a6c21b562935bbec23ea7116a144847d4e4bd0b50a258256d3f0f69911fa1c5d2fa08932172d08ba167d9cc8b44a86622850315e50a264fe068b035d0d2f142819ed4a98857a9c358af3da85834b15e20c97a2d422865a2853115ec1a5c2e52c3))
(br 133
(br 144
(br 58
(k 6 9 0x931671b1670316648d3f1dd3649b1c2d8bf798539a5664fcad498f33ba5c16e56a5cb3968972646d49894adcb381a2c2a56653d3f4984596ab31ec5396b074d87b09b3dc8d074c83bab52eaf)
(br 148
(k 6 9 0x30d3312e81b042cd2e1fc731ec7724d8f3f0ee498a7132c7508b781a2c24cda0b14d9ec933e893093a79ed32af)
(k 7 11 0x598b16394e7b2960b3a5a2c9758adc4fc7e204691865a9317e1f46395e4d4f48f95ea74d87729c9715ed731d261fcaf12630b1c4fd8e8f95ea761a645f95e3ba762fcb3132af1de962643bb0e7e2cc17e7b4cabc52a7e8b308bf2cc2fc7d4cabe7a15e4bafc4953357b5c5993f1857ec7498c72bd62f3)))
(k 6 11 0xb1608b12d5129b24c99926b70ad2256250b1c63acc5093b598b149c6431d422fc9dadcc749cc4548af4c8c750962608c32fc9fadc6195e2bd8ea12469fac426c896bb065303))
(br 88
(br 105
(k 7 11 0x3cd1749c306433b25e9d9e6931174d85292f1753abc4855b4fd0e29d2e14f3b0a726d0f2f3cd2627ca707b41e427f07b348e2484ba975087b41c4bae48ba9c8b9e69b57ccc26d1baf84bcbd1b9da2e0ee9b25de71f0935c94257897285664853641c49cbd4f29)
(k 7 11 0x90abcfb0ad45883c7499a432305b3c95e1e4c1378c148d17294dc0c1362464ba6e36af7983ee7e93246183417983ccb6c11be529b81b5c27650a2df61172115e3d92645ccc1ee7e578ad45ca5e6c7089a4c2b5e6a14588b48c284fe63bee4e1ec538f614ec12dcec50926fb87879a4c79c7e36247410b5a1cb745c8446e831f1261e47f4d92721cb745ca606b3))
(br 83
(k 7 11 0x2bc5791652e4e11e5b1ee1e0f7292530f15e286532191acc23f3f63a4e47e1e28499a472125248529a190f47d2d5ec312f25e91a7b492733b45a1efb1f69da1e48e4210e49cbd2345c3a93e4386d4bd273b9989dc863e1bc43e7687136c310f9da4e52d31f62248724da60614c469a465e930c18babe7a34e3f1b)
(k 7 13 0x22d0f24e87859cb58e2b72157c4c2fe7e6395e276bf276b32be1ef327679b4c4d8ad2fc911a6a1b4845c8445a856634cbf2dc5b9ec5f96e185673b0b748a6e7f030b731d3643c9493703006f2d943594bbce831b598a59367f0d64db1cc161849e768ba7c8da5c4ba2e9b698c72bc4db0c2ce5f0310f5989b57bcc79a76d31a66389734caf79c6d271f)))))
(br 96
(br 148
(k 7 12 0x11519e5bc4cc325b0b21661bdc28eab0314e4ed9e19f134ee72d30f729d8642d035f893a9c284bd14f3bb5ce5a6910b129d6e14e7b14f3b5993b698a140c3dc5b50d2d870f0cf16e51a26061124aace1e246999670b4bb5c8797e69826e2abf34d4220687acc81a1ec31423d932bf0b5a850ed34484baccd35884592e51a06a104da94a199a0651afc152952e44394aa1458a161b4d9ef3)
(br 140
(k 7 11 0x81a1c81986991865b8c334d3e3edae87af45190f45d6622e9f6990f61c7c4c8996bc2c2773d2661617b0b8a88b9219db4d3e46c4bc2c4cd7afb6ba1ea710341a1e28d0323681a7d0f5988b9174d88553a7da640c81a6c46d0b4bacc7da8daeb110b458fb22e66519a68185fc6c8da2e9aa46d340d3e4cc41d5ca340c81bedaecf)
(br 156
(br 105
(k 7 12 0x1153dc47d125889b7ba047b90e26d7a6f10626d02cf09b9988929c4dbdccf09b5edacde23eb31334fa6d031705e9431747d1247c40c5d621033b67bcc5c89b3e89b508a11335e9e68bc5479c7c4f94ef714253946cf4488929c1dcf29b58cd40875193e898a93b5899eff)
(k 6 10 0x898a99ef342c7994e6193767879cdc859e6b313751937939eec344a8461861a24b179c3c589460f73b538f31fd0b29c43e76b15990b29cf76192d4ed6e2851b3dd9efb))
(br 144
(k 7 11 0xff48c2668226542f3096bcd7f0b21e17228d9461936994ee4648da6a72467990b1332327c4589b1ed3261a2af35090b40c91a7c4d9460d69728d32f35f82849b54a469f050c8d3b45986f369b3c4ecf3549323ce1e3cc3cd3653aa5a6b1)
(k 7 11 0x6ba24b11130f18669bdc33c67c6cf743d126521e43cd35899e30cd37b9dc1154cdae9728df62c448d6661a9e1e224b133da6bd1f6698fe2a49915756e2ea3a25e61ae972fe1612369a7cd70a3a8d1217ea34c89734d52f367cb48397e858c37b89f0998dbcd9e34c16d87230d34f899c6de6cf42c679a661bdd12186911a69f43c28cfba48bf34cfe67bce2aa1)))))
(br 92
(br 144
(br 105
(k 6 9 0xff1421e687518f32466f4d92eb112e4cdfe4a4979d87b267151163ea5de6930b39d92f49a46a727625453a4cb52863a11d8da4c9b56841d428b2d5e6cf)
(br 90
(k 6 10 0xff48c3cd663fc4595ef38aa4c48d66a70974c9394b44b9673d167555650e26ca31464daccea2cc4c9e69749c2c236814f8f323b1b4992342c6b93f033cd16cf)
(k 7 11 0x1230a791acc15749b5e3235e5b0b06f9690b4a526cb2825899ef309722d263cd1b22d6221f0753858a6c99c1d961fc79a5c4f89b41c83c8de68b67a849f845c0c94b2cf38a94b4fc146ad3ce9621cb725eab33142498eb4f859575ac9b2471b1270b5389b12ef309f81a2d9ebf)))
(br 152
(br 105
(k 6 8 0xa70b18bccd293dc5899e25e937bc743ddf665a4621c58912939dc3c1bd1549849a1c1b62a99a5d624cd9ef3)
(br 123
(k 6 8 0xbf1135f896afd270b16e5f897b3cb74d88eb3c44b5cbf49bec2fc9b3784a4de97858a12d50e2fd6e27a4dad4972fd26cb)
(k 7 13 0xbf051afd7a50828d7e75969af0b11799b2c51d46458cb48a2e25ca36bbec4fd2e4fca35fbcc1af235985ad1ca3afc49b5df64bc932c597271f6798f32533b3ed6624cb165c3c8c8bf2d54e2dcd70d791a9e6629c5aa4c6bc5c6b97ef38a86bcb4bf1e648a8449893599966bad6160f350ccc35c9f5991d49ad59f1b)))
(br 140
(k 7 9 0x236b334c27f5781a36930d323eb348e36a71a65ea063ecd3538ad35d0f18527150b334c94a4e1e33c59997154fa842cd2e46d03ab88b40c2dd16fb32e6635c614548d9f7395187da36a3236b311e49b2e1e40d3307fa8ceb3912e3fd1751ab449c3da6b1)
(k 7 11 0x11249962b316249b2c7999635c24e5a7bb2d221e72358a5c2de066582b5270332cc22bde622c85cfc22a9365a172d10e5b84dcfd270321632d6e40d0b49bdd22bf10f439e69192f22af34989da9c378894594e934880eead3cd2e45d334d9267911549a474158b4c206795f9a61ed0b40c41deecb126d3488d32cc49a0ecb878b32bcd313f5f9a69320669b3de6a1))))
(br 88
(br 140
(br 105
(k 7 13 0x7fa468b9f6a312633d3eb51234fc6c33d6b03053997234f891a7cf22249b2bc9332d533309f0da44a4e7632e2f0f1965a8a0cbe6619f3314ea356a1f1508fced3e4399e4edfe25c67a7e47210939d99e4cd3b0a725e76932b699a1c9ab3e5e33e2e32d1f10f1533dff39)
(br 141
(k 6 9 0xb712e33d46ad1669f196598873ec9733d46d713d90a6631c659428b28c97569211124bc55336bc8c28d6e2b22ce769756859a5daf0b)
(br 129
(k 6 10 0x16e3edaea319e5b89b6b8872dc4f9574db5c659236bd8cb62cc9311d5b93b48dae9b1f635ccf9996ca5a7624e66c7ba9e45093232d155a8b532e0eaf083c8d963ec8327cad2af1d5b84fa859e8b)
(k 7 10 0xa11171511721045b3cc75097a126d75788fa76970839da2c6babe430b11549c91a2a2864f33459074552322a43c8383915486473357b2c5998e43cd7518cf4cc599970f31cf23fca4a76b3272cb29265c5516fb))))
(br 144
(br 105
(k 7 12 0x1e667cbc67cec918ad9d8ad678cb285e60eb2313148d3e2952353cec2468b5393622d42cf19624a654d94220e9b5abccb34919e12f3b33e5e16a5932c26d46678eea1798b332c4cd15518ee67a85ff3903bcec3bbcd964bc4fc8ccf1165abcd361272f48d4ea9116266cf48d4ea083ba0ea70f383a2d4329)
(k 7 11 0x53996af0b34ecaf91a5c5998e26d0b51826d9e971e6678c729e46a38d8cf40c56a0ecb18e9993f41e520ba9b41d9ef30a349d961274cab58e41d9f23458ff42c9da524cc8c8390791bcd5ea11077999e23667a8d4e2bc8da8dae28d030a325e36d7132af4d90748c56d1541e5e7f8b7919e68b04c94af38a879d1e0e3cc458fe9991abd96b5))
(k 7 12 0x15e33dee20ef7658ad819e626c83c0c31cf232cc745ab41fccf2bcc781bce46a11461e4a17987b0509bcf679598f7142af65c3c40e3a9c81deaf037983ca6c45c6f4d926122a543995964753943d66127395042d8b35543d4e0f665c8c65c5c4d8ee4bbcccf0da34912935693922e678a749c7449a2e45ab440d333085b45bcc3d92643a2e53c3d42d3)))
(br 140
(br 80
(br 103
(k 6 9 0x69ced2128e9d8a39fc0c22d3f1b08b61899ab499ce5a61171d42e068da2455e1628cc722e8e46d3e42c85d647da367f8c728e9f3556c544ce0614659c0d0631c85a8c51c0c61b4d5b29)
(k 7 12 0x2cc1275ea7e367f8aca1c8385c5485856b4e6620c51ab6061a73b32e1f290f616b9da371f5990f948c311657c2c45becd343c69a7e2aa707fc56067d84d927031fefb638ff43c9f2528fab5a624e5a8875187dab58e87c5448d8e6992351c7c28c9b9f90f9690f27da620e9398f1545ccd86206919f618729236875693e87c5451a371f5988dad4a30a356afc9fb0c28cc356b1e1689))
(k 7 12 0x4ed274b448ccf2255a6b8cf8eccc565af1521643cc79d8619a6895e9968e8c730ccb4c8cf4548dc2eb234e5331157819a68d92940d1b4989fbecd30d7599a691c6d4e05ea9c938dcbc418ea569616b8bd29ec723045b5e067dbfe2b411862ccaf30eb24cd1b34c9dbfc4bc2d2646c20d5f2323e25e7625d5f0b12691b4d4e24c8b21691a5c9d8934ed23acb4d9f21))
(br 105
(k 6 8 0x12ef316b3b1e71515e61ca45ad07948939789f24e7691a9c3cd424b43cd02a14d848d1649a9d6a5984b9ec4da048ea7694a4d5acf)
(k 7 11 0x9d9969327657a9c166f3276949e6cb498659162b5332d858f348d9e53a5c6396657885acd160de2b516b308abcd2937b1c94b0d2620ec353845bcc9f916c313379861bce532d10227d172367a8432e5a8da7e24c818cb7fa4640ccb24de68b8a86190359a2d2d24c4998e6187741c3bb1d3626dae22c8725c93599d61648c43a4645c2c439271b53885cfc9d8ad85cb4519271b1ae3894e50a2d9eb5)))))))))))
(br 105
(br 128
(br 138
(br 92
(br 60
(br 136
(k 6 9 0xfa450fa26d1a5908b2d4a5b0d563ec95a96b5679634ac518ff4b8bcd426d1a19e8f56a04a5927a288ba5c9b2acada09274aeb26d)
(br 129
(k 5 7 0x4bd3c9aa824ad3d436b219c9aa1e9ef30ce478679272b8389b24c8f7b8ab33c45bcd2f1d)
(k 7 11 0x1173fc799fe25721839f42434f939079aa6e2429795c7424cfa136f324c79a46ab5a89b14729946ab8babc79942518af33d263cc8b99cf74d855acc29affa5ab26d2564d85b56a0491bdd1e20aff2acf30ad26dfe1ac9b79ccc679e6fb1362ac815192179c5d2f1f1474994f1364b8c51b69e6f8b89b25c43d3c47d364b9bc4f64e937986725c4792f279190d4f479a2f350f39aa1a48d2736d05fecb)))
(br 54
(br 144
(k 5 9 0x55a9b2345ca6a96ff21af314f9189926e8f0312e2acf345d1a1fe91d3d4d51d32cb08d25de71f)
(br 81
(k 7 10 0x14d514b5464a6a621ec6f21e8229cb35348897b3721cc607f21e82bd1e71f9f9243d956439024dc40d05315e898aac99a1d97691e653a2e3fd0e08e7b92e43d057a12e47c8d331ff316583ceb2b5055a3d5b414663e61)
(k 7 11 0x4c5966f22e79a041fd962f50330cd44dbfc2d6625153124c446585acc622266cb40de75907f5595e32c8191765a2caf26e8390f3f4d9112bd4e5354528a999173cca0c8ed263246799173f4bac413f7994d7fbed2e22e7f9ac79c355e48cf38194d26299d4c4c9346365afc61903679f24dc41d573188832e8b2b4c62e19c9fa9aa0a3e46f7)))
(br 90
(br 64
(k 6 9 0x9c9398899c4f50f1b14e46d331f50ef321a3e8932bd5aa30a3b98a3595264e6220b6a31ad5e21e076b14e7b89333c41d26f35f8a74350e48cff21cf351cfc1ad1a21ca33e8fb22c7b96d5a8f)
(br 49
(k 6 12 0x559f28f2bc93133171124991aa70fe24d5e2354e6b08d8891765846a9de6bf1fe15eab08933a4e4e49d4e15e850fe998ba8c45d1db593d47622f71321f285868a126a4d5f261146513e86b29d1a87)
(k 7 11 0x3aa4c3fa644c8f71aca35591d0f3a0c35268512624d467d196499077b87f5f9614f56b27a8f35a34959e61e6930f341cfa875083e5214c9bc7f9e6931267fa1d9648c7bc76063dc9ea1d07476228b0cb3789967840d27b59ad56264378d63aa347fc342be7a839f50eb3)))
(br 96
(k 6 10 0x10d0c35395625ca1358a740c4652b41d1659a850e0c63e453cd632a1519f4223454855626d0310e41d7ea14584b9ac45e2281a1d668d)
(br 66
(br 81
(k 6 10 0x8114e598873193d2c93d7c9f43193745ca73dcb240c743fe830d0308be37cfc919e66323e822468ba673d8287dbfe32bd)
(k 7 11 0x58cd4f90ce2fe6e3fd0e5064e49d2353879a2c7bbec3e6568da9e8a5b04352e53ac63e2c48713524d0e596589325caf26d7b330999b94e18e2e444a7c5c4dbfc8d91b8ba673d43831d04a1588cf48c31c5d7e474a5c5d237b8a7c8c2c9025ecce0a7f0f68b96b438fb49853ac4f708f95a1d570f))
(br 81
(k 6 9 0x11db9a845093221c798b2933e8ff3cd1740abc112ad318b24643ed4e3ed1ead40c7c45c59559473fd2645c93bfd0ecb0bf3d8a13f9273dc5fcdd26284509ec811f52e20a7d2850ebd)
(k 7 10 0x79c847b97e43c0ccb1ee4397ea10a15e8a12b4439f6429706b3d87b103214b91e14193a8e5396d2651c99bcca0a7aa7c5c90a66ff43abc3e856a04ca10722556f72fc45d7a3fcfa87a08a5abc91b2c56c7c4b932bd8285e9ef0711748d355eafd427f)))))))
(br 127
(br 80
(br 95
(k 6 11 0x1263187943a744ce8a4dc46c9b22cfba4ccf0226e99c3445ab4f2552a62933320e88d2cc7312424c88dd3cb4d6c8d94690d24f31d)
(br 144
(k 5 6 0xad41c1e6d29b2924fd33a6bcc32cada9e9ba6c8c3e89b2b67252565b5863986609f69b4b)
(k 7 12 0x46432d0726e62bd0fa98ad43e87d5a8cf1339adb445d3e4d4c630ccf40d155a79099d1c3053261d4d365255a17a7f246c1a792712349e929a9f63206965c8c45cfe4fd2743beece11aa68815697a6718e5e95e2bc8f619ac07f7d9a47d1d9962bcd663a5a8c2831913a52e6e99d244ea1a5ece6d60934918e5ace67e11d2b64e99a836913a56a1b3915a8e8cf3ed24f2b1)))
(br 88
(k 7 12 0x4e44e9a45aa245e95e65a645986788943a8c9f26e220fa43a8c418b69f26d7a296871322653e4649943c9d961f49b3155f6b17a4989962882bed111f6bd598cf51ca495f072222d57a8725d373f0fa498b32b43392e9b8f8b32b48fa6c4d9f42fe92fb8884b946c5578ad1362ccc543d14569a4a0927485239e88713e5f24e8ba48a7aa7179c9f59679)
(br 96
(k 6 8 0x90a0a18e9b5187d89f4ca8d0559c7c46a0a27c43a6d6a3ed4b31445d1b4951c44518a304d98c1536bd)
(br 76
(k 7 11 0x87519194158eb30a5a42c33c96630c3ca6d6a2cc9b51c7c3d91b5988dacc909466b5f859a3ab531d36af0fb16a9b43843a631b10efb26d7e11959c6c418fafb0fe9b518490929ca8cd6bd242296af8ba0e1469f23caf938bf0dea36394b0f9a9c6c24d465ac9d0ecb)
(k 7 12 0x5997e9d2d418e8ba8c88afc47df7055991b17e63bec30d4682c7c930a31494f9e4facb5684797e5198cc31464da1c51c7c4da4c519364988f2cc7d2973143b2d6a13e4e84c6969b5aa1c267393e8b32d663052fd7a89)))))
(br 97
(br 80
(br 60
(k 6 9 0x478a35f8d29d14b419214f893ccc573dd1645c28d9e6940ab443916136673cd3e7d22e102ad93a6e26c57c1e4227dee08b26e570725699bcd7f1d)
(br 81
(k 7 11 0x67a3bcc524cf23293111539a89b2668cbcc2247b3385943bee8e0c7a6d6c9b09ba3ab68b91e0487a6621c7da9c8c9ae4f6b18e9b8fb26cce24f1935a3c56e6615b0c144d2623270d717a593726a8ec9ca78a7a5c5df663)
(k 7 10 0x23d1726693a62f32628ba562264f1113317b2b4781ed1327296a3cae2249d3379d6429cc63cd1db587b3cc798998ec1c49de62663b6b35893a8ef343c842d4c17d91648d3608988a1cf649c7bb5a0ef7116475073cd6a4d457e6a8b26c40bcd3abf)))
(br 96
(k 6 9 0x11713ef731c21cb53e91a31d3b111595ac0c4c91a11f5916a19c7f82cc5122d447a8cfabd11e1f482a7622a7)
(br 76
(k 7 13 0x484908c28123f231034cc55d4cfb9a8f340c5a946fba3905498539ac8289b51c7e478120e41e3a7987b94657a9cc5206bf9a8bd2bd0263035a9d5e28cb52b451b157a81dac5a8f94393924e0a8f16a48d1d8189b06d3f93e47ab63e0531ee3e47ab55e79)
(k 7 11 0x51c44af2d45f8f752d051f65b5388285b51a9e3e8188f28c4d91f110f34d95921d1f0309b43a0a935a82ad05479f71111e7d97e7bc0c478a71b60a1edee56d4b3ed471f5685595a6d04394c67087aca3d36b52625f95947a757a89))))
(br 87
(br 76
(k 6 9 0x4f6b7232b665d1c41459c868e9a865d84908f349919a43c9f429c8f0fa47b2ca17983c91ecb28465a36b391d649186596a6b23c5a9971f0b51e52191accea0f2bf0f230d6495a6e91c85431d)
(k 7 12 0xbf17ec521a4652b3ead427c48cea3ea6c935a9590fa62da4d226c4284da7b172c9f6722d4a714e7d8c84d93a8689d26c9f3eb2c4993a86afc3eb14f2b107d3c956274691465fbe428d113e9e62e1f4ab48c2b68a7c87946e93170b6658ad274d2102a31e4faf3938bf48458861909a48b840bcc9f5a9e63aa1))
(br 77
(br 142
(k 7 10 0x48d373a91619e8b15679926b59fd242d5624fd7e2d5ee90863c84d2a109f5a89f20ef333d175f9112570304bcae222d4fb81a3f591f653d170dafb6789f5ad2562791965e94231cbd2fc9a16b1f2867e32c81a7eb5908b31b41ed42bf20e7bb3cf299)
(k 7 11 0x18ebd28ecbb5cac5599f0747c2d4c1112bd4f8a10fe4e8db2529c46c4b44ad5560a13eb059f1128e1962257a6f446a630433d46a12922c50544932bd11258b2ed608744932b51322660a51af40dea35e8f728e22c126c5c2754232c9d58899ad29d24a6d1698ba8d7a17ea128efb41582f3))
(k 0 0 0x0))))))
(br 144
(br 129
(br 145
(k 7 12 0x26e8f1d142284c6284ad3cbd41fcf61ac9733de6b928e18d7232e4e4ed478e8a113a3697f5515a5f8cb578cf599e5ea991963d419679559f47a93d659369903e9e556b93f89b1224e8a14cabc4d9bc4e8bac1cf21b49d0ea509e532ab3588da44b967d3c19691938af2ac59b3d7241d3d24f3b51c83d3e3ab514753cad285360fe579ac9b3d8b1a2c314952859e0eea113a9535aac35a6e0ec3)
(br 121
(k 6 10 0xb9172cf172c1035ae451cd64ebd5822b49eaaab967a6449e0e67c944ae3a6091d10eb967ad41ad47838a11369d0a6d64f55089ed1ca3a1d726b608ad08b95a859ec3)
(k 7 10 0x33c1b566609274ad9eb92d62cccf9d9472cccf7aa642e4244f695284ad678b5ab2b96093728b2b035abd3a5155b4783b0c95857c1c55ace8e1165ada67605694257d1e5707618559629113ba7ae49daaa9907928656c30a14889920e935cad59f1d)))
(br 75
(br 139
(k 7 11 0x1ff4b1367fc6c14d4dbcd720c12e66679a6dff1f1e629aff29ab9a590728c98a3af34d833d37451e64dc7636a114b2ae0e2ade63fc9ba671d14f458dabc2c2c547cee4754523f4d34860922631664d9e4ce2bcb913d5c90c5c956b1192284f29b8dcec2445591a48899cd4dab93583cabc53d3ba688fd34dab923a9162899035ccd1f57b253acb)
(br 153
(br 127
(k 6 10 0x13b64ab4bf23eb9023a657e5ca4c2e429b14f62fcb9254d64dabc56829abd8a15e995f8af15a4dc7d728d099628628d650a657e06b4c9e7354ec1b4d75f5cbd426e3e275ea4344dd3542c1)
(k 7 10 0x5f9ed1b15acb07d3cae48da1c488c90f2cb578bf305ea9f09f2e49b508508a15f972629ed5e2b4a127c5793e37b143d93ec10aeaf86b37ae5ea2b4264daaf2be36ae47a905265726f15e9f65c8c2858232e4e24ca132e3a434508fac932c65c9d1d5788ea84af47ccb0c66083ea4cf236ced7206b4c89d50afc29cfa4eb048f9422346d35ae5eaf3))
(br 167
(k 7 11 0x7c8792e4c98ec6c4151d958f912650c7636cf055926c51f60a24cc98e8b11f4a78dcec2e5ea5082c52650a66362e4c5284589425ca2c7d9dbfc458c52b48da9d22435314d88d9a6761323e93a7b27c8db3d422363d9aca75786b0f651b143d9562ad825cc1c608ab4c8de2e46f53c6dea3142b4b9379fc26556379ad9723)
(br 174
(br 76
(k 6 9 0x46c46e3acf1357aa4e49d378ebcc8dbfc22c6b7f94256ca70bf3da366b5784e8da6317e46d8a46d66797a92765c8c49cf6273276592b3feae0f27d285e627b57127378d83cbd465c163f3b)
(k 7 10 0x1f31b23e958f947636cf24e4c53d52e362c4c1324a195bcc939425785598deb230cf2acd264846b3cab0da939489105d488dab931cec173579d832e721d6af3b1625697250996f3938499933b1426487d28572f3958b9036ae676691e6a107b3ccf2f532e468b))
(k 5 8 0x47636cf2365151d95bcc15a41d3af5a582bca1afc7460bd693230ce59d1f799498d8cf24eaf3b)))))
(br 57
(br 157
(br 139
(k 6 9 0x13ab3136508c965ad42d5422acb36498233d724d0a75a97e3e46d5c8a76091b55d661669d6598c1f4a17c8a16091b19d1f15e9d5985cacd9e79)
(br 146
(k 6 10 0xf61966d49843c9d669928ec117e5abcc24e4ef915e13af993b2413264c1459c668e32cb3182678ce2ba6eae2b4bf1f2af1424cace4eff)
(k 7 14 0x8ed1c82a1a8ed5c305e6314b933d5a2aeb98684cc8e3aa718287ace18b393ce4e2e5ee2b44999eb92ceae0ad4e9ecf91726d33cb33046299e6089f21ccf599e5323cc67d5c1fc93ab98c2cd5e21d4224eb34e92624d9e795a91f1824999f5746c0db67919f26792960bcd4f5d036a4ccfab85098a9f16a9316acf338992d50e7b86099e6746d4f4f)))
(br 145
(k 7 10 0x21a30d8aad0d68e89161a9c608c92656a9b24ea794e6196a18ec314e61c344e96a95a7e93c7692a111a29d3a2d542275590f31d4c89929eb90d6b5b289930c4a9326b06b4c9b4284a764a7427d364c91ab5c0abcb3a8e318f73c8a3d5462966794c89f132af0ee33c6f83aae9e1ec5093b07619551826729e13a9918e97070915c95560bcca7c6d4ef5)
(br 121
(k 7 11 0x3063e9b06d24ec18faac93b2c4145c9feb530e3f5b064a9c14ebf98a7b5dabc6c28a7aca51d1874daba7e0c3a6cc453bd51daf87a9435da3cac568b924ec316a5fbfd421ec1e4953e9430717250be55e28a7cc5d96264569432530c18d8283a9deb4b)
(k 7 12 0x2b60b2530ccf26255986678c394c7d0715a3e55e6189b1f2cb5abfc2e42857257d1433cd72709b6099effab8a10b9a2abe0e2ac9d65c5c94a3a304f941d860c141d5649c151d3e68f2b0a7648a794a3a4a42d5271d6789ea62c98b899157928af2cd334d2aea5c5dff1b))))
(br 48
(br 92
(k 7 10 0x4d50d0a12bccbac89fbcd33aac7455a5648d973d19e1ecb39e899ca53b86850a2c679669524e9b390951969923ea33687b2ce7a2ccaca52a69b61a26aa69b4cf1ec65a2d5b4b1fe7a996175420cb91ab467a85161b4b333d2a3cd3b0c632ca194c8c53956cf0ca5a94282be522135aa8875a9926d2b532276b51ec3ebe495a369d9554cb3d275d)
(br 72
(k 7 11 0xbf30c579235f98648e1a8ea8432e462fe7667986ad0f6284c532c31ab64631434ab59f3910761883ad59641ccf6281ad559199f5d4f57e3d4cb27f1f56a645094e2855a2bc91ab596434f52761ee4667c9d7e2bc8399ea7254ad0ad4760ea161ca4508af30cf52369da9ccb142414da4ed3abfae85a53abf32e7af9)
(br 100
(k 7 11 0x15a32c9928566ff15a21d42c30a1998779d8c529e29ccb9d9f4a17c8992364648c43ced662b4a10f22b4a72cc8243cec4f5fe16679166879d9f447cee5390e48cf961d669626456a4c4e93e499e46294e5093b59a1e4eaf)
(br 80
(k 7 10 0x1963490707f34ab56614d4e9a57e21d6aff15a05f4990743a757e19e43cecff48d66f51f220c7b21de6534f50f71da383dbcc598f73b9a879a64ab27c7b9184ccf75507ba6d2c53632569eb397fabc3d5f22bcbf3da0e1eb392674d139a6d1de62ac8b1ee461e691d3479a4f1d958aea9af933c4e9ee96c3)
(k 7 12 0xa5d353d5793d7aa7427691b3d662b44ed9e63acdfe16a59b2c59bd50e2632b0ad3d8ad67c7c2474b5395af56190723a6d31c3698ea70da1ed3d3d4b21b43fc937ca469d35afc5751d2ca3e3e52335b2cad0d64f863c8cf643acd5e99)))))
(br 147
(br 30
(br 72
(k 7 11 0x276bf0f61ac7b61a84cb0ad3b9ea0f6bf0ae35b0c8eb3d421ff0748d968b0bf41ed6798f3958f933e7665a4c1ade648eb610e67bd4a113a2527b62949314d677a592365a8c30d425c9961e691a84cb6388ea84ad67aac7987ac8d5621c798f391a0e67a2c41d17a496b5c8c12d6cf949ae9628f054765610e5319e60bce76a7)
(br 78
(k 6 10 0x196a3126465494589965b1c56996598cb5f9a428cab2ccfa2cc2ad8e24d7ea10d2c1458ab53bd42fd426585f94ea10aaa2e8e9db05ea8717e8f8bf20ea713583a1d42c3)
(k 7 12 0x53b2459a64b121a0f340a9dea65ae421d6230d3247c91b2d72a30bf5085fac5260fb4b32d464ed66284cb43847516a17a856a3aa1618ab28c9324624ca18396624ca167a2d72791420992867687598438ee8d2644c9b55612a6d5383fe971f21aa13d5461f4b91a4ae8c386a84f545b04498a132d0e10e33d16a1618a315616d4e8d196871428b1f23cd3b67a4d72b5)))
(br 54
(k 7 10 0x9517e57ac44eccb5f8794a58a9115e658c9539311ad7e2fcf559a641ec87579962563eb913b538bf2e4a7126cbaa84f92a1eb5d4cced671d0cb91857a545aa7ca79dc341863e9e53e0f355c7cde1869519e910af59a64f6314cb458c547d26ad)
(br 90
(k 6 7 0x19687196930d665a444f8cb438f91425cb3d267909f4888e95acf4987d4350e5b14e475725692b2b50d1e683c75423cc2fac45724c59a1d968b)
(k 7 12 0x2fc95146b9132b312a5c98a15e995985995e991ea5ca2c83b0d431d0b945c345793e315f22bcab839172bb234ed667d0919ed6633d2a2cccf4f85cb2cf545ab421a794a84aa8cfa2850e2843ebd516c11723d53b538af2469da9c7fa2e6086294ef5918a11569da9df35d3e848d97552469db1433d263d8d2a18e865c8e1a1e655c1c1ed8a53c8c3db3d5a91))))
(br 165
(br 122
(k 6 10 0x17e6291f3143154ecf56a441e65599f0745891a754e19e7961a847c89aa46a33ca7a18eab1f33d246a34eb044d907458673046d618c11b54eb9)
(k 7 11 0x2accf276509972319e0ee67a2c459a42754d43542875f84c95a5aa34324995a9dc534ad50b3d3629b1f19e608fa4c8875aa844c8c745e467cb2d46ff0cf538f629c988ff609dd4619c7c96a3c94d435827712362a8ca683ba447956b3d42c305999d36434c15382454ec114e6d33cee26c599366746c305fea38f82467fa2ca319d834d07f9dc8760c3542122f909ea771743acc45e8a26c99a69b596b9))
(br 122
(k 5 7 0x284b919ead12314ecf56a446398a2858659a742acf216448d46690c6aad753a48e7ac1)
(k 7 11 0x19f2b0871dca760bcc2656a1a49d9dc6f60c5c5a8b59d9422d597231236399e48c48d46c70914db3d620d6a111f4e99e58a6d82284919f2cb24660a6d6a1972319e43ced66ff07b33c53b063e47d334ac51c8d42c31594893b32e460a140932b55991f4ec4d94e4ca7a56a44568a140932b567923132ff434ac89b7fc7c116ab3b90d4387d21a8753ced82b9))))))))
(br 96
(br 147
(br 174
(br 122
(k 5 6 0x51ce428dfe82c7c9da471b1161754e29d8e247495182ad16b313b4390555a9cdb11)
(br 92
(k 6 8 0x28450ccc6197e21d4e1e50521d569110e4c845a1d4e40d1f14b2bc4556b521a3fe3e88a8c8f93b47e6a06fb5ca61a21ca728e226d)
(k 7 13 0x21aa7050c6d4eab236cf05d5097e86be4277594a63f050a1949354163ef314e276a73b90a5e9474d543171165586291f3b8293b86a37230b522d0e518cf27cab276436368720b2b5390d2757f110c9589460eea3628519a451a0a89598a4a1445966519a4a4c457eff14b3ec4caf5462523260b1f257115380d74b4ae2287266950f65abdc48e6e43911435123ba8d42c3)))
(br 134
(k 7 10 0x1f7490a35092a28443a8d12c324630d17889f214ec314eab94a442ccf614281dad0e2076b55ae42e45194e29d5691948bd55ca5c46624451717f23146ffa4842c5c488918dc8e7b69088b0ed646e2e1ecab46ea608f29d564f8b529d0e919d882cedff39)
(k 7 12 0x13b4e5350559a67645d4216a8b9874b88d149c8ff928a49927d0a1999ef399a841d868b87dc5dfea10ba465ff3b039afe768b8ada2c6b7f87b23c6b61c468a48ca74cc9d9ff25265ea9d0fba48a49f6a72e50a15659ae6064d428ca72aed228ca727e67237acf48b9f61327b3ed3e1eb7551917444ff0c31f487bacd45d6664cbd5423ec92bd566bd)))
(br 129
(k 7 10 0x43ad48893246d6b5d3ec9184b9ecab2328733e6b4f2322549e9e64647c4397218f1f43d57294445593e3dc5596a6b4d89516a6b47c8eb2c30a6cdd3b4d6328f8929b49c84dbdcbf92a4430d2a5fc3e46f5)
(br 123
(br 122
(k 6 10 0x2aca5a732547c4f98652e4b11139558f628ca725855c94a7398264fe369475d05eda6969cc944fccd3626c5092a4d9e58723)
(k 7 9 0x47c7d95d3ee7711222ab9471715d9296a21427e3f5d9993331ca4a8c8f9cc8c4d8fb26e2e21a8ba233b4388ba6d9e4351f16aae917a2c4448c574db1147ced56b90509ec674d91f53891a6c3cc7cbd24622f4f9aa1aa19c89ebec8fccc88a3f4b23e5e90d50ce4c23ed1f0ab9cc8ce6c3))
(br 135
(k 6 9 0x2ac236874fbd49993d7db0c4453b4384360b3b5589f14eab17a4ea7614eab1ea1dea2468b2ac7aa3e19d4f2b23e88bed873904153d53ced0e4ec86c15562fca6c1453cf5ea85)
(br 127
(k 5 7 0x8b92e9984bd144c9111bd7662bf2765154d9889745c4a8fb2d4994db1e734b)
(k 7 11 0x2accf19eb4d64c92d64e6b264bcc9c8de64c5c5f90d2f52e4285ec953d9c95522e63ca6bb2310e08786ced4e142cf7d839a1abf4f62f11087a5879c7eb22fc3e8da878889d8a725c6d79d649dc8e9a14b9da462fe23318693b4467ab92a63267609b9fa1e221466f06f519f43e4de648daa712e174c953cede626c55c1c5753226e669729e46f5))))))
(br 90
(br 156
(br 130
(k 6 11 0xb348c98a4659ae4c30cb2b6b6196558af35926b92f83e904af7c99e14e55c448515a2ad3b86a4cbd1314991e2f50ecb4493b32c5c8d6992bd6727)
(br 158
(k 6 8 0x18646cc367a631119610e898899e49d67171f66588933c43ace36ff1fe56c5c9ac47b2e4e1ac65bfcb959840b2c4489b4caf66323)
(k 7 11 0x9199f031175c9ff0d1666791113a8115ef92f43e4a79dc34ff8d84ed2b7cc3c2849b2bdf31b079ae4af8d8893e53b93c36b2871235c8fb6184cc5c7cabcb922eff8d8508fb750fb50b0c285f259abc9995a86ae64ea31fe4d8af15ecb29c9b919273fc4daf44d9ff0d44851bfd9eb1)))
(br 162
(br 129
(k 6 9 0x21c2e51eab1564ed474f50eb30b9558ab61c1c61972cf1660eac31ee0e22ca6d62ab8385f95a911564591e3dd26b967c748f85fab4b96791909b58c760ef3)
(br 147
(br 72
(k 6 8 0x2e454cf3a48f35cc1c23d5a2b5422228b15a815cb3c2c6ba5682d99687196ab4ea242fca74685d2fc8f2853af9)
(k 7 13 0x6594224c499cc874485a53a15d1241d262b59e818c8cb2cd922fca17cbfc0a347a3e7dab51221c518872328f4ebe50707995b3d42c31921e60e27c87325662044ea85f2af1072cccfb89f217e519b48ba773d1164999e146ab3cd12ad0f9828ab8b94b88a370227af310305089658ab21e77170fa408ab33d0a3cccf49c76d206d55a247989355c1c55acc5092655b3cf2b9))
(k 7 11 0x3248bae4f91362cc4ebe55e234875c8b906b57be5231b0b98b88bae61e3fe3645c47e22b91175cc3c7f821e634b2fe231bae845d730f22e88a771b9e83e9e467ae4c919ef78ea1445e5647c95d5e76122509125ca1c3fd424497241ccf3e53f48afc4ad3b5f8b39e90733cff1f2afa59e63673)))
(br 174
(br 129
(k 6 10 0xb91865cb3c2e6762acb333e4f1128e1ac8d99691938796189aafc2ac9933cee2bcf4f75cc8c15ecb26e4667863c8c1231b93b3d7e26c4c9732333def1d)
(br 147
(br 85
(k 6 9 0x4791147d1267b0c47abc358f22b4be2b59e46c8f32d127ca440792b6234b15aa39a92333cb38e844966cb2be7ab9)
(br 41
(k 6 9 0x19247d323249965bfc44b0c11ec911e99918ff325667cabc3c9322f88744857afdf29108788887658f321d5eb9)
(k 7 10 0x2cc5f95a59a6459b249883ed473161a245664a98be4989f224d9e59ae47c8b332d3210ea732c43acd9219e32d3b59cf57221c618f9578b343a64919f259b244753d479314388eb3d26b93082bcd653c8cb589329e36cf20a5fbe5223d2764466248e7a173119a8265462b4a14f8cb4591f232cc1ee58d24f2245325cb3e3b5b)))
(k 7 10 0x44488c8d174745092304990e6b50cccc2c321a45d239ea6224c9f99e858eae459a467c88fced1748c4993b43957315c8ab3e44ad424acfb5fcc5870f0b11e64621d6621cbf7c8874f57232523193173e45197e4ed1143ae6620b93266233c7f21d673d7f8990a742926b92c433d224c8cf24d7219e853cafe3b1b)))
(br 129
(k 7 9 0x49e0e9dc950d27693c4461893afe1a30caf24e5792783a44868af40956b99ec8c83966678b93593b1866b095bce0e9317248b3d7e2bc2867e3ccc983a6d621724dc8c6192655c1c41c8f488935cb3def1d)
(br 147
(k 7 11 0x112bd0ab5ecc42bd3a368917c8892457b250c344832d0e61a266215f2345c24ccb4097aff3e8659418399e79117a48ab5ea252241ccb166af15f055ccf4ac8899893d5c9113fc51a0b2329353ad92329953122988af9ec8d570d0915f8917b96210abf13b2855eb18c85892667afc8389367a843593eb33c859a7c7ba3ca724cab64853a049daac9e90d67a4d731d)
(k 6 10 0x21a48e7ab94741e687ac8bd15f173cc5193e43bfd3b9e84f676af2e69627e9da62bf22e79a4621dfe9dcf4193259d9fe444ff98d2ce64c4a0a773d1462e57e9ec750b1b))))))
(br 156
(br 78
(br 97
(k 7 11 0x2328fab53221d427b13d414992851e29cad26ca117d4626c5260aad11e99284f7231ee48cff51891bdc53a8cb629cab293058892343dea21c93a8c8ba46f7508a123d7a1e71f48e068909b2bca18ba220a747cac88bee1ef9)
(br 127
(k 6 9 0xfb0d6bd16245d239e8b32bc63a660acb146579662cd620a28ca54890999eacc8ba857a05f3e5424cd34b152d8f1b)
(br 122
(k 7 9 0x6b28d33232b426a88a248dbe556c70f64ed2e25caf1054cd74a79188723691a8c87c15f2c5063c6d0f20b27558879472725ca791acc16689284628874a91225c8750cccc225282a467ca4499a24de246cb2cd32bd)
(k 7 10 0x1dcad1e62473555a0ac703dc8d5ac507ca7d2a5091e0f6c532cee2850544af4495175e98e2c5ee9b28e46de62ccf98b862996871678ba5465ac495c16761f24a96225cf92ce0b3b12e7cbcc59c5c32e2e26755828204facb9ec8e4eaf))))
(br 66
(br 94
(k 7 11 0xfa448f76285193f334ac9c59d2a8284b31562256558f935a54b393abc598d616699658a31673d8dbfc87a3282821e22919273b24e6fa090548c8da3eff23e232a391d9c829ef3b12659c3d3224667a447f1570f1662fa8e2e1464dc8c5790e7b136890f79da5e66b9)
(br 92
(k 7 12 0xf7162879f48794fb39ee099ada9f2748c4ba4667cae0a29ccf2cc59c3c4b99ef746d743fc81a59670b38ba47058791f0a33786f4a9031721e51c8def4d22e236ff24f233d92e46d17678799ff1915665a67231165589765c5ece43d174466221e99236a72371759cf4888a720a225ee9321e879d8539f65b2367f678a0a771b79888a5c4ed56892969eacccf8b82260b333edff0d)
(k 7 9 0x1270faf511b7ca1a0f64b86b1f5f29965abc8c94b4d9ea18f3127b271468291b9ebfc46d4687bd532b303e93b86d9c3ea9a86d2d5e1f31b2cf230a78dd2cf77ab1432e7a4ed174161a14f0d27e919f55e16665cf47dc35feb1)))
(br 94
(br 130
(k 6 8 0x246c32473b246f512b98a7608f4f9572b1ef237ac3c266b6558b112e6b12335abd2a2670d23d5a0f73b0ad3d4f63d4d75b4ad8b27)
(br 123
(k 5 8 0x8bc3467850937337ca46c327a2a68bda61b27026d3262d0646f5)
(k 7 12 0x918a2af236939278baac4d863578f54f84fcccc345c45ecf5d288c352d2b07dbabd5423ccab1566f33c43df267b0c8dd2c4b86b57957671ea542259622e973e55e22eb9225562373329717206a5a56c350a1c3d9238192e1ec49e470322e972888ba54ad3150d5547ab12b63d55645d2365849d96ad9eb2387898a4f3714287246285f24bbd636a3)))
(br 86
(k 7 11 0x4ecf5236ff08f29d17559963fd8e47d86892be32c82a4e761eb1b7fa2e9720a4a9174157256c55a3cc732cc5938cb7f8629e45192a82a3d861ef1f32c7ba0a51b15eb232228b861c46062ad3b0c582cae4e4f4b12927f902a325636cf)
(br 134
(k 6 8 0x31c3dcada8d1224e8f24ea37cb0c799fe65ac43d93b45d2ec50ee4d8772068da1c55c9cf647c771569340d1215643cecf33fc5794265c5d2eb9)
(k 7 14 0x30e2281840a9deab9081ae47bb0e6a44467c5cf9a28af15eb91235783ca847dc3d8645d8a45d72246af2adeaa307b22523222cf9392333e06b1186579ea24d112bcf593c16ba1acc31279190367ac440e46888cb8bae67a7d0a719ea1618cf14682abd8a19e5794e8110f350679642ca1c889ae7a43c5982d75728d))))))
(br 72
(br 129
(k 6 8 0x3793b7dc75110f35897e222ab2223de3a8b3ed733f07d32c8e8fab95588b28294ab325799274752928f2b61c1c22e3a20ec35588b1f56225325256c33ed5a23a8b23ec323a88bed72cf)
(br 147
(br 92
(k 6 11 0x15f054445587abce3e8d865a1e2e2aa8719ef5889b446d11438af8291b445375f88ba7711bea3446e529da0a32caf8bcf48891133d1e7d8c31f73f33e3ead20e678cf2d88392ef333e6f1d)
(br 124
(k 5 5 0x156a1083a7542c32623593b7d88b29c61a7542bf)
(br 148
(k 6 10 0xbf17ec516b0a749c6d8a6d4f413b538c357afcb1629071866785d49afd431d1e6538bf7d8f346c65dae622acc344865bccc383a744458646cf3126fb9f8f345d2e30e0e52d1b4ed1730d9ead)
(k 7 12 0x2fe771d17f111fe79aa7071179d8ad88b3c4ee3a32e2e88a5c1f5624453a45d050db1156a248da569d9114594e2b5f627632d56619b4f3415124ecf34b8a732cc30c329cc557996f38391147c11a8ea9cd2c5079889058fab48ea859f591fe8b96955467a84a7a2e4ad867d9e63a0ada5b3c224cf29d7f3b15667b0c67c5e2349))))
(br 141
(k 7 11 0x107222948a144572cf1722747d57be427e839127c91d67a9d7e41d1717ea706d53a1d7273094a9d8a29ca122450ca57e12b29225621f28b843a9c6f94a3b6b25241e3a7ca4c7d8cf5388733e2f115ca14568ad5f9621431dac88f9f6ad2851208bafd425658b1d3c849a845d23422ab4629b495949f213d319027ca4c3ee528ed647d9378bc457297)
(k 6 10 0x11147c7cc5c2acb90f6c38f87db0c286ae21e22b932e2e7323e1f2b98b833d43292e63a8523a4ecfb888792e4cb1295cc462e9712b6191723f3b4ad722768bca4f92760daa7558ab8bae50b0f))))
(br 100
(k 6 11 0x45ca731c95559622c4ab81a6c23c9f25e4e49c8da5d62ff0e628453cc43ed4ef9938569ee06c30fa0d703618399eca79f8a706b8dc5d2e11e828f32706b0f27da5c6df2af)
(br 68
(k 6 11 0x2ac1f453a4a7c8a7c9de688aad8e27d66f50fb46d662846f12e99bec3793e43c9d7eff088bee1e4c48f09f23cabadc7c358f647a0ea19388fca450c1e06c3)
(k 7 10 0x11710b0f1661f6975fc6c6297e1e6af30d4e45c9f59c9c5f87a9f6bf498f94447aa2ca75588132cab15e41ccb5fa1e2e0fb4bafd4b18e599196587ca2c43bed7f277f8730a34ac35916bf7ca0f2712744495ca60f0361a8425d034d841d967d12f17578b4a328525ca49178c91965c9dfeb1)))))))))
(br 124
(br 138
(br 92
(br 121
(k 6 10 0xbd0b55792b4bca938a820fb194f64260d145fa2e12657c1424d5ebf538659b446d5e659274116aa113343d42c143d3c5e824e8250af632142b53045e982a3a48af2f67b27)
(k 7 13 0x7fc6493cf414685146bd32cde61c8c5e996306928cccc1ed5e50851d04a15ec4c4b5828885ec9c5eccec2fb236304fa1528729df60b543c6ccb508c14785a8da658855e8c361445210fa23e5ac12c91714ecf30c93226889828f1827d0cf264a7468cf3e97aa10bdb0a228297efb17a21cf73698288a42c533cac8b92b1424dd46fb6195665855abc8c942bd32ed64f6230f))
(br 80
(br 137
(br 163
(k 7 11 0x1ed820b612d8e518f773928c1a4a3426d9e4bca34383aa3d8621c9b30caf3da745ce9627c6099d36087519d44399e6763897db4539834d8c867dac6199e43a8c609ee927d0831fc875183a93e9b092becf22747935b0d1e3ec4797ec326c309f4f6bd)
(k 6 11 0x13307d338f621cc32e67d3288708763bfc47887518cec3448ff25e0b67519dfe1d59ec7246f74dce453d8691c3c21ca767849d869d534bd47853b0c29cfacf3383e87d5aa9e5f2b))
(br 127
(k 6 9 0x3ec92ccc618cb5a9499988ca8c93afdf67517a274bd1367d5189b4864a1fca5a2e99a8c43a672f86ce43f96a2f47f3c87f304c50fabd2d65e2334d9088d96d212d57e9f)
(br 97
(k 7 11 0xb55f9ef2d29a26c91b1e4a52cbf3de927d25621c9ba589b7b87d1e57ebd091d15214ce8e4661e7b24617b479589f0f25acae4e2f44ad7a4ec9c358c72d5f699a1e1369d16a3caf65687aca3c3ee3252cacbee4a06b26e4b233ee721f71987a8c4398e45d0f5f80ba874cd21a3caeb2297491567d9730d26ba5a43251f61ae971929658443d656a90cae4ef3)
(k 5 7 0x2acfb230cb9590f4ad7f170f61ede63ce32242c59597e45cab43c86a7c6096a62bcd4b27))))
(br 98
(k 7 10 0x111256a38fa51c5593e7d5ec4c28df6294a9658c11174ddf711222bd10e185464c952cb4fbfc408ab07d51a64a95e8528f7558614e54689112958511967aa988b0c3ccf251493a9e8994d3da087b32e424f52b8889f3cc79afc3e94e619618b8a779cad02af)
(br 134
(k 6 8 0x43cf32d42ac7ba7cc3a0af430ca5a0aa4618f35287fa4c8dabd6a8113e798ff2965a2267fa6d7ac1)
(br 140
(k 6 12 0x6597a8908d9e6a55f8a52a59629c995784289f3c93a31d53132bc7dbfd7a7109d29a799f55e65c8496849df6c3498a70b5a6921799f55e8107d226a74286399e9b1f57ac1)
(k 7 10 0x44496841cb479294a988b0c2956654b2c26e2661859c5c7fbed11a2861444fabd0fe538af32e4226d2b07f4daf5823fc5798ea511e7d9e644d7a4b4af59aa426d7ac138827e267faf44999613f1330d7b4107da7d2b6185197f477fc451325))))))
(br 123
(br 137
(br 156
(k 7 9 0x1f433e1a55b1c4e92a29cfa86b0c4a89b22e9da9e1ac118660861a766a2ac4eb0c4d8fa4eb064a252c13261aa122e558a721aa99d860a9c889113250aab3e85391155a1486a8586c50914a848a6e1a4458a0a391c9448c3542bd)
(k 7 11 0x44488b246194b95a1e64a84275425e9110bf4ea8447942bd93a4430e624458a222ab64864aacc350864cf5228513d14325a38a11430d4c61ea926a2748890a892775d98854a6c48cac33c9f21eba95a864a43e1ab527a29a23e7ab92865212b3253aa1256c59a9270d62fc5fa84f64dd1c9393b13aa1b4cae4a4cd2743cc986b043e98a43d722e4c5548b93162224a9d21e1374792d754321))
(br 92
(k 7 13 0x4da430727b1725a2a67b1127a9693d8b891a5e4bdb52d08ba368a90a5b3d8885152da4a63174860a49e1a9128a9693d5352d90896ad42a66262c860a0a148d14abcb62f2b13d8b93d88888a2e9730c45d1141d0aab969052631725b110aba5829aae4f0d5a86d18b314f642c9095a4cc32d839a44b50dea913bae93da2a151617a88cf49e842a3ca73b06294c8f54cad560859da4c1fc8f9daad970f)
(br 97
(k 6 10 0x284c543424aa1314cf171314d9318ba1e2a493936a38692725aa983ccc9886728e4a879615249cc94c54c60a26c2850f324f651aac489125098abd8886290f50a2c524774f52d64aac54a6e0f23)
(br 82
(k 7 11 0x91d15210ab0c955c8e632d156192ab91864aae4e4b4c50c24e8b54498b250a76498b3d9dc441163dc8cab2ba96cec2ae76cb98c3c276c12fe4a136b52fe620875ac9542514a127b116293d3146296a5fcc5971725a27c8b956c99390f18a5a982c921e4f48964cb6770d)
(k 6 8 0x838bd8bcf45a97a5fc945a9115fcc452e4a5252d4962e2f52d83a844e4a15e97e29d822256b0d2464450d54841d9e49a757e4ac2ad12852a56a9b)))))
(br 103
(br 144
(br 122
(k 6 9 0x89ae4c513214f1341d8248cf4828599434b83cb44ac5c96655d2e0e1327914e91186268d1565f89fc154e20e8b12243a9c959e6c350829e26832269f6293b14e4cc4d669d)
(br 92
(k 6 10 0x1371116aa125b3327a8ccec276a99ec4c13c6749d824446d4b89e9742354e61837975266754824d532d5acac96824e372daa9119ea442860ef3)
(k 7 11 0x1669d1864ed114d966a90da5a896a6cb3549312cd3b190b31564ad073cd52c39683cd52c33b8c349a542a5fe2a50544586c5048c4cff4688b9334a60ec32964192555522ff9687b106ff22e2a64a9b0f683906959e6c311341e6a41e5a3fd474cc93c1c51e971392a453aa1)))
(br 150
(br 92
(k 6 8 0x30441d371716a7dc4441d422a4a5952b5988aaa7b17608c31b45fad6232b09b2ae0e978c32dafb8888b89b9b897439175fd563691)
(k 7 12 0x13124a4c62e9522e41e4aa10895e8833cd3a23628e2ebd2fd2211744a44b331d529b02a4b544c444ab0452cfb26e8ea13a87dacc5fad45994b5aa850617a952228ba360618dd557ea148bfc5497e1f686a62a904e96b3130afd1222e184814e953310a38ba448ba1a8cb052a43495c444cd530726648a548ba32a312b3cd6a45d0748afd42c313240922435422ad1943582f5))
(br 141
(k 7 12 0x1553cc4f9e6262b927cf354849d42bf1123e9314a9654447dca444e532550af4469420932e97b29aaae52345043a86567f8bf2628926a2fd1392a8522131a6cacf35cad444e5224f134f888c4d27173459590d79b042f5652753652dfe4c42ccbd2d662892544a93644c344298288b1421e4aa6a1a49cab29e5621c33922c729d1206b12d6aa7156c73b8c74da862739)
(br 156
(k 5 8 0x60bd6670d18a8894218a4ea8491156c17ac4c4997a62862b05eb05)
(k 7 12 0x1112222273161a7c2264a9ea44f320a888a98c93144481186a94f93128498aa6560bd54c65e612ac32fc9892a27cfabd1ea2f62e88a0ab928e95a8523451428883ea448b8a5a2c6b83a26a1928a12f450d36321124ea444493b2b98a1ab52223d492a7a91b188b1ea24aa13d4f713445051ea5e94319a3892a3288a3c88a0ea1222c52268298b3d958f5285e6c1)))))
(br 98
(br 144
(br 158
(k 6 10 0x32caf1171747d5793b3fd96a50559f532f50a50a529ca391939559f5eac113b3b8872555e3fc9f65888b0cff4ed26a922243d265784193f1341c95a7655c3dea14a3ec449314a3eabd929d)
(k 7 11 0x5794264d15050ff57a7622e2850f451f42bd0764a968f2515e53d45879054f81e4a63da1c994168e20c9f41666f513a24c4ea84cb7f92b2858603260f61549b49593e64a747d5782575512ec95790f325966d5cd3464a0a14aa113b92abc3fd2315e52cee8e99b2e2e8784eafc5597eaf89827e470512652a4632e8f0f2829aa76276722aa9f998439326713a7ba3c4deb5d))
(br 96
(k 7 10 0x10520b5d1473d10e7ace44f5572b050a231343886a854a41486a0a6d266a37aa7c4f62e82bcc439ea22e8710e89aae563fc50a944393299bd53e2e453bd5e71b13b439112854a146f30b39da1c88a524467aab5c813f1399cd493d04459569589d9e68b2ae4f3d2262760a9ece5eb0f)
(br 84
(k 7 10 0x988c99ec5c509314fc4c2853164c34257311933d8b898cac50a629f1eac98989f32623451254c457cf62e2849eabc50af4f5898f5889291425a53e16d935b1429893b7acce1b3919279892a628894c4f9e6a7a29334ec99a9689abc5393199bd6731b222286520f551b2e622f46190ea12830d0bda286f21ebb3189851c93579865cd048697a4ecc60a12bab996ae8c3246f59ccc47a923a2c467b0f)
(k 7 9 0x26240a229f22ef313189a22c911164c6c55cf598898afd3d88c3c8ba1a9e90d146257319ec3d862b64467b0f10246d2f50c35ea11264cc42ad13110875395e8114e57a9a86853d3461c35eaa18987ac147a8f55395e811868785794f2b3d626a112b899867a8c99ec453b39))))
(br 148
(br 73
(k 7 11 0xfb3ce5b190911eaf3968a1061a864e919cc351b17e0fba2afd4a1529514f0d5789ccac2a52a5f942fb6193d1052fe7617e8d1747daf498cf68a911078293d20f053790579aa5730f20e5092b0da4e8bf488c332d522fc4eb0d43077a8539748d20e87aa57321)
(br 83
(k 7 12 0x1eaf343ca110555850c3c41d1b43c9d7e13d93a35721494ea7b2761a445089d61ce41f70f438579eaf3638276269ed1d2361aa4578af5c9424f5eb2124e0956194b1929a9eae50d428a527ab914b0d9d848d869d18652c3542c1)
(k 7 11 0x30ca5495310f343e6248a24262915e891609072468ccb460af44f522af61a54988bf2ce422fd22132bf798898a983c8586f51e643c95a1eab0fb5fbce6a2627aafc7b1f6136bd2fcaf3d4ba87a3895c1c55c5d0f125579eaf39188326ca323c44d1e691ec49d2183a2687cd4518f64ae0e87c8d86a1)))
(br 153
(br 83
(br 144
(k 6 10 0x1054c4b94644c5195a98616b055ca4c1c46196a24e59649f64a2747d8c86d2347d4f572af11341e9a3cc49e328730d3aa1061c4eba9e88cbcc7d284c720e79b0d3af5)
(br 96
(k 6 9 0x10d1134157221f3d8c85293e2950f3b86a14a6892a328730d3a4ed2730d1386a8430c9f89821d429d4f61e8c94d4f49d828c312a82a7c9389f325398da1c8dbce1af5)
(k 7 10 0x284c3061c4d05ae8c3262b99e8f527ac927a86b0e7291089a85921ac9b61a744ed1b439e6434af26c1ade6f563846e768723286a0a9320a86bcd7212c9b20a8c9ad0d61aa48c913415195c843a0a8510e5360a93988912275712f93a4c40922af10e2628982cee1a49ca321e83a3286a1c45d3b4390d4fc4d42b5)))
(br 80
(k 7 10 0x43c4c3fe2f2d13643887a1d6a26d135e92145d1325696c3d8731043a6e2624c9b1e6af121958c154b0e0f250c9438bd30536087af68b271e6c725664a1e79a1d8632443ad49aa8a96b0d5f191520ba7fa1d824e57a24307087a3c4c98c3d86f5)
(k 6 9 0x7130553251022bc972a64221583191863256a1e6a92457b3117a2a586465053cd82f50f51193d49ea44d6af61893883c965a9c917414a5cb662915e88518649e4a26cc38caf423d5251bd58295)))
(k 7 11 0x619929d15e3ed865caa47da2e838af82a1a910917d90a41d052770d7ab0410a7acc511057bcd93394887acc430e73114e8c31bd5225629676854445490a9ca4e1f46190e8f95bd5830f20e7989b0c34a9723ecad5e1531388861cac3389918d462566f2ae0f2324e87bcdea126673ce7721)))))))
(br 136
(br 138
(br 92
(br 135
(k 5 6 0xfb48c147317dc5c48e7a95aac17f317d841d2653d6656c3)
(br 86
(k 6 11 0x96bdca34842aca325c9b8b98611e757d83fdf69723c7ba6e8b917839f67f459e453a3e4794528df6a914e518a74592b498a7156a324c9b8f8c324ccf7d8cf0daab1499b9d51eb5)
(br 142
(k 6 10 0x932ac7f895a4ebe41cf75592b67a2ca706d4d8795087b9fca7559232432b67b0c2fdfe6193711f4767bec0be23c5fafa4cea41c459365391ef75587d90719ca795a2c95a0e4de3633a4c3aa3d9eb5)
(k 7 10 0x107539294b62f6d5245392347d6a8b8cb136b57fcf45191e94a5afb05199c794487d8597b8ff6d46a5a12e559371730d7a1ff1718ac32d4539672ce2e2d5fe759ece421d8657433b0e421528729c4394782a4c439274592747926cf1d56b2b))))
(br 80
(br 127
(k 7 12 0x7f33ca9c94b192fa992d4d531a585ea7c0f26345cbd9ba4aadb4a243ee6e25e90ab497c76c24bcfb9288727c97c7662a911b52d37390f260a4a26f03458ad15b3946e2e04e99e7956d2d861823c9f49d0794faf51d2fdf749)
(br 97
(k 7 10 0x51e6369292b4afc476932121f5915613ebdad833d251d4d84da0c3c96a9f137458f6ada5bdc958839eead21f59928f721c339f49d26ead28e9fc76930311e112b551431e5687d650e0a9cc62e2b49b9b99c7b7b97e2b262c3cad47546fb)
(k 6 12 0x27e92b52472541c4fa1e2d65616b2b13e5abdc5e8bf2c47f3de2e20d9e1fcbf2c4f74fbed37310795695f270632accf4594e26c26dee9f33d6a17e7ba7ca3b3df71d)))
(br 84
(br 86
(k 6 9 0xa722c4999efb22eaf0c79289b5a92512e5acf4a2a6c929a5f645bfc4d90533cf61ec8b62841c95f6c3)
(k 7 12 0xaf3fc27e6251dfe9b05390e4968afb6188b3ecc328cb510e3ed3f257f843d564fb2c4990e22efb9c87d98e5aa1e56304bd4fa6c2d50e21d4b4193eff2564ad0e1b53e28d0521d4ec398a2425b274754a45d5e13f1710e2953e4f63afb7f895a2caf21c43ca34290ea713e8911621df60d30595a0d86c5))
(k 7 13 0x7d3140f28b56c9c3c89b33df662c7419e694a48952892af49d112b54dcc42f6629283ecf3374955a3ec0cb6b8ba0a5ea7d1d09b8ba4a41516ad24a46d2513e4d9f48b569e69226c5ea241e62e7dab672ff0a761a924ad0f13629cb33998895a1cab04d2f4fe9f0bd338874193e1949ec154ec32722f53eff44859256693fd8ac1))))
(br 123
(br 92
(br 125
(k 6 10 0x8ea624755260d7456cc125c56e76899fc4c65e8ba8e1a25ccf8ece4294895a897488c360826d7a912b497a6f1d678234c943eba8998d145867e30eb6134899891d2a4569b456ad447a459f2d)
(br 97
(k 7 9 0xa315281a264e452b3d13ada2c15a649de0e1231d10ec94b6261dc324ef070853fa8e46ab2722b65a4748eaa494913399192341d2f81a6c2454e55897a4448ece50a62674d844ab452b244487d67ce5174b)
(br 139
(k 5 8 0x304cf1564dc8c14d2e4c4cf459564c5364e5973b131295164e4cf4d89128d5713)
(br 90
(k 7 10 0x26c9132486a7a659373b089113319da4c9690d22ca948854cf61e09e41d0b3d12744a0f0d21a969b59249c3bc8c89a4f0724223e8a969b55a24623e0e758eaac15a8eced2623c90a5a910eb1d06d47ab556cf)
(k 7 11 0x25ca324c22672294971b64251c86ce50f60aac139a5cbc52a1e9cced0e41d4b2b73b1123692e47ab72306d64a3a9cc4d5627aa548ccf19e51a1e85091aaccf909b49c95a8e9318791d67aa6ba8b2929889110d3046d4886d64a1f3b439234ec85039c1cb2368599c89790a441b52287b0556a7)))))
(br 100
(br 97
(k 7 11 0x4893aab0a97a9574b1824bd12fb13e52cfb5390a4e83ed247d8f70d3d58223a651ec3dc1cf55483b9ec90a5b0755a8413b457d94b297132475b4581ed3a5aa248b55ab427d3a52c9f52891a967da4441cd67da754e0f652a2c459f61f73f44cf68754896a1421cf6224a683a7443aa556c5)
(k 7 12 0x4c453b145aa2f0d0c54f94e031a7d8ab12d49893d49a9e761f4a7285571d0c1244875385496b311125088962a44485455895a5a9f53e4345493ac528429d429110e48c7b2253e47886a7a61539f5571312d4489f9292c6775d14f072261a0c2b50fac10875ab2e7a13d53c849eaa58a27a5388b4f62f2156a944e4c1558a9458ab2d7452baa90da4ed0e24f0d1f4aea4e6d55b054ef5))
(br 84
(br 122
(k 5 8 0x28d366594b0f73b6389b60c946389f60a9c1ec82a2c90a6cab918569b4568899cb1e96c3)
(br 97
(k 7 11 0x52c60bec98a3a4f53915667c761a9b1220da9f929398689f0ba4ece6624e497bed4e891068383dd1c5e93b4911a4ea0c4ea5b079289109128d13398689d8ea846399e4a50d27d164a47b41d2311d50a1acf4d84b6b26d22496a3acf7dab428d9e28d3e2450f438439ec558fb2ad3e0baa343d0e8908748946cf9c87b20621e268b2ae42c5)
(k 7 10 0x5a8cb44c950d0899692d9eb144b51224a8bcb58a4b49106d6096a9f13b8b8c77dce53731062cb45256a8bc3425acf5a6765a6972548c9c9e97a4f58a31450a4325a393d13b43c3443b1672036bed9e9b56c4c388839d5425683d87b459f69f1f6cf6287db154a126c7126b51f6bd16aab12f7db3d371d)))
(br 96
(br 122
(k 6 7 0x28c51a1ca38c59ca1eab07d5087d27d372510d43e764f89f43c4ea1a435133955a9c2ad12226724e53652c8693a5ece542c3)
(br 97
(k 6 9 0x912727d16b41d56415f689125a3a7223e7da7c5593f3124b03449631473986a6c9a93927d35a488d13683a74b4a1e4faf64a2d28927c20e521eca344ce61aa1)
(k 7 11 0x2ad313145ec943d8a755c344e5562d54227739538a5c5ca5a9cfb18a1f69d2f543471f62770d53ce5220f67da8cab0c5558ab53ce4fb130bf9298a86a7aa521a4f427c94869129f27a29ccf1471786ce62619e14e5911e6d55a4444a7c9d8cf7d89dcbc6755ca38bce6629b)))
(br 88
(k 7 12 0x13129226e63170a526cf32523e207253e917207255685ed058a9111d4d94909f5f89f4d9e4fa9895d14a4dc75420794d94a67c761a2f50d44ad440e4a26e1a123253150d07b33e4a1ec8b52ab64e12e8189740d37498e9470c5a3c9c67c0e272113e558a36788943825cca43512c50cf8b9f6ad488cf1f71d19e25d230d07d4ecc53739)
(br 90
(k 5 8 0xa521acf0c3838ad4759f491164d8c38394a26a4ecfb8ed250d679e44b5062f50d48a1e30d5a89)
(br 156
(k 6 10 0xa755b1c7ab147aa2ebd1292f4ab9185ea44873d81ed22bd17aa2d253117a42bd421ca34bc51a5f5b48c35120489ed7a86a249b14b89a46f507b4e83dc4d493cab59ec3)
(br 144
(k 6 8 0x67a4681b1c48b1422c7b23a9b9187b8989b32c929ee76bf0cfa3a4e1571d2935d91849d2f8ed24a4d1e06c3)
(br 150
(k 6 11 0x8b252bf252c313620c2ad1344a52ad61a7422615a599d93b8697a899293144e2e33c8b87b67afcbd7d81dcf69a9598683d8ef3f0f7135ea2486ca58691)
(k 7 11 0xbf1f6bd23a4187b2ad173ec7d56da42b5f6791071e63a8783d93c730b233d027956b0c2758612667987290f689568bf31462a4a98a0ec32c830cfa56a24c515b299a8bf30c7d27419ec34e83dafd8b1d1265599e8b87319f0361ab69212792a25170cf8192efb07b628a5ab72740d122972594b0d7a91))))))))))
(br 103
(br 144
(br 92
(k 7 9 0x24695c750d1ea868b125e566d15a2b52e27a9b4892d1ff3d45c5c3a91d434ad5491d554da0eb552850548a9c1e46d9586d27a798e8792a4935686d2b522c311d2b4a5d6d1f3a8aacb4adb2859a1a8b0d68fa4e7ab5)
(br 80
(k 7 9 0x23b2b2770d3d4489034e8c2245532528e7fc5c1a5ea272f58ea1aa720e86907488795290d15b392a5feb525241cc55489f4e61a184c556e3a1033d8ee911133daa4949e55a20438a2c41e5687256a5a0c41e26819ed3ac3)
(k 7 11 0x29415d2ca95160b29d6197e2754ef51225289153b1417e53a1c8ea6c5aa961a294916284893925d3717122a756ac427536598a713e8ea6e1a2444388b528774f5232545c9e88b2460e0e28b9588b27d1d244eec3628931469126c4990d4db0d5aa9)))
(br 150
(br 92
(k 7 11 0x1d52b2451d1b44d92e314911b517170a111643aa4ce5694b2ac9b124328da8b18aa148b0c8ea8a6095223c9b25c95a1cda12647aa447ab49b25ca392ebf08954a1d22fb043966a51265990ea933843926a93a8ab2a5221f69322682a3d5ab5)
(br 84
(k 7 10 0x10d284b314256ad49d89b2945095a1ad8a91a5851d0f2744e572509f2f5362ae9b295662958b17083cc5128690d5691d12b43a2707508ab0d68b256a5c958ac31664490511f13569478e84f1374992e6b0ff2d92b368772252263a1d8afb)
(br 96
(k 6 10 0xa510a52c34bf051e6286c5cc33ed36890a3a2519928a53fd6a28d298b8bf7d886a245708748c1c7da968361a842ad12146912962e295f6c5)
(k 7 10 0xbf52c5c295125fbec94a72c30619284dbfe2e14b8997e9b17e877d893c4c8120d869d0bd929298b93920e52e272927294cd456d0344a52bd61889ab44bd12bd14744a52bf7da4421d2b186ad0bd98d1d124367252c41a943ee7281883a5b0c1074b7da1e32b5))))
(br 129
(br 90
(k 6 10 0x89464b911e24c8f5cab4465352aabd57447a0f1d5091d5c92f24f051063b85c96d1f1356d1c18646d2b5cd5cee438a5d160f3d)
(k 7 10 0x434c128495a7a608b148ae45484fda4c70fa9160c9433a8e638a513954a1c63a46262265893954d1e3a12339056ca52ea3d1572fb083aac838ad0f6bd94a8522244ad04eab6268c90d94a8672474fb11d35b1494a847d93ead0919e91221b2950882a24776289f56ce5522949112241d2ba3a8582c3))
(br 141
(k 7 11 0x54a72ff0875088ea729b21d5221d82a713d5295a8e8a721c4f52643ae6722b53111d5095a5cd553d7fad46096a2d53e304b131cb99c93d48848a9cc712218c6b5a98f3989856a7b397fa3a2449f09ece5124758a56aa448a3a26d5ab90b32e4899229d9c95a8ea868afb)
(k 7 12 0x1f4ad0c356a84628a75685fa744ed7f1d2b461af5423d5055ca4414ef5508f520b575c93a4acad08ea850553bd5233922e43495ab58604393e8961af51d22e53986ada2886a3a6521a894acadaeaa492a564d450b0eb62746d1494e895a24b936bd6ba30d7a5255b4ee1ac117ea58bd15a6d828ad292a2d6e0e272284b14f8ab56d6e1ab5)))))
(br 98
(br 96
(k 7 12 0x27aa9244a5112f514b4ac594ed0e28e5955ae4439fe1730f559f42ac4868e8710e9f89854a1c95aac9f5285f9474fcedff252b649e9695a360a97aa753d2730d9d93d2a48da4f0d3d53e13e9d1f4a53d43aa1eb955a9c9489f1f441eaa878994a29c971665192d4f50d45a1c4f483cb4ea87aad7246dff171723d8a3ce481952a54f85fcb5fefb)
(br 84
(br 150
(k 7 9 0x9327cab2568994783a1c56e0a1dc9f5591341d0ec310e918c324cab256a5a1e0e3fc2be0f4b31e8f251462ad0e296872b8c33fd1315ea535a5210f07a3c5c6389e1ecc326e935189735828e7e9307fcf67f470d63b8c34ed1344d6d0efb)
(k 7 11 0x324bd4741ee2651ab42b429487aa9933d7dc6c10efb9ec3c24c9f7d8838ee6b61c0c46cb353a2e2e4877d83b90e7b20a4153e4350f43a25873921a44e7a082a5e76930f54f56683a1d4e15e4f50e15a7b48cfca515a9ec1e4a2b421ccb27dff3d8b8ab0913b90e7b0a3ab6773dc8c3d9064fa94489260f74756d164353d43c1d8721))
(br 144
(k 7 11 0x10321b39081cb50d61ca45390761a748690314e8bce52948ac42aa7d5693b45d2d13b539870d528a51570720f170ab83a9c9194a21cf621e0ec34e84fd07929078b92752c35c0d86af24a8bac44ed238686b83a9d22c9045a1d4a5194e3252e45c51b0c83a9c8ba5d22b9)
(br 150
(k 7 11 0x9117b2511394c5c56e267f894afd4afb10e5587b9c89d214bd0358e6bd4890b5b44886a14818777da4652c310544c919288711383abc35a9491a0e918b90544d4b20f3506b52c34959135295a559b586c91222aca322c4b946918b8ab28c43946916188715b48a5df6b9)
(k 7 10 0x5397ec314e3fdf649d876922e619f681b2453a2e14e73172977d8fb0fb5f9ce1e2772513ea730d1717261af64e0d65fbec52a0e22d7ec381a448b98614e43c4cc31125992eb97d85ca9cc37a8f514e4395e15a7b2929aa2586c94e91717a869f617a9f8b8bd61a244fdf640d867b11b539f68ba5d2339)))))
(br 143
(br 144
(k 7 11 0xc912eb9093ced4a0c293a7d6660ac49d89b2756626d8325136306762b4b95589da95262ccc17fad42cc4db05ff17054bd43dab4a14eb0c9d8975693b2ccc15c8c309746d224993f3b868a90dab909155b05eaa7)
(br 135
(k 5 7 0x27d4afb30c14ec37da8c27c7b9dac42b55e182a77a8b529d724ad8705)
(k 7 11 0xc97aa44c113b5489f60c949d9053053e1629121ac155a9c15d44c16764ed3e1633b23224512569730555ad49da4a2cc47926cb5abfc21ac115a9d0ee538ad156c94793e89a5a56c30ff9c8ab12eff6089dce44fb0425e912ad72574a96489f60bd54e1633b24c52a7c32662324932ba5eac6aa9ebfd6a25c4d97a89a7c5157a224ad63bfdf71b)))
(br 148
(br 97
(k 7 9 0x5094a6b28a9b27290cac878ad9c83ba446d96836a1d52fb0c14e61a15228cda60bee1e1230d095c3d22ad21a54a3443d5a869b642a714e49d0343c8194ec9449ea1ed275143d9f6a956843848a1d8291c0cf510fa29553d64210facc0d1396c1d429d)
(k 7 11 0x284ad0b92b60644d030c92b4af2786ac486a622b54a40d7293089b0464d16072522644e422730d58c5c5c8f631cc9226a1272b1438123455fa943c82b8a343cfd3128a9da5d2254ae526fb1ea64aba2aa912a55a10ec909121d92c11569dab7398694506d5ca1c98c5c648a19c952f58d87d982a52bc3ec9ece5226089ea1d52b9878ab2e455a0ead0ad5c942f5226919392bac99dc3642a7))
(br 158
(br 83
(k 7 10 0x25e872ad1708789a3a324c17a9d45a9833b122428c90872ad0ab95a842ae4b19c861ce49d90e61a158230c41c8f959f68da1cb154c3c435829c88da26246770d64855a2e9da5c13d4a0e6ab59ad425d023e8eac15c86098659bd4918c19dc355321)
(k 7 10 0x21e624487721e1ab526215caacc5ff1712e4e513439fe3fe2efb0fb9c9230a959c968a1231360843a944388789b05075ac0c4ed4a32d5e22f395cc3c20f031fec93e8c959891294608b3cecf21ff5d649f441dfe30676b586825e7655a2e7f9e44d92e4eb255a20e932443fc59c0d072ba973ca2c26c8b839224bc5d7321))
(k 7 10 0x2f492cec15a6d306aa0db194956698c142f6629d8498f71d7dc3c574fa2751d508a70db5d5c90704fa728b1ee262cca49675d49676ff56c848c9229098251482a8aad0b92cd571d256416935d4587d32ca15a913475f703))))))))
(br 122
(br 96
(br 123
(k 7 13 0x1372141c26ca14ee721ad930d07f244a389a1e4ac9b192ab2722574d259870f9882acfb3913d275323e987032564d8a0cad570743e432304fc8d0f324a293229d9254cf48792b43e469d4366213e55cac29cc32664ca6e7a266c51528f29cc326d3a2ce9b1328f5ec8c4ee670d9c87531499a770d14e18a6f30ca79c93f548c54ca764305)
(br 103
(br 144
(k 7 12 0x20a7514e52b14418b94092a40c974c8b9284ea2e49962cb4538294b945933238385ca2cc32469981cf49d853cbc3cc8d3e0b99ea2cc309b22e46204a59da9de70d0ab29c284d23989e8b265278386194f238989cb1d2718aab08e8f91f34a9e0a132c5286069d)
(k 6 9 0x13655c8c55c9c44a4f0524e79c344898e14630d8f2d899353ccff8693349499a9c929861ad4f132670d82ce479a2651cf37f85ea5b4712351ce44ecac29e0af3938a3aae5b1566d31e0719))
(br 98
(k 7 11 0x4b496c1c4f9e70d1fe4f854a9c2fd32ff79c6c828f34153221c43c15530f13d8788b21d238993327645a7c5594646d4ef386863cbc63d1c117474f92d79896d1d570f09745a6653c8c9389f09f93a9d030d82ce410ea79d849d0e9da390543454a0629c8b86a7e5e1d43aa1f5b10543d4f2b20a5184ea660e8b1229c9ec1f5323f92e53aac549329f9185c953331f44ea65ff21)
(br 83
(k 7 12 0x3ac8cf390c1c988a6cc5e70f087cc52136893cc51924f214ec1427e421129f9c92724e8764890a7cc991887a1cc31129f262c98291b1169c8a54b9532179c34147314e4f387864aacf32630f13b2182828de73925e9d8a579c861b1f04f9930d46c30cab26a99324a9919e70f9890f416724350f46c1d55227533070fa5ca1e102b986bce433d)
(k 7 12 0xab21e2f45989b4f95661cb60b3113b8698613e6195651c3e46186a0c35e61332f1374b28c5e8a34cc4dff392068788697af31369f998571467731d87191051564fc847fce64a15c43c838ca72c7618284bf48e1e7fcc45492e1e697155979e691aa60e2a6272110e4f8a321cbf87c6449d4630c8726d5218ea32a49b9c8a9909278cc16669d)))))
(br 100
(br 84
(k 7 12 0xf34bc4b6630511b4ce0e2860682ca444c972ce7243d051353d988933cc8746e52a712d488a725ac350825e1a9112f868619ee26a19c853c6c46c79cce1a87a1c1b65b0598b142866618ea1618c710d4ba46910f643e46a19c8998d66194e62c746d0c391c1c9da6661c3429e7691c3e62f7)
(br 72
(k 7 11 0x2527baac13d79cc61e82a9c5789544d564166212f86a0a9394898844c4d0d40c474df07a0aadee62cb4869364143eb155e12a48c7d31e271f0ba23ca12563a4151d3ea1af7558ae9f491c741f5130f0fa2ae471312f3ccba2acf34bc354f39)
(k 6 11 0x43d72285131f1428788ea8626c5156f70e212f81a1e89d0533050aacee1428963b0e3e41c870b32bcab8daaba0c4d8a0309866da0942b918a83862a2c628c583b0ce230d0750aadef2d)))
(br 92
(br 144
(br 103
(k 7 10 0x142930962b4f69720e4ba6c1d4f346825e66f3868a525c3152f3314f4ad37acd763a8b14a9489b2ad1a2949b20e81a52a18e89526d5ac304ba275d9585393b22d2f0d79839a6c86a5d5a2549921a970d659a1a8b8e9b42b5264b8974d846c0d0726cab4590313707157134c91d2b51341d4e91)
(br 83
(k 6 10 0x3147991b499564ecf340c3448cf386c1c24e0a2530d7989eb144a6929ec360e2768759aa4186a98ea0e3ce1e0839d667230c33a90f2f4ec918ea8eca445a761d6828f88711a7522d3b94bce1a6d)
(k 7 11 0x79a5d0316999a064cde70d28e79861a9f1d50899bce1b0718656c1e682986b7332652e2a54b1f21a9d897a9465a57074988ea9507558829ac83aae4623a97a948188ea6d53071165591d359432361bdc11d7f9ed2e28eff43848d22a3105919fe972acde10f3b20e4350f2f0ee4b8a337c8c48ce24a450d04f243cf72bb4736aad164c8a3294519b449887a570743aa586c5)))
(k 7 10 0x89c74539270d23a33e2629d3586a840954352661a088b30d432d10d1ee49cccc329d42a92261ef41839134591f19f13143075384cc0c918a767c4c29e6a378a72b73349c36722276112691d0489a0f3396a4413330e3e85266a949897a670d266a95399f19))
(br 84
(br 144
(br 98
(k 7 10 0x1294144f90f2f1264f94a4150f3b13f2304190f2d2688710e9f4e8919fe9727d5a9913f82a0e20a9f21e7621d0541e5e2bc415966f27e4627c870ea6f265ff3320e41c4ad270597836a4c59a1e7627e46a71053fcf63fc36c16624a52f5289922e4610e6b10e7b10eab25e51d233ba2e0ec3)
(k 7 12 0x267070af4c89715f0799a74f712651d3b20f2f7b8cb14a509966110541d26f70ad378439426b1ec49b2cc29d999294150713b4a61a1ae0ef353b1c8290304728657079489ea1c838f6c7116498c70f645c1e668fab49b18e3cc31d2691ca60ea14e90707b1dd2a435364fd431d20e81cbc26e7f050774d943237b90f16b4be1b3f11b2312951d334f4d648d0d4dc1d4ec3))
(k 5 8 0x43bcd134141430361931186a149ca41dc2b4f6498ff44b1d871f186a7))
(k 6 8 0x30c9329c86b3c2cd9e99881b3cfa17f3317ecf458cf43d4e29cc74cc81ca43fe5a4845398f139c8c781b3d869d)))))
(br 130
(br 96
(br 92
(k 7 11 0x43d0d21acf21e86bdc9e82150f0f10ef386879c3c51d561230d53c858a256a70b64da1c47a624c52162a1aab7bcec254879e681266ae9767a3cc55c3c7ba1f291664b93721468f386c7c25d1a187295063e132ab10ec37b85aaad9e3ec9915667ce4869332162c0c87a52204a98a89ca1eb30ca3a890a649aa30438ef471be1e484eaab62881254a90b6914a431657212be62ce59f2d)
(br 97
(k 7 9 0x86bdc54a5231e329d0a94e61a8cb3c839314a55210d5ece5ee4c47bc7c98af62a3de068913a24f59679ee10343a74f713179b3d52133679eebd232465fe31d27acc7d469510f98a324a5190da495194ed6498a320ee9590b263ea7)
(br 127
(k 7 11 0x26626d9f391395899f0d064a553a1664daf56225479aa59e17a324f396ccc3ce5acf03392e9b96c7c4cd3e798f38f89f3cd7b1544cc426d7a0f34e536bd8a84facc8aa6e3e26d9f191320b69f12d4cbce62c5)
(br 77
(k 7 11 0x81a4a86993292064a92951ccf4ce4a86ce427ce251e07191475884d8f886a422750d9ccec516471f7b9473cc4f9e66788b9e71f44af62a107a393379a2e27cf345c559e6978fa2499891918f61650e245564ccfb7993364a74166725492523e9741d1744b3e5b31)
(k 7 10 0x4e48693962b1c13a6299f3140cb458843d39a3ac4cf4aaf42d45ac668e67c0c40d6253b244f5314492d4f481a74588f6359f6bd4a88917eb11294e676a7868a31394a676a710d948a79c9a445c0d8a2722729d33d46247293253958a549da3e4a49dce61aa724e4b67281b162691)))))
(br 100
(br 144
(br 98
(k 7 11 0x13e27c934756247c931271d53a4424a773d9964b8a925d66ff13e4991d1f5625651d5489194c91b2c7b2970724a45ca7b0c9d3a4fc95c8c3e9eca5c1d22af25e077549b662918af2b447e0656e46773d854a4caf83b0c41d26133a7c345d1f52e20ea722e3eabd22b9)
(br 92
(k 4 5 0x9720f2909748a9c83883aad2ef711d43522b1)
(br 86
(k 6 7 0x4a48f84f9f43b8774ea6d62ff1273e8f3538a70c2939487b29c938fabc30a4e539551270d94949435ee296ad9ee3ec3)
(k 7 12 0x2d5367b832aa49153891053aa49132a6d630d119083c36ca91131b2ad54e47c4c56a41d5ecb15e1b5071fa9d3a12798a326d41c8390786a62cb2cc4cd4b9885acc5255743dccd1f27a069b589f44c58630d2611f93b0d3a1871f13a86bdd5659859cec61c7d4e474465317f8989dd369d1337f9b48f91f98a456295))))
(br 152
(k 7 13 0x24ccb1275c849c9d96f705594f1f1268f9f67a4f56a548659f43deae45ca929cab26cc38f996954ed141de3a2e487a4ccb9e86f196b51724d996b109749a9e6621ea919693a758a1631d2770d16223ab15ca14559869d11d30d2a32d8aa97bce461972448912a4b530c22522112ab5aae5ee2d421d8645cc355a553a1869d0d24893343c6d438771a46d61aa58b2d)
(k 7 14 0xb5099a9cf71524eb1672810972254e25455893a254f0d27a86ae5ee2a4a712e48cf6af62810d61bdc9d4aaacaf11247d2a86a9c21d861b53953843a9c3da4683b0d5ec525a40caf1372d86ae652911524752709b2e5162a54f4594845a1e999ef1d1732721a629273dcfa7dcfc26ca715e5398cab1969f2ba929ecfa0f69162c8c4356a1f50a890d66289186a5c8e84bae47d42ace72b1)))
(br 92
(br 144
(br 72
(k 7 11 0xf70937b96262cc449e1a1de3e17e7d2b56227691a0677629ec276618f8617b83cd2b3790d9da4e52588ff48c931ec298f73b0538fa939dcad8a970c557826e1b3326262cad270712914f94966928f98a3144ad8b4914795c0e3a41c45ec31f4c495b165a2534955499c7d5acf)
(br 90
(k 6 9 0x93a4d1f1364984ad26a983bdc1324dc7483a3ead3f879abd4e256839f43e93f8fab5271514e4acad41d5621aa929d164ccf306b134ce56cad26cf)
(br 84
(k 7 12 0x21a8712eab0eec320e4b92b1ad0e47d2b15543653333787b4550706b4351579a5d1622a83cad8693083a1e5a0f68b0de970de938e84b90749c74439270f86b144d8ab26e2e2349b21d861d495cb44769e3165703458f3059a7cac41e56c308c99d073cc30ab6b625c5f958871bd373349b3c18a4ad3b2ea4e3a13b4997424d9e758681d48b99a569da4d5a4ed1aa7)
(k 7 12 0x65902c54c418c95cfd264b9f424cfa0c69fa4c978fab441dee53d2b1dd076285d67857b1447d5659b3d2a2c459a46c5455460d68fa1af715ab111a56a1a45e3ecf4d867cac5788b818558f6c59dc74f31ee22f1f6790d47d62ad4b87b23a9588b79a5c30d36cf21a9590d99c1d2679))))
(br 152
(br 138
(k 6 10 0xb27992b9687d24c2c516858ed2428e3e9682dcac46bcc3f9471d43d0a0f78ea1ea323ea720e7da56935aa04428539651aa922e8e89b2ac97266a99593317de61fc9310aab08730a2ea32a61ebd)
(br 90
(k 6 8 0x12721e891268fa1ea71268f88b23cab96b3c55a2e436c62ac55d2d272a6564eccb11e9d9863a21444aa61ef7)
(br 84
(k 6 9 0x1273321a4297acf09332e7a86a3af717a2f522174bd40b14468cf5e883a669329e1f451f6618c243d1227a9311e6121e897b92b47499984b190e916788999c6192643a444992337c3d8b2d)
(k 7 10 0x13333c8684b1469733d02f7266475ee2575732c539273b87ac44b90f4492b05f25c9b1d43dee45cfb2568b1859f2d21e5891a24c99c7e7a0ab58c3d7a4ec225ee679628523a9321ebd9c8970ab5ea242ac8724e7a43512f720e2d956cf3165a91))))
(br 140
(k 7 10 0x798b62ce8e99ac44cd9e2f4ad15b53529a2a4c24e3a24d5aa7a0aa42b50d23ab35385395a8167ad4798798f2b11463cd6a813e9334ac24e8225c7958bcd7a2c44baf449aa4679262be4e8392b3ecaf16b1f53a055b15)
(br 72
(k 7 9 0x15f3d43455d130f2ce4ee3e48c8fb3eaa4751f7b867a46c3126b5bee0615a5ea252317b0787d1489a3a48eaa59c81a1ec59e85d1bc21d124ed2e9386ce4a394744a4622cfb678ab28e7b25d232670738883c3d0f2d)
(k 7 10 0x22628f1d3fc5421f5b41c5592630d1c86ce50a0c2bd0f33cd262a3dca722a32e1e6f1e622c44985574721e43d0e454b612f1d22a5b2ae4360f0f38a4d53410b38e923554b35e87543c93869492b42b6ce87af62ab1)))))
(br 88
(br 144
(br 127
(k 7 10 0x19f2513e2469dd2522c50991267962a4a7d0b326e4a2cc5f8ef31464fa19f394c467c652a9d099a4ccb9895b32d8b1d0bf26e668f84a9a49b67c344e916498991e596264aaa933349451926cb3491523ecf4d91f103a4b1522ad)
(k 7 11 0x4ecbf8693140d2a569230f73b09795a769328ea4a9f0362891a770d2fc86a5447ec2ad23e33e0656d474ed26c593a44275552cd5a4cd2333e1a1b44aaa44b9ee518ee47d9e9d276454a965c743dd6a33d530d98a6c4989d8c84ec651f4a92508abcd26918bf29e8f193e93b09f99c8e1a4ec91a1a911f41ee8e498a791c758aaf))
(br 140
(k 7 11 0x4753113e4754e7d19f03266254ad166cb8b857a77691e4fa196bd5a8872bd5222c3cd1267ad6074519e31c9d2d4fa32d0e29d5e48c930b53e9f631d674710e2d4facf81ce491a0627d7a40cbd4391f32c368a9388fabd44d3647c539f55e27426d6a4c5f6bd0ea9c93e5f8874d9f428cc73e8fb34ab5ff15)
(k 7 11 0x67ce45390e4d95e33e3a33d7aa918a56c54818a321eab5e8a391d67aa5154d893856af68eab11692913b5b3d226f0bf2b4c515a2244ee1b3962c9d222a503455364fd074555e9320e9c855af64e4d879a550d3155f23)))
(br 144
(br 98
(k 7 11 0x48c49cee1a33c7b27667a4d5a2767740c95a76938ea444ed2627725264ee1254890e7724cd62d996ff09f8183dc7d0319e83cad6b3fc51a0f233b853ab4435230740c83835dad9f2b49b0c7fa7683883c94a70f691a0ec3ac92341d0d1253dab5222770d55491a77494ae3aaf)
(br 86
(k 6 9 0x79a9c9324acf16633e1a9b23e53926af0929ee3e498b326d9eff0cf498a724c49ccc137330ce23cad26cfaa8f7136cf8692b0ee8a8799dd9e9b077ad9ee3ec3)
(k 7 10 0x3dccf0c367a744ea9c67acc2cc9b19659abcc34ec6430e526588193349b0ccb7b810e6d133389d5869b67824d8e9126caf24649a3e24c49a3e9b38b0d4f0d081b3d6641c98bdc2bde649a9c7fa3acf24a9d63863a4c35abc41cd641d26a74a481a1a98bdc3ba7e276631f21a4fe624ac799de3e464559172b81897a0f2b49b3d8695)))
(k 6 10 0x5399f390c332c4acfb61ab52630d4f410f333dfe29d87310898f99f031fe5793a5e95a2f453926ada084eb2c4d883a6cc344af66315))))))
(br 96
(br 100
(k 7 11 0x7facc4e626ab10e0c2a521cc35092724f3b9e8892549111349d0e4854aa19492715690c4e3ea7127123291e643937339d89b8192714e2453f1312e59936ff8fac4539564a494a2f3126229e5290ced4a2ac16d4e55c5e2629c2ac7b94a8586f7)
(br 121
(br 127
(k 6 8 0x99ac44b6329c899a2d3b90b3cc50975c899bed7e266fb1ec8b1336392e17333439ad422663fa430725c97a669fa1d3715)
(k 7 11 0xc70a350a1c7f1338c8a528652cf29c6289b679572374953ae4242976789ec848753896b3cc721ca74645a85c9428b678b94a51953c854b3b26694962215391435d27650c852d6781fe2ea317b2f20f3f2828bcce2a28c7f10ea115251942cf29d86146c510a21e879d89aa1d42a711aab9219d92150b3d724852d22a96a146798a9492917f498aa854b31))
(br 135
(k 6 10 0x4ecb125a9db140deb962a2b211396293b538a6cc44f94f3b9987dcc62a2733b7bc5c14f6b9d85fac4a310ea712753aad22276871ec37a2e2d73b53aad7245d3b18a53aad4a22455942f729d8729)
(br 79
(k 7 10 0x276a514b231034ed6262bfc2fcff8a9622671748c51a364cd157fdc5122d652c5c4dc8d533109b2068aa956230c49e428aa954e13b22e4ea567c644589ea9cc517a89488a74c53624ecf29cf76184488726d031313b4089bb5cc447d3d53962276a72849b7b91362a462e4ec5093344c54598774dac5ff39)
(k 7 11 0x7bc5c28e2e94a6ab5b3c94a9419e6914ea59492f45c5387d29d36cf9cc4c538892a4a114b8f942a79cb0c58917629ee16262c8c62bfe4249c47ca14ee4ea7948a717253aac5398e40ed6c31621133b538a761cbc0dea36293b49d4e05b53cec2054e51becab0de9b7bc5c3d89b58bfe7291)))))
(br 100
(br 144
(br 123
(k 6 8 0x94c4c1ed42819072076b94b0c49d4f40d1665cbc2acda27cab528a62b429a1c15a8b52a7e5e2ac8765856a2c589f4f73b)
(br 98
(k 6 10 0x44d1d15624f334f90e53cec0d6915389386d1ce76a54f91b0a73b13393b2d0f2f12e4f85ca5c774594f2324a25c56cf68390729abe66ff25e2b4af49c919dc873d82855e7b2ae0ec3)
(br 88
(k 7 11 0x3fd2312f410af919e6a72767f8cb2be475d1fe79a468394e244a51e67fa467d65ad48989b244a52e516172911224ed5e4ed726d53ca427e5e29c977993b3cd252d5ff1f03aad53632ca714e83a6d225c89b14e41d36b513b539b49e1968731c91a9d073088b1ec4f94c91a9c43b2e4e2b429ae4a14b8579234ed22a71e63fe7a9b0de43a555333)
(k 6 11 0x12f3b0569f52ef31272e66679852a2e7640d8729093a1c939d452cee5e4ec759185c9361854b3b7993b20e57c8c9dbce7a276f38f883a851d23a2ac8b4ed4a185726d25e798932bca183a4652a7))))
(br 90
(k 6 9 0x2768744c49d269d88757cf44f49d9fe890ab89cb68225e29cab89a26731f09b81a362764dccc99b2e6222672b1097a9cab5c99641d574b53b0932ae7a58b2e62f7)
(br 84
(br 123
(k 6 8 0x87116ab0a527e7655c743ec8b5287dc9d0f2f0ab32e6232d4b171563ec8b97a2e47d03262932b4a70873da8652c3)
(k 7 11 0x6f25ec310e4c4de45831d2a7b1334dc1c3698f2f61ca498a3e9e89521c43c3e523ccb39ca9c21d4221d2287a8252d1b27b0f988c32848b9869115b439867f91789d0461917378f343a263fd179ecc65a1e68babc4ccf6c322e4a53b3ccf64ed174ba4672c5136539662bc9162899a6c87262914a8a74744ed0f311223291f4cd2a32e621dc53a4caf15ecb94c9c3b8b39c8a52be521dccb98c3ebab1))
(k 7 11 0x31458bdc2bd8a2e4951dc9b1fe9dcc56214f4a942ab7b9ec3dc79a2f1f5593b13b43a3c30d425d53879c7cf781a243154247cf7558c5579031ff1f4cd17589173cc8fc6c7bced4e9719635849c8bc4d56898f883b0c35a942953f56d07438ff20ec320f1735abd8a0d72f41c83ae489a9e41d868baadef2d))))
(br 92
(br 144
(br 121
(k 7 10 0x4ba2d3b12f1f14197a7f150a98386b20435aa48b4bccc21e2ab50da8a8af2767fa1c3d8d6979985f1b441e668725d16b115214c7b26d2e48c4da7b3b0a14dccd1625e9fa1c81a2d8624c875ab3c8f897a4c99a2aa19892f04dd6e5e99d5e3a24431a3e949b43688b21d6acf13d5aa9676a7)
(br 142
(k 6 9 0x10704b9e5624ed4f3d24e2c52e53ccc276a75598640d3b49ca42949b32e7620f036190314b3b55bdc24c8b548771ec7550893266818a59da2cf203f3aa4d6acf)
(k 7 11 0x3db0d3b13640d661271926d9f2f162598878a93b67bfc9da0e14e6d1269719649c1e5e3151f7f8b129e46912265aca524d8644c49ccd9e24ccf9d840dee7f29c99a369da4c4989330d36cf9783b9034bac457a9c46d2e4db3e4625c49c544d88b25e76b112e30d36cf7fab440d8624ca529e7620eb129e470f)))
(br 156
(br 152
(k 5 7 0x42bdc5ae2f0f25e9d8ff10f179e832e7b1799844c5dee9118a2167a23a8ba448599a2af3)
(k 7 11 0x14125ca0a2444a3e9ea9c97843d05ff15142cf1fe22e7f9e6a34cc10f4f4ede68bc3d0ab10a70f75e9966f3092f112f74987f33c21c977da4c4b99e7719e49a6d4229e791563cd2e1dd465390f37a6a225268558849cdc870939b92d40d3b126fb438a7174939bc93a4eb68913345c65926fb2f88724d429da5d2329))
(k 7 12 0x2af13a09430f0ab45d2f41d221273b45c61c1e1f2d17e8386115b44e9aaca9e7958a82126589434f79c543cd9e33e5a25f633fc25c8b36ac461c3c8fa5e2832f7f92f4cc2bc934394f41a7bce2b1916a7ba5a314cf266f71eeb58e8cb4ec45deeb522f2d22f1587899842a9c3690a97588a7266975f8a7293175194126687a4c42952a1266cb43c55e731)))
(br 88
(br 144
(br 127
(k 7 12 0x1f48b15a33eaa6923e4cd7e6598a910ada3f41af93f12f5b9d99e22a8b29681a2a7d798cf8e9e4a091515a4db3cf22b4cb4893b454cf5ace4a09413c8cf36850a2c79b2c9d9e69b5ac643149b32c4db3cde11d3cd364ab3d1623a79a6d6aa9)
(br 142
(k 7 9 0x9b7bd2433d4b290f7a48f74cd419c824e7679d0652910f73e8f709352b142854acf458f333c4b99f39999e45799624467a6cde29467a6d1624c49cec9da6caf53aa441e069c89b5484daa66626cab14b3b7b99eb5)
(k 7 11 0x9b8994acf0d24894b3b032d522a522126610f2cf56a967622ccb2b465a464f2f098a7d360fa9f5788b1428188b65ab45095e49d969f5284ee6640d8b4918a5393b99aa52948c8c3e86d2d67e4b8a791867d74910afd74f28c984679b44daa424c8730a0654ad54a464a90da54a6e62f3)))
(k 7 10 0x2964e81c74f31269190e48d5e1ecf332d4b0f0a52b65e295e610eb50975198ead25ef37f83ca94528cb57c3c1434f4fd4b52bce531514225e9dd65524288eaa536266974555e22481a76276fb93cfd2226c8aabc8a843c54cf5abfe3339))
(br 84
(br 144
(br 103
(k 6 8 0x2b64db0cff13626e469f12961891b0d36ad1362d5fe1ec8b25a8f843cfd429b61bcc538c34a8a72d4c349891d244da85034ed171d)
(k 7 13 0x45493a77290f33fd3b254cb998dec7065bfe2ab514d4bd1d9990394b0c14b3b6392f13652ced6a5ad2f1424be071d61bdc49a4621e767984d9e69da4d8e23ef324679d2c919268fa6d86a70911d50f6184eccb4fa94c3978a5116c31863aa7694a46461227b21c9f0d63d9966f30dfe15e7b0a13d9069f0cb999bc27d4a8b13b49a9c41d5e819231ed0750b0e3ac5))
(k 7 10 0x3cc3cd8ea51315062aff1466382ea850e31c3ba8e3ec316a56d86142c39492f3cc799f6a0bfe2a9309491f4bde71561a9c3cc51ab5021f65abfc4bcf396a7e476661032f9cb0d424742958e61bce62cf))
(k 7 10 0xa71872d48452851a263e40c8ec9c06b97d6d867fce59eb51e64bc4fc8e4e17e5ad470f0a356c8c5390731d5a9ccbc8f90729c1ae96c797bcd86186a315a4bc52d2c8779b1c7990eb52826196a7da4c3ed5a79b3dff15)))))))))))
(br 123
(br 97
(br 128
(br 129
(br 145
(k 7 11 0x13d909463daac1827b2b2a3939456a6a3558b5a59ac264bd8a98e0a18ec842f547154888d115a4a853a0676ba34a4a85825640f31da4944ab2f428eb25763a9907f5ed2d6a9b29217aa3ae9829c80f34d2f53a60a6c639ec31cf6b728e2afb)
(k 7 11 0x22ca59ac83a2a48888c553a444a5cd5829b22a484acb0490c1d119baac8391d48a428aafc2f7374d84cc559619635899458b92653715a5867d2d27182838892e62b3788844b2cab1964dc55078ead4839964dcf66388ed344dcf7214e92f116cb41d6a2534b2ad82c903da3b4d4e88eda41271da2b3d6a47e2a1398fa4f290674da7293cbd82fb))
(br 125
(br 138
(br 81
(k 7 10 0x36c9c9bc7ca3a3e1b5499bc4417a50dae4e284888b9498b95e9436b9bc74a78a7c451f2f6c60db311754c91250cd6b65845e9424094a29f3188964689125e99650cd687170b9346822b67258e6e1646d415178889d47481508608bf4c9724d3457b23)
(br 99
(k 5 10 0x9126e2b50e55a242743f44852d2d36689354e55a5bc7c489322acb544af48f8679b88326e46a1)
(br 96
(k 5 8 0x5b96c4d964d1246a109b8b819d6b5991af426e2e9b8792253e2947d1429d2c9a2137a4a257b11)
(k 7 12 0x13749cb4a7232cf26d24e8ba469113588c3c8f935524d12262213241512ab659fc26aad29cf622469889262257a2444e6229ac3d4247d0f0911b50f17659cc889964454e26493a3a895e89b2b4bf508811e56e5b08906d98ae62249888a8e9aa24996589d4dc439064dd8c659354c53788d2cce26e98ae465a86b5a644d50e499368926e2864e45d11928a19a9e4b6b5))))
(br 96
(k 7 11 0x18f29063ca5374be2214e5b28e3e0a788c5c97c7ce74522243e528b84a54e7b8f94d435450ce538f43b97a2925ea23695154e7397d2c45d0d5087d2748d13b0511a14e5b4a93b3d0a728e5f0d8888bd143d94e5bd363f3914e435424a63e1cc4369294a8d7b27)
(k 7 12 0x47c8ba3e47d2f45ce64764ea32228fa6247d354153d9188fab50d63ce432d4a0d116652cb19215d44cc6531114b9487b16d931f30898c4429e2265c5c53cbc52c43d4c9129d131f3988fa24a59388891f444f653a24ada0a8b83d94e8988cc4244a331d43239ca741fd4a6788b8918e8898fd14c2065c5d1d47cca24d225ea241dc675ec8c19d9650a964eb5)))
(br 145
(br 138
(k 7 13 0x16a9f20a1056ba24d135a8c4f93a6396b4b14152d6a0fe379021bcdb5b51a6c2246d27d46ab1165260a1725194a8b18251a6d9e4dc172593f83cd6d3ea355c44488bf4c855be45fa654a18abf07ba594b45ab4f268abc4891a2e49b16a896b85c97e6b17e7b112ab13a5a9829b269a2bd11d4587b22cab44851aad7e17a7b2ac8e8992aeb28b5686722297ad4c707988a74a4a8d36a1)
(br 156
(k 7 11 0x12ac10d64d9ae508ab26d82bd0bd44936445562560a0b29b50a74a58488a16091f3d53a7b15aa355ca47a89113e51936c1035a7c9b5e94e9d46b4429ac18f82558256c162218ead508c5284458f6ad578344d6559369105693668c7d11aca4e7b4e8b68f6c10ab3da75ea79)
(k 7 12 0x17b812945593da598415e912f54b3591128516262b935d57270e65347b26eba2f4a14449b1675dcfe5a8d11a29f1a2a72dd0c538d1359372f0648f2f5137311e8c27ba593d27b0513d829ec50aae4ec1022cab1e50750e4eaf0a139d252214d308a1142618e8c52854393abc4c83c9335b39bd4f721)))
(br 153
(br 90
(k 6 7 0xa5136c119656be45ae6e5f8a28d71fa58f91f298d2d96611f217eaf20eada8516284af1131f17ebd3588ba0abf52d9727)
(br 96
(k 6 9 0x1291ea14e3d5427ba5c3c4a4f62bc43652a7a5b2420d4e0de5ba543d6d6a71127aa84f648468c7c9ca4f6b0d18fd2cd613af52f53705)
(k 7 10 0x94a3aa10474f75d30a4e63b24368a6c7d5e20ea12b58f05056a84949f2afa5857c1457996bf938a4c164204da8e1af910d2f486c7c57b2df30f0af2f5f3059ca4494a3a5f83e4f73910794b2e1e47ccb1378e9ec459961971d3dc859223e7b2928fa4439a4f210f6142ad26df244ce60a9d)))
(k 7 10 0x43e42a51424ca0b1519e3692f0da3ca43271be2a1f3210fe37c561ea323e8ba4217a8902ea1c7f2dd1315829310b78bc561e9d0992b5f22bd4a4c482c84c217b0517a8bd2e4e22d63122509324496c568831bd13050871bd163f8792655f4b1174c48bcd521458ad225473fc3e2ab5)))))
(br 124
(br 133
(br 150
(k 7 10 0x192951258886b48a245aae4a4a4aa11125c9a24dd4909d0ee75a3a732550833cab88cfe1b5915a50d4205348ab456a845e92952b453a2850d4f552d717227512136b520e44a74a6aa49a2746495625506a9193072fe7e35d4745c83aad4a17e33cde91122c7275a331)
(br 135
(k 5 8 0x26a88a42c53441154e6dad194cdc2bcbd60a225148895e65d3e433d142888912baa92d59731)
(k 7 12 0x2862a9d1470cf2ae22ad92a62b53240d14ea867214298d741e5433954850b5c43543399486732c50d14244c750b5e2b3709d35cad50856ad45195aa14c9390a19c95aa341d5607f8ad1c50ce4d70a19c831546a1a3d157b2313d92a429892927ea1c855a24a4f4ada1a1a9121ac12922f49d92a1aa1197319c89ccc498c8ca1a632164891a2a90a7450b05af05)))
(br 145
(br 85
(k 7 11 0x12d5153915e8316a771926b845d6d4b9c84eb5e0a2b4c528463b5e2a8794b21e5692d515926bd4c2467a879ae4f5922755a57889ec988f21bd224c43ba841ad3ec59ca1e1125b1ddae4843f98b110eea156a8c2932d64a1f07)
(br 77
(k 6 10 0x50b0456ad42de2e83a0a2f6229d09d4b54235e0a85131829051826bc9542a905f96abd444fa15ab58f8d16b8639824ed24bfa23251227b16a63922568ad4eadc929254889d9c95a6ba8d4315)
(br 69
(k 7 9 0x20e68cc48517e569a262abd1113a5694583a844151198942193133d92d15a68abd115b882b2488c3e874b20e272a18a907143154c89d2d496a848aa5aad1114e8a2a43119ea5ac98b86295a50ce60b5b)
(k 7 13 0xb50d131506b712d8393935c89244758a85a9431541d3228a8aa5a9125aa11425cad4215114e8af2a67a96b262e16b45222839a32d0915f8a350828522a368c557a4e45a9824d12a62942793460a1429f193430a2a7e2a274b58ba5227e0ab7a59ac2b4832fc82b24a15790f21f2912a50c156e41c4e4ad4b47550c54305429922a4892d45542bd0c1269a215a791aed1518ad2b2c95bc16b67b))))
(br 137
(br 135
(k 6 8 0x50a629d304af0a14e8ad28552344a15788fcd450c5460c36d67b2625ad263148ab455e13b6d4c42fcf651c35428b21a50a4228cad4f63e52e62ab)
(k 7 9 0x18aa318a1ec9fa8e1b3918e4548a9f546d71165c9154d8b916ea1a5892a851156ad42be425aa2a15a9928450a2a910a1a38bd2862a9d24a98ad696bf0c12a4f6458609ec90a2d564cc2766345057956852a67b21af886b049a850a229d98d1424448c363e27aa998ce696c9))
(br 153
(br 135
(k 6 7 0x98a7420da2c111f4b5a2989ec286ca28483a0e5a8b08527a915788bcf50d08996abb3154844cc56acb)
(k 7 12 0x92cb496a4ab50d665b244c56a113312633d2632d32d931712948894ce5524e582968358f665aa493b059222c2451283ae493ab49b32d6b0d06b112839a28b10754a6d3e056ccb399531faccb454a4f215693145c548bd20d22608932dd6b509970d9c88ba2c8fa427b262908893462e6b13154b2d9305))
(k 6 8 0x1154b44855b052fc17d7e1e4fe37c3c82917649394f52d1639ec853187aa4449214555a8b92d43444cc61eb5)))))
(br 136
(br 84
(br 125
(br 142
(k 5 9 0x1371fc224cb3f8ee26cc71dcf74708951a7c13f374f62abd113a389124c7b9b92d4e65ecf)
(br 98
(k 5 8 0x5053d2c2acc94828a343e7a33e1b3909121467a274b4f8879cd0e2447f1ec8921ca7a15472d)
(br 54
(k 7 13 0x4c433e7e226722728998864d745b69e21ccfacce6530d10fa585de633f2b252a634baec949b86b9370d1619fab44dae4d124a89ac8d10879fa96ad27ea1b5e26252b0ae46ba1ed1089489295692921daf0da794f26cd12742ad228998cb4a1a8e1573f4a66227cd70fe44c3c915c84b4d2989ae8368894adc50d47acc955b15)
(k 7 11 0x8693b690bd234896b93164d749e8195228986ce44f844942bd48844a3444af5af15296638a5c36d216b630c76094a98d2c8fa4a276630fae93d07f31d12306530d9c89b10a639cc98d2e5a1973d07f6593a1fc439cc6726cc44693aa114f96843cc53ad110e94887acab62a83))))
(br 145
(br 85
(k 6 10 0x2d491077988aec76927a9249fc950f24251e5b0708935835b14fe27cd73ba8c6391d929ea31d2a24a7aabd422d2b0c8457a0c3fb258a7b)
(k 7 12 0x1ea8d244c90a350b3c489923453f0516a3d51a28d42bd1ea4f92941506488b95a93d4a5053d5934b27a9899220d425955d06bdd47f594699e284ae9ae7aa357b0b15b2de0a11aad31453a857a7b0952b5922e4d1286ad468ad0f6af50871324649dc4ea2489ab490bd62e15a7ad2d5b828b523aa167a2c41a3e989052f56a33c9d17a67a045ea0e33a7c949ed429b))
(br 133
(k 7 10 0xcf56c9441cc4304a54c652c90cf44d31509925644da968741886a633f24a98d1d572d21a92a3a4f494c341fc5d1165755c767206b48a8445b5d3107f15d5650c762a50d474744399e41c9135d575996cdc7a94b17b4392820d0f43286d7156c59e8b5234a5a0c29996ab2969eca6630f)
(k 7 12 0x67cb433c498fe459071556c1433d5a6b906b50774595e98b2445e2a98c3c11745a0e5a24435b1c92ad44a61a9e86b1ee5ac9a587721c83a2d2d0c93dd2d57131164bca125a92ad494a5ac9a588b115a59ac50a6c8ab2e6e12d8ea24950feb90a341d724d9970d1074390d4552d2b93e649154b63aa11374f92d64b155703))))
(br 96
(br 125
(br 158
(k 6 9 0x12921e5aa242dd2ac90b74a8912d536571460f29f68844a7c5ab5c19d124564a2256e914d84f922653254f4914a55864d150f538539a24a96d6e83)
(k 7 12 0x1291b44e53a9497229cbd142539cd1213e8d11a53d3a26c895ea862b4909ca6d3a1cd122260a1027d8a858e8aa5a2a9bb6844a7c2aca744b24449af15aecc44f8a32f450a762a2848d27451c3c831495ea7e8ad114e35cee129a3d2d0310651c9bb5cfb154d853d15032922f6b3151034fd751325041696aea266214ec935e520a728e5e8914b898a3a7ca6730d))
(br 133
(k 7 12 0xb926c8328a8a82f494c34d62f4ce41a8672285af3708d0a72264aab24a5ea85222ad0617a9b6bc8c52d4e2448910663a8556c91424487923446af4ab3f8ab24a98a7a566865b2622b94d0e29c9d2ac68ca5070f)
(br 145
(k 7 12 0x9f14e414bd4fd0c538d141adc3d53d3460a2d48d1494fa857a27a9f33cbd19e5ed1c2f49150ce44f60ac9a59ac68a7a2b6b7828a15e9ec9499e17aa113d8297b63488cf112bd4f8f54c44f93d45d055ba345ea867233c28692bd6ba6c43cc94490728e7b4d846a7d0f5c9211644faf542ab)
(k 6 9 0x14628672ab0a1224b95ad2c5584e9227d0b68916e951129a9ea86a8696c9089a849f1ec5a89127d42649ae9616b4b09f35d6a56543374d8b91493da0e4f90d64a855703))))
(br 100
(br 90
(k 5 8 0x529f455a2424c8b5287d98912cb13d459564f53eb92462ae0e55d12ad)
(br 78
(br 152
(k 6 9 0x254c518a4acf4284be52afc458b70f6ab42855c2d233ece68914a53b445091210763aacb74a9a32d12aa78659cc3f98eab0e6a7449a339)
(br 104
(k 5 7 0x52cf43d9230e681c1eda14b899ad4b2d0f63eeee45eb61ecfb9f9171ee4745)
(k 7 11 0x308e74525a1b47da0e8b3f08b1ee8a90c8c5f881a453944a0e23b3f23b070b655916414f72356d248383dc8c39c1d2a17e1570b25efb0b3233992320d7130d144589f5596e53ce5133d29248e7a4f52310e4156e27c7f55a26722a6a1889a5c4c8b9574f29f3d12a36a3a40e9f61103a794f2ee91d2e2779969170feab17e15b1fcd512a51573f48e8ac5)))
(k 7 10 0x18a94a34a118a911265091a42d0328493a06c5488c5428ad28442922c596c1c4a4d13149bc3442cf6422b4d111748b165aa5030912ad3c81132d98aac4b5a2a50d68e88996a850a4b49525a8ea844a94e41d4229cab14a40d572d44c3522c7)))
(br 92
(br 90
(k 7 9 0x12341ca2a5a35e1a4d1172ae4645c879aeab52a0e25a91c0c8508b48d2d9f3d1222b4d74590f156d72450a2b451b5c45a4606890ae4c63a21e8e9af3d9091733d0235c22d571d0d745ab69233d0f156d708bb091f3ed369f1164dab4db15)
(k 7 12 0x4f41b6532d528949fe461b5127928a5398a2acda1f7052ac1b4e681d1481cb5129117a25a7f55855a252225a98c2c96abafb87905036a1e5afb24643aadae8508b91858d595b4ff0b0fecb878bd23a6526d4248d0b43c3cc757e0a28795a7f2469f18a36a1d5647443b5c359129117a27cbda4a3a790871122250e40ce45ba44ca1ac7f3c9b5f715))
(br 104
(br 78
(k 6 10 0x33a9c1ad7a9f0f64dc3dc8e7219e439e4678f73748d5aa110b296cb5288b4fafc05b448f31528abd4f8a29e55a14567a8672fb0f64591565846ca48aa62878583fc54a52724f6534507b44cc5f70f)
(k 7 10 0x2b444afc4398aa115a14f0f469b4225f6216575f729879ae284fb9ca148a8bd1159ba46ada4915369e406942c8d2a52842c3d7e2b53925a85508254ad2f4c32308b27d5a1f4ad50c54f2af0a7879ae528448f32d50820df650c543eca1679e55ac7))
(br 90
(k 7 10 0x22a872430543490a1a52d06cf13a35c40ab62b4922a67883a7441d7b1592815a8724c8367a7435c9f5e95a33e3b15a49e4818bd10e5ecd62a4c6ba204318cebd1230dac8ad10a81a4435cad3cd746b8633c8bd17a6348c56924d4bd15a41c343599645c9c4391d3186735d7b1521a5e9ae56c0ed289)
(br 78
(br 156
(k 6 10 0x7b33d4910b9fcc41169111691db69209143d7a872dd8a891f613e463ed232ae629b2da1171541455c8e92ad21e8983da54592f646f5)
(br 135
(k 6 9 0x1ed072468aa0e7a9e4838a79654b8a8bf41e63291353990a3d4a5abb31214a5a16659f673a29690aeda571a2943acc942535d26b697dcc62a89)
(k 7 11 0xc720eaf13648e0e0af0314e3ecc65ec551226e225f691d1433cf23ed23949494957b1524a3ca532da3a445ae2a7d8ab918bd0f6ab1f67ab3cf217b232b667ad20c7314de2afb135319025ecb5131d24e40d053ee7e0f28167a0e16481918691163ca53352065a21c31d128b2047d9024fc48ca4e63c9662a1572322a67a463d9a491a2a21c8326d9e3d9e642ad)))
(br 99
(k 7 11 0x26d9ead08992cb494a5a48c55a24cf9ca1483867ce4c248d392f433e8aad43441e1b2d9491d1f70d24a22d5a5ed149a87340e1a5ecb512911220d64d91285cc41ad23494689ba467dd263a0d6915e833a0c73116419855b15)
(br 87
(k 6 9 0x1e456a1f290489ed565292d3c8912b653230611e5299087920656ca65b07292292ab8e8d294827cfa6b3c84f929459855b15)
(k 7 11 0x14919f1d156678f54c61e07b44a627a8ab62ce5ae852521f62fcd72913986a5a8e98434891ab672c53d8ad21e7d9571d26e29c777dc342474956a3b450ee9aa1b2d44885cdd2323a1ec8762cb59e91102244c633c81569595e885cc63a0632f69e56ce44dd392c8879aa258a35c19e3a6b8cf569e43189b98cfa18e3a10e3dcdd2322d5a26e7da1c48cf6bf5ea469315))))))))))
(br 122
(br 96
(k 7 11 0x274bd9cc2c1471317b0b9ca6227643231398590720f2107b28e273991aac9ca624e5313d898c8d5634479083329433185c3c87959106b714568c8e6235c26c346ba764242c99a1a2d7334ec84a19ae508d728536112bd3cc8e730525e25f0d9c854a9a52c8c53c2e62c9)
(br 84
(k 7 12 0x48c91a8420f5715a659ed9240d0b41d2350ca4878cb4152945e661170f9188ea5b8329e1731050e470f9890b27c48e16d718e3698a42e625a41ae167f31c2dcd61ae166d94b249199685c3e5a325230a391c4c96929648a329e470b08b91c3e72d120e81845937071138e9ecab9688b2ad178783c94241a4cb59bd0350e0a2349b27256942879438293d4e444d8a50d1d0f559ee4721)
(k 7 12 0x1392844d5421ac8532cc52868210250c8e72282ab294ad085cc483ca53950a158ec92468789f35c85c3c448c952b1c9c93943cf20a53598a50a1592af969294b494afc5f95e4f9ae033a84b651c4c539470b9cc8c48e730f4eb446b852b2d2387843d39458f7235790f4158e2fc538f72343d3a43c4a5175f93d50556a515653c8d7321)))
(br 130
(br 100
(br 152
(k 7 13 0x1b54e9110755a144494228444a9236b145596e95968cb25aab99695196c528442a5aab8b765a267232d2790a748f89d50b0424c8b2ac48a7d722649d65ad485a5212a6294296c2c8fbee7e27a62cb5a2a9)
(k 7 10 0x54cb46383455f2d4883ee92a14e891855d260ea11f648d0796b455225429d2240d124a94f50c3583290c59185bc0d1215263cfc244c7a4c8d42094a452750c3583392461ed235689119650d23308919ee4e9d6289390b4315ac72b2a6aa5a218b0b1ed071422a54e4895b3dc8e92216a910350d527b0b5292acaa42be9e9185c1c48b061b21))
(br 104
(k 7 12 0x2474513d2f6931548496a4220d5210b31565822426b26e46123a4c548aaa4c17da7c8fa5233c912a448885d652354b148399e9192354ca65a12245c8ca1a4e16efba7ca62a454315228ac2c309438ab2e42ad22a4a4abcc5823056b48cf64b4a1c8d164a460d653185850e2aa3282ac845ade62a965c3c142937d8a4c552191915123909498aab58e252539726f0a381d642f54e51a6290c8d82d7)
(br 96
(k 7 11 0x4d89d50d64b90d75cc34868892e4539426f27b236bca49089d16f0d508fb13658df6b7296a2c8e3f3127a4960635d255e8b71335e95f4517b254c52a13b255081acd781cf57217a226066f15e81ade1b39)
(br 92
(k 7 13 0x16e91095524bd48c8c15a8ea46925ec545087da2a5a16e35cbf2d0ca44ce50a0859f523498acc49fa462fd2315b152fc841bcb78ea1e4742166f49a468b23f0f2167dadd224750f5082b6c648e3b4906f8591d67c36422dc9c8cb879bc8eca41bd364e50f4752d859f73f98aa42849e8a94348915ac8456167dcfd26246464cc81a17150de42d27070de4cc65d0eb249b3c525438ac8e42b5)
(k 7 12 0x4ea6c4893f98a54b1a3a48c476173f9890f20e8d2764aa113f858a721633e52a1a790b21ecb838a120c5199e6f0b1a4483978ab9fc2d034dc34488ab5243b9be3a1e4474f25d0cb8389fc2cee6faca46c5094d3d494889fa9b0d247498e8cf05091c286d66f20cf647ca14d9070de4db3d973309ba4c8c4367ea1c2eb2ad)))))
(br 96
(k 7 12 0x52cd64d907290839cc2c4e61607ba3a722854713a0aac8590b1128acc53627d722430b6bad411f286267b142ab94c3c5084d94e5196f171132f22e97a85039c8508a32868e528a140d6e9108350c3c5394652b5e52fb20627dae14394a16af21ea5c7d4e42c61099c5ce68912f2dcd62256b3d9561ac7320e1629cb716ec77dca542c9)
(br 100
(k 7 12 0x55ca50b2862174390851e07292172183883c0c8590781c84538f6206ab44ce58e912163d8fb4b45854a32e0e9112281a6653d5983a865213f8e9ec57a3e50d2f9690f4cd2d65a9507a08c70879cdf685a4c4fd29aea8485cb44690b3a89a22f2d5287f94b2e6232c3dc4d031033d9135588d254a52670765ca42950765cbc419570b90aa4819ae1dd076592d27acb9892f42e42b5)
(br 92
(k 7 12 0x2aca110b98cb430a2621e6f4889143d4226cab2fca198c5452a0685881c750b5f91550c840731394fe9ea337d044488926ccb37cc5f6115b58d752a0f411468387f20e9143d973120685c855613715097cde42cf2664b61642d1d909334765232c8b87c1d42a9091449078aa5a35c8e9aea56593320f03141998cb26e072f42e42b5)
(k 5 9 0x4d8d765ad453d599b89b32e8e44d5628c8b1ee1f2915644d035aa1f1d0ab489af0b)))))))))
(br 101
(br 90
(br 124
(br 92
(k 7 10 0x11e4b91723c9b378ad23d9e43ccc8692ba2855b265a11f2b8a88ba2a8fa198c8090f40662a31212bb1143e8a15d80c860a20230d0487cc61a256878ea5d10fb68c943e624d2b49dc365a4dd2b2362b65e9687d95d3e2a93)
(k 7 11 0x9114b68cac4bc04648972a52609396cad0f3087d08b9f61f5d12b3086324c832ac9b2d44821cc36d43602203451135d055935124ae4a20c6321c9368cb50d9da9448895a1c99a56b75092b4cc22a8395a66b76892b22f338088084b9d46143a0c509a21861a8098e76af))
(br 128
(br 138
(k 7 10 0x9b24c5799e49a845599e8ba445b8a38b8a319e52a4e4e4bdae79117528631f6932964e295034142dcc64994afb8e9ae890635289b14b97a966245d050c64994afb8ea6486a0a18e960fb43a8e2e262a09b4a998d5618c22c6397c0d9e257052431d4bd26b9)
(br 103
(k 4 6 0x2e63b0325f1b049cac90d0d730520635d074b)
(br 131
(k 5 7 0x25c82adc989259da3a83090ae51d4b88eda45cc164e93064aae3b03)
(k 7 10 0x22e42cf49ea6ad70a3439572710a156a330c745b8b72992f1215cc5d4648511121435732f173171565bc76d297055c751245d114757245cab05798e2e55d6d929090d24b11099cf67618497a2886a7a6393c5c4995681833a4c49a5d035c895a76ab64c76d2a517e4d8d72969bab88911263488a5a6c4d97212f17476d245eba8947888a2eb93249ea3a45d1d5c993694854b31))))
(br 136
(br 92
(k 7 11 0x42c26ca5136893194681a1c246622253151a06ab044b24aec749198896c2e0e9311d49ca5cf4569ae48cb60624496a3693ab48d9f71d49b3c1b491116ad216d74388f21d9e1fc8f2066d1538e9ae63558a92450f15226e7568ab4558fb67c752715)
(br 100
(k 6 8 0x1270d756a1a68a5c24e4e206ab24e3b070612c43193b49cf61a04ba0e768712d9da4da2a5044a164f528896b8750c67d24e4ba252331)
(k 7 11 0xd7a4c94acabb0d0cf92a628688a8d76798e92a121e2bd5ad12062b4d18a8a15282929350a1a912b64e21655c5452542cf6b9e42770f528974550322a81a963a092c74adb4cd4455038ed2449a061566324e4ebd488cf2ba8ad253d4c5ae890cf11241aac44a4e3a1571d4d84b67683044a0c96aba9398c3c15683389131d5283893d44aac8193751b3daea9)))
(br 130
(k 7 10 0x49c3cd72166791d3188151887cad1533c30a25268f0896b8ab24c975cb244950d579311034dc363a33dae2ac86ac49354825d5e6bab59206f24c9a971332570b49c1c4b856cad26cf0ab21e8e3783ccad0b49c557321090a4d528a93322a54a4e5611556a1cb712ec95784555a64a1c4b95acf1414c63e2b642292ad8aa4d72d1)
(k 7 11 0x4747523a45e1e4cdae48cf4879af15050527634895a6b8a3cec6794ad785849cec9dae4498935299e2ac932dccf295533d1038399e19ea952ac63b210b14b54a839ae4cd035763a2666f42c83ac6420a558d842c54b070714b95229493ab88f18c9348cf662c9)))))
(br 84
(br 122
(k 7 10 0x88c944892f2529daad179092f45da32d0518b741cc51768852cec4f55da1c5e42093aececa1c9410639a356ed127a98c5e230f12545e2226c629bd3114799c1e422628325298a432b24298c3da30506d11799a1e36a3cd19890753c5293383a4462a0a11f3385837a3e2f3126242d0794b465a12288a5c47cc41ee2285b4672c9)
(br 124
(k 7 10 0x43c7b125888c564aac5590d8790d31592a519e2430543d265586b10f4b956c522a96a869eb9096cac23e5a9125a2dc93aec3d721572d13d156c5226ba24c8b9568996c3c62b254b3113386850cbd2b33cab8a88695a99276ab87892ccc0df31998ab92cb44c53229b3137c3e16d7)
(br 136
(br 125
(k 7 10 0x24c5b99e37051a255667a3c2ae1e4b5632ba96c3d06648638c587cb6764ec5b98eab33e3aa511e3f96e4c45e90b4de3b154983991d499fc1cc938aa5a9167ae49c8bd968a1c2e2a0eea52729e94731e5a8925d155590324d9ed7)
(k 7 10 0x4b50f2acaf11d43d56a511543d2667956d70d7484915592d43e16530c943cab3990620acf51c5c46c5c9ae52ced26173053244c6870f5b8a125d9e8b10612e418da96add5e0b74694641c3cc952833d5b050735bc3d72d1))
(br 130
(k 7 11 0x6f1422c41be66cf86c8437a5268cc420c41aac4369a56a3ab7908628c590d3490c1d9243cb768abc8a90d8386f5590f5b8519bcb724c99c1c19e66cf5092909b0df2b9991706f44cce1e8f988b7095c1c9745a4c8aa0e2531d2b52e6f2868188b26d3725c9595a6f99b3e4233c1ce5656a1eb71334865619e4ad2f212931556a4da2b9)
(k 7 10 0x4bcdf4112d85ccc1be1f173ec55898cce1e1bd075086f2ae827d9155754111533daefb20f0f58ca42764dca52615a9b67849b5e5a42c96ceca3c9446e3a9dd05561173b87c84265174a63a49e0e4a48f9893b1571d1330b2768ec5d5e2c499830aac83cb6774101165d62cf6bb3121649881a161de769955c854a24c90a827daadaec9)))))
(br 78
(br 128
(k 7 11 0x454a58baac2967635d114ed562bb3b267295b818e871509d98ed2a52d2f58bc3c489ae2241145994ad2795285596f1d0c68e868da54b178abec41d265b857a1cab20e4ba4c266879cd12b795899a2e975e835d62932ac47666b73d8932dc8b2645bc5cfb8ac141a27b5787d27687cccfb0a5cacc7170879da5e8bb454a17e6ba4c2be0b2b2beb493b2ad4a6ba3a50d33829ee42c9)
(br 136
(k 7 11 0x10f3eaac7aa62bf23afb24a9890733deb0522a43e0e568bf4143ec3dea7924a24d5a558ab24a935f9394d87d22c2dc8fa6f498a8b72b672fb8e86306340e0f250638ac5d5ea10a29ed5e7d89333d7e2be720871ed5ea13ed5a17ea52be1ed10ab41c18cfa8b9f7314890745c838f6d157855a247da2ec503dabe5a21c9da4c7ba2b454ac9)
(k 6 10 0x21f2111742d7e2730b87b446b8ada4867b5e4a0599ca6cd798899267070f2cf7a9070fa56c54989eab7948117b0c855a4cd174858aaf049ab4ab2c67212f4f90b5c1f6ab6bcc59305)))
(br 87
(br 138
(k 7 10 0x172475330317228436ae6227cd4c44542415624adf222d7243c25d730568adc7ca1e8284dcb2147377ca8494a1eb192887c84f94c8bf68c2c43e86518ad4046d4849128e4e5045353526b11a1c3c234ad50868a027d5894328d7305a2a3b17)
(br 144
(k 7 14 0x81ac4c92662ae069922240462b260a19303558202613160a79056b2517295b87d266164151132482993018b864c151145c2b6221860ab768a5c2fe1a2c47aa1b290ad3090d589e62245e024f4d12069da170d09955a2f0164a9481881d1d6e2670585c1c53e160f242b1676256b7202928419f67a504c94150f3b20a495070bb191742d464b480c14416029eb2666f9)
(br 150
(k 7 11 0x10718a5694220e52d0499a2e918688ba448bd05eac929a8390545c52c2dead106152a0e2b5925c9a245d231117250852a54ad0eaa13c852c3452a54a12e4c2214999ac519d421e85a2eb99e8bf2864a1064f6673b8698522236878959862f450c9318f60c2a143ceda2f9)
(k 7 10 0x83ca4309922ad174b9531570383c443697e2ac851568ba5e1f010c9318614690f3267af9202688689b42de0268c3c8588bb261a45e22809a2914b88134486a84c91254053d435560fa56c053d4361e434d164a45f339))))
(br 99
(k 7 11 0xd10a16bbe47ca1a2c480a949d8c556be5ae7ac840a56bc3482bd64221ef568899c146b9eb398082ae1ea512d48556d77ca142fc9dc3e422fc87c84d17a94b40d214b45fa2c40c39a072d52bee222fcfb28a8eaae02344ad4345f92d55cc456956d77ca442acb742d424352b43d015282dd22fb1f652ac42ddf7018e849a1655a84829567dac5af15)
(br 138
(br 92
(k 7 11 0x829a2bf43c4c4d122886ca51d4c61e35e6efb1a229e871226b92737508c512180a4e0b2f14fa389ca028ed06362f4889b5f6ab11d5f89723d564744c61f4328a98845a7becde4b48095b052724c60249d31a3bed0f1714f3ed2688855a1e5fc5c2fc6f82a1f4f22298becb24b50f3ecda43da30b)
(k 6 8 0x2163454abf136b12024dcab2fc4062efb48c9c5e8ab41447bed6211b48aad053ee031d0fb4999e55882cbc82b3cab15636bed62d7))
(br 144
(k 7 11 0x20ab120ab90b12e60ad1132689034446292d415272f20a87c2c558c262c5d72970d742d175c862c5d0b87885a2ea0ae556203332ac80c5d0b5fa942457e50c48cc572314932adaef9091346223e65a34435cda42ac60acf)
(k 7 11 0x43c4b99ea087325e1e2e5f7111560977ac5e1e172870daab7dc0445d0b5f855ae61ef91625e90f43445e1e4bd177dc042f52e98c15723e4868ab33e227ccdc8b8f985c3c0ad4350f2f45e0225d3188bed233912e4354a1230b089a3c166221eb93d5a235c4492e4959e91087ad9173ee62b98888791722e68c2d22b935df32d))))))))
(br 85
(br 124
(br 137
(br 135
(k 6 9 0x2bc7d60939143355062a4d642c5115a093b908c560cf49c9414f49dce63e16e9129f150b9a0942a914ec194c344ed8e5144ed1250d753a16e63d755210a892e56b31)
(k 7 11 0x12b1429145428656c1262b51212d4284c5a5b04a995850adc48af44898f0d053638fa2dd5ec59c921116a931c62a8daf4114b456562b41f4af4195a45d2548ade720c54e96cc728292a8daf231ae4e95e0af3ecf50d4890d6388898a2dd4298a768a5343d95e35d173d9089aa743e9230d6096ac9))
(br 145
(br 107
(k 6 10 0x57496d052509ca2b2548890a758a6495d5042b52325639ec8a93292899495528f0454fac5a08773164aa3)
(k 7 12 0xbd0a1a4a629ec5c8084f4896a244a15f9394058e9b24a8d81f64a1cd8b3b285825190749441e1e80cc58e47d2d5ba94122a18a88d2569e9f58221e24583455bae49eaba90a5a4e4a13158e203179388f1827d24a9511141cfa3251eb90fa27295d262e0c730a449592b5fc544acfac118e5ba764aa113741e824f52b8b89d12b27d1ac192b168aaf))
(br 133
(k 6 9 0xb782d8c8799231e76a50fa4aa1a28d4213751c3c833258aaf095a631721f4f5b9152a4b549898c5d46b912d3d892aa51ed7)
(k 7 11 0x4c50d1224c58ea518aaf25ab912ba0a4a988a54849aa4a98a748ba762461ac15f99e26286afc3057ea514160ae45c98a86abea67317226c4b56ab96789a9369d14e508a7ce536c716a8092296b3e764b450d24529730116b0d16a96cc6a693142629494dd720e6bf98858e829bafe4ea3))))
(br 128
(br 129
(k 7 11 0xc733c92a827dd149bc84929f6c1060ced5e1f7295c9412d64f110294db253ed82908b95a86b3eca096a7dcf64e2dc36851d74bd1b64ac11323cc85eb230a57d83590750afc35a0ec72e41fc95a9e6b6399efb488991235f98f4116e518b5cd52b63bee2a4ed2390857e0e1234ecc62ca256e9b2ba7dae56b1d)
(br 145
(br 90
(k 7 11 0x1212f527294af112216621e442a2a895ba6c4c53dae88dd7676b924e4850a2f4ee4b9114948ea4a0b6892e4c988d745c8bd4451315479111218eaba9eae5464dd3b28226e89a4c552514a1dcf2525215755331cf636d7)
(br 96
(k 7 10 0x5b91f17169aea732511790a9410b4d9086d16f21aeae429b3b908a6c855d5c892d2d3924a3f8853698f5d15d9d943214dcc45e9492bcbd9e9f622a9eae6bb270b753823e234908faecc5351469891f3d0fa4c4da5ed362e1e452ed2730f2284791ece64af5)
(br 138
(k 7 11 0x14948adc135525f6915f888a3e5ed0572a308f942993991f3ec89264a14db1c5c8b9a08bf4cabc17ab91f650a457e1e49ea82b92655f270a16289d2844ea447da82896389b2844953647a445058e895e87da8d72d7)
(k 7 11 0x1ae7ac3c50462bedae7aa8c28c36a645ea24a16bb1c9e99e3d56e3d4d75e85eb5d8e911255e843d05494f6d76389131caf14244bd56e9d11da4863a64c92e4324f69d1925c87b4c8da3d53a630a11f55e5c89d6bca45093b5c9ea2bc3149b4f4f6d70a15f98af54c9e6ba2764f5eb1b09ea46767aadc489497aa8e2f21))))
(br 125
(k 6 11 0x8aa945aae4d70c75085bc4463a854a5c9af1b08eb1ec68316e33d6a93153296366b9394558e2e47b0a12f62e88c6d827313a2fcb716f158e85fa44b517f153054a4c527139a7add7249c5cc55aea3)
(k 7 9 0x2d44a5ea8eb1c4756ad714a11222542bf13b3168ac94e9171175fb25827307aa158e3253a13b3133c1728b9bc5426d125cad6220cf9bc8413657d7e6f1514a5697245536b58ea4ca985ad4e224c62e9b85c9af392d42e6a654e3a224bf8bc5682a3))))
(br 136
(br 125
(br 107
(k 7 11 0x22543390da50c54448da91a5a1644e5499b90e6d8aae407b4aac4a121a56a44a492d9889186a267228c51a862ac70971729143c4c512c72984b9b50f478214e75348e3610d44a1c48ca6b9246c551aa42244f2469722ca62468ad8c8b47818d2f538d92d45546b5)
(br 92
(k 6 8 0x29a450f122cf22a1646da289f1fc6dae89186b0422ca64788d91f1d42ad44e5478986ba790e4b5153057ea3)
(k 7 13 0x28f230832458246d8e0c6915bd8c96a2a1b448c3439a625960863c3c833155230486b1d92a5192315520a9458ad226073b0a55088353c41a073b246734495ac707391a5a8aafc358c6418a4c0e7640e9e39b3d2246ccf2dcb5031d7e46246635bb1c14d8ea94dc744889cb3cfe16a54922cf122c1818b72a4b54589ca44a516f0309cb3e9f1b63843a84968b79ca44a90a940e8e9cb054713)))
(br 137
(br 90
(k 6 9 0x11d05b13e3ab92b48697231d5ac90b905c96c51a3687aea268223c5c952a391838a7aa92b44299eb92621533b57e1a2be859ea265ad7)
(br 96
(k 5 7 0x92d1c5b85b28e2e1375d92c8ca5a4a308419e4fa18f0d3d673410bf3e85b31d4ec9)
(k 7 11 0x1e4c9103908b93265b0722e9289ca3ab93251723117908b912350973211ea2258a2b68948d7339a08d722c1ae6d23a6ba1516b996a8c1aea5458a51aea7429215893148c3d673414b5224e52d29d92c717e678ad3c82bb25a395d4863a28cb73d6732324a45cb5422947d16f1724e908c79ca9d929d0d751941638a619ea38b91d1225063ab935d16a9)))
(br 129
(k 7 10 0x2944fabc2852254c748e893c754f5c8a2a4491a0f211425cc555e4942564aa13253a51d39325827d20e24b235b8b9678bf0bf48c74b9b993b2948aa0eaf41a2c5694925b0d23a5264e96a3c4b61a53d3b9e9ad72b5)
(br 145
(br 90
(k 6 10 0x8932498a3a9b2b49288f568aecc40d68f1dc8315d533d44b5c35854a45154784bcf49ecb447c5425c771126322a8fa4a6212e4298ca99ed75aeb9)
(br 146
(k 6 10 0xfa3995e4d9629d1632bcc22f4e696a4423ca32845ea45af150b22449f4d89b5783697b4b13f5d7ab048e9ea31d3618a4794daea9)
(br 139
(k 6 9 0x4f4b1a8c3267a1f692af28a16f05a48b92a4c99ecec8ac9c1229b8d96e575822dc9b549271736351cc45193a079aeae53d908326bb3103e9e48faed24879933d60952f5)
(k 7 12 0x4e47aa7b211731517a5893927b2105f96f1da48d79ec5572a322a43cc99e9212f4165935d7ab04284b396211e752c515adae464952c5578912958e0f247bd44e48ac754654ae45ccf47a97331aea2c7a99223a98a949b2728ab5d8e2e4326925ebd45b8b79ca6d82a7))))
(br 133
(k 7 11 0x4e5211731514264a7441b041646d8a85387a8c499462c4679aea9326ba8b1063053d1273187a9c8390f52d22908d71ae61968d78a8794846bc55624dc41c3d820b152d0635ca70f54c944d95a5c9aeb5)
(k 7 10 0xa72627a88ecc4f548b1cb50b912e895ab5c30682324c15387a943494345c993318b8a54549893d4c5929d2a4246820faf543592c1a99cc868a12e62a2dc294afa454e4db1c2a5365cad6622e47d0afc74ad5cad59e932be182538790f2724555f8eadcd7a08a7d7ccf45896ae56a4e52d43e2ea3))))))
(br 122
(br 96
(k 6 10 0x8790532451c3e1651c83cacaeb250f91cc464a1e40ca343e4a1472540e0a0da5ea9c274891f6d2519052859f2591ce42660a1d4c522e10a27afd3253cf44c94e9d20e9c9f64721)
(k 7 10 0xad246bd20a91a745190725a9cc8ccf4889122d52b914244d03286829c8819169ca158e26248e2e18f1320f03a0cb463ce52221691a651754b241e64644d0323a4ec8d7e6394744c51c8d9e11d89a07071328bc8c5054a50646a35c84b56e4cc750545c8bc8d5321))
(br 130
(br 100
(k 6 10 0x4ea84909f62fc8981c363a58c7324d23272fb98a44b9182838c1818c591abc9883687b63ce5f60f72107b4ea9cfb11e90ad646d7)
(br 96
(k 5 7 0x21a50a06bf0a9486469b1038690d5098aaf1461cca37d9394864621b214e606b9)
(k 7 12 0x4345793163a54a795e6399ea131481903a3857afcc7498af35e461bca315e639ae9317e67c0c284d7a498a26cd798c8e42b120e40e2a9190b12e8abed2351886a2ca4a9e51beccf548968a98aa8c5a8b70489ae8596a3e8951bec25afb4895252467a3ca341d6b239884ba4c4ba8c2d59f0312e2bd6e1af4925d4683c8e42b9)))
(br 96
(k 7 9 0x1390a148a1e64cc44eca3988649cc93a8e52fb1214c5062bd930b0a52445fb252794c0c455210c7a58fb48ca68e1429114e28e2eb714763840d12915bbee722a6aba8c509575ad7e2dd4f4b87844a841f49194a4e81afd9313)
(br 100
(k 6 9 0x22681b1d41126296262769981a16206a563c84838898fb0c31344ce483c0d8e9114226481beca16389dbec9088f46e630b6baa46ba26818969271b1266bc2c96c4e6244d0342e42b5)
(k 7 12 0x33c40d136399f390d77da0633cc789c54276fb5491b11baec4d6a294b528c2fd46fb147138b8d724496a8cb585907227152167d93f9685b9aefb139a7a8f138aa8c1228794ca322e26818a312250ce5f6a994ae41725095f5f5186d25ca533d260b9a0c54282b951a94cf14116aa533d724ec52d05531d898a0c4d3b20e5b97e41d731d8185cb5e1721))))))))
(br 125
(br 128
(br 107
(k 7 12 0x5364610aa36393ab110d97a46b9047526b95198e6784db1c3458a5ca8e4715088a5e5e8a864cc451c8c9389ec8e064bda426ca391c553e0b988c548ec0ca592547606286798aa0d9eb514e4550d6792344491c553e444cf4bc4f5259fa368192529ca19c86717a8f46c3f98e7bae9594e5498ac8d3613f51ebb1128f030a18ad245360612f48e730588a7d46c1)
(br 99
(k 6 9 0xa3060c150a6795d1325096f3991a6c5245f95a7b132a528e9b8a881a6c40d4b4514228c9b44c556e28a9126d9f1d)
(br 103
(k 6 9 0x21b3b2234505b4181f4b64883fd75498dcc6469b11b498a5a8a8aa06832368a91b8ea4d4a48c8ec0c4ad318a95d26f458ea4d72b5)
(br 91
(k 7 11 0x27431ad49489d434c6c11452253a2256a0b2832666360a148bc5425c854ed82252851069710aa340e8a8aa944b94a146a525d220f29b292910a526d025ea8e2a20c9712645a243c92e0bd31a5c4f57b150962774931c0d129b13640d12a55ac748e94d088a469f0d9c9238a93340c3468aa7a1aa6a8d82b9)
(k 7 9 0x88c5c498bd27c44572638b82f6c62f69b1d91c5448c9f5191549840c938aa8d4a11551c5c934da742e546206b9172a310a81a6d3e2369b294989474ee3ab949ad48b93d9194a27d722632323651c5d36c1)))))
(br 136
(br 107
(br 96
(k 6 8 0xa716a58b3c5a6728aa7c688599e90d4f4b14fa8c24a2bea39ec8cf64bc9ea0a5257b234f883292928a59ec8d9e9b)
(k 7 11 0x2150e91ce41b4a49649f346471510a4f88949a4618a8710f4748e5a0bf3727d238aae428d6256a5a3450b8ab1c4d94622a91a8c4192f2732351b14c9246bd4f91d14685c54c922a4baf5260bd91a6c2457a9367aa44393e1a25751297678872068aa7c4552da191b81b3d1640d234d8b91155ca7d46b5))
(br 99
(k 7 11 0x28c5896a28d533133c314892b56e2b59e2dd46192569845b8ad85a47394585195a7b11629e9da24ad3dadc45b3e3a910509921cd1256c7646474ad3262621c47512b751a940bd5494a871399184a61b3960adc2a55a434a92b4919cb3e262dc4556e2256a435822472d54d1c44d3a4884151a0c6a14ea1ab760819d068733d53399889894a40d128aadc5e83cc8d6ecf09d2925ea264648d1367aa63a9b)
(br 103
(k 7 11 0xad4e5271305b5b97a9b14ad123a44c98a269b9cac441889926bd044e924f4dadc23aa493d26bf50a445c98a126b922a44d629b8e84e489cb5724b41e61b390f3498ea6cda26c7315a50a4d22a914f4f4d15282f68b230b7130e689a443d85b5ba0d36c109f5c8b914225f4f4ed73038e8892b44f94ad1418d126a40e8f1326e8da762769ac0e2654c744b55a4dd158eae526b5)
(br 95
(k 7 11 0x2944750ab918a8e87b12f0ba2a448e898d1c98c757315093508b727ca34489f24d9244cb728c93488c9344a352848adc1e431a256f1d4da748e946498a324d1244c4b91344a4d2228d4a0b789947470f213b3197ab744c75362628aa7c96885c5662935cad4879312c87b226b727d36c1)
(br 81
(k 7 9 0x4b4a1c5506d122a4568e06348d8e729b08948842d168e2474753c43d6e731322a21e7d22abda2853eda7d091a7c367253d0f10f4729ec596ae426c17d224e5154da848aae6be2848aa6c8aae5133a8a912e8aae57b1d)
(k 7 11 0x5a8c960c4c1533b8ea444f58234489549291a2a94ba945096a2e468c6d522e62a4ba4c22531a28c914564a256a4382a50344cec225925a88954c4d2234487a3a20da2a95290f5ca2c3c8526462273998d15424e416331d2543314552223ab12448ab448a9e4488526bea7a76632f63a895a8a29b440cb69f21612f31b18b6830c62933906398d8e4681833d2c9ea1b3989a45829b))))))
(br 130
(br 107
(k 6 9 0x33cc728c47449c552351ae45398e5ab24263235a89f13e4dc8d3131c91a8e2ad11a224a86a9c9f9d9238189fa629cc8d034d824b3981c8d46c1)
(k 7 10 0x25228c936899217e0be3d913395bb263a91123679155b90d18e4cc50a1b395bcec215155bc7d821828aafcc70c12452e4b4c142a2ab768a6c42d234b52242c4fb4449a5a8ecc62a09b28d3e4751549cc56a19ca36088aa4c81b04a4a524552d9888ad3e7245496a2b318ea8d6e45491cc42472d9894f9ca3aa926260a6c4c62a16b318ea4d9eb9))
(k 7 12 0xc733c2956e35d9ea91135b99e08350c4d8e33daf151265b99e21e50c5449a44d712253e2ab751849adca316a0ded72d5262dd46891222859e9b10b8a8b4a049b28c935aafe62b90b731d521073b24d6ac9045e26b727697b5e7225e2de2e9b05ba6d158ba846b87b45d2f2dd373b9886389cc4c89c0c89a9ea35ba4410a50a07135ba0cc914e40d3651b5e52c1))))
(br 129
(br 77
(br 95
(k 6 9 0x5ba444eac4c10b75c93b23b237a93b42e1b210b782b442dc496467d0b741e7606327e92a191ad63b110b527cb79d87a9498ea864701)
(br 107
(k 7 11 0x4851582a46d10508a18ac8e0288891a75a2bd2220f6d10bd6885193b254694301121688de50bd64612358c94496464365243642990f6518a344b460ac110b48da223a9294656637238084bc6c306769f11b236879bc2c4fc8e22b5)
(k 7 14 0x1ead113d3e860922a1928a3305a21f4a14760212301484c10a34292260b45eb2308aa431d3d5625c8495133960848c95a5e4247d2b8aabcc168c145093b4761a68850c8c524b895b254f458c34f244cec41c4c868496466350c76220634ecf244c745748992831a249d964bd8ec8e02b5123608c140532246569eaa10795b9eb05688d1122568a122492c8e3b111238ec056ac7)))
(br 69
(br 95
(k 6 11 0xf54544999e5bae44750d4890d578a0a932333dea42cb748c82b3d7321344869eac917216ab9568af6492313a284892e56b3b172cf8ec4441d3e5b8914542dd221ad72b59185cad59f01)
(br 103
(k 6 8 0x1112dc4852eb90b17a9732316e474f55884bd3c90c757305095c15722e4d7688914744f53e8eae4938a7c6c689734396b5e22222b935c9394a4753d5cc8e02b5)
(br 91
(k 7 12 0x10d3d486a4288ae420e767ab4415a629a2af41820e424ecee0248490c042a51a41b45eb232022b448e770168ad415eb18e8a97a8a387995d149092248552f56889ea572328695a3b1512d515154855a8ea56975cc140faa1ab457b468a4ee3a89830d143eb4490922c518b1d2e60a514b916b1d808ad2261a48c912a5eac9)
(k 5 6 0x44468c2d0522a4b91582ae45490b46c48897909ed5ec90c940452a2b114fa16b5))))
(br 81
(k 6 10 0x7ab3cb71a260b5c35da21ea68adccf50867b5d6a20254d5f8eadc88b3d7e344a135c6b9ae471b091a86222fd7248d058e92324b0513258ca4968cf91b45eb0b)
(br 95
(k 6 12 0x10520a8087d88905445a2083a461ac944488b465a28635a94cf909050a1224b98ec442d8d7015acec0b5a09ae024b501948b545468b3e231b0295a2f5969153448ac860b0b)
(k 7 11 0x14ac71ea265722de220834badc5b95e639af1168cb48899e20caf242f55b91533d8e22aaf33d7233c6bb1c419212dd2e0d7a3cad0b8aabda3050203213e882a232d20b21689ed5e1f488a0a7ab456e16254b5c6b9ea82b44869eb071a235a958ec92268394a14b11415a232485b44809071d44d6e0b6569a25c9438dc4468c159eb5)))))
(br 133
(br 81
(br 130
(k 7 12 0x22ad11a32d0b7488c131cb79ca843e542af252214979093753cd18a8b195b153788aa5b312473907da4a7a4ccd19888aa427d2730d2f69e9129e346630f5bae426d6e09b4ba474929e33d36a990898a42854542464bd264298add731d17212e54c3c50d2392ce58243da2f5)
(br 135
(k 6 8 0x2dc8717e5ec749298a509a2af22a0e629d3c98b456eb90b99e8a525ad131c45d4abf98be45b8a16082a50eb727aa6b066231cb70d19c952bd0c12baa992a1e22f5)
(k 7 10 0x273313e42d68a9cc44948c1222cf9cbd45c8455255096acf88c74216265c8b72e513508b7578b9273135e9292f45ec7444d7a2d63ab71252d63acf888a9262c105eb451a2f5420a15eb4450b059f397ac8c25c7aa2abf5c8bf1532515e54972b5888b9048a6d6e5c97f317c89c8bf48be428467a0e73130c5252a15bbd5a32d)))
(br 73
(br 130
(k 7 11 0x2bc3c8f52be52b1142579eac915ef906b1f64225e6643d52b92428a9315a952d10a2c1c989929d1731594898ad5157c87c96a9b12e8aae43ea1aa1abe42215214545ca62b568afc15f1d4c4f55890720ef51eb316490d4c5f2485310a996bd5a2c70f90a722e2ab93248ab455e4c4509a2f94558ed7)
(br 135
(k 6 7 0x15e2a5af3d1af250b95b85aa258e5fcc4579ae4f5722dc5aafcc798be418e6baa66224422d429d14e92aa622f5)
(k 7 9 0x1394547ca7235e2a548d72bc86a3aa964898be5113456ac70bd888bd7c85ec44a2a36f95a9454c51d8aafc9285cb25162bda2137113e489a627cb456a2e43e5a2c96b8bd1a2a9132294f90a994bd5a2c9222444f9509a2b5638b532426cb95ac4414b5d4c5322e5315abe4649f215ec97ab457f2d)))
(br 145
(k 7 11 0x1431d19e5bae460b5c274c12a4b5508b996cc490a5a242c12d5aed115e2d4344f6915097a44ca3a7331639450a198c1489af56e26268a34a115e50b04509a2bd6bbe46396e6b8d79491d28ed72262d63ab75e8304a950c946bb459f1112d6885b99eb13453a5482de0a266d767cc511142285055bce582f5)
(br 130
(k 7 9 0x172609a2cf1317c9310df2560915485a2b7129485636097e3059e344989eac15ba0c3e4c11ea46b44bf26287638b12e4286628eaa4989eac1678c13e4d12431d2426890d60ae4274c15088316a91344b91729ca52c142cc56f33)
(k 7 11 0x183311137c8f944444df298a530d60a2a9116e265ae2270d0b789c95317c9312631388ad45f96a2845496b311aec11726893960bd4679ae5abe667370d15b93135c2fda2f515e2de626bbe6662dc68b1c88ad44454286afe272d)))))
(br 81
(br 141
(br 95
(k 7 10 0x11730448e421354c62f0f6891760bd41ead125ab94f88bcc45c97a8bbd61e16a9f17ab71165ab3e3b1124a868bd24e2a434d129496a6286ae5134f93749467a2f4944d5a4dc8bcc51387be48e88ad056e4759e05b5a848b44939e4a58ad062e16b5b4f48a8509e6bb3727a4dd82f51419ba7b2725252cc64701)
(br 135
(k 6 12 0x294af1113d582d71827c91d14b4f44caf4a88ed3d420f33d202655c8444f245ae5134485c95f1113125313a2be5a225460a02892e48bb448ba85ea11268be51d2e4224a998953475239cbd54eb7)
(br 90
(k 6 8 0x634da86231d15e26e3a91c046895acf0b9344608b988a028797a4623a91c04476d215b498a8d19691550d3d91c459ed7)
(k 7 13 0xf55b9af111397a9af011721723d5830114e68c464613635da3111a21a31162cb59e4c44d89f68c45014748084be9262c05a2f513947572444f568cb56e970f5439ae3e5110c12b622d716280a231d6787c9a27aa3ab71224d91144c9b56a3acf19ed79682456f151315b893d2445d3731344f59c95a33e3a33daf1122a22b498e8b77ac0646a1))))
(k 7 10 0x1371d35c8b8cf7a8b7041b45365ab3e232d09f9388ec450a8a88ec465abf05098245ade52112b59a2b71262bc68a156e8b7cc3c4e56e14268ad59e29cd13d8b74591d19ea94e5361a22fd324e42fda3155e9ec4e8c28a98e214af5ba2c2f6729b7c8adce4142d19c936cf1a2345164dafdeb23))
(k 7 12 0x345111a2b71a24e868c4552cf15e0d19cc451533d82344f9638a91eac10fa48a42688f94453a60adc5bb1d432311d51d269188e889429254c6971112ba58a6cc50d429238abe56eb51a26084a525a5b062252d2b28a91455f213a4756a608c142c46620bda5935496bb470b542c7448be44a44ec868e8ebd4a3c5542111a5a140f74b60a428ad1c42c761abf))))))))
(br 99
(br 138
(br 124
(br 137
(br 80
(br 86
(k 7 11 0xc32da2447906cf1367f22c0ce877d8af598fb519360ea8720c33a2586a91365590b4494b24afb67a447d883598873443e843859bc43bed464587db3c3fe967da1cb74d8752442dd0e0ea6717c879f6631bd467d2167d9334d9a58626a28e726f2dc51c8d569d)
(br 121
(k 7 13 0x52cfb1f71b11a52cfb48e1a12543d2d1b22d571665591648d8349a788d982a32ac5398a8bb99944347d2ae822ae468785ec954923645c35f6890a51f4fb3f8525226f518912947d21c4e9226f5591b49afc30444a1ca52bd1a214612928b2bc20d9ec13e97a29b2f4d53b19)
(br 107
(k 6 9 0x46d8445956525f6890a37d9165590b3ecab22d12498c322c99c2c4198651becab4ec642aca33e8a32ad3ad1)
(k 7 13 0x415231664d9474b10e479664d8c151bec0fab6c643e93ad1a5830cce5bd2d3623ca309b92d2c5bccdf68309d94899c15233ee9217ab6d2c4d91651bee4a48cbf26c45bee1a910ff2dd36275866787d2f421d230da08d116e9b060a8cfa99146ab2f64682846c6722d0e4d9228d14f07f60a6c60b46da7d12228e572db494d8a32ada29d2e70d7dce428d8620c274a78cb0df6232c34588fa8d570f))))
(br 87
(k 7 11 0x9b136ab0c14dad43ccfabf11a5584db0451d36915a8156f33eb0424cfa915fc342adae1169329de635c4ebcc79a64619e6c13ec6415645a3479a057ec528290952116832fc30cb645ad502136b52fc8348ab4519365f8935a828cfb3935d56d1)
(br 94
(k 6 9 0x18441aa47d956152714e4ad4d8f38dd044d8fb5f91b8684d9567f33c55c6d5a911ae29e1a083539f63214786a0d36c1)
(br 73
(k 5 7 0x10d344bf0911327d79aac0fab535da30521b0f04e9f5e6274a92adaf19)
(k 7 12 0xa0aac6bb14d109d0faa7799af190e24092248c4d94efb043bcd56c54658241451bec4dad5a34921e3460a4144495ab5598b561821cc32da9626646b509d56c153607d4c9524e89b6096c41b145293651b4419c9db09a219e439464ed84d21a2c32dab5f6132609230d31448a6c0fa5ba088dc349d48a24529393e9234e922d124221da248ab5571f)))))
(br 107
(br 125
(k 6 9 0x13a48ab430cf3508ff96aa4a50a5cb6163ce675909124ea161850c9de65252d14279cfd3991c1410ea1799564b45b2144493a1f49d53a85864cdfea3)
(k 7 13 0x2421fe9b51a847fb2c30c9b32cab908ab1a248942c3828cb14e7b136c32ad47230c18c9194b8bd50919908a1287250cbacccc50b0c55b450e14349464a4b460b0b04bcad92a865a4843d956a39182b8bd35c9c2b29094643a851665ccc90947230a11426fa3850db489a5c2e3224f0114197c660af3))
(br 127
(br 95
(k 5 8 0x689230b23628e16146a12f5f61228965ab429b2f8d8a326c8b2bc15d32cb2f64701)
(k 7 10 0x4846191b65d2c32e1a24b2f2724352548a8d420a5245972f08b30d42a356cb4598a15182ce9b2f2825052550a8e0216687142a385c64406424ccad4944b84daf5430151c8c0c6a1346721964cd36b580899a6c8fb2d5a4184fd427521a9121a26d42435133913247cd25349d429961830d27499d354227e9b4657b011520d250a1ca7488278c6a14eab546fb))
(br 97
(br 130
(k 6 8 0x3cc2b2a199c64269322468fa6d2249c8c9373348d43011522a433952cf14d3ea75424dd1f2468fd2522ad1421a4a7a455ad1)
(br 144
(k 5 8 0x1664da7453453bce327d091c05368ca848c956122af5a848b3c85a1e91a9e2ac8b93a7542ad)
(br 81
(k 7 10 0x2b4d14ec9c22552569825ed643e88912dac97a9156aac55ab67d95b525222249d33c525e66ba5826d827d2f4a3a1e80a768a4fd2d0fac113f8693f3e93a891f691a6c4ce0249d3379c642a5124b59e4cd234eab6b2a1)
(k 6 9 0xfb136448fb6890b2330f50d14142568b52853afb478af2b435a85e7272325a91922c9b43d422b4af14b2ae4ea17990f46496a3287a86161114b502ad27ea92445b8914788f33e7e33a85f759))))
(k 7 11 0x2031b196284c53467287c8c92a330b20262901123255f82fd4e7114a4e9827d8cbcc56a022b4bf57834547015584dd9ea30a125ebf5185095a1f5a2a32fd57018d88083da02a348c8df629e3ecab9285596a87a4a842ad42ad10a4652648542a518a50891116a1116b5568b52aca18cabde727)))))
(br 128
(br 140
(br 127
(k 6 10 0x19e9b22c82b0c4da96a31395353acb196116a5a5a4e15e7b15e2c45d50a2c45b2e46f3153504344a135d365e2cd621b4ad2f42ea85465057f1b058ce646147398da4e2c429d46a12f67efb)
(br 107
(k 6 9 0x4e89d5e9968dcbc518a30da42aad6214ea30a336ac69a22455ac57a20a51b0c5ea0a7b16251aad3b2314658a362b28799a5e0dab13069a28447ac57a564b6ce42ad467dcd497d353af3)
(k 7 10 0x1f562f315a16250956f30a1799572357c9c28e9a4c8909f54222caf56856a84af5a8519e6979f425f593eaf5820691f556a3159508aca866693bccac85ed650612b52de61a57b5950cbc1f4934c849ab223e466950c153ac3)))
(br 76
(br 130
(k 6 9 0xbd0bd798a0bcd5f271967d89b0a355abe4652499a56af79c749c939658579ec56a2c97a4ecb799312469f85fd3667494e5f6ff23e95a660d151d35394be461829b22c8fbedfe3441851e68cad26c3)
(br 95
(k 6 10 0x46ccb3cc294559969191c9c9091b40d233ed363cc2864323578ab24ccb40cf318b233ed231d1e6525315063648d96292a12f445b2df6ff)
(k 7 10 0x1969388b61ad432ca17dbcc13acba58a122df6ff047b2e461972317afb79865c8cfb8e850bcc1a32393aad5e296cb0a1458f6598d165c8c598d145bedfeb10c11a2ab91a1e3cca7c8c8fbfdf614a7fc6d0f1a2939e6618cb7fbec8d95eaba0848d82c31f6ff47421ac161a24619fe67a6d42a3)))
(br 68
(br 95
(k 6 8 0x2f465cbcf3043b2e5e2aca591c9c5a93a24cab48cfb4d83dc8cab3cc275e6fb48c74798a12ce364cc6594679a74a2a6299a931b305f6ff)
(br 81
(k 6 10 0x8d982970b721cf34b8ad2d87fab49d2883ccff8dac4c132bec13aa0d264e6189d6b88b26f1b2763aab1fe48cff3ce6609d7fbec6b9fe61c8e924dc30c8b55c8c5596e2de364ebee3aa1)
(k 7 12 0xbd1964d9666196930e6e2069b30cd6a11262744eaf58613ac3295e6b512f618d130c8dbcd568790315b1b3cc2ce36619fe0d68db5cff13b2779d2c1869d3593340d362ce362b29d65cbd6a0a14eb0c2b49d27e8dd6542f30b54ebfdf687079a2c911567988b7d97e3a48c48d22ab3ce4e296cb16665c8c8d9821d465942f345bedfe2ccf332c3d9e616a539a3238daac32de61e71b55bedaeb1)))
(br 52
(br 130
(k 7 11 0x7fac451966116b10c245a85e624435d62508bd48d25397dcfc246cb2669cbcd622ad222569c98542af0559f4ad15afb58923256f30af9586b22c9b99b0c9592b619f644647490fb4d8af30e573950a743ccc34e97a2f672c1)
(k 7 11 0x33cbd182a30b35391668ac468a3a34468a8c1235911769a79a2b191aac6189ca8cacac6470f0ad4889d344c15188e9fe2b4d18d87d2b53b690918d9826558bec4be368192f61843b0e1e30d391e622d9f212c44593330d5a2748b30d36a39183fd5b3915a4da8cb127e8d89b60d65f6a1))
(br 156
(k 7 10 0x9d35c4fd5a1f73f4dbfc20a9b4e897a6e1b3115a6bac41567d6b8b53edfed120a2f450a2c18d4268a75864344da74bd345ae1e665d2c26d7b2341432d5a4ebedfe910fb2d4ab4e84153655a145596a82a75823ec7d3447fabc28cfa2acfb1f655b453ad75883ede67fc347d8f35a95682a744196a2468db5d560d6b52ad36bd488619ff0d09d2f5872b16d4ea1a5ea6d4259)
(br 80
(k 6 9 0x12310ef3869378ed3c2ad5e2c5058e891a3b2113b0561cac9196a2aca321df623c6726e91a8d869b23a588ff25699b0e0b070fb4147da371d5591b49e461231d7992748c519364594d7dccdfebf)
(k 7 11 0x5fa0a9320a8b1f61fecb82a7432d1648c4991ef3578f32adaeb5053ac6462c5f614afb5f8f348d6a16af327e4ebecc38285fbcccb1235785fc8d3aab053a8e7e4e89d4fd7efbb38ab20a5fa4c5fabccb45a441aeb12fe46c1)))))))
(br 136
(br 104
(br 142
(k 6 8 0x1f6b1484978619569d518af58ce430d465897e30cd72c4bf55a2420c9b24cea48cfb6786ba24832c4a495e4ec8556a9)
(k 7 11 0x2bc7d956d72d4a5131958c32be1e6baa4225f620b2b43d3950a4e42c87a944494b41552c39888924d2f415af2d091a6c935087f986fb41833a84fb49c4d8fb61cc6562bc7dbfc559f6c39c838912ab2bc21d4255b0e1e9d0d730e0a0c3a294aab03fcc34ea84abb6ce4b211e41984828d75ad24d20fb7fa0c3da6ca330c8598630cff7da1d52ad))
(br 80
(br 97
(k 7 10 0x2a46910e41b3c52d0e51a249ba9621f5952c678894ebed0e13a5ea3afb5184697a4ecae0b310d610f4e9828717b2f17b4b4484190e67252732566b54c94a585e99c9d7d937217231394753afb5191d0694eab64248c4999e4e8cf45cae0b49)
(k 7 11 0x1fe6bc0c6b8a957c2c3fe1624d2311da4a4b034d92319f1b1266790f0b598549d449c144d9fe6baf4526361a5273fd3a57a1d96b52360e6b324c5fa8e16a7093959498da4643cad25687937313fc5250ed71571d85a2c399662fd05272b314785a8d36073448beab2c455afe3a1168d946ab42dae26b4b2376927e6ba3b4913f51aa45196282a9256ce5fefb))
(br 98
(k 5 6 0x15e6baac8da4685a2c5590f85a9c2fd222a5fe156b11fe438a955a8daefb)
(k 7 11 0x5a97f1b0bf126b112635d0f59a1d6b0b052d0eb52ae16c317a236bd4b49a12d599369611b3f23b1b21621caba3cb4186d746b05463fd7e0ab8dc7460af562fb043936b51366baac6bbed5242cac97a618bf7fbec61cac21cbf2ad4a61c3d13250ab538ff4151635df623451a9c65936236b343ad421d1a5aa0ac30c351841b0cff43bed52ad))))
(br 130
(br 104
(br 86
(k 6 11 0x40ccb369f4a0a531d24448d56618859f661ca51919e5592342d4661d25433f0c25252265a2c0f6a3489473f84dc4cc30da2dd232967cb4659862c2a4c7451c4e16af)
(br 142
(k 7 9 0x22c933ead4558ab156af85a4428c30a4cfa2173f22caf50822d2642d6e7d12615e7d5bb15232907f24d565894e2ad5e126ab29caf48a6494a62a0889cc51f147499f87b18626cba7f0da32a4cc596862943295043fcc324c2eaad0ba9d255ea9)
(k 7 14 0x47d13489522471318689cac48b5e9244cc318aaf35e522267dc648ccac8cb5e9a6d1424c9310ab2dc50b0cd7b6ca42c493959af191fe19e9b24ca389849c4cc395885db522126ab6bd267e126b5126b111335c899866bdb6524acd78ca85164ac49b5c28eab2dd43290935594224d6a6921e48a655e7d24e43c316929189851d269928ea9988c524daf2d)))
(br 140
(br 96
(k 5 8 0x9b1e641b0d428d1421eca16ba7457898cad3629dae186799ae8d21c899ae61a0d42bd)
(br 88
(k 6 9 0x2f49d2b4559464994f3ed3a13940a8479a4d167d1f62727d2b51644c56bee7eff196194559f50608b539f4a693aa179abc2acfb9f8559267d5793ad7)
(k 7 12 0xbd27489a7e579942ccfb26cc39f94e4853aad1131872b1870b9f8b545819d864acf3579ae8d1fe89986339ae799f4bd538c31f63e9fe4d8ad19c8361cfc8b6789b30c26c938988522c7d6194f14e7d9c99c7d8878995e32cfb7f8ac99d396192f51d393ea0c4cd4f4395e262ff26643907596194f24e89d34faf316a4c5591bc696186919c6fa79474c5f61474d3eb5c23c619f687349492274d3eab53aa1)))
(k 7 10 0x9d1859fc744ecc43fc50b0e7e30d3a29d5ead27e4e95ec5099568d70cb56bfc918af959239fc76922bcd722648d3f275aead23a898499b5ae2bab69b55ec5948bd093489165eb146594932e3a29f1d15649af4cb949f662b11869c87f8cf61aa51a4e5292a53a06f61cac20d87071f66199e3fa6d7a0878988d5789d235af292273908129ea996cc58ac1)))
(br 96
(br 107
(k 7 11 0xb5146fb0a391a06618b57983e906a37dd3c42c7dbfc7dbce7265129919f69b06f21d2e25ca90fa61a8d1a2467fa8c3ce82b17d91321cb15aa242a49b4387b21d462f4a5538972cc3ea8c3cd0651bed6319)
(br 121
(k 7 10 0x10f28421d1253a8ca59172f14e0d637a8c67a1d4210e5fa854b310ca1568b3ed8a22c65538874a41fe7265508bd4b44882ea0c6b6185d43a85121567f20d7f130a12fcd6464bf3d92329c9ca32a14585097f314e5f6ff)
(k 7 9 0xa5c8d411425ea06fb94c4c26cab909fe26e7dcc61630d030a155c4c89986fb94a444bd4f618c310685ad448a16ab28e85bee2626cfb7fce47d88b112ab8991328ca761889a4f4d0285474da7ca6470f)))
(br 88
(k 7 10 0x91acc3dbcc9189935de6ab2267fc2cfb1e61468921c976bc6c285e62464e07d42d04b515aa189865ad5231e7197fa2c246655597e42c5397e7fab2f35a8ff3cd422fc35cfaab0c2a194855b5c99bce32af)
(k 7 12 0x91b0c7dbfc28d8622dfe28d9ead1870f090ccc538d74b0d645cbd8622c45c8dfef30876b8acab4f3509592b2d73fe822168db5c99a9629636f3988c529c9b47c898d779a16930ff85913559362dc8c8754da8d3943cf361a8430c919e685acccb29d1a32cc526d5621ca71073cd4ec350abe42a9)))))))
(br 144
(br 128
(br 78
(br 129
(k 7 9 0x53c55936b51275a8f6b30a1618ab9392f7ab0430e8a26cc397893bcc55b0e6b07232649a242c8c9a2f36b8a361d344884d8c3958b73dd7d931d14626c68a9e7b6b855d3e4e53d491ec2d692a78c5a3cae3b23)
(br 48
(br 101
(k 5 7 0x10eff2b22fe529115e439264755652b44939056ba3a2d498afdfe99)
(k 7 13 0x91aacd73fc9582ea2e0ec30f62ade62acf33fe364e459926b58585b2ac829922ccf27b91855c8c2d525285e61ed872b25279a467fc6c51d263dc2ee6af0ff598d728cb38584655f390ff47526b5798c92d45a86b64abc42d5a9588b83a8587571fe559661fe6ba4c7fa8c8c96ab38583590f0b29b2b61c7c7f966285054ad8646482ce5e6f5))
(br 75
(k 6 10 0x196f30f348d056b8f31e74d7f90b46d231e75732e3a08b32e6652d4e68bcdeb691ea8ea461ae93859962ba68bfcd7799dc659572ba68bd468b2de727)
(br 66
(k 7 10 0xd179b5c649335f8f332e0aff1053fd962675d79bd4859e6918cb99c7442c265ae52c8d5614ad11fe52a659632465a64d114aa7799dc539664bcff0ab3dc8d9614265cccd10f98299291d75e72725e7f931474ff8588c9eb39799963fc3da9e46a3)
(k 7 13 0x3fca6b0c48dae7fb2c618cb799fef507a9ec85a9523558559ec91a95963d45594acb799dc8f9eaa7a463fd96a320a32e462ac4d9564991959c2c5093165bcc50997236b895aaea123e50a8d8629a79c642d597230b34992b48d97057f91943c79aac30e56305e7057ace42ae462d52b47c95a85862d483a3aa11663794b50956f57992f3fc5a956f31562735d7f853d32ab3dc8d9727)))))
(br 142
(br 100
(k 7 9 0x30c5990b30d4a9315a39856b0cab93abc2ac97859862ac9b30cb34992b48c6118655c9d5eb52464991b07fa4c8d5648d66850c35290b29eab2dd0a5a84ad56619ac5596e1850a5aa4ebe2667b4ae4703)
(br 90
(k 7 11 0x1569b0de4989379afc358851cc83a2c9b2e97ea1206b1216918cf0a1619664d8cf2cd2769ab8ab1e69325691926731424da16920ab4893723819e412e938da1679a064ac4ad42f31562fcb326d2667c6e6e1864da844d9dc4d95aaf13695a3703162cb918bf26cb3116cb136a12b60a99)
(br 130
(k 6 9 0x12b13222cab4ad42f3049a64a13992f0b12e57c8c48d8656457d1439d25e61cc9785a4414f499188b658a74a54242ca4bcca4c8c4593357b2d3285)
(br 145
(k 7 12 0xcb40c508659e6bf162538d134aac5397e30d46a148d242fd5e2bd1b818b1658117795597e41d54a489b41a850a9908b30d4241c9b2fd3255822d4228428546b1314cf4ca14ae9a29715727a48ab132264fe9b292a78a1a3cae0679)
(k 7 12 0x25d2229eb12929942c6c166b72ac4cb3e3624485798ab9229598586a10d2508f3216294af79a062bd97554c81327fa5d2655c6c4fd4632e670b13303236f34884b9564cdff1b42c4353268bcca79a299c0cf2bf)))))
(br 134
(br 127
(k 6 10 0xb532465a962b43dafe66f31331474b5f89964c2c2669a534a6cfd5e25c45a64a1132459e44da4429c994ccf6458a12653685a499723)
(k 7 11 0x132bf32465ad4851924cd3f52e161328517e51a84cb91a6c5f8ab8199e82852b2e5e12a528a748a86ab057a64f648b2e472711b979592645596649c1498a66c98583041be8e9985c142668e52ab2b5099abd03328eec9798ab1964dccc3b8b326e06324ab57996990c926d5ea70772bd561d53665ad646d71325093622c5292a7b12a50a9d8214257c8c1dd425aa945596a26d2950b0522c3))
(br 86
(br 90
(k 5 8 0x265e62ad23271324da56156cf48b0c21d164d9668f885cd545508f926596ff)
(k 7 12 0x42cf3091cce6a9288295d91bcd5f2723242c8b26d92828b340c4164f1f3d92714550b3e56c308b4e47329b2357885cd485936459874d18745508b30f64db0e3e2570526aa6c8d96ff156678cb7f88b2baa17981072b67a8586f51e658d863cd1b40d562acc55f8ab30d0b878cb0aba787961a864642c50bcc508cf8fb0e0a91))
(br 166
(k 7 10 0x14f21757049c0d4b2b1a2a790b3ceae2c4ab32b5c81a16284998299229656c31323254a1871948d42ff20a8c895aac87a330b509033cd92324509929b989234ccd12061ee474f6b84152351a649994ea1325fe851036186b7f828616819e6d71423989b81b0c9614e68bcc95a461426b81b0cee1ff1b14257c2d0321681c3c186a75095e81c8d46c1)
(k 7 10 0x3fc64c2c35e16244792d5e62d5fe9714b85a3620a7920aa17aacc43c57c153232cf31370b46d4249cc33fc65d3c51d3352e168da6d6af9051deaa1798859fe7914e4dbe56a53c53cac3fe3681a169b64b0481996798afa18ff2bc6ba4e3fd3695ce60b23))))))
(br 134
(br 88
(br 90
(k 6 10 0x30460824496c1a399f3b10a5799e33d428b05097ea5798a120a79922bf85a4c19507488976baac15e9922c3297e42cee9191933838ada1c464ff79a1e2a6369322d4acb)
(br 66
(k 7 12 0x9fc4d0346c55926518d78f879bfcf535e3232cab24ca3948a327655c0c51ca69e7d0a1304af41879afd261ea8ca85463d50515e52a8441922bf65ccc519562ac1ee76f36083dbcd5e4e4a90f5295e66bc6636a721e919fe2cd1b6b851c8c85996ff2169fa36d70f6af8e8ab2fc8da165599665315229920a918c53a889d1c89ca61e1fecb2467f96f134191d3fca51ff071ff19119a3883a275594bd5e68b)
(br 72
(k 7 10 0x24c8b32cab1ea444f5518ad444f55583eb060623646d8a972165f98b07498a0c1d23658f48590b3cd9213152666f3828f387851956af32e477511d8d8c95290b216c99888b085c6d46459dc5183eafcf60f6bf25556af156295295fb2e460eef328c7a8655faad835d)
(br 96
(k 5 6 0x4cb5c348776bcc43cd164abd4518c945a94599563d527458831eaa712341b5d467d)
(br 84
(k 6 11 0x79ced0b2ac32dea08f926654cacc7995685a5dae2cccb529e453897166c9528c52267aa550e21c51a5c4caadaf1b10732cab4a84aaad3224d4eaf)
(k 7 10 0x24c49916a51161eaf399a5c2be3a7a8b33edd4438932b28ea65ae1463cd2e41c79a5d273319e79a2dea28c49d27071464c91349d0349a3e85accfa3d15e6b86b9fe652b4d20ad3152ed72be3a2cccf7a88b1fea324e44cf55094f3d485afd262dd46b33e850acc5fb2c266f35f88da16bf6491b87a4c498c551a5c569e64ba1e64a2d4b5d))))))
(br 98
(k 7 12 0x12655a9c8e8a548a2c7a8a587844d6e0d7037fa462fe16a3488529234ca8daec111b4c86ba5d058587f9eccf44d2319e91c6c56850a464682c2d460af91a170511b49c3d661ec9310f529ea6b9fe6f049c3d4a24dae7fa659644ca3a172521e46d0b197236ba6556a9)
(br 103
(k 6 10 0x1863c96aa10b37f89528586415234d88295695186a107591a0a50a6e3a25cc324a21d6a61acca710e1bc7721d86a17983dbfcc31429b56aa489931619ea12ea514a61a846194a7aa9de6c1)
(br 133
(br 58
(k 7 11 0x246a72d45989716a3fd86b341c51d373196828d371d1079fb0c59a0eaf82857acc5aa6c2bd4e48b0e46a90d74a88b15f5956861a8446caf53986690a7579ae61d65525a85fcfc44d5644d3661c8c7fc1d221cc970ee132774daa662c9)
(br 83
(k 6 10 0xa530de62ad2948a841cc52a0f4b25c41d42611172948b249192e2525d23aa39f89b35e36166324f74b48d5ea9085988c94894a4ed3122629676f32468284ba9632d726a52c1)
(k 7 11 0xc29ca2cb50a1226bf798b56bb0415ecb308ab92835d2ecb26c4daad322ad862cc9b2b56aa90ff35cde244fa4587726c52cecd74c8950952947d4db049161855916ad12e45a76b3284c24cc59a671d2969da66d730e52c9091508948d78ca0a6f2ac489336ba5d522647b244509665f9844eeba14a91618488c2bf99ca59293)))
(br 83
(k 7 10 0x11320a508a10f6af6490528450b2582c314a618af1263dc6d521fea11feaf0d74b8f652ced9208b7f8a19888b7a87b9d93582f30f5499563fe26122c920a5099255b05871f091559862acf330d92246c313b5988d3dabd520a391b0c2ad8727192798a51f49155c4c29556294bf79ced8329)
(k 7 10 0x2a46b99697055b5d5250881a372f64a945a9323d50f276d71367a9d5520eac32d49798592b31862ac44c4da77033eacc4ee064ede6a510757956186a550a4592284cb0f6559966f07b4a9664d89dcb596990f64db0d5329))))))
(br 122
(br 103
(k 7 10 0x2ca8b79c1c30d5a0832d8837cc4c61c0c5988b29c81b0d42f34ec646089b50855b04a5833a767242a86560b34ea9eb1186c13460614e30c95a2d421874b59a74488a7588c350ab5e7050c35688b1034eb0d4211622d42f312a1d542c36092b3cd07252475571316e1232955c0da32d)
(br 98
(k 6 10 0x1295b9ff1b27622c7c9533b878bf2770f8dacc12d549ed073066614a83a4da3031f254b2c15b137c8569410fa45d3e3a795882c9f29d4b58254911153290a9529831309d94c0da2ab)
(br 88
(k 7 11 0x10744ca3c0c40cf3a3c3c20cab25d5b19103608f32ad5a44c3ce8f251e6d114620c839054652ea10d6bf79ccd3b6508b4a51b5993b1674781881d1d574f15212679afd4a46497a0693c143e91637c3d662830720ebf4165220ebf0f383c1666cb)
(br 78
(k 7 10 0x44c898ab5390740d86a11034b4286570561aa44b626818ab30c5fbce0ed11527c8ff226ab539032ada243c82a232b1524dd2f4d455ce5830361c7c40cf3182839f2c32067fa5e5a28ef9146f38c89dc4d030a360bfc464d6f332d7e0539ad522fc49cd6a7608609ac8b50bcc3d87b4191a41cf9508a360b0c49b2e0b33)
(k 7 9 0x11b7c8c261a84d10619d65aa917e206a527f0750a0a07b619a259c15521868da8425c8394b0348b4461881a5c7b236659e70768aa65b291822a51a186a9569191f20f6af5498215a46aa4c161c1666236ab2a47995654c7652a7)))))
(br 124
(br 98
(k 6 9 0x3fca52bc52b042ccab3c851d7f13609f47f9455783ca64c13ed3417f1341a1e21691aadae9d23e12552aad4257882b5cff6587d4e8a332d52ad)
(br 86
(k 7 11 0xffaaad4a92272924a4b84692eff5a8ff1ae61d6552750ea4086954922a702374b59ad6262d5fe1feb51523ca858648b3c2470b44c8f987053484d95e6b9875904ba6d6a47d4e33c67d2d276189b999a4be8979aa9a7d8c8a11363cd0b579ae2858759136508a18583d957278f9f4578f342cc3216ab50a464a9d)
(br 80
(br 78
(k 6 9 0x10b2268588dcb50599a6cbf0f3998f385c1c3cd6a33d0b61a9e226619af351e66b9872d99c64899e62369b8f8f330d0718654a6e661864dccc559475f828e335724696af09ba5c1e1725)
(k 7 12 0xaaa1f131368cb2c5550f899ff1b1872d0912a627290578bf3ec4c7995e3ce271bae88da3299913949f69aa70852d487cc4a5c94b2c64898309dc9b2fe4a2fe635d3e857a9d332635d0c252d053ac951a10726cc426c942d4a926a529316a26c48c1d8608583b0cb598859926519864f13683aa48393673929d65b0b09b2451a21679b0e5acf))
(k 7 11 0x325052d5371f0bf488915ac2c4ee168fa7409b5597f0b9685fc2ca74690b186799af0512279afd3a26c82a9c9332c6489b136c9136ab89a0b1f026d5f4b648990914dad416d366ba760a15e6107b57d2d7f0b3ec948d82d465aa49b2d2345a9f61610b3ed354e3cd9e30c42d870f0a761bcc99b5c5794b928a79994d8f9f53b19))))
(br 130
(br 133
(br 142
(k 7 12 0x256c50628c350aa65755162548912a58a0459e7574b99f2b0c3b1c8c4b8ab61cfd43490b56b849a6661a75923144ea6cc354cc433d07398b1a7f49918935a93113f9492362d252228e9fd541eccf55a474913648cc552d1)
(br 107
(k 5 9 0x3ba7425de69189d59926b1292969314e95ac90ea4ea329898ac12621ee462bd82d1)
(k 7 11 0x1a2549823ad343a8c9269a32d139609255493364a743e98a47c469e6a13158246525598aaa84ad16b19a2abc928ad0cfabcae9215750b3cc10df0799a724642cd52ad0738f8fad1252524ea4e907308a739a867e09b3252ba4a0ea120e52d23a4992ad0ad3267f19a286895260d341d52a2684d68cb40de9554992525332470750a7662c3)))
(br 98
(k 6 9 0xa3b443db5cb30fa1563d926d15787b0b13da4dae19e930993b95a2dcad2bda27b48c0c2ba7d58820cf655abd52cb)
(br 103
(br 97
(k 7 11 0x4da74558f24c65a2ad3a95034ccc96a3e59d2cf69593348d36ad098aa52ac12322a44f4d8ad20c8b09e9b2ae462ae0615a8cd2de613b5513b4913b391e456841bcc674ec643ca7e47c4dcccea55424ccf3fb289b4eaa453d3a56a3b2995a844894e25491558918bb551223c90a33cacf3475421e695a344b52b1d54895a34a1142286529128a3091f3a9e55ad1)
(k 6 10 0xd1818ad3444ae4ea11a33179a444acd1818b3152950f6ad0b5498b63594946516a112b27e7b5487b56962d179bfc346469b))
(br 88
(k 7 10 0x47c3dd1c344b51e68ed71491ae57b464629e7959d744a895284838a11f646cb5784a942f320679acccb7f8a14c43ec6479a3f256ba74348cb274fa1f42ccfa9d6b8d747d22ad25615e508af3daac579a2cb91856d2491b46063cd03948d14c6671d)
(br 143
(k 6 9 0x15ed13d84c9ed3a59983031664c952688972cc9915e7faa53acb0c94d9a25689d2ccc1818345522a54e535314e9ec0d641a84954eb0656c3)
(br 148
(k 6 12 0x83c9cd7088cad8291a0ec34e8b31e7078e82be46a71ae48d074ad869d1e681c7692a106b92323a7927998c9444324f723618c9186a953ab4474d74b893bce0e2b479c754ed1)
(k 7 10 0x3045091660bfc8ca0e3d982af27e649a23450a41d421ed5e60b0c26e46608bf15257a54ad083bfcd646516a1799190fa9b0f69898249d92950f641c7b64ab42a6564d91926e463248b26e0e2a4a3159464d72760a858607b57aa5969d)))))))
(br 133
(br 104
(k 6 8 0xc3192a52b2156c952a74a5a1e91ab450831656a59d8ad296c9898c127655a95af2d039cfd5607383aaccf96a1e1ec559e4399439ca2e471d)
(k 7 12 0x192156a71568b30e3a4747f8ff2bd3a2a49d8ea9c2a65a33e3ab50cf96a3a2469b157074eb0eaaa12524e923588b364851aa4c9538cf2a435d56c923b495a88b21c43b3c94843a859ea907f55b2586ad0a98eb1429658acca5c1c96b04f216a55cb42ad4b0f549454ec4889d52aad9325))
(k 7 11 0x4943254ad112368c7481ab429c9694e41d3ac3508b120ec329d5a10748d8643cc952a742ae2640d8641d272d68ca464c7c1fe41d87554945a9071532b61cb430e071d5092322661cb42ae071d68829691a6d86a11861e5a2ab15661ad55acf27206bc0da32d9482864aad47468cb44b51d68aad52c5)))))))
(br 129
(br 128
(br 96
(br 122
(k 5 11 0x12b61a6719095c3c61c66721136946421d425f86d55d64c92b33992c2d2f01e66e64c2ebb35)
(k 7 11 0x11924a95c444a8fb26d47230b5325372f137ae851c8d0b9c88f26d3923e28ccf91d745a895648ab2a68750848956a151a745589b23c8ca1d42bd9a84793626cda791424d8a1478b748d12a31428c88987992872568792b48df62ccb72759295a6d644bc55cd57a44523ae9231ecfb1f6c317eab86c9c5099228df68883da54b11f63da8e4648d1946de630c44acc9292a43a6e16d7))
(br 90
(k 7 11 0x4dcbc1e6461e59e21c4ecbd67591e62ac1fc8f91b2d625f91b97c9c29443ace164651b79886bcc0de8f65ac646d72362453a16683a7423cf3a5883a7467a0ead979e58617e9d21679acd0757d141ac4d9e6d241c49a94d70ab20e46af5889b48d0b14a48d334ad5e1e499a56a50e641926afb4bcd7f1d)
(br 156
(k 7 10 0x59a46af2167981427db6ac458af646d705996e5599e7d50bd48686bd04d13ee36678bd49c5897ad791a443ec28c7944c3d19618fb43c79c65ae42c993eca5a5ec359851aac51a85271225e8a31a2b13db5e469d)
(k 7 11 0x589f44492520ec33cab42fdf71d156113253457e07f8eaaccf7dc6c5597e0bf8eaacf383abc4a61e252a37d8d13ed7e17f2530c8ebecf2494c33ec65b46320f6d124a9b648579367914b94c644da24fb0a11e512c3598fb257190d13c855b46320f6d164abc2254243cf228489089359e63213695a243592a7b64b0e9a0ab30e530f24a122ab68afc2a725345562bde661c660e9d))))
(br 136
(br 133
(k 7 11 0x55864a953a2cd2357d146bb0492a1a304b314256d155e272a108996c345fc95197f8c1224b16b8a1126890b326c9350912bf8ead42956a608878931ed92a5126d796896a732333e3ad110fa29562b3371932f14264d2d6628a9528cab112bd91850cbd4b6788ca1b4724b4b13a86d2582c3)
(br 103
(k 6 10 0x304549062c45895a55c4d222b491254b352bec16cb31fe83508b32ad5ab51067d8b57f8b528c56aad4ad116a53c598f647d1df6344952b4915584ed247d9571d1f62b69695ca542c3)
(k 7 11 0x4e486b044763248cc186ad41ecab91b442956e305562745292355cb41ae7b2ae5ac168b14192a513a49abe8a6092d304305565b89d21a55b068f1324660b5df62a43d9562950749cb4157450f72357855c3c2ac7b96923a2b254a9d0a535e5a21ca54eb05a24ac688ad598a134464a25824b545838a38ce2ba6c8f1ec4a95a7f91a758729)))
(br 122
(br 104
(k 7 13 0x42d1d18a6789d156c512264a26172d18258d0404698b2d509921e5571f12b9692d11fac9e5570ba6887844cb5570b608b72ad9f3915e8d93a2ac8d95ec99c91326e556870b46c89da4285e6648f33247b54d348d9962548e9e69d13b5fa269155c1c2456e1434aa9682a269155b3e5b29)
(br 96
(k 7 11 0xb106f30e0a3fc2ad924eb0e3e628c34159e08750992558ab3269613a6f82c9451875146893c90f09d37c151ec385ce41861eca379ccd3a1e7335884397a55992892740d6f351ccc47946272a34eb0e162ac8308399942f3085a3d4255b0d9f19)
(k 7 10 0x105504215121e6c36792530c9c933379393e8a5c2cab61b3d3a0b3508a52ccdf0b143331662cd3a252a144b0d5208324aad3cd9e9d58c642867230e5a166610f65987944b0e3e29454acc4b566c385962c9)))
(br 130
(br 96
(k 7 12 0x24e061a849b92a766630c4db5d0d858246267f986a1678d705bbee8e99a169162ce46199e13a508e2c313a67c4c2f5624eb5e4a2fcd733e1a3ed132bc28d327db5d8a35c2ad5e6bb1461a26cf68ca4267594e89cb0d9f19)
(k 7 11 0x4acde9d67c4cd724aaf15212950aa59e16630e46678b34cc7f986cf9ca853a09733d6b4524627566998af35e1621c7d67ce563192524341ec6b9d53626c7f61c8c408a950ace16284488b72acc350c8d3a25c5b8fb3d95723272b358b2442c6bb165a47d2d4b86b95eb10488a36bd265ac59188ca52a91458cad46198a2a48fa269194cb59ed1))
(k 7 11 0x489af392bc2265aa088589cc2d6a42e5a890c35496acf508ff14742cf2d72bd6319048a64c3968a6ce52d8f8a928430e5a226729185859ce562c909b7fa26588a5bfc99a3eb1314cf0c97f9af0b9c8a5bfc6bc2c30de6cf1351ff393e94ab18c84da9455986244c37dc9c5187da8d8a50519324fb58b5c32586325562fcc93ecab5898a67c4e52c1)))))
(br 135
(br 128
(br 96
(k 7 11 0x4e5232ccfb0a348d4a28d2357829e231b7aaac1f485578b36b8b316f3092e53453af672a37ac2c9883da54a38dea3538bd444f517a889257ada53a4acbd07b4a86f51a9c5ea3e888591a5ea9d9c90d0f61ed2a438ab3ed46bd938872529aa8c4ae72515398f887416224ad057aa7442e329595e4c4959134510e5192b398f9eb4d43452d3941895a850e518834aaf4c2c3)
(br 90
(k 6 9 0x65aac21e16a524632cab12659c2e8aaf0895ea0a32c32d623ca72ab919354c482ce616d714257a2208985cc4858338e6a12f5f6f943895d142cd5e5e92650ce60ac3)
(br 156
(k 7 10 0x55a84162cb1414494eab918b141616d716e559453d61649e46af1f628c5ba46b1658569f3430f58dd4c938d16bc8d5616255a0a5eb5c5e8bd82bd6162f4569e450a2c91abd86911562cc5bb2c59c2c91aad5e19655c8c2ce962ccabaca0b0b6b8ab15355be5050d155850a8d0e4960b0b7a83dabcb32ac859119888fd2df28723e566164c62291a542ae4647cbd3d616445f6a32227a8a195c15869d)
(k 7 10 0x42cc3162ab1055ba161eb0b4a451be55620ea1619f43c8c342d1230e52ad029e231b559117d8528d157922ab2dd9632c5588943bd465abe16294b33e44451f7d88fa2616958af3d51f041a265311a598488c9d869d))))
(br 124
(br 98
(k 7 10 0x2acd7142af091aadae1571b3cd0b7aa8c98942688a12adeb130f3252ab688f5888f514abf21679a1cb2c4e6235c50c4cd10a13462682cc4408a7508ab68bd6729d1e65588dacca0bcd0e35cf551846d668708751857ca506f324c4368298aae26504989337ace60aa915e7a9f614af34588747caf14ea0bd56649c5bc4cd713985bd5464d50d1a247e82af13b94a3f132829a851a271f9cbd556c1)
(br 133
(k 7 11 0x579ae772fc3aab4798e64e52d6192d415aed10d14397e2fc53d155e1532d22345618876bc641429d8c8d70c254b0c5aacd12275a211a8912d6892d27542c351a0a2d449a7425d3b2d5fcc427447d3ac19a84eb063221cbd0a3aeaa461aba9d98852d86999a287266688d18fa8d059c89d20a51ccc28cea23c51a853a44b0c272a34eb465af5)
(br 143
(k 7 11 0x20aab2723ed82c3089ce465ad52d508c31de1a30e320a19cc4cc37aa4c3ecc34388dcc4ab89830d13a0a370d262f55491b3442dc9d922ab899870d11b55986f59c82a586fb1f661a8e5a891f621c61a5aa34492d8c889a5aab0fb96b0da21a2ab30dea9d)
(k 7 11 0xaf30c46cc179bd461c4c2bcf5799870528a28e5a14287414a3988c34ed2d688989a2f330dea9d07d60861af45598621ca32febaa198889ce41edf6558c350850aad5f450f35fcb5a215ef30a17db0c2bde6bf1560c186abde661c144ec41bec52a2de651d862448b274c155c4d4e0f344d230d0cb48953311ae6191b4e50d2744ea36a989a852729))))
(br 136
(br 133
(br 97
(k 6 9 0x11e8928a1ce963057a0794b5134305f4ea2d569502fa853a1b4c153839aad12a31661433106950b053a304bd574730f25654b2baa51287)
(k 7 14 0x514254d13693b5d044a8cbe4b4a339aac1a2a9226ba274c515954a265a8728a968e668844cc4d1aecec4656a688bf314ad059992bf2b4c2398ad54c9492c668aaf143919661a22249554aad4a2ac7324c51ab449946bf48c741a32da192d0d155926a93045992687ac8b324d62d709d98a56324b30e64986d51966a93064a152932ba3a95658acca35387318252d539c93943a8da2f5))
(k 7 13 0x13b48d62cb18a2963a61bec262628d7929a2294d753c8d5629d660a991c94d1658a32c4c515ca735df6095284a782cac1b54652cae152609eca353bed87291661af23558d76586089d82cad86224b11469d166314e73b0a352c74519821524a9473f28a79305124fd314eb0df71f))
(br 122
(br 140
(k 6 9 0x187332c423731548a94e837a8c5197e9d609472a422c86a0e66c158bcc112850a399a4a9d5089328c50c944e53a21ca344b0c5998679946a75485eccd6228c52d47250f621d473310e51b0d830b)
(br 156
(k 7 11 0xc329c166a14c60b0b1865581527b51a9c4c556c579821cda3d912a913155a754b1127988955a8e16d107b27586628a34149d28e99853a2d0225b4755b15e630c448a14ea1ca68bd92d2c495661d49d61c142f64a56d5396a8e16c1)
(k 7 10 0x156f362cb4c91e6c104a9472d448c341429666a3bcc368ab4e89d2b28996c2d521130b093858a72c5e691126236f34154e58aa592054a7666c307b24ea72c66628c5190ea962bcc2745391ebd4b552648f32ccc325aa344c2d8331)))
(br 130
(br 104
(k 5 7 0xf323ec3152b11822ad5279b1460843956a996cc46195630c658c555abd523ce5a4b58329)
(k 7 12 0x912bc56a63450ab2cd1d246d79286d1f51d62877869232dd5b3912d86857ac4b328453889bcd630d9c821aa148895a16c35496a9316a54a9c489525aac444d561f4a17988fa54a161a7662c909d9492928e53a6685ce64a4e42ac1ee76f330e52a78688697ab10a7558b129de685a44d71421433342c4ac7d3a0debd47d4ec39888735ca90f38694f96ca422ca3489ae29ef32ad0b57ce58ac1))
(k 7 11 0x1272d2d4498f353aa444d56156916184ede689ca52618689226a92d54ec928222479abe5216689cec35df62ce27291298987b57bce72b109da62f353851e72f3588ab3cc4cd5f3962855c4ca5b0c2dcab898b77d9e6b11660692951713558ab14f5794a8b7988b28cb7294d77db1444d56106458f73b798a30f69561a9e52c1))))))
(br 128
(br 156
(br 90
(k 5 8 0x15ef942cf31ae7f8f942cf31e6ff43d2c659235789332dfe6bac4439361269b16679b5e1b2f)
(k 7 12 0x1465ebfc6597ad706911f6097a7d2b5fe17a7d6b8439e65b97ac17ac6451a22678bd858a32ce5e17af579859bfcf31e629af37fd2c304b33e87d6b8a74cdeb2f8c84d946d712a51bfc6bc9646a12221f2af35c91a08d791868c446bbcc1eb775ccf6345230b1e7411af23ac8af2161746f79a46d72b288bd696ab10d88a463ce4e48ca694d50bcdae27ea7d3491264b116229a4898ca356d2dfefb))
(br 96
(br 162
(k 6 11 0x4a845bcc5a992b317eab429b42bd2725eb233c2cca355ca4599470b146ff1f298a52f3a5a5e7d051d2dfe21cbf7a8599e6bf3ed191fe4db250a2ac7faccf34b851bfcab3ce4e9d)
(k 7 12 0x1a294d3498c342947b1bc87858bd91c94a68d721687929843fe4a17f234be1b272621f4bd17ad726ef5a68d72963265f3186a5cb690b3cd232fd2f4c61a1672f25eff3d69a851f6919ea48c91c9cff26288bd57e48c4dcc46ba4f2510b3ce6ef5ac91109d7a99e17e55992f585a47251e693ca464a221eab328e1628dfe53d0d325e61469b91cc6975d))
(br 90
(k 7 10 0x21679d2c4d90e5f879112876b92f93c3458aaa4be923252e156225e628526b12fe4f1d08592324d7e9b9881e4cb58c8dae21691d644c61691d2e4a1ae22622ab1129332c22c9b91966798792bc9149afe3b5d10b4bd1264848a1cbf7c90b3cd5e0bfaea143e57e97a5c319e74b7f854e22ab1fe97a4c2fdfeb33ce4e3ccab32d2f1662252679afe3b45)
(k 7 11 0x4bc57c2c8ea227caac52dfe29e8549d562ad0b3fc7abcd2f19136438a78592b29d561a217c877cbd4af7985924a79224f9465febf1e652c3a9e643afdfefb13618d56498af79b2423a56b3d4656511474589261b4af4754679d055610e633cc15a877f9e6a37d89b32c24e6b26f0b55a8c1fe7ca53274e88921729142ab8ea4c4292e7cbcd7e91))))
(br 124
(br 121
(k 6 10 0x9a97e7dc4c464fb89b3c4bdeb330c1182244488fa93a0aac48982bf29efb89ca4509822fda218aa90a944cb6622fd5e494d1099a866e870a13466ea31426495546666539a32f0d19693760afdeb0b)
(br 100
(k 5 7 0x44c599f62acb3a58ff9784ea6cb9a4cab89c7c4bcbf15eb31ea6897e933a844bd4aeafd570b)
(br 86
(k 7 11 0x4bbfc2452f0b1fe28d22cf045a847d9a47da45fe12950a2dea9d13a6789b23eb34b8cf93ad43d6163fd9e1567dc443eb448989b22c99a8dfea14e8ff0ab8f8ab67c4d6a0ff8fa1667d2c225972f1f60fe43c7d57130872ad1228485a3eab4e87fa859ea348ce41432f48c33df7134d8f54bc67c4c858a16798a87598893147fa9c7fb3d46a9)
(br 72
(k 7 11 0x16a4d5f63fe5b1f13628d4268b3c2243ca6c51a84bf10aa5b465b0b096a4cff8f89b25aa13459e097a4c5fa8d43450972d536264b55f9432d8585ac7ccf1565096a126a12f457526b55fc2cc20bf988bf509a30b1f624d7e2fd431325af594d541ff1f33d0ba592324c344b585b2e5e0fb4dcc50d156890cf98a4e47d337fa84d114255bd5460d1949418faac8f89b67bee2739)
(k 7 10 0x508a186a14b5142a921a6288715685a8d4268abc4bd6a2d5121372f23e4be66a35092f68bfc2cca35089bc2d4b55bd426c938f99e10d3447d8f888a1c7d62d0556314cf19e8fbfdf7131133fdf62262a53731136d15a89ba470b2bc6593649946ff04dbfdf7132161a30b96bd54267)))))
(br 136
(br 133
(k 7 10 0x23b232fc2c4bf988b348e922c4bfa1b246092f918a1306320d72be1a54acc54a4d92a71ae1aeab17e3ca6e4614a67cbcbf1ae7fa1d662c51914a8ea847f92264a3a8949ad44c592569ae4e4c97a89bce63a0a98ea94a1a6eaf35e5ad1)
(k 7 10 0xa72d47f854ab626fb2721929313148a72ab539a2324919469116e2b455a459f1335df7290b3508575feb30a986a4d9230460bd5563d5a2554cb2cc498a5598aea4ccf939ae26cb599eab89c356a2cca315a5b99f13059b268a9cbfdf71f))
(br 122
(br 140
(k 6 9 0x60bfc58ca44e4b13065e2c5e73309d9433954857bcd822c4a93064a0974ea7254a84b119279b06670b)
(k 7 11 0xaaa44f30ff3cc4dde70b509560a399a16f35f806f51cde16a1216ab9cb042a454aac499467995955ce6164cd0b1e7295f89304ed129194aac508bf252ab62bcc122ab94c1c304895192652c9c8914e55ea3559493cd295fc2e5ad109cc35e613159bfe3e0ab44cb42acf34b5222ccab0b1aebcd82254b154cc4608b321af3a58f397ce6160b389ce445855a244889544d529368cb652c9))
(k 7 9 0x2c45496257bcc53a1642d62d716a54962226b38f82bcd758ce496942498b15a83aa6d533185b2485899a3ea342e72097a6e630b64859c7cc548c1bc64a3298d2d670b6b8b11565097e4ce72c526289b3c4bc45a9658c65ae0a12157ea598c2de6c1)))))))))
(br 96
(br 129
(br 128
(br 107
(br 81
(k 7 12 0x10f3ec4d4d18ca1e7db0c36b3c3ee8e4f59f1126a52c45697355a89bd344de7aa6d1c27667358cbcc4f85a9b49f3459e47cf604699c9767d9c235326196a750994f99f253584eb44448d69909d50bcc4cb0c619a294add360e62d94f35b3e364dc9f4cc3d93e29a5b5bd1df723)
(br 144
(k 7 11 0x5b986c9041a954d14a9d8c81ae97350b314a8326e7a2961b3b5a8c306b276769b64bcc86879116a59e90d6482c4fa6894f52d3414b574192e22c9720c9bb1852a6e9f3d8c8618c3a7d34459069da9f3d87c2c1ed5e1ad3e618b54547b5987d2645bad42d6766b16a3ba753723)
(br 88
(k 6 9 0x1194c9150af91cf56a2dc977da0c16f3317a36c96322d3250672d25b3eccd9246c9ebcc8ca473b21a465239eadc9d86f858aeadc2f6b28f91c956a28e9dadc99a5df69b0f21f59243d32b3)
(br 74
(k 5 8 0x30ed230d2220c9b99c8c46d0d94a6a0d75d2764ac916621c94a168b61c3c9e8b726e524f622fb)
(br 67
(k 6 10 0x24479a173317a26cda20c9b11a9e995152f667192529286599b2426b1985a36459354f48fa4a8d94b8ad64b616c88a2e7e46c47e6af34bad416c8b61a76116c32ce170f)
(k 7 10 0x4cc4d85b4f9668d04d95f0b9984693a9f2dc642d9222454afb0c39ba362769b46e461664dc6c164bd8ca468f8594b2cc9b27691a7c8ca3659e469779ad4a682bced4d929154950d536464351908b99c55e60af36d750d948b72bc7da7c6793e5ba2c5a9129b0f35aacc3ed3e246b71ad36590f3246b74d90b57b467a79))))))
(br 97
(br 147
(k 5 7 0x444c943c4f63243483cd61e8b4ac48d359096b3cc3c8d7239e8cf26e6b51aac19ca394a5efb)
(br 122
(k 6 10 0x2466d26ea348428e721470b9284a97b3326a5ea8e4626a5b17b3321691a6aa38c89d90a84519563c83ca3c508f28785c3c43a5e0ee5bd352ac9)
(br 172
(br 53
(k 6 11 0xef5723e55c8ad1e5651c8741e671912f90a4a41e6ac91214f44795c12b90d34bd5099e8e83c8c3b84dad251d1ccefb0915ea9a42e7a142952f67207751ca4f310e284b547c2eba26d4b4ae4337)
(br 103
(k 4 6 0x15709099e571920f2325e27ccefb)
(k 7 14 0x46428e8f258795b8a120eb337c3c4ab2451bec5a92b4ce3264bcc5a9927dcbc284b30da8f3c8775192b3ed2b2316a3e85ba54b346859a34a1a685aace7b0b192508ab8cf5d13f4d1367d9673d3c8b72cd2a284234bd99c64c90da4bd7ab52162dc3d0e26c465373342c48eba2de9b1f29a5363efb51a24234ab5991e0634da8c955b88892b90a8450c64b53242867252d2b888a185c3d0e9d)))
(k 6 10 0x5c8f32ba0e9f14220e6b4aabc5195e234fb5c8c93ed3614d2f53f2f29b2119ea35099c2accf888b532488bee5e91a4277111485425aa324cd21649354f52b42e1e87))))
(br 122
(k 7 10 0x90c8c1369528e46164bd21e8c9929585c944f61e484a391b445e99207990c8eba46428d6f232bac992acc285162446d4855627ed12434f2dd27518519f451af632cf09bc8c91c943599e85cd492a334d36897a468b1166b0852e516689335524a4cace7a12142c48c8d1668d2448523aaa641e733379164cc653abf)
(br 147
(k 6 10 0x246226b27c5a53e5ccbc2ba9f48c8c358fb1226b4fa8c28cd6ab1294d5112e516245562533d8c85aa425282fd6b3d48a2c9e9215c890cf522ab91b3c5e92343cf621a1ae7ab51e61ee475d3ed72b3)
(br 157
(k 7 10 0x24b4d0d67dcf426cce4bc845347dcf5624349d29ac590adc68a4a1564bb44b59e8d10b7918a18ca2cab90b3cae8b52325ac859e06b90d757e1ac5588b5ab3c26da2b7123ae96ab39e9574848725c7db3c3ce5290afc17f5d459397dade1ab923264a1e06b4c9ee4217a6b5a8ab236873cd075f88721e4da5425687d350d62c843ea1a16b0d16a7d4dac56eaf)
(k 6 9 0x10d1118692f48cf342cd73d0f32aca113e43a2cd7350fb09ea1b2390a5c9aafd162173d16b3548556cf))))))
(br 122
(br 103
(br 140
(k 6 10 0x2d9329f27607daba0e6697132ab0fa8693a55cb64b4509ae9d908bf2acda142479ae972fe668b099a426710e5b22d4255b0c508b725c48e6685a867249c4b97e4d55950ccde622c99d2daea3)
(k 7 10 0x2172d1224b91f42d460d685a8e4612751c8d56266a31466f1464884ea458a2acda99a2c4cd42246a36bb0e0b3905ad6545cbeaa4ede630c8b28cbf25e9da5cab9684b942d11aea330c629722445bd557e4349d50a2c106d15b8912568b83aae4612aa32ac30d732d13945c344597e2ac6b98a50a2cc39ca760b21))
(br 133
(k 7 11 0xbf17f2d24a50a468790d6488b28c2dcd7acc94284ab3156ed10ab369598794b51b0e5a4942ae8f92adc5991655e4ad70ce1bd0e224479d56e1b49d6bb0e0b3904b90ea39c939a790f92843c3c1bc8799bcd7e274416726d28c9cc3d6e0994493a25a89276b28724a1b6730509b99ac5ae08f4acb443d1e5b90e4b4bd33a2430a743aa1e79a8d8719)
(br 98
(k 6 9 0x799665b9560d72dd17474ce0b391a235d3212e3ca3ea3a656617e4ed6f230b7a3c151651c1a2b7a3c8d5721)
(br 88
(k 6 9 0x23e99c3443e82a38f335e67191054d825cf3230fa27d331f0fa45d1d6620a9b0798693a992463c9f5ae22c35a644cbcc4347d4dccd7f21)
(k 7 11 0x79a8c3ccd751b0c25d3651adc829e6ab25e2de5ac90da51a1e13e7f9e6a36b8ab1232ada2a35b90f14255a8d87391395987fce5460da87accb70faa3a0a6625a5b21a96a8d87190a32ccb730d4248d562ac1ff2d41566991fed115650b0e422cc87a4251b0e324e44dc6421e3221e879ca8428642246a38cb5c137233fc28d32f390851936f38cafe669d)))))
(br 136
(br 103
(br 97
(k 6 8 0x4f452d3e28daeb51464fd472d8a3a7e461228728e67a5a843391efb0909dd074581e51644ae53e41c83a8522ab)
(k 7 12 0x9744c2849f2c4b6d712e7d94268848bed8a256972fe4e0ea97122bf7f8bf14227d2e5fc845f942910aacb50d11f3d4fad57214f90a5c344b990a7ab50b59ec64508b94fc144fe0a9ebedae8b06d2d521419222464e16e2606d90a2c48516751f65aa7c1f46d4584ba0f3d5a9f6915caac5f9254884f4b5a5957478983e922a12d4bf7f894b443ec648b1a2284895ac6daea3))
(br 133
(k 7 10 0x688835aadcb48b5a392510662b456eaf21e5f8bf3e88711e5f92d4f50e755a8559d5a2b9119929a25a8aea4a9b6492d4645b92ec95988b116c95fbfc15759478910f30f5b867053e6f4950912911595095944c3d0ec321e1ecea1127921c955b85092e7d25a87a3243d128b0a143ad56634443ad4ab99206d8ca1d6ab14d8bd21d86d7)
(br 98
(k 6 9 0x2ac20ad74f9568b05251a8b5b88b5f820d7ea51163eabd57250a528d6e17ea52bd56d116912ab9139a3c4d6e11651d469f1164e41d4b32d51addaefb)
(br 88
(k 7 9 0x1930d2266bbec64a261f691d75af2509b6bc548790f7d96a5f92143c3ead55e8982dcf27d13e5b946fb1461f4894dad5af3d0fb2cc28df65ab5e7a0fab327ad78c87d16a7d8b53ee26b71921199da469b5a8b716ea37db5e1b47)
(k 7 12 0x1f626da2ab2cc1128b28efb89adc23da25595924e52c9bac99ca4a4542136b764b0c929a20ae83851adc87a4a8450b458610e8793eb31053394643d0e43d4728e5721e87292959f6b715687c1eb2c3292ff03591aa3a4835a5aa36887dabeb730c4f9462dd37239eb5d1315)))))
(br 130
(br 103
(br 92
(k 6 9 0x10e27a4f673594fb0ca1a7a868914a421a97a7c858a49d0d2864b69e86c8479c649ea1b3999a2c9c90d344c3908a7c858aab)
(k 7 10 0x9ca52a117e9cc942465fc8516c51464a556d11a22dc55b453948c4c4ae3209145a8672ff1462675916a1e75999c652908d2750d2095749e67395083b90ea912779a8c48aada2c30345194bad45a9229485acfe32fb41844ce51908948add162729f2529ca858630c4a64a286334b25212dacca696d1232a5a2d46d7))
(br 98
(k 7 9 0xb70a322d6eb90912e56e2dda2af0fb3cd463ec52c3dbed46d107dc368e85a2d6ed709721e8b3ed721231322622e667dae56e1169f246a309f2dd1628c51addf747048add170b6bce45b9a22dd2207748adc4583cadda2a36b84bacc5b92b53e5a86a2d7321)
(br 88
(k 6 10 0x1292ac3257e13a9ea1a915bc4c4d97e47d4759bfc4aabc9493944885ce52992849e8e53c0df534dc9617391327dca61a1b632d7)
(br 78
(k 7 11 0x28ed703790e5ba54a161ccc23e4a2b2a7a25256bc2c2fcc3998b72fd1f1af0b92c84116b78982ab593254287296aaa7a286b2b76189cb0c30cfb4acf43786d5bc95af29087619ae2dc9b13d8aa4221cb799b0c90b5eb319)
(br 68
(k 7 11 0x21eb310e3ec8b23268a0c2e517335bc4c9ca32ff11e2f4d6272ff9b90e4cd6ec305a917479e9296885aaf632d71225c9fe15943bcc4396f0f6186196ea326dae1f643da2b70f3ac9925bb0c4c85ba8c9b688a361b5e5229a868b78ab0ca08bd8ab5e331f12e2d50e21d7e5b81b45daca1c0b250a6e66344dab76189930c26d6ed127a86ce4619395ac65af0b)
(k 6 11 0x14259c645bb4416ab3438d15bae43386d1750e254345194e51aa12cc9c9a28ca3d6e142688ba87a7b0c5c84acf457b46524f632d7))))))
(br 103
(k 7 10 0x4b5194847dc4c61893c654a17e8b3ed235ca7c0974cc8490c6506232972fd7222dfe2d4a161bcc51a4228d29277214b8a3051ad49941c864605aa0e769714a5a8b990a2c5ab0c4490622d1b3ea8e3208b5bca5f6d7)
(br 98
(k 6 10 0x79ae4b735c7f9ae4ec6ba949d956b9458bf035c8d46d74cc8421e48bed6e0cab73cc9143d5e2464e1475189128ea6c3d16b78983da8c8b08b28ea35bbedaf29)
(br 88
(k 7 11 0x3ec7d9474e56a2d47d64a6c648fb136c994c4c5a89b64bfc3ed0f326260fac97facc26685a447fa16294ff79d24c99087f9f4a58c83eb244da945b9931349e52bf02d55ef34190f13ec925d660f32dcfb192664843ba44859e63b96cfac921647843c2e364ec8ca730b3fd6e4f5e6b51338c82546d99ade52fb4d90f079a0cfb1909cdb5e61365b7fad416f2991bed46d7)
(k 7 11 0x2fcc3087ca50e12228c8b87ca56f132665192279bfc998a5ad5e659cb73fc26d6a99bcc87043ccde652c6b7fa8e32186b5a26a394b5c19287a1e267f9293fd6e10e5b1fe4664ea3618c32ccb72465b9fea30a35ba6daf1f1e6325fe618648b75ad2c64ca45a92e3c89926c97136b59ec65af0b))))))))
(br 135
(br 97
(br 83
(br 125
(k 6 8 0x8fbe48889eadc8688547df2889ecb69507d8ca1a20237cf5195e8a69ec5b27a106326f8f8bd1b622a3)
(br 85
(k 6 9 0x41482a7a4f5a31f4442260abd13a4c9631e73d42d0af5088ac685133159e9a221487298829154f57a3463e7ac4cf65b)
(br 133
(k 6 11 0x531053389eb24fe4b2325090e4fd4f55c344a9579ea5eccc5b91f4b82a0c9e8a6a527a9bd2a16e830f5429126f828d114ca6a7ab74396c16d42a3)
(br 149
(k 6 8 0x4449ebd4bd0a97a9312233d266f54294b1154490a6f5ec149494d8aa420f69d1318aaf60aa11925651327a5d4184cb24a13d850c553d05d509ed0eaf)
(k 7 12 0x48c6494328d128cc342dca391bd423e94c05251115ecc50d449334953128a98ca5a240451ccdea444afcc488a63159ec1417b5928df27a88ac7cd123ef58291f1ea1eb398f84a946a19482e946a18abe428485948d14c62a4563f058992115ef305b4a947294042e92a5192179bd511059deb311677ace6660debd436523d5238087acc491ce5119e85ecc4d116e91a233d8ac16967b)))))
(br 78
(br 122
(k 6 8 0x5ba5c7c54ccd0b0f652cb64cd162a46bc148785a0c9ca9652ca596e3e0d79ca8e6623caca1ca59339ca8e16a10b33f854b450eab)
(br 136
(k 6 8 0x13d3445b9ec82a2cab4ac3f91f1fd46fb0ab688a34796e2562b2678ca84419423e883988ab284a9acb450f0b)
(k 7 12 0x4a45ea529292d0fe99a16bd47e62890bd9993d4c6162625b8fa5441e52485399291525a28c5b5eccd1f08b959130b98a841f745428b616cfb5e889acc8f08728e3e7d05b93f4542a3e5ea5451d338992a47d332b30b4393351a86324b51f15645506bd13543946a168be44394642eae42c2865685a1c4f90e5b15627a226b3058a9fc50a8d7a1567dc5421cc28a96c4a927455122ac6f68a8e3f01)))
(br 68
(br 138
(k 7 11 0xab8897a9f2a42ac9f8897b4b0a1858a942cab3f8ab22217483445434b564b6872624b4a194c4c2233d2c845a2616d1b312233d5489ea7cab29ea08ab9e975a214247ccd0b10b439ae5b1ae598f6859567f5ec147da1610e5b9236b9ecab3ee3e8883e8f655a163edae5b91e1293da1cb786dbd42a3)
(k 7 11 0x2acfb0fb4f88755879a7cd71e63da1d525b20a8890543486dacf6445567da8c5592a2ad464b53d15650af4a9438a128c9e97a28e5aa90b74aa15ea3d51f4b4bd08f6b96e850d19697aa910a4b553291599686d7a97b3982c2c1fd7a27a9f1079eaac558ab2dc7c4fbd4a6a1aa126655e167da8c21c9f338b327cab3faf4c301))
(br 63
(br 133
(k 7 11 0x10549501101578b6ae4958897b4f11a549ae4b51f0ab2bc45724045ebe5110a38897a5155f392144b51f55df288aa52b3d25a468a9438a35e883558bd4f6024f44e6b32d7c92d0f27d2f62a1526f25a579535982b449aa223266226b01445314b4c21573d4c455c450a4f4bd4b5522649528c3e8955e9e672f5)
(k 6 10 0x262b31f4434f645956445f6b90559f62682851cb47d7db44345113d5161f50d2f47a8b63d8955e98515a58b35588bd2c68c7df701))
(k 7 11 0x1392e4a7cc45c89ccb4af4acf4d125a2f4accb42bd0237d363268816d2aa928c4a9a2af9ebe411e54d665a28d2d8c899214a911ea39882bcae8f19cb729ab28b9aca1c4396ea39cbd44a531a6a7a908a12968fa9eaf3d44a946bd9c891cf451af64e15e28495a568a3d4af1bcb79cd3457cf428c959caf4c228c7c899a8e9aa120a7c8d191abc51af62b01)))))
(br 89
(br 122
(br 133
(k 6 11 0x4e452daf310878ca3c9ca621395b90f1110e4bcc43796e43c667e464f34f03cd5e32113199694d53c8f98c5c4493217c51a1c64abd1e10143dbca90de6b95943ce4f325)
(br 121
(k 6 10 0x93be443cc425d32276655cc8490d8c193171927f15664a9e6290855cc44c94f21a3ac4a0a6a156a79c843d6c459574710ea798b144e6aa8993b10e4baae831f)
(k 7 11 0x4e427cab2dd8a4f51f53be44ed4e27aa78884c5216292153cf498a7b018bc6c37a2ea09321bcd71f4fe2d3314843f9f68e12eab16e8b2621e43ed564317097ad85ba2c7f25d5741628bd273258083787955a5c3eadcd71af258f8672964f8de10642b5d6e5b0a699cc934a2c37c6c52d398f82a696839e898d2c5560b39496027b1724e6261325ccf64258aad4f23)))
(br 107
(k 7 11 0xa724a0a1519ed4e45adc4062f1b0418df1f1fc4f56ea72d9018d9155051f1fc21a6194a0249c7ca167a22444a862aa73dc8c40488a2a52e0aa7cc52510629c809f2993d84a95283264df3d269194f5174949ca0a88898af5112be2b4f9485665b190afaca9f2508b4195e12b014ccf4f30b)
(br 92
(br 83
(k 6 9 0x53c88a2a870af8c88780a0b4d226416768f87b21d5e05d42aac4f85d43ad6233d0f38995e8f8892523487f2e8b70516a50a1c5aa9e8cc86770d)
(k 7 12 0x2be7b1716efb16e29e6d4385aa9e8757c2c7da0215f3d1f222b6d4f6234f85a0e7f10b96879d063e44c89cb4a0c7e1a1579dc5cfb8091f46cfb16e2d50f0b88a244ed1386a2227cb70b6ab46c7ca232315ef39e90d2bd1183886a249391b96a2249d5e3e5119dcf62e42c1e5167ca0b3b06f2dd16558ab82cb445abc4588b5589708746a2e1711a791f4b451c45f6c5))
(br 87
(k 7 10 0xf7233cc8b89f1ee470123622f1b4388dbe53e08745be5e6c505b9ea3621b4f1933d3d894a2f1b4393d0633ec643d8a1254879dc35e6a720219e324654e8b853a544b8f246b15012024451592afc5a87b1525096a8753c668a4452511143b14438f653c669f0b)
(k 6 9 0x4c52d47c45ca45389498b3b45c14434bd5388547d8af90892c50e2c56e1924ccf42acb5285e664a254e27483a1a2af158c857de6fb2ae7aa70879d8fb8fb15f27d)))))
(br 85
(br 95
(br 138
(k 5 6 0x21b131732d24679852d5e26a114a5cc448992745e4621af9465e6af)
(br 147
(k 5 7 0x1053d68f13037458f6202a33b894a82c5404fe4f4f54354f23)
(k 7 11 0xf926a9ea5a88a02a520296ae45c894c362642cc54042d72989c3676184d128cb988868c2c62be491c0480c34315f288a023d57836c2c48ac44cb144591941a269d117494a743922226a714eb13151627af94e8f5eb4b045d3e167d885ae60a2c4c50af919e62967f2aea789ca61a2e453e46af80848cfa2334786ac4c5247010ba9191146531a7c2dea85)))
(k 7 11 0x9ec452d5c862a1deb0b15e631ea57a0c2033b9084494f86a027914e41da222e9f055c825c5d5cc15ea4048285061b3b47cf2c557c8c1f28ab155e314225a30b7a90b07d45b14895ca8c0eeb98f93a12529a3c8318cd123e47d06a308594a0a2bdf24e5ea8b62929414869053e6ae853d54f13))
(br 81
(br 107
(k 6 9 0x2230125a445213cbd488bec2828f9f458a028fa64d1115afa9cf72308b9489d7c850d6c539a31f8293d27aa6ce50d22ef58d94d4b453c45f6b7)
(br 91
(k 7 10 0xfb14f21e230b10d5398a0f33925e021a31f26668cb6167dae4628a7b1418b3d464c28385abc48caf80843c5d8a273014f54e8f91920b3d1128c953250c245d2e54cc48b9a32d0a729ac522ce616f50b19091f7a850a9c58a5a8b162fb9487aa84b91425ca9c8f94ed115e7aa2e0a4a51522a7dc7c579427ab147a93350a75f313)
(k 6 10 0x4045c850a1b15579eaa745c8a98a314fb88899a74c57aa7c29d5e0fa4ca5deb0b0c529c29d431589853c34142869ed4f15578c50999887b8cc2deaf3)))
(k 7 11 0x8ba0c5cafc9d9115c8956b8adcecf989843676b12664f616267011f30b4a962d744d06b728e628f55381f6428cbd44892eaf2d8af2621f632f5858af2628c9a2f521a14786a648ca427d7aac425df213b8ca4294abe1a2428ca144ee7a59e66977aa9c2e50a14f132e5424650d57c54f6f3)))))
(br 141
(br 89
(br 128
(br 122
(k 7 9 0x8b1e5212423c9fc578953f85ea654657642a113d8b87f28eba29e4297090ce52f25e909576b539212ae4b192461fe9d5353d8b89d0f2959289d1b532bf2d2098d5e967d053d2e626dae92755c4aa9e7ac9)
(br 87
(k 6 9 0xb545c9bcf49ec648bafc4b97eff2328395d2d6b24364211692a2e8d13eb59e87b5fc8ca588d9088d2657e2175729e7ac9)
(br 107
(k 6 9 0x2243f9464b8a31469b50c8c22b593c93229691c55122931113748e924caf67ab521a575214d911132859eb24146a125d4e4f56a2f64b19)
(k 7 11 0x8889951a844285d50a22bf0b7399463f92f230972de3e3fbecac8bd45d0b37a4610e8988ad42145b9cc79a5eaec91114be8a25291a234b0da9bae9190a79dc8c8cade9a2d47f2222d65e898693b4467ab9064d154d9885f9f7450977dd365e4e44292f4513b5fd7491873214978c88ba14975fd3642ff))))
(br 107
(k 7 12 0x27b2d46516538a112e875ac2c09f3590eb509192e7d8895ec95385acec6496a2652f2f044962978c85f12f3b64bce3e48c28de71922e0df4b2829aa5f1979a46b58a87f0a7d2490a64de970fe8ca2298a42c90de438f2b585c3429e4688888a9d9214f191fe88b263e0fe970793f89536b2616f5)
(br 100
(k 6 8 0x47c89cf47f9194f55f0b092abe16f92ba524af539138f8af85c342ae971578b9fe220afae8951f68b115387f95e52cfea78f88b2bc96a7a9714e6d20e4fd4e8b9fe16f5)
(br 121
(k 6 9 0x518ff151565f92f0b0fb53c4c4654eaf23e6284395e8b4ec8aa854eb9062a1e2621a8cc2c25e32a717ec5578c529e15e7d43632a75cbe491921538bf62825d4f198f84c62f2d12e53c6616f5)
(k 7 11 0x16a872dc5a956a716aa78a72d632af16e29cb75cbec969f68cbfc42dfe42d5e2bd8af918a14eff2dc4852d7fa5cab8f85396ea32ac4652d51a5e16f51f608988ae4af868b9214af7c921132972fd2d7a857b14a74449689929e46f59e8b916a2e5f7111368cbe47f89729e32f58f84c4fe9b24a9898a4be32ff23e508b54f45aa3622b90a13f8f95aabe2a9f)))))
(br 81
(br 107
(br 122
(k 5 7 0x4cd2d0aec04eb23162538ae9a32380bcc96bfc4c92199a2204cc8eba7d27602a1)
(k 7 10 0x3151f12e8716a7dadc1a65acf0cf969f71712d4b8af47d6a4b5f6f318a242c533e5a57c8c0f7233fd2e2dd1748d6a2b23469b198f84c89526d1b23578ff12b232b22cc543ed6e292fb7f95d4844c9dc59256474d50c04526462351913748e92b59e92d7f81f59e9723e8088c9f44b6ae8967ad61a27b014a42468bcf6931508aade5227a7f8bb15f711))
(br 95
(k 7 11 0x8b92f3185bd48b92e156a12be2a2859ef90ff11194add4e3fc88bd58a67d546299e7c8cf8884d532c57aa7c11752cb462a2aa1988af44df221a9ea9c5387b4bc2c266627cb15eaf309749d4a7f89b2e44a93aa6bfd4251422e594da4e7fd24529fec5888f328a93c5c99bfd5e174559e68b92a4c898a32611ce9a6d0d20d28baa9428ca75eb01)
(br 103
(k 6 8 0x25d4289bcc455a214319899fef90b525aa1465fe2953e2ac45a2e53a852311117264524bd4bc8d3648ca5938a717b2317a1f49950c65ff01)
(k 7 11 0x18b2d7dae446616ff18a28616f508b29e160638aa9c3dc7df63ec50a75f2314316233115f17b2f7dc4e1a2164e58aa11125898a977aa444a91f5c8af1ea97222fb62a7c2d4974d8a15c915068a7b0bac9855e25ca17a84ba6cb917aff29eaf0915787d3452e2bd42f591933292ff3d48a8c2af8c84ba6c8fae497bfdf701))))
(br 85
(br 95
(br 121
(k 5 8 0x10b0145513098c561a52517809cc203458babc14b8ba6f0b2790b4050a1318bc04e6f5)
(k 7 13 0xb9216f521a64abc86a0288867d5436c05721224f18a80c9dea11586c5d071f286c9cf524ec90a742c04fe434c506b3686b48c055f230c54a4cf88929455f31313b4887dd2622325ea3e652628b92459e3e48394eb1a44444f9345225ca7e2a14a649b43d6a6294c99dbe40b29d5389d68c441b54e6789da627a9b4fe4ec64cc6c7170b926e76579ea1f7272ba8ac5cfe21aaecc5273d5222631790c8e0273))
(k 7 12 0x10142cb93145c9eaa7122649f23261a7ad2c17253a44c9858918693914ec9245ea09b2e4c6972321ae46730d135abe033d0f54e90d3d47ca1a7a9cd4e2232b6288c9cc4d8a59d9721ad5e1ac35cf49d7ac8e032127222294a9d171309ec8e027c95321a15d4bac52180c8d3624412ea73467a4ee43015283bc044461a80cf43e50d968f94050da190d40647215c8f941e26cf))
(br 77
(br 107
(br 121
(k 7 11 0x2628ca92971657d9334bb3c325164cc5a993494ba248ca622d4a72bd161935d25e773d08fa7a9753899a92a567c842bd927d9193ec31ad52eb1266909214656212f8ca9cb127a58b261a12f2d13d96b24ac9631985bd42b29e96e3214a64a166e1ea509cc58abe462f48b285f614d99864c36932f0c9869193269b210f52f4af4ee465295d64cf4688ba1bc7b21cfa4e88ca2a492665d5ed652f01)
(k 7 11 0x9ecb43d67aaccdc7aa023d65a1be32971ea4056a0f30d0c98b932f5968974bc4499e7948632730af2f511a78892524c9fccf3c857c05114a8af25d622d44cd9e97978af19f0d444a190c8c262cf2c646266cf9793d2c439cbca1035d264699899a54358bb2f39af602091678cf3fc8c3f84fa2f3d53963679ce22fb))
(br 103
(k 7 11 0x13191a262e47344df618c7d9cd137ca4448d173e4398ff117da7c488564a53fea6fb3995d27a36a428545429df6731377d9427f27a588fe909229791c043991926e53c867689891a2cfb2fc454fea1989373ec43a84509fc0699dafd4e73808a77c8286475d2925ebec2357252b4453a6629e4229cfb1629ecce630d3e52ef3)
(br 95
(k 7 12 0x94a1621ab94c4ff44e2a9127a589131ce2a9f2529990d1332385b248c92e7d81b93e854547f2bc8ba5e4629d1739c049d9552428529eaf9e897588285634bcc6162330d4f49d22e4352eb1064a5e628cc2dea25c2bd4f297c829e46529933b284af142234ae214af3d54e731a29780844e1aaf10e4fa862af3)
(k 6 10 0x9b9927d95e32431c052f332c65393a588b14f90b648f527a90a15152bc2897a31a5e03230ba3c8bd29a5ea7a536431980911404f543592731425a89ec450d3d4af64894c45f713))))
(br 121
(br 95
(k 6 10 0x137142868fa14b0d21b313d4ff4c9f668a5c3d6ae21b3b2bef53fd2e294abbd4fe53c455f280d5c484f544ebea7c355ea7)
(k 7 11 0x4f602d1284122971fe02fb1215084ee1a4353d7ab24fb3f88cd5c86c852ea712e648a742dea80abc8598a13d57b24fb53864a9cc513d1e5930b7a8a10a15a8a127af5649f6a71924aabe028b14e2327dae43eeb24ee1ad73fd2e16a8c9f6b90a52e45ab5d2e0a53ea5c9ead54e4bd4d50c048c8972866229c9e9219da5d7225c9ea42348b6b525efb6bc3516cf))
(k 7 10 0x4fa9d7323088c55015cc5c48d3380bfc4a94e45488b15014cd724544bcb1a4c05fe091326531189adc24622292a7286024344b96f2d0f24a97f115c83a923111625fc05fecf19e8b8ff45d2f8093d4bc2d67acf27a62c4e22d7))))))
(br 87
(br 121
(br 128
(k 6 9 0xac9e516d720e93acc18e6695afc9aa561665ed1e4e2f45ed1e671908fa4eb32f68e484bd7fc1426dfe938792967b26daf23)
(k 7 12 0x1ae588bd53c646b94eb914e99a52c525a3f94e29d7e2ccd717a107212d4bf24e99a46a33ea9e324146bc6448cbf3ea9d7206ba367a51c8c4cd1b050fa45d1abf62be43e56a4d852cf2b56b94255d7e2fd8a2322168326d6ad7588998529474b41c64a12329184d6928ca2e96b5232949424d94b85afd4f0d))
(br 133
(k 7 13 0x83246a31a2c31059093707d2c9a25ec8d2d88896a844d9a2b54143d8539ed46bf7c886a9c5185aa3d861328d2d4a5a8d66758cd1c20c7310631627570c55bd8d561522ca848ca0aa761cac869425c9a21228b3458a20b21087508b9829fca7aae29e82a3287a5a8c21cce494b9464eab55984354ea1142d161ce42dd62484b555d66d7)
(k 7 12 0x1470151527051a7c6b93e45c9928cb580c9eb627a8ca4b4520b390f29f0a727d46d714628cb593c0696b30d79184f96f237c868ade0a2fdfe414496969c9ae16b4b4fc8cff5989f3fcb74d85bc145bbe557131a2123559f452d6ab32464ac7fc6523434d6a18092b1230522682886c8eb64369695a854ec3)))
(br 81
(br 94
(k 7 11 0x1a67248c2c7d94e4dbfc26d4268c4c5080faf968d2e261f4a1344ff8588c9f4d12444150d41c4c53bcd36cf2027d8977989b2462ddf68c8a7799f62642cfb7facc3e93316b4b11f233ee0253823d3afb6889d202752023aa1c1ec8f11924f23339ae9619c8785936cf0479d47d8ca9d42c3)
(br 80
(br 107
(k 7 10 0x872cd2ca5936f9029d6668d2cf64049d1fccf4dc8c6888b52e32225190bad182c4c4692e2a50e14e2cd2cf622698c152d11a3d90f4b24e99c651647d234cc3d90e9d33c7f4dbcc3e5fe2663f98de651d273fc3f94e93c8cf628e892743e912a76184f4cd6efb)
(br 121
(k 7 11 0x29ca5a1c21c9798a6c4b94e25d0eff02654f193eae40654650e3ed2e2622d4b297197f8974db3c99a2e5c83ed5c3da9e2620218e6218e93330c74b7fafc989338ca8e938a59565d1bd0e0df1909d436334b14993bed4ec3)
(br 128
(k 6 7 0x5754d82cdc45d573189d21ca72cd2c939fe23c8b61c8c91a2e5b893d2499afcb77f8a749c5396586fb)
(k 7 11 0x1316797e68c2c3456efb10b3eeb226cd17c90b14efb14f0da4b0c2dc3aae4ff858ff122bf2ddf62328d2743d90e5f89b52d9e20d6ef913648c362652410e9d68be443a5253c342a6327561d1c45d6e264cf2de1621ab75c93342ca5b3cb37f83fcf6a721c4654b4391952d4ecf156418548c6fb998abab8539a29120c345f267a5ade26087679748d0cf689f43ee9e9d16e53c358739))))
(br 136
(k 6 8 0x13958d2730cd71866ba4f01068987399b87d1125c9a2c3918b931441b465b0b216559fe29d866b89f09198adc5fbfc19e6e8b84f91733a256e53b0e96fb)
(br 143
(k 7 11 0x1adae4dad43453e3460305101619fe2669b0f2404f93489a68d2daf2313935d6a5586796f4b2ac558b7237c85cd1cd71aed117268be60b130c32468290544b5eb64b523282b5a67191ae21c972fc14918cf2dbe53655bcc4d9727f9171a3270818c93d1034d32a9d8630cf913e9cbfc919017fccd6efb)
(k 7 10 0x42cf344c449a2c314727ca5bce6231522ff11291905296ff8990d0b586a24c579848b14897db5c2698a2dcd73aae46887cc8c98c2c6196efba391742cb9166ff16f13172c39c8cf1fe44accc57987cc8c57ccf5a95d3460b131064d845c351262bcc3fd27358ff3ce6648d1718a44bcc989f2ff3fbedae69)))))
(br 147
(br 97
(br 69
(k 6 9 0x10516647aac44ad4829561aeb92256a852471120a1747d435120b248a0279a1c82b5d3a4141ae96f3203230f94464282cad9ea1)
(k 7 11 0x5e9429f1425aa3cd7231662cca7828b329d42234438bd34522a10a14f85097b3347ad4d74b11e3e4b596829c8f21d42f98c81d8d6a127c4e933509115aa3c2b29137a9e0b2b07ca0e8729e5609f35a848ca0aa779aaca489f1429d20a50a9d2223d6afb2024f4b93445ec060a494f95a82f603053d90d224d140444bcd562e48934482901799f31f0d72e4d17ca15f67f))
(k 7 12 0x11711748cff50afc314a17d8fb0fea125d4e16a850ba82a85161722333350a5c82a5a0d25caa496a3225e0b2b50a2d9ef3050a468620a7f8981495c9fceb472450191850a23011f313679e6ab20a08d43542b94f8b58083f9edae156285729f246d78985c9fcb50a15ca7c525457fc05f62d442aac5abec7c942284f65587d7d9fc525210d653ad50a4b54d524a950a2de6b3))
(br 153
(br 97
(k 7 10 0x86c645cad468973052324d8b541512415a21f2b513195c15732d08dab905448874e90d4bc4350737a1c8c9e48ca569ba2e5660f0567a84359ae17b012248094a4fae47c8a5c04f98f8f9969134c5013e57a9b5a85494e5ecc411226a6d7b012022a51ab93460a7f)
(br 121
(k 7 11 0x1428b050a2d4eff1fe11943a8516b9043cc65a21d4220a98a84fe1571025ed660b313fd2e9b08ca944d89b40ae4ff428ff1fe98a6d42bf1f6142fb4f8a920498af42f6330b3ed2e525013ec14a5d21d4f19284508f94fcb51621a11abd80c8c7ccb42d4b61525896c7ca14acaf52f1925a5e962fb0f243a8536d7)
(k 7 11 0x20a96a2c273054182f6630548b3c28e2dcc65a24542bf17a9b8bd918bd8c9312b2f996b5c82a5a679572ae96c34a15fc4c4050b13f475c93629c977f825b052fd7217ea77fa2c5c9fe9767898a6c80bfc899fe41482ae5133fe5a8b5b8970cf1fcf258a6c5b99e0c7137f86f1295365ab72b2cf85a2daefb)))
(br 75
(br 121
(k 6 9 0x19e5fbec2857ea5050a1e962857e3ec50d2d9eb91365f966ff10d404b95256a7d88ccbd2b0ea459f349152449665acb42a50633d0b14967cad1659a84508b53ed123e45ac64793eaf696d7)
(k 7 9 0x404809fe2524fd2daeb32625f867af5222dc6796f63419563fd6648c67a0ca48b543acdaf0b17e2a69b1015fae59e415fe10617a3c9628391b3dae42c20d36cf23e24536b70736796e40566b9101244c62fce6ff10b41b5e96fb))
(br 136
(k 5 9 0x5fc8c0e6b95597e2fe46156b959c2c5c97e679fe33daefb12d27b37858cf91a0ac3)
(k 7 13 0x3ed1948c798a791c8479a162dc89a9e46b511918705859e62ad1914e465312e56e6bc16275722679847966c38587f972b30ce34506c307f9a4a39367f90f3159bccd73f8b72ac5596d22216bf1fe5cacc3f9121fc875cb0c7f98679b5c5f9a25cb3d6b2d20221de63ed2310ef367891ae4a3c4d7e3ecf36b8d720a9d29690a1a21cd782b3d86a1))))))))))
(br 129
(br 90
(br 128
(br 142
(br 144
(k 7 12 0x20e46d9f2f19f274cc35d4a26d664d46593655d560ec90afae6aa1a24acf3611615c9333d13619491458994e8cb41d5f55a3865c9c770af5099633d7264a5c2ad9e265970735e9e46c9d19e8b1fcaf19e5b8cb3589d2dccf5fa44578d72dccf3194ab11ae1acb1122cf1ba4e186913f95f1e65bced2b579e44b9873c879a0f634589735e3632cc335d3a42c7f15c65a36839ad5e991664d8ca95b269323)
(br 95
(br 180
(k 7 11 0x12667a2c24e767985ba2d3f67a444d95e52ac4578a52c88515e8150c644ee4e30c9f07e26de69383883a4d6e30c508b7aa9f691679e44b90225d4a3f88b2959e33c9799e79a5c2cc1d26b90c630d022449b3789d8739fc1c5ea76679f659c9c48a5d2652886a6c4dceccf2f56e89)
(k 7 11 0xcb3ed271e72b1225ca76859e6224595bcfc246925c93b8cc1c6187dcad722e45bbed22cf10b3ccb79f89d9329124e9f88b9dae49dbed9e13f798f3b3a5c33e37270f21373f44ade475d0a12ccb79191b25699addf715))
(br 81
(k 6 10 0x2ccfb0d7a78b7998611ae5b9e4b3a08d72ce7f2316e59a7e67d143cdae5b84dadc4ea7e4fe36d791861b5cb77dc545e919678af26c7999ed75884bbcca3aac935c8619aef3216ab1aecf2dd1369)
(br 88
(k 6 10 0x21a7da25164ba6c22d4acf1274796e2dcc9528772dd074db2c18d164d9151e70715631a2a23cc9266bb2365abc275f622aaf65846d12224f3231123cc541e6661e67a9d8b79fda536d7)
(k 7 10 0xd77d8b3a5cd791c540d752c6c4994a8b4491b12655abd736920e5999e7d826d6e6bc8c5bbee2a0c641d5679b0c42d1bc39f6cf0ad26cab4499eb7b49e4142cfb491b5c9921e69713641d4ab30b4a95124c8972d28b5cb3c8385ec9e467db0cd641c41ebe919f6c31f6cf1f64587524cc94d9699d88b67adcf32f)))))
(br 107
(br 145
(k 7 13 0x46c9d0a5658912e489478bd3cccb4c8d118689264cb3cd3a2cc9b8d8cb5785793acb29f1b909ac8d8cf658aec545793f0d7984c93e4dc3642264b727c65acc0c6f365abcaf8e63f86b18cb357a6e7a7916e2bde60debd2645ea3c2f6d22bd5d9ebcc18d5eb74d85eabe9b0f24ea3c6786f4d9fc12de631abd96b10d62256e4c83f93a6b26d1b7989e9e4cb121a7c6d9ea3)
(k 7 14 0x236b31668aa7c52a2ab726e93b0c4d53d8cb3c33cca4d89b8f835d2cb4cf44b93d59d06364f49ab3c0449028b25cd63ccee7b698c826d3b86a7aa513b4da7ab321a1073b9eb3e4217244cd499844a2e6b1910d4f42bc9758af6b22366b5cd062af30de46d1943890887928418973588937bce7b695285ea1c55d372111b44932264f33d5982667b214949a899045d3e36979ec659f0b))
(br 97
(br 87
(k 6 10 0x2cd0f4749ca3c1c8c93720e59c9d2b52cf2256cb64c4451d3759c2c23c961d5165588b1dd965f94627a3ba4ecb41cd723)
(br 78
(k 5 7 0x2dc2ba4eb316f2327a9a93546511a2c1c888449f4fb2869e23c87a1c91adeb315)
(br 69
(k 6 10 0x4bcf3121a3890bce6e21e5e21ca0dae4eb30ae3cd2f4396f151579589921e5e4bd1993b3c438d651e424f6222832797c1c09948c84ee8387932c4ca8e772deb20fe3b8ae2445767b2e4f23)
(k 7 11 0x10ecf06b47847a64a1439cc5990e48d3633cf3529234c9fc59a0e9a86d41e8a47cb38a88acbc6791543a0f35b685b8ef2326acf24eb322a2ae4649d2b679f426d9626de623c4d932cb3ccfe48d466dae8891fc3fc542ccfe284fb49d9f35222369664ae0e4bc7dcd51167d155a20e8a8cb26e476319e2b50242cab2cd9c49cb79190b32d9e83d548885749cb791bec8593788a5e4deb2282cb93ace7a79))))
(br 92
(br 103
(k 7 10 0x35a5cb324c5f8fb2cd0f3f043c2c24d5b2f4468a25c48e4e9941e7b1b0934388f2ccab24e4e127571969da1d271275595c32d3b9aa7b07398559674b10d97a6afb24e83c8cfe79086a7b239390d4844ccf52e1dc57046d2e6a2ce7b073c8770d65153536a5d075f879a6a9ec6497bec41e8a41e6a41c999ed2d0e8b)
(k 7 15 0x8712fa2c1c47d0b06ba5cd483cbe8b6d11f48d214dd744dc3448e7648c46cd6f393cf420e7f25c4f64651abc455233f8ee27b239389e9fe0e79559272bc22cd6977992f079a1697d142fcd447a0e59cf5123ce4e41cb33f9e48aa0e79a2c565e685abd0ecb27622a6b07f3c87f4d87f1ad1687222908ad8a91586a4e5e22e4610f3d4842846b43d161641c8722441e428aa1a930369a31b4b9ade6bf))
(br 87
(k 6 9 0x7992a36b70c94b8509e4ab529670b1075897e2cd92f3020e872c682cb79815d47282489ad56cb91c9c6484f49d4dc8cf220c18e469b58849c6cf30b4d5527075f83ceba9910e90b2435af5673b)
(k 7 10 0x1199f9112251983afc8cadc3ca32cf0bf2de4a1e4162b745c651b9eda41673d4359e4f50d5bc841f72f28d7e17c5717f57505662ac1ad2ef323291b3d9606b27e770748c8385eda4b4bee5e930994589ea2e46cf20e09d1e4ff23559237988b4444584ca2e7b2367b2d2327))))))
(br 136
(br 103
(br 92
(br 69
(k 6 9 0xea1af2b8ad244553e6d13e465556ba0e35c47a7cdb2d1f68a84bc564225c9f5fc7435d122ad473ac341567515652d5cee27d0e0e29f4b8b1a7695cb5230fb4b8393520a8f215af3d)
(k 7 11 0x4d5052729ac341ac8f91865a5d07a5cf44796608f2dcac43bed260ba3aa3d573f04991f1d434ea15649c750d1f62ae46a5d751211ead8a8b324ccb1573ba0eab143559666592b478b383d2e7a79090afd26938b324d0e6b8ab595150939dcf52f1b15a1d4d74789f09139a3d861ae8723c8aa7d6620e9112249cb68f5588d8ef5f47455c1d263ec8ed0c8ac6c47aac5290e21cda40b2d2f2d))
(br 104
(k 6 9 0x275265181f6569328d0f1313d8d88723d962727d458894e46591f1941bfc4b8a322d624753d4b41267a4ae5b1923a96a2506a50a522a9ea5d1646d46d7)
(br 80
(k 7 12 0x830aacb49d95889addf6931f61aeb3659fc24d1e24d6e0816ba3c5ea1d965b1358992d2748735d96a30c33b90e8389d2c63a6ba2c22ca58e8a5c6428e3222ca3242833cd55fe21d864652d6bc2c548ad15ad72471da4821d8621ca36baa64b15)
(k 6 10 0x7d8ea2c10ea37f845a0d4a48b2c6591b51b5c27a8cb5d1e47446516d75984f61acb1aeb338825c749104ba1ca3969392b32d868b14b67ad7448b310743b0c21d2e21cb67da4ca5a8d5aa9))))
(br 133
(br 107
(k 6 8 0x3aa6c619ac26cb33ac84528aca8496ae5661733d25b598a91926f1b10d3449baccb512870a5438752f44ba1d36b1)
(br 67
(k 6 8 0xad344b917e61a24508bf7f972970b795844da5fe878cb48a9456861d25424e5a208b56cdd2d43d73151152f68a0eb557f90fac9525654f2965661a96d1c7fd549e865aa92d4f515acc3d72b3)
(k 7 12 0x2ccc322a2e55959abc26d7264986284ab26d9632cc3478cb1669ecdd5e1d4bd5f95c61861aae462ad4a7705ca4d6617eff192af3a8a921a8915f195e8cb0aeb955a5c2852e3462a2f456b253a06d8ec8c5091d68c54ea29445bfcc311d27a6c4d90645afc8ea8d123fca4a328692e52ced62b7)))
(br 138
(br 92
(k 7 12 0xd71aec30ae4baac2d88651d2b3c836b2cff30cd7968d78da1c9b8c32be0a1662b5972f23665bfc58e6e87b0c8db5d0e4dd0724656823cf25741caf9ea5b4728e83c75567f13d25b4743a0e4153e878ab8e83ed5a87618fb46c97cad7e93)
(k 7 11 0x2dc65bfcc30cb7f986116a95bb5c30d5217ab16bc9422ccb7f87da1d8628c7f21daead15224656b5c568ad4eb0c246b73a8b731c76922dc43b0cff35c21d5aa9107619aebd92a844e4ad3c82be8eab0bf4bd3d4d831a6d623ed26b78e89b236932fc438832b66ecb7f81b53628c95a5a8ea7a9b20a8b44addaed1))
(k 7 10 0x435362368949adc5bb5c1173b26c4d996af5b8b76bc8c9093b10e8b26d7e65c1c86849cee3a295134f414a8b9dc75a21a35d0fa7dcf491a327d8eb1d24690a262bb3b8ec353649caf15eb70ab57c1c9ea1aa56585b8da9b28c28c8316d6f231364f50d43a95af47))))
(br 130
(br 104
(br 103
(k 7 10 0x9325c4995645adc49956518a32ad6f13126559164392345449c752eb90794b5464951d45b5c999334ae8a9e84551e7da4c5caac6ba8e7e3cc79a56ff47451b5d1719050a2dfe2ac8ea5cad5c88b28daf21)
(k 7 11 0x2268ecfc26e823fd1d525962829b6ba241f5264d887999236586d1167d0fa9ebfc49912524369e5214dc756e51d1f16f2316e9757848d21a38b78fa6c5b92191a8daeb10a4ade3a9185bc751212d44a6daf0b0ff4b8ff2e52f43897172870832b50eff658791125489326695d1e928cc4cff0f24f5529081b53657ac41f4f2930913187d2fa26931d5b855e167fa6ca30a30f29b5894144addaf15))
(br 140
(br 88
(k 6 11 0xaf08b0b26d3e86d1668a1649f90bb48b26d8ea6c08ac4d167d26d6e1fe9779afc10f157f91557b2c4388b32dfecf0af7996e3cc8f11d18d3f36add360f29b274af658a393f8eadc3e8d665b3d46d7)
(k 7 12 0x2de46a127e4fcaf27592224b35c84ba74658b747465ab586892cd422ce431f0b35c9ae1726ba5c3a93ab3908579d48e9ae9d23a89044a1d46b350c2c7f986126ff10e2b56ec313f22d12d72bc0b740ab68a2b45b9f69a9d50879cf42051249ab420512d75cc542ccad908814840e25b1cc7547cfc4353d40a2d7229abace4a29219ca7442d473f24e20dfe8e9154fd396ba2d42cf))
(k 7 12 0x16e8908958ccc2c61b0b05b95e6bc8d6235d1d8a8d767861c541e586cf216c95682b552cf9290b15acf0bf16e9b35e463fcd767ac61a12625f4f59c2c439ae15a8725c56b5d16474ad57c54a4a3a1ae4d9692d56856d1d4950c559174f86b3d7321)))
(br 144
(br 88
(k 6 8 0x10e52b3c898c97f90727b238ea6c5790b4987d20e9120e67c751623a79cf536bf13648d0757848c8e4e3cca0c8ca3b3dfecb11b51852abc67a8d9627642d6e42e36a515f1513d5b8b751c8d36d7)
(k 7 10 0x1feb30ad308a52cd235c8cb2ccd712e59a46b99e83b92e6b96f2310e4b8b96bacceb0b0cb7f9ae32cbf35d720ad6190b6baa4ac8ff48d593f8bf49ae516159859e6b957c5414a65116d708b25daecb116a114d32dfe8eab55242c22e8eaca77192167fcb4458d742883a2c9779c8d72cf))
(k 7 11 0x9b12244cb725e4396ec3136d7a0a250b045a26721e68da729b6b8a54e596b11420ff46d0230d42a3448f31e6c32362e5e6d71864d8bf45926ff8a89710e5f94689454456b24557e2b2b312dacc54ea146b723abf30d12a18582fc42ccb22dff3d5ca04117331e7155f893b0d46a16789f3cc3c95e658af46d460633cadd36d709d90b9fa6e3a26dfe6583ec542dd3651a24976b846d46d767ce56319)))))
(br 84
(br 136
(br 97
(br 103
(k 6 11 0x34456d2451885cfc9fc149fa8f2d2d89f13e174ce8b28e4628e671dc87a5a842d823a969ad42284f347339ae0b72f1426743bec8ea8e15c65a7e4e51d3d4b60eab)
(br 138
(k 6 8 0x112d715a2250e6ba3424cb75698b0510e27d8aab0fe27d47339ae24d6e3444e92536a24ad43bec6b89f5583ca7d7a4dcb7828bd2b4469075e8fb56a24514ce5696d87a750ea1)
(k 7 12 0x95cdc95c3c4b53f36bec2dd5a3254a21e7dd167e2dc4495a7f91896b24aaab30f83a741129f28d420d796a8c1470d2b4ee1ed5ea125a1dd2ac994834926774f60a1ec2b9dc7f27c4492a246af2423592ac93d89f518730ba8b83d1d56c51421dc9e94286966b735d1a122b755e8a48caf35d7a112a11670f438cb1927721d570b)))
(br 104
(k 7 10 0x1370b21c9e8c596a2a930b1579fe49c41d5eb117215f478ec55562bc51e3aab85b2c48545579726b891cf56220aad3fc7db5c589571d8a89ebfcd70894549528d571d85adc5689321c4b52651b5d421729321c499162e4b6b712d49b5df64f4a52e424d72ad2327d8fb8ac743ed2d498a362962d74b828cb31d25a25b6127a598eae556cf)
(br 125
(k 7 10 0x49adcd723a4f5aeb11722ad4a096995734725d6627a9f6bb142ac9321d721564dd3eb9658519631d5b82c4a3a38fe9f1469307951d26b76bc545989762833acca51422d95691898b725c35a2625cb74a962918e91d18a2dc9721cdb2d10f150bd4763256d15720b6b14f41e6724567e96a4c9ea2daecf)
(br 69
(k 7 11 0xb38cc74326430d166415973d09d2b56f29082a7d9627dae12eb951d56c5192578ce4b90f439ae11291adc5790f3254a4b5ae8eace4b0b08d29f0f1571d5c94f27cff65846a3a23ab323e7ab92b5255b824d472d16f0f6bc544545cd2d23508c504ac768a4352d90ae52e166a528a514914a90d8292d90ae5564743165ad709552aae4acf)
(k 6 9 0x2ccc51962956e1970f324ad57ca4162b7579ae32c5baad4a324a5474d710eaf59c2c568b732dfe42c50b2daf151ae498d721d662b4d74754647496a4556cf)))))
(br 130
(br 104
(br 103
(k 7 11 0x2b44592e5b8da56c742e4c35684993f4b9c48b8ec54898912b57221d872d15a4acf31623688b3ac746192b3ee7eada2c648e8489e68d0b736c746190e2e4c39fab68a18693a26ad2931d186f396ca40de19e56c3a68c311a4bb2c619e55a30e5a0ce930ce5ba2c9712e48d0c19d224a52e45d263b21)
(k 7 11 0x57c2c1b53648d5eb112e5c9472ad5e474ad7fc5410f3f0879f8771e68796a263e48c21eb289859216283387f56cdc25e9356a1e2ac329a8a91d091a4a832d11da4c2c489fe3680ba8ba4ca42ed063b1544815f218fd3456a561663a85a3f3f0ba50d1f569434f43ee831f8ec55262bc49c7562b7))
(br 144
(br 97
(k 6 9 0x2844ec7c3bb1449cb799a1649c7762c8c9393749a3e858a7c9d8ab317221d37093a4add5a4ad3762c54314a19595a2671953d2b939190f6ad4ad0e23a56d5ceecf)
(k 7 13 0x3fd42568935cccd2509327515569155ca2c1bd8a0994955e7fa74b10f67fb169a42c5c9eac507b4755e315722c44bb15eb339188eab4c515a46ae62acb1fe7a8f54a45cc2c5cc545c9eac5458c54cacc8e895c94509668b7f90d2b52d23a8c8aac750da7a2d72cf))
(br 140
(k 7 10 0x59c2c3ed72cf16f1527e4fc47e7ec328ab3498b730c47cfb56ae62b4106122cc38588ec2c458c34eccd9e27ec31664a5869342c5b9f648d869d0f66591621df649c6761b3e8a33cb73fc5ed0412667d5cce28cf3438ad5bb0e2aa10b343833b2d3622a36b2d5eb1)
(k 7 11 0xb159b145894218acb4ba47331665b8c52855e2ddea166a161c2c7d8b90eec522523455863ecc311a8b678b712e43916cf494126b95996e67bec499125156691a2a1dc6767b0d4208b59d1c4fe3eb722a4551622d663ed0d2cd1561a4e8233c8726c4a98aaf3d56329))))
(br 122
(br 144
(k 7 9 0x2c4c513a344cb5890f1868eaad8aa513247e4a29655c7d0f61acc4ce5e0d196aac659873d8e85790d50b0c28e999ed872d94c1c1427b618c39993303daad5e5b9aed15883caac55a2c2527b1bd9733344508578fe7b55b0d8b23)
(br 104
(k 7 11 0xc32ad8a14643aac3598ac985cb425f1f10e5b8b7a6c2e5a47cc90b785c3e3a2dc558eb0b0d761a7461946c591ce455a1628489274659866b11a62a8c4a94658d16461862dc33b0caf36d351d648c9216cb0f35588999c7b41c91a8d4224c7f1ed92c31ae43841c2d460b69512ea349ade5b29)
(k 7 10 0x12f0b33592b0b1864351d3ca26c51621662b68b2513625cc565cccb16480d6c52483db25232d92351a8587291966184bccc2dd2324d86a19493312a43946c38f8b732cc310e32cb730d46811255994621ca361a86162f56319)))
(br 144
(br 97
(k 6 10 0x6b4f956c524ccf216870a50ee3fc8e161dca10f6ab41d8a284ab67cb42aca18a8a54545bc8e164b43ba84c96292748ca393e8ca46a12ad9e8b15a4a8ad20ec56494220e3db1556af)
(k 7 13 0x2cd0b3145054d7fb2ccf1464b59e6588e9e6cb57ccc1e67fc7d2942cc5598a0bfc3cd3e5992ed7658b15b92d679bc498af4a50b5998a2bc8da4e7f9aec50ab57ac59618a35d96972ad9e9910f3ccd71fecb2de2a35c4b8a7acdaec915a5c9ae59926b78587f992cb5892f24f230c957acc85b5d8a3fcd71fe5cc8c2ac9f3cd726bc659e8b))
(br 140
(k 6 9 0x14121e51b0c4c986186a194a4c4ca6661822546c350c2c3edae28d8650851b0c9195928de6d7146ffa0c5435cc35188728c21d46c350b3c5790b6b9fe26cd72be3a5043793f0b733cb7237db5e2ab1)
(k 7 10 0x30cfb09199e772b30761a842de2a22c50b0d274103cb5caf878cf7d8fb43c1124d9e5f6d78aac46b92f2b4acc1c48d85861ae89ca6821ae6130c5995a488c350ca448c2c5093f48b1445a7e35c9b59ac672c9))))))
(br 138
(br 104
(br 130
(k 7 10 0x2b49123c7fb2c44493619fe0f6a1a399c266866194715aff65a1c9728a508c5488508935698632091a4b148e996b124cf20ab308f225c8591d22935cadc28491858791070b499192e445936499e56ed7)
(k 6 11 0x618bf0a35b9e63a6bc8c10ea102bcdc50a1d3aab04ea868b292c858a5cab284d2162ab2fd721ac930ea2752d43a848eafc5c9218e8589f4bd2469da2aac658cba38ab3f94313a50d3cd785c3cf311))
(br 92
(br 69
(k 7 10 0x44d2b0b73c8d70cab748d250d141499631916e9194f859fe7992b18a8d2862dcd795c74488d730ab60b21055c76921ae879e465a46919e85bc8c5fd0c6bcf46bcaeba2d7211aea343c559b45f956910ab3f8872ae162fc59c3d2679a7c445597e87a3a15c972de462671948de701)
(k 7 10 0x1425fa8c4b97e930a125cf6438f34153e4146d5bb2c28c93858a125cbf358970a32ccc248a84f61e694c8c79c3c4acad90c1443afd96194308db190fe49c1c87922798f349afc21f3548e02244792fe234f559f4a4a2643c6d055d061a618c88d12f1d0c2ad1ff0d908f32465fc760299))
(br 128
(k 7 11 0xc5246cb2fc1af236596e5fa84918b1558ab0b7518c2a1348b78c83ce46cb12331adcf27d16e5f9e63cdae12e5bc8cbf8ea2c1424bb2e465fa6455923264b3314ad3c88ea657e12b52e22870cb2de472126ebf16e48d19a394f9ba8d42c3)
(k 7 11 0x12128d8630d3a13a3cb2cbf10e5f9052ad8a8b14690830b2cb21963e95a7f1fe5f96e9d3cc942574b4a64a4dca3a6ea30d691a4883aad054a58ac388a842fe1a2750d50905628b7116c5436521e48b1562ad0545b141f5565f9421e4a16bc96221b4790319e4fa1067d6b86150adcbf32e32b1))))
(br 144
(br 128
(br 145
(br 104
(k 6 9 0x1390b95586b4c9b43c83c9eeaa9d0f6658d60f69daa9af3d2aa565551234932907186558f65bd84f24ed931d06d275563d8648f27b618855b8b710a4e9edaf4d)
(br 97
(k 5 7 0x3c89d166569e592275427b0cb5f8ad3146b3c86295a79286721ecab0f2509ae0e91)
(k 7 10 0x1ac7b0b70d69f328f3488a12b2793db2c3588eadd3649c9ec74f565827b07558793269acba79f4162576591d5b8559e63dae4328793da56c9172276796287958adeba0f631b2e9e8b1426483f8d6ab5f96735d2725249cf53ca5747116192508f53ca7cd625c4bc75273dccc3c94d588634e845994c91e4a135d3d9699)))
(k 7 13 0xd130c285870f0274a1358f2c3a391d5b9473cd3b6bb2423b3b3cd0b4590b3ce666890f25679a76c913b648bf85d3c3cd933323a9db469a9710b92879afd32475a24a4f3618c30d79ea1b0b186f30c364c76d232cc316e42d964ad870f27695afc9d83cd1d2b61845b5cc379b269aa51920c33cc3c4ca4a61a84aea4a61b24f6b316e4dc8792b32d934761a3a0f599afc61b25e707))
(br 88
(br 131
(k 5 7 0x6495668d1ca38bf7983c9564648ca14e94129f2351e3af526632caba39474cde70d)
(br 145
(k 7 12 0x20c869eacb0cb2ac9b3ca523ccaba38cb21a9b3d6662946595679a79f426d7e1f4d70c6359ae3dbd50d285969904fcdd2708e3dd1c50992576587a9f44760a7ab146487726cf30d5ba2c0f6752ad0b8e86b9e67a35c7d06da3c7416f4795d360a4749d46dead1)
(k 6 9 0x1928c9f46496ea11923cb144756e6bb4435d276587d5b87d64c343160a3fc6bbce7a4f54953e3a314d10f35f9925bc369a9717e34592232ff4a4f37a8bf3cc8b12965a32648f35fd361aa5)))
(br 98
(k 7 11 0x85a528b28e20e529233da4652c30ab0b3aec14fa3d50521e85acd07086897829ecf24a5335bc8d16b90f65587b4591d8584eaad2961a4a13a9192e599f45c94248a2c4e87b48b0e0a172528b9294f22c32348a2c1ed075290748b0e1ac914213a5694b2d286522aca12c835e5aa521491a0e9d6482755650ca43d8a19489d55c8dea11f4ba467907b91a460ad1)
(br 78
(k 6 8 0x42e4a0f63ec8e664cd0b24683c4586a10fa6183da866626661a8499ab64610750b0d2588b2441e527f8cb25a50ca646041b2d563dc8c51d4396c1e22d1)
(k 7 11 0x3d4192d1a6c14187111664ed7e4d93b5689b48c35921ad2b1eb4321b0712e6488b3cacd7214ac917ef50ada1c15a32907d284368c2ad6494f29f2329eb35c8b714d5bc8da203aacd23a7ae448a522cc97126d73098651ca7c8ceac98687507591ae42acc29494f29eb33ab24648a191b46230b)))))
(br 150
(br 104
(k 7 9 0xc513962c8c2dd223245597e9149883aacc315628cf7234eca45f9925367220cc91ae9d24652a46530b0f612ea6c7c217439fca5261865bab41ae46912472962c146490f32c6487b50b0d3a48ca50bf3254a91a76164a4c90c31ec93948d264a158b11)
(k 7 11 0x30c2cd869d07aa1a9741d2641e321232942d323d50d21e3ca1a7110d83a448cc2c16f2341d22c545ae44cd419498a42c30d7ec548844e8248ca44a57f0b1162847961b15ea0f511661b15230b0a131516286662444e922a161ca60ac90b3326162e42fd925cc2c6494f48b151615a83ca4a3856a4652c515a85885a0ebf62b258711))
(br 156
(br 78
(k 7 11 0x416162de6628d0b20b336187d2653358c6491a325694742d3350933122c362b2431485a8587110b7508a14fc972ccfa32d32146a12cd861965e8f6d707948946b716e24597330b11aca365a645587b1acf2254a350b0e4701042ca161c3cab3267e4b8ab42c518a35091d3cbd435cf62c52e30cf224ea355c0646d1)
(br 72
(k 7 10 0x2ac58a030f16262a17052161f56220d8ac90d1948d13250585889a0ac962862c148795664c3562809b424cb13261a1272942e0a42e220d67d26602405a297051b458a2e53d3150b30e223244a9335cac4458c961b160a35c5b86d234bd6bc94658bda5bd41adea6186b6bcf60323)
(k 7 11 0x30c4a68231542b90c5898269430b82b241563aae4c930e162aca132491992c362c4462889b25ead1095315166884ce3295232a11334bae4217194f67e4ce467d828a69ec99a5e1ab103eb5d62688b750855a8c6bc3c799b67e4453b3cca5c2d2e12679d04a121e99598b122c35d964f57232dea990cb26dae132cb7accc9e96249cf551b464701)))
(br 72
(k 7 12 0x41d7e24ab19188b648bf3252368ca406d3e916b730c3ea5d239492968c145085b996a194992192c51233256e83ca491c2cfa1924a8649b572b10b791c2c64b151614329091ab65264b1587111864fc6199668a941f5966898707559250cb20f5992c446898641d9729878ab24c97196475a219c771ad86a50238be35a2cd1498949ad8679c1d7f01)
(k 7 11 0x1eb052668596e308b31664ac15861966158c6407b87ca5422fc4661694a84fa42c8ca0e56ca587111961073c946b75083dc44b7308b32b23dc1d870114230e3221642e4a7d0bf9f86b91b0e2221c315e6bf0f2589f4c380b241432394855c64c90938c84917e6164ca6024a5190f665b241ed573f03c9ee0219655c6465c3e53070c9a38c320e7b94c8e22d1))))))))
(br 128
(br 97
(br 138
(k 7 11 0x17e43a8493222fb17e4854682b2c2b54219d260ff11558a347c15c9a9fec7117d8b3126671fc24cce5185735c36a64ff63659e45084396ea12fce62f511558a32f51f1f22fd13117d89cab279055c8c339ae5bc16b2891233fa65969d1724ad4b448888798297f2b498a32fc932229d5091148cababb1717250c145f8fe9965a2c55891264ac9e45155943a84bf9583ca443fa6596af)
(br 57
(k 7 11 0x274791f68589b1114620f4556a1a4445b9172b166515f30b3ed3aa10a2be483c165610ef97d823d0e4e60af985a4c262872fd127c90b1129d9caf4559070a1a2be65615af92ce16af22e414859e56613aa3113052fe624ce0e4c495d148294739485f2cb)
(br 48
(k 7 10 0x32c889263e596791335097a498932629caf616223311424997af97d8792fc378b3a5cf447927056599c42c9d988ab0cecb918a12f433b2df2a3166839214e646266cb08323e325fc2c2847da2cadf2af)
(k 7 11 0x16691b2c3e4f24ea8c55996af08f7c9668387f91a2c3f8fb32cce1f6659fca34e8f92ac5f946cb578b3256f941c65c8d161426722c515f2af06d88905658a56485ec8d32122af1024c922cb2f5f27f14a59850cd450d15f29da58659428b27457916b30bd829472309911657a455a50be6723d))))
(br 107
(k 7 13 0x88c5c2262e46e46b315d889051e48f93a2c6369708f1cc39d6d1f3c88f58abc888893463ea391aac28d6e2c4a3558ab28e2efb2764156e4ed4b15c90d6c58947338b898a7a9cc145b8635787755ac447877578fe79156a391b2c458ada2c2f4a6972721e6462f6627355852a0c415127320a976584e67b0521c32caf9e9e5670b)
(br 87
(k 7 11 0xa53e5270b0faab0871f29348ca28c7178d9210c99e97f5d20a29d0f4585acca2864cf47cd16b68584b93ac92e49924e4568641c7749e4679093a3d590c69191ac43ba8d5627441cf9a2c148394a8aac56ecb)
(k 7 12 0x9755926cb0d15594642c4ed26fb5f93d127211f621e16bf5991724e9da1a2644bb267b2108c9927ca4cb79d87928d56162c93e62f4565a9451888bec4bc2d2623e88a0eab2768b956869119ec6c4650efb0de439119ec2c8da1693598399054b90b5990b45d466f146146599fcf2ab099932f9a38bf9d87725e1625c9d99c9da2c8aa0e7982a4d96b9))))
(br 124
(br 138
(k 7 14 0x4995f133cd0232d0b3cc79a9613e49916bf28c87acb0c30cf345c4d4207d4996e2167d16ea1578499f5865cd3643190f32b2c343830d43275189aa5afb32d7e1e4af0915788750a2e270d14655996d1)
(br 133
(k 7 10 0xbf08324d7f193442fd21508a2a8456c863268abc888bf4845f86728e4275508a90a35e8872f6234513a3e95b218cb0c888af11ec31a30528c1f6934bafe5a07721c9796de642b91962744eb4489518b3438b332c4ca4d7e126bf2362fc5197e8996b2d72152871fc438ce3f9842850e52d7e7510e5197e17f5d3e8bf968bf5ea244457e4488f28cbf50a758731)
(k 6 11 0x509a3130bd89bec25a51a2e62c332c224d189844ae56649cb72e586263132e4b7087398a12b48951b0df616661a2430c9144c3519088a1d86ad051cb512b934556276b90ae5bb0c25ab982a25971f)))
(br 136
(br 133
(k 7 12 0x24c49afccb19659ae4518b949966af0b165966d707316283658cb08b4494abf499212fd673b1965f95e6b8a32fca961af430d1e578ee2bd6e454b30e6896b8ad0ea1aea52cc979eae46bb464215ed12e54635d62ab0b3449a2106d154868cb6323455e20c449621127368aacb36b9592cca90ce398aca965754a258622444d142ccea1b5132d454195661cc9330cae0cab357cf57287)
(k 7 11 0x6baac5c9568dacc6bbec16f1d146d77d8832ac9894a93107578ab294896bcf596b1057a4aa2a6323558b90b744b0d9624c438895cacc4b946b7073438872748951b0df71f035da323558449272b618d7153312e4d11872b1a25cc8d9616e45dae61a24226b22c5af251465f939588c328cbf2c51222435cc344a8cb154cc40fea36bb4430eb23c88ecc52d519175fae5f715))
(br 130
(k 7 11 0x2cc8a9234ae3eab1268fb0c1528935cc32fe5b0b08b9866f8a847cb6160ce3ba3d26cb166658b9225221968958842daeab11f53a16b312d85a3ec327a23cea449265887d4eb2e62c91960b956aaccb8fa2a1347d23ab9496172116b8aa628590b798af22a8f93185b5d5622a85ae596d1)
(k 7 9 0x1e7190af43b248da76324af918af08759cecc979c844f51379889aaccba0a3244cb92accb90c7c8c8bf1562ad972311390bcd73151197d849a32f35f8a32268da468aa3eab6b893c8445cc40ef2146516a512351b5c3b94a83a7227a8ac8cf3909158cabd96b1))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [106] [120] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
