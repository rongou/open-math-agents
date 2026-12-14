import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR : Nat := 0x2000000000000000000000000023000000000000000000000000000
def rootB : Nat := 0x820800000000000000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([131, 119, 125] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed_root : ClosedState 218 (rootR, rootB) :=
(br 121
(br 91
(br 90
(br 86
(k 5 13 0x14e8d952bb32caf26c2be269294209729ca95dc4caf3c4d19393af93dce5)
(br 137
(k 7 21 0x46a52529c28e96d4752e50a3258aec1775d3464ef927e12e629327c88d38525284f925cd13f9d2bb93963090fecb24eaf14e6098b1b17b938de5292e538af559629d22a58a4ef12f446cf12bcfe418c5345424e92365c149b)
(br 83
(k 5 12 0xf90fe1fe8309384e92f4849570517a789a3211a2a9196509e2729a3192c49f)
(br 138
(k 6 16 0x1c291b14af304f125a8d95652a3a57982659e270c7c70a3a659d252899232579d24ca242e2bece558ab58ce9224cb8bc2452976549f262c149f2f47ca324f9c29b)
(br 94
(k 5 11 0x1252251b28cf1344475194d9a25194a5d9ca90c7ca9)
(br 139
(k 5 13 0x3d4e146ce5314a308da0a649d2ac68ba4cb464b1)
(k 7 18 0x12b48c529569b3c49946c9f28ca92464fb44c514a7a9d21fcd15d9e21f29b274e551952558f93a4a557c7c57996709825193a7c95648d192c49f28d0a48cb1182274b132e56a124696a5d1b26425d5f190cb96a324c9c2a50fe928274cba79fd1b4658af525a9093a92a325895e8d9327c9eaa32323f9234658a58b94af95e4e8cb31451b84d1a7aac3868258aec52a325895e608cb62ba64f09)))))))
(br 96
(br 137
(k 6 17 0x3f48faac48dfa9925b171234cc543fa848bc0463ba44b42864eab345013fc24b90bd48d125cabd210a1424e993af653d1f219729d46d192c49b)
(br 78
(k 5 9 0x2e48ec0480bf4849faf948484c44b12231f17a6394290a3e589c31b)
(br 88
(k 2 3 0x11f2cce5)
(br 77
(k 5 10 0x15e80c64d12127ca228094a5e967230a3454af2e62250c7ce9)
(br 138
(k 6 13 0x5cc5d234645ca94af23e57c44424b39198e72be452a326395ee940459a325194abd044a0caf93bf51b)
(k 7 21 0x29529968a125a429a28b9125da363a25aa148898cb5464c9c259b14449a211a59932ab62c4468a6e5da5b011225797ae51236298e3162280be43a87f2be228092d2ad8a12725e5b0952966708579c3115e8c772976fd0fe449725797a7e98e6890145c80abcb9424f7509c31b2125c97a7085ca8d1b3863e3f432a24b9578af2ccb9809d319))))))
(br 94
(br 137
(k 6 15 0x1113f52274aec63ab47e9c2a524ea71568ca2e7494aa91766394f052e447e227ea3278a0256abc7e8fa57a36414f12b62a8094a539d28ba4a990de788e13595647a749b)
(br 138
(k 6 17 0xa922e5c98aab3c51b264a338427f31265118b9c3012824c952529ca63c148295656acc48cf1444af93a0afd082a029928d5e70c84a0a4e78a0270c64b1a4e72a0aa709982a72969469b)
(br 83
(k 5 11 0xe1494e51fb272028894a5c91a405e2f714a54c152126417e669b)
(br 77
(k 5 8 0x1bcd111d82a22529fa59c8c5793a599467891d314731e2af28c39a960b1f)
(br 140
(k 6 14 0x57aac91394c5344a33a4f11259198a7494a689465dc144795e6897651953011ee74acc49d226394a54976fd14a5488d3c55e809c31b)
(k 7 15 0x2acf118a911e290a366393ae134455b942ed3752a4a639c301078a8cab3a57228cbb528a5484f128d3763c142ee7e528b99098e48d2146d273962280946569e2af091a24912e53a519a24154a3c4e5549c20854863b0144459bc4e52e4a3558af345212cca94455af71018e9058d8c551a2272911709e246cc5444b3569a25dbf42960a788a5414af2ecb3345fa99))))))
(br 83
(k 7 22 0xa5212889c2899467892352aeccb0a546ce145e468c8504975f89a2a889d2549462aaa12b4a52a5a248d9658c9c569628494a202fd6895270bdc919ca809ee47a747e95258acc78a7c56ae428d1a7e95290a524c933485112a59705)
(br 123
(br 79
(k 7 26 0x2cc4c64692a024b848d8e68d9c8f25cfa48a4259c241190a9b0892ce0ab9037c14e6809669d12e82905345731112ea311f26c5e48851a0c9b6298e59a945ca62a93840a523c97264a128cf968a35112760a70bc426ce188ab488952b120ae518e5ce471b0989ce128090a00f2348a428f9664ba3648cd1214b34da22519c2314c72cd1b26ce53854a3f5523f56278c64299c251a36af)
(br 81
(k 6 17 0x4445998e68c14474b925c9982a2e8c93a70a943f973092a4b11328088c964b36298e549c2fd18a58a2e54966e51fa5c9e2af1179c9ca708a52ca4eab)
(br 78
(k 7 21 0x1252963a908858fa364b9cb05385172368ba8462a3663a0a4dc4482a424d9565091e4865663a2f0114a8b98ea91254463a4da424ca2e2227ea4f2532ca5244a13858a48d8f0908731e46b918e3e65a5cab491ac455accf1)
(br 77
(k 6 12 0x5c98b1d1224b9e3114044b98aa523a8ca2291a03090f126622ad2328898a6895a91bf4489cab120a559728ca3e84962af172e1)
(br 89
(k 4 8 0xa52b4f140517444b91053848f214e52e556c5)
(br 88
(k 5 13 0xa51258491156c74d113150a224895a8d92e688af4cbf47eb84a91428b972e5)
(br 87
(k 6 11 0x3c472c14224f93955b11153190a12a60a9292547ce53e93256a94b9232349f292933091232360a8d8a5729454851b2a632284911f28d84a22789c2c7)
(br 126
(k 6 14 0x10646c150125ce5464344e591a6491a02414c73163a72901346368ca851114a8888f21c853958aab14aa927e5bc97344a996ab4e1)
(k 7 16 0x314e11013c4b925c993460a8ba847898e928fa23b193c4e5468c73c5f24c8f924a5c881464b93ec76028b9c2a511a7c8f9729c2a91174748924644997270fe47a3a44a34b96292e3148f494cb384b95289292e909230545d3223ca58ca221fe03090b925c9982a2e2e622245272e49925e1278891a4f0945d1132ce52158aab02fb2d258092346d2145ce525c993462249552445c2ad)))))))))
(br 81
(br 87
(k 2 3 0xafc9ce5)
(br 138
(k 5 10 0x11744427d8a5cc2496be4f10f9629ca63a030524efd2cc9b)
(k 7 24 0x344bb2a5293d525484991766894a489d28ea24b3284999767aa3a74c6462a6ce531c13e59972c52a4b18ca0b1111949d1196a0b091764b89796a328888d18a894460aab0b95298e88bc44249b2949f2cd8a7a9e2e10f53a62f0117631cc50fe58a8462a94a922278a66ab93bf431cf1888a53149b394c72ce0a7a9272ce1246cb33d5c247cc758a02f9222709fa729424f9665ca0a2858e589e29d)))
(br 89
(k 4 9 0x2028895258ab455a95052e48d9d2c5)
(br 88
(k 7 18 0x3a4bb12ead0af11e4bcb5192651d46ca95d996f51964ea4a5d8cb48a365c92d2e4bb32dea285ca2853e889a270c24939967088499723898978889754be44463af11114f91b264f12bca99f9764443c4e157b2cbb2a4d193bf49b)
(br 132
(br 92
(k 5 9 0x45c9d29e1c63a028d18a8ea2e52c64ab344579eb05)
(br 104
(k 4 10 0x11d11d1dc973a4cb96a3288c9d05)
(br 128
(k 4 5 0x2743f5432d3a47a9d270a2b17)
(br 130
(k 4 9 0x1fd1d25d42912268aa949d2bce5)
(br 85
(k 7 18 0x5052962996928a5489fca1abd2124648a4272c7497098a749148497a0a644498b1917713454728a53e65a1fe467aa421dd3d8e9414ca322eccb89a8457a2b1123a88a2a8982658b4114b1d4452125ce55d99717)
(k 7 19 0x3793e4da328d032d1f2d3852e9d12b25cf52571d18efd32d1b384fe21c1c4da7c9967f23d1d3a52125e5a3848f8c93632cf54b53a4c4f545c3692e90cb51946c993a49b8993ea107a87589a364c9c2a193abc4c40ef49246af5092e8acb44692f199388323d1d8b93a7093e2532745ce18988cc9dd2a5))))))
(br 92
(k 6 13 0x31d1b32c9b2b43c4a92858f0111a4d9c2628c54e91f45d018987d4fc4463a2674a944da26509d24e9e28d843a953f63c14ab23680b4414b3763956e5)
(br 104
(k 6 17 0x2371f25c9b32c49d1b466264d93f112a410e6f3f91b21d1e9187f23d2348a4255952474994fa324da2265c1412e929069ba952132d1944e3b010ab10c972ee268d87f54a32fd)
(br 126
(k 7 15 0x24aa53d51b264f1384ad44c89a37014448895a829e2a92268092e8d8834c8973145098d3a46d4d8a92d455ea32654c4d1b315153c55a7295f3f2ec8aa2272a36465121fd96628357233c6267f508734445298e509ca96a4acb5788da84a5465110fecb5491132c972bd5644ce546ca9232893148da26a14457727)
(br 128
(k 7 15 0xf92748dbd4e1454993a42a4fa4b51b5693b133c48da5a919225493270a2a78a26a52bc29f2b8ea268d93274a2244d1b3c49f2660a54cdccb1762063a8c9c2484469d323568c74e89b9d265a331d50941548a544ccb275563862317)
(br 87
(k 7 15 0x8ea848c9ca91a4274aaecb31c7cc5463a368c8c725d1b829368ac4c274c782bc44e8e593c44264a1246ab9328a93ecb31e0a46ce9465158989978a948ab84639e24b9363a48a8cb276471f88825d1d91a364d93af944626509c2ad)
(br 130
(k 7 17 0x4ca32a523c1da844491e48a2a74a3b13444474914a489a352523c9f3d5768da324e93688b14cb29e9da568d9322855278a268887aa4241cac294c52ed1e5494272a431b264f145491a368a92e8e9e24dd4a4ec4e7ec7)
(br 85
(k 6 12 0x9925c5dc9c15a52a428ec557611256a4abb4744958b48d77133c64e65be4469c27293623e909d272aeccb5687f4ec44529f274a2244cf93c596a9)
(k 7 16 0x485152ed1d2be9199648d3a9703fc8e5a9092e4ca36a124f1926c8f98e6598a4d9c20f54864e8f9972323a50bc44864678a749b89be44c847a3e90a36f125cc529ee526d5a394c526d3a3151926e2632cc74fc4445e3a93a2a4ca368c9367085331cc526ccb2b2469424b93a4d997137ca9450a328b9d22eccb24650c4df224ae144e22a9)))))))))))))))))
(br 99
(br 87
(br 135
(br 78
(k 4 9 0x1353f4a93949fa12669ca6592652c4ce1)
(br 79
(k 4 5 0x7d2a4e939497a368895319)
(br 86
(k 5 15 0xa1264bd23e925c9229098274a2ccb46ccd14a5ca3a7b88f15cf28d9cb25)
(k 7 16 0x8f4750944d1930460a362e51d46431b049989a346691e8d9229092a3051b204b12e63270a849291a66c442424ac4d1944512f112591c14468792e57a8da22829e2e9292928652449346ce18c97a5547badb2524a93c65e282a942e69e66846a4ccb899d2889c2a911e5ca424ca3a749961165c92265a4278c64e946a0a2e4e960a2315))))
(br 130
(k 7 14 0x44cb68f15144d16a124a30c249f0934e6365761266a3af50fe45ba4b911a5c92a8e93e529fa7cc54e50f9274b93c542499cb2120274972a319a479424053a2853e51952728bd46d011429293e519265ea36a52a6322132327522464a9285015ca22f7)
(br 137
(k 7 21 0x3f42a3015e9229097274bc426afd3951d244a725646749e2a12124be02196fd8e97a4ea9421cbd23ccd27e72a2ccb275faad22a509237eaa453a3a52922548ad244a9275015088d4748f1428b32d212449378be43f52d2e542c11f2a4a4a3f52a8e9522853a5e97274982b124e5496266bd51b1234ae4e90c6511)
(br 136
(k 4 7 0x48cf9334b3bdc6099a918c13c5ee7ca3501)
(br 79
(k 6 15 0xa1264a93e423646519f2fd11b15202b9232f52c446c24928e6519527aab48a9325897284b9497ba4294ad2a602589ea74b2c9d)
(br 78
(k 3 4 0x11a5ec8ca5)
(br 140
(k 7 14 0x115aeaf423c3e916c17ea34f511a7a972a111a7a8c138542a31ea183237ea2a3de364948d5197aa50a7939eea90a2a54a5304cb4951b2a646b10f54864e8d972708b1245212be58a8c90a84b9384f746c2429dfa8490950b94509cae9)
(k 7 16 0x32c295fa65c548d0a546c992e602a11fa7091d92a8c49e2a3dd1b2e646a714a5e9726591a28636a92c44c9729599648d3f4aca39689346c2414a47932fd8a9ee4690150925518f72354ead20258a12f921292b945ea12e923674952669caf5))))))))
(br 130
(br 135
(k 6 17 0x3dae447aa4478c532d264e99a4c9ca50a943db24929cb0919292aec92c842f49d32626849135d9ca9515252a421b5119ba7c9ba2272a5c91992659cb15)
(br 93
(k 6 13 0x1731bd2324a3d58f54973132267a94a5c93e64a842854a4fc245299abd08d89a5c7c9925ec8437a3a50a8ce5)
(br 138
(k 4 11 0x13e8daa4e5294c9424f92764f9fa97484a3)
(k 7 20 0x2367aa3248427c938d92ef502725eef139f92332dee78847cfcf7334c5528f73c5464dd4ea912b2a5254749d4649132d1b19aa14053e3a51b4052132cbe58c20d1b62a7ca33c5012a4f613f234750928432e6f1927513529234442f93a8994b3728d4eb911e309329b9ee66942c923a9ab942795f1f4952e4c5395193354a295464dc9d2e49bc8ca35391b244f73f51928cc529cb95493f90a22bd))))
(br 135
(br 79
(br 75
(k 5 16 0xad234911c32124c95454991c3113a509176fd32ca916254c8c9d)
(br 138
(k 4 14 0x10e48a3a909d288a3272a34f13f4cb24ca5)
(br 76
(k 5 11 0x176fd44495274889fa5098ae14245491250a364ea424aab4e939491)
(k 7 16 0x8cade90c74f146ce10617ea325c9cab11e28e962928fd8ca424aaec45976589fa72c447e9723f4918e8fd8d9252448f3f49546ce18c9caa522278922909268da3252962a924a8c925465215d9192e562284f752c242948d23dfa72a424aa365488b2548f46cfd484e588962ad0e68895a46a32589525dba492939919229092a729625495a4451d255092c5d29d))))
(br 78
(k 7 15 0xc5304f722c48d9a4c982b11d2a11631111ea9222c92224597258996ad12624e268d93265a2256b9428511549ca22d5a5e98284bf450962708e17e95a729929523a7e99a7291b3dce532ccd3c99254a94588a12c4e954a126494a97)
(br 84
(k 7 15 0x8f0fabb2651b0bb47a367bab4cb11e9fb34a10e6c511e5d9374aa36495233c5328c98a8ac444b5175699662942e91d2709e2b11252c4cb479768d98a8c88f8aa2250bf43290e46513479763dd9662a94509d29f96297)
(br 82
(br 75
(k 5 10 0x334991e27e933371fb193243ea331526e4c9931322e64a32e51fa8e996649cb09)
(br 114
(k 5 14 0x1ec9323d2324445c4c5c9ee952b51b2647baf4c9098ab523469731514309)
(k 7 16 0x79324448fd4ac64c518a254a13ba2e3f48d43aec49b045e98262c546490e49c47b8523314915e98223d9a1a4a14c925306331307b0bd0e49cc960c24cb043a2ccd14262a3ca7a4692c6c957e893a7f31244cd3162a65982ad1273e92a569823c4c18c860ab49524b2346ccd285fa47519254c13f6265dac4154ad12642a4e589768d38495285e28a8f1454952b4c146cb189845c7612b9)))
(br 138
(k 5 12 0x24e912e521254cb33466a6424e88cc51ac512e89b048ea225e996fd19a5e9e2c9)
(br 93
(k 6 10 0x254b90974797223d8a74a847899aad15a70c445088f4a97a22dc24c52546cbd4c9274ba228c98afd)
(k 7 16 0x9292a65a322469fa372525d11464e57e84791a48a3695474973a4e589909282fd3a4e550ac489843c4d1e0873a68313244954ba36245327b89732d9a25d21254fd122992f4e588ab44a942849d20c3176288d1cab149ae41fa9525c99284e95888f25cbd24521255113a4b93dd5af109593a323c4a13055a5e9c2c9)))))))
(br 83
(br 79
(k 5 14 0x3f450a36809c2a5045a4a659c2fd2b66ef51eae9232e52ed094549d)
(br 138
(k 6 13 0x4bd1b12f3f5163eaf48d992ad11648a8c2349525d92f515ae91925e9d265b94979cab91ca5cc2497a2e70a125c9e2a5)
(br 132
(k 5 9 0x394a52651138450a9e474c93fc9c44e2e7cac48cae49d)
(br 82
(k 6 17 0x12e4c52525e4647942729238d93723e325e8937093afd0ad32c8f2849124c9925ce127626f92e448c9723c932463a5c9c28c8ad2f4b9384c98993a7c9970122e5d9728093a56996f5)
(k 7 15 0x729523c57311135788975694264c0492a327891e909525ca2e20e0289962e124a8c91e4a9265493a4ba36728bd2027bc8ca132cb170bf48d92746c9d3252125d5a729114889d70a02f90bb8c9c2192a92ee268b93a1ec8525497274bb808a15c937748e56591b49d252555af5)))))
(br 81
(br 80
(k 6 12 0x893e4f747c2484897316325695266bf44b98221d5a4e9f301202e9112549627b9c27c9d2f12e499)
(k 7 20 0x4c4e523c9f1928e932529625c93f090a9a0a3a979312a5218d9323d478cbe324bd3e25c4793ea912f192e54a2a49f2955a23c9f2e6222e613012327a9c293a364c9198a96249d1b2c4e55691b889278492f66bf454a127292f47915444e55689780be45e9324f8bd2e6227c9523255a849faf72125ea6e4bc898c8c925c9980962889f25cb044793e2e602848b97aba44457a5895a9d04fc25153d51ac5))
(br 80
(br 79
(k 6 13 0x4fcad4849332c5488780c6d0923a84bdc84996b126a80952589ca9b9c2b9202e93c47e9ca849235d9d319)
(br 116
(k 4 8 0xb92ecb112a4c9627ac24c1404f1)
(br 120
(k 4 8 0x2e4cb2b4990b12ee268cbf4f723a90be4a9)
(br 92
(k 4 7 0x8b15c234bb46612809ea6f)
(br 123
(k 4 8 0xcd3f4394de528cd3951ead1fab1424c1)
(k 7 19 0x19a119c499484913d4a5989c30912d4792d488f92952e2357f5be424aa3a8d8f94cc4d190fe4798a669321fe4efd2668baa44744b932fd324f93f996c1097324cb23c93a364e9769095266bd4c1898970fca523c9d32cc12a460c6dfaad08c96c648e58ba5cf947ac47aa5a1bd2f45e4648a424a88ea12e18da327e932126f53f4bb54897a2e7f324cb60887264bb304a511e4e95265bf55b01))))))
(br 123
(k 6 13 0x11920c66c451711f091929d1e29f202659197e9e262aa438a3a5298a7e9caad1352a4f15293256923889fa62af47891b24c9d3845353d018883363a8d404cb8495272ae4529ca8c9f2c1)
(br 79
(k 6 14 0x3f53f25cf52328d93a4ca22629c2a911ab912f092824549927e9791ab42b52eb120256a2254972e907ca34975299a58a2245499444b1569d2f1)
(br 120
(k 7 15 0x91384b92624b976658972ec4ad06268ca225ebf44792e4c9522468c92f13444bd7e992b12e68e8899ba464b9326688b5d8669225ccbd1525e8a973131724891f1d25c47c6602a5202e922665976478a98084399a65a4f13445011152c62688a64a919a58aecbd7e822e3a9391a22527929625dbf54aad2621228b22688a3d2132cc925d5a4bd2715244843bf4c949d5a488874bc4d4af9)
(br 124
(k 6 13 0x234972449940464996b108f32d2e44d2f2751164aa4c11253f4c18a91525d274844ba43238988b17c89a5d3244d3a2264bcd60223e221928f2ec99444cb54ab427516c5)
(br 93
(k 6 16 0x89bd4fd26491a224897a8d9329511a9297a72a363d9328c88d3961222b010fe8d44a9438a22809fa3f427a351191ab40f701444b14784ac8d192b4b146aa48cb1427ae456a32e9)
(br 126
(k 5 11 0xcb2f44693f4b97a8d93288ac49293288aa41bc979197aad2024ca22a0a1246b34c5)
(br 128
(k 6 17 0x12d21d11274d220d113da3c47a5c97c648a88acbe4a8c9159184c834c5d2546434e1cb68f549824cd134ba941323d97aa947935274a94452348487264c1474a532d2ead23ae9424b9)
(k 7 19 0x12e649fd8266a9444ce947972232489968f196973a4c52e49d7aaa4255924e89fa3d2e5c870872a569493a489c266a5d1b2662e65a3e1223cb98889744552b1192609134789a9533f0b14951b96a4e8ab24b9314cb7aab46291e335627295a74972bd))))))))))))))
(br 87
(br 96
(br 136
(k 6 17 0x10f1334488d4a976394934b8194d946709671910f28cbd9eab4464ff7b9670107d264f92ecff28d1a559671f12343ce1454a346c6c96a9e45932809368ea3713424b9)
(br 137
(k 7 19 0x25a8ad5c4a9d2909628e8b58c9766a9392ed430f119469425597afd2a28e9d28ca2a5e96aa50b5464d593c243a48aa333d474bb8790f26ca13a4cb84ae416b2732d42f92ae55a7e61cab32e4e55dfe7ca5c47c953a4a14d51a8e9ca4d94a7c97aad24e8ec6d01)
(br 128
(k 5 12 0x4766a9092259c251b2e4ad4bc99a365cc6455cbd96932ff)
(br 86
(k 5 13 0x22a7ebfce112726e2a729fa59a3e7fc3cbd21ef712b28d1f2964e4dbe491a2a5ca1e74a431b)
(br 135
(k 7 19 0x3a51d1ab1f384a8895484e9a08954696a113334ba37192324c9faab2323f5158ea6c8ca3e47e4e70b2c47c97264a0a7a4cbf4e92d64ea123a8f9c22d6325ea94356662fb3346c9926e7b0908d8ea424a8cb8f91d8c9768da124d95770ae4395d28f9c232d1b8c8bd5d9aab12329cbdc504a532e4eff)
(br 80
(k 6 14 0x23e6ad04b54640979592274a36a58e97309141939fe176939168d848e535493cae3a4b88c9226a94b278d9664c89ec9d4625d36fd093a372b849caf9)
(br 124
(k 3 4 0x11f2c4e12473d)
(br 123
(k 5 11 0x119294cb0978c956fd03e94a8d24ccb8c927384fd2963a6a957091fa8d97ab3)
(k 7 17 0x4649928ca54a9f4972ac2d497244d58c93208ebf4e18c9d341264e5448e9464fd4d8559331f2c54652bfc4aa32518b548c9124d1b35437c64a323a909327ea264f091fa254e98a8e98e9092ad2e4c87e9d32714a7ea5c9b8c9cacb2325186aa3a8da564ac652332d6a748aba5674ad4bb11d4a49532d6a4dc65feb90a35a9d212b09265fa5ea3eb3)))))))))
(br 124
(k 7 16 0x872a43c5326a8eea5226ab384a12c5111e2509c26aab51d0ad91a3e425662827ac4d422cd52889334b509589133f51b2a4ad4454f27404909ca4263a4b9e27e95a8887ea5b1d3554a589520def72231d384b144e3e7ab2ca3)
(br 88
(br 81
(k 0 0 0x0)
(br 136
(k 5 13 0x2f51b2a465a6d092749f24f1329ce514eaf99666a364f5325d93e55a267297c7299a97)
(br 83
(k 4 9 0x196849aa5098e4f2339497)
(br 137
(k 6 15 0xcd32d1b2f4a917ae912a65a3ef51235d9576594a4ea3654a325e84ba549d32cab2f64efd1766594a8d9aa8c9d2254cb3a64f0923e5eb945d9965ebfc3c49d2f4e51b646b9)
(k 7 21 0x3dc9393f191554a9429f8fd4ba3625cfd4ca32385524e8cd2753e28596334bb2754a464f72f5ab0f12b274fd5088ca5d76658a111e4893ecb3349d52c243c49f35487a364e9420d49d27cdb0991ae425e12708b50fc9f274a9659093f4cb3dcd543c9d2ad9a5c97aff097335fe5c8a12e612f509523c912652e55a36549e227d965c97ae90bd27e1e2ec9d8496a52952283092a5eae5)))))
(br 132
(br 122
(k 7 17 0x29c9546ccd2649d464e909d6693274a329725a74a32a1172e5091284fd4696674a946ab4e4494ecb0974b5269296665a368c93a52ad4409fa2a2bb3f53da18cd465428aaac30aa1464d52ccb929c9d396462cd6a6589d44cbb55c84a3)
(br 81
(k 4 9 0x13b3a4494fd2e59a889d3273dce5)
(br 137
(k 7 18 0x55c973951b11a749cab94644b993ab9168ca6c9d2d4469aa8c9d2a508d3550249a2248d728d9ca48d328c8973f51b4e84c91cfd558fd394e946d19508ab25d1b285193a54a48d113954e172909ca5b46d192aca543ca15ac9d01)
(br 92
(k 6 16 0x1334fd2b4649d2d4e92849ea4625491484938c848a36365980146cb55093a889d3272321dd364e9d226d19599274f6230f1120e946b549d4464ea70ab285113691259bdc225ee599d301)
(br 90
(k 6 12 0x4944fa85211c30f10f4d4e2952945093e4952324ce19094a9946cab24a8aa6cd51ee0e28925cd5408972853220a6aa06327fa2a53831a84ab3a54acb)
(br 123
(k 7 15 0x43d114949192e9924aa524cab4750527a8091e87a0aa124a5591e5092682a3a9b2468e88d23c934d942829569d1aa88936809c255a7c509368791e4f94ab31568ca2246512257051571d354449229491653a8499528954449d3561ecb)
(k 7 18 0x13d3548caeccb09524493474e148d194452e3544746511454fd0e24953a4c926709fa8aa228cd0d564b52b1cb192331b3a543271254159a494e14e892b349d4f8ad9d297464e150919445cb0f1c28c93a4f9ca494a124d1d275231764bc64e13a64e32ccd2649d49519384afa4a8c9d29f3961ea5266658469431993a9c46576729234644ca850f93acc4551d969aa1ab335d99701)))))))
(br 135
(br 89
(k 7 22 0x82cf4910d2748f282a54e525d1b12593c6492a32889d2728569b24a9aa3e4d97a489fa3ca0a7292e8da748f9365d9193e9ca82a4b1524a3792e74a324d9ca9f20a4e9ca8d93621c2e937413ea84929ca6aaa449e4a72a943c49f4393a4b9365d97a749caad12548e4e4ba3649e32255254651f3a62a5694a82ad45c8fa5a92e4d93a4f82d64b1d2e5191e2ad394fd5ebdc16b25b195299)
(br 82
(k 7 18 0x4a9ee8e9524e8bd2af168107fa05965d92e4cc142f4d548c549f3346599a3349982a84aea4e469564b9328a93e4e97ae51428295224b1d4649f44d156597ae90917ea2a7497aad24a8f9568e92e549ee496324ea2a4f95af123e8c93a5597a7fb84939327f9d28f93a89a2a6697a70956b5)
(br 123
(k 7 16 0x1264aa249712eab1e282a3ea112f19132495124b8978ca6c929c29d14244a227092e4da7c66aa44b93ee512eff0e26a9364e9ca09b4d3947d3fd12b911647cfd4492e4d94226ca13f4e14e8974f9aa729fead095394e26a9124ba364ca322054225d3a334e14f8e5569feb5)
(br 90
(k 7 16 0x544e509591c9c899268ea5d1b1254492a6aa3699464899ca464e94ba6c1d24cc9d1365a365ca749a87499a694951f44e4e44c934752e2249b255321967492e99a27278cc544ba7c264e993a842352547ca13a49d44e4ead12e49c97394bd9e86a9d24bc9e3225d364e9424f89925c9527c9b3a4e544d5aff2ae5092e569fe55d7a4e972e1)
(br 127
(k 6 17 0x4b9558a9973d46465a6c9ea7450a268c996ab1364e9968ca7c8cc448caa4e5141484cb27d1d8aa224d93a549ca5055674942b904bc54e9474953349d2e49b444e52f4cb9eab4e1)
(br 112
(k 5 11 0x1428ec7c485115c95592899c9c9b3c6328daf49d24aad24a5693a9f24efd)
(br 86
(k 7 17 0x8d46ca924e8e8a11d51d6692265a364ebf4e526cd508d2271d256825b4939f642788878f9ca25d9649ccd19b2139493255324dc544b9ca9f0a9474a15da364d93a72ba4669d29392e8d9fa4d9cb11126bd)
(br 92
(k 7 17 0x894648e9aa2f91d4949b44c14e911f32e4e8ea324dc543a51955b9446927234cb4899a20a78a24e93552632e3e20a8d2a49124cd54aa3a8d9158c93632d3a2ad19275cb130d582936558da65a7ea127a24e929cccb4863e8ea36334bd4ea324d9d311)
(br 84
(k 6 16 0x12527e919231f2549719b1b19a5ea65190cd4b97a9b24a509369d0e535682909fa4d91a4ba0a74c549f115484e99393ebb17a32e4e4fbc48c92e7e99b11)
(br 136
(k 4 8 0x92932464e94a9fb270bb4fa4acd12e7ea7505)
(br 80
(k 6 16 0xfd3c4cb2929e922829e274a34953547492282895244e989a5c43c6c8ea3e74a7c6a9131926c6590e8d8de9d24ee5)
(br 114
(k 5 9 0x23c9d2451f3f51935425c9b2452147c9f4ea32cb)
(br 79
(k 4 10 0xd59ea4a4992532cab4c93a8e8f14ba0acd)
(k 7 17 0x11f25d1b24a7d40d540fa7891f554a927498aa9aa954863e8daf4455253e91e24a7d9192207993c9642414bd48491498aaa548f484cb2463e545273c5d24b93f8da6424c898a9e31907725c934159a9b11249646488bd35505909262548f245218f891c9e3a8d92e4da74255578a9e274a4266847b34bb4c8cd4b8cd4d9153a63232c92964e944c4b8ce9b4e8cd4fc9b32dfaab))))))))))))))
(br 81
(k 7 14 0x99957572cc66c9c809fa414fd2651f2b4e1274b5529aaf720a8ea02709421565a9fa668a72194b155e87127c4d944e1224f75c95a2f5d2ff136494e9294b92ad7a569eae50a72ad013f62a20a7ea02ab2cd9b11)
(br 136
(br 114
(k 5 13 0x11929e4e8fa26cb1234551abd24a9d23e9f12eff3f491ab4b3)
(br 89
(k 6 18 0x1a41f52a5e9768e952f125c548d2993f45ec6491a6c8e87d2a4e1669fa9d23e7ec548fa7c4751b3f59a549763dd2ead24a5ec04e9)
(br 116
(k 3 4 0x1050ff82b2cbd)
(br 93
(k 6 15 0x4945ca4270c7c8fc6d1d25c9292e70a64fd46493a9c4bab447e464ba3647d1b4cc4c99957012aef1)
(br 86
(k 6 16 0x47cf70876599a7ebc495a5d1b08fc5525245211ee953f51b91a6425dee9b12b4b9369d1ee9f08791a3e4dc4c48ca74bc04ff)
(k 7 17 0x2528aa371f19a5ea3b25105448fd65c642ac9991866997234563e9b24a70a742a5254851b919964964ea723225dee9f23f1320a24a55a3a8d95323669964fc044b882a249780a324d93a32d3e25d4e89bfc929124964e254914949f4863e19678a263222a713363a48c8b8d9c24d8669f53a808631e51922ce17f95b3fe2648d4eb9))))))
(br 123
(br 89
(k 5 12 0xb524c914849b47ce526501384fd0c2549c24151b2b4fa25d1b2956acd)
(br 90
(k 6 12 0x48c971364ba7d192927893a909ca8ca36bd2844c93ea519a6a8feab1124b93e669c26a9ca5c95aff)
(br 92
(k 6 12 0x12546d7a66a0226d4346d19474be55c142a60a7fa3a24705405363fca92b53a539c24f9ca4155689)
(br 86
(k 4 11 0x11e6599a499aa4e93e33637013fce5)
(br 85
(k 6 14 0x1fe6593278a249720a80a6c7f9e26592f1923e9d27c44bf4414f191a84459324e9c26aa949289d264a96593ee5)
(br 127
(k 5 11 0x11d3f4a12d32d384a0c644ba6c809fa70a749f0e18ca9ce5)
(k 7 19 0x123484d50cd4a63e8e922909266a92f0524690a3a6a87d47d1d66c6c4ab94469e24948b65c641849924521604fd394c7b354d25e0a23e329b12124cfd4760a8d87d3853672a7446e464ba3a70a7c8ca428f9324e9aa829e22927892e529fb0514991c6c48d1d32e029d66a8450e468d88f8e9ca70905294f1404e146e326a850c649b3c49d26596a70929fb2324c9982a3619a6aa5d965e927385e2a9)))))))
(br 112
(k 6 17 0x3c4bd2ad1b097669529694e5e8a09164891e49a428f9568d2849726e3256bfc232972ae2a56c044ba325095a5c9eab5)
(br 90
(k 7 22 0x12146d1d3348dbd5193949f1561872e5966ac54e54b64e4b9d21565ca24d525e3225d364753a2ac974fbfc0ba65a364e4b91f8d8cb4ca32224974d93a5ec4c2e64ea10ff2f64ea512725c9b5050544dfea707aa264ba3e4a93f153a52d395fead2cc919564fa3a50a36529664ea26f1)
(br 127
(br 92
(k 6 14 0x4393344c14659171926c9d11544e0a8ca3a4d93b01043a3b1582a324ea7c22a878288b8caeca10afcce0a899ea41512a72b4e9)
(br 86
(k 3 4 0x4748f284bd)
(br 94
(k 5 9 0x3bc14fd4649b3542ae4e72c551316b3f62ab6a0aa7)
(k 7 16 0x1052647aab64da024c94a891164ca3a4dc55131528e9fa254cb4755623d13484934752e414a54c8892951d4e88eccc993f49544c829329727542254933f51d2949720a54a6465a753ecd2ae11e82c551d48501558472952e1338fa02ab5488b8c919474977e8abd062623d2750aec1ab972a66674a26658a93a521254f5414cb8ca9c21e0a50a3a4b9fa8994ee5))))
(br 147
(k 7 13 0x121454cd274a53951926a949524e9ca96a3252a5c9f92ea8a365295a749ca5da84aaa3e4e9aa52942ab27a789aa2f45dc8cf58d82c9e252af6324e8977285399a72d9c3559a4e9f626264cd275424f4f12467ac6c3ec4c9d13aa13955a0cda094e8d25278a2653a5c4694a89ab49d28596284bd32d56fd)
(k 7 20 0x871325c9cb5708d4a52546ce53545da4572668918c9231dd3632cd54948f39491484954749b4e827091484f1354cd2e49d3a51a87548533a4e51fc379cccb2e6748ee9b4649d112a94f8999126aa1d422e444a4292a7c9128454a4a47942954749b4649d3a44cd0f1544d563349293a48a36749527aae69f125669dd4a1232ace533d5d7a21d6705)))))))))))))
(br 96
(br 94
(k 4 11 0x95404ff324a53f4d12649b2d4e5)
(br 88
(k 6 13 0xe127472a325d9ab0f2cc5992b091362cca52ee1ee9095385fe8793a72966fd23a4ea122cd0987c445d8ad2ee1f13264f9)
(br 92
(k 5 14 0x56a3472a3e8c94a4daac34a8ca13a44c4e9469424ec250132c2ccc532dca8895a809c24ebdcd1)
(br 124
(k 6 15 0xd5475274accb48c8ea131140455996a5202ad12e4e94a9e94255a02c9246e123e4da3ae510e689c31b12e689aab5)
(br 128
(k 6 20 0x17c7f45cbb2349124d465593289a949d4445d946ad3a4d109b2449325d468984bccd1345e2a749a28732c8c95a465961fcff5589945cc9599a2f7)
(br 81
(k 7 15 0xd54c537464e123259993110ff0912e64a32b518a8e8b521e32475192653648495314b54662e3853a2d445ce54396a7b9924ea25561565a98b1d254993f4bb5088c98b372551d2329b264c9276220972d64f198491d26cf7394e15b45a9ca7b92a4d94264cdc44556649ee4e94287568951dc9b2848c9ca4ea1dd2ff)
(br 93
(k 7 15 0x911194aa94969c2ad3a48ca270f34444c913949946bf429662889d30912a72b54389a2708be8c85f4fe267488e91cfd345426a88938449d2198a264a9d23a63aad34412b231a37f17d5a355564cbf4a127a4a9328ca1264c4491ace1e97)
(br 126
(k 7 19 0x2628a92a499430f21c4cce54ba9444811a1c913dd0f469aa628914c899bfc9343cc52653604f3550e4ba3b274e8469ca35a5cc5444d58987fa5e2a314e552887509c20ea52c751334515126489ca5293a11c3cf70d144ca5284cb7fa1d5aab27e16e4643c499564ca5d1b4644d95a68a8416d2e62a75eeb3)
(br 89
(k 5 11 0x474950fa4a9564c9d2e52d49d3546a932889d30923a1f51746e22688c584992f7)
(br 85
(br 123
(k 6 16 0x9921c4251f264e1989928918a5ac64394b54489890e909270f3fe328f9aa4ca6c384cb62a94629232350f294872261264a743fa848c9321cb6b282919ca7f62c447290e52992ad)
(k 7 18 0x22e8490294926509d30f26ee52949b3249d44c72ab48995a74b44cb2624cd272d63a70864ab5213862a4ca324cd193862268a121c2aba249b3462615b313a4e126270c843855a74c749914b190569d264ad4569b16a6594a4c9371323a9d14a5ab44709191328c9375598c45093561e97))
(k 6 15 0xe52d4709172d63aa52544856b13264385733254b190ad72932a13449d1c24a93a68c444d98a56bfc4694a4892a4c98a2955a25e2e889a2f712d4ba2a7484dc74f73848752a2309)))))))))))
(br 94
(br 92
(k 5 14 0x2acb3344459464e9d26a953174448cbfce50de548a92acd1295ff0525e58c6c7fc5513)
(br 83
(br 138
(k 6 18 0x4cc466c727106a32c68f1569524c559fb112031d20264a64e526c1e48b416328e936b525e8e936a52a4ad44c88a3a788bb3854a729fe5a9ab17)
(br 82
(k 6 12 0x99992ff0f1264d180bdcb309d48c932ccf1265ee89c1482932899761364ea24b55595a59b94559367295a465132649d394ad7f9c278bf4809ca8c95a7ea2f1b)
(k 7 20 0x12f354b5395252c4a32ac93254994649d3f4a911e469e29092664952519625ab84d120258913444b17096a68c5c445212a442c74d545dee3f5115da26649ca569c22d49b2ace107d459c337394c9a6844b24519d26ac9e62ff22291a4249a2e5896ab3)))
(br 71
(k 7 19 0x444fd2c68da3e4d87914e3a709fa80accd51c23898a13688992e1449665ad4aab12d889fa0dc9b2ce1e689526aab42ac7d26c99274a334566b11664894a58b941d28898a68cc52d465134062e5688b45d1947c953951126dee6495270933405673dcd5415461aa712551d4051933513444a33457635562ff)
(k 7 19 0x3c927253451b484c5254c93943c4c9828cd3c63b0f45c64a0a4e93678c44e1192529a28d86e4d93b013f41feb1a6c9148493324e58289148493274b57089345d0522cc98894a4ad27385113fcd57e88fac69b45d9a136b3809e2ab1053444bb98de559aa7fa8c529fa99))))
(br 128
(br 124
(k 4 13 0x294a72a4d52ad0525d1120ac93449527ce1)
(br 126
(k 4 9 0x1254251b2a51119a88b44cb264d5)
(br 81
(k 7 16 0x9746ccd2a4f123a52a6a29d2d7096727d2f8c9198b9194251d50952ff03ec15fe7b94270a12b91fe10e8bbfd763fcf735572ab1e222e4ebfcf13dccd6497223ca155ab45c9528bba44ea12789d27b99ab3172848ad8b95666b444649b23acd275fe2e5ee3fcd127cf72e55a7496711)
(br 136
(k 6 14 0x1ee4ebfc1fecd175ee65a7ca744ce128299b243dcff6597232c3857264ccd5689ab4e91193a44fb34969d254ab482b45137faec48d1b474ad414994649b29cb97b9d2b3)
(br 93
(br 127
(k 7 16 0x9525c8ba424be324ce0a899d2a707f829c28ca7cad8a58ea4282a268b9328c9d24faac8492a70a26385194b9198b9d2a1105464f58a9199092a4163a2ae128b890a127092289a9d42669d2b920a4d66684b4445d0e2ad3e8c9a250963539d2a91c225e5a549aaad)
(k 6 21 0x1b4fe5b52f52b2437aad2523c55a5491484b34749708f29495484b308c977aa84559661fc8f255252cd1b485ea21d4a4ba651924270c4cf112e7094aad2a4d1))
(br 104
(k 6 12 0xf709193b2e95af732d3e89850d1af746d172b513538cd84956b92368c93a5395a54a12334a78b956b3)
(br 89
(k 6 13 0x3c4e9384c908723cab41482c741f4878ba0a9746c5594a4aa364fa74b92365692e4d972a912d4793e4b9365cc259af7)
(k 7 18 0x13532cfe70a32f707f5051926cd265a0aff22e45c4c91a428c94e829fe89a84504d2829967baa4505fe82996f5046c6cf7485164cd1524d2e4e9c2789368989b3dce144d5622ef765ab4e91ee4cce94248e84fe9a8d2a4ff3392a2848d6aa128cbdccb4f83dc894849f3a51b0546446c5cf51eea144d4e26d192a5052943fc8744cf52a59a8b5584d93a65bdcff44ca9569c2b9))))))))
(br 93
(br 124
(k 0 0 0x0)
(br 83
(br 139
(k 7 20 0x4ba269195690825f1e7d2ad6a23a8d96a6f245420fa72b55212853228272d3d727087aa2a5a94270c8d4b09444af92e7093288a8c88aa498a124a9562351d2629723c91484950ab11a64e1a0a321564892a5cd051950a2651a2254bfcd105a9a26aa355691ab4f1)
(br 86
(k 3 7 0x1273f4e92d5132a4e1)
(br 112
(k 5 15 0x1272348f265132a45a9464b8b6ad319294f54691e48931464a54f93254a27153f511)
(br 85
(k 5 16 0x394f54a499474914849528497344fd1925c9d33344d1107f05)
(k 7 21 0x4bc894a527394d53a4d153c27697b551d4a48b3d425c9f22cd28d2556a689fb1912e4f4e999c144c52f9391684a0a2348b4163223c97489739092922d054ab247492f130b53e922205fa4a9d282932899a2a112f112427a92a8e8c9265294149123d1d3f62a889ca23272ad4c923c912848c9d31d3f49941474bd4dea323282a26b991944d2ea522a7493288942899a282ae6a9)))))
(br 126
(k 7 15 0x22499444d144cc512ea1266cd384529ca7092e889a2222c53451d3952d414e128666ab12743956a911938662529aa66ac45be6670a5a54ab44b88725c99464e14553e132970ee9f13e55a37195085bd193352a55a5c50a7d4a25d153156649d5212278932509c29727c4ba366aa94b30254b93f112a56244d27116973355b0f)
(br 120
(k 6 17 0x689d28c956889662f84892a5994acd465054396a44d1d24521254e13a51945cb3444ad284b123270a2a64a952f0f)
(br 127
(br 88
(k 6 12 0x8ca543ea84cd34498c444ba9488c3c939d2ad04ba3c9f2a5ea8799ae10a14b93e689c227d1166c24b9)
(br 104
(k 6 13 0x874248299a5aaad1d13e90a629708f9a49155a649392f1908d88922909725ac5c43c4c4796a4fa26a110f82aa44461e5496aad)
(br 86
(k 7 19 0x899224a9469724228ccd479d20be4aa2e8991f15475213a52e5088bd24953a5216acb49392e4788f3152948527295324a9d30f09fc4e5ae1276ad88d3a5213867a8f88d2451f3952a49e3a899471110f46aa42f9c289ad4519d2549cab9)
(br 92
(k 5 10 0x22a72a227492723e4aa35134463255e0a2a51927d13414cd878a52452128ce54149f3361287)
(br 132
(k 6 12 0xc94149711943a0a7487164aac4ba7c4b93e55a849eb842852eb53224a9053a497264a32ad0e25ca34f96aa5097509154aa3a8794a5a93ecd)
(br 84
(k 6 17 0x9694670bd51924214a4691e709ab1596a32872329f12b05156b791f13112e922ea11122ad8a82a26749c31124e88a428ca267094282c3cb5)
(br 130
(k 6 18 0x25d1d46410ec5409ea48a4272a3a8c992ab354b523e4394a2552e8ca7c25d21396825a9d28e8974f8973a5328c94aa326a64a3251a849ea32899cb112670f)
(k 7 19 0x7d0771722e90c651d264e90955cce92d92ea50e944ad496a329f12e7496b1323a8c91747489a64b528d2e11d3ea10be4a93e899d31112e4799a908529a43165a8d11f1f2452109940922958a8c52963a56dc225e268c8a5748955a92d475194f812b1749d134758b4119ac93a5198887ac5d42ab24e4ba3a2b73d44d5690921749c249e32464cd6a8e9224c917d6a55c874f931466230f))))))))
(k 7 20 0x84a0a4a99a689d2386ae559662f8c52cf3346d054846899b1f2551511a99464a908d4859a54b8491a0a7491aa5232b34396a08f2667a969aa8ec24e14647090f170e13556b1527c5aa3223acd9393ea124e4891e4a88f3356749c9145ca1709a274ab44f55b112264a95a254e18a93e44d6aa50d516c93cf646b30b53253f89c152f0f))))))
(br 124
(k 7 18 0x212889527892523ccb47c4249d99a3e5092a9b21265a944db945593a52aa58a688c546cc93555a4248eb14d12129923a8d9ca9f2c69b1a29d18a64a12a321268a84f10829fc9d6293e689e272a9488a0a78aa48d95278992ad5991b2649d2a51f394cb14b1d324d514a559aa92c24ad5a8a146ca74949bb2cc9394f12d56226c8d294a310f2327dc2f7)
(br 83
(br 81
(k 6 12 0x3c4d11730524e5cc2468ab4424b5649a24455a3251b274e97ac5c8c9ea509624ccf75a447a4e4e9eead24e7bad4a141592ff1fe4e9427bb84fd)
(br 112
(k 5 12 0x1569093a50a2256bfccb0ff3c511649fc848b5264a52a4ad22c9d285117fcccf7)
(br 120
(k 4 6 0xe92b52523a54a2264bdcfd)
(br 92
(k 6 17 0x1251194952924cff2a5212451b7ba2705444b12b4569625aaac8d9ee504ff4651b0f737c5d153d513848549127fa3a55bdd1382966d5)
(br 89
(k 5 11 0x465051fa4ca0a4b95288962d10fe8da425096291a32889ee425a317)
(br 126
(k 3 4 0x55bdc91ab505)
(br 130
(k 6 17 0xff355133d4485a27a9ca6a9d21fc85242949ca6abfc8ca529199272a949da569310a7f9ca954749d46ca110aa19428da7ca92adeeb5)
(k 7 17 0x2126ac551d27ce5284a92c5111ea6a96a559424fa2cd13a4849264e9ca55a3a589525094a689d22be42592b5344ff271fe658ff44449a5d1332e4e24eff4451332d62688a19a27f2c5131a2939d265bfc89aa56b17232889ca095354b57f94ae5649a2f71fe7b93e898ff1fe5a997271152c5112ac9d7fa368b3dd92689d2ad))))))))
(br 126
(br 120
(k 5 11 0x2c48893256acd1927505454a52a4939238e93e24c8aaac952849f335965894a97)
(br 122
(k 4 9 0x8a9528c9aa4eb1513384cb)
(br 88
(k 7 16 0x48c478fa6a9430f294a30672961e2326683f87bdce147b2c284a33852e23c97245112a4335094f9422152e8c9524cb461eb312a12e88b44d54644aa324ca6c9d878cb7f8cb8988f5084fc3cd50ff65c649d12a4e9aa9b44ce154946ab11b222a0bfc7f91e4b92249a2250a3652c3d1328d9a65ab4e5)
(br 86
(k 7 16 0xa14540953dd1d4693e97879fe6290f21c9f394c550b2c5098a7284d9324ea2a7587acc50a8c658b324495384cb25e1e18a9f8d9322cd238a9ca89946a50cb4381d5970f394ff4b9321fe72a5d363853a8a89938445a2ac532d3e43cc5898913949b274e132d133fd42314b352915444e534546ab)
(br 89
(k 7 16 0x12b2551112252893c264aab0954759a9746c62a3670a642458b1912e8d94aa909b689c29d0953f9364b8fa2649d68a32a118aa3394559a2244494f282a553e12a4fb352e53c814149120a4b90a55b45424ca32244952650946462b46f71fc0dc7f48d3e4b9322b4d8912644fa36c54e8974162a3149298a9f52897294d55489b24c9d1e5cb0f)
(k 7 17 0x464d57b88b879968aa7ca31166893a899caa120a8ea326a93a335273451932d1d4249d44c479965b1fdfe2251d264d5089829aa4a9ca7fa3a19e3250a6c8e9ca4ca75ee2ca8ebdc4492a8e9234ca7c339a24c9264aa3a65a129b1368e9964ca7443d3e919268ec551388915425194749d284f7345460d21fccb8e9528c86acc546f744d4aab))))))
(br 120
(br 88
(k 6 16 0x12546d9a64bdc25cb515a4aa6d3e8c84bb34cb255568b91d45d430f44ca51ee24ecd879c2b31eea32a4e919a529d2b9)
(br 89
(k 7 18 0x1fc8126d292764a5c8b94fa3a6492e09b8fa224891f4793a4b92650a3a8db34c982bdc2451d6696a8d9724ca3225511464994b840a3a9b46c46cb95ab45192653e25d1b27cb9344994e8d1244c92ac95464992e43ca7d4a8a91747cab2551b2e44fa2e4e92e8c9564cb45423dcb954c3c45e225196a43c9b28ca545592509a2ad0972a61ee9)
(br 86
(k 6 16 0x4ac3c8709bad4cb23a972649d2a51587a7c658c9454cb22a32c9f9e9c29722a4da661e3362e1930f4e9a2508cb2749b89aac7ba8c474c987a94e9)
(k 7 21 0x8da3a4cb35212a495274495232471f25c992559a54c3d153a41268a89b9b952649d2899328c93b0f4bb2c7ba8c82946529c226c8ea0a44a345a8e645a4c46c6c9113639c7ca119b11254a93a519294e1454146a92549b9da1e544a126d9a70bdd3eb908f44d2a21e4ca92cd7b8cd27ca93244ba3270aaa8fc3d171c29d1eea3117133a56a16a8ca22549165085d7b9469f38572324d12e54aab))))
(br 112
(br 89
(k 5 15 0x31499325564ba368ca2e5c84a922ab48448d2193946b5294b125c994649b19aa127e12f7)
(br 88
(k 5 8 0x26ca12b4b513e8b93b0f10f50a27092a44591ecb)
(br 132
(k 6 20 0x3147fa5ca521e43cff2151562a7d130469fc9523c996286d5a9229092e25d2b7fa1e8c844b153e225468a81c49526dee8793251b15428994aab)
(br 85
(k 7 18 0xff26c5704cbdc9362a351308f7bc747fc648cad4468c532e3a9d047b1423ad5ff1518a5a92e48844b16228c91f18b0f8aa7c4591522c7f9c53e65ae4659165ca2644cff8ca84449425caa4628cd23d212a51524f192e4ad274a17fa8c93a3e65a324ea2656bd4629167a96aa5)
(k 7 18 0x23495264c921e669ea49bfcb9172464977f93265865a365cab4659724896a32c5c9973323c918f8b54e8b54bc75198784bad51b8a862c7542315ea9f08b485174649d7f823cf74952124d9311568b55c84591e4a96a48b249d7a9192e4cd50a8c4392e4650f4f8b5264cd2b49d518c57ba948ba4a899137a89f5a972335eea9)))))
(br 123
(br 89
(br 86
(k 5 14 0x47d1d6684f4d89d62a365494645d9272c44a1294b5)
(br 132
(k 7 18 0x122c519244a4e62a0a953444a936909a2b512b4a922909268ea5c9921f192ca4d8793da3a8c9a25aa946886e4792e4da74b908f87a4648a42499114152a58e3a4b8b54c9233154a4ea7c988a540a0a4c51945d9268a84284a53250f66ac44b91e4fa0a58972a3)
(k 7 17 0x4151d66a5c82b244bad49925e25c569b1a25a8972a4b5409ca4ca7425cc924a91a3f413159b172e458c9192e7f46d9a6292a21e47a3a4ba36cd31622729324ea7c48c9346d1d2759a649328c9ca8ba84142d131499274c93960aa523a649ca324d127622a319a5289b29482b364a4c53225e3225d3a3362e47d722424a9cb052564792a9199b2525c992753e26542ab13e8ea36649cab1)))
(br 88
(k 5 9 0x13ecd19a688d14786a96acd4fa2309222e51224e99a51ae45094a88956cb)
(br 86
(k 5 11 0x3fca321e64847932c5324b945d5619a7fa3e2151e4963a8d952c54f8c53454711)
(br 85
(br 92
(k 6 13 0x3148d3fd1f26ce53544692249a324ac2505284a329426e468ca4248a1e728a926d2147e22315212551944509829469f)
(k 7 16 0x112992352510a36a3c953546592a9b117190cb44a3254932e523e6aa466590944c144792523d129192a1b537729238e9323fe320da8948d1d25433c649d4dc4443a8c7f8ff828509229093a659b4971271928e1248ca925c72a32394cd34d0622c92ce196cd2c69b1369d23e6ac3cfe315093952325c9d3553e51ad4b299a6a942174ff32c99254a9274a3324309428e936659854ec258a25d6aa5))
(br 92
(k 7 20 0x1371426ac3c5a9526693a26672a44be1d4712a48d24d1b255212751d12254b14e54651252c141e646232409fe6745952928d13353a48a4249a3a2252a34521316371103ca260a5aa8c234f27f93343c829ccff45922909262469124d218e86d2249534491484934e9423454a519235ac246889b658ab8c544c14e54f9aa5092332d1728ca18481a25d4fc14e53554a26ca12949d4261e87)
(k 7 18 0xd12047f88f4ed0f3fe0a8ca0c414e547b2c44a8c4cb5432c519224a99265df49d41a9424b49919261f51f334d57f891b152125e3a4a84b942ff8c92347cd58d93a4ac9ea14973fd19484931fe99274d5849ca12e6489b31612729fd9627ce5212d1354c9275464dc68cf48d2652525d2124d1b2549d3950935417d2ecb878a925c8d24d1b43d374649d08324d256893b0935459e12a3394cb3254ab5))))))
(br 92
(br 79
(br 135
(br 89
(k 5 13 0x13691a426ab3495344b11ab192368cc249d45511)
(br 88
(k 2 2 0x464e5)
(br 86
(k 4 6 0x572d4730d12949b2751687)
(br 132
(k 6 17 0x24a87284cb0f265b3491254933fd1d157a7c6d1910e7faae9b10546a3a4aa7498a4a55922659267fa3b1111665a94b5)
(br 85
(k 5 13 0x9b902b524474c7c9539519314a93451104691291942d53466219e3a7f9528b)
(k 7 19 0x20a314b58ea2c18b378ea446296a9c8eeff1aa2356b211225aa4c5ac7c9526e989317f936a923a4951f6292b1b2625496b191ca549fe499964aa749ba3e39b348f879988b532dfe729d23fce943c54a79fe4aa3ad10f21b439c8c8932d1a4de4a1e5227f91f474e9909261fe8724d1d32e2a4a8873344592249a35522e290a3a4892a8d3a6368cc44729368c9a22a4d14386894c772d4e6a5))))))
(k 5 11 0x11d464ad45511294ae99b092c48c99a6883da2a5094b33828a32b4b1729d284a2ccb))
(k 5 14 0x6899a5095a748cd44cad46c3c45d1199936729aa6693a8a942232559cac526ccd2761256a8ccb))
(br 89
(k 7 17 0x19a62909245564c9628c8615a93a111669ab578a9ca23e4ea3652a2a5a9cb573f95a2c5114149ea2282b24994644d94247922d115b2543e92a47927114159a9d12a8e932ad12a49e624ca331519a9f19a4dd19285364e95ab513f4662a50a0aa923a4f9328c95258ba442491454d26aa0a58b952f0f)
(br 88
(k 7 16 0x1524aa368c9d25aa7c668464cd4793a4fbd5467499619a9f3261eff056a5c9f26d9a8985a9268ca3a4da5c9f285137a8977489f65aac25d0f4f84a9aa9727c991fe6ac64e932ca144d563fd1746d13888cd275113a49f519eb090a34452ee5)
(br 90
(k 7 16 0x233153450945ca941456952282c92f9368cd0ce9394689d272a74a544c4194a84919295092ace5649d2a312a72a0a9ba324e9a2749922bf234562644c93c649b13664a94d58483795256a6ca51ca2b59a529a3551a28a9aae955c3c8f8978ea322ac978a93a529333154219723a5e12285aa728ff117371a2972649546c4ba33153a49d12146eae55c242464eb452e8aa94d53961e9f)
(br 86
(k 7 18 0x27ca15188b2629491624f31484ab47c958a88f4851f8894a4e942a364996ff09b484992752e6287911a54a44a091654a6c951369d3251365897222274ff2348b43b153e09f98c554a50c3c43d3e12f0f3fd254759689946d123a5290e5193a7a87344dfee9)
(br 85
(br 100
(k 6 14 0x424893549d2650513313334a519a90a1225ca947d2a28ccd4ea321fd368999612e54a55214651332ccd878cd528cd3960a19a549cb414148aff)
(k 7 18 0x10923ccd4ad252852347c9547454a6445a0b1919a9d08798a3a8ca1265c5484a0a7487f6590ed528cf5152509964e9a24793e89a0a7494a24f31415153349b464a1295132324d99689a3c4ea32749a23fa7c22a6944e826691e1fd3e7494252aa61e23c9f2a50509f23d2799c7c952621bc4499464cd20a4b63e4a9267a93252a331528546ff))
(k 6 15 0x26ecb394d1196d54c49b996cd19aa128cf50509268c93266a0a8727d468999627e1e32d0f39513749a2ff))))))))))))))))))))
(br 123
(br 89
(br 132
(br 87
(k 6 20 0x75244a14851f274932949929cf543450a1a52c74264c191c05112464c9ce669c29f13e809ea70a8c5a93a53a027a99ab916a5c9ce7a94a4f9468fc6443942738cd4f9225a9824b9730f)
(br 135
(br 76
(k 6 16 0x8739d1f4849326c6491e529569540473c349d2c4c31924aa1a589ce9f192a113e60ad4445233247ec9962479425596a97)
(k 7 16 0x19aab39c68a3e629868ba745598321d056896f27519629869f1ce4789aa532421c9d39d0a649a2c114a64c047394a58a02b92b68e9ce4e9623349d38a0252a1a6097264a8427d173c9ce509925c9823261a324c35894f06f2b30d26950d1bf5112c6fe39d1e50a5c3f92e4d942b5))
(br 92
(k 6 17 0x24519474ab284e734440b044fa8c629a3110c53456ea51ce889465596aa71eab12229314b0114a5095658a027aa54cd)
(br 128
(k 5 10 0x5ba5ce7344739a2a52ac86b04c928c399a24b9829b)
(br 81
(k 5 17 0x2d49511e972dc99464f527460a84b129473c34a73f4d127c9b)
(br 83
(k 5 11 0x4fd6327c7eb4495a4a4fb3473a0b1119a4fbd473c3491926829428693a8baac4ab24b5)
(br 82
(k 5 10 0x8f2649b2c4e71567a9867396268c94629627a9a2b72d4c9)
(br 122
(k 4 9 0x25497414c530d1719aa12d4c9)
(br 90
(k 4 9 0x4ac495178e9928c94286b04cd)
(k 7 23 0x39c10e4ac639f9c27f23d21304994652ec518ad12c69b09762c5c12d6e49a223053d245ce6892b39d2e25ce74c9368ba744e98a70a7c3449b264b77ea8448c7125d2b2224ba7d1945d8aab24a5b89f6198a559368b9830d0e2559f223f3d2652a8e98273b2447c974a825e3a49c449b4353a8b9924ac9f2ac9543542cd18223d2e509ce534cd4f992494b73462225d17274a12ddc2b1))))))))))
(br 87
(br 135
(k 6 15 0x9b404ad0874795a529e4a127ca92d43e96a728979e49f434b566c7450a3a4fa32689cac3304971ce4f9425a9ca60a9e4ba64b9)
(br 84
(k 5 9 0x1191e3112948cb9c48d2e509cf051431f1fa529e2f9394b9)
(br 79
(k 5 15 0x8692e7891f434f1274b58da22992943c55a52a0a5ab445a93a7ab345a94ae516aa339cb9)
(br 115
(k 7 19 0x15a78c4424e4e23d01484f15e861a0278af52a4ba3b0d1453c52b192468c9f28ea6c26a1726e1a8e8b5bf52126cf14b95a9d0ad86a32a112f8689d889458ca9c5e8e62f4991ce4ea30d18c986a52e461ad49297305)
(br 77
(k 4 10 0x12321a4099a70a848fad491c14aba5efd3d497)
(br 140
(k 6 14 0x394bd3c4a52d48e94272c345aa36509a2c33d44b9eacd1274ad2e489262054e40636869ea529466897afd)
(k 7 15 0x1234749d384c31863952f1119a61891334c3969ca60c341f4c3334a73461a52af44c94e619ca60ad48e8d1928758d8af9e4973353a246225096a47ce15191d236c33361a2f5cb051234b899415422855a519ca48cad3458223cad28de23357b0115a28501394b561bd472882a02bd394c12d5467a99ab9)))))))
(br 83
(br 134
(k 7 22 0x2665f5f39d1d25d0504ca546191ebf1b2be4b8858dc5cf91228e92e8d8978ba744ca8443a8c5197a68ac44ad1e73aac5eadc1f59266956f520a5bb94fd0c928cbd3465e55c6455a3673a7c5193e559f2739cab5)
(br 90
(k 3 5 0x21636739c305)
(br 79
(k 5 11 0x8f294fd192e7246ab2470518678adc6696e64bd4e5093af816192532de471b0ceb9)
(br 114
(k 5 11 0x16f1112b051224bc6455a746193a5baa4a33d45ec0446cab82ae4a1)
(br 122
(k 5 14 0x11d46c23282c6ca16493a619570119afd12ea3146b92024ca3254942b70fa4a9425194a5ba36b1)
(br 124
(k 5 10 0x11b14f284c939d8668c1453e0a50962739a264a9491b84ab)
(br 126
(k 6 14 0x48c1ed9b1d2c450a231b11d2450150a224bc64b7123265869d2f450cb748d0561b9c8e9c2a30a1416322f52949d2523c938e9624c8a18d93a70a948e92a739265892324c972559aab)
(br 88
(k 4 8 0x3c5232ac97344519a2bd2dce7)
(br 115
(k 4 9 0x18651992bd28495c15112aca9)
(br 85
(k 5 13 0xb74152745d1148d2124c9511e88c6423d1938622cd324a1)
(k 7 18 0x2552512b1b474bd3444764a12388b24bd4a99a4b9a3051927892e47637012224bd058dc645e92e3c4d18893d3c4264e13cc9466a3b1b8288892e8f8cc5c494a9789a24b84793254bc636222f125c93c6e2e9d132a11e28089d464a98dae4384b9809326885caf51b3460aa32324e97292866c6d1d274c3344a2ae602a523a0bf232471d484918ce3c9431b28c99143193860a30cd188952b7)))))))))))
(br 134
(br 90
(k 6 15 0x25cbd3d49b1ce4bc5c78a74a13044dc3c4daacd1334ad2e27294629a9b2761e559ce4ba7c4b97b19)
(br 85
(k 6 15 0x125264fd274959329f284c112525cc966c3ca9c0492a3a509f305122b71228b99af524ae512a7ac649b)
(br 135
(k 6 14 0x46cc32649b09b3cbf4669ce619e24c9369d1ce4da7c68992a11a227e3a4d97a78ab425586809367e93ac10fd3c519669363253e73986b11627e93656a0282b94959ca97)
(br 79
(k 4 8 0x3447e96e7a9e4e53149723ae7)
(br 114
(k 5 12 0x972c52d4144b946c1464fd26c9d1627ea8461c04ad)
(br 122
(k 5 12 0x950972dd3212e82a649ac5334a492aad1325195ab126c4892a9d3f4a1)
(br 126
(k 4 9 0x5092ec32529b09b96a7461ac4bd304cd)
(br 128
(k 5 11 0x9925cf92b49b17a68adc1fd862159a4d8c34457a9d2843f9ce9ab248ea8cc1)
(br 88
(k 5 12 0x4d4739c461add1926c5b88f4b92a8ea365ea3317284c111e509ce56b244d96e60992a3)
(k 7 20 0x2dcf12f91e499f2912544b4894ad8a971e31b0c3488c34a8186b748b152f1712f190868fa6c24e619f268c7d224da74979a2a112ec1061b9c8f24d324b8bd60a3226542c909797d1d3e5224d9828c942304c54e84b97c9b6889b82a8c1468725d1b27462c75224d94260992ad08f4aa3a689194b98a828d15097a4d891474c5345252b4a146d3acd))))))))))
(br 122
(k 7 21 0x13e8fc94951328ca94a913290a322693a3cb144fa3e529268e9e25492327d2a8cb2425c8f9358aa32844b9ca4c8c3475192824793e91a3a509872f64c0430e32254a550bf44793e4b952508817ea0264b347e98a64aac22e55b2602ad16e6299a33602b912e4f9425c9e272897629253c49d284b93159a5595a9b1464ca324e9425298a4f99a264a392956b5236519cab1)
(br 135
(br 80
(k 6 25 0x1010cd3f90e5491294a4649a3a7392efd264345fb191237ea6c9d119254992a49d4050af11924c93aad12e7398664ac4ab25eb5394b91fa4b95a689365593ac120a589565c98317)
(br 79
(k 7 19 0x12acd18a61a4282a02c925c6291e66a023cc6c6292a809e29939c2f72339cf29b1863351d9a92e73a743d9ce649a2a515961a0a4a8c9254f24b9364cb944c992ab19a528cd2751b92932789ca64ab426d5b1d4ab25c9d6699272ac44ca5e68a364ea32559ce52ad4b9)
(br 92
(k 5 11 0x4d1e4c539d052a4ab404b112a53d528098a7290e58c6c2ae22809a2c1)
(br 90
(k 3 6 0x1dd1b304d1334ad)
(br 114
(k 6 13 0x14f2a47f25cafaa64ba55192f44991e55c741ccc591a6c30d2e559328da749297a55ac46493255962a514aad)
(br 88
(k 5 11 0xfd0991ed1b24e5e2364bb349b8894a23b1926ca92acc92b5e28f39cc3)
(br 96
(k 5 8 0x1fc97464c91571d20291a6c4963a8b992ad186809fa9d)
(br 86
(k 5 12 0x93324c52751d264f126c2a65e78a3b1722e64a9443a2e4c93a78aacbd)
(br 85
(k 4 9 0x1fa7892a739849920a4ca231712566c04c9)
(br 126
(k 6 15 0x26493255052141ecc552880a2262b348f4a9a28e9e447a5c4a9a28ec6c23d2e8daa4929a25e92a61a37191ce5e9320f67391a6c214c33c92e8d8d130d369d)
(k 7 14 0x334f11e2628cda7a5447a5cbd1534c58a4a92e992628e92e2f5e3192224c84c9ce469b2462a6364b4c52a4d125cbd4751e3c4974c93f4ae33170e7187353149b91e97888791228f8d93248d369d2322658619a98c8d362f51b39d3b012b67386697a8092264a3e364c8994d854c6d052653a62986a5)))))))))))
(br 90
(k 4 8 0x1565c98a549a26688e9a250a149f3363705)
(br 85
(k 6 13 0x494919cf172a49d2469f22e54adcb92224c8452662e4f9925094b0524a78a0a64be423c9d2b49b929424448f5e9927c87f2e4c960c0447861264a926c9d27cf92c4ad92bf44d9624f95a29932e5)
(br 114
(k 6 16 0x88c8c61a22809f4992c4ad0fe9b2749f28ca0932a10919268725d2127c9961a3a51962c92f4b910a5b9fa5e8978c9198e86190b1b5c9424062305)
(br 92
(k 6 17 0x871e44d94a5ea3e549a23c48726cd13c9ceb723e5292a6295268936a30c33ca7c8f93ea1033af4d182885254a962c447385126d115e891c1519619c250953013043f98acd19ab1)
(br 102
(br 130
(k 6 11 0x244e14443c99270a948f97a9b12f170f18894a8da7468a3e8e92e6493662a7c344c346493295fa80a2e4ea84256fd4b942a9)
(k 7 17 0xad26d1d30cb10f64b51e78a4e8c8e1569628eb243f91e58a3a8ca5c9c91e5e92e9d12e569624da7c8c9366193ed128223de24451d4b88bb26363c53a4452f4d941509870113e8ca3a27e47a03194749b4b97afd23623cb10a28c96261a5e2215a97284d1808a14e94aa911927e22c5))
(br 126
(k 7 17 0xe738491a0a499c29725e3a922939c29911e09e9123c934452f1925e9b12591932414bd88a364bd3668a744b9ce70a7c8c91d2549d8d9c246d6ea11321fd196197a4f9a30110e7097a689364f98a3860aa3051c64993e5057394270a9412f319ca368ca0a808977090552aa44bc992549f406224b9015089f519c25297aad2324a9522548f4452e46d424f94a5e9c2b1)
(br 128
(k 6 14 0x3249b3c44f93650a74e714130e3a648a37093688af4325c2789365b93e4e942ad2361e4c98e946738c38c8c34d897c7461b9e2e132c33853a27cf95689b2b542a520aa917aa2952d1)
(br 88
(k 3 6 0x1225e9526199311)
(br 130
(k 7 16 0x132e12f49ba3e5eb144cc940fe3cb0d2a8ec6c2652b4b97ab722e478e14ac649fa3e9b12539e727086297a90ade3a4452e222798d91f4da74928e12749b3c99278a9409f1b6492b3852e528c98c93673a7c4749d428a55ba845092e789368891f3c4972849d26e9e324a170aa4649428b8732748b9e2911e2a53e49b39ca18ea8c4f9ced1)
(k 7 22 0x9ca3a4a83fa46265c33d4b496c9c8926af923c9ec851d648e1474a93e4c34b935484f9476361c244a3e8eb249d3e4c15188f4748eb9cb725e321949525ca34d89b1d5a20c342cdd2328c39a5ce726d3e464c31468e932c93457a39c973c5252645e92a4b9829b1c25bc5c78a749f3455b11))))))))))))))))
(br 91
(br 85
(br 84
(k 6 15 0x1727294b050c278c449f91f031cab5222829e2f916ae724afd1ce5ea8c5c9ea73a5678c7c30a2e7896a5e9cf1922e7c90a8fa645a9e2e1)
(br 126
(k 7 19 0x304cb2bc48e568088f314918e93a4d9ce4749d39cf550c24e525a609cb0d08f849ca86996a720253ab4e127e5791e869cabd132849964ea1a5e94e7095b1118a4b9322948525c994e97a72a2270c1440a025ea8c4892e5794688a1a8297a538a732d36424c52f4f5444a7918a326cf5414a74b64b19)
(br 136
(k 7 20 0x184b942448a06909cf1d26484933174349d23e40a8cf11465caf44cd1e51a06e527272c1492932739ca609465ca12af246819465ca2e869ce8295b0124a8493a4ca028197282b846095a829e2385329717284932729c245d013869e819ce3851e4da9c9288fb152545cf13094f19)
(br 134
(k 6 17 0x21ca1264b513b25cde849329b20a9d252ad1228cb9c449caa30e744a06a71aa44abc959aa16b53274a34165a73be48ba12818ad6ac04989ea8192e53a3280bc48c95aa6af4c1)
(br 81
(k 6 13 0x495034663e50c74e51aa4097b0129e3796a8fa02509cb05084914af6abd43f95e5096ae12428496a504e56298273be4f1)
(br 139
(k 7 21 0x4fc2468289213233052147c1429123525484cb1229094341449831d25c9908d4292290a3e4bc6482982849969d10696a4672a0a2145b659058f92e7a93247cf58c93aa514a60ad416d1e4e8b932ce52568ea4682c25aaa72b49c92e72996225724c98281a324e509508609328f5295b011211b448902a58295a20aa548d0330519484ad8096abd11f23f414849d9c96af1)
(br 115
(k 6 16 0x11f4244254a48a431d25d192d49b1369d29c4da3e48a428caf4ad12e4d942569033fc044e5258e9258ca425c93a4c96a4d9f2af14ef1)
(br 94
(k 6 17 0xe5484c12b32928a5ab84c535492a569694e9491e468b94895e2be46909254ae3e729258c9e3050c14863a595218c9e2529ca11e90a260b01)
(br 120
(k 5 10 0x2b4b923d052670125ca146493a9c2bd1f244a12b63a9d)
(br 128
(k 6 16 0x11d59c8e91a72cccaea4682a427292ed530465c64354a591a6c9990948d2539491485aa60a748ebe42834f95923484e53e5aa4da9c8ca42539ea659f3032b4e1)
(k 7 17 0x9196a708b53d54b2b125529c248a431d1f2968e270a5c2d491484978ea6c8ec648e9ea70a84509967aa7423daa70a9c8e9f24c94e708f55a9ca5bc33ca633031095098a2457b10ec532c994e887244994b8a12654e8c9213d56a7289129d7247cb924a4c92e4e9ea8cb154a09b21ccef9224f52948f48d092e51925ca170c148ca4a6a94a509339592b47c973d45096ad5464b93860aaf)))))))))))
(br 94
(br 134
(k 5 13 0x538fa8ba568d4b416a6f8e9a2f1314fd264d539d05)
(br 126
(k 6 14 0x11d2031b14b193548e9aa52a748cc449291ea910ea710173ab4a31010bc618e94a4c9824e9aa5395a88a6ce1)
(br 77
(k 7 21 0x47ce58e939489326895e4698e73c145c9324e9aa57c44a320a4ea9439e0a8893272a9c39d43828b98891d5fd5ef1080947738ea9a529cb03384c10e5929a270ad48091e4151f394fa5394d51a227894a474afa29c26091d4156a6898f19)
(br 140
(k 5 12 0xa50f68e8df450c5305468d39c88bc4529468ba9c5194e82a2301384449c25798272ad4919cea9)
(k 7 15 0x47caf31ce523a539a3011226091a4e94653a42e728a29ca939d1f46d122e4e529e3a3455e5191d47c9d2650129c94a464c9224ea2e579e54b0518242932469525692268a4223e8b9524c9a33f82c0c23e0a11f338e91f486365493223a91c062e2e53a1ee2247d464754ef127ae11465495e789ca709aab5)))))
(br 126
(br 86
(k 5 12 0x9728448a649f3d4a52368693a58a227ab1c3165ad122272aa4a7133344f52a49d2952e92b2ce1)
(br 84
(k 6 14 0x619ca7094265c6c6591270a7b111968dc04404e561996a72c48290a57b4491bd468986729968894232ce753a0282c646a9a2a3)
(br 83
(k 6 16 0xd51aae74649b2747c91a8d9624c93e6a9a2a12330d1624ec440fdce7c9eaa332ce514268850b0d3e4d9ce6a8854ea2251c14809eae1)
(br 130
(k 7 18 0x314a4a448d31d234f44ad2384a3b1946ce5125849ca9913d4b932689aa919ce9b24a6591e919224c92e4d9ca9d18e48d424c92e8d9ca246a18c93a9f24631c9f4e9aa68abc8495e8cc448ea22579ce729aa8da8c25b2b30e3a8d8af46e46488c7285324f52e7292b48c9146e3248ce74d8e54e8910feb792e7d284af0649d4f89f46caf39546a524a61a22e1)
(br 112
(k 4 4 0x30c8498f231825296297)
(br 104
(k 5 10 0x1f2a14048d9429914260a024ca6ccb0c317c8f46ccb42936b125a80a8caf)
(br 88
(k 6 16 0x4ad27264f927d5b3548d9326aa3c8c9329b24a9d1364fa8ce54448c936c12326a986889ca60c3444632cb)
(br 101
(k 5 8 0x11b424c52749b404809ca94927424e5889f29723a80a224da1319)
(br 87
(k 7 14 0x49491434919aa9398f1b2464cbd49494917e8292a1a46d0d63c64464a13e9327ca6c8d98e9d132869f28d93a6aa7c46a1a6393a6a86accd0d4d92b3553f0908f244be4f93b17d3284c44449368493e7a94aa321a84919474993551b43602c3)
(br 134
(k 6 12 0x27d2d464c7424f5109739ea72a7473b5495a02629ce8c9324f9ea72a843567280a127c93ea3256c1)
(br 122
(k 6 12 0xc718e8d23a84922728c735506a118a61a5c4898b1b23692a6484a5a4ca8c4949125c999198e9b10946c99316469d)
(br 81
(k 5 10 0x8c9f28331c8ca249b2742649d3e5129f1aa469ca4098e8d932405194d9f2a1)
(br 136
(k 5 9 0xc3091cc58a60a6c988c380a7497c6418644a0d8a4ea7d09)
(br 80
(k 7 14 0x30cb1cec959298e92b9391d4691e4ad2d39c8f48c24e51ce63a031b212619ca9925259e4e469094788f39d2e234a52128f48a37192328e9f24c9aa9b21272ab60de9dc750931ce580a74464d520ec69f)
(k 7 13 0x7d31d2511e23d0692c246298e4691d4264b193e448d1b1b30c80b944acc331dce7292384a6460a1272923404e74bc73a3c91c245c58a918c9327ca6c24a4c64689314c331e128d9094d9ca9d0c523e1272a367c93261839d8e489864b9caa58c842a94f9265369f)))))))))))))))
(br 83
(br 112
(k 3 4 0x202f549cb1)
(br 132
(k 6 16 0x4151110648a7c82a9a90a2e88c749b2c4b1a3a4ca0250962c3256d140ccb434958a1355034fa1a51ad46598651a0250a1a5cbd4659a2474cb3d4e7489465aa1b19)
(br 136
(k 6 16 0x13731485237398665b546a996549365ca746aa7ca30e76a95265c05033444f9a28c9ce27c3e9e2895ca070520a7c9aae5)
(br 115
(k 5 11 0x4ed1911b26cd1619725a94b051366193a5ac34b1142519527ca0b03)
(br 90
(k 4 7 0xcb3548e9a281841c761a9b2067895a8bbd4a9)
(br 129
(k 4 7 0x1054649b25ea52a44e952ad0f956a0ad1)
(br 130
(k 7 19 0x9c9f31d06f61c8c6594fa2c6ce50be234f5449cab926448c645ca6c2e51af10a7cce3691a4a48ca19093265850a4248a02729968b9214949145ccb396f6c38e88f28491435ea06737ccd36224f5284e55ca744ea367c82772250ccd1b2370d465869f142449f2a3172519f2d124a789ea8c94248d2b6888f6593632d3a46cf12843fb453ea51124c996918cb90a367892346d3e8c9ca395f2519a2a9)
(k 6 12 0x2327c88c936f53e58668947010b17a9313e52128596688892463251c346894654ae42349b80b5486946e5))))))))
(br 86
(br 112
(k 2 3 0x1113e4f5)
(br 136
(k 7 20 0x24a9b12573a1ac511d30b2d210fad53943e89b1f51e9746c4d9ca99122479cb0325f170cb3e98e4ca2e72a74729aa9f1ced12a4919ca4352e7c9233c4cb8e8f18d9a273868c8cf94d8c71cc9b3e4e54fabc97925918af4749d639a28b95265c0439daa4d99668a06b9)
(k 7 17 0x46ca53951722e5793252942c71254fb54d112ea912e7a9172c52527d0126c992bd1f63917689293c5314065b0d24a8d9312658e6897220c8524497344b92c5014d8d125d4a2e5524e93f0323a4b61a8198af918e1f2af2c49b2761a46cb1091989ab0d81952e71038e903285ea3e4992751b394f557952b5)))
(br 84
(br 78
(k 6 12 0x2564fa22709e3051253c4990b2c331e0b011aa919eae52c4809ca6ac0c6193263a0678962f91864c93e819aae7)
(br 115
(k 5 12 0x5a94a8da327893f052628c96b033e47c9e2c7404b1)
(br 124
(k 4 7 0x12340cf12d446cf12d69f05384c7)
(br 90
(k 4 7 0x27ce5464e128cd113f03)
(br 104
(k 5 14 0x8745ca347d1b4650325a90a3647a464b89dc048f486228f932509468ca068d)
(k 7 20 0x12b32c8f4944198e95c8d2147c65a525291e70a5d1b26461c64f11394cd2591a42296364ba324ca7c509328cb946aa8c468894f52e4163223e36519e2639c31118e6588d244c7384479c28918f23484658b29782890a34c73863631c8f4c881244c727f05396324c51b264c73853e17782b2cc73855e30cc72e54231ce18888351c0465ac4828f1285052c5962e5ab03))))))
(br 90
(br 120
(k 5 8 0x434a54648928450a371701e33942cb14268a1a4e946819629f)
(br 112
(k 6 13 0xa12bc4b5218294257a6c9d1054952346d1962cacb7a36519324cd1b464af6193a4ba1258a7c4ac9947ca32574346d8af51194258a2428ca868d933054fc0ca5)
(br 129
(k 6 13 0x11b274b1729eb1d27c94a366293f32c60c963a4fc646a9428d99626ca1354992751b4f9ca52c144d94a72a8258be484a1a6098a28cb14fb9cd1)
(br 122
(k 6 11 0x13a48c9b4b94257c142bd2e52a364c84660a8d9f58a50cac84a1a5092e8d93a27ea1c150913661c751b629629f23a50a8c8e932509624d93ae5)
(br 130
(k 7 16 0x23a973544850932d6b3e4e74b9cac308d184f9484e72863a9b1862427132c993e52e9d1252349961a124b9ca30e1a8da324ea7c45d1f48d1995b443a8c3344d53f838a849d4f94546e321849739d3632ce735612af06aa6d1b2be3a72a2e4ea8c2bcf946d962bce746da21a22f4f93a1f546a5)
(k 7 14 0x8ca4a6a8e77c98a5089718a9d3e4929964ca96561aa854f8629f258c74a151c243151d39ca126586475364e9a242442a6cd13151b2649d28d3e27ca34b5f23152146ca1345830d13e46a36909324da5a8c9ca6094648c3acac9f11d95c9e12af))))))
(br 112
(br 128
(k 5 11 0xb92464f95e4ca843d94b1913a57a6d0344448c31a1d1d31d1726c992464c972f54eb0d09)
(br 129
(k 5 9 0x85295092751121252a365ca228b91742632c518ac1)
(br 122
(k 5 14 0x63a849923e78a369297248a429f25caf22ea50c34291748a424b95f191399fa3e57a6c8d936a3)
(k 7 19 0xa12e52125c9927d1f31ca30c795a2248939424794453a22e8e972a1a3f052c7092654223a4c9f2a1a849d4c52e415118d9822e5098c9394249691e9092e50c74c113f23d1182a124163e90c65362248bcf4c74b44867e84a231946cc12648dbe5462848923d25484b928d114249d25d1b2644acfe4e9464ba36f94fb14848a12651f28c84a449b2749724a5190e8fa3650973190f67c93e84b1d1782a94b1))))
(br 120
(br 88
(k 4 11 0x11a8e942f51969d28c9f2e4af444e7)
(br 87
(k 5 9 0x1ea4f92e892364d972cb13e7c9425ca34928b3a0602a51425ca8cd1)
(k 7 17 0x26a351927ca09328cb2cc71425cc0c18ea1468b92248d08e97244e746c9923e4d9427aa06cb4e85098e99a36c34fc14285021b501829f28c8929367ac749118681a02612644b50281c648ec5d8ea513a81c44829427c8a18e9328c93688a8c8097251a067c90127ca140d4ad111a2b2b8c7501414f545d1b2649f11e819368fa36cb28d3a285a30d)))
(br 122
(br 87
(k 6 20 0x14a7524521122974649b31c5252b224c74948f484b98d8919ce3a4ad2e236a12e632494994d9cb011130d23a8d9322960a86a7c44a8cb11aa17290b54c72865680a1b09)
(br 88
(k 4 6 0x3549930c27e5b0d40ccb)
(br 134
(k 5 10 0x1068da84cb2644751b31e0a9d26d034244ca129f)
(br 129
(k 5 10 0x909968db149d284c72e4509724d8fa4ca94628c746d4a4d93e31d4319)
(br 114
(k 3 6 0x2324e946a52649b)
(br 81
(k 5 12 0x125264a546d1f242439329726d092928f9724da7280a132d1428d98b1914a9d20a4ba129f)
(br 79
(k 7 15 0x1014ac892852511a5090a488d52448f95c1482c7c2bb2ba09869192250a4223491486031d095c251d486469746c95a364da024244d406469925e1ce464150950a4210e3e1cd2b4ba371911a0e62985f23829058f9018e88f8d98e9d)
(br 78
(k 6 15 0x27e84c141edaa62a4e92c8c2991e63a451f24a63a031d32c25684cf5218291a93996479018ea5c989971b08f46d2547c9182a6497a3e8e92e65a6c4798a4d91aa5)
(k 7 17 0x9098646a370511d21d091094b8fa5ccae0a10a62a34974a527496464252227695c163e23c61a4e91a1484a451f2e6324153248d192451f8d9092458ea50de97a3e4063a4c8c9cfd2e65a6c9c923959129491a4792263a364c93630d1d8c84691742b54c325c96a3c9b24463c648ba3261c6c99808c730e12a1)))))))))
(br 128
(br 129
(k 4 10 0x1729f92e90a1ad523aa53e4999ca88c64d1)
(br 87
(k 7 19 0x9191e86a84c1474509828ea5c24697a568ea1aa16ac6c23ad5509829b46450b1c475aa6590d9c92139c8d23d0d18644a427cc752e5bd398d882d149b32d8e9d08eb54c746d424ea329f0c331d8241497395232451d0e648a6cc74e93f1113673a3a39582639054e996b9112828d57c93ea3102479aa73847dbe3a4752e4c9ca3054546e320c22fa253e51a944363a6a8d531d364ca325c99651c24d1)
(br 132
(k 5 9 0x24686996d531c4652539cd547942a51aa355ce8692e4ca3250a7cd1)
(br 134
(k 5 14 0x4bd8663c7437a6ce546c9945ca308da5ec331ca34e9caa1236739cad5344c1)
(br 104
(k 5 9 0xb9464a33e4a09869293f918a33e4cb8d93673a32a5)
(br 82
(k 7 16 0x30c8291a7ca4a286463e4cb488cb30cd54bc74619969291e6a9831b20a73a645c8c3304a18ec6431cc13093247a6c10a8d828cb4acc728461c663a465234b9ab1723a8d9238b9369d0c33563a8d92e4763230df29f0c244936a3)
(k 7 15 0x6f3049927263844c157230cb95b4858e99630d2e1aa65c16364c8829bd3660a74469124898e72a360c32260ab92451b25d3a4ca329f12e7c99624646e9ec32e60a63a324c9ca53c9712f8ea3d36304cb20b1d25c9930e2e23ad5264c7394b946d3ea11121ab1d2e542609328c8b9304994e9192662e2e53ea3)))))))
(br 88
(k 6 15 0x1193546ac44509730322250b9c51a060a198cb51f4751b40ccb6a9ca579830d25a609ca5299681be4d1)
(br 129
(k 7 18 0x9127ad522e68a1250c64267714f9962452145d1b2d67ca12a11229093e4ba369d23ecb8ec1462a224fa3682b94236509973d47cd125e0a5bc92996b19a30946e3212e22c753610932c8931ca146e3a68c14998b91d32d3a3e51b23c9126cc7274a14f91b27d05729aaa51228493a4263247d258298268c3413e8346dca47527245214649d284c1738c519631e3272a2e4ea960a30505889a2b9)
(br 87
(k 7 19 0xd51864e9cb2d464c11ce7292e8d98665a324f87d5cc4491a1a3a939488f9908659aabda763a7393d0d595c344ec75214b83aa849931d1f8d9728c92324521266974649939d36354b92651f31ce74662224a7943439c7c9148491c74e725d1b1aa73a6d190f2739cb114fc148c8e58888982a8c1e64a8c946a50d54e942354c7466563550d25c9930d192853e6092552882a328894252c754709196d1)
(br 130
(br 134
(k 5 10 0x4e9aa639428cce4c0a7ce734448a322453a47d3624ac52852146ce74653e13a73a45471d)
(br 82
(br 81
(k 4 6 0x47c8fb1cd109d8fa369f13e8dc64e5)
(br 79
(k 5 13 0x23b670854b51d225064d98e489ca8dd3448cfe489ca8f92e25cb98c9362f24a728595c92e9d)
(k 7 15 0x1399fc8c91c249591e72a4420e571f0894a4f940922729431d10643a1265a5a30d42689233965697256949f2929a247a4648a3b1b1224ba2e8f9ca99091a287912284a34b9394a18e82f8333f4ba371910e46932479f29ca3a849a29b13b47912469a284922245094c92b47cb946e3250d2e4db9c489368e92e729729d)))
(br 81
(k 5 11 0x27ca11253952199a2e4ba3647e3223e84a36c539ce54fc744f8f28892526daa8d9a2b9)
(br 136
(k 4 8 0x13923e7392e9f46426ee2d132ce5)
(br 114
(k 4 6 0x8331cf948a844652b4a4a2b9)
(br 79
(k 7 15 0xd50e6535392e67a92c8ce72572110a25a714891e9098e0e6b995c7c9ca1273a4a90892a257250c7439e7a9717273a3b1b18642a4a8f8b9285218e9ce9b23a8d94346d1b1909ed9e46738b92163e494b98e86f48e428d92e9d)
(k 7 16 0x25665c24246728498f1d2471b11b190c61f4c72461246a644764692a3e07d8ea4a90b1632739a29b11d919a250ae448c8d45ccb2e65617284cf5227385ccae4232e3e27291484b98e92b4b84e69e7f23c9139d1f32e36123094c923494cb39d1f25d369d)))))))
(br 132
(k 7 16 0xf94748ea6c993544fe4686ac6738b5b150d45ca18e875285634d92d5c99663a746aa3a4c9812449d23d0d3e499739232650d2252e8c9429f1237392e6589762a2f11086b9d19284f98e88cc7d3ea325a8ca2e86b444888d2863a4c92e4759629b1d8c8d539ca14d91d48d192662e245460b45c51d26daa48b9d192846aa5cf94f9a2a5)
(k 7 18 0x272355221aac331c9d96a3239d1d39494c6497265364b5194f9830d1ce0619ab39475ce4bb14c132c59d0d25d8b194d88eb9d1711e9746ce532d3a4f47923ae712d61a5d1b0c32690663a4a8fa37194fc44738c318739888a18b8c38d9118cb446aa5a60a32302c52649d8888ea462e4b5a20b53ea32944953e4d8e78d99663a2e518e76a9a2b9)))))))))))))))))
(br 87
(br 132
(br 122
(k 6 21 0xd51fa4894a5392e8c9572331c4b9965591e82922909265893286a326392931d055294e5acac1c5125c9265298e8c946559628696a9f14686a4b1f2462af2328cc7809265aa6c4649d29e5648946a1)
(br 92
(k 6 12 0x48c95942639a2c123a68c449393e63a8c919a260c3c23a55c8ccb6a9a30110f345826399a9311250a9c559ceb1)
(br 83
(k 6 13 0x1969d284a3294e1354386324e9aa7ca1b2b06ac8cff3459a6399651a1b010d54963a70ad4739a28ea6d11)
(br 81
(k 5 12 0x274d5182489266a962a50e7051fae127cd12670124ab5)
(br 79
(k 5 14 0x4cb34669c244a74a14442849d3fce71c4d5abc3ca51ce87c345092eab12eb50a163ac4d1)
(br 90
(k 6 13 0x2249b2845855b4b96249ca1609326acac919ce6a92f0f19626656879aaa51aa73942264c3284a52acd54bc144bbe460942529fee1)
(br 104
(k 6 12 0x25a1ba548fa751939cff30494ab6588b124d1947d05669832b40431a4a60a944b9824ea1a589fef9)
(br 128
(k 7 16 0x6aa4a49a1a63b34e721e448fd91922436424992a8e8fd739c263a744b99a868cd65a843099a73aac9dade66a46489fe48c918e92d43d2324ce74b9c23f4ff4c87391a4a9224ba3ce18c8c739cc32ad3a23a4793255bf542a511d4849311e61a347ea84e6354ff0fa4892a4ca3d2e464933fcc74d99686a1ec1)
(br 88
(k 5 14 0x4b52531c55a549b12a4d9c319274c321aa11831132c92a9495be4869fee7)
(k 7 16 0x9d284c135455a0a245324b8fd474e14f542384c18c8479428f9264cb34f93853a2350563cac4a84ba46489c282bf54248c93414a1384fd4e9aa60c3c225966092e50860c9492c649d95866cf492a568f9c3192748cb061e2adaaa511223249cad1d4b9212251f254c14c91d355364b53a7cc346a92e86a3246499659827f8892850d354c78eb0c144ff47a4686899a3cc1294d54363ae7))))))))))
(br 85
(br 135
(k 7 20 0x80a46cd0a592c7447a5c8f9c29d25665bf466a8480b0450ac466c347e97ae51826588f4c93a274e550a2258952ff19a8ea0a589c2b9051479720c2ff2e656e71327f9ce5293a7097a60ad45096286a025a9726597af117a60a027e93a30542869ca5c9fe19a589fecb2f56a789ce9b19a4748b52a1a549e25a9cb191728ca1a9f)
(br 134
(k 5 11 0x16b2d26501354fd3fc5dd11469368c9fa9711ecd29a93af4c1)
(br 79
(k 3 4 0x2ae4bb34f9)
(br 136
(k 6 15 0x4947e9268f9c27fc645e9aa9b11d92a74a31167f9c2b9125264fd449fe6a972c11325c88f2e5521fa709ad3a51923244933f4b960c047e9824ebe466972829364e9f2e719a549627c97af1)
(k 7 20 0xf5254cd464a10eb2523ea3384b910565962ff0f5395fe9191d5352325ca58c93632d3a48d6228546fd12e509465cb54244e11232b48c66a4d213d63a32d2b48c914849326ce18c9054e8a513acd509fe47489519235c87fc65530111d25cb5254a9829fe7e962f90509bca52c4ff8c919809725a9aac11965e8a12e4bd48e0258bc4529aa4659a5c861265821fe5cc65052649d5196a4ade27c962e7)))))
(br 96
(br 77
(k 6 12 0x25ca132d0f24ab12f4b521e65a22689c27e962ff434728b9384ff46923484e14b98e68a1e2360243ca37e94319)
(br 140
(k 7 19 0x3954648a42499118f9ce8da34a109546ac495922909268f8bd8e946ff43c394509f5fa879a2a50893fd2124d1b345395e942474a1345fa72a1f0111ae12e424d2146ca13461a87ad47ea1a4691e918e580a42499ce534e78e8e524c8f48cd14762229b1d4061e5890d5a9c297)
(k 7 20 0x1452f5cf2b1ce48a3b2731ccb1fa9199672c444f63a9cc3c87a92b12469398e659a234439c8cc732ce588a1ead13b3e4c79183ea34c3354931849712ea58e9a227663a3a6892f23889ca8799701111345ce23c4b94265ce61e11d25cd173a1f3356962ff21eb512e5896a25e1e51b849288d31e02729967096a68a1eb90fe689214b97b0d)))
(br 90
(br 135
(k 5 13 0x9525cb123e9935491a8492a94ad3449e9a256bfc44ae4929725eb8519)
(k 7 20 0x3e497484d523a73b0ccd27aa112f191ca73a6c4ca324e9ca9f3447ca8c72af48ea524ea3e4c9467c9e26893e53a94919ceb911211acb4ba3630d1b5092b47632395364e8cd4f9a22254625ccd3454e5ec349ea324d8a54e93e435ce2f5463954e7c9a25cbfc959fe5197ae112e588e54c94632c993c49f2854a70bd4334d127ca1274ff3d4e5869c2ad))
(br 122
(br 77
(k 5 17 0x8d26417224971aaa119719274b11fe4fa3afd28c4bc3486972a712e519527fab4e5384c7)
(br 92
(k 4 11 0x1355b3940de2fa3f05475aa789ca70c8cb1)
(br 88
(k 4 7 0x1871939452bfcf1434cb)
(br 127
(k 5 13 0xcb20a50a2450d86971fa991964ca746a9967eaa44c92e52a7c48a9ca3196ad394e1)
(br 86
(k 4 10 0x10d47ca73c501112cb31ca31fa65a94e1)
(br 84
(k 6 14 0x8d246909268f9c263c14fd18648a424991a32de319016c16027e98e9d27c4793a35586789c263a84669c263922a723ee5)
(br 83
(k 5 11 0xf12446aa3ce112e7898e48a84479431913912d86659e29d0a130e32e528c4bc34509964e98ecd)
(k 7 17 0x354992448da3e8e9b4f120a7e9e295142892468ea5c3348f50c64133234760a202cd8da7448e368e9268f9e2236952748925d9a8ca7c2751f25d328cb847894261b1c468fd4c98e4753565882c752e11a9392292b2e3248c9124d1f3c53a7093ea519649a027e93232d126aa8c1fa8d47ca18cb94a685924495464e5334c327d2f0d))))))))
(br 135
(br 92
(k 4 10 0x4a98e8d93a739a2ad2c4e5026c15233463e89)
(br 112
(k 6 11 0x8f26447ac5190a94492e8ca6c58a744ba7c8d9e248c9780a3254a8440532a52025ebfc3c45127c9326d9aad)
(br 127
(k 6 13 0x8f29a8291d4652f27d0166986890bd9ea326893ea511e1f5328c936264d126d3a4f9426aaa4354fd1a38d958a556d1286986cb08f4b94a72ab44b97ab1)
(br 114
(k 4 8 0x6f99a1b4f1626aa1a4e93e2c50d50c74ad)
(br 88
(k 4 6 0x2649719a68a94cb3550d)
(br 106
(k 6 12 0x79474a948c4792a9712e9d12325c66a4301475059ea8480ab448c974159a9f2468895a92a0ae72f4476670d)
(br 86
(k 5 9 0x4a511404a1294f11265099a529e24d93a5353f1d)
(br 84
(k 5 10 0x284639427e9cf4f2f46897a82a22146324d8378093e414d127d42cd)
(br 101
(k 6 15 0x808759a61a5c1fa82a851d9ea4a476324888f8f9a24ac8f2444052b415fa469224a874d14b932a52b67e9424752b26a0ea424a9cc9b4b899244d152a750d)
(k 7 16 0x3351d12e8f29e56ce724a8f9e2639cf2325d9a9911e4bc64ad92f9192e11ebd8ea6c30d124b9233f63648cfd689369d03c50d25eb2cd4ca7c56d63475fa8da3223d3a3353682a84789236693568a324bc974753625cd126d3a19a4da3e994fc447ea9e6683705e82ace8f92e50c751ea5))))))))))
(br 112
(k 7 19 0x9924a61a244aa5c54a3a5ec044c9522a5124ba6d1911af912a2f4cd809369d1e2548e29f1491fb238da3e47d5b4fa3a48d2e4153678a3254a849192e4da327c88f4e89950a9c4e97aa311f28ca93c4953f60a29cf12659a4f97aa5246529234752747c9b274973c59a7cab45ea46b92c488a325897a5c9f2ff)
(br 92
(k 6 12 0x2f46f13b809528d202e746d1d3948e99a8092aa12c4929368ea3e6899a4e88d3c51d4f88d2a60272ab48e9ce549252a6226889b254a928c9f48e0a415fe5e9ca89)
(br 114
(k 7 18 0x47cc325c9124cfd48c4651abd0de4b97a25e469d27630d124da7c829364a9328f93a869194051f2550d63a8431e568c95b2749725499434c75097aa71f28290544432a249f3997aa314280882a028fb2e324f9465e9aaa51fa969f25ebfc8893252a32b591a4f9f24451926d965eaa4969114358e5e94a539fead22229d865194a5e9aab1)
(br 127
(k 7 15 0x21afd2649b3451127c58cc327d0d21a8d82d3495a028e9324f94361a5c82a3e7e8459a28fb2e323453a4f8cb24c9927cd551a941594a65be448905a694308f2cb352e2026192293b2cbd20a5ec754a39cd57ca9c4494a5e848a3e324f9366a9964154225ca527e0225d4e405f2a923a52a025498d8897a6594e7cab486996232889c41d5164dd6c9f3e52e4654a2454e519113e4d55497ab1)
(br 128
(br 124
(k 5 11 0xd11aa99cd44adaacb31c63ab48e84d89b9da3a63c159661a8463a8c8e9aa4f95aa524aa9)
(br 86
(k 6 13 0x18e78c749198f1b1facd19a9b1369d28a669a29f08d8ea364ea846697a65c44a308d2f4d58e9e268a946698e509cea9)
(br 84
(k 5 10 0x91c6ce74648d9ce9d31c9f20aa112e73a324f98f11256919ce8c93ea5)
(br 83
(k 7 14 0x12339c5ec744ec7d476471b31c47997190fa9b13b476467e91d4b936639a29d0d5484953c49739d1991a843c9234ba36738892757a63c44a30f18e8d58d88d6584b9e28d98e8f8c8971324898ccb344c74e847c750532d1939d42a512f0d)
(br 101
(k 6 12 0x11d66a32639fb4d13a48a424c8fd4851995a5c7e8a35ce3a9291e4e933415194b9a24ca94d52667ea230d)
(k 7 17 0xd11868912a973c4096bd4492e9919a6891f1919a8e87ea9a99c35054492e23d053c6329b10530ccd244954488f4b8cd689433f6366389331cf14da748e99a639ce8c9e29f04b9ced5434f18e8953c6364da32354913c4972551931e0aa10fd6889724d0d6698e2469712e9f26d3a4357b1128c1aa8f8e8d58d88f3553a1f52525d0546e324f91d25e8d9324eb1cd55191d4151927d42a5))))))
(br 88
(k 6 15 0x28ccb24a49a36638e725cd1478a16593e51c64d51aa4b447c64d54b94665c4493a9a47c34888619264ba54c71864ba749b3449f8694af9232659aa48cd5889f278aa48da22789a2bd)
(br 97
(k 7 15 0x167244cd474d11aa49a3a52a7c474a53c4d191a848ec64c70de5491a5accb474994b98e5fc713453d50925294bd4e9236abf4928cb8c9a3110914cb9ca1a6627cbd44c346a91139c99344f1434c79c90d32cfd12686c64f139cc78ea9c6a91b414974e8688fd48ce51d39c995089ea1a3fd151d25d114f939639e24149f3554a49552f9)
(br 86
(k 7 15 0x3899a49a24d50f165a3a46a5d1b12747478a5ce268a849b0e24da74266764e91266a7cbd152659aa49d1d3559a3c51d2864799648d1d38b352e336362d647a5ccb47da225cd139d3625d1d29ccb3e4c726d3a48d1d43491a365499a4eb1d3e39d462257b1117a6395b26d2d8688d8d9f26893a2349d4759639c8f2449d34491c6d424dce72f5462454afd)
(br 84
(k 5 13 0x4897a63c4448c142f64f191229b0d195a74389aa9f20aa10d148a9c5ea4ef127af9)
(br 83
(k 6 12 0x91123112471b264918954b9e3191229b23682a84a322282be42597a6599a475fa24622c704892e65a3c938c932244d182a94669a23349978866a251b8c8d1335366a9fa7397b0d)
(br 124
(k 5 10 0x9090d4851b9da3aa1444d120a489aaa520a8d89aa3e4da23394e94ac7)
(br 82
(k 6 12 0x1329ac94334cb8ea363ec6448a3a638750ea489264a92e8f8c83a92a48933333c51f345464e93f05)
(k 7 16 0xf12251d2f44aa7248a3a3451d5e98f0517a6391d91c6c8e8954ba3682b9cada4619a91a552e78c643c51d9192e739a23f5335350525e1a48c973c6329b24613263c8c9739e0a68865a5e1a414bd7889292e63c35369d13a39d0d46d321c58e8ca7c23a43932cb27d2e11e68c651b26dfa1aacd82a8448cf15e8914c8bd8c925224cb25c5ec6536224cd25d1b26d3a32cbd6892331d3f1129aa3)))))))))))))))))))
(br 96
(br 92
(br 104
(k 3 4 0x44519404c3)
(br 132
(k 6 16 0x14148cff57c9d2551925665a94c7284c50e73151931ca52863aa30cb2850b0f1aa4e94281c0491a324ea1e5196a9b21e818a340d8b11)
(k 7 13 0xc7274d51466a957110fe619c2ff156ad2d42b546559fe61b9c48d4a4e95a23536475fe728a8c7519275035095f465112b49b40d5665c043850e4a4e1445363854a3153a214ff508c73955a5a8c3738cb2b4c726cff274a180c3c11980a949d444e12b5265196a7398b1b)))
(br 85
(br 128
(k 6 14 0x11a4ca2e8699650992ff1fe32e2e5463a5193a5e95a819f2a50cb294ff28ca19ac2452a1a4bbf44799686a069b091484fd5e8fd43cbd529cb19)
(br 134
(k 7 17 0x11140cb13946aa8d35212729625ac6472a4a499628cb269c8395fe8f324cb4b89ca1d425a9334d8cb3949b2d5212851f3255a21ca1245212d49b47cad324b14ec3c2528fa144d4952187a2221e324e936589aa5aaf4354c53961efd24ef9)
(br 80
(k 5 11 0x28c8726eff43cad23af923b09266439224d9325193a569aa4de1efd)
(br 126
(k 6 17 0x439230943c62a5ce123a9390992a46a5212b790e489271910f3fce14491d48d4a489260cf3348c938c9aa4ca6c93a744c88e93b3144a3270c443fce18e9ca4ea8c479fe6aaf4b110f37a4aad)
(br 115
(k 5 10 0x7fb145296a7f9f30918b112c47f9224e94a5896aad0a52d4ff84c3cbd)
(br 127
(k 5 11 0x474314a526b941333762a33110a54858a8c93f4cccb4dc3ca0be4b12f44399687992ad0e2e1)
(br 86
(k 5 7 0xe51851711f11222729113964a8b94b0f10a818d2b5)
(br 94
(k 5 12 0x24e81a464e8e28bc942992549d0f192c4b528ca5)
(k 7 18 0x25c992c4d524ef9384b512b6296291a3264c24489325ac5c41a464dc8781a2e649629d0e54949d3e4d54dd234da2e14c9944a3223c97708e1819631111d629625a9caa324a4447f48c9721d8a5a9ca589964fc5a9cb3348c9ba2291a63212449992290c7c932c4889092c4b599c653613c9721c9b32d2345cd52d4c92c53b0f087a4651c25032df1923a51a3281c5d8a649caa5)))))))))
(br 135
(br 106
(k 4 7 0xa125c4ba2e4e96aa52f511)
(br 80
(k 6 14 0xb7bf51f3251d45c6192a8f9cf1b10e7ea031923a39666919268fa6cc516f7e993093444351f274c98e9fead1868c93a569a2b5)
(k 7 20 0x4244db0ccb08f4992e4c8fd4e9370d17a64a3a589237e88ea024c992cb2c52e30cc9476362f4c9474b18b91d4063259c4b9cb311297ec749347c952f5361448d48c93264b15bd1d8487d4e9a2a504663a3e689366483e93a9b45c63a3658b2cc98eab4639fa52a2256b843f5964cccb5295a70bfc8e9fe7087ea367fb2ce7529a2c51924351724ce14b9ce8c94a4e84d94a972c596b5)))
(br 128
(k 7 20 0x872449d1f4993e51e25e8da46569371d394953e50350a9424e3a0fb1d464993954a6888cbf612a30fd8e9ca68b2c4ed4d46c9d3e54ac922e469227e92690a0650a2246c9d40cf99bb544d9968ca12509a2c309b44452a226a936a38e98672af45e94a4992a7c9329ba324da2e17aa561996689caff15b0d)
(br 80
(k 7 15 0x192a5264ad3fcc7063cdcd181be47f98e1a28d8cc3451b9c24e9d465926891d529cf090fe5295a2654668a1ab52367c8ff869ced51aa5a9a2c312a728f92363a4d98e24e47a463662932688849f28db1d4a32cff31d5a3fc9926daa86986fd)
(br 112
(k 6 16 0x21c99275253e5212551b12e95ad4c90b58caf46493284c446397a5896aa50b59b94a58ab4ff23a5697afd)
(br 126
(k 6 19 0x9b08d8c9328d93ac71ce23d1d30ce5639aab10894c63a1bce54cd092352523c932c47fa6cc746e32a314661895274d546af4729630d3442951b31ca1a754691a1a68ab44788f7f9a2cb)
(br 99
(k 5 10 0x8c89b8e96261a2f1123a4d89988a2f030a38c9f256c3486a46314a58c9234da2273c242951acb)
(br 97
(k 5 10 0x8ea927cbfc72c442549924cf94b962254e521e330d0d51ce7cc756a254cb39d4a88c24d1)
(br 81
(k 7 16 0x23a9123a4aa363151b325173462258c64b50952b4b1354f931606a5025d1ac52551b2c4b58cc3486a325a8914d91d274c526d4a889a30907f2b63a52af424495264c98491d4862258a32474b5569a25eb9c4a88986a42589961fcb15aa321fd194d91132d4116b198b8b54e90d394d55e8f9528f973931434c516a589cf192329b1ce9d4445a9f2a5848bd434c53955aff)
(k 6 13 0xf9474ff434991fe8695a62ad452c647c8fe86a329b15a6291986c5c5a9fe9d4444c9f264abe8c9a2314c9264b53454a88c24469922349b3e5112751b86a82b1)))))))))))
(br 94
(br 90
(k 6 15 0x24b1d3249928cf1344e512a689c30f1a2ff125729e2649a270c0c9281f4a3506a32543cff3960a709e268a6c6a89953503325130d14655992709ff19)
(br 134
(k 6 15 0x37a331d2028c92ac343c30c9943d19445032751ab1344fd3544649d3f4d55598e619a23fc9b24a4a8ff2760a484e78c9364ccff275018799243d113255aab31c38b34c3346b689)
(br 85
(br 81
(k 4 9 0xe52b4fd46501274c93c4e1)
(br 126
(k 6 17 0x629ab0f0c54152748ce5929226ac744798a529ff190de9b1fe3594a70a748cc4426c8d2a489444a5479cb0107f98a8f8ea22ad20a7f9ca19d2b8ca2270a9cb1)
(k 7 21 0x1b4449cb11113212231f384951aa1228947c74444a947c64309529b21e449ca82a3223489909264ae3e4a88f8ec5c479c244485274d511e70cfd13032c43796247a9c70936a511e9195282a06c918a7291aff1ca48e2222272a3cb18794aad222f114a4d8896a9e27fb9c449367388948c91a45210b94493a93255aa1c28f41523889ca535fe22c9b5284da3d5a649e301)))
(br 126
(k 7 17 0x534d109992a028c832a0a9b61899518c328c9d394f2a5272406364044798e6ad9e3a4c9ca5bd2f59d1b08b3963a8f8c91950d362328293a639328d8883451267394d57f946a7232669fe289aa203193551aa923a549ca39cc73954e51ab487946638f27fb844788f8da224c8914763229c99394e14d8d14e946549437f9aab1)
(br 106
(k 6 13 0xe54151f21ca92368b905274c33951aa728cb123a51a1e62b9c3792324673987171cf1d46ce52b497c454e51c0503)
(br 127
(k 5 9 0xc9264cd444e54148ea2e709ca23ce582a8c88b0cb1)
(br 128
(k 7 15 0x73a8cc31e22658673946a908f8d9325c9e212f475ce7f26d193854661a9423d252a59a48d864d9c223d172641fe468d889723854646c990fec326cb93854aa711a5194ae51723249531cf1539464c8f1494933853611e9b264d152899344a388a1e72ab4448b93c4cd9f917474d12648ec648ea6c53946689369d3854a57c5293254b9cf134511569cb03)
(br 88
(k 5 9 0x23f2339449436c649d2a58f0f13f3dc0c9f95ae721ed1)
(br 129
(k 6 14 0x122789c264a948e992688f144499414d13da8c27e5293a4da2e519663a649a2a72725c992708c93c4e1518c953aa43d89b444c928ca92e54ee5222789caad)
(k 7 14 0x892229d20a68a8c8d91b708cd10ac3172669863cc94a99ce8e9727893668a8e0aa51a23c4b930d4a14b2b4749b464b99294646c97c8d2526a47c648c91a9b2e4a334622a71e2234c9314a3889254449b1ce66936c3172a33c60a4acc91931130d4ea9246649233c54e47d464c9a23c4993261ead1726494646c4cc3c9b528a326c8cc454e43d5ae5))))))))))
(br 85
(br 126
(br 128
(k 0 0 0x0)
(br 112
(k 2 2 0x2a4ff)
(br 130
(k 6 16 0x4b48b47496913251f2991332325433a3a4592a9f23a9193e97464d51327c902509aa8ca6c9d2764e9fe4c9f26aaa47fa126ac44284a93551132e66a3)
(br 86
(k 6 10 0x31462a5b0d04593a4cccd8a65c444965a589cea32464991e889224750d629970f1164c946539eaa5)
(br 98
(k 7 14 0x3551d4650d3e491a1a73a6c8e9424ca1a659ca9d0cb449ce66a4648d326aa1b0f08f3363a4ace54ca3221265c749939d36474994653eff10a45a128688743512435326a848d094498499464e73553621c9b4ec4486a32659ea3d50ea308b49d23254cb88a32509aa519eaa912d48d258784da3e3a65875264f94b8cb355523fca6a3a50a3e323fccb7a8833e53a4e4992a546a5)
(k 5 10 0x8f43cff24648c64369430d0f5354e250a6ca94447ca1e7ab2ce5))))))
(br 134
(br 135
(k 5 9 0x44c94d518a7299678b243558a78996ad19a4d9fe6ab9c4b9334d9feb512e659cab1)
(br 114
(k 5 12 0x4647ab14b52669b23a9f275053fc4ba8cb12b501)
(k 7 20 0xcd274a7a5c989432d26281a13193fc8ec448ea8c4499a3352e4c942265fe9f0d544891484933fd2e4ca3220ad540cff5389728d3a3553e49d9a47ca3314ff4749d2648e9329f45e222549919b2778b246591223d2e508974d9464e92d3c53e4b5fe49c9f3c54ead0a1669034da327fb9c6292e32d367a9feb512d3555a28cb54d59249d8a12e50945ce82be40ad47b352e14e9b7c847a5dce7aac4649cf01)))
(br 135
(br 114
(k 5 16 0x7f31462ad49525ca92651927c26537112c4c920a8ca950114a4e9426a97258ab420cad98a02ff)
(br 90
(k 5 13 0x26cd5131259367f1aa4ba32589e29f274c923e4ba946ab9cff2b4e1)
(br 88
(k 4 9 0x26a8c942cd212d519aa9212ff384cb)
(br 127
(k 5 9 0x2631739c214cd264e1629733313995939334fecb2725c996ad)
(br 86
(k 6 12 0x19ac93146486f1d25c991231bc9939d8a9b1728e9e317066c44993558a9d202789cea118aa5136cb)
(k 7 17 0x10125d0920290a3e8ecd4a912278b2c65a124cc4454a229f3842251e4c92a21d2e8c92345c44c749fc664a265962252348465a471d19a84a2291a5c386669093f194d94225daa494a1324cb25c5452d92c14e15289912ecd29e50c14c935552c5088a56c52344e4ff2548c93484cd10a8faa4a1415aa4ad9670ae426cd588862a426695282942d53c572e7))))))
(br 115
(k 7 18 0x4fc62a245aa5c959229911f1911e8896a8fa6c84ac43358a4da125aa7412f112d58a5893f40cc52a454a06895ca7ca11324aa325c99aff28c479462e612509fea520a5889291f313fc97284a566a9c8fa3a7f9124f5034b9324dd3651ab488a0a4b94252bc426e22265fe5491d8296a50be43fa0b01)
(br 120
(k 7 15 0x58bd4cd284485ea4a99a50c1465963251f2659631120a7c93a889625a8f923ab5444b165942a3192a5196889ea8293e529c2b90912e49b3e49d284b16594aa911f2549d2e4cd324e1818cd32e223354232ca1518c9528cb45c9d334a12c4b97aab432d19284a75c94a4759301)
(br 124
(br 112
(k 4 8 0x20a91a424c94a56c94ff)
(br 88
(k 2 2 0x9514e9b)
(br 86
(k 6 15 0x1228198b1d47c95264b535462a6c62a7c4f9164ca84e511e8f92a6a9364c89b3553e51c448f9caa5)
(k 7 16 0x27c993f92e7292a4ea6c49d22c9098a4b1d24c95264d56593ab511d62bfc4d90e6a909a0a4621c8f4a99612a72a6c994b8cb356062247f92249a069510e48a3e4ba7d93111227f9ca23ce511a4b99672a1d8a5aa8c9e8cb28c92c7499274ff6296aa514a479224e94650a427287f9466ab162282aa4659ab01))))
(br 128
(k 7 16 0x7f57c9b40d2124ca12950511252a06cb1fe82a3311232a3196a938450a1248c9348503284a327e6a2949d285962649d88911285524b52324d034749970b2428e623d4e16489b6591d45ca1395fe23d4aad)
(br 88
(k 6 16 0x6d3348f93a4f9368e9325a8989b64a50c2426d19274e54f91927d2f1128c4c5092e622ff11e23c9d66946a92127fb84cb)
(br 127
(k 7 18 0x1fc914849314a3f9231f2544e51f1d2644890e9d13a9b3344b9361a44ba7c4bc74b945d196299b111034487aa0a4cb26724c4e125e2225d3e50a8c3f93a90932336225ca9c25c28d8a4993653cc50588972e50fe132c52e62219d46a908e94a6597266ce5ea264cb26696a071d2e4cd45e2272ab47aa0a66889334feb5)
(br 112
(k 6 17 0x2b4cd15a82a328f92a47d3254a1311111425129192a82932495462d68740d2e494ad52925295234851f42632274a52b51d465362b5197a942c51468f93650ae45195a5c9eab5)
(br 86
(k 5 10 0x1372e4e511e53a065c8cd2e53e4c899275367299711)
(br 92
(k 6 15 0x48d2224536499430940c44a72871222468e93690ccd1f88a0650a7c98b943d63aa311a4a93e8c88d255524da22728e55aa0705054b54fea51314849324709284f5395056aa06a7)
(br 84
(k 6 18 0x1aa65a3e919324aa42c51aab507f65a5c9b197192846a9ea9f39432465ad60a72a324d87f26ccd4e9424fc0c4b8992549d4d9aa4649940c9f31593111ea3d4e582a22a3)
(br 83
(k 5 10 0x3949193ef541493a428e8978c9325293acb23a3f93e82a131112b26c9f40e62b5)
(br 82
(k 6 14 0x12532c65b94cd07f7aa3a4e99a1858a5a92e12e7ab2cb58c88f509370913242a3e5a84ca3291a0495424b53d64b051967291d11b19848c52d60aa3)
(br 81
(k 4 8 0x871ea4a9324760a88b24b52226a9326296a97)
(br 136
(k 6 11 0x1234149745d03212b1a728739419c8f40d0a4a92e4e9aa9b23e91a0b190fe8fa064c93e82a1248d8ac9)
(br 80
(k 4 5 0x4da064ca24649ca4c512cb)
(br 79
(k 4 5 0x7f33443b14b50e54658b25)
(k 7 14 0x49c47a54988872551291a4272b146a926b52424998a5a9210b5334c54869f1d2559697212489ca909264e4c9245218f889478f53152e990cd235254844392249a42c92d5971926e2660a4aa1223a7f5aa6c4a88948ce54851d6296a23cb508740ce5628c51851ecb4b86723c629ca65a5d321094858a5ab2e33171aa4259621e3e9092a72891264cd6496a1aac54d8cb39472a0a90996c92d62e9d))))))))))))))))))))
(br 92
(br 132
(br 80
(k 2 3 0x43a94c3)
(k 7 19 0x24c65ac69b111828da91a3a47d2290926136959fe469b4934156a9f20ac71264898e6893ea30896595d3fc8b2452124cb5335ab0f18e16343eba499165aa7d1d32daa1cc65c7546a510530d2326d211ce9324b1d6a9a25198ea71253363a27ed54fa2228d4e68c0c95891b54b54f9636194ef5232819a21c50f4f9ea63946618a565ac448cff4851d3d53e46596354cb518499ea61b54c7539a301))
(br 135
(k 7 21 0x13463d6d3118a8c8cb4d93a8510ed51268da464a896cc4894951b4851d24c9588a7c36a844c5966a88d4fc044699623a4ab2c9f829e2a51264391b63a0a4e87f4d98a2a4954fb944699a1528dc94952753e659ca31c8d52ab46595a4fb445698665931889ca6aac43f901284e724d05334b12b53e65bfc18a8cb1e36589fe56b846a8829ced5314d13853e4c4a134596b5)
(br 112
(k 5 11 0x2250129483414a1444889fe8296a50b146293a449232d63651a06529627fa14ad)
(br 98
(k 6 14 0x10e2349b46d172a5aa27e90a369f9198f0511639c8b4d9234951d4fa071113e5aa62a308728cc3829cea507f659426a88eb2ca5829318899aff2366598ee5)
(br 127
(k 7 15 0x354659aaf5284d11864453e4fd4681c146a9964e8cb82a9447521335aa82942529ea819a2a70fe7393e1b49d2a4cd50882a22d55390526ccb28547011036a99a5a996ad093c74a12a501415aae5186659ce669a2b1)
(br 90
(k 5 8 0x27cc3144d11aa519a24ea2451a945199a68ab6cb15a295aa6899703)
(br 88
(k 5 8 0xcb354f11b4e534427d2145cbe32ca31966d98c44c3)
(br 129
(k 6 12 0x28d311aa54996354a332dea31e0a4e9e268a944e8d13350aa70fe414a96a94ee5196888f13448e95311739caad)
(br 114
(k 5 12 0x26ca94646594219679a18a54398e48c9147493464a9285362954e17d1d224a34fc14ad)
(br 86
(k 5 8 0x3446599a6aa6ca911f2358e1264ecbd4e28d25474cd0a7256469b4f99711)
(br 122
(k 6 13 0x11d3c5172144993e8e946354cb4da244393e50a94659164e93e5498650b1ca71aa788d53c54232d3629450e0a4994a7f4749b4f8449ab432854632cc72951d30c9f4e83f9464fc14a1548c730d4f01)
(br 83
(k 7 16 0x3791a95a4294c8c94a0a91a4e92a4249c4498a471b1069494322d1182a4e58420cfe45987014a51149e4690c5c82c74a11122260a20cc724cf10ce3fa6ca98093a50a14418be4ea8c689862351d26daaa5)
(k 7 16 0x17ca913e90a3e8ba568eb54d1087659232548d24d1d4fa242a49b4c5966a86d509ce2872320b1d1232451a8ec6ca14fc046a9a2669968c9e231cc31a3392452124d1f08d44a551d20b194d8893353a2470539d2546d21474934fc4409b2a5aa8c9a3054498ea30854693665861927514649d32e3a549a232c4e4cb54a8d1d26c9f9531923e8ea74a111b9da3a4ea7e0aa5)))))))))))))
(br 90
(br 135
(br 112
(k 4 12 0x78a649713292a364b9424ea32589fe52a129f)
(k 7 18 0x4c5192549b1864d84a992619328cd352e58b2c4a9aa9f23a5493d829caa11124b9964f9aaa512e5899225cb14c58626c9730cc94649d4fc34868896a8c3324d565bfc25c934151f6a96264813652a0a6acce9a972c5963553e50c248693a72996ad23626c8ca2e26a5d9612e994f84da5d3a2630d3954226d25848e746cc932ca956b1456962849fe25d96d1))
(br 112
(k 6 18 0x27c8d88fa37032c53e9925e23a82c0c0f7058192a8b9fc976293650962a31925899aa919aa51eaa72064c99aff14653c243d51d0f69ba9e5e8d8f54c93a509fe40df2ad)
(br 120
(k 7 19 0x9329d21274e72c4971eacd232669364ec744c93a51a7cd111b4ad1d7a936688cd3253e32d1728d0339d430513ef90e73451926cb15194ea5256649510c69099b270c67f25ca1465ea4d8a33253a688f529c9d4f89f25d627cc347aa1a3e4fe4351258897b2cb18e91b4fb0c2068f9fc977a8cb958a74f92b509a227cc9529cea91ea3349b9489b8e92f39e36509324e93e6889b3d4d186925475f2ad)
(br 104
(k 6 14 0x14aa35c4ff049a428b8cea71f2970ff1b274b165cac3352d86ab423e4aa3650b2e564d98aa911b03)
(br 115
(k 7 17 0x21a4b85f8f99258b34f91aa9b274ff13284b0c6aa8c4c9aa51992a52367c94a58936869fe295470310d84a364e94620a4f9264693691a2e8d9094b94ad566a9c818c530e0aa91fe5089391a8eac2c93151b192993e49d2861aad)
(br 129
(br 86
(k 4 8 0x12912e3d51f46cc94f94246d9b37)
(br 124
(k 5 8 0x9919252a8c6aa5c8d94a6aa7c4fac4424ff6593ea71ca4f9aa50a0aa9)
(k 7 17 0x3e865a36828d2c9475ea4da8c2d74f26d96972be8ea4a8d8ff193414a971395366aa7c7f91b7aa1a82a84325461fcd54b93e50c2464996a52326493a5192eb1143829314dccd7a91d4fe3232d36394a32c4f55086492a4bb2ca14e93e25d198684749d434a36499a50b2e12a71465299a53cd54b9254651b25c9b294d54f89f508975881f5057ab249b2849f3354ea9)))
(br 124
(k 6 12 0x8b1caa323a42a6cafa566aa5cb125e8d9aa58a7c619fe84a8484a4aa5212a49093fd1b65a9c619324d91d2649d4b962324a33fcb14f9052854f0d18a539ca7faa4324cb475fe549caad)
(br 86
(k 5 7 0x4f98a66cc49d14f4bcb44b61a43543629965499aff)
(br 132
(k 7 14 0x32445936cb13b26c8b9264cd7c9aa3a959fd9658a5c919aa64a7c8ea847a89f3e9621fd364e942a31124c94664996a51aa95a3a49c8b11a9aa5251926d5868afb2e324d86aa4a7d3d49726d3a3d54a4950d2153e29542a7)
(br 84
(k 6 12 0xd54ac6aa7c539aa9593f1b19a8d9173d656a14649b2b2e528c4f992a520a9799645ca14149b3954eff)
(br 83
(k 7 15 0xd54ad1d28d193947292a4ea469b1929f12948493254a3335964ac6125e624e942464a126ca3274d58293128dca4fbfc939274a5fe4cc833fd9a8d92b4751b3960a29acb46ce525e3241521395365093a2153f0d)
(k 7 14 0x9329e3d6428e9aa9723e4ea366aa7c44b9465c6429a219eb1f3f92e8ca6c475864989945c9d9e92b65a367a9caa107f65a36509364e9caa3132519964e992a5262669374a51997844c1596ff1324e95f4c5965ac9b24c4cc7fafb2cb14b84b962993fcd54649d4f9313d4c5464319127ac15422367b1fccb25cb12846a94258996ff26ce5275470d))))))))))))
(br 86
(br 112
(k 7 21 0x91cbc874ac8924c9723d173d48191e8bc7425c93889ea4449340c9747e3a4cd318da7c8d9038ea8c8b94e47d1766bfc4ca364791a4b92647546a122e8f932538a766a944c9e28ec3c99a4a4799a7aa3a4d88925c495332f92f1d8786b1ed318d94a44437916c928496a3b1746ca551b14879feb1206f914efd)
(br 114
(k 6 13 0x93c452313631c9b9aa84405ea4e9469f25ad526e4051728d8e4da94939ea63c349487e9228da2ec747d4b0f1ea4ca22b113e7cbfca723703)
(br 126
(br 84
(k 5 10 0x25ca312373b1ccb1971b131404cb284d1669fe62c3cf5)
(k 7 18 0x21a974dc959127ca5a48e368e9967ab1c8d92a4e9ea3e50d62a7c6899648c9d3e4cb8dac491891a1a4da3a49b9cd112366a5d012753e65c443798a808c74dd4273a8c739268d88f2558e489964ba0262a3a31c9732d364e891b1c9124ccb25c9d404c550c3c65842b1cc532e3612346d8f31334186624aa64c5878cb7ca94869ea474a53d49b628a151996ff0e73d4f26394680996a7))
(br 127
(k 7 16 0x6a84590ed5254cd274a5a1962c911a5296221ce723d2186a3a4fa024e8f954a8cd1192cb11d2be8ec3488a428ec0493a8a4a933172be73a3a81962f927c3793a809f29ba06cb29592a710164854a1c8f27ca52550147546659172953727d0353bd41f31d434cd999a20aa4491a47a1b333451d3549b8894a2251d39cd5434a58782ca5e6f1f5172943ebe49f51996c5)
(br 122
(br 83
(k 6 15 0x973566247a464ab24c727ccd1e29b12124c9514f23d21476624ac6c9f3349b275e30330a9391a4993e1e55149c9b275e30d0c732e0631d36a5)
(k 7 16 0xc74a49927493ac49711a659264e9626692a9b09394a3a5892a6591d4b84b98b313349f54932c91e257d1d274f15198ea10a19891d3551a3c4cb4da9432e2e8e9264a8afb2c954b8c76683689a4991e66a5ac9476361e2cb255323553632d3a22e8d91e919324bb254227d1d32c65a6d4b011174b9e29788f26d1f474c5638912549347d1d32c971629b5192d3153a47d2d3c463a5a9b2753f0d))
(br 98
(k 7 19 0xd139d1b274d523a4889b47cd5264972753e26d2147d1b4d4cd96c3413291b351d73832b234948f47d0d66a3ae723a9746d034f99627d47112468da42225234853e659a232d2e8b9aa32c911b448a428925cd53461b0f324509a2a5)
(br 129
(k 7 19 0x1426ab349d1374b992cb10e58992a319266c34519a2659173c4d150a941cf31668918e92e0e2cd2031d8d9312453232c9539d36116cd2c49732e2e3e4e74e8cd2753e32cb127cd139e1a324d132d4aa719a4c5014744bcf14752925e469e28e9e4a324662e7255368b8e74e895658f9508669228091e9092a8b94664962f15388d52b1c7394e4d592689e2a9)
(br 84
(k 6 17 0x12d404e749496b2c4f98e9692a9492e939312651e29cc74b5292548f49e3612f3527c9d2552623e3e1d60250b2408f46ccb638a9b1c934fc44a166c3c4bb44f1)
(br 83
(k 7 16 0x668c9659a3010979c59a7c94d39e3a23d2e324b1484f1254998d8e7688cb4d897a2c9132e2e1ec8f4e93f1119a4d9964eb1c3249b34602a5065cc59a7ca3a3352e1e2cd8d893b2da219b2f474e74d821d16cd2c4cb8b93a4f8c951866a228e962f12758f0d)
(br 134
(k 6 12 0x972c4c90e2474e72553665b1c484954d99a4ea7c4b9626491d4851f46cb12758e1ce9b3353ea109746d01444b165b444b93a58a024758e4f992a3256789921c49893a9b6384be629b334d12753f0f)
(k 7 15 0x25ec746ccd354c98e8cb8b9a30112e589920992449d40536cd474cb45d8e0f139e3a9092a9b1237392680b34d12753f1124e1bd2e5891d6393e64a8c6a89b3492a64871088a6a992450166a3a4ea6d8e23a4aa6c88a0249a3acd3449d4f8cd19b0150c3c4a58e8e91a32c933c49ac3cd51aa789a28d8091b345f2a5)))))))))))
(br 112
(br 98
(k 0 0 0x0)
(br 127
(k 3 6 0x2a503284a7424fd)
(br 88
(k 6 12 0x8da324ebd44cb34f918691bf47ea3a549228f93a4a92347c953c542334976184b8fa4e94acd4fc3c464a33e64b09)
(br 97
(k 7 16 0x7ea3e90927052348ba5d1b3c4f508987a0a4153792922639267aa2e8dc044da7c48d0e499238f92ec910f21c857ea844849347c9782be48e9924c5392452124d1d8891d20a993f6028c91112e82bf53a07f6499a44525484c724cbe4ba662e13b057c84b3247ecbd3e3f4f1325422651127e12a7)
(k 6 14 0x49446c6c47a6c4060b1112540e0a7aa9c829ea4da7482a8c5194ea124a81be48da228094a7abf48da2241880cd662929228f88d2451f4451b4a925264b3a55261f4894f936509e30f)))))
(br 120
(br 104
(k 5 9 0xa75354143c8d9427387f25ca1528cd59d4e4953e7cc148092e2253e7ca330d)
(br 88
(k 6 17 0x254889928692e48e36a7222c30f561a6c4ba8c51a748892a435364e94664a7c8d946a10fa509326494d86c3c264c3215ea4eb2c4a93e63996f92363249726c9d39ccd28606619f2a51964693aa9)
(br 97
(k 7 17 0x10520a73a44809ce88b251920a4163a1ea8ec04e744636105244fe9925d118ba7480a84284c782a2223a49c150a9f14264be445d2324c9726d324f94263865a22a7244932229739c73c6cc726c9f284f982aa4879f25499226ca12468d9430543cf92a532a511a39c8346c9b32c82a028ea369166a321f5312249b1971d25e4da4288c949139c973d5174e9424f95f1bc9126c9f285f30d)
(k 5 11 0xa140525232908a726d268f8cb4a99250bd4e74450f))))
(br 104
(br 128
(k 6 15 0x1fd0f2327fa4249a5c65c5d1b2749f19648d1946c9f27686a72324b9324fa9452c2492b9c91be50d)
(br 129
(k 3 6 0x18b1939c913e505)
(br 84
(k 7 19 0x95ac51b31499187051ce2e9621751b62c4423e0a2467fa5a44c452e4cc893fd21739224ea3e8d89691292c44ff0e242c649cc84932751f112b1a3f1b26d8639c8f24d1f46d629f12346ccb829cea118a3f6623f84c65a7fbf52e8da32262fd5891b2c59639d232451947d1b11a449fe90a4a8c9228da3e4db0c47a3e8dac53e414e750c3c88a0a58a8c92996147253fd8aa5)
(k 7 17 0x3f4869fa65a328bce4889fa8693a9f1f27e9ff0512532ca78293ea52464448f41a364d88d91a92bf51739d0d9588328499434ff25d1b4f93a29c8ccad964450d2228fa3673c651732d8623d0d1ed233fc972744352ec308b464a147cf6cb8794632cc352ac48d9427f9f2c5))))
(br 124
(br 88
(k 6 15 0x494a126c469ca3ea4afd2127288b8da063f4fa92a946191a92b9c428c3424852449347c9726c994a861b1d3a26d3e275470d24aa9)
(br 129
(k 3 6 0xe72850562a02a9)
(br 99
(k 5 12 0x85244e54851d424a1444c91fa82a024f9ca64a9492ab29d92532dfaa914ac5)
(br 97
(k 7 16 0x49c934ab24e711d4860a8091b4ca229d23a73bfc649330907d4e92664a7c6a9ce4c90139e364fa846064e4e93e23b3382a227e9cf0d12532d1f3251b3949d828fd325fe4f9aa1fc9739c9926c9f8487f2849f3fe02a52de39e3e498fd244933954f39e0a21e3625c93415361371f1cf051058f9fb1b2953a4151b5388d94a4892672c151126d314f823e5d6a9fb0532d4218c9932cd57f88dc14a139e02a9)
(k 5 7 0x324e71ceff29473c6c459faa12468fa364e99305)))))
(br 126
(br 88
(br 84
(k 5 14 0x11111a4792a30c9149a364bc649d2329b354cb0c724c994792e8d93e32d366ac3c659326aa8ce5)
(br 134
(k 6 13 0x29c46d3495a5c4192e7fa7c4ba64d516361a6c9d11acb119274c398a84659cea3394418e530e624b9426a93e13e72ccd36534972449927d1b39d3b0f)
(br 101
(k 5 13 0x234499773fd1f0f14e93a361bc8f49ca73fe6251a8453a6c92a74d53d4c3)
(k 7 19 0x95a3b091cf1b44497a228488d4951123c933fd4e31d2a8d8c34bc648491109728c64a561a6c7393272a2239d8e9d1ce4b94a39ca7639ca9f119639419c8c308f6394e18d2693c65098e8cd4f8a709329e3ac34b84fb34c38d8f530d324e8c32653672a8424a8d9327d639ca4a8c34d93a25c9b46c4d4a5639fe61cc5430f23650a22849caa3246444479368892e8ea7e62529fed5))))
(br 99
(k 7 17 0x10f4751b414f512a50c649d27c82a22728a58ca02509ea4745b2751184a1aa70929273130d050c3a7a561e2548d40636414cb888929966158501445318c911414952653a2c661a0d4e7a91b43d015091b44546a914a448ca8c92a4e8fa20a88b349d41946509eac5)
(br 97
(br 84
(k 7 16 0x929254a99649c3d1b3fcf50a28290f19131255054ce1e25e327a9aa9b246929264aa36829ea9d123419369f16b879ea439233d51b4f996a125a919fe6592a498879fec524e628ca3632cb9a5493097b39ca264fa49cc5194d9390514b91a49a37314e89b4fc449c9ca7a897416324f87b25c953fc9d32d42a71334d9964992f3352388a327aa362473146c993d53a4f92346493394f546ccb5394301)
(k 7 16 0x879267f16b87a5d1d1fef546c4bc64e525e919328488b24cff41497878978c9429b24a9d0a146c9d42a7c87a3a255ca8d93e8c93b01119244a124c953961ecb20a24e3a40636659ca7a895296322449793673a0a7a9aaa5264e57f8829ff1d46ccb394f54e9053fd194f939474932548ec6cf52650120a7a9969d27d422026ac8ccb414e51231942622464e53561aa7))
(k 6 15 0x7fa93194948f3950f46cf526c8ca227292e4d9ea83232459caa114a66a366aa227a9fe72b2c82a4a6a9ca20e228d93265a8c43d2b91942445313fe328d93ae7))))
(br 127
(br 128
(k 6 14 0x4d93ed532ce722e5292e4f942a922247495649ce52a32658c4a3254d0e2e4c51d264972a4e75093e72a9c4cd4e73c248b996af9ce4f99b0d)
(br 88
(k 6 12 0xcd0978894a7ab0c50a8c4c622529ab0f1924a946469364ea1e6a91943d1140e62cb07126daa4c6224f946658e527ce73354a44612a71462959661919538e5879cea9)
(br 97
(br 83
(k 7 15 0x4c51d0cb54d2993c3493a944a51d2966705122908c988c64474a599a329b1ea5bd21a08974d52124ca54760a126cb3d63233482a4311294f532d3b1712a7aa424f4f58289b8caa482a3252a7c8690d414a945d2e4fa8425c9d4849b476225094ae721a82a32509364f9cf09)
(k 6 15 0x84926729361173952e8fb250f26cfe4f99ad5414cb39c96a0a499ca4d92124c7b265198888fa54c526ca53d50f3f92d3351f294f54648926d3e13e975090f3d596a9))
(k 6 16 0x265034bd2b224f52229790a959132147ca526d1928441a0650936cb1927aa0632e0a529368c94258c26505a6c44cb8ba8c4d9428c94a23d970f12140d198894ae7))))
(br 88
(br 132
(k 6 17 0x1bc8f474c7234a1a5c9913165c64619969b1aae724a65a748e93a92a7ca124b1112e4f94265a8c739364f92e6494d4961a6a9430f08d7aa3a4ba324d93e7399a50986a5)
(br 129
(k 6 16 0x4ba3ef5335112631d24ee72428fa1a3692e88c64539ce4b9aa51a6c36c5c639ce9d0e24d9324e9469f12e4c93a6389d86a84929aa25deaa911f8c9426a92e4f9364ea944f95253a22e5)
(br 122
(k 5 16 0x21449a527298e96a3a29d218c92128cf73125c72b0c9912e63a8496a6c519ca639364ca7c9d)
(k 7 20 0x1228db252325cc747d1d394992a52513125c912a52546d1e8fc6425d8665a6c72a8c92a74669ca4d9469f29a4ba3a6a8916593225c98b363219739474e54d8648976acc4e55092d39d3a26d3e26c9f51c348c931659864b992255ca4744659a61cc497394479ce72a6e1a12b98b35aa3349521a49a3a9b4f88c9867b25ce550c3ca5))))
(br 129
(k 6 13 0x2620fa51bd60a495178ca2225d363953a668e532542738f532d391cf0120a1f63280a7c80a7473b24a10f598a9d8ea9)
(br 115
(k 7 21 0x82a129904491693b1491484934145651649a0a7f10f4167a3d9124aa329710e8292e909269b13291a0ac70a0a0a3d91e8db159a9f88a02509116a946a92324493a9290648a3a509014751946ca18289925cc952911848cd41536a72628092e4da130d)
(br 132
(k 6 14 0x9f89724d1f4749b495053f90f324629224b9368e9453e63923414b7b2d1d265191aa5bc9364bd4466bf0d31d112669f2854ec3)
(br 84
(br 83
(k 6 13 0x9548d1911ba79ea8cc1498a46489ca499364ba2e8cc0492a367290588a028c9369f202a12464fa4a659462849524ccd30c9932c9b809314950528e22c7)
(br 128
(k 6 14 0x44cc4f545c931234ca1c31a5c43c6c3fa9487c6448d069b2849f29e7a91e1d47d45cc326465a74c941889509315194ac7)
(br 122
(k 6 15 0xa4c5d232652124d1f254485869719719081a89224ca424992e9f0cb3e98ea30914ba6c8d94663a8432d2524e4263a3e4aa2e8d94a9d)
(br 81
(k 4 6 0x1364f98ec518a4b93672c14a1)
(br 82
(k 4 10 0x4798e648c392a364fa3272c14d5)
(br 80
(k 4 7 0x29e8d99618a63d2519669cb05)
(br 79
(k 5 12 0x891812262331464c711922c9746d8a11e449172524c8d25cd53260acd06e9b)
(br 78
(k 6 16 0x2349731c9cb349b27e649ca4fe9e12e41d05113259b0512e24711449968d9924996b8f92a63825a91b152e469268d9926a92a8fa0b11668cb25d370f)
(k 7 13 0x53c930f69192a49a1d8663b2453d8649a5c668c7489264bc644b9329b23e639ca45d1ba7a324ad2511f1946d1f354c966c146592648c8924d0e224cb24d2e2263e46d2524d174452a63a3226291b1cc518ab79266aa5c92a3664c159a13365a5d370f)))))))))
(br 97
(br 83
(br 134
(k 6 17 0x19716c832349511a4192a9702e9124d0112280c6cc714f998c924d1d32e3663c1497c6497a6c6591b26cf532c6f82a7449d1b406be4e98e4c50161e5ea112f5349a98a229f)
(br 80
(k 4 8 0xd532cc72651726a9793e4c98e8ca2f01)
(br 79
(k 5 10 0x11d26ccd484933d4a54648e93672a0a499328cc0497a4a4a92f48a4249890c8e368ea3311)
(br 82
(k 5 11 0x4949732ccd46448d25244938ba3a8d98e72a3301)
(br 139
(k 6 15 0x82a52939014464692a644489e910d54cc849327e1fe4665a551d202888ce65a5c82a6291c6c1eb053f905404f536901446462244f489019092a8e8889fd2e65a7444a7f19)
(k 7 16 0xa1a8a7a91b230e54c922494934ac4449d231d20288a3a44642499ca97246b787d4c497c8d27395254c91148899446424c52653c7d4aa3b1b08d22299b36469b11140522244c764c64979114cccb829018e9113952e50d3122293a4b232552147636395ea9d))))))
(k 6 10 0x25c9346c9b46492c14509364b8974cc04829124da7412e4751b1fc05aa9f20246493274a13362e314e54661ecb))
(k 0 0 0x0))))))))))))))))))))))
(br 127
(br 87
(br 86
(br 135
(br 79
(k 6 18 0x5564280c54e9344535214f5012549339e2a6a9d31119a46a945ab84659d273bf4a6a7b1d0e78aa6c73c34e5)
(br 82
(k 6 15 0xa1439ce4a99a499ca4bbf439c2ce1142cb1378ac9c0e9012249525c8f24d0b8a9fa709d28d0e6479264b996859aa48a531d)
(br 112
(k 4 9 0x111aacdd01274a1266809970d2e4b5)
(br 77
(k 6 16 0x6d4cc46a3a74b049fb44970953a57a992a43f66ecb284155484934066f154692e549d273c450d0bd445019b952689ceb917a869525cb949d)
(br 101
(k 3 5 0x859a2994048b)
(br 114
(k 5 14 0x1d3113552111e48a424a9aa8d25c992747e9824ec4ca12e45cad50d)
(br 90
(k 4 9 0x10b39c9528273a34993a50d284d1)
(br 92
(k 5 9 0x23495344cd3a46099a68c044599a6892a8093a74c450b)
(br 84
(k 6 16 0x334d12452124c993a4d51aa9d11a93a524b9a26693218d22446424992a6ac542c9d25dc4ca119a4e97f0b)
(br 133
(k 5 13 0x11e909ce8b2fc933a51d3545fa649d2aa6ac54a1)
(k 7 15 0x8b23ccd15f3f4d5a0a4c609165048f8a99a6aa54505269099b1d06739c8f2551a19d268ea5c12315a09d2909414992a9919a9d24e7e9d28e93ad10379a99b0111a669a28e92274a026a93aa109522d1e4dd3d4052222d2690899cdce73463a6a9d2554e723ce94851d3452e203775548f11e91254e94c93a25d1d4059b110974749d44ccd999273f49d3a5a225d1d27513345430d)))))))))))
(br 81
(k 7 17 0x659ea8d27ccd11e4fb9c6693e739426ac7473c3486b948aa1a4e9d2729aa1bdf30b1430119a4e9333354272bf453a025c9eae114e7a9c2509ce9b272859392350d4750b8a972bd13e80a3a85912a519a5ca3a4d93a869d311)
(br 90
(k 7 24 0x9ac84cb39ccd1363e5214d52f32d2d17e44996a72428b197271f2950a2556433d44d1f39d1a0e34347c9b44ce74cc5432e5a739430d24e236868fa1a4ea264d9425cbd4243553562a26ce57c91f26cb9184e9274e57a942738a13951386c2c89a1a2264a93686c55f2539d2d1242499a27a99a72a7c8593a4d9f253a260e260a3f4d44ce7468cd4f88b4f51329c8d3549f5c9ea6587150c74e1)
(br 112
(k 6 14 0x32cf916999cb45f93b110cb5f99a8893660a1b0b29488c04b92f48697222d7a80a5432e1a54a02a7)
(br 133
(k 7 17 0x50493a2665afc194f54749f2a50127682a1142e5434bd34445932689aa8a92e869364e9424fa2650602e724e7393e689ca6aae422cd544513274977389950a0265972cd096a3d1668a3e4d48f49c9147d138ea022022b6692d6588b265015e9eaa5)
(br 79
(k 4 9 0x12d44501284fd32cb93a4e5)
(br 101
(k 6 16 0xa70fda0d5c4bd2da0a525cc9c93a6a979125cc84c147cae9aa96c351d4049d44c5397311226809364ea1aa1)
(br 122
(k 6 12 0x97274e926cc19264dc741d4f9484995f937152263a4e596c344bd7e6693701294239d24aa1a4e95280a9cb9)
(br 92
(k 6 17 0x9ea26609269492a27a8d939cb1508944e2260c850147ce927a889d25da0289a3f1d27449a3ed50a726c9d2ee3a6a99ae7)
(br 102
(k 5 14 0xc329295272ee2a1333d23c978888923d132963ae7226a127496c3454c0425e2289a3a4e94aa7)
(br 128
(k 7 18 0x3a51d11a6a9224993389a3ae71ce47a262fcbb8e9529722672a64265ce9b2749c982459aa4a92290a268e93a4dbe445935474d52a4e97392d39c8f245131271d2a52e4c9364e97b111aa8ea845fa9c9b8c14697aa525b0d1359993a52952d1)
(br 84
(k 6 15 0x4393d234997eafcbd26c968a722c53c9d299b9338fa424c87d1334bcfd5f97a49cf5ce264f94f48f4852e4dc5412e6329d7e5d9364e9ab13284d1)
(br 83
(k 6 14 0x999264597a90cdc2873799a4e7e9f249e4249c444862a9397648c744de6713242889aa4b9f289c349d22252a3a4b9153e4d53a57e5e9364e8a568a26e7)
(br 134
(k 4 10 0xe939ce522c94a426093a8e9fa7489796cccd1)
(br 82
(k 5 9 0x9aa5e68b9d1f11a7e9a313155969ce469228fc742851d47cf996aec93a26bd)
(br 136
(k 6 16 0x4cc8b0e24aa448f44c8aa648993793c844c8e647a5690a5289c7c93c744cba4959d272a3e4892d38a268eaec4c912bd26c9d26e5f9165eb04d1)
(k 7 17 0x5044892e728f994a2ca0c9c22d7e5ea344897e729aa99484469fa6468211ebf4e52290cf4609aa3991e90c7c2c893165ce2fd2e468bb2f67a3e4bd2463e9526c9988da087148a424cdf28f9364ec744ccce9b9357391d484e54b8d5484e73a4e54c9364ec4c8a9264592e4793257d364eb44469ca4e9ce6aa3aa1)))))))))))))))))
(br 84
(br 124
(k 6 15 0xe54bca532c9f354a126ea73842fd01395eb0b1eab1111354a127ce132ca59ec7ce7226889866a9ca509264fbf49b)
(br 133
(k 6 16 0xe74649b2747a8e79ca231527cabc4ce519b0f17a7a99b01132e12e4d10aecb12ea09ca68a847ea3288a02448bd8a962899ce5c996bf)
(br 135
(br 79
(k 4 9 0xe9344b23b32cb138461b949b)
(k 7 20 0x11a61bf4d52f4165fa68c649b19a9d095469a2bb0bb345fa4da85010a2449aa4b8974c93a4d97b111aa46a3228576e90d117a73cd49b1765ec451e74942ab08f244d5254993f4ab4694280b2c334cb2ace926cbb7ea225eac43e94274ae44b9425c956e51224ca224645148495274c32ad1232c28a351925d21264c33962a5d972165d258afc479966689926c9d2f6925c962e1))
(br 112
(k 5 13 0x27cbb24c9b3d44b97666c1501284bd0cb80c4482942a72e4b1)
(br 79
(k 6 14 0x1968b224972328f9365ca844491b112ec65a2a5daac2edaa688b988b9c88ac48a86a9ea4c927372acb16694a659862ecab345d2fd12e2e4ce589fae5)
(br 101
(k 6 15 0x48a34ab264d126ce9355132845591e829d26a9364ea2650bf44697ef518668a4ea714e5295668c04b1)
(br 95
(k 6 15 0x7ec652123290a3e4a93a4158673a2461932235215d9cb1517672a925ea3273c4c8c93250a42898c3449ce3962aa71d24ca324453a899430122af5226adac4b9)
(br 122
(k 5 13 0xd513f4e4bb619365cc65150913349b454b98c9caa708ca5daa4d973052ac8cac501)
(br 128
(k 5 15 0x23c952ec91484932749b89ba4478e94492e4da326893b112843a60a8c93672942a72e44ba32cd)
(br 92
(k 3 5 0x1153a4e52acd1)
(br 88
(k 4 10 0xfd0a5334bb355fa4dc651109926ce54ba9cbd)
(br 85
(k 6 12 0x11e5ec4c9b27411668aed124d92e4eba45e9364e92f1124e7399a5e9363349b2f6231512e4ea2ae51d2a1)
(k 7 16 0x12108b24cc37e9aa2551a4fc8f294d508ec34b9371908b24cc326448a34d1186977e9aa4dc544ca329992e4ce565dc4c74a3e6897666936a11ce6a8238d5a1b0d2e8984bd219ea3f154c88944e324d93a5ec44448a15d97ae5222899a2669364e92f4ac911d28d19a9744c44a271126cd18c88925cd1509ca2ec959ca8d1aa972649d26ca1344e93360aa7)))))))))))))
(br 133
(br 81
(k 6 16 0x136e9142cb2f5112950d1cb09143013d49ba7e52b34509ea60b844da02708e74497ab91379fc647388f48a3a6aa1a39c5566f3f43536889fa7ca125c9cb151967c9ca9f)
(br 92
(k 6 17 0x4649b3a432ccd244d54666f1527cabc4c7493e89b9c4ea2674c446ac04749aaf5142e513a50a22e12c4bd)
(br 112
(k 5 13 0x11e84a5a8f997193e44649d6696aa1444f50957e9ea5ea22bf1ea7c97b011330d)
(br 95
(k 6 13 0x87196a09325ea2a4bd425ac9c6096a8a9324e94265c3ca1c24b1a2a89a3af524e84b9c4ba127a99701)
(br 115
(k 7 20 0x3f521444cd355091228899b1d25c68a64334732f4d195c3c44a6c66a129d1193566f1527d131aa66936899a2a1093922d15e926669aa4b9274c8cd3451d508e94ea264f962a510e4c9d23449d3a4995e93f012ba899430d1aa669428993e87a12b5)
(br 122
(k 5 12 0x3a9fb2d45499434e914195a2a4f932cd32c4a4994649d659d2b54048aa1a809f2e5)
(br 124
(k 5 11 0x2d4979965050926e5a1fac326ce5aa9a2a114996ac51125b011970d)
(br 128
(k 6 16 0x10f4751312d4849b4bb944e5824da64cb212cd09ba5ccd244cb26e1e9d27ce91864fa1266996a110e72a3a21e74a1249a26c14b9324e99a4fa9466a32bd434d1)
(br 90
(k 5 10 0x26f192649f1aae9282e51ca68a84cd2ae609aa74a2a4f9cb0922a4e93e8c9a30d)
(k 7 16 0x9d2c4d51ab1925a8c9ca66a8427c912c5fad12f4609622c51a282c14b8e94c88d659363a53a4f81f57a4e93e4dcdd192c5a23f52b464e5508d10739ba849d66c3c32e3a4755596a324e99a4662a3953e504c34ad19264cd26e4c9fa669cb152749f879a25ea945097a8cc3474a328888d4458266a2a6899612795bf5424ad1943c9927c9d454d1529cb09))))))))))
(br 83
(br 81
(k 6 19 0xb53d5632649b4450141470a0a4c972cd4353f16a1019bc14f523e3a7e8cd4c93684a22869cf153e4e523a869ca5ca22384b528af45aba4b1)
(br 112
(k 5 15 0x28449d4290a0b1926c9d20b0d137113e4bf232bd21a8c9424d97ab12d4b9)
(br 92
(k 5 13 0x11d424b13949b3d420365469229096a4989344cbb3363a4d92149c934750988c545dba4d1)
(br 122
(k 5 9 0x2269d0bb4bc648e9018c93aa10a18cb347c986749ca8cc346aa4265c148c94266ac47294ab5)
(br 93
(k 7 18 0x20a68c75191351275ea0b196a9a3151158cc4c9592722cbd2348f244d112e529a31d416324ce26fd12b5be0a8ca271113f959aa748e948501355158c9ce52c248a8a633489344974463282c34749fa50a2a88a1ae51114cbe44ba2684915255aabf)
(br 124
(k 4 8 0xe739433937455114364ebf2d495a2280916cb)
(br 90
(k 5 11 0x8eb951533474a265299a688e9999970522a689970d1d24da2a6887f65c24e7)
(br 114
(k 5 9 0x485094544694abd06ac04e946ccc8a93abf2845fac4829630d)
(br 88
(k 4 9 0x44c669964dc64bf1aaa12b64d9d311434bd)
(br 95
(k 5 10 0xcb264a12dc9c8c942284e97ea1a974546aa1b1313599c044ba2a5e9cf05)
(br 132
(k 5 9 0x3a523330a58ea2a95c64e740433a7e8aa0a73b34cb)
(k 7 17 0xa526d2b13a9111a25668bf4d50cecd4852e12e389a248bf63a10f27485964d8e925e271913a4a9aa749363549d2f6663f437ccd2265c148ca3a6585293a4687648c7513354d12ca848e9223348932e324e4cd82c44356562f5ce2333f44cd1908d512117cfca526ae727e90c64379ce99a6e2a474994854222d97011aa488bd334a1275ce2454d829970d))))))))))))
(br 112
(br 92
(k 4 10 0x4ad012aa82c3c9d1169f2f4a117b112c4bb)
(br 90
(k 5 14 0x1574aa8d0927295a524592655a4251a3ec1295053e4f5)
(br 94
(k 3 6 0xce609465da0333)
(br 128
(k 5 11 0x1965da949b27465a84f92670d0954349d2859aa3424bf)
(br 95
(k 5 14 0x13d284f94550922af541487a2a888409265891a88a3e4cb04a13e61a829ea95)
(k 7 16 0x1494aa1aab21a9092765a23192729b12e529f29d2224ad964dc144c94a274a5435573e5969f1fa7ca1a4e93627c9d66a844167a30521446324d93a869f250a8c8c936519f26091986ac452a1a19b19435054a88f24ccd485054b932434fd5888cb05364e985264cb5093e88c3c529364ebd42865a8c92f4f9854ad19879ea88a0abb))))))
(br 122
(br 81
(k 5 12 0x2950d2e42ac9927505b5a1b43272808952e4b543512cd354b13e4e5)
(br 92
(k 4 12 0x129334951d5011368927513414e9354b1)
(br 90
(k 5 11 0xbf32c9917f1926c869f29d4544ca7c19d96ab23a509ca4fa944f97f05)
(k 7 20 0x26e74a850d0e69c844cde3a4b61a9092697232499123aa7c9d264f94544790e8692636a3e4e850963197e932cd32c478994359650aace51126a9d24c9ca8a91d2650d588d526515529f2bb2268e9862848d23c93274991324a9864993afd3e52e8a8c3728a12749974afc9993a232976a9366592d4654a5fc1448532669f21f2d55093632c9926d3a25d155f976559cb01))))
(br 124
(br 90
(k 5 10 0x1ab350cb8e93a4f96284b444f9ce68c34939278eafce5)
(br 88
(k 6 18 0xcb26c9d15f49d0923c9325c9d27c9b2967a4251172a54d10afc449b2967ae728cc10ea4bc8f3049124ca125c38a649b4a93a39d3e5192f659a30d)
(k 7 16 0x4542ee2a8ea949d27c9b4248a89d9ecb41a2fd8ea264d93a6aa8452a2a68a222128f937493451160aac50a8c22a68a3ac15293a475424f9466ac0430d764da028aa265184054255b04e730e5b0d0fd84a2672847bf4d550895922fd4c9ce4751325689a3b3d2653a888c31872d39c9d8689e92afd43515558c11c4a144ce74344ea3a509ce86a3602bf068ced135597e296024551d2848e946ab446c6cb)))
(br 95
(br 90
(k 7 15 0x474952f4c3454e90c13551395a3a4e9d24c97a8a9cf0d24e4692a5e9861ab27465d22e4c132c998a8972c4e92761b0f24e448339cb2795a3a4ad3d3a493284b1878d519d321964a963278c9728a9cf092d6465212648ccdc955a50d44d2e8a9425e9cf05)
(br 128
(k 7 16 0xc120a9925b5f1ca82cd51911a90af44892a609331526624274a2282a64e5274e746c344490d3966a8ca0aa122a235824ea26ab11260899a27354c9564d53a5d94274c3c25645a1e48b051d6a956728afa6a50a5d3a254993962b0911d285aa749cab912f8a982cb)
(br 115
(k 6 15 0x2122828e95684c64e97e932c11228ec54ab93b1310923c997e9128997261a842ace9265fab117a55c3505)
(br 93
(k 7 18 0xb9284e9484e5474ab4ac8911d2452195a5c88a6449d2e3549523ce97ec648c9ca5c93315097bf6af1321249e9289a3e909568e94249c9145521444ab4c96274c345c943050972252922d2a23ca12c51a899272c4a148a4288a3a5592922d132c491485112ad3226688b051d8a972829d30f)
(br 92
(k 6 13 0x15525449cac4495684a26e522b050c1498489de3e88a271d122bd27460916659568293b0f2848eba4b1)
(br 130
(k 5 10 0xe67e88e9329092686d352e9d11d43521464994ba8488a3a729aabd)
(br 85
(k 6 14 0x49c86a524991e88a42e532c9592290a3e8692a49e3a4ca2665a24a0a3a84c5472a3e4c996b11825893a509d30f)
(br 135
(k 7 14 0x12924e99b047e996991129d12a4e895a6a26bd119609aa8ea23151fa8e9ca74996589830d0fa618c118349274cb8688932cc12463a90a3225d324649d7496289a8469c9393a2265962354cb1829524d21445327292b434894e8b1264cb4654309)
(k 7 16 0x9132c49d2d4851d99c351121a48ab64452160a242561a162e94363a9709186a64504e96085dc62c193c648ca1a4a93225499adaf45e9553551f444e512a88b05228e9331526e5e8d52349d1fa5eb96af131ca4a99649c918c872a24c1b063a55ccb899323a55b2650d58a8415547d1d48c34e9445822c54212ea0a45328c9272350d48493264894ea2b09)))))))))
(br 93
(br 92
(k 6 12 0xe725a6ab9505127474c1395ab1512a73b34ab94266c4c6a9d31122a829d250a125592b4851d60a270f2c4d1)
(br 128
(k 7 17 0x18274922bd344829a2991324388f6aa4268a0a74c3c469a2345059ac3468a7c4aa845eb344651343499609a24559a7497b111d28c9824f94266aac4392e2351250a0a8c93e668976aa94ab92e4fa1a25521434e960942e508f27daa558532254a5099a729a309)
(br 114
(k 5 10 0x2428ec147492aab113151fa9f24e89a851114282c3482a1b09)
(br 130
(k 6 13 0x2248fa2a9510e2952e5ec4c4c92e89a842f48b4267a48a9a8c9ce6aa271112e5292d23d564f99a3f474cf5133454288c3c4b97b0d)
(br 132
(k 7 19 0x890794f50d7392e479225263e9517747c741125323dfa74a849911e7491214c8f2c582ab454454a69f1d260c44d124e749a2449224b88f245214c847a32689628ebf4e95093e3453d888c12649f55c3c49ca6a5)
(br 134
(k 6 13 0x39c972644bb0e99a3aa11ce4c9aa90a3f151869f44cd110e739d21b8d14892e242689ce66a267d4c8d125e3239c9723c91484e9475424f9630f25aab)
(br 85
(k 6 15 0xa525c9923246a3a5294273932fd0abd9c8f475fb1527c4794252b3412e4491689b44914aa5a8c9ce588d1609d3110a5265d21652139ca52662a6693e2549f306230f)
(k 7 17 0x12d4851f284438de6191621cbd22d1a6a91e23d2223d2efd11e48a3e2669397a7494a6acadfb1d02968245b05218ca3e6aa3b150e725dfa6a9329f10e334d52f65b1317f23d1f4aa269e9d24f5328a97b111273052e5eb4414a90c65826a80dcb295091476aa8d25cd17e88934473a3295265d221c474f8a527ce95884b91e7496252a3a4fa26fd5091527cb139c449d24b99a4ca2a4fa56230f))))))))
(br 92
(br 88
(k 0 0 0x0)
(br 114
(k 5 14 0x524a33a5565e9271d4049d4145592b1527c5756a829364f93a50c3d09)
(br 128
(k 5 12 0x9b21e8ca3a849271521222d092ad12cb15673a8ca113ad13a446a424d94650a3ac1)
(br 130
(k 6 15 0x6599b394251d26d0f08d6594684a3e4aa3a9f344489268fa128e9194b50f4449147d1d24d094f96a6894443caba2687c55965ea24e9)
(k 7 17 0x9bad49113526cd532d1347d6a182932464f1d045ad4916a9269f2f460ba449922334918f9a2658449a3272452a8a8e94f9364ec24609aaa1212448cd8a9d3111824f8fe09f38ad62a212ab889364e9427497aa3044d6ac1499229093e305564dd365e8c17488cb04d126e125088ab54cd26c9d3a6230f)))))
(br 90
(br 130
(k 6 13 0x47cd528ccb2951527cb49aa65c4c3a93a519caa10a8ba4c3354a127cab9ec3c9f97acd21e4fa32508a54851f464a165b443552e5e9970d)
(br 114
(k 4 9 0x11d4347492a4dc3cd527ca129509)
(br 132
(k 6 15 0x39cd5274cd32c18c932852e7499a659326acac9f15765a944fa8c749ce96a3a52932534d12c6324d99a4f9ab0f157659ce255d24da2a5193eab)
(k 7 18 0x9539ce33744ccd32c65cf452a5e559969cc645e91643e3255d964c9ce9b27c658a527d278ca8cd50cb969aa4d9424f9466889b164a327ca134642e91d26a936689965891d6086088a3b9ce66a549712a993444c8ee99a6c9d27cd512e4d9d2739a24f93a58996a18791d27ce95189347c3d21ee932c99454cd39ca327d570d))))
(br 128
(br 101
(k 5 15 0x5351aa53a433c3d1926c528f29d07787a7d092ceab284aba5ea3434c1)
(br 132
(k 5 12 0x47495464999358ea3274932a5434ab9d30f1aa8ea324e8e73562ac333486b44e5)
(br 102
(k 5 13 0x25c27b1987a42232954fa3a88a1a5ea2ad511a55a2250a1aa3232d1)
(br 82
(k 6 13 0x21ed53a4e74751934423c993462a1fc8d2463a25c933a4d18788ab4632c11d28c93a4caf487a7c11a5eccc996093aab23a87c14a3)
(br 85
(k 5 13 0x11112e48942499468d11a95a424994d245214663a4da2612a4dccdd288a1a4e946bd)
(br 81
(k 4 7 0x11943450a3272a1ac12749f)
(br 134
(k 5 11 0x4bd3320abd30461a4272a0a55d2e4d9a25355d25d3a4fc3c4b4e7475056193aa1)
(k 7 19 0x2f4a6c14739a29712182a6460a42829ab1911939512235829b1054451220a6aa42499a29761a74265ce82a324151930c97395aa4151911ac14dc546aa3a74a5a8ca7c88a424cd820e61cdaa609168d20a93244a8c845551e43916488f273c44973a532256c18c844ba51124d19305361228911a4ba26c34e905275a24fc3c99a3a8c90539d86a1))))))))
(br 114
(k 7 17 0x44d1ec327c4ea42234615286f8f93e8ea2a14ae95ec148e92a96a849ba523a63a88a1a8a823d1199ba57a4faac50a225ea8c182e930d1a1d2909264c9aac14b84bb061a1d2c124d0d4d8e91aa48a425297ac34e8c15593e2652712ac32f4d527d622824bc9c9b50a230f12e4461f09)
(br 88
(br 132
(k 6 16 0x339c4464ce489569519a74b449923a9b39c5ad5739d2e4a9a2749370f27c74a847492a60c44a332c27f193aa1e4f93a519a2a5)
(k 7 19 0x182479a288b9c49dfa30ce988a42498d18ea5c990714792a4caac8e91160a6c4ba229d27c7389ca5dfa66a324e9ab130cd26d2e74a8423d2e5e982748c13a622182bd4d93a4f86d3044a93273a6c9f558973a5430f1364ca8c46b2c143198e93a4f9ce273130ea489266ac74a339c60a4e468c349c8d2463a499ce6ac3c9f2744fb35faa52224f93a6186acb499c3d830d))
(br 85
(br 134
(k 5 14 0x5ecb4992750532ce733423499424e748c549f2af13182a11825e9a30f1ce66a0aa3)
(br 135
(k 6 18 0x74a0a73c452124c18527484935e9971d3349725274a6449d7a6692f1912e73a6c66a74465824cccb47c549f0c24c99a8c93a659a2a513f669364e996a12564ae324d8cb5093f09)
(br 81
(k 5 8 0x65c7449e3b0924e45a77193342f6aa4c9199ca3b1527c7493b11)
(br 136
(k 5 9 0xd12328925c60a6465a6ce713282a568eb349ba1282a7b1512a659369f)
(k 7 17 0x1211fa909968fc4c498e732d1e48a4266a3f1d1d266a5c89982990e7235fa82a423a5054aa3e4b83abf49119673c151f8ea27191332557a659ce4ba329b0a539da26592e66a747391e8290523493d48c12351f24d05aa8c19ca3a3352e4c899cdc97464e74dc544a91565a7c4c9361bc9926d966693ea106099a9aa42499a32795871334cb47e3a3f505334e9508c139d3232d3a4d8e78a93f09)))))
(br 132
(br 82
(k 6 13 0x12739cad99a65c74d524e97264a19964b94d9fc6465a746ac546a9969f1961978f959aa126489a29532e323553a3a53f0f1124a996a3)
(k 7 19 0x12b1d227f1995a3a909a22563ec10b6cd12260a646ac548ca6c6aa3e4d9a274a744b99a8a9369f32c9591a32cd14e9364c99a415d232d3ea119a4d8993a489304d54a997110cb93a2a6aa0a1826593688a25158e93ea312b39ce6499a28293e8ca3a6a93a88868a541ce977e9aa9d22248a429927c4652e4fa85867499611644a3d5739cd11aa99484932849b4444492a075aa68a232732d830f))
(br 134
(k 7 18 0xe71228e99a68a5c991ce6ac4c99a6c4ba744b8d125c9948c548c8d54759a4da7ccb1ce4b4e74858793a26999a24e9d24c92d39d3e4d996a129a5e997052328299a73a8c739863451e6a951484d14c93a829367493e6589744c9392e89cccd1186659a2355229926d8224e4ba27333449f274e926d0532d430f)
(br 101
(k 7 14 0x11920a88a2426f2b8cb044166e1d2a193a231d20a9914a9d26c48b544755782c5420a7ecdd16416ae9f44c489418e9aa8a9361bd3ea313248a4288ab6899138a927609aa30cc123c9d116e9414994549f3454b0f)
(br 135
(br 82
(k 6 12 0x12730c28b349924cbd39c9d07391e49b04a18e9aae9095608894c9228e8c16888f4b9ab1527c7493f05)
(k 7 20 0xd107d23d2a49a3afd0e70951fda78acf4fa06ccdcd51e4883eb464249a643441f48768a659a1a2992462249a3a97354345fa888914bc64345fa88a4249a6c448fd24d2e4d9aa9d0932652126d1944ba47e9268e9aa8c8594d5196693674a7c9a91a94a4e2362274a3a909264d85d2252922d1d44468c9c46926972649b7e88f6ab04449aa608992252922cadc9c914752e4f93a4d897354d1264cd829d2a1))
(br 81
(k 5 11 0x3346697b1d112978b1a3afd484cda0c6460a6c4c9aa232e79ca3b1508b60a7a4e9d31112a9f)
(br 136
(k 6 12 0x2351323cd10bd8c9a282a2458d133452160a5c5e9829917a9d232829ce9b1a28cb347391d9e9ab151fa749aa2549d669369f)
(br 80
(k 6 18 0x244cd2666888e92f3a9229491a45a0b1912f13345864acd1668913453a4c936fd0fd8c9aa8e88f8f9824d93ae91d27e92e459a24aa3e4c88e932fd669369f)
(br 137
(k 6 9 0x4cccd17a66c1466a5c6697a8f88d73a651923274a4249a3e60a6c9f98666a74738d14b9aa8c8d13553aa5)
(k 7 15 0x68a72bd0939cd2a12933b04cda08979c88f24c52a5c8d489a2fd1aa908ce48a3e23cd17ec744893f8c9322f491749aa484cd4bc1433926255194491960a6c908d124cc38e99a9d04a63246a3a917384891b1947d4a23c8d55539474d17e93230c61a445ec760a6ac54475fa8a9aa3a53213d4bd3252bf4d54749d669369f))))))))))))))))))))))))
(br 94
(br 90
(br 96
(k 3 7 0xe942d0328cb1324d5)
(br 112
(k 4 6 0x2668197622ca997c549d)
(br 104
(k 4 8 0x20a58a1a8b93a73a9d0b)
(br 133
(k 4 10 0x2428ca3e4aa3a7396289afce5)
(br 78
(k 5 9 0x8ea0a891d261b9cc91465f992a72625594e51993031d264c34b1)
(k 7 19 0x20a8b04aa06893f962bb324a326251aac989d266a94449466499aa920a5889aa0b19234e50d249c5cb1254e7749192ed4622d394751749c3e90a8b9528d24c254e79c9aa49a3aa38a874cbe2623aa33a51726c5192a4da2674b9d052c61a5291539592434e72351724ce52c556a70e52551da68e9436624762a1529987881986e939562bf))))))
(br 83
(br 88
(k 5 9 0x749728b2647e9c26aa66519ce2ac9b3f4e72a4d136cc4c3)
(br 81
(k 7 18 0xc92e4e9394d510e45a5293a2e4691e9085f21c99486228e88b20d1121c994850d4d88f4e428a0c49d0d709528d21a81993212727ea549327e86a6e323f5394351d26c4591a479928e99a51738d5235192551d325112729b82850e73052b57240521474c972c549d)
(br 112
(k 3 5 0x81a3c9a976ad3f4bf)
(br 78
(k 5 11 0x1b4a5434cd324e799a2c73a0a5c99a3a511344ab3694a64a1b0320a4aa3a88a1a68bf4c3)
(br 126
(k 7 20 0x19b1d25444a23051315d9169490e6688d478cd4a987191374460a6a88b8c92a4993261a6c4fcd28890e4c487335164691947926618bb4a88b21d292549330d364cc548288f254c38c9368ac4c8293144e324d9328a99aa51764599a478989763ca248b4a4cd23e3a1133123ca58a9324db9c22d764d9d22ec8b24c8d23ce930c9b8ca270d11274a264c9367299aa915243986bf1165d9d2529a2ad)
(br 95
(k 6 18 0x1aa56a5280c548ac75174351339cc90e798843a53378889aaaaad9093193a26499924aa3a4c8e9326328b88ca2e1a82c0cc3)
(br 129
(k 6 10 0x991318cc444292a52932e9094c65179fa230515a8299ac920a64b9473a32669d282c348c972464994466a72a0a324872e4698b99aa9)
(br 114
(k 5 14 0x4c49f94a64c14ab24d1d4549b1154699249aa48292654ae4c3256909d249a3a4db54ad)
(k 7 19 0x4cd2124c953a44299a8a94a2624290e8d4152149c95474e95dc6490936ab0b924d633ca9a98a2a66c442332f4c642528225764590a8e93247b562a5593689972e70ab4748f45d76354e973a2682c344860a49d018c9334d844a7249932d54462a3a48324f198b92f89aa45d866a349b4148f88b2473926899565c9aa9091d21ca526d13354b9436660fa4392a869571529576ad)))))))))
(br 88
(k 7 20 0xbb344d51764e9aa51bf50d1226093a6a946859dcb91aa2ac9944cb6569a27397621a8b2ed172748c94685c44d539461a224892a4c93672a266a93a859ce7ec3c519368593a729aa86c0c7e92a4d93a85b85828f156708e199927394b94749939d1942d134888d2452139d1338552394ab1868e9328995673a326abf50b2a4e136afccd)
(br 112
(k 7 16 0x11128cbb22a55b144ccc545e1a52ab44654655a3c4c55abf0b9335170b08f2fd112550b568ab22e85a1d47010c91122b50a47a4289a3ebf2accd889155194aa90a91bd0e0cead24493254a940d0b28ccd45bf4379168c91e7e97255a6c51a16479729d)
(br 95
(br 133
(k 6 14 0x39c9523cb94851d3249bc3d1345ab490a3261992174da44898a325ca2264c3d038aa26a943426ea9484939899301)
(br 126
(k 6 13 0x1370e74750d98886a462b33206899ca30848cc50d23d1324d16262499224a91e8b4c9d2ad1167492d26a62c3ce7466625d499a2e2a89aa48aa2672b0cd5)
(br 128
(k 6 12 0x4c49797273c54d511e559d24aa3a8bab454a3a739324e95682b250d1112649130d195495686a266a84aa5e6a9569097289cd55b0f)
(br 130
(k 3 5 0x10f32455a3e72c54d5)
(br 84
(k 6 18 0x464c31b488a325592f4ad1f45cab72a249788f225292e4c347e224ca42559ce8cc544560713042a34914acc54a48f49c47c5e223a4c5909864ca321a5564ea270f)
(k 7 20 0xc9264ab2e44d68693d6c8191d324ab11b334593a73cc410f433151781a4e4991e8fa426488b4c88b23c994a91147cc52071d39d568cc549a9ce25f3181c4c21e668b9924c9d21d273a2d570d1d2559aa5c84c992ad464abad855a449d25f0d9889323d2132499254ab4662a2b4ab89c3cc3))))))
(br 81
(br 128
(k 6 14 0x23c8ab9cb9464e92724ca74cd2868c993051ce4da3285a944645f454e947aec2e62a7494a8ca2e5daa4e514a4a97739e728893a8699245d82ab23a909265d95252a2e85a226a9caad)
(br 92
(k 3 6 0x14b052b4ab42ce7)
(br 130
(k 4 7 0x8739d1912a9b334e5272729d26499aa5)
(br 86
(k 6 16 0x4791a4aa3a909373312ae943417d0f171d2a92a65d9d247c4421ce7434de21ae745bf464c2cd511a7ea6ee5)
(k 7 14 0x12114a4762e5dc649905f4798a8c9cf0d3348e8a4a550d475ce8c8c58bc548a9194d93a6691f1122a6aa1a5da3262bf4272e9435824754a2662a265fa66c2c8c9d2888648fa5da3e2e354c57e99aa910ee5177478fd3954a12b39474e58a93a4659247622454e939e1a234e524d1540ce744582ab)))))
(br 92
(k 4 10 0x3a4c308d26ca539d5a454c5889ca87334d5)
(br 126
(k 7 19 0x43d1e4d9324eb9d1342ce52a511434d510e43d1930d52869cabb34426a69236666899a4984599ae78e88d24cbb3463255c68a1ce74d8e74e8d111a8f314932949526e2a11a878995721e2221c4cd0e8d39e1a1128b54aac459827490e23c9947513314a5879ca4c4954a49326f1547433a6ce5445134355685ab449a223a4c544666245861cea55d9aa6051140d193a55221c9930ca972889669a305)
(br 128
(k 7 19 0x60906999152248ca1ce55da9450cd246a3290992498e78e9368987f21c46a3c9526dd221e2223ac14449526cc94550586aac748be449113255661aa50b156cd3547394a7286f21c9148493474a526cc91ce5da42499d28e93664c351155a16ad)
(br 114
(k 5 10 0x74aec82a224d8c18a97654aad0b08d55ab4529825688b2225da0a8d55a1687)
(br 130
(k 6 13 0x13f445d2ab1d24ad1f44d174657661aa46ab34445128ab448ba3e4a98622d1f464952a4bb40a942ed11464c555c34c9)
(br 86
(k 6 17 0x1a28ba27571112369a7490e8f067245032550d3a50ee708f3488f469928e93589a4249a3e234e74a86091e73c0d36629217488f11e8d25517484931cf1f32447c749b3161a21d1d88aad0b)
(k 7 17 0xe91824cdd266b9c9d2a511434d508b748e9438890fa3250398c5462c851f295191114794b1711747c4cc354a1a68aec3262e49a06122909364ea268d43849976874648f26ca58a83b9768f2349524d1f10e49c8411e62c3d1f2ed4b1d08943c3443e669b10e9d748878888d444c95499aab)))))))))))))
(br 92
(br 88
(k 6 19 0x4fa84e71cf093951744cad43d0b0e74f95a72aec73b0c36aace11c27a90f40ce198b2c72916659212849f4661e4ea16899ce53a06619c2bf0da56b3466b4414e84afce742c9f6a98711)
(br 133
(k 7 18 0x93084c0cc3659d25a98a9f18a74b9c454e727ce95a9aabf1aa739a29fc045a903749aa61a02f513ee52822fd8280a22e10cd2fe6e72ab51316a66b0650a524e8cd58d0e4f89d40dd2464cb888b5355ea3d4e95489f728e732d5a1cf3f80887305c22d4c13962aa3)
(br 112
(k 7 16 0x5db150545c65a7c4aafc8ba4e5fbd49397ea12d493a7260a228b94232c8b2249691644c845dc64954453ea31564f97e5a9430f20a4f95621ca151842a1c9f2551328e22a90b52fdeaad0cb26ca15187d45c9f44c9528ccb8895b0111945c9f44cab2d4ad3d4a129576a714289a1e5495a81982206c54f94e9d)
(br 86
(br 79
(k 6 16 0x19c8723ab54fca5222a332c4d89b404bf5493a282c190f15484d1474a6c449d45c3c2351665946ab08aa349d9994aa716a52b9421d164a93a8e9565196a539ca529cf031cecd)
(br 122
(k 5 13 0x45a265497715274469d2870bb46a9ca1c0465a02a533480b54e5)
(br 128
(k 6 16 0xe71bce5061549ce8e9264a93a7290f1522339e26bf32ca32949a9ca8aa6e739a2a70bf48513469364ccbb8e9ca7399651aaccd)
(br 114
(k 4 11 0x10e49a0697a2e89a3ebf21ea528c4d94721)
(br 85
(k 6 12 0xbb45a3e4aa2665a344699a87087a2d1a8ea3e659ce11b1543c44a19cee92d4a188d49c5dc74cd4849b889d2a7)
(k 7 19 0x1128b44e0614145a428d5489ea624192689b552224e91485138ea3e4aafc8e93a81ba44489ea54934a5274862a8ea3e5fd524e9ce68c44444b573a8c4988b45ccb255139a889c54e95493a1524892689afc9b17ed52750e73c3ca52224449b274d12d63a4c446a5f3734449a2e1c52111697c448321527244934751746afe2a3a51d2228bafc9d39e2652a9c5a9cecd))))))
(br 81
(br 128
(k 6 16 0x4751923a9b45c9d143245174e4952a60a7ac54e52843ca327393b1113b7393a509cb0903566aac43b04cb)
(br 115
(k 6 14 0x96a0b2120b1f24e950e31d464449224aa3e9b23a9d2428e9224aa3e48519475035d93a9f11d60942ab18223f0940ce93f93654a0b111124ea62a726e84956cd)
(k 7 19 0x3350526f1916a9d0679bc55110a582ba42069ea3e8cc54e92949f116e52a60a5084e62e8388a1c2a4e99086f99a4e488878b9ea50a22233153d4a140c9d4459aa714e5049f5a942888e927274a1c9f2851182aec66874d5e0a509571dc6f4f8e94449b2849d53c24595313a4d21527ab14439eacd2d4e53a53eab142c1)))
(br 122
(k 6 14 0x48481c651f25490a06e9454ab32c32e724f98a8707f6a986a723a448a78c852a1c9f2551d354ab74aec35576659038aafc528bf29516909970114e6193e8193a5497ee5)
(br 114
(k 7 21 0x2fc878ee4de2a43d314be5a439229097e8492a8f8b7c3dd29f17f1310f4593e4e98aa113a21e52c54932851d3a53f0317e2d53e61a0abb11626e93a131d5a9428992661a0a4d9058b89093e4dd049b9371d24cc34150317f172744ec4dd2a713a5385d6aa2a62aa45285521cb560aac4d5168797629c9f43c9d74a12559822ed7e2849124c9526c9f2755301)
(br 95
(br 85
(k 3 4 0x23a85224e9)
(br 128
(k 6 17 0x989d28d0909128990e8d465aa8b9d2bb27412249a231525505469d29f3048293a84a8482aa49894260b9c8a982cb)
(k 7 19 0x2342d51141495245aa74aed0312d464849194bd2da0a4248d8d1d24daa4ac544bd168492a8ea62cb23a82a7460a1282a26a113ac3088a128ea2cbb2449524daa7493a42542898894560b0f22274922939332260a0c648a4282b548d8e9428b84d5133345d168188ca3a82a2e25e43a4284ccd1745926d58a89accd0389986a708982996818b58a8bb899863a43e94274c149d44e1ea9)))
(br 128
(k 7 17 0x10f0fe43d1a9092a8c882c3c953a5866893a9f0999ed053a50e23282b54e9474c33453ebb09cb553e5da2e4ea841849b4553e4ad1d4554a8b93a50c242662ee3287a2250b553ecd045a2ebb6a882a343ca2e662671124d21294a1c662a1fcaa9164d9871927612212e92754268a9c39c9326d1944e0a6693e4649b44c9d428a774aa4748533054a66aaccb)
(br 96
(k 6 12 0x12d0ab529231d2549d10f8e92a8c93b094448f92ad5345031564e8bb2766a658ab32c55996a58a9156a9a287)
(br 93
(br 104
(k 3 7 0x4fa068ca2705214ab)
(k 7 16 0x21d1d45c818508c694956e78eba439d3e66a2a55a2e89c4411689b54a12ad03475d227cab45e230f10e8e8a8ac2e74553e61850a95d213173a7cc388c241164fc64914769a4f5313352147509263198a88ed05d2819194851340d152ae22a70e7439861bd034cd09116a92ff19254a0b351d30d3e1168ba1ce744e227490321d4a1128aa26b7c64a9206464e73ea27113a4a12954f05))
(br 85
(k 5 10 0x40cc527ca92d439d4ae9053659d3110a544dd25099a65c3ca720a8493e5296ad1)
(br 129
(k 6 17 0xc51d33f82a225557343c83282529aa8d11a9147c93254c54762a1aa65c154220e124c452a32d55aa7c8a9d2a7)
(br 132
(k 6 17 0x24422c95a549b30e1e8fa328e96a8a942689969f133878e961942e71ce22d3e62a2e4ea2a68a94459cea7)
(br 83
(k 5 11 0x3a44bc9320c8d24517106469525093f216a84749b5a942529054fb551199a2ce7)
(k 7 21 0xb539ccd344d524c143829064891a90c54a13a49d4bc2af052866f333453e65a2c989364288ea2266a0ad531474a224ea4c88a546aa851926c2623e8fe4991288a0a41a5e8b2451d6a9371522282967ab92a50b0c4eb453e26ca9344e91364ea2233a2ca14bc9bcad970f07521c7f4f8e745c9d7490f45c9d32e0a43da2a5))))))))))))))))
(br 128
(br 104
(k 6 13 0x434a521ec32ec4ea1acd3228ea2686887cd5764f99aad1325d956a921f0b15287a32869191634365687a328d335770510f52a1a859770913e84a16cb)
(br 96
(br 81
(k 7 19 0x9accce511256c8499c74859caa5216994644a912489ca6a9162168790a3a4ca329b23286c5c2549999a729d14a739173952abb23a8bba425d364e9328ba32859cb1113f8e9124a9762ee3225d3642cbb4c9424ea2f091927394a56aaccb)
(br 101
(k 1 1 0x115)
(br 85
(k 6 15 0x9b22625cbb9993aa522ee50e521d2e4ce5a50d924997e899ce8cc54969764e9cb0d21a5b49da69930f266869764de2e49936234c926d5a4ec444b9366484da2b1d43d4b09)
(k 7 16 0x4e8aa489d21ce89cd6667c91d464c93a4e75da8444cc96552e7393a8b89aa568b91a489323b0aa8f39c73ba4e5998e71aa50915729d2955da94508a13549523d2b274e92449922d0f29a50aed4b090872549d44e1e11673a36be859f21ec8f44ce50de474e945a2e72cd576ad))))
(br 81
(k 7 18 0x97264988d53351e90a3a4c622708a1cde2e4e8e125d4a858e750a1a55ab50923a9a9c22432f8c9338b899474f9739ca464e71327c9cf39508e114da8b34994651739622235193849552905294a14651727cf554917434f9284e74cc99c45562a4a53355a46499396124ccad74aeccb)
(br 101
(k 4 8 0x11722e50afc8ba9eab42c8bb348bab484a16e9)
(br 102
(k 7 15 0x434a546453c4c4fa270f266466428e9332454a4f89f87a1abb14e14e9f5d98d215564ce264ce1b1107d3d485a192145d1d3d5154591d4be7e87942529aa4ac8945ca75dab461c2c99a1a85844a94954357709)
(br 112
(k 5 10 0x2ed0b17f110973e65a87a1645deaad21a3d50f56aac5457e11e89a1e55aed1a4ec1509)
(br 86
(br 85
(k 5 9 0x389154355f46aec9f93f3d536c928464a945f9930f)
(br 133
(k 3 4 0x2fca5434e5)
(br 83
(k 6 17 0x4741f48b99b24bf3a49092a89a664ca6d1708b99a742fd133a48f24495117172749926c5faa6671117e9fa7c7393e74c3444d9226c9939e6674a945d9eae5)
(br 82
(k 2 2 0x234c9)
(br 135
(k 6 10 0x254a111e90943353249d3a447a424353a50a26bf17e3253e9092e4d9264aaa44c52f25ed527497485139aa1ae5)
(k 7 17 0x2a62a8e9129091e509ce86a2c9d0a1a6d164792a8e93b3f11a4a942489ea3d5328b9154849547513435121bd354bce91579aa3a8985374c5c54a7c749ce429131126b0d45afc43a5a32f334bc85255ce909ea899d28e8f544c8d4b889a2cd512f215164aa348f226f91ce72a651d88839623334762e50a1abb))))))
(br 85
(k 5 11 0x1214749743d0d112bf1928689d13a5f976c999889274933248baed1926ce787c44f5)
(br 132
(k 6 18 0x2652123c9130d17474e5256545064593e439ce9092b4a85fb24e7484934ca3a4e9ca8c936a709724c9f8787b45c8b90e959228925497264e55da950b0e535576858e73954a2fd4ee9)
(br 84
(k 7 17 0x12a99284254814c4a1484912649b749f24fccc4b48a91245a2623d1b114660a235ca50aec245d290a3225d1944cc34a88759c8512a8f30c9705923c854ae1e5dba5ca30d050aa4c9933339d3a08945986e532473a75194f9f250afc4cce98292f8a8e54649b3249d4f942a742cf5)
(br 133
(k 2 2 0x2fd3f)
(br 83
(k 7 18 0x2ec9f93539e268e91d4b848592bb2fe2e8c936414bf2948b39d3f4e89b7c861a952124d053943694382a425f922739267ca64485052fd771926e2a5351d454485771926cf94f93f50b5464844a75132ecbf99c444d5218e936829052fd3f8b93a88ba49ca6a6495544c5db249d1864ea849f3e6670d)
(k 7 15 0x4b9393265689b550513a8a9f21da1e4bce93951e4f9cf3311916491879ca829d28a88744897a344554b3522b1912e4892a47a0a90a5e74c3d3e0a54766ae95084ca2a86b2622485eabb1227a91943592749ca3a411a4fa246ad366b3313546495415aa5d9d30f3e542bf)))))))))))))
(br 130
(br 83
(br 101
(k 4 13 0x11d534a5192a13a433a7cfd424a3334e13450d)
(br 81
(k 6 11 0x21a434e766ce4e916a4c8fd509398b91d74a227294d868a1264fd394e95487e9d33b23a50a233d435cebb)
(br 112
(k 4 9 0x11945d1312e8aa12cd274a922afd2d4f5)
(br 122
(k 5 9 0x4a5172748b9533323a5099a868a94749f434e95d97e1764ccfe42d5)
(br 90
(k 6 14 0x23245a1a5faec9b3449d27ca939c46a4249a265491939d2124d13454fa4d8e94f93a50d6f4759a12e7497666a273339e1a4fd42d5)
(br 100
(k 5 8 0x7f4651321a3fa6c5daa5154248c936558894fa2a72a1311)
(br 95
(k 6 10 0x2551281a7425e662433340c9945e9aa120644517a69cf0d08528487265fa74a2e234e5274a1484994faa454912c3)
(k 7 14 0x2424d92a8ea2a529428b8fd264a54e9354ae12738d5484e947448a949d23a9094a68a6a2dc5ccd11e274a52ca850d1d27ea2266a2b0999a5c334992adfa748b7986fd3a5034f8e972919264e544ce71ca4cba5421d24ab44d5396220fa852651523289932e9528954749f30cab45ce52861a4552b1071322290c6473a7c4d521264e541c5ca13a552bb))))))))
(br 81
(br 78
(k 2 3 0xa52d4e7)
(br 115
(k 3 6 0x8f9113552a50aed0d)
(br 93
(k 6 19 0x62c55214e4e9474e512e994644392e9cc5cb505f4b9199c91974a7c74a84a69d204248b14975367a8c9cb111d28b96a64a9445c433969b0d22e6491e4f96a50aa44195228672e112efd)
(k 7 21 0xc0c44d52248aca44ba3cf51932124c953349b2951932c6aa225299317284434a138486b24a540e72629d24e4a5334d54f996b52ca65a3a55cf521ce9628e95a862a25150cb9bc653e50896a5246a424de3e4999a65a328bb16223a4cb1969f0cd64c44e12855229a973a4cb86aac264ab2a50927d6a52b94b1942658cd2648f20d1d284a532d56fd))))
(br 84
(br 112
(k 4 7 0x103274a527afd20711334b5)
(br 114
(k 6 14 0x9b4a48b24d0f2644b956619128f9412adfabf099c7d0e8b986bb45474a7c7e917ad976a1142c91aa3d92e8793a4dc4411250afcbb294ab74992b5)
(br 93
(k 7 17 0x64a3c9d88acf513354e9aba1c4c92a43a4247c8988c5cb527cc3284629225aa3e4549947cb54a87d2ad3e61942e727a909325a9864cd2b889424b503345d30f23e4a95643a265a986a522a9d9d295a326185f30d3e21d1130e265091540d1930daafd08f30c9f6a942f5)
(br 100
(k 6 15 0x9b3349d254993d52e25e66c344c07645cf66666c44cb19632c8f267031ab132649b2752a509561649b2853e66c3c6aad4a5)
(br 95
(k 6 14 0x47cfdb89ea9f0889fb2b27d15449ea45a07330857498a4ad1e3148b2ac8d48a42444cb23d2a899323a5215a93a4b5694549d32d8123d03484992d53e3a49d13a5a93e55a4262d6d430f)
(br 122
(k 3 5 0x9f30c45d8689b54cb)
(br 90
(k 5 10 0x4ad1f15695265034648f92a8ca06a145c959264ca2a878cd4fa2673b54cb)
(br 97
(k 7 21 0x88c3c3561e455a244a524591a20d229090f4552a529d28c8e94d8c5224a1a348b25491484a54662e48493335112953a26d1529e7d272e9446269721e969379093d8aa3e529d28c9369f04ae2666afefd3a519345174ba84cb)
(k 6 16 0xfa4999a43e569093a8f9aa1114ba1f2b47c9b4ca323f6061aa7e9ce87937331aa7e90673cdd1f464bac0e2a658d132d429f22274a2e4e99608688bf468ba51932e5623d1f3f4cb464e94f942ab)))))))))
(br 112
(k 5 10 0x4cc6490987a1a13e42ccc95c3e227eaac4f8a17eaec529928cbd4b5)
(br 122
(k 6 15 0x8f30e66a52fc5f9565da3aa122e47c9599a645f98a8bc646192a9b1765fc344ca1a8c94a469264da2e5597eb517e9d0c51765fc7e069f2062451f2548699274a651d5db545296a5f9aacb)
(br 93
(br 126
(k 6 15 0x1328198b4d39c2a69795a325f9429f0d14aa3a336121ce69245092550f4ca324ad194f97e50aace509795a324651d30d3e72a26a51224aa0684932669cad5)
(br 104
(k 5 9 0x2ac87a7d1d30c8e93287a850d2568fa4289a1a5066a8c91f435354653f11)
(k 7 18 0x8fa268ea948192a3945b39d2ea12568f8e747e3a5f9ca4ca7c474ab27d0362c3c72c3412e7491294a1a5fa3c34a65134658a72992314cd15b7397c47c9143495d05034258a950952ad8a66a068aa5c4bb0d1943c8fa3281ba4e54fc4488a4274a122263e81a3a47c95474cd426a22128eb15113363227a8ca428eb162a879cad51194491f46444a95132568994a86a070f2add2b5)))
(br 100
(k 6 10 0xa527452aad0d13e8697f0f2128a98a658c532c99395193353f1110347d0d2658a8c9ca43d13464cbadb548c9124ea2687996b5)
(br 90
(k 7 19 0x45c854a48b424e725672ccd19132bf2ac4bb149d3449fa7c40d1a4c92b435034f9564d9ca226264ec3c96a2e73a665fa1e6893aa12667290f2ad176893aa50e99990d24d19455124ea26475132653343d7e669511fd1944c9b3950f50b544561ecb)
(br 106
(k 6 10 0x474993950d25c90a3e8e9ca7eccca7aa290a1a65a2e4c9d30f097459ce8985932d5148493264e944e1f5b)
(br 95
(k 6 12 0x9d1fa8ea1a4b8974749930cfd9992d4749940ccb3a509879034658a5587e8764ca5c9f1292751d264cb7e98a4ce2655c3eb6a1)
(k 7 17 0x45d2b32e1e7f11d7ea5c4a5fa4a996991034bc6425cfe9b2064ad194bc4452936669969d10f3f4fe0cefd4b89e92a65c3d328c89746537151123352e3363a2349d2253265a324d8978aa7c112fd4b8974c9361fc9940d1973a2239ccd26ccb4ec4c23a7f2751332dfaa125665c344aa12459367391d225292848f47c9b1224c9ce8b396662564bc3c99a1e72c7489c549b46417a7c9d7e996c3)))))))))))
(br 85
(br 84
(br 135
(k 7 19 0xba99345191327e936909268ca2f1122233b2c9593125c89466224e9969f09988b247eaeca10a54651332d1762942e90cd7eac465ad4a499a5896ae10c5989926589132e2a70962bf0c922c9927e228a9425296ae5)
(br 114
(k 6 16 0x266499164c92e4dc44339d225e5b1310e58936a0a75152229f22ea1294c91f2889627e942a31f2b5)
(br 95
(k 5 15 0x22421d8b1112b5da069396222e2a74a324e942fd177131fae113ac90b6cb)
(k 7 18 0x13346499cac4e932c924e8ca42898c98b95b45d29465132150ebb13e68a4ecb284b504aa4249a3e6593e4c9f3398a84cb14f939e2250a8c7c8992d596f512a4e8f55d96a50b8427d9673a2268ac49699a8c9ea346c64e9429589922c22d0e47927689c3113d51922a7aa329f44ca15d8cd58996fd0f52c5766591926c9d4f8a56894226e2222c65c4dfae9))))
(br 135
(br 95
(br 112
(k 5 16 0x15a45a1a5da3442a452124ccb25460996889929946446a33151769f1fa8cac4a1)
(br 132
(k 5 13 0x8d2452124ccb2551d182489969926295c64c9122499ca4a9924ca749f24e43962a1)
(k 7 21 0xfd22430622449fa8d10e48a3c8ba4c459272112264ac49532c4a96256922649969946422495325164ca747ea426592a8e9322653b0d1928ca1a1168d3250f15132589ca8ca3a22c91464b12762265a7c4c66eabc4c32c8f464952b49f44d2258a844693247a426492a45e3a8c9338a9175093e89aec7ea3a4c50e4452290899bf5628c9552253265889464cb8693e50976e9)))
(br 114
(k 7 18 0x8524411e5f609929092a87064a3d8262a5c48992991fa609929092688a1a4ca6c10f33264936092a64c4c349114cd13434c943a74b6a5a8690d24cc9a693188c5481a2a4ba1a4dd929f09988a269093e8aa1a17cc521c26a3c55e6e86c552144c9b60ab4609d24e962a111d4549b26582a509b294ad6093eb5)
(br 100
(k 6 15 0x3848aa1a8c9325a942c1314cb1c265a7cbb3344593266a326586919693e362f1113e27ce1aba2266c2488a1a89942b1)
(br 88
(k 6 16 0x692749b15a8f39d1926486b34cb27c939ce4f95789a2ebb2849393523dfa8b99a74c445259a369824d9964f9430921a6099666ad45692a4ca323351926d1e2ed3e5a942e1)
(br 90
(k 6 15 0x8d0d1339763a495384ee6907517e2a4a9c28ca6cab9771740c7495a53d36e71d270a7c4d9d2a518252c2486b34cb)
(br 112
(k 6 14 0x2ec8f06f6299a4aa5c6291e992330908ca1b4d4458a9b06299d2e9d32c26519426225da7c658849fa5db04cba0a94a111e66a228692a43532265365094a4f996ad)
(br 132
(k 6 14 0x13343b144351295334334e24a8cd5263a9718a60a644d657192669b12a439ce9d256cb11e8ca3a8697665a7c21c9b6097666a843f52a60996a5)
(br 93
(k 7 16 0x872451a62a3a66bf446a423f67a869cf1521a45e2a99464ab90f130ea39e3a4cba466a7c4a95a66a844ba328b942a52ae46887335154a48b479229092b4aa3a39d278c8c5484ad244cd255327493f11)
(br 82
(k 6 13 0x2920ca1a0a524aa264e95a9912e7ea32e913624e469225f44c9d3a5197e88f0d1265193f4c29b8ab0453d82cb)
(br 136
(k 6 15 0x10e669128d23d2124c950a69d10a4692a34a65190994666e9b1261351e4b846cdd0e48a4224632245320874a51968933374d89b39d174eb04cb0569fa4a91ed10ad3a4d29926ccb4658a9f)
(k 7 18 0xd121c4a92694932869ce9b274818be4387391a47c752940c9924c9546536e918a10e972452715598a3481a268f24dfa10e8d18b1d2752122e7ea4e1a4352124532246322351d2452124d19265362350d06740ce74691e87245210978ba4d191229923acaa1a46a6e2ac129e4da2acb1034749712f154658a9f2268ea1a8c996cd08726d82658cb4f99aa1)))))))))))
(br 95
(br 101
(k 6 14 0x3f47cc74994348b9ea9d12b09187304879ba3e4ca3a86a131507499e6e9f23a64a3286a2f1306f7ea1a849924e93e7490e58a848b93e849d311)
(br 112
(k 5 10 0x434abc4462c551929cc914e8cc4ca13d43f4c1446668b)
(br 126
(k 7 15 0x8b4344cd171d16256a1a28aad305229911686c6481a742650d5692a2b4c543c544ad7681a328aa7c5d93a5553781a3a4ca324de2b1308b7390e5898aa10de629322850d314da21c933150d4662af523262a3a4c93a4f9eae909f2c4a18ea2a3e4693a53a728e73d519454e986a2619c99a2cbb4651588a9c43922479d28ea324f94e5091709)
(br 116
(k 5 15 0x21c88a124396248b945dc74994647297673c3481a7444a7c48962a116244a1aa71628c98af5)
(k 7 16 0xe517645c443798b1d22299464429412c5214749572c5c60a2245a7439c935698a64a320e28b2ec8f25446b951948c54349ca3945698a48c551d2c51988a7c4e99215a49a34c922e81b151d265192069d88c4c39522a112d46a3a58a3222d3a73a2a4f8ab9cf11898bb7cc3445976649ce27a9547c9f474b1304e788c2420c932750d474852651945d0915b15232849ca9f88a9c4ccc901d16f5)))))
(br 114
(br 90
(k 4 8 0x9b27d0d3e427e5abb3245693652b0509)
(br 132
(k 4 7 0x294b1454889d250a2ac53250d)
(br 83
(k 3 6 0x45cf94551127cc9)
(br 134
(k 5 11 0x2c4f513e8a942519767ad54469ea589362c5462c5213a49526d155693e509fb2d)
(br 88
(k 5 9 0x2349526c9d3248ea5a64a2e8f1369f11a64a8ca1)
(br 81
(k 6 12 0x1eb1725a3b92f1d1129cc5446a6422c93254f92ed1aad11281a74629929f10ea13f422e627497711)
(k 7 16 0x26f1312f1d226ad226992064ba6c5d92d18a9749d038e8e910e8e9ea979092d4992a485331723a7ca6e9d22681a2e4494a22ca5226a6897a1a34f5245212649526d5b151034558a9f20621d825da8450932c91fa64853439368ea2a182afb3717226622252947493748299a491484953e49ba644ca6d5a4e9334c4e92ed3f11)))))))
(br 115
(br 90
(k 5 12 0xa3254bb26451a5aa526cb111f26e73153a46899a8a98b0d1d252a9c60a2a7c99b09)
(br 93
(k 7 18 0x2671d27a8f92a5293d45c542648b4b89922cc1469228f88b2652a265d24ce3b11464b1010a66c44e940cd299629628ca7c3f95aa10a12c4e94ca8c7ea2a4549f40d114489f40cb150c244a95a5091562c3414ed6a7)
(br 83
(k 2 2 0x25d0d)
(br 132
(k 3 6 0x3a471444912c4cd)
(k 7 22 0x8894a4ea5d5a47a424aa3ed114a4aa6493b344cbf5191433a52125519264fd81a6c4b91e4a9368f8997ea3289c5444a427ca068e84bccc4cbf51f8a9368ca7c3fa8496881b4456a4339266909268fba63a22dfa4c91f8c83fb14ad25c9d1a247a7287245214651f2662221c89a5c99a3c914849347d192662ac108d3f5274fd9ab108b25e3a8a9621de228c99aa318a09756b464e519d30d)))))
(br 116
(k 7 17 0x21a4ebf43d52b4ba0640d3ec518a58a128ba1acb1fa4392e4ca1a4e84c9fa8eb150d4fa8c26ccb40d1d4651762c4425d338ea1a504873d4fd4fc932749927c479267e93a4fa8d0362ab43f9033f582658f523c8b25c99518974e881d0612a512a589fa2550996a32344b14b5194f8c54750d2648c8d626509578888752aec56a7a8893e8c996a70d24e9a24da1a3454e25d3e25e1226d8252996b5)
(br 126
(br 88
(k 6 12 0x1f30334428516689c244d194249f13f1d3850d4b996cd2828c93e84ab698933475f250aec4dc7532ce2c1)
(br 132
(k 6 15 0x4bcac2952f1d2749b27c99434f9097958894a48b24d224da227c9327092d86b044ae4e4fa3a70a5a8c942bb23286a9cd1)
(br 96
(k 6 15 0x25c89314a514b191127c997131229918a9b0d24394a9d3850d26e346261c33526c918893723e3a1a4874ea1a65ab41124592262c4d1d446828caec4698a47976a12225d8992866e86a324e996a3)
(k 7 18 0x49c5393f3728ca5434102529f31d2552e81a1a8c850c75293d493254a52650d4d93a19b3340d0d466224553f1fd032850d4649d4f8833d452cdd1d444aaa55032850d4649d51996c5066c74aba4e4594e2b4cd4692a48a3b11a08a0a550d8c92d455c24b519264e14f84455a62a3a4a94f41464cda64cdbe50d898a75092d4654a23b414651128546bb))))
(br 88
(k 7 17 0x4341f27126d93430bb264d18692d24d2727d1d244c92324fd6d9b1111ecb2d42348f32c9f5688d6693a5096aa321a434cb669765ab843868649d034c4f9888f96596a509eaa71f288c244592693a424ea2264a3a465113253647996c1)
(br 96
(br 90
(k 6 14 0xaaa0655446cc4b1a262a4e9c24c9a4a508ea362a4e9f29b26252c5c8a9154c49945ca5346731311744a5a4c9a24dc3509)
(br 132
(k 5 11 0x11d62cb4c911d62c64aba6c43a846293aa32ed1118ad1)
(br 81
(k 6 14 0x47521a4c548a8ad3785698b1543cdc628479be671f464cb26425f36909964d4879b88f8f9764cc5ca12748e865cb55a4ec349b9964796d4b9328c97711)
(br 136
(k 6 15 0x11d24d0d32d03464b3a6c9ba0670a5a86848a5e3a11d9bccd3665ab4266649c3134ba7468846cdd2d24c9122d2932527476628f99621c9b32d033858b15)
(k 7 21 0xd144d2d13744d034b9971d1ab295032348b4855a62846ab4c5439c21852732cd1484c99884691e90a1e3e25e3a4e4c932e26235328c840f5646926709928c9964c9853628696993494853747c9925a9ba4ccb8bc548c9324d996819f21a52147d1d4b4cb568c9196874e9a30d1a26590ea1)))))
(br 93
(k 7 20 0x11d285173451522a8ba3a50cb456a665a9323853e8ca2e4cd0386942a30994b4c92252949d1f08f43a54d140d1d435196292d3251947491484a74359a3442c7418b92e4391294a4e90a068e9a270b162a2668fd5ca718a8eb45194f8874752147d1331445a4e86a427ca3b2d5688fa3a81b14cd42499282ad464a0c5d4711)
(br 132
(k 6 13 0x4b5172854349d0326cf911e207574f8671fc9926c9f3e54ec90cd45e064d9f2b53440c951a3c9733423e70a8eae9f474cb40c9b629a311)
(br 83
(k 6 14 0x5ac54e10f94849b44ce12649f274a164c0c38499455176493709b5ac54e1a184e99b3732596ad13619b1531b1d44c9b26519232899971764c446592123a89937113d4cb284f9aaa330d)
(br 90
(k 6 13 0xcd22c952349b24e949168194666c7446a06629ea4ec5c68c34e106734936669c29f0be3859a6893a4da2e34493434f98a89517c99335035194a3e470a3e8693a6899aad4fce4cb)
(br 134
(k 6 14 0x8f32c9955422d5a939972d22f191329b08532d0e9d3344e4cb56c54556669f2065699aa10f9476664c9968b91796a324e99a4662a4cd55464cb4fa8cd1)
(br 81
(k 7 14 0x484cd47462c645099a489964cc5c66a7465a2e469224e6422b5264b63e4e4cb3850319696c751e4e52e4c862d06331523e6693932ccd8e8cd32c32e873721c9ca5c9c9971d8a8c58ca7c939c26689ba7c8f47d0311246c5d8a658384bec54b89ba066499ccd18a974c8cd8c91d3353b11)
(k 7 15 0x11927d171365090e8993ac949cd1047d8e2a4d8f58e9c281894c5c9547c9b0cda0c549d3e4e1649151214b91e8fc749d44ce145e721924d99c9d2849f65ab44a88d267134849547ccd4751926ccb6289b47c9938440c8533a5ac532d5a25d3a22ccb19a8aa5a7ca568e92a81845a5647ab49d264913351f2549b64ccd3f11))))))))))))))))
(br 84
(br 135
(br 112
(k 4 9 0x15a4d93a50bf4c92d4b10cb459324e99b49)
(br 95
(br 90
(k 4 8 0x13e4aa065dcbce9284e5)
(br 133
(k 4 9 0x2648d23d1522b11464a13a4b1)
(br 116
(k 5 16 0xa6a5a9790a5690e4e93e49e062c5fae50893ea2ec52651932ca1)
(br 80
(k 2 3 0x46976fd)
(br 137
(k 4 8 0x306fd484b125c990b1254c57ea74bb)
(k 7 21 0x234c930c9115a224fa61b1430c91888c3469764591efd484b122256ab69508b2248d23d037ea43191fa5892a99112588892c48d7ea424ca74479621a58a61c5c45a3247b2c3a90294a2e658999025dc0d2f2152d30d1a32d1e56e4e6498a2348f314c948a4211a6299272cf52a45d2730c8d3f5214b88b4ca3315083628894bcad2349922c8f40dfa909628c99622262bf443a3d19484998a9769f))))))
(br 93
(k 6 15 0x21c8f4652125a68a228aa547ea42992d64451e68c5c4b656c32c49f29f1328473ad4439065a9624fa2650ba48888d22f2d4396aad)
(br 114
(k 5 14 0x11522d2732513444d545cb11064d912499336195a7494a4e9818594258a7cb5)
(k 7 19 0xcd1aa899923445f444c93ea5c215124d9929f26ecb12ea10d5254fd4551926d2e22b17658aba5c8324c41a64cb25a88b247394a65a6c499aa32dfa9d2c697a424992e52a33034f8cb8994246495294cb26e419929f26ca499266a74d1284e785b141cc9b24ccd3544591a47936499a232d33153f4a14fab412e479227ea650b354cb44d8ae90fa2658a8c94a689d23558665ad423596618cd6496ab1)))))
(br 112
(k 7 15 0x27592ad15a88aec3d4cd5a9769f2948b9264a9365285acbe2a33622a31764f94ea112d5abe4fd1ea7ea22cb25a12a9ba22fd2d62a4462e7c84565b5729cf532488a3e5accd17898fd45cb527d4265afc65a2626e89bd56a5f99b0b1764b936859468b93a529968199ab1)
(br 95
(br 126
(k 7 20 0x4dc9991281a3445a652725a45a3ccb24ec325e0e73d3d4cb30ec626f8d2249723cf532cc345c5422d76236064bc6495a7422666818449f28b3d62a506326593a61a7c19e6e4cd8611731254c3469334bd3e4e91ee52be4dc7b23d194388b4c9332353a659867ac4c89a844393e7a92e4dd320ddce4c4954e9424c4a1394f532e2661a9ce91373a4f581c2c8c8bb29cf532e267489f44e16b1)
(br 114
(k 7 23 0x30c8b4188b2050320c8543a5622d1f44a5262861c9d2e47c9747962584b14ac4499a4e4b5ea8f9771715a6192a3e4c3a0a7425d03224c598891254f51168756c544bd1f2c62223f118a92e6196a9f15a444972d65b132868b93a74a842355a7496a8b8357c986508439224a98658c44a7c5ca12d682a709740ec24e87d23d0398962c9)
(br 116
(k 6 16 0xf52c47a9ce62c6490997172749aa847a9cf0b25a95a5e42a3e8c98644a4e40d1947a2e5693a85c44a7)
(br 90
(k 5 11 0x90d8d1f39c7a9ce992852b25e9f2571322673c2cbb)
(br 88
(k 3 4 0x42c992ecc3)
(br 133
(k 3 4 0x1ec8c9ce4de2b03)
(br 83
(k 5 14 0x4c5134849f2273739d1725c4691265a52939f2909324ba2f113249897661bd4a1)
(br 80
(k 3 4 0x22e5dbd4cb)
(br 137
(k 5 12 0x5da5644a2e1f48745c89479224aa3e8cc4447b2cc3)
(br 79
(k 5 11 0x50c2ee5a95912256bb40e428fc44569314dd324b63e908ad235ce4bc551932cc3)
(k 7 23 0x25661a3e44a4e8b9033e4e74783ea648949e4223c915690349d1f4e844d34993e5034a88f47e33112328b9864b976f504bcf9459069690a7aa348f18d45ca4cb49d5a40d8a2b4969f27a9968d1968f30d22504c539e425c53330e3e15471184913d4c33152a23cf508b4855b114b845decf532d271968d1968f196954851f30cbda5d328c858c8f4b4893d51aad18a4ba447a98662a551f2ee2f15)))))))))))
(br 93
(br 104
(k 3 7 0x22dfa8a9625a93f19)
(br 88
(k 2 2 0x22e8f)
(br 126
(k 6 13 0x8b27d310892f93d4393e46987113a44f9d2459ea61c6473a840fa4591e89a0c9f3a4cea7262539d250ab4e5)
(k 7 17 0x22a899aa7cc44419f29522a7c916469338f9ea51a3c9f08923c91484ada2a9544ce94393f1922ea130cb511f40cd58a8d58894608998ccc8cc9c8d23291484226631f3e4a3438c91c4894f98650b9c4c4d540c993d62a18690916d5245031216abd632728a330c395aa838b93e1ca619328b9ea90b5626508a12d4e574921464e588a9c8a9f2749112227ccc51f112e94396a509eaad))))
(br 104
(k 6 11 0xad2d4cb40d1729c45a4e4da0640e33112324893e5aba4b104299a95ac4c527d1528632fd1162d4c530d138a9fb0b)
(br 126
(k 6 16 0x2c71526d2d3d519274e9394a11ca8ca067c942a332c4653926d2e4f8977493a50a264654e65a1672b0c739ca5099653ab429d2b42cf94b852c659a659cab1)
(br 114
(k 6 12 0xc9454e94449bc9c18b11294d56494258a7c324f92858a6aa8c7a93eb512f3551128592a713274a22ad)
(br 88
(k 6 13 0x1310a58b92e5a93e8993af516ae9222c32064bcc37a9d265a9c4f86765a26669870b19296986889cef9)
(br 116
(k 6 18 0x93c6521959220e793cae22498914c9369732c9d08945a069f16a7393a89c2c4d48b27d1f32ce761a84464529966aa7d8aa31aa4893e819cea70b551a26ad)
(br 90
(k 7 23 0xd50fa254a56498a4c9ce61a5c9ca62419399090a469ce619aa315268fa3252a7c4198a6194b171319c9326192d295194fbd425ec54f94a619aaf91cf131f2a112e19a6a917152428f94266bd51926ca54fc0c13e46cc4f5254f98a8f527e323d62e35517898714849345cf52859aa70c526cc39b897b14c928519294c34f9cf0b1166691593942cb)
(br 133
(k 5 13 0x73d0465a642348b2949526c9da69324fa4e65b0c264a13d4f91eac94f996ad)
(br 83
(k 6 17 0x4f4d58888321ccb22d2710ea32348f484953e62a10e4b9964cc562e4a5157a89792b15354cb45cf589b24274f924c991314564e89c452ec3)
(br 86
(k 6 14 0x284f913723d162352718b2147e2e509f2c91ce508439328fc44f5085335164bc8323d324448f46a427ca3e7ac54a164a7c51942cb)
(k 7 19 0x1191aa4c92a8cb24cb03dccc813e8cb051a5c8f47e6665c449b40d928ca7c10642a528fc452140d9265c5c64a7465a428f9367a8faf922ea144c4c9f249a3e8c9364cc9347d1988942e727e4dd3349ccd23499bd4953e4992743548d454f639d322524a9ec9939e4f114b92b4bc3152f334f91944cf950996c3))))))))))))))
(br 83
(br 112
(k 7 21 0x3d47aaec2363227a16e7f153d48b26e9b5a9332f176ad2744ba2b111765aa3252a7c4459a25c9f23cf52655f56c34464a52d4f597a84f9424cb3f47a87e9ea90c4d174449f5684b9264fbf51945cc95096a65afc97a2e32d9a7e9313e4cd868fd3e6125696ab1)
(br 95
(br 97
(k 6 14 0x67245213d4c9455170e931a24aaa1a2250d889d249942444914a945113433e63a8ca2a2262e7e96327)
(br 115
(k 6 10 0x2de7cc344665f152869f23a44ba47ca3a4ca324ea2b112767cc246a92b869d28ea324f93a355198aa12fd)
(br 126
(k 7 18 0x449969592731254f5126224cb93933114750d35440e624a9ea6a88d88a3a25e1a9d095445328e9aa8cc545d90e72a7c1c652b126a7a9aa2463a4f9513e49d3d61a8c962a11624f9764c93ae91aa889627c850a2258c9d1da0a324f88b4e99709)
(br 116
(k 6 13 0x214b50e532e630321a8c92220686ab6422c63a970b14452e991624c9968ec24057434b997171124ba2e8696a56a749f1224f962a10e2505034be4e8c96abb)
(br 132
(k 6 20 0x2d8834b9168b90a7c9f4989064ab248b92e9924453c87a6a2f2124ca69231d2c445b2c44a7b1123a86a7424592474cb40d6b151164e9624f62265a7ca1)
(br 93
(k 6 18 0x45513244951aa72a2a4d513486832f0fac392725d3d4ac89255134768224e8d4f5924cc44a6a2a7cc348a92a89a2248a071945c6496a8ea7c93a3a489f289bd4a1)
(k 7 19 0x8ba191d2550d65c0c23a58c9daa970978692a9908981c6408986d0d2f1709dbd50d394958192e6a8978ba740892150d4a4c956a425a9eb33458913d52e25c954c8978bc544dd3321d169f21a4d515434b5978d599c4c44ccb6a9328c96a5893ea110a58833ab4b1486060e27d245210fa48a552e356324c8a1a5e2e4f48532cad2653a10e58a2d3e3548714345a449545cc92662b11)))))))
(br 115
(br 93
(k 7 15 0x11d9892ad52627ca3a84bf4b8a42a125e959168e84322d09245fb190d54c8a14892a7ca3a64a130d09929a7c4a9aa52a3a4fba44c92f48a424aa3a21d3e7ca1274c44868cd4851d3e4c98a8fd354953a51d8c92f3a622a32429583cc5509519d25094a8ea067c93eb50fd4a6628ea1a21c8d2651d3a622ad)
(k 6 14 0x669fa9fa5c2669766933618fd5293e899467cac41414453715474992749f33592ad1930d266e909b334d12949f8a962849d22b49d27d093a61ab5))
(br 93
(br 126
(k 5 13 0x11a953a449d0646a3aa527c3791e4a93e89a0645a8419e4e439d2489168e91e869a24fc24a3)
(br 86
(k 2 2 0x234f5)
(br 116
(k 4 8 0x14a689278e9422d53e51a2319)
(br 132
(k 6 16 0x8694a6192ac9464993348ba1a7c9cb1527c2962e10ea39391e489f22d48521cf930e424aa3a4662a4c92123d1d6693f4d12a4fc44d1)
(k 7 16 0x1274f493a7b15223174851d40c93bd49f13fafa2a7ac4c66e5e8a9eb0d2847a91e21d2f4a8669a297c9c9f88943192322733f98a4e4ee5e4293e8e91945c9f44e1a50513729f2b51ea484992851d0f26ac359207f414e52f16b9f8b5255292864e90cec86c0e3229e3fa5ca0ccc72ce62e4351d19ab9c6622a30c925489a5e429eb1922e8ca271d264cd27daaa5)))))
(br 90
(br 114
(k 4 5 0x1272c4f944c254f94da2ea3)
(br 132
(k 5 14 0x28ebe58c9cf90aaa3b0d998979394a4f84867e8a93f192959a6593a28ccb27d62d53a4d1)
(br 116
(k 1 1 0xcb)
(br 86
(k 6 13 0x98b24d51969391a4a921585f268c549391a6592e6692af523a7aa7466996689ea4ec5c335169f09b32c93334d14762a7aa2f13262aa93f0d)
(k 7 20 0x1369792b030c998942a311d65be4d527645a664287f51879659ea28c97938c94751a1929721481a6a8b4a4f51aa8d908974fd03498c93d52a22c469168eb549532c934d9313d4cb8b9f31527c45d9713242589f289828ccd45b546ac9ebe2a2668f32727e330d206d1)))))
(br 116
(k 4 12 0x4242871d5292a90a226ac9d87192b4e5)
(br 88
(k 7 15 0x8ca2c9f206cb2649b2064a632fd196f92323263a4d9328ba8c8ca6681a627cc4445a0656e330d0cb40c9fa19031464d996d53449f3f6330912a5093e7ab94939324d9f27eb0c7a8f988a1a435138b93ead)
(br 86
(k 7 16 0x49c4591aba91f31254f9484a1c7440e4e10f154ac9946a3a47a43111169f08b28d75989f28e8979092a889329b08d9892a889ea6591e908f523d2151a3b1723a7c86f21c954d99a9d11a4da2a6693a939213e4f5aa93f0d2664447d264f527f5f4d99b13)
(k 7 17 0x4353704c521474a584b264f1923294942909327a92686c5c849f23e51d4a521939eae508c9068ea427ca249529509649eb1544cd12569092a9493286a3a8499a4346a842cd346324366711031a95294548d4450d3564efd11d4bca0a3a66c44cba5ea0c8457d1786a54a53e50930ecb25e88a3a65c564e7f)))))))))
(br 112
(br 90
(k 6 14 0x7ac5c99334669ea4d92662c64b128460a2b0b29452992bb2421039bcbe2a4be3209b9bcbdf2589764654226f158794a9f1194ad82569f25dafc5194b09)
(br 88
(k 7 15 0x1192324c9f27ea7c8599a8c8cb50a8c8c94243486996cd4fc3cf512e25c9f9984291a214cb27c934792a48d5493a4298a330d45e1e7cafc4ba1a8b889bf4cd96a32529194fa064bc434a14b99afd464a527e1e4b51327d037aaec3e450a16fd5f8cb4f919295468197709)
(br 95
(br 96
(k 6 14 0x88a1a44a5c37916913e48f21a65c2c869f32111e45996554853e49123d1a49a171347c47a1a9521b1712a8799693a428fa16c9)
(k 7 19 0x97a32c53d499a4e25f134453258d1e25c8b1763792e62a1c88a648f4892f3e64249a3e49d1f4a94347e2e4351f2553ead09a4a8bb898959764cc9c8f84a328ba84cb42c2b6fd31445a3c91484cb0fa6591647a7c45a4c45a5449c912549f7ea2265a65175689732c9125285234954248992a979970d3151945d430f))
(br 93
(k 7 15 0x1424fa2a96bf48aa12c13d44c52b2248f4358a7ea3e8cc442451e4bccd23ca5424c164903295094463225c8f244994250d8b9427a9faa311a50932234a12661a8890d9090d484a18b8875299a2268b94a11d1a9399a4788d86911909429711e8b99a49d2b45d112851a63d4a436430f96ab44552127d2ef9)
(k 7 22 0x3148b40d0f3249b1928f3e422e46aaa8ca0644a5e88b248b24c9932d0b23e1a4658a4e9f27ea8c4992d26c81a5644a1a479427aa3e4ab24cb3f4a54f84588396c34a190d7aa43171427cb2ccd3f49f24286a2e4dd0d6091e45c8b2349523d2130593112954613526d8a869fa52a7e1e27e9f08b4359249d4288a8c4fc3e16ad)))))
(br 95
(br 115
(br 90
(k 5 11 0x9327c9d264b130d133a4569624593f0313a8e9f2609428698709095a1a4f0b)
(br 97
(k 1 1 0x127)
(br 132
(k 5 11 0x354fd3a44a9268f9768891f4849d24ce94ca324fac47e992a11170b)
(br 133
(k 4 9 0x4549fa09aa45a1a3056250d4303)
(k 7 15 0x11a649f4913a4d54344c9224a9aa7493e6726a8b1824e92a4c91986ac4485d258a1a4ca323a51f2c50d4e9334fa8461d1d339d24cd1624cd52525692249a5474a656224c8d43448c6499508ad4750d4e84ca250d11286a2e2a2664e9d26ac0d0d4fbf44591f3a52122c8d2c50d40d1d46458d2d2250d62a324ce227ea3b154f88b508889128722cd5182889f295a3e912551d2628a98a8e9d30d2855abb)))))
(br 93
(br 122
(k 6 14 0x96c351d47c9545ce544c93a1b151228eab6869194751f3251798ac490a3274a3a7ea2a9f12e8b992a109922c972ae4ba4f2156be486932b5)
(br 126
(k 7 18 0x479226092a819f28ad7c23c9599a1c88911a0a64e94744ba4e6aa1a8ea068cac4959d28ea325552f4662a9f14f3e50e4ca3a25d628cc4c4ba841f50e4a5625098a122ad314a14c8976aa2a4fc3c4b9424b52b3953f09)
(br 116
(k 6 12 0x8723d1d2c4b516a58a5c62a224596a47962a0a651910e5a92e8ea1a9f12ea116a1aaad12e81ad64e8c93e49d430f)
(br 90
(k 4 7 0x3e9629726440cb14bc651324f2f)
(br 135
(k 6 12 0x7d22d132448f12e45a3a43c5c8aa1a45a272124e9522245a648ea1286891485098c93289ac4ab90e9f21aaba5ea1)
(br 132
(k 4 6 0x1113e50d034ddc7b4ba7ca1)
(br 80
(k 3 4 0x2349911a4cd5d2f)
(br 137
(k 5 11 0x8d464389624792255e428f92a8e915444b1434aba5e88963414ca2ead)
(k 7 16 0x11a8aa1a7d22cf912b41a3c43a56949f24591e91222a0a6449d0d3e9167c9114343ea57414cc844550d486931f12d868998f91e48a544bc7443a569392a6084521c9988a428e91d21e5b1724239521476227c9321f290cb5038690d25c9148632b1103436223944ccc50d4d62a4ac6921b57908718f92d455033e52a8e96222e329f)))))))))
(br 126
(br 86
(br 122
(k 6 13 0x5c48724d1686cc44593e8e91e62a5c86a54e528313113a7a1a4f92a9910d42c954ba744de6272a1aa1)
(br 133
(k 6 14 0x10e8b10349c9123d0d3e962970d243a7c3c9166552243c8949d1a4788b49a1a4aa64939264892a74a3a86a74a132d13)
(br 80
(k 5 9 0x2348f434469ca4792262c3c45a644c9ca9f1227291e8693a7c96313)
(br 137
(k 5 13 0x8b44a1a972548f08d43a1e913151547422e228e98a9d1154b9162248f2c51a4892a9923af9)
(k 7 16 0x874ac894350f3148f24e22e1e93087459ca4691e951f281c7499873434c5819f2938869f48b3e5032c51a4787d315224aa3a971163e4b14888b2251a4792a99075589273a4b14992a1f52e3e4c53a4cb8694f19c9322c91116489630f435329d11a10e8d4888d2450d4b91e434c1a34914a98a22c91254c54cc54c188b4389722ce9255327c9ca9f)))))
(br 80
(br 122
(k 4 8 0x26681c751930c9943513)
(br 133
(k 5 12 0x10f40c45a543e9871d1168191e62a1274a5c4b91a748ea99212629f28698665a749f44cb1)
(k 7 17 0x29296ccc1f48b6a88b4698a6189a91272a1a45b552f0f24e4591e1d52f1d12a8e91709127224e94b8ea9921265897234e932d414264f1909930e564d49921a47cc66665a7c4c92a469ca62a326199625d1d99c4cad91d1cc893550d2652ef92528e9f24fa324bd1d46627030ea49e564a61e8493e4c87d356267490d3a5cab1)))
(k 7 14 0x4a49515599a063548d20660857298ea5c99095388973a90d444954cc3c8892a8ea1a7aa74266629f206464e5434ea4dc974c9eb1310d32e6243d112552e4450d0e94450d989d53a2cf314fa270b10b948c1255328c93f09206f9)))
(br 122
(br 97
(k 4 8 0x30e86a2e8aa265aa5ce5)
(br 133
(k 4 6 0x2b4a12744dc97a0c54588d2b50c39ed2f27)
(br 90
(k 6 12 0x32c81c34659cb1d1d2970f98694299464265d28c9414ed212851f4351998c5c3a55a4c9969d0f9569324ba331519713)
(br 80
(k 5 11 0x25c536667ca071d08f4bc5c99283190569d262a3f373892a9d1f30d1f313)
(k 7 16 0x8b24493274e923a4ed6c9543499a068f93b313e48692a991f31312e86b94909033e4cb86a3a4351d2552e47c953244fa3e4a9627cc353225a7296245856479224a8b18e926978b931254d51d3214351d08b434932552f1732d3a31a8b49cc92868f13e479f31d4851f0714598a9923e4ca1a4793e64a54459f247a2e8692a978a86725d174ce26ad)))))
(br 124
(k 7 16 0x11327694c54d54849311a6493ea7c7c948de95474c508aa52674b91622c9347922658918f92a9922a4a9930b08742d1642e824ca1262a848eac48e95a4b9320ee2b475094f9ca58ad46aa22052419f48aa529098a991329542e8286852682c126485ab54225c9547d15474a1264c315a41c356a444c3264a12b56327)
(br 90
(br 133
(k 5 11 0x19629a96cc51927cc5849d30f262609968790d47c953142b32d1527cfb030e9434cb3ea26ad)
(br 132
(k 7 19 0x4651a1c4832151249a5262a1a4a9424c9629723a45ccc1c52e49a3e4a98a60933031574984aa3aa0942894b897998952644a9334181a75152669f04498262c9d3a22e8d2c52930cc54750d24c954b8609964a9a53230cb18c8c1315424ad3f0f)
(br 135
(k 7 18 0x103305372c49526a4364e459624750d2c51a61a064aa5c25ce986a644b5293148524c8b224c1435034bc6481a1a8e9aa435328cc5c24d1740eee608ad729628e8953a4e52c61a9d0e64a8c14b9328cc5461a1a3a4d53a9322562a58a329f0c5ab9aa8c93b130979390d8c93e49d13394fa44cb16198a21582a1)
(k 7 12 0x4549f11d8a93e7344c74a1a89a24749322b44c8ae2e25c998a93e8b0e9394909aa394d598ac486a3a729aa9d0cb23ab51549841c351d21a9918286c643e9864ca33152c52f271aa8e883284cb2561a2b5328c90d8991d3050d4e87d32c994662a05d3f03))))
(br 86
(br 133
(k 6 14 0x9b9928b08f40c6ac450d3e9629721e8f92a64a7c45a22869928f92a9907547e3a22c9988a1a9d15523cd54851d4450f458419454592f37a0993152068f96286992a144ccb)
(br 135
(br 80
(k 4 7 0x22665932729630d10a4c962e9)
(k 7 18 0x112609f48b11658a4464a3c489ca589070d11658c8490962a7a1a45a4c45a5493a1a45c74cb222992d64792223d260a69390a3a4a9964cd1d86933172226096223c912c5264a890c44914c895649961924ac9cb1314e586a74459aa4790d4a48f0e727488753550d909925b4914a93322d0d45c8f2448b8f6932552e22c9132c954cc5402c8f324fa4c8d510f1529b2124d0d2c51d32e6a9f21a72a6b13))
(br 80
(k 5 10 0x10309793a3e4f9631d13258c351312e8196289b24cb)
(br 137
(k 6 13 0x2451f23cb1434c932c8ba551d26a9d25e909968b92a58a64d51164ba3a25cd522e2e22c9747d325dcc52c53b33)
(br 79
(k 5 12 0x5053b4bc3166b2124d1f2551d434b112e22535459324e91e8fa1a4a8978e96333)
(br 138
(k 7 15 0x4c48522499a1a7d22caa8de45a4c8f32c19cc581a4e2667d4352e47a449b9333e916869ca49c841591e4a50d4999618a8724c8f48a4317206479931f11e86a3e24e4bccd0323c9343922952061f52e45d29445224787b8f9931d26a479069098a88a522266693a1a649964aa3e99)
(k 7 15 0x22c93a4c8f24e62c3493c8447c7cc913d45a3e22e1a95133939931d112948d249cfa458949f4b14890347a1a0ca448fa9a9633349ce59088b2452a2e67d8ea5c2c4c920e1a4450d22e426592a8fa64449aa49e1a9090d4aa3e8e98a2c42b2068f11e911070d2af2125493a1b1d4b9331718a47912609328f844a3f110539aa4f17306428e903474c12c5926584cd212651f31c9cc5394e92c61a9d)))))))
(br 80
(br 133
(k 4 7 0x40d1f464b124f0d44d09)
(br 129
(k 6 13 0x1214750d32c952c447a5c991d3191d26a8cb5063a58a744ba7c47922629264a9624b9328c91932d3f0f097474b186a3313)
(k 7 13 0x18ad53a44358a4fa26891ca8692a5892e4c93e236268b07732d2272a3a32e2e5889d47ccb4350e434424f672842950c53969a09a72a26871d265171aab14bc9c435aa658c14252a49dd232493a1ad53a52e08b4a9970d3a5323a632354953a447986974e884a527130c3e93261cc562394e92c51930d0932d3e25d1d2c4c312e58b951932e270f)))
(k 7 13 0xc125c84996434d598906274c1255190e5324e260922d54bc9c4a8556a9328e996868d53a633030d58ca7c8693299c4c74a42619356aa1a354c38c893254cb2660612ae54353a4f91989c3c74a123aa3240c9f86a270b)))))))))
(br 122
(br 93
(k 7 17 0x9f1a4b52648c9324b6427492a8eb544cd925a8974f90d4c825e4e9093f418c94f484992328ea262e8a89745cc550a8c12f2d24f1940c4bc74993e5136a8c374a2a5a89750a9424e72a268ea2e50a2a972d65aad13e4a946569328994a25c9f4750d264a52b5d27cac4939d250a268a93e285132c4fa5291661897464ad44e5afd)
(br 90
(k 7 16 0x3e50d334a111242a4e4aa164c9f2284ad66ce4e9294b113258936529424ae66c31d29d9328c921325198193b4e93147d6d42d0d47497b14c34662a31519508e952962095a0c552124d1f284c32c51966a7ccb)
(br 88
(k 6 14 0x6aa162650d3559a972744cca34b9929f0becb44c478972849f6493aa511ee939409596a1672932e925b334b99265b0c4bccb4751325ce564986f9)
(k 7 15 0x22a869d266cb445a5a8694322e627ca568f92a8e99a25f1543616c908ba164fa3a8a99a9796845cc4f913f0b35496c7c9512e4f9f31d26245a170d11ea110362a4e4599a4a88b4a4a1335272551f436871764a8c7ca3a86a1640d27234952651343b2c969ca4c90b649368a93a7c885cdd173a4f9275161fa8a93e7c9d29799996c3))))
(br 93
(br 126
(br 114
(k 4 7 0x11e6294217c8f314e95694697)
(br 86
(k 7 19 0x7117d1d23ce70b14bd1d4a65a25ca521c89459334764e25c894751a4792a66c3c991169ca7a4a84694a979328b254cd87c54589d26099a478b149ce93348f4b92a629330d1ce4b98a8994aa111a4391e8e9f26292f58d3289c449ea1a1064a9f3112951d96a8c4599ad1)
(br 88
(k 6 16 0x24e46931898959690d8c894a3e3a4ca5c9f3e44bb9c4c5ce4b9d289a84aba4e8c9ce509f30311e4fa8c8c93e6a8a1116b6cd12ea5)
(br 132
(k 6 11 0x12929e9723d193a48cc74c512922c8d87a648e9a24ca3261a7c949d28e8973a51d39e5a1aa74cee32305324fa8c9590693a3a25d1d8c93212f27474995189530d3ea5)
(br 82
(k 6 17 0x9721cb9ba48925e8b2670325a74c9c8d33473c7443c64609164899a993e4609124aa3a7cc548ca3a7ca2a61a7c4650e7cc4c9ea32a3)
(k 7 12 0x116e711b190fe9399a4b91f1d11699132869f266c4c4492a8692d465154b861c659a26286c54954c9d225d429f24e8e853e628ea24f97388d12a7d8c89927dd2102e725c9931542a313e8ab443f92e4788f2452a7488f235328988ed24953a439e569930d154f99b0f))))))
(br 104
(k 6 15 0x8d3344391e46a649e98a669d3112551d21a8ec5c4ba849f08d4b93eb11625098286c246289f889831916256ad4f9)
(br 116
(br 90
(k 5 14 0x10d40cc51291a532519624aa32971329f2948692a52c4c4ba26529cad5242ad0fe4b93e52a270f)
(k 7 18 0x4649523a16c3da1e3258a942666252a324492a8696212a7b40d2e9f2331309944cc186a8486a3a8f982528872865a58ab40a52550648a431962962568974ce3a25519889322b4b18693e50a8c2664e224ad2649544d4a25c44a94992550d4f88f2b5622b49f44cb13048ca4289c75430f0a13149f28d2ee5))
(br 90
(k 6 12 0x729fca506650b9c9f12aa88951bd464fcbc3950d3e6628c88fa070d28dced512715534abe56d0f939f28e946d54bab45194a28d0f3e52e72c2447cf98aa1a8ea065693ec5)
(br 86
(br 114
(k 4 8 0x11a8991e909428687d23d8a97)
(br 135
(k 6 13 0x33527314234874b91e49e424ac541f48b3352e4792a90c4439cc54a50d49e2a88927446424aa64b591e23d22909114a89886f1544495485331710ea5182a1)
(k 7 15 0x9da4e94a1c972729790a8ecf49c9071f2548aa3e4abe4b1116489f260a3a8a845912992549143c44a087d889f24aa8ca118a51c345b4954a521304913e6224f62a4c63a11e4ac462645d294d4953e5272c48f335214561a0e33d4451d1278ac7c9511ab1435ce435432d)))
(br 88
(k 6 9 0x4349927c2361a84a54a11324fa12305094ac444794a6aa8c465134b84ca26d52952a50c3c5192a73a1af9)
(br 114
(k 6 11 0x894244498a4c6228e9413062ea318697897296a22551d29503a0a7d1311e4fa12a14344f94a7ca262949f44d2e27d432d)
(br 82
(k 7 18 0x4ac1ce449f261c7d1d264cd6ac249e9f28f8225aa669ed0e2552e8ec543d87b43c641835743c5c4b91d33509738878c96b0ae2f031093e63e426328e9869f18a8c92e8b99b131ce43a4e48a06649123158266889254914ca2e21d3e1ab4d84c3c3047d8a898b56124f82551d25dab098c88325e2ea3)
(br 135
(k 6 13 0x3050911a4244ba248f486b625d034a86291e8ad6c9588897424a890e4b9168923c25d0962c850322a43a5532619429f)
(br 81
(k 7 17 0x6aa628ab1447a06445224498266b24e711a6aa3e951cf1d26a93a427399225c4ac258b0d12a1829573a64524956a83151d485ab0944683191034f51f485924fc88a428fcee328e8d52451f444cd4b533869331709791286a06c53044ba551d6493273be48a84aa5e221d4e78e8cd324c58691184a329f04b93273a54cd86a12a1)
(k 7 21 0x45b9c2658ac10de13147d0d4b51d62c542650d4851f3e49ea1a9692251628794a9164351a4cd9a8ec45ce618999f261c551d2ae892549692d8a9f2618674492a8ec452e25ce7254c312f11848cd2fe8fa5645c24c323d21475118c9313350d50488b9c4ba2319819429f)))))))))))
(br 114
(br 86
(k 6 12 0x9092a7ea350d2c4859f2869fac51f31526e8b9264aa16589f311294909fa88a2a12e7326c932d61e86a7cd5)
(br 90
(k 6 18 0x22e81c7493254b13a50942c3a65b0d2947490241a5645a1635536589432549b44d0b8693726d0b8e90f4c8778493a7c90b4ad27255096294ac30e99792a4d9aa529423561e1ecc325ce9869629f)
(k 7 16 0x4492a4c9268f8959e8ee7e83a9aa9b1fa849aa9ea552e1d53e23c9f859d2c308f24cfa9fa167c8871164ba3c9921b2142d1d294f9649214749323e9925446926819331726efd50a8c3a49d49d2e4f8f910d64a068f27ca55190d45d1142c9f8784ab24a13e5113a612b108ea2e8aa1a45cea85a5e5ac5)))
(br 124
(br 88
(k 5 15 0x1930d09723c9b24cc196a26fd24f1127c7390947592a3222d132c73a3b0312a50a06659a2b5)
(br 90
(k 7 19 0x4a89bc55329f44ce730c518d530d1262cc48e88e98ac339d2e4fa1289a8451932629368a89560a270d011a629662a136758ea52509ab374349542ce74b89da6d0b22a97a1ac54fa26ad0972550d99b44cb)
(br 97
(k 6 14 0x3f44b49939d2e8fc2495a2660a3e64c7484a3e3f583150c53552e93c2c25e6673a6c489829d13647a268a92a4ea16d127ccb)
(k 7 16 0x4b49b3248f08f12b27455216a9fa8e90d32cfd475364c9ce434994ea2226d4a62a8c4b88a90e529429747c9b73a1a0de97115a1a2c9d23ca12951f2551d435921167ea7d964754127c4394a8b26621d1688a427e87d8f93a1f48b86a3ac131445b2c6498aa0a854627d134b4c934616ad))))
(br 90
(br 101
(k 0 0 0x0)
(br 104
(k 4 12 0xa1a569793a5098a86a3e7523486ba4a5)
(br 86
(k 6 13 0x1aa8ec549d3a44c51a4994d4e6420c93366e598e9aa11a64cc495819ce40dd28688385a5ca1937263436299a4aa161b4c5334859ab212551f4c862946978689926dd29f)
(br 133
(k 6 12 0x1af1dc11e63153a4c5275131d29f1279893a589d213649c552e4fa8c418893362a74a946692e3a53f030cd465154bcc1354e9519870d)
(br 129
(k 6 13 0x22a9c93a849826ab251d2c4a53a46291a739264aa3a1ccc14c90920e3253ce92c62e4344da1b9b314e71ab098a94a9711f4652a4259a6293539dd29f)
(br 132
(k 6 16 0x30d1d3544a9aa7484352195ba49fa8245a2ad5264e710d3bb249b256c561a5c6aa7c55c8e7398a4fc3c3a506a51cecd)
(br 135
(k 5 13 0x95939aa669ece7182668de26c8d294e72649347517354c54bc5419d8a8693a589aa529d29f)
(k 7 20 0x9ea3e6a9fc4c67241866a26424291a8ea524c9266294a7391d2947d46493a664190a6695350d334db54c561a5caba72739aa8c94a9f27e6ac4c19a2fa43339b9434f4c56194b172569f9aa8b93e22e89a4297294315292258652c9e32e912a619aa4b4c34b8a34fa3228d3a30c9d8b93327dd26291d4a5172c48d4c5194849935446a424ca3a93b0c4cd8659284c560a270d))))))))
(br 88
(br 126
(k 7 22 0x85a5c9311924d09154a594a16950e223452a2c913aa6c9d4448793a9932c9f05291a8593a75265114bc4c1d2754b9ce49c8d4751342e1e43c4bc9c8d8c9364c89f65a844fa3a6588b32c9f9e88f32ca544632cd12e7387b2959a65a8c232c33552e4fa167399b0d0cb4f8cb305470311d434594953aa231961a062759689b444ddce8699a444a34353e4ed96ad)
(br 132
(k 6 11 0x1273a4cd32c658ea4c99a9f26266a84659aa60c2c4b93e4d94265a8c669964f9430f19a26d96354cb4f92939cd5858cd32546a523a49d9688a06d1)
(k 7 14 0xc94fc68a4e25a4e99a68a5c4bc9e1ac332c569328c8d54642b6668f39ccd8689d74996464cb4fa8c6690d619d26593925cad355830f22e43c972b49f8e9cea513e61996689273461a7489f30ce7334e9878a33554b0b1ce5690d649963253e898e95091932c9f1d2a1859a26694b03)))
(br 97
(br 133
(k 4 7 0x13e74a129749ccb1573352e3f53e3f5430f)
(br 135
(k 6 14 0x11e469aac124e4992a991ce26e479929760a6c9f32c4a9a3171274ad0624e46a5ce74a89739c914c8e74d89b4ea264f996fd09fb5517419820fd3352e8f39d2a25d4225ce74c936649a26593f09)
(k 7 19 0x4644648d45c8b23cd18ea5d1f26d1326473a3e4dccc50a5245a2e1173b906c524daa254d54fdd249da24c93a4d92b25b334792747c9b275ce66c244b88f3551f6088312a60b253212f334d8978bc54748ea9f1ce4c447a12c1922e78e81ed2e6ac9e32899198a9324cd094d8974f8e74ebf4cb)))
(br 86
(br 126
(k 5 11 0x1838e9328a936869969f23a8891e4e92a8aa1a1a58a65a8c7399a65a1e43ca4c74cb4fa26a5)
(br 133
(k 6 15 0x21a73c551f254a164996324e92867e68a7c11e8f92ac17387d4352e39d364e93e7499632ccd50a8c1164b92b3712d484e649a3a4d99265c44e92853f0f196519aa28e62899d2a5)
(br 134
(k 5 12 0x4b90f3549b629969f0d54466650e2e4e996aa88ba428fd2495274cb12e65a7e5a73a8ce9)
(br 135
(k 6 16 0x62887214e7345364992a4c99a0fa4793243a3a6690649936c51324a99a68b2cd58889fa5c9d40c9926ca5749429f)
(br 81
(k 7 19 0xc939e667109e4d49b966832719260a820be8745a3462a3ca0823ce6592359273a6c45906429126692f211ce9319225ac9a0c7c47d82951ce81ba43266e3e98a18a469ce7d4b8834792225e4222d268f92a74c4499860965213352725b1f25423d2199a064599a94a4e8f9831164c5c739d29d0ea439263899a4ccc1d0ce744495274cd64a7c49d1143b2ca1)
(k 6 18 0xc920640e228f9367493324c9d1c4cd9689b8424490a8ea0621c9d266864dccc8f47c950859d90e21c99a8644a2c6d4c88510ac59092a47a3a8fc54cd64845c551d659429f))))))
(br 81
(br 134
(k 6 15 0x2551d11a99916889964ad7d0b047a54c548cb51909b23d1f4a8a108f4ab251948a3a4cc242324aa22c946a3a4cc5ce92ae8198a439d29d2668ca16fd)
(k 7 18 0x42c7eac685c553924e8591e73894916fd50a422863e296071d1229932c4e4e912e73c7481c2e83192529c81f942974a63a529329b1d240e3250c5c739328ba748ea32859322654ac91d229ae98e99242c8722d211c44699274a44389931d8c8c93a51d274994d92d3248f9d295274998b996091469971d325430908d9b931629968c93a3162f11))
(k 6 12 0x424fd2127eb14a1212c9142e922a50b448b1a2649430318a819fa8ac3c2b8e681a4f0b18a8ba4e4e9a287))))))))))))))))))))
(br 124
(br 89
(br 85
(k 2 3 0x5f96b1f)
(br 128
(k 5 12 0xc34e98270a16649531b04dcb73053272c6d7e64cbcd1061abeae5096ee711b5f936f5)
(br 83
(k 5 12 0x1428ea122d4a5445a25d9ea5bc9cc9176e7414e1)
(br 88
(k 6 15 0x91394c3434c9444f542446e1288911789871f2370b1e28f8bf3047899e36518a15292756adc93856c963ee71464b92773976d126c4b8fd3d57e73936a9)
(br 84
(k 7 18 0x70ab4c324521394f509956a42729eb35186499465da847289523d232ec99484e18a9431f12b09923d21339231b5f8619ea7d26ce55094652c2c2363863e9092e50ab4c35f9115d946f1236394e12ee3f051fa4c92e7ab144cad4929e261b248a98a49d058fb9c264c35f91b284f15b94a4149b295ea62905739c29d)
(br 82
(k 6 13 0x23d152470b28d093848aa12395867a9c25dc9c8587f8d98623a85c7c9b7893e629c2829eab718a5d96a8496e22a50c9d058fb9c51a46c9)
(br 115
(k 6 12 0x1434bd571324e92f30542648bb25d15305098895a78c9c5a93625c9b86a124f897a3a4d93a619a30d50a22af0e6b70424aa5ba8cbb2d4c530e4f1f)
(br 100
(k 5 14 0x489e260a54ad2850941415586a0a91c249f3152a50888b548f48d053d5867895b1f24f0b)
(br 120
(k 7 17 0x49d1f42c9f25d7e4951f689369d23613a49c6e4e17193c550b4863e8e93e4b85d4a5252dc9716e91c7da24dab42dc7f8d95e4c93625caf3855a2fcc34fa848690b25c9f56937112362b64e4d96e82a8c30e36414ad8f84fa657eb515e50946bb)
(br 93
(k 7 15 0x2d448c84a1c9524511474a1394d5122849428eabcf55fc9c435c25a9ea91a424888746cb5394f52452a56893c24f5484e1474b54162a22a489ca4ad5d1b4f942474d5889273d515425214750528484c44d13855f1f)
(br 90
(k 7 15 0x11f354e51dc384938acdc859ea619aa5dd1d434f5849cb271572fd9324a569ea73939398d9464d93e6890b3d5213849c95a9528c9715a9927c9b8a91b8292725c9912f1526ca327d058688ad5c506568e92e7094224da27a9472741612af)
(br 104
(k 4 8 0x9d26cc325d0515a4da126092e82a22b7)
(br 130
(k 4 6 0x629ca8a828cfeb72be3f1b)
(br 87
(k 7 18 0xabcb43852130eae8ec548aa1a929ea4792723e5648a42495218f98621b274ea3a49c9f435431b11b274934ae4e2af274b92f2fd1b385212b45692a61a64973d4e526d424fc2c93a1a4be162b6368e9ca4b93f1128c8d8954b5154351d394971caa13d51128e4f09)
(k 7 17 0x9704ea4250b951d4350b3846a98670cb4f53fc7c6a891204d524cc34a9322be408ee49a1a4c95b274e812643c9cfec12b51d354998a83ba753e304d52747e9aa7f5087f859277ac6c3d5425f8992127a9c2a18f89f212859ea4ca75151319ba13110c34dd0948dfa8593e4c9c228a42d24d53f9eaa18d8d53d4e125cc5519230a148c6ca386888afcd542c670972757e6ac9d5ab7)))))))))))))))
(br 128
(br 101
(k 6 15 0x23a4da85113847093e8aa2289a16ad11aa51428695153a26284bf8588d52abc31cb75f94252aa42850d63b046a9134749f42d1548982638f5a0c0c288eec928cd1)
(br 84
(br 81
(k 4 10 0xf58da065b942c739cab444e5)
(br 85
(k 2 3 0x1114dcc9)
(br 77
(k 4 12 0x8f274a524cc325ce1285052bc82b9ce5)
(br 87
(k 6 17 0x569271597c4d050c74157f1b4445f9ce9d27cc31867a98eb718e5f91b8992a4b94e5d8b72ee0aa12268d93ea53945b98652b845f94a61a26889cb0b)
(k 7 18 0x11b206898e14ccc4a10ad89846bd4e58d8546431b2ed3e2b4732553a64a232f1c2535374bc932ecbf484e18d8c93d505898c9528ad2fd4288b1c8298e46c9d899378184fa0630b1ce5206bf2b54288adc639324a9264b89740dc2528bf3253a50a26889cb0b17e64b0c5699288a0ae7)))))
(br 81
(k 6 16 0x3d4de4f9763d51d2168ec6ca72ed5a4be2246d0352a1a6091b4549f444a529d5ec73445694a4c98e4d9a25b942e72acd5)
(br 85
(k 5 12 0x11544ce12228288726c4963a8992a4da949d27ca181a1ae7)
(br 82
(k 7 17 0x11b132bb13989850b1cc38d92d23d3a44c8f4d8e74f9cab70958a97672a46266364d93ac113f415ced10c19fa5e68c2c42ce726442cb73951f13236a7639a26088718d76ad1132eca763a16e11394ccbb898c78d93d3d53225d3a31ce725d424f88f5391346ca127d5a72889a852f346162edc2af17689a3a4e9821f4a72649d638e75b8bb274b74f8c9858b7689c272c0cd5)
(br 104
(k 4 9 0x2662b50d91936819154756e4fa0ae7)
(br 96
(k 6 14 0x2fc22ab797b549d324bb30c29a8a9932f6a9ca61c6ce707d2ee2650e364d8bf236e550ab48dc344862661c2c5b98e5d8ad8ea1703)
(br 129
(k 6 18 0x909764d4c74e62688a3a4752e8d936ad11d46d5a9d08d97e4abd51d23a972755a5da7c2fcbb7aa8489a2ab38a19bb543566e5db948a8a88b28acdce75f88dcdce75094e5dadc53c64c95ea72c2ce1)
(br 87
(k 7 15 0x4bd1122282b1c6aa3a4ba22b715a4ea22538c729d431b0c75693a4f8d52fce12549746c2357e7092a4ba646a92e70a6c70a7d430b08d5b94f0d216729c22751163b0c5457e1428e9cabf899c2bb1159ca228289a96e4f936ad28646e7)
(k 7 15 0x1154dce126a4da1a70a0ac725e8897eb70774c9925454e3866e1cabb1caad6389129ce109d44d114757f2f31c7a83d56a424c9aa2fe26a1176e52270d5bc6c4bc9927cbf4e864b1ce12fd5a264d525a4b90e70afcc92366a936479925f9c2ad20a72a7d424b61b0b09d26515444e55b99242ce15fb0c5d96e8a848a1b1d569335091515a82cce26e7))))))))))
(br 104
(br 133
(k 7 16 0x1094bc122919cd1b2654252c9c9296a8aa1303091436624fa12a30912d4c593ab49493286986b114678c15134449393a6194a4f84355a5bc9c9f5a8b516b272dc9b27ca550895264a52754649e1227c9514a4e946a1588c32650d44cf182a22af)
(br 88
(k 6 15 0x47d1325ccb25efd2b49b1135a95a4db9c5a9fa25d1b5b976af0ad27c9b5b95e4e997111962d63e56a8c4a96a5b94656996a711f39d5eab23a47d252750989a945b9ce8497703)
(br 136
(k 6 12 0x21c9b424c313244d564d91326c9f32d5ab716e84a9c8da5e65bf424ee727d5a4ea12254ab4251b7e99639d2547c9f3f4cb5babc136b729d1b425ce65c0c2b5ce4d96e5d94e6598aa3)
(br 79
(k 7 22 0x2764392aa52bc8b494c523c912649726c29aaf999e29dc7c474a58f8c58d93247c95314975ac544d95e15b0c92eaf5a93a8ac342de3611b4949b4560ab72d40bd6a47996a34349d3163f090e78faac2463665a9c244993c4af8faec509364eb0cfd)
(br 129
(br 126
(k 4 10 0x11d304c51394948f475e28a9832f414cb)
(br 86
(k 6 12 0x156b739cc52d439c9547e268e8c550d2e9b1ce9d0e72763aa11cea30a14756e53a36495e251a9489895454a15196ac1)
(k 7 16 0x8e932a5274b52549b4148ec4c21d824a96b253c44ea4a8a96aa318a5a9968d9e24c88f9831d32c8f244f125c994d91d8a87d2d50532d1b265098991f24e559e2489831d25d1b2648ea13132ed4223e46a364d9471d3149739c994550911373c154ab7039e3a4ca2aa52ed0532d6ea7)))
(br 93
(k 6 16 0x78adc24e912bcc156c7c2dcaf3055a4a9862bc57c8d2e244958d92747cc315e9746d331324e8f85691626a11fb0923ea304694261c7d1b91946c5122919e24c9134695f0523eb5)
(br 86
(k 7 18 0x49d3f23c9747c55ce7898e66588f8d9565a936b70873c49b22d25739fa16a5bc542dc8724e2b6732d1f1ce9b4762626a4aa4d133f493a267eb063644d4249c45c4ce723cc12d45aa4c97474fd16e44d6a509831b26e1a4eabc8d98aa30c52ad1f7392e7888b16f1549491254cb47ca14749b46cf189a945796e52996a7)
(br 90
(k 7 16 0x99aad2349495314579ce9b25c9d16e215964993a5592e8998b091269a9566596e6291332d2e1968fa94c58d8af39c974dc549692a62845a464998a4bc76264ea84849426299649d15284f132d398fa8c15e78adc93509134b956629634d93a2dce746e2a2bd1f20d470d1164b93a4d95e51996a726e89a1214678cce3e23686c7e5705)
(br 87
(k 6 11 0x9924f2511325e3ac114a4d982cb14295a368a982fd12f44d098ea0a4b8a18d93251adc2664e8f92f0d)
(k 7 19 0x22a99a4e4791a49b04954250547c9b3c4929828fa3a4e92e4db0c8d91d25d4aa324a89a4f0d1325090e4d91d2371f828c326c972365591f48ce64d9964ba962a1ce9732c99996ab0ab294cb95a649b11f8d90e39ccb4ba862624483092c6cfea52ac9726d1332e12244949e286a4b1d18a9b052a123e949826289150a1a4cc6d46b723a8a92e226a55ba9c9ca124acc54251d44e36244c526e5e82996fd))))))))))
(br 88
(br 133
(br 100
(k 5 10 0x1225492e8998e47e1a60afc869526598e84e0cb5)
(br 84
(k 6 18 0xbf32d2124c63c7c9525c7eac69cc6c63a4aaf26c9d07a9f57e5a93657a7c929eb13444a339470c0cf1)
(br 90
(k 6 17 0x26ccb25665afc4d9ca709821dd274a92e8d93a5fabc9f24a7293665c4c49d86608ea70a9460a8c93a36519364fc34729c30315e5192a8d9364e93ef1)
(br 129
(k 3 6 0x129b8afcf1424e5)
(br 87
(k 7 19 0x26ce53f4459864792a9092e5f9968d936a112e9f17e2648f484cb5093a4b96e4dc4c4b9ca7ea951128cf112a8892e5b8c74c936254972dc9b4e93e31c9d24cc125cb73d49b8989f25cf546cb726cbf508f5495470d2567293e889825199709)
(br 114
(k 4 7 0x3d4fd2950930c919427e94a61982b7)
(br 132
(k 4 11 0x31c47e36489264a92e899464dbd4cb)
(k 7 17 0x851c2ad254cb17e5bc6c1c4ad709864a99631d2730cb78da649b0c76195a709369d1369f048ab4b730d8e4352e3c4753853a4d9971315a3864e8d93e4d8c723c31dc261a64932546195a9746c8da7c9b32dfaa109593a364d93a4f91b31c9f3ac444e4912b4b763982a309726c9d28e6265a4aa50c72b49d2dcc35f92746d424a92e32d3246d3e4d8a1518972dc9528ccb52a26f5))))))))
(br 84
(k 7 16 0x12124d1f2ec9746cab26c9d0c92ac979b9365d94a70c0c40c9f5fad4e702dc96362549124ca525d1b2749b898e75588f27ce18191327cab40cc726ca565bf431caf89a2227d4e819ce5d9e2b717e53864cf52a2649726ca57a9565a864cdca52ee06e50c9639ce789567296ea3)
(br 82
(k 7 15 0x3844d93a7291d2749b27ca39699270c7c4752332ce12849d638975b85f5d865c8d5f1311f44ca33866f030af91832e62a12be3681bf42549b25cb530c6396e8f2be2614e5aa264ec9606f116a509098194e26251bf450ab5033a96ee7)
(br 115
(k 7 22 0x7d28d2d1165a91e5b9424f8b72548f4249124d1f2369925d1126d86648b5518a128d1f25cb727d8f0d2564f96e27d2a789366394227cf122248b0cc128cc78dbf446c9f7e96a5196ea7132424f144448a12997e96a8f82152a4c922909e28b8d899214b54f8c3638af5b9925184ba5582bb23e5a9827eaac3f5224d8fd2fd6e4f89b5389b5089b51976ad12226cb52acfd2ee4b03)
(br 97
(k 7 15 0x12725c4badcc726c7a936a11428991f31e36709366099709133110a16392344cc9444993064f0d2224d9425b996444cb43636a716e8f9424ea362851b44ccb49e1246cbf49e1a49ce1538e58887d63abc4a9ea254e58f895396364c899889c25aaec15e88a5cbf3952d93996fd26e6394e6585adc5378d976f1)
(br 91
(k 7 17 0x5a9824d9972d2fc9197e608bb5ac6c6392e6093a4d9771309126c9f56c4486a8c4db94639428da2665a2251c245f946a71ea509c23d61a8d8c74de265da2272abc4695e5d94253946658af17ea126cbb32ca789bf4385278689d2bcb527c9b8f865ab50d26c9d898998894e31d46f1125274a12ecbf568bf2d4e131c90a367898f253f511394a33066f03)
(br 126
(k 7 16 0xc21e32b474e5579314dd2e474c125d3a25c9d4754284afc43450a1a7d4293a4ba1272a2249c8f234c156b1c638639ca9993aec49e4a27c8f48c934c93a509ca849094948f44cc11f5113958e4350924b2731c9f578f1518949cabf53c6c8e922385112ed8f030a72be3655a064948d304ad4458ecb)
(br 129
(k 6 18 0x25d1b2acbb31c494772851649a3e4b932889564f84992ef5638910a17ab1d4e31d4670cdc929425d9c2f11373957eb5)
(br 87
(k 7 22 0x494f531c8f32c9124b2124d1d1ea65956a1274972ab1b3c49b23e3064e4b8cb6393a4d8c74fc344b9264f93a72c443061a72a8c4e99631c9d24c9f28ca18db84495133d63e555138d9424d93e659ca88947090bf32d324792239622909268e92e7896a4d8bf31c48c463670a9c939ea39521474f52863e24e958d9c24f9e2bb)
(br 120
(k 4 8 0xbb8ea221764bb861a5a996bf11ac7)
(k 7 16 0x12786c6c4ba371311b93c4492a1239b2cab236609967088f4849d0fa9347c9925ca13862628497324235224bab4938e18fa264ba74991c22451d264cb8fa8c708709c4cb8fa7e1a0c32727d0988b1c4b9964dd2332d09484a1384974458e3d49b997134450924ebf8da9c46d1f25d211ea9929ccb27ce55fad4849578d92725ce5898918896a244e514664c7c7ac4ca127c96b858ebb)))))))))))
(br 87
(br 133
(br 81
(k 5 11 0x1c51f0e2659aa4c982395fa4b61aa12724f9ea70ad4659424fa2252ab42b58ef1)
(br 96
(k 6 15 0xc32949744ce126c2fccb959272fe3e639fa2dcbf32d2e8da264da8448d1b26d2a5297e63c9417e3ede51f31ca59388f32c91484972962644cb55093688ab430d112d65b0d1c26aa3f09)
(br 90
(k 6 19 0x49c9512ecb3543563e354e532c95266927a92e8da849b4549f3c4658759593e4e9370d2564d93a899aa729e305196bf384908cb2424da65428d889afd218a9e2868f17093ead)
(br 112
(k 6 14 0x3d48d3c446d2363a7423d2a4ea3e4b9527a9324da124fa8447c952a4973f5964ea9424c8f48d1f484cb25d7e4d93aad)
(br 86
(k 7 13 0x2fc9727cc712e1264aafe3611b798a9e32706b639964b8975b93631d3a25dcb131ca4b93293a2624f2f3f6364d93e659e2a104cd464e2dccb25e264d8bf4e9424fc34939aa6591a47a364b9227893ea5)
(br 132
(k 4 8 0x9d12e8d93aa527c8d9fa89a84a4b2d11)
(br 95
(k 5 7 0x11b44d153c51112f4561a82d8c8692e8a95265a232b)
(br 134
(k 4 13 0xd5256969e230d3a4a9964c92e8d93e4da8505)
(br 82
(k 6 14 0x8d3549746c99274829ab1518e5ba7cf125a31d499391a478cb8292a49c8d23d052463e4f92e354998d9e2354c325c9527d1b32dfaa1)
(k 7 18 0x49c574c78292e4da746198e92aa431c954e9369f3c4948f59391a47a0a11246adccb23e3e32e42789274a8c34b8aa94f49e3e7aa46360cb72b1c63c9cf530d324d89aa0a789fac326c4792e4d9caf54e8f530c9525c4aa4278c6c7aa6d3e23c7e9cb493d461a65213c49525cb726c7a9ca9d89a8511))))))))))
(br 81
(k 7 17 0x99a4a4cb9ca115a8294253c351116a4ca2a8894d264d592a1a70b0448912b732cf1072c94f55a89546c9b182659329093a7aa3709508b54f8d52d4954849f2649d3d556888c72dd4a3d51b0ea4f99663a0b2d4461a46cc7275117890d27cf1274f5394a12955b1f)
(br 115
(br 85
(k 2 2 0x304b5)
(br 90
(k 6 17 0x2b52708b568ad92a431541461adc5e4c38dc74970ad1fe264ba74a526c82936a14249f15a84899619364fc34a7)
(br 132
(k 4 5 0xfd27c9ea26a124ac10f29ea26a5)
(br 83
(k 6 11 0x4bc56c4c3c4bb569531b15a5da649b0992a5864da745651e4ca8489a0a47513274a18d93b8a9370d15a4e93711)
(br 134
(k 6 13 0x9f4751124e2458e8e96e4bc4d1b26c6191e4896e8292a2dd058e92e1872748d1b25d324f9369d2721c4b72ecbf4be468d90546d324d93ea1)
(br 82
(k 6 16 0x264c718663c951d27c972dc9293e8e88eb04f130c9127cbb7ea0a5b8792ed3223d3a4ad431b125264b78aa0a488c38d9428e92e4ec4ca9)
(k 7 17 0xa926c9f4944ba6a25d8b93a3a5b93e4dab449d5a4e93f110939396e8e82e8bb92a544ed0e4698e479325bab46191a639224ca749f7ea2249d531b049a349ca4f2547445926a92dc9726d5b130aa95a4f96e4ccadfaa111a2ab2b509528a91b234954549726e2705)))))))
(br 99
(br 86
(k 7 18 0x133494458cb2357e918b74a5221ea26a848b90a3b13142919258fa428ec6c9396e0865b98c8b23e26494918d845c4d1b90a645044f899429b26e2fe269d043a471324542a51429f23a1ac5b22c8f284914749b89bc4468fa5491e8ea42729ea4e8bf4849d2a636a711649c8fc94fd244e54c94e47d364e93f11033979258f878a363a8887d244a14c9364e87ac7c9d2dd3e44c9d49d4f0d)
(k 7 16 0x2fd2530411b49274c33d60a6089f32e361ea61a735523a4e6aa7aa364c8e54de6e26a14449ca2a24a7aa3a4e9868dc15158f87ab94912dc9326e919271d46c728f2992751589a943f51b2651a48d053f49f4e9830d12f4e89143509414f550a2a889273f5154463670a9c2349d5097e52a22a912246a22295118f97ef1))
(br 120
(br 90
(k 5 12 0x2649723e5ba3a4b936cb30c4d93253a846592e61a0a4dc349f294ab)
(k 7 20 0x47c9b27cb72ee9593688c942ad1d486262648f47d218d9524ba7425c9f2ee9e4693a5ba8489a6ec316e61a940fa47afcbb8984391e32d1b54a6493a5f258f81657e479768723e0870299244934a92532d158e92e70892c9cb71259396e9916e65c74978693644d1f43497244bcc851d4e870a3b1f2a49726cfd4f87d2ed4225d4aad2ae1873f32e3615a4ec4e5e256bf1871b939c2a7))
(br 90
(br 86
(k 6 14 0xc13d44ecf54dc7c9711a3e9672664e8f92a1f53a5b91f29d3650c4c4b9424e94f0d23e4d94ee527ce1)
(k 7 17 0x394939ea5ba728ea0b150992dccb4e51d4162b1b1264164a4aa3a49d2e3d5254850547c998d92725cbf2553a47d371327c4fb54474e1264f58f92726cb789a846a8c335666659ca394cb2fcc1356de4749f44cd58a872a85253d4d593c243b96e4b8cb35497509324d93a4f8953d49926d1332e0b0d0cb425051972b4751b3857ea70c12949d27e3e7a9c2ab))
(br 91
(br 130
(k 6 15 0x11db895647521426ba4ca26474e644d76a1275153848e9252451d4f93a8aa942ee26659c24e9868aaa4e5)
(k 7 17 0xa110950c6c3f4cb4fc97234f548a364c85da5e8fa3aa126ccb91c4c90a524e9324486ac5446c851d1ea9b3849d8faac92c4450a3e12e8e9ab238991f4da224e9c2ad13a4c9aa4b90930d1b32d1d25cfd2749b27d42559c23d4e126c9d30c9f46e5b0d1421aaab30e3e24eab25d1b30c5592ea1276261fb1325c9f46cc388aa450986e5))
(br 86
(br 134
(k 6 12 0x12732c93c7c29d1d44ccb5fc6c24e8fafc9732e469926c96a3a9d0ae92a65a457e4b9371527c5fa4e4b93a4f936a1)
(br 112
(k 3 5 0x5092b272749f)
(br 82
(k 2 3 0x4958327)
(br 80
(k 4 9 0x4c9d4978979397f23e3e8e8bb8d9364ec4c9f)
(br 136
(k 6 12 0x26e9392790a3abf32c4851b1f123354afcbd1f24e3aa2a90d857f1b23611f258f9226592e47d213024894e4aa349791a649b11e8fa364892a5392e8ea749f)
(k 7 14 0x8729c8d62d1d9391e4892a1c493d05252548f24cfd4762abf1ea6a92528248a552132d1d5fc7c9a90e23d2649e4221e3e659554548724d2147e36574bb8e95749d2e5548f196aaa4a18d1f1f29c954c851244954dca74e899474484fa8f9828ea343f4c12a58b93a5c97a3ecb26c9d91c4c9f))))))
(br 96
(k 7 16 0x89a2abf25c93997093849b30c455095f93661a3f3d08f26b1f3852b252ac49cbf2ac8b2648f12e65bf51d4262647d21424c30bb32dfa8ed263625e65cd51d23c9724521255ca4da848498644d35929571124e2fd250849fd766588746a551d8f848d1393a3abf8d893a3e8d996bf2ac97476224d98649cc31274ac7c93a3e47a271b264cb4749726d430d)
(br 85
(k 6 13 0x2851142682435152a57f2711e245235f9964d870b2cbb5093a8a865a849d4f92d24a6ac5482c4d2127c9d26ca15483aa1cbb2754a2750d4751526e231f)
(br 84
(k 6 17 0xbf3548d996729054862a2751b1f1ca5d91e48a3e908fd6591a49d2e8d895a36bf4e9366ac4c7aa4e21cbb8f84525c48cf4f52ec275eb1b26e26a10e592c449392ea5)
(br 83
(k 6 10 0x7ea2a61d5c50a3a8893a65cbd090d54bd4288a1a72c9c3d465a85112765e848619768e9eaa14351193c6ce1)
(br 134
(k 6 15 0x48c9726c272cb246994251d2ee3e49c89474cb356364da8447e5a4da75150a12751591a7c6ac444c976b38a12750f05)
(br 82
(k 5 9 0x44d0947432e0a84c6ce127446c546593a9f1aa968488e6d525d1d2758727)
(k 7 17 0x47afd052a2425274accb5f8bf32e4648c7c4accb5fa46489271b3f49720a9f26d1524e47881234914ad1d8f9278d9324b913474fd2648fa3a7ec14976193e4da7421c9b65a125d89591e6a9971f13f5548f414cb95bf493a4265c251d1123f5867aa742ee0a9f8d9374245d91246a1290c9c65b36849771f0bf234bb0ae4e2ee3e95474971fa5da422ed328ec6c3f50961a749b89a8424f2546c9b27d3b11)))))))))))))))
(br 133
(br 81
(k 6 13 0xcb11556a22f12825493260a8478c34e5325091526099670b147a99305106354c127e6e968e547c9746c99355428893f454e547e0a415118689927d11395521bde2b7)
(br 96
(k 7 21 0x97314938e69c936639ca92986b716e4ea6e6a97e1372fe4f2b47c9532d1b10e5fa749ca6ce517f13a4a84929871124e91c3462b84424c55093625d7e65ad493a36658bf25d0d2752763ab448a1270c0c63ae28496ac9)
(br 112
(k 6 12 0x4b9e250aa47aa566293e7892732cc746c8a92e244974851546a7c7aa84f15491b5a88b25c9f32d5abf)
(br 120
(k 6 18 0x13113a30c834c8b72549f31d7ea1262a9444c913163a2a64a948aa9e10e44a524ba2d2147c4591e97a229096e8fafccb899364ea064f93149c974551f52992ad0ce4f95a44d7e81992b5)
(br 90
(k 7 17 0x12548527212aba5c8dca425d8a992364b94294ab49b1865295aa924e4dc5493c4ccb1ea92a3665a2a6a839c7e830325296c344f8fe81c1449e561f55a1434b92a7d4362a828b19171b4253e658991964aa127d8189749d1b32d0354afcc9)
(br 129
(k 7 19 0xd532c993f4c50bf509aa415362fd3a414d55288fa2a7ec14bf4fa22b70bed55274457e5299213ebf31cc9829aaa918e6a84950e2a51a5b99663841a1d1e6a8871063b23cd526e9d31d2223d2631c932dd3e4a92e12e5b98b3750bd57e31d92ad20ae5)
(br 95
(br 86
(k 7 18 0x23d133f43162654a2c93a2647a5c934849547ccb196b70c723c9549ccb454937ac6c89a2b111ea9392e5ba7493a2b0d11a389638a9268692e4aa7c12f377a9fa3d4d589a4286a3e6296e4f996a106399783455eac9)
(k 7 16 0x12746d0d12e46cd689a7489a227ab54cb0d548d2125e4e6399612a8f98f278d9321aa4bc9cc746cf54e8c73d4c946cb74f8c7264cb8992b27cc53250586a8422d1a7a96e1eb2731d2e9087d3163e4fc9147cf54a9961ea91485113f4c58d92746ccb31d322dcc946cf531d3a2572732d1b31cc94162a47c08d2f47cc99f98ef53f53e3f48f236954152147c9d324cb31d42a9))
(br 91
(br 84
(k 5 9 0x9935444996358c3969aa9724b0518e6a8fd82c4c4293a20cad27d2144c9d394faa1)
(br 86
(k 6 12 0x7a8faa127ea7a5c31ccb1ea6f47e46991ea7ea5b0d26c7e93647a742649d7a94a9f137110c73564713)
(br 134
(k 3 4 0x4ac9f4b505)
(k 7 18 0x469fa8dc8c9398e8d9caa50a563a6c8292e8d9369d12e82c5431e0a414974e91f3954a9f1053567241457131098fa467e8c34883fa1cb1ca491c251f4864e26e44a126287f43a5290c9d2e658cb314fd484d51ca7aa12828fe63a4636424f520d324d81fd0e7ac9d2106f93c7c30ce531d2290c6d3a18723484cb21262a0a4ca431b25c479ca849969b23ea54f95932c83354958ae26a112f11))))
(k 6 16 0x8f264469928d932888c94e98a22664b0cc550aa44f89f91691a42549972d4b849e82f544c914851f2a54225a919227acc5134d89f4e8978892564ab44c92e8d93e7ac3509)))))))))
(br 84
(br 115
(br 91
(k 4 8 0x262c344c94a84a329450c145097eab)
(k 7 20 0x13d116ad0913c58663bf461922909268f8ad4ac6c4bcad8a878b0cc77ea369918664a7e9b09b9a98e30dfa9d0fd2442548b629228731d8678aec9f0c37e93ea709f98ec32749f7ea844d89b46cc96283e91a4992e62992ad8a93e5dc0c4da8c3162a1fb318da2645513254c94d93a78a9444c4e93ec58d947052223149d2fc9f81a26ab1864d94e5093e8294652956b5))
(br 99
(br 97
(k 4 10 0x2368abd49b236fd2eca53247ec4488992f1)
(br 130
(k 7 19 0x47d2532447d034cca53ea4a62a271b0e19bbf47a92e64a6c9c93664a744194b150c52fcc9929fabb14a648e2f10faa11ea709e238542a32269ba3e5292e789324ea2a51adc5fa26142789fa9f28d153266ea7)
(br 91
(k 5 10 0x56c54f52848dbf42b532494914849d919427ac4c48a2a4f997111424b932889eaa3)
(br 126
(k 6 16 0xf146c10646ab4e19f9393853a499768da223c537132265d98aa12368a98aa323651a06a511b4453ecb)
(k 7 17 0xad48cc526ccb18b1b09292e4e9f5ea1364692e4eab59270c0c4dc4422af55f85da2a4ebd5118d9c2a712529ccb56a222058a4fd2e1514392265a36ad22a62997234c856b24994d9c219291c94f53853a081ab5714ca4e489ea70afcc95dc4c5698aa11364549732dea62a8c29c5b67e889971392942f10c97a98aa5)))))
(br 98
(k 6 13 0xc925cae99272c550524e82a5e265358d9514a92e4bd0546c9525d3a50c4c45a364bb0cab1ca47a4e8d92548d272748f25cab4392761c4449d0e5051b6193efd)
(br 97
(k 6 14 0xb52851113272c9c395138fa4e4b92747c974c88db9622509921173765afc1cabf284bb3864ea72362de4ef10b65b92e8a9aa2863652976fd)
(br 95
(br 126
(k 6 20 0x22d5a234863852b2ec93a1cb749662479e223d2a49d2f131131ae4e226879ac6c11f3589931386369913743a7493aac9f2827891670a464797655a6a8da844596e70956cb22705)
(br 90
(k 6 12 0x3d4a72b5354142b4994162a72c7c5b96d4d63682a3e1f52a4b94272c4c455eacb02855a72a368f92b3741422ca129d059ba3e5da7deb03)
(br 129
(k 7 19 0x196169f4955691e82c4c192ad32d213ec7c4dc957aa0a55996992267892aa1a4e972c29289bdb62648a4229a4abd51332d331b24e4b92a44c4c5ea4acd4918d85dbd642788899f60aa70c93952f25f1b25e2655a742828f245212650525e2715131928a723e5e1ccab8f92e5da7c3d52523d5a72a0a44c92c9d2132cab8fa367893a4fadc5691e72a0a8f92a2b4b7659767888f29d3e55a8424a47b962711)
(k 7 18 0x4143d636919ca3d4e148cf1325058a93b1f24e2b472a3c4ca4464bc51f978c93853547c7aa4a8a91549532479227893729ce52452b6d8d8489e23fc6c975b92746c974ec4c3d5158da7c8d91b89a845b942ab03264e55b94b789a2a4fc449b9058f9e24a9322272f538e150a22cb))))
(k 7 19 0x112479ca6a99615ab529d23394cb356361e25a9ea52aeccb25cb6c6c4955a7a94a6592e99274a1899134549f8891f445460bb479431f32ce5558e1262509caab0f56aa23373c606354f1122529ca226a1295ab2f32dfa495233c465a652146c7a996b52751527c5aa425593a78a84a33960ab7))))))
(br 115
(br 90
(k 7 22 0x254c526c972fc275354551d4492a649823e94a4dc4c2de4a4b93252937092129f12e849764284eb0d324f93652c148e92a84885829324d85c63ab73c53a26d3ea114a2ecc9262a526c9f8fa8c84a2a4f8e64d9e25299225497304b728505519770310a4b97e0fe4b942828eac34c936474994e89b4f94664c3464a265fa9c53a4650a3e8692e7899222a4fc0d0d4d976ad14a86982ab)
(br 130
(br 83
(k 5 10 0x24a9d26c99454971fa4a932618b7264c34ea2abf142bb1165dc34a3)
(k 7 16 0x26c9f11f4264a6292e46d1f31c7d245098988f47d369d186bb0b78188510a4798ec32de36176638fb1b102639231f3c4974c9361e2b74e848a124b9e2b789a9413a8ea3c9931e3646d1f44c97264c52867ea6d6e1033c6364c92e89add4a23f1b40d76a1046d2a5b98ea55da8c2667221c9b9291d285fa3f546ab14361a3a4b58e4b91b5098a4f936559470d))
(br 86
(br 83
(k 6 13 0x4748aa26bf32464a5c21d4a5f9931b14a991169b23a4ca748e9371117e9f1764f936559fb0d136a3)
(br 91
(k 6 13 0xab0995d956911564bc4c1f58e55a6c489368e95678a744d89963977111369f2fc47a524692e50a3a489365d93e17d4a26c9d2855703)
(br 134
(k 6 15 0x47d233249325c9546c23493254ab89a648ab14fd23a9b09126cfd639569d1fa8d936a11369f24aa3)
(br 81
(k 5 11 0x12523b030bb52922509278f8a54ac6c8192a4ba6c8e9569d23a4a9564b9771114a9f)
(br 93
(k 4 8 0x81a3e4ac5448c4445c6c8f94a99236a1)
(br 80
(k 5 10 0x8f2449b47c9d324990c589a368f932bf08f274f145aac2ac998197e9f)
(k 7 15 0xfa529e31324448c751111548a2c4791398a5c62a6a8e9227ea749288b529228fa643a90e4891a4b93a62a461928f3e91522325245329b12722a8d4882445647c0d268f92a44c638fa78a3b258d8c52451d47d1b4e84ea364992546cf1439224ac4d32bf23a8891d24e068f92a8d92e4c93a5fa7c1224ec0d164c88b7e93e4d9e2ab)))))))
(br 85
(k 6 17 0x12e9b2ec49c8d89a3e4c88f235124a936a51324d9e29d0c152c2426d8a9f14aa72064de724d89921c9b2fc9f62a848993e53c346089d8193ea314a6293e4d94660942fd)
(br 91
(k 7 17 0x4b91341b142f92e47a7e9b08dcad1d23a7d899114249125dfa4249cae2632661a4da7447d1b2252162aec629769f10af11fa314fd869362161257cbf4fa8448862cc51d4d93e5da130311b455faa323e4b9464d93a89a12a5086b0d034e94a51a22a7)
(br 83
(k 5 14 0x2368e84a9e2bf30c975084bb0d3a4dbf44d92f153247ec442ec4eb0e370d10ea3)
(br 134
(k 4 9 0x1fa9131c9f3c49d474c91097e9e262986bb)
(k 7 16 0x264c131cc332503186849093c63a639323153efd12b30cc78da06628c54faec2444dd8288c6c9b27dfaa324a48a468f92e45492c6c2162b1f25d1d3c5764553548d1f32497315862449510648977151faaa9230925d3247d364253a25d0911a84a3a3162abb26e062153e0fe8ac751f1824a942849e26493a4d932c38983a9327ea54265033f4f18a8fd3251d26512bb26d46a5))))))))
(br 97
(br 120
(k 5 16 0x1d493264914558ea52d4bf24e9d32511434bb32c284b5122529fa50a22b7939771b)
(br 99
(k 6 14 0x495924b9767ea947a92e245053f54a9d19244a6e17672c163e9f12ee13048988513e84a949d2663660893c4dfaa124b1124a50a2a7a89b86f91926909eaa1454e5325118da9c5ba26428a13263f0d)
(br 126
(k 5 10 0x139454e1304d52fce5091a568aa268eadca13857f1b)
(br 96
(k 5 9 0x1764ea26a126d113941be3e9094a5da264b93327)
(br 93
(k 5 12 0x3c93e89a36529aa728895a91346d428886ac8c929aa96c7d1b3951129e4eb7)
(k 7 16 0x12725d093849f1171b32c8297e41996728975093624f1f2562468ec9d7e415431b26d3a3949b8a9150271a47f8dc7d3e46d275283bc6d278682466e86a1289a3b1b32c9788adc8d89706aa7499474675f94252c6e4ea704351544ca5af9fe362749ca3a8928497434e593905284e125c938fa5092ed509795a648da7c46d3e4bc5493c34cb5f992b5))))))
(br 120
(br 90
(k 5 11 0xb702b5324ac4d1525dc2bf23ebb12f4549f5ba94c9)
(br 91
(k 7 20 0x1969294f1d3f448a6231c8f49e4a1bca723e3a9092e49533131971b0a73f6068da26a1274538cb31d4329c4ca3cfd489364bc544c51a4752546d155693a9f11a31d654949927c9b25ca75693a8ac349294265a0a4ea4eab14e245274c93e4ec444693aa32264b62a7093e8294644d054751b4549f8feab25ca3146fd23a8aa9c9f5da9493a3a50a1a7092e4f9562453abf)
(br 85
(k 3 4 0x818913864ebf)
(br 95
(k 7 18 0x12789893a9e9122648a748f486362269d8f849e264ba1d2a5d89b92a47c912564f1332d3249ccb86ab425e93c4c64c750d56892a428ec4d1b25d3a44e0a5da9c9f17645a4e4a99653a428e93e32d2ee10877e9962b61a8d9760eaad2eca74c8a72ed3ea112789a3a4749732e1a5093ec7)
(k 7 17 0x509924bd1a88897a6c9123cbb0fa5dc7c2351f3e9229088f47c914dc4c2352149c9706332cfa6f23d11899225da641e497246268f93622c9723c912ed32a50bb265158fc342965e4c5112948d8fa7c2791e81a3e4c8994fa855ac7)))))
(br 91
(br 96
(br 129
(k 6 13 0x49d1d24e971228ec6c93a6484a6ea516a9d23afd2728e8972d5328d93a84c4c2ad8a51c44e12ecc7)
(br 134
(k 5 11 0x2849726c93bf4e125696a7446d7e4d98e4bc444b8e64dad4439c24b96a6a9364ea2263b14a3)
(k 7 17 0x48d1d3851523a6a91d355028d9ca4d98e2fce592c7c4197694a42635fa8e98e8d8714ccbf31e4a264fd508c74d92546ca14ec4c355768d9362ed239398e49cc7928c52565dc4c93a471b50c242aa8eafcab25ce526c8fa364eb1d8b11122509ca8d9c2a31c25293646932919aa1162a1663625d1b26e2628c9b559cab5)))
(br 95
(br 129
(k 7 19 0x1229387e92e89a4682a126484850a6e6aa4b41414973f5ca8ea264ca746ac54849373960a419fa9f0fe4c91d46d3a8a93ea709e4792e4fd312763e44c97909fa8e9ca8d91d3951b22643a754e44d1d3544f25e2a4fab44b9135053a2b5328a98a4fa1311252929964ba3a49e12252638991b274a14ca0a2b52f4251f414d58a84ba428e94262a127329d3eb5)
(k 7 17 0x1cc4c6823951d3d5259381ce6f6f8283c945cfa7c913962a4bd4e2d55b1b12e1fd278d897508974ec4c4aca0a6e8a94e914964e8ea0a4c9c225d1b4250527626fd12b4de3e4251d44e371112f444e625688a132d93c343f96a4c93e88a26356127eb2cab))
(br 90
(br 130
(k 6 15 0x12b47444996a508d4857641996993549b275150f54852548c99a127ac7515629aa4da7c52a2a7093a4d9aaab43452a1a474be4da2a55a8ce5)
(br 129
(k 6 15 0x1253d5211ab0925d1b2649b2751527c5d9364e997131aa8d91529d13285764e93ead384728e525eba47c97454ab4d9966a92725cd520e261372f3553e107157094f37)
(k 7 15 0xbb4b49b32c26e8fa7d8a6a95a65c6c2ad1a4b9c22ea6746ccb384a54c9361fca525c9b4e8d52649b50c4c559aa52a3a7093e4d93a5092d44c7aa831b256990c58f92e89a864f0925a2049f4762a355098da8c7a98aa8913989424d93a8a91b4f91b96c341ea7349d2928c9b2949d355238f956e5)))
(br 129
(br 86
(k 6 14 0xcb0cbbb9c26f24a6a9fb27395110e1224f52651516cde52a4e728d51127d32d1b38533264e5236fd2366aa7d428894f37)
(br 85
(k 6 12 0x629aa7aa3a90a849926c8ea7462a0a928c58a9c28e93a4d996a513a8ea8c909aab1a22539ca3952125cfd44450a424ba2272b568327)
(k 7 18 0x83394fd2524ce7241c4c8da7ca72428aa262ecbb8912ed1332eaa8ea426aa8448a3a9b27450884a3515aaa3a4ea8c286823164a48a3a8a9961772532cc7c58c5265361cd3a9f1968998e92a3646d223162a4f53232ce162d3e4d93a31546a50fe4f9365d9228d93a519aae58f94f05)))
(br 130
(br 143
(k 7 19 0x63a268da4a869fc63a366a88db14429968d18e8f4349948513354fea126c46e569d11b3f9366ac545d98e9185d9aaa1488c7908a1a1aa18e8a7d7d718d8c58a9364ea7c284894a5766598e265228e88eb162a4951b32d154f9364ea94266949eac528513355210d562c5576ab0a67a91b0a709aa8c78e93a2253e4762a4d89b52956a30c748c9128c9d849aae5)
(k 5 12 0x495153f44e53a4ca4646d225292e25d368ac4ce527262a2a7289ca367acfe2737))
(br 85
(k 7 16 0x121234f5424fda0aec9714a62a644ba669d1395da8448c445dc3484a5a286462126ad048918a8f8a92d908f54b50d8ea2211a70c25154750d4448a93242513a7a5b273f83fa24a1435462471329a528c7154746aa5b214455b1f32ce5)
(br 83
(k 3 5 0x898d52266aa864f23)
(k 7 15 0x44d1b4ca3a44d363d57f44cfd4753a3949d2454a6a9274e4cb4bc8c7094a21c913566e65a124b63e3f4f54851f47509354cb12e6acde26a1089a3a44d36c53549791c448492ea31ea4dccb50a3e02b4758e47d255d8a12352526c31d2e5f47d3231d3a6a997238982f93e658fa4bc8e22ad1764d91346d1d3d55a4e91b4f9aa55d5f4b909212899ab1f1971b26cfd22663a748da7d421aaa11c27ac6e5b0d))))))))
(br 99
(br 130
(k 6 11 0x32d1b264f5324284c9295158d85f284f544d258f9fabb0bb456361c24ea84f53266ea70c95dc348fa36648fd1cd76e5)
(br 129
(k 7 19 0x4bc46cc132e264892e9084692e8d982659f5fa8e83e9227ac4d1d8a81e48f495153ebd53e888974551321cc1025a6d2792a3a4b9f51164ab4629ea4c99211baa9f49918a4c92e9f56976a11827e9963d4ad64a8c4ee5e5d841ab49732c934751113afd5f891508ad264cb284bb3f53e84a9c538c112ead29c9d64a94e1)
(br 86
(br 82
(k 5 10 0xa1304a329c919227ac551f11e539228f8c98e88f32d2e11e8a9ea7d29d364c97713)
(k 7 16 0x1f4bb2647ac347a9224f98a4c8c9474998ac6c4551a3251e49c7d2451f2ed423263a23ccb2ed1d4b92f48e1a2ec8ac6d2523d0d1f47291e65a44974c9254750d48ca132c42a1a8a92e7d2653622c9b2fc97264c94750d4ec4c4dc4ba3647a344b89746ce53e9368aa64cb2ee26fd1322463612e65a1a4791f91a649126e271122a9093a18c8b2649d28d227e8632768d0fa99444fd26c5db9626a7))
(k 7 17 0x23a48a428f993131271b264f522a9788e9eabf3263e7e913214c512c73245213d4c925ce550aec48982508c12849d32cc58fa8c7ea263f532133234498a31447491426264ca8465bf455626e560a94609fa7a99644cf52451d3251121576324509eb1f518ab8e6b893e8ea22bb32d8b0d132868fd4ea2a7a99229511394c93d576394a5435234444e99265afe36a7))))
(br 95
(br 90
(k 7 17 0x70823b851a992b4d51eaa0c2449d328e9821769f384998ac7c3d51a12a419827299d5a8e92e25d3a5091b24c9525c9d5397949dab131aa176998fc148fa36354e67a9324f91f44d8a82c34455ea84b2c3552649d5a32cd54b9374e89720ca14c91d829378a8d54f8f52749f4254e49d7703)
(br 129
(br 86
(br 83
(k 6 15 0x25c8720d292ec9325222c9d97a4e4b992909ea4ac4c65c747ac5497a4e0de9149a4a2364264a3a4ec6c3952525cc94849589a3a8ac44235ea9f)
(br 136
(k 5 13 0x21c934852523cc989a3a7d047bf4952ae269912e47a3ac54549f)
(k 7 19 0xc51154a5229291f13484c905647a4c60a42928fa64c7c21d1695474325ea4992a6091324cfa939769708b4389123526479929099622d2a8ec6c25cbb90a3e10f5522ccb25e264a51523d221555d99645a428723e3625d264aa64899258f92a8da8225d928ea740e59ba1c912ac9523c33a5ccb89a3a62bf44851b32c879b9264e92e4aa3a9f10e4ba3e909967ea3a32c47e2741476364c93e5d98aa1)))
(k 7 19 0x649cb5725d1d3f52f12720c8f32c9124c957a931475923d48d3f5212651d4e94f21ccb996469cb373f53e4849d3258aab20a8fa424259628265a1c8f24d218d872c4d091571f4aa3a4b9134750532dfa4c84b9ca84a3a713f53e62976a10afc9cc555c44659ea4c93e8e93a46d254852f25d928aa0a84a9c21d562451d424c526542c1))
(br 101
(k 4 8 0x385133d47322aa70c2a1142539aa82bf509)
(br 130
(k 5 9 0x11d26418b5792a3a9f394a124a50c6c8f891dbc45a9e3737)
(br 126
(k 7 19 0x4bcc55d829ce13ec9d2e4bc3164e5da5c9322c9ba6a8d2551523c5d86d8aa22914c92f2ee3aad07f93a745d9ca9baac5d8a7355324aa3a4e937474bb4b98aa128309045a1ce123cc508d3791e62916931c2729228891e9527c9d048b0e4ea1b27439264793e62a655a1cc8b10e45a265d91e72d049927d1d31542142bb09328533134749d27d4e14e95a2670d06131b)
(br 83
(k 7 18 0x5db551513745ab45da649324f0d47497274e113270a845d9c30912786a2a91a4a49a4249d421418a92786a5644a3a4a99249a424fa355a25e9093e50aec934c93a4ec712451d4548aa3a959924a8e286ab4994849327c9d8892b49450a64934451d276131b)
(br 134
(k 6 14 0x17649c4c46d2784a551d3849925c1ce4e4bab4127092b64e9d454709424be369f0afc9e3eab25a8d94546d554c98a4b93f11)
(k 7 15 0x156874fc10e99abc544b55755843d0cf51228e992ad8ac9c56a131b0abaec95d053704f64a48d5d771f3251d275561c3251767090e8b0914391e62a4249c6d1d25c8da462ac8f3692a4dd161572723ce1489264ba644ba755b13043b04e18f9272ed1d25d093845f4e14695a909263852a8ec6c5d92e55a64939924ba7626a108b489264a893aec91455324b8939271324e915591b4e884a36bb2b53f11))))))))
(k 0 0 0x0))))))))))))))
(br 89
(br 122
(br 85
(k 4 7 0x1092131714e972a4b53f4e5)
(br 83
(br 139
(k 7 25 0x11b1e2a12449924c97aa51d25ca52dcc3384264891868f484cd244a124d1d8d92e5b8a92dd3547491484f125d468c82dc852eca1256367f529c30516324ca1939e28e92e5b98670c345b98670ac4b9a462652e829865cd23406365b87f52c245d8bb3348724542499522a493232549e266cfe0a8498670962b9122e90384de5d92e54b254674ad42a60274a125bc543493f2850d6199a529d25a9c29d)
(k 3 5 0x669ab27414c9))
(br 128
(k 6 18 0x4ac914248f25d23464a52b499454a93c4e130c5d9e2484933c55a4c91b2ed0950a324e9524f58685afc5ad328ea328aa2e729c245d0b2a4e51fd42649173955a5c8b75191b57cbccd)
(br 130
(k 6 15 0x1670738d9e2b724a5bafc5bb144398aa92cec9334b509124d1f42d2a748e94c8977893a5096a3a552245212a49928ca1294c50e12e496b150b464a52863b3f5b99b17)
(br 92
(k 5 12 0x1412d49f3c4e530cb128cc515ea93844f96e619ca2bd6a629ab09)
(br 91
(k 7 13 0x49ca32845aeaa6aa3a3f9274b9430b2943f8a49328a94685c9d2e5087f285870d12747e1625d0d7e93e8c98650946f11275f9425194a6a8ad4649d30cd528ce5284a585aa4958e507f85a1a9793a4b09)
(br 112
(k 7 20 0x874aafcaf15f0b494579864ea5e2fcaf26e16993f423690a3e8724d1d5f93e4b9233c50b8b9924d93aad192a115ea315ea518612e8b942bf26ca585946a90973f50b30ca14657eb111725c9d26ca14c94652992b5)
(br 90
(k 6 17 0x12e72afcc345d193a49b2849d28cbb0ad27d1b2757e4da2e529ca509470b1762fd5e5193e50c24cd2a4c9)
(br 88
(k 5 15 0x22e8c93e619ca265293a491274c324b1f0e593c6ca127e127e91b8588dc2d52bf)
(k 7 19 0xf12152a3e9173c5328e92e4e93e8c9ca6189930c9f274e55084b922953a445d1f3a4955d9864ba649d2849f84850a2a78c9dfa49d1b2651927e3fc5c3a98625e2e9d12e7ea1a6191746d328c93f152861624e4ba2e5093b0b54afc9382b4e543946958f8f125c12ead30cd55fa643c4753351d93c551926c9f294e51d272a84a38585f9aa669367294252c2d5228ce51ca50c7e12af))))))))))
(br 91
(br 132
(k 6 14 0x91a5c3ea3651c0492bf45193f27ca548dfa8889730ce98297e55b9c7e94a62b84738e7404e9345fb0d0ab3862e73a9c3864ab1)
(br 83
(k 5 15 0x3f52f11d19d213f94251a22549c21a25e95288867444a978c6ce1828a38695658c5ce7)
(br 130
(k 7 17 0xe722e73c74e13948f8e95e93a1ce9b46474af4d18e8e75298a7e9ca70a8c61a227089ca45233552128c99284d1384a514aa98b91f1228fa949914b1517a4893270a3ea317a8fc3452a7ca1444a97898a475fb1b)
(br 98
(k 6 16 0x1862573f2fe4e970c34cc6d1926c395864d95a9f05f8e70b9391d306366aa3230d3e4dc54918919b97a8dc4473a468d9ab0d28ca5344ab)
(br 112
(k 5 12 0x7f50a328ac6ca323651a2a4f9864ebc4a53045ea2a6194a51982fd2e4ab)
(br 120
(br 88
(k 4 10 0x45d1f4751927ce714a7e9ce4db0ca92e4a3)
(k 7 20 0x2b46f0d152a431b25c73b0c8da4a9914b1926c9392e4ca3225e03170c339e164ba022f52147e36569369d11f8d92e618c3404a54c8a58c93617ead15ad597eb492f018bc5461a369f0e7619a224ea52fe3aa1237112024f9d27e84da2b0b4057a50a8c7eaac8b84ea44859fa7392e4e12274a02bd27d4625d570d0964893e39ca180956b925a858a5404a12adfa2655aa9))
(br 126
(k 7 20 0x1ce4897a74a748d97a994649b1324d9d3150974ea7cd1072a44e79384764e91b0c911fe364c91b8c93668a84619ce8c899454bd4663668c449f93e72a36a31466187f50a9446ce70bda4a464e46c9b51c34939ce46d194893e6a9365291b5189b8892546ca326cd527e1a68ac42372739d016194a519a2a92ac3997a728918d94a559cead)
(k 6 13 0x928978bb54d1236ad237112370d2f452aa46a982e522a6092ebf272549325297260917265192a54268b0cab))))))))
(br 85
(br 112
(k 0 0 0x0)
(br 114
(k 5 17 0x13249a6cc1274a12a4d52b460c04a54148eaf44d9426aac4b92d4c9)
(br 128
(k 5 16 0x11708f3c49f2859a609ce39d17284d18494a549d239d728297a21d7f0f)
(k 7 22 0xe71fc1fc531bc974f9425a9722d4cd2b4a12e5a25e95252c3c8b89f1aa4c93ae73c5152f4a12950d2a4cd87c1416c8f1359c91293a4688b4499464a9274abc5447c34479d248a0a8ea324c93b090676898a4a9aa4ca128ca1a4e8b12649d569422149123c7f25d19274f188a7c92a1ae72f61efd08ba328693e8a97a54a461e73afc5f83f97f254461e2d5522457a5394ac909126ca11328cb44bd3561ec1))))
(br 132
(br 88
(k 6 21 0x3bb9c479d249a3a23cbb738711d295354932ed1d4ba370f2371921e9b12539e1e4da7c87a368c9ca4da843992e50a364f9aa72c2c4a9cb1128c73a9491a22859424fb343a93ed129ce1)
(br 90
(k 5 12 0x8b9724d95e6894b0f10f1ce4a6a9425f94e5db9cc9334e1)
(br 112
(k 4 11 0x324cd2fc42d2325d0d2857e8894efd414c5)
(br 95
(k 7 19 0x2745da6493284e546c1b49d4c9428cc5c57a2261b9c6085b2bcbb1869fa4657a5ce94c9238da32728972653a03d2342c932ae97474e546d194f857976995091939442ce948c8787a36489764a92e4c62250a664e42dce1232749127c973a61e73a64e586bf4c913f2751b264c38b8399768dc8c29ad59ac5ca126b191239a9d27e9224992a509829d26a9f8791b39c87a3673b56165c5cb01)
(br 114
(k 5 12 0x47c21a6aa75194444ba324da1b012958623a4ca5d8b0f29cc9)
(br 100
(k 6 17 0x389829921a92a3249a551d132c346d0b26daa43d9a43ce7508e7518e752891a428e9868dc5d4f01)
(br 128
(k 7 18 0x2464c93f7ea2a509866893ee70e729a4b493435fa974e9424da320873391e9195e9746c7ea168d936996089d4359a749a30f1366a93e45d9a68946a513f7392546ce98790f28d17529a246d19345fabb0cd46ce930cd18ba9c27e8b94ad530dce1353c94a61b561e45ca13354eb9)
(br 126
(br 98
(k 5 10 0x10e499d28e8454ca3248d19274cd3461a2464999a68a1b574f97697)
(br 83
(k 3 4 0x2ed1146d05)
(br 134
(k 5 16 0x30ccd55c8f2455e23ca139cc34b9d30f46c87a6d19186749ce8ca7c9d28cd1)
(k 7 18 0x39d0f464494d54661e48a364d9d29512a215424ac853549b4cb0cd113d7386aa3b0f39d2e205d28d8c32451b3a53239e0a9d0ce47a3a6aa324d91d465a273a7c4151d4646aa561ecd09eabce74e92a8e89d39d3e8d8c14c9aa66c446aa36a324e11d40a849787a3648c8f46c914c93d46cd18891b39cd582946bb123739364f9276693a12591a0ae75d946a5))))
(k 6 15 0x10b274c530c4392e489264a9324da3668a2e529430f0c3879768c8bb51a2a5294257a16495a253b9ccd)))))))))
(br 128
(br 83
(k 7 17 0x97324e90a54651d57972264b93254254a22bb30c518bd90a2a8d83f99278af4918e837a2a78a8d1b275720976ac84f12649d508e78883fae5d220a8e9226893a23d1d24495274d1a1c6d4a14682d0d1d3a61a24cb92ece95480b7432a6be7f6192f4750d2e4c370c5ce5)
(br 112
(k 5 16 0x7727d0d8d8569224fa231b32497464c39b91b8b8975082666efd4555246d76265372860abf)
(br 114
(k 6 15 0x137284ad3050d1824c97a82a228da2a4da1a13a48926609fa974151b26e165c94a12f2b46cc12f50d4549b2e4a12a4a598c3cbb)
(br 95
(br 130
(k 5 11 0x4cc5ce727f0b0979b9ce9d2329f9ce9f11b8bc344666e73976a14450f13a78a76a9)
(k 7 20 0x7ea32c30d54666e73abc579173a6371108dbf4a13c424697926929429d485aa8a9928b9e33515d48d1b3c53b3161c3c579864e91b45d424f9578886a94298a2ac3879930d25e8798625c9f50a328b91b27cc14e8af46e2264a1a73c2c92a1e3f58650992a904992aaacd4f122b31465864943c4e961bf448e4a4ca1e61cde364d5192b62e21d178691d8590b73992bd))
(br 92
(k 6 12 0x6a8a38b986e71363544dcc53e579e274c3c28d0f3a4c373a9455d0f3c5ce4f8e7889d26197b0b15e8a99aa921e8b93661a2ac1)
(br 96
(k 6 13 0x6188ca3a50a22af1fac332646e717a64a368893650891b0ce73a6625dc3c57c345789897ac339cd1878e78b8e74e8992628ea36fd2b49b3a5421cf0f2f62215eab992e751a1b0b)
(br 100
(k 7 16 0xa55db9c355230cf599a99a8c8994dc3c73aa47393187ab412e73b561e8d9764c9365489f82a84879ce6a9364c4d546d5b111cea321e73a3239d4a45d4239d4639d5230ccd88c2c73873a6cbb878bb50a1639d470d146879e2bd)
(br 93
(k 5 9 0x8ca3a8bb9c4659b0f12545dce14266a2f314161ea5117738cd87c3473942a9)
(br 86
(k 5 9 0x9da3a28d7a50b9c1e5173550d3c59b0f085a8dce0b6cd879aa50a9473a1ee9)
(br 84
(k 4 8 0x2bccd098c3e22971faa13a4a31ce5199aa5)
(br 133
(k 5 15 0x3c92e529428b84f92a7925d112949b45c4b94a4c9368ba858625e6274c3ce70d18ea1abd)
(k 7 19 0x9f9354ed3f3a646e712b47a2e8aa424c922989aa13b353f49145d152468a9cf314647e9224ea0acd26cf14b9050bda2b35446468d85ebf59b595789d13a689227892666a224d9578ab0c6a9e28a99b3139d3e4c491a2e4ea0acd509d30f117355ce1e4e74649b45c4d93e98a2e66a74d5186a13a61ea51177384ba3698b0ccd262d3a5e9b45c4ba369899a9d27c25d173c49d39d0526d86a13a61f0d))))))))))))
(br 96
(br 112
(k 4 8 0x4ba7e24488a1a9191e4ca5636bf)
(br 88
(k 4 10 0x30c990bd0ee4ea4b2361b9c3eafcbb28cd5)
(br 86
(k 5 9 0x10b23d1d0af92b9d1b26d1124ae51253449392a8dc3ca32855e75)
(br 133
(k 6 17 0x6198a2bcc3314d587a54e51ce879265fa5c5fc6c21a364949130e567292e62a649b1368da742449b30e625797b1113239e56989d24da843964f0d1caa31d2d1)
(br 134
(k 4 9 0xbf3a4bd3444b98a4d93a8c9a27497b0f)
(br 135
(k 7 23 0x73a4d113544f525224e90adce7297e6a98a91a22951844798a8e9d26897e9746c9a9aa94a467292e8887d619226898a8da64448974a9a225eaf3957a8dc649b1865f89b2fd2e9d11d444d55e8a08f244a4a9197e8898b273a52a31491464bf4b8c3244c54c9371524e4b9d268a364da844c9224ba628e9258ca3668942bb)
(k 5 12 0xea8896d245327493abf2f4d11194452a62a3a2552e5f86f4c8992fdaa5093ae7)))))))
(br 112
(br 98
(k 0 0 0x0)
(br 126
(k 6 17 0x13748d1129499474a91864c93a529525da8425d1b6197a52c2ca705e90e7e25656a5494c948f48c48c2d1d24e48a65152c44c9424aaa49f035939e2bb41636bf)
(k 7 14 0xaf2fc9b2d515284b928c4ca225c99a2bd4628cb95089f52c2c2652a47d5e4f9430d145454a14161a52a9c4b95e4d9725393a5194244616a9111324952657e8b93a548973251742d1d284bd14f9397aaf26c9d27e1aad09527cc325d195f94e236bf85952b1)))
(br 95
(br 126
(br 130
(k 3 4 0x874748ecdce7)
(br 93
(k 5 10 0x49d1d454a13c49f04ca451d2864f1b23a5093ee71ce8eac4e5)
(br 84
(k 6 15 0x24f0b1293a9324a64a478ad91c6c97186e50ea21c953c51148c8f4ca1612343b0e370f12a4ba4a236c339c7588c6423d329d07b619224e9cee90e72bd86a112e25c9d619ceb1)
(br 133
(k 7 14 0x5ec7b12a4b90c474d593c6c4891b2448dab4d55788790d2e30c952bcf188a646192e244af3c6229d0973155393c349b90f4b95a9f21a30cea24e4aa36af4c93e2b5e2a12364f89d2549f4450d2b52e6aac49fa1ae7)
(br 115
(k 2 2 0x24e73)
(br 141
(k 7 14 0x93b0c4fc7448a6493c641e2869fe4e13197a3a869d3273c5229d0c53e9321e2914ec4426522ad1864893a3fa84929aa629264a94248d0e9bc3c4ac9123d7a3c4199bd32509aa247278e87d2651d889278ca1eaf)
(k 7 16 0x9523d2335448a4d1d08f48cfa569e2973a413578a466ac9d5e5dcaf4886290a8aa4523889714ba64929d262c64618ea4992e7495a24cd530d23245329d0976195e78c3455e5691a4a8aa1a789268c9238e95a9f1868ea32489ca4f83f2b52e789d2a124a49a3a8c9e24bc97474e530ce94349f489aab1)))))))
(br 130
(k 6 14 0xf12371f39c3a65625ce78ec5c31a3262c3443a3e7392b4762f151e28ca3e3a4e78ea7c8ca3e73a2ea122f1118a2b335455870f11b45d0f435d273c2c859d273873a428f92a50a755ea917ac921ee5)
(k 7 18 0x65444e915e58a545dad48e96a9d16a749771527c649cead24a7496a4452a5d8ad3a63a4ba364d4a925c9546cbb4ca322b4b52ed198b8b525cad2a53a46ca92ecc9588ad2c4bb324e94f9424751b455172c4a10af484b13a64a4a92e9d27cad86c3c578fa8b86f24e4aa650d45d5a649628c8b12651543517618c34353a21a8ea32af5a8b52c4c92b53e264b15084c96a8c99315549cf0b)))
(br 114
(k 6 18 0x264b525c9f4450d04aa0a4da74a924b1d2c51b4450d464a50619d4e92652327d0d13286a749b2b52ec52f61e5dbf4c9)
(br 92
(k 7 16 0x24e8d942a33a4a9444c32223a4c34f952579a30f11f5798a47d3e39d4223f1b88986354a916aaf0e9629869f136a1222d18788794261b9d4a0a3285113a4a58dc5d4e43cd11ce8da1e8c93a8aabc74a7ca11ce50a94a298aa930e164b4af2225095ef13a50f5d8af14650a9d9b05)
(br 126
(br 88
(k 7 17 0x773549b27ca52a4a742c5359a264ce4e8c32b49f2544aa3a489e29b464a14b89723d193c491739d2265766a8a111e569aae73a54a25d5211e9727c9b354e9868772b49894f95a1678a3d193a4bb3557b0f)
(br 93
(k 7 15 0x1227498a50a226ab9c4a92e21c532f59a8d8af4c89746e3239d1d3c4e98a8973a51b265154f8cd46d430f1157399a494952449292a8cbc4a13361e4558a48daa51a942bce9033a1c954755f1573927474cd46ca11e31587857a36992f62251ab429cc515f0f739426a946a911d39e1f05)
(br 86
(k 7 18 0x17b0b21662942e71351ce92a5291af42457b1d5792e8d8579d4bd254f146e220231d4d819d5e994e93e25d1b274a93c5430f21ecd14948d5e4d9311864a39d8a66942a51d24b8c527dce18557c9e1e5099b0d)
(br 84
(k 6 12 0x4bd1b18621d4223c99464e917f465866709b39a742c92af12852f0f1365293a21c4da3c9d464fa828f14649392f2b15e7893a529372361946e71ce51a0aa7)
(br 133
(k 7 18 0x66b269724d153c49919a4ea4aa309d2551b4566ebd4444e99a6a84aa4e91b149924cf1186499329d2bce94b82559a792ae9746c990f24ba753e1c48725c98c6ce95088e9e4d55ec3c4889b4948f355324992a4e90f8285155e489468aa0a995e942e71aa46d1d354cd938af7398a39d46a525a4897a3149f285cf0d)
(br 83
(k 4 7 0xcd25511434a52568c92286a84e7)
(br 134
(k 7 17 0xdc4be6a8f579354b9d30f17b1b18a17aaf25ce987a369915e43e531913169c68cbce987a6c2f493936af25e1e8da743c9ce8da32258e72f4ea4db546a8de4b98a8c9d273a7c15e4992e8cc3d1b27c9b619a24ea848d97a68c44a3)
(br 82
(k 6 13 0x3c4e719a6a9862649115347b0cc5355ce4f9361e24d9d20bc953a30d430f07d264a130ce987c14a3)
(br 135
(br 136
(k 6 15 0x15162a369515119d2324d054ba36669f4d108da0ac56195e991a253cd148d194b9ce9b3c45fd864a93682a3678a74bd)
(br 80
(k 6 13 0x870d54150e44a3acd3443892343a7c669864492a4992248d311fa5c579264bc64579264ca6ce912a4ea0a4da3249a3ae7)
(br 79
(k 5 10 0x4c495669e4aba5c25c8f2bc9561a6412b233ca6d19105354f212361d5d2e9d23ae7)
(br 138
(k 6 13 0x335054a9a248a3a74abcd512a939ce499d26a9e29710a2f4d55792e82a643355e4b9d268c64739e28c97a9b)
(k 7 17 0x9110549a464883ca559a689aaaf11d4b48921c9fb35273a522579272246290a48912cd3a52a24505224e947523355ce97095669a26ac6c0f291c9c915e9aa24aaf244c5355ce2da13a4e78b0caf4b89782a36991271e2cd3455e4ba3719122474995789139caf4b8af25c951cf538ca6c97a0a4de3a49d1d416466a9593c43e9226aa47272b71d738479e2689328eb0d2e8d8972447892eaf255369d)))))
(k 5 9 0x245253345e93a81264954444e9a24c9d2a117a3a525445327893e4e942e7))))))))))
(br 130
(br 102
(k 5 13 0x972bd172850b2d457a8c86af45194a47a42919224e9266192e88942a7)
(br 100
(k 3 7 0x4ba2a859769f29d11)
(br 84
(k 4 8 0x23e6ab9c2bcf1739426ac3c3a5870b22ea7)
(br 133
(k 6 12 0x10f48b9c618e99f93747e362f473515368c8d143e2aaf1d28d9328c93a9f1d268a8474a36a298aa321e47e368aa324da2e30d3a6291b5191b26d42a523f0d)
(k 7 15 0x4751930cd50de6a97657b9c39cc38fa7c39e3e8ba8447e371123e46cbd2ee3a62a8c73823d8b2b236f12869e6a89b1426aba4e78ec3c3a5ce39d3e314f146c7395e5ac761e45cc346d4247d1731546a511d878e98d90f46d6a39e3258d3646e2e2f53a25cd14f90f26c9d345420fe73a32af2d5762bd4630d1162c3412b3a4ff1b2eca14650d287152d51128e2ea7)))))
(br 88
(k 5 11 0x49e1ae72be5d9378e9114b9ce26d19869d30f1865daf473a9ca9)
(br 84
(k 4 6 0x1cf15262619a292c3ca7)
(br 133
(k 7 16 0xaf39cb51364750d57af444a468c9364893e86b0c4bc5c5aa84869429d11f254a1455193355f1b23e668e98799273a2b11122ab848c9cc3a1b1f255112649b4655e8b893b9d174e9118a942a322a4544b5214564e87a3aaf5e96a6499a5094126622ad23a4757a4a9868b9362bd3a45d421224fa3266abcc98d84c93e4aa36af569571ce4c992239368b89f8acdd46a5)
(br 135
(k 7 16 0x17aa8ba4c310e74c6c25e6a991d261a37190959299a9b12e66c5c8e8e939c95928993a6368ba743e91e30d1d1fd193363674a7c9491d4557a5a9926693a0e62550d9c97ac92649d4dab44ca848d92e57a2e56a2a264c34649d5e9d3110964892a6693e475ce1ce9fa3d1b47c958c9364662e344e92f62a2aeaf26d5a4d542a513250a3a668cd8895abb)
(k 7 13 0x4751925cbb11d4663e7396aaf04dd5d1f7398666a7c4ca847399a2ec9925ce74662e4e8c38a93e39c9d27e22a723e8b8914e8e92ee2a47d3e2ec9950a8cab8d125ccd2d55e4f942474cd45ca12d576ad)))))))))))))))))
(br 104
(br 128
(br 132
(k 6 10 0x1cf1d0c173a1ea540c8d95673a9c43d9a89a070b057a2aa5434a773a8c42cc321661c5e3a89adcfd)
(br 133
(k 7 16 0x2349f860a4b1d44d7a88b9ccb060abcb932e9f0f22696a5e6199630e1ea50a37398265c347e8e789aa44b4a973a1e25a4cb9ccb43d4aad23a549fb0315a5295253d3e81b3446513529825691d434a97399b17)
(br 82
(br 135
(k 5 12 0x92a649727c9d196b93048c972bd2328a89726626669964fabc47aac4bc0c4799aad)
(br 102
(k 1 1 0xad)
(br 129
(k 6 18 0x42cec39d19254939dc54f116e17c8ca3c93454b31d14d8ea5c8ea331b22a9911b8ec4c2dc9773a6c97b2c8ea748aa324b9324651b3c56e65a8c8ea265c91a4d98251996ad16ea9)
(k 7 18 0x494992a5052e4bd0789fcb98d92e60a32979ce4dadc2256e4c93a8da0a65abc3aa3682a7c4b9ce09999b9c9d414cb57c4c788f146525244c122a54a0ae78b996a30972e62e4bd6e89a9c0c147cfe2eab22e8d9324d967899822dd5e25cb946d3e45d46ad))))
(br 135
(k 7 17 0x12e8a899132958999a8c8fd334974d8cd4eabc6695e738af39e9e9f20a4c84eb351b4655e8b97b110cd2452146d3acb1968a95e5e9ceb90fd4b9ce1554b9ce8d9334f88843c8d1b26cb92bce74f9175daa491a2e829521662673972ab0e74549d9a85ed049d3e99a5cab42f51b464cb5787d899728a8bd868b955b042a5ce7e99b03)
(br 126
(k 4 9 0x11d2bc9b28d1927ca930ca2a26819468d)
(br 102
(k 5 14 0x1e29fa3ca34449730cab32d1544cad2a41fe870d)
(br 129
(k 6 18 0xbd089c74b93c57a86b9c8a84557397b9d1923d212ed1b4463a89a1a78adccb16e46a3a4ba364c88eb9c95265134d91b265138893a45d9639e1a2e49d434cb5188d60ab44955aa9)
(br 86
(k 6 15 0x8d091455338eb9ccb17273c5c4ca748b96e2bd1ea71ce9f1ce8b9824e9521ce5f1179793a60d9cfb132368b9174ea265ec4432e2ea323648e2e2f56373917519830d0c125ca38b996ab)
(br 85
(k 5 10 0x6b4e50d2a49d29cf113a538bb5ca264ce2244e1a2e54639d155499717)
(k 7 19 0x8d936b727424a48a422ae9b5b9324eb9d7a82996af20a9f0bd2e56e4e873a3688a0abd274cb57c4c45c9f5baec2f49d2e62e65a8c3c45ea2b175b96373917304cb51c3448c8b4551924d72619324d830d7a4a9324b9cf17829961471726d3a45c41af49b276224153e32e262468992e659468ac5ce78688f28cb957a9c39c44c4ba325dadce78b93e51a360aa9))))))))))
(br 132
(br 92
(k 6 18 0xb72255b2369290e21cb54488549a949530ca72ad1726caf44d0f444294b52549d3349b445133fc0cb1)
(br 83
(k 5 9 0x2dca327e52a228ba26e72ec8284da94b544d11739630316efd)
(br 129
(k 5 13 0x8bc150d2c44754a23a8aa364da95115ba268699a5251529e85c950d5a962e7)
(br 126
(k 7 22 0x4151d464c1176244cdabaac48d1d46d192857665a7c1d2adcad3f2248b26d1348c9112ec346d192852a4e982af43443c2c2ae99c8d3125a8f254a13a51d4649d4b8972ec9523c9d3a51d4651b2853e85ac42228ea5ca146d193055e2856e51a1a04e9dd2eaf2dc87a366595ea129b0b28d6244ca30af285112ee1e519dd5727)
(k 7 17 0x8ba16b7091942baa3692a16b54453e8b9970f12e4fa1ea514a5a9225d88d5b93eab2568ea364da265da222ed1187abc27ca126d194450b5b91d8ba8c8d92a74a424b9420e31b4952126c95474974f88f2451f26c976190b4fd1525d190a39fa849b5788aba4af285562bccd898831494762a5092eb523a41a4a478834890b8ca2a4b936a52ad135ba22e7)))))
(br 133
(br 88
(k 5 11 0x21ae72e50f2f4939324191a10ab7275422de2627caf5497a51a06fd)
(br 136
(k 4 7 0x15a4aa3a65866a472b57c3c4656e659fb03)
(br 126
(k 7 16 0x92b351d3a4c132c61982658cd2551321a48a268da648a93a869d265ab5e24751b3c54228547271964a93a57a7c3a90a2850d594c1495325791b568e94750d32e2a234a1494c1518a3628992f4af2b49b2366193e74c549393e50a8cc597adc788b746aa42f4e957c144c4893a4cb284c54764e8298303)
(br 96
(k 4 9 0x454992d44792774adca143d0d2e4cb)
(br 129
(k 6 16 0x245174650d3c5394151d274992a49fae48aad4ad28426c8f485ce74a361ce8fa4517629965a8e93c54a39c852d55a20d2146ca34354224e56a4265bc572454f154a0ab7)
(br 130
(k 7 16 0x18a5a9d25ec6c7394d11e49a324d99b3f8e996a313f0f1194f93730d6e89827e8a9e2e7316371d5189f65a94334cb28de24952b078a2abd24d193367e52c7513435ce39ce987abc78a9e8a98a8999aa913f8f9468ba2a23e61add0f52a260fe52c6c9babd1343dceb9)
(br 84
(k 4 11 0x14a23ccb24d324da2e5193e5c89f43d8715)
(br 86
(k 7 15 0xaf3349d45c5e99b2d08992aaf93931739d22bcb75aa2f150e92d4e73355f0f23674a9a968998aa7c96a84989278aa3a8f93622e26748b72549b4ca2e5099aa515e8b96a4e94265a8c479268d9278ea3e5351f4c93e4d9468b93a6696b0d)
(br 134
(k 5 9 0x44a26af1368badd1515e5ba2a4da2eb511d464a13a6368a9869f17a5aa324d95e8a996a3)
(br 91
(k 6 16 0x831cc2d4a58e97248a42af14f2e5319391a4c4b990a3ea30a348e6e8fa431b2649fa6289c644751f5293289a331708fa2e899cea58ea84a69329f23a4db0c2255ecb)
(k 7 16 0x13a2248f49a3e4a8bd23d4a669213a495997154c9158c91d4d972af0e76694a5356a5c8a561a7c32c994648ab0d5f1308ea255e73a2e74a84479778fa424aa2a4da324f932244952247493ea1c54992c719578894549547c994662e2d54247d96a3)))))))))))
(br 126
(br 130
(k 6 12 0xc545932c311e1767d898a91f59aaf092a36c32ed522a55e74a7c2bc954b93e3153665a22ab15e4ca3630d3674996a12f503)
(br 88
(k 7 19 0x1d2bb494a924ca721a50b349d32cbd46c28646748752148d2548f4651d3a4ad15e4aa6c9d4b85d9d2509d49291e5da649d4f89f17523d9a9724674c351913598c449d55820cea4a9329711b2bd9a4ea7ce92ed525ea070f0fa518819d28d9795eb7)
(br 91
(k 7 17 0x89c8c48aac2252325ce930e3aa114f8ea8c42923509d25ea9ccb11a5094678aa4af115284ab314cb4dce9a08af2acc588a368189132d4ead10344d4244d328690a5e9374da2a2851d4f91b505520bd8e93f1b518c38895e26e5dc4d1b2a5152070d27d115692d2658b2f)
(br 135
(br 129
(k 4 9 0x999e298a32889431d434e9)
(br 94
(k 5 10 0x2568f3a51d46c48a2a61a370d0778ec643a49555a6c78a748c95711)
(br 84
(k 6 16 0x1862b48946932478c32b53a4892a62931316324da5c43a328aa4a48a3625d9a578874d9769f246bb97657aac46ba4a1)
(br 134
(k 4 6 0x116bb2bc9f3046193e8d)
(br 85
(k 6 15 0x3a4c10cd4686097637a44af8e98a3a53231632304af254c518b194d8af314ad254994ea5c3fa464591e4a9766593a57a329f0cb2b4bb4f982a108ca6f1d255366693232d1925c9d4f95f11)
(k 7 16 0x26a8e92a47a22669964d93aad10a4592e26d964e91d3351b5da7c4ca3a6183ea651d244e932cf22b4953a52e48cc18da324dd1d4646585a2c91e449168aa3a8ca5e22182994d83c4fa92897479228db0cad4e861d551926cbb22278a3a8c9364e9f4e94fabc8ea364d91d78a3226462c649b2752e12e8d9d2ad2ed3ea1))))))
(k 6 16 0x111264a929c91435152232d46496a74e913a549964ba1a569d240a84f12f450a1a2852a4e9e28c9825eaac659868ca2654899435193c4a92b5431b)))))
(br 88
(k 4 7 0x4c47b294b72f50d21e8899a2d4972f61ae7)
(br 96
(k 6 21 0x43462c5ca108f529368fa42899762ed7a86942b714a9e95a11d28d6e45a4a5698a489264aa2e5aa94e944e2a10f13889154461e50972e7)
(br 93
(br 116
(k 6 15 0x47c5697b0f27ca330c3c95694a225197a8c942548a94acc34a51927d1b284bd578c546d0d2a51d4461e53c1415a8692e54a3250add0f89c0cb5)
(k 7 17 0x11b474a111ab722644d4f1705eadca18f9862f42659a5e92ea78b8b72863247d3e30e2b0d1866690e8b92546cab45d1f0f2d48ea2a47e0aa316a2d59a53ae48f91d8b92e5196a66a1ead0952d4b98b88787aa44492e82a365e9524151f25c38a331321cb55ba1f03))
(br 129
(br 92
(k 6 13 0x66ab4a32a505464829054949b484ad8e91d486368c996b743c56a324949124cb546c5196a9b464a978892adc9546c9d2a4b1913059f91d2a50552a1ee7)
(br 91
(br 84
(k 4 6 0x22a82a9492a0b1328511)
(br 86
(k 6 15 0x13173a3f1523e4dbc4852628aa42971231b1d28ac5c8ead416b1d265e274c4c78a841f49b285cf0d25f112624ba36cb)
(br 134
(k 5 12 0xa6a3e88a0a74af4b50f29b273151365aa0aa720aa123a88a0ac5)
(k 7 20 0x49d2111f28de213152a5e51bc522909971d24e90a5c8e8cb48c6c789564394a8d9971923a82ad49889094af18e92e4c89cabe47a42e78ca6c47d278ea4a8c92e9096a4e50574c5c8ca0a2951d25c98a65cf1522a73871484cb46ce78ec4c475138291d44cb562a8474a2e65a0b110914863a1d2e72d62a39c8f8c91d2d60a47499415213a62e4fe2610545ccb52c754239e22a7))))
(k 7 17 0x9d465172b51126278aac7896a44e0a2267f22d3d2ee9fc14f1928e95693f44d3a494e947505265173362a25ce945499465052761a4354226c9d8891d2651b20a869d27b2328ea2f15105434a14563ab544546e72aa56a3a8d9378c946335198688f434ab4162a2b4a13a4a55b56a8891d444ad28d1514ab532c5e91e65c162ea71962b49eb14f1738f1284e7878ad3159aa9)))
(br 130
(br 92
(k 6 18 0x87484b546c8b2352524cc3475131154fc3c8523646a2eb723ea304fd131726d135ba1ea52cea71468c8e28f830ede5c63e8bcfd1226e516565ec6d1711b5bc748da2f1944c9b29d4a889118795ee7)
(br 91
(br 84
(k 5 12 0x4bb9cf127ca123e7391f0fe57b9d2332e3639d178ca94959d265ad457a2f132371123e74a2ea3)
(br 83
(k 5 11 0x4341d2f4e94851944ccb4ac48a268894686b9cab)
(br 85
(k 5 14 0x1d2970f14cd41484994655f1f39c4ae67132827397b1526662c344fe3a2671d4363ea325711)
(br 81
(k 6 11 0x13f434295ce78c7c2f45297a914863b1723a579d31926c3a48d932898f91d8b92e20e32474a54dc54455338e9325ab1511)
(k 7 15 0x4753f1374ae363c4bd4855e5aa324dc7c4b892a3f1d78c5c25d4a28261abe3e7382448f73a46a532e3611752d15323a5452d63247d371514a488a58ca4a47a424c865bc49930ce926e3e9f2368c9365e95e2bc9724a62a651795c4c999238d9368c8e72353e39d8662c345791b2bdcf11)))))
(br 84
(k 7 18 0xa2b0e364db9c55c5c73a2a62c3c95ad4132e94b8c32955e25caf95c4c6191a5a95662a8457a1e21e4c95e45926ada368aa3e4da32c327dcf1128c2549f6196aa709f26d2e51846a651128cb528636cd)
(br 83
(k 6 16 0xe94451d434b512b24515464932567e15f3752932898b524c95264a55093e88a1b1b1a36196a65823d0d2f5865a8cf1b32e5717)
(br 90
(k 6 13 0xaf314850e78d98b1d03ba352147c9726cc573a7c25dce8b98b0d13e5188b9fd194363662a848eb2c25d965e95b32d234551b284a57498b0f)
(k 7 16 0x27c8fcfca1435ceab2565097a89a1a4ac914850d47513285e255c669322667e86c6dceaf22a8695639d0d5798aa311113243a2e88ba4bd284cb5584a9ce8aa273519a4a92e86a6ca11364aa7c74c455f0f2660e948c6d1f44d1d25c8fa271926d863a51309144e32e7578af4f89726aaf2b292942ab26c74a37174549f8788c93657af4c5518af43d96a5))))))
(br 135
(br 84
(k 4 7 0xad264b513e8bcbcb93a42953f25)
(br 85
(k 6 15 0x1154344692a74a2acb45c868b58e88f922cb3a49544d3a8a9158cabcbd1965ea2ead11a56ae48ea4a56972a5196a1)
(k 7 22 0x3a5152b440a3a4b8753a6364c8e78ca7cc32f43191665a4a7488f3a52a2f522494e9908cd2f4e98f96a8e8634d52e48e3630cbd8c8b53a53e4d52323cb51d31d16a48a6e90c4d1925c5ea3e8ca2b0d4d84950d4ca3a7496a8925c9b2f53a25c9d4751f254e92d49192e4ea6d5a49ccb5cabc2055e4f8ad8d9322bc9533632464b54da2e61a844792e49523244972748f3a4b5578c32bd3e2bd5a2b572a5)))
(k 7 14 0x46c5e93661adc5a9d24b88ab0c8b739366596ea711b5a9869f1328c92e22e664f942ab22653a668d93e4d8a739e2e4e99a2dc8d5aab44c4ab3a57a20d6a4d8bd5689b8a8b74f996a32468d8978c9234d8a132c9b2ad6e5e95b2d4973a4cb8a8b52f4cb47ccd5191d8991524ce95351d2851b3349d2d4a356889464ad2f51316a5693a4b9424ca3251b9d4eaf)))))))))))
(br 96
(br 90
(k 7 17 0xc52fd151d2499aae523a97a6c7297226d6f130b78e93274a842849d5ba9417e4594b254563a58c2426e330d09b424e75b9725fa1b0b1365caac7492e4ca3250a1684962cb12ac91ca5097222a4a93a86b2ca12fc86932559aa5fb952e7397b0f17e455ce659ca50ab4e1)
(br 112
(br 78
(k 4 8 0x3ea1ac72dca312eab15647a164aab4a5)
(br 76
(k 5 12 0x11b24e4792558c3c879628d12ea51494a94a4ba1a89c2d1128c4494aab09787c0cb7)
(br 129
(k 5 12 0x4dca528211d5691b3111b0d24c9542cc712a85ac52f0f)
(br 85
(k 5 11 0x2448d26cbd1332361a8e996af2669744509294999354757e5b97a889368494b13)
(br 91
(k 1 1 0xa5)
(br 86
(k 7 20 0x22c934948f17e4688b44c832c4cb24c8d4b88d44493479354464648d11489552450d23c8d495114ac3c928b64595e5c52e89c2c21e579d52e47a4648c7415e4a9cc8b4350f2ec8f48c93923134757f1b0236629192a4792257a5d1b87a941f48d244af23d1d2c52e9b2f4a3)
(k 7 14 0x2f4c34752321a03b0d9392e8ea3688c3c5f92e4561f0b0974751187a6c4891a9184d52648a3b278792524495426162552e49c93a4c9789936b128c4b946bb18e87825d0b6391a8aa4a8dc3cfa51976a5)))))))
(br 129
(br 132
(k 7 20 0x45c913a424e028f9924b922589368690d3a53aab1d2a11ab1121a11e4c9924aa2258b55cea307d46c9d284c7464b14fdcea5055a3251962e726d0d6a8405152c4e98c9cc9b2854a88adc9294a4e94228c9926ca532e0274c2c16e7d92848a424aa3689c5e02869d247d4abb09142d7e809d2b914ac5)
(br 92
(k 7 15 0x3151d28d1935446a32629f4ab0c77397e4a4a52ed5a50ba417e8d26ce9569aa31ce94554a232d550917284488c250a2274b9d5646547011aa51a324d9d28a8e950856afcc732e2262c2c58e3a65a02489767488db54bb3a54256b94a097e638ab2fca124aa0c751b26dca7389797ed54c51d2851326ce9274c78091788925455112fe16b7)
(br 91
(br 88
(k 4 10 0x11d2264ca3c9b45ce528cc72ed0d)
(br 115
(k 6 11 0x9d464a13a4bd2225f97a4e9418ea26559d2910fa4c83e9328f80842a3e2a1b485464992ad7a74946a514b0b)
(k 7 16 0x9126d1b264bb24e5fba44dc047498a9d12e25d1b2649b3a60313202c717b21c9b404bb729d263a848e9365d89926cc73960251c441565ec9d224d9d24be2a2ac9926ce98982364e6f23a4754733264c526d424651163bf41f632559324bd152ecbd7e9d23a51b2662e4e8e98998e22f192ee02a52028a9ca7491f8cc3440531446325fa1b0b)))
(br 93
(k 7 20 0x113135314e989a3a2c4c58c919316364cbf51723e2fe27150ad46e2674c04245fa629d2a111d4890189a2b110b148a8c8e91380b2489ad66488d3250124519354993d93124f250ef1d46d174651532464a85cea52028a919284c544c8ec04e95fc3423264a1cb189b945684c61ea53550ebd)
(br 128
(k 7 19 0xe932c8723a7491d26ca13a58e65ab4354ad23d1131c9b32e3a74a8c4ba3656b942b6270f0978a12b66335474e746ccb23b191428cc5c3ea2e8da758e2328f264c923ac75188a91a8ca3daa72a949990f3a4cb2fe5f0d087a3d1b639965095d25d368697e17f194363a72c2c98a324599648a3a4d91d21d0f8b88726d3a26d9223c5b509d211a4eb9d4a5188f5ea1aab)
(br 115
(k 7 14 0xfa4ca3a4ea441228dc4d1d569331111b49627153a4454e9569427eb1c46d0b355112c48aa32509924ea226ac7522a315a509fb0f23a8c8932349728495274fa5e93221e3ea3c9342d1d264bd8a88d3f51d42c7ea3a859ab1b264c927546a511e8793a4b9173a4d5488871164ca3c9d5284593274bf542564fd454a162962ab)
(br 94
(k 4 7 0x2c4e945c7ea368894a85c64c9)
(br 100
(k 5 11 0x11921aab1124890d02b46d231d47c97509628aafca3)
(br 133
(k 5 12 0xbf4343791d25511638915f84d94b313a4c5265426a94686bf4e5)
(br 134
(k 5 8 0x1138eb94e911a8a9d24761ead1337e9d2244c53a57eab28c31c9d489364ce32b1)
(br 82
(k 6 19 0x9b3544d9fa6aa3c4753523c8120c9549ce9234ab245fa4ce2a4c9738c93acb2c443d19a09272c64a285324e946c7)
(br 135
(k 7 13 0x4db949d264d53144898a74afc7488ea2c9925cc7489368bac4474cb49c9325cc7264c514f89a4e4992e6292a8fb94e95fa843f52189a3a3f52132d8e4752e23a974da2e0eb1d3a53a47447495315fa9731e221d542ad)
(k 6 13 0x113244893145551b89a2aad23e6a92725c953151b8c95aa12c421c97a451989a3a4c52723d1d2c52e21c48ac6362ad3215b13474974e88cc4c89c74c526542fd3a48c97e28ca126474a75112c5fac7)))))))))))))
(br 126
(br 93
(br 88
(k 7 20 0x1194a4bd244e912a959324264a74afc0fc8d23d252f4e94a8e74ca328e9cb1b2ac12a728e255afe4f1312272ab4a312a4b9658c956244837497a8d9324251b265ce56c3c4951987a367291356946a51132ae4e1329523d132ace946e1e5697a51c34b7)
(br 86
(k 7 16 0x93a4a4ac5448d22244e94a91e8ea0272c6cab24e5ec4c9392ea124f0d073a5c8f2551a558ab8ea1a5ec44a311a9291e62843a2b3149c8d245255288749d2a495138e899c4e028d8bd3161a0128d295014354249d1d46c95406230f)
(br 85
(k 6 15 0x13531444c44a5284bd24e89a468e887245232651d46927475115ea32749116294a1dca5315430f11257957294c53a5425eb9ce5)
(br 132
(k 7 19 0x1194951d3a480a4a999d32311b39d254651d246c33a4b75781a96e8ca3b1b44ce950c9c4a92b49c8b4a66a73a0292a26918bf8da324663a7492926a8ca3a1450da49328d314e950c3c57a3a6ac4473a8c3a5294948d12e73a84c547519878a13163605b5098a929230f46d3212f3589946a5)
(br 134
(k 5 11 0xd52fc8c9d25ea2262874abca189c9c49d3230c8f4551a4b9d25ea32314e950c3ca3)
(br 82
(k 6 15 0x2891a7294280c6c234a13564f130e593a5f1925e8c897a36e72652b1503f4ba5244c94c9ce9235254a80c8b69739d428d9358e8954c51349d2546c914c81ba562a8cc3c46d154649973af4a3)
(k 7 20 0x44c8f30ce527a8c9199391561a4a355325b8892fd2330cb723cd512795c65014763625e61a4a4c9d25ec9e2672abc15e4c8134948d012248b23d1912247a02958d9ca16e26629d2a111330ce5bb85f9cf0131b19394bd57c4448a8c554bd234d59389aa34e98992788a3a4cd5949d1348ce94752e4763631a9525d0146e320fa7f20c8946ca0c64c322d0123c991324f6528da324792e48a54c53a5430f)))))))
(br 91
(br 88
(k 5 7 0x25c8f26c47936899f493c34a32364ca1a72a22c7)
(br 85
(k 2 3 0x99c9ce7)
(br 132
(k 6 17 0x15e2948d23c93a4452a5d430b46c46c9191a648dc649b2369398a404e748d2e4c9369d24f13236494992851993afc4e936579871110126caf9f8e78da8d0d)
(br 95
(k 5 10 0x9112e8ec4c49d013f9331b3a44c93a74a3a80b9c4ba1b194541f522e5)
(br 134
(k 5 9 0x12d4649593ac33a4bd28c4ca264e9d21866f26c9d28cc73a51b2f)
(br 133
(k 7 18 0x9739d2511eaf20246a46991ce72c6cd530c4ba6c49d017392e6a9864da746291e6aa47150c74bc4c49e5691a02749ca478c72348f8e8d53a52e4d92731c8f39e3662901395324752b2629126e638d71b3a48f39cc54e82b3a626a112e7392f31d5e5ec4473941509324dc5f8da224ea2a6a97aa3)
(k 7 15 0x27457a24c308e96c91529251bd3a1d4bd31d322758646c6c4191e5e92f31d5e235324fd2f4d89fa4e974ec4c8c932234c331446a5262934994dc354e70131e364bd1d3149946e264da8418b236353239c47b1a994e98e39d865e8898c9371103ec9cc73149950b942c9324498a889ca5297aa3)))))))
(br 88
(br 85
(k 5 13 0x45a449b4249d43519264bd444d51224da226ac4ce7)
(br 86
(k 6 12 0xe72449b274919231b07d46d8e4d97b1317e4b9365e98f1114a489268e93a73a228d9365ec3c5f98f0d)
(br 133
(k 6 15 0x10f2fc9512648c249724f1b264b7a6c3a4ea5e9324da744c97a729d313444a3122499314c92e8894652b9cd524f0d)
(br 134
(k 6 18 0x46abcbd2229297a6ac4c8991b2f24e15584a548d31d273a4e524d134ba364c9098c84691e8ca5d364ec3ca3)
(br 132
(k 6 18 0xbf2bc12a929f4e948d1d30e4f0f23a4899649a1f1b21e49a3a97264d52468ec649b21e25d1b2751e4d996a504ba3cbf32c999aa226aa324dc4ca3)
(k 7 18 0xbf4acc1a564ec449f93113539d5e5ec9e56355238e8734e932728e563c6c1851d5f9d21d29524d2e6aa365e8afafcc72f6320fabf3946125cbd4c8972f53a4dc4c12b2b48dce8991b58d1d8c9aa4da9473a8c0deaf30c9591a928bf4945693474bd4464e2552e8d8929f4bd4c83552b2725cbd32d1b8c88ca5d3625d3a126919325ec9d1b09761a3dce15f2718e9727447997193551b26d4b0f))))))
(br 97
(br 133
(k 6 13 0x8d25c9911b0911a4052e899328aa364d8c726d3a5ea9495a3a4892a4c89391a8ec3d2346d8e25b0d5793aa1444e9)
(br 134
(k 4 11 0x12325e4e8089787895c9e3674a328a97aaf)
(br 132
(k 6 15 0x508a13551a43e4a9523c73c6447a4ce946c6ac74404d591a4a8d92648a64cb4449f9ce0ca8f1aa47a54a0a5273a4689a84934651d8792332d134050f3563611e92c3d232451b4c84bc3d361cd3aa5)
(br 136
(k 4 9 0x10f44c43d1b2452a6597a89c0487a264ba3719)
(br 80
(k 6 14 0x6316d2e73a3b0f46ce926d1302b2db2cd50871cd018da2639c8da268ca363a21c97265aa65893a468ea5d1b87abc9d)
(k 7 17 0xe7264fa5ec3c87a4e72a7a9491a45c8c911271b00da5cbd878c78d84e8b27d8e96346d138aa3c29a4e90241a3a46a2a89a5e1e5ea6c919224793719246e909591906959228aa4e4991a8ca3acb13ad51194a49946e464692e729aa0e6e744d1e48c976588f44d1d01d4ac9c4a48d48e7a48e0249a3a9746c659134ba3680c661eaf))))))
(br 86
(br 85
(k 4 12 0x10d23c9d44491476665fc3cbd39ca3)
(br 134
(k 4 11 0x4697a4ec9c22d653a51a8d93a72c3ca128cc5)
(br 82
(k 7 17 0x142919225188b4b93531ccb4a63b0b0617398a7298e80c6c9b216505012451d3a6464d9471525a92893a574122d2523d014551b63c4c80a36919d248af4938a78613a91acb0fb2744ce72629398b23244954752e8d84748f94a5cbd4d89739d232451d26cc58a9134751b2f5d30f)
(br 135
(k 6 16 0xad26af31c61149254e94687549893d04957298a80a5d1b12e62a6c9d17a4a9134788d4b894d063a50501499367498b1511acb0c23aa8493a3a5ea368098f11)
(br 81
(k 5 10 0x23a9711711274c526cbd454e52227497a308af24495275121d49d31542809cb1b)
(br 136
(k 5 12 0x3e889a2d228d0b22bd169325442d2689c748587d939ce62a5c22d7e9d26c46b1cbd)
(k 7 19 0xfa18f37244954592647a02185ca8d2f4e711d22c8d4991e73a464a97a72a268098f1b25a62a6c9d08d3a55e44d01478bd3a522234bd4994148d1331e3a254e939d2e629371515e47a0224eaf405ce9197a6392a7282c8df274044591e8ab9cc5394c74b88a91647afd23404c7254e58d9364e88d21cbd3a6270b2268e936858eaa1)))))))
(br 85
(k 7 18 0x12724493abc32d1a72a5c993143152e9b1094d9262444f5f9329d084a6ce54ba9414ccb578c2a106aabe4e2248d3952e629364ea32509d30d24ebd21e4590e4795e3952e4c98a464e52bd4a4d89b2fd3a11e892028d295193149b8a91d264af26d4219735284c53944d66727869232850d7497b131313a5126293f4ce3a2252e405324e942e7)
(br 94
(k 6 15 0x2541331b405ce72a1eaf2364ca8c57891404e58da1f1908363a6c39a7424a80b9d0f474933555e5190f354a528d018c8834dc542350b5793b132025193b1104dccd1a5193b0d)
(br 133
(br 134
(k 2 3 0x12732d2d)
(br 82
(k 7 21 0x87abc72a3c459cb232442be4e39542489ce93125399cb0111a93a4a23d0f24d5e73c7439e5631ce78e90922ce5255272348f48c9115e73a4e1e18e65c24e580a5c49ce78e9ca80a1f1b1239892393a4a72a3639d014952346c9157a644c50149430a6480a54e563a6c25d8e9d12b4a91e8d9224b8911e53243d371508714299274c54751563c4ca2a3a8da2672927a4a2ad51cea3)
(k 7 17 0x50a372d454cb12a8d88f4e91d405424cb9c49d0148a121f53247626bf12a6aa0272a1e49c8d24d1d4052339493a3b0f4b893a54d58a872c950125d3222a4cc3cd54d9274751b39ccb06b4ccac4ba36659cb013a5424ad1d4950126ce98985045126d1a4c9caa151a22af)))
(br 134
(k 6 13 0x1091279ac4ce932c9d12b44e4e20555878cb1272744d2e6389328472c4d1b1cc974ca323553621cc724a49a649726ccb8a91b4641cd7e4dcbe22af24ea3)
(br 82
(br 81
(k 3 5 0x11d404c532ce5)
(br 106
(k 5 9 0x43c8490f9ec8ce510993c4c87a527294247a271911e89c7515)
(br 132
(k 7 22 0xa10cb938cb2474d246409d273abc8731498ca527266d29ce8f2352e10274a5273a5d2205b4b91646b1ce92bc8f49c3c87c6c8da1f1d097639229d0cb23480abc8b24c9fa3d2546c9d3a66b130b1c0525878a189a3648d2544c9157a644750187a3689c6419647a5e1e9b)
(br 138
(k 6 11 0x24689cac9124c80a5c91c7439d5e39d1e24e469f46591f334b9222548d22c91495264ce3b0f14163a64879329b)
(br 78
(k 4 5 0x404e918a8b2341d473c052ec7)
(k 7 17 0x1374ac8d49d5e494e56392280c6c25caf22d2523d1b63c4c638ac9f458e4a50a4e4e26acb0fb2744d011169887d939d3232449311320d960faa157889b2caf91a4e4694d479ce48c752e8dc3c87a26488974c447a62929cb1346d8e990978e92b3a5ce32ce5245138d8af2456f2829739d1b87a03191415c487314fa4ca4a499961292863a4aa262265088fa0a327d63a5e1e9b))))))
(br 135
(k 7 15 0x9392f1347472a67194050946c8491e3ea6494a468899674a268e91d3951340632235360468d52a6398c54d4f44d25424569323292a466ac749724a489ca4ba6499c464e49c3a4e7aaa34d54450132e2a06a65c9d42af)
(k 7 15 0x10e3ec9d224750131e124cc6c91a324cc8b4248f4049d46a3a4b9331312a2128d50a4e2063a9286b4b941355094c9551aa748931f6c72724e8489150cad01142809ab1d122998d884a84d524e63cac8ac750124e50a5c424c795922998993627689cf439d1ba0917191ce974249b8891949c97264954449b405caaf08f5c4889164792674d54997388d23cd5212a18ea02629caa3))))))))))))
(br 101
(k 7 16 0x9746d0b13288a32c70e522a74a457e64cbc5c889a2e5fa5cc7568c74453a3961674c3c96a8c2857e51c244da264c93a85a122330f23b17264a3425152758ea51178a93a50a12c312e4d95a5fa368c942869358998e5c9d2284bf3a47730e5e84abc8c992749ca519312bd133a5092861eab)
(br 95
(br 91
(k 4 10 0x9744e668588f44d3ad5395152ace7)
(br 85
(k 6 14 0x354495236a93a56a2b353a48c916bfa2a47c5c8a91e4eb9c87ac3130a8b549d2b4e987c34999768b9324cd0f8c93a86c44c9)
(br 133
(k 5 10 0x26e639cf1d04ba2c995093a89b548bc3443c6b57c24c9)
(k 7 18 0x2be6e8eb54ad1cae91aa63932e70d511d39d1aad5cc5c5692e6393274a742668a977356aa3a546364b98e177354c93f2ecaeabc9746cc78c8974ec4c4991d24d1a354e525c995793b111728998e266a124b2124cc7226994566a8ca2e25d3a74c3c9aa2e44e1e444914753a43c57ab62b0d21e919264ba367398e56a2a5db2491a3289992879ce5d847a351d46d5e15e8ba3a89cd61a8a9d309))))
(br 87
(br 86
(k 5 12 0x394752f4a511a45525294b99194685942e72665cc3c1d525455ce87c44879ca889470d)
(br 132
(k 5 12 0x474bb2451948d132ad152464b92689c3c9b21e354e94a942a51770d)
(br 133
(k 5 11 0x25d194b5114bcc73a425d1944dce72a844bc3c639465e9ce87a950d)
(br 134
(k 4 6 0x89cd4e90d58797a889472f)
(br 82
(k 6 14 0x31ce73a431e2a8e9264ba365dc4c73a3649a2a8e92f1912a48919919d2bd2ace526a63a36a7a3211e4c97663c54e525cbd46c39e7291aace989c3ca3)
(k 7 17 0xc28a93249a424552144493256ae44d1145646e708ca552126455c6123d2a2352274a3a90c4dcebd12e50b9445a4a48a424c9265d92eab28c9a92d26a90a23152451a25489a3d2324d216a895445ca235134ba36639358c8b94d82c9365ca4713558c7509d30f))))))
(br 86
(k 6 12 0xc942c9b3a485a2e869d31d12352a3a8d9d24557b1312f112e44562e4d58e5194a858c750b9c296265c9d2294b924a8a92290a265ca6d0b3a58f0f0634788f43d1d294b92849d28dceab)
(br 85
(k 6 16 0x11d4dd233a5214251526447b94b927e5c9764e84ba3cb989b9c84925224b946509274a19a88b9768f2752f0f1152dc976a9ca4d97b110ee5e9cea316e51c34c9)
(br 132
(k 7 16 0x12e8d9365c97664b545d89b44d8e5b91d354b744d1b0ca489264aa268dc64e926d1ea509d245212ec992e5434662ea322e49a326192b3a48d24cb746d1e4da846386aade470d1ce52a1a639d30f11e4fd1b264c343c9b44dab0b)
(br 133
(k 6 14 0x11b5093286a2e8c936729d2b712d26d0d8e9caa304539d136aae46a97b0f25a8d93a5c896c749d26c9944cbd3a56e73855d1e63a325eb0ce9878b7264e73a546a5)
(br 134
(k 4 6 0x186b7089c8d6f2f1770f23aa3)
(br 82
(br 135
(k 6 12 0x234396469731d1912e9b11a5448f4b98e8da33171365ca742451e92a464c88f2451924c994b89b39d19244e545d8e5d9aa5cc54e9)
(k 7 17 0x31cbb39c3f88d9ca4a9727f6396e0b72351e5ca46489ca5dcce33172365c9369d11a6a9925c8d54a92f8e89da3d1d4ba3627247973338c89791e4b9265cb1d3639cb725c952e62e729771323289847932858b91b2368bb958e4bcd52e5ce4da843f88f26cb95bba446a2a49915494912652a5c98e5ba36a3))
(k 7 15 0x454e744c96a428d91e4ca74e526c4dae472a46bb3248da2e4ea2618647c5ce744c9b5b85cadcbb3a5ca64a84728d5396668d97a8c89b5c97664c445e9ca6a9221ce4ab55155c8e764863a84c98da8c729aa3958e5d97b0f))))))))))))))
(br 87
(br 132
(br 83
(k 7 18 0x5d9d2225131d28cbd6372722a89a324d9233a5fae70991124eba6362af2739e26a124f11122a31322471b9389d24d132464ebf5cea525222636519cf0d05fc6e4e739424da2225c917a946b105d9864e93689c8ca373c047aa2a88a0a24f1574946b9256b520a5fa4e5db9472a32639d27e8f58db2ce1)
(br 82
(br 112
(k 5 12 0x479332b27c972acbb274b728c25cbb254c724c9d3361e51c04b5)
(br 115
(k 7 19 0x1324ec04478c7334992eca182c6d132ac8c98e4a96e7e93274a8c23dfa89925829223f5268e88f4b942356362851d55899a3e3223cab3553a4f8a1404d574c3c5850192a3250a2a899d30b0753552a51a1666ac4b5)
(br 93
(k 6 12 0x46c8ca268d8b7122e946ce5455197ac7c11b7ec151974c3c4ba364c9d2589fad521e899aa58b3501)
(br 128
(k 6 17 0xcd246859266683f4cd3a87ecb23c9144c934b8cd44e3625d320d33542d3e19a659264fa5d3a559d30f)
(br 102
(k 4 10 0x49a3b0f24649c6c9f35450c64b128d0b)
(k 7 19 0x127186395257ac7c959ca49dfa749273a6323f4e946d3a6ac4c8a9963964e6aad48fa8c08b2b1973d4949d48c22a929124c9f4748eba51b464d57ec3c729964b9428d9277e9d22371f8c91f46d253a53a8a93e23ce925c99275192dcd5899273556a2dd46494a0ba5193561f0b049e1efd454b52f2f528d96ab11e749aa5196a65927394c325cd52324f9ab1b1264b9d31324e929d30b28dfab1))))))
(br 93
(k 7 19 0x21c6a92e729d246dfa88c9c5ac8948c9127d1d3a51b35499c65117ec3c749ca6a8897ec3444a2a889aa1ea749caa193adc74a1eb9067bfa9e5ba1e8d9234f9d255a22145113f50f2e60ae71725fa7e8a986354b9334e9879ea72c0448c9f46c8d87a028896ee1)
(br 112
(k 7 19 0x4b91a85c3c5f91e49c9195a3a4ad1d8d86f25616a121a3391e48a3a48e3685996b10a12fce24492e991334961e9b2564ba3a82a36606169d10d2761e9f12e224a14148f6597e8e93eab444a32dc23c3992e48a3665a3255a848d9237ea744bafe1e5bc04b5)
(br 91
(k 7 17 0x5a9aa5198e4ea2289c7c224b1639aa4d8c73a61a8a892c7d3e225465a89925d2146d192c4c765bd44748e9d32d464d5394a34464efd0f544e3e519caab091b54cb28ce9454e52c5eab9236899565c925444ab3a5fae704ba2686b54ab454a331dce7a99701)
(br 115
(k 7 18 0x4fcc70992767f1b44cb9039a74973363a3349d4f90b274e94d9aa51a22fd12e0e7572bb3f25ca36aa2b0117266aac9297220acd4ca322e5014d8b94e8d53a49746c994649b4f8e955855a0acd50c3c4a58e5f94631ca32ae030d14249a028e8ce47901435324146723d0d8c92588a2a74b0c25d23245193a61e4fa166a8a1355365597e88946b112e7497e8a9565ca26b5)
(br 90
(k 4 7 0x43c5197e334ee32d192852b28e4ef5)
(br 128
(k 7 18 0xa13d44b90d1857e479264a92289a3642d0d26d9a638cd0e6242d5a6a269724c9526d1b11e355964990b4cf4a4dbf4c74e84b922869269d264c74649b4f89732d1b4644aa7c3b92e9b335420999a90f775589fb549326cab274a131d722e5d30f)
(br 92
(k 5 8 0x8e8a31f42c8a83ba4f236a915518ab4649d28ce965962f5)
(br 88
(k 6 19 0x27a8f12e932acd53a51d464cd26c9f99b1b10d3a4e54b9aa26e471327c93894a5d233a61e8e93f8da325593e4d99aa124a11f5546d424f99a4d9ab0b444a324ecb1258f8cd4b98ef5)
(br 85
(k 5 12 0xd524d1928491bf5110d53a5eb1f050a464f9aa8ca3acd2fd117ec3ca3)
(br 133
(k 6 16 0x23acd048c14cb2469746dea74a747ac548fa7c11b93bf4f54eafc47893bf4e995a3a3d52e8d8f54ca324d8cb25dca4fa851130ea307332c8f245493a424d234ba74cd494d57ea230f)
(br 134
(k 6 20 0x2241534aca542449ca544a14c97e46922899269726a9f142489269b4649d3a4c0a268d97e6392b46c91274e550a3274947271ca8d94648e3ef5)
(br 135
(k 6 19 0x2fd1b31c48d1d4ba365c51d4159a252ad8da711912fd5b4b99a8f48c65a44e94749fa4648a3a4e9d31b08d9d25f9451a4ba65428c87291a4ca4648a849d4d88ca849d4f9aa53622fd)
(k 7 15 0x12b474c74949b27e9d46419a9f244c78297e72a328abd49592b66891c9cf53a53a29a37c7d3f1b24e4d89ac9c970e54d64efd46ce94e99b1324e23a7aba63e49cc73349544e364c88d99b2b474978c91d4d87ac7dca47d3ea11fb1122a20a88a2636a3)))))))))))))))
(br 93
(br 135
(br 92
(k 5 12 0x3349fa32569d254a2a78c04a11d2509cf052c4e1)
(br 95
(k 6 15 0x8924a49e6a97c8d1d3543bac494a468a9aa8ea5d1b16286a3719132e912a74bc42b51b465c274c04385fa80c448e9c2889d305)
(br 130
(k 6 14 0xd525ca539cf1334e9474439574ba3625d1d3355713226a117a66956789d311226a91139ac345091ee1)
(br 86
(k 6 17 0xcd11a9291e919274891348d2e8e8a550a36fd2428d99a749cf0112e8db8424e66a648f2549144d1f474e94492e8d9273352147e2b0d1129192290a3e74a3a49ce14851d3a52e8dc44d5)
(br 112
(k 5 12 0x2f44793258a3a4bbf492a364cc051919a9f1124fc4447aa4a5)
(k 7 18 0x2828923d13244a547452a3a9723a46c6c2d956469225ea3647ac44799a255625295686a371911289a3a8aa36e927c4ba462664e8da3a7494a48c7146e26a113ea79228d9568cc4425d194a89527d2339d625ea2a23ae9528a52ace944d1950899495193a622f10a6ccd234392e21e362648952a320a73555891a5d420b44bd3d192ae222b29946511739d3011fa4488d2acbd93a26509aaa9))))))
(br 115
(br 141
(k 7 17 0x8d2f4f1444e9474d524e9ac8c2fa94c314aa12ae2a4994867e5299a50a23051868ac348caae9f94a3a4bf474d525e78c64a1445fa4552f86a9c17d11449aab708948c4593293a4aa547492c34a17e96e6aab4b9)
(br 92
(k 2 3 0xd5284a9)
(br 95
(k 4 8 0x95494d5464a121a589ab274749d95301)
(k 7 17 0x8ca4e4b9225b8befd0c349d1d464cd5ec347eaa493a2a8ca02469225493e3394a405154ca541796e4c952a127a8c9228a93e80952339324496f1114a4ca02d52569492246a024a4f14061a8e90d50952071254a94c91afd4051d8890d4452949c8d5b9aaad080d5e1a4be2a8c919549423f489404a925d214551d464d5888264bdb79870d45497c64a12a438a326ac442ea7))))
(br 92
(k 4 8 0x48cad284e53a51f1d2509c3051aa569e301)
(br 112
(k 5 9 0xf1455112fcc3334284b730ccd444bd7ec9c509158690d7a97b1f)
(br 128
(k 5 12 0x6f48c994851543519444d515a869e288923abafc38a226a95a2c3575fc4ccd)
(br 95
(k 7 16 0x123284b13c4e52468aa368c9625092e72c9c29e262826a9627d284ab112569aa88a4a8c9d28e96250a271b93bf4588fd49d1f474e9464b18d8fd3c4b18988da3255a5e78bf6230d12346d0e6a9428ca2705)
(br 130
(k 6 15 0x8917a954749f9ab1b16e469326697a4aa9466c647499b1519a5592a9f11a5ba1b130f174a268c949335133c4eea119b110872dce946d212f5e24951b295217a87d8c9864f942a92268aa22869aae5)
(k 7 17 0x22b1f29cc3226728ab49519244e5294e912e72a1a74a24a115644c44d51327494a72942aba9c03f4130ca5434912c4b744e322dd1350c6e4efd2ae2856e8a9252469aa64e952929465152c4e9549aa5392329ea18d9234548aa3a8d93f30ca146ce94555272962142589226aadd1b3954b138fbd44b9d28f8284a5a0a5a8dc9dfa12f2747c7e97a7492a89c6c4cb961a04ca5e4efd888976a92f46d4ead))))))))
(br 85
(br 115
(k 5 11 0x99c145b92e88a0a4ec04b92c4939fa8ea324d93a8096221b053c4a52859a1b5730f)
(br 95
(k 6 11 0x45493a2a8ca227499649ca932c8f4448ac3626fd142549721724ca3295434e98a962f10a9284b932dc274a270124e8fa0247ce93f62af5)
(br 122
(k 5 12 0x8d494993f4b12568ab34a1354489faa52dc52889a1b2366c7ce1)
(br 91
(k 5 12 0x3f4674cc454b908927511294b599cad0d196f182c7ce5)
(br 128
(k 5 12 0x32c4959a89a3c479964e9324d93f0d28491897284fd6597aa5394e91d270996b9)
(k 7 17 0x4549f284b94445290f44d965ca1b1f05e99b5724666c363e49c86a3e9d2c511454ada3a4da2247d112651d2c646cd2f4e9093c7ce92c511465965eae460c5b6597b132845e942a98790f25c9d454a12d54af11965e882af49f2c4669968f27e659d24e9e272952a14447491625d152a4f14950566996a50aca559a5892e22d26509362853222e324e9234f9ca74c361efd))))))
(br 115
(br 95
(br 128
(k 5 12 0x12b22cc324cf14651d97c548c93331ce62b4998a95230cc72649d50c8c549e286c2ce9)
(k 7 20 0x8ca2715434b114e749e24ca526391e9292a61a1a434c331c352657a6aa3223ce9264c75489d2445ea54a728a5392a61a64a935493c64a1122b19f92b24e61a44399aa9d4748a986a715a3fa2a539629914e8da1a58c64445292752756a3263932a91aa58932a191833c9cf13550d454bd06731e4e99116a12a616fd07e92a54a451d2d51135636858f12d49d31ca9464a13548a96a63a8b0b9f97305))
(br 92
(k 6 16 0x224a3284a92c4b743ce90912351326678c649d446463549f4461626e1e1e32353952509d251c0505)
(br 90
(k 6 13 0xe93349927ca317b0b1424ea1674c3c85a1a474eaad1d2a710b33a26255866a93e6694a1d26ac6d135087d3a61e3549f8694f05)
(br 91
(br 130
(k 6 12 0x1fc974549f5149f93e6ac6c4d9864bc4ca128a244bd474998d83a9426b8993ea522b1111252a8d0d)
(br 133
(k 6 14 0x2c4bd25cd528274bc44957a8ca1a78a8b012365ea424ba32749ab1515a8ea7c4dc4c4a5aaa117a3993e589aaa51125293e58a8ca9)
(k 7 17 0x11a8ec55111368a952bd354b1274a130c30e3246512509465693e6ac6c2252b2b521274f15e89ba42892b49d2944db56766189dc74a95082a4c72f48d2b6668f25c9912f19099aba6d1189947010c33564631d192f5e225c3c6ae61c8e0230e2a46d3e30d193554251c342f4a530e02e9)))
(br 128
(br 106
(k 5 11 0x13347499a1a436764aa27232270b2171926a8c93b0f3a4a3)
(k 7 20 0xc31369d98e619c499246a7a3282c3ce920b131323a5fa44e0a8caa489a1e9d08d74a32918566568f44d1987a948ea7ca191d89a1e13678c54a513689a3a9294b2314a74c3d7aad22654a0a878fd41586a113a23a8ca272363c44a311322a7ea6491484e94757a31d3a8891d5093e829470d05e465699991348489c34a54642853286b0e46a7105274a9a2a268888b4952128d0d4649d247135ea1f0b))
(br 130
(k 7 19 0x254933c4a29864caa4cd3a51d354368953a5212649d465133f095749aa8e9364bc4c8c9aa9f92e25d364953a7894574c2c748958d9aa9f0959f92e8d9aa4da164f99b0f18642d1d2749b639aaa10cd3562b1104ac2d113a62aa30e924d228e9324f8c73353a474cd85891898f144d1d25c2192e993a50b3349f878e92653f27d1350a946188a926889524cc6d22a71d30d)
(br 120
(br 83
(k 4 10 0x5e9428c9632315a8ea32509626197a8a9470d)
(br 82
(k 6 19 0x30d1d264a127c8d9328c93a5496261c8c28c8d27c93569428e9522651527ca995a328993a2a5d258c2c3f48b235268da464898650a3a4ba165493525d152850b2a6324e9624f9d30f)
(br 84
(k 4 11 0x1231f44593643d2949d1b91a324e9d2bd30ca1)
(k 7 18 0x1132349343447cac23c9b485124ba644a8c391ac4479268e90d23d8674a748c98628af47ea3690a3b1504492e9966a2a9f02c5334f86a325ea2a74c2c44a848aa3a8d84da3a5ec8d1b4561a22d272348f4344557a4aa449321b1d21b1b25ce98592733449cfb23244934347e92666a231d25d1b42e1e4451d23c9526d3a2254211649a1f0b26ca111588a3a74942c74fab48a9d28d962a3))))
(br 83
(k 6 10 0x91122ad474589aa9914a4c9aaa12744893274c3448a3a6ac44a317a4b9162550d618914c84082f3f4d94a3553a254d52654323)
(br 133
(k 7 20 0xa924c889253552a54a3acd12a48a1e54af44092a948ad5e8fa47922889aa222752461a4b86f31d6d2450f356369913686a225e92e6aa7492952b108f4764a409224e9524b9626aa9488a1a8e92524a8691a87c6c932c51d2a4a566a7c86a4687a364e9522b4d54750f2959aa111e254a56697a4c93e50962a315aa29622a516e9)
(br 134
(k 6 14 0x44922bd2c49744443c9125e468da2a990e24897a8aa1e49a3674ab487a3274a6c43e468da7421c9d91a366aa8424b234651566a7ca3)
(br 81
(k 5 11 0x14127447c7491464205196693a9f13e99444d52c4a1)
(br 136
(k 5 11 0x87c8d190fa48ab456c74b10c391a5c9d26466a7c31cd59193a9b)
(br 80
(k 6 17 0x12e63a464591a5691e4894a74a3b0f1224691e4e93f58a1e22c8f2450f8ec6c52a645292e54b548793a9b2464d95a4ca3a464a93a58e9f)
(br 79
(k 4 9 0x46d0f2368792e8c9526a8d540962cd)
(br 88
(k 5 10 0x4ac91274932949194ac7354bd12e48932748cd8d97a8f21e4e9d29b)
(br 78
(k 4 9 0xb894b2717b1d26c9f9265291e4895a4cc6cd5)
(k 7 18 0xa52448d30c19a9697a74a948f2a6824fc40a965622cc324d231b0fa334ad4792922d1b295262b52274c3c4794149e1e9192261c749e8ad4f51d879d2970899c91a54a52639863e854d04bb95a8f14a8aba4b8c8c91878a54f423ca9a09226192a529a63630d2e9917ad5102234d554830e3687af48d3a522234d549895a1e8f354cd528ad99a6aa3e3a2250f3a52f191228e92e469aa8c88c92e8ac761e9b)))))))))))))))))
(br 95
(br 122
(br 128
(k 5 12 0x31cc313a63cbcb9354a94142aa8ccde468a97231d5a78c6c554f19b98f0b32ce5)
(br 114
(k 5 14 0x2462452e49a428ea3e8c96a63a2a5c88f5095b13)
(br 97
(k 4 9 0x4f25d1b464f1454e12d4fd)
(br 130
(k 5 10 0x32d1346cea78cdcc723a4a9724e9e28c9c28f98e91)
(br 84
(k 6 15 0x992744391e50972459968f9c26393b0b253131c2479327485891e8fd3ca13852d454e94661663856a325098f298997291)
(br 133
(k 6 16 0x2b4b948a4a8f91723141264b13864e9712274a3a5ca751914193a32f131c1b4954c91a47a3a499d28d8e938573150979b97263a3231d16a114993916a7c3449d2344d252e49547d0d32ca12755ab5)
(k 7 18 0xe927448942709aa91cfcf14548e92a10e459fa9292a8fab51d91945284952d44992a4ec9d2e47521254d58ca367887563897a528e94e9092a8fab5198ac4c4664653d57454e997a3e25d158998f0d24e8e88e8f94278962b9)))))))
(br 126
(br 130
(k 6 15 0x126639969d5145491f1335519226a717a6a9d31538448c91254e93551a4c8878c9e2a121f1114544e6e879c26a89944d430b12e91922499ca8e97a8d9e28aa22c3)
(br 106
(k 6 14 0x8088b2669e4892697247274751927f1b127406471313253a3265c5444d119192e659ca8c9430d1232f65648e3a89a228da1e80a2b0b)
(br 114
(k 6 12 0x1274745ea450d24d1924e86a84939428ea3297445012b488986809274d5964aa3a24e61c451d4b8bd8c94286951434bd2a56313)
(br 133
(k 7 16 0x127404c73c47888b23ce14052e5eab474a4a47a46809378d98ea910e6392b4949531e4e7892e70a641f4c348c93939e24b95a11ead31d254ca744a91e8d9222b5268e9d22b5252548f31c934c8ad4b9c3150b622ac7459864b997132024a9e221d2e749454a4e14ca26a12468a9968d88b386c225e03112464ba267899688ac415a9d2c44e962a131e4f0d)
(br 128
(k 7 16 0x30c93274f197a3d193a4ab82fa471d3866e879323a58e8c9531b0972a51f130892551e8da260ce4795b0f4752e25c914749931d3a43e3253c44709e2748a73c4e931c998d8a931cf146e268ca8444e6a7488f3a4ad274a14465f0d11a8c9e2639d2cb)
(br 134
(k 5 12 0x1d263a3258cbc569624b88948d1b2b4c74e9d28cc3c58c4c13a56a5d193a61e89a8419a5f11)
(br 135
(k 7 18 0x22525939f48f112bb9629124ce924e61c74f127a61a3a749c297152789d31b088c9cfa495d29912e7899693a371924e788c3474e94ba369d0e92b4bd4464e8e9c28cc542c682938c332e2a48926225e24963a4752e3c6364bd1b8cc4c61a4630ce14a9e22c4ad3852e384c38d8974c8958c9d2a1)
(br 137
(k 7 17 0x123889f48f27525123319272b2449bb2d1d3c4539622b4fa444b193a5c62d131b0ea56a224b91e9907d938c332e568e9e24ba371928217b23489e2659558e92724d194bc5493962788cb8e9528d932a1)
(k 7 14 0x1714fc9d27f2b25a9124c93c749198e10e95cd5291f64e99097ac69592694c9c8f48c6493ba4f10bd2b65622ce129c8f48894a4a47ab5268e9d2144e15b5331512d31d1a4e94e58a3a8c92a7493278a84235454748f48d5a8c96311)))))))))
(br 128
(br 120
(k 5 10 0x8f12e9d2b48d97265a1e8c9524bc2c4bb0c56a36bd)
(br 84
(k 6 15 0xa74dd0531ccb2842865e63a325c997130ad46ca170a264b8976188f4ca3244d3a3862a32c9748cb95b51b1c25c95b4f889d30f26e639964ba362f6228c93a899430b)
(k 7 15 0x285112b29fd5c4c9aa49972a8a327093b3717ac711e31c97509724e997131aa5c951385328c846a5cb94e86aa3e2625ce146c9d509d30f1c289a364e9ca7490f08ab1e6b13444e597c34749ca4dd0f8d88f2e62644ce946d1d2754200f97a23132e4e963ab4638c73851932d11436ba4dd2f0b)))
(br 120
(k 7 18 0x454cb44c4762b1f31c2551f264e92e4e146d6a2e461a5d3a6387d23c9547d132d5154749d46ccb5689f9d30531cad2e5430f2328aa3e25e268291544c9746d1930c9d87c34a0a4e5c88f4851b8ea0a1bc994e9055092f44519899864744aa368e9c31546493ae5135a92725d112751331d0586c2c9388b5049585a1a61a3653a0a8c9727096abd16a5094e549c2b1)
(k 5 11 0x13f32c8ec7c8fc2cb522ae511285af50d12f0f16ab923aa7)))))
(br 92
(br 90
(k 5 12 0x8ac7c8ac4d191e24dba4f5204a123e5095a23456c8ca178b34d529ce1)
(br 128
(k 7 18 0x464f12848295ac70bd484932470528519444cd32d8f1315a8889bac8ad3a69e4544695290a2c9331d1b1971926c9d899430f23650a9c32d8e22c6598e4f9f61e43d5a4e88b1168d54a2648d421168d8894674c2c2058e66a0af521e5194e2dd2b2449d1b5425495a7ab94469465b97a5694ee1)
(k 7 17 0x42c95354a9274a7216589aacd1ab2323e4da3a6693a749625b8659174185a3492a8254923455132dcf523a8895247cb791d3e1650842e468cb344593e49e4a66a1649d0b47d138ea364dab4a18788d7487ab34bd5894ef127e9192544d11454b728e3e275152a48d8794253933224c77a9ca22272ccca727cb742dd30523e22e162b61e5b94258941234a1197057a94ee1)))
(br 91
(br 112
(k 5 9 0x274a5414fd14249d3a88952c711e589e288a0ac32f4b520a5a90d454ad7a97b1f)
(br 128
(k 7 24 0x285054649b2f450c6c91a2a4153a54c4c44a36a344491b94e90a9454bd8d89c98626519ca74cfccb149354fda68d53d450a645091a449494892d4793285a046ac84919e29dc749b90290a3a9f0f17ac64c74563622a63a1681898399d28d5e91559e22519212f4789327e98e8ac6c47c4d115685ebc461a85118685b1864e91b7a94a8d2851154891d34bd3a5cb2f)
(br 120
(br 130
(k 4 6 0x22646cfcbd4346397a869eb1f)
(br 84
(k 4 12 0x4851f30c9d295330b1fb1115b131d2bd284b1)
(k 7 19 0x758ea428f8ad484a19192e226364756a8c8c74d89b13b2325ce92c5192d53e2d5198ac2c18658a65192849721a362351b7e8ad8586390d3664c973f4e92be93a36c34e8c9a364bab5198ac4c244b527c9d85a263f49d938912651323f152167ea4b1963a944955a58c4450962a316a4e9d2265fabd1ea4b8fd4694f4955a30d155a9155e89d27cb13d5470d)))
(br 130
(k 6 17 0x12328d15444bd3d4e922a7297a294a37a91574cfd0d2568e88947525245114fa3245536225155a97a454a952a2631d4685a1a35495cb52144d1d4649928c9b2d50d3a5eb1f)
(br 122
(br 86
(k 5 9 0x25a9708d8993e54b5444ca93a4e54b4fac71330d25eb5)
(br 134
(k 5 10 0x2d49730cd526d1531ca11aa509868a98f1318ea3)
(k 7 17 0x2848e92d3f4d539542354b14b889639d22828d25e3225cd54d89726cb10e2c73a44b497a69d3194fa2b0b1966a84ba3b2331f2619b61932589d2a125c868d88d24f9346e328584ce4c434da2b131424c93a4648725c8d8fa4c8c32651b14a861631ca93a4d564c4346c48a651542e26a51424f962749aaa32528c93a58a3e749ca4a51b2649d45472cbc9b6591d1366789946b5)))
(k 7 21 0x474b123ca93a49798e8d25c9926c257272251323d224dd138e93248d1d2651346c6c224912348f2a4d52829746c9913349509d30b12f15050cbe369f24a4e9364f89ba268d91e5493aa163ab491a328a95a1aa8d97c343e9866aa32113659aa7d264b14bc4450a8c286464b936528c719727568c730d3e74946e5232bd))))))
(br 112
(br 90
(k 4 10 0x9320a50a64b1464a32f4c33d4a7)
(br 86
(k 6 20 0x2168fc9c24d124d92e8894285c3c86a3e4f90d49c9146ca1264cd47d0b8793acb2a4bd17aa514247922499364fa3a4b88727e1a2a5328893a46d0d4451d2f4cb2764efd236f528c6697a88c04a7)
(br 128
(k 7 19 0xcb1972d2a50526e32ca34344c947392a5431b2f4478591364f9264ca5cc75484b9368f4e861a3ccb27c9525a3ba5c9920a9b465420fc614950b1428f20a3ca6491454932a466a5d1927c4ba754a17c4c92249a249713a49a6d158688f5ec3ca7)
(br 133
(k 7 19 0x12546426e464ba3224e8d43c9b65ac44796249a1a4aa3a4b99a879369d454929623d4cd4e86f3f49786a2a9f0cb49dfa23495336364ca324d8891971f4f8994dcacbc61ea11254652a4ea2b1122a58a8c518793c486a2ca37eaf44592521d328a8f18c93a4f97a4dd46a511a3d52e23636234974560a4d93a26d3e5099a8897aa9)
(br 83
(k 0 0 0x0)
(br 134
(k 6 15 0x1e27ac9c78a2a5ec7c4ba2a5e89d494cd2549924cb111e49a5c999164c93a49a6dfb0f1328ea3e8da328893a58a7c8f89933444bc61e8c91f3d536a12464d61f0524ea3)
(k 7 15 0x8a9627a93a3d5965ebf51128661a46509ea4c9465ea232711528495a4af582c7c4ca3a5893a5093f48c974460a8a97a196891128f26a4691f4926ea125c992742f64a9b12eb3937509324ea7caa9e24fc55117ec3c7e93a93a3e4944cbc49d878f52753e5e946a5)))))))
(br 90
(br 106
(k 3 4 0x25d1528ca7)
(br 133
(k 7 15 0x123146294bd28de22f51374cdc9287e8da524c93a8a895a368a99cb12859a252469628f932cb30ce9454bd78c9c22a4a91a8da3e7326cb1264bd3a5e30f0cd12e8996274bc4bd93c34469468f887a34434eacd789d2ad)
(k 7 18 0x4945f12a890996593e589869711258a85192f4a53a43a49930d252551f465965e93f1512e9292a4c899569d28f9238d93e8c9465e8bd25ca327e2a476270d115658990ad3a65258b2e2609966c4e3ef51d2519328c9362aef18a97a898a52849f44dca8684a9428699a4bc8d1526c619424b92a5e94a8aa64e987c1478a325e9d23d5292f626a7)))
(br 128
(br 135
(br 116
(k 4 5 0x4550d3548a9aa8694b05)
(br 86
(k 6 13 0x42c9b2a4f1434639967292e8d9424352124c9525d364e99a4d52f3948d25d1b24493074d53354b13)
(br 84
(k 6 17 0x8b245fa8d01ba6f13484939aa5c9b814b36ef1b226994644ba6c4692e19b778d9369d19b0b12e9f186c71124ba324d93e72a8453d2f11)
(br 134
(k 6 12 0x30d2524c9546c4850546e26bd17a65b349b18e2f4c74849346e2666a74829aa63b946399aa7a7caca26669aaa1)
(br 82
(k 7 17 0x272455aa31c87479cb130c39ca449311330d970508b6591a2b289a2ac39aa0a49a5c48cb2639231b14248c7fa79964d51b89a65190c324d2e66a749a9132449325d32f10919268d93b4f465156aa7c97925479964fa364de9e66c2c4d50b4151ebd)
(br 136
(k 5 12 0x1f4c712d48d2532c9124d3a5e98e8dd3c165fa4d93a5e99685a368c98ecd)
(br 80
(k 6 13 0x8f32cf1484953549aa5c9199690ab2354fd66c2c3564632c9789a646aa36899e263c6482a6cb599663a367899a354f131c6ab36b29f18ee5)
(k 7 17 0xf11e272c4d21021d3946d254ac8dfacd32c1f6463c491484e53549789a649fa6b1919a65a6c7e92a47a4223daa8d9266389748c91484cb24cc7a79354149524ce54851b31cd58986f669369d0919168cd54917e8f2828876a9964b936638c378c5413acd3e865a74c73369e9f0973f52346cd524cc74e9234dcd525ccb27e9e1967e9f59b0b))))))))
(br 101
(k 3 6 0x2649d434a93a4f1)
(k 7 22 0x3f4e926e389d2309e28e91e4d922909ea8c93aa122b0511e50a2a7ab3511226889863f88f28d2148c952749f20a5193274ce5431b13282a368e91346d252448f52a322649b2953a6684644ca866e8951923464c35ea230b11d50a230d052a2d2523e3a8aa42539d24ca1a23d2126ce91d31d3350d898a52649110e4da424799a48c4d1b3a478a3b0d274a350ab4a29fa7a882da62620542a9)))
(br 122
(br 130
(k 5 11 0x46d0b2ce5098628e7ea526e95a2627e91a429f47491c65136198e23a7744ca931d4b1f)
(br 86
(k 7 20 0xa0a52489aa4e9f5252551d085a527d1ac952752e6ac4d1b04392644a2a4ac2d2ecd47c2268fa431553ca94699ac70da0fd18d0f2731d9aa12168aa8c25e465188da528fcdc255164de268f922f132d8ea5065c8c9d396262398ea719a8f98e8a8f1518c753c34e9)
(br 84
(k 6 16 0x1272465899a8da3e63a324d9aa8a8c73c497334e55089746d193554b1329e92962669aa8f98e748c347e324d8c73a53a49e2a25d3e3c4cd25ce91971926c9d3562630ccd25c9b3a49f395430b)
(br 83
(k 5 10 0x1294349588d25cc7489ca50c9c8c9622be51a2aa79aa8d232c73364f1b)
(br 134
(k 5 10 0x4cc78b35192471f31d15394939ca639aaa112e749ca8f98eb122aa3)
(k 7 15 0x99494c71122c4cd468b14ba3619b2347d32334b132d362362a6ac4c6aa5647c973356248d1f4c8c725ce94d9ca264cd47cc74ea2a2c4e51d31f4fc2c9393231c8f354cd2c49727c993a61627ec72c4973349935626224b172a841433785a2a589aaa314212d3e8994bc8e4e639d20fd619aa8d25c46c6e3247cc73a53a42d2325e2a31cd54f8c77888fbc546a5))))))
(br 130
(br 133
(k 7 18 0xe99faf4cd464669aa4ba329b23a8f98e66a744a9d266c543c4e925ccd4ea7c9fa3f1326e74a427892a6a92e514974c9368c9196689fba4f125c9bb35194f93f334d589a843a5126aa8c30e6e3a63e8799aa928a8e9ca4b91d8d99a8c93a464cd8a88fa1e66b2d3e899454749744ccd4654210e5ecdd46a51d30d)
(br 83
(k 4 6 0x274cd284a946c379523a63737)
(br 134
(k 4 6 0x1233544b98e5e89774c3ca3)
(br 82
(k 6 17 0x7291e13cfccd27e4e97b1b04f3ba268a91544d965e8c727de31f13f48c752449389a3a7288985ae924cf14b913476361d51d2449330ce525cc74e8e98a93e66889a5a9e9e266bf4e950c3c3c63ea3)
(br 135
(k 7 14 0x91af45e9aa1e32325cd589aa4919528ea6c2cf238989fcdcc38e92e639ca1bd369d0cb8997a6ac547e8cb31e3a9f14d474c348de2549aacd1964892a749e26a8619e2749ca954b865a347f254d58d8f144c974c9363559a32d1b2a52b3351d26c4c92e4a93663bc4e93953ea124a749cb11)
(k 6 16 0x2f474c6ce523688c8c669428c9522849d28c8a946e98dcfc4462a454911bd86638c795a3a8d89fa851b446324fd15475194f8c74d93a454c75193731d7a3a4aa97aa92749f334a128de31f))))))
(br 120
(br 83
(k 6 11 0x11d24c5ec64b129511284cb2de58aaa2c4a53e9d250c9c4e4ad4ae4f0d09344d19444a3669865ea1b1b)
(br 84
(k 7 16 0x2f5112c4c332c30ce9a096232cc32d97b271965e9631b27c4ca921f64e8f9622652e8d9868c8974d8ad4e8c74fc2cac863a2261bf443926ad13261a5cb1464bd938ad30cbd4649d46c7e97a4b93a9b3a6264fc3c44a844c97a6193ea5)
(br 82
(k 7 19 0x11d264479327530ca1464b149c5ea3261a264ec6c3a99a0574549c8d23ce924d5a2848d91f558e92e1168f93258cdd464f8c78c93a49c974662a186509d4912c497c9d1f33715474972751989c2c46a165e87d2f64e4952989a46489258f9865092f494fd23e3a4b8fd49cc348c914751f25e2a25d624951b2850b8c93a4f9d30f)
(br 135
(br 86
(k 6 17 0x127222890b323196639d293a443ea2674c849324e66c7c669d30b13d48ce95e99a909971d19a4a9d29746c4be3a31d0b9192e9b2222174d8ea7c8592a6593674a745e92e4e93e8d99b0d112a1)
(k 7 16 0x25c888a661a744e92a8ca3e49d134752146cb191895464b124c994b92325d2147c93474b14653685b34bd2328ea2261c544b9322c4464c3669627d42ce97ea2a9f2468e92725ce95887d0ea4f9264a9d2974e8c7465365ea2b0d0fd3a52ea1))
(br 81
(k 5 10 0x569d33746c93d6c8e849c93a0c2d1f434e956c54b1)
(br 86
(k 7 17 0x223414951b3a49199a88a4e92a3a47b1c44a2a4b97b0d11e90a8a1fa9923d121f6464548f4884344c7324c95c8439d3e4e8f91147d4f86893c363a234992551d13266a3b414b94147e3674c2c24c91256228e93f8f93674a743352e4d93aa11592851d9ba1a4fce94563e9f)
(k 6 12 0x3f50b1d492cac858ea99136618a24bac4448cd8590d8fa7428af495a3a88c548c93f8fa2a9f09346e561d53226cc31449758897484933a51b47d3a264515e92b4762b130656693a8992ea1)))))))
(br 86
(br 83
(k 3 4 0x9394b1319697)
(br 81
(k 0 0 0x0)
(br 134
(k 4 8 0x25c46aa266c3c63a74e92848a9d29f)
(k 7 18 0x25c6589aa64a20fa74a9499254915451b3c88d4b99b0f0cb3961e4b9529b18e9d1226592a4c99aa8891475615450f468cd49d2e21e8d4963621e8d25ca94d93a74c2c43e829f256479529392723c9f4749125e1e5dd3f26f232931d2463649c8926ca92349f48c9147491a6e4795248cac2a52732e6a8ec4d1b859d24ea844b4994b93d87a36234972a5364e866c3d3f11))))
(br 133
(k 7 19 0x24e8aa37250bd2c64e8d93e4da2ae9162899528e97acd35444a464a9aa49d2e4d9438d9494dce94c91d43d3e32c8b23d1d5244fce925cd7278991d0fa4d5332b44d9aa1444729d24e9224a9626aa5aa31d23a52587a46489264e952197274b8a98d937494a93a5323a52346e2a0d649a2a58c9e2630daa6697a51a940cba2a532328ccd939d30d)
(br 134
(k 7 17 0x9711a4483ed5ccb24d2f0f2471b21e72c64334c73961e6aa6ce91124b93674a744c98e74c54334e987a7c4ba9c48d199388926a58a5ce52661e135899230f4d8b1c3ce54f8a9c9ce56aa8446c9d29cb146af4a3)
(br 83
(k 5 8 0x8a95288c64a12728c9425e8872f4c331cd588c9c246324749ba324c9aa51c9d431b)
(br 135
(br 136
(k 3 5 0xa92c4d525c9391319)
(br 80
(br 79
(k 4 10 0x26a48a374f26e9192261c74972a49b394e9)
(br 84
(k 5 11 0x2751331c409c4d523c65a7a4ec8c3891e6ac6ce526ce9)
(k 7 20 0xa5117291c48999a72a3c61a32d512f9ec8c913a463a669c99a97a5a32cb172a5261875294c3938c344c77479aa919231d292959232248f16d9a33523226260763eb2e4e8c8a4b2cc1a3c8922d2748e3a7489572a5c4752344c8f66c6c21d49529624a52e44913919161ab2325c899391a33636729d29911d23586639228da74394cd0ea94cdd238ea26489329b)))
(k 7 20 0x3a48ed54494813354a4c91e166468e8e9488bd4fca52452679046cf52a74a3a49a5c3a6aa3cc6cd524e49c5354b1d4691d4ba3666c645e9529b0f24b9368d9aa9d232164cd2952332e8212291d551a4d52324c994b9412825ea4a49c4d368e9d26a8e963c546699624489aa8cd2649d2a49b3e9d29f12e5e9aa254e9479366587925ccd5287125d3eb1)))
(k 7 14 0x2f4c3254e932ccd272e523a529968a9cb1927e529369193266996a112f3a4cd8c88c933234b92b224e9244a925c6aac49933542889195ec9c30d2b2222a4c33a53ec78c9194a4c31c49923ca3274e944ca925648e3a4ca2651c9d431b)))))))))))))))))))
(br 91
(br 85
(br 132
(br 115
(k 5 18 0x4c4e906d234e981a3ea52749b25d152628aafcbb20aa115781a9c98a2a5dc444dad481c34fd)
(br 126
(k 1 1 0xbf)
(br 112
(k 0 0 0x0)
(br 128
(k 5 12 0x87274d54542849d44ce925d15a091947a94b927e8ca8d0d)
(br 92
(k 5 13 0x11332c6a8a5355253164e4d9d27a9254854e89a230322a50a22a3)
(br 83
(k 5 13 0x87274d54743f9aa4ca944690e52c646aad45fc55131ab1132d0d081a3272cc4a17aa2327)
(br 134
(k 4 10 0x8ba2a8f9ca51a325a93b2725303)
(k 7 21 0x5da24b526e0a2952948c9b485eb1f0a54a48f4157648a42749ca6588f1ea81a4690ba4e54b93d1b48d4c8872d51d12e5aa96331723e32d1f2d481bd4e58b9369d1ea9394d3a4e532c47a5c998bc5465a464b9328a93647dd31307a9d3418b88d0e262a424ebd63e3a63a4c85d98a90c0e324da26a112781c447a93a72a225a9173d51250a8c8999622e8944d1531606bf))))))))
(br 115
(k 7 19 0x3c4bd2ed111e25da225fc944893651942991225c97e2964a4c91f4e4e9355258c9364e899354bd8a899508b9888a12649d4450351c144e9370d121274992b49b4444dc551343606a7132a911d57c8a90a9b8c289af4899d2ad26c9d444a124a50a22d52a4a34360701105449034dad4479d24d8e9309522649d4450d6294649d765f9aafd)
(br 92
(k 7 21 0x50517284a714e4a4c57489894abd3d4cb7886d50a2247c61285115189f937193a4f5454a3728f13d44da2285568f570c0c4560647c893854614d4a40d4e2071772c142448d2852344d21444a713181946528893a5258e9314748529d2b2243fa952548d218aa2289af478afcf52b4cb8b9c301)
(br 126
(k 5 11 0xf523a88a1a7888ea44f55f9962850d2ed4e28552444c5294bb568bb4462727)
(br 112
(k 5 10 0x40ca3294a920a86a2a54a225fc7c4a62626521464b543486a264db163e5fbd501)
(br 128
(k 6 16 0x20613a5fc1522275152eca128e3a0fe9bc0c9726519274f12eca35295f2fe1a45465cec78c4d521fca32a4cb09fe36826a9465697731728cb3c513274a928c54a3a51a325094a89aedeb17)
(br 120
(k 7 17 0xbb16a5291d2d4469d28923c914863e47d96136ad4849d5ec0c8f91d3a62e81c341ea918f90d65a8412e8c97b0d489368ac4444a8c47a4686a4251a2a8897a5048d2d4cb2f50d4463f05044a2ea1c7513465227489d4650d7aa22474febf1172fe064e97a2274132e0a5194249e22a9)
(br 130
(k 7 21 0x14b1d4dc4b9328ca2a869468896a14a95a46929428caed2d1328cc54b526d0d2751132d038f97ee908f2d5768c93a51996868909325aaec52a8e3e5fbd447d158996a5f8d5265192746a93b1f32cbf7a9caa9)
(k 7 19 0x14a56cc465a2717434bf0a57495a2fe2a4e8e9548d50cb52c749926ca92b4e95091d26ca92ece9889468698ae511f4862e8e9154b91f9b8b5456324d93a21c8e8d5475152662f2732d0326c9d868939d281ab4b5474938ce972651926c31576a52069d8981be2e4c93a86c0c9b17681c4d422a2892844ec3546274d543481c9d4e44c1fc9d28519436626ac0d7e4652920650a325fc4d52f5)))))))))
(br 132
(br 112
(k 4 7 0xa52fc44d1128e4efd2d4c5)
(br 115
(br 90
(k 5 8 0x27cbb284a529d1310d42e3a5d92542d4a8994f03)
(br 93
(k 5 13 0x20a8d3a43a90331e0a7e8458d9322262a58d0151a9511434224979db54b1)
(k 7 18 0xc24d91b25c9b31d3a4ccfd150b99f84897e85cfd1331e0a8ac0c4b8974ccbf8191a8591e899728ac04638c746a8413e489f49b2253144444a75aa8aa8c9185751d2751b9da16d5818c38290189a9448d3b0d13a28ca5435aa61a9c86ac42164c9aa829d2895292558847b1d3631cd530cb14e90b4151b0bf85a649ea74b15091b3a546889554061a30ca32c54efd)))
(br 126
(k 6 14 0x42ce95bcf519389a5c8c919449493a51b44d4288919519193944f5885d9ab233954e285962568e96286a748da4a94a469946489a9c62996a1163112229298662a3a8cb9450ba57f27)
(br 90
(br 129
(k 7 19 0x2828e9d32703e9329491a6ab94bb3152f17105494b14749b434c572a7486c5439a7c4c9364ea1a5897e65c4c729d24ca0a3e936898b14750d5d89b4fa84629aa4da2a8693ea311f4650689a36449aa6593ea512e4c9628c9365293a8a93e314bf50c2c11a2614a58b94e928e4ea7)
(k 7 21 0xa126c9d42c629ca4da1673454bf32d1711b4c93617e92c2d1b4664e089a4d04a4c8c74c851f464b146ccb19650afe2e27f414e9412fc8ba5d1926e2a4f90d2c4cb26c9d2fe2644d1b26c9d10695a268597e74c5ccb8291b4650d20a869054ca4a729624b9d24faed460a14493e51aeccb528a546d13434bf32c5f9964ea328696251c9d4ef5))
(br 128
(k 6 14 0xe5b1a5d1b454e944cf5132504c77aa2629b234e89746d133d44b90a65aba89c8d0b6a9462851311285a267ac654a3561a1aa65a24e5454284fe81996a5434a35386a93a7aa9cc7284a32957317)
(br 93
(br 83
(k 4 10 0x1121fd4a4c94689a2a72bd51124727)
(br 134
(k 4 11 0x232b690689a84a32651523ee927d03)
(k 7 21 0x1ec469ca74a42628e263bd48cc0d1b25c81906928c8848a0643c169292c7dd21ea81a931f31dca4ba948d92e12320d25749ea90c7e0a990e5484c51c51b0fe4b906a510630c4198d1b91a65eb1709140ce93954b150e9225ea72b540ed253d5038fa7c4c92e50a2e31d234b5d313242749ca4f9194a51e45e06b10e982c441c6868d9321494963f05749ca22f054488c9131f45cc546c995092d88962a3)))
(br 88
(k 6 16 0x49c93c7d1b1068fa64cb26c1cb3f2651e90a465c997170e62758e4da84232c73563e8ba367293665a946391b95c4c9192e4ca266a9364fc349693a72a8c51a9c4ba266589399647d3ef54363303)
(br 129
(k 7 17 0x20a72874c7d36c510b476821ca7aa2e85cfe0a9d1831eb198f93ab907326c9d1d2c78fa7c94c4c469328593f82905474749ea90a5c82c6e324d94127e8598f054e93e89a847289993c44554e98fa2e275ca888d5475173947aae4a18ca8c658f58b98e898d520c9125c3ec7493c6cb926c46d0b8fa8d1527e9f44c4f9368aa26c78ca9494c348989f912bf93946a7)
(br 122
(br 83
(k 4 7 0x414a332c274cb355233f94727)
(br 134
(k 3 7 0x1293549b30c9d31c9f)
(br 82
(k 6 14 0x8d284833951f2464bcb491c649b07f9386b24e834ba363953289c5c3949b91a74cb2469f2364b91f4f9324d99674c144b9364ca2e7293aa3)
(k 7 14 0x65b1c32c554a64e8d9ca4da6482a469093265a3617f2731c9b489ca9d1274a53274c5442d1b4563e65a7c8da325f897659066191b95c4c989122364e42c854b98a0feb931e367293213f639728dc163231d36244e54e91b89a845563e25ce9969058ca2a8b9caa3))))
(k 7 19 0x3544c93ac72568889fa5cc747d3a8c97317266aa9ab1313f2758e4b9364fc91a5e3261a8444a2261915314e52848946a4a4793248c8f48a325f9aa4ea7c4ba950b07f4949b44572529324e942394b9274a58ba16a3146a7))))))))))
(br 115
(br 90
(k 7 16 0x26c5fc2cad11b47d868597a4d8d526cbd8a93e8690d5d9461773f44c50c6d1527d0b5287f25ca32649f42cd5548a32ece953c1452897a6d138e8a34f8a55489b46c9927ca9568e9589e253925214bd49ca3264e925cd52a4b15d97f03)
(br 97
(k 7 19 0xa92c44cde49d31ca10fa23d8a4e8912ec429f5325898e789431b26617663cfd1544e3e5f83f91e89a94c72863631c2ca963247d368889fc6d1f4849b444974e852aed4e464e925c9931c9d2955229ca12a519444f17ec148d9365f88d9e2639424dc8d157e8972ecbf829d30d0a16384e94a6285f3f9433f8da324d8a553a22b925e88a1a7494f4853a9994e4550d284759197f01)
(br 88
(k 6 12 0x1230d09b274fa868a55d8a33c50b639525fbf4a72e49894226d2e1d2899f54a354a5859525f8978694f03)
(br 93
(k 7 16 0x1191493c48b1b09dc7519bcc049fa4e4698a928458d9d28c89790c85234e9494d531d198a87d29d3f032c680a8c46ca72365e94f1928e7680c14a92a215a5394a62cad19284bd8d88cc751527c979d2ad444d58194f14f1d8691921a25e86c0e771d8096323e869fb1d4060a91)
(br 129
(br 86
(k 7 19 0x494c70c74d92e4798b1d46c97a16d53a45c97e78a744b9338ec548e9aa4e97e74a7c9892e749aa4ec4c6a98a4e93e5fa8458cc546cfa2fd1b315324f93a78973112ca4c63a8d90b46ca1789d26a89b31d1b8a9253547d264e92860289a94b4a524fa02b589b929ab0d09ea72265c9aaa9)
(br 84
(k 4 10 0x141112a520b1327ca3226a13c48aa9c74ae4d5)
(br 133
(k 5 10 0xbd2648e94686a6c92ae4929324153e4949928d364e9318a9e2a5354bf)
(br 83
(k 5 9 0x274e94c44193a74a94a30de9b4348ac4c3f506bf)
(k 7 16 0x24a4ca6c8d9d29d14131d2125d1d4dc54988912fe3a265367893a9f09125f39405324ec4c11d8097e74cfe824ca266293a82a844cd8a4e97278c449789bcfd116a97a4e8bd8a86aae53ea317a6aa662249fa324b91f013e9322f4464fb25264a34d93327499629d20c53ca367d2629931e2a4cc995088326cc74649d89831e82629f49926ce944c44c8f26ca35e98f1582a949889d136c527ca1415330d)))))
(br 130
(br 84
(k 5 10 0xa72fcf114e809e3452245391525ca129cfa5ca171320289a3263a94fd)
(k 7 19 0xe91cd013c49fa749292e9b11b2447d4e9368097e2771b44ae44b92547c4b97e9142d3225d365cc4c998972749b2e67ea126678ab68ac4446e8a44a227888d9124bb54bd4563aa32364dd36fd08e9e3251f6360ff3f8f9d24b8b93a53a47c973a5322368fb1ce925e3247c974d89d3f44d9224b9327eb1d463f53310646e833b3c62a8088db1c9726d01464e989a944bc343d94688a1a5fa26a7))
(br 98
(k 6 15 0x3ecfc9f23cd5091529364b93f2324e6aa461f523354fe1f5231b02f90b46d25c690cc7529364fa648da7485a364ea844dc348da326aa3a4dc445693a275118e93ebf)
(br 84
(k 5 12 0x89a22519d3152fc264ad5f92e519d242c8952bf456a2652946f129cb914ed5)
(br 83
(k 2 3 0xb928cad)
(br 134
(k 4 7 0x494a1136fd23a889427ea2b01136a3)
(br 82
(k 7 20 0xc725c8d2443c57b0b1333546a91a859f5fb1b02b5fb2785a3e990f648a3e2149147ce67492f1903e9324692f2347cb9639aa9b11b47d0b264fa9d09ca568ccc527234f14749123cad25c9b7e9d25053b80c543e91e4053b8e84da167d6aa8431e026ac4c46ce926dfa5ca02a3)
(k 7 15 0x2157a8f9aa5f93291092c2d190fa8fc74b925d8e9b0fa42d331f499488b94da7431d5a6a9010c68fd063a42d1d4dc544050b8e8b92b49b6a97e9f1d229e26d7a4ca428ca16c72fcd580c4c1aa56bf5018e9314d8d589972a10f1264fd2fd5a2e5361f53a17ead8a8912e480b54bf4fc445e8bd31d1b7e87f27e02a3))))))))))))
(br 94
(br 126
(k 7 15 0x49d251126ac6c4691e495371308d42d131513344a3278c44a331444ce5474d527519489d2bf1226a8a33549b97c345d8a528e36a726e809e25f839682309329131e363c4bf46d01494e98591b6293329ce92ed4a244939372f86ab447a228c8913a57e1372f8692f2fca95388ea1a89a44e923674a165da2286bc55b030a949d234450d275159798e44d7ee110b4d8819e2c79b97705)
(br 90
(k 5 12 0x44dd30511247474cbd3624a3e936e98989b2653a8a897a6d1585c0c40d370d2fce1)
(br 129
(br 130
(k 5 13 0x2a499172d526c8ba750b28c5cc54c71d24751b4fd154663e6393a5d94ea54345f98ec5)
(k 7 17 0x13b8aa449d4745de626a9558ec049911ae93150d44c4ca2a62c2c98a2a5da0274a268889b2e515444c7468914051342ce95f87d52a1a3a49b295154354f1904191ead48a428f9272fd218d8b95191f23d19294c74d8bf45d014e8bf31e168893142e1a54bc42b4a6a44b926d2731d2128d1b275112630d295e25498ae1))
(br 98
(k 3 6 0x28ca54452d42cbf)
(br 130
(k 7 15 0x8d18f131135da6ea72645da6ed526c44e36639324da744db94469ca31d3a4ca324fd365397ee9152235325d93726d4e46d3af111b4062a5da8c788e931e3e2046103e2e5d8bb53a94476470d1468998e44d1f2a4bf4050d265e21edd30b)
(k 7 18 0x1c2bb155385721ed154463a72a424ca32538ad26245cd529e468cae4e546c6c5388c9228bcbd7674c4c4ca3272c2ca32945fa1651a2f0d31c9c8a526ca92665e5f8909332f8d931056a952246a2674a428cc762e22e46a5a4c9525fc6d3a22a4ca331726d46236ad4652128c9d404bf3a45fa2699859311ec8b9324ea329126c26519489371528c4da9e1a2b49147d21464a331c9b455c2f1))))))
(br 93
(br 126
(k 6 13 0x5e6f4ad0d21a7298ead444a32c44496217b1f131c28da2674a1a88c0c89a0672b14d523256942565d26a853a265895aa18da0727)
(br 128
(k 7 19 0x27f23529c32f06198f1b7a941729e230e418e5496468e9c24b8c78d9fd4a10c97a9553172725e51d97a2f1325e2a4a58ba8c97c4497b5452952708a9384919e28a9532f31e364bd1b89897889aaad20a729aa8a9467088f45d2145511394d597c348ea1a88952829aae915a494a346ca95293e74a1a45e3303)
(br 129
(br 88
(k 5 13 0x3d5214749925d1b45d131e28f24a0c63a90a3674a1a88ab4a32a4e5)
(br 86
(k 6 17 0x9929c8d484e94751546cd5092953172631f29d217a92f29d292d4752352525d218e9254748d2849752823c74a58d8c77487947e1a88bc4c5)
(br 84
(k 5 13 0xf5454c735423d158fc151926244a2b1716a9f1177aa8445d314567b131ab11394a5)
(br 134
(k 3 3 0x3d48fc647a9cb05)
(br 114
(k 5 13 0x93c650514a92a3e479471711e9726497a7c82c54c5444d5)
(k 7 16 0x475053849731c8f0f58fb1424a6ab14f15194a29637190a54491e4ca428f9c28d88f78c5c465eb150f58f91f8c9e25aa7c2248325d1931d4a3153225cc73848f3162e2d5ab132423d5218e8988e2f54851f8b949264c78d93e1419fbd4a8a72a4c7463a7d1b8c8a8a2ef525f1d2831b18e9094b19898a52651927d8aa118b112428982f9d3878ca5e1eb9b8ba364c9198aa0a4fa22a7))))))
(br 130
(br 83
(k 4 9 0xa3474d5485132261fd4a7096a51a2a88bc4e5)
(k 7 17 0xe14b48fa7c90a649735447c994651d25e9aa111b5088f2851f31c914c91f4f92e8abc4629123c63a9291e8a8f5488a13c4b54fa326aba42828ca85ea3d51b224aaa643d48f7498aa18f939464c58b9ab13142629c27aa9a16a70bc5193562f0d1d31112e4494247d157891546529494892850d74a22a31224f91e5093223515445e23d5d2235171e288a3c8ba86263c51752aa4e5))
(k 7 18 0x24692c5c46a3a929431f23f1b25d1525eb528c48e3e4b4c73c51d3851b265198b91f8a85f4f91f4b5192651527d462328a9cb1727ce153915748b515a939226298ea50afca64e9718f1b0da22b2393a6519119a0a3b1723a8d91e5aac41632d91a3a48929909272e29098f1f436728d93f4c95149ca58ca2ea1232d524a9da2e949aa8c9d252962a9074cfd1b2650d93a9e26f5)))))
(br 112
(br 98
(k 7 15 0x1271f4b52fcc30d663cbd1b12e46e424d9429945c8ba2a61b2c474994564e639370d1424f9328c93646c9b5ac148ca0a4ba2e4bca1415174c98e25d1732d5a5ca1b0325e828fa4ca368a9724f93aa523245c9b82a1aa3)
(br 90
(k 5 11 0x4bafca726ca511746c8f91f8ebc57e4da2a5394652c1503)
(br 129
(k 6 14 0x9746ca12c44ea370d464a9414b92524751397a368ca0a4d93e5ca2af53f50123a4ba825c905529054e91b8a8f52753e889373c44ea2a99445fa2825cbd4fd265132a49d5889d3d61ac7)
(br 86
(k 6 10 0x4bc350126c50963171e28b953112e4fd1274b89144c4961a738d93725e0225e2e46c9745e225cafca7)
(br 126
(k 7 13 0x63a151119649d2e82a741f4fe4ed2e25c8f32e3a829324da8464c9290d8ea509d2449b2a4a54bac46189d30d15c994a82a02a713a52a0a6392748cf12463fa44a526448d29414faa918665a7d42284f18694610a4e94a659ccc728d631b)
(br 95
(k 5 9 0x22e4ca8461ae501454a929c54889c76364b91b4fa328a94e7d)
(k 7 17 0x13f47d210c7295431b25c90c649926c47d3a52936f14541bc4fa15152a4cb829152e499a7497a95198bc048e89745cfa04346dea82b1d4a24e63e4c8b9328090d1b13345e728dc14a510163a6d3a24a4ca2e8a90d1b23665a5e8bc0482bc5531322e4f9e31129c80a22455118da8c6392e659324d94eb10a1cb51b26c9927d428a94e6591b428a14849b47c9932c9704b936c38ebc497c048fa7ca728d3b0d)))))))
(br 126
(br 88
(br 129
(k 6 12 0x11d23b1926c9d3a42fe5e65c4c9b9e24d9ca6ac2c639ab111364f9caa32330d17e51a9c8c9ca88a26519aaa9)
(k 7 17 0x18e5293630cc715a3a9708f5f99627cce6393750a271b1e24b97e23ccb8d8bf31c8f3951b4c9361d499394e926d3e25cf12651b1eae526cbf5089989c2c46c9d3e93663c44a314288a1689b545f8bf509aa6594622651b1cd52fe5f0d08528ca58da9c5f9ca0e6469f63646cf18991b8894e519aaa9))
(br 129
(br 86
(k 6 15 0x1965fc7492c6c94a649d9329d3a51522a8e9d265a7c789d25f9964fa2b0b252e5113476628a93e78c4494c342648d3a50d3c51b3949f5f94aa71113a57e899eaa9)
(k 7 17 0x3d49d24f1911b3a4cb9b9338c89bcbccb395363c53a4bce94fa26a118a6aa2a85a031108ea2263c9c9b454e98c867789caa32228cc3449e3a86a3685a32659e20da6f4cc9927d0b5092f8989931519454d527e22bf05b2851527d7e51a9c444a342ce59bc147a93a8c91b7894e899422671331e2251937829aaa9))
(br 130
(k 5 11 0x21c4d1b26ce5464a0c54a33c4e922642d1b27c8da8ca9283153c4e94458f37)
(br 86
(k 7 20 0x8ea5c21e829291e6597e78c2c8e91e50a46789971b0bfae94a97836a5cc7858f18da640ac92c2ccb63a6c3a85f9bcc74ca745252e0bfa0a3a6d858bf31e3665c544c925294998da7cc1a5e8e91d10b4dc571346ce963997010cb4949d938a0a34993149d8db948da0223647c4c91404fa3153272936314e56393f1123674897a169923663c462649499395eaa9266978bf4bd0126c9f4ca530d07b5f93ea7)
(br 84
(k 7 16 0xbf4043ea5cf11ab25e4e479ca991867aa749f030d0f41469e20fabf4c92f4f8f54e98f1b043a349924719a0c4c428e546a8472a32998619128991e8d8d9e26397523ce54c86391e8dc4cf14e93f11142a326630e5ed502fd23445866a93e32d233c64e7f28e36a7)
(br 95
(k 7 16 0x42d1b2248f4343d49793a0225d1d8990132c4391e7aa443e9fe364c91d4349978a8449c8723daa8e895c9d134b94d44de25dc6f5353286a742291e86c542929b9ce5e4ba7c5c53a4dd3e21b2b4753765a3278c442747b23a4ae268ac9cfea70911ea78a851530c619328aa5e4ee907aa1a629b53a32c7a9fd0131542e5)
(br 83
(k 5 8 0xa5354a1395871b3a41588e8a5789ca7f28e3727)
(br 134
(k 5 8 0x53d1b44d15236898fe7ab548da8ccb13a224e56a8e52758b2f)
(br 120
(k 6 14 0x49c25e2646a4a9193ec710e7493e7aa026592923ce94c94932c7f8da26a109b97a744049f63c544fa8d11)
(br 81
(k 4 5 0x12e96a84e908950a231b)
(br 136
(k 4 8 0x1133153a9ba5d1925e65a7d15)
(br 80
(k 7 18 0x87314e510e9598a47d04cb0fe639ca1f8ea43a3a0fb414487d30e52749972727e1fcd54a461c74893a4cb93a5c314c33a6469909cbd52d9387a9872731c8926ccb9187b1fd2274a741972363a7c32e4e9b8b8e6cc59192d48c9b9963f9eb274892332e3a3953232cc78c89bcac7f31d3f1b2168d996468419872346ce94c93a4b50123662dc63a1f5ab13)
(k 6 12 0xcb31d0118627e63b14cb454d530e4e27f273565a972331b11a49d2e6aa3614fa0b153208d5293265b1d3649c2732796a5d3b13)))))))))))))
(br 90
(br 129
(br 130
(k 5 14 0x90a3ef526d3923e9f17ea74549caa44c9d2a3354e52950d)
(br 84
(k 5 10 0x252539624fa16f52528c94e52a2658b2ca128cd5)
(br 83
(k 4 7 0x4193e58bd47a9365094a58b2ca3)
(k 7 17 0x13f3153a508961394c9433f41bd48ea3e9b23a4ec9b44d8a3ca37150bf97a7c7aa32a323e50a9444c75456724f97ed523a749324e92f4751b6589f4bd1b12e8db2ca3529365891d46c40ca494c94e947ca12c57ee522e8c99625d1b264a3528734bd364ea2a25d197893e20d7f0b2327894d4ea2a4f94662c340c6834ca3a22e978aa364fa1a5084f3151f3a4d54d878a6cbf25e26ad))))
(br 106
(k 3 6 0x45cbf32ce525d13)
(br 130
(k 6 14 0x26697272f122e1eccb8dbd49b2364ce3e4da7c509968f936a51d262937151174ba3612f3f47d4a8c9368aa17130bf32e3625dd28a84bafde2a911748e370d08dc5deaa32365194aa709761996e5)
(br 120
(k 6 16 0x49cbf47d19285172a4ad26c56a2646ca1236628c93a4d96223693a3291b0d1326e3a27e97264ad4649b8a8972b53f0b236509134648ecbd864d88d91a9cb0e2e4fa2b0d0678d936a728c85936a5)
(k 7 18 0x11b32cbf314588fc152589d252c9d2f290bf93a369912f1926c2fc4ae3a72a4b2d93a368cc5c52a2e9d24e8da4a20d8a46ca532d324f9d24dc5425e4e0f665cc63650936ad09cc9d1b989ca50a8c93a368b91b8c93646cb142c92a64bf26d3a2c4e95084346ca156c4c2048d484ad3a4b14b52e4c8bf4ea2a8984f9427f44e365187f465152851361c34436365194aa7)))))
(br 128
(br 129
(k 7 20 0x889ca5ca749f3a48ba2b1922626e9093a8dc5d132fdea72936639d25ca84274a15f946a712e6594663bc48e93a8a847c65136a94e65a94639cb0d0e99b89923c4cb1ccb3a5e217e63bd49b27d133a542888f129ccb52a1aad0a1569ca529e20975f94652a64e5285eaa9)
(br 86
(k 7 15 0x13272b1c4dd7e639971b236639524cc5c2463a549724da7485ba44c92e749794bcc78da7c8a9d222ee942e3a6ac4c31ce5265ea4d9d289952a1236639cb110c78d89fa372342e2e4d949899722660ed25e274a94979cb0d196a7)
(br 84
(k 7 20 0x2669731c9998e32e46a54644b98e9d13f4b98e8cbc491853d1a7894a72a652146541978733c45fb0ccb8b92f2fd3a63c6c1e2c72fccb82c4c10a9b9d2bf31ccb27ce52e60aa108d464b944e36638c74bd3f1123650a2274a8c4393218f3732e0a7291b23642afe2e20a729331b31d3a17272c15421e30589a22749470b07a93e50a2e7f8d946a7)
(br 95
(k 6 14 0x8aa5c22e7f509327883f9cc9b9aa894ea2b1b1424c9e246d3b13187398509ce6e65a7c44d3a2e244a7499395138dc444bba41fe370b23a8a9d265878a2a8894e85996c31151427348cbe370d)
(br 83
(k 5 13 0x2368948ce545511295194351309196cfec332c0fe509cb1b6199630d3e3954a889d32f)
(br 134
(k 4 7 0x18e8932c4753a72a84d528c2653a6aa232f)
(br 82
(k 7 15 0x272729324fd2ec711927f232650b9783f9725146c6c1728da4a7f91a168c93b171429ca164c88d93a9f9b9961fc85a3c99c746191a91464479ca971424cbd62f05065c748d27e63997238b93715117466364d899048a16818ec5d8e5cbc431d0b978c723b338b9ab1313f2852ee912f8ba364c93a6a9d2a3)
(k 7 18 0x2e418ec33d4e94ba461234949182b1ce9858b921432d252e5214487b63c163607f61c8ce94c93624699c5de29d1731509732cf1638f11963cb1e369f172414d546c82a649b4ec4c27f0532c993c58e1ea6acbe3608e9fe3663a247a9864ca5c9f98f19394b98b90b748c70fe63c6d3e23425e892e58ef535626a109b5c93346d1d2e49b4e89d26f0542e271123282a224c9368a9d27889745450cbdaaa3))))))))
(br 120
(br 130
(k 7 18 0x5f93663a8418e8da863a8d05fcdd1347e364ba064c9369d454224b94691f4ea2a9f05cc6c9b40d3b1123663a728fa070d18e1329f4451a4ea2a45d1181a26a911aa313346d25266724892544cb93a5ea5483a9731d245232a51f26e8fa7d03264a34558ea51ea4e4a32a62ea7)
(br 129
(k 7 20 0x11d49450a649b1178ea349fa74988ce122429426d5fa9c8591a4ea7ca32e44fca18fa423d65e4947a91a918e9525c91d2e4476625892e4cb1e2e32e3623c9728465d04a093254ca4b922f1d858999324ba16c74d87342cb932c9b4e90b2e6221cca121642a2258a6cb94f898b2d4e4a49f484a111a5892e89952c726cb974ab48fa4e4d93e89a3a549eaa51ea4c94e4f96251a170d)
(br 83
(k 4 6 0x1ea5289f3d4a58d9fca3)
(br 134
(k 6 14 0x46c9912593a3e858918d9ea3d49147d1b8bab461a3e0de7b9389147c5fa3f7f46cfe45d2e25c9147cad509ea4da751523e9f29a4ba364ca324d9238b93e25ccb5fac4a3)
(br 133
(k 7 18 0x45c63a2e479272c54221456a348ba452332d2e8d856cc4b14c8469d2a18c8c74d89cb0ccb2ba9926d3af503125c25d1b485326d56a3315141265ea8aa324d9d29f15b111864f856ca4b14c93a30d425c831ccb4451b48532ad8aaa49388f8da324f9361d44e5eb2949c8d4652311e939624892e8cc5c992a49f63a948b9364ca22a3)
(k 5 11 0x504c325c6392e2b46c65a6461a8430d8e9b0565f95b170bf4ba364d9529d0432a58ea5))))))
(br 129
(br 88
(k 6 22 0x12f371eb192329b14d354a11bcc723d21274992326923a8ca452f170f65c9254649b749cb0b12e9ba324d93a9f1d3131ea9ba8c5f98f1111b3a63272a9442946a7434a08da8c946a9)
(br 84
(k 7 16 0x5cc55211cb1f15a3d5070b0e71b08d3e8912352523d218b98f19242464e57aa8497a7c6a93a74c4c8c931465ca63c443d4e531e32a317230a368995146d1365a2a6393ea51172e5ea5293a4ecf53553e50a26888d551c143d4e5265134193e2fca1415172b49f65946a7)
(br 86
(k 6 16 0x129274e5484495217a9724e850973418e88fa42f54ca364bc8d494e52e4a0c762a4bd3e13af52351d46c9f53887355252e44f97274a0ca18592742c992626ab962225cb920e264549d44e1abf)
(br 83
(k 5 12 0x1374649b27d132c688a423d63a8da1a245118ca2618e2a4fafca3)
(br 134
(k 4 7 0x9126d0b4151522682ba4f5)
(br 82
(k 6 15 0x4c44fdca99a4a07341c5d22395464ba364da2b1911d6588eb2e3f0519697a7c4b9728ba2a74c4c8d93ac7)
(br 81
(k 6 13 0x1211d24cdcb19125224e53a63f050f525c998289ca249f98e978c87498eb92662b1715f31cf69d03eae485234c52652162cc78fa329f23311)
(br 136
(k 4 6 0x2e49b45d131224da16829aae5)
(k 7 16 0x32c832424698a74a7e448f54ba164ca748fc645c8894c84b1ec9b2654d4ec142632f25ce6474e98c85cbd44cd72e529a65a760a9f1328b8992fcb94e91974c4c36897485aa8598e658b1cdc8fb94e946cfa0f6e599932234d546c7d26274cce323d4e52e5361caf512e8586d20d217ac7444c6c72a3e5fb14992e62e4dc5c9f5331ea8e98a5cc5d3a1ea5ccdd1912e6aafd3e1fc973a626a1)))))))))
(br 122
(br 130
(br 116
(k 4 11 0x13f89a3e5ca1ac723e86a8ca8aa4cb27cbf)
(k 7 16 0x8c87d3f98e4852e4ca8463a6c5089948e370d24225d1f4858e4e4bf48e362fd324da1a9d063cdca6c7d198d92e4c9964da1a9f23e8b9969087f234bf8d92948cd54852e0c34967e65a4648c6c974f93224665a4b1b45e324ad1b89aa430ca126c8f92262a7d8e18630e925ca324ea3636a511f9f921448bd8d58ec5d290de4298f214b8c546d4a4c921265361bd1f224a54ea1aa322e3f946a7))
(br 86
(k 7 23 0x48d294b51d4ac89454a52c4d54bc9d1b14f49d2f1726c4b93672a74b914d9f93f8bb1c6394145ca59396d8d97e749364c9caa114f4ba7e2fca132e367293a5c98e4faa48b85f8ac21aa329939628d98e0fac745cbf509526ac4c8a9326284b65285c5d1332d2e264cb8d92963c34a7)
(br 84
(k 6 13 0x2fc5364e971555fa64c712e589d25f99692c646593f8c97f1717e72a74a6925588974c97274a7c46cd522e8ccb6524f9d272a84495aa4c96272a8c4ba328b94e355175097f13)
(br 83
(k 4 7 0x8a99652c6c18c9f45d13919470d)
(br 134
(k 6 13 0x4b51b17ec33948da649b12942d139397e8d9331724663a744dc54b68fe8aa3e63a7c3d9174b9326589731d3a4d8978993eb1232a3)
(br 137
(k 6 11 0x968868da9493a64d511963a6c90927959ab170c98872d4ba7441a3abf0bf9398ebd88eb0c868d93225cbf8ca2e45daaa1)
(br 81
(k 5 10 0x25b1907f96a329746c994544b9d2589aa9b27c9d)
(k 7 16 0x8d18ea79866a9229746c469d2354fa61a36a10a14c55d4bd1f91a645092e4cac42723ecb4c563a6c9f98a6582c67e978c8734fc95c9c8c91e973a51f256c346c9950c5c48ccb6189132ce5c18e5439324d8969d2a18ba744692e489364bd328da2f1511a729968d92e1f8c725c9d3a9324652f8a93674a7c3f9274b84a6aa50c9d32285251964ea5d1f7491b8a972bf))))))))
(k 7 19 0x133394354bf225429299661c74b94541869291e9f28428487445724a48f8ea451726462a2a88997194349d63c7c2e4c32849c90d8e8889fa2e50a5cb999a2a6ac4c6aa4aa79965ca324e88cb1e3e274d58989d4faa50b22e85a2a4b525274b90834b49f4a522929364ea1b1f23f0b8ea8c4cd865099628e3ea5146a7)))))))))))))
(br 126
(br 86
(br 94
(br 112
(k 5 11 0x87a1649e4a86893a1e4622d0d2348f49a228e93f1172324d1d8d94ebf)
(br 85
(k 5 9 0x49c49e3a589d2e72ec73c3c89a3a4d8a52449326e2a889470117e73936809d2889470d)
(br 128
(k 6 14 0x21c89a3a8192a72a6c5da264c90e20d371503292a9b46d8e72c2c5fc448ea8c4c931474893a50b48c91254348c24893274c3dce72a9426ca38e84dc4d8e889ca5fa9c73a1e7892249a224be270d)
(br 133
(k 6 18 0xb133a264dcb144d16913a487915445295066292873912a549d3222e464aa364fd2554a265f962c71ce62a8c5f9d251c34e5)
(br 84
(k 5 8 0x24473a6ce511324d2244d370f1224d9ca2ecc787c0c6392231d3711236a3)
(br 134
(k 5 11 0x1232269122a25e96a5247a2e629b136b1207110e74d976a7236a3)
(k 7 16 0x4c5232369582661e89c9c93c7445b9d7e9104598a96a5278c8e624a8994948f254c589a6c919264ac4761e73843a4694d063622d264aafd2244d1d2553715089a3a58afd22265154d89172c0c18a9b4596213289a3a915fc4448a2a4992a889d28d98a72a8c4bd0f2652723ca37884949587a46c728c519771b73a948194a5891522ce946d23264952c5ce7297ea7)))))))
(br 93
(br 122
(k 4 9 0x506268da2a474e15395650afccd)
(br 114
(k 4 5 0x294a32a4c50fa5894b27)
(br 88
(k 5 11 0x1271ce8e91f1b2ac93c4c2451398c0c63a948d956a311b939e2e111650a4e639ce5291d8899b0f)
(br 85
(k 4 10 0x73a0274afc5f9ce8e8e750a228a98a66c3ca5)
(br 83
(k 5 11 0x1152648ec0c2357e8ea031b2a49da4f1324e8e92e4bd1d7398f1118ea31ce4ba027891b0d24ee1)
(br 134
(k 6 13 0x3844bd7e81a6a73a34e924e6399a544cd49d2e61e36245ce9925e749ce46a84f108b4948f284bf4cb1422c5fa1c8f405328192e4bdc31111aa3)
(br 82
(k 5 15 0x44d1b4bc21e629391a929224aa3a21e3650a2a66c3c97a8c4599ae1)
(k 7 20 0x11d2a44c8e766a028e9531b11b93c4c7391612f89a3a4792e4aafcc74691b44c974053311093afcf14766249d2e474e917e739228ea9f318d9275492962c0c899d246a8443a8c4451b4764ee1045a5dc20d24398f134748939d2723cf12551a44c953a463a2ce74c8e18d9274749531e225051d8a9313a421c993a52e7398a8b818e71c28d3154223d9b0f))))))))
(br 112
(br 135
(br 82
(k 3 6 0x22c93254ab3349f)
(k 7 21 0x2c9265491693a224aa34cd08b3c52e44922245621173144d2b46a4a4aa022351e56ca92452b4452949d252564622d258e88b234972548f4988724ccb4de3625c9124c92a228d9627d4cafc42d7e58a068e8679f9034b52e8d8b11f5034c93a9f091a2c9925d7e4da066689740d3e4ea8425c8b2348f264913c51b5f99a4f93b0d196262509972948cf11171d5f89726d034753e4ea22ab))
(k 6 18 0x1233c51d4948f24d0116280a2c45c2c97a4e50a1a809165884f99e7e91923489264a9278ec6c99a4e4588b8da644cc8b2548f4691b4f92649c9523ca2a44934ca3b1123a809e293a1a45a9cab))
(br 88
(br 133
(k 7 19 0x47b1ccb24c3dc0c988ea66c744ca1a88a065fa5c639971b2749b12e789ea4d8cd26ccb3aa7c638bf3a93665c4c669ea8da1a9391a47a06659ce5f9364ea843353e639e25fc3c63996949cea50f139ccb94a8ce512e47a364a49d40d2250a1ae9)
(br 129
(k 6 12 0x89a5c97a3a8d9324eb1c5293ae70bf98c44444e96393a55996a327e888f64b9424d93e4959649c93255132449b25ce952c3c36b94879eb0d)
(br 134
(k 6 16 0x12f39c39d2544e631b2629a9d224ecd3a92a7a9ca9926c4b9ce4d9e29d2469f1ceab08b2649d6397e7293655a8489b2ca318e489ce66a367293626ce74e93f0f)
(br 82
(k 6 16 0x12548ccb09592e89a4f316399a489e24dc3c4949529d8e0d273cd4952461e78c6c9392e4aa4a8d996f522653b9478a8ce9)
(br 135
(k 6 14 0x971f4cb2669119674a4c9519a48c744892a9912b1b3949b1224d9ce9d097474cb2ac8f48c936693a5f9d272a7c66a264b87d8d9d25f9caa1)
(k 7 18 0x4bc91a5c9f88b97a4a65a4e4788b29c8d334992772523cfa729eac71292348f3c5275f84951647b9d9a488e723c3391e72cfd2618ef539d2a2fc913363a334c7254e54c8914e863a9e989cabf898919eac739ce550c6c265224e93e46d272acbf739362473163c44a3))))))
(br 114
(k 7 18 0x8f3151b24c9527d011849111343a5e21e4e478f54a92622d2e4f8f57492f86a341368dcd6264f94646c9b435eac71362fccb8993e86a170f2524a9424f9228da1644c48c8f2852f4b49f49e1f4121e44cf54693e44c9542e468b11e8092a9946ca3639d2a510ea711a226bf27ca587946ab)
(br 85
(k 6 13 0x10f1349c43897294a1274bf3a58ae728c2649d4558a1327890a65a457e136c5274bf4f94223d0324ccb254f15291d27d112749b73c3c73a022623a997292761e4f929509e2519d30d24ef5)
(br 129
(br 84
(k 6 16 0x1019abd49ac4c9d39c73ac68d93ac732c9f252cd11a66a84c518e4e8264c723e63134549f5f9e31112563a8c2758e65833b34bf4f94274c3c2e313107273c525404e946ccb27d7e7399aa7)
(br 83
(k 5 13 0x11d32c9f4351128c9aa528d98e4a9354688d8e93e4c5154749f31e228689f78afce7)
(br 101
(k 5 14 0x1112532726653d5f9b93657e1e8d15f9ba7c66a84c503ea1697235273349b24495879eaa528d01)
(br 82
(k 5 12 0x9f2161e4b8a3a509eb1b314fa4c84fcbd272348f284954061e8a91b45626c7)
(br 135
(k 6 16 0x4744c8569323c9523a9f92a9d404e92ea2648d49cbf404e9474c5446628a93ac718a4b93a5f9d29f12f49c95275154c97e738bf3a65278c344b98a7492f6393ea1)
(k 7 18 0x10d48a648d2548f21a9d314e72271d11d2564e971324693a4798a73a028e8e74aa1b1b12f89a3a8691d2550d789ce21d9a23a74a2a4bb9d361c58a4eb1c7a8cd23a449d2808f33125c7aafcf14348ea758e62a7c0679392a877aa3a4b91d25ccd4558e474c73153f0b11a4c897316264e84c91a80a3a8d98a4ecc58e4753e66a846393a2268e98a86cc51531c9f5f9e3111e2509d24ba2a8093a8898aa3))))))
(br 133
(br 134
(k 5 12 0x97939cebf1ea9f26c739369d0bf244cd9493aa128cf13a4cb)
(br 82
(k 6 16 0x877391a65b1cbf87943a7c45a543ea8445a5c4958e65926489291f54249d2b1b12e25d1b8791e4aa64a3043d05164c532f112945a0292a2a65a36f544ce9)
(br 135
(k 6 12 0x8724c952651b40448d01496628e9969b13f4da368eb9c65a74e919a8e88325d8a6593a5fa7c4ca026693aa1)
(br 81
(k 4 11 0x4d9527898a5092e65a024ea22c7)
(br 136
(k 4 6 0x66b1c31d9a9f2c64ca2a9b11d8d98e4fa74cb)
(k 7 17 0x488ea8d11b1d24e8098e7391d62a5c66926235014a88762c6c49d1b17325e6a8d4944ba4c9523dea4949563a649791e80a3a65a6c479227398e8ea745493a479228e9268aa02e90cd8e830b9cf1255353d5320f29a91a8e9ea54b1d364e9969f12e93a4a4a93a9a91a8e996254a91eb352828d4757e74c4c9a8ea629233d532474a932c3e922bf8993a748c549c9325cf13d59aa1))))))
(br 83
(k 6 11 0x88a64cb0172951a4b9964ec8c31916639ea4a9354be1a8e9e2bf0992751d18f11434f15f94666c6ce7)
(br 134
(k 6 13 0x2464ba4e4a93a8ac3c7aafc7a843d36996399673a3466830a4e4aa2b0f3a4bf4c9eb290e74582378589c9ce75f93e65c44919965fbc4a3)
(br 82
(br 81
(k 2 3 0x4792ae7)
(br 116
(k 0 0 0x0)
(br 122
(k 4 6 0x25cc510e46a2d2532d1b)
(br 120
(k 6 14 0x1124291e7d494874ac8d2852739c989428e9362865246a4e4b99a4ac3c50a269926e224992348f2551715)
(k 7 19 0x12d4ad272352340469254913342848d49c874ac8932cfa9291e45527235ce26c398c289a3a4da528a92e46a2c73a4f2523a4da524ba3c953361e12e8a8509866293c3c97a2a9591292a4f132553239d13404cb43c9292a5091a80a3e36c708d8a821ccd495156398a4b92647937314761e25e47a1e42b1ccb40432ceb1d4546598b23256369f)))))
(br 135
(k 7 18 0xa0a524392e93a644d51b134751146c20c8b4bd324d51a7383ea664a4c5134792a3a53580a3a88a6c9d246959124b92a306874bd3589a3a44ce94753a263138da02bf099669d28e8cd8d8934746f23a49a2a8325d8a4e97e9f0ea2449b4691d26d3ecb0ea4c865c4d1d6392e44d018d9ce4f93a4d4933c59aa1)
(br 81
(k 2 2 0x142c7)
(br 136
(k 6 15 0x8b56d2389a3a21c932548b4048f4752e78afcc713548e264a8cd63a6465a6c49d1b89a3a2658e65a74475152a58e0f249a3a78b36364e97e9f)
(k 7 15 0x476825f922789d280c5425247cd5ea80a3a49c75252f5275014758e47492c9d9611d24d7ef513d25532cd3c4cb4fc6c97a6a12e47a4e65d051a25ccb8e93566a364e812e959ea49a024794495a09718ea34244973d51525501918f59aa657f13126127a09271b39c74c74f14691339d3223ce93d4f125ca932ce74d93a46d3e44d9aa1)))))))))))))))
(br 112
(br 94
(k 7 16 0x9284ea06789ed1e8e903539275da2a4348f47503336163c4a740cbb52939474a52c4bb519522a602c70f678925474914993322d2b4951b23cc7116892c4f15489ac951d48c38952479e28ec4d564c4b1434ab27f272a52518e93a4a55c8d1d30d4ebf)
(br 88
(br 85
(k 5 12 0x2148d474cb23cf12457e19cbb3c49726d034753e4e9530f)
(br 129
(k 4 6 0x8e9768699af10a12a4bb296630f)
(br 83
(k 3 4 0x25d092948e986bf)
(br 132
(k 6 15 0x1271261ed2a5db1c5fe469991e498c72349123c9389a3a970a13364624cda10aa14ba6492a370b26c1069763a74434bb87a7c92a94a3)
(br 82
(k 5 9 0xa148ca327497334bb08f46ca92ec9f3e8639f4bb9299b0f)
(br 135
(k 7 18 0x236234da50a4c50a16498f147a4e46a369525293a1a4698622cc35088b494c324526bf21a94a164291a9399a47a3a489269703e9267b479429187d2848f2457e4ba649fa62a9142549e29b2468d932548954e4853c52342c8f22c8d474c724c992a52e9d10a4a9318692e4e9529f08dc352523c914299a5493ebb)
(k 7 12 0x28523434cb21a9293a5195265a7c9f93e91946869529711e929464993a99246519527ac6c4793a4992a5489548c932a52e8d895434a97ac4c4591e919222450d23d2622cc332d27235235493548c934c8c746d1d10a4aa1a9f18ea123a4fa5e162628323ccb244931269bc74f11228e9425da5c459964792e48aa626bf)))))))
(br 85
(k 5 9 0x25ca509f32c8b264869968d2561e21d31284989ea50c4d52bf)
(br 132
(k 6 14 0x9915cc331d2e8ec3ca6a7ca311e9ea1a8090b474cb49d0a2352a48d1b435018990f40480a54934752e49d7612f0f4f92324d0b25d32bf1275fa225da9c2261e5194ea5)
(br 95
(br 80
(br 83
(k 3 4 0x22497474c3)
(br 130
(k 4 8 0xc748d1d27c9712e9930cbb)
(br 137
(k 6 12 0x96a1a8d25445c8cf54044798ea911a61c742561e7a845cd4f14392685a5cbb11622cbb3d91249d1a8d91e4b9e249a1699)
(k 7 17 0x1eabca143e9168090a479861b4f597a1a8d27e9124e5dc8c9307b9fa1a919969511a49ccb4fd2a9188521d2731d1d24d2e5d9554348b30c974fc3c4288b23d1a6188b9193e4aa022550d24d2f0b1125d92e4591e4f926858bb4352730d0f48c938da64429964793e49c8f25e1e21e365d98ea9))))
(br 83
(k 4 12 0xbb404f14fc8b49c9f91693c8d2532cc325cf5)
(br 137
(k 7 17 0x1128b4d505494cb23c1ecfa428f548887458bb9598e82a4a65c8c3e91e7a9e29524e829e263c4493891469ea4782b22d054464663a5c9891e7a88f80a231b27e9891e919013d4f124636889313d511414f14d4c74ba6423e7e8298f0b)
(k 7 17 0x31e4a952464aa348f44491098c3d0e45a0a929376598e4784ac3c8f414c74ba230b10e4598e9299647a468585d9168730d112461f1b1313e922889762627d3c4f524511858f542c918da6497a5696aaa98a4a479766393218691c3c8922e1658447a149530e3622296aab0f46c9b9ac8f2ed2211b0f31d2e65c049ba7e82986658850fb2d21d2b2248b415252eccb30e3611546e6282a361e9f))))
(br 135
(k 7 20 0x14c8349d0b9287d4ca4680a064ba360fa99255054e89740d3e26f254062a888855080eab292a7d4e91a4898e669264ca0a971369f3c412a89a0a78a752e66a3663a8586a908d414a549d4254905495138d92f81a3a0f616c8b42a852e31d354152530d1d40c974f88f8a8858888720ac766aec46c8b49c8f234cd50a2b0d)
(k 7 17 0x1251e2992747892e4cc4d0346ccd4450111ea113e4b8a19ba068aa23052ae8da068ea22808a140e4e82aec9299a4ca0222496c9d055da9481a3688a025091b41576a311d78a0a808a12ec48c2723c9325d059faa49b2751129626a725a78a0611b40ca350aee5e85c3492a2253a066692529d119ba02cb)))))))
(br 95
(br 94
(br 99
(k 0 0 0x0)
(br 130
(k 4 6 0x21ce91ca4dcf189aa461a9d0b)
(k 7 17 0x2550f127193c4910e748aac08d394809aa6d3fc6d86a70c353c54879234392278a3a1e28ecc63622e324c8ab8ac4c2563222d5624649a3a44c6d4e4c8a78a9e31122a474d54896274c0c48d2a81893a45561018d93ac32c54e74c34c512281c2c4c9e221d274ac992351524f0b39c2890e8ac6c73bc462a03196188749d154948f24f2346c23d0e993c481c650b898c35396246d19395d2a9)))
(br 115
(k 7 16 0xd544505424f11274892320691a463a809325d93e6392384a849fa2a474c32751591a06a710346c9d3c52748a124aa021d5093c4954f93286c2c40d324397650a36749315552b27450a568094e8dc8d8663aa498829a0e4646d2785927548bb63a222455f4453e539e281ac4133273a522ab)
(br 88
(br 85
(k 4 8 0x11302fba61e81a225d9e291)
(br 84
(k 7 14 0x27e9ba2c8f14f231cb1108f33a6491a32789969791e5da7c36a745db1c464e5494f12651b6193e63c3c4594e47a36639e24b9ea4acf52ecc743e323c51146d3b130db0324e4b92f4692a9291e65a068d98e31ccb898c74fa230b)
(br 133
(k 6 17 0x31cc323c9d28845a4a479c652932543dbc42349d7492a970f64591e20e464983f4b98e990792149d425ea489264952a4ba7c8d9ea658773ea84638c732ceb134443c65f0d0db03)
(br 129
(k 4 7 0x898e998976659aa910e65d92297)
(br 83
(k 5 12 0x72996f5132914450d2531d3c448a131928448996c311665ae212f2b2853313)
(br 134
(k 6 14 0x49c48c914a8cb50926244c325d328d98e48d1b31d3a535354fc3ca889731e631324e4f98f112365d98ef1)
(br 136
(k 5 10 0x8cc8c46e6289a4c43d2a9727c9892e78a649d31ce5)
(br 135
(k 6 14 0x247091cc9130c9592261a26931224aa32499764658e97113499871b0933e91e5d98e4ba64254f11cd2e1cc949968b9192644cc38d932749ca6aa843c4da0fcc34b8974c98e9d1d23a899466129f)
(k 7 15 0x4fd359b98e5dbd5091ea84a4a7491a6591e931764f926479969529e61a1263a844f91e8498e49a649fa4e849871912736a749f97665bc44993123cbb3c52e25c63a4a6591b23244d546d3a23cc725cf14c94313)))))))))
(br 93
(k 7 16 0xa9434a14c8a748c4c21ce94b48d98e22a48a1cc74693313548a7464993154221b1b4ac976ac9c9aa4e74913264c550891a3a8ca1a314e950c24a94f91d46dab0f10e1529193aac2ad424fa2254a2a81c1455a0680942f122641a4a8ea328aa06639d27292e29da749519314e940d13549562828ea068d314993a542f5)
(br 129
(br 84
(k 7 18 0x1f4f1264c546ce90cb1b501989298aa324ebd44b9e263887244ab46c8f31c9d4687d23cab46d3262a327ac4c4698aa10449e33125cc7494f5899354a5118a9d28da326593e50a9c5ad2523c9d284c7455eb0b11b466aa729965598a50a2305)
(k 7 19 0x1129d314e93c4cb23a869e24c91d8c8c76291d32d3e234993c50d464c5356260fa459968ca24970da47a4d013c4c7264c527ce9879133a60aa122246a4a8698e2350d3692e7889127cc746d3274a0a1b499414c750a9c4b93e869e26393262a0b0b))
(br 85
(k 6 14 0xa13a5054948f40493455192a4f127c479964e9328c89d27cf13a61a8aa0254a448292a4c93a284a732d0e7a8c532e2a475e222e2216c9a98b0f3c61a2850523ccb25488942873d55313)
(br 130
(k 7 15 0x4bcdc949967291e4e89f42c7746e5627d0b46c9963a330910e4793a789264b8973c63a4ca328d99713055e7e8ac4e6ea72824688aa468dc3d0e2648d48d2253942728878ca2265aa489a163152949499a09a32152d42d2b234994893e25dca8d9e2212549164ea5446e9a8742d42c3)
(br 84
(br 133
(k 6 17 0xc33d5111ea959128d32d2523c4ad867a91e9727f0146c48a1ee92ea25e7e4591a80a4a4792749646889278da644ddea9f2028891a4aa4a8d8c37a9d29d31c4fc834ae4e639971311aa1)
(br 136
(k 7 17 0x12a9691945a024c48b4b52b404ba4ad2f2152d4651a8a9e243c8b32e36c311241861cb52e998c58d91e91c4c9988b44cf18da9cbaa3678a640d26732c8d4b94e789314cd1b89a744ad2d2351b32d19454f187a7cc7)
(k 7 18 0xe54b4cb4ac893a4f1254214951f5328089524697a5a95d049946a4a7893a4f9424be32c331c939414689510e854c88d3154210a994e98e2028787c6c22a873064aa0218c2b63a6646145312848f46c0cc54c711e999ac4c1d28531d326588d10e4ccd626a7)))
(br 83
(k 6 12 0xfe7d24c4598e61a844490a9d454728e997c344c942f113b111273f92611a4aa249724692c251d31c72bd488a5e8498e7ac353a21cc331c993c54313)
(br 133
(k 6 16 0x47a352330c93a366598f0f2824591e61a024ea4c3d93a951164793a3a98e973c443c2493a3649e127a98e990c3458ea4c92a4e98e84b1422c95468c7255329f2023a9326192e8e9e31324f0d)
(br 120
(k 4 8 0x22680b0c9f31d294348998e99)
(br 135
(k 7 17 0x13532cf6d5234939169aa2672a5c939534ac8c49c956a91a47a4cc73a49ba261f4ea4698e74c748992948d871b26a8ec24439864798a4b95391a3674a643a8d54699686986355294b92a8d98e80a131912e4764625d268d92a62923474c784a1a9d14d22cc38e98e849329f)
(k 6 13 0x1273a48f26e93c8c9531c63c7493c244fa649398e84c649198a49a128692a9d26e63a1a72a1265c043f8912551a8e9864ba124053231c974263313)))))))))))))
(br 122
(k 7 18 0x2549d4549f424e511e4a93e85a364ea950d40485a272f1424ea12659372744788f8ea5e26504c32852524e51a5ccd32d0944d1b2761620ce54bccb8691d81ac478a068d8c34d9355393a464f18999a4a501509d21071346ccd2750358aa47499666a9a85a52c5232bb)
(br 93
(br 114
(k 5 11 0xa13a42951b133145898a2952d46cbd29d09464c589c9d05)
(br 88
(k 7 21 0x8f27ca312f50c9c9793e8da067892f27ca33c542e727a899aa9391a92a0688a328d9325493e7887b25c9f47847a324ba3a78b0c9f40d4229a8f66c3c43d2e63a364f95220cc744d42a50cd87aac8d9325593346cab478464cd3a52e73c3d1b2ad4224b0f4f88f464c7444d589846d1331ce73551930d2b0f5294709)
(br 129
(br 84
(k 4 6 0x49c22cab52b9d0f18ea7)
(k 7 18 0x972ad1924aaba628ea7c98a85013a41534c91a8ea4b3129af1464bd4450166a26c70912ae26465134599b0f063a263a24a62b9e361070f4ca322ce4a98a7f25cc74662a24a78c751b2d2879e3194f88731d1b2ace93562631c9946cab44d4246d46a507f668cd444d5aba1f0522637a4e0bd2852997cc44c49528e5f1b1164891a94a4a51c54bfa2aa7a3a9f25d0d3a519444ab415cea7))
(br 85
(k 6 16 0x21246a0a78a3a869328a95723d234151d3c5154052e4fa26295423c62225501434f15e9232851d465134059b0f)
(br 132
(k 7 19 0x414c34052e6391e919d28ca3b0f20a63a031b31425c9539e1e8da642f2974661e38c4c10e92a3a6399b434453391a0a12a92a0acd474c3314973a48d9d28e91d314e2a14644a9871187a7c0bdcea307b439aa8c877449426185bd2a8ea327b4b98e39c974c887a0a8db9cc712325e1e8da64fe3553324a6ac6c255254651d314973b98663c3d3e284c7356260cd46a5232898a11743da7cc33a4a548dcea7)
(br 130
(k 5 10 0x57c524cd43a94638c54752e21e2a44cd55491d2a53e509132f4d566a230f)
(br 84
(k 6 12 0x2842d98a93c4c93912789aa8aa324f942538194be509467f27ca78db9c939aa4c9d28aa0222d1b4550e3c4e96393e46e2644cc53a5430f)
(br 83
(k 7 18 0x48c2664646e3216d4b130a18dc9c86a3a4893e7494a8c9422189793e5094acd1424ba3333458952952b1194ad4a894a466a2d2349437a7c9114a992763ec74e912f919164894a8ea1aa12bea344636e7)
(br 82
(k 7 16 0x265150438ee7f73a031b1129398692893a1d8e4c52d12a8b3c52e8e889255018c8c740636475198a8c566c3c525572351d8da5e254cd4561e43d1d3c4e98ca7c62a6a2d98e6ac4c918c322c9f3351b314e78798e46d3289a84a3)
(k 7 14 0x1252451d23b1b4052f0918e848a3a8d66a2b0f11b43d9b19086a4b237389148d112561e8ca028ebc461ba48693149cf1474913361e11b311ce8098b23254e94363624f0f39cf121ecd4c90f46cf111a91202cd4363230d5722cf1334a88e2c789a842842f988cd639d262a8c629d2bd))))))))))
(br 94
(br 88
(k 7 18 0x12a91a3b2511e4a92678c6d1110f49a3b192a49108c92b0f29dce9b05f23c9d4449546d8f1335473aaca311928e4acd29a498789ed1e538a7334918c9366a8e755a2251c34638e9444d5369cb0312a789ca668c7739ab0b)
(br 129
(k 7 21 0x9b335251e254a948ca2a8da0a4e9d2a34450d1320de859164698e9b14a85a3c91414e946c74a364ea0a66a643351719435461fc479464a9d24ea1a8b55847ccc47a8c66b1d52e714a54a228ca0a26c8b4a466a6282c55190aa45a328f3a4954351b10699274a910e789164c9d24aa1a8d93aa373a9c55a3a9fb54e5)
(br 85
(k 4 12 0x8ea4e46a0a669e24aa1a4d6024d93ae7)
(br 130
(k 6 13 0x1069b48d114550b3147893a54a94e526e889e274a8c8d91b4ec9925519334f16390f26d0b5491b519aae70c347a363a66e474a373a22a7)
(br 84
(k 6 14 0x9b3344a5274661e51c944193a8ab0ca5314246949d3314da3666887274a52021c487244e93349d91a6d8646d01519aae705f2193a8d91b274a373a9ce5)
(k 7 19 0x62a5a45a4a3153a8e9368f1172311e78c6c5bc8f7392b49c499e4f10c33365678a3c97c8e1e22cf18a87510b2530d2b3351549c7924cf18e861a4e4cb9d018d84abc6262a695a2a9492a9392680c3d1321e80c6e321864cb9d3a72b1c49499739ca475013963662a8c2572f2342f8a71d23c93445e24be3223d4a7293a445233963622c30cb251c6dcea7))))))
(br 88
(br 85
(k 3 5 0xcd4349714251b9ce5)
(br 129
(k 7 19 0x9532d1e4ba36889d2c712a66a3a4b9d24ca7c2551d4fa6c639324da7439c97466630d09746d1163c4c4c66a3da1a27cc725d4a27d364ea26a109f46c912751d25c9944662869e2749ab0b099285113a58ea30e96388f254972749b3c61e25ce73c4d585a264e4d551aa48e92e4ca22519d273a9ce5)
(br 84
(k 6 10 0x46cf10992751132d1f1312a29ca38da1628d364e9aae708f639d2659aa4f84792e8cb1cd589c3ce5)
(br 133
(k 7 20 0x24632c8f98a84a31429744c9193a9912a51996f144414a4ea84c398a4a91a3619d9a4c4669ca754f8a14b8a139491a37093349f25c91275324d89b32de274a230f3544a49b6694a74b9c19b2f39c9f28d8e749970d)
(br 83
(k 6 13 0x334c3264e511e4a9caa528c18e468894686a328d04ba23194252332d1b9d8834ca1a72c4c4b946e7)
(br 134
(k 7 18 0x4cd233948b4643dddd273c49924c47936e712e4990f46612789353c52f3a51b47b1c87b2c48d9a22d964e9ca9f246498972649d46d8f1326223c93738939e2499d30f26b1346d8e48d964f936669caa10cb4fb54a3)
(br 135
(k 7 17 0x26c8f11948d2a4993278a5c849e24943ca4d1b4749d3a51ec719acb3546389b669ca9f12525c47a36e94658e6ac4c2324593266a149d2549b24d2e25d234649312e78a549d46d8e48d19659aa4dce70e30926d3e72a84232919ce954b9094c52524d133951b638284fb314951b6583e9ca4a92ec74f9366a93a749294c441c65272351348d1b3c4d539d9aa5)
(k 7 11 0x9393a6d29519264e528c969d2848cd91a2251a328d11e4ed264c63648d3a49ccd48c934b97148dca3949523d1b275114c93b4c52548c65a4ce54249d52c4c4b94a61929235092754225d366a83354a8f0cd4fa84d528e36e7))))))))
(br 129
(k 7 18 0xcb39d6349ca51ce23331416c652a02cd11a80c6c9d3a487c4d11202a123282a9c65a4e52a26738a5b1bc46a9268d89753d4a4d93a464e941511638a6a7cc7274e926f053561e20cd58993331d42519ca2944ba22549aa9b20a8e92a4b9d26aa7d0d13654a849d2528e9528294a4d92e4748e92a9b25d3e4e9aa729d289a1b0f28d56c5)
(br 130
(br 85
(k 5 12 0x23a4a93a4b8992549d4f942549094accd2a48b23d232649d899ab0f)
(br 84
(k 7 20 0x31d254a9364fab30f18a4693f1b21ef14644bb2cd50ce91a3639c979ba4a0c348a4a88a4665c6e324d9aacd091619327892b495230869b30c9699695087a0a751b46511639ab1311b6393a65a8a1cf1b3559a31cd589a8450559334f13a61e39cf18d91b4f830dce65c6e324d8c34e88b3c4cd24a4e98a66a368cb1e26a528c4f86691b413c4a1639d2739470b236739466aa9ce5)
(k 7 20 0x44d2527a89a468e9e2978792d16d1d7380cb9e36728e78c81fc3ce74d848b14c73953a4f51942c913c62a43cc54f9d227c93454e5123a691a49a2b3d44c9d47596274a1475153a466a2b1b39ccb539aac3)))
(br 85
(k 7 16 0x4544326692a96ee94a3a2953a4aa1a54d362952727a9190e8cc251d2a4e51124a95273a6c4c9526594a9d2464ea2b0d4b84da4699434d52753e19a72c750d8984aa32cd474a92124f9ce9b1369d356230f)
(br 132
(k 7 23 0x958798e458ee428e749463d351347847c3ce749d25395324ac8d264a0b9d2244d2643c85266164063a48ce78d91d494953952346d138c82852e8ea270f39c87a26859ca994653606646b1c854f8136669649f80942899268ca3a976581661e49a3a4fa5d3a49daa405d213a4c92685a26976292712e80b9ccb3554ec3)
(br 84
(br 114
(k 5 15 0x2024a58a49c9d2348b44d2a252bdc8d132750b22d368c9aa4cb0ce90cb26ca53558674a7ca1)
(br 83
(k 4 7 0x234cb4d44ec449594680c6c4b8e98db9cd5)
(br 128
(k 6 12 0x2651b3a4cb4d425d4b31334e7444a1226389d24599a8d92f8c8694e8e714a66c3d0b464f11ce91a4a4aa749f4d8815083aa328a94266a5d96c3)
(br 135
(br 136
(k 5 12 0x25a4899a8d9194a9e2e731c639e29919a9f23239c9731d719899a9b12a8d91a4c98e4d9e29d)
(br 80
(k 5 13 0x9a91a6598a6ab0c4bc4ccd46c4bc649b0973c69e8c99a4da7ce9)
(k 7 17 0x8b21c8d3c4294fa61a4674b1c6292a789d230ce94598e971ce78c6c4a8234872959a8f48cc325d8e74a64788c325d8e749971926239d8e19cc74b93131d3214b318c9d29b07492646a5ce75292a18e73a953625de29d26a73b5431d0646a4a3351e39e464888d39d2630c8b31d2e2363623cf14c92f8c866a32834d8989968d98ec339d3a2951574a7c919966688d4b4568d98a8c86298f234b9ab13)))
(k 7 16 0x7d2552523c9911a9d335113151b24a61936256f125d328898a8d99a4451b32e324ec4c4b99a4a8fa62a8466a3674a8c95a468d91a4b94a789d23e9394ad292549b3c4959e31b6188923c932364991b24e82a526c444e94cb1d3e236c327cf14e8c3315426a91b3a546e7)))))
(br 97
(br 83
(k 4 8 0x16e4672a64236471b12ee732cd5)
(br 101
(k 5 11 0xe5a693a404d2216752349f4a9574cd13235368aa3a8c99a97)
(br 106
(k 5 13 0x459ca47a169391a11e8a9cb35809264f93a8ea3297)
(br 116
(k 4 6 0x9b3c4a1264932be4ca3248a471b)
(br 79
(k 4 10 0x11d46c9b3348d8793ac714d3ea14c5)
(br 133
(k 4 9 0x8f13272a02405252552325e1e404e58d93ac7)
(br 78
(k 5 12 0x1f4c518e4598a72a651e4d8c52364648c3c62902489cb1d18a9192272a031b)
(br 77
(k 5 16 0x1323d8be6394d2e32d8092a46963928972148d7292689c3c80a262148b1d21e89c5473c64f1)
(k 7 16 0x95b9c628194a5252569898b4d44d1e78873cf48d20d13509222548d3c423d8e4b91646a849149c3c49489a84c5879cf1d0b1cbd234561e12d22d1e50a469291b0f7384a98e4799b0f4ba3b0124692a2a2548d12a8b23cf12849173c6c4c92612f0f47b9418e98a2666a3cc587a4648863c3d2643ce74a88f80913729274552539d133c63719)))))))))
(k 0 0 0x0))))))))))))))
(br 85
(br 115
(br 128
(k 7 18 0x21c8aa324393644d3abd02e29aec5d889819268293626289c0c9f569d2b90da5ca844c5724c4974549926d5a4e89d4fc445ca8c2e49b5e9425dc3c4d92e4c9d24e8a323c9111cd525c991465eaec9d2b62e2e5058988f5088d26d05274a187a9487a2e53d7e5d9470d09d26cbb27cbf25a4d93a5cc4ca17491588aa440d4e21d7e17648946d52fd721124b9473f435154f8d58794309)
(br 95
(k 6 16 0x2b4994644ccfcd523b1522a78a7c9d2846a97ae92c48990e5cc14489aa3c62a829d30d22a74962a927e8a9422251582c24c5)
(br 88
(k 4 9 0x4fc972f41364f9465396a5db352ef1)
(br 86
(k 7 15 0x9747c4447c54314958a92e4e9d29f08f8aa94a11d2889764e942a30489268b8aa224c9365a93a5c88f4fce94f9430f093d3d0f44c9b98a2a5194274c345d97a4d92e5193e8893a509d24449f26ce92f49d454a1868cd27515444bb2861ef1)
(br 132
(k 6 15 0x4f27eb914e3fad49d04c9473f6a94e668bb8aa1a8893a9f08d5d99a4a88f24515334a78e92e4c9364ea9513284334a12d5764948d5c8cd3a54b05)
(br 92
(k 5 14 0xbb2f4c543d3f26d13284cd2631128c889aae922e5a84497a4992b05519aaa5176888a53360aa7)
(br 83
(k 5 12 0x11f0347495434b52ec9f23a47a2a5d96a4fc944892a4ca2a74a264d93e86b54a119b11)
(br 134
(k 6 13 0x8922c48a651926c939d3172069d1e3152069f11e7491658c914ca324da2e4e91f3a53f0f262a11aa43c974dad44496a5e93a74942a3)
(br 90
(k 5 10 0xa53543bc7d1327c6a94a4d8895193a146899fe2a28d3e5ec0c40d364e94a294bb749ab0f)
(br 135
(k 6 14 0x4749523282a4a4e9364bc0cd50cd829e2629d24daf4aba0a789d254aec4fce9819aa3c51d2a5769f0a7a6ccd829053c4e926c9d5ec4c36a848ea2e4c93a4d94213630aa3053c4bb929aaa5)
(k 7 15 0x13f2ec92a565da6447976a30fe9d4444fd152a5762f54688c7c1c46747a3e4aa324c93a8888f4bc4c62a849f92e245322f5d2264f14d8cd27e4d98abd2ed5225d3a2f48ea3254b14e926e2a334929113a5364b93a6ab153e21ccd519315090546492c74235d3132649d26ccd354929aa4899a499414aa3a4b8c5254a34ca324dc5474a854b03)))))))))))
(br 120
(br 128
(k 6 13 0x4e44c9768aa32869732544c43a264792a4995a86ba4a13d44795abf1d23353e5f8bf5c8e95094a45cbf5697b0f)
(br 95
(k 7 13 0x45c4ca2327324e90dabd27c5c9764ca26508b94563e70c143a57a4e976475273a55a274bb3a53e22b252f62632d430f2622ecad8a93e495138797a74a0a88c349393e74a2e49c9f284e9274e198a0af524e5ea2e8c9c24e87aa3325444bd8993e3a5422f49d2849f87976a915ab1)
(k 7 26 0x11d43517648b5224ad2448f0f294a0b230cf1d4849321aaba544a95a9d19299464a6c5596748c95d919414e18894a494e932ca108d8e8cb8893a509d2ad4fc3ca0889945212551592a22243254449725505435195d96a7a94274a9c25e1ea91113a4b5384a92464b93a6596a509d254a7e1e206cd284b53a54eb1105669760bead3d4e953ae482a1a6696abd)))
(br 95
(br 128
(k 6 12 0x2ff3f10e8f32c0de2e81cdc3fa270f21e8ec343a48f32e2f091152edd250996454a143e26a921e84a1ac912532d132850987b843f9039b9c2f5)
(br 112
(k 3 4 0x137286829631f)
(br 122
(k 7 21 0x283174751927c22a64ab5378b8c590a3a8fa324753e4749f47cc54e943312c4d51574651d495768ac4c6a9d262a3e6585f20ccb40e6240e2a48ce94e93e5091589c342ed5a4751927d2536a2a5096248ca18988aa2e6a9632786a9c0319aa34c5276625096248ca131626a923e8c98a17648a649d394cb1b6463162a4f8aa9ca4fc8d72508e922ccb58c243699705)
(k 7 19 0x4c97a99a2d1f32d0f274a9314a113f45a9d0d1124c57245d054992a2ee3a53931889052553a24d1125489a23378a93e2268a9ab112749f56844a0a6d2b4bb50931868b9324932551143489a2a5cab48ba74a11729f87848c4cb927c9d285522b56239525244cb2ec22d2927d21494934466e8f97687c544562e86c24b17498b03))))
(br 94
(k 6 18 0x11d274a093a8891a9088cd05219c92a56ba4c908ccfd135c94a4e888ae4a52562b011725288b40cbb8e93a8a9930520ab54341fdaa5c91649a3a4292a8ca469096b89a1a6493a52b34b1)
(br 112
(k 4 11 0x5d95a86a123352532d192ecb9284ad4253f0f)
(br 128
(k 7 22 0x25c9904592e4a9328f2854b3f2068ea0b2532c3fa751119a8c9924aa069287f2662226491476127294a50aec47a2a48c9932c8d2ed4a4dd2132e3a89a224e99aad2670d3a4999024490695a4a89a6e9188d90a0a8186f569262067f24e228ca12509d27aae4868cb41511649d2444e92b5035d9ca13a65b34b5996b9196a14250d3944b9327493a50ab53f0f)
(br 102
(k 4 14 0x49d4d84a2690a4a658cb8193a8aa0a50972a7)
(br 88
(k 5 8 0x10f21e84ba4c926c4f94e5696a5d9b4cb12740cb532d4ef5)
(k 7 18 0xc54d9ca8ea22227313544a9328ca2e6aa1a3559262b96063a481c753f0f1765a88b49d0345452a4a8aaec9d2d4a17a9d2a70629366ab9443c149f87aa414a6a9765aa5ca13961e28224e9593265a0a89a46c94849d6a942f53a54f0909f8794218a4fc3ca7749466488aa1a4e9d2a77aab4629aa98a3a65a2a414659aa74b9606848f51ea56a225db554eb9)))))))))
(br 115
(br 97
(br 98
(k 6 13 0x2431f25c9b474b927e5c93f8da322369a9fd764daa45aa3a5c9369d17647c3c999264a932a0a4a2651f2a4bb8d91d23e32185365ca94a112f0d)
(br 88
(k 4 11 0x11e4d9925db34a92f4b92470d29cbf)
(br 90
(k 7 18 0xb92eca1294a9324cd2364e9524ba64bd1d24c917455716497a4d93b0d05d91a892e49347d152fdd22544ac7ca525d324d8a5265158793a25c4cc3cbf4751329515848448ee996691b5089743cbd2fe1b05)
(br 132
(k 6 18 0x9f942b9334bb0e9335252557648a26879252851f8e93a4b98e4c936a54544748f24515444fe8ba264d9155fa9c639765f90f2fce92e64b01)
(br 95
(k 5 8 0xbd0a92867e3a5213c62a2651553a1b0513a5099301)
(br 83
(k 6 13 0x113099494bd5dc6c4b99b1112f1926c0bcfe4b9324da94479328892e4d9429d04891e7f476368899a4dc548ba221e51711588a5e670122a4ea428284caf4972c701415770d)
(br 134
(k 2 3 0x80a0abb)
(k 7 18 0x1252651e1f5634d976a52e5111725492e88a74529764ca843a67e1d48d24c8947cb91125ca3f1127f1b26489c642e6229b335521f48d2f48a97a78d15761fc8f2e49325c954944792a8f9725dc6ccd12a5492e899731926c4c899336369d1725d99a26e4a8ac3d4a1725dccc9fc6d43051d23248789b4cc94b93a54a3a497235195d852936e950844c995e92f99976e908926cbb2e51982c44c92855301))))))))
(br 90
(br 88
(k 5 10 0x1764d94ecd44ca52a4bf24a6aa264950b78952749095fa1a3a57b03)
(br 130
(br 132
(k 6 14 0x379333f25c44ba4bf09d9f92e355371d19a4c9364e8da4ba7c1c52a7499b150bb9f93b0f13b8dab6a144c3a4cd4951725d152350f5d93a89a943e9365299a8aa26a7)
(br 84
(k 5 14 0x5199a4a98a4d912b92f5131728994662a850f112bb0e95c93687a168999aa513f5ca2a5ea26a7)
(k 7 17 0x495172548d25c6a9324ea164ba2a9f13ebf11f1de364992ec517ee913b13176236b926c9d3167ea12164a8774492e4ee364c93a5ea2a74a8c9aa3a629d21aacd2e4e94fc3c929428a88d26d17275d24d50f3c48d5ca26a50c54b97e74c345181feef438d9362e5514ad3a8a9d246d3e4fd42334bd2fce9868cd3a54aa7)))
(br 129
(br 132
(k 6 16 0x25cb912a86a428e9924b95f2766f4da8cbf26285a849ea74e9073389254c5724aa164b9326492547521255364e9429f44c28e3674a26a711d449424ba2a4c931285365393a64a26a5)
(br 84
(k 5 14 0x4ab24bd538cd1f53e899aa7498a879765fc54f1)
(br 133
(k 5 11 0x11d8a9e2cd27ebd284b93a4ad078a428798acd284e94ca7cbf)
(k 7 18 0x8d324d522c314c9235273fa36992e48a8ad7893f5c81bd17153a4b93c4974d93aa31723a53f4d93a3544fe623da6e2a9f44c9f92e4c8b95d8e925d3e6293a89a84449153c4e94da26bd19a1eca14cd0d4fc3c8b9368ea2a2249926e1e5e99a50a26a522a2248e943315c97abf04d97ead2f67e4b93a898bd748c915b353a4bf8a93e4d48dafa4995b3125ce927c9d2fe1a508e93254aa7))))
(k 7 19 0x10f2b4b91254c95a90887c95365c9764b9d28a93a9f13e7495abf21b1309926d136697e5ca848d93e8f93a8a9d25e93649d1b3a4bd4549d85a8c51a265c976a91468a9d227c9d2f61e89a945192e56a2a49a264e9d24d9424f97ea7))))
(br 128
(br 86
(br 93
(k 4 10 0x81b551a5198eb92950d3a4a9)
(br 92
(k 5 11 0x633a49b1264d94e8893a749ab03216a318e6ac3c51a1ea9)
(br 84
(k 5 13 0x1413a6071526a244c926d23254934e4e98a93a50a2313)
(br 83
(k 5 9 0x44ca50be4ba6c8ea2e7491d266671117e9d1699893a74a2b0d10e9f23aa3)
(k 7 18 0x3c49126a40c47a064c9924ba231312d245154357b1d4d91d265034e97ec70c725b2323c933549dc75369f0f14f91e4992e749252f48f24c97274e928a918ea266ac2c6393e27e6678a8447885a269192f310ea8ac74a12553642cf123ac72553e74a94489264b9d29d8c725c938ea1611aa58b93e4e8a2c749d4549f8689f8891d50a8c12330a224b91e489d28aa0650b1d3614a479925092e4ea6e270f)))))
(br 132
(k 6 15 0x9d27a3a4994fa3251a2e4548e98ea5449235f942bb24a638819fca32941bc9f44c749126c9322e48a550b2fd136aae49fa0650e2e274915f8474a56ac5c9326c9d44d035c942a7)
(br 84
(k 6 16 0x22e8193a82a2ac774a231318e275055e93eb92842265caf49d45ca127d8f0f26aa7a2e82a8cbb1468c9364ea5a3a53b8aa0a2e61e2659289a944151343dd2889930b)
(br 92
(k 7 17 0x44cf14cd052949f40d0b232bb9d227ca19fa6640e4249a0a89a164d97ad51768198f111213f9251be161fc3fa262e4e91d4650b4f93188942a3123244933fa3289a1644ca52ee0a5ec3c22f215d8bb40c9345c9b415d2356224149345c9b788989ed46a7)
(k 7 18 0x10b415033c4c945485a0642d0322d324aa324ea0a8ec948b9229d874a3c918e92f8c90b254f626c95464994362aa311d4ac910c78b922a32f4993a45193274a54a14147492278932639430f52aec5d90e5eafc45c993a4955287d474494c9476068aa9489a3a8a9169b1aa78c657a3551d5f8f1474952fd3a264e92ec9d86881a94992fd3e4751326c9f4360a3a443afd42474bb8888c93a78a6d46a7)))))
(br 88
(k 7 19 0xcd465352e4bd15abb27c9b2849d17ae92227491a4d93a4f9192ec9b27c9d326470d15a5c8cd4f9d30b21aa324a4ea26859d2a52165d8bb748e963aa48da26a72fc354ad274c94fa623252e2129b44ca10d550b34ad52852b34d53a616226ad25e1a4fd13294a312e52946c93a54e354e92ecf1548d5284a7325312a57e136e94c57b03)
(br 95
(br 130
(k 6 15 0x1093c444ab6b927446c8da328189d2550b84a44b93167ea12f50d2664f89d93a509e31b45c99464bd9f8993c62a4562286a9c8d91225663c5626a9)
(k 7 16 0xbd2b45da9c8c977312748aa7d110912e4995691d4f8894353a474b95099289c2c8698e4349584931509727897a1d246e233112f46d254762674c545ca7c8e922629e28a93a4f9d30d1124fa7e74a855a434f13a4bd465094fc8493274c54279769f2854e23a5e91e8b932649d2ad15a4ecfd1542443a125ca848698e6aa4ec58588da428893b132e4a13c55303))
(br 93
(br 86
(k 6 11 0x10d2365091b433a4a919a469d229497c74e925eb29d2a78a9424c4f14be222e5524551d27a9727e529224aa64f1172a92861e50c9294e4bc8b889468dcc5153a61b03)
(br 132
(k 7 18 0x4549fa2a469924aa42cd434c722a869d2a717264a424a93f455aa86a7c29c894359aa114e474854548b324912351746ca714e97264c73f8d522cc7494c929ce925d3e50a940f73f5c8954c8518f6adae44692a992b64bc3d3e2051b1032524474c3cc73349745c995289fa949148495454971729fa069f2648bc454e58c8fa54a731e52c6d4305)
(br 84
(k 5 10 0x115242889318a8a54f94278c0c52a221d28da0647d158ca94a19da1f0520aa7)
(br 83
(k 7 14 0xa1a64a14751510d4c9727494a3a50d8da2e8c85f4be2a2951d2e53f032ae2ee2f94678cfe3612a5ea8e2e1bc8d4ca2a868489d24c92b1b4353f0512328d1b26a8a9e3034759a2e60a8c9052e51d4f9d3111199fa1a56c9744491255154362ed5)
(br 130
(k 7 16 0xc52b6b90fe8191a929798f9e31d25c8ec3c1bc8d43d8a4ba645cab68a90a8892e74c64adc344c9d2a107b56d724c88aa228925e2e3361a25cc756d42a32f422c9174a2a468e92449731c8d4a91d40c9125d8a31c47d1525cff3b4c85523491314c72549745e324ed1d464853a4c55c91d8784c8bd42a5)
(k 7 15 0xa1445354651d45c4ca94bd07f4849f47c9946451c450f6697a8ac349891d4b9d2255328a8abdc4973c50d26462a32469aa86a428ec54e94f84bc34e950857c999f94286a7e1e5e88d46478a32e9262669124aa3a5ea366389125533151d28aa7c8ea854b03))))))
(br 86
(br 129
(br 83
(k 5 11 0x12f2644c4959aaf4469365192e54bc44c51d3c65e5cc449d22a454995e93b0d27ce9)
(br 134
(k 5 13 0x7d24a4a5325e92250a228dcc5152750b2ae4ba2a4ea1e74a7c4550b24d119892e8d93e4e9d2a3)
(k 7 21 0x4ca3b3125ce912e9b2744762a2a5e24b9d23349744478a231d254e94d93aa306298ecd28e2a8e9264a86accc935492e8d89289b5498a6ab35324e9d29f08747915444974d93b131e2a111e4ea226383ab149709bcc51b2562a4b9e2c9274e94f9426ac2c2271d789d29fae442ca94466274a2a5c845ccce94fc3c5053e4ca2645c7d26513638c727c9346ca1335130a324d3725789d2a5)))
(k 7 18 0x23b39444992a5152e420c9552a224b9528aa8c6399254a7c9d44ce928493a1625e4aa47254750b4453654972508874551148c8f24c8d42d1d46c8eba49d2a4a14fc3c4792a85a3e42d1f2f4e94ca2a42d1f454e94d8cd42d1f3a48fc751b518859468fb1d153a53e4e90b47c85a3e95216992a28aa6e2650c3423636a7))
(br 132
(k 6 15 0x5763ea32169f08e8f98f1b284a7099a4a429224d9264aa1e85b567e89295110c73f898c6d252452114a39a4cb193a9524a48a165298f1d26ca14f94e88a2703)
(br 92
(k 7 17 0x274a126c2364da16e92260a3a4f11d290a32509e230cc6069f04198e4f9224aa331f46c26c9d37a8503828444e93e93703284d5988d507f9fc1512a3222789d23c53611144c142a4f19fc0d3f0f1068e91d4292a4e93611f2749b82a8ca16398a6aa94474873da268894a225464fc41af606a7)
(br 84
(k 7 16 0x63a1ebd274a144427d0f444a12224dc658e6a97a23f1b4650f11e9742e2628c8d99a4549525e324dced1352c143d91525d1b4658e0c588992cd3553e4e9e24660a20d114e4c93c519276264149d3c4c9509314549f879371198a93a78b1c9f3548d9e3135291b28c50483669d29f284f1414d585c0c8c9d222666a0e06a7)
(k 7 21 0x334255033351e4cc960a7893a20b3931c91334137394198e48c643e9d26687d3a4cd20666a049147c744a9331b3249d1e285a3e6393a64a1a4fd054a9ec49cf6192a54793142d212148f31c912351d4151f3c53620a78a6d326a91986c554622c9fc0d0d13f81a0a74c6c8da06a511d81a1a8d9931923a45a6c40e62a323a8192548d178693222c9944d371527e8aa424c92a4da1ad553812c9992c158abd)))))))))))
(br 120
(br 93
(br 95
(k 7 19 0x46c2645f7aa3a5c96245d2e2e4b18d8812c4912e54221cb58c8b525d3f031d22e44bb855b0f22a81963112068b91ec912a2656a56a22649630d0b52b5192e6064bd152d61a3d5922b622a708aaa50d8f86923e2e47d3e46cb54348f8991b508b55ca2223d113a61f051325c95b01)
(br 88
(k 6 14 0x2da3cb93248dab4a52d4e93d425ca5242ad6387725d17464e9878978899303123444c9254e93d4a1a22ad27d8e1dd1730cb525d1b464e93261e81c345293e5aaa4619d26688d464cd86946819c2bd)
(br 92
(k 6 13 0x3d501334a3284c33a4e14443a4c33861e7aa7c28d1130e2ea704ab1dd266866c5d463a4b587c1446946509529f9d228ca13a54a3a511878a74fd113360b03)
(br 90
(k 4 8 0xe930cc94b9525ec3c0de7d2a5155694aa7)
(br 86
(k 6 14 0x2a48d11a4ba1b13474a12648ec44a533489a2a9f8cd19a5492b033d51b2f452c5491a4a8d9ea4a97a8ac35118ba9c4bd528699a4bc3c969eae9)
(br 84
(k 6 13 0x11f171d245d4e31d3f0508f82a325e986528574bc97c5d4f130f574a848b9864fc448d9172f60a88a8c44c83294c39f8a54fc3c7a97a7092f46ce95393e31e264150150a2227ce14461f03)
(br 129
(k 6 13 0x47d114144ca2286a024a88325c8f8ba9c2549f47d9a8da848fba48b9c288af498a0a3c9175393e1e54274a8c6692a4b9d23a5425ec3c539013a44064a8d9d2879fce13d53231d46a5)
(k 7 19 0x21a2964a414973d4a52631f5191f27e223d51330d1928dd2c712a12246a324aa3acd479d22654a46ce946517508cd474e988c3c519d247986bd25e146488da4b97a8f121929467a92e5bd9b0ff234a491494a3484958da65191ea8297b1512192c4c7a9c23692e8ca26a10cd2f61a8ac44415253d49138497334a13fa962ea7))))))))
(br 90
(br 94
(k 5 12 0xe9324a34549d2a4e1082a1ae94751546d192758670a06bf)
(br 130
(k 7 14 0x47d9645c7f46d0b9591f4fafc619328a9d22fd1d30ce14b99a1368199a5c9d28acfd3e12ecb1373d3a4e12e5430f0e925e1ea511d44d961ea81d357e6693e2fccd27d4251c347089348d15254a140c26a8ce98ba9c264e94ad7e7a8b3a3e25d1587cfd3e3d4b926ce1818898eac33d49b384b95094645d4a13ebf324e128d4ea9)
(br 86
(k 7 16 0xa71278e92a9299a4e972264a75f8bf4f8bf50c0c49ccb27c9944d7f0b17e49497cdc972553e17f1d4e92f55c8d8d89f12f7093689997252753246e168b95255ca6a7cb9252bf265178a9314f4a950c3c1469193ac9538995f8bf858972fe1f0d132e9)
(br 95
(k 7 13 0x32d1720c2644ccc4973a4b17a9728bc0c162c32e5962249540d32264b147497465038b87d2e4899631d4e83a9628fb2d4274c3c2843aa868d9628fb2e3a1967aa3ac32e4e146e2a4751540cb94fa270b2628a93e4b9d213e997aa2625d630d)
(k 7 18 0x12a548a1434a9275325c9d22720ff4d28441a4250a6d13869d222e2a4a94d4849540ce98c8a14c9573a55223b7566b2d2f0f21a1924d12e8c96303274b9519d2a70992e4e908c9931d26515254a93a50365a5e1f0b)))))
(br 95
(br 128
(br 86
(k 5 10 0x7a93a7497250aa32f17a509326399286a2665a1f0b)
(k 7 16 0x89cf5192e4a127c2c9424b93e5ca329511d265124b8a132cb925dea9d13132cc73692e5cc0c2149732deac912e7ab0ce91d222c8f8da068c9924eaf44a93f0d23a4aa0a9b8c726b314c91d74931224972f53a186a92e5194f89930d424d61a30d033d4c764844a7596a713e749173a49930d1931ccb44d425e9923d49721ec3464c732c7a9d29d1ea8c98e9f25f130e982a85530b))
(br 129
(br 133
(k 7 16 0x1b48da1e6598e4c962a12f45ad17274952c51931cc97aaa410d98a65ea8e92a5883a962f523d0d484954b8992c542162f54f89731d3f2c5923249f47cc74a495274a154a2287ab49a9423d49f254a12c51943e7eb9)
(br 83
(k 6 16 0x13a912bac9484932551d27d192c4b913e4992a8892e2a412e459392af527d325c962ad1134466e639965cc144c9625ca8489a62bd12e8da268c9625e8b193a5093f31444b197a0b0d)
(k 7 17 0x7aa5c214954851f4649d2624ba329f2c5eaa91ea21cb13a5968d9328c92f5484bbd53ea12629092a4e92147c9d32c9ea4e439eb13929278e8978891d24e93255118d9274761e2a49746cc7748638693e58ab45891298a22b913a829d217e62bd)))
(br 130
(k 7 16 0x3a474c7c0c34dd3e679fc6c7a92a8dc2c749eb1711b9fa224ba2e65a171310ea4c54548854e9d27aae4488a94e90b65a268d9323a51f254c7878954f972a108f1ed259f92e6592a4ea2646e168ab247ac3406388c54c954af43e92a12e74c5d3a5e91b3a62a4f8c33854265a1aa7)
(br 94
(k 7 14 0x8b4548ac448ec6c9aa648ea2a89c648d9628ca2317274e91528f92d568a94c47b8d92f4850f3258e4c91b8c93a888993244992a47a364c992ad8a92d446270b10f3264e85a428ea3e4aa22748e11f47558c344c9864a9628ca224e9d2a7)
(br 133
(br 134
(k 4 8 0x12f274649f31c9923650a2665a22ad12eb1)
(k 7 19 0x12e5c9961fc8b464e921423d929524f1f2c44aa5d132e5524dd1b2e53e27e974e89749d1f2a51b265135098ef51961224795290a5e749c33f458870e4a950c63b2d2e2a4912548f484b14dc678d84ba4e19d278d99646ccb7091e5892a8fbd5322ee98962639931d8791d2a4c94e91b26e65a368f9931d4553e1171d8891513f2e4e1459972f4462625ce912690a3e4f98e6592e89c7542ad))
(br 83
(k 6 9 0xc94fc97152c7275172e48a98e58972ad132639174a88992f27568991173125cad4e8e1265424f9630d)
(k 7 18 0x2148b23c454fa8f92a97ae64a49e3a4752e8d8e14c88f245212c4972544aa2274c6c998b8c94e92f2e51d2c49789942ad12d4cc8b484b930d528e88fc967e5852e23a90a3f3f8d84599647aa49da2e569633f25d32476321ec975091d2c53af522e8899647c95998978791f10f1b44c9791298a2a4aa3e4ba270f9387ad34e925c4ac5c56a3e4a9d30f15a4a98674a651912e8c9869f50870a5d630d)))))))
(br 88
(br 94
(k 5 13 0x1352642274145a2e619330b24666c34a9384a340c9f88ba364dc8cc386952a7)
(br 84
(k 4 7 0x25d030e989a16c727485a7c53a16cb)
(br 133
(k 7 22 0x9ca5a28655949229391a91a425c92a8f9964ca3228497264cb518a6d0499464c94f9862651930e22c72364e94a5ca2e888cb3851f4663a649d30f0a525c9943d19638c94f8cd8899674c0c48c97464e145ccb40d8f0d)
(br 83
(k 6 15 0x111324e128c97284a53a51927cb94344f91e509468ca2274b2cb89c24b99a81a1a65c4c4b9424c8709327ab34c928d118191930ce106fa7c8e1b17)
(k 7 16 0x2227b091c94fa4ea7c9746c9945cc918e26cc74fa3618f254ca2e74ab418f2525d5a8da3211ec78b9d2a52364ea7a24249a3e8da7c8cc5c9d8ea845c8e12b64a7492724d2e658cb66bd44d51e4a887a3e32509325c9c23846392e6493b0f4f833942c751889972f5748c728597030ada46489264a93270a5d1f247136384a99a61b1c4b9d24ea3664a7e1e31d1128e070d)))))
(br 94
(br 83
(k 7 16 0x24f0d26f052a519454cd444e123a869c28c99a54a2282c0c4fd726692a4c98648c8ac6cc7254cd52a268c89ca028992a64c8c4a9931504b324958da266399aa528e0a29495414cd474c946432a8d11818c34acc944d527092330d1d38513193112229d3a61a25f15254c72648ac34a514a70c0d5b17)
(br 129
(k 5 10 0x26a42e1a8c99a709d33115a70946a51d288aa505)
(k 7 15 0xf68f92a669d245c4441515878b98588f8f905456263a63270992a929447e6e4e60a74a8c4da264a91310f4d91ea97485292a4cc5d4666a2a64c0489a223a5274851147d158e818946c3cbc479229188b4da432d22e47a3e4c4c99cc7511222998584ad212a51589cb423e168ac749943e02ad23e88a167491322691484a347c899139994680a2f1d42c4da1630a655a829870d)))
(br 92
(br 129
(k 4 6 0xe14745194254a946391a2b67e88b34439c2cb)
(br 133
(k 6 19 0x116ad28ca90d311272449224aa264690e95a4e8f9529099a47d4650a0b1730c9092a8fa2a4da2254986454a953d0130d05284a53a61e9f)
(br 83
(k 5 11 0x11d414cd3851118628c74c8d15474e1829ea50a2231d193854b17)
(k 7 21 0x26ca947ccd22651c0447d36455462363a7ac1446a3a80a2ec31c27aa848ba27111368091f2b4e15194261a9420a8d4d95249a3e26ca924c9147d2a8ba3270a025098652c3c3e94654a32569427a94a888989d256cad1119a56c8c912a6959168091a919d3212224893a74a4c7095a88c7c8f922809d29519a74c748e99b1b2231911aa923a82a3315284a513782b0e1e9f))))
(br 86
(br 116
(k 6 14 0x96a0697a46879138ea34a940480a1a990ea4ca7c8aa3a4fc448f92a4d94226ca9404eaa32224f90d27d32a7)
(br 83
(k 7 16 0x4050d4449792744c9b4063a88a1a4bd0d4f89744c9f52c0c4bc8d4592e5bc8d91a424a9015188b49d2125ca58e88e8d5212648ea4a52a4e90c0c958d93a8a8978887927511404e122c9725493c54998684694a4a92f0348d012a499475151164a9ea47a468aa030d4458f17)
(br 82
(k 6 13 0x7092a85c3c25e9b9ea4a523326828b11f1712b47a5f152661622c8f2471d245152644aa464ca5e262169b25d1d2be4ba7c3ea8e0607d4051522c954dc9442cdb1d29292a464aa0266c5c972861ec7)
(br 135
(k 7 17 0x8e8ea8aa022725503226929138e937404cb44d4d2264592a40e3e65a4325475362a5558892525523445012a62ec7091cc4444cb97a3ee19293748ce13363a4748d47d018d93a214cd8593146c9d548afcbc9ec751f254878aa7c4b9224992a8fa2a1c3234c89f4ea36808c919270c948f254914849347d0125e70a6515275368bc34334112452140c9b4ba02474cd63952a1)
(br 99
(br 136
(k 5 9 0x40d0b11e90a3e4aa6447a5e81a3f1721681a3a9f2a515)
(br 129
(k 6 11 0xc9243294751f254a92524ba6454846a3d1d9892e4ac5c94a3a54a8497897436630b1129b90b476624b9429f)
(k 7 16 0x4749923a4c92a47a4680c348ac7c27cea46a024564648a428694221c9c8f6c94068221a93a3e750ea4348723d292851f98a6c66a44954053249cf5549392864fd9a7521c7aa34a12452147c93aa4998bc2c9392f32e168092286a3e50a3a47d9a4050d47ca14c88d23d25434454fa479431f24485a1b21254a933480a1a50a653713)))
(k 0 0 0x0))))))
(br 97
(k 7 17 0xf5324809ea50992cd38492a0a993a5154449f24a48c2751d829fca18da2a8ca2274c5c414977aa024ad0132448e5648a425092e44cc7649c28ca22a78b846c161ea924a40447a3b251ea49e4a4051d8da32a72a62e11f2525c8da7c8da861e23d1b24c7a9fdd2a524e5451b23649d2e50a75193a5158bc344f888a5e0acb)
(k 7 14 0x8d3a474a3270d348ca5c95294525034a8a6c94cb7aa2a3250345d4b0525e8296d819d301196748914acc92960a3a4cb8088d81c4c89a021ea819c26d82a84469c3112027092a4c9ea3d4cb97a230b29a88a16809d244c9f499254162b0f)))))))))
(br 95
(br 94
(br 88
(k 3 5 0x4ca33312a4b5)
(br 112
(k 6 12 0x499cd1d10f4792a86a468524443d13267114588b4798e4888b44d318d91b44d86a922a56a9c42a26495528c9870b)
(br 90
(k 3 6 0x45d1f4650d42d03)
(br 128
(br 100
(k 0 0 0x0)
(br 133
(k 6 13 0x21e444c724662899864dd318da32a93544598e4892a6a89691e8b89a3aad010ab49bcfd724ca330325f0d)
(br 134
(k 3 4 0x13340cc723aad)
(k 7 15 0x8530c3293731e2248a620dae94562e22e368c8994dd170274ca9987a37314658618f1b4851945e26a93543a53f459311ec9ba2ec344c932551d8d8e922e4992a8ec6e22187558c88dcbd178a874c5d1324d1963a9c235239889148453d2129d168d8b88d8d92a4d63a29c933949108c43a3e26ad0e272afa44d1d2551a2228dcc4852228ca3690c4d522e4d54e9112b487538234db31355d303))))
(k 6 13 0x4388343d164793aa91ca8b926a72648ec6454c2c8ca16c54348d91e3553b2348f44cc52268a9ab11568b94e88ea324ea154e649253946d4fd05355d303)))))
(br 112
(br 128
(br 132
(k 0 0 0x0)
(br 86
(k 6 14 0x44d2d2624391747a465c9264aa231b26e4b9969f13748d0b25e3aa104caed232a51b24e630f0c648e2e45d2e8e93e85c34a7)
(k 7 20 0x3250d20b0f03b90e899224989921c8544d2d244937aa3442a2663a541ed2a49a7d1930cb98d996a1226658a12e44a98e509731799a9c4393253a7a369370b24792289c5c992542ca5c47922a129c4392e9b93253a7d1a25f3331c97a2e5dc4c214bb2451a4aa265c9871b196a71869f285eaa923648d253252a2351d2652d7aa1a89a230b)))
(br 86
(k 6 16 0x13f12a8e93297246bb314a146c45ca12c4b5314952664e8d9730b1268d91e8ea2645e46534974748f48a4285a3e4a8972551f4c93e50c3424e972ee264f972a7)
(br 84
(k 6 15 0x4dccb24717096e34b992c7c9525ca7246479728d96a1b52325d324bd232d52948497a3665a4248a649525e2b13096c6c8b2c51e918c92c52a8f93245cc74b9725a861cdcc72e4b525d3f0b11ea1)
(k 7 12 0x11d30d2331c4ca3e4a9770d25c25d554c972b521a5c8b5434b98fa7c86b24464c747491c3482ab28c987138da848ea4a555325c91330d968a8c74352d454b94f91b64c2c638b14c83e92a82962992862e5a972a7))))
(br 90
(br 129
(br 132
(k 6 17 0x19632e8262c9cb126449cc54bc647288ed04c593a3e4a91d58a1a4ca744bc54b927c72a2b13162394e65c93e62a84729761d2589f4b993a9c8e93f0b)
(br 84
(k 5 13 0x20ae92845548194a0a4fa3227d4272bd472c4c7aac43a495464a15c9630f0992c5eb0b)
(k 7 20 0x47495045ab4bb2f92a99274a0881949558e92a9723a9f4344fc644ca84729ea8e92a24d3a1dcad4fa3250ae48a92e8693a2b4d572c4c25dea5ca2a86c144d5192eca14fd05455730f1eab11d25893125d13254bb495213a4a12c4b97a88ea4a9094258bd4b98c919868ad3a53a2062a3d53e3d533455374360aa70434c532cd33125d152c5eb0b)))
(br 122
(br 130
(k 5 10 0x9ba7c4fba45da640f6899de36a126ea71329d22e89c348ec2ccb)
(br 133
(k 6 13 0x812e4c323a5123674ca4992748c96262c5c4b942ad11725c954667e848813e9731524a84c4c9393f0d0ae4ba3e4aa3289a2e5c942a9)
(k 7 16 0x196e52ec951969f9769731446926629864e92e509969917262c648ba9c4c92e8c9971527c8a892aed3254596728992e49347c952aa973955a264ad39543132364a93e32d2e6291732d32508a89631b5391d3a53a4a51932e2a2428a9d31b47c9525c9d284e5569232ed1589c347291b2e4ad94942a9)))
(k 6 13 0x20c9347c972364ccac8da7c8ba9c5ca7515276bb2a2504a13e9728ac3c8790f24d1f4f9324e98a8ac2c27d430d)))
(br 128
(br 129
(br 84
(k 7 25 0x5a445516409068d22a8521cbb31c9523c914849fc64973947a92a40ae4478c92b4bb7a9cb1317264a744955a2aa65cc519899931113732cc72149129c9d23ce5979765ca7c72a2664c3c7aa84555197ac2c569cae9)
(k 7 16 0x12f0e24a91113134cd4c94ea9c395ea4552144d1d1ca8ec451b282a712e979cabb46ab465a364de3229d3e4ca12638872355a5da850d10f0f22ee90cb7a9ca465aa2626a9d246cd52566e7aa355a508a12749888aad31e1eb91ea11b1731c9927c97255113a48dace5c92a4bcdd5a2b4d521ce92e542283312859287a1b0b))
(br 86
(br 133
(k 4 10 0x12d08553e6f1b32d1743448a849ba5a50b250f)
(k 7 21 0x2448f31cbb354954849d24c0a28b2551a63ae4639771d2428a98e72a3a54a5c4593a4857f4b92a49a644b99663932a714f47572439264e92e63932e911732d925c9312548f354b94749923ae93951b1b18e4e9921528d24c9d31c913246a45c973951f131354bd2124ce57aa26236365d9327493ea112d8991d3563618d136393224c993a53a729924fc44236627289aa1c46ae6270f1179aa3b0d))
(br 132
(k 6 19 0x113061b549d4849325d1d44ccb31d1919663bd4e5538a0b9418674d7d1b1b32d1944d43170e9395430f1ca50493464c35393a8a9192849d8798eb922e659ab0b)
(br 84
(br 133
(k 4 6 0x84b95151319296bd511)
(br 135
(k 5 13 0x8f4546191b89a344c5136588747a2253d134ba32e50b910565a5dca9d2629f236a13a4bb)
(k 7 16 0x27e8b31c9523c9d25ca7394bb13a6592a8c976b930c4c54e729725d96121499255199b847e252f29ce508582ae4c38b93a2e58e2149d394c320ab932d3f1b23631d964c4b92ee2e414952e48925cc94ec4c899722e5ca2e4c31edeaa125a2ed131558d92e8ca2737468952371325dca23c9531c973a53a2268d97665919729928d31c7492e9d5392f2ed3f11)))
(br 133
(k 5 12 0x214d510f44daa7aa3625cf544cc74c91b30d0f8c91b25d0f748c725cb932d3e86992a1)
(br 83
(k 7 16 0x4cc9ea6257c42cdd1b1b13346daa4d6ce63c5c97acf192367ab946190a9d22e619264a92e21d6730d059a9678c9cb152bec39519ba3263a7c9a8e51c47f31d0a4b88157d764c8852ec978c99231d3e61a84544e5468b94744598e8ec54998bba455d138b986929268c89564917097b3cccbb31e0a4e9194f9cb1115799a2a638c34d4bb31e5f0d)
(br 134
(k 5 12 0x9a98e748c39793321e8d3a51b475138b84bb0cc74c9ca4f976a1)
(k 7 17 0x11d32d053d48526e8ca7c31d1d275055c92a649ea4c8ab9d29746577619762149932cb79212e51d2650a4dccb45c93256be72a35191ea5c9927499610c853951a9d31c8c91e4c9d2bb8d89f8968b32c98c6c6192e63a6446ccb459864bc64bb89a84429154bd3e72c445c9054e8429ca73172649fcc7123254976a98e31e0b3546422d1a8ca7cbb50898b55d30f))))))))
(br 93
(br 130
(k 6 15 0x39423e8cc6d2290a06f53167287ab14a92e63e9f1498f8b9324952a31d265198d98aa122a92c4c8bc444fa268ba230d43c4699272a3287b546488da1a8c9f4a131cb93962ea7)
(br 122
(k 7 15 0x47c8f9721b51f475212e515a0ab474922b112a6392e8197247d3f092464ba066392546d2110e93a65174749756c4c8191927cc7263038d95a47626a11324ba3a8191747c47c7447a3a63a5d035694248d3e46e270d0d55fc89a3a81c6e4e46d312e62e11393b54e98c8993a54246ce940e2a4f8aaa3289a1250a06749ab2786a9c4d51a9295a5093e7496224690a2e5694e5cc9626a9)
(k 6 14 0x1152b48aa3e45e33134750d3245cb55091728ca22539529f15aa1212c52c472863568b931e828c98a2e53e2b5422e4a12c5522e61ee9)))
(br 129
(br 92
(k 7 15 0x22472cc47a83ea34e55687aba51d2b54e8cc549f9ead526e8f92a44a623a4f5474749ea8ca9e2a9f1d24c53a4f9ab0926263a84555098ac44409aa5095a4fcc7454a1415d30f11547d5a8293e8493a5089f2a5193548ea1315415eb0b10f42cad74a6263996b1)
(br 88
(k 5 19 0x7d32472993312a4cb0749cc41a3e2e9092a63a3a4ca32889524dd3e8994286a1e3d61697)
(br 84
(br 133
(k 5 14 0x6383132cc747e6e828ad2348b325152548f31d2e8c8974653e4e942f5)
(k 7 22 0x4a495324c5a6a33111154589a993314693193834a2e4a6391e4c5151328f3a5224d6424563e4a9174848f0fac73152e25e0a1b5154848a88aa2e369092b37237055384d50546b2d1b4948f2552147cc5456324153a18e97cc49729c4ce6e8f98b19193154fbd48a92e8c93a2b42aaad46d1b1125cc510565b249d72c4c25dea3d62625d3ea12222b49d25e270f))
(br 133
(k 6 17 0x439062652220d1e9288bcc63a648439d28b23d2623d2a3263e11e8dcc51d254c531ce94e9aa49c8d244d54748f254932752e2351d47cc94fa1af52628692e24e84a449f43dd2a1)
(br 83
(k 7 19 0x13a46a6e89bd420deb2115a932549fa9a46a42a09cb1d22e74c244c5ea848b6638ad498894a8e58ec6c2352510e94a4aad2752125426f1746c93989d290a264acd5ea991224ac642344ba74c94949546c89992934751972c444ba330d1ea4c94356c540ad3693331435157aa129f1326393f4ea1b0512e748898d937434976493224e86a3ae53d6323d5094fa26a1)
(br 80
(k 6 16 0x1312650d25c9f909474934491d1fc8f4b9094c4954151b24cd58c98a7ab9484a1a6a93f3952742522e91ea7493225d0d8ca7c4b9094151b355cb1309f415967498b0f0977a9ca44e1a8789764996ad)
(br 100
(k 6 13 0x8b31c94a2a456869727c4ca4f1b23689b5498a6a93a266ac9426f1721d164f9aa4ba4d1f22a4f9aa954750d)
(k 7 19 0x24e469ca6398a21c9d31c8d394959b955908e58fbd449a3f1d0912148722d1d47d25254e523a4892a728e292b2cc77ac5414d98a2a4a98e8f9cb377aa3b1b0369273125c469aa49cbd1d395ea9f1269790a4e90e6a92a4c98e8ec444ca2a6592e4e9aa263113d4d51ea1343b55d1b43cddcb1312e8ac3498a3e4aa267493f0f))))))))
(br 122
(br 130
(k 7 16 0x12327491a168f93e45d0b7489f2452124d1d254c78d8d527d32475094dc90b551b316322433747c912e53a46e26a11239ba2e4fd234863e3124799692b252a4b92d859214c93732d1722f1f2549742cb98c838a4247e464ba7d172e4a14e923265195550b27626a924689c349ba2e5be368c91d264c35081171b4866f555484bc74b94e891cdd094fa1aa7)
(br 92
(k 6 15 0xd511a3f9ca8d91b8c98e54cfc8ea3261c548e8ea91b2c23692ba4d524e4e8f8d54a87b638936586d4ea2a47d3f0924631d425693a8b93e504752829f8a85699661ca5530b)
(br 84
(k 7 20 0x4a4a8cfd2323656a44469072122b1f22a9194e9525c90a4a47a3e4a9624ba644b98b171259fa4648a426292f190e5254c546e6a9d2844b66e939d2929626591e63896cc62e48d1730e3e264b132c8d23cc745d2a32c4c9d32730d2e20c43a2c91234c745ccb10e8f2546598697196e98a89147d178c937132589931b31d3e31d1725e2615b354e863c6ce9275430b)
(br 133
(br 80
(k 6 14 0x11b25a4a9fc84a4e9743513264c71434b98e4691e9186d649628fa1a74ab491a3e74a1a4a96261a129d12e4b66e4a96264a1a9f)
(k 7 16 0x5f18e8b24e4ea2663a5cc31964a93b1b1552752265a646399661a270d26e96a128f92e64a7ca7a5a6491e6a91b489262448f1226d48d0d3a4d58f927234cb24d0d4a932133274b893cc4939d2974362e10e8f27e99434e90a4933414351a9110e9321a64a5463a46a19d2869224792a8e992978a86aa2c978992746d3aad))
(br 83
(k 7 17 0x48cd546d15264c327e6192e8ea328d8c73953a8a9f465897a0a46909264f52a12e7d898339268bc9d2131d1325636244954e8c98c9868a93f092368e91b44daa6391744c8998d6246d2125d3249c22c9730d63178c92324d1d44c8b98eb7a4e89c6c91a54e52655a4e89931cad8a93f0d23a1ee260f67f4849531d0944e364251346e324c9626193ea1)
(k 7 15 0x12a659ec489d290a5c8fa7c117a4a34d532d224fa649398e4893a72a3a61a3e276364c93f0d1351ee7e4ba3663c4c589228f93261a3631d2a25c9d31e1a27e8b25ce546d0931e26a11238ba3e4a9178e927244cb24d1d4ba2a25d321624c93f2318a974e9424549d2c427491254939fa2a8b22a4aa3a38a5c459264aa3e8ac6c4fd15274cb4592e9918e4ba8626ad))))))
(br 98
(k 4 10 0x47d2b25d0b4548f2750f31d19)
(k 7 18 0x8d4fd1b2748b93a6389ea1c8b84a5618e8723d2249a1a2163a424c32452e4c88f98ea2c6d3e46cc748c9124d0d27e6a98686a5e32a10c722a509264c93a8d4666e868c325d194349993a8da2a5cc762ea711294a4a88a1a919aa499964b93263c3c46e3e95a2a8c92e455720ff1f25c8b92f4f46445e468a92387ae51a4eaa422e499728b5090f46d19575526a8b94ea1b0b)))))))))
(br 94
(br 83
(br 139
(k 7 22 0xa5464c724d392550d2baa1c74a915299444a31760934567e61ae51d2660a8c9234e992484e54649192688ae464a76262e546324e55691952846ccd1528e1b010e95c8c92e472a4a649325da3a4a9733f8987f528a556c0c2154ab522a4785d9933f31e0a918c746c5199351908479728d49a3a818c9444a38c84323cb9548a34e921444a989a1a52986cd2c48c88d9991123d234762a4ce1a52986e1)
(k 6 15 0x2462a4bb8dcfc64a225695225e7d26c9d2e4e929488ab6270124e4994a8da268e91d88a3282c0c26e029398682c3423c6f8da0652a1acd2328994a61b84b1))
(br 88
(k 1 1 0x14d)
(br 112
(k 6 14 0x9592a9aa2e43a168da3d1122243d131f51ea926a8e9369d2169288f24e2240e328e852a3e365da8c5dc3408f45d525da330f3250388a1a51a2683)
(br 102
(k 6 13 0x1112e51d030aa6230f10f54a3a37c6c81a3b1903eaa5931711f131264db0d0d232bb0a392a365da3289a948d94654a0a86a270b)
(br 129
(k 6 15 0x45c9d44ca92e4c51525c98b111464dc9492952bb147194345d98a88a1aad24e46a334d146569365da328ea26868a94e93744d0d41c0505)
(k 7 16 0x994651d45c4693aa92ed0d1525da3251cfc4e8de45c49c3d0527447c4c2648f246628ca26464993262e83548c95d9232e51345cbb2544bd114ad17486268e92ac95691d46d462268ea42c946ca34149d30e1a4bd17475132ec954143f9124a95b1b28d195288f4650d0e73144d111255295a88c3e1701))))))
(br 93
(br 116
(k 7 16 0x28572629468ac144fd1182c6c40a0b031ea81c4c82a1281a368c9470d2468493e888b527cc74458a23cd5484c74bc63c151181c3c8193e618e57a903236519730550a22a720a2264ac14f5419aa5a88dc154e529caa913e5c98e519ca44d1b2a48d9532d2e5eab118e12f0f29ce581ab4408e58d89997a0622281a5c4faa61f01)
(br 128
(br 86
(k 5 8 0x1a521255132844c9467a94ac711a54a9c5c94a4b9c2669ab03)
(br 129
(k 5 12 0xdea344d112650d146afc5c295092e62f1935470a329092e4c94a50c3c45dea88aa4e5)
(br 84
(k 5 9 0x2db1b4bc5088d11f0553a271712582a330f21e8994ec31466198e87c44e5)
(br 114
(k 5 11 0x46d2f30c4ca4684a364ba1a899ea46cc728ca52be4b986529eb1953a2317)
(br 134
(k 5 12 0x1be468ac5c212c941551384cd25e1e53a7c12b232628f265138da848ba12a3)
(br 82
(k 6 18 0xa1454fe8ca26535325189928e5f1b0c918c8b91a2a326124899a8e92e509c289891c6ccd6394697c5c8a99a4b8439864bb553f0f)
(br 135
(k 5 11 0x11a639c2b913548d2143b249525c4b9228898e70a648d99a639c3092131908cb1e36a1)
(br 139
(br 99
(k 5 9 0x2149908f26636a109529cb9669ea8d932a324709)
(k 7 19 0x16f21241a568dd04951924ac141ea8d32440a55aa37c8c1fe0a9108ab5505326472147484a6a8ec4c4a90645a3a8288f22d1d66a429738420d1b255252129292a8da2b4141437c8c5ee4637a2a9790e92c849ac4daa990974951348d1d6ac640df5f48c91484b9474958da8497a4a8e9428d8c9264a12551b828978ca8c4193d2151591946324911fd2e23e328993311))
(k 5 12 0x2464a92290a2a479328c9725cd471b2325ca272f)))))))))
(br 122
(br 88
(k 4 8 0x3788f17ca52e4e19295ac7)
(br 130
(k 6 12 0xc5284db1b9f8978b8a35ca262e57311a4b992a352b1c1468cdcc6f8d91b32486992992d44192e63a8ca52428e9468196aa12e4e18ba9c254b94cd1744cc5284c3638479425cc5d4ea9)
(k 7 18 0x17330e3627ca149612142a325c3851262a624ba2b19819738984b925849caa352b1c9488ec6ce1898a393892a375f434226929fd324892b2312738a464aa428ea4b1924b1524ab528440cabc8cb53f98ea53862ea72aa628c745e326a88db1e26a914e63942354b5898a3504d581ae49194a5c90d2e58ead)))
(k 4 8 0x10e52a365a9725495aa7))))
(br 92
(br 128
(br 86
(k 4 8 0x26d4a18f313349d20674996d53853f0f)
(br 132
(k 6 15 0x23aa143cf521ee9454a30d51aa8d4651b244932549b31ca52761e9f04ea267a9427f31d198ba9d03)
(br 129
(k 4 7 0x9f9971922a32ca14fc3ce9394d5)
(br 133
(k 5 12 0xa311b3946f87c944594628e0b1744ca9444c314261905394c387a7cd5)
(br 83
(k 7 23 0x54986a110b13017e9f3f44c896aa566195210a41a5689a34378fecd30c74aa52531c8d99a63a8a9110a3ca6a5498f211129326f1d828c78c93a1b50530d42708a13854611a44a4a8aa2c9d31ce1528d524c9d2a4e528cc3385eb17)
(k 7 20 0x11d414a538472c543c99a728a54de32549d23349328ca950c6c3a4e550a0a8a87f529531322e899525091744dcac322e3fa331113626d135486d50850b2d152a54a61c3c1e546749963a4cd474c32a4f550866a34a9152911354ad05335aa659cb2111a544e52a52290a4c952a2549cb1b31d19222619528ca6c3a49130d59829ca4992a9d19663a32a519648dd28ca842668d9124d98692c151965b861e9f))))))
(br 112
(k 5 15 0x23685a7e8ba3e8e95245e0628d1f3d90547d1345cb140ca58c8a3509152c586c714281a9cad)
(br 102
(k 5 10 0x1172a50940d1a42d0332c9326e0a50b1c5888327d0928cb550a9cad)
(br 88
(k 5 11 0x29474a56c318ecb26c53b5463937130a128d8f0b24652b94ad1194fdea729aa88a123a55b03)
(br 86
(k 3 4 0x44cb518e5a94f03)
(br 129
(k 6 14 0xa332d6923525414a11471720a65c2446c548da12989427aba465a128a90574a2208739662e987a7c9894aa723ad5)
(br 122
(k 7 15 0x9492a48a4a8e9368493f8f996234a930d4a20b1f1531b23f17394c38c909294a350b1c464c3474a544d09456364146aa424998672a3251a862e5aa9c26f052851f26c92a324dc74a914665c5c849429d3951345472b0d8f0b)
(k 7 15 0x8d31447c93469418e9529b0f6a311a5492672a3a9d2842db15284e59f8e52e2729f52530d1b28d1d274a18f85293a5ab1452916889224a96a49a6ce514a6296a889364eaa51587a7c9291d2849d3966e48ca5274a34462ea714a509ca4d93a5496a6594661a2b0b))))))))
(br 90
(k 7 18 0x6aa1691a324a9370944ca3454a709f87b14c308da32829cb0d25ca920a51a624be1a74a124ea2acb2854ef511d21a509aa414d54e91935517435cacb878378e53d65ecb538729aa4fc3c4c4b13a5ea50a9d530304ba470d274e95389f45c32d377aa9e06ad105214cb0dead2854ecd14ee1)
(br 128
(br 129
(br 132
(k 0 0 0x0)
(br 86
(k 7 21 0x45d214751513e54a3b1b265132850b4359265b1c0839299a48a424ecc441a3c9745d15639aa31cc92351123c93334e13553e3549f2a5430f08ea2e4392a4ca268db251532d8e11e4992a509aa9f3861e51a94e50cd24c8321ca32a5151532531c992551b2751144c2fa962e3d49525d1546ca3079669ea92a421bd2548499276364a94a63a27179ba1aa7142e9)
(k 5 11 0x13ea34449942c9d44c4fc648ac3c5199687a84e9)))
(br 86
(br 116
(k 3 6 0x2268ea6ca32a4a7)
(br 83
(k 6 24 0x13252a1b1b32c22e6247906439aa9586f66a3a9293a909434a92e8898e4c9218993332c8d3354a869c246ca1cfc6f91c5ce5)
(br 82
(k 6 13 0x24a9199645ca124b2d22ee5266161f4e54d8973251b89b1c34a267099a061395368593248cc49799b1346d8e4951524c8d25d2346ca1254e53553f0f)
(br 135
(k 7 18 0x33430a5e8a84552d4d9128592e4aa36c932d9ac726247a564aa36659251527d23d1b1532145495669152349bc2c230516491a659f46491a8f24d21255369f1c210ec92349e91a70a648f2449d484934dc34d511ae50979ca8da658e6ac4c709aa638e53553ea1)
(k 6 19 0x92a5a43a568a91e4cd0b27c4f90e959171b7aa4690a3a4d9324dd211924ca17174b844a46909525192e4db24995091d099509472f869ca22ea942c9b4749925ce58888d92ec926465a6ce544626c7)))))
(br 97
(br 84
(k 7 23 0x27c66cbcf513a7a99a44d4f171928da324c866c14814b53125a409128324d2b0fa8d32464c54992452145d192ee8b9264cd2b22c9131ce524cf64ca33114b8459268ca5c65a3663a653e25d430f03369a34a3297878c73d53274a9426a4da5e1e46d13394f54c9d30b)
(k 7 19 0x1133d4cd23672cbd090974be664dd3148c9124ccb4763672a32708d5415232452124d1d32c973962a4bc25e0a709aa8f12f13394cb8692f508c71451938448e367f3961248ca1445d31725e5091e848a112e8f1393f92f99a1272a3231c9724ce53d62a65a9e2e2368592a4e94272a3c4d8d28c9326489b4662a284cd2758d1426591a479ca4ecd466895a6c249124c21c55196a98e9711e24d969f879d2a5))
(br 135
(k 6 14 0x2449745413e814864a09f92a368f6492ecd1328299a4ba951911b42d1e419964ba331724a8da469093e4d83eb2492a55234849f46c9b66a74e92368c99a65c4c19a74a5e0aa1)
(k 7 14 0x47b249726465a2aa546429d9a82a32a30308b73f4451e25e8f48517539324bc8544523486324bc8f48488c649927d471b3a409747a74a58299a7a99713226649052263625e8f8c9364f9d2a11ea669324fa264b91750a230b)))))
(br 112
(k 7 20 0x4cd1b28c255038d9969092f0542c8292f170a58292f130a69d30d5232d1b30c8325d624e45892a8e93a818c3479471b508972861ac712154882b2ca18989748cc912161962a92469d24715284a58ba9cc502665e9291e4b94ac92754ead)
(br 102
(br 86
(k 6 16 0x49e6250a3ec711e4290e459224e92a96a3e6289748d4f170929532f26286c9c53c5d1f254a12c5926ac0c1d4b16398b1309fa3e54a8c9f28493a5c9b0ea58c4c9d3158f0b18ecb)
(k 7 17 0x9f90b1b264cb24a65a6cd511b21c932850544cc743519455931723e49a424fa325091e6593a28d3712f1747c9b40e0a0b6929964b93a5093681a3e26196a731d86a90f64b90932d3a3251b32e264acc923ca35090d284cb44c4659261a464b93225d4265c5c9b538c74f92325cc75489926d132849d35606b10cb25d2530c50ac58f0b0832851b4649b1430b4558ec5))
(br 88
(br 129
(k 6 15 0x4aa328ea347b25ccb27464a3232c8d25e2e4da9c25c9d32ca54258e9f17313e65cdc7b25c9d4358f0b14e4691f1f5138c9324d93aa93546a94e7a89f4351344486c3ca163ba453a1ee5)
(k 7 18 0x9d28ca53962e4fa364c474926972849d8688f46d25244954251f2744d49d49c914765a8ca1a49a5e2620c9f65b1c509ca4ba1a1428e997278d89726463a468ca42509d272a264c947091d28e946326364c89748d1d264e9569cb0d8ba9c11e4aa3248b24a1424c32749710b1b12f1312e89c344e9929f32d8f0b22e25d8e4d852a4a4b93a61b1e16a9))
(br 86
(br 129
(k 7 15 0x12142d1b275eac71524f9aa4550d2849f72c3c434a125c99a6d1f27ca8a162a62e93c9447d0b4c4a1a0c7422a55151428690b4fc6d1363b244565e53e4e94a264a92e4c51511a4ca2ab392a4ba27378ba1aa7)
(k 7 22 0x8da4e45a2a48a428eaaa629d222b1b2452147e5a4d9374a52f4ac8f2a497c951f22e86c9c9527c4594638a8443a1a9ca5c4949128d0d12e8698a7d96a6e1625c50a3c914851f0c248a3e9522b1b13f4b9d29b8993a285ca315391168f90a959319688bcc6369391a4a93ec923e8ba8422ec94582fa2d2745491255179b92f135288b93a54c4d0b27d96c711d354fa4da2a0518bcc49b5561a4349d3a646a7))
(br 129
(k 6 14 0x1133950527e1e28c9b23f190863d92f050a547e0a8aa1664a7c4ba85132746493665a0a4ba264ea9c899324e92726d138c9055090545d1587ba58ea9)
(br 122
(k 7 17 0x4251e4ec6d8e3a49b43414b371d33982a1a84c6c4b98e8d91b95a3a749ca326323249731ce9869234e92f3a62a11e9750c5d4e62b0c24a4ac7d17324464c187f3f8f9eccb25c6498a4b986a514261a749b12b9b92e4e905928a1295870b24a489122452a6299632cc94b92530e164fc83325361d3054e84bc151b42d43136387f14295c15150749924793a6d9fa2e4d88f32d1b454c989b1d4ea9)
(k 6 15 0x1428da3247d2a4e98a659364b51b1871589946c711b489395489724c9532d322a52324d1132cd58c9422468d24c4a80f4e4cb89aa4e563946a742c25c934551b63a2e4fa22859ca6ac3d0d))))))))))))))))))))))))))

end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [113] [131, 119, 125] (by decide) OMA.W315FirstRed.r_bits OMA.W315FirstRed.b_bits
      OMA.W315FirstRed.closed_root r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
