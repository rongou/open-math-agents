import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2`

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

def rootR116 : Nat := 0x2000000000000000000000000101000000000000000000000000000
def rootB116 : Nat := 0xfe080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 121
(br 99
(br 106
(br 89
(k 9 14 0x48449cde8121e55ab443e6240b147da4e1068f43e32b125a0df038c837c9e0a1631727f1b162508378971be8e814ec9df6274a12c44ea0440c9c50502c58797c78a1e7d9270df3f141a7c3cad844d6e7e1fc9aaee9efb968f143c7893b8a93b2bb4f2b73f968a14066afb56855cb42b4de29e6f81c649f86f93c14548a8a3650d3e4e0a996c4c76c6e7efb127508c620c6d548814c58b0f7a84192e6d232ed087c9e5a43dda9907da1e992265ac510144ab6128722e4ee0e2547a939a5996232ed9daa41868e499e61e2044181c64e8137a744acde9914137aa60a12aa920e8ea644cab5e214787a1c12792a7489a4f2d2a89d7a8538de9d077539763a8150abc8293512f27968974d63a2268c927ac9197acb493a331d509155341bc358fe5d82a0e27f471fdf72d12e0839695b9fa366f2bd431d11b7dbb552c324e55a1e405357d845e5a92c9d357890742483bc48b843c264efb3f8929db0f3edde3bc953c449cfe4566a77bec789353bdf6872ad5a24f0924e77c3c808e21bc92a027f3bd02fb202908e2ab4e92d454439263bc9497a067dcd42bc8d9f66f4090e1bd27271278990745903928569eaa7aae2e081a7a0e89cb440c9d157d9fc809162264a49453c7f40c55f6ef5088b892c0d073788d9bd86a109b9fe06ab10e40825c5c438de3d9572528290bb68e15f47542a0c94a0bb5270f236879358b887cb423e2e8d9311134187c94968871bd4315a388bcb5153fbed52cd)
(br 131
(k 9 15 0x57b4c2346f57857aa53e83091549623c4d357a4c34d625688334d5e29ca10af77a0e764b1e229d1a4b87d509330ad469de1ccff54cac39a264852d7fd2c478ef539094fced0623446aa45092146a9d861ea84ab48ea12b1121849217aa9c54b0da66b0f51a7090614192e8f5888f25a8e9da9111ecd30d5243cd30ee2f9a6c557837bc50f34d230879bdea43c7f57d0487a46485ff330d3ac9fe91c248c9511534187bb55a4cca8d2c9088d25e132314b90c3c46ced4e7b077a329525a3c8de454f146b14968ef8e8913d51a083a19df2d66a855e0f53fd2a9711912d2a831fe3e9ea4543ed263aa15892d4552125296a2a90bc444de2c512d45466c854287bbc3e890dbdfe57c64514e6244959ce127ab4c9892d48a1243d2d0c3217aa2a8d568b1133454f11a74922aef589195ea0c879e290a2a4e90f293154863aa10ef7fa5c8c9ee879e2849093fcf59090944e2a8d53a2c618974647f34c4b5eaa11274554d849ea8f589371193989169a549d92d425197fa0d5a0419fc6b96a448ab3435b0d5224f091871545d4efb0c39684acb5497d919101938c38ca543d932ad3c87aa127f9fc212b14a9094b4fb20263568a4c254f271fe61c652ebb)
(br 138
(k 9 14 0x9395b4d32af032cb43ec25f620632464fb77ac43ede24191a6990f3ed2243d5e43c5656196bed9aa91274c838a1266a65560cd234e234cf13ea655e15e699c48ca0c499223b51e651e227c93699f56221f2d16196b342350647abd52cb0368fad32369e3c48d4491b1177db0c78a3246abd520af1f5a74f46562a71277d8f10fa44bed46106912354e21d560f113e43becda91548f121e29e65a567d78a4443e9e244a4bc62684a355ec50ab1f6a92345591a9127e77aba7d898659df5922693974b69228d0cb9390543d19899f55e29c468fb1324e9fbed8615261d0d130a90ba37abd964d62677d3c57cae3a1de55c8c579570f11e438fe0ff4f4fd56fb66a8457a7e3c457b4d1e11a69a330912157c3d4e21eaf21ecd7795d11b091172121e878988b27f0924e911522866a77b348b901a7a1e2849da6b13404314da54a0e7e4b51b2529ac4c96a6acd77a1df6ad)
(br 145
(k 9 13 0x142b12b4658ef284f123516a715a53aec938c59f9dea30fb5188313ecb588fb44c9da26835681bc9f9fbec4fb2d761461bcf72709a971274baed4e3ec4490f56a3243c972ae867d8d3176aba7a9ce7090ae213674185dc65051622033556c25f62a447516ad778970a1a19de8b2ec5163284bed4e0c5899dea30555f677a5d2ab10fb51976ad0f62257628cfb22d062ec77a2d2e32c8b46a9cd21f677a8c4a942518fb32d3eb1106405f646445c85de22e26ad08b1ee9a20c534c28d2847d916f1318a2a2e26a714e659497daecfaff0fb828cb8ea2620c77b4c4fb2d6232c779971d0fe9a9df1355827d8afb11258952cb5d8a32ecab1daa794c4ea3a76909469dc55a254e2272926b01079a2a5a25cbb12e45976770fe7fa0ca79ac2480937418f1538ab898a4c05df1d56a44558ab2a50626a46aaca97d851aa5de24a7da0c17e2626a5f7daad422243f91aab14244d0f5592ea9658ab1fe87a6684a0c3f9529abec48516485013dbbd5acd)
(br 75
(k 8 13 0xf50d395856b4e4e3d469cae0a15aef7fc7433461cd43f9a71d808a77f82b603271862b59a7fcb40fead0feb11373fed647a7ea996bd5f71712722f03047cb62efb7a895c0c93bed8620c95a4efb24ea724e284ad95bbdff1925a0ada1bbe3a4644b632fb7f937152cb3ec56bbd9a262909c44855a58c6456a3432e5a1f6874eaa5eb0f08c9a6b11a6ad9588b11a6992758cad1e57487c645256227cbb25aa6ac52a4d4a3a66954055b277d85754d1ff3593bec464bb97847c662e4661f5b53866a2e87aad9709)
(br 68
(k 9 14 0x4248cbfc8091d237197f8ab184bb336124b4ff156f789cd43ec7d142ff8c8539570f8ebbca0a3a43d1b5464a46418612ab3ec66bc66a3c4cd0a8bd5f650626a996c5c3c5fe1373793761c0c6194e29d4229de24ad064ad277dbfe3219a55b2c2058666c04669ea2b4a793bec6594e49d3915b2d7dbfe2e1767a8bb66c942a43ea85eb191166595677c761e1970f34c818a732e2eab15193bee134d0f7425562b5a678893ab484af4cd7d855c24979df1324a539570f49901425132328da261f72733613350878794e55bbc22d5a54839beccb5387321cfb44d57173782b5a655c25da2a4a72128314f0f08c91aa75e91920c8d568f52832d54bec4b51d54845c5d5af17fcc45590f4ad064250f47855c042ae3b0f7788b152a31e2bb24a96a3a314ef379254045dc266aab89866c042a65a92c3c3fe6a56e5a30ccd928a8aa5eb172827a9474d4a38a9add064a80c4c28e4e668929332715b3525ac55dc25f73f)
(k 9 13 0x56c250323b2b206ef23a14e8d14e833ec3c55b2b8cbfc7fa1219703788cb15f2b8285495ecb698ad29c5395b097dc9c549de28f2553c928cb90d0cee15e9d2a44ed5e84a3c9510990a9e3212554962cb29dea242a7252fb16290bbd5b0f0bb20d3e21e8334d5e20d5210941ac48798643d064ada6af09f7daed2a3ec8790f69abc878871be2643da644cd37daa4438a97daed1e116831134591d41bc44cc96a527f459135dbec579018e9ead3568848a9788a91521533357b160b2b21eef1ea3fccd3d52a56892b3492bd61e15acd0ff2784becf73f14e3fd0629c4244b9d839ab4a7458f52c59683878bb0cb87843bde26a915122dfe2ec8b87a9c878f78988322c877fab5e230cad1de5391d658ad29deb0f11a4c846d2776a9c49ddacb5886f56c25a630cbb1a63fe3265ac4659133348bbd51ea91a60de8f21d764d4ff45869d6d014fab4779fe8790f45d355687fd35358c893a7c8d7aa9df63bc69a563ee3701066bee7e28e29cad9abecd393c2453906475e229d1b15a53c65f6ff08f3d4ad0de7fd75f60ee7aac448877668fb1bdeaa9658730a93791aff15246bd54e244cd77c3cf60ad9b8a329cab2268eab5e22449d2b5a70114e418a329c41ab5e2ff1765393f586262542352aab1fe24ef576ac4a78b8c314eff274769feb18cbec5d94e335561a6b119662aac489eaa7258bb18a3d52aab122275eaa711653a26ad378bb2c4ad08ca2c7b3d51aa77fc3cbf31)))))))
(br 94
(br 130
(k 8 12 0x27c57838a7d868f0834fb5c2e64e54841abd8a30c88ae4e230c29ae493c25f649c93cadae7b1278987dc9c97a4f13b08fb4dd1335e323fd130fb091868f11a93a32d713a8491627552b9080c7572b795a5c419f620cfb7f87d8992b09f7fbec28cfb136284bc9f9b825e8b373ec242ae9e0e3358cbfd4e1072b14645c4c17d464b93efb0c5a489f2366aa75c87b27c53d193da9c53aadaf2321227d861bc83107133ed5e29f270c389cd41c4955788561c654e0fe57c4d3713f1912d4d6129526a93a32a76bb0430cd743c1f4c3359165dc4e5a1ac89aee4e1174f30c408de1acbb5bd063a25b131ae22d73230b95bc769222d4b16e972a462bc4619db274ce5707)
(br 146
(k 7 10 0x48d0310258c242dc9f1ed1e2bdde0b942a2c3eaec579727b538b92bc578a789a2c539de7b41c3c0834fb5e4607757b14ef186a70e277b5cf643c95bbc84a264454177abc44ce21c47f53b0d12ab1725393e3bd2b464be29caf2c4c327cda2e48f1de878cd4267e919dc425df2b0b184c64f61dea70c54f9f42acae4f93f49cef3dabc3db345793e425170f3275386f54b0d12fb)
(br 154
(k 9 14 0xa744c14e8b7fc7420d3e5187b22d4f09044b5e023bc93b5c3bce66bab43055b2b84861cdc84cae22186952a46bab62644d1d40c6b88b5cc04959770991a5c618c32bc3c8799bc244748d91bfe560c12266ec323a554d250d1aff538ff2829bc25de4752d1095067e60abccd18223512c38988ba124c6236b20246e235521240511388835489bc442b4c30946cfc3091a4ba629188b25c45a128d9fc4daeab1064789553931305de20cef106a712e4f88b5588b3bd4622c9728c21497559168d539a5fe2128d1fe84d3453b055e2bc7fa0c106c157c4c4492e8f085449094b9822ac972fa9d86424c322c91a9c22d4e4f9528308dbfeaa89aac60a1245a5daf190af4a9722bca68e2ff1194fcdd0630c88ae4af045c5d7261cdd1e444772623fe474f18611a5d94f45c8dff1953bc4988af9f9310b990cfeca3bcb93342267eaf23228c5692abb0857fa9e4629caf4493f212ef232ff4bd94d21119fabc479de334af9fc24f64c4692b69fabc88ae4222774a912cd0539464e54456dde732e52e2259b09469454c4484f146e326912a6292739c24af2368888d84ae53e4853f11e539b47b24e4f884ae4a77f9114267e971761ad5b2ed3e579524dd1746d270e70953a2586fb)
(br 142
(k 8 14 0x49d0715e4eadf0f12e4191e448ef878ef7fccc6ba0e2e4ada18ff11f0f41d6e44e328b1de20f0f5788b48dae991724651e2ad12c321e1068d2deb7458ef43c6b9deff999071e2ff61907256ff09318278bfd1b431016baa487a66849e2b710f99a12efb29d489853aa543919131ef2b78853d0e1e48cad8932ae9f0f77829d1a77c8c29d1a77c3c89bc483a1e4e5ff19b287f2ec90a9c3bdff331fe77aad191fe227113fe7ef11192354e66849bbd730faaa14779111433be12ad3a92b44c939525bc1c2b707a0a12ef328b729c84bbd5614eff14e4bc4de24dd131ff2b07d58a22ef8cd144f8ef5194e44453a047fa0e3241c1e54e4c62683a2c5693153aec4fa4622d128387842506539332f93144bfc44cef44abd56c5)
(k 9 16 0x44d073ec30e26266f1838a97dc443ecf14262644d09958a0c4c25d52d790909778fb3348ca22c31f6778d257ab4838549deab8084ba2cc388b5eaa1525519477c645d92f091f677c445052e3bdf61de971de738488397d1326689a562a53f485f683222ef7f82647f83bc55eada2884a232b09788b5c0fa6b22dfe6b888a8d9a61c1c35cc39085dc8e124261e0fb91cfc4b92146d0626256ff1564bb5c83abc468f64fb344fd564bb0e23431f64b8fba69e21e2878cd41a64c38885544603272121f6af426764268e3ec15df6c141dfe22f073ec12f5b2ee0ec3177090c125d0712e60becf2242fb5dbfe9a2bca3b0e23190b2bfe622bd8253455d0428e26c18491b8090f3ec4b8733dc2622ef4a8ad2a429f4178a8c08336a7ca3939764dcfb4acef39c248485dc8df645c4f9467d3ee9a88bfc3ee9a3c444d09559f7119f88b916f1116fb83abd8b2d12b4de064de1e3fdf63bd2316e77aac24e96bbd2b0f8481edde951235cd542e6aa830a2c8c778ef4acb60e52e6e3be569712b7795e669864fca925aef6baac334b9549defb888a8a4214f53c6e62ff12e35e635510225d623ec2ba0e712048392eb17f95e20cfb13796a5d0761a5632ed)))))
(br 118
(br 70
(br 138
(k 8 14 0x50d565c855d0d62d732ca4a62254b9a7bbc29ecd5596249c47d3d5e5cbec29e1c67e95558d719a8f5488f08f84b5d621355253f0513efb5ccac5852123b1154982890813e9223bc98a1355131a3a7684a3d631914e779096b9358c8ef2bc88b5da623aef8789dabc98ae5f6ad0b940858a546195ea721e7dae48a212d73343ee92b938c1c578fb35ccb559212455a3ed7229229e7245d2fb0a043ed4f215484fdf73111e4a9972d045c5c45cedf63eca71f68f87d2562f5)
(k 9 16 0x2b61e8390f41c7fa0ec18e85c95b49848b90ef6b972a988855c6c66c3d11099aadfe3361f1d6882c4ad7fcc42b4b16b9235cc448d8d73be5a48d2d7f858cb60e23d07172ef87c745884bac51e569730932d5488a428c90f2832b464a0a1ead41e3a1a23bd5aff1ae66859346631120e46d076b8a9242ad14e56b45ff19058b2ca71a8ca242ff56c76ca850cd88a12465094b9174666213f88a1e25ebecd20eaf1a2a911145d073fe6284ac65a19b0f1deff0e243d2358c24425622629cbfda319091b5c91ae5093368214f9fa0ecd9695d4b426e1ec43a1cfd56cd98c46ca40d0f41c1a496cc5ff191ae3492d25ac39893148d7311143568e24087b41c971066bc8d6309aaa545c99a8c86b94e65c8cfb0a5cc5f71b02667356d05562a41dc8368aacb9242ad24268a9e471d11b4855a54c65fe48c668ad98c86061aeab2e498a8248ab420cef56b061335029e327dc85fe336122acfb272a787887cdc7fa120f6a787d6d2e49c539ae1628f95a5ccd09d2b5a70322efb06b996b1968cb29c8dab4b18c92745c5694f1b7dbfe624250f10e36a1e4d4b18bbee7e2a48ea2eb13ec504a0d265a08b58d24458f6d18ec3e0ef523214f0943eb6236b10a98dcdc2e4f512a6d8dbec9c8b98892784cae7e058952d17d99653bfc53c24849094b562d712b9ca929aae6462567dae4cb609191727ac3c7ac9c3456e54a4e958f5a4cb60f05))
(br 85
(k 9 15 0x82b5c8490f7a9fe34d862cd22c10fb7a8ef8e84167ec35983be3a2253f1123aff6baa43d5661deb3409154fc88a82891ea445ae61acd5214eff0fe53b0c8da3a242fb8b8cb7fa1ef560a1443da21c59643cb72227d9fd662429b9313b87b38b2c0f6753b887a227b38b45322468312e8ab5c8790f4b83a9ea7f43d22b354b3421e124749f45dea1c59a5788e9dd171433fc8c2267242c65fe23aff40d097781fccb1d3d45b87b388f553d52cd5992524240bd54e28290a3a8cbfc8b87b388832cd2554b343edfe2a4d387bd5a23bc1e50a4c5eb190978c9df091a7056ba743c9056893f02ee631196a129f3fc669eb0fa18f52bc91091155fed10bb43dea1670f8495e48dfeb18c88aa233f1f659d3c3ed0f187119690fa0b341ec59ac61ef50c2334ee4b491c15197dbfc88b5d5230c61a9c57b2c46e0a84b5da625a4b6464dd418db5c98a3648d1b8cbfc3d92b58c25de950ef88a1e29c9acdc9abbc8ca6e4ddde8710f4193743d4e4adde73849433ecb711b7d89195c645064246e3248e3aef7f8fb233171f68cbfc4851d9bc3dea27c53bfc27e128ab4c88a2a22b2b84bbdaead)
(br 105
(k 8 12 0x8eadc9fa1e494cb88893a7df64448ea232b0af88a06cb5ba743d48511b3ec659f7277aa7c42b0d4ec10a74f8ef4ad378e8ef3ed5e4bd0f2dc538a77da7dea1072b27efb1158d9f6a761895849bbc9f3ac45aea90af35cae4251597915116978e8ef15efb3d92b1f446e6e95853c9df6f524eaf093c8425682618493788b5d3e42487bd48487f425eb2b5bab425d8642484cac8ca2a15f5584bbc4b95e45586fb4a8ef4651d09f9588a9f5df095692f43c8d868cbd1735d3c8c8958495eef1116189584cdc12f1993bed4e4651d14f8a8aa9b47b4ac24264958aabd9613b4ac95a4b3f42c441f62a50491a2a95d9d2b090a79a33f9289524c4a8fa9f95c15aeb1)
(br 125
(k 8 13 0x1217f99a4d521579a423d9a484a97f935484791de65579ec5d9823052e3c8ad2a42a50a2ed2b1918220ca754c15fe041c9d4ec10798da2a908618cab43d935488e62b52e10f3f27506a97a9352a44a927419fd5e2b48ac9c829c43d9154189d4baa5729f13f20a9d3044560e8cabe4e255057f849ca996c5c49c59aa65b0f0af939531524e4b53387a562ce2f197a89510593ae482bfc45c9596a2a4ad2d4ce32f54b87aa747ac6c57d0c2930f12f17969418288bcfe4a1724acc46095f498ac9c4790f276a3a2e8f7a8977f95f1908dbfcaf8c8af9288dae4af8abbccab109588a428a84a973358d91b2c63215e25da29514ec122a83ae4928951f60a23629e7f9f95e958aac64e167054649fc550720e41e4e44483c567e8326e20f159fa5d52c3)
(k 9 16 0x2bd664fa742451d8893b8394b4aca08f73b7faa47aa2a1ef4324f2b07d1a5ff4b4fab47a895848f74cd2712b09455074795e2bd074544ed2a8ac25de3444ad55feb116e24c2e5769f2de0e1727a9772726460a4d4e22c8e8ad3da6441d729377866bbc609524c890a64ad5b8b9304a92de82464ef1ea44aa4599529906d2247554932b78e848eab1112b2d10b1d4548a8b72a63a96bd4aac65633b1664f88ea12ef0f5a5a7719588991ea39a2aad5ba2c474f5ad89dace321eb4946499a4e264b19daa60e21cff1ff4b15d40d633ba189923a53632b152dde7b41c3c29d8641d3e4c8b74e891a0f272dd7229d8241cb330460d045c85ca7582691721c53a2bcb9549ec549663487faa4f69913ab707aa3c8da9d5229d823d45b9532b22a4ae4f075ca7c1f5724a8a741cb354b0cde21e93c94162cb93c64549625989fac484a7e462c493a7d8337061aa67e13f3d986a92dc60a7eb122a60a7e4e465237fcac3d51548e92455279f89f2c44cadc7a9867faa6570741c142eccb938ad9a88a9498eab5de16641c75155490735ccb20ebb12b41d066baa53e49cd71de32c75094556235c2cd822c64e778cb0ef4fc9693cad6f091de9b8a9194549d430d529595c44589ea292bb9386d163491ead15b83463ab777827dae3d9d4588f6f5548c324eb14ac1e5a19a45572ef095849ea2aabb93c1c7a8f545cde1e0d76890f7acdc061d265a919ed5230d6e93c1c10938ac64e3d4ff2e43ab0d5230cff1065c997275bcae0a32cc30cb5ba747a8d13e895bd56ead25a4eaa496a121ea6ba769641cef5d8ff424f5458d73d4ff12b0995ac63297)))))
(br 130
(br 70
(k 9 17 0x35cb90c196c251d0b9a784b62b3f84896c8dfe1fd23454c193bec22ccb22a60c9eba16e7fb0491d244b95e54983352c2314a9b289cad34f52561b79352deb73f9688aadcc58ec4c84a3a65a7e476466092716d306362aca791bfc8d89791a4f097d8a12a54727e970a7458a7425572311661b06267715b32d2e2931d91909474cb35d8218327236ff12d55963097d845add230ab9f92d919969716e4753527f2d55b0626d123a878fb08b89adc44d86a91f67b9f865c3c6b8d165c744b6929a85ba2e7f134bbd4536122b635ccb44e2b2f4dd3315e60915305f665c9eba15e4f9af1b0c3305af151a2508d760c266a48c919833709dbfd62d71fe7ab2e071918620c8b588c3548c322cad8f53fa0c285866b5b85c98aaf2aca9147445623fd574d3d93f3fc47996b711eb107d89aa48987fcce3a4cd494d51d84ae52e40c898ab6b9ff2d25b09918b90a12a65a2e66b274bc1271d579ae22cfb5c8579565ba84b18496c489ae25e8b5c87d4cc6ba4d5e1aeaf23d4f84884ac65a7107d3ed1d1f7275791d49c4589f7dd3d7253c27e6b50c9d8622c50b0daf4d8a80eec5579a422c7fbec998d6c3508af629195352d68a4441841abd8a24f7124e4996f5d5084fa0ca168c745084192b414d4ce1dc8315e95499134fc972c31528f2796c249a86b5b88318a9a9ad3e06b8aa2c9a840d563b0949ae5832b24e999230c30b7a6ae667151a235c45c4cfa44c89a84d7488a97acb43d9162c445a845b952d19693b8ac769211e4f9ac30cba2bc8eb0cdf6b08b1526b8ebfc5cc441a27f41916344476b6c325a629427d35ade7e22293857c9e2b4d05496f133e8c5284d1489eb2d028692c38ac765707)
(br 78
(k 9 14 0x7fa1289aac4bac4246fb20d3e0d28ece556c512392a0e4ccf52e5f6d31664748e91d89d05259c90744d2eb70d659a3a24ad741d3e424495067d588d728eb34c8b30fe9f13e7f87d3f955a3ac5f7272261727b839665144f9f4af2e4f57daa43fd562674b4e49758857aac55ce58a1aeb12bcb9698a09dd114cc2c4ee5cce45ca5d6e32c5de8eb312659860cce3ab70973e95e5ca7c25c831eef225cd320ed23e869d3ccb4989399ac64e2c49f07d1073f3da0e59abc25d3eb954cac49cd3588d35b88354899a4f4f156929dc2c64f1924f2b24e49df62a420d3e55b16573f3d91311393d848ea4e2c626f51622e5a654884962b95bcac5b9626bc652e0b795c745498a5bc4c9ba5f091722e64a2dc77898b77ac3c204918e834a3b2b2574f32d3242465a64a3bed63275985b8b962cac629095bc4c97a671903da9cde205062cd6e3ed632760d74197278c8ff35e5620c2c6125cb2cd713e55a9e462566b9bc7f837907274653ea7608a7a5f0924e6ba656703)
(k 9 14 0x27c93853b05a627cc32c5531d1075d9864fc9fcac4fd2f1323a1acbb0e72b96c1d6e226971a3072055221e9fa0c24f1d24f2d50893c74939532d41c1d627d152699094546095f2718257c64d34f911454d3464b7a665d9374ad07acc9c9f94e2573f5987b83aa58649ca934c6918234a7c99152698d33491912ba3b4e12b118234c698ea348a11d469acc9c9f95e698eaa96190730cd70d348927271a651c938cc25634d3683daa48c9a69f29a9fa0e1d50120e2574d93a32a18ab0c548499548ad744569aaec654227f5d0ff8495f1915ea94192341c83b4491cfda6b13e8b32ac688fe9f086358b33fb0c579660feaf2ed3e1ac1d5667f2ed8651d370f74f0913d47d3fd84368f538d741664bde49dda68f2b58c9c3d8872bc3d9f5322447dbd4419f56227f2b14f4467efb22a1752f13037d3e261bd119facc3a8972e87537c1d86a918657891b5d5626468b0d52246d73ec35e930709a49da248e7f2b58b4e5a9523a4748487b7fa55561071d0ba2bcf536aa48e8a736836a9da6910ff424af3686f1fe5dbecd14265a9514e205f641c8391595c9c4565683ae45364e8a92d91becde257151a32311548df62e6573f419f53e3fc5d967090f65b9762ed66910b3438b307b59aed224d0fb4f89f8a85dcb60e14eff3d9f495a0e2cd07a089fa2b4f07b549672b27f0780896c1cb368c7532c5)))
(br 122
(br 88
(k 9 14 0x4ac84c5c1f51f0324e81bfc4890a28ed14e89d38907304ad5b87d27552534a6c5c276961674b4589d65d76330f0b7276628a868916b72a63a22c9516ead1169d8c847a2cd12b42e89693a565a9712b84a3a1a31d8385bc544ec943456f1d8784b977432ba68adcae8b320d2a1f5a3279682e95a35d2b3ed341752a97077978872061eb38ca849692d21281cdcfe21e8bcb5522271711653c3c9491d98a5aff8caac3e952129968832b47da6c9ca92bb190a13e8509fd5a24a8cd953a39a382bd43292532d22a12f1741d43969fcae84792f474a65a20c7d0aa95a6c9c8795d47c64ba4648a8a112743d0719a69f4576829d11341cfe1a3491f45768f4112e50ca64e0fb4d8c9532d4089391b98c6493ca494cb5fefb22e878879a31d4b5fe0ff81c648ca12fb12d6594e49853b45fea6a7f0f3d91347481c648c8a78ec3c899867d9a32d081a0a9a29a953465b094b8814a51d3ec9888b8ec3c458a0c3cff7d8fb25d2723aa99f91d95845d2cfb08b39a5e2f2d839615248b16e89b0d174251914f32cfa29acb8b9165254f0f252a4839abe9a0af93a561fe7e0beaf22e2f4d4091b11f09a3bee2a8d)
(br 70
(k 9 15 0x4cc5bc3c5b89f5c825edead2dcc241d424aca6c9d03092625450f4241b54303a6c6414e89db5421555a15ea74e8af66887b2c4293aa74b92b16f130fe61bee7e22c22c732e9fefb30c4e8ad9ad42b783c845264e0a13456f2183841ab665adc68aae1e32cadbed072b468aac1a35b83996b78b8509a307083a7f4b25d6f5b89cb422ad35c9171a651df7151a64b539455f7075090344d1513b22e5a4ada7075b88ad3c45e2aaf11b9892eff55ca44ba2a2848aab6b79f92b0b730cd645c84569a21173456e56d866b22d432d12b508add04adb0c8b256ad95b54b456ed3838832b645a9c5c94e68b2c65916484815388168aac45d26344cbadade1e12b41a26a1464344538b768d6d970f1315051245986538c329d422573327298c3da2ab7fc748b92e35ccb29e3229e06334af106539726d25e124c48ba375b22e8dcfdf609753ae444da2224cd40aa445df610c6b8993711746df75b0d62beb7131f6a744a858640c25e6f0944c81913152d1448a727d2f170fb142c329c90a36d14488b29cd14b91b98bfd5735)
(k 8 13 0x22e689a483b4c68a8416f2d50b0c4569e22e89d044b98afb7faac84a3236868aac59a567f95b899f6c3156c59684dd132cd86a11665495b50bec59aad9a0d34e943411fe14f8bace823daac5c86d16e7d33542c394a0422d5a549428c9a623c315770718a698c51ed1b40a9c4e88162881548c55cb2e1e183191523fe3226ea93aa845495b4ad02d361927182304d134865a75022063297030cd70790883a2721226c32b69ba2695c5e5a2264e9ad02a11a24feb6458d195b4c4ec59a2ccb29e9ba76a1498a15d8cb0b665a0eb70f5b8a78a3a5cb460cdc8da662dca91ae89ab49893360b165aff01bd663ba756e2044eb2da65488915d34cc4c1344258ee8162c3d571d)))
(br 102
(br 76
(k 9 15 0x919fcb741c48e260fe5bbc60e7dc8444d3722665c8d56254ad12b077884ce860f7335488362cfc1fe7e83c85f71103ed5b213a85dc8c206123461e7b0d22aa252a6290f24713077ab43aadcc5458f65dc1e5211e2a55a7513e50e4627f431532b3d8832360e9511a48c3d9132fcfd56c588cb44486d1f6891ef2389923818af2dc778ef2dca965d3c5b877558ef49d76d18790316e2ec7b77c3e523ec3461eab16e5d90612a389ed573f12a13ed141c8e23251e244c46c6c61c5df64dcf12ac618f64487ba18af2ac88b443da251afb9f85dbec445032faae6227f131066591e26e9fd049f56c443bc7356c252e038c269e3fe5648490bfda2ab1f665aec7d94335ca1a0e12ad91cd456a1e21ebb508ff444d70837fbc50f3d8999ef11156478ab1768f20cc56895b0f9893711326b5b7fbc42edde5b98b0f4488f1dc890659df5587b444ad1388877c3da278ab4854b81d5525b93f3fd0f62b44688ff53cfe32d76a119612e46b2d6e8907f558c5458ff21f130c588a1337419ae0f70f77ab646106848a92ee5a42a5c3d842a5d770f28487b160f1d20e32d07888978a1a7b2cef919211de65d3c899dead1770787844a54ad25a289ec50b0c585128d0a94188f20e952b6ca6190746c45f715)
(br 70
(k 8 12 0x10f4251321ed155a54204d155b1418ab783ca4548a913f6190f27c2b8873f68aad2a10268adc9588b9f9134ac2fa273f68aad8b112228492b44cfb03feb689445f6a961825c7b4ac44388d641c249891b425139f9dc485fe4fe2625d311f69b89789cfe221237f9ec7fa5e12d155cd42ad0a30c509a2ab9a8659425b9862ada36532861a8437c3ca7891a86570909ba85870710f5b8ff1970f55b46aa0614489f28cd191adc21283958ee21e7fa0d1368aad8b1d0c32de0e32c55cad07889172234f1af099188941c659574f87888abc95911a7aadf715)
(k 9 14 0x45d0344d09454690d184a2a7b092c8e0612e9584a2a9f0950feb35589b8af59c251550917789251173fd132112e59912225430912d4a93f53d43157db0c1a2973a8973c44bc54d245d134544e95ab710f1dd02c5558f12ac9524ea161ca4568d1838bb0f16b906ad3f92510675548d16280975b47926b32ec34676224d165a0c909a23450222e84916818a8912a422d279088b80ab432e1ed13aa5c1674f3452221f3708b4bc4d5af15b8b3166f10caa9083938551953754a858644d173fc508ff44d5b351a253cd159843ceeb34e8911134b9d55ab7142598ee21eb321ed13aaa421e832cd13569522a66222c59a74a9808a9275a22cc1270f599dd02c555c7432d06244ad788d10ad459a27521245c552e32c68a0c84916255a2970b92b66e95a0ef14f8b30b37daa4599522bca97da55860f14a916689a44e89a94ca1b452a7b1330af40cd52ac318632a9e658a2a4ad14e935454689a49a935689d55a7f0a7c75660ea92acd3a242689d55ab70299d48a995961d48e9944fccac35992a0ff4d4f624c978e93e7568aa44f90a3453a13e755487b27c4d5e22264fe56533465a694a91d0d14a89fcb53a7b1969f40b155711)))
(br 98
(k 9 14 0x7faaca093a275133fd561e28c8f11ff1936880c9c579fefb96a7e6a81040a465a568ad7882b5f6af2e49887dcb4d20d2ad848fb0ad34cad5e4ad728321227efb27f2b57b4d3e27477a7f2d15a4ec242255a2127b27e6996bfc96854cfd3aaf55c441ccfb7f8733ec49d2339b4e122827d92834e6aad8a9354442cc1652fcfd0ebb7d9571315d398b7938ab3ed762ae2216691101569ce6b091962a441e824faedf648c94a229a9a556ff96a6416e57c1c2ae831378931089a2c65c5d6e91888aeaacb724ec10d12564f11848ab0ab438ad29c3c662ab34bfc53a44ada7e60922af2e43d94e0ad2e66e2bcb995a0ca73ed3e304870ef44d82af2467355c266a0fa48c4cb91075babc8995e5c9311dec184cd4579734d14e4ed4f2455e27d7248cd326afb84c462a8d068aba9134902256ff4f88b2ecb316e538a710268c1d76126bb59a6444891568ad183192b6d14f8b32b4919525b94ead966d14ca0e1e15e65a24c141c4accb44a0e57582305a2b70cb1ecd15388329ccb4f8849a28322a8b32d6f230b7344b6224c1499151a307305162468ad3d193048965c3d1a3bc8f1de47aa465a2a83a9c9591e22d4e1ec84a32a72bd969f69844bbd0f08d608ef34513370ef91a663dc7b3044259677a26562745051a264a0a349d2f88d68c8c345324e9ec3b887a149d53b0446cf74b49d899096592d77a24d2ff13a1832b182774687fa22830ff95a2ecb037d6e828bc4c87a82ef44abd571d)
(br 86
(br 138
(k 9 13 0xd7022caeef6bc448b9a6142d7245df1d222444d2142284fa5c9d44b52e489a63ab7172425ae26280cb4d235c559a7091ae8b10e12a7f57972fb29e229f20e3c5212ea4618309172fb9a8af42484972fb22ca78889ac4c4449fa273577c24254a714eef88b5d5620ed342490a2d6e8d2363ecb3968969172f2341a48d7dcd6264c5012844f91b1184888c3c4a92b88bc42362211a8b11a4fa866afb2028889abecef2d87b5153b90b4d5e2262871114996c05de5b077b4d5f2125a1b5e257ace3a9911620c8f3bc738488b42488a52fb5c869c5c4792b096b8a4a3441adc4194e305f7271195388346497b4e0e7d91977c24879f62dde24248b4688d255a6b91420fa91a8ca7469094b9562547d69b5e9a22c3ed072724719232ef116b707f84b5d6612384acc8cb5ca796e91c4c49d3322e1e22d3391bbc93841c9e7e4a49fc8c93a133377bed0eb1)
(k 9 15 0x49d3aff2dc42646484424e6d17f933116d15ba3484884a22d713aff68ac43bcde5b92b3bd132cd075792341cb7c45ae1574349c1dd5645906b7090cccbb4b9564ce46ef7fa6422da620ca91fe83c9cd34c83cc1c7fa0289bc56e42444d6e1ccbb77bfd562a4d31e24b9a6b11227791912eef7faac345224c845b4e0e3dd662570144c68c1c486262ee0e4cddeff4badccb45242a48d33bd492a69e156d743c77bfe6644cff4ccf1116559767fc3da22b65591f374ac41ab7072b65b956ef09f16e77a2e1e56cc184ae449e46265a61564bbbc699566f48e12344699576f88b5c789564ae4e4846b906d1468bb44c55cad6e117230bb96a5cab77bfeaa2dc5b9df0929252686ada262a6562c5deff0a92de26f116e25e12d30b73bdfeaba29d4879116b919034d0642ef0ef90a35fe1170729c3c5217f8a788b5d3e3fc3de3222dde41d11699b5628511644439c04ea1773f1ae972cd42166539af090a73d9165dbfe464dd2b14e4ad5b4bc243995f01698f72ceff2466088a5ccdc8f29c509094b95b1d495c45a6d74f94f3bc1fe6e2ce9e44e7e46d0977a441847325e1210a9f3bd3f88b5c968bb91855246efb187f23691a7eef2348a3bcad96f236971390bfd5735))
(k 0 0 0x0)))))))))
(br 91
(br 94
(br 130
(k 9 16 0x3ace73709975bc45150944aac1af3f43d1614eeb35cfe3c80df277595f45425129d0eb22cfab915e206ff4d927247036b9d61ae4fdd73727e2232d4e60e445d625b01544d191bfcfa24e91b5c4b64653a92ff1829192b75cde1224e84cac4d91707057d0656eb27229c45a767b235ca3425c838f853c24d79b8d70e65dc9d1e25cc10f2a52bc53bac1bd8238b5d3a1d7271371f78821ea720e4e4ac60c0e3249e3e225091067d0d1a293f3acfa848891e54a5107127e759f56a29cf2295066388cec688a73454a8489b344809f5094c90326c93b44809a27d14e68a94a8c24a3237f89d9d624e57272069394187c948488b53c8c359371f5ca7c27b0f4594e999374ce121ae3ace737112ab2e45990747e8a3acb347d0723e83cfede2672b09728c8b5c9af3f2561f45f9fbae6e81a08ff0ff758bb1329bbae9235d37176ff9fcb45d89b4b94f13d4bcadff331d65d8af25c7f9fe5727809371369d2ac425334dbfc24ed79b89992e9b7fcad82116a511345ae44cacc53e668fa6de213d87a94d71764ba0e93d1425cfa2b2a4c3d3327695c9d4a6bcdc5da9227f3d14a4bd2612ff1361173f2054af168c7444cd72e5458f85ca6e7d5143e9378484fd5e3ec4e8a20ceb2cc95a5d7341939091376bc0e321512ada2a524e2e61eb309b87a6eeb92887a2d09267013041ce6e4e9721d660a355612795a4c2acc28d1f893cac9ba649ba34960b99fd143ae7f3725620f6f1d7379f8fd03411ae3053f0a5a4c266ed10b3a793668bc63b0b)
(br 142
(br 120
(k 8 13 0x1313ac9b21eb334425d064783fc3d0b5988594399c3d373f08b2e45cab4998b2c4d169b9fa2e3349721e25e7e9b689d42cdee8f859bde2611625d333f8584c9a24dd163aa5ceb7fd142656622c89a655a265334d89b0f2ad5389b0d240c049b87b9766542e26999434dc4dc04b2c4e9e8b106479664da667e4c440973390ab22e629cd7c478ee22e9e1163fa655b590ea3c845acc4187920d16a70aba7a328f3488ca9eb329d034d8b88599c20cff3f0693b853d0c7787a2da2a5)
(k 9 15 0x1eeb94dc45a123be66ff3443bd369b97222ca73449f9df337fd5428dfe26ceb4eb14688ffaa857a04d16281ce6e7fa8c779feaf0c13995f2741c644da6e26cd126e959de3be12465a3657f9371ee8fc4c83bbc959df331061ce6e77c2447cef39a32d1a2890bfcd11de5c8689d72d9b92b3bc39a469924299a2cd17fd54166999089bcce2242c465ef1327e95c1cefa084b59b073fda345328ef42422ccad12226090249d37515a31952a5c29e42445de25c4bacc4ba6c3c9ee99a2c3bd2e505662ce4a6292152dbd722cc14a60ced060ff3b5996c25dde25d662946694a7f19c9730506314e70b18a398b349459b15722a4aec6499a16650a7ae92e399e54a8b0399e54e2046559bae6e113459768f0bb3ca9c0fea59b852d0d1345a0c4586d224c1469134ba6dff0f1ee0f745acc97878f73bc0894e89d88a17419fa5b1f0eb1d725a0c5ca7875d0d16073ada94eb8b92548ca093d68d3c4e69290d0d6614a972124b93d529cddf0fb78d126675859b345994eeb87d543048cb461e4ccaea665389722c891cda30faaa941a2a58793f75c942222ba8b68c3d4a0895994f0f75b166e24281102484d28b266d11a24852b99895ccc77a570923298b46ca7525a75917424d144b14232d1a692b4dc9e9e51921e99d550222cd113d90a6279266344a790d54409a31934a95fe1235067f110a0c2e12ef246466168f896cfe261734146656f70aa344ca228849a35f3a88b4244cd4a75a9cd1408c114f21232d134bfe8aab))
(br 146
(k 8 13 0x1af0349caf0a7758859cc21283858539cc39a124c4d1aec2d16a505b1cd0659b343494eeb9b90b26e89a2c52a6c2ce167588994e59d046d40d5d459e5730f0eb539ae116694d9090eb48e229f22647e07411de529d70ba2873334688a723d3e34616a514a11f0314b3f45b5ceb9bad489a1e26f031d70fa691343c47e0677c8c84884a249b81a1f4d22623c77a261e26f032630fa6887a2c9d22647653484e937231163353ab309d5984093b0f5384ec3cee4dbac7b889d155e27e57c5c4d94e9bc3dd689a08274ea3ca9489166989d7111ee778a7accef878d73ae6f6510935e3219a84c0ceb9b88f2cc890814e96a9b87d342bd1222c87a75662bd0f75d0616ab)
(k 9 15 0x1072ac41d164c834a95a2f12264d88b0c29b83ad423e3ad055622c997888326e8fa3c1f63e9b5ac4450642a2887c85010831e61e9f5288945c95a4f0907d26e4191e794f89fa6c9bb4438a3d1b11034a56ff418264348c29f7fa0cab6b88fa0ef12ad37215a875d041d717a0c3c22d3e559312630f48d1a78c447f8af14641956ff8b87fa13370d24f91aa781c658b3d2161453291f4aceb11044c7e8b21a0852c443fd3752c861e224c126e1af375161611e7928a84a2683110655281a54b3d5387fc3d361fed727b0f10955913a2d04a2acb3744c856a20e93a1e49dff551277f8ff9083dd16ff688d126f114f9372ae16a514e2950653512888449a4e2b58cbb413a334eb789ff21838f11214fcef5584dcfde34189a1e25cab12e136479133f55c4c5592b12f3f7fa0c878ff4b90f55bbe122033f0909e36583a1f33222ed22687899bfc43da2cd11668c451a09d4dcf183a1e4fd2b7fd94ed34996aa4ac898f10ea9783c8412e78bde2625c48532f1839131fe9fa0c4bbbe126909715e838391f4ac1f49b13a599952e3dd573f8984ae1232a5ddf4104dbc60e41d3f3be2220e129fa2827dfe83088bfceb3e937222ff988ff4de128d15e45dfe7586927434a828927e26e4675a3612ab22644c4dccc89a2e7e68883bae2ef162825d9b372ac4dcff4589927cff418759168955b5c779391de879cc468d2974e8426821cc8993cd28925604f444e2cd4267e425de8d5585da0e608bb91d945564277d341f53f117fa6c8ca82808ef1de93cae22177074f853612d120e4bc048499b1146a3d6b2d))))
(br 104
(br 130
(br 70
(k 8 13 0x12b2071f14e25d972727e4cd038f891a5af54761eab26613f4d30442ccb39d9c5865a848419cd832b93822e3a83d261e12e8f0fe8328c4b4ca8b226849aeab9f88589ea9aa565c9c22e46a0bd452a469f88360916d70fe5351f0981cdc8fa0e30e6630465d9e4e0cb939eb1f8189b20e609dc89a2c93c0e1e1dc45a4e4bc1c4de4e830fe51916d71ea1ac83529ae40c974da04ab1a61f4fe4ba3e7f2924627f13b691f48d2d24622e0e4bca52243c89d754a2944bd044b8d726e833f8ebc426c9591d78a2e7e1564dcfc3063a84caca18839ba0e95a2e6620c6b126425072b0fecb9388ea52a5247490949fd064dcfe1e20ccb14d88cac9f983290c14994f190a79ec8ca8a9291982a6c7e06ff)
(k 9 13 0x13756c9b82ecd38ea64db3f0969cd3e17d632324e1067f27ea3152d322ca4aee5b071862053e9711e8f9fe1eb254a61e23eff42c32c9b8fb0e061ea48d35293fc6193f459395b25ca28b1479ff3f12e7fa1e5164e1cc459768f96c1cfaed1fe7894630c9b1f4834f884c75563c478a7c43e164fa052230c839f44f90761cb45761e938b341e5a28d274a43f976ff2ae7f1d4cb1496821273508d7479366d1f6161d4424e66b974838bb47884945fe7d4f8849fe6d13e8393f7f88b479f562b512e7683fa0c9722c4f5138795d93ca422e521fc972064ba2e7aff368a3136671ff0911e3fd0f41a2cd33e9233c429d1f9ea4b0f1063588498269cf67695997274f9294ac8c9ff3312e32e071f24a4dd0635a5625d972761899a073721e14d9394d81d44a6c266f2527e8790f4fcee44e4e0419fe7e43d175d3eca61652d3f095cf52f091a64b9e24f5ff3326e6992913641d667e1564fe1699d644595d9fca4ee25e7a2df0934c479064dcfc1ccaa3e8db3d0559fc8ba590b3995277a4c3c9ba66539299d8d3958aeca4788419473f3066f598589765c9e3aa5))
(br 118
(k 9 16 0x10734c1591fe4b035082227f858b6a514a48acc3d5322770b4754a8b8786d224c110f419163fa95a63bc9f9df2b1138791d77a2c88b2d2e24252b4c0a54fb4e4f0b26693c1c32e3e77c0c6689741dea4ec13f0b41b4c2968341e3a8b52c3ce7371ea41c61c0c44deb2d5089388d30deea58c8458836191aa527e8fc0da633450c942cc8322c738e8832268b1164d9cd1aa587ca49389fc96060ca2edeb079685292f3314b2708d52bde321276b8a93dd0349d4b1124a49dea2062464f3752c2da625ab314a598a569c2c4ed4a0cb1d4b5ea8b23a2659a22c8d1171d52ca61e8f1ea8e8304b6f590845cdca0c4c4488b2ee7e6088b26d4b1d09b1371d1368d52ca61e21e7504341a1e10d2e45889a5c837ba9632ff1323d443d66654891d0ff8ed155a23f031eb0f444888a0ccdfe122b33061f1d23a21e892ce4a43deb0b3a842e62668ff43e3b551a6879039890343d2ef5469132530313799c447a9fe89a32888ff44e530f27e699373fe661545922422cb2338e61dcca4b1120ce77112734691414e91226b66f11726f3fac88f9de929c9d61f1d125446068c8d76987724acd0de0ce772223bd64eb1d87c2d4aab)
(br 122
(k 9 13 0x10913f46a8ca69078e83e87336d345195d60c761727252495219d93d5365627f2985c0c27d413e852a4eff8e890a650966890a127d09fa5cbb7fc7542116ff117034251b2311a7fa1229448d32cd11e283217f833d35418fa3606ab103559231369741d3f7f90348427e9a47957095282347d9bc256220e7d2065892785a949f8674fe4e4fc9f9fe8b81a3652b5047d57411571d23f2989894a0c7316a2772946a8c9fa2c23d29359169716a23d2ebb83cb426ea5a68a5948a58e9414a492a4294b5c2ae9a94a825351b1f8189f26eb7a168f848a6a944de828d24e5aa5a49d3f4b51b2914a1fc8b42e6f1d83b4c33422d2d91a624ba368208ba18ee9ea944ba363a4c5254f49ea5ab10fa668cd1572146d042da1614b0b6988d0a946a24971a6a565860c5d561953d20f6f04b1cd070b27e83a35171d9b819653a7f5b4687d236634106d52a8225c45a94ca294c11773f508ad9553f27e8b46c75ff0f)
(br 102
(k 9 14 0x1570f112ff4b409789d164220c47e0687aac47e0648c891064dcfe1ef192a64106b57f834bfd0b559e229b3743e1209f08344c2e6eb521e2b299a133743e16ab186f192a944890212f0f41d322b420e464ba0e992d489a0e4f61e1feb51970f22645bc6eea534844d074c9131170752bc58603bc3d4aab2d61627e52a470343c87a0f2d46ca44dd8a13f3ad14a54b841996a54b452c961e0eaad10f1d6ca85a6485a941070f5290943c53c5f9bcfd2d62a355627c15d373fcfa971364f88b59c9f2269bcfd2e26e9f839d43991e4fd0f25d560e655c8c979ea3410f4ddff3d494d2a55ac4451899a2dfe2b481234a29272b755595fe7521220dfea54b83c92e4de7f1f1379fc2d090754b82aa8b9bccd4aff5593b27f0b04bad87919616b31124b9665548d52b2c4c94a1d4a54b8a532c33a6d1b29196ff0ea45c4d9073f08347d4344cfe775284b9d4a90fea50793aa4566ab8784488b2ee7e47d134bbfc4fc9fa66aa2664b0f04bcfcd655913458b307f3baac9b8786722c3f9173f85a95e31d)
(br 98
(k 8 11 0x11b0f1033fd1a1170f08d41c0d4b194248795609b44bfd6a1170f1864fdff033dd0946c44889321ee8f10b94c3cab29af152c942ac89936b5888ab4c8c343c43e531324f1111e52c7355c251b2d1fe127399161947351cdc48e4eff46877c244cd76ff5583fa94c10409e522b31cc5748d4894a2ba46a950739a2c52982116a53051b2926e305365dbfc608e64d84247a9caba7f077236ba8b0ef29d167352aae1f1d)
(k 9 16 0x51cfc84d542baff99a128d0739390932d2ea1212398ca22c65a5e6e4fd095584cd1a8b27a9391a977fc8c4b88b1df0b4266642441b064f190b649e1623c655990b3989742596177aec649987385994328e68d45833a0c8f1cc599fc65a5cc115d8c8773291a8b94884cdc50d065388d89a2c53a6cadb2dfe5d55d116aec64a108b8c9425d27e0ca7f19c7350859a7e7f25ca9aa8f429d1650d133f92e286ef3988954a35570f23e1960e19653c3e5227e8b90c1fd061fc9f5088b539cc6b99642c7f0ff0f419966e445090a99bc3c65a5685c9d1e42d0911e1cd4f0f55b4c1fe7e0779bccc9ba273f4594358c1fd661dc83559373f26620cb30b3b2c4cfe2354e8b8788799c8b34c23c836991647d3744cff3f85bc4468973488b26ed36b9373bd0709787a6c4593f17d0769b5c1ccf1459073bd7617cef26d2eff0ff998ff788ff12e9b87d94ea244b3034cfdfe22677a6eff3aa5c4644fcd64588b5d9952e0d29169c1e8a21e7327e5988316c1ccaa4febaab8782ac2de27f1360fe315589b2ae1297133328594683291aff91a322ac6d12eb7aba65464558e68d8789fbfc23477a1c3de28b11e5591623e4e2ad2e49c5395d45e6f0f399e2d352ab40d26d888949b56227d0b1a52714b48d0f10941cdcab34cf422d29588831064dca48f859b54a4dcef12f1335c9b2ac4462611e39c45ae23c3992eab84a34899076b93712e8f84ac65ab5))))))
(br 119
(k 9 15 0x5ca7a44d1a53446ca6321621b61646ca44d93d1f48d45ae61e0426329799b2c99aec3993b0e737859255763e25c734a4b9998ab5dc3e3aa511908f3fc909965a970da4b92152c3c0ef0f52aad760509626d4851194aee2aad0ff6088a9153fd9611d94c1c3abfd772d508970a546909496170323a25cc146cb4468972ec84973033ad055611d4253a2970952a5c277214cd4aaf0909d5424555a2ad4abb8c8a522a0ee1e4af4fcdb1d5094b2925a26ea59085ca34a5948b98ab061eed22a454a514acb26e6626d46456060ff8eccd15034a2d178e9da4051d505170d3093b4ea8acb52e09b46c8415a59c76aa42d4a929551332524a1224099c409ce3a90a9597370758e9da3b62ab915e488734c8ed2641453659c9440c54f21d44895a20573154b8cb242489031d12240a430b528295023bb2c3aa2a52a6d1b2987b348a88ac066622d468188ec4484909888b332c4e95b4896c30a2c292912054a738ecdc32c8b26315888b314acb15d2231546a2e3ab913212245c750b5295a5048ac2c3356652852d2452d752222cbb40c74f2304af24c5295ecb22260a2a8b46ca61e44484a2a87a5a6909d92c2c8489996d048490996929226818aa3411552a2c2054a738792d14b3f51840a2440a957629445e2a8157c7556c512166884aac33642ff96909156485ff2d495324849191e55c542ae4280c954a2347d0a54793b25588849b4294fa4853a1af3736c9455a8b1515e2130f235960fa1b4d2ff5dcb622304a294b9ecac5089b60cb455c543fcd2266b1528a5454a0a5cbb84c644250365c4488a82a58cd35e6e09b8489789b053a44c529830935d564f4608399168920cd246cec097a5cf4d24ad3f4d12e9f889a6d83417fc85dab5)
(br 129
(br 118
(k 8 11 0x109242f515290c943d51a496164ac9bbfc54c7e82ab10653890bfd963fccb1ff2b41c30ccd306431fa091108b47b0c4194ec12224252e4452152b2e6eb50b99589d13ea525d9632dfe5052b0f29b0ff36b2c20e824a4ee20c94a6cdac18fc142e70b478830a6c2c98d164e8f959170da0b69d4fc9d964148599632e62a530c4181b6628f85956f58fb4c59859b3556167255c9fe1528915645a946d0ab60a9c4ed4a7a99a3d582832ce6e11ef520c1ddeaab2725059a9b8f9151364597666ca60f0f)
(br 130
(k 9 15 0x9947b0cb10a720ce647a7c3b8ca22d022243acde814f986a511620d495388f3c616305590a19b84bcdc4ba851e12e2dc7dfe78d358614a5ca7c4cb0d8a1064ad1e9f14e47aa423d8614e7312b75a3d3f3d5a97445a12608a726e5249d1f4dc93c2c0773f8f8eb9bb0d1e30cd77888f93e47d874d1969fa133d7f829d22c310226e6f48a7d8a1aecb3c423e9bd754e4f612ff07fa0c7fa6d6a4593727aff53ac48f9ae49c849dc938ef5d9b9e30b24e7f9298f927252a69dd1119675cf66ec3529b42c64e3d63e29ccb14a7a88f61c7e8a08152c7cd723e478eb659aeb123ec3948a51169f0a8a96163aca55893ecb0cb1168fa690b9f88f75b0e6e18685962a55c832e4e9593d91a3e9f1d64248b19c6596d4ab115d95a320a53c92f4d8fb0dfe7d1197fa1e8f895a3cd71aeb31256ba2c6bbac14a7598cf24b91f2db2d3e16a2d4b6494b969b5c5292735d664dc3fc8d270b59ec3dd6cb5890f0936b96665a561a68f1d6d732cb392c9c5aa821af4d92c7e169d1430ef37759ea4dcb9216304b995a0c53616759370ebaeae6568f29c294ebae87d26ea53d69a27c529b4819eb2e4e3ac75a9c8313653d0c498a6abb1199cac3ae521fe4e95a46cb7f86d26e7fa7f290b94debe9f9ff2b13e3c4832c860a0d022335d2327aa134d4f4db270e684c8dae29b191564d86b9fe6d2059615136b2d873d2ba618a54089b1829fb0cdb291823e9727ad063e8d)
(k 9 15 0x4e8da40a2e61c642ba91304813c51a204f161ca4424b2464f12d53e6190f1b53b0daff19632dff174251b111414687890748d1b116289f1231966d8896341e4299089a086d948831c49f1064d9b6228d5a89b22d1710946aac9b88990a02b516a32e430f5285aa832116a32ca0c7c349870778ca450d3718707789434dd075ac468acd0d2618c326c88b5e7e06d4eb5e462645493f43cdb11759113c4659ae4451f0b196539064d91eb11964d91ec314e4d9e24e91147a7d4a0989d73787840481a6c2d564649da7cc378a94294eb1b48134852c9b98c3e1661ca4464ab14a61bc503116290f186f10b34e96a4fc9b1e4ab13e4ebc503110796593648ceb5588323c9b2256a2249b78a642970b948b332c839b95542d564844d91f115a8618bb4f9dc8926de2a566c9441c87a3eab0da34cfab9528d32e422d1eb5172ad5890709f6bc8c4c52b839474fdaed314e1964d94f432b3075cc3e22464d345d070b56b8d791cfc4fc22d1b3b19b3383c3e531501b54325125036946175d9bcc424b438788d8f8559a651234b496a1a46d206bb1906d509032510b4194e658c342d1f099b8510c329cda8d18633881458c360c65ff4d5283361e8faac1b63e4eb4c23e4f0911f559073ae6e7f8a7155919d6cb4ec846693b25172508b5184b233509a48b9184a136887a0e7fd564227484b35028da092511b2308d659fe8aa4b0f24e91a2a2949d92ad48f83e95a63083aea966e4e90922c9d4784b983417fc656230c117512362e3fd1fa0aac348ad274a1a096232c5591665c5d1b230da0daff33856bfd1632d3b1913a11b419f88d1237fc847111e9f9feb145ad4455ae838d79f81b532469034111ac38fb4e52f5)))
(br 139
(br 122
(k 8 14 0x1071565cd7c4b6128f20e44d0796bfc4268244e5a12da79bc44e5a5594d9b921456527f20e44e5affa5a8c90a5230507426828c92b11e8b12ecb23a4551aab96abc479ae598a125cd68583fdae47ad5173f0509ad0225d6695a162d44f90b47a5d972711e5c89f4759623c2768223e6f1948d1a2e440ca53750858a828f1623367e54cdc9fca56a42c59866c4d034147556eb08b42c1175d85bad1e3ac5a91a2d48d9ba2d4e262a0a3aab1d645ae5661314693185d34ada124595b578814e88f46d043e88b5a91ab1045a354e15e5cd0d378592d2bc4692e9dadc75970f)
(br 98
(k 8 13 0x1e255cb4d3111d6668eb59a645c99a4182d9d69d7887f9d69d1d6cd55a048c898ca54187853ccb94c3c20453e6294a2d4af18ac2c22d4a23d6a4448122a16c83a6a95e2c31fe3fe3213b115a84e99b2519b2d04dcb645d364aa578a7c93881758817f8c141ceb848ff4240db0f3ddfe84d2c918cb87b3622075c1c45c4de3410af20ecd30d03290da24483b350311968b925a98bc4536465593141de241e528b1e21fcaf22cab8890794a062a8d08db883ad2260a36ba196af20e8b3ac3055e83408a714e8b15e6090245a0c4e95e3ad160cd46a94eb40b2c1228f22d0b11e9bbacb93cace1e29429d4a57b04296ba5393f89bac22c7f7b9313045cd8e1e09930d0444b05d6b31822729ebdc27c3d15528f722d722947b9632761eb3668b7d052d4e48ca9441b05155791929c466e29ecdd1375a05571d)
(k 9 16 0xab11165a34c32126b9197f95243c4eb4c4e888a74ff65c653e34c274ff65c65624844de9b1985bb42847ba0c979497216260d2c2d94b39a84458f765a0c977f8998a6bfe7266a055615645a9ca7ab656e661cc40aacffa1b2e1e29ccb19653841a84cb29d032914e27aa740aac83a561ae6f43d16b9699332628fa273f29e1070b8f87b88f85d2e273914e43d6644ca72e517437885587bd2dff3925333252d31062734f50d4e29f3150c368addc50290cf5970f26235cb31ae599524b23e89a348091385a3e779f88329c9fa9ea5c4e72f1bac7414aff6591e1fed72228f4f86b9969908f4cb0c305ae65a3447873335ae65c44b111146865bfd8658aa43fdae3ad1e9f9687130490c2c7fac46b99aa92124e91e7fa7ddab50a5bde3232cb9285a629ea71569896250b2e1e1dc69dac9cd7d4d788ab43c4fd314e84ea7ca952b4dda246d7112c313227ca988bac23d86274f123d3ea55a84e9d650616b3132859114fb2c42c938782a682eb2951e2a4505d6815c90b04ea049187c7566ab19647ad43ac4093e61a951e0658ea440cb5d0ee818ea7423c8b1fd8622c7f244792063aa55994d1031d44bc59b25058ad4ed968a71ae2bd96a919a8129a43ddb0b152131a78819ec3d4a23c53e1eb36695b1d5591f12f2b11146aa49fa2c4688d45ab425d4a5889ea9e9595b4d46c8c13e53d16a52b54e598a565c3d7219a6bad411a58dae932d48d0f0cd2b61eb32468790766a065250d3147c651726983f91ec334c4794e8b2090b1ae479671d32d3c50e9a890c394847a2e664a53146c1c6b94d4a60eb51161d70735c85a3aa91ae9f69ab5e315)))
(br 144
(br 118
(k 7 11 0x55cfc65bdc4a6269bc3c2ad124b98243c95a77195289dc644194e65cdd2b1829fc4d6aff23e43e6e23e539aed34e95608b5a9568925ca57faa48f9119b8d71a6cb4e89ba8429693a0d4b1923e95883a0ad50f7fa7c2adee274529374eb361eb3)
(k 9 14 0x2ae2683846c4dff4122618697136bb83ca42ee0e899ae65c446b8cb7faa4274ffa087fa6cd788a7c43e7e226222a49f21e548f14fd354b25045bc5458883ec1e521563acd77888b5cc44879ae59ca55a41c8121eb921eab1ae18653c9d3383bc49191f41da634d0f5c88d5592747c8fa6c61a670723e83a3441d16ad78c4483a1f2952c541f4ad9b8ad559070b34bc3cd34e856a2dfe274b9196ff20e7fa2d1a2646996a692342ecd383d042d48d838b57fb0e52f51fe426462d4598eeab3fe1e2ccd713345c1de2424559e30b28a20d6a7abfc4f889659363acef0f065c3cff7aa3682041cb418683a2bc67e286f157c1c918b983bfc87ace521154fab4a922a9929444d37514ea8a94a970aa3a86ba2cd2858a29d682ab22a8d13745a8a5289d136a592bc41c4569fcaf83852b5ccb7f87fa0c8b25645b2c41916ad5493d1f43c5069bab44f52578a6d3eb588b3422c1ff1341d16bb2569b937514515d65ca2e0e27c83a2daed35688b266ad04cd52813790710232d1aff458d71294dd2f070d745bfc4c855ace130f3ad5461936569567888b32d1487c559a04e9734130d2e4dd4269c1c2cc8b29d56226b7a2ca75c85ca2c22d3acb116a79bc3c15a5ca2d2e1828b558a730d422b6a930d1aff7a84cca745bfc4ba845d9373fe66172a2a6e9f1559b87f3de56ff84c8c53927659ae9b85ca6e9fa2e0ed30ee4c5434dc46a2d4e29ccb44c22d56b7d0c22d4f37ae9434de130f1aea18f789a6e44c9b1fed72cd32116d799937266ff13f89a6e891337fa6d8649cf73fd0f53bc54b1d))
(br 149
(k 9 17 0x5aa0aeb3dc88909768eb2960a4445a94b4d42e2ad30d331622829058091f07d82c9d969d16a5298a2d483a5c7b90b8fa02d3569013142162d8f2d325e4ecb4e849d6aeb16af709d2949124d011125696a52c2e4e295eed3478f725c4251552b4c49d3a1f50952c1503451d6425ee52c4192e45cfceb1d62d846abd062748d1f4814bc9e0ab906ba2e7e425a6082ae5063d45c94b0565a5c1fca6c2d4a8383d49ec14c5849ac7a98b0b609cc888f514b2585b4e4f371964dd2e4451d26e9784880c744bc44414cd458fe4bc267e105a5882d2d5e294c539a0c3b4b55296c9793861a94cd19ab51864e860a4c7f27f5b4695b5ac15d65043168276c25191195288362c75eeff05cc54ab19a61a5e7e04ba74c382c1c5087f3149d82cddd613aa1182186a53f83f96c08b4127dd66f4ec14669ea82a5e4e05cc7556c521242c9fa9f1d42556cd0ea3365a8cbb5eeb30f79184454b1d3d44694b1569899c7c46a3aa0c9e0a44488ad44b622ed11934cb1a68ab14ad311eb5888b934ddb15b09014644050b47ad42bd97050978e88f82852b2c7720a7694a8f85b4c5060215e52b2c5289d5c91ed382c7c2e60a5a8f54550515a52c75a707a293f34c11f116bccc8ea0aeb145295da9290b7a9254453f2232d5a849cb49d8290124b110972963a92c2da7279b825e22cd097669234654b1d3b476a4ef50d64184593aeb65c15fea9)
(k 9 15 0x2b437ae482942449ea56bfc619377a95a34d731f142568c31ea76b4cbb0ed4494aab8f9dc7a9da1868aa4a1de3aa51258888d1d63acd0eeed24a76bd5720a296b3766c44469331d3b55a8316a789063d51d699760f13fd87053b43ae6e7fc754234ca322a5063a829da8320aeb029cce2a20b0b3de3a8b5cc1c359132d51622a8d22a528cb1d5590f0a53d63b0b05120a6d11aa59d857a355629ea0c148ebd482bb6171f105456161ea6b4688d53d418ec1da641476ab4438fab55da3c7aa4a1fe55ad466c9469956ed88883aca754944049bc45566988f116651dc8978a947fbd63a1a6b90898e91aab1860d68d459115688b5abc62ad70cd23a5699aeb8385691d6692d76c4c495096698b237b8653d4ad28462861c552552bc64e2e436a7a4590922e3aa52b43c53e14a6d252ad8588b172790f28130423cb93ca463ac52820a7bdd03254263a76b361e23a30d093ab346698619626ed0ed66c5420d1383a46f515a5293776a8425a9294f505258e9db137baac252758479fe4ec352837c9cd74e915252282eb8ea2a6f13e27cc33f91d30dd620c4e9466f85c9d8b051160da94b0d1511361c9449d0b3dd871d5295a2171d4442750289840a76232523a21689c75861d624655a6def1192a959a504c313a61a4aeb12588bdc3490742d02444c342d4a8b62bc4a08978489d4dd29769414750b0a52e63aab2b6504adc75d63ae17371d614a759fe3a85ca485929aea822949b3ae4af162885840b16b71d1292223fbc5d6445411ef1d55c94858a555c244de162a49d24556ed66c3e7eb3))))))))
(br 107
(br 94
(br 130
(k 9 13 0x4749ac8c498ff2b1fe9bc647fa6e4053748d1346cb455852ec32b84abc4b846936974788b25d3a26c405114fa2dfe23a8d23eaf22d5626c46a6a4d925512de44d56af09b27cd63fa2e133f0af2da162ccb79ec89cad3a48c479661ad2b4fcfe6e0f68589fa124917e569707b9fa0e29d66af5cc9c9389f9f93d11d37c9ca79b892abc858af27e6b094fc4f94f275c89291a91cfd56eb0b6558b330c9f10a55a6c4453e5595e8da88af27c578fe1fd3eb39384fa2d2513e92c9e56214619234f8919f4854d884c8d1b511022add6204d152c2e9226c7fa9caf23c3f93223ca7428e23452a9f246346129d93f3ad168d0715793656d371d6609c53e294c16194715e4fc9ca89172f599bc4491a27e673ad0a458a3bad5eab9ac6c5ca6e274af9062132b4bae4859d7379381bd4f3d0c14f8c10fea56186f59cde3629d3513e08da8d3d4f3d919351064dd045384e9073d4dd463e1c448d3e27d673708d918be27cff1be764dd16a713e295094e91e48dfe838c86f0b691859a474f47cdf1b0a54f90b1a27f5981fd66d12ecdc41ae64b03)
(br 85
(k 9 15 0x10940484a228d1fe8589fa3e9ba473316d29642f71de2a6ab1b8892b48c4ae829bc2cef848f71fe8b267552da224b184ad4888f76188f3bc9cabe16a58cbb427cc37f847dd7418593f2bc5062e8fa4733045cfe2616b3f8fbac91bde0223e44e7eeb11f75cccf7152214812349566c6c295ee8dcde221a28d23645d1b25d1e46ceb8991346e7f4107322d1275847c2c8d4bcdc3fc9f46c8e123fc3ac25332bc5495e45c6c2cc71b6a1229d4a89bde33350ef1bc7ba4c486667bbfe6e4249fa33339189fdbcab90ba79df1b27e77c8c85a3222c977f93327f0991d950a3fc9fbac8588d26dff3311154a161d5df1baa84bcfcaf0a79bbdc9f95e5f13f759417b8893dc9fbad524fc37986f726e77c252e75093408ea5055542917424d146b343fd41446d2989d69fa2e6a1dea734419c6f23d55549df3715e445ef1952c7429f0b52a7e13e77c8c549369fa3e4799c9b90ba7a7e8b8d87126c44632a557868c2ca91418fa7e9b75880a22b52830b24642d1ea92369f93f91a6c919664454b197bc948c8a9234719a8694747792a224957bc8c11a54ccd17312324cd212c63a977f8b3224971234aa4a9b0954d4c23ac97589a28d0a0c4d2eef84845cfd351498da3e3fe7e9b16a24689c248b9a89ac2466ad48b9fa344fd12a915e8dbbe020ef45d5e45a2445cfc22d2a3ad1b5d0d11d7350eb38ad51acd136227352672b2024252a89cfd1a4ac8ecfdde970c31d4b544aa6232d)
(k 9 15 0x2e4ff46c84a067ba36405173449ac25d6731014266aa7088bbe364243a9ef1d7fa6c3de6e7fa5a3bd1daa84f94f1b48c61aa446d3ec109f60a2c60abe6a22c14e2953f3709f52bfd162948494a9d92c0c52859c94a54eabd07192127689acaceb9b899a131d3b429e0227c8d84cd57252c0d246cd612266758ea6dfe4dcff26e7faaa1a29d4dc4852b7bbfd4aed1ee296f711624e97099b83ad2c9b2564dd1329e968b7fcd6320b713135254759fa571120222ced1df093a9011df094aa748984accb11aa9114a8952b48f11142566659acdc7692a4751944d861069f26aa9458ef202779d458a22954dbfe5a9725a13f89cd52d80a3225a4666693a569724e8c88d2c49f1ee5a5b8890909693c842424bdb60e808469de39dbc959de971672784cb44d8695989b5281eceba3c2485a95061c481a6cdf254e9274250324aeb11a318eb2ba2c4444b9830942e4e4ec9da17198188cc0c60c250b27f1145a7c222a5459194450925a0ff099a9952e222a52169747b0c3f885a2d4a22d3212f9ac250b4b83450642d16344ff254eace6e1de9f26c44d3d908959df414844851259cf6123bd3f23277cf622ed2262963213744a9c9b27e4fe7b210ea4dc53d2d16c11362548d4fb461227c89a325b1125289f59cde233512116691bbe021664fc9ca91374fb36232d1353d89f26dd626d013454a14a9f15e1ed3e3fd2c4fcdc84a026f5983facc77a7e9b14e9f8fe7ba7e47258d90308d9a92144488cd4444fa41cb4539ef194fa2c4652e95a362428ba9b2d242809833512e224a59ac4516c31099a9233dc8d9ef358c890a22972471b12ef72233f96a6dfeb5)))
(br 102
(k 9 15 0x7322eeb109275663b5721324fabc4e93eb396a5c216f7598424f79acdcaf26ab922a57a348d95e495155cbb53e20eaf4c88dacc1ee8da7c7bc749291b8ec2d673752a8449488cd40a68b9aa35724d49524a9aa7c116959a9214ae4a24c9aa2e2ea55791d0b92564b112221fc81a227b22e9aa229f92845c448bc063aa559bc47585f5195e083889d683a2c88a4675a0e95949111d6a31de1bd3657c6c41c91c452a81ca4e641c9a895a0c249bc451e1163da8dfe40c4dc942562227e9b81cd5e222c5093693a16b334497888ace17371363bc6f5995f1b12122546ff0f63451a8f03f9a5664d84dc0e6af15286f3fc80a13231e2425a3351d64264627b217f9212370913d90bfc81bc66a99101479fe78a940f2368bb09237155084592a41bfe42ed27a7f8eb5c8b31728dbacb62e4ff41893a56b94b841bfc2b95b2dc6e5a4f420d5246ae64649c9b11b3d1724acd5e20db3d344399fc96aa47b88ba691bad91b22e7f3529a46e6b0b9bc453eb509f9ee222ccd18e8444d29527eb33448da56899a27b116599a31d9a859c048d89f91c24599a22d47ba147ba369fa547b9d53f114d84bbb47fa2c7889788ad48aabc14612256228a91b1d647d1b9fc451512f099aa7c57857cd4b527b153d4be528f575c5c8987b2469784841cf52d88b451a1239fc448a8b526e969d6229f22a22b234b6228d0977fa020ea32a5c92bacb388d049fa2a4b888c54a55786f59c75524d49aa7c9aa42af1668f8f74fcdc11798c6cf73ad3e3ae3e2429757d0616ab)
(br 90
(br 118
(k 8 13 0x579ff6718cab15f17115479564bcac4854a8b10b7b890bdd4a55acc90a2225e972c4ab849feef0e64fd562849b28dfe26cf51114593f4249b9ff2d4bcad2a49c3fc6c465094ba2b351fe8a92e52c853e22222e2a14b217b844c467eab22a52a7f1b08ca26a390bfd52216ab25255cfc8c95644e52f72424fcce1253f458ff1b59b0c97a7e2ae2e4245888f619572b45d2a45484a844b4da2551b8a88f52cac9fa5b2122a52c5d3e14a8ac2cac88f52c45521a44ae2b5926e4f636a527a5055646c95aae2b0977b4c41d66167350af4ad3f27828a113e599df41848778b32a586257594fa862a0ab4a9274fcac4f93d46c5c09f3ad067e23c4fa2e56a923693bbe22b9)
(br 130
(k 9 14 0xd34b47f95e23c88abd960967326da6b111623da64fd2711e7fcb52ec323642d5e2c5a6ab0f193a364dcac9fe956092742c7fa228d5c888a3c4e9f460a46952224f54b1b698809e23c4acc6d431527e972944f6362da4ac6dfec11561851ed30af3ad3d2e8958d6971cc8da568b46ae66a9f08da4e3fb0de224e9fa7d3a4fd5612f2713f428c327e4f3d27572b31724e982789351b4a10dac13c4f61b4f13051a306163c4ff23c9d34d3225c3e93a7fa6c3fd4e24652c7c7f2529ebfd366d588b309bcf51e21c971fd663fd2a5d1723052a8d11643936479291fe49d1f4d11147cf4a23c49ba4e85a3eb26d26e34e7e7f8974552a27e9b25c46d3647a94da7d6189b9cc35a168f23eff3c49e8e62831f7f88d4eb042549b249114783d907274f53ad308fd76561f48d9eae53f032160f646bfe0625e23cf73d14e47a363624a9a9ed2f2da46c8b9aa35e240d3746c4b90346d27889270fb1b52a3c8189fc0d1b4dbfd6249c1a6a593a3c9ebfc1a73d20839c8c3e91aa5a4c6c9383ecf636f14f89192e8d27ef111b1b08b23e9f97c9746cb556d1)
(br 150
(k 8 12 0x61acc68952848d13d877b44d21a49b95b8d9f48491b12eb7aacd24dc91c6cfad14f89f254a912e5993e49d2a6961c4484a468d9fe15b609ff099a8d1426222134140511222d155860a2244656951fe0ff60c266a88a7c88aa5868d0919cd2784a0e09b23cdaef07b5591e39a7ca98890109749e830922e15dde25e1311658971093fd119f92783a544ba0e9f12e83aa4446523dd568dacd869920e8484bc9e227f92734e2e222d34f89f23c970fa91a0f171567f9a73f54894c1c25e6e1cc9755c244691e4fd3617d561f53e4bc45a2b1)
(k 9 15 0x40cab08b2a4952e89512a54cfcb3618ab2e43ebc43e9d442556788aecad3d5c9753f111e29b9a61b5232228193784ace7a4ea64689293c60640c68c24688f136c467e21227e06d325255a7a40d3ad191ac49589f24e5c9b477ac45cc861626b3d8093511e8d97230e526d29b210c39ec044e820d3e9d69ac44d52911e4dd3586f181830cdaf10b923cda3c4faa90b969830d527d1b5e35d232919219b8b92433781cf6224445588f36d3423e073d08f85881a8c48e069b58a75a2a51861ec69923779a50b24e9a94d4f64623655cfc3ecf5a69f12e4f9161f55269b0e2204aa7d830913d809e2b911681ca4255e23ea1212a54aac9ea469f5cc451a2a469a0e951a627ed381a36789b48d14b48c9fb4e3648d03949e27d5888b2cc4598669a3c4069627ca5a2d8216260c0d1169c6c11aa988aac909824055225c3e921404da8b77835a2c9a93ec14689f2a45192eef22260a364614e8b3bc83a5677b04438ef4fd172125611ea93be9a27e8b3be7b1169ae44f89f5489aa2d1a07d548ff3f46c3695d5347f3e84d1f51a8b61bc54b1507fa7c61a092968850c24819a65593a7fc848b845b4cff9089d30c9fb4e07294c90306d0db2981b4cc118669c840ab23e969bc2e4a46d070f6469a70315647c2e52d15289d24e535238a92392861c0e529523292aa48da4e26e062942e93b03929274952384b4562f5))))
(br 97
(br 118
(k 8 14 0x137698ff8ca94508b1284479fe49e6e5890b5ca5c4fd164b52eab02faad62d395a5434c8b21469a7f155591b236d311b3fe3246da7215290922aab12e22c979ac15729f0ab13f42916a18d842a84ab7b93f2324261737156b12e52eb309fa2c88a26a3216d322697558448d39faac42dee21636b35084c50a46e0a8d284ab051cfe2282b4c27f2b9b84451396a55567fa5d6244d1142c3394645a3646c4592e42bfdef1910a46e4f050814f9564789fc6e0a4f447d1c478854fcdc4188f92a6f3f88b4d4ad111d3d5fe13f7abfc22dfe4761737508f725c46c6c8394a3dd2eff8c93f23627def0b1374b67f1127f1527e1ea752552e2571952bfd5611f55897295154fc2c2966e8f8ab0ef1b9fc45a6a9)
(k 9 14 0x12946d0315245a568b93e256b98389fa2c9f8888d4f49fca44b94f47ae606d31a61fc3fa2c22e0ed31a625711459769a2575d12b4f84bcfcd35489f9aca7ccc959fd174d3e87f2a44fcd63fa2c2574d3ea7d1af109f7b92e29e44a5668c2d163448d08d338f737aa556183271567fbde3214b49d3e599e4152ff4bcfc549174d4d15194b4dcff1b2268d854913469ac4dc837f9fe7e22f01136575529a877a1bfe668b0ff44d524dc2da6e9f2ce6a44ca6a249b90bdde217278a2e8b1361f483116b94b890ae4f137aa422e6e9fa0e23e16d121642e3627f1178a7da71d2221824bae66a11f7fb0425c29e526d7fac48a98247d2eb98184b9833515617d6311055cfcc18da06ff68850c0c5cb4c25d73271a2598ff589b440c9fc6eda1ff43848c122c58a5d728d13f45606689f42c6561fd662c49f92e34c978faada32d4a88b49d1b15960b4c3c52e45a360fef1698b949c93a56f10de28c8b1fd1b1b9aa7c3fa4e53d3f22c7f8dacc4767e25634e168f23af19383c66e8d2b2a4c743fa4e42cf636d113da7a564e54d4f64e1729296c8db4e7e46c9abfc4bae63e18c3ec648fa348d9fca691b0b9bc0d4b051298388eaa5fe152ff1164d48d848a52a48d8189ac6c5291b0385cdd42284a92c44b9fe8d899a6e6725e06a522e29a50902a52c60640d1b2064bbfd528d8c8468a98ebfc4b519485fe97117485337fa8c8e88ecad1714a295533546c6d5628d0926e479ff3f0c14f93f59846d450b11b3568c6c42e6e0ff3d23636284b1236a527a36b063f038291b20aab26445556a10a340b049a8d141e3aa911e27e360fe4f50ad18292183a2a28f3d0813f93e47cdd2981a95a6f5))
(br 92
(k 9 15 0x3c53e2ba429094bbbd5625c4e6168b1de1ef4f2432b54aac598a97b9464bc8c599334588b93f9aa2d1a25ca30faf727e9992b7ba2d52f120e08f95c4507549de8bb4d4b1d13e3bd561529f09f88a344fac5e225446a2c25dde4aac5a640c5393eeb28c77855bbd4e971162cc9f9388ba9e4fa2d1a474368fa9f54bc4549de92890a2278aa5033bcfa2ac58a3aa38b849c0c49c1d0b4589ebbc22d5a1ae9f0353b4d4b151a63acd3499164b8cb34c3ea4d5e558939c50b0973ae82304973ae1229f151ad0b45a345283ae127325c84abc25f3d53d2b8aa2d1b354f87594645a949fa4e25c6f85a756608b319a6a713e42c9eb4d4a7d0b124a9f9389f859a69d12e08aa4e569ea7e1211542e569f4594e8d81c142cca58ea4a1deb34d61214b331531b152f70ef5292a9aa5c4d52e4ae165988dacd52474af27e5992f0977d0556152ab13e559cc24aab54bdc3bca955a8c9a91145552455de9791842d2e8d832ebe97938750934ba366a9f26a85ace0aed)
(k 9 17 0x992c67b0509f12eb1919569d0a110b45952ab3c63a4fc4a4f13fc9c42e6e78c0c978fe4f87f3795649e3b1b82a949493a8d83aa752e22c97559e2ad25a2ae7e232970fe8393785a85ee0c242c4f8fe9fc150a54a8454aae36ed075cad2a2adea12aab7683c53f0522e77bb53a3b452d27409df290813bd2176a7477952ab22e4a6424cc94c9c49d3b4aeab1588b4c455274a657055284b49cf515e4dcab7bbb4559271230e3274fc0e0a2bc2ae16f776a7422caf8c88aa4eaf828f73b5059b9054e956a559878bacf71ee3fe5a5495e22a7f1da8aa3c4a62aaf09d3b4feb315e9f5082cd3a7589557c15e22ccaf558848eb2960a2be2a9526e78a7da72b1152ad5e3d5d645491a2a13e9d52bb5a717099a9515578ed4251569bbc212699f48d11e529e27fa1447ca53ad233e92384a760a24a8ca7448dfe8d7ac0d62cb03a88d9a92785cdc4689aa149ac2da71b149345351ef37468854d52eff4f8d31fe8c9a653a7c4cd278c88169c5c4088d25c83b4d3a1fc8b234977fb454a4251d09569ac414ed34aca477840bbe3211a8b11746a05a64644f94ed38da962a34c34e364e9ff1d23a8583452eff91903206ff8c90321681a7429e071b69a948182566f0929d2eb17a91525ab1116848528da46c6c968da4251aff9aa7c4a81c4de9f13f3f4eacc0ff4de328da16a54584693a9f8491b3fc950da7fa9427ad34fa754f032364a91b469372527fc0c36a3b1b52b460ac1))))))
(br 105
(br 119
(br 106
(k 8 13 0x4654b0f40c4d90f1524e53d478a93b1033d5284ce3a8ba5d1580abc1f453c941b52753c648c88f29c39a7e4ea127a818cb29e4f21528a54545162b0128293c1d5eb515a48d07539078e8910e693a2a54a0f31529410f70724e49cf68388d8ac055ec526224ca72967a25e064f4a089b22d6b458389323caf14aa7093116a756e43078e8b553c29e630f0a5cccf64cc99a9e4c696a7458b52565654d99da5370729e25d6211a81b08871f4438e28d98bee2a15a2628d0f6ad9a897a6c7c93c5c2067b1b0974693b56a8a9e93345e9b212422366a45d2311b35458a38af29e6a8d2c95911b35534da10e53d3d031512642a4e49d1e1ec3ea043ea4d5e276812ad4e484631b449a2c50916814bc7602b9)
(br 118
(k 8 11 0x111262bb3042ad156091546d629b10f5dc744a64e46c5dc9e325354718329183318a849d832910f150a79da4f2181858c65290c17d977274761e13f270a7588a723c9f93ad429e3613ea72b64ebb88a9429aa593894c9e2a2d62e2531514ea52d61e2b456a948fa762748ca964ecb08fa366d9da4eb588abc4dcab5891b49c2ae8e939ec97a4e9725e559278da95764dc8f26e2163647a4ca0aac88963150655892b888a29ccab90a956a13f2b14a29445d5a734fcdc5393d2b4a126d3f1b2564d6364b61e1cca58baad8309)
(k 9 15 0xa2929508a2a26225888d9f42068a55d3455a373d0a794a37275d93d2367d252938ab84a3582050a9e5e25c873d88b25c87589b4609428884865e79256a1a69627d08bd8d2e5390e3eca712ecb938972224be9a73848c12c445a9e9e8d5c89d12e93a2eaf1074d9275088d891a29cc812ad4ebb13784a0e1279ea562848b9bc252e4ed3d4442ac909be7a4dc3c879762464b45c1d4eb98ea944253249c93c444a64f215292758858c2455a364a439a9c9f93a95822349a909a694e1169729e220f246a9e42a51165352eb15c90746cb12ac948a78d956a51094b8a745e2a2ec8522aa721222e2a9758884a5d2112e4ed4f1152ae63aad08a91b11268aad83099a846a2b0909ec2493d162a9f8884451283a2aaf17683823e96a3c462b094c9231494f61255c556210968cbc508a6c25a21a34523c9d88a7c8d903107274eac427e4e888878d95623d3d1627da2890cbc88a35731552ad4046c9d1740c555e304344c18dcd61223649e8aaf26e9894b5162b09889231ec8dc563a22244453c551ab90ee8b8a7c3d4e57c744b51256a3a4c49ab048bc551b09558889ed0714e444f643e0f1d26e4563651d3755c253208981cc487b44a69274684fc9d8221e8798c544f582145256889e8439451b3127a27d5a2ac9f46b043f93721c9e39a4ed19ac24aa891c1d2727e8da4e873d8368fb3447b554f90349c68a761b4d184cf49393d84c551b1120e42507488a72a507988459570f24e41d274dce70968834553372130715e4fc9c8da4e1ce76a788c754ac5)))
(br 79
(br 139
(k 8 11 0x12b2b3b447e6ad50af558c32be56c51092134b18616aed848c38ec2e6e3ad37093a958af11ee84b5656830a5928a58a862b04a58e9090a560c74c39b84dd831d1ab094590930d5675a9c22a40b155e45414978b162a3164a4546a93b3d1cd4f2752827b119f8f18ab143c64a0fe53bc62aa50914c66a0fe53c554ad561bec628af15ec55585295eed15e4954a8eb153a14e91102a5087849d6284408db1952ac4426de8fabdaacb)
(k 9 15 0x7742c46c9d5a8455033509ac550b78a958a14ac50959ac6d76fb18a3b54a4853a3144d58b1578852c25156ab2c2d5d64ad21095355761e3054458b3f3acee274d525685a36274f141840c148d9e335236ed7dcfcac9da28a78a566a3c506355971518a14d2a3c481239063b49d35596a5938d51aac314a485da6ab2d2e1f6c349ceb176455364551b619d6454f11e31152914618fb52cdc46e0af50c12963618252cee4e14b273ae22d11da4d44ed354a356023ac5a9e2a588c8417c2fb14c130d5630c82bd4a55d8a5659053b476cc4f51e2a54dc0d4f1f19619675a9da20f59ea629ca42a7a9c24268a9deacb0eb6887ab14ee474273234c5a290bd4eb53c7d5613f7ac7c2ee42fb20a234a58e8f5294c12d642a78d8eb2bca53ec14b2765c0c0997a94abb538a524eaf65c85aa0d57aa3a34622c52d4768d1242ed7ab0476a3a4f51914247bd4d15a91d3559623288a4b0308f29e3ad162a966f0f0ab91a2287884bb423268a3d4ab515b8488b3454a212ab53844983092323c64a84892c2da2a541b1426a68c2d06c39b868a9427683529ec1dd86ab0469aa4954a34622c5988ab355860a562983358ea6c40468c456aeb8f84d94b0923a26e12ed0ab8490146460c75094d9254254ac5085c9519529d623c9b84ad656f7))
(br 87
(k 9 15 0x4191b3ed1d53894c7596a514a11d859d7075091f1d7070be50cad724248ea12a53ad96d50ab3b8eb4acfb418fb20eeb5388ea94eb65b14454ed27ea57d8528a3badaacb22a7694afb878c30779f9d68aa648a9563d586ed24e5150b4b90f75b5465986a58f84b652c30f25c8bb61b560e4547da94829ea449d6770d55c8f5142d561a5c4c9621ddaa30d12196d54b8cb30ca6ac62a3c4495053ea362851e6ab0c1f68a6ab2d4b27162569050c32f8b950c54a0986d5a68a2ac4c33565b0795878bac78a945898b2d4944c861a048394e65a84a7bc54a2ac83ca4839f665a9563150eb8f9099585364aa5424eb659091872d83b542c5f665bb62e950446cea56591522a23c829da7785cfdf642c8920a42daa971064789965c544191e35596a5958eb222a6911758529728d8ad9c254ed235566a9d6771ea769aa52c844c962415156a895314d5618414c3419f6c520acb52cac4d82ba3c83938832e52e4750118b1108e1be9e1254eb14952e4ba156c344c14ef3f8f8b90eb3b8eb538a71dd96d508d9253b5aa778f9f73f878a0a3f054443c58643dab2d1626194f6ac544c8d561c748e8a70735151da0ae4469424b52ac36ac845c8f1142d561cae0e0eb83b5455883528a720e7720daac512b41daab914a14f46c54eb6ab2e2ea9)
(br 83
(br 139
(k 8 14 0x2642ba818c91aa52224087f52b0c848a7a35727591f53c8c9e32f5291b0fea53ad87351325a878b147dae4b10f13fb0d4b250c54c8b946822d72ad58888a34816194d107a5a3665cbc5a9113c481629070a13c51640d3d728d10753cadb193d116359974f43853d16b9a6ac48f8aba7b0d4b150ab0ab8aae55a08d459d6ab10740b0d8a21287cf429aa7a6ecb87c64a5c1c3161e65840b14a5ae60e173090e69cc3c52d0f5cc54f1a7a2ca787f1ce6e838eb32e1ed152c7421335454979624dd3d8ea95820a59bc256aed123849d613d8ca2c875291d20e8ac24838a5c1cfe8f8b59033787bac0d2f1458f129a9e93b1940a958a22a9ac2406fa6c6552eb5a87da1e2c7152c43ea869ea511aa90ee454a5a7884d351d8390749c80d3c43e42eb9ea05721fc7da53350fe3acfb2fa043f87f40a9586d5)
(k 9 13 0x22a75b14bb4c91b22a44aed871f0f54746196a3f916d5838812e4d50c31728b5292922dea1765ca2e3a14d4aaec52d720a2a55da2dab079782ee0ed51da6ab0c6a8979aabb3054a282f520ed53b586958f8f5474990ab5a982ed1766093711d5ccbd16a51095a84394a9522d76234282eb9ba2d72d587c8411aa547852b1612474eb30c65863b3a942363a52855ccd1b61855ccd1b7ac163e23521187050a5315d6242a545c760e23a7aaec838a4c75d6c504ea6ccb22e5e09d45b151a0c657516c53063aa51251d73d5aac44161218223647417a9253d5d631445c8cc118aeb2963aab87b4453d2f52892a95194458a2ad4f0b52c64ecb7685064698aacb91573724e4552752846aadeacb8785db0c14abb52e5f150bb4c8b94a54af58383d536c51367aaec7688d5c9051825cd042fa35eaab1365cac40fe4e5c8f513698cf431ae65e20c6b18d621ac9b32cab46a9420aa50a5629748d12a5291aed558a6c157645446bd4a7c14454c11d936ed8db0e3f03))
(k 9 16 0x14a1eaa54a852a55aa212d5819a22b4950e64e91d408f54152a1024ec75a2a56084a9e2a934454bd417d02788f5475424151d68929253154152aa501774d90a554a17482a32536422425d1be5a9523a9b54b558622ea50be45854caca59f62a5864bd172140c418a5cbca63ec95d7d4b2fc5d4b1511a40c8ec854af50c3a68c34fd5305127a681bece2f9434d1335067e14c9b97a2e421d7214253d474378459422fd353d40c562e4552f1871f8185069b2115b1522ea09171d54b55720992356a4554ac320a7aa3a2230508d5cc545cc754a1318aa3ab92d42e50243aedaa1aa8eae46aad656a90a56185aa94b91115a8b94454ac38a8a50b59494ac37a84ad2f4a62ab922a4d96a27a6b52b0c2e6525364ebb6ac0c5a88ebd57613349e0a4e5278ea9586d147c1c42d868790346416b2968c3d36344a93142e45a952c390b560e2125c91952c5c5a884ad5a22d62e81cbd9620ed12ac14b033458a083b5613035aa6c6a9031dad158956cb05aa54d140e3ec33f832d1623e4da0e95ae552a509b29509819a242d1f619091a2a565bb447c4b51d54c1d8647c8fc5c30d41838819e88b5068b211074ae5f09041ebf2145845c1d531d5cb552e0eb47426ceb92837902eb1ee3ad55489a911929118eaa492b454a11d54a6c4591d54a948ebad56c504dc748ecac92c0d4a13655c744761680a132b24b036aae42e452c2d0146492a6b11549112227b42da22e41ed0b68a22a581ad51ef7)))))
(br 97
(br 123
(br 120
(k 8 13 0x9f22e54c4c2ae9e8c91b4fa9c44e7e90a6c2269bcfc8bd3cfe26a6557925465374facc4fe2632e06534529fd524f85793e9929566b525a2a4a715e4facc98a366a1661b64a14e8d8ccd54a53459cb441e7b0305b20cab92855aa65b3f06344a7e1126925a40a456616c36a0c8d52cd622c50509128b1de2e26ccb8188326d256881fc9f48c444951d4d50a4f91d4d54227d8a8109b92a6e4d55e49c55c5d1313588a17373fa9566cd12e18b3d4b60e286899fc486864fe26974d91114b1d12e465434dd4b355384766e46c96c4d367f26a4d532af085a325f4082fa066a5a91d1fd0a971074f4444b73742a7d66bd1032870b4d856d378ea42ff23655c5d4e13185c85036589b14b1703bcfe5a4fe3aa92f62614e262a2a7a6f4dc860ed5)
(br 140
(k 8 11 0x2cc7faa42bd5644c20696a70ee53b2dff170b35793e167293fd2109f8891146cd65ab514a2052d0a740c75fe1374fc4606042bfd4e8d6886913e27e6e2969f7fa0c224698894a224b33aca540aac40c98a7e6e44e3629d0314a9f345fe8d9ab144f89a93f3713660bfd1a44c9b2cc14a671ff1742a9d561094766b3713e29c4aacd5e1114a8be9b8fd141de265391350d36ff4baf45a89721484ad5662057a2cc46d5f131124bbfd522271b1334de122be26ab05ad35129895b4b865d354aff9089722c2facc85a7c5994b2914a59c6c20d4a1ec8b23e9b4bbfda2ed)
(br 150
(k 8 12 0x4d49fa0e44d1b59bb475a2683b543a9091ff134a8951fea911132889a229540acd9a1fe9b1360ff37599942c55b89937839375990744cff4da557a4242849b2a643076aa5c5984ac4d5213f22553136a9134d44a997171139a952b3669131139fa6c44cfeb35e9172233f27e1533f0ff1744c4c226813f93eb362aac0952a67f1147d062ac3fcd52ae7e890ca55a5e2615245c844bc5d962273f2228f93f89a5d364fc6ac860e4442549988ca42e9da53d3788c6c3b5113f9374faad66b5)
(k 9 15 0x514539668f897224c12ce27351372517a26a81c7d134684fc7c5e87559c4c8fc0d36167251314867f1385881a7f1f04b9671d9aa4b1354bb412f134a84baa59623e974d84da7c929527f59b34539962f44489b9fc0e3e2a454a2626d50eb9a91f44e7e10f133ae2e0ff1746c224ff1359b1453966a283b8caa9528474feb36683b966852948d13f27e228ec2c8ea42a97684fd12bd1670b0b381aa64a0974a91253af4469532129a4952165c0daa20c4b94a47cff759dc548c129606cb103528791d64ba357aa70a566880a257a0f2bd3353eb39a90329c47e069f9dc3bbac41821e22a927e6a81a244264a8e93f8888913d92a3a19e22854facd8a13d4fcd4928a52ce6acd11390884a7c9723a55cfc475094fb04474be4753eb39a8d140e4aed23a25c9f9a907818a53ac8ec1e42d550cdc1fe89a0f216a9032ccbd4867a49c93a3711207291134d8ff9ec85da10665936ff1214db5446d6665a0219a75c4475c063e25cc11528913f53cfeb389aae6a40c4fae481b544d9671b27a0fe9b5e91b44ceb2cd9aab929250fe2bc9744cd488a0625e2ecb2128887f46e6a226ed9491b2362234f559fc9f92ace9622c9aa7ea90d630597030ed444beb32122cd03889039482ce7a44bb6422cc8324288a24659673d9aa5c65832a567e12144aa51612ecb8189293f8899494a4a48494cd622ab599fc849358888323655ace7a83a7e6eb5))))
(br 127
(br 75
(br 77
(k 7 10 0x8b17a6891f90d5c47d7a4751f689110a9829c48ebd656116b51075e9aaf117a5aa3e2d4bd83cb6433312b8297a3d626294d50f1a6af4f58e92d44c7a97afb12d7a8b692b2d5e8316a8b68bd2bcb45cb556b0790cfc828f190a3223282b063f03)
(k 9 15 0x2f4cd0c1529f4329eab92965748b8c76393884d2c60a12416c7273a883cb495c259a951a249d3f23f2d4a8bd346a21174fe6a4264e9566825b35b1a4f1f5085dd44414eda899ad10f6468968fb2ee9b2766a542ec90a54d1939178ca860e530b12e5163ad1a1ab218c85da2c286969fb4416a55cfe6a8c88b2ac9faee5a95899354845e9822568ba329596d2c3d62e25683cb6224d6433f7d97c404b925a95152ab17a66bae561c51914b2727e2233f96aa5f63ac3b5523d455b34ed0a990a232d223054a8bd3b4f5117055ccae662ad2b22e21349938529623b553499f93f1da66c9da2fb3f8819ecb188d2a6663b606ab06aa0a9ad8e4efb0b1cd4d59b828a9557b56322f65aeb8f9dc16a5ec25f6998bd8f845e96fb16a571eb331f64b5d71f9a8414ed2f5f695c9c4ad2a6897a2bd2c0af4ab563eeb8c89f116b9344e24b509048cfd4a4245b4f59fcb5621dab168beceb3f9372964b533959079f9ec9a9da8292da5a7efb3ac4fe6e254ed2233729a96c1e668b54a0c9b9a22ed7a44d1717b1d23eeb21282a0647da27b2568f8fb5e8ed156f5415a351468336232b44c75a071f27e819d7372969ba262d43d5025e9fc5e9a27a8a68d5591f4ddd64fdf7179a84b5054acac3ca5aeb2ec23e635e9a24b5018bbee4e28f2d49ceb0956a94b7ac5c15e9645ec652d5645976bd20a768bb5eb442d4e28f8eb9bc0e328f1ea356422eda21031924e90bed7a24299aac49d7a3b4f590bec485aa23af14157aeb3b82334b3ac52e4293bee6abd1e22a632465f6d511a52df699bd62e545193ac2a3417aa3282c7e06a7))
(br 83
(k 9 13 0xc529eadc6ca5a8c40c42b458a2a5aaeb23675abc152d5315d683232688bb14a8c95119d1b037a8bb11d68bac94a228cc0d8a13f1b40dda18b031219a88d8ebac40ccf195eaac8d909938ed1ea8d54927236d53d62e2649aa945195e8d176939822bd52ed9082973557977210899e8338e6899ac6c6a9da294899ac9d7afb0eb49d1b4f833bad1b68842bac49ecea5068a15d61277dc853752cd57a40c83a22bd102528349023ca957a294af3ac3395f1113775c647dc6d1b3562846c651d08d54c8415ea53ac7d9d74d46c5c83907475d6bd6abc449d1b3ad3e3ac8d94a1bc99aad8275cd57a4cc305965dc9c468de55c6da22374f0a89bcaba685ed45831f18275cde07050eb2ed3e1e29399c736891b11aa92365db444689a88da8a4f1f4669b038284fa2f1b07d2948d33852d1afb57c843991933c0dea2bd1b1468d95e4f449d0254c75d71711b399461ed5e4f51d75c85aa49c2ee4ed11f633946579195d8d5304a593c8449e0a9bc0ddaa1)
(br 87
(k 8 15 0x12b20d525ed1c9585294266cad0613552b14a911e41af44854d5288ca434d448bd41582957d88ca9482b04449194154aa914a3b43fc15829f65c9c46c4cc5ec85124654a60aac0f2bd96a32eb8f85eb044868f3f8994749c93c85963ac8da974720d050fe2f4cda3bc447e0a7a9aa20d9aa10f512a60912bd3368eab95827e52b14ed334fe254bd28a334a1a6a94c18fc9df67703d5434b8991f0eb6aa8445ad5962949699a7aa548fb142f51223af152a3c1de423065acb5584696a4754d6297a8912149e324d51d78a94464f1286561432d4663eeb4182966abd12d448f14f54ac50adcd5120ff214441fe433552b343049ea953f9094b4fe5af57dc5c75976484a90f195b14459d695378336672b11a415528b23254bad0627293c7c39aedf707)
(k 9 15 0x22c7f20e9bbac41d6a528a53f94d75c9c50847dd6c5558284f166cd426aeb9bc74518f13fd34f55292720e2ad4aa316a7f232a68ab296a6ad65aeb4a89ba9452a84b52ac295e24ad3d5a9fd1945c5c3d56220aeb508eb5a88cd1c4ac9cde1e48b19c518fe294cf4719a7ac5d5611933a946b222296328b14acb0c53d62e0c58ca94ceab20a354c58cbae6f0324e11af520a8cbb5624dc6718a66c5c4dd9aeb5587d9fc8b1560ce3fc9df763075c64c5488f13ecfe45d347dbd481848c75d623aeb3f9173752b44818fb38899a06ab3ee2e1173f40e6e4dc5aa6cda14588a6445cfeab44846df678a33472327dc5c414f12d65628c737dc9c1f727398ab3ed462acfe46517375287da8c4fdf6bb83af48d9960fe6584b6624b582ab25a8cbae3f573b91d4447da8c6592b888339ae3232e3f039b91d3148c99a4ddea232a5232eb6aa843166ef11d6b508f9a99a5a89bc0dea11f518fe8962aac2f4b51e252d5b8cb55d6831829f8f513fadcd636fb8b905172f128475852983051d6a135c7c8f8519ae6e8f0a53fa562d41fe564663e7975a0c4b467448d5415d6609194154acb1760eb353b484b5662a68d53b45daf5124149fcd4464f2464ce84d354a414ed60bee4e10647c2d69aa37dc9c5093f56cde25a416b64f22d06eb141938a4a43272223d6433f7daee0e9f))))
(br 131
(br 75
(k 9 16 0x22a93bec45cd12f51b2d25642e7e21695af4d193c1519088becf541495cb4cd4a84aa0a8c9f71f68854bd426d52cd0fa32af42429b5ea544b6228a8cd0de5be5ebd9091593bec8e92140d7b194090520b0b12a668a49d4995aacd0320a8cb44445134d9038c858c1616bd47d142cd9a26c68a35ea2429fd0d274a846c5c2355e2548d20446a967ef51a2ed7d8ed8c8b325a93b460a2328593647a2c36a5a669dab30cd8892d588694148bcb4184def53351a76a556b29096ac44aad51a11f334588d2a4669da82c9df6117adcbc8ca3dd62cd2b45c7a88f82a3b3f85cdc908952068d2a5da10b2a56aed11675a16f59b849e9aa524e8d21246bd42a67e29b1593bb5f6145534c193cac42d6624eed2352a217275e85d10d533f82ae48b87d9089f1768b2a69a13fa6aa494a222a48da6a2d6a4dcb322c4d9d57a2cc42e7e455114b656a934496a220b920e8b0b93af60a29426e4296af48b96668ca45aa5a2f42d4a54dc868b1166bc48590b9389b22a2863b0b9f85cc9c4fd2785acc96a164152d93a565629a96a547889585a32a511a859334b632818b9092348fa6c4ac660650450c742e42eabd664b52b470f547466c9d425c8b326d6a6f12a3344dbd51d19b2750972810a778829e5e93d3453cf632a59088f2cca7212938a790a34206429b2430b04aabc5d1bc79908a72bd03195e91f1ec26e5e671372d21699a2c414a6418f64148fcb5157d8b54d93322a8ec2d173f23a968ba175664b52a53abd52d5)
(k 9 14 0x3ac75a0c90a4efb12151921758f1819bc11585cfd16414b575897a4e958c542e7eeb59846bec85a668b16a78862a048ea966e1e25353d8ca9452ad506eb8b90b23333084bee4e0df0524efb9fa8c49c88a1693cfdf6bb5e841ccc3c616235f6a3085cddea3163278bacbb0c596a3a3edda2ee0b276884d84abb64e9bad44de22f122a255376ac66068f08d75a062d50593893ad68a4157210252bacbb6a875cbc75cac85c9de2354a69276a849dab21a0ad493893b560719085a2e7e4ac6acfdd60e72b93c149590b0d575c867e14eeb08d82c2e4ef13784148abc6168b0b593a7e46505a29055c905465aa49d3f78bad061ad0b2230312785a8c85a2e6e29468c14d53b43b5a2908f53b48d11a8f2e67ea3076b4521938f14845cc44388c64d9e4a19faedf69f25a828b37888f116f195850b5450bc6424144a8a125567291529396a29c958c875a173f1532b82b5431466ace1653bc4de42d274645241f616952f4a9828bd8cd14294b58b8b5335664b5054652b29050a34a9968bd2a60a267218cb542f54e0faa523495953052569fb54bd28acd85bc50624ebd096c4493c548f9fa562945e99a8190d144688d7a98a1eb210c596a2b174a8294c593a9d672916a45d8a6692d5ebc5f6af))
(br 87
(br 139
(k 9 14 0xf53544a5ea4adaa9712e19452bd506065a5c4488a559627a96a64a55994f8d8bd234a521646a5d1e17a8f32c23c874c8992866a52acdaab52662f65a7a92d2c48d11ac512a5891ab523a93a965210b29e96830a940bac409135090929a9ec8506a516a5e823d1b352134d47616976ac6444982528eb0f53ad2b194b63e4752d14b09454998bd23519445d71f4183bcd42253f4ac842d4bd3151260cb626254bd19a2f6163544b9d7353d51a3ad8b410bd3f8f52f484a22954691162cb44cd4a759134bc651e22b111523d51a62d04476124766719212316232d65aac52a16629271fd0b4185e9c4529025ec050b47888a3a8901deb30b8ea96262828914acd0a59aaf45a98a4d57a2959b110464baa58e97a3548eaf4cd4bc2d6653bc46688dbd562237255e9253351514d4a65a8ab148aa362cc9718b1594bd5022d45992acd27e2b73f96b146694324b3f4a58b158891b1528d12946d2a2da9959ad42e86d4087acfd1546b1425e7e56e3678b34558a78d88d29c4cacde2bd9a87892111e53bc57a2372116685bc59b352363354d29de32525290bd41c8953f894bd51a2049abc58a0db590f13fd353d92840a35421fd1b66c554afb)
(k 9 14 0xab2032d27efb4644b4eb3b91541482b55451056abd4eb4b99b2b0c1455561aaeb419f63046094a6ac842ee0b3f20abbc6ceb3b85299a950cd4aaacd54ba7c8893f3acee11b01968759dd118c8ab46c142976aa372b0d51571b3bcfe0a4b452d1495c551b0ab46d0e4bcfdf6a911e2173f3ad2d14a88c646084f97654aae7f053ecee4d5054b4cd0fb41616486334520ad516346a3285a3d2e2c639a36fb53af45a99a949aa29b153342959b4518266c6c4150b4bb5656237054ac859e2830c18294a6290514b358d89ab14a578bec4b982528c57891523e976ab2d3e4650514a669dafb089cfd2b8294e0ed82cfc669da2862b357dc6c255134ae0ad5256629aa52bc55209595a271912b8d9ab053c4859e283095bc54a41885cad134ba3c295e2a70529132120ac14a94e182294c13ba54a78d8a77889aa16a52134d084c2c973f47bed7a3351918a4650b5e8a7c2d9afb23229485af60a13252b2d0b2024444c94b01a2d2d6a28abd335f68f10522afb52852bed8a11196a7a9911ea55a8a166ca4378cd5087f53d2b5a8c5294cd13553af5f71b1014167a4f52d629494948094e92c754a26a85a84218fb3f88385a959a2041a51ea512d89a0253a657af112a294328b699788438f685a656a4750510f0b5092b08184b2d0b4bb556727))
(br 83
(k 8 14 0xeb2431b2368885ebae03371da628bd3ac5ec6e6b190f52f6422f47697a7917ac19384553f351255e9db218dbec2f425d56d1998c1182d19382a2c1143154fcd637051da235ea1d6f505291af59a87f62aae6e0973e94a46bd44d51ac529a9aaf6320e655d35151564698a4dcab52d451b1965c8bd55b060b031aa3adea0855e8d513ef5468eb6299c10940bd51a971032371d528a56a879628a527a85224795e8d520675b148d86b81bd51a7f1aa354855e87584b4bcd4d51d64b93581bd51a1667f3ad8b415581cd4b4b0f54bb2c09547cdd297a88d62bac628c52f6061099aaf4f54baac3aca325e12d58c8892374f1568dc741e4d1154344fea59aaf4a59568d8a59288d9574f8a9d6c51568db55e222a971255e85992f516ac9c5ea4a8a8c59e83c9433d26a8d7ac6df717)
(k 9 16 0x3d413d8dd055678b149e9eab522a4ddea62c7408981aacfb92af4508c52b284ad45a91525ceb559e2cd4c91b22a75a3cf1212117316288f284f13459a3adeaab0eb4786722c973ee7eb9468854b51d10a3cb34788fb19ab32e56a6d0798a92e47dd61eafb9fa35aa1e480a128d11b355375991eb54b425e122ce07191061b51e1e566f11664fd2efb5e840daaa111e40dab190d52e50620266b54b9599152cc8cbad1eb52124267e8d89fa331f75835c7c1fe8242c7f9ba32b31aa629ea849823cb2e06ab20631616958792363cc0c214795e98b0b59bc41e46a9eb3f4b8449667f8dbecbb352165491a2173f9ba5a40e324d51b7d8a10f52568225ceb2ce6aab166f16683ee3681aac2acb39abc58a2851911d33566f112d1e64e454f59f8f58dbedaa8108d2141a5322ba5556788214a955c94558ab3c50a335092e52b355e8ab46d1927ab904c9092e51b358a9d68f0ebad8e28c842aacfeb35a88dbec22d1e206a5cf572b51663ee7e3ed2b8abc49f85d23446966cd9a8599f71b19659c0e7aa69312ccb7cfe5a4acfb3c4a6cb62aab62c441fd6642d1e40c3d6068d1ea8ec2c4448dcd47f9e9eab59b8316073723e53612d58c83562b3f0678a92529b155c8791fdab27135468c59ec6df64d51d4454d18a20cfeb311d8da221ae073729a4ad379a81c88a8113728d3446e6f598ec2c9f93f27f355362a19cd6455253fbede2a5))))))
(br 101
(br 119
(br 106
(k 8 13 0xcd0ae3cae62b01232808acc042048ba3a91a2e0285ae52f3316a2d6024542754a5ca3c126b52c4b38a9fdf617259c55190f21e5f65996b014bc9c5995610e93c94a6c85155a82d59a7f19c7749c4f4ed5ca5e4625c21d6aff8cc0c4756223c9f25c90cec20c8d339164bcc4339164bc754a27c3ee4e7f22e53d63929f6671f6972822c69790ad59a12e4ed173d27b1529e283634b9171d5cc3c0972964f1711a2668e52c556a14b197f84bcce162431528f2524a770b15064b4f166ac915b889d2c54a4cca0a5d254089929aada049da4ea590cf41ee8e22d024cd3d52c661eaf)
(k 9 15 0x85a5cbba16af7d897073879f6af94845ac449df6af4789e91aaf5588b25ca7c3c25c93a36c249c8719e9efb5c9272ec99a4eaf212919098ca5c4f55e3b92e27499a7b0922ca1a664267a975c93b2668b1333b92e9d27699abe5227cb92cc7322c979bc3e3aa512e4552d578ff4688aabc2ecb325e9796a2b093fd320ab57c556243d03206870b147c9c88a1658abc2bd82163271634547846abd561f4859b425e4e8d5cc554ab51f63050322c879118aabd1a3fcbb13d4790eb31237fad5321335784f91546abe4efb04de7a8d888af42c8d948af15e8d8ec3d4a474b924a96a3b091727f8276233784c0c8ea228b8a58492d3ed178a9094761eaf55b148185ca861213a5ca5c18a81275665cc3e3a2064761eb92bd1a07da53155092ebb12e42515479feb516a9aa3a4b887ca62aaf4c92308d4792108f68c266e485feb51164252e5d901424a2c543fc9da6c855efb12113f251671d9b850abe530f52b348b8b98882332f52917559ce12454508875ac240e64992f42d4a4dd0f095a90b16a52c257297998ff1feb50a5a3bec8588cc265e975d88aa42b50ab305ff2d13b12d4d69699c5e12224a57fc644563e465159989695e2efb57820d4aaf15e5ca5c5c8a557ad44b8b91833750849ae53714a49a5d6b090af46829632bb2bd42183090af52c656aff1726092e57852ad44b94abb14d52abe3215ea527c57ca427e9eb98abee4e4947f9663fd6221c6727c21e2aa125d73232465288a9e4c15c887485fe4de12ab091a6e877f8b98a9278888f137529569721d2784ad606ed))
(br 123
(k 9 15 0x2a49e840cf50b2a62f0f0a12ad6629f5d11e40952ab296539394f55eff8bc64548b95989b9293c49d57acceb4c8d1589212321ed2f938af85acc5390b2c51f0313a26d192070b10b9bc9d1ed126e36a9aa9528a92cc45dd623c47a1c9a88f1ee4eaf59a6445c49d1ed175ac65ab51663ac2233743acd6a10b479ff351528bc748ba068d29a8ec3d4a2622263a4654a4748ca9656a911d23b4d5798213a4689d8ea04a952c5c3fc8d9a931889254654b0314a43acd56c515e25c47bad6a1274bc8d4790b21684b4447c466eb50af3167a68c3d4a4250b22244cee47656a915227b0f52c5c92a2252c0c2a488a3ac5478a942488ad4feb355b3427499598b3182113669fd6737508a79fe42d030312d4da6a15f4185a5444c872164d626cd3facd563fc46c5c44521449094ba546092152c0c45d2f8487f4d6262ad3785acd6a2c457c84474535030b15694890cf539545fe8d528ff2ac7fa956a1fea558c5c4dd4a295fed113a589564250e4bcaea728f5292157ace32ed1e2578f185a1225c5290f75abc2870f759725aa2e4221687c94559e22acf195c7485a261d67787c855208da5952b516a579564bcb414a972ae6229ea5157313ae4a3fca515e62a067b0f8b83c536b52ac23e6ea52124f4ed5ca5e06d5)
(br 127
(br 129
(k 9 12 0x2ec49cf6b52ac2c5ea76cc45aa0a589274245893749d6b196abac8ba4e1cc8288d878b58c90c9d20a8c99e8e1ab194163ea5091a0aa55c82363ea52324d916d55a9193d4ed1d691c1562162a519a6abc414a5b938a58c91991ad5761831f11b230b12362ef53348f88d54646ed55a1c8491788845cd4a542478c459a2e45897652c65096a846c8c5da430f1518b88d45c65ea2332347c8fa1c545099188b4254a60cdca693250d515353d84c9e0a0c190a848fa428baaca88c18f8bb11ac193c15da9f1560cf190cf1146848d02ab2648ca228d11aa59e875983291625754a2358b1914a60c7c9b94d4dc52cf61f27093a948da68a8cdd4f0cf194e862d449d9ec8e0a1378cb044c88cb044669b0f529e493962b518a2d4c59e8674eaac9190f46491ac4ce45a35ea22e8faac90a4eb50c18fc14468b59a89ea84b593c8ddaa7)
(k 9 14 0xd116252a2e11d52ac5a22d46acc47d96aa554a3c314a1152295a2b51523062efb39a9c9192353962285829f057e7a8b6a860bd454b553e22429b196a9317a8849535b8ea94234c58e846d051d7a87322daaa711a9e99a425114b44494a60c758a4b51d4f4a6c65aa50c558a5468f35b11a2b96c469528b7aa7e2e09f11639a9d4b1d1620a922d4e8d3063af50a79192727ca7529830568c3c5388c9f63ee47091aa6299af1132295f6294ed33543274f84aad47da947a88b232ed4754a116b56aa9c788ed3554eab8669daa193a7e4214e992c424f0f7a81f5432314260c9dda4d52766a7da2bb053b55521da7d8d550c9d3e25e3b63e3ee4e9f4ac3b4f54f8eda6c849a862c7443dea8d1ea4b58a9fa6c5d121f7271052d64f2b13d8c8a394f193ee4e15b9ec748eca61f1709ac5d1a27ad53b6323ed5243c93bed19a6c854a47d274ac4754a76c84628a52c5ea156c52963a11f96a35db1760abc939195794e232d533491a4f054f882ac4b511d9b8d52764ea928eaf24e9f958a7176cd17243d1957b564243c4f94b579831933452a3a46b1425562b5053cdc5793f3d8791d5096a2c4b527c4696aa7106959354f6b6a5abe32d58b90f27ca713946b045ab35a2eb))
(br 87
(k 9 15 0x3c5113ed190b94cc9782cac3c5053eece334a53564223278a0b573ac529aa9795aa441682415da22aed22a78bec969e28c9f721438d520a993ec85a32ed4ba7c1dd19529aa514f10b93c62ab128aa5085c252ed5958829e31522ab122a4bb54829357da9552354889118abc47684653aed3569a3c62b2120a7d8c52344551aed11afb5c9aa3ec2362a9978cd53e414f120a668fb62a0482a744153a4d49790e3d92f4742d6a990a7828a742d6a4a4978f6a719a4ec2df6a51e21fd4221d6a4240ef25789429911e3fad4b61c47927c38a1c8594e42e12814bb556727172315024c91d3354a3d4f11523d53e3baac7a9d64a62a9913d94a944551a5053e4bc2354f4b3783daa42a5d67707b4cace8e0f553d1c4f52f5b2324967b4d0ee2bb477aa329ebad023d51914e8d1664fc9c97925a394da19dc4692792cf54ad590c3c88a2a7a8f54556222afb4654a769110f58c9f6ed0fb7a88f5aa647aac43b49120441ac5118c8a6c9df687a953a31446bd42362a768ed7abecb15c849d6ab33ac96a1e7dc547a8958aac48c822b4f85c9df645485b349e8818cc761ea59489d22a7aa34445124d51ac50c14684ba35ea668879f70b0778e93376a354a4b4a525ac162a04629ea76846bb42061646b352e2430b1ea8d528cd31487c2c295425894b889ea8d8aa54235ea474f5448cd1ea8d8a94d1ea8d21f1d52aa5564244cacc599d7410c584cb47588ecce1606da6d444ba2e13192863d5194f54f379273ac92a5a23642f5a387aa334742c47d6c505ea2428d9e94d23b5b8ca5c535418c847d6e7aeb4083d6428ed0c9087753e72a8c948e894d3c97d6d43a6c646288a4088d49e433d52c3dab17)
(br 135
(k 9 14 0x7aacc2a5d6669eab50d18296a41468c748b9a28d7a885acc9e88d7ac5c2a63ad166aac234f5475162e493c145491af5818549311734d8591af51522328160c762e11b0526e5593b1d68a942a4ee2e45caa5161536349c5ab3437932eb132f51264650b408df095987d264b52429ba3e2d67a8cbaca0899506428cbd60642c8d2d42ac819ea3247440b34f585acc8ea628c9eaa98bb54829ea45c2b8de46c0d8a44c62a0b0920a45cd146bd43156668c75561d68d20668ad44689510333a3556f5588a69eb191178cc748d0f222d1ac522a4da321e58a4692111660c5c45982d18eca4314f240d213456a40cd146a743453662917468b318a46c5e3aab5282953a4244091aa5a6c644e89d2be8b52cf45495646bd42351d08d2d53b27528ab235ea16b4d848b5152629bc8d75c5daaa714a828b3668a52c5ea08d2f85f0be81a186297c53a6e46f50ee4b8a090288b162ecd5589116211d315024e9a582f510b444c559b34314ce4642dc2cc58491611a4316660c9c60916c5408630eea92348bb153aa59b8a533482b148aa0a14b3792c0c2359a26c84c754a3ad1d7ac848ea4a8a845d0445a358a1164b8f2a514a4e9171d23a8d7ac5d721d613b035cc141730581b14888d18eb35e2334eb232f50bb3ea3214a7992c9c4e9767a8fa213272eca96690929cbb528a91168d5cc84a79d60f245ae4ae11aa522ceb53c5daa9f)
(k 8 15 0xeb3543c57675a7c769aa3ad3f2116a49e0ad11da3b64e48d0518a93c654a2d4c575c0c1db0914b1d0a58c95246bd4d54b860bec6aa5e4e0c591a3293a942ad8a2c5db090b15a858d449d22d1a464c511e8d55bd60623aa11ea4658a8d11a26ef558ad484b55d61aa1eafb5cc9c66a123b46a98b0922acd11a9bbd55608d4e9aaa518b091da454a5354c59eae44f556cd0f246bd64629452b5412e3c94b4d409566a91a4ebd633031194e8cd3d57216323163196abad3f17))))))
(br 93
(br 119
(br 85
(k 7 10 0x60bb45091f092e46297aaf08eb155e3148d92987bb572315253b4242ed87c754a7716a253134b55a4b57a0b92b65296c4c9484aa96422465b3f76868af43465a43d2d9fa86ad21e5ca963a9707b9e8a55a89ebfcb92958a29444d0f34c555a23684cd452c957a3fcb929484c3c3da83137682f5131b15a5e98a4853d0ef4352c3e3aa7)
(br 90
(k 7 11 0x12d5e93f091015e9154cb34478ed4f9110738889768c257a1f562101446967da9d4b4519a1f45e9324553ecd166a5938889354ed3e97a954f1b12d3b53e12f2125b110cd4bcd444a0e4bd053227a8cb449ac05115e84bc656226b0146511097284a776c854aff222535354f49790793bb53e12f459b4889f488bb54ab9)
(k 9 16 0x1278a9278ea9483a4e589274f9291fe939bd4aed1fe1fe8aa0e996689f982ff1fe475324fc1ddb2d11d478657f899669091294c93f071422cc8f4cc4c26c4dc4c3ac1d424abfdda093a54758487588a3c8e9113a9114abfd7a0a17f93e3fd62ed10249c4f54d93bb5fea526a4265a15f1f23a85ccc8ec9e8a47d2f25e8e875a6c9dfebd8ca5c768a58e852bb45e94b1d538a0a4e25c778e87766a84aa9274462a15e7b1a224f494ed3f50c75da62883a845095a47a5d9a990978eac4598769fe0e2431d42cee5388ebb48ea9c76a3b271da8e9dd4244d273344feba999031d3b52ea5948c52c42669729e2a14f50d333c9dc4f942a726617612978ea9425d2627cea445294a899a5c9f2c62a24f1544442cf24bc748e8973dca54aed5cc3c4d6362425749e5249c5ca52975888aa26849fe996291506f84a2b1b25a212899abfc97669270af56893c55729708f19ca7115479fe9734931454949fe972ccae85a645c9fe2e45ca5cc14564e9f0ee4564e4645cc552eb176884a52770653b91b2128d9fe5e3b4a15883167b3518b4d14953542ed4fc9c8c8f22268da12c53b65e46d2731497a4eed4fa9c859da408b142c9f1f437ab493a5288bb57229b1948484a42cd7fa5d4a4fd272126511196a12752828584d55f3349e3288899c649fa5b132232584d144d5253c8ed18233567414d64f1b1094cd4e4d42266b0928e12a9fa6c664e2128ccd5112128892f49e334d4bbfd7afb)))
(br 131
(br 75
(k 9 13 0xf116a76ae412af57da1276ac478902992025c9da49d2a17266c9d02d51022b53212af51ea4ca12ad5889b42dda42d2d2172947420537230b97d96a3a8b566c9dab49088cb50544d0193880d34424b589acd3612782d14d5226f1858eb424478637f9096ac9c319021d481588ae6a8d53fe3a9b14547e0a8ec2e92bd19a4a45e9624fcb440c743c50e3c6267fcfcfe414828b147d144fd324151d3d5632911d4f8952aa719fbfe4e474ed8cb4425a9566a3a3fd151667fad47fbd44589f7f9e240b3532464fb3c43d8b997a168b27c7dbd44d9094ab3484c754a15eb329c91a16a08fb18e5e2ba6c758952053626d9af123a256322ca692ca5a95d1d4dbfd7a17ab521217d3226d16ad109568714c8cd5aacc232a54587f24648d029b5ea9c9988ca4f453d682137234643890230cb6129507126e460e28b5aae5ab21052ca63214ab9247297a9291292e6469b10f94973277683c642eb3d41f4b9a09da5ac9c26e47091d684c65ab03)
(k 9 17 0x1274451ebd11e7fb441053b52ad1478ed2e450642ff4fa846a899294d52a67e818a4cb57a23ed523e4fe5abd1ab21a0a6625abd415a2f1044515a6911969dab125ad512d4a53224f496aacc4c8ed589196ac0c49d4996b44969133364ebd478ff44419aa2c467e6a8c57fcb4888769e68a7f9aa1db41415732711150572283276a85353d93d2dff214fad42956a68890890acd0352822e42d55ead47a88ec850352a854e3446a99af12069087a99b217f9e2a117249d096a9e2688f1356063c4b93fc539365cb5642b54fc8c40c62acd325292123c52a9d420b34c9628f5a90320690a94b10669da9b3c9114856a9f5c847acc9f23303038acd324a8b94fc842e55281884a9e42b56a9294841d703485ab3d0992d488aa67e2d643150b39f9495e9a30578c3c23c529aa1b56a669da875c92d49c204cd19a4b93a3c4fabc2530b32a1d2a4548abb44f9626acb552354ff12d789feaf21693a3d7a20a6acb496a2aed12d8a95142e5291852c545894af53345aa7a9699ad593acc14d6ac9e12bda484fddab119a7a97a25296bd5621ea66a64bd2127aac6928f0f52f4ed2d68a78850bb5fe9f6887fcb43fd6a136ff15e7f87f4fcaf297a99a990f257a160b993d353e7a99aa509f7faf642fb))
(br 127
(k 9 15 0x5723a88a32466469f0d5789033456a8717a40d1e2ac50a644ab445a93d2e4de2e6469b4f81ab19416068f1a2378535eb411a3055096a9f9384cbc4ab0a54dad478b543ac9b5aa7c294d55ac844656a788b924660a6e0b0316a8c9357894d3060ad1438d50b92666a9f0c625a4856a634daf48c936318bd2553ed10d58c88cbd43ec145060a8cb54d612abd1a25aac4d54dc0d2f1f13f478953d4d53b46a9da9a8f12bb0515a96ad4ed9faa476b450e242bd3447697a26a7117a9b68cfca58d1388bd4da2d2f130bd2a67e1625497a8f1da829454f5499187aa0a76b46824848298ad1a68c52953d0bed114252a7ef5202899aa7e4e47c44c9c4c4da4494a3d52d4447a913059faa426c76aa67e25476a7e4f21099939314fcbe20ab1368cd44b450e47c449eb27069529161194abb53f21135569218c93321e5265b47111a6a433f4daf44c840a6d7a16abd2b866aac991134da32bd3487aa133f2328b589273d4bd232ed4fb452efb1193c4b56a82a53222d4af5136319523ed16ed08b4b96ad5908b52b4c50c531a65a249c55c747da3e156671be461be4f3506f549372110212191b553226b05448fb23a4a9127d3c81a66a6aa256a26a54501909a51d102d54b98c4d56a558ab26311899234cd2f0d26aa5f357da2d7a1f70947426e47051ea18b3d828ab8e91d13d52647055e90f49ddad12a25486acf6321e2d58f8938549b4a58cbb5f721090a136791884c8e9e3c46f18a5eaac78a73238f8a6c164e4248cc7d1b52c7a913277dcd53e464bd282f51459198227aa52f6a22a2a5a6c148792384a222044f58aa526abd8cd3e06a7)
(br 135
(k 9 15 0x3ec559f68718a7696224af15292d0da52c95aa771aa24b1b4a4f11e299099294f2495e2d5438991d640a3678a9692b308992a92c6c4ab5426e3af11478d9e3493baf4295277d9362e4d51323c54a334796aa1d661362ad2abd0a3bad2ad5125599277d91d4a6263c4ab3552aa53bc84409a28883b4a55aae45a98a5292566bc536294d513d789aa136795cad56625b4f4bc31cfc7a9da6ad9df60f14da863c4d518a5c8794ad044758a828f54152ad18fd5c3acf54a857c758a66852c85721e459c85aa4145c9a31d1aa6692152c95e3673b82d642b32541de3e7d8a10e2790f2b559ae64e9f1053d4d5254b94cc788f555b44829ea3d4eb6a97a254f51c5a28f8f8a53b48b1da7711978af4788669dd56d189850d2aab2e46aaf4769ead17d845bc47aa3ab91e23b573031a2b11432bc8b8e92a89af5364748cc4c56a169915ab11625a85ec4e0a20abd8e99af10714f962b90fb50d5b2f898a862be7a99212b5389431db194a9434c4a1a629e9c572d559a5c768ed314f54c862ae4f15289ebac1bca559c6c75bc57a265253d4156f59ec142ad8b1d156ed136494f175af5a23d449686eb0eb4c94b2910551c92d0dd6f110529eed4f84da7c7b52ae6062d456a3aab22a7aa64949093d556ed0f25a95678af449d19409e25587317af12aeca2e4f14f9253b65e1e29b49e3aa51325a9090e2ab2d68623ea1abd092d64e2bd092b41c612b52963254b5642a7)
(k 9 12 0x84acd134641ea9929566a10354df3f27ebd89850a64c50ca23a6f40a944a8814cb545392e204debd59c144fd3242c85ca54a22a992c4a55488da54c51dab94f905314991213289793f3d0decd40a95664d505242496168c93f82d142ce6b1b5ebec6292a4da4a335323d4c51e2a57d89b2842d8529dcdef108eb14d5294eeab09927cb19f94afb548ab25a78a6478a942555614a4ba55e2d504aab4cd4c89fc2ca927d4afb908f120a6f1120eb929dd2a47aac1f52a4786f4da5ca29357889b4b88f1bc9f93bed7a3c42328aab5f6d51e23c4ab888b93d460a9b27828f549df69f15627d6a7a888bc49794d4fbed4a3c5ab210ab2d622474609e28da7c315ea8eaae0ad11565a875cd5e23c4789569f8893346c8cc9ca0a6b217d9233060abd07ac8cf14c862a6ab913f1926af15283ad572346475bc57a2946094b2717217556f582c0d4f1f)))))
(br 89
(br 119
(k 9 14 0x3ed0f1157da1f4d11640d5620f214056a2823c96b2187cf48784bc3d0350845a1e5792e652d49a8651d652a18abb441d234b95614e851e4af14e8b2169787c743ecab5882d6370916a284b58aae4b117222c30a2a7f2969789889a2e9740d1b25b0f84aaddac11322230b5291d4c5aa5051d0818ea94d53c84891b27612990fe5490193879216658aa9424f0152972d57d84eabcb91098da656a14e8b21223687cf54e43e2e7f116b915a15a8b8d9311ab132230987a1d56c50ce83891a0687cc51d05796a5f094b87dcdc478b53f83fc5ca719d0b1b07f2166246c8d9fe230f21e5a8a37dc9c8c9192ae628085aa7e230352849d46fb21214e798ec3c849274441be1f1d4250a21f1d3ca5d7214f4b24b270c21846ac9cf30f14592a5a939016a939222611122dc9e36b52368b92546462a325164b414064efb23243e3a3ee5a29aa0a6afb93a5d5ebd12e26f1b5a8672bdf64dc9b99c34a168725e1e143092364b8b91722850a8aa4a62a061f1d13a52d0b4b88aae5424856aed4f84764f3721242dda204425031d4a4f24a51b50c3c8d91eb51165191726f3f49d0f3f83dc9d5e2bc9799e36fb52892cc41729f254f34121e518b0a02a0c9d5efb11b4268249d171131b80ad48b931206122d51d2472d80a5d7a4050b083c0d273f92e42c90a4b03243079b81ed5eed96a848d91b2630b8b87f46c57c2e4a4f50725c4b95ea79124b52983a85db0f12d4e535525422249b10e87d064a46c46d0f0342c4d89ea95170790897a4715087b1c841fcafa5c9c4f50a5789ecdd0f1b80ad48ba4e8d849a8e670da7f87849ec24ba04126655494b3113f5191649d2e4fd0f49cfea18a93f13d5262b272b71b80bedaacd)
(k 9 14 0x2d4c53551e18a6a89aaf4c5a0aacf13f878a944e5e25ab5478af55e42c8885cc46563464aa0ad40d2b52f4cd88cb45ea2a6aa4a4d4a8a6acd95bc4294b5689ab194fc5c11e4fa95a26a8a713253a0c9f94e354bda09be0a13b1d2bc9f0af9e99ad55085e890a75aa6f10b6299a45ccd6aa3c0d32d5e8959bc45e5a42e42bd6aabc14f2745d7a4b59a68a7de217a20daaaf0cd6aa3c8a90b93a323c4b90e28388a7d6a10290cf48e9ead11a25a92d2d5aacd0cd3f9092d53641616bd4bc1c5a8f5475a245cb50f515a758e93258b44173474d896b45093f9434dd0585af419a5cd05099089ba329ed6c9ba7a811094a6624f52d9bd1e2ed54b89492578a9426c9342e4a8d88bc75e2bd1ea9e8ee838a94395b8b892c2c42d0249ae642d5579172369391b8ca4ca1a0e7f232929a249492984b98ba864c5250e29d3c47a8eeb9b3c2d3e13a58bd50509f5284586f4ec647f8e8b1475ead1132529a220499a086f10223c9d68a944990252aae3ac50f18e83493f25474fe13e37cf52513b1d93892d044e5031d62af451e622266e3167a2963249ca90fe93af642d553c3c137b7a3d8a1a2cd11d52b1409f85c957a264a562862c5cd1669e61e23a227450fe4266b3796af52e094a6f254754acd5084d44dc953e1358ba1f3d14a4dc949aa4a96c4c9aa4b373faf4a692d8ba161253faf6822274111947c2e6a20c8b27e9b9fc9b8a52067e8f8eb1444d0b9b9139f862a273f929110ff134f4478fe4fc962ecd5589f8939439ab353f1112d4d51e9910b4789d4f90f27c80a228f66a9413eab4de6a43caf0e29f9684e9569f92af56af7))
(k 9 14 0xf54551a859531710941d3eb522e27c952b50b053d0d2e8aa3411aa744eba47d07a6aa6430f257050a7528b15a8b1295ea20f2b82b045351a41e0a5a9e2414f16a88b1028343c4ad169290b9abc420d0287840a0c83a2de2d51e246447d04f14088e9193d51a8189aae2e13545d031941492bc43fd2b103178c92b828a745c87c95e2d50f15063e4767e505138baad52c50d52266aa551a0cb4515580883a3f214452aff212d54d89692511a62cb62f13089a6e6a6a83bc058a4e43baa64a23aff12f0196c7d5623e3dd1789a0f2d26aa720288a4a4447fa0f392229796a6d6a11f41c5c88d53cf642d51fe6aa7244c9b4bcb47f849c8449b144ba9dab1d0a95585c9ab392a5062a2549de2650ca0b146aaa54e4e4a3956a94dc961e1dc9729c4bd473bc4c29e2229e3a25c7795bfc3150ba0a6614f1da48a931657078285acaca7053c768614f1d89c3c354c53e87721e9b4c841cd56a16790cd54f1f23e95853d1642143a0a6c9fb165b0712b9a92b8e883a54c596c5de2bd)))))))))
(br 97
(br 127
(br 94
(br 107
(br 130
(k 7 12 0x1fc4db0495c24fd0b64dcab25c55c4d173f15625cc1958ab26e46c726a4d8a8c8e123052b7eaec9f93727f2947c5d93723ab84f537234dd2b33860a7e38cac60cdd1f0313e4787f4d92a18e398b64d4fe9f2ac4aa021fce29b2484d9762354e27c952649b3fc8c4d83fa7ca7369232fd328909f26cdac1053a147f2da96a21564e45f8b638cd6b68941c4055b4fb042da95171b)
(k 9 16 0x5ccd44753154962750bb4ac9b58a549a90335a364348d90b1d206345ee8dcd53e19cc721536152426865b2ec8e93f8488ea9475a6833983554b6429b2423061a2ca85051b2a94a6957b29d63a0cf550ea1d4c2424ee5c9947ba128d9ac2d2f231824d9034d483a153e5488553822e96c71074fe269194abb418b108154884cd52d589d49b90623c83588bb26d4e8520642c9b7b9faa54bc64458639772d4a89b11d4d58e8d1769514e4da16461771d152399772d1165dd5496a54549194b5764b51735109869099a8989463a4de2285448fd0f32d1724788b4091d425133504366689cb51e7525a2232d47a548ea169a845a7e7bc4e321724d99d4391a152e4cc973dc23a9b4b91d54c8c5d8a919dee8dc654aab083c6d03aa8899a833c752d3f47ba068d9fb355481463b3141c1170baa838cc5fa5548948e6b1b09b9722fcd6630311d4d646f74288590ba8917351fa3f6165c8aac2d6285131475355490323af74b562754bafc12e4cd3f4bd1b44c8501306da4fd5725ebb088a2d1f030bf22d3252cda60c6e620eec113d418ee4f44d44c840ef23998897bc043dd039bc454a26c134654c89ba87234656297242888bb80a244ab06124fcbb27e41d160d28b0fac14bccc3051f031562993397bdc3069a2470108b47b066b098695125ef70e32916319237310a225563090ab22d124a93625c8b26e5e1129726cce26c958dc85da0fe2531f23f13a5a5c4c9364c55211655a568d0faa926d2f332269f93e4588955936f70e20ce4d52b3fa6cc25b501254e644d531b0834c92a1fd194b833a25522feb6911989c495247014daee5ab5))
(br 79
(br 125
(k 9 13 0xce57c1d1b11b42c6457a7e29e371103992e8d88c241c498c6c9fa9a49c794fe8af18c897d14eb02d8ce899ec6e224444da4693a334d84b54988a5688718d90b12ab516a46d4b1990bb497a2e5464647d230954b9831984885525454f43998e8bd463625f512a24bda280cf54593c144794b4fc499762fd472120b270e29092f88bacf22333f222eb1d626c892e4a79fc848095182c9cce12a97224eb0794a90624280c9d12a557844aec25da31913751a5f2126e97a57112629095d2d60223c6768c9e120bf989c498892a72e45f97224e774a8a953bac5d95212731e62a2d6ce22ec3babd2a2a27110a5dc8426d0a5496d4e8903bc9d4729cb690a96373502558f1949e9a25ceb9a8a6c9ede2a4af2568bb1c60a032718e4264f6f3591b12aeb24e8f2363ad1b88d552646d27062d364260d8c49d1f018f824e718ccc4479120e64b95d094ab04628eb8da32f10eb49e3e8dc04758a326aeb12ac72f8973aea311a3819cfa9b20e9392741ce28f2028918e3064e14d2e18a31a5c7983a55772d)
(br 95
(k 8 12 0x55d272123391610b33cdd2b2fc0c4d6a23a91745c6c53866d543895305ad91b2629590b9b99e0619d1b7b93746ca1a6ef745a2414e738d85c89b53a6e67818674590b216234d6515187115b46e7a2ae6f211162e33542b442d67a96a6b017bc8c23c4f6e2b2aa6a399c85a2e37070a1bdd034584499c8b958831f420cf27ea143dcbec52022b8767585a5c8694328b278e88d9691124f0d0f23dca19e69642c85a4e71aa93d4ade31d42893c34808e32d5a8f1224908e234a3450d06404e2b50f1057889c4f23c51125f2146eaa42453a347168a166a49c48d27a8a36a92a28d10719cd6539c60aeb)
(k 9 14 0x3a9ef1d27f2b11162c0c3b81c5d6779592742d1e202773dd3625cc141c0e70b9388b81a3e6eb5029b1cbb4498224f3124ec124e5dc1d6a2c6ab20c58cbb4a98b074b8ab11e4db05078d88302874db58f2774ac7c20e4f0775cb4818af448479371d608b2c6e0e41c3889ac6d0b60a3c40cf75298283a6d6a4ad032065d9523151d42a244295e8eb055612b2b41d2e2bc529cc8b25c579114bc2d071918e5d8c120e41abc83b1c47a0ebbb388f41d1626f5126e95c449ba568fa32c1818a72b616cab53a242da94479361b54ec141e3620c93a3623b27a1a9c4b53d4e51a5486f20ce30775c1497a168d92145d193ac5582da969f1b5388b0a58c9ac44447c666a3463b0b9b89746c46cfe294c54bae48313f63a6c46d2723a85cfcda22d4a8f958c53f4a68d72712d93bac414e31b1fb0b83bc47587b89551aac519a2eb156254f23aca346868a35ee6b8f88fd5c4ba4e1dc3bc24d17591f63d0d0646c8b1ac1ae4e8dc2c3f52a628d6bb83846d0316abb10b8dd0eae672165dc1c788615595b47d1ac711aa1bdd360713f92a1fcbb44871429061fc8d9d6713cc14418fa415454d422cf47d4c87ba6c4f54f2dc6ceb42bc48292a2a2672b71b23633d0d0aab07f19cd63dcc74d867558339a3437583b14cbe9054769e5f565a194f50d9a5b8da354f23)))
(br 93
(k 9 15 0x499064a86744bec7d83f60a4fe329541c1c41d060bea37d8969fa8c97d5641c672122265a41bec1d43ecbf3f41c40883cb51d3ac8d52f14db1c2244ad3f4852d29912fb1339f92d40c51cfe260a33ecfdf65f6287914c8ca8c2384b67e5f6287931bec1e4fb25b193f44b67ec52f92d3ecc7074a97f121abc4c14c678ca162958afb105464a9cb4a62bd8b1f1214fe324fe167ec1d0611196ccc63c8c4fe46fb27e102a3968692058313034cb52a10323183193c54a1d45f2556b4d149184a3919038c80ea67a7a2ca7a2683cfde24fdf70b0408d32d4a90a144fb0fb193c54a44c9505f9f87d1d65a6112b2026796a256b214da5c7892b5a8c14fdf62d41c56a55cac9fa36fb338b5112608551c67efb9388091196cad1931499a3e2d65612a691d49b7dd3489a32789270a64dcfdf70b4b823bc4afad493a0c62a263c65685a5c49e5626d0b2228ca5a719fbee0e8f132408a8a6c84b14a21bc37b047e99eaa1a283b14f25589893f88a4345242ed21290862c851baa883a12c53ccf446d364247944cd5f648c63a7e33aac2f8d5348c5378ce48626102c581a5c4bd1ba994518a42cf64248418d131b9a93510a40907230be338b64d4c6899fbee3240c26489a8c8c5451241c9d330ab4292a544834c93d4e460d14a2d4512452663064648d277d93f1829fcbe265b8287d13614cf2a51360ce29a0ec526e428127a548834d9fa4752146d239aa65e2a7)
(br 128
(br 95
(k 8 12 0x99a8c539561446951c8c4599a28e4f07116538c54d41bea69a9c462a6a6951bac5c87da16d51d7051d4d29711624f55518a38383c66aa37588ec2c750fb939365355585b543acd48eb152e812627b9d61dc75a05461513bbad5e069a89dc834b8af1e2b545a644152e5588488b75cd50557846847cd41099ad6e672f31a5c4992e41916991314252e9b5aa245a98a117338287d9d648d17352689920a8d2247b90583a2ed615e4bc9cfb12b23a82d6d2e4151283ccc49c832a9ee5792145bacc6a9)
(k 9 16 0x1e25a8c522557131235a92344de29b14a75884bae5a3ad6a1543bb043bbae0a49c9ac5c5298275cac52982759ddf64160e08d3b89523656eb41d8aaf10715efb262ab4a84d4c24b552fb07554aac838d541646f14db1c3dcb6519368d95575895235561d62264f352363564f3d7d8c109b2aceba8ccc7d98216cfb055304a319ceeeba8c9c8b9394f4e31b8286d1f4810fe3e906991073ae0a9aa344ca95e2a721611d45de2a5306960cd959f72d22695a0ef1077859f611d78a9446b06574b5789b42cab10b5a95666abc4d56a8291741de28b9989c99a8d1e2c50b54492d27305609053c60e7142e3623aa541c9592b8dc14418a5304e62572d2573d8d8529833585ad42bd1214657cd466cf54a60bee4e8f12d2d505959d6415f647c204891d5571312d8fbac8296a479732b0ce2b65ac9e12fb9a91311eab12d47cac47d433ba56eb3f92b0a7133ec75c1cb9084d2ca6ccd56425277da3c55853415d60eeaf1ab097da9d1a26aa541475a9d520ee8bd0c1d62e1ef233baac4251d23b435384d646774b63e15596c860eeb0af4266a18c7796bec84a5a4d44ccb6a32b6289685b56997d3d438eccc3dd4b23266969ef13051529f6789552aa952468f91fa9a56c596d3426a52aab233ec62cb47a08daa94b333384b5559999c20f5526aa9c4e5aa33ac853623a3ed379a99c8e8699aabc24efb4de6b0923a8694344d379aa2c3c6664753593cae1697))
(br 65
(k 9 16 0xb595a167da94bf1f6a7078a0aa5959fc4fe86848849d45285ac24ea232a52a59b6325a9b92d424ea4b4fd2a59b339584ae5a84d2c246969d61233ccd3608f9588fa3cb4232cd95c242b94f3f25a8492b242632a59b277d8c5266b199d09212669635aea23c6672b2c64642655258972f12f9132728ccdcfb4aea2669570ee7dd0d071f68f3acfe16970fb4b9520f1466874b0ce25e32425123360efb53829a5496a12895588c8757886d1525f2acfc3692e54cb5090899999d36c7089a58a55586741c9b91983cfe164845291f277d83ed2a89093959f685a5c85868c64f19592748490a4f2b7da9447d331ae562349585896d8df70766abc14d2fd0d372af0b4b98e11337054c5e66bf13f958fd2a49b9992b17254cdc2e5e24cd3f9bd0c9ba335785a5c7e1214de672b42c4850bbbaae2ac5163aa99bafcc73386d22e4d51942e6ea50f13f6662ae9fcdcb985a5d1e18f2b0fd44e7f5b0e24e5555b536548f1415557eccc3c44d96355999191aa7ebc67f0b83a2c8f96a50cfe22e16548a8a958a48490a2e839374b63f390ce469271d22d5e2146704ae8b0745aa42d4c6629529708d45923548aac3449cce2bcad6a995f8af19c3383c91b1da1d9c83c5c8e94341e7248cfb0e30544cfc9388e9e49399cee2228ed0d079fb354eeb)
(br 58
(k 9 15 0x78913559dc9696a475e29b0a3789f60f24c5465f5589a9fb39474548a19fc54a926791aacfb20e246fd8984fcb71305198a46b98ebc536c704ae133744d124bd074a84b5f644e3ac520e485f646475c1d46952f8eb3ecb10ceab0549572b212fba48f74252b0eb42d4655c766ec50fd4b5620fb8ca047db0546953b933216f12672d2428fa56434adc65214767e11d90a8e5a286a37b9034ac95c74ce5f096a32812327da5b2151a5428a7e459ee484476433f4b448e42f751c4d3697107216c15191f4ad134b4589173725681c2d2e13723b0b4bac48592e83a8c858978991d217359b972a57889392b42d2f5b20e41d36711165192f130c14b92b45845a5ca385cdd6a1e23f9164491b44d827714a60889294c19a8458a5305475f8e93340e9b1713346d039593340e6e6708cc0e3e18278d8e568990923f1318b0323a1a31d62cce6e2564dcf18e9449b99e169755826aa5939cc93878a966a8b9354b4cd49e7ea31199388cd1d1f9693f49c85cae12977da3c21aeb5593645c859f62432d8dc1c90a5246bad4626c96bec28e1aeb242465213bc2d2e1528b15612983c6d034d99c58a6242e528c867908b1a48630cea92c66e979588b3dc2349b4bac422516225ee26e8b75aac339362628941ceb4590b26d2ea912e7589bc8ceb26f0790842e6eeb789333ad1b17c28aa422e83c6d0a71246b998a8e3abf)
(br 51
(k 9 14 0x1d697116414eb4bae41c6368591942e6e8f04bc2e322ae3620b2346463c6e8646c23646c707ed253f85a5e0e9b0ab1aa9a9fa8d9189b1358baac83bac2159a9ac6de226cab0d54d51a55c6e3213f40e469b08d91aac2248da19078bbac5891250d4f2ace31b82a9c18aeb42d2e18aab46c4cc594d14e5573f22e6f0b478a1a5d19267050972f98e85a36a1bc42e4525213453f4697d2e2925ca358f234d8f74fcada86eb0a34688555885246ab41421686f175d9c123a1bc63648c9b885a1bc5d6cd53899a6c2348591aac28ecf0b46c59d5611acd59d4e26424298cd6cea9a3546eb0cd3c5463f44d225522633320f1b3ad6216323162eb55a2d7f1d0c52255e2bcb11626f3ec40d82ab47883aa475abcab23681a6d7e27e11aab63a6c9fa3693849d62559c60a1e45590b4bd8c5f1567178a3c41e6618a9775854937078d89793afeb61214bb14998ab63a6c7d8ab2950b46de282a3c5495e41e3675a4e18b2142d2ebfa48216fb44abc35912468499d6774bb143ad03589522655e5584498c8b4bafc3065a22e7e2228ec2c88b16663348599a9711944509a886b66abcb10d62d476a5938ab222a581a3e6e2945faa42358e2157e9b0be1e28552aac4868e4985491a9ba433324d164249bc4521a8a5d732b)
(k 8 13 0x49d4a8f1567f1560feab4db1c468fb2fd264a8bf3c4ab478c52fc8d26e891823056a52a3c5a8c18c9f695a887da0e950ab52a3d9aaf2c642e7e3f5821345f2e460a545c92b4d12a17c535c8534cd03a388f93c2c40ceb4265e15c7f0e70b2ad1f37a88951a24ad8c3fcdd0b66a5c4b8a325cab3b90b1138baad1e4643aea7112863ae6f715f8bf1fcf725c3c572c74d846956788795fa8c42cab26e7e60a5c52d4e558c14db1c28d7e11b3f53bac2b6a712e9b8c8a710a9b7897ef72f8c728caf0eb538c74dc8c75c1451891a341dd1aeb5391e4dbc45195e0c646a8dd6bf03bafc46a9dd60eb46a9c44afc9b7baaece12e1d64ba048d51afc448889a2eb13d78a151aa72565f9e255a3d9b1d))))))))
(br 130
(br 99
(br 74
(k 8 13 0x6f97c4c29a5f2b3ec7d9ea35cb71b1ae2c4ab0bea99592b4e5f61571f29e2ac838fccc96a4efb083548a955cae9a7b09b998f21373345838cae121ae5d9371f0ab2ec9b8fccc93bec508b5c7d11969172ba68fb0be978f629cac959ae7ac4e7e971366b92d2c44dcce5e44cfb0ea9b518bb1a280a6c2ed421372d80a8c2edf71b2f82ed4e4dcbc26df71b36854a4496c0453952d123e539f61f52d6bac4f7231ae539364e448ac4da44c235632b26e660df2b0ba46bed5ec113608da8d356d5488ca829c952ed2363611a388ab555143d9762a4af958792bc557dd364e162972bf3912e5da6c53657272a29ca5680849a842aa0d76a99693946c4b692a0a9a9c91fa2caca28a10f645976b19cc8dfb07)
(k 9 15 0x86a6ab90974d906a9083688910a3415c86f2669fa46835884d92ea906f3ec7da5699a0e0e174754ba85ea7d0589727ec4d1629ca90539b626fd1621b5422db1b1ed52f59f8a72a45491347d422a5364e441cd572475395554efd91846e72a90a72669fa0d52ed13f0a12a50763958a911739919231be36fd8389aa670d47421b3953bb582851f69386d4353612278c750d2364465a9f939a89b42e9412831d1eb3936a9d5226ca9236a7292475524ce1b0715286a5d42d504fa5741549755745054983c756220e2c4a92ae271d3b93f3ec4fd6f2b27e2a6670741841d6c20e3f2312613e6b8f9f64743b8d69189b0420d164b53920df644c96a4e9fa7260cacfb35c1d4227c4bc4cfb0a93d835a7d824bcaca0a724e61a3c457d6339a48f1444959f68dd0553075c867246b713347e4683a849c83593caaa73134893e44e3ac12668f91d0f19192f2b11d2452f330c199a47392189ca6a4e61ac13589cc1c9a93986b0526b94d838d44a110791a0c46e4683a7c9193f4cd1b2f855cfc91a0f1b50c74489724fd234648dc1d621b48dc1d433953881a36a7036c6d4ea120648e7e9692b848a78dac43d88b4ba0eb91365089f5cb05ae8d))
(br 104
(br 93
(k 7 12 0x1134b9ae44d6e93a8441aa4939134b96e4fe0e46dae2dd075484191f0748d621ae4ba6ca92ddea7d0d741d4235d36538a754853c8ca0c1dfa2367f24619ca799a369b2a5ea8514e29c5b92e754881e54e5bc8c3ca7f070ca27cfa974c907256830b7a0c4d12c513e47891a9b1f2a54e1f52e26d353f5ae4cc25c8318e9b273f60e95)
(k 9 15 0x12305ba2e473305396e962bca5658a514aaf7dc9c81886a0e6b3ee4e8c8ab2fc22eb6b709b2ad2e2dc6781a9e4629e360fb46cce8ba9423e7b529097d8fb55a5c2068b4688b25d5255afc2b723207293d916b723e26a9e974256a2697d8fb41e36afb1a4447df6918516b66b0a557b2c19d5219667305095282eb149523eae8cb9e9f41a54aed57bee4e48c3fa3e7708d9a8a59ec5c5f9f6304a565c9c1fd1a48c95296e2a7283078da7c23693a94e645893ac48da0632e4ea533883c6c14241a94c139c9d3e20f1b40c19c835486750c9d7e45c5494b273f9094fd3327a4ce9b1719629aa550c9c869fb075783fcfc4694a57ccc359095f8a56590914a7f2bd07271368f8673052632cff035b816f3d3f6134b1fa20e5f5487e97cb73fcfc4d884afd265363f03083498718f9f72708d3166e1fa754a8ab0eab12dce22dd490cf37116849c57e226f51623a96e714d91316ec54188d3f4a914a55a3c89a22671fb072dcbf334bcac99a361275ba448daa442512af13f4c8282a4aa4ab9fbf5093aa5d8a4241956e1fca74bcfc5b845d6c448f22caacc127e60ca45b95653c252f3315b359073047f25e561fcc165c9c91a7e182cb938c18b8b1282a98394f1b4693f15e29cb1cad2f0909ea0d6e20d5e5ec8fa56731363b91b2926e4dd0653c252f331233ba2e8394f1b0d61268f1ac84a0e5629e361ccaf65c9d4b1d11a4adfa2ad1312b3f92353a5e7e214559cc4689aa255652a2c48d0a143352869539a9c60a7e5888d1bc5b529fe3609923e9b46adc12384a352eb10fd4a9374a48dc8d1aa7129ae83fc7e9a4dd294691f4ad1b0855392f239ea9606d7))
(br 84
(k 9 15 0x25c7d9dcbf1964b94e0e27aa5e2739127759237e8368cb2ec454a9f24e7584bccd278f899c8d1f49d4a4b6270111f9385d53aec5d9072bc974e51d2464595e1726315f45c4d2f0116e2bd4ebb998919ac96aa2579eccb20e53aee4e23b3717f331772317e2ac9dd70d0fb5784b916fda5852a46cb0c65053d52bee4e2dca72bc579ac226268397e8b15e2257eab99831c1c4f5f665a96364e465c7427d964ce0e631f64ce0e27a9f65a95d7170559ad7e27acb53c65a371f0a565917370d65f92f48c2967b274dd1f65d8d3e0aa33a36a711a48cfe0ce8d53b2d139c85086290b5137a9d770311741d161fc3bc9cadc1e3614b2740c1f4a183aecce41c0cefd83c6c33c0c3396341c9ceb5f8833acbb0fe5dcb43fa665d9032ecb25899c99877a59964cd06163335fa2d6e40c3a8751f4e27a8a5b1ccc5a64e23a5cd051111fb1c1c3a96f6999cb42e526113446ee475119bdad432dcadaa6a6c1e668b4b87b0ee41996a50bf20e9a10695a2c1c5f8ee41bac3d94a137529ddd64b837a029583a2c41adc448898f8d65d895839332edd6a157cac9b93e5b837abc9f838286271d20f2b172b71761175b10abb83a7cbe07f7da7c255f61fc3fdbe27390a189c745796e12e5bd942dd733d3f8a491da0a22972de672b3b81de2695933266679babc4dc3e9dafb3fa5c9988b2ee260fe592c656b711612aaf758a6cae665dc1d062cead99c5dc1c89ab6162f516256cea719595b0fa3aa83338ea5d360fa42914512365d07d2154241a9a48deabb1da588a10517a9bd0a174b12ed2a07f1bd225d1ea6d6a93d1f41d68d944ee8ca0e91282b90af19d42f546ce411b9ea82f12850a628b7267410daf10eb1ecbaa16a8a1292b13c4ada674146c754f3f)
(br 129
(k 9 17 0x4fcc1359560d71975cdc51916608fecb07f9f9825b88b3052f1313611b46aac55cdc6d5384693736a9d9614a6d14a1b5828d0a12e52e27e5b52bf6266724e116b12ac45a94ee3049a9fa11a7eae5268b4b81c4c15a9629723ea55b82aaa12949516a52d351f2704f5a90a3f516156a53acfe7714d304da2c4fe294b145adca681b542ed4366ea4860bb4fd1167d1fc93898c12c52a973a8b1294ab1da57e6649a843fadc3a94249a5c5f85ca4d2e32c9b2fd6e8b26608d60a2337126975296222c9b1fc935b9b4cf2b05887b50cac2e427a865689adcee4ac38c4d1f23eb74d91f2ac8f92b4ad342ac973062612e3fade568f9c41ae5645919558b8ccdd73747846c251b3ac5ca6e4493775a2c2c495ade923ae6e6d5f8a53145ba3686a34950d64d9d68d9b48d835d45199b8952366d89ce54e910a14a92e5b94d084982954da5cb78f8b713655c2fcfdea97899334fc62d4c2454a1eb51509831f07d8fa554ebb12346d4e4bd2708553c8d7e2ac9f94b52a46609ae6e45d2722e93917285119ba9493bac26e8b3594e544f13fc8c86a3224e6d9bb05961fc5fa5c8d8a6d8d1e65c9cb197632cfeb795945524a8cd49bd041ac9b4885d93665a94f22ec65d8e134d2328489b14ebb32ea3231179a8469b682c18fa7c9584692b1f07d2ee5627a9aa85418fad69a176b5117372328d8469425a9b6525b1fa8c85dc3652979f9374ad130a332cb71713f94a6e0cb45cf66b190de4fcb71b1519aa6e2854126e65d469b1f529194ad1f12a5ac3447e6a4ad2afd1268fa3445c95c6c236a31f9a94b4fd37949b582052d25371f099659fc2d88d358a74d8851fd969f11fa68c15461a26c2368da8a9c3fb2c5d8cb3fade7a6d22e3ea5646d7)
(br 134
(k 9 13 0x4bcac6b8d71af134b857a544b93e26d226ba35834b27235ede12e12eb95bcac5c8955896ad73fcfc95a264ad368384cad43f936956b889d2d6ebb09f6083053f5b13e27d46cb18283aee464b45b9fc5093ebb09347cbb96a5c2ed3e13e8d25d6e2ed42c113e5b91f2ed4241c5363ea14aabe572707521480ad4c1519011373f0b53d9564dd4446b052e404912dc4056a3052b2ad1aa157907162c128cbb14628576a727e4ad012ee5a244bb60a5c5597630497958bb83abd2a2345f92b56d1f170bf46937071064797e256b52c47520ce22e4bf468b92c4832ec589d43a977074da5c2fd6a5c880ad4c10c146ae5361728d176b558add17330852bd422458232cbf458b911e45d2765a0ec14f84893e5dd44b8a22b912229caa579164fa85aa32d2b20c4bc04544ea4189acad232a260c9e02770b749d1e5f8bb56e0e9f5a81231947cdc5789f097a1abcee22e3b8b94bcd44195f191832747cac9b9398b87520e4e45d5e45d274fb2c13253939122be32a712e4e51a4e63213e5d9235113ec193c1d2aeb)
(br 79
(k 9 14 0x28692b710725ca4cb63eaf14a608cb4dc52982b7579432dd2f4b20e5b895314b757ab61af4317241adcfe41ca4add773f0a512eb93fa3211da5a843c92ea511e5fad4369094651daea356eeb0bf7e88b182529fdaf1b27aa2aba56eaa23ead9cc96bacbb28a9c9d42568a9ca86a626e592c69b8eb65a026d14280a7e60a0e95a08a5314b520c3c92e41adc2855e5d9d62bd1260914314a52d4ce222b93c9825915b2691f388792bd061fd966d03aa44b3d044ba8436b063e47e2295a6c9c48d964ad5e48d3d4acf10b79189560cb447d2efda58a7149b7bee7e27b5b0a99c54d4bab635cac57b2c4e45298341ae84894b19a6a5a2d4c528418d42a59ebee4e15b95d053912aa4cb4214a5314fda48713f6e20b6a511eb51ae0b68dada84db3d8d90727e9cc652b07f2dd4e445965a9275c8b74648d50cf5d7170a511ac157865abcbb17e30462aed1e1827f65c9e5611f5da5c52897c452f094fc84857976c54488f973630cf5b4b8a718b5b5c4a14054b277d86d3f46087f2ed6a4507f4ba4e3ec62a9d765d101a593f7885fd6cfb32e4e8d21249d4a49cba196a59e8b50db277689513653996a57edc43997628d2714ebb2293f49c53aecba9907f4b8b92fc99314f15185397f5b0c5a892d80beccb9389b18a3c48533a9d7669918d714f4305b53bec5d82ed42952148d53c8c4681fd574b3c45fc9cbb62a24509e21ae4794e9109a2e8bb24ca736a867a23e6b96dfaa50a72b72b47cda57b063608395ae420e565c838cad1e5fad450c8ba4f2b4669a14e7f196639ea9408f78906b99588f2e5f6182a51e2b9658b95f87896cb953a35d735)
(k 9 15 0x26e8f266bf2968d91b9e85f8529b45d47cd44b97e8d0a6956a54797e4bbf4588b960ade672b20e89922464ab4182c47ea7aa5a4cac75a673744d1e20e5ba342dc9750d1341e66fd5c8af65ce43f50a285aa1821b5e2b715b47c6429b2b99bf54a12eb932cbf46c7411e7f2363623e662945fa366b0114a235825bd5b9f8a4a7a234a59ad6c16d4a7f8db5c0ff3f3acee176fd838424c1529cceb162bb162751394d460d054d398a691d76a19394d3ac999d63aca5c7ece770c1808c123f4d50c9c1062ed434d93858a0dfb07578ab4444586f3fc6c2adfabb6b896c0496c44b11fa8cb04404a6c4666464fd5da2c4ccfd0e21869b278f8633f576a11fa404c13b4fd52956594b2c1cfd589d52e304eb1d68dc1d330ab899f683a5c3ad3325caf5088d226fd4650758a0c3064e3f820dfb334582c5075d1434d758889434d3ad07578a123e692c44cd16590fd1574d47a0e754bcac3182ad4a4ba0f3905b529824bcd5fa3ad07304899f67598283abcb08fb41ea297968a50af23d565d12e7512e5bd3347d5e539a69a9114e2252b41d5e11f2b41d2e08f95a5cc1aea4e8dc04469fa1acab20e8b9f84d5164d51f5b29c7f8db5e2e95)))))))
(br 85
(br 118
(k 9 18 0xf5639728d13e81ad481a6646e8635cc796a5427ca75084daa45d9066ba84ea5a808a3ac753e6720677206a713f8db5c4c51d5899ac7468a70fb20d9ac718e8d8a93d546d74a8a926c1063aa2cee4cd03339eebf11a42a9c29a969d4b513f338ee8554b5c50d062153653b1ca32317e15f473b866a068d214955390d40c9517ea97b8486820bb89cfe5a50e4695236d16b81352ab44f546ac41d536a923235cbb2464650da23ed196692d0ab1954a558e7b0319cc27d5e8d13f31a15423d41af21288a114682850ee2fdee05f44e6b1b0be89a8dae48d414b58e7525aa0a555221a579dcf710d4852a0eea35489094516d75aa246897240c81ae43baa454cb5ea668338a34487ba5a7b19d36a93a8458c753ac50a0516b8eb0d2566ba2c9f0711d5365caa56a48491c0c5d9096ba473321689a333f23e486276f1413a9226baa48f8fd95a3223ed7256bb89cb52a970c7488426072b1a31d1a263a442e4ee4d9969f9a8848fd8ea369088f32e6a9f1964d4f54dd1f030ce3b91d44d2ed11f6c73a81d4ef0322c848773ee4248e1a50c4dc8c46937418ea7c3894ec74287543447a2c478f74da7d6ac11ae4b8b88d71af2ba0c7435e7f1954846e32d71ae25cbb7d91a51a544d86746c8992aa36baa6425253716444d36f70ee1831f478754da5c65a564a52189a4623e6e671faa78191b20629cd78dca42bcd7448ea19d1b2111a1369735e661dcd729e371d15e29cd78dc65a2a5)
(br 102
(k 9 13 0x8198ea70ee06b88a558f2b057d1cee7b8fb0ee7da558e05568a64639a28d2554f3f0830cecb4f8234e645c5c4de06671165493ef75f88d08541881234bea11f63ec41a34be9563819d760d13dcd58e4a8a19fd3e992429a92a19da2254d163a354f2311a4ccea1f6a911a425f6d11f64cc9bcfe567762840aec7512b2574d3a9dc1d4bb9a93f2ee22fb4a8812028d4444a4489771196c344444ad36968983fcfdf62b73d10a62cacf599c5c2548d958468eb1799b451e1a2990998599fb15a28d11a9553a5c3aa0212d9aa553e41888a42d1222957d8ab90d4b92d4e462c762f1f1358688d8c88b18a8113f46b463b374784293546a7c0778eb153246c5507919e3ac546b444c91a9553868a4443616990a3a6f5590a341d68aa904c91b1d68a06c51a21dc831171d11a53a7d32264811ee832355226e673dca748cd57eeb09ea664acfe8f14226e78cd465bf51e1fc3dcce9723d8a818b82462e4acce8f29e0618b211231922e25e56fd22e20cee13788abc88a5e562ec918ccd52a06795a5c830753b95e9526a9087795b2d5226e7dc842892b34883a087794c6511047cacce4251941881a7e8da9d233d0ce4ddd611e671133ba6e835787726e8f4b88ca454f352360ff377588322e9ba3c4c9dd5e0eb9ba3d2e2349fa369153c75a2a5)
(br 126
(k 9 14 0x2fca1282a9102868f75498e7b1166394e205729712d4c9621323b946c791820ceec735cf62e52909697d763aac52e9510391a5a345170774bcae8222e81256959489922e8103b92f2ba08990ea9798aa44b932d18eb1422c89962676882fdea6731c475ea0c31b9ab5d52254f54a4639a31d2263dcb7b5e37352821af139a90d94a3b3f2661167735cc7958af3dcc740e3f4d3d85faa440d7ed1103ab9dc23f355053f1717ef70813fa9c5093623ea13450617c9f20d2a53b1e461a25c9dc5889508628b44ea9b0d13aa3c48a9c5491f68b5d2e0a0c75a27510395897488cb344ea524b932d3f3560a346b8914b8478be0eec18fa269729c4ad1948d961eb418999e060cf390418ea42d047abc513478f14cdae8b23a9a9434acd71ae5b23a959aef5a088313995a3c33a9c51b5c7b95ecba6a0435d0246522958b89c89ba0c4c50596af0ee4da5c9593123735789171972b12b1ba0b5d52a5)
(br 134
(k 8 11 0x9709745c8c3dd338eb04154a9448854b52e22d2d91a3411e8d4652e11a974669a4ac8911154c645866a948971aebb88cb67e176d7176a71324694358b1c9486b9372d14d4358a5e460af8f9dc8ca6e8f29dd69511f4ad23a88d732ca990871404c12a2609a41d709a890948ceb80a6425d366588b478c13b9096bac66a15e8d1d6832ec2e4ee750952ee461dc46a2d2ed7948d71766ba245d9ae970809dd198fbae22b5)
(br 122
(k 9 15 0x7781c7d17033c0d4b19262908c5918428bb35d4b358d89715258ad44cb1446e561533346daea58bcf46381d52ec58b84bb169a22f239486b8b14bc8c4c84fa5d02c59acb44644acce2bc6395e8913e3a8ce97ada4721095a5e2f2da0833c84344ce3dd06345176ba9468cc49ca56345af23949171e27911744d238199caf2168ba4689bdc3c4d7528f1988a1a7cd791c6c27c33ae4b14b86720cd752a149195425c9f35e472d9a87527c0cf23819ee3450394c2c788af31e561d49f0a92a99e07192567b89f819434ac5191633b5e6651cd719647cae5b17a6a342e52e2c66227c3b9ae7baa64622c9f136c76091b48490a644b53290aa4a69214b52e48646810972be668db458a232286f13f878a367f3147bc65031708d946624de42106d72e5e2a915e2bc8b9993d1de36d1529313c448e5a8da7c998d78dcac295e244e5a20498aa6664c637170a758942c7152638832bca75292e196a931499988f717e8b2367ba7e472118e1e4c722e661ae53bc478abf31117238db451b1d)
(k 9 16 0x1dc46d5785b5c35d1a3ac95bc423cbb419aa3214e09b4148432ca71ea6f713c4c735282a69334ac21256514dcf1afa347b95f5351b1940c5c4188d3ba561dd2e27ef74d83ba25964cc0ee44d0444bc6668b0775188d2148326ccf3f0ce3b889bc5239087724646626679fbdc4493653c90d5cabbc5233bc6daea915e26d2e2bc972867f26ca0aa5199e847a6eaf22c97888a72247f13744d2e7508957916225521d644e37413c4fe5d0fe578339d52e35d164d3b8758fea711b45b5c3f89a1654e9746b449591e485ae4444dc844d91e23573354f8234eb57a0ca08eb4c8eb25e229f08d519318d89597e667b895ccd2ed71aebb4a941202992c42e52e177316bc4552b50f13ee420972a44ba7e8a818c83ed3e95bc44f976b58887b875c5d5e25d031094bb44eb472065792f2b0eb3dcaf1ee84a5d2b01033cc5461fc84abd123ed2e9f46919044c6e82097a0a7e1299044aa64268a9454497958a75d82e4ee2fa5c8d890c24f746e828c91b4ade2894fc440cf0312ed195881a373126a5cc847b97234663110fe3ed2f094fa367a2bc97030a35113ad5e5d8849d52e950bf11380a56974caa41f695c84ea45d21469171ee5ca369a424bb22e5d9ef2313f7da5e6a1024d2624ba36229f968eb2bc5391e852ae2985f4b4ce3aa5c46d1a5d8a3214bb9192b4b91713784a5cbb25645d96af1418bc6c418bf9bbdd129f0898d92d46ceb5f84f62e3ba255e5f4226262fdd62fe476713e28d7e757b8670ea33cb496a567726d2ea909b25cea45c3f83acbb37579dc3aa5d12112af25d4a177330eeeb11e5fa2e3b8bb53c6d3229c4fd099bbac2ba799995d9fa129746b463ac5))))))
(br 139
(br 106
(k 9 15 0xa74699afb88cd475c34a5a3615f1f759f72d0fb19af19a8fb9ea1a1d683996af4fc8f9690d11f2d17e3ed2e3ed1f4d3a8fb050abd024a90d54bad0747091c4ca7d349b9073d90847bec57b2c75a9c25c8fa69d47d89723eaf29dd6838c84492f4b32c8c94b658910eaa19bbae1b3912d638a51194254a43542eb478a114ab54649993354adc50afcc74588f2fc3c54a464f1285d6835783ece32728eeb08b47ccc848b72a4b92565a23e1a91139868b52a4b7a69d42bd098f909a5884c7dd6424f54345496f2d29a96bc666834bcac5a8a509728e467da544b97e8b46828d6e5385bb1d424ac5ba2d2f2315e7b8ad9ee2bca128e668d45afc2fe962fd16294af95bc4fba68a725c66afc2bc97a5a84fb09ba3c25d1a66afe668d88925c6591ea5a5a2e7a2fc47ad49b97e212a5a3e56970b799a4f2386c0454896cac102a52a632eb4b822d53330a754bac75a0e23eb729cb432e4e15e4b91e42d6d1f102a775c654244c9a8a5a58c7959d6830d64cd164ddd68f05ba5a36465d6a77882672b4ba04509311435b9a96e8ca2d7f1d06691b354f5ee48c8329cbf09ea945f9e6466ba59071eebf17f034581dd2e20e78d8d06af12d50b1c5fc9e562fcaf49c0f2a58c97e2364703658f115b9ec8c2367a41d5b3cafe364ad4111f508fe41d2b2d2572308f95a0ef120e41eb612b5723e3e0f31f54c20e3f571075b6593f53c65d614d8cc9c4664e7911a9e93d14f4d8c9357acfc29d5b404f59ec6c2a6323f8a9988c52552251c7f5c8a3cfcc77acb5f69f)
(br 122
(k 8 12 0xbf1f68f0589532d7da5c6592d7da0c45903659f622ccb16390851e7ec596bee8217e8b32c32e462b7235fc6c9688f50ca39f8a14b48d8dbee6a9f1415365a25c469632d638a0aa23ad344bbf4f1a5850b1c20ea141abc5049a9632d1d9071a5e297998f13ee372b04498252a8c5b83c4f2a5519ae961e254942c79588115250a3499a064197e226969910352d6a8c8a6cdc832534b1fa469073578a951616b036592d14afd1e291a345394214956cfe53a35e256d7f358db5c314b9958534c1a592e54cb5421824ad2efd1424192ef78c8adccd1b5f853ccc28489aa5123dcaf52889294b74b17e286a56b95b0a541d2e268b09799cac4494a17ea998c6de31d)
(br 98
(k 8 13 0x4ac8491b90a7d291968d91b4f91b959f71108d418ea256b51f69725678a428d4f94794854a0c54a442292b3ed1a9f88cb42a4973c54a2465b46ccb4ae52fd1212d519a599614a9749df632ceb3ee8e95895bc44094b197e8fb107759f74709728caf7da7c2652e12227d9a8d57cae5b4d2968d853c65d629c78a5a970d24091aaf7d91346ccb1464b52efb16a789f6eba387f3ac3c50952a5c25ceb4694a25d9aaf9583c502529b45794a3ed2e8d808f71970328c5a88f469e246c57a36fb9f9b44191a28d7e890488815ccfdf6971f620e32236519972324e8dbed1a46c8dcac3395e51a36fb78a953f351d6102af09fab68125665a955e8316395a5c4792e25d5e538972bca768952eb8c857d6d2b20eadc6d7f1d)
(br 90
(k 8 12 0x19c32c8f52c044457e47a7c5f91e3ed1315ecb2567214278a228b2565625475a6e8f2fd3f351352a6562a4ea2672b20e3ec5891aeb478eb2bd96950b17d996a941890d048da56485f6758b960cd47587f4f48d9d7479589526a548feb97dc453e28d2b32c4d4a999a2d1b6bcb44b9133b834a5c9f2dd065f8a36b8c124e9712e5f8b141abe5635c235064f9af110ee4197e518a5a649f9d51f351ae2647595d35161ae46b05962c43b91e751962351e8308f9a88f88a7dd70d)
(k 9 14 0x1d6b1075a57359692b162eb8ca5c0af4193eeb8c85ccd6468d08d41922a69230ee29d461b4d74b10648a2c0ea8f4bcaccb9aa847892b4b8a12e4cb6085f99653a4446d4e4b93eb9918830bf2da5c84850a9c974889120c975cc8d0a05b6b91b32ceac11168dc1c89a569705b608a6cad2f190836394e4ad2e505354fc8d2afd13e2fe1a2328d2fe3a246fd4a427e5b1112e27d1b4d4a8af09953bc44a8895787da248d9229cc8c4767a19e32eb53a349b9f629c2354e9f9188127295a3512a113e255521ee913ec4abad4e9714e5187b97d3e146754489f1d52ebf9ab341fc9f29e4606775a9d2e127a0c043accb4fc654244493c05f634432d3e53c8c538eb2548f29e32971a288a42fb11b9592248495997194fa847d84d3ecb6cdd1e2449ba7d4ef19a86594d14241b2e4e16c8b32dee09fa5b2c68a9c40848a3caf29da2a114e971a248850d8d4b3ba0dd7192269585b4dd6211675a0c46dae5b4291b4ad1329b1923620d5e20cd745d0c899139ca5775a5835e871b3ac49efea1a372b9abc63a44cd7296a70ca4a942cb0b695a5c2bd9629b2795a0c535355391329c8b32e72958539169588365d3450cd53f2309f5392e2334b035d8d5f2b29623c7735d0799a2d0613ea7206998a3a5a36d72dbc5faa5)))))
(br 76
(br 90
(k 9 14 0x1365d92d419af110cd2ecd788a021d685c0409abfa2a62758973ad9b110ee0ee5d1a42b9c57e3ec38afc9b369d7094fcd4969096aa9a0db2d8892746c80bae6a262f510646d3e6baba404af1d69f93847c9d0735d772d2123ad2d88b352a19b11202336232d54cac5784d8919fd772d6b9011013b906972dc95a0241afcd75488d21689a0ecd0cd5b835666bf338a2b352d3acac8396ebb08d11b3d6ac0412f3312ebb2568d95c7396b5d1608385a5c9bc8c95a7a2ee5b0725a2fd0766c4419abf3ed2e4b4cd91cd48fa0e41e4612acd9592d7dd3446d7e46d36d54fc844869a4859a23d135d9092544788b08ba6c2d7f374f90b484534da46ca5af0308b99a4e819277592b4d5111ae446564acbb35e273f1762528b41a570719623d2e27c93c057e44529196a1cd506eb968d72228b22223cd7ada5c8888335e533f19613345d55064f97615e459dcb749c979581ec8b2b8a939c85af4d08f27c809de3e11e9795888a0d015fbae96202958778585ba0d0135d168913e5f9114fd5b536560ea7729a9f858752667ba168311ed745a5c49ce629a3accd1649e170717e4784ae9b513ba5223d29212949dd0680bae6e252b725c22d6e0ae85a2d2e8316ebb1353bc044a93626d162fc9b84a7c25a9fca5ea56ca8a033584b5e470d)
(br 95
(k 9 14 0x8eb450d0549966215281d5d273dc54a06a79190b4bcd491a0695a5222e3a0be53c6c46cf72fc2c85a5c5490640c9f53c8e6a8510d4b890a5d523dd0608b91c0c3dd5bab88d98c6d3e22cf721690a3e26e47031160ca2a4a322d1b319ac6dae247212430d1e29892390aa41af4b4595e4bb463af507112b90a1a8eadc8e830c8682a908b90921819298683ae6f212530d51d54ea13ea2c84fd1a281a1b2913f1124286c750a4a5ea25711075908afada244591dada567d8a914d9bab69f85a5c076d1539461aca71ee835489728c8b20c518859e4d13f5ee6b4fc8c8688d4f90311a2ab449f5384d28246b4552eb9ab34339233ac81488758eb4bc744badda220e819237ba1426e83d0491c7430d36422da9ba266aa31217d866c24f785a5d3e09f4ad9b1108db36428091b7ed044ad2e7589b04f919ee3618d217bc741ed0748d467b8fb4ad2f2d54b14809364ad014692312f4b1078e8f152e9a4d12e83d561646c2572748e124c637350f728e4641e37214f891a8c99a2c42d2e83abc8594ba6bde1a4349111fa690d91a7e06d5)
(br 125
(k 7 10 0x234889a211b2fc844bc253f3d14d4d53e2229754cb45da969f8a9968af12983aee4209f53cd636f511f26b1b0449d68d9ac253e46c8392f2d5485dc4d0109aa354f0963b54485764843ad0695c45522ec4d576af1065dc45a2485110bb4acb42261206746d12bb90cd58ecd)
(br 120
(k 8 12 0x26c32936a91362dc9ba9853d0c8593575cdc57937133b9374ae4ed110646d4e41c9b35d1308b54a0c40c9f344b6a742841b5d0352bf465846ceb53cd53e4dd1332c2423ae6b373ba9e0622683a9d8e29a9ac840eab783a269e90b9aca4226b73a8af1712aa9e6a0ee93d2c9b94f3552c75a2cd1030bba6b451b98823c9f6594e48daf1b9a865a26752ecd719a35cee9e91ad19489b11ab70d74d8cd2356f2919635e37359084dc8352b5c9aa7c20d962632109f46cfd4e26291a7e652662ee468325daea91765784595f5309b339066b9dd4a16e8b25d1ad18ebd495a36226c78091b0bb63c4e5a4d44ad964fd4ea90a1a254f5392b13f8996d36c78e92b44c63c1c3dd074f98e9b13549d3ecb107638bb3ad1b4fa9e42d5)
(k 9 13 0x7a88d9eef568a7c345ead7041bf58e146f56bac4215a21aef5548c51ead7818fd3d4428fec54f8f50f554a8c86bac6bc0c7623afd6382ab5186a442aa5190a1a436129f13e86c05aa2448494d556429f13e639a31d66a9c29da266826d173f3dc459364f9af037a81ef4d90a7cd162adc3acee2ecf741a1a2265f15252a0d9a27c832edea1ee5da0dfa1065da7c8e96e5db443f47bc74ee3dd06a962885aa45da1654bd5ae176fd15268b142ed8e1d691404bb86b541a2c53f5765f23a2eda22ed8ecd538f53542ee5623e89d2c80aa2668cd41cad52c596a5c839354342ee0e957e883a559a43483a55ea6a89f91657b4475c349a8a74193ecd04196e964d5162bc97958b74d6064348ebdd0385bd48e8af25d073ae4225ceb12eaf86b566e0bb638bb53c344a8a7638a714e45b463a2169709badb1e56344b70be4ab1c41d8e68a9d7617684a553efd10d345763f483a0d8e18f1d26a31c475352ab45fabb538a74fb34106975b94e2167ea2cd113f68adc6892aa75d84753d5db441b48d948679ac0dae0fda08a79aaed3ef508db1c9f53b5646a1)))))
(br 148
(br 99
(k 7 12 0x9b305071625092b35d1b230832347158c642c4a1246b99a846ae4838a720c751023aaee46a14285dc6441c9b3a90605f408eaa15dc8d2afd09b1f6a760811baaa6d1b2302366a9b8dbed72ed14e29caf4a891a0e8d50b340faf10bb96bec8d05dcb52a975881632d4a8a725d1afb5c91b434959f66b9623aa5c4d9768d88d11b137888d7dc1d42f5)
(br 104
(k 8 13 0x9746b146698a3b52a075cd522cd066a46918d88da451d33b151aa7078a058a334ed4aabc10abf3ec459f6919033dd2e8d7aac40ce57adc952142dcfab10b75d8b74b9d4538d745a35ea1772708f338eb0f58d9d66753a359a46c0eabf4b87d9772783982630754b83aa5cd75da6c4594e8d0ea7aadddaa111b4889125cce20e7a22c57c2c458959ae8d4bc8c1d483236d73b8539452b1137b9168335d1af10678d93957bedea19c20d4e4bc8c25e560cea728475a5d2227eeb3dd07192561dcea1dc9ba3c19cd675a36a7489274d506f16684d8d712e53d551b230d77ba37190338fef58d9274fd2e2ab274e55efb76885bad2727e93c649ba4e122a735c53c9c579164dd13489de961dc48a35273789fa5c8b4dbc63aa5)
(br 129
(k 8 15 0xb1294669ea26ccb52adca71823f54ad714ec50c532c7ea1a9b5b87694a6698a9153858bd5af23122958bb538b12e42e5ea62adc3f4edab8edafc7d3611a23562f56b8f5254a50a7255222dca740b1632971370ea9795a322945294e4ba54959962ed4f237e8126a54bcac4dd134b9d429e46bb09722c6d9b94d1b48d91b5dea29cbb668672dc53c8ddaa10d7528d71d48d0d791ac426e89a3c9b29cce5d88da34fd6ba95ea28c065cf6c68d20522a7039a3e56a56284dd1ea5284232eb29522a766bc4588b15289b5b8b70b147a2d2e05bcad3776a1a8f09786a6c6693716f2b7687ba7e9b2c47ba861a773a822d6e9b226588ea8f5d86d29a7d12a8d0ea4684acfd621f43b9368d60c35aeb50b54d867508b12e4ed314b54b8589b428ca775b341b48153b15223d44bad5aebf)
(k 9 15 0x12e57bd43ad424b90725d5ecd0d78dbb42bc9fa5e32fd0fa41c97469421766ba85da2359a1da9b0cb338cd41a348399626cce5d9aea103ebd5363d5aef15291326ccb22683a0c2e6262de0ebb0a1668b776cac2de7a13675969dad75a89741cbb35c25c752ee5ac50d7968834ad1af505dcb52e15e695a883abcbb50b3409b5dbed4a508bb35d6aed4ac8415e95588c12e422e32b118220e93d556212758d0ceb8c85da04750d27a89b489233a89b6b8f55dac65a954b83ad4e244d74bc8c6b895a5d073ae324ac8b91ac4246956bb051a41ceb29c1d5464b8eb7b8752348545ae425c8b919d6b15f83290a4abb45799a08d3b4daaf0933b4da9722dea3dc58a2d0a25c75abd2a8310a4a85395e4ba550220e53c8ddabb05bcfd465d9d61db3f4b84da5ceb7b9d5422bc8884ba0e75abcc25093f58a0cbb1ee136691363fac47ba367ed713f4b95e284692c457a350620ea33dc50bac96a7e7ba5cea26ca309b42cd25891a3aa5dae7711a588a112e692343e89734ac5061464b9c41dcd2b13a858a5c58add7628c3491a3aa5cc16ba2d6b0d))))
(br 58
(br 166
(k 9 16 0xa32e4a1078aed3e464489eaf154b1454b343153e305464343ace2789829f5a8c7254a948468952fd23e8cbd6828d03cbed2a60886afd722ecf721a9688335c9b27f0b24f2b8ca5c1461a50642968f71eef58cafd5224286aaab7109868d754a8c9597e969274fe3290a1a84a5c84a428693f4b5093d632bb2564d9964849099d7e9bc0d42213352a465c0c0ee51b5c4b916bf26c84106bf26e42425430d5abb43c5524ae5a8085ac0e1242c8326c5d9425c56a4a9273acb709b9fa5d532b0a93892a4e52b51d27658b5284952a66f038c8c70b53ba5c50adc4f96a5085a9dd2f1f08ca5e1640646464b516a978f845976b731c5496a9795a6c458a163862bc49397723106eb4f8a119aa92d52f0704bcad3e1c4b945afe42235192fc91a563ac919d6a331caaa109749ce25095b2e642b586b545d8c75c8cb2fcc112b4b976c517e78ae53e18abf4345cb1d4621a2eda24ad8ef50aa25ceb4f89b4ad8ed550845a7e2fe667ba5a2672b4fde2f51194b8cb788c718f2d19c418a331d373f50b544dcf727f1929620e56405372d4b92d3dd7ec554c7420e56838fb848f74cc4bc0d0107795a0efd1a3099188325681a6ca09dc40dfaa12d484bee3e16a41de27db346b96a7dbb6421dc4fd52d714154a6c3b93f42536d124249c4da4e9768a8435e4224e7ea7c6baa65620c9fcdda2f18e875a4e7ea04938eb4ba541e2cd4fcd4788bb0f13bbad27958d726cb53c4839faa41f65f254837699b21025ceeeb11e4195b20d2f278e8f776845a0c478f741a5d9ad10978f8974a847b366e65c0e32a5)
(br 184
(k 9 14 0x1216a8a32a4689133ee421064bb4632a59ab348c8a13c4979592b35ccb12f13818345064d9074aa5c689060b6d140d2b4bc64f1262bf588cb31c7a92a689133b858d0ca941881dfc549dca34da5c4b8cb06f16d4ad78dbc44bafe6afd1422d48393575c645a850d2a970eeb5849192d51723588f725cbf20e9cad41c56a50c65ab0d09b3f54a4855209189a5d0d256899ae2de6f215087111e4d997031372114290884a5c9f91c356a48c91aa5311430d1315a943215f846d3e284b51e4c119d2e63c85f64ad3f137908972a44592e7720e48626a33ee7f6d27e8da4e4fd1b14a4bc9da3552427b95593a730d16a508b52854646c2fc8391bdc284836bcfd520e2b527e56d0b44deea94bcd632ed045b454a1173f27ef7548772a44188b3aceed114a3dd52d70d1529624fcf754a6c62a1a1ef352b626dee85cfd5252d3f3acaac9da3194b87bce465a72a1c9c3acf725d27ad8f7346273f13e2b69b638971215b9fa9f5284fcf754a5c939078d9767ba7dda25cc11134bcfc6bc6cf77ac8c5192b0a99fc2d2e355d61eaa92169f7bcdd4233426d4554b545492b4b8a9346462c4a92e67ef51ae4d89ab5d3726a93a032b4f84b9ee9b15728c9fd0d1b9ab5d5256d13077459d73768a95e21424cd373adee2e4b145c343dd8a12e33c9ceb2569aa4f1b11b9abdd423c5275ca7c4896225d42d10eb5192712ba09fa62cccce1fb4b3ad33458cd262f58d865a364c5fb357baa57f1d)
(br 175
(k 9 14 0x1038cbd48c825e57199ca5afd1378c90712eeb96825e5b554acd791c3434632908cd7a84bbd4a931c838a92d657219682a65b130a95fc6c2a4b168a06284a52caa925e57197ed048c92166854b35ea1724ac841073f4ad6e4baa454942c79695526f011d73917e5192325d5213f3ad464b98f2d3dd436586b54518a12a43de328d8d791ac5ea25cc70d791aa4c51452e552b5968a305fc8502a91a207723d2ed18c87790a959a22697142c13c4638d12567720d2f2315240d62bf7e868aa4a116a690cb549463dca325d428111e4667e1634acf697106c7146d79188f2fdd6b186cd420d522ed4a2ab194b54248428d1283c356a31df64c5075f90d243030b56b92d5dc4c96a1b2b4b90d31ca93452123296a068e1768322c638c7435aea310d6b98e9b0b52a51620cd75d881a57094b433947214353697918305461ae7712191a629b116975a9a45c89717e3d52f1954923224849617aa5d4260a066a103509375ac242ed2e548a925ca568c645b98e9f9134ad5b4b8a33ec7dd154a60c8682ed04dbc54a2e41d681519093dd2ea11eeb18685044dbb52e48cc13d576a10977aac45086ba2c7f7889b2423ae6f5309b999dc7588395c9d2ea56889b2c48fa0e9589b41d2b6a92b41d5b35cc17aa858e3dc688f76b8b191a3428cf78f8bb24626e7ea36b87ac1d2363a8417d6e3b99631d361ee9fa944fed2f56bbc49f9d6959131ec8b20e9f8ce3d9172b3b92b17595cfcf722d064ac7694a8b6b9334fc6a9c44ac7e51c844fdee25689d265af54da5c26dee759233ad462a69b3ac4cd4b96ac72b4b8f74cc40b3483a46ed45afd531d)
(k 9 14 0xf525a40e32fd434968fb63a062c72d909078692d46425d3683c850d11a668bf4661b0bb2b543ee923ec41cd79fc66da4865a2fcfb4ce8a434868bb25da319aa9094352d21b194844865a41e3281a3bb43ecf1548a9368b51e290b352e2a44057eb5759823c4fd5286d060bb5729f182a30d7459364b81b5db3125ceb3053eb51a23ee4223c834dde27ea94d23c4508ed335528918a7e87aa12a12428caa5da2a59a970f166bac7e9dac1242789faa540844cc196bd4a89d70d12e78885a5d7efd58cd44f89f7b9461532b1530b4b88398241d7675a7c20e0e60b1c588b4cac9f8e27a92b44e429b54a5e5a20440cd50d106509ae2173f1d72b4baa45da4e2948f75893caceb4bb463213f3ad696a85ad1b9fda5eaa912e75ac4988812a65635c9f9a83ba6cd79089b26e7749da2a57889718aeb4c44ba6275a7c41e362d26725e4e7588b24e973ad532b434759073ae922971b116b198b457f1d))))
(br 166
(br 40
(k 9 15 0xaf5088ca85da23ac74345791d4650d63a06a10a5cad3f789a2a946bd45485497ccd4b8a95f84bcac4b97f033447885d1b52e40d2b5faa6220cf272968f911939e2af12e518fb5793f25665abd9b212570307589f8ceeb66c754ed146b148195227d2b32e42216d74ad031430d026cd738d461a35e42a976845952bb12b5493786b5c4fe56818bf6689b8a95ccae5a12b49d734b4de1a9f88ad45387b92246498c851a9f628bb3ad2712e1173323ef7123275fc35723ac8cc9c45c8422d3e90c0c13f3ba8caa155170d2568c8a7919f6c75084d9972109b5dc34908a186a7d6a25c20d42789544194e4b53632c8ea9c3ba0c90a3a9b789b42e4ee6586d4d912b5123869079088394e2bd969f18e51d0b9fa0e3215f1f31cb916e57b2e568d54b54a58bb3c465c65fa47465c65d60e678c749b90665c664e1434dde31d13741c647e96a32c971965b92733a0e324745d1125c9064d99de32b5489735c9b16acb0ed3363278a0c19df613649d968d11aa1136f18e8cb1424d8af419972b13653997236a90120e2be568329c57b2d9a9f119838973c42f90625cf180b54979195bbb5366b92b48d968b90825e331f14207d1b576972dd366b89b35de34910923288b14ee44519479af370f5919e23d475976cd8ca9c2da969b891628d719c859dca79192142440c6542484d75ab2e0612e7d89fa5c8b106af3de32ed3d43393729ccb4f91115e4591b192327dc2506cd24e11a8b06d4d98a10ca746a5e4625c95997270fa2a49722ccd46bae320867f22c4ad06af0a7379366778c75a2a5)
(br 49
(br 136
(k 7 11 0x127959a21372b78a9420c9708d9aafd5229c9715268a0c50d4ef13ed4a41c4ad2e13eeb4ad071914efb4ab3427e6e3ecf14186d0daa51e25d4b840aa57e0cb57cac95a7cd10979597f0346b145487d897336569511aa912e2bcf746c350612d34a54b75d84cd2e5dcac99c35ae4dc3688d4b94b2b12e5da7efb24e0d2a5c363e47c6723cb795bad3eb5)
(k 9 14 0x119154f525a284d18ca5486a323ec4a9972b90ad490a3e24f37868b53d448b143ad3ecd8c8d13163a8d24e2857e7d85fa3f090e244c345f9f7215a893a56cd1523c912b50bb25e560ab277da5632242fb1431524892744cae3af114228513195290d4742861a90ad42d5124352140d42bf1098fbec3c8fa27cc70daa98ebc40a52699a89788891e5423349538c65ab711ea344a14a9034856a16a89242a112123af136aa48090150a55aa2031f0c12860668c6478895bc55224ef168c74838bb35e3e3c4b50af93a0e5ba0c3ca5e56335f7215282be031f1a2256613459b1918a27d2b6a89f4ad9b211e290952688c7345ea3458b1d46d04255fa2559a7a84fa0668c658a0d781878cd53f192564fc84a89830d5a88c9f6951364ad0d40d121f695cb5434aad5da2e47da32950bb81a1ab56a8405097dc7c32e0641de2335f72120635441b36421fa75cad03488339f675a7c9bc0de212eed12e4ad06cd68c654a6914a6a86aa4ebf868d7404142d531602bf3ec41d5e548cd3d4d563cb63e2025dc7d070c54bcac285aa62afc5292b153076a90762bc46698afb90826d52d53147a909529aaa11ea6a98abf0a97a8a96a9431069ba032b52bc63a15240d422a51af50eb578ed5da54538c725d063d552d51035395e2fc75a0c9754b147ba4e3551d758bb345f63acbb19641abc2f83d4192a3ac7326a5e564ac3c8f74bc7d3781a963281))
(k 9 14 0x4a952c52d410629cbb4ba559a20cbf6284aaec8192ad75a9a441922508fa14e57976fb0f6a14a85092a54a0cbb1763db5d6a153191194aa8450ad47a8832852a2a56b412e84da5a7d8af2ee329520620cbb458bb35d2ab534bb41222861b271e3211e31d0f24a8fb19b884ac641b5531d133838a92865721a08a9176b516a549b47da329518e4052a4acbb09736c755341378f11f678a44a10a14a93f2ed53413d886a44b9176b525a7d815e7166aee329534b543f4c5488b91e268942f595919435ae808d13163a31ca319a62a9c62abc6bad4418af9592243602d534820eaf95a546bc0c285ea6ab1c6aaa414f1d6291d7ab46822564052acd1036bad495a0668b16228d05da5cb791996177238382347d4da5c8cade561075da026bc8c808c55dbec90a222bc2b976978ccad2a2034111d80a3488ad43e84bcae220cd88a0d231920e4d83b93641a5e564752b6bbc55229cd7095964d73e8d235cf29b07729d228d1ae4891f29c9b4acd74bc64465aeb50bb5388ca466e25e566bbc60612748e1288849cd2cd8ca0c8cce490893bb63211941b36232b246465dad72821cd1a0fb2712246bae324cc3395f2711aeb5084d99c41a2caf78c75a2a5)))
(br 49
(br 184
(k 9 16 0x1525092af53f4c51f65fb343ad6a2563ed4b90825cbaf114e4fbee7e7b8f19993f81cf58a2d49985fbacf193d145acf47d8eb25e3278825c9f4a9a56b3566c445498a172548f7508838c79fa84faf50a95fb3425d523dceb5fb15031d04fc8490a07199e89e8fb2146446e7b357a846e5646e7b211f69ec443c6223ee42041b2d3e19d1f4725cf713f33a86a78ccd59a56d0315b409432b05ccad439abc5fa2569f0adabcc1939d6d109124ea1958eb3dc975492712e49d06eb68c644d9379a9371524dc4e4213f6baa49ba4e49e029f9589ac9c9bbada2f18ea948497e4456a789ea485113d4fa23678c448c8f13ee37350fb256f188853cfe32a91969b93788c0c528f15486597e8b27c9b0e2975a8a7404999d68306b29cba4652741ceb3ea7d43219e88da5709078cae7a2fcfb256f19ac449e84b98f5b9ac647896a1dc9732d1341ca7508a15fc859a0814bafc1168941ceb9ba329aa841a52e27ca175ad61a116a54fc95a5c45c1c54bac529524fc6b47c6594f2750c6425d7224e90d6d0750afc27c89b1d4212795a7d4a50d134ac4494e659d7371ee8d92e26ca79f8cb75cf552f18eb543dd278e95b0a945cfe4227e83aa4908bb958f768a944fd4a49d3f54890a94950f75292aa989a5c226f746c2167a4aeab27ada0e14735484839ae4853553c6c3bcae7ea18c82627130657091424ad830d2369f895cfd3138c644ad0612f2b4d8676593346daf215a835e422b6a12a63b3326303262838a193a0623b5b2a4b92d52f2b5f853a0e2458e2aa952d468a964f190c7338c7418c7255762d4a518f1b4fc85f6ed)
(br 142
(k 8 12 0xc12a442a845c87b9170d31d422429728489a6ead99653bc552d518e68952284a94285a5e219cf746e62a915e63a85ea62a3413f6bbc552093a3e8f75c64f168a94136a16a86bbc54a2e46aa858e2848d0af25ceb509e2a5688850659aa34225e21b52e2148350b544aca23ada21dc9b35de2a554d04485aa1958a13f3ae82a93043ad4ad18c8b92b6838c575aa57e0a76a9eaa90d7909a2a5788ed12e639762ab346b976850c7a186725d4ed5093abc973ada2a520e31eb66bbd54281)
(k 9 15 0x405211a2c520231c95c865acd0a94288335d2afd08cb1d066b8af95bd408368c65011762ec839ec859a0fb3e88db69039ec85197a8d7233030bb549e32b7ea945ca1234503629fa31c9722631df73f3ad9a2e444a85ea8690d28c7a99a62a9c60abc5f95e4b860c35aeb5348909a278b34fd0f15485919da244d197a92b1a3191065dc859a7ed044052a26ef18188d0f78c9e2cd689a54a28478bf4112419ae8d5492b20cd750982f51faa51018fa361f6bb90854a0c912ee32c51134b9097d91b7897ecd40cd49c976809191f68ca5ac740c5d8a180c8448a030d28822d4a4051a4ac8480c34d225b1b2725da57191019e91a9688332ca72fd0766c84488eb25e5680c36ca12eb52a47da548090d4ba84a518a29d2a25d72176975a921404f1529a4869394acbb8c9e21969ca0cbb908a580a066a4643353990a0c3ac5babc4cceb8fa5d0640d5b33cac8493d3363220c4ba6ca741e42bb40682d524e9992d095296ab1948829df71b1f68dc667222c436669795890a328b31c4da56976b85a9f7211f71b2564bc65764c52d0a568c648cc352121a7da5a41ca58ca42812264b6363450d4ae321764d99ca332c95c6e4365a386ba845c96b3106bc85315a846aa4419aea140a248189135e2623d3195a5c5ab066a0a125d3795c244ac9bcfd526389741c35dee8da95a3190a78d8bb16f2b256d79f84bcacbb60c8682ed)))
(k 9 16 0x54a3632f504bcae3232cc72a44692ed191bf44692342c342a44197ed17e8c7345ea2a45ab34c5142284a942bf44658e81bd51a10681883688bb1023ee8a8390b34468bb5ba3212e578ff2168bd435d2b8c86b9971981bf54b41080a347d4d88ccf49b5286720d4227f2d1f64192d5da57190af25e5614e65b350626d7721548a525c4d9425f99cbb42451cce5dc66061197aa5aa924220e3241e5aa1638548c73dc8b50a0c20f2d2fd23a88bfb8a444ad2e25cc791c061ad518e34662273237e825d37a0cac958d509ba4a3646c7848bb25c529aa29c9720deb3f04fd0aa7588f554b1c5089722c9ea84a94284e5066bbdd1b52b463249c9ccac25e571910651555489af23868cb294b514a5aadc5093665a360a7428f546b4448cfb4d99653a9672670b75ad522dccb52a0c2dd42294b516ab731d36236852a4c753aec3d5424654a1dc8b5ab5e42ed055d2e35de29b528c10976aae432d0a459eab108c9369728cee35516a186808da8646ed4298a26c2154ea125daa2d689bd51a1134dbc54b211163157e2946a94aeb578d5116a54bcac295ae314cd538a74691335c7b4ac8b06d6a94a9b4b853a1446bd45787b53b55422949b1aaa709b52b5de33f5488d0aa46952cd1420ce9fa5d1af5033a5c7f46b1446820e32af5086f1dc22dd68f08375936674b89b14b45b5de2a56888d14253b34549360b65d937233354e246fd50a143c446d4eb12e51a20c850839fa0e8d50bd43c55219c95a0e6f50b558f1d))))))))))
(br 123
(br 142
(br 94
(k 9 16 0x3044489b60cd4c509f5c93613f4e5415270a9ea9c5c94963a6d0a0eb9ba3663a9c44d8e9b9a88d8855ca9c5ca7d8b2313641c3298ab3758599366505340972c589840a9c434be9b10dad832ace6f0b0b13292954c83cdd03138c8b329c4d9661cd4e4fd1f57e2745166628c53981dd46c52cccb3721610b074588d11a8529536b90c542e0e4fd4e4db56469712388a025c8528852952eb92262625ca5089cd4de4fa25ae0c53ca5c918fd24ac5a0a14a0a249f9d662a6a4d4c59199a8d0d64fe264fe4648cce8b93f195383ca5c3292e405127f1374f6828c9231d44450a3cc95129f5988529e6f0f71f18e4b8ff1313eaf921a7a5b1b0fe4453f0b089d7cfe4fcde0ea8923492a32854f87b8fc8d36ab12310a97294ee53c8cd6d1b2028cc8c5493f8cc4d4e4348da174f0389ee7f134d88cc4c264cb0b1323c84bd6c4bcdccb351133b8ca8c936a52262f89319cfe247194dd3e8559bc4152891573f3594d1e249494956789c6333f4d93f1022266b5f22280d4d17ad9012029b94192acc22e8222e6f078d8b95249fbc432a2215b8dace83250f12f9454a4e292c64ad95b4b8972ac9f28e7e0ff4b22ca4c6d673726f078590b21ab121a2649f92c4493c048d9118f8c55160e2a7358089ac2e4b4111b80cb44055285828d030ba2a4a2132113254d1b01053a160e2a49780a058a1e48d11b5ae1741484b5ac5019acddd623493abe6548493a3353080a2d8a8c84b88b4c99462d048da48c5236422044fc2c55c066a4d26e929274662285cfc8ca1642e6a6291918b3718b070a340c2e8221662c1e4242e227924a46525588992353580bf646bf)
(br 99
(k 8 12 0x898ca30537352322631341da61429b0a955c650791a1423475918b31254492359aa44db0556246a708560a6da6ed15250846bc4b92c4c12866626ea18d841cc1418a9304eaa11e23c5722ad822ad620de671564d9d5428505b97c3f5c54205ba0eb655a851283a3626f511a5492355855a444d5e2990f12266a8d538f12ac24556a95988d4fcb3132559372341d42cd046d1348d569b06d41d4ed34c844d5641c3ac4da69b5491b0de26cab9fc4c4da272326e8da4669c1d42d5)
(br 89
(k 9 13 0x14b85afc8993f85c8c5593f4e61b1927e4fc7f8994b4e456d333f85bc48da26142589539882c6b735a0c6d7e8c8409d4a9a644967eab91bf44b97e4dc40d7d2950826e2685d045fac4504fe117235faa442d7e13733c2d3ea155842d3eab2e44352e1367a9fd5642d7ea91564d8ab4296e32c9fc2d2e3f47ec6c918ab9f8670cf3f9bc2d3e42d7ea13abb420426e46754b8429014fa05e21369e865c2e9e7f1369f5593509b9290a9aa041fe6e809d57e25c26d354089ac6d0d3aafc194753f89120486a6a755faad524a45f8854faac4d55e4057e2153e8150b3427d0226a3f264197373a932732e489875cdc75d4e322dc4dcbe46814b841d0b3a8aec2d33370912a4ea195331b27e1e6028389941dd641c4fccf3785901265178da057e25c91a64448ea22eafc4d1b101afc8d027f0ea19d024d9122468daa49190288a1532bf10b46d02449194dc9bc6d2342a7d56c5122328e622eaf27d0257d534a446e6a85cdc17285146be4cc8d4248c8c8f248a9c0cf4f8594f4fd5789a3648444cd66e0f32127b3f919fd564649ac043d49bada6ea7c6c5b93616e4dcfcbe57d1722e559373f3f95f1311729eab339172655e45d3e05f20e7e99297175bc2de2a5)
(br 84
(k 9 16 0xeb44cd53c51b2362fdd73703b93e5fc2d139b8a12b69ba627eafe36295e2751373552e09f62cdcd5698758859d6c532cdc468ca889fb1b5f8d5295e2992368f91b9b92d2960246d237e89f3f46b996a585831496b548d3f95e890fe122cb57a94659369789aac8d89f2fe46314a5157239b91b48c236d726de2a5808f18585097f1b17e69a5ac51372e5a6a508d98ca09d5424bda6d583835d164d8d53c51b3191b3c4d5288a53d556282ab1ea8d3c4ff5f25a789374b60f4f1e283abe2721107428ea464a11566517e8c9d59a2ac9ba727526e8cac48388d75875235a721099a5eb60eb33a6bc5ea156a11d683ad24bc75a7d42d36ac345f90735c6698a83afce21af1947d07418f53154e116831eaa125e260f589a0e8b04cbd5070b17e3d60eeb10742d2e6b90b5f9966e050a42f575a16bf1eb190ea2b27511b217ab4e1a14ad30a55bd2c2fe6691a0e1447589a2c3a94a9b18a528d31eabf3ac2d7220e89a16a104fa84be3b91341d0627c991d5361326d0de41bad4ed36a8d726cd507b99c343b9ae4d8a726daa14e7b22c13c7fafa6deb1309989936264755fc2de20c55fbac6b90d3f57f3317e0e31917238c7d370cda6c9623230ed33419e6ec55fc2c1d4a53152e20c41a244b94a771e29b3fc4d573f14269956758d346c8cbad4e464f10892956f4b0be578fe8b1a64c5e30b12e0ce831dd4aab898970972955eab21a14aaf55c65962b6558f565ccc869e30b46d7f17)
(k 9 14 0x4dd13083a3572f512342d7e2ad722bc80a16bf50b54204b94693205946afd56c504698a832866e1455365f0712e55c4e4609b4bc1cd727257d4f4bc4da626cd71ea448ee6b94f4fd371378a9457852aad8a0f1529fd7246596162f5156cd2b655b1446d325bb557e1426b34cab3ac24cbe18244aacfe294c1578a5172f51565b8a6c54bc4c34d4a295568d8d575a9c11aa53155e22697968f512e55b14a688325eba2bd561564192eafa9a9632cb050b54c54490b4bafd031719a3d51a19675a16972bd423ac559470b0c6a683fade7e28450b35d74b5f8852c4136976aae46088525dea8d06aa0c5f936754ba85a61633f13f4d93f5fb35e22141d52e42a8442b063212e78a348cb048c9e2b11074288525ceaa10ab41d621d4859573f41d422ac50956d360bb442d7e25d0769825e1642dd73720e1eced2ae7ed350b542fc2ae7ef14c885cfd07232eb50b34ee1d4ab17e2fde2991a678878bd51ab910a26c8d27f1927ef17aac42275b3ac85c1d5e1aa915fa85170d0a16a98a29c9b6094a35cbf26c6aa027ea646a98a202f152862c1c6a98abf458d52e480bc5372124a809fa354c590aae4608ba9502869562b6d36aa9c66afdd62962867f0d3c462aac7aae45ca1ad717286c1c315561e2992ad7e1eab9284c11430786cde1606abc4ab9e9eb5b1427e9ea52b5c42d0d50c1c2ae6a868a56ba0e9b26283936136d533448512c5adafe369f)))))
(br 118
(br 107
(k 8 16 0xb3212075145525896b2f86b4c528b50b92ac9b4baf4c7848344bd8ca5c48494b454ad3172b523eab1a25eafe224b463c660e16228d2f54b4c83946bf055cfd0754c6428d074bd525fad61b3317a688c74d95626e0e4dc5eae4c70c73c9359faae132326a3445aaf45aace522429acdc5995d52ca50226a94d2c9fb4e1a0feb32f50d5c86732c3ba333f21a5e88954c7d571315252a46485355089f4853526e2ce970d5a89892152c7c868852d4fd59a7d571b0972ac86a3269956772ce9e284a925c2e5424b90d5a9dc5296a5c97a8b09ba1d4246d0d2e56ab397899a6f0d2e419d5245aad7e172b50853d5525c8b94356a87054a4ed19a85096b358d972235192d61a7517e4356abd09aa26ae8daad3f0b)
(br 156
(k 8 12 0x47d3626e0e41e161370326f0b1eb0746c8c86859a7f25237370a99bc8c136659d68291c7e062cccb4de16ab053aac978f69b8f826e5ea92c44d94e468fac186a16d302e4a528a9aa463f2927e57e4725093a148d6085134c40a34ab52953218188d4b434646fd14e5c966638c740d2a295a3298389ac9455c8616fb054bd5f627f0b9b827d4a9a8af68bee364d440bd61a41cd32468316227ef554891a1d2afb638bd29429e7e4f99c255f72d11f48d3f7d91f53d3659aa55719)
(br 163
(k 9 15 0x20e9bb448cacc65c34c7162344c74d8d5548d14854b4d12e2fc65abd022a5724661a6398c898899fcbf31d364450d658b37dca47d99620f0b12e508d554bee7e32c9ba330b57a1c548de3f885b2d135784292346aa57eab0a1598b31a3079690720c9b25eb331e322cd564a4872525590f3f7d8899f73f2330d0fb2de523ed0ed11367d997031197db1cde136d310648d2d5990365aac2cca9a889fc459a92becfe2cc5494c8da0f2d21a295a2639671957a440a94a9428725df61ecfb20e7da84898a97da5c7daacee25cfb1530741846d42558a97da1c7d91955a5d6628c91aa47dcfc215422e4fb54acc91a6e7dc0c5096a41adcc72161f7298993f4de324dd1986a5cbe1464b88925d57130d12330d85c1c4fd52294a94b9562e493a9e989294c6da9551bec8690d81b2c25c4352e54a8cee3ed0744d4f81a6cde24663a069b21646d0b5590b46d0d5aacc86b2c295a620c81a6c2894154acd564d50d5ac4c4961626ab3252d189a06fb3f8fb1668cc1c2ae322f4a9928ab90c2c28c55936a913665a5e664dd1985c357e750d1859190c1294b71b237234d885a5c819378d94526e8785a84819194dcb98588ccde36b511991892a6e8c99e164de36ab59855c8c689024c5255c97a19c8955c2d7e2468cc2c8ca5b1b8390b46c85c94b88a92d50e495564b5454957b1123663c65f69f)
(k 9 14 0xd107b4d9970327e3ee06872dc419f634c8d4d956c714e34d194b92f2333f548cb3ee0625d6634c53aac53bed8e3f09aace3640da61370331cb391854c4448d29afc0df67f09a98d29182ab868c74d5f6344b331e32af0b5a697a48c919ae9611f69cbc6397231cd52e4ea5ec8d362950748c59a0e4850d4d66e91a8426e7f1c5662835f10d8fd2d234dad6364648ca470712549e1a49572bf8582e6168dcc409b50c6e0685c94339355063685c84505358d98f190a52d69a2d4795ec45f617f0b24288a33370977da231f09b6087dcd53759c6c254891adf64d84299d4e0b521632675997e41c8d562629385faac6b26e3f03137909278c92128b1f2a73188bec8ca6e4c5f6486822d5194dc08531cdd425aacc4651259bee6b1b26227ef59b9070b559cde3650c8c9457dcfe42172bf21b0793c2c4f6224d51b41e322e45ca373d4d64e0f2952d4a510a4a96a8716a1671b31e6a7516a5faae624841e54a1e4715ac468a0e2b90ce2d6862f57e4d0b52368695848a114a689cc2361229aa98ca04b9232ab7ac8ee29f))))
(br 106
(br 128
(k 8 13 0x41c26c4bb2d07818978697ab50cb09ba6c1e428dbc48f84d63e975e84c84dc7e9aa581bec9ea1a2966a40cd3206fb439354355627c9ea6a7da5d075ec447889f255f65f833683251275fcf4789f65fcd434cfb3c66a669355acc4539355596f4d448ab29c45afc3cb2c4c66afb4b93526a11aaf1fd57413c49aa7a18a9ace69afb52c5c8b8ab19abf2d57a22c26a7c27d125fc5cab17e1fe26bd9a84d845902992ad7f031275fc5c2d5324855649e2e9f0a715140d1a9aafc9bac851afca719a9f93af67a2f481a428d12a45d215c9095f934558951b4cd849e411707908fb0ef1f8b90718afb07b28e3e9b81a969b23)
(br 79
(k 8 13 0x4dc7c69c2426da70d1d70712584bec0a9359564bcb74dc7cfb9284d91b26ec721839352432d13655b349095b2069fc7d0716a3f93626b3146beec74d07f0fb9fb149ba089b41e42bd84c8c48cd65586b20dd629b235395b08d31646ab2b698c6d7e1122843e92277225d62a49515289122bf9893d262a0d354b250f13f9524fca92966296bd5f7171f634e5e34d1f2822966afb8b83149b9ec8c9191f48e7a929099abed7a27efb0a9cf446cd5f71f15344cdc66a4a2a44d98abd4867b23558fb1f7171072e44d52d4b91ac57d8fb4d88d1c442a6d7ebd1511d644c95f62257eaba389e9371f2fc8ba4e8fb4cf12068dcdc22f1f08d8bcc67a2d71f036cfe63179abeee311)
(k 9 15 0xc647d5649420d573d9fc441f655b3622c712516f298f8cb222fb3f81b647254a57f0314e7d97e66909a6847da6789f65fd347d97ecd92c5c888839d7295081dc8326d2e3ad4f1f1d67f698774fc9fc5c3bca57f0d0a32acde3f8a12f90b216a912d54adc85a5e0e1234bd7b094a44257a6387f8bcb45ea2e2a58f257d89ba5b0d65885a4689c850d12183a2644e1b3f11391b1c91a4241d1394a1b034d90b25a92c5c94c357e43481875cb61b071564952d54894c0cc7378a525aa93fbec4467e19b1119b13639114a60686a6c8991181a2e86b2c9293f86afd221fc89a0eaf12514d78c8616226af1573f88aa48987794c347d8fb2dcab2be26c71f63f8cb5797f1741d1c25a66aacbd9187dc8c1e29b2454a4fd235c88d2473d50ca60625a658892953555c4c27a44a9c28ca99fa1c409565194154891529fe4afb8b89f9135ec8cd324a8bbec295368b8cb8197af185853c8948c2c978eb4fe16a1075a5d2244c8bbad432d03aa6e5e26c8323eeb5c85bc7c8ba5e7523e8350b4e1b39)))
(br 136
(br 107
(k 7 13 0x94a2655cb427e5fc0e522469f2957257499a0691d35e2153231531f2469f558ab17255a7c8992e93acc5c956a9968bf2b683a7e8712e4d92b2927eab26e4a8fb4d12a2a3074fd0e5587da6ac449d0baca6426e3ed455926f4d2495625d075ca361ab523223e89aac2fe1252cdc25d4b199a84393e45cdc42d6626e46bf26685a46ab928ab25c55c94559074ba5426e5244e1a49ca98d89f55ad65abd)
(br 128
(k 7 11 0xa58bae454aad2d1a67d97e55a0626e55a3459cb66ac512a0fefb2d44faac4891a49502bf818ab0ab156b3296cb52cf62ecd0652ad6a2bcb511f91a6e99aac9bafe4a0fb4f8c55fd4e5a9aaf45f8bf5489aaacbf5e91319aa2a5aab4a8658bf3192d89a5c0e230d1532b32964f8992357e8fbad6b0d)
(br 79
(k 9 16 0x2ac528da3e84d9b4a9484a59f65fc5d721665d5584929a3ee2eb91664d5f6ab9687d232839369523441d36428b33ad0726d2a26f592969bd153257166ab2964d91ab986ad42fce6409e28b931558f192890a07452d42fcfb7896a7d1e26d11a4088d55893cdde335a6869a3616668a64a57d91a7314528a3245d1a8111746881a356ab92e2f11378191f45d3f7d8b38da464c51aab9e89b1665fc6c68a6a205328bbec425f6ab96b14434eb8389510b78d348dc5d6648d362363ad029945d7e41cb32342950646c644aa6e45c9986ad448d1b5994b46d4e4bd234dbc6c646c98afc8da4ef111746e6b192863c41cda2831e2a79ec8c40c41e8b0d17f3585a3737b883ad4e5993685166b507f9f92e59b14599d69555b34919564dc5b21a7891b9bad44361675a5c4dd253caad6625d238385f1454252a5150962cb44de8a84cd45c98e3ac8955c95f612d514fac50f24b50d4dc573ead448cbe247459ba1448ceb42913255f93726f0d26e8da3e2acb991cf45fa32788cd1a25fd145fc266e0f345425f735b889713759859d2d3786ad49193d59945167359b8a2c2e0ef124624b235991948e3e48cb39baac234e67895611242d15091123ca966a2e44a8eb2cd0a1e512ab92beec6bd)
(k 8 11 0x1667da0eb51f6294a983b3462a1a66a5c3350d898cd4360e2cca91e25cb147898ecd7d97c3350d898cd7d9fc8c9e22cc469630d5a8811973714af114aab62855c4c869a2cb41d9aaf24a9a8b9548aca652918c4b4574cbae1a204a926c2a5029911aab62840a64b30814cb444690d2ad32a966afc173634b52e2bd563c4fb2fc5f9f73f0fb1f73f96acc3fc0c5f9961fcbf7dc5c3c69a2cd039e83fc0d1b636287d9569520c55a6c7d8fb2ae7eb30eb96855acc9b918b32a465aacc77d8559f65152da7acde27f1568692945c3290aab599351573f54afc31d4e195662ac8ccd5171570d15629df6c78f88b98e59c8c152ab26ac79fa2efb3fd8d9a91))))
(br 133
(br 107
(k 7 11 0x246bf9bc249793e4dd7f191725585fc0e522acb9a6891a7d294dcab10a9393784894a6e46bf5ec9452846a7da22c4a523606235564d63611ad108d5fc0e52f502ce3655cd492af57e69bf494a4a8d92909f60cbd6a14d071164fcbda6194f51695faf44a52e60a344f96227d82b59b842ac49aad427ce22fc9f9baf6330d)
(k 9 15 0x4d42fe6a15640afe4acd1a226afb8bbf43f95e0cb66cd57f0d1322bd4a4682ad5ea5928d10da46cd48ccfc4697278c5dea09992b4440932294b355cd59a4d4d145dfa3c4b524a8cac43c51965cd61a494929199ab349abf44dcf14666b0d488b305fc969ac52329a8f110398c8d2516654c669af522e84a323c45fc666acd1a22fe2efd16a788f14dc7892f8cd35624dcf112e59c643466e4fde221632bf9ac34ea41cfb2cc59a5c5c9f628de2515213f50d4b97c43486a6d6a496464966e789fc1264b9473349ca2cde1a26f0d4844d9265192f199a89392afd7b470fb1b58a2561a2a41d4ab7aa85fa3ecf11f68ba84a79f6ab6684a90d50bd4699f620c599d542fd1665592a50b36520ab8cb34252cb81bd445d56fd26e464f19ac351a464434b921b07698284e6b32e5f627e7755bf5624648b9572525227f29a6bd41e329232ab9a9258bb349495607789aae7e2c3130fe2fb4ca78b93f95efb8bbf54a1fb23057d150d8ca5c24b373f95eab0528a59fd0c4bace6a25e1af15ece48c84fe330d21a957a94312afb7e9453c46d6294324abf1065f95737669193f43d442687199b8f118a44aadf62ad7f35468ab0ab4694d92b14536629a868d364af52468da1214140956bf92b3440925558bf41e36fd1255f971284d19b8b526f3578c35320419e3358cb34fd119495023d466c65259b9723348cbd5e34d1e226af52e5f7175284de123ed1b4dc38982ab071a2bc633351725fa0e4d5f6fd059a0f458c9e226b279b9274dc68875215e3355fc344d81e68eb3558b32e4ab7d82e68323172909a22e683475fc957a9f))
(br 128
(k 7 11 0x3146698a156c57ed0429e4646df64f44f956205e2cd5643ede34d92925534accf4a594d9ca7afb059bee362bd57417ea94528b5869233ecbf7e8b311f918a70feb3a0aac32bec46e82bf92af42358a23457a3ea57e8fd44c3f8cea55e8bd6385ad2e1a23453cfb46b14bd143598a7b14bd7da95e335)
(k 9 15 0x49431d293c6322fc52bee4acd0eb34cf12fc5fb366b0d1662529ac7e464a4ab8c89ac8c10b358dacd7e2952512a408a72554b2923646d6646d4f5854b357dbf47d91b3ad1323296b2c284a928d0e3d4fd3c52efb0677da0cbe2ac78a36758a555acc4b5ea4d5fa31d1b19a529eaf1928fd0a52e4eaf594becfe232cb11911a58c3596835787a96acb11a253250ab65cd59a2058a912363f5563d4fd6588d9466696a62cb45ec943f9264bbd4519564bbf5f6755fd1c48dea86923a185c9e286d2c86bac9a94a5a9e31b1416288dd6e6a2b7355eaad6613d7ea1a496c74b0a391aac2e5ea86bae3e1fa96a1a92a6b4b1ea988b991a6a8b0fd33445946c526a92af646ab0adc957a3f55b9ac6d7e3145598e78972f512562891967257e8ab3c54d7aa64559e211af162891565fa2fc7ea849525ac50a18d9e2992c656d634091b5586d152896388dd1d3f78a35eb3511b29af1928b914d98a4a51d3f9abc492a6b1b7a8a1495197ea949a9593ad413064a0c1ac8c52a683250d129636639e335b1af5f69f25224489b4d199a8b11422cd2358c9453966658b332c59c4d562848d122957dcd5fa166539424aca45586592a9714f4aaac4fa85023ecab18f193c51b35668235560ab29d1afb78cd58a0fd53a27231662ce2675a5c89bc43589f5389f5987f89aad7a3ec55c642ad1a5e9e23c633350bd33556335e23c44d5e2cd7dc9447e46698b98999632c146773f95f135585095c650cab309548942ab2e42bd960ca7f27cce32d46817dbf54b39)))))))
(br 107
(br 133
(br 105
(k 9 13 0x90a574d45ca389f29a8f9b91b23e9f0305c9be428bc742526d536062548b0b9a3a9e9b8a551c46a233747c0e2ab5055d748dc5d2a2ac52a6b1b4f91b14a8f2e60627cb12ac49d1e5588f8da95a30523646d524a65620a949b51d23a7d22a8da942fe52848ab14a9aa7e368d6885a94b3723613252d366e949b49b9f4948a929494833a048fa69b447a666e8d81bd42829ac6c4aca5423455640c9495682a55722ac8f14f4591b3fc5c8d91e4ad4f5cc0c14e369f52bf445542528455525a91e9f29b2b11e9388f14a8b10e49cea9f8ab466e484d10772255290a7e36256951128faa48a96a2428954a7c8a9124c4894688946c8f4a88f52b4556ed139468a7ae556204950d17aa348a92f0d127d3d0e55899a4225c9f939d495a6bb5520ee9722a4bbb4608658a9591de36979552730583a55620b14451aa91153050758a544aa2a60a7d6b0d)
(br 141
(k 9 14 0x40c4d5ea76a1aa926c8690d4d57a9f14a549355ec648ba3a2348bc75ea7e891a7cb31668714b2176a84598ed4f941283035254a2a32320eb91da919363051eb111e1fd3e29e9b9fc9f45a951a26c5265e8b0ed59a1c5288b9ba3c919da0ba36a2d4a9f5085293759cd47691a2cca5a4b445893729e9ba34fd52c0c5c9630d37c145289bc0e2a40e0a14b051317ac0c22e0b354693716626d3727c8f5289f91c944c9363f93e4789ba3d4b055e8989b4890679793eb31664593f21768829bc266969ba3c235822d9169f03bac4ed4d696918c122cb35548f3d66e7f86ad422e2e4547697a8ba6eb322a44a2d3e08d7a88f52c7482af45994aed22a59c369e2963eab1422633513559a0f414c94906f50b444fcd60a091cd50aa103b8fe9923d0ab126a22e3aa97a85499c549fc7e84a62e9aa862a83a2d1a455051168d0b33f91145c356a166559364d4fd5499c4d947599fc4de6a448444ca40a656683a2d7abf)
(k 9 14 0x84bb4fd20a8e92f4a5fabd1824a48b305fa2e42fd664fcde13351fb0d23a868ab76c841db3795867548a911eb52fc5896ac18688cd3c869732f067425624356a5cafd7a3d4fd16f0d0b94356b2f11712ebd52868a2ea5508a54dd4f559173b476af45e9da4cc356a8f0bd2d47eaa6624bd2e0d19bbb62a17a5aca4b9099aac360ebf45ccc4353e11522a9f9bbb5420c147ac43051e23da2a12cc25668cde123c8952f45c9353466e1274d4d61a8d60a7e0a12a5ea3c829da9ba1226e86c15829f5a886a7c4c86754afc8685493eb9435dab512a23d3226e4dd1ed1528a52556630460b4460c3460ae53f053f8fd0a912a5a8ea9f9bbb4769fa4dcb923e6abd08ea6ab94f91d4a4b959847973355ec14828bd2d44bd664fc15830d4bc9c4ac6897b278287ea5482b448ca0a5aaf6523b476ad5055c849531b7af48e97a23ddb4f2127ec7d561025eb04ab162106a9768975ec65050aa0df2f45ad61abb12b12b278288f08f5aa4ebf0f52aeb52f6461fccb528cb4b8a116a82a6c9760c7e5217f1512e92847cd57ebd17afd2568f88b11ac150539a7895bf693055c88f284459828d0959b5822228b22222258a3d1b0911ac18aad447852d448b3e8cb2d45299460a3cda34491a64449a23051e294ca6d46c142548f5a94a20ab5294da53452d44c13e8671e43396e8b0ce5b91525d1f0946bd4848bf338bf25d1e1fc9f23c4c91ebf9289f3044c94a6723e0abd9b8972fc2a51a2a57e5a9544b8b516a8f9ba2c4684791b4d4a447af56a49c27cdb3711f4f82b061b03)))
(br 129
(br 130
(k 9 14 0x63973150bd5994a9587f06d37b04a59e8acad66f1a6a51a67f9cc6c9a846da63c6963c6a2a71e28d9fe7b230294d69f1e27f24a5cadc8fa5846a7c8f65852a734f069a9c7fa7cf6371729aa883f87147d7e2657cbf9295132e9e9594f3c4498fe5da5665d7e72494255fa23d7ac117ab325625695639e34da08b33c446ce6479e2a714a9189f609662cde2b912e57d233f8b92953ecb9ec9c2fc8aa3c8a98252a7c304e24544fb044793e45a951b6f35846696306574d0339175f46c55262326b0c147b2c4f8de0b0cd5431546c6d4e14a5ba2f4b22a478a55bcac8aa46cb22a91c6cff37058946bf1232fd470d16226d6a27d4af108b529464fae4959170a3468d35ad669628ed622c7ab4d4a8f3590d2e4b705894a6b8ba3c86a4b6b1721155ad65112bea514ab747cac26d6a2e4962ccba2fcd388a462cd371a2f552c6cfe1722528ca347b47d2c48de29b04da364614af12e4b60fe9b0765c96da71b5389546c58858a55a61eca34bc34698a49f47a9254d9b54a26c91add6af124e255a6b917a4a92b26d2e2d5a68f5dcfc284c12f6b22c446b04a19a89f0de9b528d112a4bac4c11a64b8cb918972d6872de7e1368d255823b868509628514625d3226eb736a342654610da8aba9a9b562950c14d92ebd0fe378cb948979ba94ca0949b4bd538a335d2c8ac6d2b142608b13052acb3987b26e9ac54ac89f28ca72845e91a9b9ab045e8f651c8d8e4a4ac88d2f6c33510e428c1afcf49f88d60d045b9352de2a236464acb18b67752d25731f)
(k 8 12 0xa53e91a2d435a362a0a5359f4294d68d7a8c1295fa45416d4afd0bf45bd56e1354cad45aaf4a5058bd4a5788bd5f88acd4a55a9ad1f4b0a59e93534c9aa362a14246cd5ea08f5a97f355e9294d4bf34dfb1b1fa48cfd3d51a10f1f2be9ba3d6acb11a27aaacfcaaa9b3769a1a48c0d28b9a8cb22d6f3708f9bb4c4dc8ca6f3f153239e8f108f65a5737152bf13e4d89926e6d47b4e9b25137459238d937699355643eab34d0d23e972acca67f0d5a84fc8ca8a329aa5c93a324de4a16c97237379aad42e50a5a9511668b2565f9a92b26c26d32b392afd7b11))
(br 131
(k 9 15 0xb52a44256a9f1175f8bf10d93a7e46a316282b1c47552415a28698ed310d08f434eabd0e290cfd2e5198e3443d505435a263c8da67b05ac344261aed9985aa3b2105fbb6670d518ed20a7697b236388eaa4c7071256470d69a6c037cbe0ac711d41692d30a5698ed12f054747898f2d2228ec86b73f8983c54a4f14a8f14ad316a5eafc25ca95a92d3c62a2d61b1106f0a92f65e979693f17b2f8c8b9152d12f50d5fbb6668b1da828ed4157e444ed08f829e2434f111d3b552b95fcfd160fd82ca482c342beed968fd82ae488bc44552d43622434b98e8713c447d2b0d25a9ea9a49942b982c9c788bd969414b5db334b91d0bd07149a3f5f76a229717a16254a35db230a97abc416249ce449963154689f11e4fd7c6f938b909f49a5c599426f7ec158e2948a8b55fa2c2a50d5ac44509722a5ea4a445ae54b1d13647835a949726c454f152a2eb609552a5e3e12ab11a24aa944aae5270569cac8c84aa329727ef12429597a25c96cce1ab58892b34423da25e92b63a5c21b3f41a27191295e8b94a65686ad5da344c716f3f0f12e4c724e8faf89549c5c94afd4bcae0a48454a1ab514b1d05357286a565705698b93c44b5338f84dad44d9a69797c345e9dac791aec2a71912ba0ad5da82854bd45ebf4689522654142838a84b111a45a5aa97a97b1d1a24597a22cba0a19ea8245d4cdf055f8fd2948708551942136a97a94b1d18e6886f4a94b056989b09e15273ada7c2a5ea3460a5eafe471b)
(k 9 15 0x992367f112941828d1274cad45ac461a11eb548c91c341769797cb57a116ab0a9a6a6596a5c99a3645de2a58ec0413f25d56772246983791f5f508971628f5a93f55cad2a12f69ac4a8a424ac7758ad61a4bc284b555cfd662ac2c52ab525691886ad64e2d4909632d9aa32975ebb42ad7a234ab08d60b4e6a4fc55c64a0bc49a95678b4d4a0b35581025f45cfde2a90719f966a108b1173f27f1b5492b4658e18e55cd5a28d2324fde2296f11e2d38b8f146d66a513955a32bd8e8b30952f5729711b549a225d7b191a2d30bd478d38f868cb425d7a5494b419faaddafd15b52cadcac29da2d31a2bb9385998e1468b68cdc4e52d18e5ccd697170b393895c9e6f5f3f9414e460c34bd31c4b9394d58271071a5c5c46d828acdd1e56ccb46c4364e345fa5baec918a760895a556622c50aed2ec708912e47cad2a25ca76384a92eb1294a768b4e5e3f4d312e5d94b698c1938c18dc344b8fd12e529dd76bd12e5da4e9b828c9796d2e1a2a6a38d8a52ecabb4c849fa69a5d56d11a28a85d4d58255d4b91b1e3e284b52e4ab13778a944b84bac5da10a44932a325d6a2222dde2b545c344595607f48ac61a2ac389722ed1b589830d3b90d22eab4482acbe8b25c7f05abb4e28f95a54304774ac4b8da28d83351731115723468c12646d4ac236b136982774ab1c5d85da3cc74c8bb232c7538b9117375292b172874b8bb25d56bd0fe4dc5b14653b4e3612eb129c4b51b22d1aa3868a10ae9fe6ea57883f52daca22b28ba91a5448d6246d4e8d6384b5a67ea544baf41a6459e2873d91221a91c7d2e8d29556d11564bcb7236869e25597d16639434bd2e224970f68da545c88b78a36a53face7f05))))
(br 117
(br 139
(br 79
(k 9 15 0x3d423aa5356131907acfe1af127a254a52328d9a93d0d55bcfe3b051198485b94b449eb254642de973d82905464f1859414b412f352de5af50d18684ca6b0b2ddeaf1156429e24fe1a1e3352ddea4d4711fcb79ec146a9e266a1ab88d533478a963b19adacc2d51e46dea2e48cacc8313d4556a8f848a4ae42e5268326a8c96eb303cad52624d068f82cac2ae4a8a83c9adaa0d647b5632172b54751517b0d096a252b468a7698a58cb561211f0342c9acb42369a9ac8c4d5568692d505511073f6ac65eb1f08f94246cf466a3f196a88ca948cb561228e4351b2321a6ac65ea119509830d11a50849b05068f12a4ac5b9533d528f546ae41e4a915e3ca856e88b560acb05cc145496ed5508b75a8a12543cae4789aa6b0cea7468a53546aa842848d8a8a51728d9cc14869aa2357220aa0d7d1eb5115988d196895ab65f1aa7115b46ae6bef1238d54b50521a6ac649695e4b46aa0a5920a86a167ef141896c341268d9692d82ae44b68e4b48894b198fb547aa0a6a94a455052c90b42bc52f070d3a6841e9a8d9c869a867a9a9251425364aa513255a365c836c95e3350d3928b99691b23c952e66b115a815ea12e6828d15253632a51725493246ca3bc54a2ac96ae4a8bc49fa8f1b46cd5ea56c9691a4916a318b5388a53051a8f07f2e8a746aac969073e91ab9829254145ca3678cd446cf12e66a82a34415255caa57a0b59aa3c478634887d518a7548ff3f2be4f6b6468bd14f3d5483bd1ca756e6a4f4ff1b1473885e96a719a8b58c8b926a529ac464f542a9d1a24aa52e4fe67088d451a22a92d1ca5938a6a7aa58c89124aa52e44b6c2a89e2f59a9e427b3f0cea553b4daafb)
(br 87
(k 9 14 0x2526abd63f5732c4a5ea8a92d868d32a5aa78c1c14252ace0a0bd96b149b9a7154160e26a8d20a8aa4aa57d90d133659592164f562a59bc14464b5868d38a8a52c60b0716a6291f469255288116a529054651a8fa5bed07390a53f8c52f45ea3526345a61154b48162c1d0526a58bd42d4c52351e2d48d2f66e204bd6ac252e1624994ab522a23e1a84a3484895869293c446c35ea9721286b4c7aa2a2f447a964afb2c884b54f11e2294d5040d361a6aa55a6455530720a84b2c2330d4152a5a9aa4654a628102508de6e7aa551a8f41cac2231958883bc4fb5288329c479521e25d0cb3959a94174a59b90d8384797436a967243499a3e56958289c996fb1257d9e2a520e7d9968d1399b9397891f0562869cacf14144b4ba25cd386c1daa9103bb566e8685cd1e41cdc2dd1b5088d8c88d78c35ea4dc9b8a7698971035d8ca942ac792454a46b1419681528d34c922d584899b2c23ccb1525d4687923d265b88aa84c1244b117a54bc54b3708332c8f468d55b88f4993746cf152cae0a1195391e8d284829528ca0c82a5a102c5354a58ca5c0fad114e815288162899244a16ab4e0f1d)
(k 9 12 0x1274d8acac4b62a2960b390b14094a2cc629c45897d271d0f5455728c919849191725ab165a2c4c52944755220c9552b55a71f25a5352d82897868b12d48aa94869e266d445ab16563145aa344696ab1033bee2aa512a106954986d5249552c1672234b32c4a11094e632a58ea3c4360e41e3e3f8fb11f050d38aa0b070f16297a83850902d51154651ea57d88f0fa5e91a2848d142a59ecfe0a679c882c1c62a0a41daafb172868a96a9091aafb4649f1f0b3344813389ebee367f0fb3c66a6290d8c8669aafb1aa52bc42e86d52c16728f4893f23c46d422b73f78846cfe32f5068c7da647c8f314d58cc24102c53549fa72a58c82fa0454d02a5355a70714a2aca59f8338daa547c163aa70a32f9661121530d468d317d031d20e91538658c54160f391096595b83c747a8aeae4d58289384cae5e20a6991d78a9c25e0a47452a45e2b33f8afc1c266a55a9432b1e250c745094b78a441e63a0b28d1622363af13fcdc588593c85296a59458d521a3fcac529aa2cd8b1d84a5d1eb7)))
(br 131
(br 130
(k 9 14 0x29a9ec9d1913f1b13e2fcb7328a7142b7142539bdab1d09c9b64e13e9ca9e7a9689baa48f0a950b563a25b1b08f52842a85ab1da4acc5b836a3c2e8dac52dd262e436a94499c4888f13588f2e45cc9d268d073a2972284b96aadd3e1bc9f2bc629a68f4441beb288cb52a4bc9f2fc5cadcaf173110af27cba234de46cb95284fae6224dcb93556f3d24e9f95ea2a362b7416ac75532b09c86f80abc22e02bf0715f94e57d2685a7e360debf25e5797e653563a1454a67e3c4bb96d0c9fc9e22bd26e2451a6996b4184752b5497d6e4b453c9d1b11624d2f2b023552519d542488245ab1d53cfcde4742dd173310b9b9a71b172598bb1a660ce52b2725a8d850ce4b3938932de575f16e5ad11419a64e51d37cfd1e12947616832165386f4a88daa5aa9112e41aed5e49d332c645a44509231d0b799cad7e2bf1b4b41164292e49d7d1a5496f2b02dca9215435f2fc546be42e7e6f21837d4c2356e23d275f60c9d3f0d)
(k 9 15 0x17b091e281c55190a12cd2e2bc5ee9a979584b52a5ca5d763c423a848c9e26f1e209aa1102952e65a974fc84578969a7214a8b52941228f5296a9708f52942b781825c95a3cb45a895969b45bb356614ef12d57a27e4595ea10bb2452e20c5796e9150cb51912b508af48b4e1b2904fcfd297a8469ab218a849d33788af9ba94468af27d4b2109c976d194a2af527e34c57bc642d5a69191295fb44948d58c852d35e3216680b94b9065fc868af15e8f14dc93a6e5552747c9bc669ab113f8c8919bb545f827c839fc852778af44fe322fcaf4e66f2986c2c3ec29a9f90bc42e4952a69a81ad62a3c428a5ad6d7f275e85dd141772f4b8d12f57f2d28a47bec4792b5f9274b45acf53ef166859a3caf13d7da7c5a8699073d54a1c5992b2914e16a83578a2bec4b97693cb53ebd6a85aa7c27caf29b3f8c88f27caf78a0c8c81c52b4796a5c0af22ccb555e9551064fa2d0a10baa8a9a3a0d6abf34e1b111aa5e84de56d14858a46ccd0b3a4a42d50a72dcbe1aa46952a714a244976aadcde42485b451e1528d216a5152d557cdd4229c6a8a766a0c20daaa908d628a74a4539074528b3752b44285ab0d8c82bdaa4acaf628d553aa4609394dc5396f3f50857abe42a3e2de7ea16ac345789fa72a7468a762841abc408e6a70ea20ca73792f4de128fa3d4ad169886915469214350aa11a2b1090cfe1a1ce6ea9102468b73a8d123e42a054245465051917459b88baa9d5522a48b47c854cb3440840a4490a65664dd1b2648ca8281548af132a928e4ca8c40a9da2c50de28c96a5c22cdea93a90b2249f0b1446ab0d4288526f0b14e4b9464fc9c2c511aaa82a9a288912d5152f471bc5494e8162af57f1d))
(br 95
(br 130
(k 8 13 0x5552b04ba645ba458ab317217278cd49ac052b5aa7c8d89f4052b475e228288a3572a910e202f14c9014b91b216f111ab94faf421442a354214585c056a16f3316f468ff1b04ba363a80c2d1642c4c8b748b15662668b15586d4499aa33f11a8ea1a2355ea8837832a356f1d9fc2c2366a15146d561a9588d4ac1bcef1d9fc6d521726b22a2e4d75522a42646b1b1412258a2d6f2b8189fa8aa8c8d2b0a937a471d25a23437aa637015ecdc41814cb721a45421461d5424cc056a3146d4ae062449aa642849980ad566404236030d15586a571b24a419722360254d6786a56d31222e51a2de561950d3c63b3f5491b1430d2e49f8b99a88f26a673590d85ad53e246671324bcac58c742a4a32e51a4345199533010448fb5b42ca71c63620c53a147d7888d5ca7d7b27)
(k 9 14 0x133034543c69a46cd424e994193e24e9980c345495694880d353202ae6f0380cd51ac508d2661a4d4b311ad110e428993f92e41c368e51c23ca68faf14ccbd3ef5152519375593546886a46523c490a06688f19a89acde1b551a286d1c78a1a92a7d32cd24e4250d4968e07578cd493c35254f8a0a5ea3a4e2666f2525e4266e194b993cd602bd049e5a995989593f81d7421d4d2e92d4c8b946cd53e1e25ca7d015489f23e4cc061a041a661a2a5f7470f14f9523ec38bc5332b1278696a22c8123553016685561b271274c8b94bcac848b926af19782161af193a7c9a92517335979354b64f015ec442664e08b3453337858b343493a840eb3745855cdd278daa6022cc53956d126e2656622d1b0ab32a04504ba91a6553016287f49c59486cd43b92e51d1e6f0b236514c51a3258f92508118d2e2c4774c89921479518a329cb10e6d146cd448e4268b166f091e24363e554aac2c2361296cd446932c59b8a31324fc6e4f015e80eaa110a993bc6c689621dca750c7c11610a4b9d4eea113246b4446cee345161462b96e751465ba667ea99bc2deb1d))
(k 8 14 0xb5285ab0318a6a95d2a57305212888236135d109ae9b60a8f95884a032116a1e29127d2b6a92b27e0b0365840daaa10da1b6062e46f25d8a2a48ea85ab05598b323b0d0d3436221a64acb3379d4998ec0459878b34b58888f14278acc4bc9fa8b2dab031724748d1b5aa1b43f9e247c74c5152d559857ec28f2e4afb54a91372e58a6aace5606db9a3c9bacc464afcf53ecb4ae0629c3f9dc36a3c5391e9f12b47996b5111549720de69a9d222cc8f1233f27d42d586c164eb71424ae1251c464d3315a25ec245ec063a4045ad0480b4d1909f5a9355ebee222828ca1c7a89abd6329f16a1a2f5a088eb4480af50d9b89abd51d4363277858fb27e4661b091a61192366ad5152cd09f9aaf5f6436031111934cab11ac56897a27c869de022468d34c5367f197ac754f1f))))
(br 125
(br 99
(br 118
(k 9 14 0x28f190bda3a431105f23e8e51d5f34cfe464a95dc5422ab9a784f946b907720d763faa444a9e8b2308f9c9054f8a3254518754a97c2e4be9f19a7aa3e8e27cb12a454ae45c96254a54fe2a49113eb90da8f1563c8da955d889139226bf1911a5d860c153ef553c6c828599fca70da304fe182f553c163620c43a8e7f23caf12e2a5122f50536a7e2225a254a727e867f0b923e9e7aa34689059f95e19c2ac8d3fc6e9e4b5eaa90a754962d38acdc4f81766d4a94e4fbf63611eb1106a9089afa9c2157a4ba7caf8c854946539540fb4d58cb45193e4788953c6c3455258b4c1d54611ab94f94ec12be2a254a70bb36906578a0c654ea92e423d0649491d452223d76b10af282a93684fa0d2ed113e6897253b060b271522555622a82a5434cc19c95e26c4b68ea92f9ec58a3d06131819e411547b068ea311b1367e9e52a60aac505239c915a3aa4ea15e6d2253f48c88a3282d9c22a9b5c92d41552751234d912a3a73250795388aa5d56cd4887946caf1059f90525a9b0ead18aa46a923625a9b3d4f2b90895592e46488a32893caf4496062468d8a92d11b595060ac14fc7c96a4e9f86ac9d4527f2d23f0514e4795e9fd55224651b0915394626ca32a4a78d8b9232a93384151aa323e9b60d7c53a3f239c86b0ea589531f95842a22631d498a3288af45c8d15492b49cd6153454fd2d8f93f49d4f054f89726c1c52a54cfc46c3cc9ebe8f12720a5c97b2d3ca7d7707)
(br 130
(k 9 16 0x83a84b10fa2a40ff3f54b4469ac49592349d075d9074fe72a17ea148c8579c45397655938c1405173f8a76987b424690539fa2a6089f4ae12495a65d1173f9364ada629cbb45c2a98268d664f4d3682849f93cfd1b14ed30f6838d34b9744ac3fce67e4554d9392b4e60e6f0bb93c8cfa26c7b1626d06f1764ec12229ca564fc1c8ba46194d141cba4d5234f9595ad239582edad2380c7c9390143859d3c68cdcde9184ca3e2e7f22a91836ac468a6c36aa67e11e4f9b64e2a52783aee5a075509633926a57d2345cfe4d5238fcac45523247075087f0979aa471f6885d60a7c4b9238f92b48e0ebb7ea5429cda9187d4b5421238f8d63f93f255772d54b549383fcfe461363f2bc689fc4466e4fe6a1fca791d552249c8fa0f2d4444ba2b3523683c8d3e53d3f0b18a9d45ac8f8aa0ea10a922e91ac52a27d727f11729b5f1429f1565497250976b28890349c50c566a41e471f958af3048dcfd2727e8d8a18a9158b8a7838b9255835924e4562f350fe107ac99d4f239ca3441d23938514bf1f95860a3c889824453530c7c255826b2462158283a9d3e18327808a4c8d270b193a32549234dcfc5ad119fc1d76bd)
(br 106
(k 8 14 0x4ac96aec4b62b4711a96cd4598de9a9152ce8ea104bd1e3283af484a2a136bb2cc55a8483956a99690317707078cfd371512a36819d074f8919fa9d1b0920e464553e86746a869a1525116641d1f4fd4e50d344fd4e26d76990fe11a4ac64549bc849fe7e8faad9a1471f2ec4fd764b451c263e9b23611a8cc7c46a7e1211b0910678c667ea75ec8c4f8fe236ab28ca92f8455525f5088dbd54e1fd664644cacc92a5abd478cd454466c693d3454cb6460bda6c644496623c538fef19f87f8dc944e67e69c5447c9f5488f1fd672d40850842a859b392621432d7aa0c2255253a445ec04488bd9891b285ea9f9ac5c4fd154689f0bf3f1acbb22e7f9689b27ea711f0bb2fcfd56950a748906a96692d14e26c955dcfc8dc7c8f089a291b988a8a6a8984a7d7b11)
(k 9 16 0x2e69b2b29f39272a0840a86528516248d25a081d69f4748e52404971944fa72d10831d67307aca544a89f23495ac858a544b8ca8d5ccd451d422320eb477ea8412f2d3f52b354080af39a05357e90a51cfa3f41fd2b2d2ea0c505fa23e5a0fe9523c96a5cba755892d20422497b18adbc4a8aa67f3501b51f5196a2a9acac27e362a48aa7ea127e8aa9cce0f1a6a2ab92844bac51f4746bd44a9ea22b4d4c8a11424494e8d2644acbe2255223d667512e5594e59a466acd28e12395a02957e854a25231128cd1c44c0447cae4a47c51ae4a70f29089f9fcc44f89f4794e6d1725391e9708f959314fa02899aaf43585f27c8fa39762ec65a290127e839ac2f91e4fd1c154be1e60ebb4a88f2bca394e9f2631747c2374747d3e154955dcfe6a15e84a9c5bd3e57c5d4747c4c44fae552425773f92846a9c4092342a6c0ff3f47ca7418a71358fa7e9b5da6407f9faad361fd66495154d54e91083a38839a8af47c489073f928a723e9fa0e2aa915e5591f11f474188fa7f192052247c8aabe024642325f55cfd075da559b11))))
(br 131
(br 93
(k 9 15 0x3452140c768b921e0a334688d54a8955c97e22095669192fc445ea725a8c5464bf29a39054a466c846292abd85cfc6897a18a7eca502415035c894c0cbd6ac7c5e862af4d10c17e9da4865a95949e22f5aa1fb035ccbc93a364be421db2f819290409e33d629aa5e8f166c446a97b050815e952ed9fa9c859fa1fb1f46c85c9c859fa93cac445362050525b113b63285cfd7a414ed20a7690b5ecfc3f60a3f5daa120a5e9fa46ddab16886a8b566c442531b4bd367ebb6068f0acc7d1b82849bf6524a4cd18a66c4642444ed237055488aa647aca42659b1105265b2946d2b0525e152879f92aed688c54b48fa5e485294be7f45236ed127478878dc1493a4225466a0e8b0b5eabca68938a59fd362a14aa17e97a242969e25cb141733fa68b996ad4bd888d127e8f1fa968939f52d9fae45655f95a7f1b828b50bd3c96a24f1550d144560616a3cc4454c567eb92324d8715a896a832b4fd0550c6dda1233b51138a6c388fab905ec252a4fd2d4258a9723248d1138876c6d032233f4d9e5aa9f)
(br 87
(k 8 13 0x25a7697b112430b414a18d12ce4f290d114b21a684fd4ad12ce52216b31195292a2550e94b45da0deb38291b08d62a04224479026b1a293a7a94314a74688fa945894b1541507598bce4829110ca8dc1485bb5660de498ba52c14439378291994bb5a212a2058b2d12a628fd52a0b398ba444464245e6e8f905939153f462c447e9ea58e2b173b5023f496bd49fc55111ea7e97b0b7890522a4e527178da7ca6866c56b2292a6c552d46dea4252d454254d6cd88893a3693129b18d3a2a365164f1f82850c542862af52f47889594850a968afd0bda2b36172b)
(br 105
(k 7 10 0x1034ac1b60729041cfc5fcae2a23cd17ec2c5391e5a85ca5c81a458a10ea96ac442454a16752c7d2e20c96a452b54929256bf12b52a3da30529e8f817e2aa56286892b390a59cd3dfa23e958288faa4a56a8204957ea0b395387520a6aa457f17)
(br 129
(k 8 12 0x3144853ef50674793e5489729a9f62c549e839a3c46a465211e5514a679cbf495a8a25c9f9184fc8e328a8b50ea7319c33a5c9194b54a891e5457e12e5153f5fb14d514ecd48858d0258de26742419d5262c540bd33cde7ad54fc4428d5108f4889e4b92333a6c11ea5284a748c9e5227ea91625c92a48d2b54d46222728f14729129a386795a6c25c9599e8ea98a88f28ab913f1b4e44f94e19d4d4790f150bf25e56204b99c8b929ca148ca5faed)
(k 9 16 0x1213452b0c17e9aa345da28aa0c7ca6a830b123a2a6ed182a7c1fb538fa164151142eaa18a7ea0b1742e7220cfd2522a4949ab197687acc62e2534519b3188d1c1ab298ca424e62ea711110e464eaed204ce378811bc5906f4a952911211bd7278a7ca645d290cd5993e45d29183054a97a3909f5c8b14aa34964c5291fa7693e90902711fa769294857a2f494bf45ebb6621da7ecc529ac8e4acaa5070bbd878af4a6a5a5e862a7c96d1cbe4ac9166c44355298cbb48fc147aa0a0a6a90b92737d298c666b162a2c42058a8cc7e5b172521729f254298cea98a94d336430bb192b155253635e9234dcb19432968a56ed09f24d1f6891f95c1482a2a5eeaa9c915b18aa982fd060acceb15a48a6c5427c95a6a830595867456430b93a5c20a9168a422f430692fd3b5054f90b1021fa8f52c5c768a92f6164a447a9423e2a7aa062e750b982947889053b5a219a8119aa58ba443f616889da444295fb171fa5ec2d1e25b1122a969fa3f63f170ae299212f8de17cf30b5ca7e7ea304668e94b4468c144ac917ec5d1e4144994e3f52254c5d7e45c51c54b46e2ed23e5391749a4f054f8a7294bd11e4fb4451d3eed0933f51e2fd2211a934fc5d4617b29272454f517a52bf51e4b44b5aaf51ab1522afd4fc5c29eadaa63f4bdafa7d26544a124446ce54f0512b5e8a56881ea82ce5533f538bd0afc1526a3cac4154e4e68f3f4fbb4cf1b)))))
(br 95
(br 139
(k 8 13 0x1528723c2cd1e7f0f22d4a12c65a2a5969710225a975ea8c1525ec951551894a6b1516658cb44b5254d552fd3fc6c5192ed30354b94ba3e4e578fd6987324c7f0ff310feb38dcac5c84994e6d8d8a91a6579b442a5cb37e8a32cc6895224d671b3c45784d59a4a53a058a1e22ce373527e2ce37116684b52e53a05aa910f13564e1e22f57247daa971721f5aaa39f8f522244572b524a23c25d0af12e66abd12f28e7e4445c9eb35818b91ae4ed53c85e9fa5b0ae45526a30b52157a5491a7e9ce3618af126217ca78ac6ca3947444fa24a88cfd224d4b598b55a69f0a31467f818f127a2f66ad59389716a6698a4f44bcd5ab0326a4f5356ac9cf22f4ab17af157820546d5698a0c1498c544156a669275e9271fdab3d3f63701)
(k 9 15 0x4d51141446e0ad111b6299ab31238288d88c0c8890b9f8a725c5399e064c63618aa725da69f10922290a129309669c2d2f2b21205eb55e3190bd78c445e89f2f5ab099f919444314f188aa488b45a6152c52f433b343356607129c75429e26699d7ad58dd1c2f4d54452e0cebd17aa78d8bd0fe4bb5607010813552234d3e334bd355238089f4050e17a224ef3f46c9f9a246d52d3a39031058d9a69f1aa224a32bd7b015391513f40cd33a8bd5ccac829a223cb9356069103ad14f5315024d4629a7492067132daa1356aa0a710e67d5ca7c699055497a4d607014bc7c3c69a94892d34f14a58a2a478b4462acdfa3c59a26b010fda497280a5c4052ea35e86896729112369034ad3f548a324da25e9154fc53c8d3e1fc95a029359c6c2144fd3536ad53e13580ad56668836a7d015ea3c549235eae60a146405428920240a5c809b491851a249748c6d8288aa12971b66a9f14695833ad426646a321684a5e021cc84a5c449014bc1438a03234faf44ba9242e5618a5ec25054f84156b3d142cd1094baf602b36a8a328ad12a46a9732b0979d481a48b56a88aa0a975ca7ddb27))
(br 139
(br 87
(k 9 15 0x48478cd449d351273d8dc148da6e3148da967a3c51b9ac54938952966afd1e2415358dbd43d6824547aa6e8fcb4449322e97a40c96b226f1517a5a92a3458b2d4962226481314bd11b5a91b4a8ab46cf1629a49ba3678d643c51af59a8495358acdc93a6e28e6a92bc47e8ff1b52823cba950ba22a95495029abf4236224b436cd52540b142362a095a7ca411f4f50cd5fa1b4a4bf64aa548d8c7a8cd929fa102f51e28fd8e5a09594d8c858409222ca95fa12aa13366a236968f8a91520c96a6a8aa4af19384fa94295668a9fc929824949ab362a59a4e372b18a8a825c8d94b150212e9511b152d5624a4c52d47e8fd122c59f847d3e2a8d11b3c502cd9a88da4447a4c11b1b23e969ad660a14e2ebc48ccf494ab236a7b25054cf6370513e0fad1204ce2354211e33a05251a62049546a86b31508f2ad2214c8f58865464b329ccb28c17d259f92517ec68f408952acb1a3c4d4ce8150842d1e812cde2fd08d9e33533b354b3911b1431546859a648d5a8a6a0417e2a8d62846cd5fa0a98ac459a3f4829e327166565831b5e8a6bf4286f1a6c84a1859586729b94f2866b1522a17b3578d2c0a17e97b3578c9c7e9398a9599287f0b659c9d599ec6d4b01)
(br 79
(br 105
(k 7 12 0x18305014e7ea940846cd51178b14415118dad44f417ca733947153f50211c1128d8a9fa9e9592b97c9ea9e361125094e257591474d3ec545090653bf5e2a514225c53cfd223e81b66a2333d54a9e624f51114e19c5350c5493c954ad5)
(br 141
(k 8 14 0xa7428bd60cf4f51154c5357a97a31462a047ab567a14a7726af57e96c354a5938f5183051312ce5a9eb544d56660af4e2354bd295520a18ad1c4550560a4d1a454b309526aa12b94ea517a4953d52b05fa73112609255284548962cb4bd17a1e54afd2b852bf4bd0c1688c5449ea8d49a8c7a8d58a8bd4491549450bf492a6af55282d5aa44444cd57a7117a23ca152bf45596ac52b8c52942854afd11259af43d6623d4898a88f2e489124a152a352641492bf48914a6a98a54882ce50b3d1354688d26afd42bd54e6720a8a94a2948914b050a614d2a4494f151519abd51a3d4a50b53895992b146294a5aacc6294a113516aa9e7a172599e42cd8ad10f559cd65a1dca7304b30564b7253ba95fa7f)
(k 9 13 0x1152041e460bf69eb90f2d503d53590d6c559353d5730ba18b93565e15c78c2ccf3f09ac5497294f22f47ea958218252a3c5a8957e842a3c4ba557a5658aab05298a97299eab90912e65a29511989ead59fa8c829055e8c15a8a3142675291528296c14294a12d462a34cf354ac7e94d8a8c52f4284ce3ca966a18a9730460a960b615c83c91b352d412e8d9ab148a8338fb150db25a68a6a4a2866a6729a9a9e5faa501a98a679a851b165abd788770a53ba8c7896a7f06d205732d10a4093d4b42cd364616a46cc45085346ae66a24b5d4f492d354a671720ff25529e5ab271726a91e1f4bd3f5462e45091afd08f2e60a24a8cbc5faa501c50a8f8c912bd2322951a5c8852355649452cd5e2c524a8ca7a23c3fcfc5351a21542a5a7b549e935a89314d67e4c4a8cd68e4dd2110b254c535b1bd4ce2d45288fb1c142a27f2366a4f63249452d3452cf64ed527a4488f2c6d53c632bd0f1528a58cbf49a8d51424799735a3bd4f2232bd09382a345e88f2e54a7abf58303)))
(k 8 12 0x2327aa3c18a979f9826984fd2ec509acfd1562a3446c1454902d513d979352167e1fc78942855989735525454b19a6fd40a94cf3924e4693d3f8f1494235033d10278c658a4fd2744c8f82882a346d25ca52242064f3d6a8608a18dc9c4094a8d8c50fea5789dc6088f52c65fa24e818971e27f9fa36a508f819e28dc4428e7e8db559a911354b8be28e3e414cd246c50ce60a36a5236d53f91b19a14bb7c6d4a6a9fc182a58196f8d8bd294d593a3e7a4148db54414d54b9a71f12e9a9252973d93a3c46d4a6a8d5669fd1301)))
(k 9 15 0x2958a7a897b4dda4143caec5660a769196ac6c455da23e0a1123698c996ab4e6a9f2366691b119236233f6a86a9473f27e4fc6c9f89f8ab4dda1771b06d6a9773f82aa430460c9d3e246a325e02144794648d8892471984b544fd0f055daf48a9820c1a9d656b2ea6a919373d45b5296b237534bcb91ea8f5d85720a4147726dfa2866a699b4235052863624e7e9f4f214b4d415a649cfd34d829f76c0c4d4f53f52e9b852b449f8c50ba4b90e95688c110f3f5eaed0112f4a8a11bd2f4bcac4bd2e9b825cc196a2b634fd564d44566b378da7e0a2ec9eb452b14b1b12f528c517aa54fa57210875d851aac4d66f1b4fcfc549a295862a1d374fc56222a45589721cb3ce5a2911454fd1b1b50e2ad2e2429ac6c6994ccb07da2b448dbd66e9f768469fa11259a059b3528a2ed9a9925629462a04295faf14f8c50f15aa649ca56a55984cb34c50a18aa95a34d22a7eca47e88f4ac90a5247aec78a7c5988f52c066a4ae4abd1424788f9b8a18d9370a550c6c4b8a1528a58dcd53e2948a8679fcdc9589e9fa7729e7f1b5485d1bd354ac2e8a14066a49ad480922c515223d2b3692526a929952250a02a559880acc4f91b23d773f26e46e4b2b5e84fcdd1b1225dca44f8ca94a36c510646d3e30576bd073b3942a568c144557610e8110521e7f1b5490b11ebb5e90b1194a54b3908f828c1077b3a965291097106a12548f9f8c13baeda2455050d18aa0b3704ac14ee2266b1b4fbb64eaf)))))
(br 129
(br 99
(k 9 15 0x80a9cb30f2699ac26e83966cd3f54269c6c1fa6697a5f89827d1acd044a7e6abd538cd59aac4695620e5513f45137559e3354957a0912ed4e59bc429c9b122b3a793eab66c44558a6aa5a6244bb2ae461a6a98392f44c2ae471f0d70750886a52a12f478aed1e34c5d8bd2ee9f2323269a2a19a46c24b1c3434e1a84a5450c943cc06471f25e4bd2e6992913f0d2ec34d525da550191c1d362234f15678aa425e1a990de3365ea159b5441d762a4b39585e9493acbc3ac7d3613f0729c26b1f5ca6d1a26b313044a83ca12954947b4d94f23060a7d1b11a67538a915f489fd6737558a71222ad3e47cdc0d6d1125a0a6d522ac3a93992a6d221829b4fc7c3055626d5258cada6ed076c6cc159859c6cd3306264bc69a2e8dd3c5988d55cdcce4bc8d8a8c95361fc8f3b5674f04ba6e5f131821fd56304b38dcdc5b91e3582e4ff234dc7d220ab46e9ea70d71f18226ac148e3e9b4f84bcbc6a85d4a9358a84a9dc9b91c7d762cc9f2dd2316e213154786b59d7c34e9a23c9f60967270a92e4a13b81b526c11621b56e2128d3f543154789730450a9b15213234d836a1a768952e5fa9359cbc4a850a54b98a9490b16998295a6876d24514f6b91723d9459796e7791c7e5705)
(br 105
(k 9 15 0x8d9562ad3e18aab25e1bc4a98a5da9a4652aee0a0628d152d3c9f33aac4d559628fd4169f1b8ba9c5d94a2ed424ac4f9323d4ed355431f3b886bb5051da6aa1a82c2c496525c8ac9b61a42cbb6acbc3d8ed5d92b0995a9aabb97c4c296a54583693e731da6a96a529323b22e1737052ca4ed13305958d55d8948999883ab44489b49fa69ce171f478bb53adc46e2a7e93f23c2ee7e12f9eaed4e245010b5a6aed1ec543622152435732b0754a63e9b12a14d36a9536bb25650adc8a92b2ee1a26c9127b2b2ec489770d948b527aa588a3dab072362dca7869722c49741436c5d077e90520aa7628b908b86a85aa26f0b08acde177314e8fa6d3e1324c4455333749d0788ad49aa22c514d8589f2862e116a126483a6e46d5808829da3b66e22ab70d5509625ca5e5e4a486c460e9312e5b8b76a8a112eb776a0225c5496e4bc15731f12f4b86723e4e2d450b550d08f5a88122cb56ad342a4b12d69aed9b85cc141d66eed26e9486d86ad4d55bc2e56bf)
(k 9 15 0x1371025593e80c8d194144651a3f54218a8d55847a960a1032318b19488a53147e98a52a3f23809254548ab548899a4d5ea19cf5425aa3548591af50c17abf682ab1aa33492a7ad53d552629014f4cd1019aa7ad514f9ac549e91b9aa2af54681565ccd51a2e54b3d3d5fb2318a334f53151a2a2c58889ea044bcdd4a1ea8d079a3b35ab1908f0c14698aab2e66a1f4a8a34509825d15162c44628a15451aa59b871444a10dac19e92306d2366e9ed6447972a59cc153f17078a44999190d425293b505af83fcdc828d5414f284a5d1e444535ab2312e3cc153e2d4974e491404314f5409055c9476aa7e2e1fc6a8d591850952d57887aaa454a7e0b5120a6a92b3a8669aaf1488cd3b5050863fb553e2d4cd24678b5602790f12273924701998b53c44fc14fe8b082cdd3e2d4d5958505aab580c265e0d5b18d53c8ff2314a768a96aa843550d3a952b50fe1127f4fc1482886a0aa96a8ed41436b54f22950521a4893eed1024fb5612978fadc234b193a2e2dc98c9c94a2b3725e93d8d174459a45486915424f294c8c4b893c346d91d55aa45c9ba2ef510a2844592eb946c14204f19388d2666e4548da6e40cd62e26f1588b34868978f886a5e4e4542ba5e6e1b4975cbb48b8919ae4e25c2a28d35c8c469635bc566e1e51522a4bd8e3ed54f8354f28491639a5c2d52e5b9fc88a462668599c549327f8a8b5216d510b5096aed4bcdc82a661aa5aa5e172713e1fd6e1da6a95c829cd2f1f9589ac9d1727a8685ccd51a2648d88ad449e22cd22e21b2f45d4d4b9178a8b711684a5d1f45c1fe1a2667b2791b5602bf)))
(br 131
(br 134
(k 8 13 0xeb1b2b32b0ea5a85da72874a822d7eb51553a95548976244bb57a569b0b256102a11ea8d1461727550ad40eaa14990222e556b2b14b95957a5617291771124e1526f2de6614f2717e57d8cac84bc7c2c5526f91a552222c9b2dc1dd1e2c4af1828f4ac2c23d26acc6e720ea20d1aa91522a51ab913654ad45495e1274558a56562a4b505d4898258a55770505fc8d0b46c49d1baca22a922e94a2229cbf9193385d8d2225cb522a93a847a8634149f9d6b2a995882a3c48d02a72d448d2f5395ea95db548d8c19c8851428d04798f374e542750afaa51b217a9210da42a6c8d95590aa40ea8110a77858639d6422fcaf8da85ab1d)
(br 99
(k 8 14 0x12d266a68d196a4446d533916220d5226ca6aa5732b149ad8c229d52488b748ca758982256a949d1b68c7445d1544d1b48cada3691ce501152588a92c4e32b9693922f012732306f24d52579632ba6a5495848d733909192695588935ccae0a1cc3460a3aa5c82ce4609431516250a163afd2722e4a9958a7182408a0a052146ae416ed1468d13aaa4af90a27e57e731b25223ca9afcac90cbd1a25e2dca99fcac49c6ceaa18ebd4a6a5a8e91b4ad5e03ec56574d25648cb44d89fc5527958af8d92f4fcaf90c754211196a4482a2e25491a6e9b2b049cad1b5085f0be754dc7552d5)
(k 9 15 0x12d0b9a6a52fd354588c1529fa23eb996c145a8fd529aa12748a960a8f052902a18aa5a4a5fa6a8fd4b45897e0aaf0b9a685da5ec58884d95f1272f5ca963a11d9fa5e9b2d4a111da791d9f8bb4765eb96a8a53556e2d45a942d55f8528a54b5762ed4e42c36a5abb57b552b21057a948abd69a2bc4ad7eb529a5da422652d53656c58889b46cbb29b0b13d4b50f1113641813323a6a9c4aabd77212229688fc8c1b4758acbe9a22b5f4b54d5b897d355f2b6a8831e2445aa85a369106a9754e5baec0b937c2e7e0fb459784aa942eae4d58f88d9aa95578b95157e0ba528fa4051ab95bcae0a16e4d9165dae42eb549b9055c88b20dab0b15e1dc6f53c6c3168a314a55c85c9bc9b47daa0459bd1f6a94ab95b86aa855e116c55fcac4dcb946d1a204990735f9d58a2e49b5286f26c3a942b70de4d932a7142af6ac863aa90bf9988a88a98a82ae4d58fa5c4c9423f4c52d52640952bf1aa294d5315021ab2d4aabe56203211e30528e4e529a78a5236b20ea41aa4418972f95e5fa0495a6c54628b91425ca7e97142af2fe2b1d0a55c97e454b9315024a4af4abf61635515414fd04dd0a812fc74629aa528a5354c5408fd4b52aaf152bf8dc5c8885792747c2e9a1774d1772d6294d0f19f8f195c544c94a3c53946ca5ea2831b13258c2dfa4cc8da5248d1f96a4478962528a95f9295b8831cd5e2dc2564ea547cac5b94e122c51262ea555e264504ba9547aee0a26ea12648d87323d1b828a97aa344683aa5d522455e2ec46c6d4ec511650837cfd062268b0de2f85f8fcad2e1021f4a139cac94c2d1b57839c6d4e4dd1549c93c2c29cb31b47a963ad1)))
(k 9 14 0x26a49c14a521a789fa52cacaba0c4f8ee11f0d3449f9de2623a9296a6aa6447c16564ac4767e2568e97c8352c4e2e1424152a4c9dc68a3c11f2724f3f8289f76a24254d541a5e47a5c35a3651893b451ea58fabc3562e2c61a27e779588ba046a87527ed576aa6263d4d5076cfe1a7710d4853f769aaa91ea485da0eaed86a7e3e1aa20c8b52c5c7a877285ab0d020e57053d67e979058faa5725853714582c9c0449d64e4fceeed3554228449cda9f5ac351e08f9588f8fc1446bd444d2f2731f86814d92c9d42549d5159bbb44a4f1898f122f3741876a0b2747a95a2b71da6a882a1482b548d2d44888d3b52eb11164b922356021469708f28c78ade7e4b9dceaa1868a323a578f55ba648a932b10ea8e91d7a8429d5daa16888e888d35e2c526a117370b725cea3c5333f8ebd44ae5e9f8b911b0d93c14a4a561ea759b92712e12f4d5bcad1d86bb5523d44690d23b3f27e4b91b357a849d0a8711549d0a4b9d5daa123646d1520a1e2778e899204fa46cfdea242939d53726e1067521d0593c35daa911e20b278d88abd66e4450578b141db378a9058d92124f231db1586ad53e46cb921a5ca02b5236415e2c511627f35142405474d40b543c4b94352e43495bc4b93444c9429f8abf62ebf))))))))
(br 106
(br 105
(br 91
(br 129
(k 9 13 0x76cad072564ad3776a3c1b64abf0f64f62e76b2c2c5069590f2973713d3f87f9bc5c9ea6e95bb56613749616496568f10b92acc5a9253e844a7ddacb93a9490a228286d1f64a0b39eb2c5997f3b8b87d20ead10d5997f3b45ae4908592b42ca9490ae44e95a6f12b4ee6e659f6820daa90faa10fa4ac832cca0b2cdaa52565f8bf32e4659a764a1b45295250c9423e8332d2250c352176bd41cc388fabf4f87d07d4f922bf13eb3589072ac4acda468fa975c88f8afcacfa3b512cb1dab30ed9590228f2b41e2248a3d4a4ac8fc1c4be3e217279b92f505114ee568f116858939586d9dafc283013983fcdd4ab321642e5629a8acde768356c24445da8b8ad2850624476a84be4945488b4ec145dcbc2a6828689d2b622ed478a91daa18a83d9169d121af8bb22e5e22e528bab60e2b4a91daa111676a756623c872128aa2c568fa92c445a8830ad88a3d172945c4188b658a15049595b114787f2828959bb54b13)
(br 117
(k 9 13 0x21ea720e2aca787ae443d4e2830f89a0ead10f6582d5262c5970542447612f795a7c878b92b60e43d9643d4e092c161ea71224161e2168f8e8631d55b132664cc56ad4f627a59244ad47517079f90f226f70a096b3d8888f8ec1c8788d5c86b4cc9347c1656a908d15e771eea1116ad8989107340c744f52d48ae422a7f45ab60e23a5361f0913982a3b1307f5688b8ec1d4e21e9d21e8eaa43ea7c8794a4b9224fc244ae5e87bdd9717082a1e7ba3e56234858fe911054751154a3c5aa2ea11168bab62645d0f037a449f9389da4f0587d6c4767e4fe1f135389f15e29d3f1722e2a4a18ea56f712345e7a9b84893d45ac6770f658a725282a2f2b1431d14253c3c4ce224ce168bab60f0d10542e1e1172f13a93c1413a6f7ac3c2743a8738ed2487ae4df07a088727c82a168f0a982cbc294a9274db0f9290d09f4ec1507094d4e0e1533f82c3d4e13e3aac487a5e41e3aa521e5265ead8484392e5f075224a59c88b2a4a52763a959bc4391245c3c43672284a50e69d8ea1e0eb490a578a133744d5a7f0a5409123fa7e2eb3)
(br 131
(k 8 14 0x29b0917e9d0bb3e8b2a511a0cb1d52ae484a2639909252af8d713528a098c754a572ad226416665a8912e48725f134591322cb510ea75d9332d61614d57ab485916b9087458875da9e422bcb929a88a0b332d656a92961ae563d4b924287a943f92114aad85d3d1652d4e12b4bac48ea944ad2e52ab612b313a5781ed5aaf9992b48c12f41568a09ad431d414fa129475224bdeaad4581cc914589795ab612c712f48d2945a1e2b4b515a95ae41bc539985153a464e24445ac4a114321296a78e8485524855a8b05dc9e96a77a8a597695cbc459764b92b2ed232384c342949d25aa18e822aa7a7ae425b4b4cd5b091498aa7b1d23b134585c95f2d12e458a598c545791d4352d4bc26564551315a4869b31262295162054290c761717)
(br 123
(k 8 13 0xb10973ea841ae26538b95f89ea948ea1252a5d97170cb2fd3a3d513568975c889a0c87a26a713b87b2d4a11252a96a712e4f52b53d4acb09125c569ce121b4a5a9e975cafc52d5aa788914ead9fc4e2e17e659ec89a2458825a9f2b5ca5e1a8b0a587a1a15a0b6a7489ea1071752cee3e0538b9ea48d1f84ced7e11f1d3d41f4915f91f092124251741a96569f21ead93b092a44b99fc448e8b91da919dc3452973178f842d1f1d1062d30b47bd49292585a9443d3f41892c2d1eb9959172571d10d45d2eb912b87a16f521e42e56107254762ea565888c34968918ecc4244bf2311d8b88f95a948594e42c569ecbe0b929516445db3b2ad1f3f89aa49fa1e2847a87b48942838f94b10d7aa133b1ea84cad1e26291ab455a26262243d47aa35524b48d4ecc596c7)
(k 9 15 0xad22495a9452acc1624eabc7d659662ccaf07b8f966b9044a1c910f6b9548b959c4e7e1973d53e2e2a4b914e48d722a626910cb44cf691966b186859c248aabc44cbf368a944a4454966b995c14638c71730d828c72125cc848492229c399dc8b5cc3646122cb45484a262e2e56701052c856627cae92176aa63e21276c7c8f2b6b332d8e13a4598e494ed54cfc244a19cc3445845a94b376c862614e65845d962627b4f506b7219182a4a545acc2a512930b9479071f1da5295abb95bd45c97e1732b27f131128a8b94bafc9c85fa5ca58e8bf8a8848975c922bf1094b94acba6a062e2c4a11733317250c5c48d4d4951714657ad448891a6bb64e770f5569724557e8b8688ec5c4352b489176588edc5730521e92bd45788344d224ac2467f1f27e8ac4d4210e48c9c8c8f54766e4551d466273f0514894b2b47bb5521317a8f5aec3c529eb2504bc15720fead0ff1d52c5c549ea1431729e97c844651d58a2290c3d4aed03aa5d6222e23cda44bb54a1cc49d2f39a5ca556c25670b)))))
(br 139
(br 79
(k 8 13 0x3bcfb29d8a24b47123a3ac4a76585327ea70a6f75f853b14cb2629fafe3a91256659661968ec543fa3ab377abc4ad8a4ad0616b4d435152969da366d2254e225032763b656f75f848c8c8940d9616a5692b4f4ac4de06872bd67091197d9033ed663dc92a321f64efb50903256f708b4adeeef222535e2444f18a92529240c564efb62853e1e8a858c567627b194564efb14d8ca7a84c0d96a51de1f4a57d8f747cfb1113ebbd5a3ed6f20a4ae1347599312b452cf44f4e2ab2127dc654e4aca12744467a8ca12a51478292b84abc25b117d87d8290951ca5959314744c5f76b42436a12a58cac596eb)
(br 85
(k 7 12 0x28d2eb98f844dd64ad2eb93b8212958f85ca12952a69e9765bdc2b54a5a972658a52d4b9212b314acb87889a2c87a5487acdd6a704352d44a46261963ca274f2267f1231f08759c3e12c72263b9092951565abc1d652bdd01629151d68ac344f5d6f70914743fab61a80a8c2467a4753d80c6d7212f0110143cec12e3ba36033147596ef)
(br 67
(k 8 12 0x7792d838a57db14778977d90d5352d83ae496a6240cfb42e6a40afc1d6ef518c71277dbbd665f90718efb3bc759f6a720e859f6bf14a3bd2d989d6cb48877a26fb1254255e5fc2c4dd5e7797f3b14e29cde142b532d5e2c696bed0777bad07470fb5c8a529eb1659053dc939312265e28c5ca467efb53859c4d8e22665c14898a5658ed59c2d5e0b35c8b575c345a89e9345d3b5665cbeddf390ef5782e4a73b2631b3ac3ad6a5cbed4e29c53a2d1b0a53f93d46d4efb1477791b53bad0b598859f7272e531167095fc3c8a88b838a75a8992550d21f09598538995ac257e12e839670b22a4f5673b578a7045cfd4e6d1021f6ef5191b3ed4f15040a9e7a858a745c1c3ba0e10b3b9eacc81935859317da5d7301)
(k 9 14 0x18a5988ea9495a0e815ca5c3b8816582969fa73198ea0295a0566af0b91464babd02bf2267d8912e4eb14b5c9d67f0955c90f52acdde20e7da26ad0918fa8cb363823aad62a448ea948e95a2b5221071f3bd4aeb1f622cfb0fe244ad8fbae0e1ef2b22cfb029c3522435114855aeb77ae52e404ad23b0708b838e62627387c241f6ad23b0763889c8c9aa268d2058a9107d2b516415221dc4eddf3d11d45c1d021f73911525ddf011dead212456c689c1d1ab908cbee7241e3a29678a2a8b11545bec459f6ef56858a7693bee1ea55389d90745a9ca31cc569020fe45c051a23a8b5094647452cfb46c044851aad4bae57e22b3746d2b13b53b2c2028159865a568d4762a52bbc4061215250a04a58e85293d40c7636282a8c2657070913f935445064c93512b5c9971146859c243fc1d4a415071059c90995ae48fb2d02eb5798c639073eccb5385fa8c8792731a26a725c5f863a5463a656646d4e73848a711d1dead4b8cb3ed4ec5107146cb588fb41c45c4d5a41cfb1f71353b1c42e6283883ab4a31e612262a6beca393afd221152cddea311651afc5991b3ed2246c83bed1aa71de3bd07459013dd96475093bcb5996f7958a7c1e164548ad3c95a0256c9df6975c8ef23a879f6b311d778ef15a22e3b0715afb5c88eae5969711d839078d8f7658b344c4895b277da9d4a10d5cbbca3a96b3091629663bcb3162915ca5c9292227a8cbec4fdf689c14489630d9c87b94a4150740b163a22444cc519157779f73d87a9dd632d2b1098f8a58997e42515232a56584a93a8110fa7a65670b12d89896cae1213248c6d0b0bf2b8ec1c23672848419225f10648a7ea39de2628f098f8544ef09958a8cac409231d83bad5e6f))))
(br 133
(k 9 13 0x1734d475521ea445515ccce1a23a991d652ad48a8ad93bed6615a8eaa443acc12aa5909663d61abb1668692921e422a4438b8ab4df0d999157dae52f0710314aa947890a2c7a93f53e3aa928c494952a51eab6289bc343b92b12586bad1eab2068690d838a7d34ab958a6cadf6975c855cad0d12e125b4a3d4b0323a978a6c950d1331d47aa596f71421770720f335c8eb24a5a9db2741cee3ac1dd571f32c4b9d70d0bb3c527528ab4bcac133459093386c1d2a1966f29a86c1c7aa563acef2522a838bb43d1d3d44bcac7765a64ed5484c9bc3d6ba76a1c408b553480c350e4054d12580a741ed971d2b53327090a74a129480a4299202875ac1d66af05690f075c899a8c838872e52e48ac4959daa127e4fcb93d5ee1bc874943d95eb51425790eed939dc41cf75c8a13ddea8b8684dd3536a652509758849d349956c245089356bd45095a4252eb9818a12644092b4dc6f14f93a0e7b4cabc3d50f4044861eed4c8f550a1d66bf)
(br 145
(k 9 17 0x4ac52a2c80a6c4764286921475014592142656b921a2eceb12a2ed332129e759764f5970d8782b4d64dc845cc360ea7054c1c83ae52e2a4b52e53621ea953bdc424b94d92145880a6d667b84cc2456bd4839ee469ea9b81afc196a728c5994e73848a71135697e8b32d22c70b148886a8d7255501515134753626d65758a929c65ac48790732e3aa508b2430d4069eb917253c4c529131631d3aa6c53baebe15ac52cccb12a4052e3dc99a9f0745ae429e752b60e86a02406623dd078ea6c87bae9a122a72b4b921a4d9d65cac44895a29e1ea59485a9670143c8dc9c56a0e8794a4dc745194e59937133ad32ef15a549761fc4a6426f5c88fa5cb57b89b24a7689b1734f83acc47475ab58a20f1d0eb45ab4a6c057297778f715a50c1c2449b116b983c3426e0eb312e938509074cc75362034124e4bccd72ef5f877996a909dc75dead07d5890156afc32cbf58880afd5a2556709107132ef598838993b5df1d54880bdc1fd33071014cbbd5a9b639ec1163d52b2123665c361e2a4849529b16a40c4ae12975c9dc8792aa77b91f43c65a269103dc7dee9b638a794e46c7b56a26c70ed46d8e0ed2658f1d65a6c7b92e53a945abac0eef71be82116469dd6a0912928586c6d4eb977aac12b3eac4ad849360cb26e3f091365d996f55f8a732c81afc65a9490a1a95c24484bb538a7598a75f90d0bb3e8a752c8596f58785acac4ec88a135b45956a72222b6120a728a958a445010a5959038fc256a9b0959ce4a7a88fab67b4ae1213309202929eb034dafdee49cc529e92afca394e2d5ee9b21e4ee06a57787bcac88a6ca707d86bbc84b2dd69f)
(br 151
(k 9 16 0xcb3bcc72fc5498e2e4c741e062e45abadde9b1d67d83bd52fb969033eddab318e7b8fb40dde2ccf723289a2a2d4b986bbceb390cb868b9839075784450753b1453a1a83ae5de053c9e1aef212aac0d7e40c2a4b186bbd1363a4444cb93d52120e22d6b0d5398e1170d0a1adb1c1b5f7035f8a713b5385fc24f5ada2c90a1b1b1ea54e0eeb28e3f9194f4f553bed670f026d26121670910d4bae6061f690a1aa727a57acc86a0642566bf8787d9333ed533f484a6a7b0314f5ca130d83aec5782d596f71765c8ad53856c24879768e95ab95f8b9256bb4ac1e4243c88bdc359d64d94e3ac9b5c96a5d8b91725aa3caf95c1d523dc097adae5162b5362e4b517e8ba5a56173332d4a6c25770786825d72f70fb15a9b5c85ca3d77071092e52e2b44bae62a3d45255b091f62350d2b516b983afe0617f0315e2be56276adbd54e2257e42422552f565c3c4754e1430d14f1d3591d4d91d2bd0995c1d8e0cb4bc35071625aa6c83c7411695c1d8a5aa9425c8ea962286856c362a4ae0eb916a2e4ad465f6256b92228aad60eeb77a4c2132b8292b2422b73b63a9c5752198afc2a66252b2c8da56b37a9de090c3d1d47e76109476768bada9c5aa1aef1ea868b584cac14b1f4ae1223ead95d98a3b3b88a6dee222ef166295972703ec557e29438c55360fa1f562bf658bb59c244d9965f966f5818368f788a6c4c61e4ed278c887a1c81a1e7bcee22a510f6296621eb35fbd4958bb4482b66a95afd2e18b5d2b54d5286d2b50f59c25f611977ac4af088ace0a7d8fb2132b13588a6dee28f11136f777ad5d69f)
(br 85
(k 8 14 0x42476a2a435d71f071479964a90d21a54bacee4ac4890e75a3c7a9d6444ed43acc57b2d3e44d1d4042941fc7356bae12475eb210eb828852463a16aeb2ce770d5388b0f6449dc22289489eaa715e849eacb029e7673848ed7aacd8f0f0898989f4d90944c53c3d4a435d62949f2a44fa0644d53116290f40c43dd70d11654c74898eb86a0643d1f23a8f54c457223e9b21a87a1244e228963886a1e950978eaa426e3e87887c4512c765bdc5c95a15b13868b90ad5994b13818912bca53ac5ad164354eb9878c522675a765312b5c9d63de2618a8711e62bdcc79da2c7593b87890ab62643d3b8da9c59a625290d759313ac5c94a1d5d73b2b8a5079808ea56ae51311f86baebe57ad62221ea52bc5061ea3c4dda0eb8782850aa78dc3425c4cc565629e37011368992e1525cc4d4a14d1375bde3aef)
(br 79
(k 9 14 0x47dea8abec3d63e32e4f03212f70af2fcbb2cdea84c3c4de1215eed1db3f5164e23efb3bcf798826c877d9ef310c78f9ee87c2481c9c93a1e7bbaebf1110d778a73ae1e31429d22bf7bc7493863bd5038f8538a759c6c849eb2b14eeb87c1452895cc53657903939d609b56c247d8ef5abacea40c9690f7590f98bed0e15eef10995bdc2664275c3e3a03acae12f7090a1d4e3d5670f22a2322c64a87a964e2fcc710e2247b63c3deafb1967a8454eb2b47e13037692b04dcfe3ef501ecea92a467e49657273ad0327e75a070f82d1c46d27435de22ca723e4fd1f538a763bd509878f511f2b23e9b14ac5049ca73f36884d6cf6bf7b831e131f25615d5f9ed1563c9d033ac86853c36b618f2d4769e2823d69a8ab1e3e2d32731e570f8284fc75a7ea78f82c4ad8ac258efb40c15bae9f65680a0627aa57d896cae130f049d6aaf59a6240c87bed4a51d270828c95ab575bbc4d93f06d539533123a9ea958a3aca529c1f5d6ad038a3c7b8fa6d6a22477a6b315fbde233b)
(k 9 12 0x1012ecb381afc5990945527054a3e273f7db1c27f11548b92d61a27eb981889aa58ef713723d5e46d31465210ba409db0d538409db0d40d7e10d53c1453c4448612ed5988307abb5528f142bf28e8889976acd8f0f1f681859ce61a31c5998e5d8790f52863966a915e5fa74878cbae90343e7aa50aebdd03a3a029b0369670193a1e27b018da9e2244c4b6224e5278cbec48c345f967031665f8af63c3ddaef0bb15f2b8382be570719653c3d520f594c1e064250323665c3d8e0da56c55030b97d8cb75c3c5c8b975c1c4c5f61f6b90959dceab575c44878569424cc54a541e56315d71d7781731549e06bf31c86a56435035f88b08fad9970d5393715e8f32c1ed6250afc44a9d8f0f136222a94794e206a53ad724450d21a95c3d960a787cc58e47443d8f315fbdc5784db1e3a4491140423ab15cc3e621277bc45030cb58c3d4a23b0f16a2d5970d14e106a75a8b52c5971175bbe7693))))))))
(br 117
(br 91
(br 119
(br 90
(k 7 13 0xf2388ff9e90b4f4b2093839313c5fe81a174d36858a2d531904fc8e061e28b45e1e26ca185c9483839c1e2e40e461d498c3c22de2ad85c541d48795448e929c9f491d654248d630d10d4b53625a759592323c5ea562f6469b4f8399273111649c9452e4a9ea5a8f27a496ba96926cb878448d35d11639aa52b21aa2c8c25e1aaecb55b11)
(k 9 15 0x2072b20e8194e8ba7c309031851654ab44ee428aa723dc26caf03a08a6c850d27aa6bde2e22c86a44a70f64850d45ab48aa3286a6e67231fe0ad8cbfc49c0c4765b07a084895b151624dc743cc347f92183a1b2d2168e90b56c666643499a720e74b2c55b191223dcdf2d8ba5c4a51d9990342e4a2cc86a3aa38b881d3515054c2d034ec94496171d09128e7f0d91886a0e6f0b9246c22451d37c5e5a13a56d14a514515f4d908af2069d408af869f441c9cc2d0210c4e9bd524ce1b1d8ca84122a79184dc944e65227325919418ec4dee50448c96061231d0a92849d3a88926d2325859394b49ca330b11248a3a0e689cb55af78baac5581c53a48962939493f50d3b88856d0e16090a94a13cca456a5a25c793ec441e49752952569623e889bdcdf1da092327494a468b2529323aa10ad2c93a4351d48aad4e18a59912a52429d14a11d458aa89549114e8a748aac57919152ab8ea864a48c4a519445412826d13d489431da99cc50962139a6c65254c616b38bc3c90a0e1e61e41d1312156c451d05495a559e877224b786dadab63b0f23a25f1113a5295b218192913b448ab56c761e43c9113644c748eab6175d45919123071224e9370b1371d11d508299ec73569844b515488892169b8e91d56c8f0c2469fe531fe8594991a6d5a8b9992913b1127d390274ee44c8cae27448b2cb328489a38274a74749c3e4a4cca6a5a1be3aa121e5588951b144e63a4f892a242769b1987acc22629a2e6614b214549cc7616ad8b84ce4227256c664613a4896e3aff04eaae3a495318b89127652122ab1cc2b69a8b91c3d4ef1))
(br 89
(k 9 15 0x14789c1413a50cfc54942475034ad3a6f82c9414220489274df3f82a9c85a068484ae826f10258a568ea2c4e8818e69d3792f0982cbc15b2f4b882cac9f097a3937b7c74de2854e4be130713a5584ea5a6f21a7f508988ad97dea9ba0e6f4b8a146485bc45cc16720de9d2849791e84a5e5617c42c794b8ab163053c51625b312844fe269bbc453adeadd05126f1562744bd04b182885dcc2a4b28913f89bd5e212d399d5427f16242d092c52e558f529612e7f0b78a3e3a17c46498a3af185a3c44484985564b5375093141c55a971312d2e8ee30cdde27f568b90dab11029d0734e97279284ada0ef107f969074e871226124b495a0e6f424f2974fc5c8aa4294a227a8b98289dcc5432531309d3494b377886140c7915af11562a49d78964b113713b07a38274a12260e7ac4cfe3d505ad9be82274ab14a217034e9e49f93aa113a9f894a7493a9bc64a1124bd1d2b08992a564767a22d721164e912ab25ca17a8505133114144c95e22569eaa4b12e492a62f147d6c4b88b1e29d2189d105a8a5ca895d15b4d78a2e164e4890aa5cc144495af13fcde2e2a49d1122253aab0459b4812254a548692ac90844d6e2e226a66f4ebc42053aa15389d15a4493aab04ec86de294ad0e69da59e46589315a18513471130b9b840a166d5ca5e130f)
(br 139
(k 8 13 0x1129ec749116284ab517330879237345c0c1ee2d666634785fc3d57238c3dee2a6668f39cac5e83c51e7f94c7f88d3c52211a7f3fd5b23458ff474468de915188e95a8b082c751e1431d7f93e24b4123b3d879cc8ea8eb6a7078a44ad99a0611e4fd2c4794e6f045a928f3a92d488a922d5a4fa5ce7072ba2a453bc63a10da4aba85cdd2356857a3458ad45c9053c51e6f9c8772162455f3906f50c754617c509125687f0e23fa2d4e2247f23b0b3bcfc3babc999ee85896a728b5688b2a63a8f55c4c3dd1e2d5fe1ac5abdcc616b0908122c39a3e3a95c166642427a6753bfc2aeafa2d4f0f08635a329f9188b1172f11d999ee8f122af8993321e0f33d4fd1e06cb)
(br 129
(k 8 14 0x971bc284fa37d0488942b527e97c4c4450997a5220a5a8e7472ec213059785aa13377f8a11c4b987a4e5604ea86530f109499172f899dc1e291232ad09185c3d164445d89bad61f298390f22c435117fccc10597a1f253ca121e49d163095aa4c828549ec935aaee5621f051561270f4e9172909d8786f5d8f14150f45cbe268f0bb42e0a22a889c45ec956a445154950924a5252584c14444e217b1192ad65620a6f89919116416125acadfe25c25d5f5aca4455115acbe0e9b04f89f4ec14fa5a8a0a34a112b3a9095dad409f4596b3d8884daee4af109b284a9274ea495094f8b506d4dac4a95dc165e4144dde28b0ea5dad44e96b097f894a94cd26e3c89b9fd3a7d14a5487f508a14ec943c8219dd3ab52564ad3d979434dede11a9d3fa2e1ecb)
(br 94
(k 8 10 0x2749f24c49ae42ee1f0916aff2564488d1270f5c8ab10f45bc55b1313a5689313f0525d7224d371bc56a5e6624c8d15a5ca5e125ac1c256972d61227cbb44c88cae0a48c4fad448e132b1565ac4dee213232570515af10889c656b57f85dc14f10e24acbb89ad60e9b05d9473f828b521289c8dee1bc4fbc4b5839232222763af121a91ad5fe19c8b4250727a22d275b15654d3f3d9162acbb2128b298ab0ff42512b539d0c274f622556499393c50945c4e1ea7)
(k 9 14 0x1ff4d0d65dc1443d05a090f4164a1767925e12414ff3dd6a630b5838add04b57f89b21e8f24687ae6122466b16abb829cc1965cc1465c3e822864a25e12143255aa4c83891a9e1e25e29ccb7f99c3fd9a559646585953c3d4a19653c3ccd13665a5c7f82acb2a787bc53a19c7525cab0cb1dd4a5588aa354f0f5c8ab0ab89891a1e1f5fe8d2ad4e6109b41d7221ef1899e55a4247fa6c0fb093d4849de1e21e7d425fecb0f71425191850d0e1ea71425c94f074fc847ba1e2268b2e4a1838165170f3dc2cbfd963dc8c91d78942ff1161bd0f0f538ff42c99c1c1dd1a2824ec1487c9492a671d5088b2d55a4450b1571d10b5d90b8ec151f1312327653878b54760e4745a90c8ea8dfe43d3308d45977231771328e0aa79f9331fe83d0444519a0a668d2663de4aa1222535117f90f7bad49997624c3796a8f2a9335786f4e89d12699b2cb945c1656a907fab489a3c54962cb878af1073dcde9728482aa44160e25c4ad73057fa2e6643c544de6589b44573052a24f8579de1e7ba864a0ee4fc150712250bfc4a6a6a1a470f0b12a6262a491469425588d51cfc7fa1e2b49155a2c8ea52f753858c3c6594f2311a0635ccad374bbfe121ff2b1febb1961534348d4f0f1097fa469f09b3a90f25691a7cfab11ee1d50f2a9073fc29ce641d270f3b8ff48d3ea11557f93f3fd76246a744d5a3dd074fc456b0d))))))
(br 93
(k 9 15 0x2324345e8ef09559e22d49f13e4257a86aac13f354fdf606f4dd36122330986c8d4f1f0799789307993c0d1e0f52827d91e4e796585ad0d190b59685a9f6473cc9d662867d8b559cfc5acb4a1a32446a22f4cb2e6825a91917b117d9e4a1a33093b8cb15250e428691e264979bc2b65f0959a1c2cc78cbc4aaad0b9294742c3ccbe127757859a64b53ec65895acc4ad66bd1965cc0e8217a96cbdf679282af0cb21697ace4248e5648e1b094b884a0c9fa129f1434661a314428e244d0d7aab242868549ee7e50e132353c3c5990f628b34ad5e1e48c9528311154ad495a1aaf047788b32a56a43503878818814461b1910d88aa506879d8206599e532848a95ac3c426425256642606971495990981bec579f643cfb3c9032a56a2cd2e93978b921e9907159c24969432cc88c0c38af65efb0e225b092e493213031f64cace5e9728e2e453972a9206710b338cee223ecb911159909819c4a997ad53e11957a0c9727e869e2990b34351eb585c1c20d5e1530515154ad51e2fec512a408b52ff095ea6c40d022127b4aa3d2e21c4f9330c29ec0d0ef108325b0d119425070343ad48c9094a84265a7896a635e93e1e50d464a2a9aa0a330981a5e3e0de9f2a49390e994244390354ad5964cc99bc45492b485e242632832124cd0995878af49f9093386a5c27b114fd524457a1068725c49a7e1ab5838548ad9be1a5ed4c103194182a6328383cfc32e469f53831a5c88a0e93a3244453c666a9f1463189f841cfd5a872aaa482891a6cc58489b25c1372f9aa1ca788af5f6ff)
(br 101
(br 127
(k 8 14 0x7f2328e91787a3c43d1d54846a8e2ea70f13edde4151945c75244819de83439053ecf70fb77a4c7d91737a8c78a1f031527788b45e7a22eef22e7baa6564248b45e32834790d10f8c94317538872869393a3ec14508a941c5c1de54a0e2f2b14e8b8834382767b1752c6478a0a9b4fac4434ef28c9b3f849c9395c14959264f6070f4788bc8c959093ba2f0f3ec8ba4f054fae43c478d6cf71428789978d0cc64142848d9c88d4fc644dddef1519374ac5ce4247519779473de574124286a57090c5466765744fd2ca9b9c5d06af26a143398c87520c29e330f07520ce220e22778692b47c9c91947d0687818f72328b9ee831167bc3ca754818d1e5792615c6324e931625093749ce4ce21ca2a9aaaa4cea47c5495c8726e9341c644992d3a94b5152d41c444e52d41c35deb5)
(k 9 13 0xa943484abc212b91522135186ad4a79182132197acc11b3b86a9d270f0869530f4992112b87aa65ef70b58692d445f6265110ef298791124e338b12d5ef0f21e7d9fc868fb88a1e7616b032228cbee5e147519bc4a57243d6a9791bbc21eb53ec878b17d90f5abdd1e2265b20b391031d14a8343d5e2d50f1f68790f7b8fb3dd4659bbc7b89143d723bd0f5a8c521eef59a5c7ba0a4891915262c163a3145488562ace1ea70914765a879192330f849190c52a5670f7a84b11a6725625446aa6668382abcde20aaf10d5a9272cdf6ef0b116259bedde7b8a111348bdc46c155f3943c5c8f92f1532316612fa19dd1984859cbd237ac8424b47829092c6470d05c95c2e4ee7f9791f264fba3c0e1e232b1276b321e91c3497a4703222465625cbedde3d496c643ec148d852c6516a10fa5290540e7a7a84ea1c428da4ea96328320a8192320e5648d0f414ee12e419c482aa42190345a35eab910541946af20a7da6a3ece21e40f2a59ebedde2c48e87966a843362240a7447612275f6a58cace2e9f))
(br 89
(br 119
(k 8 14 0x8cc0d073ec52c3d112063c4b5839f63ecb516a3f8b55390e8511b4394eb1879030a7494b533c3c3386788bec4752da096b07a3a4c494a787941838a7236fb0f25cad6229f13951e0651df62951987813a52cf51953c3e3a25c8d8a9abf3d87a9c21e875a9f653d1e22ab2065091515b110bd88c1d6a46427c87a3c45f72f29a2264a98a322232d43cb909f50b361a464b522af12220a13fa7c6fa3cb60e28c670a3cc5128c88f46e7b0f1027897228458cfe8166ce4989729f22a21e3288ab5f71723a23b37789214c61e3c50f4c821d130f4664a272a12731908992a3298c3c29b31879215694d9c8bd8ebc62e46487a333109aa1e32f14456b0b)
(k 9 13 0x628ab3f8349730529a9e8ab66bee723c462c1478a324158aab8e8f12568ec149b85e9722e4de8182ce44157b0d0ad85ad55e414fb12b849e27dcd44c5f61dc7dcad72712128d83799af5969e28292d7d9fc81c653f17206848a951c378c5319fe2e45c8b9fc55d8a24309a1d1d5618b3718aabd1c6292b2f9093882eb15732f4984e93750d175d26e51e631726e98c2616294ad8fe6f08129437a134762a1c54a3224af14258a931178c921a1843af4439dd192b66f0b578a12d420ac533a362d5199da4c51e0a226222874757cfe294718c894cf42967a8ccfd2162aac629525096a46c8cd4c9e8a9315ea8cd6c54a323151933a36fb3789e9eac522223cc552c655717538a7078b36b6274792e4e32722e4994f192b67da360f592a13673ee5e1730929e867f4fc3c2a48f2bd065689fa1aa7878b53ec4b96a7dab4242c5a39093ecff0f9789b2a4789f625e3a4ae0ac521a2d51e212833c4b557cec3c9427d890b147117ab94b96b2f49878942ad12b474dea9464788a3a1d2e4ac4bc74dec58b824298bc55a1be3b1728e56ad61614f0f414b549c9b1e28c96a53b345aa4e2d53643d0525afb3fae53f07))
(k 9 14 0x9f42c9d90d424c6ff0634193f17081122235066f8b83192d8bc35fe45d3ea115a14b88a3493868ff24dde45c8ba22f71064dbfd0714b88bbd3eb50f63fd0b257174188b27d0d4ac95aa48589794bbd270f11a24c49a7c46aa65642c9f1270f13395bfe1a0639ba568308346aa441c2e2f0507727e124361e42c4da164b6230d7b84d51a2ea0c2a4859748d41c7c469529cc4e2e43c43e22b514689c5ddeab21241de23c60a43d19414f17f8ab1e30711a4095629d2652c3c3fe32559077890b20c932ae1e95908ff0ff4192b49c3c49a167fbc4379060de9395c144861eab54825e0e630912b5e31311a11337ce5e2a31e23c52a3fd0513af140844cde9111337a041a51a4894a4ad1940bc67243dee8321e9c90620e3e4753989aae2e3fc85aac8ba1610741559270f1564f526839078b89aa731785856907217fbc5dec521a47d1784849cbd178389b116837f91311a474ee4dc7c4dbdc20e2eef55883a2e7fa0c4a5258590d7f820e83a59c6229b5a837ad6205468323a42e73134ac23a839b84ba6c2a6768395bfc8e93e11d7fd0c8baa494c2d0707828ff1ecab1de6344c212c58394124a95c45de54c8ea52ef53a4c42cee8ba0e3fd4e2c41ea06722b4559074f9ff43314ef15b0b3087fb149bc2d2e50490a3a7fa9d1722e85c9552838793744c89c3c4f9364b47fc755a990499f48888ebbd26ad8792f24c77a7e0f411fe4452983ad48391f15a41c84206731d7fa9c4e51d26ead51851cdc96a3b1f44d2b25b0741c5de2bd)))))
(br 101
(br 119
(br 127
(k 7 11 0x4642655e54b1c5fc9d03049ad64e2a4b58d83c63ac70bf2d6328ec9c10e831d56b03a6a24a58bf117465f6a3938833c4fb162bf638fb3c41b52651ad451863a4ca3aaafe3731058e3283578a10635794b80ad451a32fb9389f15e4f602b51194f93d80bee364ad11043a0d6b1981a944062e1462e53f018d84fcdc22c835aade06404518b93fa7e4e284a90998eac445add8f23)
(br 142
(k 8 13 0xbf246b12ac4e8934588b27666b716ecd0b7a1a76af11925cbf93a662669da2c8ba7612eb799abe1e2863643d2746c6392e5bcce470d0559271b16eaaccd7e1571b0a16392e25d6f3349e46236a1236b32ac9189d99adc5babde3011414b5562ac99add175f93b11b5584eccd6f017884185fcc4a549cec2a4b12e4a54985493a509ec971066693a50a24a08ca50a956f3387bdc78816e9b4ea5e660e6b7152509175299c156735b92e3357e1f62250d4f263631ccee9d878294eeab12651a2ebf8d8bf2843b97e25cab288ca4dd4f50c3c988fa4dd314cbc5ee3c491284970509cc83879e27d3b41de1e5fa33170a58b9daab0b3878b378a655f0b)
(br 102
(k 9 12 0xb387a4c296062949d87adc51d157d8b781bb47d8bf2d499a5cb38691524478adc5f9e29f8188aa36bf23622cf725d6e22cf71364994b1b43ad6032f10349d665f8b94b88b21e809e47da74869f6a9638a3c0d0f20287a5ca3a024054228566236fb4350f54b1cde494ed28276ae449e028792781afd3e4cc99c344e9064f894a434f4bc3c4eac64cd45121a085b10c6792d8d37035bc8c1429f2461a0a15a88159ce5f616e730df3348cb3878a51464b94a59d0499946bf26625c8f0799da25670f12e52927519254f566fb0ce56d334594f49d4653d274bc8e0317136518f74b83dcde9b1ee294ee9309b36a1c7ba5d6a10f030f24e86f4bc3d1b5988d9ee4c92eb50fe3392ea1236a35f89d0b5529454d93b030f229497b19254ec3c78bdd6e1073711a3d90e4ccb53b50719132f114f58e4294a3229452a664a284998ac3d5f0b)
(k 9 15 0x4452345c8a92378ac444446e2b294993b26451c5d3ebf0ab23688a46b58082dd3a9746cf785a6c85a2a2468ca5c85bed019984fbec21d6a1dc7355c06362dcab4a425c73a1a671712f2329a51c772c62ad3ab73994d4bc2e1e14b80ad48b92280bec5596e8b8b51524b8e74d85c3dee2031b13d8b8a922d3e22c735bc3c445f62d4fb8093d2de1ef79d88ba5c50ac428c8b99df6b30f74789dc052622efb43ad64ea524e4344394a5fc0459a670f8b845d2721e7380a9421cf180a1eb39d90f10f39a9487acc1669d5a9153c4fa1673776d1616af27281891c0c0935a83ea4c7325c6fa7c2e9b0f90896922f713d28aed91c0c919ee3b63622f1b3dc9796bec458ab5aa2e12e53d66fb96c3e22256af48c3b455d3e6e12ea7bb6470315624f234f885d3d179c83f9472d14640cfe27e4e7909f24e4e8199e8efb0b794a462434d8594f4c62f0f8a887acd2312245d3e1174fc8cee28d0f2449f5fc9e1a093d76228b8b3077468f28baae96b510b45d2e2668d1b6624bd178aafc9e933858ab27aa6cccb38bc3c49c4c62e9ac551a45eba22f0f22ef7a6bec4551620622e1f5f4ce7a1428aa2ca78b72aec697a692786c8e02b9))))
(br 127
(br 145
(k 9 14 0x13a4dc0cbb0772448940a8c9b9328690143e2e1226b819768b122528416066722c24490a2ecd46a8d7e43486a6a9921b3b0fa4dc143e923171358ba95621fc5193533d5d37212a6a0b270f2469524d4a9458c551c5d72504ed1f628290bd5322c431a657f275da7c316024889f0c64fc84404cf178d83b8b531a8c3fa7e4e18a9f2be54a2c53454cf4b6234a945c5ca88a945c361e47478a7c5ac8424e995f96b0d5da9c22ca907d4f89d2a427952a545c84848a945c343b9061535b45c5e1e15214a4d8fa9ea2d6b2109b5ac35762947d1424d9214e93d0d25299b194150d45ad5171224484dd074d52936123554ec2606b70814e9015bd1f4c86328c8b11da0a6d4214241b348e8811bc8366a8c9b5483fa2ca327d621e28b11d3ed04488fa45854d350d4b507171361dd3b095b8cd47462952489bc8c912a10c24287b26a996681f4814e98e4ebf19a48a724361e8d538a314e4b51d62a4429cf6952a44750d3a8ed9da0ab108b20e5628cca4251d4b466cd512242cd19a711313e8f7275f9313c423684c752d3b4c75311f318831e4bea34da6576c7)
(br 82
(k 8 12 0xa74263210f1b49df69f1278c9115a931063a09533d11a2de022d6334d87cac2564f8ed4189f21276a0e9aaf1dabb8c85bcad0120c8c94e44d6ebb2a56a20c45a9cb727c5b93f310fa3b94e5b93b1ee5bcad0627d274d87c844ac849ee8326b015a895a3a90a72af0e651c9e3214e28d3f1b7d854cf498a334d27a152b727e9b3b0c52a53e2a56e1ee53adce622c418f73babc9f2328e88b2067aa731d0e1f1705dd044ad6f212565dc456a16f218785a98c5aa1c2dc4f906b12067b171764248b5b8a15ad363303)
(k 9 15 0x1192767ba1e234a12fcb593c3427c78aee962ed7e15363152bb3dd065ce1e464f143e172104689d2a507190834cafe7647c549e32d49e86c705aadc2d56f63578458a95aade1e15e993b423d52b5938af2a486ad5ee2744cabcbb2a58f2b078a4478a74a91daa15b887a64a95d8a115250c644c9214e9dc95a6d6b031ee3c4fb5d8bb4f843d522ed3e673dc22e1eb7958b727c5fc6c4d439a057ef72828e8812a49f9ec3e2e1355fc244e99a76854b352ba2866bec5dc6d099ac647889b13218d433549d7f1d6383c5771916e27e4e2a45da7c54ade1e2a5ef2b17e16e22c7353d0e1e0e653afcb57b8a5a5a7ba4ebf51c5c4b61e01c53f2743e86bf0a393bee12282bf25aa13c45f8a978cae3a29c50adc28c2aa0e2ea91067da56bb8cb1c1f64e8b9418f88fafcb58484ec5c5ba2c5dc240da832ed0e1427520cbb5bad63303a6a24177131012eea689a9c9da8d6a1a4234c643afc78add3a2fcbb4c84cad4b117e87adc7b8b12361ea72322fd1aa38b843d06b1106bb4a87897f1b12611945c5e870f08da428d5fa8c789210db355faed3e09f8ba0c8b9721332b0b7a1c5d070f10f8bbeca08b716e53aeca229d32f11ee486729585391e73878a713d4b656b75dad5522c48baa49d05154a345484cdce762dca9a18f52dc7aaa51b0f26a44c8ca0d621772d25a46bd552fb14e26d3229c96bec8ea6552f111da19763b47d2354624e6324e23512a34e919155464da7158afd8f31)))
(br 123
(k 9 14 0x43c84a1aed17e0915bb1ca9558c74ade31d1e24ae1f0b256142458f554adc5b85bb3502bf8b90f10f7ac5c5496e2de031d17e3b53555c258e0f587cac8e88eaae1216f1d87b1c84c0c2a56e16f0908d53b357e425564256b17a6a24252b98590955887aac8b21e85d36424851d11d55c443c50f8ec2d522dc49cbc27917330952a556475295bcac4395f0b869111ea84d360623ab707a92d506132b55a544cd5e43887a831d23b2d5ba044b50d5c9116690f7a9418eaa44897221b016690f1334acdf2d0bf48cd5ea4d50b25ab7848a942c54aac1bd524cd5340ade3b691023d499946b910f99abcb5378b54387aa129523aa955850e12a7a2c87a5a8111d47aa56f4d8ba5c5a97e2d65e43c87c4d6e2c42c48d31afc4d60287ad45a89d5f92eb78b87dac443c898ba56ab4a87d89787c5c45e1e6322247487cae161eafb2670f8ba3c95a1e13644aae3b1354823e2e49aa43355246adc1eaa98bbec44d522a56ef11622c48d8bafc4ce224ee1e23e87cec46e048ea6b1344aad8f312168189c8972be5648a5437895c95110909be268bc7682a955903041ade2e16f4148606485532b1358b897d153d4d607015a847d570311e4967249ca6b1603177d849cbc98a9a9492554c2c629522bc77858a1a268b5bc849e88d7a87a8eeaf3193d15285bd41ea63578893d56f433993d4ed09099aa67b1d08f9d93199839ade86f541c5e1ea5)
(br 129
(k 9 17 0x42d19a6a9453d0b3d93d55ae41be468ba1645c86c8c91c8556f524648d9a0b1a6cbc4869f237a905125449ea1e54d9ecbca7c8e4e152389421f4714b91a8d84ba468aa34f245ae43ed195290549491cf5732726a4d556828cd296330908ca966e9e9199a8918b15295e1e24693c144ec668ef58ba7c589663d50919a3b52f7aa134d12f84c553e14d7a99aa910f7a99a1c50eb38b846d1cb31228fa2f0902f8df472670f8b9daf511943e2a083878fe9d21e9559b355621a7b1275d8bb26aab489370908ba853e13a7b59878a7c995d88fcac20e3e20c954fc641e4de3d8ff4f2a646a6d56cd91b1c2750e4f880cbc8cc2d176685d93f2f25e9ba4f0b20317848f52e481202425762e48185a2e87222849ea5ca7d2e4bd0b45c97a1642e2ecd09aa7e5e203358bc262a0979bbb42353e55d3c27d722ad3542d221565193ac74dc244b89127e6e8ba1ef51354fa1e28cab29e76a7e6e11a4da7c80ac620c7f9ba1eab63a2ecd042499b79ac5c8634caed3f2791afc25c4bafcfa2fdda21c27c91a757e2ed015a9e32f12591a2b1f13b0f2224389d202b53c65e4544e8b54dc8c5596aa58fd1426cb53c48aafe5e3c454ad4ed8f8a91f45494ab587d8d9a0bb5acbd1f43c294f24593ab321e22e5f158984950da6a472f123a08668daa92949d92c3c2768f177a8a10ed4f572972ba769214669a9ea942869a1e452943253e8a55a8bf76d8c3c97e2469f5092e0da97529db511425f89ec8cfa76825c7387a02a55aa764e2449f09143afc4e88f5a88f27d2e25d7f2745c8ca2e1134da094d8281a9729b91c7ca68971625ca7c4fa760a1629f087868daa6a4480a469d5f89b25c1dd4a4baed015acbe12b7)
(k 8 11 0x13e46c51a47275fcd44ed3e4b8bf1398aa5a11aa5989ea9f8d89116701202bf24618a5ca5d6610276a443cae42ccf2a551a7e4e11614a735388b4f92f4319a4b5317a93e4ed2723255b3427632f553ace1f171424c515589661768f8bf9dc24f54f891123093d488b348aa124549766c7c336230f558809770923e89884a7e4e910de1fc999194d6c71f55b364613aa31cc8718d13146549664b51b5588caac5594f37aa67249e022ce1ecd2628d8419672d46e8e4c42065a51e62b387bd62ec7)))))
(br 119
(br 89
(br 133
(k 8 14 0x46466bc48b866a0d6e15a2767280b352f4b19a12e4766e6f2dc7d8cd3b6328712310f19768875ac85461f6ad15a9b0f156a02a5202b90b721c5a9f6759c85a8c3213c55a48602cd2465fa3207e558abaeadde31d45cfc404ed5b83aad4ed5c91951c909214a5e2ad09b26ebf92c059b0313121c262894e888cdd4323294a4288cec36a233145add4a121a69da0655ba2e3b4f5c8789033912b312527906f3396e484fb3b50e4bcfc37a4a46521769257da759b0f0a79571716b075c88bb357e29480a1eb920250a325f9e287b350f1b10e0a2cde031b4856a48424e6f1b52d7e043b3555908bd9ca0c3d90e8886190ab51d8c8cd126ad07956a1c28ebf8ea644c9264d50eb50819ca2a3366a2fe3b177885369f214a424d6a76c6443c943392e3dc761eaf)
(br 125
(k 8 12 0xbd81d1c96ce45e9db0f1164458ead23631e269b20687878ab62613a56bc456c064ea52068da1e0753c86533d1c76c6c0ff4b25d3f2d25253e5b0f8884c61f1716a444f29f24622227d034f8b931a3cb48d832a067219c204873aa8e8e87bb62a26e02b9021e37194065e040c550151cfc4550151c9ca3c0d1b20622a7f938a349d1b5384fe8f194558e46d27809ee4640480878ce4ad24a9ec04fe40496bc5472710e27b0153c6c1fd4a1313999c53a3d1b378a399c7314f1b43c3e2ecd)
(k 9 14 0x1070ed20283a663ac713b9fa4e2ac53a2c39956156a745ade1ea50fe8e9274fa0e16b27808a71073b4793d9567f1569714e5b85ba9e0e8b87ae44a4ed63a4e13ea10ad4596b218689731c495369dcfc4f62f278089f13e5b96c3fa4a76850a754e7b87b340b79fa8c4db1c63a2e4620c66ab65a296af12119b2d4555a8ea2e0e2dc76a1c4996c29cb62be967b25231c76a1c789dab79d8b991a2c5caae1f131da1fe468b87f22b173b53e22f3748c2bd328bafe3a4bc55943171565fc746390e45d5e22ea166ab457857a84444f2b55c857a859a9f86888a5214e9f15e938ed4c3f8872530731d262ad4e2ac8398e8776cec565726384fae43d89ea14894fb354f230a58ea629ec5e1e13ebf13b4fbc45c94e63aac29d5627a5ecc5275ac442657e1fc5ca4e66a4c5ca4e66a1d6b2f1726695b1fcab8e8529fd6a334c79289ea944294144b354f231316694986a4a524334de558f12ad4b418e813e43d6d9abf19a1e48952ad452aae7b1780c6c2b5e20febd3b422e22ad5593b3b61e07f56aad362ac92bc44589dc3ddab75286d21f0d13e246ab21e8727e7a4bcab21e41cea931113ca7e1ab52369489f919074a61eed5c83cadd2f48d1b03f96f234fa1e2fc9d9372380c944396e2fe5e1ecb791a2c242875693e23693a4c45a1e022f43ca7e46b510649450c853e13d276433b87bb59b03)))
(br 99
(k 8 13 0x6f49c9b242508bd80b344057e08d56c84ed475012033391bfc5b9fe1328b918418837fc6422d6e27244a0c4496dfef11525397a4c87bd047bc9478a2d6f234dc4c41e264559a465fe48c464f691a36ff518bf2dc5363286bfc5b9ff232469917eed4dc0c808ed4064657821f392a512911269b45495a9e4957e404f13b55a0df1b5390d40476c44b721a216031b4dc8e3a43445ab51d15a4dc8c15f478a8a39197c13a53c451d4d90d13b1d1e31148a2626ab056c65da15a9b22d318882b59a8b22a2727d8988aa33472b45ec059aa30f71469d46d361194daa48ca02a714d3c6328a94d80ab59a7b9196348c48a471b12d2b62a44856a8e4713558ad17a26c7b5683cd35468dc042a4a333845a9a7b21c43a84b10a3a6bc55a17b45534a3cfc27e875497b2d41c649fa3627ead96c45fefb)
(br 95
(br 129
(k 8 14 0x3ee46a3094a22872dc9b28cab9f83dd161ad469f1ee51aac21b3345ade461db2b46c97a4627b114a50d9da2c8690d5a9da9b8387d0935a9f6ad2c658656ed0ea4bd0e55d3e2ab9076c1e764842b51624537295b8ad2dc83a2a7f10e83880ccd6e9b24e5e2645ba6c9285196f4d8ca242b50e26d6f158582b4de12580bdd3e27c9d5ba2c83901203335056e9b29e46e4e42d6ea391b34256b526e2de568b8c9112664ae172112b3e90b45c652e16e8b0b15aa83190d64d897266b745c8646ff)
(k 9 15 0xf724e4dc4cc9e0223a93c05ef231152d7318084f64f5b262f74fc5c93a2e0994e97b0147453d5662ff0733c49b448f717a2163a8bc066245e2a14f1b43c92bdc809117ba6c45ca78d853c6e022147f22e1e7bae646ab05bad67e7b9154a44bc044752b1a915476d2f104bade3aa3c641ee8e5b85aa1a2dd9a8b2be0e0eaed17a438eab54bd566608a87566ccd6e8b46c99a5c3b66228f2566949534992f63af7918f722a50de28b26c7691d48d16b92bd5641c484b98390e21c484f2ff4b91524294a2a8cc1d5f332628a87f1e2af83c6c94a4a98a3a49483c768a8d945335312631d78bdc4752e0f6af12eb912121b369a535298a885172b198c3d261ee8525c8da471522e4c5ee16f4f99bc43c5ee2f56e2d4990f15baf6629b1e27b9178aabc94a424351d4287ba59333dd2e244ad10291c762ab90f14569625c26d164eade6645e3626e17cee6f22a16a7590ade7ecd1239084bda4aa9e33116e9892f2129a9bc8e668dbfd470b085c568642e6645c80bdc8ba5c25e9f159192f42c8dc5c585195693346cf780c8d9a46d337f839c3cf711739c6d564bd3f12f42cff4bccd1b22248e16f74d827456a0287859fe9722b2702ccb5722159b0f252889294c616f71ee939277fc6d264050b09d1be2f272022468bc6d2d8889f2b5010ea4f903478aae4464a697b01919158591b49c8098e2ecd26645e3640451de31993bfd46fb))
(br 129
(k 8 12 0x88a42ed08ca22b52ad1e2324f62290d2c8cac5068b036c647891b23459250db191072113d91c056a9b0fa20f0f1362df3da0c8d162528aaac94c3ddab90fa76a327896a1e5192d62a5180c34156c6490a02b51294652156bc51648541283192422c69dc8e02b528aa092127b23459215a92f48e4af14db3443c9e339463c4b54d8b513a48946ed559414bc95c448a90f83ca517132462d62220c8b15a4d93d78d340f2b54d8a0ab49e933aaa569b45c8e421e48b09ea8aaac8c919e485cfd3642cb7a169b222335e2ad45ad632ff)
(k 9 17 0x1733f1724b8b945c041425690653c854a25c53e1a8b5cc3c14e4f50656c854a2449721e80a3a56a2d72044c757b114dbdc3fd6a919e2464889feb548c91a3a475fef19f883a2b1920e8aad45abc55e2d52315a1bc8b8ebc5ee274434c63da448a94aaf0b9112912522b4a58ebc61e1524895a7b1524443578a242831d2b6ba548ad78a95ee8b559154b490c8ca5a7e99a46ff11d558a91573996855ce6462ac91ce44dc75e2f751c4c2bcf75a897266444909855aaf8c8f722a485eeb512e0a6ad45ccde24744a63a970ad8e97210d9b4d19a2e4cd3a8cd43a53151633187822e2a25e433908b25e42ad242a68973dcea5ea0c10d9491d4c5453987166a0c66a628d9991524250d2c9c99a515298aa0d5e2a73927e832628eccd2f191154694d5a89f97ab54b8b90cd9494f58d614c501a6a345ea5297999257bc8c4e939475ee2f4af3dd6a27e8327ea5c4ca2a52a6c8c568da122cd232ad2764c4eaa6c746a46ccd16f14d8ad4743c55a911118a8ad78a944564676ae4489239fa5c5683b9cc2b6462b6864c4446bb3b41a2d4a2b51d23b171398ebb5730f2624c61e4c4a7c75e21372591bdc43e02294b2488ed23a76a94195531541abd562249089f9d4ab2f66283142475124762b371161f642131a697a9b5aa4a2f4b9284a6a242045a9669a949012057a9b99c8c408839082cac481102bd99822b39899f545475431923a22c9d2f58a262b523aa689d2d4b23351d4597b334dbc5470b)))))
(br 99
(br 125
(br 127
(k 9 16 0x4d41f53f190fabd2323f88da1e25e5a999c57e50ac443e321e29f406468990f202bd31a9c9ca629693142511469172671119b1b1ea4399b139a8730e643a5443c4c18cfa1126339a9e32ad25a8c8798f88da9c2373180c7cc615256cb44f95a53c645697a404a731c6e862026313954c6c1e55b11998a915a95109aaa9c5f93a5697b0191831aa4bd27298a46ad89a6c2f5364b58a2a44390943c96cfd3e6d0438535ecb6224d4f58b89f2f48718e329708d27c8756843cb5524d5114644c6232d25a8cc257a8927e96880dbe1323a18448daad2a4369114c5512133517b1944a9cce096cc6224fc6b8ca3ea921e4b62213e43d8e321ea96bc63ead2124d53f8c90512e66c2646a73d8a2a7f192233314d56c243fa325e8a1a32952f55a4ad6354cb60e8312b25b1f49ca623e89cc484a5a31896d4d2b4fe324fd334b62289a24425324253f233385318c898c7312264d4808cd53d4cc68913626ca731c8e361cc8ca0c526666309393709416932383aec425018fa3214f1b14f199f84d6031f1e3190638ca03171194a92d89846c654e4d6033f44919062c06664664e7923e23f6b23e638bcb44b5355364f094b9552ec21d364b552444f546dac44e669f89b2565b3b17a4688d5397e63054a565a2345698e12971324d8ad3184fcb5522baad2a51a8914e26b018fa224d63614f3f8c9ee6225496a731313f569764d54d9c9552ab358493982a9c152914e60a49c973344d99b5512abb84d24a68bd9ac0646a3)
(br 139
(k 8 12 0x8129a5693a6f12a5395aed0ad418549468f116ad988ab2ba96a8d124b4ad59939414fa2a48b14f2fa8cab08b36ab425b3555a2523131150c63fa1d5a23221d12a912280afcad518634d451cdea9272496027f1015086356856a334754850ce501222ad3fa1d66101a7c54ad29c9a9358aafc80a2a539314ac87c652a48c4c94328d23315f97c28d2a1fd5a971522b4feb355b3443c9f5388392eed5888cbb439a273556818d2e83ac41ef3f9a84ed766227d0713e438de8f96aa4a6a52988952a65a25c44bdd039aab5060de76a7c40a241da9aab4f21036396a5d462349d29c39a8651a54928f12a65a23681d45413c66a1bced98a2458d4681a1e97559353b4938fe43cbe22c3a92b2d399bc8c9495064a9a8a78e7471fe5a8125a4b5254c61e1165f8daac23e068d893d6c81a37472367f568a92374787a1d66f5)
(br 145
(k 9 13 0x27f052031529a82a364153ebb08d274ad5183fcfc56cd556092af67ea33ec4c25c58c553e184b129cad419012b4bf4fc93a026f23e4551a1858a93a7d4628c50d27a6a7d760ad2550137d3c28d571f1015e8a74055abf07d5898a41d2a254a75e896af4954d55a9f3989d09d2353ea717eb10839467da6aec2565a4e8bf46aaca692a2ac809ee6aad48c245f9ee23278d8c9d2c6afbdd2d8f8b3202bf202bd12a539154d602ad84895a02bf4fc9f8f31f5592d46cf70bb3e8da4695a2ed7b094fa6c4597629e8b8da0e122568815da03270a18a8bb2b61280a333f5182cca7938ada79bc4d55a7f03fa6d521e288a55015684a95c7f599012b54f3f202539664053556afcf61fc26cfe4d488a027b5fbdc44e32404b315a48a027b5f90108d26d2a54c4426d225091a54c54339762849541c64be1ec89d0cff3f0ad2842fa54e641c7d56cd)
(k 9 15 0x21e8aa26ad08ac4d5a9b09ccccf75495a1eead8f84566a1b632ad2327aaa51e831369c91f4fd5a3d8ad04fe3e8354bb5121367b913113b4bea3050ab4fe28e7e424ad938a951e1eb30a3828bd3b5364ec5da06518235123cab506870bda386d4d51525b079d9cc569035ea6c6296226cda4fd273d8a354d2f05848a6c650710681d1c93a7e8384fe3e7b41ea620683a3c15ea9f28e7ba2a45487ace2603dc0e9a98c7dea06f4ee133f1152ec7c5451925cb3849eb4782933115a9c6c28e99aa4975e89156899cb5254ecfcf711f11ba3cfd1259c4cae87139a7e2f55d4d53f44862c3ca2c7d2e09ba3ab49d5988d1454d66ead8ac249a838a54919293f24b0f21e516664cd2da397e6243c51cfd2e14f352b49faa62a4fd0f12a4fd1b54d1d66cd8888ca2a54e371f12d46e322a5251631987bd48781c52b3f43e322462a16422b1f4da441fd66a905f989662cca797e7e9588b35daab))))
(br 129
(k 9 17 0x3d5450bf5d88ca6d2b7f91945dea790bb5fa6e1764dcbc418e2ff95c247f9055d8cd424ed558ff2ec66a12ab050bd4cd3fd26335572b3b90f47c9b85bc151714155bb63ef5156505194163f09176232245522b56ebb95bfd064ec7b1625499b2b19a939058faed1e3d4ff424848ad7faec177254659a22ea32ec4d62eab8490d1465dc65fe895f90512f2f2645fbb42fe4253e32ff12f5f91f8291f8cc25374d04baec2563eab8492b47c15a2334558cbeab9b884aac5150955a8cb78fb34425761ecb795bfd061124883fcdd0113271146830ed468fe5f66aac27c56a461213251a0dfe1212fa4a388a341a659abb5f91f4cd4f0bd4f96f2521a2c71f92a645fa3eed0f2283194150d5d9051763cc35322a30d76bfc20ab72ee5e2edfe2ecaba78979464ccf746d244fc95015f84092238d243c9769549492c063f094dc8c2844dc148faae3645c2ad424d94f45d7f1b6685588fc8d1956a0c2ee0a8f15646a3282a6c9da5626602122ab5692f5dafe13150bf8687d8982c676bf8487d435093b45fca5ea1194197e9321e4b884cbced5fa7c334f28c9e2b70838489f66c8d762dd2f17e990bd4bd7f093b44c9da11a9f10646ade13234dc1c29f0543e1a265175693628e979bc87921157351572956c5c45d7e4961eed7a91913226d3b0509d1133fab69eab0bb25e9b4c93a2ac3fa1d5abf848439569510e49a84a396e4dd2553e462ee5e6f17e55c245b90e27437a55571713a5f89521ea955bb59ab3)
(k 9 16 0x11798a46bf11245cb7225e21be462dc2b50e5bbc5234dc4c5397e4d89b448c51224dadc6292d5056f171523f87f9fc4421d5a4fd2d48cd62618b1f2fc54a124754e5f851cd626910f65385ea928d4d57ecd11f888cd8485ba6b1f1fe269b91aac50a4648e9e41446a872353a3e2aa8ea9d012e28e88d26eaa80cc57e3c421cb741a24538a745c8c8388b29e3229ca92dc4b69707828a72dc2f516538473dd33311528912d7a9012b64217a53d948941c1de216e5ea2c4e51aa71215695278a66469b89898bc499a5c8284c9165197de313049c4c45ccc484c3237885b98b330e290c8d2f0720a4c5e24cc3da643d96e2dd47099183d887a658aad0913daa42445ea5d5ab7958ad2a444a46a324644a6626464a9123266f15b9138cab60e8305ec8e12267072b680a132382822e5b330ad1f5095b947234b8ad1467d20e8f9219596d898a391a65e29b26689a4610799c15192263d9195192183c8d063d54f4148f8205366692263ad8f651884c9ca8c3493c860f234b890c1d1f08937c4c8c8ae264b6544de54444cd519339192b4f6838668fb5151c8de2a712323e91a3671063919462c6550fb0919b1b53c9c436464751b48ea6101319213b50d2fc8d469b4c856e668912d8fa469914d5392e4884852e634c86343c9c4490f195684b92641c6424e91c251976a5a71588524faa323aa720a28e5a11b53c8c91a8e3a99099d353b48848ccd0e0c73329290c8d32ad62afd76ff)))
(br 95
(br 125
(br 89
(k 8 11 0x5e91ba4c1c9d84fc9e4609d3898a9f9789713b074d93b0bb93c2c879495d90f404da46d0f26b015e90156cbd0f09040c9d0e49c56ca52d8b88ba4ead9a91b40c82a169ac9c56d3f1703fc5e5a98c3cbe2368ba4e8111b49d3e49d769913e49d76b1a4893aec5dac487a844f839c5e1e9d92bd446e8e4b8bb40d1b4394710f2f26292c2e1e21f2f48c8ac2c91d260e27e8188f87c6440480a2ca39fa1f0b15a80a1e7f8b87f10145d0b4e9bc518a3859ec8090b4b9428721e5da0285a4e4ecd)
(k 9 17 0x6324c82a46730c61c52649c8da4f4924f0139bfc24e4e468a4a02ff62a4420b078d8989233b4e3075d9ee9b08b1da96aee0e4152e7b8f712697468f74d876a4e4eb9097445fe4251f212ff5d84254e8b10997a46bb28e7e1ff478d9230bb84a36931ea48972a3939097bcd44c4f746ce62b49f3dc7f9730f19a22aad4049a8fe53a02cd3d67e87943334f57b98c56ca78d87f9b43fd31a1a9e1e13f437b9cc3fcf5202cd8d92d202cd3d5ef234585cab466c045c897488b933602810379fec548898bdc9a902977a9729f51c5c405054f892a029f519074993b125405122ec5d9c5014b94d83cbc4e95a5347149441d1651a449d8f7a69cc83a6d3e55c8e122921ee9f13ebb2f8db2321e28e2e52646972465246d94c1dea2ed0115a405471720e4d8ad5da1c8aa4c7ba2aab668ab1ee93a7c5241fd17358bc548b83e91b490e246a2f354f92f48d1740a5c15b297a856c449327e8a13e49ced178ac1c25e9b4391513725177354f9b573031234f9262469f51842e1e83a2c49a5d03438f749d47112202934bcbc7b95a11af749d3e4d603233988c9358da1e2f91273212999094064e4b50987a5c8490108756c46664041129398a46a711a8cc1e364652d5353187a2c8084c603272f9494052ea37f90f41cab21e4fd0f5390f40e2e42c80c8dee15a4fd0d0b83a2c97a2e7f89f91899bfcc6266ad8592742d26970ad27c4090b01938ad0819fc0616a35c8ab22e9fa8c4b93a498f755cac1ed570f11b45c81d7e7a25ca3938ab28e170166851cfc838b94b90b7bcac51d078d907819117ba7c22e6628f238da0622d0328e7e0ff99a1281a7f1f27e81c8d2e19a10244c9613237bc0536bd))
(k 9 18 0x22e4fcc48b9173153e3fd7b2317a989093d480b34424b939c849089ec85366284d8e7093366a9f24a545358089d2144e90b094d88d5c84da6a85084d36028d66af646ab05ad3526518ab28e6e29a3a9329328d174083fe6f0d1e3211261112c4912e4a14990741c36969188345de31d13150e430f15d878ab9187fc851d78cad164752b3c48ea572311226e46ab0791d63a4953712590c3c66a424de3af1a68b90f195d151d83a4c8e925919e2a35ec2c859174f90d4956e4d84f9225192b4955709216cd26c245fe23e834de124ae4a16ecd80d35122428892b26c8b94adc424f545c5c3c53756a570b24e8fa4221b4d95bfd2e435110ad5c97a36ca488a7c4a5164a536b7839094949124a9b0ff459372e5561b53528a849fe7ac8506ad0b3a6cb990a4a19a9926a92af4769325ea6c17b259f9252af353caae132b05ba4f3d5c813a7326d7b251562ace64dd36122764ed6e559373d0812dd372566c064703))
(k 0 0 0x0)))))))
(br 118
(br 105
(br 91
(br 129
(k 9 14 0x47c2c82c7c8890b9288f82cac9890daa868cc64acb09786558ace6e23cb19591727b2f4ac3452b97b2c4488f2cc835687f16665cbda337106275964acda29c2c922cb68c7e620d141c2c8290541c7c47cac9ea5607b44a753e47c8fa529168b2e4ea525e23d0d5f89ea1b2f27b276592155411e5fa24c139ad4479964851223d5aa513e20cb3568735fc566e15a3b85920a6d47c2c3baac2953ecb8f836ad46393739c545f91ec112f3aacc97a3e9ba96570905255b3b42e5e14956cbc85c9d0f5f84f9232f16a4e8489a28f27d4b276593b24f0b27655a9c9d91549616bf07f2fd0f9d85361a84c9d2585a0c4890b4e96a27d4acb9b863a0c1fe5ecb0c73091a31d064948359cec7b8cb2ce5e879cc435051fc93979ee5f1964dcafa9b0d31d064ed47504a2a1b0b47c9e5615f41cac2faac29aa0c964e5f83dc9c733b92b2f87315236a3d0d41c2e3ef5106259961fd162cc8b1ec65a341fd672f122116cb5295e524a487cec9fa8a2b6932f8692b1ec53a2c24662cb21e2254a1dc7b117889fd22b34e81d497a44c6cb152bb0a9256569771197a2c15a54aee5e3dd0f9d8a925f614a68e7b4784ed2987a3e7b044c3d0e52d04878918fa355713)
(br 133
(k 9 13 0x4dd132fc8ab5c5f88990f52a75af210296431f1158bcdd060b0a84ad8bc55ae3d4bf0f52964ecb092c5e4e494b529642d74e87a9b429692454da750f56089152c141f47336a651e9f08ba247ac54a59b9156b87a94b1f0973a85f56c4c7aafcd74e9253d515087c451548512d75588cbd5051ea97223151221125188a945a87d8a91382919244959138c86b44c454a525131618aa3b377acfd1ea91ea48848aac35d09a4a42735085551d3d61eab5485262b3706147956f5116d728a2adea915692f152a487f8b87f32cdc878fe44487a25522a522ab15d2a6228f528f743d1722e263174adee2331790a1ea523292a1ef5050d26969c92b0e34927254c961e22e54aa6a590b5d3ab3059c76aa928997a93949d4a14245d4a870ad3f95e9322e2a3d495c9459858a0d4b0f24afd117579274f88babd9613b87a956645c9f0a23a916ad0faa91493a8faa16bc54e6494af24ad718298a4a8abd48ea4a988d747c2d8a327a692747e76a52628f897b5e2b6103ac76aa49e4a22c8e8a992c3c54a3a92c9d4a305251825364a98c9dea13c7a95a5290c98d862b374788ea441de1ef504c9230f5992144a2ad71226b9ea8d1156bab490a2a2248d8f854c8446ce5156b92b25692a6eb30a93a8ded787a9556d109b99677a294d3064a23e0a2cc59aad17166758e8bb0a925e3a285764555a7d1457ba4e918991723f2111e328ee449552d55a68c9c32d3e2b5a3155782b43aa849646cbc9793f95bdc548a94889f1dd426093968c9dea13f2724e20a913467290a24b315a549a22a46d27c8d58c55af0d)
(k 9 15 0x1564eacc45556d1424275662ada30543484a3e5f844a2ad1435ae4dc84c845397e56daf0d21a484d727e90c7deaa915b52915295ae58848c149cbd43d9564794ea58fb442be2a8f87ac548a982414f53dc7d1ec710d275ae848a12a490ab453a75ea274ab4a53752ace7610693a94599a22cd0d82b5c434c72ed8259c241529fa251529468a9293b051e224c12950654c97aa4d115b44c35ae20c7f59bd656276b30a523676d1055bd51568915598ab54cdc235a32915a4e9429386d305768a88d4752f2930554c36270f12b27d25869174ac4794e6592f2b28ccad670d8e863966ad23e2ce56752d6120d6d1087ceda2a72cc599a2cb1668b88f166cb84894a0e1f2b5282cd1e5598f2b24e4765e4e51d9d894a9b1995c342ae4256e1a5f841b1e3e1c52510d31e76832a6b395c3dea0ad23ebaa518447a5c275ea2832b4a54a28e5051d9fbd52e21a55cfc4894a7fa5acc21ea52b8ad86b4490a5a21f3b1eb1d86aa626f7)))
(br 85
(br 107
(k 9 14 0x4b5150955a91b59cfc1133f59bf490a1a8b967091524a8a1254b123e2a4349515a4ab44f6254a9528b110990a2ca085f2247b9096295242a95a91b15a46963150a98da2456e4656c8fa6e767b6383795310cce081214ce2828537d4e3648d3b3dd6c244853388b9cc858da9d670f2468a83dc8491a4410b3b48cf6b18784f9629116b592a64fd224feb2572768babc5d90a4e885589531d8d88b89d29636cb08f9ee1e4c51d9593b8db1c4ee1e505474ee268daedfa2cc4c52b4a90ab12564ad76ad117444e258888a3447d1b45e635311b44e974144842c6d66b584bbc5984dcec84a1a88a1e892cc495524961e84c8d8e07b9dc3c3da8f13277110b33be262c61b4b09f3d888a1eef449130f70f599844c4b348e128895986a14294899092189a1a0d6a588aa56af712224a7aa753e22495a6e8b244378a4ce4ee9d8781dd2aaf1522b5a24a84a9ec973bd3c95c3d762249091e8b07123d12a90f69f08bc6d12484f6952aa5292b4dc30a4349878989c4989853eb35a88ba044ad6a47a3e14a8ac5d5e9513a4a91558a7c5a94a1fa9d4facd970b)
(br 119
(k 8 14 0x4ae2a8dbf410a574893f03103489760f68da4a2d4bb8888d1ee430310f45d8229d76fd9da947e8a587abc445312944392b43def4121eb15a84a68ea0c3c3d8f24a5414d5453bab481a2a253594b61e870ad4685695e82a51621a29746a45821825392e9112e53a957713176246ad6392e3f4f723687b1d6632c95a3612e428f69d236ad2a646c74d95e32cf752c744d541899414744489b60cd5318d89731e5612256a3b1f26a98c6c52915294c13a8c150cac306570fa992b1771323e898478eec195a8489915294c1959d50fa38c70a714e732bc875aa2429c8f2c99629d76a50ae4394e07b39922ad63acc26c8fa388fa3dee29415e36855389b2458e43b06760b39ea2b1b236398539422355b354894ac10a58eb2e2f09)
(k 9 13 0x5f305ea4da7c60ab454d82910d127d96af0b332cfe4f8a732c65a7dea51c92c8c3ac24506be2b435a443aa4a9ba9bd63ec715a27ac132d2223ead638b332d3e32c24487599970909f1133947596af85c5c42d664d84db04a7a569bace1211e1c536b5087478854db048594fa390b3b868d3d5b43acdea12ab55789bc0cd12cc68c749197614986a1582215670914a24638913215a891a770d34454d418fc0d822731b283232828eced66f5091a4b41476d24fd233b91b1353847d371d0b326ca75684dd2b58acd2b091412b6d108560cad36277151224e90ac1538137539cc6c338f64747badced2b59bd58f0f044c3e2644c9f14189c3d6625489aa43dc0c9f256878a0a3ca0c3e26b34d854a3c23e5644e1eb329d4a1dc22522a7095849eab305344891c3d6653c91c7cf69b6384ac878484fcadea7721a4ad1f81a3c43c9f8488fc0c9f43dea0ad3d58e912963aa729e958859e81d63b374ac42c3e1248c47cac95c3deab3063cee1a4ac50a4b1f81892b1d210c79dc352b87a6c4353623d021fc569028f21e8724567136088196652c4c89a06f5040c5d4b3912a7a8c14d840a3d4b2b12a2168f5987f47d8e910468918bb04a54084db058e14a8f59c7596f7)))
(br 79
(br 133
(k 9 15 0xb3059c943b9cdea84852ad4c193a3c2cdea495052d64e9d08759c6c22af51422851ea55a8529ea7521d833726e1d468a943acad1e294f57d84651e875a842468bd4ea4c9cc4de1223d0d7aa1d66f71065288494a836091d01dce6b59bc25664244ea944888ea4e8124e9d52ac4495222854ac165c5c47851535429351b56b374383b92e9bd3c3051e4093b2704099c974de9e34450a049d939f47b88121a82a764e1020a7714e9d66e5f22a878c12049d081a4c364e17c9713a6d05393b066e877aafc20e3e7d91b4dc8ec5d66414508a524a52a764286915295a32712e5993952a2b1765abc5682862b37296913a91726e8143482a2e4cc6d0a2648da427545d3a4149914a8ac5c42a3646d4a20a8bce5214eacc4a90a93a364561a16c8b92b82c9d3ab16587b0f584a2b3729a8a962554794dd5b0d2121b64e28443aa62a8f1fa495059392590a757e24e90a749388bace1221298c5c88a3e2b3723298a424c62f1b0438a8b10611c6b3394bcf61847159c356ad7)
(br 139
(k 7 12 0xb38d997031825a860c85254e85f29f1549636fb0ef8da5624a4f54b03659054945a8a560c6c4142254f2548b1df72711b7e92b7bc74182ef2969bafd160b516a60c54e7370f759c345fb1e5629c2d5059ea562d66eb313d599354f582ef8d90d1431b14b0365c241671b13d8dc356a21ab114a8aabd96d7)
(br 145
(k 7 10 0xcb1962a536c712b1371f1173710acb8489b32deabf1768e91b31d0d8483dafcb32569d0bba4c34a7c6deb0f0ae46d4a14acb938a517f1d7e91d16ad786bbc26d8215b4d1d57e304428ea1ec9b7aafd020f535d667b22c7a9af2b4e88ea129b35d8ef7)
(br 169
(k 9 15 0x3dd0f2570918ef521e7ba9432e067bc9caf35c31cfb43dea475223bd1f43d4a2128dbbc77a067dcdc2fcb598c7c2cdea8ec3ce6254ad21ef51ea8a9f44a9ea911ee87915262a2c451d77a964e1670f5789cc6daf7121a2ed1f84886cadee2233122af57d92147c29597271367a91f52c96064244dd273dd1e4098ef5878ef40cf72068fa1f091373dd1f17e639670f39bd4af2123d61e7b85fa3ecb81c9c435eed731d347ea1e295ee12b2957626cb32956a46c569cd82ef1665dc3c60966f7848454c163c0ca39825f9760ae2395a9b63c3c6092b59bddea304a517e65c0c6097ef7182489154745dd354aef938b3071958f6f76b9d48d8b32ec59ad6127b8c71152d63eaf3d5f623e63a6c4d9965d96b091214557ef581859c2449d1e4fd4e137151ed7e22b215a91d4945ac847bcb566f587a640da60c6c6087b3058f1f7a85fcbc6398284c7c8f97e3d4a565c9e064ac304b395c24a7a3e2cc3067a53e72a78d8bb2cc2ed1e3b906c195bd61f05)
(k 8 12 0x425271ae35e2a1b48911e5da943ab06132b03a8b52cd330995bdd0f22a22b450929b632c7938b08a92b58f191458fa6e1d58f151a29b8a915a891ecc163c3deafb11fb08ef0f665c7e8a1eafb32e6e4ac455eafb32c2a63e87a6d8f030893051507b1366d54982f563865936c781821df68fbd410ea726cb37ac861f1b2120ead7868b307586b5c2ce1a9b7b84cc2426d8e31e130f0d786932f795895c2429d8e29d8221ca759bd46b85ab5e1a16a990b35a9827584bbe364844d97e8723663a647797e2947d2fd97270677797e47c508bb3abbd362949b1767d10abf6584de2a9918f0595c24304c79594e30460b1d365997e2fd96f581847a3618c8ca368752cc48ca0aa2a372705fa7537909038293f2763226460cde1e27e90ad453accc18dbd5f72f)))))
(br 73
(k 9 15 0x47962538f5183275fc0c8689b4ad6a29ccb35ca96385391f0319695c35822132b0c760c74d75fbdc4ad0d6b8af0a12c61a81a9d6a22b0d40d7e1ee40cae26f0343afc3ee06a7608539ae4d91e3d5123daa42fcd78aac411d7aa154ec163c3c6390d21f095a8af2b443e128691eb5056abe4e49dae7ba68465034e90363939212cb2ee36b12228d92b2ee12b59892725623d1b87ad46baed4aef11b3054e5f9ae15b60a9cbf162d7868d79587a94e3d5366baa44557eb1042bd54ec16383458263a9c2a58e9b35c5a8c760cac31e1212295b061acb7b8254bf3061e5dc84a917ed17d826d82f703d5f70f60a9c4d89126d4ec712b848c12b5eabf819111965dc3419d6a5da6c3f6628ac74245625a8b5568975dc2445484a2ab16390943576d708cbdd6a25cd75da95df2f0fb578256a5689625ab2dee26f031ee1de4e4bc274da40c9e0649cf768bd49b9a2af17687a1d7e4550d0d12a51e0ad256b19792b93c561abb08aac61a22ab122aa1275a2bf6bc2c638cb0fb92a0aa7608c719653b063a196c70959cddeb514e4ad96c1162454c18e8c18788a9cc60c355abf848a712e4188b21e56bed1b236d153b044e94e77b2d4a236a7216bf236ef0959c84552ab587bed5e4c468942569471531c77b2daf17)
(br 88
(k 9 16 0x9b19caf2fc77a5c435364bbdc879ee3dda2425de1ef4d4161ad712a568b34895e3ddaec710f6389b2cc4dafdee1479d9329b0ee4b8b363a444ba95de0b326e1b0f1a212ab363bdc1447d86bbdae2fc48b1c8690d8d8a763c3c274c77e88ca461aef18e31d4e5f936f70912885998f0f848c77b85998f0f82b5cdf231de29cb31597786581b2d22206bf5d8fb42468c4e1e13f86c4c9aa1a77c6dae07b8a922c717f0322686bdc46484c9d0632ca72268ca36b348bbc3467e599de435eed717e2fc528e632ace6e8d9194544bd1b42acc4d97ec11ae7b868b312d455324eafd8f0f9d8bf3dc206cb48bbc93a12436270f0428f70d878c77b8c70fb0d77b5e46870bf31c8f95a879ce123bc9712a82a9c7d996c7488970339ce6e24636a75293b46c8ab2d5e4ac5194e59c6c1470d77b2dae04ac34811159db1d4e5189721ea739c247794e21aa765853beccb63a4432c9e9f71b53a9414a4ea0d0f7dabc32d1b5389527566d73787797e7d9474cc57a733b65a0c7d94e5988697cc12bc7ba9477d1d969117e458a72ce367dc3c6396153e36212ef65b5d0f170977b8d15790d5f89d0b38d93ad11224aa0a47d059c8b39d8b397c35ae2fc2fe1a49da22fc9ca2acb8babc5d88ac34d145d5e4b8952648da7566d73786593943d66f70ee68852c5d96af097c357624a8a86552b451b12b0d59b5c68937408bb35e1a21ed74eafd0f0b)
(br 82
(k 9 15 0x1a2af04a55a9760966252975dbbc5a9032d5962a5031f67f59bdc11b5dc3cf7598f76888daedded70cb09b819a246d670f53881a6ca714eb52cdee08146c7b59c3c59bddae0f74d90344d2e43d4ec113653ad4b377c8c344fd6b846d77212469db448d833ca51b23e7646cf644cfb4dc90c6e5eb3878a9226c113f91acdee1773b2528f1824f5772f1366596a28e9ccbd66f78185094e4db047eb2c81a1e8d86bc6c967d8c13d860c3cd7a084db051b3b136659092cd226bcbdde8704388f6896acb0d126457478aecdc90ce50f43acdee2a6d126e43acd5e236bb10e45488a1c484df5340887b452125e570a943da26f4e8af43c3d90f218dacdaf0b04890268c2e721bd0923268c2e3a42dae35caf1de43cd745a9d6a15aef106345964acad77a5c2367dbbc415a26fa9868ce50f2b65e8ea9d823ec538832055e0fb87a9cd737d4c3ecfe21eaf29c2060ad73786bb2d3b3ec35e7b1b43cbc849ef1d044b448107f9b95d5e2bc7f13a8d9bdae43d3935d1b43c2d6717)
(k 9 15 0x1de879aeb521ebf22ac70c77b91346dde167136b8639672d45463c861f651661a281afc5fb1c31e767da36b3878bf10977ad4638d1898852a636b36b8d11a246d670f12e59bec4257f035d84d95e6bad421dee0d18dc4c68c3cf76bacc44dae15a3ec4d091318da12d777aec215ae948ad43df677afc40cf7598f73bd523dc59c0cef56b1cf72f0ef35d6a344d75d868bd4ef0a92ee1ed75987a8bb4dc0d7e1670921ed763863884a2c9b5f86959c3c46d6644d0f54b5c1671b87aed0e3dc5a8d15d8f71ee1bd2d5dc3d66d73bc7aa520856ba05ee77afc43cef1256bbdd665486ba546bbbd5ac73dc8c31e121f656b1c879deb3488c7116bf21eb36b8971df150e6b32d4cb578568fb539aec72fcb51f6af15e4ad4b2972f32d1b6baccde2444ecfb5f90959c3c5f91b2372f59b5d0f17047ad423a48da45747892a3d0f43acdee1524c5a2bb2364847e8b584cdc90a6b1b9788dcbd3b4de1eb36b865c5ca91f66b91565b448e9254ddae4953787acd5e22c35d0eb315ed110e5986bc455210ef52bc98b5da28f0a97a90e0f70f2ed5e23a88a4353213376ba0492a62688ad43d5e43859b44599a32516668cc5216ba757f0b)))))))
(br 107
(br 133
(br 89
(k 9 16 0x2e65e8b2429d1194766e524a4ae65f0924a84a2a455215a93b2f6322332f0bf408a12b4a568973150b54e8bf2d61b21a5abc579de5f9192c5218682bd0997c1572bb0ce485255783dabc6699d2626445a94de0a557b3452a12bd0fe5791524b5947516d10bd3346f57884af5168108ca236d4257a2645896ea1689ce6e2dc92af45b97afd24266a9437b453a27509047632d14e92b4de12732125d63a14b219d890d0c275a34914341c667210a43091275a27314939a4741292346a7399289c9c4a49ce56257254651d544aac244891947441c953ad19b99c486769b9099596d295095e94309924487a1c952b15992a2a8ecdda28b558274ef094bc2849d328ea222a0a728b52c74194a1a19491429d2be9f25272163394e850c96a284cad730f10e32c4fb463232cb9232bd4b89d0cb3466a4652b132d192cdcb950890a74a8a430d0754f90eb95a8f525652e629094b4864a9d2970d02bcd525498852d53f375f9370a4d4cce3b9732b196ef2b29f0a0a968522c9a4ac9ba97257eafd56f713252976274a55c89aa64a9a95a22772522a8ca4aef10f3449bd464b17087a964b210d13f9762ed3210ad13353f3550898aec4452a5544a9df4b0ff372b877a650ebd088d0437cc5de90a94486da8487f98885668871fd729f5a8cd2e4d110a5499a909a26729e9aa6e1fb3548440922d1a1a2e3f5ee9f1410d13892b39494ce494de1a2a8c948ece62e496430f14f4389d2142ba3a4d0814e92254d54e645bbd571b)
(br 93
(k 8 14 0x2d4ab0ab90aa44c5febd25e90951938ab2fc5e9e6670d16a5f82a5326f9186f52833af52f53132558b1246958682fcb54c8a120c9555c8c41a955212ab121e91a6450891284ea48d2aab68897226952268f21e831fe5584b9e50930d9c4d90620d2e4c51f535e93c46c43d2aab9088f46c91aada223c23c955ac6ca7890a952387aad7a10593a66972670723723869dc6885fcce1a48490c4c4990652e27197f8899bc86a5c43526bf9784cd0719266a9c944452152a2b4387a2c9190d2e65e2ac86972935f9414642acbd84c8d337f9250f24ba544aa941cd5723242849094abfc499510ae499555614a8b54ae61f2b14a84a3612e52c845ca3655c54908ab4bd056a2845a9633121a58927151fe8da94528ff29a933a97a9714a4c6128da2aab8c92526697090d0d56475728da94958475734355c561eef)
(br 101
(k 7 10 0x43486ad44396aef09749882a4d6225d6a5b90548c91a0a974fc9c48d3e26c50a7d621dc91bbc39a3d6a22e455de7355c6c5596a86852c64b92828caac888a525e822ae32b577bdc24e4bd4c829de1a22aa522481415198b882c7d274f82d4e6ab0ab8a9091571544cdc16aab398a3a776314b3341c65deaf)
(br 85
(k 9 15 0x1095e973371128a8894562ebf1725e8bf4491d4854aff0956682ab3398a244f9df231fe479dea55e8ff14aef4cc8ba3e11b1d4f91d779cd731b24a77879908336a65c9ce56474a0c85391525ed3512106a92660dea941a2c20da2cd0ee408831072522da21de424ed530f245d3622bd1162051154ae54a50d331cc4a9de689e450da26715a52933143435f92b5ca2e2a242cd05c9cc6795aa4474e6ef10e274ee10f432a4e612acd24288a94cebd17e5059ad191c3c5f97a77891af417a7991afcf60a99aafd121deb923223e4a88a42495debd52bdc4e63e43e4a90868c753917a5acd45ac8412b095ed35124e43bccc449394949995319409254e5a2908a988af42669cd4da22862e20c7790b354a11e5bb450f26e1ee869f07912a7320e86344ce3456e26f3347c5cef8aabc4a91f2429884d8ee811365112a6184d248fa42af21e7f8ffab9114243fca33147ccd7a22691d2c95c3c9aa469988ac3e575710d21f2b99a3d7297)
(k 8 13 0x52a2b0f48c5b92124626662ef5ab348a9ee1a30f3de463450d1236891671123a9a1b259989d0f768bfc2de670d41afc46c9894b332d82261a7fccc3da6273a58479fe4447b39d34a58790d14aff0ee4f93177c6e463dc7bc8c3a8da4451948ce292ccd7e43d3314b2326619ca591a5491a66ef4b82427b57d2c779ff330af3d833a9449523209ed3a465ff0f41af426e3f4ec9977a2e8c857c65051530f5b907112528af294f30f09f2be4e87c1444ca5579de2961e4250f49e0a975e91524a4b94a26695bbe2b0f20e21b073fa1e14183c9d2e45493c1d5f055c8bd13a42bdc13abd45d0d939371ddee7f13a1fe5f4dd5a509072aa50c557217315879072e5ee8b24e49e0e22b37434b94590711e5c95b158babc1d5054f89bab499a2ab12e61a0ea82d248325f3720ab95ea5d7e93)))))
(br 101
(k 9 14 0x91c85170af2d49797acc8b83f95f4b46d67050af8b8af45d66fd0b15a92791891c9e0b0d0b322ab18c82ad671b5a8b5455331632716a55c6e4625e9704baecb39796e163152ce2ea1097a24b32c62e2ec44a2b335bad416a894563e31e562cd178daae121662dd3a16ea0944a3a768ba448ba054b191264f8b38b9332ed6ea12568b9178daadfaef0a15896a598b12d439a365a92eb310d5aced0e166a14652644c8fcac4652f0d112c72cca584bc26562ce36ef55bdc868a1aad8e1432b5d8b722e7794d90ad5122c48d9ee24c8da8c7ad0c4690a4aac58eab03dc572eea7214c84c9571b1332145d2a1571b77ad66204192b44d171990aec8b919908b52addf1b242f75292145c5a956ef12a5593e486ae11b171563fbbe36a30a725a8308751a35624b4852ab3925a2567242ac48c91946b3556c7052a6d354a8b163aee46ff)
(br 93
(br 127
(k 8 12 0x41c2c4993d94a4b8972961f5323225d0784941466424653141e5a284952e497172a587a4c1deb51369596955162b586855cc4498992c65a1c4b955a5ca58e8589fa97256a587ccc528a5508518f74b5a8bd2a677a94de2a4486a6a587899cc4549dea555c6c25698c64506569ac15fa2329ac145e95277ad43d94aab8d88b256a523a8ccfe1e1a47b12e52d04116b72a54a9fc3c5296a9fc66421659087bb0cfc3bcbd5a83dad52b310b15ec1e5b131626397a48496a12bd3445eb1c52962639052c5a216a37d4c8dcf57b514d81ed429531c90a36d1085142818e8d131c9f98cf6ab12a6887163ac48d884a6e5e42562bd9a8d10b14b90946d36bd8c88e8f596afcb52f45a8b53d4de25a9fbd50eb1041c856aa50f5588858eaad5323)
(k 9 14 0x8a96252ccc5aacc9497245437acd8e2ce1a930fd95a86256fd59884ccd0e1faa8a132b49cbc7e852aa468bf6664ee863d5193f495a5c4adfa54a96a6ab0a54a4368f692c3656b709b588a8c364e344a94351b7a83d87ba8c342f463a64f60ef5331d574384c8c26b3f559232ad2a27e97c8e1a2d4ab25c55c8d7a48d2f5986897b1912b9da3608149acea70f2ca1dd5e4acd187aadfa4bc1fe1e16cb31a25e966fd979ec958529665597a4c589fa27ebd8c90d68a1c9f9faab14a2ada22c61ab782c4c8492e12f09252849094352e49c52a850d9dc645994b0f4990944d0d0a19483dcee1b0f5b90f12e3daa70913f296a71b1415292d2e897119a39ee1286c4d56ef21e2fdfa1c4b925e26292b32f4d112e4a8955e95149d32c72128c8bfa897a17e63c9d330d91894c3c2d49797c4c43cbd94c8c4657a2c52f54cfc94b44589199782fd635191c350e4143f92b5c92d47a849598e86c3c68896ac4b9638b986afc18f0f2fd13a48bf43e5623297172bf86cbd2620c4189b5a87aa85a32921e1630f419335ac356f07))
(br 89
(k 9 16 0x5c93e9717ec705fbf4f61527e99c7b558135565ca2d6e0a5244a19b93a28572b73f88b434274815097e4bd4c4bd417e96f370cd338a950cb7a086758aac4d955549554a4fd3886f4ab1c45d5f3f95213aa15b8a99ec175432f7eae5270f10f5a91928526172a121ab521a3f471a9afd3e25a8ca7c86a32bf2327ec3d56f709f17284a5e961fd8e1573f77884d45433bc5e8f6212bd868509ed727f0b6213433bcf63bd56a78790926c212b95a85aae65a26e7126d7e9f18e46494b35423349d5a8a34a4c75f9ec5f9de2333f13542afe12524283258eaa4ef87aadef231071265b9fc5bbbc41526afa58b92467b21a22d72872de7e0ef3dc8dee16c2e418652869733b45a1ca19de2e6761a28ca9e5e7b24230a5e4ed9a1499dc1c2a4de97cad729313a3f9151528345ade1e1fa5bcec7e97cef08b19e7e970d1282897e82c9128b5b88b19c1dd16b7499191164eb454f0f08cb34f63f4a9c661e1eddef755c4c588a9a2e97a04429c4428feb15e827d02fd5c889214b110a990fea568841cfe9522e45a941fe0a9f10a4643dd0b2345d4a26c7f588f74fb4445dfa7b90745d3ecd50854ae49908777891a1d1766a7c21e26d5f2f3d87f082888e230c3d0e44c38c150737888a1dde41c1c50a66bdd3ebd5a8a0bf5052d42ba2c86a6a8c9faf720a56cf74d81c5ee53d4e3206fad93d7bd4d177e8d12c532117408add4d5968bf44f4de8b9eea98ec3c15ce6428b51d51d5c84e6a69d162a1a142ba3aa963bbd571b)
(br 85
(k 9 15 0x3bc4761e18e66cd51d7fd0c5c99a7fa8c2e5fa31dee2e49928c63ccdff3109aa0a505fa1cddf5914177c25315e8ff28c7f8ff7ace4778713bcc63bd468511d7f8a098ca3adaa58e890ff669173bc7ea221ff418eaa572115212a68b9de7fd0c445528c9417e9ff335ea9463c545c92a5e8bd2c5a20e7532c58e484bf09d5fb445283d9626384af412a66d0e12c74d866a550d17ed1095a1b1d1a2fd5212acd2f454ae458a3a3453643466b451a4750d54c3c668b15e9352a5729712a204a5a7c99a5aa95f84f8cd25cc7352a572a32622369226a82d2484a563e26ca910946e6a46d09a191d46d526126612acd84a368dad9352148d53b1dfe13f5ca8c5c9ff1b1730f0a39fa368e91b548429328ec6dfec7778971224750a26ca766b1c8ea22ef19a1629b1ff195e89b24b190ff4289b669458e670cd4f8951354d89b4ab358e2549b5e9df2d0cd8ca6a1198ea4a9aa14cd63892a157abf07120e3231cb98e8529eb211eb1d28252c961e31c9f172ef1de58cec9ea4b1d88aa5ef2314b3d9122b62a3fc90a0b3f28caf090a25170f5287fa2e8b0ee95a542d5fe7baa4578a57fb459a28c7baa41172b2b5df150a8cfd0f8694b10d3a98491c55de7b22e22a8b22aa3778a0a051154a9457d1a7e8775447fa669fcd61a26a7711a38cad5221f4921f4116a43cfc2e8b62d4e34b77a5d7229523096a5477a74f62b32d0f73516a4293554d0512282ef464a916d4af72122965490b0f10f23e82f752847c24ff9883ccec23cb7848822154b53232225fa5b8f754d049a857a99ee7e8b1a24b53521277d051211e4e9ec888b7a58c254a267eaf1572128faf9193bcfd3d93310b192a47ba12ef58a5d7b13)
(k 7 11 0x7fb1ca1173051fe22f074f88bc1c2dbfd9ab5019a54a9dfe77a358e285720a72e5fea91075ca7c4399aef5ac8c07b7fad59a1dd17142ef1dea512e82a4d722d468c1482a1b4b0295ff214595268a0d6f13))))))
(br 101
(br 119
(br 85
(k 8 15 0x63c7d2318f1b42c88a3646616f7147a5860c7c92c2d1ba087516a512fe470323624685a445ba172b0ee122b739d1e0642c85a0747103a08838ccadeea514657e361fc12f45919118a89f1d49595e627907598b0457d0f1b8192d4e44aa4481cadeeb914b8b9178d891a6283236750c12c636916383066e306831f18f1b26227d8252c844384ea0c752458f2381bfc818b142c8da17554884562ea307f9bc0c974f84566e42d6f0307344841d05824654152bdc0ea4abdea6498564e6a0c2e069703dced2a3ab1e57090974a87b22b4314a1e62aa3488890fb42e8b25254b51095ab0490a1242696a521684c5506af097217150849cd634568685a955e1fe95a469d6385c8e64555f3725b1710a8ab1e360ea4293a891729713739a36b31413990a4ba95ef1d)
(br 90
(k 8 12 0x45c2dd5e66c2c5b962ff2167fa1a434ff40d6e334ff0878aa946693181ade8e7509345df62de0616eaf2328aa42a526ecd8590b49e1222a5babd098685296f4b1125555d4252152c9c2fe43037fa0c14a66ade0612ea526ecd2e61625d0b2c44792e4f62ea50e646d9a45e4e26f178a8732e52e9319a3989bc0d4a23e2a153368b2734bade1216f0311e19d27277fcac49e1212e9312e990eea5858b124e99295fe42c47c250d1321072152bfd6ebb)
(br 95
(k 7 11 0x13a4ba2a25d158e976b90f73a884a16975da8422e2a50836912f740c474ea974eadc57863c8d463fc4badd0622acd23a93a06ff3a92f0af4bc2cff5da6449d037f8932757240cf74d863c563a1943298f1522a8d1fe85087919829d41915093a4c997fa1576b117248cabc5d464341f62a3aae4ff5d884a750d132608995dbfc3a8519f48d8aae64e10a4ec24cd04cc8d0a3abfc3a89b90e758aae6069f)
(k 9 15 0x24e8a88719e06a508a99b3745c3fc9c33c0d3eb907fa1d462e4ff21d8eb116e2cd2a4e8ff18f311279da449dc2431d22851228e94d8488598a756214b8ba8c426968590b45e66af14b485477faec45cff579772712b5ba2e10aae99b4753616f75289d048a3a73335eea5146237154d83fd8f234552228c2166293bdd4ab109dbf48dbfd0b52a2aaf46c6412b3aade124ae2e16e85b34266755ba7420c489a3335b823d23332bcbb85a9632252859faa52cc4692a2072b4754ab991a5c27c5ca3b177e8bb12e59976930b995a7c8aade12305fe21c344ce4f916a511d42e2a45d0b24eff5293eaf13e1274f1272b2164b8db618a89f11724e569752ae4454d18e88acae124947ea12a511d99868cce17155790981adc252d148a56216d14192720c5cc0d3ec1103a3a3a11b4996e85a447bc74ca335090fd42e367bc7512b39b9332447f93385a0c9f22a08141abd4ab10859217fa968e27ca59392f42d2ebb1764ba2a2bcbb3dc4dcdb3352adc27e364244de3af746e16b38c86694ab314a49e3ab10ce4391d4b91b49d034fae646a108accc8ace5725791940d15183271ee23c976090b3fd5e9107ba667340d8219c42ccef75987fb048aae5474752885a2eaf3fc8ba221964a53c939962a3fc8b24ef72768babc9d9557fb1e329158812e9d818678d8a3a9a8bb064ea5051a9582ff23645d110ea40d1b4389728e2f15a7ae4859fe8b851c5e4eaf4f9270b993a7c9088ca5e670b11993bfd76fb))))
(br 127
(br 96
(k 8 11 0x8ec5c3dd6a48c3453b442144ecac8e9d57ec7093b4542bb0bb5f96a8288291a8111a8b8b8b52725dc160613abf20a48a358eb108ebf448a3a8d8b8a10eab51024acbba089b236730581815f278ea8449d5efb415a2a512b7b8f71fa469354b48d8ec5d0223a57c6da21dc4689d2148d9c99c3f682173353451a2729aa0616752be918183bcad1d244959228ea14a08892463a752623a87548e3a26c81b450d475228d63aac43a2e4dc8ba4e5dc8c868b99ac0d4245d217d893bd481a4e8b92340d0e851fa3d53511f51c764e4d606755f8c746d0327281a3448d8e246a5cd5462aa7a9fb35819d42449b81a15564e4207398b89ac0e3e4b5394d6477509b8482ed7f277a92724f034e54a6d09ac6d2721b3946abe0a9f)
(br 82
(k 8 14 0xf749c8d893c15769f1052d6722d446672af0918cadea6465294c52b0416eeaf40ce51a465312369396f2b0519269199c8382ce5620b1286962bd03198e92720b1b26e3ee4e287053ee72af4fc5c8da564196e2335b4748c94b58d27ada0d5e464871360c6a122e32a72268cadd761f6af1277daed3f2116e19c9f8d89590609195a0d6f197b927242ab3ed051f68e93e49d2258c85bdc3193ea9c9d071957b4421d62177235084ae82b7558592844ae830910629cb72c8f536cc4458ee418a72dd77215a92745c670d13d91a58a1ca712b26d629f24e44d0e1033d53aec1b54223e592729e9b56268ade0b03)
(k 9 13 0x3450d16b212162de56bb095558a599b2b5abdc908266a7058f8951562accd41a7632c713a4a85bcac2bd3f4b508955a8b72bc9f232c741857b1df62d4a118e995fc9c24ea15b882c7d56274a120cab2656b030fb1a3054f89919a4ea7d7e2fc6890581a856e22e90a56486069d5591708b41a57212124ae43035a8b746c2568b3457e5abdc22c9f90855c75a208d9ac762eaf23a485095f8558ab41a7632485f6c7ada243d56e10ed145c57d2243b1c49cf768a2e2748510e9563a0d6224e8d91946d8eb1162bb7d8bb1464fae428d3e688429277aa7d8e4ad5581a74256d17b8d15d8553d47ea158e81ac57e1464a9a31b3dc3d4852556250c45d1ba1a247a8f55197d3ac726e274852545c9d483a0c0d563dd3904cbde562dc995dc841264cbde56256f7418874ad76950aaa6cab2646d3a8872fc36add065dc0d6b3111d51893a06835a8a31ec49cf640e16870a14a81e4c72768a9c51b1d760cf032ec45e3693a06a711a1450629ca30e283244bb3785da6441977053db1c272c740d0645c46b1d03488d10db0314620d2ac75da1d6245c8ba8c339550cf394394f0310311b2b2633911240c753a4e56210368a344692ab14888c9ec48c744e4e2555064aa359ac7558449229d14e4ab342158e5184299c8b508c72167ec0c484bea34eafc428f620cda28532464953d436cd44aa6afd8b8855592709d348fac711949cfd4e8fd4297c3e92d849b60ab126a4d5fa335178d8cd254436a23366a75273056390d25428d7f3522ef54164e234951355461a753d50581ae42c4b982868c14f220a8108582ac44283aa6c719aa164b44393a657e0d13a93282c9c49d354ca0aa750aed3f23)))
(br 123
(k 9 15 0x930b386a06ab10355a16fb04bcbd662dd2f63c6449c5bb442ad9ac7889452e455bd45bc9e1a4dd2724f11486062bcbf40c2be32b3858f50a9bd5f616252bd6328f2fc96a32af8b8598599fe062358eab22f2d14a23d0322ec75890b5988ba068f1fd56fb1a2294b112e52abe2e3d4cd6385092f2f10655a3caf59c65222d4b316681823e330b8ba9415352c65a26384bc6566b7206638505198989785acc2366ea0c0d1e216b325244e63033f90d19ac75faaceb47059a943454ab726241ac6322e485acc4d522b12161670b68a0642cfd163192628d8ba95f6048b358f1908f53d670b2330d1255c8b3668c12955f1714f47d720cf2111b1b2830b7ac0d57391175b8c12ccb7508a7a5ca529a106a58b8f563ac4275ea0d147d4d2952ade32435190a58c92f1712e4dd1947c2c8b86f26f0b45e9e25c7597a4c8684dcbd16b75a88489589d048ba272d1225299b1910b9b85bc4c5bc242947359c2e8203aacd6f099684ba54c72ce334f2822a6a0c24cd8cc7d5642c509622c4ab6096b091033456e55b3486a2e85ae57f2b07acb42053a25d42588b12bc55a054b198b8b92841dd5624cab2357ec1868b72c422ec149afc4489b3f486a3582ab63842d263d4755ba5c8b92f1fd26858911d4a55ba846691342e9e2448529489b345c94a4659b4f47aad671d)
(k 9 15 0xab15691a4455a0a9f0ab48846ae4cd1824bbd42cd1566a12a10f2939277e83ba949aae51b2309d4193d60a120c19ec9c3c92e46d3d722c40ea8f18e6ac17ac153f1713e2e51a2127aac426e1220c8d4549714f46b057208393936c17aa7e0a027eab37489370913e4689ba7e2ef50b39b88d27d172824d51b1f91b3556c724a8a848acd15898b34557219c7952844a56a545612335171a2a0c7d560b27927447c249cc5c21349434ea5dcbcb193a84c7d6a2e49c93f1722a4ac52aee2616b4d7a8bb4ae132f22a8993d26d2b84c7c5096a4e8d14b89f09b9e49720d3e5926e6d3454b2782adc2e47aa3484a74236468ab35561a2995b8b79389b42c669098a8554eb2f98adc8497222b3766aae5616287212455236688726d632f5d8c70a111e6393b053e88726d0b09117217234e9054bc43cdd82f508aa34fd91882a5e160c736c8d1520a971153ab065e425314543ab063e0db358bae42232f47d179888fa6c408815c90950cd50b142fd918792348ba6ea18ab342469d8290a22e55616556469d7a884a248131c44a469d6686d48c975c818d0a5553af520a469254d4eab960c9d3ebf13e3449f21642da21470b4fc9d5e20693aec23f035c8c124281a7448e06b993a7d7e49cbf19a9390b2ac5192741ac482a2a8d57ce412e8da074f5c95e0e246c0dea28caf14ab1046a8d8257c6c414a1234a65f89692f517aae64e9f8b8cd22eaf15e455220fe8fa9e5fae6463d4468de3d4c6918bac49c9174552245446c5dea08d8bce41fd194e932223312aa96c8d1546d1c3d91f4551a9166aac8c91f49d5e3f51711726a939057ec8ca74f26a8b917183054564ebf5c91b45481c9c8a919989039a860cc5439391546d2715198c0e8f177aa7d8efb))))
(br 99
(br 125
(br 85
(k 9 13 0x1ec81c451946c8189957e36ef28e9193340e820f65519c9d3052d1153aa4b1ba9c7c112958788a9550619cc11eca3488445129da2abc4e877c6d5a4a88543cf61a260954aaa6a91468c12ca9a954b2a6b31516420832b4a93d9548dcc4588ad9a90a0f6b14aa463228c4ac6c8d94512a91919ec6893648a5c4cd36c182bfc43cf62870f40d1245d2e8a91f3fc50e065f2868ca249713620632b34e844c84448734c515469365121e465fe21e9b1663d8a319a991546a455a22e90b444a93a971369690a1ed2a46c544a90f3dacd524650343c8d91b2fcc40e69596a5c879358dacc50d2a4585f0bf178d95f155891b13a429a23fd0c3891b47c96c3d0247cff14192a42a4c3d0a1e55a9b60bd44e82f954854c89b4a8a926447d369125c8ca3623291878912bacea612e40a740d4eaa92323c94f3fe464b93f43d6695a08a710653c8c88911a3a2e147170ce26e37478a86522b5510651a56465f25d1a287110ea4192295c54254ce48d0628eb325523191478888324632f708329e32ff13b4fe42141a3a6e4a0d18ad1ca7a19257e838a744194e8d1a253622a0a544d89d5992a918cc3cf6cd)
(br 79
(k 9 12 0x29cbb12d5e879569831f23e2f60f230793063f4718220ac16892a1b453c8c4aa5c795dc9c2f8c117d0623e83a9abc46896ac48d90791cc52a48d310f6839032a6474512d25b314da562226247e469b21e3062ebf9287d1827509b4a9273acb420c63af90e20e2e91a362a1369597c3d9827512b83a3f5313a3a8b0bf4fb231038fa4645c9ac8d474f0a320e8e91c9e0ab91074d921466e23a881c7d0f4542255b19a687b305078291f45492a5b0f46c3cc0c2e4da4baec4b4c18aa321527521e1e24e819ecc182a0e8e11b530f3430a99686d3051e1532d8384395e8917cc1a1a0c98a6a4144bc644b9532d0be608e6c62433f23246cc444cd6e2a38bbd48b8a38d91b14d2b9770f14951c5e5a1829b1cc83097224c18ba8c518a78dc8e422b45f93656a2e4c5355ea14518834387110741ac57a9513fa188327ea38b8a931bd63228d1f48c1ed074195551c9c6089faee4651c6e0aff)
(k 9 15 0x56c544b52187d943689b44888ab4b2c3cf6bd21e8a8652e4ad519191b41953a579ee7a9ec3455f1541966b11763d85da54455350ab5553546a7588ad28e8f8bf3bd1f3daf5365341947f3bcbf2bceca3c148a8a353d27829bc328bba797e4555a872368389b27e8fa0cad438ef29d1f24e445df473daf572091223473daa434aec3bd1f4197620e832ecde077a0e33473daf59b2315e668cda9857a0c2bd07535e8af4688f14e56a8c51906af24620a8ac1d061fc9d5989122aad5189120c8aab50e0a33291583a4422e2aad31ae423d07419355192b43cad5985f1469721e56acd0e0be5d3dc2354e58d1e2156691092a328f419670f2629aa32ad31bd563170d156843da2ad3d8ad3451a15a48d535d9a48d21e7b90868a34549ee0a20e8308941916485314d98c12f35102958c93520e98c66ca5723687907304665564611b4dd8551829510955d95b318c8518c14dab44baee42695e85dc6c41946438838bcb443ce6919762b54641c2f92e8395c7b2622567e91a1d071908d28d22147235d92325b072467b41c1562ff)))
(br 129
(br 85
(k 8 15 0x1552368fd043f63e5bd1b77c8c43d0a8284852b4e95a7b08fd055a4a61e41656c11de8fa57232a815b418fd348f83b9ee562b44e9ecb177c8e8a50d1f3bc8d0a73be470d08395a3f05489552569a9de7ec8c8dd0662ff17a4a846c8c8fd0446860a2a8da196f3708d9b92b47e82ef568b30e22b55546afc4dc8da3f4156bbd0e07f2de6e2de3e8326eb320a4a95a46a9c5891aef4883be5629a758fd0505155a7a568fc8d370913a12f3745d5a13a7704fb057e71a18b310ac11551e66e47e82ad9a89d122ad5b87b274952fc87acd522428dbfc3060a306831f242929418f8d195c3d362aa2c66b3117e87c551af512b8791f13f372fe623f52b1fe9bb449a9a2a729e1463e9b2569b90f9291a2345fab946bf9188da6c5f9369924432a5417e3e43d36539095fa362a0a7879ec43d2a4ad0f54d0566cd)
(k 9 14 0xff4ac5c8a77f92b41e12bb0d23da6c4194e7789090e4f89f849fead2e5368d09dbbc1ed073ca9e8619a89286f50b99dc1d0616e54bd45bb34ff2e6564ec2573b49b342772b5bbd5662c4911fe7aa5c7f9257a954a1943539de2e494b34f5839e5764ad074543d96e4ecce2467b4eb348393e244ad3056ef507b48e56ff1fe2568fbd56e9725248e4a4a483c459a16f29257217f9212429f7a9e43348abd56e44491d54f5183155ca35370f0911829f43d26454538a72e4d641b066e2443da0c9f8f8b12dc21e835cc543d51e41841a3441a7572c11ea7f89f5caee5621e9324a91a7c1832f498c14f8c143d6e48c10f49a3572c17fcac439fe21323454c14f846b056f1f4d88ba5e932dc8d96e2de570925e8b92f45d264ad6ef559c1422e8aa4a9f43d2624dea0b387a4c51a7d9a4bd0f50c4faaaa37f8ad2cc59a0e3045cc1cb387a4e760fa669fe28b074544153ac15ca4e5625e9dc3c95a1eff20e4bc60ae656274b91fec187a4c839fe1b4a8aa498a0e84af4454dab99786d09299d9aa90855393192af4468e2b9919154148560a7d361f443a4633482c265e247317fa6422ab922b094992f48d0e1072325dfeb12aa494f224a7d588f5548829f445523338f2755ca7d76bf))
(k 9 17 0x757a99ab78789921e4611d4cc8d7eb309b3357e3d4a0b361e0af43c934da24538929270f4db0426cf511948a82cd87ace361195390f292a71524ec95371d13617e651faad0f247dfa9539c2447d36538a92648d14e2690f4464a234e27b5f90f2fd66cd91aac152958393612256c8d4e47c468a72e4952a5224fc1e0a19a9505f989831f0a92f899a56621c5829b139214cda1a9ca19a247d2a1ec3da347728a488a095509244cd4ac7d0620d490753d84ed0c4e9433ad263a770ad8d8e21ec84d0d061ed1da492a612864753955d1b50eb655d43a48d14aa35361eca350c8fb343366a9890f4268627cb11099aa427b3091d23b5721f4346d6c28673469361c48ea349ba5945475521527b2359b495f8791cc853346690b430853d887d0ce68e9dc87a728e842d0d220e29566a354f2355891a5c0d197c344bd7b1912e55d3e46a712e24667105589563f5322ac82a65527b132549364655ab741cac4bab69889320a991625ca5c589733195820a7d4faa482ae42430dab8a71c463978a93f5273d946990a2a93053e87ea2c6742ac646bf09b27d721632746458c8d0624c58a5b3307513e95a68b9264b138c8d2e414b913eb121a49e929907b4c9622c61b330834c9054f8b949cad7f075dbfc4895a49cff15a4dc74cd9182e56323598ff16f2b13b4993b0b13ea132b5b87b16e49a5dff191091e60e59834532cd4256f0f1fe086d5666ff4c88a8fab9083a1e84cecfab149afd7615a39c24ff01ed670f22a2a5669b8e84dc561222a9b22495579312828ea24c17fc6c7e8ad43456dee4e842d7d4f2a6369b8e848545569067b15aa315b1b1198da44ada9e9fa8651a371d7fc8d56ef)))
(br 119
(br 93
(br 85
(k 8 13 0x50adc3b96f0b46d0f12b5bbfc81a2698847c4e2a11f1360854a84d122aad5b85694442b054e1095692b2b15a4b52b134ba4414cea0eb134792a2267b1133ab04ee244b5538792d495a5a954bae412e8147889a5d2aaf0429debe2132ba39199d90944d032129dc3d1b24a1dca794916a629b0f3d90324b132124b96f2b16353c6e823f50944c53c6d0f8e8a1254a091340e8e7703caaf418992a971433c942b723650606146263ee86a7908b92b4af25617a2ccad5a4ad314aa5c2465690942b713f84842a864a5dd47146596273f9088ea36b9989de16a5)
(br 91
(k 7 11 0x12b44c89bfc1d6124760e8992111d95a0e899d5fea1097489424a64a227298a8a92128aab48992d7fa12a13a84189fa0c4fd072b848a5a7e8390bfd4b1923a92913424c13a9138a8cd0d1a9a3a992b4486268ea84a59491d23a928c19487d90c4e1b0f1214561625b310ea39c24308e2cd478978e709868958a196c6429c9b52d1622d2e4c485a6619e574d14b3f41c85feb5)
(k 9 15 0x83a64a525a97132bf16a43cbf21ea593857a4e8f08323e5aa124e435062e6beb521a5c95e478b9435291425aa3caf0f2228ea52868ad1d4b55cafe0e2128cc9c7741c23e4e3ba0eb508da964efb12725ab983afc3ed0966891334a594a1a12d9499488a94b55ca5e5e932124245fc1e8a2fc4bc650f21e4bc26a641c2d4eb0943d722e466a1a1d572bf05cb064f0f8185295f4549c4bca3cb6224ad278aae5f649c93871879e48a94e9395f2665ea113153a4e17aa714b2797ad6369f15e98966608bf1727918257a12a1212b5a688118284a2298ae45cced4a2fc8f0af5fc353243c8691eb511347bed7a2cc8da9441c64bf0998abecce0dea50da284f62128121eb952d348496a7d90987af4ee132529314fd2c5088ec35071910d2e62abf838ad2e4b12d495a8a4ad72a513e529d49aa5647a1a9921e4aca2cbe2244d09212818ca1abd4bc2c534f66083a9094aa4c9f83850a428ecac4c97b134b90720ebd24e42d3b83ac4a50f624c9f8383394f5349d4aa11262955512a52d364e1d4bd858a524d2914a7525abd89a5e322c442d1b40d3e17a4f963192f94f3113d938a129e3219c20e4ea127aa790a9499927419274b5194994b4fc1c256a0c9e1221697946a527c498a152d064220d0b44c938c91941d3344e5a975a80d23ac855a508695aa5c4ad33568969d54249d6b071074296a10b278192741d0b24f033aa7c49d199dac43a91d435032132b42d2e242b5988969d4b583a657e29c529271313e216974c91349ca752c8429cda4842bc83ae89320eaa24e9b275284993f2d14631927274bc65f6ff)))
(br 95
(k 9 14 0x5ca8c1cd155cc3c1ee3a5cbdc27dee2ac9d156f78e90f09d205ee9f66acc908ff13acd2bc28d9a28d7257c542b566418ff1073151c2696246b92bc2655eb32124363a5e9211331d5b956a39f895c1cb72bc4ad7a2f4755ba5c274b93a95a1e47f90f554b88bc7430a2aad57a4c8e8af3353a424cd4750223a755c891a631d7fa8e665141d53a868919e5569b1195684ba4cab8eabc28b254091926259c953acd14591a3ab97b892abccd0af22acd2ab0949cdc4985319c30666b74da742161257aac48e228e85bcccab292938aae61f0b085bdd36558b93fd463fc7ba6c7baac3fe4e45dee93958ff1115cbdc8c8a3c5573274f90b26693a4c888b18aae42ac9324e99a8e42ff56894956af13acd1112d65a94839aac96a6694a4e2ab987bec3065248d0b4e95642cb12ac42eaab79585a9832f1ef232ad3e49c2d49bc565e93a7c9788b224c12ce760878acde1630556ad28a10749cece65153655cae1220f2322b0b1261129d13a9313a9b5bcac859264a56f0f1219789b22cf7919414850912b42cce3cc55024853a9f6684c50749c9c16f2b9892b83c443055a87ca433887075a2a7d160ea9f519572309b25e85a2d6e131459d44be16874f95f42caacbd294990f55cc12dc5196e750b746ab557155c894c34859564f81e56eb595895a749ba56b5988ad2969ba7d832112126cce2b49f51c8dff03)
(br 89
(k 9 14 0x44d092bc89898a6cb99191985a5c89919495230fe56c4dee1cc569fe36294b925292a37410b98dc8e06ab085c6e6213f43c0c8327e2242d032229f84ad481a361ef471464bab6260cf033dd4a27d722b49f57bec9488dd050b888832d55e2ac4b52a975c8b10af92846cc2939489796d06264b6130f109879f610f43c4c87c248b91b49616af5e83aa845c9251372989c3d6e1252d6168dabc284ea4356ab924212145e969bad50f8581cd1e4395342ad637094f846d03aaa1e568971fcad4d84a5314d5ee4bd4c8dbed231328296a1e5053743e1648606506370907bd844f8814d5234f3aae556c116e3de463de162469f2dc4996f3b13a92a6e32a330b8783de3a48a1eb70fd408f74fc8c4de1f0b4b9031231b23685c3c859222bcf746e3a19c9b46c33a370b0f7949ee1ea509b7b84566eaf22ef7858678188745e369f5087b9234860685d1c8da430f2468da16bd2068d93b42d1b87a4c42521819092e6161414390a611414d50aa18da7d6a2067bd1c1ee8dd664a42e2a3dd1b8ca449290b90c3c7b90b41885d061ebd22e81875246364ec47cdd1b87a4df6cd)
(k 9 13 0x2d441883a5abc8c96af71417b84765e7fcb541998bd4a696970973353a455724ee1a19b0729692b04575eea521b1594c3c26d2e3fd0626c832d68e26cd113b198ea8c4b67e7b8974561e2451d5188d20c91122a31823454a5ca2c3d8ee13a7b4892141abc2c97a6897256a5e96ab09722aaf1822bc9728d4a0b2a50ad4b9d612495ef4155898c2511055c84435074b4db0490b356a4c4f714a98c249b9fe28caf55b444db3632212bd212c13342f6a6306669d23a8aae434522529721724ed4b1114a44c248a9211363bc754ad139890a941cd4b1d1830941aac5ca1266a4e1f0b0c134485bfc8aae4594ae469252232b85a9424a895e95a26c98b44b9304ea4a53127e28c73a3a0cad0e6458754bcad4b4155820c9b2972b98c2426e5e95c44899fe27c55a0d2b8489f0a3c261a830ff90d0536c11378aa42cd5a9291161ce5210652536c190a949290d9088b11643536c194c4c8a9210f3294db361f03))))
(br 95
(br 125
(br 92
(k 8 14 0x55cac25cc149c3c7b84d51b155689387a2c2b4bb4392f45d0711583925455828149851c8c4697c46b05570321e3dd1527e7b3a87bc8c88c551aa920a5591f1eb2349cc61f475518879052d4755dc1c82a5d273de5625c3d5ee18349939cc928a93f65a087a18a71598a2c49e2a9291598893d24812a65aa38b88bd2c0db174597651cfc2d46d5d87551c9e6a18291c1483a5620e4dd16461d50798c441ee75276466091736c9491a0e135b1cc62f1581a7c4fd175187ba6c939ee930ce7ba2c24e0a979591124e81a463d90336c9425e0693c153e4c430ca4a2c455a4a43dc961ebd)
(k 9 16 0x25d47206a717a8193f1f08ad25664cd7a24d232ec47a7e070716681849a16b52c4ab9588f2ad3ef70f6454a7495261ccb322e5989b5ea4e524555628abd126a756976af085bdd660f7538795a5d8459663dd4cad2ed6224ebb25e9d853c844796660c5ea70f4985495af71172a4d18a8d140d82495670f55883c0cf7142608e254c9c22c9b15273878549b4c1818969cdee284c127ea9a2a044b61e40c96c3cf78ba4e2a6f71b4c13886d3064a8f12f2a71742d23459464650b05f98a4a96c5dee4841ce2f2d4961e484a1cc5258185b1cc970929a58248cbea393a7445d4726dee28e3068725073a3a2f2d87aad3ef522e81887a6ca3216bb4093a1eeb3216a31455493a4d89d59cac0a74d9eea70f5e9173dc4947129ea70f0b397aed26166f7119495ef2b2ec68887549634cc733d83a91ea92849294285275670f55b34a4883aa5195d89313ea3152af0ab91a16bb90825e430b0bb68a5707998ad0c15250739a7c568305eb494fa8c216992c5a20db1924705119415a30720ac14faee4e52456cc656ce645cbd49c645e9a32914e5d94d3984b9832f12e3b94e7b49c861eff))
(k 9 16 0x1654d5254c5450fd10a3acd53e09b35495531d1193f50a2f4ad9ac24486321213cab49f9a87b43d52f5084b050a4e89ea4b1d3d5525ea6c2353e5e8f554ae4494f51d47aa35525e93e10950cd47aa4aa912b4d93ebd3db344643aade3a1564d62e7384884a323f519a9a7c8caac5493ab72a717668bd1fa2866aab13e55bd44f8a927426b1d27ce6a155b341cd7a2f6524f94521e5263b2555a6e46b3099549a25e8b716f0f458b90bd5cc8c4ca0e56173250812e4ea830437f8bd5cc8d3e2a4929366094c2a59a5791227d82830959ed9a4ac9f4dc8d561563ba5617297296c18ba04838b956921878cd2e6568b0cd424b9a0a3283a1e464b956af41d5fe66b4449dea5c99a49ccd26cb91ea5c99a4dd34ea3d4cd2e62e24a5ad35075ea7d2617a751531d0ab8e8b992949494b993a7c9989f346623fe6a4cc3acfdea92c642ad526885cab57a24ef5262a4a86ff2e53f235184ba0c4ec94868d14e97c2f5024651d1a33117a68c953a55b3486945388909d50d25745296ab92a6c8b97a23b374cabd670b045a16852d61242c8597dea246989279bc459a28a9ea23234c57247c83c8d3645cb342c5c99aab10791a6ec6514a29239a9cc85923458c12dd56ff094a4e964851748d1648e1623556f5212889119887aa365227c46aae46b95692520e535fe4950985cdc42d9a20d37849255c8b748426d8255c25ff410e626a92a7d9a5c9fe1579ac2442c8d33b3492ae5562ce494b9ab99d074dc8e5703))
(k 0 0 0x0)))))))
(br 127
(br 91
(br 117
(br 130
(k 8 14 0x29c5d96a2745dad4c62fcbb3988d2d5261168d065ac5164ca669d0932a8cb45ad5532b0b123499c766e23e564b51d839410a749c758a0f29d2d48e8a68ca349c88b58852c653f2365c5c286a72033332c40b063a45c8b58839c5c972fd3e28c931969911e24d971702a8f24e947272a646a72564588b60ccd1a43d012ec999d480a3424e5687976b1256a1a469f5ac342450f5384fa1ea7a183dccc5ca4cbb21299893629dc316924cd729b9582126395ccc3693e4de1ea75f84f9434de1ea710f4ad3a469fc4f64e978b542656bb65c0c838bb4050f257234d884cad7e29c849362129b2ccac4d97e48d2953c3c93a46998a34cd239f95d95c051a25e91a6c49a46a71099d881c45099790991afd3e404789333893380a6c78a02bf10d4de6613940d2646304f127f01a1a9e3abd)
(k 9 15 0x266752654218d2e55bbc1328b9084cd1552266751ecab18c4ccea7377afc223010d2409331d5f94209948ca44ad015fc4425255a2c995fc74ca23447612a1094a3aa3a59373bd014ac45d5666bf3a8ef099267112c68a222589112c517333aafd5b0d0bb17f2b8689b2fc78bbe3a2ac5248d8e89796a6e121371d09b868ef2fc469163aa6e3b330ef1e29b146bf8ea64a7aa8ef099bbe5a9b1094d83cc754eab077c748b265362647953bc4848a74449f4ae1a1e43c8cb2126711116f18eafe8abd1373bc88cac2b66e77c74474a1aa32b5fc36662b5292ac475168d116bd15a0ab8e965161df1d08b5fc8485a3b0d4c9d6aa0b28b117110ab8eaa4ad2f456952222ad13a22d52bf998972ac28d2390a1abf4c9d68acd121465de4651e2359617a79242ab0738b97a3bd034851a45d212f5573d538a141c8b873286568f095c8cf180a6c558738b93750c408f2ab079a1bc57aa722e22e9f50b2c12f098c92f14f43137334dde25593391bbe3aa51235e9418c82354ebd948a1c0cbd0cb81a2e2fd7a12665d2e573d8890125665c5c4c87324c36aee22ef202247011de80c4536bd968c12fd2b13ea2c8c91a564d982585234ad334d1622f460a34b1878a12c4ea5dca4296a732c80afe4e94866c0477996bb9684dd6d011265db2e571186ad429ccb8794196853996938e840a9d2101b51a43cbb40a9cb59eca6064049ec244c8972645592639a568da0c8495ca4165094b8424e73750d23558a3266a726439c257f1d77829e1e15a5da9de243cad46c85092022ec9799a2e13f46c06132d1261464dc8d1a4ad1720299a6c84bbd2e12646a9d561cc9711a3e932a35fc757ac5))
(br 101
(br 82
(k 9 15 0x3342ae171d20aaaa568ed2c506568bbf47aa3aa984ed2ba0d8d4b418ab4644fd2c4659a83a6c8448e1210941bf5de28420d23459eab590aec8ca4682899176b55482beb68348e2e23b050738e96a23b5b42d06af68c9c5492b344a5bd56a041d365644e3b17106d18cbdc5d916106fd4161216a0a2b5a6bd445bf45dc155233466c8c91bd42a48b91a271d9080837bcc5ea2c60a10639d6e3b430ee29d3e3f517238b8772247b88684a0c505061b433cf56a4692390bd456e82236524ac97d0c45c8e7b0506722eaf22d23ad8ab85c75a30f1564ca2e8485a88368c64a089120da20b52acee344b54491f41d36421074b8894d106b52ae133d66885cc445c644588b1b54e8b90f68a344a5a2548a74eaac909622333148458a4268ca51620deeb57a90f1234669a4dca5a6f0f94a9c9ca53170bb3e88cc9d375390f45d05fa09ba2c678793748dae4fa9c1ba4e398cf1f25e8887ed0495d364e13e58c9d2b4bd239eaee0b03)
(k 9 15 0xd11429d7e89d1113eaa454b459a751522a4d146bd4256a9345034692b2123ec0d3b0514ec508887d82cad5224f1186882aec46bdda22528d24e95c4495a3f0581ad421f194859a2ab2b7e845d0f46c85ea1ee87c5e222748b9323ab3450d563451af510645d56c58e90f49d1d45c4749d938f587cae0a041a64eacd11af50832ad3215e8323aab11da1c3e2ec519a779a2425214c854cb622b5057d0e4e09f4764f438b883106bb0af4f9522bda327202889eb0f95c1413d90a656a7e911629ea16a4e91a4f8833dc9d2f0a13ea221f5772b2a24e89d84c7e0b03a6a242c4a9344ea2c454afc2829981917133035f89955a746384ca2f1d548f711da1c3da21a32913b4181a35ea20cf113aab26443d3e27c6d8184ccb51d63a358a1325dc0c8b887a35a24a47b9ae5da64b181bd454c77953414c8ef1ae4ad535daa6224446bc5d632d5acc466845c852d1ae879770d5a84f9772162887c352d7a83ab3419c8b5495696ad445e1e63b143f91740d3a3c516f5176106b56688ba430f07996b1cbb6289d4b5ea99a08505174ebf44694e29d174e8754cb3422d1a11a8b4c84c9028bc0d3af50c74c88798e8d8bb142748b81a1a0a745a35a2b5948206a10d1b2a34eafd21ab510d22f418784b50d45ad5761414699c5a9414a51a8b16a9d81bd56218e45b444361e264a12ad8e9d1564c88b1174142427cce84916d13ab344c8a9434d187899434d145976f51762ac469069963b163a2d509152274a9116b5868b51f5a222c9f116b18bc3c5a8b5868a689b1f67ab568aec4c9274e89cc5c8eb451ac709962897d344c8f245cf56a45c3eb451a52c9cad45467a9cc5d094ec0e0b23))
(br 93
(k 9 17 0x5060a58a0e56414b189a841e30720e834cb3422c969d52e0ca99789092469982af42657a25b074ad3344e3a047d331d2f50689c8c34441a663e21e26f10998fa26ab17a20d3313647d0723157138e9968a26691c1c2fa6c96a464263e3f48e96288cb6568323a7e9414ce5b133a8b1284972268b7aab428cab075205a23ea5e261e4688be48905242bd3ea5e0e28c424d13a97a48ab506106424d12052f1d1a284c14414fa20e12bd4d82269b2d4148ec8c4b91d44cac44a0a9b123418449a43f52da0a3a5f5585f4bc4c1f49197d2f074cb146899a26440912ab5e88ebc42469fb463aa111d3f5a2ab15a1a2832ad32cd0a94188f22556bd3a841af503226789561068b5484cd070f116ab5ec7420d195e8834648fbc606fd529292641e31d4caa4419568b15620d4278b45ea08381b445888ba0a94539131364cc8e3abd8293d29a9e9e494a2282cfc29a99a99339e889cb62214da9a661a264a54450581a2c58a1a5051111347906b196aa4435620fb3f5454d5044fe061f6473d82b442254e2254a20d321332315185a261a82847aa454d1254d06990a9a0c44c0666406469b96af56ad725689909529fa2c6225272b44d8a2642671d508ab889d456932cd23a88a264747599956bd0889f57a2a71d4c8752f499898bd0634c97a40c76662228926556c5968b133468af45353f42d138e8d10a3a2c257a1a2ad1a297669d413fa0c85094189fcae3a1b4971099da568314e84aadfaa58c87509910b9f9d6262c47599c744fc26537338e8790ca81a281373f8eb44eabd0975697a41d32cd14e465fa44c4dcce3aa5091539a2c5788a0899506428ca233d099a6a230d226a697a1f4b29a51388cb56aef)
(br 129
(k 9 14 0x4daf511246cd0ab22d5a536570d29a26371a08ad94bd420a8d15b4155850cac535415689995a26ab3b8505571f17a5359a345fa629ea5350982cad06424d124699132505a2fd1a2f51823046094dafcce565349f8fc1536c704cd36424ac95aae22246045a967a8317e5acae9b2117e116ad78ca45e8a08b7a1683a6a2d4b196693113199d04a6a531f2825e848cc1b2b44ea27622e96a752c65fa2224257b4514e888bf19b234c97b55084c84bda692f48622b586bbc1119fa2d6a0a728294a0e328b528d12644667e919d49e9828889d09b689633f09b46b065209b5ec851114e20ca74db4426d1ac1a6ad61a262bd2624669aa0929b29d444c899732b26e1e788a714e8b8ca95fa464117314cd34608c11ed4624291a3ea74d91746452c85174122e4c94e1b56a16a9b6890b2347b10b5aa9517297a84a45ccad265b14b8f9267b0c1162a099e3e4fd1f27f2353a6c14e7b2963d91aa50f646b0652224a51829395a2e0ad7)
(br 133
(k 7 11 0x314bd1ead123a8cc34334c52d506514b549cacaa8fd528fd33466d557e4456a11666b444595544982bd1a24cd432a516a5262688399d4a595bf406722d1b311171d68bd61ed705fca54618a9729478abc14ad125d562ac559e2a533516425473f025d7a9b91866a8c62a5d7e33425d36bd295e3338e8a32468b2641d494a3aa3097aaa2d7e0cd274eaa328aaaa2e473329a88ad61aef)
(k 9 15 0xfd2ab0d1df454b477cf44ccb55e8992d61a4353d68ca4869a25292d3f5191a30d12d80c257b651332d48699ad1948d113ac7829ec96884c65fa345091a275868f5294344c52d5095ed969a3d48697a68b5c6b98a314d14ba7eef21a62b1e5212b418d142536c782a346695212d549a2cd3d5ae18b2d3f5de15a833bccd077bf4cd4c8833bd1ac563d045497a2f4d12a429552a36b84bb44a777862c047b85698a994263e831a234499a483a92130ab4bd0e65bd2130b150680a6c4c93f27e1a68aad315a2ef63c7425abd3e89fa94fd6892d5a856c7d56344bd25ab52ad5e434234a5a0bf42ad5a3c54b1d33516297290cd2f5073319a20d7b3909799c754634429e9623b054490509c87754d0666486971d52a2c475fa22c83234ab66852d16f12ac99bf54a13390b34ef2a50d5a89fa970d82a8dae45c7d0fa9722c184f125cea4c89912e7513225cea8d8688d1331d7e88b18426533aaa3445a663aa5c2b475459454cbc57a1130f0a0bf490c75061331d46d2c474fa68a5cf16293b1e24b8973ac744bca5ea1830f48c970fa4ed04228757a93b1d26620e0e3452e23ad160a468d82a6c2b4f531652316221fa9918a9d1fa7aab42b52ecda08d1099869fa66d544cb1425e82f51224b89160c151a47cd11324ccc54693b311330d29d3d55a3449d4da5c5697a4e89d29699c858a22cd17aa247a8348ea892358ac18eaad8f13))))))
(br 85
(br 117
(br 95
(k 9 15 0x4451d11f4ce221de73132a98ed144c8771cca6519d44ce221a6522649bc24a1a9c14d4345cce3a852125393513746a2e421dc91a9dde232b125a99c445384c94e779b9431de671d08b999012c6133586ab44ceaa4dd1f48e8a4a50920242eaaa1ccd0a26caea34ef96853a04789528b1a22a51665067689d407719e6ea1a2e664de1226d433bd4e858e830a347daa44ceaa4766e48c9bc76ae3ee3611aad27c3995278c76868b1434586129c8b999114851b7d820d3e55d167984a144766e1e6127da8e6abd23a3461a11b03286bd10b90c750d42899a6e8b40c8ec34474ea2431d46b4434485859211a31d46af6aa1a31d23a344eb1926650d37459330b0d122e3a1dca0a1ceaa9a294123ed11a347152106d14f87120d1a871578f9579993321aa4a64d1222fba39dc90a3a4868226491235a33715b99bdc489322449f1a31d46a9e6acd266538a1ca5198184de6643d4f0d06743d4e99c0d1a23a9ad6d371f74708d80a3b3328640d1a20678d0d3a23a87ca50aa75ec14264cd9aa0a1ee998e90b2624d6128d091a876753c757a17a59d1b3d106265773509d9e873468af2869d11a20d3acd2a4465024491a733bc75a24850914f1b042617473b92353c75de23e671dca18cea71099ac2c689358487720c6753a3606c5)
(k 8 12 0x1f64754a45c77cb427d1b0d5ab042984d53e85a5546202537d851cd52d26a8d884a565b010ef1d7784263e8d42c8b91145d1f29bbc213354166e273358bae48ba1a14aaacde3ad141820cce19c633bd0ca8ccd36bd23e23e8d8b89bc86aa1a2833ed4387846c842128d96bbc0d30996af60220c41936bd22ea90ee4ce3e152174ee30a0e6ed10ee4b9214b5418b823d073768bbe3ac51034388cc34d1232a0c0d1e0c56897b3f4cc4f8f15051981c7d4e0d24459ad1162bd16a5ea7df628a79424b1cb50313b41886a333f81a9ddebb))
(br 101
(br 82
(k 8 15 0x3f68246a3b1723a7ebbc3bd0e53843bbc4068246a3b1735d4619a9516a2d5aea9344cf1b067549a28b85aaa449c5dae24646a3b173454f0f1ea4647766884bf4cd9583ba64fb548fd13784c75de21f051521ec419a6324ac8385b342568333887d1d0b3bc75a22734312b4050f2a67a4e90f4059a20d0f7ed0495a024167287a34898509a2a5a1e8327a6b1de871d8babc232668cd62851a26817ed048d051d06271d8b9214ac9aa824ae3a9926ab528228d138ec5d52f714742d171522d5ea66bdc379a26747846c5d0934441ad50e0b208146b14cf0f2454f03)
(br 96
(k 7 11 0x45c45e1e45c26e26777b91363c7486831df6f54356229d171469f1ea42b1c3b8ead18e88789f51c5d0d146465f6c714f0382a74434d1828ef58ad40d2c70694ea7e0a22e89214504754490ac78e9170fda09d45060a7ea5b0f0fd9193581a7c31d4e44c938bc7502c50914766a43c8fabca0a731d82935414638ef1d62863c15f62bc7f1358190f869dd6a0c79abf481a1f0510563c75a28d)
(k 9 14 0xa94adee16ad15788c9a33b19a68cad8e14e485ef3b4ac46868ced2b4ab1ce76325aa58475a2fd4b466c258e4b52b87d0c9094750e523149ec163e1a28fb1c5abde57030d729dea898a97b887d0d8e06746cd4465ee858c729e1ef504eac5a2fd818d113568a347d94e6888d98efb264d1548a32a4d1146c708d688d1a0933034ebd445e5a50dde878a98d841a3606b511d8d84ca8d3e1d4995489d2643b93e8d8184765a991e27aa3a2665a8d63b14bf311523bd321df3146846cd5fa1f668868a748190f68ad6828d26290a65ea4b4969217aa3496a421ee6393f214cd342e87316b033c51b3511a21e7ba06831435794681a7e7a18e7b2349f96c458a2369f4ac87909518a350d5f172364ad5ed11098b89f8fa57038288baa431da215f053d4d154a342bcf58b9a2344235a2f563a7487a36579ee3dc4fa8ca1ab6af8b921143add044b5321a62f3163b163a890fb29ccd4fa4227ca76883366af53f446c162e053b166a9f3bcfe3443f9dc4fc5c8b8674a95285b5c1ea829fa678b8b5335a210a669fe1aa78786299a35ccd4c9f6336129f1ae232f53153f212130d3bc35c6299a9f35a3f175183d50d3f616314b5424fe772126899c334f511a4ec148fbf53f1722e849a25aa1c4293a48a1e0cd4fb14fe3d4fd334cea781868a12b14749507dac4691ec7dc653a1a51d46c148b869424a73453a4a8a713598a3ad146bf4424f63f53e3f4d21a51a214a98eb144092d4a43d8f128d3f3515220c7f9a98b414c82a6826128e3a3452d22e7d83dc654e2364368cd45f94e20da31d46b358f23)))
(br 107
(br 145
(k 9 15 0xf523a82a6a2b5467ba7c2128d51c343d53ad1099236d17aaa4528978684bcd44ba360ab910d4a88eab5a2132a51a247532f554aec7791a1a28d3bcea46d2d4866a4cca74289d26a992422a53b1d133424ee51ac4344a399a128d8692d26c9d1098f91b53a360ac721a13f352360a42c4c92d4349558aa5761629d2368d11a58c342267a14ef146c15a2b512a185a285842e6628d1b8b9a21764bae61335408344c7348d10e2c73d90946cf74fcd420c95a0aa44248d9ee619ac2d322a54a27cc709925e6a52b442e6824cc5fa64d141aa63a22e46cf79aa7c9aa548b96aa90975387aa3a1ce6b1b5fb444650929e6a28441b44a78eb1d1acd1052673526a8cd941099fc065a3de6a82a344266a43d0982ac50b1369fa6a3dd4e5361226b334fda31d3389fa6b1d13530c34435524c65ab523a82a5a9ac249f91a828979a97ed1ab868a7f09212c725a2c60a27ed18ec3e86266334bb84cd4a4c143bd334250a424d1468a7424d144c7636bd)
(k 9 15 0x2fc6722447a4c58a3a2f51216a5ecb414acd88d0425aad2f51252c74c62c4bd3d50d17a19d4b1d54895c3d0d2571d7eccc4d6125a85aa9da22d543518b50fd2d57229d8e2d4f568d0c345412542fe83357e846c5ca92ec47666c7345ea4b56a5f9881314caecbf9abf45dbd42d48d68c142a4d1399462b57626343286ad3d58f1d26a9684c4e253a03550e62aa82a6a7145d0e3abd448a73347e83bd4e8b8eae4828a78eaf47a9fa3463a11acd3f42a5731d78855e6a8b2a4bb11a54b34fda0ccc5d87788b54c74fd5ca8d4b1b12e448892953143c86bdd0611d3f5765ea245da9426b095e9095ca5d260fd9ac247785e96aa58b952a2c739ac6c95852c75a30fa184e916bd11d235a25557afd08d68bd48692b5d890a230d5a88b2d410a8b8ecc57a8905ac35726689bcac6111d5566e8b2d57a9717a3d51d68a422f48e9fab995a96670b11a5d9fa13ac725a3caec7ea3a9aa2d7a04aac5415dcb56a10d468a742d5a8b09ad05164d56acd0fd2333f459debb082a2d6a4fd76d13d84a847682ef569112230d4156abb04c66b417e877ab4aaa763ac71050c246cfcd24cd113f445a3735988f714e9aaaac72ec429199aa0a2ec9ad7488a16aa8b8eaf51227e5dbbc4eb1cd118e22c955cc3413b410d14ec758e4d572fd12d88a821a27511663a163a266346968b3dc464e2909a33f9ab34308752153510a9a94c8ea168f4593526a8d13f8ec654e2553568af4638a75e8bd68c1495a42445de5ea1a4352b4fe0a52c45ccc5da673f0adc459af79aad52e147212367bc648c88b3de16bd17afd1fa5d91b688d15ec142367b9bd521d52b242ad45853bdc539a2970ad5c901344ee2ab3588a2d7a3bca92228b5dc754b13))
(br 99
(br 145
(br 142
(k 8 14 0x1130abcd6b680afca73bc53889b15329b18a568346af1350c4d666526131f41845a86ad46dde112bd13242b344c91b50caa4850aad10a46c90ab532c553854854d05014853242b1421343227573a949535214cab44293342502bd4d984568a75e899628184734c92ead0ef4c50134532c5226539de62a74d210a20c8dc0532c52122154ebd14d484d2424d13a87b14532ad0815387568a75367710644cef22677ab4505333994966afd16133aac84486ae8dd24aa8cd0c21ccaaad9a8969ee3be36510f7b3adf2162d053205fd5d43398bf66a0e122428da72152bfab93955d1b0e666a726717d6d331333169a9cc7da2274cd1dea7c6c9f89da5935596374353a34265094184263f494057e47d4f899dea3)
(k 9 16 0x2327da7c690611cc694cab4348832b6128d1092026927c25cbb849091a603414c8990e70946cb45fa668b8bb7d84da5cbb84846cc2a74cc2ee36fb2030914e998c251897404f12edf629c9584ddc958d284a343ee8a3ecd23149584a7c53a6284ac66abd0d21355683450156cd6ee7b080984959aa7d32184a3143309469f5e87b13334875256127728d624a4999a26929a26c9994e8594845cb66a910bf29eca9ac251b0d252286955568212ab113258b4477a5655e2741a284a8a712a3ba6d32214955895546d066218a5190214e77a26ad9a9133bca74ad0420ca74ac5c23ead3b9414d51ad13489aafc11b6f39976831368fa544d55a2f5764a98a46a9e12fd26aa097a0ad9a97ca6883132a79aa7c40890cd4fd4cd044c891282995f94e7b3094123e83282a4a02bf51896d04bd106538be20cad0be9529cd2254832b47f29cf7357d87da5495a0c41afc424d1419415f94efd1191a3132f8715f89f2454e46484afc84b45073546b343b860c6df63f4bf315460957e97a6112d2f636fb1f65fa8d3e0838ca747d8a95f94ebd1a284bf56221a969fa95212c50ee7d899bed3653a74f643d2b2323eca79c9a48787b95c247d83dd257e1d4535a2432753622e68d5ca31a27b4191b53a451b05))
(br 96
(k 8 12 0x7717a612342b4bd5398c9326a8ea3e77a8c4757a29e0a1434dc75eb390bd828a78ea141df094697a135849a28d2f61a1d535315fa08553ac5ea1a262c7c8488fa568d68a6c9da564ae66bf11ba7a3ea782c0c9a8276669b3160a12335136629294d5a30546886ca499cd456a9d62344539368ca743abf44ebd44e8d146b147e9eaada08bd23444b1411aad9a98b21232204d14d86962a746894e29cd13b946f58ec4c779362358a4652d7a82fd1aa344c4e97a4aca0b451b331334b50946b160afb)
(br 75
(k 8 12 0x14e47d8b3308d4d8c52f48d5389345c4a5317ea1a7ad0cf220a6921e234b17acc53a416130315a1a57a5059a8e8c50a99998a6f2665a2b45e8f5569a426d5a629eb1d0d1ab8873d68651a34f20875885334a54bd14ecd10ead459110b2811d443505889a4688fd56ac41ead13aa34589a22b51913246902c5669430ea88ab4d2345371d4ec4c90a1e4ae1223ec59687a875629214459a7b99a264240d29529cb45165a4b612c51099a829a548891ac596b3489a1ef5a1846af446b34469dead25a7aa1266b1546fb)
(k 9 14 0x4da86754d4344ea4c84c962d14e89927c46d134cd04b14a839a64a728289b451afd046ccc46a6cad9684dc4e3a27cb10a7819f68d9a8f140cfd2220bb7da2699d94d258cb52abd13e20c872549d34887226b2a549d27d7a2763a4b48da274127c89c7532090ab4f30346c4ccb51d46b1440d3a1224e9d63a46c8b29cfb206d1468a311b3358bd4489324a89121a99418ad3344aaa4a78995fa5620a96d363ec59987ea3a7ab447ea3aa70a7669097ea3b3f1ea8e91d41453b367f331de314ad5fa8e3610aad2232d1e296d3424509468c54653a13a62cce9b051414690f46d6243e9af504058a287654acb62246d199a92114f99895316571111b19a6b35f6234588d146bd44ca6a46e82fd09aa9d29a19197788d505058f8c51bc3bd5a314fd4da643d4c52549d4d906778953348d27552d195d36067b095819fa6288d44c236563bd2b8d85b275474b48d89bf453879275a2f5a084a8eafd25ac525aa08fb3f8fb39ab423731425fa29c89a36d17a9092627aa12832068d8fb51a7d8a0e7310732aa84628e66156a366a233032273f1094690917cef44d5a42489976532965da665ac58891b11b4b686fb21242663030e688a128d2aa22e329691b3b8909358dd54c218a6146873109a1a37357d9a57a15247c5f62ccc2634356cbe8095b27242d0d4e18b4177c6c2a4d14691b1552d23696bbd5a14e9b5e9450d2854e87f28c88a744c90f68a6ca09a2af62868ce457d04539a28d7ac4e3a89))))
(k 9 15 0x84a428dab481a373d068bc51b233099aaf48898a1f6695ecb496c3447e0689a36fd1190a352bc61625a9915a8b346268dc7417a52c66062f50d3f44867f1d8993d13534af4fd15a5e98a1171352c7636a710f4cdf60c533657337b8549a2f52664fab409999aa5eec50f5879768d888af66613e5db16065f98851c2c9a8c590a570326a47456cd5fa5e98b1b09a9ce665795b236ef6293346e0afb13a4750b3f55a5e854a34858a781ab481af66a27d0314d81a0d8af74484d4f5415018bc6c53aec18a8e9cd178da06ef13e45c958ad2153f3509b2466aa97e87ea14a911a4f9532113356c0c5688b1fa732a51b177a88111d1fb414289a9a5469f23aa9629174ac8ea829f252a0a04a927aa88a711a54a0e833513e2a509959ed9a0cd9aa34474e2424c67ea14808ad4ad019a89ea6e80cd52b5263a4adfa8b11d3988b214d2895ebde4622e4f8ef1d21a3f43bc35622169f8ea0a9d09f8e89f4350317681bbd62ad1032528ea6af7868ef434d11ee81cd5fa45cd182a34042d06471d26a8d08bc6e0afb4f884a36066884266a8d77b1582bf)))))
(br 94
(br 93
(br 107
(k 8 12 0x424a929c2469f99d4ea5091cb56222d2d5493f3f53d5284f632a727aa53cc3c4d889cbd1d7e898bf616075212658ea6d0b1a29f9016090b14b012671d3385a5372f84cd6461fa346aa7523a85962851a25387584cd420d134591348d4ea58c890c4c26ca498e6677a26752543a92ab196a5c378fd8993f23e9aa3353819394fd2f46e4626491aa681a9d4a10699255192464a9069b58c1425c446a6a78c9de4bd0b216972670725e4256242d33238691346c4d888963315494a42c692c52f1920206185c85093390997a37239a903137232061373d91a1c8892325da246e026382848d063bd2e48d3669077a5c4aa0277a6e6689880a6e472f1127788f54888cc4534de20d0e890de404cf234d8953bd13242694bd4c41d1e4b883a46834d9074aac65ab5)
(k 9 15 0x16a9f03199d094da5c68a120ea9b25484a3ac59684b50e4b52e9b5a842d0620691a67354b536870d19aa166292d344b54da5de31f12b6293382933345e210b9fa0c9727d6b0708ec14f1a993e13ef18f8b520c9f83a9c4cd0f1472325a9a90722291a8e7eb10ad98e6659e472f24626e5f534392d41497cd425e34cb50931aa69b0c641caec54b851a473f54d4e0ce83a6c91a4f050d12249b97947354fbec84866c2656898694bd1d99812aaf83b4489a76a704996e1224e936892d899093447d8190985a5e320a78d8a775c4446c44a03279ac249783cbae4f0d20e15d2741d1e3443193f115393f1a258c252f1908cd3662425658088f11397a5c2f91e4da7e232d5a89695e9327c52a0c98a3c24c8e534a53acde42d3b4cd0624c5b11e6f14a2f8d166a0e8e6719a44d1b4cd4a47d1d75a9c3e9a227cf25a88e23294bf52d41c1c25a7d888758e88cc0c6896a4ccac5395a4dcce9a1f4b608f26d6b352671d85a5de2097889094659b3d133424ce09f44c264e10241a9451bac399064bd1b31a254e51480ccc8ca173f49c3364f094bcd429b313063227e2228d2f109a6a7e4e2a6319a49f0c62b5272f4bcb5f6ef0a341d4e41ca3848262c53ca9e1e29c53c8d078284dccc82c4c29e6a629134cc89a8cbf3110613f4f4d89a8ad26ca32f28d4f2308b24e269989f91877ccd0707788a309f3eb1490a028492196899a26573e87e98b1343ab43e863458919a491a8e129b102668573e91923295414d2a74b88ca9c9395225dde0d27512e2a8ef32d15361364bd4c690973e9129f628404d29721ca685f25ecaa312eb12469f4acb4136539a49f3385949f31a5c538be4f963235184dc8c898dcd44f82fa8c539371b918c526d2e83c15f6c7))
(br 107
(k 8 12 0x13543c4b8a195d6a18d060e33546c644691b2374331c142368d42c85bf662bf2621064451e38cd56a4dc5aa9c4c66a7113147a0e320c147c652b14a60c6e0a9f135a69093f66243498bf61e3f453d547ea9452d4e4ae121828d45cd632119589194f91ac1828f7212970b1276067b8fd4d48941d1623a7ea14429324351d1d48e99667550654c9331734345a13354bafe169320286845c6c4bd2d7e1a25ac6c5abde324cc1de671fd6a8ec6c84a3af7918a1a0d490ee9323a9588b106774ae62fd87816b3138afc5396a84c8c5a8834588da2c33ced4f1913f5a92e43cb560a463bd1f0d15598929878d18cbf44a53fb68b12652a4a52347d061519ec8d1f23e94d0c304b637a471b53c16069b)
(br 99
(k 9 15 0x4b42645398c742254f194152313382c1c4591d53841c1cc18281b63b313061e91a3421cfa05118642ad4590f4154e970752b5162b5324bc4b6ca8b265fa2530f2730120e83828a72644bc863af111d78894bc50515b3b22c9c9331e296a0b399da0e0e6086096c3e94e9b4b880906a714e8b26e46594c54244dc8c26d824049f2026f83c144749f83afe36a31190cf2b419de2249da371953895a5c9593e7ecc57e20c9dbc44fafc41c8c9723282b05463dcc1182829f4554f143e6220c8d27e469904d4da8d25c838c9e2252fd8792f2343f69e9f9188f91b4fc8cc182a9c82c25370324288848d3e4bb14670b14b9094644ac453f43054d155aaa81e53f631548d4ac1c6092a1d4c1514304ae95a180e6ad2ba56328b1e2548534b88ca37472664063ea3d4c8d20215b5543e6646d19a3d94c620c87d34a791239a348fa1e8089788d4ca5931304e678889a0ead4bd94ae286631cca1a0e8348d3e9b12e608ad4069a12e60d1c4ba4660ab51a5891941c1ac6095e42ad40547b2834afcb91821831941ce29520e1f52ec54fa8e5a404594c658884a5d1aad246a18858da7c3a93f44c25e26698084cd1690a12975694346ca1cfc8fa37234fa6c10999a2453c8cce4049fbc53323291c26868328e596022553e40456a024f9464620c34c04848572c46929f093aab446509a38d68fa7d2ea39a848d3534c0428e464b60e83093a3ea34b89b6092d838a341d1b91a7e0afb)
(br 95
(br 117
(br 81
(k 7 11 0x4ed232a7472a6246ef54cd3011de29ea71d10b8f93711b3b42e42424998e9652124cc744de125ac2cee4051b47499202b5a9a06571f60a3cd51b095691f1358f99a4466248e128d13247df64d61269808919377ba644866e7793748c62a6b4b80c263a631de23b555148ed75093ed0a4248f885a3bee6a4d5234ec38d0d271f684d1e0a3bc779f44d63e2764e8325a989c56a9f)
(k 9 18 0x2350b25e29e8aa91522a4ea56943334abaa6464310b8090b5694c5ca6e4dd5a4f8b929ccf0304f9ac9ba56a1bdd1a43480c14aea863de664468b1d54840480ccc80cbd5a6515a4fae66a6307515580a1c21c8b8094e6625ca74a486a3ad19190f21e6893329eaa678190f0eb3325a87d0c42916809432874787a1c4250a3aa5c25b0fa1bdc426864047599c1c1f68522278ad4e24ad23475de2d52312f5acce022068d20a855c99cc69b0ad13597c043bc751616b0f12f778fb2d6a7011528b4e83aac43a89d42602080ccd12633bcceb51454d477cb4fb3a9214750962ab52e1c495c0496a12ef25cf7111778445359998e025899d36414c5082c6ea7012b46f1038795c37c754e202778ad50d1b19e6a23a67689d4445013c4ce263112032d38ad43e91a28eb522ca738c14549de1a451318a71f684bbcf2434a189b8dcd5a2286a74145387946df668cd4e2854f9cc4d81a46186a2229e42849a36722284bbc3993a33c0d1a48d0312786bbd62213351454c9a25a866a66ab0d8589b10daa8ef809094150795853d56068d20a4ae1ab11579984ebbed629e471d3792b08ebbeae83ccc43d4e8489d68d0c50ece137556671d7794381dac215323bcc54e9533b13a4749954c2c50ca2c1e562349b9488d26cef96ad4ae0ce9b15e568575aa5c424b52bd9447e4613245aa49d2be1a1113395d6a8d12e14548d329d22d524355f1d3188296b271a284cd424693b461a2748b29cd18ea5a24ea78284cad505216134311da2a1242e422d65a4b49d93c1d3e83))
(k 8 13 0x7ba7c474de4fc1c99a364cd237b823b3748dee9f518475294bccd1b0b5a6bdd270b12ba2a7a9a91f233434dc45ab49bcae9a2b4a2cac4253ea326e4611b4fa573112f85a5c9190b4ba8c46eaa95a6ddf0308098d2e0c69741c7504490a3a98d2f0199833c1e36112034d4e02634bcb61e27d0f21e83ccc46d0fad8979994e7310729e37230a797826ab956a5c9795aa715b0799a1e634591b1358da2d0f1092032d878569ce3623687a9d162b50157a242b55f07107908b94065a18b011d4458eaad99880909568b14fcbd0793897cb61e974992721649e024044fc9ca32312156896d2ca4c9d3f072921d55a2128d42c48cc669809094b43a8d23e973274fa5d46fb))
(k 8 15 0x15a2345a9f637ccc5a9e27da1e37d4d36530296b5a38674bcad0709cd1cf725e1e828d17889743c770fb0112f879c56b4315a13597c056a41e0b334d98c339ee1058bcdd4e14cb510162c1445d8af18388094c96ad48ba369692b07d56cde3af17792f2345ca5cf1212256225925e8ba3683a7c4d62226a6523642ad25b0f2229089ac865e8dc05f69320e4766e41cef202a706f80a6d6a16b1f41c4762eef23ea709f4763e6f2028e92d4755b377880cb21b291b011de1de6a9f7da8c8fa5223e8bcd5f62420cab53ee3e8bcd5e282937137b1c5c4d4b59ca031f4ce5a29cd11a2f18e89f20e6342d1644441e970d20288cb41624fc45179a91145d4b96bec41d2b888b127d2b4e62f050fb4ae22909358fa0e13f358bbc6763ecb99524a52d4758a85cdd2b07f9689f8ed0e1e83)))))
(br 88
(br 101
(br 82
(k 9 14 0x8bc9c91c0c6b96a7dc6c4d9523450345d1b0f1033456a2471b49c35e470346ca41075d8b9170d7b6c0d1b1903abbe120a975cdc95bdd1649da217c8b8b87ba2c45b4468ca422d27174689f14e8d08d49c5e1e2365da4eef081579194593e49c5c9494b49d5ed150c7427c771be82506068b82a66e7ba2d092524e63b178c8ef10e4594f032528ec5c4394f2328294a0624e2f0f46845c8c578674fcac57976ef14121cde4a4874592953c0c43d034595f1750bf41066f57884a36939b48d90991bf53e3ad0f49c37abc1bcce3ba4e9f35e5623aeb06bbd63687a348794e57bf48da1e20d5ea908393846d7441cf441a46fd9c9ae87083759fa15e4ea0d529f1fa27e3627e4e5751d1533d8784eaa454a7dd6938b84995e538a94fc6c474e61528357c9c4f88d53c3da216b270c119e8e6f09b37b5c3d46f878671b5aea706899c83a388d26d236b8fd5da1c9ea561663222d360fa6f54a7e0705)
(br 117
(k 8 11 0x9390e84a8ad11174193e8511e4f8878c8d1469422aa26ca9a2b457e750654ad422532b26e1e45c918a79da6b098ca544c849a562e0c29b13a7b95ed10ea8b0e23448b4d9a48b92d439453a97711043a0cbb11e439d68a348bb84cd61ab52329395e24e5dcad52126b516a5fc9c45a1c87a9e1a1528311946a9c9e895a3a1c419462568ca548e93aa949a3e2e1ecbf21ea7117a3976878192715f1914e9b1174ad19419192a481907275fa753f05)
(k 9 15 0x549a29aa149510a1d5294ac3c346aa4aa6a14ec740cd187a34344ea236ef126c73450342875126511558da06872163463681a366abf1ee878fb518c712743d3e43d8e8318ebfa187b89d29693a358f1940c0fd3e91743638bf1ee8368a070f3dbd48b8bb2a51723687b45037aad48b850aca5dc2443a2e84a743e8bba28d72ee12b5868a7136d7136951ae3e8d131e3a5ca3440c4aaedae21b0f21e4f5af035384594e8d2758e7b13a8490331e7231c94c0dae25a955da1c8ba5a11984a0cbf4ea7e0a28c8b1465d916571768717649d1b4288bc9cd14ea7c27a9f234ce2a4d10d13ea7e3608d8cc0d0f23a3e91b1b4589f9694429e1e27e4e0a74699c8b276067b7a80da3ea851651b1c4dafc5091746a9c40c8b2ed7e43c87c5d035388b0fa8d14e95639bc9388b20b0353853a341a4ea29e0a952758e7b068a12852883e8c79dd044d9430914231d06d13a8f51224acd62e20c84a2e9d25445e5a9c9173467a7d82a7c3bd178d91709127d0a51518214a236d3d631a2414da28ce6061a3390958c9a25fa7d8e3448525576877ec8c84a2e9a8ca468750919a8752830f4aa35fa4b486893638fd4d51d8b87ed053581afdea27c53c3449c43926c740d7e9d09b10e4d8aa6d2bcde9511731e3a8d829170a736c0c5762e4c606f51ae578af22ca324e2f2d24e9a9555461e26b030eea36bc356ac1)))
(br 93
(k 9 13 0x41c971e26d091b5d424bb441425fc9c91c64efb1b1c4f9ae49d0912985bc5dea508735d09689164b441c658e0c1999d755213197789b49c20e8784c649691621e1297246839de7588cbacef84a852b0d20e4192e4d47509346c94cce0e855f86725c8ca5307788a117f351064b8832fd0e7510648c20e47075088b2836340ca0c8c91c6d7e85091c1d4248c49e830741889a1d2e9563bf4282d18384ba6d070a126d3efb35d4a49c972670710efb0a93f4f68f92325e267d84ce1a283273ee5a20dfb6383b1c6890324d36d74ac141f5a21824ba164b51b9a98496a3a475323eaa448e064761e28636d16b8d721e46d7e7dcc44cd133ee7e968fb44d16971273f513a09a225aa9999f70763bd45f9036b89fc1c819a28709b68b5cfa7a868ca49f9a22a46bb46b61aed10873eaa507053be7a25c3db5c4152a12aeb9aa7c11f2b246899073f6baa65a12b83d1425b294160e4f97e4fd2d439f5091363ea12ef094bd494a0a7d9f87aa565a84b5e1ab5)
(k 9 15 0x26d1a11a934ac142352a126959689f86ad4389360d3294d506d1082b06064a50d27646d23949414f60a1ed2386c0c2d61a2d44685392b295ac3416a379b52a53c1606c14d881c144bc3486bbc4151a27cef5ab0546d70f7869fa4343de46d17a87ab44ef26660c35261fa4f4f5434fd4dc8c7a9fa3f656858fd414f5459053d49d2d536971ea7ea0a26afd459053f536c18189aa7c22c4da7cd1246a98d89f93c144f91b43c938b89f43da2f57d841916ef26ab50e640cef4184593283428a8a92a2a5aaaccca8aaaa2b44ea27c3dbbc429333aa2d5a23c3d8e70f136459de750429cc539ec8f9aa7c96a56aa9090ead1132468ea8f9a83ea6e52835ac348ca4e23e6a1072b5492b4dc992d487a4ea708d4591d4ad53338690f4ac46441c9d3a9f81c15d6bf1fa12e609d5297a8973060a48c46b04b60fd37c1cc121a7ec8e7615b190de60c14f11fa1bc8756c8d162b47e9ea3f646a10852354e2468d6b8fd2a442a9ca11ae8d83c16363f44e91a4650f7ecc42fdea254a782b0448d1912e60ab5fa20c97305ea1af233060aa38187d4b444e329d0ea48a3446a8c4b4f64b60e41d1a4ac84c6448973074ea0c8da324b496c6498c3ce6898968a9b5a5c28653cfe327b25296c1d0627c46a6aad51bd5f6c7)))
(br 101
(br 130
(k 9 14 0xbb4044197680abc918579771948e12424fb4643054f237585da9c29e7b090bba3bee363acaf24ca320c315772327b090509b57657bee4e9f10922d823ad0f13224d6b27548bb1bc4c91617741404dea9578bb6b91b0a97595e0f3275d9f48b26e20c9393c253f2b0c147880c9d0f5397754c8790663578af15ea114657840abcc17e98a2bd526f24e3a21e8d98246c5ac9d0f318a9305268f21ca72024049da04de21e4347c87a9cc6af469273ac7ea8c469fa8b06f8d916a911b5491140546c513529893a9cc61bc8d22c4e632eb4991d31546c1093a3440b14a9418c5235460fa4a90650d1d1f31abd3f170a15c83dc451f5a83691ab50ce6f6088b06da3ad4a3b04939fa4f65e3daed0e0c650a22b508f26d6a45b043f4f626c37bf682bb6b862929505830f11136826ccf5360b5c18e824f65e2842545a5b1bea64f4a11bd02bb5389d4246b88db7a2c848a12044dd4d4ebb222c50fd5389aa82fd5091a26c9ba6ac5282fd23e9ba34dec14fc0c8da064f446a9e1e2826d13e87a342364f1d6091b1068dc644fa1ea923a4f86927d1d41c9d5ed1)
(br 90
(k 8 13 0x223030651d4591a632d12a42be822be42ef2026b8bb35c8d9094144453c860640435c91a0c77a0c85de02bc8512d72228f5488f08d5391e4999c4788957a0da33d041bbe121ae29d77033bd4229c4395e831debb08b8188b5d946d7908819533d099459524d888891dc1ccb23aa3ca7112af1ee57a0da3351ee6b9192a62e10b6b906458b2369533129a98b060649c8d10f6ba6c29cd74da2ca990885bdd0346c8591a53c3c4dc843390341ca5a2f5)
(k 9 14 0x8735ca329a8e91d3147ea3ac1a09a21fb4d18262cd62e9f0f53f606a704f9ae8b29c4ac5dfa3dd278e88ec5c759ee0c69181a9d8a4acef22ca712224ef524efd958fd9c88b1bc81244c18ec5d5e23a4fc5c19c8b6baec90a5624295bdd160a32b1fa66bbc66c86124d4f5282fd1022049145c762e42d173ad2726ea38ada9a69939ee4a48785b35a2af41c6484a461a33d1a34d14e27e2e849a3358c8a704a66ad745a12116224c7210c70353c657622c49d3e09ba3d1aeb0ce39c9da2c1029d0993c8d3e77aec8b831c9dde425174f94b3ac15ca731c9da249d093bca5a7293c5ca59d693b4632af8e88494e950de45bbc4592953c0c8189f1bc8357c5c14e4fc9c53c0d824acef45d5f370c14f94e49c81a9d77237ea84425174f9a2548831a343578af282a90244c68d53c0c90a124851115e838ba7d8a233172472111757a0c57a34819165486ba06795d92760846a2c53c0ca0860c0d3e46c5e334d7a92906357d044686fa0aa4458c11830b2ee829f08f608fa2ed16183411832953c0c183191433d4f860a3652206c1a0c5dfa1bc990a7469528b12631646234a131a7c9391a49c85a0d5ed103051b1b4986309ed2c45a34c6a71069f18293a1c5e3b0f09f4461e2230977854a7c4faee4246ceb14e4fc9c4faec2449f40696548875d88328e4eaf9a8a72ec7788cd3642106d1202ef203179e893a0c77aee6aaf6691708d9ac6c8bc3c53a1e43d3e11741d6d5e29d275dc85eafb)))
(br 93
(k 9 14 0x10982a54a927c27e0a8ea6c4b93e4667a6689f8ec7c8e88313e8ecae0b0712f9a99a8293f2bd524d5192a44726d3efb2a69e99a8e9234f878b150581a9c227199aa3a2a69b4d5197a844656f13d478bf44c8fa7ec152a16a78cd4539171914e78851d04fe2550f3c5414da162b4539b632f50fe29c954d8a78c895a089e9fc538fa36c64f7052624ae525046f1068b11b19d02a78c8378f6551358fa266722d1b788992a66f29c4f532539ec4ad1b9ed060afd818fd3d4a0c645048dcd5fa1f441a6499a268b8ebc441ad552d70a7938a74194d42d21217094b8a711283031a268229d2f212444d51649d4e84a859a4248b29ca69bca09ae4ed2753a0c81a5dfa26b1940449d420c7270d2a0cf54f215a8a70a3908a394844c842256a53c666acd01f6574d8c8d71be36fd0de20c99226999bc4c93f4ccdf473389fc4d1b09326cce519065a4b937ccdae44c54cdf1b1351bed25cccd4e51495c8485a273f08b56a9e8fa6a28d37334bc75e2194892428884190253225e23cd34498933689731ab4a094190a233d242425219e8812844b94f1912f4b86353c866a42420ca318c934b94f210a7909e219d4319a6b35f6ef)
(k 8 12 0x18c9328e96284b53ee7229c46a560ac10d113d68d2d0654820da2495452e15227ad18ea0e1e106d10d149a5ca912e54cd5f645c41aa60a1f69328c7d9a28ba0c8bc15e2c520a1ee8304e93cf6539df034153640447c4488cd48c9213c5119aa9c22290a2e063bc44cd636a3668879e227a45c9ec6d3e8b82c0c0a9a5a2c8bc6de222f0346dfa26a7ec6c205119e9fb0382a8d7214f1921e29e32fd14f0523214f1921e29e32fd0a78cc16069326a689fa345298e89529ca094e87bf41b54f0581a6c81a468e92e40e0a5aa8d82d7)))))))
(br 94
(br 133
(br 107
(br 130
(k 9 14 0x418579948124694a5d7eeb1234c90d2048f4b88152aec2be9654e364bdd654c41a94a992995c8e1e2474f1064bc7c48ca594c3e069b127a7893a0d5e15f4b48e5e1362d53a4cc8c68a02a587893a657eb3081ac481a75d648c48e5eeb14a2a73991c3c4a90f47d0643ceb273232964b034d90925c868e647ad426502a55d8eb17e5cc0c5fc6c94a463454b0f59a1c294730e7238d884a5c608a54e9724bce7271233c97f1b5988d93a84972b310684845a3e6ac1182a5151a7a1253e4b2381886c9c5fc948d97335172a521292c8dd69f123878a52643ca744e933275988124e91a64a55d8b9424b51024eafc2c327598e7171514c93e9cc35d6099949c4529414c93b2517e4c93e52a0c274995990945cdc5293ab981adc25d5e5d8978af9ba2d2513e2e53757c5dd647475ae44f95e61057d063a52a643c925436a241d5e7d23a23d4ad193868a9e7f23c93a32107198b94120e4a9f12759afe0622d17257410bf9b8a5a984e95f415cc948b9252829cc5ea62c4c19bc7449566758a98c32560ca61e26a1d64792abc60a3c92a744ae829a89a90fa09956675ae449d664752e20c8d609d73784a4c8b9a21579588f55e6a978485fc8c4795ea526a22d7eb38d91d2122132b49a5c4289d424d13992e4588b23a8499d265bacc50c42c5ca624b5345e0222caf68a942132ba4a73238793548c92893116839b9138babcbf24694a3a08552a6cbf929430e24a4c29b12342afe928bc3dd6ab)
(br 85
(k 9 14 0x17639c456b1b15e7592399c0444c89c651626f111de23e27195abdc4b95e1deeb22c449d6af688ef5d85797645a2489a5d1f09123998b31df238d8b5758b30bf75ccc9aa22b57bc34849a225c8f17e47a4c16675d4cefa0c44526132342842a9e8b236d1aa91712e5dc243ad5ed12667591323dee8b9a94f43c8d9df173454b1d123296365d8a55794d0a7d354b170bb9196622c26d526752d4e1e2465994a849313453a57c3c1ce4659c6dde17f2309ba49de256794f89d0f28522d7eb311e77a95ee2025d294b71df23236a5d04a984a9e4a5a1c3c7b95e48e3e2372323741778186932350c52d4e1e9b04ea7e462be6e2549b87849abc4a9e454d231034339a75ded109aa2d5250433917551e50a107232dc814eafdd7250f7a5857cd49894b3345c3dd315fc940c29f11657a24979ac248d9394d55ed19b8bb25c29916f7059c6cba9f0b38d9257bafc4b8426b7354494aafa088925c92925849a2b313147516848898b817d164acceb392a4c959314aeaa2ce4ab70ada0a5626d2b9283bd05018ba961efd)
(br 90
(k 9 13 0x13124f011274ba97090c1819ee84c644797e48def291d640d271324fc25673709f2fdd65d84fa32f712b03119a5a46ef4d89babcbf11143bbc9197e9ba329f59c6c47a1e23c834f89d5f84c9ec4cc8c3be36a55d88d91f8191187cc45b94152e8ec111b3dd03a583bcce47d4c809067787a9421e063de521dd0314aef27e37234d841abc41a7c2467320d3ed12a68192f2070f948778734fc8e369b081a2c94a0d324f91b4d85bc0d3abf758a52565fa6460a4e4acd184a7c3f97e12acd295ef2929226d2a4dcbf0e7231e53e4c90113ed152c6c4dd4b24f4d5068e40e46404d152a75672516625cad91fb6d2d379ca9226719486aa26c34a0c732cc9984b9a5668192e9a30519132166f740cd36d3366a1df191673788860a0f3308383aec26d830309f60a6e49d7eeb5b84f8ff1b26b0324e8d95781acc2aa368f91b97aec7797e4fbae470d)
(br 95
(k 9 13 0x3dd0311649937331377ba06d11ee999a31d0d18ebf44f88f4d89f5992743c83bdd262cd2312f4dd33b2a47498691d7ea1493a1e9989f2ce36246657584ebac49c9c27d671b689160b3938b38d9d681a64a3875add1620e8316f014d89741d27332664cd0681b461a09d13ab393a373104b995264dc99add1624da31d7ed5448d322a49927d0646ceb3dc849014cc0d363dc7f1377b8b984a5c19532688c2af498eb40c25ccb09132af09b24c974093732bdc6893e276854cc6d661d68d0f70cf0346d66811039891bada022cd03206939b9948f2969989f25e0675ae517350cd4990f46c3f89d45a4c4e96e4f8b10ca194da9d4990f4dc0e6254c4fbdc8d96f039185796e9916e21d069d0a1ae5069f0b74593ea99432de069b75842a7c408a3c6d0a9b15d52c84c0cca4255e1ee439266542a64419023ac834f829a86f708b25a4f03499035ba756725)
(k 9 14 0x266ef11b8ea1a4d61211b8ea1a7368a7c0734fc6e3a1deeb40e1a9b099c34fa27c408cb35435320b99793f3584a5c26b033dcaf4989abdd0309ab04b691bbd360a53050977aec2950799a12af26a2a4a54789b0f260a944e94ad1425de11e8b13a4266f254353f034190d1378689ba26f79aa2c3bc1951349cde6b094bc64498ef5b8b309723ea6934289b1265893629eb326d0a99346aa4dc598bb4992e4c43c95e814450668bbd4a0974d87925d66812124288d067599e52a17331476aa932524742e4cb31aaadc1374123a654589312b4de8298accf24a432a6444c5d06a57e88b24c3bd0949abc5794abb132204713453a2e499438992756e06699c7721cafa99943ba744acfe57ae526b314a254a5948af5c93a30481a944eace322bc4eacc52adda22bc77081529230cea5a9a749995b55d63918b730933888c148c33a96a61eceb48cef294da0e4b0f)))))
(br 117
(br 95
(k 9 14 0x23e83c848391f41e8f1126e50c78ad4d1090a65e284a0e8e1565cc443bd56235729bc255a2acb90d18fbc53e2ac84916b92662663e2d64ef127e4597284cde033513749eaa1544fb366a4de8a2aa9b1e2aa9564dd16ad2aa9ac049395583a0e6627ca390749eaa836889b28c919de9f1e21e35551e4e94a4628b4755622834056b0d1365554626ca34a4ca19477cccd18692714747788a328a298d151d1c54b150211129a6c4b8997881961a9954a0c52cf118a974cacc4366e7b9378493768a8cae3dc7b9359bc249b88d0ee33a74a3a3b4556424d11415155542c44346aaa4a1a344694e90934556a2c8c3461a559e3354f8a926c40a8c4d8f1137519968a1233dccaa362a645499a7890f4fcf14da2ca2a6f095bc742acb328e6e26f09918832033520228c839bd064e2d65bc3e5229255a0484c8c5054940a0278ade3b051359ba4e2cc345ee9b1dea31378489d424a0d15de83a383bd474749c51bdc51dde9b8a5a6eb328dee5726e51d37779eeab1417b89b77a4eb78e82051610287598814a50699019e867729a06215034585f19cb75986726e5726266a128741a74a99414094354e222751b2e553a392350dee1029d5ba6e1e1534396e9b15346e8215c655aa6441883439415ba7443d2f43a4e10659a644094d91a74a39b9415b8dc41484ad5414c9375454d5053a4d09ba4e85518b72a677d1d362bc93c351b4c83bd0354d0f2314787a5e93c449b936b74ed56024bc84bbc41943559730f21e2e65eb709d0ee33a15662154621ea29469d41d1c2156651bdc5c8834ec9d3f25)
(k 9 15 0x1e24bc7c27e0a25e8f9e49f78c1c4b9093b83bc441de4aab4356a0f27725c156793bc961e15a33a65073449f1369989aa556a475a27723e4ce3a4ccf29778bbc4165e287058787f2d42ac524ca294f255a1e4b0f7b84d61af141455bdc24f0d7889cc5e0b0720a50c5ca37730794e9568926c1e4834e956d192c3d3e23b094940c2751fc9f8d845c61569fc978e88d90e4fa164b411262ad3e4dd434b83ca249b92c3c8e856c762ef114130501237119a84fc6e1a2222033743d124da1e4ab577acc8f8d1474205364e5a32577834546ef1467721245cef929a2839b90940480888c7d29a5c349c8f747c3b906efa5880acc4e956499a2839bc956a46c4d9a32947d431062b527370438a53bad56650cb94a4779a33741c961e2528bbbc9b8b541c7c20e3e68828d07358bc3445cca3bd1f4d877d1447cf2a55693523e77a95a31d7893728e2266eb30ce418a389c5c5d849cde362ec99a0e5209f45d063a4745866e4b907398bc1e0aaf105448809dd72434ab23af156886bc42eca39f973058388bc34469234252e4255624c4993a50512ab92b140e68d25cab3c63aad7789f1de9ba0a26490aa69b9dc8992c3c7788b2644c9171d8793f3bcad27c1de0b0f3cbc41df0f328ef6288b23a9926f0982a5c8e83fa7484a2e7e2869bc7429687258791d0449cd3b2577aad66494b513f231337896a4bc1c5a9e248c20577294960b2f0af928a5c956a475e247486ccc86ad42ac9d5ac9646ef1de8294313aef109a99deb592c3d36b7))
(br 119
(br 93
(k 8 13 0x895bc248994a0ef1b4359a12f3511b9a8b792d2e12b5102478af1023bc2526424772b860d14295832534492a8b095b89323c59a0e9f111a2a1ab75a8494ee5bc25564750d22666ad44be6a8ec252f190b79887714a608a1a2556b7848a52ac948a53c8a5559dc4494a4fca594889294f229556b71564fd4f4ce52978ec3c92a1e0893b88f2ad2f35182338a53bc9612fb147345455793f15e51ccf452d499528af8692943416cfb20cce14a953b89b4bcd59a12e9b1362cc9b25e6a2b49b52a641d52e529f426e7e98b463af1)
(k 9 14 0x2d4f12aaa291323291a6d6b0d0af25de25544bb161e48caa9070f13a57bc4078d14ea619991984a5d3610d46ccc4ba1268c642653668bc5460e641a942955ed111226e8ca82735293714a3ad052f0955c7420509519098183cc2460a529b8785155e8914aa310d41886a0e9640cf791a1e9b5a84da13030e64d8445369d8e841936535127384c3c30536f711952d01848a1c261eaf55c94206b92bd5607f25d0f090f7428f743cf140cfe23a854d495a3b454bae42784f93a5b878fe27dee43c5b96b334bb3415b457b88db351221e999ed2e4754583abd264947b91d83abc91a52a288525e6a0975068a7890a7d4263ab91e25b91920cf14268e4251b4f84e903258082bcf73320f1b8eb35464a44ce8e40c80ccd094b894cac9f7bcd44c92f48d6a3348cd1d0199c344291923741a29e23dd1b1eef14c8338a37b96f3f26697849a31d13187857ccc4e8cf0fa389d40c4ea8d6e28ca09a28923b237bc9536bf14b4fc8cabc22280a94cd5ac0c16b198999af709f5ac6c5a92e2d4e68982d6034b8b85fab6362369f0e621c8f19e065788351d1e33099a91326a7ba3717236a2a264059ab5868bf2bc2fe970114a17e834059a84c0c19ab59c89b2acbf80c6c84857c4457d068a9cbdca784ed2d362bd31668399e4112809ce9b372224dd1b339112dce73184c3e4a2fc5fbdc668ab4d89b30c3c3c5ee2e44990247abc78a944096e3c4ab529ce1e24cf12fc52aae371712e788f18d89b1e2af1367387a643dc7325d561ccbf9b8a51e45bd2415a44d04e7374961e1cca30e64ba04b18cc263ab3))
(k 8 13 0xce9b13a932cc808cd598cd26a82ae526970cd13349ae52e4fd0e4fccd8b8cd83892ae50987a2c8790f8b92b93a0e4054b24b0f1012b50e49c9d66af1473d8cd13eb94b8b9202cd8b8b93360e204568cd2e602931355ca7e4ea309328c9f928215570f1569f252869e2459193c4e21665151b91d042ce1b1192c753628ab3071a2a4d0f1460cb451652549845a248126a4464a9959c7447484916448f14cd149ba333559878d1526ad57888a3b451573521a8e92956e8a9a97c10a9f598b3559454d49ad352737049c452b8c89315678cae6a13745c4459bc63a711365995624620567418e8ab2569b24e1e13a55d0491c444eb453f2566841d0b0d0ab24d0b1d1334d89f518f1504fb49849c7451926854b88ea8c9b22e474509f4dc9572f7))))
(br 130
(br 117
(br 95
(k 9 15 0x3c481116a91722a4f1839ae9b21e4ce0243d635ca5c2a49d9390704e94e73a99672780859c6d036b8b12129d24ea9094d4ce681a9e1e153398b159d1ca0a128105ad6cb6c96a681c4446e66154b5a9887a7e93a051b59c04a18e626c84a5d66d797a1c4d883147019388b0b141a7445aa492a12a3151469628e93f80a9e6e2749b6b89ba342a64a8495150d4f0f35c49c8dac927544a9c6d3f34c0499a12879096bac50e26ca920258d72971094b87f54845a129fd0d5153c3c539f72716a0e6b54d9094bb5cf7230772ce8e8188d2c4849631d24a99c06461254e92542d1d236b93b4dc96d0d230a94281850f474dc944284da06930923a9289d28685a9a0691a9e1eab0bbc3c598e72f23688c1c1ce36565114e92521c9eb646c2cd038889d0e27312eb991cbc46d5278c1c869e2234e623572264468e2b53ec37c953b273589dc3c275062a67139c9c1cca9a189d93c8d4e274518e68d12748ea214e92c3c3896641947274e885234b328cfb15242c963755107418715984ec9d473f09d2e6229192d3ee0e24a9d434f18790d2b6f12e45850d4c96a929f69d9398e8e9f25299a1a8e84eacc5a93ea3166a1a670d9383b87d204e6319e2868f19fd0c42502448974cace1e2748126e9721ea924a406670d24e13f2554cfe462469998c4bacc96a1e16a9d9384ed1e12999ce56212a09fc4ac9b94a5e2e52b4de830f0993fb5c53a7e06b7)
(br 107
(k 9 15 0x2ed573f2bc919478da7c4266e8d9732f12e3796653860c744ed043293a5cac4434b9274de8bc3c13a5c9bd672f4983cad4928955ac6cb94fc9c2650e11699274de41c83c3d2f4991722e97a4d5e4d4498df1d5389fa1f435592750c930aba1a242cc930f273a3cac8bc1d3e7114e5992743d0713a8e92740d2b588f683d1d260f6a79184e8e61724ea0d5e4754112ab1599bc5ca3a2a31358a4e2e4ac919734322f072464ed2337c6d3e7f22620e2e257412270921a44e73174984e9728312a5c9433b9cc83a4d3e2bc878af8ba4d5643d2326a48e7b17106499568953a344950728f1b4f8af2733f0ce3786f539270f5586f21a8da7c55a1227c4293aab92cfc5d892a72a1a929ea1c9e9bd4f0f918849bc3d92624b5337a7416da9aec928e69387ca51b97a6c4d86f5384d91653a054a2cc651cc95902399bd325a85aa6ca7468650fe7308b59a9457a4c4f4f2468b5c3ce6a79b893a7ea714e4d9331d0f22467d5aa7c4c9364994e8d8690929c1be469b16f3bacc91a1e7314e898e649897a828e9bd67270a72067a44c44cdd25a0c0d3a24c43ce627e0637a2c9d14e1cc714e89357a357245c2ee262ee473f093246a72ce7a4d9232831d44c3d56b7)
(br 91
(k 9 14 0x127370e280a741cd1a2a5164bc3cc3d26b91014ae6e788be25f0120225e46a2c93879dd73130ee819132ec8ea8e7e0e7434f81033f9b87f1e46f609e31d27e2e247431169b9571309fad93f40e873d11d5591d86849c766e8987a9c4b9e29f9762ee064945ca8b23959012ee26172475e24951d86d0c27ef14351a3c4c222d722acef1310d5d9272b87a6c404de4ae2e2248ba86495179bcf49bcae1e12e4c9126f137b786f6087f78c5c50d134dd714089b6095d45de30f8e84e9730f0814054a4c88123a95b05014e9bc889454750940895a057280a5e5e24e13a5ccf62e09a731618bae656790de86a253eb313a1671db589d2e53711d3789f3cacc2a5274e86f43d724bde29bc4e829992d2ec2e65a167413c6530f16613a6f53c769226649cdc9d25225d3a9b07f3792eb31160feb337a66b99584fa528ea9c3d93eb54ce1a2cc4e66e60c742e52659a7e2f07)
(k 9 14 0x23b1709333a032f25ebb055d04f284850e3aab1112d6a6848b949cbc62c5d670f1e24da0e25e9b25697c9c1c49b4c89b1c56b431124acd649886a2414a89adcf45286f5ccacff1716a236b54d8b92d4fb93c1d669f06f1fe728e91b1fd3e0de2ee7f3b45c54e4e9f838549ec1ee468727c14d8aab10e4f88727ca1a7a44aacfe1264f99c27ea70793819d4346d033d41d8ab387a9c51c934ad06224831de2624c1dd564f8ab2051b434c61294e5567789d1d36067a9a3a2ee5e932869f598935396715246c3c87a3a95b14628f12eca93150f3b0a3c3cc53d8629ec62a4cce25c7d99462bc5772f0f12e6827da7e0e3141e2c559c3c4e5464e4fb29d26102449bc972728ea0e95bc566670a9a0962435374689bac50f0c2549e32b26e4de822d737468b958ce40cb392266e869e31d378c11fc5ad399ba268d13989972b126e869e31d4986728cfb0b12366a928b19ca3b1355a0c7da0e3c48693a5c9e27f59a7e2eaf))))
(br 107
(br 129
(k 9 13 0x232bb0a78ca4a9b09b344f6a50a72957620c46e9e6f43d36c1111949722fe36b317219c1bcceb110d274de7b59853c3c8f07b5292b87a1a6f608b10de3f9ec2a2849ee4e95da40f641c64de29cd14251ec1a3a4c18252c7d3626f1946d1647c8fa6c2fcac545671ba38b92360e31b445173f1721c53a16c7f8dacc9282890a4ea963226c53a4a6d8db06769f0c1538b9112529831b0e28f4f85054e5893ec14983f8de24e87412c49f17e3793f1b59c5c27c9d3f8892049d2e54e275365d837d2cbb2525c9ec5ca7d4a11240a2c9b972792741bd3a7b13a9f5984ed7c831124d88f528939bd3a7b21a4ea7c345094991f4da3582b70551c47f3d837a9c7f147388fe9f8d89f5b91f2128325286a3e9507b13e732767a47e6a13f3b8c90d2756ea70de5f8811cc418811c4de9d31d4e544fe27b518fc953624b5919d1b02248a9ba9899589bc528c7495322d4d14a94e7b2dd7723)
(k 9 14 0x4ba4c2b329498932aea70f12a5c91712f9b8338b137a54ac9c47eae6a6931faab0a53fade1eb324e2869b2dc2d652494b5869fc52c5baa25a8f2733d90d16e9d2e4b6a7878a7234344d25891b571a28487321297a99628ed0c4753ab75582de5ad121a25aa1d4c264df0d93929434c72a2609bd360d1545330d2ad6f0f5dc8c0fda9c3d0e15187a1e4615ba9917a1a24a1a941c69245ca72ee87235588728e9f48c4393ebf06b5792b3f9166f22207f8ba1caba18379cc8548c37cbc919fc37aed364bc37c5c117a0d6d026894eab7ec3d671b0b79f857cf72746cfe22c68a9c7f25e83a4c2e516b78794b49c539ec41d2f1ee4e93579230939589345cbd2e2141135b878428e28711f1710ea996e8ba9e7e8b31c8f868a348cc24504c268bf67e2049348c958c268bf61e970b72962e2946893584a2497a3abd562652f11e436f21547f04c994812acbd667b236638c73091b8891b8c9fa8721e0f6b3424fda3863bf65e9327e224a57eaac3d86f97a5229c99868a521e21e7e8955add7713))
(k 8 11 0x257090bb5397e5c8a724a8fc25372308f29c27e6e8fa56838490f42536c11258495e41c975c88d89d24a539ce4f0914640d2791a0e1f52eb94f812697998a39fae449973278088090143c5c849094b88fa8e9b60aac5c85c8b92fcfc84c7d0625ab91463dc9e02136692c57723051c7cc123f075791f49c8ba4e9723e88c1c8d8b196a8a4b64f235c9271b447ea69709b4ab04538c14a8fa2ed372384a7d8efb)))
(br 139
(br 117
(k 9 16 0x4bc58a3aa716a46cb97d8d14ade29f14e4b8fb37833a9e1e2d42e64afb16a4d52af14fc9c3de6a13f2542492a1af78787bc948dcd556254a512b4fcd5e27f12f96884cb61e8e9394748ec3d4e43cfb24a504feab7bb1489a524452a6291d0731fd5a282858ea731b558968aba08428f238c35074fd1c3061b395a91b13e4bcb42253f257d81ccf24b94c969378e953928a9996526723a869414a64a13a529bc8728258a4c52a7e7b1b8788690d8e9948eab496c1de2ef12a24c9577868c2449c1d8a2131f44c4a909418a33463aef5592b20e5390741a349289f18258ce61aef5a95b18a8324a504f762acc21a92a7d66444b149bbe1e1de62cb495cd4156617795252c41926c52a61e3bcc52a657257d89cbbc5190628cde558469c4812e526c5094a4e57354744e5de20cef5a8a728c4facc68946839ac35e2af039906a7127378529bddeb321219dde9387877c3441abc38821d8288c35deb3083a0c215deb348e1a9f5a8adc6c27caf9a89bc6ddf0955b5c888b3212ab3c63a07384cb4458ef27ce70d039a250f27e1aa75a90912b3bc30ace130f20e2e477aae1278cb48384bace1e26f0955c758a35c14d5b39a9c0ff4b7ba06b321e4f9aeb51de21ea714b59bde82282f78eaae4ab7)
(br 107
(k 8 13 0x27d4b250c146cd450d197e8b192c3c92a6abf16e0a54793b2511f354f88d0651be4ab78793523246c8f9a91b0fa8f9ea7c47860d2e4ab75a880ad4fd0db2511a4fcd57e8b15e1bc9f8185ba770316954d5b21e362dca0a4c544b7ab74137c6dfa1255bd0606798791b08b46e6a16e9d46e4b035f90f10177c6c4d637032064d41cd3252bbe368702147f9ebbe3626b1b81a7d6ab31524684eadca92364623d3f0a99ab1c2366a52abe265051d2942de825051d8dacc17cb710a52a3e7e4d4a55789acfd8f137e829e470f085598baa6a8ea243f501b78a787acce657c6ddeab)
(k 9 14 0xb924acd80c0c27c8d668af44aac4751b57895a369326a2dd3a4050aab10a5ba7d9ab315a24e1e494558b378cd60224ca3147231b45784f9b5234594624d2f355c84ba4c4d5ee8d9cca31572b092d2c8549c3c5a9fa10afd2a55392c059afb011aad2fc4e4619aa70cd91afc2bd1260c4d56334788cd8c9015fcd5250893051e43c66c654e89a0e4950f12566c057e9311329cbf848a712591afd9aab81913146cd49c66c6409741d3ea35ca26c50608d2406b2af252b93352a14641abc4fa52b962bf42bd062c5015186d2250e112af14e4ab355617eb94fc94153418088fa5c89568831015586941a255e2b425d5a832464ba8c9192325d462b5069f5c8a312b2b66cd5f6c723a0fe57c1e3643c97c9c1ce631b172405264fa8df608e9ccaf8da252321e5c84bd2c9c95a8ebde26b755855c3c4fc9c9d87f25e9643cf755ae427e762dc1fde29fa5b34938a32bcf79c8ab568f78ec4ca592d7b84b5e25ca7c949e2ad24a2e4f19ac064e1254b59a24e824953e6725a928f124b4166a3e1efb10a5f96a4f61e4f410a4aa7d573539843c9f9690f9eb15355c93d4d48793d80c954a4e45fc050f0c29c93578a4c2956a4d50f3ca7d5e0a72944f54e6f24e830f16a4953da0c04424fda0a024b53578a7d9a24c24d9abf14af1172112731fd4aab8ec6d66ef)))
(br 117
(br 91
(k 8 12 0x78c750d0f18ea1a65574434f18ea64a72268390977889bdc97c1cef3281fd5b133bd5641de21029d2644cab44c9073be3a6520e434a3c1e66755fd1413d539e61e0a1a9e1e425df1d55853c75e2a516654d4e13a4993eb335ca75c84dbdc8984dc7646ef166539432cca9bbd120531e8ca9d4dc3d5622c89264808879e46581a744c8794e8b40ff0f27e064749f7bd2c2072f45871224814ea6c2e4fa4093a274f3095fc9427e1a558bb35c93a469f08944d2392bbc9489faa70992c3d4e48c48e024fbdc5d93e4babf0724a9590d49646ef077aae5a2ac50e0684d4e4b0f28a3be5a10f389cc878e29d92cbd365147b8e277a032d25249cf70e63cc24388ea3cc0d3b2509b7783e9e53e2260224f016bc357eb5)
(br 85
(k 9 13 0xf12befb23a4fe0242423546fba3afc4696aa0a464fe024d5f64353578a9c7d94a5a84dad42d68709097a3bee5a286a70a553c263a29d1d2869f1f7470574754e54851df6aca3abf2bd375392c3c8d8a0c6c50d0a5d92554c8e7e1355367f418f8968a90ae9b92d4e1e21e89cb491c9411aaf89cd612d714e14f3d25a9513d6bad51a17f3344d2327a1133dad61b5f4d8fb2d42469b6b9235fc95522cc56d2540666bf236d71015f93efb1f71f0fe404a0b5d5f139abdc515235a851e8a176fb9fa97131f613f6378c7c504fb428849f6854f9ae29de31b9a86bc4c43deea3bec51df6d12964b90f5dad65a43d1f2460e71b48e762a63d9538dcf5552961ea73463a1766bc4ca18a652d43ac8851e54a12a73226130f0f27b95e15e54a24398f2530d73c9577ba14af41079539017b83c95f536b83c93b5528b414b496a82afa39ec5f9a22242075743cf27ba14821431eea70f84a7c878f791c764aef)
(br 79
(k 8 14 0x4ac1c2ecb397bbc43484a4ab96bc8c24a79598b38d81e64ab35cc3c7b9de2ce3625ab34e8794d5250f2b35cbec2cdde24e2873543d9ab326a9693d91b5e3634438acd3a49d1f0b37b85997671839272edde24e57d36cd6bcb446daf2386ad47da4e4263e26c717b8969474bcf2fb14797c24f77781c4ef3ea8cb315c212858e842c75de10aa724e9da5e4eedeef9a9ce36147aa9352ba1448d0342a9c7bb4429c42891d1cf2efa28851d479668a73bcfab5127819474b5de5cd3b7bc961a1df3d0a78e8fb344eb55152778e20e277b44eb4507340cf21cce2b52062a69910a71939520f28521c54cf27377c953a4d43c8fb255cafc838ef41d2a23f235389a9471f23e95bbd0757846e7aef27b0759828eef173357d9d48e8ef9e92f2b653c9d1fa28a73ee6a8512f47e8a6690d3ead57ef1)
(k 9 13 0x78a1ea704b9fc86a3486a4aef53842a3468a129721ab54db5c9389b6b9f64fcd749e0227ab55144d953257b90d25b551f745085538f754c95debf12d4b9f6789354956a1de975d8aaa4b0f226f115a80a26fb1014d90f25daeb55784ce0e6ba2c5aa46991451f7355c9de9716a405093bce616a7310ab93c4ce4b91d554b583901495ae9b5fcbc17d1f6b95e24ea0acdde08359bbde204ea0d5247de2af7d8b31762c5672d8785aa9c868cd4266a8d28a92d045a90a4066a4e8732027b5490143d4f531ae3c52796878d1c83a4f5535e1ab15f90d43c4d94e1deb52ee5a54e4a2344bbbe1ad716a96a8a404ef8689b14e4ebbc35ea6a992afe4626a96a5c48e36b515aaf06326d2e1cd6a16b0778aec0efa99073be8b2d4b8972370f5a87ba6c1cd6a4bbbdf6b325a3ec752d6aa2b68a1ccad35d019a840e52809ae992029d92afe5e871ae3dc78c1d5e106af29c5995ef13ec2ee5a4b4af2cca7788672edf74777877a0eaf29c5cb5c1e27777892bbd5e15596896bbe7a3be4b531f71b59d1e1e1f64bbbc3bdf63bd6a4047b97cb9155515f65abbd2eb32268395526d254d5f6af1355c92587b5e5e93))))
(br 107
(k 9 13 0x16a25d0949dde2bc9749e0e2dc9490929d7323878778f64dc8dee21cbf0cd7b8cd4389392d4d47966bdd3eb58dacc839071535b8c791c3d0612d77cbc434c783c8d2e25a8f4350f05bc4d1e48e1b0721aef5aaec4595e4fd0d8d85a9173f9682e65b5346c4b525a9c8e1e48d0f27e878892565a89c24429350e657ad512528a72d566224a52ce76476471b779534cc8e9339aa94429163356ab31353bc449de47cb6b62831d4b44651f354967f1316a22677ad65a4f4a58e8a8a144faa43dbbe4b237baac29d061de47a0c2ed1f5f167375a85aa6e1e2a45aa2458acd7e0a7295068f24aef43c59a0ebf49859a6b1b11b9d91b26a8f45cdc45a361267ba14b511e5ca2e76bf021676835393545845a3c38a7b1b0fb0d5a82149b9fa3cc792c653e0a794a6eb508b1764dcfd6b0d13e5dc9b8790915387a6d6a5fc956e26c9f2944dad41ec9f2367a2352a29cd1aa91b2dc8da7c4ed3da7a7e7b5ac343d93e31d762dc7b27c4f96ebf21ab54dc964703)
(br 119
(k 9 14 0x4192f1340d0e23aa2a9d2591a6c21cb91e287a6e069310336883448f625a28e7ba2a6cb991bec1ee462e441e769792f4991b424f74fa6e061039793e18e7bcb6469b21e2bd1240d0f9892e937dafc52cf1638835785acb52e28e830f7969e31d51884ced2b24a849ec424a32fc43cae4fad64a9b81adc0f698c3ce651854ce6898d9318187ba6c53ae64620cad08da5afb4966248d1b8ea6c4fdf6af125474c2818e61847340cf643d1d4ad2f09639093dc84a1a07b4ea6d09153398f2a592c0c9287bc952da09132e51a43cf78ec8d6eab25a4b612475e22b455c75ee3c44754e2956b270f1529730f23a4754e26d6a4764af791851dee9faac4c96a9b141558f14c92f27d6aa51237887921556b917e55a8f098189f15ebf1ef0f10f78843d0ab929556a70852b67a8e91d5f8428ab62cf61f09052a135b15e52a133d4fad63646d0f25e972065725a4ed2f81a369313e46e024961ea7024e133507b2c69f4ee6a6781896a3c6787d1c12696ab62651d250733a95b2f84bddf6b308398f0f14183bc49388f83ad48188f4356a40d1378a1e2130f7dd1c5a9f62d4a54bcbd2625c8d94a1cd1b84ad496a365792f0b339d1c9784bec4ed5e8ebc53e11396a5c5295384a070f14af120652847cb62684ad56e16ea3a244b8c5448974aabc2268e4b96e24b411123c9ed1d53a9556bb)
(k 9 14 0x12598a6c5149f49646b910f4d8ab27d7e23c5160e8321e9b13ebf4c843d565fcc50709fa2a4b2353b349293e919354957f0914741ce28090f5390f92897a7e87a9c4ae5b075155e26aa713e87c96125550f51c87a5d0710e8193f43cf640e472512f11651cfcf612642cbd2f355c93f24659c6c92cac5a9034fe4b0115614e969ec935aa4b0f6689f9b48fa1e7b18a08b314da242ee7e4057e4963e27e5157e8fae42fe8e53b34f72323e18a5f9f93512ec51354698a738489292598c3c12f2d4966225e133f4d8890a944cfd5e2464bd0491a6a8d2024961e7b66aac8da4a1774796945578a3cd4928614aa6c1448992a5ac58489fa46a292a4fd8b472622a67e40e472527e1473f8f9314fe8f355ca7d8efb11346856a3b1378889a243354e8984fc953723558ad43c8f9012f8f7230954957284a7c494af21ecd3d89b2bc9aa4b0944aadf615e2ac9f66acc83859b34b9a3909202a9b348910f66acd5626a92c253efb05c99b714f892b36030304fc96123ec4fc95722ccab12587a027b28a2ae4a9f6684dacc10aa749536ab8ec8d7ef7)))))))
(br 91
(br 130
(br 117
(br 134
(k 9 16 0x81176a115e45ac44acde53a0e1dc9fa2c9fa4e816b89fa86a3c942e4baa787933091bc67ed70d353c1c304f19f865cf66717137b89821dd3d78c3c4c8b64b88f5098214e8f69840a9d7e28c6b97e2b68153b4c408f205e812faccdf278e8494deb323b1723b070809e2819dcb928e6e2ce4ebf0bf93b5e1625a95c3c5fc9c0f237acc0de819db4e4e2649391646a727e9585b34c959be4e1dd2b87851d3b939bd7f250b320582658a5a7ed7276a7102cb69c5d3e27a5cc3c40d1149d7e9911e4ae0e17275116915fccc27aa4c7444da69159893b4c698deb36b93d49d960eb495cc5d629d0bf9b86b8ee938790f48ca340c9b87727e4e3c5014a55187b2d32206d741c899a64f64634c9d1dc8b40e530f13f2a8f213e81b2ca34e854cfcb5a967727da7275387322c538771a72b478d33049d2457f270ea116bf48c1e6627cb913e8f2564751353b4c29d626093d22669ce572d7054a4d1e35d5e544b18788b1724324cd34fb2e2e8d036aed2b4797e8389b6b84495454512f51167d87893a3c93afc9381c4aa4dd64ef0f3a82fe2260cad011e21365fa2cac9de0260c3c44c6b3b8a745b5d1a26c5da3c78a02bf182d785843cd74e9f423e7e43da6a90bf95824e067d87a2d6209369a3c95a469b0d350e4ea707360c1c4c91a405253a839ac4fabf12742da62347d91b5d3eb5)
(br 139
(k 9 16 0x42d8a91049a051ad711a65a7c127adc644f95b8ecf437c95664cd1d8384ed4f195245994e24ea769cf4a5840accde13e91166c169c95ae0b19e94192c3c928d397b5c8c8d3928b19ea7d962cc96c1d1311a58a5f2b0fe27a6b1dc6f408e61fc6f27a8193a06d71662ce921ae40a32d348d4e34c970b19e8f58cc9c1f67b0365a7ec29d0818e90f42c9f94a27a81112c162c756623456e7f1d8988ea9439a748d6baac13a4f54a8f4588d27a46a3c4ea9d0240c479cd660735a95b529094cd0f4ed045293a275431d0b530845a94b521e9d9eac437a1e4793357a359612236a341568d3088d2bca56086523d228b0e260922b3122a48979c90f4e6821844e9de161accb0c31327a3ba4c8a92eb38e8931649146a058b371ae2744eacc46a262625ed7838751670f20e89cbc8390fa093744e730b20e89a358af107f22c37a0445ac4378f29f9e8b085da0a16816288aa2d0b27c2061620682c53e8450b32e90f35e9243d532f14992c2c0b2479bce625d16b125683a7a25af1a48de4ba7d3a4ac9f1164fcf44dc57cad164ad3f5d13e20e95d0499d346bcf49594d83a7b394596427d966b92d8989143cd79b86b1cc26f5d8991e939593927c9ca2c4f9ce0e811074ae9a122d39eaa51ab9)
(br 129
(k 9 15 0x14e32cd737a043c8a5979624fad45391e2acf13b8d743d4127c65cbe7a2fcab1965fbc46593395a3c4f88f3ccf56a224a526481629742270f4d966479256b94e2168f29c58b2e6e24a9b29de24dc5d85dc9d0f276d73d93e35d3785a3c4be7a4584be26bb9fbc56a17e08b47a966f0b048bc4814d84f4779b9bcf152cbd8a6d0b19392b44e5e44cbf13e5db2c5397e65c9e8a43c5f9972f08b5a98a7b17e6bc2c21e8b6588b5fac65232d4118a451af0b11e3f9161cd7eb19b8d7102c55c9f42fe862bab99589f4ad965762644ca70e6bf0a73693d548f2cb938cb24f431732b1e226c7794c4e1e1ea85c9c574a736ca4b9123116b99e92989bc5ae102548db4117f3312b5f86d6bc2432cbf29cce60a12424b5244c13b8849cc93368a732c53b5c8ca1e6ba56bf45d766e8d216958599252224cd557e89a445f89ec452565a7c495264942fe235d13db08bfa2c24ff2b978cb10b2651e5396611a732cd7e910fe478de5fcac29d7e29d969f93878ad491a9c9ea571122693a57412822e477a483f94e85afe6e1323e9275d958cb5049b97e65ad4a0a9e7b291965f8cb3d93e1965dd7e7f978bf85c961e4fd0f081a0c9c27d4f230a79389342e6f1910f42ed62068206fafc4c3d91a1b5630f42ebb2913f43cf64f93717f2785c95ae9d)
(k 9 14 0x2268f29c8ea1e3c478a3c4eae6264bd0b4748ea9c4be8299ae60ed326e3c56a24e91ae428e3a8ca47374684594f1d4953311692c8c27d0193a468c8479163ed6e3a92b4d3abf04249d5fc2e6e2126d2746285ca5d3b139792928b1d25a949458ea760e2bb2925e85c941099daac8f69c741e240a2d4a4c836a2c78c950948b142a473b795d9b8a3a5e5a0e678a97419481cd162e4f537d74b7c265e42ca3a16732a4f192a761e12736a7a29c89d748ca0f418e9113c64ad325a29d414263a92885ca487a171d495e2077a0c7487c955244d370bf3b8de2b71d4051e5753e990449bed61746fa088cb4d3ea70adda4a3d063a2646d3c53f2593a7483a1e939292e487a4e9d978c12049294e84a4487d7455ce41bd3a47903278e89d22c94848d763a992328ec2616c59facc24da642456c9369c9d3a07d399a6a520e47ad428ed393a768a0f23e9274e98c46884d1d234e9cc4251a935c88b11e50509494b93fb4c408815c93d12260a1294ac35d978529094ccde3ac51093f884c3ce64bd0f4252e1fd4714724eba994964e9d59899a34a0a7423d32458b1505a65a8af15e93b2cbf28280962d33e834c99afe4f414ed14235161fd0f4e95e4fc46a2c91a669d5fcdd532b))))
(br 107
(br 129
(k 9 14 0x284868e64a50d3dac445858c8cc19482ecf43d962257154f9f44fa166d478264895dcfc8b08b162bb9f9b5e223e939ed231364f87d1b5633f3061ab508b2053e28ccb588b322e164f440bf4459a20fb4140941479ec4085d99cfa574dab1093a6e6dae92b1ddfb0b948791a67d2824fa168b5c89289b5893e6d23e92bf5e2a5060ad499948a55c8992d5e22661a3045a9828f2e4f14353e146a121253ae426d4ea5212c140884a6c1e56acb13d788a7868a794b4cda11f78a94a71829311f3d93f1e4c19da8c3061a788a8c8c8f94f3f306529b688a50a59b9732b12b4de1e60a2a294a79fca5168d1374595910b9bc25962570f07d425972713db78da4f9a71f3d89ec951f4ac46962cb12b878379a67b26e3f775292b28c9b11236a2c458b51f5a67b9f8958a72d8f6d326c3f93616a53c3d1f3d85396d3ecb9183db4c9326c498a769a7c811258b893afa168b1422172529da6494a74d89ea7c8d42d166d608992566f11665a044f50289ab25be125c9148493f43d4e43d6f379ec9d9960b25b849321ec5b538296772737a7c9d9962fe124c8939fcdeb121e43cee5c86f0675f8de9993c2d669d)
(k 9 14 0x12b16a146b568aec689762e5491162948d788a524d731708b4688b23a5cc5d3a5ac3411b2d869e2d1a59494a50d1025989ca9516b995b4c0e69d1724e94a8b6582c67a8148d2b6981dd3a559772314e6088d5a89da2c2262e3e837ced4e814e91729cb527562d38688d11ab507895686c8d6abb12b528a786846ad4a555b4da229c3d9a69117269a568b1a64de567f22e22e760b986939a49bda643517162424f6659fc2acde5250d3da9e462824246f589fc9395a75670f1461568d0ab78a75a62bcd31a6558d378cfd162bca314ed31828b1464fd16112a711fa5a7245e7e771821824f112f19fa2da69d0f64bd12608d32ecc10b1699773f3bad61a14e49cf14cb4ca5a1e454f19fa2c1568b9f87f1be4e1fc78a2e1e52c9f95b87ce43f8459de7ef10de3dc9da69d59851bc4ab0a38aa4e22e6e5586991651c75e2a51164dd1f0ada3f2d86cfd4612d4fe970d21e9faac8fa7e52bc5a68d68c4c2e5269389d6988b172938b9a4b4c9583bd7450cee11677a5a721dcb939d261e43c6f34cbf93a7566424b1c5430457ae49d49839a756727041a955613ac149852ae51622c3f91639a75670f040c541fd02293154e516a55c897a4b4b43c1fd6620e7740ce44953e1024c9dc409bd67274eb4e2e4dcfd25252c5422d4a468b39b87d0d3aea94919a68d94c3c2ce6e1675d94c9da20d16095e2bc9f69a344fad416cbf498bf0e66f59859cec3b8c12253e1bd673969a761b0b))
(br 105
(br 129
(k 8 13 0x2fca7132216bf2ce4a53a749ea5e9588fa0c95acca712b8888fa649ea32a7408a75893d515a2cb93a949e93a27b27658c127a9da357e2763e14a7d21e8b95ae42663e47d274795649d2f25ecb25f2b0ab53906479731f5285253d5c95641c7c5251e419732b46c244965e42e4e4ec5252597a4f0b5f891cbc928a786947535239ec9d9610d85c9c46a8285c3c2e6164369a6099659cbe5623485a6442d419292b42ce64acbe8f2fcb9176a713e468f62d45ca9616838fbd44347d5a88fa5ef125e5c9f45cbf54a49c95cfca392295cbc1dcfe5054f0f1563dc7d3a1dc830f641a3c23e5e949fc45a9c55c7d1b13)
(br 133
(k 9 15 0x13a1f54b274245293a2e2409f64f450a0c9d1d8388ed3c528fb418f8f55f82450123af14693a3ed3c23ebf41d1a4ed057212253602a0a34536029d23a14a7305297e4e8f2e4fa10157c9d3b4595aa49ca5e3d494d3e1e4bd0f09147c9e561e4a31b436aa45ca2c585025591e78a667e4e52b4bc529ea5ccfc529ea283495cc3c5c9014ca57274eacc52966095c9d1da688152b2c49672898779392752acd3a274a57883f6928b2a48a9fa4ae3a812564e60e14a60a0f1d20e2949795d35154094d54a3495a268391d49487d256629b013c5529d5cc5c45c549622e45fb062f2715e898bf8e8bf4ac9cc1d7333468272b38ec5c57a262fd075cccc5c97e958c1122b3928bf07748ace2e0f64fa445fa0441e72b13ec9d3a1013b93f275ac344356a1e2f54347aca49184197e911f67e60a0f1d4692723a4751aab23a46a4f2920e8f8838991f8ebc54ad1)
(k 9 18 0x14f0d8e94a31d735b0c7578a9454639529d5c8d152b2c11b4f127292f586d6d4e5f87a9495c8d152d6d6610268a2ea5117469174eae597230ab2e4bf0a55cb2e2e162b909f2c62e424b7a53410cab1a4a95662cc52b2c2cd4b296898e252d11a24191ec78f83d493a453e27e0224e913d4b9608b358a7427deab50b95f9962a4c13463e8d86cec4e9ea2e45cd24162b9a4a7566166a511aab688559968d08b59a758e25e58ad45586d22d4e48c8954a342243bb04b39ca4e2c5529d86c4c13ac73e893a752223c18e8f46c5468a255e1a30d7a860a341627f59a75720b159ca54b2b11318f5b9ca020c73e94ad10a559a2e63a1a21a8d295a34b8e8b5274489eaf128299ae4a5acc1f53a1f44eccd72c70af29aa793ab99996b0d0f544d1a3d56a252f544d1d52b44f648c25f398ba6691d3c479a253806092ca74f1ce2e86a357245d4a434d191c7421f0d21ed191bd497a7e13ab96394531d0f689338bc4d1616b0d1454c96ad15d83fb1c8f2749391349da21cd1349d3a9116a68abc5a8b510d54a35a2f507f598a2c75a2a513a5995299896a2b1d8b8529fc5fa4d3345ae65707)))
(k 8 12 0xa125c25e9b27c4f9f52244d094cb141833b419562ae3e2e4f511e41c265622a2e58293182ab899090c187c4c5351548e131f4da342ae3e1829395a261f50f47d36424991bd669d1162168fa94fa2343e9669d16a4a5a22a44bb46a21ccb9204f243d2b27c4c94e8116ab14ea964e49d0f0b54d88b3e9732f2cc43d1a22e5f1512e5d92b43cbb3c868c7cce4bd0f459112c53aa58982a5a28d1a2a51235a9a21f64a11ab12a6a2550d1528fa1b487b45174699c87a2e27e5e8b14121725878a759892a2e8116a92bc49ea8aa3ac6469d7a8a516a284d1529741cc4fa966e639b48f92f9e89389797a3cc75d85c98f2f47c8a92e52cdc29682a6a7b274f9f497a3e4bd1747c52a465f92f274fa7612cb))))
(br 133
(br 119
(br 142
(br 98
(k 8 12 0x4ea8ceb03990341a28814ca5c398912bd0620c409cc9494d2e15e8107752ca57611a3ca24408ea4ca5d26099448ee569cc264f24c51a937588b1cc1cd323a94f40a5c408973a93279599a30f13343c40c543a93240a5d2225cb32524093a8b091949334853aa366845a6448d5545a7459a5c2653aa375afc59a6ea0915102971419091568a8c84aec25e82f71435d92e204d139c3d4a11a40a5c53d414091a8b5c8485130f11a1e4815286147d0944d04a090943c87c554ad1578a52349ba65252629bc5caaa6f090aea4299224de50e1229489234b20e64b9646f40d05d6ab)
(k 9 15 0x12325e66cb09b3c516519ee25c7892e9b999455744a4754dccd2575afc4fd0f3c4bba78f19988b6890f4cc99ca4879d6ab0bb9f8b348e1e999d6991e23c4a91ce1e1e28b7592e3c50f09775ccc1b5e275cfc55c257675aa848bc4f725c45bac7590d2a6324cca90759fa2de2bba285ca2d333ac579d73711668c8c94a6e143292ada30f08b5c9d65d84895e45ca5a2f18aab424a459a32945d225542cceb5fc953a24a4a51732c3c4e8ee5c89d5048b99546bf0caf1408379a30f2672925243e2f15468eb1264d91275c3c949313466f154c94122c99116a088926e6668a3412e9d99a125068b191165054625c37845d554146536a3999417b94111610d373375afc468f21a265b284ba666f126419369909b4b96709136d1aac3c9f9322e489146bf2b498a1a9b99845ab5a23ac26d3268c3c2649d9889b75ccc418bf25c83458831164bccd373faa8ad13733172224791646156a2e8af13ab344587321319418a08fa84d4ca34b8bb50826e9e99a2cd178841c644d916509070f11668bc67627e7b86d20667192a64948b598cb1621b54240a6e670f1d63ac5d9d66d1d681998ad26cbb45bc4578f1458f151b46522ba84c6415e8368bc41cd964186f23c830de849cc8b59c3e2e12f23065a5ca65984d9e4a1398409a23bca5070f0831e53613f89a6d761068b0caa368bc532109a1ac64b839c255e2327325ca0aa5eecb1414494256a12bb0a9454f12461de870f4584462a8310f3c541449067357844c55091520f62b3f51b4556a5))
(k 9 15 0xa9a0c641e28ba096b212325f8ad116a578ca43ad321022527d399e54a4a53a3ac52abc52a22295111ea755613aeb5f887a6ea5444888609cc304e68f529f4529a2182a5a284c9b4c115e458e61cc8b81a944ca22eb478909a2a555d349087340c47936c152887d3443d96d713626daf03588529d75d486229d5a83ae1f4117e9d075c3e83370e63469a14da0d4c1034d41cde1e2628088321e8968cdd6aa51a22944c6ba409e61e3ac815fca59b251e2848f11d62bc8d09e2d9167d47d35621f498a346ba134d88887c445c9d74d16d21e48d751615f4f426223ae9a8d6291108334632106bb788b354d1187ca443eb243e221a31929e689363448baec3e527d2b288a2e4ad1155835cfa811ae8b94a343e8a322c3ec3d721a33713768c66121424daedd608b46ca457917372acb96bd354a2869bbc5091e217321116f13469aa512e5d8b929af145ac42fcf197a4648d0f95a6f1105dc4c5db5c8cabcda2ecaf6881b69eb914b78c4c444d187b5d172956826ea35fa049b902a5132294991168d908a7a344dc3c1169b9589b87afd02464409464cafda32966c5448a8a2222653e80afe4a0f151a06bf44c909299994b92bacea6b89fd3d3303c57275459214cd544588b88d142ecaf22e5222d63155691904589d22e6675aaafd9a35c41923758c12eceb106af6b8af3acd7acac44fe266b92575c456b0d))
(br 105
(br 122
(k 9 15 0x5353714d48e1211e78956ad98c0c2ae62d1049da28d28a1b606b524e68bc662039cdd3e59a84813c4d18a836ad64a47c4bc2441a124eacc6b86d9b927419968f8d729aaec9c41c7e1292c0c7e8fa92b46829925668a2a152b50de8fd7459a1cab1ae41996548f159a641b6bad19892b1ae28836a3cd76089b9b543033464a15d3692b7e8994eacc418b923e565989f1b481658816b8998fc0c256879b6ba92b4682205371e28c893cc656a911543d273c4da1e3154667e0a9a99be56b3106205ae6595649c8b35c204facb1163695242502839b9e3030f10fa20cda8f9393732c83848f740c2d51f2712b4dd1e6d92927137418d7479b432c93a0cd79b9f62ad1a6a945064e49e6e4c52711a1034f9d89d204b93c4ea11e3ae6f3129eadbc5333f54837cec9285ca7f4b13a5c9be82750f7a78752061eab27e13f32cc541286a656de299598a1304244c19c8c19f93f78a2e1a1373aa841b66e992a67893f455271ae47d4cf14c823ea70f55a94369524e49b9e2a93a898aa4a59d811e7336cdcf14c87ea731f43d568d68c749f8ea1ae6f4081fa613ad055a1026f12fa49419fa2d4a454aa86bd2d27a0d245063a5255a41cfd322fcd717e6b94a5255a6f06ba2d4b2517e3b96640856accbf35d37494da990a52c81ce568f20cbf29a50b5cdab58189d2b4b58688a8831072736851c544191f278ea942069f97e479b5321cc83a7e5f15493a06a589120e7e6d5089fa0c35cfe8f52a35a329)
(br 126
(k 8 13 0xa111d4c99459a2e45e262568bc750d40dae7522e292d71ae992c56686a072511545cab6886d25cb309159d15154c9155890d34491c242ccd18e845ace528ab5ceaad20686913424838c19bc75a243435da31daa889972143176ba04106b15c9ae8b1ae9f8aa3427e7da08659ae7da68ad2749bbc49b8b923af1898b98390f1824f455ae8b05341a26164958be835c84bc74234b929d359652d294e41fd73156ba062e47d2b11756a3e2e52995a0c98b2c98a4a4a63e4a656d78191341d2b524526728a9e225265252513c6ba26e89a575d526828b06f959296b88f4fe3a87a641575d95c24879ae4bd0fa48ab146572529a496820fea7b5e522854126ef18ec5d66a5)
(k 9 15 0x2770347a95111d640d4b2916211181a3d4a7d1a2196959cc1f48920d96344959b51ea51421dcd139868a949b9b51ed781d344f895a3ccb2fc4c8959b43d9dd6252b5e069d09b9e299548995989ba530768875a649f0f14caa445a1249c7599532b3a28d727ea7c1d171ae75a7c909168b9276ba12b310744c80cddd66b861405723ade2a91e2d13a9131295cc1cd727c5c8cb1e28f4c88b2568f55aa445a121e26f29e13e7e879e28b9489fa9e78a2c53e569bc255620e789bc88a4e78a3d32b3047c9d3249e5211f1f78b4444c2f94f3facc25e9ecb7b828503392c6a9a9721838b94dc346b2ababa578ad2ce9f1315a68c7de31752c74599171178eacc12741cde9a11741cdd138eb45e2131425a2830d19bacc5c96647cac8c909959a2cb07d22c3f91ed19bb5e0605c91e8b1f69a4caa447532b31066b96d52e3b170d7a689945d298eb460e1ae1af4d5486bd35a3070d19b91e20c8f658106d1a6cde12284889625291b376bc0d6a2e44451ed7075c1cbf78883172bf1729bb5e0641ceb35d131072fd1ab990a2c2126bc0d1e11d9bc5de29f14a29562474b107f78a962e11ef13ad321628ea233784acc7887545c9922ef18e9074de22a926e84888a3dae2bc1cca6a3a8f57cdc8c8d72beab298389487f4ca95e2d156c544446bac4949568bc74ca173072265cbdcf1142589f45f878a0e775c88cc44b13e90735c8ea228f2022228ebc572bf45ccd173a8809013ac743acca2fceb110ca50ac64a10735da28d1a2b15143c5723e85493a7705fbc5075c8b1759ae8b99a2e689d4459a22cc9f3445ca2d63155684eb5ceb1d6345ae8d2023e95e40d336b9072fcd775c44106d1579d617e3ba749f6bac56b0d)))
(br 107
(k 9 15 0x48493a127501d4995f95721346aacd0bf999191a2bf8189d464ab20e9388b1173375899344196528b1a22cd332781afeab0d0d1468ab2fc4c887cc556d18e91d207291a294859ca6570f16687a1a17f270d198c3e822fcb321e5588b2ce6ed18ed54eafd1272469b927aac0d7e10f59a8459aac40c81a6566bf7e84cd7f014444d93a3ad5640c59a06eb5fa040da9b918bf75a659b2521a43e2e8184dc3c81afd1627c55a229117e558d188aa454a2e81a359a2cc50b442e57e8b17e22d56689431d08b5f95711166176d150ac42a50d45a355b1509b20e1e5591918257a850f242ab8e822e6e2347d1068b34445cdcb987c0e2a2cc45d5eab0cb112838b88ba56ab2742e62e7f0da32a2d661449899498a349bd349bd042864a5c89b4183c9bd972981c3dfaa50b10ce45a96063ad030d1819d7234691726f031769bb4542344eb21a8b9a2af55884982d14345048bca53ab324e94a1aeb08b9ba1a49c49cdd6224e811173711659a76822b44d99c49d669d0999ba2e53035f852aac3a932274a54ad56496a6b31962a5064744e94140bf454a3d262351d2955614aab1417e94a9d59c5c26445a964a49492997414e8cb1624ca4c60a0c52a2e6f0324a8ea6e14354d1657a9498a3a8d55b461ef507d2965fa1f4d0a526517370da688a51366d3c84d9b58207d1a265878c147a9466a651729077658774d84da949945a760619641815b09a6c4517032ac68820c8f529370345ca62a4dcab4a458a5243d2741c5c9b81ce628d5592794b4449e6229499928c10c1529314ca2e6e182a52c53a1fc658da9d0e268a2e53037a8a5a4721081a6c99909822068d68ca45d9d61364fb0606b124e999d681c461ab5)
(br 117
(k 9 16 0x18a24deb174348690f7a8931cc4c95d94a2c529b48162c0c4661a48cf11e303979154748a82769a55a949992c0e1e9b15223292a52f511e5088f559e31d8b9372bc8b96b3f86c4c3c642454629431d8b8f1132888bb94ad61b07087c75560ad8b8a0a328b9faac52bc4ada4a13b251255593a9ba669a575259486f24a8f07755d0ca4abb378ec3d8a22e92c3c9f91714a4893b2587aac458f52962ef166acc7a875264558ab45932cd0a34cbd63a15622e2aad1078eb1428d3e4050745b36424a41e33f459494cc7494c944262a2aaa088f1dc79a59e2514a2cfe6e994263aad049e4a9d2b5321167512e8121e9394b283277b95d49e7e3de42998eb148e840c7521a0a4acd599014dca1a1e25258a2d099bc549b93749e624bd378a8a0cde3294bd4a18994a536275662ce4e13b019b89d286ab13ab326e1f2581894a3b370aea74ada4a02535234a42cd4b4feaa28c8b4fdea2cca3a2c766e9912280881a6cea2659a568b90eb1d1452c572ad4051733101818b3939ee0ab80cdcf766c944455a4953e80ad61abf)
(k 9 15 0x68a069b09f4e957092e426d3a55b1451525488789d5255cc3462a1a94a4a49536496125cbf453d3310959d1449c9b59c953a09942567455689f204409254dacd8b1d0446628cc0c2e6532ba2859c9c5aca61a434b305ca2e1a59d142ac8ba0566c58e868c44534ab88a521729f274ab26e82811a24a5024ea1a55a664acd282434a490741938d10e227cb32a4d141841a3cf1a6a642a4d145d062cd3ab1988d120668d042cd3ab192836c0c919e2d12cc11ab94588b26566ad948994949fc340fac14992751c5ca9929a59170be41a667e52541494276829993ace3af50bf3e83c93b0f09d1b61e9b21e4793626d3ab501b51b0f52c5446894a830f52bf66213743d3ab50bf4c96b0d07d4e84e9f54afd9388ab4481091689029b03462aa6c3d371122a8d11926f0f3789496355c3da21e56aa50bf9294a21e78d8caa4441dd4a346472543468c54f29912321ea5225329d6681b61ea514ad11622fd2f43d325510f528b12964a2fd0f6889bc3e2e672825f8b15a85aa832522e939271ce1f3110259ca5329d7a81b53aa6ad49bc548b8b517f4193a5ef513a2ad4a2ac4fcdd32cd8485a92b66c94549665fbf42060659894ad5a2f515e5f95259c745a86d5293a2a4d1668a53349d2a5172565fc0dea86829656a92cc2058a162a92054b178ec642d61a1a33108d68ca5ea1330d2ce3af111d629ea20c7a9cd4a4ac14a739289323a989cdeb17549a25252b14a3c5ea3452966d3c8494a23b09628d1668b1265ea7359c3deecb)))))
(br 117
(k 9 16 0xf134c2075d505334ca12bf0ca55899bdd07699011624c9957f450cb4ad076982e6cb335f9d408a3ad2d2319493a2e5b43de2558a5bdc8bbc5a62672740c93a1ef112b40666296798e90f78a040ee9143c2d92340cf29fa5a12990e654a4e265338192743de2755fc947789d2acf1212ef3a853a272115648d7eefa291341cf73bc4594f5510715245afe6745868d321e5f854c05a68f1092428b5f846aa5a6b922e77aac4ce0e77a2ef18aab432cd73bc22e7a95a2e92c3c45e0ef125645e0ed38a8849ee77c8d0f125242a732d137b8a783b4c2cdee77aac92bc63aa524a495661024cc960632c65bde2e43c8b9232070f53a95154690f41d210eb0d12d83c5d2e45c81c3c23e264950f24b1759bdd5612d86ccc22e0240c86a07333ad141173381c544352209f7bc353a09127def4b133819ee9b4090d1ae2ac9d87c0d33255f90343422d5a435334510753859d1626a50652052247481afc9f43c599365fa053a32cd743c97a1e9b2fd3227c81a3c29e1eb30819e61e9b52c95e2cd0ef7893a27af166827def1707713f251893a2b51743cd745c0c97a5621e4fa764a96bbeba109568f16b88f4fc5c4fc94c3d4e658a732e2a27c65c3c4fe462649b87b5e4b03087a5a8ad4d1e14b2578bbcda3c4d30f1368fb251560e2992351ecd54901534ef15e77893a56999dd7e4517e4b5de1ee83a3cbf3bcae0f238a3c3dd52bf3d9d43bd7e226773bd5a1de53a2410ceebba6429e7e2fe668b26dae690ef6597e34d5a8095914e691f434e7e99ddc9b6ba343be463bc8f12377afc46a9e9617f251df232192b48d369f0ef5f93e41cef5d821e473f49d2d1a4579a67d6bac61ab5)
(br 129
(k 9 16 0x35c43cbb779a6659aea50a526c52aedde424b321294cad132e5a663887a6c9ba95964ec3c48f5d887a47294dcfc9f89fa6e473d153399021165d9964dd4d1e1967726de34d6b9b410947aedde23cb9698779ee87a6c5d9de8791ea52a5961362ecf73f0b9879a69ba944dc8dae7d12b44da6639211b5969d0a526de25596a5f8bf2d4fa2fcb54e89d9721cc2357e41d6b3b84bbc22e6d98a12cb9eb145690f0daef5a85a956d126e4de1ecb0d109f8b9a2ad106b19ba5632d2b297071a20e6d156cde62d35289eabb0f166539968395d95b4c46b1422c36a9da6ad5c89e9a29592b83b4c5f91ac51074ac3988f68cdda6ad0bf23da22568f3692f6583e95ad10739b9b5deb5848688fa4589b3c91b0f252116d19bb4c8788b5f929116b925645cdda6ad043d364ada66d2be8b94895b4c9da2c54b2e6eb56bc5492a8a2fcd323229eaa92b2e4e27ed38984594e35da35524e998d368d155a080b4e7f131964d93b41d164dc58ceda626ca6a34459366927aa69f4918bb26e5234c8b95d667ed75ac343c4ab5a89b2ad8a52a1a11733504d1a29019289289b264f30f15a28b074cbc48d106598b387aad8e48c8786894e9b91a9443c4dafcf14895226cf1136bf4c85d8409e5370f0794dbc54b2509f13684a357e11a9b87c542648f5d93b27e43425162fc3cc3c9291e78a1b3f4dad5ae49c9296b0f06d5a897ad4bf3a9174bd0f3151b3108b58cb1b167aa2917091439332f2c70f92c8c489524e8a9274ca2058a3aacc558a95a93e101a2ad65e27468a9b294dcac9ae275362d4d111a3ca9ec73d87a944ae5e5f92f918689fc2d5a28f27cbf9b94b5355927a4d9a36387c5596cd)
(k 9 16 0x2bcb954ab4b516a16b2d668448ee22516b5869252aaad15e4fd16b578832cab29552b519632d5229566cd0b52b5215d99633566f187b5c0f152b356620cf10f1549a248e1ab55d9451d44c8c708b1953321065ad8f21cc654cb468a28ad13a9550ea68d161a09995b1c63c846ba2ea90e62655e6bb462aad17645c56b46964f4599a2ad22e8d95890d0495c244b91e4544b3f8e645a8a15e811162b94e35a3c73a9b463aa5242424d78a88f294d7548a535c9b9f4ad08b24d6235d1b2d68856a57272b6d786ad5a7071212a57e1e226d7ec51564da4a45cd11524ec957ecd59862a3456bc40eab36689196745568b362aae262e492c7513096cfe262cc22d3b89c368aad11341c5052554acc56e0e89c863aa515268854c061ab5698909524b50f68ad42749992887a95258b9192fcb518f0f68b344ee1e43d661030f4952d8b89913187a342053a4c91aab3c58ec50754b9135988b9a27524a3aacd9a1d445c056b0d65bdc172c52d65a2946bad62a055cb5378aab4a517e2b4a555b142b556b58486bab4a5045ae52e78b1413d7bb154a11ac55c9ae08ab1d3268ab4c50977ba963aab918f743c8785cc3e2aa521247d2b578f14357625b093c61e29480a1f3b7bad412ec72ee5a4c53b4761e1561ce1e78cedee31c972ac4ba2ab584b15960f1256970991d52e55aed8a12eab3dcbb5acb496855b15ef1d05592ead2ee5a2aaa2ab5e24852d5ac3626ef)))))
(br 130
(br 85
(br 107
(k 9 16 0xcb13a5aacc8ec5cd118e5984486f5994b1ba990d13ac716ad191a6c4494a434c711252c5d96344639a31f1a263a9e468d1535d85fd4c24d732b32d6646c49cad8e0ac9745ca04a559c6c59b2e2e2a6bb235a2fd053acca5a7a5612a4ad6a8905aa1c4a96a6713a42a72959beb60de850df3953acc29d6647c932ee5668a96a62c44092b1716a44c34c70bf9bc864a51d53acc5a8c22962a5db46762e4b5434b313ac722ad121a6391568c7c42a722750d34962468858ea9c255a2bb91b4c4b5a621e7895eb91535061ebb7e88f2bd3f046ad51252b4e2e0bb9fcd45c87b15946891d451134a256ad3868fd16ad315332dfa4eda70f598435624b5a67ea5429e464ba348b9a68c8d34656612b40bf5194ba758e12e0f7235db4c43d1f44bf4a507134e5ab525a48d3f43d2e46cd329278cfc9194b0f5aa35a3130b550e8e9184d4bfa38b54749d9fc6c4d91b4eda70f5985a94ea3c6c5ac8c162b569c3e1a51c9e8cea71624f8af4690d23446cf5a6b98bbac5a8eb46cd3469fa4245ac5447dfabb21253e2ad31095d8fd5c8a569897454a55795d2ed330f958d309d75afc6985fa76374f0a19dd960ee9d5f94f5c83ba7484bf6570f59823d7265c5415e5fd0e2a528bf59c6c20686204cb44821686b9528b90fd5c9cc4293a6759c3c2749f24a95c3d662054ad308d5cbae2e15eb52462e4b5758b52fc5c8b99cd3d671b8691f4548abf487a945661ab50bf8d92387a35a30b)
(br 117
(k 8 13 0x774ec2c46a3aa39194948d1131d2028e9761613a46a3b3391aa421499aa646202a8a4aa907746d76170d08d9188ca169d23523030d3226bb3b91d48d255f8495e25498abf13d62a9c42c40c743d440cf6a62063aa76295313a1dd252ec2c42a124cd1d7f495981a48d62a9c85a463149b90ba1a764abf819250ee4bad492afc08ed0d7e9d3f9364693b69a9e1b0f23242d354653e2340ce2726541a051a8f3ec1022e61b394751b135789cc744f6728789ca063aa7102878818e8a30ba46a3d0608146a0c549031d8988d7dabd8a27a9f23a57c4da717)
(k 9 15 0x3d66ebf10908d9aa4619c87a3bd53f1716a8b91a25c12e8d2753729898379a2974945351a9ea4b17217237ac3c4693a2368d8a848a756612254d4e9d05f8b90f68a35820c12cc878c98a4da744ad3e08360cdd7e455238fa361247c5388d68846b2e2e971358bacc4653a4e58ac17ab1c2bd3e68a063d428ef54fc0caf8b8732eca311a7a88d57912a911ad10a760c0c8aa022364555e8d5c8599831b183037ac5d7e31462cfc628b7a7e8346c5426647d068146b042bc9154936205012ec696285092a62cfc8fa6caf7e8b111948acc9711948b053a4fc4b93747182314c134ce44b9829146c4c1ac9b9684bc7dfa27efd2658a1830325d3a454a6a5aa8c8c41a468acfc9f8758fa5c91a264193b8fa6e2fc9b20e8ec146c246093340c9713e3168ec18f8b318ac146c548c5609634bcb62ef563bec2ec338c5304a5a8d1c84a4612b46c268ec70d152844cfcee4252f0b8f8cb1970923e224a5899092129745468a9596af0b944e7229e89a3ea7488cb4fc0e2e26c21e9e3b8a4cb446cf5a28b91795c2426d82345660c13464a96acd0e46c60c7c68c8d2b3bbd4295a243889cfc7aa12893b844b2e2eaf11a48d2a304ee22aaf3d5964ccd11a3151094a91a4e9ec4e8d146b05361090def5a9d6c6292a3d53b4759b1c8f91f0b32ea1a45d1b4f5c8234a59eb45178490d21b390c1346a72527a40e831f0cb819a286c8dea2ccc1132c522a8d16622e86ce5829d22e45da2a58e880a1c598fda09628e9bc4fda286c8c3058e818912344699da34789a9e1ed3)))
(br 107
(br 133
(k 9 14 0x21e57b2c3061e57a4cbb06722a7d57852c3d1542526d303e8bf4ea4e4e275a69aa7c5c8952fda643c4552aaf658eb09d40893a751b52b4d3e0bf32d1a810bf32d1a8f0af3e8af46ae4878c14ad130832fd832593a75271701966f09ae85d9bd4a46c1be3669a963a43c2e4df1b1963ad1b5fc241be1e24a37afe4f2b1a6528eb4988528292c9c939722e5a73924e5c9ccdf174eacc16b29ae89493e454a547b2cbf067409153ad1ebb3e89b21e0cea53051ecb13641926bf468a509f5a8830ca7aacc1b64a9b37b04b90a54791948d2514ad34fb2c3ea463049bbacb5accde49afd3b0313e2bc9f8b859892acd7e2cd969d17e27c4197e938b96ac10c16590730526af0b3978579669d254973787745d262727d272b54fb4e4e22ec13ac4f9365dc8c2bd3a2bd2a4fb4c8b97e172952c2a89275f9729d37ace360b36998217e6f4ec948d89332d3a991a6526467589f60ad6070d15e1038dad48aabd3621a9f086a4d1abf69869a1a8559883a467d1064d91eb52361068f3ea5576d1)
(br 139
(k 9 15 0x6398c5298303102639a248c4795e5b3193f1b2368ea1a0dec107f49cdec74a8a31461fe36d1528388ff23294296368ca4e6f4eacc236254d7072955e0b93fa5427b6b48cd69d59863cec9ec6d4e29ca311a4a94a59cac4a88d254a55794653c6cc629c9ea0e14e4ab04b31349e9033f0da51966a5a7c6d0e0a559cf53ed3073539460f541d2a6f598599bc48e1a834f8af10a4eacc5195e6327d72254a312aa70fe4383fa74deb30a32cc8329e7a9f69bac18e8d53840a3475a5440a955e28e53b04eb24e879534de06a5478304a58fc0c47bac3052346b1c97b4d0e3acc72bc23dd681c64529d66094e6391357a34a394a2955e1cc46a04c753b4cde2949d12a4d523429234e9c4378af46d4a6313a46c9d52b4d3ecb0c78985b11ac111a0cec73693a2748d60cee0641d3b21a5291583cada613a3998f0f34d962544a90669a744aa344f4d34e91ab910a435a621e814684793f274eb2dd693)
(br 79
(k 7 11 0x34459c6c4296a32cc72d465a94da25469ad61a424a326c5295191b2c26e465291548ca58d8f62572329596d33e8cb4fc7f12621319a38cb2fe46712563d8b329636083529f596d34ec0c2764e1a71b48c5c88f20d824f5a7275386f11b8ea14819f44ada68ca768213a5cc8c918de1c57e69c6e122329d26b1b26a49e8e91c3488a8e4266a42646bf12386b4d6aeb)
(k 9 15 0x18c8698ecb17713176eb12a2050d46da225d8ed3099345a613268b4e0e0de68b4cbb29e1eb30cb2ec6890d5998ed38986d26509758a320e89aecd323669bac34e2612b0d8d8a787acc5d894a1b0f69b4434d1934626c70b39b94f1a73f2fe363ac9b9a67f0bb379153fd7cbf27b0f036ad45ab461b3f94826cb626d061f5a62cc6d5fcfe4b039da1c3ad365d9250fa7aad44fdd6a78689296a84c7ca723ea39764f2121969b2556a32d4e7f8185fa645292aa7598951f44ec942ee1f0929d8e2ec86b4d0723f0313626da70f176bf68887cf44ccb496a362ec5db4e1e2d5d70d24a84b1c5d8bb87884aecb1a12cb8f8cb34ca71367ac949ba7f0953cfe13a6d19c1fe9f1b5fc0c63a1e14f0f69851cee0631d0d5db450e1d64b5a69b025582a77585aa6c971d6a7698b55dc343e92a5398223e9b5f91b425255d84256b1f0da949fc84a9e34d02a7212bb65c0c1fcbb06d2164ad35285ccb52a2072521e8da07094eacc9687f4e83e9720feb392a7459a54a76987f29d965db1c21566236aba1e9b10aa725c53b1da625c9926d76d137c8c1bd2f5992b31c379668692b1828d63ced9631c60a523058e86cada634468aec5250d6392f688d195b4e0e43d090a793a1f0d0de13a6f93a1e1b49d97acdd61d6cb2ec368eb49d3ab31d660c3493a2a60a0e19632e5f274e8a74251ac721257b46260eb2a8a5455a67d0c7344d33f8d3304c73797e6d0ce455a660a3431cb34c8c1182c737a744eaae1b48d4349d3d8d12124ec9c849a72b3f89d29484c544251ac147d1e0693))))
(br 117
(k 9 15 0x8688326c8f5d9a61324ae129f59893a7d961264fb2c8da5221acb91a6c4752748d96f553c3c234b5868fb04ea7df6539bd662a50d2cda62163c4b34393f3f15f498fb2d53f2b12e2168f10b4aabe6623c9f5ac35770711a5389308d9ba1a834a84a9bc4aa9c4353d2542fa74de9f5989f44c4fbed071161bd2a04198c9395a0e9557ae42553eb30fb9ea324e51d83a9da606f8ea3c7a93d49c3c21c6f0c6255a68133854cdca3a1c6341abc549a64d4418faa90fad3528a549ca914a4e89da3b4e5614a42cd4a97a88f12b0d246529a69d8ca7d971712e5260e4d4232a92ee0e176639388187c34b321f0304894c6334e7e5990f81cbd0e10687a9c9bccc2ed0f43c0c5d94e59c5391b43cde6628e9d7daa64648cb51274eacc87a4e9bc0c59d062d451d03338384196707116a3a1e6f0d8592347453c3420d1e3990340873a39093ec73919f493a0e8d8959f5e2445354792341c53c9e1ab51193ee4e838419a73f49d025bc9390749d0995d6e223ed279192748e1642cd309fa4e6598cfaa916a849f671a3a753ebf)
(br 105
(k 9 16 0x6593626ccb528817da7c3449f938fb1732b12a52b443452b52b2c9f92e2544ab454b1f85abc848d127e4e25f091264fc9e060af6893f47212970975ccbc46c48a04b91225cc351a4ac3052691c353b2785afc9294e4be262566f21c9f24c44e8e959f495a36122fc7b24d7207f9ccfc5997f4723e102a39f64e0a74784a7df6c7236788fb5c8b944e728e91f44ccb037c4d2228e87053a38a314d47a7897959bd72fb63820c8752b2c5199648bed5e424751732b2163ee8e14e84b04de49a444351a2374f5253a46ccb49c757e304b32567da547d996af13b1d23663c245396646df64ed271fa8ea7b1b11b9d892a7a8324a9e9f64e9d65a953f1708dc24ee6888ec6d0d4d8d114b1b4349d598a503ecf62e9d4359614b2b12ab912a52b443da2a9b14acb57917123271a286a2f1d22f091263dae57e3051f0cb598b332d03290a59e852cf56614ab339c6c48cb342982475970d08b2cd0a22c42acd4ab95394f344bf0b9ab72f5f92f89a2c305272b17e1bc9f5392621d671b08d5f9ec48c738482266f4ac555e1ec9d24d72cb63c3c68a562ee5e2561629cb3246c709321c6f276670d09729ca32cc859f68724c8b8b9291273943e1a21f231bc87a4d8f4f5c8c73442fcb32e4f65dc3414e91869a25dc8c25656599a22fc5c92a5a9a2af86c2e4e344689ec31da323172599a30b25b178983797e53acc53c3429d2629e46c73444ac57c6c8b4091b5284b90d57cac5794f1b0972ce730b10b5ca2cde20c95939858bf8d97c2450b4ad728b49c5e3b07)
(k 9 14 0x4eae424e27636b37a97275126548938189d59a447a9720969f5024ebd44eae5163d4b9818a3c2420e733e8a94ebd6360e71b28e1c5269d2e64e9f1092d4b99388520e7d7aaec4ecbba8a36608b34e82352715037a1f3b46d0eb308343b06260972cd2afd1138aa349d5c86f27c931767d182919669d1224ed0611f1595a361247c971194eb044eacdea10651c542e6728888fa0cbfa39ecb307b4a93f47c3e9be26244bb0dea30fe41895489ee1224f2d0f69d0f68d10741976fd5cc8c4e55e1467520e835c841d1dea0fa4ea3c8b28d22106b909d89a44a3bd4c61674713a5789d7aa0c14d2a4e91a9143c5c20e48d3afd5c841a542e5469d93895a325fa76121074728e839f44087ba3a75ea9f7db1c24e9f5789f24ed15f85c8f58d89d2964e2955e9f8b896a0c8485f13a7f1bcbf5cc8c3790e418b92be731717284893b05ea1f44eae6469f6381f4a58991748deb0f2127a8f53784eae487bd4f64cc6086727572305eb4725ebb43b1c848f5608f52e49b21e46bf053d2791a757231c6d17e9d8484eacc4350a4eb04428fa2fd3b237a893c3c2a69e1724ea0e4f1752a7e06cb)))))
(br 107
(k 9 16 0x344b33bc26cbf94c0c11e94b060630529ae9f41b61e93877966ab2e5ee08127d828f81d3448ca52cda24a47ba1e54d35de21c7b14a9196b2948fa6a7c9332c3d9824a6461dc871bd4a9b2ce069d2aa08f5fbde6a2fc9734c5f95569a153e21e55aedde27469956bb6886f0deb31728d8b97b9a69f0bb3786f8d82a5965d9be66ef1a6d113e3ad2743d2669c5d4b1d0af46ccb30440d968d2e4de09b8d983031965d972ef3e90f8b9a2206599a3291664fc6cb96983060657b2cd320729094c0d1e40cef46c6c4a91aab5a89f0bf84acc212b39b88d4a973030b36090f2ad76ef11b5d9562ac9f69b455b151ee264ab1828d918b9177234dd5524a4ceaa9d5f85653a0de915652a6509d68d542fcaac1e668b9a28d6991d3bc346aa9d8c82649557841b4d3e5583bca4d14d89b1324fa0d7e690f6399032589b137998e6136c18189d27da74d37951536221034d8eb34d3f4d919f48192e8a823da25fd2cd34ddd619627da68dc0e47595ac344d93e13a4d5987589d81a7cb38c8b34b886a7d6a2ac8d2363ac9756a7c5787f0c2af49c5c3ad563ae4625caf3dd2609f75c9c4a56af713a5792e54d17548ef3341c3449d3e23d364a42747d60a3d27030eb3dd565561a10aab569411328bc74b5c948186f93ca53ab35f8f72bc818a945d5e91a3457aac505234a8ab54ad420c4ea4e2e8196613ab355c3d9646c5aca49495643e069522a8c8ab8eaa42fe36b3133aaa468c96b0d5d84a53a5da6ea1037a75670f0eb2620ea4f5064a2a63b0f4eaac26e8f419361847f498525068f5d90d428919d6ab2147f4692341c10ea64f88381bac27897a4e6f338feb34eafc4195e20c734f92923440e529d2470d4d84a45d47d350d5d875a7423dd68d55ad5a2f5)
(br 95
(k 9 14 0x11d23a439564fbac49c43c1da643d1b12733425de7d845a1c344ea9f26e5053383a4e6f75d5410f0769933425de465ee1bc599074710749cdf1d27dd74518226d67251664f89f26ab37b82ae6a9f7590f20f1b166f7156eb17275a5c46d664ddd6f10ee2e52e83aedde2cc8bb4c7b8bb236515ee8577c745d88d267552aaa2bc516515ee2668b9dc7ba2e83a2da6b90875993e45843bbc43a2e66eb8689f2cc20e8ba2d72d31e25581b4ca878487f24cbb099d65e217c6f46a2d72ef1a64bd37458ef1de83a2e664dc8ca6eef84bae2aad1264f89d438ef51c4a4da4ebdd36578788ca3c51b4d95e6d23449893328fb206eb479f62a083bdcef41abc4d93749c94a230727e6892377d1d0621c433bd7648d273bc9a94793a0d3eeb86ad44e8b9424874287893b274249a93eb97d859a1b45152508b942c944289b2bd57357b917345092bc42a0613546ca4498ad9ac5c8745ae5a6fd06721e4619c8727c3eb462a2749f60883a2e8b2ec549a32304fc9c609e30f8b9a29321e5d95a4fd2743d3ab37d88ca3a9aaa40de43cfd0629b474744ba0d0220d3e21c94a670745c348e90d474bb29849d3b49157379184f93b2722a8e84ed561b0741b445261e43d2f4ba4e2b66f03099253499791d4a48ed04d183846e1a4ea644eb464eb37589311999a068ba042ae6aa9119a69334644990717408cb26cab2322366a92a0d52102869314953a8368892a75674711734662536323451792c3c4650345d1620c7897d66ad29a09e7d12717408576333345d1632c9b1e2a99ec75a46ab5492511ba7834d3c9b17e969fa2c2ad0a9959c7424cbe24a8ea0c2d485275a2939d84c62e2d69a9313ab39389193f8ca0dd611e7d4da7deef5)
(k 9 16 0x29425cf789a1286a3aad08bc648c93eb5868ab23b171375ac35ea20c558879f51f151070c251a2f3741c35a22ac45e330d1ee3dd5622f1d87bd42949f4544fc360e7b9425588ebd61ed159bac2547d7a840e3e59bd61e3c4b513f5ab444b9e25ac360e25c22d2e83bc441c97948b90faf1a692912f0f14d4a4ee2273f2528b4bbc63aa50eb7884cbc60e2e49922cfb4252e097479571908b4bc3c528771169736bc63a13237a3625d16f186ab41b423e9a7d8a8eb86ad5debb0f5504a14660607726e0668bf468a2e2acf11329d81bd61e49c8ab4487c5d5e2750911b43d034790ea52bc21e1221d5e252671f687c5c5195e8752c542ecaf1431b0ee20c9346d293388324e2f0f52c748e9193c48aad55f0d7784eb445295f1740c52bbc47956948a52be6f2b1563bd368495f0f21e11f192a446552ef37c7460a322d4b378c345995e2ae6e29eb30a59cc5cd17d8529672915e294ef173461efd0b3a0852cac95a0668d056a10d1831711b0329aa93796a8f0b586a2e54abe320b3478ff477d87740c47aa47dacde22a4479562a52717344a78e6344feb387bd5eecb08bae422d72ad8a8b325425566819294748ea95154d62eb97e91d3ac2362a45d2ab98690f206599a27f14b1d06f2557224a4aae4eb3f85ca544d52a9143c3444d074a820d4b175c9a2254773459614a2b5567f1724a94a53cd187a1d66fd7b89d2b45295b1547421da2424eefd0eb56812a56cde6b097e96a1f678c54505394ad96fd1971d52c5c95892bf5f64341ce12fd29566f74f8d110745c5d4a9a265c542668bc1d2b0d17209f52c5d96294971971712e7721a8bc1d2a255a2fd12b8a93e0833694d3ec55a2127689428386ad55ed3)))))))))))


end OMA.W315FirstRed


theorem oma_aux_8cdcc1b8f3 : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [] [103] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1]
  intros
  have aux2 := oma_aux_8cdcc1b8f3
  dsimp only [OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2] at aux2
  apply aux2
  all_goals assumption
