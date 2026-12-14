import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR114 : Nat := 0x2000000000000000000000000041020000000000000000000000000
def rootB114 : Nat := 0x3e000000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 108 ∨ x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 < x.val ∧ x.val < 114) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 103
(br 135
(br 106
(br 117
(k 7 11 0x1052548ca94434e24151223286a5d2aa924a0f738aa61a2432b1533d50879a344f5e74312579aa5d225ca7074a5d3b098cabc40e321c4f78688d07d82a129d295d224a9340d42b724a0e27bd461a5463244c225524bbde6220b514c51950ad4889117b853a4b2113553c65e629c49c4df210d4652f2144c5b9e612ad)
(br 97
(k 6 8 0x54521243131ef31111818ab2d444aa5ef2504c92eb50e2a97bc3444d211e49089798a55e64444f52b5181c643c89aa7a992623ea5d6a46446a243ecf54b01)
(br 87
(k 7 10 0x486cb4752c50d6450c14245e6928274a590bce32869742864a8685088ba1c042cc36762034b2a626f7090a52f786a3224a8cbce4e232a1125a5c8626951433b9664f52b27b1d44dee50d25226a19dc2053a5292d475431927614aa193cf5e6e9)
(k 7 10 0xb513a5aa9c49c7f50acc2fd3a25d6a52d2725d5a1d29d1e6b52628091912f3179ab4e7091423ddd20e6f740c24e26226f740e3aa15f83cc045fc2425303558f33dd271356a444867a3cc1f56af7988598a15abcc89c0e324853d26a9e9179da127944c4ee2ef78090913d7baddd2a5))))
(br 134
(br 130
(k 6 10 0x4cd371d44c7bb0ca88a7609494f56ad70bf50929475525462e50caca872b27c8d226a1c754e30480aa58609e9be92a89c4c1127a8d356aeb)
(br 142
(k 7 12 0x1325a942eb09d2d4c689899235a2f50b729da214e4bcbd470ee5392f4389842964649f44e91ad1304a15fc0c4853a184975a9822bc4996eeb24a99a6d424ec25c8b30c932c87d28471379362850b3109344e7699d4552f7)
(k 7 11 0xf7212791d24a8d716a5bbacf5424f3231317a8f58bb243c96a4c93b7e81ed3246a9c9704ca5d6a5396eeb13d4c91346b5c25c7f4c91a1525594e8d4a853a057ec3818a8b5c2a6633315e6bcec46ac661bac469521568da8c4def29)))
(br 148
(br 116
(k 7 11 0x16679a6425d024cd1a1fa815388d55b0423a9b08199a0ad73ac458993c91af35b893a6492932d759927159475562651a730f34ca2e68a5d5e9d08b99a2e49d1d235a21a23bc2c99bf445d07192355e22d171169b1e6a70eb3ce9626ef3399dc889027d13d7b88e91a7379b456e4449123293a3a1070b4eb4566a5)
(br 104
(k 7 10 0x2fca52d4938a58e85588d53a544e91abf6185a88d53a5446afdd65453d29cab2ce270320a4140a9a5d9d2f1327846a9cb32e8ad234234a58ca5c9791aa711a5289d2354ec34abcc5987b061a0e32a507356a3662f7)
(br 140
(k 6 9 0x5694b4b18675a7a89861a74ad5f9133ac296aea3cc52b030a53acc33c9312ce262951f14e29587312cd2af32262744e89d5a9c4ad6b88d061d2eba9d27a324a5aea548bab662f7)
(k 7 10 0x2748d122528a561c7c9693a46c4c7ea2f3d2127ba063cc79a0727206d74263e1229eaaaf90fa598f92354e5a838d5612f389ab45f852952570b53263a9d898f316af914a35d1afd4a8979eed71ee7eaca97a9435dfa8d04695cab89879235aef956cc45b96a8989d13ab57b84eadc81aa4fd5f8f71ee89a655a5450b3f52b25))))
(br 141
(br 84
(k 7 10 0xe9404649f216a8bbdd4b310a14c4d18384d966f774c7414252e62f78e9317cc4c156b307f22d6a22d175f91b317bb0c0c398c75117b91d2628d445fa44602d70e918689cc63a29b3188a0218689cc5f227b013a60aeb)
(br 66
(k 6 10 0x40445e028491742e42a51fac915a7b93111ad17ecd4a4a0268a6a3ac68c24c39ec145095a80899a128bab662f924a234c9988b744cb320e8993cbf50852a8426d56c12fdd31d)
(k 7 10 0x61a4c9b13e465263e5234dbac498591566f277094899c68a4a4c58629aa12b6127f1f282a9a294c314ad79688cbacd730d1a8b048accee22e91294c3498c34d859b5cc32d87c94b3124a74c747ea3a7cc24d723a988a56bb0d174b1d298901618e91f34330dd64d44ec15116b9212032f2fd0514ae984861a3a993241f4d15b96646586a51ae84a227cab7024c51d0ad7cc2459b0c2d63a82b5e9673)))
(br 155
(br 57
(br 116
(k 6 9 0x5591a5ba0a2be229d05f9a2751a28d8eaa488879b463a990849de1623a8ba0c689f447616485e6775b966a5)
(k 7 10 0x8d4744c91a484bf8ebd48ea122cd33988ad6b88bd0deaf90ad2be86444f91fb1d99852925465528b618d730d66f715a2dcb54145a95af9a18652a47aa94a761bac545ea2a2acbd52a8287a9dc92acdef0b1364754e216a523490adcee234970815a986a7b38a90b23e8f53e4a553ad498921414b23eadd16f3))
(br 64
(k 7 12 0x2347acbcf92163d5f23e5093b8d745ccc13f3d344e98286bd949f889051eaf715ee9858a13d5f2831d2484979fb3d7cc4c445356888b538972328b5a8eb0fa74a2d6ef314d4d5ea24a689ea8ccd5e6254f788890bd5f2c3)
(br 78
(k 7 11 0x8ca6234642a51fa10ac37a8f342490bd532262909e4f51063bb454b351e6c914290c1410727748929d263508bf14af714ae91d313266fd989132fc236b252ba5a23447aa145bba6431d15e26c9e20c7f938771867f22d5213661bcd2f11)
(br 85
(k 5 9 0x41457ba442c42c7505099d354256be4de30d2ed71668987ca3a6f262475d27799986f7)
(k 7 10 0x42c7a9a2c31ee7e9ea8d11a9789b85b2435c37abe162a4d2305864d521524509a274d651b0524e849591fb51133556b87ba65871107d26d3235c90a6b13568911f50915aeb30e921ae26e26991aeb730e7a182a7132b57abe42455e598972656a464b8ba4929d31154845a223a6921f4b33a6b2a915e598b32bdd2996887491a7f1666f1328b0bf42a4a2dc8b7498d431d)))))
(br 85
(k 7 11 0x50d4a82c04f5276e9226f724e12aa517ec3988f98988d465252467ccf489cd49a9868b9f3317ac0c6190110196a66a54d6161124acc42668ba167aa113345e62ad7c9434f60a1d333242829d34388b5c496924cd3baa889c0d0116a619a2f5a18f7464265863dd2224f0b52c04939ef132167c8d18ebd5660d18ed0c8ecedd2495192869dba49a8f94887c89d61d0e42f50a1c5d4a2248d5ac05af7d)
(k 7 13 0x1d3212323f4e945e6234497bd43c91ae990a9414a61bcd093f6263444256a5fa064a21281166a58c8832347929cad0f2b32fdeb3505b9d721928a18c9033de62c9030ea3139e9d30520e2fd0917ec326a40e86eb92852c9c9da86eb8c89da8661bdd0716a30d2a2dcc33c8a5bacc35fc0e6311)))))))
(br 130
(br 117
(br 134
(br 90
(k 7 10 0x889f41a62260a5449e0626e93afcc6a12368b881236560da8d0a11f4f68193d84549235b894a576146891d5d338b9334ac99aa5ee1d4691aa812366e432929c9824e6022a51345d2317f27a888d2529ca5a93a06c2592564aca8cce2e142b72025fa7aa94ae8e464354e35123a465aaa13066e6f)
(k 7 13 0x29d02bf2bca28fa2363ab724e8b837c754e22e9f30d2a26e4662ea32667689b4de464662eaf46b044de464ad3720649c9d4e24621502214debf226af0fabb2561bc7b81ade664ac56656f711b372b23ec9dda49c5d93757c6449ade2ea111b4ac9ca373723b2753849cb69b8b24d97e2273737d45119984b89749c9d3761899a7b3928a9cc6440937219332c9334dcdf514462ea9))
(br 116
(k 7 13 0x4a51b226306573312e14a5495e7715250afcb79984ba944baa5862dc4ad6e9d2325ba86132f1025796e5287d22751548469bca525a812fcb750857ccc5191b52b0ca760cdc12647cad6e2849d5f83ca3ac10e6bf5384b8a723c8360a944baa587271115488d232469528108d54b544f6329d5789ba7a9d13a4cd42d55b88f15f2b4dc2964f3d13d529378ec658317)
(br 128
(k 6 8 0x49c25f1348c3ec9d6a8125689854cf623656b514ac393a3c3e92746893a9446aa58624f2d4f56b1b)
(br 140
(br 80
(k 6 10 0x58446b049c9533693726f617694546a0497913368b0cbdda29c9bc5ced4684994b5314b373263a8f0b5304da469db1b11d38a744692745d3a11e3dade3ad5)
(k 7 11 0x153409ab1714e9e88da2c9c20672236c26a9833714a4e8a914ea50a72dce29d93d542a4b5938648b540b04205828d0e2538939c5869da2840cf49bbb43ba6e53a254a49cc18ed0c17e5ba744eaa446929a8992b53893d16a8d08d1ed6aed40814f2745e8a9d888a514a6d16a5194a8d19252c75828f0af528732228f13918dda46a0440840cbc8d475462da814b9c56a2045b9c53ad7))
(k 7 11 0x5aa549ca1290881b092748e6e8da841928f5a9510631c56b61408b529d82584f912fb0d442d4afb09f249d2fa89c45ab041f4af0f6b538d252a1ab3911d8d9aa35c879787f26c8eaa45ab566f4910e4bd538d88722ec92951e3253a0eda8cbc35e5e939ecf9408b56acf54313)))))
(br 107
(br 80
(k 7 13 0x15f133dc768f740e7a26b4b2269710631c9c518c689ce55e13941c2c8cc0d7649c57c4c8cbde6e8111985927216bb8992711a8ec6446cae068f2964248bce55e11357ba64e465ee232b527ab781a7444d5e7baac1670b4756a28c9196e3788b52acc8cc0e9e29a9ca7b013a62e1d35916e5127a81848b0c65db1b)
(br 96
(k 6 10 0x25483a3a8d8b8951ee4363a8d61a8c234958babc6191780885a3d1b74a942052e4650d81a9c474a58c90b14b1b808810e28d2561ab5)
(k 7 12 0xfd2bc9ea542bd0255c6442d02e923647893b0c57c5d57010848fa835995e5b8a713d419f481add02436429d2161c51a0c6424fe899e83191a81444206062968dbb51d5188f2da814b93a718c92129a9c885d452a585393ea04544fb112369392b7b939819c61a4d5394f449e2685a3c46a167ba4eab25a49d0b9ca7b0d15611f2d4f54a53c6e02b5)))
(br 123
(br 97
(k 6 9 0x156a5157274dc49d4a2bcb50e6a52768b431525292a44424e8a714eacc4694a49daa0faa9156a58dc041568d14695608970de8d0d2955a8a29c53a24d0144450d37acb45530d)
(k 7 13 0xd190c1c2362e45e570108d509663f49d2368719117a191795a66285a30d21a255a23e84cd4386c5c86bb45861a809f45090b4ab44ca4351907d4e943073d9172328089586ad47d102d1958d113d97c648088f68cad4b271422d4c113a559362d48b2ad4aa18c8469524e9c4c1266a10a1304a999a6e1b1d))
(br 129
(br 137
(k 7 11 0x274949924f50288ad4206a288aa408138a5d6a2349754b441ed668ba4e2054e0e24e9d47b2052ea10972a4539353b52e9d388a7899c9e1a9d888a329cab608ab25488aa5a2c30892b25fa9d8210260cf50d464d15a8a7222b54e9271ab1921ac112f869aab30d59386397afd428712a54461c44c18c91d2354211a8124e46aada2a5)
(k 7 11 0x94a4e4f529524a4847c7652d18f855a8455d1ed11125091e5a91d6891d53c9e32a514225d275289e8b749cfa0f95bcf50ea112e5084292eb752b463e4f4a127aa50b7389429d8cc244b9459389d13b613049eaa260a542354e25d4a29c9754b463e2d49d14a4ea9c4d4ea16b2ecf6a29714a4a88d25e3e2a6a52233547c5ca2a468888923d4b278c90b2a51f0714e92b5a91154c9e1ac3))
(br 121
(br 147
(k 7 11 0x1aaaf294274d59c9f49bc2430d2a544955a8a525e6aad502186956083ea3a84a75370811027d57b55433d0a52d50e0755a952c32952e18ce62349d11a4e99495895d153a89106514ea9513ab31aaa157c64438a9618a127c7d2950214a61cad1e29ce6d10fa276122ec5d9f44ba9c234e6d15281ccd54baa425ce6a56183ea942054b290a71f542d51064f61253a755ee9)
(k 7 10 0x424548838c91997b0c1525b9bc4c4de3274a124dd87332124bc59d1c3ba0f4b89aec47d024e824349a2c7d134a9093554247ca18b54ce3e810ca4aca42a533a296650a744e9524a942d58c84094223a8b30c4ec252f2f0d599c7dd2af))
(br 131
(k 7 14 0x29e9b040aec8a94e7352c9c5f896d7d661daa11f45a90128450b45671b3f8872049d0674093b330c634566a9c6d462849b28e4aebf1b355771322e2cc839588c9a2fd9187e8b52a4e260cf519434d1286663463a081354a137ccc3e496a35026a93b4b8984191a0fb3d2d5ab011538c9a25092386bb64eaf)
(br 147
(k 6 10 0xfa8157952106a29f54a0814a8c346abc23d86a560857c5c57c2428b1320d5e5d9f5421073311a52cd4529522a4fe21d5f3768ba425cfa12eb52a5865144d51a3ed3d5e16195cb54b01)
(k 7 10 0xd14244dd3e8bb0c27e6e2269bb4461c662f33068cddd226ee984880a1b170e9608a528c7f68cdd871b22e4bd17898a184aec55cee1d2774ad6e2d43bb0d2e848972dc91906424c34bd5e3e0e9559464e44ecd5075707726a83a1cce2e34441947090d13bb0c8c9a2868871dd0918221c8920d426f74cce6eaf))))))))
(br 100
(br 122
(br 96
(k 7 11 0x10b22e28e1642e7244d177c92d3f6328124a8b8f989835abca3858b58c826e16af28cca23b071d71707d7bc2ce73711d89851bac8cbde2e49cb52ec5abdc4de2e5aa8e168f0fd122428f744c760611f1744c8cbde16ab10b29cfa2331711751c2d2a48d1d08fa4c2d6b0d)
(br 152
(k 6 11 0x23b0311d8191d8382557e5a91aa329e2e730f38485abae2e8f11d81aac2acbb8b8bb469272aeef07191c0c38bdd6b0d)
(br 72
(k 7 11 0x8d94a8c819eeb725e3de168e849e267b9f652af23ab314e50c5f9ee7d5b9073dc94c0c7bc2d667311a233035394317e7b9f56e0f78589b89d0c6b22e859f244d2f84897c4d0b949f55e81127216f75990b3acf75ba3c22ea344e1645c6d2871d22e53bf6062644c89947c5deeab)
(br 64
(k 7 13 0x8b9f26f22e8d08d81a9c22e436072f2067bc2d32b721a45d0b3794e40c86c2d32ab11386885c4c49e264bcf785ca4fa29c8b94ea346abc848f78c9031467bc2e5225ef345c9392725d3946c4ca9c1c2551325af74b92d51c2ea20fa86bdc4cd43868fb0325e81a0e89bccf915e3e92d2293725d4323c6d4347d979f24652d46c5ec2b5)
(k 6 10 0x11f0911f13047cf613170732168f46c6424f09287179e8fa7e91744c57c2d1b2904bad4b729e062d5ee15f3385a2f0d05fa8c3eabe6640d4e0e6a32be2e4a4bb4a90929b2910b47c756b51)))))
(br 134
(k 7 11 0x24e1dc9b99c4c4098293a1228cbb474518a15dc2491a66af1763983eb04a157c9ddb0713b0bb76c6c549768eccd361fc5a9cc50aec9397627a97a645597e9d39c6c132735a9773384bbc29c9c87b93a5c524bf939114a6be8789828646871432f142bf25f4584c0c2a44452eb52cc5aa1e262349d264a911a4e9525911746932549c44a5022529960907099a2d86227d26649d197691328b198ba855ef7)
(br 140
(br 123
(k 7 11 0xb326247966b51311528f23aa19992d4f45195223ca155c4c4e9571d8b87eaac1574b89acdda9111e2855623c30542ab8b9165aa9453d53899130631dd6a1c46545d1686294915986f22c3789d2048d89c5ced50abc18238ca51d5a9538b84bad450abdda2674508f5ad2c2755d45d0e22eb)
(br 129
(k 6 9 0x47498a1275c5c4e843a761222e8d1314456a9d758ab123298ed2c8ba122528d15745a75d613aeb06d55a463abf14e2d53a236521fb5312e4d5468d8b855a463b13)
(k 7 12 0x2128ba3a22697942af0912855f370bf518a157a7426e62274a184839acd231b76c1c3b6365d8bf7e91d8585997e911164b976a184bbc5a876ad4e222e1c4b797bb44ec7542eb2124252e244a5424278b54392a7393846a269b143092957644c39a244699497a27291da8f9212c90950a755e13b270a197c25d6f3)))
(br 146
(br 62
(k 7 13 0x1cddb271da7e9270f99ebf66e44d3aaf2ec768b32dc60bf5137cc6c2bdf30b05da373183a168891184bbc848b3c4c50c25764251342c89c464e2228724e3e6971357bcc8f92b59e4e22ea92ddf24dc9b17eef25eb784bac264a79485494f293592a16e9d16eeb438b31fa54a9e260b720522a723aa923a425029f113768819489f8889f8ea757f03)
(k 7 11 0xfd899d6a312781aac26e0e859137eabc59844dfb0b22f0355a1475a3ab50af83a1627293abdfa2ac476a28886398afe069d1d684844d570326c9bbae3a2dc4c637070ab4890f03768f923611355a44eb818bb40ceb7cbb4ea2dcf33bc5f9464755f0742c0eabf488b743c0d3aa109d3b60e9385dbb5038984e9db0313654be5d695))
(br 152
(k 7 11 0x1093cc8d884a3abf4ec0c25cbb2a4b57c876aeceb7987d14e93c6c49ddaab11da3911aaa760611b8e8faa945c8e8449ee22b514b49d5f8d8b32fe861c6c2ed7bc4c45cb529ea59f5ee13a5a894d745fa74fb11476064a54b2fd2f17f1125e1f57ea184bbc939ee444ed3e6661df1725af914e5a8f73ec742ed36939de2856eed8d91714d50c242fd42ed0b54a9033ec4416ef73ec753b07)
(k 7 11 0xe27c876bccf97ec4c45dfa7c893cdd1b8ec1c24288c1e4e236f93bdd6217213e4ed1ee7ccf6269520e3b48d1df0b14a89c1e42226f71de2ae27030fe578658d8ed4ec1c83cf63a236eb11b8ec1c3e8a78e9157693741ca71f4edaa93345c38936ed1f67b137c90b1db272171f242ef13b0716e49de626c5dadc8d9e72783cf612a1))))))
(br 140
(br 118
(br 123
(br 82
(k 6 8 0x1434f468aa34b10250d84a9ce42b8e623556ad1290b3534766240861a5455ab522fd1064b8989674b50c9e50c39d2cab137a8a965ba5d2311)
(k 7 11 0x286af0c335d561a51d2455e4c46511d4d949759c56e122ab59a74586622cc9aa5f25488714963aa10812e894cc6c24d5291464b8a325e1aeb1425192ed713a4bb0ce24c54f2bb4312b5123a256634b88ad45188d57859c4c86bac236a288b5cd227497aa6eb08da88b350b5c95a6e62089a629d226ab27d2c971336b9d6731172ae7a222abb2c9d22ad))
(br 131
(k 7 12 0x2cc59ad4568a75a97e2b429676b58d9cc35d6a4257e2126bad4b326250cf6368b09cb5d6a4e45a97e4c6de18c571ae4d93c4c4ae73a9d2d3a1ae84cce1a08d50ab439a72b58da8c2467a16737354475a29da5835697111aa9ea5e8995323a056a12a812451a4750d20493a7493a3ad550abc27d4248d3b2473146851ad44a8f246ab44da861a2222548d98ab44aa95aabb)
(br 121
(k 6 9 0x2bb274dc4dc8f25e4f130ad12ea59384bc9e9689bf44bd3a16e9716e529421c4a15a95aeb9b8ad0a725ce240ad5ab09)
(k 7 10 0x16a1768150cbc49c974e89ba4e972355afd2264ee3e4d54b0ad38cf44fd84a8a96d58b838afca5102296a32a29738ad4184349c52e48ab41c4a25753d40a865eeb11d4d8b31214e92e4cd46b52b5ae17e9d0a36bab40e64ba4e919e848ab696a57e8bb12f3997693cec5d8a1569611272f5a8a10e69d5fccc9e8a1b2839ad4ad9a89397c6e12ef))))
(br 106
(br 117
(k 6 8 0x284ad2d4f313d5a84bb0c4bad63e11eb54f64e54d5716e56d2c44e8a9ea862f0304bce2b52421c65e74a5d3a22e979c44852f4b9855b09)
(br 129
(k 6 8 0x2057e9d16a84a1c16b279e9172ac80ad4a189a9444486a05461c52e28c88a555227a892554a23e4aa044b8975f9c53ac3)
(k 7 11 0x9761d5d1b04bc26aead0e64584ed1a9ea95760a143ab48d5784a91abb2bcbf7ec1c22d362cd174cc85a02b552bbc212b54582ab2756c252e29452ad5760fd4252e468875a9c45155a1a53a5289712e9d84c84849525b53d5a8ca14b7d12f2f4a9d28114b49d1d8392789a855ef3)))
(br 136
(br 82
(k 7 12 0x23ad113a892067e88b89d83a2c44a3ab509d408d28eb44c3a5893bcdd223a8b2d434a16d12524e92d2766ec37ba0c2b4f225e61a4481a9c8eba4e60f342cf7a1cb4fd408ef2d445b0c74add1e3a53a970a377830e6b131874b818b5095a8b0deeab)
(br 90
(k 7 10 0x10d0858f6f7578819437ba3e7b7590d2744a8714e97587451ae4bc7b7590361897c34eb3102cccb45554798c3819317b8f747dd75d4e9650f775d1440c6bbde524e9575d568eb2baa8843a2bde1a6908f388435d6714e88f9a43acdd131d)
(br 78
(k 6 9 0x7bbacb30f768abc2cdeec31d6348f73ad175b879a9c7bb455e3ad03116f761a5c47453e4ea3b0e06296a3a9ec37baac77a0e24a459a445c7450d4b8b916c37b8913ad1d08fa7b0e06bf)
(k 7 10 0x2e8c37eafc41ca1986f742d06af2ac44cf75586b88b48a8c4babcab3a90d3f4579d430c799eeaf4b97e5d4ab0430cd21e6af15f17344ea3dce91d224c9b7b94cd10819ee5d61a5556186869a47ea3a23af74d9d6755faa46b93b9883d94eeb12eafa287b216ab488ab17e40cf755c94a28eb869571729652c5bd152e55b44d2ad))))
(br 142
(br 82
(k 7 13 0xf341c304ab488ab509130320f2f20e81883a06fd4898211751d574791741d070368a8c4cdfa305d627444897a3aac304a1a38a18ba3e07130511849b9568998873206ab23c5993345d1efd48836a3d823043062eab50bdc689820939eeb730ce69111785b049395785b45063f461bdc47a443ab0475b452e305423bd0b09e548aba9691304a18b89161bdd56e9)
(br 70
(k 7 12 0x1071d653e061aeaf3ac53957032ec4c7aa0e20f4b7e82af29a59c523246a39bc509833581a8c7a9fa8382e9fa9d13a949c438922f581afc48844cc491548715a848adc99a2eaf508a3224a160bdc868ef7e8a34ce162444dca248aa42be2e45a844d55e4e54655b05eee9)
(k 7 12 0x848715b891558f50f740d173124e839d67ba06915fa74458932ad1208b5b9c53ab51223dd563056a17e1a2fd4bcdc7b8eb40c38bde622fce968c34246061d2917baad523a4818f7858a33acf79ba3c24b137ba06ab09cbadd30d508f53a4578af2267bb0d2e1368b30d7e1ef0d5a9c43a57e9116a9c849bde4a74a843ad03899d241d035fb453a75)))
(br 148
(br 82
(k 7 10 0xbb49ceb0c2379a21a56a275860c1346bae946bdc998d17788bcb456ccdea2675d749435444b6a2f50c1346bb4f15b457bc2c4e91a0599a67ad12e93d6086108348c5ca712a4192e46b455b0310345e9622e53d2c8ba8d5a4ccb33cc59c0d2a4cd17748308749534f37ccd177b9031664a9337abdd86fd)
(br 70
(br 122
(k 6 9 0xb72bc819035fa2c899e62fe06a729681b0c8185794e712446199828d5e399c4612462ead059408f740c979517bc34e2b5)
(k 7 10 0x13342c4bce957bcc17e56c9d2214674ccdae30de6fd0c3a28919ae61d5e624c45a95ad71825bbae9612e8ba4ec3048d5e3e5164eeb5f8a2a868115aaed1c50d4e2ad231789c0c15b51344d21c485b046095a5bb443ad8268a3e8a15e5ba7460b5ce91a26bab5221c4e9574fd28f0d2a2ad14326e1a56ade62f7))
(k 6 9 0xc329c7ba16af216d10eb35e063d65a3dcf586ad49d92542c6ba4e61bf5034887b90368d0c30e067ec7ce9a28bf06a86ad5ea9d)))
(br 64
(k 7 11 0x9d75c2416a972edde75c043d51a297130d74527586f72ae28d3d6b89d1d66b9ea8d11a5853ac38bc0c152c37b850a761230e06f308ba94b530d2f44ca99eaa2bde5a22e57987211ae7acbd130c357ba4a9a9ea29eaf7468a32bd030b5a18b56bbdd3b0b)
(k 7 9 0xeb3bc4ec0c2d53a4f88f2067baac7aa067ba7587170c34789f30d3af3236478569e468a447235cf715755c5d09344a30b117758ef3ae0230c2731355c5dee236d710e619eef311330cf5558bf1862ad2313b0c5e062d460b0cd11a230d227adc4ae939a78f5ab8a568946168d)))))))
(br 145
(br 106
(k 7 12 0x5b92e426ae24499284b302b52335b3a5e4f010974d8e93f422d178dc054a1fc9793bbcf31094f90926c48c9cfe16e54a445aa949b4588090146a944c51a9b5d927234908ed1da7f93a855f070b7509070999ec064e2850152848c950d0a4ad65e9ac061225c5ac945468e93c340ee8d5283ba64a30fa975ac0587030a1242ad2d61a4445095b1f0b750c9451a7b0d8185bba45bad612eb)
(br 85
(k 6 9 0x49c44c51a66f59b90d26b0113989bd64f0b10122af54b8d78d8f51229793bbc445019389391d98bbc93c054a097779179ad3c405325a88d6897c4767a5fc9dea25498c5c9e8bf86c9d8703)
(br 78
(br 129
(k 7 9 0x4aaa4768d14cab4262f52b50eb716e8d1da8ea847a91d508971fcef14a43cd662234a521da2257554950d4c622b50f530c869ea8d9485acc4912844b8c32451ad18e84c4a143c24aba4eeb30dda5545154b53cfb25434a5cc622bf)
(k 7 12 0x4b8af2d49124ed17ac2c989a24682be962d4bf93c75ea4e51b051a6d7e46d445fbf45f86357c9ddb070977e898c1c4dc343d57e10e6b93d6aa3998a51371d21ad78d87696a7f25e4eef0b39385ac4c5bc252e4453d49442642f52855ef31a290a4e4c4d13a4b58885ba152711132899afdd2ef868ad26c7aa4aaaa622b4b56bcd4428533d42ecac97a6ee94bade12eb))
(br 64
(br 90
(k 6 9 0x15376c2483cf4799de85a12d11e681a132521240d0b94bd4294d79aa37011ea848eb28f039489747e2228c5192e690a325ce250d1493c25db0d)
(k 7 12 0x254af206b70ef1de85bd5035190d3d55ec1109688fd187297a92d3f49b1f6020c342616fd74a944461a28d13808eb14a7eb0dd2a9252888759eaa360874c450d40552bf0e92530d6090154894bd44e5865b8a38dc0430e0249d0b4d5397eba54a8d20675886bad764055e12e4b53d5d8bb8dc054a405099a90322644ceb5d95f0d48486c25daa1))
(br 134
(br 70
(k 6 9 0x1d7212022ed423ada359514f51d677868942bf28e0674c7420757988ef40ceb3a531608abc0da329056d9cbf9392723aa2d444dcc60e26ddeed)
(k 7 11 0x214d1071819a2975484c4d175aa444cea975a825ccaeb0b775ba5431d09f25d5a06534917344ea975491f12e755ac441df2f12e3ca7d5a186955a8eb2bc5fa6c579d69f09fa892f27e4e77a1d42ed101444c13e8a916f036890b3bcaf2dc57986a93290b3bc7ac0ceb2ae97c255a4244fbac89a4ea88eb26e8a49c9b84bb4819073ad7689c754246ceb40c898f5859138e9bc3ad0640d0f1f16e93c256a99))
(br 141
(k 7 14 0x4daa4ad0ad206d1778d1056d65fa8e9db31839d20b26888b28e2e22d17146d1aca96028d20e80901abad4202d74253240e3a41c45bbd035290976a844b552568818fd474ed83cc501216548fd52ba51a2027d10ed724a1db0398a03575a881a3a8d1318191d83a9484bb542490889a31d5495a152448ed43a8c76a5477a02995a83bd03929d226c8b4cc74ed509493a5074051a65)
(k 7 11 0x10942c345fa8d09990845aa4a325c4ba65a21d24cc250750c742aa4ca8612ed07f2aa77a5e4f11152569034a83ea64a91da951de85ab47793d3d4b3a7ad1818f53a616a54b90923e93c0c21da27ac2d6a2b53134468bd43f4a36090b5bba51a25c871fac30b561bb46192d2b6169920640d5a689d27aa34cb29)))))))
(br 150
(br 90
(br 133
(k 7 12 0xd557976b326f2b0d1529111764bc85aeef12f0e725a28acc9586f90979091d35542127a28fb119281023bd655e61b54a1a8a574871186840abca568bdc4be8a30df218649d5f459a95749d1152c04305f2565014c80da8f60cdcacaac235a32952852d6451be4979ee68ca502f5)
(br 131
(k 5 9 0x3d4514a5979453dc44ed073a288d2ddeaf90a59b8a507d52cc4d18dc7424ea15794ad5)
(k 7 13 0x475298983d56f177c80c67b17f2b93c4602eb08d9d711868515d652cbe02ef0a980868a3481186d5868ed242206c268ca51d8990d1f46a9a22acd59294b3566230cd58693c476ba11e9924d3593886cec3ed0d134b8d53443ec9501a58c326ed75499449e4a4ce1a988c32bc7d4c686167272a6267b88bdc939de4de564dc1ee23272963548f9588f59bde26f3)))
(br 80
(k 7 12 0x1ee79820d764bc861680a94242d7779ee2272780cd475a1629527839211d644c89d655f0d7b90b12557c4c57c55e6d506a9d3137b845e6268c6cd583c74b0a4a525aa26c7d5f9662ec49d5f371665d8a3608a5234b32dc931b1661fd6e49d5ed583bb43560e41e3a42c6ac1d5e24224b0b7baadae46c5bb548dc0449c5dd6f9)
(br 95
(k 6 9 0x20eed1864dc44244f526d4626cf57789ba8dd6c11d63dd17468eb7c80ff137ba45aaad0e911ad18e87ca6d1310d949f288b0c3e9d31d7b8f908d8e68d68c760ea9)
(br 85
(k 7 12 0x112ed44501113689257c861a8c5655e39ccdea435133e457a264355751bd62e3d47aaa71393c2c22e889e4959382032745cb74890152885a45ae738d90b51bbc74a1a132b34751326c4cb5c3a50d998d5474a5c4626af111222e9404ca44d1229f114ab0d522248ba2244513310c38b8c324616f54054a09986a629b35c4c8f54c62ea5125859134cc2796699888f51ea89d9d318ba455af7)
(k 7 11 0xd189a2e22ead7c91180bac2b52b88a1a434f58bbbc2062644d521d317152265a30d152222a93287b40c4d5e4443d5114cc345494b175b868c3419532435a288c4c869ab1756bdc3bc49e6f2b88897a6e770ad9bcae26f3089abdee80880c9c39b5c7bc4d5a205010fa52b05ea44c3dd1357c345186095b5189bd62e354a50a97bc3444d5252c045793752bd5870b)))))
(br 155
(br 90
(br 123
(k 7 11 0x3b4f914b1d0c33544bbb64227a98bb4f5949290af1668756cd427cc5f2143350d598aa63b130f5948f9928a18ec2ca8a3a9489749dda3548d30c46953291531d23a94c2cdf0d0d71f64a869a215e6bc94578fa52b44a5a67314349e3446188756a3b25434cb11)
(br 117
(k 6 9 0x8d11b1d1ea147255496e2628d262a989be46a837a8cbf11b138e93949e5276c3456889cc4e24bd1d6887aa36733cd6e4bca3475df09)
(k 7 10 0x127051c95862b4a1848af8992f09ea314733227277ac2c8594b49e3a1cc3d61654a8c5babdf21ccaf0fe418bf39c9ddb0712788a3a4761611d9e91156b5e1a2670b24f1d7a8a312f2176f8da66731da2fe3b272a68ea1652ce651a5e12ef0ef848a94ae264266623a90c1c61c444794e143214f4fe3bd2f091662232b4bc4e4ef3)))
(br 80
(br 124
(k 7 10 0x3546f3b4b716e79c245bc5c166f7928af28e123ddaf0b0b73b63616e4d9963a848d557c1c438eb2587ba36994266a1b4429331d1aa7d15e8d26a7b90b99a36ad37884a42af1d64d55f3d408a2a3a98a864c45152e42d866af715315e634d863a1baddb13)
(k 7 11 0xeb42c85c244bd0b21679d3612a5212799ef3524241e2a3dceb86b542ddd612e59c8459ba4a320e84afdde424eb0b784ba5137991318d352662be162be0e4e4bf899bc98837c2dd2a57bc74a991a2bdaa1671b8e84392757913234899319db54abc7536f78682464e7f0bf8ebdc93abe0e12757c1c41a6621d66ef24ef31365bbae12ed))
(br 95
(k 7 12 0x3b55a549fc76a36999cc52dfa889252b4a97ca8c93898a2268c6c8da6693a443f4d18da4e3f666a98e899c75ea4a51d444ed1464cddaad84bbc4089d619131831d46886bb486b0c4d92246b05562441f6268d56913226f91f261c44748751868d989254ccc388c7552f71ea0f29d2a61a43612266749522a5a260c351a16e9d1137baa4344c186a363a425da226a91da2dced8a889cd4b784ab5f2eb)
(br 123
(k 7 11 0x1f3250ad98bb46086a95333948ad15a61944d576c34869ea748d5998e96193913546952e93f63a0dead7c8c11ab312550d14a4c53648ab5db1323a8687aca474c750d9990d61830e6a1faa92b4de911f21b6b29ab04329511875928a064b0b1365489d2a45495a619291335c8ec944dc34858a98eba53247435d5af9077ab522d576832c944dc345287f22486a3a7754ba58711)
(k 6 10 0x26656be42255e25d5afd1f2345ea434998c1266d1aca2ef5518d13f43b947338988ea8c16e8313a469dd5f3314a6bc6dd30b068c450d07956c264e08d76a223a6163a63a738d884c2d46ef)))))
(br 95
(br 165
(br 123
(k 7 11 0xf5202c3202d50ad2629d09b6aa864aed046d52c39285a9522a5222445b50c94548d55acc626f90e961853d1af58b8a92b44d925988faed15af589ca4928794d892ccdd626c91038ab5262a4f67d8980fb254eaa492ad5871110a4891a3d5253a474c447e96e46cc53a11e88c944e8fa46cc498a22e95492511211ea93ecc4f55a90740c8d89b92c4d431d)
(br 131
(k 7 9 0x2631b0b781a748e843c0cfa1a55a23a98c0d3b1116a54909408934ec498569cd6f318dbe45396a569094091d09b21d430909b5191d4592f54d1d39cc53aed0a7048ade12ad0a793ad4e60a331212b52851612749ab576d5)
(k 7 11 0x1cc838b88388c9c6aa230108d4a62ef507d948a38883eab4a176c2415b1180a120817cd1c889db2789bac426528893154c7696f1d11a1da8d2052e3f50e5bca63e22c404f59a9de8708730dda4087ac751aa722a888ef849ea8e88d222a961a5c274438e6ad2861215a50c95d6475eab7978329a250c95090a94d64a4d602c323a9e88f2a64a1a28d24a9eaa6529ac4c2763a3f48d2de522048d9abd62f03)))
(br 131
(k 5 6 0x113938a2c9e07111095d913426064c5098dbe499843c0d278992b4cc5d8d593cee12ed)
(k 7 12 0x44d113b4a3a3e1f45bab49a96a8d8dbe4849aa0a193c25da09f9dc9e22ef0c38088f9bc7aadc84b543e9276189d849270d193a75ea8194894c7c86894a629d2d63ec315129c8797898cd4569832993c4c4e834ca55a50c25da3d44090f131224b93543929758ad286120faa961c7df210e21c9d759872f091a289f41c9e2303)))
(br 119
(k 6 9 0x7ac1c9a9354f5ab0104f62e97d354a4be6a2ac8bd85312b420dae43a85db0912b3ea02688989a492cbe120d2ad23c494ca20e569d355d711)
(br 131
(k 6 10 0x24c4763621daabb13a6aabc126d579a3a88931769cc3e6623e6421f4f53463a8d2222631b3563aa9242888993891d6887abe5114088e9da7c9cc8ea4e3623a889cd3a13a989f4ad08357a85aab7)
(br 129
(k 7 12 0x35440ca51d3b475c441ef1192a6256889a1d4210ead80888c4d3122f0138cd456913227317c9ea4d6021f4f52da7ab463a8d22644e6235c619d6f980875ab6220fa6ba849e823d16f78da53310ab1b9134bb463aa90d18e8731423463e87849d66b91d0f794c5deab7)
(k 7 12 0x12740445d279482bc8725e8f131eb177c91f24f11808b784bac928102d5929297ac9e1213543abc9703dd16221ea7b94c9e26f3050ce246838ab53176ca4928ed2b662f9054cf52550a631d8991b0c39ac5e02344344ad3dcc449d354c55b0111223c4495a7b938d109ead5b87d54c9622f7))))))))))))
(br 121
(br 99
(br 82
(br 140
(br 151
(k 7 12 0x9dbb49315d879e44edde4744e5dab9216ad23a5c204c13452a14e81344b23468615af725295988d122cf73591e8d2a2688969aa8115ad1aa8ad98b4c43e26848ad6a80df13aea360a1b46f2bab69ae3aa1)
(br 123
(k 5 8 0x15a792ac296a1c3e627b42c186862bc8f8986f23caec3e628d057a1eab4486f06fa79ad431d)
(br 130
(k 5 7 0x85a3c9f23a23aa12ce77070f629caf23d1a23d4f8e8931ad3f27)
(k 7 13 0x1431722f111aa938d58bbec3bc7ec3cf6204c13451a1ec87a769722e43caf4593b6894e8d88846cedda1169da1e612768125a7ea85aa9508d20e6fa78fd4ccfb26288bb4d5778fb41c56c453e3f488d761e791177d8a3bbe165554b878951318bcb4ad6a893beddb2110e23556142d50fd50c748d378a12351e11aa742d4757853dab350d146ca4a7abb1d11a6ad1e1f13))))
(br 122
(k 7 10 0x544fa9891f173444c62e68884bbe6eab0b790a264b52a16f2121695558d11a3212551a3052d16593cc4778a746c84f30f11743c4fc9cf243d1744dfa25a94a55138588bd2c68c4caf90f9ac851afb087cc559217294aa9643d150f3093453197897c242be5f070ba56c3e42d3)
(br 104
(k 7 13 0x2164b434c8d98d341dc73a6c9e0e89927142aa91b354b61f211552855a12f83b4c93893bbe42fba6c2442dde4b887698254daef12a35c1c55c4d1b1105086b46c1c4bbbe4243e271d109474e693abe474478de8da789dc2e5e7d93b21e546962dd2f1d1264f92f278392742c87a362705)
(br 152
(k 7 10 0x12f14e4483191aa756c3c53a664b884d354225ca15b8f94744fcb45dc8c7b92b0f4689311597a9da707076a562225ed38484aa5c3565a8ea84d3838791fa3d91a6aa561eef11545d0e1de4a51b154a8ef43c87a4e83a7c8ba0e87be6421aa468fda3c3e26fb)
(br 92
(k 6 8 0x8ea845865f0543c4254225f096992187bbc29b213c9a61f4ed8294307093c16c24544bca58210785c55420de43c2c41e162847993a7e42fb)
(br 86
(k 7 11 0x45487c846983b8f69521c79aac44293218792f6992f50c248488d25a798884b94269c264245493a1321a4c1c8491749d371334de1293d5642fb0fb3b90e284c60df2d3ee167e8af15f6121e1be9e53d251b13)
(k 7 9 0x10f7d8d32360f210fb858fb469fac12424861e425154864e4251d778469fa894ac21d1a474f97ed3e2622a90a134d4b45391620a96a6e7d35c760e42493a1646c4c44e4249c93c55214269a1e46b96c1eaaa1)))))))
(br 92
(k 7 12 0x83a330509d2ce1e6992e2743d6826890274a5c3a502a18e8f7768a795f2b0b34ec644e87d50c1e0ab7074c24da7e874a32971d2a18e883a5f1910792824683278a9178cbedda0d153e4efb13b190ed4a93a509272428ea4f0b3ec1e0a9f)
(br 87
(br 80
(k 7 10 0x12544c4087d4c882a6b15469aae903ea7e0a44df210731a267d2b53226483a0474c9c3f903136a904469154248590746c15322428cc1daa952164551729f277d83ea648ab54a7be64a265053e48a9f2d58988d11b053563287)
(br 85
(k 6 9 0x9d182f5182e92327d91d748ed50cfb23a88ba53a8924e7481a45144c44814e8e90f574a27171d2fb46b14489118a845d0962c451295)
(br 70
(k 6 11 0x4647d9493ee263ecc11ee899f6ad8c98a2752f2ddea5d08bab5f63ecc5898ad314c18c9193edea8722a369125147d60a544751144888b162a46582e9)
(k 7 12 0x568ed4a8e922e9392a21e83a4f5590a26ad4cbec7b95a3141db1990a0a205d29d2323ee42ad11976a0a954f919084c8632ad6aa0c3b5057d9d253d272332f25440a22e96288c9f6ed569072b56e464e92b5aa04ad560e485f6ad04e9da8920e7c9f6424852b253a532d3))))
(br 122
(k 7 12 0x7cbecd3234bb121b5a6a45cfb43df2ad10f10f0d71790a355a4748d20ed34eadc3bd3a11742e6a9d5343161e85b050214f43d12c12448994e68a763a0d6ad28e29a98944919a902fb10248a9c85a2687b451a23487a2ec1216898b72362e4851387ab5f2ab)
(br 132
(br 86
(k 7 11 0xa084861eef44cd2ab27c879370e721123135585d21d3ef913e55bb444c87aa92144d56314a09f5a6243070e7251224d6a31387838d5490be5414d5f626a791379a8efa0a1d42991131764b9e5324f8838972661f214bce61ed2f1571348853e4efb13e97c650ed5)
(k 7 10 0x7eaac2453e25556c51da1f64a15648c74919f5d2504505d31d62a64558b721e55a45660c53a532b30913a61eb70d1a6a623451348aae4e2dc5ba1d2e9d03fadcab74895adc4ad195b9460a20eb712e871cd0216e731075b9f4877c84ddd31d1de3a47f5b91d1f677a0f415d9f532a1))
(br 137
(k 7 10 0x1fb4f43a8453922284fb43ab43f8828f923ac1879f54e068c165f2d12e91105938509a26f8598a7d5987f25a97a5c1fd0ea10fefb12e1bd230f56a642b43e542354f9569fc889f2c505f308c168a369e0ad3fc9d0f0de87d2d22ab)
(k 7 12 0x3b455c4485a0e15afb2562a156950ef5596ead316235922a3b60e4661e1da53cc42acf62ad3f2507b235564f94e27ddb1988d2c92a0e8ccbc8c82356f293561e13e46ade22e91662cc83adcab07f5596e83a841430f55c65ee1665b957111662351955850d3c4bc644ba66d15bc3dd31d)))))))
(br 123
(br 135
(br 106
(k 5 8 0x18e3e486273d0a72258612ea93f57245c89be55b310fe285532502a63a975c875c944bc855ee9)
(br 92
(k 6 9 0x262892cd1e4dd2f1d13d47502c31d659a0a23e9741ca5ace3ab72628c9051874d9089e94b53d57aec64e99490716f3d143310c19e88f2cea225c8b97445d2e4f98c644c5525b93650ba63aa5)
(br 148
(k 7 12 0xf956c4c89cf475a26d10329a2c3599d72505bd2dd63ae3e14b1316e5293aeb09d5b94b1d59c64548972345bb0d3a192a93f4294f2648a629536b73e8aec646194afd4a84f632a52dc5ba35a226cb7234464e6a556cc4598af1829b5588d42c34531ae96353e7b195282067a8c93d5abac4748d9884ed06478fa699ea956ee9)
(k 7 11 0xc392c44505d652c64618eb44cc34b8a1bad3b5bc842671d8c8245671d92a6251c31525464f99aa634b89aac59936242f91d262c762641456c845254162c745063b25758f91f45a966eb648f94748ec4d5623274d7446b4418e5e235353f51937a9c3a4aec64d159a3d4a296a7125549194ba2c4451d4949d112ab3facd8737))))
(br 140
(br 87
(br 85
(k 5 7 0x10bad8e952982770c5a4cac8e98214b4f475d21824754b4f50945474972168ea951f17)
(k 7 10 0x12b1115068a8ec5c45c1c99a568bbac60846b045aa5d0212a54bac4a8e946b044892ab3948eb11f8ba5c41acd3ac30eb4889ec1c58696eb4e82ccca919487ea247ea4475982448ca62a349da2b244a8c17482362ec128661a2885d0c25c8daeba444861a5686475d3454093d11a950f685d842d502488c3454782da253aa5))
(br 71
(k 7 11 0x5ba5c474ab0ed89b2522b315613b113b48d4756e24593310988b559d3e3a12e59c756e1573116e9716e55acddab917211b175b8b72cca2ad592eb1179e88b3b4d1b2837ca53551cf62d495add1a49c50bae5e25aae8b53b6a3135161623e97d454b1d2152814c5721b4811728b50d3e3aa5)
(k 7 11 0x24c8716c6194a2957214b2b172b35ba0c14b98aacb989941474c923aa511681b0e6e3a48ea84409865cb045cc1c193454a4e6475563b51d5ccc69e6f18614259bb5722e4b35283993ac313aa5538b91d6c91669493a5cb0c948a14093a28572a54bcbc295661d69d2cd861cc21d864754b3714a40d866f538eb28aa52b61a47559854d8e06c34b881a6c832623b57245cb3618a2d6e3a97129989bd6f1f)))
(br 130
(k 7 10 0xb90d58e8c12867a6885bc742db2f5296f215cc1c6a9456185bc754230c3e582a50c112eb5296a28923a3e54aa19e846a9429ca912ea539b0da21bc9713a4d86f4bb0c90a9427a97618b30de97a0add731f)
(br 100
(k 6 9 0x62b0ceb4c5030fa44861cdd8b1105796eeb908c588c1c90a5a0919abf52d509213e47c9c46a9f21ecd53e542fd9e857d4f1f23e623f44395e156891f34f47c458b13)
(br 150
(k 7 11 0xaf2dc3456e4dd866aaa447c8f356622dda2a52263e4ca34517399176aab4528b39b88b45c89890a268ea2c3b64e6383abdaaa110e44586132b32271f3a652222c509957c94d1408759d3111da3a62313478ad23a52a84e96aad411e29e7757c96221f2af3a62e142a5117afcc4529223face26ab)
(br 155
(k 7 10 0x44d1d10e44cde1fa8e90e37a5d72d5035663137e913908609bc8f8ea942b6260c176c4e523542067f85b0e4a30cd53e493c1e422431314b078e874a1c74a94207253a4fec388ad40b3284fe166b947c9616122b31870323a8f052a3e3ae9889310a14c55a62be41f2b32da3c186b32d9fe26ab)
(k 7 10 0xb3769d2af89ca4898a17cc941bc62abc8f8986ad454983c746891d83894abc2351f137488ea3c2758623a8f5b956af92c44274b9445d21f22e63b031d268c463e28ac52a4599f30b11e1d7274ec440fec3599f303928c534490a3a9d11d3eb546aae60e2cd0324e172b3a7c2c7cc5c23b2b859318bba55741)))))))
(br 119
(br 116
(br 132
(k 7 11 0x12f0f5c89ba849ba5d6e1158bb4c25e6f0f55c746284c4f2b74e96a47440c979ba7557110b72ce6e47556059d566f114ea6416ad10ab909a3359e9114e825e97908b993bec8ba4e97b4c90a4f0f1a699a2293cde9a17225ca19bc3c5ca6ed326ea2c663aa5)
(br 142
(k 6 11 0x11911f4dd2e69a4f110b325d6e25c8c91a509ccb35284badc2356ea5948a08a59ec8c2bc734c94a68d0d3755827a97408ba52abdaa102528fa9894490994558851f49ea052f410d5a0a85730f)
(k 7 12 0x2bcb913a2e4af55ca49395e8d094c564e991450b34564f0f57825e7b0f0a13ec5572d524e49c93d349eb561e5150f8590324ea2881a1f3149eba27681a4e831f6af9eca451d3342d5e4e8819eb56323045c93d6a88f2e4d57dc9c4a61e4a4d57dcc62aa5099598b74d8b749c6996f452ad5e43c2bab787ced4515e3d8d14f96a0faaf46c9d4b11)))
(br 67
(br 129
(k 7 9 0x28eab26ea3a3e99a94265663555a4451952c9c7e869a2c7d3b62a4a485a945ab5632b924a4a6162ae2a1415a9176f8cbd4506329495985827e6ea0d64698b52ae833d938a132452ad66614ab53265f09)
(br 105
(k 6 9 0x11722f09099c2444a3311939474ce2e2229d24ed583abc1aaa58c927242f58393b1128394b27888ed41ca584ad48b9fa4250720e8a88b9274d84cbd4a09ecc62a90c1c8bbf5aab9)
(br 147
(k 7 11 0x142b92b4b52825061288a2a4251145547a5aac324d5599095a8b593d15a50d06c709559fcb9ad644484a0e739d88cc1c6a8ed5cc5511292a693b9e8ad2acb9a0c26c6455190d1acc2511a5a5caa88fc968222b2541c143338abeeb24b5230917687b649ab191021fd22fb246839099d8ab92d067a20f2320e9294341464a6a2afb90884a0e6acce96af)
(k 7 12 0x8891141e626b22a233177e91583ae4235418b835a94c983bd45647d9786b26aa0a862f090a13ee324844c5da6ac660e8a9373ee13332329d8fd27290c1d11456461f721233458f91514f85a128ca0e8aa0c7ec8cfb999194cc14c577d9ea2833d1431984c5c528a14e972495216ac1e96af))))
(br 74
(br 87
(k 6 8 0xb34a48893a5ca7c3b862c45120e6578a8ed4452eab216485114668a4644bc2c8c9ea8d94890a228d42d56a504964f214661e486161431926634c8da2c860ed5)
(br 82
(k 7 13 0x1a6509cc889a248c9c608c1819a634c7dae5769f08c99246926734586722c8592273879dca1a5697a3e859363b64e1768135490a128cae6763542987b9dae53e5150b2169b1733b378988870f42d5642d2f1726aa849ba861a2b93567b0f1824092f42d726acec9697)
(k 7 11 0xd527c4baac25d569b1a6142ed4f87dab4b52cd320814bad41f65247acd9210343ce7371a71749c0f33d44498a7b2987a5d570909755a5222a59aac59ca53212e47ad421f2747acc424a0c3d0b4baad92f51193ec24ea15d8a14ba7c4baadda22e948a198bf41dc977e89722e7a25ddb190d383898d353d87c85aab9)))
(br 60
(br 92
(k 7 10 0x25c9f9a885a0f210db09a689f7ea0453662424f61f61ac9384a5e5e1764bc861643c9392e7b15a2b6b23ee9b154fa9483a065061212e9309793a069f978ab1414badc49e128a9178ca7e96ed1297e961126a7d062a49c285fa25ddb4b12e2ce833d8c88ba5e42d5)
(br 122
(k 6 9 0xee424d14baac4b966608b34dc398c13b8ad4baae8208b13d2ead12eb394a64598609dc84a2e9755b242ecab3b8c12049d22e85aad2ea5)
(k 7 13 0x1324facc3f856cf52eab0a12756e55a6c9490f90897888d32ecb725e320d52ad5a9714256a7e4e2dc9d2ae62a501cc2bcdc9d4bab4b34c8b50fab3648ad4f907454bb073a5c0c0da9b244a09ce6e94c3c5693a3267a1f473a5a5d6e1cd0322ed349c6890f56a5d562627d16e55a8497a161ed0b55ab54b09)))
(br 53
(br 144
(k 6 8 0x2ccb72d425d6a5596e7313a41d32f516e9394b3ed76698d5156f516e4e956d12852ea509f408a12d4d323284a1697529aab9)
(k 7 12 0x52aec5d9fc5a97234d4a8f0bb4685cc9d429f1193454a23268ad6121924eacc23d9252ad5ea27c8cb54425a249d4b8ca9572970b32dc93aac409a2b58482470355a04275665b9a6247035588497481c756a990ab8bb25ea08ca7cb7768fd6aa5c69a4e81aad721932935483a2a8b8d384bd45596a5d9a6890c18c9035596a69ae424eb534e1225e9781b454b3d))
(br 46
(br 144
(k 7 10 0x16e9d1294bab45696a7d15a4e93e23a68c3d5643c7d2cd32f51764f839c3cbb5b86a9f4126d37d9093ed566aab52ea513e0811f6825ac745ab547d96aa54bae4205aa558ad5b85052eb94f8a2ab4f54682cc9756ca53220e6a8e74b24683c9c50dea4d63245d093ee7a974e83ed1a6aab444c6455bd54aaf)
(k 6 7 0x52992bb16a599767f1665485ac9c93b4d4a8f131464f5468ad69a7c5688cab54a14aad8491d46452c257223d291824e91e5ca95ea97))
(k 7 11 0x769aaad0817a86a956b52b55e11d55a043e902d55ca5c59d574dd562b4b55b8b56a9929b0af6a89b0f6af649273d425e1e9b24a7dabd562d476902971313eb256e9d07d2b6b0956ad8484ea244a5f6699927d08bbee526aab55e2cd0716e4e9570f7aa642ae1e5d8d5106d332444ad444aad5e274d11aa7d1aaad2321aa7d5aae52e1f45ac743ec2d6ea5)))))))
(br 131
(br 106
(br 87
(br 80
(k 6 7 0x9d27a7d0de3f94b3dc4c45da61dab911a30a963214ca5acc6393a1c93a5a9286342c398c727908ed12776a5a9ea963295)
(k 7 12 0xfac913a5c8fb051920fab982840a74b903dc8ca58c9a6ad21625e4e52da67d9093c495a613d4e91a7112e48ae420c8d90ab63e2e44bab56616a64a0b49123250979389169cf4fa5d0b52e642929058594b25e4e698ad13a591174bc7cb38ca1c928a0b4e125248f89eae64f418294120429c6f45d031f2ce3211b272828f86f20d6719127039d1cb345aa93d3e892d15278fb4e4295))
(br 79
(k 7 10 0x21c232ed50bac28632a524e4391925d4a4d88492790c3ca091a508f217ca54bc65d6ad14a4b852c641f48952cc51abb0f23b51d509521e51624c3b4f24f4ad3b4e3192a52e3ec4746d12aed8ca5d76b9)
(br 83
(k 7 9 0x14b2f4cc212fb3f92f244a54bc9c2ce321526f8291f5abac24282c7c52cbd2e11b311274665f097daec8ea12475279087d26c84a62872420e72f98a957622e97a951525f092127588b52c855ad30eb1f4a54582948d98dec24dd613c46974fa52c855a24e7d295670f)
(k 7 11 0x23e9523a2244bdd6439c63229435c7542b5076c647d7590b25e84c648f8ff2743acc8c84da3245da6a543e621daa5939311a7411451f6828bc84a0a2e3b4a597c65d626c7f13169a332f24e8cc3e12ad21226c98b4e42464d31197d893cf51d50a047d94217d7648616a524e09f27b3a564254190a4e5e0ed2a3179ec648ca8315283051a65aa83218f89ec648eaa61eb9))))
(br 92
(k 7 11 0x2168ccbc43c82c7cf643d1f8e83e8baa92a2458a2bec82b44be47542d3978ed3ec8ca0b1f85a948ca1634d0f2863a12e50a97197693d3b49d11f49e7a7d09d6987d57c2c2045da089768c760ab7121454f250a3212e5d8e893bec8aa4a43892c2d2aa11274b9d625ca19e849a2efb10e4aa869719769210de4cd4a2ecf4a09a31d266465d62864eed2429d22a285619c8d14ce422a43c8bab7a09f60a9f)
(br 78
(br 87
(br 144
(k 6 10 0x952267a9428707d648a75288d4fc9c3ec52a0e662de962cf2725f4b6993c7d9456990f0b52347da2b4d6e14309648f54654a73119285922347b21d3247d0b4f8871cd6e97)
(k 7 10 0x4e41ed2f9e8c923287416735124a4262f410c528325b3a2f1107dc251d4648cc16a220c8d1ea62a3281a092331469c948bc6623451da64821d4262b2493bee1232497a26ed8c862a334b34e2225e8cce47d9422833d3ec9e0b61))
(k 7 11 0x1373d3448ebd447d9252c6411f3d5a72110faac4532ad10f3d532b31097d94144521878eb3d51d6988c86b0d6d368ad54a2950922210f2f1ee12c564a9c90a12889da40c528910cea53cc9c87906eb0fa75a5d6662a7c4b91d698529d71121e4fc24f212748e067f47d0e3ad1d4660a1eb5f34c4151d9bbad1f1274b9d69f0f5a09592127ad051d9bc3e42b7))
(br 155
(br 79
(k 4 5 0x4b9f4a10953454ac1142c5)
(k 7 13 0x1ea50ad485acc4265e8786f39ab43d4304de4f5027d5a966c90a934d1942e5e878a3c3d2f42d02a511d699033acde284c5223033f87c9f4ad2351d87876a7a90d0490a1e41462cf44dc85133790ef907387909818812068769cbc7aa35924752f232474d32356a8152a9c4ba06758ad2842864a506127ca3b3d414285d7213f9255348ca827ccf4468f57c8b3284b5ab67da095b8ec8468c161eb7))
(br 64
(k 7 10 0x8caeca913252ad41dafb23ad34c8d33444151a47e3b1952a9c4b9f6698892556a0f944b4c46a3b1952abc4654a254972357623f2d1dafb4148ec644a9a28d6088d62a7c5788e95eb5296321f2b57a887415a20afa5ad58ab7)
(k 7 11 0x2d447d5a1053b64efb1114758a0bb214455ad353825a95aaad50507d90a22d30adac927b59dafb57a6460885c7d2f568b54648eb4d4e1f669a547d9a6ad11d60a231957a947a917569a22948d8c8a795f4b24e2be97215a8a795f4b1f33d11f4c8d152c85a608d52b460ab7))))))
(br 135
(br 106
(br 87
(k 7 11 0xb92ecf44168294a424a5219ea5424f21aa9219ec4c9089113b212e875c852b250812cc8f44c849d68a94a8f8a559c84ba5049ea96eb2cc5093d90a952b1907fa1875d1d13125c2d0cee27c6f29515a78811fc2662ad313e4c9022d4a152c9e7a23aa127434a344f5d681081aaa3a9ea9632e9)
(br 83
(k 7 10 0x8c8c92ae62285214c4fe2cdd7132621f64a30ca58c81bcfa52c855a4f113568469928911aad988b5224489d6ad9284c55aeb0971c53ac313144a96325d15a3e9d6489211a67ecc45092f19528fd4852512e6492146cc41fb31399210ba308e3314bc6586951423794a2949e93d8cbad6ae9)
(br 75
(k 7 11 0x13190ab4a085c9d64f5a871141485674361cf42b4b93c847e62fd4252afb1f650e2e2e4ad988b9a090929428459d067ab93c81749356bacc32942ccba4c62e56ae6423aca51fa45e7ab911f2ce42a091f1674798b0d2b191328488cc249e92d4f5418cbad6a137859dc5acf572e9)
(k 6 9 0x50bac3c942a50909e54a34ca124e790be52c6490c7dd6ad0a53e852cf52a5452512b31448958cb0c1e6323f5223a552b9))))
(br 148
(br 91
(k 7 13 0xb93acc31721669d619d652c645c9d624475973414c4d22cca5619317ccf5210a52cda3051a28591a18a4eace3a4d8975787d12e9d5c81f56a2329ea6e972d4929e53a6909ba5d3b1d13a26e6222c9ba96778ca35d616a3ca748ba4268cf44094f4594f3ba3468a9e9dc2c25da2344ae94f8ba44818c8d146c754ae9)
(br 83
(k 7 13 0x26c7c91a9110947c90c4d5a23ac5226ada487cab41cdf2c59e913688eb9288ec549b93668badd2992263ed139ea4a12a89a463209126e7a952747d23662c90d33f48d4a8ab568958c88c9ec2ec748d6889393d8c9ed1d235d2a509d1f5668284c90237a14a50a5428ca3889740a7432936294c99e9f49e3f5254644c91a40b14f2081294c99ec9c64b151924a8c91952bf468a6275a352ac3)
(br 87
(k 7 11 0x25a314fa4e95b1315a49cc518afb1331f9e891274ab2664a295138c974938815253d216a57d927294c38f8c39289730c608fd4451e7da3e59a16a58ca544690211ac13b95b53e2e2cd15136eb4c9171dc60922408fa69cf43b9668bc654ae9)
(k 7 11 0xc12a4b324e7e8c32aca5a4852bf67a950692058623e9b1fb3d52ae44c931528a58f89b23455a94aa87da4a6626ad14a09954a2c3a9564cace26132528c32960b1f166549565287d2b53d4cc4c9e1525594b274ab44574ad528b92945c94ac33c91749cc923e7587523662c30f6468c19798685a952a04ed1d862748123d4a8b186b389c64234b926d5626ca4a3a8d42d4ae9))))
(br 155
(br 79
(k 7 12 0x1f440ae48ca5a93a947c98252a6c5ca76234464f54e972976187d0f56093ac3294b99097449d224d840b05ea1eac10972ce6a88a7586305721128c9ea9d1214649eb9529e4609323d5f23f460a044c69ab95289b30ca514a61a5e2295266449864d9a2505730516e3e81bd5640c741e53a55c4522102459348f183055c9194445b9531d222a6c9ca68a6ade7a14e3bb063a810fa3b88359a7485ae54ae9)
(br 91
(k 7 11 0xc324b413e488a334b15a1869d318996891d528acb0c5992575d05653e4f21674147456932f927c845c84c94a5cacda3050792353a1f4912828ebd4b94b91d08f8eae56607d4cd04a0a341bca12354e1fc8fadc75d629b11243652228d42c4e87720c2da3d5215b5351a50c5ce642d2e45c754ae9)
(br 83
(br 97
(k 6 11 0x18c68c142248121482a428d3388d4f4f5167194b8b340cfe3d519344e65d08c9bd2e2a4c5464e61bcc9234fe9507acd4c5466062326f59a2e1fcc679)
(k 7 10 0x8eacc3e9367aa3ac10e68e87d8991d485eaf9056c8505a087ac85f21be3aeb1ea26c4bc2460bd6821cd13182f59789126c731ea817c8f546b247c84c903410c540c746998af97a8b33e48d475220c9236621be3b6740d36ab089cd6320c68f4451a2629ec5c5992c469fa6f0e6637c81cc8f5a98cab1fa304e98c9be3aa5))
(br 97
(k 6 10 0xb92a4de3f83e68e71264c145c4c5497226ab91fe7a11e8b222b38c823d6a5cd04657a974528a55c837a24b9222d146566791924150a2ccb929582424f5a6a2295)
(k 7 11 0x478deb31d2505211cc8f7aad4398f526a90bacaead13d1d7190e65051ef55a93d46566c907323dd24652f42c68a2f1d5c931445191d24793b651532f23474a3f1d1f8e91d28f20447616b937a9484a4221709476320fe859dc68c0c46c5c68a6295137217aa2642c7aa34468fe85c75d2ab)))))
(br 92
(k 7 12 0x2268586d2325d3f5869707a9273067a7e9366d3c879464ba9f1d23a48fb0d2e0972691ee94f81b497b5859d051ee95bc742e8a0c9c68a5d3e5b8c3898a0a7a9f27a49d1fa0addd3051165488cc5c54c9d0622d4249c9391c4d99c773c93148426e2a90d643a51f9ec140ba3cb0e8e1e47d9752627c4d9a28cb0e3f351d249a3f1d25e47d199088cc866b0b4b88fc850513e859214c4a18eba56ea5)
(br 85
(br 190
(k 7 11 0x4454ec342414ec388a5459c8464a3a14b2790c64224ad2964e53c9092252c9d2afb2824b88f314d19e84bd044792e53a44d14a92352c5293e12a2ea352e5bd0e42f527a0c526e4616e4bc8d1b417a891d042dd328b94e26da252d0c6293a52cf63ae90ee4d53d50d4b4b8a5cd54f13)
(k 7 11 0xc992a333d1218ca94968d19082762225592a792b0c9ea424d6320c9a6a9e4a14b3d16e4ba75d3090b39a8b34bc4c698fe26c95339213e53322a8c93d93a4292d04609f2a5a4289cd54e4952d4856e0c95067b27246a58b389cd41767a74a272d26a4f45bd0df246c852ef5))
(k 7 12 0xe975c9c5695c4699c7a85775844e6a908314f34192bad326491f08964c944cacc92bad863451113646c8459c654aa71f6899136894174861c144c99252c8448627099e830e27351325291b217a8a58ca5c8ca0a465252127a9d741119529274652575c45d24f5190539e5d72512e4694af547e42b7))))))
(br 139
(br 87
(br 116
(k 7 12 0x1ab0911b110eb4c91a42446b055741097226ab88cb4274ab8e8973ae222670b1d711468468899ea8d55cd51d23a93ca54a4248ea7aa53adab1923a4569e4ac4ebae224ad3d84b4c94860ca48acd51a4d52945532455212960e6a793ca54afb)
(br 74
(k 7 10 0xa2cb52334c7ca4608d62c44d596c4c6a8f929711216995a8c51118ac9d563b499354285aaf969c947ca4629e7ca3e5a3f440a3682f51da3b642a087aa7b457c87c94b3d14af594bec608753ac7db047e92242d82a594861c4e2213d4fc8c973ac42d562352f94a95da25c75a3d1f285ab19)
(br 67
(br 140
(k 6 10 0x25eeb21697a94a594127c8d919d623582c514184913858eb6aa8475c7c24ea5a7ab625c46a9696fb)
(k 7 11 0xb91f23ecf43e67aa12467cb1462a1644cc50977ecf65a4f6471f29e22b4f0992b4a55dcf64e49cb93148a9f33da5bec5064e91869b54b93681571162d2c64a22d344862d2c44b4df22dc50b14d375c94235923249d2825292e48ecf293e94b0b723696c91415aaad1e2d448d2d504f940982ab08d48b258a0e26292146d2df6f5))
(br 46
(k 7 12 0x3e4649a7250992956a18a46a3d92f50973144ba3e13191ea0e6c193bec50c699f64a12e4494b098c8758e65d9194bd163e13d46697450992969652d1af509f2967a92c9df72108b5a8a5c94478893153a225db4511f2d0c1619aa7ccf592145759f2f511647c651a324fd13a5291aad0c325a94b24e24a4949f34546bd414a5b47c64b94b82a48d316968923d5713)
(br 39
(k 7 11 0x15a48d2d7a94a4658697116b5047bd4c5a88a79f519316723ac894647e8faf51164793ac5a284ea04630fa479aa711f2c59e8d5a5b2485aac928ab0a57aad46a9da4d54b19a19190a54ea0c8c9a6898f8b9224ad119186f540a742753d4489d7a94556a65f63ecb91277dcf44f93a1d6d3325332516e25d3252bd4fb21)
(k 5 8 0x142f92167ca64515d616e1623df2c908f64894bd5194bb0c5a8f950b5423cd5a3a16ab))))))
(br 79
(br 117
(k 5 11 0x145354928e98fc8c56b4c528a8a835f55ca16a9d2a5850ccc1ace94b9435b8488f3a62319)
(k 7 11 0x1726190f19172425d242632287413a49ebed1993a5c5ca1250d371874b27a4f682f5262425119bba5562e450c9452a125cba418aab9e94d4f5d2f59194f30c9ac251d23a17260cd54a142a56acf49aa224449d529aae98cc0c7d8874781e47da1c958ca95aa2844bc6493bed72bb01d2b74e9aa55c9d2246612232bb2748c87956b554ad3))
(br 91
(k 7 11 0x25c3d5f27311d2e5d2eb1d23d57642442e32a5454f94c485ba5a74f064b0cf9928eb8c94b40cbb3ac9b88d3e696f514b19438ab25d1d16a6492ec319250be67a16a8cc9c8ca2a98c0c297194dd1aeb0f54684361a3a85a5dd28f08d7497623aa514ab9698c32827c987314752f1f)
(br 105
(k 5 10 0x17d1d1f2324d597c24988989428ec64e9a784f612e91aa7dc665e1cc8d35474c763ea523eeb)
(k 7 11 0x648a55ad2cab08126582528c347bec5a9928b05f7a88d89839a3d8644c7abec52c6461a3e4e971374654a619254649b9314de5ef5648c523430e6e1ea8da08a58ca3d57030f91f5090f92351ef5648c93ed1952857e6292b241bd4b191194c54afb6aaec11aa53556a16a5091f23d1aa511ac30b547b5632eb)))))
(br 143
(br 91
(k 7 11 0x252fd24e3e66216ac33e50f030ad346222ed272325ca5c52b4e17212328e94a48c5154ab525c57868d348cd154ad38889893d1075d52ca606e9061a5c54ace8a166a98e94a04fc654b274754222aaf0a94bb0c4f98623a8f5089ec9d3313f4540a95d212f1d12ec311d8188ec0d2e29a8ea3da6a5688a508352a2a34647032bc5293ad303ed049f7682dc9d864749f68a5d7305)
(br 83
(br 105
(k 6 8 0xeb1154155ec908aabe0ad50d54d9d69f14582a06444749a3054692f3a5058e84f51933aed3e103193f5aaa5)
(k 7 11 0x5a993112660e6a593c140fd5dc4ca0c0d922528ec0e3235489a3aa2aec6091d6accd03829bc089aac4c97c0d9240e3228aaf2944ae8b5718652c9c474b3d15870382a5c12f110736194b05938b3758c94c4989f2a51f2eb30e07372324c5135d8a2abe661ab350639e95b290324ff3d11a50ba5ab150a1183450a1599f494a967b0520a769926a8b352c664efb))
(br 67
(k 7 12 0x1053ac82be47ea2a88911a0a467d88d0fb1d87123513271425ca7a545113e512fd82d9c58df61f6859fa95192c52b44894b19949724151922aa120c82a327ea5daab30a54184192f19145448fb054e88cbb4505da3ec1572415aa9f)
(br 75
(k 6 9 0x6495c699bc4156a485051275160ae94c92711988bad872b1aa0d5378ea950de3ac65862a42b62690a0a714cacc8c874c443f67b0518676c653a415aa1db1928276c15729f)
(k 7 11 0xb54652308ca26a92eb24355d2d316a469136490528aa520ad569885a54e906f64a47130892568a4e9922d4469424a9bdaa4f5193549d2e53f05ab99cb3869c44fb1ab159088c8a569c444f94afb7482ccae3dbee26142c91422d5d2a50a5355a69f1aa5c98212a732568f528c1354b94f91e0b27)))))
(br 147
(br 87
(br 116
(k 7 10 0x2569e943051f719233110b54a5862d443ca44ba75325289d10ea10ee43a5daab3216295f620446b0c8e91a40a960ac10b56988d295f6204a53561214ab534e222754f08d3b89d44d0c2053a6acf45b9866acae0b4d036a854a46836a853211939a96525c89734c82a85ab15)
(br 137
(k 6 11 0x4447da0a88a64a53543151a4b94b166970f6fb949721dd56c113a5286315d32056a32ed3b98d1a1dc3d533291dab7a74b93d9560ff21285ab2314a0992b566973248d949724ad5615a8d285ab15)
(br 125
(k 7 12 0x252a7a1c7aa4b2f1494969b2105a9434d4085555a9eca4aac8d3248cb36480b3297a95a50a1c9552c24948c93b4a59e859b24a548e5e324ed90c644a4b959929b38b914a236cf294a8ad2e4b3aae43150206c29f5c8c12c2274ab48ea260a243d9564fa867a14a7713a5c94a9f13ebb16652a9e3305)
(k 7 13 0x424324ab4492b1104cc456a35592b30d56999221c4b62276a5557150d3326161324a54ad313252ad49ea42ab27a5352997b2612f50d51db114a861b24a5354ed4267a3b4a513ac93565e0776ac8e422948d1da9508d274e225c9d5c89f448ab16a618a57691d2a53d0c8aa3c4394e6a8d5958613b53ea116a618a553ace0b19))))
(br 79
(k 6 11 0x25c275a614b114f632790f54653a5cc8409ba84d3a6a951d848a514b378584b91a52dbc69a3c69a329d88ba45291e2943c92e7d4e8975c89d30ca513a4bae63305)
(k 7 10 0x1111d30b23214ad374c14142b39b89b8b364c267a26f253d64282884c8c85868a5e23372522cceb9b84bc24eb4ec15d27f2228aa1629a8ec241e63311a5852a071912e529670923b159e8a514a14eeb8e8afbac9761c660a5042863b0926e2951569c2c4694a4b96a2749926295a32a569c44599d62945a93252b0e7a1671d8c88d30cb0a8b0b95c15d28f)))
(k 0 0 0x0)))))))))
(br 97
(br 123
(br 95
(br 124
(k 6 8 0xfb310a38fa541f4950fad59894b0af9f5370392a02b5094a563e46d139892d26288a5445e369b9f64a4c602a9)
(br 117
(k 6 10 0x2453a29a94a453154c340b0ca502b512731a761aed1314a93a404e9434b525486a3e9da6919494a3cc493d0d1f94c44137549cc9ba4e9d2e6321524ec9e0210a9d2e488aa61b05)
(br 152
(br 139
(k 6 11 0x1d4215464a844cd5274e98c5397225d6a09325ceb35355114e9c417c974eadc17c896494e5a9561031cce26897c38a5c53a253a8d09d3484ba742fc342fc74ea2368697d1a07d94a368697d92a9)
(k 7 12 0x16a235930d1527e85c952fd8d94d819570634e9722a67ea4a75549574708b2896a112389455226c499d5722ad935f89c74275fa0f668cce1a28cb50a3319169d0634492eb91724a912ab8991d5854d1414e9415cc9606ed0895a90d4692a2253a112a92d439a54448c647c44d2ca29da68a90fab50f6952668d20611b3351cbe9d9489d2555711))
(br 75
(k 7 10 0x1277dc1493a429a8d51454e9ab357dc5c3b66a96a3a10d88c4e522268682a4eafd7d89e8b97e8b986d2e8729287358bda44360a3a50d888d116eb92530d16a5cba4f58b93725288ba41de4f0d0d182a528ec7e063b4274b98fc149a8b97e87346c5df74d)
(k 6 10 0xf5156952d48ea5286aa42ae2250d010c71f15f93bee0a47453c9c4e8ea409c45398c809d28d13582a3a4b622a98b8234c99093580c5c5c9f62a6030523e74c742045495c48a763e74c469a89)))))
(br 135
(br 139
(k 7 9 0x989c4529f43ea4c52a0c6aa1a26650e6aa921a3ed0d94d2d060faa19f6a53e4e6af14f94a5ea6a1621b2f23286ca6964c505262d52630da1a5c4665286894d2c4c61b434b8a7c6cb3ccc4654a4369a4951975d2cac88598d0ce6a7)
(br 89
(k 7 10 0x1292744665286d2c4e97255a8f130fe5a87a9fd931b0d153e362e44e973014352fa1c14949563153122636f9232a194728ea7aa54b8dc442243f87939d3c4cb464a129a7a7425e6f1d8c8a09a32d4d5eb0b)
(k 7 11 0x2274f50c99a96132b5266ab29536d71314a69617321a1a5c8690d34652434494cad526729afa9c89844aac9b8d8a7a594714f2f1373728e0de519b95e4c498a24fea90893f96e850c14c54e44d3757d2ef663105a18809f488d0c82a22d7529111728d8a1a25ab01434f5a68d744d1b13a8d86bcce531109d3892a44b566211988a0b4375894aa44a67a324a92d663131316ac05f28b)))
(br 87
(br 125
(br 139
(k 7 11 0x8da0871152eb2168c9fa3891ac194a042453a559432534b56d2e27494d2dd735232465297589123582c90812d8812acee274812acd617c492aca0892465212ea75062b6255fa464d1548f546d047ea32a71563f48d94ba4e6a5)
(k 7 11 0x24b2924e49cd197c344bcee4bd671909d3ad0d1d7199785994b1916660c364e14a609128c9a35314a2649532838c65014eace3f0503785b1ce5e971a28c9d2a53b92f53c949353b64b372b61da95274994a4a5979259b9cd670b))
(br 130
(k 6 10 0x5994a295827c9133d0cad104ec5e3e5984493aa514a4693b45a182355260cdca19669d75c642acd5998c111aa512759a744bb5687011a242d2e274a923e993450b598514ca8d255824cdd70d)
(br 140
(br 139
(k 6 10 0x4d5113248e9a27e84091ae92529ad0ed29712a25c95408ea23a9aba50d46b0447d3a4e4a5ca51186bac2868f9d283234e623474a5c1dc5f748358fa0d020176fa59a1a3e834e97d29e3bba556a5)
(k 7 10 0x9748874a5d0259983133ac8fa4e9b8c113b133ad0e0d2951faa516675a7452895609d68d948a53043a4eea9c4d571104bace262cc41a968623f0d75bb42ac8695694a5ca53b84b90639cdc871224a94a4eca5670b))
(br 100
(k 6 9 0x27622c51112cc44be58b131824a62e4748b9672d1672985bd44a494c5c253693bc2c48ac288c4d2e222a9216992969159832a649111732a344891316193ca50b4c9f5830d)
(br 90
(k 7 12 0x24b1124e8fa2f011254a5eb0b125434f5315023888fa64952945994b6f308892cc80a964e50c4bd437ac2cb0a23134bcb449dd247460bb5118691d18a74c44f9898611d29712e3a5259aace173708e9db510e994b04f989860ca42dce240b5460c7440982ed868f91029a8359d33552c5e02494e922e9784cdd70d4956e9388bd0d8b610c51f4a5808c59287d234a574d3e234b)
(k 6 8 0x21b1747c88d0c88a5250d377ac2c768688e3292227699437a6a81b4c4c405258881dd4b018ba1a24a8bbd47aa1b2d18a52cde1621a749dc9acb626ab))))))
(br 143
(br 75
(br 129
(k 6 9 0x3e47ca62586534b27a3e4ca4dd0476bec8e912c94646a9192a6b9a08d51f4b9b09822834d585a305)
(br 139
(k 7 10 0x1458cbad532c27da5b132a241439c668b43111436c25b51d8c94f29f6194864c64d11525b94b61968f914e54b245c5faa52de7b4b07d254e63a86a972a2d6c8cd0cbea314e5a9720d52fa9d1a2e58a1cc7523289a055289)
(k 6 14 0x3ec8291111a4c92a6896a1755252c16a25b92d415f24750d4147512a62be51927d4c12a7343905464d2434c5345324146543476c64d13a92d17305465ae232ed161304d132c144ec4512b3)))
(br 91
(k 5 8 0xa50c54c94b4e883528afa83034dad44e89d628b386a32c91524e9f2404d12e54a106992756705)
(br 83
(k 7 10 0x9889d52d4d0345c25582345324e880a754a464d1534a5468a537c14829053b4ca354ed0a5a2c151228a8129452c1475bb632fb1f257e623e47f1bd8a4144ecc420ac132c343da2e7cb16c21f2951f2812629d1827c9967a1aa414f9318ff3d4c51210e37902912a4529123da7632c9)
(k 7 11 0x106b32066f1035a8829d67ccdcfb0ed326622d4c90fb377cc0d46222769929522281a6e7d941485114060a9d599fc326063b45193660c15722233110d7694b88bac98912224c182898d2e227cd4c75a961d74b4e94717112988a326d821da9b7cc0d6a20c889dab510a488fb3fb242028698ab5888c564a656687))))
(br 151
(br 75
(br 140
(k 7 11 0x3b5111d654c150d03aa3a714455260ca48b94e2556622e4d4a5522554a730a525a9eca62e76a1a4451762a3a811663a8894593914a585ea436da8ed2c8b11d94accbe50c8b1af4b27a74216a594a3a3eceb7685297c296868b28659ade0ab9)
(k 7 12 0x2d4b72cd332d4de22e92628e92d85bd452e2e4b62204ecd64214a9d354b98bd0e0b010bdbd6522e45cc1642354813447aca4399aa279d44a52648501408d59a88d1eaa95297e2efb2be3262e3ec90b269a183454f60a1826512d48865acd8416e91b09833d3d4648757dcc652415a30d))
(br 125
(k 7 10 0x3ba8c549051315490a7740d463246892aed12a485014ec15667f13a5344ecc48cbad6a3b43f8e6c9236868e69959a1c409314685f22486a32c1648276325f528a52242768a5f23232d460a43519768c922e89295aaa7)
(br 100
(k 6 10 0x31494acc398874ecc4525318e8b385bd4b0852d5f5493a5f4a66228ca1a32a7609732635f07f2a499b98a2bb6bf611264a9224c90c2454e2a4915bd2d670d)
(k 7 12 0x6f2a4a52dc2766252a9c5385ba7566172a56b85396e59a642dd72a51669d05b94e9d356866ba346b9be023061b050ee5194b2a5164c5731264091976d7d37081c0519afa6f351bc13e227690118b0d4c8eb223314ed2d0e0de8b26427a969d2956e42ca090d82abf272222ce362ce16a90952756698c0cfeb5))))
(br 63
(br 175
(k 7 11 0x167290854e643050b394c0c3ec7d9d6ed86892c0e3a2e5010ee5467a2649d2d4c1b09a30d82c9c434b51317ab263a1a21de6292bec68c35da314b5405f20ca44ae459b4496a730118268c360b1b0b3262b509159a632d8e886b0425d732d0894e9722158224a6559bec356622e50d60ad5da31498ad5f313)
(k 7 10 0x40c7a8b94a47489159aae4b0b1921f3013a5571b03e5526f2ae363b511156b389cb41d2c10ab889dab3088aad8af9898e91f3031d2122ab92ace1737012ab394c4dda1672905fa68ed59c8616fb2523442eae6422ce360a9a9c6e0305))
(br 55
(k 7 11 0x4a5052330312986a0a18245c752921b0540e6f3310d828a77dc6c1725856b312428c8d146652a5768911fa972322444ba2556494d55a993318e8c509b9898ab518a2a662c97cc4c0fd9898276c65059987da06ed06bc6445c054a60c14294a980be63613774c743a63a94a94648b50858eaad8af98984a52e3d4fb4969a7c9dc2ae4a8cc0e174f)
(k 7 14 0x13a52c5c76c6c3a54a60ca46088d5296626b1780c148d8b38989b4d51981876a0a88a531b1f3130f92758b17a5849c5d6eb514a8593129636206a5c5d0b7a8b3129a5abea789b24252a9232a58b9051671985a0c59bec94992829452e5298c85ccc60611ab5102b926a132f594aa45c91a274b954a95f62423d452ba652fb14a94c661625aa526ab52429d0e23eda250c4eace324b48d74ca62697))))))))
(br 107
(br 135
(br 130
(k 5 7 0x52c7d2b0a5225833d24229582b9434434ab5a94a45c8b26a2de7ab34e89d0fe1fd12b322d7301)
(br 74
(k 6 10 0x7aa2a3d68290a9499052d25fb291825288d2954f1714d9b855cc5fb110ea445328b8a9a6854cf54d0a9296629ebf65229b3d4b414b3d988a995bf556f9)
(k 7 12 0x22cb525c1cd2653bec4c8b34e8975a898a754af504ba9d825c96a4e87c98d323ec5593b011164e956f55289913252bd455be49f2113dab9fa26462ca42258aab7cc4c479014b901908ab29c992067e93d1fb411134d8088329deaa58ba2214e3f556c50fd55a95f279)))
(br 129
(br 130
(k 6 10 0x10d466464650d5a9727123223e972cc47a95d20973e93a42d1f5294573412dea794b1106f5286917512474a58c8539bc53c7c9f0de8f10b11b3747a95d20df378688fa8c8fa5c9f23a7ea9572c1)
(k 7 10 0x549bc9f0e9549727f29f0b0a9a58f99e9d31f12a09740a948da1aa974835a7c7f47d468d11f253138e852c5caf917a7838c763ea344c11f175294144552e946c642648d2951e1faa52353e0819bb140fe659eaa5f2fb080d3eb208f52b044a48f46d05d22965349aa8c84a650f1f08d988e93d69a464e952a3e2e23d131331febe305311fe9e4c5238fa8e3a4dc5366e8f26e5349747d3e22b5))
(br 125
(k 7 11 0x11982cbc2362a252fd235827c85ca7c5c97c8f52c5c22a9f9b8868938cc165e970a70f6b54790b2524050d4c8a529e0a1dc4f3acbc2e5da2e60a9f4b89f172ed2be5a85862aa0a7d73053fc9c2d4ab2951e4f88f29e5295d462048d2954e2d444ae4a70b9a79fe0a13a5193e27cfeb911e3fad451a95db1b)
(k 7 12 0x8fa32b92ac49d2eb526a0fe47ad4972ae23012225585192f5f097a3bb5118cbf48f956f92024e58257c438b34bc7e961fca9c7d2f8d88fa5c27ac1af9fe4f050769d294932283013a4ea9721a76ad4ab21a12eb52945293ec174832a74478e94fce54180c164e254e914a8b87f59ad41129f2757212a4cacd82224c1132b35a94b0511e4faae370b))))
(br 117
(br 135
(br 95
(k 6 10 0x111054bd63a7c9d4152957c8a98d8a3c053a2461a5cd348888d23295578b73ec4650d5bc0d3a26e7f3ecf9548812354f290a92b29d07f4eae60305)
(br 130
(k 5 6 0xa716e53c6c0ba7f4b93d5bae44ad2e0e33d4ad6e4ad4f0d)
(br 74
(k 6 9 0x49d1704f652a6be66e51e2eaf13d7c854cf5196aa2229af915286a32d53a89ed3486d1e2e9708cb553d2648d94840a5c9ea9a792362ea7)
(k 7 11 0xfb45caf232808c97aadc808d58c8b97aa5c1f54a5c8994555e5b886b149d264b92952e13a52a5d172648ba354e2e4b714a355729710d4ca9c9f2113a6a919232d55c911354a50fb465aab94b84e8ca9ec0d194056e1a2994a49ebe44644ec9696a6862a04a59ec5d4e79))))
(br 139
(br 87
(k 7 10 0x13297132b5129b0a342d4a97a8c962be48f87121a74adcc55a823d6e23ce262bd592294d511f23d02b51614893ac92b61927125e758fa5e33090a74cd1e133294c19ba3cd574891ac27130499a571186c14a086b9692534519a289cb24538d681b09292434d2434114b390c92364297d14b21062a4d681232a51ea12329629298cb26961d2a916194b142c2c9a5ab7198f854a2b5b26e94d2e6afb)
(br 79
(k 7 12 0x988d186868aa63e46c8c9288123deac90831f5724f61b0514a294344f53cae66a4c4d13d50d4688d274528716a93b3d20b0d54bec0d546ba60625cc98482554b6491a41a3ce9829112669cc161a29d5113d4994f5312e5164f5b1929ad2df640d5b19288d2c46992294c984d5e3f19)
(k 6 9 0x4144d4e28cbec8190d14b19828f5465f68d11a22465465f71f212172e982827ad4c9126977a84ec144eb245296f9b838a229d26696b525d1eb7)))
(br 143
(k 7 12 0xc9167371014256a42592425157d89d35448ace32870c948c750d53b50e3ac6464b1612464e9808a912ac57ca5c8ea22948448a93167af91298cbb5f6a7206849192d4c912905d5496a754b92953c0e3a2745a84fa1c634ec06224640c69d8cc242e66a2836b93c0dda0c6952d4536068d87d94aa5f2bf)
(br 147
(k 7 11 0x4f52f2322d622e91330113e12eb94784ba3c9f868990fe3e93746aa425d1eb57481f53e27a9d2e4fe47d7e030514d76919889254650d8e84354eed7d89d808b51724aca09ad330e2a78ca1a2e4710b92ed851180a74748e9a089d3a50d88820e229d80aa60abf)
(k 7 12 0x4a93a8e9db0916a54be48da1a2a5d30524aa69f227468a9dda5850d152e982c0c2228ea0a81a8c4a9114151930abcee274235194ead50e4251d41480c4519234649055c9fd2e4751114144446c04ee0b9749fd2f055482e4a52648c9ea9d91c244cc042a44f6129d3894148572354b97485fa571b80c147a91a47474c456a3d5924f60a2228eaa411e3e9fe4a9d5fc0d6f2f)))))
(br 125
(br 135
(br 139
(k 7 10 0x224955296c528859099c15d2aaf14d4090d464f50b952c84ba50c6aae47a8fd5c8fd3ea94f214b431aa3f50252d2c4869e7aa330b4aa5c4b825556732526aa5e8e2d526bf0892fe624c4988a5ac9e44c53abf13a5354b219a89ed34a52a25069af511b311fa5491b594286314a7318244a0286d6490a829abd696a7)
(k 7 10 0x464296329508cdac7ea33474aa5c5594e2d4b94bafc3f97e4c498c35014652e40452c654d07f1cc6f288bf31cc54f2f08aa9b271154acdd3e404a0bd51914a6a94946652950954a4b92269b214bc2c5f9434a4808bf98b552e46c98ca44f64298d0d4e25a8925af54f418a9725aaf1eaa74ad366ef9))
(br 95
(br 147
(k 7 12 0x7f1527b09d1dc6489d6a93d5360a76a9ce63b453c14fe1525354f053b4ce890fe126a3a5c538754bcbc1fd561fd3b236a8b52747b22a81a245ca5ddb491225584b87f55b54ed5c83ab556a29b090d5326623552f1720686bb4a6c14157033fc8d3a6d0649a2892549d455238289d345da11a4e9cc8f13a6b11a4a54d40a9e2eaf)
(k 7 11 0x6aa9caf0753b6329746c538a74bc0c13b03296af4391b2070515e81bb454be54e08d2a60b532523f5da7cd2c416a22d4a93a9f3034bc7c8a9f22449d2a48d5784a4e254a04274a64a53539a34d53e52e2151511a7e9cc29ce6a98d9354c42a6a6a58dc919fa2449d9a93c54d4b8f88153a5e0717))
(br 87
(br 147
(br 139
(k 6 9 0x12321a689233068221a8ca5ca5b06528122a12246c6453c358216512c92468a8469fa2d4d70148494ba6b73515b29e321ae0259c7568824ca5d2a5)
(k 7 10 0x22b3d464438ef0d0d143a2610f01122329a30d9789d45462a4a68d06422645a91a529034d4a5d30b27a0ab44b064a1643eb061a435298c8972244ba2a95294528eac168bb43b8ab4f8809a3351d268c24fe1dc89344296c7614dc345019ad3e1621a2253a32d9c9ea1a0ca99174c95998351538a6d7d772be3250eb327e3f05))
(k 6 9 0x10b232ed3e529074d152e9bc148c95225c40b15f276d2c3054d11960ca462be50251453a5d159a8f911ac118b156484a9d23a5024eaa4908e9808771ce327aa354b17))
(br 83
(br 139
(k 7 11 0x1eb15304205fa21a8c9ea5f9788d204a58fa5c398609f3611833d4c464a6af527862a1444d146495246cc442a6af533c6c2e90252814ae94166e6713d3e4c465225198f84f15216d1a62a5e5f0303249939b049e234992952e19d3e19c4c94a49519649cc4ca5d1f27)
(k 6 9 0x1fa304a593bb45498af915181a3693c14769f2608f98098a3b4c145462be67a6513549dda27aa97c93d4d4a2a6a5467b2782a2449e52515278291b49ddb19))
(br 129
(k 6 9 0x1154c4f952c8aa3298a143d53174cd4749124c52a5c94a18a52cf48ca744d69efd5195c64919528a5a582e4da4488d52d3e6a6b0c9a58b62792f1f)
(k 7 15 0x454c12946085752d143150d6491b591aa4d572274d50beb915d4a1fa8cd04d5101464fda09aa8124c8c9a3351fa8ca94f9a28869fa8118a7eae6b29720a1a5a24d4a515c93b38ab294eb27079529522e4a5112a99a882aa4689ea74a950a18a932969a8a54295d471b))))))
(br 95
(br 124
(k 6 8 0x8b9f5311418fa629507d5b84396f1f14d3b66288cdd36b51254f43ecc62e222929f66e2243f662952822c2819e96d3f51d989f63ea9)
(br 138
(k 6 8 0x889114a91924697c3522c92323566a7687d1373aa6d6eb90689747d828956490d1a31d3a8972dc86c3d1f2233723e98c5d1aa9)
(br 145
(br 143
(k 5 8 0xd6874e9525b9fc1d27521d369708d244d63f8ab9d2574492ea3)
(k 7 12 0x9b28c3a50d51cdc7e91d354fd4889ba4e9155846a1c8ba2d3a27b17233375184966a146a33713f27549ac25d460d6874e821a5d522756e2629d1055ca1a972de1e04386a4474cd453511868a974d466e0d6a909d2461aab939fc2a53e0d61acce9106533a74a9559374d845c751f4fd4fae4b526e8b9015ba748b87719e6ea945898c5c8c8a92631928cdd4733))
(br 152
(k 7 11 0x1334a54d5b8f59aa34368fa469194eb244ba3e2d65e8b8a096a5cc7d6e4a50f16f1f11f5ba6b1746894c7d2f2a71764c743255247444ccc39a1ac94688d0ae974a85d22e8ea668d5a9270b797a2e9be0c648891c51a4652728a9c4dd0e18d4e4dcae16f2f2fdbc43d1749d13334ec4492a2224a88d5541938a0c9d353f63e24eb92d421c2f98d3aa71720fe8f9f4714eade5eed)
(k 7 10 0x1da23e232522f010c98e8ed84a031f0b588ba415d4b949194f5358b88c9d3172c3290fb119b9112930d4744a502a79791d10d21b1d97a6e3a439c364e7f24e3a50d94a2e46a9c80a1a282695160a1a474d16525444e96ab7848d18ec7e9a97)))))
(br 91
(br 130
(k 7 9 0x5845d4bd042e4599614b9c63f192469791f8e9519389748c1968b2f88c3423e6e1729f12e8f938654352b16a5494a11f094ccf65e29446aa4549327f0a9a8847d3682978fba406591a35520ff2b12f0d11d1f52f1f4c845a3c47a3447a5d4ad1)
(br 116
(k 6 8 0x8ba944d93e4590d21a77548ff230b927ad5979414a4d58f8529ab1f8ca5c3546aa355211b294441c65e8fb552e44486c8d3211f311ab014454ab5)
(k 7 11 0x10d4c52326258531868d548e0253517475ea971417a923808ed98ad49296186886d351798897265eac9068cbc68a331f4b82649d5861a265eb2f1368cc7d9221a809237a89d98cbc48d319ea324dc7d6a87119141444d19289bc452998c3c8c89b464d18484dbe4ed98c7e9647c76a2eb5119405aa7cc3e7a27b094c488899275925ac94d114d918d587c065e79)))
(br 135
(br 83
(k 7 11 0x9aa62a3aac8ca6224a98aad2b1129a3f4c555be46493a3e8c51f49d208f21bd2a2331d4f4792568f2913d346532f26216c6324a8c9cd2a3f4c526b0146462a323166af50a59a91b313cc5c3067a4442a65e6f11aa568a1b05)
(k 7 12 0x5995649449d1301465aa11144c95193d66e2948cb557279119938f94466e1e4c93d5198ba545c92786c142e5ea2e4a98691127a8cca480b5426cfaa509b1fcc59eaac405196aae4f211f98d5c46653470c5948b52e4a93fcbc9b8c594be6262330b35498be455c444c6331723289a1a1534d262fd3563f294a8b91a3130899e82ed057268c7c2d7518fc360a97))
(br 83
(k 7 12 0x21a94a828c8a5dbc511fa7d769377cb2446452ba6821354e99271a8828db51d29582474549bc93bb4a568c14468c53a53e18252bf48d27c7ad3c7e91ae9a0860a044753514f2fc46628d042a3d5647d2ea58c852a3d1f34425d1e23556e911d6088f52c660a46462c953124a1f446cc44bb15eb2f081628fa449ea8ca7c329128cc7d9317)
(k 7 11 0x26e3067ae9183190fd7a8d57493d2263e1731f8284497d4a85b38c7c5494a6aba4c58ca5c80852a3f05749ea1d2893044a88f355d2a58ca34809ea8c88088d8c941465357ab051e1ea8d4666223488c658a3142a50a62cf47abf4304899ba327a8c598a35d2ab1121f4629dc315568992898a2495316324c48109598aadeac9)))))))))
(br 106
(br 117
(br 91
(br 131
(br 130
(k 6 7 0xaf554b30e288a661c56b0d095ad52627a7d0fa1bd0aa7598af27e66a10214deb3a089f28666097b6d04fab9)
(br 151
(k 7 12 0x2da9e8b5aa9c498ae4699111a721aa8b51163fb4e62ad12681839927254c56a1031cd3b25648a0c955513b31699f42b4b9a0884ab4b94b8ad116a92949d69992b30ed989494c63a10f3345e420d6999be320de699fc2792b879a6931039b84893a6324c532cc73a587352c5969a1e4aa1)
(k 7 10 0x634ec4e9432116a21e77a4c9298d42f70ea439274ac324b57bcc6be1df4b25c3bd0fa59e492a1af79dc442335f3c8accdcaf57d0e06350b25eeed0508c6294a135b4d5e778ef27cf21aca5850c64df33143030409ad5ed39e839a842846b57b4e4317)))
(br 119
(k 6 10 0xad4c52513d495262b6870f08bab51a45d2e48c56a3317508398a10868f99c5c74c8d6b0d0a0a22790a52a48da0897c456ae92b88727a88a3b4123ab5a38a1435194766703)
(br 123
(k 6 9 0x1264d95b4b88ad44ad26a19430f04dc95435a94311631a2f3d22e94cae1ee912b4cd5e4791715ea112eb5969430a12a55e37cce0a5cd2b50e1f0d)
(br 135
(k 7 11 0x25ca5274ad84c8481a3224309869e41bce25c8286a738d456a4f52150c144dc5ad0cee102a10fb510a1274825c8fb419e81f68293958929dd2b4642b8b521840a949107f268faa137cf60650c25d3b194ae12e9)
(br 151
(k 6 10 0x479ad4269c5d0913a5a87f21d4303099a862a2d62245c2848645ec248cdf3d17649cae0a34cb513b2b84ba41c48ba66a18e9720e29d2b61319)
(k 7 11 0x2333d1194456ae903fa854e5a9112844dd2b4f53a7d13a46942a72beb57489f142a72d6330515a06b3eabd428188ea3c1e4a19ec0c4e8731724ec0d1e2149d2344790b1d50c16322d46992e1c511549721578caa33350c161a0a92767a8ca56d30de2324347ccc27da623e67092320b91f60b5f9ec0dd317))))))
(br 79
(br 131
(k 7 10 0x1ec6b20a649f63eeb63f98c968ef464a99994b42452e22ad2e6768323a889119d8fb11a50ab44b87d3b542465f6b99781f682b982a4c3ed1145e66052beca18cc5e7a3ec88ab450ae65f0320a3250593921414efa383c9931114f059d87d2e4c91daa12066f2828ac9c64bbc326122a64f7d8c9285daa0c665eb3)
(br 139
(k 7 9 0x69a3e829df3d1522a4e24a943190957d8fb98854bee4a86846a244694e958caec86905449034167a4f50548632b90a1928468f3238f9098684bc244f63f038c89ec8c1e64a52e330313d8fa96830fa98a8df62623b4fa52bec282798fc25a6ad)
(k 7 10 0x568ad888d327719848fb34d4f1f1d2929f64154e4950d14a4bd5ee914182ae4ee3a53149482ae5124ee320b38fbe41671f7ccec21279928958fc8c9284c9ddf72f56c3c8c8ad888972e488ab646232b914191a22ad81828e82ad1278ccbdf6ef)))
(br 139
(br 67
(k 7 12 0x106819c48d1533190651bdc23e47c64713982248499503195190d69a9c4f5078c9313a62225c40a2298a8e1aef1053ec224715a91b1953aec7b8fb235198f8245417d9eea377ab474882ba4246a288c351a0b250c1c4456a50c35de15a20e3e868a0d15430712a4e94550c145d8c238c26322329516426488a8307929f42c2ed9292527b1983a8429b3784ba450c35a6af)
(br 55
(k 7 11 0x4d56a13d4ae9ab53255228c3a6667bad5de8f2063994648c77a8c52b4d725da5c34c51c65022631334ca346889946fb4144694b195da9c748c0adb5112b82ba51a4950747c4f63a46a844f60ae915182c355247c83ae4244fb2512d4f53940c349591f4ae12e969845aa4a511641a843b502951454aa263a4a182a3632af)
(k 6 10 0xb51421f6a314b89aa6f75aa3c4c8811c51644d1e10547c659244c82c8c8f232a3508bb47d0623e82c64829ee4e62651c347bba51a0ce7d02946f4b8fa0cab87d434e9a59dda6af)))
(br 145
(k 5 7 0x1091d2b52b43a56a6f21a21ab5519413ec7dab44356a6f4bbbc9284bc261a12b2b8f9deaf)
(br 151
(k 7 11 0x4648cbec1f4a15a915465211f7055c869a33095689ec64939f482ae567072567d8a90fb569fe0ef705996a6f0ada096a97838948ea977dbbc4656a24d0356884ab490a843fc9c424ed38c6450b4d661d292c4449c1c90827ad622ad7b8286822864b073ec41e3224b614650788ad4484a0c660e8183e9668fad622505f6ad7793d16aad42482bdc28425e3e5dace321ac4a94149542b369c1d5e87)
(k 7 10 0x11159c1c28427ad54e1fc5096aa759c7c21a84ad4c94663e47c0a159bb69629d3382c660eaf0b32b47bad622ef20a3f81f7052b4ff5f7b83dd5a5c966971053a56a12e509c47d59a9c568b343459c1cfb4b9293a49521a2d67b0553d1e1e474878875ac44879f67ba0e16b11439072530d0f75696b114bcedde93))))))
(br 119
(br 92
(br 139
(k 7 13 0x5594af72bc5291e21c43c9c4c512f75595e08ea632d37bdd4b4b9cc3dd16578972944853187adc9395b87a9690a16ab39d0c16e439cd4221d6a0a13995e8722a9f5fccc578404d74b4b8e92fd452022de3612a5787d3c4f96f3b17eaf45c8c21dfa21e6657894a5a90bdc8aabe9e14287988f72330b8ea8c5195e4b921528449dc97559151473114bb7a5c50c1c7ea950ed3)
(br 118
(k 7 10 0x1190874b9073ec9da5e328115610e5bc0d2e911038e92786891afc7dd662a26693afd2f05b92e839ce774b8ca8417f2712e93c65f649c2455691c7421e9f1581881afc4397f15087a59671983d0428cbf0a343a4e49d2f197d8a10daab14b4b947197e8bf464b50a38c9274cd7ea18684592748cfe953dcbf13343ad491a5e0f31)
(br 125
(k 6 9 0x974348aa4e2fe1e43676930fd4366245522ab08756a364a4b34c61a26669a1c9c887a5a5c34d0e25d27278ccbc3f84fa8d1b40cce2ac9aa7e4e1ecab157034bc8c4550e252e9879ef0b)
(br 90
(k 6 8 0x12f0d0bf9dc1c40deeab097868d34cca09a72783890c1c9e95b012b30d43cbc8392e2249755c8c465425153980883a4c59a1c43a5e430b)
(br 153
(k 6 10 0x2dca0a7c27d1623c4fa2ca328883c2c98c742dcf3233a90726f0b43a842bcf61d47bca52624e1e6468e9d53b4f894a44a114f4ed169f0ea94a6d6e2072943afc3d92741d260a183cbd0ed3)
(k 7 11 0x4544ee1e69c7487c2c3f6624f60290c8c5f84ba4e1f2921e40c7497f0f8e8fd16f0d16f019187ba1e932dc5bca40ae9727c5f8f259ade1f3b20e81a032f1317ea0241c8a9d2974f84bc056f23a7a2c5592616e918a313ebf3ec760648481c541be43230b77b8a10c67d5fc760e206bf15d9d9562b46da6c8e0341))))))
(br 87
(br 157
(br 131
(k 5 8 0x879ee9712a25ab77baa44f85f9ee5943c9c3b61a0f643ccc21ce63dd1e3248e020e7473de234b)
(k 7 13 0x2970d43c56a1f0b10b435011177ba1769419414b52723f0f16e4351f43d8c8591d445017bda4859fa8691780d34e622f0122f0d69a5c889197e921254ad21ee9466162d43993d74c3c90a7b1980a943f4a6a034b439112228793a1e3a48785acc9e92712b1124e4bc861a266a58b593cf4a594b8b92e93afe0323))
(k 7 10 0x52a47198bbf42ac509574b12b69a5e2f0124634c8ca03338bc1c9b84bc865a3a474ad6321db2191c2c7694334c4461b535594334c34d4180c54809a6a58b855c044e91a4c943210f655afc8c9215661a9591c9c838a32fe32204a926464a461a4341961e8cc2dd22670d15685a8c52a0ef7156bf06543d1985ba5431d))
(br 82
(br 157
(k 7 13 0x3ec325661cd6a55c6c2cc509d2b52acfb39c9c1cd560891f49f313a5015abdcd30b3879163f5a69f021e027d121474faa15a87d943194847bc4422f21879ef0156a5c406661f4ad10a52ce6a18d91940456c8420ca11f4e6e98781f61f0116a87ba4ad25a474ed1f662a17badc87a0e1f6ab4488d9f6ab4a8909ef1d508555db115687ea2c25507a5a42ed3ee32c7)
(br 147
(k 6 9 0x4f849cbd2345d2ead08bba4d34387d92e69cbd26b50f2498d34f85a9f669cbd0eb307398a7a3ed5a0c31948476c452a31d4212f2345e024f531405eeab)
(k 7 12 0x91a0234d1b7d92387a0e34c91a858e46d0eb32462372f4387ba3c971a613c7399a1e2eb50f7958fb0fdaf9eeed8d8184fb4ab1e463ed238790f3de2eab1fa5aa1e3b4fd5090f10f4cd0a4bc8e020e70f7488350487ba47d20e97a2ea17badc648f75a83dd5664854bdd6b314492f156a38c883c8455bdd421425592f0f13387bddd31d)))
(br 77
(k 7 10 0x99c1d42bf2666991b3dd26b51a6639ee1eeed8daac6393b7b89354e3641c50bdd2999adc5b96a1465fa84a92d61a254494ed10b33aa8c6bf838bf7ec8c3a4f755864a74749eea15b8a30932ad524ba06f75a83dd035b8f740d569d16eb51338688cc8dfa46d2334e0e48d3381a857f1d)
(k 7 9 0x10d9d90d438878b9522064cd035fa1c7b90e4ed295fa4d5a2fc76d2cf71f7491124c52a3ed5a6d265561317b9d2ab0c926218e0ea17b92d1ee87a85d2b7044aad9227c37aac83a076b06f2ae62fd50afe3a91)))))
(br 123
(br 82
(br 128
(k 6 10 0x2265b62f354f4b6893c5e7a1274793357c5d574123e1354e55a8d0c7273f62efb0af9e91722e558ee4495b354689dc5dfa1174192b29b1739cc43191739842a9b1741ced6f0f)
(k 7 12 0x1214b543133ec21644cfb8bce5297e850add078e883cb642b910f5b8c98b82856f1d8392107eabdf2a1899f73d1fa9790f5b82b56f2d8b831e1e43cec2d5272f083968a118c8387ade0e276a132449ad464c5c4d9527e91e3f61eab898ad49cfd7dcc40e74f4f61e025e8f98cb7a5a1e7daead622282ab2162673d5bc3e3ae9))
(br 92
(br 131
(k 7 10 0xaf25c5063e22dda0e631c9e5e4b490c14fb85a1c85a0a97893ad497a4f052770f23693becfe2a50b20a7da1efd4b84da4f3b5fa4c9988b4b850d0450bb57e22e1e256458fb4113621542548a945cce0ab7)
(k 7 12 0x21628cab8bbf51d4142ae2e26e0b01076a6d6a508fb13b54c3c894984d9527ec751724e3f836c4dfaed558ab15a4dafca15bcc445d0523ae9436161538fc1422c4f9dc347ec5c7dc2d03439173b4fb2168ba8c94a3b035590f41442e564ed2b52e2e8310d96d4c45890a630f4162f4340d6e1f63ee5e4be570d25621a98a2d2b9dc3c7dc2d2697))
(br 87
(k 7 13 0x3a48282456f338e90f416770d40474c2c8ba0222c7ec5e1a858b742c8293b4861b539591723e153294151795add0b41874c2c5a90d4590d49d458bade86970f62b50e2ad170768df3750c2e4a4ac95a2e26aa131cee022d4c945d0b08d50aae26f900c74b8f9fa18e4f3b4391d14550c14324929daa13985aa8276c7d2d4752541cec24b6ba5ccd6e4942272da49134de4aa10e699c361707)
(br 137
(k 7 12 0x136b51426494b4ed0f10e4dd7d6a08d1fd2252d373b5fa4c2b5f624e875a9922357f170b5478893f8ad0a15f87f569ec3b696939fa549253b4fe89488bf1523f8855fd7d36ab22243cbf21e7685c1c8799224d0b26c42e6e26e96875a94b123175f82251eb53247e91e3fa842d6621dabf50a6c2851a7693d4c5fa56a4556f9)
(k 7 12 0x4392626211f173b4a786b256e2b47da2431a068f5591110788adc4c622ab157175f8276a149afc43d122fe1a74aac4b9565f9070ca55883d2d3353c359211e319fb31126818931ee7657c87cecc70750ade3a910b5869d21d2ab4482856b0d3a52e0a149ad450adc508a140d6ebf838bf152b514209e875a831a84b55fcec5f831c749d89e4ecc6ed5089993d6ab70bf57e3623cbf99aae629b)))))
(br 131
(br 87
(br 128
(k 7 11 0x24699132b514224e59cf4fa47c7d28aa146840ad44b88ac4cde9916618d3d3ea7483050975693a28b175090b27699add6a0faa12642d4979396e9d8290b27a99c5da63f48c9a67ec24828999ec9e466b13a4688d48cde244ad24ea13dafc284b28f9063f52759a1649d4b8992549da609f45e334b0a1234fd8bafca2b4e6687)
(br 126
(k 6 9 0x4e952711530d1024b522951053e891a5c45d2a4bb4d054088b9db2d48ae445e6643e7648c85a47454753b4b8476928ca83050f645cdf13548a72928cbb64ea1)
(k 7 14 0xa910e1f62ed39ea542968d90a4a2dc1f642d39e8b72464962ed32430b4ee5aa1071164a1969218984b96ab784ab48c8f602862a63b18529434b59c6527438a59111852e509cc43a0d6e1432d4be162769ea0c2e50eb521a3eb24566162de968a93b8c8282614fd2e4ea1050a350ebf99846a5c46aed0b4649e8994f8a131c9e4625b0b10f27043d55031922a52d158c88793a8626ed)))
(br 95
(br 92
(k 7 12 0x2068724c49d2e1cc6340d173b50e3b481a456e23231bec38a82ed49ab43792e1fa8525cf649c8188169cbc69c5c81bb50e11769a1c929da7f0818b9da975b8fb4151d3f4998971fe4eed49a84212fd40e462dd234cc3890ebb40dda9b2062325bc548bc0d1640c9192727206b7246fd4b871224952472712a414fafd24676a6d769f)
(br 77
(k 6 8 0x25c8192eb70711e49199d3ebb11b25c8ec0d6e9d20625cf64389daed262367325d035bad43f5f2769233b6261bced16e08633d04429166391c0e3aa1)
(br 72
(k 6 8 0xe669a1c9313e4987b919013e44f62efd89a3aa11273d84464f3b49888c9d0ead14222ea17e8284e7334947ea9e4e1f439a069d01669b033c903aaab612b7)
(k 7 10 0x7b24e7ea4c09d31c9ebe8b849c9c4593ab79d9170c623238ab49d9da4c2052e24c9756818e075f45c93a664951780ced3ab739c2422d0334d3a4447d24e5dcc55a2067f14540ced8c9fa8b22ed35082051622d1740d2eb512f939178c899a068b25d6ead059e4eed9d818ce727978978b87f45cb781a761287))))
(br 79
(br 92
(k 7 10 0x45e06212514ec90c5e46970a5c5dfa46c99a47277691747491925a0bb606a12424a90324e7ec8cf30f11908ba5e96ed4384bc6491a2efd10991c9d2a2a443d2e5dc644b976424ff2797bec50493becfe458939f448e4efb1277da46fd4b891a5d7705)
(k 7 12 0x97bec2de1e971f65061e791325b893a5576c912f7d8950714aaed92870127273e942795ba44568ad8d8792b58e818a58991f646c95da6c649422469da3681a4eb3338879f4308fb8aa06ad45824f01919f481a845b92652d2791a06ad4b891a66a107931ab58e25e892544a8fb2307d256469723212a8d98bec4c5124ab2576a5))
(br 91
(br 130
(k 4 6 0xa09fd422574145ca09f52eb9)
(br 67
(k 6 12 0x53876cc545509bca5c9c5aa2c59a6e939fc26d6a52aec1cd0b2ce4e0e659c7e969704bc7c389932f8491112f2f93c0c8b8a5378fe10d84c0e5ed3)
(k 7 11 0x1bc4bc7c45e9e24439a948197663a6c768de978f911173414ee1e47d0f09176c9c2ce02505da23e978bae67a790fa4b89307139a5d5a43c494f27d4e869a9cad0d3568ad0ea31a864e79488b534c4ed164bab44689dc3d161f46b4bc04a15289d8d340e2e970b3a0a0248926509414ed174b9e5732f21e8593d5364627b2334e2e4b49b425f321)))
(br 99
(k 6 8 0x11f4692ea51421a7094c879216d312f49a16a152acc8989b12f4ba961612e8b8d397c248bc4cde2552142cf6ad)
(br 83
(k 7 9 0x5dc7c2ce4e7d9fc414de4148ea624aa0b3b87a4c2952e44d192a61e2d459a5e4e244a5698425f6bb0b37dc9c4588493c8b5a886c251349d66d343cbc399164b9762449ea6256a944894a6f2125da1da717)
(br 67
(k 7 12 0x3b6330912647ea7270a2c263209e9393ab425efb3b4938c9fa47c27a4e4eb913b42c38cbd26bb1191db1f9d92d858446971f0bb8ccbe121f72f0fb2ec2e4eb310b24f2f2163ed4b175cb4c8f8d310d69c248890d84c9e5f03)
(k 7 10 0x484699732f09b2e646095415723b24f0b8f8b51fb09879ec20a9b29646818d31a652c8c266468bc255a59847d37230fd91c3c7ea1697a0a2962ed35c9bc43e7624e87cee0a16a464d356c245093b2655aa50799d8fb82ae65e93))))))))
(br 125
(br 99
(k 7 10 0x28443ab448d7eab06f8ba162b43791b49cfeab488a3c5c56c545093556be447d5a47d42b343c4c558fa8690f25c55c9d3a21e93aac439f243d27ac8919acec9ba3e1be1f0b24e1bd1f49d232356c248c8ad8b89da172745c939fa0a159cee331f43885c2448e62fd22f194a90942c98c5434c8d466631713b8c83ca7c48a1d5b1f51828cde47c5ca7846ab63e870de87aae26a5)
(br 95
(br 92
(k 6 9 0x21e4f95c1a68997a1c819a68c881a1c9f8f838a7c9387a5c18d03438ad25d261cd031fd5622a91aec49a5d3f2707328d560aea30368de9e93aed3e40cbb34d0e3f4299c469a1d2f17)
(k 7 10 0x22a3ba0634e2e8715a9320286853b4e2e91a7c8aa468b92381aac22ef950845d1d2745e624bd170a3b4e2f274544d63681881a2ea169be50e1163bd1c34d0f7ca9c91c9c819a71748c4c3f64627c978784393f3b13f23938448a77c92e931a625e4e48a7c938ad449f240cd34ba1e5f09))
(br 135
(k 7 10 0x25ead12a91093a767956a941fe4e8bae449956405191223f6628ca544f64e8aa32e95293b0a5569672f8493b4bc48aae26a71564988092f8ca16ad5290b1672f84917216950b34f9272f10ba7ba57297)
(k 7 11 0x24e3994624f1324e7328d5a44d762ed2759a1c49cbb59891276a569a7c3e6261cd1349c7ca328f93137b4d4a0a39d9a6939194044a8d344cc576a529e9d841d3c41ced2e4c47ed3e361474f5d91922a8c9159ad3e0648d0393ae53f17))))
(br 129
(br 95
(k 7 11 0x49492c7415a87979018bc2447e122e48cc262e25f09475271231f4f88ea4e7f0b58e90116ae92b6131f5ba5c5b8ed44e6e2e45691350a1c29aa0ab6125cade5e141569d280c262f15048add5a15b2f92869a8450c5c143373faae26f910d5585b8de31a845b956918e9272dc5b92755a442756e4650d9ba6e122324dc31c9ebe829194247ed3d278ba7c45936b71274dd224dd461db373faad7323)
(br 91
(k 7 11 0x9748c91a0b2f03ecf4ad26e471f12332aa211fa0ae60b1d2324cdd21cc7c94191a6c4ba1d0513a528a0c8d36e98f820a4b3e97223ce6970e9529dc245a65aab65f09048cf542569097489ec0484c3484ba6461727d13a56c256615b2f0508fb2380a3f3d16a95a7a8cba54b27)
(k 6 8 0x2ac80a3274a951d1022d54142cf62d556b9059c05193a54a4bce9246752ad055c88c9d2a547474a3247c52c655b0920a92a0224f3d7489ea95238cae62e9f)))
(br 135
(k 7 11 0x16b0927a265668aabcb917218ea52e4af4aa0a2e57e262ab89bf42ae6214eab9ebe426439ab6123a51309f9d8f927e2ebf48849d3a22a7d4cc1459a2ae90a13dafd5e24c49d22af08b3da2a59add7301)
(k 7 11 0x5cc144bba4808e92030547c9c52972294ad84cbc122ad848a122e975c8ed3a54b1f082d4c82cac1da8f202992b8994bace3e204908eeed1059189921d670193882c350124e84ba42863274a951514228602f98babc49d1e21252acc52ab65e0a57687b84a5c4c94ab3097848ed52ade3e12156895132ad92893a461a274958cbb4f91092663e1330593c055ec7))))))))
(br 100
(br 123
(br 122
(br 133
(k 7 12 0x2ac3995615f290fa5aa3c735041bc994792d55a46d29708f1232957847a4556a5141282998e8b72be5a2dcaf15f4986c1c29496a668225a9482dce72da0a6522b31177e8a32acaf2cc4c9418ba3e3a133494e61ac1)
(br 139
(br 152
(k 7 10 0x12a46a9c94aa4a5286304bf5194a12ebf5495c2148d5f94a5492f47437d4d4e1b44bcfa46aa56e7314e548535531b878a72a5f68f2068d8fba683beaec112361536a64b45b9de62d36822948924440eae8da163aab)
(k 7 13 0x26b190b72ae9623aab529d68ca448c94a40ca53ae5f610573ae522bc9711d2568d5a91d1f552eb4785b9cc97a3a8f0bf23e3a7daad222bcab286ada5c4788ca569eac28f5a96e2c31357bad035127681a8623c479f6ab5289491eaf75d04a088d9f47ea3e3a868998a5a0bf51d43632c1))
(k 6 9 0x8f122549330d4a45f91e305318da523061a932362a4913191b4367640e52207414cadc25e822945aa24859894126449c9dbf481adcdaa74890f13986c9c409224490b1921e7f11252bf582ab)))
(br 117
(br 91
(k 6 9 0x46e7b1d4443b53a153319331d11b8ebb5420c75362c1c1da8f2cd22234216531d548c54e8ed45d4319)
(k 7 11 0xe68f27a629298cabc88a0e18a1dc8b8ca8c838b53eced8cace5e87226839de2d447acca93be7a25247acc22622b5988fb1f64151eb525247ace329308e91a8f8c93d11f195181bdf28ca3d521c4a93bc4b93a25ca947cc447a82989f2c510e2049d4b8296af29093abd1449a836114b5347c656a3bc4e62623df227642c508f99946296aba362644cc63bc8fa9c655f17))
(br 87
(br 134
(k 7 11 0x49d1d25699877a1cbc4867a9597f3b2162533b42ec642c43c5c53a16959cea62225aadd0b16f17a18a99571742e269725e8e92747450ce431c467627296cee17071524c9225090e2c23e8f69985acc4c897a2f4b4888f25c995a837c2ca28519952b9cc5d1a2343be768710637889a87292bf3931c5c45d2937c2cfac1)
(br 98
(k 7 10 0x7dd34a2c6450c8fa335344d2efd107909174b5fb0b09741d6e3bd0785a2e25ca69177ea25571d21645e8622e8911e18c7b4ed863e1458b956892ce322acb3898a6a760f112762060e27a81142474fd44aae26f9)
(k 7 12 0x829f33b8fa268723a7c95154cf97e9df1710545df6ab2260f6379571348616157137ca0a2dc4dd330b226ab8e84bcf98fc142de0f1d23a7cc4c3f5f6476267cc5e7aa11433ecb33d9298e9075b844c75131da8f0a53063a76a84fb5594308da291d55a242586fa995623cab50a949ea260aefda291308f3eccb454688f156a18eb062e4dc8ba3c8ba84b3286142a53062e59d143d8de55c4e1719)))
(br 82
(k 7 10 0x3bd053e42adfa77a248b90544d563e47cc5dfaa107d88877a1e7647444857512ef3ec465e152415851113a47a2488a3ac18b88923d272a488bbd573123a12659c9d1d9788f09ea54e63f48d4751ec18b88ba3a8f8583bc31a3ea71742c538912151f1d22248a545062e858a78ea855719)
(br 137
(k 7 11 0x23cb511eb318250afc5a91e1f28b25ca95f846cc48eb04f953c5c26e7dacd1f0b09d5f88ea3c7cafcc18b859a3e162627c9bc3b517474f9319528f11d8b842c75827cafd56911665a9564edda09d23d6a55cc49ea327ea1a46b062e142ed234fd14e8b8fd55b15f287)
(br 72
(br 142
(k 7 11 0xb30c5518f925d52315191830d53886a3ea731c5c549670b11b83a7a988a12ce320e6c10c18bafe1a93018e0f5f8da522370711b83a633b45d42236b325c59c7c18ea70762898c5d298c876acd072654d23699a97312671186adc2cc8f0a75999440d827ea86321961aab)
(k 7 9 0x45e7a62bf42de3e838a723c9d2ae631108d3f54e54cab7693d5144b6c33111a2ae7ac18bc644bd66558ab2de662dc8d4bd4e27a4ca9ab72adda2ac47956430b7a1897d84bfa9a5c55b062e515491667dd86170d))
(k 0 0 0x0)))))))
(br 119
(br 95
(br 85
(k 5 7 0x4762e7311d498fb424ff271261131739a470f0fb449821fb6312586d2e46af0ed989823b64703)
(br 87
(k 6 9 0x21b074443d6524cca92442ba84978690744424ea125cb2a5c350f231424250d3ecadc9c508c186ccd0f17)
(k 7 10 0x4248bc6c26d2b0d1d622d361f50d2468bbd52e434444fa2672386a6d221361cd3125e130d10784911758851d71121e75a0725989f53ab713e2627d1113ec363a1333dc8d3625331086ca66323263177a8a090398c751175aa44353675891c341cc8797839cbc7b9dc25da24c25d2699c262e27c93206630de0e72f84d34929da4961a24e133b09348c5e3aa1)))
(br 67
(br 136
(k 6 11 0x107988c58492541c9dc355f4b15e24d561cd254650d5990d91c9c20f4b9884dc367622e3e96b0d938c584b4c316131b13183bac8695616f2dd47989f498a4aeba585a93b3129492bae5f03)
(br 139
(k 7 10 0x1eafd109758a0c6cd3212eb498eb4250d4bad441cf58d92e1424f126972664c5194f5270975adc7aa4e52d2e12a629430969aac8684f507331074b34e0e10975d4c629fa83a1ad31fa8693918a7aa1b4b83ccefa49c52b4c9c8d390badf6af)
(k 7 10 0xaf3ac16b4d7ac0c4e8b59882956b3d8ca4a2043fc6deb0727a9287dc9c7dabe32244c1505eafd0ab3064a34d6a939331824dad5ea4cd2752d5f0d20e2dcab81a4e3ec4667691c1c919659dc355e266b70b38d8971078dace823dcec9992e818975a8429231b2530359cbe12ed)))
(br 74
(k 7 13 0x26c10725e5e7b27d7612f2f59c244ba4e42606759093ad261f5091d6994fc4422ced4b9664fc8c445d65494a3aca55d8c1294398c64251149bad1e4b84b88f435ea529d6bb4fc5c252bb294ae9dab3849412ecb307325cb3aee5a86b05eb0b2228b893a7c42ce67787898a227781849e12ed45da6212ed21317213111ea84c2d2eab)
(br 144
(k 7 11 0x41cb362a641dc62a5d5620ec55ba7497a164b931535075ba8441d760e7075b84b94299599f442d6a34c97558989f499a470d246a15ba6c91a2e274ab4491b2ad42a51175d89f5989928425e2e9d13a6291d50c256eeb1119d90d43cfb55886d343ebad075b84eb14a10d34fbec69a67078b91923a4ec1c4c89e2664e4bc364625d5b41c4cacc4bc8e16af)
(br 151
(k 7 11 0x49ceb12952aec28566499fc529ea294b38491142493938176938bc25d68f1662854a4448bc1dd621686a2ea9216b322e85ad5ea07337926b520639926b384a5c46d037a9822063cb4ceb2764cc9c4ca5d664c50729447bad769f20627a4f5662ee0e2ed03989f483a622cd3250885c0d2e7384859c6c1313ea5e53037a91d23b03102489324e9430924a8cc45d6b7)
(br 60
(k 7 8 0x4baad070f529682fd1567a9370d21a84bb4294ab9885b92f09a9884adc25deaab0c13ea96822dc7aaac52aed3f1722e0f5a09dc869ea97559090fa92c4445e124dc353e12e46ddb0d4448698a283074c4fb0912588bad6f4b)
(k 7 10 0x132b79dc248493b16f1b83c743d4af7e8910fd48982af8684f92ef52942190da5abe0f2305b93f071a697848b5262a92aca0a5c98899a0aedea20e7ea2455976f55289727cfb16a52c25d654c9f103610d24fa44205ea3e89162d055f17)))))))
(br 131
(br 134
(br 87
(k 6 10 0x4cc37ce48cd2c9987d0fac19cbb48bbf410efb91a160fa9f8282ccbcbf1829c9f450d65db272731d093a333b7692125e5fd3559918b73f62f0909985a2ef5)
(k 7 11 0x12305bc6ebe4f85dccd7eed14d888b776c9c29a4ccbcbf818989dabf4dc742fc2fd36b716e5d9364c5229f2b2988b512abb2dc4a942bfa6a1e464f62e10e712ccbb25ea707d5da7c4093a21d4d50afc29a4be969d988bf26c7321d422969994d81cbd22b776c2460a12123093ecb598898a44b52663a1f628cbb4ca7e164f45dcc62ef5))
(br 78
(br 91
(k 7 10 0x11d244a0a3a76909476060fe97a1c769e4398c6bf758a5aa681c451d1253c9255fbb6627d21285a3a8ba060d71d75b141f5fa84a163ae2e1d66b22e75a06bf8e91d3ae0a21d0523a1ce4e9991d8186375afddaa1)
(k 7 11 0x11727c8e89121e2ea710313169c5d0e09b43a243da16951d6c54bad40eb31a2e45e06a143849dda45d1d7ea85261527e9f43ebad3ebf0fd3e85394b4e66f1d235426282860b53076a860b0b0d3448fa1a64f5098b2f3d8928638cbb51120a88cbc93ade212fda9c8c3f64a47cfb236323f58b17439272a4fd27aa5a426311a7ea247db153eaf))
(br 141
(br 79
(k 7 12 0x3e476a6d2707d52c743b52a10e7f17e8550c247c8afc8c54c5e623f53d60bd4af8c176a2eeb11a234166eb8297e43a154226ca51daeb4a98a3ac26cce75aa4285667f21222ea1a0a4298aecfa4907f918f5476063f47949875a554618b1d12a3ec257681)
(k 7 10 0x3e41da8ed7cde87a4c3f47aa635f37c5c2850e23b53498849ea51942fd2a62ebf0870f9474e6bf4887324c915492131443bd5322425f9fc5f9cc2071d39a4457cbf3b5053fbac8b9da46839a15f287508399bd1f20b0f2fc488bf4293d36b7))
(br 155
(br 57
(k 7 12 0xfd2a4dea72663d606bf26631abc75a9629e4e7c88c98aaf34ceb24a88c0e5e2d469a9cbf1f650abe2e8742c2a4912628d3889797ea70f94757e9b26405d53cbcbf488bf4dcc4fa2fd5523b317a88d2448ea658a17e829b48d15e09eed43876c251d5f8f94760a4d076c25f2414bf8e98c4760a4251d5fbf542b7)
(br 50
(k 7 9 0x1bc45d4628c9b50afc4c9154891a1ac6291b4b11a629fb3320a416670b37abc699174bd463f8818ed75a857e3f4ed0ed489a4143399e850c65db2f1fa45e2a8d57a1c6984f64e913d4fe21c9b0634148abb5427f75843a449926c43a855eb7)
(k 7 10 0x1f4c543ad42067f43a9c818f560a7c3d6aa25ca93e85192e3fa6ca0bad42bf0a1849361069710f0312343b4dea31414c43378fe358c6a175adc82a265188328e2e20c6b5b844e5e919dc7ed4c5b93d699fa1f26162c5d0e1fa8493723142468ed3f4f5153253ea0ca34f9271f282add230fa3aca911b4b5088d62c5cc6af)))
(k 7 12 0x1fa8eaa462aaa1f626b51529f1ea3d5097ca0a49d097694b49d0334c4be06c58ea9c3f53d8492727ad340e3a4bc97c0c97b4dea24c6b1bc9f2421fcd71d75adc283038ea4e27b0524b1d7587d475eabf11d7a94d6992123482bb6aa49492bb4399464e62e82c743ec84cbdea4858b4d2325b9a634cfb3d2689ea1c3b5327b8989dbe50548c9cc5ced31899a72a344c1be33051da82a4608b338bcf5faaf)))))
(br 117
(br 91
(k 7 10 0x4ecbc4a65f0f09f2bcc510a2bcfaa18bbe48793713a4c83ea643fa76532b97894a748e91d4ea857f0321e10e3aa849d9788f274b08379cc8f97a862e23a50afe0623aa9274939099791d8ba860b19206919529384a63b031224cc265e25c9946c8f23647afe1e1328715e9e893979ae2ef5)
(br 95
(k 7 10 0x42527a287daa65225c1cd2ea11137a88cccc7d828777daa65e7b12544d1f246236272f5792725eed24697c2497c0c44d1997c1447ebef950a1c237058c9ea28df681a1e465050faf50bb2760631bee4e40d0923c9d46e3e9f)
(br 87
(k 7 12 0x874dc4551943bec9189d4f891c650f0911948e530f152272fb10ea16981f5f2a91123e93a7cb4e4a11ea127a9127443d8492a262269598d1ef912223491518814a49d43bed8a27431a3c628e32f12faed844e89cac26d1949d5088e98d1f052722368afb8c83790e91264a8ac2a92342a48d2458a7dca44a64621d062966b318fb5188b28c6298c629526b89a042df1331a3deb17)
(k 5 8 0x3d926b52cc8d8f510511aa347c647d8a9928fb8c84a8fa931193d51aa347aee2e9f))))
(br 125
(br 87
(k 7 13 0xa7296870de4f4894f94e4bca694a8a9f259cec3f49fa2915466c72343c7c85c3c29a4962a59a1c5867a8ca1a9f9d89f21a166a75360a7b978872527ea1a7b15c4e91994a1a21286cccbb438999ed41559dc43acc9a90d84a7e464950d24a5861b210f63bc4d0585c9c6094a449ea91a261453d6a683232294f54351a454f962a1c4ea1a9fa58ab8791310d5dc8e4e4f44ec94a521b1527a92be5a717)
(br 95
(k 7 10 0xab2062ace621a7e9b527170935095222c9345d4e3e481c5d2222e53a2cbb43c4c8788729e5e1432393c240ce3faae4e46d0f7c9271274a91aa70819fa91254e6ab0f93f5226091aa32468a88d7caa62ef5)
(k 7 12 0x2ac46cab8491b7abe44f44ab054a43d1b40c81a8c4c61a28d1ebb7ac5c24482a953e3e446d663e57651cf4769f2894650e0fe62aae1e454818e6c120617649cbe4e60892c0df31308d34d1249c50bf4509124ab4e7a34d0343d278ca941476f4be9621c978ce9328c7c9ce3609f2f8185765e7307397c0d1393860a550387bd62ea7)))
(br 129
(br 95
(br 122
(k 6 8 0x2dcab0b79b8b708d53a1e5ef903ea053e2a56e55c8c9b8a9234d6157332ee862546d11b2ad0b1d0e28d98860a62a71f298aa4fb17)
(k 7 11 0xed46488c351f21a3e9db2308cc5d4e4f93148d6e435572723223298a748fa4f0d4f929233175b9272331755825d6f1f4dc74508989f44e93150a1e2e3b448a9d1755c4c45cb73ea1a1173ecc42de1a8cc8d3a27c6d25c55be52a23a47df2b70735b886a5cf943cbc4f8c626d27559254350f2345d4309))
(br 91
(k 6 11 0x47d092628687693257ec30d9383aa524c9f44c9cc27c9d264fa869de132f08ec7d370503b94e5853184c365e20b191f298a6e3e8713e4b88ba9d222cd3213253cbd0ef5)
(k 7 10 0x10b2332916a91c3426e1a44c957aaac55898a6e1a2adea09d2ad232510e52c64989024c44a8be43d6556f58ba7c2760a4350523aab87899414f51053e94a7a9ec235093291287979132273123a52e27251822249552c6449cfd3e91b1192a4de732ae621f2814c4989f49162bd62ea7)))
(k 6 13 0xa5125466124a43e966997aadc898166655096148513250ef0d22f1976892c5df2828ab0b34ca532f7aabc899f22cc4aaac4fa1a89abc095a6aadf2a713e539322bc9947addeb0f)))))))
(br 118
(br 85
(br 119
(br 133
(k 7 10 0x92b1d0305cc0e6f1b20622ac72728ac6d03ac88dcde129508ccd5394b5722e4a1246d14663a84a8c466120f22467956b1dae23289284509324e92ad1578ad18ed10a3aba371952c84929398e91d167258889cc95217d925a09259689cc7459b5e32f7)
(br 123
(k 6 11 0x60d2e1a58d197dc9c1435398cac2343b937419890d8e898a4e76089988851cd278ca948eae4478ded7a9c6c8ca624663a2e53d4351914a25b4d5ccc6a71711b988fb5064e4949cae63b03)
(br 129
(k 5 7 0x1295ca133749c8e8fd5ca4e49c4f4af31b78b95fc8c44443c566293a3b47)
(br 132
(k 6 8 0x9097ec70a19092ad312a5b9ae2deb731e7610e63a24a0a3a254aea5afc6ca58bf4f55b9dc9c49e3227e9626289254ad285a717)
(k 7 11 0x51cd72fc4c6972327a4ed5348e972723a14a2952ac79894b9582952a21d7ec71234b93c4435e9648c9ec664e69c5c8ca7a0c74aa966227d72504989b4b795dae0b9346b29e9b64e8ec6ca59a652d15918b92b28bb5c90a7b1d8d8c1277372b6a3d2c54e3719126d3143a5931304a1a467a50e422bd7f2393c344646bc56464849cc65156386389186a2b6321a4568e8b9ce4e14663a94b911751b5e36fb)))))
(br 123
(br 95
(k 6 9 0x22495a062066d1ecf989a841431d86852e5681a8626c12325087da268921a1fc7b89a8582af11222686d4d411fa3ac7582b9)
(br 87
(k 6 8 0x1170a1a0a5b0b0a135d4a25c509aea585c643062f0d1278684498325859278c88d14f39d4e2efb23223291233114b8b92850d3ec4d91b4b609f313)
(br 71
(k 7 9 0x2c288ad4c110b50493bed82910c199a06988c189a6c4492e44662d70fd8989bc4cfb9888b8a3a3885a9a2418d0aa18ca948b9538c89892e59c66824dd1953e3a4952d06d60ce41b4b392d044bc6616b9)
(k 7 10 0x44cd711335e6319172899ae5707ecc6334114a2e442a8431dfa89989831d226f91534754a44d034d96e242fb0c1a0c9452c66174f12742cafc0cfb24f0d48903435362cc9b042a85662cd5a54d037da5a918984a66e96c4c43459c4ebf1d42d727f))))
(br 107
(k 7 11 0x34c519a68f2468a899a85f2af08cad5a6166909218cc6c971154852a48632122954864ad3a781e55ac707956b4d3e4944494252c848a8a52e6724861b051473ba2f1357c2c4f89f09f8cd3e3627e4e4dc4491524319a7ccc2e66b275793112aa52424841e642614fab58efb)
(k 7 13 0x2bc4f84492a50c943b9a30d57c9c5093e34421e4a8ca850d57c5c9ea0a304892850d48c4c4f930537134243691226d82b904353ec15cc9d7e15952d3e5fae4234d3a797f138bc0c43485b455e08d8c8d1a2abc5cc6c89973038b840c975ca7cbf117398a6afc52c85132c87ea4aa122a82a265fae48ba2685a2ad19aabc112956888960868d652223242da2af52b1e4efb))))
(br 91
(br 123
(br 140
(k 7 12 0x1264f50c1c42d2eb30505235383823ea67318c8352c9c2453a5284ba457218d1750c740e67123a8b88f429faa12b5221de5fccc4a66623529506375f4d82d92e732cc9791b47dcc99839d4e366f529613f4bf0a5a9a2e83252975ccc415d97d0d169584bafc31a3c24d1f730c66fa993352c378851bd1f538b850cbd66eb)
(k 7 11 0xd120e85ae4598f98b8ef496162cc498b3398ff1b0937789e31897d2d66b983a848ea624a55a1de8ea6c50abc4a55eeb86ad481a3a4c61a5a90723a41d0306383a8683314e89d12518d3b0713a10a6350c35d6494a9cc44bca450c752d092a760f415cafc5989d46e0e2bc31e0e23c469ccc78fa95a212b508a146bae1a14ad12850b11b83831a94b38fd057305))
(br 131
(br 95
(k 7 11 0x434071a5a0697398731030c7533c8999e6230d75ab44b895c251d4cc95aa7273989b08584a3a73818632070d11d818512347518ea67375a844ac9384887256a99ce4e22e6616b398ad1f471284c70981888a4a939cc39ccc54d6b398509fcc70375a744b82067998a829756895aa675a067f508930e6eb1533992b49c9d3312547542988508a325a0c0d3ab9)
(br 130
(k 6 8 0x13eeb38c3411a859cc59b1d4ad111b398959ce4e46dae04fa2ccd5e49ca0c6c499666524e9d0b3979cdd6a113a2949d08fa7cfa61a0897295a252ceb4cc99a7b1911bb0d0542b9)
(br 90
(k 6 9 0x5562298ab439a848891b0d222425421d6ad98896bbd1754e324c61a790795689726c8ea64e240c6b21a21ce64f50cf44453722240e629d56875a4c81a1d4222250ccc1c50f03087a5a4e1b2f)
(br 140
(k 7 10 0x2e6a67526296d7ca7a3e4b5df3b45c5c93a4ecf626649966b9a088b9de7346a1c0eb4b9c47921a8da455a21a8f96675a5d722bc2a6eb3189f8b9e459a1d433d0ad2e5262e4eb59838a748b90ead468932bcbb49c43a2f331664ce2ea9bad432f)
(k 6 11 0xc723a52b44598873e94ab907545c87a58c627966093a59e452ce63fa1e3612e57a1d724cc3fc6d2711a7cc0c1cdde3e50f4b12e4f8b349ca9bad033f86521d5f3d15e2cdd61cc1fcc68781cbe6ea1)))))
(br 119
(k 7 12 0x2e50b14b4bd21399154855e52d2e283091a33125e85a1e064bc8dc848dbf65aa1242998509673b8d8a14c4d72e53d7e85694b486569711ba09419089714abb97a86122ecc7212972124ed4b2185c644852e176a529697849318190329681a5e1ab52664744e88750c248aae606bf)
(br 129
(k 7 11 0x989b498a12973e49ea9497bac212f98f818d5b093ae5e8709b21d1d508ad9888492f98a1ceb86ad4568ad345224c42b662a527a1cd5a14256cbe1b093c893c350ed312709d88942eb8693d34449e82b91414f49b50c263f050276631f4d81c6629d11f4bab41cc872882890f2f86a86122b49ba842866f0d758a0c5424b418f89d25e5e8bcc497bad72bf)
(br 117
(k 6 8 0x3991f375089b87369a864b170a0a7b199789ea1ab50a186b4c23e7a2e499a3e5f198bc2446e5e5c89d2942c32f8da844e87158542b98c84e8bf508a146842a853f271334fc5e1b05)
(k 7 11 0x26d1f4ac97cdc86ad459a43190b3236a58ca1a1fcaf5cc1413cb3509278688ca1ad71664252e4b54b1f9091f0a6c263ead3442b47ca855e2c2a126ead6bc9428443acd4a2cca56b847a84ad84c643449122ea15789d13ead245af0d9790d0c752b460ad3))))))
(br 79
(br 92
(br 130
(k 7 10 0x31c41942af2329713d525418fc0c939272c29cc5e32eb22a2844bb463e3048a9158bd8672454eb26a9cb5d278c91b47d0b1153adaf19097305a28cc9e82fb2164b47ed2e3e8a885a4e246fd378fd41a04c19c9374cd3d0bb4cc5f22c7540ce6320936b9d71949c96a369988393c2e8307)
(br 125
(br 139
(k 6 9 0x19cea3950c940db4f5da961d6bb49e4b2d1254091596ce43c94249cefac9275fcc475a4e08720c9396d3d2713538bae9719)
(k 7 13 0x24e7ec1c93c2c8da4f0d0a14a97f1526e8388fa0e5fd8d8e12f8cc1dd628d2f6b89acbe4e6321642c97c9e0e217070d13c97f27869074c48fa0ea118e6ba0ea314da7a4e6ba0e7926a77a4ebf8a8bf1d707075dbe5e4be96d749e327524e8c88fa364660e8aa8d033c903508c75f85fc665e4b53526681c7c8cb1c81a4e49d8ebf918c749e1687))
(br 95
(k 6 11 0x99a4f0d22f0923eeb09b638abbf52e425190fafd5d8bb938c70eb1509b3a90ebb49e6625f1949dd7071154968224e7524a8aa1e5e554a121214325436a221c7598d5d1524b41918989e492a862f03)
(k 7 11 0x52e2f073ac1fb2383a164348ca5a3f63e4654184c1c7e9df032128688fc1e5a8cc2d0e3f4ef12383a172d047e0e869c5d7198ba5c495198583064b378190940c9b17622f0922efda5c65de18c40ab3171f409f4b7ea32a5206938eb2ee96750e29294b7e89719d4a2bd033aa1c42c96a4727a690b25e9b89318ebf27929258c84f6475f7ea560ea1))))
(br 95
(k 6 8 0x13a8684ec9e0e13a50c5dde2ed333bc569430343c24246bb31e0e4dd07262c181a6c494d16090334d4240d1f49d1e47c5694750c9e1a3ed0311984a071f2330720683a1a82c9d3aeb)
(br 86
(br 99
(k 6 7 0x84892a65176bb4c6b8a2c35314689ca97178cc1c34e2e4387993846c84419a72757871079accc445e3242d173cc85aefb)
(br 78
(k 5 8 0x759e4d110975c6449d2548519758796bbec8b8fb9388cc5dd62430b1fa3cc5daed3)
(k 7 11 0xd720f3120e43c6414a43c25de4f49b22f0926284a1e0e75883a2c919fdaea120e8ba4e28f0711a9ac5dd62a6486467f090a5f5331a2c3ca8daefb04cc9dde131485f6a5079215f6eb8b8a3aa65713d3cc5c996bb4c8495e3bd3149c83c244bb5ceb919092624b8f2d714b4f62eeb8c91749c49d198bbac388ac9e6424648d2be7998b5df62846b9d6791d64bdae631ae4b838a8c7975c5da70d)))
(br 96
(k 6 9 0x9126c45df682bac828af24eeb7da2442dde14a2951b2383820e4ea582831e4ea51053aabc86badf6d1093becef27a8290f0752907758ef3ad1e26caf22e83bae1aa1)
(br 87
(k 7 11 0x1fa47da70511a1d5a641ceb3ed2b1920e34c958cb1c2430b435a682875b4c974a875a2e82c65129d14a4e8ef4b841c9e0a246ef10d93c2da614b05089295a717097c660e34e2eeb0c741882a24a569c9df6d120a41e6e41c41e0b0b23246c5d063f50b24f0727a90a33054248ea1241e4f3713d495f67794b17c6783d16462131f3ec1d46d8bc65a647d1724efb3bc34e2eeb24e84877d2d2724c1e1aa1)
(k 7 10 0x20eeb1de8398e11a4c4ef69c6c989317db1d2aa5090cc469c654a7584091b8ca949b778fb4152314b4f505529371b13675c360ea1082c0da67589129428612871054be32eb8384188769a944a91b43a85de0896987f50c6c1c52e3f50512a82a430b69a75aeb3))))))
(br 73
(br 139
(br 95
(k 6 8 0x4b97641c5095a4ebdcfb130ad28aa16991983c247ea4e998fd27719233331428cd2e0e18283aec9749df63053118211c714bd4c60c75eeb9)
(br 119
(k 6 8 0x2844a942a52126b8d7242a57d84bc248ab5da6ad0a542d2e49cf71ee978c939096a62977b95df6b9043b4e1246c8f232a152850c6498bed72b5)
(br 71
(k 5 8 0x7ea16bb3dcb522686c1408352ae5ee2e5d71914e23246bad6a5c976fb)
(k 7 12 0x2167da5c4c55a5a88ca5d72f734c25cd70e2b98c9a65a9130b586bacd746931424839ef1314eeb119414a15cb5ea613946d4b51c1cf78e8b946cc720a2e632f735c14af7569766b87142d72fb34e9e6f025e170796875c4d074360a3aca731c1d6b92ed42d7226a59ee0b938a85d6978c8b514ab907bab483ae4e246a5c5db5c30497938c1295eea77d8c710d56b5da72f))))
(br 151
(br 123
(k 7 10 0x83ae44c4b983a1ab510e4b8eb35c3892e874a55a142a513188bad6a2be35e96295073acdea110e94a5d7319232465d66b860c3483961285d7195cc147594a4346b9d643843a965319568a146421e32eb5a825e32eb5991b42c839a30d04f4788b52d0e3bc714b8eb4c54f37c6572fb)
(br 119
(k 6 9 0x35cb9173070d7568d724e8750893ab4b94bc6443a0e938b9425274bad424f075c8ad2e4a184afc6b8d72fca52d46bab612d31ae2945c92e98c364efb)
(k 7 12 0x1772712e93ae4c70759764bc6413ab32e5d70589882aec1be0ac721a8ca5c56b4e1608b99976465d64ba4eb97db5c5c8ad2e5d62049d4351a25e163ac35dd635ceab917e15b0935c38ae45cbad2f5329635e670d8c8b92eca7056a74b9b38fb1de1a4645cc16a69717212e3fae6a6bf938528b9294b313c6fafc64689ae49d195cc1424e9d5cafd8f07)))
(br 133
(k 6 11 0x5684aa84ad2cc82ae69ed707da82b921d134164e1134164e97a7c1c2d486c15193ed1e4145c9664bc6482a422e632fba7bdc4757214abb2d4b9968f721d3b8c86bccc5cbddf6ef)
(br 119
(k 6 9 0xbf63a362fd1993c242fd1993c344364efb22286bdc8c93d3dd6a3dd3321247572bb14143c9d7f07)
(br 123
(k 6 9 0x21a2d6262631b4951d838829077dae460ab498a0eb53fd7c2d446cfeb92798f4f1425693a10ac121ab520e86a853624f0d44c8992783c7572bf)
(k 7 14 0x7ea32975c8b38d88c9bd8e21a2e44651d5cbf486a352e17319759052ce364644654a5cc158e6f14244d1d5c9135a9f6284689726916a50a360a7faf863c248d10d23ab95d84b66286ae58e9b109868bb22c975c8b963c646395312e424ff5f31d7243c9d7f07))))))
(br 82
(br 133
(br 67
(k 7 10 0x69b5cf71a645cb37b92149d1757893abd8efb172454de172bb3de5e514812755f070b357a0620a90bed8f1f26ea0a2210346d433784863c8c63bee422e4d196bbc3dcd73b869b5ca7a6ef7598599a72f42425eb369ced8e1ee6392ed725f090c790cedde1764295b5127669ce62f19)
(br 55
(k 7 10 0x14583883a0a1a7398bc6502af1056892b25d724144793925d73178cbdc8e8b584a42505174ee32ef08babcbb8c91e2ce3625d72d70fb569055c8599473b6895351c6bd4505073578fb5188959cee32c7)
(br 43
(k 7 11 0x2829522ab9344908d32148325d5a3dd7234da2511664d98e1ee63cbc34d8f1f12d7b92d466c6ef4b8254e651bec51b4c9757cec25c8f07344abd422bc971a67db1d5a2bcfb1218f98ed368a6425d2d3ed723ecd3688469a6af09540a4244cd350a5c518837ba3e3317)
(k 6 8 0x11f3bd4d07ba3cc796a6449d5e24eaf8fc143bcaf9d857c4cf72553225c699ee47d1963a3c586328f98eaf82d1c34dae34d1e234d3578ad46441e0ab94b88d246971a28cb4d8f2f))))
(br 139
(br 67
(k 6 10 0x3ec3ed46ef0a64c48f35cfb5195189c644267a988fb8cb4c143214a5f61a70315afb41e6231cc16889d23c7eca4c78ca34285fa096942fb57cf5a6f9)
(br 55
(k 7 10 0x1eec12467dab456b441ee2edaf53475720fb578bb6bd4c50be67afd1ee48cf74b8fb5d9233ed46ef0af448bb31e6208d7dc8431df731568fb040cbdf6af68b4c4c53daba7241cfd226f7a8882cdd2931d1a44ca3172f78e889d3c99d4489a966317263cee5e4e47593153c47c4ceb7b96c838a775cdc3ad0263c86a719)
(k 6 8 0x2b440ae546d7146c720a49df63ecf78c82fbeda631cd38fa9c414f75088ea85724247dcc49ea848eae4759ef195aa3c20ea19e8d3688d320c5095d2f1431d053a04a14aa3632af)))
(br 67
(br 151
(k 7 11 0x3dd0344cfb41c1cc9d2e60e48d1318d037dc9c8d93349c286276f24e4b95f7b83824cb5f64cc7da8c509f6b37b8bb09288abcad142b375c642227cc4cfb6b98ed31274b5f622a974cd273de0e166a12d4598fad3848d30c198c5498c445a93d69c2606ef)
(k 7 10 0x44c4551963a4efb08d89bdc8d84f2ce9e0c646c9d1957c1c3ec59c1e32146f74d8eb41c5695e6331d1a0c663a34fd7cc7c34e1249cfb25a9ebf4a5c1e3252cfd0af8cc1d1146869a32fd18e93a370916a8c9a71124e8dc1e82ef1f6464fd638f9232fb6b8b91025c9bc3f52e81c7c8c93aaf838c746d03263112365162307166639722634b506321727b237419ebf5df23))
(br 145
(k 7 9 0x5cc9c5cc7c5c8d38fb5c2550511b2f83b1c13ad789863c9df64f4d14649d31e0eaf093c0cad29681ae52e4855e11a4ba54839e58eef11f3f5721378cc1d5e1d646e0e2bdf71920ad36b8fd1fa28d058cc1d8e46c46e33070c79893d12e63d2e32fd40dde6f)
(k 6 10 0x4f60b130af5092f0722681bec83849e27297d8d182a34758b9274c72ce0e25ceb166af7d8632cdef191f6ef1277d856a5dde09d89c142be32fb6b98ed3)))))
(br 133
(br 87
(k 7 11 0xde63b04ca2cc90a25a72511a2342ed1360995f6484c1828b341c48e2260a42655ac3444e2244e460ee5998f217d9210ef1369ab489a1222669a3ea61ee8b8738393cb3a28f725e82d548f22e21d67139b9131ef430f7899f4939137bd4493d652186a844352d48c454fa49eb28ecdd4228c8aa5a1823dbde427344c63a2639c9df624e8bc7c43cdc938b39287b8fb1da6d1)
(k 6 9 0x96c4c56c9c21a9b5a825d1f1359bdc3dd0d5aa12ef16656b1c2128f25d4226c32a5e1a2470d0f947a36a15d82ee1ab528492b4d6625c242c74b9772318efb090b1d2e47c6f59b4d5ad7))
(br 139
(k 7 12 0x18e86a34ef1f6a70fa14e873ada20de779f4eb0de47b5d42bb04ba0f0943869a25ae21cd7212ef86ad40ded74587daed0e35ceb24e75a448a9d6d353869c2444d1a77a1d2ead1237d856ad43e5ee83a84c648d53475de04ba0f5148a220433bd147d609053eec250c351a0577d9f33d1f325043cbc9daa6577db45a6af)
(br 145
(k 7 12 0x23421b0943c9c0ef277d89b21a8d0c72783abc84a4e4d95e107469a293abdf6c70fb41e7a508a321293a5ceb868eb222838eb84a1a63a5d5a252d3599251f72946cc7435764dd2931c75c344ea5263927869ed5ed721a07d86abe4e2424452212ead3ec35ae2d4a140d0d3463aef)
(br 151
(k 7 11 0x21af735d070b383cb414ba1c3507578b341c93977136b90775c14899d62b5ae1fc82a2686a355efb1277d9de638fb13b136bb4c778d183a2641c598eb8990981cdd4235c86bdc88a5a86c1c25e1a15986d2e12ef5a90d40d133aca8a4f0782883a1a93abc8da1a56976d71f3132c2839a24855aeb7d82128dacdaf130bb6bbec59bbda687)
(k 6 8 0x3ed131397b8c177c348a8ef86c1c898c749df644c6092757c35ee2bf1b49e0e11b5ac25df651137d89a96b137b91b4b60ef9))))))))))
(br 124
(br 85
(br 123
(k 7 10 0x22e16e9181a857f1d0629fb3b28e2e4dd2d85abc8d9338788ba3c9dc3d4a11b1710f958c58bced5f011414dc92d7e22958af25b2585859cac3f66280cce1ed711e40488b155e4c42be9b92a857e234b54f488a7a7ea5457e3a0a2999a9faa10673f97ead10e14e873f8b55793147498a168ece4fd37b166e46c9e8b38dd7c99bf61f13)
(br 135
(br 107
(k 7 11 0xf513d42a844c90ac512e14e52d0d0aad142264856289ea84c57e80dec520a149156c4c80848d179e89e8550c147ea7a8088d7a8428db4d25629662fd5084c521a69b498a3424cb798bf58a0b7295239ed042dca63791353cc442cde5296f214455a791324c6222a490a5698b169a167310999bd0994cad177e885a5d1110b37a455a95)
(k 6 12 0x6394a5fcc40952854aa7050a949153bf5a71327a899314a97e48453c4c3b94e9569bd4a198a2b450cc725d5aa52bc31e86f59090912ef52bd2a1eb435fa26fb))
(br 139
(k 6 10 0x12515f012023f50534cbf898b72469f2fdeb0309f2fdea2629e97e53bd6060a54692162bd58e234c557bec3148d13d89ccd5e3d47ea844fab42b64289a96c56389515ea108d57b15a6d7)
(k 7 10 0xf515f13050ab6122b456a9e260de53ab5eb0307f2270b235422bcc17a8579217aa358a216f5091928399fe430944d5afb057c96b282882abc46b4e9e146445a68f27a6286f5086f44abe2611509562c866622a89aa48d11246b166eaf08d5098a0851e6429f56848e42c5a7b1df6d7))))
(br 91
(br 122
(br 95
(k 5 6 0x10740c8d20640d2e811174692945cfaa923646dd60fe4bd37539ce06ad)
(k 7 12 0x48da70712e09ba63538bbad6a12985a0ea9216a5265a61414c62e4cc3c94a2e23d32972524cb4c1f487a068f30881a9c47a5d022368388f81d85014cad4bb2f069a665e25e2e2469722e2ec3fc6d32b5132d3838ad22ea51ae69a868da661f210812368d9191b40c1027d97c2c90a5a8dc1da607d1268f92a631742c4dd1e9893108153a3c569f65f0314b39a3640c1d6a87))
(br 107
(k 7 12 0x75a07374a48e9039e91e0979cc8f8bbac4249945e7a23c1ce7b1f059c7d239e9fd0f039ba849086345c97a429ea64f213d4cb1413d39a452108d39cc4f2ad94c3c3ea025283fc1c8f10f2644fc5cf242c8f2167f43cdd42d3007f59cae1e29c7f7591f1099ea567f81cdd4305)
(br 117
(k 6 9 0x9bc0cf708f2be6e91c5c579177b8b0a64a12b65eb5039a862ed31365482073736d35424dd5abf246285052fc95ad63644496895cbd5f8297f1b7b8b520a5fd061f01)
(br 131
(br 132
(k 7 13 0x1fa7924ab512e5ab145361e123035f95f53490ad4438e6bf8d89763ab4428fe0258c7379ec5c7ea1c7ea9a10b4d8d944aaa9a8e8a5a668190f598af1fcc636cde7a993987ec9458cd39592f0e7179985f9ce061fc3fb4ea73d40856c858ea1)
(k 7 11 0x16a1651b0120a1cd6a7d314416461ae2e318319f48d6389911b212661f48d69c5ce6a1142438639e4d312daf9fa53a844f52d3998f171a623ea139a1d4b3111a5aa4a23663c1446cc7829ee9911763cc4a5a421ce8a22ed39bcf45fa2e4cc95422d58b1d))
(k 7 12 0x1327d03ecbd43094050f0a6ad6968790e0fab55f89e95b2945c4f63e87528bf8e8a6a842b456a656a17e7315a8750cbc08139cf42967a56a1d422b4a6a6c56a1d6a26c4d91e39cf60a07d3991e26c7340a8425c22a44e6ad5fc7e1303082cce023145a943258e88da2ea123626d1eb51424dafc63c3e62f7)))))
(br 79
(br 99
(k 7 12 0x18af50af12591ab5ae25ed37ac2c2fc5098a9312d569fa62a8e7628e1643c50c166617e46a16136bf7ea841e536294505465fd56a2859094c5faad14223aa346b1647070d33e9ae23490b4d5e142d710af560851c2c7aa34d35285091aaf12351a42d72368b9461c642f5628870c6484c151cec4188d51abc48d2e2862b091154867650e2ef51239081c68f1511b1751b5d5afb)
(br 141
(k 7 10 0x10515afb0f5979f615269bed1f75afc14eeb808d3152bf7a84b5eb477dc3c7d9d623426290aed1afb11a54afdeb1707ab047dab4f220a7da94c1116528a97aab4538f551976c54682ee429b0bb7ea16a5176815089b212fd13b7a8754daa57f07)
(k 7 12 0x40c84bec7a8eb11a496462ec1dd773d69abdf71708d918bb22e9193380abe0a10348deaa95f854bd5f6136bb11799a46af5085091b2362c1c2a60e34df69290b1a6fb7a9073ed0b2173320e929fb2334d4215e6ba54f5609071eb035f887bd469a06d71f643cfb999073f64669abd8b3720640d0b6b87da0a5fc0ceb8f85fbd61e04f66f036b9d67ab0475aec3d48781afe2e8f)))
(br 99
(k 7 12 0x404f52164dab485c1483845e0ead7e8f523e87ab61697087b5c48d2d9da2f0744d5a43dea8d22644d1798a0245c5691a45dfb1325a8f8892b6270b6b891a2efd20a12e6f24e5b0b83a8444d1f0af56c8c7ac5d1a4148725b0111757a1ef52428990e2349ba1d5e87ab616fb25a21cfa0579f4fd43c4d075092f12925e8757c2dead3)
(br 71
(k 6 9 0x16af743c2bd424056a25c7bad5524a480c1457a1c57bd51a35da72f095b05ae2bcf722657b5d4220a96b5e021a6d77ac2c549f67b825d822bd42fd9e83dd053ee8a8d4f60216157a35eb17)
(br 87
(k 7 11 0xfb0fb60ab42a4d342cc2f512f7d9ee28469a1e0e152285fb07152fb11250b4e2e1f6ad23e83a848bc048ba5ef5859cc35d2b8590b8392312e37c5c1bdae7d92345e0ed320a7e843c144b4df1769a240631ad3317699177ea867a06f82c2c8591b17808d311a41da72345c45d1a96c2dea81)
(k 7 13 0x4dc2ce03050892488180ad4182ad878498a11fa85b04ad37c1c5a95b1f0ba45d2956c3ce63045da843e977010de85a1ef540a5c34cde16a829bdee0e6f73ae3e2cc82d1d298793743c5aa02f73ec24902569768d20ed397889404f520a7daecad037a060a87bf4284895aa7ad38ba9c29ef55d95a3f53d079879f6ad608fd3d4415122468bcf5424153d80aed02d7)))))))
(br 91
(br 130
(br 117
(br 92
(k 7 12 0x1090fa5f8a110abf83ccc1750a23c972028b52850ba507404fa23290c5c90943094ecbc9188ccbe1240c934344ec65078b893c043cc1e669f09b06118c6b978b341d3337a950a3a483a965a2942ce7a852e92f43c4991e42c5c3a8a28b4e8b0a4c4ae3687c0424e1e4de2ee910a484b396885b6c1cfb41)
(br 80
(br 134
(k 6 9 0x25691aa31d10f8edac959038e8b340ed6a724e9192340e3ab512717ef78ea5611d478f727818bf41d3f3312604324d1f338e87d215074653f17)
(k 7 13 0x8ccbd1704ae3b277487ba2f1d1ee8ba36321f5331667383d1442852cf4da4f45f95e333e88f204204734b91e1512067b093f9b4358fe7d9787494a41ce94c9cc83a3274a04398c68f8e88bc641cd1e579033fba51b3725e24c8e91a730b3a09fe0e4ccb51074f9f44cd7e83a568d8092f236331b29a97a36b08632cd3345e0e136429f60221271215618c9234651708197c2422e6b9bc75d29d))
(br 116
(k 7 10 0x8bc3493a2e9ba3425c8f93888aa32745e1a9b9f41c51a2530f1332f3992b49c93a2e40e6e8d0fa5491a4ccbd1eb50de87901479430a1d765f190fb2b22e87837a3c7d97cf497a3a46cdd02a512b8b8a28fa7928695a664e21294cad199790f1413c933278084fa5f4547497a23093891d12e21ea76988b29d0938cf4299338491617f270e70f539344f5a65f9f5029d)
(br 128
(k 7 9 0x1951b4514546c342348f2c90a2373d2370728a86cacde7d12f398b0c9d2f4787d2363617f270e30f23693a464e54595a361ab524e978e643c87a352f27e3649c95cbd1ea5107998bf28b0743e5643e4628a52a9c990f61e4d34f9f64e2d4990e65a964a51f65e9d)
(k 7 10 0x204cb1d23425d024751a1031d47ad4a509f4744f65f0938a74a2853a044582fb4d4e52d32718e8991ec4ce0e42a7cfa0de7d26621ed31be3a20e6f4f9c44f91a52c593ec4552584b09642bcb63dc4441cf757907af951878579367d4686b2663dd5e45d1e50e1f518e9c56b0d)))))
(br 131
(br 92
(k 7 12 0xd72c242e4242d2334e027d05fa4e3624d8e29f0b69c5c2928cbf54290845a9485174aca74aca8a1be5e858794f9f6033323a1e4975290a28469916a50a14ccd32ce7a85268850de699064ba94ba0e7330ca8b4e850a4d6327ab6ccc8d942b32c2b398e59c2c9390bb390b95899a167a216db013ed04474ea498854b84b51b47d337e9f53e22c8334c3ea5d4ad1)
(br 107
(k 4 6 0x26ca50fe216b339a850d2468783ec05a69d)
(br 82
(k 6 10 0xbb25d024648cc6c2167d7ed14e62cd234cd8ea125685a6625f2b4cc2655f0b398859ce3621e73246974e8a11424bc9d8f01097a29a623a46d14e622e362358ed1)
(k 7 13 0x21a1f48dafd2350a6c25cd33e8d14356a16334c37ccd0b3ec04d14dd0d54813335b4e8b011234b83da1701699f53a52ca2cacc709b91f42e8b2b3989d86f859cd8f63068d15028693a63c8c31e4eac8550864f184a0a164acc7468f673a2ccd42af))))
(br 123
(k 7 10 0x26ce2b5404d10a11f4d12b21a34da2d0d5e8e842cfa68d8c408a0c5cbb4340d729704ae034122cd15cacc0df415c87b234b0a530b1672f18e4f65e4ecf631c9da8a7340d1b1f6892711f9da4e7b073515a2516568d1179e9a21ce5659cbe021672f42c3d91a85d14346ba9e8d159c9c408b350c7632a5)
(br 129
(br 107
(k 6 9 0x123212389661d27d91a742529b9294de828174a944e88b1174152ae48493d8fa5623f1b11a858bba1683375292b16b9e941959fc47cf69d5985063e8ecf52b22e8587da091b378a84fcde46a1)
(br 92
(k 6 8 0xfa27c9b918e947d4a8122e1f49d84a845989ec5d277489d1847d23b158fd04549364b90f4bc4bc7d4ad1)
(k 7 12 0xa0cf49b88fd165647e7ae9053a7c8d50c6446a169788d8fb44264bf8f9192324a63ed152c7448d36274815f8979331511d2ceb5d047b39d367a1ecb3456c22742ae3a4ea863226c9723a5349b368813ea8447a5e29a8525e3ea56881ccda3ea841ce9ab514523c9ea063e2052b3453d97a944bc284719e97f271423897e4dc7e9a49d6621c9b91a75d309)))
(br 133
(k 7 12 0x9748e02455d2265a2af0a2853b0a3223f450fb6195a0494b45d2a51524990129e2034550451206567d4b85129eb0c5d3a12f47d2e47cad193454ab914a4ad2746d665c84e859cdd424c9fc9b9325a859c9c734ec3c8a8a541abc52aec2053a2724ae828152b4dd20ee4fc8c282969de1e24e8148d5e5da9446cfa4cace02d7)
(k 7 11 0x10d9184ad1e3ea662aaf009d9dd05033d252d14add2a507b479261ed3a03ecf52ba0ba54ab91721ec4c893d053ab30b9a1a468da96024ad151424c93b230994eacc5a95e1a68145516505014ea95d2d7))))))
(br 136
(br 123
(br 82
(k 6 10 0x26c4ec1c87ab455899d3411b1ba6cc61e0fa9b2b65b0108fad494c3d36e90e63be8611b314b61e4c51f5343ecb56ad11334d94e4b51d4796645d0f4bc235a28f11f272a68bbad1db9a1719)
(br 117
(k 6 10 0x9d2b62e3bc8b2a62a4ada5c5d1b191013a519468a1ba531465254e91b56c3ca188f9988b283531173318d3a4cd5abf08b26d7e22c8f218e94c43ec3cef2968f4988cd4c4591e4dd0cc6b5)
(k 7 11 0x4ca2e2b55620cab25d072ce322b49d5f90f1d2ab1d28693abf0ea4cd57198ea442ad3a5a886ced2e8383ca744ba06b51195685f957414e89713d035a9a421ec7998ef2fe7681a36629b15a49556344ad5a83465a8fa33532520faa92d4ad68d0d2e18c4bb460eaf)))
(br 116
(br 129
(k 7 11 0xd19ba9454d0b47ad4528a2aa6a5a8695a96ba7d0b56b8bf1deb575c3422f5d8c94d2bb292acee1a443965a243d3614e9597f4d0d1a6a964e15d529649b6b93313350d1994a9443cee52c95d351e49e1ab575a3487a5645e3243d3614e8d13253b4cbf25629e32a59380fe7726cd2534e2b52fe121368d22f19161979deb528e1cedf0f2de87933938af9fc3e95d3397afdd69d)
(k 7 9 0x11ad724611a5a93ad393a1f0b0972d44ad1ed315f4cd3abf9389b8789d257172870f84bac849092176357847a1ab55d8994258e2324256b170b52a49786c8dd62341ce629d31c5be865751d9dc249d8a1c755609784da66e94c2e1eef))
(br 95
(k 7 12 0x1090ad2764f0709348d158d85aa6c4e95b0987bbc3e91a267074e83e93a56ccc83a9e4e29c5aa6e3a274ad84c0c92a1a26680d351a435253e846c6426e4a7d0a291e4d46c045389726e0e25ddf0d5a834d5383894ac32f54e072520f1913b4ce0e20691c95df0d1074bd162056a49d4e4bd2799c053a21286a44494fa5a95584a7483a362569dc1d3386a355aeb)
(br 67
(k 7 12 0x93a5f0112d4092734d3b0720e689274782ca1b0715a52cc46895a15ab592c265f03101939194362e10d69abe0e16a56c944c56a495a70712e4b56b014665eeb0eb1d74b40c34606435d62755e63c8d1a40c84b1c858d191abd5642d1f246c723e314d14650d14b3191d2d0323291bad2e47c8491f41c35a1b2357d2c294e71b07324e5e51d0d91bac75a622950985c0d6aef)
(br 144
(k 6 10 0x4ec1c399a7254348e98a10d3ea5c3ad2e3ad327956884aac426aa62a1a974e8559e44bb454a434d1468d1435070d143537232956aef)
(k 7 11 0x26e1e84c0c3e87d5a883a9e57256839cc4ba74ad5285a9f4d11564b8b347d3252ab612ef22e8384ec961e24a9d2b4b577bac4b95e2d5ae31c5dad4404d152a5dde2b45a8ad4652e275a7071235ac05d613a63a9443d6ad71ae1f4ad52bbc8395a16a7d344ad849012b54b0312d5a85ac051924e43ce681c953a56bacf32f))))))
(br 82
(br 116
(k 7 12 0x1014241f5431512128b014e8a9a068bc647bc86da27519ae91748dfb4123e34e2e80887c7c81c8c12e817ac9e12117264daa11a6d18a923039a6c774ec3cd390d3425c6f7a9fa1325aa748d2467d909174887e9bc9921e7d408b51f493a06399228d68ca4469290a7172652e2bc5487377c3cf7558f56984ca5cd312eab23642233174889ba648c9a71708157aad42156949cc4650655abc87b4da31d)
(br 123
(k 5 9 0x1732141cd1053cb355c7455ca6822cca0a534396bd47a94f107432ce5229eab45e3b19)
(br 144
(k 6 10 0x96a1f4d0b911b39b441cd8ead55839abcc7106bb28697968ad8c81647d1de86732528310639ace1e31caf055d0499b1a5e46ef)
(k 7 12 0x69a074191881cde521a6af96bd48da4e91c048da5248e2a3d65aef0a13440ad509cd039bc2456aba94c65de505173440c34135a86919094a60697073109478fb03a088f68ad411f418aa325065a534b3cb6524b42890268d343090268ca423e82993588a9410a2d1a6a3cb328231cb368cb44b6827d43b4dea097206b54e94556d043a87912e5d4c85d98f6743cb44b8f54264687d36032f))))
(br 142
(k 7 11 0x12e46932c543446932d115646942454bb2c697048acce6252918a8ab2cd524dd2f0f7788fa2e468aba66d722f0947ceaa110f4ca8211aa0a1e9968bd5a6e920e7a87494f77a5cb35585a9334941c4b966f5968f525ca7ace1e45d0714f55ace32f7)
(br 148
(k 7 11 0x81c3425e6ef50d1919034bbbc5ca12778b520697152424994b8998a896a6566d37acbc0fa975c9232cc974c91b210879a6751f5725a8879a6910fa814e8d712740d6a68bd51a3bc2ce5e8a84eb4e4ef54cba455a1e7a887ba50d46453682f54b8f5156b912d7aa6566f7)
(br 76
(k 7 11 0x1a68aa1ae90f73a4e6919a6af20686886c8d2d808579772343cd390b5c3bd5a25f238086d10f5992e9d74c24969094892db0a022ac7488f97b4da2f5107808f73a4979d30157859a0f2112f8390f34d67016b8087a6a5cb356bbc4be4659c04a6a460e69d59ba6121a72d16a5548f4b86b1f48f69cbca693a48e12e9059a3cd196bddeb41)
(k 5 8 0x242ef439197b9d2af091c065e74b5c40e2e31cd3359232072f4392d465ee465d2f5)))))))
(br 123
(k 7 12 0x4797e2fe1a9b063a8459aa68b88ba863a8f8c89ea3d0f80a9422e8f52847a25822662362ec15092b4ee0205162e6546942c186886a433b49c28e9e29473a9c5df6af202202b5448b54b8499431924f0152966d70fb90a0240429b0b466428097485a327ea052e29e7f0ba4ad2780ad56605fa161b2723b1923286c2cfd608a94650b28249cfda9a2e8ca3a466168f43d4ab9)
(br 107
(k 7 11 0xa325cd308ea94898b844ce5234568eaf0b5698c734d3e202d3a78a1117296724d6128aba491a4296a9e8ba4f0157c2c27e4e28446d3d8e49c48e9e48e4f0b57bec5798e4b96a538a0bf480b4cde40509202b591874a034327a95b4e2e14195ba4ada76a189a9dd17a7c06170f)
(k 7 12 0x5089568c24a5123509a23f4a129ad1528a123582af0b96090991afc172c121268c8e06424a50a12750e206851fd72bf18e398fe424c7998554d1a68a1345fb33918448fd68d554f10689d8616af7dc9c1122054a8aba50d5784748f528b94f8c15fc6414b3d27612e9818a513eb924e49e16af7dc5c2bcb980852a2aaf29cc774894b0486c74899d2a522e3056a1fa9768ae6070f)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101] [] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
