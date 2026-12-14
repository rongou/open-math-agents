import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Based on the merged proof of Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4.
-- Apache-2.0. Bit-parallel propagation by Michael Siebert and the open-math-agents contributors.
-- Extend the board by a red endpoint. Split on the indicated cells and propagate the two
-- progression constraints in parallel until each terminal branch forces both colours at a cell.
namespace EndpointCertificate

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
def reject (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma reject_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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


lemma batch (g rounds h tree : Nat) {s : Nat × Nat}
    (ok : reject 218 g rounds h tree s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject_sound (by decide) ok


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 10000 in
lemma root119 : ClosedState 218 (0x2000000000000000000000000809000000000000000000000000000, 0x22084010006100000000000000000000000000) :=
  (branch 121
(branch 140
(branch 96
(branch 106
(branch 154
(batch 7 6 10 0xa14688d2568aaf0da42c35885a1c6ba7aad1ab912a2753617a9e9e49d14f2fa76955982750ea714e9587b84559023c8af169599674f9e52a9692f10f4b4ebd4106b363822e9f0f04b408e13d93d43d2d4f13)
(branch 163
(batch 7 5 12 0x1f61025f0be5712c6f4592d12ab93dacc20c419ec8722e4222c4588741c2d2aaf137a6a5a2cc6f93a7a1ed624b442d275ca364211f36ae44c4f590a850eab1163d9275581f4968b1727b06d5586d3d916878784589539b85f6a711a255213d9620831cd024ccf6fb5380bdc84971f36aad0e9b)
(batch 8 6 14 0x5b54127214ee1a0c548590b418970bd89a0d4e2268325d664dc29c8735c9d57450fb5387da9c9727d66948538a7448874ab84b9a0cf4137370fb5993d55c9e9a166559ea56d724dcdd330892847da55664846d55c9e8224eb929af59791f23e8727a90cdc53543271578fa6e27a890d69f29a9593aced66f155272aadf65e09d4bd544692e7dd152d25a276aa15e951f697a2df676514b93d68224e7d24e97ae45389f26ca73589b29d0e134f229c3e893becbeb32bd2ae113b59827cf21f52ab3106a787bd69a81053ced5ec9)))
(branch 122
(batch 7 7 11 0x12a4b4f29f2662acb713b3516e21d7255d042ac9d9a9ee962b4b687db2ced4726e56d064229c5694e8726a31e9a31e824fa545b6aea589f9da8e08736aae83218789acbc6396f4189b841f412d2f7d9d88b26c43916aba38ab12a9d0b74d9f6ca24e3caae822b47508256a144d9f43e92e9514e2bd2a3ea069ab1)
(branch 138
(batch 7 6 10 0xb90ab5c89511f55ae66a8d1363eac485a364b45b9f42e68e8d4d93d4b45ca3556e1145254a2c852922644d0e8f9af35468972ac3ea2c4593655d1d62ad28e2455a29cfa38c2be3e5054793aacbe96ea6a6b1b9e86ba7ca725e5e4d483282a725e2627c831061bc83938a72ece70926b1311b598a763b84718fb1f767399351f76740abd2abd)
(batch 8 6 12 0x15e21c951f44aa3536c913627d2a2542056f0b0954da34fb1113a10eab5683ca7d6644c7d16e4f9e429e652acda3e89e9b53a87097a2649ae87190a3536e109f2235570859a5c9f51c4e8d7468891f56b119e8709336ba5e5e106b30b39da5e97898bb111599f442d1b24ea3d1622af4a89ba3643d4ee111b6b83c922274ab41c0dc20f69d236133d04ba9cb384cbc598d7578ad0aeb34b92f13a7b53c4c46d762ec9f1064b8972bacd2213b46caeb327c5981e4aa2ce6720ced4e7b7085723ebb46d0b57a566abd))))
(branch 138
(branch 94
(branch 151
(batch 6 7 8 0xa721649cd78da7cafa8c31cd74994646c8db5d3e5b1662372735d3e212c7519bc1acb98488489389b1c49b5c3dae61697)
(batch 8 7 13 0x35c0ce951f65597cb19566b2c68fa0c9c14747c9cd77d86bd052f33051cd455cc61628f631474d68aaf8f8bb023cb9a09ad2f0b0975cbec50425683457dabe66204b10b90d6ab4f8bb2ad1e49841c245588124df6af518ed1bc2adc228afb57a4d2b4193d9c8da4e49c2de9e93c6dc24c470ccd1b9a83eec73317bb3aaeb188495eab356d7270939385ee4e932de9f1ba09271730f1aafb0e2378953986d478d53c8e196a1257aae8f3d0830d6584b0a04f6a79a9092aeaf0b328ca72ec63a4e1224cfb5ad5f270539ec7da4e9eafc6e8313))
(branch 92
(branch 106
(batch 7 5 12 0x53c70d3489845c4ddb410874d855a2d634727aa28559175756e8249e9a10e46abca2a628ba3c842fa8b53e5e12f53a2ca3242af116578af51db68e08b5388d578fd51d1e8a1ac8b2bc45bb68216b57d9c56e3f21242146fbb3c9c4d9165388b09a795192f2fa6a0425ca72ad0a21e811463c90ea14c4a7c4dda0874d90b4bcbd133684b9e45791653cf253cda875691f0ab359f74f14f53c4d1b35)
(branch 118
(batch 7 6 10 0x4bccc8f9419389799898c2d1f283270674fccd2b67097a6855cc487ce68e4e443cce952b682b114f49e83130bb26ca74685ddec4f9bc29c9b4693f5f25cce16227d03551c25889740d3413efdaa8bb25e722c4e1a6a54fb2f)
(batch 8 6 11 0x954844cd2f49e026f242bea048988b90adc568a7add1a46c99a5efd40ca41565ba16824be9a27b4123693d344f4f22ad0f47236243394be9a815a92f1564dc845d893aed3e4d9bc97a8e4868a51c339172f9c9211365d9172fa6a051ae11fa4a95a284fa2ac9b15e7b05b97a2d1a0dafd24236a341b4ea4bd16ad258fd1f445ab41ad168d5b8a3a9efd5040974abf4ad9165da34ce15e45a34fb4d40ac44f90e11f46d5635d2f46d3ee13695a19cd714f5391b6baad1b35)))
(branch 99
(batch 7 7 11 0x55a5ef50899b68297b8489896d1ca3ca493a3697d3449c33c4d7649d57417aa34a792f44c93aadc2d510b50556121a3bb48dd046bcd51a53daaad1420f70f9992fa790b4bc9481674fbd96c9797c4d161f7470a12b682a3c9c568ad5351a4bcbe1257c22d4225ea1499f62f74155d3e36b1)
(batch 8 6 13 0x44dea408a0c4dc226a2de83134bc538de40a8c126f53988f2055e954694724eab05ee834f89a5f2929e97c6dda26a2de831311b76bd497a26a289b29a97c9e36e15a8b72422dd264252755bb48495e2be4e22d4e4856e8d5685584ad051e28a5169a7d408b32848f2c643eae0ab2fa54a11f6b3a795d272713650895559332bc879839395d1e15e954a48587edce4e8f33d1c4991f4cc98c3d3643d1b2128150add62bb))))
(branch 89
(branch 94
(branch 137
(batch 7 5 10 0xb70f6a7222499ae13a8d9ad4eb504795ca7a4e8224c8da96631114e946579552de5be9725297353c9ed4efb1394b69e3556f07b4789a9ed3a4d5aaa7a5a0c16eb659d2d2cf452f62e4d7571452ddbe764454151415edf352debbcb69697)
(branch 151
(batch 5 6 7 0x35ca5a76b90d69dc242769796a364ee121766f1726ad1c48a4e4efb)
(branch 158
(batch 7 6 12 0x13a51e8a6ac9c379265ac93a6c6c11e378d64dcd53caaec61e4354d69712e9d9d8c0cde370312f0f023669b2a16621229513746cb9208931ad2285a0856cd49da549b86d1e637257089513b8ea14a6a764de8f2558c24a28ab157638f858c799dc0d2d9b96313a2ac2da7c7b3cae61e2d455ae44893ed709f1ee9e16c7bbbabe3711)
(batch 8 7 11 0x58df624c49d8d56a2c9c0929e51e42484d152f6355cdc9a93549612514a3a3b3912e2ae3b6307b9cabe3e0478d637b1aae6e3f44bc0cfb9d8a68ab8ed8c3f6822c49f2547db569a2ae3b6b09f24df637cee4f671c24b89ac249d24a4269a14d70dbe6a790799a9ae6e27c48a22572dc0794f9aeded72127da222be6aa78d898d54d50f3352824de9a9282e53e799ac261e11241922fd30a968274ae8f6ad1e4f4b))))
(branch 106
(branch 92
(batch 8 7 12 0x4fc6c0f69ed1d1e4f88ea7a58e9a7929b1b37c9c4f91e24e8f27cf223c7b579032067ecdd165716b4d8fd40c45c3ec626c40a7e3627c23f559d89f8e96359e9a8114d7d8f66f9384b3ec9b1628b162909f64f4f27ba399c4750f40819d026b11b429ec43d133d87d3f5028b50840946631ec8999c5884b40a2df60d61ae368522d56a71772586f11d9ea6aab15e1b49ca6b6337d6e3e5ad4b20687d8e6e56d6322d212ae20696fd978259e41b516ed07d1e4ba9f14e43ede25e4bad85f0271e8da4115c4b8fa067697)
(batch 7 8 13 0x12f2b649cec4c56256e421ec509624ba58ad8a1a592e5e25297d3e361674bc0c3d95b0f75f90829cc63d9275f29b4758c3e761bd0f06f1ee8f4b09da387949aae4e2969d86b1beb68127620e9e4ec6fada4e26f513b81824c81a69f456d032d5092f10637c4c818831be26a30de55c9d3ae1))
(branch 99
(batch 8 6 11 0x93a544e67620e9f1312a22c4ecee5eed0769eb0fa58ad1db219d876c86362751113b25b4b7aca47e95b4112f1d89adc26af54e95a3b4ad908f5236e11c3274aaac3ea3a097514ba85097408f69513b498b70b62ba4d427d7e91b11d9b8aaae6763f65e97768a7a771d141428534fa6b408a0a04a395d162742e9f526a128212c5fa39298d9471473c90a9393aac9488b52e5e13a5154d2ea041ac5e22c8e1e496859da5deab1)
(batch 7 6 11 0x1e4ab08142bf45a91f4ed2f7e9352972f848b12ac4fad636ed0ad2d64e1daa124eb5338ed2547e833cbd1b76a844bd1b1c2889033b538a0a9a9320496c445cc764eb54f87a87a9e51f271da7e99d62bb))))
(branch 152
(branch 94
(branch 74
(batch 7 6 13 0x9f09dbece6a70d610d0629c6ad9ce6ab08351851e9727558ab1563ca9c99a96c728e53884d1c5a68f5b4cece730d5a5c9c4d54f138791b162c7133398849cc20a75924d4e13ca9e767b2660d587d6d0b21733b38fd135adc265e4b6263544b48ec79da5c2969d3d9764b43ee82a3ccc244de274c73da0d4626ad54b5565f)
(batch 8 6 15 0x2dca3113a2a444ec513d9124bc8d88928cf50a01ecf2c73554532a14349350aba9735348f33b3d865354e29d28a275aa897091b1da71a3685514d53ea9c97a264b484a368991b9ea15124b48991b9ea14ca14120aa43d91b558e14e9e4236ab4787dccd3949ac446d0a2ac834e8931ec853c893a36ab589c6aa2ac848ab8da1414441428ba2971b38a766ad713e1352ea754e2dc21442cd4f6a726a9f3c9464cd1326b4b26a0792c476a2251aa994a5cd53b3b10b4cd353ca8d2e2a4851465153d35a4493889244a30913d36c6c4b90a4f442f0b4b9a9e556b9))
(branch 106
(batch 7 6 13 0x6f4e9faa31fa4ea1d420384db4dad8a6a752da3c3c2768f0b127a3bf52a12a7b1fa932822ad266494150a1d5225ce11927d10e126e185a547a9264388b3e8937ea8562c707b22dfa214fd5084da76b14b8fb1bc8b518a91b44f40be950da877ed1e1e0db4785a2c538ed36c6d56b9)
(batch 8 7 12 0x254559424aaec12a9f88ae488a3a1124e973114750ab707d2842eae50a2e4ab1562ae8ec74aac49787d0f2ab165475569d7087b13aab0fab711e2752e935891d1c2a108e88f1ee9b0f3e863a54ab7eac576f512709585d2d5612746d4e851f455a556222644d2f9492f57c5b9274fd2e3629f1b49d56a15d91b11b12b39aaac444d4b4e89b8dadcab26a588559767516e559b54222658d55354e8b72c4b5a96479362cb2150aad0a14f1b296bb2360e74d93aad2b096488b08a58a5c7d1165588725d626d156a5a66284da752961d4559b6133507b25d6219d3e55a5572ed)))
(branch 75
(branch 173
(batch 8 8 14 0x10958992fd25e9a92d113358f69d7083da7562f51354ea5a50424dfb2f7a887cf49dbf572d51fa9692f4b41726b97cd612bd2269d89b3d49dc3ec63d5130f59b93d9dd8cf244d3b2274b0e126e6e26c7b9dc3c76a6a1f5353548f709350d65ccbdea4d627394e8b71134bca163bd4568f55b88f5a97ae19689baac9a858d366e3b4f51433597b1c2e65e07397a27419aaf6126d1fa3b42596efd9d89aaf45c86b5eb542f4f6355367da743556a5e8a356cb5c21ec7e9e43585cc3cf6c77accc4d57a0d590a27570b7679d935998ab12c409ec0bd4ace5563dd9c5593b2ef0b6ac863eaf)
(branch 166
(branch 157
(batch 7 7 10 0x16a6a85694f0935cda1ed5ec916a909fa08f9b502b1216af6aae442eae1acfbb78931ae5e59c498d72f1aa7eac4356ae426cf0b07da2e963f44ac26cf6f368718f535ac63ac70d610a6a9e46aac45bd67a59ad720e629dc25c95d2a21e4de133d1fa84cbd26bd)
(batch 7 6 12 0x1294d49c9639ab5450845dbd72f50bd2e66b0902b4b91c2956a97c7a8d55c9ac9c9469bb586b89570af49aa7251642b985c7c4d9391370f13709b58458f5385095595c5e9ea849ac5a9625eb5e973705c89563b86163f47685ca2daa2d65ae11164b42b94e8b63bd696116c72e42f58e709730bb194b09d6b90b39af44ab1c7d901a593585ae6132f))
(branch 165
(batch 7 6 9 0x99a5e3866a5abb488a52227294d5ea2166b21e55572e126af513385b5ddac72222e676978e11c2b90959da1f6f9aaf49a89aa749790f1ae6a9daf5c225f554f443ec7354ec2046d5890e1f66d1ae768b5c95ed5)
(batch 8 7 14 0x8ed9c2e47db55c216e9b8ecf426afb26a2c63b0bb3d14a2ad7370ed4d6164742f67226d630fb5ed9e66e10858d53b5177358e7242d632167dd9e66b9aacbc9b8499297eac42b5631d10e5c95ed508f3d9334a9632c30935af6ce0f689b1d2f206949098580e2e14e8ad3c9631d3b44390b0b18ea04ed5cb5407949bec49972354f26b70af66767aa87e8fd3b5161ec8b136458f6a11adaab925e12c8b14e474ed239ed621ab2f05cd55da7e9eab13589323a7ea5a8b89b1c216656b8aaae4953d8910b16393ad7212b935af6af3b))))
(branch 166
(branch 61
(branch 94
(batch 7 7 12 0xd72bc928d59e884a9e5ee10a3888a728dc224e9dd15627d1275192708f8fa4eaf14e2a51f1b558a72ac21502b14693b2770f46c2bc9f29e7638511a5c9c13e5cd675bd4f4b9da133526a9d88151e4ed53cae4519565c561107672c228ca7b39cc55ac61246c8da5e7325e5f14f3b15609d1e696a72acae41c9dc295)
(branch 92
(batch 7 6 10 0x11f23e938ab2848158a14558458675da34ab58a54255c2588b150858d1c2c68f275591f49c9a9358794793d2d2f11b40ac51af513a4a8f5109979d41dc679789f93a55421b5352a49555bb414321a393b2aca32b621d56af8f8a5a8e8713b4590ea7878af938285574f49c3691a215427da9e36d5)
(batch 7 7 11 0x1ae891c29507d405eaa910a23d1a14b938fd97847aa676f53e9274ec4edfaf52367a85f1546d93aad2ab11ea3d56213b1572758bd52a24e978734ac243e87d8491b1298790993a368570bb446a4e51857a4eaba591f51c2bcec234b24ac9d62f550aec28495708b115e5d92742a8449d3b639564ec58c9c735da5612102b125e15e9b589d46b8bb2ae12857e89391b80abdaac9)))
(branch 94
(batch 6 7 10 0x2e54530a29cab42c24538a72acb910612727b3abd2a8117235cb921e9ba731d9e8b3d14b94ac446a8d59e8a7978a713a274e607e378ae7317cf2ab1f61f7274192755abd2ae1)
(branch 160
(batch 7 7 11 0xdaab46bd443aa44756e2addaad1525151a4a88d7a893aac90a4c8ea42b756aec55a8a255da1572743d1f7aae44690227b1d8887576ad42548b2bd5a10a2ad2ae176885515fac904dd273caace12361b64e5495a876391f46c56cadc7d570f14e93bed72d5)
(branch 83
(batch 7 6 11 0x474a29ea8e8a36ac7c6a9717aa431b23a908e1474d58f9091af4f8dcf412a7aa349f5d86d1e48f13a3c8da8713db19cc31e9683558c93f470b55f7270c94591d27c255ea8d5d88ecf521878b92d44aa4246b242747343b55f73b236325163249d96793b55f72f)
(batch 7 7 13 0x14515e2ad729515e4d98e5c96518e9555bb42e53648556136b7081254be35cd6ab88ad45c9420be1e4dec72e5c2f504dd274ab85562acb951b5446d2d425da2e5aa2d45c96af50b951b56e211d5591aa93245591ab92542ad72ed1724b68a49d374f63ab58886aa747a86d28daab925e3d4d5b8ab426e93aad722ad8e957085db84b515663bb6424f)))))
(batch 7 8 13 0x59d210b96a913b2bf4558fd508fd5c97159575485daf511e10ae18d890c6d5e46e268486abb436a42ad21e0959ca428d5792f84db5ea05b63cbc6a909b2d9dfb412762268da090b2f49d44c44e831b1f659e83336a93b4dc32683337ed147e9c28485ed061e15ec90a770b55f73d113649135e8f52f5c2324b5226bd888c918eb0bb6420bd89c444d95f471769e95789ceee32d)))))))
(branch 135
(branch 152
(branch 122
(branch 88
(batch 7 6 12 0x950529ed8e4844ed4a42b1c96a7049b1e764588511f3ab5496b30965ba6c1954e02fa5c96755991d171474e2474caa723d0a1fc3f9945f26d3a21c7b1669308b2faed2aab071aecad87b24e66166938eb1eba56463c76427911b5d94d10e19d2645bf4559269d6383b1dc3e8f23f8673dacd9aa1)
(batch 8 7 12 0x9d31446d2abb3346288dcf58246d270f33d5da7c305564f58a3052a66d045b890a6ca713aab6091b5d8275567914150a1c498a93d893534b2a75569563b846385598e79a6921b291b29a29ca1acaac8d9c6bb12a089254f359a3895486cac73d8c11c6bb4fa949a88da658a2364ed4363a96431d236458a11427b242836088b043a851b499474ecf6a907b4aa9d8e25ca397d2714b3b24e51e7624c6f458a13da548d89746d26284f6cd598a52b64b49da3a1c528be25b4793a549e84e8daa725aa143b0556d5))
(branch 126
(branch 88
(batch 7 6 11 0x851c655489d2cee7b1c68b26c31cf6459369512a25442b8d724daac669361c6b329a9b14ec73e8565474dc54458f6a55c9e422c7ba68b904aa4e82c70cd498f645b5424a6db4ae224c7b2ec8b2debb29a7885116d51163da95c6274a69b47506dae86da6a9536a1)
(batch 8 7 13 0x94aeca597a9708b52894a2cb926d6e79112295725654d4aaaca582ae8ea5b1c4aaed320eebb095a38950ca3ca2696c7222508f2b95294f52c528795c863d6d2b4d0479e58e25557475e9ec2e4cd1c69ba7aa5a68e32ec4aaf47193d52ae66a4553d88a7c31d4214f4cb1d2a2ccb7668a127c2f9662ce7a448b32edc69962863a5412aab488c766a2466b8d7b412869d85c91f59cec528b95ba6d9b1d02554aa14597a1ec2850e8b5c83d91333526a908322e26a7638459bc7b0ce45a949dab2a0867045d7ccaa79ec4c29f5b4ec47df76333b3566294b914b1c7475ca1d56d5))
(branch 138
(batch 8 6 12 0x16b1725585cc2cbd356b34323a16653c4daa1c2ab16655ae45395b63973135e85e95b6aacc5cadd9b412b2055dd4f2bda092d10655af44c97a52b358e16359b35ab4725a16e58d1c5b93958ae59a9b18e182a12e5aa14ebd2222ad7ab90ab5e8ab0ca7b52b1d2a304b9142c7049a9c49accca22d42d52f5620f64fae4d509b5cadc24cf6c766d3ca78a59988ea9576506b647452858a1488ab6a19e572bd558a3a2c51d82fb28e28f637d947adacc116b121d72ab6acf45993e07b1168753956c1036aad0eb96a83eb04b944c9a8c5286bb8ecf54a0aba0c9c5ca9c53c4d7a294adacd9ae3)
(batch 8 8 13 0x1132c4458b155ae40f65da9e26bd2aec504e8ca894db34b294b94941968a527d0b2264fa169d9a84ad0459cd44f96594a945d8a7c6d4153b267a2c4a08a541936b70449427b5284b893329b52558acd9a44c24c7b9da6e95095a790b2176752e9a22565a3c94afac644e86a58cd26e95a7cd4ad94b55812679a0acab7126a6dde373d5ec24ab826c8b5c9e56229f2511d3e8ba89fb1a9ce35288e85b4facc56d4b2af3b539ec46c5290b638eaad733d019566719e4fa1ec53cf2ab5cac4a794f51d630fb4b9289f9691b9ea557a08356cda4ed4b46d4f3d176296c741a558b11))))
(branch 122
(branch 160
(branch 96
(batch 7 6 13 0x2967b2ec58a7aab1da2af7b9e8c72ec3b6ce9ea6e6612a71aec9eaae4f1510e15b8f9bc5d558971e5620abdad5b55c7c93808a2ee157543aad4343116559373776826cf2ab1364292ab115671a644c8a72b6b342856cbeb34ab567b210ad254a16384c87b4ad6daa21c2af21ad921a19e5572d)
(branch 89
(batch 7 5 10 0x12a49cf2992c5760f24bac59ae31da49d215885b9628b13e559e63ab92762b6285273b2268b5b8569e493a555614fb7c74a192727156458a5dbd473cc9562c70794c94709596d6d8e12d49e765b0794a8ad99d427b6686725c2b67b3392e79037a5ca78ea2d72d5)
(batch 7 6 11 0xbb23a92ac49ea3ab9043ab45ba864a0dab93167a2ec55977431771f4a8ad136b76686388d5dc845b8b75d85da8448542ab63cb6b68909b5b9210f64587955c75722c42ad5b210b72ae872d63a5c07349cf2995d92756c9396f435589b2ac5391350c6f93aec5b94390a2d720a15d9572d0496f713a78b715a50a1c4991a2355695142b11725095b21a1a2d8f15)))
(branch 144
(batch 8 6 11 0x2af3d08b1724dc6eab3715622c55d16bb8ad0ca18529ec93b569616b9bd555713f43056d54a1b28a14f5ab4b60cd4455361ecb159858ae458b8d761eca1acc2baaca2e87152ea96d6d8e5653518e9bbb52d079558ab38d322e4624b2ab528e314e4daad633d60845aac255552855645b1c4f54e29c9aa5aa155b042f94b93acdab4718e3563e31cd5a1855e5b352af6d26e51e864dcd58fd65652ae595574d8b915f3cb55673d6095d56452cdc5891a3db1c29d8e142c131cf644c97147aeab27959b56b73b)
(branch 156
(batch 7 6 12 0x1354744d50e46d9a8d1aa9a8bb3548dadc8d98e5ca363a47d1511b1d23ead94356d9a55d5b89cb5037103d91b4d09f4a91b66ace6a2e446c97499135394d55b1c47e9a52e6a31c9da973589883096972366f1fc12d0212d268d99c51cce7b66acdaaa108ab1cb9ac82ae2ac74a92d29f1589b8476a7a4cc95a69591aa951ab139693b2dea7c4e6ac1)
(batch 7 6 10 0xbb07d58b1c31e2a0f24a8b150b1c2c463a36a13caee9b252b618ea1a78aba38adcee272d060cec529634d93859ac4368790f6a158d364a5c53b2b6284c19dd64669834d9691b18e4952a1b48d8999b6526ea1a7c4b8b93154a132953356771296286262ecab4f51bb291b13796a36952373d4fb066b09))))
(branch 158
(branch 136
(batch 8 8 12 0x46c5ea6e8da2421d1ac509b2ae42928c123638e8ebb4a92d14b9b957250e6528ab9692d2ae6e4de36955e8e34dc9bc6c52e528d92946d4e8762c2453e364dc9bcec0c633d8d671b5e98b1d1625298a15687a5a422ef632c6bbd2c5dcda62d6e362ef4b3142d4254872370b5536843ddd8b1ba78bd2d429e37550bb16f36a6e9b1f1624f8bd3c96ab30a72ed1ac59d9632de2cec616f77a7c6caaabeb18b8a34b516a5c54a79a6cee3ab9)
(branch 132
(batch 8 6 13 0x4b9b59a4a4649726d172bd428b9528a508e9c4f2334cab3928b28c9aca9b27193254aac44a50a9a8cd0d25897a854d5660b16697a8508559cd57224e8d927b39271f62441bd6e4159c6f0abd448ab2ec668935eacd2d26e2c6b7aef3759c6d2a16e1e4b95e932b362d0417655b252a474972cd5a2be46d438eaecb95291b2e49b136a512e12a69498ed4f842a5d6252acd9b2112a2829596a3646cab05291b2194a3629437a6c8755ab45289f2366ab97685ba3452ca45293e46cd58ac1)
(batch 8 7 12 0x28653e371d19a335662b46aae4488cd448d55cace3b410d55c94a334b9195661641ec25cf2ab2cdaab9a081568d294dab960ca489a3a2b71b668cd24ea1aed4a595272366ac4d821aaabc748d9ab132768db35672105db14b30d55c89d8f2a562d6e5219a0daad528addd573295882cdab130890f2b112ad559b3682fd1822e466b568e53cb18e82eeaf2708ba1c764258c5e95b1d1762b2bb938bda86bb3163a2f59ae30c116393aad222259ad50b127e8624f6755c5897a2ac89156796ad642adab4723e0db1f4d916b7bd933adae68315)))
(branch 146
(branch 138
(batch 7 6 12 0x14d13759176216c72ec2f6c6ab449374717655d0c0ed50d05295889b136b52f4891764d9f42ad8e9517663a86b34f0c799824d8f0ba18c72c62f4a52b58efb26e8ecd0c7063a54639aaa1bdd3e8313090d0e9a484286ab6ad668e5ec2acbbb48bbb3d0c55d8e8327)
(branch 89
(batch 7 6 10 0x141055a769711236a1a8231c9b55c744866a9488dbb49ba0c4c90849adc5e9ec5ea7d1d3c85ed345e89b49d3f352969b8bda3c452a15b595348d87155c74ac8a1a6d0c5ed1d630914b9494329f7b1f76318f4ba089d46ca3a6dda11ba6a8ea50a39ed4aa108f0ca931f64d9fe6ea3ac612cd)
(batch 8 6 12 0xa5d562222cab948fb26c8eaac558b741d2eb33715516e6390950d964257652136b708b1ed2a62b1e2226c36ab411e5363a542b45ba6dc24112d708b741a245d96e20e12a1acd1c44e961daa1a788eac455d3c558ad9ad2caca6b43848a785ea56b33708b2ae6f4b88da42427b284505129b6694b4762225a26c953c86d50d642ae872114785c4426e6646d4b297414cd2a324bb509eca58a9236b759d4ba08a10da794b6b252d4310ba1b1d1b90a25c214f4aaf46692a52e2218e55ab6421ed42a508ed6521528e112a90a95762dd9a13739a54969815e4f2e15ea26134d)))
(branch 170
(branch 92
(batch 8 7 13 0x2ed1aa533413e8d4a8955ec44b7a4e2cc2853f4d226c19a82cc9b27d2a58c6c25d3b3d9371f8884592eab13687136cd043b069e9d8c28dac1166d5a0c4e52ed0d5127a6ac6722c41ec9f59c9e22fd276242790f6234814db344cd3b3d9361c64dac73750d56b14b84d9374593b3dac49ba87215294113e4b93627c970b73a8b740a6e82cd26ea1c847e89b23f3b4b838a5c8555ac5671d0ad5888ec868630b4f07b1bd76a188f27c11e379e55aabb5871aaec727a09130c14dd6ca0ab34311b4f9c8a79eca0962bb1626688712e3cac466a0495aca6e6715)
(branch 86
(batch 7 6 10 0x66ace3a18ecd19b278ad04668870a53857660c4dda2c466c4e2b2908ed04e6264e1252b166866d0493a52126651566d8eac56619b2d4a4216cd9689f3366aa123ab15292d11a4a855a349f43cd58309075264b1162b316226ca19ce16a52d61ce871d84819b6b93d048eab2b5d0e2b21)
(batch 7 7 11 0x44421c60a966b0908b4689f455c216652cd52d84a544265a384a59aa3a11a52b043054e52b86522cc31dc315a0c4c2956e13e27d034159b343050e0a55d84dcd43e94a6d60d3e260f6d56686aa6b133342cd9b417e93525aa50b3a08ab2ee6afd236296520ab9aa1d82ed09309b4093571a7c4b941339214a4fe505293dac566cd8489c9395069ec729a2b31311acda0b8c19b411176ba7ca62aa1)))
(batch 8 7 14 0x1113f488cd442d4a6aca4949439a89b136c199c547e8559fb1f88859c466a2b33509b7084db86b3398aa544d612356524a62acd0a516a52d0e3a11b4d4d40ad43a7c8d9a88b8ed0e2b2129a16727a08bd08d60cd612166a7cd52d8885bd048da82b3283138e819c734fae4cd0a12366a8e85dc9c10f35204936396ecda0d0c08d45d3e3a49ce307f24d6624d760f24091aa74b5174fa0c4e2a2823862a4dd4122b3923ea7cd52d8892d84a549492d2ce124d4e14a62acd166166d54541174f8ac76724ec8e8b3126bb08729cb73291a355428b8ad3e520c72ee9eadcb51d25afda0c4edac5))))))
(branch 125
(branch 138
(branch 147
(branch 163
(batch 8 7 12 0x23c7b5c84b1468723c9356d84569733d8b0b546adac92a8298aab7b2c23fd8d665056113110f4f5558e234812f6c30951b34bdae6948c515651ae4a16a8cd07320d2abd29492d145c8a32cd9a4b45e8a166e16622aca31e52d92b5512294334dad51325e8479d563551415e9622f4968f26d6ac955a18a5894afd18e58d5621c9358ab4569635989f863b1a0546cd023ceb41106479e55a2cd12bdb0d64234b10b159b345687944af51e2f68a2ac62a8c66acdab3d)
(branch 160
(branch 181
(batch 8 7 12 0x254b920c31cd57e84195c59a4d9aa119a23448b558a24d2b3d0b11aaab24ec22e4fd162cdb293d2e8c52e45995efd2366acf459887518af2cd26cda79946299a09ed8612a2b14b93351a18262a4455946b9166cd6a8ab09f12257a4ecec522666cc4488f2578c16a859b3636244af55cf57a8909f14e630da335665d95d1e0966d14ea3438cd0cd2baccfe0eca3122bb2ccde304558aebd10ec7335061231b051d857a5dc244389e2dabc9f95e2be366ab3526ad)
(branch 172
(batch 7 6 12 0xb9102c5306b9893bdd3c4c853b548da658a2c71b4acf42058a668b9166cd1566d6a82ec57a4ee6bfaef4329f7b2fe1577bb0cfc578792bcc5b08608baab9e8ab156af92d9d7a890cd4d6360c13ad552524b1b1065184b11e6f3cd857a0da2ccf3356a8bdd3c5195617a6f5d8911a475236b09b5273f0af49976bbd0f0aad)
(batch 7 6 12 0x5842e6ab731462e57699d9c28d9a4ad8c21cb9336aa59d63448d52f4508bd5cc4c5cac4328b3132af28d12cdb08b1e0c628534aaee9e812aa0b36697a56c4ec25845e98a56865254ad66d56e62ecae95f7f2cab4ac377a1892ac255561bdcfc2257a11a7329ab0a058a56abece2b435cab9e9314a95abd122508d515e87b3b146a8556e6af8db369e9313d586ce4f6c65cc19b83b0d8e9f35)))
(batch 8 7 12 0x4fc5de420a546ae4c52ca6a8935889329642adb0d0c21c9356931166a1528c117256d851a15aab2cc96a8daa28452ae428d0e49ab5634f167565310a36a96bb2d867e1738d8b56ad667a4f4b593db88146b93c942d5acc044f6d73127eb1963c398396d869f35121928296432510613ea5909635556820d82252acae56355a78d5112810b9315020f639a94d550d642e4a140b34b1142334a52345893e2ac9f468bb52d0d7213ea52c49fa4c588af498bb1cd4b4356c86c2254b12d652c867b4d)))
(branch 163
(batch 8 7 12 0x2235515614a8b6385d8a321d8ea52c4aeaceb0af6120d5bda8c2c4a545b1d9b251aa136d59689323ca35e85ca8cbd88951b1d9b311415652a518b11765c8b9ac8b958a945caf4ad87f1368717aa3b1b566208f26ccf631aaa366c7cac97a26c43a8e9e146d512a5c44b58e95aca9453860b5536b116253946bd988a724c9b08d318bea3172569264dac5ae2c4aca62162d7b0941b1a5aa315a3d8e656444cc4aca621ee9f2d51b1d9b33)
(branch 159
(branch 99
(batch 7 6 10 0xb12ac336c2486aa2f4a5284aca26630b116558a399b5c2c6b62c4a522441ab6661722955a8b0a55c8a556d54508cd295133185a1c20cab116b1116cd2b8559ad3343d3c5282254b314b45191696ab6b25857356c5ceaa24b7bb0ab68112a628a35e95b59a086aa8531022c8732a948d5c94f56d866b13)
(batch 7 8 13 0x5145096a4d55ad51aac50d58fa66b925240829ae440d1424ca71b66abc2168fd64daab156166cd266b919a4cc9aab2a08a2d05ab1f5ca6c505355cc4c2ad7287b38b9242485290cd2868d29642b9b085cc86aa2e4cd112bd98c2cb5ac62e57b0cd2f6636ba082bd7b45146b988c7eee972b62b4bdb08bd49828ec2b99a8b12f4334ad58ae456eb22c69f299982b9ec2b2cd4cd629b0adac86b5eaae36d7))
(branch 167
(batch 7 7 11 0x8705eaadaf3114163851b14264a56296d5087f22c599062c5165703b45a1d5ac794c4c358c54985e94a7b07f58a6c3597aab26217b3122262ce6b218a5ed045e88b1ad8b119ea7dae2c4b31ec2c49617ba0a64b12ba2c359394c562ab14a284950a6ad55a1d8f1b172404b94a55e040a7d734d13f350a34389b24d63296b843a8d8f33)
(batch 7 8 11 0x5149cd353515a2bca718a66a1eef4109f04745a1d722ac9714a873142d8b9398a2ab27343ab6522ac55a1c6393ed79285ccd456ca55f16194dbe27430c704fc854a2b49326d6250c5199aacd853d9a93119a5697b59a0b5ebe4d4aaca46aac213e19a73408d537ae6836308757856d04c70ad58ca5af591019a8d52f682505824052915a2b45697240d857b4157d16cf33)))))
(branch 136
(branch 98
(batch 7 9 11 0xf687579469c85389da1d5e51d3f519ee8b1f187a794d56e3e52e122cf1f44e7e14f138dcd4a3a762ce6e324bd9fc944394655443d867ea7852acc529ae9f296498655291a22439a953ea39b8872aac708763d3e272d2ee5dc5de8a0f6af10ea39fc7d3a4eca794bbbc4d3f9484993eb32126b97a4991a2354a1661cd4b2d4fa8e6e4fca708b4f87b9fb5c59cde373d)
(batch 8 6 11 0xda196ee6ba76692346ba269da54708a52accb012769ba5a0fa5dd2a2ad365dcca692c67f2527e0f71309f1ae7bada549ba7f3d8d947226892ee2d4a39374fa95133d26e31e1642d3ba388db5d471ae4ed3f379ea565a2eea714f3b12a53513471660799ed8cb7d2d3f372969bcb4b1a8e4ec63c4caf4a9471573d6bcfe4abd0bd968a3254ab294b12f66229445ac5720791969656e7f318985397b3b11a5e93d64d144fcb15ecc44693155498a267e28e6517b7709521d5e8da2ae63efd))
(branch 132
(branch 146
(branch 82
(batch 8 6 12 0x79254871621a4b156a9c42d5a10639916691ed4eaf0318e6954bd4e286a713ea6c9d5ebb15a5390b142b136b1c59897d8442d5e1fd47598b163d94ca0fe11e40d868eb32bc9f8899d889a3b1cf6cd0a311279b08952ca899884f9e40dca699cf28925e51ab44990b238af33a549792a3ca9dc2bd2522560250cc7508c70e631ca6870831e55aa7101a5a869b87928673979deee24449cbc8d961224c7a39ee7ec5)
(batch 8 6 12 0x126cd126c515a24c4096532a6d9ab11564bc32ac52698af4588ab2bd924fc4fd92a114d3e8ca46d3646d42b166893629810a71e5c295276a5a8f310afb991bb28ab2bede2aca3a3cfd7a7b1561274d6698a25ea3d8455a63655649892d14e7970d357a891293350209e9e49549b148da8e9bb35c226ca393b51d8ead05095eb20f3374989b2b42ba8465a3b35624ec514cb2f2c229a4eeb2e144856636e125a4bcf256523619ec9cb1959b7827edf3b49cdc3865a2965deba5dec7371224bdc3613cd1d7ab3))
(branch 98
(batch 8 8 12 0x4f54f4526a709352f4a51169aa834f63cb45982ceaa99639595053714bb296597899a0d865a53c09d80a66aa2033fa7b1c59cde6a17b6512f0d63d926495eb849a8b3a0cde7b2714f1925ed6c5297a29d935912649d6606559cdf0b419e95556c9b9372821fc9370c9d66ad8b4ab2e19fcf66b1b1462bcda265662658215a2b54ae114ac1aa850a94468b34c86d2cd261dc6525e3da8450a1ca352cb6c228c22d1a2445dcae46b852624449a96adb84f6af24e3c932b315e4cb04584bb91a97965c260a967b29)
(branch 102
(batch 7 7 11 0x283310ad2ceaa51e632704990361579274dd662244ca557a28eb315ac710b49ec2af52cb45288d069498fea59392f0e152c9d3a2945894a0aea56836b49acc2ce83219b80959fa4e4eaf14a5bca0dad772ee4bd41bdc9d26b38dcf43856608d9fabc38526b38d8a31412094ab39894242d41568b328d7335)
(batch 7 7 11 0x2454f4acc41e54a2829dc4e632d0d729e5e9d8891419acdd61939418dcf42958e5e8b99785897b41173359893d53418e64d06029ed949899213d4a972b1a6859ab451d8e95a0d54579264f5564053d101a7ae4f62e44c8bd285274f15a9e9729f5985da64bd98cd4244b9948a7cd6022972912fa7cd42ee974d988ab059b0a9cbb9ea964efd))))
(branch 128
(branch 141
(batch 7 6 10 0x29c35526cd1660d549acd9b3d4b46493f4b58a27ead4f5aa0ad64b1ca29260549ed93259fabc1bd2a4d93f5143cc9d26b366d04255c20f2a54b5851c24b54aa7a558a0c953b042869e870a7648c729d4a953845593e4d90e4bd4eb96a85694ac70a63d92524a7b295aeaf0939bacd9b4d)
(branch 143
(batch 8 6 13 0xe11419395914f4d4bd4a48443d153f1562bcab52ab59325053a969a5165e2bd2f64bf42cf333d85167e1dcf687578a2cbd7612d97a956603b9cd592b258d5b39cd68aa551b144b4acce4acd154d4096624b3f24b4d5044dd159225b6112f92d54a38b397d142c73792833accafa2d64146514e687579674d52b343142969ac14a8bdce5339793f13f1cd729555939059e7e5b9d86f0b19bcfe3c8b759938bdac66f282974da549389d1124d99e8a9ca82cd5984fc9d9aa94a2a9a2046f9a8f218c939bc970ad9a89b2c902879fae4a693a4e49cd344a9035912a2cd03419fb3546d5)
(batch 5 8 8 0x578af266c752b34334c5709aa356625353b4bc31e8f2d1454ed59b3839a8c17d46c7a3ccd4b25)))
(batch 7 8 9 0x25a92dbc8f8d731ee658464c96df3f1624fc53acdab2f1420a3b0cfd73351aa2bead96656ca153b565e57d5b9acc4a5a5a494335ab3db492dad8b12f4c714e63a4ed598815ec92f6c2315aa9317aa29aa28d3163d6e7f41)))))
(branch 100
(branch 128
(branch 102
(batch 7 6 12 0x23f372821bd4b1b052c940ef6596a5e160d65091e9324e17732cfd4d57d1e7b8d8832164fe368b56b1c2253a23e975689729aa088fd148144a344b5254482063f454bc2d36b714a3d84feaa56d14a3c96164fc16d023552d103414ba6e3e56d3f27a4d8d73dd340ca8f0caa13d85364a8144d0636af)
(branch 144
(batch 6 6 8 0x57ce66395f49d564bc45d2d4ea513d528579373b2dad796ad4558ad27a93aac36a7a9395f9da9d4a2367d2b45094eafcec55c9d5ed5)
(branch 151
(batch 6 6 9 0x29cbb13308b63d2d2d528a709b9ccc74aa96132528a5d8fd26aa0ccc99d14586c6a2cb5371f14e9ea5b1b)
(batch 8 7 12 0x17144462d065a18a47cfd319ac9c35cc50f6a596c6c568ab0c53dabd3a13a7b5385395b3552c948d87e9274ecd4f61ec41a9cab26c4c69b1b6a8fd055cfe3e8dab68229c84aac578af29cf62b45293b1155c9c5695e538a6c94a68b5a0cb5571ba5a1c26e3e536363843d8a55d95642697279a8ab13a2ad5a892be31e962ee7e2ecab4251ba68a72ad3a7b07346d4e6a94b4251b3d87f22c5594e7956a964a18e55a94d718e6bc6c4c4a5558a55dc9e5a951355682ad0f355292a276a0ad410e9598819c734aa9422d5731538a757b56373d))))
(branch 136
(batch 8 7 12 0x141adc6dae2ac55b5d4b2d0ab6b91f1ae53c6d7a950295132d899419e8ab08da967b529570b0f642d7642d572d4acc44d94d4a8558a2c84b19ba6c93a76a5a9d4a15e89063a54a757e7629d27a5895584af28a27696a7899ec5594f898c72ae970b5ec941ccf646c1ed1f2729c29cf68da1e961ecbb06d5b94f538a72de969bc6e7a2968f1164990b4185b0ce43a0cf624c7b296afcfe7a27b1b17b4544abc274894592638d06b7236a594b2ecab94546e9e2629e9f6968b52929276add14afc6c22c53a7a7b4b3da9e26c5)
(branch 132
(branch 146
(batch 7 6 12 0x26ca1142af06b9047329655b852abd2762ec832ae9e49d2da389dc4c29e9517a4ea9ecb1baf8a12ac5e8bd4ea9e973102775f3e92ac7588a15d89394b6baf55617a4ed2ca5c6c8da6c52d9aa1161a5a26c557cfc24c8b1ed8e2427d1e4950309f516b10f24a9ec45cbd4e2c485ab43d956a15787b42c4bd164f54b3da9c2e8f21cce34aaed8a29c9b12aab22649c93abc4e8f2a7a59eca3c2d06a5)
(branch 152
(batch 7 6 11 0x29e277139693b46e7a951625bb344856e0f6c12c4afa2627b5f97d154e46c89894d74559b4cb5511b5d92155cd5420369553dd358eb124eb087b57e36a718e8daec21e364f64eab4abb412b271dd4a4f56e4a51b29657c94d2e268dcf54ec5)
(branch 158
(batch 7 6 12 0xaaa4c97a2c58aac4d6269704d91b214a52fa289b22c8d14e55a1e6a16243aad0ac11215591a97962a5097a9c97aee2652c47aec71aae4e304bb1164bcf622c7ba5a9c9a916ab8da5446d6e0f727122498913dc6d5e0f72723613b3dc9d2f53853ca51b5db854ac5)
(batch 7 7 11 0x22658c9c0db418d8b10f695938256c32d1832915e60cd626ed24e94a42242949955ecd0973065a48450e424b626c1a294513b89a5e2534385cb54a31c97063a949785c8476a6a306831b14a608c10dab155c9c90a6a56e8231d4a1d49aa3441916a76092d2429aca52f13aaab444e5a2972926aa0c4d5e25a9aabcf64a4254ad508a74bdc335216898e35dcb54ac5))))
(batch 7 8 11 0xcd25ead08733477509575151b4dcc42dca72ac4dcde632116e2dc4cc90cdd6e4dd569b98c946b8ab0bb2dcef4b9884a936b111b50936bb09d509214dadc53dae51d36ab92c2c559394d84d95e3149aa865b5b24a6292f26ab2c949ad55422bc8908d2d8813d8da2b67b9aa86c33f15a15a5098b2dad8628d52e645b1d422b46aa85376518e26d5a1ed8b5b9fd0626fd))))
(branch 150
(branch 85
(batch 8 9 13 0x22325092a2a5297a890531ad129588cc53d1ea5687f1ed4a09d1fd4287608a0cf4a3cc42cab0a269b255e8b5294147b98b5296cb3f9285dde54798a56234b0ada9b2180c7ca58bd35c5ecde7a35c52d8e5ecc52a53d410b5a092788d2c8ec86031b043adca690ea584a3e22ae122b0921228dc242642adaa863cfc70a3a6bad602084a234da5856b844ac46b21aa7b2deb98b728eeea590d1e4a2f44dadc16e89528a105f51a2463a56c6254608b1c458e894386a94a872dd373f16352f0a2f5c6242c14dd1e630b)
(branch 75
(branch 133
(batch 7 7 13 0x2f4e116e5352952d0c63a7e0932d8b7295171333687151c615c871ec3d8e6810a5204ca4b13e775798e5b94314206552a859b0913563c84354e22a459484ea24cca5eb855b550446c61da87c394b12743bbb1c769114d84d906a571ade7f3127ea195a35d451c64da956a15b1d032d55022b56a63b84274166aa8d204a1ab63ab70ad8e89b28463a54ada6a959b01)
(batch 8 7 12 0x26c40accc707aced262b456d6d8e132528a5adbd5825ec243542ccad29602c7adc542823369b015b94d4bcb7ab81ed4a2356e9a8528a57acd65e2de8301adc7c2f44c93ab31424eadc5b97a25ee1235eac70af469825ba6c142af608955e9eeb60b62dcd63dd7c98ac2556e623c35adc17afd166f52db1eb73f27a22cf563dbc638b715d6623a46adcd63d87694aa14f4ad1822ccad132f52bdbd17579d9291eac72ee7f2be31cbd17ab303368265282f559adcd6142c112abd3dd6c253859e859bd511bb88b2226b4687aa22c71da7a93d5eaccae304bd3ddbe9713))
(branch 80
(branch 133
(batch 7 6 11 0xf61ed4a5d96f2517646d6f31043b058a5854a556423b662584c70c7aa837a958b570b77187094ac5638ed16f6516e63a96c33f89863a964b09296315ae31612988b515a97b15c22ec5555b37b1c22d8f4b18f215288d98ee118e0e6418f6af31e9aa566c0450559a38bb08763c24d718e16c6a9028357b368616e63d6463d1e6255c41d0c9aae2296b256e6238eaa2dc708a34c85b4694ac7b0cfe2715)
(branch 137
(batch 7 7 10 0xa7c6c35862a8cf650431e835716e63cfcde1263151ad711a49932c72dd6c6b8234b65bd17736387ad044da356f3b0a31823d4a563a2d1a29441abca30fe2b92755cdeb36a8b30876ab1cb7182599fc5845b98ef551d6e820d5adabc3d64eb33dd2c2ecb7768d73d90916e63bd51a4e45297614af563d665e4ed4b53c566b65544e51b5bb8bd6527d)
(batch 7 6 11 0x93a9452843b84a5adb1e5e1665b8cd26ab1cbd37378f86bae34b4bc979716689bdc5151ae7b52d34c2a624bdc215e8d2059b418dc049b8af1264094ab36697620cb09ec579463d94ac515ec10ae294f64facc5544094b6194aee9628cc10f5949259bacc3d52628c2da4eb6c72c21cce12b6a563aee5f09)))
(batch 8 7 12 0x2dc236b326dc32f1215bc7413249aee4e23d0e0b9cfd1256d3f46b8d6f4124222715629595064b0b10e5b86bcfd1e2dc4db5c2dc9f4d8bd59cde360bd27d674b44c2968b0b92851cdc43a6f3d1462ccd74c92628d0e12641a056f1362c44336369f8bb0954d88925636cd8a8a5c9c6bc6d3235d459a93d236d749c28c60a555f45888599772f16f2109bab481598a091a40a256ecd8e8bb24e23c5ba6d3d1374f8dc5466976a5a3e115b0a065e2773d4bd4b13249cf3418dacdc22248f2cc4491d4791d59c6c71c2c6b8369950e66a6c29671ace4e0b2474f29b5baed4b01))))
(branch 155
(branch 85
(branch 129
(batch 7 8 12 0x29629a226b2889629eaf6132509ac05c29889eb05eb1f262106c77a91614aed0e6ad8489ea62ed1160f3355055a9ebd583210fe478c12f450b842869a60bd4b935880b8429aacc957a53ddb09058d8ddb110d622c6b76ae53d599371b)
(branch 141
(batch 7 6 12 0x851b436a5562ed14a60962f52622c64a113259eaf436a8a1726d0da95aad045e89fa5860bb45296660ab642282bd2aa35b067b350b7acd21569215c8851592951e24a6b4486b0a512293bbab32559af67b1d24a3567a3d4d55069a0b735ae4c28d5b88b535acc1ac9baac863b0127a17b3d18e9527a22d620e75b0ea6b4fae5da0b31ae6b9ea240b79eaf45be7ab535ae63b11)
(batch 7 6 11 0x2b58e792c6b316b378d61ad8f3f1354752109715daa2de3b3f5c846cd5831f242136c19c8d79f8306ab394844d6633f18345ad9454f46b972b109cd666225e7f1db189a889b5a9652e4abd112c113e1ac47d2c29889358e7632bae64f1129a1cc9e9ae6a07ad352a931663d4ad296427f15a2b63a6f639354f42e4d75527a9aa82f560847541b58304d6505676b9a93592cf57b09)))
(branch 90
(batch 8 7 12 0x6b9362ce363842df3b9ea6c2dd36f560c84ac8d726c4d86aa6eba3567b3b609414d53b14a9a899a09aa16f455053546a6e3e354516432f24a2ce7a136b70b74dcfc4e442d14814f9454f526b366d063624c90a7e9b126335214d85ba6e7e335671b8ec045ca4e14a52c9f93a42b39d813f3d5eacc32a7ac513d5e93eadb5c49d3eb93580fe5727e969085714a7f02fddd632ba4c6b8c6dad639da7e7ab38d85cb053711)
(batch 8 7 10 0x1eb5da0898bd525ac8c12de9a3342c662f58d93124ab089f15edacd11b4d9162dcacac66227c45936a560bd643030c1137594edaa1aab909f9db066a3345bbd42d92144cec609415b8a36a94d234a566a6e3e4e45654b2125e9099b5514a6a8cda0c941aa9cb36834d8dc0452840acd3e4d5da16f4b2fab7cecad8b9296bab6cbdea2cc1ae6a9f1264a53559cee4e554608b366d0433459e16834d18e136c14f84d99a9f59cd636166a516e5994a9f1365992932ac64b09)))
(branch 160
(branch 85
(branch 147
(branch 132
(batch 6 6 11 0x30a1db85a5bd480d5476b0a3f4edaa85e8bd4a9730da5dceab0e155b598a85dd74a6aca305db4b2bb217ad0c9a895305eb31172235ea304b3568ad14bc2a257a1825ee2aad255c73d)
(batch 8 8 12 0x952f6ce893d53d15a5083995c50abd2a2b489113315ed8c56858a54a157827cd639aec4495a79176afb3d0c4f63646e6224aad3f51d9f8b923ab51fa9506d25572ad0b9b1cf62a16b9fc745c86f4a85c9b50e05b1aa6b1bed71d07ebb3c80da876aae55f15b3c047697a31c5dbb4b3922bd4a858d8e952d4059d2d12913c8a5a255ebd929672d6021e4b38a68d08f0be35a048daac745867e2262a454a595e62bd0ac9d4950b1df58548915615126d98bb57311))
(branch 143
(branch 138
(batch 7 7 15 0xc127a4f5ea98dac13d44b857a25c4d8972f89b39dd5724f45ecc490a7af560817235c6a97d12bd8ecf4f517238d7b3127a2f4d59893d7ab042548920e7aafb5d5c90a7a2253d35c71a7a56ae6b24f63a2ecaf27ac17ad0c989ea2ef593684692b013d55f5b0adaa857d164a5151d13656d64a28ad1ae57af6b3615c82e50e12a3070a89acbb4225aebd98836a1caca3ab52548eab6033f)
(batch 7 6 10 0x1315164a90bb415ac17093d5c89ea63570975682fa5d724dcfe3a0b94f642c17ac0c989454756a5e846caccfdaebd4a8ada3628c974767ebd2b68d9555867eed5cc4428ca6a56728d91d2b41bd2e086952b26d43b567f01))
(batch 8 8 14 0x8a9155ecc45bc94908b7a12ad242b98a8ad22b438e85093f5c85ee7f614a8b925417243cfd2b6118230e95b0d0ecf15044d1c4891235d2b4f1224282de9f1150cf24492b678aaf662485311ae35ecf150af284ad1ae57af62b4792c2c2f484bb662928d52032508910e6ba5444d2dda2b6d75ecc67e14d4ab540958ab5cb75e8889b421cda50913151134b063c56b29576cc4638a135e162b44aaf42b4bdbdd662a2d4952b603250ad8491d15a5ec246aa2d2553892af5ae1642d4b92b70a6d0b349888a24d6bd5bcf69f1b)))
(branch 138
(batch 8 8 15 0x11ab908d0874bae6c221deb1f1731316e9f8c138c0ce3ca859ad512e26ad523602b9978872e56b1473392e354b94389923451b54de5bcfc12eb9b596eaf1c2a28875c9eac18f95709960cbc379265bcfe269b13e37a5e44c5891a0db8770c9c24e997ab8c5385870f274fae4f216e0954c9624991337c9d1ef508d5ba6cb99faec5189f2dc83a189f15e4fa052fa78ad12157850a5d9ae309b4685b25d3eb9aa859e9e2e6afa3d164b0b04fc9d7644c89adebe18a4f5672715b0ff4f4f93d27b590ea5888946b3536d713e3355a205422846d4dadcb62b470a84af86d9fa6c4cd3626e5ed716627ae15dc9cdf1b)
(batch 8 9 11 0x4d9673b12e598794fd364f63646d1227d3f25d720a19cd729717212ead2e6ab3f85c748e843b06421624096f3f02056f3f71c74599822ccc1ad8875c8992dd5b0ce1bc934b81bd12bb5bcfdc72189bd44ec59b5c8ea26362f45ea264a11a8ed148e88752e7b1b6291b5cc448f85bb346bcf6364751f4b91d4bc4ec9b6ac7c5ca96476c624d4b57c9ca5a3a49e7a13e49c9d9b1b59927172235ea1768da2843a6dab1f46c8d9ab2511b12646d02d592b346b92e38d6e12e8111b9392e93236b766c767f01)))
(batch 7 8 10 0x1131674ee7a0a759c6c9eb0426567137ac846b8cd4d42be8a9da4ed590821edb390b32954e93d14599aa1773b52c9459cf6370105390ec528b019a83156ebbc6e7a14b0b44c4f97a4e8a3abe8a1134d4fcbd55c9e4b11))))))))
(branch 133
(branch 146
(branch 85
(branch 163
(branch 169
(batch 8 7 12 0x1132d296b092dacc2476a5a5053917e43cb5c22b2b11d2bd84b042f4eda5a1226c5bd77b6d2c44536b29112f45ea56da1124dc44edc2d9c5f9520e6ed4ad665b310bd849391124a84d97e6d50d661e17b31aa8b18a1256b22945fa56ea5d55eed2c6baaf68229444942bf424b684aa6f0b31036a6d422d441a951256d665b151aa28296a8c52c2ccb5aa5ea1ce94484b4aec90ae1cc8e43d554b4a6bd4a84a9cc7f1824257a875684b4e69521c439d2b74d843ab42b88e3f84e8f25343af57eeb)
(branch 81
(batch 6 6 11 0x424af10915ae196a242d65a255da5ea12354ed212bd41a3b3117a2f5c25052d25aa0d0d5f1521222a84a0ec6a58a197a56c56824048095e10ecb2dd068905970ab65aa52822856e2f57eeb)
(branch 113
(batch 5 5 8 0x12d4240c156c26ea12b01ac8d516b4d2b64261098c3d211d698cb5aa12d98afd7b11)
(branch 161
(batch 7 7 12 0x1d7390af5fcb422aad9085ebad2117a569211c3852f475ab6df15a095759c98ab22b4bf63d8ca0915b394d90a3a17ebd476622fcad48612242ad1d22f506bf75dbe1e2822fe636729a15aa5aac865a610e159e5a17f31454438e709b1898c54e9426defb)
(branch 177
(branch 65
(batch 7 6 12 0x2f45e8d52b49ca82ed2f5c24d4bd84b04968768d75ed9e831512d6a82fe2b4130b2d768950861ba1cbf5ecc4255aa5694b25a21e836726260545a0ba57aeb25a424b3cb69a17b674b62a12a5ec54b08c7bdd374b1aa254875ec3cbcb0b2d9885ea1ce919215c47057328dd7a878d717b6796a55d71106e182f737895116a51c252bdcae1314246ebd438953a48ab5cbefb)
(batch 8 7 10 0x4242fd7b3122b1917a17ae9758b3af62b412621ae136a5439b6cf2d043a951216a7f0e93f86d43a95361925d97c298299b54a3a4d73c95d2a1d2571762565a5797c4b48789596cc72e4b496c56e64347c441b5120c156c65ee284b52f5d24b459e5b311da5ec544568259e5aa54a85a93a282969654a8928274a6c8c9679682f6eb0f09bb3cb66217b412cf2d8aa56222748a94a951015054a8aab4449154c52abd1152955a3552a7b9b5f673))
(batch 7 7 12 0x12117b2d05ebde8a53642222f7564a69432196a944d9094389697ae12b8bd57c5432496a54ad9086aadd422f5d2eb0eb9ca5a2122f5c32d056ce42836743cb5c24d4bd84b048484aa3dc3152422f52a5f941748d5212515d2bd43bacc21092b34596d345650996c545f8bf28a10c37a5a5abd43bae2283))))))
(branch 161
(branch 107
(batch 6 6 8 0x5ec3c4a8a0a84957697b1509545853438874552141a943c90e908bd242c9759655654112652bee2aad)
(batch 8 7 11 0x1531474b2a72d3ec5697a2032d43e6260841d045e88b0da435fc3e2a354ad2fc3a4f2bd7588ad0453d315ec3c60c043ca5a0f3415e982ad52d9c3255a112bd2b51d488a125428cbe3b4bd21e9539a244592628cbebf70921057458e6950fe14ca32f8e614c9310143e42732ba242b85f3f82fddc4052a5739ab54a454a0a02a51596a97a43dda40429c3d4a890a9b861ebf15929612ad43b1c2f4d65050e3ac484e6a51aa5045dc85da1b490a0d4b4f1aa325da0f2830b2409cd4a895086a9095ea442457aeb5f90917b15023a2e4243a944851643bad5ab7))
(branch 157
(batch 8 7 13 0x2c6c738c84a82718fb0a5b9a4d037bdbc9ca364c4a59083a6d31d7b9af4f25a324ad8c8f738d091091af2d4a91d35dee1cd0374a96d20a6bb0a574c7452e828c9815557984a42ad242d7a68e975d5c202959682b50f2db1852c7443bac2b5d7211639885d916639ee6f111b1a1d4a75826c8717ad7b1cc45bbac404438ded73293656a94db2d498ed3ac439125055a32536a52ba3ac76da6c656a026d232a08f74d898a6ceb5fc760767)
(batch 8 8 14 0x1393ac4865b4d242b391db99d7410bf3a50e6b8638eb43dfd364044b50143d144b68a51682c112da290f28b4174d3446d09aa8b7c6e8210e26c87b1d9e5b318fd4c294b7a08b2cc44c4a549d06c611d98bde0617eb70953a662d7a9d3c9a96321d7a2945e8ed2f4ca3b4bd4497e8706f2028729e5fbb4da9b988bd0ad1b536b7758873acaf5181116a94a6d2229d2b49894aed6084b531768758bf98c3e23675ea1c5ea9a29456912bd848768daa51da354ed36a6e62b71d67694a135989857a2f463d6f96cc44065aa5a9b5d074b))))
(branch 94
(branch 95
(batch 8 6 14 0x53c2235543a4421e8aa36e3489ec3ad09569070eb43d1d5e22a445d6af4a9470eb40a6252c75d1e22874ea0c102eb8e85f41884c54eb488b70958a95e910b799c742bcea418f742431cbe38c8e7948d1cf6a31338e87d58947579122bc1f4892d95e1c30f111384fa444e138d5487530a7d562684adc87b1c57843b54f3478a8b1d144cecf3b26696a8b472224cdc215f1ba0d4e0e0fb1d18e84a4487843e3a7d3c9550ba7948ac4388418ca794386d0be7148a766293)
(branch 65
(batch 8 7 12 0x1190e94658251d4f98a744783ba054a204529196bba48c8ef13498eb29483907568fb4b54b1314ae91d68490f2272d2ae3ee8f4552a54aebb0e97589989fa5d84a5d3c9984fb0697196b8aaccc4fd2e0e4b47dd0d4b266a5c1d0e4b5411c719088d1632e91ae41d1e445d74ba3abc294eb4f87191e9f8382b6ce22a84d868efb10799a96297074568f1943a8c40881233134888cb5caf4241f46594b344ce3210243a0a631349946141a7c4dc6b7)
(batch 8 7 12 0x53553a19cc9f38c1ec73528a7a952a2b51e0774a9cd3ebb0951dc4c5414452ac75287723d3e077a1b5d62930954f8b72829f7184fa544fa3d7615e445d69515e8911e4ac3d260889ddd641d1f4b51ad452e2618a448894e9ed6e2544a895569cd3e13ab727dc60ef2f15e47c4c444ae0c18494c304eb2d9cd3e955d8b731ca1b5c15b45b38e3a3bac6b8398cea56387d12b3126252b5d9b0f49b2451d1e28e734f83e9e42950914a67a3909077529e5aebb15da1abd260a6aef4b88a2a10f6799d543b88f43d8c0f30952ab427ce63d87b2f88f0f2ad43d1d46fb)))
(branch 112
(branch 95
(batch 8 6 12 0x7f1028320ea3ace52e2659c3560f4b1ab47419466f083ced4f15583d2e2641c83abca58ed1daafaa9ee4c58e9b99863ccd467b15256856b2cbf8edb3953808c11e4a990c6a99e8e9b998a1a96ad898ad15e95102a90a392d6a9b41a1c508c75d85db1e8253c63cec7bcccf62852110e18ebb2bb0f588a3aa6c73b5426d1556a899d5499a870f63a56621768108162abc266a18cda9a06aa50c948a14092b53878629b450a068e8710f99887a1e86284bba3b1e2a314ad254a9941b1a42a2d1c2eb538dceca385782989e9b3ca545195e81aacce0e93)
(branch 125
(batch 8 7 12 0x2bce6874bc5d8bb15e8715d0651d2c2f8ee14c90a8a968af32d5a73438af2ecaf430accb4be58545378cb212a2a5aa34383caecaf4719a54c51421e5b533289ca5b5336a6d6b310579465050ea53980d537a8d4aad10140abd9a5a839a7c56a8c3dd213987b22502af628b52b428b2f484e61427940a95774d0bb528952955e355362548f20c6292a734f89516132906a504a9cd3652c3692b47479bc2829539a7d5ac1)
(branch 135
(batch 6 7 10 0xa526615a87a9b0459e6626e36cb12954dae90814b536ba4d62bb0b10eea55d88708799a95360cd98aa498a2ab109b9997310e5310e2cf53278ce9ba3843a249090e77a1a9526c7)
(branch 100
(batch 7 7 12 0x6391b4fd0c0c766a4e8f5308f659163ac90a957625447c4cf61cd3e334aac852773063d9d079da8e978aba0f3b28a2958f47498838a563cec4e5762958f57899471265d93757999bc3ae8aa0939a7875a33299983aeae5727e86424bb11e3999a9fa996312a66d142b5264f90766d4e8e830a12950620e0e15ac1295ae26d8f4b)
(batch 8 8 12 0x27c870acd1e2a81294112872059a10e835283348739a955acb0daa38730ee835290220c7311252a2c22d4a499b423d0ea356b1449b1c1b5261dd0244d5a2ceac95754ec31516736cc5da20c39cbc3391563c4d4abb07b28ea3579634cca3a0ea3658a319a36a4d8e1d69323655d334bd478abb5761260d543d1d42cd13e49890c1d96ad15abb023e8e8756b05071914752d0e15ac523c628b283498931534383c92a7323d3ec13553621ca3c1ca514583a5a8112a8f14a142832b50ed55194b46c19d262367d4f8a9cb5024b51b36c5428d1e55d474983bcb51940bac0e67f24c831dd424851b4da9576b5)))))
(branch 148
(branch 100
(batch 6 6 8 0x5b95f5d276878831d6bfa288318e7b0f64dade969d13a17e9d285d62c45fa859a26c4ed4b37a2d5a16252d5e7714256b1d4b09)
(batch 8 7 12 0x14a4cd3656b1c56c3c2b58e60c648a9555790f4e8935690f50afc6b95a668e309356aeca796753e66cb29614a60b5ea60c1438ded799a6e1e136d527431cda08724daf338aab5f621e8eb544ed4b458424da9aa2d0e10f1549ab57eb111397a9ea594b4cd0653c35d064c5374b15a1cd42498a553c84ab506474ad102cd15a66ce53753126294c14189320e9e5d41cc9d9899b6f13a60d3d3733879410cd355223ad3a262b11d698915489d4da54866c55035526675a631d09b26283a584e9029b99c3d7eb7))
(branch 157
(branch 125
(batch 6 6 10 0x2669d51c22c37a6c7b133a3a4d3af735cc72121cec6296664844d927336b87b63b240674dcce8e7b98ed5)
(branch 95
(batch 7 6 11 0x22c50883c050e9b1163dd074d9474744d8c75dbb4f638c91116ad43ac4718f622c7b638999ec1671fbb454dda6f99a6e0ec90e33d89d40d16131244749d53a305aa6d182814dadc769aa5d8b716ea1176b13d8cd1631d2022dd9231d772d18e4ce8e04d9d4dab70439b666d531ecf559892d2a68d8ed96dfc9686393b5599d9e0e93)
(batch 8 6 11 0x1ec08ebbb99cc9b3542955e262528da9b5b84da0e9310241ce6a55dbb441d6219a930cd658935dc1dda1cd1331c16d3675addab191c60de43d2d3632c4f926bb06f21e969b528cb13e0fe1bd1f4b6ba6d8224e0e21c71a3c9b24daa0a6bb0a5718748a12b50f73759cc56a4c1cd4a1aa5b1bcb21bc4e9ab4b36a6d6eb50c7978bb24c9b58caaac6e3a38a0a136313703b381ae9b99b04eb41cc7ab890cb457bac1bd82c71421f4ed1bd36314ad335d6b71764f8cb25a8da4cdf07b98af1aa0d64314d3ab716e8b11e41cc723e26bb037b066659d8e35490bb46693a61667315b94754c1be676783a6e96c9)))
(branch 166
(branch 106
(batch 6 6 9 0xaf262b712a5095a0a196d5662bf43c2b54a3ad43150ad285d62b44d50e51d26a107b50d559a8ec646096e578cd19ab78780f69b99b1df616e9b0ad369036d0c14d942579ed7f01)
(branch 88
(batch 7 6 9 0xcb1336ba4c99a6c5d916505334dab44cd36126d7668c70c736c255afb0ed478fb43d3a23c6b94a815d849c258e31c4eb5c28c9363c644cd362361dd8e6d49c3d9aa10af7684991943c255abf1263e8498a3669ae811ae8f8a9470b7cc537332bc1653610e770b29b528438de9b21e9336a75d2b5)
(batch 8 8 12 0xcd0ad121204f2a55d99b0f14a0a7a8e834fabd962bc65936a5608752bc4b6a6d709b41ce60cf410833bc8502a55da844e95e13b0f66afc1e61e4660238d1b15a5a9d6824644498a5ad050217ec504d9b53a24c759f45da2502b588826d9b0f262bf0ea4e820ceabb578a1c85aea176848512438794d9cc50e425150283073508bb4494152d3616450a04e341ad43d91619a90ab4a19dce62a68707944aec8b298cd0c7a5c0c1d27319a23a7974a06835319a988b7a75d3334d9091414dba4cd41c3d4ab7)))
(branch 67
(batch 8 7 12 0x26c7320ca5ad42b51631d3641c3c1cc9b102835a84db1d5387d042fd8a25e20507455ac4451d0f3e9455a8a54453a304878c77d853ec3131637da968315568a1136142c77dc54569434115a50cd59ab110fa7898afe5e3ec2b4bf142c7a1c3eb24b50fa993156466bec2c59b194b48c90f50c868e17f590fb2fd3b3126228d0f0c799bed4acd808bf54c5557e87d3c5fa024c4b3cb5064c61f4b11552eda1362dd065fd9e5b4788b545b854d1d9a29ea3b2c9995ecd196485315b92160cb542242b7058ccd3663b5e1e555471422a49d41b3499cc441d15aac4d7eed)
(batch 7 7 10 0x77a2aed0f1422857660a7c659f65a89f2b45ab5d828387da1e35e8759287418aac45645ad2d5e455075fb545152d88a12485116b82b55ed760857d5ca594b4db5dd614bacccc8dd060ec929e454ebaa8eb1d6c911175afe8a514889aaeba591514a355d74b1d684d0eca52c43e2a52dd7330518d541ddceba58eb87d0eb23b450a941941b4e6a17686d28a8b56c5426c8b25e7356bae82b7))))))))
(branch 138
(branch 140
(branch 163
(branch 94
(batch 7 5 10 0x5cc78d8ca2883146bfb0ccc31cd54997e20cbf51cc44793e3988f27d064b463c3c6bbec5b90e6ba0c2dcbe43afd261af631c32d4c5564c52d02fae666fb0ab172489ecbebf1aa4c52d7087323e128351d9c424d721298afd2617d472f)
(branch 112
(batch 7 6 11 0x1312c60ab4aa8dda14617c87498ed05933b5536bf998b1a8e5b6713e3c57627cb698b10f675fa6e662e450b1cbf51cbc578ab608b50b92aece9513e27eb549858b5536519f69a20cc776c844855e24c988b2165629b0b2a16a89328c24c8b50ac58ecd)
(batch 8 6 12 0xed1e2b107d5f81f69b58ce4146b14dcc59ad518e58d335c8cd0da51666ad0da266c72da584dab9568b966cd56220c31c3c8dab94dccc63a8dda5144e5625864205958a6c518a34d5f6adb8858e6a9cdc542cd05fa4d4220c908b5b8ccd362c4b52e48351cc5aa8704bec2a120c638a15ca8dda48415e8151ae44fcfa484638935f95f7150b35aa22c9b12a3e9ae848a106d439f4c766a4c849f6a358d344c4d71ae424d79aab5622849aa42b94c5aa24296a125845fc24b0cc6c68310957a8ddaab)))
(branch 159
(branch 91
(batch 7 6 11 0x2aa172a343bb498824556a12e5da234468ea8905fa6ca33aae59a44c21d1a334b93aa2c3a9b55b410a18488366840a8d724840fa93589b55b4d17f56ca4898cd14198aaa915f8a3155558aa96c9c97d46915c8ab24c8344d5abd)
(batch 8 7 12 0x19d36bb06f25c1d66aa35c825c6f5cce536cd1462ac6393655946879a86712e3ed0ebf33526ad17626ca312e5f8bf63a4d9ae11462e48999aa19a8cd08725cfa5c9434fa680de5943a8c578a29c46d4394d2524869a6d66a4c2bcb946850b35261636355858bec90927672850f3556b542e62641883aecbf31d262e42e502970972fdc2c70815c8ad63a1d4621c8318e20d0ea355bb411358d0eaf4188f20d7608343afc5c88343d9d5604897cf6c70b904748a54833da5c2acea2442988e2acbeb156a1d462ac89abc14c5fb394d1c6aabf0c7898bb2aca32f90e55416e273957a542c567848bb25caf89ab526bd))
(branch 151
(batch 8 7 14 0x2e5134b84f936519bc9994689a5dc35715a2ab5d253572275b0a12e62699d9c334daaed8d1a129509395cb34aea5225c6bae4eaad58889875b1afdda146cd2e412ab1638955cbb5c235ce3212254ad898ad6ba4c58d7ea35ed0428cd72dcb624d3358c49a362f52999849a1c51af6c6b75f8b1384bd162768ed709095eae428e72d503aadd5a5e9336bca52f4f2122c5ae17255542b7718baa12b725c5e9d670bc5462dca316e2f4b94b8733c6ce9f0b97697a5b926d717a788ed1c26f12e1ccde9f1462f4e6b75cd5417367126d737aeec74d)
(branch 153
(batch 8 7 12 0x5d487883d06c755163a28335272912666b84518359392fabd26bd175a0bb4639ae4a536b7aadbc6685bc4d5a4c4e1608b12f43853e4396e5eae6c617a334bdb084fe0cbd9ad8e8b671aa6b99a948638a15da4ca31ae9b7086099ae12f45eadd0615e093c5abeab130e12f6c36319a898cd7097a5b4bd60ce52f570b8d55da554bb0d55aa4c5cbb5c22cf5544d7a25ca319a5697d588bf122ad5ea4cae9022e45697f615eade5210f63173752525cd5c4f90e21c4992ebd94b5e6b4f)
(batch 6 8 10 0x5587499b3917f3149855af42c4bd6b95739818a117aad17a5b8812d6b72f6ab454e4589395e82b5625e856b55162f5476f43cd6274f)))))
(branch 152
(branch 94
(branch 95
(batch 7 7 10 0xb7029d1e662dd13a99c67b0874c96e8307148885448aaca4e33e8951aa7d5a88790f639f5629310e20c794a94f0b7a0cfd4707b5ba8f550a63d85d445069548aac498911f5aa475722e60e2147d27e916383c4e2910aa9ed22b909925e2467e851223aae6aa7d5b899106711d431d553e8c72e4b2aeb2d18e5cd54bf3f16e2dcbe5582548e7b5c9e68ea3)
(batch 7 7 13 0x8938c10e8f4a8b771883a54b709ab16ce53d6e838b0d8c4add68ea378a0ca18c718f670f375a39c62dc78aee9f0f1474389f28e9e2ec9f44bec25e895b8b741878a5ec54989f1223cb1439a54418f14a8f15cd3c54c12767b1d05e22cb4396c1d4697085a09470851e52e43d3d46244877189721ca19e3470870e63ca5e874f02950ef1a1849a6a21e86a3bc6c3674a8a3a837510e96d845052da3c4512ab))
(branch 85
(batch 8 6 11 0xbf14a88d5452aec4396e6b90f6a89552d0c88889ac9431373f1065186d4d85cdd57f476a86d28d4a4acb451d7e50d2d5c92114390ae56a2872116e90a24e952c745c90e2e441a568e35caec74b1a86b08832fc368bb2e52b61accfc20c9b4a969a18951114aa6eb2254256d3435fd1e5a0dab929e43ac695058ae4da2fc26ea7854ad1c3692a10e2e483bed8ece62d852deb19634ad668f61095a7c6c6b959a3843b0421d2a0b943d8cdb61b3d0e82ed)
(branch 112
(batch 8 7 11 0x24c9720d070da668cd4a89f21d729b06d4d8a1a7f135d93f14666d1d6a1736106d1954b430a54d85c965473f4bcb44740fa9751a7d722849f2d428f759093f51c8336a9576f10870b9aa8c7acdbc18e5ca96eb674d84fae4bb0cd63a6e8e27e862d4bb16a5c8b958c74cda7c3c4fd4622c971aa76a6c3da55622ec830957893f0fa4a9bd8ea34c8a12aa96a6ca1c3c4d92a8343859075448993eb1c6aac446c9fb548d93f6a964fab50fa28ed53b4b218f0f25a4fd8f4736a847889f96c8b438b52b90f63a5526bf)
(branch 76
(batch 7 7 9 0x21ec71438792d2d63a0db2da3afc508499f57e21c46cda9b5a863bec4f89b87a859ab112a1766d09b5aa543698ebf96bb45289b5a8e3628a11f4b523a31e82c512d18f1d6287d2fd9b712290f13f44bc6420933b576a107338d6a16de24cca3c0e1e9b20640d3671894b34ed49afcdab7)
(batch 8 7 13 0x41cbf2d4608d71429b5aa7c12d4dafd425ab542fd9a0a27d5a8ed50adc43daa0b74dad63a1f69b66ac45a8f14b44cd370f5282e4c77da1e7d0c719542cd5885f8c72fe7e2fc5896a20d42cda3bec2fc50b368e14a50d76870f2b2a98a5a38a32d420ca32266526e7e41e8ea1b8cb5aa254a18c728e7e2e4519334dad45c53683a3cb44d906aaafdda870da6690f6a90f335621b44daec304bba7beca7c3d4b29)))))
(branch 170
(branch 94
(batch 8 7 11 0x16114a385274111152cb449cbc3ca8225d6e4e55f131c2244a7a662965a8378894d3df6a311d0e22fa45264187b11143a8e830be0af4f2c8e293578791c45ba0c20c7b17dc61ed8e9151afc979297d84388e9e52d4ba8c96896a52a7dd686ab2989f13f2f43c1ac915baadc612a4b9ec8894394aac24489a22594b87513f3da456ea35fae42ddd689820d4b13969135365e244b19c858d0c57d1428de2156bf5b92f2fcb149d3c418489e2835b927139482de1ceeb438e8b717e58a4e9e07941adc9389ca4b3893879457d85ba0c8ea4d7e28c3aa4c59cb7b0a0e27331761cd6e51913498935fcbe82ad)
(branch 112
(batch 8 6 11 0x2fc66d0c578a344d76638b52bd9a2044a902cd3b57f3314d7889fc4c63a8d7f2f0af668296c2bb89863aed361da1652628c2fa4d03435fcb45d9462ec9f28c28d4a971024a88d90aaca629452a5c25d968711d90aacca22c9715645a1d7e3b44d89b22d2f1d0bb40cb44389776afe26b912d4b857a052f10e49c85133289f21c90c3c528875193ef1a784989f9bd46b5838979bd4707b508c74caec27e1333f899bd8ea318e31e3a07d1c58e40d0e5a059519f44b90e8110ec799853cb25095f330b22bd034394a4d7ec5)
(branch 118
(batch 6 6 10 0x2ac66972254899655a31e1e51428caf66ba4c729a26d0eb95fccc5155a27c9721c9b5c9130ea136792268b43ae57f2f0ab44d0288821caba654da1d85432d)
(branch 88
(branch 86
(batch 8 7 11 0xa6a2cab0de43a8c932b226c29a2d6e21d27130da44c49aae8246e9b3922649844ceb412434d78cbc7886d256b224c26d6e32c5ca8c4fa6cde750974d9261654687a09134744388749afc19a8710ec79fbeee231c3a84b3c8a32950e474de1e27d499645c92e438b90de4396ef14d875bc5266d0a5438bf498de95a6ccc4384396f131722dcea0935f96f87a7d0d1644c5199628b3344cdea506765a4cb22ac1bcb74dccc2dd364e5171324cdb29)
(batch 6 6 10 0x26c509363ecbc74826d728da08b98eccc5c8b9978a12e50f1216bbee674d0cb4d8a1a66fb5c90f50ca45295617ea1a68ab46d1a1e34d3ea3ab513f09ba0a9a2b25343ccdf620449c3d42cd))
(branch 161
(batch 8 7 13 0x12f5092f56d045c941568669221ac912ad7250d051a25f411434d2ad4a07352a8443a12ad4c81e25f9d55b85949b4265295f90f0eabf2ad7215639906a55094129e5fa5b4d14f418a799c834b89120d7f2962a04252cd5f858506a517e2fd9a38c4a6eebf8ea64879295fa358a1ae57d347d0aba7a9457a354217ecd1d45f9568d1462526545956a55c89322cab09715ea1368ab2fc9745ca425ce643d164186155a9423a714587311d39a2d8e9913e43c4388755972bf45a355b21)
(batch 6 7 9 0x4cd2d1425c95a38cb928445ab51b41078a2d5b1d2664b4316e31d9f8a111636ab6822844d916ad97a641b496a8453d4ac514f41ab5e218a56d3d7f29))))))
(branch 116
(batch 7 7 12 0x5dca42555a0fabb0bb97ab69a2fcbb9a8ad948ad15a5fca63b4323a2b6531325e998ad8e8ad53e524842ee5e2948d9092156d341b55b2905356d36ca55b1da1adc21c93ac82b63aab9cc3c4d54d43a2615a87021e9e8b56c4e52fb)
(branch 176
(branch 125
(batch 8 8 13 0x21ca7336ba3426c37a8cea4fc1e4a73343b349ca8ed50e627c4b4a68710f4751af4084d9d3e4a69ea35eb14a08732ac96a1d3511639853528534f85894d5617b2949b5e865dc96ab29aa728716213645b1d3224cc717e2b32d4d58ed543849d0421d272d4d57b139f80a68745d642c4da50458b5c5897a974994310f3f52ca44b8591266d438935eccc129a1a261e5564fa5ca98284762aca74345ac639a1f0f35a7a8ead)
(branch 150
(batch 7 6 11 0x506c65c6b33317b3f0a55d8b3aaf416b85fa1c78837a8d42c70a136adc25d1e6baf55b1304199b4d4a56e35c6ba0d095e85faec5197e931ae41a95c22ac1c25ea5cb3aaec69f17e70956bb16e438a54b956d75c8cd1aebd0cd9c84ba8c0f261b1aad7b350830614987351a5d7a184731e2a355a945054a5361225c4a50713172bf368972fc4b907130ab20cf3095eadd5b43)
(batch 8 8 10 0x519d421e660da8d0b2755dbb41ed221ec50e8e7551af4468cd408a1264284da9328e5da35c20e357946915eb142e56222d6e51cb75ea5216e76a8626ad12a1aebd16f2125be169ead94aac15649157435d810ea3156739ad0c28caba1d1d7a16e8d1aa2dd1a20d4b4d1765197e234a597b842dc9f16ea3a0cbf998519269797af58a16e28d7a17e8710e57516b70a34383c9cd6ebd75cbc16eeb16eb92e6a5a685bb5421c755cac461ce6a5acc84b89672de66504bd97c4d5af1)))
(branch 182
(batch 8 7 12 0x12153429f1356ca49ca430f081aca729482354240ca6872d0a143c05951a1e86f175848afe3a285390addc6732d0519265994bc626d5145564838a32857f4d998a153e5224339878bb4e44995343912252932057f4396b84969332522521e4a343ac666fba78fb21f211e235c87ade434d1f72911e102a14582fe1e814b887a2c90a5d4a2430f4fb840791b6b2b1568d52529cb865a26a40a8c948ad51ac5f6242354a59aa2e1e8728e20495aca522ecd72b50f3c66a0a58e95af126b0f908d5304f114a4e502e196aae86b9)
(batch 7 8 13 0x2f4b741e824e4708972fd7b4197c4c4854d998fb9c86abee6a1c25ec4c5dcbc89cd6834f15a4853253456d6487c8539439214e5591061ac8319a5c8ad63c851a40d04ac866a0682990a53690253cb3c76834d5b84be9af1039a8cbf7582e52f63a7817c8f16e83b3aed39899132fe3b415e94d17e5dcbc3c5061e32f4e51d4b8c718e935fd04a0a7290c3dc343)))))))
(branch 142
(branch 140
(branch 159
(branch 170
(branch 112
(batch 7 7 9 0x970de9b1564b93631eea9306f4db3426d2e2b5562d4d50b2ad04bb5502b937a8c2e4abaecc7378b9172a34bc4c4b93625c37a6e262054720e244852358e6f5187116a2d50217cbbc4d7a7d18e4b96f5de263542052eb512eadba96526bf)
(batch 7 6 12 0x56972d515ac909315abb28cde2bc49ab437ae52eb112e44caf4194620c9749af4648e95e95a28d72ab0d5324bd418d52c4c914658ae451af52e3069715d7e26c1ac8151ae5564ec5fed25fd8bba81ab753dafcb786a8d54d9d71697b8ccd6f4f0971c6324b137a6c4b87d16e8387d4b9657e939d85183e8772cafd26d52c46687d5f85b2e21e271dc52e591b536b73a851889c4526bf5e8972c556b5))
(branch 179
(branch 91
(batch 7 5 12 0x136519d572948418d76355d0494d747896266d3449956668e33e94d14d788ad3a9566d4dad426e2213bbad3e620b14dbc69ad51561465ae665f0ad2c9029b94957093448bf40889cadd440d91ba87d26cb919a89c2d367617c889ac48a0c4885fcee227b06bb58f1a693b88a5d7b45)
(batch 7 6 11 0x8302f4d6a35c8d54da5c718d505c98f112faf546bf1062b52e0b14dbdc972c6244bd4b83843eaf68af7a397d7e930bf2e4498bfa2ab4518f11b5361b526b5708a2aa4b51264dab59224c89aec5a85926ac756972a31c638526bf1355694d5aa6d62126bf0935a9729b1c22b440ae49b4ba8daa6f0bd4782b5468506fb1a457e1ac8f1bd724d851a24ad26d8e17c5e85e94d5a911c62f546b90c981a6d2eab))
(batch 8 6 13 0xe12ac55906bd1625b8bd1eeab9a8b11c6b73845baf4ab5ad74a6929136ab15ae1ae8ad3243aac45f9725055717e23d6225dd21b5ef6356aac7b9d2bd9a844d6e9b15789a4c378e35ba8c6497a44d6e831c65ea5c17a70cc6baa6afc5889b7baad6a5ac4d54623e2757102146499367d14655a3d623857f4d6adb45d56e17a972eab7518252f74995cb75f8b7354b8a6af7192589aa25d722c4e13557e4ed6e3dc356e2b755dd662146bd04ea8d7e146752f52eb717e5baadd34f)))
(branch 163
(batch 7 7 11 0x59c126bd2c6bfb3c243a6c70f0892ceaaa6d9b032e67b816a932ae22bd17e518832e6027bb3cb42e7457b8f174ce438c23dee2edd3739c8c917ebd0bf88d9e5b070e92fd7a1c6bdb58e93de725365a4e4e11263a5061ec4ea4d7ebd9993943cbf0bf6a8b92c70ae12da3570b4d2723dd6a14db3db5aaab0b923d56444a34185588551a0c10a792b8be935faf6c731)
(branch 157
(branch 171
(batch 6 6 11 0x1033a44d9264cd6274d5481d9c5b9d70f1d62f4eb74aac355361726b1aa9b8185158fb394d264cc16e9bb484dadce62b527671720de1656e9b2b46a97ab9398ad49d559a24c4989b5bda62697)
(batch 8 7 15 0x10715641c2ad1eebbad9cb18c71635bbac2d4ad3797f07bf92d0b7998b53542fd02b7c4870840b84b12dd3733c7dd40b74d8c7498934bdd667310974f864ab5565f81568dbaab4819c6bf5bbac4465b07b3d5424e0e43d6e24c56aac4997f072dec624c49b1c8792e5f89340d9a24dd2b7b7838d7a9f25a18e8fa2a4c588f271a061cc459366f2ac4d91649afc668569d4bd354f297b1adecf4d1390b94b96f7599a9a40c87a4cab21e5d666b71ae2fe060ed2deaa16e9b6add6664e62697b4a0f4f))
(batch 7 6 10 0x35451ac466b2464aac818d59ca223349cd8c4dc0c2ad122f42c9029b4ba8d6f4d20e28b079cd3c386ceab84fae4659aa930d55c96a8106adc526bd10a6aca69e16f4516e55536335062c458b341653694add2f577585896b751d2163292e4b5bad545897a5956e9c85b9ab71bad3e6333))))
(branch 152
(branch 135
(batch 8 7 11 0x5a9c74716b5c9c74f04bae4895a89f6294b43093a18930972ae06b9a78b92d53618e5e9574771ac42c5964db343d96e498b74d815d265bdfe762ee97266b7a796715649b1c5c9d6b7a19431aa20c3ca4cab5e8bd386d7690f645936b94468ebf29e07949906b70bf49af42e4a55eaae8e14a2fcd749af42f4f127526155b89d43a8f1276baa54dade6613e5596e35d26bd1265bb142ed7a5b8b70a6b955a9686e9)
(branch 120
(batch 8 7 13 0x26c57526bf19625d363dd56c90a35f8752643a939534d22646936a2536b713694837a6d322e474933a694d25c41a64d29b5b874a6cb916e6395250e428955a9424cab63921089d4c7bd344fc4bcedee89d74d2895b8a309d5b8b716eb59f899d4d4f0b71562ad6f6da98b72aebb3f44a6c2246d4d94654c498368bb5d44cfd5691070cfcd23dc4cc85467d5fb5427251c3ba965aa35c8b712e215574f7484b9ec4b827f6b58dd657a396e8328e4b56ea313a2dd22ab0b53ea4d7ebd)
(branch 150
(branch 95
(batch 8 6 13 0x1672cf53113b785592ee309b1c2595a8c75d933aaa4ecf3b1724e9564c863a4dc3430b9274ab16ae12f6ea172276932dd3a2ef555ec4c2752624c24c9b4e9d56e558a30fa93226975ed4e222da2aeb226c51b86ba896a81f4be932ac2c77137943bbb54b189314612c5b49dde2624e86c70c56393631e87534ccfc2d46a9c255a24bd518b7384bd2ad5214345adc932ac75af53a2866a97c50cd52fa4cb1aa66f0a3448fac74c8992e419532ed036adcea9d1265bad444b553747)
(branch 85
(batch 5 4 9 0x2941654ab91ee9b0a5a18638b92956f3f18e2e4a55bd0c6a9635298f475185a85952d4dee89)
(batch 8 7 12 0x13a112b74c86ba6552c50830de9b4ca944445bd4d8abd13e2252651c3b87d5bd4d360e3b3cec498e3518b71aae14dcfc51851a6daa71d1c9f844cca9b4ca9b53378a326c5bb545b87735cb74dd4ce341ad4b38b7175222b7898b74dd9c2e547771c62dd361aa709bc4d932b7172bd51d8e7e2261eeb74da9b6f22638d55ba85bb8e9b679d824cb763dbd770d52f5464f96f67a1852a8c44b348999a51b14448756284ca8ccab51aa26d4d5289f70ae4628a544dc63342d54616a59669d536b70b3adebbc462651af6a697)))
(branch 160
(batch 8 6 14 0x14a5aa245aa6c44aac2f4b588afecf3b0b74497f431ee226ea25c5ca6d6a2f4c50a9324bdba89362b1c136b72f6eab95fccc5485ea95122dd8a26c5bb8cb95a84c8e142b1451926384bdbab1c5ab8c2ea755b8488ea2dd0aa35eae57e2f4a52de576ce22411242994755eafc5aa6ea62247b96a9bb1c44448750d6855c89b2e56a38c7bd8d4b7555cfc295126289f24ca7aa69b0b72a69b9f9bd6a54c16e9ba9cfca19ee5bd3d562a454adc55848a2526bd09910344add362dc4da2526b513249b157f1b)
(branch 95
(batch 8 8 16 0x59c31cd538e8f2109ba986d58ce3a7c6c4885f1ec992de276e2ba9d5365ac31d26378519369d3544dae56f75b388326d75a3ccc40c58a6cde2a476ac4f60b29d2c426cf23ead52609b5c96ad516ab122203132b14b12a424485518cd4dae41f49b1264d97cca194b29d09b4bad6e2b73a84ea0c4b9ec12f53889113da8c46cfa935e8d515c5de6aa392c26daa6f136930a324c835ec44bb97a24d1b38c9b5bc0c3ebb53220c9b17a910bd4885eadd0ab9558970d537a6c1f4d537a8cab04c994589f44597a711625a965aa31458932652ea7d63a4dc33f)
(batch 5 6 8 0x54d1c6ad3eeb33071adcaba7c6c6293655cfc5591b2ad474fd3321))))))
(branch 170
(branch 131
(batch 6 6 8 0x2b5624457abf080ced9250ca9975b8ced7f1b12e24d7f3f29e045a4edebfa18c53248988324e86bf9fc8425c9fa76bf889434ee032d)
(branch 159
(branch 95
(batch 7 6 12 0xde498935bbc4bbb845e82ba5dc228c8b17a3a9ed6eb9049ddd2e5dc7b5b8b717a1d4bd5b9ed7311156498242e1059b8a425e92170ab52697bb909075dbe9a53cebb8971264abbbc856f4328e4c95615e8b11648aaca3057ddd2f4f1464d926b56a87b0de9b28ea31aa15ec54086385757b14b52ca4dc21527b122ab0595c98a24240d3428d722044d946594e8a354dc59a751d6991361d49975ad56f01)
(batch 8 7 11 0x1d64dadc5796e16e93568b74db242dd3638c9b5c8b7226bb568c516e9b1264dab5922ec56a8c28d7228cb780a6d6a6f0d52956a0a52bdd2f15e888af59226452ad47484c97b130ea264bd52ba55af15ba0c38cad498ad38cae0ad58b8c9b638ad2e45e852ae536569214046297256b84df2d5185f1ac6514cb92425cb8c458b14842f47578c4d26ad2220b2f10b5518a31659b013a4ea9b5ba5c31cb74d89b7489085eb8c2fa9546b714650ca64d9c6975c94106f4bac4e903a97d2e5bc855aab))
(branch 117
(batch 7 8 11 0x2fc5f88d25c3ba6642b715e5197ee12ae9994315747908b11922dd5651864aac9f589473857f43849472cf332ce5b97e44c41afe6741055d1c39ade872178ab42acc513e5b8458e6b77889aaf4b755ab42ae8e28c8b5bafe86e919a16ac528e25cb599a6d6e1c655d1c4db35921c699adc4c9c228c9b22d6e55d1d7f01)
(batch 8 9 12 0x12d16e5588dceca38a926d6f335fc042036755c3a6e210301bad3e6644d752021e2b7bad9c898b740537579d9830b796d0c4b6ceabcecab880a4c809e216536b7a7cce9a97096c4e2212987ac5411329485b8b739965572109da52b13689987996a8d7a1766396e55d0e42f1569114844865a971c690c3c9a93514345adcea25aa35ebc478911968650fe1e52e1fc5f11c5745ab642ab5c806f949dc418de6d56899a76b74d8ab23c8310aad5ebc499a430f748849439094328e5a991673352196d345b9d33b0b916e9ba383294f29ae68651d4f5189b74aae02a5))))
(branch 128
(batch 8 7 12 0x1734ed3f06a92152d367614b4d998bb1aabf2ac1adc62950674ade7f4f266295d235424d9225cc7558e915f3f0e9a2bad6ead0ab27655d143a56e63d355aa590d0c5a6362acbf1c6b79fa6a314a515a648a52d4c5212ad5b9352d49aab556eb41e8619228f4555bac819473f8fd0454e822de9a0c5b8cfc26d4a62d354625cb715a2d44fab59253420ceb3f5b856ced4d52b34156ebae862a64a298ead2dc9d932a5abc86872d)
(branch 116
(batch 8 7 11 0x11b83851addd74315a5282955abd759539f85f9122ae5dcd55aeb30a8d8b72e642a5a1aac0ab26d6f4d9d841a942b4e6ab16e9ba0a721215bb141578554e8290a949c8bb25e824f88b139a99cd6e0a5a0af4bf14a22c735bab556eba1c3c1668a1073f2734309708ba1baceb455b849d05292266f0a1923293b93b2773f47d4f4dadd4a4ed531d75717620d6f3f09725283a293975829452add5a839fc7c5585596eeb0755ba5ca2885a0a955a126972caeb5fd0c0a556a5d560855ca5c4cca0ab52ea551d3d7af1)
(batch 8 8 13 0x27e12e55cfde20b755cfcf127f2d51c7c70a421aae14865a2dcb52945a97f07a08bd0a3a6adc5ba7e5aaac48556a578d0caba669689c8bb27c9ca5e0f41a7909484abcb4b1a36999079c89f24e4341a18a6c84648894c95788814697ab84bce67f13063afc638be4855e974992112ebf75d0dc32d0992f494ade8653d4d25a90c1e2218e4cd3f5193e4cd3f4993fae9645f8ad27d9215a42afc96a7f1349af4536860a32ca3415d0a931271b2e69f2170d06dac5))))))
(branch 150
(branch 140
(branch 94
(branch 81
(batch 6 7 10 0x3c4413aae484a547d97e10288c4d2a15e812271141cfc42506888ad44de22e4ad70a5c2cf470bf20c5fae68f11a293f2c34b89c1c20e9a02acbf3a97c3348683b181e2755c92b4da5e168f31)
(batch 8 7 14 0x16111358e7e4fd77a5abc4f841d572ba3e2625e4c4c1a39cd1310689abd2abb01af67b1d1c57cfc5790938470a6311439af4b41aac1ed7e558794f95e668bf18e5796c8389b8c9d9093845acc68e2b698d1d639f8971579dd3498d1d291f698cfd9a10f630708e1426df4db989892b4d446c7470bf709af3304bb857e27c5f9614bccd9b3bb386b85b47d1c4fdc2a2ccdee42488b5e5e4ccb78adabcec25eda4d6ba31eb615e5b26a4ab24bb0e270ab6c25b56f5dc5bd7788ad4e1aacfe2693))
(branch 106
(branch 112
(batch 6 6 9 0x2fc5097219a89a84b9b8ce45593b5fc3c55e9a9f89dd9d5706d5fcfd26ad041a1d362c683558cd2dabf498a102cdb4adb8a254747)
(batch 8 6 13 0x64d2c998b7a581ed2b679dd546489d1b56f3f0b72e2b5418b751850d557e908c12fcab4ad1ca5a425554752eda2aabf1923068f354868aaf1562ce9564828e7e64a6ca12b56eeb08b5f956156954cc97a764c68ee31319f93f4c68ea33a95ab927e21d4203ac1ee3552ae50a4e7653451895aadc662cd0c183db25399d8b715ec92b6e33fad859e762dd07b2a6cb0adb3918e5b863844a756e9b6495b71a59454a45bcec5784ea24ad5b99a2b57371ab93f5c4313675c696979834d5719fa1d2908709b36b1c5fade7e296af136bf83ceeab13))
(branch 118
(batch 8 7 13 0x534aaa7e4fd610e649d3542cd28e15f715867e32cbf0a33aae431c59d06bf07551ae502950a5d84ea1ed2aa1a6c242e6e22ed55584b0973719fc4c2859a26d550c9aa9736199883d845caee265853907d07d5da845da54f74d167baa2259c50b36c35518e878af2a4a12d52e55d5d273b01d6c2a115e9d226b917e2bcb932a5eaa2ac932aeaa942328ab20572975ab841762cf612974d3aa846169a0712856e5c9eee21713aadcab32a76aa2745353b4993ebb2e4b1aad2a052d371b5b85dced26559956b31)
(batch 8 6 13 0x16e26271d1ee206f4d8b73d926638bf71cfc31d1a3aa6b559da52c91424842c9424ed555e192949d4aad155ae11d62adae11434865989b53644c4786b4bbac66a229b1d69899b711c6398e34b9364792fb694538eae255130fa19d2a9388ceca28d71d69588aad924bd3f2056728b5709d418a5a8e834f851cf29f21d3620ca3a1d56c114b0e649cec146813e9274db792105fa4ca39faaa81a2a5c5d95d4d8b4d9d579d84bcec41a274bb28b3da498d949f8831ee93b7db68e28e8317e93a69b5c2b5))))
(branch 128
(branch 112
(batch 7 6 11 0x20c0db7598a6c8709f1dd764dcbca3051d368724e62234811028775832c452ebf1323d8af12e41a96c222c5dcad57a0d0e1764bd865e51821c36a4d42c710625d3f49a057ec505095a8727c2d53625d5ac92283d90e51a84a3abc5191b4d93e4bad4b24c53f05f936756389332d55520caa10ca9b2aa58465a2abc50946536aabf09757b145f93f2fd2eb5408811f6378fb3b92e41936a92b54acd)
(branch 100
(batch 7 7 11 0xad17e9315a579cccb056a5c3ba94909ce124c4a56b82a6775b9cdd6991d62554a22d5a52e0e5fcec5d88f46d36282d75584c956eb11b4d88955b5d2a1c6eb5145693671cee5e0e3adcec71cc45794b4590ad4a294b4fd43b2840a249b1524da5420e3eada08952b426cb24a8e3550936384daa4a1ab5c73fb885fcccaa883a7ec29b0972aab74d9ccaa8a55689715a1027544adcd7b0a4c4bb8e76cd)
(batch 7 9 10 0xeb4c4399463148926cad6685158a7726c448831dd8a7b28a9989b51d5e42a505fa05d6a28bf989092e48488175a658a2a48119454ae41dcf253502c5668c518a872a462a8c40b354b4117e35c7d0fa52d545fcc53625ca32fd8b11)))
(branch 152
(branch 136
(branch 169
(batch 8 6 12 0xa32dcab61489afc31e18a9f18a24cab4ab1c1b56a32439aad2a9bc2dbe77670b522697498a59dc62a5d462e45ea1d5616e2d4b9156953ab553626c4b9ee44c9b5fa4d920eebd2dd760bbbba949b1562d57e2acbf5ea1c5297e0dad54dadd073f16a26e9621d670f25190e5eadce316e9b418d52f46aa6df629443a6c5a8d52d6e25e8f7c2a243a971b38d7c28c721d3695558498b52a506870a35ebac5b8ab265da10e13a8719cea956aa6d7f47)
(batch 8 7 12 0x44c718bf89dbc5b86a94a62b25c607338f228705ea1c2f6c225d36734aaaec76700aec74aaacaca0ca097aa3b189321c5dbec5e9765ba0cbbafc324bf2eedf3b18a5f8b926c4eafd6f5b89cfc3ac5ba6d7e2aca31aa1e57abf7186a97afb0b54492a5eaad5904db1d2643895314b52dc51af5060593297a890536385f10e8318e734da555767b1d1c4a9075e96e2d46aa1c26e8e955586a98a2ad5b5badf590bdb1df46a96a6296f715dc2ac5ba0eea8397e106d516eb54dd1d465655b12aaddf4c3dc42fd8e17e5ba0dab770b92fcbbac8bb314146bf3db54bdb8dbc136b764d9e274b))
(branch 118
(batch 7 9 11 0x14d04ad852e2949919ab74d8d755d4cb88bd41a8c2cb6f5157e0ea9d1929512a5dcecb8aca4aa642fc2eca39fa0c974a912bdb0c4c56d67a696712b7127f77b085f9568929a2fc4d6aa84448d52ac5da6542a514bb0889b557e2fd56953d8559776127f6551ccb21)
(batch 8 8 14 0xc50718dac5a0a944a94a2776117e9962b2416fa9dc4a98bbb7d9463afd320b9b3d2c2545b94a89b7aceb2d0c24d7eb3cec5fd1eea17e7d22450ede2870f528bfa3a569a12b630c94a98b530973252a2dcbb44c4ec2bd0bbb0921a689d254a929592294a31469f06d5093e48436d854abb02ecda9350afdc222651936c70a51cc2254b530974aa6d92ab14a195422949d99313448c9242a14dadc4c9420c94ad5536384c989afdaa51ca99c7671560b094d4a955d9472dd065054751d2cbf2ca106b79c84aa4cbf2dd920be20d4a955dc4d7af1)))
(branch 170
(branch 136
(batch 7 7 12 0xd52f44ba8e1ee7ea30d515e5192ebd7588b0f6bb5286aa6c1dd4abb9fc4c2e497b5d7a274af27ea325e2f4a5a7e654397e4fd4697708408c239af43b92f328654996352d06870ea328438e1bbcfceea3528b72fce31062dd1620dc6a503eadcbd418872dce13dcfe262965f94b3b2b255e7611e5dcf6bba5c4e0ec5)
(branch 120
(branch 94
(batch 7 6 10 0x2fd0710794d144eec2a51264e9451f54612a254f241d854aeb12e4e9465854ae11aa41ce22745ba5c3ea8e73130e64984bca68a2dc1f67293898b8d147d75887146930610c31349889a4cea977089320c9512641c4c25d4644d2a611e44994624c820e73b3cca54aad032a5d6e2548725c4a8751b50eab06543a8c9f5284bade72b9)
(batch 8 7 12 0x4ba26515d6a1204a68329cc1dce641913459e55aa511315a9da269722649c1d5e2745c5593aab5d62ec83ac33b4a54ac913e28e8724c815086524cc927c814e89309357946870c21c45f9d5924843a96526975692929b215849484b8de8b90ab54ae11c25289b0f2a55b97e41c4ebac4a87712707ac8752568aaf10e4097e4eb843b8791465b9dc386c26541a958a12a9310e49d14438c924e0f130a34989311f4baad925bbac4ca524ecf21299dab2870831336889a643cb2463d652a0db130998999642a50e22c875518935fb855ad5))
(batch 8 7 14 0x56899286eb628296a1ca58a4a55b210e32b652a15284ba64af2943a92152ab447ec238ca5873a1ca642c56494d0ca9711340d844c8ab27f591974d0bb528999fc4ec2a1768c913f89aec4bafc52b34324935091a50c6510e49afc9d1215789708357946ebb093b50cc75fa34e22fc5f9ec974c8990b36152b145f92651d0e2b21c459668cd649d45f9952e4a5210bbd2e521835de9655d77a1ca6425952ab5c309)))
(branch 176
(branch 98
(batch 7 11 13 0x1071aa648b73244baf63f4509f5eae41265b90ead6a89741d922b45792e20d471f5ebac64847dd6ad439411764990e28d2e41bad7a324bb41e76a50af14abb036ab6b252a1e3ee112e17a9729425ee2b707317e8d7594a2fc90b2c49b84909cd2ec994812ecb43ab44caecbd08f17a9717aa0a1ce62bc5ea1d06518c75da9426487a086ba0e524badc5d81654a4aa5d96c98fc242ec498498e69552b267711)
(batch 7 6 14 0x529022aca344c9f788d788af4d5276a1a3e1c2bb89bb41c4c1648b70c1b8c4e8a282c93845198228c87708ab12e559cc4a8b72ad0e8328e3e17651bec971c28389af54a03994697a2c7c20d6e1d74512ee149c4c3842ad92eb8f822d0e08645adce12bd262dd373f1925bbae26d506d3c8792250e277136391f126419171323eab6483f92e4188328d1e1dc87176577dc4c708a29ce831f5ea95e2ad))
(branch 182
(branch 98
(branch 136
(batch 5 5 9 0x24ca309f4b97f3b2b6ab89712ec92ae931ae2bcb7adaae8b17ebb9d97741cc90bd83aee9713)
(branch 120
(batch 8 6 12 0xbf2bd93290bf49946bd1579482e56e9715f070c756976a59d85fb2494a945f92ebd17a94adc146bd2de7235490a94bd56a1dd6354519ef3914a2fd2103ea5c775f965262244867e5943ab5c34308712ebd579414a54a28c8717652d472968751af5d620c20cbb52c845667220c5932d5a8770c7c2944b93b24e0e44abd922525c50ed508d45926c908b1b50ea50ae438de12e519bc3392e932c8932ecdae10da3e8f2bd56894a3413a51dc5121bc6d21d5ad516e57b24126591b55ae11264e8b724d5e2dc49ab52e51af67313)
(batch 7 8 11 0xe6eb286899c638d0ec118255d53898a10bf46b0687290a1ca64299089d0471c840eaa14bca55a1d60ea9739a8532c9172bd2a62ee8e2b34b51d53418a3142bb2a620c8b25c871be961bc939fab62617ec13ac2645fab5d62fc46845904eaad4bb242649f821eb65994ab52e264a9a82ad44a4e86e1)))
(batch 5 7 9 0x5fa8d7b11051d057a1cca378c7c25c102952b52e1e5d7415e89507921d5651a95e343))
(batch 7 6 11 0x126af324bd24251a9421d2e5fc445e992093578bd4ed4ac91aa648a325d7b397889cd6c24c8397e5ba2eb638eaf3b1465b9925dd2e23131aa15757c4d921464e527075e8ad090ced5b41528c92f61343)))))))
(branch 118
(branch 140
(branch 152
(batch 8 7 13 0xaacfc21cab90d1d070b54b8f75592f0f75592f4f2ab3f498a3aaa5ace53f2971b8385ba6cf70b74d9772f29a9795d9ca5cab29a31e5e2aa5552f2f9c92f2ae365844b97e4d5575d12e5f957559fa4cda26a1ab711d3659cd1c5f8875e93930b4d2ab61559ab4b043afd3a6a851a757a17a8755cfd076327657443d567e554aad84aaae4d5a5c4cb093f236e909325d71a788f24e7e18e930f61725b97e9d4d8c71429717e9d49d86cf3b10621d4610e5ba6c418eaa31367b4ed1eaa0bd7489d5f8bd17a5fa1edeb3d5446d774f0872f54621d214d85ea8c9d1726a93a9b5fd1ecb33)
(branch 166
(batch 7 6 10 0x12e55c2455c3c26d125c52e3a45c9c29555ce45c90950cd44d9094bcbc508d5669478488112ae11c3471ab4f111384cd8fd8e723367e830cd5a8cd9f88dd545894363242b1b5c5d8bf0ea97b1c265e2ec97adf3918e83c6c1ab215b8952c4254af6f63c3c97897b392f8d8ab25e7287897d55679fd8e76932721123ace46a972142d541cfd9a4fc255732f708255732f4d612a3)
(branch 154
(batch 7 7 10 0x58c58eab332af3b0a135c508836ba14e90836bce6de20dab4b16a5ca121c4a12c6aac2526898b93349344d5f5b0ab41863c242bd2a50b352625c8718e25d72418b93ab35095185fbdc2e6e29717e8715543b5428cbf438934b8bf7bd86273f)
(batch 8 8 12 0x1730946c5795a89c841c2bd42ac23844dae6cf07097d6c47c1dc22435b0bd74c1e77390a0c258e9993353cb19c35b9c85e8e163ccc31d4670ce67f5d25e4bc97d8e723a4a7b54b19715869ebd272e109312295b08a126dab3b9981aa8717a9d506262fc2fd5ebb1134b9675fa4c4392e59cc716ad55f8bf37a6e762d451996952f428d2ac770cce0e24c97a8d1309320e82a789325c2ed73418988f18e1aaad4b8cd19a3e8af2cb54c75fa4e7617263a8c2fd8e9370cce7f55))))
(branch 144
(batch 6 7 11 0xaf44c3053655b248d8a5106af35d5656d4f14a89d1451d094195a6b8d71830929686aba08ab29b4387ba42557631c4cd6ed54d84dc6d6a28c51992d55f8bf14a2fd0e6bd0c4a94a43a8d5731)
(batch 8 8 12 0x21e8756b042e6272f097a5d5a063a6c3a49539aad5b85193450b7b089b5c8ab25d5b55a0c7c52e9a14ae9b08a13a46d8d8ab1569b142aa84993695978d7a5c6c5d9371364864d2c43933555fcc44e45c851ae557411369cc3e3e46d4505d9464da949fa5d73552fe5e0b2a5106bd1652075536ae43a9725754a35cb1d157a89126950ab156b99f834a6c892f68a24c3dcdaab8d8bb06d55976b913e3692a2acd5aea6e96b528e2ee9613b09aaafe6311)))
(branch 154
(branch 94
(branch 140
(batch 8 7 12 0x44d1ebb20c3dd1e2e48343aac5f89156a4c6b8b1849395155e163094a89d27c78a8d722ec43a8c48c2410e8351b342455651ae428dd289abe7e7b0ab44ede9f85caae9613a3caaec613ee309fa5a8de217e871c69f122478915faac8984e9c57e93368274a3a2d1c21d473f051d9e7e5351114655ba68f632c63b8ab28d0e2ac9d6bd2d073115e15e9515e6ba268f15e835d871abcad55b044cc99a969fd8d5e0daad28a9da5409f35d2d73035588733499a7eb942546274bf16248ab52697)
(branch 136
(batch 8 6 13 0x28a58d4b1f1771315e3ee120bba2bc5d628afb0832ee3ea7bc54a95156d72fc20c935785fc4d091e25153f7d87ba34915fabcf627ea7abc97a7e89a4c2fd222534f84a8d2e1c625c83a2bc424c831ee7b89b24518a3d14a7cfd264fd6127ea5d3d06fb52b144f97e43cbf71825e9efb28a3ae3ef15193f1ae759463adc71f55ae425f5d4a8b513e2556a832b6a7913a98a39f8a324ec6971060db5358d724aaae8240e962c74f7d8e353c71d9d4b8789751c4bae4a3903a7a4422641cfd1baa94f4ed4b87a1d7f31)
(batch 6 6 10 0x4c4bf04bc7d462ec4c4f2a3176e9528e350d3b5143a54a4bd3d5ec504bbed0f5068643c8dd058a46dd2324a5c3c87a974f085314519563da55226494387afe6309)))
(branch 106
(batch 8 8 12 0x2baa2a341deab2957b1425464a6d562757f3121e648875f90f2fc12e9b4eb255629478a26af628aaafc7d8bfaaaac5554f55c3d731114631c3253b314d864aadd62aa255828311346b255e5c99a56c6426e4215b43a582ca8e8d09560d36322fca309b9f8ad71a664655e1f68cab5468703dd1d3f10e4b9039fd3e322962ca34ad0f656d3e42ab5c8b914b5ca1ca58b990d1ca597352c56d434bd5e42af1334388b26c93266a69eca6c868ebf9d85aa6d0f0b9a6c866301)
(batch 8 9 13 0xa578c845794b2912e759014443d926184590ee49a2c8424d7f3b0a19de42898499c57f2957961444b0a232952a3488893101444ca7b22729578af5fa745faaa89913a08eb1c6971c625e53559092180ab435d0f04bae4c77dab40da93aa81dd270f18e71a6662a125212ebf4c894a5c2664294a955a11b31ca096b3db8d32bf98b26122bc1d516498754bab45c87dae55e31c51ae44fb8d2e22c0ab4d50a4c4d89b27e06b919625c9f5c9570974fd3542e336ac632cd)))
(branch 162
(branch 102
(batch 8 8 13 0xb50a37d8cb16a9b102af708815b9921264dd04aa89370afc2fd264db26361719f88b146afa5b548d849936136b741d567e24cfb57849abe76c990c041574ba0ed59d8448a932ce499bac4cd733f2c49f859ec33f9db244a851e629344af68215e5bb54bd2c531058642d580cfe9a262934fc49837a6caf8f9679981bd373328c908bd25666939fd04509365697e3ac31cdf3f6482f52e2858f3f49cec588835189328c418a149946bf2f48fabd121cc988bd99a0c2f8de39a8e0f47708a12b45e8bd70d565319)
(branch 140
(batch 8 7 13 0x22c7317e972265fa4c578e6589829b9da0428e5fc44c99da542fc5fb850251c5c95e60ce45595e28cab11360abe73114a93329e44eaf392de9f975b3aaf3bbea3498939b2931106518ab3052ae1a384ae24b38bf469677ddf42c5134d97e15e972fcab4ac4676326529d2624c42e47db3cfe4253c2dd074b17dab87db5c867216e5f8a35ca042bc51ae67295095469424ecb0cfca35cc86034d070aaf39083907a3b86db334a89712651cfe42ad0af948b715e12f6770a4d5a147310935f8a34185195e83a5cce8e15e8312e5c95ea326260c4e72bd)
(branch 128
(batch 7 7 9 0xb52fc5ca544a89b2ae965544ecc57f1b07d9e2871e264a553626cad164136976493163a55562bc4c68ea6becf151c7c27eaf46841a6c22d72ab28c51abe9615a28e9aa51265190716e9b468a356abde321)
(batch 8 8 11 0xaf29b31146528a52bd1a28d39a6b148995629497106584be2cabd2629546ad17a17e57d5542227390a524d5e0bf49abd7b556285516449a0e0c2a517f0745828c873ea9425cbf49c1d5f5556ca4b692f4e5f617e4e546fb0a34a6da2bca35ebc45295ec9628bf41c97b844197e4b92183abc7d992a50fb27ebf4689fafd7ab9aa8b512e25c41d2d36c928eaaafc2ad8e5557e5a8bf25444c2ca4d7e62ca42c84ba6d2aab64a745a9f62d44aaacbfaaaf66311))))
(branch 140
(batch 7 8 11 0x1c23845bd3e433f1464859a28dc224dd72f146285d62e43d89549abc90add9a4854b12b4725e335076328e51d8f0327e556429325ea3a8dc3390e3578e35f8b1ce4459362e495558bf2ac5fa6caf3dc868e19a9b40c5fa42e35b93f2729fcbc4a9423ea7f2149cec7191b19a28e8324d7e2ad2b0f02acdb47c2ae339049a5cab19a839caf6c731)
(batch 7 8 10 0x4e50f1075485e9f55a164b7152e150d5456856b8428c8795ab7a1bad8b210bf878a51f6433110e668c72dc66d543356f4f3d8fb06dac8b94aaaca38f85f9b48785bc3cab2fe367b9885590f5bd3c43d6f3b1364ee1f5721e2feaa2fd421335fd550fa78c543c508a7a868eb3afe760a15cc3c508b73154af1989ee4301)))))))))
(branch 118
(branch 129
(branch 85
(branch 157
(batch 8 6 12 0x4dca59d25fd542feaa7485cacc74966c19ec3c2734fa084a94e7b93731648e94f460967552f22ce8a2b69a11ec1282b39e8c1af741aac241eab1596c615cc9b7cc66f1b14f18ead528c1da42ded3632b66e648b115c529666356744d044dd56232513d51c52cdd41568a587941494a3a8287cf69a056a951ae94942854387a82f5166136e95284b85943d7d5b3d608c998c84164f7a09415985cd068613256aceaa222bf2beb38bf3dc4894b67b48f72fe7f419294717f552cf4117e2ccccd9e83699e813767137574eafc7aa7a2157e445257bd06631d)
(branch 163
(branch 143
(batch 8 7 12 0x3a62a2c663371963f852ba4f541851a0d6f7705cba4fe384f53a441a8d6e3d51d4c6c65f098d66c64545bddd1a1d2b72e49ed8e1e48484ba441a9c7492156884ba4abababa9e512b7a09cc6084f878354a5cc4f27f1294866e3068252e623d5530e994a737b8793c3d64247531b1846bd531a597d8e18298d2c60d049096d61555159aad2e521ab4d9e96329b4b989e56e9b1292529ed3484cfd31a59293d61e5747a95b7515a7a921424f5bbb04aa909b0c544f6d7310b0cc6d651509b9cfe8287)
(batch 6 6 9 0x18558421f0b6ba0a97310c190921a19291671d9ec3c2ee98d2cf74d84dac42e3632b9725854384ba62a304586ef0913650a86f52c2b2cc64337))
(branch 175
(batch 7 7 11 0x7acf4638c7142c143c941674192c6c8e864a464b3f1724491d418bf484e649459ca51d384734989324273638182ad849eb352832517760864a24a55be83210f56a8ada0ca50f4322a7a8c9056c557f55848c192959060db579588c174c24928ad55452ba613410d67b85893f4574c463613960b8460bd4a0a964337)
(branch 169
(branch 77
(batch 6 6 10 0xc714ec1a0c94095989d34153c6c6a97e92a2a4953122a98add2737073a09411f8ad4750f6383cc752e213411c23067a45474a7aaac251da09371928ed040bcc6324874b989e56f1f)
(batch 8 7 12 0x24b371250449e54e7b8f748cc67e4966e831378f8928bf989ef3f18e7bc7c92a2a14ae93dcbf98cdd060890892b682978f91f0978fc266ecb125a59d27b8e90a38fadc98bdd4a83bb92c20d4e9b863c3c43d4e4dc63c3caea5928254ae7b8369fc7b53d063605fa9e7f552aa2b6825285cc54accfd4f4317e1ee8917f3fa0cc63b4f0a125432492ba6ef43a09317b93d3045092a830b731d06ad15a2e4528794bab431c41adcf289ba8baae5ef1d8f82b4f541d053d22b4387898c7c58e3f3d11f9891f84ba4455eabf1638fbde6e73))
(batch 7 8 11 0x2872123731056c24f5419214c4f52f9094c53f1ea1829f8ed726d27a7aa622b6124c67e8343c7c43e964c67e20c0f6e13d4709ea83a097c568569ea83a5a1e3e1c27a860d050f1fa1ca49e85fa095d17f319f8bf121569665f92ca097e871d)))))
(branch 91
(branch 77
(branch 144
(batch 7 6 10 0x11f4f68251e1f2924a1e4f51eaa1a0b54af89899c73a39093d652425313ccdc28b37afc6c44e6647d3124a98b265e0b5b0d347acdc6acf463cc68f4b2ae19361af8c9b3860b264a3a4bf43e7a2945868ec19b8c74de633b)
(branch 54
(batch 7 7 9 0x99d549dc74b083baaca443e533d23a4e5411432987c7c84884d5652424f58acdc4549d5a855e771d5fcc48f91b989291414c6771d5f93b14227e626697f552628896319b318ad1e6e47c9da7b1d266446a61d250d4e83251135ca7a52c304fa50d4e4a052dd6ab3b74ca61f85)
(branch 44
(batch 7 6 10 0x1112131f1134deda226d5b09419e8378f63aacc889c250a96ab29167a0a3e44541aac7444c97c74536829ba971fa993312e215555fc76773126e4263e11a44dab552269dcf447dea554b91eed589dde524dc8fd2c898aea96798fd4c8fcce621734147c2fe8299a7755167556773d13b5fcc63b71)
(batch 8 6 11 0x283371d33322a8487ac56831f11fa08b917f3baa9531673b9ec7426e5fd4e2a4dd4b0f247ce663d4d06276bf8ecc499888d565e3a44ceaaa1949551295f94797c566e23a948731e682a513752e52c11410f63aca542b31d27aa2a638f84bd37449534bd42752e4284ea64a3a9d11d17e6498ea64446497f1d9d996623a44f6224de2b2f2771d0a6cde129ca3a47464c26831f2669b879192635363e979131922757f1d9dcc48b5d))))
(branch 69
(batch 7 6 10 0x143059bd5aa9291394d2c899699e82cd5ad59095518259cf6533b11255494d2cca4ee4a44c89a5d5ac924a898ad978a190f2113fa18b998c748e941978c128256ace522ab2f98c4ed6445310b3568b31673d1735587ca436c942cdea4c5920cab356c84589255567e2e5559881649e6559c7676bf)
(batch 7 7 12 0xbf18e8323e9708523e971254c492a52f5bba0c96b326e1433f1cc32a5d7e23abf2d8425433743c495559f8851cc9d98afc275ea476624a4aac7494a3a909f55a4844257e7a9ab2950a5c761aa94c3c2c44266e4b49a5c2127d2125b49afd673b25e2b439a868632464a86be50c908734ed2f1da866e24d671b27620e6224a196aaa18994b242948b39ecee1e7b)))
(branch 79
(batch 7 7 10 0x21e7b46c8ea4a28474c566ecb05de97078da1e1727f9ba6c4d93148592262cb0a14d997219b88b11d5ca6e9b87d1c25a360b92599d364952105b5c8a9d3c2f24b70d8caf15658b3167211671b2369b91d454a95c9aa9b5a84bc248ed5460c94a59964dcc5932f)
(branch 73
(batch 8 6 11 0x56c6c46d6631d3737262494a9cc51315398c6c4a626975392514f314db2464aaa555318e8a7282aaa5e2644d3f4c50e0c74ccc498c7536bf19227aaaca61e41c9716b3724219b554f6530f5990714f3124250d217ac3d8e48459c2483894c1eab13107948f7276624c642226890589e498a75370792b2459859cf459a0f5594c3c2c5ea0e659568a0c941f52f559f955282f513a2764ac7599252af3d2235527a1752cac5ea0e65956d060e2d431d320fa991c53b5598c757f3b)
(batch 7 8 11 0x32c9884acc55589a9c52e4a29e629b1962e48ad55314d86aa6ccb568b9485091ea84a268b5f91323e60c24898c1226ad94d541ed3626e27251965f8654d847e969b129a5a9c53afcef31649293244f6424c525649252aa87ca60ebf08d90794d5460a0f254c59227aaaca61e4c498921609293560f252530f5fa6e7687)))))
(branch 137
(branch 91
(branch 93
(batch 7 7 10 0x14a8d1ecb4ac26d2aeafaee5796a8452c3bd7d430915a9ec3c4d92f57e3214b5f5093b13f9dad42e24f2e353af89fd7e76a17a84dbd4196422b8de504eead1413b92d4ecf6a124a4d9412767b50b061f1b)
(branch 77
(batch 7 6 11 0x4852d1192fe3af72aa8e9924ee1f1b07b836b86a729a592d2fc94a62c9a286f23a9722259a62bf25a8ca624a5194c4b2c91532b6f53a65a8ca530f9da748e8759683dcca3acc57e4cc1c3538fa6741060d4d41aaca44f4da56d1f7a9292328e914a0a5259133a792d4a5826daacee1eb914b15a2c9434117f3b90a5a4c4c947496a6698dc464cedfa099d045e6af3b98c75eed5)
(batch 7 7 11 0xf69d1333dae4294a1142a96aa0c999315f8bf45c7494972d70d54191d4b87b2bf1b0d63d86b1ee534b0de1ee973b0751ac8baa93b8ea5c57c7bca696838c85724c498f7519ec2433b1c32f0d53eca55a2764f3de3a8b5f91b27b2923e45a374103eae52e3551b4988fd2ca7c6cf61aa931aa90a535b45cee1eb3)))
(branch 151
(batch 7 6 11 0xc128a11b9ab0612c917a6ba8c5e84bccd7259a3a1c22392eb9236b36b92902ca5c674dae57e102bf649ec8e9ae1298cb5c2d92947516975982db5d7a5a90946d9227e8b14ec927e8893f276631d5fa4c05f6bdcd61328e13b87729d9211ab91665c8d74a4e1509be324a4e112a2a42b8cea129d1ab95f8a1464568a55097e2fc94a84a53b9196bc2526bb)
(batch 7 7 12 0x1073050f11b83b249992987afc2d50f53898a9c37a1f07648abbdc4c6ff075f8d720eb513f8ca5a1eb2d23a94c659a9708b4b89d6b91b83c3c2b53f43e0ebf5984b54287b5c23c4c54123d6a50c6cce25aa0d7cbfd3c5695550ca61e15f55e52575fc1d7693)))
(branch 141
(branch 85
(branch 132
(branch 169
(batch 6 6 10 0x10f0a1aad047a832acc4555b2727f35aaa62b1155939ae2245b9ae9b98d2c8fa6a1e41cd768531cd798ba41b52a2953ba08c12ce1e25442d044292a4486f59c3dae22444a956f3d)
(batch 8 7 12 0x27a9891d9ba6c35cd6b3090cfc63cc456992294736596e1bc4a9126b11d27a6d8f37498c726212ac75295c3254e5b92c4a9125babc3d4ad588989d265224ada0a1ca2b0a9889f31c56a9e6a23ae93d55e63011d82ad9a9354a8f511d5054a21ca760ab64273a1d7c0c1aaa3f3d938c2cf4a0d666e49caacfcb4a7f4f26232c4ab1d4b3749887dfd4f0a5538b2cc498a25275f2cab49735c6ab2715fbc98db9935b7b064770b37a187492a0ff1f56874d54ad8c97f53e1ec72aa1859ea44ae0654f4ae910912bab4568568ca5748d55625153d27b558ecdd673b))
(batch 7 7 10 0x4fa6e6223b379d919196e90cbafcc5260b12634148a3a1cc9b4fd7d665044768235e5b3d1725288f25a89368489af4113e6bcb52b31a9c44286c19a8588a795faaac5673b8c8c118eb30b36387b2cdaf539c8acabf432ce430f))
(batch 8 7 12 0x1330c98493383cec183090c707a9a7c22a795542455583cee322ab3721c1f495494afd56770764814a8712152cdd430912507f58d559224a2c6ab3b50c1d5a3dc338a11192c92b5504ad06c657ea73137c1d6a9312f15b9784dcbebe9309b242a15b8a58959ed4cf6c98488f26e0e1d29e9cc4d82e295284af4f03d6865747d7e0f3b13d52892a84d726d62073a7abf4390ade1ebb17605d9f69b096b89bc24529552b89121ebb83ced261ae5366f091254d61f534f835e5e90c248ca4a90c3d6e3dc5790f2fe6f9ec1c4f49b7b8f723a26e6307a9a7d6ab3))
(branch 101
(branch 157
(branch 131
(batch 7 6 11 0x4951924f410b15f8ad2fc408b250abc4eaaab18cccc2ed4228b1d1432d5a8515625699e6e2b458b245889e9ef414c56b1d16a56848b1d63193788c8f78ead48cab52e1435512e398a14ec645093b2524a8c9092125994ab48ca4e0a1a0a6e5a4652949e12bb0b52b6c6a993d49531ab858c968a26288cb41655b09aac757e93)
(batch 7 7 11 0x2c4162b3b1aac4989355c9c4b91914ba994b4a931614614ae95b1963256331f558870f647ca2a3aa0d8ce6ab17e4c56a937bc44474ad4b84bab5924dc43a5c43b244492a5555a2ab638c81cf0ab0d05ee25d43161bdd4c4f4ae4f63b639baae3e1925fa1c5285db1c875fa4cad8adc653d08749d551fb181fd5a2b4af55a993d0952b90e21d8355a1aae4f09))
(batch 6 7 10 0x27cbf0b1b09310bf5095a244af4ad064eab30a255924dcd727a4f6ae12ad796a6e7312b275589f0a55ca1c49b244a526bf97c242329f7e8262c94de4a1733125a2e663378cd1e0f33))
(batch 5 8 8 0x2bc57c645c919639472dc9e8b731cf73b968b960c3c5ca1e13674b1c8c93f2bafe7707)))))
(branch 112
(branch 151
(branch 61
(branch 125
(batch 7 7 12 0x5c8a35f96653c44938b39f83aae65a4fe6719324d714e2aa56e7260e67351671b8c9254643dd671b80b345395d928d7968bf226a714e4d546d7849451934b4fca793f0cb39aa9923249fd557a46d7f350972b69faa89f28daf2d16635e5a2ef55a2a723c53932451b5e7f3d8885868b2517e585672d05357f4592a5499a8a54cbad865a53d1f29f4518314777968a72ce3f614ecd602c5)
(batch 8 7 14 0x15b96c046492e59c2413a96ae44653a2946295352db56796a5cbf11d4b4bf62aee03331192fc8c8bb2dcbfa2896c55733312d5fd4e02eb26612da9c057e0bf17f2d62c0576454f50a2bdd9a7ac048e89ea5b272de02bf59c6c5e98a31462a742ed7b196b8c511b62cd44d94e94c942fca75e89d4a8b72ed8b3d648f113d78a52bf0f151967390b94a57f1d7ac4c4059a222a762853937551735b94553b163b03))
(branch 91
(batch 7 7 10 0x8c8731be0225af50db1516b8e95b19a9b80afd671b2322ce7a4cca99cc2a4ad3157eb380bac4945dc5632102bb968c54f4205d7256484b4d6970b99c825d6e5a5fa2c4b88eafd16a307d8aa5a4553f8e93f0db5b0da78a5e729b7ac4c23e9b7a8eb26e2a27d1d1d6a313a297312971f8d91f4447ac844fa021bc633ec566e2b5016aa6d6a15556c74129aac755a25c8962a2c2024855b558ea6d9303)
(branch 79
(branch 125
(batch 8 7 14 0x13d16152cb6031b11b9e8c94b4a2c84294c99ec6d8a2cca518264ab4bd0a55194759cdc0a564ab43ad92bd39d4e4b09166079236da96ae44a90125b473c94eb36a93509daa8a29cd923051b6d0a30fab34bcb4518b559a6b3d628598e74706b2ccf22aa9762833acceb4acd459ac256eaa51c399475b62cb41d753a3c9414e6292b533989712e1ddd6955185a9f454d3b28eeb33861ea68dbacc6790b53e92a04919ea63193b54cae7d2ba953c9cd673d5ec44304eb1d6a30fa4b502b35a896a8c968aacb5728dacd7a25a99899cd41e66b2d5ca8c0f32d4b9272b8671cd4e2da5364e79a3acdab19)
(batch 7 7 10 0x5c840cb5095089d4259278b2c5c91d2ab194e8b4d14a19676154e5aeb133659535d87a95366c048c9ae9bc544dc8aa7a9525a8ca6e818093d283017bad5671b080a968aa6a6a26cb187f5cb2e2a2221add6a32224de7625dd68dacc2e4d58aa36446969ba6d6a48422d8b110ebaac759303))
(batch 8 8 12 0x8482062b5380a849a91b80a12ad2260b927a5698e7f130a789afdf6326068b0eb47c1e64a2da9c54e363173f3ae33337d8c10f12849763ce418e78cfd3392b26263ec80b26069b0975689d2b447d2ea5808f107f56afc3ad5afb3189ac051122a4057ea1097809924b5f6a51252a652cb48fcd60223f4354e12ad398c981b2c8886ac85154d85cc648abc47a92d8a95a9b8993340d96404809093c55a7f09b15240c056a78d1dd64642d4d58cce48cab44d6330117a4a49d6286aae417d72bd112c5888929aa898cd1c18d6a253091e33512d5c9e32162b5df6a3))))
(branch 157
(branch 73
(branch 137
(branch 142
(batch 7 7 12 0x4b4bf18a6388dad42a49d9c97e0288828b4bce6cef559da43dc8ca5ece17a4ec64bfab8b509ebfaf97f57c2f45e93b652ca594fab53171a29c5a6aab689dbaca71f5787cc44c5556496f8c8b725c2cb394b859ac57ec77a8bf4942d5365bd7f317bcfc8791618e6f04657a62d5e5255d8e9718a2f6aaa995553d8f0f81818a5695efebf53c15a4f5fd7e3707)
(branch 122
(batch 6 7 10 0xa0a5ca725296adc4fe3241ca0acc3e91a4ea5a979cb1c2367e22c4a6370756afc8395b4852d63c3c29446d7e5be5ab30adaccde2cc1f566575fcfd8ebb)
(batch 8 5 12 0x324bf13f7db1464a1e5a6ab0912e43ca16391b4e4b7a72b1272b0cfd7a2673f31dab1903c58a6ac86be1e2c56b90919235ebf317b89723284da4325ef31ab878ab478a5cc926646636bf83cf46a8b53566235d8a1ee294754bab45b8bf2dd5ad51aec5788b34f44bac2aaab42ccad2752e4a56e5948d63b16124d4236aa0d759a745995a97b2af4b518e5bb56332d1f626635edefb989611555f95f64d94f71654cc9cdbd4e2b4bd6bbee7e0f19fa36639bcaf8ada9a66ab8ad117559fafe0f25)))
(branch 125
(batch 8 6 11 0x98afe52536422fe5b0f0bf9689e93d9bb164215b6102bab567550bfa18bfb0b142955a4a8b5cdd9a5ac2955baed858b3d93827d7b6f2deb33acb393fb9c9e4b0917e0a59ecb4a2c957a089a2a5b3d25498afdaa4b4952fc4f51a2249bd6c9bcf53f2162c4459dd62fe7e27e5392ebf5a8794fc2b67ea725daa4cc4cd3f2ba4ebf206065aada425d7e2c4d592cfe67672665ad5b5364f3d5e836c9c4aa6a9d15e9fa8e29caf49e834513f0b645ace8e207473392e22c25e673f53b559b19)
(branch 129
(batch 8 6 12 0xc543c9a866c068218a58e7b1127b09141a68b33dccda28d59ec066f1b06bcf68250d318796d4c4f5147599af3d9bc84598f741d367a85bb355a27a4f57a8918ef516ead558a1b34c516b3113656d55923155519a90d0c3e93631e422249b66cc61f1d06731daa2eb3111a4a8fb4d13a3eacc4b8d61b5361e47d2ac1e4969759b5426ad73589759af5622ea7916615b672ce9ad59083ca6c4b93a274f2b30a735cd6244b50fa9726a5a9aa7959af67a2dc5894e6b18e0279f56a6d5ba6caba8e129a2a6b694f6be11e3ccd5450f33d9bacd9b19)
(branch 141
(branch 131
(batch 7 6 12 0x5353d4743d69a1676b9ea3b69080a86e745125ac88da28b39ed8c8c9314a5ea3c64a8ed7c1eab111958a7aad659191e35908ee4ec73d599bc7a91d3d5630f101a6a3a16a569be7a21e80d3459942afac6406a72518a6a8575e9921aab380cf4378ae63c2bd4e7b1d3c97f57c2b71e5140fead59dd6ff5394822d5a8e9bc8095a4951d4895e7ebf)
(batch 7 7 12 0x4664a3167b090b353d3f5fc0426e9e98c3c0abc2cf519849250cb2cc57b9b340b2792ad673d2fe0327125466124e5211eb434645969ebfcc61ec708ccd5252d2a69912f33523b85b1cf6121317ad64b4af60b1335962257e5709b314f2b7b7d361e4947596745534988a69e566bf12759b3458f0a506f73d80cdc29602474a7c0662f7))
(batch 8 7 12 0x599554dd3d758cb2cc12a2cad67a29cb366bae3212d55c0537464bf889552b4c90aaa4aad2baacbf84c9c8c864cde4a475622d45aacc5c48ead5673714e475665158a979e9093d4789922a67a58d6232406faa9652af15682aa57a991684ab57f2515258816612ad5fc75970723231e5a2b449eaa8cb344a53731d9b2d02c99a83d555a3358b1d1070b22558f1903eb1c9dbacc5620fac741c1f58f3112ead5f86b83c94a8d63dd46b98f2d4c642f565890cdc96c044b51d5691d83d5483cc46aa4266c65d70f)))))
(branch 85
(branch 129
(batch 8 7 14 0x12a9ec444f8ad9e8fb12a6b0f242a9c4b87b48acc4b82a9e44fa14912ba3d63191ee9e8a2cdd5540494cf6229084b8974f9ac4de7a12a27d661e53d3051f3731e6a284b35b95c26d821e48b24255e7a7359845acc8f136225664a89547d34db478cb54263378d9350da46d344b9475358e9514e3789d2b66a0f2b3a3ac63206d9eb0498c3c2cd4360ab642f50a1d05ea10af59895713ac729c4d88f22d67478c8f516b319084d6d2970275669b3cadc2256e11e26b6f354f2b31ae32bd9e9411ea5c9ac26dab3d4c5ef1d)
(branch 89
(batch 8 6 15 0x4767a17e3c95d471473ca7c6067a8cc764a892320a7374664a955e83f88f1fe4b3725cb717e4951d09f3188f2b8de504e64d4fe26a7f8ecf66f1b11e378378bd2ba54bf398b12fcff2756c243d4d5a585688cbd53acb9383d63e515254b64e9bd2c3566f3d07f6a89b9fd5abf8dc043f8e64fcd54b9631013fa7ed5a3817a9f96c440e76f163632b856cf42c6c7255ec266e0e6163633f82248f56cf4a385fa248fb1c957b0909f5a88f1bc63e8e27ece735e84f4e7476ac664efb)
(branch 57
(batch 8 7 12 0x17f1d101b38bfaac45090f780875c76131f23e15980dcd3d2029ec7c4f60343938929356167a4f63b0927a5fc066e47c6acc426d4a4dd419893147ea7017bc6c23ead9a9317a8ad03ca5eb6f5908f512d75d549aa5a3ae3a7ad0c6a97b315fc3c26c53a548484f324bf4487f2fdd62a70960ab64a0f792a1e27e5b1109508993ab67a24456a245cebab194775a564b0909529e7a24a895fc657a0a5a6bdc29cbfa3c644a9017b8b9256731123e2c7475fc3daafb)
(batch 8 7 15 0x47c07947cf64e9bc6c23a891474dd1f255e84bc744b9c44591e6d56c2447e6a7a8a75f88ecc4f590c3c3de3e47cb727ad72de8fbde360955ecf4192955ec945564e7d82dd0a3fa7f258fab61224f0124b1f14b8fa373d17abf2de1aebd202d58fa549898f5ce3e35464cf5f6f78887ac7c5f8eb17e7f569eb558791f26e3ae7b1b08ea24758accdd2d44c957a4d44ddd64bc744dcb77592e71057559929699acdd272b83ae4afba39418f9b55b0917e4b51d4055a09528e8f98ac4bf263217ac3e8663))))
(branch 79
(branch 129
(batch 8 6 12 0x26e9f4b1ef5f212336024c5ea33480ad56737059a9b4f4dd8a9893726cfb9e8b90d760cdca19370f7ac8425c8f5894b4f4f24f52a13a90b05ea14d3ca6c13d3ca5eae26aa69ae6e2dc304b64f54d3c935534d737b78b514b9a94b4869a0962daf49d9e9e68eb36a86b06a9f5315ba6ca2847961534f337067354f247d1e6a1f40ae8f6a9e67ab366c643ac3368e35acd6a334f71ac9b649431ac55e32b34b8ad17258a2c66a6e1f1d)
(branch 89
(batch 7 6 12 0x12a6688c88166cb56b01424336121254f697271aa668cd4f56b3780c6c88a7a035a0437a3e96b51623c8a3b2d2af192a3a4dd4b297270952056aa719b478c94b0df3d8dc1c2b6ad5843c92a62cf64e18a1e5475ecde4a1853cd8c30b6356d7b2d48622534a71ab5b12d0d54a847af4d53cd36963c4d59ed1e32fb)
(batch 7 6 9 0x1cebe4f54b93c6c96a3a7a898c744d91ef558c3c6696719b19838b3a0e6b0ad87d0cc64b51b42429e868cc3c8e8cd87c1ce6eb0788ad64c9d0723a2355a13a797ac3cc646c3c64a0decd8cc1c788b1338aac664e83c3e66cb06a997199992d484628bd92c2453a7a4a9ef111d719318938c52f64b091ee9ec444955a62c849e9471aa4d5d76799c64e6fb)))
(branch 129
(batch 7 7 9 0x133079a1a9c7b0b17a86ac652eb30f503cd0e4289c761e4642758a55466d0c4bc4d5b1d64a2c4de022cca2ac4a29ee32484f72529087d8cac5ea4848da43370fa2742dcfd4d5093d4bc65aa4c433632aaa62c92ae4c6ce44e7e7ba5c89897aa8b52269d1575beea27512cd98c3e3a9b)
(batch 8 7 12 0xa52969b296b994b4dcfcc657ce71b2422b44dbd5630f137319373983565a2fe3a8b2aa15a5fa2e86630a75f82fe132d18a5689729d7f1da19ce1eeb047456923255fc241224db353d5fc0636b30c5236295e28913f46d2d7aa84f62b4649e2c515af5458489394ea5af513a48916f112956d224b516bf12d628225e3210ada0ce456d5b2d475ea97599092325acb44649fabf1b378cd5f9e3251425fb5498816af192cfcb381be3eaeafcc5ef1d23e5d83697d42112f13791f08b9095396d6e1e075b39acb14752e2b70f1ef1d5fbd53713)))))
(branch 163
(branch 129
(branch 85
(batch 8 6 15 0x111060d2e1e27420c8725696572fc648893d908297354f4f24587905f41cf53ab30b326c10e6da5a3e6a9e82b90f35484908b25e9124693b3d41b0451a7a4f4ae1b42c2b6cd4daad43cfe32d527a13a56b044e9664dc4eb55834b3de324f459ab4282a59e843d0d5ac19092124253696ba9312cd3b1f94bd47a8b5256323d45892b192864866e2d4958cd74da1727a841d9e33294690f09120ecf195e8d55042561226c5291a6aa0d82446c7379ec54988f7568792aa5ac5edd6633fa08bdcf4a2d9c9ed8c224b39bca723c2dcde4f516b3b18f74dcfe324649cad23d49bbacc42e4adaa8b598c861f1d)
(batch 8 7 11 0x197371362f4cd98c3c4d99215b353561e15d8799acb2ba9e99a9b9bc849e8cb5ac5ed2c65c544d89d2b596c114d66826cf34da5ace6b1915a4d8f7136cd64a3226c98baccb87c74107195991d2524854b98c3d164f464c849ba1f1515a116ad6493187c75d64c4b5232d51313362a285ea45436c65ab291aa55490cc5928c91f19a90cc61f1d4dadc59992252b7878aa8b598c75191195563a9482a59b2923ac798c3c354f506d58c569a27ad588cdd3613d56c744c63ac90c59484dca6630f24226cb1ace2b3775856af49eb149fa662cdaa0a7b5cfcb366c65f693))
(branch 125
(branch 136
(batch 7 7 13 0x58c9ed4c5c8f721d372d07920c87087a5a792fd124252a739288917f0f46af49c963968b1a0c2257a4a9cc4aa7b394fe3e079262735ea54bf87b54a287bd4e5a24a9517a98afe1e9304dace96079bbcf484af6c628c2cd46c51660a5ddea6b1cf49ea4a893c8b351af65a16a5ec9431420ec6a9af64a2f65a8726a314b5304558e6bd92a561e9f)
(batch 7 7 10 0x5597e3166a2243991616b3149afc22d0ead92963156eb12556d2c6aafe030f17e9393d1462cd7e9eb16522b4a58bdb18eb52c2f53f63c0cdc5e95a2cc6d57449af5622b4930b262855a94eb5ea1ea72992c2499899c957a10645acc2b4da4ccb35ea4daa09faaec6498cadfe666d079b1ace6b19))
(branch 117
(batch 8 7 12 0x4b45a97e2fe5b1115a555269e97e2fd571d25a8ec7c4764b0924a3c5310bd2fe4a2f4bf98aaec62ac55855afe5b0113e558cd27cab14e55afce619a9f19ab710e3345f99a7d5b98d3725a98a9afd210c52b6425fa2c1cc6aa0d1d56a7c425212431d56884a5492ab4988849cc8b56c757eaba185bb1466a5a9bc0466814d566aa1c789aa67b38438c553d9c4a99a9ba9c948e99a4dcc5270f262928a9c3e3a0d598c3c6a898c3cb35e8599bc9ea433743d8b2919254d219b865cc52187c752707)
(batch 7 7 12 0xab47c7a8294952b89d6390d063d4234952bafce60f25589d15d06f54f9014845f9eb3129e5fc5412158bd62a334b12fe631d49c3c969822fc9b8951e5724c458c55e23343c93ab1252b18e6bf08ecc515294aec7098bd47ac55626749c3c408f554c1d9733))))
(branch 169
(branch 91
(branch 142
(batch 8 7 12 0x43c334bfa1bac5693f4d93113620def1f55875937011334fd3731262f76484dd054387c0c7892550e1e10156a4c9b136c943d9a2acb316698a6c598b3a7a8640662935f85f956a7acdee4444983ad8a2fc56aad66910ca2b4b32ca4c59a6c26d7e0f639af439b555689b7d067b1b1262e45fbd53d4c47bce449c6cf64fc9c9665567e98a4ca0a5a9fc7d3643c87a4dd608e41bc4314ad24a89a09159cc3d7713)
(batch 8 6 11 0x52e4a3167ac98dc249e8aaa36ab7a85593933537378ac0c2b46295aa115a3ad8a9e8eb52e4ac98493d7889b56c498f641aec4da3646d2d5d9552ce9626caad2c52aed06f1054cb6aabf7ac4c3ae5a226c58a90922715aa8335371b22a608c145577131425f8cd4dbae4b0f0a5cc44dcde064e45997f2d296166f796cc4599362cde2136629674f96cf636041d2d6a315920f6c578cf4628598a3629edee5dcb62711))
(branch 79
(batch 8 7 11 0x49c4b6024de071509b3ca0617a5654b257d94313656c046692a4d8389cc5a992953355b2575c3cada1e6ba4e7bc6c819078d8658ab75c0507267035183f90aad157031035597675c3c3e9e23acbb87a4d6226ccb24aa1a068392587bac8399287c6d9a0b52ad671b7bc742960935ecf42cd8a089b8cf57af796bee6e43d2d10f83d9c2f52d9285ec960f4b93887ce459cb54f25a49e962cc44aac6abedef3125a35df616a5e98afb7bcf63711)
(branch 141
(batch 8 7 11 0x1011258492d80d2cbf0bf23e9b23a15e02b33d92514387bd4509ea4050f4a84a5eb4f5f95d263d5012c435602bf3fb1c1ea9693e3e3d47aabc4a966573d93d39836aec8090f7a9013d6625be4a1354457afb9e95d1ed723a0b5968b58ecc4475124acf62217ed51662fc8f98c7602f71aa8a90f294bd0a55e90936ab64a2b4d77a8a121292b24d70931265e55964c9612ad0f5a18bd1750e23ecdb59bbab64b0f9a90f12a8a88a89b36ad65b0122a5e8d716b0196cc44a8b56bcf62287)
(batch 7 7 11 0x10908727a7384c7c5385fcb62a2fe3a17e1265fc755b5525b010a74a89b17984ab50e2857f2587bac2c69c96396cf496bde223dc92a7a4c5014f5ee3dc879fc442c65396343af64b098f84063f3517f2d0c14d9092c44d612875697f2587bec9b84e66f150adaac3e5204eb1eaaf518e60a1e55487a1cf78090143e2b358f8a7262f713d59c5cbde831f43e3b03))))
(branch 175
(branch 85
(branch 141
(batch 8 6 14 0x4d4a0afc8e8fb9abdc224d64848eafe6e15b2111d56afd6f430c94a9962b456ac51e44498c75012021663b154fd7e4c487a942626d2b8bd25afc8a89e17abf284966b26d8e2d4ad1aa5e95a4c5438eafd6e3ec96a6294d3c295427a95a454bf3d4ad9ad0d0e3eca52222fe3b317ba4c10e7bab6522966b3ecc73de6a3dc50c569e2dc569ea2b4f59aa1e86454464f54553e6484dbdd5b359bc0c909f627e228e8488e6bf8087ac744dc058e3d4ad0ad90c7456c056e494f54744957a22c7356afc2b53604ac666abd39a7deeb3)
(batch 8 6 13 0x14639992608d71599ed8d7b251aa51484a7f3d92c441ab014541aaa580a2a830c192a42ad0e62948f6b8909cd2ef5090ab5d71da1c3c4644d860a6e433d27b159b93d2aa87bd450e6ead08fb79771925694b35a1c56966f79f84893d4e92a47942570b37b82f4d53cacc5f6ae8f9ed8e6f199a9152e53d1374fd7a43dab190933de324dd3f6aab43de72f59487a95b212aa163832dc94d9c2dd66f78c82cadcbd9ecfe3b03))
(branch 137
(batch 8 7 12 0x1ab3f02ed8b653567e26cbba5cb45c9e26acf4b0a4a8a85d487d7663251ea616c32da5860c245fc546285cd84adb29ab2d2aa28576f5a19214b4968d590d0c529ea6a88718a52a0c3c58a8b2323c58a7b6bd2e7a4b42e4a187b542865a2967ac518acd09ec258a214975caf41bc509dc835d8f145862a2d2e59ab456850aee5af5a0ca4169bdca4b5c54315671b02cde37b90cf69e26c6284dae6aa9ec545d85a9ab414dcc44dbae664c478c542cd3149c6c112f18aaec35916eba189b0934d97ed504f49ed524d36758ad5dbc498c6e7f1d)
(batch 7 7 13 0x1430b187ccc4c5361d643d1d4dccc19aad2fe3a5dd0ce624b0924a98c3c75a8621f2162937494275e2649211ee6d5acc5365fc746a96a5f8bf8c8792d66262c452640426e98c757f1159c6c8ca7e9e84853d6aa6e6e1153d537374f4515554d966136cd8a94b46dea554a5c3dab199489e8d72cc59bac499ee9b8ccfc4f4aaacf194dccc4fd92126c98d84b946c5266ad75d0e3b03)))
(batch 8 8 15 0x133062cf6131b1d699c3c6a864b161229f0f8a8116ad9084ebc697550975689752d3b397ac4c9e9ea2862f46d8fa1d5a64a1e194b3166ad1334fd7b153d403caf5074b4ceaa4cd4b87b56330316fa190f3ae664fc1ad265991503c4ab448f33d35acc4c5362fe022ac794267a93a6cdc4c55631531878449eeab27abf59d3e3659d5521f4303c6e3395053699d5c55d155a6824851b9e90f1267ba5e734f8989eaac5c89775ccc22caba082e56f98a2c2ad4eeb87d0c558b93d6623555d1666f11f1d9669710a568eb5384eb5566ab8ccfe071d))))))
(branch 136
(branch 91
(branch 137
(branch 157
(batch 7 6 11 0xbb1925da2c988c98f88fbc48fb25aa9b176598f10bd44889274d5538369315ea758ac93d8f109e89d3d899275135f62b25164716a122b31f464a242b7559cae5fa07d5eacc59e068f9ee9b23e5eae63a4f4474d6b320635b8d8a970931668b1ed8a6a84b9f481cc47b07d499164db54498b6d155545b15922af3d27e117571175f98bde3abf)
(branch 175
(batch 8 6 11 0x2fc2258a3153a225194c4fac913f5158a56d3faa93f8c95b52cbf98bf4a084e97ac917abba289b2ee7e13a5eb26972525e9889b24a9891b236bf3c6ab659fc7456dae5da363ad1ba2862c7462d6c4d841a24a562aee9e2ecf71366b9775b9f89b06b1e27b20d8abba5cb41e264ca68a3251d2ee4235c32662931e2bb978c91ae8ebc47ba6cbb9f9211366b9772d1926b9773fad85c92d44af4d52d5d626c78aee973d)
(batch 8 8 12 0x6aa6c5ea7f2511b3d8835db1449449cf55b9fafc7e8e93163a2ec539ec62a3e9fa0c75a5c75a36bf5ed04236c59c8bd16a6a8b53563e891768db167a92bc494a3e989317e862ca41eed54189b648b55dcc4648f15dc7e7a2fcc90eb64af64b4b1aea5a3624c21d6d367583d926c508e8926c3169e9fa0d772d0c52b6bd3d8c1cfd5b458fd18ac909b2e4789735b7e98b391d65ec752e0eb3daf426daa628eb5e89fd6dfb552629e9572cb3faa8eb5ec757f2f)))
(branch 129
(branch 157
(branch 77
(batch 6 7 9 0x26f211ae6d13d8781b4e62fcc67d0975fcc56b1d12f80a7a13a51cc2dbd4a792ae622349d172792c632fd11db48a3c65559f9374f47ba7e6497f250bf9fc64fa2c44049ec74f2ab2fd66d5)
(batch 8 6 11 0x2348ca1ca723abf14e5fa2c53831592a72fd1646455a24262898eafd263b145476ce1ceaa1d72526ed531592058d9daab93152e10ebd29421eaa47662b923a3f51d98a2556554d531459d123ace60c52d8c531d9d2f1d5fb8c988aabf4aab56322f4458f639a942254a2253e49b567a18a6acf45e85ecf5aa06d5cb5563194b8225222e444a9492a44f6bd0939ec745290108b15c2b9667a7311d14a599ea24f2d5558c535416c73b38d549c757eb3))
(batch 8 7 12 0xb314e1b537254c48c89b2521e4b38ebae7a3ac4f5377b08326dfb4b98d1c466bf1b094d2e7a3ac6aa6c3ae96c909b75afc2257a29c74a6dd617e7ba6c5fd4e3aab9288e841a257aab52c758875585297a294bd43aad062744757efd27a4e8bf8e8dab54dd4e6214b98bf475b54b7a7a26dee26e8f1d8ccfca39c611b1b28e8b1162f9311671539aad722ac448bf5ec545f91b39b161246dae1b458a4235e7a4c56b1511ad51ae5ed4b17f5398bf537371254f531475362ab1d17a629c7313ac1d67d4764a98a6d921d72517b3109b2f6622d471af5d7551164d89d75c0405f49a6cebaac757f2f))
(branch 141
(branch 89
(batch 6 7 11 0x2f4d50d58c84743dcf50abd5c94d10a3daf53b62bc41ef1d52853e3a0f6474c62ba26a73d23af75e93d0794ec05aaab0a7cee1e31448a7602554aacec4f6774f09b53d27530c51229d80d7e3abf)
(batch 8 7 13 0x2ecab25e156a53541b5123ead67a2d45296aab988d52629ead63e9b25e4dd5517244937312322f572474b9224d61aa593dd373b5592f25f3106bd6e1e1e54f3d098ad4bd53afc35e7abb11f9e9ee262f70da5ecf54e4b47bcc45e9af3d4482cc05315faac43c6a9667a405315fa6ea6730eb29f1d8085aa267a0b58e89d2d4594d97f01aa8b50c92d537011d7193e855b54bd2fc13aab6a86d5aa6e6262a4c515aa27ac5788759371ef5f98b5484b15921aa4ea3a5ecc4488e7374bc23aaacc5aa0f71d62ced7ee3))
(batch 8 8 13 0x98d6c2958a64cec7e8f14dd12112f15d81ed463f51543ae49288798a249ea62f75583db2460966355365b24228afd4dcdc4486aa6c6a91ab9224d63546aae47ea250e23a44d05eeab0b96a83c4f6f76283de3b45233397ea5e771f1661673d928276aabf12d5c8949aa9317a8ea53533e8a52d496af5d33d0e9b19732fc2ad4a5aa6ea7251ab3114a17f2509d2448e9e6a61e5260471124311237a99e53f3d5e8891133d6aace8e23a6acc48e9ab1917e2df1d44874c74adcb4e61aaa749878a14474f2a5112d559cf676eb))))
(branch 94
(branch 85
(branch 157
(branch 129
(batch 7 8 10 0x2e4b308dd55732926e09759ae475a46533d2ea15ca3a1eb127e6b312c6b3a8e5544fcd66210e2ba4459e8aaad1e7f1912a449d63ac4aa94b7ace876488917ec72deb3a1c638952968918559cf66e256aa5712a5a54144bdd23250afa257e7b8b901cd136f42afe622e49fafe3229444baca386babcc44642b9e68e2aa8ca7479abace7b1d)
(batch 8 6 14 0x4c42e76f7bcf429bac47c208a644cf52e75bec23ae94f66e538a6c7dee4dc43d1cf713e7b831e636f0bf472b8973563e951aa4fa9df649c47def1b0ae7b8f7163298ae87c7d2a5f90f53beea67306b94e2548929cf61e23a75ba5318d896cf42f97e539cdf69309acc44994e6ba8f3d878d70af1f0c2d8d224f9af3d8d82b82467a57b1cdc4f89f75887b54748574aa7ce7477dacc2cc2450f678c88ca8e9bd8c263638ca1e3e04fa248f0d691296c623ea58ec948fae5eee3))
(branch 169
(branch 92
(batch 7 7 11 0x96c3c4d5ae2cc10e739eb5e1e4f5ef1b2369b93798c0c1d755948113479f95e621ec975988f25ca623cd7112515ee9123e97319094b443d4e7bc6c3de5b3728a9893144c7ce6fb1d643815ec67b9fe6e15caacc64e24e7b9fc98a2a87a1e3ee3)
(batch 8 7 12 0x4245d4eb84c3c849c71f10f759ee1223c9ec599d6736bc6c52a12819098f9093dd1d0b52965ad78d87321c8db5c4265aeb23675c761e8922a1d427e5781a4e8da457e40c7da0617f5b14e367523ee34391b23693bac81d9c47df60e63ca0e068d9d52b31027cf2b39e89e97eeb1630b1cf52a738493d6bcdc0574ac24e65787343c7df60c920c5bd928753cfc254ae84cde072508924aa70735392eb39e851e4b090afa28af21c7384c7c2df4f398438a739cf64a15c1e6da84c95d70f7d8eb08721ea752887a9dd72581875a632d0d78f8bf98cd48e91d43d4e4b50f6bcf636e9))
(branch 163
(batch 8 7 13 0x354b143cc496a8a28a8f7ba632728229c2533d0893fd2d4eb338c92a6238c4aa0c11f2b9e5063fa9c299c60dd06879ed8e1eeb05f518e62e48f212255ae831722b8b322ab925a954f9cec6172a31cc4241d4f64fcbeb951a1c418a343bac5185f3ad0620c5c97d0e2e4d539d8e3e21c4954eeb0e6b313108932e9f9ebad064d5091ab3139d8e1efb1371d73d5c81f6873acfe322c70f1660beb359e7f198e9755eceb0e31224a95283b5915bda1c53ed64f487256f624515b195cb188a9e4eb1c68787a7c23d7212b0f0851e61ea7758b18762c73571c3d0eb10baa1563172b187c766303)
(batch 6 6 9 0x11d9ea5ceb23292a1c2cdd70f28a0d6a35789f399ae2121cdee515099ec96c6039a7ec72527e8aae6073728a9a859bdc598b38eba66e4b4539ee57d16320739bdbc498e653ace631b))))
(branch 79
(branch 157
(branch 113
(batch 5 5 6 0x5152d12d838f7177077890764d7c1ae0e46d6737)
(batch 8 7 12 0x5bc7d9cc49d0f39aec29c4b9add62bcd7109539cc6b94e44badf69314e1f73d358bf919b79ccd70d77da6e4b9ad270310f5149bcb5f610ae925a9546425a71208eb398433e8fb494a2cb5d2b50f11e32d839198184b662891759889daaa5b07173198794b494b1a972d7d9e68e2bd2d46c81a5a588671f673083cb5d67f4a83ecb50335a5c3f88d9050a2bc3ac82734a8af3894543d4b4b49bc6c7590a713ead4a58c1254358ff4b12a97968bb25a670fe78d1c254e7578786ad1ca58c2d8c49e4e5b377d8fb21eb908edd4fa0ff0f5cb5412eae12c5a9aec73781858d27378d9e67ab3))
(branch 151
(batch 7 6 12 0x13d2321e47d9eacc53d3d359670308dae5e22ec7b9ed3164b8c495127196b1675357c979ebac44851ea74539a361674721c4b58a12a2a73559d1e9e14b7b1675b14e59d4e7a738483d94f52c39cb567475c9550b392d1cadad6a9acea385152da98af4759cf5d627a7324daefb)
(branch 163
(batch 8 6 14 0x131ad8528e6795dc3c5991d1c7313dc0c166b93552524ae30e996852d06d51624b4f2e398859b54e392c1c04aad44a9e6a67324d4e1253ca9c957194b0e925d8d060e23ead478a0c41c96788632c667718398dc489723191c5d65a67a99e5673d87bac52cb8a97530f235d0651d8e5a52c51d8c2cc5dc6e83b182ce7b6339c24b1b5e4a0b9166e9a79630c5256ef539e82cec62cea73d92c24575aa3544ad4c2cea72d9ebaca596b52e062cc9b9aa83b1cc61efb)
(batch 6 7 9 0x177770a71073face7aeb044bdc928af27ad796a4df737051d6c87ace0f270d7a7a6a324538d7a7bee6217659d3c35e9efb0849ccfb212b31f625566eb53c3e7b1b))))
(branch 73
(branch 157
(branch 95
(batch 6 6 9 0x192fb10727af78e88dcf44f5671d326127d19287a1c649131671b8eabc83892c1c8c8f3312b8fb5784492f4758a9710922471929034242dcfd1b6295d6691)
(batch 8 6 11 0xaf35d071d65d96611ebb83bc45390719d6623d76b50d749d76464c9538f159881b1c4fe26af16a64a9c539aeb3af96c2554a3dd075784ab26064751b23ab559cdc448a2c741f607314654e25a7d12d44cf41f67a1ae651f62719598788249f65b1362a5c2526acc42347994a373d7588398e9523cd75d90708c9e652d714e1e52e35c5a8ca4b4f244baccf3d0951aa3a63a793f879538a53accf4759c3c21d9221f370d533d1d6623c979cc4f6530f538989e50f3dc226628c86592cfc54d6f96abdaefb))
(branch 151
(batch 7 7 11 0x17f5b40c8ea6a4e6aa9e88ca5c84afe62122bf2729718a6b19221e726b96eb618e6b96d77131925d91d2aa98b254e29566324aa9379ec757f1b16621cd7af896a624b67ab34bbac2fc5149aa7b3f898e6a76493d46ca2a5a29e360fb3d9fc4c5d966ebaa833c0d7b54c2ccbf3f032accce2fca7398a52250f090bb2f8328911052d3ccf49e8a592a2566eba392d24a4f52594cfdaefb)
(batch 7 7 16 0x4c429e1e5fc9c35e3214f3187c0c475069ea4e0d5b1cc4a0c960e071cc420e2daba994892445e79a9c945a8b1a14a5329061c7633ccf4ceb30b504394ea679928d50f2e3988a511aadca4ad8194574747317966a619ec6799ea9e1eeb23254e6206784accd79b85f85299e9e2fca73995343c2424a254799ed4d664c4a9c946aaa620c8d196533d53bae1efb)))
(batch 7 7 11 0xfa5cc4c19de25f8c129592a70e31c61f626a76491378aec25a5cc4ceb4b92724f5b139adc4ceb788eb23b135f839a5c53d1df6a3028b03a792d514e667a3851c745564e3ee8e915facc1ceaa1ce8e1ec2b7553da3675afdc622656dc67b3ac1958a0f25f0be25a653d9d572fb5182629e9ce1ea70fe27a98c3ca739afc5395e1d6af7889787ba375f3da9d92224eb5fb8e7687))))
(branch 106
(branch 85
(branch 157
(branch 92
(batch 7 7 10 0x1317bc6c47d2e539eefb1ee989d643d4512ab3bf52d28af77d9cc4f6361e427e794b94efd4b5f6b31ee5052d4645995dadc044a8c1488c143d564ee309fa56329a93f4a547aa955ae89ba7f197e8f715c591224f9ac57d2e0798cd1c458f3372bacc71acea3bae7a51c59e32aacfe3b03)
(batch 8 7 14 0x40c7bcc4b33ac26d6610ec99e90f1371d58810e9b548a709754a6d62c915e8e91a2cd3abf38c645393d0b29d4d82ca6c274b21355b4caf736a9d4a0db2707f21c9e9cd3a294daa70f240d0e1313eebe6313a590511f75d929b5ee9b609662449aa3460966091aac9d311671d2ca757f01127a2859afe3a2db2d15345476321c65f8c97bcb454ce37bc766240cf72a4206c14395d7b9b64a1671f0b398846d37311ee8da94eb6491b14eeb60964a99ea2446d3a5789d4c5221cd1b0731ed66a5206916388da6c38e5a244791f75f9ea9423e97066219032395529a1d3a9681cdf6879ebad9295))
(branch 163
(batch 7 6 12 0x1128e94f22c2f6fd4b662875cc3c808b39285290e60c046090eb9aa8bf4b66211e4c555439b48c887aaabeb7270539ebac9e93d2a51225ac74a839d4c21cf7418e7634d845cb49aa5a58e622563e7310e2fa5aa35c9251664acf42bb254492a1fc7328d72167730fe29c8725507639ec7dd6fb12153c9fc648c87591e5787cf46094f58e2b375c89fcf49fc663b03)
(branch 169
(batch 8 6 12 0x96bed0313d43bac43d27759038e91b23621e1eeb9e83244895d64c9deee327a96a3b1b27a3263e5f9eefb98a242fcf77d86d8d87bc0c7bc6e3a2ab1d0449667f23d4a1b50ee393c0414a57836a950ee3939272373d7587b8f78fbec29d3696863cb4db1b98a540592fc98bdcfe2826d4c50f2711d7b90f43c7dc623a9e8daa711d4b662f78d91d21e8d93f8ecf5378191f23e8712e3fcdc8fa36a70e646d1fa287396bddf6b9)
(batch 6 9 9 0x4a4eb1367bc7410659db4418a759cf5d70f1ee58d720d7634d8f70d74f27b6381cdc27c9b1acb39b82566f4517e59c76023ac538eb4a9f627567458c85c9ac438e69b17e4d89b6389553ace631b))))
(branch 79
(branch 157
(batch 7 8 12 0x13673045b24b552a4c39926eb40c75a0e0a92558b2d4b90764b8c12aaf10720e419690215d2e8db4113d2e92b2d448fab94b84091d3eae4428e23acfb3d1723e9ad6a4b42692b3d296474e3bc887c7483cb68e09a0b64719cdb2dad90341c81a5c218ff0f9eae4f2b3)
(batch 7 7 12 0x41c64b8d033ec75a0671898ae5f72f10325afb9b9319390125b554c47b8b387cf6360795cc3c87a33031314f61eeb03dae65a1372d10f0f98bee8f7112d87a5e137371372f25f1d818aea7229cf7a2cbc4f5663de6e137532ce5f317d8968830671ce0eb338e6221cb39ed1c7dcbdd62aa9a8fb978e310a439533ead662a715338e62f74de375f))
(branch 73
(batch 8 7 13 0x44c3688b1532eb5b9ec6d3f89bec8189b89b1c6492e065458912953d9fa9df6c512e7dacc7da364b931113136491b237278084dc0c9893713202aaa631b8eafc64893d6d7e464b5819d62fceb7dd1c0ca8b529139f85b25c3dcb71311252832912a5459317b88915b9aaaa6d0fd89a2e7efb6489b3155e20e4d9623154b03638af31c8e9194f61e295f66514a791d6972d5661f641d3158a4423af71ed6222c8ea254e55422cfb1d83c4c5388ead5121ef1346e622aa0b33d8ec0e0e9b12e83abc4045ac7414cfe27a753613b0157acd7f3b)
(batch 7 7 10 0x2062b6a713a53afe267582bf3145b244c53a46d4ebf71853bec64b8c1ad7f031f614ebf14efb14f5f64c4d3609b8192e1e52d4fdf6b91f6c5518a717e53c4c83c0c53bac538bf818b93c4b518efb07da958e53b26269b15e1825b0f72dd7d924b51f4b8af46d035fb8e7687))))
(branch 98
(batch 8 7 13 0x71afc8991338d4abb0bf13f5faee264a606a708311345a949d897a2e267b5395e4ed1b28211c529648fa0e63a9abd962fdc68717e8193f08752c25f635c971f6a72bc2be5a8d9f73d14e1aeaf25ca7afc4c5482c99d4a49c9691f075d88f1f67353a5425d5e11d1ecfa7353afc5495e538a90b2a53f432e5a484548cb52cb51b9e9b682879d85dad43590e6b92ea90734b88b1fa44e7a6d7da9c27a9d87da29cdf63ed7646c43bed96a597a4ca7887d4d3b9e94b93841d2a93091295271b6584ed5e891219b93d8d8939789314e739da95f6243371ef1b1314ccbc4e90739cee061478792d2133b83aedc69f)
(branch 126
(batch 6 7 9 0x4bc4295d52ced130ab4396247d3f4bc5153f49cedf6475371573f09b58cee06161a289729eb73b89c645789b2bd3a49d1f5289dc7c52a8b2f7d91d15252cbe0701)
(branch 90
(branch 85
(batch 7 8 12 0x11f9e887d8d3b21f534abac9f8989d6549313ad2b63a38a94c545a98954fd219dbec26c8729c5390e959889b08952a9e770312a12b2775880a63410d78088925663538dcb4137039f84dc0e6226c8f7593113d36c6d0327aeb38898cec8dc85131d)
(batch 7 8 10 0x3ac8191340e769b206262f70a5a5c7c1c4893692a54e6a739db2c4c421e7da9cf54e4bd3b7d88da6c1f67a46d364a9cc8375883121254e69b81a7c2949da5eeb6587592f80a629b14a23dd6cb8e88da269886d47cb49da5e90c75124ec81a261e34d9dc9497897a36cb16253cee3a6d3e8fb40d1b20e3e94f130f221d2f4ed3a4c415ca6249f4236768f96bad2a93))
(batch 7 8 12 0xe31039890338e029912521f3d75931818891f4448fa99978a73dc2373d3dd135786b9ee63589f487a2676932064c471bdc8dcf6a625f3d21e97b8d0325e3de631baf89b23c40d623de0243c7bc6d0398827526cb21e9bc6e7a41c57d3731ac5c67d131aea42899da7c1654e46c8f20c8d88f9d99447893a9c8f2cb8dee0b2f748512ab)))))))
(branch 106
(branch 151
(branch 128
(branch 125
(batch 6 7 10 0xb517251502a3135999339d8a326619d819fa4d9a29c43a8c5855549ace4f190630a72a6b9a685aa9ca5a28b598a1d364f45567ea6b353127e1b6624f53f93afd2649ca9a4e66a9d671b)
(batch 8 7 11 0x4fe765b4996ec92fd150adafc56d3f5fa4e77190a5a1c64d353616e4399a535454d66e9b8a8a5aaa3debe9b304b2a8b1514a2dd3624d7f4d9085a56f3b0b35ba6c5b8bf498b745852a4cb714b554db263b0315a2dd7e2dc8a94b3714d9baaa454d6bf498a5126a123e326aa4866eb7096112c7498595bafd3622c5a98d5f13fb9abe5b2328a8c914aa1a693f535558e94d28b370b9a6a3b5590adc26ea7c544cc849da4f3f4982d6a7aac850ebf7187ad7c498f55bd345362b3724e4d93729d26b503ad6d3631c31c7ecd18e9b49afd671b))
(branch 129
(batch 7 8 9 0xc94e44feaa3ee731317f1d2729489b22cc116eeb9092948490c757ef51420a39e67a9f5c843bac438a15ba6d5a22c9b1164dae57e2731b2c6282afa52b75ca6c2a7615b56e27a56d04a097ab7b1bae6f15)
(batch 8 7 14 0x15a75bc4bf948933ad3f8c93f27e5f894bad3f5bbc63a0b92b51651d04498498a35bd6ceb26ac143875a8c638c759a4c359664d9d651ade5aa113f6393f3ad6ef19cc4c5f95b1664f94d5bcee324c426e6217e5ba6de31d0c75095517af104ce1cb9adaaacfc33d6d8ea14983c6d6ada2c5993f56d6e9b37ce49ea32c989bf44fd4e14ec94d92d5192d089928bd2745967e6daaafc528594db3f92a9d2632443856d273f2254e29d67397e8a3ccc1933f8993f45a9c224b9a395aa3098ae5460fa40ae5669f139058a9e7ec9899d629b474e49897328f6d31b5b556833f66a4e32fb)))
(branch 142
(branch 85
(branch 129
(batch 8 9 11 0x1434953d55464ce42b4b93d61eb10b9a383cacd3d16e5bd3d3cd0c1d75f5de862ce8f557ac842de7a12247cf2b75691f0653cd1c429223cadd7216f6f4f45b8795c8792dd674712e54d8e173537bc7c528932958e2456e172136a55bd9def3b7ad04a393d9da7e12627b57127674bcec5c9365343cda5674758c64a994f9e87bd063e16e9ed0686a382e56ea3122bf0a52e49ba0bde7e24d472420734eacd7eb7167a0bde7701)
(batch 8 7 12 0x9323e3212f198fbf4274aeaceaacfc5f9ef699d8f709192afea70112e1733117ef5a3848afc7aac6a70f0bd15a5eacde214aa1acc2deb7a1ab64229c718c9a1ab4b358bac14f5318e5b9724c57e57d4f43049ab49ea256e09390adc26a8558a9deab38786b29c172852749ba24d6b710a52859a144ea244d937599e56e5913b2e41656e9b1735398bdc9d8538595bd7e625549dabf311552ccfd2627e6d13a1bd2213a5914e6d4dcc6a64ed2716e9b59afc9eab2a7a6e4deaa29c2954f4314eb3afc86031b))
(branch 91
(branch 129
(batch 8 6 12 0x1011d6ad05980a6c9f93604da4ea73f143458a0a7f13498aad4d375f8d8459361cd670108b2cd2e112b313f7a9652622431a14599d537419dafc2b45567e0b35547e9a556769b80b2450d16045d0cb39ed1dd624ca095d90d0c90cf6770f2de7583d967471d733166b3894a7ab3459d73fb584e9ec2c55a8b15a44cb13ea4c58a5c4587d49afc2257e2fd2e9b2de26c2d916935f95f55c4d8e62d83b16d620fa5b17d27674bace7719)
(branch 137
(batch 7 6 11 0x4cc9988356bc498afd0f21e2fd0f99878ce533ab98c262bfa0a1e4ce320eb49ab5e2bd0aba9ef14194f5fa1f2917e272f578a1e17787a4e364c42c8898fbc49cca5361bc3d83c8eec3cf5270f75d4cb4a8a4867a18a9ec544ecc6663f4f7458f50f578ace364fc4fde24f662f74d9434f4a18852267af575d7c3c4f64589313d499e61e236930abcc5ee9b1267ba2d7f3b)
(batch 7 7 13 0x13b98d04040ced63197ec7caa93bb193718a5387949cf6a6052c868e530ada394e73a187aa324c42b517439084ed1c58cec1266558a148928e1945922526799ebc566eb053d0c4995353c058bd4ad2dbad276f09d2c91229c9da4cd33d78ace1e0d61e5373727e4866f3b1135f15590b24498931ec1ee66989cebe1314fd263d96676bf15a079b8a767a26c9d5face031b)))
(branch 79
(batch 7 6 11 0x26d071170f21e45937030c981824d62bd0b1112569e57a3d4a0a42484f33d81ace1eeb21e819034d824ecd809e241e1eb38d864c1c7aa4a0e6b508917a79a09e2b39ec3dd75321e0c9af937326370115f556366486b4bc1dc605acf45a866dc4f3378dc048d880d152d4bc1c25c797a8b93d5195899a3c43c4fe8c9e67b0f5989ec1c41d473cc3c908bd02b92cf21e4d7579ea5e073b)
(batch 8 6 12 0x1164dc1c29d170f18e19b1943d664dc0c2d60e20cb508b5384953d3cd8c41cf2589e35333ace1eeb18e44d6613659c056a16a16b2759c0513089b254e40d8e192a77bd7cb63ac236b580a0eb39b8a70656396a4f47f0b62c4f527b1c628cd8c921096c71e290d1dea673cace1e41c58b8c588318b75f87acc3d4b11eb3d59c0d2e4041fc5780c1c29cb329a276d29faaa598db8c02bd3deab3638afcc5ee4b54183c4c12eb18ca420ca41cb2b12b6821ac35a5c2c8d62aa594dc1c26e0eb380c0d7f3b))))
(branch 91
(batch 8 7 11 0x8fbf422cad598934c40ee274a6939eb141dd26a129627419526851261653a799eacdd70f1311064595a46422c93598a70b29362cf5d70f78836bc42964252e5a831364585fa4c8307d5f9068b59ab420cebb884eacde3397ac4c9d81e5673b9e9371722e5374b8f85c9434713f4d942335673b8c91349492c3c5868f371338993387a8f198a89ec849f8eb90cdc458da506422851b17756c86aabf29614b41aa46d5693b08359d2cb69679da973fa3c65eb03)
(branch 85
(batch 7 8 11 0x2b54724e419f664bf41375cce45c9d6518a31476117256d0e4f477dc54718fb38c4ede2ad528299155fbec2364b86d45c65f6b32a698b8d724f4a6a7aa5c65d70f22a51e32466764ddd613ac72369113a5088da4573392428f92114b484f2c75281fe76c759ab42b90e7b9212428fa6c90a8452d215693ab363d1deb03)
(batch 8 8 13 0x5fc4c83c0c53bac3254e4b9035fb8c7da0640d13172fb9c8a125cf1226fb56898a0f13232fd64a6c4c5ee1175f25c5fcaa91b9edc626bf8384bc1c59c4c41e362cc9744c15545dc4b30756afdea7e825d7f0307d59bec3e87d5fc1c7db26322fc12e2f49d33bad673d1f64f48cb3566fd878bf41c2feb62fe630f19229cb3788bd15b9eb145b41e49d628a73ecf5e2b387bac294eb9e833cf5665fa3215aa314e314ad51af44fe4ebf8abec26ec58a847936b118ea12ce32167197ac0e8e93)))))
(branch 128
(branch 85
(batch 7 7 9 0x49d031360359a9e41b51e5fa426575ab440ca99214dc6e6211e1ad12d720616f218da6e7e24c8f49dd6b5286165c626c4db5c2ca9e362b2aad0c5385688b53d7e871b277039081bd12631cc53d739d93d4c6a71b14e8f883226630326293b8deea5)
(branch 157
(batch 8 8 11 0x339c6bb14a818a571a9c5393681aa453890ad53615a4ea2497242555316697e9b81890a5e9b7187b28619a9d145a1ab4bf81a2c0ad31d9dc69775adc49e368388dc846b94a4bcbd962366332c32cc63995f1ce86ad75862912538afd0d5a8b236539ac83a6e0620ea502ca9507539074dad48392e41d364d4c0c84ae8eb909f48f39ab5c69f167137555a8b53149b5493f26ec59091b9e853937551767193729e3649d1b5acf4ae8c5a6c84f20da25d4ae30fa47852a5c6f56b2dee2b46ba6ca715aeb0b64b8dae3669034c4ad20e57b157e93)
(branch 76
(batch 7 7 10 0x13338ceb1c67bc0c759c646cf7a992181a7c7186ba26364fc4dcc6062ab2126690c0dd6b727e4cc98d4d964c490d34628b54d8cb26ca752a4e3650c2b53e5bd4c35a4dd60c53dd35431965397e2d4a54dd5606262aa93f554d64fc90cc536b5053cfc7b9aa95c72f)
(batch 8 8 13 0x274719d631e0627432dd619c774dad41767729c9b3388926d0aa520629e366593675ab65e9325ea1a6626cad8195518a7b25e26e62a78da7c65a062b4af7594340c4d97675ccc7bc6d3e0a1ab4aaa6c26eaaa1a75d613aeb24a9b9fc0c16a9b2b5d64c42b6434344c6d6e631c6998c7063a0d9aa78195340ca19ef331ee66c6d3e38ceb11631499921a1ab5d64844cd7e90a15370314e215364c5434495a2fc46c858b1b5b875b14628c550d5a50cc73c4aac6d4b2126632ceb26e063ac3ea6c4dc0cf62b4c549aa65f4d))))
(branch 132
(batch 8 8 13 0x1f50729416e55cfe0619b410ca3eac677190a57189f2add624ca5668a50a523615485a1bad3e1d7559d842bad57350e3428e33ac7d29516214a513775a771913b659d60727d8dd552625c8f91c50c75a4d0ad7559b56246cb5a7665842a7d5f758972beeb12ea555d0c659d655a061d61162dd0a5955d7e375590ab413d9db2c4c95a3dd4ae30852b67aeba0885206658a58da7624dd6ad1c68387188b1de86b775a6642c5)
(batch 7 10 12 0x4c4b724232c9b136ab2768dad44f87d23cd7498a9a86735596aeb5688907927c930f2ab56bac71a26a59289da3626c9da4e26b5226a598c3c2ac4d99707a0844e724e6770719689d058a277072869995350d3f4ec9b81ca406396e9bb4cee26f120e2ce83cec29c9b9d9573f81a2741929074cc9f89fd059a14ecd28a7d055d9e769b58c0c978b3adf3f9dc4e32fd)))))))))


set_option maxHeartbeats 200000000 in
set_option maxRecDepth 10000 in
lemma root129 : ClosedState 218 (0x2000000000000000000000200009000000000000000000000000000, 0x22084010006100000000000000000000000000) :=
  (branch 140
(branch 142
(branch 157
(branch 113
(branch 163
(batch 7 6 11 0x126589055ba6c4fd0217c8f5ea8c369924156e4157aa71460b3b3a8c3167f055b8812cc4d966ef589553bd7a6f14626c5e9de8f58905598b51e53f2aa2f67b074f8589ecb3a6cb3181b3cfd6f5f040d9cc90b940b55462ff51828b335c40afe9b1ae328b2a71ea2cdaab958a5c2f67a2f4324bd828d0cfd9b55bf9512f2c2d8e86354cd20a26cb9588b4cfd9a6d18281089488a75caf6ceab)
(batch 8 6 13 0x166b11d617e9ea7566b71622c52e2cca70bf6486b2cc7a965629749864a5d561d7750bd2d4f21642d9f41f48113a59ba9cd7f5517b4509b3e9090fa39a757f4d5bd9c589555453e518b53552e25c4e55158946c90794794637af44b8f22c5924f57a9fafc1cb1a620fab11ae2cc891f56ebf0539f563051ea3260a146bf25daa1af055ed44838b7599052f5af5fb6831f51bad7eaa0c953aac6a94516b7549d7c858a36497a26d566f048af68a404156318f689105369029b99dd6aa17e1ec5f99c304b13e96d4f6f018c674293a592257f01a6adecf3f))
(branch 89
(branch 179
(branch 73
(batch 7 5 11 0x1256396e4a53d53d2c23c70a045b53ad46b8ce19d1e3cc5eb84cf4e98e6f0b76a8c70be354b6b777afc888c54089ea22ef5e8f30ad328ce2f89d2f4d6e1948851f44285d709ad8e27a9493d0fb01229ac9f8bd3e96c4fcbd4297daa9705b964a920248879709826d33dea3846387913a4f17d6ed505b0f29748af5deab)
(batch 7 6 12 0x1113da9c971bca38a3274404b92d8f74740817251a9cf68128e6f5eb9c19c970ef4052e6f0ce2fdce81113113588539c6097a2c5728116b11538414d5b4bd40dec758bbe8eab058da4ef0d551602e7a387b18a4e8bd42860a14ba40839b15163128518a593db9c5e866905399653a1ea5d2f4cd42aad4eb70de09d29679239ec6f4789ca2c9c9ec23d5a4e9bdce33466cfc58bd556cf))
(branch 167
(batch 7 7 13 0x67bd4e70bd2d4384fa224b635a5d3e29d47558ab6791317b3d73ae4678ef1025a44eb3cf2f55583f563690fa7abcc6099a44d8a4eb84cf49b1c7384f9cf7533c4ba4eae2a439d7e811ce41d267120e27d2e205ceb9a8839ed6b6d44b5951c78efbdda68ed50f61729f6b98e04b33a4c3cbce1e5f84e8713ca9c6ab1c3394e20b4710a36a9d1e665353cbd55629cb927b470a744c89ae6a28117e89cd5cf6f)
(branch 131
(batch 7 6 12 0x2068a2e52ee129643cf20fa4b1ad2e21e79a3b545ae7a44d4b2261e49d9e9bc5157a13a6b5a98a97708eb07917a7d9ea1ea5ad40e25712eda1c5623ae7a97136bf6aa4c94aaea8b3cb5abe3542759e6f2260a33d89d35d570681ab9453541724b70af68ee7)
(batch 8 7 12 0x27eb5409ad3e5bdbc57e524f4e12f4bfaba4cb7abe21494db42f5563cde6aea38a3abe356af7915749a8e0f29370d559a2242758e93222b7add7e28a57c87d8daa0f2932d21e6c6d555d1c709563356e1ac7b2ac94a4d7a1567917e24cf2b76ad5e7aef09367aa25be7e4a449adca888f67b9ebe35431d2ee105fe3c5fe2d26b716f408a75e96ee7abc4c4f473c4ea25bd1318b17289e16dee7af8a8dac415cf632a2c2dbe8e2dcab14e5cdd45b927132624d5d73d27abab3eaf43))))
(branch 77
(branch 131
(batch 5 6 7 0x324d50c76496237827b557e9317ea3844d8a810c540b254ee7)
(branch 159
(batch 7 6 12 0xceb706d2a37f5bca453855503514cd6f1319a35c97588c1a5d5624d7e2fcd7094dd6af310bf99a27555bbbc499562e53e2dec51aa20556bf73d3c3243051eb129c53afd260d54b97eef5586accc17eefa6dbc51d0b5bd3a17e896a855dbd290bf44b55de5917e2fd560bfa0dd47a96b69948338eb7511d722fcef6a9b416dae2c45f92ed57794717f6f7aa056e1921b50b5b929354356828940afdcf67)
(batch 8 6 14 0xc5102b911329d8ae7071549722e4bf40b545fac42c5deab2beaba263bc355df0b51eceb70de19d6e3d8e1638b7d1e862fc4995617f6f5ba9c2dcab53d1ece31d0121e4bb14bfa782d5c2225921672ca256ecd21e558d54bac46488124daa16240aab5716240d9d6ebf77d342fd622fd921b405fab98d7eef5b8b5077b5d5737a8eb13245f957778bf36ade521eabf17eef559133bce703cadc7aaad3ae11dec96393516a9f15788a8eab0ad9ab9caaaceb780eb75b3dbeae19a5fa145f9d4dab75ccc45c897538414de9d6b81b60a31cb789b844eac45ba8ed509db68b12fefe8991351c89dbe86b3a05eac1)))
(branch 137
(batch 7 8 10 0xb7a9c4c6a2b38bf4c6ae61d679fadc35c3da9e7e4c42f6af077388f1ac4e9ec12c7547847a5ce72a2c73589d31c5e9528f37ab59ea319e4795731d4e41c5eb1c4badc5e992a76285bc37d5d515eb1dae29c5393f5fadc5f8cf538c133e9ec77a8c72ce2f4c717e9dabcc417a4bd5d4e55d7f070bf6a8bfb7cfdde93)
(branch 161
(batch 8 6 12 0x146ad146b918e55d9e26acf336020e1499074f97aa3628b112e41dcea32ae33dce2cea8dbcabaa37f6168eab5ca3c3357211a9d2e56e1d76f1d6b7518c116f53ea25b43c63a5d26d71572dceb55839839b064a1ad72ab28dce39e1654526bf0cf41dce20f2931cbf18a8296d263245c962cf0679355cd5d2ef345840b0466c055639c9f2acabcd417e55d5d160c5b8d5ce6b7039b9d7e17e39adce762a05d6a7)
(branch 53
(branch 131
(batch 6 6 9 0x9f1cea716b7399e8b063ab59e192ad1025eafdcea318a5a95a35d62354c7a58cf1debd0c551ca477b1cde2f46497a6aab46ab146287d5ea9d2e122bd3557e93)
(batch 8 8 12 0x7ab3c931826783058a9f1eacfb7d2c7a9269702f49fb7cd4815cb9c23436902c126a36b3deaab18e4b8976a860b1c1b48160d9d5675817a913794e8b1924088175a8c0b942cfd02ab13f4e88151860a633517260a05574f73afc28ca709aae57a97798bf152409625eca453b1d26172973ad6f0b94be2d3e1c329296bf9729f9f85c863b8463b245ca5d469f07b5382358e7b5195f16f60d2d3ef31254f97e3043d8796092ea763a4e9ed718e354b38a7ab8a749af429ec75388b5cac52e4f56713d27d7a64a9d5614e1eab109142af4d54ba4c1228963aad7eef))
(batch 8 7 13 0x37b3c8b09755bbc0e689739162248f0df0b55afc22c739ed723d55608f51b3c9312618a7b73a9e0e12e930932e52eab778a704ec156e8b0f614e8b5ba8c378b10a3649621e4b15e9836518a5697ae194816cf2a714641c7ab05627d63a4dae17a41ceb408a75ba8c1b4811d6449a4735b8a7b9e168b1d628ca742842ece6f48875d9c3ac3691ecea7458a72ce6f448e747aac20440ade7e12f4f6a85893a5e9c47a8adaa82fadc97446ce5977a4d7e3b)))))))
(branch 159
(branch 85
(branch 119
(batch 6 6 8 0x5f9739eadc2c6bd59bdcb19365cdef4713626dee1365c9acbf2ce98bdec70b0bd9e92e53856b24223454896770af5ee3842cdc3450a770ad41471f5c91f13ab370b556f6b)
(branch 113
(batch 7 6 12 0x23e5adee20c20a6d06f44af522bf5b8bd0895ec143557eb916653b34bf77019e3e2fade0a3dca7668972dd7285d8c7ba169b0d52aa26e8617ca72ced7055bbac59ce24c45f448bd478b9af4cd3dc5eadd0633417a3ac4699cb3672baa8d0e0a9edad4e4c47ed545b94eb3d0d72ff)
(branch 95
(batch 8 7 11 0x11ea90e2910dab930c26c5f47d6e8914e14e85a2c44a6c85a4a53d0d6eeb167b18830d6b9a786d071b3c15361bc15ce2b361bdc5990635835a24be09e355452fdad112c80ba837593c42ca77591d0a11c4293a6aa25364442f89e204d777141369029a96762d8388c2c98dae9e0714ea0c60a34538ba8524aa8a8a912a2811029a9452df5510351bb9312633d546d74f04990351bb8829aab7b88b8cf4829ab51b5a2686e7)
(batch 6 6 9 0xc9368b74d5234319a7bc7c738e72de863de3eb919e1b4a1cd4b59e94f26dee2d74347c4893a428792156a591926d66a9c679aa4d4b50be4db567a11c4b26a911c2b57b857e222cf5f5bc959ab3))))
(branch 133
(batch 8 7 12 0x324b719266d14d52e430dee738948b93ab3440c144f9924196e4ba8e861aa64a8e3ec516220c976a85ca5d7a22c4bae44a59a83262aa9556aa9a94a6d6eef0b1324ee136b5314b94b84a4bdb3a8ca1c156ee30d530c24d3a5c8a36ab9c356a22e6aa2e662a6adcea17540d14d58288116230c38add6b5d0b72f9861265b8b10fab740bdd37672a3439482b8949ab773ea4c4982fd9d554c506b71462e4c30a29f5de4d54538a4cd6f70d52769e51b9d7abf)
(branch 117
(batch 8 6 15 0x8b28c9394b5c4990222c8109322c8194b5e0aa714eb3082dbd3a22ca329e52bf20a598b351882a8d7ee31de44cef2cd262fc1eeea8983ddd6ce406869b9985f8ef59a8c5184e9467d13a9ca248e7b24c226473d93350cc69b71d7c0ee5bd9c37c1d6628c8f0b715eae9d1073896f295fb0c3b8499dd0624d1e252f553b3c838b762882b04cd07b22dc250e5240b154e20a9d092a760ac50a3b78e112582d9d26d559853b15292520ea7717c539ac9998ece2de9129e869d5fb9c5384dadc66a9dc6ff)
(branch 165
(branch 127
(batch 8 7 12 0xb7629435ca6c1b441a2d9e2f58a5c686a7172b785c98a2e4c5bbd452e2e4c54f56e1eb771eb7126b6f4f54e2d45b5679cbd45c586c57bc4c4f96e2c49f358bd20a1ad6b50d7a9f0471ea5753add164d8b52523048182a9c2d42c8da5456f40c154eb708296aa74e536b13d83aa5c7b44c3aa8e9b1294f51a26ca327cfa11a5f549ad86162415825e8a92f4be16cb10d6bd539050be2db3935859e72a72daf6268d316538afb0c5dd3d2d8d6bd89a5c5487931627ede6b5ea0d26d7)
(batch 7 7 12 0x1070be1ed3ed714e5f89292d661c28b6b95f4dadc5464a53b3c51c899664dbdce15b94f07ba7423c9f7bad496b36782d5ae92d7d86b922651c89a3eb725d721722e5869709759d1c4948fa0d6624d7e898815bd1f51d36b77ab5451c615661ae48e150661dae3e29ccf16b17e8307bb5accbe0b345a9c4e84e8ed4e7b1c2936b85fbdc1eaa7a6d1d36b70b37b87badcc2d1d72c3b38a8ade8729))
(branch 181
(branch 69
(batch 7 6 11 0x29c71b5c0bf674bacc17ae36ba7c5f85ccc42fd474f5aab3778b91c3296badc5145169ec5538b38bda7a74405c2d55985ea74d55fb9c2a5ae1aa9485f4e9c4949ac38bdd7e17a274e2f720a1c57ed5598f7042acd620c52f502b37ba5c7bafd72c314e2f4b912ea771825d86f516e106b70c6bd53c15aeff)
(batch 8 7 10 0x28c8311e47d2e12e20d6f1f51ae42f8835b8c52e5ce315fea716e2c43badd461fea32d8c32e6ff4b9292f4ff0b7bfd2920a8151add06d70be6b882b24bd538c92f41f5eed74f838902588975ca8c58a9dfe47cf759c244bf050978fd8c08551a0eceff0b53b9051673a88182a8d06d75bb8c24c5ba75ae354a71aa61ad4b6414b71264eb0cde1ded519a59d1f519671ab1f82add062ce26ac5a7a74b3882a4e9ed50d52f49aa74859eae5ceb3))
(batch 6 8 9 0x24c9e9294960ae33dc102b97bb0c30c5fb253a314bf408c327c5fa05720be33ae5ee1025f1aa82acc4a522bf49b9c24d6a24d6eb694316ee33dd72ff))))))
(branch 153
(branch 96
(branch 94
(batch 4 7 6 0x970f283063bccd69312e419ef0b156e3)
(branch 174
(branch 54
(batch 6 5 9 0x24d25126558932ad9258a1447865ae53e35cbf499567519e559132fede0b74db5e5271ad439cb7758b74d82dce28d558ab65c1427de61d465a7ca714e93678bf3dc539ef6b1ee82d1d56f5)
(batch 8 6 13 0xa5ddc4fdac9116e16f6b558b979d04899c635c6b97f670a73c8c30a74293a937ab1c6b8b525d86b9a587bb5c6bafe162b4bf17e53c7dd62dcb50e23cab4588b138a74649264f85b0e25c98c5f9656e850b7172f33b8f74fa342fc5fa75ea50c7bbcc5fadd8a814d8e45b862d2e52196cf0b54bb0cb75c853c1426e8665aac7bae53e414286e775afc5f9ae3e8a739c5fa2617e4d4dadd8b290469cd7e5f5eaab18644cf630d963153606b17c4d3c8a725cbaf555ae5024140a73cd2de6c51e66789726d862442485f925029d1864d8e68555bd58f57))
(branch 154
(batch 7 6 12 0xa1d94aba976d13d27b43b285fa262b5af5f16b8fd5eda0539aef339edf3d1cebf0e7b78e7afc4eab810f3538f36b9c62fc4d92e4fae5aa282a1d7c8f8eb23c23c9f5c95675a1d5c7999e32cd723d3e4987923d574f56dd49e838d6347217576b93d2fc73c4eab69)
(batch 8 8 12 0xab16ec52829eabe1d4c9aaa749e89f28e9baa8e32fe82d5136136b72aeaa2ad962aca0afc4f936b96a8d514ecf0f7b58d54168eab7a9b432cd729e9e356d2354f5b6838d6a30cab7ad9e8259c5fb542decec5a8832d3a4d89b55dd46296b69aa87d07d316af430cb3d44d9962adea2ad735fba84d8b55c8b914ef32adeb75b3d0439d8a354f558956172d53145c8b929de65dd7d55bd50a53c18b7782a9e4a43ad8ae7b3d947adb53b5117226c9739e265f8bf29c1cd7eab32c53aceafa8e9b82d573281))))
(branch 117
(branch 78
(batch 8 7 13 0x2def32a37718629d576b0ab7999e28ab777d9cb3870dd67a16f131865588d44506bf73d7c2dd5a538a72dd8a6b8b789941197558288d14339adcc3222ab5f8b712562997051de6b996b1102888eebfae8679112196f9ae0e7a14eb7186f52beef1922be735bb5c61b2c23506286735b9861bc73a0c468e741873d0d027355afeea4a4d50cb16ec5828d732d6230cb7494ab5fa04898c532e0a2ad7e18a6b99729354aa196b118a33d970516f131865b956bf218d517e89a0a315aa494baa6a357)
(batch 7 6 9 0x67855a16ceafac41aab733cabb3945356bead2be2fcd71aaef1ea2ad9aa7ab8bf4d4b73555a16f672d74b0e326e835f0a72fcd7949ab575a9e41c6916698a5695f18a5895a972beb3a46ba3543ccc37a9aab10e753b150217e47c4c6a9571f2ee2aed62fc8faf8ad314d5b386b98a65ca4d5ab9555351))
(branch 103
(batch 7 6 11 0x2268f0c73d8c749a9c2f8c73dd0613a31c6d3cd3cb153aac44d2e44cf641a1650d3555ae42b52e16259044cd2f54b922ad2a6a253d1f1faafd0c9ad5c58a9ea1d1d3a2a4588b94e96a55c2d5574f54a3deecb)
(branch 152
(batch 8 6 12 0x53d62f521653dcead19a7a84f96e39d56cd5c85cbcc79ac439d7eab2dd5a30cb75a9e42c6ca1eaab17252d8af3bb9292aed64a455962f3548a5d1c718e31462dcf2b962dad7b510b938cab113a88b78f8b90d6bf35ece5d432d2f8babb0ed62eb4f858718c34da1638d57671374ba387b14e5ba6c5c98e4f57a8317a2e4d716e9b58a5c63aac539725c69e1265ea0daf4b79a745a90b4e8ab2e50a2d622a887a9723cee3670a72fd265b84dadd7255dde9630c2b4f5beaae9e3ccab13e5b957772ca2ac5696a1b56e9bba9eb29ab855b8e8ef7)
(batch 7 6 11 0x59cb3d54619aa5697230d0b58d3c35e96a78a596b206aaa7b557216e9b2ad5a791aa17ed5568e762838ca391e9b5cb5473b15023d4c51e6ad355522fcd75ed44514e39e8e3a38e3222136bf3d4adbad449ca222d4ad314b2156b50c32dd36c540856a226b5ed1440861dd652559472dd734bb38e70c54097ac32221c261ad47389b61b150229d115ed144d88f65aae9ef7)))))
(branch 161
(branch 133
(batch 7 6 12 0x2ce5bc942dd8a545355c9296b8499354da4ad732d625f894b5c5fb9e0ac126a2973556996cf19657451af58b3115719f4b9a8ab2ddc611a971672027720a814dadd8a0e63350541a7c4a6aeb76b8e72dc5baad7eeb)
(branch 85
(batch 6 7 11 0x31d3d0ce33d664951e51dc626c4ba8eb323d7231d476596b51cff53ac43fe8e4c5c6cd2fc5b8bf2ced619240a6aa714629ccb82a5c545ea9cadeee545572d75d20a9ed8e8f1f)
(batch 8 7 14 0xb30c92f5c6a727a9f226a3adcf316e2dc975c9c627cb76b898c3c589055ea5d4eff093738c125d0524c8fadde62c5fe9b08b26ede8f88391363ddca72cc41e2641c1e5aa63acc1f58ea7bba4c2dd06538b75ca2d9e0c77a8cf5cacca7798931ae8b1269b14631d362f4b7b052631c972e59f13262304cf18b31b78c133c5ecc6ce4c6eea77fd2c709134143d49f60ac5fe55c458a7469061d52f7751c51858a354eff67b2c47c9727cb15989f102c55389f1aa82889b1502b312946afc668c546841b1502a77389f20289a5cafaae8f13a25eaecb29d9e57c5f92529ce62cdab0f5b9feeb)))
(branch 163
(branch 133
(batch 5 5 7 0x1730cb35deec10cb35ca7b15ee35ccb38e0b391363fd061c2f76b8f7659c6335391ee66d8ddf31)
(branch 143
(batch 8 7 11 0x253511c7394f49495d545c7051ae1465f23c975c966c326c589464b90567b2c2ce616d729599855b4c08f5c2d9c535ab734d99e23c9491e4bacc4792ecb16d9c929989731ab6da6a6d874b2a2aba72545311725755158ce42a36dbbd5ef6167574f2b332c2636dbd8f5b9939536ce9ba58b93bc9ca7ab3105b6aaa32e96306ba3d6a32909d24489378ce414bee3b59294e49aa7a9ce149aa729eb0426b6d6156266a7b31262162f5948d59ed36c6ab)
(batch 7 7 13 0xb52f483d2c3d5362adc6598042cc556ff5e96ae3182598a998bd54e29c5ba2c29c8f14f639896359aac9b7787ab047aacc569ea5acc596b103169b6918b5db3907aa8b39a8e32d29b2749ea9a1c735b4d8e62cd)))
(branch 165
(branch 143
(batch 6 6 9 0xa3629295f9296bc2c355461d6a325c3dc9765ca5860f6a30d53223070b29a68ab98a0c9e9396a8c2bd4e112ef794acd6f6b)
(branch 137
(batch 7 7 12 0x1453dc0469ec6ba4eab57758b37bca47b89b2ce5235c6298559bde7b5f0ee51529498b3ca5ee4a4a285e93a5bace52f713d51529499450b5598b54bca5ef69afb0c5989720d726a8a724a7bace6a5bc5c8b559bde6220e5c91e1113da744ea4d673d088a4a7b59cd6becf1ae5dcd7315261aec3315ee5444989b29edf354a58229e596cf3907b4bae43dd1ecb678cb314126bdbb8cf1ae5194ebdb7bf662ff)
(batch 7 6 11 0x31ca71867fb2d070b3cf52975a74495664d4b79ff3153a0e186f53fdae30c94b3c6b8a798bfd96b118629c355d6937999e2be5dde6b3167351fe30d721265597aff53cc69e838858b349b0c5ca52b70b130c45af45b9625ea4e62ff6b9e461a16bf)))
(branch 167
(batch 7 6 13 0x9ab3c629aa3de6a4d556f326b0b1e62fc5fa8c5fa3c5997297619395dc29deb3155dac9a8f7a29fe11aa72cc9c8b59aa3c2a7065166a97679073dd350a78387b93a275aa7b1aa5bd3a7ba042f8a8c953933a4d66e7272ff1fe5dd2e23c3dd1e8d28a979ab3ef63dc0c13da9d8a51470b5566e71722f54e65bfc28ab373cd6d713)
(batch 7 8 13 0x2629c9739a865ac53d0a732dd735c1b3c4b8d59a825cc6404be9d262b95b8c54e53d09db9a7b35758b927a7bcd49885fc5add56f30eb59e829ca6b0b097192eb51883162b318a75a8de61bc8f1d62fccb37a8c5f9661ed720eabf41596976193920ab38f79c8b928e622e4d59e9ed6e2ba29ccb2e6eb7714eeb2eb670d5589ef390b329dd73513512e5bdd57331316988a775cf5576b))))))))
(branch 154
(branch 94
(branch 65
(branch 133
(batch 6 7 10 0x23ee92ae2e6ffa3b8c14687a38b7a1e9666bbc5c89fa9e5f1562b6122ae625c9b4974388a8ab2e6634f73afc3a4ff2c6e324266ae452e629d1d24eb053ed7)
(branch 165
(batch 7 7 11 0x70bbc6b8e127466b5410e256630f70aadde444e104b70b54539ae937dd1c8795a848ad4886393a276eea7668b6a9f115cb3c988389824c51f376bbcc29c49a5c15d465f628cd18e055bba2d4f131162acbe4bcddd209f4bbcc468714fa4daeff)
(batch 8 6 12 0x1aa3344fb5dd26781464eadeb3a7c4dce3cc2fe9e514609676f89b9d176b0b34c6c6167094c686213154fd31a79c62c6e1778a19632c6c19bb9c9b963a38a1a6f3173b34ff74aac909333d9336394316b5dd0e12e5854f7789cfc569734f679330b0a7448ab59e99d3c19aa7b5933bb93d336c64f69f3f73909384e913e84c142237f5867e4c57714ecfa194d0cf5b467d753b11bd81c3774ea135d514157113556b3fb58259d2598e14452a444a18a27153972abb1b368efb)))
(branch 98
(branch 89
(batch 7 5 10 0x27473a144dde67998a2227451dce79a234540b0c799ceb9079a393e51c9f30d2e4fc408f33b0799ea269d09e9a52a53e268b73b842e53e2f6b1cdcbf619252e419d862bcdde629e1ed3a45c4c7da6e89bddce91)
(batch 8 7 13 0x14e2e4914fa2c708bf48a4c4591349847916489726b4f873079799ce8b538c329c192852453a3ca8c61a16931e63cd8635e162fca773a2cbf310e74892624490ae471a553e2449ba14384d248a2c9b89b9f7472f9e546214799e446a4c235e644dce8b53c5439d86226c3548fb38d13122c7518952e4e313a27e6b48972d74f835e22fb09f3842e623477dcec8d94fa5bcc1174f44dc2e7539ec5f93b358ff898d70f2e111aff53885a77092e42c8ea3dd0a3cb842166b23cea3fcf251cff8490b3fdee91518ad102d714739d4ee12e5162fc6bae411747a5cdc53ed657c5f9372fddcffa5c4d8697))
(branch 54
(branch 92
(batch 8 6 13 0x4bb5c29e6b9da4235e96a70ff538470511c53f35a353ee303892ed719e2c68efb4f84fb3c27e23473fc46bcd4e5fa2c29c29cf6f30d63ed1e9f3c81e496458d6f34b84e51e4b9231373accaa8ff39e8629c79cde96a38fb23ca19ac4b8919e8e139d6266acc47957297370e3334b1b694bc0d1e23310d653d7e35448d859a3fd419ec56c6162ad12e5688d12e794f8ff3cce7489ac4089ed0522072ad98a3e1209159ac4bf1227f9cf3d0752229177d2e7eab)
(branch 86
(batch 7 6 10 0x29ee719e930b145bfc9088b7f9311c45f87198a4e16d7053a1cf211629d26479cc7395687608850ef55a5c7fa4c3fd4e39a2d63091ce3cce75985f9cd2642c8f24a6b3fd569111e359160f7a3a4c6a93e355269739d6624267116f706b9fa1c4ec8e2964fe7b474388523c937bbbd56e1)
(batch 8 8 12 0x9f060d1d0e7b85719d9aab21606b3ed6d9fbdc46c153ed71ae33471cec5a87146b5d3ee908b24e1621c8b1ae93216555ceab38afc11146a4dae2d45ab344693b84c153e7385892e46a4c235ae2148d4fa2dfe11671b242629f4593b2adc6ff05acc6222aab0cfc5b60b477d91ad716a35d6222dce22c7ba4c55ad51acd388cf39cfb43c9d956ff1f70911603898d1a8b7f88d798444aa8d053cb73f9d9474fdf6b14984fc411f68788cec4ba62f33db5ccaa7015676b16b866c453e27dce09d3d82aac526d70671ce6aa5d023ccd74eb84ca24c0aeab4787d99d2624d3ee11264fb5c3d9ce4f89f15ce755a44e2b3)))
(branch 153
(batch 7 5 11 0x3ec3edc228f6d6b99ef71de718ef0931865c9ae9ebf858ef44ce33a449b5e761d34f1d343276e355820b699dd1c51e8a51e76899af5f0bf35ebe5b467dfeba29c53b84d72e513b0dddf73f0e321e8f2b4879cea7244c3898a5a9dc214f2976d85a3c2048549a9daec1)
(branch 175
(branch 89
(batch 8 7 12 0x25ccf0d64e8ae33d1ee729e1d2ab46e6e43e26c30ab1ee1e68e7b27d2a3dc878933568f1138b343584589fc4522ab2b8fb3383caac9dbcd2e73ae44089d24cca2149f388710b93a90a38a7e222e53779b5c24c970e7588e789a3cea1af1305595d1e4ec408f2ab4b840a5c9d11358d3b259e526ef3288b0f22047932a5c19d021744f954f239cea8f5c8670f72acce2ba440fb3abdcce8b0ab4ec12d3ba3bed132ba3c09d2967919e77477da4ce21e635a363d89f25e7625ca39699eced56ef0ab7b8ab1161e676570f293a3bed2ae1)
(batch 8 6 12 0x3ec2267b5187d84bcecd6e155bbc668ab7fb8c24c70aadde33df6ad15628cab27dc60ab77a273f0ad4b9c7433594727d1533df6b91164f88b1166b4b8144d6b924d5ad71861c4ad4995626e6b7393b4bafc71909385de6b8718877dd1c4fb5e7e44c2e5af472767393b79870bbcb9559ad2e2ac9f2fc709054fb5c778ff719f6950d73fc5188549c4d621e6739ad22ad0ab708ab7f94179ae62a2260d76d44d86e902aa352611a4f92ee961b5c7f9aee36085cbed9e8f))
(branch 74
(batch 6 6 11 0x2e470a5c70aac708e37f8719f6a31721c6cd88aac669c23edceb3a39d45f8ab7790b3fdc644419b6988d1ccf7dc3c2ce76858ab016d1e5bcf2e19dacdde2cdc628e4ed66e17da7c4ed66f3)
(batch 8 8 14 0x40860b5d0a1ec97304ea1e4335564b897519d4988c32ad82852c8a39ec30cea9726a3c235ae7387909faa86b2ca148d7fa9c23dce3c85540acc18747988a3b0d82157570ab66d1dc623461ad5ae0f64d2345192635cf613f31559544f8936b8a5bccd6073a389f9fcece727ea3a4df61f6e155a154e39c28d0b0b2166bc557e09d955463c875334a3b0d6a8f0f29319a1575570a7566710e3a39550b3b7d3e7614e4fa34ab3ec12eb39d8b0ad3477dac49da16bfc18b6d3c849175710aa1d56421ce6bd849da7f558987b22c970852d2794ba3c59916d70e23ca7c5bc59d1e22679fe750f24bbce96b9)))))))
(branch 102
(branch 103
(batch 8 6 13 0x879ec8d2cc09f59a446193ea1828950e2ad126459568fa265996b226a7d2cab41a85aa23c8323ea723e27caba188b5089f6a8539569120c9fb0ae51a116770ab56855d0e8e8f0751e51e4951348acc99a9d62f51c2468b9738e16a8c70677baac274ab9fa9d9231c9da86a5a9e1e29c8714e8f35420d562752627ea193b47aac4ea4ebe106ab24e9ee7568930c92faac067a7b1d568311e498c71c2d541ab41c52250833a562258847926710de3da544e926a5ad6836aacc0ea2448f254f6b30d533aac8388ae40716489d256227b2368a8d8930a9389ec458f643ac48db0a9e8efb)
(branch 89
(batch 8 7 13 0x14238d1c5084f3c94f3395a3bcad26ea799c779f683a3b5456835676ef14d0cf6b4e93bb089f99daa8dbee8ee1071a15426a8ef11e2c3633ccdc9b8730ea8f033a566e12ec2255aa792968377d1dc29f0fb63a6e0ce4ad8c338f2164674ada53f172f5a393706929d2227d412c542388446c6b58670eb63b0becf541d1e0a04acfdee23c3393f46cda9120e8efb70aac43e9e4a50f1c31fab86727dee3a43b8ae910e11c291b1d7e6e157113868ec3)
(branch 117
(batch 8 7 13 0xfb4cd431f6778c32ad7f3f19685c7ca193b0b14fcfc2c258dbc2fd8d7755d0dfea709b858ad15b0b64b5c4f86b8d7b6ccc3fd0b71cff2e3fd0b1c27fcfee62fc9532d0b8f838d0e2ac9f3854f3b10e4199632c834f956ff10e2e53e55c2e875711e3854e38ca723c70d7d561ac7704591f6335d7d8620cab0e162a8624eaf0f14e498c56188338d57637fcdc1639b89146a9d8a50d330a799cfdf64cd3f44d431922865db1cdd7ee7)
(branch 138
(batch 8 7 11 0x14223cc75885ad632c66db0d1d57050a158b84ab867a78cba38a398e4fd4753d0ea117231c875089326daeb177c2c4a94f50d422ac2e8daa158820ca79ed4e9f62825471a1942ab71bfc20cb089b29ee34f5595a08dac73753d2627757584b8ac34f46a9d8a15610e47ccc9356d7c29cabb5858db6362acb1b0d1c31c93568b12b5574f7d81428b9bd8c5852213739b254221c1ae6eab0e21ae6e23e269356d7c58ef61ae77572c25855610f3b08750b5592116871aa931425c4e2ab56d3d7ee7)
(branch 152
(batch 7 7 10 0x1ae2c4ab0abb1a9c957dd1c6597e2fc47d1dd2c30ea25255afcef648cb35cb914f658a1779b5630b18a2fc42922b9558c5152bf2b4b917242c6d5faacea2b4a712a284ad36afd922ac8da9c0cf112b536b958b9c24c9b29cad27e762acc309326d6232d3e3ed566da38b12b40f29353b15cee1)
(branch 159
(batch 8 8 14 0x1df0b1de7da1c4a9de324d57dd1ce7226c31ce1d3473ddc639c25592f7105324d511e4ddfce258d065c8b9c452b477daac2d6b1bedce2ac316deff0a92149d62b9c276a182b8d3e38c71a849984ac468efb64a9c09d2bee34fc1411d3eff58b5c42c116870e29356b54458d54d8a149b9d7e0e39db24718931edaeff1f67b8b8cee9ee75384edc7053fc315fe5cb9c2c60a1ac5c9edfed74f90b0ada1aaae708316210ab150a7dfee314e385ee5549994f7bab5ce2dac0c6cd52c6bb90515ae1b48a129f0361a3bed566d)
(batch 7 6 11 0x42c6594eff3ec7d9df1b192658fb216cb558c51d295908c51d21d2ab658ab719f695888c3414c93554229c82a3c6590b77a85634729e11eb16b851d56e328efb4a8a1779051d27dc441b5aeb112ac91de7db854f3b)))))))
(branch 86
(branch 106
(branch 112
(batch 6 7 10 0x8b11f21a1c5a90623c8b55bac156614a845bec8f27f1f1acda62a5cb30fb44d262743ece6952266d4791f1471326649bed0e42438a7506cf)
(batch 8 7 12 0x2868702fd0f5f12631c5fa2d0f4f8a95f0937dd3d9ee724234bfc90897389434dd165b4f2eb13e26c6d10d0e1e463473dd69e6d558fb12a3caad9e2ac2c52e25c23e9eab1215d69e9b439b4a19f69f15617e9721e8651df68b8aae43984a8daab5c89bbae422fc9d9132fd171526ea792152e867da5c348f239acc599f6cf8088a966bf175a7a8efb58c2424337758ab0d66d0f2c52425349da5b1c49afd2e0f2b128e930d290bcd660835c8fb43d2c8fc8421c276968363c4d9ef5))
(branch 112
(batch 7 6 11 0x29c9721d2155b2c13aab6588326e89a4c90aad83411823fcb933c2e50621556c190a7c2ad6610aab60843c4c44d666599c5192e1cd574367855b0465956cf99ac4519ce2746b94f1313775a8c53859d0c59d3e26e749841bfc29c285e69dcdc4bbfe7a6b1474fdf629c83a18830ea42a6e6ef7075418734ba8d3ec5)
(branch 100
(batch 7 6 11 0x3cc9f943aba9f7503ee9f15063d3e2a9b73c4c485e6d7143ab8e79b85fc2c9b93ee70e7518f327e9ba86e73b90e694e9574dd56eb075b151a3048da9e2eb4f89c55ce32c49916d71565f9b44e8f755a0c32dee53d465fb161709)
(batch 8 7 13 0xff1fe50d730b0c57f93350e265cb9c8a8e9a1982455961438ab1cc50f71726b6b91f50d56c179853dd21f61365d4d7719dd3e26c726e9d9d657e26276c72ae9ebf115899d6348e92fc26e26c748b15ce2e4a1bac75c4ccb10675a1248972fb156418a1bdd9620c6b47d133ed4363bd59e8d2263ed130e61cc469dd2232d0f434cdea33c2aeb9a19d215663c24b928ed71734f0eb2aed7b6a9f3377c561630448b3c6393b9b93631df62ac1c4ba9546da7a1c9bbad7e4dc679662febf33d1f5f0b322d1e21d8f4f89c55ce35ca1b2c24c9da6cab608ab286cb67bd5feb1))))
(branch 78
(branch 130
(branch 166
(batch 7 6 11 0x3fcc31874514758c246799658986e110b30d7e4444ddd761a294713e64848ac57ec18485593eff09f2767b6482e8be33d3c6493f776789f2c68efb70a543d8a73fd3e0799bacd8614e7f87da54348a2a79da7c7ba3e9bb0dc2c5)
(branch 96
(batch 8 7 12 0xff44c2cd8652de6d71261cf3750c5588d73d55d627cb10ca8d18658cf5ae3ad4f14faac4c8d03b91459408a728a7d8a910e72c69f1aeb1bc8d722639ca33d09227ce72887335d3f1cf13c085132e836faa8a1c2c48b9ca189f30e6ecb137758c33fe7ed7316bb09162619474f5554f8c920d2a4dcff3289330c25a7d550cb7f986656b94f28ea797c28a44254cb0a28336a7d8ae11864f88f32c9b585621023aa7c6bac4ee2861065127d4e144c350d74144408ff20ca27b53d559ef5)
(branch 103
(batch 7 6 11 0x14753c49c4c5a962e11c24fd4f89acc5ac13e67488eb386c2aadde7e2c2e1a3a9ca7a3e619625745c4b5d869e61cfc9cc4d66f52aa2c345272b0dde862ab77a58a58f5a1bdebe1ef39424b0962f514e166771924197c64aaa9c99eeee1a78f51c34f47c759ea2c5c343ab821d62e13d68ecb)
(batch 8 7 15 0x28f5513b4f9875f13b44ebf4b13b50ebe8f8e19ba8e385259ed8c46d61558ab44dce4dd87771ae1394aaaca7051cce1244d1950eab509476b9092c33b539edf635c85b241747136aac1b522e75f8d74244f8f69139c17dce0f6b30693da9d3ee16289b2261c26f4d8c9244f6c52fc458f6d7033d3dee24492a275f9eacd873f0e74cc5fc4ebe2aaa1afc122b36297ee709faaa9cd79f9551af731ae28ca7628b12ac23522e75f99743ab9454f4b18e7b7a8b5f2fa3ccc3316e3570c52cd867f9ce30c48b15e75d0c33152239c6198af3aed866eeb))))
(branch 122
(batch 8 6 11 0x51c32cb31aa58d2e8ecf06bd2d1361a6250c2e697132264e696a1b2d9e354ab6088b50d1335c6099ecb1866b88f11ecb679130f64da3d835f58bfc60877b556616655d0c306cb3775a62f3161598cf2c2b3a3857edb4755d4fc684d9967d9af331af3fae859b3c47d374d966c31364193755b05ee5753907fdde7241b045567661cfcae84feee7b30c59b56aa4ecbbd0d3f1f61727b4b8bb9ed074f9cb3e262e46bb0c5598658abb31156618f320daab308343b04878b3618b323d6210e836a841d3eae354354b1c6c3e8650c598fb44eca7b30c2cd06d59cb3e96e1)
(branch 98
(batch 8 6 14 0x11326228c48afdd70b18e849d628dfed511322617e6f31888a79619bc469a47c7fcddd6c31d630dee29eb99e8999399dd554f0eb5f94559d7e26e729e6b8b922240b0d6623446ae446c258216653d0d1f1890c32edc565a5cddd62e453b2662f30ff166e74089dd3d1f3fc9f9ee4cc59d3e26e73d82f8eea31477da6e19ce70348f381355e673cde7a286a7b9e26b3498691e417d2e8108f758d739c4aa5cf6b91ce4889ba26e7348974086729e5766e48cf4f2b3618e724439cff248e728ae4738f66907b244da1ad0232c7d9ecb334a543ec23e76b334a8c9ba864fdf645bdd3ee1)
(batch 7 7 12 0xaba7e3ae6ec3226cf18627ea364db43ad8644c899d59eb90832c5c227e2ae96abbac5083ca54a155841aac9560b85de08719d62eb44c84b05c631c49b9ceb30ca5a2644e03090ba974458087b19f4b4181e4de35d2c80c4d020aa3ee76b113f80c4c8095720f033d388fb27af3081276792ba7c4f5132fa0c4d8ab2f987014ab856621ca7966e730c2c4c16493729b4f0fba7cfd5780c257ed5))))
(branch 70
(branch 98
(batch 7 6 9 0xd51ae4dc2cc308530522e705f6a8d51ab4f3ae1623c7361a8c3ad9217e610f72fa05862551134ad473879a2d864b8e70ce8a8338c6794bb0d363cc7fc844467e3562a3cd833d4fae49d882a7b153ade63ac7f90122dd6691d64b9133cae47ba45cea7)
(branch 122
(batch 6 7 9 0x17e658f35ca447fac43557e35c974cd873f0d7589aa47d376184dd1f90ae5e6eb2c2508d55f901202a16194758d34618a732d0f5887da3ea1c84aaa86a7a7f1314f3ed1f90880d3cfba5db572cf)
(branch 130
(batch 7 7 10 0x32c7dc2465b0c558d78aafc44ccb7f820d56eb5f8a12fc4ce2233d42cb61aa40d761db4c233c71a7cf34a875b2cbf0c34b8c3759a4e2b5036db59650ca1bae7231ceb14e285966d14753d8e29a508e2c736c25ae3a4bf0da32a9d22b111e3fd1f4dc49a67136189ba3c2456d38a6c4de128355844d2658956915f8652546186d7fa85962843b93626cca38ac5aec1)
(batch 8 7 13 0x1965f9c47f9432fe36950c938890b2474b0d2a691437f9e63cd8218321b6850cd760bce7ab915630438ad536212c1718c7304c3508870a18ab9cc315555c257e554aaaaf1f2ae26e7675d0c4dc4c183014d9150511b6aac155afc0f28f28413f3b609adde7d885a76305570f0268da8739d3642d2e22c739b557015fdb4758f6618a1458e3559e62849d8c1456be9b08ba7aae0233c39e9eab4184d9e4388f3430678aa846793b609d68f02aced82679d613babd0e2a6b4fcf572d5))))
(branch 54
(branch 106
(batch 6 5 10 0x424f5136438bf7aaacb52a4b10c17a8c12c6120ab24c2f9bcc222cd233c2f33ba3da4f2b31567dac5c295)
(branch 98
(batch 8 6 10 0x23cc74aa260c19ebce6eb312226eeb20a53e269114f89a6ee15986920a915385994f989a4e19eb9c12273a857e4ec142d73dbcce753b242e5ce7f9e61a4810e67aa849b8fb53a460a4041ee854dcdc3dc48b066eb3182304608e52ab970905137276a77a9434dc48c15aef30d7276a74de0a4ddeeff1ee4189113b47a549dcdd66e1a68a7ae420dae4c572f311b52d3b98a7eff1fe26ec1848a748c145084de76b31379db052a182955cb867a9f)
(branch 90
(batch 7 7 12 0x79a16eb0b165bfc2ac58bfd2a6927e7fcc41829f7987503c88389a9c973d8fb3ad3e8167ae427c4d93ed7388fb509721ae5ca7c9b268cf4dcff19eab2e52ae103252ac12164aac4648a11430b58b5c6b9962859effb6a6246c4f9de9570d346b8cf5c9410ff38dd66ba7e0a1437faacd25044dcf22e5429f708ff1369f09dc6d0e7fb5d633d)
(batch 8 7 11 0x2ac28e73aadc2cf141384ba54b1c28234a4556bf14e5999e32d3e70b0454860c254e534719f6eb07ba8f4d7db8556c91c231c2acff65b867232cc1196719f6c74f84fdc69bbad09648ff31c5a67ea78cf8d90963bec39ce658556bf48ac45c8b923d8229aa1282204209d4a74fb060a14259c14b90599ae53d4e9bc153ec1798c127d9e1e463acc51d1e6391b4f89b0f74fa3d56c11661759e26c9f2ad8233c9f9fae5c2f5))))
(branch 46
(branch 166
(batch 8 7 11 0xa70b320cb2ab055a0e0a9f02ad06c14f90538586a10d7208c350ac460859b0450b0dc218e30d1e1eccf55c3d6233c60a7c8da6ec30e1598b327d828382a5461861a3d621869f3c8b119eff23632dfe414f39bb0c61b85422c465b3cf31c643d96ff26e6597ec31dee14aad49b9ea20cb5285ae28cb328ea77091f2fc708cb42d7340a5ca10a928596ff2c650c6c4c4e15993123643dd6e15a931548f5414e150cdd86c5)
(batch 8 8 12 0x244e12fc32cb39b9e6c31864fa36c11fe30cabb3c5993f55dd6b988875d043fce3759ae9f1e6285aec3828b90b21865959a4c80a3c831e680a546791b61a85c2b51d62cca170879859bcd0b11045acd2a46d42e16193f106276ff4acc4b90d3054fb145f8eb598b35492a30c7fd5d42186bf0b52a586b30c143eea9529e7f986a1b682765924d6ab316255860b9c17d82831077559a545a98a07b45541af861e06af0159a85c223c4a8c32ad2eb31465592e2549759bcc1e51e4a83d9dd420f242aac4ed0a4a9ed670114633d421019fa8c53dceb33d83ad0a9555a0c166a1a5d2a106a123c47906b33ca7d72d5))
(batch 7 6 11 0x658bf48ac4255fe4f8f327cd725c88a55860fb67a7c6bb0dc243c4c50ad758ad42d5c2618c35f8eb30c38d2e7b18667a2c5091eab11555bcc276971ecab428ab33d2a0f63850e8b50c044790e4a871a9ea11df5519e8a9d7433ca7d72d5))))))))
(branch 130
(branch 153
(branch 163
(batch 7 6 12 0xa726ccb17727e29d82ab11209d53b3d6b45aebeca78e753a6e354c7514aa8c08932ac7bbfcfe8aa77d82767b53aadc665b342a5962c6ba3ee7e139aeadafb1f6a716a2c53acb6784f92627d9629cb15a4a1d055632c9b9bd7582f5)
(branch 121
(batch 6 7 9 0x5b8a7136b727a4945bb06ba2dca7a8e066eeb29e8f94f5388f29c9b936c30a7a354ec714ec5a8861cdc57d1e4194ecf4e9372ac53881a884fa0c9ba6ca7aea7582f5)
(branch 100
(batch 7 6 10 0x55afccb384559c6cd09126d6e44d86112ab5f8c365bf453870b2caeaa23368aa7bb89332ebe182c70a7aacfe76fb0a90bf54b34a18bfb3a76a23ecbf17e2fce35bd7eaa156fb16e21cb74e8bba1d56bf15f5bb8eba226b71862dcc34e89d10e41b3556bf0cf1dd3acb0875587d24a9d5bb8eae1962fc9b5bd7e6eeb)
(branch 156
(batch 6 6 9 0xfb2bb4f2267a8afcf457c5bdde6f5d75d4457df655d969d1eaa78bda287ab2d9ef71eaa78afbecf56a9132be62a44275962541bc8340a758ae1be95d075b9eef6519630cb775d7e6ec1)
(batch 8 7 13 0x9f8c5afbeccb1065393d7196d65bac38506538c57d8e1335974f27eaf8859cebf33c5fb0c85a76abb39131d69dafc3aea23d582cbab82fd1361957670eb5f99617ee730e2757b5865b3c5383e922bd2fd46e71563059ef513a628ab60b85022fc75bec629825fc4c5f8c718f3b1d6e789d5c44d7e7d82fdcefbaf9679dcfc6297e0c173beebe3548a88d2f582c79dd3d2609f9d69d48c4c9d84db1cafa0e26c522a1564dd067e9da2611aab06d6086d1653a7375afc3789fd9d6b3d93f4d813f7f57e7e4953a9175b8d6f55)))))
(branch 155
(branch 175
(branch 117
(batch 7 5 10 0xb32c46bb25e632dfe19c8f619ac4b848a8c3e91a2c48d84840b5d3a732124ea6d6ee30973591e618c51f4b1a6d6e197b1ce56611e2ce76b109b1c4669942d8e67d5891a19a26cb34eac48d33addae93)
(branch 101
(batch 5 6 7 0x32458b04576dab18d728b6da6a7c6487fa3c9f609663046b8d760bfc6089d4bb25eec3)
(branch 157
(batch 6 6 11 0x11b58cb083e922b724dfa0b148bf4cd88d445f8bf488b727dae4f5665b53d4d82c5aebd23490d94486db4111abed44799516bcf526c11571574fde67a5e4609fad7a085b93e58ba464b8e8b15)
(batch 8 7 12 0x2722c49ca9ac36b9451835103761acde63cce7166305029f02a6a34d7fb0dee16f5d454c12cc6ba72576e33f498d52c46498c5f966e722a608e759a7c6494d7f8c13fdeec316a3c85fb9e2a3143cb5c4ebd58253433b0c3b89d33b9d6693bda6c3985fadd163051313f5bb8c73992bf49827d1e1dc64c557e93618c32dc61818c6762e35715bcfc5b97e30c4ea4c36a8eb716e9f7ab045fc553627c66a26933cc0fa66a4d86799dd671b))))
(branch 98
(branch 166
(batch 8 7 12 0x27cb72f646d7b4f91b79d3c17c4b418e14da361964dbf53e27c5bbac4f96ef57984ec445ba371f61ddc304f7ab861bdeba354c32dc549829fa886a992631ae931eec32a260a7ef60a7ae8a7a8bcdd6574c90775191ec30c1ae8c1a8a7d96575650a335bcc152c3136359069f7b84ed746a986334974fd4527710a71e6e220c378634fb2c27cc69ba38a30c69f1ac5b93ea7a8dde96ff192081a8add1a32451bcdaa38423cfd48d44c68c1bd9475fc5994f7ba8d8424d1e1cd4e718b09fa246a38507ea45e799358e159dbd3f3b)
(batch 8 6 12 0x3f430e961fe89a74fda8ddc1d691ae8c91d691a88eb73858d3fbed84306976517ab8854baec63aecb511821269b29675a8c2de96a748d75fe1fec1165a588130ea224427522246e229eef4baebade729111126c17988ad8d3e3ac252ebabdf6c20b3c2d8c22291b18d509d48a7d821e6d575df6a21e64f5834b08d60d44a583252240e36ae08dab859a4ec22a481bfa76a22dc3cd1a2dd23579ebaecb3b084a7eba123639e840d446a93e6042a8da9cb86cb3d03ab85774f88b32c849c29b46d75822c739237610e165d762b47))
(branch 54
(branch 163
(batch 7 7 13 0x2976d4e44e5af3d08b26dae7a84263741b68273656be167a38432c9b7089326d623851ad73d45593632c9b35d1b930cb35d1b77aeb042cb3b46dae2c4e1334ab18555833d8c8b58bfd97152e238c7a93ecb1c2b316622d6e38ccb2cd3ed78d98d42484dc4c38d7c28f5c6d86962cc3eb5c6b8abbdd9e7209b4f849a6d621eaa155dec849d26b8e165a36bb4d)
(branch 157
(batch 7 6 13 0x1850bf488b16b9d660d5c13ed71842fd2224dae8d6096d2af7d13b651e66b8e329cbf35f1a8d75d8413ee35956db1d04022c9b5b92767c48c1b2b5e96182d7ab8b2e1424d7e13e936b8eb71d5ec73d01f53e0fa9f116b75389d2c4c149b5eca35c798b12ddaf67ab87197e599ae931e622c338be19d62936badc1ea6b538609adae718d759a7edf4d)
(batch 7 6 13 0x42475a82bf1825be9a2bb415356e3acb0d2c5de975d2222dd1b52d82305d76516e3053e1364f96e7d58d35aef32960e355d8c4d850b8d5757046b5ecb4b27e74853936305274b6bd765216371aac4d94e71adcb689b3a6bac11622bac1559433053ecba08eb26c1169f53b04142e37580b6d70c67d459369f1d20be8d6ba4e96b718227ec971aac6493e13ec90c119ef63df173955b2e9aff)))
(branch 65
(batch 7 7 13 0x42449afc5b94d60846b04eb0b7b28b7bb8c911ab7a6d2daef3066ade8205f28267b1aac0cf6355b2e2a2dc74aac648749af8b08d17463b9863bba9d6f4b08955b2e9a156c932dd6ff07ad46ee4547ab04b3b987ab04b3b184fad46b93ec122a3d58259aaef613ed713eb306baf673771857a88d040deeda9f6b83d70a79bbd369618259a7c384cd8a8f5608cd59aad9747)
(batch 7 7 10 0x2da16ed75b6ef511925b8d7a8d746ba8aa8cec7e858bfeba3ac9ed455d6b8d72a2aeacde741047a553a1864f926d75e8971fa9b17e2f5ae938a87f9e6619ac749ae937589db5c5a93a5ebcd67651923263e16f4f89d17e275621f49d5ba0526d79d8e906755844aac8b648a93053ecb16e5758628526d77f88f296276a21264eadc9fb79021829baeb5de74d)))))
(branch 157
(branch 146
(batch 8 7 11 0x6496f24dae73890dbe9a5bc5f9af0b4447497e46cab53965638c16ba4ed34f17e6b8648daab718bf0a7849362753d48ba44f86d5594e29d6ef513a5e8b77ab5d822acc916ed714e2dd7e2fc4fa9d574316e0c940a745f96e6d55b8dd757162558e35b8e33ed921f62056e49ac44984ea056e5ed05ae1c6b7071adc7da9ec2c9049d057a126875887b5b95f53cb4d34718c638c8e2f4b52bec9358fd2f4b632436af5f7614fb5edf3f)
(branch 144
(batch 7 5 9 0x3eca3b8cbf060a4d7ad70e33ed925444b9474d6bdb4454b35e8719f6c9b6859b84bf28e28d92e32defba6a5435ea252ece1e6719af15ab84e5ff15a7945584629af65a38649f45fa34325c638d1a7d9b43fdc26491a4fb169aa7)
(branch 148
(batch 8 7 14 0x1ea9b126a3bec6397a64b8c2a426d6e4fd56499b4bd48afc588b2ac4b54084e89d4988d4dadcb136858a4d7ad722a608c99f9553cc88d1d661633f2ccab99a5882faa4ab89312e7e6d5b97a911361373f3e942c9718e72f4c951df6234b12d45aa0408e7b0b546a6d6e12e4dad5626d0b34baf5af6d1c65f9662fc8ab8d6e2cdce2af1564849b051514625dc617b1549d5daf1308d33440addae1f4668e33ecfab16484097a8d1022057a799927b08d48b9d8a554b3d2caa94bb08a19af1b122c1b4d1c798bd6b8bd2da324f335ece8b1af758a8f335dd6324d724583570c92fe21cb712e7d9ed6ad7b0cfcdaa7)
(batch 5 7 7 0xe316557e87472be44ca3dfec33f16645474a6c44d26b3639ae17b870c77aaad4f4f))))
(branch 159
(branch 148
(batch 8 7 13 0xe73fc669feab18a2fcc585adc20c93739662cc20dcebf5588facc8f9d620e16bf05f499563d8bd41b8d6e5d2867d8ab156e319a9b19ab31eabf0cd4d8931ce5ba6cab5f8cd59da4da2fc66aac7a99ab741bdc29c83106ab7182c5666789b14e5991f41dad6f6d7a866aadff471d642cc3216eb5f8ab0a11367d5bbacb58a758bfdc633df6c916d5e85e89736db5622d4b5a96a7045dac38d2d1abd1361265ad4b3d9b54eb17f85ea449d0834893a7b19a26c7b4eac43886d539361176b41a34205d65855f38cf615f3d9b53626c206967b41ad56e296276d66b0234bdb69c6d6a5bdd86d7)
(batch 7 6 12 0x1861c64eaddaf6b1c26bd1ca38c36b87dd1d2a2e6f50abb5a86ff538ff89ce4156598c953bec6b8ab7bb0eee3dc66a9ee7a08fb38c3dd6e5f8cf0c9589635ea7df626dc70916e3ecb330c46d3a2753671ade72f518646d6e1f671d45931317a13ec5a4cf75bd3a71b5ebf25))
(branch 143
(batch 6 7 9 0x46daef30835b8b7708c53cd8630c71a36b76bdac5e8e35891b2c74d7085bc6daf4714b7a94b6b9865dde635c66adaf5a39552f55d1873d28f6d608cb296a1961066a8459a76a283a3bd59f29)
(branch 163
(batch 7 7 12 0x19638dae2cb7714336e140e3368faa5a9daebd2e2322b329ed74d19613ecb7f94f162cb6b827d2ae162cf637391c66582aede2aeeea716267956cb7f8589aab6bedea3047d9ec4d9615554e2dcb1ad2b1b69b5af29)
(branch 161
(batch 7 8 10 0xaeb0489af4709ea89adcffa0867a543ddfecbafce4848b708f4eb05d61d6e70f560a4c899d67a885bad9ab7a086ba130b16f7710935e174fa68b72962d2d560a4c7d996cf2262269373913424f55bc6ebf2519e1825ec2dae7a8cf226e7af8e331420d6ed719e35c6baddd6cd0eb73c4eae26cab16267956cb12673891558e7122abbba9c8a98267c4dff29)
(batch 7 8 10 0x27b5f1822aa2042f8ee9d6ba4dd6304cf7fca4a0a734f1f629c9f13eb36b8948cb29eded72ee9cc4dfe4e513af95535cf34f45e859bdcd71fe678f555a9ed632c5999e2cd26c713665966f7af87baccfb19e858f71eeab7fb2c3cee62aed6a7a6ce69f1b))))))))
(branch 148
(branch 94
(branch 138
(batch 7 6 12 0x9d8b3a3b84a38e37f8c970cfc7f84ecefa3b85663fca0c3ca19664edf7475c8ff5690b2762d33b38bfdaeb110b30e8a1619fa870b988b99dafc1e48d58855906b70abb0bfd2208353b8451dde6bac46b946913eb34a181f6cb575567628761574a1859927579dd55820a77fd0c59e8a35c5f9665694ee7abced165543fede15a93afd0e3713)
(branch 126
(batch 7 7 13 0x334b90c3988bf26e83a8d22c549467859ceec614655ae4245567da3c66a9c5199a83a3d14889525892212f4b4ec98a767b2a298aac988852768a832a225cab20c4185519d5763a2a457238c4990653946c57f91129731495ae5d1fe29ca18ab9bacec6146912669bd766258ca8ccc988abb3a3e7dd1e8a19f2515a678e759d67459d9cc39ccfa19ae1d2244b935e97377f8cf35c598cf41d5a6bae67765)
(batch 8 8 12 0xc514658ab4559722ceab598e120eb3c45061f4bf648b32fc55ae5220e2e118a28cab5c8ef1c455ae56628c2ce96e1172cd41d1c598750be35906694b825c5f3acfd46ad6ad143c9c2588e1aa8e14445c97e59a468a0ff489871108b1e4a3468691267920d3a2cc89883a3a8d2220c7fa34e756b858a1733b19a89a0caf8b7b58a32acb3a383887183a2c248d29756b85ab3d19a44e1e17e41a75ae3bcb1acd1327e2fce32c6b366aac44df6cf0598915fd2eeec30d799c2c55969aa9925a5556bcee2325)))
(branch 64
(branch 126
(batch 7 6 13 0x20f4520ed71af3f20e1935f6bcec35d934317230cb9a289d8cf99bd5e6266c36b84eb5d93670f37a9965c89b1eab31fec5062a9cf659acad75b862996ff6491f1ae59d9ccb6187fb2cb903ea9cb34ebd59f4b1374fd6e738b3136659aea161ba442879acc8fa0e33d07a3b2c1ad43469e6b9a28e332dfe2871514e65b3c50e2a50d2e29d9e25d672871f59bcdeab1)
(branch 122
(batch 7 6 11 0xab30e2a28d9e514b3ccd3b4dcb389dd5d438aac5e64dc6bced474fc28eb16b8d79fbfc7594551c8fa6eeb58bcc898539969158b3eda8d165a1a8e1aec39f96d7f8a352ca194550e3e9bbade616a8328ecb29689a9c5949251cba92acd9e9d07d6198a186d75a830daf3f197432a2544bbd2daf377f85869747679371672a3779bd2c12f758fa869bac5e74d)
(batch 7 7 11 0x7994d21eeb85adc7595557626e707b5b9522fd3ac30899d74b1873fae84fdd64fdae7da6ad41345f44c41ba56e2fd423ccaaa8ae7538c327ea2afc9bc4eba50c4fd6ebfa68a716251b5cbf2e4a39619f955609f49b86bd9cfba3838dfe146ff6bd9e7f5d1422fc758a329daeb13ed356b15)))
(branch 84
(branch 126
(batch 8 6 12 0x3ccc93fc64cecafccca68316cf4d1076acf68e1ce7fd0c39e0f3ba2d8c32e6e51cf333cffa182cebe32459a46cf451666288d6bd5c172d52c56667d967617ecd24a91192d71626199ecb0f54ec30daeff4b85c9aef330c428ea328573eadd6632cb967d96968b1aa61867ae46bb0cd519e1d6634b438b7266c320ee75f89b196c30de7d0b379bd5629d18a1f62dce72ac55afec7454882ad7ecd648ff2ddaf3f)
(batch 7 8 11 0xa5d954d0f6618c39eb148985cd16da30c52e1eeb0b741ae67ad50b1186c50ab5cb567a0ebb1cfd3b0c9b0d2c6b93f64d449b861957639fd364a39c7593114e7d71b2471d1e8acd18651c53add1a4dc61d4499a3e3ae6e8d5189314e59add622cab709d535421ef3744d2ec315a35cc39f829d9a65a44a1a6a349889d4bac5fe15b3324c12641a1d5ab72aa3be9a588419ec50906b366d1daaf5))
(branch 54
(branch 174
(batch 7 7 10 0xab2c5fe3ad3f73a14709621af3f3ad1ab51fe11359a4c5966e52e26b770b1444c5bb5c44e9635e7ecd88c94a68e79f93f222b76b862bcc9ba7ee798898d2d3f29624c9b62cddfefd0b944d5a39c89bfe6e3ecd73a68e39cc935cff3867f15)
(branch 184
(branch 138
(batch 7 6 15 0x6a9650e75696375bf8b1596ce0a14d91ab733cd51aeb10c94894217ec93555a26cb329c6aafd628b58eda1cead0ad66b245b8b5b68e966a36ab3b15a0ad9899b330cdaa957b3ced4e16e588e750b3439e66abab6269bd0459d9a9b87ad9c85d84b5a776dabcfc26c26c9356b5d6224cab26cb31ae26e0e8315a35d6239d1aa7161b1cdd9b47)
(batch 7 6 15 0x2d46795573a34b1088a9d1a27e4fe97115bb14274b2ab4a0a856e79866d1d3f27e50c5b8bb4b4fd22b92aaa16781c51ab90bf38a749f88724d3f38ab5aaf506490716331bf8f52e4589562b5722b4c9539cecf579d9319f8cd2e40b1569933bab9ce864c42dcb198976962c7471aa35677574feda16ec59e82ceaf3b1ea649ff431ea35d679d9437fd2ecafd))
(batch 7 8 12 0x16e75029a7d5ba6daeb10b94693b58c9fac69b1725a5228d5b84dde61e76548acc51dce0f344d234bb2addc2c50b3136b13169ad50e1b09613a6db15067a34d5aa943046adccf4894370d2eca0ea3a51a6ad1eda3842fd1aa106bb856a3cce150dd69af517e3fd726a9921fe7acfe9a4f68e19f610b77aa8435dfe2459eb90ffa6acac9172d5a590f0b759bccb0d1c42cc471bfd62fd)))
(branch 44
(branch 174
(batch 7 6 12 0x2b4708ff1ff471ae7fcfc3ccc96ba273356c54a288d19632d1ac3508719de65d15623247fac433cb17fb2d5afd222386aa38470a356a47d33167471835ad7e222ab122b717ec9418bf3fc7088588aace75390b77cfe8a324898ab998d79fc464acd1926689bafca730ccb4896728e9fa6e89c542e937758739473fd1aa79fcf5c2c5)
(branch 184
(branch 138
(batch 7 7 13 0x284b126e32626ad1133d51a3fd75568ad5f466dfc46829d62fd3346a96229ce6adbad9c3f433e0ead58db6760f5468c93fd5b672c7610b19d8cf30ed76d9fd5c1fecb44d5a3342859ac920e8996a8d9dd545b67e2b5d25843ed4e7793165bf419f075693f4cc61d8ec36d5888d873c1ec7611ce2cd861cea73bd626adb43bccb46d559b47)
(batch 7 7 9 0xb730cb55542354b1ce61cfe22c509facceb4eb544e95a3bc6595acf4684996e67dd4a3b35aa28e9dd5c469375893b67d44618d7588ad679ab3fb6bd433e762c67e20e55d673b20f474fdaa4fc50a76d59e869324c30ad67865b3cf358bd47a8ef2dc4996eb39db56eafd))
(branch 78
(batch 6 6 8 0x3141965fd151a6a92517e3cd6665d1562fd2823ce8a166f3a88bf2dc79ac44b966c33a8d73acaab3d1a2c5552969fa8f61505aaf5)
(batch 8 8 12 0xb75a81ed0ab727ea5b854258bd41c2b1051d6341accbaa16a820d6e296b19ed4ea162cf44dc44d7e2fc709e56628eb35194732536d558864cc43569a28e49b567ae116b1ab5f9e84fcf69313f3da6e9ab15a9f428428c9fac64fe8aa7888ff0f33feea58d3fa2a9dc33d628a3314b528462b85aa1c2a307fa5daeb507129683638833dd6e5fa842c7434fec23ce8a1e7450976b93779d444d99747b68cba6ac5ea8d07d1965fd151a2142145d7ab545b8f55fa35421e66a9f429ccba2879cdccb7aa3562fd))))
(branch 174
(branch 34
(batch 8 7 13 0xa39377584dbfe7e61b847393f7f858a148d166679e56a15aa3b858a0ef32cb3a3cf4a3841dae7e4cc2aeeeb5cfe637f27e3855a2673107fdad4e77cfd92444cf0e141ace8f67a2b3443cc91d7331926bcfe232507d1721ce61afd13186e9489474fd3744dc28d62c545188522a6793f35dfe88a35724c46ba624c5fe3fd9e71568c927e648b9618ad679dc678cd3aacc2cccf4c6969f8e73248abfe6e8b4888fa7f4515a1f6e73cd0b311c64c53765bfd62fd)
(batch 8 7 12 0x8b1733fa281f5628b8abf4175221ce915884451a33d314fd223bd934519e649632532832cbf4e8ef32cbf48851d36ef32d6255488d1d67453ab3434962508f221e43d459984db5e7f119284993a3e9a4619d43cc93126a12e8713a89327e7b1aec33eb8566b516e39cc35994244d371674719aa5a6e89adc1a53a53489b04fa1667927429d373ba84ba937083a8ba45a847ea45920b91ce7fa9e7e26eff3cdd628e9b60cf489c551ac5))
(batch 8 9 13 0x33ccd1622c5e66a943554284519c50e4993f1974346dd455696544f7a1a7e8367ab4a0829d8b3baa85a962598bad9d43411222cd62234d55087fa467e166b1166910a7589f465a868f6166c542cf579da7e32c6698aa71364c5963bc4d9f6a73eac68e146d51728d172988b332cb94c4a29d262308e2ad08d3fd7233d5a4c4f508d25d9ead38898d2d3f1ea7fd0c498e341d464d893598ad3254f3b3eac6ea4cc33ece244b164cec7a9922c4cf7fd0ecafd0b17f93f738c3234b15a93b7e888a344fc274d225c9b9dd234b88b0d8a2c4b90898f67d59838acd6a1673b28c9b5cc45ab3d)))))))
(branch 136
(branch 146
(branch 157
(batch 7 8 10 0x29ac928ab08eb33e7a102b4dbc83d169ab51725f992609072dc4aa1c2ce96eb4e8eb0f3074067ad50599cc5d5593741d3e2e4b16b8fb166b716a4e9612fc1e66e83acd2ad58086b94d14f450d554d85f73f64b3427eae3cc9f93d83d8e8255cb7cfec2217574feaa16ab10b358afc7181628f3e88f3cd35aecdb49571e76716683d8c19367b7cfe8abd)
(batch 7 8 12 0x1ce5ed547d9e61e6eba6883b3513af8b929acd16fc58b9b386195767669aaeb2bf13a0d2c2adce17b5117b451874b79852d8a6bbce9a05eaac7bbcc7bb9d67451ce3555628a1ab51c2aaec6cd16e5eb5ebf370f344e9635475a76a226c9d42ce733cf3a78fb32c6aa266bb06bf331ce2fce72ad9a5e82fd863ac5fb0d3b77a685eaac33d3a3dd7afb0c94d8cf325f62acfbb1b34d70b37d89b5bc4ebf3f))
(branch 126
(branch 152
(batch 8 6 14 0x16b1965344fdc58affa586bbfd459f8a78a7b3d2c256ea12b753152e10aa925557579dcf40172cf4add4f207b20f1f4d4ec3e969b85faacbd0fb4f9af6b9f82f52a790ef4aaae776f14fb8a8a35e7e16e1453e44861dc4f34e8e73cd52c52ce59e96a79e695baccc1df4b5e8b10ab20cfb438e332d621967566aa410acd2c5c617253b35f652c71972cd41af68a2f45897a17b6d55572fb10615297619621747558d56cb4a8bd1c665a7c6597ac317a8339d8b47)
(batch 7 8 11 0xd5b6d4480a8e2fcbd316a3450ab2c4d7798cb06a8bda2d8d9aabaf8d54f4589aa12ab121e4fb570b519dacc3fd562c745afcfc1f5923cc9f4ed8a254c5668bd35ccb0b7b289fa968310652cd6974fb15ff4d145658a2b3429e9729eb3a8e95a88a5d1e8ab97d8b0c4cd717212ed79d8d72e69f51172a7d74a7cf42ad922764d957015c86aaad7e26d3b628439573b05d50eab80d7cbfb0b477dd167f33))
(branch 106
(batch 8 6 14 0x3eca7a8eb3107a78bf2e45c9622e52a7db690751c66947335f74f033cab5cbee8e3360367a88eb1f680c1d3a44c2a59afb53c5f828c41aad72fba3a03679fcccb68c57f8bf3157a39d4717e4fcee0e157671562544aa029d335375f9f8cd13b3928266c0439d3a5e99b4759cdc9fa8e58cb1cec26d3b2acbdb1d1ca8d7c546be9d84dd1d5f05c8fab326ec6a8cef0ac11373f29624ec609fbda6dce61870acc13763544f29f9dc1e6e3ac41dc2c526e52e0ea7ae41c75f75ce47da770f172156bf1369fae4afa76c14ac06673d)
(branch 102
(branch 162
(batch 7 8 11 0x42c7d8e73ec7d94eabb5cfc5faaea796b0ea42ed6bf9fb24b98832ad96718ab1cf072e631ac2aaec6fb9fd1c5492a4e9c639c67bdc4ed4f3f7d861c1c7085f907675b853d9c21ebefb55cfe025dc73c1c838cf20e67ad467aad2a156fb5ebdc419361363dd9cb38a326c3da9eee877dcfe8f331ce30ce72ae8e2f53b0cba3b0ca3b9e0e57d3f16e61c04559062f420d7a9f30c418eaab47d1d6737)
(batch 7 7 11 0x2e43aee235d728d055966b91569da9e1e3fd3b6bac427f33ae8b318701a888d2f55da38b32ac57e669dc3c61c06ea951d2276a3a9df6659727f85eb5e3615f4ed3f074fc9dd366eb50a9136b7739470ff9bd35865344ab849fa0c9b93698a0ee74f8b1d7ca7a6f7118627dcf075351ac5))
(branch 94
(batch 6 7 9 0x16e7fcfca3a767b05c9b46b9f8911f4b9838ff1ae7fa77371664ecd6b94b94d296b5cc47f9733f41a7c8d8ff9b94b46ca58b3b1cde8e35d071aebf1222c8f75c8ff89a5ed6c3)
(branch 70
(batch 6 6 10 0x9d089708c32dcf348cdc26d867394b18673a6e7eb9057cff9fcdd135b8f339cff1fee1539641fe9d95f89add224ece7136f35c84d86b4fae5c26d18628c3ec9b9da7c4f9873970937305e695)
(batch 8 6 10 0x3fc4dd66106694ad9457e267f93729dc2e712245891136892267b17e739a53a2364eb9cb24ec55d4b89d944dd3655e26e736adc1b53657cff418b3131a794d9ba0de63fc4d9e6b97389d8839889ba0daef327e3ce62ff2e829c4bae435cdee27d08b26d724dd0632c9dcdca7ae4d66d07d166979da55c29f13fa594ba39079b84acc5e612a5fc6d37a68b914bb8cdc9f84b9f66e9d02cd3779ad43da5cfa957085fa743fd2e8912e53445dc66e4e9644f89b9ceb379a549b8a5a5dfe4dc6592effa6aa4bac3)))))))
(branch 133
(branch 146
(batch 8 6 12 0xbf2ea12aeb456cf5529e1de73d5c26dce4557f4fbeb54999090ad5bbae862b45cb9c60afc38c40a429babade762d49d2b45697ee76494b17207949906c16bccc1d2c16b86bb0613430d72fe2a296d760ced7b651434ec648c9668d73bd7b4f8a89da86ad276cd75d0459e9635e9e31c49afcab0da296b1ad26d4dadc2ac484da9b5b9557184d9bcbd6bd5c3bd565a57e2fdaf4f9d82fc835eb5c3dedeb396f30f678484e9e45f906bd6ba4c424759af0f3cade874d)
(branch 138
(batch 8 8 13 0xa7bbca3a9ed73a4a78ef35cb2ac2c1a38be89f325c65345b52eb96bd5c35d72a28bf35e9b6706bbfe9a314bf73d3e77210cb2e59a0dab932d5a4fc4ed7e71b343fe864a93f197472367fd3ee2276d71d6bfb2ab59235cc519631c63d1ddecd7084f90f498ff418a3a0c20e86975cb5ca7afc4fd46e317e559675ac44906b79f85195683a3bbd7b312aa4eeae2fcd52e43255b65a78952e4ae8cd2e6ae31cef2e6ceada08b6d3c356daaed1c6a82436daba8739468d7568d75ed94a3aae35cef15ab9b3d05823a4326aaa0afc386aaa3bbe7f33)
(batch 7 7 11 0x1de4c68ee12668f85bc04ef47e7e09577b844a972bd98d0432c70a0e8e9fd34ab8b3bbe664fe8e2ae5867eef2af430ef7583ad3f77d8667679d88097e58470d9ddf3b18a255018f9c627e256ae4868e518a5921aba8e952858ee177ce69ad5)))
(branch 127
(branch 155
(branch 166
(batch 8 6 15 0x2cf151ee3dd86f52ba6bb343359609f4a84fa6cab7bb05ea28c830813ca6c274a30fa369e6964fc20c4e93d36a6d6e20495539e4d2930d67b9963cd4627f1527aeb53a34ae8636598226dee1ee9b9fa7d8ae10a727ea33362a454cb1422a522c57eb244b98624d56514b5538a2acb4b418e92d40fa7922e77156b87ba24951565188d538894fcedc611e538f2931224f94ea313e5384693f875dd268308d13a4892e9f499861c21e52297519ac25c9f0f213ae1244d68d4984697c9751ced8abd09b5b98220c6b0b73c92a9b1ea15289a889d13f3f70a8d8a1d69da8dc6d5)
(branch 160
(batch 7 8 11 0xc975d149eb542ae7efd055dee72a2aba2bac1a88ad15b5d1024a8588ea9547893568f7484dac1b2bd49e88966864a6ceb162cb568648a15bbac46a7a16e9356a6ebe0c12e55d46a7a9b1634699acb708a1d7cb3a876319a568c91729f27a5c5674daddc7579d84699ae324258e7a50d632c68b2aeb0a860864711a67b1a559a8324258e7a4fc49883285c7570ea11c6746ae363669b55715)
(batch 7 7 12 0x27ac50c5a2a7ad52bac10ab19a9e8539468daeb2dc3152ba3567a0c5335c21b562cb8adc4749361aa5ece4fda5826ebeb11212544fd753665b8436aad82484b19892108f58aacbdb2e2b652625c5ea08f58b049088f58cc435d726297afdb29650ad1c6bdb2d5e2a2f45e9aac51c60ad6a992a329d8aeb16784870b34b1b1c568a1c2c506b26d8ad50a7629aaeb04fb54718e1629af89abc567b3b)))
(branch 152
(batch 8 8 13 0x35ccb36ab426c27526d729c15acf47a5676f50cb1966d568cb2b4a18d79fd75ea10aa72765591361a5453e1e5c68ecb7ed0435d1351c28e77651074156b242554e20ce7568d715a9b5356e10665ab4538cb8dd353e20c36b5ca3b162a1ee26d5d58855b1c2aeeacf4ad0c90a8e52d06d72425054da588b14156d2e7e2b5210fa9084e8b127cfa56dd52b4f9da9c15621d5b4da58ad2c44398eaba19212c68ecb7ab84418e352d1638d5638d431af4b46e9a25c9f39c62a9afd058b5cb3d56fa24cb393d1cec5a7a9c28eaf13b88898712b526d72aee3b2c5676bd)
(batch 8 7 12 0x89835e8e52ca5d0ecac17094fa6bd453dae1af4f197479e93f4ec24ca79dd3e27152360bd6b8cb17ad7a7c6e7a0f56ba274b0d7a697b08d53dae2b4fa0859ecaaebd4b3c542c596156b5d36373da38678adb2bd462d34a094d62c541aac5a68d55362a9b0b1b2853af69a2b459516bd17570cf46695a53d045686297b4f59d4f4d8ab5c354a759dd6354c917a64aae2a55cd704f9bcab5e9ab7f0672555767a6b8c27256bd59e1cea326cd714622d4e1c2a7324adba9755b6734f10f2b526458ad5190f18ac92b53622ca317a58a4daf578ac4e7721)))
(branch 121
(branch 166
(branch 155
(batch 7 6 11 0x10956b24081b0aa27959af464861a76951c252e12795994b1671b1564db05ded50eba28b309d479674b0931bc318d637d2d3aa308f0da5e9e6773d70b14558d56089b23d86314932dd4620cc318620d56539e4b7a589723c35cc1a3d8629d825758bd4324bd192c56b846aacc52dc23ca79d8e64dac5eafd)
(batch 8 7 14 0x98bd47ad1c98898bd696ef53c988c718eb114b6394b58c95eb431dea39313dc51d573da7c6c3158e3d45bb153643d4f5396f2434721f4f0c77a98a5e96233c2da4d4725dab6759825c4b9ad4ec72374f0a75e893146c909753af6ca468f558d1dae53c6ad5c5998e1aab34bd9ca7945ab84091a649ac649ec97b3a7aa705ea9cf627c572dd6687dbc639aa356974777cec0913852b638a8f70fd3d55763a28ab1ea21c7728d3675d5d47019267b3a5557630a112e95709ea20c9575dadaa5b47b8f555d3e362c46195628e8f46c53a8e4aaad62f5988e12aca3c6c1576b708e1a3b567b1f))
(branch 160
(branch 122
(batch 7 6 10 0x1e455a6ec10ab99a6eb90b905d90aad82ad14630c5cacc20cb35cb052a9d11f5c9820933cd9d1f48566d5075a3c759829b9b92a5c86091eab13a24d8297137b2afa2e45cd1eba79569434cc7794e5d52b310c7928c79dacdfab1059d8e5cccefa173431871f1265b95190cddd68d)
(batch 7 6 13 0x59e762763e06f518b94ad9d219bacc04eebe5d2770ab37088facc0f23d9065d59d1d7275cf45c9d72526e1aebd98bf4a784ab248d1aab3212ad15a46ae6ce172d59e931262a2817ae160aac60a6eaf1f18e9ec6c30537337788dad45a9622e67a8d063973334691b1e431cb999d75622e642ad11a90a7a2dc6b11eb110a90a0c2c502975caf5af15))
(branch 157
(branch 106
(batch 6 6 9 0xe70c575cdc4b9923168e9b12e49bbc7392e26f5113759dcf452ce7ab3d020fa3f4f2c71de9728a90825cfa55cf2e19ecdd2659c8a93759e8b211623d84792ebd1939b92e9370cf68eb3)
(batch 8 7 13 0x15b153f4358d719e6b468c10d69726c6092e9ba9c3e91ad73188d0f64994f67a551e35d373c89733cb37ebd4778a3262a73bc4b9ceb35c83d93eb9167651262e52e1736590a7b156baf426ea362828e2ac5538fd778fd16251a37156bb245c95a485660934ad95556084a95b659891b13655545538b3ce5ae8d1665385cc85aebd8a8c1172bd28e39d6e2cd2a2347b53c4593ae7539710de35e244d9264f91a27c49a9d2ac19bb167ae1))
(batch 8 6 12 0x9ca6246daf150d7297317e9091168db5e2abd11b6b8d77e88db5c98ab4fd06b94e4db066e1ec47aac544c1b3a6e66f5589091377ea2ab91164de964f636d75ed942ce6e2ce363053718250c23d86b3186c14ace426f5d60c84a2890ab6cb317a82128da2a6c4cd1a4c57a9eaac53e7b1b8ab84167b6b862a2ac59c6e8a3f447cb34adb5ea146ef115a7a6e6608323e96f51eb6511602bd8d1f4b59d166e202b31168d86091bb4a548ddc69eb911b8a8ef2424aa6d822acb1cdd1b59b867ad5))))
(branch 115
(branch 160
(branch 106
(batch 7 5 10 0x18e60c4ce1054a1d92cd226708951b53627f251d6709154fd9b337da0ead12675825458ab53737848a3a5412a9da29630de404f3579ecddc2b311627445ab526275364de12266fb28424d5b1566afc166bd5195219a752663ecb3a39752a0fb0eab3a3af50a28c4aacd029288988097676b32764dc1c90bae7ab9)
(batch 8 7 13 0xb32ad2263887126915f8a31469b1f6255371b06b7d835a1435a1d36c764c5449459a7487a8e9561bf451c8a915494daad7d9c246d313ac46c51b1d124a943151254e821c8356c558e15f8ac4c46e2a9513bafc957e4544387b4ecfd4efb64b34b588f51829dc33b5994f2868344c59c94335fa2ce4aa324b3d74889d1453d5b151232509da45662ac568571ad233b8aa8c2259a56cf57e04a94f3f51e634515514f4798bf49993f17f4f58d3319b474a94f4ce260c966cfc1068966d1d4f150a766c95f649572bd))
(branch 106
(batch 8 9 14 0x16628e2715544568a1aceb944e72146b92fcb380d14568bf12ab9172b380cf45c835ae5465f96619eb13144f899a5ceb51ae44da2abf09b274be53cce4dc519734f4f91353c274b9abc04ae16d2760345b789ca032567acefa8113628c8b26d7e1173708b9bdbd66b71468381d66b21d5aa37d856a0e6b4d9150cd8aa8c2362a9b5fb248381cece4fd46b916147b35f64fc7d98b1541d36313454841747b42a0e5ed2170cf56747)
(batch 8 8 14 0x147989474c52b1519e8392521566fd05c94ecdaa8a79e89ecdc66902a711b9c91baac4e2a43c47916ad0272b18aa2cea28c5ba2d5a7d08b5f9669124b091072a20f28f8388159ac5fab9b2af44d8eb538ad51df6137478384aab40de9560845af55ac59e851e6eb309ba6d6e137375384acf566c58ab844a9364fd4e2b4bd15a29d7b65929551135397f45035a457e18a425468117e7d9cd4ebd14e51431d46235421cd4f555fb344d8bf2e29b8d89b63ab62a0c75193653bedfac9)))
(branch 122
(batch 7 9 11 0xa3d155528e2c4959894f90d9435ccf5895a18a5c8a34edd44ed150221f752b42630f0deadbad049b90119eadb3d152a19eb90c1abab6437d13a16a33cb34ea0433d5a59cfb2ce8e95a293f5d68204bb0446b1d265bc4c25ca7b5967a38c12cc60a9c89b1d26959c83ed4ecf15629e6767ab6436d1569b9375183e8851f54f7512e60cdd6215c56a9c9f13e43d26a3836a4d1ec7079ba98e51d3947b3d2b4d)
(branch 138
(batch 5 8 5 0x49cdc628c59ba9c5c89353c1c8389e8cda6c066eb3)
(branch 158
(batch 7 7 11 0x9512a5ac05751de0fb559bc931de55d4741d3759a7d2b4d28a23d6a0d244a4c558de9f4aab44a95751d4e9b8d717a34ab6ca167375b89d28ea74fb144b90725d01678fb3bd074dc3ecef4b8b5254bd83ab459c05261f63ec9711e4b9f47959a4c908cf242b3b8aac2ac909e5667da7e8e12e1569322c9756860c846096536242972427959bbd6ed5)
(batch 7 8 11 0x4dd073ec4a8671cc909e44d8895992a47aae8e25c51d372b8fb3392eb321ec74983d8f2a104b9f4da9b0971e4fa1f4ad36acd6eef09359a0e12e4991e25d66bd09759863a4d4755a54a696656c85de0974ad9c9fd1df641c5593e25602a71019bacc539474f8a726d6e59bbc67a0ea3bed9b45)))))))))))))
(branch 146
(branch 115
(branch 131
(branch 126
(batch 7 5 10 0x2f4c319a4e4c94d82fd269b9fa6729080a74810a23c936b90a09e4a3b7af6971d0a107952b1456af54e32464ab429452a3d5abd0f20f2bd53ae546324649fc294c53c88164a9d361593ca941e4288f27b19d7229d4abd09d5c93952b3d673b)
(branch 98
(batch 6 5 10 0x98b2414e9b5299229d7b590955284aa6d93010cd40875a9c915eca457e9609b5fda6771d23a13f3d91349acc878cd9ba7e9baf8a71929fa6e5311)
(batch 8 6 12 0x3347688ed2d1b3ad92ad1375391d51ae4227412cf1da588b3ae6ebf27e2949d02cd4d92ada08aacfd3727f1d13a56a3a46d377694f4fc18d72102bf8ed2edb41c18ab8ad3b464b36a3374fc618ad15b6d648ad3685fbb4284fecd40d4e520ad64901212c91031d5f89bded866b0819b992324368cd275024b5f9fc618634246d2d418e2280a74ed16b1d5fa4ebe09140502bf12ac915a2059240495084b34ed649678ea02815f9fc4a94a4084ea2a9513a8164a9e769b)))
(branch 125
(branch 77
(batch 8 6 14 0x98a9449ca457d534fd5184cd413e916293a1d64dd313fcd45a98a4fd3b1106d5fa4cea2fcb91fa4ea0ac513f55b35022fcb31d62fe7f092123ad3a2767f116a9054c497a7f111054458a7d13f88a74cd282ad52d546386a8a152cec44ca149903292264fdd70562ce454d7757e6a4c6221ab3506d2745fd4d56afc467e2d49d3144468aa50bf2ce12d597859a2ad50289593ca9d8aa59dc047e95a4e93b9f98a42484a7e2b67715af8ad10921315af856cc4eb94cdc988ad75cbc2bea58496d3145f95b5f8acecfe45444cfd262825ce6a3349d13aada9cfc2b62a2b66329056c26624262a274819fced4ec9)
(branch 126
(batch 5 6 7 0x4dc0895ed559a94cfc6488095f0ff67a0ab54b3b)
(batch 8 7 13 0x20a56a275f0c975cdc28d723ad7e33ceb56cbc2f5463245fb5484ab5261aa5ed6484b26762f50994853af449afd3982882c4d3b0892b677090ad9b884b265f3120acf20a2b4bf15ac984bacff432020b382c4c52e2264bad094e8c95e92f1775ce7e32459d7e262ce129d09ba9d92cd3b875ad67a2be731d6c92620f74ec267e75c057e29614a67a9ea60cd49ddc2f6f6eb9b95d5a49ea7cb4bde7e0875fa4ca503fced5649b3ebf0956cd4444a54159a15aa514ab39d8568ad45526bf2726495aa715a4e4ada595f29e76b38989f9159db248092926e9f891a5c1526b315a5ea52294931033982a9dd6c5)))
(branch 137
(branch 98
(batch 8 6 11 0x4788b53a949d8b313a3c916a55ea249d8989b66a2053194a6c5e848acc9b116bd0a126e72d517e53936c99d8285025ed544886d5091b1933b4e5029b19257436d4d262457aad94c54488a5a6c5fa7aa11222dca5a4e7ac194875a8444a7ac19c8931224da7ab31660cdaba6c53d4d02286bf2b33d54d3aeb14e46d5344853a053611234a3c9d9ea96a30509d1fc0cf1da7acd3627424d7eb4c74295164eb269711)
(branch 77
(batch 7 7 11 0x1b4529534a4db3914b4eb1c2756e4090f52b343a9154086a85f16e52829b52624c812750612998b3498bb44a8a140881277312859b15648498f704b38a4d3ab316b318eafc66840ca44899b351d62c54aad84909276220a5af94f418a5a751b36d549495fa087fa8c3dda0a26d1ee3ca047bacc52d4452e8257d67111675bd579dcc63ab9)
(batch 8 7 12 0xbf75cbc7599e6191d54ece30cbd0ee53ae4bfbb8c323ccf2febf4b0bd5f8cf19e4797e4b0bd5299f3b07f5e85e92c6498d7eeb518c131c1da712b6528eafc122bfafc6d260ee4792c244ad94a0a9317aeb09caf44091d4e57a4b478ad35ced67430f61da7714bafa9e8f6189da94eb5181224eb3c8ed7cef4b0f73b5995f1834f4e5d252d3b0e256848d7e3645b049d85e92691a5acc2862f48718eaa9db785ea8ea6eb5fcd415f4a61f4b3b85ea2cc74481ddd6a312f3bacc2ce476bf333b94e7b20d720fea307d2831549c6ca0859d7e9655d5f9da2ca988babbad7eb7)))
(branch 128
(branch 155
(batch 7 6 10 0xb34454128a84a22516829b04ec443f9eea522a3dd4ac315952a6b094dd7c90a82546222946aacc62c445988b30ee735a58c95042cca7a58c930ee73575bcc3f53d528d529ea50bf4893a2bf511675d56c266a0fe5aae45b8b34da949d88aac2e41ae12bf0b784acc274d68aa6daa29c4ebac2b62a9b648c1314558fd15ac545a9c2b95ab30b9314fe1595958a79538c57ba6d4b3b)
(branch 161
(batch 8 7 11 0x13552a3a4754e9314a33c938e87757c2e63acf25acc518a367c2c5c8cf538479aa23d4aad59cec5c8b314f9a93f9e95ab96a93d12aad2821fe6aa726a9dacd4a028cd5826d29eb927aa70be9eace3aab0a78e99216ea72cd4a6284aa940a3aba3d4a2a6506df3d16647d2d57353255aeb0eb6285b9e42ac93a58c72de5e75024d667962a063a0a29d13509628d653a7912655e1624ebe263350f34147556c7528ab21ca302c8f52a3c8db6913b40926b31ee5b8a8a4e3b3f6a89d296262c79a8eb2952aad14a4093f4ea9d929b)
(batch 8 7 12 0x1410c53ae2227aab16e55bae3b3f09375cbc5298a13d8ea9d6f3b116455314d88ea6c43bac2cc818e84ea5622354ad9aaae7e2aceb15675c743ae22122ab156eb8ecfc5148775cbd0b16e2de120629ad3aeb648c9166b70d613ac575966818eceecebf16a2e5fa0b9358a53dd2c8e99252ced8a1860c33a8fd439ad274b10f0b04e9ad021426293a811aa8745cec6089a9b436cc616ab5f83c93aab15b3118e204d52f633ae5ee314b953852b0c6490215a674994f7b8a843dcd5398cbc8e8b9a094117f1d2220dab99a8bf8eaae973f07bcd5aa274b922ac5408288f2c55284eafc5853aa764ced374f)))
(batch 8 8 12 0x106bd0835eb3482c24c3055c16134325e2cc59aae877309320b3f13a144a110b5ba059aa5a1a6c859432e45e902cd5593f4d8fd26a7513a66a0522bf02053b0982931544c176853966c5528a5136ed1519fa762229655a766b1da5e9fa4153b62a9c529729dacc98a22828b97e9da3b4a566a6d3f4f2762cd314ec528a59d8a53b6629ba193123624cc559b0e6e5053526c2e54e598529db154dcec4dc2e9f39026e534b2164d8335374155d0e6211655a9c50572b314e28250556cd499311034185a6e9f0f)))))
(branch 130
(branch 117
(branch 155
(batch 7 7 13 0x35c9e864c85c6c5099a3c266c17aa6c99afc6487126c5e9929533b8c9ca1ea7a9aac3244f4fe24d3d53af5ae62bcc0fecba98cb2cc50952659663a491629deeec30284a93b9466b2c613aa96584ed8c911dd667f618e326cb18b0d2c74a83633bacc545635990f3ccb6b24181aeca5611893cd4567633bb15272f0f530de6062a45c6d59d8aed0cb1a6c58cfe2c73d59ba42cc489dd3ac538e5eb7)
(branch 151
(batch 8 8 13 0x6597e2fdc61f69326c618c521f511513161ed549acc61afece770a326e26325f62744cd36c9659c64444453a1c522bd13a9094354502484a9d46664a4334e21acfb512221f6a29d15138921544fae354b257e8721659d662af0f8982a44da063a5bc73aa8a12a481b1d0c1dec63991d599360a35158c39a82a8dbe8650d6189a757e121546869b276b19bc0de912a31d518b0ac60ea58551229dcbd0e66daaa44489031d4eafdc6b7)
(branch 159
(batch 7 6 11 0x79847afd863ed9e770f3a18ab30dd2266ab33df6266ab0a9b9b0d7e8710e0da5fd4d3915138c7556156e30bd7d8bd71d4d3e1564e6a6fb67a9c49936718e35e8c59d8bd27c5ea4c598bd4fdbc4d9672979b5c53855a9c93598c32531d5fa264743d94b50e3a810932f8f63b97e9d6b955585c6b7)
(batch 7 6 13 0x14e5bc4c5bb5ca99510d7156a7a8d4e723cc6b94e4dd4d0ba0d9c5b8ab136b738c1cd6ed7858cf0e94d97eab0e34f8bd17a33b8d56a735ea743135678b76ba264445565288a7465a26c11960ab8ed4d7e71d46662a2678a8b8c718e6a755d4c4a49d5b8b76b807d458d6475ea7c50536b715143aadc70ba18872dc13ebd2fcd6d714e21cb75fd0c5b8274be3dadd4355b8e7757))))
(branch 103
(batch 8 8 12 0xc92868913f59d8c9793f27ea713fb1a866b091394985ace49cac2c90b0aa28164cbca1827672326a33fa9a0d4e07d4ecfc97a453959c4c2866a7e852a244ea8455d3dee2729d23c64a1c254a90c62a4fa810c61fb333da759287a9e263253d27aa7cd6121513ba52b113a548a7ccca8aa54af78eb2c598bb98f4b898fb978c12c449bec499eeb316a58b2caba18618a320d8f1321e3ce9ea7151a79eeb312f59962fb10f4bc55d0d8221e9d58b2e6a121545074310657e2620d135387747c9797c948a124487a76bf1359d2d6ef5)
(branch 159
(branch 157
(branch 107
(batch 7 6 10 0x5bcb326c3f68217f6d9483f652651624ea6c26d625ea3ebe9325253ede24d7e7e894b24b28c119a9aada6d94ac5368718a7a8335623dd6a8f1031b4d8fb71a7c8d85fd0449d86de04dd9e96a709b17a652d97e9394824cb63dd7c49afdc6b7)
(batch 7 6 12 0x133899f6156a91f6c95fa1c4757e2ac4fb15c626aab27d397dbdc26ac12fd5644cbd3167259ce31ea7197e932ae3a2fce3109409c63f440a6d5638c84a52b3a6c62d84f659d0efb648bd314b326cf52ac318c9334cee32a6bfadefb4fa9c4895f7a82facc8884eba4f74089d354da64840ca63a9b5f862966504bfd857e46d4f654ce26181506ab5f2de4755628ebf8b14d166bf588bfb0dfdc6b7))
(branch 125
(batch 6 7 10 0x324205929b848bd3147aa0c41a6c6289d608635ea4c58b8dae21cb194e3250e0db6d09d64a9d370955d4c24daa21ca717e16f584f69d53d445f9360f6c553c25932f)
(branch 85
(batch 4 5 6 0x2cd5217ea926d0e1825ed4e12e9)
(branch 141
(batch 6 6 11 0x6498a9b35c8f82cdd2629dc7ad7e6e5b4c52df356bb0c35e3e09ba869b2ccbf49bd44a5518eb8ebeb709b0a8c7d36b72cdea2ccb71925b63e9b16e26a6b4f8a0aa3834dcdc18a9f35d2daef3)
(batch 8 8 15 0x3d430502d716264b8c64829ea2e38ecbc545ea545c64a4a1bdc27436a45aa1b5622bb394a5415463ae3afadc16ef56a87bc7cde1269cbd66ec314e226815b9ee7989ba7c2cc9b4ea26b702dcda779b93747b0dd254459bcc47966272a106b4391d3bd45521263546f7bc7536c30835995f4da72186b379859ca49ca8244936d58eaddea1fa831269b162628bd2a2b0b153e294bd0ee930389ad3a9f59bcc2f526295fa1eea521d3613c5097c7b04393f6f505617e93d629ac36a6d3a1ac27cd64d89b50a4d1ec3059162529b4bd9483dca49b2bf614081946d43a6c11ebe7b03c9421ec6d32a4ebe774eaddaf4b)))))
(branch 96
(branch 122
(branch 91
(batch 6 5 9 0x43d666bd2c4dcdc6b913598bf2ce361ae89d2c4e637430b26bcdd375f0a72ce962748111fb09b49ba424dea30f1031d4dcbc6b855a9c7ba6d4a2fe273b)
(batch 8 6 13 0x2c46a8d758a4c9f10eab0d723d4a17e30d1e63295562cca116623d5630cab8788f196634fa15da24cc31624ed3e61a3c89865a7cc3478bf2ae86634ecd43546193ea54a831daf4b09ba4d1eb5143a984fa26b29a84743c50c9a9f40aac50d374f93b57e72d509ece6a62be9bce463c3c47ea68d9395666ed761a94da4e4879aeb113943ea6ab133505518789b8871be3f5326f5f6bb0d3a24c36aac9ba7c16666af859e8259ea2c79789bd44639571f0ee4dd8e9313ea7a9c3c204ba9654b397686a94b5f27a157538fd045593a23f535286ba8629d57531ab2f40d463a9b))
(branch 116
(batch 8 6 12 0x2168f29ea70a74fa6c8794e32c43dda9b4389cd3c63cbc43dda9b4994b4ec43d393698e2bf0f4ea6d6f130bf3695626e6d2169d5b8fb23655d0d4f2baac8a59ecdd3e2bb5326eb7aac240b33acd5da16e772168f16eb32b294a6cda2174f0639e86d3b96f374f85ec4c638b5294ed4d88f85d3d379cb0c0639aa7c9da4c296a694a6c8f91b47c9ecde6ac314b4d8bf2529b5886523c9486fa9a6d4b0b27a26c4ed369ea9652b73689b06f4d8810da935fc2c28526137438593d9dadd3a56443d1f0b26e2949d5bcf57ad7)
(batch 7 6 10 0x23a9b14a42d354e8c32aca58eb2c9ba3646c9ecdd3650cbf032a54da4ea6e7630c4991f4f2fc2749558843c6d4a9b85b5c4d813733a146d4fa6d424eccb1594e83265e875fa6cb789bb4244a727cab849ae2cc9f6289f24d1f57c54592576132f064cbd264dd3e35c9f1ae243374f9b6da1ee9f1ee275ae93afced36fb)))
(branch 89
(branch 157
(batch 7 7 12 0x11d27cf322617f69b3b1cb391338eaa4a63ab713918b4b499e616cc54f8f547556162b79ec79879a3b69a591d5f92150569afa4cab6396f0c7a597e4853dafa4c8893a1025b8da7daf4f1c66b8b1a4c58dc6b71f658dc69f3cc26c90a4c4469ab758890a22e34fb5cda4458b37)
(branch 151
(batch 7 8 10 0x9f0c7a5b0c7dc4c5b98630c49add7e4dc619dc8fa6eb71d27ab1e9652ccb38c424ef374fd8c7194125263d46262ce126c74d9135bd046a83d9267763d45eb0f057551a6a6ca731deaf3286a68f7a59431eb4b9482ddaa63deccb1437a8c7a7d2ea31d)
(batch 7 8 12 0x5451b35c63c3c6395631e1f35077a89ef3911b3b8a89fdae53dee1ae7f87d2c152629ac13e77444da7f74cdc87863d449aa831f2a218b519e8a1a0c6e9e16ef535e8613559696444a52deee46cacd8d36d79bbcc30c79bdc7bce6361394983bb0def4f141c283d49b63a4ece24c5bd3a7f2ddaf0f1ae4a56f13a5835529a5a36b7a18f309b5bb5c30a546f6616c6778db0e6f5f)))
(branch 82
(branch 187
(branch 113
(batch 7 6 9 0x22232ea27dccca0a7258e1218acba8cdc88a82326a27d8a7c4487d0487a3a64d45972f18e55d2f3b92f378d720c4d9966bac50f0b0a0c7d0b4387f1846350d4eab2664750b978ab46e6e42c9b2ae86b7)
(branch 77
(batch 7 7 13 0x4e41453740d44f7053a06a2f31568f9434e44387d3b88155d46161dd86187554e5da46c4bcde55c75eecb12f66bec5b91b2ad86e911d27d625584ed04574fa2a4378ce594eac4428fa16e338ee4336a85861842aea25909f36a858ef5139858a8a83538f88594142e974f8d8f323eb70b14389d2056f0ba18b716a4e55d545620b6814fbcc37858a226d3fb0e6ed7)
(batch 7 6 12 0x62942c308fb0d6e2364e517134ddd21eca3629dc2add21dc4dd02b762a0c1dd3e0cf1f55bec314f620cf509f3ce9ec5458315932f7d8fb0fef555a9c619435b8b12dd3a638859474313779a1683a787f30cb77ab5c5390e29e9b887079589dd3a1434f63ccc18d8e62a9d3e10f1f29d5613e2747e99516d711b2ae9e9982a5129f22e6e672667761820cee10687a7a8c31c871514e69e6750aae16cb)))
(branch 180
(batch 8 8 12 0x2c455936c731455846e26776196e18b53276ab53ba42f4c59d864a9e5efb1333b84dc6dee27c4469ea8ccea623aa70f74dca4c79793318f2f13e2c50f4307727c8723d6246c43aae834f85b2c9d8c3a08b185943a889b1064dc2d0257c629365ba176702deae9b85d0c629ea1166f3dd373b9487e9374b42ca79373b6390b4ec85d0c3dcf34d89b8584dcec619370ba5d3e36d72868d8a8ccc2870f2874f53aaea61ae0be8755d5c21c9f6bd3e1617a136d758a1c63d7cab09f6b8c9192872dd57570891568f35d1d1f637a7d7a1f56e27d8af79d95131465c4c6396e0b788d554e7bcecaa8bda8c765ee3)
(branch 168
(batch 7 7 10 0x8dbcc61ba48790b47cf7b1a3acb07f2de962de8630c61b2c629969d0f7b7a6f1b9e91b13b530812be9f79cdd36d726e29d37979673dc478f74dc7c2df4b8db5c6582c945361fc851e5ae0b29b50cdd8612240934658f27d196156814d9642e936a163bd4858cd35d3664844889489648e9ae8120d6e54d56e3)
(batch 7 7 12 0x1376189bb0d23811928e92f4dd570fb97a6f5f3a47da3e3d441adc79a6e6ea1c0c2457d4f99879a7c4db5c6b996c31793a66a26ebf099b824c5ba2e6e4db5c4dd3662bec55b8e7711071cec71c2eae46cfb236e34dc9bb5ebe5cec64748ed7c2a4718f7658836bc2e9e8edbc3dc2ac83a7c2d967d8afa174f6b8a1952cb31cb771d8f1b410f7658a1a5f094edf6276c72dea7c6daf21))))
(branch 68
(batch 7 8 11 0xcd4fb142168116a50922936aafc5f89dafd3662b248e842cda911231d5f992ab1513a452d1bac9eec58f8e95f8c921e43e8297d9c648ef573dd9650511282f5222a9222c50f54d98a54d466ec319a4858648536425d27a899c753b555c6b7)
(batch 8 8 12 0xcb31462996c315357d8630d8a5bb5c7d8c36291d21ec36582766ab12ddae162d716242d5654b2c908c953b169e4111b618c3748cd315f613ac921e84a3ab130d96236c313585ac4b76b9dc0def76192f30cf76591b2369dac49da36f36b8618c36bd4c548b72ad3ac77495f4ec425932f7da6c23aab2de3e2ad1d998c94765e0639ae6f589925b9f464a546496ec59db8c508a123c95588a1282b52821f4cda8884aa27d4086f126b54aac5362840c733a5485268a10d7a89559ab19a871a3e3344a97f3eb1d1f51548d74bc5a9231f13b6b92f8f98d6ef5))))))))
(branch 100
(branch 118
(branch 101
(batch 7 7 11 0x9b3ac7584da9cf61314e9031317e296a0a755aeb43cbd0b0a727c4fa5e8756b3c07942a7c19cf695a98b12463aab0875584ea4221d029b3e85060efd11621d0740a6d423ac8da1c8fc1c3f82198d37370899baad2ac3)
(batch 8 8 12 0x29713054c4d273b3ac8ea621626aa1e769b026d033b53986152459334dddc4487d6089b75cbc29d361164ed5d273b4389b136eb0afa26964c6768b5b93f21c206669b01cc9d54e62951435f252255aa874dcee0ebf1121079da4c21c939da9c8d84ecfaa72b4486be29e768945ade262dc5ba160e2a149afc22ca59ee5e52c931ee76a766899a367b06f027a754228682bf9dc1c17f3b43826767a5abf3b0cb415bb0413f5320c4f84a9e49d3dd2d4e18e4e90f3b42d7e14d4ee97215b8a5cd442c844dd069555cc536ef))
(branch 126
(batch 8 7 13 0x7dab4cb1416694e12f4db0d8a0a726d6280a95de5649494fa0c55aef314a0ee5ba6d8a5f83ba95964a456d044d89326d8e2b49b94849936c766a95af0b067b2cfa2947d56883a06521561f562cb35c2f45f9af530816bca69655cfc0faad58b3c61c1ea24ec22d7a22c39a4cb2a50ef156bf5ea268235d0718630dae65a944d967539ae8386b94e3153681b4cec2954e31d5acf05299aa79f844b3d3f8faae031d)
(branch 136
(branch 125
(batch 8 8 12 0x13f12a4d99b371074d54e15166a26a7998cd13b359fb3c9b9374fdae18a53a7499c869a21c6731475a2475b8d7a1094393626d9b3f21229c9b66cdd575307b53926574eb5350e35c5e852af4cd5588759c19b893dd853aa79f8a5a9cab0a562a7e6e554bd1534a84393f539984da56c6a5db60e20ec50a314a9f83b8c519c6498e34fb5c41d263548943afc6b8d54393e19d3f12b074e9070ab3f90ea520e7b66a6ebf3b1362fd266783bb149d97a9f9b8e332c9b0e354afd0e3141529b2124dcecf66793543a74438a967b3438c734f8a51de7d0e2629cd26424f63bca943af54f2f)
(branch 119
(batch 8 7 13 0xab3144ed4e38d3e55a942554e14ba2a2d4a29c52a2c7b27d524dd6a12b451362de775d6a9f417eab9f8a5978b71c69f24c9b2ac448a962afe771d25e296a55382ca62ab2622ca76870d72f4d97e2bf2f06ba5ceca5cc51226c5b94f4b0a726e96136b7afcbcbf2a4fa2be5e6771317e4ed56eb2764ed0e29c52ea68755cc52a07ba596e5fc245396f1314ea562a7407b5b8bf4387b4fb8c4be6e2757e939d844adc3e96ebf7588927ca5adc41926bf8583ca94529d69515323b3b9893f10f3b75afd56bd)
(batch 7 7 12 0x14b52a9c4d8a75299b3714a3da7e2a29b9bb5c4a9522555622c5ba8cab5e89fa76650ab32aa443a545b9f443a162dd12bd4e841d3b4b2675319e2750f2f658bf43daeeb0ab1af5f99857d56cd9b91d152cd063a6ebe1f4cb43a945e8aaa1d7e27428d7ebd5bbae5e41d4f17e85d5c61d639795da7862afeaf554dc5f8a966d7e76e3)))
(branch 128
(branch 142
(batch 7 7 11 0xd732c9b18abf0b74d8b3cbd962b462aa57f450bf978ad1967725e9b09b40afea635c5bafe769d17eab15a538814d97e9789b0b7458b729d2627536bf9d865a945b8d69b15a09d52b5c44add36cd0ad49936bfaf9312cf3b15a4e94f3f55bbc6685f99b3f5590713ea715540afe764ee5e2dc568d74eafc2b5262b5362b53e55b3466a96bee3)
(branch 121
(batch 7 7 10 0x28ca7a7b143155230cc7528d716ab724297cdd364dc4ad344dcbd4e7d1ae5389b296d7258b729697a9cee29cd729a9aa5e1574f4fe831f2a29a98b3751a74528895b85354154a8c5493ab714f85abe1ee829ba6daecd04a875c7d4741438cd5056e2958e0aba79e50925ea55386f1524aaca29e5e2d2b1a6e83310ee4bd4ea526a97877a0bae6ead)
(batch 7 6 11 0x14a8b13e4396ee32125293e254a32950efb1864fd6e52cfb43884a2b5313a30d4a773eebe27c8722a9fade761d48128cad15590adc30cee6383cab4fb43a969a9b11628c3389d3b8d737a6d4a1474b1365fd042dd365fd14abaaae375826dde25e9b719675fadc27c9b5a8eb668a78e32fdd7554e8e313e37a6d4ad79d9313aca52627594aad1d6cd5599f0b)))
(batch 8 7 11 0xb28b7a0b8c66889b544dac55a2b57b29044d557aab89f13e8b4ec5fca5af0b262ac9290bd98d3cad12aa793f53d4356d055f6bbcc3b93614aad2fdf616ec509d4d87d0fa9d5f95afb0bd25e9aab5f6cf948bf2862fe7e47d07a5a5f513be3a252772aee328613a4faf45e8bf4eca696d719a2ae42157432cf3b758cd53c2fecf3b9884a536d70f6314ad458ab418ad4dade96ef858ab0bd27696a70936388353a94a694ba193557c2b66a314ad94d2e7e9bb5de709)))))
(branch 125
(branch 136
(branch 103
(batch 7 6 10 0x16759cbc13f27f63539c56a13b3f25e29cf70e29da58808eb38a9e7eb53b9134ec3ae970f1665c8a7a5cbc5c880ad54f3f32cd49f8f79d8d52bf3f40429ceb336970f17b553287b4ec4385ca7d4f3f0b980bdd6aa9)
(branch 94
(batch 7 6 12 0x6727ec73f0599c615d1291112225729fb1cdc9f853d8e6e58ceb878c70ef425133741c58e6ee31de144795c8891de798490f1533f75a9c3c8794f66e0b531cf67ed74fd4c0b32bcdcaf93d2ba24e308e2e4ce0dd1ef755833a4c2ae6e8395c448895fa1eaa13f54afc3be7ea70f73297e936b8c52deef1ee16679166a59b8796bcf47b852d7cf2e318b074fcec5997e38d3e24c75a1c26b4b98a9e1f2f)
(batch 7 6 12 0xf75144f41066705999ec67f28b3537371725f8cd0f63183da54cef74da1217219d36f7b1cfc4fc0ce9b66cdd575318a40489d55665f89b4f84dafd0f2f0e31cc4398e9ea24548cd4a93f36bdd5631c7d1564fd075fa76aa0cd5993d0cecd55cdc6297e304336c22e436a6ebb3f55bde022f2b7a2b371724d8b9b1bdc5e6beb6c1c4dd07b1cf53f3b)))
(batch 8 9 12 0x45458858c1d72fd0b37b8814d5622da9d2d450a9672f50a9a4506425262a69792f488f7509fc19522fd52859a94285ea848aba1cd562ad1622fc9b6391f23e4d86d5fddc7ad9d0e3d41ef3f07b9b537374893f2955b09af93726af713656c547b8a14d42c55a63a96be2845c95a06d3fab536a5b3a1c3de724249bc545f8bfb68bfafc1d5a939d85c9220a5a76917bcd55b09122273355089312691284899ef3556bd59e19e59d45090bf438b3678a533e8a9d84398aa326c26c9f9b50ebf26e4ec4dd34f2b384c065ed5))
(branch 135
(branch 133
(branch 107
(batch 7 6 12 0x21c5fca44da9411641936a54388319a5fd4a9b05aa6dd29da689b54c5dd0619a305d37f5bd3733052a0c2ee43528754e9029b74d2e52b714349953266a5ca53616b290771b6b20da9b94a7438c2744cefeb3ac72936a6d6b4d74ac452845add5a7182de868b1164ea0ca58e3a78fda1a4c49c549a96e13b4341bad7ebd)
(branch 91
(batch 7 6 9 0x29b2113a484a56684e8e74d2add6e91013a5064c501163a68949b662e94dc7c4193626c619374d9795309b74cc63e136558bd98ba4eba1afc54e829889b11d4dd4e6609da6a529b0bbca5062ad29157114dcc44a436c4536eba58568bf3c95341b351d0f25653a355162b4bf55bae86ef)
(branch 99
(batch 7 6 11 0x136a984dbbe961264dbbe6621c509c65fa4c9b17eaba1911101a6cbc14a9bb3d0424c9b2ad4a19e43956a580d0ec6cd196266a1936ef286e33c8ab1129326d7f1d196718a6bbe6656455926bf136efa584f9cc5faac9b0e358843b8cbf5ea4c23ce63bce34993632c9b55a968731)
(batch 7 7 11 0x99a6d31948e9a68d54c57e679dc30e3e4d95316514b591db674dd0c4c57a3b4cd4dd3dd215abd13a52d4f5ecc5de295531d64d5735719a14174af5d743718e94c5534cc769d698d2c1dae99987eac4419c6bd98d3c15733ac8eda08769aa932ad9a61874ac474af42756225556296835ec4662041c453abd0ed446963b686ab75d9d7e87))))
(branch 121
(batch 8 7 11 0x26a94a3a9b129a594d2cb4f5593644455936b18e87b0feb32665066e9b66bbc5083ae6a26ebe33c8fbac63c56b34326b4b90858cdc3bd35a7a8647696c798858c749a8a1acd636903facc9b528c72c44d9434dd6ea5a68c718e61cde6aa109b26a4dcdd862b4a51eca7126b31355394359aad8e79a889b53cb3cdc2dc53b1dde09363d3c539276759d2c21d562ac9b57c599376f5b8930b7bbcf2ab63d0e82f5)
(branch 151
(batch 7 6 13 0x67d0cf54594330ca19435b8a19aaf54388761a2d7e50c7689661cdd674b098bd5862cea1d8c1e45ca86b2a885b98f43af9674dc50c2b58252d44f2c7a6bd4a095316e43ae6a22fcb315759cf56794c4dda9b049d5c948eda8d4d6e26e934d89bb0ca18339badc3b8544c56a9dece404c59ba4d662871310e9bb0ca9a6e54c90dbe86b75f8bf26ed571bac29d9ecb)
(branch 103
(batch 6 7 11 0x4d63e0b73991d33ace86f513183a52177a89eca8a0c226b32e6a250c1dda1431314e29d66106c11724ed46271d7ad2c20ca79a89a9dcb396e1ea7b53d4e26202a7a1baca1a6a2c5fa29e223f652cb)
(branch 169
(branch 118
(batch 8 7 13 0x13741c3bc4cc317e61829e82b789a2c3a4839826328650dd2297414ce0e79638639519bbd433afca09295c929508675fc1d861418fba49495fa0c4c4de2228689d7e823a4a0c4e526d29b215ba6c137135b84a626b75388985053a53a2c9ba1add7eeb14e4d853d3c40afca194a3da6d9a4e41367960c841d68f9ba87512868f819b372ba3c284aebf29cfe50c39c7d6e16f6396f4314258d675a4db37079608c5c5577bac7d37417a84545096f47d8e7923e0f2a123cae538a747d36c1a0bd5deab)
(batch 7 7 14 0x3ac2fd6e17ec72dd5635ca0c1c1ae18247d4ac705952b5d074d9e475afea22fc899568f1ae0b12ca4c6ba9481b381e503518fa6e82f561c743bd071deb730e9635c8ebbcc34d8ef0a5106b766ba5561877309b5b853d9d56ef41dd711))
(batch 8 8 14 0x1565c8c70a133a3eab11fa08a144e52b94d831cb7a0bd426e8307598b31361c5664dc4dccd4b50ca44a8b7152674482a50f4b137375088b23e9b5cd057eed0bf17f334d8cb10ebf75c4477a26a182e494a6e262529b778ef44d66ed4469614159a0e0d74dccc59d364789307b5894a8f0c10b2a53ca6dae0c7498fe7959d2deb1d14b5980ff4b10f335cc4d074dbb58621c2cd8f4f0c71664d8a143b0682ef19671ccca7859b353677816e33acedf417a84da9a3d70b418ed0d575f))))))
(branch 95
(branch 133
(branch 170
(batch 7 6 11 0xd517ae914166bb47e9114a52115a7eaa4749b56e53c4995620d0e950872ad725081450e8312a5c942754e9b5da2ac48a4ca7a2249b5c5191649844c7d06b728210a93153357489d2b5da4bc41977bad3e22875ecc4a78ad1b43365e815b8b92b5da08b51cbc4895a6bd3d7b1525e1da87b38ed5589b0628da9b09d94d0ce33acbd6e14645adc2ad6e7692f88a1d7aeb)
(batch 7 6 12 0x3b460c25311daeb0b12f5de10e35906bd759fa4a4b106d94addd2911d698c74a794db39ab0116f59e5203aa6e63295b807f1be526d4dba56222c93135a7bf4eb5eb5c2dd7a2f497cc5fa0eb43af4172bd8aadc12a875cbb55a09d97ade022c4bd1d71f0875897b4f6b93b08977a87670eda98b3bae971f08f1865886d55cc5ee6bd3e3b41))
(branch 118
(batch 8 8 12 0x4553f5caac44d164d82562acd074c566e9fa3eb955d4c44d167584a8958fae49bbac282c12cdeb5f5587ad2ccb0a0a2d335bbae5e20e3d566a130483cc5211ea21e260d68b1169383d0676ad286988a92862a313598b92829d2a6534b5b8eb52c4d8814e9532905493ab3a8844accb3cfe835f6184dd04224b38888b2cc89a0aa4554e2556225b49ad5662204892b682939d93f2cd4347c3c89ada4db3105c944719a9524fc5cb05035502042e489ba9b536c1a9a7e1036750c22536ef9dd05571d)
(branch 106
(branch 142
(batch 7 6 11 0x40d7d370716f227694994311644d2624d373fafadc0da9ac044fcda27e8fadd1341a98a08b7a18f79ac6c26d6e7bcfebeab05aa4cb389b40ade0206b1023cacc897788120e5996723dee894da4c3dd36b7a0cec136ab608c32b49b59a0e504c1162b35b95f226498274c660a048f9b536b70b3cfd36c30bd101b49b6ce8faadef4b)
(batch 7 7 11 0x5e8b72ac9b36c24839424a56e55bd43d556424f51ee59a2a83ced261c49121212691505ea6d5b8b3212932128b97ab43e8b748d549b9861669555883966cd9d9152cc8f9b42dc9318ebe2dc3ca4e9b370a12cd2647ca13bc6085c9ad1f36a6d0f4b18a59849bbd0e1c6425664dd36815bcee5f01))
(branch 136
(batch 8 7 12 0x811ae0ae40a8dd640536b5098a6c205373b102eb80a749d93b758ab4eceb1374ed664fdd68180b340fa55d4dd62ce962d47591259aa45e459d9e8255eaa819dc744ddae3142548110243aa52fa58a9254ab9bb340d72f75a76021029d2a4ab8eb0c559132aea6978939d9862a73f1072bced2f758eb0a0a2d0e2c5273b6b85151210aab77aab3b059c4d26619574b13f2253b5595338c9daa6a59c4aa966b7831a2c73a99c6895bbae3abd)
(batch 6 7 10 0x80aa259d739886d08f26e7e2ac9b8fa0682f51960b74ec7e96297315067e83bf4275d61d6814a418c814dae6b7a5cbc8d8c0ca459deb412267e162488d7389ea80d2c53def1b598a0c6e0f5f)))))
(branch 90
(branch 155
(batch 7 7 11 0xef0a30d6930fe33526b39d866c8537011d2af96e19abd11ec318677aac9e9de2cc6b83cec9d8c177a6d3e1673b13e9b14e4dadc166d5529722dd9aab30e02136b711e4db0daf11143759621e4b14854a3ac669354d89b1365c99b4159b5429eb24f66aa580859b34ef13e2cd8677d2c35ca75289f59ceca295f7b8c5b18cd9fa6e22f3)
(branch 165
(batch 8 7 12 0x812b41b5825893154858a6d6e2949314eb767c747794e204b1295ae1ae41cfd6ef30ef13a9b5b84d956a52f5061d6ef1562adde9b53d3e11ec314d4a437a7453531949b56202dd64db1b274588655088f11e7736ca54a9b6bba43acb97999e3bd351de4d8cf3b8c326daf0b52826d835735c32cb3acc9bafbdc5381ee9e9f13a204a9478a95ca95aef320e4d5ee14e7bcd4478f759aa54acf8e89a93b57d2f4d536f70b366bbdab010bd27f13a9a1629c418d54d84dcbdd6ef0eba989eaf3639dc1d3e19ecb18633d7233e0e152cf65bde3a3bcb319653d56c30cb23ab34d5eecf8082969ea73bde711)
(batch 8 8 12 0x11b102f520e26dde57c36cbd1b06d4fdeeab1de1568938d6e1b5373b80b543bc5bd7c6186ba9c9b5bbac2dc9b6694f74875af5010f744c75deab9f84dbbc6196e2dccbafc065e3dc6badc839663a5362dc9b6bd7c5991d4d89b404136f744c7556ef9dc44405862b501438cd474bd1360eee98fb0c1369f23e8374aaeae3bd1d7b82744e9b536e915a2a71b2ad36ef0897591d4db8d6e13e21cb74dd0c4fd3c59d36a9aae6f1c638d7a836bc2c136b76693f1d45988faacef2cd9a811de3bc9b9f9eed5808ef50ca723e47e7eb77a91521675d0c16e6fb3a9e456bf3b09b2ce9f1b1679dabe41cfdaef3)))
(branch 85
(branch 155
(branch 121
(batch 7 7 10 0x2f453444d65112c42c51e2c5673d5ec244c4b38883faccc3528912b25c99b411865ccd5ab0107f3c84da85865b94b2424a8a166833a6d86ed2c662103411430f2a0a3caf3530cb77581bc7f63b544db0d4af5)
(branch 136
(batch 7 7 12 0x2627f0950b1255da9b98bbce31da5297a2a4b766ba416e614ae4fcf56627d363bcb717a66a7dc73b0ed5c8cd8a86097aef47871ae41fdc6cd5985eae4a514a598b34fb35d35f15f4a84da74bd0d56397a957785c986ed13e54d4a61af5d3551d230e7a166b90b2a52544a8f71e4954d9669d6a89b2a4328b320d4ab71d2479c612a36b55361aa9b59d7d9b01)
(batch 8 9 12 0x3bc1ee6d4895b0905bab522508cd4e5d6f516624448ae59627c9c86d6599d364d4489129eaccc2a6a9eb2c5293d419415996365b34a0a7a26a8fa78f71fcaccd596b924213647d4529506c6243419cbd6be2e452b34c314f5c99aa71124f59a8311e4a8b1af4b74189530536ef24222a6d22a83b18909154ad0672f50958aa721b51fb1b2ea65a42a6d2e9262749292cb31323417ad8c50521af92177ab676ed)))
(branch 143
(batch 6 9 10 0x599fc9b1964da1e72ed09b036a6eeecb768206a2f50cbbaa6208158a6d829fbb63b5323a11da9b1d5765957748cd041937535ba96030b16eb7951090a6cf359bb88aae453bd69e16e77dce7ef3)
(branch 159
(batch 6 7 9 0xf70b379b3466adc57c4dd3e22e90ed448ed5095a3de3a2b4749ee56bb58229f552b47b8a7aac44eb1125d5ef1d5ebbc3de3ae3)
(batch 8 8 14 0x5ebad1d31222ab9be9e680d3c32dda1c71566a3a38c224835eba5d75703debf1d77863a6cc342c29c5c88166a6e02f314e598639e44ad55360a554a6c3f9524dae672137533cd1d778c721c599862046d3dd727f10e1b4ce0ca368e6144cea7a98438a133bdebe9b2c70b65bb69f1b222294cd306163d42f45e95ab785b8e861ee444294498d69159bb51d63d7c3b6168887ade53d3de3b57778f54744e5da3f4b78eacc2f41e56e75982ad858b4d8d01888ccadcc717af78ebbece4043bce35ec2c3beae635159cbb4718c77a8c777c769f3b))))
(branch 121
(batch 8 7 11 0x8f26deac3010a9b66acd3e31452e6aa68b775bd5868109b2be65a091b2b93e23c2374d44a6d86ed1ea3d586186f5759691365c8c2d059b0159b546693624ca6a6dae0cacd01b526cd33a6c4d89ba6b5d66b114e18f0159890a02b36a83bacc3f8ee0eeef0fe7ebd58e931ae9b136b75880bac553a2c6b8d78d8d72ce765b0cd3386299b592d82046d2dac437902cdb6a6d3e1ea7704a9cd1e45b141bc8097cf2459333394d564f78da6d86a5)
(batch 7 7 10 0xf529a458336435f4d8b327c599214dade77011de30cb77aca4608cd13619c3295d9b3b5991b3ac2c5ea9b0ef498ad599211b5373b5b86f2dc2160ea91660ce775496e0ce794d9d4658a9838cb0de26c6b54c1ec729618b320eb91075ca6c41c238b633a6d72cb074d7e36359962c6670d633bdc7a972794db0d3eed))))))))))
(branch 152
(branch 142
(branch 115
(branch 137
(branch 165
(batch 7 6 10 0x18eb319a5e91b5aafc2e29326e367fa0246dc2ad0774b8b72a28f528972f43a8a93dad41ed6e3dd1ea5598a514b5107bb7cd43dadc5eb854607f0ff6f70ad49a9da751eeb72de7ba76a54dae4295722d35716f1b0b34b936b91262dc2ccf2934db1dc246d350991d5662cdee45dc622c5)
(batch 8 5 11 0xaa8ad314bd18e112429ed72e1a8dac2f4c5384b3d46d73309eb15d62f431d8245b146397b5108f29d72e1b5d5ca8aae55d362a3775bca8a4e37430528d63da36a79784da0f51bf8c70e1569434dae431c45b8582172e1bad56ce23ca314a9b048ab4a75f8a514e47ab4bf5196918a528709948f56df5663b45f98a56b24bf8f7bea953751b78518bd458b54dafc6488b5bab422c9b5bb1459936c70d63d8554ca1e50ab711e3fa95461ee630369e4fea54dae6af3b))
(branch 131
(batch 7 9 10 0x31462d1c6486296abf498c575d0c51851dfc37d9c5a6fe5a6cf475997e5a422c9b6689b5fd8cbf899769935753cec4f94aa58ab9fd464fc215673b0f21fa29d8a7959d2cf60f29f276a54dae4499365689b5f83fa6d723b4bd294c5296a1a4ca597f9da6d4f1b)
(batch 8 8 11 0x182a51c2304369e686b5044cfd4a0b2e113f9ed0d6ab313b50d660ea528699a9e582ad07ea6a9156afc28d5a2b43c92f0a5157353cd2d5b434d967598ab13655d3d7ec71665b82eafd560ab26cd2b70ab5f93675075136794f89ea974317536d3d57355683da9c27e96b310a7b8b73ca6d8a214a3042aac9b88bdc2ad1e4f88544536791664f88515a8f559745f93e2b451d0d1e50c50cf33544536755a8c514623d574311e5b816c4b42d2cee2ac22896790ce308baa944acc3ccab4edee2a22aeb252ee2fd2b4558593aa774f3ca6d4ab9)))
(branch 135
(branch 122
(batch 8 7 13 0x24c4dadcc314ecf0ce2fd6e1e52133d4e26cef32c7797eb70797999ea7beaac196538a7a5a158233d5a224539de855297e08f1f52659cec59aac498f60932aa1556a732d62296f315acf19e70aac31535a7935679352962a37f9da4dc2a70478fb3b2ad6279bbcf2c738c6b89b136aba19210b76bd2d062c4a8cbc4c9574711622d624d5574f07b4c8c10c73dbcc63aae9f4b5382959e2d5325454755c84548c72a4675ac63d2c51c54d9ccf4355ac596ff)
(branch 126
(branch 60
(branch 98
(batch 6 5 9 0x2cc59b0c44e76a5adca7a9aa5a9452cc75994e2e45ca9cc714e44c774dbfd4a2e45cacd864cd2f1de89cec31e3e899734b5bd7429d7271a7653e1617e9d1846bda452ae696bd)
(batch 8 7 12 0x859375522ab11de71a945553a33c77adc778efc2b1d4a21655afc167759d956ef049dbe768594b7fb5cacaaa5285594e52d1ed253d4788b8d7a891e67f9135b99e35ce31070b14b7f8a742dc68b28eab5eab416e5be227b5e8899367b1c6224e33daf50a13e5596e226e12c50b5d1c251d59575626d29e41e8e50c89ceeba28eab0a7459564dac8448b27b09f29cb74497e45aaaf62a3fcbd33ca5b0c798bd55bbca383da9cab27d7ae39a87b20e71a2c7196641ce3459f4459dc9b07b5ecbc67aae2f53ba8c4c5e94353d168595630cab3cd375919e26d86838ff2dcc36bd2d4ab9))
(batch 7 7 13 0x1721725e96f6b09bb7967a8d2dfe1fead276b915a30d8a33d4a29467ab66a2257b511c61725edad4b7fa2c30d8a2dccf30c2a4ca7b5c951296abd045e9c35520a752f130e3a38e3858e3558f319f430935e8b74d90b16e9b32ec7471c6ab33b341fe67c4ca22b41b4ee26c7b0da8b2ca94855c88507fd0d4771ab556b116e32c65a74ab0bd4b95645ae52f61835d26bd0b96bb0cab10635cb9a5ade16bf))
(batch 8 9 11 0x41e763168f293fcf325e26d2f50c90d3dfee316e59d4f528bf53d7a18ebd172aba38c5172718b95faf451c5fadd72aba185c9373308b5c8b955d0c2954e5598f4f79bbc838c526a4d57b2f0cd85a6a628c519b0b5ed1dc627c2ea5742aad630c95296a1264fb8cb32ad7ab104b995722e4b54d96f9e94f55cab84da256f6f5fceddf1105b94e8990744e52c525e16307a3b2dd612655af4b517213eb962c84ab8b9276862deaba4c9b9dc4c14e7915226d6e89638a7136b709b858eb26d6e774eb35dee1)))
(branch 160
(branch 95
(branch 133
(batch 7 6 10 0x3b45b9569d2f417a5bcfdc68323ecb0c9264b7668ab08355add7a2f4499064dadd6aef0b74194f65ab41da756197a559675545ec556eb913253cea5a8ab0ab53eeaad648b547c4c82caad0a3f45693a2cdd4ea3ac9b136995acfd6f01)
(batch 8 6 15 0x3b45c6267ad0c1ea857697aef089778bd2b49ac04ef648ef768ef50dea2036750c55d12769eaef9daac8d875cfd5647c2af168fd5eaa5a9292adea4448523e73080aadfa1daab8fa244451280ad43697a568588b54d9e48526489a2c569326d328eb2229b15789a2c4c9566d0ef48a363bdd6bd44c5477bd6a615389cfc718aea160367171899eb4317a4c8ea2aeb7af4ed42846ce64da256a7abbe76b705ba763e9f93f53c5cd5e6a13332a744ebd5fa2f480ad40abc7cca9980973350a90999d4b24ccca9d80bf6a6c3))
(branch 85
(batch 8 7 14 0x4490ae10ad9ad5cf71925b9ee2dc66a9ca399666bf55a4fcaed0c5e93306d4dbdd4b115cb8c51c588ea488e3194f2bd8889713b46d7b3d26d0a31c2222cf3b09d9662220add0a795ecf43254a3b4b926d6af744bbc276ce1fa708c751d36b314a5aa9c64ab4a3cf4f232c5bb8c6591f63ab5462e49b19659936c307795244b2c9aa9d922cc9b61a95ee13aa72e41d4a530ab4568c9328b5244b92b4ea1348fab50b5d28e2d464a14a5858a52b5fa2b5c26d08f26d4a1ee4d3a91132aa59b01030696b78f91f07ba6e3ec380935384b123e1e5c29ab054e10ab1778fd06db3b8596f5)
(branch 90
(batch 8 7 14 0x5991ec33242cc42a6e36e1035e762a4774ca6c9da9d9227670a9c0c9ae98cf22c9329b5b986651fe778a7077bdcb12ca6d6e0ba9b53ac370bd4548cb0a74d9de93768ff29a3dd32e36494d2027507b9b5970b0de3aaa58632453bd4ef0994eb5ca693244cdae35b8e303999aa7498e35bbbd7a8909b28c51952ff6491320e71a26c90cd808a383a26e1498e319270c1c768cd70a9c38c575c67964c053e334a59061b537135bab40a332e86632a4898a1c4cc69b7f860bb441d8256b853e35c76c7c0a29b2a54b2911e2a442a6dee750514e86ba0e9f3c88f26cea42b8586b9)
(batch 6 7 9 0xca54a7461a7609b32aa532a506b9deb7668859c235ce35bd553a5284f94aef16e8ab8d7a8926a216e31c6a7162cb1fe2f56f138a89d35c4eb2c5bc4dc22dcaba8f352ba9ab8e02ad))))
(branch 165
(branch 90
(branch 122
(batch 6 7 11 0x12c7b93a4a465bfd523dc2ac9b8fa9d6f7b08f6796733dff4316e498cf1361664d9b53a5ad4747b0c4d9078da4c194797ba8eab8083caac932a54ee1)
(batch 8 6 12 0x3145b861d4c5bcec59972cf7b89b4d5ff13030d72f78984b936c327c20d72a96b8539069f10617a7d53a4c5ea74598b349c6c26d3eb983b8433cb746ca1bfc6796e28c9b7fab4385862743da9c9767ae6261c24d89f5cdc60eed19e12e5fa649a98a35e76c94e8b329d564ec2259653aac1fc7b4d51b4c83d91144b2cb326d56c302e90aa55c91e326da53e6acf7b84fc1c5981767a4d9e54eab2ba6296653a741722ca14889c46288f32a66e20f26d09323d5aa9b48ab2e483acc5989d2e5372f11e5cd3747ba9752a757aebddc301))
(batch 8 7 14 0x55e2625ea77abb458849b5d7b0b20255d437aaac3b42645597232af5fa55dda89aa8831ef1162897a9deab71010ea4ebb45c85493a7565bf6aa35c32aaf019a8750e2bd116275fb130ea46c388f222cca9d4cc058a2e29d0a94d53a314a94d4ca991ee252a9276aecb7ab0c8d8c729d474f838636936789ac4c569329abb57e4d405f4187729cc6cf4e9567fab454a959627c94a26936b842d7e852366386d558abcec7b94ee131ca7a86ab9aab429ccb2ae6a0ee55b2d52a58084f8cb44c31a9d171b13228d7a5496d2da1ecc3a6aa45390665d75ee9d3fd8ac9))
(branch 95
(branch 91
(batch 8 7 12 0x55d5c2e473b5a171f09b061995531b4c9755e871bac77c6e9b2f075889a4e37530eb26e021d64dad5de2e47ea45c70b3a84594f5309377c2c2446d85b8cc59deb99130f536a6ea71b4c8eb10624c8371c2d7a59471a241d68510a378ea9126c8e3f4e344d4d573f1262f5c616589d4c456a77f9f81d53645bbc8997577ca6ae4050b172808dee31162ac53a2cb514e499cd0a2643b4eab919242cea88a74b54dbbecf3b)
(batch 8 7 13 0x3bc47d96c71679d91f4fc4fd4f5195d32c90a7b5d0647d46bd13a122c57792926d0b14e3bc1cd82264c15a93a9b8389b132ef63cedda0d7a7c2c85a764ec53c6cfaef5ea4c20e3e77838e7e8fcd4274859fbbd4e26b4f59c53d5cb38bd13aedabbbe763be16ab27e2e43ac045cb5e9e12e9d544c5862aa3878fd5caba374fb588fd9c8db5c5488b3ad1b628cb7ec1ea632cb916b1538b94d5cae97222787093abaa38b94a5e5ec3))
(batch 8 7 13 0xeb14609497e8e9da8e0e252b73fe26c524231455ab48b20e3b95a3fcab44a754655d2f23f533fe26cb12975b5c4caa6658979dc89aa58a55c04baa762dd7a2767909da2482137533cadca7a7f0b5689dab490a6420d6e51af58a216a512f42d12bd316220794da949a9359dad40ca995aadc4d94a29d9aab80b8c4bd3b09da4d4e48536795a816e655a87154a6ca68e2a766844cf645a76a714a2a48dc856a9b3e8e316f132372162956ef))))))
(branch 138
(branch 160
(branch 94
(branch 86
(batch 5 6 7 0x5fc1cf31c639e26b71e64dcbad1cb5aa71373cd4739c67d9ae89bf45c85fae5af0b)
(branch 74
(batch 7 6 10 0x27673afc6497e39dfa276e72e5c3072764ecbf88a1646de6d728e39d7e224bf2c6a3b9dfafb059a7cbf8d82b8a99cd261cc9341d1df679851ad4a1a5c47a0c49906bf8594351c50e1e8910b48afc28e5731c2ea1d125fa0d56ef)
(batch 7 7 11 0x3cc3cdae71add0b17e6b90b7192f38cbf35e6e38c73bec88b5d4e89bf43c9134f5aee10bf7687dd4c3ad0618e877dd1c5fcbe22798c72d4bf858636a6a3c4424616bf28e46de73d55bbc2fd1e385121c62dd7f0b48858c51add7eef07b3c88955bcc22d2e295073c956e1428bf38c5f92f71c2c5f9f671cd41b48527a91225561464fd56915f90b1ecb33ec87afc448894dc9ed1caeab3cbbe22b9)))
(branch 74
(batch 8 7 12 0x30c65bfc5f8c72a69b8085fd4df6e742c08783b25da8587d9cec77ecec2b5da40451d9a2fca3b35cefb9aa161973d0176c6bf9f8cda3bec30c9fafdcf017e846eb25f9432fec659c63a0e8eed77aac638cd27efd558a191b25d36ad6486394355bf5ea236ad6b87b2e47eaaddef30ab31d367aac232c55bbd13a98855c846cab809969911b619742e9cec19e85a956b918630cef142cb5589b5a9928576877a659a18e20e6765ac420f7d9d863c05ceb318e51d9631c3366eb380aadfae1)
(branch 54
(branch 86
(batch 6 6 9 0x38c509925889bbf49ed0d56cb18e22c9b5b837a6ca71c68765c4c668c980bcc80866bed015294f4dc8d9639bbec9baa7139ab9c15643d0d4f10f674bd96295730b)
(branch 102
(batch 7 6 10 0x244a5226859c2890b117441a94ed7e832a7b0170a84859e63cd7264879a85da16eb98888921679a8532224809372c3471264fd4ddea170e1451df67189f51c08fa3a7ec2ef709e62a6ef1df0b3cd323b5113cd7335)
(batch 7 8 12 0x162236ff202e79a84da370170ad49a9c24d586a51c24d4e10e15084db8602991df111ce3bcf5708ef88d8c3be16404b99a8f570cfd6a4bc9bb9c77b8421e9b7085bb8cef88ae4a1887b2dc2f552d7409b5bafc6189b30d7e99226e12c54231c32b0c658a732dfef518638626588ff226c39ea854afd0c95a8708f2b57a889b0c618a3accb170956cb2fd422ac50cbd132fcb109ba8eab77c4572ed)))
(branch 154
(batch 7 6 11 0x60b8438602991861f6e7385421feab5ca943846397e99508116ff65a84a7913619954afd0ab2fcea0c13aa5e5fbbd1350bb4488769e6ba8e388aacea1c252a0c589c361156798ef70dd47784dbbdc279a6542cd1961734344cab7f9471731374f63c0513739e642c4fbfc9b9377da26e707d9c6791fe73a16754fa1c3fc7db9eea9eaacf341822d1365bfc63bcd32ad)
(branch 174
(batch 7 6 13 0xff0ef44480b84bab51de7389db5dfe0b25cb04d770a941d4e1898ab1614bc43a5ec14da84b88b1a0d56892fdde2fcb52c62c5e685305eaed1136597e18630cbf76a850a39c8918e651960cb9ec3dfef552bf45f8ab043a8cd7648b3a6ccb1e45c932649628b8789eb8d56ff0b94f6ae35cb7b3a5ef3a18a1ace97b2e161ce76afc768ab7fb2dfaad)
(batch 7 7 11 0xff3845f864c4c64afd1241c85b2c60bbcbf03ab06ab1350bb4fd162528ed4886518ef3196265df0b0ab3c8f3404cae150b3405d3cb856a3854a3d477afc649df1310b5f8e189e15da17eed186738ed5f9d4b118e32d1361a95fa324156cbbaa2675172f317e89bb45f8ff65bf4589da294ab0a7b8eea9f65c2d5a59))))))
(branch 115
(branch 125
(batch 7 6 12 0x1294fc3255a4de23530b7d656231d4a26e63ab5933b14a648b111155a94baa227566d1c31c5392ab120e44af6b22ccc72fca3b362294bf42ad9a19266a6c53afead039b354f63a98c90a7b98bea9ec73d0ab48848aad0e54d26bf1372d6b186321ee6abae845906a724ea6ad0bfa988095ab515ac953a6e7e2fcbaceca9ac737a78b0cf45a92a2ad61509634ecab4d93b31c41ac2ab56b34949299ddd68f35)
(branch 131
(batch 7 8 11 0x1470c91d59a5883a9b56a3255b2914a5897e255933b0794d99213699888649b44c92245a26bd94b1494867a2c9b09b2cec73709b589665eca676fd27a12e4795351d364aad44d9161167326c529933b4a88b5ea9d8a4dd292d74717a9bced66e1)
(branch 137
(batch 7 5 10 0x36d4d7e56ca4598a545cec9486d4a65e46ea6294c913958959529b6769b236564acaf65e326763244ca6cad2a6bd94b149e88b2ce764a426eaa9ecbc8d8b729d162dd1b4e5375314e4f566116a71662654a64dbd373b62b84a288ddce6e9d8bf25f0111b116a726e5e5fd699bab6a735)
(batch 7 6 11 0x12f51cab25ea3a6c52863d1d373b2529a8cd1fa66a6444bb6aa4a49dbb420d0f3556afc26e221664dbb463cedfa29c5594f7d14f3b9a89f314bf85d3c9a888a24ad252fd0bf2b5073555859a9476afc94afafd29e2fcb685991757b8ad2adbfcd677370c53868e31e5e386762233f1332f4ed7e09e97f7d9dcd452bf462956e10b9afa386d353978ab9da6e9e44455bf49da5ee11d22fdfa2ad3b56cd66f01))))
(branch 125
(batch 7 7 11 0xfd172bd44c5e8a3c3dfa54c9ad1c50d0d5ab115312a58d1c9d95355cd59a53c4394e9ed4c9ed1c13eb99fa6e31ce31ae5cd3e760a9d54539e50e89a3bf44193f4dcae4dd3e2ea9513ea9a2487cf68eef5e8cd29ea3cf49d8b90caa79f8b312ab12e69e2f43cac4b9a3bf59f11)
(branch 135
(branch 96
(batch 6 6 9 0x4445b9071de9b5ab84709474d897d5c9d97359908e10c688a6d2aa51595c8ef38e233d09b6494f25616948859e74f1e7579aab42248b6b8ab718ab0aba7c2ddebd)
(branch 69
(batch 8 7 12 0x33c26d72e12f43859671dac529fe2f5c75726a5cc3cd4a5ee2ce3accf4aa9ff371ff4f10770a229b8ff25307252ef0ad948e17fb2ed62f50b1df111697ecdc050e1596fd58ca6c74728e2e5e6163350b1568e35ed95fe0cb29c7ea6dc2b938c3d4e314ecbaebfe5e2ac5fbbc708b95eb5c6497ae385d0c5b8b727dc25285cb5ce919e70bd47999213eb970b16ba3fc1e5355c98b119e8b120eb31ae44c55a55c2589115654f1750f35970c1d4ab925e88b15fa1e67fcd48996285ca4899aec9568ff17f0b1fa2e5c30716e0ad3caaaa77fc4d7b3b)
(branch 60
(branch 177
(batch 7 6 11 0x14f0efbad1c7a8f5539ae24e0e3f4cd4dcec32c3d6ca9b9bcbc3bd72f328ea785f57aefa187ed64a3cd5721654d57b4371c2c4f5de4f69e32c83ced475c9c64bc778ef3a5563f56d65d1c55907599373b9bc443865e16616f7f4db5c33d6638537079d80c329d7afdc289bb6c1e8f29)
(branch 186
(batch 8 6 12 0x2af2f136898b93f60e4beaa1264dca449bfc3f459870a9d26bd94c1c26dff13abcec5bd2fbe8ab1e7871e67fd5e6a4ecff1e6859c62947aac4bd0cb67ab5ff5db2841c9b9d89b979e635e16b938eb3432224d477aade6384709e6b99d85ebbc88a6a14ad7acae44d57ae3858648cb2e53e2949aab55626a85aad7ae32222e4b1708649629b9d90b5eb5dff4f0ef19ae142e9ea185297a32c9b41dfae109b4a97b115c833562ef13633465bf5623f5864eceb5ec1e52385ff47)
(batch 8 8 12 0x1591ff4f2d7472e613b7097f85d969e4dcb5d1c948a714ecb2ca9b708e11fa85b8d7b2faa94f51c7e84ddfdae89ceeb36f09b44c5c9fb079d87fa5f372273baa855cec7abcc4d9c72f17271c2e863fc2e5fb0b1e67f8930bd53aac27d9a9b7089b85cee9e3fc7f8e91facb88d3c3a62232c9b97cdcb5bbcacd0e8f6912f9b9113ccff42e9e4dcb5c4c598e13fd4e3f4e1166d788d3e763cc1eaab13e9b70cec32c9b5c9c72f0877795971c2e875d0559373bac855cee2215627d368891326d1149cee6e7194709b24dae898b2af4cf83cee5213665b8513276d71365592f4f8ab5eb8dff57)))
(branch 177
(branch 51
(batch 7 5 10 0x9b38c97cdc79a174f1e626e5e5645eb8e17430931629b9489b858e117a3f4bdacca60e3a497b866e136e114e85aad37a1cec7e8b2d0c70a174f55841cfdb4b345956d4dcbc324b133536324c3658e955c466e0e1669fa3ad7ab6c1e5347)
(batch 7 6 11 0x55996e113677bcc4f95638d93111de6b8bd71c2c2acb9798b72aca1b5ce3858b712aab3262223c41ae4ab216e35e877bcc5b9921de951c6bd55c4420d7212ae9559c70b1ba449e911384a5324b22845c542fd13e58992ad9a885ac455c442ad72e13252a314bf216255565fd545697e2ad2ac95ea144ec9da8eeb09fa3a5ecb1de7aaadc24a5e614a5bd1c9b9c6c917a719d2ab8894353c77d1e167f))
(batch 8 7 11 0x444e14da1638ed75512942eab330a1325363f626316e183913aacec5bd2fbe835dfe6512a56b26ca314bf0cf4c9626518e71b2479a866a09b3d6ff3b1eaf317e4d89b639c72f18e38c9564c2eb34319a3bd7a19295b6a8614264a6ccb0e150ae6e63feca334ad18a2e4ab4ac445cb84858cd7093d888ef1870794a94839debdaad1ca38cb2e4abb584d94e932ae760fd2f58e55d1c3f5633b88877ae44a8955287ea9d6277b1de618e3f562a713617ab11629b9db5c649355eb8c0f6952c5c22949aab49555b2dfe2b45897a64a545eb8c74aae174f)))))
(branch 155
(branch 127
(batch 7 6 11 0x1695754f3b0b15b98627cad4fc3b53ec15aa6ca1b2c51aac305c251c70dec64d0d96163679db5ca996554d7a00ea9bb8ab6a6c9075adea62d66abd9092913eb51d6bd13b54d5a3157ac997b8c2b52616f8754d57718992b4c130cc94d899186386a6a1050cc75353b2596286abca46598656a649d84dab6a6a1b251713)
(branch 136
(batch 7 7 10 0x17e9b17ee912624c5aa7cc366874b0d974705b9864fb353627d975312624d66659014d9015f99217e9338d7b2f147b695597864a9ce31929b26a4dafea655d5508b5f9361b4bd71d4d6e3253f3b2aeaa826d62ef12a66ba68e38c12e95b18b125536ef0719366d25602cd095778b766ba6a6ab)
(branch 118
(branch 169
(batch 7 6 11 0x56a9c3268630626bf0c92dd4e50c44d5a2e54eb75fa2c226b7538898a745add7eeb0e10eab9618b730c9f2b44fb056a648839865bb257e9b1294d833a85c21324bc6770a853ecb0c119a5f89719d2b63b092113990b8408323c4ca6d9b69a3d0dea12a58a6dde4d49aa3cef2fc5f8957ea6acb28f432867788b5b85f95d390755c92361b18bf2d34339a0dd2ab)
(batch 8 8 12 0x899d25f99630537550ab749965f937351921924d4b756d5ee22aea1ba450d7e50d562c56ead0bf83b26cb3b2fa2feca1de93aa88b063a644ca4dde9b186cb070a55922dd5a26a99748bf77d94132937793909f508c94aa65365fdf6d22cc8b26c9cb0c50a7d732f0b39d9d6334b116597bbd36284ef41c58d7150b2d3e166eb27283a6cb8a6a25ea170b2d86033ac6c3631659089b58bbc2cb4366bd42c6efb2819ec7619aae25a49adb565a1ba55747))
(batch 7 6 9 0x5b89b64880aac335369f9ad4c5e9fa1fb69584585d627d96405576366d1c4d9014999219b0155833602ab1133360293a98d758907182f54fcec59a023d53e3bc77d744fa02cd4d82029b4fcd54226d932f))))
(batch 8 9 10 0x1b56f2f0c777820ca35cb8c5967e41bbd6ebd097aa6ef5b855d4d2f7e90b0ef9fd4c85cec46ddf2f5ec4423e9faac8fa7eb7a9a762dc999785cab46d3be16ed0a7cec52b8e163cd3b4a58a1e625616711c6996689db8c9498b2f1e61d6e294820cdb6529e9fdc5c70b568ad2fc44512e308b7f845bfd12e1106568ff4a9c70b1139491b399137f8ff42d1371b157a4bc568ea4a855a55c285b2c5692a70c1ddac9))))))
(branch 118
(branch 137
(branch 100
(batch 7 7 10 0x46e829505952b5109553bbe775515a2fcad97d149789ba992f4dd960c3a5dbc97cdd7e274cb56cd49b89b7f94b18626dce26ea7379ac8439cb725e9b5684eeaebf0c1228da5ea9c1b56e13ab777a841fecb4d88b2f5c2adaa8c31ce61afc73ab66b29)
(batch 7 9 12 0x4ed530b52fc22ea6b2ade7622c9b142cb7fa5f37022e8ab75fd04ab89da3cb9ae941a29379a8abaa613771a196f59e96f72bab54d652e71964996e16e4d89b65ca5862dc60b853519e5ad4b7f8cf1c25b9ec3056e9ba9a0d6a10e9310e3f5332f045d5e829d826d275d47c758a745cfea63ac4ca2e5eb730d7e2b53b1d456ca456af4b8a762d6529b26eab8bd94d445acd5cf55))
(branch 143
(branch 160
(batch 7 8 11 0xa3aa74525ea9d7451d3628b4741adc56aaa25eada2b842941952236ae5562bb611565b982428c15287baac7badcdb8550bbc2acef2a70b6485ed8421c9b77b245596e043aac975ea0e16ada289517f0b142b7216255deabaac24a596b30c4dadeaa55d4b5168e7995305b9df5db58910bfaea9a9b17e2758e0eabf60a0ea75513daba8b470e14a8b32559a60bcd56f5)
(branch 155
(batch 7 7 11 0x6589b8dcd42c53655855ac44d542c37abcc658eb32c369e69b28abd81b4fe9ba59454d6c6ab5896352d874729a669622c5ea5f89ab2c0754aa5d965fa6d862543dcbfc2d74ab874ddebb4d12a3d59a5ed7f552c29f97b09b65dfeba634659362bdfeae30a19cbfbdd8465dfec73555d4c1c2972fd86225661c297659450659d66a535555b8c3799b42d4bf7a8c979a65372f)
(batch 7 7 11 0x14e5590b16e55d4d2f4dbbc51a5e4ab2c0b741bd49aa9a7ea6d5632c95618cb978752ac9921e16bf09b5b9862de5e858ef1723bd6665874aac9d2e5374703d4e955add363a616830b74d865a665e85ab56a156255c2cb153558a3c2c4ccbc2c4f61e495558b12aaae9e56f534dbbd934b)))
(branch 144
(batch 8 7 12 0x26e6b4317d528a726d6b3914e51455ad5374712a4e5475994e5f8c326cff51c658c30f29b19627d36ffb8b0450efab684fa9ee31b5a89ece4a2d1cbf7a89f32429c5ba6d92c72761937729b67859575bd6b28a12a5293785a6d9d61a3aaddf4b2a69d947a28ad1472b5569dadeca156ad28e1fe619dee2b59a957165648b326de72f4ecb2d1dde30c51c56d4d5646c97a8e9b5a98c5dd7d97a7616e19536a12aea6182650c141ad6caa52b21575317d14f5960986f3ae93b2ac55d1cf3b29e5eb37)
(batch 8 7 13 0x7397e39cbf1562ad664197f375b8cb2fe161873739e0e2ba2e49baa8952e49b4fad4bf77c444f89f13ea7a5a6e1ff4b283432834f135596773755856cd44d58227cad558c74dd0dce32c4f9e65b9863853b5a814f5952de7351633b55cddea2dc266c69f26af317a4dcb32969ba6d3eb513e2845ea245969e4f6aa12ab293d52f0b4f799b6822ca594f558d8c0ae953d6c61ae96f39baac5094e2ac7b4a8439eeab156951559795610eab10ea79ee96a7329122544aa6536c97793b0cf5693eb509b4aaca4ec29e76efaab246497229e862b4b91933b15a5c96b294db9e0f1b))))
(branch 126
(branch 136
(batch 8 7 15 0x4d44cd471df3b949c61ae71dacb5afea7cec77d2d161664dcdc26e96ef38d3a52d0628ee3558b716e9b18667acca593d26d62ef27ad715d5283ea95355885c9662ea9aaaa7b53cbd7ae33cc3c629722e4c752d6631c5d50eb90c54ccdd36e7062ccd4b8785ea2445a7ec38984ea6485af442d7b0f04eb0ed62dc628cac34cc065ebf0ab27d7227c2df3729cd70caab2b844cfd4f4393f3b51d7a4ed4b53c0ca975c88093eaa9e4809954f3f163476785cd1dce33c4052967acc554a7aaa6567ae426602bf26e7193bae8b308732a9c43afe960e64fa9eaa2545193eb90bad54e33c843d54caa7a3af65efb)
(branch 137
(batch 7 7 11 0x19e539ae2f56f9bbec2df3731d2631c5cadd370f053a2c5b98e2dca55ca6e1e54d554dc566eaaaae5f72f17fa8817377678cfa9cfcbfcdc80cbdf60cbbbd2c136955c89bb7b0c459375bd372f14e4dcee1f3528232e6a08b26dc33b1964eeaa4eea25dc1ed3630dae29d976fa5cd4618a5ac4a565d061eff)
(branch 143
(batch 8 7 13 0x4287952b2c5160e568b12b5ea196872c4a5a1e7952bec3d55652d531725e8a158d1df6196b10cb58dd61e101acd4c2eb472af6b13632d6363558ab26c4db2d870f1632b5624f4bd15acda989527ea3879b1ac4559075367bee6a26c26b51515390f75559bee5ee116e0f5acac55616e618f52e5629b0c37aaae1ef306292b010cab74c9621ac58cd75ba0d7a4d4225069aaf6aa32cc317ae309b439625289718687162106bf5edd66ab90b1659634d8b92f5c74715621d0616e15695ba8ab31cb952d641ae6f1ae63a94b7b7d35294dd2e1f0b)
(branch 135
(branch 154
(batch 5 7 7 0xff1c614f637d87dd8e7b472eaa8ab235d5113759bfcec3bc29d620f2b167bef0b4b)
(branch 98
(batch 6 6 9 0x568bf509374dadc83996c328ea5861d2e7a39d4d54873a9cb314e39d6631aea6465865d2d3638e5e798d732d8635d2f52e16a51512e5d252d7e25f3b17f4b083a5c2cf2bd)
(batch 8 7 14 0x2ce216e91f671cbeda1e4b6ced4b9e8cb29697a841df579d967a5a2c719f659e663ecef9d967a59e6ba3fc74aa333083936b9136839f6b33b1d261867bec9b0f250b2d6347065ba4619f6778ff30d96a1a6d2f0a2b42f4c265136598bd569e47da847d9ae7f8d785a0c569fe0795ebee5e0b2a115a3e8b27958a9c58bbc839667d8749a42c8c3479b536418e33a445867308a2873292f0b2b1508718bdb3ccc56a0e4dcecb381654e4dac4c3c28e35ed1c33df63fd0b6b9874b3cae46784bddca0d9e1633c41853d9d1618e26cee53d9cf2ffa58b920c3c9f4284619e70a59a3b2eeaa5)))
(batch 4 7 6 0x59cd70ad719ae65d0420d7ee7)))))
(branch 122
(branch 112
(batch 8 7 13 0x16e9b06f0f34d4db0c30c8094d9bcbd3633c2dd372f202c3a5ad441861cd5470f3589874d54e6e29b531e73da0aac156951074aacc4d5062c52f56a9d9efb12f808b73fcc36b8a5bcc2aea2b2ced2f1434d9b8cb1972f7dc6c4bcaea7ad77f93d8d860d54be93b0c14dbfecab52764ec093368fac1b2a6dfe107531829d8a7a9ab5575d9b856b3c2b69e9bcecaa8a756cbdf7210215624aaae9a31cabac6ab12ac31869d9a951276ab2764ecf2c727632d164ec5d69f653c89b18aa732ea2ff2fa0fbb2cec4deab355589dd74a3d54458aab053655597657fab6430f)
(batch 7 7 12 0x27a58cd42c4a5a684cb0cb17583bc9b60aa2a50a8dfd3e61cd6422a34d04cdf6c6b993e61cd6361835728eabcd4ef13561935668a599b358d8b29873590cdd5615229e9f1f14e29c9dd95629ab1c3044db0c26d56cd9a8304c39ac84305372f5291f5454117f9dd94559374d58cde1ef30ad0c12ad5b359b9775363651d51061acab997365d5e7a25f6f574aa8ab19ecb4ecf36556cd61eff))
(branch 154
(branch 136
(branch 98
(batch 7 6 10 0x4bc2465e35e162f44c93a5e9955561afc4f94a8996944d9ae704db5dfe3bcaac4d2635c4ea7aef4f8cd27dce35d0110135dc2a69746ba1e691374f87b8093d6ba6586b51ee25e4fbbd132fce35e84bd4b5397eef26e2f65ee313faa8c3a5c4d3ac9)
(branch 94
(batch 8 6 13 0x4de266521f3d12f52c43d26859576f51cca35c9d9d69f2ad0f9ebbc53cca25f1b28e53d4e7afb13fa998697a1e4ec49d4dae25eebb78ef85afca5a7a718ef28e2cca71d69f97b8e1e4fc1467597d1ca7a6ea394797b8df62544ab5c9f8c32ae1e2ba9fd4d3b42eaa5720d7eb914720e6e1373cacc479474dd6610a2eb3d3c9054e9f2269ba0c4eceb9f9378db5d6a12f53a7c4392a25c33a4d662acb1478b6a947b418e34fd1df623624e7685b5d7ee9)
(batch 6 8 10 0xe71f6cf1c6ab0e321ea3becf2b126e5a97e17eab16a5c8a3aa44fae5365f9d45391b4d956a573ba4559ce899ae39c87b3c5a843b8537477d87ba649792f54d474d89797d7efb1371f7538db5d9295)))
(batch 8 8 14 0x51c46d6ad728e2ae9e29ebf5ed54b993d14f6f29f7151cd7071a9c835ecdd6aff02ad36516694f1674712a1660da8b2154e414f93741d557ae70bf8584cbbde61eead1623dd1b56bece97383be9a38cbf4c9b467a52618ab4d9c62166f2ad7e851561329329cab5fa54799c67d8e789ab5923ccbf029cbf8da26994e894db4f356b258a3bc2b66e2e4328c956cddae4ddf72126e778a73bd925bc22d5aa7738ef39d7e1724a895538a733d5ae77dc6c2b5cf135ec24a5a1e0a33ba759226ec97992f18697cdc30e965766f1322697c3dc22eb1313ba8a9626ce1a9ab5cf01))
(branch 102
(branch 162
(branch 136
(batch 8 6 11 0xa79371534f80d043153a21d52153415bafca59368d8a917e75296da2fe1689822ccaa91164d93ec53860ee71565c94a51c14f2f32b3c2e9473ab9d5225f0170bec5e9073ed524191b18a54cdd074f85293e2fc9b5b9149513633cab218fb2cb378daa48d92f9b92f29df6e180ad470824d9e3d9942a4f62ac979ed2a52a6c26d2ae17d873aa4b712f39d52fb0b742cb21c4559955242d2b015f81ece22acca27cfaa942dc6c9)
(batch 7 6 10 0x2f6e22feaa73c2c15741858b7054c7e82ad15a2b4cf97aca29f1bb891ba0c2d92085a95422149564d342dc419d54d4e8751947d9565dba8619bc61936c9216a52eaab4ad0453e164dc1ed66fb9782cdf63ee9f75a0c6dc301))
(batch 7 7 10 0x21ef3089adc5cac489d042b6272984b9c25efba9859bec5296a16f2fbad0636e1041c3c32bed4a1630f46c4068227d01a5bdd6a1aeb543c44ccaa990197afd6e2824aaf48790121e2adce9b3c8e33ece70a726e02aba0a96da2a70139c4bc1375353ad602fb7084fad479c3c4a84fad53252b9d8b11))
(batch 6 7 10 0xbdb2c3ce74248986d5b8ef4f8d74bc27e97af6aab72aac35f8c317a71cbe1e2972914e41a65071571164dd4d4b9cc4dcf11))))))))
(branch 158
(branch 142
(branch 130
(branch 122
(batch 8 6 12 0xaa7fadd122cc7fa9c6a91338e72b7488891c56a384912245a9c426d865296e55b046196e5293f5a853a74a196e8960ce4da4a5510a362849b0536544ab5f89fb8c3068638e7e9b2a22a36b9fafd6e7127e384a513e52b05ae2a2a5c7c489823fcd538ed73f5ba0c678c57f87fd453f27f4b57d6f132cdc46a97e0b2bf5b8c59c82753fc08b52143d9f6d271588a70656aacca3b2dc21873f0cb528594688f3fcfb4d0b75f8b329596850b741b546a8bf22644d2e3549d1fe974d97ec317eb79f8ab274d51aab7759c6a2a9)
(batch 7 6 10 0x3ccb72a254556cb039ee25bb06722beabb9cffa08a51fe738c11156e9d1fe5faa4759aebda8c4cac82a49b6196ed5a895713751798b71fe15f9c9656f711ee20c57e723aeb2715baf45289f89d759c56e106b70de0f73f13aeb5b9c57b5171852d575bbac5bce4295ce5bb0453ee2e11ce7f875b9d52097abe915b93aeb5ed4626c5))
(branch 115
(branch 128
(batch 8 7 12 0xb739acc548735984da34995fad43497ead1c21c279306863053f5986d182590a08f65d5496eb3528c12fc9dacc294da14a792fac19ad0d5aab25e16ab316a2ad4a3ac34aaca59aa9d8241d3f1334ed6e5586d18c5946bad7e9d09b548b71528d429439a823cba5a4fa175693c93ae10c329cf629d560f3074fd368d5a8c32cc7b14659cec2a51e23cb759aac83a6d4ab926a5b89fa8c83a7c448b74290727f433ca6d721329b5f8b70ad2766ae116a2acf25a42157279348ab4e8ab156795ba6c70921a394a55ca1951bfd7e6a2d3475bced66d5)
(branch 131
(batch 8 8 12 0x4c88b5e9271b354545aab3236236522a49ba08c11aa7117e6aaa6a20a346af49d8b314e8b5e9944789d519364a4a5c6d26b513b13a45c4d66d570ab44d9261c31b6189fa969da2c9323654b0c888790d6970ca379268b4edc2b3388889fc88a6c9309da7b0c4996ba796f2be275c293a59519dace26484908730795e91a8b26e8e2c7292972149b84b589da5c454ec50e15e8c50f24fb85668d81656a52a3c9da8c2a43c93ae1a595138676b33d86a9ec354f29f088b154e8d1419da9536b9)
(batch 7 7 12 0x1152a2eb0a8cbe3626d116aa2428ab322e9e29c5395b6904db545ea756eeb1aa2534b4e449d453ab3708abb842dcb3af96ba78c122eaf218ab142436f5ae869d870a436fa58cf3843548d90cee9e1aa26d4b411aa5d411eb3b5aea4b0f6b7a5b84a2a6711af8b535426ca2a514b510a55b88d9ab043555216a6a9ee6a26cc55bb86d2b9)))
(branch 135
(branch 122
(branch 144
(batch 8 5 14 0x3d96e9726cab4282ad9f4319f5546ae43e95f429671365c9974346ac4659aa0feb3558ab25c5593642a3572a508d588d55295230c4694acf83d44a1a8e29ea654c0a5a1dd573579d86199f538393b2e6aad1c5f9575375a2c51d867f89f136c383861ac461b15d641c459574329c29572295aab3679e433cb718a3cd36a55c8bf2ce14a672de869b12ea396eb3558991c44592e7d1662ccb9a08b7132b32ac9faaa1455972598b3629e5aac1)
(batch 7 6 12 0xa58cf2dea7713041562ac9b5bd4c8994e28622e0e44cef2ca4d7e41d7250d135bceee214ac12af699ad047f907618b92cd9e57d534ed6e354ab30c9dadd7e2744ba3c83c4c8393a52ae56255c9791fabbae6a1fea52dcc316e2dd56bf1665385f94eeb18707388ff65ac55351))
(batch 8 7 13 0x1fea9c4cafaa65c8d5779431aaef1728d45ac4c128e9a96e16eeb16eab779e644ccb7f86ac1ccb44c3adaaef448ab3bc2dcf2f35cd0462a26143af859bac5caae8ed5778ff71c845e9aa2f4ab196c5718bd0bd75adc4796658c3cc5572ab0b94d8c5175a3857d27071913cd1ec641cbca74cc907ba9e6aed559ceddf110979d9864ed295b825cafa6d862956f41025d865bd7d3ba089b14ab760da49a8c152d45722eab1cec2ae9e2ae8e0d5abd06776977849afc1273b282a959b545f93e67ab40da47cf21e56a9b6188b678b39dae60eed))
(branch 95
(branch 97
(batch 7 6 11 0x54431612a8d2c8a9734127e15146c9b5cd06a6afc1ca9a962435f1168383ed44196a2714452eb976c4c235722d4a92e483a664216442ae455d0789883a15721728d274b3415893f20f210eb2d73fa58eb1369709d54946be55d44e2f516a2249120e59a75aa4cc23d6b5f2ac5493b4d468d523652c9b2debe9abd53301)
(branch 91
(batch 8 6 12 0x1650ac10b291112909712cc042d47a9b582ed075af65e2a35f0eb77d9c758ef5ed5e77110f2164bd4884d9d767136a193375d5c4dc7ea626ceb0ab1de80a6dd733af8305152ce26a1d7cc08a9166fa3bc6aa2b13bc8b93d717571222c915165722e5c62b4b92d224493599d65916a2449b6aa25de224a91aa5980d9e77411da3ac222896a8c14fd72ed898b9244592a48f97247cb92bf132cd045892329485eb4b)
(batch 7 7 12 0x1114048891360bb4bd16a13b55778711670112224682404b1b4aaeef1361de6b4b982f71125a95a162f54044d91138a035f16a48a82afbbcb24443bcd638a457b076a8b10e253b041648f14e7d609671316217d5759bbc568da3541de9ba0ad4a8ac4b8aa239ab4b30776cecb39518f8a7bdc4dd9d431828ac7e82182edaa94317b5559c7ad5c77982f79d860a7e59bdebeab)))
(branch 90
(branch 165
(batch 8 6 12 0xb96bb8418b5357e22282b918a14ecf5cb86d20d7a9a7e35ebeb775c4c26e7613a23cdae15698a13b59b8470a0c5e95370a76a71da4edc2b94f9112421ed72e167c1c4ec8fadc6196483ae4af8835ba3e4fece4fe87291726096f39b88659c42de2625d72e154852b3e42f50b39af5f3ad8611f0750c1726b0b9296da8f7baa42868f75cd59e286a7286b30c30b635a7d1ad7798791ae59bdd3f1663dc889e53e23c7949c1c24c4dbdd1b83a7e23c8d0ca9311a3e91e5db4aa45994e9fcd5c301)
(batch 8 7 12 0x6d4db2c26455a16424126657e261372118655d6f1360964718ef7985b9e5aa236ef13f07769071078dbbdc2ad083dc46ad5e761ef6712f572d21aaa50b73cbaeeb5f9994f8dc042f5ae3fd9614ef33fc809eaaba19011322028f11e996181a582f5405566d4d87f9aa23ecb55bdc80a0f1b548bd0979db548dbcc454ebaba76ab778a71ff130d5a1c04758e63ac9b6aa36ef17a26dfe51e36d75ba2435d1b07b98d1ecb05931a6d4a14e8d7989b23f7357c15251468851b48d4d8f69761883a6c3bd3654d4fb9c6c708358f6d70d69779ced3e2869b38c779679994753e376904291a6b608709fea73cc5556b9))
(batch 8 8 13 0x112ed1fe4d4d504b916419651f7ba95155cb8c47c592a5aa2dc75d5c5394a1e5ab3b5e88a9d65281e6af3b4baf42422ca3ed53cadd5a1e429e9f1b07b8b7b3b567769026ea6b71352ddab573ca37155cbbc3debe0ef2cc59addab3bb38165aa1654b3ba7a8f010ef47d122cd8655d67659752766d35459e768501e6eb2142c557253d1f16e1a4ed3848fadcda8914a1345b9a45d428b3a6ca399cb72676936ae42de3e2a31f59820d6e3dd36a50692953647d6e855c96582f5))))))
(branch 144
(branch 115
(batch 8 7 12 0x30572d52f61176ba7b14a0c54295294d511afbac4d91a29f1162ce40b36acee2b0f14a5e93b6294f22b3719a5e84de271162a0eaa13729f1388b1672fb14a14aa776852cec9dbb56633414b379dcd62ae914f166c33054a1374f17214b5f59c4c4d9155f8528fab71322ff15afa6d673b6ac04709aa55c62a4c84d1e521c33717e2fcb5748a327c9b0a74da3572cd16626c8789b3868eb35cb544593626e1e09b289cc23536b94fb162307)
(branch 135
(branch 127
(batch 6 5 11 0x628b11d2a565d1c4d89b6b8c526e273b19626ca3a6acb4ee2a26ccba68e375862915535974718a4d89b8989b6bceeea790bd0a9cd5725ec55c6749ea8b0e975814a8d62ba69b51)
(batch 8 7 12 0x14b50d3551c8fa86468a1a14ba94375a3682b91414d5d73709aa8eb9419de52d434d53b1df4759b55eaf30cd3545e855ae49aaf5c68382ad72d577d1dd6197472be599d266aacc3a79371d61ec9ba7d66bd11a28eab8b727c52a4ebeb36abbc6289ad4d565b45593f6f9bbee771104dd6616e4d9cc2dd664da86ab53a96761aa0b76aa95661569b60cedde2af2917e57c498a15bced66d5898a9a6c5b97e16e6725d66d528614e4dd4d4706d4d9673b08526c83338ef43d0d82ab28e51e3e2dd47a194744c44ebe9da8eb36a8c5bcd3b9bbadeaed))
(branch 125
(batch 6 6 9 0x1d629d379da7c758836295f2a4c59db5c7b9399b94f41c83a6e730cd4a9ea56aaea61ee3154e3166e9f09360b5e76e10a7bd4ad9a8aaa562216a2d672f52b652cf)
(branch 155
(branch 121
(batch 6 6 10 0x4045894ad716b3b1366b8a5cd612166ef35e7628f1b17d35827d436f2debed5c6b89f50d7d373b7ab048089adcca719a60a6c61a8e5b8c335541afa85eaeb)
(batch 8 8 13 0x326586f6758eb29f7b55cd461856c4caac26f7292262137b155bda7ce955c4413ec3658f51eaed4d9111db0938476bd5564462a13f11838e1272ed75d4c30441dee30c71a4d837b4d99641c27c9b619274f8d8eb1d226ceb7abb5425543d5377b222b7abb4f2be30dda03cbbd67113b69f850aad3ce988c547088376bad57471c2126b30a551d66ef156e976a0209b5aadc4db85ae2ccc53a48ab8c4d8b5598358794db05eae14fcec558e1658f516d4fb8c49936d79d95f0cb4cd4d3b4593550553424628c532c62a0d4a2b44d51a835eba5d6ff))
(batch 8 7 12 0x2be44ea7112221aa7d3adda12989a776b2767fd350729e7fa8e47e9a83c6c70911a79ea44529898f340480d3d1313e2e480b55364047486a9e5674755bbc2649f1ede6d79db056b4b0539733b7a8afbbd4f7687a9d34f7f8e11de75855bbdc289bb49aa260a555a9dd2ff568b7227111ea14fb5c7d56e126689bfeaa11b3aea69daf48dad45ca362e676e122aff6b85cb844d996196ed386374f3fc3b69e0d5779eae12d6196a5ba9d6ed8faae8e0c16b8a3ae6863046094775aae3ef509db05728d889424f555bbde741)))))
(branch 148
(branch 135
(branch 136
(batch 7 6 12 0x41d9b633fc7da0f3b051d66d57589b09dba8bd0b7bab54f2b39d8ab3fca3badc60c37587389b6183f8cf7b3daccc5b1d1c6a93667cee0eb90b19d85b6a6cd3fe9a39c16a935ecee0e2dc2c5965bc14778a7274b35baf5d6e9)
(branch 130
(batch 7 5 10 0xd715357d6375b8cab85b6aeaecbc6097f530cb2deae32cb32debb5f75c4c61913b4838a4c4bd6f1312615752d26b789a85d612f5b8b724dcf1360b145fe7613b5bb5d82182a51ae1feb165d7c5eb144bc574dab10ae9b5620db6314a48d765eb39baddd6e9)
(batch 8 8 15 0xd520e2cc9b276f6b15cd6432e0e3a459b8d0732d9a6bd8c2c454a96ce22e6ea5bfc354a096225c3caddaab3778cf7d8c52cc49b545c8294f2b159b3e0f3b20e89889cd433e2630e0ed55c8a52cdd241c1373b838b7010a59bad7e76a5a4d6713045ad3571d616eeb4694b75898a9abeeb4ee0eb919a1074dad57252ba682276b32f60cec3b1861d7dd62fccf26cab8fdb18cf24ebeb39dc1c0daeb5b8eb41d362fd0712f5f987694594b0a536adc5f9729b033c7f24d673bafaa66717221d7e8bbac4d421729b16e4dba44d966ef26aaa824d673baf8bdab96914229450cd57375a5c4d82ed)))
(branch 136
(batch 7 8 12 0x16e97bac2de274b08d9c94783b9c9a81c6ab6a96b39c2a7e51c66b9e0f370a5a6ecd29626ecda99373fceb46af68e058d1b359bb344dd87054889aaf44ee6eb51d630cb79fc15aee920a7d8829f658c5fadcd7afcec38cd7828b329d3b7dd1c7d94754c7dd8e7337c28bf3ecbda96384c39ccde9a2f49dcdc55676fb30c1ad36e7839071ff054dc4dec677d2c14b53d1d36b19536bbee7ec5)
(branch 137
(batch 8 8 11 0x172e71377db143ed8ad70c57d99e41cb48c133ebf3573ab441ea654e6e3fca9cde96354468ae4996ec1488a9d74127075093560b9c6596e30483a1c45966b75f83891ab973dc410e679159618246ae4e15ad555aed05ad2dfe52d9e24c355d6b71aa67becbf48867bec7f8eba9cde72f516ea08cf50873b15822fc3695f54adcab8c333cab8e3afadef6a10c316ba5adcd5b88b760b152218b5d54c126eba9cdc31583579c81b6beeb0b79c94260b15af05)
(branch 143
(batch 8 7 13 0x1071d65090960bb47a8b7212ad768e10e1a9a0c384cf41bd56b4b107a38f3197471e6297755768eb97580daa105955ab6aaed848a3d2deb411ae16652ac6ed1c27ab54628f5769b5360ed75d747a97b75d2c1eaeb6ad8c55e9a3867e4fec75355865bb47ab5d86142558c54dbd5e7370ab7a865d1d391425545ea1d5a3f4f5a3aadc23f4559062c54e2c566f567bec4fd8a7986796e831475599e6196e6d3161207b2cec66d2ae2cec68316b5b8a5ade8e5ade73f7a8c315db58c31eec6a5adc4d54211a55d634da85e646c52cdae95bb045898646c41dac585eb4b5bcfdaf05)
(batch 7 6 11 0x1ce7fd0c65966f520a196a6d2dfed71eafb0ab3eea69dbbc779397dcbca19ae282ab1af05598196b159c15ea0314ce932dd6705718628c518abd53c24589aa3569af57dd1c3d5ae779ce3d4a3b8c6194a0f74b11a3d8e336a96b753b5e0a1eb3919e4d9353156f3d54f4735df73f17e384cf7d833487538e1498ed4dab5cf07)))))
(branch 143
(branch 130
(branch 121
(batch 6 7 7 0x11b599c48dcdc565369b8b32a29b2dc2cea3378db5c0d5ab8d5aea6d825acb5d34538ab41acea2f5)
(branch 163
(batch 6 6 8 0x2dcd719618265b855626c4192aab16355acdab590c1659ae0836aa6deb410b326c36aad8220c55a6e719b56e08374add7a2dd8b09)
(batch 8 8 12 0xacd847ab54718e12a260bd5aab7212538bd3050e12ac12859f53071a0e12898a711af53559e29c709c6305eaaba9826d82f515db5c4cb78b338c8d9c713b5d465e315861ecb32ac7aa0c598b31aaab7ab3c3a460bd4e32fd575307b59836add372f1566086b9b91b0f6b326e3796e9b62b0ec69103146094d43bd536c3053d45eaaba9c3c52cda14a50a7e8371a360599bd2a7b10e4bb2c12a879f81bdc25bace971b16b1bd2a8d8871bc3d8a1398da97658c10cba8a94378659ecda9d4dd4d86d7)))
(batch 7 7 13 0x13726e4fddb470e17dcbc1e73717227eab4ad550fac82acb37db842b4a77db3c9bbcea33528262451d1b618d75a8b955d05c21de59d1c6a94f3ac6a91ac15c8bd19a11a70dad474a87796582f55594f8dd05e7151457d8eb136618eb55d1c5ad1b5b877906b729b53558aba3d05db09))
(branch 141
(branch 130
(branch 98
(batch 8 6 13 0x11349832cb6a54f8d73da9c7998638d3ef7226e71fe3edce136ff30c3fd4e9f6bcfc6b9f650cd752cb1963b0ad2fb4f8ff73d1c5396e2dd7e12653d1df606b18c7b7fa9c53e8efb4f9e72f1e614e9fa9871a7ca7226b71f6e79f853bd45294f4f16e73c4e5e2cc9f3d45b94b3ed3ed7a3ce44feb22dcd71ea6b936598b3455c69f9d9130e38ad8ca6ce65e1f67a8849c26759a4c71adcc19964ed36718e326f2659a7e8e1862954e3055914b514fcd5e737)
(branch 54
(branch 156
(batch 7 7 9 0x186f529e9bc4c09bbda7f377a92f4fe26b70a72accf113142a5c3dc46b97311689e1d4f3fa98b0ae38707ae1d7fb8da68f431ae24c9f33c978ab27e8ecb7d865d1c2f347659719bd3424d664f8935b93761cfdeae1)
(batch 8 7 13 0xff3dc5f8b7718f52deab2f286126a7749c62f42c56629e12cf7dd1c599555f9563d4e35b817e93749c7639787daac19ec619d26b31eab7a3cdc4d9475994e29d964d453937591c265d353f9b8b31437f8a1da6762774326d82a725e7f8ffa3b2c9d8acced6651d9661cddd225e2c7359b8c12f68f091114a84dcdc9560850d1d96e17d884d1cb4cedc69f14214258d373760bccacad232ca5b0dfe212c1223815c48ad843a56369a38ff159749424aa7cc39f8616c6b0cd465b842cc9b60cecf330c7aade6ed7))
(batch 8 8 13 0x5a5595ac256d2ac8cf30cb7b5cfc738e35b8e12aa14b69a7ad6a99c9e72f06b9e751b7ada272c127679aceca04db5d8259a7ce73ceb229c79aded75bcdc16665b867218691748fb13b1e7592de6ed71663fd4e6bba57a3cc3d8e15985d608304e6a3c2460b8453a8e9b7d87b2cdc69f1fe4ecc33fea22cc4fb049bb0dc2d74a830e6ee91c67d8bd3ec60bd54e22a59d8c29d8259cee6e9f182f31c6599823fcf565d1c7a861a95fe5054d0b374859d043dac4c14ada68e3043053e61a84609874d9b8ff12a60a7cc39fb5e6a99)))
(branch 136
(branch 155
(batch 8 8 13 0x405577315627c80aaec73b0abbf965bd8668d580aac809ae4fad6c7470b8a6a3cd8b511aa62d6444e6ab8d56de26ab5059cec6b4f9f680aaec609b0d6ab779ae62bcc5585b95751b7ac73b1c66b9f61c2fb62d1f0ac11ae2944fa55da2943ec8da39e695668b9adef3112d75a84f986b504fbee8e79a358b4d04d8b715d56ef35de73f28e9d9475592f11a3ec7da6f0747b097b28ebd14784dbca3a7771aa8c32dc61b5c77a7cfb04db34e9a3aac19aab7db9ec715)
(batch 7 6 11 0xef404d725f7314f44e7f4b1477493f505deab09fb0dae0bd5bd565ebf226e70ab33e9e0d753d4c9cb9e7e38413e9570b145394bb68cd0bd46af2a0a544fb16c735a382cd9f0109ba3880b34bd53cfe5efb))
(branch 128
(batch 7 7 13 0x166fb166bf0cda08990b75399a26cc32dc50b369aa51de5656359b566ef309b28eb3a082b29f24d9a6aacc6aadca6a5e1520f2f536a6c8a9aab3a3b0c22ab74d9156194159ad430cda3353b479472e6b1d053b59aae6e2d417c771cd9e3dacdf6e1)
(batch 8 7 14 0x1f644cfb41dcf590a12ddc27d9073ec97c4dcf3928e38c2dec65fbbe5e384aa8fbb1b9e6f4111373859b85f64bd471ea2aab30dab707ab04505deb3b1aaaab9d8f541e8eed0e90ad4dc1e7620eb7d568217afb070b353707a3b9c5be824fc4fd4359058db4b750d35eaf39b82f54f472fc3142f6d213f6324d6695a3bec598c12cd3e6197916747558c12845a68efb708c1182f50c3528c327d82a179cdc24d7e678c14dc528da60ab5d20a55392abd070b3445af4da24d9ead7db9e6b09))))
(branch 151
(branch 138
(branch 113
(batch 7 7 10 0x21e3ad6ebf13e4453922232d325ed8e6e0a150d4ecb2f61eff1d62fd728085ed8c3227fa09414fa033b9b89387b545f85293b4fcdd8a44457e22eb222c55e813737b19d69f18a18a6db18eb5ea456f05)
(batch 8 6 13 0xacc3c468c1708a721ecb7fd04556222fccb8290f5cba45997e0cb878b75fc44e15c8bf1c2b36ac0415affa08ff39e72166d5808a0bfc498b71d6935982f55f5b89373accbf45b561f1308d798ad26daa17b553557eef13938457e226a9c301272354e177819d87472ddea2dc4694a166954cb9cc0ac2d517227d662cca16196ee180ded36202a38bf38439d0559d1e137b17e534d509362c145bb85375320a314bdbe90538470c04bdaf341afd8dd615daad0470bd488ba4739aa70c06764d44458a9abfc7f93f050a14fb859737))
(branch 136
(batch 8 7 11 0x136ef1d271c1421daabf26e4dd664d93b26d7f0113671c3c4054e3146aa6d26424e13553e1aab367bec73a022fc38567013bed624c29d7a5fa1c405c29b2d62f6e70919e9ca031320218aa32cc4393e9b70a26d57dcfc828bf162cb166bd87887acc5496ebf809050e75c8bd5fd5501898d52fdde2dc5e96f5f1aa8297b0f17a5bafdc643c5999f011825f93e38e722cccba3c14718954f89538e1e13e950ef49ace8ebd077a4c5ea7d66304518474faf420a5e99d2651d3eb34ab55f6eb)
(batch 8 8 12 0x1511f6e10ebab8ebae8e35f438ed3831d62653a2ddc75f13729f06bedbc33d4e5b8b7759fe71daea305058b3df62dcc530414f537dcfc1837b9b93738d6eeb0a7609865cd6b38d6e5ec2ddab6b5985bdcc71d3d6b14f5326e5994e5ed6b5bd758a6782ce44edfe30c5ba2c9d93b45acdaa5459e0c560d5d5315fae871baeae354e3b4d04629c6312a9a4cb7a745fb8dd75182c3c4fc73ae461cddc22be4dafc2be93b4cdc6798226ce159b9c9fcd5ab01)))
(branch 96
(batch 7 7 10 0x3cc3ee22a08e726c35ebefb9d8e721eef9aa7c4da0e6b9ea404d7137079d8d72225b6de35ebf3b7d8a0bcdde5928244e6a504a57989cbee0a2833770873c04e31c64d9aefb88a546b9de7191335df6bd)
(batch 8 8 12 0x26b0129e35df63fc8395f7dcec1cec5c891b4f87c4489889d7e7616f1335dff4127653d5f7f94f0a5286035f9a82969efb13ba982e58b7d2a6b8a369f0f17e6bd7e2217a2dd72f34ec9d8ff89d7e82970878bf73cd6023a46197f0110135ebefb07dceea614a5edc69f0f888739e7671e7571565cbd40ad6ad7dcf1317eaf8b73854e35626384f35ccec43e262ddc657daeffa09e4829fe3a4a9c0556416d64146bc45f73f))))))))
(branch 128
(branch 142
(branch 115
(branch 161
(batch 8 6 10 0x933ad0709da950751836b54a52768955ae43ae6a97893898eb33c2e4c7a8aa4358eb3b8eb47cd546ad1026790733d2641e761cca30e60ee5d1cd8b457585f69f351823054b2155a9c9f817e6aad41cd6559352ac478e64bcee14a2d5024ca9e8ac57594713e6b15644c7947b3cab945b3c1e76b30a731926546763acc3cec5c98a5ac852f2e6326de5ccfcd65445c8a5356a32f16a31c996285296751575ab210ab908752acb3a58632add62976f9fcd4f24fcb71721ad664b26a5ca8e2754e634ed469b)
(branch 167
(batch 8 8 13 0x24c3ba8c8b26c608d526d9226d8e4be6a6b0c19da6a8f27615f3d8a59aa3c2043b9aa7b70a8e260976a8ea1aa593d87752a8c28c40bde768f27e6b4dae4385564d53b0409ac4e9edc24d95b456498203065ef3a59ec9b266ab054ad4ba11b559a9022ac9b52ced72a70d511aab99846a2e762ae6a4cc9a8d54dcee2a354930489ac8e2b4a2a34d52faac2653a6a9724d8246164db5557559fafc17e29cc4a6e973f2961829314e7b14e8bb5c4e6a0c7609ac5c8a7899ed0b9982d345539ec4557e0f340da54e8b0511e42fa5d0229cc722e2a9b9788108d53a2c27ca50f242a05726aa6e76c5)
(batch 8 7 13 0x6acec3ad3b44cbc9dc1c5585153aeb07313ac34591511a5b96940cfd3773978ab1ccc311a4c8b74e956eb998eb2acb916e9f966d50b31029b6ac1e76bf19e0eb5fb1422daab3af8a30eeb7314aa945b3a9c386ae2febeaa83da5ca3314498c1314f6a709d30526adb3d2c5385553b5f5fbae663ad35075afebe22c75ab6cf4597951282d50b316eb9a0859916ada2d9c6297e4d89d305722fc5fa8c4593ab33069b6ad567713)))
(branch 100
(branch 170
(branch 113
(batch 7 6 11 0x334a32be9f28e9fc2c15f4497eeb0a3a3abe9b99adc63846c869a0ee4dad4bf14aa71d64dadd332f09b5a89b51825c9d899468925e9b5b85aa5d4e35ca713ab75fcec5a8b551d36528274b236a9d9aab)
(branch 95
(batch 6 5 9 0x9b99adc2ae9d0814dade66136812a65f4d04dcfe16102c51d69d5b840b14d520e448eb32a7586990eb26d6e19a39a9d273b27e264896a8eb668c13ac4290226d121029b53cfd3aab)
(batch 8 6 12 0x11341c4c8eeb70b7328eb3ba0ea315241d8655d4f0d73b0eb99c8444b353e13a772363353a895b861cd4c70f675d4c44ced46d723612f2f4e96a5585a8b5294ee33ccb4508961a74ab51b2c8da9a2965e0a9329ed4d4ed9a2767d334c710735870cbcf65ba75fa274a533556a725e42d2f25eb74e9562748fa2644e7697adc25c89ceed2638972767b27619497979ad3aa919aab7e8afccc3ac975b89735cbc3d849214715a81653aeb5bb35de9b)))
(branch 160
(batch 7 8 10 0x54c99d7c38dae38e7f3b071bad6e1c6b72b4a79dd9c4fdae29cbf10740a269b0a72fd2638cbf29d576713e5fb5e774f21632ceb06351a6e8e26c26dd6b7af8eb26d5624cb7a8ce314a2ae2aa72269b1523ac51d9ebaad9d89f42c05fa3ab546ab9ad0c5f84bb2c6a875a8d3abf26d8626d6e14756bacbbd34274418fea5538b7448893ad7e31c6394e6d56dad571f)
(branch 175
(batch 8 7 13 0x19e5bcfc3dd8a38cbf6bcd438ea215a2b4ee9325e629c633d5a9703ea2d5a71ade8b6718a1ae2d4a5275964db0c6295338dae9f13632cbf1c775b3aae6638c4bb2c5292e9b12e545362a69a0e356c566b791c65f9976714a3dcf622c2b877258d6398a913aa53db2c9b4bb165e5e47ed745f99e558c535cf7519dd3c15b2f9a92f1d6658eb4553626e2735bc8e326c498d726ce34fad4449c608d3162a814dadc719354daaeb232cb716d52a0e56a4c52aac2b53e224ad0c69b5b8ad55bae4343)
(batch 7 7 9 0x59d3526acf19e19ead19ea7b3cec2a36b535860c5619374d19e62e9b6d97c7c5de66216d79a893314a2b84658931ec6b53b3e5e1af3514e14e7b27d8a46daf519dd3c31d5631c49a9e5e2ac5598ead15a55a9d9f43))))
(branch 95
(batch 8 8 13 0xa340d3d2e146811be7f550f79d84bcbcb486b4bcec2c8d64d92f41a781d5226b1326512f7ea244dacc16536b5aaa4ca9a6622c4fe829a9b51f7baac9fa3e15f4d8eb106559d64dcfe1733044a6daa24cb327e8b3ac225029b081225374d3a8eb26d332f2ce31475936b58889b0ca44a2c4d8e244acc599125913a11d092cee34b82f8e69d598b322536816aceeaab729e54c3aee7571d7558f8a5d7c2de9a3aed6274a9204eba5c7c1d6bf4f0a916e9da6a2a55cb775d566616d40d354f1521fa7520440a662a2a481236b7a68445354b96e9d75d565ec3)
(branch 90
(branch 160
(batch 7 6 10 0x1672cf5f0ebb3adc4d89b5b5863ac54aac9faae9b79856aacb6a6d6f1f0719e6ea2e35709b42d4638c6aa6d9b759fd541e65b956ebbad0c27de641c1ac8f558a54dbdc569134daddaa2dc1d644add5b435541b4818a853aae7f4f66ceca18858eba3d0c798eb6195b1f22b4f2e6aa90b2acf3a7cfd46898559aa71db49fd3def35)
(batch 7 7 10 0x29e9da86c10eb2d2f74eece3cd692d32fa7971a1d146786195667db63e1eec313e62bcc4d8f362cbd3fa785c89f6b8b953bcc5caae4bd4ecfa1d6426c79b04aba8eeb9984b89767b2c7092e354cf3bacc6a9c29b14f799c2a79786793f70da4aba223551bb4d3c102937099f079dd546199e2ae978d79fdceaa0aba3d5acf14e23c75a9d5af3a18ab2aa554ad47b3c13ed77999e6acfe9f35))
(batch 7 7 10 0x23ea1a5c8fb0ca7a3ec71476593f2ddc60d571863cd55b47a183557265a5cc7a782dd4a6aae418d8ead8fa8c136590d6479366d5c8598b326d4ac309b5cb563ef71367195da1a9e31cf75dcb718e5bab63ecd)))))
(branch 154
(branch 143
(batch 8 9 12 0x14667bec419369f85550e9b7e9ee19650d570f13f5c832ae52a0cab92b6a612eb92b4b36abed9e314649423d556950a11564da561efd1562ad3655d37599d69d618659d6315369d0cb4b9d63ad5b414dc6594e1ed36584b9d142b6d75159bee5ee1077758c34bd366a8a755864a6c64bac5c9434fc7aa76b27baae8214dacdcc7bd8c9786296b59b9859cbec6eb9bbcc6b89b0eea37593f13aeb5fa820fd4db5c5c8a54d97ec30bf61bae1f0b)
(branch 144
(batch 8 7 12 0x50b040f2b9738a764b14205860c326dcf534deb25cad44d860a6d324a96a277132aa39e6f093d566156652d42ad2e26e4ed15a1d653e39d36795cb546294f17f092863169ea56ad3430453d869b136bf739ea3aca7b0c5f8eb4d94a14eeb30572e762860ae54d22a2955960cdc2e443d4b4da7a6ec5113529131574f5c9ea38c5fc4c2fcab26d833784d545a9090eea526d822125f5828aaad73436aa3432450cdde60f5192a5508f526c87a958b4f0ab52a2a19f57a58b32ac8aa2e1f431668acddaaad)
(branch 138
(batch 7 6 11 0x5842c2bfafb9c26d5679d0c7e8e72a67d8fb73dd6fa2b4748b95faac0ad4daad2e739e45c9cefb1e644dcec1afd3c516be43c3ad7e2b536e7a98d50d556b9ec238c9b1aa70857e12ad64d041fa9b70c3e8617e719377905fb55422fdfa22cf356d046295a5f870a2d4e5b42b4ce9319262a9d36e7a7849b54e10bf1263fab6bee70ad73bae6f2f)
(batch 7 9 11 0xbe9f6b917da7b14079206aab37096114b4f16a648a89ccb09edf626e7ee162a7426dc23eeaa1727db3e9efd1f69b875afdce26c4db053f33daa29e14e7b4d861a85eae111675b9c3ed362fe7e26d8239c386aa24ebefb59b553a2e5371394d8939f96667b5424d9e5b5d6e75694f4e46489bacdc3512aab9cfc878b37db3dfb13))))
(branch 138
(branch 151
(branch 144
(batch 6 5 8 0x63a6e9ee70e37599a334ada28bf29e9b336b229c9ba6b24a28e7a7871d0d379d8e728a5153bb2cdd36d5)
(branch 74
(batch 7 6 10 0x1fa5ac449bb841fabf8888db35c214f7ec4459b85ce2fce318a9b1c65f8b54da64538874d97e88b34a1ab593450bf618c714f61bf5ce30c26d9a8d14e286ad4db25e631c538b559b35c341053c3dc214aa715a53a6c53b85934d)
(batch 8 7 12 0x44c9b1faa72fd923f466b843357f119b853d4a9b0c54d851cec50bac0928b62a6d7e8d29e5994f4dbf5ce13659b9c2bea7db5aaa116e538b5186b9358a31aab70d6b94da36723545c93653bcc27d72276b75f8b91aabf2868fadd3616ed53cd6629e26e8638c43afcb326ebed550b342dd36539133d4aaa6cc3508cd35452b9c4d94a669eaa159bf68229c5a58a9b2cc294cd2f216e9bb4b866ea10c55388d134a107946b1536c90d65998a335424dafe9a81)))
(batch 8 6 13 0xabaa85c95767a0ccc568c37e85f957553042268d5f8ab2fc52b169e1926ad3d374dc8676e70a1a6c6b9454dd545553620425536aba7d366653ca735e764cca7cedce19a469de2b44a99aaba1ccc3d4c9a68b92dcab468c92dd5a27e9b1c29f96eab66c7e82f316a2352a18efba7945534e90ab26cb7af8b738455d7e9a2c2c517e598b54f88d26d565bd7e8acd9b862b9c3353626d563f4baa5454d4a3153e618e955d361e385ce31cab51411aab11a28dfa875c99ad539df74f282334c33869a1375fa2cde6711))
(branch 144
(batch 7 7 10 0x9bbcc4d89bc6c4dcbd5a46c38cbf7599f5585b24f50ab6088d8d64dcdc142b366d565e4dc73c2ca58bf73a6f3b1463bcee19ac94dd362fcb559873acd9f2fa2887c2c7796671a9e5554f4d9552174fabcbc87cee9ad5)
(branch 136
(branch 151
(batch 8 7 11 0x16e9b4b96a39cb55993f5fa744f92e628a34d84da5d7e8d19e59a54af94e5b8cfa78b39b833cfaa764861839854934eb415bacd7e136b317e1ec8754b242d4ee4d94e59b845994ecf7db3403ea94b34db866e0e73ed4a65b68c930d3f1c6539f6a517e9bace8229c9b2fc2e4a72cccfb3bec7d864a9cfb678c93ec54afcc5b4d3c629f62fcb73145b9f63ec8b26d8aa5b48d516ebf39d6737a29450991c2754b8c35facccf192708b331464a6e8a19efb5c9455fcfc62873b85662cd861aa73cfc59889195f6cf5c843972d5166c35fa56aafd)
(batch 6 6 10 0x1665a867d3d477d89f9669d1865591e53855bed36628c32dc2f6c2a6e82ab12a4993eb559b366f45))
(branch 156
(batch 8 7 12 0x65aa6cf87a6e14e4d9f76513a9f8c71464b936b92cd2b557eb847085ba847da6cb3b68509670f166fb7e845c3c26cb37ebed2ad526e2569a5946ba0e30d0f6d061a5ea1a6cddc213626ccf5085adb5375994f4dcb3c28b33ec4d99e51d3759aad2b4529e7d8b30b326d2aab0b330d2b2f9bd35ab1b29e095bea96b23f42ac55dcd677ad3413a5cdb51b417984ad049b99ea6cbc2942e6b295858fb97bf5c214628c9555d345993f5cd045c8b930d2a1fb59536970b1365a9f6166fba6cbdab1f)
(batch 6 8 10 0x7dab4b32fc9bcbc2cc9b52c7cb694d8fbd4136678b726d66e71726297e6796d59bedaa0ab2cde62fc5f93759bee5ed58d804cd0566bf17e67966fb6acbe3f45)))))))
(branch 122
(branch 142
(branch 130
(branch 161
(branch 101
(batch 6 7 8 0xc133d1c38ea638d571c741a39397fa7c4b8a51fec125297a3aac529623fd561827fa7458a94ee28e52aad2ecf)
(branch 137
(batch 5 6 7 0x3fd2e9333ca08ff9c84dbfea22e34b1d7572af3909b3ad0254d4652b7)
(batch 8 7 13 0x9f2a2ff13f54652b71664f99eeb1824e5210b354d44c15baac19e4fd6f719484cd36136c155d5e4231412eeb71936b716e4d956c19c85fac460a7ccf17e1fe8160aac2fd5609f6ab053638c9dafca3a6dd6b7a89c42cdaa3fcc1528d72cc709aa9712ec112ebf4999e2fc1e4a5224814db0556234519564fd26bf0931aa755490a2ac9740855d452948acc2443a94a85234b225ca5282a8b05029b126354e35188d4d89fb8d2e1829b55a256e0ab60d043558a2ad835148418a5ba94b52cca50615716b3fb8ca4182ab998cf94c845f8d726c5fbaccf588a96291b354810935f936b109b90902ab60d44e36d)))
(branch 137
(batch 8 7 14 0xcf556972909731ccf16b5381029729cf6a5628c3305574dbfe662dc32cc55289760bfc5b8b32c4972dcb29d136c714a2fcb332d62237555b8b1294b760a044d9967596d237559faa65e14ec117e5398e931024bd3f599571c73f17ec1aaade775117e5394f63860a9ccb0aab06669b7f8c2d2d5719614b672cebcd5d3733618ba9674b27e29c94a6ece57d6759ced6f411c214e384c163a4cc3628ff30ccfa886a94e25eb33058e9309b63982ff1515292f52d662966f54552c30a72cea2cf0a9a8a7e5d5512527fd96964a5659dadecf39)
(branch 143
(batch 7 6 12 0x1bc9754daca9a6d866797f33c6097f77558c52fc6aacc355522fcd540a6c2dd522967b2a69b40a9e5f5106098e2feee832eea75598631c3054aa730cf34dd0426edaa08cf0714eade96097106b7b5db67e28eb31524dadca9a8eab33ca583dadc38952c3b5cfea329)
(batch 8 7 12 0x14f4129665862a9cb319779aa8bf156a70c560b2e662fca70ab53ace772108f242a5658a7242cb548b52cc275821029d63a9c04b47a7c4e91eaba3b2dc230c7993e831474f8a561b2c4f953499e6a762ce41562ac9d65865a958b3306aace9665cbd3b0a79dcfeba0a767ac432c55a9d0a62b046b91b598cb46849b058aa5908ff3546acec6a849b1cd59da72b310612e7b157334e596a51aa6197e24cff53cfd5351))))
(branch 135
(branch 144
(batch 8 7 12 0x4e426c539669363cec97d546b9565987913e27dc27f8b32e5861c55755608b91c24694acb19659aac5c9aa295562e5fe29465a35868b172156e15ab0672029d8ac789a4cab18e31c3cd1daab39dd3c6a98e26c59ced7265859936c70d720c9b63b84a58bf18eb39db5526113b5a2c9b1ae5f8d72fd1644cb94d8afaff1359cec6abad6e2e4126b39db1de62fc6589751d7263c54718bf16e2147933a6ede2e68ec116fa38972dc3cd1d72b3558ab11655ae40f2b94589dadd56b313e234a54b94755b2d9f43)
(branch 156
(batch 7 6 11 0xc7499aa13626d8e26caba3ca765a95fe23f571fe8fd2c2e49b7fd0d5314e4d9ab3b5b84788d296814b916b9354ab84ba3e9e306ceff137536188d0b3d2d5370a74b396ac113a638b3a87715cd459f13)
(branch 160
(batch 7 7 11 0xc7136c3156598619e6b39ad3c7f8f32ad7343166559363cc60aad4e1e67b166c326c59aad7223ca71de0ff755caccb58c1658fd59cd69e31cab23c0f36f9dacc559fecb1662dd2e2cc97558b73ccabacae686b129e3be8612641b1c60859cee9e3acc12e686ed558b95b8cb12e83ae586bf2f2a184db1d8631c2e4afa3c9bb3b0e6629c5fb5429dc2c722a24c9ba195759ade7713)
(batch 7 7 14 0xa7a261577750e9a53d1353432e862e4c789b3eba44c89da4a1d355220e2054e59d3c6b8558f6c72e54e31c194feb959a86b1166a1858c1c6397f83b55262e56ebf17f8389b29d8e14e5fa2cc75b8b367c4e7619e8d14b32dfe2e4cb2fcb355d3c295fe0f2c7618569735518eb367c4e6a4ece12cc658e14d99f6719675a7670859ae4c767d5432cf31aab77589dacccb67d0e5f51))))
(branch 95
(branch 97
(batch 7 8 10 0xb34fc2e56da8c7cb4a7f4f046ae41465e9d08525e8b266973aaa457e7e81a89572af334be435529e6589b20426d029d20e94ac48395741d1e53d6626e3e9916d949621373f41d3a598994f1365bc5425d1a5b8511d4814dcfc8f91f4dc1d7341)
(batch 8 7 13 0x56983512874b059d469e15a60d46aa3dc638ad05f4693f77966eb4f1532c8c12b6ab0720f43a0cec54473aa8b6c4c1c6a355122408b23dcafc1e262b44b96641cb2b177d0676d504e8b149bbe7650ca08f738973356095f182126c759cec306831f046c5457d36c163d0ddaab1519d9298f92116b29a19514853f075ca6a290cbcab89f9d6710b2c1206a33baa93f157aacec55e774309f9b444e96b3b5c7e82b7))
(branch 90
(batch 7 7 11 0x898a6952e1aa82e52e6796ee11fe58dc6872905cdd6ceb6859c4c4bae5522e48fadd822044fd029db8ce429ccf2cab789867ae45f65355156b7db68633e0f21276908e11733ba78e10934dbfcb70b32e5c25b899a3cb7af84dd9c94d7c57c4a697674da4cb2c38981e572e1172f32dc5994b4da2630436b8572c38f87fb2c4996e55855c8506658ff2de2624cab226b74489f0892052eab5cb068741)
(batch 7 9 11 0x12144a9c294ef5988d08d90b854ec710a384909eeef6aae40be792cd8e2cca3a6c90a2582166c777977163476583c97c672cd1505f57799a5c23937472de42c15cd0c136f74882cd63471062c54e4dd4d8e1669d61852e8f6d1ee384224f29b53d4d8210a670ce18c6d4b9e4c10a72da83a9bdc60c55731f)))))
(branch 148
(branch 155
(branch 138
(batch 7 6 11 0xb1a4c5a9622c56e07d4094d36a85869b32cb1aac63845ab57e29cbf17eeb0cd2fcda9b15a8b5b8a516a9b136a16185089b2c28d4096323522cd161468206c68db8ba49cac25b6a72155bb4aaac614d11b5549b14bdb0c58cfd3665890d5420cb9172469b59b63558b930cab80cea17eb36c6a1aad16ff)
(branch 144
(batch 7 7 10 0x30cd729c7f9e64256e833ec468675c95a538aaadd06ab17dacadab296d2b6aa21450ab6a29b2da52eca5556d9ca2c51d87072da16f430b7b0d459a18620d565bd55aa4e5da0fea12a29b136b730c26d562e2b7aef555944cea22de876d46ae5e6eb)
(batch 8 8 11 0xb730d05a8a6c5567230ea2ab081a89862dde67d8f32a35355884a6ca9aacb0942a89aec3a5d343853679825dae79a6d873f0bda6a5ed63b6ae5aa2db63618b115166aac97858a6c4daad9b6379bac26c8b5b9fe52c5bd445b9ff69528bf83846936bf0bf56b5431ea2e10a32a2cb52bfc26c8b468569aa9b22d4a2a297c1424d3650b55d6b730eaa116b73fc296ee9d20e2dcff56d94758a12ee8d6184d996a57fdb67313)))
(branch 170
(branch 125
(batch 7 6 11 0x13a65d1c4b96613a5296656aad8e41c41ce2ad5f8a3aac4bab572d50b39792f8992f90b844e8a52451a484e12056a2949d040c4d3ae1599132941654a4094b13b474189aa9c53a05228d5c8a8a1d2f26a4d463a35224d6a24d5c31307924e5e0f224c9e7318e8746c855acf)
(branch 95
(batch 6 5 10 0x97acc618a8cbd6eeb23e2dc7792607d2427539a856ead598c302cab6769383b5499a0e2c6a5ade3e47c558735bacc979562ad1b1511a0e65949c1d5aed)
(batch 8 7 12 0x2b4cd28f2118e50d0229475a84b92eead908b9242eb66c7c679c2234a5b84ed141769b4106e1a5a2650e2a8111a33c8d56c84f2139b6b0c20d9e70d2ca08b7504da33d03134e91f50e36b50cf4bd66166236436d20d6e1fea533cab658a394739acc6186b50d56598ab52d4e11aa12cc3568e35543b5a96b741b3e3e14ac50939799eb317750b0c9d8772cc4d9bc6791ebe314a1a77094b881274d50be3d9264ed368d06d46aaf65a58abd0cabaef4b4192f2aea1a97779cade2705)))
(branch 161
(branch 130
(batch 7 6 12 0x2fcab0ab0da9b4b9d6b712655b3c5b8b7558f72dd5790a0c67c4c545412c5fe55c4b96747558b52c59ecb19e54833cd2835a855acccb5284dadc21d6255848afc9b5bbac588f735d47499412c5562c41b481428ba915bacc558ab50b3d9a116418afdc536b70b12dd7e65822ce22f8814dadd8a970d765a94a39e6559132424858a5f5bbac50b3d1b6d)
(batch 7 7 10 0x5b8ab1661269136add5ad5113679da2ace1226ff22690b3d5a6b9e6b51fe2b4835b9e65c88abfd963b57e2ea206a36d0ad28eedc2c543b476ab6ea4e4f3b6c8557410a34995631cbf51c44d7e932adaa48443ac4559262c521b6a262d506a113a243154689d22690a350627489a3522b90831ee938992f2ac9390ab59efb))
(branch 143
(branch 165
(batch 6 6 10 0x175059936b728acf568558a74ddd68e1aab730c15a8d53b3e73852725d426cab53e168f4d27e16e26c82a0cc3a3cfceb0fda395acfba85589120d6e2448367a9c61b5c15a41a9d9e106a75ad1e9b61)
(batch 8 7 11 0x25e1722e562aba3b54b389729c5a8ad58dae7ea996b07353d8cb1d9c234b541a5e2eb631035158db68ecf2a658c20ec6cfa28bad15510b52dd065453559d840fb8daa377598ab156a72cc5baa25988535455a35428367db68e544a8a6b611065991b06aa0cf76b5b91b7989705a9c4dad761db67f050a38ab79ded3f41e8a30cf3a694d5d539b08a6ad7390e161882a0d6f3f0e11868d9f987a88c2accebbdd1c418832fd367d851ea2a555d4edb41))
(batch 6 8 10 0x5fb0c6a93b51d9efb10749aaea5854eda59b545983bd1526356c24ed53b6a5ecf7d8fb2af051f6ad12f1268d67d9c33d2f7ddb67313)))))
(branch 144
(branch 118
(branch 155
(branch 117
(batch 6 6 8 0x4dbcccb2fc14e1e4ce9b608afa3450d4d7eab17e51cf350b0c16536898bf063a3a6e8651ca744d42b7)
(branch 138
(batch 6 5 9 0x5949d95651d9661d74aba8630d4397a8e16f710bfa1aaea6286bf9da2c659369d8a714e8b0a51cd4e3167341aac4594e5593ecb1565f96a27d4228f5d3ca6ea6c1)
(batch 8 7 12 0x2ac5584fc14790ea428f233aad36c704296ea13b850b55394db0c5382dd7e5954f3b4586327d963cc355fe631fe1be7618e4f19ebe932baac947afadc5a9429f4d8ab15a93276284b7458a51cd56a71161cd5683106538835585599ca74fb2c8f8fa3c8de2acb724c9f20c9e2fc19532a11862853f050f2ab3387d07d318f25b1bc9aada568a14f8a1a7d064f17e50841db4559075d2854a5f44fdb4bfd74f267c9a6ea624cc305bad43996ea149c6c24d4e618a55ba2c569864fb2c5884fd4cf33c86521f2f3fd6a13e851e6792ba24d43b6a960a0e41e5e6451865150a6ceec1)))
(branch 135
(batch 7 7 9 0x9b153baa9dff3b296a3855d5c55937539ac7c29dfe3fcc730cb33d8a72cc539dec110656443bbd4259cd55603b60bfcc7049b057e304e953aac63956b39dd3c5f850adcbf2be9788b5bacdaa19c779365f8bf46a1c5f9062cca0b05deb75585fa4c5b926b30c15f8cf10e3cb050659aac2948d8a8a520c7960a6d8f43)
(batch 7 8 11 0x2273b28e273778d9473cc50edb3960ad42acef2cd1351c9d8a755ce69e4e4a2d1cf30c1a384dd9d4718357798f730672ab8f8cb10e5bafc32c835685b98f7530672455e654e8eaba1d043043eb2c46d3e5599eb3a38cf304cb18e9da36b39c851d56c119e2dc9f8d94755accbf0a32959e0cf47559472ad3ecba18b3156830b3286a0b05562c3478dbce3f05)))
(branch 130
(branch 102
(batch 6 5 8 0x16e8918655865d0d3e58934428a797d544bd6643cfb2ab331433553b3c16f5551c7996ea3d46862acf315747186142d5aad466eeb)
(branch 70
(batch 6 7 9 0x22cc31866297c54e3e4ce6ea1a6c4d9e6a720c14333a785598e830c7539335599e3e2ac5886755b2e86cf0b12fcab1c62fade861865baa30f3ce6eeb)
(branch 62
(batch 6 5 7 0x18aff0fba7b1c7d8c5458c3265394dcdca187b18ea7978a79dacc32cb7a18c514eb130c356a253ade6eeb)
(batch 8 7 13 0x14f50d3b51c5bb8c4ab543549f2ac4bdc66aade862fcc3186ab13250ade6eeb23e2ae8630d42cf28247d863144d99653aaea635ccb315fe13e9cb146b936284c526ceec39ba940cb5296619cb355b84528a529d26106811cc41a953ec5a785b8b74db5426e6aab8f8a51969f1534396e50553a3aac558ab27d472dd364ab56862841e699378b5499869b29c4088b32dfe398a3ceca14da7c70847164a14d9537daac28e634d88326ceeb708b24dae27cab418499bc624b23299d3626cc553829c4d99ea6ab0e69f7d89f13620d6e653ba966ec1))))
(branch 112
(branch 86
(batch 7 7 11 0xa189f9bceca18c19bcd44ddfe33c4fb066a978cf0875ccbdf63fc1158233c4f89f28b050b3555d547f9728391f50d55277510a7aae76fb67a349da6e2ce364bd652864f87d94f3b559137f8ab0d2939bd7413e9b7fa5f5560ad42ad72354ab59a0e0a57da7c7da4c1656aff0b543844d54fb113434fae447d0e0d6631f65114a358659dea5439650a26e6926e8fa861bc6baa914a1ada5d44aad8341)
(branch 70
(batch 7 6 9 0x4dc1869b32cb226f553cd734126e26c43d9eb9a1cec7da6e44d3705cb3df72faa9434dde62a2ff17232c52a6e6e33e872f09b63867d0d7262cee1e196a914a9db14b50fb339439d81b4ce23e672ca968222c9b454456873bacae6736d)
(batch 8 5 11 0x2e6770f1561869b1aa9f1aaab5c8aca8eab60cdc156b35283cedea38294b29b2266eab6090f0f214aab60cdc2dd3620d4a304609e53e1aa9f2dca54b8f31163c8f360dbcc0b0b4755d0d734112f1af3ba78ab1564d93eb9a18558994dc566e4ed414ddee25e27e774f25ea989b1564fae683431264ed3e558790b2a54dcdd82b51624ec4dd6ea3a5f555289bac46598ea53c86bb0460cbdf63fc9bbdc539fe1869729c53a4c2c5fe9b9bb056a7d)))
(branch 121
(batch 8 7 11 0x26cababcd4162469829b3ad722cdaa26c10a60ae537672a22aa8d2eab9bdad74722a2b5835755d0413b59b1c58ae4679d628eeb0f33b59b543adaa28eeb116cf5c8b3639833587849966c7142668ef46aac2c44da7d665b9470ce3c88160ccc51dd62db8762d825f4a8db555bbc7d56b9a0d0cbe8ef2a29bae88346c9b35eca2ac9b5b6b22b22deee9d87714a295426d4d89a9e45390613d36a555d74318a129d362ad62ad6094729cd719b59155beacad514e286b955850d5653ae51b3514212e355368128572172ab2859a2c450a4c5caac54445dbe86b7568c32dcaaabe173be9e6a2b946d05d737)
(batch 7 7 12 0x1264597d2be4cd7536a507726eba1269baabacbf1c64593b59857d6f5bacdd622d3b3ae6f0f053cec24cab60cd61e3348aa36822734116e2976da094b9a833d1a3154a304c5a7a9c53a2c3a4c552a6e770f899512a29b09b4e6968b2ac458b7a0c541af3b32c58a6c52aaeba2acc515605136a4d429b136b156b066eff)))))
(branch 138
(branch 160
(branch 151
(batch 7 7 11 0x10f09b4689b50cdc619554dd42fd21e2ddc611b5559d5d4d89f10eb521eb1a35974313617f558986d9b93731c65afc5fd35de58c63cec5cd768630cef10e4992abf07f2dd72b32ba15a60a1eb9898646bb6315a20583559ba6ebeed23e09fa1a6d72538c177bcc31c50eeaed0c39b8cb7f826e870f63d352a43c63d0d37075508795a8658794dcdc3c9174336ae6bae1)
(batch 7 7 11 0x21e9b066aa6830bf849b536b715da395da98c19caac3044aae5daf315faa8ab9b8236eaaba182feea30537550a14dcdc26ebe1e433ae440b05574326ea3bbdda0b5439825ca6c4d8c1235574379831eaa3fccb08765aae861ff139bd746388d3b57243cf319743558b99f93760a55c333))
(batch 7 7 12 0x9789ddc47495f2665f619bbb4e1029ea18b13058f0f7694347ca1b1de759998659c70f9782ad6e2aa1868150d84669d25fdc612ed3866f4d25e0c197cddfe1425c94d60a3e950c79dc4c2e6b2a9aab2f0cb0b54aa6e5f3770851d1aab1963057155ba460cbc2e42ac9b5ca55c2458b8ba52f60c3ddb39))
(branch 143
(branch 154
(batch 8 7 12 0x1593cd573705c93655556e1ac867c4ea30f2a22adc20a8a5c538879e52f595c92f59b859efb1626184b98f633055613a5389d1b506c13cc508bba0cb34eb3ca99e62750f18231d4211ec1388e14aaaed61664dd3f50b5e36c3ac89b147aeacc61cfc2853a2acf3aeb06822acc314215683528ab51d2b792a618eab316e6284b1b0a34629e631d5625ca52cd863ec53aac59a0d9e30c8346c799869b0594daad829d18651d562cc23506ab106a767b36a305)
(batch 8 7 15 0x1d6ab1f61d73776cbc2de8e1674797c141875551c2ab5da98bdd768eab768b3136c10c14d83ecce9b59d1c2c4b326e6ab0536f312a35dc235e96031eea60ccedaed26e3cca5b69b429b53879e6954db0c4d81836d41ddcbb84db1edb4da9850b1c14eb3a6ea6c1aa85393777305e615d36a6c2a21b6ba9b60ddc5740dae1c0abaa8a96a679d366eab0b32ba9ba394d0bf7729a30489ae89fa9a8d2c8b6aba3ce9b8b1837b4094d4fd5d36a6e6eb782d049b85bcde9a53467bee5f39))
(branch 141
(branch 154
(batch 7 7 12 0x50c79d547d83a51eaa8c307326eb29f50b05da23cc10c730d4a4bc53d6582a179cdca88a9a9c61ce6261fed717e7f8c12cd3ef719632c65a7c65aad8227c65aad6747a18b7b0c186a1a68cb30ee23cc2858a9f0249b51ac3ac8c523462d36a2a506bb0c2171a29ede9fac8a12aa9b13eaaa9c6b93e2acf327d4e30cef6f2e34784879a74eda8b066f05)
(batch 8 8 13 0x3ec2ce9f050ab6a971768b8ade0a83cdc2cc2ab5965966aba78b72cca3aae862dca59b8e1164aca8eb30b226f652874736b070a1ec9f28eb329c49b14c31775cc3888d488c540d962614f771375f9bade7e0ab306a2a710e2cca56193e54556cb0b527c30433dde8eab65d0c528c39fcddda57c186a1af8ab7095f2ad963154f4f1865bb0a11b5153ae6b8810226ca736add8262ea289b289b30c32c5a9429b4f98626d6f7bafcde9b39))
(batch 8 9 13 0x26d4518333183512a23553629cc770871d456f5d2829989995353b867e1f6e12d6275c305a8cd46089baa95505f94e5be0eab75ab8c326d3711b6da88b7196598d526eb7759deba554608386d75550ebb41075dbc70997771da32d9e70daeab519ac3c70941544d5136e12a2cf878d5166cf7d8b08b31535570d949a9554dd3f54d44628a52cc8b4fdc216e8118633d8ea114ac5a88c52947189b63a84619663156e8b4fcc13682ca5cb3bec386ab6b30660eceb9cfc459963053631ccb2cdc26a88b26d6e1666f5199f774ed760b39)))))))
(branch 116
(branch 130
(branch 143
(batch 7 6 10 0x25e5584d907455b863ac4bd17a2f686ab106718c751536b7a3c24a28ab17e4dade523043b936971561dc9b4ba566a2ac6b9bb0c4d97a26d4a26cb6a5cbd06d4da966a0a59b5822967b26e7f295b88d2dcb68bf9ba7f2912e9fa9e858529959631d3617f532a69b8dcd586d7)
(branch 137
(branch 156
(batch 7 6 12 0x10225cb29b60865982ff17da8cbd6226c4a566c51661674312652b170ac1738a5a6ca18b32eeb39b6969de1445936a8ac2aacbd6e9d13a136c1469535dd5752ac23053bb38739865bdde6e2eea527453c9b7fb042458224471a966a6d053936a5608c311ab748b165f5d0c70f64589711b554dadc45936c397bf4479662943e9b5ae0fea32dd06305511871b448a72dc20d4e5bcfc5bbadc6bd)
(batch 8 7 12 0x9b738368c146a6ca55bca422c9b13ab37392f13ae714a24c8173a9d8230427526b363888cbc1ec9b6087726dda0f6759dc11cf673a6d3a182759dcaeaa2e313b8a9829b46ca56e294b324c9fa36a8cbd3329f35142598b3294ee3b460a35372961a44196ff26c14ecb52b8e82196a5197330cb588a75eb8c546662943052652e16962cced296a529629e7699adeaa14a5bccc638815b96660ceeda9b94c3c17aff2969fa6ec39a83054a235865bd2c60d0c3e8b74e8c132c24d82c318275add1a0fab716eb35ed842dceb5eb8e52d7))
(branch 155
(batch 8 7 12 0x1963156359a7c0c69f65bfc658cbaab0c245862dd4a35e7e16ed7156ff17e2fd1a0ff53a34bf5e85faf58a0b33fd8cbeadaaeced6eeb87ca494858addae2ac5f9622fc369036115d1ae8194b8d1ab7758eb0b375adc0b3295162cd6eeb48b1458c5fdb622b880feb31da469ad236335ec3356186597f3551e13152a2718ab156b31664d551588c711549afdce2fd56911666097a628b31825ea34c5a793571a7e124547187326a7f59d1dae26a2223bddd667f17e1dc338ef5f59a4d871b)
(batch 8 9 11 0x75cbc1836d46860a96671546c5168e3062a8dd3c559451825f96e32cb775d865e0a7182e74fc2465873dbd4eff0296d29b7f860a6e13471475289b6097e27ca72cd7ad709f2ad475381ce6d60a9c5dc55d1d4acb7f84d8ff29596b113e51cff53af5af398d89126c71a9c5f9562c440a356e17abf17a5faac559365f89b0da40afedab785bac2eeab6593f0e73bb054eff085b2c32e177d17e3051a2fcdb6d58836a3441c2d6e2cca71070b5eb5e5343))))
(branch 118
(branch 155
(branch 138
(batch 7 7 10 0x598a2aab2f0cdb0cd52628f3561c6c5c8cd4c8a12fd86cb067a39474d69e2c25fcd5864a446e8f4516387afd9a22230ec2b8d1d4d01ad835f56cd612ab15a5b8b75f8fd08b5fadd662dcb320f0f11aad212bf4993526a52972ad0992359a5cafd573b)
(batch 8 7 12 0x13555c7c4f83bd7d8641dce3053f558618a6d1d571f18630c61c1dce14e65a94b355c6e8a1560d6ab2cd5b1b9ac244f88955a9a16630e7f1baa853996b511665a5c73a8e4eeaab30b34f9ce30c65a94afcfd571ba2c44ae8bf41eda156c3167139a8c32947fa770f0cba88b716e32d1a916095b130939dc1eab290ab7f8cb2dac39a8ff2cc4fb0c8994a1dd8627cc32d5671b0ffa58ad9a8e714e5095aa5a2a2c08d60cd6122cd866685968e8314e59d3ca991aad52aaeef21))
(branch 143
(batch 6 6 9 0x109a6c8539161b1a26a28bf28e9b16b6161ca48496e42556514839854d90720e9bb6ca509a389a84daa454ad6dac39cd049c8a0d4e522528ab35570f)
(batch 8 7 13 0xc321e9b0a9a9f0f4dcec61c6c14766c55ce2fca728e9b23646d36c31ce2cd4a1270f2fce74dceeab291365696615ac17392f2730f8a89b1368714e9304dd7d4716777a0aac15ac141d4e4db9d159489caac59936e70b32a6a726d570f0e7a3a1ecd02944194ec156a8eaba089ad1dcf0990d0c4444da9656ca6aa45446d8229f618acd42bf3560ca41031597a6a0c148a9c3badc48acc5ba6c48853a45822369da6e2a30c9dace0e47126b594d55ce1ff210b3a08b3a594152d360ad26d4b4111639cb759a0e305373bb693b52ca590739e76b329656adca585ab06769baaca61f13)))
(branch 138
(batch 8 6 12 0x3ec1665fb3556212bf9d89ac6c6bafca3aad87372422048b948e34e44dc861f0b2524a67627288ccc3366735a78a2ccc46eb33b13b30ca327e9d955a3a6caaa9d9b29839394ec2968a13e29d1b22d32c566c442aab0aac56963aaced9b29186b08fb2acbf99b3ba791b11a58a2c5859aab5f8b0b345885592646d7ee30956cd66e4e49cd6411b4d91bb6ce6b33b16e2dd9a1165655546a9cb3628ab95754d1b3908110229d228d6299b3b4d8c1182c509ba989b22e76aaadd5b2917d31e9e57d6112653d4cb6887b0ae34f56cd626e7)
(branch 126
(batch 5 7 7 0x5ec3ca6a6b1f08b17aab2bacb52a3e4fd0f12e6ba822729b73d0e1729)
(branch 154
(batch 8 7 11 0x5f9fe50d372945f8a5286c156af5cf1b0d71d6ab14755c7c4091f75afd7a14f1b26c5eb0455855af5822b5d7377f8b92944ed4a8d14e4dc398c340d54ee50d134db3489852cdc51c4d06277432129dcdd135988b3ec45a9c25497338a52e53eb3a797ebd73c846182fccb4bcdca7a26e71f61c76d9ba951a4fd130bf2ad662d4ab31461862dc5ce7738d4b376689fa5e156b913ee3a3bac49871a944bdc6a3ae53f4f1af13155598935a956156a5126b31562adfe83186d7328a507952a7c6694aab71846d86d75fcdd7b11)
(batch 6 8 8 0x46d410a594d540a1a8bae6eff2821474c9035583b9c998b3978c3252e783a2620ee72ac41a0e558f71671b5aa7c32861ad48daad6683d1e6f11))))))
(branch 170
(branch 92
(branch 125
(batch 8 7 13 0x19ee706d3366a147472a33594b5408b67a7e819781949b40cbdc20f629d0ee12a24bc25cf63295acf70c7e6afd12156c544f835a6c97a269d738a797f4b19f130e34f94f67c8453ceba38eb1c65fddc67d3ea32f5e89fa8f35157371465f90f2cf3b13651d1eba1d6ab33d7b2919e1169712ab310ea32da9f3e89b46897146870e6359123adc69f5ecbdaa28e9f833d7c9f9b8bf9daf62a1c238d7a9f0876a9c25e853a6d3f3f08b408f6215122cc9fa7b3dfb11)
(branch 137
(branch 115
(batch 8 8 14 0x4a4599364695a66cd453ca8a6d3a0a326e6a0da9b94d75ab1109ba089b9a82cc9baf94f26ea32f888450a348b548d0eb5196623507612fc12ea7469aa9b11a16ec14e946296cf13b3d835a449da74eab314655cf61dd1aebb097e204750ea234753194b3dbad364713633cc156ad652ed0f64cd3526acf266a5478a7a674b4b94652d3b04ed466a5bcbbd46960f64094b519dd3d6646cbb83d8cea5a7d452f2965445b8f69d59ca42ce522dca5a8ced371d)
(branch 95
(batch 6 6 10 0x7eb544d853a2c9b97bb47e91d25efd888eb0b223a8ad04438ea11d1b2936a6c23a2214f3b8e91594a2ddab726a5ea22475294fc458fd4dc55dac3)
(branch 135
(batch 8 6 12 0x8e929504bd7f8c309752b2c4089ca352a16f414bd3b5e9ec4bcb7528a7bfd2f17b3b53a2c30c870a719cf6ff46a6dc3150d527614e8b26e5ee19c8d538432c4b94e7b20dc220425cee7b236a2cf9a85e9864cd3b5b865a359f518ebf42744d9e4f6a8840b045bab41033360a6e2a09726d865b9339dd0429c9da6cf626d6e19497a6d865dd3b67d463a0b32ee7ba5b3c99977a5adc5bab44bcf64ed0e11a3db056e2f6c161a6e52ed)
(batch 7 8 11 0x3f46595f458cb70c546a9da384d55190611b151c2fd07594875338c11b506ed4dadc1dc3b9154d9d43b8599d5372976b0c504c333c30c873fd1a8eb862a30c33d06d51fe6199f1d88856d051109d26a77678cf19e54a1d5b291417f8a315f9faa49b6199e1c27b1113db3d4e1c27b30ccf4bc75dab5))))
(branch 143
(batch 7 8 12 0x11b4712f70c742ac55a04b7156bda082ad7b4117b2f709591e626cab5bd063b1512f9c85f903518e8c32ac385573f33e6afd0f321d4612eb71ed662dc318f343ad4335e642d0e21ca0b356f0f4d91d12a4a54143a3aad12a2528ad1d0e9b5589b2823063a26cad94ad44d5291594b8c14250e3349533d06ee0da09b3390f433852b418aaac2831555afd96ed)
(batch 8 8 12 0xfd24225e1373b242ab46d043065e5e88d136815b8ad3341837b90a3557298abfc32dfe5b84851b153f557110cd3b65226b0b9092f266948bf9792955bb448556f3146438ad4f92e1c32187929485561daab16397a9e94af57f0b8a91522a90c3c354a545642ab17a2355614642d1648557155bafe3a26aa0bb45993622c60a6d6e2fd57294844d95627c9b9788b17e9b09ba0a7c5faac659372f76c542b89b4684588a9cdc6bf2425fa6d6e1664dcbc3051b2104db8643154f9210bf76b04afcfc908a995d7f1555c466eef))))
(branch 80
(branch 138
(branch 143
(batch 6 7 10 0x4848dce69af315330e1290c142550912ae13bc0f2cb4ab0c2371336addda11b66bbde741089a8aef769134860a3ac9b11a76b2dc32f)
(branch 137
(batch 8 7 13 0x9cc843f6730507ec14e139e733b1fe57dce2dd5f768cd2beff9085bbf49bbb4e71fe769c216e7e9c33b9fa8c204e35b9c24fcc17697b18f6b1c64ddd5fe8d99d043149b3f55938430dfb059c8ef186fd0ad3f59216efd82881768c770a8c32ca2afdda38c768815bafe0a70a36832f20a5a8e3528c103d906b771a94fa0ff658c72dce762a6c6798673c1c6489b20c5ed5f8291d6ee315f146499377b73afd1a18670873afd1b610e32fcda1cebf2d50299668cb0c365a6c73986778da19eb330d03072a69782def69b9d849936810cb46a2d92bf7685291aff0cf21d96ed2369cb9d5b29)
(batch 8 8 12 0xc93f6a6ab12f369fa212eb46adc6689b568c526d4a32482b145054d56b2d3e505561cc670fa81242829b56e20b21242558956082046d27a6d6f4118a6089b109399366d5b8cd559972946bfc908734869a2fe522122359b414a5e617e873cd371365fca4334bf9bc25da5050b4a52f16e5589f668cb26e5f3770bbc4092a638e117e66d6430dfb417383ad3b186e1a0ccdda1868d334cf0b3126bf9d943166e16785fa6c9bb8586ed1095193b5f9060c8a3612bf10246b366e23429d1acd628cd70b9e5307)))
(branch 144
(batch 5 7 10 0x3fc858b39b8cf89b3428ea9a4c0ce37b559a46aac3e91ab77590b0c39bc6e3f05)
(branch 148
(branch 118
(batch 8 6 12 0x97ab430d365fa043c89b6081edaa49acd9a28a32eeb1f708b707326c529828755c7c55cdcbf84bbc5b848b0596304609aab7182294c161b2d3619e43b2d5a24c32cfb2f30c1f56e618ad4988b1869bbbacc4692622d0e21c931b4fac115226c8b738a326d6eeb5fc4c65986548c3518b3196c36689b39c9997726e6ec35f84dafc2cc1fc969b9ba677b19ab50cb998b3a1b3c4589b11640b2e6e32e66c3116264d54d899355662a421d7e9b09b73acef62cdc226ca919ee15acee2707)
(batch 6 6 11 0x13744c9b8e189b3418a9319aab758cd06d6096655d4326f634db5e3e2fc5bb8c5985faa592678bf73857e6e979330ce7d274ef5d13aa9049cdef612737ae860d76726d5bbae2705))
(batch 8 7 13 0x3842cdaa70ce430e2642c42d2ae10e1a6cbc27ec389cd6731f0768bf73833eeecb0e3a78cb196bf38eef6b97d4416e61dde6e3b67e1ce2ddfa575dabf17e5bb8e5e2dc9f9d6bf99d047589d1d63f4aea358a1d6b7295c72fa8871bae6739898275ae668bf17ec325e31d86b37ed44668956196e060aad06cb76d063f0505999a30e0e4ec65d7e2741768e31da71d060a09f798afa1c60cdddaef0cb769cf139a82fd36618cd2fd574116e61c163f09))))
(branch 86
(branch 144
(batch 7 7 11 0x107083ca5924a494b2464aad16ef0294eb41e83376a8166b73994aab0932ad4ac941e3a0eb64c2c559aa7f9e73744c9b99efb9ac2428aef7989919a52d043356e52ca6162dc99141bdaa6c918abd2825044a6db65aba3426f295051b137f84cdff1325231d3222cab79bbe3b15)
(branch 142
(branch 137
(batch 7 6 12 0x39c26c8d24dda73b04116304cf2d30749cee1e0c141e769313acf648609674b09b22d922cd6f3b73b847097a5f837d5d0711b3ace32f648c93856e32c152a725d96c9678679229d26a2f4a920e5994b85cf5127e55e1e5f85a9930735cbf1c297af86bb2455e0ee13784da5d332364d9d6b505fa2c5facce39da244cdaa94b856e287294cdfe11ba1ca45f9664d870c1c64d451551cec75ccdcf41)
(batch 8 6 11 0xbf1c3291562ee4556e915f8932dc7993e5b9e44d53e29d2620c935bad45bafc75b259b410798a5d0d56c10cb26d9ae1948559475ae9638d9a3ac9b32e5ec91565bafea2324f3196164c777aac798ef5b8cb55b345b8eb85afe831f19e2361c2cd4dd1c14ecd4dd0dce544275c24a453d04428e3516486497b290bd31a9dcea316a2a29f6489b11635844b24c6a773b34518519c4fe22c6b18d4e0af9c4e6ed49afe7707))
(branch 138
(batch 8 8 12 0x1ce2fd1376cdc11b5ebfe263fe9a3bc48a55da3fc77bb4c91c67796189af65f391431cf37848ef44cfb3b47f8e733e268d0ed4682fe130773dc46b8ab7f89ca2c5f9cf1b89af52211a73c4d83290fb9da3e27ca52347fb2c7594a41d1f4de12c920e7d9d6bd518b71f6e723e47e12ed5f812a8d7fb8cef9791f1e6ef0fd9bbec739fe39d4a64a559a1fc4a8bf2ca345fcbc2546497f3b46a1c5eadc7694a2dc9b6486596460a8a1835f52a551aff1925bb9e2741)
(batch 7 7 13 0x38452d365588765c7c70c1c41e826084990ec12dccf19eb518211a9326e0ec9708bf0a72968760bfc25d92cf65c4ca893770867b867233d133843865f398fbf4246e276866a26d52be73bb68242c27de673cdc66bec67867d45cf139a855d063e23e1666790f477d8e717e8783824ce2fb3990744c44d66fb70b546788728cbf778bf838cb89bb4a5a6e52df619e6a9cee189cd65309))))
(branch 136
(branch 137
(batch 7 9 14 0x1f72f0bf59a0f291ce13fa8a74bd9792f272e7276bf0bda8b8e53051861cea748845a9d4a3fce71926194f0513d9029b708619ceb3488a89395453625dc78d52ddc4b8c93fd4f3f4e861afc5469e20dc6a50d71c2a72fedf3f5ecd45e97e16e488b3618c32dd37394b864bec2dcc94da5cbf9fbf43fc4d88b5469ee79a84dcfc359fe97151a7936e712e619ce1ce8b26a9fa4e364dafe5e546771d)
(batch 7 7 11 0x484485ae4bdc3611214bd264ec32c6b70cbd214fd3c5bafc8d8bf326764bd1b20b3b4f91b20a5fced6e0c146c849786b518b1c560b3b32dfee31374f91d9d921475cf0714e29cd72126ba8e521c28d1075197f6d0a741d465faf67635c9a93f17a9ad1daf0511b4266a304bd9bc853e18321738b4cdca70c146945254a8a7f354e84b9129f5eb865efb))
(branch 144
(batch 8 7 12 0xb316eeb1335b853d3d3305f498935994e4dd0dcf131361d69314ee7a3c1c94852b24a3c1e3a30c50d3775b24fb9ac242f66e8590bac877cbcff708ef17f0b3fe9a2d4c90fa3ed4e4da0466a64a99f683a9428dc61e445b9e0e4dd137daf426e2620ee15394a3fca51864db84f220e89b9c43e0ee1458ff385828d948858eb26d6f434bc3268697a2c44dcec18ec5407d1dd47533fc4c91ab775a3e4cc8a983370a74ddc238cb6cddd72f0c19b852a9d9a4bc4594f3775b9df705)
(branch 142
(batch 8 9 13 0xbf778bf9ac2473a0a146137135b94a83b54b244d022971f22a50d3b778e730c89addd6bf18673c1ce23cc73c1c5b9fe2fdcf13608205371f0595b88aad33b50dcf132765193b8785a6771373c1dc3290518ee5ce8e5fbad863ae5e137057994739c5f8bf648bf73cee0e4a4ff0eb5f9c6252ebaba6410252d3c499668973b045b89b0592051aa70ea24d12225024cacdcee1166409712056e1225fcfd7a14e8164bf62751)
(branch 138
(batch 8 8 12 0xe7638ef44d0726d033322677cbc649c30912f12b3b648f3a68c908dd6626e75e842d2f54d4a26f4d107a6a056a950c7205074aa34bd709534bc73bec7e8b75ec4e0b3911a4c844d7a8540873cdc459f73b05eace270738841cfa2de128d20e7f9aebd20e7d99a29c1373736add1a10575b8c4dce775acca35ea447f8bd30eb24dd9a81b08e71e673a64a50e344c9b5b94a8d6086683fd465946c4c43ea63257a13b2ca8d1a28d8614e8d2f4cd73c1dc329)
(batch 8 8 14 0x1930b4bd131130cd799871fa88fb1ce2a34f13a7e982a8837837a053a2951b5d70a6c3783acde915bb8e5f139c816ee302ca6d6f1375a4435c7dc4cae9374ebad7e7125e7f9f619b778f83ec82990e357523390911f5661168d122e7759c627511f630e3f6108d8f85b926910a52dcda9b89b06530523e2267dd445fb066a44cfb2fc518a7898e17d90b30d7f3502dd7eeb468f3226eb4e86abec09b6acde26eb488b72948f9f69d07726d6e8d60c165309))))))))
(branch 176
(branch 86
(branch 138
(batch 7 7 13 0x4a535109769e63ad092fe161da8742cf30bfb1b350916e21daaeb978ef1965b85e8674aae50955bb446ddef38f897adc45bb465936ff26653e6ae789d045599a3bd1317ab77590916e55897afe12ef0b32828b5bc4dda505291d68dcd5ce132cb242758909e45b8c6eb6a97a4d49a94d19b43949a41d59b4123556e37fcdc9b943a3a2644d9e4cc58a266697b3715f89ca46695328aa9cdd4f89cd5cefb)
(batch 7 6 11 0xf726b1f296a09aa5a94319e304cf2cdcf5f0e7a8cde6b1326e7794519f3525259e774b1664eceb5b9ff3789c844de425046aca62625f370d5a5ca4858b35b8d50c13add557418f9212831f1f6504a88cf70a5efb8fb569a3b42cd2f89c6c57e267d864bac89bb66f21282858fb504c917e64bb65f1fa2c243b4296b73258b290cd3855622646962cf7dcd63efd))
(branch 98
(branch 143
(batch 6 7 10 0x64cbc858d506aa6e6eb730ca5986c994bf47589ccbdc279c5430c64cbe420814d966b74242dc519373f79b5ca5a7ec3948d73841eca30a73d9829b6bbcc17f634d84b5989b26eb379b0e6b05)
(branch 131
(batch 5 6 8 0x13e738fb39c39c73d1e8b3790c443ee2a7e8fd14d54c66d1e2b376183366e9c8cda3c55cf29)
(branch 155
(batch 8 7 13 0x2a217b59186608d730e7f7d9cc143ecca25d924ed4b09921291c2d8d3f8283ed7a51ce759cbe8a3ec828fb97a5c3852630d325a95182897bed055e89f30d9ab39a8cd2d4709fec904f986d73cd6a30d473cd1a16e123054f865a7dc2619b5931ba6c44334bd88a6a13efb304648c9146bd04c9f451af592b7718bd6bbae0b2111b5b85bbadaa2dc5b93ecd1d632d3f2f708b1bac88a0a9f1d68881236397bae0ab716e6b8cb4fbfdc6354a7a126ac144260a9f147828a766b9df715)
(batch 6 5 10 0x1fb294851508294ec990888884a9e0b1b0a735e0b29a3829d474d60b1b0b935d7a35c53cee0b214f81d6c990c14a2ad311978a74443ae0b212669ac55cefb))))
(branch 138
(batch 8 9 13 0x1c276a7cf30bd85afc9c8ed28ebd94aac6197a4e54776c1c385fe30c7fb86731328e2f5c230c196d64aaac618a332c9b20d0e4e4accfc83106334a308fa18ce953add55747768cd060a6d0eed1024da344aa8a254bdacaade71f22213626d432f70832e8ecd4bdda44489bb4e1036a34769d5432922276c6c769c21aa9135e52eb5b8e10979797e89bb5861c2cb1367e97b390b727daa5eb8dfe5043ff073519a7fca46a9c61de95768bd7fce4334b1a55da0db67485df4755cdc9ca6e2c458a6e8e50d39163476789baac9fb3c19aab06d335569b3f6662bad52f6521fa5e91ab1156cd9ad1e22fb)
(batch 7 8 12 0x5044be3e26eeb41e428d0fb5e91341cfb4691341c0876a97a67cbe8efb66c440e35e99ab39b92f51c51e7e8d0eb7389167b344852f4f890a7dae53ca79e48d07558a5e65a3af5f735113979478f8ab41d131571fa081e64fad5674541d138885ac7d1323e89cd652ed1071f6d5a39473cc9f86567bee6a26a6a95152cca1cefb9fcdd071473cc26d6e2c6bbcfd56d59b84d59f477dc7e52fd))))
(branch 182
(branch 98
(branch 143
(batch 7 8 11 0x12f4a497a52c914d649f643c51b25e6146c9858f30b730d9b0f3ee52fd09089b9ccbdc279c5426c97b0c3ad7ac9a8a721035116b39708c33cd291873987c7447535ac840b8cc3136f318e719962a462e9a609aa814dcbea25d55d0cb26dfb5115d58e8e3cc79d0d2f1ab47a8acc518a15b9e616e719edae618548dad52d5373f0912343da94369029b79b06525350b2dc8db0e4305)
(branch 137
(branch 142
(branch 115
(batch 7 8 11 0xbdca54f023582355034f9c88d2946393940a6e433b116a189329444a06a3051368d89d1e45755a8b2d2354f29b1034394814e8dbb8d5276cf4b0934b9ee4a51641d3b571ab4f9c89ca6c1651a23502a713a24d12225029cacc46cb23ad7aada8b842245de9751998b326c3854e598414d8b35f82cd7f5fb4d2e6a2d75718f4f1362dc9b2cdab4b46e7311)
(batch 7 6 10 0x4ee22b726a9fb0c9cad438652888ff4a642484bd1514e53ae12a22733f5bcecffa5b2430cff9a907949291aa70cec13729ab841dde96b730e7230cc914a41d8664a7681116bd09b5bb86a30f143306522947f8890b29b40adc5e8e3488b31fea513638e76b740bf6a305))
(branch 130
(batch 5 5 10 0x30e1252d4f88cd47388b4bce775888aa4811830f4d80a9bba5dfe9b90f97d444b9516bcedc729)
(batch 8 7 11 0x1c261cd4648bd5a4739821cea729e9b52a34718f711a52c90d3cda8b2969d52b266b110a144429e765eb2672fd25e46c1594db9e42c90b316e509029b73b56763fcafaa622c9b136c90d5a7ce676e79a826e1e0a746a6cc973cec26eae136c7a793797ce432429d2661c3c64ab29cb9e9e32461c3c56539a78c9a9b9d37357090f11a3ec4695b0f4889b2fc5bab542d52724ec4dd4e1ee12a628481ac891384f229e122dcbf38d16116a156b2411a9b9d8488a745afc538d640a6d9226c2354e4dd5e72284c9048a2cb28d56b9e5315)))
(branch 155
(branch 138
(batch 7 7 13 0xe112f6a99230e0a70cd46193e27cb1a952a39cc32947d97e97a04ca4bc39df7475c51a2129564820d4b0525e9d8e382a366a4141865bb5d1b1ba6c443865f3927639e6a294c928a3ee768d888498cb26d4a32c9b46b05c20c1bdd3d5355c2367660d760b211c23ad6e354e11c240a42c339e0e0489b676d510226ca364bfca9882905509b482a05217592f62676b771884d4c51b5490b9df729)
(batch 8 6 12 0x4bc798a170cd42ccc184c14668d525ea55087dcbea22a2ff2a2a9bae0b29046becc928e718708975ed1cc97dda68a2134b0e326d1ac117e325c654d4b137477dda66a29452936e72fc7da9a1ce79a966a8d0c0a94e3a38b71c69f16f473ce9b058d81a54a35c4be76b319a7da94ca25ea564bf466cd458d514d951295c70594c44384c9053926fb13ec146c466a4bce706bb048d982a5a78aca944686d40b05369f13b4f8a99932f75b8e0b21))
(batch 8 7 11 0x73c54485924cdcf1110f236c339e7243c326a34b39e771d20a4162a27c529ce4153f331910931ed7b69a28fd9ccbe220e351b242959214ad7829c2930d7295922e5c24bc63a36a582a7c999929cb9e42fb0e116f218e83861721a581164f926e18e863b8617218785fca45f92187a962d490b253f1d0bf253218eb9e0e0a394c244bd4e4544dca68e28f296bc1494a42e104bcd5c24548dc860a9f25290b9df743))))
(branch 143
(batch 8 7 13 0x4bd29097bee8f4112f9b855d1e823545fcd44d6a626d07a3c3c2eaab56a0e182ad2febb4194bb49789fa5ea525ed5508b72a29faaca8a7233d07a3c3ca292f5293f4bc4fd57476a86567bee52fd0d5a8860ae3395a8a8afe1e0d55b8a9c1d86bf1c23dde613707296e161ad45e83cbb66a0a976bdd6a3043197a548da2f46d3ca5daa152f7528b9a97392ba2ff1a11ef705f77a5c5f9062faddab6b08976dd67eaba0c741e73590887bb470cbd1d29e7dcd67212125672384768ab33d1ac19ac3eb315)
(branch 155
(batch 8 7 11 0x83d1c97a0eed0e36a8e73ce9617ec1afcd4598b74d9568385b8bf55b55fb292728381e5aa4bc5470a7952ca5fa12f4fbec3dd5697acd07a28fb0559f665156e359af479956cd9ac447da0e2f43ed7b119ac844bdda3b4ff2ae6a1674abb46a9da27c46a6dc32f9c82947fa3582e19087da34a38a3aacfb46d14979f6355564bcab3ed1b39888a3116272a14d8d50d5aecec6abadc6b70eb4b88f22d1a4db0ca9856ac68e1b40974758ab5f628655d4346bfc444da2b66ad571aae5315)
(batch 7 9 12 0xa3a771511588c8418667ad4e79c94143c5456651b9e771d2424cc11ad507b59af4cfa3cbc9cbf4679335e85e88d17a7921daa67d1e5f3588846ce53526acf8abec9085ec2c94bb4a3853aaeef1da090b4743cc79c74ac9579ac2e2b218788abb5292424e5215a81e5170f67c743b6529089caa2a306aa057e9b8eb9e0e0973ad7b3526ad53f42b68e2bf3516204736ac55b475585291a8b242ad67c55f743))))
(branch 155
(batch 8 7 12 0x2843240eecd52c6ea259470d3459454dd75d97c4e73050c98d8eb20a79849becad7089f609050ad4fb84f352c6e6b090a5d95858283eeef511c2528e33ed7b6907399377a88a8acd9b1b9a853b24b73cc295929f30e9b110e19795f1932f9a8cb26d6353c4f8c98dd362215330e9b050e322d7a3ace1a6cbe73151119a94512f1c73b6a89790f9d9e5c35d2a63fce7386bb358a8d71fe565d6e32ca6193e529cecd19a2ddd63fc5196eeb6a9154f8e7212709393054a9f7dd760b21)
(branch 137
(batch 8 7 12 0x10997d14049936e13561f159dc8438c50bf65e8891b2fa71aa232c9318ee329c7ea6ea63eca9a5c6a824cce9b63b9e9f2f82ce435ebe979fe4e5ce1f67399311273050fb499867f8708cd4097b214e5cf15a7cd4ac8ff3ad3b4d6a24d4648e14ece441d866497a2ddc35187870ce499a5e4eed212e5bcbdd751829450eb4dd44a8ccc0f74dd5e733b15d20f3970859c1c272b325bac9c8b724c5996e53a05c29ba8d0c4466a9c84b91e538f759ce4538275c37d59cd451672454a53566a8bb5822dab150f74d967390c920e81295365a567519dd3dcf1d)
(batch 7 8 9 0x4544ce2b1121e7395143ce79dc746a9594153e31dce53451d3f058d89ab84295ae14abd4fc145e9729cb9e42415212729ac465efb1f64e60a4152f0fb84cd485a6a82ce62a424bf43c2a30f9d93973c1e3a1aa575c3151aa709cf350ae9e507709cf1d1ce38cbd4fc164343)))))))))))))

end EndpointCertificate

open EndpointCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro r h108 h111 gap h134 h104 h124 h145 h149 h139 fork h3 h15
  rcases fork with hr | hr
  · apply closed_to 111 (by decide) [119] [134, 104, 124, 145, 149, 139] (by decide)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel)
      root119 r h108 h111 gap _ _ h3 h15
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact hr
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · apply closed_to 111 (by decide) [129] [134, 104, 124, 145, 149, 139] (by decide)
      (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel)
      root129 r h108 h111 gap _ _ h3 h15
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact hr
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
