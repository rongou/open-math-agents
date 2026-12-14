import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Source for propagation, tree packing and endpoint lemmas (Apache-2.0):
-- proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H4.lean, based on Michael Siebert's merged checker.
-- Each certificate splits on individual cells, then propagates the red 3-term
-- and blue 15-term constraints until every terminal branch has a colour clash.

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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let w := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land w.1 w.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

lemma reject_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : reject N g rounds height code s = true) : ClosedState N s := by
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
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfrounds, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfrounds, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩

  let w := advance M0 rounds init0
  have hw : StateOk N g j0 c w := advance_sound hN hj0g hn rounds init0 hs0_init
  let clashes := Nat.land (Nat.land w.1 w.2) M0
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
  have hct : c x = true := hw.1 x hxN hxr
  have hcf : c x = false := hw.2.1 x hxN hxb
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


lemma block (g rounds height code : Nat) {s : Nat × Nat}
    (hk : reject 218 g rounds height code s = true := by as_aux_lemma => decide +kernel) :
    ClosedState 218 s := reject_sound (by decide) hk

def redA : Nat := 0x2000000000000008000000800003000000000000000000000000000
def blueA : Nat := 0x0

lemma redBitsA : ∀ x : Fin 218, Bit redA x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131, 159] : List Nat) := by
  unfold Bit
  decide +kernel

lemma blueBitsA : ∀ x : Fin 218, Bit blueA x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([] : List Nat) := by
  unfold Bit
  decide +kernel

set_option maxHeartbeats 80000000 in
lemma closedA : ClosedState 218 (redA, blueA) :=
(branch 111
(branch 95
(branch 90
(branch 93
(block 6 16 10 0x8d105af894bd5667b09e4144c8ecce8b8eb2ba0c077cecaf1b7aa4ca08992a5da13176ae4d52181c686572860ef1e670474b1731f1aa3d4e95c90d061eac515d2687)
(branch 142
(block 8 16 13 0x485ea3ac35a24b9408c3172618d124abd7595c92905a8a62344f53e8f55c8f51da71619bd3a8308d7589da36063d8eb41a9c19c619ec889728d7389d2a62a4e23e467419731f1de275d70b37a6c30cde384ae114709642c8b13e8c39e8249651a6d2f89b3b4708e1989a215d5af91b8c1c4c378af5309b6ae4c92856b866e7685712720cddeb4b232252f562929252f94dc0c9e9302fa4dea4eca597ca5ab477acc2c6521c33720bd470919769037ab0cae97)
(block 8 16 11 0x186ed0fa4c586f91363ac9e2bc4488885919b1bb58610b2bc45d6bd09b7c89b888eb1aa9b37a64444f93e8359bc7ac7e8a3b415495989615165a2f4ef92c453a1f5131da0fa9b7ccc5aa87111758eb4d931085bb62b631724c5f23e6c69b618eb2c7371d657252136674ac7d661374d136992c729129c1cdc898d54ca52539633ae6f5f1da42d863b477c45d65741cac4388710e9d7a96644c751d69907aca4e21f27da58671ac5c8a93890cde2542b9d6371293890c769ab558fa1d063b44a636282691def94ebd47c843948438db8526ad)))
(branch 112
(branch 89
(block 7 16 10 0x24c498933bc49cdcca23667409ac1ad2e24d1f170816288ebac475d667478568dd2619c7e8ce9b0ce8f549bc4a89525275285222b4588791d53b4aa44194fa40aa51e2b4898f550a76914994b297210a5c76628f1da475fb3723a1da71b1ca52e57)
(block 8 16 12 0x47d2714e45d164dc744a43e652ad4391912e53c74948eb8ee0cae1faad2c71d8b98c3ad37479374b8429555492f1db788d11a714dc87538a721692a3cb90ed5c8a942d1eeb0af1b3d90513bbd847502c575a9c5c98e434d85ca435b125af8f54051d5c98ea70a9d563a0c7aadec43d4e630b45c4c8f87a8215ea574bc747ea329158894bf4ed20a252857eb2408fa567a8f829297ea4542163a195c219132b9ec7e8fd64a1c7ea6c2526b2630b8ea2d52c30fd2b93b1f624e8d47502912a64684095e3b01629250d6314ae9724592555191160be9722d1af522a063c751a597aa456211654cdb251057acf492bf44bb24b098e4f58a0f932cf5ea4a5fa915094b2a713021d050b2707d2868521892a14a99f68b32ca48f23a0af1d286434286f21d16117257c93150c8e923377ac6d5a93))
(branch 68
(branch 89
(block 7 16 9 0x11d4ec8ebbc41449c75fa24c15d264376c4c319322745720a992a85720a9947bac478f612e752b84f2765749a444e92624e0a1271d1d667378355326773a6c4e88e9c43152ebd7482ba744ea3dd627457d2f192a5dac3)
(branch 86
(block 7 16 10 0x8ebf4354bd98bb44644c4864c607417684310b21a74de87113458ef3f5061ac6aa0d0e1f215c7480a2a2f63ad549a449281528d47906578e8870a931a3ddaeb11e48433c6475c7d061da8f085cc5da8b042d173176a0d7a1aa8a881c95157698c13b3176a0d0eb9)
(branch 83
(block 7 16 13 0xeb58c6a8459f60b131162e49707140a2d064b1763262644ced5c98c5e2ec5d98c488911fa939369d258c68327840a744da3424b55829ec355362f6623add2830c9898fb3b57241489b55366333d7c153633d93b318633ac9e1362e4c70323a932fb9c21823ea95caf5063246aa45261ec41ae4c6570634e9924884151b0111312589b24c61da6d41a748646c418837cb557687)
(block 8 16 13 0x216fb086e70ef8e84698c5e91a83475da9d1167687b1768b2169b219011daeb1228b1aa929257ca6e061fa5dc4c4c52e870f29b20a46c10f317cc9daa91498d53b47c9da751aa13a4b82a44928871224ebe60ac961a843593608b769ee261164dc744591a414bb43c4c8620abb11a2366e5cc7426c4ec9b92d1423ddab98ec0c505fa12f1db7c4cc6234037d148649cce874e892a7503050812a875c7d720a2c94929d43bb44289d438ed5c85f41522bd419050459be0a24a3ad3b05051a0902ed41d544458a1071176cac13773b15360df6f04e37c2d160ea574bc7586a9))))
(branch 46
(branch 178
(branch 67
(block 7 16 9 0x24e4e27b1b25b1380810d2ac364a846a8e94c62a31531809310c6314da314a121c2441a45920be18b41414871308d21a0d76a71da8089d758a125b0b8992d0c580aa217301a0c969620c217134590c3e5ea6b0a14e850bd51649c7ca843d64f3148a4cdead)
(branch 55
(block 6 16 8 0x22618cce122619ac6e8f0489ae3a44d421ac89a455a8b1da4697a30442a6492a3a9d5985e8758e89985c4c1db0b11c9d5a831de2b727508c32c63a06ac6d22a180845bd4939423e50b98a455a93)
(block 8 16 14 0x9488290994c7522216835c848a2e7620a3463b5123a82b14215070b75835a0c8ea2c8ea4d86e70c33d90941895b0c80a2c5055a832188b0eb30d161a24ea14ad4199c19dea9d86320dd6495868f1229da5cd611333a543b6268b031acc215669933a0c1d6c5599053d44b51aed89a3d761ac404d63706e8f1da7a9764f4985687e9ad229312e75a4e83131a0895bb4c5889011428582c4d4f5f12e282ef49862a0447bac23c59bbc59bf5623f4f50f5b6ced262d94858a4430c98992554ea0c9d8c5758a14288ea747cbf5628f10647440c4cfa2cd2242c58c7586973a92b1de85cc47792b495fa2b617410fd84884bbe7614f0975ca57a57)))
(branch 211
(branch 166
(block 7 16 10 0x43bd5271ea26f7193d2c8dcec475d6232eb2bacc496da5b53d74884a1ece252b128a0ae918cc7566424949277cbd52763045ab492c05ea3ac23aa92ba456649d07531099488cc96764653b4888d202f543825319b19ac4751a8375c0c49c92be41ae0aeb6489bac45ca74459374baa63a2232d4de56c3)
(branch 168
(block 7 16 10 0x4a5252a7370ed54c643d6537124a21e12939273ad6649626bb1aa42494bae4a0c3548914ebae0a24b137eb24759538995fa296d8fa6220b5392c04a58c3afcac44c8644dfa4a5d615375a776d0c55488b3a88fdb6766f16717a59170eb549be0a24494835a9e770330dcf1d)
(block 8 16 12 0xac9493b49d8c446be4045c56385c5c4cc311f9d8d523f3b8e91d42c9dc0ed2203852169da6f1d07cd2e3a24dfa4748ec94f24a494c76d23e494c751564db6a7312e24c6be8b847aa5178e8405ab1317189c44356271717124ec729ad8f920a47563c8ca489a3a2c75f94dd42538d61e0a47488c7e964766e45529afdc6a73d2324b6d2619191ce85859e3d6391233310838598f8e9378bdc498ad242c5c71b29b6dac928c8bed8a1df5bb488e9ac9356e333bb1913088c4d77711192e216325c8ca67a233050918c93192ca6db6310388889c45056a91b7cc06be26301203692521eb2956bec8e91f80c16a745)))
(branch 200
(branch 67
(block 7 16 12 0x3f53d454a9c9c454d629d061aaa149ca421905618c6414c33581f25710d867b1866b5087ec4c6a862cf4254c7254ec254ec907e9ac2b74196c4c9289530a7a935084258a40d432522254d3a629fb3153903098d05fb1354c04282438988fa350644c89b1552bb0f9456824b52925325113ad8c5928b955d5398d04863acf911749602f5a588304341c2c206f97a9ac8aa2610121a744e9aa8b7aa4cdead)
(branch 97
(block 6 16 9 0x10522e26eb18acc427af937c9c3f4829317c9faa1479314bb243f492be682888f91fb4185cac275662147ebd4a6a75631d)
(branch 92
(block 5 16 7 0x31a341eb13298f53d90331a3c3d51a2f53a474912f55a83)
(block 8 16 13 0x3bc404ad358bb11aad4982ee52ef59cec569662a31d62c4c4a67a5689d2b4df270ae24c8d8de2826b8195b89c054224c49c75625444b95c24d62d50c589b1d5a5f13a275624b53218b095e89d11622d3a275ce430a7468bb40552851666f8295111d45d4c7a9254755b4285da0e3f4523a42ea628488a0a9518a82aa68a8f20a5363a24a1be3a8ba985992a8f12d496028ea2c5e90283a2a74538afa9e2659c6caa2147b094d6cca40a2c832fbac29e062c4ad4987ec5c8aa568b8fd94c24598571fa6b4986b14e832cc962c424c8328ab4bf1db188ea626b11f1ea5747acc475de47632939d83be3af5166166a929e320de9d8e86f216530575829c9e14e3333a0c7e89e9313208af52b6a10832786ead499be4e1318bdc4a9c74809199e8a157d17a8c14476a61fb055085e95c49d7d661fb452bf1598d062691))))
(block 7 16 10 0x111758f52b727a985742c42e4e63ab44648ca133194a9ec6830a5aec9d95dea08cbb5628f75acc989519d814f25a8a0305a984060aa70d582aeebf1324e9886b25c23dfab111e4c525414f635a8592c3))))
(branch 178
(branch 13
(block 8 16 13 0x9d538eb129618e941d6c898b941a9e5609331a543153aa7186a1648c53f4a283ae42a782a36024948d3ac1da8b89906b95dd7c11b03758a717a9d30d06214bb0f2b322661a843acc64756620c5ec75721d423a7158be4858c57eaf5869d47881c74a99434af0685b0d2e57040a763a11350a2cbe2cc80a2dd611d89a2c98a4e835c86290b4a8f48e8ce8d050c4e168b1668590b4a92b1271d285f29d4d9bc18a4313a4aa85921d28d10aa71fa11a8b89a86022e431a357687)
(branch 24
(branch 67
(block 6 16 8 0xd5274829f27e8fd1fa82c4e02274829269564a841b48626d922351648884ca421c4c46a0d76a725a5464a3e642ad)
(branch 55
(block 7 16 10 0x7ac7442e3a8b11d5ea0c9b1130d11aa75fa1d26b0c33bcd71d4589d1378ebd53624526b11364051635464c1412c6d479d5860754eb242830527b297ea4526a1083498ce2647d14192a532b11e1c50620c68a4c9e1869321c753ab3)
(branch 43
(block 7 16 10 0x58c489b450b143e5229d11d469df3b15a4688d8885cac44991aad8e8b10837588361a765224c1732d474da8d23a25c937788ebd58a819d98c488ad1869d41888c4cc311d7a911475d74b0f97eac51e4a458c745697c2ce3a91162c34b9d441883162c3106b94e858ba52e4742cc5897ddf1518a56bf522bd)
(branch 175
(branch 49
(block 6 16 10 0x129a19374a447c96c60977acdcc7c182b66e8089c97b79ac5686493d36930f53ad32bb22613b63c2413176d5517133e877a2c88a35721067d2428d27536a7)
(block 8 16 12 0x75ac43b626bb07d1d45d8cc2b49189a4ccb5506d12e611224b9a54e12f5b0da204c217a8134a9c5e2744093a991d4458eb5d984092454990926c666527a0c194bea9c5e8469f50225682af4d24b179052cc8e1269110589aec9e7b024613633ac961366d245264ec126c7848dd2e30c34b149b15a4b882a34c24b12524c4e3acc32568da444453b2d1b9551e1372512e75936b323861a74938c3959762d093938b37592b61ac432526192935089353c248a9929b279ac58903458434d84b88f25d62569ac4596615a9941aec22e2620c5d9f486a719853a045ea0a8d1db1109715a8f35889a3d762054e992584a586b1099469255e90589a9c1de7d24e955daccf667))
(block 6 16 9 0x11d5c91d84848a2e7641456c7441d0c41c2c8190145b15d61430912245ac58645435652fd1731d16253a2c3186323a7536e7)))))
(block 7 16 11 0x25ca113a4792921d2e631d6b3286143949c525b196313725af9291c4ef09b94c0c4dacf066b08b06aa54c5889018290e275b10120a80a86270b2be4790e1d47aa64af8b91b51ea18981326962a3d66bb)))
(branch 35
(block 8 16 12 0x20a7a88590b82bad921057a85ccc5da8b050c65da3b476cee4a8f5dc4c4a4ae0ed75a3d76b311e22c9b8e88f17656a1c4152a9b11721d7623c9b8eae4c64748723a1169d5e892aa485976a182bac8e92dad882aa44692d2351ea15dbd6262529702b51db1ca4e226c5e88556a1e4a284475361cf252b50f29c19ac2a42a5ea6b1d6c9438f9033d4deb010df1d4dc7e061aa9712e6b0992a51ebb05695d76eb23a80a6d6791)
(block 8 16 13 0xaf9251cf2915598882a76530bb190b1ea871ea252f553a6c4a4aac2c4652c7ad563f27a9a0c252eb252aacef062778335824f538889b9dd5456c063e1ec94a3d76b308cb5576494486aa2eebf3d3ac2b83da55555dbb6224dc41d6c7aaee2e20c1228713a40a0220d235faa98ea718ebb828356ab2103f4ed37dbc3b43b46699c7d66ab3185c4cad894c661615192a747c84ec15d73d13d466521429d92bf592c3)))))))
(branch 99
(branch 125
(block 8 16 11 0x9f85a6c1730b4d9194a5fe8b24249dfe3fc7fce429e33639498c7f8afca4b793994bfd1656d1f029c468b2a642ff06e33a3e9ba989289f094dbc6ea7af9192332925215a6b968a793e5dfe230ad8c8adaa43fc6ea10f592ab4d61fb192b72553e3ec6830b0aab2756f1e0cc6f14e579d85317a57217872521ff1553814e2aff85e3e861bc2f632571277f83d4d38f31841a4b6524a7a8c52f463292ba9c93819c9dfa222470be7b12a568ce5a15a5c91c415225f11c2ec60be6f2824e42b57321a695caf915193217f890bfcbe2c71117a32642ff2733b2ba9ca7c7ee6a3)
(branch 100
(block 7 16 10 0x4e84860af9669257eaa44945124a752f847b34de1ff5b29a9f0ff96a4a754191f23e4951f9da8c4b69a8ed0cc61258ba3cbd83a9bc86970284beff4ba6c4b84ba9c4663a8fbd86b23c44ade970f22952ea7a198c23aa74d965112590dea12f885a94cd47a8c468de474d24744698cbd8ca0dfaad)
(branch 130
(block 8 16 14 0x8fa6ea6f91392c9393087b1ac24e428fa0d5227c8d13e44c8346aec4f81266d70a3ca60a29f1072711e8d3587d106811463fd068d2f8a9a8c51a0c5189f4190c4f9866b11a27441d7c919c824a35c29337aa54244c20d428d23e17c899ad42485134b9273fc9f41aa54ef50835e8a31139689f93a0c618c34b81d4dea312d7aa0d424d90c6188d151469228f26e266b14641c7d5223c186991ec8f54a0c20e4e1072796a857624eb9d2c4d88129d4d130a9bfd463fe269724e4f92915ba9c9dfe8353ba4242a724a2a454a6c50a946a294ad9be4efd09723a476429f09da9a3b3954829c749753bd526404378a61be4e4d86f1772d7fba4137418e93efd05fa5846c854e0df5309b3a90137c7552f5518bb15b8ba2caccdc28301968528fc52a2c469266b1527f98e3a9706b23c93549be26c5)
(branch 140
(block 7 16 12 0x3db149c88093ec54bc54418d511d4084f9aa435497a976287f9518ea34518b8c7626b1162bd56bf412a8f619174948ad0d06146282512f5072712522b4341ae55aed0ad58853853a449b51d2c30cd6122a353d7c27d1d3e88eab536472762133bad986284ad0d68f899bd1a14eff3071d22e9485bd8aa78ed0c5563a45d1da0c4d2e2f47fa3b7529b550ed8ba5229b455563b4323a2b6fda0c4d06e9)
(block 8 16 12 0x6a898c7672a922e2a4d61460bec358a348bbf43e88361aa52a102a94dba45288ec4c8ed8d115488e97c4a87b2228e91d7a8c47a26c86a951b1426f1d4688eda5064c426cf226507410c5d6dfa1fab1b489b1eb4546a2e260de43071a184a686a50d2753c8fd08ebfcd3434195c4d95b2f85f26df30b51ab454d5a2c75306fa9bf64a202226ad90bd4496c689bf62e24ead092c6e9a029a4ea7273784d94e831866bafbd5f22869b28c409131134c91a9b0aea556bf4a289f84ba445913b78adc94adc9cb8d0df244c7e9762e2734394bd65aa1)))))
(branch 83
(branch 115
(branch 161
(block 7 16 11 0x46d0ecd212ff03aeb3398da3e234c52f46ab3643050cd3b68a2434f2d4568eb5da148d99228d7687056d159a6aa0e7a58c356e2a2d3dfa46c8caee0b290ca3342a2b940b55121a2b50d575aec9e93d54b160a1fe6b025a3438a0da2cd5e868b34630c5689518c8e93454620c5f5ca045a99262a4e531d)
(branch 77
(block 7 16 9 0x4286e831aa5a87ca1c319aab15691d2be8f9457dc4572cd0be58ca33190328d6a4748e89d92be45563a4a49d92bf4439413c851bfd2b1556b2421c1b50e102a90695aa14be430b575863046c75025fb18dd264c4994744e8be4e4c73b1924456a1ec584ca819cca606c5)
(branch 49
(block 8 16 12 0x3fd5928a8dca42e5673b15a485f633484c95fa2cd031019d9217fd2d8b650a5c0ea223681ae452e0657c92d06e7311925dc250e257832137323695d7c475474b7f90160c47c7da29ff73172b3092e2eaf039d8babf44c6e71513b6a9039491d9bd5c8ed2c458459527d218669f5624648ccc61345b1974474888b98ed2e0623afd4646694b8e97ec62f46aa5e762f43555acd24ab943895d8c9313b8a9724753b5da8dfe8908d5c8b94a59a46ccd2e6760519dc942e454cec5cbed46cd4387e8bd82d548ad8dff39)
(block 8 16 13 0x870fd488530d6ff122eb828ff04338d849ea234b43b141c456af5160cabb105389831daa0c2632511533885e97271278a6434387dd8ca0854a1ceb4757b733da8c4a4a13d953a78911add6b302a6827b24aa34384ed8a5ea2c94894b250e7b7d88726e8de0d6b23ac18270ae23bfcecd7030232fb2bca6c6242a9a98a9d6ca995317a0c2b57a3aca992d0620454c262e446891298c82b549450e4f01c677734381f2cd54d4d064a5f657518465032953c8ebac3544b8e9ec2ec2bb15d66b59dec5e9531422ecfa54e535b0a24953a2eceb408a2aa5724f43825aecf607ec51727b598212c91d6c54393c7f846e0ac5759ad264e44a5fa4a6324b17214590aa6a68712bb197335bfc354ed95a421da4c5ab638cbad075f))))
(branch 125
(branch 100
(block 8 16 12 0x12149cff07cc9dfe46653631fe1ff4ba98ad223251273fd523fd6b1917a3363216b2544426e5319af8ad1418aa53197f99ec6830d58883d91ee149e0a20a1a64b5327a4c2122b663298a894d8c4389489d8493d375313a94cee4b0313a948314c69d15bb1ca42f64a2c7114e8c5385039495f1e0691d909b9a1c949364a53bb1892a1ee663af88cd0c93a3363242334f70508cd542f6ab31b992716284c66c64c4b1a1c55fea3)
(block 8 16 13 0x12929a4facc2b4872324669a21d5b63949157fa0c518a52222234b7fa1c8cc15064642450e4ad1946c45720d6ad0ad8198c17c633e86325d5aa3588b14140ae8f58ced66cd1fe1ed660af9eec6b3088a3494a3e819d881126651268dafce4ce49c8fa4f052a729222f709b8fa822324f622655c48ca051ae110e23f619d8a3b193da989d9c3111468706d21c9e27b112bdc51b3948851890a4d0a1d2f50cae14dca4499418a833a4ca9b3642ff569254ec938ce45a4c4164eb34fb149093793a222b721131b2c9c6ac65fe3fc25cc63d818e7625488a16bf6333acc7f91121288c96c683958fd115a08fd309155c9191fa6570ca435632214498d6b18abfd5abd))
(branch 75
(branch 127
(block 8 16 10 0x7085751c640be68c75d250c8313d11a8574c74384fa4548ed14d2ad8caf4909012a68984985d3daa6e31d828914745687b2063a2ebf43d88da0b8632c50a324cbe256433d890a8c3e83e90cbe935688e9ec3488aa3b43b1a4cce2042f4fa2f54334aa49b41ad422a6b1153ca8c5ea0c2f9063f094d0c7951906570f222a79218898e1a1a35363f696635695307d90cf43da9a5e92146c54b288e976261e47b51bf58ac9)
(block 8 16 13 0x44c34a6c3148b409134997c7b8d5648d58c89b94826d075344e0a7b252315022c73b6a8c513b2071d62bf5926323a58c9b1037eb268231511324a9c845984d99ea61d2bda1c760a484a78edb18a1d3e3a206a7a871d40ca44a459cedfad58ce3c22a6b7087cb261211acd19a64c5494a831925882ca41fad5988f554e53151516a96394c66763bc3d9aab5082d0cc6c51aa20b217cb253648458a0b7b04dd055a4650580a2e275f0f5908ef31477a943db8424d5a50e3aa7888840b14e194c54769f31db1cdc908f58ed2d6a26f1d5ad03094b1448bf63b4323ab582458b1da1a076323b131aa081b9d4433566d58e8ad062bf6a22ce9f1d94cee323548c8c51a462c67073723aa7ca46a9533363a23abd4a493a78a9c7626ef2424851da6be59257))
(branch 65
(branch 100
(block 6 16 7 0x3fc17b25479aa3546aa3b138cbbc505fa3f51f0fd1fa6e3a7f9251aa872424768623b0398a6c24f25086d543c7df2ad)
(branch 90
(block 7 16 14 0x23aa5121a591f111594ed36d2e4e204a19b4819ec142b913ecd36d2e32550a15c9263ac7593d023540a66d5ca04f6a914a9b17226d4a4991f2a49b09b529273710249c647f2911f57e221d6d5948f70f9928a9236c2d12c62627f90e26bba0828632ed13d496623b63f11a5a1c6a8e924e8ea05a23542323f759a2815dc14415a2748a909321e22ef9285491b110e2ed3bd9abd)
(block 8 16 13 0x4a4535fe29652b90a5aa49f66815f92a7e2227e3acd04953f11668444a29f6abac2a53e8a89f13ea96abb57223a8d043c957253e52ed08744b55762267f9f47497223afd7fa2c57e267e91376c9488aaa25268bf63acd5ec647a94a52c938c6a51aa4ea7d9a24b133ac3f62675d7c66b4493ba4669d22a5d60a19a47e42a2dff1d0ebaf8759fe8b74ce57a286eb1ab1323235419a3642898b0a064f5f14a479aa44e4a7ca1c5ce9689bfd7705)))
(branch 25
(branch 155
(block 7 16 10 0x22a569438eaf458e7aa28a2d0e3a474e1067af9c2eb7fb143463a136cd05f7f82fbfcfaa308cbad13afa2d8a13ecd1557faf42a781809fe11a90c0423dff1db8b14f30513e13e6b5984a44897ce23f4f29311927e0a2ba2c4894311b138289144dfe6b62a845cc33894c9caf4349857a98bd9ac5ce864898c287190a250cbe7947a8dfec9)
(block 8 16 11 0x2f4b50b50fcf69f075b14c94995c0a73ba987ececa9b24ae8f2c62d6a60a6710eb324b5a99ed3e24c6498c4696b3b2bb542e631c76862441644342a3448c14a6a0abd15a50c86b5498fd16349c9c29b2608d324bb3dc16e72102fc151a14d7a30f050a6bd4995108d24d8b5517b31b9c7546ff226478c520447a7c66ac4d62ed293d8a31771322258dff27468409ac8989f35889a2cf6c507b5992789aec2f6a61aabb89875946c52ee428d0676288f4f88f242c5808631299dacc93c4d76798289f22644c8617b131faec5d893949ac10546aecf61053e9da810759767db0a5566075a04b2204ad32d4ca195aff4999d6b5f))
(block 7 16 12 0x28c13ebb76d042c4a659cec3fe9a236438188ebfd468d08b7f82450e24a874e821c549ee03217fb147587b7faed4613e27e4e7b59c143d862c847f93b92bf546c904292ced5a91e51827ca68199d3631427caf9e58b050a6bfd295c84f8bf0562a85161623363a1931d2b85e90182d9464d05fe60c3258a325623f11a23afc4c4689f4dc0c5a8e15e89f66accd737))))))
(branch 79
(branch 65
(branch 92
(block 8 16 12 0x1024311c2064e548ed2d553859b492893c24a990c6abde22232ff222f714a4662b0ba6944548a9465aa4663a0e7849633a48711ad898a22167838cc75ee54473d947692d39d198edf413175b365a14521a32ad2d63a46439e8a7d25a465862376dc45865a7d9212c6486863b5872d8cd361675098d2c4f6e3117b876d2e1616b1103dbb616cd5185ac448c84b617631da7bcc622cd13611aed5a8f70ea612626d54b548687)
(block 8 16 12 0x3544742a5ff19a69447e890b362a991aa495f21ac465aa1062a437fa1c4b94a29452a8d1e1fb454e94f3ac24ef7829559ab30877f8adbfdf22a6a93fc103052aacc7c8a17fab59a49c7bd4c54d27829bc8891b61075c74ea085d8e232d4950e9d22a24ef98e94b14b9090d0e49c93d8c46a4e0aff68ad46a96a414ff1d6415172550847bac1c4a92ba5c2b87ad6d024154a8b748465aaeb0e29759b0c3dea630e160eaf913b271ee56a1c6aa6e9621c355ee9b8190511942d1449b55d60ad4ec2c2cd86714b8349211d31d85a9516c1))
(branch 89
(block 8 16 13 0x1154643d4de40430ceb374bc748284462b639b86f1d68ead4974e8b1caf066b0d54648e2e424f058d9ad421d63adaa49e36a58cc0f6b94a8d54291d6a31452852cec5892aeb33b5425888bac8e86ac06333b33ae5cebb0fb093a03539b87ab45f6678283dc1542103371ec0813588125d8e6e58c496c7117d99d6a03163b539bb0d2ef723a7d825c56678282b99c298c3199bc9093a0ed8eb0daa97b688da844b64e3d475c1461bb636b53ec33a62e70b5708e1066c1339bd2a14a671da6a876c6d76a11ee384f7afad49d88f4dbec8e89b2751b0b8861c2f53ec2c8e21d6c16a8618cd1e13ac38dc14ce6f0eb23a3ae0ad5a5905a9b9e4a25c709bc12ec57a83c379829b236509053789d73bae021c2572221f6c170837bf4fb33c9c3796a3ed829b23a829430df1b76b0e6e93)
(branch 41
(block 8 16 13 0x45976a106f16a7d17691078b5237839388d2ec0fa9546ad5fed10ffa591b296ff7387509b3d4de495f673aa47d8434aad6a654c1bc46dea6707cec8282ba581f642e75dbfee6c51723144ed9a315f6b937852d1ebb468e1066cec21a4e4e9f5a223a939f424ee14abfd8a11d3ea05726f09d13ad10e721ae4fa875aa8c5c8c54990546ea63e48ea3705ac84a8934db0473a4ebb0ce488e75d87bd3445616fb45ae51a1da14b9cc6c66c860b59060c164239e375318a405762423fe5b0b5cd354245462936126d19b9731d11b49873a1d47531fe1548793a563ec858a37da1d7219c6b9bd356b4308f5c8e9828b95a91b10d425345cb841db19488f92363b5730b54a844d8a1428a1172c5408c523a205dab93a91b0ed5cc2dc2b5092a86a28d88f46dd20e224dfe49438a75535362c14dec3)
(branch 53
(block 7 16 11 0x7d89bd8ebe3ee772516b1d11e3ee4a1ea19b37b1c96bf971ea8c8324875f39d3b8de0c8d8fa0476e6eb8dab5923441d5ce0ccb10e26f7083aa747fa5cd223d36ad6087fb843853a25dfe6f26c3fcde25c6495c8148837a3c814daa47d8a17aad58a930a12d68247840b24a685726d02a11022058ab59b83ea84284ea82ba464a0ac5061628f54ead4dec3)
(block 8 16 13 0x10593a7462a2ab985a8c4586f0de2ba841bd377482b9bd724b618bb172710b95d91c389924f0c55d88710e790a938b15921fec97d95c289ee1c257c58ff7d90b2829dc645c8568cc4f25ad9bd461372882b709011197fb8686570a50e2c346992671fefb0e1928e230c571d8ebad861954649f657518b11c21a4fb7fab4ce6f49a3caf99a16b11928b58e881cdc2585ca2e166f618479cec518611db1905a9b54829528f2a88290573d4c828f547d8cb23141e5ab631d8c10eb928c5a5b549e6f0b5218c310121b145a11ac50c5829bc1835392bedaa15a325522b4799d269b)))))
(branch 89
(branch 55
(branch 73
(block 8 16 12 0x3bc254f69d0955aaf4389f6c10ea0eaa98e82760b53808c52d57a20c3889ec1602355063711e4149eb149ec66c61aa33a999d82eb0f5549250898e8fb56b85823ec80882d4e26f511e19e3a5049d80bad8a690b1894c967630562e12371356870cec62c16021d6e111977af4275fad11c246e260b592a75d73d20a26f4b0dd6b278e9f42a4809e46e54c4e96a4f46f633382a72520b011b81baa70533bad829b1195a84a4eb530ce1d486eb13d8c87e9d42d6523d60b25a9d8c0eae10955a986be07a99d5305a9c6e720fd828ed1fb05b1d4c10cea2a5199283387521c16a6eb26e82c6e3ac3)
(block 8 16 14 0x8c9193363a1fb1d5e847906eb028506fdbf953b6d8e5217a336324b08f28e3aeb44e2e4a51d0978eb14fb1860eab525e3a075b6d8e538f11228d4228275d8d6b17cb8eb2271939c739d729bd87118619e72812527d0815e92c949134a66ea114623a6aaa417b1da5a8d0658c6ad2c7e93b58d4b7792d2f1927630dd24a45191da592995a05ea23a811ea8375ad4102b99d92961854a0dd6e7c195c474374184bc7626505290c33ae533795a3620a8ca0c4092f3b09b7a90673cac186edb197b89cdf0620a26e3a47482a3283b1bad1b25ede6b23a7d88f0b1668ed475015cc647db154615376c6d8623a0976fc1955155584a7739da8c35696738d58ca0dd61291471d2656a1071d82bd451bee4e0e156bec7599c5a8812d47599d8a61b9d371f))
(branch 75
(block 8 16 12 0x61bf48c9875f7b92c46441b0c485862c6c394921a9d7dee44c0ad8a44d029108e9c51321819a0d370d59898b53b1b0d26670c7c64c3121618b1b0e52a5d7dee2c6194899299d96502914998c2a6c677895d8d132c7179b8bd0b196b349b1a234485588e15e92c4eec6934e9ac488ed12447502c512a54ddebd708b123a444a999b1d5ebbc23b37202816691955c8cbbd7ae1258e14847a8a1bd55a07170d8e332919a335064dc7dca523112a21de8ce0c9624ea63d43a9ab6d17a1c24b1facdc1cde971da78778867d1018c8ef96b34465df291da7d8d50fb2d8092d15a48af5de939d84ee337b0b17e85689d8e9f52643898466277b1378e9533071d89a56431c25048acde520c59bbde3a12ac59596b1623ac7517a1d8d8657)
(branch 71
(block 7 16 11 0x125a9b35c24dc24525c7d8e521c31f9d95c24dc223937338314cebbaf8568494928df1f29b191524e76577d9e415ec60332ee726711c1d739214ce3ad775f828473ac354c333a4c24c0cd268fce4ce23c5c3343cb56222f43eaa444c75d2e223acc38ba54b245e123b4fb30c35502eb8f95e3283)
(block 8 16 12 0x16344c7b8a55d91c1948d8f55da547a882bd5767b91ebeb524a4944eca4aefb0849d4bbb1b9c1863d87b30d6a6b1417dbdebe12b619ac80a3a274215aa99112631ed8b1f73a6c2445d202f708148b86be30d1310256d4c5287b0ea650d2819c88556c6d6a7d849065a9a3a9b27a9b91524271496a6c30e227a652fe309d66e12582b16a6eb73a4c958cda99532331d286a9ca4ae6191115f54c5c1ab11af85dd7e2f190d55d89d0bb3ea649321c16261397e91d3eda2a507eb9eca465ef0905a95cf754815df6958cae47e8d6a98e94dc10b8f8edbcf709d9e93d124ae9ba4e86c32322d622464fb948aad04949ef53126431ee24c9d8293794a16bf27b18b513b1d414889112b98382c9c1a622ef1053552a15a0ab4d4a64b6309ed16c73749c65d683))))
(branch 81
(branch 71
(branch 100
(block 7 16 12 0x33411c575d8710d24748e9bceb388c41be3af75490b0e242c8ea6e5748bf4426324263e2766f8ebdd7ac51d64390a47c4e8ff62a1c3e63a92919475ee853488a894bf5152fdc424afd70af44c64af90c6953a8490b24aa744651d70bdcde4c48ea625922a75a54f2ad)
(branch 125
(block 6 16 9 0x92cec572771f22a142b166ae4668ff7490b22ab9488870709a4af631632c6332bc2c2b76394cec8abfd5abd)
(block 8 16 13 0x58deb2914b15a6f62a4ca08fd588669eb39949f3251fa2534342e3e50461be64a3d47aa343b4f55d9747ece62e1bc7a861c76860e95e98b4b0c51a63b43c195c8e91d5ebdc3fd5a6195b2c6ad8cd8b0b4bcb4569fa768ed858ed2ed862ec335a2ad589451da5ce8b1f1095da9e336722034d57c4069a6f7f858c7fdce9a6f57e8b2d23a619151fead4757a4741eee15eab58b374683aa1c4751a0955cc25dabb15a42dde0b99c8dc5cd3c3a4b92bbfca23a47f91f43c2c43aec5c82163a91345fa3fdd2572faf5061fb3b15cc51dac30ad37a167b875214a5cdca687fab4d19bd0c569d2832baf52f19093378a5178a548831a5d8609785838c75eec5041c2e3ae95e88d08d11affa58cc6285497d0687080cec286c2eb468c511a2358af54391d7705)))
(branch 55
(branch 65
(block 7 16 10 0x2528589d8ea6c8e8fd948f94eb342292a5bc3ac2e72ff0570af53509de3e55a0eaf964842d9a939d6810be0cd508fa8121a1da2b51521530b768b51f42031f8e85b5639ccb492b9e52cd40ae4758ebaf85cdeea63a5272182b5fb31232fb05f569195cbfceb1a22ca7574e0cae15393ab4759f6938fb8cae63ebd)
(block 8 16 15 0x2d50b17254c43c2d5b5b1297090b1292e6764dc63938d445863439455afb10b1fe21d734bc189d9960622f4b080dbd8a062c651b6f5692615a939dbfc8f8bd9dae6e60c985e3c7a9424895a97064bae2f3712280810c8aad5aae6b6314b91292557a282c5328a6ac4bd5ca44194e1216ff62b25f65f10e4a8870712789d13a812ab0d421ee1da4c65b0b13a96a8476b9c86875c8c5232bd0c530e4ee109d828bd4a861995421eb2945476c657339488ef216274e225ad43fd25828779656a1fe8d0937f8bd4ec14e2c52164093b42dceb98e833502b98094c4748ea748eae58a55c56d4c56d6c6695361a044edf61f2ad6498639cc930eda4049562a746687dbd4ad948a5b9e3ab98f8ef2723e53aad2d44050258ae42548d56b2475875d6cbe14c237f905404954e9015cb147e9fe1ff392d5d223ab55cb0e169b))
(branch 67
(branch 92
(block 7 16 11 0x7697c3b42a5da152eda5aed6a470811db0b1835dd048f898c45db4b5a8b5125a093147e16ed8ca0c8a881050aa65a42d9a7513a42d9a839c85713b8fd040f2232c6832bc2d5afb222a28bd1448883a486835e9d42ee22b5202a5968ad2f44063e9b9285a90c51529a18515032d85a0ddae7)
(block 8 16 14 0x2ba0cb52ec5aa849b0c94d88324ed15a892a0d7b53021af45eaed060e2b550936068a0c689556a20d7b390fb62b2416a7d0bebd41aec778cd42841bee3e216c5142cd4dab4ca10b50d5b6d19ae71223256a5096303b42a327156bec0ba336c2b512266a4abd6883ab34648a55ec7d5a832bca41257cb255a3248103cd2ca599506d15a925222164ae655ea7452d5a2aaad0e921af61658d4b5d8454ae41576c5090b2415c7a0a6d2e438321ac6972f852d763f57b312162195352caf2141ab6da14257085a855242d3610c42d525f4bb143258a41aee02ff))
(block 8 16 12 0x264bd26c3dc82b0d3663023ac530c86932fc5c23b4b2ab43074c757a83c188e9417ad8e2e5715b12685d8cbe19a9b0f74d98c26c9683af8c3096837383ec7d8c930e8737508b6cec7aa6f435697c2f5a207522a155a324429a2bdb1a0caf2914f18c8e086c31ee634d86892d4f0ef6883f4aed1a7af506810c60ea1a4a56483aab57a574181faa1b258a18a98dcc2f63b435684b6e62e31da1b1602314c58bd41d2c254569a50a2a4bd41d0f0657018a59969f62b1926290cae554b1cb4670b1194dd5a404474fa4b47b4b11d466961c470ab454c06864362a4cbeff))))
(branch 97
(branch 92
(block 7 16 11 0x26c50a3c21d523dd3613696bd415c9642e5a4dcac6a88f76a45422b64319c3dec69b5a9bc769394585d929a1bd485976ed9689d1d411b4152936671d21eb1f5d8e91d2bba0a1d6a1aaeb176176871426f47d52ed8ca0c2354a222c547d361d22a5db3908376aed0ee7)
(branch 98
(branch 75
(block 7 16 10 0x858952b95b84a9403681294948b540a4ec222e94aa4286521eaa940a4cea1372c6ff44ad4184ea1f4b23fc309d4dea98e8ff2547ba94086a97ea4d925f1ee3dc164ce12a3fcb35b3d90d6a1213a99c899ec8e840917397ec2c223379c9378ebdd529b)
(block 8 16 14 0x54a4c50a3c1ad262d4f74d82b9264da951f370d6111329c422d4a2241967b435497c6b4984e6220a2890433297d26a912622a3fe235b24a496b75321ad53620a4c4409364ee04ce64ad420aa19c864a75362868db2433992812faa44a92d2f92920552bb43b9c1929d11d0e1649ad3a93033cdc1d9051ba76c63251d81a6d6a050ca49d9c94c949054e9ac214860f59491309e9c60b538e90c0875b122086718ed4e0aeb298adbac82832c152213aeb64cf4d6930e226e4ec14d68b1397e88b8590526f1d7b8829922b2071fa987bc14ff13964a04c21424dcff48c1413b397eb24449eed59ea6d526f))
(block 8 16 11 0x3dc4755f2ca4225c7b92f1d308f71ac47ea71d1ee972428354c147086f8e94323e832c72b03eb855337c76520b3131c294cac830416a66f7cc753a1553390dfeb51364954d2532d0ca1533794d3b055489ba3c2f89bada5e5625c4b89d4dad43fd053f516028984925f0ea574baa50623576a102460a6554873aa50e1d4a996a42c15d165954a0d2e1da82a0c54922205068707209284a044aa125741a5d422d45a8b541dfc2d4b22954f36d6c7a85f12a256726f5894a8108b37a162575b0ea4a8414ea955485f139ad99d6a9721bfd36214458c1c4cae4555b1db0b8ca5c7e91f9e8853051aa503ac154a21646bb496906fd4085d9848d4aa851ee9)))
(block 8 16 12 0x2e9140a9294675f8991ce70eb262ff1054a9d646ceb105b9ab6ff2fb15ce931fe0faff0f5415fed110247d172866346ae5521ff273bc2368245dceb95281f51a4995c4c91a49bfc468bd448ff24aeb7388d5aa1450dd71f56a0c4158a2e4c641493a583b573290eb3fe7a4a55a9373873ab4235ff133581532d88a4eff052e0aff54b4411891a18951dad57384b5d2ed1da8d5a82b99d411eb1f1db4b1da3b616e752ae4455a21c45cb465a56c5c9557fd8c948e97fd7e322e49891580bfdce1dab9131969317abfc0a2d576c6696173411291f8f54643f438fab506870a13ac8e2848493c1e51a415226b085829744b51a671921dec954846c1412d7694d733b508a907b4694233af91e2620af507a95a8d33d7d2610e6a8eb215db1923e75a73051aa2350a1d6878fab42e4f6089943a7cb572ed286f52ba85068f))))))))
(branch 106
(branch 79
(branch 121
(branch 90
(block 8 16 11 0x4845d851184fe4d87d0768738acc25b0938ba49684dc75660fe27751a4c159aa1149549f2ad1763d85d9ecba4253d27b25498eb107032ec90a2c7b8ce5d87b19d03273885dc7c93c242927114da4a06c2a0c549394d4168674c851a3aca0c0c7599c81890c140e35f0dc55c68b4d88d29a49d1fa0c5438843ce3510db41b6c74b0871a882ec74939b6832524e22e8614d66c960a51422ed63fe834d74c8552b9)
(block 8 16 13 0x5058ead07f43acc18f55a098318e40d1741929430ed49c9e3a3ac49e827f2832116958cc5a08c176c74535ea20cf56398b2596a847583cacd762132112613d5cc85d62833115b2d9dd7d1a08356b1cbb13b8e9418a8a0bac8b2864ab95485062a84a358b0f0b38f8b925a8b8e826cdec512762acc9382465a93b151a38cb34baec1f63e12749859549166f1217585dc7d8a2ee4e7da68a911537b163ab9a084db1426c939427f66acc2664ebb079a08939f4aa26c53642a966ae64b0521226ca10e24daccfe27715143254589b2c217d42a560823663151525042891b318aa2d72494b1c9c8a93b92d6d8efb))
(branch 130
(branch 97
(branch 169
(block 6 16 10 0x10c22a6f0f7c6db6823a633371363d4eb54c9414d4e4b8a73381c54eb3759417bc9caa820cfb71556323152e24e53acdd67b95b2a2a76044d95930aa4509662a42a5437153b35eb21)
(branch 175
(block 7 16 11 0x10c9b0f7908e38da2c1ef21a18a795a0c22e364565a46d1595875a4c3ae9b4125a314da334fb959082a58e5d92af59297c2ce42486b607149ace360c53a6c292e343acb2bd6420a73ec9d5ba08f45cb06563ddf667054c842a5eefbb1927494fb24e90d5493890bae827ddc6b60eb49acce38d91b24eeb0a975a4c75d6e566f)
(branch 193
(block 7 16 11 0xf526cabaa25d12b218bf284a675292556361764b97e86512874f08ca845cc864a2ec45493be6e290cac19ca6abc6f0f4d286284598be970e2831422fd363892c5243d6ab2125a342869252563909172a2ec9e83394ef71bc3d6425cbb3aeb649d1f1d2759775b958a71be3741)
(branch 199
(block 8 16 14 0xa10b75097c38cbe790be6d044a144d9f72a672ae2cc2de92909f46dca95b20cada5e9e5d1c68f91f56e9e75143b9951ab87ed54464a950d2493d44aac872a48493ba4e3a7944758eb258c53a42ed7253dd24b468939c49e92d74a341f6c2c52ed9455e363ae564f56d0bbb9cac5d890d451743c38e31c68b071dc66f1ba787bd8df74d0a10e2831ee71a5c7e2845fa6c712587ad2496c843d6925ed2d9092d1a3dc87bac8da5a90bd48a5ed43c3897117430c737c6e9e2c6c70f796871d8e2a977dd640a1549768fe2e362ee56153254543ddf62ee5765b184bb144dc5b98b21718a975c752d24a0dea97589796db6b741)
(block 7 16 11 0xbe9720cad8e3c39d471ab61168312171a5f2a4af0e511d225ae92ed949e8bda9cb9caf0e455f74d11b2e72b11e2fd8cb987e98a93b19734ac759c763469bc5b58a7e976ca46ea24ac172c58ec86b741)))))
(branch 89
(block 7 16 11 0x2e4cd0cd16ab9218a63d50e54474d064f1b0fa3350e296b91d27aa1e360fab913d5cba4546a62c725af93b7dbd64e7f14f9090e3d4b566a5c205721279dbd43c862b9cceb9a088eb9c324fef592aec1d32714f19339530539fd6e2234b93d9407f27e0e9a49ca7a9d464a4b4a49541826f5bdb492c9c5391d92925938494db4b5dd4682eb)
(branch 73
(block 8 16 14 0x3ac5fa84175429094d5247fc843f92146d850227a7d88ae417dea1eaa9083299833fc54deb2737b1d4e5a8a949c235ea8b5cd3c6097649c9b24254e4ef55f840b9c9b0de539c6ff24e14ea190bd58a12a5b5272ecb4b6942284c52434b18a3dd52939bcbb1d0a72e8455271aa4454a3c1ea912cb149087f93952a137a342ee326288b24eeb24ef7a68f718b2b0c595aeeda7d5cd04142bf939527585aa9c408e2314daa94d82ed9475cf480a3a4743f9f45a1842a71b1d1532d2ed04938754788b232b53e9631cebb1277b82a5424375d2cba815cc94939273f8914b8172ff96dc516fb)
(block 8 16 14 0x23a9b0b95dc9c1724eba69645d3c49cfe4b516fb0a7aa572494909eeb5668b57f88ca84c50714648cd4c96233452a49292da2d7cbe4645062b2d1418cc85feb9458a6ae42435b58ca69cf3b5c93b7fd0439e761931966c95762a45ab345098a242808a0cde3b1514380b35728b4db8c459fe9d813d733b3fc2e63a8b0a95cbaee656cadd545c8186dab921c7c1169b8ecdc8c9eb21a98b50f50feb9259842a58e2dd2e5f22a718e90b52e4a98edb48ec66b68b17e2ddea2a48b142909fd726fb185bb8c12ea15bbd42a450e42f545ae69e2d4f50a91367f8f88acb516b97d8eb03fd8e76465d6b90408f2551d7195c84587f3eae56ecd1c628456ec6c77a84465a7502bf49ada04aacd5caa64a83))))
(branch 76
(block 8 16 14 0x71c5446dfa40d3709212eb1d63f59a4b49890392a6c177458fd448dbf6133b1425a92722c2464ebb5f90905dbd6be3ee4f25819c624abf206f515acd418818c51c6c32521f211ea50cb586085186127ad8c2ee12e312792c0c7e8c53e8c2224a916a5fa6cda26c7d3d42f97ec533b0e821f65353725176e319a3365a4c63e20631ce29b92a0e76f90a7618e730e36173aad44106e9619c74d0a653863ba5061f4831868b71d4e420ad63a0c64b9c9b855e765ec8ba9dc662e38abfc1fe962fd762fc5ad37214583d4bef70a0bde4a9b24a479095faee0633487aec649f69b718bb11e8b1c62069b928bf08b25d1ae99090f3a62a5f21e5a8bb4b97e12ec516ae32ec7da9e9a12ee90976297e8b2067da6ebe67618539bc718eb5d99d672f)
(branch 67
(branch 136
(branch 175
(block 6 16 10 0x1270fb7b8c5ae5772503b4c6a96e75c93c38bad761f696ba42e56aed192eb3facc4252e4654e25a2b4b99890c4c56a7d93dee83)
(block 8 16 13 0xada5c12e5d9c462a46aa3d24f2d23249515b18eb25ac3add0420d3693862a5cb524e852b89b166972d47e4b441bdc7d92d3ed2e2e4ad5a8fcea4b52728630d3ac52ed9425d06ff07dc96062fc5f97487bdceb0a6fb61813d76e71762d4ff4b3ec26dceeb598b30b55393c9741dac1f72dad821a0ec64dd3d121c0d568640c96d0ca1a0c9693693baeca22c4ba0dfe093ace973117d909f63de6f451159894b14b28b9e4230ca7841e05d7438fcf41ceb95d96118ac37b88cb0cc5d0eb72db58be9b5090cd0a774df663150aac851f7391f7dd141d6a747d31a58ff9b8eb8c90f12e29d167119a25c8b38b9e9e47c7bcc5f73da9dc42fcfb92881ab498bdc3363e24b737ba064f0b554a5d0625ae9145a8bad673b))
(block 8 16 16 0x2063ae3373041aa64a93d8c598b35d850aa4fd05361c9c58d667f4087e9845dc0c2d4aa1b552c31688c9fab30bf92c0c8b6b131b18fd598831194bbec9bc6d864560616656c548cd448ca4f1f0fd2a27f598a11ea550daa9618b48f8fd12e7f59a06464418a68d0a6a922aa89198f8ac29c9d865db5dc415325458b929c235725fa2d861fc5d9fa3f90d663dc5c90c7b93d075f1314b9d6262209fa184b93fd2d6620c29c6d864958b81e0c4b85dc96061d71f18abb59b9c4d88193c9741875c7c4b496bb59cec4852e14c25ec6fb6184d87aa6f063d6be3ee4f25818f72868db0c938bb92c0c0a71b6188b2ee8649cb9c7c5ce3f2581e3c848536181eb27b8cb429eaa80c868617f1f0f554c9415a5f96b6d92a6e0783a68431ee9704da4f8d60c554fb4ddb64b039dbe4739371734d4583a486b5484086ad5aa5d06ff))
(branch 58
(branch 157
(block 8 16 13 0x9741c743f6624c45cd463b0f29a20ce54bc64ad8b949873d46068b09b7187597c98a9ab94987fb9444572eb25a98be447cadcb622e94189b06714b47c9e838cbad6644472c6488a332d4769e0509f6931d1cf151d61f496ae5d3111ca20c33acc41c7dd63ac7d1ff6d74c670eb52622b48f91f3eacdd62ec759cab516188cb440dca75c64418bb59b9d721425aaa51516a3dd17034dc94255223a410671afae43a5661c43facc476a2835cd2d6a0b949d2c22e96b502cccee33ea5c759d21d6b97fa0e321eeb90a6e15728317274acc535724755559bae1e26c13cb19fd06b90adc64a619d362dcb941b8c1f4b93f49b33acdcf0912649462c2462bfcfa2225fa4d221fc3f87aa3606932063fa0c819637fa2d722a492c0c5092d5c9fc819ee8b04754b1d36fb)
(branch 166
(block 8 16 16 0x187278f895149619eaa1b8cb45feaa80c840c750c9dea17f034d8b54ac1e9c52118ea161c947588cd25212335122a466a2812f647d51b9e1d86166972c70f849630758eb2fdcea2a92c61ef51b9c0e4a083a1c7e9e5549088cd44e3c3b0c8fd3c87a33092d21d7690e58191f54db6a325a98eb2068c8f540d19409033ac2a5d3155470ec32074f05aa6dc612f432034b5988cc3cb55cc243dd622e4a904ddb696e5a8a0325c181d75192ad445692286033716d74875d464b0f16923e90e45d23f543a4cb4808b5758bb74c66d71d121498fb4889b80893c2480a1325145425d321b2892c0c1f69314b75c66da30c48c9ec35305adb63a7da3343a892716174ad409ae9b0cb461c3c3a4edb0c662b2f1214565a2ec5dba42ed7250d86e38c84991545ae5f615c1c52ea12b4908e947519a89218aae56aff)
(branch 175
(block 8 16 12 0x97484be2ec759fc3f8671190d6611e5fb0d1638c5a9f67f0ce38d16231ea8ac0d364945d909b6a547da12e525b2107a97eb64aea22325f2c31525751d08b53f490cb6ca24b650ed928b0bb57315bea044b61e90861c3d2d8ad65272f05da0745498f72eec61eeb9106ed6687b8b92fdda932ce4e0f756c941266756bec7bb3416b2d3f8fb7bcc42e4ce668455d28396c253628ab915156e8b6b16a4b573091315cbb5d711)
(branch 184
(branch 142
(branch 118
(block 8 16 13 0x56c544644b573494090f4b6b2711eeadcdcc68bf2865af512e25d860e2509064f75acc8a8c6a2ac39b85c9ec5f9559b94e4f530ad19ab3758a917e55106284832988f2ccce5d0bf29859954a9338b45c8a17b9558f95c54a4e1432d1730f1f87d172912bd64548892a88c9846624f512ab1f2ba05862fcb92622ab2ba8a4cb994fa1c7c18697176b7958c72ee875b2fe3c619062cc59d448c9199bd24862ab1924e46573499685dba40e30909ba4e4f2da481fe9671a8ae475acc7e0e2b9172c10fe0beb954a8449c93cdd423a428552b9878fc2cd2e3057e2e4939c449aa5422dac841cdc54bd4418feb303de6ec32983099c7f598b430ca64dd063f47f599741383)
(block 7 16 11 0x8cd4456d5475d253748498931888eb4c472d24fa1c7311723eb96db6b1ea3d6a28a87bbf42b69796bd487a3353232ffca95b3a5151fa2844c542a97acb43ae630f1d319b5b0ca8921ad90f4658616e971fa74c3c458e54bc642dd162ccb74b95b2e576e73e931098bfcfae55ad3c748832dd723a4c51273fae45e49c628a5bdd732d38825e33271d72d599011d262d564309))
(block 6 16 10 0x2d64e24f651c638e6f15988b507f3eb3642ff28a136e98a93124e2d4fb8fb1b455684c5cf45669270fa48d543ed7249e6f45768b3172314738e7b0ae61222a9b7dd945ca2a49d19addae5b11))
(block 8 16 12 0x1da0eb8cd6c3b69731b4927049b96623964ab52622864a49712212bb18a7f288b94043ac9ba5c9502e703adca71928e598c3c939520ceb9728182eb28b956719a893746426d5a3f461d4662232c326d661da25e33951ada44887d7f83eacdd631cb14db9440cce52d361ee4f11f7399d5239c9b3fae6921eec312eed0a9768c5166ed12795b0d2f2d0854b897748fd0c1a4c9ddabf1fa3a4b91dac354c3eb31d)))))
(branch 157
(branch 40
(branch 65
(block 8 16 11 0xfd1662cdfa5b859ae4fe7d0fb7b827a1440dee8b16e232ad63a5cfa5f19a1757219ab92b4aa2cdfa2ccb95b8f908550972553f88cae4569712ce8a2e45f9722f07f8face82e53e4fa611821198faa4299fc46a2d720858193c8e9fc2b47f1f84554f5327a2d361727f10a2dcb93f9094b95c2b8a74588ea848aae4fe5503de96b9298f456885588a747d7e29c8e9fd724f3e9c438d2e1d2a9c65162c4b311da88ff0dae4fe21f4b03fa6ea68b298f716223b512dd4e24b031ce545f7535c9fc6682fb18e919b3111923315539ef7ba9a2c9626315274b315a0ff1f5cc3c3e98e47d72229671908cac612c921919504324b93fcc495840dc67d29e3b511f6f71311f76d7b87d75c7c9e6d)
(block 7 16 10 0x2e54f1730905f3ec048e87ac76a27b87bc95f68b23a1cf1d49464a967390cfe24afb7ba6c5c8b508ea9cfee72591d4b4a63ec648670ff257388ac95f7034db8c14d7623a92b248ee5c3e9112963ae1f1d388f52024063b550b58ecc4db5121e3acfb88c7cfe29c32f71a98c54ec2438843b585db9ca67d8b92228e9c56a3ed4f511d643e3a3acbb73c7cceb3))
(branch 31
(block 8 16 14 0x7bc947bbec92a6c4d9f6e312d928e35a9412d438e06c9238ad1d647a5817ec7414261e08518a7d529eb414b87f22c2136592c0df69321e5d8eb3f8929fd423ac2db4d45632671fd6a3d4cd4bacc72922758f73a459baefa2e42d27d506aa232831553eda64aeb0fa3ac74ad4fba28f711941bae4b7d5692524af766874883add8e5b111825c87f598b3648eb3dd6a142ada4c5cace1e15a62a4c07d2fa9526e31013d4fab34b875ad47a9927d07d4ba074f1ea8b103458fd22c50a5cfa5f19243c8b0ae972064b8396a27f4649ec93e874a2d3615ca9072c3cfa0a77bd2cba7f0fa8b5c9c47a89294198bdceb5a8b338c53aa453bf5921f475ab44c5eeb90a94256ee98788b1c6970b347bae326d41c74495365d8b19fc3a45338ae4cd0ce9b7187f23e4549d3688aa6cb938d4cbf8fb4bb8d0625c455767d99d66e7)
(branch 73
(block 8 16 11 0x9584cb48abec3f6324265a4b4f57d884a32b514f2fa5c45becaf711155a8e5a58369193e97d2e22df7411154d9154252d939517e8fb4241587d2f915494b197f4e39212426ca8a8b6c66a2b1a68fb30309ac84ad35150fd59c643ed364b48d4a829a84c27f1661fab33f919254508c930b94be7d16d166fd394ba20319494e51f695339e4538eb24ef5cc8fd7285dafc2b9e45d9828d4a9b6832f07d2d45cc3c971eabf16a878b6cc65a3ae325d29243f068a875c650fa895d6225c284c27f0b37294d3f4c52f9f44b8f55f9b449d19928bf8087d0593f9757279a082c9f46121e4b99c176b13e97c308e22449b338712147d2f915931d)
(block 7 16 10 0x8c94f426a24b11a3d72e1cf1da89ee1ef257da2c2fc3fd3c39cbfa0a2c1e4beb58e8b5067219fc7dbde4a9b08e9f41f592e7338a62d45c63223b513fb9c963ec928b519222c95ce0ff257dc0d36e30535d8e317e2fdd275aec8789b5f87a9f52f1d0eb8f87d0858e9415c497195db9cce54472c545964a2d62a5714e3acfa299745a87d26c4d833d5482c9228a721e4b9f4532ec74feb3))))
(branch 166
(branch 40
(branch 124
(block 6 16 9 0x42450cb480c84a58a7a1321a18336433db1a0c7fb8c47e121418fbd484a6e4b03125628f5a891b2ec5064b038f866c867ac3)
(branch 127
(block 6 16 9 0x7f16a8b1d64651507490d4ea963896a2d72832a225dd2759764845dc648c8fb1531916993514554ec31223e88cd8d062848aae49b8611bc5c99e324de86c345976e3)
(branch 151
(block 6 16 8 0x49c53acea5a6c7b87dbdd36314425d2bf5dc0c203734585062a8bb18fb23b5358d36e3080c65499e8a5c9c5dbaea2b3097748bb3d54e58cbb054a85fa8b7194123af51492f6677dc25eec3)
(block 8 16 13 0x26f1b1fb7b18620dd61fae38d8f747c3ded35181dccb6955b9d0ca09493a62a40d199ed8caa943b38545872bb48fd26ca095195acc2e68284a0c9e87ed05ea2fdd2c3b88b92ec9b1ea425d6b32861d29b1d2eba5a0cfe109a5ba4a58bb74bae322d43d5871b07f59d2c5a830a84bf638bf5dd0ca60bf6192c1fb4f719ec3dc7bda45fd8e4a9b81e0ca89019e859b272e24ef504da0d16e916aeb538fd11545c048caa30371937186c57b96d17fb88505ea9b30d7f62eda546e7032e74b8fd4c4b919a188cc960617e8b1ee45c0c1fb0f3d8bb2d516e312e8f9c6832f8c717ebb0f7031d212f417aace4e2b4668219bc749fe96b3054d450964a0dd64b5532cc748b5719ee231d63acf7a5c7d363aca0aa2f51159b86d969271771f8cba414ea681bdd876b))))
(block 8 16 13 0x47c928fd49eca3ee2b63256a592b606c75f0a9928978c82e61e830c23d4be972d43f85f8ca84862852252cb1849a864f2b96e0c14253938eb92d4c8d92e20337bd9715b6861418a9199ea5c81c3ec62cc59a842d5d6470c36394b7bcdc6194b5990371c3c1b5527b88cbac9e2c4a189b3ae96713fa0c59a9e3dd6a232b3848548e2a14650361a5f062037123e7588325dc7191d65548fdb5861d693c3861b8c84bdef70f0a77593d7bad6a71d1271eec37d83ee868b1199088f3c8eb0535cc9cfe6118e0a754a4ce345875c3c93becfe715083eba43ca84496426108b5c9c4b68b387849c7f30d86974114e4dac43ad66508fb1263ad67091663ad274b5ca056a2f6fb1d643dc6bb0ce3facc40cfe3edc69b02ecbf5fa18b3941b6c3ec62cc75ac657a5a4d92186b30c55d874aed860c56188bb3d0c316db634997d2f2f))
(block 7 16 11 0x1069892512d84a2d365555b75892c9c7aa429b0f5a8925adb0df34106053725818928678c8c30bb9388ea2b317626363719d63dcbf08f5dba4e361a2c7aa12464adc86aa2333d21315b1a6efa1d68b0f592a6c4db8c256f522b634d9254856345b0c4ad55a8ace832f13d495361ec9e8fb92a6dee17d275d875aec325d64d9fd662e4458fe2e6121730922b31368be9b14e424a71dbad0711))))))))
(branch 123
(branch 83
(branch 105
(block 8 16 13 0x12b17337aa6fb2a63d52b9492ba0c14252ad406a63153729b4195c8498a524a4f91ea93c16563d6032520240420cd2ada2894ab64a4c464b0c56bae7b1124e49ed6122f524f6ba580da1f454b14e369a88b8a046314a07a544db715cc7c1bd02c5a0bd453ea624a6fa5c069a16e2d7699586f11622c97730a16181a5539da7a0ea6f59492116e5f24226e026f05f5c8eb0c76b5ba3ca5883a9c7c53d022a28112ec337b160b1d)
(branch 125
(block 5 16 7 0x7ab2464d3421d0661c7c4188376854d8e56126a972c9408727ae4a2a7a92a0d5a17598cf59311)
(block 8 16 13 0xa918a61be458e572918a1866f9383b4df273f6531d1ca21e622c73111d428ed11d9891da990d52b941847662e57187cb8c2a5da4c54388ae66e04391d219bd729322292898cee3a4452543a0e96b5121b58fd2874d848278a6c74df5304397c8e9bec62876331dae6e5b4fd2da7e90c6287aa3aef0c6c54b8fd0c362c7552262e393d8e8244480aa218c839dc7696c92864f521a9825c7e2a521544df538e92918617ba990c9ed2d071f2862e4f50855cc06a7212a64b91f41838e76835b98315149d2c14262b0c83bdd4cdf1da7818b27192404bf219ba1c94875d0e435f1861ca21e03534ae4205361dec31586eb0a149d2e3a6fb585496f1d14b1fa93e763aa104b9f586c510627683a5c7e822b618b73a5d0418b83a5d442dd0624e97010a92972749cae4b05)))
(branch 91
(block 8 16 12 0x8ea8426dcae31111116683f8ea0d5b4b0669368356831bb4e309b48b0c0feed10e61a588723a2e5ca4354a0d421da2971d7a91d22d5a8314262b0c50b8d2f2d14ba784091da08a992a842a51e22c8e8fb63a08a111623ec6a992ae50605f20c18a9b4b9be171d61854a0c9b30c1bd6b4b85aa5e771d71c142e5864948ecc4505294290547453e7a85509632628b54ae44c6c618e2bcec4f63f533069dd6e9e23a929145caa5daad41c3c8e91da091d043c9ca69d23aa99282f9ec4a4be836189124a8f11a9286d2341f61a0c98a0a8ea2c1168f8ea94418fe61a02a15c8bd17c56e9e8b06e1533aa1654e52f5a7a0d5ad3)
(branch 99
(block 7 16 9 0x1864adf6a9054cc65230d258284597c20c8b2fac4949512a31d928419bc9b61aa5eaa106126d4a11d17d22d3276631f617da69b54b14878fb6987aaa454c7423af5698cd3d5534f4183d4df4f0d38ea774b216cd458990f554b4d36ad)
(block 8 16 12 0x10392ae4534b992bcc8fa3a4bca0c751fc08b5173253171d14113d722bc7e96062da7071d1f63d64a15cc58ed8e067f2221171d44456c9552608c5222ad5e91d2a42d6578ea2c4c622fb0a63c82988cda4743cab49e22e061a4712226d54c95728f07aca485c844187d31445a3c5685f4058a9b37c769e47501183313d4528a52229154b1682414f5445f697088a547d93d90a848fa0d9208fc15524858b5324a3f449552b994892ae622fb8784c5fb0f1064c4a91064d8ad9d4830ea9b54a863af521e286a96490f4589b9032fc7536c512a2864214298bf450a4305879314244f536b58eb8d2ec3))))
(branch 90
(branch 95
(branch 77
(block 6 16 8 0x4c42f50988ba498830607253ebe44b6964bc8fba62a30c225f21b42795dd2834bcac0e27f819212924c6831577c7488a3a05ecc622e90ae10c2b9c50eb34b91f23f2523e9ec7606e5)
(block 8 16 13 0x67074af5062f526571034e8c12052e40ca710697b792c2ed1625d663e45eba506204f949cec8196624abd3e527271064995549c5e8bd49c55de127271254ec0df31315588856c45de14256d94aa8bb0ad81d56cb257c85d943271432d17622cdf317688896e9724a4289316e834bc3c20d3a2cc934843b4e21da7141cc52ee51da3b63212d38c45d222476ba5320e24320d4ebb84a1c8882f929279f4909d4c220c5d8e23f9ec3f90608741841c5c87a1bb5768d1317da4c4c488e362a454ef8e889a3410e7184d0c43ba5768b5384394cd3232475a63b42865942ddb1d2420b45393a06e53fa4c40dda87a2d42b900df1d38a2d421f6751f64451d9ea6289262217490ea858ea852e2629d13a20d2e8912e4c61ea17c82f62285a5c20d32127ada17634bcadd2c3))
(branch 83
(branch 93
(block 8 16 15 0x328feb314174b4c27a0c2cc5ea04a63e41454ae9258e70e2a5807e273121b4d0e0e91c4262ff1f9311ff272fb8cb3af8cc8e91d495c659b9cf614ae92627c9d30914a1842287e4f43b94408f62047e13d0e4744084f6224f43c64e20aa3f1ec2b46d27a1d52eb41a242be82b8c21e4203333d7e62837f8d32621f62e1844e3acbd2b8611da7143a0c9e192891057388376ae4fe8d1da8d8eda581c662835c898bfc7fb9dc646c44c439fe13311a684c4410eb98a876cc612711a6548a6c24848d311088835cc85d28b1fe3f83a632ff0f67f0a5988ff3ea35c63356697)
(branch 105
(block 7 16 11 0x8b45c74c1418d88bbd9206f41d7dca8722e475de49c854a5f2242e574a948e8871263790e6d5486f23a4f0829bc8738aa5ca11d98bbce98aa6c24e3a2b51d778517485162e82bec3690e82ba5cab91664952b419058e84588b8bc455a23b3710e4191327e04378dac08c2131b892515a8ed46326d27d2c4395b13d2727106102831059ea1ce246474c151d37aa5caeb)
(branch 69
(block 6 16 8 0x12548466a4b3b2423ae22bd14b3f95226c4f519a2bfdc64eddf1d0fa15315889113885caa4b21212e3318a9c4874d88d24e96ad)
(branch 117
(block 8 16 10 0x851668715a82873b94a67b0ae2982a5ceb92fa4c4a54ba191d26319233617f89ec45de8326e23a6f0de33898729c48759909394849258295a20a6f72ae52624c870df2b0a566c745c87142c24a189283f5c9b696102b954b95064f0b78e87290eb31194684f4da4c4ae0a2147e47c77cec77c957a83a583d93b41ba4b707b8290624a7b24d5a1428324a829ec76a05cab95487b07b5086f1ed131d2b42a5424383f10f198891d82a0d9a4323a092d4d7ab31379895f1126f59a4e4e20a9b2cc44c76d8e3282a0d9a67)
(block 8 16 12 0xa9416260a68920b1359893a62b9499bc52ca657dc60ef44b243787b7db956623ae70e55cc4c73b8c23ab91ca394871310572a1cdeb38d9fc9d877a0c20cff093e834ced36136ad0835491d2353622a9b448830e2469069b5688aa6c5488d4dab46b312cc778ef4984990484a044d9194090dc6599f5922347da13631fe21290bfec67b17ab30efb1858bbc98bb4863bcff1f27790e420ba7f0ed3ece31984a0d9a97)))))
(branch 91
(block 7 16 11 0x29445823a989d61763216444bd2ba5d069b0396164f14a7f1ca5f3d8c31861fd4a4541842622970834bcac4ba06e54dba44b87f0fea525e3a1ce3d88d41a9461a5d7620c41a94c35088eb9450aa64851d09a2fd8dca4c4ef0e52f9b506974db8c17d2e0eb21d425f3d91621c7cb350606fa0b8c81bac668cd8588ac2ce28b1420e2509d5de8181b4d3632621d4e31d71a5d36ad)
(branch 75
(block 8 16 13 0x49c8a87184cc48c85561683888f9668cd0e585bfe960be47521239c5e6ad21e20c9681a57a579087142d6395a6dd21d31949c8a871848469d4df3121e0e28541a8442e5a1d642485310ea838e898bfd929b71b0c464e20ed44a0c0fa751d9fc3b4e93f8ed5d9191dabb4183b632bb219c50e0a122aa907f9d93d439c48611554a1d06f314950832a845093d444e31943bb443e3223a8124285a1e2aef668e91bc20a0c7490c07689378893a486a92161bc57b188ec2ce9219c58623aef04327b0c7f0433894512dde3a47103b2b8e23f3f9d41c4760ecae3be9609ae3b08f3066e3bd838c748cc24648f3262e3b18f3262e3bdc55123bc4c4e2c93f9bc3a4f322279a76ef2b8e5858e51ca433fa1d36b3)
(block 8 16 13 0xe31506f830a95ca4c225524762b1f1de3064763e9b6990b044c75529b75acc24281c757212566a642f992a5050e425f4982fc750b4854ab95d91122264c84989e7150d39789d26c79c9cae19aed0ea4dc54deb3779fc485722a43a5a634c98aa526b95d82e616112b954aec9ea0a2ee8a2ee62d322e2a4538f898aec9b252a91d9179b8ad1118fa6c82a84e234e4aeb5980a127c85cab91ca748e734cf321274a0d4a554f31211f4b9cc6968356aedfe4441c622a90f93eb24909418abcc0a9188a921a4e2245511698859bc88bac17315a08a9ae4a70f338f31da3cd4a28476ae5270f3facdde87)))))
(branch 68
(branch 146
(branch 93
(block 7 16 11 0xb3166a72dc3d4b7a687b2dc98b9e82203692624c4b3afc5c59cbccad31c6222eb0fa8f598e71019eb4c938ce49cd33f8cd4ec905e8751ea7b69a3d5a3e4669f301529e43f852ab56e28b31075a1e32b320a2cce7759fc1ea873ae96414d30fc7d4e3e4f563a0c8f88c91956ae6022e453a12877388fa9df2bf)
(branch 84
(block 7 16 11 0x72a9c53b1c988878b8a797829ccec31813cddab9a090f0b975d6c1b5ea79d460a6f16618e71d5421c4090e4353ace3231df60ef45adcc787a0c7c875972275ea51a89153e6622fb151d68f8f38a98426de6568ad15a2eae4de51a08ad4f45e8ad288ad3ad14be8eb8fcc45e88f29d5ab988b4c29d0e21cfe628d36183ac34d5af5a297c086ad4e821ab68a870ad3a906555b8c32622b51da8bd58ea1)
(branch 102
(block 7 16 11 0xa71028310e1bd6e285055389e09b28becc9102a16389b1664057a5117a29d6705202c933a7440456d2592289e4284de31c5e71880906692025153a2c1b48e90182af54e4148291557d93272630f59876acc545d70539d6e7f)
(block 8 16 13 0xbf4785fa3cfe2ddf2550a1b0b9447c7f598b90eba0c655a0b3809fc4157a465728323a3acef5e9954e6d0e50e78f88f499b5664c47cbd444662e52562949347cf2eb698848b71db538ea9d163cc29c993eb247995114369a4c7417b1d5391d4d9b412cc98d88787a74fe4f0f5186c9538b35f85b8e559a1c2dd0e4ac2dcdea153a75d616e498a1439e41f2c31513e93ca23d864a9c3954e2343a75a607d4e98c186c9539ec5f85fa84f293638b70fb71a9c5b864b8d4e630f39d8e53cc9dd9c88dae3eb33fc9c898b94d94a28267608539864d9b58e0ca5060264a9c738c9a4a943cc5eb9da69b3f8a50a52e5022629b38d7b0114af314a2dd195cab5171517a116bd5c876c3d8623ae510e18b1349ab4768ed438f9619130b4d45cb1d4da857e3ad0147ce30f2418bf1c7011e53a43c83509fd6f03))))
(branch 152
(branch 138
(branch 160
(block 7 16 10 0x9b77dc41e79d5e8f3c0ae34512e6985b9849b5e82455b7176d947985caa45988b80a6c24488c05367d0e8d32bf2f4655a58e3a38c52d6e40536e71ce5ec75fb751e68e8823045da944c9b6e21594cc3c20c4da5d66f35e89b1e68d17626d7a1868d329647994b73c75537d)
(block 8 16 14 0x3cc79d1479a1e7d887db43cebf45c8aa47d8a9b6aa61f6f3a2dc43a4888b70e25b9445da1dcea7b5a1255c50e7b5f8b826443590bb52838a64db710511d2c3b5a2e172f37daa6fa6512e25e2e2db09a584c95f2fb1153dacbe8e512ef3afc5da627625d7a2beff5da9c5b92eed0bb52c5c25cbbb285da9edb09738c38789b1e63fcf3319877b0bf3f89b0fe45cc35398d2f6314e17a2b4c6a74b89b1e77d63d2c49a1e3cefad37da3421ebd1d287946fa0a576cec0a576db55b53b8c645d8a73f8b699aa7132264e2ad368913045395f8b9f67fa4853c5c53bedcac9))
(branch 126
(block 7 16 11 0x17e8cdb4b6859a56aa5b53b72e5419b519d8ed89a1f7d18a10f31889d56a75f5b8878b7c4ebf2f1db535fbe48d9da7d84f722a79db1b2ab133290122687dd429e36769f75546d644b825e56aabb70612e24f1b48d5501b7d042cdda0b376e0c16e971469f519d969464566df4f16f5b852d2f6f4dd057b1d)
(branch 162
(block 7 16 11 0x76dc4809018dd045bee2336031714388888c9dda8b90911393bb6aa44c7cc6c8992b7cc9e82bf08d25e122cc2ce177b93bec2b62245cf922f117287c8ad122f937aa6365053d11b319325d9e77d0f3bebe454e8242ed71193b4c2f6de85a2e0bd74a9d1f1762ed0645cd318653a0d52eb1d68fb962254d1715a1d6ad549095edbe8319)
(branch 158
(block 7 16 14 0x111439f74b119a5a2f6921ef9222445ce0e72891a43aee324469e7da2ea91ea23aacbd55243df2475111eb553ef024047dbd6d29d1594a9f24048cc5c87c76d24650f2a3171db1dc0b348c861c7434e9711b59138b8e71cf711a7178d879c7488bee1f7529e8b94f8c83ed7ec95d5f22f4b49e74f232ed1518cc5e3ae5)
(block 8 16 12 0xa11277cd0493da446dcf0926e2cdf68485307fbe85994e9566b242177fbeb4e36f506d938badc6362771b24e1f65154a76fa0fec94242ce4efb66893c242fe4e950975988d2654e6d097b0d4e3ed1959b35da14e7d232baaf463a32fb4244b856b1c84afe4eed72d54aa861a2ed20a75d9fd92186e95f8bb29c5bbb5ce07b28aa445c676e36fb4a32a1324a08b376b9dd62aab6d04177718cdd551878ed22f510ed8c82ec9759c64fb692a20bb64d462e465db6d2322f5d61368c9f69e2a3198bdd5cb1d)))))
(branch 147
(branch 73
(block 7 16 11 0xef105598a12322447289121aa60a6f758c310548882b95f6b969a9c4886f5687290548a9cad698f95dafc8c94e1bc244dea75fb1c122fb30d8a31cc30c6264279f5612fafd42455112228caec21e96bf568c303ebf58230ce349187371eaef598648c9569a44c97a2f55a649f43eccec318e1f59256861974229ca7d50a454e97)
(branch 61
(block 7 16 10 0x2fc1a63f9bd7eb3176598bb0b33f9771f5fa1c516221d71d5094b0913f9be0a2ec7aacc828ad47cbba097da60913fa857eb717644e0a1fd424143facc5d9431f8bb324fe33a58c719c850fec91ca2345c8e961aa4ce23eb33fc14de3fc64b0c8a9927f7d8670f943aec2ed0e899fd7ea7)
(branch 75
(block 8 16 12 0x7d8e9469bcbf2821d2c3538991a6a72f8a7ab4132e997a9c96bb192408f5a886f618778849d4ae670fbb18e329c466f3e8bb4450b438e32a6a715c870877291d42dea799bc1a54e778ef2b834a9c7d3f9414250f3b08c94f6b1e68727874c64f31e6e31caa9a9cde23218473bc7795c4dc9e77a1c5256e4dcd3c79bc96b30ff282ada4882a4448d85d23b4489da244bd61ba622244668e9a1891a0a9c5fbb4769053b54174b0e3a1f6a71f687192a28e938e3ac30a764aa215a649bd42cd8c8b3206e907fb18246836353bec5e8e51d31d59c661263)
(block 8 16 11 0xa134c0cf1d74c142048d33848993056992c204a89c60a12b23b41c7c15d6454729930569acc61919648b5acc74b0e0a454f91ca0e5a29f53a3d43a4873d48c15a60fa324ad158d48ea758e6309d5f9223ed131925f8a1325f7435387aa9c38d4ec90c6bf5d8064bd60aa73796f1f0b75387aabea76497e25ea77dced667f04ec14de0a7698a75f97c226a7698505f2a75f92d7629d4117e672ec6497e52df6424fb29e767f0509e5a62fd764b1e6532323ac37a32a134d522fd7629cbf1421bd4ec93f90d662cc5054256adc4e9a613a50b94febf1921bd223249e28313c79434ecfea7047a585397da629b095faecc687))))
(branch 149
(block 8 16 13 0xff8d8b5d644b85d48dc453982bb619f613a14eb75dbac5d9d252c59aeecb1b1422cd760b35dc4e0244c5bbaeb70f18630e1f1fa0c147d825cbb7c89776afc5b56e295017ec3e8309048aa6aa3ac748eb5ee360a63429d522a5daeb9ec44498bf538a70a7c193c76b344f6e25060a4145bbb5cea9758505526f14b7ab2453afd8e3b429c509852626d67411dae51365b8b7aa856d7a9ba5c252e394a1b9c738b71cea775d043ae0ac3425771d082c0434ddf4d23a88cf6e244d4d0fb468e982d16c24f434df647474aded7052023ecc59114171b6b9ed7cb09094dd2c9d859b9e0a415868482b69ae94f5f791ac882aa44759a971e63ce3e7da443ee1630c42976b982d845cb041371d4ed4e84c069315)
(branch 151
(branch 140
(block 8 16 12 0x14915b76d5425c8ab25365553d0e361aa45690244552714589b12e759bd6651186546123ac5fa2e2650c24dd7135996d1d75519175cf6c6632125062656c75d463a08f72c4c56d1eeb9ec5c56e3a475014467a3eeaa11380afb15a0af46355b8e852c0459ebe2eefb15a08459117685b4fafda0d6eaa1c631c59a5ccdbebf4b68e353c76a33b0edb18ed9d951474ff2a2cd7e9610bed9e77418a84d88152ba6134d)
(block 7 16 11 0x45ca09ce4047ec3e27090b91d755af880d8476987552aafb0e50b9b7af6c244cbdaab4e8a44c73bac898c939dd7171d63ee1ebd9ec44a8959ad8a8cee923b6aa4ec59c5d92166406b30915ba4909a8cec3f4a1d6e920b3a4ceea3177385ed6476cf484d461f1d05ecf6222347291374b4c7fb9ec20c3afafb3d109b0a02790e730e7a34d01a6a344cb26b2167b2d6c3cda62ec5cbcd8a226bd80d868315))
(branch 155
(branch 142
(block 8 16 12 0xc30aebf1521faa749c6cb7a163b54114ac34790b26d6e232c30deb72f45be8213d549bd42564b7d071b0553bac2a4e5152c33180c2a15398d1e1175b90c30c50aa4dea7418a0bd53646c538a9509bd26c728638e9e2dcbf8985f2fd8628a73adc4157aa7758548a91d2bdb4875af7035b8794909b6085ea9e03690a180b34a97e9172d6a2c44a1d243bee2a4d062a8b1d2152f32320daa9aa8cd9edc5da5070230f1a0a931a4453a6dca02cdcb4ba4b041c6b72f69f0109ba9d05fa2d6a2c441dab3b893db5d2480d062a97)
(block 7 16 11 0x51444c33b0d4e0fd6489154d652640487aa683052821c70580876d0627150586bf13a09511ff15be8c10fd8bacca9d4444dfb41b695162414f6b8adc4116a8db6a7052d6a896bc0c4434ed644c89c0cad8e553baee3179e871c5443d01b48cd40f1b4fa68e92223ae836328209759a55c70109753853d0d0622eebb5b968b19))
(branch 143
(block 8 16 12 0x1170b6d2c2ee074fb88bb3aed7190f3a7820dd2bb6185ad4f517ac14768bb6196b11918d53b9ed74375c446188c9cf4f72876d4e1e46476afe062cc64a3c50dcea775c74a085387829b9c8f71936176e331873aa4669524f21e8f0e714e213733892c254990f98d0ebb0a92ec5dafd0e2eceb4799c3ad922de1e7d8873b57e7f59884a96bf054db5dab716e1eb4bb9b1c232873e4f516ec7b98a9212b771aec59854c740cc5d87ee71953bad073b)
(block 8 16 12 0x14f232e70cd4b98e31e320c6a773d54739422fcb312e2e552a74089749d24a48b8d16824661240c479cebb2321178cacdfa84a5f0651477d34a9db45c7165c69b4f0319fd4e233095a56749c6c04a090528220acd26d2f631da0e3c4d368367a4c5445cb4a2f638c9190a58cc2692232c71fa2963309aa83e8e34d85f49a5c5284bc647ab1d031732a2edc6e72924145d9063f408e317e8b1d2832e8748f5bed8c3d4fe2fc4ec3d171338cc6b7a0d6c1928f1927fa583fbce1e40459b9481bd52e2d225ee7011eb71a09033d487bcc7a8f32e58a152ada74f5aad051625c83172c50eb4787ad04feb38b8e752422d7e62d54528b3a0c66122fc49a5c4ba3c31c7a9cb7338cc6a1052bad064b897478833facd4f51))))))))
(branch 167
(branch 35
(branch 99
(block 7 16 10 0xa18f39386997c9354846cb56ea107d458975d95b5085dc4c8f976f54784badca94dba44d845c3d762944daa5a6264a92ec5dbd52608f7aaa42ecf63fd26a579b145d916136430b73dc7da6286430df4b0de7a91e19b197d890bd4875b11e4d821bd5524055766c7c465fe3d48cbfe763d519a1aed06ad)
(branch 91
(block 6 16 9 0x11f11d20e3e20d1785d2c3785c9bc7aa0e3ea922620cd3226cd85a2c1eb4b3e96634eb60ef66c861671a5c718f55490f38d8a23c4bb8c4b916162972f8cd0c2f547a0d5abb)
(branch 93
(block 8 16 11 0x172a56983e9b4a92b50634c69b1424d4ab9206ad1da3e91f368a1bb5521fe9947d5a8308cbb6762641946d76a949eb373a1c2b6e3106955287a97c7a8f52fa1c1a70b90bfc8791943d0e4848ccc5ff4b04c90b98bfd063b4cd3d4a195c8ca16ff2fac55a20c76b341c48cc25da13283255ea8759a5c1ea83348d325a20d0e610618c92eed4a8d30d37a830b1612874c8ed3243d5934342c1e57274c6562264252d31a65f96bd425b13418368d234c833893d321ea8330a1c76a1e3b51a1e68722da6b9548a0b94459ea7fb4c20e2e3348fbd5322c458bd5172d0b39d8832b8369dab943c3d5a8f)
(block 7 16 11 0x119153211fe17d26202ad172790b9314aaa913a1075354c7cdee70f3ad91da58bd2960de9354ae5ca23a9323b1f81a3c3d63a8187f252870396e31d54e42ffad8c11217fab47d8ef328fb2fb15264842fc9e169710e478d311d5c8a5c9dea06149d92f5928668cd24d430f76bbcfe45c0fe577da6c1fc7e3bc56beced2bb342963b1da431daa58f564e0cfe3b464bd5262b4e585a1d2eb3))))
(branch 46
(branch 93
(block 8 16 11 0x20c718f556a3c7195a59c9c3a6ca8e821ce28b94d0cb68e32ccc58e8b39687f4b5061ea83096a5c4aa9deab3a5b2424292b962e4c47a9e75117d9e8f5a8dc63a45c3962e1cb31b8c7446deb29b4898c7529968808b98eb9414e8762be4948b78eba47996d1e72d43bd682d313b4b841ab449b145685297d8a971521e6e364a3cae4f4c51a61f55a3b5528f43844ddaad05051f2d89ba56f0f0be4585f4192909e489fe830e290a2d4e1664b14e42d06ff15a2b452ba4c5458ad3e8d35397d2e2e4484a2b14faa524a94a06ad11a47d5a83027a368669a9c152ed5cacd0ee7)
(branch 99
(block 7 16 9 0x1521e4699fd4ac51e62a4de45a842b4f64b8b7a5c5891956b35165f08ebf410d2e214deb77a84695c508beb70862dcae9756a0c25c8b17a2355a4b2964594e2e20ca5b4c698dc34dd27f5b856a0c2a58a9337a3c49cde23afd8b84bb0ca187ac5e96836484ba0ca53b4948978eba6321d224dea6f0c374c5da62026f1290a161c9e3ae91922431d62bd449b960aa7)
(branch 105
(block 8 16 11 0x875094a8f06f1d2a9479ce14a7f2430b43acc3d85f508b30f55c8531063f59a94fe22e20b8345e834b23a1ea6f94d4e3e47445ca47e850bf662612428ea634b0ad3968a28ae98eaa47285a4be913dc9e16b70479ec4190eb620c7aaccfe3fc47586a11f6c549898c748eca48eb941cb1da5c8456cfb2fc9e169724248493e0c5cb9e82172e524a908e50b3729be4f532424067a2a42ccde316976ba888b17248adc2a5865f1721f58a93a0c760a1f2a910f27192475271b94845c7452e3a2033d0ff1d8dba4a5b962ea7)
(block 8 16 12 0xde8790620c172628bcde41c154e13a6f242e510ec90f324cde649f727192254de1e50e1d2a50cd3ca756f0f599fc106a5478a50de1bd9a8320a7a87974a3d6e18aad18b0511d62a844143d51e855b894c6423d6f0566a0c8e8b7262cd418a11febd71b9d4e8b0fa4780bf3123d623bc2ba3e96ad01fc7417dea4322a850639c82b2411d90d0c38ab58a9307a9cab16483bcaeff5ea0d4e1d2a129c29c82a863a87b8c29e2220ae33d5936120629e4e27a2dd06a129e4285192314e3878a90508a754d6dd229dc7058e9bd8609d3496f568ad62885c9c8bcb592f5058b2458ab4ae3d48714e85d2cde1ea7f21d06107192630f2b486cd21e3d6c20839093d0a0e382a3a3b1190e23edc6164f61e4337b0d6697))))
(branch 24
(branch 93
(block 8 16 12 0x53bb45380c32d47bd566c9062bcc54b8d1e2b462a1c24d8ac711eb73c8e31e62b5f28f46c3c2e4a90f503893d32a93da3d0e0f542d1ead5b843c5ca691343be54ed311638c4468622e127b538d309352b1469952b9206ad29c4b49e172a909e6576acd0ee7057458ad3d87649c74ca422dd2b104b5868b52b14968710fa759098e0eae958ab4be1c6b11c631e6238e5aad47873b8c8bb4d4e3343e9fc329093887f4aa1d6697)
(branch 69
(block 7 16 11 0x40c1be3a2b52685a5c17c2947574a6d0f4b9030e94d8b937c750f47b0c294fe56d1e3ec5086f2fc86de1875b24d2e17c9b1875b66b1c5489d21e976184f42da612ec34d8d3152528a53c8cd8083a572a98796439d9a0cab954a44a6b70cd9489bc6eaa1a721569371cf211262e5a74b0539b87b50b3429a5f90a5e02a7)
(branch 75
(block 8 16 11 0x16e8f06f5b8d312174adcbea1192a705492ac371871c3c38e1f290b72b87f698b771cb51e242c912137b0d4e7b03fd4e4219b4d26ea6c745b9f24c61329b19293fc3ec743794e0fe7d29e97216987cb2474c744b5d218af964c8586476069b06f0dea1718a90faa11fead08e8f5523ed42c32f884c641f3432b8e5244df2714a618bd3947fab4fb2153a4c42cc242c3494b32a4c9e26cb70e226d428713629c713490cfe1e4f513630cf5479d43ed1e1da4f43ab44248ea2f4b7ab2410efb4db94ae2123d64e7d1d224e4385b0c15dd29b09bb79491eb278592c5049bc770638c30a4c5956d9499a43a9c3c7784384ab4c974b7ab245e8954390b0e31d4db94deb3)
(branch 63
(block 7 16 12 0x1c623487aa57217c44cde4163a6994b8794d42b729664a9c0a937c14a693049d2d8e3e51d23a3d40da69b029a1da61dec91ea2de3ad30317064f1b814d4aef43c3e961726f06f43b245b86f2dd72172a10955c9bd0f0f5485c9e7053248e8f3828a510537a1d934b3ee4eb3)
(block 8 16 16 0x43c858751eb1f2f893538589720e58ed2e3e9b12259adc7a8c99389d2345cb95524c498aa49489382c9d22a73782ddfa79091968b70b33c984a626c5b94e2b0f261378494d27b24a7927d2c3cd360f33e5372549c0c5396e26cbe0aa93388474e524caa9b09b1baccde24cb30f58fadcf6a94784b0fd949e429c961729b1ec4b11e3794c563d4b917a5ba7453a448612c42d66793092548429cde29cd29d27d2c0bea12cd6e1269153c9c24a9b49c0c1cb0b0b972a9ca642cf60d22c93c1e97d2629cf30bd5c90b59b9486a943b4c6485321ecd4781a6e95ba3c82992a73d81f669a74a68f1f63a4fb3f5525f4d82a61e24e5379b1526c7)))))
(branch 13
(branch 75
(branch 43
(block 7 16 10 0x16218abb458b74db8c25b1da184b324315eabb8b89b0965dd0f06464bb136c985b0c1f53626c4754b010bb94a55c612a268b73e88730d0417d621d4a561bfd4223c3be32690669156227443409c54e830e98c844613839684a437c76f7371cb19858ef0b15dbb43b45b6531d39486315772d9d91921693b95f6b3)
(block 8 16 14 0x10407e755987aacd0626cb30a7548f558a0c9265061accd326cca1a6b329cd28b81fc2ca55b8419367d1066113641890b4d4e106a78b9a4fe28477acc5990b779950e4b0b7599de54cb345d4e16eb31929b3888f0bd348a714ab73292c71c3c2c51e34d4ebb4581de691de613e85da65091ca853285d8a93490ce2b30d3212b372a6d0e4f0e347823a28d8d6ee31d2192c553b4d362841924f3ea9d2645c49e0a33477b26524641d486cd1de71a6e3b5304b39486127c1bd5a70b599bc8596e29c74c762e28634e169529c62869204ff5390d76294a70a580869842c5d86a129e3a4b2163150e38dfebb458219a6a91f658586a11922f5caa7498809174ab8c31dca086b7778b1102b70ed3aaa5eaa14188e872a9e8623a96d0dfe1d27eb0e163f4ec8ec0d365f))
(branch 99
(block 7 16 12 0x18647d360de930d32c5165f19a548937ea3c2f9510ea4abf4fe1a6610be69a156e1bc379547f9a65f54a0deaa103ea85162c45d97c589767d30d1e2dca94dba42ed160a937a4ca624c5f17653478d3057a5c0536c504194d1e10ad33f88b116d32f829a0dfe232464d2832b83e94269bd4203057a820c9c853ea4cdea7)
(branch 63
(block 7 16 10 0x474ff1fe8e93c94a1503087aa51ebb1a62b85caa4cd15c698a12a61e8777acc4181922a5cb1b599bc5ea0e0a415291722e63a8bd2c2264b43a2ebb69a9c0b972acc53a0e0a11e530a176a0c768e9142ed9dace1e1eab31ca8ddbc478f541d2c53aeda6b7)
(block 8 16 14 0x2e4f510a5497d42136939bc136c9408629ca9b234de3e48e8b937bd4e541aa424cbe13a62bd449ae4de8553830e1e27ca42dcf223b2923ee542dbc29c9326cde26ca74b0f38f84f498b71d2b98781bd6661064cb5023893dcaa947830c5c9ca9b21d6c5095261890b95670b22e9385ca4ee542953106c910238b9552a706e2e4a953872aa4be1caa73ec495861feb972a6c9e9343b4c34c575390f07f9f54a45c45e264b53966d31fe2fa0d0e126c90612b8b30c259c245c86d80b963283132264b73684f2dcc214e5f16e5372b4c3b5323b476ae5530f47aec5d93621e4188343caec3152bb47834dea2ecc321637b4dd28f10b44dde19b0b82a6d6e17244d9a5f2ec388712588c994c580a843a55244d7623b4b7eb4c5b8692ba0d4e8b))))
(branch 47
(block 8 16 13 0x21e21e41a95168f0e92167918a9912142c5d4a21664d84718869b54a5c404c518aa11c6e7458c930c8c84393a4d2ea70136a508aa125b0c858791c72d1c6e5b18568755091486834badc459f608552a3d862a444cf62a42063a47552c37aa848f906ad5b893c1474c5c49c6d4e24d1711d49c0c3963a98883908fb93c2d2ed30a725c0eaa97a91f56a0c428a73ed9a0c3ada5c96dbc968b8b8430cd4593b4d9fca77f89720c3b434d42f541c7c04e61419fd6e1e630d36fb05bbd54246479b355a830b73ed422df43569194b4fb61a5caec71a634dce2c52e25a9734d1e25c2a5922a61e8f71830cfaa50e764830c7a7123da6a96289dbb44790e10ea941c3c23d6ed308347d0ee725a3fd0b909196383acc496a3ce958a5d5a46471b9c8db4d4ebb)
(branch 50
(branch 39
(block 8 16 11 0x54ba49ba6c2c4468b972aa44c4ad46aed061eabb1765ed5428942a945a9c1f57a15c7785756a6c5da9d162ec4654e26d5a7d15afb1193887d4987d30ceab341a5c4d91d30c4b63a9b4b89743d7610260b4ca612eb31a6a71a7250ae34d4ef508d549a6ad418549a4570ea0acae370975d90f2858630d6e4b16e177030a7549a4a22dd4a3345a3c28452a4c8ba164f450bf65285698b30ed48ab448a9d760ae9b1a6a74588309342acc908ad13b96c65212ba6d2e871061fac12f472ae5362a4b95d88f1a67a972535b8d308d41b244c4fa509154e11e0ed2eb70f53b4a14b88364872a5df65713626ca52987dae4a51da1d667f)
(branch 43
(block 7 16 11 0x4d94e8521e9314e0fb96a455a830a73a6323a4872de1e0c28343d1ebb18e1784d9067db1ca77f89d821a6ceab77785bc3cfb47a2c16ead418bb142a726c136ad3e8ad26df6837f8bd076b34e2b31660eab310a7d41addde0b787c7445c4a9c5c645c9b618b716e8326d672d47a5c4d9662cc748e93d5670910645d669dbb52e23c9b0efbdacc5d9668364874906b7878b10e54bacdf67f)
(block 8 16 13 0x30a3c1dab95982a5eac923254b9d4e1a66147aec23d7614269a1d66539fc2ed862f48ca4ebb8489b0b19687d909d4a169a5c17683176e7538e30cd5bbbc7ea5a31cbb90bfd2e34c07d5ec7566970f669a9c25ca74183aa5d6717090a9e0a1727d69bfc41866a5d6620c42b4d4eb73f90c176e7538ef4b830d2e3f0bb8792eb74785898e45a9c4285694f1714eb745a3c29d0b2dd1e2f485addde97418a714e8b2169707ac7d6643d1ebb4392c2ed221cebb0c71fa5d8fcb2831de8b538859e5271fe2b07577a2d0e29c7dbd4538a75ba2cbb08eaa4a5748c107b21cc3315991d23ae553b4d1e2ccf30b7a19663318e83166296e91d2a95bc3c26cf563bec2428112959a1c7e2ccbb3a8f516eb347b4cfe53)))
(branch 52
(branch 39
(block 8 16 13 0x8722c3ed1e46426d7aa91264d94e9d438589f412e965da9cfe22c474fe53a6c15329a88a9294ad98a3ca2d30a914ebb478a70853ea4c598ec5d9ec23cad3d8d34d9450e1627d29c599316988a26df6510a53e8d3538ccfec91764d87153864a9cfe2a41a7315da9c72a6d0e21f11177311a65dcb51e23c9b7d85da1d5a05796a3c82a9d268d1362b43957256a6d0e10e5326d6e4b4698acc769681cdc3e58a568b11f29db0c944d97a72ae51e7910e29dd20fea747859a76a714ee910e3dab49a26cb311e4653621d66291214d85ec6566ef08f5d9316489b56a9cfa0b174a3c45a9c43acc9095a166c910ead8ca6ce297)
(branch 43
(block 7 16 10 0x23ca18e7b7adc418c50c52c9068573a9c418a59f4fb599fc5390f498fe2b453898ab4c34b14e8541b1c29cb30a7438e312af58ba0d9229dce25494a944aab61ebb0c256890b953a1363c93429d7a3bca7909f516233511eb2d0fe0e2831fc5c59a1c808a71f5d2bd408a2dac468b313b1ca0e333149c17659a1e22106ff8b9659dcb52a97)
(block 8 16 13 0x85b4c24506bb0c95d885bfc85854cb5768769a3c6487fc25ce45a9c265361329b23c7a184a7649fc56882b8d4e3a4ad1525ed4ca229c3091426d7a8126a5c2ec3fd7683538791fe831724db4d0e04ccc48a83031c8aad389d22f4ad3e94427429cc798ab48a4d4b85385e98ea941874af52f0512e2cd6f0f12e2f44754e591169681b4cfe430c95385b9e51e26c4465a8f4b84da2c45a9c2dce329d168f0b77790b2dd1e97418971a64eefaa71765c83d5070534d4f170b98788ba9da6b73f92c5c8bb41820d165dbfc34d163f442a2c73a32bb418fd4e1662f2528594e4310b5b846c054e8b4385890a790c72dcc22dcf28b2ec2e447e628d2a8a72625125a8d309014945d9fb293cb4d1e53)))
(branch 48
(branch 63
(block 7 16 12 0x11e1c566538f459b4c2a68759a842a51e53a5c0b97f8ed2623c53a34a1458a117634d6e8f03c9430f5b83a4ed87a850eb33d85da4d064f12a2ed1e16eb916ea1418971061f52ec912efb5995c23ca75b88f29d7216e8f1a6a74588792e8f052905a6a75d8b12dc2856eb94192c2c4b37d8b32de1e242b729d1a2ecb729d0640453c74256523951d98dbc29d6ebb0a55bc7c206fa0b40befa8f1e8fda653)
(branch 61
(block 7 16 10 0xbb0a55dacc0b28b5287aaa56608d27aa48795d768f08b08d54b4d1e2ec2268f5dc3c2861623d76d327adc38dce232831023fe42e75da9c0ad41a42ff2b81d30f8fadd1ec70475faa98c883142f908f388ad41aa65a0d364bbe4e0ad3eb8c61a9c10aa1618ad3ea0e4297)
(block 8 16 12 0x8b14e5b82062e2f45a3c5b85ba3d869712e45869a9d760bc7ea4e3f6528525c34e821eac939e3ebb59a1c176970ea2712e25d6e4b4782ee3239c97a29f54e09c30c960ad3e9d526971721168d8b92622c4ea741850a4c458bb8c88b2ecfaa70b2394fa29c4bbb4538590f2e5c29f49625c4b9693b61ea121acc548a112cfa0f2a12a51e04b509d4284ea4538a0d0e4f0750fd6e53825a9d0629c2dc86166e58594ed343858a0c8d162262512354a7d1622cd32794794c16e568ff53a0d8e0e753a1c56a3c2dd6231c8f568e74654e835d841ab4538c72b43be32a74185d94cad15aa7468c70835ca9d427d0ad2dd0610ea52985bb04408e51e794584290e8323c1d85b92ac3478b7419d422843acc8610e75419c46183aa0c9db9420dcb17988a52063a1673729c59bbe4e142830efa6c648ca1745909f52e57)))
(branch 56
(branch 41
(block 7 16 9 0x20c13ad32789b4189b1368309b4693d16b7080a2d1a1164657659418512628fa0da6a71522354e16e5490c5b9670b054b949ea769a1c5b9722de1e2cdf608759c3cfb888b731d0f3ed0620c476a2ac8f428a141454ebb136289d5a67f)
(branch 43
(block 8 16 13 0x10f041b9d4e20c64a9d2221c4aa3cf2bb1360cd56c3c42a32ff41b1c418c93ed663ec285f69b1361d542832289316e83166fb0ef588b11424f59b24fa7f0fe3be4226c5da0c30e1e93be44891d4d8b343b945363214ebba1856aec43ace972127814d9091996c25362cd9a3713ac31424e89d249f5020572d12d4d87f5990c30e5a29e4e7b4a832566950434ab0c2c41f14841c6446751061f495599e410f595364e2dcad96a448a97)
(block 8 16 12 0x8f22c4d83d698b329d427f0a126ca743853a84439430f07e5b8c749a0c5387d3ab4cfe4303d8fd4e2143d9e51e1427906e3d446942b921a150e0fa8f1a641a9c818b943a6cfe4b166284668eab323e3948634cfe9b4383d9fc9b5b87f2cc1ed862723e5da1c9b8bb8784ea2da6b747850a145d9168d086429163fa1d4e4f11615a835d8819764c552d3478c939c8b5383d16653b24fe01f22936870bb41a9c458b316666a842659a838288714241ade1e1043ea1503699fc8611ec711e8540c22d4e1e51e7b08f5d8a126d0a26d16870b7418e92e51e24f0534d4e1038eb4c874d9fc960669b23a14e4b2eca28b0459454e83059a84fe186a1479d44d89b5b8830a998b4d1e7b0b3059bb57683548430ad459445da0d4e40c3f94ed34d81fc86b307f69a6c54a06831868b50a1c9e55)))
(block 8 16 11 0x4d8a11368b418a122c9eb7038d068b2ec9622c59a1458aeca6186a1166284e35ba749e8f09b14c9324280c2da60869b4581da4f28aa576871662ce0a166456483c942b30a9298a159ade1e0a6c77d850acc4a942b92069b0a27d698373bc5d98f171362e4862ec7e0fa9b13bfc50add067f1162cd7622c3161ebb4783c853469068b5b81067d649f6b313b20e1eb73f830df69b142136cd56a0d8e10a2dd36c318625576114811163fc8536e30951427d3f8b12b5364742c55a5092c3b55b115ba0c4384d924fa0927d20c9e0fa51186794788723a9b0a27d3facd2e57))))))))))
(branch 46
(branch 178
(branch 83
(branch 130
(block 7 16 11 0x24e899498db24526bf2b1499092144490bd657952523fe4e3a62a4f4938c9c0aa3298d8c94042dcd3a2895bd64eb317ac590dac8abec628eb2e49da26c518b275e89b8b959c6eda2dac57ed043353a0819388366a76565b450b353b8085ca0436a557725)
(branch 148
(block 6 16 10 0x3d460ec64564ad319a50e12e7098c25ce107637d8f527a7ea4ad315afb32da41facd95a84989092f57612f6317abb958f90fb52c5490bd55b4109d849de24ec57e92510e19b25afc6deac9)
(branch 157
(block 6 16 9 0x46c2fe5e8d849bee4f410e78dcc4a08fb49e92292bb045ac5ceb798c543288ad044387d9c51665738f521c988f47d9957e3348b5088312abb0a5668834e9fd9325)
(block 8 16 12 0x28469a44226bf989151f727c7bb412ec9568c57ebfc64b1e12ac97fc44496d2495424ac928e784d8d62235012272b21290d8d0222c76a2b314f425c9d668fb58b24988cd263458493d4c51349dda8d889013d4a486d98c54809498a9139296114b254ee341cf258ddb41926162a2afd1722f84be164e2fe2630b2b2ed86eda0d7c3f9163ec3261292d7df244c93a3649e275f12769976176bf24a98b4e378318a49df6106bb64bfc90a4a485fe4970622b1b48525afb9c14349938912866217ebb92bb68222c5dc9c5d89d69a0c4c522244fe31516651ca8a88aba6124f469ba64231466a133193a3622870ca203252127e9965e49c4eafc5c90975b9e82bd))))
(branch 97
(block 7 16 10 0xe94292743d2a9721e0ea975f92b43d1e3ac388f5b1a5c4b99b0f59a746287db8ebe18a971c68f0c225d77717f87d12e7912e38d1f4197a94308ed2184b97e431f2e3af92b43e5e3d47ccb4fd3a92506125d7e43ddb4142d0e0f993cac71c3c7a8f55fb260aa1)
(branch 125
(block 6 16 10 0xf352b04bd12d7f8c64b47aca53b256ff418948feb1216ad0ff3b478e91ea1fe77290ff2545b1c648a112969849c9e4aad7a872a4ca12b572bf19a335273f843a3da6257272a22f662a4b352eb3)
(branch 118
(block 8 16 13 0x9721e9315a3d57e1fc75a2693598a14ac8f5b8fd12f2715b21adf1f410e727b0f0eb95a1ea12c32d5892b172e51670f4092505fd0d63310b9598b3498bf2632758cb44f53156a36222e4819ea5f0cee0d7f2707f5b92b5fc4c599095bbae835f17e49d761768f12e7f59847ab456a2c25cfeb35b89743c1cb49b38ad43ddebf4985ba8484c3c598b358850a0cb313a59d056ee71f8c7117131067a8bf2dd3a25d0f599fc49d2a20d5a59aec98a1e5850f0a121eb118f413e87f5cafe5e4953143c31cfa2ec7f5cafebe9331cec496c298a1e1d3612a30f9785cbbc2b4b34baec56b1e82f31422068b25d5a44498a82396227d2628b5d821ab44c66e96c2c262435692550d056e223310ad88c9425c959889592d044acb44ba856687)
(branch 132
(block 6 16 8 0x31ae43e8e5389eabf0913fdd29719224a7f5e85fcc44bba52796a541d23d52a915f8488c6bf0729fd7e44e1e8f5ba74314cd1215ccb57639c8309d87a3d6ea5)
(branch 146
(block 7 16 10 0x2b493be456bd48a89308793ab5f25c84051f03050a4d5b277aafc34c87a1c3fa2d4a56d4243c438f645ab53ab711e142871d68f698931d68f19a4a4937a9bd3a43c1f50e1b51ea51ea5445cc45d63264e9519a798f537a74feb30bf628f5698b93d447887458553eab5263d447916ad1723f8fa0f5438f52d30acd2a32469adc98821edb019db9d4abb)
(block 8 16 12 0x8f0915697c4b847ab522c7098c6d0e13195a4e4e3d456be626bf13a16450a760a1428738c7f31863a62911eaa141adc2c53a24d420614a9fc254a1308ad25af393a4d0e20a9520a72cb572b304bab6422b5d60c52fab444d7ea143858a547aab47a8f54e887adc80b4d5a8f0f54a93a2fc5db4c41976b756cc40c2935fa852215a485eac7106314feb712d4a8e93d48756aed4a8b1159d942143215145262b8d08b50877a4f494c62a284e9a2e755a0ef1e6ad89c545152b055e90112a5cc16da2c44056662a9480913a4a85fa7d)))))))
(branch 189
(branch 97
(block 8 16 13 0x56c1f64b859c68f22a4565a8322e3a62aa7049d21afa9e0a4852d17a8bcc44394a4854f1369aec03ea9e428aa5dfe27a4953d82d4c929219e892c4c4f54f2782d7df21668f7584c51aa709798a949690aa17ab245d9c70f0a1478834b887c555158c1eaa196a121432d4dddb5b0e91669754869874b4d06b714942a3c38ea607da4acca4a0e1697509d6e25455b2b62865a4f5518c8e969dc62e05f091284531c9be924f6a22cc41a86e2b714242d063d56b59a5c3fcf62329708350922eb0a9cdee2526d6e937a9e0b1d)
(branch 89
(block 8 16 12 0xa147c93a361fea61fcbb94a1c1be4294937465058ebac43915af841bac978c88ea0349584648c95093e0a11d4193dcf3b1c60dea721e3639c8f11e4ea0c2a50f47c7c11e41a763aa775847bad1d4a51f072a1d52a769853893bd57e9517e649523d5a68f5d845593291111e715898a9295d68f0c94054a4a440c145fc450e324fa950cd388eb1a6a70de7b348d352a74ff2507f25285b4c3961697438f525e9793bec7d97e33473bad3a4752e3ecbf15a9d10e2b4fa97288ad10a952528ea5cca1d69d172548752a5769519a2550e979690f19aeb038ac59a978c853a0c66887ca50a87047502cd259190af2943a5d42ed)
(branch 93
(block 8 16 11 0x122e927a4f487bb4ca0eb8bcf5922fc971da1dabf89c2cd396a540e3489fc874a8875c8c9172d347aa44ec9771884a7a8d1920ff0f299012f9f58a38c83106875ca944a8439e434dea61478669c43091e790f547a632d4584950f0f2fc23e5e98a35da25c22e26bf1c65fa3c4465a0eb30cb66234e3e838bab4415d620ab723f519d8e7b19254f44b9d3050be9d90574b9dc627a4311798a0c92c162645c416be8bc4da6a7)
(branch 65
(block 8 16 11 0x5ebec4c5f64b17a870fe4b87f478cd252f5509252de5747d5ac708bc2c77a3e514ef3fcec43dda4566313588d310b8bbd48b876c56631356afc6390b45874b4c45516ed489171ea368855c9fc0798aac55a8b529170857aa4ac7509530ff3b2168712dad8749eb5b2f843439319dc5d2eb72624565222a22d695b8cd8cca6a619c8fafc338bd2788cc26a619a8ac66c68b0fe52c66c663e2328bcc52e22ae915145633314592e7626291439151178c84850b17809194163a8b0e98bb4e263b4bd10a4c52948ae5d6a7)
(block 8 16 12 0x7f14244d1ebf1a61f2a9508534e9294751eb717e4a447a756f091538797e15b2979bb419cb0c16a63e505af8829ce7f25dc6a721e4b62e3d64a125adc3d6e20250cdd4e4249ea1e85098ab5db155f96f798972842b4cabd7195114c7fbec255622dd4a7f2ae2fceb2987fab5f70b03ed154a204b7758b7258f5808fd2a52217c2c4be71075d162e7d56a9da68b08f7d87f050d6cfb2fa5c5498a8fa3d8e46c1fe362e4a717087cbd1d3b44060b17adc4c4bb8d6e0854ab9492bd44571e274ff135f8fb49c4bcec56e4e5448ed6d3b7f99c25e8d63a0a22c9dc157e45e6e4944dd054688b5f9496499ebf1315f262fb09194d8cbe1318bb947ab250e57c2a5cb1789b4d4e63)))))
(branch 200
(branch 160
(branch 138
(block 6 16 9 0x29423c46dd54afd0bd538ef3f54b010812354e192fd548a961898992186ea6d47464a354ac51760f2bb7f8a4e347291916331ba9b4308b718abb459e54a10e2fd1f491765b81bd0f2d93cc522ad)
(branch 168
(block 7 16 13 0x952eb21090ab75fa294510593dae4a3ac12146572465d773afd155b8d090bcee77d0c52122c54a958c9017abf4909291eab92b721396d6204e5b3c748093a256c9bd42b5eb2536905206f57c846aec3f6532b0fd9dc3d2a49474c15536d)
(branch 173
(block 8 16 11 0x15a3bc8cb036bc281eac5c9c84cea6e326a5286438db883cda63bc369e6d374c841d2a5c9949c6b033bbec7422f63cdb3a1de871fa3f50f4933af5b89131e654bbc7abf6fb2d2228c92d5d88fcaefe4b5990f390a3231ae95ddcc9091d1e721749210eb56aa63363be874c8490c64bed9cced7f0345095aa60a1e71d23a54c17020b954c1519a28b914a5af031d879014ac8c9f64758b8d7e87eac495895a35ea3163a3ecc57ea9e121864e8bb12aa943ba45488f3a5762ed0943ae42b57e2552e12b1f5dbd65b6d)
(block 8 16 13 0x5c497dd4b199332753b8c747e9ea2dcbd4e87a8f5a5ae6ea14b710fd5393a81a2db41eb5fb6e0c26eb954e3a28a44ebf2bba8fd25745496c2514496d76117a4151a415735f081a964b53b6e349891d8c8f54c6e25d44245dae52a49553895c6da2eb3b262939759dd9c49f02969274942e6e31dc6919206fdbad8e9228a92bac77e3477cb4a293b3d6eafdab925514ad17292919a2e344a8f556909127037d84a923051eaad5cdb44c4f5b689898a7adb454dd5f693bf6be2628326292acc4959224af58ee5c25d0629566e3192233453d55a3d4eb49e3aa70425fb6d4961e24ef556875db4939d66f8ea4ea7292322131d9d849e3a424eb5edac16e7f8ecee962776b27630ceb0bd9daed03b9d1414b8d928849eb1796d2ec220b610f53f94b41cec16f034189559a1c879278eb0ea651446d0f971ea75b4eaf1f))))
(branch 146
(block 8 16 14 0x4650122a3e6768e8b1ca6ae406a73119a5d91dcb90919af507f66d4e520b17aca43ae3b4b9eda44f4e5212bd4385b63eeb8b91149ebe4565e6258d10159c7e7632a19b9594cec61a5605db4f173d8996d2db019dd7eae15294b34408a76294258a74e51ea4ed4a8190566c06a76125e1f71f17d73d5c1e5158c8f55f903455f7639d82a633632036d11d94da6a62433d21266c443d6c729afd149d96b0b3b3c9e3e119b4c752f20a63545bed7e7a3d48ca068ad8c8ce0466b1a8ad8653490eb1012859a3ce4f5f0f54059a93d4e0a2fcf52a481ab44e95a50b3652292eb4bc416e640edb531274e95a274a1408676d29ebae9272dae3b51)
(branch 132
(block 7 16 10 0x1eabf1ce23ae53d57eb90917483a506915fa5c7e919a287aafc758b4a5e4ebb96a544b8748834aa457e11640cfebf06347d7e44d1f87a3d6e9d043aee5a07f73aecb74187184bb8ec32d4a84591a20ce34badc1272faf9192a2c98bb0d1ea51f620331193297e85c51b31233498a9211d228651738718cd263a2448083daed728d12e2362afb08d9090a8ac668aa7)
(branch 139
(branch 202
(branch 69
(block 6 16 8 0x7dd8c5dc0c8eb4c56bac34d76f320a73850a5d864548a9c45ec854ee329252531216a196885aa2a182903253633cdf6f5)
(branch 65
(block 7 16 9 0x474d30b38cbac8e8b327aa190a5c809a7150eba48f50d353bae3e2931d1fe29dd73d90821771b1d265b4b0e3948bf8fc0c96a0a404a1cc5ca2764c476877393144459c15d62bec92430502e5634985cb5eabb)
(block 8 16 13 0xfb2841d69121697b8a3c530c5538698bf4683d4d21a63d38a349ea74384391ead12ea59ce39da6a725869a9cbf12153a34389ea9517e8f29aec338c31bd2e2944ed9a973f873aec7f0a996a6227b6b2d701a88eb176bf3a95147e769520a69a8466896a545d995ea974386694930e2b631e642e5abb03799c2392d92eb47acc2a4be488c5186bf166bb04158aff5db8c2f85f378b31ea90844278f52f86d02a74b87294f631ca396c6970fb7ac0c2ce3eeb47896a8461bac5088cacdd71f0e554a9c09ee7538a7206f55faed0e14ab30cd2c92252a9c192a559852acd4ef507aa1d4e21d522428d52b1488921828d352840a028d3944051b1b53ae47a9fa2cc3aed7812027a91a1d73164dd67a524a91a6bb96a54fe63)))
(branch 48
(block 8 16 11 0x16e30d525dd6c46896db6af31064dd5ea07aacec7714ec107638585dbae3f4b1ca44d7e619775b96d8422290c4c729e731af87fadb612da3037d7585388dff6b07aa9ee35fa58989294c6875f1e64157d7a879aedfe5f5d76bab862bfcc31fe41d2c5b8a961bac7fa262fe025c5218ea2caf8bf30ce3c5872c4e864858abbadcf42869dc149dcb6ae1c73bad8b0ab656f133b0fb8c93197df44c65a4a442cdf317d853e5d159bdc6c63945688d2fd1e405433d07f1be631b079a2c5da0c9e12f01186e30cd43aecc63fc53a1cff43082dc6865b571c68b8c043cee2becc62a1d73117531d0e536328641450df64294d6ebf45)
(branch 34
(block 8 16 13 0x1315443d50f6925a23385a4d8c9692d898c309761c7442c4eb626345b1cbc96a225163a1198ed8d5125b69c18fb1768325c8eba7121c6476e75b58c7ea5b61becec22eb64542e6931d07f11d3d52e8317e8ba497ec64c5612322cdfb4920a2e5492fa818ed467625a8b0ad14a632f89eab469a850697116454a4919b0aa3057191d464fd2634341a9dfe4ec53bfc2edfe25dea410bb9d88b7faa49d93d15b2d7f9511ea98cf6fa25a950f59ea9c9eaa60a69115988f37aca44b6d22e6c31143dac2b456b368a9e8e546c2859b2182850e434528b150f37d9cb510a19092f28721a2a633dbe88729228775a2d8e535f)
(block 8 16 12 0x5497c33a14618a72cc538795097c9630d032ec38a9cc6971d604ba86e24b8e838a9c7594d760976330c79aec5460aeb598670b38fbac2a4a7b1b1c1ca7153a5cc68f052b35d65d8951bd2e12e53acc963cca62ec0cf1f3793412a7a9b576a731a1c22ac7368a518e27a06a13c89d859a3dd71f2967582849f3769a9d0a294c320a528b6a771f4c51aa75d8f52947f8bb52a9c5088cc850ac34ba0c04bd8d06474eb69dac12ea18e8f50fbb1d155b71859c62c48a9ea7108d294d3010a15285958c754e41469bcc52a62e710562bd5768b))))
(branch 125
(block 8 16 14 0xad4f5310ff8ca2279cbc88898d163247e0b53045c665e7c9494660a5153d88d7ca288b2fe5a5163e1fa82c66a20e9c4d262b3b0e9638935f864a9c286c2c75284897b455c9534b496a4f0b7aca4ba93b9684c6335324e25c7fa2e332f25a51429eb6fd8c9318aceefa1318cd4c2f65a5163e4c453bfe2b3bb8885d8c7a89d60b4c8b82885d853d0a79ecc5458892d3f4969fa4f64eb14c45094542ae434e4e818d32cc5155b2785bd652292224ed19446c262460c6511a2905192ff4467a1fa2a62b6d23279d144567685dc4515d311988c72fc7ea944b60ab912d9396328b2785bd652611054569215f69c9c85bf5159890f192e7262153455cb96323f5150adab62aa52e493a06149b8c9e16f5948cd3fe2395)
(branch 97
(block 8 16 12 0x12f17590a3a58441527719ed4c7c9454f487c84176f99ecae0b5f111438e95e823b3d4bbfc4f64ef925a8eba44a8c950bd60a54495a4f3d1f243d3d82d4c8790f5ecbc1d361968eb9ec444e94213a509bca2232a51faa114a525435b149509d6e21ea9d2a2a49165454942a860b1d14837d6c889114aeb7612164763f310bb2ae977f91175971485eb3d30dac8c92182898a331d1164bc3dfa0858ca0c53ae413ac52cd6e4f52d479212431d13dafcad4f05758908bb98b4c8ecb4a895190c15eb95)
(branch 202
(block 7 16 10 0x5b4476524747faaf15b6cc494921be9815a63a3344768698ab62b4913120272c65fa33472df56d829191ce71a933b1ca314f52847aa4483058ed4419311438286e77f9d711af8485fe34dd7114769649cb92228712e45bfceb8c87fe1c4764f511fe7595193e060b3d)
(block 8 16 12 0x23b2924f6108cd8c5cad33b8e88eb96fa2e4e5bad24668f590872c647f9eb05ba8c91eb291423971b058ed445a6be39e3a252a547423ba7a197ec62beb0ca43e522545eb0593825c8b8caf462a87057f87aa4f050837fc447aca50f3d2da23b291fa4ed718adb662334b18a572ad31d23b7d098ced1a72dd6922ece52923d4a182c74396323360a3963b750f9808b98edb6a214b5f1cf1d0f65c88a973432fd8c25cf65c83790ad37ac9c192bb17a8b118831c6bb17a8b73bfc9097a2ee521536982bac4592754e0a10b271eabb9488acc622879e8a4749053f515b688eca48c9fa4662b6d988b92454b2531d1de52deb27071aec5ea2c462f45cc15ceff17a49c8eb4d19949811729382bac41927119c0d4e0a18ae73ae22176eb176f594a1e7a61))))))))
(branch 168
(branch 146
(block 7 16 11 0xa975da443d9d2f0a7c382cd9b0512782e1ed24a454c16db53212a5b26447020f53b50e54e223d60b85b4d7c43e522cf4b8e96d2da9396dc1d2c49ec35f648a16051d24e24e75d2f033d0f393875aa63b8d0eb54db60a5242b52175b4c768629bc49c3dd6a98c8a749c9ee2c05db9dd75bc6e0c142a923b272531bc6929cedfed36b)
(branch 118
(block 6 16 13 0x39493a220ad4b9f4b98ed2c9e9d30f02865129906a7252935c91d286a95692ae713d88856c9c9595ae798a34a2895d165240ca48b95fd2d0f8ea848782cd270f25e7a1528f1662e2a161a5e3b19)
(block 8 16 13 0x1cf1d23ac92be82c843963a20b1d71bfc466520bbb0c860aeb01f5ca516a721828a2c86223ac7ada45c68b5f94a1c4381fefb7f2fa8cdb48d9cb935985dc751b71cecb7a5e4749b91d53c16a62433d4aebe1eb1d21e2233d1531d8c90f27a1d63b193edc55f062d848cd6d499093d0d35fd6e4f05b5882a1efd10e46443a42c582bac4bebe23b2182bd72ac32b63a490a6ef5b88a5ab72105da9c476b7f88308ccf56db8d2c5f63a20ce79e9452073db094b46505b6dac61d6dd6149b6e0c8d96d75dac1cb1d82b8c5263b039dc5ca99624654e7a89d2e42e51a2e686a711a954668a1cf490e7b4c047594a19ab14bc663b09)))
(branch 164
(branch 175
(block 6 16 10 0x2ed130a2e0496a338db7bb4c0e541f743b785dc4c24f2727addf44662abecec958e550e420bb89cb56330ac3cad86465f64853d92c142ee8a6167a465da614b1e064a24ec922c41b1df729)
(block 8 16 15 0x4b9eb9525a162978c8a738c2429d7e52d2d163194b85f9868b16612c60c96c2ec64b6b67561a5d42ed0b7d2ec20f58ea272dad845a073719a3fd421070b98842eda917dcb6c71707f319814584ba0c96ad28b2f80bb82a2d4e237f885aeca1a9c8ca5a25eb6c3076c2e5a4b53db68538c6599fee54f56dc093726f813423cd0bceda6ff638edac9b8b5d165a56e4e1da970769f715b691716d76e0f1a3ed6b45cdc2e3437687ab1df72db1ca4b796fa5825d871d3cc6197a9dadcbc0837dc64a5e5c8adb6c618973a0ab70a1419263b4fb4bc66ce5a46562a455fb4b98852edb632c623212eb37ec76d317233098092731b5b125adda54b053b958e56d294bc66c33b))
(branch 162
(branch 175
(block 8 16 13 0xfb30da65d5690d392c0490bcc875b0e55f8bf1a679c96b62a4bf7d8c72dcb92c6bf418fb4147dced667f0bf7697d076cf6e23b6eb972323b66248db6c64444470b311055cd84829055fcf4928b9b0d6dca4960220ab331de6930930b39d986434b92911398925adb9492c05a64848490590c044bb95062637d03ee7b8db88fbbae5cbe931469298cdb6c6a72424a525b482234353c851a30c29445ab4f3256997115a3b476afd73430b15c95a8f2fab4854e36c2e99693d2877105cd0ec3211d290b0e0abb)
(block 8 16 11 0x287714ec29dfe40dd69d969054ae71b2d0a7b7b943364b0188dac22a8b2ec7dbce765d47aa323cefb9902f9731162e5b6125a8091d618e524f7f4a480a531d698ef79da6d75b111b088bada45f2f8db8911252b0dd58927ab382e5f717b084a5f717b6dc65a5c4b5dfc17683adae389b49992d37f22b6d2624f6d32f04bc66b73b131b6dc6fb6313dc0882cf6e24a494929b7c670a20b3dbf9291a771087b7a1694e141d76f7292f80d0cc492580db462d858e92580d6ed353))
(branch 176
(branch 169
(block 6 16 11 0x9ecc49e8ed3ef1a5b6d3291ea0f57da1329b6884911284b1c6a742a5865388f9fd66cd92861bae7ac910542459d8c81cee4b011059e8872337f0edc6da64ae5)
(branch 165
(block 7 16 12 0x5b497a6e5f4becbd4f1513a16283488244f558b1c54aed2a1f62fb638bd6d425c450a1c8ba12915f8eb14216e838bb4c47a122fddabb5ccb450dfe14eeb3fc2edff17b592712b98c46bf3d14a3cd8bad88cbac21e4f11b5884c4456d7e24d3d59c9ebe5b481e3493c7e7725)
(block 8 16 12 0xe553c46be8cafb1517e18d5ddbd722fcb6dbebe16fc6bb47ddf65f2d0485937d1772d1ff17b596397876c4c95c148992b98c46bf3d13d24e1436376a132db883ecb6c26e28716e4b612ebaf927464af8a782db429df624f8d82cf4c39274271b2db5ca48495fba884a575f31279da6da5ac22f8db8cdc8b8fb97df4484e330ed6445da22df75f9e882915b6d7c324e554a4f690b9549270a154a771ab1df457c939e7691f76bc28f307f9382fda7274ee343ed5363be8ac719f6456da45c89893e360b5f2133bbee4e4a088c26debad7c88b176b2c622f6d33e456c79dc785fbd48bdd7162235f16d8c8bb5cc5f1b711177a8eb3a71a4ec8be3ec61ec92b4d921d2c70e947aede6176929f6b972df65b5b)))
(block 8 16 13 0x1154a4b8a762a476dc492cbccb97dccceec65bceb22b3bafd2cb89092967dc55920a7b5b4c7e8ad8aa5e33530b591976e15252522df85252a98edb6a657c76c2c3b676494c2bb63b83053bb63b6fa59194247996d5ddbc23b195885fc94568bf58c66220b2b13167ca8425e3a3ed5b19b8d6e5b690ed26319b49191d690ca43acfbc6c46e258cf345c8b8465531db68a72fb11302c6db4759fe8ed9ee2474759278ee76d36b093beee20a7758c5a9dff7188d7e962db2962497a4b691d6888475fee31d693232466224163ac3b5849e52972528b7d896c448e8bb9385ba85d72976821bfcc3226809218ea2ca5a5abb0c31fbae2f71ad8ed62414f298ce0447662c487dc1442876c752f19c0db41266f7587aa2ceb439293d5f64c443dd610aeb8cca5da484870fb43c448fc151d61dc6a73d))))))))
(branch 178
(branch 35
(branch 125
(block 7 16 10 0x1625cd4ca99250e55cd4d1e931824557a971257c87f23d621fe830e245c2d5ac70937a8c902764ac981a4d3621625d27275684dc541268745ab572bf08749cfe54c439377b25a42d0e0a53633479af68793d2d2e21c7294b93c2da6b3)
(branch 118
(block 7 16 9 0x2cce912e52c975ba844455a44525a88cd778a115c3ad5abb5bc3c5c8ad4389d1073b5b8bb16eeb59b9c12e932edea176818bb63a4cc61270322c43cbb3ea66262c5030bbaa9034ec4c495275dbd456838a4c93ac576b99d9251131673b3fb9449516ad096a553256aed0ebf)
(branch 132
(block 7 16 10 0x3145d9113cd0e274bd25536e91762ecb7479c62dd664a4132e95dcb58b0f062a957624af30eb3f92e6d0a5255e67ab3566c925a295721c69b5b849bacbb59b9c7c8b32edea13af53e5032ce7621f2f192f513af98981fcda1fd7ab32750e44463c4c4b95c81873af60244d21729fc394729727f81a4d36bf)
(branch 146
(block 8 16 13 0xde9d1361428715a8f3c9271f27ac0d3ad31271017aafda649c5b9f249d7f5524ec521d6c4796ee324e3ad7a4ec63c9c9393b0bf7ac9d8e2c515b69f48aaf4f22020f92abd55abf458f511e69bac3d57f0318e3e469bd57f274ea4c5e9724c5ce3ccf56392740d0f26250c057e3241ba54254ae831de798b95ea4c52dd621d3b8093b285e6532023d44a50e75779bd667f1d634dea3d4fa4587a8e75c9f46997e2fd16ad498f51ea45ab44ee0234dea3acbf39ca6b34a8c91ea43adc40676e7528f522618d7aafe4f5f1a62b5f279a1c9db9d32bb)
(block 8 16 12 0x40c56aec28549a58bb176b389a1c93856be58e34d6612a6d18ead5da9440e261a6ad8aa6c11abb8991516794c0c4565a7a90f4ec4e7615aa52e471c0c7a8b93d626126ad2fd0ebbb987fc848a91196d86964543ae1f2909743d3a3a57a3d42edd34556c84b9ac243edb2dada2c938a1149a5acdd644c50adc285d63ce26b35c8d3142b711b285667f13a5685e9fd669343869d6ccad25031e61c68bafc55366f11e2c4fe2c4de3e4bd0932f85ea4cc2ad4b8a524e74ac44d88a90eb6ad6388de0c7ad6c4dc0c8a9f27ac4c958f5648b9728b956a4d7e1a6c71369712ee35b87a8f522ab9498f54aac4b68d325729a6a948aa8a186523fe42c3ab5767d)))))
(branch 24
(branch 146
(branch 93
(block 7 16 11 0x2cd2a3ce5e2f65224c29cbe871ea7ca3c4985397d0e3ccf5479b44a8f3988f5899fc7ad30e712b735988766b245055a0a545ab6aa08b5697c21d5b553e8ad25a404daa5629663344cc1431612b6c3c7ab4d1e792122b5f207d3887d43c9dda2543d83e9fd321f4b343c9c1f53256b4deabf)
(block 8 16 13 0x167050d33ec4490869ace22612a25460b6d1517594117da0853b4c4d9fd6721b1bd424cf34586507dd347a6d1e72d3fc245392612663638934587ca7429cb38dc0459bccff3b1ea6184e8e34db9c15af547b4d6e11e9d13a9b07d4e89927516405367f0c9848f989a4d7f031ce3cc59b9ca4a82fb4d9211da3cc69c3cfb41898c91e76717afb0b92c4db6d1ceb7848a0af476d2663150c9445d61f6a7458a763864a9dde2cc53c1481b9d6ecd13a2750215aa716e7916e3254e9d3d85fd6c1a592a7438c10d35fa747997ec7498b31662fca74eb24ff27))
(branch 132
(block 8 16 13 0x10120294c0d7e17e4b896a5cbf488c51ceb91ce754695c4b52ee35ba6c0eda4afdea1f67d44c968975d9369574849936e72427aafd72b1049cae954b96e3ec2edceb910e63a54a61724c50187a34468c54054d87a5c61b251e21cc92027d44c7382bc052f214da941d667608315928f1da3b4fabf5d8bb3ec14a6d1bb244d8379f488929b6a1d2abf3f8651f40867d279c50108762862cb4ed888219c415cff3b93a552eb307fd8d2e2f42e48d3f85e9f52f27729314549717a90c045ca443187d388ca25f4346aedce4c438cbc7aca5551da254da24419c4cfa12a3eac4534112e256023b5763f52265098c4e762ecc51165da1e2222cbb314454e289cec959769920290af65e8d5f893d546287fb8e024c5ea8d20225f27263297ab348d9559384c922f594bf592a7)
(branch 118
(block 6 16 9 0x46c5f8610b7729f542a8be443df32d0a0ab47dcae9225b61748ad4b541276a0d24a085fab51ae598c544aec29e898ab5f2262ad7285ca9c75a4e98ab6e206525d2ab349c4b57672cc50f11)
(branch 160
(block 8 16 12 0x1d32912d7ccc498b0c5dbac2ce0a2ce5a8195f1a659c82e76bf8393c4c5d9457c862d34a4bf65230d4b08753966bb0c575c9e0b1b01e55a7d24f45c6931968a2c9cb089544e632d438c509d74cb60b110cea5e8a2fe7d01f4c68d69d6d370bb4dde77d7a8e941479bd69229453afaf52b229c569f5fe899eabb17f1eb7db1c9eab21069a648d5e9211660f4fb271e6292f3cecc55a1663fc64c4ecf2f0f356cc60315)
(branch 125
(block 6 16 9 0x9684aacdeb31093bf593292524b466cc5f30f2524c61e25d0b19b0f1160d2714b8cd554aacc6e2ad96c441caa74681277fb89c4a756834d1ef3262e55c8be9f48892d98ab5d315)
(branch 181
(block 8 16 12 0x8acb52ee326e45494db65a9b1f2bb071508a14dd8a4b4bb74850c14bb7acac2ce0a19b493f45fbe54211eeb0ea82be58a3f443c6deac90f998c3c4060a4f495aa305949371fe949be6227b292523fe4f058889ec4497af453501396c24467b4b17a32653371724e8759fcb0d447ac9d4211a959eb2762c16424bd2911a2ed0e5eb9c318e780b247f9d20df0103f9f4dee509137ba573058aa9c4c62a14990d2c8acdc75cb6163d47e93d74cb4649e73711579c3e52242f53a42fd4e2cdcb61072c85d6485eb4b09759bce0a32495a1eb10a19b8911fa7ab265234ceb18b2782a9c192d324e977a93714f4b14f2775accde0e5526434b1d6485d32d0eb74a630f97874c84748ef98c54242c575c15ce99)
(block 7 16 10 0x8992f0522a22ae9c6b4c44d424448da26a19e894db58a143297ab24948b39ec3c546ce25ac5b99374568a444a4849cf58af993cac698b91a76119a939be0a0919392d1373d4ba8421e7d4b9762070f11ec94eb15f20bb9095b4c6d2d30bb46e5219b2b90c15eb95)))))))
(branch 83
(branch 100
(block 7 16 10 0x831ea5887c8949c5ea8711a835d9b426cc36992724ebf63a744d8bb7a8fb236f50f9849f743318cd2ed0657c18c93270c6334b25294287599fc7c927959153d42847d90be72a4151506d628991ff053ec86d63f4f5121249f43154a7a8813e9b682404e518af90fa1027d59bd61297)
(block 8 16 12 0x1f7251fe3e4e942892c159a15c7cd7c82bfd2f21066a3c16681939bd3a3acd30b969a4c759a68f42885036b35eac70963d431a84ae9741842c4c8db0c3d6aa25d8b0517f12e83b1beccf2b03fdd32113c21d2b274e96141446ba446cc459c9cfe136bf25e90ba43ed211f715a093d1f60ab90759be363ac8390a850a0ae71040926715f8815e9f52ee508b7f822d1a74c54509d285136975f89bc6c3d50e315ff2122618e8525e57410a166c960a2151110a24a7f25dea89c15a701102a58e94844c904299fe81418bd061c86be992052e21c3e493bb50f43099768f50e21abb51b135f838bd49785f11397ba5027d0c57aa35a6bb))
(branch 91
(block 7 16 11 0xed0e984af466ac41fc971944391ec5106b387892acc85ae5a6a51863e89742d1e0fa21e12e9728bf0fa18af961a3d5b22614d8a207135f9131dacd599fe1e9d0c310709748c338c95c2e0a020ce2578489d61a5c8588540e028b5fa6c75a0246ced3f89d98c24b3b3fa0e962e4eb10617cb3242833f9f4479fa20d0f7cb0ced429213b44ae4287b0d2ea1)
(branch 95
(block 8 16 12 0x85262425d30110ae527424e4e1848ac940f6aa22e6e2aa95132434ebb626049cfe933eb2449ebe4952776aedea117373d40beed5d83faf4ed72a4d7240c69cac7d8749f509c187d9f49887498e129dafc441f60625e572f4dac47288dc05ea618ed8992512149602f5a590139476a8ac344d0a48490bd4326424c61ec34ba843eede3ee162743d6361ea951ea72a4e4e3949d2a6afa4c878a1728ce267d2024287d3964e3b48550a1c9b3f89b0c6c309331cbc03b194fe4ed26493190b25a1c12b0943872bec4394321c25364ad0b6195d2e085a65da8713b9889989921254610aeb17a9f576b3)
(branch 99
(block 5 16 7 0xfb34c8f58ba443c49bcc87aed4ac51fa3ccfe3f5f612ef5618e92427ebd562a1)
(branch 75
(block 8 16 12 0x1f46177d0479becbd0a15286f0bd98bed36b108f1365f1d226cd395a0c454f9719eac914262c3d4ac30ff7492701c9f4bec552aec77838a1cde1d4126871d493936f3329bc19aed7784eddacd1091d8bb32a1cfe49c8726cde6324831aec438bdbecdf0b2585081f662fb4dcdc3e90f768d34cbbc1be4e1b52766872a12b14d8e36185d8869925230e42a1439c49e2048a9ea7d04acb59aed22a7a92b3cd9afb11106f3ed052a20c93a565a5ac628711fe4f637dc24326568892b1eac985b0caeb3)
(block 7 16 10 0x12525a164589f6831504db4cae26d273786995c26e2a7513634cc93ec464a19b0f76acc395727d869a0d7617321495151a632444682d31430f3facdde870596497a1b41b62a6f17a1fc2f93d26fb1d68ac95722e445842a0c4e90ac9698c538e1ea56183f84ca1c2c9be0a12b292276f07f92b3592eb0533ee160fe1854b152bb4d6615c4249e990c93fac5768f))))))))
(branch 35
(branch 189
(branch 125
(block 5 16 8 0x4a420e16971064784b55aff4580fea71f4db1c2b4f526da6bf09b71872b4c4bc9e16b3)
(branch 139
(block 7 16 9 0xd32fc63a3cad9c6972b620af5808eb44da6799c68b11315a17d52f56387aa848b1c69711374b4d6e830ffa5864d6de608f41919263014bcedc625b57131968b0cb6aeaddc4414bf4582a6328f41d7e26bb)
(block 8 16 13 0x1bcb729694b4c44c9b639133ac5f13a3ad426f5b9531f3135fd6c738f339e2a14af325a26d52f5638b926c72c4d7e4ec6492977aa5272d2af8f3898eb9de0d667f2da2dcf39d8739bc34d6e31d3683a9c7c4789b3f96ee3075db45461e69bce9a0bf93d2c2549982c4ebe14c29a64639328317e871d63d57e2a454a65928f0f38aa2e76bb0bb478e9638711c621d76b318ac723e5d91f4eade1e0c552aec3f8995dacd922a683136e31d6b37383d7067f0959daec405ea7cc4d7f0915f758b70a947887a3d5a11928a3dd2bb9d85bc7ea62ec13b3890e8f5dc3de608741aa42e4e30f15b5c8a950adc4561e26576bf8984b8a10deb9252cd11347e0e1e142875f9fc4b8a123ae775c2c25b559d8544d33b0d22550e1b8c9ce42c4ca1d7e3344ca16874baed66ed)))
(branch 125
(block 7 16 11 0x15307995c1da1c1c50e93127c3c2d2f4b1662e442e5a1eab343872acd3697a58b90935cab51626c4385cd4d371f0e54d8e55c8b956a4e06bf03fbcc4798c6695b7fa0c42e869ba594315a8314af345b1c4d8ad5f84b572872a69b98864c941371f5491fa5cb5ea17e9310b4b915b3d2c5c65a15b7194831a5e5f5b9381846956a5c8ca2aa9a6dfed3)
(branch 132
(block 7 16 10 0x3cc47ac48092f3951d8181c572e513626e06e93d562bf0e225dd22b32d4a97e474955c88706746a0c21cc596a554abb043a3d4a43cbf1c68f4e86f47c4bb8d36b712e39d2d748c925c50d76eb25af5948e7136bf1eacd0c511ebb75c76a24651b04ac6d4b5f9fc2b953438cd17a8726c863d44aa1c3fa6e96971ce2333b668a58eaee02b3)
(branch 139
(block 8 16 11 0x8fa84bf17e7598e8f10e475ea2fcf3ad9c6971d22b4a5bd58e2847a90e9711374b4d6e830e90f356bd58e08f528d356c2d6e08ea8572e90a8c0606f55fa2cb8aa217f13af84b2768317e878f8bf015ab941d15ce87a182554a7f0a589a2c876287aa34799d4254d22e5521d71956a0c3cc2a8f356cb4ea8b17e3d5525320a55d037aa651ebb07aa3d763d52e3f847aee263a485a5c988c97a9e67f0977988f0614a90b4cafdeabb438871fc859762ee0a42caf929446ae6164a3dd6b3)
(branch 146
(branch 185
(block 6 16 9 0x23dc6cd11652d26968799cf155288f46d2d66cec3154b130b324da62b51644c334404a6f577accfe14a54bd47a97e9915a5fa2d7687054a4ea62ec12acdb088724c73aeca62a4deb394a3eeb)
(block 8 16 12 0x14d2429394989cf489a2a5570217727227155295319279cf5ea50477cec529ea3d60753bfd8434dea142f57c875a3e3a9d8eb1837ad342ff073bab881a6c2cd762ed132ce3628606f51138790f28606cdaf894e3c8e854a4dd63942fd27034de1ea76903d6a39597a7634cf91d71d504b4cef061a74d22a31f29b490530ceeae46d3d39426e06669137285fc0e7a6f2763360244e7a8b0e3668b352d0e6058d0b37aca479c56764f62661af901069b95268f8d330e2caaa1e16ef972aa47197e2c4e31ea0f569a4cccc7f1e1ead3c59bd3703a9db4978939d63ad2769a4cc1aee5622b4d14149e2a506a35fa58b760c7c95f7aca44d9e71547e7767))
(branch 55
(block 7 16 10 0x22c93b1cad8a5a0c54ca566eb23a1cb270ef8ea2d4222d5a153132b672bad6e077a4e2b131422f526eb59ae412b2722d4240d5a2b48347d6e2f443d2a509fd66870368f28f6988cdb472c7c9e47c1b472a05a6b9548f338c23b4b1735b408adc74ad3cb4e2a52c3d51d94d4e069b)
(block 8 16 12 0x10315abb1761772d406262cc9daec5994dea870f96389347c2b5ea61113479666d69862cb4ad5da9474921a58f544da681a6c4766215abb23b03a28a6cbc5ccdf1a23b3b14590cdc56a0a3ac5694ae9a6a3b19a891d0e95c9d71b20614ae92e6872a2f55d91d0f55fae47a985273b1c63ae1e16f6d8ed4e522b49da5a871729ba3c77879a1d1b310a51c69b73849a1d137788779b162a16f1d15aa91118ec3c5290e9bc545142f626bb16f1db98be8f5aae2c7fc76e3210b91eac5be8f5b88b0e2c9ddc48edcdde3d43e7170f3271db6cb6b68b)))))))
(branch 89
(block 8 16 15 0x23f2501c592134769c63e631425343aa437850c94778769c4509924d378751cead27aa50e4311f23f0f47893a548aa3c9b6087dc7c2559243c6d52670878588753894a1c54d371f08754a9e4a11e9b216877db4c19d7e2166729d32086991ea849da10d32bf1292a49ea743814d2af51a6a7054a1c4b648f55f8f569c943252a1327962c251ebb2966984f64e5dbae0a0d329a02a524e49cde7d07d0fb11758a554837c14bf93a7434c79c5626184a91a65375a3c29c6f218d32fca63cc69bd54a1e6f50fb0550a1ca5888a3a3d1df1569a6e4a2ec53b2408796bd52abf8488e8b954c3c256262850ebf7691f142530f31e7298fc9c4a62a9b7d9fc3183eb354e0de7d12d1f59b3b025a5487a859a8776837b348710b6692c4a62a454fe4a5c69b7d8e313725aed37c2cc943d8697)
(branch 97
(block 7 16 11 0x56c718978aa3c968978aa6c1fb298b871bee2aa7074b4d363ad371170511650b4d6e33450a2ad34786f1d2a10e396a3c25ae971a6d2f1d1ea0794da5c71a3d4a21c102f56388ab8d2e9b5488aa5c25cfd1029d50854b4c9762be49891b5492ef553b24899d654c52ca49771c3c22c8704b54b6162a5cbe4789722e47b4d4ebb)
(branch 105
(block 8 16 12 0x14e871153f8455332f0f564ca54e9b0b94392e45485a5d163a5135f874cc475dcc9ea8b135391313a44c89b954e44cf35d9fc8a9e6872265363a758c779a2ca7170f37a839623314747c91d7a93d362b68f29c88a3a27a6dd60a57783fa6de73144e2a11e9b10f5b16e54d1f1f116262c943a9d5220af50f643bcc7ac4d7725054b1d1e142ff17e284be7f4b839573313d54e1e71505f638a75ccc492bd45688acb58eff4594b0b98a9fc978c994a9c94c7d36fb)
(block 8 16 15 0x11645c13c2199d767146a9e3224aa7828a70584a145a9ebf179b858a2c7691d9683da848b94e0ab705c98ee58c88b98e0a31d92a73788b1153f925ad875c951eb70b7298adc251ebb87845cbced1de4c5db150f72721607d3fa55da3e47ac5c3390eed5689392162bd411b5f9888762be4aa88d2648798bb54ebb5fc4c56d625687f18a53458973ed1e4948794c64898c950987a3d76f311e848c64b8939bc738fb939fc2848acc49dc5d929715a28456bed721cead5ea2d4e11ea714f052270f13b929254ed4ee713129e764049891eff8ba5d76e3))))))))))))
(branch 112
(branch 95
(branch 99
(branch 137
(block 7 16 9 0x42a9c4748ea9d8a495caf9242506da505252a2163714868292a163af511a4dc8b9c57a2831d0e32508e9f62a4564b315892564c4c91d4692e4309921864d6e4a9b549310ae31cbc50527272a4a488b3268256d6592a1542fd)
(block 8 16 13 0x9f0854fa2c1b484a445ac478f9ed3f272129b09baaa98a35fa7a84585f19d1aa7768216931d3d59205f8ba5c9b09ba58c217d2ea77298c458fd8b8fd1fb2b53845ee6631ca549ac132a7308e545d2e4bb186b035a35eaa79387e8b929d1a22afd4cd047e853bf533254db4c505257e8e523a495cb417683b6be6b24a3952e4948edc50a575388b98c72a5d4212ea104758af542a9c928e54b858dca5721e255cab1768de76162991ca4714e7b08e489ac7e9151731d769221632626976cac389adca0959fdfa829c5420aa3e8d47690c1d8c5c1a147a93b5ae0a8ea454e6f0369f562495055098210c5311cf61f49112a4315b2890b1db5b2a92b21da4a09fa10ddb8337a7e4e0a73d87d29deb5f0bd5c812ba08adca855395c29c3688e438a89b94c3270657a5a7d3693))
(branch 92
(block 8 16 13 0x30d1f1871b10f10f1b14e548a95090c92a6c63898ed1da3b4f5a0c74495db0f08f25471769f6e517a9b23a3b61e23a255ca6f1da415ca7193a85267f05064b8f538a94d92724a9eaa5430bd54a869b2981528f7695b92e3c2a51f433188f10542a9c47c3c9f61bac89890bd55a3b44855af51ea1eb21a193e9624cadaf5050bd92c04908fb92ab4a086f5a94b11749c85eb1d429211371d0868e98c4863a24b1d8287f87c4c3b63a87b0d522831d08f80880a3a8fa0bd423d864a56787929504a0cc63aed8aa2c5394b8b84591ead1522031f4daf4e51214f4a73e88b23c9bb3c15d6283151258a92930f168f2025ad4b494186855be2e3aa10f6618234af412da37d2d371f7a893c142a5161ea9393ab4a094d2f4adc09530f15192a5e1ed4d82b95f6d3)
(branch 71
(branch 75
(block 7 16 11 0x44ddb5309ec4d6376844d363d5867695c56ec7178ecdc3b459c4cfe34c40513a08b344dda7f5b86316661c562e12ab30b77ec4c5991372c5c1cb635997b89bb4698e559bec3262a87b0caf311fa3b62a3b4f515ad31d8b31ea9b0ed2baaec3388b30ae0ed8aacc97631172590f1ea76d8caec34aca44d838a6da64ec849f69b598a12930b61880c54849dae518645d4e272f)
(branch 84
(block 7 16 10 0x7aa2c395daeb09b91d45bb5d6632361ec15f1e637587d2aa506630b45c4c898859bc7e8fa53439413f847e4aad11d3e843c7c7f92b948e92556843a54149f5caed75acc82822d0a82bac2b6024a91f5846e474f93eb96824f4bd23a12b412e97a1f4bd17b948991f08b42addd6ad9288f88792b95f6d3)
(block 8 16 12 0x22c80a643f8e53b5d669acc8c91b72ac4699d634c69add221daeb45ab40937eac48daccfe18d1612575ab5a615b25166f5153458e569a6c9298a72bac9f4b20223aa12b5ca494569cafb15aa9bb61e45c69a26324a9c7586f58d905232ed20a2c5da1a7255698418d5b111362c4a64bcb14dcc6e575850b4c42c92b4dfb4524a26c2b64afd69869a6c2b74192a4e1f5310e495fa2bf257ac6f2622c47536d308b34ec2631a693a58c31da3b435b0e3aeb093a0c6c3181bbad16226ad23aa169cbc3f5a6568fd6482c6daad9c476862baeb7538eca6de8509f0da995b93b0a0d7e267f202729013964ad3598c347c619eb1b1ea25325879fc494e243d2a17a71255da44c957aa2d6315)))
(branch 64
(branch 141
(block 7 16 10 0x4058a8b29a87ad44591d47c389170b6184297d269f1617a8c313761842c7516f5a18d330e3ea9232464c32336b4249da4e3e58725a68c9187171133f91354c167a34c7f12589aa46983f97c3f9c5274b0d63d52530cf61ad16858ea849390b4393b3f8b50b507d4caa60a6722e2564a7f7a84953d82a3b272a5d6b3)
(branch 169
(block 8 16 12 0x13628450a1d2617a2236ba68e592d847aa4a76d564e7f1da4d8fb0f6ed619550fb3da9c930ed8a87f4dacec642c3b4ae7f20229c9e0ed9dc747dc84ae93a5a5c19d4e4d8929fc9b1364154e26e3b43298a90f621c6e29cce8561882a028719c769fd66eb23a27c76c54e23b4eb53853c7443e5eed2aa8ac962606e389ad864045e8853591517a8529a1c9284f61a7d268b1f27a86b0a745bac7c84f7ab0f0e1663713ed643c4be3216a7190b95f6d3)
(block 8 16 12 0x494fb14e498fb23b436189550d663ed0b121aab0ef621484acc8acbc7791d53c86c6972de494c31ea76d0e2a18a8d18b1d90a2c2cede28659c764e474c798c40552b382bac7a83593624e4ef9958416578711d5087f59dadd6257054842a60a97b95f6d30fb628fb7a8d39587689b14d53c9dd7198e8fb11730dea97050b0d8aeb6488e9daa10a4a85da971db1524aa987ca44f88595f76a2f130933182b98e2f6322e1da57598b514ef509ec74baed49d2d2e3148c819d0b1d619ac318995988561a162ccce8714e92a6dd625c7a83e4b2935a95c7a8874d9676b45da737)))
(branch 141
(branch 43
(block 7 16 10 0x8727c2cd0f6f0f6306a9d0486a91862d4ad0b3928c31ca7eace82a9438b30f95a83e9677b85b0d3e6711330d0a30d22599414948522e496a6a1438ad0fd6195b3110ea149b4c92887a0843ad5a65047285aa1e96a1115778877e847e0287a5a556619272c549dd2c7a8f522e719891359ac43da85267f)
(block 8 16 14 0x24aaf88fc9d2a6710ab706b5088b9175ba443a8f6394c937a55667f1329386b4282452ab3166ad338215426b69872c943583f47a7b2992759a84fe87117548485527f8990b61a2c5693d9b82fad66245c8710f27508a111d3f50a50c95a5ab51621c989251c44eb111609537a132738a84fe93018667139f4f627b1307f89cc452e3b4345853494b4d0ab707290c619650a2170554842c04e569a1c43843a15a60e5439f5667f07f8990f61a2d42226af99c7f11f8287ac15923f450a360206754acd5a8720256a2d322330910575acc22c5499f1e8fb0d3e0bead15a3d56b3104f21cf2a10ad89a021ea2b58a8513f154688093f159e84fac4898f50d64f2fab4c28b08d2cd6224af52121de6d648829c5cb27509fd2649))
(branch 50
(block 8 16 13 0xeb23af50a161bf4569153f6562cceb64d7ca987eacec616f530a4c75da2eb1d7ad8d2e152fd0fd49ab43f5862dea71d458ed045ad55218a32542c342c75d7411ea30dfa2cc21d268b1da45d1669d8d5a648fd95bec5263a1f6715047dd264a474a08fda4c95524947ecc62b0f05490b1d10a1252b6a4e3d0b1d619ac265665a86194c5098d0a1ad2733a1c10ea7132a9ab885227414971e9b758488f9589f47589e850272784464a852b84295cbe9b09b279170ad4293cbe244ad021c7525aaa14ae9322243e5252d114a64a296fd8ba1da61ac4d9865708e9ad6e44482c847a9fb2943dac42c93a988e95e264a4bec56c7410be598938990b4a527bd88a9aec60b35bc744c52659c4696ed10147498bb62a296ad88d5398dca2971d7ec5d2f37)
(block 7 16 11 0x15326c24ab11db15499fc122c3539434d8c91371db792521476a5552eb09b5e8853ed6a474fd508498a11260e27b21536b5a9c75ea0fb3da4442a4d5ad30b68b6d05fab330ea6192b31fa87b0ef60fd61d4da62131d08ed062af523a4990fa9bb44f55a87beec697)))))))
(branch 105
(branch 89
(branch 71
(block 8 16 13 0x10f0b11d758c6a70b78e90b2627d8d9294142a67d5bc75ee4a48da530b1313ec75fb4f019a94fe274f215a439b4394a6790c2369ed321fc8eaa482a3a1b5ca1fcba3d448b94c2510878a9152b8b93242b8992eb949e790e52dcae973e84a8795189530bf426d134b864a562af51362a4973e8a2a9c54ae498887b3c04ba1527d0574b9b44bd2e79b0b94df410e54d8a22dc7e8ad7ba6c72a1cfa1fd1f758e54bc28d5b1d3092952cf729c5e92a7f9c8fd1ca7d4062a5041946f3ea9c54d36475d71f0950faa52c95af754c948c9058f91f3787bc640f6ad7bc96c63f472c642a4c67bc950e0a53e9fc11994a4a57b1bdca9c7d36fb)
(block 8 16 12 0x46652c91f61013d8f53a47426e3a715c91d1d72909b4ebee727f0ae080d053a6f3d8f70d66f438a527230a44475d645e729d24a46e2e24af71ea870a6eba58bd091a5a94c37347cfeb713a3d42331da9c7d022749e4a45cb950e21c952962052ab5132153013956e9d378b10952747a810d28704394c4398ee6a3040a454a0eb8e94f44e723d4eadcfea71f63961653e3a2b4a98bd7d9965244c7e8fd9797a7f17a3ee526f409050818ebf48eaf44c87f0963fa589792cf589add3a97))
(branch 92
(branch 83
(block 7 16 11 0x1864851b051d73d0fa09ba592e3e22c37a3437a4c40a624b5a8215031f7ac742152524a6911a8f1371f8284dc7c17d035082fa6e3f1d7ac0488a5e0b9aca5749c45d6152397d8710b547ce222c933e97c16a42a4e966f8e91306f90bec23552235371f7aab41f56e0fa930fa8710e4510ab18b88ca627d98e5e44c10b3940926a1050ce5031f081478814d89b49c0e3ae5)
(branch 71
(block 8 16 13 0x1050e5214de5bc7494837bdd318ea2c2f62a4163a3cec24750b8981465d72c745bc145b91a3954a0d36151c54fa11380cac8aca45194f859138e8bd1eaad9489395e2c53cf62743d4da3953b614dc7c8e8bd8acc4df410bd3f875152b705d37a4e3a2b43f90e3942cc74af8dead49a8c569191123a9457a9b3484d89b3c8610c2f554c7c528bd4d9fc18536933d889bd456bac2b436aa4a21b542631ee8b08ba991d2f475ab6e660ca6a323aa9a2610abd06f5e9b42a4da42ab68254cc1d9e321b5429b2bc948295a50497c65ca15a5ec944ec1413b393a9e646454e3e929edcb610a77b4dbec829d646c3c88d2850b1d7a89d20afb22a12a9d9c9252e240a3f398ebd4eac3)
(block 8 16 12 0xbf1d2b642ca67dce4978b5138288a73937852e3a6fc5849c752f2ba6c2168294df62d6534161e1f68094c809e65f5187aca53109d828bd87bed3624298817b9472d3637731e610ba5c85cafb14b3f901242e58594c798a0cc62a4552172a6dfe872621ff01394fa3fc528a58a9fd1617a7d214859ec7987d24a42e62bd518f3528f550a2cbe3fc9888d2cd048e88fbdd7b251ea47cbec34db1c438f53d8728f58e9ec1f5ca875095b2b6231ee17a5903b3083b429f4ff73518759fc82bdc22dee1f4fe1466f11d9c3acfe7bcc4728f324af543a84a6b7)))
(branch 86
(block 8 16 13 0x12508d308fb4b0235fa95309bc06efb3a8952148d90a46e4a5f37b241fafb3a8933e872aa415dfe324be8537af44dd4a2363a21537928fb2a60de4595ef7250de494db4d05213c929f62b3ecdd7a2a4548494aea93e93c3a8f55498415cb22264f3ea15929b13a215ee4a4a4c75fa0a0a3e3a45e52fd1293fe9e24eff10b29a0bd59259c7fa8226f318b97c45e6e2026f7bc747d94189823e168b8ea2efd5ea5c9282fc750a216524684daa5290fd3ea7417dea12e597ea3d92a707d4e9174b89295c4dcfaa747808cdf4f2265704ecc49e1132ba3cfaa74580a142c941fb73c7d06365711337a4a7b94f8fa3cf625c0de974294f45ca4279131b10a3d40faa142c743d94e4314f2723a215fb13278713f43eb94de9d0698e8be13732a15d60de49516a90be972e93789a3cd6b7)
(branch 83
(block 8 16 13 0x24f3d4e84292b2910b257eb0c8292913b056482353a6b087278bea372ad42dcfa1f4f906f4096f97b0d3a22c50a144e9f48d0a6d5696a9a561f4aa9be9e815a92906f468a142c743f6820fa9d07d31a863a8fadd2213a0faa992835c9e5e11e650813ea84938a118c969d8eadc4392f26f1d409212432f11a4e5031d4ead5ca2340de2f9251a3ea3c4752e4bd524545265e1535737c751a1f6a32269711a794ab0c409294d87920546b564bd48ea4a0fe3e0fa42c75ea8a84951d1e8a9cf5caa903da69538e83f5ca6b50a1445cde44e568f8455bd030dea98ea756f01)
(block 7 16 11 0x11d11e7d09493a7b4b87b11f8e97d8ec323a023662c98a8711f6f390bfd0eb518624a875a849c94948a36387b4bb0c24e3a3cd0eb50e54392524a80ce4fe24a476264752e4f24a8991d4946393b01259fcd621c145fa28e3ac30fe8e90eb50d6476361fc7ed043f8a329e6b4bc758e7d2f836b944ba6413b29474eac347addeaa1)))))
(branch 100
(branch 83
(branch 75
(branch 127
(block 8 16 12 0x1c48a88f099172b94f3d8ad121a9a2e6b29e7b19dec388ce234bd9bcd6484f64322a115a9dec84aa6233438ad8cf6e329a4f4b590ca6d8d1a0692c69588d0c62c26ca44e82632c64c456c8466cbc5065e90d8ee617b20a4262b8b34ae66722a26259118c54c4ce7b0699091522b1911919213154795ea624f552ca632527b03161233339152b8630cc8b9e4bf73109348b9a34be204a9a5e454d28d2b92962cf623a186303c904b2719bc1183b318213558ad4c8ab8c8b8c7731999e76a3)
(block 8 16 15 0xef23b530a10df737ac0c8285abbcae23a729fc2d63aef97953063b58691137a8a590cbf872b850a8c1a4e31337c74af9865263b179b8ef0faafbd44ddeafd94a041ca34c74ae1876b12a8a9cb09978e53d4849ea464f572cbec23d472c643f62e6f0de1cb4f2591d23b17518e517cc74b9b8f502ccb29566bdc529eafd94a3c3e84769e6f3582b4de6b1ec861fa670ad379ac316a2509ee06254ad1139e936c53183e9ed869d014a8f35c4e5e1f43ea3497b0deac723212a7b3ea2e204408b33e9bc498f64c4def78e8b38a89093d2766f8ebde0ae3))
(branch 125
(block 8 16 11 0x11907d2b652f5252fd2320a91cca5ea0917aca5fa670d613ac31eb290b58c93305bd80975347ace963d6061ac9387acbc8cc15877b1eb0313b4f8f54ecdf6333bdc495c61ac7a9ec7ab16062523f0f6871ea7e9c727599fc2a64a5e8e546898c446289b44c842262e93d853a13ac324b1113d2b74143987179b963274fd273250fd8bbd6524bc4097a2259a3361325121b2c15c611a4aad4938b2c9ec661e96c53d4486cb050c590b95fea3)
(branch 55
(block 8 16 13 0x1ec71acc38cf230d22275322755a38c61a4461a74728fd476aa949179baa4ce3f52938cff0325616b8ed2e6e479863d4358f594c760609398c7461c15c6f7226405c60cc468992198c4a9172851a9354808d1f4867b54bd586c704eb0c0c594b0cae230bee38183fd8a9b1fab324a47b8c06792a3dfa7b8950928d5fa8f668555ff098a8b322a8e97d5373212928ad24e8d4987ec95099781749a432aa3f62a792323f62a8da0d7e761252b6aa23d66fd062dccb34782fa358ef51934d88acc417d8b212132f18a979011984797c5623b9bfe96a3)
(block 8 16 13 0x3da753623c479fd6615c388ff2b8fd54c7a98a50cbeff34a1caf91518b217f9ec12cff3b03fc753b03518a313e7b0c51eab3979fca98b33f85ec5c495eb2f0af5351a3c26c388f22f88c8a915115a097e5e3148990dcd46ff07b669251fc4a92540a8d7a14617cf68d7ab1c674b2825ce2e505362971722e410fb1127853523052c6a7c440be9310e63b5d2dee49ca9d3c3d4fdb6a7b1709324e67a9c94729253962e19a677f8348f287081c5cff1999c3e5904fa9917a190c388ce40c234ae24af543d4c9e50d032fa6c11f538e854cd3254388f5651d8b9170e23ca3ca197c8a9652f8c7737fd2d460f56199c8e9157e87d30dea8f07aa34234c67d548f56188d30c39686234c2795197d8f37))))
(branch 89
(branch 75
(block 7 16 13 0xef2168aa544a9df190b5568ef8c9534552b371ee23b01254b53f91d7791730c77c66523dc94a3aef1173cc948fda7a2f832b915859be6e8114f25825c5c5053612a4b519be16252fd1ca4abdc7294b22694e0ca5c2cdf4126e3d5fb17066a5480a6d13b7a53091fac32b83a9f442502373fa3c8b909949195a929628204e220440856904fa6f77ad63a25484c062a027e326761bde0ae3)
(block 8 16 12 0x5709549ca9a09bc928256cb3b8dd2c4a91d849f615d5f08fa55eafb9488ed8c7dc9dc6f706f3f909137a9a23257587d9fc24cf327cdc9b9fa7aca5ee87125af8570958496a7f0958487b4c87e9627a957d88c99c3352a3dd6aa39b857cfd938fd6199c5a95f14a1c4fafd939fc5aabe504cd182c337bae3622aa33ec82a3a0e26b19a6761bddc69f137488870fa394de695487ea4d4f3f847509222fb2b8dc3ec8f91d9bd2c19a957d9fcaf4f2821538f8adf6152fb10538905246334b27a1dee2655318a4f60a23b41495ca3dd9a42c3f3709b0e592aa492b34c2470cd3c83b548cd339bdd63342bd2c3182b2b90e21c336e6571bbec7b8ad1e5f62b48a98a4d040ca65e5d239845049652c45e964bc19152b422a6725a55c6254ad859bd468f))
(branch 81
(block 8 16 13 0x27d2a9d13ead12e0fd42939469bd8e0935ac6c97a7a4451a11a974a93d3ed7aff6281d517a1a5c504af1b09721cf545c50d2f6f2ba16ff5697c24a1e6475ef7311d7bd6cdebd6283f4ea2907ea4b493a98494a4a0bd339d485bd849dce36465ee6f56a3c2f9430f58eb0c406a7413ed0318e092986966f4787fad47fb144a6822d481b0e3af54be0cae282f520445446bd56aff31c56952619f68f8587fbd4255fe4941850a23c9a252ff2cc257ac53fa6c828a10bd19b163a2869526c2822fc557a509bd8e08d2c8ff1fe3b0ff0ee328a97d2ab524a2d4809be3aad4f88a9ee496be610598e91b101a09315050192c557a18515609bc84bed1e414c10858eab41648ca6d8a5685f15c4a612828aac662a591194551a454e2c54aad52ee3)
(block 8 16 13 0x10a6b09571881a6dea971ea8283da6ce34baa411a8f07d308fd10a5f61a6d5210111521603255ea94619e622f1507b0f70f47887d4d372580aa5c6c713a2f89d91b2fb140df1d4eab4d64d882a2a454e211a5f12e4760623b032f9c58ab524a3de3aad14f808ff0ce5f1ee2f9fe955a9251ef1d569ec7d81f64acd6391d81a6dc60dea913638c25cfa8127423a5f7aa158ab50a4ad63a3ae4a4942a64a0fb495ac772a47438c9d3791b5a99c71a5d8a03acfb8ba0a1475ad49d21ab52631c92863bd4867d2844b93609d8193c972367d9ee6762ad5869f))))
(branch 125
(branch 97
(block 8 16 12 0x43cb58539aea69f1725486f2528787dec4788f49893878444d69f23c1d4f547ae424d024e8ed12935b1522a7a9c0c27dc613e3f10b938a91529f87dec8792925291538b513aa726c4e9525a9ad3f637b8a92227aae48c98a4beaa3b5274653e3d56318a8cd4e72a78199c2e4be3d88d4786f1728f1024e8f53151aa73384e9422531937a9c3791950a3d2249c58682484496c36d5a823e162b0ed938752429d9c94cdeb94fa8c8c88ca04e393871c9c539db292528fb189b20b191fa09d97c85eb6d0de414b2416923f50550894965056295338e329107127aa7668e35a85adb453c85ea1376d10538acc2f73d8ba5ea76299e725b4908c52552207649cfa24ce267071909bd3ab3049c1642e34f91914298bf61e97)
(branch 98
(branch 83
(block 7 16 10 0x1114bc7f929b1a5c4894556a2c49e6e24254e32577f843c8516930f621c27ec67b7b89306f93a652eb324e013d3b534dcf6225153d2e6320caad0b5889eb3994c0c1ed321c51a0a6c649ed8e4eff275220de9d27a1c4cd90bfd5a46525079208e24bd720deb1d542cac6971891e8b9d45334b7fc85caa3)
(block 8 16 15 0x1724f0878284acad6a13ab9329fc82aaa4a4a792943c86da24494922714a9291119ec84909be6e9711a485ca49c13b419cae452cad908a5b95721e6939bbfd0e27b39182304e2ad01b4a91907607693b9b94beff1290adb1bfd179e92182b8d2ea31fe51438c849ca4e0e321aac141c49cae642f54e82e4b3a08f71f23282c9d25be882c7c2f8b2904a9811a5fb2a8dfe71aa8ad25e24dfe9726f397a8ff1728b0b5388ac9c4fa9782c841fc853e82a2b9a59f56b25b687f849bfce213ab55cdb4f523e8c83fe976d10b45a72b9909190f759d8e4f050e35a82fad4459f40a39089eb53eae6961fc2d56609ea30f6b53eae64f25a684668a8d06d4bacc938be40c7985f49cdcda21c358b333cdcfab52228f91f438954de4e9d242414be25ef7233034db8c46454d2671c852e24c17d26972c624e96a35abfe7a9f))
(branch 94
(block 8 16 10 0x3dc7f90b584429a4be790dead0ea3fd2a971fa1258cb95721d4632228ca34948338c8fd12b19b49bd5a8f0ad27849632e51253cb3466a8d1e1e745243551ca7d242ad21245dfa23e164a43aab5ee954baccb1871921459944291951825a3d2e23218e76972068b32bb44a64afd5690910b192128c99c25f19a5a064ec59a072f33bdc909414be32425199da5c17c4f25cb390897a3cb98c827d6c40aa4b392a8dcaa7)
(block 8 16 12 0x2b42b4763fca6b8cf69713d0e2ad518ad71a9c284ad718a4c65254784f4ca91085518854b90325ccaad53ac4718910b17194e8f5188f15a8712f4787958d0e67054cce9520aa19c90b4bd45959fdee42c50911213274aa0423e323aac52eb305cd06723945690212aad308fd466066f0950ec728c55a8d4788c9217f9da4a5faad4b96312b49a6c49c9c13c96102574d892bf4f21bd468f1da728729f490ab4568aabf4e53e8ee6e464769cab10de933890b3f45043aa45fab14aa5d660ed33ad44f5257ea5451a3c4b897123054aa74499464dcde3f53a147217fab424e4a4849d829452db0528224cf32576ae53ec1))))
(branch 135
(branch 97
(block 6 16 12 0x16d2a69723eb716eeb087a9bdc4f91e8284782a64a63e0c63ca6ce9313e2729d16d4e92d1f1f7686292643d4deeb90a98989f1628f9292907963c952a12b552a54247c4bb148fc65eee3)
(block 8 16 15 0xf724a2f9633cd6ae308ea4a7909299de6b571a6c4d89baaf552aaf9498b523f032720f75ac7662932637b5cb047983ccfa5f719531c64bd3c459738d871a5c8d9c68ba797d26102214e35686711533a2d728d1165ca844691d19de61f424b41b1bcdc6b54db145c847ab44eae6263cc3e89da987f5c94c3f8537ba3d161da2b91f47ab479876274a129815b8ebadcaa12269747b14c618f31e43b16a71347c2e52594bdd36b722a4e915468f35e85326c4795b8998d6e11e4945345bcc3c8ed33818a72c7454c168258ddb71152a1379360adc75e71317a9b29a4d7218a2a64b052823ec74a7845ae60b5324a14150ce454c960b011318a9315e850543310e3255892920244e63412024c4fa9949552fd1418a84e8a1499154fae410a935c99ab18ebcdc6c7))
(branch 130
(branch 98
(branch 75
(block 7 16 11 0xa6a82ff27a2034f9cbdc38c0df4f38953538a733ce48c89fa09419ccddef1d1664084facd3a47431d4da7ce44de3b417a94d2c29ece45a94e1869d9ec75f214f4128253a8dff270aad4d4e9b8ea5355507171bdcb8bd63a54c3fd8216b4b9b8ff046b06db41ad97c7f8e3618a6bfcf5a79c53f21)
(branch 55
(block 8 16 11 0x38c4e94ec71636390b71a8c053b1e3b39a5bd403ea4eda5351bfc283217fc54b089cd3c2ce9b415c853a4d8e23ab9173714854614628d3e9d04cc954689b1df25042ab4b29a8dff2713624a9b4f92513f1d9d91d40490a3a47682928f42547a14d3b271259e96f8e941859259d9854616e9f13951c2d86f70a33fd0e0c392a8cb34791303fae69a49d3b411661366b9bc7423d225193ac35b95b0815cacc28cb20868d7fa4c5c93a2759a245264952113b1d51dcc4ad395c89cd0456673179bc4c1399bc75222c29d95b0d4eeb)
(branch 155
(block 8 16 12 0x18649d6a9f13e27ec6318b329c5aa7c86f72560a759c959a22f3d33672eb2723a84cb043fe4ea746880c54f21d47ca1c21ca1dc4be24c7fb8cce9f5aa8c31817d4e9375892d547c88d348eb390a711f1d8b98c23c1d56a9f498476fab6c5e8603fd6a9f1ea4c5360223e3aa7b997d474b0b78e91d8a85f09e8724a8f03ead64a9f7b8870b592ce4b5847d4e4acd75a6c14e8d35893136a32266b226634788f26c26536e30ea3351a3ca8cbec7)
(block 8 16 12 0x2cc5196e24b1b4fad47fc544788f5b93b4f8b71fc4591a5848dbd56a9f2c88b33424d3e8ba358f3922a06d95c9d15a6853c6480c959a24b3d0d653a7b270459654ecd508a704999dff2b24e3d6362732571a7d6a45ca502fc6ce34fad475895bfc51b1e4e3fc4fa56c790a9d1a4ac7189cc6dea9f101b0a422664eb68636033909f5cc9e9b4111b9cc5c405ee28d397cc948f5f22e5b8c612113a7f8e8f5461253fadc5b9ec1027f80a1d66116a745c6324a2de36a350875916a718c27e423aeb64854ea34683dd1eb31258091d8b90119a917fa9c8e893bdd22b724a4053d18e54d031d1fe38b354ea1090db5175187ba3c28deac720295bfd4e8d0a72dc499ee9f40851a7dfeb5198469173fd7222ca10693f86922cf6b54fa4c5b88780849636b54fa8c5b8fe24a4c9d51e21c9f5aacc8f4b))))
(branch 97
(block 8 16 15 0x31d1b11eb30f792b8c8e885509651db7d0eb53c768628c51b1eaa03d5476f9c8b349c6c6688d42bad1e494850cd5986696ab3b18b92ce366728c549397a8f5aa8cd1eb553c85f0d61f50b1d3f3724a28ceb5b8a327395b892ba6859ae471a3f5b0b99cc4cadcae8212b5cbaf064aed649c19d1e4769ebdc6d2b25647e378329224e576b13a22dc63ac459c4a35c8a1146458a6b963c2f0e1729391b5191d7b9d78115223b1b51810b1d5195927c86a90eb95a3a7d216339464e5d68f5ce2c7ad5449a160a75b90c5399dd6b39b8f724e908e3aa8b338e36b1a7c908e3ad86724a5f66f8b8dce427d6611547a4c53a36f56391b086478b390ae5d72baf9bc9083d4ce4852723b1337a743f63a8f59837d8c2cdee466731d485c697)
(branch 99
(block 8 16 12 0x8e849d3d42f714147414cdea35081f63a1467d11d93d54de5251aa70a7a694d29685a881451b1d9c852e3b5192a8552f513a1e49d4d897080c769e8ba154225c44e028fa8552e311d2dd4217c5369644d0a24c8d98d1a8f1462f88f31a866e28c496ce9329a608ed5288f2e9844993f2722e12761a0824e9b25808a344e3a8508da4d1e45e3a0ed33a4d3e8d2fa1f4404fb414969a22f3905bdd68224cbb4b8ea848e24f415f453e363964f4d24a5c682ba94f29e89bd6731d1264754628d5228c5f4287b13e4e90a931da2832172925809418ea8cfa1ee27d1d9d8612fa8cad93a1ac4d1f8b11e459c60863fe965313ba58858dec68f49d9cdeb9)
(block 8 16 12 0x9f13ef726e44cdeb723a7691b27c1fd2e4fc769211d47a9d0b23a1223ea3e9ef71398d9399bbb6322d450cac2a67f40c743dd6a46d429f9288ebac8ec5c4f8de0fe8150c9602b313a102b54a81ee9f40ad449dfa95928b516b1d8c8a34748d1da4689f45c4fbb68607b99d3eb559cdc4fa3a0ed72a1c274953f8f22742f8fe8fbb6c29f5a81a69646d27b0a4d1a4712a4794627c92a8c5b8a0a7492bb53eeb599bd72c1))))
(branch 90
(branch 155
(branch 75
(block 8 16 12 0x1ac0b73ec75c69b11d5188735ab4408ad252ed439150df1d3eacc5192a08e9f6327559af429cca3cdc63cce34d83fcbead28727021c75df4f1437fc5d4627c09b7bab488bccca8704b33886475428159b344090b4388710ef7218872a6a1bfc56d633795b2fb8c38cfa17c29dcaff8b8ed462066f0a3278752f81d984de8d07550859b94c2874d8b30b3609f43395a14d7fd2c88c0d3e2642863af90fa50965465f498f90aeb31198989f71843d4c8cc4f564304fbe4ef4984fbe42dd458ebbdc76311a4453f0335b1476842dea9b2ccce3b4718f56299cbe1ea3d4f73ea6cb32265197e3a314445eeb30867cb8d3ec3)
(branch 81
(block 8 16 12 0x24e6910a31423b31a79c47946862b8d6e0ad6285cc74ea1e61248a90cd2c53ea7d265f2a611738a34810f91d54cf316618a8d3ed042e4e3b09e7874f99c3154240d3615a852348e966bd10a23a352b643468a5dcd5b49b154e534aa85f62c74a68c5086f38ed3c7996556c98a73838ec944687d619151725f11db187197eb64362d053e6f0c58892916609f3ec858b119e921233117285c494d6c86c57a9214644e65231642f518a10a7d4fc568218a0df4172a9c8a95b62939a197e2e09e8d95c27c3ccd24f9c56630d42811ee79ae64a87)
(block 8 16 11 0x7d30f4311a4f90a2355aa7119062b04d7274fa4c94919a791544e829b088b9460e22f3a58e52971d23a850d649ab54e11922325599274b233034f8991e6cd30c81846c74ad66a9c485254091d494b9568c523a92b8d0a9f21bdc2b91d2182cdca10c4dacd5b194381ac9356c641371311a1f35889a6c932f9650b36290cdf1d53bac136e50ebb5bcc3ad367990b37bbd6657c6f0de474b327a2063a93628532cd9aeb538b354ca990c49459cf6222cd251912184359dae3a2db2512593d9683631c659849be58a2e4b361c6d3e67)))
(branch 165
(branch 75
(block 6 16 11 0xef0ed3bcae1db5523b3d3facc0e2ad8e97a23a9b24c2b44f9c4fab362a740ad90b142b58aa7498950763f833642ad22a24c3eb949f90b16da5f046ef24266888a42c572a9d46ff)
(block 8 16 12 0x16e4f94c5189f3facc7284f09ee51ee9f62a9c1465f5b817df2c52cd3f1b0cd09351b153e22c4658a45a4c9099a242c572a8d4eff0f313a548c12e526f759885ab454cf35c8ad3cddeb3438c5029bdc9e22dde9d1471b5b8a31da7f1fe1c54646cff45ab422cda3b4fe10ea322c769ff5e49414cf34696376c56c2b91fe59b34498f605197eda093b9a8e4b1b7c84595de60d2937fb153e472763148bcf612146b72cc475365992147546a7b78930ef4c55a50a8c1dec13face363144558a53a4c1a4a60ae4dab44c62a1f44f97e42c5b68ad1fdde3d431642e553a8dfe13a930ef3facc15a3ed048ac2d0e47449cc475acd3ea311622ca7498f53ad6623a591e6024ca7217f93dca8712624c7294dfe9f51b15726f))
(branch 140
(block 8 16 11 0x77a8c4391610ec551adc758eb3b5463b5169f09b568ef314ff0cd7fab4e553827af762a04e34f872bdc2e55aa31c67295ab715b335d676a7c8f5f2be42cff339ca18242d72a356856875518c343a84569c69b5b90314572bac81929395d64f14d4ec59b35d6670ce38cfa23ae39896621456bfc8eb8d9a3fc72ae58aa35387fa8c8d9ee1c7157f99c6185ca5451a0566eb0eb1155cbb58627649458d34fae366d84718951f5722ccff0674a8f73eb8d9a430475c67d7b96327ab97fb153e6f11d0c333bb56645459c75de1ca2ce3af7166efa28ed017ecf490573e902b37bc76520ca166670c3409f4e256cbf1d19a8ebbdc615590a8c5684fb8cf60f7435192107bada7d8b3d038d16cd53828d2ac54fc55fe97)
(branch 75
(block 6 16 8 0x1671d22a95242769458eab43cd2abd017e531d4d87d5991d71b0c9493e44d215694d051a55fe9f8a8b314e14f2151bfdca1647d29c3ebbc94bd63ac5)
(block 8 16 11 0x2367f1e6242b977858dc72f1c6485ca17e3af73fa8c2854622ddeb7125569155c821422cbe6720ce44ec45ae5e67fc558a9f0b3b0a562dd5a18a56adc19d669f8d8395460bea30652c99d26a77f856e344fd351571892ab4908f992db445572ed24a8a860642f524a7ace6da48427e4f2513e555e715a6b143bd2abd23d7c8ea924551d989155996e09f56c95f22cc92a2a950958aae6c24748d851c55c725129768f38aa557a0a3275ea3ac5950adc8d9c64548d8a6a35ca7d8611d51c847aa3b3111d5c877c2e423375b459d73914e38cb32fa8e8f4fe555d61c76323a30ced472714e28451a9cae485fe4851d5ca1479893bfcf54f828dfe9f12a2e5160614fa5546f3a68ef2ab218ec558a6f)))))
(branch 140
(branch 75
(block 8 16 13 0x4dd2f1535393e2a627cbf2156bfc4a5de18162cdd2f061a56ea56ca5ee202a7045ab54ab112156b15fe4ecff1557fc8412961d8ed64a4ad4069ef7a2b34167450b171c241bd09a2af5de25253e72cd0e329d49668a315b670a7a9acd7b4502ce8a8153a021bca2b0c30cae28cdf4f17a0cb5b2f68b419bb15ef1d02f49f40612c5042b152226ec580a9dfe0b384b34166539013ea3e8214d80cbe12bd77c544748ed158a44423d671da78b30bd518bd59a3e824f44f66e8f054d1ea7b19179bb160615554d7a8f0a75eb1c9ecde02e50594796e29d7a5544dd1ee55684aa848a91d9488a964b12551ecd14d47aaa0c2d4d2a5d08f33ce62a10b8994e8f72af566ed)
(branch 80
(block 7 16 11 0x8509c90ab972b1c42828e8a6f568a6837a8dcaad928b1bdc2b4ca1b51eeb14e7ba2c2c8ba29e9640c5d0a72ca34dea39e861a14639d6a71c60eb42d0442ce66f710a74592542a04518759c82dd474142b963ac50c710a1ed46ff23b712c8a52a61668b0110a9f4a823d22eb28a8eb8d863ac6d08f32a4a5914e9f588871ec2450eeb05743a8d660a359a1c45a7d5acd)
(branch 55
(block 7 16 10 0xe333ac447572c70bd5682f8e54ab158e30445682bd08ad057ae32fa1852a1a57ac50956093b1cb411cb175eab51ea30be3947fb155a0f217d169311576b0d729f13e278950f6c5338c53b44758b096387fab52231c335d6639ac1ad7a61c7c44c938e8c34388718e5f90b150a30c1f45958b34258550ab01101979ecb245497b94fabd11d589395e8ff56cc4124be639414f53b202eb7fb1546a7)
(block 8 16 13 0xe54558238c84bbd7a10f5b62a3c72b1c7f91522a8ba08b976a7c1c6711159899d4638d8e14ac518aad4f89131cc32024062a405cabd08f359152227fcf4ce3fe9a3acff90b154e18a56dca10a9356a3c769cac722a848b976a7c8f5f038ae51622cff5388f26cc622c4285ca153645a9e0617a29d1eef1163957aad2b627c3ca3e020be7910e6953b154618b091261de4f8588a98b0b1b9f41ff5b08b3eab58a9f31c47c1ca7151a3c45546ff5e84f1468f1014f546ff6298ea71982f55a2120bcfae562a3c0d2a33fd8a1da8b5ca7c728a3ad89f5cb1c8f4b0ad27e7a4569a085338ed63ae451ab51e4548ee148ad347591d619038bd16861da5f6831515a72d16625353d17d8ad0431c9ea8a8f51c5c4793ec30729f4729e5460f78ea9b7122645467414294d145429ac405fea366a9d8b37))))
(branch 99
(block 8 16 12 0x53ce43ce4a2b7418eadc6191707e815388991712f1db1a9cd62040ea36ce63ab91253689cc75410c353c950a45c4dc9552f529a3c4083ce3ae55c89923a44cc623546a762894a4b4d14e8bae689a86fd2aa6189b5190b29955186a08c31f6d34d4e6e2504a1bf5252e2b2ce6b71d7a97c72894a75ea3d5291277a9cb25a689f668519cb4d06b72a1439472a17438110b3912993885b482e25d7ae16735b146729651273ed34a68a3506e2857a8f55967255445e72e5054a8cfa9c89f30d0af5b494cada02215ef458e842c741f64e56cc191d9394d4650626f5141aa8535bb8dfa6f)
(block 8 16 12 0x9729c9b23aa313e27d2e1f438a049f3791722f2522e45e16fd1224bbb50eb323a10e3a97d460a6c2d0ea312e4945923445d3a8751ab431891518494a0c76b6a3a2a06b73784969a9eadd32264103718ebac8bc0c4ba4c475ee45c40c752e6329a24e3a1148ec5c1271dadc94e240c0b31d48d6cdea353b1427e7a13ea94a5da494a3252977a86f0de9f0489bd4e47bac5395b29cde3d4eb47a8c7682f9da711ea857ba5e3ac3))))))))))
(branch 105
(branch 167
(branch 122
(branch 127
(block 7 16 10 0x9712ead44c6396a25d316288f5c92909794ab5fa535830933792e1e7413fdbc316832996c74638c347aa62aa21edf7b202142b9172475427fb4e2e9a54cbe9f299988c50c33aae447576ef11d47c16531b29611a7b25aa5282995d8a0a4c26682bb43851c14ad08b56ce449aa58e0fb35ab417d263591d54b1420d26c32820e2a12b541a5aed2f21)
(branch 67
(block 8 16 13 0x23d334125a4951e494f312547adf834e8b2c6e9a4c414e4f4e58627480847843379adcaa75bc944dcaad84aa9bd4f21a9be493889a968f0b362e82b9193539294b51480e2c5c98ab6d4e424e4406d74d0629ac80c954f538dc145a67279817b7ddc67b399093d324a6861a853a30d92534b598ba69b577698dca41054ed64598c5dbe034d14b5f5f3318d8075c5da4505736fa6ce44e53b319382d359bdb06504bddb45ecbb69a6ce6530b)
(branch 91
(branch 31
(block 8 16 12 0x8f91f46e9a49e630b15a5045055b5325cd254cbb6185b69b3927215a9d27281b7d044e8689d69b6985ca49391e2d7272e48a2e4836194d273290b941c9e170516a1b5214e8a125c8b172830533089d359fcb2a0aa6879cdc4797305b896f23f4da0905185a99e76f4b6525d528b32e43f8d71b08b42a6e11e6b8d93927293d06a74d12e968b348850ad5072911e4188b4dc8af3408ad14e4b49c5a8ada0d4c45a5c41916184274b9b7b951ef3348b30c35ca0c102839ba529715a5ca2c1f49e116d1308a5285ca0d14ba0c6b2f89cdee262846b1425361a3ceb1d)
(branch 143
(block 7 16 11 0x8d91b859ec2e54663a0c4e95a2e413341c7d4d0646c94d4d4e2a49d25260e0aa71589491b82a9c505324eacc4e840d042a63a5169b0542ae5466f2a6a58a923a5f5d94b54c5be370b15a3c5c8a1274b24148a252a163894bcc68c2cbe7f)
(branch 199
(block 8 16 13 0x11d42c2ee2644c532268f45825ca4237718e84b949d4f625c50a36286429d1528293725e525920a9495b42dca4a577610a72b47d9391d4a42863a9492934d64829f496853ccd64f12e2362e4eb1d121acc4d522cc3adc4531e6949a48e91b24c4c23c83828b911f1d3ab0e7258cf72822ccad9491b2c70513a54ca63b0b1654a6a6a7939bc898ad5d94e20b1d2f7298582423edc63a75217290272438ea0eb6f350882c4c8ec2eaa56cad8a782c4c4dd058e8d194c2dd25f)
(block 7 16 11 0x2969090589e0c1771b1e62ee3b4b2fdac29cde2791d1a3292524a63b6f25d4c2ec0fa9d2528525d4d4e42c2b54f5345814d166b2162ec45a530b4191c42d76428929ade64f4784285da3a85479ac18f5b41856aed1ef3129205062a42863a0d26194a151f0b2f823d0535a9c47ab6f308f1ca41a654e8e94594d4c474ad11db4aa6522a71d14dc5c6c61e83299c854a042050620d66a393c2cde23))))
(branch 55
(block 8 16 13 0x1f4b92cc12a8310b54b14b92f84ec758659a3c2391e49d2625ac32049689393c149c82052d9cd6f1e49c75465bc52e3af71534a462c748648529475eea308f5ca4d523cc0f3a097cd63dd46c956b1c8e8d16191d1327d11d89a3c31ce23251e5f6288e91d89a3cc9252c75691d24f0b1926959a5c4f64a39532404a0c963a0b949ab4c92de9c8f99391d27325b4d4e5247d2520220325a9c6c80a3b21242486d68982a7171d16623c5f18653548be37512aa2e44f6a2c5489652a36f0a3215528d17262906938e94d0e31d64c9e0aa7)
(block 7 16 11 0x5cd2e422376b618a7a996109723ed6c311e244ad53d4e52176971375293740921a5a9c20a9ba16262e42ed2e75a5e0c14ac34782854a22d028553d4e3a23ae5131938c319261cde3a5c4b31f72794a5e160991165f5d91c10303a98258c520e4f538293949e52a72528e861c74348a92b4bf2985a5f1e3f)))))
(branch 114
(branch 92
(block 8 16 12 0x11712d0ba96a1e8245c7dc2e9b21093a0745a08b2a72ff90847cdea315337a6cff08fad325a0c5d0b80af418eff90ac48f9019097517a5169a6f2027da09211019c93990d4cb689b0bea363887cb51f4134859c842db4137c7c27a28c9b5e9be3f537382726f51c848f0b34e91f8b8a5c84fab785c140791fa054e40d2623ea3206a70437988fbccbeb74188fa8c4da4c299270b126c70485664e5d30b01b54d071f51adc4996e20448addd2a73785291710b3958a9c14e72b73fc41c0cfe24c5d94c5d87e20d6e7d0b782a9c42d0228234a4dfe051946e293799bd1f1d)
(block 8 16 12 0x49492a33410f9a08fb4662ea50b7418ad0d6b70d67ca9c9e29c535d28114ec72f8f914e59c1523272323f4989c58a3145b9f5d211f19166e92e898a3c25c35a9c1ad4e9d20a3ea3d6ee95288f54ce90a74084baa4b53a92511f035e8a979b15371d17a3794e23aa71065154e810ad359395154ec78b9372de6f1213ee3c90c2eca27b274b42f407e6b9ba158a415d31d0b337a6e47c2c5392d63896b1c35874c754f37c1c5eb3130c727aa5ad64245c9ca62bd08f106c74c9314b57b012b65045dd1431d4a1ad32a14bc855a1f25ea2f3122f2d09697e82a8a7a98c7428cbe4d89b13628c972fa4e9625c875dc858aff))
(branch 126
(branch 156
(block 7 16 13 0x42c7480caa32fcdd290ef37d4d8a3a42cd3a4a55a56d295ec940dee7a58e9a9b15365bc40a84b6894bdf0aad085c5ca7c2ba49b98e22e5f51925a9b154b1d1170b4db58a5c4d174c76b224b6116dc1cde831325215392be5a20be47a9489a9d8a41441617290c59490520b2947a4482840a958b1d74b0c2aabd1bd5a119b7d55deff)
(block 8 16 13 0x12945c948b2941b6ca63b532b713056ec2f9a9861283538e951193418988c8c5648c587b0c5b43df0a49a0b65506a71d94a148c87d2948be763a2b474992c320a4654b1d94877c4e5a4a42f6377525246d29569758ea948da3ac59891705ed56620e961ca63b5308bcde3a186c914a3a5862b4c537c76530b22e22f5996c4d2e45c3e917cc955a0c746295a0c5a0c2c62b258652519237511d28ca93418eca50b6f080c9442d5aa5a091945dfe09b468c526c9e17c9b638a4dbdff2d1ee8dc94142c134692ac8f75e94918b598bcde3b4b12545c4ec75ce23a92b0c9293253b15f303))
(branch 130
(branch 116
(block 7 16 11 0x23b5b9cca454c7c47453dbe5217261a3ca8a9e731b2724e44e62f4b5c863aa447adc5996e13647d469d63901317415cd2e3a139c7d6c1a31dacdbe272d0a52a65ba9cd62dcf656c899730b3cc8588114eb9489e65f43846b0c51ae49e84a8a6dc552c3306a9a9e72913cc5c8b90b35ca756e05197d8b5b4b84697cb753c74df27)
(branch 123
(block 8 16 14 0x344a712db09e68116621d8a9d27a29c6294e5b97c20d6e628c5539bd024f53a9116e11e53d4c529453eadd6609db788b18e6b29ea64d9bd8b1d10f68853893a44b0c850ec54e98ec30858e8833cc41ce4ad94d1e1f7392969b21620c42d2a611022b17a2faa46e234282599c9529d4da3c929259c8936085f11e93548316b71d3ec41d4d46c711d3884dc76d6a9a9cde22c831068f08fdbe8208f59dae3b4b08f2cd3a037c76728fc7c2d6e233392027ddac26c4ea3e4af309eace1e4e64e0e2a92eb3990d4c9485858bbac852929b199cc2d0eb9)
(block 8 16 12 0x46d130a56196a49cb510e4a616a55bb4449c08f5494f538ea6c4e89d5391ec33791b09d538c954b0c1ed932743b142a4a516f41c9d6e0ff146a98ea3c2026f8e851c05fec76289cc7423e24ed31d548c59cca44991f5bc9d72f302ce3b7516159ce5722b7391272923e127394a44dc7d726f2022ab014a40e2b937c7d520b90e29b4ee367321a98ff0be0b38bce50114647d36275671d378b7c5d0eb908fc058b5c826cdf1d7fc8696e7)))
(branch 124
(block 7 16 11 0x1febb16e5894b12ec33a88b1fde6d112a21cfb509a215542a843e8418feb752b463a126a5043c6c93a76caef92ad4a98c35a453879d950f272b680933534a53a0fa5db0e9a0c9266435315390d347985b6a6c387ca67a28a20369a99bc8dbfc7f823ca7619bea72912e1367f5a89b24c49b1c808e297548638f4a15554a7508f37bce3ac5)
(branch 116
(block 8 16 12 0x24317243290f3a68b9a08c32e6520b9c58f380d04938c34b9e72962cb425c9132971116b93a89118e7d0fa6509b458b73e9d45d4da8558812f214b6ca7515245e728546854a5c31c8f378478de9b5c84792163cb55a2371753a342734d5c84ba449b5984d9d4c71367989137a3c514ea975489b07ebb22e5ddf48b87e8b53a058a14ea589724f4bc189713935a9ea625c49cd61ae52a7c78fce711f3590b2a71f0adc9d628fdc4ea0f72711e24e6b1fd4e521ac3f91e7d22de6b709785937a584f0967f8dc5d4b1d)
(block 8 16 10 0xb90971926f3e85cc0dce2e28540c23c5bc7d72757b85d83b46a3c54a5ab779c743ce82026e3f417394d0b09bdef4179ae64a15b2d1463fd5a26cb75cb9c1bc4dc7d8e26d1e14db4c9492c7d72f724a988a326eaaef8eaf453426de673d05721ce3fde7419685d94f1b15a22f4518296bfd2e0b92fc0d4ee70b912d54a0481d3450525a5aa6bd37bdc2ee8a7f8519bc54cb58e0a9b4a966f1370314da08bb2a6d32d47bce3ac5)))))))
(branch 146
(branch 92
(branch 122
(block 7 16 10 0x13ad10a9a8843847b0e729d68da4b28952e89794c25672c34ea8454468d06522a2a10a9508a980da4eb1d054d4ba8a834d97939143515063a23a29d6ad11768e86d4aa84959ee0d14edb6724e6c24ac23b8542c0c9cbacbb4194a941fd1e2a5862149c8f63a0b2931ee8508ed05a250642a50a39691f1772d688a380a54ba1a5490d2a4d049c961273414a8a9da553010a9d8459d94d2a0c853b05)
(block 8 16 14 0xb3ab481c04103a0af603311261578dc158617b034dc741f6bd2b9761395e95c6e4445062b45438a5036a2682bd1418ad149c89381c75361072756d1f5b8a309d93a4d8ef308f29ab71030fa47aa6d2bd8e8b1d05030b5a0d2c505e6049df55ad111e79af6074509b549510bdb9d060608fb196ea92f6971d024d5a83538c543c9e2216e831e68762c14d54da602614abca6831d82bdc1669cb9e8229c28a6206968a142eaa51e1ec7ba2d6ead282a5841a743da6d7e5041eea945e156ebd8883fadc24cb7202a7c59f44d873a6cfe4054ec50959bd4e3facc16682254254a937a752613ab724cf612b3961a3e0aeb1e6a084b5632140493d057a2a71f22f5112620d6e56c5057a9b47bce3ae5))
(branch 99
(block 8 16 11 0x9791db2be4538a70f68f23a5f1298ebe498a4ef36282f63afd56a947cad60f7afd047bcbe963f4e5a98adbe6260a1949caf92d2978a6cbe96f78ea6c428f953b0c5689cda5422b49caa2a1289511362a586a194814f39619c427461c84a2a9828bf272a7093afd261fc418ff5b5ba844989bcba522242fce6b6a97c88aa54978a18e8faa90a9a6e529792f1365f11f30a3cf656c2a4faa737ab5920be14c6b47944214a2484c2a9192a72521b65e908a0ca46494da09f4c226c45d6c47cbca2ad08e9b422cbe7d428309b43cca612cd67f5b8478be9b15b2165e8b56a854af5)
(branch 71
(branch 117
(block 8 16 12 0x50430d4b2905d61c143953a3455b110adad929050a96533d444da143635ec304eaf7a489e942b772c744645bbce3a29c2ce03053cc599272fb0837ae651a9c2b862ab53693a9d2c4b60a18682a5652142a48b368a94ad14952c145bb963b3917e4169a2a305948a2d347aca4a88933dc16a6034b258b0129a0bb4556c443169a404629a53b05a085869af515b119780f4e269035bccd2b70c5a09a2a518a7285d3e91f15182a52c537b263aa9)
(branch 137
(block 6 16 8 0x5440c93e985f34109894365c1c74ad89b2f65e27af91f256dcb11afd142e76556e821fb650bb7ac147c9cb11af85ec54f93d4264bd3eb965f61)
(block 8 16 13 0x12b2ec8792f79887ca5fa0f362a1df2152c90b0d8e2abd0b1bce2b2f064bce2b290a9628a93953a1827d324995692f0ad36953bd91c1b62a13c298f552895ec445fbe5362ed2961cc4175ee798f958ca58fdb1a8cbe2fc54b143dc3abe58aa51ca8295394b2440dee4c49cbbea63dc4ddeead2a6efbd83eaa44ddee3966210b6954e026962af5364e4b48c1b2c6c0eac5b4c0d871d0a75191d0c32914253b257647494a8434aa41fcd69ea956e47c8aa924b552ad132bf4d8c9177410a9236bb4a8bb5b4d30517e4e45dbce82326a7291ca2a7012a654e02e5538a0aa69d037c0d3a54b957e206a75dbe50e4748e93d95c6c4c593150752ec0c5291612afd0f950c750a1d481b44b729d3b3907d5392d50aed86f5)))
(branch 78
(branch 83
(block 8 16 13 0x9895a9b082a14d61f4549a2851299587d20e0a4c5051763a7137b0c618f530c80c14a214244b0cba2b480be475a2f1d34adc728e57c849c96b706b569a5ea20c0651f9f5521e50a6b0de3950ae72220dea9a08a9569a5d60352789caaa4f428f58fa0d8699103358344ca3e8f58fb0d061656e164d142a94414c34c83e541989742bea9be5eab710575b160218b410c52ec445354231541121285eb53ad82e97ef580be5ca30c3e67293a8d9287)
(branch 95
(block 7 16 12 0x11d23ae520a8ebd47a90517b11759411d7110bb1d72e041cabd38842b963a16e80be51d7a8831071d47dd74b1161a50e3ac872e8eb20b51448a0a1c94912832366bc18eb11172a1c43e5222e5e4a43ae22395f345a9dec89843c450575a26b60aeeb1122965742a6e3ea910e47498a3a714d901475f24a44c54180be494c75eb032b63e461d4cde23a4f0e29791c4755a6930d263ad051d67cb950f27)
(block 8 16 12 0x14b40c4158ac316623eb3a5bac429de3bc6898a85758215d6f7598bd52c29a028508f0323a948f9afe2c5e9299c8bd428fb52e065716a42b9c7a85ec447a4a44757b539c8c103f15d7a5342bbd367f16a2b64f4187cad5423bc7294d8a1ac509063ee1ef761885075c044c552f3628c37abdc4457a263114e56aef4da1c21c5494e521ac7f7c8899f46f04f3ea2d5a47c3794a4147b93cfa7b226474294690d26310c8ed2c7e85759fd66b7)))
(branch 141
(block 8 16 11 0x7ed9444cb3b2880bad27a9c1482c5c2c54e508a11d70110116349aaa636549c743e464a72f54388ea62f911d988b721d5f50bd58619229c858ebd5d7290b337859ca50e28c759fc87738416be759fc10d66167010b37aaed3240542870a143986935f87ecc4eb07ad36caf926275c5c2b662758ad15b537aca437845c7a8fcd6a55085a9f442ca43aed71749c754e4916245d4a05f94bd43d4d74d3d9133f8b729d46053b0e9af918675c5d122b4314a12f9fcbf1ea0f4ba17cc37c8c91d685948c33ae2ea74985e8bb52b1420341989d7170a1a687ee0c53d4c7ad36caf90fd989d6192b5192a17aca50e57)
(block 8 16 12 0x3f49e89ca4e4fad89ccf54f5f45c5956a2655a5e8bd61c445ea2e22c419175b5b94b53c743eec62f43f57a0c95aa9d5a9b22a43dfaa598822d6e3e54f631f25fb0c2d47eafd422a70398a6e3a0a95abec22c852f8f3438f33dcdaa10a92a6a181c749889c97e9550bf5ea2f52b47450a2223ebf5e86886998bd63aa90a11a31d7ace5d64ac5e8bd14ead4d8f910387bf54b311360e242b0d8a5284d9fd390286d2f962c0dfb1d14528b3d548a95ebac649a22dc2dcdaa902eda63abf508793253d19224cd31d5a8a0a625f1929b568b2d4c49a849c89b3aec62ce85959464753914f75a9d042b54efb52bd4af29))))))
(branch 125
(branch 122
(branch 144
(block 7 16 11 0x14eb92be15b9cae42bf5b63ab5fe1bc63ae5e74116a3cd3a21c9d1e74b2a6da2722c737a0a76ca0a953b0cbf9e82a4bec71cac506f618636385f72a9c24ea138afeb6f90a72a586598992aaadd7e7247c37a66562d463ae5e7050a9a9d6a07fb0d4c285863e6db5b2da754e8a71521d5336d0c3b1abf3d958ad98eb92b6b579822d4e4ba945f64e7fa655b29)
(block 8 16 12 0x2574d18e5cd04b58bf12ead4ccc452d61048d860ab90bf4cd26825ac2b572bf17e97146c7a6cb42d6562c6c5ae6724ac61d8d3a569392b6a2ab4b1d364e3dc95a5c618bf2b423dee85b1dbc2b6b64de9a504ad2cedb397e95b050afcba56d8c081bd9d6c220c5488717cdec50ad4b985378a322f1ec7adce65b29023e8252d6fa6cb616565530f3accb49585cc9c23d7279cb4df41828326a69b17f270f7a9b0e531f2c2b28c72e68212d5ca734d25a2732d5c8b925c2554a56c62c756d05fe0a5a0a1c648973f52da0a64aa85bf1b632c37ba4961a08bf17f490b37295b41938b1b46574d85895256d1192959b4b0961b18c7ad8c3217613a9e72d141649414acc952bf442f222d5161755b1fe4ca2d67a0ab65315))
(branch 127
(block 7 16 11 0x58e6f2d0bd15b49ae643052524a4be63931262c9116c71265b6c63aa5d5a126872b6c75cc544858af920a282971615ca9214ab9526832d1415c8bf318a8f929a16b6d2fb14069b988d265ec24e9b6185ae40e35349a6c1136351b1c5697a17cad62a5e42e5)
(branch 147
(block 7 16 11 0x12f18729192f92527ccb42749714ec713a24c9d5e8a72ce9ab99086394ea57cb945289487e9718ee58589779c549c94e192c54e837aa43a4dea7639391f33d10bada7a29c43afcf7a2a044394e9d0a77482166f51b14a79cb1d2214e17a62a5ca79485192ec56397d4a25656539adba4a0a9b190a32429d9c87b2166f638935f88d53d857305)
(block 8 16 12 0x96c546285865b054684aa5c2052ea57ece4222c7548a9304479294ba962a040a5d4b297ea0c4e60a10b9cca5fa9120af909bcf58a4a5fa31c9cae60af7085cac96aa60a14196a32a9728ad22263bce2a454b503f5ef290bd17ea92ecb6c69123e11e4bc54fd8583152f217ccad8745085a2ebf5a91942c2e96308f56a9495a5def297e89915b170b0a357229c479669b56c442e85d52847a9453a6d5b2925217a8f4d8c75cbce2a45c29df24562f630b347a1c8a915a088bc556228d1f1469322b0f5eae40e3217ca6dcb31))))
(branch 139
(branch 117
(block 7 16 10 0x14c24282a0d720b9a5c2c5ae16835984eb14b34388290572ae4fee70b31668720a8b858b309e8b358e51ca414e529ae414b398284eba63ab33fadc468a588d959ba9ae72a511a165162948123672c58e81873d0c59ec7637398289d2728d9ac8889d74ad4273419081c4566728535a063ac508fd044f542b1908e782ae5caa7)
(branch 121
(block 6 16 9 0x25c5b92949cc48a94918f371162b4a14ba463a6b14198a1c4f51d7291d157569ac05738ab48735aee6224c5d8968d763a0a1d8aff)
(block 8 16 13 0x11f233030456b2145b1ab682b981cc44f6964f45cadeb2272a294562c6531b1c748c820d4eb905cd4eb9a89c63a17ea12aeac91da8b15fa131afd14acc2e031313d2bf134b8a326249b1d720a6a30a65d8992631ba0a1cb791d4991d89a5d8aff22a21d1b4b4304a4ac32d82a361caa781d157208f5926229c2e66283818b34de97638e85d8be29a1c25cb1a4cbe15962c544a672fd53c0d86e71fa9684191b82a3442ec2fd9c8872d31b4b42fb5f4b6b3159889712e4de375914e9b82e6733db493d11553cdd174b16fa48bf272a79b929091949495ca0e17631050832fa956e20d2e8db0e3a28339139accb44e6b30518e1375b4538813952e988e525ad1b6e2edf390c596896b1edb7bacc7626e9)))
(branch 160
(branch 90
(branch 67
(block 8 16 11 0x1772914b798995d9391d2f31febbb6c843457a3cc315fe79aee4229abb14b5be9a2e5e761938e92f45cd3673051062e5e60faff7a9272aaff12762893d8572f32961febb859e6254b32c2c594bd69a4c487bbd7b1517a1ff3916d7ccc63614e4f17ebd1d37d0c588d364e132798f3b6bd4508a12da5f62862db572ff14985a96285e72790b94a49493ac649e6f5161729e745408bf17e1f09b268a14193d3a43c0bee73daec49e0ae55c8bb0e55c9422e479c558b6111144d3672888ae4995dcc5ff2d)
(branch 83
(block 7 16 11 0x13109db6bd446c548a9f23a6220fa2058a571ea6f8e8456c34b1723a5d71112606d52ae42849681428eb0f59b9756f1d1fd34204ad1534ae3f4d7a85091f285ee284bb95bd63b291ea4748e9a516394959748507aadc7a9f361939394add74d0de3d50a1eb1f5bc75020d2378f540a8c74add3b05)
(block 8 16 12 0x1ac2f8595ca4cb30952985cbad66a311d4148ec0d3a7f849c15729b2525990323a12b94a95ea574d8508a37aa042f9ea4ae3ab90bb8a9464b441c55322b72118b1118b1579bfdde21677bfc2c6b92f84cb142852d3dae5febb1d24e87289964b15fe27485295729b739fc22c3d6535b1ea5d97c7a9295c9fc4d894ae4bf6f9784ca0c61a4c5691620a6d41a749488b82ae43d437409111eb290fa2349b74c15725f2263a5722ece57a9febe24c418834a9328123a0da830c34193e4e252f51eb1d81a7420652136e947474b960ab93783ea4c17cf6e51eaad1d27c8ad07b61c75eb291de1a277c45d6bd2bafc44c50afcf63acf917ebd04ddeaa142834a94ad45ca4ae0f65f1032fa0c4c87b50afc418419272fbd54205f3d916590be8352b45021ec3f9ac45ab42270345afd3ab7)))
(branch 123
(branch 122
(block 7 16 11 0x18e4ccaca9a5624f2b82c7cb092e25a832744396f41a0ab95b883098a0d4a50adca992bb3ae49c949272a4bad0ab394c2c29d8e26f3924e61a1572037a9d02c52a69ba94289360a26d528b19fc16ea72e814ea23d42dc502b9a69492b68fdbc14ec3add4e0a126b912b4dd02a1061dceae615755b6a69d172172852dd4e61a96531d)
(block 8 16 11 0x40456d3651479c9c136a92e6973188b143bcfa58c9ba62576284dcbe2a4b308540a9dd62a4152f32bc444dcae854db16031d2324658a42c95a5d4b9885c662a52334512b53a3223281b8837a6cc35eb163afd16e23a53c645b895a75d7015981bece29e3e9130da2202b329c96a3a8f23a3ac4894f27b0a742f936c7628b31376708d41841c9e3e59adc459272cd0e14c5f2cca5c7d6f6f16621eb34394f5318a1072b3e95f4d91f61b1cb7a564a49ccb5d652428d8a6f18a9b8ea3d7305))
(branch 156
(branch 55
(block 8 16 13 0xbd5ca26c5232554629727f4645e862a361701758b97fb94465fe12b613fe26fd2260992aa6956e04ad877ab6ceb97fc5444d6e44c2057aeb59889a7418e9596831d03134ed65d2226758bc2057a1e7274ee0479d64738a723dd691628ff18af3182e923693a3246d1380af42178b95d347fa2618a46bace5b091374cb573052a2185b7d4e3203ad22c582c64206527998518a54c2c4da760ae9ad894a2629642eb79d74b145c8bd8cb96db1d09564844a0d3a3f44888540d44909014ea9af9628950994784d40b144b9329d5988d113598512de8953a756e254204144d29d0b0a3e169596c14408e515b53a050a1a53b1d1222dc9120a855392110ed14ea357216f5b02ca458e0b2915ca34c912a4853a7fa655af5)
(branch 53
(branch 97
(block 7 16 8 0x11d23b153f42048a89d7ea154e3ad1ec50c74b60a42caca15fa116a516e8d26e2065282a163ae909523e8d47852a0cbb4589bc548aa349594d94bf45294216ea11432940c750a2dca711e21d6e590fd53a0d3af5)
(block 8 16 13 0xfd1fa1a5caad12e415d64549b89b1410e2dcfe8116e8f7591b7fc044b897598ad15b89bfd762743f50a2351ea12b56ef516623c3fa956e094a15ea3e442bd54ab71123fcf542a5c3611d52adc528a548a5c6e2ccb71fa528a9e15eb870a55b8a514a914b8df363fc3d5fe8f21cb310a3d51e3d47aa1d3a454bb7fa5c5288f25c7e9328507f41a95eab7cab441e6c52b6a9a96c654d5b4d88f0be46b1c47aecb77a9671e7552ab8f18f5b15a3d58f537f8b6c755318a5e90e3151f5b15ab7758546aeff5cc3d47e0f5c7c2cc6cbec23d5210c77ae3dff5b89a2ca688dba60a25efd18a749fb058988d53462c15d61d329242979210a29d94db49492b8fd3494bf5ea22623d022849bca50a166eb73e0c4a66e4a55b5bd4c2349e1d3133ad1e18a9d136a913a52adc2958e8f409530eb74850a05eb291eb0542e3e3aa7))
(branch 52
(block 8 16 12 0xbd0bd75acc1cb114792e1d67fa3e02484fd454759ff0141ab4438fd3be263950575b143e51e15a8f5d89d2b56ef509b7a88aa347599b7acb5721829baa85dbbc5297a41ae51e4b45bbf44a54a08d296e35b82c745d89d0a28d5cbd5d231d8a8b11f2f92e1651e41482bac9088196bd5724144152b2d12a2528123d4afd7489b04093d1a2f47a8f62b0c568e918af982841ca49493723f2990db5ea252f5203137e8a514a226a5315028f2a454e6e18aebadca4a987a9d28118ae7adc163aa7)
(branch 61
(branch 48
(block 6 16 9 0x1d689b1411ec5758ad7fc042edfe294a13e51ef5172294c55085eae50e2175b638b9284a62844cab444d2ea547a2c5e8857491d3f423d428d0b25c8972268f50a95ea2e49714a7ca3d8ac3)
(block 8 16 11 0x8f508f531502a51064451e9118a598a68710e2275b478ff18e17d6c50aeca68b1424e84f438b90595c95c4ec7d1e2b71341b0c2956e0aa8f17a21d4ab72985090e15a5547aec7c842ca5eab7ca887142438569551ebb1f27aadf3616e8d0574395412a8d8da8c05750ca5ea6387e95d0e85618b914a18b2d50aec7f8a52f48d5ca1c12aa12b5768f11da5ab60ffc7d6e16c74597c1e6c58e8958a83fd1ebb0a57aadca628c7fa1c7a91d23ef55da3c8e8877aadf36176c52cc5d966870c53fcf55da3c08f50a34a57aadf2a21cad8a17f885d6d8e5f1ea17cffad96189a3c7f88f5b91311eff5d94d1609f1309e8723e3f4b1bd54213dd2830b95b98e5f08fbd52a22d8a25c91528c523ef54ea3d865d))
(block 8 16 13 0xbd13623ca375b14285fe5bbd4ab84aa0c62e5b1311a2951e62c56c24147a98b1d23b150f5948f52f63afd10b478a5254bd5ccb6b68b23e47dd641482bac8f8c7b6bd51a4bd137e8e78ea9c2f475ace0223e21542b77a9133ad8a07ea15422ecc50f52e92d7ea852e5f12e29495748872dd728311b17a7ee0d0a3a495bd63e8f618832334b18a284be93062a84834b90ebb458e523ef512ec520a30d460a54bc4c7ab0d1e8d14a2ddea39497bd49e9d12f7a90189bf42e447bd48fba462b9f0623f730e9adc4f1f1d5382ddeaa10c7899d6c52e620e422e496bd6c28991d17247716ff0b97fc4c5898562e5aebada2cb192b161a598e5f242877a9053d52f89a9cfe63)))))
(branch 68
(block 8 16 13 0x6f5f479c7c25c6f799653fd32172f30ff5d8b72e4aa9334579a340c73ed15e627532adbe8f325c798f3a58ff5da345394a25cff4cab6db211fe3fe5e2970b17a3fe376f98bf487a364bd1329a90aceffb98ad132265274d1374ccc45685dd344bab64e3f41926faf8974cab662ff15b1326d56cbdea0bb439873109756bfdce2e45c8b74cbd4555fe28e4e2e4c97ad3426d72bd18e49d724c49724e98dadfead79c542cdd617aebb08fda28539d3133aca58c7c4d77651871f8d8a49e62aaa975af42e5e74d1527a852b44c57f8f329aa910f2e982bb5cdb6422deb2d842dedf552aa172b779af44e8b72e42e56f1f7a9617c8bb2dc47d6eb979d364f05)
(branch 178
(branch 46
(block 8 16 13 0x979fe8dd7c978c2dcd5796d9c485ea0bb89a4f058d8eb9483d4e95db0d270b6bd6435116d07f5c962bb90d8e8b2b1d6809fa0c5b68b1e764f217a8f5202b38acdca28d1949018a818e8d56c85421ff1528b2b17d89a8b2d1ea455ff29b3888cac7ea1f290eb8282c85f50ab5eb2162831de7211cb2d1eb29243371fa39490dfc72e052e2268325c3965a8f5dd15d35b0fd9495b12b82c6eda1cb2d4542ee571ba288acbc3a5762eeb72d1fa63c74aee0b2b8996f1cb5f115bf82e60b8d1eb15c38c53cc79905728f3cc8c5c6e1c888c5c6dfe8b6b08adf488dad5fcf8b3a5693c983171b0516715c3d2e4f611619687a9e63bcf35ec54616c27fcb6be1f2047bcd5a7d88b9493bd414a7aa555a2b48f5ec568b31)
(branch 35
(block 8 16 10 0xb6be4132ad3ec447f84cab45ddb68a09756bfc7fc9eab211322c7279484a5d252d329d132ad90bd44c87aa64b909990db4fa264629274aa04b921e1332b749738d4e91349c49e36eb5ec14265ea808ef16e52bd4fa2e45c9f43cc9b5c90d130e53cd724c4a5c9ec2898757a11e93d24b9cc49486149e925ce624a41865349148e452dea31d3656c63d9dfe4356c547fa2609574a3c20ae989ae4b1bfd76584ffa596314bc2b07679387f96189d9cb1cc62b2d)
(branch 13
(block 8 16 13 0xb6be43add229d8a49efa49e9b11099aa97225c75a658a3add32112b27652394f314579a34395023cd1a07992c834ba75336d90bd444ec2a298f2275f8d862af6523d468d54878995db16421e6c517279af42ddeaaa862e1cc6820573875fe8b6bb0d364f051de7a8f52e5e634480ae42652a2dd2952bd493aaa8d1e614b277a9f69a4043eae4f30b9798b92ee5eef5ec549892f3cc79c057a34440572eb2cc8998da2889a36dae982851ae474a34173618aa5474a644c90110517a4985ae6c22e5d27d7287fb947fd2c798b30faa388c9c3bce9608614c8a147aed8b2d25a9492b74862b24e57f96f253157a84c9f5030f597c5626fd)
(block 8 16 13 0x11303fddf610d33188874c4c518d156c4602c526215b1b808a6d54142eb4cb147fa9212eff2c727aaab4e99084e98a872562b64f4d18a74a64989fe21c4cadd3a556fa15b01969f622e529640e52fd28a3ac95a74fd948a5a7452c799061a4fa974ea647f8ff18ef3468f34cab642f52522567fa272d1fe7ac852e2c2eb3fe961ead1226b31ea89a9d761222f4b268d5495a961662dd4f870c5c6dfed76193c14264a5688ff4041df2d52872a3d7b313e8f313620c8dcc54aef24e98b952a1de73a9439cf398a6c11f5559cfa554a50f34ba3516ff568991614a91a14b273ed3494bf48981b4fa690fa649274c51a61638bb18e8d11a8b7fab5eb15))))
(branch 46
(branch 97
(block 7 16 10 0x11d11f82ae4298c94754e326a6c508f21ec582bac9888f829273f58af9023d4a8382896c15760b962d6c47d4a62d342e54b058eba4a6961534b0cb42171f47a9a10b47c7e5b715d9930a7529215cc1431e564566f4d8e9153ad92f5)
(branch 83
(block 8 16 12 0xb6cc41736da8ab71d101a29ca4c44758a935288cd1472a0294c757222abf14d8ec044dd5b29b298e897a3d298a97deb6320a2b5ca20b6157c9896b57f0a5118e935288e90541ba4b095fa8b957257ca9d849895f23a8adaf0a51262a9a065863ebf2d6476528aa4deb27202a8983ab92f15321ad893c1515202fdafc4c8a905b6911202f524e80c153a1ca456c3273d69a455291295fa03317ea1c1bd52a69277a8c512ba697e0a56c12d023d4c3292d72752e3aeb)
(branch 55
(block 8 16 13 0x34423d46c51ca39c80bce2aad085a3d3215ac72764e314c77f828ab4bef505993b2720aa9358bd3fd0623b4b20aa94784298aa9202404e554a3c0997adf566832a847a8ca68bf3160aa92fbac2f480935662a5fe2cc09cd61ac3ea917a18aeb54a8d1e314969cabf1ea62a8c0b3015fadd3a8711e2a4f5162955f84a97aa311eb768895202e518e226994792712785ade62f556a4420d7e23d264644ea5305c08485cb2d242f529a39456efa5fb1898a8c8f7fc76963942465af5151b5c744b54620cb74ec164e202e511a628611a24897d0f4ac1552b9)
(branch 69
(block 7 16 11 0x41bd48e87aafe5252c94d8e2b3144c1fe260f53fde715b191d12243ca6a66b05fa5843afc4097ee6314ad31c2b5eabf35a4c344f58a8a5bfd29988e923cafaa2ff1d247dce26bb2024888f5d88088f5dbfe9625aa922b1d2447a9d6ad3584c65aa5129b0bd496a62ff3ad0689c2c359295692218ea52f8c7176877a847cb41778f96d144571e43e5ec78981ad5ac711a90aedfe2531d20c2fcc52caa5d75b)
(block 8 16 11 0x52c84629d63ae43452022b4e972cb4899223a53152bf4758eb599012436d6292d152eb295d30525a4b6b62b45da975b9094517e3964e23d772d16196d2e162de3ef5176475ce454b931462a84bb2cd0e2e4f518aeb1ea8a8f5429e47a91d087a5bd5d6b315a2e5ea4a5febb47841c1474c4c568e952c744c92d5092914251133014291f14449e3e04f3fae6972d52bd56e24448c74415f31309d62bac23c4288f48add3224494c75424051d4ebd57ed1)))))
(branch 55
(block 8 16 11 0x1caeb0b94d8b74cbd44c82c9528108f548a326a658a49c40c544caa4639726d1ea4d8b15c8f52b2d1723058a1275ca8d0b1d2023a63a484991722e63b4d7284cb94b6953bac75ea3a4f52e4305d22052a5ce042e4f9b18b9b3c9c7492a4058a5caa60a9d08f11e610ff8e85fa4e521e532697a879a3c42a4c989d2b15c91526449a3d36ad11d15af30ad8eb9d3625a2160ae723a4752f8abbc136932435bb1bcd7218b0510554c05d6bd)
(block 8 16 11 0x811d656a142b63a0b977c557a790bd274822c456a949217eeb3c86290aa116ea513a42a1d026b17e23c47afdd625440a3d7205775a3c4291eb7093ca4d644d27c1a5d4a222c51cf152270512d8090b4188f5d86d0e6d082ae52a1155cc3d4a1d23a51f82a963a4548ebcd5a1dea512a21546455de79ae4eb5e9a48090110f439013cd3711628b1c844e84bc8496c055aff7288304ecb5d3130bb3cd8aff82894e042952e23d76316021772936cb490ab45b92d394ad348e552a75ea9925214aad908adc3c688bb62c860a2944a4c552ab42e5e6bd8a85e9b458a142f6b7130c23c85c98e79528a52e502c58e95b18c5289624cc635a041ea62a645da945caf4fe06ab931462af502612525855b8890b08ea95eb1514abb5c9b65a8b))))))))
(branch 181
(branch 90
(branch 83
(block 7 16 11 0x28a262b93ae7b110eb127278883ea3426cd67114224d8a8509b2cea23e43d67b51b49be3a3ac2e527270f52ce968c8f53ac7a9d65f9bc747f4d1923262a24ee972a1c748ad8a84dbe63a4acf9193530cb1d08764834adc4c55a938eda42edf35f7aca47a8eb10e85598c9628f50e94191d0f58e8fcd7274e91d121242e78e8e95d97d7305)
(block 8 16 15 0x6b172932cc909214565e2b4b78d6718ea6c5091d12614dceb92f8285055c94c294a614b153ebbdfe22b2b1df310f74e860cb4778852ca4d731d085265925c8989313ec55deff4d9fc829ee10c4e9ad9220aeb04ccc62a759de54deac9222485fee50e996874cb6520e996c444e8c536ca4ae4552146bcd364443d6a729242e559921223310c57387b5290b1ea7d41bfd76872424a65a3cc252bb2f9ec47502837a846bd410e5f102837aa843cd0e3ccd649d061fc7b24e832fa95a220c4697ceb56adc8e8988854dc75de4a415d06c30514eaa98891109d41c9e0ab974860b144ccc44e931969494c450ade3ac37c85263aa925237d6c476b7737592939417c4860a878d87c97c1064385a1e52bb0939b88129a28502c3948ba9066f82c75eabf))
(branch 97
(branch 123
(block 6 16 9 0x10f14e14e9322d731d21f671fa25ca88b725d373a93794c75eaa117288a1626f1d26d2e119484d6c904ec1413b6fb4cf4de42c754ec5)
(branch 68
(block 6 16 8 0x17664be464a071126217c5dbfd8a11a47a95d3152b62ed724c8ff1c473ae58a4f4eb3a64e4f4485720be938db9c8dba657050bb0dac99894909964cc62a4147faee42f5)
(branch 46
(block 8 16 14 0x2626f53c745b496aed1f0b0c98a931b784ddea8f047ba63a8b859ac0e98ec556fa991512d5dd349887a9d34d9bc7616832c211f3708f419ea585d3a125a0c574c766e4b48290574cac74aeec38da684768ac511d98bd49b9535363a11f615dba62a54cb4dfc05cba69b0593a5b61b7882c9c7ac7474a23612568ed16b648498bf4274e9b08a72b6b6b164305169466b64aeda98c76a3a70e924474aec3d66f832c27c882ae5d38da6896952e98a9271eb1d22361ad8a111b5d8a12a592c50c582bac4a8bb121a9c758af904ea9e6247642f59e831662fd242f527a3fc87a764305127ad862be4f5a685293d4eb160b1da8e4482915415a210e2ecd6a722282a4d8a1724858b057590511d7ea0ad112e3254e23c4ca94a7498a15fb15f25841f34d8eda490c15ea262454f5414fa96aec8889bc2e9a82cac4869a82c75d365)
(block 7 16 10 0x45592b7d4c87c6c45450aed1e47458c545b90ea93588f131585ea22a95748fc294bf2c89d3788d070b22a829055c8a129c828a788a658a1071d23b27758a114ad10a52f91b538a74c85fa843ea62a738b15f22b31d262474fb1515b46e524c4a18eda42ee362ee43057a9110fa96cac105b0a3c82c6cfabb2426284789e97d2f3752c75d365))))
(branch 83
(branch 123
(block 6 16 11 0x1113f4959d6166c993c144a55af516e2b2a5314be2964e3d48f19231b1423d22b70eb9b8f51374f502c5b49278c8fe9a3f454a7a9bbd6523ac23d7224e2f9c58a6f0b3938b375ade0b1d)
(branch 68
(block 6 16 10 0x1367ac843d64e09b1765f24e63326b315afcbc49c43badcb111363d47a89d2a5d6b3908632cc4eba45ca4e4f05)
(branch 46
(block 8 16 12 0x97915948635ccc4958939492b318e526ea535c741f329988829cf5113d829d34d8e89ec754529a485ea98caec65f1ca4860a454fd446622eca9ca5ea8729a62d29129a6c6e7a1df3d0e59ed370a262474d7530f9a6a63514f46291d7a88eb9633035f8e54147c93d82a45522528ebd44a67b311f2568b972b152622aef26252be482882dfe8a2d31d2430595bd6cb2726294846c9c54951b0c060a119166b79e96918b199b8fca89519e8c590c14296323a4c58289d0b729a952213abf41ca63aeb)
(block 7 16 11 0x1ea32652870a5c8494c56a69b20294bac828fd0ebb9bd44aec305948f913297b947ca52f50fa3ad3a4047aa658b059092911b058a856d145cc544c64e75b94485d693c1622534629cb110eba4c743ae3a3d65729127889214de3b4b12b948eb889270e20dae55889eb949ba7ac5408fc7e87ca85eb298eda4958c5378e90bb90bd50e4044ec75d61763d4e2c593c143765))))
(branch 104
(branch 123
(block 5 16 7 0x95879d9c7aa74d72712b485ea21e4eb71214460223c7f75a4eb3)
(block 8 16 13 0x1ceb914b2911e6b15342e622530b3cdea8708f1ad76ff023e3b0b047c7616a923a474a76f59bac5b97220c2063941add4a06f4cadc7aa4c7c94d0e31d7aa5e4e20256d16bf758a11423591d2f4bb3ea5dfe3ac3ad67010b37aaed0e3d47aa3c94a6e2f66283137bfcac8a91114b159892113b297aa1c829157785ba95f24c56113a7d23abf7ac9c8e888cb423e6f1da58bf93bac584d60d6c115abd3e95b21c25cdb2115b155dbfc636510e15b1d3d48abfc98a1d1e20c203157a8f575a1c4c50ee759862c74f51ea870433785097c589bd264147aaed0f270a12a63a4a450c75eaeb5f8416a211ae9a6c74358958b0a85eb4d41d8c949211e7297aa1c829ea79882be48294ae92524b452c75225dbd507275b9748da423e5fa0b9a6c9c7388d7ac860a5341ff115ddf473c162a89))
(branch 123
(block 5 16 6 0x244d6974f493894a3c58642c582bac23c4b692b794880c1459ade42f5)
(branch 68
(block 6 16 9 0x1770b8d8b790bd40f590d2c649671598a6c2dc9e08337adc2cd024853a977ac9c485ea0b34ea4f2182bac192c55e83ea5d5a11577b14870f5988e525e42a106b47ab576ff)
(branch 46
(block 7 16 10 0x1e66b0e985890c1454cd32922a94c2dea8705fc15d256843bbc5b8ad4b93d4a131569bc37adc4860a13a69948bb85a1c4b6522fcb340856cb449c853a977ac9c858c62992912929dcd7e16e2048888f7294d0e21c6f41c2d66eb06304356a0c1c4de2a4876285eab49bb146e6b4b835b143d4a141a5c73a1c5088314e9679a3d76ff)
(block 8 16 11 0x10b20aa9894aee16f510e4788a9fc454fec798a6c1614ec86164a437d15524a498c46deeb08f5d86289f0b2ecd63cca4dbd36ff0c60c23ec550e17a5698f154d88f131416362ee42324f394a1dea0ef98c54f915a1ac5362a4461ec21054ec85313e8ad2ed7ef5939112c28f0831661550629a76434b12727758f9454870e926eef8aa6c5998b2716e2940e26b279f52e2fd3617721177291ca5dc2d0ef50c61024e9bc7793c47966633e8f53bc9396663202275ea2ce0a6f32893d6c4788f80c2c23d367f29bac3765))))))))
(branch 195
(branch 90
(branch 83
(block 7 16 12 0xf53e444ceb9ec444862a7c9273ae222a6eb0234e2b9a8bd460caf370812c5422db514f58b698e8f50a5a9c9ca995375c4454dde28449c6c54e4e817a8aa8975346dd71d1fd343a57275893ba62a18af98e8c91431d25624c4d93ea7373165353da98b09a4f98dd7deb2923a7591d44e72234b70fa0fa4b519be4e26c9098a9323a8d23a8b5c91d028cdec97ac9c7a93d27b2bafc4c948c58e93d72bad0305)
(branch 91
(block 6 16 10 0x11af50831070b93a8c829055e92710b458ff133e91d0af2741a944e8eb458f541ab43ea364184de3aeb2ce1ea81aac2d163ac9095af54c881a2d3abf1d60839bca5ea0ea7b2267f05f40a0e3aa1)
(block 8 16 12 0x4d9cb050c549b0c43e52eb18a20ab951849c8536ff0e25c8b95191f0b9a5c85371d0ff889ea26c7faec215fe9318b3d1ff6f8e88e9bd2f12f5d9391219ea6eaaff8a89b05cd2d371d0bb1d872a3ab91298da16bb29921062cf43162b5590d2d36ff739fc1ea3d5272710549c84a9a5729074ae62246c49cae0a46d2b9497c899054a5ea7faf91352c899fc1ea9b498aac74ff53978f53e43d652ad093ba62a30d27126f93ae0b2b2427c88faa449c9e0ae51721ea54dd66b459552068b4e84e973271eac3498b91c47cb05371d37826dd2c31361829b7cc7430c9b8e8bb136205871d94bd44748ea7506257290871d4dbacaebf)))
(branch 97
(branch 156
(block 8 16 11 0x11b23629d3d2364190553d56a7592371d11d7e91d0de475292fa5c948c9379321bc5f42a9c2a36d8e81d6276d46eb227b1d49a3d8af92520eb598a8a6c9c898a793a360a4bca990b94d65fa26e970fd416deab937acc4c528c729c9ba3c6391e53a36b31b1374f54f538eba4aa845a84aaa6c7e0a374ae4de4752b2168b216a32f88d216295d283010d528d74ae41ac46d765f3d88541a856e5bc0eb5527a0c5d9552537b858fd26f1d416264a6565f4b85d9ac83050a1464a04d6474a9ca5064f06291a71648534ba855d97c4744eca5062a48da8d926f53853917151298acac5455926f714163a2065f1309347cea475295dc0c29ef629d262842e5264f4e829b4446d7d7615c15cea5351c6d1ef5)
(branch 68
(block 6 16 8 0x15349be51905f4b8f947c447ca56f51537f89e91ea574949485eb1512b4788dc84b98e93d69a46d8bafcacbe2a664c9c0b9acb9e1f2109722b5fc5cacdf05)
(block 8 16 13 0x5bc2c14d4653c6d0f0a76291d7a90b74c5425ec289aec7e9611fb1d485ea2571121695ca6ce4dc4aea21c4a394a436d04ca065290838ca438c84df3d18d5dd858a4552b3f428d8a11e162574bcdd4b1d7482e50a29e4f0512a2065f11d5da3c49893214be2151ea723a53afd8af904695581c7412ac994d84e20a5aac7425d8b294084c8e3559089bc7495a5c47aed42f52564bd7660d0510a52ca460cc629652831728daec948a9cdee22c431e276f23644caf83a4983909d63ae90dd9482a3a586be0d6ff3d50f476a649d1b1274bc2c74a5f2b137749193a60b1da28f9227113d4fd09d9390f90c1407162be4f5b891327b5382c76a223214f2b23d7223cc962c148e91d6891d11d53b2429c8f95aed8af924e49c8aa0b459584b97f37173b2ad32b1159b9719ed4e3ae92368a84dd0b692d3518ebd69a5d)))
(block 8 16 13 0x39c26eb739e171d094bbe2a0a1b2ca5ea25c97972ef0f3245025cc145262a4dc799612eda652f5a68971743a506aad4c3beaa1ea1e75541cde97652aa2e9379cdbe3b2726e474a54e90520a8ea954e47485a3b375b9050a13157e82c75f222b2f25f1d778f94145b92e82c75eb1314d4a6363d48a8f923af594c6d1e49d5f1f34d17611a752ab11056d5490b14ea3b49dcc23ab2a4c2f63b11aaa0c406422ab1d7c9555bc8ebf4419390b13494b553ac55df5323a475425cc90d458b134bbfc18a613f8534c224d52c54794d539272a4bd5f89592ba6ca45394d49ca95fc75eaeb)))
(branch 97
(branch 122
(block 8 16 13 0x47c415532125a455554b65e46d1fa692d7c8b6a7416910f7185d6d432d9489691fa6c2c4853af9243052162c30b5089d8fca5073920a4bd05639058d96994cac4552d85890ae414f5f90a7b1b82848542977f85a6ca106b75a9b652bb23647c8fd460a237394c46393125aa147d66162272d46dfe16a6d1fb691432d94b24a49755b4a491fb6dc6ae143290a31295b98ea19cdc6b612962d6ca8a522a23fc639d6737105bce4ea18ec913ca6b6a125331b485c4eafd1434d2d6aa3455513a949a35b1522d50a214ba0c26888510aa918b391c9bc1f4c754972b746dc60b1d)
(block 8 16 13 0x12eff5ec54126519bca78d87d295ff0508ea56518875dace7d1768eab31f82ae4358a94985aca5361ec5f4b85dc150e262990fd4091d3f4e2454fd1771d42ce488a0a8e9754ec511d5f88eafd7a10f388a948a551910f121afcacfa5bc2cce51eb914e438909c45cce4b21535b2aa8cc844488f2e6729137847b242a751938bd9ca46c2c582bac21d725a84d94f1d629294748318b0b7e888a4220e3eb9222326c2272915cb160af70a94a9657e82a6572d1431d5a89692d52c145be5a989559cbf5a20e29d2624ad0f94bf45390a4847fc4d923fc8f5d92987cf43d87513a714989d13b3d2c85a9ec82b24486aa754d90f237554289ca9c07153d4dee4a453d4e72a917eb537c758af9))
(block 8 16 13 0x75c2c1467d1acafa5e65a2c4493852cf35197eeb2624c696b988ad4a29217f88cab74513149ad572554ff15556d534575823ef396d142752daaaf455642c58087d079a754d3ead5f31d23a23a56a4c404835ed4dfe12f1d21c5165649e52a517aa6931889319494d4c456a3e3ab90b9478ad2624e6a77d15a5357b194bbfddf1525a2463a4b4850ba5c9292e6c71d0a590bfdce2525cc7494c9c90bfde623421d2d40c9def05216a6939272f9b191d09d98be44ea1e264c443ce4f97fbf4274f39092d8584b67315043a3e1624ebb7fa669a0b72fc6c8dcc52d7c87f955a9a3485cb60a1d48dcac2161628450a14ea5d12b2730bb6a7447eb61bcadce48faee172d948a4ae4ada92142b75aca4545fa3fe9b552a22a52f1428f0bb7fa5c52539b8adcea2d4b912eff79d2c24351bac163af5)))))))))
(branch 99
(branch 95
(branch 137
(block 7 16 10 0x126a141438844a4d42c923a9b22f011278293b24e97bf612314505fa939f44dd964af92764164a4952d8b84b5431754ca0aa24b62f2f0bb1c61226ca8c164b7b23893c9422b2f9da0b41b285460b2525a829495463b1721611aad5d90b3f5275095b14e569a58a4ed05b2d04baf5)
(branch 73
(block 8 16 12 0x3e48c895b952f0917a17a6176ae462922177511631912b8aaa223e32b976825b41bac548e9552ee36174ff5106b53b15eb3b23a3952d262917c87b2873113b58c645d9252e88cb954e0e521d953a13a6f4f81d6929d608239e43957a7f3dae5da0c94287184a4a2aa2849d929da71b291c968b5a934b8e8a09fdca1ca47af8ed297412b7530c553962e518a50d8cde5d053b076316b15c6cd61f4912762b3783e951504566f4290511caf8b9829bcf69f7ac9c494858e853d7d058090514292b95f209c475095c91c8e93b0ea438aa7dea9b)
(branch 65
(block 8 16 15 0x2ecf5176e50575d83d68315afa344f9da2352d27deaa9029ce3152f71f152454a976ba57252c54c55eb532962aa4c49f131555da6f53a3f4b1711f292dec46282f515a5c8be3e43a9c9c8e91d4f88eba4428f508705368ae9fa084c84ebd4e553cc42a5f220a9f7ac7e4a474aaabe22a7cd7d1709a1a6c49e521da3d66249dd3299d892cec76c7404cac677092533137c9c4969613256cc64e6113aa187aa9c7aa1321afa5ca1a4ebbb2874af45d83fa564eb11017c91d1cb171630974a4423aad042c75fa93ac5d247517a1bd422f437a893d9c318af437694349dd2b92e8e917ae5030a4f3176ae413b2ba9dd22a5f29b4485ccac0ad93bd4d626d4f6531e49c93bd454a12e99dd6d3f63)
(block 7 16 9 0x3948b84765a9f76ae43d8239f43aa44848a74c90911e3e7b4fc9c7d888b9484c76ca3d462be47525a7ea653e9b1721da891ca7f15a76a2c25e52b2bd4be212a7938e92bee53ec978e588896c263b65084c45ca2ab098ea253663))))
(branch 125
(branch 81
(branch 143
(block 6 16 9 0x17f64e768314f6289b8584da0d599d97c414c3a088294fa697ee62e52730e161f48d05f7a8a95c8b971a0c296e62a4991d99e769f1190cd064653b30d1f17)
(branch 157
(block 8 16 11 0x569055c92d2fa7c2447c91aa919a7aac54203541bd458b355a4649f22a2447aa0c2f87141e4e4eb15c9bc4b5729885893e7d13ea90f50815ca86833992bdc2b81589c3d6be332f85711a0c6fe2b1524c4ce333791911a594d259673151ee162a9649153d6732903337858b9432562f52fc96e62c48b863378928be4f5b2aa07d7c9bd7d92d943f5272e9257b85cc96723b47ab242e64b39188fd137254cca6c6a71055c85c8ecce15f8ab3433466674785293633027d4a971d8c927c7d1724d9c45617a9b1923ca9466390e51fb298c8c92fe4f97319a662b712f84559b8f12d9392d2c59a3324e8a8ada2b274888aaf45e89fa6c648a88aaf5e7275c8bd594b1668acdee3)
(branch 185
(block 8 16 13 0x548cc8c9521631998a126f071c5cde45c08b5cbdf1e38e2e6f1bd3c1534124a48525a092908d338cebea73792517a2f4cd8b82f4ce333788acc48a9174959ac90ce45d1a4ece4c6a747b0c4a4ae334a8bd4b910566b8c1eb419290590864bd652a713171a7c3d5924a5c62c690d347aca6de57c788509cbb5733111a2864af50b99292919a2e65325b1b8c9088ac466223412b257ab258649428b6f90be49c99b111fa0f564aa53918ca6c6a7af8f50a6b90b97aa847e84a592f50b1235eae5b1a9c6685cc169ee38b97c234b91c8f5508a639456c548aca412ee5468c90a6b16c2e52e846ab4e544c854eff)
(branch 199
(branch 173
(block 6 16 9 0x79854c1509b19bc42c8b98d1e048925478be0a631258292115341179218594cdec304fc164213e90d658617262c855f064d66430b149b8882c86b317668fd252b922e25586a70c38b87b94c2dea5f)
(branch 177
(block 8 16 13 0x12729f0518a93890db52f2d4943d6924c47a90548d2652262566172d1fb298b885cb6221c76507ed05eb2992a54416b226220b21b6d7c7ea5b59b78fd0b7bd47abf6836d2b32d9492d2234310571d3eca69093ae4be153257b845cdeb9858939bc7297d4eed0660dea72b8830949bd4e332f8571ca7e83f692338597c5c892c15866f60a8418b210f39292134b347994f27b2862961539bc9794c245243782a692332fc2c2e6c311968988f5596930b9394f10ba1965a7896dbc72a0b0bb0ae47aa9c8594fb2db64225a570c68f12719864bd4fd5387f8ce163f496c44768837e93906326c6297969d4ae5f0ed415723b43254e52616f52f8525fb652932d939be5371)
(block 6 16 10 0x1291615255537c9c1fa2b5298a9be4ee311513f2d0ccbe45c76a2a2ab27829bca6c3059464ca4bea7af8a6a524444e6cb7d9889ca5b2993888a9ebe5f2c239494ce62a74bfedf43)))
(block 8 16 13 0xb93dd8c214915cc2c2e428467411eec63258602e6539fb19edc6090d8d1a33051668b9728891328d649ed4f5f0c5718e52e4a742c53853a359a3311a4195ec63258717141ad82a5725f172e3af8b930c629725f85a7c5c8fd17256c564e216cd53c11548ca61727ad95b798911dab902460a535c94f5b6190515a45d4ecd05f45d4e3cd4f56bd42a4495da66c9d0249d7ab920a2b43e532c56688ba9cad917a7ab5ea17c17cf6910cd718cd85a2d73710be0aa8d11742d1a9122e85b34663f4a70a7ab68d7ac5d06a1252335e709b19bc419213cd8a1063956943286920f593d8c41d0d720be454e5b7d0c3d462b96421cb21b28a6d865363538193295be86570ce39433dbe865313e508e55c97e16ff)))))
(branch 69
(branch 121
(block 6 16 10 0x1725097c2fb144b8c54967658c8ad0dfe17c4440fd63297fd0c4868617d8b63b79ac45ee617225a34294bec5b1b8c5098a1159da0c66a85627f)
(block 8 16 13 0xcb550ff45d7227d43390be485152538f4d894c542b539596df2d7f98c8c86f7b89f4d8b7aab217f87aab482a6c8a837e5c234bd569ac1b8cea790bfc4613948c54454de4567256e1f291fa9c83315c5c9bcce13e84d54fb259d87a94e9b05f1d25796bfc444994f8ad08d27d5a6b22aa77f88e863352124a6692d5c9fc3f95f2f642a712e3f8850fd58ce54f2903d51aad29c46162f509b2b88cdc59b2dc7dbc8b858a2ef5335fa3fc66bb6335bb1a0c45e6222ecdad8fd08582ae44bc248290b046a85730525b36c620a3371f2109cae60b17a7866c949cca494d0c49490c140fd2f29b1e3c9c93922ab98288a9f42715c87a723f94d4cb7846243451fa8acc6a62632904fae60b21b1c2d36e3))
(branch 177
(branch 65
(branch 199
(block 8 16 13 0x15b1929aa726c2b8be29e4e49c56cb59a79056cb52214e9f2464e0a74fc9c479f29130853848986a7199bc4713e57428e4728a77e85f1ee92ab466a9c664846199afd15a66c6413e7d53c9c5ea10e55c8a123225282c65eeb94784a6728f538dc9095f929250c353ce47e8f917d36cd0ff0de9953c9eca2e42a4be9b1da2e64a10a1b7aa9e524847a99afd1da12d5ccee7266c643789db351e15a550de3b1ea5c91d3ea9ad87c72834ac5ea17d3648471ade3d47ac5eb72d548cd25aff20a4ee5b5b1ff298c89f0d2ff0ffa090594c664e97)
(block 8 16 11 0x2bbfd5a15a41572f720b5b4f89f4d91719afd1f23d653271f226d329f029b6f93c85ca15f7ca53217abfd4e2302c5fa3b55361928aa97fa4c9c7a99a07c9fcfaa79392d182f94dc96ca162f546465deea91223f4fe71d7c1db192ba5c2f8993f8bd2ba6c26dfa7a8589fc548a95c9be4aa7949174a43d5623d53f252521ea66ac64a8bbf43f525a08ff0cd64d1e6f589054fc6455492892a643e6f538e9232ff4fc9eb73b))
(branch 49
(block 7 16 11 0x52494d6cd6ff14a1eb2922f5b5097c88911c79ee9b01c47f76a448bb94be395fea71922e6222535b8b9114da3c334f5588cd938938feb13581c4de6b5684b0a12f9ac49542549fd1ef311924b391ad1e2de6b1ee2e6238f4d84a64a6f1fa495eac90f976a454ec3)
(branch 97
(block 8 16 12 0x19c4690a5f1429708d3388d2327c85594a14244489194299e527137a9c6688d4290b4b83f652a71397ea0ae309cac47f0b378273177ea9cce8f0ce285521fab1119494ca46a9423562e922e9c8a23f4524aa1f52a851e0c97eca4bd0cd7e876a450a1f03f51e81948f57f890975398b8911f99d4e6b20a24a3f44ba9652e347929099548fc496532b1fa2a5eac9539ec13e6b24a8290b4f97cb293e44466a236f17b0b2f95f1e0b990b8d115bcaf87aa5c35aa4623f6732909f909fa256757ac2c7e9b)
(block 7 16 12 0x479fc2f8fe15c7f9391747927098a553793e5c90d6d3e0e2ad24e15321ada7c466b16215a66ac4de11725319a4917233294a8b29964aa5082dbe3292b351e16592a953e49c52c948486f7eca442dfa84892c159a8f0b99c9529f062c246e216c50f337b964e973d898b952524a27e4216d5cc86cb0525a33427e0ab990c2c285724ee7228552425054bca536e3))))
(branch 165
(block 7 16 9 0x27c7f82f5723f1fe9f85a6c4c62293853e9dfe3fc8f1798c1ea47ac4c53f833490bd5625f23cc6f322e5bdfe1ff5b22a45447bd5624ed427f7989f0fe4fc7caabfc8a88a92e4a1613fc972ec3ceea683)
(branch 189
(block 8 16 12 0x3cc27d170df273581fc141430f324ae7cca44264a1ac678282ba8484b2653534db8c42d4238cc61730b05cbb45c848ae4eb053794c4a892aa5426b4f91722efd1158b8529191c61efd94b8c7e8a58a8fd5084c6ca45eb38f2988bbd4508fc970b47845dfb2522a9cca44a633530de4e522082c659a712528ca3d92631024651a22b394887cd345092746c153e4547eca40daf5414e295465926b53894882a964a3f43ec561e4f8fc7fa5227c4153e1f99d4e13e6b08d4f87e6771d4d36c3)
(block 8 16 12 0x9f06f9389dc9d3ef311e1e76b2fa4ee30828284af0f057b2b26536b24a19c204fe46b360a0fe3f1faa1212c994d4dc69b033ca6be5bc538c994d7cd649c35d7f1e04892f1937a9c13f25c7919538ce8f0f533a6c24a6f4f84dc7d1e5304a5226f53915105c7b2453a4b394791108d90a4b054f82329137a9c20b8f64915496728f2224852582a7c7a6ba987c9da75046c551e4c48aa554e3f44fdc4828a747dea3d4db244f911454fd4dc3ed6c3))))))
(branch 100
(branch 113
(block 8 16 11 0x8eb34215198eb9430d4247633051658293122e2cb3192b348b92f92a962a242e51ca395433112a58c9612f3085b0d552432582852a9c8994d84d545dcc44dc95ca08d4bd5452a9c9394a4e4adaa5372556be40a75ec748ea5b058989d0afc56628eab42a6aa49515989378eaf53612f8aa5b130a9928a926e2b31089214be25b994bc754a243051371d053553218287f8ed3c90a3b0922a23297147378ec5c25811eab638c94f14d54e9f055491d2bf0521e8e89f43e0b534dc959b01)
(branch 86
(block 8 16 12 0x23a539474f08f84925d553aa0d413e8fd11d31a954e2a453ab618e4ea513e0faa953a6e4af919a45466c9cbe4048bb34a09431ae2f154b9150f9125a79ed9aa947bcc7989f25d062169710689bf44b86941c9c3cd2e479061fa6b24ef33483ca168f1fa7984331a5c3ccae3f45090eb685a8cbe6fa09412544ac7c47c20d426f519375b92858de64b6266b12d348fd2fa0c18506214792c6525159b8fda0984d68f2622a33150cbe25a5f8592d8fa8e2e012c6f4bd545ed1f17358892828f554c71323e0fa6db897d15236c7411a314798cd2831123c86f0f26334845d1a2d119178f8a9098c5cbe8d47a8d4ef5)
(branch 122
(branch 83
(block 7 16 12 0x968f519178988f22e83afa343fa2651c9c1f50611ee522ecd117989315362b5f4681f2cd28a0c3ea4c3e87d499ec49a8e4e0fa81050c754ae57eac498a3a46e2e12acd147154d889a3c4b96336a8494a375f07d508c7557eb0c61808cdea3162631fc23cda1b4fe20b3934a0c17d1e25e94916627b668930dea323a4c4f7b598c98931a7c5d1a09b389069f083186fd8ebdcfaa9)
(block 8 16 12 0x25c3190a4ba3c4983ac951e0c3858fe8f12b2f9c52e18646d2b4d08f6188f318e541c74395fa4fc950a12c8308bd0c83b88a0a1446a0eb65f51ac44b8974183d0a34bcde4fb347d9282fa8c469848e8a31f65a4708f0bea38ed3e2e1ac832147e91d46a8d86a90f33f8799fd2e1fc5ccfe1c4434b9f44bb0cbe1267f17c12e712fb0d1e49c5497c61a3c5488f46a542f8cd0ae7d3883eb950a7f41aec214a39b8518be574b87eb344f9f425a718986712a971438726e1c52e3f0cdaf94347c96a6395b88855097e720ce710ce854fb0d529b))
(block 4 16 5 0x33453d9b05082b35531b14a20d9af7))))
(branch 130
(branch 92
(branch 65
(branch 116
(block 7 16 10 0x2a4939742362a4ee4ea72722df3946880dec378bd11a435492d50ade3b170309f53e13f1d15211b1d4fc3cb19525dcb6da43d2929613a9f549772daf96f16e58452d53a6dc53f1f93d0496a2a1bcb8a7d6e10d392771f2b2516832d548b39594e6b79d2b2ade164eed)
(block 8 16 15 0x1da4b4a0c943b4f7a0d3edaa908d3f93eb70f7a9925b18e514fa9bde6f1911a404f52544f9fc2365a1f47f48adef65ac7ad051703fbd6c725af8494def32721fca6a5a6fa089d92bd64e49c4663ae505161a7424a5540b3449842d044993e557aa325b97447490a4f417992116f1d137a5c65ee57c53c9dea8dcea845b6564748e93f2516eed9d9fe1d461a34929141632fbdc469fd6e7d23c2ddee9b08b298f311b410c876dc4458a20ed93974c34129f013e8931451e9f1ca2dc49c9c92a4e9579a869a24af3126ed126c31fe3fa6c18d86a11277683dbb4fa46a7ce20f69f0505e7253794b4fc9c79a9249e4a30c61c95435f4ed9c2434f2b37b0a0a05cb198b87bd2c430a790d535729e1f48d548f593dc53e4ac27f06b9d2ca088630d365051d518e4475ca1868d7aa856f1f))
(branch 55
(branch 71
(block 7 16 12 0x464464c61431b465863a41aa04c351a9c129b6858eb74192aa42a6828ab15e630428aa44ee83197691b284b6aa4c57aa4c8e93ba088b0a38e8bd22c4fa8e4ac5c48932832518a17d531db694f137a7d4e32f711312bb58aca2a9f76b0e6f0b)
(branch 83
(block 6 16 9 0x4ac929eea91db2711a2353e7292711b39c584b428811eac351a8430e7213780a2b1b54851cec30cc651a864ee92722068224ca390851cedd228deec5)
(block 8 16 11 0x121668e425a95336e29f2164ec9dd041bd3d8a3146690a7d0c5a7dc48ea3085b0d4f0c58e9867253d9a3149ba3a475d31713b4123a8411ac34588b08d45b8c45516c34f84769ea0a44858857184fa45db7111d49c9d90eb671ba40fb410f780af52a2b69dc7471a17170fa0c3395ed0522c50fa2830b4291d61a85465f2261869d3d83eb0c1e7253ec9c3cc861e74b15b1449e96282f362aa44e90b3f8f509da5bce4e1c552a1498e304558b417f8799f460875488ff4b93a4c508a148874c9ca93eb0d3e24eed1ef1d161859418cb94928b71ef19a7c04a09197291924e93296b78e85864f4185885a751d054a163af561a848e88652d6e56e4ee913e1ee5ed044f94b8ed3d2228249e9ef549b154653)))
(branch 80
(block 7 16 11 0x47a0423ca62fbd447916f30810c3859d51e3dcc61393a9eec3116f32fcdc4989f465162149d10a8d0fe1fc528e58ea7ca622ca32f9f6824744fabf5716593d04297638ebdc14c7d2eb1da0bce4a47c23d768d2b628e9612da5d6ec71d1ca4b5eb0b8b91c0c33ae251e1ee8b30cbf0f)
(block 8 16 13 0x45cbf1f1ea8f24e117256292547bcc30c93ba4518e34da16c50a37494cbe24c9b0e96189f5197c8596e534789b19a8b1ee13ea3a58f366a3c3f371d242d1e27e4e1c692a6d9a394b70e34fb34a08719da9f8caeee61ec7a9e69f45ca985d97d274fbb47ba4e1da93a7d7741af827e3ea311e931460ed1863ea32f8a34ddc424d3e13e5f51aec314fe24cb716e9b4794e964708b5281ed3a535b83d87bdb63a851eecd4dc3c4591e26c4d926274c68f1361c5161d2e3053a167254b0ee21e68b09cbb5868f0f97e6e0fe93027dc6cdb289313ee3ada2c1fc3fa7ca22ec4fa6c7997d17411265d9d271c5c2762172db1ce4bb499e6ed238ad9f457e8230ee2f7175a0bb4459865052122a8b7989bd05db6d0ed3d8e345ba61e8d))))
(branch 98
(branch 55
(block 8 16 13 0x4754ea32d62a682f30a324e434691d45d5227c4b91eb712e22f5b5194e8d102a92fbd425d4628c8d5395315193a7d5214c79946a911d519217aa9dfe2749722a93a9c4b8c6a9899f4799c64b62e25a971eb270f54b8f593d06ca1d31d08ed054624c8ea8d2e1018ea8d532d146475d228c9379c9e9e0a793c74b091d80cb41831d49de60a7a6c9deb414f88e901a0bcc939718e9718bba454e4e23ca7a0bd6721010a39b97c53cee822a4c11372f94f39a7c75ee9106b8987b2a6530f699479010f7254f89149438a65464e4f922e7ca8c7c88b13a6ba7a4af35b831933132427ca8d4ecd)
(branch 75
(block 7 16 10 0x45a4c93a8c8ec4c3fc6307d4f97d462dc08d3ed663b171163e86b9bd0626e914e29ce20f227cfa5f14e45cc629e4b62f5b2f8f5465042de3a116b7a09418bcb626f514f2274105f27cfab77e88ba44549175bc4dd2e3)
(block 8 16 13 0x29c29d4c485fe3d51e42c48a2f1f26e7aa9cbea307b5b85f51849c748ea454f271361fe995191d133015392723b5914679d343da1e63602059c0c74fd7bd054a6104ec75e62a31353b343e53229d4a122a324b2714b0fbd88f0fa92a8c3d69689a9ecabb0cd26d3e29436902cd3d451a6c7aa1f13478931161c51e611fe47a8cc649c7ea4b530f322d3e47093a98e30c29b14f274fcdcd624ce3093bcc3fea63329d2c4f9361e690b054a473f845cdc2de3af91761f31d3087f93bcc33532a32fa845d85f5b8935387f16e27cfe470a59c8ad94e3cd9a29e4e9f9b9ac539374d91627c7b22de6335c63345b8e34fcdc3d63e4754f4b5197e9e26c9113e4a83fade2614a472f4be8b0e98788aadc89aec8e7d2563fd27a98f51ea63a5893d7c9f9ba9e821413e853ce522e9051d2e3a29d135dbd62e8d)))
(branch 116
(branch 80
(block 7 16 11 0x13f2d0a993c748b91754a34a089728e3a1e641a8d1a3d54120d3e11d49ce34fd057625c8d23a476825065af55b9f417ce58b8a922d3e0a7359174f1398e93996c5d1a9104faa43eade9e2a425cfab7a0a6c96838bf50a0eaa94ac44e4f2d29a5368afd4a91b45c9bc741531d7ee1c898839384f9075b54cb51ac3)
(block 8 16 12 0x9d13a27446aa4fb131134b552f51462ed7ac317613e3f48d61b04a7986bd5188308f20cc28d10610cde106719d42f90d2ec354a544bad657cb717aa905e93a975bd94ad89d2356e2f4f561ce454a7e8216f0f25a5186b17d6e97a7a6c13b1d0c348c9c1fcfa206720613e90d3e8328213e91038c6d0ac39c87d17ca9c4c28e36c39b828e3a7d0b8a36eda8b0c4aa3a09fa8d4c8db0dda91939bc8991d18511618156e2813e84fc9c9d91b9cd4453e4e4e5ea0866f07d3194f5197e6f7148a35521cb37283271293889d2529c9c4d2ff23a25e9e13b1d9ca6c46e6e38b0d7aa7))
(branch 113
(block 8 16 12 0x25c45d4196c4c252717eb0c43eb68f88fb0ca54a8cd16e4d91c4dc3c388a7669bc0a97ea0466c86aa4ee3e833ec944e4e24a452d464a103392724e49f61aa47294d9c87d4fa968259c47d87537bc644d842a6d7a0add065a975288ecdc294b713b69a0cb62627c908a992d54968a52a4528e45e96354a064a8f07b5491b9286f152a9a7cfa2372547a9d9b0122657d1a27e3245ca988f29d1a29d3ecd5489f26e1fc91808918b9550bb4687ea77193ea0c4dd4b01a0c7496a3a8b87f23afd1772da0c4d6e4b49ca75552420df63475418cbdc42e9210b8ed265296bf586a1)
(branch 122
(branch 80
(block 8 16 11 0x42c184da7504bc75360965f1ad1a850836689f20d0a2369fafa9c23cd6485060ff215388992c8b842a9e428da88978584f8a353d043f9264fc964ebb1021065f468494fa750de0926f3ea0445d065469a02497cdec39ca35460934e9440c3b8d365a30d3a7508342d9a28cf327c5194cfa81388a31066f0da0759b94c838ea7c27d36812421ac5197d4e1bc04f59093718e97d868d42aa48e89bc9de623e5f5192d08d3fa450614c8e91a830a38e893cb51a5f19d908f7ba937a68bb49e5a7da091d29a2527db2cac1fe5a5964e28cb2c9caa476a3419290b0bb96d04b1a271d8b85c6732d23a4b67265089cb6174113985cad86b7)
(block 7 16 11 0x1ee610fa9d4944faa44b9214e49711f909854a12f2154b0c4694a46c336ab211492893938d442be9d90a6d8646ca7c844b83d9511c4865537841a7c5469f21aa9f4518a78be53e266f8da3c45c9f41c7d52a7))
(block 5 16 7 0xcd066a266f54c6c4de962a6a654d9af71363e626e5))))))
(branch 135
(branch 113
(block 7 16 12 0x4955924b5b2ca928276b6fda0845bf42cafda0a357b1308aae5d2494509634f24b091260e2a161c6c496c64969e3161249587537eca49292584861c66a62f4ad17a9d1cb1909f5d9162b44fae44ba6e822e612c574844e62929f4a10c58ab044944592e5f94ab47492e142a59c8631ed9ab10a09828b5688b52af5fb1d049b163a22c54a4ed6116c52a6c609362a4b1d0bbc1d0626f3)
(branch 116
(block 7 16 11 0x5363a4542c5db0908a9bc8ee4c864745bbb5098fd4e764243963a2771d76a135bb1a0c2eeb62ec5dd6e9e0c596a76bb8488311d41d6c62aed72f30bb0df5b8e85e8c55dcbe12046db6b6c509b4ebf41369712ebb62c768313)
(block 8 16 13 0x17658c63ad818eb6a52fbcc318fd3cd1618cbb47866be53713115798fd2ab1d7c8215f34f232ed25a3ce3a3e683134888fbe44c64af74d8f92527c9113f5334f15fb191179c959a8312609b0a629f1937a3d7a53c9b72a4c57e4a424a6a53256685ba8292d2dca837b88f11d3aa342543389d3aa351e9329eb18b1c94506db2bb389f24a2765738ade3e8376852c7515033bb48a9bd2629876a4d3b41aa4298a11257bcc506b779ae48e8934d893446027b84054a2a536930adce5317e87d18390a776d8ec4df211589a2c4b516296b927c6f4991d5cc5d942938994c14c56e76637b91314d7642437d3c379092126fb18dd1349a3de6c5)))
(branch 140
(branch 65
(block 8 16 13 0x22301092ae59a4955a24acd319531ca638e892ab652f705569e5f22a45555b89be4e4ecb1cdc9d84fc9d63a1aeb4d27627c2e9f63ae5056ec73bb3c9454e622a741938988bece56271141b3d3677155cbb47285ec760210ab12b66313ba6a6ebd08550ca5fae323a949295e8bd17a72a9b1d84955093a268abd0b117a4fc76aa2771d4a444af68afd09f4db96823f47edd488a822835b8eb962e2f5150adaa85c6a73b8a856d549dc54c69125227d4e14e54944bda9b0ddae9)
(branch 75
(block 7 16 10 0x14e9bd044d9699bc7417aa78892f84c041f44688d3e97c8f0f247a9546ed22ea0896a963a15b9da6e60c80d4d3ba6c75fae31215e921568539bc29cbeff1278eb8c8e872c857b133e92923b0908d2e31d62898c75cb1705f14f5351bb52223a5f1023dbfc90d045ea3b094d91d04aaa54eed28a4dd0a5daf586e9)
(block 8 16 13 0x54d044ee9a9bc7449e820a551d055ae515a27e6ea587ed0511af88ea974123b093181374b18b378ed04968cda29714dd4b8ed3d095ebdc2a62e4898623e23a9b1377153a8c718e5456da186fd4554f5f08eb962e61cdc6628252e3a476e2456127d23a3968284a6c8e1097e98a8ad341cb097ed04a991722e2630d37adc74dee915a49893a5838a8c4e62a931866b01c466a75197ebe13b33a3c4891d56a8e2e29c48aa413733ce51e277398aae48ea4e2b73b1c546ad31bb42963a2829f2765be6f1d7e84d8334dd4afd2969bc75ca3f452e831d15b297b8aaaa44288d5686f4de3afd0a086f519f49ca828d8eb95d2a1)))
(branch 80
(branch 150
(branch 122
(block 8 16 13 0x1031d1134bbf4a691d94d0caca9a242b19493122769227598e9f42355a226977e89744e1617d01216bb49c7b97693a0c40851addfa973e8519731d44c5bd6e256b944c57270b135858c4cc52fa5cdf4112729682276a92b7632d2506b6f37cc94584975889bc766210bb085497eb7639491d177410235475bb1a270b11fb095242e6215b79d8e537b23961217410e22d35b7e96f2de85cdc378fd2fd6d6e97252cd047adc89c2ec2bb2e84b8299fd76b12524de631d2525f456dca97a0bf69f17226a78a6a86b16689f25c89adc7994c11a7c9fd6e4acb1d056283939591d2a6ac4235e741093976832914af95dc248b8a92e3398e805f21a5eb71d7e95f9594d29a29a9f32b39b8c74a78cadc67329a189f09f28d52750a327d520de95d36733704b4795b16e38da4474eaa32fa5e16c3)
(block 8 16 12 0x30c4a686cd27242c8587d117499d5831d7fa02e5099295e628dfa12eaa845a95e71d12752c95f21bc52a647f890d251a26c35a5d4a20c98a5c358ff41c9df27d72ab4474a9518669bc8ea8c93895668cd37c25e622f1d265cac5176272a4bce3a093a958a4741c4cab166bce125549ba9498931a0b95f21471d14a554474ea4ada5873922644d86a90c1d3d413e84b9066f61c9dfa44c3e946295764259b1d80b8ca284bd15173a840a131d0838e8a6c252ac30a923b27a291705da2d05294a9f5fa26c46a423fd334f0b92b31d418b951a722c45bc752f172024753649cb15cd05cae9))
(branch 55
(block 8 16 14 0x938f390bd445deafd46d041eb417e866bf4334fda7a26f58bac47e8ad48986282ad24ef32835f16592d35eaf92ca24e5512729a74cd1870b24f4d7a8f9058ab7637abf64b2915319ae311649c4d8a30e160d649d3c7a8f551d064e2aa8d3f448b147e89322c523f494c9d4e30c1e79b5b8fdc7a8cbef51177e83ce02bdb142f92966bf69e42d8609394d3d259389eb61cab71ca44c5ae36c37ac2c3a4086f341ae5ca282a3165a696b94d4ca5bcdeb27155898a928327153133e8e366bf4a626249dd2e51cac5085addcab930d8230ca0c4d6b0e972986752d661d347ec5e8b1d)
(branch 47
(block 8 16 13 0x505e624ead7cc9424341243454955a17325a6b94388f345e42127a0d94506ca92d6c494c228c52a5c4f9621472146a0cfa3d24245d6345569171652a96540ca59a4a4b98c353c969af5226a6893a27418587ad062e3dc6690b7ace52b94bf442cf30d630e16b7085c28f53948b29a8a14b7ada45196341dbc485417ad6d1a11ef3163478a0a15161ad2ef552c5c46021552859d5eac318af312e92835a16f561adc04d1e42d161fa8b1ca3a436b954e634bc5c7e53c85d5444d0bbdda492a9f65286a09138bdbc61a8679d6f1f1d)
(block 7 16 11 0xa9a26476374118725186184c335adc3cc61be64b5f1010c3b4c75ea2028ebd5fa4c5252c689963358e9ada171d72c5c8e98630c9290b8e8c33a8acda26d1649c7a8a5d364af91277995724f250f392986533ac750646c8da4a334719870b16e22d4a24e4e618fe3b4d049c9e3a4764a152f5619d41637ad052593bccd69f))))
(branch 98
(block 7 16 10 0xbd1465f1330126c89a023f63a0de474bea3a09f48489b1225f5cc13e7d2fa134351917132710b75e9162ec6b219f422d3a9b89ba4564fa28e2e24493949132a5022427556c4893147c5c3e88badcad89d051a1f44988f89a343c85f3ea8d4af523a4093613e84a8d4a4a490922212ad9d51a1f4bb40c75d2e3)
(branch 86
(block 8 16 13 0xff7497c3188b086632fbcc3e59a2edfe8311d7a93b8991d4a5c61fe50e532120215217cea0c4bd46c849097b01348e355d831d3e85baec44cff72a0d334f226318f626291418799ac11af33588d2fbd47a88d3586b47846bd6729137842d2ab12345e86346a6c4786371a9516226e92268acc4b687aa8c52b8e3a3a4f589d3c3ce022a482295272bf1528a7cfb410fd0a49bd625247ed3e82f5478566771542e6223a910fdb7889dbcd6ff0d23f5622b75746bd5d317)
(block 7 16 12 0x2b7131f50902bdc48ea173123e72c31170bf651fb134792719b0928294bf52a23b4d05bd8c51a6e3b0915228d4b4180b8c4f9290c32faf54622c849593b64e213277e9a476a4493841c9dfa17d1ac358876a447d0be41b0d523d4c32b652d131c6c358bf441861a35621f53ab71223b5eaa94782faf446871a3d3a23c479f5095eadc5e85e95c28cea4361aa536e9))))))))))
(branch 93
(branch 113
(branch 75
(branch 97
(block 7 16 12 0x18b1d23af92624b58a142c59088cc74e2ff0c5b1929252cd0428c95298d4223c7162c742835546929252a0b2417d6b2162c54689921f4a790c15fe474338752fb144a51d62c8496a3a7174d6c31453a3642465150b15acb48c8a562c7496c15d213d62c845396a62c75f343)
(branch 82
(block 8 16 12 0x79c748cbfc4763220c8cc04504fa5f96cec3e65a8c8bdd85ff270ff8b862bfe5222e284eb0913f3b18a4248e79bfe3a474a78508c1629d6132d11da0c664e05f9db9c94917277098ec648ca9e2c33ba09291425d0fe0667f35b061218aff8bcb48a45c77cec0af3ba0abf272be2b8fe22b616297c5f632524263a4045386d394d71d9d8aacb456cedfe4b42865b0905984c664e53c79c747987d96cec4ee832724e24e7b3e92723280cb52a0ba309fdcb45079d8e4f5f1784ac543be5b0108ea1517192527f90393d7c808cd256334522d343e9013d88ac24a71827d4a883212851ec1ee3aef0da14e6d184f62beff359fc4288eb94ef213197f8728eb099398d424b496d840ff96d84f64cc258ac9)
(branch 72
(block 6 16 10 0x2c487a1429d1a3cd331512d3f91b050d18e89f09fb5a644cb4456dff178a89c9a32d25b6182894cf44687f9c5932d0712327568c7612c5027da32d8284c51aa712982862c16c2d10c57fc5e2acd)
(block 8 16 14 0x8d25a25592e527a96889239154b48bc4e624b5d2b511a738b596ab4969058c8a0d5494a162a20423823ad4a73385aa04be43105506429f14e20c9e53c8e7bad8a0ab421ad4ad9ec56d0590a7de616b1915979cb43ce2a21496ae6f38ec8413dca23a4751ae5539050677fc5c416be7b5ab262607f9c503290e21ec7111a3899d2ac912a346531527a8c8854f64208196bbc96a327168c743249ea642356a4ed6f1d7783d91d4fd6dfec527623a74ad68248527242ff1ff3d2771d64b96127d23a1ce8cc85fe16a4cca6c22048792d4a5215adad177985098a93a77290815365a224a173c743be5a22ec989858d2a9dd5477cb64ef30675ae7a1c477a865a0e79eca47388f14241c4c76b6535292aa4a6c32d9dbfe12242c51073b22613e6b235a2f308bced464b453c851aff82921276455217fc251722f0515a46c7602cd))))
(branch 115
(block 8 16 12 0x8e02d63a7150b0c9e244be7b109778be831fe8185497ec69085f0be630cd3a57a3f388710e994857e63159dbfd0622ac3084c7686ef07d8abfc5485e9c4f24051541450cf29514a8b2c880c542de3a5ae2b630bd54c850a5f3da9c8288fb071da784958acd096c15734124a2e56a4856382c74be7f87108ccb572b308ab258a59dac6292523ab53894c2362a3156623ac5389ae769f0b284882d0e2e3351d0bd539332127a668a78eb242c89ecbd2114f1db5d8cbe05e45d0919a0caa8afc262a8b92c4b54a4951d80842a94cd8a866d7ca8915496be4b84b2466a123362a1725912b09968b516ea315162a7c84909a49d63a719d8a112f9ec542133146cedfe7f)
(branch 135
(block 6 16 9 0xf3a791d8995c89882c4ebe054bccf661b244e3350930c54879b34c3509c42859a212a125b24ae8f26282a3a08d1ee12f3a79869f)
(branch 65
(block 8 16 12 0x282ff11d648f90ae52c265b3b1ca212ef66a0a22b290bd9d8e550c74548a927623542cdbd91c5e9425885e10266cee9a1cb1d146bd38ce632186271fe3301f51aff5e8a13bc8cbfd9b3b0ef2454217a9120a7d54c4d928f05714a3f9d9218991748498c5484c75fe1caa11de58e4f3109e424e5508278cd9dc26635f24a4ee3a3bc84d6c8aa4f3b7fd5592038a163b1317ac314daa9098e8a6a83552c24eebf318abfe323a44a59255642ff4ec2a5931382a9c49d4a618c7c9c52cee9a474e92288bc4c74b0e42276ef05a9fcfa4883fd8c174f23e4fe4552a865a4045aca40bf3bb582fe3c7790980ceee71d8c823cbec317a52cec96c4e0ab7)
(block 8 16 11 0xb9276a50a092e12a1192ff0ad0a122af396b34ae25b4f7fa3c44c2863b8f3d9054781427d142b5c79ed4ab7096a35198e9418288ea82c918a5cad4be2331d0f992879d0411af3a1cb63b4fc187f08d668cc829058d9018e96e172678c92c6491a2256e11af3669ae762333b2b67b7fa7c4553e1ac8ca842c509358bd1e27c7f9428fa69272e641482c67171b0be1ee33630b53f8a52f92744cd64511a44d4223d2f4a632715b8a329b092267b0c63fca0c4cf71924b0553820b133dadc07b96a3454b24fa13284b2428e4b0508b3dac59a8f20a20ab911982b34be11996859ad44054a66b264b879da7c8f5f)))))
(branch 127
(branch 115
(block 8 16 12 0x2b62a456533b23a262a790856b9452c76832b14a42d5a10b1d3954e4b450a76a784842dca82c849ea131d0bd9085d96ba6d647490b969f632beaa87289f252a18eae6124b51da783bcaab163b211df091518e8e387054573218ed3ee612162890b96174fb1a4c3f93b183858e543d3d062e40b5a5c757247490dcc31d2dde47541859fca610f19284829098acec8485315ab09311f61263b9c6c474c64741f59a45551a098ee618ca74b53a8c62811b2150c1482ba403090b212ecacd620a5d3db154ec3)
(branch 75
(branch 150
(block 8 16 13 0x2f4b12de226bd8c84257a832264c6820ae831637991e12a5041a8d7a20caeb577a54426c6474e28c88983ed043e91d070b044ec2c31076b859c5ea1e67b23a1f682f51461029529612cd2321c4ae26452d948e474a5d047cd94beb577a84368fa1f47653cb57790b518889ea8d17aef8984c81a507115ae0c74d8ca788da0c4c862174153ca784397d6a1de3bcbf4f1deb5b9a8c278e93283e1555ad6a3be9f8316b74d8c8683a591910b418f589a2c858b1ad70b41850c2d26995891523ca0c9c2e713a0bbde6ad0be958878991d48413329b09c48e8a3a0c0490c4dea2640a388a274f2fa1c1c6da08ed3eda5f5194f2d6267d728296c3730c61f5270902d509b2dce564450b518b589e1c4994189d3ddec5)
(block 8 16 15 0x314a7090ba6168324e94853d544c98a1f42c9a51aad18a29cc546db642f50c52c7272268d7a8f32347985cec755a6df5df15095a4dde284284da56d2990a15ea56c222ef49eaa5f79c7410cbe0be2314e1eb4f0a0db6428e89ee52fdcd4622a3e456932e5908e5adb15263d474c249e8f54987d1d21d27d189fec727155b1c2cb997a0e942af4aeef41d2c22f1d7281f51546850d8e4ef55384ad54426e634a271d3d5de14f2114e4305f5aa1495a3a4c5eac327608e9617c538f52428e88e8eedee52fd2ee6a362b241a355908484fa30deaa74686899c2853d95a0cb5d6c61a9e4e30c29e961274b90bd58b0512faaa8a4263a5044be9aa0a8c41c2ca0c4e2a2c70515bb187184c75d319))
(branch 65
(block 8 16 12 0xb11ea991262f4ae1f49322aa0aa5a2b51ea334b511d84a14aea10f554898a0ae55c85ae1731464444fa45472c44f99885acb6334b56889927466774111956885ad55225b19b9dadd287127529318b893a9477c4c7e26245552431279d95d0e0a62be0c2185297aef2bd8c77dce963344263aef2aa44ec21278ea84afa3b31a5bd5923ac318c393ae42428d6888e8b2caebe8d49e835523a30e4ee9829550892887f1d2ab0514daa8a0d2e2a44e3aef0c393821c9cada97398eba632a711a45c8e425de1876b1ca253617ad06162167294ef528233612ef6491d11122f2dafa34a088d4294925a74d0672a98290915acd283392129cba4548d156861b35059cbae328f)
(branch 165
(block 8 16 12 0x394688c55a97c50a3c7287da09056887d314314b9a6ac67b5a8b5394a61739dd3c25a992caadb9d050e0a61a2a982a341ead12f91d14c72c2572a14791c29c53c244b4fe53c18a110f091de3160aa7b988f12d3f9157a85a91ec54994d6304acb4275a81c47297d6ac54f8ef07a94d1a7d4788115c5f0c9318811ea8d299fc319ed4f7319a8c5081fe424765aa14f8c53250e24c80c748e9099394c143659088a9512b6a98ea3c938adc75422425346a7e83050a515ca6222938858eb1493927485720927d116b93894d3e4852743ad48ef3)
(block 8 16 11 0xa72d25a25af5a0a3c96a1c2992906b62cb50e2b7210a8d0643050a12225062ab562cb53e4b529344898f53460a5347bcc849091322669e132c5849fdde18a4fc742369a38bbe324b423c79628f3509f44291d2a29f8d9e6d182846a3b5b173151424462b2d0fa242f35c8474d2b92b7190f33d91142b14be9f10a4b485a7a1d6a931131861f428deb054699d1e4ec8ac4c75a8219aeb61c64898f508535bad870553825a69a083165b4122e6b89a1c2865a8b83dcb5e6226758d182a345c87ab44bea149a3c8f5f)))))
(branch 92
(branch 95
(branch 73
(block 8 16 11 0x89bd449485cb5297a88d1ec8f7691d226f5c89744c4be948938864717c8531d94458b5282e508e858e2edc587111ef59d8ed1c441686769ee4e9f16a7787d0b13fc75ca1e43a9842451a7116a254ba4251a7b7a8729f44f9d42a2b53f8299fc9f93857899ec1d48e0be650d8238fe7524a595ca7d1a9c4164952382e92d2c87b4a91e268f76a8422aef3e89482bcc4864943ac6696ed1177a892d95dab13092545c1163a3aa2423aef12934bd486b54289dd052f0b5a1bd40b2755abb516ad)
(branch 137
(block 7 16 12 0x11eed11e850f61c505a1a9c2987f23c9610947bb4aea110b82857d16b5778585434108ba8493057a8979ec538a1479053d94c8887153a0cbd9163d90c3d9055391925b0550d843887b1c47f50c25da8d083478ed1db0b042ef72d47bd52a1ec3dbd41c47ad04a67f092a5af529a3d42b1047c15ea22c20e5a25b432183d8574194321cb6c2a91253e87b0da1b4962d4868d98a9dda87)
(branch 129
(block 7 16 10 0x115a0a1c768ed4683d4eda0a1cc76b13b468e53d44551a2a6c2ed4388c58c948a915aa7a0a1cc621c4f8ed263111cf2943aa4477308725f1110f297684fd8e3a39ce58cd0c15ce23b51f5491f49c8e91d3b6633b4681b0c6234634a9756223494c7c23243388c6a71ca282435aaa50e83)
(block 8 16 13 0x10574ad44756a47498a3b2d4fbb4242811227b4fc9c4688290b76b9cfe3b4f542d1eeb1ea3b552425423b47a9daa9438b108ea122a5f15287458e51da871de24e49d0f6576a354e6311f7a8769ea3b6bf3b1daafbad1a1ec7692b82a348f94d3d51b3b1da23c39c5ad063e679da1d520950f80e2631d5db1116a53c151a0634a97562eb1d2415ea25a571524a90dda3a42356af514e29eca08d6aedc6a1e860c65d0957694110e2bd2c8546833a346324a18dda8b97562ad1da46874bb6c211b3144809cce1d4ae8d1d2875aaa4394c62b88bbb47593b0c67176cc51a234ed43a9ec683))))
(branch 115
(branch 67
(block 8 16 13 0x3b48cc943f8a9768c55a85ac445abb6629324a07d428ed274f0935ab0c12b2d395523b54a1467539486394669daa31daa51525fb08cd286ed11aa58491f152528fc84842d4b650a34b6862234381d3cfa6193c761863f0e53887d2354a414e554a12282acc163e4fb7a0c929214ee0a41482d0e7a2944f8a3829f48889507d54d160ab59689daa40a2713e884c654a2232d54d3c9f2770f76acc4c59a4a446a3262c467a4a446607119289d8718ba228ccc41c56b29233257682d721a1b345ad9a30c48686cd8dd1459813cfaa951cee0aa7)
(block 8 16 11 0xc30e21253ea3a717294a1c51a4f05e16652a14446be82a247e20aa920a1e4c6892f9ec3b4ea3b4e210c5a88693088a83197584b9dacc2d68623a8cace7653338c54b496d143ac56e5a17ebf8b88827a0613d265f8e9d456442f16932f8a775c14f69f1252d5264ac9495f3160b730a684d0dd624ca1bae162d4ed40c76a4c4184093e53050a063a4b51cec9298a7283ac95daeb38852c84396631729c5382856aa75192c2d483b597ec67f))
(branch 135
(block 7 16 11 0x2cc4ec9dca5265718630f163b4f21c4464619c542ed3a438bcd6a30ce927623b3b628314e24c62b3b46bcca616a759fc96882c6dd2798f33ca1d669f05775858bad063b5860a140b148aa35e63ccc3284335d6830c866ac424d635f236819e63cd8a9f07d628589e43aa845493f157695ce23449f058cedda1dab1afa0d6620c46bcc848f21532d46bb50e8f)
(branch 65
(block 8 16 10 0x8d1da1fd4a3f1da87043a048d27869234ff411862155223a812349e24f1d234ff052828e8cd7583894b1d07d4090546bac4388d10f4b5691330c98a34e2ed27c64475ca42d1d0719482ea5616b11868d7a81d63b4342c3a8752f88d8484a97d62477691d0ea3ad4e8d11a0ce8d9caa42c6938b8c31d68f8eb9cc5c4e0a97696b7acb43d65b1f43c2e0a1c489c5d05081929ca252d120b171637b238cd395059cbac4ec46ce62a1852a39446a554f84bb6328f)
(branch 35
(block 8 16 13 0x7b4995c47424e5b3b14a59d2caeb507d10b34a55463cd6620aed3cd1a23ae50ea1c46d29a753dbb429b4f8e83d8eaed0e23d4edc5c75261da7b23a1fdda1c4ae9359cb4468f33e8f30fa1527b2ed064a0eba0c942867f29c9ddb0550849683050c210eed889651dab2d0e0a2b7059dd8410ef54ed471f0a617c7607d9daa4276678ab1682f303da4e0a0faa32191128c3da4ec224de61c4519fc3f8f61ed278759d7c7692712a3ea4c8751838d0c24e7d498ede60711ef0727127a1ba445bcca62227b0ed3da4c9283da55da8759d2d6a9f1250d33b21687518496c3194f8930a6eb09558bb4344ce1ea299a41db3b4999d53054684699aeb3944f85fafbb494a3a14cb1899463d43fac48d0752f919b9bb41c51a394eb1d49cb427cf22543c974f60a7170931853eed3ac15428f)
(block 6 16 8 0x27c3ac7e0fe871ed6618a8751a9c27ceb13f052988f79a34318b32b893bb4f30533facd3e4788d4743dbb493a425187b59c154ea1))))))
(branch 141
(branch 115
(block 7 16 10 0x49c2ca8a0630755b98ed18c24ac5c1a4e971d0a614f2981b341db092982fa2c62892b14fe5454e1db5f244cd389ae073b072ab526518429aca39d8f93159a0a353bb541206287035aafe12870710f287538909424f44a67aa94397c57cbe4ac4691dc3d0e7218c82a2f4343a9d8ac3)
(branch 95
(block 7 16 14 0x12923a7485ac7449acddf3b1df131f2098a3606f972882862c955af989a1c29e3a4748962894cf49390959c748eab5d20d12849f46c15f2912621f32524e4787d58ca69a14958c74a69f224c93a7e3ad127709aa92710e8b811e45d1b1da8ced272991d262236a33bb9893d26869308eb1526938c943ace9649c235175093e9313e8ea4e49c8bad73d43acc8e95f92c4e0af5)
(branch 135
(block 6 16 9 0x47cec82a1c21e0b1309cc4d8a31411e5362b0c6196f138ebe413e27d1e7161843a3e262d566ed18a2154a4787f598929499dc753d1598e87f59bb626ef)
(branch 165
(block 7 16 9 0x23c870f51db1929cec8e90e0a7059ddcc4388713ea19dacc1da45dea8749e0a23b091eb1764d0c3b44f9671d11e166e919af94fceee63319a3bc4fa85da28c1db25528ed66a7c669170a350c95ea8f828b30f93d48921cbeb710e499272988759849be42cd4ae92ba7d6a47)
(block 8 16 11 0x4748e96f130f514d64be58a8703b632a115a8723a82a8cbe10f410a366898acd0e494f889a53190f54394189c151f8f0ef2cd4a27d0e3d47a87aa3d3ec53bd923bc28d6e23d0eed8c862be4e9146b71466508762887749137696d545ea8f82cec534ed4f83f9ac529865f5b89f0c3a6add298c8b31662cd9a810a344dea3147aa34ce8f08f61850bd626b78280f713778870f5429ecbeb71d2146c57c893a85da9f076c4c44e83190872fc156e6513b468871667cb344682fb45422a42fa84b234450a7c8d42bd60a3e466bbc6692984a2ef564a3c8f5f)))))
(branch 148
(branch 71
(branch 135
(block 7 16 11 0x8710962a4c1da93166167053b52783758425d6c561cac475da3e50e10962bac56a1d2612cef292a78ed3aebe471068759cec2e87698aebb98ed27a76b0c285daeb388ad2a50f030c508cae18a715b9310a6166ed25a44166ef25b367628476aa4b72e61d94d29b15d631462911569e50ef3)
(block 8 16 13 0x12b250ef968537599aa1050b34549f4ae28c628eb3d682b343b243a4f5b282fa8cc340d421eaa32cc1edd6232b166a84a18ef0a3668faf558b248f5f0ad3a8ed4a8b72c70b3bdea19aef1524b54217c15d62cd152588eb9e9f4fe334a31626194396cf52af5648e93ac3b59a162d13b5d64753e32334f50a1668ed4952aeb0a13e59a7a895285d7611417a9871f1d230c9375a160a831de45430e2b5f7a8f310b61ba60a3b4a340e321664650b4a8f31e6cd10b4194379bd4bf631eb4f1e63bd61848f93cc7ca0c59bbd9a475eb3b1397a84a962f585b0e5a972325987ca4431454ac4ae5a6bef59d82561642d5a2cc4754bd50e2d70b20a58e34314d7030573f9528307125e95338849da952b82165d4c8952b8ec254961b43acdd6bf))
(branch 43
(branch 115
(block 6 16 9 0xa12f43a672852762174f5694658e06cd0a7a192b25b432f838a9c9ea065f0a2ac7032fa158ac324a668a90b5389252c8952d6c2b376bac10eb5768ed0871c56b435f8ed0bd59ceddf09)
(branch 135
(block 6 16 9 0x1de5f08b5b94c8a856c76a24c69e1dec523b310eda88ed3be9f734987f2929721c284fe5379cec8a8bf758ed3ad260ed41add872b2a218b1db98ed087b59319db45060ed4abad7f03)
(block 8 16 15 0x1150a707f77885939f50612781a574d0a142c752ef505287aa84beb741883106484418faf52fadc7c85f7ab149581a5ea83849fd2eb51ea568eb1d65f26254a1d6a42d03258ed216f530afc25414a7ad3d3b3fa85de25438a8416ae929e85bd42d5d276a1749276ef50add0619a749ea7f10b7a8c3749437997c49d0b7a91d30dd2831a231459c2c1c50660cfe121a7ab4bf437a8b1162f51a31d7482f859c250f4379db42cdea2b459e4ee9058d156af5a185f0b57ad0c2cec72779d2442447484d971b4fa19110569c5262131d59d3e76ef4b93b2c6b0c2c3448587ca1d52b57a9117585abe4a184d0d7f2d29e9d8d1029a7d25b432fa5d86b5061cb52f4f748cd14ab524f4124a42c748e8bf53d0dda2dc2d54e83050cf6ed4aafdd719)))
(branch 50
(branch 15
(block 8 16 12 0x10f4bc24466a858ae7091568eb59a1c17c8610ea32c843a658a22c871192f90e835685f0ed39cbe7f50adc0eda0baee60eb76d05661ad8623e692945ba1c2bea5335eac90b37688524f1f7ac142d5d677c6506334ad1de6184a9ec87a192c3d90e5cceb818cd61dfc429d628687598b1d0e06215873d0568b33893d0e3fa8dcea71f22ddda14ea12928516eed7a88abb63219ac50b38abb459a86214cd90bd47a92af3828a1b44ed0e22cd0620cb3166873f83b4c6a121661b14bef5097ace764254fa1bbc5a91556893d245a6b6b0bd42f9de41508ef0964ed2731a448759bce5a21477c2429d46cd14ec373a5c50e2e10649dda991ea829053d65a1fce776a55d620c7115245dea2655a5d48862a0b450eb216f559cb4254715a881ad64eed2b50ebf)
(branch 29
(block 8 16 11 0x43c75b9c3ad6614359a5442686999e813e86b351a1c146c53f8a343d0e0fc519fc1fab506b71da28d6a16e8703ea65eac90ed6891f7ac14779d71941856a1c43902951863b5d69973a9c938932f88310699758a724c4984f419752242c3d616b18ed81c9d0ebf2620c6c56181fc9c315f2315ea9304b12d7aa1f06b318ac38592730c30dda8716ef523a1ea5f61873c650f731064764e315ce8cd8e064f4a2c743463a30cd17a853b14d17cc1410e7f6887110e7f087b6acc2f8c3adb15ea47417deab10b12fb0dd24254f77cb4438315033d1dea3668c561b9e8697)
(branch 197
(block 8 16 12 0x1192fadc3d4ed5988b0c7d6d465f82a9c40c43a8c22c8792851a1cbe77dcd6e470299c56f0f061a2ce22823a52a11cb55097cfe31448ab4b343851cec84d3c50c960feeb4267a0792ca122f5197455e065187b21d66b553b9c13cc64386306321c7e18cfeb34a83f3150518662b9d4e2c2b5187051454290b24e9e4f6c2f90874294f68bb4ac85a987434a863adba4be15a8595f5297ca31412332f096e79dacc84a9e25a5163b4f73d0dde9708e884a55d643e448e55d5b5cc628eb216f53b52a1ea993b5deb30c5ab89edb6bf0310eadabe3ac75a3ac511d48ab723432e8207271f6bef50f6eb096a547c90b5f7aa1d6abf)
(block 8 16 11 0xad8d6b7119b1a9d0303f0235197cad5b882a32ed24ef520a8c82d4ab1966bad4e83061a2c9e0b33dc24c309920c9eeb538fe15a83286b32b6a18fc539fc2b50640c258639e85551d0d4e4f43b9c1d3212f9de5ac77ace4e3a4ad0b0bd50e93ace1627b09464b595b93c1477877c24c62128709684a54a7bbd6610e6b0fc779864250e4f418e916b85bd47a9d2b1087d3bccbf2da1a5c5985889543bd450ec2c50509327d7a86eca47445a164b28685a1287132508871da792583da867aeb0ed96885bd4ad206a743abf272e849ebef50f641bac12506358be25a1d6abf))))
(branch 15
(block 7 16 11 0x3ac2f421d66b575c945a9038f875ad6863cc73d0dde39c768f393a4441a94849da25ddecd0a7338792fcfe43bad669503fbad4e3b52e14e1674f76a9492b35de3b57ea10ed538b787882a9c77add06142950a14ace52e1d6ed5f92d16e4ab3417d2ef31424754eeb5ab4425c42a9d860d6a748892a3aeb2e859a5ca53ac3ae0ae75e8b716e43c3c07f2297c439ad6a50b9c7c8b377a5d9ac5)
(branch 29
(block 8 16 13 0x796292b0525a3ae0b5920a2fc50cbe9762c9c7492ab10cd92c2425e8620a53a5cbf62897778c918abf7585fbac29d0b1d7486c3453d938bf10559b04a97685f89ec150eeb6285bb44c5669744b89521ed166829dcf4376d3c2547594ec5648b729d0625ad1082a45da29d4ae919225b2720acdb0b152f391d610f1f4a834a12871e67d1e66685f99c8775a55664b44ab34f314eeb68881b344bb0c93be4f30f343bad8ab5)
(block 8 16 12 0x17d6a0f65f50adc61919b1a9c1055297c2fbbd6e4248cbb4939d70553a0c41830d16c5278eb3f8c5212b343813d8ac3143091870314362bad4ee72b649cef59882ba474ace1610559bcc4154ef90c596862cb505938c5232a58eba4096e7a7bbe86970b51da878489157c2d4c57c9da879384f14312d4e20c20c66a727b9c18c5627b0512aed17a1dd6bf05a9c56e1d6b316705538b7878eb14eb330c30d8a24b09538cd43961494634f10919833532c5288c53c81edd6a750974438c319b110eb82cf58ab57388713b769d2950fe334ceef0e71f8fe14b2722ac3b08d184a9c4c91d499274760610f62be4ed12da7a72e96197d2e00cd0aeb1430976882bad8a5d2121ec8775ad57f8b))))))
(branch 71
(branch 176
(branch 95
(block 7 16 11 0x76c5c7c9db3b1ca76876acd3e871664b5251671f9d841aa45492d85acd0ef508baa47d728a9282506172d7a858cb409523c5c9958858cb496975527d09dcb5528776c4c25e991ea82c4ca625af51eaa94184b13f0507125a640c5a099c7612a264f24b0da1d66eb)
(branch 100
(block 8 16 11 0x2a4cd31433532ef0fa6284cacd2a11b1708d5482f9e52a9912ac30f845d52c515227cfa50532b333bd42559a1f49283e91e5a9562843cf5f225e2cb259d92d12db2cbe26cd778a12829287f2362e9514b1473b8fa4af97ac2462946598669532522f5f1f48e217051258288d1f485891509762ef541bac3e824af362a1e120fa4724a4c8573eacdd610ba0c7c3ce9b250f3468a7388714aa1c50616226a78b9f5eae5)
(block 8 16 14 0xcd3bc668ef76c2442c858c52fd0532216c30e20bb418597d6211324b632ea0c217132f91ddaf51da29f4b4f42c5870b7a842497b3517519661472f1323cd0b58bd4bf631d242deac38a8bd3147798a910d179b3474b0e222c43a5411da717aa84c3a5e859414bddeb389a5c29e2262892962cd77830e22bd74862a1c75c44425064bc2cc92a9e23133eaf5ca0cd23a8421dd22c49d9a487598e52ab09a791750475cee728313b6689dcb69e336729776c647293d11aed39488bae560f2c50c52ccf2cd095628f55091c8ca0e4a226599ecaf888bcc8fbd5a28d0c36880628d68a6420d1aa17aadc44dda7596320c41a26a17ac2c4949291de62051711a47759017ab165b05)))
(branch 95
(block 7 16 9 0x11911a232cc7c8f93b6121671f495eb3b096dedda07f2a4baed59827ab14c82c51b5f2ecb5eb1322e428bdc5e3e1cb1715aed21626132c50c559a7e128710b0ea572162b9a43c97333a1c23a164b598572342551aad41889cbc3d5625495ca6eb)
(block 8 16 13 0x5044ac4ca0a2e4f62623a92d34cd3d6e6471da4c5ea0f94a91746bd61245c61c2e3e0f55ba165f58a0c66986213018e88e8f988d0e9e2168344c2c5325f22644de60334ed1aa3849f4769ea47468bb489c5de6cd238599f415b1d1671725a762ce26f31d21def550c244455a395d227ab72830b235eab12ea5c3362219ab104a91d49bae7644445e232dafa348e109a090b4edde505097495f06956c5c4eea2d129a530cd5894d29dedd64741909061af62296ba46690944bbd2f191d6545e63a4394ba838f8b716f8f16e8322a3a50a97958759eb7104aba6274116e4751a234b74bbcc7a9171d2c341c7e5b05)))
(branch 95
(block 7 16 12 0x1421ed52ed11776ac429cc649606233031deb31158c9de579d8ed276ef89c245987d5490a12a24cb35a9fe1287152215274f842cec2ce3ae962a4418cb3af8ae0c61332d4aacd0e046a9e3b012022c52ae503da9d42ed1424ac43c9d0b052e88eb949ec15120cc83125315328729a89899419ed6a11a6b0962c63b33acd3eeb)
(branch 115
(block 7 16 12 0x9694e314cd43c44618a184c7488a4365217411de186335de975080bcfa8d3a423b6376a84485d2bd5382847eeb59850b3453a3a47602eb043a9c9e4451524a8715fa1c84bec3629743352a23b09508a914aef598889f2c31032076188b343aca142c758ab51035292d4a92124b03538586436b23b4f24d036291d4142d66775c2c0d73b8eb15669f)
(block 8 16 11 0x468c51d6b35aa7c0fe3f35827d8ab50fe44cf6a12fadc758eb599153e4ed89893c46320b3b0c9e0aa705297c52bbc669d217c66d35ded15b877c9443b44728bd17ae5888b9cec2876f1fc7e3b1911a3a63f0553a0c8e91d688f96295109eba62b2b167211da42c4facdd22d6a0ba6c23443facde727828c510e56d3e53642e915b49e3aef8c85b8e9628e91e6671e6618c6c14a8ed186e91d2b15097c5096e3a5a2334596763b616591659dc25de830ed3148289f3aa1dd2127158c67f799410ed31879c4ccf2f1da338cd3ccba5777ace5a97)))))))))
(branch 81
(branch 100
(branch 83
(branch 122
(block 8 16 14 0xfeb30873f905106878fad48fa34234ce4190e474ad8bdcc5f7171e482846b962e872f8cd3ec8722e8ea34de474b511a7d9bd03370956190e136950873888337cdea65243da55f61665ad243d86f5a89166aa4af9637d89b3f8a11ed9a953293d2d5032916622e874eebe2bf8310f730876297e6e16a810be57d0e20447730cd4a90eb337c6c4a8952b5522a458ab5fa18c8720c6102ec5ca098c8ba2afb2fac48e88abee2ec34691b0632f845c9e7143b941bc37c769ea962a3c7e88b91722ee5b9d2e3a29717127be8afcc69625f554c67741163a08ad9495515a9ed7e62fb8a8235862841ed533126223b99be36ff)
(branch 113
(block 8 16 10 0x2f47dc144c4ada084688d56d04aabecde1c61315162911422d4b224a714a86f28684bfc418de11b217f9311be2efb8a93b0489bc7d9ee32ff828254deb307faa506234debd80b348a82564b0166a124545e9063a0795697c53cbe23ae73f9668613781a0c27a248aab42b93727846ab41456a2357a713788c929252bf1524a519d8474e2b52b6521150fe7b549c48ca2a8d5e9666250d3b0f90673b2f91519a312773937d8df69b)
(block 8 16 11 0x25eff84bec5e8ad5ac748d93b8ebf480a222f606618fb2026f4d8fd26efb66c942d61222e8e9be6e2cc61a12fb94843b3636112ad42457c925b55f9dcc419b19b189dc66aa19a2fafbedff151fa414474de4e8289bd1ec54884ec14438de1426f4eb1586f7081a6d3a2559a16a668c34ec9e0a808fd1fb3925426ca2b51310a281a75372556893cf51d121475fe1f7034ea6c2792a0a29d3c84abfc9d3db0c4c64a0b29d3fc1953a21d4cde05993a7493bfdf68762be48a87f9085ecc4549fd8a3ec11ac52ec5503848b311a454fd1fa46c251d389154744e9ff3b3cb15222629d17a90bfc8e87f1226f4e85ec74264cf217fb1536e5)))
(branch 71
(branch 97
(block 5 16 7 0x7cb14308469d4849c4528cd3a8fd2169723ecd18a6d62f5)
(branch 55
(block 8 16 13 0x1065f0ff8a8a923e5d12a837aab40bef53ad2621c1a6daa9118ebadb1412d34d3c62c7d0b7a8858952ebd5d6b308cc059a1633b7fb8c465ca2bef38a8728254d2ad8ab8dfe395d6115808c517a4d72a6c508bd62a4414280aa58aeb8e88326c2c461254ce164953cab41655a4aacdeb4102ba76f308faa5cb1d4d91f06910b1d54b15d6174b9869202ad15a9bb6c7c17d5a937a83ce9a466525723a3ac2569af554c7c12b1980b8d9b2513625ccd719820a248a1448a5d7a18af53ac2559ae359c24a58bd2f69cab62a0a22cd0e851c715848728ad8ab8dfe10ead22a572c31f1662362ae366824a5e5f08e42ec69b0831aab44d89b2a483b0acdeafb)
(branch 48
(block 8 16 14 0x8cb3462d6c628c5add7c3d536316b6234a520602970b36687eacdea831262b4c523a14a7f1c481188cd2c2f533aa423b1b2b8ad49cdc1c6cd9da12425f22b4174f3589fdeb5f238b11c63cca959b347e952ad41c942a55a628a52b4c57585f31454a921e68222b490bb29a190b1a506ad096404832b87f42c8eb37a862c2466c0441bfdc7170b18acae7183dcbef5212cd508a560823bd4849fa4a45891fb0c95eaa522a58612cd5988a9d418d377b2a55afb)
(block 7 16 11 0x12b15232394e233502b10f3256e63cd36c51c63ce9e3dd0e0e28a99a8312a972bacc16329319192f84db940665f7188d2f537159884ec94e524a2f50e85046a6dc7158485ec95153e48ab8d9a22b0b1ca17b4917b318ab8dfe58c7f8cdaa8cc3fd7a2c59a58c17ee6cd929c48a85ec55829505741909162cd38866ac6574aacc47dca3f59a39582a11fa106e3153390665d8aab46efb))))
(branch 79
(block 7 16 12 0xc37c8872b837d350b7f97c3fcbe3e49d1f27fad47fbeca23fc7a8ff7dad50ead08cc147fa2acd4a88a92ab56291d0cd37c543ed4a4059a5156b8c8e99a1c41d7059ea5407f23a5485a0dea106f58ead492892d7deacda990b57e3620b1920b4f0fb8c87fafcedc6b3)
(branch 75
(branch 113
(block 7 16 10 0x4152108d5689548895314ad4d846c5533411e6988c5253311131d4d94a11241294cd23a23b539b846c758affc3862bfc9dc74315ff05a7ad4285ca20c4a9fc808754997d4a3cc4ed6701668456633b0ce454b98ccbf437fc5c1a49b5a8c50754a8ccce075a9a6c509315aa0cae19a8316639542629c49e066a54aeb318ab53f89512a910e280acc6299a2343640462c769e1c43ce5a955aa6cdf09)
(block 8 16 12 0xeab3166f70424ea95668a0c555af3143b888bc2ec2216b318743a482fb0d4f1031428316b432fc5e6e40c26cdea792dab883b1c2e82f5109094c2cdec34d83cd9a255094d95c7ac2c668cd4a85a9644d06f4da55eaa99fd66810fe30e8608b931b7dce960d317a195d0b568c31214c96ae516a60dea11ab50a9b6d2cff732164748eb969e1cb5157e2f436282c686087a5cc56aad41854cc1aa73150cae454f985ad45693161d6a474256530b61bd4908c38e8b512985b0dea4242c8eab572b1536ff))
(block 8 16 11 0x3343f481b95629b17a13b7da0d9a22b2913b1f2627f8ff5e88aa0e52574dab45e8bd488b515b156692508a9cab4454fb23b258caf44555a4aad536e3216948bd408858bd719ec095454aa3d1857a814dacc948831bd0975895274448b541abe415f6e3528289292ba6c8a83b1f6955283b255096690149447515449094aad536e3739fc9b8f5568ad4186298c56ca4be54c1c6527f5987d8fb278548f98f886cd37ab4b7892ca63eb37385a94b3150945f06570fb6281be02c513afb4d9fdfe87)))))
(branch 94
(branch 115
(branch 63
(block 8 16 12 0x3ac7ea43650d1908ef92882b3474a4a9b7191c5c9319284694c9da8a8368825da2832129bbd88d2524edc683085668e31ba76b924a505d249490c25729b23925262ef04b3ea9c3294ed15ac748e9524c4a91058fd6c4853b4310b4294c42a0cba4852564d030878b9daa923b9438d4e24b1d4d8909f65eb18d12132117221e0725b289b2e44db8c4d8494969b71830842d8cd24b5c84db8c4f9327622eb9a0aa48e494a4cec84a422a73192d94849728f8b998925b2d04bb011da529d63fc3fe02eb1c6455a2cd53890bfc8f8949c71d74d04a99317193113171cee03254d85491c3a4865308554a9c8287592a6c3448e4151f5390511f4ec953651090a62a77292120a8507172c5d5204e96537253b4ea6513d4e92524a4960a8520a748ff9ea76fa1d3413b43a682394e38bd5d3db1a0d7339)
(branch 55
(branch 83
(block 7 16 11 0x4948caa40fd32c66761f72182b348c9218292f2cb0392c045c8974d82dedb21b28809255cc8497232a9bdb947784968ad1bd9cab512f4684ca0c7fa36627491b1658610f1b13b7f9724551d2ccc40868121e760473b8d93b41c7c2e43b676872191d414aae954ce45a48a8eb92d048fc16021257ea32870eb5ba327d2022156e041a0a1e32b9728e51198abfd5a5d)
(branch 113
(block 7 16 9 0x27283262ad13910638cee322452acd2721f501429de414669059ccee32b9121a785d7dbfca29194959a2032529f1d8192123a92c0c4063315239255a89d14f989d2711552ca4438907930fd4769e4ed1d929d6729b)
(block 8 16 12 0x84bbc8a83be2a814a8ef19a7dc6572531722b5fa21c7db3468a047dae6328315a7490c74842ced721197f87e8e331282e994ced061ff3b092ceca0d2d1998ae42333952e5ae94d82dd734b0754d8b7103395cced662330110a5b8913ee32b911d8182e633313fea617275cc466beec683141466627d9415691d54dd29b16e7582971da0a0536b3b795c2e529a985c9c45cace76274096b9a599b4f4e5364eca984044b42ae676b30b92029d102b39d9254a6a69b09d9d643ae50608f4f3ed36a9bd93b14b5c8859dacc082dc4e243a0d72a91724e53a27482ae44b5021c572a93345ca53392a850572a9334ce9bb694f46c8d9055c84097243439154e5673b172668b907290d72a94548e1615cb95012ed4e331f)))
(block 8 16 12 0x8aab4530cd19b0b10530aa572832724e616b30ad2b89095c3ecaf0b4d90b216832b42188b424fb2ba6d0e050cb2434395c14c8621c57418bd4eff1c638d0610c3b50226cf63fccf0b4b856ca48a90c76919968813fe2b0b4381c496430872124b10e42529258dea68314b4d90e2872910e4e6535f259ec808ff283012e87b57e726353bbc245664587eab420d22b34b8194ae21a72830a903a90ce22943963eed54ce506b910b217293284869f0b038bb4eb395cacc21a3e24a8f9956615c0eaa95cc7d06ad438749c656a2c75838a341c5666572a1c8e898cec82a7450c9646676b9105276e55ca1c40972eb388a1bac66840955d6332720e2b9a788d7592c46884a65668732a0d4e4f)))
(branch 90
(block 8 16 12 0x2d7f88a9c48166bbc618837f840b3441bfdde971fe3fcfe085cc4cb1910b7f9f4463bc41860c663a3be62b771890a22466720c2b725de72d1317188582fa5edb217fb95d29b1d6222cd798939262052eef0b723aef2066e16f0571bccfa474336168707f328ef40a5c3eaaa4b5d20868138ddeb741b44af812a81669366f77842d021fd0b9cbbd0e1da8e83789e753366e650fe10f1977a052eb32bec38ff4d83a60b5f7588b1a21a4e2951de8d668712229b0e98295475882bfe3215dd269162688ff38ce2cd23227438bae22455ff554191912ef71a2eb03e9bea630f538cbbc778d11df19848b32427d3460b7b8e88126226e3a11d71a6e327120647552103098c881b8c1ed5265989f4276121bc2a4df1b75882c6c1c51b217fba5caa7)
(branch 125
(block 8 16 13 0x32890d8d060b1d9642e52fc2c5c9ca9d8b9085206795cb94be152e537bdc1549d9366707d9293c8abfeca2222a52758e4a8aae48abfd5a4240e25d1949e0a27d214504c5439e4be2148726c495eeb2cecdeb922a26cb292f594bec590bfdcaa719a19b0545cde39493bccbe18a5f14a1366f2bab6520ae8326c72a9c5994e6f4081272172b1485a0c29f4da1a169b15a4548a83cb16425f72a9dfe970ae2e445866572630b2e82b033677197e9418a8cdc612e1bc67297b91922b0b2ca2360acd08ab8e5aff11925b1fa7a46aa11196ba44554a47043d06522334126e62206ed5c9157fdc421e820aca921d724b5fe08a95e5aff12554a2b31c787eca48acc5190ff588fd456ca3914e15a1e77635688a98c57e769b24a498b18aaa5e64641bd0e5048ea923e8cd3c8c9e656443ac7418ba5f3124a97c248abfdca8f)
(branch 130
(branch 75
(block 6 16 10 0x314e90d174c745b99a2cc7ba6cde344a742c7b88c79a4cbf3718a1367f29dd2ff10b5053611da24ed4e29c799fd66810de1fc9dc756685880a9cd11877d3366e8f)
(branch 55
(branch 71
(block 7 16 13 0x1ca276822a4272c59dc9426c65ee12d015391727280a9dfe232711dab35959a692324e62e25ae366a347290a1cb4f548f78c8d11a3717e885282a9798b31521c68d8c9c49d1d280cb49113948848ce479d2c7a0fb370a27154b17131d1224e5d2c3)
(block 8 16 13 0x1364757223ab971b141fdd28b880a3eb913a2825f5cb15ee871522c69194aca496be19a8b9a35922e68cec629a3654688307d2758a0fa7f59bac90875dc6be123391ee2448321a1c489197294c8ab9a096323f4f071d3eb638d1facc5c7b9c638e3638c74cdeb78f2aa3dc47dd27be2c8ab8ca64048d9c717203252c659b44733b8eadc24e8109eca232cd24aeb188629a42a64a2e4fe2e4e930d0462c841d35f759728105cceceb5991774a0e7219a3f47974d3c628ad98b4174ce48f8b90e29d62bde3a0e23ac3eaf71d40ba49ca42584e254c58673413dae5ca13b4b1c64393b3b0863ae369d91d0b9236eba088dbae763db987494c409ec204e23ad4b298e94190ea6a912524b1d9dbde02a7))
(branch 65
(block 8 16 12 0xe96888a9371d71874c2c749c67b0f24390d7238c258bab93fadc2874f7f91f01551a651994c3a42a4d24051a651985d0e93893b719a44e4319a0fa1f4e2695c93a4b3f8eb09b3293946d7c1d63ad1a6514175a06be3317213a8d3889c1c5722ccca1951a8727a9ca08ed668e38b88bb8c3495f33a9dfe04742c74728e58ed3c7ecec668528e6775f2590b10b2e99c2a69e66a34152429fc42a9ce230757859a44e276e91d272c7d0e8f)
(block 8 16 12 0x62bac3cda2cd0be3a5ca3ac8dba67223ce50eba0bcc8f5f0c546d6e3a41c5d27d19ad14788f1652fbfd2107f97dca1f53d2c629363ac871367197d6e27b4f23b6518c8b99c758eb3a4c58e8eb7293c406ca1f4c53291d50dc65f5392d3351f3711e215ca0e57fa9c7fa3c478ff2e8f30a75cb950a0f35987f174beb70b972a9c79a3c7a1fa58a78e372a9c2154b314e55382167d5cb950e5f0873fca61caa72fa2a0b97294c475ca5f42a3e6e3ac47a2a2831742ae44796ef3042c5d1e5bc748e79))))
(branch 140
(branch 75
(block 8 16 12 0xf2c58ed3c5989156bb48e85fa2bdc2968a0c5b8ba63a31462a825f0ad474be57e8ae9282a2bbc1be3ae59b99426c832b837b154e29ee629c4054f0977bfc0ea831caa77483e872df5d2a711da99dab33784d9d5fe14eff42c26eb62cdee2154e08759bdca7b98a749d4dde810857291d3954e475ee3dd53037cbeb73b1783aba4286814a98aa70a9dce3af714fa984abb54e1bc3a8953792dee2fa688b92c5bea6244974f14e40484bdc66a9ea6230b14254f3b598f71fe3963b4b0e5539ef5302b9d5d2779ef7329e53987039ba168f)
(branch 65
(block 8 16 12 0x6585bbc409721d2811dab9218b93a45cbb4ae24e9ca45c63a43a5a26513148936e311711fa0c05ca76ae4be42c85a04e377adca98b98ba52554196a6ef08eae426cae439949e474811dab937b969e4743953681136e311d7282aa05dab922aff9c87d3fc13dca1f5255691f2cd028709e3963e2e566852ea9c8e955278e5173255489dbf48ebbd9a38c748e92b88c74cec7490915dca8710b118e915d0e1558fbb480b8e777b23876c543b62a282fd3bc5862aed48d8c859c701141988a7848a0cc50943b94ba3b51722e3b4cd14e394df1d11d8c4754a2c449563612b7537687ec75c73b1c6ff9c92d2732519b5526e23f171730ba091d216870b93aa4a57a9b969e8f)
(block 8 16 10 0x14522ea097d1b272425deff06538d8a3bc77a047287d26e6f8ed04394df094dadc728e57b88abfe723bc77bfc21dca1fa58e91c6ff1ca39672315ee5f9b8e31c71d1fe38dee5f102178713391dad87d3ddc64337a9c5389319a7fa9e72424a714eef1ca282e5a789b3367233a58e511d72d3c7491d72ce4f79b89cbbc8ebdc3a4aa475ca7b97c4265e514a0b963ac13788191d0f7269f6829b1decd1de7294d1df458ec248e8f)))
(block 7 16 11 0xad1119ca54ed186e914a3b466c46721a2ef18668ba63a24cc30578ed3c748b779c5e6e65296476864bd2a1ded1419092027d10190ba5360954d95c07995e129b4a9fc4747574876b3497c252aef59a047b8d14067650c259fc37a875bb193b314cd26cf70376687d4d9fd663454f297179b9173b4c385a3c88a2e057809452767f2fd3d8a0838b91711db290709c195c4d89b439fdd24744d90e49c25deff))))))
(branch 98
(branch 125
(branch 79
(block 7 16 11 0x3d48aa42ff0534be7d9087d30e4af90717a9c64b438a434d7f84e53ac10fa4b54d3ac8573052066192d4ddfe12b2522b4d14b54cb573110b69f4486e63b4983fa95190a690a5f4ddff2171a5c4dce312affa087d14ce303e97d3790bfdf22cce3173499c6ff09e244939fca62427d26e38e3e2a6432db8ae60a6f0c3244e229a536ab210fa529ca95088cb521a78c18597dfe22a454faff1217fab5c68d)
(block 8 16 13 0x41452b8c82ae47ab9490905939370ad93a724d4e89cc441226f2426165a659cc15721217297c3cd2737127799cab97fa1c56c6f828add6622445278586f2727297e2e42c14af516d7a9365a0549d522677ece41be4ead05f968952443d65a255fa759c89b1bd5a579480f6913e51a0ea5f5295c0ae164a448cee124159a6f71894dcc15aa52bd8c7181b4aa6c3a9639b9414542641f5f2b5b6c85ca5f7fa5c3f84c994309bc4cae72f3d86199a710e29d469054a4f705c50f0532854995322751b39488ff1557f9252be3d6527fc850ef91154444f5f3217fa355a2129d05d90bfc21d3a0baa0c85fe990a192821d3af510e1f43ed8d2eff90be5caa7))
(branch 130
(branch 75
(block 7 16 11 0x6f3a4618a0986f5ad8f553ce4618f51eaa11d29137c743188bce50e1618bd0c7b88c45c53e5b5b7aa4cbe0938ee0c4d9670b1664dd4cdf370fe1531d14b9b8ed4e0e2932e29da9c9d901a19fdeaff037c754e45c751f54a122750dea761a3c2f9296692d1418ca429f7f868a441ed22528b5122712f9641368217d6a9b0a1075194be915b87d0fa715a9be3ae3)
(branch 55
(branch 165
(block 7 16 9 0x29c29ea61f48e8eb90a9c4e1e75b1e725afa748e901759014395f2e290a16755b92724f4123e93d3c93bcd3eb90a60a67f0d229a4d0e1531d1d653d530153bfc244799a5527c834c051d29d1a0aa7502a9e52a3d05d096c04e23d2aaa5263fc2899a7faa47c847e9ee95c91d3e8f)
(branch 185
(block 8 16 12 0x3fc1567254a3cb325a1534119a68901549ef4f8e8cd57e4af311f5b88ebdd7229f1d282a7ae51e4e47bae4cd1395c88f66d3dc6172f716e8b94c4a5225048bcdc9d8ea9c9c91d54a3dd75b11e538b4aa5ea668499397bae48f12211a5308d244a62b8ea9d8623a1529392a3c4047d90a4a2833923c92a763aa775901232a0c747194d4054f217f8669ea3de9f3908e334b93fca70143d4c8b8c27b88d1254fae52a475f245c7f88f71d062a202751c62cd1ed13e59a27d3913f1d27214f393cc79a3a9347ca4479390ba3ed050e0a2534fae48cbfd533b)
(branch 195
(block 7 16 11 0x12709ca44a76f1c60b94894d877b26e335c630c8eae44e69ee3bda7c49582c582a51e5bc7447bce52465fe12a9118423da2cd71cec2a526136f923a07d54bd4b3165aa94ccf27054c960204566952538ebad4e01f6c2535cc9c2456129a42f519a9d9217fb8d3f53)
(block 8 16 14 0x9b0e392bcc9caaa13aa727e421759cd848ad56823e64b53119a089c96d79ae479b364b3b18693871a7eaa1fa96d0450677259c8a0c95e75b11d7183d446dc4eab7127a7a7f062cc27f062db414b460ee339a7824d1e4ae0e4af3b196d302b6d8c8ee3c4791d538a6bd526b6e2c284f953dfc4e47faa48ea539d2c38fbd8b696da0a721ee49e2ee31d093c598321c6d3c474198874dbad4e71c96a62b31d1c72105f4f824d531d479251922a0fa9f90a3223c0fae363c60f030bcedc56d0c3c79859cdbe3b41282808a723c719d7898ec5c4754e2f680bac54bcd72302953342a27128aa51e2e4cd71c96b737))))
(branch 155
(block 8 16 12 0x29c438ea1f26146a3c0cd4150d4e454688ff4aa351e30c3ed0459ad53e6712223cea1a28f10eb70872bf1b2e33948a3aa7468b727c3fd3e670548697aae67256de6875a93c5b85cbcd0e1d410d7287088dc69a5447b926691e893289f43ccfa2e52629e669f5c6474f92724f1508f9c9d4478e30fa434f88bd0d4e690919c83352d153e84b672f72724e63aa734dcc5b833a9d1e23c66b8d3e09e53a3cff4388c3cdfe718c147901244116433288f1e9c54e93468a711ec116e8bd0c21cb248d6c3fd0e1851e75508a6a83150a7439418a88714f73a58f42c8b71984789cb72320d36596a1e0223c8779984f25f)
(block 8 16 11 0x4046896a9f0b94387197d6e152b54f85c8ff0116a9fb09645b8b7808cd0e32e552b54fc7c2d42a50e4587d7227c2a4fa335a2874784e63a7158c5b8ce3fcedc6f314e4a48fb18b729c7c9ea1d5368f9c88f38c71ad53e23c38d6e2c3414951ef31c649cf5a0892b8cf515b938717a92779ae56a9f23d7c2f8e94f8404912f9014751aa77f87f9a28d14ef513ef94782f91e0867b53a1c27adc3ad1e1fc4f1fe5f4391b5b85f244eb53a3445c798a62e4beb704ec051d75a9c254be43a3c7a790f91b3cc469ea47ceb3e50e07992d85e68f0714e91e2741fcd224de6b95aa7c8f4b))))
(branch 90
(branch 155
(branch 55
(block 7 16 11 0x4997c858aecd0eb21c8e216b74d8b913e4723aa74986c7189f2f89f23aef14e154bef524a4963a54ca9c7642f94984ebe42428aa36823ce524d2e44391aa74d88c4769611d72a9ea623b4116e475725f11a21d5aa7ad8336c60b93ea7dfe237191d2656643)
(block 8 16 12 0x931d61a536b727c4d9253953a13e79c45720931cb0b11c451707d728f956d04ca8703aa6d0e136b703890ce553a1c3aa5c9e21c751c53e5703b4b91724d4e1f49b126a707cd4c8b49536872780863ba0a1dde2cd3e670994f885117669142b91d0e50c222b94fd6c4b84fc7479c457245e86932189f30f431d671d6c2b88d538754bc0c4f8e308ebe4ea574b81eaad3ce2e570794287972a9d0f7313e10aad438871f2973a8f329c23a7c1d47c945123e582973ea4c7615c932dc24dfe1d48b5c81e7113eae48e9f0e93e4ea3fd3e2a4a6a2f4b72849c5c7a9735b79a1c07a8722215e3a8d388438b4305fe728ff4f944fa4442bc748ebfc8e8f9668937fe1c72a3b173aa5c465f))
(branch 165
(block 7 16 11 0x394beb719a9f0e53bd6e3a44a8872fbe53e47043b956e21d3e5044d8e543d4c4c9217c8a78e84dd4f262714e2cd3226df35f37a743cd3e0711f42564a6979a7e22b908bc744855a72a354e24d3e27c7293e3cc3276d90b951b4109f3be42f91722345ca4cbe45d4f1d3789b1de454395414c8e57cc843e4a23042b926e53ac76da5f090ab4e546a9d2eff)
(block 8 16 13 0xb18ea58c2f9727572c747b9cb111ee7983cd3e938e866b8d1a27532445292523ce2247af921274858f35bca41f49d5b8f50ff38bcd3e33454b94ea2b6e31c638d3e711e6ef46c74de2da5f11d42686ef13b7b9de1c44db94eae3090ba4eb294bcb44c8f37783dce56e1e63ce22b94f8f54947295a6527479ae50e4b4ad04293146ab54eff13e3fd0927cfee31e62b50e1ecf35b8e31e6b94f91ebe0d17aa9c0be9b79adc2e5ea0fab91ea5f79a7c84a423fcef15a0fa9d438ad22a9dea30e4af91ca71826de6ff9693a991e604f34b044d94e611681a4b227a9d3a2541a45a7d0612fa6dc68d37856be47a890a9ea629cb687d2354f3bb988d0a746d4d36ff0ef1830946817ca28d4db8d2f41)))
(branch 80
(block 8 16 11 0x1e709216848a961bd47aab612f218488f11e9761c7421d6e3d423a1cfe4045b9647793c15aef7aa0261378cd0ff47d2c47921136e35b9be3a8d1e61cb417fa6409137adc4788f2fa02978e93951442d01478319226f53c751b19031c753a30c485ea92a1cba14eff0e5a687e98cca5f4c8a7a2ea723c2f8e553a64a18c392be4e24e493a42f528223de638c8f8bc74798f52428d72a646187aca456c868230c7ba6e4af93780ae9b37822c74bef5054c74be1fe5f4cd3c4d91d5c91d13661be51f250196b6435b91d10b94a3af54b89547c5ceb37)
(block 8 16 14 0x3455a3ccdc7bc0484a72a28e58ad049b8ff4de5a21c8f7b94172c44478a73fe96394e31fe452034d11e38ceb0b379172d34d1d23dd4e718e547dc66f1d186728e545c7eca474a1611e534394fb712fd3ca6ae3179b90980c74ea212e51ee72c447f9a25c5ee3a537718e342ca7141b89373772c751a474ad88c8e87547bdc8b93615e12e35282f9318bb94196421ea5f8bab45c58645d4f7faa4478a193dfe8b89584c443a4f51531d1889145e732922e0de3be127d26dc6484d10df17569172128bba48b9fee3608749ee5f1a2ef0ef60a3c8b90977bfe2226c4db048b8be39676ff121b68c184856e3a514d95b3bd22e3a0a346187ace6520a09f5ca4f97dfe9911d4794102d9b9fe7d0ffa0a129b07d54a3dea4748eca424e9e42476ff2128f778ef45c47682fd12a3bec70971a965a97)))))
(branch 97
(branch 142
(block 8 16 15 0x24f5b0f53ac2c1eb3985a3c1f45f5cad43b54e40cc6142ed0b576ae4eb1907494d721d2535b90b0e95c91e5ec74e0d4e538d85ca4c74a7a27b8b2ea9ea611ea109dc7a9c2a5722e51e3dc92d447bc645491b7b53d4ee7052b6272f511ae985885bd5361437aa855b14206582a851a4dc2cbe1d3050750e93ec14de1bc3dd52b52fae53e0f537a84334ce24c284ca8d2f89d1d31b0345225350a3227450a34b227b712e40aaa12987d21995535337c154e3a44e90a3452d469191d27ac2cdf0513a3a4c229d0a15c4082ca16e30b7a99aa147cdc8294a0fa6f7685c65aa4d0c2c53650e0a284508b54dd0e5b2915256c96d5d3611e284bf87a1cddea29c4dcb423eb64154f530fd0b26f0de2f92d1e4145f4dc2dd297016b054989cb4449ae7071b3786f4d8335053d88d31bfc3193c27474a16523a60a3171b2e9bd4ee7)
(branch 79
(block 7 16 11 0x3047f97c8292a3b5054686919d4a8f20a275f6414de0df052f8ed3348a90efb0cd52c151ed10be2e2572e25f7d8b0919b8c2c3e87942d2a1823fce225522fb127769f4a6254276730b47c14de07fd0e9afb1da6f20a3eaa41d48738ce43a88fa1ce24447690efb1166f5497d6ab9)
(branch 156
(branch 58
(block 7 16 11 0x11948c1448bf4478818a92582885a5c02fa54ae3d4ba95f64a49709b9bca6194beb750bd4122978284795b96c151a21c5f25417e52216977fa6c25d4a8f7e84b88160a3ddae907aa8447bee0a1715492b050e74092a3d968533ece70ca1be0a2424aca542f54e85f23c21ccae71ce39dd239df621cbe2049512b05479bddab9)
(block 8 16 11 0x5c8fd2e5ce6f1ce172e72789d0a14eae4de8700868d27ba52e42c15d2ae913ab937a6c42df21024abb4f92322e617053783895c3b582e94b813a6f85c15428f0d13b4ca0319951e5713ce93488cbf4aa84ed55f6254878cbb427432a1c9e2b26347c14e2095948951a24ad5632ed1fefd11a3ed9b151d226f5b11a66d4e323a47494e370537a9c16a875c8e91f6469ce870a52168d7f885bfc52ca5ea974d881125173054e9bc18d4a9702c4b240c2dd23b487294f568a351e0ca97091378cafb11e081119bdf69d22a1fe66c5490bd5f61647aa745f0afc85eacd82a354e67))
(block 7 16 9 0x82bb4fb14e478a6bfdfa49e0ae906686918e0aa77f83aa8418dda970669a4a52c8cd09a6531bed1e89232275723f493b343f4ad9297dbb6323ee2a6f53885c145c92d12e5d4a885c551968bb49b8632de8a95c31a85f621705216ed4bba51f63))))
(branch 96
(branch 75
(branch 127
(block 7 16 12 0x95528571171d51a7d33b8c7e8f38e8571d2504a5718cc7e88d718ed2a16a7ea1c72a4d4242c72a4c11a93b988d718e324cfb412864c543499c71723a0ed1a1bdc60e526b55697c7483e9c4fe4743edca71719150ce168f08708d96ba56a50df608c873a509c19434ecfe8588d3cdc69b)
(branch 82
(block 7 16 11 0x95106d11064dab43a5e63a52a0f376a0c7d688b1c647d9a27ecb55a252fd0ad94a171502c6528597f1f279b9941f5d21f484bbd2a3bc234c233a54348b72ba0da281093c543a8664f418418cc4191d4d95c4dc2cfe15c4a8ef3e914264670b02c8ecfa0958b9e4752b94119cdcbee301ca131d8c84b2123a5028ea343393b2bc645e3dc7e8e58b8d18e95e6e4a496c5c165578bc76168f)
(block 8 16 12 0x1c440a54598b323e5aed1f24a441cb5e62cc3f8b741b8e3ab5076acd6a166b594a1c166814a8b31df2d76898a32e31d2ed1020be1d56ee3205ca7d2343f458c5cb268ab63a2b4951a24a8b156846c14aabf66e65032bb4fa5992d2aafd4aa042362a0df715543ac75fae393a440e241becb558821dcb11222fb1ca3963221d0b1e6e38ad051a15a1e6e53ed04568449a4b10e279a35c6b58e8950fa0b12365af303799d1b1d71ad6129b)))
(branch 115
(branch 129
(block 4 16 7 0xeb37a0c9311903a9c4838ea44dee3)
(branch 138
(block 6 16 10 0x5738c1fdc6a52b60953fa95c7091c61627f529534a412b2d3f96ae3848dc5a85738c2b9c6b74252215f25b8d4b3b1013e91b568a51dab384a1ca089928295718e33ed5aff)
(branch 156
(block 8 16 12 0x3fca6871bc2955a8b13e14cff47d0e1d64391c768ff4694cde5514a0ea654e85cb95427f11f4f89493eeb20aff438ff08159bac2750640ae4de2ca446aaed13a59c15224ec1c4a69320a3ac2c102b375893205726f10623e713bd721255aa041c5da1c56ab959a1cce3d076ae50e2871d7f887294328ed5a89356843c7d1952ae65a1fc3b4feb90b97695a8315a14976c2d6ab37598420d4a20c4181d4e283259bd72414a523a416321026f0a67f5bae6762b4889117690b24a41494bb4ea71222efa79199dae50e1438eb8c39488ad44c56b1d5c837c7542537f8ed075769421fe86b914a3b4a55c8b956a0c5a8ed21737328245da755cacdd64f)
(block 8 16 11 0x2e4969fb010b94994a3ae3e166eb126b937c744f82d43a9caed5cacc598769c50124296b957253438eb20a10eed20ae43ad2a2d44b6170510b7290b8ebb5725301db6d3ac2dd647c758ed4394f21c970b5caccde20a505dab90ed8facc4ad8c2e4dead05ccb60a7ec044f8b5142751ff0b3f86f59c74c20de7590e471d68d87299490a3aff508b50ea528751317f9fd6b1d12641482a3a7521e16e55c94c3785a9cab943acc9f4b))))
(branch 125
(block 8 16 13 0xd15284188132bb5733922a1fb3b20a46676a508c8ea57a791291aa85722b632c6b914b3b14a7ca6cff5692f45c76905a78a7bb50222e5742d4ab90a0cc62aff728768644a62b712be9d1151ee63588217153b4ea6521642d598ba0d4b3111537842cde953b5020a65752ae472858dc6658abfe728f15a2cc2b9fa9513a0533ac152a6f2352242c415fe8d1068f11e49c3fc5506d11fead5281ff219c96593c1415d0645622ad1199d8b1c9d0b82cb408fdc4eb0b2f92f3ccb8b170593bb5729f)
(branch 90
(block 8 16 11 0x1258ed0425a3fde741378b92132f3fee6ef0b324a3b4caad938f31195cb96064dc2b8932fab48289b7990572ae5fe03f9a5663cceb1e70923c44799ee1fef33fd047b9150ed3fe2a3fe5b398588dde871d62753639476914799054ea6dd21bc832944751a3c879ba427496474b27d3792d475069b7182f8fea507f1865af30fe1fc3fa0d4b1d68adc2161d71d2c8a521d3a836889393aeb01d9d526ff56840c143a8ed414fe0ea8e9db43409c43c8791d6324148b3897c1fe6249dd21da75415d620a7123e749d474881769865a4451d2223b63a570ed88a1ca791f76c1686835c804b1e9c5026f13a8320a298769c502870eb3b48f9ee67408ed438ed127378eda594cfe1a45d0752e93b051e71d03a98502ed41ae5669f)
(branch 130
(block 8 16 13 0x3fc8c9595c63b4b13a2765b3923614b1946ec22765a23ae526c759028f1029d254df4109d5b852a748ec7c9ca3b0b47c5c20d4aed0204de48a763a24aed22e9507bc964e9d75acc08393a35222043e6968f13e23cfe8352b44272e98e82c33985849e726f20d3e8114340b95da1d65042e86f169fd3f2d4a88745445ced3a4fe45ced10f1f3091c928b72730b768ed3fa0d4a40442e3b4108e9be8327117505d2495ef392b245ec224eeb92c843f88f3785064e6f4fa553ab9)
(block 8 16 13 0xe572758eb9443894a1cea48562ad0fd8b88ad8e52056a44ae67057bd9d48badc4ecea9f8ea948b86f5147f8efbec544c6ea20d099da2e45e6e3fd0efda08295c7170ea9f0d1424719d8e526e426c6a58ba3e3a8d28a23c344ca72a1dfa12afd9483a91772a341727572ade3a2b48e95a769d4950aa8fd3b70a6f20d0e1229d05cd6c5337906ed5bc9c468ea439251f22e48d8e93dcb391ca0ea92bb423e3b6f4e81d5caed5c821dca8d212f90933ac75ff4b9683aa348711a08d1d4df272528ea6d6e1a28d4a44964ef943bf48b8f94393915c468eb819bc38d1a244ea4f5bb966ea1))))))
(branch 102
(branch 90
(branch 79
(block 7 16 11 0x11f799051ea7ca043ce0ae33e84691d2dc875b0f99bc2c47676e341b4443895859c660c415eb0b1ea3b52a7f40acc8888f90b7fe1df2ad125408408eaeb08f9a552f38881ecaa3f8859548faa5068110e3ac9696190b9ee2242a9799f60a082bd6161a443c7d5281255dab9)
(branch 121
(block 7 16 10 0x1fe6f1c638cff37dcd4b0fe2e4fb0aea17fa1c77887408a11de812185096681106ff3f883166432522a65bab1494dd6617c28506ffa5e0c26cce2ce4ea58ff106a9b9dbcae3ec4ee4e27693b448e962a196c243792168c15c69709495dea0259f4ca5f1292b88ed547d32a0da2b7)
(block 8 16 15 0x3e4e31fe76c6450890a85fe455c6990ed3e502285fe872862047a9a4b7968a1142811f6e34c85ba045c96629df671102a18282c70b5495c7f8a108aed5c8690d22852147ce245111389750243296222659b8d1286520dea17f9550e3b420ae34d846ce28759c64194fe414ef032cb5ceed43ae4ea4bd4d10b2cdde870e33451207f9fe0a26e22875cb9c889f23d4d19483bec693b443d438bb4deb3409fe4a50571a5c2882c9bc37d7ca19617dbfd1aa733ce4096ae45caa49e7fb9e22085c85fefb7cab41de4b5091a1d42428914271719de24a4323e895cb9cfe10656be454692ed1429e8a17f859994ad3abbc28650cddfe1bc555fe204de7577b8d2e164484e2851de76a84484a944837d54e368a354e12582937415f277b456f1d)))
(branch 91
(block 8 16 14 0x4241bd021eb173b55245ced48acc2cc7d077a0c873732877a0c2c5eab340b441941226f41b451b1668aae5da106a71364a5070b1077377c6429e9dc047c91f7aa443e50137a754e083448f3548a723e5f08610cba6f48994449277c8611bd06816881753ed113eed47c7690b3b48ebce3e6f5c90b1fc3fa0c8e883858850929553e346168113eeb23ef304f9f5a2ed5c83f8732123a799da710f6814e9bd6705216252651229d5382790647cdf051058ec944b63b0903aa2422a0e9220c1f5230554bb57229d05122a1ca48292242442e52ef41882a045390914e85bbd072911d3c425062e410cde29a445c8fe8338ceda2e7)
(branch 88
(branch 115
(block 7 16 11 0xa788a9954f1925ab92324654e3fc8c8e24953b3b232751fe19c663449d37a6507550f9288f90fa34a65061443aa0d729f129b884965259252d18a9313462211f96bedf2ad1219e91f276d17c91746494c95fa274a7276b97684a676d10eaad232569a62b39)
(block 8 16 12 0x23aa71a292bbc11f175691723de6f50a1bd4be3b4ad1024ed2932847d6dda2348e90993d542a50647a95e6d10ad2cd3e2cc59a7cadb190b4ec76c5497c86aa3b5091ff1779bd52f2d10a15a850b271478d11177187168c741bc444ca7d48837a6e38994858ea9d1a1d64a494bfdde345da1fee34f9444761275418479297fa9ced0be425fee31097e885194d176ced2f19037a6d5a47de60be38dfe7507197e731715a1fae33a9bc6e1384ecc6f3092bce135124a8bbf44891771c64ae24a15d17391fe991063d462910c63d838be506174dead539150757aaa471c64566c70b1fe24ee379c2490a32232ad3a883242ad52885a768bcb456937217a8c52efb))
(branch 92
(block 8 16 12 0x1422148f1d04342e0b3923a1da750ca425364252542c75ce7f20a0aea9419428f09bbd5427386507596896bfec64b672e788842d071909153bec0ff259cb9dda06992d4c90d0d0b28654a162bf217d92754e4b3909123e72ed0f6f315245ced22e92a84858a1d6d0b96bee72e782a1c1252aa0566244813e91f0aaa94783ac442a4eaed1e67a8f324e54e42f5a78b32da93c7e4a25ad11272a91154a05db05419111193ec1476971829bc3a88725a849d6223ac87768ed53d1f82a0dce9f)
(block 7 16 11 0x870ad43ca4424ea14a9f43a3c939da4f8811524fa3d0e20408af542d0ea937c141315ccb0c96768895c9c8a54dcbd1efb037217573790b4141952279bb50ea120a42c849da3f95e52345054f88e9bc34622fb09ca17297a88b9daf534522077bb63a65509174251112977bb52b2d06f8089f4883cc9a650a4c74ca7f50c150297)))))
(branch 92
(branch 90
(block 7 16 10 0xf53cc79843bd4409153ed353ea515a27c4fbdca08a94fbce4a0eba5a7c389033900c4fa9fbe877ab49f2eaa65b110a99687d7b854cb6ae23693d34515115494193cb6e20faa91213e94193a7de7050de20a931397189d9d9fdce1df430fe47dea77a054e2a40d2a982bd454bcd3f1d)
(block 8 16 12 0x4747bab4454953791d45d6256ca79d84f95b1529446ed1278f9e64283b5028f26e3cc2fbb48e9f4a8b18a6c664e9f24ef3127a0a1449c71c7d3e42c85a7c4f89dc04a69347a54de2165f4941eb6385cb42965a27c4fc04fa2951d10e2156e5d7a92711549d3f6376d0c5c65a42834a7c4f9fd4ab341c140ca76ce4be1eaed414de08fcb4caa5143328b141bb4fe21c43ab4f311549876a44455daad8c8812b6166f15b7688595ec60aea52f8a5232b19d88c95d0b43a0d1e0f754a1c85c9c2f9ee59c2bd8e162312782871cb62b3b1da42d272821847fa6a560a6f0958290520a41482a1c5741938952b62a794fbec4943f9098ba963a24a2963a7f24aa29bcb2a4a2d1758e911152ada2919929443f9390659ca965a877683fa3b2106fb18b7a789f2bea521695a5837d8c9523ea554cb60ae7))
(branch 90
(block 8 16 11 0x2229f0389453e25271c9de6445291f2e34bcb413e71bcd061c6f33885552ef377c74779f21f441a7449506f94f84a64e24f294bcb5e6870f621cca20af304b738ef3cc79be56f1d449493e47194d74c547191bb8c1425e1249e0af305f1e6efa6871a7c38d3e5f1e6ef2ec74fa1f29d25219c719769b151c70524e49de621dde1f5055487d4bcb4829de109aab8c3e9667f79c7506a509f88a96446724a44e65311309291274e8b0bcd031192853c0c4f8a7a2893a7d3b118ebac2054e3e4b3438a084ec95f20de5d276528722a7cd550608146a5496895a693a7d0a59b92724e7d7ca1c05d7bc9c93cb6e3054f96f47c84a348f88fd06df2d25a495033712d938b15487d0fa835bca443a6e3e541939de9d7984fa744192f290a8c6ca6cde2e2ab3779904798834b4418b1219399699652139b8cdd4b8daa63af5)
(branch 91
(block 8 16 11 0x4186f8e9943f8488c4833bc4186f8ecdd42284489524c9943789e50a060af52323de0a20b1976a121f445e82fd2363e91b76c15ea8510e464718439178e9bccaa148899768b1a5b3720471810cde5d54c760a0a1a660a50e2f4505f3f49cbce3a2166f82aa48e91d82c6c20d42817aa341ec298f614cfee7448298e32fc14459c647e964704f3d8533fb9c2f8fe4147f23a1e71d9b97dc6973e8e304cd8dc63cd3e25a573f9a425d0e4a49d94cfe651050af37216453287bc648aa77057197d06a5)
(block 7 16 11 0x7f13227c32a6522fd0a99492546e0a20c9c86f40b9dd6ed0857389923c9f48a74428834f9223b50ead13e27e3a04fa1562fd8489f07f5084f27c8c89d859bdceed7583b10e28b2740c14265520ce42c9e8310e3b7d84caa60b4913211ea982c05ea7d11e0ce47c9bc2cca8773811c2b954d29f0ae416163dc33a12578ca3c2b88f829fd06a5))))))))))
(branch 97
(branch 75
(branch 129
(block 8 16 12 0x8bc54f93d411e1fab15fa72630f55b92ee611d9eb9ce9141b6bd537291521db373ed424a4c93ec3e66f136284a58a1d56a1c4854097c628f523a94b14b13895d7e9323a9b88ea865212c7a9198e97d36f71eab1915a9862c5e320c6ed46494b9c44931554ae8c99e3a3ec6f117409399495c2058a7ca6c10238ca49e4a4813788ca94c54798d221ec62a72f503de527d7a91522b371fa7aca58a811ce1cec57ea7592a7)
(branch 177
(branch 113
(branch 130
(block 7 16 11 0x4758a4b552ff095509193150f5a8a143c9b548fc348466a69f6284f433a19a5193891918a4d85930d047f87fd858b215a87128294871909649b5499c7f8c53a43ca6c3ee322a5d229446a6d8a61a09292c32d3eda2314555a21c58a4daa420df62da8c917add858ab59097ca08710f69b5089511d3d9c58a2427118afb5989084758b2d73d6d6e6f)
(block 8 16 11 0x252fb11958a52e912a27c3aa0d42f914d8c94d908a6c85f23e47c83d9432ba56126d94838bfc244246c27594ba65ac514d908c594847906ff96b34a4a1e31632286a723c2856a710e2c57f862cdc9e85ab15fe4f4bf437c8484ea9b109204ceb310684a95d31d2524b63a4b6120c22963a5f8b894a54b0899a08b52c25fa1a344b49cca6c2a90de27cbe12ab53db15fe315291bc018c3caea594a6c2b854a644da947e132a91da0c18b4d7f84d98b3921eb5949edf715))
(branch 133
(block 8 16 11 0x1822c458bd51e4b03d65b2938a6c5f817d43292621c542b10e29b7a9451c4949b51d2f5d28322a0b1cad0c1fbee52262ed1552836196bd57e4bc7ca541ea755b8f924c47a6d4a5f62852bec8c9f681232468752526d1292fac5f68f1297dc85d36d18a232bf769150814ccb47fce47d9610e24cad4ca9f73996ca5ea13e8114a5ba3c2fe527f87da951e67082a3dda7d8ff9097dd35b12d82895a0dda23ca291d4b653717a87a8b11528326c52a3e2afb11f05748908908fb96d66c259445e5b71a2e3c948712ba4d7f49)
(branch 125
(block 7 16 13 0x29b4349c2558a4a6863e64f39115a19392732d628ff93a442f888e3cf619c58aa5075b08d8b9153d46698dfe07fd34c7b15f33d3b49ba5315252314f57f99e561ea444f5668fc4e6328f418ed3e423e2acd48a9c8c841a760a09f43d8b218890f1da54d4e52f7)
(branch 169
(block 7 16 10 0xbf12ae917e475d2a71265554111ea774850a4d290de14e3b10ccea92ddda1265701d632ed388960c51fcdc16b19949c486677bacc508e90b12d632548bc3b62a4d8ecce2dc960b388bdcf921243cbf7c9192f5d31d1374648ec25d3151298c859ca45eac5524dd4d1ef295bbb4ae83)
(block 8 16 12 0x474f523aa68c5b2bfc477121eb4db6ca4769ea93893bb45f12f7a9d29b21d6c2fdda0bebf4683884f8f65941b447a87576acd5215c7aacd8a9302bf298ab25ea2a450c9dda3d4a9137b2c9c9c8ff27b2912984a5545b2b15f2a7242889498ead622258cb44b5ea2132d74a0dfe1174183f3d83dafd1a20c7b38bd49b91542502e9ad87f97c5f85f62be4598f6096a06db3d628a10ff9e8ff5097c2bafce20a56297d1af54984891917e818a85d2e233b14a18eba473893bfd9224eff668ff4dc9b92973d163af95392927c4164294d7c8ccbdef43)))))
(branch 69
(branch 135
(block 5 16 8 0x38c7b93d4846289582bdc0a1a7a54315527194bf5c753)
(branch 142
(block 8 16 12 0x1071907fb3632751054e89b3148c98e6ea5038ad7057b93d465feb51054e87bc16423a48ab8cf71368c8a66e2b6fd1da3b4cf3715baa8e35ac64549ee60c14e23a4573dc1d47e16a9b2b83f31e570db8d07532923a66e4b484ba6b618a3fdea5f49890cb446d25371fe16a6796b04848a57489cd6dfb1971d0c4682f21937292430513784c1b871199372b9d4674d8e91ea3fc3a95dd2334184651ee926e14aa1a49491d33760a32e3bd84b5fa1b3d482a324658ae9a180ccde2fb14106a17eb8cf52724162a90ba6b70b14a25a5ee6ea91ea74ac42a633531ea3a632ff3a93742d7a11ee911e719bc7a93774c2c498a571bfe0a3d44def6566de242e3adba62f13)
(block 8 16 13 0x3fdc64547e9418ab8ea645617310a6c468671ab62b69b0f953536b585cb4889fe3a6b63a6160755a9535371c843e64256d376287fd6e162430b4182fa4c9bc2c1c5da9d5f92d0f9628e954c8414affa6a0b1971818a3d57f6185cb4748e985c844854215d06ff25a1fb414163233438899414bec510238838c153d50ad642e3b8a7c4a8f50577f8fc42e261d30b38ce26f4d8951d2859c71901eb134da943f52ab1308710e22f5d2b1b4cb51e0e35a840b1410502a94497c628612f8e91c42275b748cd71c65628f2260ff0dd4dc60fe1620b1920af510e41626c5ca83f5d27a9c65f0ff38eb713a0a6cce105279c41435b858a1ab6a17f8897197d3e129a1882a539528294d6e169b16e3b6b650deed12a6a18a9252b1ad9195a616e908cd7eb60fc7e95ea61d3690e92fd6c26caf530d9172523fe835b31b8d0739)))
(branch 33
(branch 189
(block 8 16 14 0x105105c7c74828c59491918a16b293ebfe3b951d22fc5c2b8572324661e3f2044fcdcce3b420a7121dd29bad88cbf47eca44a87ec3ce30503ac849a3a4e23a5622428abfd524749490516b198edb474cdd6667054b148c91d29f05ada84e203f4e30f1fca52a3fc879c4954d9edc612cad9ee1c6ff828f70e382be5927b0ed8a9211d249ddb199c87193b05455921f2c50e9ad9ef191fe1f26527446b8cdf058e99d4f531d24557e1da571023f4e3308ed1d2e3a483b4fa3a58a9f9b99c3892a829454ddda2548ea0ae324f37749bd670b23a475f226dfe3fcbf25e3fdd29bad85b840c75d2a12fc654ed4e88ebb66eb38587692782a248c84ec9e0b392ca3fe3227474bfe0b1d06362a0a23aff7ab254e1bc7cd7c455922860aa716245d4e6320aaf8b51535318b717fa6dc713)
(branch 201
(block 8 16 13 0x24305c782d63a82c85fe6722e0ea58a6c74a9cce631ea15cb38eaae7f9210e359cb482919236da3d471a3692c91da8c83dcbe465672916ae31c68da4c76d617c6297e930e31c63f2f8f7252f53a4ce9badc2c21eb314ef511d6289b192a79ebfc0ea4151d3898dfae31f87ac2cc9074c2e3b450ce25a6774bfc45c82bfcc6e3abc4c19d364143141be3afd59a4c4748ccf652e30ea2b88284e9bcea3b46f87acd2643c90c142d6331d1fa4860a16b198e9bdc76d0719d2674dd6ce207eca5666f4a876c9c414de1ff3d2427f97193c14cf390f9628ff1c66f82b254f53)
(block 8 16 11 0x4a4193294747e672820c57fb26521fb050e32963c2d53653bfe3a7b25a53cb32935794871acc4b529b6896b8c94bd692c905ea6cbe514a0c544d8f53b5672da4c76d70b12d858ff0b0cb5670bab957c19711eb2f14197bfeb7130fd24f057c909105b2c4dda22ae70be55e16adcb406f89c2ece524c7d06b69da290f0e94dc5421e5757f061b20a59ce47a8f54d95f8a87cb161eb59483d965538f574d6dff2b087bb56615cb38991d16b2925221f293da55137185aa0a3390ee913a74afc948b51d22f3db8eb618ac94749c9fe6693171c547687fc16722cb5520b5b8e8f964c9d4f53)))
(branch 189
(branch 21
(block 8 16 13 0x22f6f10f7b88bce54efd0a7117539c7319c8e38798c1fae32520aea50defd71a6e1f6b1ee3a44c672fb53876992a720a5880f7878fc5f294a91d0a933c1482b254ee33d8fb242e721e1c4953784ec149e3f43ee2a312b8b2bf49e86959c1454cdccee307e0e305378f920ae3338749ec335c6678aa9d37530c98b9371fe5fe55f27691725b1d2b23063af9c194f22a3fe0a2330533ce4546321eaff2760b1d18a8292a4bdeac9539211f27f8a182ce416e969be0b4f23a7f8f93fc09ec950c167225b05a79ec8e9057c9197f8e98b98dc7130ca4ddd24b48cba51e5f85097c45e728f0752851e3f7d9711ea590ea3b6260bd7690a7d11ee91c99d670b)
(block 8 16 12 0x1370f13a117c793c44517279c50625eac93a2332f33ce4c75b1051eec9539190cebf08eb141c63b191fa9eb623cb72587487e7b04b4e99c7499b154d8748e2b11fa748ce3f1425889f7b8995393c8e8d17b849eaaed1a2f71daa7388739eed15b95d07530e947847ac5061eb952fd3722e76cb48b83db163a56462c75f3832b882a242760a83242465131d11d31a0a4bdeac911d9ba0a20a6774937415eb3953c4c2fc76a327d12a4de3a8291d11d76a05d244ce95b9bd662f82fd0a5709d599d22047da75424f02cc7e9d278274eab31eabf142852b9c44ddd217f292badd070b))
(block 8 16 13 0x49c526de4b11d3b47e3a4a707e2ba6dfe4157f07ea167a2623fe5a8d105b2cf6ae6371c4c49d6638c3f5c69b7ddac4860a4265a5644164e8924e42c9d38e429faa890c145f60a96ca47ea0b1715f8c92727c899195399e0a1fae31297eacc7b9c69b96e5493a522536f4dbee724143d67b5f12996929556de3f4f51fa7acf6bf0925a4152d949292b36d2525b65b6512182aaa38ca4ca65b71ab87ac5c90c16bf9508ccf48b91994bf4ae38c4b2fd3d9225a8d1d285852b05c65f14508f52b8d1a46496dbe4f491d22de4b85c4e3b4318a8e88eb8c628ae9359894b8d36414c50a971a6c47439e43053dc4e89f28a4cce233292baceda2229481c4df294d95c2cc9b2b92d2a20b270fb13d8cbb4486b22334393c14cf392526287fc64465c66f82b254f53))))))
(branch 69
(branch 79
(branch 130
(block 8 16 11 0xe3a9bf47f871c74922fd3b212828ca362747193a7d1fe71a864246ca0d6d5f92e041428d9b892a5ae341826542e35a827a3d6ecd10650e6e7e88ecddd2514accb5db151d28d8419d47d5c91b275fa48438ae427ab70b1729b1721bdfe5f168710e29b27a2e51a5f11a6708d34c3c13d360ea4f42a0dc6a9043359361c4218933897d72053371d2710712fae442d723150f71a6d6a43c0e3879849e43cbe7103d4e31487e6e6b50838b147f9c6a10e97f93aa913642d1eb70715a8714690b4787a91b0b4d89d71ae4de2742dd1ee9075278c2b92a6554e94642e1bc9b13b8d0739)
(branch 76
(block 6 16 8 0x71c3c92a0623e2a495f211e7cb147c8a94ebd6b64847e9eaa912f4b48f7ac5616bf0ce748e9719112124ebd4e95f871a6c90c2d421c49b19c2757e05e351c64090e6e6b0f9408f97197d8ab5)
(block 8 16 15 0x1c70f1d27ea2a1c70f52d049285fa75faf916a12541ae4688a950975da1d2b509b9ad1e42a842a6a650c2dcbaa0d4e3a835293719b53286a999b3d282a19d315172508d1358f95fa4c74835a9632928b54bc1ad4b199e84d91941a94749728d8ab8cb385ac4686f70b57c89b0d6a17a8852d42d542f93789bc7438d9b19418f526e8daa4505eb155fc2ca34d1da16b0b7c8c51529bae45ae1616a71b9876ae47eb8c52ba4ff418f79bc647b9c70f26e3a42f25a4f4091e0e2ed086e940d72bf8e823cb1afddb2faf871b445122a3a4ed2e4476a68aa96e2830f73b5724bdc70f071718f96283b552715cad413d264545ae6e8c92d76dc616bfa69d43b5721ad4244488ae41ee7cd858a6b2229b5aa1e2e50b1159b99c284be2a4e24e9ad7e87)))
(branch 95
(block 8 16 15 0x222b110537aa45890a4e8811da3b53a89549ac29ab5378a923d6f0b117173195488cbf6062a48111e84ba62a20aa91d315aaa447a9551cf2123e8a4bc5d486a624e3613a592860e250baea62d44a5d6a10eb2e8bd44a76b66b13788c2c58a4f024840c5b28dd3aeb03a93d6e284df0b0b293b78f5155588855a82e6a787749ce9b8a809d3a45ec6a982f44ee7524a98739c53b6db79aca98b113a7135a4e062173709d358bf630b21db2f39cce19c276b64313a06245358873d2e4de891171ec3e8b92c90eb60df370e219d0a37a04d60b8a162af525237bae16b554c7421ddb0f)
(block 8 16 12 0x9b0bd4d9ac26c5ec64d75b049c65622348354b44499360eab535b14142c50e29b5a89b2f4cd0a1668929c4a19cbf562e30b917305284de8790f0ae9b0c519d6a6b73a1c13c278e7414eb37a758a39c13d4ac53a806e5132874bb5726f4183f1ee8793c748e7628830f97acdc246524a5d2e7b786287520deb0b9685abd4e9289bd36b70318a84b2623f5c6399c83a62a2163a5d2825066e858555350b71ce54a11da9ce61e42c216166f0de9b0ea4184e9bc8385adc748aa217398a8d1668d143d0aa582827ce42150607e830919b9073d529ac43c83428fd668851074d52b8c8597387884a9522214186732d0952146f9cbf410af9589c4748fd1faf5358a57198d06270a214b0b1666e18a6b1bd2219ae342c668b196bf5068795d428f)))
(branch 51
(branch 129
(block 8 16 11 0x23a8960c930f54e91d5c8bd17a9d2e512bf0e743d36324929eafb08ace536e70c9358ed1d512bf54a1c44941225367d87e8f94daff061d24663abf23a235f6a53585c9370f172fb49a3c23a649ad8a1ad361026b1eac18b2bf26d5226c3ed363ed268d2fd729f18a3a62e514de3e44d92945d52f5081275f24a43169a94aa5ea6f648c90bd10d3a44d54629294888517a894d95c2f5121129d319bc4e9363147c87d21a749b4ca7d7e2726b1ea44525629257ecbc3253935d8c1f26f318266c26b4f9251ef2964dac92925464ae24b7f4f8449299c9bcf615c9324a2bb2488a7f2e0def924b2f07ad4673294dd4df6a7)
(branch 117
(block 8 16 14 0x13ef513e27d4f1d166768c719047ba4ea17e9d1665fa7ce30b1254e82ec754ec512611a9f7684cacd7a172584b141a3d4a2f4c517214e8d1bd8a3150fca862d462f052162963227b055c95510646a95a2ed48862a1c1641ad027159a7d6a06559a1c1a25c89359a0d4a8f11e16a710de8f59a7c58e7a314be26eed419431214188d5cc660aa742ce44656211a8f528a56288f23685a7d6657d170e215cff28a0c24632485ea3fc2c91746cdc4751a4a5226f62c154ecd1660b982905afacd3e1db5f085768573fd9a10aed3347e831394adfe1323f24e6e2e474bfd060b9908b9274e2b3172e913a56ccd48b14df055397f27)
(branch 141
(block 8 16 13 0x5c93171a4c5490f05f5aaa4a61da29a4d722527c93a5742d7e8707cafca62cc82842ad5666f0414a77bc7afe162e463e0ab323a23b7b60e0a2d5f3371530f7183b527469c4af8b91c6c58797c20a6f7a89d2d5dab349a7c6297e748b32fede2cc1848acc692bf1ea3d57e09cdbda2f53a4828bf7a9d25346cde1646458c3dc60f5469bc7aa7a162f54687aa36be27c3893f05166c9378f93b61e8549a3c2350a3145450a415da8d478ff1c62344693ea97ab24aa919478e3748f9b58aab44f53e47e8fdb5b8f0e226c5a3c44d542193a4e552b319a22454512b354bd42a6aaf93a6bf0537814d3f050de4fc744f85f8eba42658a27ca94ebe57ea7)
(branch 123
(block 8 16 12 0x9b3eca9c3c548fb5989ba529b105908b92ce535387dec8790c5488326d721f6b91729b379371664d92554ca420b211532959d4e1f6307da144307aca5f6c91212c68c995f64647dca5925faf8276f69cbee5e0a98e8f598882a748c94d8b532a609d93c16f6494259221fca6c6fb37a9c3ed7220afb7185317259c3cfba98b31f65a94c16a53a9b3431464ace6e0c959a14414a66f1721e5670fa989d13a71aa446a1eb909d59890c15536d05c6435382a9df62bbd8539bd0f21614c5c93759c3ea77b218c5019ad58a6b042ad4e2b30c53ed0a32532a71f60e25a92d662e6fb35a742748d4988d25825acc46a6d82b921e4f49b96d879d63a08ecdd8ab57c9831f63ec8ccdd675382b8ec69f)
(block 6 16 8 0x11e9ba26f90f9628f94d8ed59859d4c314acacea6e72188f4dc1cec54d815a7c5c856e759d4ec69325210729b192f7d82a60b253ed3e2c69324a2cd397ea6dcee3)))))
(branch 117
(branch 39
(branch 84
(block 7 16 11 0x5043a5071d1d25a6329f10e0e29f358876289f5f8c517e9f53d4c244de09159a9d2612641532a72fd06314878835aafd020a776a4442a4caf29066b453eff20a15d6e1da829bc2860a30905a1a0d4e166ed16e0ba6f20d4f0513d8287120b1176b9e56414bf2de1e20a0edda834fae453887a1d66474a0a4a8cbb44392642c59a4c60e56a737c14ba414b7053509668720a21c29a4dcea79c93f1b)
(branch 66
(block 7 16 10 0x23287a3c43d665b8835fa643242a90b216559ca0d1ea50be3590643c3a94c1a24d32acd0e0c65d16b8cc3c8ca1620ac19ca0d1ea117e18a93738932fc2f4a13792e3a21c6f0de439055c91ea10de829cecd488495730519a2526b52c641ef29379c4829055ca3506a717e1db19538599bc53966938d868a0dfe2ccbf23a3368a11b05b0a0d1e9f)
(block 8 16 11 0x1d282a9443af4508a168850a3c9f5cbb44c8c52fce228443a6443a4e5227dfe20c599069f5c83d506bf2dc5990650a1c7a9fe10241506c120a715ca7cc2b50b723e3a4745cbb6061263b53e6f05ca953e83938c516f1d07627cd703043a8459a7cde16620a715ca7d06106991729f5fc9d6a16b193445388f43d8b053d464c5c4c91b23d4227c99889eb2514e14e4fc6da2ed669e4768cd13eed3a8335068f2842363a30441a3ddad13a54a2fc81c258a10e2e54ee72fc9c8795b8832349ca7a6d50832c647fb159a590e9316720f6b923d6e45d270a732939479b54211e830e7cab159b6117219424ca641ae54221c710e246d6eb9539be0a91)))
(branch 33
(block 8 16 13 0xbf0a6359bc82850ce43aa0a62aa4a6415669305f4288d2048288d7385faf450c14ba853596357c2245754afcf617ce709d5090217f0517d1a6b0c57f8892157e7b0be17a8d272a1378bf1ec24b27829bd3a4b8e818ae77f9ac33652102c58e94d10b2976850a54546725326eaad6c284e9368316d73719aff54c7474876d7c1c6fe49f0e524939533db594d431b829bd22a71422047488137cdc82b9d524b44e9bc40d3abf48856d52274a935b1437acc548b38d8252a9adc153abf64881afc5f862bdea65312619b2946c7bd4d02b387a1c1da5f4085c97e1e0f5818f55496e6b5f91d11a2a70f051525f84ec154e41566850b92849113a275671d3a82253a2cd738f82adcde9f)
(branch 90
(block 5 16 7 0x18a6b1722a52a4e882aa532bf18ab710550854afd0610637acd9214c29b141275329ace1e87)
(branch 156
(block 7 16 11 0x2dc25566870a52ce0a345da8f0ed0df053685bae44387b1ac5baccde0f14e8f849ae4de5d14e4a50ec52aaa41730529ebe3b42cd2653c16de2dc50849c3d668720a345da2dc8d3b6c28f608a7142194b9599bc4a8ff415061669387a3c23dda4157211e37a4c4abb5660f2da21e8f258b9284ea64974c52a81426f358a159a1c2fa9dee85)
(block 8 16 13 0x235a31d49c5cc0c18aa182846b46227914e5b8b708f50c1468c459a9d17e4145098abf4285fa163a498851670f4380d6bf5b82bc258a476de8518a87b351e1b26e61c90d7e0a25b4d414ea31424285828f6a70cd9b850a157e8f8e882a1c234c54299a8f6491d5348e96ba6c7c3790347a4e1e33423cda444a0d6d0b0529a829d488854c144158a8f499118fc3c2cc4960abf438cd47b24334f209337c142928f82b353a20a4154ea13151f0bf283374785953d6d0b1dc8825566870b343850a1c8f11ea7669e43797e1bcbf8e9921dad108d90b159a9d17e8488d4985bc151e49492c14ea29cbf39c5c543058e862a4e1e1668711a62a3d9285b29742cc4193720b5359c3d0e20d4ef7)))))
(branch 123
(block 8 16 12 0xb906b64a9ea66f0c5438b313e121b6c150e535cc3c3250e17271dac3d4b08b9b6c16423b45cc163f534fbec8e9291071d488299bc4f931a9a0c106b94fbee4e20d53106316a67da0420e0a64862d4e1e9d66829c2154f058e862a9d922cc9f094c150eb987d4c2cc8ca9d92274359c6a9192854fbec577b13e3149b232a737894a849b192a7035a9ea60c54ca9d3a3b4769c5729f7dc0c538e34f95b232a710a2449f12a5389518aa78cd4d026b09f358c90c990a335b08cb15026ba981f63241592a71058ca7dc75f3795f081549050fa62c752220a4163291429bc50992050c1522b919232542245728537a1c548a12d58a2d50e4d905495c623af5314b30a737b8d0a9f9b81fa20ab99ea850e4dcb94f94c212b59e9055cace1e43)
(block 8 16 13 0x1553ed1e10e3ee53534d821e9d04b4e93ef55fa3c2f57e9bc195c94a3a3264a4e4bf47888d4caf89923a71a9afd834f9ac38a1e18c46672fb0c57cc3d1e1ac282bf7ac74b5a36f94fc7c4d8b96085cc3c4f8a108d1dae6a6fb4785f07d98a792ba3c7d89b4a5ea855f85cafca9bec6b73a4c1757e1adce2364e86b4cafc498b5aa6994ebed3e46c92a7592464aa9f2bf1450c5514d76b1db534f87691598d4e72fb1192526fb992635b9d22a7))))))
(branch 95
(branch 117
(branch 129
(branch 65
(block 7 16 11 0x2d7252122b49f0ad54af64aed24e5964b3b2322aa0e9b0dae829d16faabb64e4ec5c9fc26487b0a62a792c442f6d6458a18a956a74b2a3e8b1d1323251d7a90f14113a7115fa09fdeab10b18ea9cba5ac5ec756b29)
(branch 49
(block 7 16 9 0x47c9da3e58f072513a08594a6f068fc244793b92887c1847653833f8b14763e10f1f26e58497d8e4a6b1ca5c925359ff4e5d26e476c65567611e99274fe26c4753729c188f0428de129b2126b11e2c5321925cd0d134e9fedf651117292f1522da9b5ed04b0c464a226a11ce52e5e23eada0c947286b56c45da2aa8b032a828fb18bd24a4eeab414ed163a89)
(block 8 16 11 0x23a33a9c515524754228629ab7a2c746753a044bd97a9a8610f532525563b435390c1be3a21c19ea66f092a04be3789f338ad4e22249443a9c713f9091415ea9cce9d24a88ae4192872de4a47612109589fc8ea9eca22d0f5aca4869b04298a9123a8b948238a938c74494de50c0445925a9a7c37891338a90673ed4d3ea74086f13638a7c8f1ca4f837a1427ce2815aa9c2753e0e2b126c496a69fc384ea7d4e6716a11973a154210eb5538e52148ead4928a7b2a05362b4629751e37098495925063b2911d94aceaf92f25ec52831db196d23a6895592e5c27e4e1ca6f09bc7a1c505529f928bd0de4fd063aa7a9a74866b)))
(branch 84
(branch 89
(block 7 16 11 0x8521c154ae15ca623ce91256286b8294172e450e5d1022050eb520a9484cca5062dc3e8e576962574793c494993184c8894e9bc4489d3a95d065050b0919495d0e432524a5054be4a0299f53ab7768853444389d34c9413a6921e4a23c8776dec8e404d111e274d243c9418d1e4abb4ba0634ebb48718a76a05127f)
(branch 65
(block 7 16 10 0x23f291294963f3b2623b505afc4c829da92a536308517d7a50c5e9ec8b40821af42b954874e92506388bb417a612791f1fcc63b5252b8d5728906f47c82d0c9e1f43abb4888ed3aab48624a275ea99b08479ac5063e3d6ae4f13135835a3c76d849e3b43a9ec9d21d0c2f88f358ed41435a629d21d8e8a9f0f64748e9966e3d47aac73123b4394888c94ed28627cfa10b1146c1572b5)
(block 8 16 12 0xe51cab51192972b0e55085c9ee3221c8f2e622897698c2dca0d7cfe11d6294107f62d4e4a814d91d2de1be6e650de808c587a051618315d4f1d24a1015ec4492c154eb923a25705a08872e64a9b098d7eae1ed0b1735bc781bea70b2a658682505735bbfa2c8611f1d08763d4e43105229fc92882d4ef6474b95aa6c4745857a5050e45a98a72a70b105a9892d6e8287c78ed31ebd97a2ca660c4bede22492a1c8f1254385bd057243ade3cc713)))
(branch 147
(block 4 16 7 0x282aaa4a7fa9cec566522535b5bc4fdae871f)
(branch 165
(block 7 16 10 0x1091ca5c9ec445ca8e8b9475da29ae54763e6311d3f96f27b6b2a31d1ea5a9db0ba19115bc496220af114754e23b1f1fcef1ddac4951fb0ceee68310e24a952428ea4a533f89b42e6e42cc1883425228fa164f1254a91d629fd1e18c264de83222395624ca3c3796b8f90c4f41da7a713788f2b8a4bb5255b9fc8f91f2188f98c5e8bd418ea6f3fa153ab3)
(branch 183
(block 8 16 12 0x8373929829fc768bd416028b1297a91312150c14bd809110b3b99fdca1671b0c1469055e863242b156a2c20b214a6e618c94a0dce7f18d9428b114665e445451db19989051eac994841a0a9108373a0a7f2a62130189a2ef628689cbc44e0a42e631b0a75e8c97aca6ca5d111729450fee57684788b53c64419172182a24418ed10705445ca47ca0911989418fb949eb52e62228ed0c475ca9b0edc7c2c2629b4311d73a332f10510709648b32da538a7b8cf63b29166252f584888cbc44e5e8b80897cf5cb7b141828ed8e872c451d97864c1484c7653652e88e8e7978b309b5eae4418264aa3b0acc69d909fc8e8b31cab9908a0c6476a830528276c766e4f4483aa6c35ab44766e94a0c4455a11a60cdc598bd4dca63a4f04f1d4a64752941a2d6a85)
(block 8 16 13 0x768bd464e79e91988c745091976b944452914f1db289b5a99c394142e597d84afca6121433d12950c65da6303f886a15b8b28cc629055c90d4e24a8ed5c5e8b912543a7486111928a78e90d122e56b8f4d91d4bc4bf1f5323a17d5a204cea70a0c75214bf1f0b45983043e2c4dae6b78f31c4c2d5d24e97226c4957ab909d3f8a1a6d6b292b89942cafd8cb5ae6e90b594a3b439b885ac41c49e9f47a0c4e9094d93754d0e4752b13a21ec63bc188e9cec546423a674f9cf438f92909b82cdc7698476c46163073b136394de25476a850e4724a1bd3a5d0ed5b8504d29d5ea24feb3))))))
(branch 69
(branch 137
(block 8 16 13 0x276ab2f2174118a3153a494b956c44066a99dc740fdaaa435f2772f2769b1fa90a1d2e2ab1d0b8cc5fb411612ab21adc9552282fd1a31d0206a621e3755b2c9606f90adaf8a75b8b124aa71270f22f1d408549fc2a63a12d5b0b4785896f552b70f2221df2f0c6b79d90f82d9423aa731902894e88d42c8a9bc40e629d43d0e4c5251192b30b98c5481a2b1d232548979fd1e464a0a1d430f5cbb4909212e682283212832db88a0cbc96c2c8292da0a848292da0b16021495aae4ad96a456a7410ea1da752ea2f371254285cdd65b058e8ed2828e91c90a5e4bc56c76060f27d1028d11ead8ad9413aad4c92d2371d9dad6aaf5)
(branch 129
(branch 73
(block 5 16 8 0x84a048e8ad5c8ed35d8c4084704e9bd0d3b7a92913e1c55aed3ed725f1723f4d61747cab68687)
(branch 83
(block 7 16 11 0x2531d1029112931ae44693e2b44bc8d56ae4c613eb9c597c418408cd222f91b58c5ba743153a9116e23a9f2dd3a2536d13e852aab740bd43189f7d8ed4e84a6c2e911afb7aae4473b0274d2b709e83139310bd92c044be2a8e8835bdbc4084f19d7a893186293c5aae53e9b08108d56ae4be0f956bd4809252136335a748094312976d8cbeb9219251745cab4c687)
(block 8 16 11 0x24a22a910c547a7e122a33b3b63a274aaaa4c509f4097c1388f4fa6c4f91baaa1dea1f7150b58ac24849cf1d0b54d92943bd6de6b092c053a21c5e90e1f4eb252653623a9112c489f73b19854e769d05e9c5362dd722cb3b47c942dce78e93b87ca5064548acbc4ee1f2908792925848a5db4949c4b78ebe45c8b98ebb48b9179492f46eaa4944e8997ed06022774b173a5cbcb78ebd72e2231520214154937018acbd2905aaa45f0b9a192ec64dc76de7f)))
(branch 161
(block 8 16 13 0x296930b1748f949a04768ed4f8e91598abb63ab90855c842dea81076a9c74c2d52b94f92d20b2104ecb62309aaa1c8c8f51eab99092f16b210b7cb62309aa84faa4948b7b7be47c94f6b2aaa58b912d5edbdd3098ea6c0ed44c554e25f657a82e5da29ed6b71da4a476dbe132f1ea4dd1a112435cc5e3a216f91178a8e94dc7445ec247517a295f94c24253155b827085a3d6e42e2e4b2e84b92c3fadd6a485372748f4fbd48496a29d179b9152d485a7dea27c4faa4448ad2585f4fc55dab9418871da3b55a632422b5da5f1ea21cc6454d3dac8e856ad5eb172fcdd2763)
(block 8 16 14 0xf523a274b998a9c3d45d3f8948a94eba6b68f062a06964548ebbd7202f7ab148a8c2ef438488f580c2462c548e88e88bc76a34b7a91d77c6e769305c8bf2fad85c8dc2e5125f1ea6b8582e4de1598bd6cbf1d9b85388cb7d7c15b7acddd3171fa2768223ca903a57a5adbe829b8e9150bfc56832929a45e6225d1f2d7a91715220b154fcb4f522e50642e95cc2c7687ac544fa76aa24a2e62aa798854ba42a5226b17a549fd1f3b41d8c2d4e95c80db318a8ed14e4fc55d2b9129908538feb72630b8abd4960ff1d0a708f25addea2b6e95cc56762d44568250642f51ea275f216ef58a8276830b7ecc494887ca47ac86d658494894bd64243a0ba53617222ac57acec3f45395a857aa1d2753))))
(branch 75
(branch 78
(block 8 16 12 0x3f92c4751a230fe2b9272dc960970135acc11cca388568e277cecae3bca088e3bc9f2735a4c45e26484a70e557e4e1bb2818a648e6316e859412071d9d84f8fe35acc2064f4fa0c11c239ae5e10a4f4fa4e4e16e49ad45b92c4f9663bd2612763b7c9c4f85b9ad662d49927d063bc7795d273b8485b95c430fe2d62e2ba0c2b96a16a4381a4e267d12950e421cab58b9272027f1274a606631113e56a83083106995aa4e121213198324f4114193d4d2643216a0c5e2687102226b74387ec4ce9448a198c3a5122250b41538fd394f57d8b327a215ca4510e1acc6371ea0aeb34a8e51ea57dcb61898872965725a29e9663040af726b31ca8ec0c37651117c92b1135ecbdfa10f6510ef9728728b75ed2caad163a8984843a0c4191a40c8343b040ea83589c481add6a9b)
(branch 71
(block 7 16 9 0x1661655b172c28ecec4cc4c3f4608ed56adcae3d82e8b78492c2ddda0967f7acec8ba0713419f4629ca418bd20c4c8b1728ccd61067f1097287f7aadc9615a830ad4c9411fd662dc8eda415d6e5d41bd6763d481c242065d41c5e26912063d62644ce94485e9fc3a57a52c819acc7650c52048d318e95ea261218c2c5eab32527a8b32b9c5f69b)
(branch 64
(block 8 16 13 0x7aacc588bd2e8e914174a6e3a474ed8489320c53a6c176127d085a092796c743f87d418b32dcba917ad8c0a1a0b25ea276574183f87a8625753d95363145abb4428c984bd5270309929c5d418f94989320c175063047c95d276314e9b8e8f90faed117729db03898a71da45c8bc0d4e630ea15cb096a71296993e84762ee5a18b72c4858ed4faa5d2830c621d0a937acdc77862ba4e5a6841a9cd108953a6e3a27af90a772bb44d91d394ed49c0e27530be42453c4cc6498bd22e19e0af5226ed598a9a0c2592f2553b42deab31da8b8ed12d7ac045a8ed3db942713bd88ba1453a6c4c8859332d8b94129b298a89345c59bee42f514e18d2620c3b50a932b87f29c4d929488ec27683538f53bd26578a897a525545acb63b43b7c26c61294398c136574185f26cc6a71ea93a1210e19612f542a4e0745)
(block 8 16 12 0x5ec54fd0ad2e8a718a3ead5371d11d23ac53b6c63ee07090859f6b3bd9414760622f032163150a42e8b410ba5aa2f2d063a1beec6f515f9591d0b58ea6ea643ef6424a4cb50505aa6ed684c74938ad3463ae9212ed07d5b93d12b2d2e9411d32d8ebd6c62b47ac7456bec2d4ed8ec3e0639472ad42068d8ad041f293b591516e81bf683270f921a4e0e994dacb714374c5ec61f2a70b7219f2b54dc7429c638b8571657ed05f21270308642cb74181d51a43499f5db1307d548e95888bd7e261f4b124301075a5c74689da2c5d23b4a7388c6ca126234932fa9c45d1d3184cbe526a116e3b48bb94be29c9948ac4ba3e442c740be34ade2e3e50e3b532835abd66e65))))
(branch 63
(branch 141
(block 8 16 13 0x49c8713137905439252a2f9af9050a937c7706494778a8c15eb1db9c4c438afa4437848c9c26a714e325423947c9cb093d53a132a7102a11ca7aa742687819ac1eb1d6888ea361257c72a124762eb921d421cb430f568929476139112b98927a18911a25911572865488b945cb33105789a3f22b12e9051cf1d282e50a6a191d899253d48acc676b128239582898f924af51eb3ba5844c2e6f0438987cb94a6871ca1824f3e8e543abe4793a86ca20ab91de7c96439d723d47cb04852cc747cc3c1eb273db956a9311506295dd277c7522214a595c1daddea24a9d09309d339bcb77a9f4688f55ba464e122bd1de7acec345257ac16261ca192f53e87521293b25faa1087ca5de24b050f6c97aa550eb3)
(branch 129
(branch 77
(block 7 16 11 0x92b9d0e8523c3d64a12d1e99132431f63ed0a4ca4c7aa529884cd14739eb298483946a717d8f90fa8ebd64a2641d81dca5066f17a4ca1c6485f408408d44390d3a1b5389d1eb2506d40872a1d7b093ed736511e18b254c8bd0bd3790e9d53838a057207137af4994188710eb921a243d5264382863a432b8755c894ac4588e5988e7948e5afc94fb38932b5)
(branch 65
(block 7 16 10 0xfa4abd410ab12ea443d52a1752224c7aa46765495c7a8f5588630913d67689ac4ba8f0f94c89921e6486d625a8990e9379325d04ccc4a0c9cdea748a747488aa3454a3c5e1745eaa452d6ea73893b2771d0952e8e953d05ea2347487d31839663512b83b6635125ceca1a2eafc4c72c9d3ab9)
(block 8 16 12 0x489bc1329d25a3c5084ca9ca14088ba76e550cf54ea1c1bd22554729010b28516a3b84901555ea874e90c325222c6b9a2e3950a5f0c8a82f52ea45022a41b8c52f67691478cc4c84385ca26353eadd3a16e5f13ab921c21d6e325336f5385391e990fa23a7d1da879956e2267d47a7462296a704aac4a9479f41f299408b70e97294b23f4180a9d3a871ea23ca0a7453bd63a162950a0af54e9d72ae4ba2a42856e2e687ade269d1ca08db0b94879cb134ea1c29c5ba75da8089d21dcab94498c4e9424389d3d47a8654ea143d63a475ca715c8e51cafb0f568e44728496bf277d88e89ec251d72ae491c8ac4ba474a0b94729133890c728da9392f47527a190f89ac6ca2656a93)))
(branch 147
(block 8 16 13 0x1f6e247523531eb7b01231da4acc2c2f548a0e763b4509da07647425ea6f49d8c318a0a52471cb5f499131ca932f8c5132f50fb59dec598b3498b31ea93af8b35b975221ca63029a5522b3166053329c5429343a04495661c5261f2fb2fb417292b12643093829122cef60c693b1dbc242b1394496cb1d7ad4cfa1833b0f96893293035a64829bd0659dec2124b07ccc6a66f4196623af54997441966894887298c7c96a9343a742988ed2d3b318a08a75bc7c12d58a74c137844a9d6eed063122b7b1ba5063d4e5082b94f52c9742f4de3b48641421bb457650e5238f521a1459cde62e56c11ca3d49587dcbdcba72e96354ecab111d76838bb5ca4b43d4ed2c9bca09dae52381d5da7b5aa8526b9)
(block 6 16 9 0x9b23a425639d88fcecb776a0c52ea2455de9362c09b9dacef647450bb42e5da7dc541f2b541aa6c72923e2aa598dc3bda21276d5ccec0a977c9424ddeb52ba6e3a22a9095192dee2753))))
(branch 51
(branch 129
(block 8 16 13 0x27644a740fb8389a3e8f07d54898aa6de3e4929f2898fa1c11d13ae5a0dae4e1374ea448995d4e2269d0a0a74a9d564e44c44d3a488d4aea7b28bd0a9be63e8724e21ca7988878fae512831412827dae44757a0e55ebed72891124f872c74de4dc8eca64a4a44c5ca74ae613832b83e6aa1e47ca249fa089f172237dd4e3e15c172714684451d469c53a1b0bd4e83951a4757a9d37872a344951d13b3b72af4ae8927d4e9b040846a04575384751b3b49d0691152872e84e84ca35228304e9f64a38a6c093ac522991391e3d50ead062a05222442458b3b26caea7b288710e17a874daa51221c4908fbd552234208fae509953b1522811522a536184c548a3c1e941555323143ca661215418a434c91d133279da9d221f2a943a753e6b)
(block 7 16 11 0x4a41d329b1cec779f3130c621d0626c43ae421d73932271521d6c5988ac76a71f09f438414fa2b87d0a992c16be24a4c9f4b915c4c8f582d7c46a78991315f4a90b4fc9c829137784cabe2753f2744dea7d13b2b8573d91f4fa44849d27a9130a94c880aa64af5828f585a1d671b))
(branch 77
(block 7 16 11 0x11505ba2abd988bd5464ae52ca214c19659da74c60b784a44538715ca1424b535be96a0a757a307251519d96e47d05eb1d0850b7a991f1d7aca427725729376288e932f5395223ec5b9bc4791d193253191d94d947291e4756e894e84ec945253b1d252b72656af9)
(block 8 16 12 0x64a04324ad89a24276268fa3c4891d12221c9c49deab553862a6438875264938a0c76a33b4ebd409953a764e49c7113a2651a239da453e6b1558e8e98c8aac7448973195382748b9329111ab99883b6228bcde86a7898990995396a9d16fa9931466d69113738972037ad6234ca74b953a7c7ad7e4e8315a408e54dd723b42b636f50baad74b988ed3d6ab1d23a46d93199d84953b1116a15192d4e331d09d50e624dc9d7ebb45a8b54e8a0bf522f923a54e4af58987aa153d2aab2cecc19d43c8654288544c4dc5abd50a6504f9ae4a5aca9d55063e6269d3e8994dc46bd42e88313a75226f056a76aa2cac97a89b89d72e14446a75576d7e4e93)))))))
(branch 91
(branch 69
(branch 65
(branch 92
(block 6 16 9 0x1a47547b34a1a6c3349bc54964c67689bb48989fb19e67b90b0968d11576a9e9fa183fcb5d229ca50de52c2c294969f47c143de6209689884d8c719d9fdd30f)
(branch 71
(block 7 16 11 0x12d0578a9059ca448e84767319a9a94488859654a29d9a212e95e8a9c6466905529fc1746552a9c8e91d8cc2da24b2868c854e32cd5686f08cbdea63f216471f2079df4e2cd888dc7a8978e8ad1ee971c88cd4e124b68d3c8c8bd295d2515652522f48aa9632e9b185ea4458aa6cd38812cd21fb45057acec42d4a216ad10b8ca22e95e89b8f982a9d9b13)
(block 8 16 12 0x19aa9b442154a1bd9aad4ec0de91568528a53a9fc6f68d8c335de3a4878ef8c9d54a50c2a9bd5a5392c778551627537a6c2b4de0fea51b8ef046662cd37ab43d50b2b8fe1eb3137b469e262d13a47113168bd6763bc43c7adbc48946622f5d26f4d842c9625279b4479a6caeef1d210c74c4d520f998b355a122cd1ea1eb5385cc5366f9b99408a95cfaa510b52ba41bdd2bd1258292d28b5507e14cae7d77b353621647099669bc538f504c90cde1fba6a73b14a3bd9a1ac669c67614f091dea5b18dc56e5a43ea61bd439bc4da281)))
(branch 121
(block 7 16 9 0x25c4ba3c414de3bc58e5a8f4bca462875dce8618acd24a9b092b14deebb1cdc0e2c5878d619a4b479fc688ad4d84d94d6a14cfe16b6b07e0dc2758b05b19bc23d4a1de3743823c27d0f1f2d4da5cd76f13613a2758b255a82758ab92f69b878628d66fb789b2530f0ed38c151ef7)
(block 8 16 13 0x14e4749e3bc8f06b56a1c7491d8091d8ca6d2e26f0129f1d0911452c93774c749e26d3e26ee90f74da7e328d0ef26f0b989d61d6814a426dea75c1475937779d46692e3a29c9b4fad4a74322e25d5a47456d4c2b6aa4748ed96a70b9b94f22a1d371c3d4ca78ad42ea66f04ba6dd277a049e9da11ddeb98c8538539ba3c4786b4e90b4d9bc4099a3acef13785ce4ea29c9d56ad425a6f8e83f85a5c2608ad4e6f0b139515159ba9c528e94d9371723ea9c7f4689b37c1414e37cdcca29d3ab51d203f4ea6c8f85a5c9650429e2c1418eba48a91d75b1537530eb62854a3572479fe1f1312e29652e32f74d8eb1ee13d9cc5e6e4f03293e4f9bad4278ebb98634db9d4f03)))
(branch 75
(branch 102
(block 8 16 14 0x4d95b478ad9ac477b0569bc424b256a74d610f4ec25364325a0652b85925cb51e10c07117c476b26317b18b521cb55a4a47ac2536f31e6275ea047bccd72d047bce5b175690545c2651e1650f4ec258a631620a51f50309262b5778f70579bbe442ca42c4d6992221a5f294ad55a3cc2fd8c3e821cdceb31153087312b82b9fc9897c1fc761ea7f2c93b7790e52650be23847a18779ce07d09aad8cae4449391396a5247527aa893a7e865921a044b67653c1a4967fa58464af5326e4a5ef1123a5892ec68f68a0c217057a88cd8d0f7b858ab50523af38b83e98af7162404c53d53b2d1ef198492d0d623c813f93f0516282bd49687f938b14182b92d1e0464ea4b58953a7a0e52f7688d14647aa3291119474ef4882ba44418832b8b1358c442d22439b994589093f84b7ba3c1632d7aa75dab3)
(branch 104
(block 8 16 13 0xfe7ba3c4663a4a51d84854c471da7a26e3017ec72d2b852cb51e23b1311d0eaef5ad8c4fa9a213194142c8c51ee132d11d8c87f20277c265a45b1a95c66b03a8e3379fc89909b195c424491da1d4bd80a3cae4b292315c66b3e9090971d11d84c64828ae54d130d22b865408c571cec867f488690968d27f21a050eb316a17a854895326f030851d4fe1f4852fd8d4a1f43b47d509df37069529633ecb5ea3d476bdc1a41c8a50d95cfe21473963310b118ba4bf6325a2f84b15a694890c7a83f5ea3d6c7832bcdcca2f43d4be54e9ef71223dcf30b554c5aa7ec7093e91d0ea1d4920fa492fc9d4a57408969ef4b0a514ab1968f53de963de073b0259fc4295d2226f535282c47a0e92c8e92d58985eb6347937093d8d6b0920a1e6692655a9125244d638e92d22a3a63a5f93a95c683)
(branch 98
(block 8 16 12 0x141426268f11e4a6122c6a15282cc751322703252a090938d8cfae313726f1714a4e84ef60fe56a1c8615b131df630fa8484fd8509b1a95c66b0ea205092b87f49c7789984d8cde44c15b13a7dec779010eaef4661363359090ea424ae0eb09219fd2242c859ac8587f42c868143acc879f24a4f97a843bd513113438e3489be822269113a719142267f4894b2f2b6228e509a814894b1d8b8ef2033b207131c644d1e9121e35a1e12630263638e935c638e261ee812c6e30d671c4c38e262ce9617a3d4d6b31f2273058eb8ec66fa083e66e1bc10a611bd1a3a97e3ae303590d3a4851d71c4d6a43c46c7418d7a8f0809ad3a71c4e129b)
(branch 96
(block 8 16 12 0x3cc830c64dd4afd02ba0e1e4b626ed1ee15e965043ec247c906b50799f6821067995e1315b1a6c7990615c3b4aea5274c622663212504474b2ed4254a45d0389a0d1e1037e9ca3ce3a2f4a7a3aa5106e53ed043cd054ead44757a2d5e62d48f35c2536e90a17289ba854a1e63ac744749ea104f4243f88f2cd8d42a5359370573e96a0fb190b5968748fa8f8e9654b6341894cb44e879c4d0322a3cdcb633ed0411552d8e5b0923a4188ebcc1f27d968f38e966c6b54db8c21e169585ec26025162614223afd22223e3ae53ed3c4dd1e53e26edbd815d06bd0f75e93b4883310b091ca3bd7a7d4da3c3a8752587d425369d23a7688e8fe1737a584b68a232898aaf4b084ebbe5aed21c47823e12769fcc60eb1d075a78690fa7584af43a89b9d63aed2ba4488a3a112bd0f73bd7a11ebd729f682096bbe2abd84a6ec6b3)
(block 8 16 12 0xb52321d541478e798a2423e2a1e68f84c044b5377983095d067d085c4d06217131ac426c68311984cf4505064c91984b954a0f3729133588329441b94fb411134ead41076f2b8404d29d35c2536e90ed41808661a0a6c3e8c2a506f358aaa624b1ac3e95d0737328ed136f70833e9da26cd7371da23b4b41c2d1ead1021ee4b478ed1db7b8983f9ee85a050e1f4750d2184b23ea043b4d20fb4f7281d5da1d4fa5725913264c68f48885bbc464aef71ee394ae3bcd61e71d1df4b0fa3bd126b37d04101378a5a03659684062a898cdbcae1129d359457bc2536b3)))))
(branch 63
(branch 115
(block 7 16 11 0x40d0b0a529c8ea52a182f54f1d7197e062442254e5f3181bb441bae41395c9d4b79c6bd8e85ed0499139769c6530341d8c3e8a54f82728192dc69d3191d262283498e8992e61e191a2395055c8bd38c0eb498e89f2864ab9819c5073b18a42d0929cf6252a78192524229ae4c6eb)
(branch 135
(block 8 16 12 0x75a27030eb6298c75856dd6c53194c3b4e247438cec3887bcc452ba6c6d194898d8c426c6e92762263a0eb1d508e54f9c4153637b90944dd3215ca0c07d1dbad721f4cd13ea091d2d2b1d0676506beb94e88d98c949725303ad72cd21a7c316822e438b16125060a3dceb928534ec9e1e654dd7251ef0966a74f208647ca439486b94188dd04828928a69d8e9d44e91b0a0c94a6b9a5bb4474ed949138db4542b3)
(branch 130
(block 8 16 14 0x911c69f02853eb37591b4b43d9669189d8414e6b4681ed22d150a148f893ace3649c222ed5c823cc2c55098c47443a4f617b85390c531e68edcdd624f1b0484ea9d29ae542b30fd2c2989cd3d132e5c603363aeb4e8915bd423ae267194c2031b89a9cc649421d3ac50c575dbc4e8d18dc4c2863ae3358bd174eb07d5e9644950e2157207d7ac9da2a110a494298b24593880c7492c9d9a07ea5c2c89921939011d25d1bc7572334fa9d1720f54eb34b19d2b99384e8ec5cb35d69f599bc6888ed2c2349f2cda3635c8c9a776108d54885ca5250fb1d42d8d1e2e5c629c294bad12c22a64a505ea42c23552a194385768ed1db7d0ed1d31dbed2c7691a5286f4fd8c76050c2c7f63b7ae64e83)
(block 7 16 11 0x5cb945c892ae5674b10971876ae69638c719ac0d4a6b33787294ae307d09f1a8727576ae5072714a2cc94a0dea2941c67d379ac528a571a0e4ed12520bf393189f3591d17263a58a09132798c13a40d050e6b37b144f8cd37827d4f03a58798e31c71b3e81dbcd0e086f338e5a6f3587483eb4682571a258e0634484a5b6352b8d06b5))))
(branch 117
(branch 33
(block 8 16 12 0x3951d12542b9c2266f82842ce5ce6b15a122879e566870a61ad5a105899bd4e7b29640e1e0fc286a74297dce1034eba56a9b0e54289d2728d27226f1d89a14d60b33c96a9910aa1079c9cd69d4385ca84ef029a46266f3d84ccdcb512931c3c2fb9c538f5204a74296a204b592ce4474bf4b039e525f53c0d36c5059c464a7694324a0f6eda1ae443937495363db148b89f53acc4e89929d8a29c53a7d666f8281be32a706f4154e7b26d1a0a781c9413f433dbb5ce2b49f11aa715a27d4e7b0c594a6d6acd)
(branch 39
(block 8 16 12 0x1ca5cc14469666b06559a1c14d522e55a7b0b94690a1d2655aa6c4d8631ee9b87835a9dce26d0311d50cd6635086f137090a0a6ca611f4159c2c136b954e820bd4dae612f710e227054da9d221ca7b034966529b5ab140deb323af3828539ae2e1372915b54e1e265cf111ea13f5b79837a3b1959c164a0a623cc6b92cddacd1424788f35844c143b616a120a8f0d6378429bdda9f5980f26f358828a1a0ace163f1259b8f78789bc76de082a24deb32b71311382c96738f40d36c1)
(block 7 16 11 0x82a04e70a13781daa1379ac693184a61e79285668714220a274b219b4b43ca67959a3c3b50b29d1a03311ae72fa9e0614f7316a3b473a9d9b4329877a7417cd6a1319ec7282cf1e6f21f259ca0640c5387394f653de4acd3c859bdc4791c5c91f050f37bc3c14f032fb9d0a18c7bacc7b88e850e722679c164acd4e9052f43a8dac52756a9b)))
(block 8 16 12 0x39c53a1c474f98991338d828f0ae1bc5ea3313719ec9296f212e311da0a36328785bcde570879b84e88cdea716d13d8ec6494a275f37892be66ee35aa6c798f3136e32a6b3af8b354c10f5359ae61e38cb509dc75c626cb379c1424a9b1660a6cd4dca5e621ea70fbd89b23a38cf64dc6606103508b3a9a3c8e8b3928632cd822067b24a632069b62a742583b54253438b340d362cc59c748191d23b0560a84c6b9a5848b344dc3c2b52229e465da9166a0c4d8464ad76a4487936cd4195c4159a46492ce6be2cc68cee1e40c9390566a0c818b3282c524acd0fd7e8a20c41d2c20d23190f2166cd41c3ea6810b1a13191035a9098ca6ebee3142142873188197d090be23aa124b050fd2d0f4d8ed1db0f10a50d1b0529e3468a9292925aed13f258289f19482a461ecd41ae486f7)))))
(branch 83
(branch 100
(branch 75
(branch 71
(block 7 16 11 0x45c3d51340acc22f437f94111772cc626632761bc245ca33058a3ae58998e2e1ece32ce9e23a47418d8ae58bc4c277b1298e88aca5fe474f7394c6394475df091ea5686952ac506314e51ca9122acd08aca676f559d8c7b8f72f8e57f8ef22a7aab47a95a1a54ab1418ef19a3d5de4b0f79bd3c7aced674b)
(block 8 16 13 0x11d09b62bf431486ef0c5b68c52a606f518a829de728e58491548882be4ef1c536314f90e31d13657df31314240d8af59b8b509962a4462a6c5984997c9b62884a4c1bd32b326f033ebd65281040d8b1d808890f23eb15324048e8b5898791054a1cb5110337be536c53d83e4f6c51fa1e4378d2b58ea6c3db355a9d0de4ece21c41f99c863175b09962eb66f08645cae2434f1f453cfaa919decd64148ed3cf61eb4123b7b1ca396c23be968b9011f21f33d2971db2b16134331872a2b5315f1f872c9ea63d6621cb09a1e4c7a91924efd3d5df4b14a0fef51322d4ad34bbc2d5df19aa9192d44264e3bd6b1d454e5a1d8d06ff0e51ca4550566acc8e99a41846d0c94a2a8ecc536b5388633344db9498833653434a890aa454d8c4a64e58ebe6f3ead4f645c26ca23dd4b1d2824068626c4d95f505fe691370398c555ae3))
(branch 63
(block 8 16 12 0x20c9da5e8f047ac50657c8759ca44a47b4389911e4b41d4c20e3ae307fbec7e3ec37b8cc63dcf51eaaf9637dca49db8d6613a3d5ff630fa990f50863ec849eacdb18fdfe4c4fb719c5072710938cc610c1edea439bd671b1f65889b20c94bed523ec5ea04e30b50e398c95ce43062b9c58d7354deafb409ac4d8fb71a0ce21fb010e72f89d39cc64db153226c46deb4b0cd2f90e3152938d36e71362e6b1bd47abf65218d3a4952971becf703)
(branch 123
(block 8 16 10 0x126719bc59bec5988ca1c4163327a984798c4388747acc577b04450e8f5995b11d40882a1d1f19418ad2047aa3d274b04995341ca5ea38c6b29e830d641ab63b030e3378b37d857ea7270c638c1edc69d938aef64747dceca9894bd69a8ec9e06444632624a6322d622cd1298cbf41f66f94bd43142d5ea62d04de54c94dae6f1db199c1acde07d7ad05061ea9907aa4cbe1ea9393dae6e4651d29652c49cde3af51fa8e83dc75eb411617a8f55ac250223ae523acd15f66c25c643)
(block 8 16 11 0x63226b32be44d661f082b344759b3120a7d8991919a48a3c9dc9c174fa5551d58c4cc62a513245260a9479a4153051053ed7dea20a8966c9c13d54d4dea3be3b13599bc4e881037c4cd69d629310e34dac435a4446854e76fb09f1b4fb27418395c67d1f7194dad4e210e711f663162fd1c69b0aa4d87ca6dc6b524a7e892be6229d5689bc6c7d882f51157d90120b8c1394090488835a053ee562a44aa901084bed8ae5209250fac5396229d07b668c52527d8569bd069b13b4a52f7dbd67226c4da4f3713688a644d8f5455f73b4faa4cf03))))
(branch 98
(branch 129
(block 8 16 13 0x344688eb8bce41bd5b3113e27dee26dcb112029494d295f224f1145d295acdc5c91d9482a73d46c44a9c741ec8f5163a949bc4a6a654ca9bde3a97b1825cd72704bc744ba3e22f711e23a8137bae9a1d74d066a369a4f493d36a7111d7299bc6426f45088ae64a24653632f9110f5b0ca43e8f20f97298cfe1729f1e4a145c967608d4fa04196529124a276122b59b114d8496c33b1435ad3b2f15a48ca42a36b978ad949ec4bede3e5194a6d69393bec4753a0c68b9d91d4ec11d5c9ec633fd8c6e252572044de96a511d8da52cd12618cfeb92f84ec748ec05d64a437d4ca788ed3c8b63222496533714f8e86f0f67f92a7536e7)
(branch 89
(block 7 16 11 0x2d421e96378586766f748414de27e97275a833ac63b7d9fc9390e092b350f053c91d1370ff4b8883fd2e0a9f029886814fa1d6af71022824393e6e24c80a1e9609d8e9c45c9251753a0ba9d3fc049599a9c99cde24c214ce815a9290ae215263950e4f08520a9923ae5219bdceeb08f0e2930d61ce6f7283333a642c859378b55845ac4cce813e847a6489a4e20b4d47441652fd9da052297)
(branch 73
(block 8 16 12 0x24e4282893740c748e91d72b9c2e6024745ca3b01509294151d73aa4ba3d457e2f050b92184f23a6f7385c96472a0542a922e2b626ec64311a4f1bdce859c91d27258c6f5490c4688d3799c26f29338592063a851ea8eab56aeb0850eb42ad4be0857a842cddd6779948991352dea122a916a8575a0466424908ad94aa6f57d88704fa7917b1c748289eeb73a2c89857e7271132853382ea3a6715a8b9486d0da857f821a8ae51f623ab54299d023ecad0e52025697532652960fb2ed85ca2ca04468b50e24c8f5ca033378432f9c43796a7b2c84353c949f67156bfcfa19d090f695a123e43e97e6e650be164673d81f964174b2673cbfd4a39ce5038cc4ae17d0239c7fb94634f1373280fcbe851ea4650a6740ce52297)
(block 8 16 14 0x7bd3475c141fdfe3310e61cf61295ae1c8287f9ee3b6b75b9c439190ad27a6c56a72fb4590920b1d15a2025f4687dbe49d0b25f232a584ec26c6ff5297423aa511ecd2f937394b84be32cd4244862297bedee6310575897c048f4584e8f7052824663a095d7cf6b92a24e64e13940c764b5382bacde27445a04a0c64939fe4ac9e9bc93ba53a7ac152e2bf41117264de45c0b41f4691e330bd2aa5c67b53a791d8b9bef6972a22ca54ea305a09592e7518bbac4f6a620486151a9d05d69b15f4b98c438662f8b52848b88756a348616aad4d88115a8723a0cd1a6742a2e6f13))))
(branch 94
(branch 115
(block 8 16 11 0x15a8711da79ac9d89d21e868310e21cc67183e97f80c9480842c063aa91d24744db8e02fd07bb193643d0e067f23e06f5c91fbda0c669534a44ec76069bb6866c84b3af9292d63d94c7692182df46892182b3686eb0ad58d214d858d0a83668456c690a6c41b34ae13b41a94404922ce77094091d23a47506a50d190b353a19a4ec2459642a18668fc8499a63152475de57b1a0dfe9704d874d6c871d7183f43e97ccb0314a3fc7497d36e35688ad6c31d8c057428e29b9081c6629cc544dc163353052a76762a5037593c4d93a0ca69389fd068b)
(branch 125
(block 7 16 11 0x9b0df3b222336c24f11966a5c4ed9a4c5360a9c66c3217fa2cb183fc97d0e7a890fd59a552f2b2424f512232933f5ee1ef191ef11ca826d16830ff45b8ef60ff8ca2c0cb255caa4baad1728a87113b49d724dd85122333b29b272e849cc64652741ae49b2784f6428ca94498930de8522ae40f293232a0a42452c5724f7b89d262ff136294c6242ff4997d2ee5)
(branch 130
(branch 142
(block 7 16 12 0xa7a4a418cd4b87587945cdc45a5c45a0ea62cc26ef73725c729014d89ed0dd683b59411d645a14599d6b51d2205d68309b42af697c78fc419ca106b91134ba95d275c5c0c6e94b8937599a50c2d683a188389ba5161d26720dc6ff1d2718e93f4a9c9cfe3a52e08f5ca4c47b8dee54c1f6aa4edd2a9092a7a8524a7159c9dd66f)
(block 8 16 12 0x74a74939d2970cd92a428b0e23a4a0a4292a253aeb1661c6599a4a09438ba366e052a064ee94b85c9fe8f1c6e924e3b59a75accde08b5cbb48ba825064ee90fe4091774917282b350d72eb41ce437889c6cfe1fad14b92950459c943799dee24d430fe49682b375cac4e4de0fe6f226485fe53c90bfd1341a2dc6214499bc8f8e3a7b3492a3f3b7b82a76da19672106f8dd04a988354c95d7011fe4648cc448cc06761bdc623693bac3e90ab909711f4b529d633a088f0de506be5f242e33d8ff24f13137899657fc04194aa1c4fa4e481275d33b1fe4db8d1ae5))
(branch 90
(block 7 16 9 0x74a9492bac3fcde3fd2f191d63adda74cdca0a2a1ec75a55da166ed1673733cac7f8cd76888b3525759251df152222063274bb6721c7152620f6eb92c4421e228cbb6aa832962ce32759110ef8891192a247783ebbe2319428ef07fa0dd677c44e31d0fe2948cc75c623a9b137191d643acce24c44ed044b93a26dc721145a0c64419270e29b4ec45d2e5)
(block 8 16 11 0x24c3a426e9b72ce50a45c669366f33c0c042ac4df1da291d72bdc7b87fd55d28b11e2e5372768e9c49d93b0df534daa5ca2944da76e5748aa9112233711a717288f252e374a149e1fe8e9628f05d2b9620e331a99155562619a4c6773947bb47f84311d34a168a2042a89e4b52ba5168323a23a77d1449d1d7b91da29cb37328a1a14e92723de86394afce5d2a50837282eb948b3d9f50220cb308b9bc4c2a7159c96323a58a02b377825acdeecd02047e4b3183193941a069a23a639ba951e1074b14faad8c9b937116a58eba5fe97)))))
(branch 102
(branch 90
(block 8 16 12 0xa111941ac48710e19d623906727d661622c4b9a58fc718e34fc15067f13e52a6c27c829646b20da220c41b45728d08a34888c4c8290589caca5a2e44eab1d222292758ce3ed1d45ae60a834688b1c608ad55ff3b418ef38e3a3f1da44e561c7378e9456271166145f64460a25c899667f16667958b11d74b1cf290b9b5a4b058e894bac8299c5490575bfd064147f882a0d72eb059c14de6705c9f5528b050bb4e75c892a4305719fd3e7b0929521a5d68314622145f209eb93ac2e93d514e75cc0c81be50ead)
(branch 88
(block 8 16 14 0x47423506f522e3dc94a3ae33691d45da2fd0aa4293908f52965160fa8508b429553e45c31bb442a44459720713298cde45ca6d166f1d46898c742148fa681666d42d363a28b4f49652f70a9a28429c5da2e4a2eb129172ed8a8ad13d31a3d4a53529234289c50a8b418b30c6a5252a29948a93b0ca42acd1eed1133fd29b995b4a676ef0f78e86d3442ca95fae34bc64718835088aa0da21c68b11619468a651a3ac9490990d8cfe83428458eb2e888bb450dfe9722e72833894f28aeb0e2262838aa5c252832b92971a2d5ae711e25d663d45288cdc4a98a85d0bb157aa3c85488e311e358b29e5360634d9e517035688f0fe2e5371101fa5d32ff12e25ea622aff11149572f71fe8c82bbfe4e97b184c6e2ad818153538aa3cb09732545ced06fb)
(block 8 16 12 0x494d2fb15ae70e748bb4318911a50654c23cd2f780c1444450bb476956321da88c95ce152831ce22dc6419ee0a9f1ea273318a87bd142731531843c54a2bdd06fb085a2b9e2210a8b11742c644ed06214fee78e876a2c7f93f4b07b75b9c1179c93d162727b37c4c1173780873d0e3ae31da23b217188b39e86630a1a3e0df4f4290dee0ca4f2be4e5fe71458908a176915d68382a34929d6096917d83d9d68376832a4501020def015c88304f388fe65489a47b828888a176c645083dae49d2a89d2e4ff054f8fd1d62a68f2c7291292abad071903fd4e020fee3508a5bdc9389f3fbad070525e25f273fbed4ab3)))
(block 8 16 13 0xa53b4455da3ac37bb51e8303fa3d4a3dce347c4991920dee8f46c144a51d41871859819ecfe1063dbb5d6e71222e50e54854bd42a5ce153258cbadda20af723213f2782a45fa10620e3b192143d8651985cd2d067f528554a975b9d3ab30a94f857e82e9b69194ae0a0b9889c47c8b69fc45dd298a3682f54e859bd48a849ae4f9828a1a4c49dea75acccf2b081598214da2c4ba7f20a8d528f512575d550e8324e20ab93aca1a2c75972a9083828855290e7f2e88d8f71271b9394395c151a9fa69311df7d0f754a3e5d3e477973155688324c1aca27ca343d4b9548f52a47e173432a454d0519948a91ce7ac841cf433f8544def554c6e0a7b2a2aa91f7a85947cb35c88b45c42692349444f8b1458f540952536223f759c63ab5)))))
(branch 79
(branch 96
(branch 69
(block 8 16 13 0x10574a6c3b60a31f0b9c8438ed82c2c9eb90469fe0a1fe8588e984fe3ecd70552a847688e9c46b0ed8a9f6a5d6c1ff2d476962744d90eb925aff9cc2c9e23b0b42ad4275f69b8a53ac67031378ea2a18a9d052c75422d536ff3fbcc4790ba290b11a4f12e1fcea9d2161533ac2c8e8f52885a95363ad630ed278a993e723b62a7f1d62af394544dd4c8ad8e0b0b5ca0c2e5fe13ac54ec0daa550830f4b8ea2a8d5cbfca6314911017f9015698aa53587592462a04295423cd5aff0ed4094a56903206490464f46ae4be93)
(branch 75
(block 6 16 10 0xa568a0c7e9da314849097ea5522b312a4183aa0d4a9d2223463a4b5491f715938ad29448a123cda26b0a562875509370e269568b516ac50b5232ad236aa3e58ad1b197d26ff)
(branch 63
(block 8 16 13 0x528ff73c6ca5a6c2564e49d3a22afb3adfe3ecff4dbcc254b993849c90bfd42a51ce3fd273791d3b4e78d91d2e24f60b2713b3ba5ae4a63fcb94da4c051209d54a444276220649d5280ca949d28cec445da4948e9da3b56b2d1dafb939d43ae863ec93bb43a42cd864f633ac7647cf70a0e15db27a9c1572831277d96a09543bdc76baea60928aa6f82bad3a49c84a1c4959249492942ed82bae36314fb27a93ad474887ba6771d14207529ad50eed03c97469a08c523ab5b88b568a422d49d29e8edc44ec843ab942b9c84d934ed8a8b50a612a6f2d4772d1ef1d0e95a94b1bca69d93c1572b3)
(branch 51
(block 8 16 11 0x47c4dacc1e6b94d8ed1e7371369b8ed5cc56c69321e2cdf63ee8241426d66fbb082e64e9310eb3a984d8a9cdcfb93acef61ac5289b568235366f49d729305ac9e6e2e44ca0a9b7dacec6f716a2e5363b44d88e47ab45a88d5c820a8d47ae4df39076b44d7274989527a7110b73a746899237a3c41485d4d1e3b573391ca24e0a3dc416a693afc9d66eb043ab4f21bc463ec8d5c82288d62a944eab4d626e4eab426c769f68d0dae52703)
(block 8 16 11 0x15f49c378b37dd8414d2621d675308759843acc52a0c3b60a7dd664f7b2125c88490516aed5ca1d663cc76adb53082c7d7254df65117220ab94d98393d0d064dc8e856a75fb3b0b320d3a17c83106575cc9c2cd729ba6d274b15f9385cce5362d447ab43791e48436b9498ed24f450f20715a95e4e3b46d37ae50615ca58992b59221d068f082a0d6a20c82c2ddab959bac88843ae64a8e88eae5538f8870def70b5438de5711876936fb11e3b572476a71f4189389b7da3ee914ac511ead0e2478a54e89b49e6e230ad52a0cd609d929119bb144793aad0be3b4afae3119b8754eae52703)))))
(branch 98
(branch 89
(block 8 16 11 0x49c4308727a143d90e21e9603ec95728721ad4939373ed0a2c658cd6334873707b93bed6a172b52a71f1922d5723ec84a3b5371a6c2e6a61cf538fcee1e3d49390e8520a7aad636670b90b933a6c3353a3a573278281d9a443dcb251eab904abdd9a4e92712ae95cc444d93a21cb2b35023d449dee7112ae95cc156a49cf51eb1b136e3649fc7a8957b8389bc444a2c753a0fb8ad8dc60812bc04473b0714ea6f273e85712a1f6959399c4c51947676e3488389fc3ee166710a308953390d0e97)
(branch 90
(block 8 16 12 0x2787fa1cb926cff4b07fb9cff1b090ab6f515241672b97da2c8f835a74ff3f84e892b366e6b1379291a9b7b93713a7f13687866c451d9bbdd16f30fe2f83d9725f45838a748e88da04be3e66ef50496c31140b34d644537030474e3259d88ac7490a4a79c159a3351d0415cf1b3397c41521b188e416b6ff3d8a9b343ce3a1028d8291d08d3895f1418ebcd03055c97d164c43e91d42c84428851a8ec54dd2431322644c9447620ae9219fc1988e8857c95cce494828858ec3c4291db5cdc86f71f28e84f1321f5927f98c0c3e5322643a8339d532419089950a2d36e3042a5dfe1ec4591b339ad021166b1025f1054a8feff3484e88564c9412e25ca2ad2166ef506f11a4297d2eff3e87999c238a127c0d360a9b19154599c07f39cba75288a5bcd0211c939fc0fa5f40a2e0a22ce7889ed7293)
(branch 92
(block 7 16 10 0x46a3c141282f779c14de3ec2825922a6d799bd1a670a1818fb0da136e3308fb38ca6a11bcfe7b1424e8fb1f64ea344c5e67d88d23aa94d9bcce284829bc508e724e90c14de713fa4c4841371d34bcc204be22536e382825b391e6cd26c1440cf31ecdaa55090f50490bec7dc54204d22967d2f93c819057192f11522a9b87c75e66712643824e72476074f2f9c51a8b)
(block 8 16 13 0x7fb8c3d8e3338a132438ccefb30881b24fa9b03fca26f344ce9310313cf6126677c881926222cd3599dce3fd929d021c741f6b6ff71852899988cd9094523acd37b8cd64ec07a7c90188818a34f9a694429e5f189d5fe7d07d2f83e97e96a549a5c498264874b9ad3a3dcf3478cd1e639d9a5f0614c88e9318a9851a11d7ccdd429b71a2c23d015088f1fc8b1022c83d91ef7379ac2f9362649dbecd60fa6b4b8a123a50bdd16230a139e9e26cc99290e06454f9127359367fc1422e6e7fa85e64943a97c4bcec738a1a684b97c25cbf4f4960acd0fa12db0c848284c9f486266c33735bfc1ed323f845cdd420929f6630364a6dc626c4bbfc3794b250ff3893a2952e24e4951133d7c8acee06fb0ff244a13f91d23a912952ed108ea05ea5288ebd452a767629428502f52fa2d26a9))))
(branch 100
(block 8 16 12 0x1fe7f08f418ff4b86b20cfe23c3dc0d36f508ca14fa106a126d9a10aa112584a55cae30fb0fe1c49d93cfb031259d9034d9197f8ff4559a9571ad43e90e21df21d67e9ad3a02933a3c75c6c8e8fc1d67d99d0a153254e85a99c4ee4aeb8d945260f766a747b84cb352f37141286b52194b1ea10d6a872652eff4192516a16b1d4d944215418e84c6069b92c044d85487fa64f6cd11da68851324381a6cce33420d6a4cbfd2f1571ab43345ac75ee25cafbd47a8e2506beeb0f526491978b58ea0af7a9884c643e909496a6eb2a60858ca1dee11f42d0a6f13b979259c99b537599d1e15f939fc4390557e4e20a6f24b5f15cfef51734ecfe2572582a16eb8d819e32f70ff4f038a5e333b10141484a3a67a9a6dc6b3)
(branch 102
(branch 89
(block 7 16 11 0x4dc3c85843d0e7915dec102b59b8912e50e4190c4749d568831bd0a214b910f929068f27bac42d3a08e38cdf250f720ae31ee71c253620ae37ec3cf247440c14438e323c643de6f0b20a1d5729b5a99c1854a49ce32c67b1ee5cd2d6a40492d4c9d2e4e3828b9076416a6e31ee4752571bf61e7f16a20afd338671ea76c2c244a112b53219fd0a3b44150a7f4e87e8fd8ccedc697)
(branch 92
(block 8 16 12 0x4950510e10fb5c451ab506743ab41e5023ce128f242090ad686e38289b08f115686f125408daa147a2c3de0a1ef052784750288d0c9d46827919459d48c88b4dac425ab57f9ee262a90aa790f32a8413aad424a512a9527d27898a327545c455a1d67520a3a9548d0aea90ea0da752a896954184fa6954a2d1e831163fc424ea40d371d09b8787f91caf942a945c15c639c828a2cc6d64847682abb4969647f6ba190c71a2e16082a86967394c2d4ea50ca182b8cfe7b)
(block 8 16 11 0x928ff418ff2630b9ba8492a3239d198484766f4f08ca163a136a541c2542e31317e881b9c7b26e455ce8b2a8e34d91f11938d067d10697216475c68ba78719064744793a7d8193c4d9117399c8e8e74d88f8ca2e4aad04d508970fea1798ff24a8787fa866efd7189dbfce31fe3fc7fd8ce345c2c528fa38c71c64ea0be7509d279f53222d1ea921e144997384cc85fe7f41b4422ca610b273b4ae484939db2d1272f8a91524341c15024d87d07f7f9ec4452a9b87f22dfef311a3d88b1fc4b9ec8588b4692149cfe857fa0da20f911650d1921d6c2b888be48e4594375c2d06ff568418ad1328345bfc42d5b1d09288d96bce9a2863b091219283fa6e4d14dc597c96a0da222c22cffa7a0c9092d4ee9261e324d50c15c6b5)))
(branch 89
(block 8 16 11 0x429e438ae4106715a9652d53b2713720e4e2d42849a852e50e4311b10ab52b63213a4650aed3d48ead61620c87c6c1c56ab927bac7e9197b8f52d45aa3f0f438ed1db0b1da7116b397589d10a3d45cc15f6790fb20b37b1888d7dd647474c1636b59399c2b44890e750d64de4e4890e2b7e91d0e35a83acbd3b0938a5c1e6b58e91d8287d7e89d2152e3f44bd143dd6ab94382972576c3dd64b51d16b251d7531ea4960b1b058e82f57d8a55aa745aae64e7f)
(branch 92
(block 8 16 12 0x10f75bcc4156a54851414ff3fb8c2167b9c56a50c549054694de608d82aa48289c8eab523b057fc55c68b1da116470be4587f1528b23a3449d1a1c47f3e91e6f8286722c3f85f459151ee4f1fcfa476626f20a8a9437a9d61528b7991d6a20aff0ed3abadce23c3b4e27f08e14ea611af5455fe1f433a34be8b7da4c5a8465daa93d81d5da7d56854ab5ee2972712524eeda5a7405e5343886a92224b6863d4a1bb552eb278530a27d16a16476d2e0b430f528becfe144969f4828eb96d0c909053d65afb14a454a907275bb4fa1c438aa53a8f0e223325454a21daa97991d12575dec3b4231db4323849184fa433aab51683)
(block 8 16 12 0x11b1ee7b1373e937388409744b6e27d43a2c4e87f7f87f94c29bdd1602c65a713e88d49e8a9d35bcc8ea2a038c16427d0a93cc38c744652182c54fa8b7f89693425cf64b47fcdc8a92e23482aa66e5f459f54ae31fe235ea19c93a340f93a97c4bc55fead3494a2347f0610c2853fa543ed1675822c21a5e3aad4697cfa9324e4155342cf6047492573ea5ce21d71d11d9b93c3a5173902ea94ff2707ac74e2974e84bcec428854b8829e65f45a95c610a1a4baa507f9388cb8e2a2f91d454ae2a41a4e27fa583eb8c7f00b984249a4fa4555aa921a5c2154b1e682aa64223a3ee0ae38aa2cb998321885d35838c827a4f5579badfe83)))))))
(branch 75
(branch 177
(branch 102
(block 8 16 15 0x1fc4264e15ea6e312a8f033a552f798ef0ef25bcd1e41480c74416a76d11780c55c66f044c74ce06f4d9de892025d4e837c7420da26912a4260268a750a4644c612ef1367f0514af192587d4dbdd1ebd1de12a389be4e444779f688a3cae4152115276ca6a6038cf56af72126881a24337c9c9b3888bd0e02f301a4e3095a819c9e9c48571c24deef142285deed8e8ed13693bcc96a4e7f10964a1ef797a043ce5249d113be6e1c49dbbcae232206221fe52f7a9a1c454e23edea3b632232ed778f512db2c24fb1eb8f938a2842a3ddb1914243c2151f1976bbc9623ca79e67b9c43f91988bed36b1)
(branch 77
(block 8 16 11 0x1de6541482a044e83cbed5ab10ca101a0c7502c50ef8e860a54ad1ca7aa9e3d5127da083ebd41df1d37b8d6a0753fa3c2d63ae312a8ea9e12ae35a9347298aa78710f3208713ab8d6a7d84b244452932888964674e844a9e7d3ec889fd1e3dcef07f4291e2b4ae1b5021ca629350108f8abbcdf4108577ad63a3dc455de325191652bcb52a1ee631012ca1e7f42a0443e3a0b7964ff2d6090f39d0a9d096a32758091d7783a8ef9695cfe0af1d7ba3e12bd)
(block 8 16 13 0x2d447aa4c915211d54ca5925144ebbd8a2d4ed1cac950c454b579c9c324b5798bd24e4e7f0ed2665a2768eb8cf56488f08f96d157aef0e35a828a157a2d4bd3a901051378e2ef4986b19c3391532c5849f407f3bd82b52f65aa982b9c4345e72731652870c118afb0c5b68c5388953d4bb2d3f8711da7f08521cfed112d3ab1462a1f373287ba545498a84c3c60884c04086671ee8584a557a22a31a658aef17a23a768ec3285d4a98d82164314ca474b237212228596890d0a7f408409fc3bcce93084c758a10979b244087538b14fe577181deb11debd9d86098b3b276b11de629d476570ed3f98c7792d1e91)))
(branch 165
(block 8 16 13 0x277154842db4d2036197c241c5371d2ca3beab2711145e5a4b5179d897c2485e4d360455133125f093ecae15cfe9ba9a3c1dec51021e638c7496bb4b291daabf58262c24fa01b96486474c620a4d37a14b6a56711da424ea1dafb42890d9479a572d7aac4808ef47885bed0542af59a0c61ef093ece2cd0e98eb04388717d89560ac4408fe0f78498d0a3ec6f47af5369d1ee1f72d456160d13a93c889f6579388b83e9d4af4f06fa7a6e3a0697ba16870438fe166f16a465da162ad0c9119c4de0fb4f4795d9b37)
(branch 33
(branch 201
(block 8 16 13 0x16a4657aef0ed7791d334df0b074cb5da5a8f519b05429fcaa9363364217b3d1a2109aad95df3b26e3a3a4ef93d4c49c2d4e2811ea990674086b2266f4cb14fa10a5aaf53615a1e71142ec32d1e62232d76c159a9d1439e93bbf84ee1e7f10ef71ea30a4f0b4a884cb50b23a84961a7cedde43c1d2695ea6c77b343be1e3b43bd26c54883f87f3aaf53623268a1477ac59a6513d8e84dc76da465063a44267af74a866bb50977a06a612f969053fbd425f0996bbc21cfe192ef49d4c21d9a0df1d7a92d464c5325df3b091a09363350f0b1d91d4ec8ec2c152b5418fd4ad04a99fa3f5923dc62bf63b1924e24efd858d1074d956da7c74344315dec938c268616518b6d8ed3c79d86772d2bca4336a60b148d24a99be4e21247562cd16a2535384b2536e3)
(branch 189
(block 7 16 11 0x3d438cf59d85ea74889e6415ea818983ce5a71b34799ea3ccf540a1c39dc638ea69bb5ad43785a9d43ea050e1bc874c89d4a489a5a54cef3ec9d7a02b65287a9bdcf51c643dee12182d56167d66d3c9693a3cc589941965a2557a9d1132233b3f9537b8f585a059aed24e24e91127719054650f7bb36a649c23b29799c5830ae1c4939fcb166b8e7649d2d0fa9d60e26d1)
(branch 113
(block 6 16 8 0x16a9b10f66877b363a4dc2e32937bbe4e27b2916a674dd4c1fd220ce912658a1fc474fe3f1bd920cc426a68e9bc25b0993a04428ef7eac59b3b)
(block 8 16 14 0x122990ed49876a4d22d11e6215dacd2be1498ed5c1fdfb4f8591d066c74df672d2b2d5c3f87d334de73d3e762d72779876877a4d8a910339d57a9b0589bddecda98cd1d277af44db244b5ea25b4f2ae16596ab69f1d77cec12afda0cac3bd4119a4dda22ec9ed64b676f304552293768bd748cd24f1916d9b915476338b77d4caf291e6778710fd9dbbe5219c438629c4ae10eb533bbd264a473c7489cb4252754382d6267d648ed0ca8524ea99c59a6f85866bcc49e0a851ea43d11283499d89b95868cec668875adade72921e33466c75db533fa042a47ac9c16a6740873d1532c53e85aaf5363bc2033b77bcc3ccef968ef858690e25712b389e63f3fa043be1e424ed15af596ac59a9d))))
(block 8 16 12 0x4252b4323a21f6d94d4c1093aa45fa4b0a1af4a186348ac4a1a4e920e29110b15e927d3fc9c80a3a3dd0223a81a785893c3952d25e406a7192ba3e1219a409fc668e554c0fe713ab35622557a577da6c3468642527a987ec24316136d0fbb5917a1d243d4428574d8fcfe9594a1c45cfe45e163cd1757c17b3d1fdbc3b476af47f054e91739485d5cabcae8b1304b26df60e70df1d3591939caf839d92f1de2f5064dda383076c74de0b19695c8eade6f4e9ac25aed4787d09e6b4e9fe261da870ae5669f1306f2b9132794f1379ca1e5215d3a6b23a9483348732bbc8e1f640a445669e2f5db1310a7db34724b858e7129a98fd16616570f74da0439cf7a9872a1616872263dc7ba26fd25b446099a8589bc2d0e21e26ed10e49c43d9af717a21d9b0b2588710e67222728b119a7f7995c5e99b534dbec577b))))
(branch 63
(branch 123
(block 8 16 11 0x10954c58aa6fb24a3f63b4b11d929922c7291db5387bac7d9e652d7a11cfb938c91252a7515096349c3dd72f25220a10d6a932c572282a11413dad4396625ea4d3666c87b444b4a9ca61eed7594b38c7e941b0d4e4f5f127294758fd24ef594b244a57b9390975cb5063cc75911a79118488e8eb47c26a6c924e0f4834e84d9d572b5a594b1fb6325249a6c858fd3d653277d95c799f627a80c842d52a2550182c7ea632414caef31935f2723f47e9ed92fb050cf6a6494d219b630668f6959ed4ccb0f9489b16a2d69654df6570cd394a59ca857dc2d7287)
(block 8 16 13 0x1da811ec76b044182bbce961eaed47636b52a615d06a590927b250f5a0ca5d621c49d268585ac7443bf6826f52e36c9125a991d11da9c95d603a90e271d4a45042f476dc67b398e83b10c9b3ae535304d8edc6f32122844eaf6368092d2931d769091db490c9b351b1bd3e533b3787694bc5d04a0ca4505db1b13d1d684c96535343c3c4767640513af8308f5afced9212683014a3b2b8f5af9848e1266105e7d048bd4c20bcfb2941b25d632441bac9d8e364893418dc15883318664c51334475bb4668c914bec8e0ca9b0fb9da942c6a51988310152b2526691f6129239a50620c7e3acbd2e47d89b44e4a791f692b2526b119268864d8df67b1bd7c19963056eb4984d8f63ac4dc5526790931c649a6cc2c923cbe1e8f))
(branch 71
(branch 51
(block 8 16 11 0x2136b2a2a9a1c294ae20c32464ca6a685bed0f7b0cd11da0b266e14b191538ca4a87418b995df7632be2135343876cec873dc4384463e877d8aef63b476a1c11d3622a5488d726f1e620b29a9a5ef7011a6c09d23cb496cd37b8ec70f10944cde438e3668990f55ca4c870ed38d9a3350e899be0a0de0c28552a4c334dee30a549c4c45cad498ae8764c6c0dc3191d2621c43bdc3163a9309337a0e1e24cf78290b3dc6f08e4663e85c5c7298a20d0f7bc259217329a4c85042cde321628ec64255270560a0c214de1bc34a3ac192885c162ec99c84a632832721366f648589be1f1f0574188720e4a76bdd9aeb)
(block 8 16 12 0x54c2b8b5ac5362e44ddad0efb09b7d821e1efb0fb2b93742454bed0ec915dec1e64766e7d6490b7d8794d8495eb0517a54e6231613111318cc2d0f4b12524a99438a599a878780d14895cbb19418f523a474a9879f424d0a15343c3d53250c587c244391d133059b81f4bb1941dad9210a93058b343450e3b548b11829342ce4588428db4d1f8a53070b43bdc2b50e24cde2729310ef741c3c20d0e1bc09d549bd8a6949820e72c185c142b482c5e7209592b34f2264628cd9288ed048e8fb25729840fae5a083e95c43926699293d5224c424a52584749a0c54a16145266f42b246eeb))
(branch 67
(branch 123
(block 8 16 12 0x1533ec3266e232cd212a9b2506ef0ed5089b3b56a29442c4655acd21d3d067d93c8c9de33449e221db1985bbcce20b5342ca991154d0b93d2c2f525a090b76921232ed494b9aa74182bac9e192ef13da9c3c7d88377884b34336c67b8799c879f63ec50d4d0bbd8415e74324f411924f61f531a30b7593e526510612c66a0dde2833727b53879010f5a099a8316a1929342906ef0b1bae6e4a47ec644267a69a9c3c8654cfb1924959a19b5384bbcb18eb9b91f27aeb0c0ca67b09a9c3cce81092b1682105508fc5096aef38852c88a0b5387ad482a850a0a9879637dd047a85acf6223ed0f82d4cce27b0f2a6fb15341a1e432222a60a79dec4d8698291924ee585925072d063234c1493c2d0a41492bb5824450514b2579d2c9eb9)
(block 7 16 10 0x4a484d4c125c990ce7a9a4c858c942cde54c769a61f1b1534a97a15c84864aa64b531d23258a325eb41948b507a9256a50d061642c8599c4652654e164f19227a93878c9b7892c14ed9c854ce44f2bca45a8ed9ca8a58d53878855144f58aa910b4c99c3b50a21480c2c62aa5324337a05ceeb))
(block 7 16 11 0x38c498a99dae438ec69b10a0b132a152a4a45ca149d8589932552152ed2321d60a2a4418c9218ce85949944c84cb148642d0a20c6290d529d0829da43548b14150a2329690b4ec14ed60ae52617ab516a991054499d36eb)))))))))))))))))

end EndpointCertificate

open EndpointCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro r h108 h109 gap h131 h159 h3 h15
  apply closed_to 109 (by decide) [131, 159] [] (by decide) redBitsA blueBitsA closedA
    r h108 h109 gap ?_ (by simp) h3 h15
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact h131
  · exact h159
