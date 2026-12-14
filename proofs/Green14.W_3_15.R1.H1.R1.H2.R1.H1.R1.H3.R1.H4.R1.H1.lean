import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-! The bit propagation lemmas and the endpoint argument are adapted from the merged
   proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2.lean (Apache-2.0),
   using the bit-parallel checker of Michael Siebert.

   Extend the colouring by a red point at 217. A red triple through that point
   supplies the required common difference. Assuming there is no such triple,
   each branch forces colours by excluding red triples and blue progressions of
   length 15. The packed terminal states each force a point to have both colours. -/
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
  | zero => exact hm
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
  have h2 : 2 ^ 218 < 2 ^ 512 := by decide +kernel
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

def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let v := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land v.1 v.2) M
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

  rcases hs0 with ⟨fr, fb, _, _, _, _⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (by decide +kernel : (1 : Nat) < 2 ^ 512) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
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
  have hct : c x = true := fr x hxN hxr
  have hcf : c x = false := fb x hxN hxb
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


private structure Batch (s : Nat × Nat) : Type where
  sound : ClosedState 218 s

private theorem verifyGroup (g rounds height code : Nat) {s : Nat × Nat}
    (hcheck : reject 218 g rounds height code s = true) :
    ClosedState 218 s := reject_sound (by decide) hcheck

set_option maxHeartbeats 1200000 in
private def c0 : Batch (0x2000000000000000002000000909000400000000000000000000000, 0x4010006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x51bdc1fd668cc1c2e67209f25cd6b909727cdacd5984d562b955bf44660e5682fe63078189724a8dc0c8d88dcc633071196697e2044e902b94bbf5662624c45292eb994c0c9495398887a1c5290572fd55bb4055baec73d8e91d0f13d84b4f27b5cace0e16a0fe9f0794fa5d7225daeb31454f53e1af3f2773d17345208d79689fb5e4a4f44ba7b4524ad712e08539a2566a58eaadee2e4a31662ccea9d8972cc43882ab5cbb42aede2ae766b8a0854d4f639ec3c20d7e55cfdd725818a68f714eeb52889226f714e0b1cfd4f4741bae8b25095afdd610f7531d2b11a0f2b34acb29f5ccb5f7111252734724a24aa93dafc2764a2353e54c8ed0d2e23b550898ecc45fc94f6b7759250e31917f4712e1dd8a24aeb5fa0c4b8975c8b95fc74a3a0651dd613b1d628a7a5d72b724a4457226b1956a1ca79e20f69d9c85cdbc5aa768a9f5191917e5c92bba90f419318cbb45f8bf35d07250a2073a9846ce76f55683437597e27cb70b19a4be4c4989538fadcca42a5d724c443ea73926292ad31b6bc75570b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c1 : Batch (0x2000000000000000002000600109000400000000000000000000000, 0x4010806100000000000000000000000000) :=
  ⟨verifyGroup 7 6 10 0x54c5bbac4bacc7f97e92a3f0f0f2232ff558792ae6e30c61c6452c941e4820fe89528ab61cdd665144dd4eb185167719a3c244f4459573f53badf69f24a4448cd8e6e0a78fd147dcde8e545fe4fd3d14e2eea714eabaa9294f68efb051b16c214ec59c93d55432ce51b3775a0c5fc5b9629d9e98b1ac53a0e6e12558a5485a5c3fcd69f6188ce2c3f9374084dea33d4ecec255513f8429126d8cc6d66d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c2 : Batch (0x2000000000000000002000200509000400000000000000000000000, 0x4410806100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x27e36e72770707356873cac9d29d9a20e875cafc5f9314242590f075cd5a2e49f20e2e4855f83b12d0b4bab4d607bb88a294584c2ec31f1fb0741a8c4e96199884a0445dfb3706123cac9ba124389521d4aad10e9589527e6eb94189f23efd1fa9ba0d4e2248721e85820e568b28b344ac43d0b54884cdd4e5145ae57eab0a54b8d6156839ad2a5149ba5d7ec3242aa89d13abf0a23889f34a0c95945af89f0d6973684bcdd07353f866c94277519bc5cb2a8a2c341948b1d156f98c1dfab3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c3 : Batch (0x2000000000000000002000200109000400000000000000000000000, 0x4410c06100000000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x22d3b30c59ae453ea21320995fd04fe0ca6354d468acd14f0fba7d553e9ccd416f98841ae66ead9ac240a238a9c1443aaa68345668a7d5c469cc25566c314627d2a13e4a9cd4ecd9ac646697e61a1228c4f981aab35098c8b387c944c5662fc28d7e1128353b363233409d5cceeca50547a2ce451722c28cd9b89dd96c329061d165227d290979486521c83b8dd5733183bf49b9379c8cd8caea5455f276c52d262c667a2af312a33709dd466efd2ae0c6e76377315629b7f41dbe6f0916111f55d36fe5366f199a8ac8834d6a24c475a0e73370b955c7cb489f6184e8b75f9fd66d792c5c20e56256321af4f0d7a788395c246698646c7baaeff199a92f043ab5355cd3c2dd5639d7f2b1611614bcc50658c20eea20e8ab90bf948955f662cd558bf61c7dfa55c55d6e0b7b9d5c5bc3e3e832a6a7a5621c2dd7258e568b23e834e946bf09f61b5e4b0b18e2345ca2d6e28c4d64284890ccd2a0cf3556aae6e15b213f408d56cd51655cf4628ab4fc643ad8a22ceb9a8a8cd61222cab8ccdd4e2544aa5daeff1069d8a728c2152eb35c846a7d860abb18b7d3ea28d15654682a50a35f8bf548872aebe0634fd8e32b50ab4a8429ed66153194dc29d193dc1d060c2b316653ad4a091983a0d3f45668c08bf606a275cfc5ccdc598b3558832f6ab9b96f10962cdc3c8b955bddf6055d3d4e4dc5ccfdf76f2c6af81f78fa0dd75b51aaa7c9e8bf14eab2a2b3a7c3ca59566398116f752169d948c309f536a22e552672ae2fea27f9bcac2ccb54a8b54fb5e4b11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c4 : Batch (0x2000000000000000002080000109000402000000000000000000000, 0x4210806100000000000000000000000000) :=
  ⟨verifyGroup 8 6 13 0x24a334e34fbdc4de6a4d5ee2d335106589fddb090ad9a8849194ab0e5627d3715b3d12b197193510e4a89ad6d3f2108d9ac6446562ed6bbfc9c94387896aea416b93523ef14a84b53ad7038a75ae895f9391af2510f9eaea410c39cbc5661d684e54464d37d2b243e1213a714f8e32fca8b5c410a1ce4c1b08469c6a37934ddc84d4c59871254a1ace722a296ad4856bb0d070519a3352b3a92b5c9095680bec395bfc47c5d2351309212ad26a7f833a132b61ae506141b1b3452895ae5e33b061a5c822dc153a08be566741c256623487846cad0fb1b344e89a830a0c9e5146c257efd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c5 : Batch (0x2000000000000000002080000109000400000000000000000000000, 0x4210806100002000000000000000000000) :=
  ⟨verifyGroup 9 8 18 0x15b25a5066b6112d78d6478896861469bd2a2b2fd25b076290504088bbc9bd2a3c5734b418629617ecb4235fa7fcd55b390ad275724150e1622c53b055f9073344ecd6585217f835cb427e4fe775135c6e0ad74f82751a9290f1325a8cbfc09cdcea2d735c156ee326a26a4d26b1976943274b1cddfa4d4a8c660a3f45aa24929fa792962b6fd878fd448f15bd0427b0520ebb9fc788a8c3e0ac5378f15b9a40ef417e88b13b4099c3f6567725826afd2ab3cdee7083628833f878bf41e25b4a9fcf21fa4f60a7f08388a75129f5283cbf43686f041cde419669a1bd2ac59684acdf3b9abc4838959bc4aa7e122dd3589a5c21420d3a44d2f2b258811fb2b35b9d7207f4fa5c4b9352fe1212e9f88bdc1fc40a5c4bafe82fd09f4b89f5ac1d9a464bf03fad53f070d62d9061274eac4fe5b88518249f027f16e112693f87f5895b18359389bc4ea0c6093d42622794fc15aeb309ac161202d6327935d6d665060e20e1e25b4fc6e8e55cfd12544d8a4ac142c353829599ec1c495fa8f88b254acac2f72c2fd116585fa584b0dbe0a8389d2c2d42556ae3829212b30583c6e7201077dadc85199abfc31d3e4dc938939fd3f3d52cd612a7f132870fe24a5867a12eee7f3c9770fe564fa4b46a7e37056b80d6f196c1c4669a3152e3c4a8c2516ff0a59489708109f46d8e6a2c52a8b7f9412a25fe835b898a3dd4a8cd612fd95b0c13f2d151585c7217f8a0cad1f1753fade2b4afe357909758af32b46cd61249439adc0df3714ac341b145893e1bd1351852cdd86950151719f6d220eb3254fb5e0aeb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c6 : Batch (0x2000000000000000003000000509000400000000000000000000000, 0x84210806100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x5142ccc3a2cdc35d660c36ba5d031311b4284a9af6512a28903719a852b0c51889a0d2a35e6b192a85052b19028737b8bdeae35d2faf931b2cd4c6171a28b8d16be28d2db0d0c3a84b9954a28c53a94a243c4ad94f21cebb4cd442df519b8c32cb2dbca63353fc244b89ea32835d9561518c84decb1995a0c529465dc4d2a2ac157771530f9e89f49e3246c2a61f3d14719a7a26bb5388dad456cb69708321eb54c844d32b54aaec4a8899e8894faadaeff15628e2630c7fa0c6184f9f5076513f7f84bbfe6b134a85a89f14fb2913ab9dd2eff113b29432d5322caa52d52abb26a26261b2aadae22ca1a8c51aad7f0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c7 : Batch (0x2000000000000000003400000109000400000000000000000000000, 0x84210c06100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x5bc5168f5f594595ce2cd9e2945954b13113bc8bcd16e227f4f4aeae26313b2ae616f11578984bb5e162736557c519875728b110a0cd6ae516bf099b8e30c5bddc435d575f9ebdca28a0c2ef22830bba93d1c69f14359b3c8d828b152e4f429b151ac304bae5470bb88a0a9b71283754c405ddd6870ba092da2de6ae2eca2a7a7b0f25d91acf2363152e3151ac3af851b0c5c9761bc4fcb44fa3586c5145958ad98c2eca2cce717f0b15a05f53b9d7633ce759a944f8e385b5c4aebe1468d28a63a5e26181b7d04abde66ec3aac1ca2853cf6ea08d9acf6f24f4a2862d34f297139518bb4183aa8d7249d4ef1b8913135b8cdc44edf31ab945145c897f9edc4958a6cce625cca9a9fab9edd44e45d9af3da98bacf69f79af878991968b88a7bcdd66b13046e454f9f897a297996cac2a6f25e6ae57c2155af1a28a7dc44bd1aa2de66b37025e174fba91329c1cf42ad789913234f96cc454c55e641a69ef117542a36be30f732eb7953d4b9acf6ca52c71d3c53916215773d25b1315f52e6238e7a8317627d720e6bb53b9c538a5448d74ae1627c2f21554e51b283c99953946e28b9aaacab957b78ad85860a7cba862a0d32a5618a75593775a5c9b862dec9b87166a9ca229eea2b4a71374c8e2ebc08afaee4fe9629f0365c88b927b7526b2dbca36aaff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c8 : Batch (0x2000000000000000403000000109000400000000000000000000000, 0x484210c06100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x23421626fb137569d646456a35f7091137b8a1c4c15331aeecb097db9ca18b91315cb0de256c515874308151c4dee56cb2825d7313b0cfca897f18d438bfa1d77779f961161b8ab70f4f0bddfe7eb985de0cbdcfec213ea3adc9df70b0e25d8a72ac53cbdae5dcbb04fa16eed79e95b165a2d4d51171bbcf4af8afd46622b751326c6cfeef557d8ab2965595b9794ba7b5c2aeb62ed514fc5fd5b87a78a314f4a99eaafb8599356c2bea3c3de42e29fad97fbccdc6b97114db89e55b31848ad0c5428fb56a7c2553e57d4f17b53d6f626717f39d762738f2eeb62ac4695b41a9dc76f1862b429d171b9885c4aaa766aa6322bf511f66ba8a5bcc6de6a75b0bbced3c538c15694f0a3cccb6aa12f2d6bd840c654e1646ab54635d777f2a622cb7cfeaa2ecc30a719d53e36f36fadce626ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c9 : Batch (0x2000000000000000003000000109000400000000000000000000000, 0x400484210c06100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x43c618b35cc1c3dd8623446bdc4edee9fbc573111764a63628accd940852b4f2513edc63229c4c89f71893d6d4ebb87bfc73a2239d4f11a30dcf1b838b943cb7c6c0a744d56e3197f90b504b085fb9e172b13e2570b2334d2262d423a0e17714a93946d1953bfc0c6e24f842d2e73ce52bc382d587650715a8b512b473a8254ceb54fdc63707a2b3489907514ca4244696111ac3a1c1e9a1669925ca90c35c89f14b83a8d2a8d14f7dd46ca102b322666a64a2a26a30f75e68629f0721f3db7d042ce263eea365738aaddc27713b0d449e913468a31471361d7c4ae1e2635f83d346395229f31106424e6514f907145a7c4d46534bf895bad3c4f4b9aae64426eaabde444d1a2a45598b41a350244ca3056a5cab95a34d361af85dbec20e630f2aa30ca3106c313a8d95fe514aa816d3efba7a26b90878385da7df7091ee1774583875e2e7a3c4f7a9a5f5f2264bc27d1a5e6c34f7dd46232d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c10 : Batch (0x2000000000000000022000000509000400000000000000000000000, 0x1084210806100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x14a1fabf54a2c4aa5a0fd40a545161217c7f7eae54a214848b29558911172fd54a5c445722e4b5838b2983091af197fa7c21e831324a48339d4a8b568771ce426a6c7052a0dfa20e32ff4aaec12ac3212977f8429094dd12d70a89c4ce1ee734eafc82283091094ac2c13f0963bfd06ab2329689913b758384de82f7052d16ca41ec250489d16a22ad139a9fc9aa2719848f717e17f6339c24506123365254c949fd730f04915b40b0d2f1313e54ce75298612e7f5cc1dfab3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c11 : Batch (0x2000000000000000022000000109000400000000000000000000000, 0x1084210c06100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xb2c4c62c24a299d58d4106f3f52f45848458fd4bd165b0709f7d847506995d87dc947dc652a09712ead4fc240a61fa7e12fb04d52f658484d51b097da2c27d1a25a8b83b0d7241c83bc48cbed66cf0b3166970654597ea9619f655e262624c4b959bf61e186accb459941a2c745991d262f15d89512a8b12e45a94468b94b93945aa4b361bf60ee725a2fe4a788c50975cacc96b0e0e0eb92cfc5a612504b4d1ea32d7dc4424b477d851e4a4971635e3aab7b919156534b1845a7c1ed0a97536d3455cc75e219ce308d5cadc418419dc5bab419d0678a554abb0b75c83f96c11a835bd8cbe1073142441a54a386ba1ae4e6ab13e2b6834b8515029715608345d152f434a82a51a1e27f4f9dc27ea53c84f9dc83a88771068545a5d7209925ef7475fb0dfb0b052a5d8a41e5a12a515ee25466d7e73358c84f89d0c129f61a5aaebe13a2c53e62ae4588abb0887dd66295a1cb4294a1aaeca172b1a88bb0e66baae9e9b89907761a7c2c6b99dd86973ee5f35848a51629514554e0e9f13f4188594c9f2e2b14a90b20c17e168b5ca5c4f8994181a5069908952a2d5a27c3f97c29506674b52abb13e788adb1d2a14a46add72ab1ee2344f91b615bb8dfa4f4a68aba5ae44bd45b2856aadee78c645e6ca30a96a9769297719a885ab68b0905fe9f752be38e9f8796cc63aff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c12 : Batch (0x2000000000000000402000400109000400000000000000000000000, 0x21084210806100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2acb311650dfe27f4375a9c27f437582ae86a77f840b2b6f1c6a70a7b0a4b3f2a631c63e56b727898c10a7166c389853ce5d655089ce6c214eeb60a96aa83084bed060e2fb51852b8d860ab58bec21d0a494a56198ee34a8a5182428f10ce953f842cf64f1b5993f294718e3a1838e86ff286ebd4ce44f5d64f452a2d823fd3d7893726ec11fef1cd90958dc54e9f1022a50e113378a963a640e54a295c687418a5494ee1134ca95661f63ed4a651d689cfc7192d89c7c2c4529ddc7570b120e8a38cf630c7daac78ac4bec72a2584c3d4c58b1e27274a828669718ba9e422cd283b0a0422d0627c953cb04a19fef153aec4c91b49cc6102955d8b324ea7898952364aa7c4a8da8d0b324ea78989f02167ee3afddd5375853a344a89f38892c38d9a44089938906b22164293f712b24ac949ba4b518489712b8d1fc44eea097419942ca56fb610bb538bb1768141b054ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c13 : Batch (0x2000000000000000402002000109000400000000000000000000000, 0x21084610806100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0xbb23ea326211a12e8789bfc558738772ad04a2a55687faac9899afb19a2acbb61c7c0bea346841a052f134a84bc4c514ef1f1865593f0fb9fc9d47550952668d588b09855598ab45584ba55f69f5cbf439ec60ab4fd8eb62aca0dfc2c48e28cc54fae70a595272eb63bc897ae45cd3e2612e5196371237411fea2de6860b93ba944fa145f9e43ed16162ad518fb2b7711fed74b99425eee28ab12fe5e56d4b54e4f691ae3f417247babee9e2d27dae64f4198c247f97e2a6a52fcf1286ff4193947d3127246e62ff1315c63ef15c9530c35cbf4f789c74719557d94f2721e2c304f43aad1a21cad2fd461e35718b3f4fa0c7895526651d3df671a56fe12b3928a2a4ab718ad5fa2c5161271a7eb652d4542428c95102837fce627190775c8f720d7e1fab90eebb0835ca8d0e56d570ed55839a947d9571daad0f53046d7687588b9519dd2a156b923abf1762ad72a514f5c8f75fa8c7d855bf5c6954588d9ee75b5c7eb8d3f25 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c14 : Batch (0x2000000000000000402000000109000400000000000000000000000, 0x21086610806100000000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0xd71daad1869dcdc5388ca55864744b91d52b9d668138c2152a738cd19ae78cbec116975c859ab5da1acc319a162b961a3441976fb67bf40b1b7afdd631abccddee23459bdc545739b9512a37946bac5392e0d6b9a7897b89760bb58d6c19485235635156bed9e0975c95a12f6f8eacc9294f3993153aec61840bf4c31cd66f72320eecfa784aac6e231ca512754506b956893a0d76fb7394313e4bcbf5985fb0d57372e29bc6c12ab9598b3568a75db9c28dce2cc26e6f59b5d2f1376c245d932176a74b5e22b451cb455463bb8b6294418fe9561858b0c29d9aa346bf626544c508526481b886bd2c6bcb6f3432fa10a58df6e235c5597158ab6f3372ca29c7d9dca23ec4bb5cca0ab4bb5c6b9dc57d5632e3aaacfbadab6d331848b8a6f092de29cadd88b7d96a657ef3390afdd67a52dfa35e37318e84ba0423557090f151884a1443aa53ec50550aa5922c4252e424aa85055c77428d588ab60ab49c898d1484931a2d6df64e5c61f66918e51a050695286a58ada29432ed3f1f62057745788ad08d1e28528aac4588b06945945f6bb8d820eb6fb2ca46aac40982bb84817d568d07119e0d28326a05162042b516ab4695439a86959ca9e32ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c15 : Batch (0x2000000000000008002000400109800400000000000000000000000, 0x421084210806100000000000000000000000000) :=
  ⟨verifyGroup 7 7 11 0x5542af173d4dc52d57439c94396bfc71a5a0f75112ec3a58e30c2b724a9692d939e429499464aa38d6e835dc4c43831a7dc61c73d157434689f26e16a639eace4e2cc224713ca7c598e34f94f58555539b6331b04ed455613e2db8c33a526c67b5108755d0d1a29c20e7a9f93843a7411d4e9ee269ba24469767d23a0875594c204f6e3c08bb3ea9d6eeb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c16 : Batch (0x2000000000000008002000400109000400000000000000000000000, 0x421084210806900000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x55a2e86eb16a61acc61dfe22c9575b8c1f54e2e345848ff303452e3558c8892bf431136914e225c7719c8565d638ca2c2562bf186b31c61c6fd528899ecab75a9c9609d758a2c2562bf14ab31560d34f7f89ca2dc608b08b34ad2859ebc4aa8f1ac97caa9e5d6a733c7424afb848cbdfcfb18b2575816f61e2d56ff2fa55845c95c62aca72a3259bbac2cb6f0eb5390e862cc31ecaa714ac3b08b9d464b139c88cbec49df7132224444e89d539050e15739223452abac22d115488d0c29555b0c1654e089c2ec33940853bae22a5aa89cec4a2c242b27175966c1046ce47591371d654ef18ea0c109a8cdcc530d660ee63b0dc64751985802fa1a24d2a723a968712542ad16a79cb8dfe10e830e21c4d2ab24a30d2a1f40b9a49ec942140e05c2593d174353b8dd624a951519e96146a9ca291908938cf6e2ff0b163851925d613d5389558dc5fe7d18e2accf4a8ab0591b956eb0e24f6aaff53a1c08962a7622a57da7c14b614085194afb1331f0a5439337f22325079418a5458a3272a54392d4cc4d8a12940c9d662a34328644ec228b513b95423e83b0852bc6730b2269289f28e5ac50a2c250e1a493a1e8638c418bf433ec652a2545ba1c2ddd624aeb3d8ff14a4abc45ab51128c9554651338cf11684a6c27d63818a69b0ca44754b55409e44c83d899b09f58e0992a8fab710e69067449ed02831c68e8878caad4ebb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c17 : Batch (0x2000000000000008002000000109000400000000000000000000000, 0x421084610806100000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x1191664b52c5192ecf232ed145b991327b4b6185ba5d4b5983ac945996929a29b19b4c963b3712e8cc7caf8711126b1729711287548b347632d755c4433429e82e78c829ec3194f52d1d65a97e2fd7219af78cc94b49ee9e84b88712e9f5188363ae65ac588bec2fe324cc5cc45f628b13113aac65da058ce686514ab96f13055d4f0b435cbc63b0b0c3a192d789695c44e54ecd286a688ddc42ad4ecdaabb6320a775cdc2276f52e864dcafaca597634352ce40e33ada4abe068aaac663aff21612a528bf51a044fa4a146bf13e6b26e8f9de3ab9618bf2874b5988d044c956f1142d5644442e86314cf9bc744457f257589399e53e232d14e04fa0d136962c95f62872d0a5a684ded2b8a9e8b1d7f844e8250c8fa2761a2c2c20e871976c24b28ab9b93726eab33c47dda4963ac323a9bbfc2e2a38f85c5726140af0a77b2d0d3759b9ca7945b894556925a3840d14a8c959efb848a723ae31fe514cf7da1c3fdc6474ff0afc75ee7fe2d5650cffa5b0c769f6738aaa557138b3632232f716614a41d65734b1722cc9ca9ec2186b7a5e9e2ccd621e76053b1eaa837db3c22d4e3dc5ca2d8647410ab135a5c5bd8e6a70e8351bfc8c92d2ab1941bb62644c898bf2c2a3a78ad14687452862c5732923e16e20f6231451ab6ef6589ce4ab971aaa3e51452ecb39a1c7616fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c18 : Batch (0x2000000000000000002000040109000400000000000000000000000, 0x8421084210806100000000000000000000000000) :=
  ⟨verifyGroup 9 9 17 0x8705c9c50f0b30c27d8e056cc63f0b55bec2256e618a526696a55375584f92b0513e1130543aecb7098c2d0eab1d89516e7b0ad172711fe953783fcd295186b933a2c61862a2d72216535690b41d2a9f17b8c5b9762ec5db0c7dcdc8290f3c90f73c958a0875d88513185bc54713568425ce294cabb25c619769f0349d4bb588bb568bb52a2c39d7606552c2e0e1bc4bb0c2a83c9a5e2a589a8d2a25ced0659c88b8e9077388fd452f0b26289898c4e96c309d85b8d727716e294ab828bb7f871a7cb71fe28f1f85a8c8f8ff718e798843c1498bfe26bb2264388fa5c4b9454a4fb0d8a424c319aa3216ab1f613f0b0d2975190b55cc442cbb7f850e8b392173152bc430d2e51843c2ced55830d2ea51395299aa389a052a3fc14c4b83822c7183ce48ecc5e220e8f9dd2f0b11630817a2d4a4fb0c85aac44e6e42c84d1cca33e0efb20e7f8b785b8d72302b4d143fce75523a514730f2b912e2737d147070a34bc4e8aa59894485811fbed1612732aa2568ab9989844c421cab2dc86b91293c8970b82ecca99338144caa32eceea585821ccb0b2edfef156a0c23ab961a1e20ec38284c5c61167b55b344b8a2ca483cc5162629d15a3da8ceeb985afc4767239e820eecf39e86131262b1ce586a5a2c252cf98bee0e061cb52eed16e294ee1ddf6cf8983dd5643c56bdd2eed1377b81de5aa08b7d3e8a735db9c9788b07392aedce262a5132ad073429069f7db3e124dd0f22650e0eb09132730778a9412b3983b0e0ab3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c19 : Batch (0x2000000000000000002000400109000400000000000000000000000, 0x8421084250806100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x8ebac5464a9ec3c5965251c5a5d6d7a8cb44195629c4a88b44aac22496b575ce422d3a21c7fdcd4e21c2ad4e8b3193d4e6aa544f22744cb5e531b165117599c861d4f399e91b08b53ce63a2ca94e445596c8e91b6bb0e5a2fcd743c518a35f8fb3ad4e8b27a13d53a766644c9ebae5ae3af89bb5ca3b1b75089e043c4d38db0913226a7bace46184fbfe86264b128e272d0d77f9399b887bac7585aff53cf6a28d13e1067752838a1d56266496a31161875c4475d457e2348b27243e7a7b27a1439c8b8d467a637f83d91c4e58f51899f4a1844d467a162a8ce49ce36264f48b27a45a7c1f4eebb75a1d4ea9186475398d86ba7c5f42252b85a8acc23a47529389cd4eeb14e29cf2584319e6362e68387aee860cf39a9e6e56ca184b5775b9cc3c3889cd6d6196a8b5189c9c2a294d0c4f88355ce5ae2a299c94898d750c528a393c4ef241c50d7713a2ce52a4946bca57f0b2664de7217e4ba9c528a775a2c22d4ab3878a52cd470e324b5789ce49cc743ee122ce1e8e9444e48edc50249e2355418949139c84927355b0a04849133d89929587111395292f45851cb52af15d82e33d7f9c41f7479691b9ec441bcd2ada6e96829ea2ff9ebc53ec5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c20 : Batch (0x2000000000000000002000000109000400000000000000000000000, 0x8421084650806100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2cc51856aa5164bbfe272d127143599f6e7062d95f6ff96c2443cf720ef15c8f76194b4ccfb14e18c7d6b937053a3556d7b1bdc2fc4cd570b7d832a1cf78390741893c1d3f45668f11aea2a26f7113848a7a7c4bacd724f6a2fb96c44a28429171b1472783818daf3d44c9bc9c4cd8630e4f071ae1dcb904599572bf27d4614799cc5570b8892d11f2262ad7345a08a29dc47d06972ec28e6741aae630b84bb48890b558d7266a317e254bf6baadda1d74539d09053a0cbb999859689692d84a0d8b1126258e221565ccc6130b7dc9485911538b31673947c9ec4498932898516822de26772ac5bb8d730b788bcc446b96e23579af91b5158b3d157377b89e85face967b166cf11a2829f152bf8db0c2873949d470b8385e69a4b68b0914a38c1c652a2ef37b9b9572df851e3450a378a9687390c35289d999139696910620d4620d5a2154f6578cc5ff1d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c21 : Batch (0x2000000000000000002100000019000400200000000000000000000, 0x4010106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x73c0c9c9e273c5c78ab40cd0e5140753a42cd52528816f129068a7b12f9abcd2a355253e8408834d53a510de1bcf73a9094854e9524a1773f6a9f5661f44ce7e6926659c9420d2e3fc7bd0cd528cd55afb11a2dd0a2061edf6831aaf33e8b51451d4f68309d5ba441553aa04aa84b34ad52e7d59824afb2d9bc7884b9ecd20869740ce43d8751ba262bc55d1cd21ecf2831f618c6b4b8550be1d55a2e31c789d4789acfa9127252e064bcb1b0b277dbcd2a134f12ac1ef257d87dbcc3cd1a516a956691567da446a8fb55ac55aef2268383487b26b1e1649c18e419ee2b0b7782b67ed525e584af7783dc9456b54ab9fccc6aa8e2c6ad9ac24156ad9ac85f62cc59c44a287b9abec28a514284d55ec5d151609192ca4fa24b454aa048e8de0defb5687d91c953daadeebf22a27f0b7b88ece455bdc6a93155c0c3a9564550f0b7789cc74083aea2ca20ad9d9ad2eff29e908b095535a5e7f0b13f92bde262d31d4960e267451992b5ef25121ad84bab497bce67357dae4455452b68bb249a852e6b5b89a0e1214b3da9d378195b4dc34a3a23a695380cef247489cd4be6910a5164a74b97b88325f3d01ad1abb53a271510629c4a8bb42a0cd22ab133cb55fe0b6f31164d50a491065122e176ff9a9a49e8ff9aa4422635bcc46aedfe85a0e7978893cfd4507be44a69be7e81cf4255ab2513d073488913cddd2e266103cbda67b3f2661e464ddc672f5386f28a7b06964cfd2f7bcd5f6c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c22 : Batch (0x2000000000000000002100000019000400004000000000000000000, 0x4010106100000200000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x2743dd3ac31eeb309d6195a3dc3596176c5c73c0d670720661895a0c41ca6c35783ca7440cf2c71031087891af334a2d4e584f12221d516539094f52ef71094187b53845c0cdef359b1429cf629e063dc81bcc818c625c41c1cde6b20e419ed6625cad103799e27b14b8589717e06d555bbc89a0e0814193f438c963aae1622b0b77885abc57a44244f65151139acc44566ab7bafc9292256890dbc92c2c4d55af724a5c84ba1dde39c66c2e86835783be66671e27324251c90834d15e2f33389a9052f09d3db15921ac891124f56a2d4e4fc1ed934509a0b2251368abf056df69b350a7c188b14ecda291b0ad3788b5f8a766e0e9a1def3116ad9eb544f67e4adee4fcbe3dc5fa36ef1ee3dcc73f44c95561ec20cbb110aae567e236d59acbc4fd3a13a915159a04ab19a881a5c274deab17db196384c7c93a9dab4d045bcd4e8d8ab135559cc33a567b7bc9566fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c23 : Batch (0x2000000000000000002100000019000400040000000000000000000, 0x4010106100000204000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x23a7b49c474f7031ee32e20ec67bc7606ab07b1c440d061050a65a294d49c99d544fe7a716a9451e4a1b1a34a1445820c27333d8f74bc4be66f3289c66afb11a3886b3ec4d5fe3ddf66555889d54c123a792267141893bb512d71f641c2b898757b8ab4886f0b0aad4efb45893bec8bc1c13c960df3d338669554f0341881903aabec799038ebbd124d48187db368a892065143cce3357da2c40de6297037783bcf74b83840e8acd7da0ccab303dbbe7244d06166ef1de1af0379d563a1e677c0c4bd4e20c9fe1566fb9aae43ed0320e9a2122e35781bcc818af28bde3a40cc31fe20df6af0273483d07a06c82273c873de4819e50241842bec81a861065dbca0421c3dc968509221c767b329a516a70917b87dc4e763ec7dc4c12d4e4bbdd16b39a8fb0a77db54576267f8b37dcfc2cdee20c2bb137ba2de7171714487b12e89b1aba15d7392eb307baa91a34a9cd63cc0e7ac5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c24 : Batch (0x2000000000000000002100000019000400008000000000000000000, 0x4010106100000244000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x7dabc4cdf63bcfbbe9111af572135f9da9c206ef0ead7a59471deaf7da0c58811cc6ff3dd4e0e783a9e060569966a22456cd58aaf0c64d5e63fc40d6d4741a9df68b1ee41c474bef7628f72fd6a22a1eed73c8f735d0ab958b0c3b4ef83a06425037985c88118a7525879c4edef70b181a133b2d879c241d6122e626f70f281881bbdaa1eeb75cd2c39903206f33c45bb5479a06e73e8ef20684bcc81b9d123bcf121281bccf33b3583e96ef71e23b62e39e07071e223a813c5eec520e3c4de3cc8ebdd02b945897cd440daa1ef619ab9c212d5799132c55a6f7dacc4fdaa2e456ac456a9e6a3fc409138522a0d2855691d021cfd0b3532a9c3fc3585358c567e21442bee6ab96b90322a1d1033dd4e2cd15449033dc88d7c7b8f76bcfd72510f744a763debe5b90b1d90b3ecbe96ef712dbc0f25cc0de656b55deab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c25 : Batch (0x2000000000000000002100000019000400000000000000000000000, 0x401010610000024c000000000000000000) :=
  ⟨verifyGroup 9 8 13 0xef0f3579f6b91e65a93d8ab5c20e2a335ee355f6bf0f620e552fc5a4487fa0c7f90ebb0c322c5a5303e20c99cfc0ee7b935f735409ed8a3fc3ddaeb30877d844696a2c95ee0afc45ee1e4a29cdf67b26afc7b9156b83ec39cae4af72163ddf6ef5fa25561f68b08b20d763b12f1162d62bc47d9174387dafc9a87dafe4ac5458bb1666b2fd067324a17c87a188742dde2c4852ee606de42c95f60de85bdc4590a10e4ace64d2164afb5faad5a911ee2c4af8f99242484c549c8a69e6771d4084299a1a466abca2fb418f71ec0c4d66703ecbeb5389e45f8fb288110ef8e994f6855587981d0d6517fb143c8676abed761e4af1aabb07faecf287064bccaf2ecce3cc79b1c17d8e5daacf217ed51e61a5571d0f755add0a7b1762ecf22ec23aad0a3bca292b1edaafb668ef4547dc264a831da206f310eff8a97e28af719a53455d1e2b0377843a0c998f795c949994595b55f6734489c88361dfe7bbcc788e781c1cbf27a788b37b8468f30922695bdc95c0de6c5135aea8e2c3471e35d9f82e4ca7b0f73da247ba068a40c19b4781d149a97d20f3daf84bebf35ae95fa2c84438d557d573f278f113584a42f328a468b7abb2f8488590aec195254092544b24d20ff9ac25030ffad8a2bfebf2141bed16a7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c26 : Batch (0x2000000000000000002100000409000400000000000000000000000, 0x4010116100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x49ca941cfc3c552152834bcac15d9a9ac9a4d6e2010f6185ddd073faaa8c4184912e3abdc4b8c341bf656b30a79590945c1dd3a3f5315054f2b4188aa9c18c92b329717213354bbcc5c8ad2aee71e2bb1619c9390deb1a6a7b4b59c1c3e884b353a06f458e2ad5c892944998835c9d410b43494a281025d073f5c9ee1625c0de8b4acdc3dd164b8959ba04a59fa4ac95a56129d5993f0fd11642d3ab99f8bbcfe8e8308b151c8a0dce8497b85cad86212ad12a93895164c92b612f703591c419c53a1ec23da47bc442fae52a0e2c751c2d56bf0c74acf61ec835987b558b917256aac1e4c93e8ab1eeb338a14428c33c9921c4aa9d5568916642444bfde648616242891fe90a0a7155a0d3e204449c44f9093da0c448b9438ff42d06c309f8b97e41442c250620c84ae4aa3dcb938acc29d0a14479419312a5124ec858d4aa99b2738aad3a2eeff12f63884ae4c67b0fa4d5721355cac414c629f2387d2e552c30b92592b6193e41c82bcc172811728936cacc6b31024fd125481ee85588f7319954e2131522a7bcfc1feb140cd572ab4b83e92e9f2bc4155e831725493e0b6472c43aaa52ec302eae70a0b995bccc641457c2506b30712bd06bb0f6214755990545c3d90522a0c829179ecdd121cc85ccd5a42c42e2a450f65526a8ac7c154d6835caad22d712741831e5e9715e837e898c9c41bf420f3d939071314ebf697131065f8975c844d5ab9438b94fc2d462e51b0b9988979da370720e0f74b89bdc335061026f1729f0de2e53e1d16f0df618985c9be76634bbf5664c46b8eb1b131a5c9c9295d93bdc4a8bf579311233b5cbf44544bcc57213b47139a3a9ea96bc2d56ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c27 : Batch (0x2000000000000000002100001009000400000000000000000000000, 0x4010516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x88abc6aa164f47ed2e26a313d1fb3b0f74b93d2fd155eab077d16223f4a2c2e2a3dd0b9ab8c838a5ce4ab888fd445c627f451e71521ca299e24f154d5e6af13d90a7e4f4535773f0e8b2887429949f93f978f39e9c66a2052b2567d12f12f7998e6a959a5aaff7da9c7b9fa44412b459c80e3454ac4522fd778b0b543ce2691095d159e484fd4d5e6af7d8af04fded5e596433d18622f6357d14227458bbf60eb31fa21cab8588bd143584aa42af5db560e2bc2689fc4e160a6dc67b3f07d3c963217fc5429b3f117133eb55f6ad032cfd2a1df4b1df650ef71a9622ef389c468a3bc859fa594b2d7626574f729a8fc2ddf458e8ef1f624efba2c84859de12ecf2ca4acd24ef3229ecacac93a7eb1b0c85f74d8a85f14da5a3ea332ae33fca18a694cf390850d4ef397bee6ab91461fea74088d146c3348838857f9a6621065103145abc4593e85042a5453a2e2609bc1d5f6590a0483a562bca34fd65899a68a12b5cbcc4ad066192b5dbfc4a68a41caddbc49eb779a6c5c3fc2f279798bb7fcae9a0f3510913c840a9dff4daecbc1394a89540df5aa4fd39ae8ffb2c4dfa0bb7fa9c2bb29a2c4c11a79a785c93fa2c2c9f89f7dbfe9b218a8852ca7920e52d4d7fdc458cc3889132e2b1a44d57d87dd34544c3a6dc5ff3f9e85c9aafb0ba39eb628ae36189f1c6c30b8d3df6a313fa296139e9f955cc2c28a90bed4608d32a9d7629b71163a6cfc28d77212574b41bfe6ac5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c28 : Batch (0x2000000000000000002100040809000400000000000000000000000, 0x4011516100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x11266a9c56848c742455efb5faac15ba2abc1a55e9514d5cc7d560afa2d04334a5bde833959c5c4f92a28c419f6b3b182cd066f0e2589ee7e2d2974c4554f29f17e0b79fa5d66675c91d166cd1064a8e346c4d5ed514620dc60bf254d6ab0ce56d7eb303da56aa3dc5fac68b131561d566605131d488add149c8a3d05372722552264d6e8af728249eaa3ec58d6e8b1357815f7b9dd14a2afc8988727df6a30f73592e3062f87b4aac52252c7bd1d3eab0ca102b727d2e13e970414aa4556b35cc444a89f5584199d664be3a16671a762624f4d1462b64c55b35d2d57630f62dc539ed2e2776514733515f69d5c89d87e5b29e939ed5ef3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c29 : Batch (0x2000000000000000022100040009000400000000000000000000000, 0x4011d16100000000000000000000000000) :=
  ⟨verifyGroup 9 7 17 0x45adc458b8d7d0731021aa4ee4bb0c9ca2e47571091799ab6541acc64873578535aa9513b73c95663dca6abec194d3dca6c7d5fb1b34af95f1ece6af539431672f12f0f74e99d6614f5541b9c4beab110bdd852e0cecd55855b3423f4d66d8d4ed55cbec29c53b35aa4bcaf798af0f6a90bb35a7c3880e28563a2caf4e87b07757a2d525a4f718ecd4fae44f81bc7739a243553b399454597d5e950f64edf6a74687fcfc45a9c1f747bd8ff53b347fbdd5614ed517bb0c7cff0b94e89d2f24ea9caf95fbd84acfee3552c8d71341b8c244ab8b9ce1f6d50a76a9691cea928b341755673a22af0f622eab548719dc16627115ba45121634502b48d04638c313aafa0b9c60ec62c6c258579aa8b1a6b54a3a9a2bc44cf6c3aac452a38c55a222cdcf1d046b55562a43ee8eab2f82fa2c7d9ec6aaad4ecd0b4c755645c9bc4ebe2acd5041a7566e7b28abb9c89cfd47b8abc555ce39eca45ebe45c4a93ae7a3b0ce217ce712e29c53b8c468fb4aaacce156a71573141b54ae91a44ef608a83256e31111345d2e24422e5f45a155222e6b22e5f0be39cde830be4aa5d3a45d4b55b0d72bf0fb12f1d488b327c356067fa5c3fc53bccee3fc6ac0d2e79059b0ef230e06bfa58addec8ede45c9950a1d3f2b87b495bbda045a68e25e9b311ce7dd047dc465e0bc8a512af0f38e9511f745579fe812ca17bb2abea216e9d4741ee8aafa08f32a24dde71d3fcf2116af141a2acd2a917b81fa2c4894ebb06aa24de29ce33dafca895588828b17bcd6cadae75da08abb8c9fbfee229ca09e6ca8322e61a5e26c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c30 : Batch (0x2000000000000000002180040009000400000000000000000000000, 0x20004011d16100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x283451259c9415d8b0cee3e94acc598b352d162c2bbc4626b91815e6c62e448aceb6113b0a874b1476181dcea9159d6d1626f1f2665054da1c9c82a864166ea0848a569b09212424f75682f791a0b1f5b2660a29137c7ec65ee8f4555afc274bb448adc4d0612e4fb55862ecb3166972742a6f62cdee82d8444c4aa269bd742cc4ba158761a2d050213961d34206ba186531394ea8efb0528b290c91fe93b0e9a2babec9e522ef37137b1df49dabb394960b6109721586578af25d6644c93d345e4d628c51df52b454ed05220d75124f4d15b3589d9aea22bf131414197f5bbe84fdfc5f88161a6f41b0d1622c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c31 : Batch (0x2000000000000000002100040009000400000000000000000000000, 0x20084011d16100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x6a8b226bf11620de68fb8c4287fa15465484f88551cc4a208b79a9d02c51928294f17e4fc250e4a4bf29f135c8b919ea724e29e834711224e7153b259afb0ff9d8262835ca9c536de2e6e31fa595711659b345c88b41992282b36ad2e0e28cc31654c69e8b0c9668b1a8b371ab4b131a5d344dcb9bdd5e3eab5f843cec7395abf28e254519715ca4547988b320ea79d8afac355147559e666cd7dc0c4287b88862d11b8d2d0610751619110de2df71a5a0d6644ca182ef1143d3e063547ba2e274b04b5c4b0e2e3e037a44c3b0c7deeab5f8b30c37b91d23b058f8b72bab08aed456141c7c5860a8fbdf16ab0d629e26584829ee3f3b718af30c30d7ef7171b9951af831ae351aac4c416867f825eef4f818c30b7d46e29116fa8d3cb783171151dbee35589d2c8190313ee3828b8d54546dea338e273b628b0b2e57ea34515a40c2471862946c92ae12324b78c940c4c29d9238d3f05a2abc6392719e88bdd3e5c48333d5ab91555f8b0a9c6a8a782d550614628d567108d1121ed1a7163a9d92cd0835c9662acb89c410634a8d3ac56486168a17345b0bdcaac4e2215ec50f759859a2c37a8d7e9d0a37b955b8ae5ce28c348890f65187eeeab0554e8632ad121ec674aacc494bed4449ec3554eb142ad9ae382a45f73f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c32 : Batch (0x2000000000000000002100420009000400000000000000000000000, 0x4051516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x93a8b290aaa9d9b3314f5594e14f479d8a2d1e124f5af030d7c692735cbbd0efa03e9ecbba0dae3377753d86ba15f053c9ee6356bf61c6aecaf881a0c5888162e36c2d72e624f735c68624e195af731af772ef47b0d76a215e71254a39612c27b2ef0b64afca78bb44ec2b32be1ef818895157ca8b268621c5a88d90941e6eeec910e2068366d1ec2a7a28b7d44af969bb8af2d26496291c6853a7ee34313349eba5dc44d238da8cbc8d9636ba27119e8bbabc50d5f512de8892797e0426653489466b871a4eaf4a8e328ed741dfc17ea30813ea5ec22cc8793c4c7f87fddd5e2344f9c5ae3fc2c293a0eeeafa291b49c20e4ed707ba8820d03618ac4c5dc5ddcea222e365862aff3e8225920d54491b61419c59aa7aa8f71555fd22bf1eed703370333aaced1316f4499a58cc5614317776443ee06c347ae8aedcc64863e16ba5dd95a3d86a30992cfc2cc6ba4aa7b08a7589552c52a5840ffcaa075d27725b0a458a302692fea2aaa0bf358d6e2912c446c2cec75d9fa9e2cc9d89f9fa9f361458da2aa7a18a2abc8dd5407b55a44dac913f55b5d7f6138cd40f2afae8d71279fa9c2eea725e819fe06aa57c50ea35d09f286cd27eff53d5428709ae85dedf3f16f9fa8b99aae750a17649caf53d158228c38d129f2125de8a4d449eaaa2cfefe8318a13e4d8499b5b0225ae469b4ca3e8a1c9c514f658cfc28a6979a241076f7fa869d9b4e22bc4ee8b0960a9ec321 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c33 : Batch (0x2000000000000000002100400009000400000000000000000000000, 0x4071516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x286810606ef55b09439ecfca18a7579510bb838ab38a545eea2d78b9430de7706bddd065dcf67f39041d5d3e19229eb68b3b93f1129f18a2af3bbf945aaaed1b21097a284893eb327ea7166c315790abc9c8cdae890ce68a45d4317d2a2435b2ad4eff0a7a88b9dbc59d75571d7193f15b2b7615585166b1b2b6ab59d8c1161ac3e8955847c8fd8557773d95b50e16c91259fc757e0f2b311a1ed22c31c6ff11213a2757f2548c248f8a8a467f1d6284b8489ac9ba2448a429f9f53ec31279484fa6b638dacc5855d9f86f0e64fd3a4fd22715faadaef71624e54e2ac4f8d2a72ae28655d2b6140abe6a1cd572ae1de7225450ce7579dd145568a15e7d4a8459f54eff9081ed4e7d1099288b9ca448f85464b37848837fc0c9d87fd8523356289baac13a6b4f84f9ad4e4f50629f3d14ea7cecf70327697a122ac9bc24a8ceca898d2e05e852128912e38cf6216367d4fc841ed4e14e419c53e2ab1b97cd5aef3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c34 : Batch (0x2000000000000000002140020009000400000000000000000000000, 0x4451516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x3dd042be822bf459ac4ca095b57e8b2113e558a7cf5e604fb569f410d5b18cfa7cf606055ac6e3559f9452bf5b9ac6c2375f9a92131b6f5a495a6b5da792ba385ce83832ba575932193826aa764e05552e6c8d767f430d5a286bbbc596bb2ba392928aaad067f251ae12eb16a86bd1ca3a7f4f858d70f24ad73692d242cffb1dc59a42c858a7c0d93411461574148b3484a4e2e4c8a7c67a545c92e2e52b8b208d71dead1164b8aebbe8257495d8f22b936ac7062f6d73546ac0d352c62c563b8cfe7a55457e7e4ed3d27e5967771b7bfc9a8ffb290b27dae3349dacaff16f5cb3d8f4f1716389ed7de628b652b7717fc9e434d15614681a2a124ac95d1c848a68d5733f858a0c25ce514448e7a0a446a8bfcfc25dab63a6a4ab166840ae4849af0b093a4546e708d518a30ff85aad22cd13e4955a0976aacd9a16fae833f0f5d45d3c355df27127a0a8e53cef99d8d72b1c1821c9a8b15d9a8d79fabc9a9355be9e33c2b5070b9fa5c3d89fc95060da57902830dabb4687fcfd2e1439abfc286637fcfd16a71412f9de53cafd166a1975ca1c14f55b8bfc5db567ea3898c68af95d14a295b3cd4393897514ff3570b9fd3453c21d5f9b1cebfbf9e735135a793307f9f69a2c6ab3f66dc64361 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c35 : Batch (0x2000000000000000002140000009000400000000000000000000000, 0x4471516100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x2862ae9521abc53a2681046abd2ac10834899532b83095b8cf5562f655a2d4e2e26494d46a453f3f1721169babd2a56ca295baa9f441b5d4e12a6b9a4790419f4d25c904a2ae2324822ee8b19c62891122366a2ac53a2eee5e4e21ae83324826d15b9e8834497f11355469453f21027c5fb0d3d7612ec312a24546091569aca08a385d3e1228d86bf81b9c2ad2e51961a78a36689f0b0d3d72122b95faac4a889abca7de4fa0cda0cfc5ccbc585719fc4eaaa385bbc4f455d3dde2769720c4f897539edae20cb2af68b226c514e2f75b13b5bd5e42e310646d56d77f853a2ca0941aba5c506ae4ae9e8319221446a9c63a4626c5256135959ee5e89b5e12f3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c36 : Batch (0x2000000000000000002100000009000400000000000000000000000, 0x44451516100000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x1715cd5489c5c5844fb5e072514b5ca560b941d3c9eaaed781c749e8bbb353da28bcc941695f9d453b26c22c75d1562149d66a5f61928aea8b639ecfe66494d713f9289f94ec9041a1d462443a99d561835c8e2675996120d4f47a287b29c3d97e9135e7acd81bec086b5668fb0b54fb5e4a0ab3cd73251665f933505f6cda294105cd7e0f3d1af738e864994ad9b4af951ad9ac38cc30c95f8c971d6e8acd28e2fc55b8d139e8ab2fe83258b8fb226a315189d7ca2d8c5996a3eec60ab64afc236e629c3dacc85aaec2fba2b342278bb8ac62a313af8abb98c51aeab9bc7452d7e10a48b5d562ac4fae51309f558cd4ed8df7259fbdc83955819391393a94741caaa0f3d4fae412b3985abe8a156d752c1674757d1427d2303928f311379a173913f0d735c94bdd1556f7051558a30e61d4e2ab5f9ae554555575d5cc0e3aef051ae48e92123acc496764ee8a4940cf3b45dbe6e0b9b283328cb3239ac569470ba7afe060c528aa6cde7e0bfa2d5e571d1922ad5a29c55ab5ae50d411239d122ad62cd45be1642c28f2b85b5d5627e50e6abf73c95ee06b45a56a7040c8506a325673c94ae8a1cbca0d3eca51446d76b7350a1d465e0854b94e56bde6a2742750655a464ad714e2e5356a96e1ec568ada0cd52240c518ad5785153cd592135a09e435a446a935a088bcd5231341b15e60a0d8656586264eca3cfe9ad528a16157657470a3b1ebb43b29031aa7b8d5147b0e2cf723cfe9b250afd0e8a4fc5369e5fcc3d3e875d29e92d8e162cca291625c7aa714128b14b929e29f13a2b5525b294328a536f6325ef5f29b4f17d536423debb2fadcd5f709 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c37 : Batch (0x2000000000000000006001020009000400000000000000000000000, 0x104010106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x14d29b79097d4e63652622ce6e4fee64bc59cdef3512564fc57e87812bea9cc6ca4dc66da6a2b90b1d370a2bb374fefe1235f097e1cc3cdef35da8ab44a891579564d54628f535c854e8b1f4bd475682ec41a7ea7476b84ad1c4aafc15753438a3cad3eb90a9d163e5755b97a8ead1cc2c5297e41d664d43c9434d56287216915694739c58bcc2176932ca4529432eb5132cd57226ae74149f9599ba244152228a914aafc3de8633c97bce7e4ae520a3514fc9bd8e6ab90a514a8b24652163419ce64d4eb22a27bcdc5cea33f9aab45608fcdea658d659facc39c20c67b0c167e95a9c82840aec7a5f8f341566950a3b1eb221dce27c48aec32a0d9e64ab44f86545913418a313f51d1dce2c4a8cd5e6b931bf45994d799590f7516481654ac9568ab2b4978ab112bb43897a24cd59a946b84d50ead559634bcaf59a545757656897d844390aad4595d15a1ec83510439cd5a5343a304c7794a8aecdd2f44a9ea6574c8ab44a6bb8112a2e75fc8d442fd46116415388b156c90a7459955a166a51135da9d13619f87702acbb5930ab44fcf62155aa70673dd661567953a24156b34499291028e63bcd7408379a385981555de66f51167913c8bf2a2a764a5656e113f1475fca46a84fc6cfd64d649d953a3841d1d5d9fc144aca38dec7ac95913a14546796a9752eafd09f6389bded73c8d760a40c28a7c3190534a7593514889f137a997d9fd84a3cac28c28cf66148afc58c625173a4eb26222a29782bf79a8a8b2f958a3a1c438f32fa99cc48a5a3224d522a33cb55c2c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c38 : Batch (0x2000000000000000006001000009000400000000000000000000000, 0x104030106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x63d7420c82a8ea70b1033c9035fbdc14e9d5f8bf9fbac98931968a8bac9abccf227f9131d11828b2bcc75cad922973114b799e5511537593579b9d7213a1ed4659bf42cd5af7192a18b0b267e55e56eb5fc4c4ec70cadee4c42cdce8b19251d872b7ec1c3153e0f6bf598733842152b3f09156cd55627e7918a14ec53c9eca5a0c2743153aa73db2448858a55c2ab798c120c2ad5a850f6859722e53e5590b56a442fe1629c7f0d65ba458a9d192326a227c833f89ac0c5848e2ae1e4168f53858a7106af62a55d6d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c39 : Batch (0x2000000000000000006010000809000400000000000000000000000, 0x105010106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x1cca705f5fb84870eb399661f6eb438d721436816ca2a7429e5069f0855b8fb39841aa74740d4e2cc55afc7d8b396a0d5e9d2261eeab0fb4f8fe79598830f6a30a33a857ddcf62f02ac9e7b3ce057e911d60a78a9e4e60f6a71f6a343829e8a2cdc68520e539ae834f8731463ecf2b32163dc40aa438abcf6bf489f409fd155f1528f2d7d87bb842050e9d14643828e7ef73da457e107030b771cb592c50e35f95e3dc2163a1ef1d5bacc5786b31cf213442984429af02bf558af1eeab0aba593b52ce21d703147c0c2e620e6ab7dafc8e87b57acc5789110e3d5f8512bd92c54e8af1eeab0f755aa425a8357b142adee1567b20cba27eab156e13cacd4a2bc7d8ab7bacc579d6e34f8f31f6eb10313eeb7da0c7b827f4741badf6ab11d4ed4a57acc798e35f85aa1d06a90a2d1df60b57dbad0e1ec274f61ee769fd155e711457b90f799453ddf6e153a2464851afcf62ce1e2ccbf28ea28871c34b16745b1aadee1576f1573b35c4f4b7cfd06eb818ab35c35c39abd57150635a86ba7d572d1c30f7994713f3113f2f17e57b8c29e5f51d7ea31ee3dc7b9ecb1ba8d74194128f2d57aae1625f1f25e1cd3dba93d41d1c28f5d12fa3d54cab4cfc51843d8d56504afa8347a2bdc75a7a1819fbacd7ae9311699fbae8b0310e2d4e6558ab28f596b858d59a3cf5d7151419f9ee2ac51baca5a3cb5f695 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c40 : Batch (0x2000000000000000006010000009000400000000000000000000000, 0x105010906100000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x4f4d71af3f27e4f44f533bbd4dc61223ecfca39fdaf5116e2565627ce642d8b41c0c8292d12db08a0c3c588b1cb44ce9f7555a544189596a7ea70b6b85da54b90d73861e8320622ca3bd90f7092d85afe0eed13b173311412f34796cac2ae5a4c61f17718af15ec90b75caac1e4fa2067d2ad2213f3c93f38c14ab41a7c956b8c72270508a98d224b49fddcf6c962bcc898a88aba2d1dc62fc9db5e0613b5fc4c21c8eb8556d79fbdcb98b0cee8e554159aadbd73458190326f5327a28f45b0cfe662674513e21c9f3eb5c45956bf0f3a2a7e3ccca40eaa3dc81d1682b9bd8330ca2de3deef3f2f9ec438eb325164fa9c4fb5c4f841a7d4e591061f53e1563ad16871166646b489ed7e21c45808a7dc67d07b4590ecd539c4458ab48887067409f54e28aeb71a240f77551e7e5d6063dc41c0c4e922cda08616a76f147ae947c2dde5ab9a8835e67474aca0963545319684f839d8dae21d7f4799d4e16053a1e8e0af3da9c3e839aad7e9110635c31a16731ed5695107a28af14f1fb184aafc44862d99b0dd54a79a3a1e6608921e8ea596d4c2bc3ad1d7e10ebb538ab5be5a3cc2ad0ed7176558ab3da9c0f75dbf855a4448a8ec2bf998ab1ae7b7bcfdc21168709596a6628c48ace7e4fc31cb6567b0a2c7d5e13d57d167e27eaf35e2a5d52b0d7b0ad33f968d71af3f81a0c4dcbb5782e89135abe7e4dce38a8d781b258afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c41 : Batch (0x2000000000000000006000040009004400000000000000000000000, 0x115010106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x41c32b1757b2430cde4ec8371c14322bf28e40e0b596190520ee79dca479959819175d9f630c4ea3b057188517256a8c82a5420d4e45d7261a762620a7f22e20e0aaf12b8992aa71051f71357873acd869d20a4147f5d905718f30c7a9c1626a5408f340c82aecfb18654ca9c760ae31465154a50c416a71f318a2adc82c5c5f1348d44518ad28c548ad71c4d2245c77b254a166950a971afd8643caf05dabe0ee721e226f34e857bccbb40b24c627444de68911744d3a4aa044e8af0e73795e9d40b0c738bb449173251620c39d66892883facca722e73adc27507739ed02a51de16639cf644d6ea51133dabd0245cc32a713226fb4e90b71a445f41216778ef30e2608b8ebcc71c2cf2034d4e3a439870b5f90b09159c1dcf31 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c42 : Batch (0x2000000000000000006000040009000400000000000000000000000, 0x115010106104000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x16e9107f3a93138b0c3b8c345acc1bd9ac7116618f359951153a8ce49acc5814184c516a92629d296476a21221bd8f551aa8d7eb9073a9d9a27498a447b09131c6a9551898a74217314ed14116a398a55860a598ca464b1d5a40c85b0c2fe16618ed146e71462fd176981cc5725044c696cf256c31e41175329613a25a2ea66f9cc14cc929bd8619ac20e737b38867158bb161a584594563398baa628aabced4b95b9c4292a5141bd1341187314eafd67070bf599312bd5617eb30a2a829557aae2e17f170a2a457e56d0592156b31569510f8e895668ab57d0447c5654b0f55cc5e6ef20e21e9d5f9071570f5c88b262a71167919aa093587aade614a8b097cd4835cb0c4d50e477064d49566aac1ee8e504506a621c989d7269d21843d1d7b09d9a8c71ac3d16bf85859a44a984fd5e6b4a93741c83ac5664ec7bcfc87d4d5604e9ae276141ce4ac89fc7d53898ab0af55a042acb331857a741eceea540d4d1221f59122cd23f130f750d5615e89a9c74e35182b8c4ce0e08b95891599155694a22c51e0ee75cceca2895d1616e19495913f8a88c58e162ab3f8a90415f455fa2a89de420c83bdc85b8c561c30744cc659054ccf47a28b18548b326abea7458389fabe2a89ab4a285868e2eb47a9d161629c73cdc103552c77566cfe2a2c2b2cfe2689a08b1a9c53b249a84aabd7e15a51d2b53708b0d1c58e8f53a2c2c488915f8a7448bf17ea3b1c1421d460f2a74185ccfc5067ec7aa8c779c4ea22cc9d933739470e15fd16a7070cda992f9ac2c4d49acbea296c4e62fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c43 : Batch (0x2000000000001000006000400009000400000000000000000000000, 0x115050106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x63c4c9a91229e2ad6f3f8e8c72249aa72a789b8c0b338c6d0a2371d0b2cfc96da49620d1b3b9c53a1dc0d6c59fc6c4fc0d22d70c38791b26b5b0b32eea652e5b1327f4f6bbb4ac9350dec32d2316e71d719372bf3d4fc2fd2216648afd2a6288112271accd5aef7135878475169d9f822d7f53029ea68b878a329c53d4e7e9d6284eb5414e67448a75488e9dd8b3f0bb5658b351522eb39a18af10e2bd2abb62d4c5b80a90cf553d9dd12b70ee3d85b0ee4e9ed6ec59f82ea899cd0c21d8621cf6c5a9a444a8a96292f0c53b877286a78eddd479f93713a57b166a29c9f2269514f8b1579cd0c438489dcbca2d5ec5a99c5c619c268733d8b727ee357a4416e5f93450ef31d4e8bb27450e7e4f51b3d81ee7e9bddec2af48b14358ab4e8c593b3d08a314d3613d810cd2631fc3f97e2bcee49077a991314f8bb09ed0215ec59dc328ff3d60a5427e794189f17eab4885383c90d575315e5dd69718d4579dd2a10228af377102204e7530a7628fe4192c5ba5a4d49fa6ae3209dd3a716bbac29cba18d431e6b9cd4e20a3998aaccd22bfb184fd1c55cdc7b8bf5590314f474a8a1d1c60cdd3f596b8a1ddc998ab81cdca18a1dde5a5e667470a75495d2aa35c606ba19b81aa9066a711021aeaf1025b48b145f8a70fa91aa9972cb73a3aa6ef3f758d72c22df77aaa74a1cb626fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c44 : Batch (0x2000000000000000006000400009000400000000000000000000000, 0x1000000115050106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x28c85a2c5f95e54881afcafb0a449f853aa5f6b10bb8d853a2c575ae9d2362bc57a06419f87727eaf718bb2749fabdae9175b1444c2c2fb9fa1eeb538eb325461667f062b5dd7594e8af1f635cfbb487bd0acc1af577594b9e8d71c6c50d79fbdc1f6bf5583ae7fad57c6eea1ae35e7eebaed8475a8e1f7355984ec9d8d66aab275af81489c4117c7cd48b84ad4e17636b8a3abe9a95d165aac4c4fcee7ee3206a39472c49d96589d867ed77989f95e3156ee30959ab5c9d89fcd5aeab7b80fa9f06b3398a9508720d8a53857c2c0925b57b152a812164a8b712937df437abd8a91b0b8cb29352d98227d0b18a1f43ea0d3e1066151d3515e40b152b79276c1a964feee5bb0b5dd739 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c45 : Batch (0x2000000000000000006000000009000400000000000000000000000, 0x115450106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x4cddf0b41c2cdee83a241e44d4f2b9538bf7ba0e8b146226f7a88ab15e42d56bf1e641d0b77ab428cafbcb168291286a9965a3855a442aca34396f595331462b5574548d3e522b4a328e35e9e951635568f7b0cd6769e156b1d3e8f53a08a1bbc1c7598bce44a8e38bd05e6083b189109f5cd04f223f59505e6d7146282ad7586bd05e62ac97bae16ef81873d842176151a1c5898a1d761518c552a2c314efa39612c3759f89da26d5326be9116f2b466c2c35e8ef323e7998c3cc75ab5461466bd1c44ef73f19b0b1220e6a724512d541875de175b1d1ca2a6e14a22d4eeba3d4c35d7e5d6273f62d05f71508b568952a75111f969ee9d85825aeb73c2c958a35fbdd7213af72662ae364cc99a74abb24a7976abb08ab13e53d576195839a7c2c52abb0394a841a557e2c7471c35105d4a84ac6e9f41ba883a5aaea70b6b82cd9a58dc341166f71314a84ab5c4a9636b9343dc21ec3857088751c439694ad3daf410bf25a83a5cc5570b0a7cc55628c5facd9b037788dd8414699afec37b0bf59bbc59851afd86e10b9738a364ce4b1986a98a92cc2fd8617ec3a3d4dc22542557eb377d0428d9205f85a8d0304ea8ddf2d5fcc60eed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c46 : Batch (0x2000000000000000102000040009004400000000000000000000000, 0x4104010106100000000000000000000000000) :=
  ⟨verifyGroup 7 6 13 0x25cbf212bb031f852e696a385d4c618b8c3e962235597cac7989730e1703043eae966188b5982a516c317159d2e562e4618b35cb9e07072560f30b78895c3c30eb70b5fb8c21e163c478ae5e614b519e5fe122d53fc106a8add2242d0ebf17e7f8758588b618132658eb0d6697a98adb544bebaf11c661afc2cc12d665f994aba0d869795c4c2ddc65c9130911ed3ab30915fb8e220b3a59e5e6ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c47 : Batch (0x2000000000000000102000040009000500000000000000000000000, 0x4104010106104000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x13a25691559e71126a15343b3556043e4c869d151bb951bda2d7f0b15b4582bb75a7c4455e86574c5d569f7114a29dab4d958ab0cd41a7c53e169d13a588a8deeb257d0b97a2e6b0f059d2f0a2ccabafc528f159d2e9a30c25d16cd0b22770a22d674ba285a5594add4598bf45d16062fc19466c7c9655d1f9dacc0d455e8f6923f915fb0e57070e3458e14ee5652cbad44a5aa3559a88b061dbe97352960de8b61cad061aa54e234510b45cd43d91608785a2d522a6874eb0c1bc546aa7b9a86f14b4594452e3a7ba9a8d7e2b3512567b0539aea28b1220875f994144f6834e83d8a6bf09521472174fe775880e4b27701fc965d28a0d4ac313b2d83182b094d75131e6a23e47eb67b0f23bc2ea6a312b6196e52d2b2dcc60c332cd47685d28cacdeb34b89565479d64545171d010f2b5d25b599c88b5663b5308b52d45a988e95dbcaeb4bafcade3131377995f888a512a3912a798ae125148893789d5426e5312ab3216bfb1913223634ceaa9121214e1618e8b89ab4a3a668391197a7ea65a4a9a9f632c75125f272e222cd579857f2751aac4c5f9512b4ca25f510ad328e49b937b1a4e2bb4c266a156ad106cf2b22c610667b8b9ce1a2c1ca7866a0e8a51e6711818d5166c5a54558a2abf0745839aac6a85f85a2eeabf10ba2a6aaa84a945c2dc42a27b85d56ea51551151a6c7f22cd11639d6657d4f2f95beca595628e262ce0e25459c1c225662452d55c3daa1294b8bf489474faac488650caa543b8c03fd2e1e7913e97598b112e3d1aa9127d566d0e39d89dac70f4b5571d889631571d0246b27955852eb75f2b71f4bc449395b0f69d4bc4c3d82dacc4486538caa7b3c8a59c67955c3de6ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c48 : Batch (0x2000000000000000102000040009000400000000000000000000000, 0x4104010106104100000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x44c84caca2841b863e20c97a9623030f23ed0621d56ef1aa3349f4b9ce4244bb344b6ab1312f8fcac4de3e47ca766c0df6214444f22aca291f88a74caa51f609787b56ea3cb35deb304ec7c384966559845d544ecae26244474d548aadde29c27522b312748aadf6bf089cad4e638b31fe29622a73c90b25f117d8a55585590a9113a5154154891558912169b0b14e24eab48b557ee30d2388391ab510a579c4e6a81855d8d472135195895883a2b848fc4453eb64bea61ab1f95c251313a3eea601bd35aa29b637dcacb1987538fc1d6607b85a8c8facd030c34594e59cac17d161e44cb344e8d59aa45462fe8343c4b923531ab2b59c4c558a712eb3085d168eab95909099aae8f1110744eab1f2a2518a394d570b48bed7e2acaa967071471321e28e260f70f66b54b1855a942098ecd87851a44a589bcc274554f21574741c9d2221c3cd8e7b14e1e4aaab52c45de951c25983b877b1832a0c970b2cc5c4b173889bc5672b157baa6e63c0e0e25ee11ce2eaf170c1c1569554dc253c3a94c516bb2f52c2c858b109f85cac18e55a7cd6ea15b18ce73597c24708aea5c5dbc6a642cf31761539ac7e168763c4df629422de248c4c54d3216f132272b4891352c2c286795393555bfdc6ad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c49 : Batch (0x2000000000000000102001000009000400000000000000000000000, 0x4104050106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x1030919a8a764873a964bea256e83355c841a5c5baac4e89518d2e55cd5aef325645e5a15b351461933721c2fd469d9a9aac512a594badf66a47d0b96ae6262dc5bd4c54e16ab13e42d3a2c2a9c2d2eb914e558ab8b89f13e7f648b1cbe17356bbac214bf0f6a0a5456e9ab1aa2ad9a92d0ffba8aebfca1c4d5a0d6bf0f33c89d289942edaa33541308b328aa99ec8295b28becbd7529a57eeb8515f7fa4f73a8cd4c612ba2b5451e5644ea72d12b535ab5114d28a5770f75a78a397cd45365a2557e28651e56a9cb4186ea64cd55a10f3550d63035afc2db1d166d043b3d2e2432d4fa0d723925a2557e2c6a9a432d14db18a8cbc73d8ca6c9eb73556845cd45d6824865a9f5c95616fb0b356875ab66e192954e845e86a31353f8c385a5c18d4630e56bf5c8bb2cd2783817697530ab2e90b2659b2d2e6b0a9b51064a64325321d0ab30932cd4ad945044f89155b252a18cc913e2ad2e7556cd5aeed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c50 : Batch (0x2000000000000000102010000009000400000000000000000000000, 0x4105050106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x15d4744ac618a2a757eb925627cbb19aab22755a9b5e162e418d660cb455cb8459ad44b61693afe0eed0f6718879ec4ba962d6720f27b87ced664b42c27b5cadc4b4f6bf12d25ac55b85ba6441a757ee312a2d6725dc12a7b5fd1e5aa30872457e147a9d2c28f6f0eb63bac75720c2d1e5b7516a6ba0d2aab8587b46ca317e17e9da585aa7d662545392aa52e53728aa5d1d56ed18e2c6c6147539c8a7afc172aba7dbeba29eb38dc7606ef1de6684f54a2cc2c74f8dcf63aef3c88ece49690370b5c4f6724f63a35c9596bbd2e15b5bcb46b8d796e5435e5a4b58b771639692dca863b3477cb6ee7b648cd25b2b093a7e2e12b2d95b5c9e87914a9596827aacdd4f2b98ebbd56f31c25d52a0735383ad1dd63852f8dd4c51d7229dc303a2883ccc4f6a64bc55bbe361c3471725595f53bbdd7456a80bb43ddea62c69754c616de3844f53ed73c9addf4f30e25c5f85a4e6cd55c2c4395585dfea656454eb27506763dbc5583ae15476377d1e5afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c51 : Batch (0x2000000000000000102000000009000400000000000000000000000, 0x4115050106100000000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x4b96951ae4eb236518a7a8c25d72ab85853d743da240a72763dae6ea853ca5c9e8a35c95d315129d81bbc6b94f2c6977787b47c5b8630d28b53b1429c8399bbe1ef309ac6dae5851b8188dacc42afc5198e127c6d547397f4532ab4146ada2ae60e0bb968bb2b6a7aae364d62e2d466d942ad4a9aab42aeba5a85ad466a51cbfd3c618792726155a0c5da66ca9585b5e42ed089bedaa51441e7a2cb55662a73d2262bf1383b555a5d50753452e162ce1f35077c6c2a72b45d160e38ca695d163a09e6eb2b1aaef87cf58a10f9eb141524fae66a2e616e309edd54e2e616fb2ca2eb4d085cad946609754b0c4cab42cb87458c3a6862b0cbeabee19eacdab07909131de52e26b927a2a61dd4aa39c8a8a9696ff0aca7a8b909351e62e5474f87d4cc85c61aaeb2cc85ae5df0f8e8a9c7c8ea7622c1c51675618ad09d41b5421d7765628bb2e40df6f56c4df6ff0a5a0a8e29b2115343c4c22e26e35692138c9594ba3bbca1aca16551d4ede93a3f135c89d31c5d8a39395314bb0d063e3328654c51d46efa58a1d749cd4e278562c2c2ca13ea5b1a8e1621cb928e28eb1aeebec528e4f946ef8b95930b61227730c56189d1674b3c957173611db5f89de430ca1e3cc7d8e8251eb375958b09734d17228f7514b19e5d8b5928e51ebe2de4fd1e176590c1e5af1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c52 : Batch (0x2000000000000004002010000009004400000000000000000000000, 0x104104010106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x29ea58a8dbd379cc4c0a7711775989cfc2edc70f1790bb46ddd16b081767b27c677105d977bd9ec46a7c6775ad8af52c09f219f51a0eec34ba2ea625c488af46aec486f687b0e57071165989d3254a17eb38f8b0a7c57d4ca57187d2bc274f6b70592a66a9ee3a22c429aca9953789ed92a30632fe3ab306ba594b8e8a96bb0e26f704acfd2b8f97b1af1771828d4146c5c5c55f5b9514e63b3f89bcc2bc5198e7e57c70a8c449c2af504aa845226a22ee365645dd465f3f04b8c930a2c516ee83578a50e28b5388d06154a44890e6324baa55dd4d0e12ea70d71e79324c4c33aa988319d155e38dae2e33f078dc67ef71e2557272189d7c0c99fa9e8a29dae1e605b19a9ea6f189d441382454659af91f29c48891a8acc8ba986527ea322e5e11f57891599175302c8cf2228cb3898c953cfeeee13d890846a0c3debec9aa3531377893b3fa2abc4194f0e68d0af99a428371b5d3efb15e234bbe4c8dced4e4ac5787b538befb4184186b27c4e95b8d9edeeb709f11b712c2af97e6b7b87379abdc613e950af15e1c904c6911f6651e244df68316e26439a44f6bf0f71ee635b86b0f75c95e634fa5d663cc7b9e7851137b9e67b226798b8d56074b10e4b4f33d852ddd3e3dc788b8a46fb45171468e32d708f389bed46ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c53 : Batch (0x2000000000000004002000000009004400000000000000000000000, 0x104114010106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xa9ce413a3ad2f518f88d77c0c908b7d4c30ea739097b8971afc85ee28ddf070ad354f33fcacaa25bc5953b4b4ae72f7898c91392be33b88c6af233accae0e51489bfc598ef5389d15a2757589b54ff48c3c4b9924e41eef6b3708bab849cc4d3715e898c37399222dc385a996313a35ce4b88d74595c1e522bf790af4a8468bb4ad960f4b4d4878b314efb2e30f14e0fa977bce4a090f2bf8d218711a885083bca5ca375898b0dc42bee39517128d1428c236de236b79d56b8439d3eb9838cc898384dead1ce5c68a9f83cde42f1071a444f88553ae68244d690972b473a9c489d7853c8aec4d1741788f30a74e5d71f11a6a851a34538914bd65c2ef81811ae15d8cc2b6b74c91d9ab8dfe3fc9aaec15a917f8a7176ff1ff3734d8453a86a689fc9de61469114e20cdeeb6ad645285d93f712be9add4a9d35fe4d42df373fee36173c84a78f12ca4244ea624f1b738a7af3853bde60a6916ad05f7150a7275d6206fbaa9921f64fd3b611c62eec3cddf75d48875b8c7182dd76e37986149515e6b9fb8dd606a4180ee119f9bd5e15eeb31b37acb8ec2919c861b549dbcc24ea37f82ccaa5f0fa1546b614c80be7ea32edaafb1f63dd2a1d6953d8834c8c316eeb2b6b0bfe2e22c75829baec2831ee35cf6959fb8c38e1e152eb9cc4c6a9e65843cd6654d5e791ee8d98b17bc6cdcbba3b7375cfdc64fc2673f51bfc5984ebfd4ed51d63e851d6cc68af44cdd23617d8f313f7992d7dcbc57820d5ee375ce62671a8830eb2e30f70af9b82be6e77bbbadc62724fd64ff839592baacb541a4de61c53cbede244539228b83ce627530f70b73b8a91392dcc6afacbadc60f6324832ee8759137578bb2554e25d873989cfde305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c54 : Batch (0x2000000000000004002000000009000500000000000000000000000, 0x104104010106104000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x8b0977991b1ab3977c0c7ba7211b44d05ab0720e5594a3dc5fc1d1614aef07d3294ae14b8568ef5595522ed046a5c458b34f84bc84cb071667f85f563a08ed9cace0e39cff2b63fe7307c2a565a151afa5c458c34ba34afaea8522677861b8e6b0f2a2ff8ebc453d1657416f7545c862615b55d05de15b90bccef0add05e71378823656f314658835bad1ba0846a44ac9629714f8dd05e60b2ab28c9bab275a5dc2ef818c32b73b045cfd562b68d1af3590b8dff1522a1ec3ad4e558ebae88d15658a444387929a5ec71577846a2a7b0a70f29f8a8a38a3a9cf3153d8eb2fd4629c3d9e44fd0f2c825eeb1d5b86b9b8958879f9668f555596352c4fa5c2de361ecd50913dadcf2ab59bbe06544476eb3f0598e831a5d6612cd725a8708554a35871323a4dea251455a7d398b9452df510fe59dec38a8a57c3fdee3aaba9b8c9d8b611db7cecd6518954743f89f13f4b35a5d665152d05152f639d93ed50d65668a4de3628b639dc7556ef7b9472c275cfc16f1522b1d55862d5e7b2ad1b2b1461ae2756e8d668f73842b2b731bc4afaaa42a363b130afa28a7d563a13f17af84fabe7915546a571d5bb8c1134507d0fb4532a5e72224b102248a6b28a5c5794555a3495c7c234432acf20ab46a14a2a5cd6b78a86b53414fc89aee345139a689cdc68b5f09f98518d6e798ad644e90f2df154b86b13a46d6f539ecab46d563aef798475c214e2a586a5a371659a2c22ebe4cc18c7ba9a5dc2ed07b70a564ae5af114606ad2cf27b59bbe0f11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c55 : Batch (0x2000000000000004002000000009000404000000000000000000000, 0x104104010106104100000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xd508dd05df031462cdde1134173c1c177136b86f3bcb0accff11f70c0c4c879458bb7f825d66e13034132c1e52ed25a3240f2051559e5d6d58ebbe1e16e22de6f723a2cdeeef07fdc49fbce5afb898b1acc1bd67530975984caccded50709bd67211762beff3e9211aaef57cb60ef123a1bd217189f29cf3055a35d6156794b8a1aad22ef788f31ae29aeb1d7416abbe0609155a861929929a8d1af3590b8dfe3bc7f8d5588ffb8d842bd1a24f3f798910ef55badab59015e672c5ff27b09615c47f8b0c9f028da6879d85530f3b09541fe9f31a966b210ac9866a4d46b9d66911287469ce53ca7c9c235c6d71164ba44719df857983c95489a4e916ad05f715 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c56 : Batch (0x2000000000000004002010000009000400004000000000000000000, 0x104104010106104104000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x3dc44dee8db5c87a2e0a775c15e219ac916652994a99e5eee30879138bb8e0a1d705788a9b8c71a3ed77b866aac5dabc64afc4fd765e65e116716a8ab0f6c966a9c46f2666aa62bd62d77d875c5430b5464b34758c97dafc43d4e13e7d8b8b899afb079318bb27c3dc86af4383c50ebb063389ed4e7da9b8c7d866bed563cc79c5c7b875c4cc75371b5ebe8d0f62ad2115733649aa1eced2966abc4798a73d8419cc7898c539edaafb5981ed217bc1c43a562acc20f6ab5392b0f695aadaafb5f854e3e839e6ed6bb84598b38d87b276f71c3035593b35c8395f1c5e6057e443a6160d54798f30f338956e2b0d147192fca81ccc2af608eb0af398d74fbcf0a7d0fbbb8abb08ab41cfba089f0ab30abc7f2aa965a2ccab35c55bac1cd5670841aadaef31561575f51dd60eb8d9cc29f4144aadaefb13e12b53d7d47758b195913a9e1ef18a8519ec51a447886327deeaf07d538ab8189f2aca28faa77dbac0534ba4478a065f5593f40d2b1ef393db85aaef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c57 : Batch (0x2000000000000004002000000009000400004000000000000000000, 0x104114010106104104000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x1862d576ff89b5c28ab2a8307599c620eb338c6a0c938dee3bdf7130e7256af598c977c1e5af11134849399b4171848875d0d92e3788f30d7a08a32ccab70bbe063842ac5aa9a7d1af3590b8dfe28ea715ef324e5d94ec956454ca59a89fcd68611b53a6c8429e362f3350875393e8d648a794fbccd46b82aec7278dbbde7417dc54514eb0a7758af27ea71e737388a2abd33591e69d93f8992d14346cfd3575d85c616b531d654cf783b5c174f1a983ad6a9f1dc3fd4e8b38b8e720834ebac1fec29d896bfc1ed3aeb89b5c1828d6b95340d4e05a717779fc9c2ed4e10ebb6ba365e3043254e7105da654e5cc60a35af3fa1bec0eb55a2c9f538d71bc6b97c5cc646ab77b0bad1a3dc27eab53bacb08f68d04f98cf6599062cc9938853bade27fa98c3046aacbeff0d7b08713fbae2e3c53b1fe5fcbc75aab619ab8ea305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c58 : Batch (0x2000000000000004002000000009000400000000000000000000000, 0x104104010106104104004000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x107282156a0b86071508eb848aa26f38fc447587b9edc240c669e6ef11b758ef43c440ab9393de7218a875cfc578eb3057622244f2ea1ddee23acbb87d2bc9e2745b43d16aa8191b3241d79388dc6a75182bec90911415ee445da1e72109138ae7050ab4b8f7528a72adaae17d8970cda08e116b1b81866bcdf7151152d55e042aae3a912768a8b516eab156478ea948a96aaf0e8a53542dcc6971e6475ee3cca512ed53caadc31177acc1069d54c9fc45d62a71112e4eacdee122475671122a1d71d88c0dde1ee4e8f74687ba647ba755e3dc7ba7552c306722c834c8c34b9114eace0e29ac924248d042267148c145387314e54a2c48accf6122eb0916ab8557117dafc0c37fc4dda26459a945767616a35bbde654d6156477d1c57d3df6ab2a68989daadde838b5385e6ed1de13977aacac98dafbce6e3dc9cd66371d888759c2ef0b3a787b27e9593f11d8d8a7d06fa7977aae22f328204fd3cab77d05e615627d4124bbe22fb1c27dbfe2a3dc75c4c44ceb5bc448182ae6e8d7b814f5320d3aeb899731a9237853e89f13aac9a5828d7dd460ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c59 : Batch (0x2000000000100000002000400009004400000000000000000000000, 0x4104104010106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xb65989fbad5f290b713f389bd5f390af7591ba7a761d6c31e6b34c89f5ba949a8bc954aa84cbae7f8d90875dbc7eb0f650af41df673591479489dca66a19d3ae433f1219f93509f4cb5dc77f419530c790cfc12ed7a3a4248490a227b5299440afd4e147210874889d40ca464cc7146ff071a7f2ed79f843c9c4d53ee3bfa0c51a764b451c9e6b5ba787fddd291464250e6bcfc94a6a28c71a7e435b05187143ca44cc84ca0c943cfc8dcd44c93f213ba9e862bb350ee28d4e0e35515ed72c62bdc69137ca45188d15ed7378225af3f42445912a54fc866efb1172133f2136f9692d3ec9dbdcf19a89d93b57a450313f84c2c2fa991854eebabea4612fb94c7c78a764ecbebf67224efd0de938bad6d277881bca7acd944a8d26bdf5ef39a99390534b913a90a1cb5e249d377da942066e35eea96822d4ac3789377dd664307 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c60 : Batch (0x2000000000100000002040000009004400000000000000000000000, 0x4104104410106100000000000000000000000000) :=
  ⟨verifyGroup 8 9 11 0xf31e67e84a642ff9bb8c5988314f438e6e329e4bc94adeeea38584465f039b86abac7e8af85b8e56ef12a469390bbacd15fa11aa711b3981853926131f0b99f93f6b8af4263e25cbb172af2824fe5a9fa7848d3c8fa9f4173848ae43ca2c5069e75ab48494f85929a38914b87fbc58e530f22955a25c578a7a7e7e5388856c7c4b88b4fd3dab595194f0913dc2422d5a2aaa33dc2c29dd624682e727e246126bc457e2bc17355a2cfc3dabf4f32e535354f93f2e39d9b9292664fdc6aaff1435189f7197b5dc5cd3d160b92fa1c991162ec8b43a9466176a540c2c758a70f6aa1168d4f92b27f455db9e42fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c61 : Batch (0x2000000000100000002000040009004400000000000000000000000, 0x4104144410106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x52c4adf7410f18fc5c4ad2a52897186532567b408ef11621ceaa3256a50a34b85dc5f22950b32ee978578c1c41c41de363b89860e75cc1e7647d0b193077b8a19773237b4b63f170c32bd2e9684bb0dce2ed9307acce47d841d1645ac82b2c34bc7c8fa16aca1d026448bd743d06b8390b0a33bc1e4e7fb2424efb15d9fc7e1647e2e2fc5fdd42fd865344ef0b7551ccca6c9e0e7948ca431e2e27daa192a514a112f7959cdf651c9fc2ca39670728628daafb10b268aebecd62eafb41b244adf74519227cbb6a89b8bf95d14958a36ad75f74148c24958a29d42ce8b3b1c72b779092fd4d2761069daee2e04a8cd7551c2e7f458f896a8a9f1ee26f4123e53d37a0cfe8aaf27e14d5e21c25cf6415d54625a9f9d838cfca7bc68ab9091a3a821931f0834f8c737a28449734f96c25f711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c62 : Batch (0x2000000000100000002000000009004400000000000000000000000, 0x4104144450106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x152c324f45057a870b7dcd47f8ff0eb11a43d15de958bb29650eeeeb1465054b458fc2c649411661c5774b13b5c93961d662e3fca287fa8ee2bb3264247d5f95c1c660eb8fc2c42ddf070275c2a2c7e1622eb30e228dfebb83d2c51451bee164acc9839fef7c2cb429ca3469ee186f78385ccfc0df97a0a44468974888344b85f607585ae4518fb56b8447dd654c87172d57d8eb28a27f4385bee421f791708ce5b090fb788613c43a820cfde2914b9073ec51a06ef4684bddc245f63eddf6910927df68da3883c0c5cbeeaa49c5cbec8384fa4438b85f64ecfb1ee7d985df692061730309a2fe7f097da347d885abe3e13448a360ef1d687dd549b91f9fd1c3ec7dafcc20973590523411098f878c7eea40c84bed7e51def850912c89d46a271a15e70815e2c791cba1eef4585cfc25e58e67974396f0bfb7977106d799e5e7e28a17687266836b8ccbcd464217e5be7e6b77d3c4fdf63cc2bde6ef4a89fbed7f2b1f65d9450af4694b177459095f95bc4ad94f99a56fb1c659bbc662bf5b4aca78b39da8aefc2c1e5b11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c63 : Batch (0x2000000100000000022020000009004400000000000000000000000, 0x100004104104010106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x1ce6f07bc24469bd3ab706b21907298811e2910e20c6534ea346e040d44929d1fa888f104eb93aa447eaf1fa42dce5b84e8a751216e7282528fd4cadc7e3fc85b9c7f89152879c5532b72385dbfcab8af79c246a85bb8d7e505e2fd37a0c7e94a14c469ad3a1e43ca24831ee3ddce9526a3561291578a90f74e8f752adc3cc8abc42987b9b4c62d2052239c8abc54a4443dcc6f14aabc8e12a3ade2d51eee71e6b71c6bf17e7984e9c4d23c444a94ea14af15d9247e8b35f85ba751a2f37a2c1e2f77388d5d87e9e42ecd68d1fa06e1ac96f3212eba8a7506444d515342a543dd02758424f2f3578f15da347895f081a887de675a74f61e2791ee1eef1739150f25379984798e17b9c44262a3de3a410811a4d64e4848fd97d14f62231d4e47b8d584d14fa4dd57318fc5d9ee758fd1d67ec256e4dc212d53da35e62f45a9c53841e72f1107788e363c465a2349d1e7118e837986bf282295179c84acb622f17e8fd1e7098a9fc3261201ad6f5188bf48b91573bc566222a282ece42ed15727fbf49c957969458abc58697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c64 : Batch (0x2000000100000000002020000009004400000000000000000000000, 0x100004124104010106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x3cc5451683a75211fe7d95357953c28fb5f8a52bdc7151391c735a8c14a88b8927b9d4e82fd1277ea421c6fd2964ef0b2d77c443cd72275111e7056b9271fb570fdabd04215e345079d5672a29f4708f1a29c4be0f6f30fa438f6a32a63ed0e1e28b3daed4e3bc3ee5b211f64e55e828528a54ecb622810f38b8fb829177ed44a08b7ceeea15357c44598fda9882dc6df0f153bbc9e7385448fd2bc245fa87acc245fa64a8c325161ed46fb5f83f6af412a7391de82891272bf86b3aa5dfaa315e29c96a2e42505fabb8389aaba810ef9acbcbf9df390a514a4b5d8a513ab73d93905ca9672f13dd16491e23d895445151e3059c915a29f426642ff71d6caf859ce45987ed0539418bc8eb5ea63dc52bee421f6bb2721767f93875c75af531fa82c5c4b8fd2831541bbf0a39c358f185b0ca090520b859c864bf452992f1328ef139a0bf6aa09db2ce5052e832682fd4ca8c25b2178aee0e0fb3dd175323a4760a84a74419173ecf745b5451b1d7f4315141de22cc6ab8dfa444c97b873c5451879acc79a8cfe2cc84bcd16d523b119d953167977d88a829d17539cc14a29ab0975cdc8e9458489dc76a20f6babec42882a9cf626484909a5a74caf31f63ceea21d4621d76c70bb22b877d95118e1fc7b9d8bde68b9a8e12ea88863a4e875dbeca09430ff6ae365a282a787bc6423ec7fcd493a6e3ec7dc866b5d1fa48490d94a0dc70f451ff6fa98f1296217150f38abf55e3ed8596d044b682a5c45df4f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c65 : Batch (0x2000000100000000002000000009004400000000000000000000000, 0x100004104124010106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x3dc22aa746bcc81839bcc2b4e6c984bac88847457c46167bafdfa4443ce2285cb409f39ae58f1578854e3af709f57bfc5fbf49a9539c835dee75c86b22a6a50897b89f22cc74cc863b059bb8c3dc8a92788bf5664467675878c3c0e35be9f418a9412732d78c2c8b8f32731735bf6862348891a83070c5606eb15a4f88d14a4e9ec835b91117f1557b8e56ef09ac860a2c7418a896d1ca0cbe222432d3f44d4e390c1449eb2a0a431524e3f6a615b9792fa2b866a26b0b4164309a19114149a94d88a0a4113e45905598a6c4488bdd05c2a241fb452be4beb61bd437bcd6128aab4909218a93b88b8e6e1fb0b0a9b565e9688583d8b928cbea291127adb866a28d273fd2d90c24535fa2fca0955a8c865b110f622d3e5346b8e357a449d96fa0c443dc257e3bc99c452d4d4b7d06b24d5112ba738e7177353c8b945dd6431525a2eb519a8ff0ffaaa7c4f89f71b5e4305a78969fb0b29a908d72d33b51e5b110b48a7acb8451ee2fda288594f183aeaa615f37afcbea2912d22d28b7bb866a51e5b09078d7488afc4457321a7a6f1595bec4dc2b55f2b2043e8a74695b28e341673770c268a0add04a3cadf627caaacc85a8ddf1108757dde0a5d96bf21a78a30c351c5c859722ecac9e58721ad89f0a5909e459bde56f1968d50c3a2cdc147695f8e330def1114e49dde1672b7bb863a4e411717ada72f115e93871bbe5a54ca2cae3b417e861bc5390b32b7113f4bebc6735326e4e42ed87597888ece4286c3add65ee26f8d1af597dc860b07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c66 : Batch (0x2000000000000000002010000009004400000000000000000000000, 0x100100004104104010106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x12d43c4ee56414bf71841863d14b951cfd3985c7c9696f9c95ba08519669728224f715068abf1f8ada5ca0a5abfbb8195922ee434bd3c4e87b48afc2e56e2fe3eb3038a757e0b8e45063dd15774bb0e7e122bf0d661a5e5713089ce60a113bb9ed9207b8a9394b6273f12d4acad1af314e23aa746896a3435d3e954185a656bf15f070b789bcc5f89ccb6270b71883835ae5035ba5c81896c1cf6bf59889c2c5ca164760f2d03ecb60e42e8241c8ac2e9e8d12d83848bf430c2e26bf51bbc146b98190327f21828acae42b3139fd045c50e5644ea5c2567e4fc419eeb2295c8978224f6b99f828d64a8dd591a0ddd5f457e854c41bbca7d042fcf73f4de8aaf15e45a4228c8b4b88764d2124215503acd3d06b9176539414853e282f357b5e2a15ebb0972e53b2d38da395314670d1c5bcb912e5db84b7c4ee33fbb9645be8e12aa52deb91772275343e9c21713b890b19dd67e13a85a1c9f8bbe445e2e44fceb1311299c2dd68ac728aa396f9fbce5afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c67 : Batch (0x2000000000000000002000000009004400000000000000000000000, 0x100100004104114010106100000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x3bc79d745b89ac4d4e1d71f81d4475c8481873bec7fabf3bba8ff0a385bbc11b4d95d645652b39708b7d3c5c67f131def31c627c57a067e3234d28e2e69f75858af54c44d8f757389f1c677abc2050ab979bee8211a27f711c77589bfcac84ff1b774393f8585be823fca7dbd739fe349f84b8aaff63dc69a53ca7cfc0f638b1e7fa915e1af3f4f932e30b9a08b99fa2eeafb90c547d8babed2243c1061c73f3e8d7139c90344e3af33ec0e39fc4dd640d357da448e91d8984753b3f7590332613b775f65f357d9c6a223a4ddfee313f1ae2097f9d0eb15ed7ced64e214e6bd6427dae6448b52e3532fb90c1447c5cc4c89cb42570314f058f82752230d733f0c35ccae271da890b2e65cd8d0d5aee4523130de5949fdee27592c649d13448ef0819f840d66fefb079df6e6b8c4e8a49d1324e38c40d4e270b15ee748c5441e262269d09d3ca5c89a248157907256bf15dc891542ee31348c7682fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c68 : Batch (0x2000000000004000002000040009000500000000000000000000000, 0x4104104010106104000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x23aff10b245560b8dd67f0ba8897d4e231f0a721eb1558b72beab14f9a8b18e9565c43bac57f0b26a4d5ff0fa89715eca394797d3c47eeb3b88cac2044091acd156ed8a8b18788d0e3a2cec58858abc5fdec4bcfcd6ab17e162a725c96b8cf622aa7b8c5e63aab35cac2b3754a94b9c9611e62adc6afa2897c55715663b1f88bbc2775b116839a8b899497157b8a549d92f958bb846dc616970c60ee7b2cafe7e28c22d4e0f2a7dc5c213b4ba06bb3f17e5392f2b32c749691a30c7b5f84e9441bd46474f6bf032a758610b772ee1b9e54697c9857ef32b177bed6e5f35a88b32a65be7e8303d9dcb24fc146433d965063cc9b851c2e7e834b87b1ac49ea68309d41b0c9f962f346d140ef3f55cf654428e7e166ae7b06b519515998c47d6606e9d116a97997960c3ce7f773d99154502654b84eb8c1658ec328a539862dc5baa49da9c2dee253e44d66546c76220968b30c5ba22b312b3d966af0cd5786b45843a74549dd868d18666845a74b34a861a1c85a04596ae7b4b829e977d594458874eb0d1a839cc4c4fc41cb62651c25f4f8589fd849b98f9389cd6a22c629f710b7d3d3e53d63599fd34598ce51c4ad3d3e29f4741cb455a6e156410bf97ddd0e11459abd2e23412e7b4ad4d3e18f3f066ccaa39fddde64dc0ca5fb0843a26b233c46b1e273f41d1622fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c69 : Batch (0x2000000000004000002000000009000500000000000000000000000, 0x4104104050106104000000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x23e31c4591a484f6a787bcc8583da0685a152e43c8597eab46bbc4b62628b1f46e06ed02874145c862612eab7785193f4bc4c9f96f9498f0d2dbf1e592549c825439eaf4263dd6df85a0929272ab958759ec3d8bdd051d4ba8e26ef85823656f30ab3866e272759ec5faae56ef8192104a6c32790a3438425ce146cfe7227e29dc628dc27d90c4dfe2172b11a7f9272a74f29f4385d844f84f89aad09f56d0d1a252ad27e2f73fa6c9dfe14d46cfc99a8628c2ad1ae39fc9de61073f2eb2912757a862c3279fd36172105ec66ddeb33f14d9fc864e12ea3866dbd3fa794c51ab5de147ba9275791c0be815586d2fc2fb1d1635cad57a34518a320cbe2455e35d5608b58e153e5585d05f715096a5ca0ac6ab958519866bcb428e5a274aa4ac9fddcca30cb2bf898a0c3c76ce49686bdd4bf55cac0979fa8e5a27f2d75c4dde2427b1662fd5651c5f8a735aae56ef8182ad2a5150f256a5ce52eef44c9f8b19c85792ed7908b14ace3256ef8fc548aa3e4ad217191f2564563eb17796f14e2dd528d89c75e629cef14f3f08b4b8aca54bf33c0c5593ecec6c2fe8a08bc9cfe4228f29486ba27ebf26f53a6833b81586433f147b7ac74f859371565669f3f16fa3ca49f86ba797e2bc6b3acacac62cc550d755a36eb4f3ad0428c55a457f4577c5454c586dea9a0e8a97841dbc57889a2d8f0b9f95d18e2ad3f6f0efac96fbcdd41649d779b4a9a7e83a3cb5f711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c70 : Batch (0x2000000000000000002040000009000500000000000000000000000, 0x4004104104010106104000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x206eb28281bcc50e1242dda2342f74d9fc450979cac4e5212428d7f89f8f14e6b2fd8f8f31e24448fafe9efd95b8c516824fe560deb31ec9c8d507b5fd3dc72b129a1847e2f391358bbc68aab7e89f17eab0eb55c7ca3853a34a3bacf653d1f55cae0617eab13e53c25d6eeb3985fd1d460f195d3c506eb4755d0e16ef2ca2b38579a6a29c95abcc39c827f8b3e8c3ada2dfe2bca733ced09fa3682f3849571175310e21d5e2bd2a52b8c4b8299ae9752b0c1ac2a78b9f90e72a385c4c122f1ac853e7f119688505fa78cf95ac66a4451312e12e28eeb4897ca6b19494f29f1112227e535888966d1c4d506f3a0833d634f2222ae4e42c51d3dfb2922644f064449fd1c56e2688bcd9b4109f4484599aab27d1b2d10a22c25c967b05577913799bd224a44fde60969119a6b225de50c9f85d047a50417d22b11414d522f378e746a0a721cf3293c46b9214f94e1d422d5e4fa46868d1296a8b3073a1b8de72727eb284bdf6524fc9fa434f13e31d1641cae9a50c536573f96c2cfa53c88927a78ab2066e91085aac85a8c22682cd4889f08d3885d69f114899aab29e6a94f85a8ceb4724e156976683bc77d1682cd8f879146cda789f9274fe828915e5389bcca7a6e12f4f3c9475f87966cac9a156850de43a8c0b68731d3e21c8d55885a1d467510b5f83cd0b57a7c13eaf44a3642e329e14f94cd6fe44c27d8e2c5563579811b4f55ca43092246d05aa27c358af25a5c1c4a68785a2d5afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c71 : Batch (0x2000000000000000002000040009000500000000000000000000000, 0x4004104144010106104000000000000000000000000) :=
  ⟨verifyGroup 9 8 12 0x55c63d0c9a9714e4788f1bacd68b1f1538f94723f3b95c449c823f3b9c837cd43fce5e2b326a948a19358fcecd0a6a1ac8fbc6b3459caae2e49c7b881add1496cac55a96a68ab15763162f3a2c7e22ef1464ad8608b25d87572572d2564aecb391a885a8c488bf41b0e3e0ce0cf293c92b37cec0de8b9c831cec37a2e569722e4ee565948b88ba2e97459cbc567070b8bcd1a07b4bcecb38880f632a35e7519a8830694a9713c54aa328a6185915b3ddc45ba5d672b968612ca20460506959adf4298544868351825a04e159cb457835d95162dc1bd52cd2550612421cd69d122b161a342c851c2e5a12a6512a61106458a34a9a54a2cc45d8522abe8af19cc4c59440dc67e09785dc656133d2a242685f9ecd5468cd0cd46bcccb458884fe172b10b9595aa50f223446d8d222441230955bdc53825c2556bf95b56524450720f7114a22c1aa9784bdccb2b08d328e152ab65a20ca8b544bb84a79277892ba884fe9ef129f51bac2c4b6b6a8c4e6afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c72 : Batch (0x2000000000000000002000000009000500000000000000000000000, 0x4004104144050106104000000000000000000000000) :=
  ⟨verifyGroup 9 10 15 0x216fb11721677dc60e216fb1f614713c2dfc27eef1df1f8588b12eaf1d6b703ea8cee1de7e77e16277156852a8c14677529d40eea551bfc7798501fb0e873f03fb88aba8e875389c2c8bc1e721577193f7dc2c2cdee12ec385c4c458abc2d8639d670795cb427e29f3fa0bec7b8a71d741898958ab5fa35f7456a89f20ea506a41cce9503dc2e26eb29e4fc4595616fb1f66b8529e441d3e41e8a49039dd7135b89f12e4a8ce1661b8c847b8a1c2df62cc59a55aa8196c248383dccb131e63de16fba0847e26f315629c41cf675a3899933c2995e6fb4687bbec235f6910ceaadde3bc1ecb22ad7efb46d1daa1de42cefb8c1c5995e2ccf6839073ec55a0e67061a5e278552b5c42dde216f113f85bbc6a216f113f85bbf0a1df5b2830b1d642de3855283ed568d1f656cce971de956acae5b1121659858ab659cae0e061c4dae146f741eea9722681cd6521670735c94d444ac95d1495cb6270b848ae9234d2168385989724b5e272d06bc4c44e1683bbe5b75089bde82107c2bde9a156ef0b27d09d9fe0e27621a5e278596a9455a3e20665186bf3c60e3bcf189d1622ed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c73 : Batch (0x2000000000100000002000000009000400000000000000000000000, 0x4104104010106104100000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x6bd44ff23f032162ec5dc4daf211f62dc8f8af2de270b1660ab9fdbc0ff4525ee31f85bbc14b452c72b08770c7e161323854b712a75114a2df3f5068b8589bee5af11667584bd15da0e1a0a554d1e6c2cb5ae38467a344fe5f4102aa443d7084ba449b97e41b851b4513f518a1c2e42484c7146d589cb5f7090de4d566254a54d4ff1fe8f896a3441c7e270b718276a5559394dc57c7d6717059992f1968b33267313778a890653c93d066a14ae194c2c2bde6708cf2958e50452897a8b1e6b130a35290b0cf94d4c85aad223dc3488914f4555cfc2ad0b5370c25f6fd1aa3fc95c2c819132829184bac8492b81bcdae44c89a8208748c4e16fd135253559099d595564d49aca626ff71879a0c8baac75c0c558a38988305f11d0ea31d6aba1c2dde33c5286b1fe8753aec1827390a16235e6ab10e7386f21d4aa315e1ade28494f12e8d26848c4c2569fa3badaa53c89d04fd739212524866a7114e26f211393f4d52e4a4135235f60a35fe2134f11b1307314dfe0876394e275311a25a0e168b043c2d7e49c4fe6e1d7379abfc10eaf4c89fa253f0b90b8c3987319d821e2b10e63ce4e6b860d15ff214f8bf0c2af15e2fcfb532167fa12ab0f22bd123eacc10b23bfe4218c4392c6396e26834b82d8fa0c66b7fa129751837a2c45a5c44927419213c626790530ab213ca1c14de234873cdcc2a3529d5f715 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c74 : Batch (0x2000000000000000002000000009000400000000000000000000000, 0x100004104104010106104100000000000000000000000) :=
  ⟨verifyGroup 8 9 13 0x3acf303faad6214685208b15145190740cc775bc88d214469235d287750ea428b1489440e77542d34b2ef207511e72108fb86063fc59afc93c4e0eed165156b1778d781889b8dfe17f1b0fb9ddd4122833fe26c10ab778cf5d4a393bbadc477e45f6b194828eeb2ba18f75b7c7451c4ddf0b079c7ddf03113a988dcfe4e3bc589c6d7798c77392750ca7a277585bee823fc7fbcc29c4cc2c93cddfee313f93927127bd95f3307d638d7718d729449dfea724cfe9a1ff3f28250412f6f89dc67f0bba86450e8d33cac8e393bcc9fc2e86fb90c54899139a893a44c918e2edff071562adfee39c837a8ca3863c4c89cbe6afb020c5bcae3a9185b8ea244c89bbc70871d4d5f070ef878b7b8cb33515944d223bc2462679b8d5f1511379a162ace74890770c7682fd (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node90 : ClosedState 218 (0x2000000000000000002000000009000400000000000000000000000, 0x104104010106100000000000000000000000000) :=
  (branch 158 (branch 98 (branch 136 c52.sound c53.sound) (branch 92 c54.sound (branch 86 c55.sound (branch 74 (branch 136 c56.sound c57.sound) c58.sound)))) (branch 98 (branch 176 (branch 130 c59.sound (branch 138 c60.sound (branch 126 c61.sound c62.sound))) (branch 188 (branch 137 (branch 149 c63.sound c64.sound) c65.sound) (branch 136 c66.sound c67.sound))) (branch 92 (branch 170 (branch 126 c68.sound c69.sound) (branch 138 c70.sound (branch 126 c71.sound c72.sound))) (branch 176 c73.sound c74.sound))))

set_option maxHeartbeats 18000000 in
private theorem node91 : ClosedState 218 (0x2000000000000000002000000009000400000000000000000000000, 0x104010106100000000000000000000000000) :=
  (branch 146 (branch 132 (branch 125 c37.sound c38.sound) (branch 136 (branch 119 c39.sound c40.sound) (branch 126 (branch 98 c41.sound c42.sound) (branch 130 (branch 168 c43.sound c44.sound) c45.sound)))) (branch 152 (branch 126 (branch 98 c46.sound (branch 92 c47.sound c48.sound)) (branch 132 c49.sound (branch 136 c50.sound c51.sound))) node90))

set_option maxHeartbeats 18000000 in
private theorem node92 : ClosedState 218 (0x2000000000000000002000000009000400000000000000000000000, 0x4010106100000000000000000000000000) :=
  (branch 140 (branch 112 (branch 81 c21.sound (branch 74 c22.sound (branch 78 c23.sound (branch 75 c24.sound c25.sound)))) (branch 118 c26.sound (branch 120 c27.sound (branch 126 (branch 119 c28.sound (branch 149 c29.sound (branch 139 c30.sound c31.sound))) (branch 130 (branch 125 c32.sound c33.sound) (branch 138 (branch 125 c34.sound c35.sound) c36.sound)))))) node91)

set_option maxHeartbeats 18000000 in
private theorem node93 : ClosedState 218 (0x2000000000000000002000000009000400000000000000000000000, 0x4010006100000000000000000000000000) :=
  (branch 116 (branch 119 c0.sound (branch 129 (branch 130 c1.sound (branch 118 c2.sound c3.sound)) (branch 139 (branch 85 c4.sound c5.sound) (branch 144 (branch 118 c6.sound (branch 142 c7.sound (branch 154 c8.sound c9.sound))) (branch 149 (branch 118 c10.sound c11.sound) (branch 154 (branch 130 c12.sound (branch 133 c13.sound c14.sound)) (branch 159 (branch 130 (branch 107 c15.sound c16.sound) c17.sound) (branch 126 c18.sound (branch 130 c19.sound c20.sound))))))))) node92)

set_option maxHeartbeats 1200000 in
private def c75 : Batch (0x2000000000000000002000200509008000000000000000000000000, 0x4010006100400000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x172791727b10f3b0ad4a92225c73a55724cacc5196611ab94f9372fc7fa3562cb0ad2c91a0eac110620d4ead9a895166ad12a20d579bcd4e62fd1f438067a7c2522cb0cb84cadfe122b30913fa9c389664dcb3488a322a22a83b9bf52a6511a32871106910f61fce223f6341e15962a47eaaa57505672b11a4ac47d075308338a35321fc8897d3abf66aac091a7aa4ee28c4b89754946775c83369e1fe6eab1ce3f837d1d569517260a5d66c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c76 : Batch (0x2000000000000000002000000509008000000000000000000000000, 0x4210006100400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xad2c4558cb0cb5cce562ef18630e562addf1904fcad720bf95b355612ab112a67b35670f04aa349f6585ce732b0b3b1d459b1723e162d71662cd8635c6bd866b3716615646a456230d521556bac66b198d85985f4ed5612a59aac9aa333b49d62d78bc142b43f41ce9f2d55d4e862ab2d16596d0c29e737ed065628c2b532bb08b9d895618734c8ad2329d67acdce2ac5551509d3db5e7e27f5556e6b1914e908a72822cd5a679acdc469ce2a66314e8b1867f0cd235ae8755d0e3611213a894a95113a0e33546cdd7e4d44a80e9d11f438fd39ab506ab13a26ee73a87eab5323f5561941cd221fccaad11625a7f0e68b3788b0573985d569558acc589274a95795858c14adaadaecb8bc2429c6b92e1ae5c9fcdeb11534ad06cf59841d7cbf5d84aac425672a911654a5c28d522a4835c91b6ba348f8831ed522c4a946cad87070b14b9210a7428fd2556210a67a9d5b35558bb1639aa42ab09504ab351b3555d6c9ca9628c51dcd4ed7032ce4950be9d5593915b8da133558b2e32146c313584aac474aa848d555f45c6c3892b4b21224448abfab678912c448ab51b3555a9c2e41f516518a343ac51a5344888da44be11a710e25f5886560cd556cba1854851aa52a23572c345e0e2c41074a9ed2ea921eaf891090c659e9541aac15aab6b84aaa4245564fc87d7d32ad41aec45c19ac51a57c20e3a7f55b2e56ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c77 : Batch (0x2000000000000000002000000109088000000000000000000000000, 0x4010406100400000000000000000000000) :=
  ⟨verifyGroup 9 9 12 0x4189aa644ad719aac6121d4a72cc54d06bb8982c522b309941aec232835d83988dcd686a755bfe3aad18611d56d7c2b7354688cc7686a755837b0c285063a8a151502b38382362aab212909130a13fc56c220c5695d3211948aac29d562f46cd4959522a5cf117db34518ab4752254858a2cab15651e12fb0a97d9396187722cfb2d508b128cab15254420e3291558a92aea6a70ee7da26a98b18bacd3a20ebb106162875dc4c2c6c253d139a85dc4c116fba9c1e724fc9fc9c4feaaadce632ff01fd671722f07a6889ce40eea12eaee5ac34ac14458549dd1a53c837d9761dc66a3a8356855bec5d92e1f6b1459dc82a0d2a20c4a89554b0c22c9558ae440b35661525cacc8ebfc2cc9720b610b361d553b2dc4c3345ca7d16335662cd291670541bee7e15695156ad19a24b438784aae4cd9cace2e0ee59b0c5389f053899dd2ab11131569529b342562e25e2647c4bc4d09b889712e95589133ed1ab91131fe21e269998899234ff0e75da1cb958ab66afd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c78 : Batch (0x2000000000000000002000000189008000000000000000000000000, 0x4010406180400000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x8eab44cacc11d4cb15760954baa466a8e26ff17e618ad59c0c176c5889134442a62215b0908354c465acd056b1653154c88989ac4d0e44d8d48ab5622b42b66e7f17e09123ab62aa31378a8b94553e26aad51a0d1afb17e23f2b04baa45c96ea195a0d86424832fc10aa15fcd44548aa558643d732b5d8bf264b91065d8bb58841ab41dd46b19f89baaa1737db8a3425456df6e2b19ac25f6116b108107787a1562b91062652b4ab0d66fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c79 : Batch (0x200000000000000000200000010900a000000000000000000000000, 0x4010486180400000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x2c96d46b10b1458735589ac7c6bc4e5aa107511aab0992aaec8bb043f8734688d1bcfab110720e93aec862335b24a53e233340caaa9a687523eab2ec3d82d3ab043d8ab0f6bb84ac451ab62a75b2b63f5daa65a950be1c52e54913145949619abfc3693e515355dc154226a58c5d1d5c93515683a0c2ad06ff13e2a50705226838838b827e2a518eae51a226b108b50906bb12e5da0f6f09ca85062ec50a0e6a57d4f95d6c235722ac0ab398e455975068d16699509570a69720e598ab299d5631703aacc59aac4e4da44d099aaed4244cc3a2f07156bb58c152afd040d0e2352e95087468837fa85522555612940c5c0733fa46230309771c1d66cd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c80 : Batch (0x2000000000000000002000000109008000000000000000000000000, 0x4010486182400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x1210f18c95559432f1bb2cd686a708baa90f9596f12a4fd321425115afb4aeab35849392df351072b8e812aa70831c54214ea1254be2f9aa3632cd27e4a94b4fcbe11acd081508449a53a5f658ad27f1911a4748ed2cd232b1d9ad0d4efd10626f354757e0734fa541fa5f8c887afd2d6b88b9ccc184a35422542fd1a915481ed3e40c647d860cfe12870b38484e67ea70a3cfd070947632911178f91b213178cb5d3b05176197a1cd55608522e26a312a14f45cad42bb2862134339aac146755088b02ad3d165b14eab23244e6aa1428ab1fc690a136cd52a53c1594e7746b2dfa1466f142871358993528b19659070ab9fc654eff09ac254251c9ac250e4a441d13b2ce4fa0a714e7d338a70a788e048c9f4aad709ad6c9a1ae7b53c269a47cb4c4e5a13753c253923629e273f8ea345197e4dd9617e59a893744e4e17e50a1c5f86d509f5fa13e7d548fb2a405fa4516e38d8b37dcdc22d4259c4e7e26f391af251255982acb2b3a6a442327da6c262e27c6598cff2324de52d781a740ce87a2ca98cabb4385860f3916183e042ee2683d15fe13e5dd348191f4682ee727d93e05ae49c1c68b379569d4886f11c092279edc67108b378e38c84f9edf62b16627d552a31f3da649f93fc693f5c66a2333f04b8ed0efdaa837acc464decb096bed0f7e8459251ae3a69b6129582ac427de200e66555cac92a759ab31de25d66c58182b556474c55da0c20d534740892fa8c9941b1577137f8719568d20650956b313a7f84caee2623459a2e2e424b381b160ab7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c81 : Batch (0x2000000000000000002100000409008000000000000000000000000, 0x4010106100400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x5ca346a86f58acc23572166a9558235733949d62162b38385392eb901c516b958accab7e933087aacfc8d073b195aab85bbc2b51a05f1ed2ae16498320e7b12a22c953e89570ac5660e74194e8d06aab485b851aa315222e85a1d621ce43ab41ed46c9041caa7b4587b43ac612955d8fd06f45856a34648a8dd65695398ad43c24ef08d25695668bb438ef50e7e8fc2d56bf10b4e8a72751a0ff43ab44a90b22e9502e3fd07431a8083a1bfcc73507966c5c8eb94f84fc24086ff4190b4d4cee11fe25447a5a4428ede45c898483791c21cb34b48ab4418a710679388a71152c9c49c9470b4891713efd03f4680e51a6da1bfcaba3e518ff21c2d2acd5584fa544aacc389e412ae185935544877fbc4212874e8425728b0f6874aafc5192a28c71669170aa1ec8e51bfc3c8ff4ac2d221947fa44489ec569225f15aa343aac28e0e2ae162b4670abce516337f90713afd0878593905f9c90dff5d0ff4588b1fee121cacb24e48ec2c19dc25590effa18539ec4e5fa85a1e3e8d58b2c11b53ac50a64d2126b7b156a8cad1718630d35469554d52155c6e124960e10656956106a92ad1a0a941d3c5c8235628765dcd46bb02ecf73faa85366b5f0ab418aad44f73fc28fa2ed522735f23735023a0d573fa19311e72f17620d573f163212422ad9b35a789f07113a7b19a3656a77f89a9969712e25d861528d5da1c4ae8e568ad92843a444ee144b9124365aae1604194eab66a4429d46146cb2bb554251a25c585968d66ac4109a89644a4e64a0ab53c6c092cb12d7484a3735aaa7408342d56cd4883ba8c28c8da450ab31e623439a44daa7588b3106ab2721628d4966b5526e2ae2e790b38b8a78dcfd3a651762ecff13e1667b53c6e7e1469f909f60ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c82 : Batch (0x2000000000040000002101040009008000000000000000000000000, 0x4010506100400000000000000000000000) :=
  ⟨verifyGroup 6 6 10 0x2ac4d0fb649c60aa101f6e26d82ac4648c992ab414e32682fb38eaa3ec3eafc2dc59a895536a860a8d1424156ec51420f4aa9b45d4bab8de74d58855a849b95536ac60a95 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c83 : Batch (0x2000000000040000002100040009008000000200040000000000000, 0x5010506100400000000000000000000000) :=
  ⟨verifyGroup 8 7 15 0xafa83651df472e6a081459b41536b617b9bb368f631722e53e2e52a3144f91ab93c8b95cc599c75b32d2e14305172415629513ec5218c51561e71358a5453d3e3cd423cca1c4d2b6925616683326b697158b9cac33d6655d6c82b2c3e38c50c151318a44dc60d1ac67313959056587c629c6226e316ec55d8ff6590c32d5a2c56651d2a32446ac54244d4e25c383fe9b312cb412b6496cb43bad5c7f92f4c6b64c6525042c6632951f0e16eb93fc4bf064c69e0ff58a547fa9eb61f0a194931a79173feb625b1d2c1297dac5e62cc505e6b1898cb7fc5444cfa5c8a6caf061ff611ce7dd3e520efbbc768f3f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c84 : Batch (0x2000000000040000002100040009008000000240000000000000000, 0x5010506100400000000040000000000000) :=
  ⟨verifyGroup 7 7 11 0x23446ab43c8922b50e29d1aa1044b255a2cca3146c35c89701aa8e51568975c95c4f83b96d460ee5b4b8a712e53905675f589147f8e361833bcc16c72570ce2b4b75f58a54588c3508e32dc29c284bf8b2b8a78eac57281 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c85 : Batch (0x2000000000040000002100040009008000000200000001000000000, 0x5010506100400000040040000000000000) :=
  ⟨verifyGroup 5 6 6 0xa72844fae48a8ff64ab427d6ec50ab348a12e51a95 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c86 : Batch (0x2000000000040000002100040009008000000200000000000000000, 0x5010506100400000040040001000000000) :=
  ⟨verifyGroup 9 8 16 0x5043269f432837b15a4c6524c498d3eb74b1473e94fa18a1163052894f32ca1bed7222e30b39bba6f5b0ff988ff45e729bd7d47bd94320acb3169751112569622347d5188d041589f54e29ca13143e8539f562ad2c8a3172a1315021868d05988a9ab14ae1c589722e48a628c9568ff30d2b3f18a25c8312b53ac4fa0caa13141f562ad2c8b132cb9315022228d29a3fcb9c1ac52a430812269e3fc79ae54e2c52a29f2b3ed2e3ccff2847fa548e9fe97bd8628c5538b14a95f0fba1d3d2e3fcafcc541bdd44718e75fd5eea60c62ce45068e51e7295162558872054217eb14a806c67316244863568cd5082c4faa709628a840be38c554e45468ab0ab88a347f972b14a99c4a90215aa32897132ca1bed72314e320acb2864a68efbc392f5054722737bd8c526329131a7d6ca093194a8f872864159662d4696162e3314899feb9053cae9f292ef479f856ac4511437d8a320506b91294c5f62dc79ac6578725ea0a8e44e6f7b18a4c6522634fad94714f291e6a125f05c394332cc5a8d2c6292b3f0087dab4c528e285c6628c540846ae4c522dec9887fd7d4f1fe81b292fad94320acb316a34b15a62cfc0e11ab928e5ca54c50c5a0a8e286e33165665e1c1ff4d98965a091da1dd4316863fd024c6521ff2f4c6b650498ca547c393112fc1cac8b9ff5bb1d2c29cb23fd5a2d31da3cfc1f59a39d5a628c54087d966cd11ab908951b148a2ac56a352b510f862d05471e689cac53b2c49686a08b198dd4a093194a8e4a498d3c3fd075bb18ad2632925e98d6eeb4b0fb5c9fea3cfc568a36288d4ad444a32c28783a7cac9b98a7190565e1c5f997630b94a98a44ccbc394124aa0d0cc796331bad5c778ff1c6c395cfc8679 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c87 : Batch (0x2000000000040000002100040009008000000000000000000000000, 0x5010506100400000200000000000000000) :=
  ⟨verifyGroup 9 8 16 0x41b2d870b165b0e250835dd96c382c597931296c7998a3cc5092abf05c9253ec5009ccb99962bf7119777c991332c53e5665e4c32e0b03248c3314cb14f959979317e65c0c4a970e3618ef55cfc7f941083508b14ae1d761254399343504da162950b9589b541818648ff4a8044151a1425ca352abb1c67d8c928f5f13f1d5d85dac47f8a1bfd62cb0b366bec5092ab92d8f32fcfb1424a89447d625f9f64f262a0a8ebb09bc14c3719137d96ef629ecd1378289bc1562cb1720fafe0616256a7c2ce0a40a8482a570e85a88ab18655aa414f05468b32ad2a21c29d0655a345895695368a3913b88ffb9cac64bed0a5b9f83260612a10eb9a2aedcebf1427f85dbfd62cb0ab156c966beec6672262359612a4f8cb21b22c1b349bc160616eef14628cf6c520acba58cf19e58dbd410b1a6a8238cc517e62894e618b4d5045f9c6731e61e74d988c3a08a0bfc8eae687ab21d5c57e9a172f3928f33fe5e50e82474b198d2eea2df4f08558a633726f412825066f472823ecad948adad8c1ca417150a0e535ba3c9c2ad1a0ff66aad2a3fd3e1872f2b74112a58cc46e4c461d6c8bc7d474bb18ad3142360ab119a2344fa14fa2345887b5194e855c844a8d8a450a10b623496284ceb9428a162a0488905408b90c388b351a95a882363b71314ef1de7b04badd6638d872b1deab129a799a678cd82bee7e79 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c88 : Batch (0x2000000000000008002100040009008000000000000000000000000, 0x40000000004010506100400000000000000000000000) :=
  ⟨verifyGroup 7 8 11 0x83296aa88509742a06a31d16e204898e78fadd66c509bb3556738b389afc5c82dc419ed66cd6a992ef23e1869dc4e0ae328a274a714e9f17ec98282cee2cf8982fcf70544d0e51458ca459a26cf5c8b1222cf12a54441c7e56d514faa89d95518a2ea211241a8edec929a29eb1b0895a897d5cd7b257638fe4411a8367c4c508a92350610aa310ea164c159afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c89 : Batch (0x2000000000000000022100040009008000000000000000000000000, 0x40008000004010506100400000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x55ac42554e5b93ec5176254a784ab56c6fb4bc235f653c2556391163176aafe12730539edf62fc51ecafb6a829d1a53df6b1798832edfe25c77a2c5fc5c145a7d95162dd8a55dc6f3899f441862a22f34f931226c295f51525ba931b8c742cd2e13a853cc456e0977db9c2849527d96ff12e12a8d11a296852ba851629f837d850a142da5c4dca7817d94fa5753a2e260978a117a050b51514256ea89d5dc6f358ae444dc6c307d62829d628d8a8b4d1ca8c44b1951af8b127c428e6a1b99312b7452bf51bad345891a234b14b8b1196ad4f85fa3438ac543712c95b1ab15342af917a6d5c98a22263752c739a6e14469297f88b738ab2c6fb64dc4da1075b112106654685d4f68d20ec745548c318630e228d088e0c3d841c0d577b0f65151755dd57e2ea7b0a6d468eab7db552acd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c90 : Batch (0x2000000000000000002100040009008000000000000000000000000, 0x40008020004010506100400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x9788b439150e34590a8111a0728ba6a5572b1097ac5e62a459ac4419ed9ad50a14588b79956c905ca168a0b11067b7d87b0ceb159b35aa21c4688d4588aa2c88a14a59398a9b41068aa6a5562b97993719aa72859385172296b9046ae6968b2aca790e252aad2c9da5572b17993922ccd64dc408758b2dfe6189dd844eec2810a8d3e765d6631d14fa297e0cf9dd3e97112622cc98d3e8a2c2f39489d19efb196772723be7633df67db29318eac5722ac11b7113e4ae643e2ace608db887cda30b6f29b7109fb887cb0aaa47eea6da5895106ab1424abec2cdf65b13b193852c92a85276af93b26229e77852c888a352aa3a895415a6daa96f2de6d9d85069e4a6bea914239c9db552a2841c5aa954289d89dd870b6f3074715643c7d5363a284aa0a2cc58b2f0685a899c8f8cba39411974d23f75278ab3991f23f470b39da6237098d36c23bd414c6ea5ba589f13e4eee25911a27daa95a89e59b03013b11a0adc274bb102b33eb558a2e4b3166ada2c45850972811728d41aee0e2cc9b8d5a0941438438a145b259aab28a2844ad46260953486aa54e74184aed7e08d50b3482a72ff28a23e8709ba7d42cd82ac59717 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c91 : Batch (0x2000000000000000002100001009008000000000000000000000000, 0x4050506100400000000000000000000000) :=
  ⟨verifyGroup 7 8 9 0xe70ef5b9457fc747d889c2ca28a2d7652ff8a8ef1974328aff8eac4839f61feb714e2eca385b862a42c7088d3cbfe6ac500fb4546aed5a1622c5421f55aff7d94f56c142ab85b85de0a72b68a8d121a2851d34d2242a312aa72b4faff0a35d829d1abb41d0ba6b858ad5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c92 : Batch (0x2000000000000000002100420009008000000000000000000000000, 0x4051506100400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x556e37599d3c5bd79a6865ac5ae4cd9b470b98c10bb50a36b73918b3ba68a8ccc326c33b29a8dce59b210b1af8aaced458f8a12c6b0a746bac513058c26c75ba7cd4b188daeb5fa28c2d1c89df4ba90966da40cb39059ac4ca494f38d4e808ea33da9d9b5fa888718aff15f84c94273699da9e9a35c5fa9b6344e9e2a217384d1e4a12347a29291622be48a067351bea74235224264a628b30b3356132505fc26de5ee4e2fe8aa73ed3427566166cf89884d449c8a136d1e4a2df3b15745059a0cce2c4f690d44bb971b98b99ee774753b36c218a1c417d4f476b8b317740aac57d2ac90554aac5222cc4aaac17ea717e898bd02d524a28c7b44522b1bea74234c589a212b136a452a2c45898427613252ea57e4ea73ed345899e0a95fb2445b5459ac64a038a2d62630b1679568d08b19993058bff275f08d1f88dc9ddf2e192a3b99ed4ecdaacfc9c8b9d7e4e2a69e2ec60a9c9cacd9e424a91523ca3453846c250e4fc51e7f096b8ff14f14f61103259fc2421d7f2748a7454848e24e22735b858a9133516ee910674883d9353a71348a71e51acd5587b2a45f88b33cba438c156cf6390ab13ea723934539420ce712855654b34488875f824e915fa54a15583e906cd54a7592073390bf3db044967f0913f5f86d0db3f0a7091c9f46b829d467d4894d171b9cfe128d0b30d71b5339fc94fa1565991d2a00dea37392cfe129d139328855384fd16a76493f0539ee7e7d6bb35635d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c93 : Batch (0x2000000000000000002100020009008000000000000000000000000, 0x4451506100400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x2d33526ac93142873f08dd7dfea7d6e6acd056d052b39889afb3f4acfa0b14e955899f4b0b364a60d414fe9a2c44694f5f865e9f5bb19cc2b6aa2ab63adb366ad51aa27615d9fd8e67250e258506283734a93b262a79812824ef076154d1f322627b2764ed224c52a67c28a3d84bb81ed4ec91ce64e46c3339f93910ecf03da9d524cd7ec9aed159b1117e3cd3e07d53946c50faa10b13e9ff4d6a94710e45d7455d045597e53cab14f89b9ca21cd4f0a7aed071367cd4424e6d514645810a51399af214f841c842837590883849cc44b5d5608b2b99e1cd12a11559f9fe14f8995e8b2143b248486d4e5160e64d6be91155a095b2e35f9ac271a53d272b69f8691ce9f751aa4259e5710bb891b26b09c184acecd729f09ba9b69a24b090da8baeac55a1cf5b14262d8541121b88651fe6db088daa83996614d16cfa682fa44a10da22caaad9aac40ab46cd5420e28b56b54a294fb8991a68ba8e7b8cd6b61ec5395a2452b4daab259b15 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c94 : Batch (0x2000000000000000002100000009008000000000000000000000000, 0x4071506100400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x10653d46bf22a1421633fae93ad70831420adce4beb1aea34ada760a256a128c33832a34f6a70f60ce8d41939123452c86708683a188ad0458cd52b50aad9acb05f3d9152dc20c7b46a9d46234419052131546a8c5047b46a9d76c570bfc196a311624546b114632d62599ecb7b55c228d1104eaac044956968355a8429b4b418b18eacdaa28cb70b741acd9ae18184cd4610e92a85622ac6714655a8448556bf6ab8422c87508971ae43a856222cb7a26b1568a314655a85ab1585bbc2aeaa163a6aad424ec254f74f05593e9b47598d50f61468d2dd074b62853d4256bbc28d5ad78a8adb5441850cbd13628a70a346a7c55ab5af157f8172834fc0c81c76220b72c62aad38c25ca324e494f2ab56b5c5b8d516f134186aa9ca084d0e6d59acbc4ed41708e16ac4d1ac58484e89cc4d1b5d05d9cc8d26e7fa0d4e9f1667fb5428415745ac6bb39898aecdc2ed3f3584b8c2854e29caeac4ab46859b8c122539c5575d16227d4f034eb5e0af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c95 : Batch (0x2000000000000000006000000809008000000000000000000000000, 0x104010106100400000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x2849491356845a859ab129e28d9a55913878a528e89ac5f6f3050bceb2059a8502f3a0a523ec7dbce26d5058bee2a14b51e62a5166cd878a0866d0542b12962622c66a9c4588b66a84838f366ca422489a859a21eab52d0592fd0ad15b4b55a0e2dc71a2e26025cc696a52ac1ed4b073edaaf10a36285f90362c75aa166d5055d760687c744fde63ec40e76ab1f64ed572d6aa54c552c4450516334599ed062167b274b15f887bcd9244456c2c56888c0c2069125b114acc696a525a21d1d52e16d755bb40dad5558b9d1c52aac3154f1d1415594b53bb48796f968c9bba3b11798aaacd33052a2d963c5667b838a107b5fa8c5668e2844ac451d6a85fa24a5139a38a0d8e1e9576aae16e1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c96 : Batch (0x2000000000000000006000420009008000000000000000000000000, 0x104010906100400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x27efd3eac451e36d744c8984b6e6cd388d562c4433579af8d71af539b9632b2d72b64eec35da386518ad731628ea5b98539edc73b3025859a58462acb5554edf139fce41f4839074d6e69b9c5224b55b41d424cc5be0f39062bbe64b9a0e7b20640e6a1c455a84c59c839afe6691b19791833741c146bf64957596b953173679622c5fb3f89d4464850bf52d187646f231b51181bdd6cb196fd18a57ed865235414eb171bf6775da38a1037a2ea2534dab118a0c548b56ba5447e8c548d8ea7611662bb3558b8e6e17338d444a89f53862eef512dea8dcc5594b613dbf45d84a9227b6ab167f09 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c97 : Batch (0x2000000000000000006000020009008000000000000000000000000, 0x104410906100400000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0xc90d51162fab2d75515dbce7f1305187f1ed2ab35286aa0c29cb9b09ec51f0a2bb47b0c2c5ce8e2574785cb42ac59a56b22cc6499f0754c0d9a4fce712d145cea505b52b558b111379a80714a9f5935d27f1353889064aace2950953fe445d88b649f42766a2bab12eca3aacfe51e16915f832a2c4de620ba9959eb1a8a44ac959ae8a8cdd3f9a9c461caede66e4b454ef2b7d768e1e6b122422645aeb3ea22a257563379a9fc15753a292b2b2a6d768f0b5693f13a2acb164841a9daa1895eeb7374fe6a71098dbeba4dd639a83ccac5985521d1651cd5c8a269d192951073d8ab6aa9ea27f04aaacaaa875d4ae8f0b668b926e4fcf6a508e4dd062e628e5b593d9131e54ad562c242de6ac252b15984d768e33cc92135d1929cb345082b35fc8c26bad5389615ec335575305faae135d858e70de2cc9f9f911505cea50bf848aecfc5767e8189b558b1514a4ee7e2b48127c9b93f3da96128986689dc568247caed1eb2a573829cb0ae66a810bb89a524c6b2a56790908b59cec66a3e41e530b13e5694ecf0afcae76095a3a9d3f08bb2cae1250626f3588226b145912a510958912cd1521f53abf13fa888b11f89a1d3a22d135295d227390ab40d441568122685a8cd42ae2a89d059aa11125d66a0e63ba948999a892f644cee87518cd10b50a26511099b8b144cee2273953a95160a12890ecd10f1341ab592fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c98 : Batch (0x2000000000000000006000040009008000000000000000000000000, 0x104030906100400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x3dacc8a8a128e1613a7b82adc22de630dc214ee14191d16628877165a89e562f32a2166b14a8a31893eaeca716e1dc9558acd4ae17888b94a42d63352c21dc6f21c59ac52a5740ce7745aec0a98c6a36112516b352b854212a50d16a7082d44f31d11d79a0ab76285190ec91c2116a120a955dac57f131310812593189dbc52e62226ce9de73778585091341a2d8638421496b1226bda2d662cc598cf9ca2c20506224cf598beaa34b15789ce4a5d06f220eb6bb8b85cbb4c9142768afa943da543c4deed58acca2966c39587b14a67accc381c1c4584eacc4e89d5f89f539f48980da333dc257e21f0937a560a03ba1c9d62c156e43c1be0a9d10f8eae42a4b182a558614745d74831022dca5a888b0a54fec30909fa9517513c8b741c1450c23aa5a1cbca1cd61e15d4593f12a2ce9e7b9da960a0a745ac44fd16a589bc5e6e313b5290927d4221c5093b0710a2542855acd43aac8494a09cc4d4a58d9b5308525a9d4213b42aec4a9174591d4288ba2c1bd429f2980ca717e27cde7b3ec15624152b157570ab98c7c5c8b94f94a27cbf95c1c828894ac82cdc296faa9c7d57031562af8f9dc5dda1465fa8447d9a5086187aac6694229c21d42cd4583c4faa30fe36a850a0f68b1432b0f608d161bc7b3e90e2e75d58e560f68b2ae1e6711645cbf439d52ab108710cfa1730f3c91f1130f558544aa8b1568750a95c2cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c99 : Batch (0x2000000000000000006000001009008000000000000000000000000, 0x104070906100400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x5958b1325a4741dd2aed5895189b5c7182547776b85ae2babb32c988a7a0852a1c59a541bd2a14aed43aa6a22ac12b2b76b8421d76c53cb5e961928eb8c2ed0ed7978324a0ca55b5318a22d722b7770d5a9ce65235422d7653845a94dac570d76270f037ce5da252386734551a2606bacdc3412cb39227610cf1da6a9ed6665cc6962ccad0ada28c596a8c648add465b130a5598a52a2ed315760ad1dacf45acc0c67f598cf20506bbbc86baa2bb17741add2e2e0b354bb42735fb1d2c54eaf1395c1c9cac21c377a894b4885854b39a989c887d75c295658b30574f6b3548a989a55c62ac245c2b113e2ecfa96992227510ab369171562cd45dae158a54089d8576877085dac421d62e15084b56689d4445ec22ac599f6bae14aa95ae11fb9aec14b89a793b22e3bcfec2791c638e268b1ae4f9aa226b329dc27d1e66b8cb41dc34d1131ae1ae7baebcd4a2ec8b176a170cb58b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c100 : Batch (0x2000000000000000006000000009008000000000000000000000000, 0x104071906100400000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x58b34e78490945484cd61e2cc53c2453e120e19aad34faec3c53853a2ca7056284a895958a32b5924ad3f4d4e155c2454820e66cd55c4457450ac5660f69f628a129eab2be2b775a7a9e6b056b8c50c552cd51122266a0c334ad848cd88b245996e2123ea4446f3254d458a4cc5bcf24ee7f0907b9fce4459394bd5f4fd767713a3252b11ae93913e274e3519ac15c6f30669fd5603da1d2ab110e8f8aba1d9a1fc529c28920670a56eaab85846d1752b842ec70ac4839c84f8f2b12168bb86a27d828e11c496891122814e5c245c9ccd48da722ad4a4d51b22f3958b852a45c55962e12c6546369ccd4e30513e0f61ed7e1ece69514aad55855e735b475319a84e4db6395c2dae3844e566cd1e428daec91661063da8d921169d0fe2ec7b6b90f70a5562bf1aea694d9d92d0ff393793e0e165ccc30d062c425562cb19e13acd37acec739a9c160eed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c101 : Batch (0x2000000000000000102000040809008000000000000000000000000, 0x4104010106100400000000000000000000000) :=
  ⟨verifyGroup 7 6 13 0x7198aa50b3528b32de654bae409758ae49695f4b956a588825562b92965de9e0abbad64318f6b1a3ab6a517212eb15996ecd878979475b89bcc296965584bae52f4e63a156a512a3cc7f52ae6222c46f0cb58afe0eed2769c8a7ac94b475070fe51917131161ec6f116a1599570f5296f09d99d670f2b645c4d9ad5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c102 : Batch (0x2000000000000000102020040009008000000000000000000000000, 0x4104010906100400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x15b15babcec56eaf712b25c6c210f6956e82294b88d5abaee863ec32dfe2e76fab9de722af411579cc468a4e54b1ff6f2162cdaa10eb90ae43b2dc2a123efb1421f452e16e14c893d0562bfaa8a51c21aa6f58afcb49719c92daa88fadd8a978ed4c508830cbc38949e28429d932870e493f97326f772ee4dc9596ea7874b93b0ee4196c8e8b329c52e1c92255760cb70cdc52d0d0b5133861d0c8fd5c2e31d8fd2c2cc67c3d4a297952fa4ad5451afc87b2dc2277552ee9da86458ed4421f6f55e860a54b9c71d9d90f56c1865b52c7cbf08fa8d4ac50e152b2e97753c8a2bcc97c2c5065eab8e1bad6c26f775294b4ec54ef6bb9163a43cada862b2bba954eb9296bf70d451614a8905f99daa2872f85d04aba8247e771184d742954e0a970a94b16585182aacdc2991c2875f8fb15b3ede6a512f439feb1043d463ecf56845a74a58e14bb0c3088b10e22ce29d2889719c14e8b2aab4f2b10f33288b116772ee1dd2a1c68b1e6fbbe9952e50c9d995bd9372191dbed44b7d2c93bec2ac3cf2a55c8b92fc439c6c30711fe754a8b7b84505c26f0bf709d4dab11165998632c7f9dc562c3431974b2b8a5dbc32d5b4336a9456de654cf3718d510ee15fa654335 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c103 : Batch (0x2000000000000000102000040009008000000000000000000000000, 0x4124010906100400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x285470b10e878a58891159b9c54d47858bb28d4ad529e9582263aab0cd55ac458889558ab43b860619aab15628f5343b84254f60535f9ed0eb185b2c14d5a30ead2e59a314a52b695ac54203952a6ab914e25d72458a15d8bb9abce1e2c4c312ba7c3ca782e6af2b4bbce222baa525c296b67325e4ad72c308b56897cd44d50887658bf0eeadcd45c51647e532b5cac616e31562cd62196a31964b56232c81a9eb29515d9c9911577522e8acd28ea28b128aa5739450cb5d67ae6222ac9c8cdb7d6ca68bcd8d6fa2d4c6a84e54b2dac8b4dee574729a283639ac9e1635457dab2b256355430f34ac46ba42cb9d0e6a12b530afa9daa3568647e235dc8b34a397b2e34f798afafc5468ea76a84ae771f079a5622295aa19e79c44f211f5cb9c56d66d536d3eba0951e4c9d7ea21eeb74f9add612fb09f294bf768c3142b30f612aa158b2dc229efb678d50cb0b19685a5c679aafb0ed166e14c83ed16b958afc30ee23557e4e6ab5905f8a527d730b51812ae15f9ed662e422d42a50aabfd42b165d2ea65442e35307d9eec6b32b82e6b8d356763c3c7c668975285cafd62132bf7082fd665d72b4d6a8a12e5864a4a5bb4de12eed4fd5c5854da580aaa752d34555da3845cdc25edfea1a6a56a230b7b1ab7594d7e5707 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c104 : Batch (0x2000000000000000102000000409008000000000000000000000000, 0x4104050106100400000000000000000000000) :=
  ⟨verifyGroup 8 7 16 0x155b1c75c30328e54d7d17db1e7d9a2c70997c2c4193515ac912138aaca18c93f95d5366b171861ec3d9c43cc85571b8491d0c984cbc568649fc55c6cadc5d2b217f8cb29aab51c558c287330a7bc8aad9b5312a558a3851e228d9e4860f617d4f3eab6689f10e5dcd65f090975cc741c2795287912755b2d5a192ad2ad3317624e792caad9cd56994ac8616d712a5851b0aad3d565fc44978a5448a55cc745292ab08a7c6ecb218182e57f4717f2f0bfa3c743054a51852d9561a3c8616ef0b9588abcb4f62e6524b63a50c3d895589cc4aae612039a7d7259a5c59884a6546bf1665c870c452a29d9212ac906f51a657f91668295724fa161ed7f1125a5460615b55649035fc769707 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c105 : Batch (0x2000000000000000102000000009008000000000000000000000000, 0x4104050506100400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x5188fa5d32c581851962d5051d32bf51b1616ef1de0f6ef87bcc3245fb54146b95b8b762c0c5b8b15c851cb496add8a4b428f2d4aaadab0b778e3156ef0a34b8e33bc719df5d3cae4738e796b14a58b76289724e62cb5ae2c4c571b35e6163471521e6a9914a9d7c326a70b4ad145289c94f16675a9b352a1de953365ad57dc442871311352932a111350cb5e62845692758b8c61eca1625c71f57adb5c28dce50cf393856a64cf14ab185bec14aad2e408756b2456a66b6d714156972e3798a895fa6c9c5dd7d31b9fadcdcba8791c671a8975add3df735668f30fe47e9a2ec939c66a49ca69f453c7b9a87d0dea5135329ecfe9559885cd422c6dae94fa68a7d8e6ab1127a0a9a50d759ab34939455d6ab135692d24e2ad9a50e8aa6d744894f3894daa94f29b274acd57efb6ac248584bb5dfe2af21085d6643750ff6bb250a4ec398778993c5b9de792864aea217765173516bbfc5694d28d730b528870ef85844aed4d7f8bb44c51889a95770b70cb58a42c95c4c2cd07a685354a5dc1d5b2101bd4a7d59a171d22628ea3778b77f8273594aa943fd5352c4df630e27791ac91fba88993ef32b83cb5aaf1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c106 : Batch (0x200000000000400000200000000900c000000000000000000000000, 0x104104010106100400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x23ae112b14695ade220b365c5490c75c3031469588b898bf0ee5c81954a51ae52eb78891f22c43a8c1de3a3dafdc30b08d5294744e5a07b0e64fd473993a460a26f61048e0e8e7b0a514aad2c35d2c95d4ad14116918dcd428d2a28d3b268c152cb612fb20e42c51b2c43a5abb8a90782882c2427e82505761ed3527c9aaec9d848a6a76a713f2551abb82a95f6ff20604fa345da95732d1225989156895282ad24ebb13b45acd4b157db9c09aa2ea3138784f91a14a4fcd48d95b8cae9594a852b065a265599abec528abced2b2cb3f9696f2df4f087a78288c150a6507899ac4e1244c52854a8e7e53c5bd1b3f89841d642dd1b1395cb622084a86b21af0966cac4c82e4f73f8885ca0c99296b2146ad2cd9afb09fa36822835d8785069e9fa64a57d8a1106252e126a3613138a81dd32b30e647612b722a38e7211a14ec152ca46a8c152ce6ba4a453c8d38d44a515253a7e6afb1519c9374ee9e11641d4446a85c62de71ce51d9f8b30cd46d4438d1aa59ac4e0af31059b81d612837d9ce2cc56bec598a966a5615acd77859cfc54b35f62a48e9f4569768789bcd324ad0b2564ae22ef2127384cc760a10b51cfc5ccec21d338588c7c414a228572425591c71127305438f32724cc14fb135b8519322cd2b1664cd14185f7414ac2484909a89f5aafd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c107 : Batch (0x2000000000004000002000040009008004000000000000000000000, 0x104104010106104400000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0xfb64d14193139aa842568a42d078e842df642e2735c0959474254c21d443a54e345035898e37dcd6e2b1066bed920ab77b25423ec3e99b071732d1f619afb8a867a8c648aca66168b89cfd63391391f70964864967130cf4ca6e39e72b0bee6a41c288c90ecd54244cc2a5a4748e9d4b24acac768cb8ed747191d85833f26fb8490b29e273558d440b19bbcc95c1c1b59258bee123ec5b8971dd6122a595893522b454254313438132a19bbcc87a2a64bbc1dec93a96617c6f079955169950c4c22a837384ca2c896488510a9758bed9b41 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c108 : Batch (0x2000000000004000002000000009008004000000000000000000000, 0x104104050106104400000000000000000000000) :=
  ⟨verifyGroup 9 10 16 0x51657070cb41e060df0b41c21f0721642ee2ef2cdd56242c85b5d7f411032a60e3fc47ddf03a59075fca44ac95b8de629458d35f639c1fdae2569f71bcc46c389bc389d56227f4385822f631ba8bee6a3cc49e821592952ab1968254e6712b2a0aa291a294103cb3637519abedaa39c5ed4f2de0fab15bd1b3771bce3a2830b065d761621eb307f85afe56d728228383166bf9588d81c1ddb091f61f6ffb2858d959204fe2743588c0cfd3ba6844d3b678c164cfeb2fb0ff6bbb4a69daef4a8ff161aebecef0e72c5f71b02968efb9d93b50e27751424eeba51ee22649dd749ddc5162e2fb8d8f329e296bafb1e6ef969b6521e6ff0ff42ede3febafb1132defb7996f51e16ef0cb44dde7fa0610ba9a9451d16e72dec97d99c1ff537d8fb42ddf1b0b7beeba1f75d938f377b040b7bdbbe1611b378e73cd0785132095459d562ef0a30b1b8c4ef62ac63e268ba9c2df73fa083881f697b7d4c769c443c9c23c2cea122fb1ce3ed92bf19e505e713ae8fb15d7da272712244ea70bb8964799c6334a10a6b13a93703f91d622c54b411631dae879883575f7271c6535f70bb89b4148b227efbac82bbcc79d665a47c3251a5893fb8bee9a5cc3fdf76f2de1d4124cab146d747d95d3b66f271434fd537dc2e829584843bbc4cc2ae82c90fe55bfceafb0ff7985bc2dde193430ffa08ff9cdbdf68b1562ad6e7f8b9d05651fe08dc0956c22ee8735c44e72a5ac83ac2c5661775a0e34c588750d465dc648a550cc3810e29745b343356254d4a20c4196c37906a322caa29eb90ce2e52aff46d35f73f087c4de633c45bfc20d9e35d93430fe27ca1d74e7277d9130a526bed0377b064315 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c109 : Batch (0x2000000000004000002000000009008100000000000000000000000, 0x104104010106104404000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x4adc612b71a26f30b785846cdc90cade6ef88845b2c50837b2d1b751c62ed0f1c6b789bcc235c2384a30eab785887a2de6ef13f13f42d76ff08d5d92948516cfa985967f0b049588f34b45da252a8d9cbee2aa514d7d83ce9a758e867bec2c5f74d9a8286a358bbc33c21cca85a8c28cca4891a9758bec5090928d6e4f8a31fe84a8423a65408fb22d1a9758bce2acd043a5dc228c84a1e160a530d2f0b18607b58c25e61861627b46c244bc3dfe5ed5727c88a5e172b6b89fa732b23b0f0a74691f0799ed2f2b52c0c51a568e8a31172b88c2ddeed08785821d2f0310f0b7088eac51121626a4756309157a6c45e72b04e89d2a51b115b8a12c485a1d871f7182557f112cc8a815d172b88bcc2048d14771c7c58cae22b777888a1488b0c29d2ecf11613b11618538a738cd59e8d0ff9a87709a818e867cd6122744388b29a549aa8453824a54ee8d9c80c6778e92a9711625a9536a3622b106f228790514e50e659a9351022745b9e6a31d428958a19fce42ccce21c8141cd52a2232d1964ad3fd089541ce45f84fcee97196a31d46b86261e6530ca25c59a5622cf2a229c9f4085fb9e228d07d13e87858bb6793f08d88ce45be731579ac5f6fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c110 : Batch (0x2000000000004000002000000009008000000000000000000000000, 0x104104010106104504000000000000000000000) :=
  ⟨verifyGroup 8 9 13 0xab958b171bcc7f8b379cd4196e17f903212e379881bcc5b8e155c2dde1c261bfc4265671bcc798a35f851c2d62ef66c545da0e32cbb41dae272a596c2ce369d88b0b14689f8a59cd74fabb89b8de705171468e316246b2d024a8b7d2c28d92087bbcbdc2990b7d2e26cb18623f050b11bca31366b8e6a1df0f2a22cc5885f5fa659a544cb70c4c778ae95dbaa2c7197f3f89c568216261b8433483c142552b29814ea67d83bfd6240c42ec72b1624686562ea31314625485d4d630770b2c5b84f9d4b758844e7ecd79866c4d35053a5454b36273f82b8c354fa02c5c6f389cfd9aef9c844e86719d471a3495095b2d0238d1a257070c3898614bc152b450bfbd858b352b7992b83861a0440b3442cbf46d74618bf46a5627411e69b8b791a2ec82ac712e30e1193a8c1532bf89cd612fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c111 : Batch (0x200000000010000000200000000900c000000000000000000000000, 0x4000104104010106100400000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x42c2ee0ed50d527eef27f2b16e2eca570c7e16216b91213f92151aec13b1faed4ad583cb47995914ebf7d8235c6f3176336821334f56de62fdaafb96c24152837d82a666fb798a36a8e70b377bcc799f61e74f4fddf2b02ede29552c1e5b1109f79823612f37185ba57030a3708a35b93f516570b779038f8bb0f6a30c743135a788d518cd1df4f4ad3229ec4cd466a054af325252a6e7f81bd4aad66b9c2835d29effba8bed3c53c257ed57dc5414a20d3b5da1671c7c5992d14ed55dc1de20774ca9484adde653c26a91212a55993914ab309faea9e6ef326e4deba7f851d6f53cf72927f2d84b55f7051059b856a0c569d444ae5f67392b42c4ae22ef1373a8a3142815c844a8d9b1f5b8a320e4fa54949f4ff6a843c7c970a338e3f0b0bb8fc147d8bb938b320ebb9db542859628576ff0889ed662eccd7db9caea567790512d32a571111144832c4453c151737272196224de0a817dbcd4afd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c112 : Batch (0x2000000000100000002000000009008004000000000000000000000, 0x4000104104010106104400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x295137dcb435de60cbc2a854a28242e8a514898cd969c6bafb6ac247f885bbe422830b25690b5e12ed065c4de24fd4510e2adae4fe8b430b151c4dde4a4d711a6b85daddc713095aadaeed848d729eef818595966bbc450d4e6bbcdfe1aa2c653854845890a1e8b9418b93289104594d62a550cd454c48cfd565bd8149e5239c52ac4a7ca6e21cc85dc4da35cd5a944b8410454a4fc7fdbc89dd51b2990e34418b12c92b5a66a2de1ff4fb8cfe434d1451060aea145cfe420fe3cd162650735a0b34ae95da795f2b33fbdade47d37b8815e9ef30d55fc245d51a135baa369eff458ff09f5c8f36b827d734f7fac46bafcea159a191b1c68b3948450de6b88bdd64b9132839ad059a470cd6a8428ef4594c286527d58822d4329058bcdde2df4f2f7599fd04aa19f0bb88c4aeb2d0ffa198144e7f3929e564adcdef650cc1d3eeb419a84d54a14b35a7bfcf30cd3896f8591304741d351acf90d949a8cd529214f866a670ae37dc549a88766858c5c84c2dda2ba506570901cd0f1f58c2dc632427e8b506862c5db15778cd3249fa5633ca2a6acd8fc2c294cf129a7ac57256422d634166c54648e72854b097d829d72cf1e65466a08b50bfe82a5157a28cb7f8fb678f3217411e23c54a2de2ec7fa2c7fa5ee2a536d965a4dc7fce477d045c9659c87dc2cf3a0cfe2a176fb14365bfc939fe42ca70fe4380e726d9aac477852d144588b52a8b3909c9b51621d07357db2626fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c113 : Batch (0x2000000000100000002000000009008000000000000000000000000, 0x4000104104010106104404000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x871e877a2d42951094452a3fca0995625048589d747d87fbee422543cdf6f12489560913286ff0cf3fa52fbae9f43edfe3fc38576d7118fb08b7dc84be13526b399f8a0926ba6558888bcc6bbfc778384cad77fdf47990b77d352a8d1f61b66a384fb33889bfc36cd421dfe67d485d5739fbee7227ef119efb95cb47d854cac798bf17ea90cacf7dd162209710ea158bbc4590e28c89ce5fe03f20d1aa727258a859efb0fb50844566975b8d74f94514240d042b2fb9c93f12e509b683851461f72b45c8562f38ab3412ee181852a5c9aa1e161094bc2c4fe2a27dfe4561611a9f84cadae4544693944563030a3a191f88c2dde2c428e96bb2c63feea2ed632b2360bfa1cae5a2fe8b0928a08396a5461a5d662954129a5362f336bc452983bb425dc210eb10b114a3ed650ee18b821dc2bb8592b256c314595c2c88888962cd95bcdc61622532b79c5479c45de4ac95859bb45e5da30f4d8bcaea20835dc5c57d4a166b176cade32d0b1175a8a96572903e8ceb14aeca52c95a2e8b095ac85dc7d1a22d4363a2ce60e2348a915223754dd46a50bb13e834691122229a8d4ae725a2962a4e429d2f1166b3c4a62249e1614ea511552aed9e0bf29050ca69e11b294e67f1579ac5f64ec78a9652c61d162f2d4d45b93556e2e2e32d4d5c32b159424295e20d2a57dc468a143519abcc468bb29de222f454542847708d679e67d52d956233c2851a1fea133ac422d4a33c538fb45a3430d1658a84ce50c14cb5766d11a12a8d61a0e6a20ca114e8d2fa5f62a30c4584d40a866a9527e2fa55ea795ae810562a19a8598cb29e165aa570ce626fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c114 : Batch (0x2000000000000000002000000009008000000000000000000000000, 0x104000104104010106100400000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x9c28cb7151ae9416aaecbe1c2bb6b9bc5d9412d851aecbe871fa176a540852c550e4b49cbf56e5d46aade93ce70a891c273afc508234fa4b5290e13982aed6ee31fa1cd763fdc20ff90aedab071fa3fd1d708b32edaa16eb332c739971d14e4451a446e252c438477136f11da8995173bae8a714b091092b9ff754be6af321e222b77e8a0bf44852d418a53850ef17f8438a895c878792d84cec93d14438878783fa9e12425c73579aee261ec3a9ae21d5a2eb2199a8c4f899534ba9ccfe4d55343aeca0859c166a0cb1514796a6b09173115290918305212999095ccd53ef30296eb418a896ae622e71464149693b26b63adc24e62271526b0948896c2488a124245dc46eaa31762b8573fc4d4ad57dd3c3c5465b90f5d8a32a4bb0518ddc2836b9171fa6bd4f2e504fd08765bfcc18bb20c545099da2cae2ec834395921e6af3a797e4b496bf4ff8387f9ab2d09abcd4a295516ac249c939aebf43c5357989f3fdab157d8519ab2d0d57da163cd0b52c54505e6fd11d79a0e28e16e177d0c83903779073f459909226a57d9bc146a57da7daa44cfd0a381bbd6e16615aa545bedce2347ea5e47459cd60ae313584c4c35451e0b39ae814e9fa8c266afb79cdc8190b0f307f5dbfd4a20e7fa26a56acb5e20ef90c743ecb75c885bc4f31de3ce264f1de39df616cb379a554b2d889071354b45d8f6bf6abec27e6a16e17253a951713469f6f3849114845c90b89dd43be1629c859f6a514e42e26e12e878c854d4ae1c89a4232cf31aa73bed1ac103ed13aecd414f1346d15e70930e4ed11216f1abcb62a445071163cdc72f2fc7987d0d2b95b896d041e67f4a8aebcd16f11fe9752c4dfb2b (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node134 : ClosedState 218 (0x2000000000000000002000000009008000000000000000000000000, 0x4010106100400000000000000000000000) :=
  (branch 140 (branch 118 c81.sound (branch 126 (branch 174 (branch 132 c82.sound (branch 69 (branch 54 c83.sound (branch 66 c84.sound (branch 36 c85.sound c86.sound))) c87.sound)) (branch 159 c88.sound (branch 149 c89.sound c90.sound))) (branch 120 c91.sound (branch 125 (branch 130 c92.sound c93.sound) c94.sound)))) (branch 146 (branch 119 c95.sound (branch 125 (branch 130 c96.sound c97.sound) (branch 126 c98.sound (branch 120 c99.sound c100.sound)))) (branch 152 (branch 126 (branch 119 c101.sound (branch 137 c102.sound c103.sound)) (branch 118 c104.sound c105.sound)) (branch 170 (branch 98 c106.sound (branch 86 (branch 126 c107.sound c108.sound) (branch 92 c109.sound c110.sound))) (branch 176 (branch 98 c111.sound (branch 86 c112.sound c113.sound)) c114.sound)))))

set_option maxHeartbeats 1200000 in
private def c115 : Batch (0x2000000000000000002000040809010000000000000000000000000, 0x4010006108400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x44c17e26a114a4444453b13628c52b71929e93c4d5ea704453a7b8995a44d6e57cad226b719a89abe5646479c4c4944887ba2cf626c50873dd8a055a2bdc7bab46692715f3dd14caa78c80f745509e25b89abdf68319a6288cb357e4744a59b1919a2948cb34e72b53889b34c50c5889192b456a8a315ab652c2315ab3d89a9c668b12333b948c544c50c65aa3151314f1940abde627ac51396280f6f154b168aaf142438589ed4e0813ccf6568a766d155f191455f830b1127719afd144ecc63c50f3f53c4df68b044a3a914e83d9e42ea448b528464da10b198ea44a0a2213a898cabd7e09dc5de2a5568514bb190da10f17a0a942fe8a13b451454ebde32af50aac2ac4fac45882853a875f88721e7f55c9d222b458a7c43aad4a087b1a7207b40ca57199cec948c5ac87b25333b8c9c409459a8a3d164a3145be8b25076c968b3d9c9430b1c9cf456e7b2794c5c2968a5158b1123a2843da768a5145764efb117a2dd57e1f6514d6659ec655ecb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c116 : Batch (0x2000000000000000002000000c09010000000000000000000000000, 0x4050006108400000000000000000000000) :=
  ⟨verifyGroup 7 6 11 0x8eac492ab443afc908afc4c589ee1ef310e15ae14b848ac53e4e443ca446f0a25281b8c64244949f43da3a9d40c955e3860625c4babc92a8a2bd3a7b15e9f85b2c58dc207f12abf7087b0953d96141d2daf2527251dee51d4f12ee130c649089913aaf5f859568a0ad34f1ef536bc761629c554b0a36852b65290b8606ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c117 : Batch (0x2000000000000000002000000809010000000000000000000000000, 0x4050406108400000000000000000000000) :=
  ⟨verifyGroup 9 10 15 0x1f6ab1160ab85d754210e538eb55bed2aad16a1655e2dc29c875f8a757bed163ec9710e85a84b775b34838aaa743d919232ad11b98b1516b715556aae0615abf09765abc32d5e7b09d25d5aab85c745b92149462925438c518a8745a9df62b49a8b79eb142baab7593513e175b2e46633d62c842ad6a16e17d56eb156d7568295562ad6a8998c74568b511345ab54e14745b1445ab56e4744a89d5a8d70fee156d2c4a96a56cf557258784f8b50b0dc6763864a09131b844a6e33b9eb155ecb83855cb483907b88196af70cb6c2c516a3156e32c96a55573185bc414e8b4f885a748b578cb121319212caad120ab79b5c839e69521632c55a56833113e41825cda89558a553844aad971d0f15387da75960fa53a7d5212d6ba7c21d3d758eb70aad2b255a87ba74ab0f76091b0a59eac5162c45b8aecc4faf77191d0599ea9556a70459ecfb538e32068b4889157afc7187bb8d6222c85916b15f845885cc52ea513d4890b45d2eeb55a55aa4945de7a11a5727626af22614e5712553a76962a4484a9bde7a5150392a9c53c275e33f28b3710f1f3ce7aaf7da0c7b95b11ae128a7b89f96642a56154e14a4fd4e5153e09f8ccb27d43cf55e0209747b955709ee3aa712b70ade0622646a7428f3946e7aa706d9ea26af79a2c9ea1644d6ee310e20c1f495529ec22d4a236d735a7d522433d252f110e9d09f21e7afb25b0b57b2d8b11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c118 : Batch (0x2000000000000000002000040809400080000000000000000000000, 0x4010006118400000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0x25d8a574eca58419ed1d0c3d86971789a8ca39394a52244cea06b5cd146158a515395ca5d132722be66172a144e7f199d896c4497af71525217297888814be325b95b8c214979d89707d4b9d40fa8389d2c19a814f97b465174bcecd644c57d122741edde1f5b050a750a2848e9e5133b3d85294f0f0655286f5f8231f45c9cd2e6709d3984ea5cfa7515f8981fcf6968345acc43d317a9420c6915c90f4c49896648a2498ae48a08948bd4a509490f988d522b93681ed72a312b508b988bdd52ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c119 : Batch (0x2000000000000000002000000809400080000000000000000000000, 0x4050006118400000000000000000000000) :=
  ⟨verifyGroup 9 7 17 0x23a2749da341ad725163a9771848a9c4e9c61393991c386bb3153a240732ccf63e28c449ae62b955c449692b9f92d1ee9fa468a314b9948bf095cc65a2b3312421b4ea147473dd563ab9559292525dd2e2e452a0d462b5572115a2454a53d2e252a510fa1a5dd62445691a8cc85566d25a4741f52e46542eb1422e48ca72a13aa8e9a818ac2c48656122a9237411524bc867a2e456a745691f59a5c51851a069aa18c892a74519219e9191419fa571d0f221822c9f045a970659959e4af3daaae423b190e13c82caae773da3acc4e8f7528bf9d8bf5987351b1622256ab1461b4b35597c1b55628b6362c4f88352b151632f5f27b47599cc3d81ed434723845d1c76eb8ac0c22444c755662939898a0c4c476273127a29642ab079117a9a38aea2e4a227255084e87910ca68b6295f0a1428ad45a264f2c54eeb8789cabc5594d4b5d731116286eb55ab45788fabcee161a2abcb225a4b69ab0d0c28ea33acc5d6c585bc4a3898d34509171b0970b67b428549d4a545cec4625cbf14f21398a10de8b02cd7d4a730a74693c0f71b07b45cec461174f13a96d1c4c68e164465702690d0a3f39afd5625c539ec538a198ac44b91a2772b08ba3d0d4a14345ab4c7217587b07b4e87b448ce56c56cce652fc1c2a7a5a0d16b307d9098525a9fb86728ea8c0919eb14ca095d7ecb191179e875b2c84afca51a25257dc67b15f959ad42eb8987b22c48525bfacc4b82468e7b5594727b6f2de318f6c54588c9d94648441a851f51d565f07b46d664ac3dedf3b08346d1d1609dc66bebf1538fbdc9e845ace7721559cc62815eea1ed4321a38ab1dbae06f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c120 : Batch (0x2000000000000000002000000809400800000000000000000000000, 0x4010006118480000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x20c3d5c643d66630f5568952529d23a8120d661da70a841c25f2068aa455a17c52deb03182e350a343d44a5ea242f5668f72fc0cfb5685f1f64851d83b8566991223487ac1c819deee2cc7eb8cbe242455c2b327e7ab8e26b14590b1f61f647aa8fba397c18cfa42e2a08b488c5fa2267d1f6e159822b41b19ac1dd0605518b15228b2fa6442e3240c90c2dda4662a40cfb59a05466f1ee8d9324b83391539cad4251ca39654e0a451dea992ee971137b815e1f774ba8422c4a92b50b3487894a3a8b2c88ccc495ca4ceb97e91d23b1315b9891b4cc3deaa771975122fd47444488d1d22fb0262e162bde3a4468f0b5189943c15e6b4c90f4ac1c4b5118394b2bf2d242485322549920f213cc3deb47599ec3f4f6568fb0f636bf7023f458c463a1117b827622718ec2c4a88b5888ca55421ec3da464e8ebf55e2330b25303232818a3d3c93ca456c65f7150b9a63552c8fe81898c75ee081d5523450952ccb5f7110fe22c29d131d2586d12b110734a88b87cc522fd5c8b924f190a13f85941c2c9882254eb988bddc22968314b41e1412aa1a3c5c488a0c7525242a17bc0c1b4be13341268e34f44c46a0f6a14a890dd44a884b3472b87112a1c5422ba514e836d1e3b3153c3deaab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c121 : Batch (0x2000000000000000002000000809404000000000000000000000000, 0x4010006118c80000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x1151155ca7c89a0c948839c841c55f6eb2527e889c55f645489a2a45498c4dfaa10afbee2a8d458fb07e9ec861f67a81f70dbd162be3eeee8b278fd22b5f35c4d06f30f651ca39ee1628f11088bdce61751641cfd509150fb3b222444ea8b4ba7dc629c4e65aa1282fd79abc27d4e2943d4265ea47459bcf244c132a789c5444d07117d895116255066f0fe44c1f747418891127956a2cdea50fba39ec12a7f5290f3ed061faaf2da7de205f359bc2066b37b84878adae47a9d4de8120e2542550244b057205a7d12a8157a7d2eb30fb206f54b91553897122f55487712259817cf28b569bc47ceb37a5c8a8c644c89bc4246823f8b3282ad9ac54defb52842e426f02f9be26f506f7da171508ba2cc6af1eaa746859ce490c0c7da2f111034589749df7154f91503fc4e4ea123a11da79aeee970f113db0c55f6b307720d220de8e2743ba0c8b508592442ca848346abc7ea1611d7b9be2612eb90777ea4622a927a3adf613f1fce49a8fd2370af3476261f68388a9cf6a3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c122 : Batch (0x2000000000000000002000000809400102000000000000000000000, 0x401000611cc80000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x11f1461ef3d4bc0c4b828d165998c2c4b8ad23a56dde062c40da9558ab5f71913da093d949311319cc661611b9ed048f91b9d91f4bca606ed16225e8625c4bcaca094f3064337818506ba0533693775a2d5ab17d82b8ad4bc0c2b4a7dd562fb8c8909e408dba9e4ae11a574f95f47c9ccdd2f039ec544c4fe4b8b30edaa93d48cdc9d835d8c22567472ba7c57e7a1826b0c135a7e6e97818a7d05451472d7d91f13ba5a822b31d8fcf452c428a77d4881751208921974a33291c8e9acfe044d4e731d53806d44e5e824d1229693b8e829a441468289b198d3f317bc445763e215624f49bc553bb090f09558a4f3d035a4432a8e2e8ad86722aa9703dac68a27a6f2be4ef32c24dd621bd3b4f6729f8c8890d68d2549e871aaa440f67a2eb5d5153d0e29e8719bd552251cac8f7a38d53f3b2aa8cc9ca28850791ad5d36ac6ab1d8892d14b328a7aaa444f5522966b2c4da1132d4aa7c2553928f4b45c6425d161fc388da17d2a8b58c3e62fd29629761488a58a92582c69a9510bcc58a7e3212b2d01fcf34158c7422c11dbad1cf3552b92d5084bdd44bd0c3c94120a3b3d59c861e11d7b9ac117219b91c5185921e6d469292a5220912ccf29b95c4dcd6f7069210c4b13dd4f4dd167f29e8ea3e57c596834fbb8b1c7e6e23e6b7ba5e06f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c123 : Batch (0x2000000000000000002000000809400100000000000000000000000, 0x401000611cc82000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x287611ec9ca328991722b4745bf428e8d1227b85bac1ee7ed653e1e631a5c8a91979a34508298d51a222f735a7ce62043e9071f6b29f22a204334aa9f7ea84a3a2a3dd4d20e4719a534f851e32fd79a3516e30b53ac8aa44e6075964cea522a38dfa7d14d6693b7d8f575a351628451e324ad198ab349c93950a1e222334afc662a337dbac4680209959a6750c4dea19a8d08b3888ce0d9a89a85fae33d8fd0d6235422329711aaf7e860a1454a3497879137d9ec1b5614692b4544e51b137e88d7d88cbf50f10a4550f02afd3ea85628b79a9c1fa53a2c4ec96065819ac7d98cbc92cf20671e4da5745a5de610a8b0b67d86745a5410b0f258ce973789081ce5af53f52a0ca41e1ea145847e1e4b19a7d99d2e6f0a70de3f55e1ac1d8328ec96672ba851647c2d88ebb4970322a5d52f1174b8cbf44edfa4fe2afb4bbcd02067379fc41c798787919ca779a2d4a2be8b0753fa543f54e2a4a7458fd0cf474abec335ea0a9a6bcdfa3cc4090a1842699cfab10ca40de6cd458769d48782dbccb26f2b63d68e2630f8399d2aa13d84f6827d9e407fa0bd4fb1acf21ea839cc19c4d52867034ea7f1ea7eabd42464277610bc447d8fb8cc556a8101d4f67f222fb3c81ecf2f507f3dbf542951fa46441e76f526e8bc46823ee2a974facc7b9198191d23a8aa2281428771e6814486f1dc8b10a1ac1fa6f59a148194e8b79a041dd2a3d477488cd22a8c91954bf503799ed423cc81ac6206a12078b4cc974b09f81bac4891513f8cb84df0b4b8f71ee9f1459a8f6a712d8894f29c899e453dd496ce496ca5110818a8853d89cc55e6fdb082043ce15faf327e3241027cbae15e7197e94153ca08976694fac87b53eeb618accdf6a3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c124 : Batch (0x2000000000000000002000000809400000000000000000000000000, 0x401000611cd80000000000000000000000) :=
  ⟨verifyGroup 9 11 16 0x1171525c458991ec9779a840ce854583890a43ceb7aa5c3e81f5fae34f8b2a13da9c838fb15b0b51ad4142a73d87b7aa1620e22a41cc0e7e32a17ea7dc65042fc84a1a4ea122e1298bbd542fd79abc0f731838838ad7da2c09520d4f397d89ea0e0e7b8c8505432516a2c52f3d0b59e846e4aa19bc0c8c850c6e63077681436327e6f030a1408b1a5d62284a69bc50bce8225c509ee32fb8a81029589ce4549394acf4938a75089f252a18389d99e1f3108b474de1bc56d52a10a153a0cf627a7913950ced3f197e8a789725a9510f8995579a84cb211064b8add2c215273595b2b65bd7f2b92d272dbcd43410459fc0f28b569bd423f42dc3d2eb10971fa0b6891aa86768da7c4a8a743d0617c44de65053114f13ad975252799d9045393b29e1e25547798bed545d61f4f045c4e7213b138794446e4ef3338e4224a217c7f4a8951e68b32aa40f36912b4d8c9258794f2b727899314a60e47509edeab321644dea38e22454264799ee26f55081bcaf24a9096457a7dda121a39414644b2c890bdd3f037aa85564541069ccf6be20deaeb24e285d612790a8490a3e20506eb899117b8954ac4f67227213fbacacb33d7588908989bad0711107157d9ecaf8939ee3208b40dec57627157d9214541ed2a9a820cfb3d90bd61ef30b17d9ee3dc7b9eb2126aad4e4550722a4f5f6f304fa548dbb60eaf0ab41c254f6fb8887b25c93962fb0894b87b4a838a54b13ecf4419120f73d39858bec38cf4fa9d8cb842667a0f76127c678c93d23f194b89f0fa242734fa860e0539acfa9687d3da86264c40cab14b89e9353227a993cc8425d17988588a70aa4d4ccf6427d87bd566c1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c125 : Batch (0x2000000000000000002000000819004000000000000000000000000, 0x4010006518400000000000000000000000) :=
  ⟨verifyGroup 9 8 18 0x2be2b443a9d1a1468d505ee1975b83cf429c4e54e8719615a65a8d1b079eca44b94a11b3d518b37d8518a3568654ac9588fa1ee27713f47d0e5957d86172d16643d0620eb3378a741cf641cae889c3dd6a71071da8d0e1475d1170f5bc945194a21ef1a984beb6d74ac95846c4de62df4f4fc3bb5cb7d1df7550a288bcca054b252165a85ba745ca942e54b8536cc65a2bc53994578ca272b25d206b7043b5cca25b554ba9479881d1e8a4b6e230a910bea8c4e35d0e7b236f3ad92d516c227295aca347985396a952b62451771438f35b8f715e32e727b94f51c53b5cc2a45f68725a21d165392d51bcd1a1f614656cb2fb6b8cc3dc862bd1b2b646d4a8d79e14f77723e2646598c2456681adc5154e2dd66107a59ed4659b88b31f6d715f254ad4c5397e23606116fb43cbe7b1116e658a311708b4a94e51dde7a8d43de62ef393cc4b9ec4ad420cb9e9ed2ea51725188b14f9588b329ed4e8d0eb9b841a5e7a4be56b781820516a1083a187b21c4950f4765abc2e4b2a3139518cb15e2bd9651a1e869785c541d6a72cd2e0de770deb35a95344c1bd670716a51c2d7e1470715353c0c32e0e819bc28c516e35f88bcc20f2b539073ccc62bb213c843de6a728e277920e2e61629c81889cfe1622b3d79dc62232d03083a5e8b0b90d551a28c45c3c2fd6628e26f70839891f1ee4e9733d4b89720c42a8d6b035bc7406f8ea4252acc488795187b242a5129a0a1d2e146ad10e4cd218babd1acb83852b2e1e22c9c88b8a88d94a9c3784ba3a9d4c8990f629516f12962e516975bacc9a8455e687142b75c844cb45764211b5b96ce5e2a3898b323aa323e28e6e6f1427b1421466b9ed2ea514e28cb50b4ca4f6a73ea345984be7a974594b51ade06f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c126 : Batch (0x2000000000000000002000000819040000000000000000000000000, 0x401000651c400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x17157617310b3081acd4b5550ca48397e42c46e0eb352846e82a158c947b88b5888d1ee81add12283551e6486aa991ee4f45ad0606b756c7428cb30b31666f5acf6064e441d0c2fe5747129a2a722bc578a343a068f2585c5453850a3657142519cd7e0a13d8509ee16cb08b13a7ba2bed5e15e8b244838a781ca44294e0f2b34b99428d9628d160a137a2c45a5d669d58822df6bf15f7dabc75856916a1658bf398cb291075688b196a157c6c3492e20e2b4c6a3588225969557a750e0ad14f2b41c0d6f19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c127 : Batch (0x2000000000000000002000000819020000000000000000000000000, 0x401000655c400000000000000000000000) :=
  ⟨verifyGroup 9 6 13 0x4ba357217297106ab9e828d0eb90b955cac588ab51d5f2585a94133aad7c55d75f62675d858b112b0f1462cec628d0f077890311a4b89cd8cfe2e68f07206ab2822ae420a358d043028db9c849b0b8eab4578af28ca2a3371438556e3192a7299985c50e9715a5788151a3672284b38d8ad20ea116294acc295722cc45ab4de2e457e52ad43a5c3789d598a1368ad11d4ed1c7615c47e524c68e87b7aae061eca14845c85ca050ea315e2b53a21d2f5ca5c5082b52e8d2e2875cafc8193126297242d7a7915083a187f22b8592dd4aec868eab85bb42b51a598ad304295727b15a2b572874b91546c8a8ad8ddf45dd2e15a87a397d561e43c9bcaf2421bd62b3182788f62b47b528af1722b65298d050e9705f1ed525685fe368b589212e448ac4aaab50ebf27a206aa0b12b6ea13354afc5d6b6af3d8528a532c850f5594845afd552722e67a7b8ea360e0f68b242988b93da5c2626f2627fa39314b89721456cdeb16baae1ef5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c128 : Batch (0x2000000000000000002000000819000000000000000000000000000, 0x401000657c400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x12f1113b03222af14a7b85bc7606b30b58a9eea59f6a31e68584bc2d5a3dc2aa814b888bdd1b1d11d7989512b2b46617155a93d276f71314ba96294a17bc2ddaab2321124a845a34955cc45e62330b7587988b7aae56e0970b92770343d2ef514a276574bbb5e67b10f3d88ca05ea46656759f6832067d90f40d1509779bd4f6455623b40ede6b9439033d56e8b5388110298a86ed0c6504ca117032b84c936b2a5040bd52eb511943dea9d14e1db0310a5392129d4af58788d2944867a87bd4a1943439119ebb5e6b91f65391f12585d0dda21d2125a25e430f7aab5561123e881a5af54ea5c194418cd3b7aad43b4f54bac44b93ab71197a84ea0d6a40d5aab59b042c74d267557d80e7637da1c535f6ab4a83ad0e27ef755bec4ad570bae82656707146122593dd570b8e8b3147131670708d51c2c43a4a21e32fb5a87b1822e63aab132235471311a59c1c1427b468469fc4a8a92fa0c5688d4188da3a1c9f892d055ef755c2dda0c250ca4b90568ad58ca6260f71b1165684a9fc7b8dac60eb3065484a688b96a852508b0ae95a3d0c4c859508509b52b3187aadeabf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c129 : Batch (0x2000000000000000002000000c09020000000000000000000000000, 0x4010016518400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x125948b9748a126f394f9454e56213eaf2831d2c72755825a959da945297e2ad633112a25443abd1a10e97528afcc45167a8d4f93747ca50af4fa5556b9888ad05ca1d5e8d056a5572bf1724dd2e2e42755e5553d5ca34a7a6e9733a7c2c53a52c5c95f272893b2bede52c2550f275faae322e495a7aa513713f3d5cc445893d5c93d57ce415e8715e8b58cec9ca324a67b278bbf417f4f98816faaaadeb4f8a8a1131a7aae368f8a7cf42e68223ab99ee5c52ec71f28a8e91d98874d4e3f774b84c5426f0b511ab93faacb992b242a13ea7c98962172232853e6712158840ad54a4f4a14f89d14b98a2a3d6436f55a1e8e23612eb312f1546ec64b1113a8ad1ea504a7c44eab946915265429f23625d4a011a34ae7f25d72ab9bc0c2466213b31c2969057b3652f5409314452a2d44596a6f12d4388d49e222b4a194abc4a8b922c336528d3788315a5743a5c0de615c87a9bd6a2b47d46a8d4a12a12afd444fa8d28424502a32cc8195e4650ebf5884b5ea2bccd4e98709598a1d729713d444fa0951f70a46481b8abc8cab6aa8d2624c64a33466e15178ca853f0710a2bc40a8d0e1721727b1a95341a842e4e9508af15e9d4b851d1c2e46e23719454f34fb88b924a53e3b41467067511946892abd1b2628c9198aae49a20c589195ccc499a365cd3cf2874f8970b94b9bc6095e24b418a897889110434f96a4bd07067505ac453a4457241c5cd3c92896c46ab45c1837a8c20d5ea122290a5e9a875291d057988146b552cc6229d10e4fc6d3247481943518c174ce48ecb44d531aa93112198e1d2e4849a9313694441d0daf4f0fe1fcaf5f8c124aaf0e998a3250e2ab9438876bd1d570b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c130 : Batch (0x2000000000000000002000000c09000800000000000000000000000, 0x4010016538400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xb913a22aad5ca1c4593a43c98a75eab314b2f8512859a15af54394b3d43da3b13226334df0b5183de527b107988549ec8997ca39a652f5041dea753dabd669902868a8ebf40a1a09d64a11a4ea263b0b5789fc54a28653895256bf49bc0c5691946982f714e42c818f7579cc50e3a9488589265889fd1a454579cc7e9ed2b530755180e6513ca9c1c552754586d1fc8ca8a4463afd26f03232f746842e571107b859197b9d445ab52a355c89b8ad4de824de424f5258ec0c4a8955088d2850e5393d2b74390c3deaab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c131 : Batch (0x2000000000000000002000000c09000000000000000000000000000, 0x4010016538c00000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x5aacc5889ea5c2c486879d873063a3a7c0959f95e82873aaac28d4b1328616e8e2870f28698c6e9e25d43035a73639589798c4412eb554c64448879bd4f4bc74860918ad0c57bdce70b1665189ccf53e14eaf12b8aa5d624e44aac49ccf556f30a13f4948fd79a16a3578a312a79abc0839cc96895a9030fe1e667459bc4a60e092e2652613f8a72063b262a2883a169e7999c727b50acd4a12aa31e6af1ae19caf45842d029525d46b921e2064960f4514212efd8cae48ca7696184819ea810851a9154643a41c98c5c87bcc72a18dacd3e1137eabc5c8b97e84c572a153a2c3cd215088ca853a10b32a0445a8572a306542921275ea2748a8fdaa915a0a044ea2d720da8dc5432c948dc844f9253f4f579cc44293f1950acd62cd28288850a7c9d9064b92b2429d883dbe623950a944093e27e562072f09741821e7a949eaa53cc3c909293d61e53c27d0eb981a84f62844bac44f49edccf20c6794b894c3c98c0d42a545bcd4e2743d50a91107222f38990745414f1b81cc487c85ea9920e445ee40c2056b115c90f0e650c6dea9f59903216af10311a5594852cf408d9ebceaa6588ae445521020ce6a5a0a1e060cbcd6832527b2187bd48190b5790f2171527a14f79d54cb115c810f41929654f6430f08787a2a21e43037a89429ea781a7613d8893d29f8781a9d7229ea714124b9753c3dea3b242244244a1419fc9092193a1dea2433115a24331a3a1e174322213dadc85ea2bcb985cb41459eae6224f55b7a82467ab97bc5d56c1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c132 : Batch (0x2000000000000000002000002809004000000000000000000000000, 0x4010416518400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x57cb726495ca4a3c3c27a8d49e8229c2834f89ca532183551476152bec8e91b98852a9c3d94a5b9153ea36521524ea8c8a942a71022bd42a508ba08e30a32d28b46ca65a4fe72b789852a2c5388dcf54a4facc418a0a3516b787bd422ca55981735d94a2d6e2528b418992c2a514b137d93721ea516e14b153dca542fd1ae4a9525991328e87a0c274f68d53851cf4a792daa91b0afc2cb67a7b12d25b771521dc367b7da0c4ee7a4f52a0873d9172d898870619e88dcf6767b1779e85ccf4fa8b53839c542270b2d51a354a13251ad44c9464b489a1c11d4aa34588b27243a7453d16a70b2a335a356e21c6bbec6b94b43840ae5662644151ad4a58a314e51a2c438a335cc66b9ea353f11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c133 : Batch (0x2000000000000000002000002809000000000000000000000000000, 0x401041651c400000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x9747c4b88128d3e29e6b1029ed6556b513da7a564ac8fcfc8dcf451859cf53e13fb0cac46afa2546d2fcf556b58885293f10e2245e7556a8c28ec229b110e614eb3215a84a4e67556aadf7151326b89f4a8a0aac59b5c43c3c58bec5582e53eb3166ab9ec444f6268189ea26a74fc5de87277d8b0ae65235c908419eae622a5113908b1227219e8b517249d3e0a1c9c93e3d064fd172152935f629cd781ab62a163412c62ae373126e4de8226e98d654a3e855cdd5a2965acee7b2113e29a97282ab58c6416ab1909212966a0aea2d3f4552eb116a56e2a99a0c4c2c682127528fb3d9088b0f71b9885ca2d6e06534895a0a64459218d8e32452eb159858d042b6832d1622c53a29d4b310a54b6862c458a4eb52967b2155c3deac1053e7b1ba092b94a1e12e22ec2b90f6528a10f6518a3097a0a7385b0ae562af09758acdf62cc5189d99c4f90a4a4fed759ac48aa42b50b151828e52d75ba3422c7b57838a5c3da845c8971ed42a309d2b9273381d517214bacd6222c9095b47e52b3021517215888ad551ab95bc4c0979884bcc482b159c3dea1c46b09758ae445539408949c731528ad0b29f3ec3c81b9b50a15a3b22e6745a849d88bca4f213d89a2a5745a5d62b30b9588b1a0845a6451c535cac4589c741045d1e57298a8a395d14e568b8babc20491102b14b84888b4bca55a03c9ad629728c11742ac4d61626b4a51a8b5caddfacd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c134 : Batch (0x2000000000000000002000000809000000000000000000000000000, 0x4012416518400000000000000000000000) :=
  ⟨verifyGroup 9 10 14 0x32daf4d19621455afd5b1d3c4658cb17e4c54543d97255ac4460829a7c5ca8d962fc55855b5cda156d74ab2d6a53c4b90c55b042e50e0de9555afc51e9e8e85096ca092243aadaecb56807943a85969f12e21c43ae443d1d96af15e142b9a392ea366c5427f29908bf13a116eb52b144e862a0d4acd9287b0e6ad13f459434bb142873f45afc08353c7ebf6685923498afd8aa3075a2d7eab8e89fa5c8fa26af28689a62a3147b2a62097438a545d0d5aeb7885c86b39b3450d8aa325ee30475f81c5e248bad8a31462dc48a1f446947b8823a367ebf1035689727d72cd09f07978bae8628e26c590a2c3d8a55588315640c910de9920648eb516ad5f8eb44c4894f3ad432911371850c954375a958a51c8720650d474594346ce6eb669b46b91921d7e1411f572c15283a6576307b5087348bac50d139f8a0c75aba7b8d8a4ac28f6128e8ba18a592bac245d206b5fd0d72a366a062a1d67b28c28e0685c7481875c0c4fa06d75ab040409d4e61ae16eb5a889aa44ac6b71956b911944d52514410a92c9228d06b4bac5728507d8988d5c91d2c887116b954a75fabf09717e6311a7b1188909f46ae44b88346a94e61e28b1648ebdca5c0c4b6628988ec4cb2476430b5182dcec264d620c9ea3f3943a5c21d3abf1224c8afcecd627c488973e906a53dbdca9899242789ce8e2571528298c769f0b718972fc89a7a8e88ea457ef7081244aaae52e23a915fbf49e93d89841a95fa2e61ef159b1622b7 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node155 : ClosedState 218 (0x2000000000000000002000000809000000000000000000000000000, 0x4010006118400000000000000000000000) :=
  (branch 106 (branch 91 (branch 126 c118.sound c119.sound) (branch 95 c120.sound (branch 98 c121.sound (branch 92 (branch 85 c122.sound c123.sound) c124.sound)))) (branch 112 (branch 98 c125.sound (branch 102 c126.sound (branch 101 c127.sound c128.sound))) (branch 118 (branch 101 c129.sound (branch 95 c130.sound c131.sound)) (branch 121 (branch 98 c132.sound c133.sound) c134.sound))))

set_option maxHeartbeats 1200000 in
private def c135 : Batch (0x2000000000200000002000240009020000040000000000000000000, 0x4010806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x888c3839acae9f1194dc4192d3e0f241b3d667706b58844506490463ed06795c90b5f81b4971f5585888f9b5726b61a1c17e835586b0754195c358b17f9dd3e1ec3597c6290f2b4faff5390c20a8367841c6b1d83b5ca1d8626e2b6a26b0769ad728d20d3e11941d86875f87f90c628468fcd6232c933cbe2318a5f8cf598c52fc860f18a5f91a6353a2caf8fb10e4c4eb1fa38ab2ce6e166cf166e1838cf0be4466e27e0e5709f839dc5c87e4c55a871589f23e4466e2fe0e5711a5f9dc2acf63e8ab2fa9c8657c415f614f938fd1c88a0a59cdc678b370c1c9257c21e3f4720a559ff3715a598b121d3f079c9474942ae4b0b1c24dcae1ec568ac989552b3619a9b50f1f16229d925fc1c94894c7d622fc4fac4ef05ab8e91316193170c7c2fea707157050a0c96162835383870cd5318f91f41c4f9dc8fa9c860ab259742c64a7706356a1c57750b9928ab82870a04958f9252560f991256189519e7721d72205c220e632fc5f9dc40a1c562acbf13e771fea7218b311a9f20f3115659b84ff23ec318d44f2156571921387d21a9ca78c3abafe1e1c34f061aa40ed56871c2a7a3c7c2fea64c45f97c4f9c287c2c1e967f07f70874d55fe09f3feab373584f63eab30d0e57ca7b063074f45d1c1fd562c5ff372ee5fe7a30d7f070b353859a9d160ea712353e0c359ca45fe0f4f1567f8e1c2a6b37358ab30d7e0e1559874717e61c1d0e0115fac8be27e6e20455ac64a30c2ccf630d0e6527a8d17e834587e8a29ee926e3fe322fd062eebf83e144de4a4de3f35232294c392a0441dda29c8770855ac5fe95a88ab13f0715a59a9ca7afe1e67 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c136 : Batch (0x2000000000001000002000240009020000040000000000000000000, 0x200000000004010806108400000000000000000000000) :=
  ⟨verifyGroup 7 7 13 0x1471da28f07162c927cb361d849b9552cc879069f98dbc4adfe256c39289bbfe535f2167d895d163e162ff47633710abe6e3e166a103cac542b992cd46294f528b3708b17f8a524ab11575918a929718cd2d868109712e9f438b1067175722ac4d1565556a1dc24ac89163197f90f17e22d9e750d69f0b92acf68707b219611c3071c31f2ba5d8695 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c137 : Batch (0x2000000040000000002000240009020000040000000000000000000, 0x201000000004010806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x30c6195447e2e30c4b8399c948ad9ed7c4c4aa1c331aa9051eab7935b2888d06c397539411c33d83d3c56887458ad5387b18333a1d5621cf525221d430761d1c8b9552f9412535f20f4f9284a60f5f11941ecb4f0b988a0a41d63474587c42c83d7c2e496618bbd4c94e0d0f4720a748c35fd3cce47c88b0c41c9edcd875f18b1d30bb8935b293daf9052fec34f21a5c556824c69a20e98d3425b161f2a8aac1c556824c69a10f070f9b4556824c69a791588d2aa83a1c29dc383192aa8e1c189f13e8725e2cce4d48fc5c94c1ea627b17af854c1c586fe2ab7fc9cc68e3847084f9ac3a6b27b4b8a2961989d50f7719298856d5457072225fd9398d1e9f33129af9fe5649594730e973ab0c988c3409474aa1e3e2b5172ab772325de62878388cb248ca7cbe941b0898e2cb2d16ee9711d4143160a0fbb8f53872ea70acb866307a7d2c8ea52283718c843aac55992bfd39412637f17e5046bb7d3c1fc64a2cae0867f0755f97d2ec30eeff23e504ffb98879fc4666230e83453fe9fa726217dc22adfe0be970d651d170719f1961d346a256a2895d1547cdcc41fedea388ca7dff7305cedf25a0933079b7d06324cd7328aac941c8d2e634f1193852a4c49f1253fb0c45bfd53792e861b84619722e50687166538c34b8ab30d2a30c4fae50f4b054a85864a58b050c9438775988755895167194c53eb13d898931b988ccc69f4508ed3dea53e3f5908314e7f8f9058cd8451662566e6262c30c398b869e7692b2b331bc974538549d52e4a4166b170cc60e30cb11f5ea1dd798c9ece357 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c138 : Batch (0x2001000000000000002000240009020000040000000000000000000, 0x40201000000004010806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x11db2ddc2e397c5971586ef5326f5f3064c64a2329f1c25cd5441d5543d1c622329f11a5c94f5503aa050f473064c64a1f2a82fcee6526a3ed3e15307aa8aaa1e8e491194f907aa82850287a39e45627c54d54aad1c2adda2c67a3842fe9f7d29f77ace8c4f94f8793718707aae2c4f8ab70e0ccf6f047ee377a983a50f712233741e9e47555af8b08877714e1727bc196141cfe490c38c9d429c838c8b97da2e8e1aca397c679665395c589375f98ca9919a785f14e4658657a3e5c948ff9b97110e919ed7c359472f88d2b8b126ebf3195308ed96334f0be0ccaf47cb9291ff372e33daf924a995fc195f9492b20e7a21ca71072bb0e8e3129e16287619830af474f8b8d7d7360d7e17c3587511a9f4595c459662c4ff4f9dc5882fa055657d7e53d074fa1c922b0b929c5cd16c3a3820d3e5f95c3253e77af94117f1917f610bf4588d4fd7c7497f55a790c33630ccb770b9b08ab43e0e8e187475c419319a091988d94619d361a78b12fc29f8fb2977b8a1ea64a447633112fb4d2aa186ab2e6b9a3d86be6700989189aaa7cc4c7415365183a3d84b08b322d7e323249ec45057d8bccf4a9afe0e8b14fb9c943e384b29658cc44b297dafd34599114d5722634f072595089992c5995ceb610c38c9ea2f867ae47ab0c30e8e2c319a7e5c9493d8cd7d161f2aa5554d4446641459ba4ea324afa0ec35084c2e4bbb0e8e20ec3af8e92fe9e430b95cc8c905b08b9acdde8e5c45f8e15ca1c5ce0ec3a993717261c1ebe3a461afe9e494bd14548d64653e33c6795d6614554b2464e0d7e2669bc660a163194a48c9db317484960e3263f6128e504a3cc5877308fb866a386628ed3eb357 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c139 : Batch (0x2000000000000000002000240009020000040000000000000000000, 0x1000040201000000004010806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x17f141b2ddc23e87c589bd6561bbd4ca3a6f5f042cce10f330ab25a166720e7f1588724ddea62cb3753483d56be4c47da2e8e54c8c95524d7cafc9482a0e57e6a235628b0f89baca2ef65b0d1c83d4c829d35f4b8bbaca414b9d96c3472c25c7165847fcdf075f0ce20b593fe6e83d4f1b392be5f451f07712636f8f85cb3c172f59c85fdbe62878389890f9a935b8dbc4c4ff185aaa8243e6b6fbbe9441d31b0e369f4b26a4c69a4c68e4dca69599adce820cf989fe9f28e43a9c9ad7c9aa830bd294d26b65263472824d4c1d06ca4668e166e9161c1907a9d652e492164dd31a6a8e5cd83a090c8ca6242c92d96824c66a4fc68ad28c98c7d2b26a4f53529f5726aa0c96ca4f6c39714f9e8ff95d7e9621c46ac4b91fe2b4a23fd1a13d069f11f4398aa716213e8920d5aab13dac87fd5d53b889ac7c83b0c83bd6c226af524b1d2aeffb2e5c47e8e2c31f496af0b2561731927affbf8873b82b3615e67ac383d7e7387 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c140 : Batch (0x2000000000000000002000240009020000000200000000000000000, 0x4010806108400040000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x294fab30ee53a1caf8f507554c6563bf8970852ca860ec31427a9572b5c20e19eab50e1233d1395d6c24e42cec6919ec1c5fca9a3cad869b99424aed33d663d49ad3d0e28488939a3aa49aa72b119243939678599accfa884ad9aa92c68f45147cdac628450ac43da9620ecdb1aa6c32961a043d89f14747438b11f6a309ea94ad43a5dc214a5f083a350e9f10e976793920f3124a2fe0f0f107a3cac17f450d7394694a51d2e019ac60f475099c5880d66732a355251883bb5429104696ce20184f2578385cfa09ad3dea8d35a7d86b91313c9390ada0d551a2b41b450ab4d60a8d7e6e6b33d4653d37137a2a9f9753ac44a55255e2ec38c89f43c54e6e0d62e446a14f94f27c43a354eb12328bb0dd2ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c141 : Batch (0x2000000000200000002000240009020000000001000000000000000, 0x4010806108400040200000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2ac5585895dfe9f20e1acd209a629ec1ea714e285661d2ff4f8e1314b94a8dc4a81a556954189f23ea124a416335f034a5556a3a0eba1dc269061d11a5993e590e150972810d295a889491fa6d1c598a194c1e1e6713e0d60c6b93ea7cae284529b483a7d0e27c12a6f55818d727d4f95c17cd611ab13da9c86224a3831d4da12ba7c2b5fe951724f430e7b474dd5626f197f9b42ad06448b920b354f89f135aa97766c4f8e64aa1408ff4ad4453d4e4151f9b9371295d63f6127b4fa3d7427d4e2ad29a3c3ccecd06f4f89f2ccee2fcc304d4c2cc4466d8faad0e166e114eab18a29e32ff09f3b90eb91b88fd1c4f653072322ae22232c32082f4dd0609f76ae425ab28183d44888ff8c84b18c824451924b0b1621c556633691f51d075d1314f68e14b298388fd1c6165307cc88cb0c319049ba0c13eed5c89bc950307a89111ff190963190488a32496162aca7319b48fa8e83ae8b324a11ab90d60b8c31daaf2e29c38aacc66d8a8c44946194f5ce5c7f98e2a4945c95663ae8ab51d062945ce642557351838dc55852ca60e2ac2965307cc9192331115a9ba0c33d7229492a7d0307a889ba7ca3a1c2ae6e838a820e3f3713e3251f55d1eba2b33a443fc5c888a6ab936aad1a2cc204c6a70c36691140aad2215a20c8766aacb150861acca74a9371ea2849b9ac8366aac2c62a74bfc21d620ef3546887262ed444fa2544466e4c60e3533ae53e7f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c142 : Batch (0x2000000000000000002000240009020000000001000000000000000, 0x200000000004010806108400040200000000000000000) :=
  ⟨verifyGroup 9 7 14 0x7a9d33514f10f532b25669e672b25c69f698a94fa5cf49a8e13fc61acc46586e91c91b410b99aa624c63e2835792c2c668cd2b5fe1fead2e483d2d4609162bfd4e3fc4f8ad66a9c575598c3a66a2221ff19447634b0ff8c8fb88d767b5f08117226ab936aad1a41c7fa62f513156c94569d53e2b44f91ab94a8ff1624ab85422834f1f74712a283192e69e3ee8f6f13d8b93daf931232a7a784fe0d1fa3d749882c632ffa78b983d2c2e50e45c88ae53e1bca3ae52a1725714a871924fb0d03335184f54a59859d85032915a3244aab54aab027cd74f679310ab67a230f0fe234ab2188d19a7d86217470ab2b883a5c3dc2b94b82354eff10e1ac21d727146aac55912b30a14391a8114a0deab6186715aa77fa54588ed5c89521c830f58b9ad562333d1624655b417fa7d9b750a51fea74887da1c7da4a9151870cdc4290743d7331053bfe324c64b5d29e4a683712c887ae4fb14ae99a8ab19e8919e61a449b94d20ee1989644294f1d90f1dd7221f3110f5cd3cb253c496bec30ecd5662173130c4958633c83bb66210b9a9544ba969eb90a3529722345896632ff4f83d91a2cd9eb90972b89f468d20de7087b4bc7d56c31724ad8641632ff4a88fcd458a6eff09ab0ee7591fe1da9bc9492ab3355cd3d0351 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c143 : Batch (0x2000000000200000002000240009020001000000008000000000000, 0x4010806108400040201000000000000000) :=
  ⟨verifyGroup 7 6 10 0x11a2852a23496e13fcaf87f9b841a555630cb14f9475385c08d55d566e6b0f6107731724f45c996f31f5582e556a511f70ace6e106284d6b31869f8388d2ccbf0951e91ab153d14a6a9e4f4afca60e2ac53ca68f0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c144 : Batch (0x2000000000200000002000240009020000001000008000000000000, 0x4010806108401040201000000000000000) :=
  ⟨verifyGroup 8 8 17 0x64a3f4713e2ac3f41cdca3874a9474ac4ea2e65dea7074de4b392be53c55a54aca068e1561fa0e6e4a44f92ab90c8ddeb28183d14af818d571fa391f9bd7455a16be8b112aab3a8ab2c4679dab9928dc31f3da3855a0e6e254596fe47e0e283554dd5fbbb3488cf43b66ee9137b98a54dd47cd8558a48dbbd668a20e92ddc51f1f3d2be2c66ee99c91f26e26f5392d64b791f9bcf6ba1308faae8e27c2ad9a839b84f84ac7d5747055b35073725227c955c8646ef5940c1e8a2ac26eab56822ae52b250e95295f12b47589d6720cd8fd1c8fcdeba2b17213f37187478c892e0cbf8e86b1722e52b47418e112ab9043d4eb281067dc65225572235034526e2557256503518380425729838ab4a68f0f09ed1d7254c4f6c34755a1e26b6113e2e502474ab25a893d28f5313f379c88fd1e1627b0751ebe29c25aacc787 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c145 : Batch (0x2000000000200000002000240009020000000000008000000000000, 0x4010806108401041201000000000000000) :=
  ⟨verifyGroup 9 10 15 0xab9ed1c88935a0cdca0888cf68e4166f5d0ab46856a7c959288d254eb39056a7c3b5729592821d629f05758a54ea3103498c17d7240aad1a2ac66a04890c643a353e166cf08746ac52a4919a19b617494129f471c3377a86699337928891122e51a9f2b28109a9511a23446d3c508b94fe14b23a571408e1172b14a98427c9592810d629f162953a855a0c74c2c2cdc307508c68a172539670720a98831a7e0f470e14aa2227e0f3713d29cb38398520b3d07b4fc1e8e0e14ac544fc1e6e310a9ae60e27b61a389f0b1c2c55119b9b6722ac82bec9bc944c53e2cdc30720a415f64de4a166e11664f8285db254aae60e31a8da40b27b2aa40aad1a2ac66972811728915a475115ca353e494282ed92819b37b0bb5d315055a34833688359c7c28221ea3254f9922cdc307508b3166e10f529dfe38572b14a8f44f446ca60e2ad29a3c3c5091914238aad3e03d58a852a05ccd6c2e91923fcc719070cdd567fd04da2fca7a9c4a63f470e10c615d0695558ab20a7f4f8233415086d46aacd62ad7f37ae853a341650550acc318a11c5569f0a10ab50b2425a7ede03558a7c5ca36b28119e4147fac458b85423859a95a287fcac9e8a6a86530715694d1e1e1dc4f8b35087429d1a0c33da85664f9641eca74693e1ac4fb3459c1542811665c8b123eab7084add2b17fa56a285 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c146 : Batch (0x2000000000000000002000240009020000000000008000000000000, 0x200000000004010806108400040201000000000000000) :=
  ⟨verifyGroup 9 8 13 0x10714583d7ca287aac5fe4c498c1d734f13e27cc3b992902e5d25b4fd3f0602e9f306ab43d1c4fa0e11b07af8ff27a40c1e9e2c44692b40a7cc1986aba38a714e20d568d2544451a415029f0c32e53e1ed4e3d547558040750247d565396e66a920e2b6162e44097c2fb0ccd91fa991f156e1c1a1e8e21ca3a66c3af8465d2c319e4f4bbd1423b59bbccf2e384cf133284668726a8cb0ebeb9a7a5c559057d8c34de4a27c59b860e2c50520afb1729bc942cdc22cc9f24a955cc1c6213758c145ca6f2517282bec5388d55c7cb61ff4f26294d1e1e10255a3420d66a120e3251241c5cba51a41c5cc95029f1662e5622c467acdc2951e87dacc4f861acd421d0a746853cf6a15993e5907b29d1a4f830e56cd16259c1542810b91b8cf4388cac5fe9542831a9c32556235729f083b0ebe13eb9a7acc5c8a52e50e2c5fe952b2810b111ab94f937598ff53937147b9a6f191738b8ff4aba4b7895a9c7d565b030d669ec1ebe3fe9e19f314a68f0f125a9a6e54e3a26eb9a7874d1e1629c7faacc64f483e0c9eb3c95d1ebf8748874ae48f84ad86a108561a95d33520a810853b5724150710541ec285619c4528a561847e7acf1d23a6b2c35ca34828ad2aaac859c16c3978f93d83b852f51 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c147 : Batch (0x2000000000200000002000240009020000000000000040000000000, 0x4010806108400040201008000000000000) :=
  ⟨verifyGroup 8 7 11 0xab1422c4ab46507a8a629f0d62c4f61acd20ff589ec1ea714e2856630cff4f8384baa10f64fac4418eeb94a8dc5f8b94f858a7cb33b8ab102512fc2f8ff35d2d0e162a70b153ba4539669b8a77f99427ceeb906b10e6d53aac6e91058cf54e4dc8155864a9cabc2840aac388a19a8cd40a7ca215c3254e4f853a449fb896458972953e8a7162955f883cf44167b4729e29e6a41e7a415314a68e17156bf8794f040aac58956a7a3c7c28f619c850acc9f5cc1e967f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c148 : Batch (0x2000000000000000002000240009020000000000000040000000000, 0x200000000004010806108400040201008000000000000) :=
  ⟨verifyGroup 9 7 16 0x2baac234d62c4f61ec1ea70c355858c5e322c60e9f252958a72cc9fc2852a1c61acc92a7e6a2ac559666f11f66666143259ab0d022ac2c4fa7b2cd2a5b058bfd2a20b739e876b3455bfe6e24a9f2aeb890fafa8449555b991743ebe959a93763c8eac2b8ddc26b6126b65cbd3cb0a6e2cb256788ce5cef571422b5712c89baac45d569fbbd7c4d5c21c34fbe865e9f55bb89f206ca5dc286ab57b88a117eb896445d564753f77af8f7260b350a4a1d0ca590a592a045095f5ce56950a52c89f5387c285250e8652c8b1408a12beb9cad2a3dcc8ab159b9cf458553559ff3513e95cdf0e4f0bba36c218c52cc459ca6de515334a6e214e8d2cc92a7e6a162bbafb611063fd3e51d59557563fca7a63575571b730c33fd3e0e1c2cc48fcd61f6f4a8dc5898514a56cd4b315f52a54ca24a9f0acc7d0e95558c316319315020b18b883599dc1dc76a70ffa78348ec55a063e872d8204ba9f13e270b14f883599dc4f91f4a902871585dd1b6126e2ce536f0a574dc4538873ed3e4948ea9c61a94ef350b11db7717e8cdf6c22e44f956c31d2ffb993106f50c3c5cd56de951ba44a292b9ca5229cb31729fc28911727da7c2cca7489254f9de6a3149a8a15bca3551452f855cdf322866b2540861a04678b361ae4ff4a9fc30cb93b93e2a7394a6e22b4fb0ed4289fa7acc2160a53d37929f6779a855b8450a34125a9dceb27fce45c93961d1d2a4d4448fbaaae45567299c6434877618770b161a1c567dc9502a3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c149 : Batch (0x2000000000000000002000240009020000000000000000000000000, 0x4010806108400040201008040000000000) :=
  ⟨verifyGroup 7 7 11 0xb94195d2aab1021a4c53d874a34ee2041a5627b07a9c61a6e2b4c3558a714a58ba5fe9f15642c5c9dc324ef25041b3d73074f858bb455a0ee118aff539fc2b5c217ea1618ab17214ab97081ecbab90f6a51025caad86958f82e5422e556c38c842d72ed1721d52a0eeb94fb0dd297 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c150 : Batch (0x2000000000000000002000a00409020000000000000000000000000, 0x4050806108400000000000000000000000) :=
  ⟨verifyGroup 7 7 10 0x23aad1315697e2c59a2c44fc957385013f4592b354227c4f9d5728122233f0a1f4b9b19110f62fcc78543a5409f5ccf62209ca05eb55061a2c50a06ab45948a2ae42fc61b36ab291731da8a342e53a252ad53856d5546146ad649550a3aad141875540ca5422e494c24294f62b488ae50f4b1293284a6828714a7b5ccf52ee1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c151 : Batch (0x2000000000000000002000200409020000000000000000000000000, 0x4850806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x236a8bfca2c447fc847f8a9bfe6b7f2a211b110c153a8f214fd3c27eae4861628f450ab48c24a38a514ac34fc86e646c4fd141fc95558b32e4ab4fc2460c869f3122209f4ed56e2264a1909112434f20a48556ff22227b114869e485ff51469092120c3b0c5412f5153ccb09b1a442a3173b89e906c6426aa9f9acdca78a2cde122aca19094f04aaaecb2127a1567fd96435f468b1aae7f05c87f373fc266a29b152af552af453fe172b056a7e3614a8dca6aa4e448882cdd03290799ec85d25c431e2541eabb2cc421e624f63a26e9d8282e36f8dcdca785cb0e6f5784d542b63630cb39487489927d9b091559bc6cf215b092af1d5f92116656c252e061aae6e9d2c60a7f17e5c96217f05476aa8d2a68b95fbf97f2c4ab890d5efeab9890995855cc4122ab848b182d8e6e639a82cd4a9bce45895a2b4c3aaa34a3ae613b7f9890523ab91f69e30e6e970c136840acefa2e45c9b4a3898d3efab32faadc2f511b2a2263578ba3687b983d637639b8a7222274a182cdc8e8244ca59aacea415428104f9934f8d8eb82a543d6ae19b51a79519b95753e3a4c637353f860d574f20a51855d0461d3c60e9f3543d5e172523a988ab28ac394819d292faacc33f89c8a7d85d3154744e89ca74ff253683a4a78e9b199ec31517e9c85d4a09d69db0d5cc7254a91d2aa2e5573aec3292c65d69e4a6c29c8146ebb0d5cc72540861a1ca9a5c4250eb90b98e95729a536bb318495792aac157579294d2aeb7d0612950a09399aa1e4a2e5398e8b0cbc21eaf4184a06161155ca5c4c54245572ab1864a572810b90b9b7d3c4bce62a15b4184a542deb0947b199d062242ef612db0d2e15667158274beab12ec33facdc31f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c152 : Batch (0x2000000000000000002000204019020000000000000000000000000, 0x4050c06108400000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x9d4aac411a952756206baaa35528b082ac5ae172834742e50611aff1572fca55b750b941adf87458b941421d5a832353aa318230490a8eb19e9052630f1223d890a0532c512245ac4f235c2a65265282a288ab5e7aff2b42de63408f6c546a9c4e49ad3c20d3a14b479ccf60a41d2905fa39bc8ca424865ecf7dacc568674e89d20b599e8c3598358ea9d5493d05743955bec8460a433752825acc61cdc21e8e29f212761eb93c97f57d63172295ae4f6c67917fab887a3883d5c4867b47cba2c5fe2e4f60e9d94a5c2b29d6082958256cc4da2c48eae5522329d30c41aa48d88ad3eaeb3be89eae49e966a5139b984b9b662ad11d30ca913a27a9d53ace9e283731674fabdf44e8874ac2a6aa8d5c95756e4cbe1352a6434f2425481bede234acc61eab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c153 : Batch (0x2000000000000000002000204009020000000000000000000000000, 0x4050c16108400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2359b2121e5f16fa7acc31b048e8a7a74be4e451d3a81599474756a07199d3d83192520faa346884d8d0f13794b5e6a0d251ca76bcdca2a3b331476bca632b108cc14f2519050872b8d721cf68d11a234f319538b7a349882e506242b94695e6a9f21e5691a18c7b2358aa7528b916a810b994ba4589d2a90fe4f53e53d4e254b0a9cf60f2486de9f14a0fe52cc6de6d56851a372126e54ca572244a5a9f6f60cd4534b7d5c43d3c305d3373589f15a74a354f1955bfc8c82328d55a7c8a9fe6e2a44551aa36b846a1c43a964dcc174a5c262a094a97282ac98a8da3a7c4c6e70f05fd467713a875a8a513a58a1c17cd6a346b5e2e2bf37055ccd8275152528c14e89d1d21c6aa7915799c65569f2430f2724a5399e89ead49aac44f56a4d563973fb5e0a27446a32ab17e9728c232a946931147558bfa0c653a242a914fabccd47aa95526aba89f25ebf2127a2063341cb934a78a36b890b14b1a3a963ac30b582851c1e525544a67a799092929e4190f6f29e45c3bcbca5856a64f35798828ab4a5882d3edf57aa9c4559621e55a8b8a589555cc6ae6314f908a7d5eaa8d9a8b11b428d0612b2560ad43a83caad62ad14fab841cd6de4768e2eb4552e524a44a6c34708b5894fa5cc44ce8efb388a5c5c10687b0d1c8e51c9ca8e59297313ecc69d15a29f7526aa79aeaea382c60b477da3632cf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c154 : Batch (0x2000000000000000002000200109020000000000000000000000000, 0x4054c06108400000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0xb566c850b20a415825ca7c5a8319dc90a358aa712a9084f66b215c93509cc6582ff82aac35c27d4b15859371576313e53c559a63229c2354e6714a9f9ebfc28cea2729f8c8a30875393eff13e9d9ebac3f8de1b446a054e20477518a50fea14fb5e0ab114f2173922f378a86f234468ab92ad4236328aa4ac52324644dd1a9f55c169a4844956a25c1dd1a9f62c5c5a8a325c46a7d8b11052a7c5a2a4a50529b51ad73289f55c167a4547f1566716a24a5155a1c2ac5aa127f9bbfc529562a499aae8e2944aaad3e2d31518d157513fcde571115654c4551337b7855cf44f55687a3c5d9ac3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c155 : Batch (0x2000000000000000002000200009020000000000000000000000000, 0x4054d06108400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x262a7077588873155a1624dd930506d56b355653c5895c3d93d1029d46b154f1909f223316488115a97424538e14b827b639aa5d7242484870a5d4ab94ac563e15aa90c182cd45687733c56a1d4625ead4fb245c89bc15522a4a50c98aa0aa362b0e4a4dc8fc7464b1466c442b6ae13751995924d453cddff151351ff391459aa6f6f26a9b8b58ee5cd64de6627c8b935abdcc54947371574b9579bccd860da9513e27ce25fa749ca7a4e6e6116c99ba844f93753b5d6257c9c8c1aad5c4e6af7367c144e8aba2d62274ad4b94514357186b90874e8c5b7ab5461377fd34aba6f7d087aba2c4758a8126e15a33087a2a2c8e9eeaf9753b8632eb2326295114a8726eab1379a93556b161226b4f4dc2fccaeb2329b946314494fb5e2a14f0726a97c2458e9e3aca7a8ead8cc559e265294645c55d8ccf45598a8491f0574ad4adbd562ae373d02ad2a8756967458cb35c214e29c28cfa7f50b5c13f519b86b9fe132513366c644f853a7cfa29f350a7cd46d4eafd0e162a31629f7583bac4a3a9c6091958a7daec90a74e89ed1dd6cf0a99ed4e29d62294b10a7a3b3c7b59852acc47d4e2cc4bea6a74e9ed8ae108acd50e0a159a0d9a16641cf44ce9e2c68f1970aae0afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c156 : Batch (0x2000000000000000002000220009080000000000000000000000000, 0x4010806128400000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x13d389f5aab10f53556a830c9182f51ab1541ab4276d5458eb53d1541ae41dd62052c56feb54182548eb122a22a17dfd6a835689d951a391c29f154f9ee8b1ea27dfa3d452bf50e456421478cbd5ee835ca5c4168e2749f1ea3d54ae124a3d4464632bcfc324e7479482498c3259a0e2cd3c9ce36b10671ea465fa6da38a3a1c1d8172d88c242f597867a39cf2e51c2523366347b19cc05d3e1fa3324a1cc6b94588f847a3d8c27e7e708b7cfd475a8cd5cbac66854c774719a336a65b5c9632628291f4166b535aa1d06a708364951324837b8f71627a87f2464a470737ba0c2c44568eeb3494739a7c4b91564823439a452e4758a555a53cad14f36d7422b61a78bad3e766b115588fd041cad836ab34cf47091668a3c65ea233091531192bdd721d6222fd2e6ebcbcfc1fb3dc18589ce762e44f60ae175d1d4eab1450e19e9458ce2ebe1514e60a8889f4467b5f12524b0924b0525cfec620c3d69b7f1459e8651559ea724fc5858ce48888b1cd063f4f592cf6c75f1594886a9e4839ed3c2a2793982737faf8ecfe53c9c8d5888917ed7d173b838911022950a4892c2e69e731dc11970cadaa4c453e0ee17ea2c4267e58e9e837386ac250527a4f59a2f93d28acd3fa0aa90673984acb25f212194ab1a46f4a97267458b130622c9e995aa671ea2b5ab073f895b5506e12f6a7845ad2d50b1a6bd4446d2cd15f9de8d2a272f5088aaccecd5cc668e23e9f87ab868f6313a39860e334707ced4eb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c157 : Batch (0x2000000000000000002000220009010000000000000000000000000, 0x40108061a8400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x92c14731524c482c956a8315f9783385119cfc8a9151157ea847eaa59a2741459aa1043cd4da75ab612e745afc3853a19a448dc6ba7c336324450592a1d6a424a98b651ce687569051372753f0909d3db5d8a2744de2ab78c5a398d3115a25e8cc158ae113a73862c14fa51c4615a2b63206324a958a9f147828a558897905a3d758a7b3988cc144fe0abf1478aab50f09137398875f8a521d5acd45a9c6687719a57509155a87f147454feeb5689d276730fd448992128128b349fbad7e2748b1dca720a1de525dd473342760ae153ad4384fe444ee5481a66ae135d4ec53d89f9dca70466c2516e73f1534753ad4538af9fb253b952ad4384aad44e952c50f71476abae1218458b562aad4fa8c398d512acd7b93715f2e666d747bdfd2a5741d1fa354cf7f41c64b095358e3e089195167f0be679bc954212b4526a8714d615ee2948cd348ccd5aa47c9acde4b090a7a4a072b138a8e878cc542648b6694743bf55a2df254c408c9b522951194a9429d8284fd164ac6452c955b0909d08e7ea3b16122a12b81194506087849faad14222a6548c64da24a9bc249a8badcd558aa23194ab342aa0cf3f3da563227f199a8586ba5bc5867f773dc660a414817eb854eab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c158 : Batch (0x2000000000000000002000220009400000000000000000000000000, 0x40108061b8400000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x1bd5ab108cbd5fa27d5ac509bd1ca3c25ce1028314f35854dd5067b4b857dd7552bf3918a12e39eeb3b5691c7b8f728a0d3eb904586d3fab5626081559a7ba0c6691a5191c49622236f57baa44587ba0d1a6d14611b097b88888d84bdcd653c3f911accdc8e9f23e888fda386b122830e62f906c1d1d9a24b0924a4963e84bd5ee670b19a8f7468f71ef610fe22d627bdd55a0aaa766db1cdc61e774f35911222b0a44be975caac9c905848f53e827695a6c1429b058cbd44e83dc6495883d19cd2b3d708a386f3d83895a4d4f94a2644a8ee7b0964192e9f3ec249c839c1582f514a8c8256730526a4e60a9914584a94de465073db858a15a9d0286c7474195c7b11f418ad3f8b1a0c5081da0d4a8b0562ba541c5165ed062aa5ce9a958c93c15a2b45e0e8e2772b1521fd2b473d99c8c884cdc505c226f77bd93f2333d4dec7474188321219ec74728252a0e73569bd9a18b2524b1145488884a7e5e25d25589b422c5582599d3e97c187b1568525e3e27d073fbf48aa82285560959d915c1d1c958a12548ae0e8eab33b3572b307f458a37b88495aa31193f5425684891a4cab6128b7392b22409192bd66a6d28244a5556bf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c159 : Batch (0x2000000000000000002000220009000000000000000000000000000, 0x40108065b8400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x953ad4e3d4a69ea9159c645086f5988753b344588b43afc2a2a75889d137a3a0c27f192324edea7b3384ee326953a456627e4189d08499d3a915993b0e6b50e61cc9fa7d029d53c65824fc2a67336bdc3993f53d557eab083236908a72366f58acc8d82754daebde3212e54e7af709936cde42ab09527a7b0de4aac41ea674eaad661329d07b4e91940841d1d16ab53c15822ac2b5114aa9c5681224736ab55615a2ba2d4eb12aa3f6822636f2233d3d8a720a459bd6208c9cec7472b49e95a7f07b9fabe1458cd068e1fb419b99c4467a4f5422441768e838ca9d56b36682b65e4247752acc3d5721dc849721ddeea5598d71094591f419aea52121031f419ae8d539ed8ae122a45566232e12524dc8b465c283129253378abac889324ece152acd8a13d4568e73122528489cd628b1165293226f3526a3daa57283222212ad14256cdd625ca8d9a22a848a7aaa466573566a2c668a98c95aa31463f47598c9545a6459892ab4eb45ac57ee7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c160 : Batch (0x2000000000000000002000200009800000000000000000000000000, 0x4030806128400000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x11916e82ba47f8ff5b8a96297ef505bae4f5438f5259052e45cb84569317bb24d73b19a334f620a9970837a74a8afc17e1e65691668488dec182addd2334948cd53ca72ac649e8de46c6f4e8836697eb709782a36e17aacc20a949ec8289ec15666b07f9287f20a870b582a7cd78b111415671b0506e65364a9f35c2dee45c95c2c8892b8591721c4ad364ab51fe8d88dcd617057489ec8470cc47fe8c21e528fa3a27a464d69d82c9453d6629eb3cb8b37b8871c2b3a3c6c59a3a485377fcadeac319a828a8e1c262c57fddd4e414628c992a9f1649597088b156a7f256f720a3f88291536c656a1c43d52ae104ba056a3853b196088aa9427e2a235c2b55c8832344191aa528e27420a948fa660a58482cd53b7ba0423705a784660b4f7fa7c3fe5613ac92364167aa120a558aa73d8f54647b0a92e5fe5045c9eb350cd58973513073d3d829e32ff289ac8c82e53f190b94fa4a51a7e2c2d43d5322d53ec508cdfc5ac453eb914f57e4a2a632c935ced4612ef512eb126216d178ca7c46deab713e2c452c5458bd5423d45b8a5ca5eb2582b3413eb5336227084653eb5142cd8aae566f31614f82459aa714e51e2c4dc7b5389f08d27e32a76697e6b82919105254f61ed4ac50f658ae43d5321527f588a72a454a958a454b15ca8c2b58227e4f59b11056c66af155ca7de655c8305aa33054ea7caf90e23eb52fd062b45fa330517e244a962ca457cfe415e73735a8d924fc829cc424f53f94eaf8849fd3f51e2c1099bd7c13a812fd1cfe2e7570f5c1aaef353829d1b2919ac93dcad6eeb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c161 : Batch (0x2000000000000000002000a00009000000000200000000000000000, 0x4030806928400000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x2aa9117c67a9c53d4e6b0ed1c2a54895ab319e3a4be2e4cf5386798aa735a3431586334c13154ee724a0cd9bb9dd27aafc39c70a9d823b428502d55857e1cea715570b14598a114753967615cb3e721677717e39c73ac4cf53dbc2657e7e876acc29deac114e7ab15c22c450acd9e9d0bf7e8c5708b324aed16341bf59eb998831a9cb31c24f8bf1eaa78e92459859bb54e652228e83f496b367853d4c3f4cd598e762e15c29d0b36796349496d508d14e9f6695f5f8b36a8f5314d570852acc3d6de234a3a1f2ea767ae67b4b021ddb5f5f94f538bf29c33ca7a7821ea2edafe2c761eaa7142cf0abb9d4ec10e127d4ec523a4251d589aa55dcebf358cf0669befe4708e0bf7699f5fc58bf0f6a1bf9fc356fe768972b8a13f6be731da39d8a5cabe3f59e4b59cec1aa708fecd5086ab14de22235b15ce16239c2b59ab1708c113ec5319cd4e354265fa28b29264abd459ae75f8b916376a9c738a50cd1dab9b1a8496b36783a6be0e158d8caea11429f0a29c2a111da8ae5da25359253577ab3c548cf284955c97512e3868b7f12e25dea475cf7359d1d872b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c162 : Batch (0x2000000000000000002000a00009000000000000000000000000000, 0x4030806928400000200000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2fca39ec9f04b2fcae1eac5b18aba9410b7b5c92e8e18a3d450b15526b4fcac649722c22d4bf408be9d3582d4c918a4c5fb37a787ab3c4748eb3612e70a7a8bb6ae2fc62b847eb245f96164bdc13e7356b3ebe6b9da8c9c84ccf5aa33c9ca049f10618a9f106d52789ca0547252584fc744f84a9fcf33d16a3b5c21fa3f5c34f9eb343a44fcc4265c24fcf5cec53d8738544f2cf7ea7c5a97e2c52e3f4e70879e5facf4f9cc42866d1d1d4093e4b9bc5f92e17ead19ae15883b56262a5c62a9dce3146681f52ec51facdc1b553e1fcf51eaa12ae245292b9094f9574a54ee7679ac2a4ce1123f52a353f8a12c42c5dae10a13f9ea285fad5668147c1dece6e7629ee7612e571ab3704fb36a35f14212aed19b2567876b3c53ced32372ae1426ab3473b153e7326e2d53ec316a19d525452913ab11429f0fd5093ed50d550b859a0e9a2839a9eae4468ee7628152952c9bc5c99d867b1ea1123ba5daa13e4ec45ce4a427d9a475aa39c94b34c3cb9ac18771ab8c31ec5f8cd6aa0ec71f7e8c519cbd861a86be39c172fd9ea86c6770739ee771bec6837092e562544cc74e90738e8ad70bd48e83da649570bb4bf07695d3e1fc66a7c27ddacf3584abb44fb344e6be3b68ec33da8636b3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c163 : Batch (0x2000000000000000022000204009000000000000000000000000000, 0x4830806928400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x1fd72f70b955a5c235721ec678d562a2d6e16b6527b370ea152b99493d9b85fe5255e6e5950a2c4591d5c87b8fadc356c62e5a711f4cd1433c75bfca6ae4266e97619dc5a9353cc3bbad722aab90815a8d520573194b846b347b8b930f4b7fa2d6e2b4cf11f46542c11aa09891dee91368354e6f750adc5b89f9b84099cb71eeff0a92b93e504ceed668b707b9fcda0e2a1459447b9354584fa84ff5925253dfe67678570389468e7ba7c1b4e6b7121c38b7b18cd08570a54e6676aae5568309f678e109f76b344fb3efe30c5353f70b3c61890a2d9f7f4a88cb3ced928ed2dc8cb3c12155b3ecb7f1da618abdfcbfc551967c9652384cd16e2f75d53e8f210997082435745b859e19d9a13ecd5be446193b2324659f4533854b0d2e1c3213f6fe95119116cf5bc95aa56462c2470c84769c33f18a70bf4669092c59e05f0bdfe760fe9d33c4590933bb5872918a2bf2f2962dcfd6e7be2c5943fa589f62827e32832be76a845587e27d8a97ab860c841ecce102654bac44fb356e4248ccfcafafe16e738f8c1d744867775a7e9c4845d6437f9dca68ed55cacc2c6324dc1791958d62a1558eb2624a4a95997335768e12e24d521465e62adc337119a79630b14bd95162336353d56ff6088316e8b1164bcd607350a6450a94f2f3232ff62847d7208d5aca632eb2ae338b6b323a878bfca6ae08d40ac41637fabca4ff8c8b93fdc252c8d5ba2c204abca406d668b2f94f7faad9ea7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c164 : Batch (0x2000000000000000002800204009000000000000000000000000000, 0x20004830806928400000000000000000000000) :=
  ⟨verifyGroup 9 9 17 0x16e33d0e830b96a9ec2e4be6b12e678b71fcf614e6b12fc18c5539ee9eb31615e6c6b8897a381ed3ab31664b9639e919aaae63a16f5bace1ec31396790e141a7e0c669ab6f28a988d59cd8e3220c25572431472bb544e4ea25d66c37e82a4cca5c96b912e12e4bb1b3c4e5025bd6ec1166c3708414fe4e555ab9ac2a6ed2b8bf3fa0c9b835b55662a53917e2aab936cdcfe0a96a882aa57e7f41d8c598fd28d722cc5b9553ce83570b941d1d9a1662850705033d1d06cf1425144bd5c19d520cd54ca522835c894d1d66d5b197c51eea2cc5f8bf4a939598a4a9ad53a4e45f8915bd745fa04b36082b97108cd862f3519aaaca68a3a673570da2c505669572aeed5fcdc16e255733d16f855e45b89ca0582255aa174189eca56747b19cc538a90a95c9b5da2dc1d682b9798b90a55c8f30b739dbd4e6d6093d30424b41ab92954bb57e87bd94d11979d3c30e734b0c3307328b87e985c3ce492a8b6f9b898b8435875c3b0e962e498c3e9f592960975cc76320c3989e5fa4dcfd18630cb55c9415fc6502414187313cbf52b5d0d50feb0aa4ca4a91d1d860b854e53470dc45aa549e925a0c3c506ba506b31d41d4f16ab0c34b8f3079a8d8b590c362d771623aed5f85faa44888ecf1822958af3538bf354162a794867ae52e23aed5fcd433d2e0aab56961e775abae43ccaf375185889739b3d4f19358b914a4748155b042a4a551b145c97e1459baae6aed099548aa9dc9f92ef35c85482ba54ceb955b544e8abca5724748ed34bab049fa96b98cb3d06eb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c165 : Batch (0x2000000000000000802000204009000000000000000000000000000, 0x20804830806928400000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x15794adc5b9569f1622ad3eed163458369626b051aae1556ff0f35b89f60519162970a54fa851653d7b1c38b05b458942428579d642056e3b1224f89f409ad56c110579882adca95182854a234d6f345b1428b6184874aacd62345baaeaa2dcab20a2acb1ca613556a8558ab4ccd445932559ac6ae529986f2ac55d54d6d556afc2fca397ed50b94f8849176aae436afcff631055fa8e1172dd42d5b197c5ca0a5f9051c331608a7074c257282b349aa0abfb19cc464a55557214e6d084bcd55369192bb0928ae4c38f384add9a35484a0a1fa6d6ad557e3844156e205c27360e2d56040b5572152992958af314a2958aa7152bf14e3b454916464ced55c8631ab1960884d5458eab055faadd683 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c166 : Batch (0x2000000000000000002000204009000000000000000000000000000, 0x820804830806928400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x9f89faddab091578b89ad5e3b410ab57e0a062916aa91b095d4be822ac1425145b54b7b0c7bd7e433d1572aeab8e92f23b5776cc413555bb50e2acd530c2ac87bb50f3bab9710b55045fcd4af6503f91941cd59f6f06b4f5aa618709860feed4f5aab955a5c9e8a69c2790b13f86a96167a84ce243614bae6774759898e5c4c481cbb04315e6232adba8a0935aad953343811bcc304f6ed0abaa8cf568c5232beb05e66bc188cd040468b1fa6b9ae74505e60ab9aa2c58a1f3ba718a17eab23b8d9ae8ede2cc43ae42c58222de6ff23218a8b8ecfc1576f6791931662858cc59f1d4891914626b191358c9ad16cf315e60fc3855d5455afcc51e61e6c5528336de7918292cd5560fbb8c3aac558ab5684cb15e66b20a3cc79a958a26b19232f367acc6088cb14f659859b3d164658517d05f45dbeae4264b355588c1b55633cb90daab4188cae42554245b05e687cbd2c90921c18d591d13f21c19e6de14633ecb192cb0509ab14d76f2ca27cf61a4d64843d8f3b2c66c221e79193799aedeb92de5bdda6789f33e32305c2abab850ac459b3cc50b3588b3678811e699629e4595792ce6a5e5690b4bfef26b8c8c5262cf7e83f0f3b131798f327f058cc6d4f4f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c167 : Batch (0x2000000000000000002000200109000800000000000000000000000, 0x4834806928400000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x2dc4ea047396e264b748acc26b159b8ed4c8afbb44ea44738469cddaad58856c549bc156e8b20a2c495cd5da43888adc0d2894ec152226eed1da3b4b29d06982a45661224adda8d10e0b29182a7502ab090a64438be81559162b227eab8a8ab2ce772b8889593a8b04cc266e53e1e25259bdc2b90660e833795aadda26e81048c566e275028884d44547f559ba4419d422a53b2b4685497c95a05328b73b3425c8714225e630b28a33622b74587e9fc0be819489d8bf2b88adc43911468872228d2f8872524ae6a8d40898ab414f5541cdc7bcad16ed55ae49f88120e6e2ab374689bc15620cd92a0b571554ecdc1fd3a45cad6eeb111aba7a146c53364a25d5739e9e236cd0a346c4428ce609b3d46c166e4150b1378b8c582acca6a964fcf78586d0ab9ba3454b160a6bb188892eb912f1f42e56c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c168 : Batch (0x2000000000000000002000200109000000000000000000000000000, 0x4834806928c00000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xb909bbb476a7c338874fab44a4988aadfe6b0976ae506ab20a2c4589c44f93b31856ac63220aa55bcdd1610a53c81529194ec148496a31bb556a715a0b18ca760a7684653b053b4e616a2d53eed5cacc5384f6222742e657310de274e73b52acdce16a3b20c245ce39d16b347c1cf6324b0b3ac55e1683458972949e897acc45672b5bb145396a254a74844866e4854eb95591f065419151c54eab14e0ff2b0ce4aa7a19caae2e6e2a49f222236121ef63a099e568323653d3ea755ae45085099e56284de28551142fd4f849194122a713f353f9534f09d222912b8a110f20aa6824f8b1dc44fe0cb1bdc2f92154d1ccf2b55acdda17229446a754f45a9dce26e8b13e5184ad032927aff28e11a5f08d2fd8e571155ae428aff1097fcdd16ad2325cd459085654a8b7388b2ae228fa9c123475587926eab09155c54165162acff2595acd6ecd0953795910a811da95a54489fd5627eabc2c28b3f12a3f5735785a450e24aeb3b4496523b5730b2323aee614585bf494bb6c208d85bf6b210e73132829aec69105ac2e8a314888b9769ae6e13d46a9428616fd2122352a42c6750bb5161ec29616b911a22d324fb156e2a488cf48f94f1355ee8b5785bf49b885bfd2a23f295cbb52f2b3b839f161ce7725e9639d1bb193da3a44cba324b83fb35561dcc599dda82a7c45482a64195da414829db3954882ce6338b558c545c67d97b1c144593e0e69f88b342f6ab13f353f8af8ef4505b3fd3d52ed8dcdc16ac58a8116a566aacb59e86722afd73848552772caaf84faaec667212948972121ccaeab9b9fc558a2c85534776cad66c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c169 : Batch (0x2000000000000000002000200009000000000000000000000000000, 0x4834906928400000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0xab12b648c30a6dfe6ac966c242ef3fc585ecdeab15f0ee6b55d86c99bc1409d4acfa8b0a74597d9a26acd24ab7b54588204d6a324a1aa67092e0d3a47b794e8b9dd3e1207d9bab451929324a7142d545b362ae70aad5e2a15a2ac22ec6cd64c542acbc8c32dd229d16ecd64c166e16e4959b1115a19b5773c5656eb27e82a9e10aab39e5639c0ab41d152ad55c8b30b8a34b795a2c354829cca7b1931c5891284284dac915739b563e26e22e3ac908fd8d2ad595aad9a10e6b4ac9588ea45731f61bf41d44ed16e712e6189f798971ec8aa7dceb309ed2de61699eb85ce1228b1ce4d5e68d041bf5461f49ab849dbfde67b64835a2ae707f9ee0a1cf3d0ff2e85a9f4f70535bcd3ea7a78c3061bad92a31092dd5a30c39cd6eb64a2c516e62dd4639c84bccab82353ef339cd73b0e75bbad16a703b91ac9192bf20a408e173a9dd68310520afd1c2e79d89d16ef38dace6e152fd48427e423dc4b8f72b53e8b41adc739ee0f71cd063f5ce9f1fa971ce39d2f4f12e909ee775c9213de6eb312e0cd45b9cd6456167bafc535d64588abccabbacf61d651e3ae127e22e43157381cd9a8b1eef34f87b9ec4889f1c27b39a2d921ee41acc39cae55c6493773d8ce68b22a455c2eb5ba9e560aee114a5bd664f4b53db0c5acaca7864e1cf6173393249fade160834747b5cb55664ac21691122b95b87b1312622552d445286aa8656794b9dc12a911dede3d95129ad595acd86fd14e11553dd69ef307b1021ed1b1d53807e7f52a9c5385370f638c9e62a14f2524a356ba951460a72febb299292f0d5abcfe3a7784bae3ec5 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node191 : ClosedState 218 (0x2000000000000000002000200009000000000000000000000000000, 0x4010806108400000000000000000000000) :=
  (branch 101 (branch 126 (branch 78 (branch 177 c135.sound (branch 168 c136.sound (branch 186 c137.sound (branch 204 c138.sound c139.sound)))) (branch 69 c140.sound (branch 60 (branch 177 c141.sound c142.sound) (branch 51 (branch 177 (branch 84 c143.sound (branch 72 c144.sound c145.sound)) c146.sound) (branch 42 (branch 177 c147.sound c148.sound) c149.sound))))) (branch 118 (branch 131 c150.sound c151.sound) (branch 122 (branch 112 c152.sound c153.sound) (branch 116 c154.sound c155.sound)))) (branch 125 (branch 103 c156.sound (branch 100 c157.sound (branch 106 c158.sound c159.sound))) (branch 107 c160.sound (branch 131 (branch 69 c161.sound c162.sound) (branch 122 (branch 149 c163.sound (branch 143 c164.sound (branch 155 c165.sound c166.sound))) (branch 116 (branch 95 c167.sound c168.sound) c169.sound))))))

set_option maxHeartbeats 1200000 in
private def c170 : Batch (0x2000000000040000006080000009000000000010000000000000000, 0x4210806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x50e96d7071b34a3a7e1d73f6b90f66ae622f31aa4d5599595387bd4175722858a272c5788b37a8bf066cb68ee388bdc87851ea32d04fd863217689b142aeeed7a8cfc1776f89870d4d9626f516b85aa7ca526e316a75171ce5d62fc7a8f555acc4ee2233672e37b9130915db5cf501569fbbbad922f259cec2728758c4d76e378c14272c309561b85420f143d66cf232465423c51959b0dea4a44eec31f20b136295b2ac4383e98c67acd16b1087508c919ea5145ada8516c31c2514a3e1e7217751b86a337113a895122739b0c7c89882a94e130d06048abd3ec5649371eb5b3c9dd96fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c171 : Batch (0x2000000000000000006080000009000000004010000000000000000, 0x40000000004210806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xc33d47aa830f1e23c6263c46ba466a1d63ddeb19b09132e62af739aa6eeba8c1431566465ea16a78996c5889131ef191d64fe3361157598287ac3c5f99e0bf55d5ec3059adf446622465357a8b5325538285ac444fb247bb0d8a1d75118711151829057bc64fa23230d8b111d22bd0f0c148cfdd7054ed347b9e23ae0a41d0520e2ce2345082d455e0f137acc2daecfea51ce6181254aaf2d8e703143a94c27d20e828f3a2a758b2d02cd8b117982a2e3ad89f29b2d2824fd46e7117b89ad05eacd0f1879532a77383919a69051d74d20f391d641e7243c59c166a632723c66a7fb4864b845cc447a87aaccbf7b9574dc9dc1e7319b08bb226f72263852d1c3396587f6548516244ec2772fdaf052722ec4e5ae2eea570acec689c1ea2ed0e75c8b92b2f555855ae41da9f508ed3d556b36685894a4d4ab4107fa091967a0eb32328388389ae428caba09751575958847edeab9aba5862837f0af73d14ac861a8626b95d83f83fa7d86534158a08789ac4415061bc6755b3c2acde28626ed0a1a9b844f8574190e3bb0d96fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c172 : Batch (0x2000000000000000006080000009000001000010000000000000000, 0x40000000004210806108400004000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x186e918a166a1a594b45bcc2bdab2b159748c579a5775059b15e655e578d1860c3bcd6e8a355e6f519a6b8c59684fb15e22cc61b140cb415c8b362bcc2fdd24b5c7477bc44162d73a5e2385eb0f061d1e5296859aef511ae59ce46b9671b7693b17689d14a2a82514a6cec2cdab41bcd2c0fe8222779a8cb5e3070e1af9631dae1a98f14b41f44e956b358ce6d22ac3a5569f2727a85faadd353ac871b3432626f12f218b7366bac48889d4d7eeda8871bdc04148a2ca52fcec2ed8a4dc87b2596eb232f5a6c146184ae524a6c2c37a852b0c619d2ab13e6685847a8561a85720e28314a0cd92bb0e92995933652564acc4d92c36282ee8af15845d99e57504295d25d99ab1067418ab194a09dc52a0d220f54ea0d423a47aa0f2904b95d6d16c3598af2729acec19d56067add1542c306750b844e6d2acc142527d4e91362b2596fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c173 : Batch (0x2000000000000000406080000009000000000010000000000000000, 0x40000000004210806108401004000000000000000000) :=
  ⟨verifyGroup 7 6 12 0x62859d2e563a672f7058b5de255ca0d65eb0f14a48857a45da324a58e2ab4e8eb0d7b1bb4758f5166cd55864b5ceb3d5db774f8b0bd44653abf1193a4f16b8913a4f19da26585eab319a4e43b5af513fa32a158c1444d862c2c37a8a51425654ac33345859e56d5958586f5599593a4544a561c4d7243cacd2c3367230d4387ae44e556e91619c8b917255898cd70a8596fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c174 : Batch (0x2000004000000000006080000009000000000010000000000000000, 0x40000400004210806108401004000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1d5668b0f159a1466841c8266b5d0e3dccb1aab344ad483855b3479ad4a210776afc5f9aa83458d51ee7d272a5d0c3d5aab34490733483956fd42ae46487ea14379f5960ab679cc7ab344559ad759861905669f43e8e2b35a81acf2cd20e3dcb766c443d43d6863f2dd9ad505e65b511fb19959d2ed5ca7c1512cacd9a21432dae7d1e23cacd621dc2b2fd83b9d722dc35cfa1947d1aebb32d66b105dbf5ce5fae4a8ac6af85f9f48285cd45fa6545b35461967d2fc1f5071517eb2ddac90e73e9aab95788cae4195620cafd5ca143287eba5660fda8bb47eac572cd55a443a59a0f159bdc3d6b30f13e44c143a33483ae6a22446b882bd43a83106416a27d044b8ea32d0e959b356e1ea5739ccd1e243cf167bb5c2116acb0cbb2b23c474ce5461d25b58832c1d763a59a3d49113974d6586b3186418875584f90c15751578bb4fa24e982b2dfaa5030daef114ba18b7a0bd61e5443b5ae3de33610f7a8d6432d164f951768cb96e0c658cb458b143994ac9d6659595fba60a3c4968cda2bb435de31911b76b860e28abb0c3458bb153a8b3656b30a8d2ca8b34829c2a52ab2c9cba44a494d8586f57ea84768cd748cd14557e332b7a8a08c36bbc45d52da0bd61e0f128566ed0c378c660e1e3514642dcb1719978317e5446493958c64fa91113599965657ee9828c31ea748f561acc1998619c61a0c2c4fac922afa156690663cac4c606ce92a279058b26eab789f2cc43aae3230d074b15b2dfa9d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c175 : Batch (0x2000000000000000006080000009000000000010000000000000000, 0x4000040000400004210806108401004000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x18af10f761c4420ec56ac1406ac922694b06b762bf41facb6482f35572ed060c145cbf50a1d2651d2b32e59aab15e41859bf59a58ccd0c322241335ae871ee658d559a256a1e68720ecd1fae1156ed1ee2fd1648b5572a31da2cc73a8a5658666b15121dcc90a89642caad66cd053324fa32cc37e8b366b15221924459a7d0fa38acc3c60a1cf0735e22c55a887bd441c83bf6a23f632ed08ab5c35e2ac579896b8def115ca7c789722d28b0b344b3686082cfdae830d7418727d33454ed22cd9b430b37ba0a78d456e3c5451661bcfa58559419b422d6e0f3acd6c88d85763dc57a1c41a2c20d167da8cb422cb220a6f0d25544b358a3c4879e2cf0cb5790559b346a8ac8bbb0d2cb0cee26658c532d0e1e2829eb1332d132d708a1b0cbb17610f47558b930e1ecb1ce798789dc41a7c83a2d86c50cb113a88e9b1b1465a7c5dc2cced8a0fe5f61a2cf220a792ad9a3a45dbc45db9d46b37ea9450de250dea276f183951302f1828b7d449d8838f387d668e3d683732ea1eac3708f1a8d6c829eb61968e90f794bd43dea305669051ef131378d8b7ac2a596c1c7ba0e41c9fc4c8f19161ba87f10a370d8428dcaee176855c3e842cad9b5b94d149b97228ec3658cad4c65ca6d22c74528f73c4d448293f2ef45a8d845b95b618c564866a26c352d05faa10c5788e93b6562f2abc645bbcdea18ab316638ca08f35b5fd1c294af2dd8af3888b33d46289d8b1b558ab356e96f18395128e315236128650e7e3033fa8bc4a188cd867ef71e21d759a3cb60a2870514175bc416f7d186a5a0bd61e30c56ec620d464a50761acc578b714a8b5991301a4bac989d4d86c510f598abd849ddcca0dd52b145c18a092313c6a56c95786728e8755b2dfa9d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c176 : Batch (0x2000000000000000002180040009000000000010000000000000000, 0x4004210806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x7bd842bd9648d5c89d4457a7e3cdea4a460e762764ee56ed4ab2c2bdfe27ec389b16a20c518a9530eb7b2d13b0d2d51336bdac61eb339d8f75bee65c47aca430d66f7a1d5e83751474cc192af82cdd964144aee29f44d8a2a282b2c89b16721fec5948b11662cd96f50f77f95b94b16835d0c358808ba5cad86f55093b1862e31fa5bd57232427d4b41adc5b86aced1f82aec4f845ca6c641dfe93b0d8a584589ea3258b7115628562e915f949432df5155e821855cedf5102af237fadd5e777512b056589494b95bd495a4e30d5e21576c525623f61b78edb88f57bae42add282b2c9620acb0b182ba6d232d052e44eeb72713ba59432ed962de9f74c245058609548b3ca1b0d6216eb113bc894161adf4b6abd5674d11315bba941b1cad8622661a7461d8c9582c6eb2b6199ef559823652c316f2c389a5b546ac1c6196627761127be8af1ed6dab135c94755d872faa0b0b510b358993091922c652a88c320aaf8f81165f33b0c117432fabd428d14730656eeb2bcc8c91170a9d0cf4882eaad3a5bea21762ae12b118658887415569d228aeabea1ce6fa95658c90bbbad0c32e52506c75b15b619aa95059b0eb630c48986af64bdc61992504addf44aeea8b6ac4d8b45 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c177 : Batch (0x2000000000000000002180000409000000000010000000000000000, 0x4004250806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x167611775715f19761a1dd413acb167774f9091624d284b08bb7f9f6eb5126650e6e4fc1fed72e51ab594937286ff287090c98292b84afc5991a27c82e5421567093889bd8443ad4cad722227c4fddd6ab9a88a8bfc5dc1455dfecb9cd745d9966b85db2c5aae4962ed662e48e41507549092ccb91ea7f8b1ce60e55c48f713b9cc1c32ede9b84aceca1ae5373185fbd4ab09196b089db2c486776155859afc54612cb9bc15622e45dafcff05dc2677076ad34908bf169a1ca5ee272cb11f9fd84658cb588cb17e8d1767aac6c2ab0aed0e433782841aec23672b9296a68a5cac1dc9fc1d0e72cb7f8d71ae63604e11ae9f860596ffa1d74162b3a586bae49dac5fe2baadd0e6f7112a2564258c2ad2ab1b8855a84b1dc45586b45ac632676b123825676b131d361335 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c178 : Batch (0x2000000000000000002180000009000000000010000000000000000, 0x4004250c06108400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x3840e994895a0eb6c3789c2ff1c25f43cd3b69848f13cc7f97e3cefa9da2895a0c2ce770705da55d609f4aaede709a6b542c5821667d13e2e51b356785cd3411ad7a6ac47b859d8c74caeb73561820cbf4ed1458e82172f3a5d35aa6053512a708b913ec518a315ee9d9ad7458cd729617b9ad2d435b618e3938a5cadef4d7f8add14abd742c5662c6ba08393add8a584628b946d15aaf389bd40f770ce42adea3d48fe0d9615ba3bd567451c23dc7ab2cc11c65c5d6c916a2bd92e1bb96912a56f4f7158cd4658af1aebf558af166c12723c96f9b4f8eb6adf53a2727ab2c5a8e35d8ebb1a8ec918a5d8f5a38b3314bbbeadc272678715a56f71759fe8d0b54e8cb0cb7f8cb758fc32d5e2fd46634687aafc515eacb558f71aeeb0d775cfc254e23ad379fa7d937717665864b8dee2ec2c34550b2c57c5dcfd37a8b5dd651ca1ac3351215f9f5eab1ae8cb197691ea2deeb9b8f5418e9b4adc598b3629764247acdc759eb456789d963b9bad929f0955f84694565a8426f0971a55d624459884a2d7e7d7a89bc252713784a4e4d12b3f74ac44e4fa27d76176e3759477ab569b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c179 : Batch (0x2000000000000000022080004009000000000010000000000000000, 0x4104210806108400000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x14314b61852e26c378889ac651ee75770cb4b89962b71305b94c8fa658a9a95b7eb0cb18bac4ebad53fe5b410b8947bcac6b23b42856f5919676dc68a5654b0bfde5c7430b1dfef258cb1de4f7b8d166a286adb0c25ebad51665595d56d9a17baed1c7ed6d86575ab9da0c249a87ed2e9a2133515fc2957add2cbf87ed1d4314361e1c61d8676dfea62263dcbe19ef7c8dfeaf45b888ad65431410add1f0afda6d2c50efead866bf43f686cb0ffa1a848a44c186cd97bc8dc6ff5714d1422858665ac5fb5b2fd16ea29b352eb45159a2dfca08cbdd45659b7fa2e442e34b9a859a6a2cd221d45cacd86b1a2e16c729 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c180 : Batch (0x2000000000000000802080004009000000000010000000000000000, 0x24104210806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x28650f175d28f5f0a1d6ee22fc9fbf6b3351599f96fa6ca450d599a96f56c51dab5fa294750ebb21212424ab418a1a830921315084b0dc73fb8921252fd414425c6485969f2424a5fa82890b0c4f8c3338cf5baaceb84a0e8e29aadca52119a32d6213d7e29ae915da0d6587093024feb24fcaed0e43056b8adc845c96f13252fd0ab60866aad72156c10896bb356f0979e743f62a2f74d94820b1b1058ddfebf451417fd76439122a4d4a6a8705b887697d6ad146068b5b2875d9094353652121bbc1462bcc9f8fd1e709a2e0eb25745eeb6456baff243072865356e6a8b919ab779c268385105759453a55622b09574aea869dc8490a123fe2b3f212454ab41d8d3e4848abf474874b0d42304a1b0d2a2c6835fc2490c168e156c1315e64549fc8409d36b0d4260c248d947196ed90c15af61 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c181 : Batch (0x2000000000000000002080004009000000000010000000000000000, 0x824104210806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x12db19416b85d54d9492da0a2e8ec32822977525b79186c5a382677594d35aecb12d25b1b28f3b599414cc99b5ca0a3747618a0d6c4cd4d94a4347129a6b5d976112150859cb445a5d823544bb0459b14142a3668b3629aeb71325a1d72d27735ac8abc4d1518709a0874cb51515796d04a2a5b09bc93b4a4eb1722770906f11a835c88359bf59e5faac504b33f6128a8fd2127eae522455410fd5fe9b2941d1c828b3314c3bfb5c2e626f3b08b7059ac5fa425da4d60aab1fa425664245c986fd55d1c82a12d716e1351674566ca5faf3adc7c9f97311baddc43c5fb599a856ee35d063eb75db8959576eb3b28b3f2be7b8b8c245cc4eb735908a6dd4ada1208db0eb775a6b5c3f58a564ba84bace975b66bce5209561b8d21187412e25d652065bf6ae1aa831fb71aeb0e83470a68536374badca5fe13526ab1c1c860a2b7210a6d6e52ed1358d89d94b0e12d70b321266aaeb6145bb9451fac5abca4bb8bedc66a09759b34c594d6e96f3ce8a0c24a2ca4a289aa8287986636ef4bb894511ba6ca6eb5b28a084b5f0375516525f5450f7a28c698dbbd6e97719ad7c28f3b11f84a2b41ba92121279d06e75d1218284d6ef05c6a1e315e64d479ddc79ac7060fda6b0c848c6dc67f35749292eb0f252fd8a977084a96bb751724259af3a0d670a113b883ec142ad7e60855d4c361829f4cbb6bb210acd362a5642cdaa1aea33e8d576d76433b056ddb1b5143fd76122275b564add1476d7643350adc3e2b41bc90920e4d60b214fcfd15d828c1ae321938aeb0c7ec56821fb7594d1c7097e4d586414bac6ca0a534bad8870ed90c1460c2596d71095c8c1ad94124e172d589c843f58b29a5bcec343 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c182 : Batch (0x2000000000100000002080000109000000000010000000000000000, 0x4104214806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x1070c383c4490952968156b994bfe6aed12d76c5416f13286edba8c53b6fa0c148bb66a47d3f4dd350bf9a93fa193f9bc569a16f89ce65b0509a916835c89cd2c9baac9a9359b92d83b9d6613952b9d8a0919aac44588b55a948a935428a0cd43a93526b131ca5c4d6b68b52a8452929253594bb14ac92b256539a8a1cd50a6288ad342ad1650f2b3552ae444c50a7f899a8b91dd464d47f0b626aa57f95697248ba9278aa72a514d8aa5ab114a1ad7223f5955cd4a69561894d1c9a84a9d4a5c7e5b39116899136195b7fcad96fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c183 : Batch (0x2000000000000000002080000109000000000010000000000000000, 0x100000004104214806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xfd0bed0e0a56537159bebf62b3914b95d04828fd9c8fd1fb73958fd5a495a3658eff59adcb482858d5622c151a41433d6665bb54a272fd1fb150a928d965b858a357f053e9214543060a456868d2d32725aa08ab22a30ee72b4de72fd4a87b9377f93982adc8fa2a56483bc5fac362d3451eb228f63bd9d630c59b14a0bfca088ad5e73531fa4569a2b32d0c32c6c596d048a9717ece52a504295ff4d9adfe563f484a0c82b5c52e6b131463f5870729aa094b1864f8fd598fd55a565a1fb710a5b0ee3411ff4d9acaeb654c7ec544253318a566e33982875c262b4d03f6c75ba093fa6cd66f9d10710788cae5a2fd07226295ff2112da69711a5afad34326f4d9ac25da1356193528655d35db098a9692135323e47e764ce6f112268fcb4535624fab3350b1df6a61ff5fa6844efb711622a6b332cc152da6873982de44166a28c51dfac383882cd413bbeaae9a1fb390fd9cceeb2566a7730bf55905129acbf68e4d5af5b8f94117d82ce44a5ae26b09a6d7c8da962eb291db21a6a835b162a58b165a8257c46eff5b9ada48a8b320eb17e84d4c57eacdce212f74549ca0efd618bf54e0b59a187ecd45366b6302ccbf7bbb652058bfd961727f187296e32961cd5fb4b22a5a5530285fec3b1d35fb39282af89cd36c654d41b4cb65785 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c184 : Batch (0x2000000000000000002080000009000000000010000000000000000, 0x4104214906108400000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0xf71137bb549089dcae5a83814a8d75cb6270914d79884bce56212f33fdc71512d12d89bfc4e65b0794889b5cf70e1a29765144ed660c7a96f33b95d465b07888bba7c89942113a29d495a89fc2ad7e4b52a8d84bb453421265b8d1696ac87f8ff2fa2845da5612eda5859ced096acb46588b769714aca3cee1232c3eac52dacd160e256c31c252a56cb0c39686598645a28af4d539a18cb3cc9daee3e8d12b9aa120b38fb542ecd5ae8d59ab8672a189bf42aec3106f329644ea30715e57dfe17630eb71383cae5a0a0bce2656ca5bce572d888f11e69bb8e2a1fea51aa7092d7fc1c1774b287397892d7fc4e0a25a7bc442ec5bcddc62cdee2ddd70529a166976594d2ecee08361848b0eb3394468a0cba2ce6761cf2d1761e5924a42edcf2dc8a1cbea82326734b2730583bf6c2c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c185 : Batch (0x2000000000000000002080000109000000004000000000000000000, 0x4210806108400000010000000000000000) :=
  ⟨verifyGroup 9 8 15 0x52a3445ac48a81ddfab967b2c2e5c61eab967808d29d6e9aff0da31852bf59e2844ba35dab90531f50a1253e94d42b165a7c4c98a5c8cf758b514ab965a8c3181fcb2733788b6589f213070489cc021a6984feb5135428b93fa853ecd0a520ab13784e94b054fb2dda3dc20d724c92552b15ce10593a0c7ea2c359464ed16e725a1853514b053786b5083fbd4256f5cb9bd16b11da1d90a1acfe33505142166227526415cfe19cf131a94f214a8cb2c7341a7d9eb31223b5fe0e28d2b6d72e41fef56b884b5d721bc39916570ea42a7d66ed668fd0374f89abf5721668558c2410e896b838b5d662cd630510e28d4aff65813efd3fd9624422a8d95a2d06b90fd668ed7a87eb3439bd7121593d5fa73a9acc09dcd55afd7a88510a6f6583f487aaf433984d68673428aca32a1bf516f559ac59eab1ea1eb197fa2a3d428252c45ef251197f88cbfd525581c66b55a7d323fce352cd59a19b190a57fc2498c949bc54839317f83ca951912e9b8a14f8b16ba3612f50eb3f8d71d7394693716a2d6b7190a5afce5fe2d475a94d715f07f45bad599bce5c62d43aaa49b8e32853e22ab56ba355705a691f046d860b132122ac55a64f3470ab848b3628b12267fcd5eb2b23e444f222692c16723fc7fb1446bd656830b51327f28e1564f186568d3ca7c889fe2c5357a91f23f3f1c71382b5e5a234972b68b03c93f351c8ea5342c3131432bb8cd522a5049468754bac445845cd54a25c9158ae4566721071f2f820cbf1f438244eab108d244b6cb4b9471062cce6196cd286fe2f4faadfac3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c186 : Batch (0x2000000000000010002080004009000000004000000000000000000, 0x4210906108400000010000000000000000) :=
  ⟨verifyGroup 9 6 14 0xaf15a50aeccb0bb7881d5766d50a34608c10832466a7eaac2bcc28d6593112db0cd42bbf576a518227cab6591507f5087346a94c15dac438d9a2b65d5d8bb036b8d76a1558ab296a1c9c6babc9096616a7f15b46a1d5a50aec49d6a1fd42c14c82cd2ec118259aed62f314628c10ad6860661843b9d4331ca85fa0fc2495c928b9a1a0c9706150956fd52884ae47fcf49d17f3513a2ac644b8bf1d4fe036293b8bf09745acc9a0eabf17621c4397e732aa8466fd58889d847b8f77f88984c6415ba5d361243c43efb578a95b26b5727b7590d0c124ab6585188455c9e05c86086bb24946390e63f0832f8bb17dfe3350bf51ac31768985d87379d36124cc5f9314ecf44c6de146977fa2655ca1aaf7f87cd490a2638cb0c7e13193193110f598a5df5333d056e7ab387852a1f5d9095b106ba86b4b8995fd76120c3e16d30f92d0c3585cebb435f8e37f85dafe262d34387cd4fe15ba6d0c8995b4acadc7e6b2d2ae5e489af343adc8456e422b7218982bd9a6184c651a2c4378ab5f88320e5f8cc138af19a3586a114b161a9cb67a2bc558ac588de30c6f849572d33d969feb6b37eb5451852c4d6607358acd82162b35f81756259a2c41c50bf5168335c6bc3c495fb2b618d708d57bfc15eff0c32b8a541c3e8641d66b90874b897989138ca7596e1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c187 : Batch (0x2000000000000000002180004009000000004000000000000000000, 0x10000004210906108400000010000000000000000) :=
  ⟨verifyGroup 8 7 12 0x162bb12e2ed5753562c313b256bb568a18d266da66a5d48f98d31a6b549b8b0dc66250c3571b571439bd74ad9439bdc66a2de47cc6d50b965a469aed26e2af3f27f5d9288b0bbad849eb68dabdf68a3ad6116992d2cb0d14ad85de0d5b908b37bd0e6b1300bb75a2cad8627c4f97449d5628eab2ea459e3c430c61acd422fc4299e2ede33b51d63890bf1772b58d35aafd2621873714671cec5d9422edc77d0af65b868a1fad5a685dae455913508c371bdc60a96516ae4fd45b0c866aff0ab5f859b0c50d969fdc53e27f25196aed149f821c832fafd5665d5c598c1156bf58a468e2ac584a1d6e4f4d2662c68a928adc9d09a69f4515428d0cb7fbb57705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c188 : Batch (0x2000000000000000102080004009000000004000000000000000000, 0x10000104210906108400000010000000000000000) :=
  ⟨verifyGroup 7 7 10 0x25ca55342869ad51772ce7b4312b9e91b5f68ae1050bb6baa682e2edadd74e2342ab5c5471ef4d9383023fd7543211862fdaaf79ac242e35ba18b1162cf3552232d4356c275976fab84d5673d95c3c618a2cad0629ac32ee0e30441d06bb568548a9529219ab0c5293d9aaedae0a59e9e4a68a330cf2ab0c35485190f2776ad596ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c189 : Batch (0x2000000000000000002080004009000000004000000000000000000, 0x10100104210906108400000010000000000000000) :=
  ⟨verifyGroup 9 8 15 0xc327b05186295fa43e372514a2cc8f943928f39eae5fb1505888d9a86ba6b6196c1444ebab0a5a24ab1c7c9f2b63f66b6959b5576156b124a47e6abb01894a835592d23f355dae420b5d92892c14a1bf66a25b0716226b2548c14162577091f4d5aafdb092d0fd58cd6b2b367bc4939376193b49dda4fd59113a5d84586972716123f4d6194d6abf65a16230e0aa12363567630e564148fdc4e23554d46d0c2b2b1618b4ac458d6958e25aafda2979076a86d22b72b20a2b37fa2d0ef2b1256574b4bb4f7a1e0441452a5d8620a9f489a914595cb435f3a1ae49bca349b92e2566359bb450d5f0558dc66b090b78c6d2d5ba2d865a2fc4eeea4ed45abaec354515ab4b9abcc6a93b0cf2ba84b31867693b27eff9adc49d9678d5d88d0b159b04ac88da2a7ebb79d8626236cb1153ae8a3cd523fcf39aa844fdfe27f6182b5e6e10ab3179879ff8d2be23471c6979879a48995b3fe4f890d7c182ede6d58984fc1feef756baec65a35277fbb483913305e656cff6bb840c150b55e68794b176585af5b7fcd67a0f3a2887aac5597e28d4271aed6c1c3712b6aeb56265742cddb7187cf443e7a10fa58c4b56eb3d105679e745ad9350d589cf6c23b42ecc62fe11cfeb367b56ba2eb45135add64b897193d742eb45ad866d6eb3a92b68995b162319fcb8a7e1f3d20e1dabb8995d073b8b3e0b611c8cf0f2cb19a41596af28c2b77fa2947aea7e105a5d6c0a182c6cdaed9a9132ba56f030f9eaec9f8310520a60d0557865c16135d938ba913b8d1420b47b08cf0edc9afef35d9d8ed2e2b097184d6e6b57175ac83fde64e9ec568721 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c190 : Batch (0x2000000000000000002180000009004000004000000000000000000, 0x4214906108400000010000000000000000) :=
  ⟨verifyGroup 8 7 12 0x2fc758f345996af05dc455e4147fcf5c21fe47dd63cd160d273a0c18c92775dabc20d5e5fa8daa8d1fe4169a2845fa8d1a2fcbb43b242bc82924c22bc973c8d60f2af116a13b80b371bdcbe8b0fd1e516166d541abc6484597d063f448bfd5e1fabb0eb19b2447dd735519dcd23dc3366b09054bac9b922ffaec149f859c24a16abf4ea1ac7e9cf110a91eeb5358b5244d3451139e841a75fab917627a82aa5eee343b0c2ed6f1cf8db08cb0b3c6c9eb61ac7eb2c7bad4618fd3ccd55ca8c798fd61a0a0deb920c7d6aacc468fa0fd0e0d2439841a5123ea8cd649ceebb229073f4b09ee56de625d222cd3b2eeaf110fd176ff61c16fa0fd618fd3cc0c27d7eb55666b1fa3c478d6c7ecacee59aeec69f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c191 : Batch (0x2000000000000000002180000009020000004000000000000000000, 0x421490610c400000010000000000000000) :=
  ⟨verifyGroup 8 7 13 0x1624693a30cb12a3371629d329831869d27a30d3a11a8b15e51d466e6550c1430b715c9312633d496724e4ab0eb4f858ce5c29d828c913b2964c69b35b787729a2fcc68b9bac4586a255e9a2976f9a9314dc2bdbd5653452edf355ca7e12ed056d3d46abdc22c461a8436c249e8c3bece44e8f2145bcd34afcf542eb16f57b860a26a4c6baa894b2ea79c08bfcd6ae9f1515dac4988ada185c6b743a6c9c4f4a5cd55a2bccd508b198c84aba6e9882d7073565e873976bfc9ba4e122891724e6fa6d7f8af2a2546ea4dd270af36bfd3eed16627c509e55f05558b94142ae59abd3a445729f678971424cc2bea2ff9cc14516c2bbab6a3c458606f21d22ab14d6793d495dab90c32ad1f67827d0aab59914468b376ab562fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c192 : Batch (0x2000000000000000002180000009000000004000000000000000000, 0x421490612c400000010000000000000000) :=
  ⟨verifyGroup 9 7 12 0x2bcadb0c6195d9ba84619774318621ddb3112ecb88b1164bdfe624f4cd08499576ed238a2945afb54cf30e6e6b0fd6182a8d533a2d62b31aa61845abc52e7ac3508a30ed9eab68b1da27a67bb5fabba187fcf4679095dbb662770c91923251b43358fd15eed11c768d5468ff23a0c7e8ed15b9dbc6863c457e7aed989ad760d57eb0c4f4d57e94d2633d768fd27aed08776cc47ec7d06bb5c8a8945abb3c7684fbc59f4b16219e89ac6768b1da3f5aa588f103f39a84b54faed67070b9588cb8674f487588b17fc141929f829e627d097fb55763cc3fceb4185c9ac2f4f8eb43aec848ae93eeb1431a49c97e7aff82b243fe12cd558469793e8a895377139b9d5c9c995430512e59945558b384864cfc3e8ab17caa9cd160af719a1a4c910ab11d6388a1cf42d906a99ca5c20d565da6a9f82bfd86e30938ababc14ae9439a87358455b26ae2e3512bb3595c25da036c3105619cc2354211b3d888c382b8c585da3b62227f090b36186984a4e9182aadee1d483109598848b12ff41a2cac28a972194527841d14bf4761a2c24f7d3551a21cb30ee43d8c2bd476a9c476ab562bb27a2a30958945424093d6ec65358a460a514a287395b345ca0c15d72bb6a81072b3ad1424454a0caeb361aadfabf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c193 : Batch (0x2000000000000000006080000009000000004000000000000000000, 0x104214906108400000010000000000000000) :=
  ⟨verifyGroup 9 8 13 0x1669ea63511311436f297775d81726f58a8566177a594b89d45532d0a3569773910f064b5e5b5f1aee109f38e2a092e396b1622f31515c810f5b62c4c55b8e22f72562e5da2e5c214b2d628e304196617d5d45a958b137b85d8ed55864d8d62d78782b592a303b769312634717d2bb859e1aa9f62acc57e56262edb0913ad864a1d5b03f5292d4eddb61548d514689b258abb83bc4969432272d1662b6cb1355dd8daf1ba88cf058abdc2cb156106e1658b15db5e7238dee35427c316a29db99519bb2c558c548a22021d237761b16a2e31762d5922ed56d7758758b12adaec92c22c4759627d2a233cb5c62a361067589fdaebb0bcaecd5968c91ab2db085482eb8d76c9226e1aeb15e305159528a511661afc0b13bb0c43b8672186e15f8a1aede2b9898a505f589055053a62828506e15cb0c33432b3c67d2c678cda5e14337072b358b92c54b2575145acc50873acd4a2b676d4572166a513b4fa8444d4a8378aee0e3b421d4561a8421d5641542b112b0793b542b989861ac6b3510872ad63411062940deb150ce461837e0473515cb8596fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c194 : Batch (0x2000000000000000102080000009000000004000000000000000000, 0x4104214906108400000010000000000000000) :=
  ⟨verifyGroup 7 6 10 0x176384cb14abb6bbfc62976314b37b8ff6ba0e2e4b303fb1576544ed6bbfc33cc5598c507162e146a83f62d85770796bc47683caad3d3b5ae4e443c4cd762816a8717ed562851bcd73137ba0f110f76284d59af3153a18909fe9a193219abb5ae29aed8385daa6d5051b557217ec962bdc598c519eb6f313b0d55f94343ae9439abb62709 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c195 : Batch (0x2000000000000004002080000009000000004000000000000000000, 0x104104214906108400000010000000000000000) :=
  ⟨verifyGroup 9 8 13 0x1c36fa988db08b50c9aea7f50aedaeff15f9389f8c327f354c9272b74d64c8454ec20a548d7553ba95396d05ff151c25da725845c69658452b5ea26ac4e5a06aaae76e304eb0d8a175adb1430d52e3bf8b7d4e73137b85dc4c5d94571ddc256b96bb8444c89b8eb6ac859d166e28a266b31f06b5cc4d6ac579c440529fd22c3718d71964388dd86770744dda3144eb5c9fabe10ebb13fbbb0d8a2eca9888afaec5a95657c6297587731860bac348cdea2e37582bdc30711a70b5c62ea65f49fdc7561c4afabbaba1b8c2c5c21625d8afaecfed70af65b860e2eca93146189f5a8c950d56712862b6c32fac44c84fb0c51462a5b885a9bcf22ec97186eb22a85c7517fc145090525b2ba88c3889590cf3368a20ab19dc4461a57510ad468c3a1831abc50a750e20b5156506e1658a52829ca846a843a0d770515a33cad116b352856a1cb14e92d177510bb82ce5fecb0e14c858b0d3a30c56e965dd05aabf03396458cadda0ff33d7619ebbc494b57cafcde57519a830e5b2b112bf0bb79852de430ea38595a36223852d0c30845c6a72b888cb30dc28d0a9b55c2a19cae62632e3fc315ff715dd4457d89bb865d7c32ebe196ff76e155bb8971958b095159b54a8bfe832d09f598a5acd062ccc5116c316195870d2ca5da461dbc7ecb4b8acaec5dae44f8e18fb2d1a14b6f1862fc142e586116b328c5bf2ab48ffb8d7d96e150ce60efd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c196 : Batch (0x2000000000000000002080000009000000004000000000000000000, 0x4104104214906108400000010000000000000000) :=
  ⟨verifyGroup 9 8 15 0x3cc789fc79a7c0c3529e709ac85fc25ee2a4b315259e5c2fd423cd66790b309f7fb0e0aa59bb8c4e5fa272fd4edee3f4bf28b6f0bf459054bb8e6e1fb4115e4b5af850ff5db8c28d117b976bfad95315f7f879cd6122832d7e9e4e195c4c7889692d5dbc5157f8528ff1fd761cd7ee33b423eab6b8f371c56123844e6a2598acce49cbb425c9d32b863ecb7e82c6765457112f3b6788d11a57067a2a0c9a820cae979ca1dc20bf25d065761bf4a6a123fc4b5db0995b5c3ad4d848ff8a8f71ef098f884b5479c5656e303cd1a3ae5b096a83fefb2d768544aecb0cbbee140b2e150b5423f599c93b3ce234527e4ed2b768c3a2846c45396acb44ec285231f9c93b0cad7d4a59caea3357ec4c769fa0898b329e25aa32a8d30c65ab2e19cbf68a2977d1e252dda8d1e252c5f6766bc45db512765f42ede371a596f4269a544aca968a35a5ce57516abf65b075c879c24ff0529e709ac85fc25ee2945ac14f13cc549054fbfe6ee32b27b86acb4312d5a28bb1ab8996bae122d4598d55dbc60a0a30b68715e8334896c24eac31ce06961d45723c44ed77116aa95fb1f096c14e17f905176294bb738a5035a347ebb6a87faed932d7893906f599862832d297057fa9417e30eeb418485da7c82b0e5ad57ec1d8b61 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c197 : Batch (0x2000000000000000002080040009020001000000000000000000000, 0x4210806108400004010000000000000000) :=
  ⟨verifyGroup 9 7 15 0x46aac4f52e7f8cd235563fd776f08d55ccc8895f2beac8bf4394854e537130779a39253d44a64b5d8791923230dff5b169928c309ecd3feb729ab977075a28ce2974551b0c4baee4acbfd5ca195f52e7b456195c57e52464586e33d17656eee6fa5861d6eaeffba8cf11a11acf6192b70ae42ecde2ed5f3394b08352ce442c64aeff0c33357347c3a2ca0a3e19e8d08b279f422c9f459e8234838fb848fb0cca28c45ca45151b134ac57e9627c184de54d3e8d153a0a0c54d3f711ea8b3d7f89f0519f52ea5111a294a7aa3572166891723589747cea2e433b0d068d55cb466a8a7a87d1dd1a50d1907da1d5d164142c33937a3489a8ac928acf0de1166f324c35f83ea34234de61a2d9b29328adc65392a620b45157829250645c1c9e927ad844ebead96ede777f84592937b849f5c8cd0973a9068d55abc4651a599412ac892228d4f8359dc0755f97d864f9f44f8af55a252e15eab0d61b68e9f0af32556414838c58fd65873315b2b22b38db0926de4f51fb893914b41bc84bd84e9c3892b0cf53fc7f90c186ab5f93e4fbad2d0619ec3186bf1fe2f857ccec308a34a7c418bf588b14fe0cd630c3ba34c967cf4298bf0fa09d7ec32fd1c598a2c650512f4b61d6d169d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c198 : Batch (0x2000000000000000002080040009000021000000000000000000000, 0x4210806128400004010000000000000000) :=
  ⟨verifyGroup 8 7 11 0x6a8d545adc61a94187414e8c3061d16569d08b48aae32bf0d5898e74dc6ac4d4a12e8fa6415e326a9d586c507fb1877186839589da592b161b1ca41fe5617219c4e973d458a1a56af116284ff3b44d770719a16237bc458afdc226a8c822eff6308b66d5c25d6261d174b94cad860995dcd40bcd16b72ba6c641571f268835d861cef692ea23345b19728b197b4a0e57296abd439d222958a6684e9126f22c5595c22e76e72b23c54ab167826af595d6cb90ce214753d54a1227f66aad86e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c199 : Batch (0x2000000000000000002080040009000001000000000000000000000, 0x4210806128420004010000000000000000) :=
  ⟨verifyGroup 9 7 14 0x5f9a844e728d82b0c55807506ab5b8ab252f302bca51ae15d89a92d44ec2f14645d8831d6562ec66caccf2961bd42dc5b846ca40fa454182bcb51af170aedea0e74c99ebb83ab461843a3443b0dc25344291b296a861d2cf718628443a35771f3b821e3ee11298fb0c5a53729a3034db189f99ec31f94b550633c296ff9593552b0dd228c95b0c9592d8faec55e561ab4550d762366e2dc5da344388746b0e3e6b05ba8daa14b9ea2ca9a22adcad862943551aaf24a12c879e88d09667bca2d76778983a4ce2575b3b8e941b0c2451a5184e67b43898a528c4692d52a1d06bb83ae411327cad0647c3cd323cd4a20c78a1d93135194b08cd056f5645668225c9ea5b7119d6cbec91066ac7c21c51af64d64848d6d17071d23b8651dd16282af1929f35cad862b72d075509aa132872bd9307043bc42950eaf8fa0c5668647e6632441a8c9a775db145c84192545c1c5fec2f5163233434acd6571060e283a28c503a90a838cd145fd072b358f512e8307d2c8d61ea9941935169d010d16857081d283959ac889112483b90d0a8b46ae5860e7838cc21d5e57119042ca5eae146ae57649c0832b8a111f29d1d0e4d618a16488b1d4285869d07550a34be415134514320e52f520a49420d1a5f61ba556bf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c200 : Batch (0x2000000000000000002080400009000001000000000000000000000, 0x4250806108400004010000000000000000) :=
  ⟨verifyGroup 9 8 16 0x24672b71fe47c96c4dea3d4f192aec4e54a4e6f219b390c2236227d8c87fc85ea1e3431e30f1233992b0c325863ae26186eb08766b24fa020f173f9cb0cbb2724e5517595b15f9cdf40bac34edc5fe459e9132ac8393db89199c815914e067ab1a7c4dd0689ce51ac3749252eb45127a6dc44de8a41d435dc8443d8650ce104941bc577597aa844e8c3276bb788c33c5c6484cd13224ab137aec18622d775d929278c82957683909947888b49d9a917a844cdea50a10daa59cb0dd2b318649e3219aab768bb145938add16671928650c5e686e3abc85ea29aacbd4c374afc5d89cabe0e2ac8b27c5d9430b145cf673197193913ee3139328c94e8c318737061a36733d50c6452e7a38e722bca8ad2a58dc95d60fab11253ab0c2c4fa9d16209ee04ab39618c3146b13ea345993d618a322c51a3562a57488d11a8b1869d13e4587746c64468891c55643d62143bcd642f347a1d754a41c58d0d77217ab2c9692241e423dc489d4488489166352875cf438dd7254389108b274c6a50e37595178a1eee690bb788831febb71a7d9213a990bb48a7daa14c8c9ac71a7c38dd62a27574ce4043c8d4525718a1bdc71bae32c925a38cb61c68b12238d1677648e30e9acb2c3fd9238c8b659dd2e03974894578929d53e4f41a944b5e29cc4c245d64b478b2e3d496bc48a6b898911423e9241990e9941aed86c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c201 : Batch (0x2000000000000000002090000009000001000000000000000000000, 0x4650806108400004010000000000000000) :=
  ⟨verifyGroup 8 7 12 0x15ba0c94908c31ce8b968b31616489f1161dd4ac31734393bb0b265ac50b19291362b55e217e678cf45acc9e873a2e5a12b41d85e212db0d8c9689dd84912ba1daebb76c1c9292561851c4c0919ece5aae35c8e930c748e3488714592ecd5984ec9dcf6b6e938cc95f851b549e9c6c911910f13ad8a6a7ae38d89eb8c8ccc412e56cbf3d64c4d16c362bdc4694a24ab766925156b3719251f44fddab908792b35ae0b3226325c64d98cb45188b2454a38c20e5ad74fc958af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c202 : Batch (0x2000000000000000002080080009000001000000000000000000000, 0x14650806108400004010000000000000000) :=
  ⟨verifyGroup 9 7 13 0x1964c89a856cd53252cf59a0839ea958a26acd8cba40e156a357229441d722d42375b5d9b5ae17707bba367a32450aec44ba64220ead226b90b1c18bb5a842a7e324aaa319a9f90b5e32ed035cdaa5042c1d8ad53b642044eb6c362b54162d75d94d4d572ed8c8c318abb1ab1314d1ae49226d5153cba9ac962cc4768bcc4cf762cae5af118632d6252c43ccc386df13788f10f16ad3452eb656d3f7bcd63209e9451aa113217d0a5153d15f5341b145d97250df44deba57cd79eb842bab56b8a10afd6e7ad75dbb49f971ad9454fec252c56ec345898add853f9b94b11bb88b8dbec35b9ecd64241c79b8c65865d1450cf576e127a518c51061075b9ea958646441962ab65850cf577350831af9707f62aed865c45d8cb5ad4c969d27bb0d4a28c969e2f76ad36622ec5dbcc2e4c55184cad576a5196265765caac5284cd1496d86fa132cd0ad6bb2c56daebbbb85b86b176d728a84a1991a58bb4aeb73d051b859625a1ad426d5dd87128d17628c8b1467d1467765ac45084191aa10fec55d852d468d13a1773d4dcfa7f15b4c890cf4d6836bb0e52f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c203 : Batch (0x2000000000000000002080000009000001000000000000000000000, 0x146d0806108400004010000000000000000) :=
  ⟨verifyGroup 9 9 17 0x78b14bf0679dc9759cac314afd745c8d562cb5e233c51b55da30ced749ac30dd2187415449da535d1aa124a0b54506eac962cb5e20a36aae459afdda8b0b311acb708b30b345addaa12d65b86e2484ada3f2d1e25641636f47ec2f196b8452870a35722e50eed096d84459432355af1708c56188b14a488ad45bc45146f56a35ab8d14a5c8b94382ce5b5712d49eb73d11a22de33f142b7143789434197e1259fd0d7287708ad092ca53f7884f08e1b10d066f6a92527a516af2d61dfd764f42d3296a894b55e34514b296f12aee1accb65626a2b74549652cd0b35a9351c72128a486872946aeca294228a2eec28d9484d5768d8cb55e6f5035663210b16b9d3257893b4f4a6a6a25a2fd72e1acc94abab24eeba57c1771b76dc55d9ec84ad8bb176777188dac5c210666cd4a6ac4a69c258e5c1f48e35ce141aec2cd62a561850cf45d8ad9fd9ab3055d74adcf6fa3369ae36acc5eb0f27254c89cb64208d5dab45053190d3489a360d55dd14a68a6d1ec33b12b5d8bb648c970d069725146186a8acdaa0bb45a941d4a306551d454ac313145a26d50973f8bb28d0ec962cb5e23246bcb44a4cd132cf3585f8a5669bc2455ecf45acc89856e8b3d949392b69ccf632142b9193391431b08741942f192aedda096afc5da45332912e14ac5378831728d5db5411b58acd7e2629ec84948ad4f64211a8b8d9bd96e11292529d1298da42cda28789ab3114699a3729a6835961abd1443a8e29ae418abba2843a3d7e5a27490a64a18cb2910e0d232a2cee1428b21cd6bb1394725246d3a08b949f450a1d9b45014ed2d78da433d0ea586522b6bb2524a5973d10747afcb4724b496d644b51620d6a4a52146cf441a628d841cc65b4d52b0deb07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c204 : Batch (0x20000000000000000030a0000009000000000200000000000000000, 0x4210806108401004010000000000000000) :=
  ⟨verifyGroup 9 7 15 0x1965c8c962a240f7629f59279a347b8f35bacc3d56621442bd572b102e50a576587ab2d1a1726b314bf5b875b8cf73fd92334bf19ab358ab4788ff9a8c54185cb35e605fbdd8a8d2259227a3fce20c2aeb15aa8d1fe315eec9192325e2b156a8c6285b9a4ea3dc62add9217ee30b770acc2edaa7f1d67882bae35f966d57ad145f841bd57617e553fc234aef565bb55a3d4b116ec51fe2dd8ac916e1d709648f17088d1313fd97451767fbd5daadb88f73c672166668bb46bd5e6990ed588870ffc4ac4334ded556851bfc43c25923fc0faff5885d0ce990eea0a3586f51fe2edea0cb9abfd62ad1fec9b88f19c884ae49e8aed066a15e8d6a85da325758bd5e6a12127482b576f1212b96a813d5da35fecb76856e5a74c1c378f10d578ab4be25d391e25f61966f762941584506b6accd4a18b3a0d746299771296a0ac2276a0d6eba187430b941ac32d27f3d468ff061a34cf7150aec5b8b96a88d5dbcdeaa5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c205 : Batch (0x2000000000000000003080000009000000000200000000000000000, 0x24210806108401004010000000000000000) :=
  ⟨verifyGroup 9 8 17 0xf71ee4d456e6b432862b6a33776c245c8c176bfc9d98a51c5166b5b5f99657470d6547879fe3fc19775ae8b3316b70f9e8bb20a18709aba1e43cab30c9a4142959f0f2fd6c3361215d5c54a6d87ae4574aeb56122ee1e2ad06157559aa61c242ae6b0527a416b30fad825c4ba35ab0914226b5746c3d72bf1da564a5cd60a2e35d11a4f4af7d175acc6e1ecba18a0d6476d8450e835d2deae943adcd4354c39a996ff18662996a3c166ef50f326eed7a8d5a69433334d2e2b7d5c7b89bd06df5d15d5c5ea50c5d6774d26f7176d6e6a3dc79b54b097e574aed05622ae56e82ad6abd68a2b6f50ed4c6ae263573ba6e0ad9abb42b51af54f82635b0ad43dfe6aed50b2dfe30c4d6b6b3166c51423b5460ed9dd6eaebf05da84a8cddfecb82c642e612788ad282abc3d057a8a2bd50523856bfdd23d4cb2cc3d57e30d66b10eb19a3255a872f8e91d2eb9baad2e07526afc17c71a19d244aac0eac362acc1416abd61e3ac2edeaf30e219a4b9b86598b561232c98aedfead4c830de20a0d76878516261aedeb0f041d05ea0ce831437ac3d861d6c564c24748f50b7ddeb73d2b7379a8e92b69fa8af58cbfc3d66e3fca2d6c16133aadd62b6ab7fcde3305508ff147758ad19b197fac443e6a0711ac9a8d6287b9f484a1e8d6ab0cad94319a875c85c8b9a1c24648a1355722fbf87a95b7fdee6eab2120f57f9b45e2aef52df5b153b78a0a636fade5c8ebb4fb8c176d51630509ea8d96e17f8afb0c295762b6a55694159b5470c15e22cc4f586c57484faec15c6b4f8a11e26b5db0c56e8a297610bbdd586a5d6e7b432b650465a5c56d96a356b85eb07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c206 : Batch (0x20000000000000004020a0000009000000000200000000000000000, 0x1004210806108401004010000000000000000) :=
  ⟨verifyGroup 8 7 12 0x1d31918a5865a3a4a194338846d8542ff9cc14565732be7e52d5b070d66763a67f6196bd42cd8a166cd18725748bf7692958443dfc5998b2b7abdca0a7e52c59cdc57e8a9fdfde62b7511ee146f7145afbcd8ad5066cc6a22a2f7adb8eea1db93183bf9ef5d4fc1db77949e74ba1c2461d25a895f2be57d678752e7a0c94eab418687b09aa9ba857e27210aa10c3b9939cea946198750acea3610afcaca5942ff15f58cdea33d5c92d186296b9356b7090bbda67a3fc61d147fddc30ef77fadd05ea2cc28d62cb2c295ab6287612be286b72b7fb0dd2fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c207 : Batch (0x2000000000000000402080000029000000000200000000000000000, 0x1024210806108401004010000000000000000) :=
  ⟨verifyGroup 8 6 11 0x62d354378852dfd31283577ac3c95833556c911964b0eb6324b90c55cb0c2958a31592cb758adaaf8317ef714a388a15da1e514abd0e56c37a85da1de709176192712cc648bb46a85562ec5dacc749097aafc425ea55dd6cb58852a847a9d2b10b11eb3f4e8a19fd4b250a152850bd576464f164d6c2854a314f164cdd87050f52126d50847109cf9b5723d5824142a99c2b65533aac4fa948a9d2b96193d1ea8291d761c4a12b643a942e5060dea1468aba842760a7158a7c5094a3d4b135b0d96ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c208 : Batch (0x2000000000000000402080000009000000000200000000000000000, 0x1024210826108401004010000000000000000) :=
  ⟨verifyGroup 9 9 14 0x4ebac56d424e57238487ae6b24e676fd05caea50ec28d768f72fc09d5889d32bb672cb828f3166f714d15737768adaadeebf0a366858c15d64c543276285ff572ee0833cd0c4fcadff4b76b2e13190a525aa16192d12d50aec96ae5374192d6583155e2c32559bc4659ef1982856afc5a5424ac0bf2bb4d2d66f10bfbc8cbda67a2c4588cc65a1c2ed6617ea155b545d996ff058e97895fe56c3add04b08c3ad95bcb961296a2d6f3a2d34b2973d2ae52ca5d16d22e4b88bb2e387c2d2ec72b59870d6478ab65dd7f0a158e76af710f3606af612b69f8bf65d77a58bfb0d61abda687297e815b7148963abd6c51459d5def31186798b3156d515b6a89976aed7e0bf588834fbb4c365d0ca18b1d2c61d6cee5cc9f0bdd2eb677ab894b0ca1e0c2836359b34f7bfcac2c759948a6b2ede46d2b23763adcde1250c98dbca58bb977cbd2e4a534576ff4398cf61ef502958a67bac4deb62cc65a7ede58ccb4ad86f511932e620abb8d0e3629a46ea2b317e50c9f41aae6eed848ab162cb27a94b34e70cb5c9372873959b3c2fec69e846ce68605fe9b297a8bfd6d9b6395b0dfa0bfadc949f8fd6347ed86a337156628a565a7c11b4365ce60a14a52c3fbf572c303d6568d0fd95a949687f0d68d7eae586831435894314a98cad86415093f4a1ce458ab72b4fb2dfee9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c209 : Batch (0x2000000000040000002080000009000000000200040000000000000, 0x401004210806108401004010000000000000000) :=
  ⟨verifyGroup 9 7 15 0xa52b2285c2fd14b425fa212f713784bf60a058bb49d7fc1482c24a089c9439ea7dfefd65884bf43ad3b0562c64988ff4e4bb9e8ed1da54dfee1b7876ca456a74618ad4c8fd48b557e4ac3fd778505db8446c467afd1fa5694ad509d186a57b8142bb52b85fb255c8b325679852b864af1263091866abf4788af24af11d73d9cc158b1313fa19e24149bb2e324567a2847b9136a8a58293f4dec2f10f782c664a1ab2b2c2f10adaee2627aa595c9eb0eb2e19693d07bd0dda35491a6c24ada7b0f988cb226f3131668a12e8c1224eac30cba1909226f718a3166e7961a9458e562e4294b2b317ec1147558f362a461221ea1d6e62d515b9895b4ac65bfc176a505854387a58a1a9dc67a17757adc4e5a2fc7fcf62ae1a0bd48888aab48ad840a532aac770920a494f38787fd062a15bc0d044ddeb318487441556415157a87ad0613891316a9254fe0a712128da187aaec5d97ec91ea598f55fb541ab097a896c25ee1093ba844e2743c4f2a53fb0d8a3fc75c1488864aac66ac60b3913f82c2632e3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c210 : Batch (0x2000000010000000002080000009000000000200040000000000000, 0x40000401004210806108401004010000000000000000) :=
  ⟨verifyGroup 9 8 15 0x4150920b432be2ecbf648f715f52bad863cc82bae6ec5153828bb0c3176f13ebf45cab5311c6506b64e4f342662c59685cbdcac8c52b7af09d6282bc5ec546a45ef112a6a58a108d88ae432622c5968a12f632c8dc2ae4186b9a9b1672fd0c588862bf429596ff9cc167b1325a187a5cb5fa25aed9882cc236be96c45da18794cb43370e6781ff0f53c2ce5faa5032dff3950c167a0c39c8b328ec396bc45290510952e1586fd62c1c20a775b9c60a59cbf441562bf13d828fd0ff7ecf5720e2a158a7d960cb58bb4315fae720a2649c939a193b9ea95facf1e2316224f4a582add663dd1513914a5667337a68565819bce67b05272898a513958a85fe046d667b395c85065775142accf652fd61ba4888b114b56def3d769290c99dd340f770d2eee3f6b73d629370f7a18b1d5efa4de9b390cb0b165a76960ff9cd0c13acb7fd2ebe3deb73d82c64426c2a0851c5fa35fb614c42528cd0c2dc2eccea14693f3a54b617ed06ea56d3f25698d1c83a622aee195d64839577095b3de563847fbde63411fe504295297eaee0e14a17f9d50aec61e962af5ba0ab627619684adfa89ca4878cf2852d1ff1b948cb196a525a8ab0c7fb86835b20e45461913708f714243e1c285c2337ecb682186fd4ac25ac3898b330dfa4594d4c829430bb50bfe62186fd3cc3f4ada272d22aee5218b7ed2cc3ab6234992b69f19cb683611962b705c0a2a41474c6c7ec56d21d3054567e4a4958fd5c9058db865b599e8c53344553e2129f5c87ec5542c310f9e85bcfe33051424fe32ed2624256e7ea642e59e33d664156e50483142456c2e91291515b0927b0520a4889141bdcba176e31dacb43a969af5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c211 : Batch (0x2000004000000000002080000009000000000200040000000000000, 0x10040000401004210806108401004010000000000000000) :=
  ⟨verifyGroup 9 8 16 0x11312dbe883b169b311074158a1fe3b60f7503fe0b398987fce60f7970cf439ca9ba60e4c49ccaca5dbc1e307b9d1e9b632a64b4c8d2e524b54bbc82cd31b79099fb8c789db070bf2e5631913196a972b22276882b2d62213311fb2b61ba4177077892d98bfe9b5f08dbdcfd888ed3f47195aff949094ec5bdff0f22a3d47aab69696de68216f8127b0f27b75276506df2d087d07024f4466df417f90f84d2c3f68e4b48cc267763a6d6c96a62087bfe533d1256a9fe45509c487fc551a25ae90def55b896bd5c341ad92b16fbea77251135bd0465a82c0a761735b2736f89cf69603f54a2dec34ebc62725043daaf592d04505479589d3d64b2d20e3d65b31a99471fa1db1394cf44b68e4951ba1cc6bf6915fa1a7e3a47bdf60a0e17ebd47aba474ce47ad062a2fc56bd43d6261eab38293fbe93b28f3f76c647a8bb52837a8458a95dae1065ce68e51e7e186a513b8397989a4494a8f2ba5bf64a0b3adc65311fe2233782907b1c6c28f8b8ca863d66f3f2863d6524fd3b256425977920f6f8c90792d2e9a107b7d04ba894b870e45494ae67244e7f532825bcbfbf676222c598d34a0aa661cf3be85f5ef872575fbc9070b946c4ede5be763d42faf15dc1ec74b96d8410541ce5fa24b435044167b3f0fd5c89b86fbbcf58b39898f12961a672fd8390f21f2521f411298493f495fb157a8314eeb71ce66852a0ab7628a992241d0d3f10fa180bea587d6dfb7f67acc4e47ecf47edfd9ecb262213152135f95865a7c4f54ab19cb0dd359 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c212 : Batch (0x2000000000000000002080000009000000000200040000000000000, 0x4010040000401004210806108401004010000000000000000) :=
  ⟨verifyGroup 9 9 14 0x10f1831eae1ada7e4468f2d04ee32ed14a2863227ef17ee545282cde33b18a51def3f4ee364a3a47ec4489e0cb7e24b9913a9cfc9dabe20e416275fbc9134eedf4b96d84a18fd1faf58aa6255c276276f1777a862d7c89dbec34b2df3f51e5a43c889058da2acd16f56e9641e8f2d252172a570bf64b59179aba8e948f58a8c518af118a2dde38d1227a8f5297117bb34285c22cc7a956a14dd4afd9282975b61e57130fd62c1c275c22d35b61e56f51aa0f5b48f7b0d4c5bdeb59708cb16656cb2f57e99c7a859bd47ab2d4a26456e56f51c2b96a85b9a4a10a62e50ea5629365b411ce4a5ea3fc8cc15921196591b83bb471a0af720e4b676fda383b6274b0a5d7ef258441e235fba856dfb41b4cb65650c177137ad655f1119fcdde63f416f59828cb7fba4829057fb8c30e6256cadc5456ed2a524a91a0bd61f3d13119e3f57227ab1598c3da6870f1ee7f861c54b1ca5fb2b7496f030d8ab3b7cf462cc53728243d661ab0f62941454abca5fb2b141ad95bba8c5d4ed3437a8c38ab26f09afda49e8212a1c5da48aa135f56e868d20a3a479c4662c5719091771b27a57d7552e868d25a2ede2284add8cf51772d61b14a0941ab8add5e5afd838a08ab66d759dd6cad859d6ec7091fe41ca1bfde20f37ad06134b0a3e2ec257e869bcfe334d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c213 : Batch (0x2000000000040000002080000009000000000200000100000000000, 0x401004210806108401004010040000000000000) :=
  ⟨verifyGroup 9 7 14 0x294a885deb74594bf43268a2cc75d8e0a32482a761213782bb4668ed8493f82bdc569221c542fd5f89ca8c4e90584bb476a122c60aeb0c30af619968a4dc4f947437fbf597190af588ff2b8ff15a75ce6de08d52bfd7614276ca4768f795a744e8fd508f7988f756b557e0bb46a9411176dc68afd0a5468fd50b54425aa2c4a1a95db311ee1762f6b766bce220a5286a6d518625d7e14a186a5c59f51b117ecf4428c378c957225a4e64af125b09078ce5aafd14a3555116eeb26e928bbb7bc6730562c4c27c6aa84456869122682a764a26efd1772d1058987ecec34a0b1359c96c213e245aa304b8d0e0b450d595cb61232c1aaf71ee38bb6870906669ab1ada7b0f988878a189b547f8112d52ecf4586af5b89b841ee4dec283a38c5ad8a5166ab13a48afdab090e119775a18c33fc9bbf67b1519656e122b62fd6f3d87cc682147142285574d84cdc61a9a2ce4b3f1fe44de2e127e53662ed19624af7829451ef41898ff0bf3ed35fab18cbd4425aa142ab4fe0a4442cc75cf53b051424e90f454275ea7fc25aa2ac7aaee0b433f8d50d584ab46a9e63fe2a82cf51a2cd090b12759630cada74adb35ee08d50ac5d7050a1619133c45dcfd62f58c84a54abb0eb27c3b90ea184b24424f55d8f55fb54528a0c25ee232a17a89f2ccb978b0d8ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c214 : Batch (0x2000000010000000002080004009000000000200000100000000000, 0x40000401004210806108401004010040000000000000) :=
  ⟨verifyGroup 8 7 12 0x252a1d1462e533d115a0941283438485bf173f8cd344a70a4a70e5166f6326213fb9c648ccc69a3fca1a6379a28838e165cc44a73b43a0d5c9889bc545bcc69a5e4848b13b6538527e614ed94d0c3fdef31a28cb142ad142a522a18aa522a8da6929253437eb0c8a93196b86820fd70cb496a0f3120e1fac395861c4c61bf48b299ed4c465c651c51e533d8388cb8c285fb0741850d87414a47e833dfabb83cb5721c228f297ec1ca594b7ec648284fbb6124a5fb43659152530709fd35d3092329ec166e4b457870a35963b57ead045589455686f234234aa6750896a349fa866752aee276125a157a1a2b2926244e972db0855e2628de32da09152de96d0487cc430d77baa5a41e37299e846a7c96ae4234ab48896c154283131263435b88ab0d8aa5119588a0bc5867fbf69b5b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c215 : Batch (0x2000000010000000002080000009000000000200000100000000000, 0x40000401004214806108401004010040000000000000) :=
  ⟨verifyGroup 9 6 14 0x11522b610eb82905b0cdd310c56195f315e63fe2a0bb878eb9bd44c582cf4ab8fd82888d5c9d8fda0d6e5a2ec58d145d858bb68afd0b9468abd1539192adcb5faadb08f74244268aed9885fbdcafa9626f7911b5fa8842b3414a8d5c93ac57bc4461ea657f26316829c9530a561a5a5f8bb5151ab988bf47e8eb718fd62c167b1309f1770578882b0dfa4b44b62227e1345084d2e5a52c84d1e8afd105788a528ac37eb16c221270bb6623fc4b57228a8d94a0a19ea559bb45f98a0e2b92cc7fc1541968bb052ac656b915351d737b058acc3b51abb5cd2e722b6b925a30ea74594bf67b0709d7b93f17f3d768a1d04add442775ba8e14326774d2961fb4b898fdad83dcfd89c46a33d62951302ba96158e9b3f26e176ff2ae13affc6b0efa44c7b8cb7fd0eeb390b18989db48e13fc7ec4ebe314fdadcf60b190c5032dff2952dd5fa2b460bb4769297ea9444676c59e8a8c645363337226a9913a18a8cde9a14acb2a6b7c4efb3918a7fcf60a4e484cdc7ecf62ae9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c216 : Batch (0x2000000000100000002080000009000000000200000100000000000, 0x10040000401004210806108401004010040000000000000) :=
  ⟨verifyGroup 9 8 15 0x2c476b268a4167294bf41569d76855bb5ee14723656c326e95c25fa3ac4ee0aa5bb406f17a84579951a17f094ebf59642475c143568a4ac50b55862fb0551612fd62c64252fd51c8286f7e94ba1884a46335b598a58a3bf4a0c26335b20b375f9310a561e864c6febb14b94a0b4765bd4ada624ec8297d7ea32cba183b65b090b165bfc628ff65986fd95ba43a6123a5fe3147a852d15ab09186ff7b9391567ac949cd0c4969abbcde0ae313761898a6ec3050a94ae0ca9d34acd2212965bb48da96f114552d96fda3896bb44a68efd0ed67acc849477eb0e5617d65a52fd0e1598c332d63059c867a3438b14b11722e51a9f0854f87fac43b8b97690c4b60acf46a84355ea415391723d43c8fd972d469050ee50ac5faa55dc1c5f82ad15721faa0d14355e325568b9186b30b946ac443858bb57e3f592ad4b8cb17eb911ac91965f8fd2fd92ad519050ed9285caec12f4b76b2e5ae11d23e92d5c8f556a34176b996a4a44488d7e8afd5285ca963f656c31860ef3946b2c7e858bb4fd95afc1fab16583f68ab15fb253b13 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c217 : Batch (0x2000000001000000002080000009000000000200000100000000000, 0x10140000401004210806108401004010040000000000000) :=
  ⟨verifyGroup 8 7 16 0xbe92995bd49dc1c4ddea1fb1983d1c222f7064a8de2fd0122d55d8b161ca5e2f52fa2c6fd9482ccfab188c668a3f5199e884b550f1eb150ff8aa34789d225b1325b0f7aade835b2862df7d4ee4a4a495c9417eb194c6483ab76f12b8c91983d1e8a4a494bb4ade067a186e915b7a9d38950e834b226226f5928e910f92bd7122fb873fc21ef592d043d70f45094c1e8b31a194722674ce41e28d1e2d59482ede38792d15fb5328e07eac6233717f7ea87291fa83ac6222e379c968a1fb299e894844d3b290ee7430d09949c428b095c9d2b70799fed5a2c66635f07993b74c459a20e14258d163329445fa3a458c945d8c96598c27e0e3a4a9c1e4a7f11174a3457e4b1976889cf4a19759da7b190a527b9f8984febf13a9c960b51 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c218 : Batch (0x2000000000020000002080000009000000000200000100000000000, 0x11140000401004210806108401004010040000000000000) :=
  ⟨verifyGroup 8 8 13 0x1da7e85dab5ff2911b7b9fb1127a4f6ea4ee5a1faf513d7fc6509a594725a466133bb1d3420f3d27b7d1c67ea4b8188883bb4c0bf4788c3302cb7ec94b7907536c620f772361e2d51fee1d0dfc958c0ac60f47babd6523d4589072ec7ab151af10cc98b119e94d5d656f72f25deea664bcafc0dea32bcbec5bd8489a52b142bb16e2c4deb3b1bf6334504f61f7dbb851ef745083c95e220e3861f254b5eb4bbc87bb147faec84a76a6a8b7f0e17aa7b0fb7d04c1ae6cb87fa763f70251462d048ccef1b7928a2fafd156e96267763c787ecf49b8f70fd9ec4d8ac927a4b6972b27b0faf874c149bc1c96e5c4ee0a83e3c7fa4b0fb792d1fe7ecf41faad488fd52c940cba1c669620b251961e2e38dd0c78a322b4bf89b171ac920e41d4596878b0d199bd8c9ec3eef51 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c219 : Batch (0x2000000000000000002080000009000000000200000100000000000, 0x11160000401004210806108401004010040000000000000) :=
  ⟨verifyGroup 9 8 13 0x78a821869cc1e8ae1083a82bcd15c33120a20ac589876acc3fdc33983cf40a592d2e267f8c5232e93fe0e1ff3d061cf6961873d0ff13a9c941637775cde0a27ae38790924b1317662d2c336133779898b8c4e60b372624c5db07a3d4425af12a6e9839311195bd9b372624a41eb8394dfe577517e7a82ee4b4b83de68a52c1e307b9d1c98a8e4e48397f4595ca69a20b371377eafc3343f69ab9e3e56e903f68f7b18161e9b2b6193115b255d89d19a829cea51fa0a56795c6f39ac4748b9d3656c359c1ea3632a650d2d3234b9492d52ef22f73d1ee44d9b311fa30ce31fb439285ee23919e83de7ad598ca44f58a64d639481eeb988cf476ca6637d0bdb0cbbbfa22123370fdbbd0e321ef4798e068a109a291a62b8c848d528ac3789297e8bb3f5db072863fe524b662e9191109bce7696684b1e467e5d5251e288e44425ab31a2c669a1764957365bb50520a5128a1fb4d95b244f6ea24455a74a528a98a7e4b770fd9e8a544d8a3f47ec957616707b1a1e18b790ad1757e92da5a9626bb30ebab8e57530e94259a4ac92cf5297e892cdc89a1f3d82b0cbda7a444ea22274bf4196b988bb54a26f192273d8287eb0c71b3444dfacb1d271894bf596a509f26ea195c1c44e7a1fac36593744e56b392ac6a35f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c220 : Batch (0x2000000000040000002080000009000000000200000000400000000, 0x401004210806108401004010040100000000000) :=
  ⟨verifyGroup 9 7 14 0x2bcaca8e19345948b970bf44e5463fc98c25da42484a85d651433d464fbfc1dd464f53e6b05c9c68ab37e84de0aed0a2a759a3b61256e0af71221519bc161218697166ab08d61ae68afd5f884bf4758b316eeb4ec158b190af588ff568fd3fcae1db090ff70ce6de3fd7622276ca43b5ee3de569d1ee5d8f73f656d55f89eaec23446c467afd0b8adde62c5da2949dbb495d6c8c8a52e2b388cf5fb4514650b54444f17b852b85fb255c93d2824ee724c451b864af1424789866abf4789191d73d1222ddd6789be730562c4c355562c58613ecb2ae0a2ac66b0c2ae564ae62d5166649ab1128a30d098ca4b057b821e12ab22244e12bb798bb33515113057f911414294ad55b2482b0c7b89f2ce0ac578b8c4dd61a692b968f7050e2626d541456e86911fb619289fd0c488bf2cf122c49fa56b37e89bdc49faff69a1d142e37f95cb6120d589b149b8a1588b7b794744c2fd22c5161a3855da6b7436ac243168632dff15a0855b54bf05fb5612c501877f7bd6e121ab7f2b6356ff3d87d0e62082cee4a4fc2ed5b2d89d844b8fd495724b5e35914a3fe7a4ac9e957adc4e5b4119656e1f3170828f4d84cdc668f7928e3a6cfc5691378b849f94d98bb4a69e62f67eae68e0d6970c389a84ae504a08ff9fdbc4c6875bba8a1122ad78ac632f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c221 : Batch (0x2000000000000000002080000009000000000200000000400000000, 0x40000401004210806108401004010040100000000000) :=
  ⟨verifyGroup 9 9 15 0x4542ce0b370c584cc40bac5618b3798ff8a88d1d6c582cf4849437e85ca3455e8a9c8bf96bf55a3b44e58a798c538e132d9885cbdc33572564a8cb58a10acd1c613932a3572c57bc44a097e6285152e2951ab98895352c52911092a546ae4326a6c59cbf43ad3a162eb3b5423f58b059ec4c2eca3c268a273457e89ca5af114709ca44675961bf58a0a5949c2ed988ff176272a5a18646bf451672d8885fa860aed03fe723fe53453898a6045151b395cbf67b071ee2b484ac47bcf5da252912269d2774d0fda18f72ea889fb13a5861a23133f6b605ca8c7ea762711a8cf58a29b51302ba96158e9b3f1762df36545864de9a44c7b8cb7fd0eeb3909da58f7ad8fd2963f6873f166163437fce6be57cff1fa3ae7313a8cf60b1922258c8cd6c65856d0432dff43948949299fb0d8b757e859c442c5feed0ff445da15b4b0b1619ff397ea94838c37eb167a2a31910953633370ed18289a76fa2a337a6ce4628c5cddd62dc65ac5ff3d828a6ce4a6a133714227d8a7ecf62ae90bb5693d106c35f8ad172b11d259c147fd07124f4a38d2587124266ef320a4f65229420c629f7488acf54d9b90f131a6d8c78cff2e2533d53712c362830c584abac706eda2c2465887cf537cb830eb232e373d52cc4898c33fe36163131fe44dee849c4849971e3a989a368b29a187fc5441e8b31105ac8ff989579582eec2f189cb5c207bcfe0a2e75765c76a82bb1475ccfe134d8c947504b4a8a30e57151963c70a56c3ed856662cb404bcad862b73b67ac69b19176658b119b2b7985db2c3c576b3678cb17e8314abb05d89d6252e7b2b61ca5faf5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c222 : Batch (0x2000000000000000002080000029000000000200000000000000000, 0x401004210806108401004010040100400000000) :=
  ⟨verifyGroup 7 7 11 0x3342750961c149894541612d5075cf42ce722867aa582905263096a8ff41464976f3262504c37ac26867f1aa0624e2396ac255a3cc7fc55059ea34589928489d156890bf4695b66bdc58bae0a30c21cfa1f4773a90531ac5eb191763ae123dc5057617d7ef56a87ac14828a52ec4f882bc54a7f1ee78d7eee4313112d3cd6dee142cd7ac258610989aede6c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c223 : Batch (0x2000000000000000002080000009000000000200000000000000000, 0x401004210826108401004010040100400000000) :=
  ⟨verifyGroup 9 7 13 0x13714225345328384f238542a55cbf42b488a8c64a8427d5a757e8ad92864e649d26e1624fbf686ff82866a1256e0af713782937848a1191afa445c9568d192ada2bf57e15e14244d1592fd0b7758eb4ec158b19097438ad15eb19c8fd3fcae3fc569d739b7882bfd761db290ed7ba747b9763f4f795b557e1114698665084b2c7f8ff2370abb7689ca121447695ceebb08d88b0dfaa51220cafd508284a6af15e2ed4a50cf51ad55c93d0a0cc65a307391462b6fae192bc44c65b091866abf42ec75cf46a8b7759e26f9cc158b130c128c2890ea13288905a348cafd528c50fd5098a9919a518ed31542651964c61e4660a4167e232b325af389a743c53a27d420b334a75c22fc5346a5113e385425d589f4212c36290921331a185092d3e975c2050d067b157ea96e21fea50799ab3d87cc48987d7ec646a8bf354fa3b66218ad5a086aaf2a51426a9f69b094887714a0c334a95e2830912968e4c5197f852a0d3acb106504356826516e83a98629137084e99430cae8323a5c7e8c341aaefe33c60c4c4bb54eeb315e33556186834e88ad05314c89d1fa6b13a7d58afcea2dc98a941975ba1d044fe86a082ae1337b7884ace8ef30c1a2a622ed318cbb444d32264ea0ff98a6416189cb532752b85124a1dcf1899fe5d1e228e4a25e327558b8449531878b72832d8998917e50712c50b4d6e834384b555af5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c224 : Batch (0x2000000000000000003080000009000000080000000000000000000, 0x4210806108401004210000000000000000) :=
  ⟨verifyGroup 9 8 14 0x20ab316152e0a42415ea1368af44bfddacb0c57f8a199a53716733c43b612f7598ed14a5c8a576851a958aff65ba4798a11824755843cf241912b915614a83225722770f21f3d20a3558a2d45d61ed5414ff4326d6d66042cee6a27735adb3c55bb4a3c14234ae4ec52a3576224832aee2ff157a1943cb93d50cef0f65bd43cc0cd59cde6aed19a315862bacd76bd6122ac50d59c1cdc2aec319828cb2a62773398a335d09dcdd4bc19532a73199d84544ed9e85d6373d7a89ebd47ab16635b7fb5c175aea6b0f135ad866d048d619450795cd75ab0927e32c89237062ef5b2f33b4feaf057a878ae475e5c3c4f5ab9dca98eba39353035bab8cd74c244d45b976d5849357abfe624442358af72a6546b69a8ab31532354c515a56cf29fcd62aff1532b76f0bb6a9de1e16ec50bb62b54adcd5fef59e8336ae2ee8a506baf51d6186f511ad5428d514262a35764d46abd59b092b627e58676f52c2ebc18b513fb8947a2858d0d33aebd6ae4ed3f272536769fd84a2839aec39d5e775b7fc163219a162cd1564d51ac3143a0b55eb090cbd6cade0deb052a230d51151b9d7416a64d86ef5b558649628565bfe6ee30f50a2c15eab5ad8e9056234e6215313d4e925b0c74ace36414f51fe7a80d68d96bc462bd6b6710b5438f51fee346ae576176c51395dc1462bd59707 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c225 : Batch (0x2000000000000000402080000009000000080000000100000000000, 0x1004210806108401004210000000000000000) :=
  ⟨verifyGroup 8 7 12 0x1e22873155dea3c44c69af5cb8f10fea19319ebd4ef0f1d258c8d8a52ee7a30def317a93d8a8cd0a2d858af127e30cb14fdeef51761239565bb632ff076b36620b93dd9b317187586191ac57fa945592d59bb5d23dc1975d13b4d98bb4d51c60bb28a35e62bc56b25eec58c983137a6ab64dc52d6d86304cd76ba4314e395852acc61b8eb6f77ac243de122ee822344dcf167986b3748245728d266f52772565bf427474ad4a5618eb295822ac52956d70c39b85dbfe7a2ac1b49ef5176ff8cb8d422ec5db247899a46d4a23576c36283c5ae0cf78c95ea910f22950607f609a50a294c548ba5662ae9dd842375b84bd47a95174cdc236793b9423d5065450b250508b120dbc4ea0c55a36721569d1daa1848f599c659705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c226 : Batch (0x2000000000000000402080000009000000080000000000400000000, 0x1004210806108401004210000100000000000) :=
  ⟨verifyGroup 9 6 14 0xc37897314361d65577a8f113120e9a262c3acbd72e3c42b3419293d98bd4ef0f163236058a15971b9e8e37bcc5ea1773d8a8cd1429fbd41773f7a95b1873f62bc4788d79f820f06cb33672ed8cbfc57e5658d1b2df4d9b9410f7abd148a8e93ccac99656506f5b7cdc3d455dd2cbb7cc6fe16719065da6beaebd4f7456863b47f8c176cac7f8bbd2d5a2837f95e143fc55bddc639dd33119a335d20bb46b15e6315ee2cc2e34bbbb2ddb1916671860b0d562b4a10e25daac9e30c6289938d86f70619fe9aa0ba506f5adc24274fe11af1176c9628c108510a7f8dba423285588b174b2c488991669161b14ee24af141842b242ad821da8558b2c32d6213d61ba56ab316a0778dcfd86c5388315e2d715d849ae7bc644296a244c146ba4559ae106ab59bd4082850d62a8ec659c5622341e632cd5588dad40ce4342aacbb61b8d4305276a0941196788f15cacdea0b1cdd66cf0ab1e32b59b0c2e51a11ab90e2b155b2dd2fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c227 : Batch (0x2000000000000000402080000009000000080000000000000004000, 0x1004210806108401004210000100400000000) :=
  ⟨verifyGroup 9 7 14 0x1e2287312df5955dea3c44c506f5cb8f10acd064a33d3d98bd4ef0f1d258c8d88dd0c177698dd6e7a38def317a8a1cf62a314079a0f128d62bc49f8c34fdeef51e235e7e11acb33672ed8cbfc1dacd9893707f5698a56cf766cc5c6314ad885958cb14ac362bfceb0ad182693abb5d21977f1562ce9a15aab74d6c356ae56e82a2cacac8c31fccea36e20e3adb542b7838dbb6d25643cd746097369bcd0ca28e91973119b85b7941286b12c62c73b592c6e9adcddea13b65dfcaf82ae8af7bfaf32b183769ef4318376874d343a6fef53cedf370536c6771ea711ee769eab1b89570c5c6d8c7a98b5d0f3629ab7da0876bd4c50c6dc6aee91ab7598d6e330919a274fe0fef11325d90ec96283fc6c10632294b174b2c4c8694e8c9438c346b14ee16613b1960904578f1618cb52b150610ac9304769ae2b7431af197a842ac5d2cb042ad5d2b3388b51617fcf45870a2e359237519e885085609fc10ac352a366ee9109a1829586f1303099bbd4515c656e66106e332e72606131950c1461a76256f70bb16361598cb5693750d0499bc5ea2e49d9639b848a95860feed66acc28562215434ad5610ea55cb2dd2fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c228 : Batch (0x2000000000000000402080000009000000080000000000000000000, 0x1004210806108401004210000100400004000) :=
  ⟨verifyGroup 9 6 15 0x1e22df41056cc6ba21c4ea0eb2797a8f119af5cb8f126243bd4ef0f1d253456e4e30c2ec873cb2e37317a8a1cf62a2b6f11d69bcfc748cb335db398cbfc566720d5598cd56895b0ccd50d05ea11ab90913c59e1e2a561acc5892d5cb2dd2fd1daa68cd718a18c3a09415e5432b748cb0ed65ac475ae6321fc43b34d71971919e3f566e9568a532c1975774b8c8cbcc2cc71a96b6f762815aacd6c9ecd137b780a4148f542a52e586236b376ba430dc629ab3186e3adbddeb0919a2d5d224443b258a33c8dba42c5d2cb0f16489161b14ee0d76198b2504ec64e92098ac141864aac2aad457b14315222c4b5315d2b323216646a758221562cb38830de2d70d752838b0c52b3d6608d8d92596e913778855cde12f51092c5fe2c5571907132dd2186f12bb099ba7a32442ac632e350c1430c46aedea09152a7ac3748c315b8490922b5b74aac3ddea182ab16a424fd52b0dd32b41843ac43dd5ac908d7f8792128d6aae436a7e1fc8352897106b52ad423d50922a74bfd72c31423150e41482a843fe7ab946aedc62b48295a7104eaace22954227476a84713c8ff25cc93ba440a152e32ed0ab76bd4388ed50c145587950bfc8e2947e9c6c93ba1c415fe1d61db397fc16324147fd05ea8d1860a5a68a561bd43d55aed8487a9829d1d2305eaab82898954769eaaf1da3d54aa37f8711417aabc7aa75fa8365931151b1a7f371e646864ab4fee311a0a561bc58a156468bc7f0a52362ae3509890997a8ac52e0c608a53056ae916a5289ead5c71541c14a89632a377ad89bac74d544b1e5cc620cb130d379f896bd46596316d420d2c341c151552bfdae31 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c229 : Batch (0x2000000000040000002080000009000000080000040000000000000, 0x401004210806108401004210000000000000000) :=
  ⟨verifyGroup 9 6 14 0xbb2cc565fa3fc2eeff051fe49d394f60aed1724dd41849394f56f7fbf632cb21e7b850c14a09ef2b418b928f414ec5caec30e1e172d566850ddb097bcac62d19b794127b050c584bdefe18b0927b053bd6d664b424e9bc169b19132879ff3114a295874165bd4425aa4246abd59a122ff21ef59e89ea7616f3fc5bac60632ff16e2ad2246576464f2f58286abac66acc245924e50966aac20aff35aec4adee07fa09ef09233057a862aec468831bb2dfe4f44f6be7f1625d8bb5bc65d62fbf87fb5461bdc88cf48c8bb628f5658bb1185bbd450bad222948c98ab7162cb7fc14ee454355eb090ab27b717a9194f5397fc166ee319a24acd4fcada7f3d5c9192333f22b372972d03b5eacdadcc612454f119b4d22a4c6128cbb5fe3c475cf49ebd449cf5a394728f3f9c8eb1d662b8e7b191d6788852c706182eb18af148c960ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c230 : Batch (0x2000000010000000002080000009000000080000040000000000000, 0x40000401004210806108401004210000000000000000) :=
  ⟨verifyGroup 9 7 14 0x4e4559092b3392b719a6c147f8b53ce224e51b82cf42c37d82a2a988abcec58cac9d9092ae8f3196841c88b8ec3471667a8b38389cc157371d4c30d667aa0f599e83d47ad668e20f61a5cb482a623fc64c16321eec388cf6b6055df60b390ed4660e3d60a56dff3d9b9c428f2b1ee852567fa69072567f96852b0c56badc630cf5192d75586bdec559822aeab30dc6eb159af8e33c8c918aff7b8a3b0c45531a6d5c7ea2b3974caefe0ff9cd348acf47f864c660aab9b8c530ce316a324e65b1663244eb0cf26b1c660871992d73caaeb6832225a911222c57e852b0c425db197a8ff15979857de72b9cc4483a224458afd3d67a1daff030cd6f762b8c7e8fd9e8c31313baed0e58c1c3165656e7af596ae44f62a4e42767319829091394f63305758ff186589371867f97da1ce4628b1304863153b3d52c15d2232ff14a324fb09043ac446a95d249d3d8cc15da50460c144f53acf1728285ca459aed1dabb0a21728309d41bfd8a4b48346a95ea28f2b22a1629d82cf422ae952bd40b941d844295c5d8ae4f5724cd3b7f178ed266b78b17f9d4ef1911a619da2c33914b216ef3d7fc1dfacb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c231 : Batch (0x2000004000000000002080000009000000080000040000000000000, 0x10040000401004210806108401004210000000000000000) :=
  ⟨verifyGroup 9 7 14 0x3f42e67a7adfc92892dfef632f3162b8c82925a3925a9882d1c23331a3c1d2ba6d8ca987bcc6f2091929374f496a4eb1bcc449393f49f231925a4ac789ea77878f70e3799eeb1888f726f6f84cc69b5f0f78884f696414cb93c6441ced1e25d93b74c16f249493ba70311a68426977722a466123de776f12562488b1519b7d343d6ee3fd0fb7de6835b26e96a62065c164f3d19a5597621f25c48ff468ff19ae916f879eef55bd06b64ac9dc954128250712becf69651c92ce430e2a43e4b411ee41e4b31a99474f42232da390fa1cc6bf691fa928b91724b5dacb8390924a2ce0efd3c8465db0724a3fe0efd28625aed8394b32dfb832823f47e96a7d88dd5620a0d6e12f51192632d8484b662c588b8dee2cc5293acf0fd5292d88b0c29707296a0cae5a17f96caca18bccb6566b256eba6ae47e825aed84a7566588971fed75cb2dd24dc2dd9b489fa1933b84c6450efa45703392972d1ea888a3cfe324e54bc18b32ecfd1865dadd232582d84588cf30c162b97e861c6e0a3de564144713d425ee58e0b7fadacc529fa0b167bf50534b2dd249465cc48a9e7417a8b50facd3150913d619ea0c374ce64b056b91b19f470e24e45c8c552c6c96504fd2ccd6c30436288d1fb395c82bb14d63c47ecf566bb133619397eb2e0f59 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c232 : Batch (0x2000000000000000002080000009000000080000040000000000000, 0x4010040000401004210806108401004210000000000000000) :=
  ⟨verifyGroup 9 7 14 0x7a9092af19658f58ad04a5874d658a4cd5b1d257ef34b3073bb08c3d5c1ef73acd1cb096188af34b296a3d06560f73a62220f11acd1c2cdee93d06632d2662136f4163635cf712e2adae41566f510559ba4999ea2cd977b9d2e31114660a187694fdd33726907317311574310f07f3ca95660c38aba5432b16f82cdc2bf75cbaf6464a5cacb628509142b30c34e94279358d711233cc13cbd5575b418295d35b0abc1449ec315c3da457e861d38b159afe5eb7751fa3b69644435e13198291130433e0ab3142b174de4426323f4749197ed1e6f6f658f32c43b60e212d58cd2c848addbcaddf4a1da6322d319283157ab344adea212f5186e33bbdc2c65a0ed9bbf47aa87098a861b14ed2131588ba5734d16fc6887c17023d461c5465860adf1a49c5ce4f810cb58cee8f05b094724e30cb950bd450dfe11af37ac5682294ed11b49eb6ff0c3a695b2b3970b77f9dd4b0f98898bcc7b9e6e31db07061b160e30c65ceceb82ba622414c4d3498a4f5f26629b0593d6e333d1079890f799072630f3490f1ee7eba6b23f4508a9ddf3ea599a7bb0e823d478c1cf76a87ec65da2ccb711b39b0c142419d4629a6c2f12963de9a29b3f18a69b0c660a30ce320ad71d219ae9598cd19b056be24b0961b1891276b23dc79b5d0738ef61acbb20c3de5b3125a1e6b55cd672ec513b788f79fc662325 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c233 : Batch (0x2000000010000000002080000009000000080000000100000000000, 0x401004210806108401004210040000000000000) :=
  ⟨verifyGroup 9 7 14 0x99c14a1cc44b897468e38387ad1e632d061c15c64555a222bb629051c67759cf48a9fa5f4749d43d50798a85da176c51769118662a7622514bea0e0e350b0e333909cb0dc6628a2b0d673d82dfc2962219eb376907425ea1d2c307acf54259c6cab8288aa5c74c4433d66ed1d210959ba461bd63655c14e23143347ac14589f43eb152218aa3186731fd0ad7052c15fe224731126b6189d9ad8a1ac52b0cab66b8c5591183876ba61241cf1212e982acc773718641de238dd61aeed558a11fa74ace56105325af7b04660aa1618b5305aeeb2be38cf232462bfdee052b0ce6b3272c574caefe2cc64b5c1af05748c17adec8a8b31fe7ab15d32b9b93d464718f54b4ff7b861b1431496b374cac578c930cf26b20a60861b8c4e992d73caaeb6831fa67884bd48489ec1e72fd5290910658846b0e12f5a085d85dc1e72fd262a2c242572d84bd5da1db070bb469faa50f77193d61848b8de61d30773b1622b922a2ec27673198290916305758589519b95f585372fb439cc15d24649891574a330923307286162cd8cc15da28f2b09cae6c3070a6c26c24ed6112b16205a8945ff197e898ba4b11560751ddd2a561d0419aab7f831d34cd84bb4a28a2c266e96c15eacb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c234 : Batch (0x2000000000040000002080000009000000080000000100000000000, 0x10000000401004210806108401004210040000000000000) :=
  ⟨verifyGroup 9 8 16 0x4ad86832cc7e90520aff21249c349435113b3982bb426f5128bf632cb18614187cf57625b413dc2860b374192521f414ec98972bb076c25ee4664a504294f2425221724a7ea12775ccac62d19b790520a4ad8b09bf8244b6b10ed7bc241cd77053bd6d664b5450bba290914393bfe9b1916276cc42336f7fd0596f513a1967d488ff14187bd67a43c98c2479c459a27aff15657f16eb21ef58288d50c9ea67811115988488d82a849cb14e22d2f549488cf5721058cbfc31bd597850857f850c660ab51624270288843176732783faadee4d04450af70897bc242ae1214259aee0af50c51d94335bfc463132b11946852b0d06b50e62e4d650d562442250f055d8f359936ae3fc8cbaee617bf865a44871ff8306aaee1e88cf461bdc2c49a2ec460855dbd45dbad2229462adc58b2dff053b8f52124567aff0ab7a8b1197397fc166ee30a55c8ab66864ab48cd2c28566cd848455e24554b4d162a58c51c7159ed042255656d96ed7f8ff1d73d27af51fe2ccf5a38ff3adc7191e23c4f21e70616eeb18af148c960ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c235 : Batch (0x2000000000020000002080000009000000080000000100000000000, 0x10040000401004210806108401004210040000000000000) :=
  ⟨verifyGroup 9 7 14 0x41418af124f1182b5ca2a5a3d47f50e37071fe20af5928f758e322c7059bdbc315417a91913af565899c147fcf5c622b3d13d63637436b862d148abfd0927a4f446596ed3c6a3059b85162251633331772d24a2460b1b1194468a162beb5e823fc849057fe34789d363a89441e2c55d8d799861882a35778d8d9373a6c64313d26711a88a30ee8d1928762a960f7725a25b054669a4f64e29b374b6121ea83aec27b7b83d1c176e35c95ef3a2d7c518c5598a2c4430d8a4265692d84caa87415288cc1c789278cc1441e7693c442add2a1919a0c24f2059dd522b1147968f5494ffa6c143fdc61cec583cf5764f45167b1128b41222446665864e444b0c9cf24cec74dc0dfc74a0e2972d2a2f16b8e319630de307a293d0e91d2cb82c664e186e945493941c0c65fe4b411abbb0bc424ed5a294d82c643fdd27bd05ea1db0728250686e9145107bed058a49d41a1bd4829923b5761ab4d26f0559c661397 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c236 : Batch (0x2000000000000000002080000009000000080000000100000000000, 0x10060000401004210806108401004210040000000000000) :=
  ⟨verifyGroup 9 7 13 0x12524a125a6dfef662b8c7f9053b89143c20ea677131a9e5dc60cf7eb2ce31e7419bd4496a32076c1e8b47bd896d1c82905c1947c4ceee626ecb1478292578b8ede256d741c6b89eb5e7e4ae8f835be9650547272a0d0c84a5a4552da0bd4286d5719116686bc9e5b31054596fd25707a290798c96a76929a4c6e61458ccc43f6723f6772583888d4c7e91165492e0573a8d345d68aa6dfe56263531fa1facd20ad792d442fa446a23f4edc8c1d9b459bd8ca39432232d9895326379263699e931262f51e241e62ed18a49492da438d5731489098ac468a1314f44c6f32d838bb43efa4246694b5da3307d0bb49eaea4de4b0528a9e94592874a9492ae435c66b8d22f3326ee196e919a9707d6694a9158c46a238c66a3737137bca1ecb10f989430d5878bb84cc5ea0d57aa0f31c0871adc66972ed0fab188a4432e0a4f53109165ac5da2a2b51065ca9586e9076cb60e3d5fa3c43d6627787cae9b5f196848f583a222453b25b0728aa8bf4246ee122bb32e0e3d4ffa08659227d88dd562232f10ed8cc241db1965bf4a69392fb2da8909af8ed0b965bf68f07a58c507ea95863fd8b7f1ae39d8a4e62a2637b083cc70f635bc88d1e9ab91da465fe425ea46496bb5facb748fd0c574cac7a8f50c9a2b561231622e37b93b137b1df49b8bfcfc2ff6f9db2c5bdfb378cd34ba91522a2ae777d34ce45d9eb2d27e7a92d29b3b3d4f2192830a55da27060f5599c6a516633d629d48c960b61 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c237 : Batch (0x2000000000040000002080000009000000080000000000400000000, 0x401004210806108401004210040100000000000) :=
  ⟨verifyGroup 9 7 14 0x12b61a0cb30ab7e8a121249d394f60aed28e598c55c8912de517fbf632cb1862153d5d9053cc8488eab21e2e4c5a08b97bcad0603aa4572bb14151f16ab21e33dee4664a1bc83141848bc9e9dd732b18b466de4143564e25d8b09bf85dcb6b11aa5cc241ccb7053bd6d664b41627942cc493c6425e1225e32b910a3fc56e131998919127bfd6c8cd1e86ab65bd430cf22336f119b7d6e660632793f33a445b8b165a15d64f44f5eb430f519c33c657bb7d6d761068abfc2863305109a18f55088cbd6c21068abfc488ea3cc268288e141ff3d58a2218c430fa39a949e20aab7b9341fe0a33b411eab0c16325989eb0c0c7055da458a414a12121ee8d38dc4156ff5cd068617bf82edaaf5044cc58621596ff444a087bcc5aa14ac30c34bb55eb0907f2ed862ec4618c50976eb4883263262adcb17fc14ee0992de9766bd4849159ebfc2ac51613717a85bb15ff059bb8c668b52a29fab73d08d35b357222af322aed0abad986335daf5849153c47a9153c48abd6b619af5455c7411e2263337aa2b4d0835c864a25565fd1965bb5fe18c75cf49ebd47f8b33d68e3fceb71c640b6a1758f10faeb48c960ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c238 : Batch (0x2000000000000000002080000009000000080000000000400000000, 0x40000401004210806108401004210040100000000000) :=
  ⟨verifyGroup 9 8 14 0x84b8c9cd0cc2a2b4525a4b6721eb31a2d5c56a624ad319c8fd20e315c7054c45ac467b5307acec96ce56a22b3911b83905445c73da99074c4839c73da3859c1c9e888cf56ee3a2d84568a15d8f73f5920bb46b1622273431426498b3d82d6499a623d47ac1ca3cc65a061c15d2b3237070b3618ff3d576e39ed6c88867acdda41c9f858ab68b097a874b0c6b85bb0dc659c6c57aae0a3047fc54768c37183055b097ad147a8e36485aba4f5618ff62cf4e22731909dd05c7151398cc1c749da4ade71113f7aa8a3d4c58ac243a5662dc588c35bb8c4f5d2b38d957051dcdc5687312b52ba47e94a2adda82bd56635c1d27159ad43f8e93c9ae3d512a522a7a8791fe1ff153c9754a3d4b514d8c8619ea160aa16184c5da2add6d722a1569d82b8d921af19232ad9ac7a97f7b83faccc374cad8a8321220d078c911222c57e859859c24fd7bc65ea1da186e37b8afcade71120e8898afd3d67a1117693d425fb071437bbd68ab919a2ee2a30c42ac4bb82909042ac63305758ff1391599ccde9a30cab2c67b05749192c274a33092122134d4f633052223fe33077690533c42a0ab1044cc64e8cbb42ad0a10aab589195c88d1f59b810ff0c12daad0a112ab48855c2547971123151abb12e43d1aa57a8a3cac8a8ff82cf4a0a5696a12f5041d849995cab9332b857678c54bdfc5e4ccb79d4ef19048b167a11a21ce5195cc1dfacb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c239 : Batch (0x2000000000000000002080000009000000080000000000000000000, 0x401004210806108401004210040100400000000) :=
  ⟨verifyGroup 9 8 16 0x4ad86832cc7e8afdfcbb0b338942ed19e55e0a31572122c51da64a25fefd8cb2c618a12257630c7e88eab21e4b6822e5ef2b418b94ec24572bb21e3b5ee4664a14544c24465fa51612775ccac9390518633e4e7f3c8911aa895dd6d663fc43dff1518649d0f7fcc44b833d5a5d19a3b55a7555c241222acc74d84835a1d622c4a2a760b1965bd4264fa2f7878a8c320af51053790c7fab53a1eacd1ea92c147fa224ae131548815c5613c2198d3a2355b1eb435d8f49990584c64f22dd430ff9e8c58c93fa2905446b222b2b2b71984e142860aa0ad43fd4a75943ac8418c6ebc5875a7ab14473e232ab7b9341063fad41754a4457250d565657630d664dab88ce7475d66e618ab302e612f53fd122ac79acce23b2561094891146ae4a23dc50cf2ff449ac4617bf832dfef5089528eb48c147b85d8892456f1911248c960b7d1096a8f1196ff829312127f20b197a9e4ee0c566bd4849159ebfc618ab213717a91913acb177b8b15ff059bb8c668b524a3eb3446cf5723143356261844b35daf5849153c44f66e4c5379982da248aa96b74112b7892d295ea8ad3420d72172895595b65bb5fe3fc75cf49ebd47f832556893d68e192ff19aeb71c647a8f13cb06142eb48c960ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c240 : Batch (0x2000000000000000003080000009000000000000000000000000000, 0x4210806108401084210000000000000000) :=
  ⟨verifyGroup 9 8 14 0x673f8f54a570af528a35b9745a8c3529b4518de1763c9fd4a7d146378e91fd5671161424ae33cf31863cdab4b358cf5d8f51ea7f559d43a96e1eb05186f71eb3b3388cbb4f5354de33ca51562acba6714a559bc6b8359cc2863fa596deab741867bd416deab71aa176f51daad589bc0def55ba942d8b95d9d4ee2dc5bb54ab0f55da9a44dda1e6b1569d46a90920ef1226f5589bcfe2b4d51aa19af35cadc1fd6a33de2738f56aa941db058c8f5838cf15a6b78ac546850ab7683995c66add46564ed38462d046799a276f12ac3a3a4f3a887a8f523b3c66bce4e19eab5b9a441d137887f7a91520e7acf5d2c327a838f389b9d4a8903a66f09035deb3d32c3cde17c195766f06f16ef37a8b16b9ad460ed9abd41adeab7314ee196d716c7a871559cc2ede22ece6a3196214619dab5748c518670bd68277448f511b32cca3555e32c1adeab73150a770629e67535cd64247ac4d76a33e8f51ea5b19c731863d5561eacb2d8f51072a8dc3b86e790f53b96e96b51ea1ee3ebd56e32cb62ac6b9ac7683bd0dea8996e96850f56790718a67c4c6bd6cd633d96a302fe27097690778827b13709bc385ae637aaed06990d56299610acd588f35b8212ad5b9ac848bfd6deaab398c52dc8c8f343eb6ab1e2719137acec769132adeacb2d896c4c3d60f3d1aa5896f4331632dc25bd6e3ccd5186ab3f8f51aaf335d6e9697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c241 : Batch (0x2000000000000000402080000009000000001000000000000000000, 0x1004210806108401084210000000000000000) :=
  ⟨verifyGroup 8 8 12 0x18b0504ebd5823d59aab1096098a25c7898c62a95c3411d23154ae717e5d8bf2ecae0f2570ae15dea7315a39cb621e275e2f5399dc7a85d15c5347e95cb6e9275e27f6785f0be731057a83d4becf275e27f20a0cf56ba5ce274bb13ab9789dc769ea2e59a9731882b34668fd5c8653343aafe0a2b48f817dfa67adbd59e730658490521205d2fa75e2cf7a9fd56b10ab24f3d5281fcc574c15e21d31315b23ec582d8dee0ef250fe5cc4c8492bb199a057789dc418ac20d567f52ba5fac3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c242 : Batch (0x2000000000000000402080000009000000000040000000000000000, 0x1004210806108401085210000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1051861624d7a99c7e9e26f07eae54a2e4cb589dc529562aca5a587ea0af5339091dad71561566761bd4e68307aafc7a8f117e829bdaeb1358348ca418692cbd5567f0a21fa1d0174aac35cbd461b5cce1ea3f465ab5da09ad782ac4d5378cf19ea5073558114722f0fc1e92b2a8e6ab2e99c355560361d4ba229554a6f418cf1ea878f57e884358bb2d9bc2e56216d867520a3a461976397ea94ee3d4678fc668ed3ce120cef587aac0e936b3d62750cd6a87ab3c3997635d9aed1e24f4f1a893784c15626f3fa8439c3a46928a0c5cbc54a19e6f39cd72ed62a315a3897241487b54d22fc7ab346aae5625bce32127e81d612f5b1cad86970f33f67a10961bf41966382b5dd241437c4c67a0c43e7aab0c33b8258750608799d86a19e85f2ac0765d114ce832abf46585f2ec3a60acb268c118313109589dacb3298dea10f2fb5421e977ab0d8a99 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c243 : Batch (0x2000000000000000402080000009000000000000000000000000000, 0x1004210806108401085250000000000000000) :=
  ⟨verifyGroup 9 8 13 0x258ca4acea9d1e61eabf315aa0972b61a643343d61273cacd6b11d21e6f51cc561ead5318e33a4e2ab0b915ae90569acf2186592b4eaf55883b4cd569d43a83d5aacd569e5561e23b0f56b8c31e2d715a0c389ca461bc4b2f5589ac4140ecda8297c33c0ecdb4b7e82787c95eaab4e9fc1742ec679fcae2bc2baecbaa50e91fd56711562bc178f2bb1fd4a6d14a176a57387bad586755083f465bd47e8fd7ab846bc1586751e265887b2dea1bc314ee5d1facb5ca9414b2fcf2f56a87acac7aa576307e95c6e304ff4b61aad3a56c8285065b137ab847984bb55eac52263d5961d30918705629dc339c23147b9eaa8b868242487a26f56a98c7e9316b8d71e6c58985298a6512e14b709d47e931709953ac321e1ae562b4c24247e884cad50c12b761899318485dcacab7ed05ea1d1c213a753ce823145f9465dbd5aa1eac51e27bad49d619153283 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c244 : Batch (0x2000000000040000002080000009000000000000040000000000000, 0x401004210806108401084210000000000000000) :=
  ⟨verifyGroup 9 8 14 0x7bc144287748bf40775292e3ec523282882b0de246448c45e6d71096a9311da6ac24a0bf57e50498a83097b93f12f3b82bd4509122446b8cc4cb2c7e88996a1228433d62918794367c4c98b877bcacee09a294c678a44a14187bb34c3042aad9a61bd40ea915bb143d4fd55b2d2e5b05b5086b8dd1213ab706b16d428513a3f47a96c5b9ad32891878f89d16978c9686464f5a087ac9c5cbf67a913b8568f152833d4a5f55a443b596145862d95ea10be17d5635cb91dcea1c2619d425a955e0799e492a506324aac6e9d418298ae2ac559bc559d50a11506a10b707aab56e633594120b8120b2555a74fe0b8d6e87092132d0fd2f95658c643de7a61ec230d723cc5fbde531309ecef061eb470c384caf0e1ea82b1519b1c7d2f4b0e2448b107e95d5a2147925a95222c46b224fe15e0ba6f0f2b950a9506bb1277e9058484ec645099a5cc242ee0af16b905256f77194712ed508e3de56ab27a4adee2ed7f7f050c259a294fd7bae47e92d8287f1fb2b61882a75ab250997b8f7a08bb504d250496b3daa35d2b61d6dea73 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c245 : Batch (0x2000000010000000002080000009000000000000040000000000000, 0x40000401004210806108401084210000000000000000) :=
  ⟨verifyGroup 9 8 14 0x3a8ab7685d9dc7f7084156e6f0a2388f51d4619825b5b9dc3f55620b89227273f4de3b5053a9fd0a2942eb0cbb176618ec03abf4d72b619cc7e9da1bc1e576a59e83f5eac396ae4338fe21586ab41a840d2ab3986b3b833c58cf60ae9105748ec4156e2fcc66b0697aaacfe0f561aac968c3a6cac30e561eac3559cc4e4678775ca94ab14b412283f9743f84b3ca94285ea7561d2d069d1fa2e4ed6b8ed17dea082bd4ce2b4beab09d338cf15ac52fa9433c7bce4119c5d35e34b2d8a51ea6955add060b74e8b1569a44e8ed16ef5509d4286525845bdd37d82847dfb3910562c443cdeb31a68fd4144e8e987a0c5d986a19ea94ee910ca448f51ce0e22b9ad12af39844dc2f5035afdea7d0c37e8bf7aa4444e7a4f5fa853ba64488f55b95620ab75f8990feab6187aadcab1c2c3162618829ad6ebf06b5bb16c62149110ab10853d522ab1eac303aa456ec50fd55b2cb62c46f186990f59e95c314d62fc3dd4130e075bb16263d5969d1ea3856e58ae447dfa196917aaae9697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c246 : Batch (0x2000004000000000002080000009000000000000040000000000000, 0x10040000401004210806108401084210000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2dcde1dcba1dc559ccea16e6f0e23f46196d6e771ea5287ab3c288a526884de3cc7aa13893a9fd0a1766f01d4d72b619cc3782ebb4b716ac33a87f2ed4ab91ee3faad06a10349ae35d7eab3985f88e6b3b8ab27221f31a6cac30e5630c2fafd56730be17d56414773a835c92ab0923ca946e18675096a557d2d062134106aa96823b1055b83cab45fac4c66b0c321f417aaacfe9d01fa84d62622de569d3b89d1ae5a8f5579cc5086f4e96a77448a69fa6f050bd56e7742a647e861bc5ae2dc7695d417a816d5ab719e274be19ef533aac2747e0c6411869d338fd33c56b14be0c3209356ea5418ad0b1568b74e9a4232ed5085ba853a751da20af54e95a9914220b13749ea162e91d2fd6183f562ad5d9961873d14c4185320cf2690fd44505a6d6d8aa53ba447a972244355eab7122ab668878e196add7e09d3faad8615a691965ba649e8f52138714184dbe2a18b3b9fa14558ab61a241aaad5ba0c2b5961d4e33dd9a16e7562a44b64dc426c241673151c24a49dd857e3a4a9d858b2d3124add220b8930d8a172b18cd36c61c2f50e9828a113b2d7a9d47a8635f99699062c4c7ab54d6354b6b70b633483b54d6b1082c7dfa1058c996917aaae9697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c247 : Batch (0x2000000000000000002080000009000000000000040000000000000, 0x4010040000401004210806108401084210000000000000000) :=
  ⟨verifyGroup 9 8 14 0xea7685d9dc7f708829055b9bc388fd1d4679865b5b9dc5585108a4d378588b924b058d8ec2fc76ab3a9fd0a2ecc301d4d72b619cc3d56a175da176751fd4ab919633cce3f88561aad06a10a111cee1dc355ea2fdaeab3984156e2dcc66b0691fa1a4925f21e295fb257aaacfe07561cac7a9aeab03dd7f4718741559372134195d8c0972b12d7ab0cea4b43b8fe5d19612c92795285f119248dc939fd574b41a74284de1fa20a5b7aadcee28435662385ea773e8691ae3d457579cc8285fa74b59686ac24f5989dd12990ed6b9051fa57505ea2dc282f5339050d72eb0d3aab19e1755e3f4cf09a5b3382525d1cbd43cb1462b0d6ea5418751fa4dddaa10b73485ba84ea9d1da17ef560882a7af54ea647e8573c8fd1facf32dd232c4a6864fe7acf7a82dadc7194d8aa53ba44558ab8795f1ea87c543f69b5706abd5fb2d959091e76f0c5958c318ab78c71f448b741cb479cfc6587e99cbf0f2d8ed27b1141427f193ce9b09161c483d656b76291f70cb4829097ac3e962831522a1ab6f8c89dc7c426df19add36c697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c248 : Batch (0x2000000000040000002080000009000000000000000100000000000, 0x401004210806108401084210040000000000000) :=
  ⟨verifyGroup 9 8 14 0x959051ead55b9050318ae26f5589ac4144d20b257aaac5a82ed4a571561765752974f23d423882bd4e62514a2acfe1daf5398c4186f53996cea0f2658f720af5619d4628c53ca94a08bf9585f0dc2f9e4414be7fa585fb5c3fbd4e6ab4ea0c1eab73b87aadcab3f8f56287f0fec329408ef508e73339053faad061fc3f475176a53b8753f9040a08e5eaa5288a506b7a83b39adcba0fef50d535ce625061bd4e65b3aa0d421061ceb93ba9450862bccd6b751a1421506073569fcde16c83023add06733a87a9cc39a147f5587f03d4766b3fadc35d063f8471bc7fa58f50f542a0ce6ab4e8f51aeb7518ed07771bdc70bd428d967abf54a891ee1ea7d7090f8287eca49cc14ea1ee508cd5696c7082b6e313629ad6e2e43a830e8275c2bd43d47a8f57eb34d6795882159ae320a20a7f58bd5569704ec15e2062bc5c2444d25b5b8f30697ac14608f566bb55614673176738cb1eaad19632e52fd3c9dc5d8fd6583528d8a10967aadea83528571fa19af356a5c415ea20af50bf7eab52e19a415ea63559cc32d3a3c4a2a4a4c61ef508cbd4c61e4aefd569dc5c8ad6b8789fa89ab433cca9d7a9fc229e2114ae3f478bd4fe1fd3a022bd57677519f56291 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c249 : Batch (0x2000000010000000002080000009000000000000000100000000000, 0x40000401004210806108401084210040000000000000) :=
  ⟨verifyGroup 9 8 14 0x4f562e904f60ab1748ec20a6961882afc17586f1589ac335d27aaac0fd2ba94f202bd86730e6312ea94558f72b87373bb4ea19628afd41586750ce8887ec44f2a50f5619055087a97d96ab4ea0c3f877105349fde24c43fb0c3f4f2a501b99d86ab4182ed4a789dc3a9fc294a229435adcba232351ee82bd4ea835087f0d6b70be3b87e8d25141a95468516e33455bb437883ab4eae15087f12d3fa0ab71da0fe830d2e982aad3a20a5127b511ee509546688361adc3b888a7506c522a829cee152a242b85f07ab3cbeb12dc2e466bb5ae41482c64b774905212b97aaace615a39bd4828e1788114563ca7478ab5626305fc15622c55a691fa4f60a315ce1fa7950a94ee3c462a0ab70f24157eb11fa3c562ad2843dd9a27b5120b4374884ae5eaab3f850adc32dda28aed07aa84bb054eaac30d6e1297a914c32ee7a3d42ed42577e825768f51eafd0e73bb153aa541a441eee966874b2e0a32dc21cc7b8a17e8a10a17ea7497290cb9cc14ea2569d96c44d8a6b5b8c106b2e87eb855a730c30f189bd4b62747ab34d67f02e5facd359e56220ae93d4798ed74884ae5eacd0cd7487f7ab0c428ed38b2d5697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c250 : Batch (0x2000000000000000002080000009000000000000000100000000000, 0x10040000401004210806108401084210040000000000000) :=
  ⟨verifyGroup 9 8 14 0x2134116e3b1aa105789a58619b070de3cbf419a6f6bc15626b0c3788e9828b71eaa184aac5a82ed4a571561fa5752974f23dc528e615c73189747bbb4ea03fbb6564147b857c25ea4b619d419ca210f95944f2a50f56197e658c332e122860aab4ea0c52861aacce18c373b83a9c4212ab1d8d5359a4fe3c43de8b0914afd14a3b8ff07398424a2671ee3f54a174ce3d56e8305b3a84b3dd4a771ea8485bafcea7f5087f062bccd6b71cea551a14568194d2f35b8789fc1eb416aadc5b8f53f8d584a0aab4e87a9ae410735693a6f1ea618a35b9d47b86f109289cd3a3faad420fd82d4484cc4386a25147ed46be20c7ec96c3af1462ed1141e0c424e7708fda691388cac4269a21622e918a56ce17ad054a891c211370b16824141d2791fea6cd558224e15a93a69012d3af594874ce60a750895a9054eaad863d4c31ea3d53acd1c220aab6187a8a697de66b14d7aaad9a7958a5c4b93a0315e353709147ea0a5d1ea25e22695b892b0cf30f566c14334feed5582b96e16ef5559cc7ea0a2ecc3508bb3143f60f25739dc2ac82e05d221331143297a9ce0af295d8a150469658519dcb762874c144ebf586835285515c134ba3355a971f40acae19e792f8ed0d65d19aad4b820acd8c98d56731ce10732ab46597e9d3481e49a24e795d8acae0b6cf14a3f55abb32cc6770ed329560c66b1ea82aad3a384bf029114c6bb087bd556cf569fd6291 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c251 : Batch (0x2000000000040000002080000009000000000000000000400000000, 0x401004210806108401084210040100000000000) :=
  ⟨verifyGroup 9 8 13 0x2ec6a9db09106f712e2e3111ab3989bf426e708cba2bb612226cb7eab41ef099590525a245fb098fb1419ab78882dd7271c45ee38c58bb60a4a452c4461a76c517e196722a2c582c4dfb3d0b14b866b8c96c4e12335117b894bdc35cff09768a0b150f78cc418b057b8c535de2314b91e27ba0aa1418a11724e90550a0d0a2dc65a84415ee43d0578a74445ee385faa54482ddae1569d82bc433622f30ee3f862bc6262ad96fd48c9484a0a0f7619d482aad3a1db094143a905558c341a7435c849ce4158a8d0a4250511320dee3de0a9d0fd5ba8d124243190620c32d62775187355bf45d8ab7ec1522226f71fb1105b488bf1facd42ac465865bf656c320a10584bf596ab4bc6452861bc5aa0be189fcea096c4dc2a52acf22c444cb605b5b9dc899fcce109679fc1fd4a6aadd06a1428f74146189657a0c505ab131425ba8c3f878d05aa355fa24a7b92d89bc5c2a54485b0b515f2b2d9dc73039c24a29e2af3b82d97c731dd467d05f1cd462562fe830921f313ba14338f121257678c51e2e15a8b73cd462134116e84cc50a834c85fb54f305fab5c219a28cea5b0fd959adaab728210ab96aaac4b6124f49ecc61e21298b5656c31133a83287e95e3ecd3c82f9340d6b73384d44cb64142ac52e27aab16192895d161298d4c50c50d6f69a2876c26621570519efd156534aebac26320facf1761467da69e5e2b115617c60ab4cd588fd70d0522f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c252 : Batch (0x2000000000000000002080000009000000000000000000400000000, 0x40000401004210806108401084210040100000000000) :=
  ⟨verifyGroup 9 8 14 0x2134509112288bc68afd21215689b2dfaad25a9b8f30f77087773a942dadc7b8a57eb0e3e14af10a548bf60ec51390cd94dd5fa274898a8df6862754d9bce60a3c44ed22fd213378aba4798e318af3969413cc4bb36123dca2c24e176cc484827587757e9435d45dc89d2ec2bece42ad2241d634d82c643161e9484b59e61bc458686a0ca5fa1869716b1b0474baad963f48510b0927ea089110afd8cd357228261976f10ee4b8fe07fd4d0e8b29898708970c524a64cb2d1312872725a98a9450c1452ca59e19f4576828450d85e32d4c5c3531e2262a52e8a51e2c53865a18a997eb0c18ca508962972b770d0506f523233444a5b112c5da0b5528c573c45e625c34d6ced1222a74b9c8264d6c579c45ee25296c1c46e625065b0f12d1e72794c4dea5142ed06b90de428ab568790c35ca1562970a594883ca4f231632386829125238a647397e13b67ba4e62825fc4c94ba458c66969d7e83d6a6ab0a11fa9d1221fe96ab2e891274d2c30852dcde0cb4e98c562368583ac60b3d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c253 : Batch (0x2000000000000000002080000009000000000000000000000000000, 0x401004210806108401084210040100400000000) :=
  ⟨verifyGroup 9 9 14 0x18a992c43ddc6385ea73056c7d8a1634d04cb169a43c4da0d6deb630c52b5ee79882a8319226e17ad2c7a8f51cc6a8f57eabc1bcd2134d639811113959accb3ca74ee42513176791097a8c5212f5c18e5461c2f53cce7071c3d323dc70bd4eac318a359e644deab74b9f41d5421ead5569862e42b4f2354eaf55882e4f2f55586182dde72d7aa221e2c3829ac0ed057aaad3a7f03aad4fa18aad5b8a518b25c6b95bd43d4f30f1e62964a465db114153a0339fd4a5716e384cb176b9529743f4ae156c32e9c415ea5619f4768fd658175869d0c339aadea755084eb1498b5c508ad5f89d62c4c504792630f4153a2d49d558969bccf02ec378bd532830fd14359528ab2127114644626fd76888c4c7b8ab82bc433e0af51965290567bb4299db77504d218a9918aa57384960af12129cbdc275ae0b6c54c84ed0d4af5618f12c2fd20a14b3d7ec4ce31e2988a142682f56aa2414a58b2cd717705768668cd7188cac573110d776c25e628b050bb4c6830f13218a34d0407a6955b3d5a4c4b129b1976c25ea264b10ba4c832e6e655287aa9556830ea314f218a75196a518a3154b293285198d727714a2e626505ea7f15a4ece17a9cdfa91 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node276 : ClosedState 218 (0x2000000000000000002080000009000000000000000000000000000, 0x4210806108401004210000000000000000) :=
  (branch 79 (branch 144 c224.sound (branch 154 (branch 44 c225.sound (branch 34 c226.sound (branch 14 c227.sound c228.sound))) (branch 54 (branch 174 c229.sound (branch 184 c230.sound (branch 194 c231.sound c232.sound))) (branch 44 (branch 184 c233.sound (branch 174 c234.sound (branch 173 c235.sound c236.sound))) (branch 34 (branch 174 c237.sound c238.sound) c239.sound))))) (branch 144 c240.sound (branch 154 (branch 72 c241.sound (branch 66 c242.sound c243.sound)) (branch 54 (branch 174 c244.sound (branch 184 c245.sound (branch 194 c246.sound c247.sound))) (branch 44 (branch 174 c248.sound (branch 184 c249.sound c250.sound)) (branch 34 (branch 174 c251.sound c252.sound) c253.sound))))))

set_option maxHeartbeats 18000000 in
private theorem node277 : ClosedState 218 (0x2000000000000000002080000009000000000000000000000000000, 0x4210806108401004010000000000000000) :=
  (branch 69 (branch 144 (branch 137 c204.sound c205.sound) (branch 154 (branch 137 c206.sound (branch 113 c207.sound c208.sound)) (branch 54 (branch 174 c209.sound (branch 184 c210.sound (branch 194 c211.sound c212.sound))) (branch 44 (branch 174 c213.sound (branch 184 (branch 122 c214.sound c215.sound) (branch 176 c216.sound (branch 180 c217.sound (branch 173 c218.sound c219.sound))))) (branch 34 (branch 174 c220.sound c221.sound) (branch 113 c222.sound c223.sound)))))) node276)

set_option maxHeartbeats 18000000 in
private theorem node278 : ClosedState 218 (0x2000000000000000002080000009000000000000000000000000000, 0x4210806108400004010000000000000000) :=
  (branch 84 (branch 126 (branch 101 c197.sound (branch 89 c198.sound c199.sound)) (branch 130 c200.sound (branch 136 c201.sound (branch 127 c202.sound c203.sound)))) node277)

set_option maxHeartbeats 18000000 in
private theorem node279 : ClosedState 218 (0x2000000000000000002080000009000000000000000000000000000, 0x4210806108400000010000000000000000) :=
  (branch 74 (branch 116 c185.sound (branch 122 (branch 160 c186.sound (branch 140 c187.sound (branch 152 c188.sound c189.sound))) (branch 140 (branch 98 c190.sound (branch 101 c191.sound c192.sound)) (branch 146 c193.sound (branch 152 c194.sound (branch 158 c195.sound c196.sound)))))) node278)

set_option maxHeartbeats 18000000 in
private theorem node280 : ClosedState 218 (0x2000000000000000002080000009000000000000000000000000000, 0x4210806108400000000000000000000000) :=
  (branch 64 (branch 146 (branch 174 c170.sound (branch 74 c171.sound (branch 84 c172.sound (branch 154 c173.sound (branch 194 c174.sound c175.sound))))) (branch 140 (branch 126 c176.sound (branch 118 c177.sound c178.sound)) (branch 122 (branch 149 c179.sound (branch 155 c180.sound c181.sound)) (branch 116 (branch 176 c182.sound c183.sound) c184.sound)))) node279)

set_option maxHeartbeats 1200000 in
private def c254 : Batch (0x2000000000040000003000004019000000000200000000000000000, 0x84210806108400000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0x16f7b8b7bdeb65be9efb18a2ce864bc62bddf7050cbb78bb32e9e53ca7b2e0a2accf196a3172304f295177ad8b8dd69ea78cbfc9d83bab731a797351c61b2e862e5730bb315324bafc29572cb96861cac4a9521e54ecbc3c3c50e1e0a742cec5bd0e9e0595dd4c296735b16e296ada9d82106a75dbfc676e34fbb84f676a181bd8a61bc6736f7b8a5282a70a1cb576618a330e32832962e6761735ba0afcad9953cede7fa5eaf13 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c255 : Batch (0x2000000000010000003000004019000000000200000000000000000, 0x40000000084210806108400000000000000000000000) :=
  ⟨verifyGroup 7 8 11 0x41c1579dc3e2b43107a09139fd542e4073a0d1e8698dd6aa0c6a355f2b28294a868717e6585beb74137d560e21e21ede94d5626ad15532d2b2b6264cb2ff6fa7a8f31878b32765567f7514ba7d5e272d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c256 : Batch (0x2000000000020000003000004019000000000200000000000000000, 0x50000000084210806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 10 0x41c838ff5dd153b087d0e2a55c7f906afaad04828b35d9455f94112b46d15620cb8ace54a2ac7529489a5c8794189a9d82ed175a28b8d045c69755898abdc462e875587cb441ee20c3b89fea7c4c506aa294c17dc1d06087b8c4c29e2632e36ff5dcf42af775c6262f2ff44c5ee2644d63719a94f29e5dd350a75ddf632ff2fa147770b90c39146dd45fdf65307a2853941bebfc11b775d97150d39506af132830f1390ff37dbdf611aaf65c1eaaad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c257 : Batch (0x2000000000000000003000004019000000000200000000000000000, 0x70000000084210806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x8a964839074568741143828262cb7fab60f450cbbca2a1ef390f72cdd6261868d18607fe56f28d9ca0c30d1b1d83cf42eb1da78b7c768623b434c67253c958fb3fd777920f31a28cb45429df620d961948d52c1c14ec5468bbaedfe1629908d5cce5e3139edc453c7fcfeea1967d13f89a0e8d9e90f10307a389cc3c3033f89cf44ae0e4bd2d87d1ee60b34c994899135ca145d907b8b1419465a254a264d512f53a0e858e8cca278d969345290e2948383a2a4bc14eb142b563a253133fe5a7d09fdc62617e57a0e0e5d49f853cfc7ea1ddc12954d150707be887aac97a26b98e824dc54796a34879538394341e3a141a7c3c9fc4c65c1d4e28cb715641cab4b8b12ad4ec123223626bb15314657a360ecb7fab6df55041e3b43bc9075f4a790541e8779a2855c7483a5f7928a18187d0e6a0ab878ad64e0e83a0df6aa50c41e877d20a196ad83d1414ed58e941356f250489c56fb55b985e6df4f21e0a394c4e5a26451f1ec3196838b989de63b4320a8384c5970756d1411d1651b41be8282a787a26cdaeca0afacbb78a2c1c64452e7e83139484b6870f25265c1e8f55ba85cd0c4769e25c41edf1da1d047b82ae8698c3cffb7cd43fe2a1974344c25d5aff0e243e86abb7d543de0a83d16e357 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c258 : Batch (0x2000000000000000003100004009000000000200000000000000000, 0x84210816108400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x2e5e6d51e67fcd4799135c8c350d04227575dd6c798ff42d842e76f9f8ff5b8f3bb8142d5a0c4c9f82e5aaf3a0bfeaf5513e628ab07353a7c9512aa13160a182f31477185baecc39c8f317e62a8e6f053ed742dd762ac509f6bb0a72f88d55d0ecb588731f7650732b96e4c446d0562bb7995b2fa4d6f3550aaae5e7411e65b8a75dbfc18a5fb2853aeca22a56e16ef158c4daaad1f62aa33d5f6f0abb7d04284adab85092e56dbe6ab17f9352ee38edeff0af1bd1a4eeb7136a93f0c5b0aba1622c5aaa7aaa7c1aaa70ab3f5495550ce458d6c2df2faad1e0acd0ad2828dd6c32c792a943651d62fc95d1dee156799e66f5d84879d5c79d84a19439bd74156b354ce60a32cc31764de6ad58984bc56ce6b741165958c3bbd2cae88d65d5dfeed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c259 : Batch (0x2000000000000000403000004009000000000200000000000000000, 0x184210816108400000000000000000000000) :=
  ⟨verifyGroup 8 7 15 0x5bc2eefe78b2c5dd7665cc427ebb162cd53bec2ff557194153c528c15691b538c155d2f55b88618ad6595446846d54d6156ad989b6ca2f2abd3c5d92f5399731aec747b8b8ae4bb4bdf62df3705698314f8dacd555b9bc6c62bddaa2a64deb71b0ab56bddda0b3a1d5c1cd55b78ae8d567eab6f5ccdde7092aea5861d4f1b9e871b5465bfc60c55e25aa66ccb7fdbe9e15d043aeee39d1963b8cf43d56df57a1c3c2eeb6576860bb7fab6c2305377989ba9cbb0a765846a9d76ff52961176ff588815845bcb9a1c745d866ddcf79cbfd8621e7fce455696f31595bd465bce35f986f70b9ce95aa19e650d7e30c79ced43376ac4c9f93fbb83facc5bd76bf2362af397bd6cabb2e862b69f07155c32d57b7d553eff0aad5edf0fa78c50cdb7977a1bac28586ff2861f63ed4343529575867e5dd5d5beaa9f0ed53bce6f05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c260 : Batch (0x2000000000000020003000004009000000000200000000000000000, 0x400184210816108400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x2df2919e17777acbcc5768e254b132b6fa08b0ca4aed1d765855d26e166b1a38b0a3653556689b94794d545be8a5865a0fe2b5073755861894ae5c7474dd2eeb17261bdc294fe1c6af4b8bb141aaae51af36a95733b711ee79d845f84f9f5422fcb0a84e22fc509451b451564dd6f758c37b8bb3acf738d75db0916f166b90f3bfd64bad6c2e567875b825daab91aabb0476a8acb556eb332c556de0c5a963ab91dabf16f67b2eeb1509f23a60ebab7aadaa38d6f79971ad99741a396f5642edaa2dd6665cec282bb71a1c5e4d5ae825d56d5141be97f1d5c8cf65b0eaf0f1322de06938d1ca0dbc2ecee28f5b57dde52c36a8b78a141aecb3172354cd509c4162af12d4a6b6c3252bb5089527c0cf7595b0c508d541aed728d67c1c2c357176a5948b30eb46ab41768d94a941d676a36a8811765bc56d619e830a34c2d6eab7794b542af4bb78d50f1b7dc5331d618af15e2356ecd16612eb95bb043567e1fc8d286aebb79c4c7b8b0cb60e1fd662c4c32ad7e4bc59d1caa85865b07bb887cbc71d1f064f21e2ddee1674716f2fc194525f55cc99430d3971a1e143450bea868ac383d5eb630c7d93e13ecd588559c5825f50761a84519865bb148eaaebf9b8418a532b3c5be6ea3baca3c6c6796f61c3d9705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c261 : Batch (0x2000000000000000003000004009004000000200000000000000000, 0x20400184210816108400000000000000000000000) :=
  ⟨verifyGroup 8 7 15 0x11b0a775cdc528b94e62625c5193438a34a590f97e5c2352f42ded325ec97a7f4f09cd75ef3782b0ca384a577079e883a5e3a43c759135da9c59a52a511d30a8d6e2ec4155ee34f87d05dc1e533d12e2660b1d6187113e6d2824fd418991394d944c8bb838b789d158d1465d97541e533d1762fe268281671352ab4519768d0a559a0444d465050744d6644d764d37883aed3e2945194a8d09738ab56f2d2aa28353141bcd56de2970715305acc772e2bb3718695bdd1b25a5d6822b75d13b9cd965616f7511a999ec3c1c6b22eec2ca95b4ac5d93d95d945dd8653070c3cae9e14ab78795b14e52d5d27c3c1bd43379c86191b450815bd3c57461caf3b3713baed6eae15b5fd65950bb1432bb2ca60f13087cee9e1331d9bc1712d5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c262 : Batch (0x2000000000000000003000004009000000000200000000000000000, 0x2040018421081610c400000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x47459c3d0714246c4c838f655889a6487aaddabf1133feba1ab1308d6ac1e8a22611ad583d14c22267fd744aced89846b560f45249050ed27a67b0965abc4e7e414ff214414ff0cb0727883162bf308941ab139fa8e355478387ca39050d5adc1e8a41d0520eff27bc6eabb0d5838ad2fc59ac45c8f315eff50b56260d594c1c55857a7e7f3782b348d85092b9eca51d838b319b2917e0f73d21d42ed0f159c762628a9512946ae446e524a68aa17f95b143391ee1c6a17fcde0ac32267f8ff5d858a941ad1aeb2adaa2ae18757aacdc1d230e26a5469dc61a6e11d52b0c54bce26835c89720c8790f41d6c25ccd79887a0dab13598d51943ce268321e43e7a2ce563fc75c266eab2262947faecfa21c7fb3411b545d8cf4ddd66b1133fd762b5aa7daa89b94acf74a354e3dd0f14f131d7055f8bf1522094f56a9c3549ea0d7e41482afc8eac28d539f45d97e43cb08bb2b4a921bfd4ee91ee43c1f9b4d514f87b0d4a2c48790f67a954e19af30ca5faae4ee1ed589acf12b7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c263 : Batch (0x2000000000000000003000000109000000000200000000000000000, 0x84214806108400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x89a0c67c3c9da9e4f66e4edcefb1072269e826aa66ef7618f12dc789073c70337678a7adc3fdd6c116e8381f69eb77faed4e1e255aecb29ee838209dcea20d56c30d22575f788f115f78b0c43de2b336812a0c83b0d1acf5c826e14e67afd951aff65c748e8eb5f84694eab14e3e8a75588316ef114eab52aedfead1137b87bc76163dc46a8a2ee5b0729ead8f79ac2c14b6f9b9134f4888a546a37377b84fa342af0b14a5f4bd160f1d6187dcec83b0c59854c1d872d186187371869983c75cec50970834ba05110a553acc5fb9df614628d32bf07d9cd66cf142254a1598515031109bd55031d5494f4740e68350d154ac3838859521f68d5389bcd51b42c46a569bc7556b904d2090b08e8d2324d418834a846a84469712ab2c9a9714ca555222628b0b41a8446b2d4ac309ba655613755a0d7211d55912a553addfecd1869b859b0d4a8989fa0c4ac50b0e8a3dd56bf17713858ab1569529a0e685a294d1863ed14a25144dce62ec8724a571aa10ea508ab468abacb412262fe174523a39d7f3542b04668956195f5d94d0bb50d16862a2c346895a0c5da5616a510f42d561ee43aad7e14aa75dab6120a765b042caa510b464c2a99582155244d0b52cad42102a565b0c21e26658852aca553aedfeed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c264 : Batch (0x2000000000000000003100000009000000000200000000000000000, 0x84214906108400000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x1870b2b689830e9b3118a18747b28b3176adafcf60ed51d6234a11f625dd6ad648a6b8c9fae653eba1ff7badbed9a04b92aaf29e9ae31614de8a14e9b985356294d71bac0a746d5e8a26eb9155ab957a085eeeb5798d35c6f36ac2412ac93de122b446eb6877d8b8bc478c1c4a8ad4389746cf146bee7a063b7a362369525f5b9a95b15b16656a5443a9e0e731559faae8afb09557962053d15922b73558bed5a16f57a344f5462354efb65bfd9a554568ad2b73d83bc4f313d41d72ff6ab8425461e9ec327f13629c638455daaf30af708eb56b2c142ab648a707d9c9e6a16ab8dfe2342255e3ac4f8b51ac91923269e2ac3054eb10ad9554ec97fab457e6a29f610359d6ab4114f67d35624fc9ca9b6f5c4535ff5b0a6bfd4f5f64b35f7150a1b8c5fcdc5d85db24549ddc7390a7648e32ed62286eb679397d9b4619d61430930dc6c512a2af4353e12182f3a28a5bfe5e0c1a2bec7595b7fb2e7215f4707d5898ac098c315ee799e66e8dae87585fa9d427d0eb9db143154e314c650d571f75f9f8fb53cff17e2fd4f1972f1c73f3b93b27f717dc24da2bc5fc247dd3c578c31f6bb1875ba2ce42bdfe51e8a3ee9f3f17e325f73b3ea542fd820e45faac5d93fa2b8d62037abd9efb3ac3ecb7095093b62850c247dd3ca3cec315f73918a3fcfb153914a97353d4553cfcfa8da68d58b146b8c29eee4fd375f858cfc64cddc61635f1636f65bac46a7e1426720e839c8155422767b58a9d92fb66c14828c3186e7286416a2eb84882c250213f26b439bc245049fa6361a3c2c98a0a55ca6d6d2b84bdd56594e72624c69b0b6a84de771b0a1a049ac4ca0aa31b9bc24a6ab615f9d83ab114b98ab70e56e6e2b6a10a1988ef6fabbfd96ed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c265 : Batch (0x2000000000000000003000020009000000000200000000000000000, 0x184214906108400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x28633cfea68ae9951a32c3fd4ebb3e90b13767888996be85a36aab903fd1acb0ff3f83d8cd1aa74a85d97b264db350b7abdfe2c53516229a5d57b270e8d50cf40f2a7529827989b867529659213f43a34f3a1943159bacfe1617e870bf5cd3c5dbcc05789a954e53c9ba95962ac57c2d82ffb08a7935177af89aa96a73f5dbfc65c4de6a7f03f578792ca354ac99eab4858bbc2c55617939f8a54c42b67e2b68755b7885dfcbb8af98e37511519bdec5f9721ff5b42d5b559a8a70a72cabc294f6384d2b31ce29d92bf0cfa2ae622286f313946a22cf1e65353795ac42bcf3226156719fac542ad07119e8594d623cc2c6c30b56d545797e53542554a6cfe864dc5c6be3fec33f9acf62acd4142955e9482bd9b61a7894d866e53c85d542ed0f3d00afbdd566e659ec4c29d064fc9bd3ec2cd88882cd4568a70c2ad46856a360e05c6a72d5284907b789851a5988cf40e28d948b8a9441dde5a19196ca61220f5b15f0b82d55c2574c6c6cb78878993775c5452a124dd4d3ec14050abd4a491d74d13b1854a7d82d845394f175afe150e0893e83d9651b4511a1ed0e2a4789ec2a41251a3c4f6a72cd14fb130309f50e26e5926e6589826e59539ce76a50a703332a34578f11e36f4fd4e7b13faa8b8d4f12e72cb862211b11053cdce6a58acf592c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c266 : Batch (0x2000000000000000003000800009000000000200000000000000000, 0x184234906108400000000000000000000000) :=
  ⟨verifyGroup 7 6 12 0x11ad508d9bc15c6415c2ff06297946edf5311b5f9e8c30d59ea9abf98870c745798a18b5b47586d5848c317271b541733d27d864f5c2c5888acc756182bdc2559e6187da6857a6457aec2a542c39e829ebe14f5f31bfd5a8281c65abb04fa35454c441686a2d865a2845494546c467ac30a710ead9eb84079569bd4a57cf64f53114a790a789a35760df130a526f2b3b89bcacd75b61b558af1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c267 : Batch (0x2000000000000000003000000009000000000200000000000000000, 0x184a34906108400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x3c47bb547f9157991516596c25aa1432fe42eb3456ac25155684b586f10af6abdd8b61096b54c5a384745c6af4346c25e67fd544a91d7b84cc75862135d10950b34829ee66b14355fe07dceddc62d6612adb0862b24a19438e85beef439ab544199308d55d0eee27f6111aa9bd857b0d8b0510550eeef3028a360a2e35716146c166affaacdc3ad8a18ac93ccad97fb093f9bbfe2a23a2bd8af73ce233d0215533d628c3858ad15af7156cd0c95683aaad723ac85d3455bcd2e214648b9a69f54e07332ab532d584cc435443d144c9436acc50b769311421f662d52b41c29976acc285316ab0dee2622c26f9bbb4f1162455e254d5f55c95ade57e6e4d6622a73556d85daff6582855eff2aef31e688a12d50f33adaa7886abfc7fc2e2aad71829d76f30abd55c22ede6ff088a9c19e22bb798c378c7465860bccf770815d76f305dbceaaff8aab47588d798445662cc15d0ab1358a946bcd6ecd079aa9359b8b7878e17f855ec31522b0f095aa88d9ac25e628461a2252a3a6d7bb55724d4b78879a90f96d0ca7859cec1f5aa2e27d64cf61ef1186708e33c470c74b214584cac70c75062775707d6a8a1145b2cb5930913b50d5f96bc66208d186c9b884395b64dbc708c364d7eea54d5b9cbc428238d1b531675f145afcee3a1ac57d656a9ecad9aac338d93119ebdd8b13 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c268 : Batch (0x2000000000000000003000000109000000080000000000000000000, 0x84210806108400000200000000000000000) :=
  ⟨verifyGroup 9 7 16 0x62bc471bdc7b9e30b0f78497b17214c5c92e368d83862a3a18b1d9bbdc2e2735a862c765603bd165ab55dc1e223dc6291d988bad3d1d95bc4888b91728d8ec1e16c31c619b3da69093d4ea10642d0928b1475b3442d8a53d35322ec1f4555c6974cb1431506314b2cae9a07d71a5cf1b89d63a41d2d1531d137172f18e84666a2363ac518a4ab369a752aa8e83ba35965451b2128db34236b566cd46295278c76e216e5ab349588d8e93d83b169a99618c10a687ad461a3a234186209453addeb71b29e26f5753ceb1d9abd4429964a906106995a88d1024bc757220cb956b35561f74d08987a373d20e46e820d7a8c6c83d367a10e4698b3d9ab3449d9649e0e5849fd54bbd6e6af50d7618bb5389ea359655c65a136512e2ede37131831442daec341a5c7b97630d72f13ac754aff166111183075cacd8a6688394f1d0b996ad4528b55c8839ac1bd02b99685554eff8eb1576e714f3acafcedf6166f721e5388d5cc1c43ebef18e89753c5ccd475907599731d568464a1598b309546a95870766878a94296be43eaa8515a2cceb0bdd6d65bfbee13357ab3c598a75582ae6ec37b83987355b0459826b3742a8556c30a79cc9f8509c69ea75db9c59853686a755c3c50531b2857c999ba867fa28b3304506866ba8433d66ad9ac6e12254c314725586830b5152adaad86d703ca85562958229576cb8581849755ad42ac50a9596c116a8c8a942e560a98ca0c9516a5353554b5ee210aa1182cb0378eaa944b5d56c3049d1b9e86d8cd6c8791d9aa334f53aedfeed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c269 : Batch (0x2000000000000000003000404009000000080000000000000000000, 0x84210906108400000200000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2334515393867bee7e8328620f27a99073c6becb27624f1924f07a28cb9778dcb483a4f45a1d6c50ee2165b0dc68a236a987dabc286f673afd942c59b5baa8cd2cb3f27f33accdc5584ba18c10c155a0e6e1acb35b83ccfb59c9c156cb8d9f737238cb3c419737aaac45db560e2367331453cab9db2c15737799d61accb16e850819c9ce36cd6be0c658e3a7866a2456cab9b982d779861b8c1adc7430c155cddee3c450aec1e56278b2e0e32c2ad974f0c571835b8e862a461b8c6baae6ef702ae6ecd6b82d66ecd145ae856cda95a1aedc6f31525d92d65c1c461c6cb1974f16a17636b8d42305aef30c371835b8e8615381186e31aeab9bbdc3165a11ac56ac1c1b571625164e25b4525a2ee8ad5838c13dd5518b47049e8af35d9f465bb48db36324d5751966ac1c2556671c6c658a132d56fba79ec558bb838bb7d89bc1c26f614eebafb62861976a925a66a84286325da545d8bb6193b4dd6ec57183eac451adc8cb049b9379a87d8cb0c0835ab8d6e46d86c56b811371aecdc5160e30e7f56e6f270c4dbc772b6d7a795b9bcd4ad976aa8d7a784e6de4dee6af306af1965bfc2727dae8cd4cc49d9f39838b72ac183619ab2c2bb759dc3c99c1c99a8a2c497acebf1ba78c107daebec5896ee318219eb508539b064eab09a93819d0a793898a204ab60b2e6e0e626e359cd6e2edc62725baecfb5d0bb50bb42c5d60da2c50a216fb7f0625a984a2a5e8d8db3632a7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c270 : Batch (0x2000000000000000003000084009000000080000000000000000000, 0x84610906108400000200000000000000000) :=
  ⟨verifyGroup 8 6 14 0x25c555f7272de9b8e3bd80d73f4cadc9ba7aa56293d1633793d04ed27654cbbd6e7a171a9e1e564d4cb1762deabb2f4162dd69f0f05da9d6e176b7a78b75149db5cfbbd8b7b2ca9bb49f8cba98bbdbeb73d0bbaa853d86a617777adbee6b1b12a4f50e26496b12a5157aaa7a4f56327a0829d1abb6ac1c9a9564dc9aaeb4fae85da9c606635d127789370f64191b4298d6b71a99391974f19737ab93f4dc3f92e16b3f278bb0b527a16f6c50bdd5e6e32e0f2726e55d961af3d8dcd6ab1d15619a368ad1438928aacf31766698a32d5a0f3bed6c66a4f5533d051a12e79196570afabb34aa88556d9b3506092e7956d956214251146ad1c638eb6cd6a844aa42ae824ba8493aeccb27256c6bd866aaeb35db19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c271 : Batch (0x2000000000000000003000004009000000080000000000000000000, 0x84690906108400000200000000000000000) :=
  ⟨verifyGroup 9 7 15 0x29e5888d0a1d568327798c114158c9ca78af25e6acf8cbec30d562ad194ad6628f2b7593b53d614bdf604b9c74319a20d83379a95d15b552ecab8ab9bb36836f282060a0d3b39dbe6e11b554642aedeb8cd6af5b1f62e59e305411f6ba4ad9b657983d8539446b46b8c98aac4654e144a78c52ec96a746c6c286b2a367e0afdd51b2b09771d0e8eeb2821c4fe29d0a1c52a2ccab3ad2e14abb13f75ae51a0ab57d5d3741bcdaa56c50956c114255b0c5d8b36085daad42142b10feb366bcc6596154cd59f85dd0e8eeb08da296550cb2d4c9bd6e6b1b76c244dd321728d3a896a868d28a28465a1c9e8815399ecab10b946c759e1431b1528d828f5f39d5c628cf15dee56c305c9d51abb6ac1c62972173972959620ecb278b93c858accad94ec12aa9d8a0d6e7a25ae3a1aede62e49c93b95865eeb15a1a342d54e41c8e172ad055b2eea71acac4162b9a1c7413b5cb2edf356783facc49d564e6563047da7a9dda41c5b98a830254feb32683facc4a93262aecfa2ec5d867a54833facd4a16f5718a2cd6f750bb598b7959dd0739d6c5da7a2ec3c92717677a193b07e5de0e9e7f598399d633d1c55a5dc64b4add049eb3e0eb903bacd6e08559adcfe53cad959a7d1c9ec1e362c58229f270633f935bea0c3f9768d84a9dab0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c272 : Batch (0x2000000000000000003100000009000000080000000000000000000, 0x84214906108400000200000000000000000) :=
  ⟨verifyGroup 9 7 14 0xff1fee71865d8bb2b451d5eb383b5438c7195afb6485091aa6b8d9a26a2542eeaab9a6b8c27625eaf4d5cbcc2e42e54f6f9fbadab09061b166a29ce718a75b2c4688d5d9922aac9669575545babd8a1765cb143e8ea649e6a16ab8c32d62305e6325c6d77f829eb967a34b11c6c92c22edfe11246abd92c51962e54f678c115ef3a084bae5623fc2cb279dd1592ad7dc541969518238d9638c50b258b0916a17630e6ee31763de722ae4efba282edf6a11c6176e361b16128d07971831b5c53a55923fc7fa8ee35d871becf7629f6ba2b73b49cb78cbd6d6f29f7397842d567e56e76ff0a71926319257df73f4a8c31775d0c375b2c678ab60857b3d42fb46829d92fb2ae55cc3ad8fb9d81d789b0dfe7ee33ed147590a079aedf6a1468a1162c10c153b245d8bb2c45564b8c3498229cbacb4ac269a2c4ab8899fade1ceb66115e8d1562154e10ab16b8b165bad9b051fe2a50916a799b8759f43e93742a859215e3fd52830ab0ab75c148e85166891fe2c60a7d668a7c6c35c988ab4f26aa8cde3709181ab9432cb479885d8a66d3c46b96f84aae9f0b29615a89b789bd3c29b7f93d6cce75bfd96ed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c273 : Batch (0x2000000000000000003000020009000000080000000000000000000, 0x184214906108400000200000000000000000) :=
  ⟨verifyGroup 8 7 14 0xb910720ea3a691b9a85c60f3d6485d69eaacd4b895f8db2612041964fb4516a57a76d72768da949fa7ae788b14648cf578c96b8b1508cf1e7115c83cd4f4383cd12bb079a6b5cfa29e49e7f4d13fa69f43cc928daaae4193375095b324adb2c57977357fcf54a3cc5192eb102966b377fb2c7f962c128617335a78af9bb3c0f2a3648636eea6b2429d06f360875a16c971843ac46b8b15164e7fb04cf3ad54ad852dc66a49d8227735678ae94b3515b938529e66a7f28a3fd4a8d64cf55a4ed355845d95e182a7b7d34b089babc5dbfe7ae70d614e55a695e1b441abe7ac962c541834f26ea7d849a8419d69a2eee7552122969a2135d3e84908352d34448b540889264249844ca069a7db0b258b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c274 : Batch (0x2000000000000000003000000009000000080000000000000000000, 0x184234906108400000200000000000000000) :=
  ⟨verifyGroup 9 8 16 0xf70f78493f88909212cb7690b8ad842b447612cd0b588a2ab979d542ae6e7b8f17fcf432d8a59535768a94d456bb63a1874f15a2d586ff24e46c38b0c5950acb3caae1615ac926acd177065ab49aa19a8a7a5b610f35d2c23fd5ba6a9f650ee60593354abb613311fe3ddaa3fd760f388b348892d84b54064e252e17f5be265ad584a2aad056b25ee29f2d7fb16c20b9a3b542cb5784bcca2a7effaa8abbfc25caf7fb542135d6a91122aff66857c1482b358a0ab9abfc4b95eacc255b6111120acd6b8bdb142359a2bd8b050a8c16c22fb052e335abc25ff559b91d0f30b15a4d5fe4d59a20c5385ecfb4d648abadd2eff2a6eb03eb24fe1f4b1428ab2e43acfead419542ccb74b8ad559bdab09988c5192798c90d538a7ec52fe56ca7ba93f9b9af357fc54798b911a58676c57bc467ae31316a91d12d46b5450576c962846cdcaa835d466ec5829ce314e3145b0c2c61a570918625ac349ec3057b859b55050bba6a0a46c93abe7a0d7a7d644c68eabc2c528bb3a9c7970bb27a5c69633b08d52966245196ad96b15e307 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c275 : Batch (0x2000000000000000003000000009000020010000000000000000000, 0x84210806108400080200000000000000000) :=
  ⟨verifyGroup 9 7 15 0xdebb102cf39c15fa2c742a71b8ecf5d238de614f3a65ab51c2c57dc44214c3528c3186e36282edaae37980e73538cc41d4e2e97692d7d92b3b476c6cfb0fb2ecc60fac15bbcdeb0918a1553db15f60ee4e4c37b857a96c12ede7430a39d470b5e374f7ac144c5e230cf371819ea58ebc5d20e34ed8ad53b4ac9799d92d8d8bf1527b6a8bb7683565b4761d3c6588e9f429cf6bb798b7678a9182a705dd769ea393c3d862d5d06bf276b78bb54a55ab311962dd9e15b60b8de6176a9768c5d1cbacac8dd3c418834a9273ce442eb5f0bad7c9f5526817b14fb31285ab3d10a314559342db2d2e46ccb3b833cf2f109e10acf39aac30d2ed541d0deb0f18a17ef51daa5314f6176f5142a51eac51762eccf3494aad418e70a75dbcc54bb4fa314799da3ccd28505d9054a16acf3b5ea830bb798b51c5da7b18a3b476bd4823b476bd6c232c5fadd427d1c255dee1cec57d8abbdc6798afb158c510a2d506cf3ccb63cc62bed473732814b0976ba48889bc4461ba5eec50bf768f712a44b842de5acf19e32c87afcf6eda981f582f3152eda2bd5021f4f30ce3b8a7418515613dc9d7e28d42f56a87b854c743388334b85eac3056b85ea87b2c14ee17a8d51eae1379e6bb78c4c49dea1766285855f9eaeefaf56a854bc42d5ee27af77aafc09ebf5ab15c22c2f50c1315ead51e24c4afcf4a0a6212e8e757ab84de57cb987ab847bbdd1ccb0e63dc6d861d31d0af9e84195f3d50b542255e51596146831247570bd59e0e19e9422bd76d50a5628b5beba462bedcf07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c276 : Batch (0x2000000000000000003000000009000022004000000000000000000, 0x84210806108400090200000000000000000) :=
  ⟨verifyGroup 7 7 9 0xd712b6b89784b34768c34b8e98885f99f1982bdc768f1718ed74857d0a7927a35e863364e632a5eb0f12e106cd93841b344dd6a4dd9acf39bec19f05428cf3c9190f33ecdb370d64168ed7378d70dec30f554afc538630d2b52a4dacd3d8cf1d218e6a714642b4f2b51dabd8f53ecf6222fbafb34e71b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c277 : Batch (0x2000000000000000003000000009000020004000000000000000000, 0x84210806108402090200000000000000000) :=
  ⟨verifyGroup 9 7 15 0x464ed087b04cd2d92b35bd443d8a76b9c26a838488cc25c62e444cfecd7abcc76883b15e242484b8de60be7f1e20ea6734aec828e13eb042a4ce146750c6815f81fe26f350b345082dbccde21e830baa133ae5ea7b18a1fc5393578aedea3343d576a9768c507f6291166bec62bc5c23d4315e21d4cd10941ede577db8465bb4de0a37ab54205f6cd0fb3f882942f53daede60fb41ccebb1763dc53c8388bed5ec573a941cd823043cdaab90e760879b5572814b87d0a17aaec285aa3847d8ed7e384f56087db846b8fb05659bcfe35476913788f53ed0f2db2c7a94e3ecdec121e6b87f20e8299cca1ea670fe79bb48cc1542bb1f610796c141fe1e20e631fd76d57a87ab55dabf3dac4039964baf50ad138f52b8f52ebec3d476a120a2b5f64b5ea6f3f8631bc37857ab4e679078c9cc61e41b60f4b7086a91c2ec8e5f1463ece6570d834912af28cde831ea2b4737d9061078d8ecde41c5d8dc9399cc63dc7ac1c7a8f583bc441dea3d5159abecae7f528fb1bca315a2b4e1519e47492d1e43cd65f641c568cd2ba0efb1d81eab91da8443eae795d9fc7d9ce175720fe4719a636a839b84348f51c2d5368e6471fc28cd61a4a11aab95d95c520477ac1c70bec3d55e63076bd57657308731acde833a81e6a75ac14828af7a87d9d2b920a43e6af53fcb47a8af50870bd54aed12d838839adea3a470c1df6cd40b3c4b5d20a16b87f7488dd1e3309769051c313196415ae414d7a189754c3c829c3077a8898751fa0c3fb5c2d4fe1c6d75f9ec3da0a41482a0e7b6bc6deec3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c278 : Batch (0x2000000000000000003000000009000020008000000000000000000, 0x84210806108400094200000000000000000) :=
  ⟨verifyGroup 8 7 12 0x41c78b9c416764145c97c43d526086343d724b7abcc385ea35c70bd4c6384960f584b557223b091528106e7f668b973887b543b4f534876cdce6c10ea54835c2428c64769c50a3ecf53fb34deb108e91d9cc4dea304f574805c9e6f67383d1e563d4415eb0f21f4b65b0c3cc87bd52b1ce335e73b2d84259af32b6f702135152d72f36681d69ef53dd8b1335adc6685cb5e12256b988820af539b04888b90b59bc45d2c37b8ed1862e5e6e31dae91521824d32ca79e88519af310a3cb5572f58789fb342b5c21c281669cdf6ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c279 : Batch (0x2000000000000000003000000009000020000100000000000000000, 0x8421080610840009c200000000000000000) :=
  ⟨verifyGroup 8 8 15 0x7ac145c905418fa3d59ab70697a9721a4d71e6b95aaac568732b87f1eab5408cd19ab91e27bb14668cd5c81d5c313629ed6ea316e1ee2adea7b6187a99a810415eebf6baac5790f1457a9e31354b0ddaa107b799ee988c323af123a4767a2af1d84bddd20c355c244b6f2aa9551ef831ee1fe3665a1c1419cd749cfe1567f5b833c1895683a19fc61adf121867f62832c9e74c6d530f7a8cd25ac50e762c445d8c573c549b89badec5aac15f63143d56b1d41474b9c32cc60ec74c7474d4474c9cfe11b299dc3a63a7f54b3c1bdf64acf1414f673b860e3ec679fc628cd7d87d99ef33f96c3fa8c222fb629411f75574867ce4aa946e97a8315cf1d3b66e1e6fb1daa1a2a0416b118e9097b8316232d7d85d1e4fb0a92084d9cad5eab91c2b087f6191112d3f87baea7faeb858a2af5d172f35dbc626a5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c280 : Batch (0x2000000000000000003000000009000020000000000000000000000, 0x8421080610840009c300000000000000000) :=
  ⟨verifyGroup 9 7 19 0x2acb76a9742e96a5b8b707acf3fa944159a1ea53b34ed2e84b29cb71fd4a6d1aa608f51eb052a40a389bd5aab73783d5aab73d8bb1aab7529f43d8c31ecfa4143eb0c414fa7b1aaab288f13dc55c14186f183b54ba7107dc5582738e70f52e956cf528ab82854b0c30cab84ba42ac44c60d04af433f8c354bd5da41c619138c81466b2ac4d6e07b5bc4d07a9913186a92dc12f56a9d433e2a1aef3aa8cd39c61a12ed7483559a44c3ab5586a90fa1f546b77a867ad4619ab4d0cf3a9460c36b874e21eac354bb632811ee05271338bf1eac38290f6a88cc147a86e38c3cfb1da82a1ec31e63d61ed53790720aab07999deab70cf1281b9b572811820a2cd3555630487b556e735382db3c7a8a53d4da2969b05087addea1bc19deab73eb543c4e220461c147a9ef1354bb4ee17676b9c11533a959e4560a1d455aa5dac301bd86f1839132a489addead5418ed1ef3f0cd828f176ac482876c4dead51aa0be0b45b3b82f88c768a4ce7561aa40ce87bd5aa1eb1982adcf607567c247ac154119a2edda05b7ac147abb5565b9ec668ad7a87ab3c84b35e619af58286f4c4f50df1376ac4789e6226939bc43e26ed335ead53f867c1c2c63305142b795958676829f73f1ea57df633e0e1f72f20f470388ccbc82d1c1731997905a38343eeb64168e072d89ec1c3ee332f0f90520b3b18afb2a9050bb58bec2ed6267c1ede1aaf519f07ab85f99ef51137abcc52bee7e3543ce2683bd47ac170e1ab111f705a89e45b8f526a409ead55c8f5475622dc79bed05528fb1f67356c244096e314f67dbdd4685 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c281 : Batch (0x2000000000000000023000000009000002004000000000000000000, 0x84210806108420080200000000000000000) :=
  ⟨verifyGroup 7 6 11 0x1e68d096ad49eb35f7111f63b4799f75f057b35e743469c3090e638c7aa9eae3d41bd12a930e30ebe56c769515a9ec769515a9cee255c5c8b95a9ec29e862e56a73bcb85af0f05fbde12145509414fd53377f9f71912d668cb192e3789154fdf630cb28c3b0afc6188499d06e90a7cc6ca0de39d96a612f4788b5dda3545fbb5ef0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c282 : Batch (0x2000000000000000023000000009000000004000000000000000000, 0x84210806108422080200000000000000000) :=
  ⟨verifyGroup 9 9 15 0x1aeed113afbfce72ae3d412562b9678b11ae99619ac57dae0d626ae43b5ae23d4c54e9e2c6beff199c6294f503d6bf8f6bbfd867b14a162d7768ff41dea295153d5823b460d5f6bc3e12731d64250f7699e2c4eb7382961e2960f5f7f98c768f73b5523dc6f56867c2c89bd4294c3848d517e74bb617471d25d5aa3fc3fd5ad57ac1c6a9153b5423a41d66730d9e5952b9d76830ed0f771b24d53d8c90b95aa048aaa285a959e0f13db24769ea1eab9758a541b3d962e421aa47f9daa515212424a054a2c441a94e620e54bfc54857535ff5f1423b8c507c8d2c81f2bdc4f6751961dab51ea85a9506cf61a5c6582b9e586304abb54759c6cb0f120ef567aec0daf535850af6f55db0cee1eab11fe11b09182f53cb547d9ea41cf50e735bfdaa20f0b3d6aebb1077ab0ce60bb6aab410c3b98cc21c23f18cdab90cb708f10ce314c6eb1135cbcc849eae36aa04758f32fc88ae4be3ec3b9f63ee0f55708fb1f6222aebedc2c52224655d70b55ce2e4cb1157ade45cdec788bb7ab559e8d1ea1247a8c6bb212cd568f5658eb2222be7337bed8aa51c638dfe38c6a846b559ea17ab0d06af0f31154646ab25e6631f62fc7d9197fb14aeeb3982a5925b1da6298c115322b4c5469fc7a8eecf6588d1cc8c94b83878b14e6083a951b5f3f98c1ff07629157db9d763b43cbc484842ac4ce314c12d4fa54552ff0fb17e8d339ae3c47fc642fd9afb70bac35dfea68c91137fa94863b4f11ea2fb5416d8a731aa3b4769f5523fd8a434c8f535c838f5152339f51a3d5079ebfcc6bb05fb35924248cbd5aae32261fe123b56a1ff5f1924569b1960bccf6a7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c283 : Batch (0x2000000000000008003100000009000000004000000000000000000, 0x20084210806108420080200000000000000000) :=
  ⟨verifyGroup 8 6 12 0x51c82a7b71135a1a9a42c3fe777113576d0eea3fc76a0a21dfebbb9d5c29bab7d95155ca89914e69afbb983ef03452eb4d2ec2ec2ed0f97b7878bee7b711f63eeeb39a1951065edf35a193da8dc66f5f0ff2fb059c9094168a4ccbba2b4311a355fecd195a7885adebf226f5a1bb66a3ac55ba42deeb3dd8fa1afc3fe4e0fb05648f7a3b8e9b61071a9daa2df4d828e73a4628c374c4c4b9563361219aab19ac98a94d82b8dfe041b9f174f199a68cd73dec74a2a3867b7720a65d27d5865d9315c0d7c418ff19377538cd73dbc9e8e9302516dee16687597d3edbe0a176ab176b117628d9ac98adcdf755 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c284 : Batch (0x2000000000000008003000000009000000004000000000000000000, 0x20184210806108420080200000000000000000) :=
  ⟨verifyGroup 9 9 15 0x212cd3148486b6bab408d33d85fe415d7550bb7fcf48595742476a6aff6b8f312d6ac24f1217155c84dd1ad510b649c2ff22238ccd84bceaa35cf7161a9aa22ecb0bb696ff9ec4c46a22176448b2c9e9aa53362a106b98a523593151462e231ae6ff529c3050e78ab3488cb58a041dc61735139534bba9b4346838e9ac91822ed0e2955ef3938acdd43237bb8c9e171556829ce162c4c156bf0bf2acb2a7668e714e70bc58b111065358a39c5db26e2111bee049c94da1dbc325fe93dc6aa5d4bed346bbcc49e9b55223912223ce8a446a771afc567afb19e2e3531cf655d8cd19aa533c5c976e7aa8cf0ee538a72b50ebb067dfecb8518610b66bfe6a2ec618a15dbfddb611f62de336c3357fd56261f6cf1ee42dce1f71567cd418709af86bb0c85aeec2eda18759db092c289bfc73833556b967bee6ee9053d4daea78a7aec58959798bb67bee2a50c5be86d51619694355d659abb612186ed1614e5db372be19e5dcb6de4e4b7d85db438281f6cf5797e83172a30977d8a533d477f33a54c9ad84a98d5b0d959a3867b390cf3555e2bcb924f9d3ed46f30d5538d5a18d593850cd4a1bccd50a17fbb5521633d0cf93e744e67afb0cf5c84f486419ddab4346aee26f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c285 : Batch (0x2000000000002000003000000009000000004000000000000080000, 0x8020084210806108420080200000000000000000) :=
  ⟨verifyGroup 9 7 16 0x10971b55051117d8e98d93584b3415ad4d15ea4e6c220aab0f5aec266e41ce90fe21f797090743d9ef5a1856a9ca6c1c5366b09988a3e2443ef622aada2ddcbbdd41f67add62a3ee235d1fe7a851aa60f610d5888ff3ee2a21e677adbe7a4d27220aab065bd6bb099b8c90f5878fb3d612ab21e83b3e86147070d564c26621f66ac447f9f7151072ac55c3cce385aef59e98c6797e568c357899314649ed4e0695fb5c83c2c7a9aeeb518a70976a9aeb906f6bb0c25d316b8b51cdf6c91f643deabf559e428e0e7db9c7b8e34385fa64eb5390929d27093e1c9e85398f0f5fb0d2c3852e0ff64e1d4e5b6587fa5c7b9ea87618770cb3a51aad0ea2fcc61eebf3d8d53bb243b81758ac316a53b24f6d751c4c74864cb45c93771b5505758e30a76ac1c4dd92196e1192e389c543860f0519e61ba5fe2b42c55aa70b17192e38d4e7b20a18d4e57846dfcc9a9e6e18daecb0cd324a611c338f6e36b97b9baadf75510b78819e7f6ac3c8d8619fc67a1e1f057a8ff23626aff14ed587bd67a21c749eaa71e30b1d235dd67ac266210e31458ab47acc47a9778acf4e6ff105438c573cbdf63fc7ac9c788cf7a94e1ea7705b7a91c538a72d8ce991ea7fcd50e430763ba8c16d4629c7aac50e1fc788d57a91c1a5aaa74c9ee26bb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c286 : Batch (0x2000000000002000003000000009000000004000000000020000000, 0x8020084210806108420080200000000000080000) :=
  ⟨verifyGroup 9 7 15 0xff39c9799e731f673852b5dfe630a9618c50ee32582751f6ad0c33aaa430d12678671ce679fd420ceff1cd5a54a643d64e455f630c44c634c882d7cceff6ba9576830e17a8f57586325e730eb6b9edf63a46bbd47a9724156aa10d7398759b66a0e6f51ae3970ac4829057aaa5862243ecda331d233deb0f1f641586678fb20aff64aa48aa0a182ff196cf7aac41cdfe4252d3a8cb3062a8283ecc641b3c3ecca41482aa506ff7aa947d9ea3fd623a45abd4fb67ab576871f63ec339624168e7b758b10b92d6aa2048aae66a8367864dec41dd235dfe5d1da41dfe590bf2c4a971bad862d4c107752ab47690b8ab243054a10ea556875b8d925b0c1528ed3adae20aeb16af1649ed96971820f2cf198f51825fab4d743884cc4fb1821d70f6a87f9f73d64b8cf60e364a1c2e9071c258bacce325c67b0776787abfd5a0f17fc1d92530e11e2c93f8670c94c9fc324fe878d8c93ec3ed92ff2d98d96022b04fa991f6a50a57d9cc3fd157db9c3987d9947db9d4a0c618a7397bed92875da9c286f5828bb4c53784884ba4ba975a78e110e83a1bd61e3b40f29392741bb5af318581764f25d0e3d8849b47099d06d70b5338b1378cf32507377daac4d5fe8284c9eacb8385dc4c89bd47ac1eea1ae35ebaed4147499707a885c6c214a7765976ff1ff0596875a0f4717244ce75d9dc6a95a39d767f1d63d95a0c618cfe995da9e12a3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c287 : Batch (0x2000000000002000003000000009000000004000800000000000000, 0x8020084210806108420080200000000020080000) :=
  ⟨verifyGroup 8 6 12 0x3ec5d889bfd86e9176878fb38c325f68d84a9a0bb73bec849d3319681e593071770f20e7b8bb215f7119eb144e5ee26ee314d4c592f70a771bae12315e2d50eb718eb1ff071c253c409c75daabed8b050ff848ff85898c2c7f89ab250b14effa8b2c26aff9890f17751bfe7ad7898b51136b844dfed751b0c52a16bb74bb45f8cf2fd0e32c89b3efa28cea41c65c4c3ff2e41efa3ee264914675b88d54141ed825782ecf506a119e16d822275d619d67220a51b2ca1afc384f6c36b870a1c38cc13da9e1e236ed1276a99f131aa67c3c93979abc1576f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c288 : Batch (0x2000000000002000003000000009000000004000000008000000000, 0x8020084210806108420080200800000020080000) :=
  ⟨verifyGroup 9 7 14 0x1072988d568828eb93cdc57882aa57e32d6a890f5878d5988d79b884bacfbaaa145f95a35d5e32c535a9e5566f0ff14f23bed7620ebf17ed751850c14384af0f067192479bbec5f83230c3d60abf368bf10ac944b5d5626507176fb02eac5d6cf0fb5d8bb4487db3c284e2bb3c8f51f666ad415c6d7aafd0aab539cc15c42dda9691d7e11ca3996152c92ec8e671ea988a63ec82bd48ebf559ec1aeed226eb20a1ff137695489889bfdaf2d14e32d5b09518a12c4bf076cf442ca1989ea71cb5ae2f053dfe7b6b91ca75d9fc44ee219a3d4879317bb24cd21aadae32c7ab0c7d94aab12765854882aa4f675054b15eec961c1ca60c6cb0e635cfe578f554b0c3eca9648af65aac7d8414e6b120aab6baec8e1cec51cec11ea648f12fe97c6cc61f6c92db2c8d99a3ed92ab0fb738f125efb64aed4e870e6415421d5521eaa91eacb5f839d1a2b59efb1c62ee228e162a1df65b10b93a963d433d02fb99b2d5e17e7b18a2d5d30b0fe15ecf3287ac1cdecb518c342c67113ab862dde9e871f6e716a42c44c87d3cae1eaa94399353cceff528a90737f9fd86d75d8e92eaa78a90ed5db5e86f51760bf53d276bbb6630b02fdaf0b9886bb2488afe6ef70ad1c282b5e9e1928922acf9bbed5683 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c289 : Batch (0x2000000000002000003000000009000000004000000000000000000, 0x8020084210806108420080200800008020080000) :=
  ⟨verifyGroup 9 8 15 0x1153ece31398a8b576ba44d6b21059cdfc60e2eba227351fe55dcc1833993e2f3a4240d54cafc60a96bb05c8bd47d9ce41c76c2476aeaafae379748830ad3fa8c7daec87843d7e5711a7693217e8d2bcea473986b8bc05d1a1475da34ea4721e8333aac23865b857e10c4710565b3d76877ad0c3b6121db091d62adae5f51b65c15ea3fd090cb848eb28e76b5e0af51fe20aab75b8e6e4b49b8a37abac3b5ea26ea70cf3fa8dfecb898e31059cb2e0f61089c55fe4447fc55f620aeb20e41e0a44e2aff17652909668a971bed8a1f6ff1077fb54718ff7dc555a176fb22a83b3c528cf96bfdd35511b7b91333414e59b8b9c5399ae17d8e30eb9b8ad1e5fefb8a825aa5d7c2b4aeb7dd596ff768b50cb62c1c3850765a1f1316a176a962b8de22bc89a0c53c3c878ed549c37908332d9e3850f4311b5dbec1771b62d5f878cb236bb7fb5deb3d05e1ea4743843b2d4e1da1fd46cb3dc74bee261aaf10cb3557e51bd60e29465bd5071922eddad71aa0ad6baec5971ac976d442950614d462ec6bb2556751f62ae5a2b4e22b43ecf6ab20b361331 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c290 : Batch (0x2000080000000000003000000009000000004000800000000000000, 0x2008020084210806108420080200000000000000000) :=
  ⟨verifyGroup 9 7 15 0x3ec5d907222d761ba48590b648c9848af212a5709190c98cc251a3ece9a687dc2c2ed93070ff6185dc1d93091e27dc4441d86e9968fb2b6385f7110e1468f743c538893d8a743c1d92f19eb14759e641cea27a9cbde223844d6b6e31454c592f7053c3e86eb14624f1971bce120af83b15e2d50e1031cbdff556287f939b0b160e19626ac511acb7f897d0c9ad85c75d28a1ff571ff6f145adbde6a3ac3fd0ec91c6f3978cb2aaadbee734d8cc14176a52878d1e6559a9135044d62743a289889cd0eaeb0dbc988bb2837d35d6c42444d1b71ad846c4ec2287712e35bc682b7458cbfd0f2c23deb713becd46a90f1f7139a95b2274b0ffb085dd14eb4fc6841e6345506fb655685cbcca58b92fcbba1c3c9a9092136f25ee3a1c1467c641c35b50e7253d439a86a8a570d6e83131fe30d4f139abd0e0a2ec5d8c3a19fdaa18265d6d4f2b743709f42bd962c5f617ed5848af1fefb8994b0bbb7d0c7fb5e1eadae94f28a26345beb54ab85f59ed52c27d97f05b78679a54125eb8979a291b176f3b0c16b7432b657479c145bebb0f17687d5e862275ba7cd65a2bcb29c22e4296a760c9de633c2bde7275dc4c385ae14ed55dc1c2ed6f1135dd7e8650d715951ba597f2cad5506b70f9ebd48595f898bf2870f26aa08a9368c314ebb52c4dea15d89c2c32cbb9ea62d77885469e2ff4fb0887adaec5469ecb8d856b242635b2168328daec31ae2635b1af130a36bd446622621cf6b115e28f26ad24b2dfeed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c291 : Batch (0x2000000200000000003000000009000000004000800000000000000, 0x80000002008020084210806108420080200000000000000000) :=
  ⟨verifyGroup 8 7 13 0x2ec64c24a0b848c87fb0c5db26128d061c2dd34d15b7d852d93071770f788fb1ee385f74588cf418aa37f9e627af7888bf0f389d74898bf41d5b451c638cf783d361220ec578b54838af2aafb24e1ff3383d358a2aaa5a6e38c5dc2453b3c5d8eb28ae39ab0c29e72e14685dac42edc6c31c62735b7de0cfb5d27205dd6df72f848fb1f68b4d8cc149a89ad6e8224e505e75ba280d55dd6e734b2b7410899ff5ba5844d0f5ba0cd45962644c67a366a7085f3a4ffc68c5d7cabcdc55de75bbed155a1ecbb052beeb7410b8d6e624d6274b1e652e1e2fcb18c94189ab444d8211d7626ec31275dac482b568a1e7191ab13a59f6ba1aa142f3a58e1adc9d3706aaeebe356963546bb86b70705e5775fa58cf3ceb70f9ebd4618a75d8c34ddd243d190f71320b375f9410bb89cf48d8c37fcc5aeed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c292 : Batch (0x2000000000000000003000000009000000804000800000000000000, 0x80200002008020084210806108420080200000000000000000) :=
  ⟨verifyGroup 7 6 9 0x2deb98c1438c92d8a19059bb04c5759cc56c3fe0ac971856ccec1799ec3ed921fec99e8af16ab121ecf21ee17a8f51f63fe32c9828235fead545dacb1da1b4871eaf318ae7528f10fb84c14ed64819cc64e60a7b0c971bcdaabb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c293 : Batch (0x2000000000000000003000000009000000004000800000000000000, 0x80200002008020084210806108420880200000000000000000) :=
  ⟨verifyGroup 9 8 13 0x58b0c30d1a3f0a9294619f4188fb6088cf32b96c2c59e11aa10e783a947e3d4a7c6c2df4367c1c50de7092b9cc7189ec1d9e41cb17398c7a8f50eb64b8d525687b192430f63248d1f99c8287f18483b3cae19efb186e32e47ea11aa1eacf46ab40ba6d3a8189fc3c87ac1cfecf2b8fb1077aae4d51f90733cc6a55da0c2c4e63ed6a3d58220c39ac4a1ccaae1066d0f57190cf61ccc90f71b0e66b97235d6aa10da3b47a9dad7428d75aac4a595b718d78daa58630c2b89e8d19253c4f3d827b0e361f1d22358641d924309eb8c5cb3dea1316bc6dda2de7696f236c34324e6595771c660ab10be2e85d2d8548e42c473353685d39873974c2a51da528679cc42bb562ad5da1c38ceb3d82d5f683678472265b07b7b871bfcebaaa0c17e322fd07628eb11982bfdc6c91ee55d357187b7fb5d863d471c14789056199eb52b4618e93d572a565a5c236123ad8a3ccfbaa8fb41e7a234709ab0719649d77130cb3785da859f057a8cf14a79976570c17d9e620f5b6b9bc798bbc1d76871963545db3c44e86f32b883b2c9b8cb8395b85a0cde32c6098a41e16830cf83aed0f83278cb1323b5331db4b37b5c35cb941bcc438d51eb4583858a1c82d164ebb27a7d8f116578cf60e0e232d9e8d0f371b54ed8c8718e3509af05067aeec30708da2832e335ba1bedebaf14f85996838f33eeaa3ec6a9f7079e85c67ab0acb070f3afa9e24ebba1c4c32cde2859f057ae0cca44c3d60ecb0c18d6f589838cb425b6fa1bd60ebbab882b8c9bbaca5a4e71b2dfeaf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c294 : Batch (0x2000000200000000003000000009000000004000002000000000000, 0x2008020084210806108420080200800000000000000) :=
  ⟨verifyGroup 8 7 13 0x151107b2d1c49df641464ce60f5f043bfd075dd5c4ec3fd76336ff57718177a3b2ce4a5cce0e06b518a30f5b7d16734b079a9cf63dc7bd7c6b86bb34c935d5d473b89d843cc51d7675c1463efeff7190926b4b89870857c15c6ff3a60e29b0522abb87fc160e28b154264f5f7dd541febb368f32a2fb0fb83d159a41c799137bc2462bc5aa52cfb0d55f9f45a8a7608fb2cb075d8d55fab45ab35ea15f51d736bc242fdee2d5ff1376cc4aa95121f270a8c4def6f9d90f2ca2ed7d1776578c1e96222f30f5445c75d0f5718f388878b160f65a383c622c920e438c5889ea3d4f176d94608f17690720f47227457aac43dd5524f4b898f583b56bf3d0c93ace605c8e7b7d855eeb418c518a35d926b2126b90989bac648c9afbed461f6ad15ab11fe22af56781bdc7096aae482854a0c6d7bafc719054c5ae4155f7db255737 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c295 : Batch (0x2000000000000000003000000009000000004000002000000000000, 0x200002008020084210806108420080200800000000000000) :=
  ⟨verifyGroup 9 8 14 0x39ecb471962ad51648539f4a6bed6241dab5f093a76ff2763ae0a55ca2d95ff7f6582bb7f9ad14abcec4ee0b4771874d7c9c851cb5199dd5c4b479c9eca1eb3925b5fb7d2e262bf2d19b3983d847590924eeb828abdfce37f935296f3141ab8e9a5bfe263a470b2e0e20aff26a9c90558d7df7550fbaaa365560e24f5d282a891144def6f9d81eaff51ddc15ea77fdbe9644471c3c595e27ac1e8e3143de27110cb89bb444ddaf51ea7d85abc592304bb798ab76ac429c938f752e76a389a0ed5afcf4af8d74387b5593b2af7f8c8e928eabbd61e276157a6d96fecb2bea3947b9b5e12544a6a770926a7ac65f620c608ff1fe5765a9c3b462cb5fe5961255deea38995518a3c597472aa2c283d18b0bd597571926a87ab2f2619258b2f175f83cc4bf971ab91396844e9771938abbd441ec31b1f657976f1c48408fecb0fb3faed6241c7aae4a76a95d17e2fdd7090c5b09d30726a8dbedce106af192a704c9057da9ce629c7ab8cfebb798515d64194765afc44d96424835fa0eaf15d7d8fb65a9c8a88dbd4f187864bc4f5838f53b612192102cb03b42b8d63190b1719274b68e236cbb7bd60abb43876bac147aebd5d7052ee1cee60e773aebec748f555c42ac5ae1c2abbd4d541835de2c919eb14bc3d5743 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c296 : Batch (0x2000000000000000403000000009000000004000000000000000000, 0x2008020084210806108420080200802000000000000) :=
  ⟨verifyGroup 7 7 12 0x544c3cc5272734b15549c20ab1a69159e9b47bb3df63cca88e9a2dd47b9ff6189d7c454b299bb9aab7f7195198d5c30e4e3242eeeeff009d563b456af66c9cce05f7dc9eb23cd27216a520abb1777fc4d5220cb88f5b0c9d575fd6c7d8fb828adc247fd5c7b9457fd843fcc9b1b5fa28ffabdfc17ed584d555a3dcfb33c3adc67daad92083579bc456ae416aa1928352aadaf37 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c297 : Batch (0x2000000000000000003000000009000000004000000000000080000, 0x2008420084210806108420080200802000000000000) :=
  ⟨verifyGroup 8 7 12 0x1f6e72aa3d6623d67b070eb3d47ad6d621af5b2ae0a64da3b8d5217c56836ac5825b0235eaad239cd76870a61aa354b6e30ff8c8ff1eb5b838c557df6bb39abc21c4249bc15821e58aeb39878a1c6b1aa15d323250e735da9c669157f899b8e0a49c29ce75f115afcddf61925515b8cb84448d743aa4829aa33d6a21d52f711243abc669157f843abe0a0ea8714e6b7dd549a2b45fabc7d8cf33ad4f24246b0878c90f9e9ec6b95f7d9cd76ab070bed9a8287f8c26b192ad15a6f1cea707d0fa33308de1c4690bcf6bf8480c95a8d1f4739cd5ea3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c298 : Batch (0x2000000000000000003000000009000000004000000000400000000, 0x2008420084210806108420080200802000000080000) :=
  ⟨verifyGroup 9 8 13 0x2843da9433d4252d448987383b0489a5e9dc245683dd86e3548356a27928f095da0c214eb55c7a85b6bd6d623dc29846c1cf71b5488311ac11ae528ed56c25768705b298c511157df65353d27b4583aec7a8f5589076ab8ce6505271c3074dc7a893bd6722ee0e18aeb9bd847987db160b551da4de821c2f58387187d62a3471a1e233d41abc618cf3582fe8ee324e2be6efb2989eb5c1359a5343842ddad70c3238c91e682a35c7190f535e1f3d3d8eb3d42fe4e2febe56e6efb13d708b530c7dafe4ed739835deb0f10f14d93c2daf310bb0b9052f97f1919219327afbec5f8c98496117f097b88ad7df73741aac2befb668ff76a0a314569134bd3b5d9fc1daeb1a8ad4487f20c7a84d06e2669106573dafe1220e56ce77da347d20e35cc52b6bf7d9cc6b8c5448d73e9ac35c7aa859a35d7e62a0d5ea30a33f85daad0e20e10b1367a8cab358cf156bf10575b041fcbf758811f68555ac471a0a22b5f7dbcce6a7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c299 : Batch (0x2000000000000000003000000009000000004000000000000000000, 0x2008420084210806108420080200802000400080000) :=
  ⟨verifyGroup 9 8 16 0x2233d111a3ac2d7262b0abf733ec27361ab83d576c3afc1c38e1e98931414546630929b5557c98ac2afceee629b277d89e90ebb83a9c12750479d563241e7a2138198d944467b5da3939276282e3aac6484a0f31ab9471095dc1ccaa9afbafdfc44443e7b6527a4f6cb61a584f6c34b18a8888893d7adf5ab45af84eddb792ca988ed1ef459d8d59cd843cdaa3fe2b55abc4c539512cb4d998f51da7aabc57c6e723b42ed4ef59884394f0f21e8890f76d1cbb8bbb85f7079e8d71f7550bb749c66714e3ed11186a555bdc3785396c5594d0e2ece31860493a8859aab41abc20ec37a82db5d4b1b54811a41aacae8e5c2f521eed0ab3780ac1588512ab41829952ab3dbdd7f5b05d9cefb888c92b6e17888dba457df61aef31cefb88cf59a14abb1562b4539fc5687fc4d4abbba9e4878877f883132a77db062a1d6e31f61ff33a6b149b9619cc660a18629d82e108cb8c41d5acf1199da82ff58a0abb0a760843a9c6baa5761aea961a95ea2ec58506a119e5da9c619135dba4758f78c8ab9bafc4ddea42452ebab2c2e62176f11862b576ff89b5ddb711053a64e18b27af87a8a2b347ae1ec21f705aace4aaa8e3fcf5adcce0e19b3917f878f5abd04a289cc9deb612ae55e825f479d048a95f27a2d562639ce918228c57a0d9e2c4cd0bebf55bd40deaf418829ccfa2bd9ac59b862851b85ea32539828978af62aee9a7d1ea304c515e3acf3b0857e8afb9cc16ba30453b14aa8bb4ee12a2c14719d679b569a8d18626e0ceab3da857e29abb74bb63281 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c300 : Batch (0x2000000000000008003000000009000000000000000000000000000, 0x84210806108420084200000000000000000) :=
  ⟨verifyGroup 9 9 15 0x67ba4f51da7a8877d8d729e9e1e35f2ca4697114a4d51b65175b8d7e7ae927a30d39b28a5186990892667ab512b61a5ee2f58e8ed1da3b6a3571aa335d2157b8cd5ea4acabcdddb5f14f9a8e91aeeda6d8632ff14a9b9e61ae14aaf27abb73b14958f353e8a3167acd7dc4419aab4395538d321da7dba54611962bc4ab9f6e90bf74862b8de223ae976874b9df77f418e9232f711d95bc46288d0cf73c459afb5cc2c19aa1759f6162cd11b8ed3c7d8eb3ed07431865388329dd6162cd7dcddea176a3a9c7f8f73fee23b47faeeeb570c9a88a2a9e86315399bd7c5f871bacb7bed062ec66bec41bad4f558cc1412eb58e91d1d2ed8586191d6b843dd4c362bc48c9512a25c697619ebb423415a0d8616b610cd6bcec76a9f0b5181430b4bb0c8e94f1536bd85dabb3385a96108db0ceeca1736185a8c235461618596c7b4bb0c475e20831dbb56abb21ba5fe1c2b93a4748f164b142e62233dd2cd7d88d18687076a657e4756e8318630e3a30dda971c66190c748e93192d0e976d8616315f6a37b9572aebb15318630ee359c6bdc618a39b861a5c555c261a1cb086f21caa3edeea313841a8cbf0d6c314ebb3b85f8d553a0c0d65f3acaa475eea331dbcac89bd6672234cdc88618bb9abb4668bb79beec20b166bceab652aa54cb9b88e12feb2aab810bb769552aab78edc6ea1fe2aaa74caeec254cd52aae19ccf5eb13 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c301 : Batch (0x2000000000000000023000000009000000000000000000000000000, 0x8000084210806108420084200000000000000000) :=
  ⟨verifyGroup 9 9 14 0xbb76bfc1db4527b5f7fc4c3d54f0707d10ddb51156f701d71357b15aa748bab0d0702059aaf186b789b55ea186ab1762ed86f576a0c558888e17aadd4e18c7a85dc9ae41964f968ff26a0c3d58618daeb71f665876c2c85bddaeab06f5d8f5658659ec8362abd4a891e20d6a70b61da44f26bb5a9fc8386aaede276a0d5a39d8a1ef5d0c357820ceb2d5dc1c197793e8c51fcb75ac4c9e8cb58c3dea1862c37f28ea8ded767f1ce338bb5b9073dd7e8316a30d061f6cd5faadd2991ea658ab1feb71fecb2d8a1a9c85aac3fd6e678a76596cb0820dff4fc18ed23258bd6febbc98fb0ff61ba43fdd2ed16e226b76190751d76f5bd8e93cc558ed53bfc74c1c3cc83afd062dc5ba0d560d55cc44ed539543ee2241dd24647fba5da67a88508b9afbd4334b60ffa7e0c7d90bba913a2dfd767f1da30cf311361871c4daaf55b94f20ea7d2d570c35095a4f2fd768310b338f55b90b0be42e8e673f90b216670bb7fadd06ab968831feab0f55b8ac226e3538ff5590dee1e2838ff7a87a92d8604fc7bd5075d9dc355e21aab988861b5465ac4afa0e8cb35ea7b0d57883ed9ab9888e102356b546ab0c158a12265f6ab35ea8357a347984ee9f2d7d818b45669131871d96bfc8e8cf7d8c312da6b3461c75fe67156476f6f7748658f72247bcf5ae0495ca95d31d03eb24f616e5ac510762b55e242c3fc85c6586d71471aeff61ba5da2e4cb1962dcb1a7e4c5c8b161dec89913b8889a1e5b33861c1c61c4c872d11d7f861dee0e186ff3ce26af18a314b1bdbddea97 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c302 : Batch (0x2000000000002000003000000009000000000000800000000000000, 0x8020084210806108420084200000000000000000) :=
  ⟨verifyGroup 8 8 12 0x3ec87c4c6490e3d4bf20ac95388d5bb8c5c97e5b864bc4e9858af18a142c557b25f68314a29c3e95aaf4c83a5fe828e17aa9c83a0a3fce37aabd1a29420aa778b248284151aaf29b3d2ecb23a828f521e360972dec9ad9edee2dc3dc751111d21deb0597844ccb3dbd47a87aae50e32d5e8d20a32e0e9770835d6e35d2f1d1d311012d5f377ac146587ab2d5e11a82bd50f07beb0c7a90639d8a43cf55c8ad1eab71f635de243c87bd572a54483f94e85192415868350843de31320afb157a19271755bccba1d5e262369387e1ef546aec7491d1db137fa0a3a50b838871da74a1442994e72a8f51ae14d2e1eb4f44c4c19313438ff39d12552166b9573fc3fd730b8990e5a17f130c5838b9192bf89c2deea3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c303 : Batch (0x2000000000002000003000000009000000000000000000020000000, 0x8020084210806108420084200800000000000000) :=
  ⟨verifyGroup 9 8 13 0x5ca0c7a99653a241b57627aff1065fbb5d21f70544dea991e219641cdaa5749aa8291376a5c7a8ed3d5fe3ee0aa122647476876b5dd3137fa0a384e942e0e29c7494a53a245583ed8a6553a64839122ac739947695d323a56e032a6592fb53a0c29c897d8ff26acd74a0a872a8ed1f63b5ff3d4c442dfe5bc88d160e3fddae933d44658835187b04f6b8f6834c8d71b45b0f51d46d6ba943fdaea3438ff0ff89d2d2e28c9913253d4b0cd449656e831862ac2d912830c33a9c5422ad4a35d46872a8a1d5d05055c9e44d6e831468915789a1d76ff14389c2c8622242c7d6ba0c7d996890fe20436aacb7418cf2162d56e7b43a8420d7621c439f43ea95ae10e711ed7e992163ec61bfc0b8ff3ee9ee92d87fcc42234f5abee669733cb42ecfe29cf61fc2ecfea50f6a74487b07d5381bcfa635d9fd32086bf0c91ea7d0f521afe714c83d56ad72254abb1057a90550b0d0f1b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c304 : Batch (0x2000000000002000003000000009000000000000002000000000000, 0x8020084210806108420084200800000020000000) :=
  ⟨verifyGroup 8 7 14 0xfa41ca66f1072390cf71762ed062ec539d71351a1c156bf14cfe14d0e414f710ecf19a3fcf55dadd4e08e11d7fb5d06bb07f3296aa30fb88a0aab52a242aeb24e7222fd51749131078ede45e60a3850ef5a183a597130e966bed071da838bb355fef5b0874c1c33dd282bec588bb2e5aa2ac999edc2f5aa87ddbc2e5d31d0cd7dc4438d4f0f1069b946384fb3dd7e0e17fb2c3d8b541bed4f130e9668d57a8870e33d87a9fd96a70f565abc65a8ede196a728ebe1d2cd196f5b8c1e7a8d06b8ad34bfcfe1eabb438ab08e354c5539ecca14ee30bf18a6589a8c3daec1fcde2bcf6cb3e8519bc08e4f379f411c73a9d76870558dabf23876aed4e7b388bf0b75587f95c7da9ea217ecd085babd45dab4ce2adee51087b5d5621e4f1fe675da942fc2edfee910543b166a0cebf429ed06991d63ed063fceb5187dae55697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c305 : Batch (0x2000000000002000003000000009000000000000000008000000000, 0x8020084210806108420084200802000020000000) :=
  ⟨verifyGroup 9 7 15 0x20abf21ec31567f16e7b1da3b5d23d8ab107299bc7b21a8c17e23a8cde20a2ed5a114219343a9566914e4b7a9c45d8bb28dfe3dc922ecae7d3f851905559c4f69908285321afcde1c26529c5dab42ecfaa13f85b9453e8a6a13da3421465a94de0a532956433dcfe2dc7116e468cb5294cf689085a8556186e91053d8abbf907519c462907518509ed871329838d123fd5a28586f51d27a882b0ce23d4648bb7fcf4719f72d89b148e3ac711327a8e182aed4e871763febe20a7aa35c65ec53c1c7ac15420e42695c30e6a156995f94e711ce539947689ab347fbb5d26f0ed176ff2b842dda57354ab388e93fcca1feed20e226bb7fba4de4305dbfcfb9ea62187073fc7fbb5d267a885d8654cb5c265eabf28e3d455e1e9e0aea30332687a9d4b236a95ae8714244d4642cc31d23ee66ab4387b2644151a895f954828226996b8abc4d0ebb7f8ff1ff318590c3e9121fead2163eafd1a07d52b5cbf4c830c56ab0fabb5099e5a2acc503d4868523556bf17e41556c37b82ec7ab2cc552a243b57e3247faed5a29cc30fb82a26bb22683afdea8d0d53b4769aaf589861bd60e29e5dbd55582a855e83 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c306 : Batch (0x2000000000002000003000000009000000000000000000000000000, 0x8020084210806108420084200802008020000000) :=
  ⟨verifyGroup 8 8 15 0x6f074a1cce1a47aaacfe4308d06d46aad0e4b0813a4ce2ac74a8cde0bb4696cfecb04452e875588d8fb719ec1ea8d5caad7e5fc469c6ab1f6976588c3a4f7428b70f6c32ad0e1ec0b6bb438693d9f43f90e2acf6714c830c16dfebb7aa1c5d81952d7ac15567f20a43c2fccb1b32c1762d8da872de5b137a9ed1a18420abb219bc83870bd6267b0e2d7075a343337b2d462ac3edee7f0ff5796c6a8c307bc4cfac9629ed2e4707a9bd0a3241c59aab19282b0d0e067508e93e84157e7555a1c578432c8d51c2bf3a883992af65830b0c36adc7a9f6af899ed1a32cad20f4d14256a147ba0e875190b41433d1a4dd563dbec44e7a2630b14713748c93dbdd2e53071658bb1eea33f834bac096893e82c96cd211ac936aed0e3a47bc4c7aa0a4b2262e5c70f08d2c88d18aaf658a171b247a91b7f91b988af89aecf6a7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c307 : Batch (0x2000080000000000003000000009000000000000800000000000000, 0x2008020084210806108420084200000000000000000) :=
  ⟨verifyGroup 9 7 14 0x14f61a5c5383d60e7fa9d1a0c37ac1d2ecb08352841e86e3469070f583c1542bb1e63ce223fdda07f9f65e32e4f1982852a248d20a468e90f6a11da8d5da0c618f31fee3ad996970f35c81d2b546b2dfea73390511a4148d61a1c828cf4485f9927b0ad6497e8320acb46a9c1fee9192fb23a568e962c1d0a0e75ac1c748e939e0ea5448ed30c82b150ea32ad445291a2345c8bf46846b0d42bb418619ec7fa0f0b4b8b938c468bf226a161a1c648b91aec3448fb1ea5743a8caa11abb0c9618e315a4f5d8b952883b0d328725c7a8f5248fb628c52265db0d123247d89ebb438c90c57dc2c7d8c50f162c1e16494ba8c3e41c7a88920e89a65463d5073dd5c3fdea28c5f986f53ce274b1074b830d12b90ad78c1d470b1ea3c4b644d4a4195520ead2947a8ed1ea573a9052d878b1483b5c9ea343aec872d28614a896b87b1aec317213c165ea42ae51abb43c6c0837dd46be1db39ab8b8cf41c7818cbfc3d51b7fa17312823d4ed38e7b13adbdc768c5618ad6a876b2489b0c3ed92a5438cf0ed61a8441483659073fd8aa54481f4829bd963b5055fbd532186751f62164b61a0416d867d0f3828c37fa0c3fe3232e0e315f67b4b94b172f317e2fcfb64a0c3d54241489bd57ec30470f5ab90ca7aae4b1ea5f4874b248f51eaa13d8fb105799f7272d8b12fcce3ec82a1638cad89d5c3d50f0727aec838589960a2fc8e8aab17ab2d1aaf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c308 : Batch (0x2000000200000000003000000009000000000000800000000000000, 0x80000002008020084210806108420084200000000000000000) :=
  ⟨verifyGroup 8 9 14 0x20c5294e8920a4150603532a0d4e8d07153882a858687082a0d1a22441a8479a0a8d5b8ac508a10b971a356e1aae35396c3cc7f9e63b6274b0c3838ed89c2c64bed0a1dac93150e314e744a8c988f50f55ddde0e3ce5e5147d8971dc1c30e8affaf937074c1d775f0ff828d776d6ea2670f525e5b61846b0c9ea1c719ed6e0b92fcce7b53c6c4c6be4166e56d371d3319a874cdc56ddb19a09190a78d8a783878d6e1731a68c30e3899ec29e0f1b0e762bee7af718a6b823572f33d83dc4ce33ac31592fb4183549ece5eaa111964afc09620a243de82972fb15860c32893c7da1c508c5528c325a241587d89c2baf90720eaf8af4a096fb0bf50d2cda06a4b089bd6ae83278588b11a87abec73272da3576af (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c309 : Batch (0x2000000000000000003000000009000000000000800000000000000, 0x80200002008020084210806108420084200000000000000000) :=
  ⟨verifyGroup 9 9 14 0x1f6c9172b70f53e8fb39d8a20d72bb1f62b576678bf1c67aaed6e10520d9620ec362abc3d58630daeb720a748f525a73b15e21067b5caed4a890a72bd7630ca77687aaec12c815d9fc2ed02414d53da9d0a55c3b5927b0f53e9056485b6bb0d0e2bcb91dac916a56adc85896c146f17275368d776b0d06a10f77490f7a8629343d9b43da147a8836286b6bb0d0e17ec317e2fd867f15a835b81c67d5f98a7b0bf348629350e831d633e36cb538618bf32d02162cb17ec33e93d3cc753dbd55e991ea2ec7fcf5c6546260fb37089bd57e1eb1d5cb0c5c8ed0d66533aecfe1d2e314abb10f7a887bd443deb552c8f73d5d2bf418c9082bd4adb8d423d572c325a998cf38483d5d5a1c2f55caec7090f8d90520b1b4287ab8caabf438fb1f620f4f5ddbc32cbb7accc0bb13e32eb82888bccfb3391141cfb233052ad44c58fb9e992f707aae4bf3d83a63acf6587aae443deab739d771b538289ec7dcd476c64176f565ac4769137aafc415e63d4b21ea652c4415eae1a182593d70bd5f64140cd86f5509b47099e41d05162f53184b61842cb2bf1865fa1d063d48283ac4dea7d0bf7abecf65504b508fb2fc50b0d063ec17c6a8dafcf63d43d50f0720a83a27575d93c1eb058c8cb7d89aa0af1226f5a790b0f556c4c5da0afb938c39b96d5e8d067ad5f653e163ec315f73757876c2c33e6efbc38cb878799ec648c95797e83057b860e1e34f85b2e66193130b6d71eacba584156f65cbc7fcddd697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c310 : Batch (0x2000000200000000003000000009000000000000002000000000000, 0x2008020084210806108420084200800000000000000) :=
  ⟨verifyGroup 8 8 14 0x1ae2e556891f620d6e20d5699107419568d1320deff55857df6835396c4194e0fb53a0c5faad3241cab0f341a9d1a29d0e4f20e07089dfea7898e92b4cf378c50ff899f6a7438a702a7d0520dead0faa71e87d1aa34891057d8cf89a14d6a3145232176a7a2bfc11a874f57707af90541e8e147719ec42906ab20a57dfe7d88314e4690e3d83aeea267132066a1dc67b53846ae5571b10620e87083aed0e1075dafcf6f54c8eb1e67b0f641c8393c20c9e3511d777910e414828cd79bd5063cc35626f52c9050cd79bd4fb5546838dd6831d67b1feab4babc6b8f33d8316a21d351af85fd86ae10ea756425c07a9ea35f0bf3796143d5c96214c532462b5cd71351887234719ee360a8c4d8ac97d83a5aeb91410b98ecf5d31141482bed56f7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c311 : Batch (0x2000000000000000003000000009000000000000002000000000000, 0x200002008020084210806108420084200800000000000000) :=
  ⟨verifyGroup 9 7 15 0xd71116237b2c39e0e4322641d1398889cee7af70d70be41d06b95d9071025507115a4f2f91322641d76d7218ad2acb42c357899517dbdd468717232d9e3ed05559053dc33b3d4e0fe6507f32ae4172d73f83f85ad743ad46587b44572ab1071d33d7f837a5a1f10c8a32cf6bb52a24a385dba4b8a8e5fa28b79d35f0b8af32d9da4f570f53ceae93d2e26157a28afa5bd4afbec939964cdf707aa8ababaaabd42f2bf32deb0510620aa743c1c5f99618a8751c4e860835399635576f13b4719ce2a2f739df6c51aa2ac53b561e3b462b562657d4b7fbd4a59ee335ce41c52d7dfee99e8872acab8c965c743a5fe3fcbf968872ae370f033aed060fa62bfd463a4f753c1c3dd4e3a47f90cb0bdd471398a6441e8e32cc914eb1356be3d4a29d2e33ecaf96f197794b69632d2dabc4c57e8a4a68f07b08f70ab5c8e138d76ff2bf071c63d4ff41d762a2e16583c592e30f17f8e17ab2f167d28e3fd07b082d5fecbafba4336a2fb9e94720f5f1d6798e93ccce41d1d414ab510f55f8fb43d07bf9723ec648fb5fa8e272d10579913107077a8f31aa3560ef52c9050bb79bd4faafaa843d5c2fcf58cbec788aad5d1b7ac3c438d5418eb2aecb7ac142ed0614e6b678fb41470bd50f07a1a34628bf20ea3438ab448af2fcf63ac1ff1975abd060a5bd632ff27b112a3075c8d738ca8bed4e97 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c312 : Batch (0x2000000000000000003000000009000000000000000000000000000, 0x2008020084210806108420084200802000000000000) :=
  ⟨verifyGroup 9 7 16 0xab10594cdc5b8cf2bc4c4296ea70a14287d0ad6794a8515a5fa35466f0eb5086ba04ff51882a85568710e518ff2f85fa8cb7899ec569ae26556538a71f6ad142ab6493710553bed8a4145091a876191941d055fa0c3fc97bb43fd2f619075dbd6b6514ff1f620ccb07af9311d27ac1e8e20c20e16c31324a5423b47b5faac448fb4c8ad10576afd1a20b5b44c3b5ae71d761e1f75f07b5b9575b0ab41cdd6a2b09bd9555a38fbaf905ad9113b505ae83ce629bd1c7dd7c82d6d0a4142fd0737106a75accc3ed32414ad4691226471a3482a26ba1f69915a8d1f689a287fa0b5b1fe83d7c3a60f4722235dda82d74416b63fc7dc1ebe41474c1e8f451e88311dafc4c7fa0b5b5aaeea26711a20ef51da4d508f54c5375b94e0c36ba8446986bf55c6c4188310e25c2d8630c284874188ca228361b5c3851abf558545f75f20e9bd1c7a8d752d6e662ac62a24558ab43861aad06a116e2fd0630cbf55a647190e27b135b861a84bf55a34562dca70d75088d5faae36f706b3d95a1ec3da94a7448354be1925f5f9ed1a07a9ed42c3061942e32d883a84ab2991c388690ae6d2da9d0e0cd3154a8915a1864dc56815f83330c73afef2414568da33bd4798bf41dea590f51987aafd027daa853b343254f5f7da34216c56a90b76830e26d57a841deb55083bd6aabb82a8506af (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node340 : ClosedState 218 (0x2000000000000000003000000009000000000000000000000000000, 0x84210806108420080200000000000000000) :=
  (branch 74 (branch 149 (branch 85 c281.sound c282.sound) (branch 159 (branch 140 c283.sound c284.sound) (branch 169 (branch 19 c285.sound (branch 29 c286.sound (branch 59 c287.sound (branch 39 c288.sound c289.sound)))) (branch 59 (branch 199 c290.sound (branch 189 c291.sound (branch 83 c292.sound c293.sound))) (branch 49 (branch 189 c294.sound c295.sound) (branch 154 c296.sound (branch 19 c297.sound (branch 34 c298.sound c299.sound)))))))) (branch 159 c300.sound (branch 149 c301.sound (branch 169 (branch 59 c302.sound (branch 29 c303.sound (branch 49 c304.sound (branch 39 c305.sound c306.sound)))) (branch 59 (branch 199 c307.sound (branch 189 c308.sound c309.sound)) (branch 49 (branch 189 c310.sound c311.sound) c312.sound))))))

set_option maxHeartbeats 18000000 in
private theorem node341 : ClosedState 218 (0x2000000000000000003000000009000000000000000000000000000, 0x84210806108400000200000000000000000) :=
  (branch 79 (branch 116 c268.sound (branch 122 (branch 130 c269.sound (branch 127 c270.sound c271.sound)) (branch 140 c272.sound (branch 125 c273.sound c274.sound)))) (branch 89 (branch 76 c275.sound (branch 74 (branch 85 c276.sound c277.sound) (branch 75 c278.sound (branch 68 c279.sound c280.sound)))) node340))

set_option maxHeartbeats 18000000 in
private theorem node342 : ClosedState 218 (0x2000000000000000003000000009000000000000000000000000000, 0x84210806108400000000000000000000000) :=
  (branch 69 (branch 122 (branch 112 (branch 174 c254.sound (branch 172 c255.sound (branch 173 c256.sound c257.sound))) (branch 140 c258.sound (branch 154 c259.sound (branch 161 c260.sound (branch 98 c261.sound c262.sound))))) (branch 116 c263.sound (branch 140 c264.sound (branch 125 c265.sound (branch 131 c266.sound c267.sound))))) node341)

set_option maxHeartbeats 1200000 in
private def c313 : Batch (0x2000000000000000022001000409000000004000000000000000000, 0x1084210806108400000000000000000000000) :=
  ⟨verifyGroup 9 10 15 0xa18ff9d8759fe5d4ffc0e56ba0ab20d7eb909774bfc6068e3267697d86ca1711d63ce9f431d73bb0d5c79d1eab1914f3a6c651ca7d8ec207f5c479e0e9e51c2454f4f8cd2c4be3363046ac5fe44c53dd2ff8cd46ca5fc2ad96911aeb918647d376591316155bdd7f190f35084dd72638cbd6ba1e74705ce2ee22f6ab41e8e5c66f51085e0eea9bd8c798fd42dd25ecbdcde273faad044fcc1914c1aa789b091305d6174788b5c42e862770727f0bb1d85725c443ebb417a86bae42aec2c30ffb2a8229e9f1568db0d0c7f8b0c1d762ad86fd74cb45eeba2e4c18c1d76bf4355dae57455e6ecb1579bafe32504a0e645e70258c1769950e06caa0d4ca0ae3377a92f2af0b3dcb8cdc97865a7cb136855b0d2eff74cd456ee23a45e6a6abb5ea255c2af95a8d7c51eaf731078f919a397babdc4af89dd5d5fbd91f2a307c0d8eaa0ff8122674c64c09ee3f97f9ad4c1eeab9ad8c2ad624c855b24a1cbec261d5fb9828f8b58ae6f751b28a9d94b2ac27f28eb1c2c29e166a5b891489b56c251c2e4589169771aabf65a3d4616c2cb1763acff65a9c29dd65e53b89d5c7a8abaad135fbdcb88b1156b97f9431d7631ee44ebf7926a2ac772be7fa1dcc2ae8771a9b5ebb31 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c314 : Batch (0x2000000000000000022001040009000000004000000000000000000, 0x1084210c06108400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x3a5c747322a2874d1662aaac4658aad455da190b96bfcae96629d8af31965f8abba4654eee3618bb2e2cd1ee9bba5fe2acf779cd418755186c59695317262bcca3a26c398c4444d722aab196871ae5511698c8c5a8919b0d1c5998a4642c5571f5ccee8a55d7328f79227611664f87dd1c66c522653d477dcc62260cfb172f52a61eefb17e42ac47a44eab319a8e33d58d0b9d8e335110765efe1ff37bd8132c537cdc3d6bb2fb9d6c718bf30e0e15dbd9cdf615ec579d1e82d50bf28f95838b9c1e829a9451662ad964dd3515620e7337d157f555684dea6cb28ebf1960b340a85862fca2b2d57950b1acccb9bcd64ae1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c315 : Batch (0x2000000000000000022001000009000000004000000000000000000, 0x1084250c06108400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x2cd62f50389ccf63d4aabec839f673598b3618ab09aa464afb5f871a7c3da9c4f8a727de6b362b543fc6346956073aabed7e0e6e32fc1cd16ab64963313730f77dcc66a4d453b55ea4d62a4d4565e7154947a9fecb1fe42c630a77daadaabb0e1588ab6a9d6384558b1ac47baace6d57daff1aad05ee8e9bb25f6798fb3cc75b266a3cc14ec97dd14325f6ab70850df63eeb2c90fb28b793de6e192fbacb8429d920a77d9c7432caeb52853b253a55d4319250983791831946cd58a075276a0d855ae3097d9662fb25eac961c489f0c93da9c27df6b34e9410a770de471d851ac50a7799ee307557192f385550a7979ef317dcd45f85db2429d92f3156f7718a72fcb9156bb14a910ab5c8ad5f8c52fd220e6b306531a9d826d0b14887939a740239ec72b15f8e159862b254e7d7dc95aa1c66295ac90a762b84494c513e116ab58ab592fb15629d822b2c11c655b255a29cb915ee362bce2a15e5953e25e3226453a966ac11655c9823333538b55eb5d13f3ac64bcc648c179857b05f6a58a8abcd5ea1eef50fbbcac24c6ca9a9c4286e3b091111375d857230d917aa347b8bf0e6ab7dc2daa0f7b0d04295fe3ad32c3097758eb528eb5db245f8af7b9554c52e14aeb1665fbec662b2eb2b2fb15ef726b5459835cb69f1eea557bcd8b2d0a113f35eca314317656bd0de64fd3b42def611aa17f0b7d8b3315e7310ab61ba65a2fc53aace116697a6ed51c6989c26abdc6b957b28b398bcca8a9e2977157eaa56c6ad8c70d7632ff9a8558ab70bdc5f851cf6a7558538389ed57516a842e8f5d1472a2a72a2bf6adcc4ed3739d8dc2fb0fb19d4a2e5560f2ab1568b1ee8357850b5d3ef3929472ae9b957b2cd45982cb2f9a98c579028da0b55eacd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c316 : Batch (0x2000000000000000022040000009000000004000000000000000000, 0x1085210806108400000000000000000000000) :=
  ⟨verifyGroup 8 6 13 0x29ad7139abaac9cd4cb193fa694728f25888a3d545fae6334f29e9fc4c1474e55628e9caacf65353d14daccfec2b96b84fb15c6f314d708a5286ed2b2e19c89eb845cce49ca8b1989bd450d9e335ce58c6797b17b4f6b2c971cfc3ae9a64cde722becd18a8116338d9ac919eb18c93b29ef327e2c54fa3c2c6b883738e379b1622fb0abc2ce79a838e9eb9c2e9a3a513226b126a62bcc43dd2ed18643d1365b86721ce55626ed8c89dd54718fb162bfaa98b4d1ce7d8f39dcf622fd065bb5fa3f511ae885d843cd8a10bb0dd67e3d68f599687eb84739963ec89bd6bb59a28fb1fae1584325438793f7dd64799c254cfb27ef36293b7ec467a464a7ae462c3c9e94a29453b258afb1ce3a6c242c2c6176165bf66af1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c317 : Batch (0x2000000000000000022010000009000000004000000000000000000, 0x10c5210806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 12 0x618cf282c3b0ae4ae85ce7aa76a88f8e1629372bf3123f636acf6720d5a3cec858a3c2daab196bec578ac937b2b167238c03f46abc57a7dc6c596bcc35e1e0d79ec3c173819fbceba1f45d9744fde69da7c7d9131e6b53ea3485827e0ebb64852acca3abeaf79cb58a3845d67b3f20e38470c1d9eb320e4ed4a057a3577073ee7ac56abc43f873558b3054d8e7aab5c8cf166054bc56655cfd72d7799412273d0b91aeb39e87b0ab9eea2bb9dc3c12e2951a54d533db1a633913e57ca09859d93b89dcc57d7371a8cb60e0cd2c6d7a0c3c6ba325352f98ce4505ae4fe2651e632d85bb451c9ccc616131bab54167736a8f49ebc58a25f75262bf3ce3254caac7d37169a3cb429b3d668b8c7e9e51e773f09bcf59a2e69e175668c4aad755cb5677517d84bb0c4de9ab917bae9f615757b35e73b7189cd5c0d5afcf4708c56ae1d4e4e4b317e418d553aeeae7b1662958af3098a2dc24bb0e26fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c318 : Batch (0x2000000000000000022100000009000000004000000000000000000, 0x10d5210806108400000000000000000000000) :=
  ⟨verifyGroup 8 6 14 0x157b2d14a2bc455d5db28595ab57adce467870a9d8a325c625c76afc1da81bdb3d66f718658d9626b3926b45788a29dabf7bc2c76866ba68a26b4b26b457882a47ab8ceac30b16587add5639f8b2ac61974bafde70ea709fbd581afab63d4a2ba6c7379c853b1457b8c535515485aba67eab7bbfc7b9d65cd630306bdc968f5d27f63a2bdc515ef39708a2b5427f4567bdc578afcbd4e0b967b85ef397a89cda46ab14ad12525ef77a98a5166b5d78bec4dd56798bb30c5d93f515524dd56ff3cd4d5882c2b15ca97450e3175a2955b0ae5633b2c62c2b9aeacdaa8fb58c3ce8f612f25e47fdee6e3ce8f5ba2d045fec230c5db14a8a5ee37f8a118b7a91f598abcbd5eb97982d3514be8eb928e51d56cd7dd35aa156f71febb054b9dfec32c630dce30caab5626bf18657d377fb2c4c4e75f95516679ac4c389ae5dafd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c319 : Batch (0x2000000000000000022008000009000000004000000000000000000, 0x11d5210806108400000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x76a3476d0c2b482286ffb8cd6725a4a99fe7f14fa1cd6822945ab84b9987b894daf855b86b60bb9e98758d76caff0775d9421865daa5662ecb294d9ecd4e153b5662f50cd0a08e7752836355b5c545664f4b2d062707768e1135529da2a5aa565c3391633f9aa58dc3417a9130aba5da44e543089d7e7a296bb97e55da0c962b2c559c2156c92bebb76b5e6b512a2bf86aaaed229c62b56c74178c9450c226bb20ec3cabb6a21cf692a763a08ff1ff3d30eb4907b8cec56e0ea78a8c1f0f4196839e873d0bb1c2cb29f87539cf41172384ff6583febebb55dc7519a8c3282d517632dc23d5ab3b28229dc3130cb177712a38753bfe7220ec304d54b955d9c2f10a8b2d4e296a6d7d5b7a95b535d2ff0c3cc8bf1775b8995b30c2954ebb7a9750b961cf7a7504b1b0c57e9abb83b5662fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c320 : Batch (0x2000000000000000022000800009000000004000000000000000000, 0x11dd210806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x7fdd53eb92a2286262ae7b6b89cdd53102c87b1adc6eb615caec58ca1dd67a19f7398acc2cd9e2bcba95998ab576d52ea32445d86e232c98830e7bb8d2c64d66c2bb3a8a3dd45d5ab3d17f5da83619db14b4a8a18259d15ee1db4319633cb8cf56661b86720ae41b0c4c5aab3067418ff3faec0ca7b618cb4f84fbc5768d2e2262bb5c6be356d257c6ada5734396bd42c4c376827c0b12c98d85b8aed72ed789830d5c3d349d93b625da57c7fba69b730ff555db71a895b163a6a8e56cb4d8d322b6c30bb6abd414d8b613adfe8228b4d157a2ac42b7712ff63528a6ab77fa0bfc9ea5a30d7315ab9a36aaed1661fe1ed42b111655562b30b1cf4deaf658b92a4af152174f61745c9dd1623f3d57a8586e19c85887e29ca8ac4e6bf0f125daa08b589cc3dc4d7e151afb546aa7d9a334b1885b0b5572b3025d72a1528a70ff70a8562cb17203a6c34173dc54a47c8b07b52aa2a74c8b31fe8f8d539cee39cf133a9452941568e71daad0a930ba4ce994183b48b58ae57e51c58d34789feed50aec1ec7fa2cde2168b06b9e84f164f605d9e858caf3d2cb85166f14a2667a9f5095714555e8e8b16638552835f8b8c7c8f86add46ac7eae0d5a2d1ef6754bb0e62fd0b90a1acce5c214144d435128e28f73a8cb4659ae9dce5da166303636595f618c3c4a844f62657c51e8b732bf6370d44b99534b4585c345bf8bf1c2cb9bd05fa15f6318a33d5e8b192678cf578ed4fb2c5868e276b935dda56d47a0aec545416a939113a58b11579daedfb6122751768af8a0e0573b1d4467963658cf0ce6f528c50d752ae4f76170acde325 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c321 : Batch (0x2000000000000000022000000009000000004000000000000000000, 0x11dda10806108400000000000000000000000) :=
  ⟨verifyGroup 9 11 14 0x2bcbb0c5598a716517eb1bdacc9dd5e4af70c3708386af3919ea0bdd42196e1788f129f3596bd4a98bb5c8bb788bcb84bb1c2bf588e16185c8c3749714f45dceea2ed2965869f41968e9196b130c62bcc9ba76142c53d682d51422aeb1538cb137658d55ca8566e19c865a9c6195f53cbc172f71725fd55c22bb7915b5cdc46aceddb57988a8a9c6195f53cbc30dda5854b1253dd454f4f29e3842cdc2bf057de596ffa8cde6afd113659aa4fc2ed93716282c556f71475065a2c672ed928f10b1d3e822c787061a5f0f4fb0ba4c395b978b0e1e9f51151718a294555d8453ec34374d5c65a2655c9aa8f55a8947a0cb451c55cd432e8a3ee8ee1a89534b4a78b11f6e1a3d1683252a69f8ab7b8e111625f1f578e3052a8586e93b9ef451c313abce42d2a78cba3d44618c332e9e30ccba3d15d21696aae4bf16251d4abb7d8c31875d052a0d76e719a384a14e95b96874d86a3478fcc5fb0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c322 : Batch (0x2000000000000000022010000009000001000000000000000000000, 0x1084210806108400004000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x8925abf28251c9fc4e5a9cae4a885ccf466acec6173639c8b95c50b172bb0b9b9abeb39693b045a95733d2ec57c30d8b615ccb5d3071aa27c53b3453b564a14ebb33466b1672151a7a7eb9085d8e7e5469e171aa2a33b1519daa761669642fe16b196bec44d723367231466aac1c5663258ae396bcc7498a2272579841a7cd518a3adab3d7d8c5059ae2356eb3d89c1e9618a3a6c65065f252a227d0a588e774cf61e3143558afb27f0b24a225aa0c374dd45c9658b0796bc458e1e0994eafccd62961334a392daaae4335e73b13dc39614e85fadc2fcfa43e7ac3b88af9870f21e96c2ed23351f2172dbacc5c62c7530b1b1d54a3cb45759a252b9a78b99dcfdf613b71d5c5b99655e628914a186b75f93d7880c324b849b97597964ca30c96b54d75546ae4ab8e34deaa176c930e7ac58995d11f71d34b1d54b8939b2889b8d8644c61b14bf5c8cd2fcf32e230339b2c4d1609f3ab14a6bc45f98a8957d5c2635789d2c618c35fa26334336ead519ae77dcfe32fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c323 : Batch (0x2000000000000000022100000009000001000000000000000000000, 0x1094210806108400004000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xabb553f28af11ab390cd2dc2445ca05dacf598c5172ed79bdc2e5ae13fb1bb5ee23a948e94769b3f1aa2e456b2e3b4578c2c0b7459634bcde8a0b566aadee9c93f186979316ace5ea1ae35c1ac976bcfd56f70bb489d22ec4dd72ab6bce5da172ed2ac9a9351ddae4c44a66a53b5ebe30c6baee5f4b046b5c32ab56bc76a230c619acf73a69b3f1615d66aa68c529ae99f9351874d9bd15e2ff24a66945044b3e4b5d788b13cc5d99ad57abecaf897d96aa0c579d6c1978119797b28b9e36bb37a084ed5fc3bcc1d387afac6ff19262bde9a0cd2c69dc1ca479d343ceea1cf65bf9610b7b2a2f061963a56eff2ca1f62c4a37f94b9ec62d32905dade2632f7944ce91dd970f4f1831574dad8798d544a2c0f3b0c4d1773183addec196ab7fd8ecb372b6a68e75a55e0e745e0cb4abf2632c39ed23ef06cd3a70f47a28f528b13131af81d361a28e9a0d969eff0d57a9418986596532d4f877fa74628bf2dd6647d56f7a58c94bc66861acdd25fb9c9bae21db71ad93b1e7452764ee7232453bce8b870bdd56763ce8b99b2c4c08b5fb0dce314b97994b27371155b8d6c1aa29ef73baa8c3cee7232458bce8b6589a743346489d3aafdce18b4d2c5e656c6a9818e864d166f6589abc8e94db1864ce626f7ab8e72bc5f8c6a719a57a0c62894ae44f8ff45abc2bf753daddaae31ce6696e1f72919b1f6aacc7f8cd5f87bafd92584fb6aaac669ce2aa8eb9e3e28ae7a3b0e7efd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c324 : Batch (0x2000000000000000022008000009000001000000000000000000000, 0x1194210806108400004000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x2adae2bf3d504a0987638396313d8993db893d19ab3b1c1e52ed0acd7d635367a2bab1cf41d37f1c38115bc0de6c74104fb159227b076ada432c74bac0de9d42b5ec6a793d2d34189d464af105dbc5aa565c226ae11aa708e1209d21aaa166ce65a14a4bc65ba562ff17616953eb2831566366b5662f51ea20e30de3419280eacda6bd474bc66214e1421ab4d9e9ed6707948e70b8e5e62a684c5d397a78a739e5f690e1226d598d5c22658cf42cd6f65a984f6e3431ff4daf89ccec3567aa6d7c83d4c4c5d34fb487a8c9538e32873d65ac45c94f53c4eba4ec356cb134c529abe1c15570d064a3d474bc6623846197f0794d8d16172659556acc4af8c353444f2f4f18673cbc89907af861e5e9e1322644e9e38e5e1f1079493b1ab3d9895357d579a8c4649079493b15f6acf66257d579a93d17690e3ad907af87fb2c83b0c2c5962cd861f0e3ad95b97874bfebe49c6830d6e3560e30dce29ce72b6afc1c3e67166538c33860e3a5ce31b4865626948d5988c406a9bf2b139c861b566249ab8bf354709fecb0c5d955fbc913b898b8fb0e97ab0e94ee9a5954d4eeae30cce2e353171a1979a6d7c18ae9a68bcce6cb5707fb2c9895f9e8e742c2638c3ec33393513d8997465ba44f8e759ac46218665ac465ba4506ca9ec4c9f6945e1ca09253d66a5047fcf65217265b8458b5663634e858ba4a9965c38e116ed508d34869278fe384d545aeeaf13171a996356cb8d4efe2dc74d8cbcda69f412b63fe9a3fdc211650507136acc65afd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c325 : Batch (0x2000000000000000022000800009000001000000000000000000000, 0x119c210806108400004000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x15f9ed34a08a8865f2363a6d7e7b25070a26f517658a8e56c5a559b19ac70ac6ff3d9483dd8c3b4fab12b6bdaae55ddb1392d142fdc228f2567892bc46689eb35da24b370d67f1e28b67acea2f70bb0cd9eae456c95da186e118657dff310468dea16182ed3291768cb04595d422a68b89b0dc3297ace4678993157623ec5619511061ed665045f95f5995f61de47f2576857dff391fe2ecafa0dab317a9891eb59282636be3551b612c6a0b124c476c94b1abf852af89a88c916662b54312415cbb6c218af5acdcc7bac25fca6d8e822b457ec2c522698bd6b3750cf45857c4d9655c315cf63618cf0edafe1cac8d7af95b4b19e3d56233ce9159afac4af635997f2b35f0a53f84cd5cbf133a4234cb3e88b59ac577791619e865a5cb0a958a7adc5e32d27aa0a3a17e6ad7ca3aec528a77fb2e624942849de5432c58ace7775b0ca4619aa1ab75948b129cd529a34b0d3a2fdef31ab861b843c5c3410c3bf969a3c745368e29b1fb195355c33572536eb4745852e8f411434d4ecc439f261cf7fab856ef747b48c2dfcc4a82a6da49edc6c656c5f8a98f5c7e45636315bbdd1cad8e7122edb1c7cc8991c7925ad845b0c30f22d539eff57baca68a2c630cfaed0ed9d85cbb6e22777fa6bc451d558e96355c5f8c37adfc58b2c529aab9a6cc4a2ab602c5970bb1d355b2c95ba3d065a22c554b8b3506af0b166acca9a1611ae16688d58b2c2e53b738a0d8c2c6c74d56efe2262c6c69695eae1fecbafaec624d0b2f81b1874d8ee2062abe9b5b2a61728d0dea1a6d8efe29a3b4bdd3577872aa5dd8ebe04f03eafc8a04516e3131723b69ae9abb0e72fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c326 : Batch (0x2000000000000000022000000009000001000000000000000000000, 0x119ca10806108400004000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x1ee297690b59fd7e7af127a3de964f52d98bd4296f59e94527b6928a9ed8e824f462abf2d98ba4262e98e8ed5144f6be15fa8cf67e3a68b1d2c21db61a783592ed7afcb5e22dc53bb44dd4b53bc478b8c2b25467a594b2d464b7b9f8ed18af317eb7131a58f162b9eaeb37b87bd64ae8aeb86af3927a2bf3d0c378d667f1d055daaf12fe55ee655ee2e1ac94b1aa56dc3579ccb49e991554ba9fef1a28e10b4b556e30ce14e8aabcd9b579cca5ea3b4619457fcd4928ed2f357186658c376c96c2f11d2a58aaba4f78e94f2eb4b1ee38ecb3f9294b1867f8e92b6595bd3e5b410cb30f7556e969795356d4518fadceeaf310e15bab61875d0b8d970f4b9f862b249d961b2b545c86a85d46ae6b6e1ab870d4c7bd04aa83154f5d16f5779d966f397ec4c3dd1d74889cb45d97e4e5d227c1435737aadaf25768f7061a14ad15b4574c7451eb2354c5b094798cb5e23a52905fa0cb7b18b74ecc4b1cbccb8e90835cbedce162af1c65844a7476561a2c94adc748bb7db9f0f4f14174858557419285d9974f14d1d35bbd88b13acbc3966634705fd366254cc5931bfe4cf7a3cb438eb61d36156c1774573d8e3f391639c8b1ce6aa1f7630b2deeaaa1ce4385f62cb4f71ca6c33f04bdc535b085c5c7912e72f197630c5648c54c828572bb70c4e72314e31972594935186515576105593f35b0855ae43bd8c9da2a273974d5dfb0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c327 : Batch (0x2000000000000000422000000009000000080000000000000000000, 0x1084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x15574d2c6bd4458e963d450696e97e8bcd465b4f1d33712f9c8b8d3c62bdcba8bcaf6b1bde6f452ca5554db187be56b7397fc64335722edce1638c8e774d3c356c233dd3377dc547e959b18ed3deb63f47ebecd72ea19673ba42c2e94bd45fa2f232e8ae90ed1f6ad3ac662b87a784e5ae455397491d96bb454466ac5c614fb0d0dd2fd12d1d34d62bc6af0b05cbec3b5970b0f3306e37fa9caf8e3ba8cb58eaad7a78afdd428b4bc1892d955fba8a2d955322b5fb4e5c28b9da0925a88d70b2bcdff19496eb4f14f7a8d718a35d72f37f94f3a458a62f5a28c3bacb1b3ea77917ba0aa61e6c53a4d77fd6e5e186e9132772a6ed18756e5e2fe2e5aee366bcc4c6ea5c7265d4538ed5cd972e52d811d2b9546aaeb2e22cf0e31565067aaec646531c6d146796598d4efe5d52d18a4ecc564b8c4c5c6d5adbdeae5742e59658efee94bcaea2a324b1ab274c9433f7b2d2b3bccbea2fb0b3bc8a8d5cabab76966bccb4953ab953166516aeab159a2e0c56874b3d663f467c9557790cf2ce4b85b198960c7488b71a9459992151c1da571669e6b6f79bc246483f5ab5f0c32ead57e9e35771898a9e16978d3484d3ec629f31282978b4d34a9d067ad527284bb70ea72f697d5deb0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c328 : Batch (0x2000004000000000022000000009000000080010000000000000000, 0x401084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 7 16 0xc376b2c61b5c838f33b61241dfab906ab8dfe32de23b4172ed38c2c1148ca9f89a093f23b4fb8bfd560ba25dc63b5aeb979907232f56786aa2ab916a2d6165ede725212212d55bbd6b21ff1923a84b5c7899f07a58f52cc71966bb0f57fb2c1e5aa8a88eb55eab9013a85923fd6965972ab0ed16653b5572f31aa848d58a8759f7197ab3f06b11663547e1ff373387f0cb3ea352e28311455ae3b47eace0e0e388bccfd62823b097fcdc23b097985cc25dad72122cd8b07aa8b98ab1ae4785bb4565ae07d5ab5e22f316642c3b54307658ab71bf64a4b483a2b391415c8b78792d83c25eacd19e516c628b63598a2bec35df70b1ae0feed59c1e8e42c7d96e1ab65928b1d75597ac243f58a315fe1dab90ed3db25af199f9450af7e866bb567071da54dfb091923d58a5061223ac57ec666ef727622b452232da3873cb69e0a2bb542bb28ac316e88b16fe14a890e73b8c36ba8443d6633d622248498787acd4a1716661876a8576719287922c62a5c3152e532ac7b8a13fd86b7088a658a33d3a3dd0766acd0610ba7b5c23afd85d1d960b383b9c8582ed4a7f76d344456e2cdce30ebe32d1d088b15c6b70fd858a183b0e9a51042ddb1546aac0a6a53f91546b3c142532c2ed0e8cb1de162aaed388c33356e24439e5a2cdee51629d572e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c329 : Batch (0x2000000000040000022000000009000000080010000000000000000, 0x4000000000401084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xff212d70f5758f53fd723ec3151aff538f5212f31c70bab88c9e6ff172fb9b84def28a915aa9348aac2456e73f6b915212a087fdd47fdce7e3248e860ecb51a7b15fb192321ff739f8f330ca0b55faf510f4747dc456a5087ed4487bc593252e8a519e7d8679de1eb318220a9c7aaae232f51d5fe1aaa9c25f61aa29d168d79ae45c8cf465f635557878e385a84f32f0757e885bf64a0b9a1d3c4662a24ad584d1c6a8a7c25fb2f0d584d65f63fc295fa14afd7fb2cc90ff5b83cc2572425e6d5719150a155b2476b2c8a9dab96b887d042adda25b713885cbcd6e355fb0911dc88fdbdaf2504fd3feea29ccb51c65b5f07197aac442dfa2e48e892d45e70918a21337aa8ab92bf5c613979c4414325798a09fddb096b939143ab95b79c25eacd1ea35e163ec7d1e6718d57dc9476867bedaaf5848f533c64944629da3b61233ced7ad0c67992324c58e9f632f7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c330 : Batch (0x2000000010000000022000000009000000080010000000000000000, 0x4000040000401084210806108401004000000000000000000) :=
  ⟨verifyGroup 8 6 13 0x1191aeb922a3f46bbb572196fd4dd1507eb8e7f551723fd974b1922e5ae3f597758c90f2823b65b090cf9fc6441d968e8712ae1232ccf8cdd467d65eab119220e47632fd628c10c58cbfc8cb3deaf712d889fa454969fb11628ff28efd22ad71fa84c1eaa22a1e6fdc8ce4aa8adbce83097ab3458884bfd6e1feb76287fa2b39186163659c88aa868b7f11976859b0459b163b37388425fe83b0c61aac7b8c52124750b9fbfd86b71116285bb3473b14e63f586b341852c250f1863f5625dc2c849199bbfd9620f45217611da28b55a0c251110bac9fa0ab9fa175584c7572e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c331 : Batch (0x2001000000000000022000000009000000080010000000000000000, 0x4010040000401084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xed1e6232ff41ddab914e5a479c549bd7c445fb577182cd3aed1f6b56b8ff186fd2865d5e62e5f7097a8fd2ca65d447686bbb5fe7ed341e6b57190b3cdaf251098c8b9469099f87fb0dfaf52e887a17254641fa7db5632232fd456aa42d411e67eacc2dd4aa71c63f5f66b1e67792ae48790fab8ff186fd9fbd4f32f22a1fb418484b6eb112227d1da3f5c6355f7555c8fd115a6ae49fcbc7f9924fc5a5faf36ab8c5591560972d710a76b2e32172658ff8ed049687ed568309115aa87ed36f6bc8eb4553f1652bd17063f47ebfeeb197aac47a8315fafb858d54b46092567ace0e33c4b5c6d51aa969f4968b7a0bd46a95650c96123d4cf0c97e94455dea325fb431da3cd8a3f5923ed9e7d8cbdc2cc96c2e4a41c83c95fa0d7929257ec2c39e4b0fa082e476c1ec32d12d5c91d6b887d55eb410fd1e759b0c961207ec5422e069a969f4719fac510b7685ab5de72588b3432d3a7682cdee88d664a20ecd0cb7eab2b12162cafd84bb68a1969d0fdb0bb45b93b62c465a20f1110788da42c4c58cd141fe58e0613551e22cdce42507af87bc2d57598e841c5525045707692359e604bdda57585d643f416346ae59efb8ad841d6ff6090b588ff11ddb190a3c2de233df643cc583c469ae9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c332 : Batch (0x2000000000000000022000000109000000080010000000000000000, 0x1004010040000401084210806108401004000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x3d556ff083b0c7badd9a0fd7fcee8241d0b0f785c943c5863ed0b67c569aa511913acf7a85ca947fb2dfab10fb30e5a41d9a18afb0c362bc62b11078cfe16186acbc4c0d16ae21641e234d25b5525a788f755d66e63fc73c545c955a2959a0c2ec65545b8fd1ee3f20e32e1618ab77f9d52e186a578d341fab373cec535fe1e35985aaed225b07afc742ec173e919a395b4b68243ebe20eb916719678712723510fa0a7e1d1257ecb556ed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c333 : Batch (0x2000000000000000022000000009000000080010000000000000000, 0x1004010040000401084210906108401004000000000000000000) :=
  ⟨verifyGroup 9 7 18 0x14ac376b2c65b5c3f64a425ae1fb2583ae47d8ff3ed76296ff2cb4101ff831fea0dd58b4f7e96951d798ed448a82e58a7d7ed36320fb9cc64426828d1ff3f1864e5aafd7a80f6af288ed48b243f58a6a885aa2251fa85885daa10fb4769ab5928585af091761771950bfc6b87ed3dc70b0af2edfa29daa67bec598b310939b5d722d4b30515c91a8b53bccd62943ce32b3082a707d99c425f679accb244484b5c7e9e6b33b8b5212aa8ed232f51a88ad349a8d35ae40e9fa232fd6a8858d78cd4479d05daa13ccbc59892e0579659193adae3f42e5fab31723b476bf64a27632cb27642e8e1fb4d3cf2e212d50d559bf48a21ed51faa13cb8c84876d8cfad73023f6823f47ebfe32f5ba9092cc29dd7191aa6496a1f6a735e327d0ed8487db546bbb63233ccb212fb196d792a842ec1ad542983396476b2ccf96c954a25cfd41c8cbedaab93023ce823fcfd2ab3f8cbd7063ec2e5e61ab097aadc5a9e30bacac4b48cf1fa7aa0c67ace0e3f46baae163b46aa5a7d1faf512d7d8cf50c96123d4cf2ca6494476969629923d59e7d8cbdc8890742496c44fa0e379c458a4745448ab5e12f31aeedaa8ed216fd1e67b8ab7eb8c7590b7b888d848493f88dd5e6d71da193514edfb079292d1db3925a768f384d05eacd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c334 : Batch (0x2000000000040000022000000009000000080000040000000000000, 0x401084210806108401004010000000000000000) :=
  ⟨verifyGroup 9 7 15 0x3247890b7e8cd3c4eb29e9bbfe32cb21e2e4285e70913f8cbfc6a8cb53939abc3c7e90f7f8cf12e45ae5e6791722eaf3849197f9ae5e0a0cf4989e70f0f1da4c6ae25c6aa0de7096685cbf4aba9c0feed84acdeef5075a9e222337315398a6e4fd3735ce4a797ba08cf0f2d592c265e14ed51731516a2ad5b0b067ab62b191114254e23309559762e62cd2e4247945b5572fd5889fc641aac517f53bd68251e5a106d50c16ad664b097bbec889151fb113c90b30f5f2163f6235730e53f0655c3f6864569f87ba939050e638787d7c8c90f55e634dbc9744570e53f064558322a30dfb87b490f21f5fbc8f51eb15186fdba9e65e3fc215fa156fd7fb2c3fcf18eb2412eb923a75ade122124256537ae5fad55884c61ef524a555fe0d5b2bcdeb091aa24b097993d7f9094942958665d3e16fd668fd0fd66993191657e9fe2dcf36292d648fd0c5a091aaf14e35adc5caadab097bb8c8496e42464beebe3de1642c3ce22b9222f107884b8cf3212c50975c825de6b959885325c7191330b3e8ff212c557c1927bc268f0b968b08c927f1958c248487379c45d61ef190b13bc2c7fbd485c54334ffb29156487111a2c4b93fcb47acc5da12e21556b18ec2686d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c335 : Batch (0x2001000000000000062000000009000000080000040000000000000, 0x40000401084210806108401004010000000000000000) :=
  ⟨verifyGroup 7 6 10 0x44483d7c57e0e5061e2635f16198e1d3f888ff28707a59e465867c2c41d16cb50811a946b8889e5aa970ffa786aa5df632e0e8b5cac4858cf18ab9ace0e5ce7e19f0710b29797c796131f750c538dc48b09abbdc45483c46c241eb257d97222790f1a69072874db0e1cb08aad7f2e584f357bc911223613fc629093fd8625d62e31da58862c1cfb88ae6ea16ab11fe58c747dc46d2e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c336 : Batch (0x2001000000000000022000000009000000080000040000000000000, 0x40000441084210806108401004010000000000000000) :=
  ⟨verifyGroup 9 8 14 0x51d831476b8ce4ed163cd1d84dec465111d278c2c5ca9efba68fb9ee1c748ffad8a0d4f0e53464a633daf814ee37e8adb55eacd24a9d8fd98ba69f0f13d7ea164f454e7b377d8b8c2d3b083d563a3ecf792cdc7d8ff668bdd566e1d6f597d061227a5069e3549894184a9f0ef516e54d6665ba41867ecf69a4c432e233dafc1e1f6329a536223c543928ed1db312aa4459b25074e4e86356ab1d8483563a3ce3355222354bcbde334d169a195f5d4bab569a3dc658e961c1e8f317ed5c05e5db4d97c65fe4960e23b077b9071e32587911147aabb474a823cc75d1eab1d84d2c2bd3a1ee85222a518660a75663f43c69b155086ba248ec245667b1102adfef7a6c647d95f1feb1d86f6506e614dc1c753db4934223598e9599e9c4848e92323f62aa12ca3ee2a4467ac52880a514a2f2887492a113a4f54ac53ea0e6e5041933d7dc5418afb046d95aaf5a0c247dc44a7ac21fef51f7471f715aa83fd91c2d8c8ad847eac61ee64b16c2456ab711ef691fe615ee8add69b19538ed0fda68fd9ec44888e38586aa2c22d9ee97d9119ec543547f8ff7abb6aa0d721791c2d8c8ad847a9fb711ab691638a8ff1fa7fe5d3b3d70775a6c6457e9a9e8ff232fdaa8f115538a5c5a5fe0d6ab79a35ae3b47e94d10b78d670a3feaaa52b3157486abf450e9aaabfdeb1d5c873b34fb1617dc54799aa2cb7bb0c24799612f74d7dc464b3f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c337 : Batch (0x2000000010000000022000000009000000080000040000000000000, 0x1000000040000401084210806108401004010000000000000000) :=
  ⟨verifyGroup 9 7 13 0x7d838daef3053bcdaefb62c44a69e2535fa0e77d9e6c588c5457efe3243c58a8b9ca97071fe3c5191db096b8771e2b31facb8383cddb111076183fe630765bf41e6b988ad42b5e3159e9e408aa95f68b6499e1fae3071a95160f18a91d0aa11e23c62a1077fa2c7f94e857eab59627aed1923ebf4b5056bec42b5d57153888b0f60ff65bf51635c971768b3fa9572b10ad5a91959909286f5608ed3ece3648ed212f50b3839197ab3c849092addad75c8f30f384a944254e41856c25c6c962bdc838af3adc6167070f7799560c552a5d86e308859c1c14b916189fe147d57b8c921eeb31ee2d5eaab0b51fab17fb8d4e1fb0b0af29586e31ea43d077e858e334184bfd963dc225aeed08d8c879a350788ad46b9fac511976bd572cd0ff7ba721078ed56124548a907afcf4599fe4f5c77f23a2ceaa44462c567b37388ed0ff71adc59b3c3ad4a2d483a945a9d6e30c53abfc920d65118a509d4e6c341876aec8790f7fa9445452a2d42b1658a0c24a68f19ec4487a1642e62285dafd1553dc84de53d528ff7ac7572e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c338 : Batch (0x2000000000000000022000000009000000080000040000000000000, 0x1000010040000401084210806108401004010000000000000000) :=
  ⟨verifyGroup 9 7 14 0xa9d54acc947dcf4a3a137b27b871ea9e8a1c260e38c3d556cd2dce7a796524b4154ca1a7b5fc3c3c9e854e7afb9b90b2ab3b1558e9535664b3784931131a68ac861c1d73a6bc6bf3d87d8c9e87ed1c838fd58cf6ca2834f0f798dfec215b43e9b3b15398cf6c61d2cb0cb5fe3b311ea74d04a187ec766214fa1c2453e76e9a0ae453e8361b48ff1ff1d21ea9d0442c0fd4d7ec76624244bac42c6f34d1fb3d888a3d3e82b92be1f7110ed7fba69f61bacb4888e73a94d49616045992b1b1d35fa2cb538785969afd0fdb1c4454df71529b199bce41e6d78887dc5418ad77dc44d622b191565cbf442592232b9425aae30d6538ed0e2975cb5d622127fbd449612425fed71fe42d197e90b2838384b8d9a42c476b30928e16635d5763a6c65ee38c29586536fe83119b49c725086584a6d7cd6584a6166b716ec511acf1fe58e1783348c31eeb3768a125c7fa35aeb974cfc5a4506d2e9163a6c65fe15635dff4f141b48bdd86cb3f8483b69ee9879471da6bd7c7faec495e27eb2e0f4b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c339 : Batch (0x2000000010000000022000000009000000080000000100000000000, 0x401084210806108401004010040000000000000) :=
  ⟨verifyGroup 9 7 12 0x13dc3bf4989fb071e7152a23ee3211715798f11153ea447eae616b11ee61884b15e641cbb1fa29efd8784bbf612ff52825b0f465fef5083bfd96fd58d04838ad336121fecb0a77dc24315ff197e8fb2c50929b198ab24336164ddfe2baff22b0b22b096b9090f784d0c7b8ad93faece5ff197a8a51728d109a191585b04528fab116a1662e6169d989190b34ecc44253ac11c88b1f56271748cb28298bd42ed724b465979abd16722ec6587561a5c1cceaa198bf430e8a5fdfe11b4511a32cfa835cc260eed09bced8a41c2e5ae30dfa8acf4f20f162c542e61645612ed7491914a5b90759ba4b91197e8e379b159b1110b446623dca9bfe7a155bdcfc9884259b839fd3c234c515e42572cd79d7dc63f4426fe9b86f1067b5cacc2365a235facb83856b3466b8c3f59acb1fa535eec58c9070a0cb5fe7eac48393f7fbddea514839fb55296616c64df1af715784865d04f1a28c12b50a2dc5056e235727562c2c4fdfe83cf4739551e34585c55d31d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c340 : Batch (0x2000000000040000022000000009000000080000000100000000000, 0x10000000401084210806108401004010040000000000000) :=
  ⟨verifyGroup 9 7 16 0x61b24235e624479bfdfb1d12f789fa33497bc4eb1da9bbfe32cb1fe232b779876a747ba95723ccd515638a32ed5091509797c244c52fabc3c76bdd6643cff65858e7e3de32ff2f2285e63b5ef0915babc3ceef5111a395b51e82222cd3de9a29b9362cc5abf8528651ec250c8ad8485aaea61e62127375a9ebe3f5471fe79cbe9f870fda69097b8425e6283096a992f7c493d212ebafdfc9e95b7b87bc268f83b4909116a38c922a3fd925d0fa48ac65e325ef4d29ea38315e6fd978ff213477bc74a38fd97c46f24dc3fe6f4d3123f4f7a6d5c75898d361f5f2128586ac25ef47bd8afcfc7e884aadff4f0975887e9d65eb71fa7589fbf5fe79a9c21f31a683f69b311e73b88d5c4b4fd85d1c3d47ac65fe1934784bdeeae30cf106c1848fd12558c64b08f58cc569a2bc7ac64bd855b55ef09a08b11ce64bf49e9471733b7eb5622fb0f58c89142e2a4647ac2682286ff1ea4c4a8e26f23ad411fe79bac242337565c2dda1ef0b25a4b5ea32d5178bfc628c960c263a08d5cbcc42d963cd72ed1e65cb3622d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c341 : Batch (0x2000000000000000022000000009000000080000000100000000000, 0x10040000401084210806108401004010040000000000000) :=
  ⟨verifyGroup 9 8 15 0x13922b3b1072ae8a162fb9fd1c4b672a2883bde6e29a41f2b45a385c98af720e88d1c537074fbc9392974f51eeb5b2b660cc1d143f60f4ba3888ac69e2a64b68242d53c3d3ca093f88d1eea10b62682064d468ac48ff5174319276d0c469b3fbd861e9f2d115a790723387a3d14a090ba68a6c2e9e0f766e33451fb3ba3cfeff6110f76b0228b4f8590b6785fe6f4526ea2c744deaa4dea3119d93128a98cb41170b58ce418183c467a217a198c3c1e37598d3c3a6163ed4e445ae23b0b0ab66993197bcfe9b63078c2e9e9b88ed3d9e1fa3f485cb66242cfd78c747d8fb55c468e0bb8cac53d073bf48499707aa88abf69f1d0916a8b7748fd14e3cd23951fa7498b8f66c467620ec523ad527f0b286a7ab6446a33b1ea848b5a8943468e985aac424d55c884bdd8af3a0da45eea25fec243c66c1d923aca1c3c4b6964268707d0814351355fb310bb648b9d4476bf5632d0f53f6630f1aa758c93cdfb19a691942496a13078e8769f43e8c952a9c3b4fa29d4ab90d53ea445ca5c2cd2222d625443cd07bad85723cd8acd175968cbd4c4bcb6f21232532f534eea33d19a5b90776ba6235f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c342 : Batch (0x2000000010000000022000000009000000080000000000400000000, 0x401084210806108401004010040100000000000) :=
  ⟨verifyGroup 9 8 13 0xf1192788997ec540b562b5de631453bcdf71115fbf91d9bc1c7f87eb2c98ae60e1e31d1e3071925cc25ae3fc30dfa43d423f572e31fa4462afb14212d88bb42e4c398bf54a3b56b079e9e413183c24559724259719768fb10976c662a116a70a524572bb2168c93143e0ecb7e82b612c110f9e8cb466caff0fe8788b5c89fc669acf1092128b388ff8cbb5eab115a1eaad5a8af598ed156f5608ed0a556bece36492d13f8ebd459919585064654efd0d615b2d474e21feb712db0abd0709628f52cc4760e465eacf212245dad72124254a5347ed2d598eb1572f71ea42e2a2447b196c50fd4287f0ff42824a16125758ab4488550a28533a84a61c68b0f27f1ea5983fbfd56a70f22851635c7186a751c67946ae4d61aeb12dc7a8ff5890f598c971a9c4596622d0b588ff76b2c458757687eb1622b93e8425727eb2c76972b32225083cd8b11286c21ef090a561bf662e322a16ac3325c63fc3ebf58b190ff213414c85c985daf541b345563a1f59e285076184cd64619f58a10971bfc5ac1c67bec7645483d7c7fbb42c4b559915508719671d62dfc8887f966c58e8b320ec31f5db373885b8769cd66cd02d4e6e35bb142acb7858294fb377f87eace0ec34190943c3c5620e2b12aec355c2c849199bbfd96196509f415a75559425307d618cf7d9ac628a2c25111e23c4fa2126338c74ea910fa3c83cc456a18707031a94fa1f4ea572dd161f4319e53a8314a42e3a42d4b085bc58643888ed2ab1d84a3572e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c343 : Batch (0x2000000000000000022000000009000000080000000000400000000, 0x10000000401084210806108401004010040100000000000) :=
  ⟨verifyGroup 9 8 18 0x3242cde616697245fb1d1e242dfa33461bc4abbac9bbfe32cb2224468e0fd849e4ada8e75a09452234fa694f3dc64862bde329edfeca57d8b28f83147a094fa686756184aac88bc64a44428f1da6a34658ff66ac6329edfc88879b345788d2ccb739bde1242cb13dde251ca0d951115e53dfe31617ab1febb097588b111a511fe5887d3893c3e99c4a53d3d18af70fab1189430c7313ca2dfb87b48afcfc2c5fa2adff4f1fe17719588fd97adc798f37e91d7fa9c14184a9efd85d1c2634f28f61c38f3216fd10ba3a86b1bfd5c19b197e93b1934784bdeea1ff3726f5f1d61ab097bd1c9dab23ccb0b22fd668a2a77097bd5ef6e313b2bc539ae224245cbf4538bdb3e8e9b97453a6e6b97845556b91aa4550a22ac122a7fb2516a722a7e891a7b9c15daa24b093aefe4548abad4f470bdd464a8acdd6218afd1fb1927e5656551efe1ab411ab259bc25eefb1419f8fd8a841b5431662505aa76a9c768bd975ab57878ad825d9ab155ecaf314a506eaed0ab7e9312c66468f41ba9312b62ae8f41bd8505f74716e7d8b955bded2d58487b8c39fbf45053784898ce5feed0ea33ce307d56dd4f1458770cf539f5223fc59bb4769766595d0ab18cbd49f8aacff064df0e0f7a1c243242eae4f275b8c8494fa1bfc3d5ee8a98515f98d4cff84e06ca1348ae0c0fba9aac61856bed92e342909213590fb1148c94465fe3fd822658a1cc8caad92a72122b616109769e34f7fb2c388433e8713c8fb3dd12424ff4443a8e2ed4885598c1d5565b0fa45543389cc889f6425fe7946ae6ea22afb2a23de32ff07b79c443b6af0bb987dcdc7dd1c4543ed232528e737191578d64628631eeaf9ac0a6f34b9cdc644479ae5660a578bfd867d0f38892f84baef6d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c344 : Batch (0x2000000000000000022000000009000000080000000000000000000, 0x401084210806108401004010040100400000000) :=
  ⟨verifyGroup 9 8 14 0x8d798599d41f4e6837ec7461b2416261bc6161fac57f8fd14f87bc64acb21e1ab0f196ff979ee4648cbfde61fe8b21f410cd3c83ea9d163fd231958979142b10f276898ab6d5abc3c5599e6a876a0d9a1193ba5e5ef307f768fd55bde12f51118a91143cf226f871fb5f1e75726e1167fb15e65d11dc19e6799787f89afd0b988bcc325423cc5694a6abf479bd4f309668730e67913d3c90b425427d07a859c24d6cd354f2971fe3fdea336163cc216a166972390ce2b7ea2c3b86b2e88cbfc9a0f235975724f4fa91588a98c57a8c518af58cbfc1d4284e65d5294722e7e234ff3242e4b73eb54f3097bb8c6a93b2bc539ae225cc64bf45c8b97a99f92c244254e14f09a38afdee6e5d14e5ee6e6b97864bf464c643159233c11b895caadab097b85c9e433d723a8a723a161a4bb08a945aab97ea2c19e633e83c8fa5d5381f5aafd5ca44678cf19e3254ea5182ad4587d489114e9fd62fb0fe1bc5ca5d122231512e4dd63094891125b091e62bee335c551a4447a9118acbc858a184b341226b3347ab2ceab1aa88d0f5113197fa748a9fe3ce220fab184a44b89737b81f55af30fa0d67d1ee7146ad4c55ca5e7e1e32f42c7d9e7111623ede3155290b49485bdc2b4893ac2484844ab556c91f62adfe45438a5c359568d79ae415c7d2e5fec3052bb4f57fb2cf2d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c345 : Batch (0x2000000000000000422000000009000000000000000000000000000, 0x1084210806108401084000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x3dc25ca694dc3a9ec6afce429ec30a148afdce19af37182edce3344659a9729dab8726e29d4f1e3376a867abdcf637dc549c8a9e1c3d5611735125f0f4f05fd7cdf377e9ef131aa2fcd57e8a133c29f5dc3cbc54ebb3776855c949bca4a78cd1be6ed5060e4b37b1b3df6165c38c53c9af4b2bb370b4ca5ea4c4d70ab4bbd59b5729e465422652f2f7985c43b57e3d59ea1a2858deaa1a9dfc2c655a2d6c7099e14ac5a2cbc928abba5da56de607f55ba59f377bc24aba261ab13262263575cb8dfa0e361cf46b8d7928fd1fb255cac5e209166aaca0a5a849fc3b8674e8fecf17226466aad4e158a11e233556a72a84b9bd8a4c45fecb5731b55eb0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c346 : Batch (0x2000000000040000022000000009000000000010000000000000000, 0x401084210806108401084000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x1290bf94bec12f2d7d894cedfa25c96bec6a91221522474475aab14bbf6aa19ad712d70bee4b112527a8b924a12eb93cb345c83fa7455a5d9ad71ae16f2d173414b8cd172e350bd5e6334559dad719ef57b89d12e505aafd044b542f74752b364ae17dc24a185a687257893938d257e8b73b44e5fa4e4c3d056ed57ac3cba89bdedc2799397e884bcc4a5daf71da5c49ca6e6f50bf419b0979939654bdcddfb555c84bbf43c5ef79628275ae2e622f31c29fbdc7098a1c2a15cbf64a354fd4e4c2d044e6f256efe30c2def2add16f757139305c252e7ef77ac4c33d6a3045d982850fd5cb151639ccf07eb156e1f562a707d873a3ac50aab488c13b46085cbf58ab71137a83cc744758ab97eb0c2fc38d72fd0fd8ebd50ab14b889a5c22d9e7d1e632d413d5da8507b9c28367ad5423c45f96e67bdd110cf2c5eafb16176c253b19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c347 : Batch (0x2000004000000000022000000009000000040010000000000000000, 0x40000401084210806108401084000000000000000000) :=
  ⟨verifyGroup 7 7 11 0x496f73f18a495e2fd165141bad2e9e594aace478d667ef50f7768ed92a3a47452845d7d9e7f0f173b165a2c46ab1489b0dfb0705fc95da0ed3fc95e22dc76cb5ea30ced1ead57ec3c7e9da1faed74853adc6abf5ea151acbcc3ed9acf16ed592c242973f7b8a2bd45f95567bb61218a44d873f19662cdc65850b556e777e851dea3d6f63569acf2fdf719 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c348 : Batch (0x2000004000000000022000000009000000000010000000000000000, 0x400004010842108061084010c4000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xd511320ad47e99a3c6221ccab17615e8366bee122ec16cfe5a8ac0eef71285b0fe6900b8fcb66f209141fe5ae189a9431407e833556f133dd721e56219af31fa3f6723365afb1ee17666bf5f7091fa57c6f708cd678f53a5e254d3725b4773c1ca08e70b26f0b279588833f467bb5d30f1da3a43fb0c96b15e20f71063f629f5cf1352a2c3f58a0facf10ab11ce7a87395e26c5538798cf538cb32a143f8cf186fd42ae4769fa3ec38672fd8a8fb1f7253a622cd558e121e76b3c8e90fa18f716e7f10f29964a2c521e334f55b888b358a2c2ed39dfae952a44888f5619aa083bf5864456ee92222148eb2d86c5488cd1e27ab0cd55a8cd07f66bb47ea221e71166adc39dfa3b5298988ebf43f4a2c574b0c3f4f3258a0c24b766b557201c5d2fd11d2fbd5860ab7eb0d72850f55b88399c232fd2fbcd72d50fd8a92d25a65888ed21217c857ebceaa165eacd58a5c3859e2271d6196a25ccf6a8cf0e75dbf5d23f47ec44b1c548993b0e74bc4f0e2bf13a591129f13ad89c968e98e8e97e8fd3d42b898fd8ad158a991c23ddda0a3bddda851e2768f74e516e192822cfeed968a2d44a895152cb4106cd70ce4145b1b9d763a587297e894bb4a1bc45b8ed96bd4529864a4e9768f56abf61e1daf53ec7a9614dd9a1ceed74bf62a2dc678a566bcc658acc959ae10cd6b9414a61e3d4d77b896d94a9a976127696953a2d8e0eed848cf0b9b1ce43de12ed1862ec73b0d0a26eb16abf632a1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c349 : Batch (0x2000000010000000022000000009000000000010000000000000000, 0x4000040000401084210806108401084000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x20eed19676a2afd1fa4a489ce4425fb45cd852a52fd1db09a185aa5c4484b45a965a2841fb0745ac44b90750b34fa1c6cd212fb07f84bb45884252f1d6689d8cd9fc741e71d84d0d0afdaaae441c50922ed5557214213b09aabb4e24256e5050713252852c5586e719a172972858632c455424bb0ca0a729fec4ce4245160f9110784d5686ed7eba430d4239c32cc358d56861c6c34e91d5a86589fc4d86fd058a5c30eaa9d89c2444d7e424cf32bdddb1905e68b1d48853a45e63ecf7708f11f6f32c23c5ee47441eb26f74b9d4a25ae712d8e9d2f7066a0e2222361464e973bf56e21ef122620e89a5e3a2b6e973bf586c514183915898c5226cd050c4d9a42572b17990f10f5590f44d42b729a94c659e1422fae42859e2831394c65da186f12fe9c9748e939899138cbddc2f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c350 : Batch (0x2001000000000000022000000009000000040010000000000000000, 0x4010040000401084210806108401084000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x5f8d6770d68320e3dd8a669ec7995639c3f63a6f17c96970f65966e0cd79c96b23eced5f9fc89876ab3139f8c37e8bf1d35b0fb52d1c3b57e74a8eac8b2c4cfbaacfe12186fd1fb518799c30ee62b3130e18385867ee91ea5f89d15ee44c50626c530dfa15b25d1c61867a84ee2831941cfc3f83bb3cc350844dab193850745848ac7b86ab14c37e831471d5e32fd888f71aa61bf47e89dd5e4b2d8398714f2c5826193b51c5fbeef7450e9838e17bd5e123347aadc88aac7887add5fa494a7d0453ced8a4b879cc8498a212f56797e0a26f0a1379544b912509b424a67679c4a79d867bd474c445f87bbed9f192f861e8f2d20e1f747bdd14a1c3c4b8fd43cde334bf2a870b9c579f141879cf4f0e9878f129e0e7dcece6187a78cfa18abc965f0f1fa7a8f56697f07618e13147987e9f5aa57c7bcdc6681d0ac2e8c58a57258f11961f58afd0fda4798bf848a8b15fb1123a31461a24b4ca6822eba71db29a2d4e268b2825e65a494749da5e65b577b896c4e2249451e4af118a0a8966bf7989cb60e3b492a86f10eda0bd61e514465da282edbdd84618f55b867bde33652f660e3b6984d2c629ee314bf7d87dbf6220c533e8af71aa65986fd83861bf48f99e70bec669195599e70bde12534556533b125978d724af5a7d061f63 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c351 : Batch (0x2001000000000000022000000009000000000010000000000000000, 0x40100400004010842108061084010c4000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x3563ab51aa22ad560974338673b8f13f94d0fd0de3fb14babd6272d07f8385d99c799fe271d2085b89bc955e832d59aa52121eb154481132bc6506c50facf35467aad723cccf1e5623a47a8d57e9e47a9ee6199aab07bc4d8a4455974b9c88841b36123d51119b156291114573aec74b146ab35fafb15b968cf5e5ea1ea3144867d35d2f152a2c7e99e0fd8ca26c5212cf1da3eac54e2e47e8ed1eab11fab984861bf4bf8ca14222fd87b35563843b652cf2224745b9fc87913a2965592890fa1b147b9457e8a6c44a20f741b16b243d09a1ba54a9119a88856572d78e8cd0fd7bc75da0b97eb142e59af3046572c57ec456e10f788c525eb97ec443f60e18a5cbf6be05762bf4ea55c742e5fa2d632ed619091098c98a891f6b51fa232f510f7ad2cf2424b766ae5aa23250dfa1dac107f8eb0dea85111328424caf3aa884ae4ed7ab34334b729dea1072599c32855e32fd2fbcd72d558a5c30dfa33c79b0496b8435586fd7a887bd43dea72d1139da82fd0f7b08e17a8447b9ea8eb044a5fa3dce98e87eda6264a4b58ad158a990d58aa0e2dcd58783d5165bb3cc3909b9b8478973505ead5968f33543a551679fc0f3ac8f354d1654d072584b859a0cf83a1441d4a8b27e44e1233caac248f190cd3f8bb33696ad5062d53241c7bb3ca510718b3516e17680757589bb4768739054a39c22dce8558aec25345295d2708a29c44290733a2c8fa5ddac30e94b8a50d6c31eeab339070619651654d0725708aaaaf09455e6cd1724585ca2e268a885226c3226289062273b169a6cbde6b98cb55faa1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c352 : Batch (0x2000000000000000022000000009000000040010000000000000000, 0x1004010040000401084210806108401084000000000000000000) :=
  ⟨verifyGroup 7 7 11 0x5ee12ed1f6226f11e678c46f21ab2d07db365b11b0b14899fa1fab762ba46a91d70861dfdfa272a0cb61e2527edd47ed9457ef257cc58edbce5c5fbad2c5655f8e9555955f94dee26284516c7892cafd84bd46196576909aa95b13967d95ea3145947aa0e26c31293b5eacf28876bdd7e2fcc50899adfac30417ab3c458f533cbf2fac4fa3ec89bd4a6bc47a91361889a0d8afd2ca3ed13a2913aac25ab19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c353 : Batch (0x2000000000000000022000000009000000000010000000000000000, 0x10040100400004010842108061084010c4000000000000000000) :=
  ⟨verifyGroup 9 10 14 0x657eb54195aac10cf20ad43f889b14b5129550fec50b5338f13fbd4134fee92085b87b57a0cb566a9439832b551211941b143eb3cd519eab5c879588e91ea355fa791e6425c206fb2b54f37ebec8a99e2260e3f5d23dc3ebf4838f789cb58ae7186668f530ccd96aac968cf20f797a8f5448fd74bc54a8b07b7e99e07d62adc3eac54e2e47a8f5588fd5ca147d87abce2a3f61ecd5589cb3c7b8cb7eba4888ee1ee7720cb23ec8e905ea29b11749446684d1dc128f7a2a0d8b5952a440fe0da7f89c26aa0f615f0739b841ec7333d9a7f9287b19e7f6580b22ecfa673d904338bb3d9754e33c7a99630dfaa501f572fd89b54338fb1d2fd52aec2a8f725b1370ad46a8d51396aae4ce41cf31f60267d83c95c2cd41870b3c4259e594da19ee1aabb48399e3ec41deecf32dc220eed1c2739f489837c4ddacb1cec37ea94968fb8c88995c594ca0d6313eae5fad520e296123cc83a2a3ecf784c95c230c9cb547f226226f39b8c38399dfacd45887867c1deeed2dc32cfe162cd1cec31e6495dbb1339aafd42a842e47eb35e62fc7eb35da35c658fd96bb5563ec7ad2c1f64b5cac462972e70a2c25724241f61238cbabd5fab98cbcdaa1eb1910f7891d7ab1432d8a56d2d58874bb43ab5542354a6c64a28e39fca4ab5cbf5861ea3cd72cd089ae40da62c4d72577e9133cdea39dee8b062bf5ce314f5a7843dead51e6cd9d96d6e97 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c354 : Batch (0x2000000010000000022000000009000000000000040000000000000, 0x401084210806108401084010000000000000000) :=
  ⟨verifyGroup 9 8 14 0x4c5eb0f0cd798ed61c24252ed838f319aed09731a1612711421428322d3a3dcf31417bbb5563ec3b6823b4e3aac25631904bbc622212791e2831e23c5e6107591f5ce8b1e23c5e673a454ac517e1cc3ee9d4a264b294f573dc4891dabc1cae22c4b6962960ecb20ebf378f7559151c6a52ac78b15e63c50722613297abc4414222d2f57898509731f83bb5862b4505e2a512245ac441d32bf222c5097988ab973318394f41dd2c373bf43a61223220d562265750b3dea263131195f8a562b9c22d7266873a958b117e84494c3f56233d326b1069d8916b96c7a857304445cec589a2de6b719a3d4cf12d3cb15e23f462c4d115c915066a95317e8c30feb9899138c889bd62a8322a17633e0ea55c87b2b48a9135da95e28b5085295c31a0c8ca122fd067319a425ee334f57daac508ab568889dccf3154af1488f72128ad84475159ecdc2d67a41c5d8d3137abc5320fb3cc4462c2476878cb58a0abcb586a11eef17ac4d3ae1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c355 : Batch (0x2000000000040000022000000009000000000000042000000000000, 0x10000000401084210806108401084010000000000000000) :=
  ⟨verifyGroup 7 7 12 0xed354b70730de2fce64b558fb0ed7ac3c1f6671b8ad39c244dcbfab90f2f696d5e97133f8ab0f33ca9462c3c19eb9248ad19eb93c9d5069d0f22dc7daace616e7115e7d3d832a94678cf7daac315fa44deab741a443d4fa224de212c114ebb3985fbf470bd4f69903f612cd085668e31f6796aae5621f6d51095c8fd2b4f210af776b35561ead5089ab4b16681b90a835c9ac3996d6e97 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c356 : Batch (0x2000000000042000022000000009000000000000040000000000000, 0x10000000401084210806108401084010002000000000000) :=
  ⟨verifyGroup 7 6 10 0x39c6aa52fb25a38c39e72fb7ec4497939ab89497970939bfd5dee354bf2b661ed2354a5139c4a86f2e157dfb130fd1da385faa1898ab33c62b85ee25c51e4a1bb85f709125186c57882deb2a519aed25a5bb55ea062b5586e32724cbd4848996ac4dfb0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c357 : Batch (0x2000000000040000022000000009000000000000040000000000000, 0x10002000401084210806108401084010002000000000000) :=
  ⟨verifyGroup 9 9 14 0x115045ae54b8927635e8e33cb9c4c2467bdc679138e82261f316abd43c54a43d157384a4834e92e331e3371f6262f187d7c7a90f78e25aac51f633cf21f71144d72425150fb8487bae6268322a4242ed731352a2d421f7090fe848833167fa58a139d17134e8f53ec53e523ed9f0948b8448913495c23dc4592276afd5623b0904eb8626f71c2f55b9151151a89d3aa2c2b4ed849157da4563191aa07d3dae43b59a6aac47b8f115a6f03b9bd7251588c332c5b9f4d53ca95162ac66852d95723344fd4d5ce6cce0bb70a94fa830a53e844de6cd2fe6e2945d1bc495623521e56e273933a2c98a12738cb76a15421f43aa842e8ad0d4eab705d4295aab089b0e7a3355ab14b97919aa70f67d1da3c62644cc579d5c898b9b15e73722a2c632e748bf473ac294959058c9677297d8ed1e2476d2bdb84495759f9aa22ae127b7b78bd44c53226457e62b94b814b8745da4abdede2fd898970996bb8425aa5a3bec4486a8853d8f152a2c3354e910713c93d2ea5d72fd888ed23e4c58ad50e2b48459cea562bc43e95b4887d0b766a44b61ea91b18b70f54bb54e73c94f3b456e624c6267ab54e745bf61e3ec2e52efd2852d11f629da226cdcddfb410b4d1c94c551d798f35cdda26f417ed547e92f0b74bdfb95a08edb2cc4558697d870bec94bf5223ccfb4e86bb8466bec678e166bcd43250eda09c62642e4a2976abd61224ae13165ce82424d23f6222849d70adc798f37e8e17d8e119a9fc244bbf5eeab19a1d4739fa849cc7d85955b252b8ea774882e6e12747da12915687da447da859b25455162ac558ee9119a33572971ee3b612a142ac63245 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c358 : Batch (0x2000004000000000022000000009000000000000040000000000000, 0x10040000401084210806108401084010000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2ab371f747089d86529ee1c45452b15e224aad98ad57a8e9262d5445fb0f26e3a67a56473cf4355fb377d8496b33b15576867ca5f67bcde125945d5876ad3498876d56533b1e230ced0c548c45fb3d87d8c506c256c98d7e1e51c7a9117ec3ed2107a6de40fb88cc6fe51d4dbcd9414b11718e11fb111c2b9a9da48387dc469e3de8241ca9c268761c390f2cb111078fd353b2a73db1cb40fd9eb84c4bc6c61861fdc363ac873d94678cf7bd8ea6175a9a87251e27ad0444c89d96a787878892e74310f7a981c7d6caa9e25547ed351194d8e3e1fa3f5ef130e17ea228a8fdaa87d845b35fab19ed8e6f392be39eaa3de9a1ec3f6aaafcec3569b637d95f16594d3c799cf5513219ecd5884bb35aafb8a816eb96bbcc18a910d28b52857956911769927963116e119e4bcec2efb888505f63ec282a1cce0eca594f3b4d3c355f635ca0b35e7551ea4a5f6475ef59849611af6511d6bd649d93bc384df3365c1d3c7a9197eab35f89cfc19aed7b92d4fc5967efd1e25964a8cbde261db412f73f2d261c6be0eca33421572d703dae5aeaba7bccbc850b35da23b692c3659fbde1219eba8f165d8c536c38708eda5c3471da0ed9ecc5fa27afd4b4b4c95e35f83898d8c4c6c7972621e325a0d3c16978ca67a98d7e1f4b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c359 : Batch (0x2000000000000000062000000009000000000000040000000000000, 0x4010040000401084210806108401084010000000000000000) :=
  ⟨verifyGroup 8 8 11 0x3c43cc9444cc23f489b84f2f50fd3c8f75590730f79789873ddf6b91e27b8709e45d6275319b141fdda16b690f16785cda5c2a517670bb5061627b19e10758bb5fa4545cda5c2a545a8441c50bf6f241d5362eea1a4629bebe0d55ca25561aa62a24a15b87eb5562972ea658a1b09610bb5094b797881fabf45c4c70bd5aa990c57d8fb1c2f7848afe1ca1a7757838ed2c4418f6e987862a7efb18af3147b48f7bc8fb3dee7092be2c49dd86af071fa33c99748ed1d2355c6fd58c3c3f69e9f95f1ea2845084cff87b495f29f8727757bc8afb142dcc33f93f505dafdbac4d1641c1e259628f542687791ea3d4c5838f388dd6969d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c360 : Batch (0x2000000000000000022000000009000000000000040000000000000, 0x4010040000441084210806108401084010000000000000000) :=
  ⟨verifyGroup 9 8 15 0x7ecbc7dd1c3f65ea399c3eebe3ee8e8b147142890fba3a2d9b0927a0d55c889106972228b6699de639ca78a7d368ed57d89dd3e278706ac5461b15e215b5bb55ea05cac54e50494d370e29b8783b5474b9dfb0f0bf9ba7a29b1f1cf3d19f377d89dc7ccf3843f6aa3f4ed9bc1c2a6eda0bde1219ad51ea30de2c514d9e850b35da315ce5f83e839cc51241a747aa2daafd87d8c7694d7894329b317a9430976a97b50ecb551ea748a522470a859b2509dc4eaaed0f3aac7612354142f52eab9175aac3c5d6f3074469b31181b28cb116c53e844ea6ed3857f37175ad894da4496c37b2f79bb2cec4c55f4a425375c7d95162f2b2e3c98abf7339d0dfb5718a4f5ea3549ec444594752c960e262e124acf44dee3b43076930d8af10d55b94d98bd61e4c4a0d94529121eee150c9451eaaed1d2799ef1d84d2c535ee3145fbb413b8fd55724e8fb1c71d53b55fa02de4b61a5925abbdca08c1d3d57929698cbf6263149ebec4f57227ab914a9162bf622314476b2f52c20cdc1d969e0cd5bbce9a466aafd0f1528bf1ab617e8b0aeb4d8cbee2a3dd811e7730a3becf7b994127725bdd845564a2b2f78eda44b8c1b35c625cb76b8d77b8a7bf5f617361050deec32589d96133f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c361 : Batch (0x2000000010000000022000000009000000008000000100000000000, 0x401084210806108401084010040000000000000) :=
  ⟨verifyGroup 6 8 10 0xcd42b5e3a690cd8cbb4628cd798fd88adc275fa3d438bf63a1e269888e91098c82f7135fa75fa752addac302acbaed2b4e61c434bd4739d51617e66c54f222a4559af323a7ebb4feb1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c362 : Batch (0x2000000010000000022000000009000000001000000100000000000, 0x40108421080610840108c010040000000000000) :=
  ⟨verifyGroup 9 8 16 0x15e7b232275eab10cb3b88321e889dd8aa50cf7a8a530cc57eadc10955c74d21118caadda20f45156f5588f51ee2b4ee2dd06c508b3c8835b81f8bc8995ceefd52e147a85d2841b8736baacca2c43b556511065b90f58bd53a33c7d8f784aac5587773ac55a2ac2b42dcfeab8e9a41ef1955bb50a1865bd3c52c3c84bdc9b8a53d45289d67ba67e33487b0ea614b0fad8fb0a532ba69e8b21e425ee544536ff0fad89ca6f13a981fc5a69142529ee9e5b145bf8f79b951115a2d849bd567f7bcd883a1ec320e3ed077b8ed87b341c28329e43cbe9d6782ebf47ea958623289e7c446a68a9077ee1c589198ecfd9a8b10f658630fead679131f689bdc7ec3d9a5b10765852b8443deab76790f14b07618f7222fb2be9bc1d9b63c299c14eb118673a960e1e6ab84839d4a98bf50987d0c7d88498ae17b85b974509edfabf0e15b8fb0baed0453290f3f87ec4cae9d115128bb2b8b71ea573b878c4d153fab5627d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c363 : Batch (0x2000000010000000022000000009000000000000000100000000000, 0x40108421080610840108d010040000000000000) :=
  ⟨verifyGroup 8 8 14 0x156b519e668bb0f773abd8a314e72eccd70a944483dae46599ab13e876b0478ae50a172e91fa7918a67909222b970bec628fb0b17ec1c62cdce6e719a335c2ab52a2c3f59a196fd528550e158ab4e21f6226c33db348a8cd066c1dc3450a8cf4a9894cc6af4583bb5faa53288aaac3dad45a8fd529e40f25d5287f11367bddda754187a8feed1f683852a0deae1448fd19e39dfaa502960f3d3d6520a57ec1e623f4ab8cbb50aa10a755877628ab5b8b71a45b94a7716e2dd4e43d56734287ec4c4de3244cf53f586751da3ccfb1f7118caac7a824bce2239c1e622b97ea95060c3789ac7a8f576c3c798cf3a87510fa1aaddb091e20fd3abb6aa2dd8b113f861bf47d8a579c24738f576c3c3cce7588e75b8abbf49bbb4e761c4c7887e9d6aa3f54a16e690798c4caa562c45169d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c364 : Batch (0x2000000000042000022000000009000000000000000100000000000, 0x10000000401084210806108401084010040000000000000) :=
  ⟨verifyGroup 7 6 10 0xe7252fb1c625aa52248ad3c73d8df71104e8ab70e1df62ac18aa57db847ab3def090e150876aff577a8b718b50de55f7e8cf1c24a450e26ff577bc4c53c62c4de24f425cd561b8d137e830f415bb546bbb5eb0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c365 : Batch (0x2000000000040000022000000009000000000000002100000000000, 0x10002000401084210806108401084010040000000000000) :=
  ⟨verifyGroup 8 7 13 0x1f6d5156b50fb3c8fd19efb5d8b74296aa516e32c5b9cd4e07aadc6a735588498a77428534ee3c8ac1c59aab295061daf51ea65c4c1eeed558f35bc24799db113fa745891365887d7d4767879a958a2334d4759a1c2b71ea425f6a51477d8f58794b89ac7360ad2dadc8899aab10f7a82dab4789ea7f1cc8ab11136589d0a53ca0ca39fd9e2ad1d66e1425f4d26ea0d46e62f6fba3e6cce46479c240cb56ac5e30fa182b5c2b71f63ec7ac4c22c3c3ecca7f568f50888acca7f4eac4fa910d77b866bcc7ec456e194335e6751ce12c44d9b4b799e47a8f3232f566a456297 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c366 : Batch (0x2400000000040000022000000009000000000000000100000000000, 0x10002000401084210806108401084010042000000000000) :=
  ⟨verifyGroup 9 8 13 0x354b51ea4258a19a790defb18ae77e8bb1097dabdc2a511230434ae50a3342e58ab705b6aac4fa0d57e9e4385eaab39c354e184867b8622fb52a2c3ed6a2128cbec6a95652bd4f23cc67bdc3fc4cea21ed50cd58ab4425c2a50fd6a86f21203cceab569c414b131eb197688aca5aa65458e70ab459faed0cd7eb548a8d71eefb848d589b8512212ed0d57aadc9485f9136aadc456535f2087a9cc94b5506fd42a8442484cdeaa43d6a2e48ec24f722655bd56e23af51e30f16e30cd252c258a0cd39a9c4747ab0cea1cc4755a0c3d5f65ce120ce3d56f8389a2e329d14b2f737a08fb1f71143e9a0b167bee8e3f47e8d455bd47e94243d566519a43d563d4fd58ab444c87addea9d21e1edfa8517356e8244452bec67c3e9a14afba3e6cce2729d1f63d626ad0fb16e43cfead589747b3e85095afd5fa448c919769133c476bd43b4eafd61884a22690a17e8f7109608d63a755b8569cc38856bf479bd4ea8b0bf568f5669e47d8797e8f55b9fd6297 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c367 : Batch (0x2000000000040000022000000009000000000000000100000000000, 0x400000010002000401084210806108401084010042000000000000) :=
  ⟨verifyGroup 9 8 16 0xf72d41955e39839add0a212e110962bdc70bd43155efd3ca941ec6aac4fa44834ae50a02dceed57e9e4385eaab39c1e5c28a85ee5ee188bed4a8b0fe1fcea32c8aa32fb1aa175c2f53c8af0e1529aa791fd12023418a5159247f0f56a88a9754a790fe650e1096ab569c5163ec5c90f1db0955904528fb1daf5559156aa0d0aa11ee3ec98a4b0f78871bcc4b59afb888d51f6f7156628ab5bbcc50cfeed84a741dd4a0ee39a94f24759a3f47ec4c7a9fb0f589091eab7078d3f0f191135ff0e51f17751f643eb7732961c757948fba3def36172f321ef50cd5395afd14a2e53b1cf831875f898a519ead58888d350f14a53bf59b852e673841b3c19aa57da2e7e03d56319b4d3f0e4dc7dd1ef79b339190c579c24788425aeedba87abb6e70fa189d0fb2b5625d1ecfa15afd5fa447b8cd3a919768f5172fd21e57e26ed6184258235212691fb115b8569cc38849222733aa2c669e48a99a888fd769fd62972221eac33990f44419ef78ec245b87e905aaa14282bcf6354f23a90932d5ae11969d0609cd561f6d53da9d122c4558cd88bcc878f189bd42fd5a2c4ba284f6fd488cd0cd798fd88adc34b0c2b4e622a5fab47ab34f230cf33fac52e27 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c368 : Batch (0x2000000000000000022000000009000000008000000100000000000, 0x10040000401084210806108401084010040000000000000) :=
  ⟨verifyGroup 6 7 9 0xcd0cd8cbb44459a4458ab70f58e86988887c2484c644ebf5dac30f5194ad3980eaf54eb0c388f5444eacd4583f586f52b43d5864551179b34f22fcc32262ac889242b3c8ed4eb34feb1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c369 : Batch (0x2000000000000000022000000009000000001000000100000000000, 0x1004000040108421080610840108c010040000000000000) :=
  ⟨verifyGroup 9 7 14 0x2748991370b2c1fd6216e835285b13a52a0c4e9627f3183d4fe70d4c589691fc708e1bfd8e4b292e84ebc4d2cf14206989bb53a3f54ac30b788973139bfd8dc214afd6189d1eeab8e87a9eeab58b344fcc610fa692920f3dbad2ebe162fd1fa2e5eeed212212f72530776dd6c220f29212a5b4d0c15a5d5b8cb07d9e4bacd19e3f87f328cb1da114f27f31a742b84519e1948a633b8650ca570ca0ac7a1948a633fab5627d1f619a62b85ee1427b1424e975fabf28e1fae79f843deb4d19f9bd4484d14848c51099bd44a7d2f06514f153d47c7884bdd47bdde4a3909a5a2651dee4e4d787dd6b64fd79222a5d34a69299f889adc76c1ea2fd0f1baa9a3b476bf6a30faf894b9c29ce758bec708c52a7517bc243f67a39e630f13a0857ea84f6142c323ae75289d14a33c8b56b841fd3a52bf563070f2212a57495366c46c61e6ab0ab8e9a478898b3deab1089bd59e66884a227716e8362a96d251 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c370 : Batch (0x2000000000000000022000000009000000000000000100000000000, 0x1004000040108421080610840108d010040000000000000) :=
  ⟨verifyGroup 9 8 12 0xab16a2dcc4bf61e4747da3b5310a5dd0612314fd0bb7ea147dabe22a50690f67d5c85519a1e23d96daa7d588ed172e91fa2dca6791637a866b85fa1ef4584867172791e66988bec6798a31474d14e633c67c1c89b15aae70f23361210f67bd56eab52a2c1ee0e54cea0cd848cd8cbec3fc1c51e0e668cf7bbd4f21c24f5aa5d066bd562ad21220ee17ea942a2ed16918b54ba1bcab569c41e59e07b83b859a3548abec354f63dd4b075c80f6ed66c1d96654587bb845bbf5151ea1316ad35fb0f07bb86a62323fbb68309448e721239dfaa51091d4e21eaab3fbb4838b787898a0ea50e78c9edfad542a847d85b9dc53bf455bc61e4748ed4caa95b50ed2354a1b0d061216e77898fd212690f33f56e529dc5b8b75387bc2476c3d5673428bf0e26b0bf38bb4849ea14727c659e7521219afb8caac7a90f7ea950607eb0de26b23a0c6cf58c1c5881b98ebe76c3c474ea2f630e8b61107a8d8ddb093f9250e9378e752bf4f50ed38867ae437bd562162fd52894bb478b1458bf587070edba8f73f6c24ec788837ad0441d867aca6d218a61c1c8ebf6bf130ed5fa3a3b4a516ecfa98d51eeaad84678716ada652554799ab6914361a0c2417eb17b941848389bc3eac41f562777e851daaab19ab17dc65169d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c371 : Batch (0x2000000010000000022000000009000000010000000000400000000, 0x401084210806108401084010040100000000000) :=
  ⟨verifyGroup 7 7 10 0x109182425ee44cc321ecf7aadc1e2262bf7bab63a3ce2a23b07187137ab84849097b87dc26c22131d4566e1f6e71134554ef39487b877799c5c6c50833a5ce1ce9d1cead5f8e70e91f4aea5275861ce6544c1cec329c4f2911f61b8d8afd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c372 : Batch (0x2000000010000000022000000009000000008000000000400000000, 0x401084210806108401094010040100000000000) :=
  ⟨verifyGroup 6 6 8 0x4247ea1e1af097bbb4628f5335e63344ebf622b720e7a84758a4e9d5fa1fa41c71669d4ab76b0c3f5860857ab04215ea3d6121962acd7990917283bf4388f71dd2242c65dab1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c373 : Batch (0x2000000010000000022000000009000000001000000000400000000, 0x40108421080610840109c010040100000000000) :=
  ⟨verifyGroup 9 8 16 0xcb037328b723a315faa53c98c528bf232cf89857850bb59e750aa3f4ad15ac462a96962947ab3c33e0ec3b192c33d5a11356ac4c61ea5ba84ea196b106a610c6652263156e575296c32ca622ab119efb16e32d3a0cf8abed4a7907bc250fb1aacc63345091314d8aa514a789111d35132b3c33d42b704719665848ed87aacb67f0b95b87bc241ee7eab6128ab84878cd7bbb55628445542f1062bee6e0cf0f78994339969d0b78485bb3e1eab52a0c538c552839d8aa51fa7ba9d6e2958617e305db09232fb19a3d6bf0f559cc8c8e78a929839197b8ab0f250d4a57156757e8329dc4e9a4751f63b5ef371ee1d4bf30dfaa2a2a67168f514afd14a5716e0bc94aa33f0be2e955fa9d0195065d52bc43d61eab0a5286f12b97243d561705bbdc52bf626838b6962744e9d4748f27da9433c9d418f78caae1213a6919aab1ea3ed9a16e6962a95e60e6ad0ae2e8672b4fe5f1192a8c31d432d5aa57e9ea7719a2e839dfa754e8f119a57569f5628b1e241d423c43ebf53a0c5898c57ea756e1dafd1fb0f0389d5722253b090e23ed421d59b15558c30fb8aa841a506c50f222aab5099d4a7b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c374 : Batch (0x2000000010000000022000000009000000000000000000400000000, 0x40108421080610840109d010040100000000000) :=
  ⟨verifyGroup 9 8 13 0x2ac42ae43b556b50c5788f12e85bb3c718f33fb15ee2dc33c618c37885c10975067f74884b147992d78c5484aa2628f75bc74f2a51120f6b91ea2e8672bac4fa2dc66ae4334d22eac50a0be612e4788e441adc0fd73945627d02490778a0e860ab7ab3ccd5b92d1843ebc58a690c5788f12e8848f189b15ee50c73b147aaddd28919a14c0f62829bec5e19e7719a1e26962bcc6198b1d258679fd7612c1e6652e85b0b657249fc67825b3dd2ab419e54a8b15a25af51c315528529fdda19e3d632f10f194c1d0a08395ca1ca59e33d6ea50fb5586b174791ea3f9f5e2e10ab9687ac3c38896bc4fb07339130a589b3deeed4188ab346683eac59e454839f489b0c25aa589aedc2f525a294bf7b8f5878f50544caa53fca60eed45a84588ab8e8f75b855afc0f2b93db0dfa07b7991396b143c509798ab0f7137bc74849421431370bb51219efb0bef30f78e997091117e861cf5e30f1ee30caf99cf61ac618c7d5e5a7ba5c4cfe3dc66bec899e21d444cdeb97eb0c7d8fd878fd1da8984aac3a6222888787784b14ab1097d9fcf211162bcc78c3d12a541876bf4799d219aa57dc44798fd3ddd25eccf385f709212425da0de1d4a2b17ec64658f30d2e76288490aed17efd588833c4fd618f71eebf5bc4d169d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c375 : Batch (0x2000000000000000022000000009000000000000000000400000000, 0x10000000401084210806108401084010040100000000000) :=
  ⟨verifyGroup 9 8 13 0x3d47b892bdd561dcb9a728b58b84335624485bab45cbb41c4ea3c87399d0ab14b873334ab3b4798bf73ac522fd1aa1e2c57988cb15ce172b10b958ca47ac65f71522a5944970b5f9f919a79692b77f27256de37bab8ed4753f0bad86a61c353bf82fd16acd16f7577b8a7098b5532bf13211966ac5729729624b89a794556eae314529be6ef17ec4c668cd718cd2731312ed75c91925a79b85f62f6e35cc32d3d52a2458866ac52f191aa2ed4a3545b9ec78a951619aa748842ac52eb97ec4439cb4d0e4a1875f0de276263b563879e85bd34ed2622832d05099d4f315bb55ea3d45b9da73a4473a5c5b8b72644a556976a9ce7910a768abcc4abc4c56e62f56a9ce8b7ec3c1aafd3c81fd06f555879bf424ac53cb85f61fa79067a0cf2fb1eeab448c30d22fd62ad0f219eb17da947982b4fe6558856bf57eab4886197b41c4c35d56f317e46467c948355bdc18a79968c511166b3cd592bed3a31433daaf50f5338cf5baac44d317eafd3219afb132f54a43d5824a59e0ae7f0ca3da959af30cb3aa6e35cc4c64e221eab1af513fbb47d87d9f5163eced4887d9e4ad558c34eb85420d55c91912cb28fd7ab342086a9e4aeb979ac45c8f707f6695dda0855cbf5aaab113768a9dfd877eb0c71a2643dea7b8f51eacd79add2f09 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c376 : Batch (0x2000000000000000022000000009000000000000002000000000000, 0x401084210806108401084010040100400000000) :=
  ⟨verifyGroup 8 7 12 0xd51f42dcfac104d55ad43ecfd3c9765a8ed01695cf2cf3fa943d5561dd5a1f6ab112a502b2f82b529567910f19f13a593d0631476bd4799f7110bfab90f1eebdd5e97133fa743f9aa3cc769fd6219af31066abd56e97097899131db0f7a8b12263b61ecd21ecb315fa19aab182e7084b86c6cf7d85c8b93dd5c5fe134709721391b9913bf9432775f17373c395f15a5fe1347bd96c628c3a5e134b79a44948f38885bbcc1da756089762bde123c431522fd1aaf58783567b5f1ce3d4c5a5a9c2257e62bde2699 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c377 : Batch (0x2000000010000000022000000009000000000000000000000000000, 0x401084210806108401084010042100400000000) :=
  ⟨verifyGroup 8 7 11 0xcf58cfc2bcea1f458a851639ced1eab148bf47988cafdce31452b9ccf7dc547393f19a335562d1cf1f7d8cd19ae317266b5de71105ba45fa19a122796baac608b766a5de625c66ac41254a48b8445852a2d9acf7d8a5070bed4a8b0ab76a5c6294a0ea7156a65ef09115315e2314e37e8b73b5eb0f1ee285da212ed1623b522d71197685fbb5ef37328799ea970faa1109798a11bdfa790fe1fa7d45b857223a465daf704f5435396a32f54e89d1eb5b07a8d51630d2eb100babb50bd5c299045bf572174c37a97962a95e313 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c378 : Batch (0x2000000000000000022000000009000000000000000000000000000, 0x10000000401084210806108401084010042100400000000) :=
  ⟨verifyGroup 9 9 16 0x1ec5d65af5076cb5eb0f173111f62d4732e8b51ea8a819cae3d84a94f217489ad4848b989a94fa19efb1c2f53a8ab14a0fa4b6af4b7ac4c4a5e30f1f63ede7114ea0c6a87b3e8696083faad6a2d47e9447eb55423d43dc87bd696398f51ecfe6911356b553a3dc33c9d7aadc3c5ce6ab146599aa6862b9cfa2edaafd52a241ec6aaaab13e86a87b3eae51243c668fb226fd6a9ec38887b54ca3555aab19a09a57568e122638dfa5d3eac5423d479c447ac3c798b77b91d2cb197ac4d3a3ec7987f385f7111561bdc638dee0d528bf4e17dc243f5c629ed50d5988e3b2d5deb0f0ca7395f7893f57f1618a1aab950bf4f79bc4d4a8b0b93f8f107562bd58630c3ecea3cc6556334f7113335e643daaf55ba5c596261dab91db0f7a8ed0a15cc4c3157ee77e87aaac5ee124566ecf2224651558b9df6464fb44452911acc54898a562bf4528c5594a2ac8753ec25e6911ce3545cca5f638cbf8b933473ac70efb8892f2ff571324c4d5385424dde2fd0fd9c82eb852d1637fabbde2622a7f0cf3fc9450d4ac527a7189cb5626fd1e21f45065a7ea24a0a4a7ea2daa4b5daf587913156d51ea5d4e189bb4386262de1efd097122e1c3bec668d7558c57088b2647d9eaa167bde13530fb88839b547ea848881bdeb0f6aa75122241ed7212d627d07d7a82eab438482056e12e9f5623ec5c8b97ac3c6185ca9dfb136aa84948f58787db56229d458d50d57ab0c30cf230cfeb119a7b90f44deab74b9150c51a55b09056bce1287bd42b45fa856e1eacd558cd0eaab0bf3cab562fd48838cc584bcc78879b1612f719e898f312ed562855de31370bd43e87b5f8c51eb73488c51860babf62b8c7b8d589bd5160f13eb54e75dbf53227 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node409 : ClosedState 218 (0x2000000000000000022000000009000000000000000000000000000, 0x401084210806108401084000000000000000000) :=
  (branch 64 (branch 174 c346.sound (branch 194 (branch 78 c347.sound c348.sound) (branch 184 c349.sound (branch 204 (branch 78 c350.sound c351.sound) (branch 78 c352.sound c353.sound))))) (branch 54 (branch 184 c354.sound (branch 174 (branch 49 c355.sound (branch 169 c356.sound c357.sound)) (branch 194 c358.sound (branch 150 c359.sound c360.sound)))) (branch 44 (branch 184 (branch 75 c361.sound (branch 72 c362.sound c363.sound)) (branch 174 (branch 169 c364.sound (branch 49 c365.sound (branch 214 c366.sound c367.sound))) (branch 75 c368.sound (branch 72 c369.sound c370.sound)))) (branch 34 (branch 184 (branch 76 c371.sound (branch 75 c372.sound (branch 72 c373.sound c374.sound))) c375.sound) (branch 49 c376.sound (branch 184 c377.sound c378.sound))))))

set_option maxHeartbeats 18000000 in
private theorem node410 : ClosedState 218 (0x2000000000000000022000000009000000000000000000000000000, 0x1084210806108401004000000000000000000) :=
  (branch 79 (branch 154 c327.sound (branch 64 (branch 194 c328.sound (branch 174 c329.sound (branch 184 c330.sound (branch 204 c331.sound (branch 116 c332.sound c333.sound))))) (branch 54 (branch 174 c334.sound (branch 204 (branch 150 c335.sound c336.sound) (branch 184 c337.sound c338.sound))) (branch 44 (branch 184 c339.sound (branch 174 c340.sound c341.sound)) (branch 34 (branch 184 c342.sound c343.sound) c344.sound))))) (branch 154 c345.sound node409))

set_option maxHeartbeats 18000000 in
private theorem node411 : ClosedState 218 (0x2000000000000000022000000009000000000000000000000000000, 0x1084210806108400004000000000000000000) :=
  (branch 84 (branch 136 c322.sound (branch 140 c323.sound (branch 135 c324.sound (branch 131 c325.sound c326.sound)))) node410)

set_option maxHeartbeats 18000000 in
private theorem node412 : ClosedState 218 (0x2000000000000000022000000009000000000000000000000000000, 0x1084210806108400000000000000000000000) :=
  (branch 74 (branch 132 (branch 118 c313.sound (branch 126 c314.sound c315.sound)) (branch 138 c316.sound (branch 136 c317.sound (branch 140 c318.sound (branch 135 c319.sound (branch 131 c320.sound c321.sound)))))) node411)

set_option maxHeartbeats 1200000 in
private def c379 : Batch (0x2000000000000000402000020009010000080000000000000000000, 0x21084210806108400000000000000000000000) :=
  ⟨verifyGroup 7 7 12 0xa5ad84390acfa88ab039aacbb4aa9c3987ba95461345886d45a954ead6a822deea715ba08a152ab4146a2466835d62c242834fac84fe36b18c91b604536b2f129e93d067b152aa122165d695a893f55462c241aee3629091352b19368eb23248aacad9d63adc64f5aeb10a748b153b050a520b3d508a2abd152a22f27192c255afd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c380 : Batch (0x2000000000000000402000020009000000080000000000000000000, 0x21084210806118400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x4242954150de62b50b58846ab6331504fe669ccbe322444ac64bc9d658cb1c66eab11472f84822d5ab12b249c3c87956aad63618ab547a90520af557818e7b15568a32648dbd412a3d4a7c64e29d10646a855f05558a99271994b1b0871994b151fa4545554f7ec9ca70b1fa06d539341dcdaaf1ae154de7f4a8a1216b8c2450ce54a3d40dcf6952cc465ea794ec1562cb09fac52a2848cb54ad9096acbc4f60aad8656e73d0a5c788ccf6c61ad151ab19b9e5e7e0793193d26a941b86317aaeeeff538b32940d7057fa84356124f49eac60a77145988d58489cd6d3d82bd64e08aa367a2f2121d295425fa7773aec8589ed062a236a782874d06122b250f0f2f29e234978eca22344febe2e48aad69e513588490927b15accfc8aa7e1e31599d3d061fe8d4141fe2aa55189d22a40ae497a9caf3db5c829095c9092a305aa9412bf059ec9c14659c9e0a01b91aa3b1d6c37883234a35184cdde646457ac23a5020bb74d3d3d52c55ce0b97ac644897622d47151765397205c9ad1a51488309225cbce83096ab148296227b0515f195995310a3d57222c84ab596a73de5e116b108b8cae4759194ec6aa4b09bfb9c2ad6242566f70c61dd662e50620c9dce4a1858bae7b71c384282585d728b15584d8c414b941baf2ea79f841c542bc8cae5162b383418b12e4e77126245505b0931173610f522a8b5c9cdd36322a5797120e12426b63f459a16e95cb9e9e2a30505cd85e31516614ef51eefd288ad0fd5292556acc58ca7399ea196f5528559cd5ab1ac8ab2b4b325eb96ac266ecf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c381 : Batch (0x2000000000000000c02000000029000000080000000000000000000, 0x21084230806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x424d70b384b14156b92ce12cd0af3cc388b379b143a63ac315a6a8c34ee86604c50b8e36b731abb2612156a11aec93142c2ab5099262e0cb8a761868b528b8b5ca357116166a1558ab46592a782bdc748f5589055789fbd51d28aa8c1586628b127f1d7e951286a8d5cbd8c5bc84ab0cc57bd74c9b2e54f0a117435eef24fc62cedef69169cb8aae7ef613bc1da460e8771abd6e1218d558b520ac3b8c6453e7b418abfc11af38489d0a77ad54215eacd18af30b5538a8b5de2c9064edf3d14af574b0e0b1b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c382 : Batch (0x2000000000000000402000008029000000080000000000000000000, 0x821084230806108400000000000000000000000) :=
  ⟨verifyGroup 7 7 11 0x10506b4a87ecf4426b74350841c15aeaf084b5de6b3036a2c2b4a12aa154e4148290545a9cb24243d632ff1430526ac4928b32bde62feaf12527b595ab5e0a27a8494ad77fb14476120ab98c24ada7f197f8a514a46542ff15b50a124fcb38c8a8bfe7b712365ed56d782b0c4fdae4eea23363256c3c9aa15acd14ac5adcc612c9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c383 : Batch (0x2000000000000000402000000029000000080000000000000000000, 0x821084238806108400000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1051aafd3d41ea3f50e97d3d76f30bb8483daec66ac60aeb162157190da23556b915556e32b16683b9ea8cac59603ddce7f191563f65f315dbfc32c5c9fb4f878629dc0cdd6c30de2546b66aadfe24af1196619437594f87c150e13f66993050bb82bac414e9014c84956aa8d55ae4298e6264f63d4ab45ac59a2ac338fd42726b1658a50c604f05c1aac559c414b059e96576ff53ddc82882c26aa1d679c2461c15ea1075b50c1fea166e049cd16321d70907fe36135b98814e12cd1d219aab8cbfefe0f566aac7e865dbdeb0f19630d09aac2e9e18b090af62c64628cd272bb8cbfc3fcab669870b075c960a3acf1858c9058c15d6cb1e6b9a190919af3ad865ab4f307175c14465724648c9c576172e91631965bfc5c996284b961c2f2e4702ad9b097a8c545465c25fe0ff5c92abb879830cb84d5430dfb2585d3d0e4147ec2461a0b6125a3acf384875b2c7fd6e0af50d52e7517e8e984cc432464a560a0439d773a8aec2c592cb87861bf441586eb85c94196e97f8f5162e984875b0c999d6bb1fe176c975b2e0b193b85d8cd58c140976f7a898bd5d66487a9e2a8c960b0f0509eb0f1eb055dbcd4f57092ab5d629e92a62cd798f509d9ed6ac516154419578dfeb33d9fc6c09d2d64a9564bae0a16b4d19212ac982bae16233153a4848a953ac45484ac54f62a54ac508cd5e161ac8355b0c4b89f90e122d53d8aae5fed7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c384 : Batch (0x2000000000000000402000000009800000080000000000000000000, 0x21084230826108400000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2b4ada840da31a9e7f43769372ac8cb24142ed598f555b0dee1195cbb5d62bc2b64a45632b927eadc6c4191a558ab3075b8dcdde7091619b8aaac719768528631fd6260b2c286b6c374858b2d830abac8c378cf49bae225ec352d6dea0a124b3959bd49e89cd6deac10815656a29e7b539397a9158cb15e6196e92723367f1911519b3f53d0dd614ab09dc566a33d1562af5b187439c852b0de2f526e42687197bc145c9922560a2ac529562ae33057b8a792f8dc2415bb1d86aea7c949c8b119ab91ba3719768ab065ac613530b182829ae446cdac329eab76d5430e0aa574c2c54865ab76125a2a7859cc74169b8cff0a30cb28c7410cb368ad66dc6ab09a182ae3741050c6d87059e897c6c21636e911b5cbc47985cd3c53d434376c266225acb14f968c19cc144b4186a1bbce68650e631b7a93707ad55960f6a730453e2ab9798f52aacb314a59e6b9c29442c476ae556162ab6593926ef74b8ad3c47bbd4a2a91ea79856aac106509b59a2b596ed3cd4e20c20d72274b1659b4618cd65ba6162377f2ee576fe5b7bd0e32ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c385 : Batch (0x2000000000000000402000000009020000080000000000000000000, 0x21084230826908400000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x3055ac9287051d623b3985bb475895186c587bc4509053b8b912c2c69ea787bf42b6b48a6d7f3b378488ad3c1474fb7d5e160a1539722c68ad3cce7b0b914f15a78a6c566e10645a8428466b126e0c6ab29675abae6866d7f862d5c296b929646cdaa17698aff788456aeff0ed516ae13a274e357828b1071bb91b1733946906ed7fd0dd71911949c58d0e0a13750bb4a5a7a29446bc64e254ab27a40a966f058d9630a6466c62a2a1bf48c8b950c55874f105848ee28a11afd5c9de8630c61bb4f18cd5d2785808d7e9dcdaa9212b9071348a1438414a1c2cdafd4aac44687b7e82127528ae59aab0955893d5c8bb1422850ab111d46ae4da17223ab91dceb5560bb48e884bf5420ee5b56c49eb737169938a1a8cf60aa57fba428b1949c058c253b6fabd0e0a183372c63b54d8c8adbc64e3a4a29599ed8c58c53dbe13559bc163614a7886f3c5621e34f55c1493931166f15389795731a1b3e1e27a78cc4a08b1788c11d36555c748ea5e3f498cbede2aa58e9ea79ec3c038a1d1aed0c174aae72145bba9e371927a2c64e53e5a2b6a78c8276ab5718241d6c3042bd0677abd0e722c4c578c15fef5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c386 : Batch (0x2000000000000000402000000009000000080000000000000000000, 0x21084230826928400000000000000000000000) :=
  ⟨verifyGroup 9 8 12 0xf30f173905236285e22c7978abfc1826d4e9421ef4146c25e6a703555ef384857bce0ab30529728b7f884909adbdd5614f8ebfc7fad4829ee3b42155b1d7fb0482b3c5a89ec1582294b167bac1da39dbdfe3fc24f057fcf45e12a73bb4fd1d705a19091568490917bfe9ebb538d5cdc4fe326766ea1061e564ea19090a5428c5295233d9bc149b9761c4a7aec508915cb3c4ee9e286a5d3d76fd84b9c2ff3718a3155b5b84bdd66e91422961230c3055e61ab6175585c986ab7f830453d72cdabd6de63546aaec2bb0f23ae95dbfc8782eef30921e82d5e76f31090c582c6d163fccf0ff669096a884b548db34d6b91da7ba0a7f838c14f2c155cdc508f719a60977390cdbbc6e321762adab1b26e97bce121092ab34c10a13d83ca8582f32363c5197faee0b5b5390f15987d5c9cbdc172a19d898aaf3b12a7687f6aaee1f4f1da09797d5de6232494fecf7b893c6c8c830e73432bf253f98af782d6d66f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c387 : Batch (0x2000000000000000402000400009002020000000000000000000000, 0x21084210806108400080000000000000000000) :=
  ⟨verifyGroup 7 6 12 0x315ea03ba44eaa176855612ed9b83aa5f0917efd3d53b130629dae94892713f3db8c6066e7f6bc6ca6ab61ed1f6295b151adc94919c8e30b55f9094f4fe12a91508950a8d8542ed1069d38c949f89ca975f3fbd4af93a9bc65aef70f59e8c548a4e03dac53d4a9fc0ff4f92bc49ebd5af0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c388 : Batch (0x2000000000000000402000400009000030000000000000000000000, 0x2108421080610a400080000000000000000000) :=
  ⟨verifyGroup 8 8 15 0x9d142cd1f63ee32413c41f6731fd7e25ca1669b46b8972859a19b192084e9fde232cbf4c8d7142cd0fb33632410c6f11962457e99bb89c245ae1f719208d70a133aec22d42cd0febf3687ab2de219a9d0cd8c9042fdfa0bb2aa7a3d08b5f8bf5d9352a32d3a991ea5dbc44e53d091ae4fc83190bf7e93a54552176a10d7a8afd2a990cb4ea722945fbed2d748e93ed1f8c9b65e43c12abf48bec3b961a9c4cad866ce64af71ee14acb3361ea71767aa262b7257bb5ebe7b19a3364e19713338cd49e1e1322647acf5f63d626855d92d4245dc3c8cc6c47d32f512a215321fc4caee26e907f87976f16b9bc1be26788bb245f629452bec48c4dd24643dd232908587bc5eacf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c389 : Batch (0x2000000000000000402000400009000020000000000000000000000, 0x2108421080610a410080000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x60b2cef1b1965dc4c3d63632cbb89884389a4898010965e305ee0b55f9c5ae7b11622c89a0cca26f13176fb9784ec4c89b5c7da3ef71f67ad7c15376c4cfba88c50f516a9da9c4e732f2b25647ac7dee18a9d7d87729c9c9963d58a9d89ddcf6e11766b8e32262b7397ab0413e721dd22c597bcc7a9397d88b13a5d9fc421eb13176d718af717644ea2496735f07aa76266b89cb15ee2ab2737865dbc7dd56bf771f63dedf2f3d86287f2ed426f0e33f90938d760922269d3cd4423f513ca458b2f79a948d8710fe750913f89545a846b8d7a8a757e494f743d82244879397da842049ca46c2f56689fb0426afc7ab347a8fb6587aa757e122f566e3c264e2254654e8f53f9bc275ea43dae1ae9d5f87aa7582494fb11948bd59a49c66bdc53deb0f11b31b5c062546ba743c53acb015a0c94d84b23ece2cd09d7ab071221e970f54e9fc4aa0c116f74eafc749eac12a67d826a45eacd1f825deb0f1531ad0242b5cdf773488324a33672f735c27af5939bc8f94e17ee16b83893ad737d4c49dea13ae3153191c67da84538f715b114ce9128506f56686bc3d9624e6710a2459ad75fddcf6ab0f5398f51eb8f1ee3df1e3ddda3f708de24e6743c50ce4ba2c2fb1ea44ccf273dcea1db1313792bec50ba419a550fb70abd42f54087f1f63ee6e6513948a743a6a214337259815a445923391d35128884898a13edee46cfb3ce6e7508cd55ea3eca9bd542a8825a7789bec52ba49c93af5b09131510cd50a2d52fb3a40959cd4d42f522a065ecf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c390 : Batch (0x2000000000000000402001000009000020000000000000000000000, 0x21084610806108400080000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x33c6ab8cada8604a99ccaa59d8399bc4754a8b14e528ad2966214a519ba459ee716929f6f5097e2e5aa2e59f1315625ebf8994f5649d84ea0ca599466a555765113379430cf4f55dbe1e24ea10aad4e262ff3129641c4edf0f67bd41c6ab9b856c64d711d8cb15c21fac3162bf7393704c9cd5a214ff5b0ab4942c4ea20d32adadbd59ef7093d6d4a0feaaab5622549917e2658a913d8244fead12556afc4dd4156b355619a2aaad904bf56aac4945f841aad9b6319a2c6cdc1d555a265766f6a82455a459aabf0489dc7083bd3eea57588fd15ae152aedce22c544b1abaa9dfe4a20cb9d46ab3f15a275aa27474962917ed3c2769e2ba53ec6fd488bc8b195e4a9107f0832ba46b23b13a3fb555b3767bec117437485467e5e519c48ad4ed73b8ba66e187432c6ad8d729b6316538d6e632f1196b8bc8ff771196be25d337508ab5344a95743878ad18608355cdd7e20e32d70b7856dbd575b98a862859d33c2a39dbc989adaae6ee915b98a86f57b93b0de14f3b31895618ad2859ee9738ba9eca7856cdcde738d72fc4bdae6f122e736ac42ed29508f75f850cdcbb26ebf37a644dd4209d48ae5ce2745cb9c428a31d24141a850215ea14cb3c50e6e4bd376b8a1d561ec389bb4185460e27db343c94f7db153a1e46084648e2d33ae431ec5709a52a1ea3d52acd0af7ab044a8aabeea254431bd476c6682b94084acc44aa3a2551d9394f2bdcebb26e08e6f71b3429e262266f3c8adb85f6c552825cc7310a17a8f55194ebb053c4cf53c852d55f6c54c8d730476a4a11693b54aa8aaab4ff4f7d8adcdc5289d22cb96acc44e89d98c95c62626f0a1419fc93bf5eacd5588ca0c9d0ea91040c65064c542f515e56c60f0f4f8995b66bed9ef3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c391 : Batch (0x2000000000000000402008000009000020000000000000000000000, 0x21085610806108400080000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x22ccf17b9ec548f883041c7d572567835586bf02759ea7a8867dbc488a720dab3d98ae626262a5334a89279e8a18978fae662d51568eb0dc6fd12a30cd702eceeed6b9c6b1928cb186e30e37e86baae4a951256782564aed6b9c6b19ebc46aa4a286cf4746a94367c956213245a9cd529e46e7a2e5631dac8678d578a74a1c7444e8647ca9987132877160cb4286b266a27259c979176f323e12abb3fbb4538ab769e658cbfda46bde4c7251762ef0650d561aacd79bf4558ab4b852e9f6f2d33d4e9c68f89ed2c8fc4c6194a0976a9e5567f5c943564b1d3c6195753bcc76825bc3fb5c2edc61c6790e33caed4a214cd55bcc9e9e24eefea19578fb3c20cb7a2e4a29f3d9392f12b574b95f0286c74d9dc7c5da96335574f53b5662f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c392 : Batch (0x2000000000000000402000000009000020000000000000000000000, 0x2108d610806108400080000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xcb2c4c31e78713b2bb3f2b729097b3d0319508f312d70b0d2f391539c83db54586a64f553bd987a58b0e56b6a194c9c748bf7691d3d4476be38bb68a4649baff1d9f91954c465da1868c99f397aa76b64648cd0d5318a8c861afdda50c33edf397aa743b64a1db7509976e167a1dac30cbbd6d219741bd6cb6fa1ca696f7054e7f392725154f1ab5b93ca47996207b9493970d6e4e33def2d7a866b3c272f76784fca6e1d4f396abd413af5679aaf11ce4084fd9af713f46d9a4fd7f77558f729b1b08d9459b395893f46c9787b4bccd8fce5aae18c85191345b1422cb12329caad5acd0a6c642052f1f9cae48c9134f50620e3e0a9c4e52ad9bb3c6694e57c132a6e0ec34f163a0cf64ef308b588815784a99d3d27279b154ae78abec3cdc6334538cd48b3c5fe9e9cb55f638c67852abdcefb5683c5e6e315e3cc2c75db0c9e82fb9e9370cf52a7a33e6ee7748a53345d8cd9b9bc4188b20d721725dc9cded503d99d2a4551612a2564ed56695f2bf271bd76f313fbd93f418ad153b0a7e91083aadee6e1fc9d4e5eecf1724c9862ec65cdc2c59608b5ca95767b03bbde72c3708b92b7270b99ca0daa07b9e9ead52ec4a845a9c49cf7316aae5e6a11aa9b85db8562264f635586bf0e158898c7414f3ab2d3a25572e161a5e26fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c393 : Batch (0x2000000000000000402020000009000000000200000000000000000, 0x21084210806108420080000000000000000000) :=
  ⟨verifyGroup 8 9 12 0xf724a3148ca3ac37b861a5a54e731d7fba45d8c3859294b5fe4fd2d0a124a9d61bdd7e186f774bb40f6d59c861a046aabd42287398e85c9d4528a14ea042c45dbb6c2e91610e161ddd2e314adb0def39968f7186584a1dddff392c216170a5e9e2fcb7d85ef2d9487fce44fd7218a819cb545f9aa7bac632f50f39b8e1143555931924a7986357f254deab519f8bb27479a5e5a24b2918a4f553978ed18a3b4b1cba9e4b5187827586f5142770aa91a234eec3bba5c4bcf364962a79cc14969aa53c7bcfdf638c25586b10bb58885d5587617494b1ef430b8a86cb0f2b72f0c34b86ab34c95380ef7761a5e16192b12fec37bcfe721e6e317e1661f3d05f6484392ec9b0ab4648e33250e5c43ee7e6720dc2a11622957653c509ee21cbf7161ba6820b96acf450cd59ed7497a6f4517e172a107b50dddfe87d2e62fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c394 : Batch (0x2000000000000000402000000009000000000200000000000000000, 0x210a4210806108420080000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x32dea4e45d997311862c4bb538fd1e246e7a8d65ba63a3b4579760e39cae4bb6a8bb1e2cb58820672e30becb61bd432d6226e8308541a5478a36cb618ed1da3b6b7393c576e98cbfc2fc70a9dfa262173316a93d7fbf5c6494a191dacbc41c2cba1ce4a795750c6aced2fb28ccd5c0cb24a76ae5c6874b099a6a872fb7852d7661bfc2ed4ed59ecc5eb0f1ee0ab5cbf4ada7ef77485f986fd1e24fc87cc5fa970c30ab2e587257ed5dc70b21e30dfa27464b15d630c3349558b2c7b8b4a37550ab64cddd6bf8c8c3186c5162a7058cfcf71771b8c93f3dc9fc6e52bf16218a7b13994b0d3a30c3a8b2b146b2dea27a29e7e30e6f1b0bf48853a45390a79fcf51aeb0a7658cb618a546576ff748ff12aa50b42545452abf558c51e295528672a23c64b0f2aebb61974189ea1933dac8c349672236c521e3ae3646e6f3d15910f61905d725a887aac461a8a287033f8ca745890f2c57e3ac979eb0f618ff4641625122bd5768d2a22b7397a830d8b51929552367fdc42354eb18cb35c705098a9dea25af12ee4e6b63a4326ef45056b9eb3559f85d4a3631d233d733fa7bf616314cd0eb6abc47f91b58897a9daaf58c8ab27aa7850b24f6e102b3979fcf7023d47aa86e3290235233d9f9ee2ac9fab64fca2e06bea73de37192324edee5565e15facd0d559fce42ee7a628cb2ec5fbacaf46864bac58b853a11b648c9565c72566d460afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c395 : Batch (0x2000000000000008402000000009000000000000800000000000000, 0x21084210806108420080200000000000000000) :=
  ⟨verifyGroup 8 8 12 0xd53a4f53f47d96f54d3d272f58e846dead51e2c533c9e9464bb0e32ff0af5c8bf1976aae5463d55112e5f618bf758c310ee138c46b5576050abc53946ad7eb2470afc14ef56aaedf71308325d865d83790e4bb0c30d063c50ebb7483dabc7188d93aec7fa3647c9cc4dea2edc6c35082bcb57db243ed92bb53864b846184eb25f62edeb290875894d1d725648e91d2c33b49daad442edd63b4f661846deb7158c657e3fc75b2441a722e8e948b0c5d8e364841b8d86f126e9e8a7192af4ed458b0527215961ce5fa23478d663a2ef975348ed743c6ff578c8fd102971fa5063aa30ed3eee21f77178c669e1aa47e5af1061ba430d72bf8cbb43257e19f135c858afc1b87533e72c374bf6c21d23a42e5d6bf8cbb417313b08bd871deeff13a08719f6bf0e389b0dd2fd061c4e7217eb130d0eab91393c16ab0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c396 : Batch (0x2000000000000008402000000009000000000000002000000000000, 0x21084210806108420080200800000000000000) :=
  ⟨verifyGroup 7 8 10 0x33c6abc4f53f47d93d272f58e862a7ae90bb749aeed0d75c98a33c62b54ca7abc632ff0c51ea71afca73d864bec75abc3f592bf419555047a8879296c5fbac3a5fa6b8bf7bcec7488fcb5197a8538c45fbddfafb51c4c47d7625cbb7186687ab35c6b119e38d92b50e3649c2bb53875aac385f621dd6bb04bc64e212575d447db852ac95f87f8bb41a943ee260f62fd3a8775b258b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c397 : Batch (0x2000000000000008402000000009000000000000000000000080000, 0x21084210806108420080200802000000000000) :=
  ⟨verifyGroup 9 8 12 0xe982afc97055afcde35cc51fe55b34d6a30be1ee7fba4f52b86496c568b14a9ad2e0d57d86197c7ab5626a337a340575f87e95d9e0ff7a95c5fbdcbea33597305b2f8f72e4d71317e39d767bbec2ec7eae5f630c8c84ad55d7055faacde850558c375afc33d46a73589d122b910566afc2fd0a214488c375afcd623542a33785599c558b5314e22e40b4a6c35096d2e811d2828e15683a4ff4aac456932e17a8cf0e2a70bb2f85897c7153bfc5dae5462e42bd2a35d72531fa1d30535ca6bf5585cd1b5fc14828e923efd5fc2c7e8a1a98fd5cc4d86870e37f871ba42e5563152db08e37ec7e161eaa10c34bb8c3dc75ba55649d763f4f764afc38cfd3dd92a7828b93145c99c3160af31fa14f3d2a238d4f258294519b718cb25f63145c9ac649723d45dd86721eabb75a9c3f5c230c7a9417eafd2e2c2eb17655482bacab7b53ddc30dfa25af520b0b51879bf4f557c9c3857f9e8f31fac9b0bde267b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c398 : Batch (0x2000000000000008402000000009000000000000000000000000000, 0x21084210806108420080200802000000080000) :=
  ⟨verifyGroup 9 9 13 0xd517673ba4f53f43ee3235c2bcc541c766eff021d86e97e8aada4bb9c7618c866bece308778b147bafc11f61ba5fa3ecf18ca54465e2768ab2868ea32c374a0eff0b1863ed760c933a0dc618683186f516a106ab64976fb0618aaab186af41b8d421067fa8c11d06af176325f6876286d053559ec3588ea310b33a0cbb1063d8831027bafb257e0b5518bb3488336a1d4f051e65382fb0c7faed0e1b43da744c8daa71aa4158a1f687648fd61abc20aeb6488cc2d86bf1926a8ff23ef54167235e5abb418416e6eb1421767133d4e3f430cbb189243d60b81a98fb2fe6e810f62ec8337b5467986b09fa3f50b96bfd47130bf618bf3386b97c7e9fe57155461ea3d4b7872166bccc2fd86674b8539ac6f0653785fa8ca735a442fcde9d142ab8c30d732ae54628d56974081fed72f8b1539ac2e5f63acfb1da7dca57e6f428415f7271cea3172559f642ce3ab9ce9712a75858b34c971a9cf629c19ab1538cf162e93d5f7191863f57e2edf70b1e61562ed2b277d8c32a27aa55575f834a8c7aaed4f051f66195517e9d2aa24bf49cbd64e3fdaf13438f1141b9ba42ed8619ae91aeed558f13a5f7190c38e9da2fdfa25b6112f39465ea21c7aaedf7130bf938c9538fb4e471bc4496e69ed46a60dabb10eeb61c148f833c4c8fd5d2e335275589119c74ab57612ae75fc2d063b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c399 : Batch (0x2000000000002000402000000009000000000000800000000000000, 0x8021084210806108420080200000000000000000) :=
  ⟨verifyGroup 8 7 14 0x53cc5ea13178bd4678a5518eb4bba63aff097749f6475ee2731d2c29c9610c33fd433970cb4508fb5d986585da1ef390bf439432d70ca5ea3fc7aafc74adecb13a33c7fa3ee1b08e198ab5251aae31924c6be4c52d1865dce5c2a17ec4c5c8f55f9064746ba3725172fd087708f18dbd5770f033d2eff8e8bf495da23ec523f2d1971d7885cb2c7190e38d06bf24e718f6354c941abc2e541898bf7ba8c438d5193271d2e741898ae4e921aedfb0b11b5767a3d4fb9c8bf2543ed92a130c7a861bd5420ff41bd597397083af135d21f3d2b651687690c37a85dc3c74c6e7b59788bca6ee9064bad3a3a5db251ee5349bc945dde4a693792e5ec61777787cf6a305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c400 : Batch (0x2000000000002000402000000009000000000000000000020000000, 0x8021084210806108420080200800000000000000) :=
  ⟨verifyGroup 8 8 12 0x10e6bcc5ea083528eb4bba498bd63aff1d27d861cc6dce5b277a85065b4f4dc438636b77396c9dfb13071ca4718bdcf57f53daf25788bb2fc4f5aae37e9435cc96b5c3f6b2f101fa9d43b0c43aedc3397ac3c3f4204a6cf65873bf4ed5f8122bf3892c162fd5fa1c195221db134c8c9368314de9952a0d761723a50609d5f88fd8cded792bb4968838ebc4496ae93bf5570b08dd8d5d9e8fb9c810d7e4ea5446e4a7aa84759f614abb7ace5c20ebc4d7487cf4236e938e7a0a736aedeb590f551687697893711f5d91fc2ba43ad9a4dec689c944dec687cf6a305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c401 : Batch (0x2000000000002000402000000009000000000000002000000000000, 0x8021084210806108420080200800000020000000) :=
  ⟨verifyGroup 7 7 11 0x6f5dcc5ea0419954a176cb67ba4355e2f58ebfc15ef57587abed0629ceb518234fea31fe93a9d971302c6d78fcf492dcde21fee37e8952ec5dbc450d77397ac3c9ea722fc10d7e4ea54176f553ce5c23d4accf4aca6e2ef59a1e149285dc3eb3737897924f37055bac8fa1ebfbc9391db0fb9c947b8cb3ac7dbfc32dc25dde4659d63edff97b183ae4b7787cf6a305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c402 : Batch (0x2000000000002000402000000009000000000000000000000000000, 0x8021084210806108420080200802000020000000) :=
  ⟨verifyGroup 9 8 15 0x43cc5ea20c4caec3a46b9fd06a38ebfc3a5fe475ee27276ca44e4ed948d53b65b6116196927169b0cb652186a19cb85ea28c4388c518c34394c0e3ad9ee4e296c33edee837ec4c1c7291c65dc94d95696bc95e21567fb8dfa1771f07eb0eb2f1087266bb70ce5eb0f014ca7a0d56d792862a3b31788a0858afe62952263264a2ee62a17e855bb4a29eefd05f9c5563b5071d74c2c5767a38cfb9c892a0c7d9964ea544f5f67aa84c78cb618a55dce5c217f71d743acc4b16bb775d44ce7a21e5cc8ebb7ad6443e87697887dc4c9c92747f0ae90a77587db36b21db0f89c947b8a787cf6a30521604a9b4b21425155a1c30e263d5567f2181c5568725885994679d4194ea6715625d466f0ab12ec32d9fd96216ab11b064a34a8a54b24bb8cf641485934415ea1fab9c0994438f69555afc44e4e216e35589ba96fd0789ed93054bb2c4608798bd41ed971d1d20c6dce5b2723af77ac4c10e5db15e2050b865a877ac3c3a6a22744eafc1b4f60ba4ed4586c5388f53dc10e7b618f755b8c7887b7fb2d423145787f64976cb0f7a8afd2b05238f714643bd4558ab71843aadeb0f1ee192cb28c6aaade30b1c60cf65a5c65a8c938bf43aae163241ed2e52d0ee109765b3e26fd0c5a887d9d3511d2cb064a5c2ea1d86c5388f11ea7d996e11964f703290cb70ce470a523a6275150832de23f5c3590cb70ce4218325d6e389d452b052987a9771d11d7487b23af77ac4c718e35dc3c3f8eb0e12caed0e3345db84718e17893338df6c93dc154e27 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c403 : Batch (0x2000000200000000402000000009000000000000800000000000000, 0x2008021084210806108420080200000000000000000) :=
  ⟨verifyGroup 8 7 12 0x871aaaf1ea6290517313799133243260ac5538f52af051ea64b8d7e7b1053558a25c8cab47db159221653b546ab146b9f62be1a43efb43b255e1ea55d3782bad7e8320a38dee3f90b33893d6c71d5c75a0c55e0a286267b20a3b5058d96d0e44ce70812fe5f0b15bb784151364d6cf6f74b84e6261b5c6a11423d41fa6732a851a20d2abf2161c66d82b155ec31aa4159261882b0d7e324951f6285861ab0b5cce4858fb82ccea230c6a9ec89c2c6295110f3d64bedeea30ed21c55d0671bc61e11d41bc444e4aed8584a8a746a8478ba60a2b71f0aba0de30b0954384a9248d41c16c629c3da0c6ba4e39d5f1cebf41889b554e8d24e5386141a54ce3d44a89cd5e3228afb38d430504f29627a1d070b0aabf64ea5927afc4d5ebb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c404 : Batch (0x2000080000000000402000000009000000000000800000000000000, 0x200002008021084210806108420080200000000000000000) :=
  ⟨verifyGroup 9 7 13 0x13d8dbc42edaaf50196f57dca55e28c32d4632d4ee908d9c8f746e62f58e838d86970b130dea296cb78abc589ee32c74bae8a33c7ab2e72a78cbfc74a5a3a5f65046b9d34b7b8bb142385963857e2c3274b577291ef192aaa18adbfe97397ac4c3b54e3b5e623acb23e8e8e318acb92a9c9ea3abb789251255392d5dce4a18c5176d59e96fa5cc5eb0f0a37f851bfdee30c62b2c35632af0cb8ea8c28ec65868615f19abaede20bb30e3a4ccbb18697186af8cdc45fa65db0b0cb748bb38c14a9d9eb2e1e30f2d50d452aa15ea7a18f70c3addc69739161bb9610b0e6e8b65a7977a58f7add0424ea5a9d3a17f4b7bcc6260e94aac4127a0c4d5ec90e3508973ddd2c3186187315fa642af39578cb4bb3c7194f7dca616fd11b9287fb0b43b88f50c37aa842949d7ab2dc22ecbf11364986a10cb5789cbad92236f5588f725ce346d87718c93d19232d9e2ec29d0b1958dc6521c771494b8bd452dd23d64b6978874d5470c7c8f9c62ef4f58c5ddf75b9787dabc3eeb6878dcf432dc252c71d557375c96a305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c405 : Batch (0x2000000000000000402000000009000000000000800000000000000, 0x80200002008021084210806108420080200000000000000000) :=
  ⟨verifyGroup 9 7 13 0x50c56e0b272263f6aa30dea0ae5b4a94309182c9e36310fb113359951a16c89a16e94a99c9690b1c705245d242c858f182d443c61647e0b2d4a90f08d758eb38cf661c1438c61ba5fa3acc38284cba453e671976c2d7e831923d4e33d855e0a4ebad063d4fd1e255c8dd6dc70524e46c89c9d223147bba6721428cbb5af0b618ed11b050a507178a564a1e29582954415e22264158a7b52889a0ae3216f14acb418b5b829431ae6387c6d76870488e3649ed7e0cf0b1faa7e1c85876c2dae3dc12cc9b797e274b3ad862b47ea947e8eb5a8eb62b245687ec4e9e3aeaecf074bf47acbe263f478cbe16c365a5c3245fbac0db0562bccf620a6ab141c30575afc3860ac94185f993134141ed62ff1fa4156a3f55acf658fd08ebc61e3860b5110f6ac6d76a7065a74c382882d0c7e8e382cf455e0b2520a237059ed6485d85e247492c2c3dede3fe9713093d6c7dd0e16024d86e36f89bf430ce17a8fb1f670bd6aa30c75d5e4b059c835e4a78c2c46cbb09e4e8c094fc4d56ef254a8e32befb50875b242ecbac362c16a20f75f8b16bc2cff0c318dfe234bb1eec32c626f51762865f98a9111a58bd6e232c1d69dbbb242737150b0f030517632cf37f8cf7dbc632af (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c406 : Batch (0x2000000000000000402000000009000000000000002000000000000, 0x2008021084210806108420080200800000000000000) :=
  ⟨verifyGroup 9 8 14 0x1ab397ad548dd0cfd02adea296f59eaecfe1ea3d67abb43852b2c65bd45d9e62aee91768352b5e3a176cf2ac8d841aecb909cb35737755bd420daeed286a2a96f18cbfc768ed7991d27a19295c283db2d4f25788952871f25ae37e8a6cf462977390ab3c42fd57553394352ca1a979927aa5d8d3a21cab8dcc5eb0f17e29c4ea54c50bb7198b8964883176cb13d41a95fe20c33b2c7bafd562fcf3294748f52c8f14ae244a819d968312e185069555ddd1a3d47abcc5d93d7fa941fd967ab865e2147495132843c3ce2bf091428fe11aab4b85f95771919bfaed0e950fb408a343a9d63051c620aeb418585ff3903f6bf936592718a7b15a5fb2e969d296f7538871d6831fa5154b7a9ed5e4ec73aab4b3dd47130bbd868a516be7e8ab0a3428c55166f1d1766291b172ab7a8d77687dd154b78c65fe3fc7ab8c6b8bb55dc773151b1855d8c7ad6478d46763d4506ff59abc7e1e23ebb12e2be2beae875db8c5188323ec957b14314265e6bb8f862906325775f7d8bb325c6a71c21eab1948aacce323ac326befb314e9a8afe0a5bc798f7295462bdd75f0acbf6728790f1fb451da82d46de0bf76bdd0fafcec1473b988fd1ef251ea51cf6f22fc831fb27aad2e277b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c407 : Batch (0x2000000000000000402000000009000000000000000000000000000, 0x2008021084210806108420080200802000000000000) :=
  ⟨verifyGroup 8 8 14 0x2363fd05d3bac4759a828ff7eaac5d90f5fca285dc3c7e9ab132c6b3878f882d664e2ba3fcfdb0d15519bcec3f6ca5a66249ef21fb27aad2c8d89ebdefe1519e93daac14a2c65f615e0f541abdee4709d258749c2bb1da3488336b250e67a9e2627b05262a5c4c4648ca273d4c592f75f91b0cf89a375517f33361b2d148995582d466f5f272546e23ae6e1fb0bb0835d5641485bf55f1f24a4960b51b98c342c62c147edd4415563f6ea2b1faac89ca6f2928b1f82abc42e82f7bfd5c558619c62bcc350898c9d7efd1ee2fdfa3dcfd98c96161eeed062c9e52f50af30d3a30dc6fd0fe2ed0eff898f7514789eafb087a28176ab7aa1dc6ff1ea7bc4e3246c5d88761b8c38d5621c43b8d865da8455dc65d946c503d99d5649d0607b33b0ca303d99e52ab64976bf19e28cbb43a9e0b5b (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node442 : ClosedState 218 (0x2000000000000000402000000009000000000000000000000000000, 0x21084210806108400000000000000000000000) :=
  (branch 79 (branch 125 (branch 100 c379.sound c380.sound) (branch 113 (branch 155 c381.sound (branch 123 c382.sound c383.sound)) (branch 107 c384.sound (branch 101 c385.sound c386.sound)))) (branch 89 (branch 130 (branch 97 c387.sound (branch 88 c388.sound c389.sound)) (branch 132 c390.sound (branch 135 c391.sound c392.sound))) (branch 69 (branch 137 c393.sound c394.sound) (branch 159 (branch 59 c395.sound (branch 49 c396.sound (branch 19 c397.sound c398.sound))) (branch 169 (branch 59 c399.sound (branch 29 c400.sound (branch 49 c401.sound c402.sound))) (branch 59 (branch 189 c403.sound (branch 199 c404.sound c405.sound)) (branch 49 c406.sound c407.sound)))))))

set_option maxHeartbeats 1200000 in
private def c408 : Batch (0x2000000000000000002120000009000001000000000000000000000, 0x421084210806108400000000000000000000000) :=
  ⟨verifyGroup 8 9 13 0x1edfea70fb82acc3d47bacdda12ee31d71d82afc788bf43905938ff6baec1fb11075b8d222164ebae3b055f8f74147a9faa30bf82bad9a1c7050b9bae0b3d15b0b5dadc7e8718e3a8a1739bb83ddfb110f75857278bb452e821daf123af7a88f11e2ed859d47e9571c685d767305b896123a475ee82d44c88fd0f78edd6e2474bbb9cf6bec3053bd6aa55475882baeab77858789439c8cd4ec5868a3aeab5f3da9ede2ef5503c58b4bb4d7e7ad518614ecd355f613d61bdc7fb5dda28aaa8f761b14b7851dbec25c545af8f743bedfa51450e7b5f17118b73758fb10eebb78fb2eaebafd4428cbf7e8872fc2456ee3758fd0f6a8c9df75582b24599713f6222ccf70fd9ebfdda1ff3b20a1d6a8c16aa163458ed7c586964e6a2aadc5d22e2772edf6cf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c409 : Batch (0x2000000000000000006020000009000001000000000000000000000, 0x421184210806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x3c45db1416664d85e2d71e60f6bb788f1ab8f15381929da8bad7e4e467a7496bc5d25953d0e958ce4799e2112b775d45c70515d2bb0506ad2e7b1d1c361788e12c2a19c2a1191ae8bb29edeb2c1672f517e1732d0a58f972f15d843d54f10d5a98a9c14d22a6f510e2a6c958c170f395392d14e29576f16bbec116c31169eb24515936178953061a86bae10c9b2d86722fc5f8fb3c592335e765a0bf4586ae3cea229ced2728b14a5b9652a35f0cfb2e05873d17e76965bd8ed0d759bcebf61a583cd175d052ae5462baa379d8676087349e2e10c551b55f6f7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c410 : Batch (0x2000000000000000002420000009000001000000000000000000000, 0x425184210806108400000000000000000000000) :=
  ⟨verifyGroup 8 10 13 0x2de3fcb7acb05a9975234828c30c378ade1787acd0c829fa2cc85aede34f0828c378d0eb22ccbb9c8a79ee8285db54c378d6418aeb9b8c516561a5c5da368739c2bd43ce2214e192af192bf4185ba9c829eabf45a7462b55d6217711aa40861da5322feb22f7735946add42fd1a33c62a8c8d03d99586bf12dc44697f595cc44748c385d05fb550d5629e21862edaef17f82e6860d553d2ed2f12e2b28b71975ddc6a65c4b8d4dc3397a95118662c449c8d7cb95f0b9a88e19ca2371c58f10afb0de29c9751736588e5ca8a7257e238b59d2def3d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c411 : Batch (0x2000000000000000002020000009000001000000000000000000000, 0x425584210806108400000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0xd5628a547d72fb0c33551f5c861b85eb611ea3d6860b9acbec334b9798f42e6de234c3b0b7b50d537d9a41d2a5b368264dc6c3650d5326b21c2b91aa83a58656a69d18a33c8359b55f73d0a338e1642cb7a828fcdc2e5c29703a9edaaa1162748e15ca352b551d63edfa33221d8b4317f62862d0d77697896f3137147c758ebaacbea21fb652a60cd4be16def530a0aea470af5b2cdcb796f7a8c08b6a1718619ec618cf7dba464b152b550489dd9e3fd7623420d42c31febb7a8871eac33558a30cfd2aa2dcfa7faec1ed6eeb71cf673052ba3ceaa3ddd242dfa1125bc30c8d4adcd72fd9c8fb2ca2ec2dd9a658f8cf7dbcc42dda14a79bb5d61ab3b2168b3cc859f6837ed5460d6f26f1f7eb14759055dba68a20c54cace4d86326a2c50c5a88c518ac92ce96f70bf5b9ee2aab90b2b0c6683a5bf417eb320d2a17cd5628c518ac9192f1438b367bee7b1127a1277dcf6722fcb915a8d0cfb0ba4192adb0d045968633cb2d2e7a30cb7e54fb256aa5c45cc2c749f6cf324c88e3c6b56c3397e84be7b591921867f8ff5dae5da6ad85e21f63edae3ddd3610fb858c93cc79beeee7483baec41bf4b7bed735505bbf49c966f7418f15d8cf1067b7dcf62214c5bb54f31aabb176acba411b3d0fbbbc7d7616ed50c3a7b6170821c7ae1bfaeeb2f10c370b0630ec230c70e15552b361b7852e0aa119c285febb9e8bb0fd6a8bb5d461dc5c3598fce5eb2d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c412 : Batch (0x2000000000000000002000400109000001000000000000000000000, 0x4210a4210806108400000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x48aac235d651a9c22d4eb71da49d4a7daccc509ebac48d44aaa8a2cd3a4cceb71c656223b0b028ca29f6331d3a822e6e8d48bad6e3f51b0de2dcbe106754388346bad56bf05b9f7462ae5a38cab3b6fe1fee31c71f1f75524e9ca5b434a8ff05d5aadd4e3ec7a9398ec6c12244b8d6e10e5d55bae4abb1162ad7e47e162351d0f13b4eeb38d8eb7f95108662cf441a3e23e96a256ebb0a8cf63627a8d13eb775d548583acdc44addd64dca126e957fce5c6c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c413 : Batch (0x2000000000000000002000404009000001000000000000000000000, 0x4210a4210906108400000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x4b43ac5d875aecd34d92853e36b318616eeb5db8e7a17659c743ad760c342bae9a2dcb329e373dacbc45f6b218a9db2859a4ef3065cde79d5ecb37c89532ed439e8bf286bb17655c5dbc4d36592ca462c27d422dc5b9f5d77b9e8d5302386feaa9271426f9eaec79b15f638c0ef1b59b868646c538ed5796ecd0eb06d2891b3ab8d42c30c3b8b166f392aa3acfa628468eb2cd9a5543ea057e2cc5554ebb1c6bfb8add224e4a3a6f451c647eee46c75b8d4f551063acbe5fa05291762445355553aed6e4a49ccdd87715094311d53d54758a771d347d97d29f75a288dd1d1fa6e442743899aa7aa8e3a6dc56319 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c414 : Batch (0x2000000000000000002000400029000001000000000000000000000, 0x4210a4214906108400000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x1860773aa85d73711b47eb25ddd63f4c6d45fe1fe591d7810bb7fac475864aaeb2f10b7aad924e50632577514a8c329a5d0bbbaeb2326867eca42f78130269ebb777585c5865c6be597fce47d89cbdd8627c1ee735f2736f7f95916e235559bddc16ea7c58fb9be04122b753a6f7375d45433d1e23cd9a244aeda42dd4e1927d3b8a70c344883629dcb3512a22dd4e4e430cef514ae05d6332ae8b19ca7ca7aba17666ac6725745754b69789ee77250d58d9913edfa16966bee760bf7f27c2853ea7151d4afe574ae85bd7ea38d64858d46ab450beae6cd508336a216f2faae0c30d2219b5527b3950e34b2244146fa4884eb24faa142e044f83dac4bf2dd4e4e431739b7975064a748773abd445f5b1508c2cf5235512f6188330c4fadd935d3bdddd62ac2ad06eb29a2dea25ce7abb1562ad3e14db9aec3354e9f7593d7edc418695c5a6e57d57a1ce5ff19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c415 : Batch (0x2000000000000000002000400009000001000000000000000000000, 0x4210a4214926108400000000000000000000000) :=
  ⟨verifyGroup 9 9 17 0xfd11a9389baad9a49d1d26eab61bdc5469a5c52714f8f2522ee5bdd6a357a1bac4f5ee47447577257983fd86f70a740843a6ebf648af13a9bafd86eb8cb140d5b9c9ea214ab3020d1ad553aecbf048d4443bac636a2ff6484493b516ab145d8af648b331427d56c99b88728c57c70ce6a32f00d9ec8d9465257c46ea771a8d154ea105f9ed226a971176244b886074773bbaeeab89106156836486abacb88abbbc9d77431275d8b310ebbaacbea233c2ad7e2fd92e1147438876254eeb888b32ecc5055a1d77a307b2cd8a6f1763254eb19ca567a0b2d4d8150bacaa8b112ae1314646ba26e6f55a86c628f6f32466a2677392ca4f459d8ea6aa8b9bdc55895c0b86bb1115d998b357e362ec5f9bc1deba6294e1aa7737dddd751928cf0a3d8d5592b344693a21c409ed921223acb1929c45d95e3ad2748a5556bf07b48a221227d276a26ab14a294527ac90cd92aaeba4a6e228675496a2a10cd356ee2ec5d996e62fb71058df5ff8528e196fb731fe50ca1e5ee33db794528e6068a18a5171a9d2721927b33b36a3730ffb8a8e49cffa895151e8b3daf8b30b9dde8a4e5fec91fe192ff93ac6ba2cc2755e2bd9ac90b393ac42c59ad5aaa9e32fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c416 : Batch (0x2000000000000000002010000009000001000000000000000000000, 0x4210a4610806108400000000000000000000000) :=
  ⟨verifyGroup 9 9 17 0x31423a0c3bba3b5575c657eed04389559c7d8a324648c9a78991925faab0e16fd1378e861cdc585871f6289dc94b085cb345cd7f1d55c7c29a836195327c5cd671d62d573774819a838c80cf6392ad58610f257082a26b0bf92d3e836191f5cc74418975988316653668a9cf4a9c7d736376870d641129f3583f294c913da9bb5071dc596108776c9676ab6bbdc475765551d146172a37594d106eb55c95aef317233e76278ce3849999e5e146e17b867bdcda0b0d8daec93867a04b8b572e196835d55accb45c8a5a789f9eb9c21c78a2c4e9e28309f09f99d3d06d79eb258a106bb176e103ab84ce3b976b3146c50bb4a841bde4a1ef255565ab96a852b14e913267879a8c5ec57ddcca83172eb2363cc0a6f35cb9e674f17b5451614e6737b08bb820d4ec90739d72347b0ccc29cbbd1ec31b8cd1470867d74bf4dc29d06488bf29c29c553e9722e557754bd0f61998bf17e64dcc5f8bf978e117ec9bad85d629ca8b3ce17bc9416a49539ce156836a8d52c662ce4d7298e109d758a70e23d8d52ac95f8e11060d52ca9d927b116cf08b1ae83928bf1071f4aaaccb3d668a52fc0ca5d5997e17e8d66a5432464afe8a2fc2c54ed566c641e620cf34f82485f13cca8b10e8364d155e08379a959ac50a3ceeea1e771163b8993bbdd412ef366cdcb18675644488dbad1d2231466995e71fa2a5a20c9dce46a97e1aa83538cf146d548d16aa27c4ab3c27e8a586aad58cae5fafb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c417 : Batch (0x2000000000000000002000000009000001000000000000000000000, 0x4210b4610806108400000000000000000000000) :=
  ⟨verifyGroup 8 9 14 0x58efad53a44f8aaccebe94bd415ecd419619d91d19e5dc586e31f61d2c59a3a7188fb34c91618fb0d7eab7b86798633e3a3a676b37384698b29172cf0815195620d5e2859ac912f4a5724e45899155d059ad57dbf4176a7a9dea29c46d4c5d8d79ccf42ee7a176919cbd63a12f07e4bdd56ad70c8cf5aac519a29b3d0b19e976a78eba46198a13d6ace5c6fd0bb538176c30beaba589f5384192ec307627c82ab176a7ba861d0c0c69f22506f72c31bc2ad5aeed08edc686576c23c68a186f70f15d9c76fa68e307ed8d69a7d143ddaf4d94bd632ff045b0d561ce58d563a4b4aa97f1650abbfd8e4f559c82e6cb4f94bf5f617270bc42e4e1788baae4e319a284aeb2586c5948e157672fd03558a30dc7397ed541e3598eba63e4747da3af1186474b8d54f7083282555f6eab0a86eb5fbb6330b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c418 : Batch (0x2000000000000000002000040009000000004000000000000000000, 0x421084210806108401000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x13d0c342632e71e6f726e1325c95eaa18af37b94f13109738a70a7b1d8461861dbec21eb195cd0dee2fccf0c348a4f5502f8b92db0d2e53ce46792ef389d2c465c68986ac4c33bcc4fa5d9a39d9e44cf323e8cb9d8b3b1373a5ee42482c7c4259af371aac9b88b33919cc84fb9cf612584b84849119e9e6a508b44422cf7199c8b7d550979b559a2648c84fae622e714e565198489f5c94ad56287b1c245aac70ab57e06715a0c15d07132721069127b598a85318c9ea0e236311553c4631a9ea94b957a2d9efb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c419 : Batch (0x2000000000000000002100000009000000004000000000000000000, 0x421084250806108401000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0xcf157cbd3c1aa819c95719ebb8ad842c36f9c88994d496c34b17eab88bdc334c57088dd35ea0abaaba4c18c374b9c3d6822fcf5a6bdcab861dc6baa896115b57aac4ddb0900ab3e4e33e26067a06731328f1b7a861d55151867ac6dda09f619257ad2c51d7eab7bc14a6893ebebe2df5157f0a2c49f0b1ae95f93ce41637749ebb47c594d29b8f18a2ec7c27efaa686ad371e18b453363f9124e0f6e153e5ec649cae8ab354ae8d5a28d5a6ae6c71f19a33527c687b8f85598c55a2c4599d225d82ee4ef54fa9c5882e6773919a416df5129a3168f636a97ee62bb7314d1773db48c5cf493d36bb7117573d8e9e056b857eab14f8da2acf045c955a0f69104b98c3d9b522390c14b9d60ab113988905848cd0519be8f2724f3970b56aafb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c420 : Batch (0x2000000000000000002000000009000000004000000000000000000, 0x421184250806108401000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x45c9435de6113b0cb5db090c3186d7a58ed0cf76ba6370503b2edf633ca720a9ba7cd64544b5f70919e5593f0537866d5430dd3131157d85fbee0b3d3d8f5066bce5b0901bc4c95deaf38487a99a5dbcdf7151e21825cd5f2aea33d7d8bb212b1272cf7a9513ed1b74c14aa27af5066a7af37dc547d9ea0cd44de7418a8e73565b09227110913042eee7517d8912ec89b3dd215d9c9ef431e33d7ac14c72705a9ed7242461c15ee14e6b0b57985faadee7b928f717e3ccbf0849eddac3a5b5c117257bae62628aad0f606a9a516ab156539ed9a1eccf0ab5f86767a460b3d0f71aa67ce60a2b4aa99b518483353d0af81528f355a2c559e67b88c95f63c4b0a8339273151599e87b3540ce8153916cf30e73057ab8423f11798f311f84857d8b88cf6274b7b86aa4af114a265c21bd1b4b4a8c95ab0914a505cf1507b5f88329d4a2e4f34f8539ec25e769f6ac45f60a73da9414e7b89909385f6d509ece5370df1323bcc8d8e37bb0e0ac5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c421 : Batch (0x2000004000000000002000000009000000000010000000000000000, 0x421084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 9 14 0xf30857e9aa115508cf35456fd66959a7bec3dd121e65bb347bb0d2e053a25ab1538425ccf79bf5f71305dc44384f634c163e2e4668e753c7c1260a19b11a2cddf6c508fbf5c63f40b77eb34a74bc4c8a92d70891226d522a25daacd7ebed721e62d9ecfb061c4dfa4545fc45f74562d542128ab9c52939a6c16aa3f48ec14fb0bb828cf7d9dc769f6272cf82d842b2fd8e8fb5dd3e260f189bf423ac37e91d33439d45b89c5db0909cd855f5389cb3e2705a1ba47d827d8afb8286790562beefe29e334cf7dc5433cfb12979bf69e3cc8a986a1a1c25722134520b4f0cf7dc7d4e2b2f32b3750b7d96725bd234308fd059a6796f19afb187710e1968cf829a6736117e28c978a8edbb96593d5626f50f14e8cf142cd828f311653d461222a19ad788bcc4451366bdc44de20f350c245fc4caaf50a11168ea757e2722fbd5aa1c4f7272f566c156e1f4a320a2a2158bb0aec3057da84082b36c2657d8d57aa9451884bed423354a8919a9170828afb84bdc7a9057dbcc44d4a44def3923a39e2a89b0c415f644d6e15db2c24a889f71c15eecd7ec945c905084b0e4aab7b862bddc615e9120a9d1eea78f89d28a67ba45898a67bdc33d3a16267bde4a1aac52ed4f057d8449638d0f776876b0d3ad70a0c96965bebb398991f19e33c4eb160afb1ce7dae47e8cf18a82bf45dd3a7ebb6a2584127beeaec37b8a85cb56df13aa8f70ed425722e636d707ac163629afd415eee319e1aa67976a7828cf7bbeee61ce3b60abb1da3b5fa3160a5bc5beab7757e274b1da35c679daa782c6e863f461bdc28daa61c4c1095cb5c5f85cd7daf7b7baac76c6e6f19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c422 : Batch (0x2000000000040000002000000009000000000010000000000000000, 0x4000000000421084210806108401004000000000000000000) :=
  ⟨verifyGroup 8 8 13 0xfb0f353df7111c653cfd7dc24a892d1db45849111ab397e92d5062b131f6048bf6531f26e4a4e15289d6abee0ac51c614189b5dda45438e72f38291f7e849e262824bc4e12f322a162cd276a189bf48a92d708cd2229cb55fafb5c889bf47e92f1f76f9cc158b551c67d8b5334f714a44922fb8882ad9af30f355b8c668a5335fafb8485ba4484b5c385aef71227e84fcede67bb8c529aa2c4c51eecd7e8b0a842ee125dea28918a9170bee0a1c2a11eed70f770bec30dfa62d3c2229d7bafe272510927325798c38b8d570757898b0bdcb1a8651de7092ca61e3f13a58aadbcb7cb4b0c9467c54669aa282cd28acf7ec243044f8aaa75aac59c83558a1759f3970c15f6f517e44d055d835f074315f30e78dc4aaddea313a588297eab13a2ec4eafe0ab116227d6a4eb3df719 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c423 : Batch (0x2000000010000000002000000009000000000010000000000000000, 0x4000040000421084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x3b444d86fd1fa0a1899ee5a3ed6a7d0cf19b117d92d1db09272fd8999439df63f412d73bdd4a4fbee220eef32dc3ede69f82b148291322644e12f3222fb2260854bc4d864259afd5c882bcc8a93efb05b3d89f7d94c44dfa1c311335f74562d545c852c1511504678fd73d16aa0b7d568a16fa5bf63b4f04ec16725568b618990520a335f72720a7db166e11b82d3c177059c9059498b610b7ea5da17f828b7bb5cf098ed5686e90506ab7b33df613e67bec27ccf7dc17224248d9397dc143de0ac5115aab3d4e1da19acf7dc257223b410f3a0e7459491ced0c20d3a2c59a6783865ab920a3dd4196a7673610ed849058e8ed05fded6f09a28ed474768eda2c56835589bd4708c553c28c41e6d9e1dc91226cf58df60a274bb176b119e89dd48494f82c5433d13828586269d0a33aae61355768b12aa0d5d27aa745889fba8e344eaac30aac45722222ab13a5adc88b0d22c57e955172315fae7282b9bdc3f505a88f7618972aaa1bb50558c4e3a3f4415da415eb1b1c233ca782bec58c30d73617a8fb62bde9b19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c424 : Batch (0x2001000000004000002000000009000000000010000000000000000, 0x4010040000421084210806108401004000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x161bdc55271ea39c2c5e7418a96f3a4385aa9d8cbec748c33ee4a18b3b8e8536c2e911350879a859a2658b418a855b0c2e5dacf1f639e3a2df1341b5632fd1d23a69a44d518e951165a8bf64a46c3b6362f76118afd24e9d7da9c8a8bdd7e4f138cc148e882c96d21171d12e4e8b92a8b13e8ed6194315f6f0ed8aa5c992db04b18f55b9059288dbb632a1c08e71eaf3237591ab13a092504cbef2e3ee3f631454960b73137a68f33356e1434d8c8a6a847999ab717727c6889d047ec96ca50428b137aadc5c95941bf63f7b1155ed6e2adfa50482af63b4fbc5d36336fb08ed089a85dad70c14e90592bedc309 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c425 : Batch (0x2001000000000000002000000009000000000010000000000000000, 0x4010044000421084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x16946c8d91b5fa4a5eca6d7e331d28a415ae3f4f711bb2ec63a3f44e8f782afe4a29a58def0518afd8ce4455ed233a55c3ec7dc7efab4d8e4b112ea5d70223ef7ab8f7092e46fafbb1c668a4241897db162254dfb25175a28ababc66822235f1ef1d0c53f5ef570fd5a68a17ef73f405bb14bf7771acb058ec96a3731fa46e0a23b13113ace2d1b11d89a379d7a8c0d4484d5c416963f6a2415134a722b9d948990584da64a23b5f20a7ed443ded23debf4d8cd0c7e91133df633c5662afdc894d29a8abec226c58ebf63235c62da4b4c24629e6fd9291923658d5979c24ac9659d850d65e71316fa6bedeb4f1d244ced8292714e7d2de93cb5f60e9a2bf4415814942234574aad22f72ee282675ccbd882aaeef1fa297b105162c4c65ef6fa68a2cdd73082bde9b6f24e33cc53e8c5106cf7ec553e49c5ee4e7d5dbeec61c22fc70c960af705ee9a70c960af51253d905899257b9091058ac6c5f97227556f78cbb5ae3ed09105a2862df76fa6c647686be2dee35433c4e972d584c6462ede0cf0566b85f725a38fb1f682cdc16f84cb48fd0626f528a2f74d0cd7d88fdee2745888f504bc7ee612f1fbdd1444959b7af74d8aae44e94728f0551871a2d9a13ed723ec50fb52922e188862c44d5a08e12967d46cfda8c95e761 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c426 : Batch (0x2000000000004000002000000009000000000010000000000000000, 0x1004010040000421084210806108401004000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x1d23a6362df6189c64509256b9257184f851c563e19eb589ae4c588bcc799198d9392ca53d5cb28b753cec4e6de93d2e26f5139157194e8b7a7626062d86331b16f9ca4f137a8cf2328ac4dda12e8ea2ab7093c76a2c579c145cd638a8e7748d5041b353a275e61d162557a9250f5828cad86136f0cf57c7dc23cc88a2646e5e1cf2529a944453a4f91153b558a05f53e34a3deca3dbcb78b4ac60a7d0d51999e27d8a33d6f89a7632fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c427 : Batch (0x2000000000000000002000000009000000000010000000000000000, 0x1004010044000421084210806108401004000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x84d0447dee3b45a69b4718a3b6121574bc7dfb1d5c8a2d5c7babe3dca3becc5b4d347b8fb6a81d20ad718da6becfa3544ec7d8b5153c641ef1d5f8fb1ee82b8c5a5097ba0abfbf859622f746ee616339e3b1119efb0c522c14455396798afdc88a6bf47bd7c618f72ae3b730edafe2e33371058da2619c66efa60d8df644c8298afb23afdc887ed647dd04456c6b287eddeb3917a8bad5c3ee9a46d952eb77157cddf6a3698cd3c546ee20af73eef6b2ac60fd7bd7f1616aa308b70a84899161173970957424bed15faf51f6ab8629fb05b2b8efe2823f444dfb89a8dbc444cd6bd8c769fb65a78fd2124148e8fba6c270228f05bad443f5ce42455c75ef5731ac0a9a3f446e3b0530ea35f1417a9ee3034d505f7632227e91b3eea365b9c941aae106abd6df47a68c37e874a8e495aef713a24ab96bbcc4dd16384678e1b1c95ee58c3df1b259691f1cec519a62bcdfafb888b9163be850bcdfaf51fa3dcfd5cc7c1fae9a2cdc3edaa3568b191fa3cdea3cc335c2fb97861bf438542cd7bc96123d42457628b37748c50915f99b257ac6c35c1ae83c5c655647e96f709d8f91f7a8245aecd3f4545c6c592bcc12d4eb558a3ce9e1ea9d244a38afce6fa2e747a6a9e323166e18db1cdc19aa184d447bd346a884e3448dbe334792bee0a125425db4b06abd4fd6782765af53f5c233c5bdeb4b033b3df75182ce46b84bb350916f2509bbee8afd5c93b5bdeaf324e2330976aee2761 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c428 : Batch (0x2000000010000000002000000009000000000000040000000000000, 0x421084210806108401004010000000000000000) :=
  ⟨verifyGroup 9 9 13 0x8487bcb626ed11311689b3d4afd0cd26ee322a33dfafb798fd70ab43cc274f6f78f84893779a95f6c51ce39d137e8cf0cd7e9d4226ed96879b8e3ab9282c584822d4a791f696b1623551057b9052ed8a3f430e528ec15c63f488bdd5517e629835920abb1864158a12efd5c8b9888c32e4244695bb15e34b8991133c8a858ec2912b22ed433982c9c25f2e0ee9182b8419f3958955bd8cf0f6e1a9c4df73d062cf4ed88852c54cf7d8fb3b61219e61a7c618a54286519e9d48c9c58bec2763b13828911f6e30978ea12b91ee5c94c8a9ee50626ed7eba433df629445a761233cbb828fb1e7091e67dc1722314c13b4cf53833df7095c8fb13d7ba2c70a123144cb04b2d0e736f067b84d216f45cb422d6f0560d8422d4a08970add2e0ed4192f2d50ae450922414bb20ac334bc626f513d628a1122bb1ee7aae5da0ed88bdc48884a0ad77b9057db343de6ebf558bf18f82b34709055d85c99c7d8fb55a5c3ee0aa766a2c768bf1f6cd8a8bf0cacd82a445f91576876afc7b9c6cd82a15620f57091b82afc9ea3620b432adeecd1fa44dd220b4327b13a5b156e1d4a10f57b884c15f69f05aa0c55a763a3ec7dbd53e891622c542474a7ced3a8b1fa3f444dfb150a14e95589c15d219c58c1441ab4cd7d9131f69f7aa459f19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c429 : Batch (0x2000004000000000002000000009000000000200040000000000000, 0x10000000421084210806108401004010000000000000000) :=
  ⟨verifyGroup 8 7 13 0x354f652c247dc442c4f62ef292c612294c588bf47d96e3ec7a9c6f3668a10ea3367853a94b762e1c3de86415ea264aa961a58a738bf49e9253cdeee189bb4798f3161bd8c38ac4dea2e4669aafb13244d3af570837a745ba9c3ce121e6f10ee83888c382a958a69092c25ee3dc88892ca6122b0f792b85f6ab09d3d8bb0915f9729d25c6786a8364b19a47188fb1da9d623dc7bbed561f4898d555ae435572b107d9a57205f1d58a9c7a98a384756a99e9d1055da841229b5f16f9c8fb20b770f57dd368f611f63ed4e1ab3989d575a13a58afc559f6cd0b096fa6aab977dd8c3edc23ed565f02456217584a3d55f73b13b5b882a76b7538c50fad54ec4c8b19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c430 : Batch (0x2000004000000000002000000009000000000000040000000000000, 0x10000000421084210806108401004210000000000000000) :=
  ⟨verifyGroup 9 8 15 0x13b3706b4e9dc4157633c5da85eaa723e1de262846bad57e1d3053d47ab85767b0f126865749091c4172f31e6f5848c37eadd4219f090ab84855c2636cd11b24ba466830ce2ab848ab88bdd3e850a11869d3786b16e5042ddeb2514a84a70e16785795cc32d8c346cd6993b87d89d354f24b1096195e2e5765b05d1f6a1258f72d99c3ec96414b66f0cd5698a2ad3a2e4829bd762744e99ab93c98c3b6120a4629c60a1569d7b8e97385ca74bb799ad3e890e7588994284e854f220b1b11b2d9ea13b197db3c7b871c1636cd0755c8cd3c8b9558669ea793e8cd1f43e9e54e274c53898c4e8b11869d3c8992844c944fa3d4b79ce3356f7bc64c53a9ad3e09f8d8ac1d58a13265061c24eaa1769ac829ce3c429d8b058d8c51946b82f186d72895d4a0f31d31b849faa10a527daef17696c186532a8e90fa8cb3cb614a56828df4ca29d3acf7d8ad0e2f114a71c9d764b3b83160ae318662c7c828a51eed71fa0ce9d82b8d8610aa15f852b8c5f8bf38aad9b25071628b714a5b78c4c668f51ea92956f33a8fd768fb2746b9f6ab58ae4f6912aab191358cd616ec5226b92d82143cc1453622b98cbdc7b8618f75ca145ca24b6e3558ab2263b1226a9597092c0cd588fa5f5ca262b06f314b9708c51aa5346fb9ae6336318a5b7d8c50f3286f784ae4358b70f219af342ac57313a5a5c2441225cc444897f058cb5dee0b7d854350bd46bc1447c79d0e123146bc9430e4af182bdc4b8a54884badcd62946286f61a74f713a5852a4448c1576142ab2ec49c67d8d56fd13e27a915289127cd2c519e2ae0a33c4169a3368ed5b08889d4b7a22d5aac65f683 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c431 : Batch (0x2000000000040000002000000009000000000000040000000000000, 0x4010000000421084210806108401004010000000000000000) :=
  ⟨verifyGroup 8 8 14 0x30c10b115cb5c2fcc371a2c1ee3e7388fae4e309179c146bc4cb638463c5a6ab83abc4d173b13e2c52e2c4e160882a7c14c3b56522a562857a7c9ca5e91226e113e488f153f1719678a50bf39d621759f192765562625c8916239d222ad4a3914ac5078ab4dccf1139cbdc56fd2321ee673ccf61052ff093c64b4748b851624445822cae9134a9482a7c6091f9b8e167ac447c66df466dd71e9292545467c166e3324abf13e20a9f448cd39ccf418e73852ef7b1bec48852b1493b85ea3cc538c578c4e0a244455161dd22b10e715a7748882b8516a51aa979274287a92c9398d229f7daec2e44954384bd5e6445772c618b63bed843c707437b95f5dc24b87a7d9435f0e55587bac7c7b8f3889052eef378cf6274b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c432 : Batch (0x2000000000000000002020000009000000000000040000000000000, 0x4010040000421084210806108401004010000000000000000) :=
  ⟨verifyGroup 8 8 12 0x76d549ebec495ee122b10cf848c3335faedaa94112f2d0a5c467af70c34bbf63a0cda0a4a19b4184a843f445add9a971062ed16a579ae40fd41a9d160cf79cb47ec7532d5125618bb82829f6152c942ed424ccf5e62e46aadc61a5c618e15da64173655ba963af123a2dd12244f624f557d88cc24ed186831823d5863f47ed56771d18262bcd163d43d64e91232232bdbb5ee1e2c382b5c74861bc5ea465ef1d0997b86bae460ade3a67bce969d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c433 : Batch (0x2000000000000000002000000009000000000000040000000000000, 0x40100400004210a4210806108401004010000000000000000) :=
  ⟨verifyGroup 9 9 13 0xfd14b7abcc50d11a582fe32d755bdc4669a20b4daa8f320af53367a13acf033c15eeab1ea66b56c2fb0788cf38dd3051554a43056f3d82bd63623262ba509738b0a745b2ac222d77685869b1982b34c57b8cd08b3391966aac62a12e714db0819a67a6d86323346096b19aab544f6aa22c22e77558cb3df6a7155115aa8e12aa3d65ed5a6c65f65ecbdcf47a9f7590d51ef1da687dac6ab197e943584b2919b4919a786ac66c34d142475d223b9158d54768892c5aa3cc6abec6a94f79bd4ce3de3b418487bc7c4ba32d73a45ed4fa6a5afb88ae43f6123a5ee0a6c15ef7b55876c24788accf5d28cc163627b9d082d667b61082cf541b1bcc82867a7e2b557dcdc3de321a4889f6b93e85abdc57bed4a2123f5dab92ad421aef72323049e7abec6b93d23361444bda87097bd2d3a1d4629a4710c2a5304828ed20af7558fd388d7252f55ba850a20c84b0c5f8bb3b87abb506a10ab41a9c4147ba0af1348fb19afda0a7d121ec558b75ca1434982890f63ed56a11ee3d5f62dcc3828b98883abec8ebdc6b1ee8eafe129d0fd739ee3f47b9e7437a8f11e6fd719093f451ec2e17da9516055dbe9ae118a679dafd0fba98fbaa89eca46098a2aceb198d94d5a42ad6fa6a8f61297297b86198b6918629ac3338a127cfb6178c14c8a9e0fb82da6aa0f7a1c14e1a6862b84a9a8e14a1ef194edbc3ed3a618695fdee9a555fb05b0c247d8316c2fb828c53ec62c15e22af7329a384fb617bc452325 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c434 : Batch (0x2000000010000000002000000009000000000000000100000000000, 0x421084210806108401004010040000000000000) :=
  ⟨verifyGroup 9 9 16 0x9f0319960a3ed0522ac4798c37e98a30c3ec9653b360a9d0cd79ab43ed3e5b9f43353a2dd4a05d66b8cce41458a9c4ea7cd61431903b2b8d650cc66299479ab52e19a791f66713e973e88ca7c4eac46096e4f94a5b21219ea517e17e67cdc569d82c6c5687d4f8ad52aec34882bd43d6328292d621fa33b3c53b154afb3b828d8b1f1ee3160b3d143130ba1465b3eae4f6911e6828a51569105fade0aa13d876c44fd19f05a98f719c7ba37374f85c9eacf1fa7687744e0ac37887387bcf4755b98711628b7186f123e8889d16e9789ae48c8f32af411fb51a78f519ea5aacec5697e1dd3a424679eb054fc6c3d87bb353a0f77499c182717b98d3e1c6f306730e32f74baae3a851e60c705186e38d86f06362a8df628c5b81badd2e19a6b518b728c769d0f61dd86f189882a94385565bb041e44fa960a7db3c25cf2214ce38cf6cd53a247e8fd0f784d0dd25754525b557d87b9ea33df7090fd53df7115c8295d3051fae71c662bdc5894dcb866aacb1b98288791f4ae91aa8cd08cb3556e19ebed4e3143b61282ba473bec3b61215d8ebde0b199b8bb06f79b143b8b93f4ae23acd3c4f6172cd2ecdeb111d7a8e114b1d7b9053842967af7bdb0c828f18c8f31625cbf6aa2aa3c54f7b9e93d62c4767b7b7bade268b119749fa296f57983150974cdc29b097484767aa2c442757f05bdaac2fe3e22282c7e7a27c465db0916f05a1d2dee314828757bb0ca884b94b114167ab703abdd861ea75358f50429a56e975c8c5284c378d2c67aee2617279b140658cc159aab07aa7e32cf0f3668cf7e99b05c92622e762a95f683 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c435 : Batch (0x2000000000040000002000000009000000000000000100000000000, 0x10000000421084210806108401004010040000000000000) :=
  ⟨verifyGroup 9 8 14 0x30c4b8855cb5c71a2c2c4246c3277a852c4e123cc539e313828f30f16bc4f36bb088c7c888d71ae7a9ec13e79358f6a3489172579827d23250fd5cc7dc62d325169c1d54abd86273b0b914784bd5e61af631864163f3d0f1c1d0dee0c3c7e4a61e836124a9eda4aab0e4455f9e89ee2c2dde387a8dd4c2925aa88cbf42ee4b051ee67573119edde274b0bb0fac14490513ebb335221cf6341883244e222a3da2c608f69117e0a39c48f8b1076366aace72c2a78a7b98f122f16cf8c8a3212244d582a7c4e90944882c252739d22a562849e0b392ee53e764dd16f320a355720d582b141dd2220d3ecf2d8f4223739e9112a713aacbc79884b153e3343cd22c552d14335623c59f197e81bd76294f21ed46d52ac55a5c88a32176a79e939aa8a1227410a1339e67b15866ac455a5c44a9c5c9092ad122eccd3ca948e8b2324667a19eb17883894e8b55a45c2fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c436 : Batch (0x2000000000000000002000000009000000000020000100000000000, 0x10040000421084210806108401004010040000000000000) :=
  ⟨verifyGroup 8 7 13 0xa1ba474bf449484ae5ae0b714150d3e134b7abcc9b89f23e3ce870918a50c2c27161b5e4b05a58d709d8cba40d71378c9759a911d2a5bdc444e8a694d6697f196bc1556f70f741586505610bf7ed7ca88aabf6bf7d27a695b9550cf798cf186c582d4414f059eaa2a9a836912547e0a5ed51bea836120a4f4a35fa58913d46ac157713082a959a1421a555109bdb5556cd13e89b3e3244c222d552b345c94acf7e8891e62e5aa9f0459237b798516aa958afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c437 : Batch (0x2000000000002000002000000009000000000200000100000000000, 0x10040000421084210806108401004030040000000000000) :=
  ⟨verifyGroup 6 6 8 0x424415eb1b20a5f90542586f720aa28b915873a958a44484862c467aa7066a955f2570bec7b8f73f4a229e0a25c415e2a714a61bb5c313 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c438 : Batch (0x2000000000000000002000000009000000000200000100400000000, 0x10042000421084210806108401004030040000000000000) :=
  ⟨verifyGroup 9 8 13 0x1051197d8910c389a7419df6cd82ce4294cf20acd92bcc7a87ae3636545f60c58abee8e1f6d57388a8b127632fb13a8a94d0e99edde730523aa6945a88e9a0c26df55226295137094b1ee23b3dbad147ed347d8fbaae063251e5246c3cd4a5b9ec5d9377b8cf3cdfab107ed5522c3a8d7c1fae9233557384467b4709cc6478cf68f4d2335514255894c454b457dd8c7ab0e3ed562c484a46322a37d29e62e1c6283b71c64ab128bb1628eb34348de710f746d8617f4517f3b89adcce18653deab70f248b14b62c457dee1edfa712aac529e618f789adcc20c53b95c55ce45287b48adc528cf7a8a5749055598155466d4632791fa3f4f6389515049b9254de8aa1d7e266715da43b61216e7b1779cb0e0a1d2fd739372122864af57983dc14afd0d377b9055142b14e39c66bcd4ac50b9aa858aec3babecf0d2338a3994f2cd92b845d867a459a1636f07948b354f197d95f0c35c89729d63150bb99c2c572f3669761733961d443dc4e8619a46f58c16be62c5caab7bbbdbe2761 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c439 : Batch (0x2000000000000000002000000009000000000200000100000000000, 0x10042000421084210806108401004030040000400000000) :=
  ⟨verifyGroup 9 8 14 0x3dcf52a22be3555b7ba2c4c829513dc295ab1114f057d85ca5c78a9c30d72ed89b84a5911c38b9545da172162672859a38d862b57f7b14afba2bf438e7a0f3a7da70e384712262b5134b9d44243cccb117da968a29c27522c30ee25a6588a94799137aadcd2c515603daad9a9116166a85f6236cd07b55962fb538afc766e16355277690f1589774ed84928bbb0d7e27191da29e0a14e849ed4520a44dda7d8ac82a2657e76717e8fd2c3251059e85554b115c884853aaea24468ecd122cf92bec1aab953c4dc229c4ea36c30de1e6697d9cea5628a18caab1f6a108299d56679869d1ce1f4bb7da9c2c54f138ce3c2c45ce1cf6226b1a28d50f2274fa3dac4679ce1dc61d15eea5158b0c944167a07952c4572162bb0d5afb3c415aa28556cd92bec5c87d29cd313708c33dc8486f92bd49e95557c5f95af74ee8b135b85714fb0e1ca709e2dc44a5cea06f8487788bed4b4514d2a878d447ada42de6f61278e72d9a58a2dc3a87d5ba5c1ead5518719f54eb12842e8d258827ac4ea3f4416bef72aa2c6bf138ea763209 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c440 : Batch (0x2000000000000000002000000009000000000000000100000000000, 0x10040000421084210806108401004230040000000000000) :=
  ⟨verifyGroup 9 8 14 0x9f1ea142cd30e0a9d1cead282569111ee1c25f03c641ac2b259159ab10674f8c55b9f439d725b8b73580bc616aae40f3115ca94f619aab1135bab434ae52e1a4ed1f6b521239e22a54f8f521244ed2692a27109f7e87d9a626f14e87e9f72921219c3b9d4aa232fd5b904f150a1427cc61daab14a2959e4459a9f338d6314f518a52bec3b63b093491954400f0567a7433cf582a940ed3a275566713e15ca709d79a7d626b0b13385894cc63f5512e8cd5698a973c95513a2b89d1ea5d179e43ec766713e973e8569a45898c31bb42c59e3153e30d4a5b0bf8486798c678a53c58a5b18a6b82c6c88a0a2b56228c39e12ad52aec274d215a4b588e11facf14653b154afb3b90520ae30a362c7d13142156572854a2c452b8576294a1071dcc82d3cba4454aab66c94a2abe768444bacd58ae4f6910fd1aaad7183bb8437b35f63ecbf093d858a3f633051fa6296919aa37dcf4764144e60b1b3dc619fae303bb3c3db35c2fb0c34e88d9f6a10b727a94f64dc1ad9efd18666add3e3ec6b1ce4b518ec0eb435089cd0ce920ae3529463d452852c14f2e34f85e4a5145df035513a789c35114b17b9eafb452863eeab818c9554dea35f0fb528b74e8b716e6b51866add2e18a3ed4ad53dda44b9aa0a556bec9a0f6a3186971dd86261f6d513e3560b3d1da318792d47ba84f6cd08299cf2294ee27df6cf1aa66add4e89 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c441 : Batch (0x2000000000040000002000000009000000000000000000400000000, 0x421084210806108401004010040100000000000) :=
  ⟨verifyGroup 9 8 15 0x30c5cb5c1258eb0dc68b077045b854a6f33c67d4c67d0dea44c1de26f510a709cef3848f31322def5315ab13828f30f16bc4f36bb1092231f1ae19c5093e7b48917257981ed23250fd5cc7dc616964707572af6103c6cb69928f3306b7abd3e273b0b912524b4384bd5e61af630b8d8e3f3d20a424f1c1d0dee3dc7b8f718679e1daf611ea3d48cbb61229cc3a5dfa4f49ee2c4f7175f30b777bae47ea3ed517650e3a2ed723dd050919ebcd8a13ac3177056bbc6274b06ac24545aac1449553344faed222ed0622427c896ac5450c14e22ec5da7c5f82c4e38b1076366aac2b562e72bea7b3e3213a8b13a89212244d582a7c495e222c918a8f384a958a162971054f8891e69152b142bd4a224854f86720c2b5622c54a7748b3c52889222854f8a533473b3c67852b3cee788cc3dafd23630d566852a44d5628cd10a28b5588b5572a32ee295ee0bab1538910f6a7388a56285ccdc5fbdc8a87d48b3c488ab4b9c437b141e2ad37032cdd4acf15af715a2dfa0eab11f42ad5a05d3ca94529bd76892228c8fdaa85da9e7a28513227411e67b1585b15a7114a29576790774e9d48e8b07b212889e54a0ea0eb5f3ea2c274fa16c69569dd620e21c54e8b55a45c2fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c442 : Batch (0x2000000000000000002000000009000000000000000000400000000, 0x40000421084210806108401004010040100000000000) :=
  ⟨verifyGroup 9 8 14 0x3ec42626ed22644d9a14b1144d9efd033e5afd8987ebec156bf7ed1612ad11550452ca482cddf629b110fb5fc5461c163ec50e70c58891582bce3e28a5cc245ca223160af318a23ac35cbf62611333dfaad1e64552d25ac14c9111cf1552b15f7551057b8f741482aed8a3f430d3a30d8b05718fd16ecd2fc7b9e6c520abb22218b117b9fa1c288bdc88bf4a15c8c32e42444e9a56ec578d2e26272fd12233506414e213b0570a845d9c2890e10e1889a53215f11065106cd88d854ac57dcf418b3d3b622454cf7d873adf1d19efb122ed84828456ed0cf4ec9c49d3afb1da33cd74ec4e0a1cefb0cfa28e7a1c2462c1433e0a14ac378c4dfae9099848a54884c923092b88fb6305788194319f5f7150b19491b789c705538678ed4bc257210a3b683090855bc744b5055b8528dee15d90547586f189bd44443352305348ad274ea33df62b4619d5ce1db091da161a6aadef059b9052d48d88b7db3c0837ba456ec520a545117d9111ae23b27cac1441556fb7bb354e3147a81d5eef576c24669c2fb1f6768f558bf572176a30cd9ba2c1d5169709d418569dd62cf1117ea2a1fa78d447b8c578cf696b703152e0c5afcf53af7a5b0e2719 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c443 : Batch (0x2000000000000000002000000009000000000000000000000000000, 0x421084210806108401004010040100400000000) :=
  ⟨verifyGroup 9 9 15 0x4b809f054eafd171903bbcc939bc67d4c67d0dea19f130cf89bd4719c273bce123cc379e61bde313828f30f16bc4f36bb0792224bc7c6b884bd4f642462943055191725799251fb1f7182d3a3c1d5cb7d84928f3306b7abd3e273b0b924449492d0e12f57986bd8c619718fcf4424f1c1d0dee24b8750c3b47bc747b94fbbc95722eca7b142760ad778d44556ea0b0d0e5b71c3c7c1e38faf9531af8b61eea22ca1896bdea78b089789fa7ae1ee249ca887bc5bdc3f5726ba9eef3d89d2c33ce220a4663e464f3634e89d1e6c50b68cb3d3e3147d1622ac2e5c2b1b19e52e0c552b9c2760a0a515abdfacf09d609093887720a9f6284fa8dfad54480f6b11bb343b93ec524e52841a958a1ed05079c154ac513a5895ecf156bf1e8fd1053bb1455afc39dfacf3c8b9083328ccbf33d8c0eead588418e328a958a0ca7720d9e5b14a739061e6e33baed220f6cd33c1d562471e644de21e2f3afb14bb8cf7b82eac54e1ec66aace23cd8a19e5714ae719a56bdc7b9c437b141e0b952b3ce71139cbdc56fd2228c85a71e62e14caae38b9e939aa8425aae705f92d1c19e9d3a95af71584d0f671122898e27523b8516fb (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node479 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x421084210806108401004000000000000000000) :=
  (branch 64 (branch 194 c421.sound (branch 174 c422.sound (branch 184 c423.sound (branch 204 (branch 170 c424.sound c425.sound) (branch 170 c426.sound c427.sound))))) (branch 54 (branch 184 c428.sound (branch 194 (branch 69 c429.sound c430.sound) (branch 174 c431.sound (branch 137 c432.sound c433.sound)))) (branch 44 (branch 184 c434.sound (branch 174 c435.sound (branch 65 c436.sound (branch 69 (branch 169 c437.sound (branch 34 c438.sound c439.sound)) c440.sound)))) (branch 34 (branch 174 c441.sound c442.sound) c443.sound))))

set_option maxHeartbeats 18000000 in
private theorem node480 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x421084210806108400000000000000000000000) :=
  (branch 84 (branch 137 (branch 140 c408.sound (branch 146 c409.sound (branch 142 c410.sound c411.sound))) (branch 130 (branch 116 c412.sound (branch 122 c413.sound (branch 113 c414.sound c415.sound))) (branch 136 c416.sound c417.sound))) (branch 74 (branch 126 c418.sound (branch 140 c419.sound c420.sound)) node479))

set_option maxHeartbeats 18000000 in
private theorem node481 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x21084210806108400000000000000000000000) :=
  (branch 154 node442 node480)

set_option maxHeartbeats 18000000 in
private theorem node482 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x1084210806108400000000000000000000000) :=
  (branch 149 node412 node481)

set_option maxHeartbeats 18000000 in
private theorem node483 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x84210806108400000000000000000000000) :=
  (branch 144 node342 node482)

set_option maxHeartbeats 18000000 in
private theorem node484 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x4210806108400000000000000000000000) :=
  (branch 139 node280 node483)

set_option maxHeartbeats 18000000 in
private theorem node485 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x4010806108400000000000000000000000) :=
  (branch 129 node191 node484)

set_option maxHeartbeats 18000000 in
private theorem node486 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x4010006108400000000000000000000000) :=
  (branch 119 (branch 100 (branch 126 c115.sound (branch 118 c116.sound c117.sound)) node155) node485)

set_option maxHeartbeats 18000000 in
private theorem node487 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x4010006100400000000000000000000000) :=
  (branch 99 (branch 116 (branch 118 (branch 129 c75.sound c76.sound) (branch 103 c77.sound (branch 115 c78.sound (branch 97 c79.sound c80.sound)))) node134) node486)

set_option maxHeartbeats 18000000 in
private theorem node488 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x4010006100000000000000000000000000) :=
  (branch 94 node93 node487)

set_option maxHeartbeats 18000000 in
private theorem closed145 : ClosedState 218 (0x2000000000000000002000000009000000000000000000000000000, 0x4010006100000000000000000000000000) :=
  node488

private theorem red145 : ∀ x : Fin 218, Bit 0x2000000000000000002000000009000000000000000000000000000 x.val →
    x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([145] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blue145 : ∀ x : Fin 218, Bit 0x4010006100000000000000000000000000 x.val →
    (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 124, 134] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

end EndpointCertificate

open EndpointCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro r h108 h111 between h134 h104 h124 h145 noRed noBlue
  apply closed_to 111 (by decide) [145] [104, 124, 134] (by decide) (red145) (blue145)
    closed145 r h108 h111 between _ _ noRed noBlue
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact h145
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h104
    · exact h124
    · exact h134
