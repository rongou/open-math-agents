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
private def c0 : Batch (0x2000000000000000020000004419000000000000000000000000000, 0x2004010006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xcf22a09b92aa48a936b18391589b0c2ed511315dc6dfe24b7f153730ff8ddc427682c32961eeb3a8b3e272d14d29b6b18f5f7f9211825949c99d1b1505961a621e42e6a2aedac63a53438e8c190d0606ab1135d92947490c4c4868a2265194c0d8609f3c893c1ea71d1034287f903419850ed0a594dc85822ec9545c33e3b071764cd364cd3aa08a9504ff908a0d9e531308153836a6d6e29cb728e44d42b36783fadd8703a5827d3610342a6d6e3fc90c0d56c133c23d2a2548f27e0e4842893f1581b0e6e1315d8c1176b98dbfc5d8618a95da845d9529bb98b333ca0b0ed71396ad411b22d6ebb08911f374a8a11072559b0c4d52a4952959b3e26053aacb109d41ae5e6c7143558ab48506cb2422c58e4faec569764ee26cf7fc640bb4289567d454250e2e142286a2c39781674fd46a6bb14231d0a545074ab0e824d4ae89f14ab90c767a895b189b5cceb2bb09da0b0c2eddf13969431139dcb497d3426c4db0e5f398a82c58eab19e4556289aecaf89bb3e6a22ab997b0e3218e9b0c74db0c136c7818a714ac75dcec29d8e40ca9a0f2627cc744eb7410d75d89f2da9b25a7d6093967bfe430f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c1 : Batch (0x2000000000000000020000000419800020000000000000000000000, 0x2004014006100000000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0xb909f5c96c4a8fe12ab940ad444889908810a95cbc52aab05b0f14aaae221975109f5cbc4448953f8992dd16bf8b89f8bb71173372fc5f88bae54a2449d61bc626fd2828c89d07b48916bd31de625422d2b175f8ab44c4fc5c8c93d8d85789b0c58aec2ee5e2c4b78bafd4309047d2b095584a88b2dc4d7207127c257ef712aa5858ae4378890fe3da55729f142a38a93793a5ab0de222c2a5361424f22a6f45b0d7f07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c2 : Batch (0x2000000000000000020000000419802000000000000000000000000, 0x2004014006100020000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x9b639ec63c545c88b50952111aaae4559431587bf44dc8b9f9358ca1e27422d7ea189c242866213e55bc62a27c2d5e22a66e4716a4b57a226424f5394aaae2222c4dc2ad928b9fcf51984bcc9092aad8b12262ac55ae6224cc2757a5f8cd86622549684f8b155d1f32c71364594f116b917e324e65b618ac2c0ed7a508b51478a87392ac442c5654cf6a14a8f124a43d1a43c0faf1928c57ea90b91413790d7e10f55cdf2554a851613a4456a950de20477428bf2855f33aa53617a5aa3c479ac64a553f07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c3 : Batch (0x2000000000000000020000000419800000000000000000000000000, 0x2004014006102020000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x455192b4bf152c71ee456121cc84a55fe08936c241b53eff5e88cbfd8e3dc27e66ff5c83f2ce214ce9b1724851258e2a989bc4b62a0ad45d4e422245b06763a6c225726f9994cb08be49d154f8890be49c2fc3cce955e8379ee8b5c898a545052abd282b1639ce16ab14a274a547831bc43c47f319e53e22695090a55fe9b1fe24b0724a44b252a9f5684790908492d3f194292d3fa84031d1e4a9f83bc56215377c248c89f46e86ff13aa087b29f1918f2d5891912a25a7952b1e430b55b2c485162a4af8c795ea68b558638b854afc2862b171528bc4dfa0555628d8cc56121562ae665318ea99ec5591108baac66c23f450cb463afea731156478ab4cd99638a6965a1cb451d6222cab5cc66c3158585ec4c478852f4508a189a2e626d18e7b1213c90b57c9b99845db5212423dcfc242f145cc626a57faec538458f747c653d233111198488b466231b0de23d62ff14a1bc479ac428be5b2ae7344cdd5602d8bd6a9f02da7d4214e45511232ff359ee9f78a2c8891e1e48d1ee814f8f14552a2244dd0244bdd5242c2353e0c43b4abc47bc6516ab5c8239febd16a7b22a9f80ed479fe14ae0ae82b7216568ef5ba6c8c90b928962131b213379393f11b45c267aab64878ac427c3fd3e6f78ae4037bf4794f89552bc5728b22a10a8ac64e24847e90b90cc5123c54114185852bc623254aaad8ef3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c4 : Batch (0x2000000000000000020000000c19000000000000000000000000000, 0x2004014006900000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x2775714e5b9192a73d5584a62b431478ad848790f2aa53aad82ad13551e2b195d855917c9ab48cc542aea75b65c2420c419929f65c1c2e4de4cd8e11923c39d14de9b0a69f14a2755a836592f172b11621573bc658b5c82357f2d17f55a2933639bc4fcda5cc90ad50f5289f10f12572a517e89a862a5727e4cd8e7b5d88f31c648c96382952ac7909477b9cc54c5fd3dee8355c2c3059213a56b256e0c9a3a7c87b1c304835a947648c921f3b10f9dd5c324aedee6f47c98a5cc50f3dadd364544fb2596115a3cdc152b994854ae43da562243e2abd31c9e91b4a42356b215690f13d574f31145572c108ed7c9657efec955c0c4859222c55ce6ab13ab963890b0490b244851633490b244de8f934dadc53b1c47d1514e2355b216098e48592ab81841a9c5c87b4aaac29c9bae556c116e5388ca5556c7888c919a60a7eb70b153b1c2b56e1ed92484956381fd62ad60aae12f3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c5 : Batch (0x2000000000000000020000000419020000000000000000000000000, 0x2004014806900000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x23c6482467a95758bf23e2f090ab2e58e5349c898bc5fa84d552b0b21648490acc8ecc68e1fc4aa9d93030bb4593d3f56607f59c2484bac84c566e07d60a9c3792a22d4ead648165869511745861cdd2b090215428f4ac2d7e2744c4f61bd370b0a7568bb4cbfde31322608bacc95c2cf4678a0a7e4f55849298a87d13d4aab59247c4fcc459ca45cc44255665356214545ace625349dae7315cc55e207f5c8ad418b12858695117175fc1c285664e459d462e4ec58ea37b18646d677328aac8911729f22e81a8de410a9556b24598a3a2d8603f9f6a6790831672c9e6a741041916b90c6546da9575d1d3ef11422c4a161afe0e1569502aea6794aafc4843d87b60c9d5612760aad8e1724191ebf059ea727a6aad2b410b189f41e16ce29455b1c558cd50a7ee72d85c944a8b3167378989bcd62e1d75f286a5cd636085508ab66a7ca39258ba544bcb1a384e93333d1d2af122a5f8cd22a8d558a3ccf3227c8aac5e2c785858aac2ad1295121938cdb09214b69a254cdb1a0c2b52a2c48ba5663130a719ac75589d0c7d2d2aad0ad5952aa3aacc60eab9254cd41d0dff19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c6 : Batch (0x2000000000000000020000000419000000000000000000000000000, 0x2004014806920000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x94adc4d966b5052a2d063cc3cde28b1d63fca0bc5e68353811e9529c88911aaa75e6f159af48c8a915d948ae9d63ab37b8b72ce06cf1662344fde28b5488190333acc9a8da3f52a4c4954dcae2ccce8f2dd3a206b320715075789035a9dc8193ab74d8479530b2628ac0c4692a25a7745952fd50b0c3f55d508296f1529bd161e2a55988da1eff3f48e98611a7d1054af154aec459567588b618095b8ac66b1723eeb8496122dee0c74a9bcb198e9b0b94d933045d952af755a0c5082550aab17a67a3b0e1650450b0c2c5e2548a95d81fea231c5cb759893d4c478a193bc426d2a2551622d52b961bf48b94b2dcc39b845acc28566ad94c2409acc5325bc5d66f722e4d8a161c2e26bf09489da8aa59219e54a069b16a4957aeb53854a6c24aeb4f8455e2eb5e89b67a9c42d36c714254a1e1e22556a9d145948b58a92524b1b4aa851e57cc716a2d49ea921e4cd413da553630488ad44e9115a8c724b1b47a553ec35c8998a1266a9aad9c455e219325549bceb08aa2c3d91545a845a9729b4a83aae495133428a1050ca64b63112b933a6c8797243c1d64a3178a2d52c35f84968a6724b17113848ee54cae1fd3ecf24a4944959b45a39152a31394b0c44d06274c38e8c322e888b98ad848e915899be6e4f44e59eb913633d0633d731da5ad43f84b379250c709a590914254c949296a54d0454892a6d4254e3e12537a2c2567f1508145c268f5561afc3f92522abd24ac73785a9318abad3e14792bdc1eea64453695679251253e9870cf6b2042c667af9bd432927e8ac4450892a2d634761bc56707 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c7 : Batch (0x2000000000000000020000003019000000000000000000000000000, 0x2004010406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x6f294475fa9d23a8aa9c5488d53825562fd5988aa3453af437a9516c709b8a91d7e88b1595aa6c4751e9d88b0c4b616106af17ab38888acbd110a28eb9ad6d5e5141ee973553bfc4b4a77fbde3209d9693952acc8a85ca958f0b14eff05287fadace5a2cc1a4bd4eb0e7b1189b14458a55985c919538ad46536c57f8c726a90ae49285ee7f256185ee7e8f13e9513e5989f12a1d55c5427d1e27d1b1d5cad49f8b59b8b5618a7898a72343dcf52ac588856aa4295660a18aa5556c713644d6645556c311744e9622cb30a54591557a344be2a88a7cb604fd2d67170af9388b98827e6a95b4c54618a530d1629567133789a8af9ec549a8952be7b1155ae5fad72227e8fd6484955f3f046ad67a4454e1115a95f3f4aa7c275024f89fa7e22b362896aac9088f2e5570b1355c89ea558b1116608b58d1e9a4cc53852d3a9559d1e6a058a75674796c657afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c8 : Batch (0x2000000000000000020000021019000000000000000000000000000, 0x2004012406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x19e2c42bcf33d55a3c12ab967850b3d761ff1b242d755a2c2f8cf54841c7b97c41ceab17ab3d2a9b1228598aa38315fed709d2c49f7ab3d361ecbd0ad6493c37aec88c7d573302f51719538a7083962957aa6d9e51c9dc3c94a1e7fc6d5629aa70554d58ca6ecf350858c9192cf114fd1c2229ba59291371123721bd911b1bfe6613f4712a4de9a2fdd7112224d52f9285a6aab3aaccf94867d9e668fc3c51cbf07eae49e2f44468eb93ca7d1629c4454e9f172cf4dc1ea663156088a9dd69f04ab5ef65ec5c8914a97f1eaba391110f53bfcbd853dec06ea7cd9ef1eabaf8af18a232a75ebfc42dde2e485c854a43c5e84597d7ed542e62aba185ebfd0b0c585a6cb3a16bb2227b8b90a55caf435512efa689ecd53b1ef0b98aaec625ed713594925135b6ca533a692975c3c1335cc3c2f4f29f18affa68bf17a1aabb16abd4fa9dd711094bdd56485770b13e29c14ec57f9ec4ecfd64829e4a9ea558a9f4d81ae8d4fb14bf45c1ea67317a20e3cd2dfe29d0f42d761fe6759c5cd1d562e47bad45a89f26af55ca559e1fe255ab191197fc3c949fa4865b0ba191116a29e229f2323544d57ab912ac588bfc7e9ef0bb18ab167a8c9467ca4ff053af44954f21a6c442e59f0b0b5929fe2b4bd578b5092a84b97aabd9f07a9a0c60e3217217aa74acdc628791854ab166f3d1195e94b0bda5d4d2b4788816e2207f37c960ec52224644fe23472baf67604eb544aae62246c4ecb44e88b58b5632bd05ea463235622bf5589cc9422d456a94528aafc95217aca427e6adae52274b504aac63e29e8ed59ac640db4bb188ca741b5520713395d3c89b44cf53a956ac459eb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c9 : Batch (0x2000000000000000020000801019002000000000000000000000000, 0x2004032406100000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0xfd1372524a495592e8fd153258984ccc5250a992bf57f1718a2e489cc5fa5644868eacd14accc43149f5c89f50d362b0b0d6678cf1539d0bf6a93d7ea8490921a685ac862a4867ac51625a9134e841acd424f49ec844f5ab1354bd4de2c459a748aa84588b34e8bf22ab350e1458c844eaf428450acdaa0915eabcb362844d52aaa6f6b1216bd7dea6f18a44dea81ac85ea2e9d17e7a8fd3d516a928a0dea2e156654a868e2bc3f536a964ca44e89b5f8739af0e27e6e2a448a6ec56a82f53eb9059a6c4f4869f45b162a0b34d93ec509b28e9fa6ad64b11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c10 : Batch (0x2000000000000000020000801019000000000000000000000000000, 0x2004032406102000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x1250ff3d0afdb64a2a652179a5cf622a71921658a63bfc56a4217eef19ea90bf2b6ab21a68b514ac528a514c7c3a34628bf3170e316ab4d8a8c70a998992bf7ec2c45873a6d53318ad15abd12ab941820d5a2e62abd08b90845af6527fb154e4a5250915e8b52f67688c557eeb1297a82bd1b1115e544b1898556531319ea38b115ea99ed4e42f50b10aad4562959cbf5fe11aaf0c91154aac53622a9557bf6160af16d46bd642ff0a715e8d62c4462a17330fd858a2bd5fe834fb2c8ab5624a8acdc3f9062f4f33d538132eb4aa0c5c9155e9e68e3541733fa3c944c4de4c6b22f4564de951721bd7a799e87f58c56764f48aabe4b137528abd54f6af13a354b29b13db194713db1ad62a29652ec62753f3d6ac448a93a275b1ac92524a35559a6c55620b54ac542c64a3562b379eced9e11ebd49462858ccf6b9ea624c40f64fda55f3dacc544f5aa7e8b917e9ed1e4b4117a22a28ad5aae56b25a48adb4c9d168f2928e51e4a2d452ca5d8d9e12a5962b54990b56284eb3c6782a95b1a7e7b117385c85cdc63e94bf41c4f5948bd4a5fb450bd17abf988b91314aa6e25367c3af68b1508dd2e8e9c8a9cdc6569747a8831afd5a18ea57ec962eb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c11 : Batch (0x2000000000000000020000005019000000000000000000000000000, 0x2004832406100000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x2ba5294561835ec75118e26a8161d6c63a54358bb378c317657c30da66a570dec7c186f08f59cf230cff35a5ac566fd1624c467c56860aeb1e9b15485762c452845c951558aee2e176ab095988ab07545aec26cf6c37ed44a88c38c9fb339a863ac5430a94d93167858a6c9b9fe2ac397c3c28e832664c6a30f031aa5af1b08f58c5d762873114141d6c9085d93f5398c6c5894d1354ad0e8e24283adc6596ff1962b6a518a157b8d6c5da5b3b1512975b92d04deb38b8c531ccb22e3f5522523f8dea52ba96bf58ebb7f9194bd39097a849b63dac8b8abce51594d658713 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c12 : Batch (0x2000000000000000020000041019000000000000000000000000000, 0x2004836406100000000000000000000000000) :=
  ⟨verifyGroup 7 8 12 0x13d45a8422eb39693d24f41989bc5495ac912b1118e294bd5988d11a36a5a4b6164ed4b0fa4948b51378a93da95762cd1509d4fcf71161ae425a98c2e3e153574448ac2cff89b2c4a8a55d88d1352b6ff52d2aab14a56d52bb11a27552c38788b2fc11a8b51d42c317e2544e52b6d5c89f1722e52aa592ace2e11a18e15a5b8b9fcaeab6549258ba2d4abb06f56d4ab30bf2a50a1671d4eb0e26d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c13 : Batch (0x2000000000000000020000001019000000000000000000000000000, 0x2004876406100000000000000000000000000) :=
  ⟨verifyGroup 9 9 17 0x24ac51aa98afc4958a16a588955eafc4792da094b09f4152b15ceb32525f93b778c5061afd8b2917e186eb6285fa3f315ec666a4645e87ca6919c091fab8cbae9cc2774d39877d34534e77b9386281a4f627ce6eb5ea9eae850296ba9b8994d1112194dbdc9dd67f2aa44eda4bcd7a68bd35d132869abbebabb276a689ad0c2c4c58c8c56bd36d257cc71315db5c88ae477b545369e50ecec5ae9314ec9a935a18a72fd7a35c14ebf6a93b62c669b6922e315ae26ac58c8aaad73b89d770e8b0ef5397e2fcd76188b29d97638a8d708f11e8150ad4c528635ea628630ec7153c8c5286455ae4be26a5458c50bb55bbc2a56a62b5c27d72cba69b44de5222753a89299c89f11352cbc5a8ef13677a854b291965466711ae8c3187330d7618cb99c4446453b2ec72fa69f4658cb758ab252ef44d4aad92c3c25a9f0d51372141aec4a94d4b51aeb6286597ac517632c62d06632d89827cad242a76584dcb426e5aa55db15aeff09b1372113626d7f2d6289526c5697a0956aab44ce8ebd55a0c4096a2457ac315acb11230c2757a83a6831ca69b0bb51d3f3127655e9a7b1ee08db8ae430e9a9f90a265a30c73dac4a88b255422553f478ab16322fc2b28b9fb54639864e66255c31d36abdc5679fb145fa631d1551cf579d8aaace61a2c63a6e7f15898c91aabf14ac715a13e57c558acb04fc849fc4d8a08937ab49fad63a1373f2f4555424843e9bd72a505d508238c729a2c89a0d4a4fb162abb11e45463c84abbdce6192f741aaddf0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c14 : Batch (0x2000000000000000020000024019000000000000000000000000000, 0x2004011406100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x10f2731920ea921e464448f74aa2e9aab1fa1571941d16b31360ff4fa6d5a20e3dd3f8ca7d5e0f74fc643fe0f215392141c4e8f625ef74fc6566c5119479160ad398f29b5382c68f19273075988b15f90c648c89f4e53790c0d56465030a79089b878224f237b06b38ca7e5e0a76ac7c4f8b129a958fdac588952acb159d1de629c2ba7952853c65e76521e41c7d909074655e2a6a52430f07b58c654e952a6484ab25a4852ad78d8a78786be0ca7157478ca7dfec106b549274f89f26254e42ff8784fcd44fbfe32bb05f948a7172b32d6afcec29d1b299082ce07290f794c944d84e54a8b16259a6e5321838951514dcbd2d0c14a9ff311514da7622dff218789b20659db49ac947fa5240c57acecea70536d6b3949452c66af7266979335392f167297bd1e32cf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c15 : Batch (0x2000000000000000020008004019000000000000000000000000000, 0x2004031406100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x10aa513611642b1d76cf1728981ed2a8f085a8a2d62c313622c23d8eb96185cb0c33d870115a61cc6b22749689b2ed42cf89a0c0954d89f60ae423d424eac5860b94a9b5311aa50c6ae653b1919644d8f2d679e4af8b977850c0441d4c275062869d106a142d7d8e172a509d639727b18753196142c761b3c33d3761d9c678c70c767b0e0233c30ea35f98d652a57c56b049895acf153b192d4c5331f2a630c538a12bd3463b0431d86cfafd443f6f24b6b23555331d821224652a7b2159f3358aac9088d58a6e35423d5f639cc63873c5e0c2ac73ab8b5b0a53eba33edb512ba5ceb315a1c8576304cf16ed5062d5d4e5ba6c33d722ff31638a714d8ad656222a5990aae0629c3058e9b0ef4d8299629b50ade273b05898d1e56431ac53e28636d74354c6263430854f996a539ac576116cf06ba3d6a20c8b22a8f5ca545d9163051547ac587170b93054e5b8c12deca18aa7062a0d4f512633318e484b714e7960951183391724ed53bfb1d9f134d94b53423d4e242a6acea76798b26c589354c53350a9d8f035592d14f21121535722436556a54b12a2a18adce531b3a422ca5466b0358aac2e840d4ac5538254caa513642b05560714eaa3355887ec4ca656cadae431e06ab369e456e824d4ab3ca42836589d86bd6ea7212ce29e429f142a88a5a991327962a9055a0e9a32d622344e6a6839089aa2c9691a1069b67ce422ca8ab6a152bf626c75dbfc5b8ff5382627962a9c2dd8e2dc796088d24ac767c4d362074d29a27eaeb10cf31d364553eb90fa2ba7d58863a958aa714a588cf4d83f95a954f88ac4d4e8d6584de2ab909d4dad46593e8d13627c3da6d725ab3d872f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c16 : Batch (0x2000000000000000020000004019000040000000000000000000000, 0x200c031406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x27de641c8b901a2a6566c501fc9e25917a29bd3e167538993b476062062555b217fb048b9fe494b389aec8b88f242b38991d4cc99d1e0e20290d14428afc4ca32981b0c22ec311b9ccbc67bde02304305634d1458dd1d1d0c5a2cec33def2981833d676b46c1775722b559da832989862853a7d827b06d14e8d2069f6287d20637ac44aa069f60a6c11e6d2769f6094367aacbb7fc643cd1b28e67bde022cc54a2ec30b79d8b31768f4f5418bd4d1b89846c9cc4d76a91762ee2e30447aec47aae369f7fcb44791a1331d2a60955ca0c25a3def17679175d88ec6c1fe371761917838619671d0f70b9254f52da9c5c5493919f3d59ca626514a3c840fe4651ec3a3c6c98a3646d215bcbc5a498ade371d09b5b98650ca3d9c25eb37bdeca394d36e159e2d2c313fc0913c2b3d732981830483539ec6085bb14538b736b06069b03d91e6d609434859eab2362a73989aedff4b05bc845bc4d820b73688a94e5bc0d3ec513e8992113f1914a2153ea71213e962b781b05361fe464409413feab2181b04cf55897a2f1508ba852a255362a56f131156ba8e13690b05e60b74dc565f032524f440963292431da3c1d8737 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c17 : Batch (0x2000000000000000020000004019000002000000000000000000000, 0x200c031406100040000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x4e451de7931e71d13d27a3554b4d476031b11b809471833b81c547e852d4414ac1a8d1c7bd35fe14db995d5b452b1ea29e9e4f780cb415da59e4ef3dc618bb779ef1f809350546cf6ba6ca53126a3dc9e8c72c974b706ab06d735a88b5d1c5cbdeba3cc8fd0d4da5c74295160a56aa2d7200ed76d67914e22d0aa183dcf2d59ee4d832181d0431d351deb92369d0b3a38b2986f39a8c7536ce95116f7808b70c74a9634d14ba6822cbab148583470a2d35627bca4b18c7a68a2dad4d16ba2e0d620c1b2ab6433b16751d6233def1d14d4cc534af456a88522c45ac651e369513a53537ae8d52ae60a16d279a58cf7bcd60631c136c17b9b4608c12c59e14ec14f841d0ca193c50ac58e9d1ee4851615b909b53ead1722ecc71ef4d448bb14b948b97bc0d9e8d14e2851a4859618e2e5ef0367a55ff19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c18 : Batch (0x2000000000000000020000004019000000100000000000000000000, 0x200c031406100042000000000000000000000) :=
  ⟨verifyGroup 9 10 15 0x60c9eda42e6b6d2cf22ec45acd63510b12a2b8cc6d60f2837984f9cc38bce36ff2362374b3cc0467bdc2dcb1638c32725fcb9951c1c9d8ecf9a845b1c63b3c448c74d8c737ade76116224a8a2c835d93f4db1dfe296c72b7531537eab7410fd31d7627753599832ff53ad8a5c959f518bc4c3d99e007d16b363bcd17618c309f63835ce69af30c38b849daab379d2d2a1e7392ca2dca3a569b1b978b10d55c92f448c5106c798bcdfe1016186acd59eb307b4eae431d1e4d56653830d1eb929a2e4c379acece952d228f69576e61e42dcf685141aea76be2cc0c347a56be472baab8ff4a9bece13b5f095afacc23d3a45b3e96b1818aea7c2dd8a9b1291730167acdee1768b176ef09b5bb1c618d506d35b1d6e22f4b9a89c92d0c32fc5e96831762ddab5fadaccb692dad8506b7399784dd052f7fcfc9c9659da531525a4bd2d9c89aacd2d26a83a78c72445dce69656d2f9fb3e2719119ad889b154a46c5b8c5226322c4b78ac0c6789d4b43b84bc668135add8f134d82bc9b97c6c8a84fabc57a3e7b1723225e858ac0c4549cb3c67ac51e2dc9d102214814b4d61d56ec72a537130961373d94c1d8737 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c19 : Batch (0x2000000000000000020000004019000000000000000000000000000, 0x200c031406100042100000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x2067b0c580abc29c9627c26d179537ae4618a714f5f198af196a72d87b0c580abc33cb629c8b22ae5021864fd41979ef0119609561a3d630308b4d8cf5889b56c4cdf6b0c50f2cb13a3155ec380861a2a1759eb919ead18e26d864a59eb181d1c31d725d8bb1730314e255734d3d8a72ec18af3c4921aa8b917639ab6db5b13e15ef35c95b4d4484aae49da73131170367bfc29d7225a8bb0d3a1575994ecf8189d0b94eb3dfe186b32b4938c313ac779ae431de7030af568c75cbfd2a0b7b6b043055b471e626c81a9c5cbce8eff9084fb3c5b9829b16e2e59e33d2981acdee354b914118f375ca6c2ce3a122b362899c7582a708f52cda176cf4688b26c2ea456ead061a2c26b3961a3d7255cf311a8b53881272cf2964d672c359a762683 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c20 : Batch (0x2000000000000000020000140019000800000000000000000000000, 0x2004015406100000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0xa11428d0de2be2abb0b74c94283b0c22a6f21eab5084da8443d5628626d54cb1c13426cd4da22445d35459754216e751eeab2859a09122aac48956b756acc1ee624891231cea2ac5b6825d2c24fe82659286d1d42ed1e992dd5a044c9e172d0c383c74754692732c19d565d9170e755aecfba998c2de8a98842e6265a0845d16bbc8a0c9ac4d0aa90ab50850c2d2f9891345e7a5148f94585cc489a2f3d37849682ab23e39bec41e8241dcec3a387ddc430ec24c4dab91323c92743e63410b34c88f95c15e625d1091e4e6b35590f0771d62f4503ba464f5361a866a13f9e931a689fcf498d34062633d6a90f8ab345351a9aaa49e855935913c93d1874d46ae62295 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c21 : Batch (0x2000000000000000020000140019000000000000000000000000000, 0x2004015406100800000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xc944cf31024f83526e8e9414abcd8eab0f364abc2ae066a881a7592b70c9226a563873a268554aec2ad6e3cc1cd4a9b08952a2c7993645c8ba3d16af2dc1b53eab648e72a576ad131a3a060ab54b361e15f170a555d2c478f222c5da3ea71364b2c22b03428f796898865b3b0d1321645986ab25e14d9c94d8ab0d2a8d08b55822c954f92f5ba6d8e65831c639ed2a9b0d5458fe9f26a9d619e61e29c23d2aab1e6af04768f318183ca7c8379b1c528a529d1a45cd6bb0fe5589b83b0dce1353dd2a44516ab14a4faedf6b90cd9d86acee22a088ed3426d9a5111d6689ac75aa7911163cb415256b363b417991f475ee2ecae8a592a3e26eab0d54a853d2d4a7988b35f623e9d1354452ab912f358a89727906f1fd6e6a02ba4f353ca744eae52ac3047cd41bdaa374e9170f71f52845c5c9ac4488a3f674a84a9bc22e9d359454123aad9518f9e65ec70895054a264ad47cd6bb73acc324c755855b2445556c7798c72266b5d8ab22692a8a6b22ebb13e2955ecd56810b5595d4a95085a7d5e216a910a9f55b244faedf644ce714abb0459ccde1bd5619c2062e4d52d8fd153a6ab0c13b55c7df622a45e728122a41e768b956535e6a59bb3426b13969651365b9fc9507f8b8b7978cc899133cb566e27ef306728a7797c7c45c5dcec7598a0aec42e5b5302ce272da99e414b27858ab87b359644d0f14a2365e25e8d35aec39cd60da5d116839953a11f5308f4eb9d2ac3226a290f4a88f40829b0d3e2156e23c819358b9e622d0b8980ac942ccaf35979e422d669552b1c5b956167174dd5e13561837b0d2b0f45b5572a1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c22 : Batch (0x2000000000000000020000060019000000000000000000000000000, 0x2004115406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xad10f81a9c92a224ee0e12784852a064aa109952ab52aaf222294508a59ec9d117985044ad564e2a73592c2429e7b1155acc4492550907548852a44fa9c9ea855647c2bc73a6e0ea91074489ac25ee9f56b2425e79335664454522243d9ad553883855c3c55c45aaa707925e9d8facd2a2ac83a541ce8383a9c978f74a894b9e0eb3929070a08af94c1e4a29e1e8b14147e0e3ce12b306f9f8f72627314a67428f70ae92c2d0f45aad5abd16685853c44d6494ab1430f14a56c2d62bb14e22c54d168f2355608998c4507548e714e9b21e424a9cc622ab4a8e708998aac445ce2c53644488cc55695399092da2a6631159afc889113dd5222298a5487a228b10f444ce7baa55622c139b399d2b1f5984a61e1e6228b1e68324a20e5220e0e4be22af26a0d74d8890f21e2365367589297baac4960e23c3ca9e22b35e857c2c8882bc448592f88af55e277074453e8b21611355888449cdeeab6b85997485ac576263111319aa0e4c62222c4c557115e9cd7eb9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c23 : Batch (0x2000000000000000020000040019800000000000000000000000000, 0x2004135406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x116a0a16a53dc2ccb75d85ca2c3fadd3a4fd1a2ecb30f3599270fe859bd76c752c4c136a559844d2a5b5c85cbfc478b97fa3445d4a2bcb34aa7d97371fe4e454a557211a73046aed16c316e61815d768b0bb45b0d8e32d3b2d73581c4c23463a2d7208d45ae5869550853af49896e1fea523d96b903da856e4c49516e9d5cb0cf30f125222c70a988ae5e609159c24b97b84fcf793c24929ef0ba091117a7f9119e9e423e4a08d99c2d72f7969853fc619fe2b6ff0de18f711ff4339c2c98b0ece9587aac578ab4f91516e548943a8664110754879abd1a3ccab52cf54242c152b714aa745c4c22e27551961968b89cf55a10940a84ab2a45594ebd136ad15a44d42a592b241bd421cd8e07592a8445c448990f5c85f1568908b1165f24ae6ab31548a1172c727a15711aaaa51a264ab1560a945c5d6eb356898a1456acc2a6b98780aeb94284697d16c385aad7a22e5eacc1be16ab1139a90b4d6c20de1bcaf0b5589aa628b06f21aa454e2251e16ab5cb0d2abf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c24 : Batch (0x2000000000000000020000040019000000000000000000000000000, 0x2004135406900000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x10c379538baec4d46f1f93badacc166c79dcfc6184f462adaed4b51176858bb42c6aceee3311024bc1beab5163cdcaa925a88aacec57c7ba8cd6630f1172e5522166f63864a1485a54c74d84793225b3d11e5e830a646f3537c5c4d8a16aadd661315e95558a541ed2aa12b753045a55664d445cc542d52220a193a549a8834ccf6a998ae586bf02ac9544afc2fe622acbf63cb61605c6db51adcb62e2ab0b085b1e63298782c572ff2346189b06f4f62e8b31d4a30c7fa966209acc6a2ff87842bfe6ea102842cae52ac398afc968a756a2ac98989bc5c2fcc90ab63887a5506a5858b330e2f5b19229f0f94c564acb0e75e889b25363355e15e43d8e9b1424753a4da1ec35c83fb1c4251766a7c5791f2e4a0a558628295262b15eb9d6620c898aeff10251d418b8b97fa7c45a770f15e1529b30e26c965898a548d13173acc8e88322e62c328a24ea0c2e622ccb909b6acc63a1530b4de526f09faa616106ad65986c919a4a857c5d962f422d425caa458a828b9ce9561d1d7f07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c25 : Batch (0x2000000000000000020040002019000000000000000000000000000, 0x2004055406100000000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0x11317a94b5c2ac84af5ae255138dd7c6394731d137788f13b50c4dae19aa1156d7063d6542c5848c51128d85ea24f2d78885b8af50b34a393d8998e1478dad4459478da859ab308da053e15f4d508c789b16032d19aaaa2616ac914708f9e9e545618a125aa563acc9a945ac881a9c469ac9ac765e166c789b1602e7182908a75e88b057a3aaca28d5a3c85de277550a746d358a1f4a3935bca543eb5c4d6ba25a556af3b898aecd65ec58485598eef15694884aac4f957615eb5c2e49b8989b117570afae9be5ec5858af0bac714d46a26b912f25eb361992b526a22c22d1aafa685766b4f8993b97b160319 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c26 : Batch (0x2000000000000000020040000819000000000000000000000000000, 0x2004057406100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x65c442fd971725a4b5424dc4bd4ebb2325daad7a27ab709f509622857ecb668b726b2d0a129d6e55450a6576bf62c245b897add9a026c3f534089b31add7e13ea5232af2fd9643c87a9497a1e2de5ab55d84aa945dad42d5773516b1d55c041372f5b85cb2c97add4229ed51ac9e890c46ab475585e99ab71ae53c8fd1d57358c85554d2675f94ade1f031364fe2615e55d1d0616a9b0a15d85db1e7f132b68b88310759a3afe5a29f330abc0e42156b54b6b3390bf509215293e31d5743878aba5ed70bd6bdac4f89b5f85f983453544fb364297d1e330b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c27 : Batch (0x2000000000000000020040000019000000000000000000000000000, 0x2004057c06100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xc3a3d7a609295acc426cfa33d473c86ab3c8eaf516444566af3b60cf44ee422dd9a11eb508b4c937908acced2ab30e63d89f458234934701da94e640ced36a78392f57cafcec22d8357272132b360d54272ccacdaa9bd3e26c513e324bb9e9aa09581b242faacbb5a831d1607b2ea2cb79ea848b93b89841ec657b3cb4aee7a18f1396a94205322bd2a44c9ec1d1e1aa354f21c5029911f55a5420f3d3c91396a3d9e1331f5dad5662342ad66a111e54d4222e2be7ac34a88f07b4a89547b0c3d84d47917aea6566b55f88bacc23d664d60759135b082668ab38395926f53307458bafc46848cd63b2f26a4e49cd3c9ad4c476764eebb994595314ac796c4d8b0108bcb457b259646461c7c13d97cdd6f1345d8a27a5ea2c878afca473cf539898b726ca2b9c29dcf35066a9d6f3b8cb146790f8fa32cb81822daa65c3c166c54c93e2f44593759a86520955fad50f88b0c2a65a6133d9bc5c478162a745cc49484eee68157c957a26488a5456453c452acd0815392abd5f8509595795359a3c4f6be8b1aa9c92532422d6623d5e67accec53857a6c2732145a9d1a29c5fb0d9a11aa75eca4516aa0b4d1f63559494798c758ae78389784d9fc4aa2e1eb921e24ee759aec87b2c57b242268113e836790f047a7c953d92d4d506cf09ea3c87c452f4fb0d7244cc314211ee746cf57e102e70af47afc4b53e11e4d4c81e53537cf52ac359ad42dc4dcd65e11b45a6423d0225abf4cb0ca289b1458ea64a9c4c5163b2f4095313b4cafd1ee75994549461cd42bd2f61d352ac50a3c6e5a878b329c64a7e3a2dc2cd1ea2a7e7621e1669b9b8b3cca042857e4dd669597b3602eb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c28 : Batch (0x2000000000000000020400008019000000000000000000000000000, 0x2044055406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x192d718a1cf5741adc0f745648c573a9ca28ef15f634185c9415fbbc3e91a4fc666605aa657e67aa4a78bf5ad6eef898e74d442d6a62b5c98873a68d53144fc056a14562c044648b62cc5ceb781a6c18aa73d89b1ae84abd8213e27d5e5bb150613a4fb145b881a7d829b101538ca35d139a9ed6a22631662a704dae62680addcef309888344bbc44b5c6bb261626c6aae45ec66063246aae45faa449ea6ef19af315a67856b54cf5b8b511646e96ad648b599ed55cc0e02ab0a2ae6322824d696f36b853a2c51e6e5bb1416923d5b458c85bc658abf8485aae45388b99c90b9d3213ae75bb144c8bd738ad264928a9d06366527e815bafe261074733cbf83854b9c20c8a3faac1793249d1e24a8f9aad41cd6e135489155639cad5aafc5744095ab54f84d89b1bafd6e167aeacb470dab18d426e8eb555b340975d5a941515ce334408514893ae708f9fa6a1c45c67eb4c9d02b54f83cee74509b4888b4cafc102912768ae75bb1602b3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c29 : Batch (0x2000000000000000020400002019000000000000000000000000000, 0x204405d406100000000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0x26daec114e6b89f60af480a5e89b144e857a7422d6ea76289b10159a76268310331daa2124266f3d5e8458ad9fa164f49e9e622bd6b85c94b26cf2d50d559b3602ab0a78c9de13a9fca44d57341133ab963196b91902cd0489c65836b85899d2ca5c6ca6862b041fdae44d8ab3b281f67f219ecde2218aa718630e262059b6b2a3112d611e4d93eb3628ab1ec47d3747acd9b3f0714e86b4f94b4782b53eb36694b1134cacd8aeb80ad4858c740c8f8598b34eb1d1b89c458a11e75accc71274e840cfc53a1440abd72d51722be7e758b8d446acd44c93581cbc52e6f1359b1602e7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c30 : Batch (0x2000000000000000020400000819000000000000000000000000000, 0x204405f406100000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0xda8b56aac29d7e045adcbac914ebf56831c5c4c845cbd3ab702454e735bafd8aeb16e2b5925f8ab3343365a7b19b31658bf17ec525a17f174fcdab55d814ebb5a8c92d59a9f09b4bd0a13f454085ab3466ab4c56485aa6c629474f666735faddd7012362ddd648446e9b3d5585bc043ad6e53463b36035f16a09d53a2c4ebad8a2dd5b556482f5134729aab11fa689fcce26b78cc0c15b038c85ce5b475f89f2fc62c44f64054114d6ac64316d62435719b019694d30b458ca24639ee7e31c9f89fdad924fd13b4ccc5968eb191722347a9cb44ced66495d96c86630b0834d94e46c9fc2d7e314bf15e85a6c2652156b2d9307 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c31 : Batch (0x2000000000000000020400000019000000000000000000000000000, 0x204405fc06100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xb547a741d5869b0cf5a9aab309d539120a7b5d444d8f75714ec127a4e8a8cf453ccf973589d4a54eb389b142f423652c519228b4b2535562a6d4e26c5e936b96194513f110d5a8a6209b94da5519e9e44c94755cc360844916c5a8c8494888cf5ab1359c1c31ed6858c518e9b19e1ad8a5aace2642c18a31716c74c90b4fcc666544a8d8c569690996a825a3e96792d6b4afd671742e4e13ac30815994b4f4d7450ab67ab49f94b22cc3838991512d25da2cbc4e94b63c4d66c50c52dd5a2ac2dd36855c8544f29915a3153633d328b0819f88f67ad48c98e1e56e9d59b56070122e32c14ebf5eb163e232ad25264898abee705b9373d73cbe2639c8fd34136b55b91373d5e32c5818810bda59f4ad09961b142f58a08b62acd3211a22e8a66a2552bf092d44a8d0cb2d158a27e2215e2425a6530353b149e8af88bc8b533d9f84faf422d3222d4ec590acc2b55220566106a9468a9618ad15aa929d7abfa3b9c17a8317ac55784fab59615aa95fb260e274c908db0cb754afc6496e39d1617eb75984d91a5bb249a91f08d47afe8ae75488d90397b2420c4dadd92cd4fab45b99a5141e473a053a1e445afd32c3226237475fadd66c52ba4bec6264a74089b1768f07d6788d2aa9c4691e20d5a23c4da64cabf548428e34512f6488f0b720cc28566ab53e07762a0427a714453a1e4a2a5e770ce97b1532c311b3c87d5d8812b59a9f59ad602eb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c32 : Batch (0x2000000000000000420000100019400000000000000000000000000, 0x2444055406100000000000000000000000000) :=
  ⟨verifyGroup 7 8 12 0x1030ab4ec3c428ab4a83154e954ec64314c77983cb9d764e49ce1c3cc3e9aa5062a9f1a5691330e7a31c4e95709ad89cc669a2334711f39c9c93ce4315028983d98a9d13a1ed2a1735f478be4f5b7393d1729511f93afc4e9398cd35f6b31135f88bd44506e25ae2688d764e2ed4d0bf7d8bf5dd761f310ad5d847ad481cf427cee46506ad7390322cbb206b521244519459035aacdf645deecf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c33 : Batch (0x2000000000000000020000100019400000000000000000000000000, 0x402444055406100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x4ac7c7fc6c45d9b692363356a19b3b25f1b7d9ceb3216b491f7d8296fb97c6eca23ee71738dbeeb2cf117ae96d1418bd755a23642ee2fb0bf8b885166958dd059b3113b4bdf63fc1676da3bee368bc245873a1fe3ecff4ab368e11695b28a596166a5683191115c82ad668f0f75ca056a109567326d13e18ab3216aca852a45def5d3e9594e43dc5ca554b8d045aad7e3dd6b5d568ef0b55692722e22e8f1b42566f317e07923c8b2bcec26e36f31094591b09b3caceaba3cfc8491ba388f5ab3d66fb66c943ee363fc7dd761e1e6f71fe2c76597c6c7fd76823cc61eceb1834763c2dceb24ec5c96695d384ea545cbdf16fb13a4dd562cdf67f84ebcc599eefb97c6c2970e186a18d90b172fb3fd2b0f9c846d562cd02950af4a966a52165ce37a51567990f1671b7da844bd4b419292f28f0b0c5a39398584e502b397bec5154b4a80d34559a5672514b6cbe36f31725d8fb18ef38d8fb3ce72ff8cd347383dbcd6623439d669f8b90308d0fb9fa3e06b58885bb9c275ceb30a3acd862b28b668fb7fc6c0b5afc0f1b1113e14ae713a9f44830d3f334184cc6d17171ce5645b88993d0493bcd661ee7fa64598ef9badc2edce1e56a9f8b844a741f7033cad6235d2295f4e54516b3fe374d16688846ad459a962e142ff14b178d953107a5c5e8b710e7508f359839d669f1ee2cde6a18b846ae6235d2c8ab22222dce27cab222fb66acc2cc8d2ad5eb90ab59b0c45dee22dce267117dafd2b3d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c34 : Batch (0x2000000000000040020000100019040000000000000000000000000, 0x2444055406500000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0xb716ab38dcbc27c408a0c951f4b5a97f170b78c92f14a2be324b5194fc2d3622ca907b85abca52329f65bbc2dd418ca0e137371371f97bac2831f5992714196c7c9e846a6c59a3e8e494a9a0c6c1254fa043889f2da3d67175a85ba6c5289b1364ed056e25556ad64bcc96865ce62e1c4cb15665ce4548759ed8a15cab65cb63629c44b2c15a834fbae32ff15e2ad662bdfe173aca5467859b3def394c65e5844bedb311419d9673ce5e2cc30b7340a56b3398f94133c2bc539ee82ff8c8b3a4a2bc50aae4ea92722bc2b506ab93a5616fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c35 : Batch (0x2000000000000000020000100019040000000000000000000000000, 0x40002444055406500000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x3ecff29a2b48d9eeaba9986c91fe2768f3fe2632408b8164cbc1155a2b55eff8d8af1f6b311b75afe23650ad8d88bab456a2f4164909302ab236af222b3145f61e6b3167391920459b593818dab4538af08ab34ac46ca1845786d1fe618dbec88ad3372964468e650f75981424532ab592222ab222b37dd4c12a6107fa855e6d2128d9955b41c2a944bcffb28368b33cd868211eb38b92f0718bd2c56d0456d4430e2e2b73797ce63608d54bac1814f9ec41bfdd611aa90c93da55f6a71074f9130fb37798a50f6951569b7dace22b508b1664f9155a16e88c6d3b19e3bd929b1fe9f0619957e8d54888aa487a222a7911ff831969f54da44f623710f231cca445020c76599553650c21de653c857b2c3ec41c46a6b32c94d0a17fe54558792ad671140863b2c55acd538552885da48dab48dd84b08f33fc20d5b71228419d48d54d041e6791367159c44236820b3a8dc622a98ad7fe548da162dc3eab53e4ed1b1361e69f3ec456611e8111a46c79c451e571fe1fc3ea3c8d79d7c5288f59a0d53655a857a843cc85bed5ea513ab70a55bb1c5096e2dd6a2b48d95aa152a7c3ee761114fad5e6b362cb4504bf2132f598a527c2b51283856c3d4acb7785791b44566cf02055e9525e88a36b367a949792f528af1eeb3679ec2ce5a26f4da99111792a76559c267625616ab7d83fde45fccc2cd4b2d13da9a3c7d9378ca0f3b0a6e061f2f758a52cc64d1c075d2e4eb559c448582965b1159aac5b98a222ab59b1c2975b848b516a2964fa776196ace233709bd6eb206d55b2ab30c608b59aacae1668b1568f34d968e1799ba8451d66c314b4b6c22cea365a6850ce42b6a230ebdcfc7ea927295a0c6de725 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c36 : Batch (0x2000000000000000020000100019004000000000000000000000000, 0x2444055406540000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x6d6e63a8431d435d1d650887a9d4a22ca5116a764a54799197b90f4a88d8b9c6eb2a1c0884bcceb1d75927e3ed3f564de11940acdee9fae9b45aab24084fd738d25ec08b32971a95a689b13e45d6af711759845d67474f884a9d9295ae9f456566528f716664a3ebaad087a9542284989134c5ce15e9575b0c73a620b54aacdee9f065976a587875a3c4fd75922769f8cd34da11341ccc539670923f39166505ee39d4b8bd14849ee4e48ca7dce16699989193251375d748b9394a840b9ea62d49c911a9acd3e27cb31d61cc7bc5d5359ad5322449952e34222af11f3da9d920a74a88359a7c9c94575b0e334d4e847bac6f1de08f5abcd669922e4588cacdee9f166117132088b26422d76a12ea955b3511b798f75b8992d2136bb44cf2a56389d92779abd3e46ce71cea513247c73d9d3ac309d13761ad5e606fc2d6c16c6fad9e48895fa0ab66b73c4c2743d8814791b4fad5e606d52a6a9d0812753f192ce9ac4dcef71363dc8fb0c44502e74cafd672d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c37 : Batch (0x2000000000000000020000100019000000000000000000000000000, 0x2444055406544000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2e54a1d6b735aec418952ec4aacdf6106952ec55acdce232fb2dcac88caae6a97acdeecf084bac0eb54d4542117aea7ca922cf4d626c4fa9c02d34a250aab4ab24659d632cde1cc244e6b35b90b1426d13b4fd1295116425353dc45b9d221ee5d13b1ef358ca452ab355afc2049b4f8a5a8e39e2eb3618a38a3ae69717071222ab5987f1748b964218b2395ca559e3ad7e6353911b54a724ec30d669b1ee83a369fb0d94a8d644d91143d3e1ceb330c678c336d952a28f177bd74fa21446e86f72fc2ae6b8d08bb3dee156cf0e2c94ad755a1ef170a5678ad64a7c8391b20f813f90730d1b3ea6c585459d8c38da220da9f2962e8f11146f0a594ab11b75956630a867a7d11192236552366d61d9472236c313388a367b236ab2ea567a1e44d506cf1ee2168367ab40c68f55888bacf7418e70ff8888fa59e57624f1161ae46787f8dabb11a3fd1ecf5691330c7f812712126ca8d1f63dd568f36b3d7226c7d88f73cc57ea9075c4407db8c467a794d91105ba6e225c696795d8b75fbbc889f63ed1f7391116388d2c2053247cb5abf1347b9c58626f767893c448f8c190e26e708c91bc2d2cf24d49ad7626f36186d2044453226447935cec35face5ab5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c38 : Batch (0x2000000000000000024100000019000000000000000000000000000, 0x2444155406100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x46d1325e6ad9452d76a394551cb2a8aa3e4c51d074d85bbc3145e98b4d4494718b332272d888ef17a18747598a5cbdd6c584bcc5faba9784fb15e61354ab9c4d44ad05ce23c9aa545ca862eb3053af462d6d66f389859556bd0bd2fd8a4b4a2a3e9a18a6ba7c5faad834785bdc4a497d96964a4cf4feaa3dd29a693b4e479c6d33145a0857ab59f0b099d157b296494d2674b2673f888212cf7bd9c33e1e5053b73d7ca5cbe6a20c4b6ca6d2eca58b166a2c2bb27a18b52369567896d955f0e7a295d9693b93e0c29c8da557af359e1442e8a516364eca2e465a5940bd47ad566f393d3426e525355f13b96a4f5507ba7cab304da27c66e057b6159cfe8efb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c39 : Batch (0x2000000000000000060100000019000000000000000000000000000, 0x6444155406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x1439513e42cfb196ffb89d4b4a9b4513e186714e831c7dacc8a795089d19e17e732cab4aa84e94385b083ed67471137bd6ee255478b11f6678b3b4d1c44def5b45cd42e46b947cad54ca17e811021ed5eb91024c5ae6511a1240e6ff5d9f4ca0fb45abc7dacc5887dbfcdebb3aab51e2c4c12bc41acc2b93513b9f9d55eb915aef079458c13ccc34687522e6ad74f8418585ce2932db4049469d46195e654783d9e512d71664d47bd35f63fc5791159beebab94eaf430dae1f69f598f31e71b778c32cc5d86b5b45d9f572304a177a7d022e4ab0f77dacc3ea169b0ff3ed9e61a84559d6242c126a4d68acf7da7d062e420ddeab182445e6306169b19e0d4eb156c1276cf5c83caaceb778b91fec16ba7d1a1ae26b4b4fe26f7046aac3d879bdcda9f6bbfc5592751cb11729abdd3e4ec5593f4728ef759bec4f9137b9e630616ef47ad44d97e15e1ecbf31d3611b2155c2dde116bf1762e4bf55a3c9d19e51cc1a8e8f58a7c2fdce93820dcf358f84ec4458ae4a69699a94b88e0c5693a60bce8eb30ab5fbbdf6d50de0bb5e9bd124699a3cc7fbac799d68b1e6c7508831725ba2c5b83d924f757af42dde6c709ac4c5c6cb11799f6226e72ddeeb34e87bc2c1ed722ed6ec70f33d8f71eee75b91161acd3627f0b3fc51d5ecd0b75994d7f8a6a8e28b5779abe1615f0b7dbdd3ec5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c40 : Batch (0x2000000000000000420100000019000000000000000000000000000, 0x46444155406100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xfb1f69b0fb3ca7c59822d7efb588ff0fb55a2c878f33b98572951425892929d661e6ab0ab81b05de9d17206d45bed7e2e53e13a274e68f0559c5721cefb5fa2d62ad2723ec7dbcd6640c79d6ef213afb236a3bfe9a3cc7fd6c4e54f130a77d9ff4d3d82bdd68b0e753c0c29d3a9564881bccaf28425484884a0d16b379859c2481ae5d69d618fb20426885a688b4ebdcb488190675608b3206b9988819f747166f7a68ff3ec7d8cc7de050f0a787e347f88dbee8e7bd353a954fb144a51b7d88190379bbca29eefb4a91b40cf72067bbed8a4a4576caff29652df62b74b15fa5da4db1b1690f25fa3a2703988a2e7481d54419034799458ab44f8a73da5429d1623d6ad7608b90b58d8d78181e5aac584bcc11769628bf848a79de26f711b9789522c389b5ee2448da557e52d1b28f096a83c9ce9d46d722974742497bdd4efb59af429c2758aeb14753bbe062fc678bf59c4c2cd8b037b84f8b175b2dfe46c16761aa8aba6ce46797a17ae755d142c54e0af73a559f3315608dd15aa6714581a9d662cc1456673aac29d1659ac59f4714fa3a662ce721922bd9ee7a285ed85638dbddf6cd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c41 : Batch (0x2000000000000000020100000019000000000000000000000000000, 0x446444155406100000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x156bf133a38579ed36ef0eb252e762863c2ceb77c0c2557e2fd7a15ea716b39afd9251e760ab98d04a3d3616fb15ea384e8d229a9f57a2458bad962bc20ceb53a84b7083274a6abd129f62bfc424ff5e83fca765b389f1febd9097e1834dccc79c849d95675c0dde14753bfc9d94f51c2cd7229d8341b6d9c5864e426ce212b3a3afc7f8b32f682cd7d93b059a5606f314e33ab629d424181ed4e957587912a638eb53a342de0640d4590a0d3614e29d8e835dbfcbf026c63b05e7478584ea54c11562ad82c71422868a51e76b781bbc2824ef0f63878ff17b7fd0459cec79c7e4e2d73b2971b1fe52de727a38ff1fe17f7f9dc9d2942c2ff679d879cbc22d2a578d8ab3fc1728f59bce4f47b49272167fb342749e304c285834a9dfe3cc3cd672740e8e95a28b10b314ec54e8679b45994e6160a5414e33833acd3a9540c7d0b9cbee9ad5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c42 : Batch (0x2000000000000000020001000019004000000000000000000000000, 0x2544155406100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xbf8d841c2e3efb052e8f6914ba3c45f62fd8245c54e5f1314e3fe36fb75859c4c878444f6a7222b34a8325e76b89a74ad8fb59b36aa0a8cbdd614ac979c4c6595b6489f6091775bbca3848c454e46d4244415b2f8d8bf13f474de23695987fc6dd6fbbccd4978c39b875af5f62eceb186245debf16642d4a254d520d3efbaa8f32c23be533f16e2952aeb21620d6e0af9bbdd3ead09acdd3e03d9652aa70957dabd4acd5089513e4a83ca2cbb52d742ddd62bc7d1deebaeab4479077d87d94ea57981ad5e91255d6bd64c943ae2645cf324af74f875b2c7f8929bdd6af0e632d5ea54a88bacc53932ef0a125f1f6185ecbc2454eef5bbad7e3fc1e677d96534b24a3fc57bcd3b5f0ef579866d1e68d8ef898a71febb9f879c4c22d763cec2efada942bdde255ff0705bc5e2647c45a948f96e9d5e88f2952a14a14b5331c5c27522b777bad923ac88c0c5a54a5a57ab3057a362214f079290612a7f222835984acec9bc868a28e8d143350b34acbe364ec2ce5f1b083538834ac453a9f29651e7e928a716b19567379384fab4af1373cace36f308357841a354e0d6af2421e67b88a9d2a11b97a0e6b15e26e7e954fbfdf73d0c152852b1d767f8ff44dd630c4c879d853a7b1de7f8af3fc5d88b5ecf4f7b0a948989d5e8af13d31d844cadddeeb648eb16e469d69b1d65b91f3dd66995f875d747793e0c5336d0bb2ff8d5281e713b69b67e22eef75d643dd59378af32d4a3bd2547e7e22eef75d847b93b3cdde10ba1bbe1e1e6c789da54202babd4abd14a4ebbc66a4a20c4e925a599ab393bcc4ebfc859fe2763fe7f3d35859c9d257ba7df72d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c43 : Batch (0x2000000000000000020001000019000000000000000000000000000, 0x2544155406104000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x90aaca503fdf779758eb6485960cd43cd16124851928f53847bec48acc2151664b5d3e075e94f2fb02294727785ae8ace749dd774a27c7993e83969e5f6b307daad224bd4ebf448859e6d70bfb0a8aef0abb08b23ccefae8ef1d697a3630e6ebf20e27dd6fbd29e435d3e1e68b53877a9556c94ac94b085a64eef528ef9a81e653af49952bec44c57a654a3ccfb9aa84778ff3beaa2cc2fd1a326cb613894115f35237651f65283ecdaa15782b97efb55844778ef5fd85323fc8397e20ec89e566fb88a567a0b789afcf309b15ea179a0eef1539b93b4dde6276ab08f0ce8b2ae8ef39fa0e12f52826d032f25e4da2c4d66e2c667529fd42b367bee4acd060a56aa079a54a75e88133d761f451ce6aca55822aca389555815d2b5532a2c1ed2a2ac4a9568fa39e59afb5984ac4c558559cd2a2ad66fb5fb5490917779122ac7bbed4a3ec3be3f45b087f9df1712a294911227712a7fa09666a44c22d04778cf166837d83cc8959bec243719bbbd4b550ef938f389cd465966565412c6938c98b8ef1667fbee83851f63ece61ff793688b93e6dae82b966fb156c94ae554a3cc57bbc33e36fb9acf59a0bd2ed1a42d1f96bec83883c7c47d672d12a51e4f357dd55aa2ccc141c2cd56bf09f65a0eeb25a64bcc479354f90f8583991eab2bec913865a7c858b1949559aaaf26276bf2db2f9fa0e13ec925e4fd1dd6ef28e27b632bf3fc7a6a564606c60df93acb053f9d94719c2c7539b837a5a9bd093b839fc195629111252abd9e1d67311e2ce8b5e8b3cf59258c75a4f4715d64ace167bcd4ec73daccec0feb36789564cd53e05165a73c9d64cf8589ab3422ccd598d73f79bee4aad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c44 : Batch (0x2000000000000000020000000019004000000000000000000000000, 0x2545155406100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x51d3e9b2c6274a25aacc58d479bb0ca78a56695f4c44deaa116a78396426e83e0eaa679ec4c9e8af4b487887a949f96aee164d4c9172cb81bbc4f606325962d57632e0e0a764aec6a813b5153a567a2de5a9b89bfc03ed653e132c14aa6dae0959ccf62626a4d6724f63713a59593bc59986169c2d54636aa9d38c4e5a2f453bbc4c9365289ead27f9ed4e9518652861a256e26f3953c4d925455511b4acf42ce6a26eb3187359c9514f6360c1a749b35acc5984cacd3a2cd4ac796c4dcef3026d4e9f19225457b36d2a525ea584fd45293567217f6d8dace6a4dc29f654facc6b2fc166995fd841774b6085ce4cd62cd9a2657f6d9695126f6309f5ab03331372d6b210737326db210a54d96d1ad3f2d9291b0d54aa7c2bd1a15e8d4f86aa6e7e46c9c9aa9bc2b9c29ce615f3f738950f659a656af315e243534f89f83857cdc4a8a54fd34a99037385466753206e74dc1d1a26e4df0ac196db42cc4da9e7220e9b9995122c999035396646c99c1ea29573d8c2d6a746a4227e5b3b08d18d764dd3326e838f39f9ad3e2d446906af0f33da42a74abfe7afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c45 : Batch (0x2000000000000000020000000019400000000000000000000000000, 0x2545155406104000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x9b9eb9c2a51e29d362ddceff17a51ce7598819515cbac04f46aa43dabc908b52429f5cacdd61512559e2d572b381b9e7b0705ea7aa77582fe5aab8582433755cf606ef23640cb6b9c2cc75c3eaabd5c89b13e26c11a29b6a7dce0bd46aad7eb99682ca9c5a89d13623d7ab553d745389689d9b9e5660a72eaac24556bd5fa2440d66468c19c8b30c19ca07550b25f9828daea567a58c9b82e59f639ac3c14e830fa9b5a8b90b94187d4dad6a33311e27d0217f671377f159a3dcd1216d4faccbf5ccb64afb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c46 : Batch (0x2000000000000000020000000019000000000000000000000000000, 0x2545155406504000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x2ed3e5fbec85bbc6b9719888f03daa577137f8bf13e678a9151b8a7c1e5829b9089b5fd542ca9d27d9e5fd85f6b90ef558c31aef3152fb14a1e713549b57220459a945287b2e97ea93e8a53cc2acf28f1867d1e69487b478619b572a910a25b373ebbd360cf7d92135a041e6c3369e4304f310620d022428135985092609af5d147166c1a5e34f2fb36ae4102b94edf630c619cc25efb40ae4d612d9ea3c35d1eb93c9f53e0a3dfdf753174678d72f2fb5c8b33029f19eab109b427dd62273f79921192348cf55cddf73d10f61861cdde630479b25de20ecf156d72673717fb1d4df74d4ac9423d7e1568f2744f9d46ba944e8f33ed561562ade61e5f6d752cf5121f69d0a59e5f69f0fb2ad1a3ed3a651137f827d16797da957228f6902b9e6963ec5fd2e6630e073d1f63be7a156ef10af3226ff25e47d2f87beeaa44c5fbee5ab99a92909f61c8428f2d85bbc255de186b3cdc099c9ece799baac25b613db25aef31854a5372a32f879372f25ad649b89f1569564db4bca7e1d759a3d741566b972794fa17819989fd54999333284cd3f6da5d4c538ab4a8acd9c83db53f3790857acc0ee5c96d6b9e54a8b14a5ccbf55a3c23dae51c47b5c6b95eb93ca7e5afb92af4539e62ac9b24447922bd7d85115d28d942d4b37dcb426cb35a9e62cc40a6c5ea9df7253e9033ec819f76916a1cccf55853666737f8b2ce475957331335e96a63a982c6ab29a699b88da42aba9bed661664cc4c96d26c6ea6fb5f8ff65cf44cea227eb3479e61a47b26663156a72cc2b8acad567377dc952acd (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node62 : ClosedState 218 (0x2000000000000000020000000019000000000000000000000000000, 0x2004010406100000000000000000000000000) :=
  (branch 120 (branch 121 c7.sound (branch 125 c8.sound (branch 131 (branch 97 c9.sound c10.sound) (branch 122 c11.sound (branch 126 c12.sound c13.sound))))) (branch 122 (branch 125 c14.sound (branch 135 c15.sound (branch 90 c16.sound (branch 85 c17.sound (branch 80 c18.sound c19.sound))))) (branch 126 (branch 128 (branch 95 c20.sound c21.sound) (branch 125 c22.sound (branch 107 c23.sound c24.sound))) (branch 138 (branch 121 c25.sound (branch 119 c26.sound c27.sound)) (branch 142 (branch 123 c28.sound (branch 121 c29.sound (branch 119 c30.sound c31.sound))) (branch 128 (branch 106 (branch 154 c32.sound c33.sound) (branch 102 (branch 162 c34.sound c35.sound) (branch 98 c36.sound c37.sound))) (branch 140 (branch 146 c38.sound (branch 150 c39.sound (branch 154 c40.sound c41.sound))) (branch 132 (branch 98 c42.sound c43.sound) (branch 98 c44.sound (branch 106 c45.sound c46.sound))))))))))

set_option maxHeartbeats 18000000 in
private theorem node63 : ClosedState 218 (0x2000000000000000020000000019000000000000000000000000000, 0x2004010006100000000000000000000000000) :=
  (branch 118 (branch 122 c0.sound (branch 107 (branch 89 c1.sound (branch 97 c2.sound c3.sound)) (branch 119 c4.sound (branch 101 c5.sound c6.sound)))) node62)

set_option maxHeartbeats 1200000 in
private def c47 : Batch (0x2000000000000000020000000189000120000000000000000000000, 0x2004010016100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x9b0f74289d23d52cf136bb1863c8529b50a2d281b0d1e202c396ad44465a8e86b8b93d818950f612a7b2bd1e0e40c8ea441ef1d40a5c48a756e096a2f0193901246631104887540bde020a2935032d83c753e1bc9522e0da51b1a3c8091d4f9064aaec475069d52b1445e0e25cbc90725d2b2d908164528f3ec479134ec0e4a51440adc4e89f90c1e3abd1065e8a96790f11319f5f186a996c443ac760e0b56197b1304ee16272516e152ab61c4606ed042a3c40bb52908558847cec92ca57a2f0811ee7694aee1e2b7352ba27ea22a28fadcee2e15da589ad2ed3170a55dc1e3afd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c48 : Batch (0x2000000000000000020000000189002020000000000000000000000, 0x2004010016100100000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0xcf25ab522a96aa622a8b9b837d6d1e78b142a63a0a5b4c9c4f623155a91d62c5c359411ae3afd11db195f1371d2f7592be137291faa189537abeaf97358c526d3f22b7ba3890c74bd22a2a65aed67c1c5a9197e818b6333cf622444456b3632b35f949370c176b1c2d32faf85ecdee6670995e89b768bd24aed232fda09130c5af8c548d66522d4c588e0cd63b48adfc4f62b010f23b51e464e624462a5c8a919a8a3c961da446fe9522b013d95c5297a157377690e8f03 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c49 : Batch (0x2000000000000000020000000189000020000000000000000000000, 0x2004010016102100000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x45443e03111fa162fb8aa23350f74e8ad41c76bdd6210a4cab58e4044a49bc65daf7679152658b132863c69628b15898c57e89918a2ec774cbf60e264a2b14b4876b3c5bb16971313a405325158afd7bc747e9ee2c43d91e21576b51fa7bd6ce22bf070795aa7c76b3c3b55ac7045768c52b4ed34863c5507a9dfc87d6d2a3c45d98b11808c519e2dcc2a658a78c0433c564996293b01a2c1e3a19c8ea755325a23d298ea648ea0640532c712d515da3787b10ca5d7d1e266021d45151e5169eed7bb3e269b23a0ae8b13b2764b035b89911e49486390ae989178ea2c494f2475e29d7e8788ca7b00d448654ca0c3c4f64d9bc224204ce997b9dc12ca23f5e23f46d47456194219b42049667b1a3c8e93b20f1d1f61e2673d90347d1cae26b17202a2c75ee9122622efd1fb014793b1599d924ae2031d20647627217ba2c4049cc5dfa2268b9bc79928f720e4b20e20e6f80d163a9d6289ac547e8398bfbf4df3b78c3c9d89dc5480c74e622afd78c1d763dc40c0480a3c1bd022051d3c83496c2d935a99dc78876d44d25f428838975947483bb5163dc7bc753a9b10720e9d8eaa59ea5052cd62a45456bc64e19ef18e8adb14cf8984754ac52b693a3abd7e8cf25a5164abd18a31467a966a15a9994c55117d87333c94c543165b132024a642133298ad14456aa4544e8bb529ce8a1cc39a0467a2e6f1d8385ad7b4500c6970dcb2815e98f25b534762efd0c57e925788cf05fd668e4d6ce296d3452d267cde3b0118a2b59e1167914ac50c6478f6595ec4deeaf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c50 : Batch (0x2000000000000000020000200189002000000000000000000000000, 0x2004010016100020000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xc51155acf42862afd22a16a9b62847a2c1b64ab59e9157e92c6288aad67a455fa2f0495729b22aa562846d4b25026d6e81948bf9ac54988a99a89aab2ab92c459a09794c6451d4557e6a94c55fa44488a5c50a2c253157e88aaae6a8f22a163153fa6c4d89b58847c55566b76a4414b15d087fa3876ad42b9333ba96822826a66b131214d93554bfc5a98328b474d845a348891183bb55371318b516a4c4435c8b897f833589a9b451d6b153fa6e5229446626975e8769044a895998ed14a4657b852889ac56028f0b18a88f99afd56590ab2be4462a8b478c385ca6f174f156252ab8a88ad66e6c5d7ca7a7a9f8b1136ab1a858a6c5eaae7383358a0a6c4557f8f2228a911135a2c56c737141898528ab94d562b5f3f83b9112f51e2447697a8f55d3c8c9298a852b142f64b4bbb6275f99888ae4318bd5582f496a51195eaacd214b1127a3c66a2a1723554929051ac8cd3f4878336a6e8e67147c693f11352e764a41c948a3aae6b190b72ae6e51453d566b9ac559a136a093194c6415652c066a94c55fa1451fd7292c6c2841435528ad6531324b2116e27361af9395149b8a14e6bf55948a2cde8e254c10ce5fa84b59ac55da75 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c51 : Batch (0x2000000000000000020000000189002000000000000000000000000, 0x2004210016100020000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x176954d65ab50995a8b59692d262b954b143c4b95485c888a652b2d5a84566a2bc4cad65a9511657d2e19c7f4daa58b130a0a04a0952b98e9155a85489746cd49bc758b171314b66a1529b25e951565491d4a67e7b0e656c86978c9472c735464c78a9352942c64e541102bd25a3d4b272828ac762efd1365e92d7893f1524d9de420b7509ac1a55625b350af474aa3c2a4957e82a672226375b76a6cb28284f6bb768a10959faa6820975ebf6524c5639aa0e321329b176950994b552c50774b92d4a91ecd88898a942ec972fe8941aa411ab754817a659694a9717506b9097788a598a3c16419ca375af8ed6388da94225573108552cfc9694798a7e8354a6e3a2be52a3c5ea5425ab5136c5222267415163aa554da431787b59512a3ab2a34bb389b4d42df2e4758fa5aa333afcc42f4afc6d114066a5052976d6e26ff11da18fd14b1db88fd15f4123b43c2866a848ebf44894ac51325095f1dcc511d4db3d4b214584c623150af2ed6a1771162cb4969318abb48aa82fd4a91708390abc8e8fd4a833a3d8a22efd589215aa5c47dfa23cbb5784bc856a992820ef218e9172831d7ea957a112c52228eafc4487612a3b5789511d188ceb95da0c40889204a618d2a2948114a8310631502635c88eaf48f9dc0aeb92ca0cf69711122e755f8c51fa3ba557628a9567a2c8da224fc8ec6e8e2428e9d4409fa214be630c513258d7c7e264833199d76474379512fd063e3b51d67a6d5307 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c52 : Batch (0x2000000000000000020000000189000200000020000000000000000, 0x2004010016102020000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x2af0b41c7f85ba6d8a0ff769f54b530266ff8eaad5a2b40ce9fbfd121d55ab74d8ad5087e801bfd12c50cf22ab532c70ed56876a1556474ed3144755a6291d320ff87bf51d0da3aae43391d3a8ff4cb154aa91da3f415319232677fbb5563f476ab476ac62430b444ce1fb414458eff4c91133c67bc44551f1da47dfb0b33aac398ed1dacf5cc9c49e2a24e83bf682017c7d56fd9ad1419ac657885bb488aacceff52a5421f7f7f849616a545885bf48e86929512ff4c9314743a91d57878c754a8b23a2948590b2391d44cc5fe995688fbf42a68185c9c41c0bc374092555c2e8aaf08c8ce5f5595e43d2152bfd2abd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c53 : Batch (0x2000000000000000020000000189000200000000000000000000000, 0x2004010016102020000020000000000000000) :=
  ⟨verifyGroup 9 7 14 0xee29450a44ab2bcf62174f183a3c1c8ca0e6b05f838256ae4753e51caf079d9fc2f821ae487a4f534f9dc80856b3c678cf4093e7f13e9899e1615e5f1573f876b3cbe9508123b075ca7c85d4e769ba194c2bcf631455ae5221dd2a1075883f56295489fc2bd2a20eed20e955ca7c409014c8815888115e9916ab14a841d2ab94fa6e863fc45afc5c9dc889111ff1b3687da03318a8ed67a6ea6630bd079085e2df74f33a55560c5c2e9e0fb4583a555e0b74dbf4fb1314d8c51fa23b57838ee810754882894d029b5ca7cbd13e5e8a53f43b62a455fb0b4d8af4d54123f451458f85722aaba7e4c5a9355148a9ff4f1a93553d458f97df6454889da16a9962cb48fbf60e95b190f132bd10b1dcb610b4768b012881074099d4afd3b54246c55e168da95074d83abb43a841e3a5162836a847752a041d5220518394d029b5ca7c43ca2c2e4a10b5ebed822945ea7c85a36fb0da1e4ea61c4c97c7e46d0f31a6e621fb310fd588b511caf4ccb60e95a18579ff6714a2bd2a4713e771fa3f52a09f7f92d80b1485bf6621fb0b0b14aabc319474f91f80cc62a9b0814f8fd5f8a531c628855a887bf480cc54a4062a9f4d90c2f55e53d3e455562bc5295653d5e952388aaac915f8a7a7cee21efd1fa950c55b91142c7fc6cda216ed3f54b3117f85a1e16295578fb4b47dc0663154de4ea673 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c54 : Batch (0x2000000000000000020000000189000002000000000000000000000, 0x2004010016102220000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x3dc30460866aa4875f47bfc67ec619ea90b1cc458e62295caf51e12e7682f9e2b967a6c6081e52eb95e84769ebd7fccca622a1eeaf4aa6ce62b42b5162dc5cbb552bf15a23aa58084854a8b24a9f76b048c85ca963a2249508f428a53fae44fe3aaf7e9210fe92ae5da4cc485654aa248e83aa3d72a57faf49a895928b92a63a174b911557a548f9318eaa44688d5c91f2352abd7e8b8919b199cb71522a4bfcfcf7b8afc4a84ce3b3f3dae5da067c7d8c5096e5ea95fecd41c2c4661619a9b3fe364544469e10b5e9e45ea16a2670ce808335230b5c97c09ac469ecd12ebd5c85f1727fa5c2239166b1d2a7b088ae4af668444f6cd54892c2c57c657a8f99880a236308f92ec6cd1112563e33e369b09b17aff8dd0c2f52a0be5ea3433a557216a54b345e9fe6747896b34bd17a3dd9a954bcccc626a95096a559b1122242d7aa517ac105eb363226a2f4cecd85899c6496c468e26c4baf43f4a55e8b1a5a7918e9166a563f3102559b47c3b2615e95b184d55966a56671539885af433c52af616b918e7e88fbf5195ecc428f2d8cbfc6784b66a39a562213a52aa41ad02103152285334a555e454398a9299634dc458e0a2c84ce9510a4ac657acd41bec22b475692110687bf5fe2a4b95f840c54409fe43c4ed0252c9572ed6084a5064666a6924242e4aa503fa3e4a46e7e4844a61efd98ae57a2221d5229b23c5f9325a6ca12265c8a0c1d66a5eae455d0622279a38c7338b52f51e9516a16e834d888d3c3cd1d72136952dc4aa66b91c8b516a9b111a3ae67a2e41e5729b125043115c99c4dade7e7b087a3d7a26d6ea513623d2a0c29b5b89a9cd1b6391b14f85a2c24b4f889424c885a0ca1264be815fc559b03 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c55 : Batch (0x2000000000000000020000000189000000000000000000000000000, 0x2004010016102222000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x22a9f0ad2a59a153115c854a640f6a98caf52e44488ae53ec71196696314b454a85cb3d3e2c2b927e4ce524ce6b191213f67e4953593c2d7aaf19e5444068b4f047d3e1753398cf07e2ff07a29feaf17a4e53f578bd12aaf67d8d063f48c906cd2222b65214a39b34eec508f1023f20e992355219c995084c9b49ba256ebf81a2c4d44d4da7b4091a2659a19a58aa57e4551122ab111166ae59e1ff1b1115c9cc445324644c66b1556833cc596c457283638671eecd03fa7d635cb3c4c961222aac1d3e1ee5ca7d6e254468f64760e9f08b1fa5ccc5154fadd8a7303091d21eed23af73aa7d6e202021298fd66a2c45a653eb7628b71ee78aa57e1ee5160e810f705eaf15a669fd3eb967a0e162644a8814cc1cb70a612f354a8f75bb147b93b3dd621eecd1eeed5c92d11d2fd9cf72c47ba3a3dddab954b3c5691d33c56a66024c44c92d5bb15fec78994513d0bc444e9024552585ca44e849653197b82229198ae4455da2054b4528a5162a5067f2985b3485a0e2d41c46718cdab90a931a6442cda58e2ab7668891222e5da6d1dab106d9491e9998afc2e4fd468889d476a7c8895a3f4ad3fa666211a28f319dab4b715b1b8ab1e069b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c56 : Batch (0x2000000000000000020000200509000002000000000000000000000, 0x2004010096100000000000000000000000000) :=
  ⟨verifyGroup 8 6 13 0x44488adc2cf4d90bfc4a931608b766890b049a99657619217fd1c8898e0b99faaeb708ab36bec7aaafc66a762533313d9093b94e15824ed2924231d06ffa68c14e49db1c9dca62b0f13da38a15c8f7a696103abdd1e3dd16b99f93b07f8f88985adf1630c4467ea5043a390f103115cacebe1ee3dcff4f242889211113fd3ebf471ea44a234d29e2971fc5cc4928c32c66711a235523dd167516e949e5733f2b93123e4c68ecb2521d53188ae6661375f24a2e5fef705f8fac6153115144fe2292ae61626ebe31dfeb72d64244a63e88cc536485ff4741d04888bf8a963359217b8b190729485fe14f338d658c669350a9af0699c5444716446e6444b9e37073faf9212a34d121bd95d2779b33c568f37 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c57 : Batch (0x2000000000000000020002000509000002000000000000000000000, 0x2004210096100000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0x1112229d12599aa4ef09cdd62a56d217f91553c5e9373b1153989f1ae6721d0c58c4ac559a6bccea70f19da3a6643d2111fa9c25331094853f1dc285fbdc2f56e335eea517a908b0dfe12c1ad95321f2530aa9c8420c41e861e99c469a5151d2ba99c4662515110c5c457333316444ce23e954bb0e7f41032a84813d881448508e4998f6b1044a56ca4e66a4c5355374b7f3089fd0565888cd0cd53e6697468a3b2ca3a1e8321e536425d672161a7ce49c8c344d8efe6118628ec39fa35ff19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c58 : Batch (0x2000000000000000020000000509000002000000000000000000000, 0x2006210096100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x45d4c2e2b7a9acca9ab25465a15367d0c2d65b3d59c5c25b536b91531c57eb75359cec31d0635d764dd47232bb8a84e702272d727351b8873bad4c4959a54cd794854efeaf937151baaff5f21d6e76b38784dea73b15366894d763a1633badace2efd1061fcc79d8a0c7ea60bacb6a6732829dcfc6b9075f06bcb6a625b150791036596e4e87475d83068223e77532a6a088516eb916567e2c6399e999dace1e50c77858572ef96d4c256ba28f19b08304e696cd66e2f4a392dc5b1cada2b3758896b1c67a2b378e867dd5371fb2da9ace2e0ce5662f3d04a99d5f4d9864fca7a3f536b8399764fcceb9a3d04afaaa9a8ada6e8f1908cd1c9ac5d664d4a3bd51161cde370925a4b5662c44e62eb38c93517e6095315360a0cb245c45ea73131bbc505175ca540b1a0cd451682b78e8a3cb62e51ccf4de32b384bdc23b336b85e942b71221ed2ac7418c719e57d8f332523045eca51d2da3c4ce9e0f3339f99328273adb5e36232c74dc6382462eb922ec7a5863c66c68323a476825a8a0a7d822248c896d76fe8dd1ce645cb501948a894eb1d0743659372eb4114719f2196852d7c4f64333a0c6c37a8e12aa12a59e2631b32c31eb62a4c7bf98466b3c82017f1613ee6add9d2ac714d44d8c478aaa835b63cfd07190b928298a86c14f85ccfd5263c7586ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c59 : Batch (0x2000000000000000020000000509002000000000000000000000000, 0x2004010096100002000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x12ab12a6b30a9ac93fa09379abd44fe8256e6afd222475fa47551a391528f1dafc1c4f8b91eab126aa9898b114146bd450552758ebfc2a2f52132707aae67f41899093d54d07aae6268dd7c54a2a175acbd637478384d6aa2de430920e2ee431b12a11a54d45ea90c4dfe08dc26b73509527c6790933ebe8b5288da2a455229f03bc26364a5358aa2d728d1fe1093b8b34b92e06b713589a4a4fe42a99ba8409f32e16731965cd79168a6937453a825c769b1963a9dc8da26a928bfe4254c85ae4a9a36bd88889c1cbd07f93389d56be1553aa6cb72cc0e5228b290b9242a9369351729b32e8e2269094d3aca6bf0329a2b9758989f0ad8b5ae9b8dbfe962a4ff0b74b952485153a888aa53f030bd88a53079b88da828a92751e230728251e364c4256831390bfe5ab50950679d447a557624566a1848162952a66e28652f51371424dd2f5fa0a5f098984faf6162c4a9136254f60ea4aa6d12b50a3cb493d2c45a6a6fa686712d9bd34549bd1211e95136a967a842f53e27c33d2abb2dd422ec4d84b6fe31255774d2960ea8b4a92d0eb4d50a25528319e9f89b152cfaf8b1136a98e8549841de7f0b33d0616e1eb4d54a0c2d424aa5069516a5ea3cae977fc644d89ba397a49d1116ab95481d68225c8ea4f415caa44296a484831fa8b54af61622c2e56e9b25e1625aae6821525aae6aa22b5f9ba5c92925af88f85832a84455728d09754af6aa143150a18a91599d7e6e6708fca56a1b44551a40ae5362e55211eb922a4551f94d642052e4be5345509d606bf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c60 : Batch (0x2000000000000000020000000509000020000000000000000000000, 0x2004010096102002000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x41c52aa70913a89ca44a5535bd044b6a227b2d84c5c2a59a2831309f39c5e1219f0f4a5ea3342b4a5a7626cf7bc641d5133d56e27c864248ba0c9b3f866bdc4459a63adc2dd8e27d9a54434b357b178c8c72f45e81fa558eb119a6320e242f7a98bd335150ee7ee2c18c97638ba7c668bd4c8194b29d0ea5b3f9134242762ec70654eaf41c53acd4589d1137ab04bd2becd44ade5a9719e2ece60299b4813fa7c40b3d720835cadc1eb139a8a9a9b3c7e91712b1b839152c31784a7cea20c419ec2ea7d9a03fc2582b71ea83a12cf4e884b3c3dd9f291ee84c6e3207184b2c35d62b914a22f096b8736087e95984c5d9a4243a9039a9fc335098bbf5729f0fe1131229fe24eb0960adc4666a4a60e2dc244b7684ee454ff2f0fea7a7e12cf9b85bbf4c1334608cd4f90c2756e3d445c829f6088ba7d9a7f2122052f4faec2769b9485465f2513a2dc24b793bcbd37537a890a6e5467b2f242486a28ccee12cf87a846ba1203f9bac484847516997eb5c4b9ae4c98e2e136cd23a66c5c8bc2413acd3fc0c8ba0647612f75bafc2661e4d60646dee43d0721e7b98e2e22aa1943a3c0c98a2e22ecd4c6230710f3185dc3ea28c8b94dbd53eb5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c61 : Batch (0x2000000000000000020000000509000000000000000000000000000, 0x2004010096102022000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xc107313a2767ecd2626095205e9d4552eb95bafc424f77786b1eeef6083de9e5343c7b942a96784a4e74111594c3c9493189a424a494c4d21a095f47e1ec115f5ba3ec71ee4ccb24592f4ecdabf8191908a88d4fd4d730f0ff11581cee1ec116ed70de1522071537d553251422c7581ae56ebf85a6c1fe9f13eef5284592ea10f74d8ff50a54928159b51633d2ea51170ce41c0c1fe3fea71741cb5429f5c848a6c77820516a510a1cc3fcb52ad7479034fa84275721cc4eae51e42d034dafd623d4a107b39a54469de18d2a9b1114dd1e4b8971fe858ffa5a6cee2430b77a947f8ea4dd113690b778ff2272d089bd4ff96a3d2a995ab2c848d77f8990f53b932ada947ac54e61195ea3c14a774a9292e58e9b9993b2dc20f65a89f42dd372d8989f2b46793eb909f3ba76137417aa135346e86034a3d7a0c27d07fcc6427918e915bab43fd1e5baa4948c74d89ec25296784e44aa94548b9529eea7278589909b5b921136b7a6a944b494cce9a27b09486a6cf7fc3d0613f090f58dc1c5bcec227217abfc20d522048a915379cd3e750f589907109939ed3241c8a9cd3e1eb071eaff1fea967a548585723d2a106a95b846e2a734f88dc243da26ff67c644a54a226a56b86bd4cb77787fb3d522a6450b9ae54a7f8ff41d9e57077898cf19e533f89da651e1ff33505067b4a8839fc85a4e7723623c1ff21a6a9442e8715a99cd3f0f5084fa770f41c5ca6690a324544fa2ab987c2c54c27cdf0f2831396a522953f09b6babf1b041d6d4b0f041aa56f139082850612b13989b44a96e4f9ee32ff5a850a2d0b0d71af5585a657ebb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c62 : Batch (0x2000000000000000020400080109000400000000000000000000000, 0x2004010496100000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x2dc399066516ec5322bc8c590987988629cceba386b962753ae66c308f08d1d5c6894183ca5d7209a97d2e2a512d7088cb66a8f11a908a588b8e6eab0a947837a0cb70af41a7dc6234608e341a7c2a5122c51e2a58a976188f11e04e9965ae344a0c28f2d478a2a25c73755c644183f506995d84f9e55609712e9f3b85341b0d721070b19ebb15642d721d49a134793b8b4a94ca297354a42acbf47c390b1555368e752bc22d3e4114a6541b0d1ef1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c63 : Batch (0x2000000000000000420000080109000400000000000000000000000, 0x2404010496100000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x44c8baaca88b492d55b0e2e3ac55ae6370915e041da70e75d1c0f29f5cd458654458d870911f2d5580c639a7dd698a5414a835588324f374b5868f5a82bd06a507320e8e11b099ba3c29498aaccfa392d4c441b3efe2c72d9ba5441841a5d5e12d4fa0d8e4c556b97dc445789723e522bca8951b0832a944b8b0a970ab97e898a3e52c38b898a3c4a97575cb63625c20d8608132b0d322ad528f062408bb4c95b55533aea546370a9e896e1496dd6c20eb12b2d4fa0c528a54f852a7cc62eb0f2a12aeb4f4626a32d2c333aeae622f10d2b88559d440b15e288861d1c14547d1d8737b48424c5418434451ec3ad861a3c3c55e2359a956785aa545a74309609450c3d76165168f03169a28bd94f1714ad0efe8baec24afc6e6319 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c64 : Batch (0x2000000000000000020000080109000400000000000000000000000, 0x402404010496100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x4cadd06bb21288bec4188f5d888a7d5161bc40fad721eb99083ec9f11b5ab0d1e5cd4622216af10b7d8859867d5aa544aa5319a2b34a989f2ad1b05ab0d2f0708b15e9589cec43d1611b7dabd2a28f1b1d70f4f8af8c54fc25134bd4e4238c7197c5d84ae1dc6c1116cf0988c341a6f8764ed63265cea295a18a2b8c4784c4e6bb09f5db0f0e38f2617156f7bfd1e3230cb084bb0d8a594646cb3187c8427c9747825ca36511ebb5685493e8f04b946ca23d76ad131448af30d2ec5bf8c109f2998ac39b87914523847c49a457b045789755a052b19a685b9563ad3eb928e0b745a74a8a5d72652321c65cd851a1128312e8d558b3844c66bb470e655a8f514f9532662e68f5d1d75158aea46446830dd6374fae6aa950972ecfa20c4f8bb54ea430d062a52ecd05372283a3a67314795d554aaac53311251c8d75d452ab502bae53e578af71844a0d7625c4aa12af12e1ad1a9f61b16232d05dd4e2654c2ae17318795b061d6eab478c82955b9cc3c5155608361d1d2f19b293917232a9796c5c10355a5c2ef0aa59c8adcbc5da862ecb30b98c3c25e8ab88c3186c57895b0c362896a0d5b938c66319a68c514a62c5c40d563c4c2d354a534f198c3c368ab106c34bc6652fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c65 : Batch (0x2000000000000000020000080109000000400000000000000000000, 0x2004010496100400000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x1112132712784a22af12906d54c442663b61c5e9af11d627d76107112ec88aa596222837dcf444c93c2e8208b85bed2911349e96142c330abfa0d0b41908659066d284b48a14fd6c2de1e2ac93a368785c6972736a7c55a3687aa683011f681a1e30e5240c6191646d535b21e8dbae83210b56584324457903a8aa45b9f6c54189998a20619556a95ad7c0caa95ad451f119e89f1f71b04aa7b4155c5c9990910242507416181ccaeaf7d88f1069f1060daa9479356b119ab343c66a49c4cd86f18b81975d5acec5958232c2ed5a3166775ae8cb33a51062b2eeb5d9ed0449c5d97dc6314bb4182ee82c14a85d8da79152b50bb3c8a95a8b45d8b597e65974d8785590d1316789d6d3d9087881d95ec399d34a891b186f18ba2c57d3636a2690c0e52f519a20c9f0824fac49aa9aadabd9605cd0741578971076910235d2a431027f61c5d562674d27255850a0d172917228506535ea11e430ae83b1a4f3503c9d53e94c2c5d86189b3baa663137889ea2e45eb74119667432d1ac5d968215627d96b90956b895a8aee9b391762ecb1658b9176f10bb3155341a6cc41aeb90b9b3b2c3156f4d81ca61efd08d47871cce9a19bafdfcd088f32e128ddcd9db48b90afb8e1257e3717458b72045de743f8af2ed077329a408bb08346b0f3a2ce9fe14a7c6c5768f338897c479976354846832da55ea928e2a6662d6a990b0c99b8e6e1522a454854d3616ab67ae494969a693344941075a0da4404874d129a5a2c45ac69f4790130f0b30e99a02a92029f4d885c84458ba14b32a2cab08b33a5e9ea90fe25e8e1b47585a7d72c3026e66a96baede31d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c66 : Batch (0x2000000000000000020000080109000010000000000000000000000, 0x2004010496100400400000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x1fd729f156c709523c8d558c9a6e959d8f73066a2543a875199870711354871038954f7554a895618c3255973188ad433c4bc4d1b19e25e268da36a21c6c119609546b0ccb47c5c57ef254d0745846d458e12f7912e0b5b3e160f514ac4e8218f5318f350b70fe8fa0c5c998b7ad84ad0481ceecb0f988428ab2dd3b5d103a39412638d568cf04acc6830f28303aed940c181d7d5a22c8d2ba9596cd6324f432e6230d2f031f655a061771314f52e278d56b1e5218ecf2966795f11b55186afda430e2e5396a5c8d8479c7379985cab42a6d2a0a365aab1868982676946b0d2e31d9ef18ebd4558e30a0c4e5b075d89b116a11174b8ab5c935233032268cb1d428511d558f13691711794bc60e0be810869b11745a5ab94ba341d4970573ac648baae82956183f97d96fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c67 : Batch (0x2000000000000000020000080109000002000000000000000000000, 0x2004010496100410400000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x1c6c14842830b60a7c07341a6576c708f2e841b0c47975320fe9746880d045d90f90a6402e8c4f6b9a689b28f1998c452a30501233351769917630d2f114fad4549f64a68a1871196883155a0ae63a13e152b91a9d44c887a228d111468d552b50691898642d72951331e8b7418b9284a230ccb96896a5602531112a89f3a9042a51d07545b5d722326bc856ae3a68b731c5a63a2a5357d88110b90ad419d168571ae445d3f1861c653a6c465a23222f3388b8c2f2810a73388d366a951352a6224044452aaf71848a0480a320873588a55868f4b9190f71126a6323a222812324d6229561a3c26b11b28958584658ea10d209f1963a55868367b342658e106c74e8c74a89b254b918e9d23a476328784cc3d1d9684cc3d1d54d34155a0a363233454ae63b3f3d91d23abb04cab46941851d3b1d6591981b1d1221e8eb8c25487ae5c6cd31c24495478955491d3c572c34bbf419741608b931d5a19e594e8b925c99a367db1c09f65a24cf608a95c969237712a53a25d2127d7356c74ea1fb1712b1908bd059a33d3b291415c865d070a137414ec750218f2d46463a328b85ac64cb142c7a6a244b471c5c66c669a464e3ada5c169618c367cb62e142f18ccd433e2e40e422b48ca858e0c38ba5c3c5338bb3d03290f12a58613e65ae4a9a68cb67c751a16e8ba5c2253e2a56acb26a4c54187a3abb23a25e2e0cd96c5d1db48a9152b512ecd9e85aa2447a5d1ac323a099ca542c38bb3d32f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c68 : Batch (0x2000000000000000020000080109000080000000000000000000000, 0x2004010496100412400000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x29ec73ac4f89f62936c309f5c98226e8e917468449acea9f62b8c11a999691718631e272d7aa844e833d3a817a8c31821029d145b195b88a7d8ae30f5818ad2058e9b4b89b2847e95e50a0454c444d83aa5d3e26d225490b152bb56c75063341d682fd1553a88ba7c4f893d062e8162c74186fd26e9fc0e52554baca438efe9bd342858671d6e82f546c64608b9315d6116ad0f55689962a0d7617675103949039e89f96b1431490d6d32f54dc3c26e2220d9a112997a8c509b62c44a08c34cbd4da4848bcb4f520290861c869a990bb26d8a0eabb96c453e0834ccb41ec23512171af4b96b0c6bb3552b5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c69 : Batch (0x2000000000000000020000080109000000000000000000000000000, 0x2004010496100492400000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x2ec8c976c70c61022849763ae42352aaf41917445d6cd19643d4243c87bec4b58f134d8c711a2352a30446b1e269b568c1232fb0814e91d78b2d5e15a7521e25542995dbd4089a665a9505052b2d4cbd5420c721a341250695044dea8d63bc422e3a0ee8d31846bd4c58b825e7a7d04b9e49a9b5ea4447f25d8a8d78a7c0339ad168d9484d9168d96846cb5faa15c89513e265634652a45c9919e4ca5445e6a27c41a2cc227d128d7aa840639a8ec9a8cb46c652a3d44fa644264e399165048941a344f85122507191099a89f4c823a2d1b3750b344b8970fa1b4175069788a248588365a353e4448d25a888814b875cd51b194ab155e23a9abc49511622d175084bcd5e2476328d011cf68d4a92d12a41dc6321163f66a8d50b34988cd1e29908bae52e8d9a81364cda662f112e418aecfe2625dae1073d659f453427e9a57e7b6978a363af513e2ec9b27d020ea4fc8e9d5037123a27f37419073dcb52e12e7512e40c45e2c55488b91775a342363249c34d46234d09f28246a664252c9fa0e3312e27d535188cf49087725e5246c8198b214a532f502566b114c85920d5e033c8532c52844d51a954b875d0425e829911b65d8a0ba4652aeb9ac453ecd058d2e4d8844bc5cd223741057a0e234d12f174693135c0bf313f8839eb1b4451ebb0a1479111fd76834c899132830954ca6c4493644420e227bb1a5d521831922f4129a8da2e99097a886d1d645a386157351288b494bb3d1e2e33533114fcb56ac3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c70 : Batch (0x2000000000000000020400000109080000000000000000000000000, 0x2004090496100000000000000000000000000) :=
  ⟨verifyGroup 7 7 12 0x11702d34f4dab62701196f713589bd4565151671b808b308f54d67017b856c0425d5a136ad84bde5aab0244cd55acc2f68b0b2ca28a8f9ac4dee266c77ac64236bb1598d845a0c45a3e2ec3127ac9257b85c6974d2872718da594baccd62eb38081229f6189f55cbb14561c053645c1169b41a7c559572989f9dd8650eaa516e6a95ca9411652a0d8613e7708b4fa0d72bd859eaf1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c71 : Batch (0x2000000000000000020000000109080000000000000000000000000, 0x2404090496100000000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x10756830e5a78a548386b89ad28d0cb87d0c1fd66b77a8f524aa10cb1566049f50ace0220ccb1535bacdeb0f22af152896c25255ed6420c8cb2c4b6a6b31722e53e2f4928939fca1d662aa559bc61e45454bc48a9152a5e2c383826e43e4ab3669438aa96034d1869b9ee17aeb09eb2c625432f28e04fa3d86aba8dfe6ef5848834dca6ab60335041bec255e22ec837dcd57a2dc7daf45e8af15ebd41a33450b923e837dcd59a1163360e1bd07998b91721734dbfc1d06fb0bb4a8bb988ac9b498da66a13e27ca10929bc8b0c8b83ea0d3eb9a6bc62b0b22a29461c56162f426c40906b38cc4dee514a289b21eb356859c3d9b158388c9472964abd175aa93fa193559846ae457a6eb356c55f6117b19174f452aecb378c1c619332cc7ba0633130b34f6422cc57d8f438a840a0c56ace32fb7aca426b477d89abec61c2de23c49f4a4789861d3e82c5d6fb10f78c9c78c2c59a0220c19d72859e5f621f251664d10f9295d3fae5e26d0c33c9f69a1f74d16f559e8598eb41bec11f27788bb137b1a0c2153e424ceb37dcd4839197d927232fb78cb57a2be46c57d532d5590b2be18f5f5594d4f44acb4f2b387c0449cf30721e4d825d36b9858c6136b913655b1cb3c2c26cab63a17634193726f3527e9a898e2cba2743c8624d42a953a9ec4e9a44264a4d4f32f59bed9b11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c72 : Batch (0x2000000000000000020002000109002000000000000000000000000, 0x2004090496180000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x474bdd148ad6c2651d98883098aa4364b263355ebf4a688b536ce335450972ad7ab9a79159fc0c444b1a9f25818a2b360231462a0493aa4b3aaa93c1c4957a49492ca59b030978ba8a09945ade522c493aa5c6fd5f8a2b3466c2422ea58eccc07fa2b368f0323a17a8f2c623c656bb09b0a962e4944bae6aec768efd55d045e8cd558cd8a9353349acc65219b9119acb2af25a2c649c8a94a4da22c939b446854c64ea9f03baaf3980a3317a698703fa0e4f110abd152f195e812f2946abc88ad453d174593ea515e5c8b98af50d649fa9e26b7f8ba2c288534b93f0562b8ea7d41a7d4a155ac873a7a7c9fa9e4fc5ca353e8ba2d8b4d8a841a7c15f69ac933a0883a691620d3e8f12e20c979f89faba6c4b87f174f211a435484fa5c27c42e1d2f3f2871745ae48982167f7f103914195d20d7e25c99cc4216eaa2a2c259758894152cfd72bd8e8a1c7425d1a22cb1ce54a44d422958a810752624e60e83938c8a948bd842e46b358a93507d2053627f8526b175ca963a9f041a7e4e14b279a80cf3f36a140cf4d3b821da4a2a2d72a58eaa45293e226834b88ba2697052abd2e4751a27c32a964e834781c5529f0fe4788545a944fa2eab22610b5513f45da63a975c88ed1c22d5245c58ae52f355faf5faf1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c73 : Batch (0x2000000000000000020080040109002000000000000000000000000, 0x2006090496180000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0xbf5b1ea18e95a0c1c314616c335898a9a97418483150699d063a972522dd0617b0914225458a3e8ec729a29aaf28eb77aca52f1913e2856211f47838b1a2c27d7b355995b09f5ecd69651d410a5b8ca494e2ca0a6a08ba0a665752d8c2a452d1620672a5a0c4c2bc5ea951e1ad6727045a951e1ac616978359c750628f15283292822e69b8b14a29452a0ce6599154d5695cc749cc4d2ef11524a51e59846ae48e8952f4f28f26a4d57ab3968adcd58f08fa5969ab95d08f52d343a0a5a694db4d1ca71d035d8e6a2d3154694714b2ecd422e6b510e72952bd5e20b17a8952f4f28f08bad83c6c75b9aacc4a51e31f4b9988f11da588f84d1ed24d4a91639a845d464a4b21208f33dfec64311e7fada9682ab0978e89923a975e84ca2cb95b91d454286c628275adace6abf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c74 : Batch (0x2000000000000000020080000109002000000000000000000000000, 0x20060d0496180000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x4752552d04b4af24a6ea4a6a257ca8a5c8edd683331625d52e59857e67410952dc566fe6758d46d22fe9ae5463e9759adcb42357a15b4cacc57a2412a8d57c658a27c46cb42ff572f34371855ed347968adcf450cbca38afcf46267aa1a8dfe6f3516355a6e143519e8894644594a2659aabae84c98a3147b5d0cea35c76911b7596d05eb090bacd47d788a94d44795e20d522a6365a613411378aa4e11636da449ed3590ba1fd6647d3696133a0a97592968adc66af18e8132b38ed042a66a4569b7b08aabd1a057a344682ea5cee174b394d06a59ad669af1628a523623e2a11f1d2c68dc9682ab24a49d1b8e82a5131d9b893c9682bf6688d494a1a6f15054a254a8ab342d341938a911e225664c552a566a2b3d5ac044758a3d56a2b31d266266c58ad3415b88d458a544afa2ca950894bd56b3d9b9632529728e2e68662c55e20eab116b1114256eb213e6320e8f5f08322ea2a912e102977593e4585accc58eb341283473a85653f11a8825d3ea392c81afb165b07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c75 : Batch (0x2000000000000000020000000109002000000000000000000000000, 0x2086090496180000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2dd351535f0a999c6425ca98c93f294a9afbc42fe5ea66370911b5f84c5571b44d5229e22eaf130a99384caccaf9414caa636bf628548b39bc6c4bcac94ba0d7e2603f8f423cfe6d5988b0deb326d534124e6151a24e812ad67598dbc54b010b14b97a5153f0e3a0d3c5153f4195f2ae71dad2f1917a4cd5217b450bda2d3ed640446a66a9262bd52bc626fd063c7ed628b570abacd8aeba391b5642a4279b8b31669727aa92bdac2c52e4b5531f1523f68b475fc1c8d88a81328fa9ad64eeb12d5ac4c8a92d4c92d152c55f8a3c744b59b5155c6e020d72f89b10d2ef126eadafc669971724f65b516289923cf19395c24f374188aa0de21cd2e9f1091e25eccd8a8e99749e2b5323a4fd1d4b42422d4e77b9bb358a316a347838c5119abcd5151372f53e0bd45a64a8a4a24a8ac24b3baf067f5fcbc23c3fa345ba7d6a4dd8a137a8af44c56a29b4f2973155b366a4d4ab8ad1e0711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c76 : Batch (0x2000000000000000020002000109000400000000000000000000000, 0x2004090496182000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x25c4d4f292a7c4950f5b892c257e13e27e9e41d06af7da2c5b8b75f84c8995bcc4a3c752524e495ae57d0422d7f0f7e89d0aeaf7888b12139925b1abdf6e312a4656a222a578893a9449d4a9f7d82bd1ef18e884a944aa1e8311eb5041a052a1e53efb92889a549f2bc2544a95d4a7d9943c55e22c7b032a64aead0673c4ae9552a0dfabb1f6256324c4f12ea1e34d9cc5c35e722c75d2c74d2de630f12e5056e083a0a0456bc54b297e903133a3ac43dd4d57a2447b043360677823ccf477d88f17283a0a964a22e296fe92d04a2873a0bdc145c2a7f4184bbc25d722668f12e47ae54af18e87e9ec22f638484c623478191d495ee495177ed0412f6357a120674ab36064a48d7bc6492884c468e28b1f4cc9dbde9a47cb4a330998bec5f8814b8a2c743d93efd5c8970ce34a528f1768ba229552bc66aab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c77 : Batch (0x2000000000000000020000000109000400000000000000000000000, 0x2006090496182000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2fdd709167030eb4b95e11b09d62c24cf4759bec8489a91ae37d84de7a43dc6b3818fb084cb61e0c781cd5f6790e638d8e6ba345d8fb26b3d56d66b59d8f13ed3d12524b0f137a8cb5f6e3087bae1283d6ea61ae5d967071662cc23d1b59ad66b0311a41896b8d7606162c2420c953ca941e52eb959bee8e9f18a27a5fc95d620cb50515997ec50c7a08bf9d8b508b4eafe5f2581adc478a3cb52a2bf358d9e229eb92ce4fe522aea571cec9b82ccf298d054a283315ccd49b8a0c644f6835f9281fd669f29e262b9a3d066acd81884abc59a9e77ae42e65a2960651e13251474a9665783190940a543a9528f52822c51ef34f96d34a3cc5733514d25e8e2bb332073b9a93d4645989563d7c9a89d0e6573387341d1e824b447a62a928e849478d94f99cd6a6cd7daac4749f838832dc5bc3e123ddc631462c3cf112d8e9e307135535e28994184a522e44a8f1529144b82ca54975cac6b6fd12e12f097b96324b5b1326115b14a8325e82817eadc5ba1e1415ccb5ee444b583854e132d1064652f517e83fc1d0f26aa6bf5e29f598adcd4f13dc7bb8c161a0ae5ee30b630716694184d445063a4d41fed341b1bdc32a78d06c64b452bc6775b7eacd5717 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c78 : Batch (0x2000000000000000020000000109000000000000000000000000000, 0x2004090496182400000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x206cb2ec1bd1e40e1e0fb3ea6d76a51c62548c9bcfa252d7574565ae26ccb52d353ac113f3788b5c89f17e2f6b5bc4ab5dbbd5b1d19632e0641de20734faedf62546b97e1e2956589f145767d113789b4368fb0fa8f2ad8214a9f1373f5d9031aeef65d356a254bf1aebb27c4a8de4645ca7c1cd7695a39199aaad5b150ab47887a84ab4a9252ac5087da8445ae54a21e295f6a12ad2a734f854a8e7b13a24eb4a562af114a4c4f1a688ba06530f658559362bdc6a9173035fbf48e9257182d96a9b77915022e2b675ae5f2981877c843351218266a95072527e1fb294947619aef125b1892b3492bf6cf034d83dbf4b971afc808c13364a2a460a9454a1301155908bb52bbe3a11756936cd0d754afdfaaba088ea7c5f8a966aac5a97e2672922a8d66909454b55d8c115a8355bbc19a3367e55ddf298a8cd0cd94d5e4b038c84d89b668a919d4c2ac7b528cd94bbc26d9b031ae55866ce4a692909966a069f334d855d7fa69552ff579dca60715041a94a79065ca6c5f8cd4093954aaea62ae4ec9de16c70394bf61e2945298a2fc5faac5a8b53e8b54d8b562aee16ef22618f1d998b518b1d9382c6b38ac5d139b8a9137b1acc5358a2aceb09d3facd9b250c55d83cb3567158789d27c1fd66315770f16a31576ef0b36296b1396c049b89bacd560da791364de7e137633cd7d6a20c4da344251abf2d58a26c8c97e5ab142e53e4a53a2cc599d67913a2765275afc4fd3659aad0227b0f1062beab59cdd4acd9289b2d4335325a8335028d55cdc4593d4eebe2bb3b4dec70f8ac0e22b7 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node96 : ClosedState 218 (0x2000000000000000020000000109000000000000000000000000000, 0x2004010096100000000000000000000000000) :=
  (branch 118 (branch 85 (branch 129 c56.sound (branch 133 c57.sound c58.sound)) (branch 97 c59.sound (branch 89 c60.sound c61.sound))) (branch 127 (branch 94 (branch 142 c62.sound (branch 154 c63.sound c64.sound)) (branch 82 c65.sound (branch 88 c66.sound (branch 85 c67.sound (branch 91 c68.sound c69.sound))))) (branch 103 (branch 142 c70.sound c71.sound) (branch 97 (branch 133 c72.sound (branch 139 (branch 126 c73.sound c74.sound) c75.sound)) (branch 94 (branch 133 c76.sound c77.sound) c78.sound)))))

set_option maxHeartbeats 18000000 in
private theorem node97 : ClosedState 218 (0x2000000000000000020000000109000000000000000000000000000, 0x2004010016100000000000000000000000000) :=
  (branch 115 (branch 89 (branch 92 c47.sound (branch 97 c48.sound c49.sound)) (branch 97 (branch 129 c50.sound c51.sound) (branch 93 (branch 65 c52.sound c53.sound) (branch 85 c54.sound c55.sound)))) node96)

set_option maxHeartbeats 1200000 in
private def c79 : Batch (0x2000000000000000021008004409000000000000000000000000000, 0x2004010116100000000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0xcf30c1ae67dd67a1075b9caec9b8a1a794fc9ab661850adc30506c70a74f98c5d850adc9caceb6aba9965151bae1489d6dfe2db750c7559fe4331610ab76aacc4f853a7c5bacdaaeb17b9ca4b5bafd04538a1c553613656b0431addd60c767a6d86594c7152565398dad45b5436796ea159cbc5388d35c5b8ba916a1539cc1ae95458fe26ea7435d85bb0467a8453aaebb8983cde4a8a7a2dd3d6a9579ba844dd0e0633cb514aab08925556c707b8984aa95564bb55673b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c80 : Batch (0x2000000000000000020108004409000000000000000000000000000, 0x3004010116100000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x2ec4dc4dd9d2a60d9ac30a6cb6f219b4319f4b19e33e96a1c0861b3c618d567d7ca782ed869567bfc2ad3a1d74b2c6b144ebf6547c2cf8144d9e3fca1a96cf41e0ee3351274189ba0dd650c52da76a943c1cd567170e65982a56eeb11e3e85bd442e69ac5aac82b3588bad545c6ab5719f5189cec8989ba55862346aa1420d66cd0d559c4c163ccb569a2cdd6c30976184bb5566abaf96331c5c9634bacc59aae76142bb2275b7fd045b99e0aeb7226cf7584dae58646c4098e53a5c224f6205622a3412a33b89a85672f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c81 : Batch (0x2000000000000000020008004409000000000000000000000000000, 0x3104010116100000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x2cc5fec74d13e535675f226cf50854850d775958ea6a10b350ac49e8ab3ac2ed067f509e62e29a9b12a304c33c93589a865f5113e5469a544a8d3542187bc96d619e4b68bb142c34aa14139bc9b55b5995149cc5b0e3f5daaea6177512ca938c309541acea283e2cc38b1de6ea2c6955d466c89e2f4a49d9b157a522650e7ecebae16a353afd049a859cecab87f9fd1f79668a11a14ab3d4d24e07f61a05729982a69aa1ac861d3461de424e95a6a67671720eb47ae4b3afe0d6246e27350b727a31c9ea56e3535d83fb3c5e556b159a273b17117699d9c5c8e3594a8bb06958d664967b5f1773358c5ea21dc2ad3e29423c4591e593ca7d6249cb88a1a6a9449ea652aacff4aaec5a87f2eac5d7c63d4d5627450ac56eb320e26d9a54d6611ab16398b0a89fec74d15146831e2c9bafc1d2ac30afb0d2a2eab759c4e832d05bacd9a234c197c540b355dc43bc89a6cb3b8d544d8bb77d6676237593122945da54f3530abb285dd4eb212b53564cfa8cec30eb254430cbb5311b895c8c12a3178dcbe7a2a6a5c6c30c9758842a84a996696aef26c126e898b3ab8b31662cf63bc8c3a8e865ecf16297906163553c8bb17661a545d8830728f5ca7d1aeb9a8c11825b8c155aec31bac5b96d0b6aff1fc2dd55625e5e2dc970c7a88a9e1686ab9dacca9a965fd662e4b37585d6be11f671ab5fa8aeca8aa618ebe9b83b0e8309 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c82 : Batch (0x2000000000000000020100084409000000000000000000000000000, 0x200c010116100000000000000000000000000) :=
  ⟨verifyGroup 8 7 15 0x4e51b27244eba2ac9faa9b4485424e6aa83030ef6a8abb799082ad4ec730e72971673dc61b36e249cc484db0dab39a088f186811e6155a5d1c28ec34ad465a33433495a5d4636a11ae186cd18767ba92718ef336aac2bb4bca9ee30cf74b69e18e4fb2cf393a0cf61732f18f2d0ae17279152cd96b0d2f4d14e5b850ade26152d516e8dc4cf628e894dca68b7254f6506425365aa12aa0fe9a5368e16e479ee36545414be72b961cfc7b850b0e422ec41b2c5095616ea14bb0d3e2b45596a36d0cbb1422c52e3bb0d2a2dc3d8a2ab1e620d3e46d56ad0f60a3dfde7214bac58f310ab5c82ed872145856a42f3172c3638ab5449ac4cb2aa23ce9b27136508975a8b917357d06c35595f59cd55dcb45d6ce287a19a8b513655b0e9b392a2798f3a3c852acf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c83 : Batch (0x2000000000000000020100004409000000000000000000000000000, 0x200c090116100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2862374375829eaab119eb707b638c767ae5e60898da6c4d89b8d94b506ea2b618c31c49d8912edd418765a8951a3861d2e6b1b0c33ae822b741ae8a0db6a337508618c34dbcc57d65978354aaa9eaef39d88fbae837519e619173cc5989dbccd78b6386313b62e3eeb0475989dd5c598c79de9d4ef36a867bccc39b95c3cd3613e5559e29daaf35c82e4c69f1aab7599b52e31c90d6ca3c54cf121ad99e45d1bba86acc48bb3f164123e45d9e2b4cd46c30de68db566251e2a571e66389ac6cf35c885172d5599b556137c4bccf705dbbebe354639432179d047b856c85e7470bb6a8f27bc5d07090975989522e8d6597622ca7097455de9b0b94bacc8daed6e137a0a5e9512e25eb99faa459ca0e5cd68d91594acd8612f5112eb912fa894b15146ab66e952a24e8b3a454245652b3678b94842ddde4fd2b4125a61835a2d72908c31724dade82832e246e96b294f2762de5b71aa9332cb21a0a85ab13 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c84 : Batch (0x2000000000000000020000004409000040000000000000000000000, 0x210c010116100000000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0xcf4c461a661864baa67e27eb39095f153bad14bacf6531308dcbe6228a98c6e42474558b797b342ae8607b509b56ecf0b71719ed7cb279b0e53031562ec5c92f3f548c2aac30d1350c0c8987b9e9452374dc8aa652143a6a5428677b8c7662147c2c0c2963630c8daee7ea990bfc8a9510c32062b031136191366aa652137131e703053206ab658b70c181aac10b0360bfd36592261ad360ef031ff1361a847fb5e43370aaad73fa8933a18a596e53587291365c8f765899bfcb760c744bd850854dbfd8321819291036193f1d83861acc7fc0c26dfe206ffaf84abfeea16ec112e59b0de7212be32dd6242c359ca6274108b8a6c5e37311526351b8e8b311acf17659a7e2f5123b41839592bb1d2969d8cf32ca2dac26e6347945599075dd9e2f5115f618b77784db0d67418981268e5b25c65aac0bb38a6cb98e8c1172bb8b861a840f2ab15681a8ae6369f139102206374da8a42a90cb15652c50b3d77518b91702ee4e7ba8d34a985c4f7535d94d61cc636575410a0d9e0f5189a55ff2d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c85 : Batch (0x2000000000000000020000004409000002000000000000000000000, 0x210c010116100040000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x1e7218ebfc9a93b909292e28db0a4e4ce8d8ac0c5b53b90a2a106ef26aa2c5cc3b58aae4cb58c794a2f5b799452b2a2bccb6ab251515b8d1c2c6b3358dc2427463a43472c661d3423d82a68b59cc4aac6631715533ea233e631d7f8b123eb32764849dd0d76ef0aacc4566b64f6632114b15a3bccbf9ae9e9450d7b8d4eea18252e4f53658d51d4b885cd16d735598a11427315f49d8ed779c5e132d1e624ec76592150c63ccf0a4b4c79894d4c43deba0db672a33d0972de961ee9baee158298c7428e5766e9b60c86061deaf8f71eea52fea1a6e9bc9b047b877d1c60ad73779d6c3cebab2863bcf260a9d0d76ef18ef398c9c2ded677850ebb6b81c7e1341 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c86 : Batch (0x2000000000000000020000004409000000000000000000000000000, 0x210c010116100042000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x24227d21ba89ba6de68bbfc9d9590b358d063a8b8b9778ff28ec31961fd6717a8c1c798acb0c59bce8e51e3e2c4b30b14dd7c77cec294c1ba8b379d06420b76aae4cb1621aa639aace2f091de182b18b858a8b6b9a95914540cecff90877adc618b95bd145bbfe822c44758632f3a71196295174584ea0f4559b06a31305bd455f067a569a98aec5b84c4d74a9cd76151b8d1c5ae8e5f61c6dfe186b122e45e36bb136b30c3c594bb38cf186a9b985e6b2c318630e9aff8d8418732a666bb23654ace2f510f730e4b418385b95bafcec30c59b3e6a9d85dac45dbfc5c57620cf759d4e2f5117622c83a6d8635429e9d608836aacd6f418983062f892d6bad04282ca935abdcc9391345f0e45d076bae851f237313b6bac92127741bad4c679173e8b72ec9ab3c5645ec62cc8b4584884a6c13f0345a9c4f9296a909212eb1e68b26d9eb905d0ba8b4f879a949f67b04212c141860a7c90983034dadc1828f3a88b4691b21222d372f4f92a2da07725a5e0610a1bd1659172614fa6d4a26c4689b33897799dc4ba5426de68b5889b2423fc8335a7d6e44d252c65ed3389ca481a272154b0e6ea1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c87 : Batch (0x2000000000000000020100000409800000000000000000000000000, 0x2004014116100000000000000000000000000) :=
  ⟨verifyGroup 9 8 18 0x13545c44e5af31655057af713b8789bacb4b253519284eecb5142bf4899135b8b94dde64d62f091162e57a10b5fa96b9548ad0b74d94e7d244a5a436d21688dd50a16e9b08f5caac87855ae5fe5f21629d7a2e453af4f242c85bdccd4790d6a055ae4db0b08892d7a0a7348debd63835db53e3fd3662c5cdb556f30f316a54c2eea3fde2c34b8b9216b11569f2165daf4638c77e842b1dfec31562ad8e5c8bd215fa1f6220b3d453eb97fbccf61f45dc3c2850f3dd0afd59d3444c2e34b8dd1e1213ef716e545414bd87137e955306bb0ab3a852eaa79a38c73d92f2c458d552ec37fcfc53ea22ae422ad2f848ab32459afdee25f0929ef38d82f6a253e42777f90b12eb90fd5cacc588b13d99222556c70771768b59ab459889bf455c2cdacd1fe2748919a8f5585119a89162568f6794baf4558b72e53a2266d50909226fd598b925ca699b2d4f82fe26fd29a51e670b1865cbfd7a75aa90b11e6197aff5a87fbdc7fc6c2fe5e25ca18975ed2dfe8dc266b3122e2c5e61e6b304d91aad45b248b8bf59adc46d96073469d5729f84bac22c9dacd564cc59cd52f619374ec5b9865dcbc5dbbc2875dbabcc30e7e27f559dc4dfa3035d2f34f50c4fe3626296ac5e7470f3a791b3cc79d7e8f358492d61455a0455562bd29a2ad33a393b12da3c2716c70bd5689758851d8e5eac4a7afd1e1de8f1431df4f9a955a3a35564b456b1c1f5621ecab66a7c25d8633496ac556bd5cd861715 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c88 : Batch (0x2000000000000000024000000409800000000000000000000000000, 0x2104014116100000000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x4fc9fc9ca8cccb68c0a556793d0461ebe51c77d3eeb2d3dc584a9981b1d44a8d6d6609a9bd66bf3243ce7e4fd1ea9d062644c0f6a1a88b70f62fd6ea12c6abadace1e21e64ce62afd0b6d06a629e2ba5aab7989b185b6d4c5457259ef23136d87a8449d8630cb3de65a2cf5387aac9d8ab43cdb5b5285c957b0aaca1c84534478566eb470f3334acb55625b615fc462b0b2a20b2d45534ad06be58cb1953792762a6f230eeb41153af8a994c3d4212ac317a0c6b1659869f0a14f90b0e63f9514ea556242c10cfa204e242b0d529b6482c4feb31370b136504e628eafe6ca8a1f8fa989b22c7394b0d7f070b3ac455aa52a1f58614d48d9c4f956a95c8b37b961095558a55d8b92b654edb4b2fd671715a22c45aed4a504a0aa587137e95b58c5d8b92c5662fcb6962bb31c5c45d72254a50e6a9d3d7658c40a6ca759aac9e8bcd9cb1859aff0a59ef36da6a5e0979f54ac72262c4cab3afb0e1e2cc17e9559ac412ab1599bc54c939e57215f31d4d960b14a9bc4887f37ae5669f266a0899d9e521527d5068e4e53d5044fa7f47afb0e0ef1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c89 : Batch (0x2000000000000000120000000409800000004000000000000000000, 0x6104014116100000000000000000000000000) :=
  ⟨verifyGroup 9 7 18 0x25a2bf5389bfca9ae65368e5343fcef5114d7fe1ecf0b0a3d857e287619689dc2cc92362870bb0cb60f1514a2fe4e31c8d927ae866c9c5ebbe5aab799152674130a5370e13939d4e4e2cacda3cb617110a9c7ca98c6b2c9d5f2b82e53eef42c5d9177f9130735da66c2a11e63fe7a4f70a1179388aa3e864f623853335528e7b9ff652824ff326670e3df1b61b983ca8e9ec46f22e458c8447ec249eab4b099a9885a2c7bb0b36e2ab9690b166284c74c91742d56137071570b61d857e2871722e555419ec6c30d425555a5046d0d246e5f659ed842b59604b9bd9657dd6ad2f42152249cf60227b3caace62aa22c82ad11b75a2eb1162489418daacc62ad875364c243da168890b47c2a6ffb8979a8aab1320e858b306165b0e262cc31d86a5266b988a5c79a828f8b3c9e163ccb8ae45cd9e22ab9690b088c2d5647d0b04f45c4d87611132270b96830e83139a9132270baad4d7efd0c92e44daed217f88b8b959a7ca3c560e09f5cc545d8bb4cc4dfaf1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c90 : Batch (0x2000000000000000120000000409800000000000000000000000000, 0x6104014116100000004000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x226b741c17aab84d0417eab13211496b34e855bcc55c2c5991155bf57a32466a644bac225d617eaf4eb5510b648c911196d857b150fd9e9ee09e8b1fa30d1624255639e65a2cc83b0de2a5096c761609b61c1d664550b0a755bfd7ab50b7849077883febec91fef19084483cd5616ab04d6a67384bac4490b10a531fe21489a998d9220f3378b2d3e1075a8fd27de2cb07eaac84add3a2d48490731f138ea2d32bf59884ac43c9554d8ff2ab0b55b242ab1d7fa0ef112e2cd3242eb642c22d564b845acd336d38afd8e42d090b34592e47afc099849217fbcd16424aac2d56c95eab41867b4e88e9fc795884fa262a0730b054f0afd3cb0d4a4449ac24446135f10b88ccc446bb1d12e1d43aa7c0ea5d121b44b8889945ea25167952cb5562230b0c383acc2747f4b8f716488d051e9f5a8bd10b5eaac61a5c1748f05189a2d869d5f8295433f8ab8ebfc938bf8ac1c4f89f4e86520e4f9e54afd78ae42ac7f848ff7888ac2e5a4548590b618c378a96420bb89bf42ed0a9684dadc3ccdaab64c24aaa2a9091744ea70b7792d22ab5057ce685848858ab248aa123f5e622a7555ae47e837d9e163f50bc08589bca6cb0f13791616b151162dd0b212e90b217211fb150bdbfe671b3cb0d3e2e45288db0e5250e2b070992d6274e3295f91596c24838c32832d3c626226f18abf566a1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c91 : Batch (0x2000000000000004020000000409800000004000000000000000000, 0x106104014116100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x3fc0afdc577137fc1c8984ee2617c59277858ba86a2187afc4e8218713059a6a830f9a92d054aee1f559cbf429b3f0c354c4dfe2b74113657caf9fcaf87b286dac3a6bfe1f210b1e1e1e43ea21373715b75a084d4c6ab09f3fa862e282f33bd0f0c379c4c879419091743d22891e64be1e336361570f157177eaceb606d61ad63bcbf23761aad1d2f9f8ad0bb1968f8b8c979ac4167173faf48b91b64a7dd61725eb0c8dd1c61bfc326a2545fa2a2b12a389bac5e0f090ab59897166ab10f55c6c39a7e10a41c2cdd622cc59afc46d56ef5e8b12fc2acb1afa34558ab4ba7eef5c8bf30cb1d8459e665844fd7e5a2a61eb9838ab0ab59b343d97643d86a513e2ed1715ba9c3d5618f61c3e3e32d1345ec2b97e85e9873713677ad48f95ba3877d665a2e455ce76d07e9f9e66eab7990716255afc7e956bb1e6266a3c1c7ebcd3e234f31e6fd55ae5e311 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c92 : Batch (0x2000000000000004020000000409800000000000000000000000000, 0x106104014116100000004000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x29463109758a565a7c2ee42a90a52128555af42ae122dc3fa6452a2e422dd52424849ff216583ebad921e43fd165ef0254c840f2ab52ca57a410cb839070e62f4d309758eb04ba1566bf212bd3bc75a0ecb088a93bc425d6c913584af43f68242535188ff90b2c83790a50a589c85fe4a5137e8a0a161361079558972cc4baae1212eb32ad7e212f341c1ce0e48612eb648ff41c7f83cbfd172114afd17e504e62ae6b095d9645e82457b094442f61207353af4a97fc842a60e15b0f90879af6222f417ead0a73c97e55af6db4184dd50a30c5e907619e42f4c6278bd1664f378c307b88af4f2ab52818707a0c74186b34ee1e17a61aa5ff210c38385baf5e7115aa248788d8494b11b0914b517e821eff52a6e421e7092d48490975b2484821557099bb0c7e907298ab61b2d3e07b84a144a59aa51969f2363c61e1871b1e30f9ba6c8497eb72122666a21e3f90f2275b1ccd50a5047bca54afd5983facc3fc046897fd96428519ab554a84445560459b51aab9f87e8fd879b44b845a8497369f5663cc891fe975e855ab413f0975a342b52213f09469542ad223bd1a659a9290b31672950bf42c61e1e5fa0fd28a2de711528348f7369fc9483faa478a0e3ce229f36a3c3c63a20ea988a24798ab20e445e2c35481ac359e5e7114fa356ab9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c93 : Batch (0x2000000000000000020000000409800100000000000000000000000, 0x4106104014116100000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x11aff5aca4619292131526a8da224467e4262a8d559134548996b3f62b2950899d34f722eff5acdcae91f2376584899a135d1599f95999d96234126a1634d888fd22f358abc421671468ff5a8f73a8b32168bafcf7283131119d9150fd88d4e9e44515afdd44d5e2a0885a3442d5284afd1388d9c3a8f752dc46a2a2888311fa445538578a948b917848bd85c54fa1093df0a44cdeb314a890f6558abb898e8d22e45cf14e815d1aab508f752a2c9aa262d622216ab8aa5cca54447d43090ff8da263fd130fda987ed2ee317c28ff9abc4506169d90709dc2c7e97216bf6388583129a4122e17e164922e85966cf8510b2c89dd6d5355dd6c71122e27f11848b2d0d4d85c552b2d0c38e84fc1d6a1e71127f0911f42e23332229fc74079558b183c452a4266abf20e1ef078ead6823dc1fb4d8891d11d8bbf511528409113ca96ca167099a8a6c5c8ba6b098aaac4d62e22f098aa84475feb59b8cd1a7ba94a4e62b0b1168ac1c598eb9ac249c93925279528aeca5398abf61e13314b517fc7443c799fb394ac44a687130e6b1578db41567b4a854aacc3a08a9306c3a6a2a11620a5458cdc0f29f2ceab4a98744e6eb512a1ed8e25552f1799130c35eca46385a9c4c7a8c75fe02f5592d16196d642ad2ab10bebfa6c442b32da39e651ec22af2d9cc56164549da6a17b3b16625d7b35899138ed44166958790f8ace44754e559392fe2a08161acc78a7c07f397990b5faad2b117e8ff3cc24566b7028a352e038994b150a756646cb3142753cd2ac32224b5429f25250cad58866d047f8cd85cb53e0928d25a892833f14785c552a2dd372b70f1124dd16f359aae1355 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c94 : Batch (0x2000000000000000020000000409800000000000000000000000000, 0x4106104014116100100000000000000000000000) :=
  ⟨verifyGroup 8 8 15 0x11328e8f93b89c1c30d13a8830913534ea9510f59b366afd127a3979ac91fb08cd19ab3176599d4598c3162c9798b355a56821378d89bc6eb6b39ac249d94784a9b15115848c3137070c39b99a44c8ad1d7f095982cd7ec314189c1d53291922baa5052bc69a57627217fa162724d57f171931325278c55fa50444e824dd414ad7446c56120f389d4442c5e95683c3d2b390bf5982ba74488b3208c7afd748a13ab73a81cc3a9764121ebf55984324aa2445f9fc82b14a887bac5f8bf7595146d27c28b350a666b0902fee231329e22fc83c6cf1a88b3192891e2bf26ab1a0c748e8b317a20e6346a5673150ab1573584a0e1e4bd7fca6aaad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c95 : Batch (0x2000000000000000020000002c09000000000000000000000000000, 0x2004014116900000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x242c109b60c4412f3145854ae4835ec6446626484b18185ecc426d5a5543da8458ab4cac184b2466844cfaad6492907d64ab489982a141827662892129ba8444626b52165ab342433181a1614590cc43e90b44b34e62244bc4c4bac53ac94dadc162c94a8b13254e29c4be333b4b82c458ae6329708ca345887f5692c989ce12c94591125c84a9c4851984ab506c71158191715745a97197e8a52322833d2c612ad27a4643f49f39c9d2225d4a95084d0451e97194889e9cd2eb95e8425231914aa1ab45655a56498a13274891110b616632d52a558e4c490c2c4d82d6aa9e9e5731113d9096226cb928490a0e822865b0960898a4f2112e95119a78b2c264e91242858a1145909649584a6d92ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c96 : Batch (0x2000000000000000020000000c09000002000000000000000000000, 0x2004016116900000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x17e05f96355a9cc52a1fc489cd724ec4da0e322e488d6e2e4642b572bf8a9271222aa15ce6bf46823ea7270f62fce6574aae463a9576fd22e45c4f68226d9260d4cc62a73d12136b2490b04e656ca1c5cad9619892764d31a1cec22f61988955093612b55398f74555b9b8f72967bcc55ba093d2fe5d6b6950798b852a5d72f796d4d9613d4a9ec56b046081e4a72d08b5f846afd834331ae456e7a0ca8312a63968988a1189e418d4e95a0a940a74ad4c596fe90895a0cc54a1452ab435c94750afe2a2fca0ab48b8b290a8582735dc242e49dd85161093ad84b1478bb212c72ae1771755ec3632124262a4b51598d4c98815eea952354b212324c51da9bdce6121bfcb42f8732c9ee9b1962b54a1ee8fd8d371d155a189fd0ca29197b8acdfe7f63b088bbdea70941c2c508bf568bf8a8bf0b1af67b4198898a84256228acdc88a9628f3d988a14467f4114e324ada0c75222235510a42d5b850ad9bc551d1575f8c13269651ca3c4683314d8285824f683090c19e8a15366e243251639bcf6833b09528f3da0cc54a4d48890f949b4141aecee2258d1b42e13851092ab11a089dc44a0c258222c970f234e3deeb1d557069ba3daa16e8b5fcfc9ca6e22d5f5fc5412b555f91b2372911f2f66d84d84b596b9fa8f11a0cc57303 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c97 : Batch (0x2000000000000000020000000c09000000000000000000000000000, 0x2004016116900002000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x3e9824fb24bf17229d822aa7d29a9dc94424faad648a0cfc4693b9fa9c5ca770b5fadc5f919232a784898afc8c97eb90bf3193b978674569ed505fa9e62276234f6a75cc244eeaef75b8a708eb268e9f1575f9217b94b26255c46c98f894b051daf84a61f573de7645490b04556f64c498b34484b2d52fad45ed068e93190b268eb781821a84970b5a38a3c542c64b41839bc2fd195490f5cb1ca2945ad82b51663c542fe8e20c7711d8c911aa9669f31b880f66d4bd3c588a513b19449195cb3440d7e9092d8ccc69a25e5fc96a390fab90f11c0cab829a5cf731f2fb188793ea6739d95543d32b785a6c528a5319311925090d3e45435ca44db1d6e115a9a8444cfa44d42b71452e6272f3d8bf2668ba7e0e23313032542736097543d4a116951224cab4a531c5ca98956487d10a52a54492e4c643c4665f630c164a1f5339a7c51e3243d4a26c96aaaa160850a0ca79f88c9f415cee0e7212ca84f6b78491d4945084dcc4459ed6220c9b4cafc8ea424c448509c19099da85921335cac57f411313e89f4a84fae56a2e498c84484b93ec4d4228450936995fcb4899571ec58a7d724cd8f19212222a52c5730f85aec84a0614afd1320a584cb52f3b17610923afd1616a8cc9d1e638b94f4bc2fd069d863afd37471422ec285767316acd4c890d14ab8aba5d6a5dcb54a5708f98884aed42568b51155095b554c903589074845d9315a88d4bcb54a6f858b90fd5c90641d2115a81c266ea10ad45c336630b99c643d88f4888f4d95526d5a41c1ecfa9111e9b58b253ecb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c98 : Batch (0x2000000000000000020100000409020000000000000000000000000, 0x2004014916900000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x61a5461aae33e6f131519b8a1d452db0c5c93927aa94b9a8a726a53a865f1b2825994d29a9713e2e49f2b6ab58ace2efd26249e2e2b4ab33c67cde1252c9b897a585aace9ecf89bdc2ae7651e661569713a0f6b909d3da6d622e427572756197514f7b8b18aa3d56950ab61943848285732f98850ae453e8eab66a7c4b88f5894715a4d2af5555b1ec209125d72ab09b2c556c712f98a9e9f78c2c1068f5085ab3d5630c589425dc5d160ad44858a452198aad8e1ec8bbac5ca2e669543c956618893ae86850915c91b24e2ecae2b48f4b3c848ae59a754f9170b5a58b197b27431631317649d5652c93d8d0651d8651d1328ec3989ec408a596331e1451e4f552cab61565acb51b1574f16a2be63939645596a8d84fab4ee2cb43a78d66289136569761cd621174e95a834f92761bac5a96525a2ae86831165a956c3a58ab7b8b929e260a10e71271061aad6a15d4250c3ba42c31ad34f22ac559768d56b3d2aff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c99 : Batch (0x2000000000000000024000000409020000000000000000000000000, 0x2104014916900000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x9aac459b3c3c5660eba0d36a62e51367829d9e95162506f26791118741afa7e4e13a2e57e3c59e9523a1d7417882ca0440d05429f4dc1c9a841d36c920ebf23a242b39b92113646d42cda6aac55b3ebe45458afc2b5d68a9298e87729d36c997c0c51e0e2bf13095a395b51ebf07619035588b1933916d5ca3a324839be27518bbf458a4ea89515f8ad1764dcec23c5452a9b5889561afc5c8c3334c75294f07bb3981b1c9e9a1629f24ec760aae8228a5170b510cd07966d45215089d0f250b35569f0a555b1c13bbc939acd5c536829dd9ec25056305d9e54b511118add43353b88a9a636b773a9a565b0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c100 : Batch (0x2000000000000000020000800409020000000000000000000000000, 0x6104014916900000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x13b0ea49e6e5fd042c6765142cc85913caa54fb5107d4ad65e224f3b84cb42561617e48c9eb284c545f82fd36c3409672913e2fe1255e5247467ca427d925fc245145fd063a1fc972fe12166cf94dc4b247c64c244ee73154aab496a264b51350888cb51a25478a7c94c4c4b53f1112d8889f44d429b25213b594fb2d88a36a200da594aa5ecf2d2731511313e959684f9d62af18584e889e152b2d1e31511396b0c3c62a9f12a4549722e84cb542a57e91d26f2922e1368111fa0a5586bf22a446e24552af1b6ae44f91d4e478cb51a4764e45c8bca494ae5fa2d4b311a93dc44f8b35aae47889bacc58a7c5064e193817ee1612a13697f49d1f15f5dc4c4ee262e3858b9179cbf449dfe9d92d15154d63898bc244f85ca7c2fcf1554fb514685ca0ccf27d37114acf4529422cd6a22cc35f88aa7d922e45ca9452a2aa111661afc4553ec9166b5079528b15f89d788b35a8b9172a509b58afcc913a45572f13e8bf3c426d3ec9569171fab30791d65a78a7d43852c8b30ff3e8b95894ac70a5509e29f0615c89f4554209958b1d7e455922cd6b711478a94a0f14f9fc4f86a27ebe9b2765a9c452bf5722aab2c25152124ee2a7113e2cca2fd50e14da2848bafc47c2a3537fc6d3630ca9bfe4ec90b985885ac45cb0d7e2c4830cf3dae56b1117e18f0b96c5461a2644cff50858972c35fbf44ecc6dcca3947a8941b0e165a0ad0ad4da66173b8abc52b31 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c101 : Batch (0x2000000000000000020000000409020000000000000000000000000, 0x6104814916900000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x11b3ad2a30c8baae862831b93c245992d8bbf4574abcb49d95da9d54446aa2432db0d344ee124b56b213636192d789272ce96d8ea7314a8172a54b8426ab41066cb6c731559cd8f0b2524252a42c8a9fa3f67aa68ab1fb3d5352a2ad8f3118f295f8989024852ac9286b5a586490b55c2455a8b1d081a3a8729a0c0c4b93716b2a35f98bfc4c4de2fcc717458b52222d6ce33eaab91fe2fc4de128aa866a13a631869b19e97af9b42e54a2beb96185694effa58c39b84692ecf0a72b537316497e771862e49d5f8a730c98bfd928b8189ec848891784bac85a6a90c545c833aed161ee456ff5d1625d9051e14a07b4da94b2b94b94b2a75f45485c456a454859fc42e5a992aec31ee26617535f8a5953afbfc85c54abac24bd3a8dc25924ec4b5fe4ee169978cc52a424215428ebdc4a4619fd6a19f297b84547f9ba8613350f112f5761bf56713 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c102 : Batch (0x2000000000000000120000800409000100000000000000000000000, 0x2004014916920000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xc3a9b1b111672929a5b5518ed2c2f51d17a222952f4cac3a0afc12b658a89f0d2958888fd84256ca256b31510b44d7642c5161bf5421474faccaf913475fa44451c72bd85b0d2e0b14a8b14dc2c186c23a8889fa9d5eb0d7f2d28a4e444c0fef34b58e5b5f42e220cd4fcb4a1aa3038e851d53245864ec9159c7c3caa31d7eb9c5ea265cd4d0f7a6e154a13e52af68a17b1f0a2af4a2a972b137e8a9afcc096d44cd3a10bb30e8657e8e2ed5f56d662af1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c103 : Batch (0x2000000000000000024000800409000100000000000000000000000, 0x102004014916920000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x5dabecf18354d8741023c9ba0d7d867908318751968a927511bc8759861368113675a8cb44a587411520ea9b888bd0bd4eb0e837947afc88911ac8c314e61a3ea24ec9e90bacc442976589ab351968bf2ec5f96630c5db54b214775db4c5d9c61ca6a22ec5fa3c0ea6732acebe9b1770ba0b9c6784aac49f5d84193e9d6188989d98dfa17f4754aec2a69a2a68ec33e85d89f619e4679866f18e2c53e58ca0c9c30e4f993689f44d53791527393d18741878b10835d98783186e72cd9d1e39c8bac44aa0cc7226c307b9db3d66f128a176fd8b83dac67620458d879ec3c3f6c227761bdcde5213ea909f61c9c09f2bcb57649d870ba084de2ecd19a2ec6558d14a0c9c618c3a083fa6c52a2d661d53e14a1ade4514e60f233a957609b5da94fe3dcc896aec06d4a1fccd1e87f3aa7c3de8a13f1766acf0a810bb141899870b1c8bf0572cc5a44d62165274faeca3b3cfe951662527b2ecf76787b08a6f1473d9758619ecd4faa6a2a1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c104 : Batch (0x2000000000000004020000800409000100000000000000000000000, 0x106004014916920000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0x10909f8ba52e725a89bc48ea525e496d444756223587712c88b25d7a650bd3c85470b0918230dfb2d508bd1098f855cf329afb0c949292771117a4fe14f2cf87846aec2a6a21834181c74588c11b475a7cf31173a9411251a087b142a594a222eaa0ca487c4457c67a2e8b19ab39490f0bb46cb623712c846a8b29444252a746b3467bdd52d511b1865988d1867154d463a2ec5da3551069a899e2e87b30d7e1c453a359aa98895f15fb89641869bbaa866d0f63dd4ab30fe4b83db0ca53696d106c3388bac451aa994ad42c71b57eea10f5d855176b38bd45397e8bf21e21f95a8ac42f53e2358741848791628f0f667d9c78ac6b30b1318c3b382cac4bbafa34618c319e61d9cb21fc65598c333c33de2b3a883ccb42cd3e67afa6c418cf1884b4c6c313b5db3cf639c45a5d4a1cebb0eec346aa62295 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c105 : Batch (0x2000000000000000020000800409000100000000000000000000000, 0x4106004014916920000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xf11364b55220c3aa3d66b51e23c5060fe9b22a8f5a904969438aac44b6122d622cd25289a16f7282036b0de299d36222834d94827e2ef11eea52a2b5968f12c7292872d8a8d42c7298a94117f1118715a68898c32f57f09044afde315a286909b3f88b529d44fa345088f42d4a1d485a970a6d13b5d622444bf12e455429f11a12f114554a59cc9431438a9d489861a5e22a5c2a041eea578867966cd2fe22a99693458e5222b3921341b29171ee30d7f091e315a2822d42bb0a55d986c714220d4a1fd621faa1b887ba943fac4da22c9d9eea11fa97109a09139da6d02b3166213454e8459054abd969944268aa59174452973867cdd151159bca54245d111d6162bda2c55e2045a349f1e2a1588a95faec454b2c4e162273f26f5188b0c549139d85dbf62eb3969f485913a08eb248ff47ca0a3e2f62635ba82853b306b38ba272d7e88f8afd2e2f2d8482d6674d1664ecb2e249d9e385a8861a3c2b29761d9e172d8894d22e2fcbb272c385cb62a950445528d09d46a3d86a591d17a1114aa6c2a3114aa74a9c184aa3485a744aa6ccac3a08c302829fa9a6eea018753baa55367952c4494bf45365209da3622959cc561e2731128b291760814dc0d7f1d739371ee052d7f75818b37b9d6831d04ba059a25c1c43521e5f61aa57f295a8bd177170bb9da5458c44a2c55e36d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c106 : Batch (0x2000000000000000020000800409000004000000000000000000000, 0x2004014916920100000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x3fc9da9a1ce75cee731509fe0e265f9131ce2c57e590eb141afc6e26a9a8c745d913678c93ac67acd3f090e789ca45d93b2377533227c4facc29566cf162bf2c891083245322451a5154d463a19267a6c0cf8996489a655250d7abb0bb1e3458997a10f67a854ab39483ca7c5989f87a945d8eb2250693af46497e9584cf49e8cf4d8bb0c91931d4da7d0ba082ecf2eb0bb458e759c4ea222e3c67739064bae2e14abb85d4439d764d8f11cebb52d052a13611d4dd459e751929f5490b1cf3b227291ce12a89b9d4a39dd7415ec9446e862945aa7e3a17f5584845afdfa17e8b29a39b1c59e8a192750cf64a7c6aac6da711035889b3ad3ea714ba994baf867aceaa3f4aaca6a3130a733d3e3ad7e14b3e9478aa6d921d51d30e2cebe2ee1715176fd73dc4b24cd1b28b090eb5f90b89c54898e75d8a559bf57a2bf851936d00f26353a6d93550b38f8bd2fe26fd1e204ddb55978b9e762ed598b8a518e9b85c552b31 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c107 : Batch (0x2000000000000000020000800409000020000000000000000000000, 0x2004014916920104000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x4ec4dd874123644e772d29a848cf42677151134c88aa269b1133a840b356aa96188acdc9ba8a8ac4d9f2913e538bd3891d088cb6be16b1138dc5367e91d05ac4488db59e1e3110bf88db5867b2226199aa554941276f1155b5ac63351b36c249faae28b711ed5213667a945616ba1d551b0cf3d97f0fb1846cafc4ef6a91136789121e83619ec1bccf4da948b295091f44c8b8a19da72fd21e618bf0bb4fa862f090b5388bf588cd0a5449941135f96b5489bc5362d4d51d6f154c452b3d25a27a67dc626b6827acd5a97f1d22abda185eb9dfa26cb68b17eb9c2fd362f5324e8fd418c31869739e272d113619293f48a889b0d3a1871352e14da5ebc4fa4ec555478a91ba1ca47e896c5ea2455170c37edfd0646d155394528f15186899298abf6e25913b8a8c38991522aa7a193b44caac55fa6d509171e31521225a296771545e867f2762fe1217606f45a64cd67cee2a39c8a83ac4e5b5f88a6c2ee76fd4acc4508a51e263588cd18266bad3e11750c4d9e44c948e789d9c94d8c5897e19e51f0a9d2c4e254c9b87bd9e8a33ec7290b3ca4949c68b4750a04a98e75f913a0859e5abfa3a54276a567867a75157382759ef1378b10474e92ac35fdb4608c14486f17f61182890a8b350aa12689cac41ac9a66a84e2544f10bb588b11474eb0d7e789c46199aa1c28e71bc61afd2b5f4d8bf17e6f094d44a88f6cd50b3c1be7a4b5063b848a859e3c433c6c96a52788f114578ca57e45a3b0d521624a5421771378c5c19d768eb9c2832923a9fafb0dfb25 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c108 : Batch (0x2000000000000000020000800409000000000000000000000000000, 0x2004014916920124000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x9512954892a8418d1aa766896c4453c9429de3312223c65aa9142a59636ac5892cfe1371f88d1b8794c98d4f034d888a55761155896426f1594a866d204bd1318a8bd92915496764f48d266229508d89846c4489ca67aa975b9c2a67e0c992aa4898b51116aac662954dc2c408975e8974a8275367d11e4baf44948aa4b473188b11622ec23f53b312ca5562117112542247d4e83e8239f42e7506b448f13e99d1657d450fa4283738a04224ce1ace29d4dc955257c929d449498bf4da57cafc9503291e21f6523c43396a9eca40be754e84740c95360cd9299d16a91fa45847e6251e2a973aa5542c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c109 : Batch (0x2000000000000000020100000409000800000000000000000000000, 0x2004814916920000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2265e9ec9d966ab25ec305bd3d528a858cc494b0d66282c31672f878546c6b38b87b08b58ae4255aa22eb109788a6e1169d6aadcfab316e9b18b998b31aa95a08b316625d2b41af8f197b0e26fd13b4a8598b35bcec75cbe1e2f43ad4eb7161adb0e262ec4a931449313e95115dc8cc423e76255575b39ace2f091317391d22ecd0fa22e7d5e89d5bc4c51eca4aa6f0959bdc89858a3c54a0d720214c21ed6354d852a8306f5496729b3f26a2ea98a54bf330394a8a922c9aa55e22546d0479ac4a97e9ea922ec36341ae5563540f27b12ac798aac11d44aad522ac28f5198ccc648a7a82e75581fd3de22134f6ad8d2a832b60b173a569f134d84bac440a84558ea28421aadaa2669d142770d23aa5ec29528e25451de28b2ae7e067418ef4fa6853eb6f11211ab3a972f1a7d352ea913a152834b8a917213a83b3a5c2ad122a333a786784d1ec203e92d2f4f0e22ac733178af5870b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c110 : Batch (0x2000000000000000020000000409000800000000000000000000000, 0x2104814916920000000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x24b51094cde2ac309b5385eae61e0b94bd7a8b26c1169d3facd6e56c166595ecbcadd7d862dc7d2ee2f090a73d84aac572132954d81ed2abd12eb716e9b0849bc1fc63a8ac62e44419d2e4d9169d13a2bb556e7d598b11d4ab8286835f9faa44a9313a9312856e4755fabacc2cd2a12a972a42625925f574ba7572bd61bf42256e2dc5d56f290a98b745cb68a51553a5c5cfa16757017d3ab392861e7731aba6ee74dbdc3343191c3483f57263c59ef310eb4e9ee2d63302b9f92f9b98d4e7d4587b98caf84b98d5f9d9b53604a66e9d459fcf75982e6a35f24211f579884deaeb757cfa1519ed7ca775a2c57e52758256a35798a6c2af2926deeb373828b15c19fc5eebe4d51e4dccd870322e2c572254066e74ad3d3649cbacfc496829512a0a945ade7e1528393dc424858cfe6293af5870b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c111 : Batch (0x20000000000000000a0000000409000020000000000000000000000, 0x2004814916920800000000000000000000000) :=
  ⟨verifyGroup 7 7 11 0x22a2533d0779297416f7b94cdd420f72925225c3d375a9554c42549a89ba0a46a3250a0adeba4dc60d06a31104da06be2d6ce19f5f2c367bdca5cf0306330c24af63208aded51b0cdc5b951151b0994e31950c24a893f4de32545370c39fa6e6ac6542fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c112 : Batch (0x2000000000000000020000000409000020000000000000000000000, 0x82004814916920800000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x489dc4d9573da54515fa7d2be576cea0a8b9121239d6e2e33f7ea0c2dcaf99c974483919d162949108b52952894190f212355fb2d1ee12a7b4dad45e24448a6c9716aa5097245520aa8952a0c3e86d52838a0d6aa13b8fd4d475d7c4b62365103afdc45770e57557c9dae6f3d1163544eb3c4baa56a3ec64c78977e85c62f8f7b8fd2c23550717b395d2bf7b2aa57e5367989313dc5b9091e2f3abc444b90948873dd4f754ca42c52a2f4b54bc5e7a40c46de7112521fa79e16aa811fa3f5096aade6e3cd650d57e9e75f1fa798679953a6ac767e2f49bc245ebdc4fc819bb0c1aaa9818bd7bb9c818245cf03159b3bde4a425aab7a094b15d5c57fa9ad7372a23f58b87a975f0e709bbaca6062de123c50979bacaf8e75b8bd1a52e4a47e8fd2ed7d4e57caeaaf6b1162dcba3ddc40db57888f394dd4ef5b0f188cfc7b90917afd969e23ddcf31053a2daa12e815a85aa74971a9653e83da2c88a74283656a9099aa9c2f66a9732833d063d99c0625d1f8619a492974ac672e2b0a78d8e70afaddcf412823053115fc5d45cf1d19e30c9e8baa90eab773c4443ebe5d59e25c4bd7c2eaa440a6dcf29819192dc4bb040ef1973af40489d53a20543193b85a92a4ec6506cf7b8950ce5053b190632f4c38ca5c4ed4faa860d542956f619b8652dc9d8759a9c632a18489b9119fc649a861a5632977e89889dd5632bd3064fc4e8aef388b0de24505566f298188c92f3b29f358493502f67f5598cedfb15 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c113 : Batch (0x2000000000000000020000000409000000000000000000000000000, 0x2004814916920820000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x4becf03212f310f5e84ea22e7818a5c64bd79a0c25d3b7f9ee0a54bbfc475193a92940bdd529b13a4a4b3b9e062f440dd6a521e8d12e455e66b45822a1752254af632f3418c121e6d3dd36b716e3cceb6a84de22f3679091fa8aa2c4266a426828312e5050645516f121279bad7a157739ec87a2c5b8e7318b10ceb73d8b760a6e06a70f145806e593ca3d3a1747b23c1f4a6a50793291eb14b84dd42770489ecee9b16a0ea7f284f20fd53d43358aa3c488a1212458631f4a6590439fbcd1e19e591512c94d3653c29e57858c73f39c4dcdc858298c72d8484e975fb6741a5d2a25c4bbfc8c89ac66ce2d44cd197fa84448ce1166f4a89e83216679ac8a1ff1b97d6c7f88d0d6a1418831fe04937d9ceef1285163cc2852a774bcfd52129afc544d88e9752eb522a4551f0f08f4e85aa5cee11d4a6be8f6788ed4662e781b0c928f17e8419de167f814b0b30ccfb39dc8599f274a90b08ca8612cf10967850a0d4a42c41cb552296f1459be2ebb (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node133 : ClosedState 218 (0x2000000000000000020000000409000000000000000000000000000, 0x2004014116100000000000000000000000000) :=
  (branch 107 (branch 140 c87.sound (branch 146 c88.sound (branch 152 (branch 74 c89.sound c90.sound) (branch 158 (branch 74 c91.sound c92.sound) (branch 92 c93.sound c94.sound))))) (branch 119 (branch 121 c95.sound (branch 85 c96.sound c97.sound)) (branch 101 (branch 140 c98.sound (branch 146 c99.sound (branch 131 c100.sound c101.sound))) (branch 131 (branch 92 (branch 152 c102.sound (branch 146 c103.sound (branch 158 c104.sound c105.sound))) (branch 86 c106.sound (branch 89 c107.sound c108.sound))) (branch 95 (branch 140 c109.sound c110.sound) (branch 89 (branch 151 c111.sound c112.sound) c113.sound))))))

set_option maxHeartbeats 18000000 in
private theorem node134 : ClosedState 218 (0x2000000000000000020000000409000000000000000000000000000, 0x2004010116100000000000000000000000000) :=
  (branch 122 (branch 135 (branch 144 c79.sound (branch 140 c80.sound c81.sound)) (branch 140 (branch 127 c82.sound c83.sound) (branch 90 c84.sound (branch 85 c85.sound c86.sound)))) node133)

set_option maxHeartbeats 1200000 in
private def c114 : Batch (0x2000000000000000020000005009000010000000000000000000000, 0x2004010516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2669b9674be7e9b548b9638a8d053f13f2cd5d6713135b19598a80a145a96c7514564a2a2add5c52d4b25898a105cdb6871511e29a81a8cb459aa60e25c3c843ecf690ee25d1f5139a2c4b8731d4469699a9751e11b4d0ba25cef354585525252c3bd466a5f40a84496825172220435a155743ce6b37ec5c1674d09d9f567197d93711550b1c928814dace0e8e84654310a4ecd5670f1595984b6a2c325ab946c1e2ecf1335590f11e44cbfbf5160e6fd55c5d6626c113459131524d479bc4aa7e2eb35d89facd2f0b394c1c26ab315159c662f0f67b546789b5d8cf136bbb88c30b932e0f13061a6e262ea9513dafa6d2783c868207563a7a30c0ef6961ae62efd15b618f767c666a113a889b99aec479365cb0c172c37e854b0e66971131727b5d88f03ead5529b09763ae5873f24225ca763b3e3a08d11afd50b0c2eca288d7eb0d424dd5590a2c4d99622c659f4232fd2ca6d86a911333d4254465a163a0a7a8c744b897a2c65fa156972335512f4556b1e52ff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c115 : Batch (0x2000000000000000020000001009000110000000000000000000000, 0x2004014516100000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x45dae08f93c460e16d3cc44b08318a66d4dbed9e234a78a6a358e6bbede663483d3467845bec77d358f5509f8384b9160be8b63cedf76d8584fd8f0b3bc7b83da349f7fb5c4d8d77f8e318eef85d54a89ef258ea942ee0e3ecc77994d31cc4927b096d2db3b276aae0449d8f6190896c4c93bec54d8f550c725b079ddb6b30b8a8235c65c559121bad05de06f90bbc528964fcfc31c37c85df15aaa330b089d554a18f139fbfe3aad16d8388a84ba15c6c7798c313f272ab3914a31ec283c56160aab1e273f0efa681ed2e85aa861c4e4b6907fd550b198e89731c4b9864f51b1509fa5a2364f85a6861d36ba2ec9c8bb3e9b6daa52164e5e64fc79cec7f4b86d1651a39cff5d8ff658e75fa56221651739cff09f5a5c611ac77d842b8c638950e5c697aac2e6afd28ab6a9a1bc7fa143ec7fcfeab4717e49c59b8de74d8c87324e1ee9f4d055aa83d96438cb3859ca56220f60ff113ca5c2fc2aca642dc69f45855c2ccf479d42b51e2ac839951a23455a3ceb450762ae161bcab7f885dd53da0889956ff22f410fb3a8839947187faa9d49218d6115e1f2260737ddb68e0aefb44ea65320f3d2cc470a9596842d2e8d07b2167f9e52f552160c719aa9d4859de1ee2d30ba3c668a44c4b8e427439719ceaa858e90f1df072b244488c84858b1e06224456b55d35f61f71177d5442c85c1c53de6fba38599bcfbac842ca642d574f12e11f2725d3f0727aef88d84a7ace25e17198a80ee3961c2c12f0b55bbc49cb38efaabae2223e2148faceab117e88b85b8c8c82fa2c71a7c4f83f25a8a94d56978588a99515659d3f8996cec23c55afcb3a388b1c69f6392d2352f4f25e039d1f0295b68bd9674b98eaaeb88bee6abd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c116 : Batch (0x2000000000000000020000001009000014000000000000000000000, 0x2004014516100100000000000000000000000) :=
  ⟨verifyGroup 9 8 20 0x1765ed64a683acb479af6b3152d242c85bbd7b1d03fcae3fc8e915eca41fb698e91d16d1e74d8a9ab8ed640f3b4a2c529367d8aa3b2909b7786f216ef5f87512e39d226f23aa5638859fc859fa8b64e149cd74da02ed4b2d8ad652a25275216ef2d2fd5e90443dfa1217fc1c8f863a3e4f0b9690b3ae3a0ff8391f49e172d2167fc745223612b2785cb43be167fc7483791293cc529de2944585da94db5989c2e2a3bcbf6aa844f9077388e913226c794a4444d969b85885c742fe0eeba3865865c2e3a9b20eeb648fb12d6a89cc4dfb077f964898fd94a3a17a611747dd1c739f683d662a1fe9122a9523acb0da27cfa4ab24bd2091d43c242ff96c1c83bf48386abfe428e8a42370796a3a41bc8ff0fd73afccb5082ce0ee71ce3f5febb0e78388ac1e8e43d077faf48a91d4f97e07923536970fa3ed368b5390f3fd56c92ccf43be2642c9fb243fe268bd05fa32c8b9139fd043dd663adc67daf47db565a17afb096cfcacd16270b8ad84598ab1f6b35f99635c3f566bf32c45d22bd3787dc54646171d35e8e0ab63b5ccb7fc648b87ed052a8e9156b8b339c3edfaf31cebb528d707f4dc1c7983f6268b5387e9f68b63a959325 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c117 : Batch (0x2000000000000000020000001009000010100000000000000000000, 0x2004014516100104000000000000000000000) :=
  ⟨verifyGroup 7 7 10 0x13ad71e633e1e196cf83d3433e1f350850f392a069a2330b07f9ed64da27b5913e3cd362ed034d3e8ef1770b10ba6c1c838c779a532552c5430de649c93b8e162ba4568a8d14561a153d1e63cc8bd1587259488acf48bc966afd1363cc952cdf6096bfd16fb11783acd8e45c2cd3a1f5169b22655abd7ed5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c118 : Batch (0x2000000000000000020000001009000010000000000000000000000, 0x2004014516100104100000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x23d9e8a861842a3d96a93be3ab51e677b5438d4e23d66bd1138e8c32a28bc753a1e66baa47791e9d11d079e06c31154a6c678fb1770764a7d6a11eb317e1771359a6c20ec94dbbdaa3f483a42791fa9094438d16136bb18847ad4838fdb4de439548a4639864d888c754e10faeb2447936c36b879b1c63b0c9b19e27c2da2d8ea709b6488bc3d86d7c885da6c6493e324c347b8c3ce223de3ad7bc90441d6619efb16707a6832536d70bb1871559c1c64a76fb88d854a3ac6a8eb1fed5679155ea9c5e936ef21631cc3a69d61e6bd5384eb0c53af566e304db0d6ad704ec5e1e7d87b4561642c850c37ea1642e9a7b1224d87eb553ab3b58bd29c6ba3c0c385abd7a911669da38aaaf7133ed0b10f61d34eb1361f6d54eace22bf8c9f483952a0859c1cff227850738397ed59690726abf32dfa3f483afc17b591af3b7dbce2a38c14e7b75becff1669fbf4898910bf48964548bf7e9a4f62f4c90fd89afcfad50cb7e9b42342a781b1a67355e8ff7e85e9df0719efb3fc73c4dab850fa3cdae135c1e047d9df5975827df65d5deeb5e9fb15888f307f59b3c5d96cc90f36b981576221de6ab517e79bf44445454a33cdf07598af0f789a6d7e2ac7da0ebf25ec777b564a25a7fd1c3fd229685fd562b3b17a28f452aa44e8b0b5f885d55477d8bf1df3917e2fd667d085d457f2db8b546a8579f4a38bf28f6d3ee145fb565a2fc2fd5f692273f27639e3e2fe26b37ec447194f7d8356eb0ba29151aafb758cb7fcd63295 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c119 : Batch (0x2000000000000004020000001009004400000000000000000000000, 0x2004010516100010000000000000000000000) :=
  ⟨verifyGroup 7 6 11 0x11b057bcdef133fc16675c1e8241c226b91866f4b861c1d3f717fc842b2564f20b26f18c1d8658d13113458899bf6230da3a38bb64c1dce1cdff2915e177598389ab9e1f1514e0f32babd2a44c2fe0e41e26c304bb0d5239bfcc615b4fe270728e27586f33d90720e3ec96c1d5f3b15e5d8c383bfd3f11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c120 : Batch (0x2000000000000000020000041009004400000000000000000000000, 0x4002004010516100010000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x20c8b15a1a53a8f16622e8322d4a5d2528cd3c3f88b5288b538a50ee835d893c5c939173ecb7115989f3fc858ff14b47418f20848fdb49dc650241d0f20e8ad851934dc449e161a5398bd0479a5a1d4b37d88b18dc608152abc93acd0620c4089f5cacd2f11b3a54858c34e6225362a45c9cc4442a8b15bc879a2cc3222ca888abd733b176ff8c830dff195042e9b121677baca6632f1ce3989122283d85671c645d674557837a7441a9e48abc859178c87183aa586bf232232ff2770bb88af16bb68c71538bc1ef33900d68b2eaa5861754b31a08a9ce430cf65b54a2720ba9d42b0d2f5b0af2cc4e4f6b9aacfe2313 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c121 : Batch (0x2000000000000000020000001009004400000000000000000000000, 0x4002004050516100010000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xdf6d8b8c3564af89c1c7dc2c16657a5485a2e261164f9c451e167fe348588b1168554859a5d039d83c84598ff538b31fea724297408fb94c6441857a46da41e622a47fa9e423cc97a5285b0c4b8f2ff8cd347d88bc3c57c2d7e166bf2547d975ada9b611665a5337d82eae5c63ee9630d7f6d8889f29cbb1fe42c7fa16fb2162cf4d7dd768aaf08795ebf4b90f59b0c3fe9a21eb314759d2d2a2734f2c33197ae6333514523c61a5d31056677454a5ce11ea561dec8b91798861c9e429f838a6aab3b26a29d66147aad16b2f37d8bb08f20c9a8e516106955d87b25ca3a7e4ba2d8ea51c645834a5576083459ad869f1760c335d14979f6731714be32175c3dc6274f458418e72771abe164dc9dd3439d2a18d7f69216718e78c89db9e275d0915693152935539e442d11a694321639e533baa955071d0c85d3ebb3598dd473931263355989f29e5e29c635fd8e1f151c65455b898af7d861a5c47888a0d4abb7f885a5c59ab2216afcb8af22a7415f5b798a50c75285757e0e16959c8468ff1870b3ca5c3ed7657966232ff42ece2bcfbaca54bf39861a2c8590b56a0c3897641d868d1c64b841bec52b8ce641c4b84e965f6b95987318483bfd762cc7da5c719dc0c2435da341fef33eca68357a553e2263cd1671abc838f32b2505e71789acdef2d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c122 : Batch (0x2000000000000000420000001009000500000000000000000000000, 0x2004010516104010000000000000000000000) :=
  ⟨verifyGroup 7 6 11 0x11705b1065fb393104bd8f1f4f61c2c5390b55bbc9d939b6a7a2c24c6d2f309d98de647d7e2ceab117e91f2a35512b270b34f92f61bac8aa3317878ab116bacbc4a88b4eafe16e322a254a5cbe3223620e97197f89f07346a5c27d9f71116bf10f7ecbe1633c8a90b5fcec9790f29c8dc7c30f3b9684ee069747aa91f19e166954fd1edaeb15db8830b6796b3d4daa825a9567e2541b6899a2abfb0d3e22fb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c123 : Batch (0x2000000000000000020000001009000500000000000000000000000, 0x402004010516104010000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x5f8bf71c3e17310719ff5542c64a2885c3eda2267f92b558cdc4ae8b313e27ee244c42a9ea20f295aecfeaa07f59a5ee315112a7baac4e723ec2a69ebfa6c444b88307daa52e096834e9ee220f29f2328b0834ea3c2fe9a2a471a76230b018ee29f274f289bfcea44d5911f412267e8977bc5c30d1e4b9210eb4113e4b85f9d6634da3c2e8a41c1069f113a998dff8528a41c20eaafb7f884ad9071c70bb58a9c2eea45cdf4111783d643a8a5ce541107ad8e385d84b211e2fd3a3ac92750c6a595ba98731d4559ee1659aa8ab0ae3fd0731abc319562ac41d3e631c675b3a276107e38ceac7c2c452a107a59e42ce0e11345b1e1654d041871783d6442d561570b3ddc623f0b0a3d2caf117d84bce461d04638c74be4430d527e8fc9c90ba0d0e0f6d0f7898fd3de2e2ac2ad2b41858e31ceb3216216efadaac42e8247b0c2ccff83a22671ee4ed5983b3eea3dc7da2771113839078b8e31ef2744e174120e38cea3fe2711c2d842568e44dfe24f1185d554b2d03ac2d861ef0b778f317f0b09f4f448afe9b11718f70aca167a1ecff2943cd5242c7b3a90b2a54b4faacfc4e87ea94f33189c748381069f93bede615e9dafc90a96161de8511379cc4908a3d56630b8e85152a1669598c1c2564efbac95d1074acb49f87d27efb3c8fb0a73ed3d7f4d12d2434f8590f12da3aadde0af2171d4890b4acec116254ce794fcddc7550f37190f77cf62315 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c124 : Batch (0x2000000000000000020000001009000400000000000000000000000, 0x2004010516104110000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x217131c6253157da9c7d8539c52783acc3547b23a695a9274c8eb53885b0d1d54afc5f8b304babdef133fe5a20ee78a851d0777dd441cfb77b54c081553f0f718b8823a452fc0badf73528251d533e875bbdaa14e779332a30f57ea6eb9ae149a87dcd43ec53c3d3eef75c562241c85bbc85a2642d4afd0ef8a82cceb8ac5e0e3cdf75921642df614ea53bdfb3598a542769d2229f57879d14a684a91b39d1e6aff538ab15f11057c4d7612eaf55a55de0af4e8c72bcfd54c4c4447dabde6a71eeb3111455223f50b222b357a55c63eca90f654a3c3f5ce9d10b2151e06755a2c8ba1eb34eb0c4451d26a20c8b94cc5521867b1f60f773954f6b3578e7445152163f68b1d10b8e898c3d873555a4488a2a3f4575989ac2c970f773acd5e9512a0b3a2dae2e4561e2bc5488106925ad48eaa52ec385885abdf67d5fc64858fd0fd73a45661ceb38988791385aec1ee6f8e90b2168ad854aab7791517e6322a3fc7fcf55e5fa0c8997111a52bf41f642d57f84cdab213192d12b3112a4c9ff3d73aec8b84ca0c52bf5ceb38392f0a6abe3229410646c864f4d09559cee2af30ab8a841b255e4c43ca531507990961a0cb54b0b29a4642ae16a3aa7712322cf0b90d365aff7d8579590d74d7d91d11d20d4b137ebcc87c5c48a2a11345b1d795280fe952267952cb515b089f1222267952a2cab0832ad22bf98c2dc6ad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c125 : Batch (0x2000000000000000020000001009400800000000000000000000000, 0x2004010516100410000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x2b4a71fa73acc08363ab5762167131c7bbbc809f72755a444c880a642660f1745862a052a216ef1744c8a17790b2ec55560c531825a7449d3a6380a0426481039a7503178082758a811fa9983b9d66af1662d4958590b0a18aace7621680b9c0b583cf63e2d6167b10a24445566c7368732154210afb42d3aab07b5390b55b26621570b0b585c6427eab1ceb34e96a2cc7b8e790cf48da17534cc063a0815092a2b33f37c2c9788b5384452aa783853a55ee28b4f85b9e269b11e0972b8d68f5091912f0141d5e2bc628813ea844c82f88f23c05564c50126299059a2a054317458205159ac04446b30722e1322668a544bf8fdc7d148ed2c97178084ed660e570998981a4e63f4d73580d6c264938a28f8b85653ac583d1d66c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c126 : Batch (0x2000000000000000020000001009404020000000000000000000000, 0x2004010516100c10000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x106fd579d69508b4e8fa89083bad2a20c9d8998c505357587924a7d13b3ad2a282eb44cb60e117578af9aa760222eaf7eb9c2be324ee260b615c641366fadc4ed67d91313611c15ce55e9580bcc8995e24a893b857a551e2248b10622ece9505d47a0f133788f2830711f1311643c794a86743c8095e273b11245837d9d2a15b45c0627177389dc4c8abec4ee264e52b0179a945284ea9445677138085122657d044d93b2913a44c529ccce44d5f3b8393b226a511552bec89913528a513a9b4ac05e67b0f34592e19c6f04099e261a5061c4f337a2c975490711780a1e41e7a79117408949a48ba04f24047aad72937c4d3a26b0112945c8422cde22c6f2bc4d4ac3044c460e20440aecad9087da9406f35c1c41984fa3f493893c5c8b010df0740abd2a9f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c127 : Batch (0x2000000000000000020000001009404000000000000000000000000, 0x2004010516100c30000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x27de68307b8588f296269b0f34587fb9d363cd3e2261dcf2f30e624ae7216433ca6d4aad04887b5498dfe1eea925e4f5fe7b91c4a8fdce4bc9793d27a83a55fe9b1fe837d85107b94c1c12b0790bfdd6117130fd3dcf6a922a26e5e7ba7c8091946846a2c7f94a7b50a55e6a712fa286905b1fa052a4051f3fd0611ae710241cf6a907e4f44346a562627c9d8a789895095a2c044a51b1341a9411e4b67f13549ede61ec8bc1c3dbfd3975abc4b80de473c90b21745419293bc85162425d4f835a3c9d25c2a93a4b97480a273911a4b88d25ca52e9139c84683d96652a110b41a96428b0d61ad0611691081235ff2183a7d5e1ac174ee53643190999a62211622d3e6b10a5d90c1c224d61acce0490b9299ec1c20a6e674d88b20c41d3d5f1354b0c739221feeb0e61cc43318ff75a352a1ce1ed8e8d07b7f81ece6ffafa554e484898897fb1d5a0f2830af22477838858ba61106379073d4ee7990a2c468d21bd1214c7d1bc773c87b539014db1c5784d4d857d9c3b9134195e2e15e16c7ed7d4eff0ee2031f41c5cc69552907294928eb34a3c3695a3ac2051e295171314a951882be268f0f65290761a2cbb7b0833a825506750ff89a067e44ce7226c35291912b210a79fc4cf74f18644cde204379026d4d82a9ed1e1bc37944489ac52a550689548810c983a9453a34204ee3ee5e5d1074087f8ff61c1d1a3ec30e2259dff079e88bb0e5e6b25a48883cec05996d8e0e3d399173ec8b8fb7fcccb6117838faff014cc32d83a02a546a553ebb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c128 : Batch (0x2000000000000000020000001009408000000000000000000000000, 0x2004010516104c10000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x89b0c32c4441a631721622642e42ff5d966ad14a12aa51137fa65761e49a97461aac08b3eb0de60fac38ba044d4da3989b4aa642271d4d844c7447e62951e622e2f137ea95660973ea2c4c6169b1166f09791d218e8bb26d2a991069f24e42d36ab18723a4869abb2ae1639c1169090cf25110b44cf24b4da955b01009ba6a7e32ad7f8f314e5d91956bfc928f3938bb2324665aad7fd9c03cab5572785856c2e0288d652afb13626d5a12d21f31528469ce430b55bbc0e47fa348e84594d9e9b5d91320457e0283a26796191716c22e65458e489a3a9b5982266b7faec83929898ff4bc61c4cd69b12e4a626b30a58b89b7fa555213e9b2ac8387e9ad364b91322e3911e1172fa2cba8d2269b5291755b0c83a260f281186a3a2c529bc2538745c4e2eb35085d8bb2bbfc484459bdfea527c22c6f8ba1e7daad5af5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c129 : Batch (0x2000000000000000020000001009400200000000000000000000000, 0x200401051610cc10000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x9523a9f09f8e913485fea510627f138e94d7faa4464979f53e2ac11ac9465fe634a84751b9ea7c878311ce7a4bd4a13f2f22626a8d9ebfd32958088da247e9ec8796c1122189cc68d01a98c908c45b7fa7c2be9aa9a6b15331a55fea909f8e83d9132d91b43cc6957fa95eaa71fe8981bd4b1311a6b11a1dc6f369e60229713838ff14f010a5858c7079088320f130fb107077f9ac488ff7a8630837fcf60e8d54871031c1e5aaf202ab04498e821134795e10790c2ce657053ccdea634cbfc809079683cc847fac32d4686303cc6cc6994da952aad0a58887d07967c445782bc33d4506953193f171411253cced4a20c4952b3b5789da64578eea911131a6dd6e7839131159da1e23a99136a58fb9c19e99578951354abf54b17808cf20f2907925532106950dea91414d52afd52c5deab3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c130 : Batch (0x2000000000000000020000001009400000000000000000000000000, 0x200401051610ce10000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x79a7c7da9c445315293b49c12150d56520f6a99da4eaf1315490244450abd3e9b838850da39c3cc750a9909f204fa1e413536954c84ccf56aaf01f6a31d484f24aa960241d1d21e233474d60213a634ac5deab32160f220d529b2260a53ec85e70121675bbd5a23a8b26c52bec3990b4751622207326a5c9acc616a54a9214dbbd563bc7bbec3ce02af22a79830a3446dfefb458ff09d8388b41dff1322a06338a5602f34dab44584ea3e957985663688a55f64448e895a9c6ddeab53b241120c644945169f5291315b378a69be3a898ff839ad522429f13e9702ea362e4be428b05d8baac9a84bcbea21ac899fa5d1ce3241d1908ca02cfa5c5d1648517079809fb2f4fabc4088d13383c4c9e12fada2eff243071161fb454f60f1335aa54222633e4b1104ea2d5244c89cc4fa4842587e92d32083bdaa4fd37cf5432922624a90c1c57eae5149eaa60f13948fd020cef4badc4e2ef50a551cf223337898a525ca891d8c91d9acdc529350d71d5a9132d26b4ec9c93ab249cf3477984c9f48c8a58ea2c1ac34a3e4e9d272515425053a3f54b138bc0566c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c131 : Batch (0x2000000000000000020000001009014000000000000000000000000, 0x2004010516500410000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x9ebf42be0e12b530f654a2ce37d9539385ac843e9ae6b176959da7c116b5a4ee3152d7878b549c49e9aa384d9f65a27d139eaa60ec301fc7598d2b0f5d80baa50494dbad762a5870f14a0ee95152bf75c7e024a44f91fa1cec908bb4abac4d89b5fb0e0e2a4a0a0eaf0633e9414093d14e958393b4b6029b14a43d2d54b0e26e71138889b11aa70a74fcc646c444a80d70761d34a220e41d1ba6c844869a29c5467efb13a5d95f0731c44fa9f21e419293e84ba7f13197073d812311b898d3e09b9089b32b2c90a7c5a12a146e3210d31112e2ecf7292e84bb0c30e2290c1e9aa99e8618358af173a3aecc707888f78da7c8891144cd22ecda12e9b097888bb22a54ea19620d5b21a6aa65aff1137e82ce97acd143decf4128650c49ec359a0c1caacfe5a3f42352e26c4bbbd5a14183b2d532db891509f37ab444cf637aa44f883a7dcebb056cb626bf1962a5363bc4d8f7b1a7ce6af9d8a928a22697b6c54fd94c2c3784d86918d4a8b0b58a8ff0b311aa9ed4e4448990b14b1345b0c45892bf44fcf74f898528479ec832d7babc534f6a754bcc0c67510b9690b23cdead5f89109ea93ac2451275a2d5e26a9727c27e2a83835a0e8189abc4fa941dc3f51745928eb3588325e2625c839354088b1fa973aded7ea9618eb08b29a249689523e0e21f2575aa43f5061fc8e254619c88b25a459e442d061fe1e4da57122633fa54a625488889a6c9445bf4baa51863f4d604731cecff4aa7d7717 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c132 : Batch (0x2000000000000000020000001009010000000000000000000000000, 0x2004010516504410000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2ad2a15ef38084a89580c5c80a4eab11142d1344b0dc6255ae17630dc731085bdd322ac61b5e4292a244c95629e55a3dc60329ec1f58e993caecab53c063aa50a74f888b5cacc6d2a32c4dbfc4d84b99ea965c2c2430b77a242ad2e54455bbc4f95627d868f7181367b5489b4f9c54e15eab09711e4b9f447bacba3fdeea965c063a23c9513e614b1d7489528e71af17b6c3c618c38b9116591777c1c79855b5c3cdaf3b88bec9e9179a85a5de13f5dbbe5e6b8ec064ab51154f8474faa90e783a3a475129d0c38b9138e912a59284b616cb057aa5e63bd138ea9c4755223aa908354abc41d52c34eafe02fd089a7a4fec2296032d1969ece4556721371309b3ce2701156a596d0487ca5fa14d53c0418f4d80cbca1a0e2acaf80c5c15e9b83831d37310a74acf49e895a2dc602e71963ed5e113b6d654a1f67515d3ad64255f60b69b5335963a96630b8a84f8bf45c3c1ae9f83bac71aac7d88bc069a3ae82f3053a6d2a41c839d652e7928cb226fd1362ac4f84f51c3fad662cb6bbfc1acbf718ef55838d8f138a889b2c52b8e630b08b5788b558f74f8e31d6bf228c713f7baac2ad3eb52b275c54da2ac71854d4b4355b1c2be634d863a6e162b21df4385a95568b21642ca71c632dd7673e91b0e3bac2e629f9084f92e7d0c71331335a6c4f89f6597eeb54c063aad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c133 : Batch (0x2000000000000000020000001009080000000000000000000000000, 0x2004010516510410000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x45cb0c452a44450e164ee22955c9250a7cfe9a46ae44c66a2ecb9858a781d9e41fd2e834fae622957d89aacc4a967170959a8b31e69af380827d1a6188920e42079a0d3e5d09f418fb4d3c8b38834f8a7a3d36f37bae44ca361222250a6326b43484f2644b18a95c9563f7bace3aa512a61833abc7f5982ce2e0b946a555f35808a11115c95f212cc20d5e8593d88a55f611f88a55964ecc30a194a765353b93acc40c044667623cb3948a713f485673b88bec8389dc9c53a4f0f88b2e4a0faa50a28d08d06247a96e2a90f375a9c38889578b8bdd4ab31ee18625e5e5d2027fbdd52cb8ead412b011434ac666a14320e8d13f354aaec8c8a597b0c87a02228ab2032fa690117612da59e5874d52ae4256023dd014c8f714b80cd48792da88f7a694b2a30f9a9fd4ab38b8ac85b69eb38cbec30e2eff1ee2945acf6430794813ec346826d66ab235ee2e4b35a91f047d2d8622d5159c5c92935938a3c9cfe4dbdd4b011864fe42019d2cf2c329c23290a6d86b963bfe3af5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c134 : Batch (0x2000000000000000020000001009002000400001000000000000000, 0x2004010516590410000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x45c3e879b1e631d22e2b38522e45c4588b3b974ff438eacc8782ecd62ec50a891ab98ea1e2e49f43c505162e557177eb5c988405365cbfe3a179a8844b5e3a26f9194d342cf6d3fc3c175660bab38e8459de6b0105f265162db2526b4d2ebf62ef512e25d422e410e02f508e3bb8c3f4bed7458d71ff3f1ae096b90fe7d0f38e929859dd1635d36fd1728783fa2e2ef56395123625dfa5d1420289fcceff4dbd4174fa18c5d448214ef3550b8c7f9fa3f5c6d74fcbc21683cb682a584591d07408aaae48589b36cc42e4964d826c92b90ae4c8bad745bf494a3a1fcfd8bbd58e1ae8b1ce9b185af9079ba7e57111ad91d9891d4566e26f1d45e827f59c4c2ee0e44c88c1d16117116b8f31e651cb983c4566115ac8f35d6d67d35c7f955898a190b46eb34d80ae63a12d85a2d8a11a41e5b41137ac8b6a6dfe2be9b89c75eb21 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c135 : Batch (0x2000000000000000020000001009002000400000000000000000000, 0x2004010516590410000001000000000000000) :=
  ⟨verifyGroup 9 8 14 0x474d72823169642d6d07282282576a6fd9c8505fb51bd885089a0d6e9642c3f90b1fcce6bb16428b1161bc7ea2d420fd7993f859bd1e1ff1d142fd6b93f3f4aa86d47c757223cb908f8ebf5eac70c5478d7459014d88b9a48ba84ae0fdafc7488a02f31530934b41c5cfeb3117968e70fdaec5e823f459bd49990a511ae575725066317216f38e93194aa488813623155c8458de7d11626e234d4b488c958a2ad0722b0f0b98ebfdae12d83a52555318ebfdea2748f0f594a843f47ed4e725455ba58318a12f95952e72831ae8391ef610b8eae44a5fef521688b16428b006ceaa10e3285024b478f54db1ca09323150620c915794b0de3da9eb907f3f492a7b15161944fe3af520ec54daa47e9117993f3d453e3afd2b8f544488bccfeb38993c27d1a4b88b08b8b89754d358a0fd8bb15ea31caf0fe45cee11c6f4491545d428b11a2348eae4fa4046f4490f22af321e4050fa6c5d429f718549f47fa4a159a6c3e2e3f4929f48954a2c26e7d1d8fd71a7dae28b1d0c536d04a294542dec6b8a0d46b74b0799fcf51724b5eb712281fd1eb910b96a84dac70d7459172b8890ca631e67b048bf4a28b3facc62845d67417e8d70d74b880a2566b98eaa6262225348da4e1dc7988b989f6f31d809eab311d448a122e4a7ab5c4f90a266ff44cac820ceb75a6c063a475eab9111928b32166f8ab16425d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c136 : Batch (0x2000000000000000020000001009006000000000000000000000000, 0x2004010516590410400000000000000000000) :=
  ⟨verifyGroup 9 8 12 0x2423f55944d21358fd10a3f4971726b0b5faa48b8fa45e4a44c5a94d54bfdea0f6a9166797e89d093a7602b305aa5cba42c3fe321de025d5487142d018bcbc25c4ead62e0ff278782ec652904d0f24b4bc5e16bf9aa044781dc96975a8a10973c9dc83578af0a18ac2c358772e5420ba7757c5d164b49ea17210b980a2a42cd7354fa347e8d72b30706583bfe7a0b533a6c5aa743e84590759cf53a03dbcd669dd69162613a13a4583acc116e3599474f4b583aa57e3f44e896acf5a450fd548a99093c4d8834f88cbf65e24a9d12d24b954e916266b13554893a741369b154b60e26c4dc5459a3249e4a9d87afd020ce0e24dc1d3f210b94e8839c4bb0d77f8d779ae53e6b4688aa34b521e44acc25c41abd0244c9290f5fa0449e4a87892c4de66959a7441dfe16ad7798fd9783fea73d083bfe7a43e4b4d90a7c1e66921ebf3f92510f599a47b27a4d4f334995164d418cb27b4b88525e974faa4bb11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c137 : Batch (0x2000000000000000020000001009002000000000000000000000000, 0x2004010516594410400000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x11d898b31138e93f253886923a2fc7244d5508a64fa09b5faa42cea21972594a046b91741ce35988bacd7e99508971aeab136152d79a9a5720facb26a2acd685844dff3d6b996a114d8a8a91523c886978c89ec56224f42a67ad71425c5524553f019aae51a172bf1730720432d5612f355ca7c25d724447188b9b5af2f35825d966bc74aa897cfd73118986911d85885cc6029908b8091742e5242ca0c4e3a755faa444cf68c826c053204fc5e3b0128292c4d02b34ebf48c82653ab38084ea05fa3f47eaa49a9fa27c4fc3dc6b99782ce5a9d2db298991b21e8baac206524e91a2647127445cd68d558992424d53e0db2963a3576a127a44e5a57e42116979aae445e6a15f8395f8993c4591306f3e91d3609b3b9d455889d3d068d509ae52a97f831dfe9b22a266ff63921559173f4448890295125f4d118a68ee6b16bfd3e8d131116449adfe26c9face261ae8b1366b10620cd69912e44c9e1371309b279dcd6813e889ae4225fe2be2fbfc17dff4d5c9ad1aa925e0b9719667925f178084c8b997a7ca88999eaa5fe0970ea9b9faa45053f40ace269d8ebd45f90f1433520239d369913683c456610135cd5114f89b0a8c5c8bc066a8109b6b89b1029d5f849d56d779845cfa27c909a5734d83c464a43c9915f1371394aa44fa020d72989c5dea1ac8f1ead70854b84cc5602bf0d77fa1642e2a3fc4692eb9010cb28d5cc84ba4548b9d70142cd69f0bf3d4e20d6830cb90aad1a20c2e5fed74f8d7090c2d964f41f4868d5c9748987d0fa8385afd2e0f7010961fdea7120246d0b5f9d536a906b2a35d6b89fa05ea0fa12f4538a2b131174b94749493bad3abf1363588dcc4e29980ace3ab5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c138 : Batch (0x2000000000000000020000001089000000000000000000000000000, 0x2004010516592410000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x85c7536a5047c7489a6d4a2649a815d2b357e83ce425d1593e921449e63aa5598ab0b3226911e63a991669284acc6b22b213713b69b63aa556c042d532454fd528a53f5721177ea529909da564aaca955a2a45591d46ad447e3a283314aa944d51a5a847c2a23f8fcc52afd11a4189b27cf31d52ae45a847e3ab54c88e9e408139d9d417ea554ab31523f42ccd63cc753245c45cbb2528b5904dd2cf31d52ab602bb0ad858b3167177e85c8b34e95b1d80856c542555efd22a09b5aacdee85c4c45dfa27448855758aca462aad1661dd47d58b31debab58ec0532bf1ee7f82ea7459857ace2ef7808ff1475dc1e2215e41caf31e276d4f49c8af0a783cf62629c4e53d89abde61514f60eff5dc4422b0f5d89b6390b3fc1729f85cb43febb2f3de323ac255e6455d6af0af4b5d6bb80cd51a172950eb3fa9c9a883859fabb21e445e63f4f78bacc3ad4759898a55fa095a192139aec276535dace5a0a2bb88898a5412a735d85112a7359cb6b30715a17587cc49d93b59c95fa42d1f968adac85391f5988bbdeda9d0f78fa732d9ac045989095f3b808af858f315b4192853e820cf0b9da6c8389ca0de6af14b4c5ee2b6823ce22b396c4d4ac5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c139 : Batch (0x2000000000000000020000003009000000000000000000000000000, 0x2004010596592410000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x12125449d2a12b118a889222a98ead42a495348a9073579117fa551afd0fd8a823c751ed6aff07ba891afd8e93b2669a9579ea5413f319752a1f449d568d8a9218ead6229f0892d47ea5c3dc9e0c67d3ca2d3e484235169508f8eaa55610a54c4422d2a47626fd59a941154ab5d562269540435a7c34aad524d45d095889158ca35721fe8338c7fb5c1fed78ea34475ae4548cb5d1aab11398a528a839c2c22dfed7152565222462a3cc063a9956901166938599e52f6b894cbe165356d88a26fd10b15fbd947c3dac7ea161f70b26db51604f92f3f4a9ec234478a67b2d2a2ab26f4aa2d7207f1beb2955986b9745cc39c9df6235ae9555c54554794585ca2c56aac2a5731115f569139284c6a27953bf5ae131a893f858795cc4dc629e85a42ad137b5acc2e5c62ce264545667f45061459674d9097459d21a694bac94d2be47c38b32e4d22ea2e663512be2ac55bf54e22d674d1a9e6031d52b1c59cba0af80acd2a23c57a32b37b822e8357cb4579f62be03354686bd4453bfc5384fd16b911ab56beb4598106c7a7ae457bfdf62bc63a0dc62bc06334ad48924a6c5a9edae95888549ee8b12d445529b1278a88d22b5d23814cf648a553ea70a29dd2a216f70b62027737aa4f644c5b1bd171ee9f079468a12347e564de954589689e1244b85a0442d1327aa48ba7c928aac4e5a0e34fcb6b21e44d05b4f81d26a366a9541abc5c847c2c0866d4a86b9b51eb922aa73d8859e42848b292161762b592b21dcf22b25b0ee3f11aac9bd2ab922644e22455f6a745b1c2234f5c8c714c2d9367624b114a6261c6af2021278abed01ac9fc4962ef74facd4ac5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c140 : Batch (0x2000000000000000020000001009000000000000000000000000000, 0x2004012596592410000000000000000000000) :=
  ⟨verifyGroup 8 9 16 0x152226955390b106eb57b145c8b917288b145cc2c4760229cf57da7d36c704a9af110ba8bc041ae41cf34d0b0cfd2b1190a26226a7a8e9520cf620c791071e69a3513e44d061512976183a551b112988d26d5b2d62825e634ab5c0fe959686f4685052a7b88c4dfa2968b2bf311060dec75689f9e54e0dec71368b8bab914d4d4f2a798c042528b2421fc7b639528998818d527f2342ab13a8a2d72d78e935136c726245ece29717a0a5415599c1e82554aecc63b2111753ca652d1652d065fcc73789541cf7137aaec0b599c763624223632fb639192cf3d06b8e9f6475177a91d23af5b9a0c7ea6235cf53c87aae4b51ea9512a9fb5e7a0896bc7428f818dbd643335d8274f7b1a0c8c9ea1eea915a90b1e9a89054d1e3a1ea95a1cc596ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c141 : Batch (0x2000000000000000020100084009400000000000000000000000000, 0x2004011516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x955da3c618e35da7c3354e09b58cb52a51d315484faec56916c73781829f4aaec56962c73cbec9c94d5d456e736da08bad549cdb490973adcec2a52a2a4a766d34f65b497cecb282e52a66ce45bbf6835b1522b44aaec53b3682254ad13ecd80d35122754d10f0bb56ce52b010f2b2856bce8f2167a345b9823584f8c113eb1b3a9c44de6c719e5c88d0cf79ac58e570cf79abd1615ac7206b70b763b3d3612a2eb044589b22d12a91c61ad36b706f45852d373b91d2a14d379dd9eaf61822c67a39470d69b54b0c0eea9618a927de6af13e274398852db8e76a6adc27c338fcaf945c62bc2f29a47172fb79a9cf6a10a1142818b8ad638af11626c67a2d7257b0c2b4aebb1762b4eec74a8fd1727ed54b5cb53502e442944f7715094315e2bd873980d345baea254285fa81dc45092b4d3d89f15a9544d059a1fa29d3b4109cd6e833f0a7ce66a8bb3e2615ac76242a355b88bbb2dac5d6ab4190a0c162b9678b74d96b16387a9c50e8e4fe7253ca7a0e1ec77d822e8f2140c4080ca8158a6d5e2052153b04a38a9538a5c0d2167ae458890a2d5a1eca948422d62fd53b1de611a24247296cf1fa8f0f63a9dd42af0653d83ba852aa90ae0b53e1030302fa04aea111a9f3c830a852ab9618a714eb906b5cadc608815be0c5883ba7c635781da5450aa586cd147aa95596c85c697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c142 : Batch (0x2000000000000000020100084009000010000000000000000000000, 0x2004011516500000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xc1182f704db0cea1faaf9d4f69892712aad60d1c22d8657c619470a18efd0fdaa8b430dfa751033eeba7e944f624f5d60d44b696b19b2112afd57d6c2a6a22068a2627b2daa98d867d9caf8cf16b9fdd6a36d818334c5a852f512be1868d15f6389db8a5ea254457e9630e7f6998dd4548a159c40d433fbad15fb2915558c51e5aaf2968794796d7e861ec2b47b8d556c18dcd4798fd61846952c326a2b6062b4a97eb1ed2095aea7440d5a43d869714556843eba9d19679ab6ea5f9889ad745173a40d3a485e65449d4d6ba710ab6389d13c53e76574aab59e254fb4bc4a8b51ca744a8a7cec63d7c56ad60d9460860a7d1e23d0a27ec1408bad4457eea2a6a32926acf4688b214658d49697c428a7459031a853a4429f0a9f2ca2770a8193b045398ecf5588b13f81a6cb9172544a94d814305c61025bb1dfa061e0dc7479694c22c8508545ab47ea9d8e38d86113348eb2d15b0367dc52f1d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c143 : Batch (0x2000000000000000020100084009000000000000000000000000000, 0x2004011516500010000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x16b0327c5d9122ed0a4b4bacfc9f89b67bdd0609b89b3d2eb724e798b909156b1e062ba2e552cb13181b3deeab0ad678cf8993f136cf7b862a7c60ab4a90a918afd27f03898cf315eeb74b84789756a2c5c88f27d82304fd4e8536bb0356bdd5610aa91362ed428319a970f740d162e4cd54aac50866aa5fa2845ca2c66aa606c3949d42e5ee206c5226c75b8790f34d0f252dfa97618a2c4c53606f7678276732f1ee182f74e8c74aaac4a855c04ba0a14aa5f4d4b8af60b0c2e6e22e42bc4bae602c3968968f79caac418a161abcadd753acf9a87ba5c2cf177baac7b94155e145c96a4b53716aaed1d869794112f71b1423d825c8cb2e56aab7bd345c841c4d3610703718548a909f62ae52efd0f644d2f0361cfe3a812cac293f51c9f8a996d36021963dd8a5b4b2e0d734d1eea9a8881aac4e58e2d236d0e060959cd94f750b3c255862c6adb0d2e1ef4b56c618bbbc8c32e6729567c066a33c2e462adc2cf4381b3e97650b3b3e963f6b7450a2d2c20767a5bdd9ea12065b50318efd6193f4bca3aac46d521e502c3a6855a045caa47b94d2e156cb15640c0d9f51948c513a2ad9a629b4618ad242a109b368b5176ad2c85da7c79b1d436707e618f34fd56da13643ccec70ad63942ab7ea24718810b940a7c61a54a631438d56cd36866c0c5a98e4043dcce834aaac6392ac33d89ccbc668c57badc40463d9d2a2e5eeab16d878cd25672c344d34638cd81a0240c45c85013a9550cda6e14a227290e14b6985a689b20cf627c90b8d2e6761cfe828d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c144 : Batch (0x2000000000000000020008084009000000000000000000000000000, 0x2104011516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x162c31762bec350a94afde4a59855295f2e6b3a96fe204970c0a5422e1502a502e4aec33c8175727b11745917caa952aa1a6d44143655299a29455a545db56b630c4c9679ea54186812e419cf62ac6752a852b51a6ce45d8c130cd59aa7a2544ad7c2af274d2bb3d14d0c347d4cae8aba6b1efe31c63ae6bf33a08b4ac41c76958dc4a191304592ea558b0a59b4d04aa8c718f85bf989226c18d859d9f139ccd44d72b4da8cb42545db3d2f4eeca14ac72da18f6d50d6e820c36ab344c846aceb9af8c36053ba8a569a26e63a946387f3369b419689f56c117176189f14e9913e29cfaa55db5454867aac2a77159cb3a9ea2bb22eb1899c0b0d2b4d9e895354356dab8e4c2bba14a8cba1b3c6584fae586304afa96272a72a395b3aec52d631c6bcd9d1a08e8d50b0d2a33ca5aec4f8a15588d25a815cb0c2ce6558f535d84bf2a8161d44f34d9ac045d67a97854ef35d2b73d9d82353d53aece33172f08d5dcedaa25452d944e6ca5465b85151b5a735ba0c8417695558a5a844aaaca96185ab0c5589f142ab2d58679176678cb2ced761a569a0b55dcf449d76952dc5b89d0dab513ebb3c8cb0fed74ab0e822be978bb0aed0e2ec39e9e42befd50a54538a14f9672ea303739acf4618c3638aea9e072f3c9271754c9f4fd4b45d8bb3fa852b4d13b19703ae95b26681d2c818a6d9d3f3d3c93d0c33cd9c4f6bb3b4ad054a4ec9092f4f9742a576538c1152c350a55aa50d3b06099f039dd94488c750853b1c5587952b2eba38cadb2cb25d450e7a7ed74ad8971966faea7c40ebb3b4ad0453c59ca1dc6ba59e973d4c951286a90a8a858695afcd56331 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c145 : Batch (0x2000000000000000020400084009000000000000000000000000000, 0x210c011516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x2a4c716e305165acc76b8a94dbcc5056e0d65bae45b8112d535dadeec54fb8c18f4f528c5548b91726bc84ba304c518a31d36a50a58b951a5a42b93c89b2e562c30f71873db4865bf42e55333949550ad22eab6b9084093f5148490aa433ea2b11ee136b1a88f7136b198a74b998e988cb196a97b8d72a44cc619e536c790a9463865a7c58b1e6228e5bd74b5947afd5642ad9685c962c30a758b1cba88b9e8cb7ba944d8b4c0c7bad36dba8ada1844c9c2068f40ae4459034d91ea52742173b69a89550e39398c81881d1ea29b99b042be8140c2254a4cd5ac74f4f22e43690342b05ef4d1624ccc5d2d3a136b15694b5acaf86d162c7a5dd499dfc6a4ce7b31a0aaca3855d9e965d423eeb9da0820e5b51838b6ccc47d742c98a12731a3c54512ab65bde9a27ab148450ee250cdb31147ba8b92bab1a1d060626cbb18af7151a3951988a3d567f2127a15560bcce390cdc3056218ae37b86096461b142ad732d90d053e4cd0127f210b6cf6421869723ea220e1869b9f861cfcab212783f8559c4b29b136bb136818479c4b25db2d623144c5562242fada35d4db3a6c2ce439e86129a4329b3d2f7312fa3d4acb7bd2c296d2266b4ac6623cc55d36a2544a7aa33190cb552b5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c146 : Batch (0x2000000000000000020080084009000000000000000000000000000, 0x250c011516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x18e8b08b20ea227d8ac318a6a8672a36318aa68ed86e3054b0ed25445b6a254d36522ddfa30c23e8f5f534b38a3b0c7a31ce313e3f52a66b0ee20c3a5a5416335d2d86335e6d5a699514b5d8cd27d87630cf12a47a6d9c07145dc6ce294a6dc6fe1c45fd4a8dc289f11ad50c37eac6f3699ad44b48af2dd06102b771889a0c4cdfa7322c57e666b6196308b23f0e12aa51fab1c9d4c458398da295fa9583b0d774196a84618af9534d948cb19a65ca5fa30b67095a5d8cbf8afb0636295fa0a167a3419b6352d02c3a6cd449d2a52cc65a1866397fada946596999a4e9ac0430d1e3dd4b290cd478c35d4c752975609670af65bdca58bb7eccc58d9a285125e4b3a54f752d469b2d05d4c695af97527a99d0eba17624ea142a6449d0a32c8a12b270ea969b31a0aac32dee32c7ba666211ebb3346191a9524e7b8bb30c35cfeb14acc4558c3418f30d73fac430e0e8d4a861b14ba95f83d1c20e0e2369b5140cb6821974d0f7a6889d054dc2ccd1b1561ef4d1ef3da5aa652b5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c147 : Batch (0x2000000000000000020000084009000000000000000000000000000, 0x258c011516100000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x5b426e82ab129a596d2de82b509f5a8c49453132d50b0daa30c3a9f4d5a98b698145b0cfb948ca96abb2669696757d532e96754c9ed7d2afb0c1136bb99ac4d52be4ccafcb54226c9f5ab0e83071620c34a94b4d1626459b295493128ea1985afca60627c3de6299162a688384de2e434715fa8cd42bf47a5d35862a3352be3559b4d79a8413ac1a88af91b512625e6029920257d2a7ba969aab9689a8b10b14d93d4faedab51097a6c97a9d2a2bf535d858d2d8f310a7a5822ca273a9c84172ab18af3548ab1574309fac51653d56f363ca5f71b0fda896d9c82c5822e5869518ac7a08cd05ba95ab391419ea6a54c0420ec354ca4a5955b5a7e2cb5122c30d529b83c8453e424f521a994f0fd4a94f63d44556cf399a95320f511827995157d7615f83bf5869529654f2e29e1376783e1ea299b1e832d50899d043695f67ca49d8b12844ca73010afa35861767b58cb682950b6d442c55b296cb4b94aa56b13 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c148 : Batch (0x2000000000000000020000026009000000000000000000000000000, 0x2004091516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x15a488a3acd9a51c9daa294cfd8e2beb1102136a158accc76784feb33d4c49e89b9fd1c6298f2926e2cc63a568f358d93d25ad5063a3c63cc4fa2aa2ced32d01b51ecdb8cc5ab470ab358ab0b12ad9ac7047b56d61aacdbface8f4118e31d2a9885cd2c63a54254812adaacd59cd64e2a24deb2b119e296cb2f1665458e5958219b51acd042a33f6382355b5167ca6430925a4b636679724ec6289dae52f1f29acf25e4bc60b8e9aa76a867ace52166b10a79d94114d6ace6cf1f06f599526281dd66b160c9ed633c04ea3e96b33c8506676714e08e7b59d2d2ad529a598a704bb554e95609314b4b3678c38af9f4536a281bd8c43d94db49514b6da536ba5d073848559ccb4965ae9ee676711653569b288b11b9384ad37167b2ed2d8eb1a394f3542cb4f67828e976aae4848cfa7b1ece9518a33d732f9ac643167e14fc5b1c9fd656218e954c4116cf6158e8d866a6d31acac68e30446d3c71cfc63a862db1b59e8f19a693f2b23f68e2ae66c74865315 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c149 : Batch (0x2000000000000000020020006009000000000000000000000000000, 0x20040b1516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xb3166b72eac42cd62059adcbab1a8c5c57c2c566b78b858d6e7f4116e554abe2d165ac4eeaf8b599699b93757dc71d15a9ccd4a88c35467a02fd5d8eb116657e42d59d8af33c8bd6c8ba5e6a2c58b24e31da7adb542dc8b5794f4fd86e3a0854a2cc50bac11025893f296978fc1c769569bd4ac718225c46a0d8eb716e0de8b52815b8d2e9fb0c618b594f29f6b9aa0d8ecf9ba84455864544e8af2759f35408a0d2d1531c5467694b3d624ec97ce45991e33d6233d024e54137dac9b92d25acf40896d3cf7356a87526a8109bcb5293a852e5b1d18996a733540b0c1372d8eadc8b89bb0c8e94f4de8281b586f139a79ec53e020afa5ce52d16717ada066ad54191d33c476aec32969792d4e587351458a840b1c31cd252ca8cecbb2d8e818a2c3aab4166309d7a72ea1562b74b853cec97ce433e53450a76a92e8a99e19eb9314a0b0cba33cc52aec337dac6295b618b90ad29d06c767cd44580566d2a4d6831728aa2d8e13a26d62974558667add1b190f61ed625989b5b896a534110620ddeb7628ef242b127a9685397563411671d60840a4eb3678a0d6c33850a0d6e474286533923b2d4baa48b959a0a548b89b4bacd86b5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c150 : Batch (0x2000000000000000020001006009000000000000000000000000000, 0x20240b1516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x58d5d47143ae957ac81c56eb1136a1b568e3273f2869eb2347a0c84304b7106c7568b730dc62b6fd2833559c5ca0a2a2833fad8a3d071627b172c44867e28ec758d04a0a4f35719472e72f0c756881d1c2eb15867925422d8e09740add8627c4f98f2167ac42dcc99d6b1ae82dd328393856ac41875bb6cfe43412a2544a8db45654b3bf07699293d2ab6b2b6ab8ad9625d9fdb6432918219ec73055a11ac7182c309f92b3d725cc086c39e9175ce5e790a7609869552cd66ea12962c6b2186e32c4b4921ac8fd12b2728721b8b568e334c119b279a8c34f4618c350a5497077ca5174b8b8c8431d86a152d6c528b8c8535aab066e56c5aeb7370c72f6efadd1c988d71cd9a2fe302cd7ed6f26263471ae35c9f5bbd95d2875f169ba84a91f1347a5c5cb2965a7965a58b1b48c713258b3662274d560c9e82ab0c32ba14e5d4bcbd3a30c9d4a8c31fa893ac8d8c34a94719f4b97cd51a0fafd4bcb38c7234fb472b630c56b04ba3ac46d956e2963055f5b1fb31a3d05620cf598ee9d0c32386191e8e950ada3c844ed55b884db3d4128a2bd7317b584d9cc90d042752b6514b172fd4a8579c4b28e6c711ecf58dc68e2ae6252da5a5430e972f9aa5c5c8b94a8c112a166b9a5d1d620732e55b4790aac11641d1d5a2bd864bd8a48412b694bbf4a892b6d5ca35ab19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c151 : Batch (0x2000000000000000020000206009000000000000000000000000000, 0x20250b1516100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x5a6bf4d2e209552d36d21374d5c4254d5a6da6b30105b6bb59529670c4d768ea5c295959c51eb2a52aab6ca5d721046d469e1454d98347908c10b7b3d34a2cc63e5345a4b48c74aa969b01272a3c866eab27a186b1949479086294ab32ac11ed72185bb5d4f1675f3fb0e3619a516ab29183211824fcb994c76820fa61c0414a3ed76b22e70b219bad4a6a664a531a391d23b691035d9a8b353418f439aa3415ab929e99b0e6a2cd45a3b54514a28c1a0db42731f51cde305034d6ad9d2a09767b5642172b314eab0578f93baba5c949872aeeba889db04a7853d16aecfa685cacc60aac33e3e166d5aba5ed681059d44a8da58e12b4d61a4259c2d31ba6db53baf9311419bb04478f6559524a5035199d1c1369d40859a04574289b081609cd6a1869b19e8b46842acc9b4badd6319 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c152 : Batch (0x2000000000000000020000006009000000000000000000000000000, 0x20252b1516100000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x2d34b04a6dac745863b5d565b53d284638b1285869796d4461883186b363859ac42be8ed516241a6737508b70cd56a5cad8cd5bacd5741454a882b51ac71425cb0c55b568e30c4e9310afa0ccc38e9b395098e0c34d061a6a857230c559722acb961d1e96d54a83cd346ab142a24ad35aac32521736d18e8d136c36ad1e5e166811422a2814b97415e81a6a5428f4d16729508254ae8f0a9a399d5612a7329612ab90b742acee65d4bb0c8a8aa84bb8e9b831c78b2b81cd42a7039dfd2e2342a8faf84293ea110a358e6975bb1d63190cd8f9752a2aec863a47cafc6c14e8b26daa0b9d654b65978ad3042cb853c8ef4aa969a14b694d4b72b614b3db4a66c38bcdd424f4d50efac93d2be9552d348d86aae53311f1b9ea6b1718614f4b536cf1d26a57c9bc863b2d08d9c9336188d2cd9a4d45b8a1d766327061b567a9abf62e30c4dd862ccad23696798ed05561871b25e61846e7ac38bcdca8899da4609871ba583064e77c8433e7a27b7109088d3f594c8c5409acaead227cefac9e66f1d25e2552d45c99c758612b3945d9b415a84e84ed1696954bc4f8fd27ca6a55864e4c50b9273674aa5ec39aa3459d659a84bb0e5f1d2722cdfa90935484d6544a6c6c2869a2f612e8fb3d44a0c9e8e9ad2d213c93526a97a74a2bf425eaf52d864dd2f2d34552d72097c5b0cc7030b166f4584be2cbdd155eb90dac19c845e2c46cbe374d4ab563301 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c153 : Batch (0x2000000000000000020088004009400000000000000000000000000, 0x2004093516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x4f412eb79d89da6f2db5ac44c686a591b1fa3064e2cc5d9ce77012b7319e8e316e7316eb3143baaac7192d8c8cf2de62a15893b2baa1cc42b70159cf59b7112fb193d93a5a4bcb4a5f632773d808152c34b8972544bb4e7959ad68114256d9ab78c861a943bd431b3344aaa21dc9596975558cf2dc59a9542b198d344b97115b25b513cb8d662635d24a2b75d2a325a5a7a790bb0f2b337ac412ec329aab46838d1abb4f8bb9da554a2be5fea6b32ed6f4112fb1aae3136d15d9edc69631c588744e8b34b91a330a55d98c75966cf27a4cd625c5854aaaea216d3353761a3c25c52a3d861c43b55b8c20d9e6191cbf8fdb38e3afaae3ac2ae8fb6b0e96284638bb75e74262c350d74988b4cc5173da8976f62c4bb18e29447ac5766f176ab14a598b19e5728d8b31899ea3c235729771b0ce625f67059d765f5f098cf6d24cec62cd8657c3ca02b32e647b0c84a62e3aed0c30f316267b572622769580d34bc9254ec5e6c72f3c8e3071b8cf499d9d2a5cc7ea361e4b971d7c5c9fb3358d453f35 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c154 : Batch (0x2000000000000000020080004009400000000000000000000000000, 0x200c093516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x83314206a262acc13e95a896662b0c4f98a2975b0b932673588629d4ade0c274e689a2d4566fd0c5418ab93eb9618a516240addc62c74511ea08a5d05131f0c37ed6c5756f4759c24899017192944c145b4cf6370161860a0cb32e24198ec316e20c45ae4b7a88a59e4528a51ca54ab8c3a568a29695b1d4586fd059abd72638835b8e30af41ccd4b61c4e5aa114a0aea1618b70795cac4b48b716f2d179b1cd6b741598c4a3b3346c4d51a0736267b6905d9124aa96d325938256c7351422975b59cf5fa534b77bd06022ba3ded21fb799a927304598ae9fa751c67147ac6e32d12aa584aadb4ba18a516ee316eb3bad0612ab1822557626b575d58623b515164e4dc3aeeb410b92c62e55a9758895a0d141636452eb1a2808f58dae8f69b8cb4b1947b598dab95752cb5d6ed2514a395ba5d5ccecbeda2c7454bc516c658d3f43bccd6121522a43ba7d72083a3d34504ee2dd076d0a94ad1542c3079618b198ab69e4960b958d144bc855ca0416d4bd4543313455c94566976d65445ce9a6b077534d6a112e54b342749f408811025f4bac56eb37e8bb0bb75a3ca0a2c214a0a028959857b0d1e12d40b0d16a126a3f4baccc63e975ba095728216da0e3f375ba2a0e2719 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c155 : Batch (0x2000000000000000020000004009400000000000000000000000000, 0x2084093516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x116a96181667ac318db2d66430709b75822e4257c1d8667c4c2dd2e549de1d697162b317211aa966b0c4d89b4689758ade062dc8d23646ceb5b94f67a8627191622ce0e16709166a3c0e3e1727b2662b606b18cbec4e916153479984bdaca9266fb3bdfa31c5c991678a8d9cb6d1e831f26f212c618e0f28359841b1ce6a16685ca5c19aa9a8d1c30b63b4cd56319819212063dd038fd049288b2373558bee12ab09d818b31676b28226ebeb709bbab3e2628eb3079a3b0c0634dae456b3e0616ee316667826cb3b1a056f0358c652e3bc4f98247a323bc3bd72f7a0c0454529a38a3d5d512e252ed335588b923eb72ba5469f3b12177d7c4b96e27b7538c06da593537856094b38ed347a0c0d571d2ba5cf1a0c3536722b36590c06362b3014a62609f5bbbca8895a6c6c2ccee29ddefd2be9f840ce59e4e5412a56f1315147dd604fadddee37e85b8bcaa34d8db8e024e4a916ec30aaa6e72cf89a3477a5e3238cb199e2425bb3e0671a2c025d34e6cd7e99e2743789d2ea24485133b8c592d4e855b85348cbaeae77232cf3c8b74bacc22d6619c33a7dc6c38788ca7eb91c6a106729d8229c0db4d8ca5d72b314e464a75890f10f4bc6572465361368b28e7908b9c936a159b3df72f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c156 : Batch (0x2000000000000000020000004009080000000000000000000000000, 0x2004093516500000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x2865a814c45fcae5ce6e22d2d5b846cb420e8d96c4c2ce5a9bc3d2a21f252662cca5c962630e0f2d40d4465e1e5cd699ea6204f6ff258793b44e5b530eb50acf37a8818e5b514682ff2d50c4c59cbc22d2da88b340ac56ea5142575714de2a4b66200bb2eb0c7f50cb6a307032e6f5996a6226f518cc3d6208b1fd432d2e60ba7f4196726eb3ac65b0f21f3105cc4f6a2b361d4e1f0152d3484913968834be1e32cb1971abc245b6ae3de0256e2719a28eb12d205971314dd09092128f65884d8c2c4546cf8984ded42c39bcd459e26227019b8599170120337558c30f780a6e9f09d29aa53f84844b62753a8a9411e23cfea580c9e96b35a8eb166f7061a349a94ec5ac58f0316640d8e4966b138cc74a29662dd4722690d7e0644c1875120d430920e0a8b0d43098ba2c20e0e20c9716b2585ba0d024bd1a9b89b1e6e03ad4351b693363840d14a2c556713276a38ad15a592ca50e6aa88cd19b5715a55f136bb8a442acc3668b77ba851a594a68b351ea223b5723b51b896455ee3355893517158d0d552a2546ea89db4508672db5158d3503038c85ce4d431633d2321fcb1a98b91362d7155085d56a3506c70f709d5ca6ed61dd19978f747c92c245667715b192123f6314b9099192c2458e0f15a9acc8f883c96be2f88ad1c538a712e235ca2ca39513face762f71f17b4568ea775c0df729 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c157 : Batch (0x2000000000000000020088004009000000000000000000000000000, 0x2004093516580000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x13d4c496a322cd6eb114b9e82367a24b43b1a56d21cd570f36d25e176da2a438d6a7fc0c952da88afc6c11eea58b8e62a52be5442334d46ac5c605925d635109d588b336cf4bb5b9695343f64b4b24a49697830ebae94d9683f9e41c6b33fae64b5116298ccc286ce58898d74f254c3fb8d662635d0fdae9e53e0ba46ae52b3d52d044268617709758a12be57ef62bb5f71cc44b51a2de5e38e87414c8599fc8489894481a8881469e4175c64045d4692511546c042674d9687f92d457295528bacb42dc5992b699ec242a5961c4b7116a942cc49e871cf66207f5cd349eb04b39285049ee0dc64f5735f14dbccce5b5158d64a19332674dafa5e67d4b4c42ff8fb1860eb2950fe266cb47de49697b60d637fafd463652c58e4b5118a24b590d7b4d47067f9b827a7458ea240847ac7121d0c2d9cb1a69012af099eae423d62472a255c959e8bcc055d0d22628558d469a5d116304a508621442a04c645ac51e0cf6720259d174313db6acf574bb2c54425d6225d434d4a83cacc3ad628dc483ad1eb118ea511e50acd0a2cca111a9708b3cc945665a11a9580a334d5c9ccc1ace808ab2f7019882e4e2eb46823e9ab30b9a0895a8bad021438124a16583979e4c2a021e64a9552a7dc735 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c158 : Batch (0x2000000000000000020080004009000000000000000000000000000, 0x200c093516580000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x62d04528a094ac512ab9468b154d448a915949475346398b4112a2354a1768b0a09cd2a8f58d465aa10a6cce5208d58a3b519695f23a96d44c5a0ad414b4b825a5d0740ad6525d6322b74b2b22665ce0f59ab8a5a9458a864b510a8e1575a58bcc94afa6707509335a459e67074bd065b1323a0a550d36e24f413da6a3682ab26247696b5135abaeb199991d1598e9560a591e9aa550cde370112a28b355995110628d2c95528b3d2d4512a52cd42c66a18e814a94b2554aab226254588b14acd68a9714b598b10b314d152e156a512e257223989541ec745106bf907c197fad94ba3b1d43419694716da3a8b2911a514b794d6c2c68a5b8656a2a5a3c94b2e8f4d042d169a8e88120c45a5d6eb38cbf44f5c623cb3588c515fa391310dd4adbf68256ca58a5dc68f579a82056eb12c6b487944eea5d4a9ac7697ed0451ed25a6af3511e4f6a258cb1a2d8a44c14b6315d5466b7b3bd6e5e15bb4cf452cd637375093d33a60cd4a58add5e6b2d14a142a54697f4f42cce75d14a94d2c98d8e8614b0128e58eff5b7ed05563ac59aac275021c63b3aa5cb692f75a34a39017195b29747ab8b68409834bd76835b97cd63309 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c159 : Batch (0x2000000000000000020000004009000000000000000000000000000, 0x2084093516580000000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0x101137a388d2e854d1c4d8afb1d72a516654a75630726eaba662cebf13024279a3a6f1b809511731f0fdb583c98e510f259121afaa267bad1e06ab137296b326e52d66798d9211372d26e4dc9990a7c26d621ac1f536b196aa60e26455d51529fc4febe2665a0fab10c658a5cb79baa626136b711b8095759e535f2422e65347101af8c8d9c65bae534181ad425c4bacdfa4d54718e29733ab8974a67e4fd412629f96d17367abca6d6a3ac6061334ded36b12e408b12a33f548419ad2959d7e2719 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node181 : ClosedState 218 (0x2000000000000000020000004009000000000000000000000000000, 0x2004011516100000000000000000000000000) :=
  (branch 127 (branch 140 (branch 106 c141.sound (branch 88 c142.sound c143.sound)) (branch 135 c144.sound (branch 142 c145.sound (branch 139 c146.sound c147.sound)))) (branch 121 (branch 125 c148.sound (branch 137 c149.sound (branch 132 c150.sound (branch 129 c151.sound c152.sound)))) (branch 106 (branch 139 (branch 135 c153.sound c154.sound) c155.sound) (branch 103 c156.sound (branch 139 (branch 135 c157.sound c158.sound) c159.sound)))))

set_option maxHeartbeats 1200000 in
private def c160 : Batch (0x2000000000000000020000140089400000000000000000000000000, 0x2004015516100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x2fc2ad7e9d0bba0b145d97eb284fb16c32713b508bf9a863a8463cd63e8884fa442de065142d73f3cd444bea28f9ad669d07922cc759a663a9b09553881a6c8a89579a9c2eb314aaed8a4d410b0f9e9352a222d41a5c758e2831d629e44d439cc58e4f4835da5566a504652abb1064f92af3628ab1323792abb5f91108ea05e72f23a106958baec8bafd66af13d2fcab8189891e1ec1edf66333aad2a2a2790f22767908133a56a27314e478634a9892a21ccd5425d5989b23ab729c23af74f898975114aaad222dc4f9351ef3111f7d91981ced2aab22245c55a540fb6d56cada55032f3382d28197d449e89b9acecf2b34b88b94551ed24767ef312f475e612f2f27e2eb35789f11735acc5589b979179e90757a5576b9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c161 : Batch (0x2000000000000000020080140009400000000000000000000000000, 0x2004015596100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x66abc649194189f28418d2b1912eb713e4261ea56191903ba2d4ac95db145593503ba952abb17684b0e1e1165daac28a95578ab02f308ee9f61a5e32b90992544891e22e2aab5d83b15f0941c508a13990f8aa0e8b61afc378a8cd4cd2b9452836926b5116e44d6cd609ddcc7225497334d75b0a1066d9ec67327ab7add055608f55b0c2559b3715604cde4ab459a89d142286ba6b5bd057e2773d312bcd049dd4c62a4e0e6a51c5564317ebb878b68b6ae63b515144eeda2dca1a0979a2d6c5b6a213b63a2e144f84b85dd9e8a951076b4089d2e4cd5bd3632b3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c162 : Batch (0x2000000000000000020000140009400000000000000000000000000, 0x2084015596100000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x4d8b74fae461a7430d722159a970bb53830d5e25d6e8114d45a94295869962b240f26f2656627457d3b0304da14894eacd6ebf0b747c5cd1e0640dde16f411729f7baac578ea49c5cbec5997771a981e57264cf481b3676283130a74693d4eb245989766c3c4ea0627566bf5b95113d87d4d8610f9ea2a8d1274689f66a442166e1733d3c826a74468ef45ae57f3526a1f7531222467f5d0c77dcc429ccb41669b44c57e4c5861f69da9c988a38c6eac721e71b0d4a4d45461f3d26b274c57228e87cc44fc59cedf627e2ce1e4edf679a085057532bee635d2762e2798785713b3cacdf73d66a555711139119a8a733bb286b464878ef8c9f69a166973184891350d94629c6335674d3a88e90f8cd4487a228cd07321662ce7f4123a54c54e77659c8849f7192071d11db6cfea24742ccd7690fb8c8276d2c98e9f46490f668b33cdb69a23a8c8b944481c76d35123214b11b4d073281145bc85dbec2ed17759890343e9b350f29d8a08bba6bee321773105ce9ab3b4cee1e954f85995b465362fc5faccc745c4c4ba8216ebf64c0c71c3d872f12e5d8bb418bb2a6544bfa3aae220bfaeaae4e03ca5527559cd8e0bf9ad346297ec704c66abf5088b2ed4a4d4a9a9a59e6a3913593a35569587c2c9f8536d31d12a46866a6e3b4155851d8eab0c516666d7682122b99ac2428e5169a9529d7225ccd1e5671f0ab09dcfe9ab366c55f629aa112e53542b314d41895538fb1069559b1426c9f4b8a122c4a9458fa5e97598719344a90d5e12e5d53ae427cb929d66141378b92828340ace276b0b9538af0ab5cd2cf229659e8b4d4ad1e320a755b1c8cbbd92f3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c163 : Batch (0x2000000000000000120000040009404000000000000000000000000, 0x2004115516100000000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0xc710b8fa269521e2ccc3308ff0b34f986ce152ff15599c749ca7e1759fd6dff1189c6423ec34a8b323af720e8fa2295968ff039b0e224bdfe958ca5c618b1b0d2a1135483aa5cb90dea54ab0e1e29cc30f71307fa5c3cee2b961a5632a11ee42d114a852e8242e3e95838509ec7f8bb18a7c5e57b2f8cb9c14e7d3d91d285861864da848ca0e89accde216a11cea7a383da9c39d6d8f83dd6e26b38889d11344acc59af56ebf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c164 : Batch (0x2000000000000000020000040009404000000000000000000000000, 0x102004115516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x2aa3fe0f4521eb38c39eca5392260ff4dae48b89712eadd35fe172ff14e419ff4d29a13b5d916d64eeb6b31f68ba5ece950ff476aa45e73138ca0444e1644e2e45c3da2e43cbb130b985a2e95b6889c5e7a23ec322e43e773d9492d0857fd544a89579d341fec34aa5e32a12aa9da2e12b719688593b3be2f719c857b129501cb0d2ab909b3cd722cc5ca8422f4d29a5cdae3e0ff9fe249fd3545a3d9d2a818c842d7ec34ec3ee3e09d5ea457f0994d849c9398785eafe3a23eb8915921ff2d18729095b8c5c96a531f0b3819c683c74e221e45cec8fca42e883c5e5a8ca554206569b6d97cec878b6c1e2f2d206838e3978649e6ab1d059a5d720854d82ce3ac30b32ea0d2eb9ca8ff1177fd2cb1a7612e5dae42ed13677fd352a1865113b7daccabab627439a6c977fd34b584bbfed31d97c65035124e87897afe261ff1d4b9092521df5f4a67b0f13997863cb5ff1352871c3c3265e1136d848297271796c4c7f8ff1374bb29735e473d9c61afc8b91313a2c66b645c97a5a94c3c3cc286ceff0f63135b409052a2fe3b19a687d8bf8ec24978a96485a5ff2d508c349eab13145619f62ab5b89c667e176afc4c59840840a9432954fc5c17691296add862f092128bca4a8ae22fc898e72c94eda3dc7bd1551bcc760f411758c939504bacf43b9923ec3bd06d36d5485b6a21f76da0a5d7a166970a8bfe335b454779727fcf4d649c5990f61830e7f197f8fb1672d84a0c59919618a7b0ce37f8fb16615e294c36971cb6124e4aac64639672d2daa09758ccbc59cf676974a8b715fadcfca083ad574e30ecab310b14e47d6d4a1529b30e7ec9898690c39f91691122276e25904b4e2b33da545384a89d388f6c3598950f69157af57f11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c165 : Batch (0x2000000000000000020000060009400100000000000000000000000, 0x2004115516104000000000000000000000000) :=
  ⟨verifyGroup 8 6 11 0x2168b1169707b45a84255ce24445a5562216953da6c10225d6319798f310679a047b548e71518c822e328158bcd7a26cf71114da44465e62328d97a2d3ea71ce136e74a873c4446cbd3ebb039ced2f2ed3e2ca4ee5f6b1629fa631113b9f9318892983c7dce29a9894d29563151699d96753e5e12eb1b5c65e6b309719e324c424eb1a3c640394ad1e4f097989142448cc44c5de23c33a2c8a9ce915eafcf79495149c3987393a2a3908b478914bcd44a5eea914d4d93faa8cd42662879392aa5a4733193a56164e5514fc5567f0908fd54899f9552442441352e79baa7d625448cce59b3b12203db8e8f755f91966cc622ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c166 : Batch (0x2000000000000000020000040009400100000000000000000000000, 0x2004135516104000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x8b839cd33188a5450a2ec32a225e8a15158cfe3a4762303013f192b9f488912285629b5b887ced1117f1d5591704091697588a3ac5561454ba055f1979bbc2c62e59459ac42ccbf8bd865a43c8eb9e524b496c5c9683cb1ac4cb62e95011e732ec5e5a474656e32d40db41676b0d250dc62f3da8823e957397ebb04a63eb173acc23f0b142bf96b0e630722eb291796a624f49acc4aacbe1e4b55518626d131113628587315f89f93952e233112f50d942ddfe4e65e143458b89b2ec5dafcaa95f5ea2e8388d6c97c56331322621298c7c98c9e1622481a5c156bda890b98a463a4d4ab8892457b31888a71114b89dc4545222ef8a80f29f9dc44f359aac17bab9df298aa866e2631313e29531167094bc74548af21289a0d2b0b1661b44baa45fa26631196911142bf287091764e65eff137536529cb34284bb7f94f167519a87f8ffa88ae722a3350ff9cd6e23552a2948732ce2209f61945ff3d1864f4c388848af616176b17f829d0a27cb345a865f3187889a240fa730b38fd345b8b12ae075133a5ca88aba389777a7c33883af88b2a2285065da39862849713f3cac56f2916d43ea2254b3ad8afdb4c2d5496913abcec8fd1e63110af9d89f12eb32bd022ce45acc4288ba3aacc189dd5c2775759e9c42975883dcee26f315558844d348e835a5e76b10bd53b36a22bc4bac44193b53b368e19aa903f578972bd4295adbfc43d422557e555650955f835ced3150db4598b3538a92bcbb4f850d9c16cf3539c4a891285316b1ad66745da70e2849f8b39b99c43d669f0bb338a1398bf28516a7c19512aa54a9c94cfc4083996d1b3b11a205434dbacbe32e3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c167 : Batch (0x2000000000000000020100040009400000000000000000000000000, 0x2004115516104100000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x32425c55d059ac719a1772f1ce446ce334a6e9ed71f4a810562bb0bd97c242551f88b36dab318e17a4c56347192325e72f849510715e8a8d8d2b6d4bc589415eb9d9aa716e226f32dd5e2bd9a31ccd4a8fb0c957bcd4e2bc3e889bcd5e1ed56c9156c70b16691d4be26b74dbbc44d06578ab588a913e7310639a9c4a915418953cd56af5e81514fcedfea11123fd432f07d4689d1f5120faff50c4d6e1454bbcc54bfc4c5424acbc4a8a94bd4313618a92851d14243d3f2f1518f98613e55af63a1873197d1ca8951588af1579ca8255c5593f519daccab93e3ed1731b6881859a56a33b506eb110973d844a0d7a12e25d42a96194709f8ad524fd2a9757bfd9ae311e26c63a9c7191555af51a1368f0da9712e47536750a745a156228a2cacc5455e475865d25e718ab61d1c2cd8613159b0d7b114e888a9c718af2064fd6e8b4dac45892e22eb1598c30c34d96e29a2dd2918cfc3789b58cc6e2b32c81bd36b711616293d34de7336a74fa2ec9b014c74ab1c4da9d09d5988badc39df6a766af512187450c398ca4818ef02e9c5161876d42cc65222e2f71508fb4bc1c5671725e15eb38b97430e5e142c38bd1c1873155898a6caf588a785938b0d7a29e3707dacea251c55986636d66c452abf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c168 : Batch (0x2000000000000000020000040009400000000000000000000000000, 0x2104115516104100000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x11f2a33511379897c3d132164de26b722687b35c73914a14f39026d6eef52c46ba2ec335f6b354894b0c45c45ace524d626bf1564555e11642cd56644c9781ee82a97fc3d8644c89aa56e45487ca57ee31155597e40d0f4559afb50888b8c43cfb9a89dbee22b309da82e73ed661571125e235ff0f71aec1571112f0f71b0c5062e167419a8c31871788afd2b3d0ef52859a940efaea94a26d4c8610bf539669907dacc4cb1cde2ba89a649b5fac43ecc24c9945f85fc45661ceb34c89b1f6b3528c739c44d162cd323bd36bf58946d21deb709b5b84d8bf88acce29d0fb212bf538a69b5669918e1115dacdce1cc538a7398f57eb1aa88585fc2e3e43eb65117f2d22614d51cde51aa8bf738a513231d529b96c747d8ab5e89b2f65a4f438d520ab5fa457b5516673a262f57f69288c71f638d6ea906384af4cb110bb5282ed4aa92090f2941166353871c3d3ebd0ff1c72f878bf898e72ae3a4115238d6e5f91310f55afd7a910ba136fb31c71add520c2bf5ec44522f44daa43997a2107b5284754ecd5e98438ccd5b8ab1563b1c6b754a44ca0ca99156598addedc6a52267190738d66a9113335c633422d3ab70e348aad7ebd28d051243c88ccc738bad7c27aab39ebeaad8e22733cc47d760a0aae22107115dcf418e9b336aa96c7df6b32124ce2243c26e671139888911c8c7d664bc26d630b89851d4d58c2e0ebf0c74da26979e6ef4a887b8cab12f87a0e3cdf6b3089bcdde08aa968b58a94558b1157357993564616cd7db1c29487acc8989742e1ea971b0c42e5a4bddeb716683839df7151df0f94871c3c5bc4e5e12783a269585afd4331 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c169 : Batch (0x2000000000000000020000060089000000000000000000000000000, 0x2004015516500000000000000000000000000) :=
  ⟨verifyGroup 8 6 14 0x12914e2f5673b063a9463cc66a2cc645732983c7c4c57217b519a9474d45768253e8b39145a08ab3de733f02ee8aa12fe823de6b31939272770792846ae53128a26aab5caf49fb1e530b058ae57a28eb91479fd84c99d897962b90bd9daceca51c9d933a2abc17ebd55b345698e15653b357b31a08a2abcb28c52fe9dcfd31a3ae6531927629c5fc2c66cee62116c742c4f901538ad63ced924050b2722859b3bb28cd18e5383cda52a14f81b34a550cc4638c99e8b8a84236e2c95fc066a2b45157aaf94c5458858ca67e4645394152b14b91365c9412e55e2a48aa6d7f4f668a52cc254aab90256034b528a9d2d72c71722acb12e52abf0a712aab5f8a9156b15cb366311 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c170 : Batch (0x2000000000000000020000140089000000000000000000000000000, 0x2004035516500000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xa522a85857bcd161e6af4dab48789f92a32c512785afc50a3218ef313ec52fe5a45411ac35fc5e7b712628b8c3187538785f8f3569251e71962abc4948caa58ac36482ed2b3b1770b15f92852eea959892fcc93d12792a7a95a9c3c3de8a1eea9abeb314b2cd86167459dd9e4a186b39ec5d4b411562e4ab5d8a2823f6739d152ab36191f1715f881afd5b1546828b735f94511745afef31564853abc2357259c93aacb39575312d8f9418bd152abb22e4be3e58c4a9752d43c5c68b175cb0c43c4d9e66222ef31713ccc57222eb921f2708f94d2b3159b1d4b350974a97e2553f5c8c314a61acc9aa549aa3e14144aae16bf9395718b4b2bf5d1565d88f0f29561cf42657e52ca7a658a575722cc598b3a0a554a2a45f98a9920623d2aa5ccb1c2fe175398c445989d1027f14a976194720659a945c489989947989b5c9679163a6e31c61851f336963d44a8cd453c4e96e193039fd4502515319a9ac98814ab3a2da62e3145cb0c6388b18697b4ace06294b314ac712e47d66c3799765e0af29d4a14b4b28252cdcae941b896bc288113f4dadc4594b79a96d34559b15ee09facd0b2829ac0c2acc981e2d36c7107a08a5aadef370a9558c32e22b6d30331e2a40ca98384ea444eb0c48adc30cba1056e9959d157f1d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c171 : Batch (0x2000000000000000020000040089000000000000000000000000000, 0x2004135516500000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0xab136c72542f50a5491d1295cd3e7e8ab0c5163a29f714753651442ca586b315e8e9450f61f4eb1d0be9b5bbdc2bd1159c5c141b1cdc8f559112534528a2cd299fc74d617acd08d94a6c1b4d6ab53854662730af9cd56c399c0c9c89dc545dc2d7a12d85cc63a5849e95330d9b0f948bf2a62652b558882825d1736b40acc53b34598a766c444d97e5990240c98a2416698a46ba751fe28ab37ba063a3cc5467e5463b030bf489d48188adc152af7988bafd76c90af20c538f7579ede615e41a557611d798a0d15ee3cc3994ef7b5a0408e92dee9725502b92a22e5ee5052a254579ec8f8b97b99ed62fc9712e1ed3a795ba4566bd0bd94881ca45f866a6e0612b5b7fcfc5089b20d53313d8af4444a89fd6cef2f1293ab352e50440c441bc8f8fa4abf1e613f40ae6532f59b0e32c50aab25365788ebfd761eca712958aec4a90f2e31712c4a9294e90f45d2e494968f2529b58b0d7214a2631d193294da9c3253e4aaec494929ce82253313fe7a295311532966b0d8a45ca2c748b85da6454b0e3a5d1292557617b2917b1d61d1c30e5217a92ca63ac95f9411295cac51d23a47662a0dac4de3a4c57a4953130e7a24a4b4bb4c67b414a94106750542bb58a956707 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c172 : Batch (0x2000000000000000020000062009000000000000000000000000000, 0x2004015596500000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x29b1111a12f5588a7c939568aa22a5059a56122a4a711184acd32454969458ac0442484accf32915f1152b141172f538b193929888a5c442bd6319a68a3aca93c245595f119f88cabc6b14eb154b2459947b0a22172b30a54e9aea7848a6c649aa9b110a6a071214d8ac4493c65c646485d041cd3f11cd8536e31926aa6c470a6711971d0c88a8f4b4a9252cb090988bf4da88af64dc7199787323c1ca1297172b30a5a2c459c7435ca9c5392a1444462b6138d72af58af4538539edae13eb98890b2233b2021167b8888b858a525d7a1ac8aa0c39b8d3eb913f8a89f2736d31622d71254448cd1450d4b27b49254467f090a7ae6234b4a9290f645c551125227e4e11a7b25253d31a3a2e2a14b259ec20497b4898deea2a5a2e3214b3f88ae4b48a751c9f853a2ebe3f14a4967e9fb394f14f98d74bda9f51bac2562c72621ec3dabcab26a17b352bacc2c25cd933f1479f89fb8ed2a5b2c961226a17aa6d1e62ab0c1d3cf64cd5727287258595523f451ded729e38e7ec72ca2b5930114f9acc62a0bd9f85cb5e9eaf12a2bdae425312a446a5572ab11f4b93b0af4f9bacc42e7e139c196c2dd2c4c95e9e2c49f92ea92beaba3b1e22cd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c173 : Batch (0x2000000000000000020000042009010000000000000000000000000, 0x2004035596500000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x5344d95e8d0c755a94226975493510966d058e2a5360cd41b1d562830912d3ac4cb8a942825065ac789cfc8cc5516ad1172b7130f69d233295795615624a8b58c2445c4d8e22697047c9e1289cfc89889b1d4a44e7e8b14aab5684babc505020e64919a812152eb74d889957848a1079848de96a5050a5cf655d6c5789dc454b4d53bbc24626112992123f922a141936454226795289b0f2a52a4f6835387709134913528f740a3c9b12254913779ec2763224552459366f0a0c25de29c5d14eff89850a048c84aa97ba0d5e22a8b23e5bc0c4589b3586f89aa586c5044cc6ad4b8489a444a04afa94888c6970f78cca55e05695e7e6d26e895b82ba9ca093f3c90b668a0c4d152b889a951537ab58e29c4b93a46652224f712e8f5eabcf61dc45adab71093355e42484b355aef085abd9aa94d90308b6392ea512e35850a5e26a96193d4451910b56894c967f090a97b89b11606d2ba2d8e54a840a12ba2d8ead66db423e129e9192a5ee26e8f66c9d56d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c174 : Batch (0x2000000000000000020100042009000000000000000000000000000, 0x2004035596510000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x1168d2229f09f2de3a0a6aa50b1d7baac548b98882368ed71de955584c4fa4c4989c71d5cc4d6e2847b12a44c8d3eb8c4b91522aa125d16234b2a5c4452eb3898b32344aa5dc6b958b1c51457bfc31ecf114187fa2226c4f922b38ea0d6ec511a5362212f1d263118982ad731d01e52f1d4a48a9ad728d0409e6522ac8fa5e3a9d6b858a849f2a45093e2ac5ca5d528d0b72c58e2ac889629754a741a55212e93d35621572725e2295718a7a04152953da0d8a20c88d6c12eb98eb5c2ae9758b8c58929252816b9451d5118084bac5c69d0c2aa28113b1189b1424f4d71880dce229559b0c29d0a29d2a2744f9ac548af37895a69ed121234d12a4f8de8b04a8a787458f60e6e337abe2a0b3488b34e845ae54ec508b27cb36281e8baaf13ec70afa099c5798e06f44abccee3b3a54578a8c74add04adc458a5555f2a31d15bb5c5d724e51d12798d05c7134185cd2c2e496acc14e99ae4af33d9d6205bd169a89122b37bb8c9b941b2848a269a51ca3bfe625054d7bb5d5651515262a923b170af8989da8aa723f113d94b55bbc0b35cd3522167130ff9891d3fe5e2ce2679aa9138ab5d2ebd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c175 : Batch (0x2000000000000000020000042009000000000000000000000000000, 0x2104035596510000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2bc5989f44cb356b5c26a63e8b574e842e262967a956b859c042af119ea55c6c322644ec242c35d2b112b6a0ae244489abc4e6215b1d2ae1869d5995b1380b1c117b9a9489bfdae44c89a5c12a9d84a3e899e5c6186a562941282952c408d71966c3a095b9ac4d8e2cc5567f41169778cd10163a966b251de2e45c8b99ea7c9e822e5325b6acdaf1718e2ce822cc4f6a2a59a8b74267f139ba842548ea36122128d09cd3535a5dce2e11693a3422cdab6951317093ccf6221655c92747d2c2c622e32128e8951358b93588d8488d55725448ec264ad75e8a511d2554b011474ab5d8e1fd11088ae52e50bfc116a58b859cd51d8484a93d3cae622d722216baed154d8ec059a49c509094aa7ad712a12f062af119eb8c54480c742956711a5b1c4a93115b833ddc645d092129521623e4af76baf65a45c2a62e951422853a222b11fe974ab8c4e885a2ea12a52ad708ba558677892c5c8895ba5a55aec724e5695e49c84ab6962c5117184962ead2128ba4a42d1198a55aebd2229289524f0b508b356826472c722eb318e59a848b873a39174e5278595e223315e8889ec5e95d66956b8c728e47488a5d5ee305bcfcea5495a25622b380b3682ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c176 : Batch (0x20000000000000000201000c0009000000000000000000000000000, 0x2004017596500000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x31c46b0c61af4618c3162c72f6aa851552c430f066b09761d6e229518630d56234cd09d5cb0c53a8ec9818b9186ab1565da9c2ad8666d1d655e855af4669c450c4c66d1c618bd4de9b653a861af4669361ad8629e273f2bf3114b6189f66d1ca58c32f6a217252d2ec317b03a6d950ad718e10d7264888a5454942cd618f74444a9115c8b97bd342bc817bb25121a450aa4889474a9eeab10a515295084750b6955ac662cb12a59c4aa5d9a1bcd711d3489f10c256a2949ad1acd5c9760f71306b21552bb5b8328cd94a22a912e1dca3a5e22956189515654b3410a7b5386d1729f2a556255873f055658cb5150b315893f4bc0ab45ae68e15747989b4a1835d3e6b12abb468af13f8ec4c53b350611b4d1454b69af755a257ae30245067981850a0d762844ba229f718b915ea919a1dd2a8319a2a212b47a698cf628ea9153293a8a0a5e5d0635ca54a5879a68e3a885c9e68f1d22f2940a5d86089a255e830ee89b0c4492abb5e8c3152f70bd5d8c34b8a91529b9fc4d92c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c177 : Batch (0x20000000000000000200008c0009000000000000000000000000000, 0x2104017596500000000000000000000000000) :=
  ⟨verifyGroup 7 6 11 0x18f1328e8e899d453989b0c13f1744d9622e54e26cb588b495fb2d045d98658c2c5d98632ca51339eb0e8317167458bb2342049565ac42bf3d4595152d8e2bec3314a588bb3b2d2aa5a0c4e5aa10a96182a67aa16582a6731323a45e7a54b2d5a30c5e9e4a8854d2d5196c4d8ac9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c178 : Batch (0x20000000000000000200000c0029000000000000000000000000000, 0x2104817596500000000000000000000000000) :=
  ⟨verifyGroup 8 9 11 0x1112224445bc4d4ac5099d1e2225626c30a52bd2a848c32562616152abc9a9529fc4e6ea105cc263a2c49c91227a954b86d0cd4b9ae9ab988888cf4b112785a3aad12a25552bb216425114ab0c888795790b5084fac55acda0898ac5090cb589554c57b1d0b15c9614ac465aab19a6184faacc35888894137b14af9430ad81d7e8227ea33d52855cf455d045d96214b3d55aa42ae72bdad82ed3e61a846189cd55725051162852ce65e57c52ce42e51a25d8616361b5d57119ea549485c94b3d8885c92f690c33dd8ccecda68c5094ac54ecb025d4b4189962a92a22b4c33c853b2d629f14310ab95593553c57e6b433caf6630f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c179 : Batch (0x20000000000000000200000c0009000000000000000000000000000, 0x21048175b6500000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x8b87b2950b2623f41b0c2a6a8cd65aa12a64e41875fa8cc66b0f1114090f6384badcc75284454ea964931041a965aa10a952b257629460e7e970a9a08a922f518e8a988b241534198c3d86c51353c8ad40c47aa59231c4f51622d8f4127a51683350a7cb58e1ee8b8bce542504afd443dece2bf5187a8662cb0a5116b91479fc449fc4d8630c9515152846b0c2558622e8b2bf315da968313029d96a589cdd4213da8a94529ef1d11651e62554a3cfe7b110bb0a9152c39ea562232c0de952666752cf62e3dc98ab63b414dd562ac272c3898b7aaa8489865c4eaa45c32e7313b0ab48187b09b4baa44452ea5619173dc47c4d96c56485cb0c2f606a704d686c397c2c12e96c4466ca58a112a9061d066a50653039ea94559412cb39064cf4e711449292e489cf54b5b02ad86959c84aa95292671117a88d557219a30d2f2912f1162830ce6a1095c088b0c34ca5543391520f2a181ca43159640cf2504ab30e1eec6236cec34ac467b4d1365e87f25422d2aa50f61ecbab9618bb022d2abb4cb0c818bb0fe7b1868b4aa954206f618bb286c39ed7c8593d0daa88a6a2e5b0b61d9d56504b70dac31862174352b1c8589d2e58653c2d865dd43dc897596d3414ecbba9434b6774152a5455825516a51674aaad86bd3ccc61ed7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c180 : Batch (0x2000000000000000020002040009010000000000000000000000000, 0x2004097596500000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xbf6bca484943334a7c55af2526b010ab6b9969f8a12e33922711629511579c933a8c4e4a04165964c713a0cb4bd155e0eb456198ebf80cb4659ae096aa5875b17f072a65eaf3136291319644dae284d7226c5b4a94568af2a6a920e2649cbd5fc1e4a2bc6183da9482a91254d863a6e264945d63b3f66ab49295b12d6591da2aa626c515644c4bd1552142ab66883aa455b1d362b69d41d86bf80d044f8bb838bb092b5d16496769f28eaba191515656a5e7ba7c528ab5689b2a6a3aad9ac739855c9c2b556cd41bec2a5363e8891129d65883d45415f8a915e55b3458b2c9284dc4d8e4fe1226b1320f25a0afd420d74bb1c54d6150a6b3923a2275b4ba0f512263ee7e15e9b1529d31e0f415685e8a2a653abf27293a8a5ec4d8b55 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c181 : Batch (0x2000000000000000020002040009000080000000000000000000000, 0x2004097596510000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x1e58e6bb3453458e7e83719ae09d71c9c89c74449134e94d5cc45522ac928156913dd1e221fc992262c94f164f29198b8d7a30c4d84baa58610a66aa5570111650937130de2a4bd418bd3d94f2ac7b6b9290fe9d61b8e82bf06395218a8141c4e820c740b8d6244cc50628bcd69b0ad0515ca958e89b8d2e55913089116c3112594e85cc05551c6405867546aa4222a9275c6bd5fcb407529b5d98a6d9a4e5310ee628bfa9d040c74dc459b4d8088b18679046ae556cd2c661afdaf0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c182 : Batch (0x2000000000000000020002040009002000000000000000000000000, 0x2004097596510080000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x1022b99c23ece952c301047dec8ed9e8e2f44acfc1fd9aa593b8c8ba6693b5c44489cd415b45ac627459888b15d899754712f89cd525508a297c514e354942970c3a8f454ec1e020ea2f47547a442e88f45a544aa842457a838754baa58a38c475c68b1c69397a4b263350771951a4c533111525057a0e388c542e5ae0be8b71a5e9e1b23e444284eb315486f0ea830b136aad2acbaaafc2c49f9389b0cb58a3e2613f87c1857a544f88f58c9e9a22e8b03f20e5d5caec718b99ac4d061af11051daf11989b44041bdaf41c88e665a942f5c6b15585326a7318a5060f171c626b576bc4423e7571ac4106b9b3ab628b01ab8a912cabc5d962cb5713545d7255dc68b9cc4d2e1018ea5c38af447e9a28e8b23422d2e9513136af5c60bd45a5c808835ca8f07a2974988831f880c1d1a2342ad62754ab2d7f2d0b12e6ce4e567a7850e6b5553c88db5ae53e02142b91571105c74b019a9012c49cae62294d3e9a53c4a972d722e549411172f6b88b20cab71c9438d4fa0c04888cd9482728b97b5d72336034d5288894314d52dd56397b5c9aa7229497ae622e38a92932c63c044b8284e7674a8bf94b5c5288b09a99ece975480be53ce28b6bae57a2c42c6ce972824d6a24d4e27963b8e630f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c183 : Batch (0x2000000000000000020002040009000000000000000000000000000, 0x2004097596512080000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x50ca1d454a1c6957da2c7ba5e2e52f71abc4784693f66aa506bf0a52bdf6bb1c62e40aefb3c91ee32ed4a2ec1dc96c448f0ee8b71afd5225e41bed5e7b023e627987842c443cb1cbb0d771cbcf77da7c49e825c941122b96682beea22c7b0868f33d1d7e26b5338c98ccc988949cc21a5d72cd1164c58b39a661c5ef2d15a05730953b3cc48d4ad0428e5db394757927056a24b74712d2f65fa3a2c2342fd1d721475ca46627b71afdae17e951ae8ac94a088b5f9eead10f6b89a84da3b5e222cf4711648cd46babc87887d0c35a34e697668a3a2d7e10238929a69cdeeb97daac23d760955cb1d2e25d2f09b1fb2e1e28e21e970e6254eb4771b1df620ecb1731312244c4aa441652ab94592ee35f88f1c6cb06b458b9045ae4dae363bec00eece7363b8e1e1d4929dc29aa55c8849cc9da2ce3b3b1df6a119a14c12a8e90f2847f6739b8d8e974f947076b917c938a6cfd134b8aedd52549df627d2729a4c54a8b262085a6a5b315c941849ce1ee3051d72426cec77daec5160e8b8a3936a5928ad9a8af45e9a4945293ee387b2c1ed5e23ae344d164d8a698ee3a392945423d2a31d72172954dcc66abf378b920612a7363cc52519a5786f19a7b938b94bb8c5fa7e2fcf619a3355a7363820448cd4e64ed1ab931c17d72cd4bbed56b1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c184 : Batch (0x2000000000000000020010040009002000000000000000000000000, 0x2006097596500000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x15304e975a6daeae73098ce4256734db596725cabcc68f190972cd7e314bf14fb0d06024e49486bd76673f16631653570c908f65aacf632c31662952c52f478cc0c2f425e7331ab941a78b4d3c315c612f3998d5cae4b44c57e4c65b570b35fc9ea60e3aaafc465555faf65f132262a489a958a26b1327ab35f862afc5298ad722644d8a12a93acd5623cb349d7f01a0855a543ca945f8c52664d59541ae52f139695b0a0d852a5052d24f4d62ace3317282809392734f4b9398a8e329ebf1331c62ed5e9a116e3a7dd42675da08aadd69e175abca441b8e9b6798839b8d2720331029507311074f71b353e14f98ae4cb10632d5655d2ecd157558718e3a7cc52ebf2b92724f0113d14ab3b3b5e2e52c506dad7424313579ec542baa5e5682506d731978b6a943c95507f1224a9e6c73da6ae45b43db16a56b86bccc53e724e52f3689cd3497c54cf5502ed9cb1d35af3d5cb8c4267a166bf27aa7a5dc614a5b69a976bb149e89126ca238c4d70ab34564e23e294c56697f4da7c06a70f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c185 : Batch (0x2000000000000000020010040009000000000000000000000000000, 0x2006097596502000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1537d97626262a9c31a820bc988adf679132bf5981e58e2aea95fa2c27315aaa325755f0d7879e422d72bf98a9c66a62545670adcc6830f3c8d726a955facdc67b09bacc98cbdc635ca705c9cd3ab30914557221f2f98b8df638c38e8f19084d9d2a07b4aae4a7a3bed0629c1e48322ae3aabec0f2954fd1319468a3ae4af0d77d8af41a2c3f8fb8aacd2e9f038cae9114738b5d7e206ef23e51eea28ecda9bed2a4fc71d349dabc4f92227c4ecd0e3938e3578916bd5632119668e31713b28f3177c0ca388acee6e14748afdde0a399cf7198f8cd0f6b106793937b6d4e1ee313e0e6a75891f33487a5ab19d813eb1bacc496a66d7151129c2cfe073ba38d72fca3b345fa24b08b1ccd31c88a3b5d7e572ea2ce954bac6a6fb5caac162a513a2ed3b52a2c80aa59640c898c781a6c7798ebb3d8b131c588b14eb2c538a72bd364f612314790c59ea2daefb1ae8098b034f8a514ad713b19b039f885448cb190cd549032bd3a4f447b348952c0556c91535f93b63866a7e7b28e8318a970d75c9630f202335ae4e58ac90a797afc9484eb2433592739d866c045899b19a3a6c6685ebbe8eab8184fb1497bbcb1193135d827737669375fc045586bcdebf19055b36020cd8ca5d8a24e4522a735fc5c448bf47d8a1ec9b1120fa91668a704299d4a89156915c9e426afdae136bf2be26ec62e44f89fb4a94f2cd80c3c458bd53840af44766ec518e0c6855c81d4d73762c652e0fec507545833a5c8b3e9369d5fc4d662a41cd7ab9054afe8e97c64558bb4be321124e9cc4c5223152e2244ba74e74f5fbbc8c9410996bd7d7f0318a15b44a0c2bd8a978c84bd7c2a6667b5fc4dc6b7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c186 : Batch (0x2000000000000000020080040009002000000000000000000000000, 0x2016097596500000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x9ea331323a14bc7d16f62544ac04e6bf14bb988ec668ecb02a593012e294c658a4e5412f6b38b6d5d2da5c64628c5e8462a332d1dc7e8b4d2322ad29a5953899132329a8a1232b92fafcc505e9414ac657e732122f74b8cb2e8b5b09ea5e2624b352534108fa0abe23e4b4b24b431928ed1d962548f094db5160f2953fc3dae4b496b1494894db67a2e4951168f55b5c1e63a5c94565c069a23ecb22cbb18a89a5c22d8a116c541b2450527153010e71f6594b1672fd8c2fa3daeabada94a88794061e4f49aaa73926b519697128a948a2afd62b78c832ea35f2e3192fc6b841a8441ca70617ed79a9ac5f85eafdae17f1d809fed235c5f8a0aac5feae027f0c54e65a163452c6274d6b78cc7e9a2945c9af2d17e5ec645f8ab928bd8ce9c2f855a965a8cb2c2fe0247c4cb5e5a0259d57eb78c9ceb6b30a1948bf8082c729a6b5c9993593c061f151094949997f012665fb14152a5152c54b97f5f648a2dc4a6ce414a62d169a5163b5117e28b255096162d065b07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c187 : Batch (0x2000000000000000020080040009000000000000000000000000000, 0x2016097596502000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x48b163212a6bc651a08fa5a5492b5d56bb1ae83894925a0b5c1025cb163283113103196288cc4c0f24b40b15729712a28a58c653a24ad79aafcde23294856c9682d72260b6204f2918cb144c8973983fb5c62a453abf5b8488cd38d1448adc5c895274738f8a09725064a45adb5d56b311924a83a1494a02a5027e0f3d35823e826f89b1450a2a2a4c644c36952912122455673428990a9479bd8abf5d8a50e684a5c8312e41848a0cca18aa547aa415726176a5809ae0af52bdd0614a8f89a2c57a322c50a226a912e89abd8a8117e13abf45820d2220cc54ec1c20d5223a2b66e5145a955e162a514b154798c5a54b112f75287ba5c56839d4deea5368972150229552ab0834e8632ad5a18c41abc808d799aae7a21223e4aa51030758a7d96c9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c188 : Batch (0x2000000000000000020000040009000000000000000000000000000, 0x2096097596500000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x1670912e0f69d5e8b1dad67190cb4fc5988f16671147a2b3596ab252a3962978c90111994d7c47eaa0e2a2acc55e8a2e56e978cdad7f03096a7f1f0a94ea825d094d5d53475fc1cab9574ced62f45ea36be4cc4fd522756626357b5a0c38ebe55d4fb5a5e3251446b2c20f413297259957506065d29f350855c966283532e552b75fc4c8090113651457afe034d2322b50114580d3556cb778cb157283295498ec383880aa4bb23263976b72a654d3a63b0e26276ad2dcc32829daac8c94754682618ad2036955e643167e2aaada09471864ecd741808b7167abcec58d1c559862d7519d8cda3cfe334505d5695fea35f16f41928c33142fd573f8cca606c9 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node211 : ClosedState 218 (0x2000000000000000020000040009000000000000000000000000000, 0x2004015516100000000000000000000000000) :=
  (branch 106 (branch 128 (branch 115 c160.sound (branch 139 c161.sound c162.sound)) (branch 98 (branch 152 c163.sound c164.sound) (branch 92 (branch 125 c165.sound c166.sound) (branch 140 c167.sound c168.sound)))) (branch 115 (branch 125 c169.sound (branch 128 c170.sound c171.sound)) (branch 121 (branch 125 c172.sound (branch 100 c173.sound (branch 140 c174.sound c175.sound))) (branch 127 (branch 140 c176.sound (branch 131 c177.sound (branch 113 c178.sound c179.sound))) (branch 133 (branch 100 c180.sound (branch 91 c181.sound (branch 97 c182.sound c183.sound))) (branch 136 (branch 97 c184.sound c185.sound) (branch 139 (branch 97 c186.sound c187.sound) c188.sound)))))))

set_option maxHeartbeats 1200000 in
private def c189 : Batch (0x2000000000000000020040022009040000000000000000000000000, 0x2004055516100000000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x17211ab94a8b10cf1b6ba6c35c38ca65370e099670a78718a5e7e29eafa942e44fcf721a6ac5de31414dc6a508b4c95c9f8a173b3d2a4944bac4255c627e975cc8453daf115eabc42e7e23c155624b838cc5225551ab95e898874a3c4464931263355cd146b8af1f9112d6ca42c2bc774f45b8c0e63f6b94f29a534b53dc9c2b4ae27d1eca2b5cf1b4aaacaaace9f9670a198b54c51022d89f8c5629a83d8758fb54ce9ba38988b531a3c64e7e7b0d55a88f1234738e444783ca3daa5993acc19e4cab5063244cac4f615a8313f3bd627b4b8d553cc5083bd922354b3275988128e7b0713dcc42564eb313517c7399ce6212733fa84122710e65741885c24fead55826345a39cc2db4d9f9312f696c2e8ed715f2cab4cc68e314b3c2e7f3b0ae14a7b2f87b588c517dce2cecf9dd3d16c7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c190 : Batch (0x2000000000000000020040022009000010000000000000000000000, 0x2004055516140000000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x8d192a118e27c46b1d728119e4aad46393b1734d0fa529df4753b5423d3e51c9dabc4791a7d53857a9c9fa5d7251c8cae48209f3eb5c4688d4bae4a6bd0b4af5722f464ab42357ab963892ae55e2948585f5eae45cabca39479da9d022764c6daa52b24268ea714f2354a4fc8d0633c9a57ab967a2c4894225c9f5c8c15a823e8ea70d72f8a68da5404e7e1cc57a3898a5c2334f4788d4b82fd1ce6d72983992c3994f4597cc2a5c3ab95e83113e3f9cd930ba31c31e9e4b29ec9948ef17a4ccc68f8513fa791927c24e6ba1a7e57a687f14e73a3dad5aab0ae9f68e276a3b557235431d728cd342958e122bd122c74782d94ac73fd1e4eb3018d5ab3a38652d4d511646d4aad538a7c6dae12c4fc242cd1627e121fc9715a5385e62a508b9d85f59b559e2559212a9712ead102458b34bb55729b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c191 : Batch (0x2000000000000000020040022009000000000000000000000000000, 0x2004055516140010000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x64c9c5ea771109fd66363248da95cf3117a2cebd26aad26ac5c4c249fabe57d8a22229ad52cb049385ac45aec54f86bcc4889352ce83c4c257a6b24e223472d260a4f4d8d9475568a23f392f4aea9a29eab6bc442235d9284ed4b11a69391ce93cec84a9a136324666747c5b1c4e49cd367e0e6af06b5c83f62a7c4f8b933b1e9e4d450e9b1926b0193b8ca6a9e14d57992c18c8bd155b5dc6122bb3b0cf893d96f35d56cd45789f62855a34c3cec3151aaf52d360345b3883304b913f64b5c64c042057311202172832d6220fa2854f094c82bf1b3da9d92c518e1373142592ad17251ca7c6e6280841d3c419373f4f84f68b0113731739390b9a3a7f110ab63cc6161fcb59cd7b0a3cf60284d1416cc7a781fd8f0993b8c9ea9e4f66a39e8f1bcf94f27a53e16a3c24afa8ea6c04a69478489cd3d476bc47064d44fef74d18e9d84d08b3a9b57311060c9cc628ac5a6c0451e4a24ee39ec26cea526a4968e27b1b172c58889ac6e62bdaca544b92a4f8a2abd9e4a49dc4582156d76486467f290d79f8ab156c793b255a05769b6771c9c49e764669aac829ce72729b594ad141ec9f16771a564ed70aca546052a46d345845ad5f81a6a064e2cf5529b4507a5851a6b2b244493d36c2799fae57a24f4d046c9e764eeb242d01a6d15292764cc93cee9a0ff4d2aa8d16667ab49d927a6e2d8e2ab590b393ab33b14e1df0146d368a9529a2257a4fc3064f4d093cee9b8b5c93f949e54b21 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c192 : Batch (0x2000000000000000020042020009000000000000000000000000000, 0x2004057516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xc70c9ac82897ab931d629f18e25427d621073ab3427d6229e1709d2aa55ca2d9e9b15a1fc52b1d72262cf12a35d17212b852a845e9630906d5283f9b562b94faec6484fcf28b0254c2751ae7945dd64223c4b9479d8ad19abd6ba2c464d0a52b9b38b16bd8cdaab10a49cce33c5c8d72dac51e33437ab41bd5a1be4ad708f49d5a162951550e52ebd5ce3c479319386b49d5ae7558c715a95156d50b397d8e3355a20e95046c75cb3c6b825d9eb94a8ad54d3eb14dccc51d7f1920bd6758a7c5a5625fe1f53639532a6335633b058d346495e8614dc8b36c74f578a9cec315cf4f09558b5c5c8213671fa555ac74d8c518ae70bd84d9c528a3d4cde29488ae53eb10aeabe9e53ea615ebd0bda6a7e87215d854c7ead00ccdb2556b1c222d71222352f675caf42f69e17a73d3ea62b459e9ebd29ec9a1c8454d8e17cc7b38a1e1c15c3908d299ad2ebda781252e5f15a6b8a12f896a8450a4499a6e4ac7a3b340de4bab5620c766c94669275683c3358e27d5a59daf43648b91725f24a29b4fa1d145c8ae3bc8f535ea555673111679115585dcc423d422b556c91315293156852c1d72cfac96724e2f5734f19e59e0f4315e5d42e55f87a7a1f53908b92ce9712e4cd9e28462a05ceaf0957387f6483fb255a15d72ab66a0c116ad15a57447d3d16ab0c54aa7dae294398734f916ad639aa04c6c68b55d0c13e7313e8b08b4f9ed734f13b9fb1c4ecc990c9d7ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c193 : Batch (0x2000000000000000020040020089000000000000000000000000000, 0x2006057516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x80d4d5d052aced698a3253c2ced681067ac66280a95aa1cc98a3254e728b14e3995e40d5a4e44e6a7311316adb451dab1966a6d93712628c898b35aa18ea11365e847b3d4ab32322f4cf598c750a7c668cd9889b8cab5621cc9c8ad8ca2c928bacc431ea73966a32162a52b45fb36da9b64d949299a2ff2724b5f90859d8c9fa076d98859a4ed52be3564f254e603590bb5983eacc58ad57e2cc83c842f51626d673b578bd17ab31aaa115917b75afa8a29c26536b3a3afc4dd8a27256676c5afc85d729053aec2cdaa7d9f86adce7a2c4458cf0f2bb59a96da27abf17659858acdaa263470a76acf6be9b75854d5e22d6209ed4ce695afa6c3ac55c0c2ae075f4dafc9e8a7318a7528b529d32c566c449b937b1937b382537599db45ee4e14f8149e6771127998b32333b81da49386adb494dd5d75d131bad942069bb4a4e131b4a8b7359dd640c98a66466363766d868e40c25a18dafdc4ab19b6aac5798a2555a8323226c4dd76625c4b1d84888afd86336d66dd418ecd8c84aabe0367a79390b0d1ed22d295b1cc446c96ae76d080a557f5f7591166dd4a7a5229f294458a1454abae036713e0b3bcbae2257c32f79afd8e633da989dd7c6698b39276a9a4eb48b0cf4bf84a70b63baceebf312ce3ad2a58e4e49d3b2c33dafc06b335 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c194 : Batch (0x2000000000000000020040020009000000000000000000000000000, 0x2006057596100000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x9156c24469de0912ba76bda3ae47785d662ad8494f1222f51f471160ae850e6464da8b25a9c0c661c789b9d8094da9ba3a5d72b104bae60626c458fab9598b1a9cc716d4dacd4a31c0fe9b38acd5a51c45a6a711728d5e89715a5398c4b8b1a2d3553c0c9d879b6a6ab3169bf95fd58bface76c7ac8c71255294331f6d081b6e45733b1aa2b6aa15a6f92c26ce0b357ab45ed43a785ee9f5faa8b308d63ab45988d5a93f58a96dab990b3c4a85dc054e71898a6c25536d75a8a9c2458d4e71ced8a0c1599e4988b518263a98a74d676b16a9032ccd71668da545a97277ac49e89ea34235c789628b3cdd4f27b479acec4f4f2176ef588eb27a8da677526a6069a1ccb32ee7b6326238e7b5d1c61e457ebabb84871cf5d649075418836384bb1566b94ad4d7a12acd0a5539010e23c8a7a9a559b5f0b4d4d9a07953d4cbf9e82a76353a96033516266884b0452cf5122fca5048b1c599b42458e2ccdb5f4db3602097969b453ddebf1479a84b88f5a9e566cd5cb54a98a99ed2a1342c4db555c88dd1cb3aba3248d1c70243d332bf63bcd4c668a3d4cc731147007b2c89c6acda7a3466936c2b99a831e130312a830b981d1c25b3d4aa6251ca3d65735377af55659ca3a0c2c4d513e6698e8e19b4714f4ad8d06b90b13281fd3f073c845ac5aa2caa799411e0e7966acc31d062542953eb1a0d4e13e5b0792d9fc22d62d5016d1ea7b54b2cd59d7c4dd4a2e5621619b816783b19fe5ab9a79314049892d80acc5885d6c3334b59ab9a3cd59f11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c195 : Batch (0x2000000000000000020140002009000000000000000000000000000, 0x2004075516100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x28e90ae4c513b5e8c3252c10c7598c94dab4a1a764c51ba3af562d70d5ab8a2b558a7185957a77ac68e5743257b31978e31aa5769ea1cbc31571a7c4e6b092aea2a9e12f6512e08f57d951b8d5e86493e6a88994d5cadd7b57718971b49f1920b1a3b1d561562de528d15d9495753cd6c945ab48993929f4d5c87b44c84a269714758aaec24bdc6bd6b89f0c9136b8b9e762f69f1309b6a8c331ca6a7cdf2f6288b28a2c5aec114755b1c2acb160ad42855e25c9093136aad7263b542bc48d154f4d62625e5ebd77c2c89a8a618b9226c36289515e8322644e8ac1061a0572b529e1ceaf44e8ac5468af38c116a74ab142ddd608d53a2cc735897cd4eb113a2a6d2aad648c30b4ae69b3b26b09147a28b92aeb0d169b211455993556c4dab01 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c196 : Batch (0x2000000000000000060040002009000000000000000000000000000, 0x2104075516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x226baad73f29a38d611c6cd2e238eb31362d5ca38a3a4ed7b982948b63b5c9fb8ed651c31f1a17b9131eea1e6ff3fadcc422d4242c11aab23a8b568b330b3f15692e1d9a474aaab347c590bb0b1dae1599fc2c4767e14a8b5093f55b1dde4c4a193d2d33b5aeae06bb8ced1d9fab49e84d52aaf29e8eacd9aab095528c72773156b24c19559d8afc5e7a16f3b14b5964a6aa171c244b98e4c498af55617b099e8bd30ecd058cc67e971162556a0b535a249f94f98a7a955e88f27e29ebd98a7a9566aac22d4a1de954b89f88bcca5445c9556c70ada952a14f4fb353d5a9470efa78a3dd67a9555c6dae1868f077d5d2a2cc4ad5d9a9709eabd2a08d9ea554a27a9566aadc7111c61719893b4aa962213f63c74718a563cd62631c56aad3b28e5358e18f4d71b2449d4a49d2a26c3c92e9528eb559827d038562c442ae9eb28ad15a97a6c759b01 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c197 : Batch (0x2000000000000000020040002009000000000000000000000000000, 0x42104075516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x5e8a3c95ae262c715a4f52b352622567b1771c249296571c4426d862bdaa2ac55a5453506c711626d175788363b555a1749514d0ad3fa554ac753935534295868b055a954e156b525d86950955284729a22d4aad66b1dc7012628885ec2e2623c5ea5485845aad9aa1116ad21684e64a393d8484acf6231b28688866d5e0614b392122ad9b4363ca5ae19ac7286568b72b69f2918a314a31112e25d4a14fc2d944ad65565b8a1a8b570adaba2c595162352f3f63c2dc75519a4f6aa252af142c7898c90af648d560cd4638cf4d85d1279e982796a8af136c315ec15aacc106b315ec96a889c9d8ead166899354a84dcd5136a8a563b146496e11d61ad431d6ea5598c90c957c9cb7568ab94f8ec4cac92b2f62da4599862d4c526a30e7a6b478b7254598b352b148e8b31fd4aad638c931c608c14fa9c2bc57c9c4f9164fd5e9b6783cabd82b314f9a89ad6626c56ad7e02e7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c198 : Batch (0x2000000000000000020040000809000000000000000000000000000, 0x2004077516100000000000000000000000000) :=
  ⟨verifyGroup 9 10 14 0x44cdead11e4d943136d72b2a7cc6070f29a25c670c76b9bc9cc4c66c9fca4df33568cb0b936a6ca6a7d9b1915617ee362887aec5d89eaecbfa9ad4c58090f17e71b1426e9898d366289b5fad60611ab92d441aac1ee7e106ad2d70ee30b94d848b15c68114f8995681a2c4d84bcfdc628e9ca059a139abcfe272d29ea18c5162d718baca66cd9c85feb3432534f98c3c4d8c8ac4cd94c6616b717627a5f89ea55772d848a743c29d7ee31315c84ac266e1cd7eab818bb1564f4bb96c262e31c27e32b715e2bd2a13f5bd5532bf04191ead106145479d51a958ca1ebb2321553fae441a5428f1daa85f3d9092bd06915faae16bd13729dd64dc2ac3cafcd651445cbd422a6ab0635fc5e1e8cb8e021571109b5bcbc75875d36530f09b2856f19818b71164c52ebf2c658c50c4eae888a10a15fa66629b16398aac25c4bb35c60acd0e62b955c3c5b8b716a2c74d19b5757a5dc62842856e56ae55617e2fcc790d1c6f18eab15a4c5160fa754082e4ea6b0ad289f4dab74dc6616d5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c199 : Batch (0x2000000000000000020040000209000000000000000000000000000, 0x2004077d16100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xd7193470e38ecdca999f13062a5cbd8ea231f27a51dae142c90a1142a561827d2a06e4d52e9561a9498ab5933d71c5c264b58d854d32bf27e5a27d9e19e65833d5b5f8da7d9221e9e9e40ff533c96eb321e24f0f618c364a5443d6e49c61b5e71c3d3e3245cc3c6492d9dc9d2acd09993a1e0b396c6c9e8b396c3d3e06351e5ac30975cb3d2ab58888cd144be8a950b39d8aca566a3249e9794ee6a9547c3ca98992553d96c9c17ec94a848517458e95b17e97d14408bf45d4cb39ac4dcf0116635c659aead6490f3245aa1e25c49e770f5cb56223140bf5a68ac5a38c526f71afc7511618bb13996b0c61854e733d9b9474f4177572858739157a3818d2f3d1fcc65ac58b84a54223d6a5eafc5da02ad1925f8a9cf46ad1e220b55dace5256547243370bb59ca459a8e2ccd59ec46be9b095808d51ab5998857f0666d64accc62e264acc4c44dab3127a28f559b8ced568b218e82bca790a2c265020914ca2e3ab30d64b95e2c3212b31353af652c573c1c65851ebf071136289771adccf13647d8a16e9f71cbdaa2d49912113681b6a0209b5b97ac512f71ab6aac98e8b7053b8d6ebd16e2f525aab24af95f071d7ec7591c638ebf579e880d7e9a1af299dc3e22514aacdc12945d14538539cd173b66c6455cf261c9cdd51611b3b277552af458cb1460d7e18c5fd7d364c45568a98c744d937af9475a8b517a8126c33a6566164234b28153ca58b071599e8aed1e6e28f732baacac3670a75f9655752b63a2c05cf03 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c200 : Batch (0x2000000000000000020040100089000000000000000000000000000, 0x2004077f16100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xbb09564a6c5b8c94de0647c40c3d76a521e43d3e89b54132954d881942811179aa558631c8f9532be2ebb1562d537036aafc2bf1d2fd6e2d29bced4e18f310514bed216ed5afc742a6639a8991454cd3e3a10c514d5c3d5d3904690d170325a959dc4d3653c29f1a93d4c295024b58f1f2764768b07139afc5d761320a583c76422c74523e2e8b20ea293526b2d47a5451452c1e3a4dc47533458192d4a89cd4c5c6c7458ba0586c504ca2ca7c7453ccf3acd58e0d58eafc4694a3151ea709552aac2dcc79789d8b745d5c53d3e269b81841b5452a544749b41b1d76ad12210f4acb62213e40a442275d96a663a254c514589abc8f95e564a9c9d871112d6289b18a2bd3235a2c756a0ab3c8af10a63a6cea47c3ca6d331d568c7484cf2c619f69a2cec3c98b171739e8ab31e6293c44a28a7b59212e93d44d473cc74564ba1e70211fa9aae7912d2692a0becf3c8bd3644d8b3552945169a2c742188b2dc3da849942cec2dcc52e88e8459e916b713b4cb14f2a515a4ecb4d14ab88f93cf62e26457cb68f26a14a592bf359da2e26af2d20a5afcf67627a790bf9e93db4db63a2dc5b95935c76064d45fcc4b197f1d4663e64c2feae432ba57eb2264b731eb66b2f6cf89a6daab3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c201 : Batch (0x2000000000000000020040000089000000000000000000000000000, 0x2004177f16100000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x2bf3b0c7abcc4c39335b93bafca455466d14668aab3536c99d828466a9d1633536c91579da8a4c4b1d145d9fade522af452e21e4afc4ec22b41d6e2b0b36eb4f9ac6414329618a109b53cd59a17e7f276a78acca6ea792bf1b14f3c95f8db0c4b89b4a5973593d53c42dd49ea9ebaaf4f21322654e7d60acc5282569f3b1bd660993384099cb39bf06b3358acce45be5cfe53c4a56b9d9292774fb89f44d9225a6aea7d654e8b89b144595a32452acc6696abf1295989fd647f5fd7d361299d96a9b09dd5e72294e608b20652acd5c1b8cd654c74708194a633b4da9c1324e6b3139493109189ca67624359514caca63ab328a2d5378883392e44c5e99d32b3132136cd368a125d02b594b0d8b07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c202 : Batch (0x2000000000000000020040000009000000000000000000000000000, 0x2004077f96100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x2ec4c9374f8995f8c789855897cd54b0f8894554c5363b5f135528fcb199a50d271354f4f24d5432e33d4ad64564f2cd52c3e2ec325e2ae0649c9ecc61e12da7a3727668a53349b8c1cbebe9f18f130cda6852a26b3038e84fcf44f52b271353c93126b5952b0ca1b345694d29a2fd1b459acdc2db352c64a89566d668612a8ea9446b369a5c46197b84d6423e6215b31ba852b0e129f0a15f8b4a95868b9ed7e2ec927a53c5fa9f3781854d56b319a9f878a7c0c29ab38dcde3a2428b14eb716e29e53e6ecca06361877519b3187a7e5e2645fa842857e235868b0a111a8f61a7c2c6970f297a7c9ca9a815b94d17f459acdc1c66226a1e67a4d5028f93c3e2ed5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c203 : Batch (0x2000000000000000020400100089400000000000000000000000000, 0x2044055516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xad15e79accb88ab798216e735151b8d0c4f95e52bcc52c7d662e418ed22e4a1b3de6b39e9e423d66bf14e638b9418b931d0b5582ad7ec727d773308b2ac6081253fa8a6d720911ced2512bd8a9f79bdc62840c1c1069b5cbcd3e3fc5798a9916e2e8b72ed8aa54598513252b3c9bc4c50ef231b43a8c1c19e9b7995183e442664eb559c845ba7a1f47e3248fa889bae8cf157675c8b713f48aac83a6d7e2fc9f95f4dadd8a4bd192ce979ac8cb3d6616e8b50c4f4fa1ae86451225acd45b88b559074dafc4f9562950716f434dae43054a5f93f4ec18eaea38f79fa6d6ec51324f53a1e49f2dd7214b3cd1cb7528a5ae429797af85baaee62f05fdd6be6b4dacf322ce26ebf4b55caf8b6d7e97411564fd360daab17e35a6d722dc5ba958a2826b33d675903ca253e27a795295f18b694d84db14bf116b30b35fc1c4f8b9268529347ab8da5022870790d449d8266c188aac22d6ead4889f166b75c9412cc315ef3f4dd77161dc20a6c6786b19f5d228b59aab44f8415b89155ae4bf13a276ea25cb75c94116e5d5286b4dace8b03 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c204 : Batch (0x2000000000000000020000100089400000000000000000000000000, 0x2444055516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x7bc4c44e962269593dc4a5862a0e8222e348459d6db717b8911ef5d93ab42cc2ceba46a062652c89a175dac88bb1462835ada8159c4c628af89d74ada0ce48195a156952b649d7e812276d0c2ada0c642de6e42e62276b92162e4bec146c84316823dd5a3deda4e5211ee2af0bacd155e50479888d752a33c24536ab81d3c4aa2e3dc8bd74fa4e448c0d5b3b5c94b17e222b3bd95bb9d84578bf558bf29567691173dd4aad05facd3a22eb34a88bacd1e45c8bc45721f617e9585aac4f9f65faed235d93c94578a713e64a54818a9c4d9e98ae4c640c3cad53644c5fe2643d3f313258a14abb18a8b1ee9f0b95588cae59f0322e558ab0af5db144cd2ab90af8991313f33a5e4d8229c89847f43271770f4aae59f5d468a509b898f28cb14bf10f6297f6d0a7899fe3154a18aa53fc3154a7fdb70ac1041bcd5e5f91317e52c9d675b4e93943c3dde62ed1f09b63c4c5591f5da354a44d2759d6c41a1e8c818cf2b9559276343c966a15284a93624506b924ebb46b3ca58599de4e14abb2ce1f3156cd4898bb2fc5b8bf89c0c7fa0e1373b8984dc4d7f2145890933888ff87a9c6496ead2764d849d571779826cf2890d64cc7fd4cf28d5dae53e12f89a6c8889b0a545ade270308b9d8850baa75284be5d53025a850aa75cc3c4f96e2dd4a27c47abca58b852a249914a8f09d13a8f9a9ee2727022d4a5d21f319dc856644d171722e663350bb7f9172ac19eb33ea855e710bf6091714f0f5d839aac7fa0d720bb34abc2ed4e7d226578975581de4f1743d76b9ae9070b9578b4c9d771744e8a8d04bae6061579dc4c5d9730790a6d2b3d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c205 : Batch (0x2000000000000000020000120009400000000000000000000000000, 0x2044055596100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x9d8acccd3640d9ecd1315284face95235733528e57d3b5285f88d9e43c8b32febe954daad9b3d08da84e61825a9cd360e6b971846d092d4e6a75d8b910f5c8bb849e48c89729ce6212794da556614e5d88da948c8c69f12f035ca2c1e4c611ba998d2a9b0ce43d19458775a93d4d4f2b367cbc52d314a864a9c59b342cc59d467f470f33509d0ca8b538b49e5672f92927167ac9871334ae2e9b3929e2e5332b3274acd63e26a2cf3b4aa6693ae4a5aa2a294b9ac263227f27109ac8734fd9b451673d23256484de454613655b64a2b37b2b2b4a567b470b3848ef4aa7b2f1594a8aba789b0c777a56623bc4f5662e4b39ba6d9b4d8dbcc5f84d4f6bf19ebb1354cece2b2ad2e4bf111b4cce8e4d52593aad2a4d445c24a68ad07356aae4e2b613592fc3244da955a1253c916ad05363ea39ccaea155b358f0b0c14593d3586b49d762b413ea0c3d5b3512e52b358e10f4bae49ca1e27c87a328b2369b56b1c4d89b14a8b6491b2caa5a6d8a237710fa9ca1e139b39ee334d60a9c4f8a513615d32ad6393d1193685727a6339b241f67a43c11e364491b9f98e9a8d53aed2aff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c206 : Batch (0x2000000000000000020100102009400000000000000000000000000, 0x2044075596100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x14f28f610a3d2d5156d949c967410cf2766b27695568adacc2362695a0d142e53997853a732f2e95b15b9cdd4b8c242ce1252c305673989db53a2da59c241e612212b946b3d5b35286a082b59f719a93597a271d16d5c92e8d95f0abae4b3458b914eff60dae42063a85ff1b1825ec59c6d40e2d720771892f4fae5ff213c8b3282648b9286d2516971b26a2e5fe2cc9d8beaf2aea788d7fae42bd724b8578c34b98d3a0c29355eb946d16ce17557ae47f8b3bfd1a6397ce425cfa2b4bd8bdd1d2eb9c58b38b2dc68eab9e6762aeaf304ca857e568f61a2c852b4d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c207 : Batch (0x2000000000000000020000102009400000000000000000000000000, 0x2144075596100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x4f45cc5c3349d1de95ac96949c53566594b4d354b59929279ec6c938aec9e6b13186335663042967956d66c39a91d294c10a11cae5de19ab318623aad9ad673d0a68e84a9ac13accb62cca2d36ca27a5149790d1e06b94d884b8c45d09b992181ae4909174191e45dc6c34688fa3626a8ba36951cae445d864f48fcd49ea6a4b2129e91f9a975728d0794b91f2668dcf426aa2f75c8750851d5664b66a6e82ab13620d4e23a9b59811d9398d4ab367840a36a711e3bcda11e7926a8d4faac11e4fc9cc625d36b35c84fa8425d024752f2a29e9e4609ad3eb909b8dacd8627c4faac8eb3caf88ea3e4eb36681067b4fa9c1067957acc5794e12731a9449cf2af59b3c33cab56823a50eb28f1ac9d66cd0a74f89f226cf2268ba350627c3abbd564f411e5b9398d66b90a525d0245c4ce2e834f8479bc11e6f8e9139a98c0794ea24a3e164e227279a9c566c3a589f04f5734e945c2c9cc623b0346d36b31560d71d13d8bd6d2e3bc475eeab9f84fa6a632364ba6d66b913e4748bd6c4093f3f5791d27d5613e63236474969b59b3682b523618546c6e4246c52c2428f095a54b590a56291b53d9b4d929271867788f93c5e7a49d1322e899435752b099a893aac5591757a84458ef57b144b92145808d7ba5e2e3bccd90a2d5e29556ad1561161f6ba9584852cd626a7a584b8ef45ab42368b236c552b0c4d917719deab02428b52b0626514c184a9e6e116ad0793bd36ab1278485595a954da9c46c8da4acd77abe82c9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c208 : Batch (0x2000000000000000020100100029400000000000000000000000000, 0x2044077596100000000000000000000000000) :=
  ⟨verifyGroup 8 7 10 0x222212c3c1a5e9d25e23cabd8622cd0b0933adc5e834513340d821415fdc44e6eb451455f8c360947af859a86836d4ecd4478bcdad3a2ea9d9a99a0bf3345f99a9d2e67f41af8998b39fb3413b4eacc81cfd7e81a8c748d82ddfea125e13f677fae6423044b9de42e42b918615e46c86174512e29ec612e639c820cfa632ce2fa3642ff4a8a146c51542b922e8eb0d7e40c42e42b922e42e76a12d2390f65391755b242429f5c850a7c5852f2157bfd9b4d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c209 : Batch (0x2000000000000000020000100029400000000000000000000000000, 0x2144077596100000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x46cff2fe2571e9382fddf312624fc6e9a14a55c9c2ad7ea18ad296a3099ac5c668959e9335466b1126a8d85ba5d024cd1b4f866aac224fab7818ab0ad5fb35df1d27a898a79649393d3c8b77b9bc669663dcdf3f1de9acc63a2949713d46a7c5288d23d3ebb0f714b8f4192eb70892a28fb388123c93cd4c6b38b87323639a7c46d3eb51277f89f29c0da8d53a554abb0978ba12b723a226360ff31a952a4bd5b17684a0c254b784a5e2ec36483be7ab70912cc59c0d6f1d0b78dcbc46931488a15c84792e8d61933047da64f8715d5691399859a3e4f5f12e4ce6a22488a3e4f673184192e795bc5d7e49cb4c0c12eb7818bf17f2727628ec927eb7cebdddf1d2662cc489128f938895b92702269b1da289123e4ef77793523c5347be3442a52128946c5d574114e2b56e474c35a91d23b4d1564bd7e4ab04d620c8b0ad5b986b522e2fc4493eb711a5f96d0629c61afd1627d0327317559648e8b722f4d4b903255826bb382d345c194d486f31b12b130c14abfc27e669aa731750818d9dd4557110a15bc6c2371d5bc5d673724e506be978ab50e1650423d9b278b8c32635f1872f0b9988afcc58649d76ff1de234bb7f8850f2ab16950e82b8a3e4f179e842eb2c3097c851aff2622630b61afc04aa95875fc6a42778a585b369a16758ea31707b2ecab5293d5c83fe9e3fea253eda9d22f3dc2b0409fba8c345cbcba142b9166c35fcc42175961861d8dfe53c508b311aa1458b32853ac35fd366b0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c210 : Batch (0x2000000000000000020000100009400000000000000000000000000, 0x20440775b6100000000000000000000000000) :=
  ⟨verifyGroup 7 7 11 0xbf4bc255fe17eb781a6c26d3e51c3689f2dd73418187322e2eab087ae45cd0c5c94ac55b8bf0c918d21978894648cc7e3ab70b9266af3d8a2cfc286073b19a9084eb36074d5bc2d3624257c53e6353a0a6f1d1433190f1721be623dd4b4139c5c9085bd344acc45d6c654e9ab987c2c4f57208ba2ae61626d1917e16e9b29e9fae5ef418ec0d56ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c211 : Batch (0x2000000000000000020400100009040000000000000000000000000, 0x2044055516500000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0xa08a6aa596ab1032dd5626c46606ab5c847d1c7504b47849d1e5952ad48c90a2dc10aada2d344ddd4ea24f3724f2d52aad66cf29613b19a2854afca728e13e1fa2c0d56c9232102bf17e2ae734bcb4534eb194d95f2334516e276b7a0abe55d5385a6d92ef196167270b35fc6c6294eff5b8ff2944bad4296062329754b1412d3ac7d2e25c46ebe6311e755aacc47d6602c9743fa8a63408eab34e9034dc8fc6552bf6184688da589f41ad427d6aad678b51ac20d3e27c1acc68b11b1acc69b5bab430d524944d898bbd3a855bafd92eb053ad53e1215ca2c5c95e2d4f62b52e9f55897266ab0713a8ab1568192a748d8939d7372cad44787926f255a8b355a958614f311563bc99c5ebe8f02ca3d4a157259fc241ee2594a8f0939b6bead55a1423d4a22e85a7d5ac764b8c20d5a0cf6382877941883329a56ead2a21439fab6ca226b7abd14ea30c9b0639ccd2ad529331722cd373f0a95c8ad5293f159c1da567270a915f26a956631c2deca4854ab356cb4184598da6956836a6cb35c8b923e2a51e971022a49fc7ceab3a2859c9c549a41ed7216e4509f2e90ab959a064b41558c52b456aa45289b5bbbc8d94355e8ab309f558370a947aac4b846a7d06cf5c8c36293d33ca19834085952d14afc6d674b16e102ab478ad59862b0cb7758a2acc26d255c95aab11f5698ab79fd042e4b3b8819e9f2ce4ef7054d969ea2cb6d22cdd62e44dadc2e51a54aac634abaf89f19e4eb39fcdd6af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c212 : Batch (0x2000000000000000024000100009040000000000000000000000000, 0x2444055516500000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x3f8b1d056a1fd56c313615653535c61570f07763ab5f70b2362f31b9b91716685cb5560af2ae8b0b7d863041c24b2c6d422d45591b61a84e73728e2ce5e5ee3651d4385beeb2f3127558ab21ea167883a6dde03c8c7108f695b4a95c615a1570f21f4d07f6187f55b068f52b8e2e2bc51d1e31d4aab09b5796eef07754852b0d1e22e8f55b8c4e93655885d648590b50d9434a554aad79b2454d3b5388cc0c5965a08b3da9e06b910f2bf63b2acd9e08381b3c7d8b79d8cf47827d062d502cf5cd847d90743eda2de77537582a5070f027d667987c5c24f538796349e2eab10f478c375853aac2c89555834aad528f52b25c62d414a9ba3d6a5445b895a388f29c9d56b314f49e827d85594b4dd3e5d5aae42cc2a4ab47d3e5a0a0a3d66ab93b8de711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c213 : Batch (0x2000000000000040020000100009040000000000000000000000000, 0x6444055516500000000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0xb71def310b71bfc79913315fe352d63ce3f4d097579031d6ff5b94d152eb61c640a157bfd56152eb618890f354c4d6f391338b8a118a135438514231467a870a0d0f37da5672166f390871c5c3ce721ff398d8a73141070b7fa8642fb1862e62ad5af30b3bff0efb858ab2f215147dae8eff8d862b0c7d95b2eb5779c2e3f2da682ae2ec3054a16e3618e31c6ab21646d8efb216a17fce49396e38c71c4ca6c6dff2da0a94969d6156a72a5217d8568a961b8e262ac28552c30e325d561c6f716eeba6d063246c8f88912e455ba6c4b854d058618e8f8db8c898958d8ab1d68b1cd132b8c727f210fe1fcaf90a965e47ca39cc08b3aadd5331a0ab5e65c53319f4b1de5489544cc4a6c662e22455873a093144d27b2cb48c9190839fae2b71124852f3b4d8a92c2586ca8fcb5e6ef24e8c8b0cfd2715615a3f2a6263336190d945867e938abcfc5855a7589dc65ae324e8c93b56414b87b58c3cfec36590bee16c9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c214 : Batch (0x2000000000000000060000100009040000000000000000000000000, 0x40006444055516500000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x47ca6a94989655b8b79db2463beca692e24eab1134d52855c3d2715a56ec211275ba96b7102af3f89a2ca1a422775789a5cea24f6155d9592e31d65ae9a71862adec24c51f2be15f3df0f790a1d08c2e867214255bcdd69f1b5288fa369b0635aadc8596ec72264b89712eb511b1ba958649c93c2d56e31275591b2a48991f55a56820a96396f4105bcc4e71b13f9889fd5e2612a8393c2ecaad64bcc84a1e3150227e650495cad55242d1321f4d4a91321231e1efb11354b8c71a1689cfc87bac6189fe1e16151bcdac478fba1d3c315e75f8d8c787d354a15689897a0bcc27d6eeb12a3ad6a44d0f5288ca3d4d21e8ca5c8589587a9556e364bfc33d7214ab75984b9273fd06b92cd2a12e4aaac26d0b4a8c1d8d66cf7d840a5c10c75a688f11e23d2b4d52abc1eca393ec754823d2e950754a94185d8556c904bd047fcdc49e822ce6e43c285370f4116737b298e12747a54c752b0dc62622aa94558abc2d2e11a93a3d4a9514a0634aad64e2d4a596b27ae8ab2c89f2ac9dad42a52a4dd6b279facc5796613eb35ab15e711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c215 : Batch (0x2000000000000000020000100009040000000000000000000000000, 0x40046444055516500000000000000000000000000) :=
  ⟨verifyGroup 8 9 14 0x5fb24ef0acd345669a355285d682ab2b2a6b0d92e31562e56e45cfb2360ef36c6c2cf0b179bd654a46c42556e31565b8ad52c845689b5bbbc46d5a2958638c8ba5d569564bcc1c68dd469a1d71b5a89f428e33ec13ae3618a75bc3c2d596175369530f75857ab40feab8b94d878d40b53fc5d562b61e8f285c646df741528ab21221ea5a684b94a43d52951d92729b0f11e5054b1755b8c09398d2aab236b57d850ecb090f687ad5c6a70eb3181c4d29555855b8ceb4f8ab0ab878ab939fd4aad64bfc1b465528651868da594b28eb75f80f35f59adc5ba34618b7538b759a961e186a964899abc5983da3487a96f64cc99c5c5ae36bfa8b0c11ea56190f5584aaa476c97189f25423682072ab5aae446e825aacde62cc2d54e09b5aa9d52c90bf4aa345487b2a59216aff46aac57857a554e152cf59a95f711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c216 : Batch (0x2000000000000000020400100089004000000000000000000000000, 0x2044055516540000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x1365284ba6d6e4cd87031364b89b2ed4aa909b29dee9f12f81a5a25a9fa8ef74f8a0c4ca3bdd6e23c4daec4787941a754ab31362674f8993e24e2dc59a04f29107359a6d3229e9b2cc99a425d17622c799dd6607ba5c0c4c6af134d9e54a14189adc1cc2fe4f41488909e536990b4c0d36116a09744d8f67959a9716c702ce7757bc82f2b3abdc4f218359c1cabc4e425942dde660d3c5c55f9f8f76367757b4896bac52f0a53c59d2cf3719a8b8d7c44e9e3ad13afda68227e3de6a4511a22c9fdad3a5945c50b8540da42cd3f7b8b793e349fa5ec193f29707c294b1168dc6c86b25c53f22c30de652d2d898b5936f3136997bacc599e652e26ebaecdc618c32ecba7b8bb4f91348441aed8eff09b638f32a2265529b1e68b5381eca25aa9d6615759883da5165a6a3032ae116a72cd5aeb0a9b485455367151caacdd72f0a56196641cacb069641d2fb9c84ba40cb3266c74849f8b3ad2b37590390cbcd656458d676b0545e6a511a4bade060af34ab479adcb888179a95676908c95112a6e06173b4a329b538529645ba4ab9119b1a05673f7b885e148baecb8903aca1707081b8903ac9ef5718381a6b2f136c711a23499488a5c4c4c9543f9326975ab57f45 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c217 : Batch (0x2000000000000000020400100009004000000000000000000000000, 0x2044055596540000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x2ec5dc2c25c1175f54a959627c318e69913e54abcaf8f2a55db24a5abe26d1340c5688b4bd3a0d64dc6a2bf2f39a2d32ef5b823d7612f212ecd6c97f8a50ee52c6c25d6a8cc0c2744ccb52e26446c4c9e53540cbd6a15e910af4888f98d3a8112f3b89d1fa657eb3097658ee11b45b244ea5e5e2647fcbcd646c9908b2eb257ea961bac5b853d2ca58af2945798e2e041d34f6a97fb2d92f713a8989b07d2b522b35b88f1025b9665d4f8af206b727d1a26c495029d0b34ebac40adc2056e26cc11366f0b68f59a6429d378d82bd0226e7eb3059cdd3623572c17ba7d6af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c218 : Batch (0x2000000000000000420000100009004000000000000000000000000, 0x2444055516540000000000000000000000000) :=
  ⟨verifyGroup 9 9 12 0xcb029d769587bac12abb878b8cb4b8c3e9afb1722e6325a8af18e8f16a2be2e2be32b3408399194da551a2b47da9c4d9135aacd3244cc725a53cdc0af46c4459d2b1fa6bed4af324e16796917adacc7f857ace2ef74081761e52e2f8d2da1d4692e8b309763944f22ec458f2c750ab420e223ae262557623e26e275b639112266f226eb27644eb76759cb54a0f620d76a515e27ca5a4e2776796a5576c122644d7e226af2c26910f44ef2294bf226afb8cb52aeb46b9c43c43cc78d4091314a759687fc4c8fa2771044d024b4b8a593c5eb698845cdc5497228a96a05671914596893a052dc2ad423e66272812972d22644e5b5b59a62e77989d21f5f0b94e8af4aa3487945b89d487829aa55d96747c3cb38ea0eaaf46c652aff12d04aa0566e78f9450219a55e8d8cbcdd6c311975ab223eeb5f857bcdee445330af7ba949694a53d874d0af17ee78fbad3a3bc5d9f70b0bb8789589875afcbb9db9ea6254bac4c47dd73b22629a9b29aa553875aa55ef312a39d2e24f4198c2c7b9862740ee414ed2d4b17a28f71861871145e9aa52261531979bae6ec9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c219 : Batch (0x2000000000000000020000100009004000000000000000000000000, 0x402444055516540000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0xe717eb7127409e6c31d618f0b20ca69e5f624f11738c32d256b9e8222ee75046181735a6b2958dcdde74d50a9479a224453a3ec57bce9a2bc84aec61b9e0e0739f517210e7459e4799114597661a554a12181abb3b25e256128dbcdd6c90f77f9863ec6191b1770fb289b0bbb39478d8bb87a55f67bbfc988a3d95f6f35283cddeb709579b0c3ddfe6184103c9549a8118e21e30e26757fcc489826d031f12b131cceb4573861aa4eb23e44cb5aeacde6991f611b0bb87d9d2afb196f77f8c329ec706fadacc89853d3713639e48f857e63711345c4c34cc7ca290b9dc96ce41e269509d598b3ace26f773a968212aeb2a6514e6bb102255d628a815dd9422644d4a4154852aecb0a8ac34ad04529130516af13408bf47d949088f988a2d5e27714d92132ddf0b2265b88791383a558627c839074fa55760299e6429711eb50995285aa651ebb75847abdeeff0a523ca0c4d2a5b91b08f0de8b7baa55ef36485aaccc716a4109d5b89d6382e4b352b1c82e70ff6187fa95f63ec30dfe176ff7db9c27d5e2cd861ce9f528a51937598bce961acb326e2bf26236969b0b3988e752bce2695063c4dce7d84c952e798afe232d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c220 : Batch (0x2000000000000000020400108009000040000000000000000000000, 0x2044055516544000000000000000000000000) :=
  ⟨verifyGroup 7 6 10 0xdb03136b30086634785998aa54acb0a70af5c94e9f0af4f932b379881aac579564cacdcec115a25cad29c13f4b6eaef55a95c623cff1deaf0ee2a64c557417788f08547aad52a565b244f95614a46a7c2328f81aad7226a8f1b428ea52ad1e4d5fe18c23415a3cc74ba9aa59615e8303faad728f26464569a58852244d4c610a6d0ce3e8e5528f2ca9566cf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c221 : Batch (0x2000000000000000020400100009000040000000000000000000000, 0x204405d516544000000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x137266970e20eb1b6acfe11249c9f40e0cd6b304bae449d06a715e5cd0d3e13eb90c34e84b9ad3e750d69959b044f95e13f4b1274dd3e835c93755cb89654964f4b5992f564b70795c852ae5669694581a0ed227caf09ba7d06b92960834f94b279bace7ecf031a3c40d1e9f558f359879a7a7918259697210a7d2d1e59c0d9e10729a348b9ac1cd3e45d66795d854ccc2e9830316654cc4968a39d643076189b0a94db0d7e19eb319e6185d842a7d4aa724eb39083b91ec326ab3899743260627c815c89f5693510a99038a758681599ac26d1a26d3213a812430761afe8a30c30447b3d672713559a6630e4e9d0c179ade6e27ebb1862ec1dd2ec32eaa5fee70bfba941528af86d52b26064b4559e4968f23e8174b2a752b248d8a0cc572c34f89923624ef324e5fc6ed2c359b8c4fdce97861b2c73afd020f6b771833d1a39c7fd2cf2a711a5399e0fa41abccf64ab53e27c6084c9ac4cb0456afe8ae708f3c88f5286324e27e5f254094113208b4523d3a630554ec65121029f13e112799398cfa11f4d502bf09712731afd0203147a4ebf3aa748c82ad16969f137ac91bb6a64e2c3598529034528233e6f3f19267c6c55e8a505379f88d2be2da3e3632c4bace5e5d186296cf538cf19ec9569ac1328f167377384cb9d86bf54bac46c9b8884dbad0b5f9e632c0fb2d65c844fbac5b94e4cc81c845bcbd366b23657eea4ce6a29c9b4de5e294aca6e9b909e592ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c222 : Batch (0x2000000000000000020000100009000040000000000000000000000, 0x2444055516544000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x830a16199e8f1ee9f1596190f75a7418679a883ad8681b69179e8c1039cfe39e96b93cb0c538cf4f8cf18242d9ee79d8739e5867d22e2748ba0cf222f0f23769cc89382e6b3c29e6a3179acf6b20e721f2f3cb0c9388788959b0dcf3da0a942953641d5a43c9d8fb43eb321186958584aa6a15e7db2c642555a49dc70b03aeeb654a93da0c6de60acb8d871b15a27e7a2ad2b278bb245867624f790bf93d466a28e79b0c79840a7cc130dceb907d408c30eb6193f28ec30ce189b3924dacfc5ae4ba95186bfae8a5166f32bb3b047aa4a9a7cba266a989b5c9e54aeb9ec4411f1b095619478cbfc2dcfa61c2dc626c1565d7fa169f09b55a555a2bca28af9dc2dde0fa8f2264644b95695378958585154761a55e6e313b2bc71aadfe8588f42c32d06ff26d52136ab4aab457a768d8abb334585bbeca16e12ac312a52b24dee321e12b0f09731846a94ba4ac4dc61318db2deeff13626d0f5984aa058623e47d36b0d757e1fc40936b311359b0d4a2dd92e712e23747599133bc61895569df4564bce82594793dd1f19e30dc62826d59c4ca88bf0bf40acc2feea124815ca563e30c47b3c5f861979b0a35729514ab389b9c156cf4087d877b3a545c8e32ed3e09cbed729567a06323dc618f367a5626ff1861c6c10fb67a057230d7e39c39d9e1e6cf4ac9e270b9a8b309f5d873c9c14b646cb276197566952267fe5465833de72759859a243e9b67a2ce26a515d1ce6d4d8b8bbc955582fdce9b12aabb29278d9ff310b3bfcb3c9d861fe97083938c69f678ab2ec26e25e965d4ab3df6778758306a663a59e440a262066a30d36b3047a357ea913e5e4a9226ba85b5d8b43adfe102aba9cd4ba24eeb092b3d7c61aad1a9573ae6232d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c223 : Batch (0x2000000000000000020400100009000004000000000000000000000, 0x2044055516544040000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x2dc0bb46aa49f8cb3c26d370634da156e464679de0632ccf19626d9e992dd5232ca582bb2d4b211fe5b883679e445906998ff5b91b679ad3ec907363890982ab27dfe42d5f216af9379085586f5fc262e8b0a726e7f90892adcd62953510ab72acf29f13226f133e885a2d4ac764b8c6397e2a4758c72ae27b99afd0d4b2104d6eb41a189fd0d379789f055d7eeaa5909e4bf64bbc2ad9632c14b2759826d667f96aac2ae4a15665cd51a2a4548cb4be0c478cb4b92c4baaceb196794b16e29e6ee319e8c88ba2c9aaa696cb14a26ea57789a9dea5458819cd3eab64bdc3dc4fa0c41adcb38c8cf2cc7f89b5982952f2196aac2ad2e20c2bd2e3dd06514f8792143ad3ec4cd51b19608b716e0c5d7e86ff05bd7dfe52c840a5c5d96af1396a5c538a52bf2d90aad8ef30cf5284d9fc9894e49556c14f8cf11a2deea85548f344c89a94479433f97f2717620ca555ccc52e624954fa09335053113354da6a303176295563ccbf296a7c4e5a2867f122bf93852aac4894ab30c935850663353ca6e079963889a6aeb09f7b89f60845a953349d8ef31325588528e1a6975d0917baad9e2ad822272d63ace6e156c1176a9113968ab99b1dfe33c12f19678b360bdc8fafc4cd6e6099e122b31676b233575f859c9c2ce4f690b3b58b90fa69b4c65ee0cf16e754b87d4d8c42cd773d0b360bdc4688d5c9d6bfb89142cdd6182c72cc234626b0c745846b04acb3c725d898b8b044b6ea122b3d0b3dee0b348aac45a357f350622ccb4bac59c4cba09947bac49d32b35faa68ae7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c224 : Batch (0x2000000000000000020000100009000004000000000000000000000, 0x2444055516544040000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0x7731c4be16cf0b37d8b32ac849592cf2185bed8ef31ee21f69cc8609e487893c5ed39922e15cc13ca567a0baab31e824e4c721627a7993a866ae708dabd9649dc64b4425579341c2ad0fc9927b292f67bec3e89552b8e16055a9512276a53ad172116e42846e7eb7759ac2ddd642484a2c858a74d90b45c854a7911622d4e116a555846dd6cf0d2a74da55e642c57bcc2fc9f8cbac5785797f1975a2c8395e43d0775a6dcec9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c225 : Batch (0x2000000000000000020000100009000000000000000000000000000, 0x2044055516544044000000000000000000000) :=
  ⟨verifyGroup 9 8 12 0x31c9b0e361b2c71851596cf7bae42cde60a924e5d59b3dee29af338c4483fbcd861fd9eb33c88bb0cef0ce2a55ef7a085cbbc18eef909e432ca3a12b367bde5aab08f60816e967713ebb12eaf91b0e76790b0cba206ab14b484106ffa5aa55e1310b34d41aa556cb7b88d9eeab13e4851b55d7c4f92155a6c57e42225560de47aadeecb7790b25a11ec32ae82156ef4b6ca0ba770b2a71ee8fc29b455860904ee18259538c1182f747cd5c6c90306cb3d9b8c15468a3047faed3e2de0614b54a8e571257b8f755b3c22d522c8a93e9763dc7ba3c7d67d1452d9e242b72265585b23c7b37aa4ba484a0a22929644589919d367d3cb1d6613561a5c4da3c4e8cf42acc4289f2ad82f715212c54ace5a23c7b152b38181dd2ec32ce5e2cc54966ab2b255b05ee23431d2f75909744489f5d83683bb1cba97225862cc4fb04598b379b1d6e1672d2072510363a7420e5a40e4a6d4d8c313ec1469e572e7 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node249 : ClosedState 218 (0x2000000000000000020000100009000000000000000000000000000, 0x2044055516100000000000000000000000000) :=
  (branch 106 (branch 115 (branch 142 c203.sound c204.sound) (branch 125 c205.sound (branch 121 (branch 140 c206.sound c207.sound) (branch 113 (branch 140 c208.sound c209.sound) c210.sound)))) (branch 102 (branch 142 c211.sound (branch 146 c212.sound (branch 162 c213.sound (branch 150 c214.sound c215.sound)))) (branch 98 (branch 142 (branch 115 c216.sound c217.sound) (branch 154 c218.sound c219.sound)) (branch 90 (branch 142 (branch 123 c220.sound c221.sound) c222.sound) (branch 86 (branch 142 c223.sound c224.sound) c225.sound)))))

set_option maxHeartbeats 1200000 in
private def c226 : Batch (0x2000000000000000020001020009400000000000000000000000000, 0x2044155516100000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x2f43168e29dfe5f88d19331060a36dac597c6c1eeadba99e26e5e31c98a5e9585c7c29dfe16664f22c11e741b38ab5fc644bce651cf328f6d598c9194bb0f688a6c2870f3dc4d9172fb292fa898d4e46cc72fc46cb338ac5412363ac49de76938d444be3617a678479cf0ea725e1ce5271173b5c2e1e1cc599de4f3156894a4e1765e562eb88d7485a4e49cff8db342cb4711a2353e22d66a78d90b216815061e33c4f9413297a29d1aeb88db42f2855e927ae85ea44a246c93a16cdaa92f24f47a0cc5722ccbf10b49eba95053a5effa88eb8d82457b6988de41ec9f888398e3695991b75db58a52c52d2b470b1538bb2ce950b95eac6ca51429de74ba3bfca1a9e2836da583ced34ba3cbca1a8a514a7cc6c70b8ccd426e8e2cc598e3c8a54398a50cd59a3cab4ad1e4e09f62d942ed3f27172163475d8a7ab58f197f82ad1e2c4ab4bae42cf43879352fe32314878ab44ab6fec7056b1e7615e865654709fdc68f6b8f8f32ae4e59c9fa63552cb478ca5616166950a9d9e9620f4ba38678cfa3bac33cc4d1dd7559a855a5c558ab4ba5616b914a52c52a0d7620d665fb16232d058c9eca103279a8b28b109b58d96a33fa38a8a7eb313634f795b66acf081182955985daccf2182a764a7e5e33c2fd829518a5fb1e162fc9b9353889fbdcdaab07156827e7148aad7ec713a156713c9514d562b30795ca162b58abd949672ad2f17b3726eb913a2ad9a167696789d759c431cc94fb144be965cd5558e7e1570319eb39489fd745599e9d13f5599ecda888329613c5599ee619f06b3a3a6ca9a76a3c2e2325 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c227 : Batch (0x2000000000000000020001020009040000000000000000000000000, 0x2044155516500000000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x26b1b12a9b054e63354aaac469662a6792a74723446ae556bd13a3e8812c4929f5664945c65b355cb3c22cab638af15c12eb939aac55a0d7a678c51de5ea5c71855b1d625ecc4cf9a855c3d430e3579573b33e4b0b0bd418bd119b1a2d8e42c6792785a0ca9b8d5e2945caf421763c8cfccf558b2a34bd181b28af83a567a15aab222a52f4445064651163b3e6aff16b263659f84ed5e162a3d74a0abc529fd665b1674b93895166c5888b94dc98dfc2e59e18f5f25f5152e631b16633ca5a8f315c859a958b119a94112f9f96b9b85b6b37ba3c6c3d8b2a5556161a3a94b5cdd672718a4c4578a559d952b119e89d15159a6d0b15650e164ecb392fa8da56608352ab42ea859f5916650ccf85cd46394b26b85598e3058a2d8e2c56696d1e7e18eb12e49f94b4fe8eb367d964af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c228 : Batch (0x2000000000000000020001020009000000000000000000000000000, 0x2044155516540000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x55c0c28ef758accac90f13bc8e4d296493567c2c51cae5a54a136b1678cf64863a966a50d3f0aca2d9136b1c67ace52f304ad953b51e4e2cb478c9190a3c9ca3c6573657f9310ba957534acf622504585451ef47b2c64ae97e54c6bd964331043ed2734b89f95487dd451e6273458a9c8506b985818ecaa707312e04734a5ecaff5396685048acf120c6b38d9fe54c2c71b4f9feeb888b38c8afc6cff2eb0b10fa09537787f98e8e4be171198a543fe4e282912c8a5bfc48b3e3227a7928e7f88ca5e16950069e43c905197f893905e6a798ab4418838590a19eff42d5a44488a4e632ba514a3da6eb8d9887fc6411a8b7f879bfe323ac1669f758c4d4e5a6314e4fa3623470ff445632910fa992f9892f67c2edab99a8b913e29cb4acea65c820ceb4f8a9a25573d13e9fd1ddf110b3b28cf0cf3d867cd516a714793accc64f46bacb3f77bcc2ad822e42b53ec110631d72cf1c8a389fa1b0441b3c8f0b92af44a89f3aef205790771888a58e3aac46f295968107115d8bb2c626eea759cd4e959e892da44a57eb30a5d4d660e65a56747418bb13b9e9ad1a9f0889ce6a41841abc4faed4a15e839fc2c1a67a095759cd7650c952432d1275d86953cf506ff5e93f0a54aa6c2a2bd9285dc1e7a9f15e2545d2be4b0b12115d5e234888ae8353852aec244c614a635da9d2a29cbd0bb83d042ee0f114fbfd9222379091c29199791b2bb67564b2e152ab31515e850d4b979e442d7a95528bd1813c993294467f251475989fc4438d6610b41dad3f2728f4b4acb42b2a152859d1cbdca67e1373cacc5789f2f4af9fb5c9b852dee8ea78d84fa9c599924fd1a95888b3133410a74f9ac30702266829593cf5e6c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c229 : Batch (0x2000000000000000020001000809000400000000000000000000000, 0x2044175516100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xc109f4a8a74d6329707d0f2c5579312328dcd52553b245793d5683c84e9e58aaf29c5698ab76484ad1c538b785c4e32830c5a0892a9c29c4bb5ea69f20c1cea6a39470bf449e56e2dcbf979ee222dc838bbac6090626ac115a838b84954e7914eb72b216e790ad9ecb6a71742e1e0fb1d2be978244f6b73c92d29616132eb0992ea962e1d44be7a5d129afa0e6b88b1445d0b3f94e1614d4e7171754d637114fa5592bb09f4a959b0854e7a95888f7858ad27e12e57d2cea95799312a681ae4608a0895a19ce371723243e630b1822b48ca62aca54eaf39a88cc0cb729414579cde7a42d698ccfe3a12a8f03aabb3556b0440e2228e950f6d779cfe4aab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c230 : Batch (0x2000000000000000020001000809000000000000000000000000000, 0x2044175516100400000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x26d56464a1aae3aad12e4d49acecf627e1ecd0ab63855c848caeca1afd5a12d87aec1663a294ab9213ca5cbf96b8d8a474556329291d2824ba965a9b668ab2ec4f51a5d8af07a4fa3412e834cafdc6c588adc2ed4e14ebb9e8a71219e92f3593d0e339cb52abb4f846aec4f662e35b856b2c9898c98a7c32d5e27d7609f57b2d3a16e970cb5da94eb71cb44b89f5789f0de25636a55d822d76a51769f0a5a085770ab722cc5c6161a0a946f09d2eaddd73d3362e43c51daf930aeaaf5515a5d8bf71d066a1177babc4794abb027cd639a5d6e5fb8e5ac524a5542dd8f752765c67f610bf2bcf735495362b414f9aa5d42bf71b36162bab124a7117658a943acb22959a2945286ba7dd7350e34295627ca5464759c755459b5622eb5f0559948238d073acb35590ab42b59612288addc622259528b755452aec25c915bb8e7e27caf2ee0e29457cc7172822b49990addd6c58eb2455855a94589379fb244fd564a455cfd8f1d568b711b4593f35057a952a15e9514a296b33524cb45082367a9d458399ec52cf73d08b3d84f1e506a55392529452cf446cf60bb1152c4d5ec96289514ab70c72ab3f90ab44d894ac42955b356384594ac714a24ea571abe5aa124a1428b63824a25a9516217214d52ec7568d726a2964aa11353a892ca616ad5784f55a975bb259af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c231 : Batch (0x2000000000000000020001002009800000000000000000000000000, 0x2044175d16100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x5587558d5425a8b4b88ca5d62c116e11a8b55ae42c44589158aad8e64c9453d729ba325448d08d9ecdc1a51655855cdc56e833156b24558975987b089946ca7ba2d4e25d722455b199a860d6f190b775b264a27c2ba162756e2b55ec92829a89ee24639ac9ec4485c852a97076141b0c2c5967a8d4aaae5abd0b311abd4a8b313e95988b1163214755a1b48d2642ce4ab10af4c82ce8f2558cb5422bc3d88d56cf33d14baf8b3939558e94f5cc469ac46a3e6ab923a5b64a26b11096555731d4b9250813584d90b25589b41a4819ac7567370c7388c74a861d8e959882bc5ecc622954b84a9e45ba2d672d558cbab447aac478b7458ab98cf45882564a7126d562ac0aec755a56627b15a0b2ab242ad4a913253319a8950954dc85139ea5d92cd13e475d61861834122e27c95a0a367a1169f9acdc3fe824d4b74ccb5422544e95e4acf413a8b5b8bd53cc44955e27a45a9e627b09b25a2741ad3abd9ea2d6e13abd57bad92c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c232 : Batch (0x2000000000000000020001002009000000000000000000000000000, 0x2044175d16900000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xb1056ebb355e822f1abd15e2f66a8d6ac6430d2a3066a4d65a2dc5bbac4884e9ec23d16a553a544e9061ec835789d0ad45cc54ebd6485b8172c14fbdcea1848983eacd2a7b0c2a094bada7daa2142b8573da744d45ccc53b130ad26eb39a83487badace4a915ea0c968b912a1ee8312a3dd075b4fabc8eadd8229c4e95ec323ab775a344594e1423553aa73d8af2ddd6c98cb143055608f22d8ec92be24259aad831d56845a94b714a6191b4fcd42dc8bbfe820af45ec35952cb49a89f5463b1909fa55165bb258a30c13b2561927243375caac898b3629452c45452f1d5c88ea2c61a7496a5c5a68e5d497aa88dda72e2b1475989d5591583190c54a8ad0c338a55564941ce6a92a554ec96a88d1133113e0d58e59ab45654a59852ab4c314ab39a9314f4bad046195e2553759c9c58c8422d622955e22d871396a845c94711a959e955117a3931bdd74bfc9e6a27c25d2aaf08f38acc25d5e254bf92b275996c4b957618975788ea6a7159a2e5a172230b94b96c2ccfe25c8ecfd1a8b9baac5081fd4a8b0ae9aa5d5a27aa113563821a852aa561893a5445d167f088cf52a9755b259ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c233 : Batch (0x2000000000000000020001000209000000000000000000000000000, 0x2044177d16100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x65b244644652ecf05bbfeaa197513b8ff0cb7fc0c38e7b174588311723663a9b5c8d8d72bf2120e7acb12e154d6495ae45d96e34fb263aad0cf0b788cf62e20e1e24ab75f8ff1115952aa18bf8ea360e09f8d84fc6ce6ad0bf578c94f887c956f1126a2dc5b9cd93176baf48184eaf4e313292c0d6e166e328e2fd7b1f14a2fd6615ebf5ec1c978b716ec994c0d86137328abc4cc6af0914eadc95041b255e1850f5982365b135baf4a382554aa13267a17a0694ed652b2d8f8a52cc64852b267a2ce6a9571859c7427457a36b7358cb0e2e30c2864245e5a95050ade4217552c3c8b8a15db252ae323a3252b197fb142562e13553ca61e30d0f17620d92ad143b689f619175991187ae60e187171ff2143c2952ac90a54aa3a45e5b1f1414585162eaf0a2ca516b764c4c9a8b713b96a55fe50422d1b354b62e5463b196285b94790bfc584c561840add631709f13e8316609dacce2b758a5e2e15f2d4845c8a0ae6ea8317290a5dff1915322e88d05439684fae41cd669744c13e27cf3677fa2e959ac3c628a5039c652a9f5d81cd2ead5bb25c6d5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c234 : Batch (0x2000000000000000020001000009000000000000000000000000000, 0x2044177f16100000000000000000000000000) :=
  ⟨verifyGroup 9 10 13 0x156b9182648c927b17157214583252f7514364cfd3ead13d5b9112cf1712e2c33f5797611db5cfd6e4fcbb06b1cc35b5d2ead64c853e4d53f324142c1969172c65db245dc3d3f9ea952ac52322ed19a28af1478ccfe5a16e16e6b5c8a7232b9172b7baa5c4a96e4754ec9588c55845bab519474579610ad3acc53e0aadc6c33f4acb642d52a244464c76062849ba6a9ec3d3e0a1ac516c315e355724448cdae6e9f4b97522e30c6bd952a2acc558d0f4f89ba4e95186255571752cf6b6253211518c8ab1518ca7e871d147b5897c982acafb8d851929e53ec3214a94f29f61474a3c653f2d9fb34899036a9132ac8b9038eb2d920e38e89d116b18bb545e85ba6e270b08e97b0b6b82e67acd23a26b1798b55c6ab0ab66866c5e7a5d485055b8e2f3d508ff22eaf0975bb8d8ac9a082ad3ee314e55b542cd1d83892c7596cf23a2bd1d1aa93d85c6ff9b82ccc55e855b35c7351479282b5965eb166b0b058dc667ac4c515662af66aff08d5c975a08b332c5d5fee3588b328a598b38bb2c5890364afd5a22c71bfcc96289f2cc59b148b8ab85afd7b1d8c818b6b4fb8c0892bd8b6b4fb5446596cf057b15960a555b3422d5a52b15c622644d8a44d72b35e84a8ad4e8b1319275589f28a40a5d6ee36a8cb67c5c33e3246455a2c5ae8e8ca2e45d4a9f119b596e2e424ec94ab35573f1675b9176acc5c6ff18a6b895898a3b5d56464589929565c2e5af7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c235 : Batch (0x2000000000000000020000002009004000000000000000000000000, 0x2045155516100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x9f5ab5c7789929c4689b448b6b56b91401f6b3371ed6a9f23627d82a76bbec9f859b9cbd9a955232e30bd137539655b915922bcaba6eb373cf6725cc52cdb3717a11a7b2e88b5f0b39b8a9a88a74ddcf1d0b72ceca2ce6f3d8d8b70af41a744e932b314a4d93759859ad4fe19239d0639cff3da255e26c2ce6e8b5b91441b1c6195e13b375985297a7fabd923056a4107d598bd5b8618feb32dd3a39d36132b309b8dadf2e2a43e986b30b35a9fc20cfe30d164e88b4dadc8a2a58e6b96c4c9ba723257a14ec929e60ccc8c99339b387b534899398cc5e964fc46586325af330d730e9a192187375ad36d3279289fb5c648b9d5547458c1a2e971b0c32b2326dad79b8c34c47db8e83331ae325312beff9993f51ce38ddd41816bcdd6a14d61a948da9d93399e8fb276af30c5aeaa30d924ed6ad715e3fd318c8af7dd2c578af618b31363da940ff579ba0c0c28b52a35ce6496b1303eacc26f691fa96262d3373ed061f635c7334a7c995ad665a950b7b0861a5423e2eb38984b53e7b6b88f2dc548f61065152c4dce1529913629e831068b0ea955786559a95f6cd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c236 : Batch (0x2000000000000000020000002009040000000000000000000000000, 0x2045155516104000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x26e9b2772d25a26c4da772d929f44d97a486ca950af3e89d22d2d3ec2c5f67d59896abc99cd4638c3528add1c30b7ba3c9c2a51e33d3c9f55899d1df7254ab8c584da759611eceb4d845a5aab59827d673713675b242c536fb3e92746c2ae162a4aba5c63b3e53d3fbaaaec249e372d040aad661c69faaceb1410f72755acc7216a6916a2bd4afb36c944f8af07330aac31647b6d7d3646c8dd1d579a896a5c579664debe9b26656e3735a0cf52ad712e25e6e2bc4b8b754867a555e830cf4aa6dce12e54acc4b88b2bc4d502972f83dc9cf3417188b06d4ba345466627e4e7910a40840a351e234398a52a2a33d4cc92c9cf24f493c942a91b352fd041ed1e2cd2a1ad2e9b87149c4f9667924a4ce7b4155ad5ae19eff2bea78cfb6ccc157477f95f98c6c27eab4a8b14d87b2ac9b5a85599f5999c95f6b9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c237 : Batch (0x2000000000000000020000002009000000000000000000000000000, 0x2045155516144000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x9b1ae639274857296aac9e95f8db9c305ae156d70da2ea6d6bb05de15615931b5d82ef4a8731de23c733ff2a7d8c8599138c8b31668960b5c13f40d453729a4866f3d6b854d449fcf49b8679d67e3be7b2189ae63a3bc3db5c29d3654a9459b3c36a5211f8340e6ec324e29c938acfb67849d567b18612b3355a3c49d7ba691e3ad5d4aa7daeb992ad49e93329f1b236ef02ba164e4fe3646d5d7788b71d557214a793bc90ae66e1216966ed75a8aea772713744daeb58c82cd2e1f56a1745b9e54ad7055ac5ae1594baac4187355abdde950fb5988989d13a713c99489a9512216d713e44f0aef4acc42acff718b3a58af08f2d739aab8c42d2ed789c665a2cc9ca9ea5c4c598538a7aab8cae897aab5e2665236302ef3c88d14b779e6825c42bb5b9cc4e327dae48d966156af7793915f13718b3b24a5bbcfb989470e3b3d04a5a36fb236998e31c74d9c899c5ebb195c8d71ae67cff71ccca596138eeb1b9ea566a294ab1f6a714752b5c998546cf27a0a267dae449c156a5968b52f35d93a55de27c29516294294f6af47b242952a4b4a3db4489670f62943a354ac9cbe24327116b73caadae28f6d2433b7dd84968ab7795f5a4909562d47f61a943f93e22d56b36bcdc5b6ba1223dd764e24f832337b1192c6ff615b69a15d93a664b4a3acd62aba791319211eb155c9c16eab4f69b33af9371af2d1ae3269f33adb8e4abd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c238 : Batch (0x2000000000000004020000020009400000000000000000000000000, 0x2045157516100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x2fc598ef318ef3d8b514e5aac53e7d166092cf10651d3aab348c933d3b3d896b9c96c1cc695077ac4fa46c9b10619e835dacc46d5660bbd2a33cc98a72ceeaaec3c628c5398cf3ccb676a50ae9ed3626627566cfb192d9d8b32067b4c4fa1c6711cebf04dcb59eb30339c54e0e20e67b4da9d92038a9e627b5f8a90f69b59aad2acd052aec12a715e82c50731aed369f5985ab045a8aa2d44aa34fabd0cd988c194b9d4e2f59eeb052899c1d3ec55d86307b62aa42ecc646e5ebd176838afaee6618c5da6cc539846a66bd71a554eff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c239 : Batch (0x2000000000000000020000020009400000000000000000000000000, 0x4002045157516100000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x57d2f53c2776baec7ca7c2c0c375afaa68fc6c5e875d2c999655b6977511ba386928ecda5da4e217e3ad929d266a58b3a7b34758ab156b366ce44ce96296cda3da52b191fec510f9d95153c38ea6a8d8d9a1523b09f5984fd3d06bd163a588ccce9ecd029507637f91902b9e5073319a13e6739ce303a7e842068b589332734f5459b856794b267610a590b794a8cf29d7b550975989f2ab3953cec319ce25e8d5d8c197b5567852e32cd53db5d652c61d4f5d2caa5c6e62b903da169b27252c3ab3433cea3da6e8eb30a563855d1ea6ef4a85e976e314f2cb474a9512774f0cf66d1edab30b13d8ab4e84eaac59db4a78a3d3d669566afe3226cb314a418a50c69f5dbfd8a13f83a7c11f4b4a88fc19d4a89379d8b10814bb1441cf29ba393f27d3112a1769b4fa6223f067573acc4b8832a235a5eb24ec4590b117754acc56228f1909a2a4ea1640ce593d8c52b3166aac205521369f58826f65b382fa6e8e26e9f6d28e26e9f194a93720f674fcb3d2cc62541576d4ae0c4d8b54f8971c9136713e09ba896785d544d89226eca64e6b6d4ad8d064fc9fcc41d52a1b5374f13726f3b83d442ad2a41d374759b3c11aab5e88b1ce9b061e8e7398aad2abf5ccb417b99d1d1e51e1614e48ccc41cb53626b0f266504e75f2670b1339b887abf65a5a7ecfb195d2164fe8e31c59aac2ae176708f4aac54a51d0b28f0728e85a0e5966cb67627ce30969e67625b6d73acc73a9c133a3db5ce53b3dd725 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c240 : Batch (0x2000000000000000024000020009040000000000000000000000000, 0x2045157516500000000000000000000000000) :=
  ⟨verifyGroup 7 6 11 0x9b0f23f2ac8590f2955675815d2b0f27e52d7d0bb190327f219db242a70f464e6133b1c3ca89c487847cb5631913b9faa5561cc9514a96a2c41e5b3b14a4ce0f6385af429e0e75b9cc581d67b4651e7d27e58cc62f4c9419c6c258e6e4fc85d8c2c98c538a7ac84098f65b1a0c23d6b035c89ba8f6520c5491eb512daca8f3b0ca43d5fb2d8d66cf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c241 : Batch (0x2000000000000000020000020009040000000000000000000000000, 0x6045157516500000000000000000000000000) :=
  ⟨verifyGroup 9 12 16 0x14717f0b1ce39d362fe16950c9ccf0a30aa95a959858b51750b2393aa566214f52d3721102a90cf549f4a38538588d33d3633cbd98aca1cc54b1c51d1a2a27567a6f0a95b6ae42ae165c99e2e5ce42cb933c5cb9c4e15ee37f8719ceab26659b3eea2c433d724ae1453617755ac6420d5e2a45952a2a68352abc529199fb1dcec50bfa38ae94b4ced34753826685b4a634753eda46ca394799a9c5eacc5768e42e9ae321e39d532a71f8dcc52a17aa72cc478c64cc4dcb502cf079a88a3af4e62a33311b2da78d42ccbd75899a5b4f679344ce9e22f4252dd617b4d1393ab3d2a055d8d3987d3496d1f0b1929ea58cf13ae3878a5b3ca9a3ee78dcc41a53a19e58a6d0211b45af45ebac47a06cf268269c49d1e44cd7a1cebf1cea775a346a166ab0a3aacc6bd1ce25c91588559ccb18abc08757b191336057a2f5d68d428639e441af457448dd662ab2ba2a447952ab6b84d906a973c643f91605341b3d3b2d0595e8bf75a34458cf4d81672da7b3cae846d2341bacc5564d3a89b11b73aaca68af29aab53c6215f0b175a691b98aace6bd0ea5c4a7ce65acf4adb57215e832be7fb9d8b3516611e635482068353853c0c29ec68b83b9d8a14ebf18f2c7818791b988e214e7b4d93154aac46ceb9a852981147b598757e1e4cd7e73a998c1569a3892e8d55af4295c6314c911a2428b31af54e2ca8d4fd56ff1562d6061ed4714a34cdd66cf19229d8a40c3ac6b535fb9d2b3d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c242 : Batch (0x2000000000000000020000020009004000000000000000000000000, 0x2045157516540000000000000000000000000) :=
  ⟨verifyGroup 8 10 12 0x2264254cf429ce315e830592b873318fa8d9e8a7de4579373b0d74da5c08e4957a0e5a9514a152a56b828e7b3edb490cee4a1c69f58c90cec8d8a59088d9ac35d4457c84fa0c4539b46554e295764e9f52a2668315399c1d52ff9eb248d91b7f9330b34fa669799d2a13357b5d7e2da8b15ebf13f90cee4a5b471cec9d8bb0fa9703994cb2834aa7c5793f4eca7d353e2ec5d8c74b9559fa0d2aff968b325aaf0c91ac9bb8d3ed71334fca74189514e6b095529cc5392a8d0ae835dbfe7abd033a965a0630a7a7e6721968afc1e7abb1212673d9fa0dfee7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c243 : Batch (0x2000000000000000020000020009000000000000000000000000000, 0x2045157516544000000000000000000000000) :=
  ⟨verifyGroup 9 8 20 0x1531836320e85956c9159738830a95652ab967bac48420653a6cfaa564894c0d9f3b098d1dae12ab102f9cd56bb04da7d762c32155ae5fe2cc26c839fc484ea55a7d72bb095469314cafdce2544f9763fd56632422c6ff4aa0c57854d3c3fa8f3b5cacd9f2d1ae156d77787fbac5d94775956ef4a854daeef1665f9f49fa8e2fe1695988a6c2c54e1627c54427d8e532ac2cefc2db44a90bb0845b1ca92742adde57b6a941d6efa3827e8e8da89474c4a394798b8c28eb19da627385d55720b3aa38b9dae451dc6ff29e236b9a3947276a3ae6ce0ff5cd1e97550ffca8d798ad63228ea714b7fabc2ad2f53b5c236a77f9ae7128ea8a6e0ffb3bac156d7af98f2e2ffb39532a631f532654f674df036308d295d75d1ae35c7148d461e47c6bbfe665b433d4eff0a7c18b3626a6a3bae361c6ff8c90f16329b759ec6e62952522fea225f31058a7e8e38e5eebae84a90ba68a5ac71a0a0d9d2b6dbad8c5551a54ccf8f848afc53956ff152cf94d742c53e16297baebb518794b5d4465639529614771bac13eeba3d06eb6d0b3bd95354498aace65ad5f15fbaa97474fe363650519059d3eeba39fe296a0baeba1ec3febeeb506eb6d99842e9aa5dc44f94f3294f5fd8411ab1bc8ff1ff6351c679710eb8541d46ce1ff9351e975514f217936787fd9c2fcce27d1627c59ea6634bd1dd76d96ae66a0c65cd7485c8454ce39b8b30c777a554a16d5770f4720f0b5ccb45290b2062430b3ca7d1610f45a9c294f70b2423ca7dc625a3bcc65ca7e7b04ce6a634aa9556d715e152a7678a3b8c99ae499853adb53879c45a84ecfb2f35aa443d4eef4fbae4abd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c244 : Batch (0x2000000000000000020000000809000000000000000000000000000, 0x2045177516100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x12d3545c94e5d92d0839e90f5aa9daa314bb17665bad929f1122ad1d5a852a9c5391d54a7d8a10f53a7c21ea53ad3ee313d297475c895928bf294a39479fae63aab5e8bf0c74a8c2cf57251ca3cfe3aab6a8bf38c61572136bf8990f75b54137739f826d7f55758a0b8cd7af85ea9c9bcf427ce618b5f3db8e772527a13bbc9418dd7dc61aaab18ac94668f1d5bc0c5a82c6635524296a244b64ab5242485352431daa8e3243479694122698cd490c74718bb4ccb4ae4bd3ec5648ab25a4ee4ab523a2264f5d9214745f897abcb5c6c55b896c4c96a1ec521e14a5796a545c841c0d7eab14a4d6ae2e6720ab5ccd61e0953dd1d1396b8d7a1558eadc25d6228f2d5793b2431d2762368f2d5bb8c44eae5f93ba3881cecaaa431d14717f3fb89139dcb56e9b0b921e7bba90f5f921928c7484abb8c6389d5fcc65a2ab1913f4ecb5218eaadab0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c245 : Batch (0x2000000000000000020000000209000000000000000000000000000, 0x2045177d16100000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x5ab9c0ceb773b5433ebf352ae2aee797c948e9579789b14b5c6ae11ab9afb35ce23ab704d93b34ade4a4a66acd8cafc4659a33652cb19224acd17292ca56ed7035ae4bd0956b97ac94f89ea8e92af42e52ed5089649ec5facd6ee31514a9038e85ab0d9a09f4a96e27cafaecaa88313ec35ccd61ebd08f5882f5733d28319538b1aa70f1531961b348c846aa2b9139af939aac666a08f5da54478a898ba9c5d860ba4aa345e8bd46d9d4f0f9e84b97a9f172a514a4faec2e52eaf08ba5d72b796b55c6ff0d50bb599fea3d7c7fc9e5a52c51e7ea91aa4fd527d8e8a09fea38b593889d2c58cc473d6c5ac9c2275fbc873acf065366631ad59dd46c239cbd095a8828e6d59b9d36d5b6cb5722544a913af89f4dad49f8ff44c747385895d52032d96be8d14eb55c873aa47384694b6d5495316717a8d2c30ea32d1920f6bd17ec9a985cafdcf5f4ab34255ce39c3ba25520af1685db9d829513e20d4f5f16a4b4a9d445385d935675f73a6c5d9861ec44d04176770a27b14a35ce11acd5aaa572d59e85a85d99ab509b5aacdaa35d929f26617e90d1c5f8bf5cd050f54b0c5f8d527f2905cacdaa51e536d4db9e4b07 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c246 : Batch (0x2000000000000000020000000009000000000000000000000000000, 0x2045177f16100000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x12d1930317229c99a259224f478c88ca7c1129f5caac589392c6321624ecc5566509230d829513d3c84aaed9225556a5968b949d2d0774c5730f0a71562ad4f5511a9560c666abd1ae28264ccd0f5294113561c3c166a2152c30b2abb1b269a27b411af2d087a3499cd4214812be429ad2b4d55a5d7230c54867187354aaac30e9a17261d367212b4d96a5e32cd1278c853e62b928256c4bd5673199a83351e1656960c64225922dd6331968bb186a90f65dc3c07196a5d73319eb549386199b4d968a504ea95969f11e52aee1e2dc1869596abc96a7c15f36aed4a17b2d1679e8bb31a953f0f468063548ed870f1020c67352852aa4b1a55865b8b1adc951520e62ca054acd4fcb52e12f6927b4d1219e93112b6396d840ba9f2763a12e9f16e9d9ea1592c5090b544b5ab335d8b56184ab545ab0e262ec25d9a0c9b3cb52ac308f9b97609b1329561cf6420732c69f99aec136992ed2ac396c1c8e93d579352a33d14e8ed7e36254b729ec79689d2bc5aa644daa5871362860ae453e6acd0a3b366a2cc59b1c98b363ac513626e3a2cdaa27b576688f2d42c59a9b2a22df1633d1d5a92909b2835dafcf5aab35c841adc59c9ed5e52a70a8cd63a33453d454a4f4abd2e629b0a98e9335288ed2cabcf662c327a4e6d229e7b30c33a649c95f9ee0cd627a4cca54eb362c4c15fa8cdd9a2a34189853b3414ecd31a6c66b0c26daab318635453b3536b926257c529662626459a7d6a01fd8d134da9c529595cb0d1ac59e82951ec314e9b17e1734118b4718a4f8f667cf566d58ec1e06e7 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node271 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2044155516100000000000000000000000000) :=
  (branch 132 (branch 125 (branch 106 c226.sound (branch 102 c227.sound c228.sound)) (branch 119 (branch 94 c229.sound c230.sound) (branch 121 (branch 107 c231.sound c232.sound) (branch 117 c233.sound c234.sound)))) (branch 121 (branch 98 c235.sound (branch 102 c236.sound c237.sound)) (branch 125 (branch 106 (branch 158 c238.sound c239.sound) (branch 102 (branch 146 c240.sound c241.sound) (branch 98 c242.sound c243.sound))) (branch 119 c244.sound (branch 117 c245.sound c246.sound)))))

set_option maxHeartbeats 18000000 in
private theorem node272 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2044055516100000000000000000000000000) :=
  (branch 128 node249 node271)

set_option maxHeartbeats 18000000 in
private theorem node273 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004055516100000000000000000000000000) :=
  (branch 138 (branch 125 (branch 121 (branch 102 c189.sound (branch 88 c190.sound c191.sound)) (branch 133 c192.sound (branch 115 c193.sound c194.sound))) (branch 121 (branch 140 c195.sound (branch 150 c196.sound c197.sound)) (branch 119 c198.sound (branch 117 c199.sound (branch 115 (branch 128 c200.sound c201.sound) c202.sound))))) node272)

set_option maxHeartbeats 18000000 in
private theorem node274 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004015516100000000000000000000000000) :=
  (branch 126 node211 node273)

set_option maxHeartbeats 18000000 in
private theorem node275 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004011516100000000000000000000000000) :=
  (branch 122 node181 node274)

set_option maxHeartbeats 18000000 in
private theorem node276 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004010516100000000000000000000000000) :=
  (branch 120 (branch 88 (branch 122 c114.sound (branch 92 c115.sound (branch 86 c116.sound (branch 80 c117.sound c118.sound)))) (branch 94 (branch 98 (branch 158 c119.sound (branch 126 c120.sound c121.sound)) (branch 92 (branch 154 c122.sound c123.sound) c124.sound)) (branch 106 (branch 95 c125.sound (branch 98 (branch 89 c126.sound c127.sound) (branch 99 c128.sound (branch 93 c129.sound c130.sound)))) (branch 100 (branch 98 c131.sound c132.sound) (branch 103 c133.sound (branch 97 (branch 82 (branch 60 c134.sound c135.sound) (branch 98 c136.sound c137.sound)) (branch 115 c138.sound (branch 121 c139.sound c140.sound)))))))) node275)

set_option maxHeartbeats 18000000 in
private theorem node277 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004010116100000000000000000000000000) :=
  (branch 118 node134 node276)

set_option maxHeartbeats 18000000 in
private theorem node278 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004010016100000000000000000000000000) :=
  (branch 116 node97 node277)

set_option maxHeartbeats 18000000 in
private theorem node279 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004010006100000000000000000000000000) :=
  (branch 112 node63 node278)

set_option maxHeartbeats 18000000 in
private theorem closed149 : ClosedState 218 (0x2000000000000000020000000009000000000000000000000000000, 0x2004010006100000000000000000000000000) :=
  node279

private theorem red149 : ∀ x : Fin 218, Bit 0x2000000000000000020000000009000000000000000000000000000 x.val →
    x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([149] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blue149 : ∀ x : Fin 218, Bit 0x2004010006100000000000000000000000000 x.val →
    (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 124, 134, 145] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 1200000 in
private def c247 : Batch (0x2000000000000000000080140009000200000000000000000000000, 0x22004010006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x21e708296a68708d408a584a8d9243c8ca0ce126a27ca543892a050951b2686cb19243dae6795303ba559e33f0ef10f12b59f4b8f8043df5cf773b8c9658c36ba9415e833b91e6587743d5acfa18e72cea1c7439e761934ba0c960f0b125438f117256aae2a1dc28cee8cae42365e21cb952aa461d5e4be32515ce958f8b7142c914d8c95b12750c5682ab77837a3af124e1029f5794b47c9795f5b378a50999e9ac4292f849270ea8ca24d52707752b8542e759bcc64835d4a871078c8529ddcea3408c317eba8bf9a84d4eea5a2b9d2a192cb27a172e72cc1c1969f0659de6a88a950e14b7d1ab19192cb35d468113e4ed4a1727761a56a241c2e5ce2e4d5b3a546b8d743cbca1a0e41c21daf2f408b913b52b9d2b510ad9e8a508352a0452aa50e0d5a0bd52a32483a7c6291997a046a9ae950f86bd6c4399273a94438cb649cf152ddd4ce59c628cb43d0c409df5b0951aeb65149cc1efae72de778cb14a6ac56ce32c6b39c6baae862044a895419b45590ea528a0a54aaae7a1422554b7d8aa26b627ad5272324d59ed860f4115a4f42fe83454689ecec6ad160f1957ccc5993531e822cc0e1599bd33416a82a50740b2c9ea0ebf649410add16bea0abc649aa35418b4140b260f3327a5044ab56eb2f25e18ac99dc76322764ceee59c7433a5e3ccd58fce5e313 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c248 : Batch (0x2000000000000000000080504009000200000000000000000000000, 0x22004050006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x2249fcd48e9562dc5baa31d89cec9d878d5c67d76860a52a67a2a461a9686e392c3c544cf65854a769fa24b371c8456cb37088f13ecfa19412d2a0cf44f59e6ad0c3557e3545aa4c5a9ab3d59d8627272861675bb58d52a4ffb89632a33d17d054d2f17699ecee3a2b2284b7b6cfe42564b68b7b7d34476a22de9b3f059db63a476b2156a9a6d0c4f98649d2a189b79f42acd36954cf64b1b09f9b542484a15290718255a0ea10a55094d4854346512e332d3e112c313d44b843c4ff6293d65a9552182c329459c54965122d34d52b8c55afd2b33 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c249 : Batch (0x2000000000000000000080104009000200000000000000000000000, 0x22004450006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x11b23646d26b3047a5666083599be26d524a236a94cc30e37257086ba6467a941c36d2668dd0ea20a337a94c30de26566e19eaa63ab512a385254eeb24c5259e8a516e454734cbcca196e89b864e172e113dafa7c8a93d61a566609a99d4a9524e08d9ea5666e31354a89aa55721354accd2771b549893514a92c56861c623caf4aa3666c30a1d764e49c9eccd122b44a94256a64999339ea362af35589ec4d150da2858f331332ce6ad55fd042ac8d9a82da2da5b3c44d5ad5908a1b84558b3305aae3070a4d66f312a2fad5a0856acebb139382858f3516d9ab54505c22437d1c293ada24c199c6447626067adccd5635c4195352daf3323b135299e534e350490921a194d8dcc535121718a5639350a36bc755333618b3226a513e13f31489212673552b1492925a68bf9891d27f218989111944a1ca513143aba9599ab5aaf1063266e30879e93371a355648490cc415287999964cd5371cf54a5fc27d1b4367815ca69fd4ad70964c84aa3c548a94ca1daf3326a2a64d6673d0959ad0d321169f27a50e6a0ff3d92a554ae361867a849aa942958e4c636870a18aafdc217f1b26a12aab5fccca188956935529214f84ca7c1f53252cf4bf59852c9ca1cd4609c4127a0d4cf2419fc9e9128d4ab8dab0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c250 : Batch (0x2000000000000000000080100029000200000000000000000000000, 0x22004054006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x1fe8b11a810870993fa852a284234ba0ba6d1067350a56bec91469889564986f103f85e959389f2867f61845cf5ff0f1fe22c830bb5f2259213389b0c468a8a051259bcde31d2a6276adaad2a8e834c5414d2a12b432deac4c54a928a5286b325e486868b8ebc5e6ad14a112a561889112a56484686f27e82b9093a5493cf682ff25e8d89f485021439387fb1a37414ab0c4f4f22540f226a3d2a992b247a7d8652b262a46447a7c928b3a184693eb9a0a32f3047d0d32106995291911ab94fb0c4c94613ec31f51e1434c9468144b263ab526a12ac35584cd0649cee264fe9552861c54892553e2669f12f4f8a34c84bd1a9f52a244f82ea1d4a9511e528478f48d51844a95664cd2f3566f4fad44491a23e7a0f3434589f27a8d4aaac568ad488a3116ab5c82eae43592aad43afe822942d65e14ac943a7c8d887112c9a1a2c2bb219ac2456c9599bfc528ab10e1f4fea54a852a54772b66f59c9e1e135468c31062251ab94aaac5a91a4a8b959a8c9992f448ab21e8d4a91d30cb35a8ff0fc44aacb512f44a0e8d5ca7e32d51860859f9b421e0ec35489f8670d73d99bfc2ad3e106a98387f8ab0d922443fc6ba871540adc4d51e224acc6d3e50d16c32664487d5b93328a27d1199a2586a946933099a3d3e7d09dc751220aac4bd436b84fe3ad71f4a944adc558449fd3241d52266a1c6d074fb0d6a2669f13e7f015459479667d51899bfcb34fad427e0e4768612a90bfd1a996a837ced1d08709f50d44a9999334ee6aff15249533418449dd0f0fa3994d3e0c73ea5492895a1b5cfec31334391d284feab23a16cfa0df4d08eb5d4620a044cd1a27cfaa94481bd3e5d50add4b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c251 : Batch (0x2000000000000000000080102009000200000000000000000000000, 0x22004054026100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x44ce70a3157154663e27c8fc942551fa0c551eb5033aae3e27c51b9cee27c4aaac8ca2d1ed5098a25aa0ff1d0b943a563e0a29754af11e206fa2bc516d508d8e8f11e2d54ac7cee354558d549c355e33f15678c54da1165d2a5134313244d2b1f47ab49c873ae451c7405d52a1dcf3915e25662f13b82b5aaf1093b8493b247fbc66a92cfc256871547b144744768650e4f1523b195692562811e8d8aaac9eb8450a956aef07913eb908f378a14995750d3f1913e26b139ca4e0955ca7c3fa948e4e49e985b3c9c6a89fb564e4d6731337d2d6a08ecc55a991394089512a9f57b543795e2424b989718987f2a63aa5788504f29ed2c4c93f3bc7c28e8a4d6121466f13eaf8ad6c528f116a56c94908f13cc75264244d6127923a25489102775c86b0a5409ddab274fd0dceb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c252 : Batch (0x2000000000000000000080100009000200000000000000000000000, 0x22004056026100000000000000000000000000) :=
  ⟨verifyGroup 9 7 18 0x1310818accc14b15988a59a89893982d4e36cb0a5b566a3550599c4c6290f2331d858498a592ab42622a6792ba4e821154995abf87b148791d2b65ca33639993d0993f8ad877c29b526bf43c10aa592d2e36b570890d7c4992ab514a2964a41d418eb1592ef0a530c5793541d4a294c70952430752d155a5fb549a8a59d97f050a567845b555a354b927635662895fc761632431546146d556907199055096ec71aa2860e41d4a81047c568255cff9aa54a18ff35c3552aad5599c829195debe3557e552624e60a2d45fb55054485ba1c5c95a8320b0723a56dfed752d44af8995f93e2049f5589f14d378d54151eab298d71aeab192bf498ad2e456bfcd741cfe66273051635362a2fcbe8816069b159993f0ab0bf82e06674d90d6c5362a9c835e9a296d718707acc16424846aab63b432421aaad8a864bbcafd0e3b310b7b1516504284a5a6db60a54ca6c8662354ad0b4aa70eb7d36763bca8a0b438ec96364fc59a634120e4c5664651a12a2dd4a3f26252f1e4c70e8b166af56df49992f3151a4be73051459d8d55f87fadcb6966d556830aad0a5568bf34e2e7f31ba9454fe5e4cc5dd5f9994590cfc599aa16ed556cc6871d89bc42b48714a2955aa3131496a635443b144aab6868323a126a5298f15693911d5289fc7687215cc1c9d95398890d4ca38f92183afe162949551441a331d14a10214d1aa10674088adf6c2a541b142950e1471d548874552aad20a52847e8b1515e2bd3f6d468418a527e7ad55c820daa9556c1c398ad2650e1aa5cab6b6234b508746c144cb155215e56e2b4127f3526a4491f13b9aa8b5bae8a2b8451506afb6a3428c778fc75022ac4394622556b90a61ce763568aaf4aafe66e7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c253 : Batch (0x2000000000000000000080100009030000000000000000000000000, 0x22004010006100200000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x22a27e0aaf2b456cc424f6147857a9445a1c41a32c34e8730fa6d07d89a2c519269aaa412ea912f5f89854a4c519dc40a5d8657ad41874d4bb145591328cee4ed130989ce42c318a44e96ad4585acc49985d2eb69a5847dd49d996833d54a963a2bca1862d0d86a50ab25d3a2869dbfd6a8119e4ed4d0ab47861a2c579bcfb3d52aa60af713a5484991ea952841a7d5a0ff459cc369f422ce74109dc1d02b512e50c56a35164f8831467722c9fa0a963a2673d2422b427d5aa53cd0c5696a1173d16a22d5b4346d062a102a113eab26630d2ea90973e89312e7d54ad43e841a3d5609d85a7c999333b84bddcfaa961a960ae30c14789d5788f126107354e9e49092146cc68752943384939274ee42a55687d17ee117eaf055cf4f757ad45687390933157317b9452bc41912aba0a963a28621eb621c50e969d52abcad0872a4ad52849c6e0f250a9988ad18c6ba1931a0c758aef0a5a1a4e29b4324e0a156d1686a59a93d28b4d2864f6b6970d79e87bcd4a8c4c479533dbb8a9ada96664ccbf8788d09d1028da2df48ed34514c39991fa6a5c205462bd5acf2664cec3078c87bb144d516295522a48d5fa3c528a59a8f72fd5217e24d530708323d86a532a746788328c41aa54a47d251523919e106a952996daaba59430c554a8b13286516d2157438ac9c30ca5ad9438e87b88144d14c341e321521c29f2a6eaa59e815aab9ea7e2b33083a755e2fd4b29553250a2aa481998abd868650c3b91ec32b4998ad28406ab0af2a666a8d6d4a15aaca7d458acd682fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c254 : Batch (0x2000000000000000000080100019020000000000000000000000000, 0x22004010006110200000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0x4cd0e4cc284f31ba0b344f68a9284cebb4566c642b456d7e4a8ac3c2a64a4d626999074ce9622b3317266d0ca08cda1c961efd02b66b5b9984cd1a569ae0e28c45ab68233c6199e9715aa0943a2c9ca289ad6d2f338c856a5c12ea513b2f5c9e44695abf8788dacc83902093b0d74266c28359a749993d8d91b59a94a195150c546675b9aa7a5742a73d8dd464aa982bd44f42be8a67d0e4e287353361e56c2968614b438a89c8cf54816c553f4393852d85398dabe0aff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c255 : Batch (0x2000000000000000000080104009022000000000000000000000000, 0x22004010016110200000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0x23a9aa3c3044f667698ead4559524844f4a1c95fa791853cd354a2e40e6b946cbc46afc2053a2634d26351528a6d0d1a799ac3c4e8a2d34cf4682bb5128a744cd352ea34a6a063b192ba2069d296a1a964a24a81978a51fa6d09ea754a3f5568c89d466c29f0fd5b63281998468b387b14409fa2ae622ad1310faeac34359a745c8972865ca0c1069f4ec94f229623e676f55a966b4108d132ff578a1a0c2ea3450e6ac552850e66485feaf182224ff4eaac1a58a08b2cd351aa54f8478c5b690fa0d0d1b5993512671c4c2c9214c9212ad461f441c949aa429920a955305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c256 : Batch (0x2000000000000000000080100009022000000000000000000000000, 0x22004014016110200000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x1524bc744f59a10f03040d654b439293d1139e925d0b3cb392f928a924e8d9eda63ab5106194833392e10ea166893a348dc957e103110cb3d24e132a998c74a1840a766a24c24cda33a2553251311331b26b433bb156b41286226b38e8add144b8eb1d11359c459a4d54d0ea28b352e71d40acd8b19088a0d56106ab8e8ff242a510652c20ccf274eacc15b9ea94a5cd5fea9a1862a954318a1dcc5a0acc234ee2ac1de973d52aa637050b33342ceb288c956a24b1b17554ccc5493d52b3422552bf1660893baa454a359a15222444aa67aa592ad6822373d19e5fa2c4b824d0d3e2873555b048d92724e897faa44f96654b144b927049956373d59ad48d88f579392376f4584f45b270c193c6c22e368f4f808a3420e4e8d99441aad52a582ba4a18a52835920e41e831d5a92724e42e8325668234995fa8426a8d82a95160631ad129d07950b34b9063a193342d9a0f223c8323c2c12e779983bd0c41cce6a8d82a953e0ce9314a24c22683319283b86b09744ddc8741a2b344cd0641cc62867704b9de665d5287bcd5fe4bd3389c1552e30732868302b99d521051f6132935152a526b030f20cea94192750cce7a1533315256d3b3501526548cce2249454c453a0da445533322b3546d057e564a3c2d4324a4d4acccedf3d8793326650e4b1d099d1cca4cd5b62c4632fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c257 : Batch (0x2000000000000000000080100009020000000000000000000000000, 0x22004010016112200000000000000000000000) :=
  ⟨verifyGroup 9 10 14 0x4748ea3cf52864d4518fcde4d43dc83bbd0cc7411277a88e8566326ab4a4dee27b2726289c7682a90182634f8b5499e5ea49c2d493a0d0dc70f077499434f9ee13f3523dea22650cc68d0550de5946a8d6a127a1d1c4ec318894fd0e8ee91350830ee8d31a0686f75787b9430dee92a821ba4b6af1219d94121f3541b144f64e7b89d8a2da4c68f037986829346ad553051318e91d7b8549473b2821733d13f5d93851c9e3a52e6b437a82a662f50b554c9c668aeacf27a0cec438675a833ad55233487ab53f437180df6954d04a988f59cf423d675b0615291f5797e06f44a94af2fd533b11f5789da368206144a94bf11d8fabd53331524cc99a3b5d0af40c2c99aa53a2848e9159ab042869d57a0440aa51a1612255e8106f19e764ed66083691075157aa54ae919a204205528f0a8bdd1e0b68f44836a3d52a55ab8c50e361675b9082ccd2a99288d2966a484af16a8f054c951eb31c8a1abc99b1c5f8a557aa4ca242b52769e9435798ea513ec17f89d2762961e15d9ed8413f6159d0e4e63132274a6d45028da0bd60aab049d2d6a11e1277352c94b391bb88a924e8db4cf4899135ac663a02f27353b9cf47fd6c578b51522a4c6af4688d10660c9c578c12bd1aff52d0e0a27c9ca043ba26a909727d5ec1159a184bd0c85a7c93850953278da26b31277f9438dabe0aa57489ecd449d72e917250caed155b197e8b32d69787eaccf30f11a3f63b191724656a4650559c4c52d2f172989e61e11b4b8cc0c40e3a4d439cbc4d65e79878a68a2a7d5a8d044ceaadaec763227c3ca34b309f52b049388d3fd02b582d0deacf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c258 : Batch (0x2000000000000000000082140009000000000000000000000000000, 0x22004010006120200000000000000000000000) :=
  ⟨verifyGroup 8 6 14 0x25456aac2b2a38fcbcb6a86514adafe2693d0440873b168a16f6d8995928b07a1a4e978c5159a2ae44085cddc67d868a146af6abc63f39062d04a2d9c5346adb5471f2a22e5e241e83439d8f159c73a820a964a3d5b4399c746489314561a5d7e30c56856e3c52d06b6c989878851b1c39b255a8f29ab0b5e86277512cf4513ba8dcc33d7228d7ef18fcd44bdc2146a508941d9a52ab4b0a0ed720ebf648b941cbf022d4ac714ac9568a1a8d724d57f4b145a1a6a4eec22e4e19c85698b43102c9acdf433d725fda5ce384d72fe1e0935fb84569aea50bf738bf648c91c2bf248c90c95697f67518bf61c1e8325 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c259 : Batch (0x2000000000000000000082100109000000000000000000000000000, 0x22004050006120200000000000000000000000) :=
  ⟨verifyGroup 7 6 11 0x39c61a82b50895b871a24ab61b342fc5fbc489857a4d7ee762cd415acd24abf3c56e31499a1212771ae44ce268f78a958608d5fa8c4f8c152aadcf1d26613ea35b8b711eab6091d23a8d24e9324a47e3ab723e11f476764ee4a894eaad7e4e4c16793528697c6c25f13b095da1ce450d2f8d925287359c95b93a7c2fe3a504e389aa44cc50e2739ae939a6a558705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c260 : Batch (0x2000000000000000000082100029000000000000000000000000000, 0x22004050106120200000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x23223615303bab26634109aa9430e865653ac987887b24649268227c8b2ac12ac952d055a0a64ab0ca1898a24147694aa9682c966c949d8c915b21a1852856b1c5baff0f3f09f5ac866230caec0c54676cd8c89f893b3556b912766ad42b58e2d57eb70cda38b5a1b0c9291a55898b355a35c44b356a54c262ad9aa8d1352b26831d2622b51628f3109566a4325242d7adb355593515d1966b310955588b23d4b25618cd12eb925e5ab0c90a4ab71165a96e518479b6da2310216e9ad15424d49ac754616a5ba84a68b99aa8eae0b927ebf9aa5c4d5566db68e42771da885cdb51d9a99632d5090cfc875f897b3448546b50a31429366afd9219a26ad7458d71c95d4d466c84cac924235d12bf5591d12f6b95227592285aa892956e24256450732a59289d2d54512a43d3ea59ad0ca0a9a139c396cb18bed36870f52cbd8705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c261 : Batch (0x2000000000000000000082100809000000000000000000000000000, 0x22004050126120200000000000000000000000) :=
  ⟨verifyGroup 8 7 10 0x92abc609ab1906ab0492b255e3156e8315a8e8649e2af23ab7628798ad64a32af23a314f2b7669314d4325e2230c97899462857ad446d432570825d9b1d5b9e57e931319996e23ab726292b858a2945f8b98cadc4c48c93b459982be33459cb859a15b4528acd2fc9c94d4bc645797e15f45284bf5bbc5aaa3095648c9568c92fe3a0b9a5a942e4bf9a8a52c931368e452839b05319aa3a652622fca59a8bf8ea45aaab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c262 : Batch (0x2000000000000000000082100009000000000000000000000000000, 0x22004050926120200000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xc319ea6a9418e91a2931113a2b1d46052a8d8ed515e22d5629546c98eab44999214798902c35a861ad449eb647e3a28c8faac54b0e829d8284aa0c535351173148a8c4c54b9a94d9791925e9ad6d02c36aafc28735579135b8a50a59ab24534622bd2a2b489a9516d5519712e28b25e9895740d344ceb24cd27a09439cc14408a3d6c4bd17315fcd586c5040d1412f1940c75aa1471d1098ec7d562ac648752e4c94aa8c12ab947d562e4cf2ea8f893d6c9cd0e277d15e8493989d2d473518e172ab87863982a581a3e83c941728f558326673133c98a131f41d464c42a5473389c755a0a554a4c60856e6b458993323a8d83abd8a08d56c7487092a463a2ea9108360dedaa13349d2257a0e0aab127ad8a0cc64a1516acc63a0df050f137b2499a360ea313145870c9e4a38457c756a3842b5223055f3509996b67a2c758a05466aa160c9c2aece89ccca9a6649eb73f82a4d7ee7092ad5862ac459196193555d2daa1255ab0c518306433528b398cb5455b363e294af3344c4a1cfe431d8984d696ab15ec931c6a8cd232959084c556cd1471981c7c908adcc52f13144dc4518af648872ba8b63cd5aa2f6c7098b1de3218ec4d5a24c49420d0f4b52abc52b0c5791961898a5546818af28aa378c7c4c52f5c5aa8e8a5a2d192ba28ecf272bb399ac4d8a0b54795ec9464334b552c948c8ab46686172b4982b516b19a5c75aef3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c263 : Batch (0x2000000000000000000280100009000002000000000000000000000, 0x22006010006120200000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x33466ab4548d6f50a8a358630e0ae914a618a556882b044691d5cb0deb4307ac3e7a29661cf42dd9a1e2a961d064a1ee29ac378d4e6228a3d67b051e3159383f982ad16ecd0a9bbd0457d52e99b84c54a8eb3c20b9744b0c3c63a33423a893fa958624acf23ac382ba40f2a53f9aa1165ac9466a460af5a1acc8a87bb54f220a939d8e99f8b32a70514b59bdc8eba67a0b378b5478b26621ab311522bc2a67a8d82ba66e1873126327093acd9a112471bc98a2daa4f493b34398fec382bdc88a0ae9049e7ab38288b4c4b36abd6b6bf23a23a8b22ab561861a360a415250c62871d52882d6c454ae416c3436188ad6c8aa3b4364a2413fadc953abf7884de3aa5125ad91564852e3a8d5cad48e95108b59ade7acd79892d0c79a0ac72fc8e88ad0c255124eccd1a27ca547552c37ab5c23ab50a59ba2ac17984ab5c9dab44c6be294892fcada0c75924dcb3121508a559adc2567a0239fd4aad0de95a0b249e8a69b61e4e451662f7098d4e3b3da093948452cf66eb9276494535e331a992559afdaaef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c264 : Batch (0x2000000000000000000280100009000020000000000200000000000, 0x22006010006120202000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x22c285aa47456c95c2f53dc50e4a0c39ed6de608166a7c66b55de23a8f05f61861c95c2937aad46a959262d57182064ad57ac3c6a8cf3569a30c5cd43a8c946a8a92b54b318ebc435e4a2a5438e850d4b254bdee5440a95fcf6771d25e61c8424d8630c49d6d5250c95ea2644c926b727a24e86c371c140d59d8a59fc75e214a890e116f3f548e352a2c8f928ef186bf1de355eb0f039adc6194ad77a8a971c167a4fcbba8e30e96116d59fc94a9cc49e8a8c16432fad88c719ea14b3d05a6b39992d0cf507f33586e38283cca566cdc27dee71c15421e44ca04549c23d454c760ab7095828baabecd71b0d7e1e6c523acf2722263a2730562b0de2910e65699a2a66e24e508bf6680fea54498d6b3d28654e7a1273bbc6b31d61ba4244935b827b5b669455fb8457b55de23ac374861ba49b931265aabf78824ea59eb0c4de9af1186244935bb8e0b150a95f92750c62bc4e382856d5ec508f4456a5bb35e60935081e51f435ab344c926bf01e526b5668499e449d4d7eef03cb356af3708c513b92a94254c6a98bf04cafe7ae112a56cb74fb34f2ef16e22d9ae319a2b6cd4087fa3bcdaa14582a943bb1431575989b45283ba64ae1fc99318719dc13eb53fa54ba38c1e60aa508931ad4db3d28622c93b8d439294398861474e2ed35f9bc7419e7a8e8812d5e61cc9ea0b437b95f2dea971b358741 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c265 : Batch (0x2000000000000000000280100009000020000200000000000000000, 0x22006010006120202000000000200000000000) :=
  ⟨verifyGroup 8 6 14 0xb70a56ab3c678cd2b6b7152397a9c674c146789916e244a1a629bd348ea561861a9430d4b25485aa18a911ea62a541bdaa4dc5d62a641648610406cba432f85466e9e8a0a6ef13de9ac323874b3ccd1eb4d37a960a3d45ccf4314ba3567a990c32dc315e27ad34ba164faa516ead879e415ed5678a9618c312125532d5878679dea5172335de3be2ad59b8c7102d50549de96c31d278b3e0aa10ad7a8ef11d82bd5262743d5c2996a83788c13b057ab5c26e409353a735b82deb72f0e3a68a93aa07372969085a67a3d6975b9783f0db15152e318ae99be0428a3c1d33712626e774cc745086966cf702314f718af5a69e586bf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c266 : Batch (0x2000000000000000000280100009000020000000020000000000000, 0x22006010006120202000200000200000000000) :=
  ⟨verifyGroup 8 7 12 0x2822dc5bb550a3146a9e635c319e512086691e502b74e8814884e96ac50b5b19aacf1c21a56ebf4c9dc4e937b58f16782e4b2791273c4dea15b9fc5c8cd8286aadccf19e2049166c14f2102b7078abd02cf15e3cdc23860acd5085c9fc6786f70871174fa222e13ca54678a09259a0cef31eae19fa056a9f1320f30508582afd6e5dc82ba45abc59e20acd2fc6681e66ecd5abcc334f25f85fabe6eef13d5f892a7b1d82bd5c293 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c267 : Batch (0x2000000000000000000280100009000020000000000000000000000, 0x22006010006120202000200020200000000000) :=
  ⟨verifyGroup 9 10 15 0x316832518b37061c96969104ec75860c3a0d2daa3307729847b0d3a13ad50892ea944e841046575294cfe4718a335c619f1d18a9119a48bd418725a1bde963349f986430b741d3e63090d0d3250d3a126f524e18d3af7d78f519ae1b9d2c4e89d4f861a746195f8ea7dc674cdc660a53fb0c1fdae33ea623c9e8467f6190c3b9cc8f05262262a52b68224b05488828a1c14fec37190574925044a94fec37ac3c789e60fef36b870a3cbf95f718479b9fd86384cf01fa6e7f2387f87b0ce61c6c313128233d0d861e4771ee7da58cc19d870f498e31aa6298630e5f4109d4083fd0d861fc30eee81a58cc38daa286e30a1c15ea50dc76d61c3cc6b509924b4b7a8430734e9fc27486935b84dcc24ded2a5d7c3dd2a13a732638f3f9254dc814784153a4794c9884edfe6e5749d8d86bf1c2178f167892c9c708e31b860a2435e4e4323c143bc6f0f0f5708793e8d542ad4778e31c6c333e0a3be1e14ab71e2cf15ecd12257b0d42151409f48284091e6f450e16699e955a99c30dc6186e30b8b71aaef879cc38f3e4164e33466b867619ae1579bd3e13e27d9ab509f668bf2942fe4aa1c15ea1e49f13ecd79b8487873ad8571993709f33d6c15cce335a8e90e99bc1c4c87378d6d7ec3030e0ab578b3d1e2bd4b1c2bf038e0a878dd3e0951f53e375a98c2bebe3d5c24c474cdc5788e9e5eae15f95c5b83733c30cfaaf5a8e10b2371d4855f97c6094a7799e19af30795fbd5c26f498b531462a94638c13780b2735053b055fadc5a88f0ce6f528829598ea948eab5d2cf18a284bf77820f254757e9327a17f2548c15eae110214a89118295428505c9e53e52a262a3c4a1172810ef4f9e43c52aa5a0b54fe3b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c268 : Batch (0x2000000000000000000280100009002000000000000000000000000, 0x22006010006120222000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x172f108ed7f32384294feb99284f98ab598bd4455c21eb156295b74820b5146ba4829051e3853b9eac5528f513d74870a85ea608cd5e1eb3d046a95ea9527ae95ccdc20b39a1850ad450e738309cd0d6a33478acb1423d6a23a49ad48ec158a13e7315e47e0c3391e47081578ccb895b8aa2d42f51433b882d44c54795b4584757d62abc9eaa466e99bc1c584f5a1941125b4cf4116f124af5528585e27ae5cff43125a0852c15d214b254793d24b6f0bc505e277054bd56a872d8a924a495e2494494ff057aa95175ba588ead4c5159b089f0459e70a89cebc420b519eba45b88f10536a2d4a011b3db8a960a8b10552a3cca13e535433d8abd66e14af10c647887549313056e12a8f07fa1a2d4af587b5c2c2b527305a1827d9b1541c25e774f94247bc45ba0f05050d4a8b3b8a521c528dd2a15c54a2c54a1d425b03c98d3e0fe234c69f081a1a2d4a20af15496a2340969f2e89f5bbc57221c529528b5088124f8303c92d02b54791ebe2e45b1522a4c72d84cad446992a54a8a514af516e54e0542930c6294894981cccd4694c2683fae4f23302244487f5f830fa2a6a36f338296be890bc17d6cfe14b510893fd7c3d489c981ba27075b3b91c962420a52ea848982adc769f13a19d423c44091cb185c91ee343142285820eea10ee2da54ba8d5283bb356154a2e6e0894fb5498ad497931a19331ae416873746a9410e8d31843b244498e6222c44a7d4aa987b8c57e6e7b8afcddc6212a124e5aa3c45bdc93bc45a99ae9ad84aad49eada38e822d4b72ca747187aa84db09988c5071a5486b511e4a8e91b8a08e91b8d6b6af12747893b8cf584a862a2a462d04506c699c149987308b3c97c22cbe27142126b54795e6ef50a14588b54bc60ebf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c269 : Batch (0x2000000000000000000280100009000000000000000000000000000, 0x22006010006122222000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xa5afce913d125b1cdd7e70bd415ede2b46bd358e2b4978d792abc62844d05aeb7648295724958ad778bcc748c77a899850913375bbbde693151359432a26b6491d2a57223a49821cfe9f1433fa2d5a21c08f5f66a7c2959a9354b258e414398ef458730e6894388908d8aa0a6d49b34a90938a9274388b0e61ac73a0a1c77a4d9aad13156942262ad2a229a7322e6226673ada850ed55f8d51aa2862a52a043246a9dc325aa5977829a82a253a3b40a1c29464c14769f20a5085f943154089922552274a18d51ab6b98a245f88150c550e35c11b3d9b90540c553e6b1055090964864a858215ac923b055fa4d6ee3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c270 : Batch (0x2000000000020000000080100029000002000000000000000000000, 0x22206010006120200000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x52b244e823e7a7f52893cf592c3192ad13e2f93d235860839aa3572182619744d5165b9df3d10a6092761a354a3fcbf12a4c49f0459febf094394ac956c54608c17f8a94c4263534c9334551b97025cbf334682cd329d1728d9a9e44d49aa552e2ccf73fa9586f506f45666425331278ac45722d5111662e51b417987f2671126659c642a5e611e23e4a7f5285348679ccd1b41618a5142317313fa7c52aa44b9261b41a4867154a549089506999a3d2e11ea952d141c55258d2752c942be9593893a43433fc5592cd26a4d53a26a4d7a9332422a66613b331334e9a53eff16ed764846553330534da4b4fa842a4b62a4be0cf3f43e4ab52828aafc1429f9093f0e21c502a6a826d92acd9a4941fcf259d164d6c7431665cd1a2355190cdc218a1a5cb64f8a554816a714b8972da54a99accd870505b989752748214c5b1224ecc4f7173213685be6e7f19c90a624c49a97598c56c65f1de7ba1c908f79a92108e19c777341931484988f79ac24dac345837a3c1c55a284509fd9ac904614cef46499933b6883424f3414386d14c5099c9b9fe76b91351ff2619c4491e6d20d1699b0d3e1d4a1079528e425d1e16c44afd22711422682fae42fb0c8617c84a6a25e66b90979a87916e66c3a0a352a14398c3c49e7aa19930ff3b19b639ba0b1526a33662262b91ea50e627f8791984d0566d5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c271 : Batch (0x2000000000000002000080100029000002000000000000000000000, 0x20000022206010006120200000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x29a609274cc8ac4452ad59aff0a8d0d2e263094882bab9a19fc3c87a66866a5c3352f1d3facc4d5729f8a859ae49aac22e69a6d26aa8996322e4575726d173610479fd6610e791fd72a512e09d9e9fd66b7a0b54568a58e852c944ad0e2a0954bb3425d9ad58c91d304a1aa2296a7af3fc14b4d9a88e93e59e078728b63a1c566e4c498d3449cf244858e2b2747d0c7b88aa1caeaa2799e964a2a3a8a9152a659929bc1fe7a5a48ae46870909ec9d4a2964b61a0b242c7332732528627e424762ab3668b51153356a9f2664faa45481b69acd4fa848a93a2329d4fa243894a266717fa55922a33313d99a7492bdd7f05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c272 : Batch (0x2000000002000000000080100029000002000000000000000000000, 0x20002022206010006120200000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x1aa182d579cd49acfc62eda51d83332664ce0a40d3f183338ccf49984851227e2ac97893387cc45985f2d452bfc3f88d2fa32d55c87f4642732182acc6a8d58c93311eb382ad59a08d5cb546a88d90c65824fc10ecd81ccc6b818d6ad74fcd490843ab62a33466b561e13e44866c54c5b551e43afcc593432b24749f9e8cd46672145aebfe42262ff29a3251d6be1c3884c6e75dd589f0b99a866c263ad70d6acddf1b3f08922c5de2a9a8ff172898e9fc4620a1664b5ab342263ac949d8e8615d6487792dab310ad8a8c9828a192dab1da9a6737 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c273 : Batch (0x2000000200000000000080100029000002000000000000000000000, 0x2020002022206010006120200000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x3552502bb355277cc492854cc683272e624b4798cfc324335926ad8e6f0318b7a8b0cfcaee2eda12a59306ce09f8e88f5064f5f4fc609199fe2c2952a0dea56b85b61d9e7a5755913e1d4f554d9e6240c2dcf230c60a2460a152e354b73796e6f33066b24ef989052ea448cd3486f52b25ae15219aa9a0a4e1724aa684954aa9c583899c7f25ee73d1772c9415c56f426e73114d459094cc90d451a4c4f554cdd8753 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c274 : Batch (0x2000020000000000000080100029000002000000000000000000000, 0x202020002022206010006120200000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0xc9534908a52dcbca2a3368b411aa416b339243271396b83cb2436b051e87929454954d12564bc4848cda2927514a2a1e4a336234198d4c5b953878b712a52a76822a4326a7279894518210acd4167f5d8cccc415666082fa259227b2114b7f0e230e8e3199d160d54495c30d66671331ab314490551d66634f82c3274697f4597c3248ea10e92fa246682fa958613a66d05aab33f85ab5c4aa944c43ca5446c30dac114a294a924a4727d922be8a9e56a0bad7522273258299c92881829253c927848dd66cd478972823540f2972fc1566415412837f57c5dcb382d656acd161999153fc239255cd595a97d9ac916623e66c33594528b6d24b5f267591aa478cd354f35d0b952982470ad648951e52e9f1864155290905aece43264a15ac998864ab6ea30c4ce0ac94e86d60a250f43 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c275 : Batch (0x2000000000000000000080100029000002000000000000000000000, 0x20202020002022206010006120200000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x1ab3549d3326aa0a8e20b3908ade70e536c621f4dbf8b3b9d06a72526a5768223ac9a389f1eaa913f851536d99854d154d23a2432564bc48a9670d58483f952b721e5e9a3a493dce4b41a9cc4506721ab5d088b3592495356ad8e062bf0311925ebe6096e6626303125818dcb9b5c999334681c52e264fe5ba8b0ea73707f6685ca9502485661638ec54204ca43c94908da3ccff314587fba58215d8acc410a6d1fd7258d5b378488b28b212be606ba064dcebb15516c71d14a23cb9668aec54f260ccc8c8818e95d8ac9c665921868b54e9a414c35dd6657409cfe8b8ac943a63a3cc45b255a22d216a8598ad649fc195921b64aa966cc4ba0998a59abfe0ac318623cb1ace0acd262478b73a8ef2dd0e295353fb56720e219a374288152a5c334da03323a346a982975c861a75667f00e3054b8816bccd9a334648cd3fcc4f260a3d6a2cc43893a55aab9242c124e0273fa95d22d64223b150fea582b0c9391d4c44ac9c4e92a92a6375518c32b6425cd2512b3382b25125cc6681fd9a8764c0d3f43 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c276 : Batch (0x2000000000000000000080100029000000000200000000000000000, 0x22206010006120202000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x19b3914628e63671473f084b0eba2cf611aa14b0961d7e8a20ac928a7aa0ac3a88a523cb90ad64b1c263576685698daabf9fc4c9b8994866217ea12b58249531528a0c9537c98c13560e172c327a44e6f2146905186c90c37acc419a52965872554d4c8e98231c09c3fb1de2a51e231c2bb5d729f798a10cd9ba0ab325e4c6a62853189afdaa08f8eb04456622966e10fa1c5450cff1d63ab44667e4c4a9a98ad26b3189afd936b0c10878a99a21335052a1e2a10f43669fd8ead12a20a12d054559a6d50877b355a20a9ab5cad1052128ab34daa149897a34509cd0ebf64937232b9232274a5266c6b327e4c5eeb19531357ba433f898ad01dc85429943afdaa4c53726e29b2f4de4335041c85aa234d55093ab90938284ec166a0b6750d29d3f85c8754a9e4f18cacc167357a9314be26a9083266a2107358a8951379ac24a1c55925149ac55e213e254bb15025592d51f8a10a139cdc1433741a7cbb35468414baf754a95875b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c277 : Batch (0x2000000000000000000080100029000000000000000000000000000, 0x22206010006120202000200000000000000000) :=
  ⟨verifyGroup 9 8 15 0xb38285be06670614fa8c509025188f59afdaa27c40afc224449e56e0daa10ef36ab57e930fe2b51e0b79fc8ead9b88f0fe37afd0229552a3648f119aa91aa19a8f07147aa437a5592b50952959ab312f66856d1f415681c4e6cd07f1ce82ad4982fa544a9bd462b44a932b30f219b4d50a1daabf22228439ab592284509214252eb36a839b2454840a8ca15ac144b90225d46284475617aa5d66d55fadcb604eb5d152a41793ab382afc041408408cc73a89de0f3118ca7d661194ba7c02533ad41e66a974facd7227c4fc742245aa8ebb371425b13a11ab9173094f882c7566975b856a3c3bd1a97142102a14ea1c4e92e11b154089d13a2763af559add7ed527eac933a884fa541be668f11ed7518669bc66aa4398974dd9a9f5686a8d58aa8484952ad07d13ad74f851cfd3710e3f9bd02895b8ad0a2b3542ef13a4dd422646ba25468119aa95fb24d73b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c278 : Batch (0x2000000000000000000080102009000002000000000000000000000, 0x22206010026120200000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xd51358f822d12c302a28d99b0d1f1fa08c318e3067a485fe23463ccd31a0a0c1e54645a3e6e1ea35632c1093a95aac977a8406dad90cba2d45299c548b52ec7d0625417c957a881bd56a8d14a2548e19c29a5d1b4312aacc7d1e0a57acdc7abbd824747ad0410b37469ea8f6682389746a54ae86746446d052a3046b62cc31bc9f9ba0ca39194a91914b3691c668794f92a8da186d12a2553546d066e8f24e4e452e6a9e9963247c6f1319ca466e49c9ec5682ef6aae4b58235aab93252a27c1ce8222cfe5bb248eb040c5ea3d52a02b7a97d46c714a244c94ac7d060970973ca35aab91316692ac9478952428b0439b612c922ac177ab46a86ac959a4d48cd1c5a9e34314314b3d92884cf66b4b618c315992b3420c789fd86f71189eb0c50cd530e42f18a89b8627f1eaaca547bb047ea3a3f55acd23213f434e88f1e27f5299ac3488950f2ef04d5fb5b2f888a5522c71421027f7a80bb3d3f9e5aa12ea91ee4b9fd6a534a90add0e6a1064efd4ab0c05f11e6da39fdaa13416e369e4ea52c93143c5adcd2ad8eb3682b31fa3d52a1117ea55524748c899092a9a0bf53a11d44bf4379fb375288d266455e31d15213d46d062a11e234ce8524f258ead452a4a2671d4491d27b990b39aa466e8cbf57208951952f528254899234a97ea54254a0a1e6627c54d05fa9d07923a2a6828359a2ab50f24dd1620cce2351ea561852c54448a9113414288904191f4b32b0d4afd6492708da0c548aae4938ad887418aa544966e15e9549c52c9472282b35b85abfc9549c1ad731d46cf449c2055f332fbd59ad7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c279 : Batch (0x2000000000000000000080102009000000000200000000000000000, 0x22206010026120202000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x5bdcc6f25eef078b255a35d5e3f54530ebe4649c97eae08f35e7aaf1354c50b41172b68ad6391d5bbc67f130a39a81467ac8632ef6a878cc67e4d457b544d69b1926a60c6bdce7ef10af6a86bdcc90cfde25349ae1e3283a18b3d14a2c845c6336923a4d6c73f15d2bac9568a55c839ab437b058e1e31d5b9946a85cb56727884f9cf093c66a1fb45089d158ef18e8c511a9cb0632910b9518d71ad6eff9bdac4f64213948d6430d217ab564a30430d7256a7e6a30489b143f58614ab4b0e4a18ac30c34798e919b86098b3518a356431d89acdce1378e91d6ba24928a50a5b49fe3aad14d29b1d528d50b987e7f529dd66c314a4948ea95ae1467ea9586b9052d164a1aec29de6ac5789451fea29133bdab21057a273f56856cfdfa26ea562cd4568569876d1ae50d114bed26552c95922bc35592ad18650cd741ae49789f2b58e09d47ae5863bcc9172c708f5cb0e9a970fa3f53a6287d0dea10da975c8c74982a44a95d06c513a4de8ed511e3166a2752e751423dcb6284d64dc274bef72584ba3c88974ae8161acc6193a3553e568aea3abc93f3509ebbdab211136ace55e1aac359b06334b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c280 : Batch (0x2000000000000200000080102009000000000000020000000000000, 0x22206010026120202000200000000000000000) :=
  ⟨verifyGroup 9 7 14 0x8313e49c64a7526c7050bf470a4d8e23c93c4c3256ad75186bb0c20d8ead0d7418d730de2b9a686bb0c3559a35d86b519213ea363ab46b89f39c4e8dd86154752229f1aa8151ae6b68904766ead13eb94184b172ff1928f172ef0cd6487524d8f1351a5c638a35c93e13563a0d864e420d87357893d13e4bddc97a6b5b5a8932b7677391d4d49ae1c5192e30dcf0913e6691d4d586f718631c6aae54226ac724a97884b566ab98c81845d1053eb9272d55a893314b91024d6b6c378db45c92e2d45ab0c8eb1cf230c5cc6612063cde8b1d09f928c5172b58ed644966f11bb8c326af118617caa24ae770bf44b9cf09ad863b84990b5335ae9f9fe0c7205763c642b58ae72641e25b629ae9f0fe1fd3a6687f13e475327762b0d22212c2cd4496221ab672135b9aa0c63a5c1327970893b559a1fc1279aa0c82446329f618a330c20caa2db350f21e4573d20a7d72b51260816aae4c33b889b14c3b3b9c5698a5c8c524f1313214d3a7961bc682b3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c281 : Batch (0x2000000000000000000080102009000000000000020000000000000, 0x200022206010026120202000200000000000000000) :=
  ⟨verifyGroup 8 8 13 0x16ab90978988f27c3990e21d1ec95688f18a4cdc29f5cb1c31d5a4c8ad3146291563a842b58e97228a9468c518ad74fadc384c9638c50cd99a42c918a26f3370a7c6b8c72273f418c719aad4bd056e930f55b870b255a2b46b877d8cf2b5282f139e2a2629fadc928f56bcdc4f8c79b96c1925ccce6e1ab1f8984fae45bb25ae83040b5572e7448931522a55a5c92c33421a563e335df6319a4bd8f134ba8c5b8c513ea9368f12e4b58a89ec4c7ab5c4f8f15184e8dc73419ceb944b0c354e7ab863cd6c63548a9cf410b778cc4368561dc7f61cd63e454369215a8c74bc649e8a326b93a88a3abb9e5e1c315132f139e7e51433587514fc126fda8878d668b630c5a2a127ea4430e8a334b19ced5848cd18e66a246a9cee17ed066eb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c282 : Batch (0x2000000000000000000080102009000000000000000000000000000, 0x22206010026120202000200020000000000000) :=
  ⟨verifyGroup 9 9 14 0x2d4c10f55089f4645364a50e6af162877ab452a4ac51ded564abc6489f2a93713f2756b1c54866a3c648955289ccd52789b1464892b15e2d7578c907552875628d706947a948ecfcaaa963a4c5a85ab5d921c2d7226ad63866ad463a12ad4b9131099a91378b14788f16384d58af1578204cacd5ab5d4aa30578983fc4d8a2a45a895102832b67752a7c0891e5e2a53ba8daec31324d5e211ea566859e72b524220e6af1618556385ac645a8c77883bd66ee4644198e31e33270b54199b25b4d0c26ac5419253351e17c47abcd7499351354f9dc9299a8f7bd6cb4866bf4485ab3dad866b5c2d4f21c52e1e4230f2813bb0cae2944797c92b5d273716147935788508bb9dde28313281618f11558e49492b559b6d1c87726ec518b190b0bddce66a3c5a63a12661925bba958af14883a89935627351c224c3c5469f57c94c28d53c6ef2713e24e816ab345a877738a12062bad5aa16a9f1aa9978b0c31526618c3788569275bd42798cb1e82b3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c283 : Batch (0x2000000000000000000080300009000002000000000000000000000, 0x22206012026120200000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x98c740a897682c392d2c2cd9a254a5c95aa2a73101fe82c3a5c96e6bf0a58e97e54c598b3a6d2d8617f411b5ab1f18e1b483649351398fc6408b8ad149acedab375c824b1d8cb3c8e91f45572137a0c659ad511d92a3ec35981431566b244588facc8cd8d9a535358eb548fa6649492e9d66c35fbf463847686c147884b54608d5a0899a94c10f21aa9548b3e868f5c91d19f2508b1162da3d9f3b06a92a8f172619aede31d2737033b1d261faa509abf52a9167d0d664c43f5873d26a63e7b4b4fc9898623341564514bf6b28b3b1aa3f64b4b8ed9c8c8fd0dad55c987375fb9c92943878a8cec47a3f358c91522a14b259ba3c4396f21e961474114a2369b3747a84275321fc5cbf62abf26a4953507f02e9fd4b6792a3f41a5acd8628450e4b0f23a9ac645084f687255461e26ab38c8e422cc14782866d8fa0d72297355f9946094b5f831e977708fb49619acec2de9a9ea6a5f9ba442dcb94b847e86b91435ca3d4a2976728735296a883fd2edf252969ac7d67416abd46688ab357e0a58ab047ea12bf7384d6133726e92ad452bf49e88f2a3119b89b8a556697251533da0b3586e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c284 : Batch (0x2000000000000000000080300009000000000200000000000000000, 0x22206012026120202000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0xbf17e2fe6afd26a8e9fa0d79f93fa1cd5eb191357e8a1cd5317ac3c2fe7a314315662457e4b8993141e7e4f489cbc8acc6a6e705685bb5e6ec90b93244bb563a32459d8cb1a0f519bc641677f9a96397c3dfa26a87b145c96e598839fd7ed51661e61ecf7a84c626bf7b8a31134391d23a8d142b3b5522bf0bf33d0226e914c84cb148eb373cec3166a30e4a648d54d450587255f85fc949bb15d24e49dc745f8c9a18b93266f350d73c97e678d72fd93252ce33c5fb264a5349d8cad59bc65fa142b9232b308d569462427bc4cde1faa143afca18a1ace32cf1194d68202e9fd4a508955fd045664b37b492500fe836759b5423367a0a6a9ba3e9ac302e55d9fcd632e17a82fc5fcf5ab2115f4f6264fe6f350c3cec96354afcd46197f3d89c74598b3cec568c559a963a16759bf4c561c95cf4b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c285 : Batch (0x2000000000000002000080300009000000000000000000000000000, 0x22206012026120202000200000000000000000) :=
  ⟨verifyGroup 9 7 12 0x2fc33d6a810f55b8ad67d0c3f5922b59e324f55fc4c7aa3a19ef516efdc58b7a184bd6a1eeb556b3e265b17e1ee64ab59e6b2fe3d45cb9d1e35c334a1a66d547ae43dce789afd0218a315ee8f0617e9ea33c7acfcaa505ef13548931ea5b87aa4d7e8107b95a6ab151f43062a3d6a3dce75f8678c51eb3f2aa3d5235c4bafd03132d8e719a64ab4b916ad71ae5c87ab545a9aae75fa047a99239d7233d3735cab9d273c1d6a9f0cd5a8f76499ea935a8c9796327e323552e3344bd9a5bb554214b5ab1443d42079a5b856acf12e2d2738797ed57a8bf74852a3c488de24428e0e734f8730792ba8c9291dabc1c5be3b1347b3dce25e4bd9ad508ec658a970d566a844756a232b516b676785ba5d0f2fdaaf528ee916b1836f2b84d5aa8f06f47d9d9ee72d852d6ac50475c34b5ab3c27e32d53a424acd50bf45f84089ab85aa576792e4dc2e41ec5091a891d3560ecf4fb9cd6b3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c286 : Batch (0x2000000000000000000080300009000000000000000000000000000, 0x2022206012026120202000200000000000000000) :=
  ⟨verifyGroup 9 8 13 0xa90a554b1c7e95a08736ab5cebf16a26ab556b3c7a8f5a698a354c910e8e935898cf4745466b133cb1d5a1eacf1923d59f3f5a86abf46bcfc6aa5d7ea31ce6783ba64509324e59f9b899ae3347ab1c7089ac7626e72722d4cb8bc9189b3d261facd1eac7047a44c7528c54dc4d63b1349b9c1cea511d5696a738e49a9ce9189b3c9b8a5146285062951e3950626d525acc2652e31421d8ed702869a976aafee62fc179fc4097c870d73b99ea30babd5426287aa84ee5fa5e2623eb0939b3bdc315d3371ce3f92ec7112254fe4b838a5c254fe797eb5566c307eb35921ea3a53ac75483689d19a6d64afd5a04d5ef4556b3d6a08933ceac720c7a881565851aa975f8c55a47aab449490d666ebf8392c4d55a15b0747c63b3cc62b50609ab3ceaad172810f55a9723d4aaa925c4c7a863afd92d7518cd18efd126f50c52fd020fa66a845fa6450a7dfad51ea09f5cbf44d4bef54191d12f5cbdd6acf26e33c67c1e8619e932f86acd424c779ac7626e7598f51d2bf026af550a3d72cf135898a9132892448e1ee9d13a5fa04fe1eeb54f8bf27c7704dcf29d5f93e2b49acd866b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c287 : Batch (0x20000000000000000000a0100009000020000200000000000000000, 0x22206212026120200000000000000000000000) :=
  ⟨verifyGroup 7 7 10 0x41adc9086ab9e635327a28ae7848a2961a9da6732f1e23f5aa2944668b6f73cdc7e9aa16bc9cdc4863a7f19a3f882a153f33a4d6e1576295c4658b6f73cec1c2fd2b27ecde3a26f1d18ae727a73b56422de3deda6acfc9e96d1cf6bac87bcf6be3dd050eee7b3e166b4b0f59e96d0abd05ab197e8505e2d51cf3d9888c9e2d5908e7186f717e315ee7eb866b5b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c288 : Batch (0x20000000000000000000a0100009000020000000000000000000000, 0x22206212026120200000200000000000000000) :=
  ⟨verifyGroup 9 7 16 0x4fc4e6d61cf6b67e1c465fa931ce54c8ed5d8a16efd66a5c425ce04297eb6b74be4c1c299378c119b853d44cb3c863f5262fc7ea4d2f4b0b73185f99e5716a5298d1e2045bb3470b142951ecf37a8c7e884a3cc111ec5295ce24c7f1ce8f6782bc950af4cdb4628af31d0502102c533d4a8f0c55299e7f6a867d4433e3a9cc7c27b438ec844e509739ef3516ba88b5c747ece63e4764211ee73de6a232721dcfd9b8175eec323ae7a28a919e23ac573a64474c573a951e3144754ac378a4462863a94fd3c47eeac5a98a3354a3f4f161bdc7884f4ba7f7e9057396120ac770a4e4e2b6bf0bac32b63f4f2c71fa3f6b6d59a8f14e63f4118e24c3ca3d8a39d05678a509952bc48ea2586e9a596c6788ea756e39c428857aadc7ab352e24d5d12751126a8b343fb3cb60af5c8f52d4e767a043546acdd9e990b5cdcde3152eb751839cee2dd2e093bf5aaa125e9713af124f050eec318a25d8ee7c990c265ce2dc979271b9bc361fae118a9719ee79d8851bc41935505aa811aa67a6449e0a12f4be4e32b725a8c4d5867387ea4e930930bea141b0d8e24ec37889896ab7d1441e0c4ee8b416a96eb6214911428320a39cde2b9aaa316a448af4a8f115f414e9414d446542fd09d62bc4de1ddce1d3050eee70a142b559e810d55192e23a5ab559e9918a3f58e23ac7678c712ec50c54e8c5c88bdce931196383c53a4133c3d5021ea9d2eb1cbe26a3f071408dd5e06e9babc1cf3920d5e5f4989d13a0ba9d5aa04fe204910b554a4c2a56a2bdaa993bb0e966b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c289 : Batch (0x20000000000000000000a0100009000000200000000000000000000, 0x22206212026120220000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x35c6b85aa95aab92b64760e1eee14bafc679ea475ce0c97897c6499e3346f5c98a8f218cf15a8cbf45fbd67e27e4c70eb0d0464bc5eea917e1ea5f37856a343ea951e3c42b51a324beb5112b0afefe2945fa4dae1d2cd0c96bad45a8f74987bb852ebf408e939d392b7331c23c59267864a958a430ad7e862bf6322a2adcce0b3f54828512bf19e23cc63a4f50a567cd462ad0995f99224eb623464ab47eafc834b8cd0ee3f5aec31923243ba3cae41ab54a950d73b8a1324415eacd57830de2d75a8e71c2975fa043a473ddd4a30c74ab59e384c933c3b8f5509aec312ebf17752b14863d462ce46499efd0cf749ea5519e324f55f864a958a439faa6965b0f162866b255a5c83f55b4519e26745b48b0d1464cd6df5113211eb546d77362d4c96b85b1923256b0716a2ddd2cf408c918b41082dceba326af3f172172cd5b86bbc462bdd92192ad67d45520e7324eaad18e33493b0c30dd226542b52e466866b24ea3251aadcd8c916b076ba54668c31eacd388d75a97281050b0dd23d47fb860e324b918b0733c864742858e931617eb247e9d2cf9faa696334628e761abc39e8a1ce934e8c978ad4b90c5a28c35c9053dde2a90af1aeb5998c94848285cc65059996d97d0430e964647f5cd151241457b54e967a043d59a2327a9a67e5c8649d55a106f52e44bb156ec7ad9ac3c58a126c51e27bb255a16b8ebc57e25e930c954dfad73a48ea434b0fd9786bdb63b3b126668f727a951cf571861eebf5bd75ab310286f1a2b56621eb09282a8bf65f5b4482266e9a935adbf4f71d3050fd9c8d71eaa98e921ad856d6c566431d98bc44791d31d5ae7528c319b314849d8e790c760e8b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c290 : Batch (0x20000000000000000000a0100009000000000000000000000000000, 0x22206212026120220200000000000000000000) :=
  ⟨verifyGroup 9 10 13 0xfafd25c9a8c524e67a846294518b357ba5d6a1194d686f50719ab144d4f54bafd5e04714d429752a041d260a6446890bd5355a502975a8cd066c46663feb697055a19d2c1578a1142830ff90a4c414fd7498a9752a542824d6ee254fe5f498ff4e5214b8294cf2fa4c872a8954e493a825312e3d5135b33d5ea90a1548488f55aa851e33441a855e1fab910e2756ea114515e3d54335a59192be0e02bd431999bd5128108ca0d0e464875085b10eb90e747a64629ea3d5ee9d5a9191fae93155e950b541835d3a33cb65f24e50482d7e666749899c1c82a250e1eaa13155ea9ad9ac5868a28b695bea23f44f72745af931ab8a2cbc9eb04849e3310cd98921b08b963a5c78c1ea6105b0d7c789617a8f13d4548a9839ac548f126b7130b7d529fea36f1091aed23c662939b91d1d223ae93d54a26a28642f55cb06963d4a293da1cc47b873e4d670a9badbc74972c12427e8c97ba96973506390d2e2be2745e97bd941ab852aa73d14b350a52e67b5784cbeb68b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c291 : Batch (0x2000000000000000000080100009000000000000000000000000000, 0x22226212026120200000000000000000000000) :=
  ⟨verifyGroup 9 10 14 0x11a4920a32d6c1127751a94a69fe430bf448adba5feaf052bc5ae9f1d24f5ea112bf6a8f50937ab5dfe950f55487720ce7ad8fd4b82858a970fd085aea352a045c83d7026354835deab50f1a6aa4c727a16a797a9b45097e16a11ecd5088f519e43d56a95b1848b144dd42f51c2bf27c628f550a555f1519a2fdaa2dc234b95195e951722e5ae9f3c905738b92fce920ae747a248c8e79e862bd49e8878f91e82126a6cdd521c33716a88ba4508f50f8fd73b155e1ceaf115a08c5a69e42769a7eaa57f07ad9ac7e86388757c7d064d42bd1b150e2368f29527d1e14a830b5448af2631f41a54a0a6e4aa3dd21529506d21974174254be2b8fa0c50c469e47e89ad35eb51408970ae1ad1a794aa3d720a512ab57a852a55fa338a50a57aa5429a437aa26a25b16a21dfa14b4111a448a0d6ce61e5065f0a946a1deb1f6b81d2cd46c5466912a914d36864a0a470ae8339d121fb4d1fb75142af8aa557eab (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node326 : ClosedState 218 (0x2000000000000000000080100009000000000000000000000000000, 0x22206010006120200000000000000000000000) :=
  (branch 113 (branch 85 (branch 173 c270.sound (branch 157 c271.sound (branch 181 c272.sound (branch 189 c273.sound (branch 197 c274.sound c275.sound))))) (branch 69 c276.sound c277.sound)) (branch 121 (branch 85 c278.sound (branch 69 c279.sound (branch 53 (branch 165 c280.sound c281.sound) c282.sound))) (branch 129 (branch 85 c283.sound (branch 69 c284.sound (branch 157 c285.sound c286.sound))) (branch 137 (branch 89 (branch 69 c287.sound c288.sound) (branch 81 c289.sound c290.sound)) c291.sound))))

set_option maxHeartbeats 18000000 in
private theorem node327 : ClosedState 218 (0x2000000000000000000080100009000000000000000000000000000, 0x22006010006120200000000000000000000000) :=
  (branch 141 (branch 85 c263.sound (branch 89 (branch 45 c264.sound (branch 69 c265.sound (branch 53 c266.sound c267.sound))) (branch 97 c268.sound c269.sound))) node326)

set_option maxHeartbeats 18000000 in
private theorem node328 : ClosedState 218 (0x2000000000000000000080100009000000000000000000000000000, 0x22004010006100000000000000000000000000) :=
  (branch 93 (branch 126 c247.sound (branch 122 (branch 130 c248.sound c249.sound) (branch 113 c250.sound (branch 121 c251.sound c252.sound)))) (branch 101 (branch 100 c253.sound (branch 112 c254.sound (branch 97 (branch 122 c255.sound c256.sound) c257.sound))) (branch 133 (branch 126 c258.sound (branch 116 c259.sound (branch 113 c260.sound (branch 119 c261.sound c262.sound)))) node327)))

set_option maxHeartbeats 1200000 in
private def c292 : Batch (0x2000000000000001200080800009000000000000020000000000000, 0x22004110006100000000000000000000000000) :=
  ⟨verifyGroup 8 6 13 0x2af151519bddc44d515156162df411959d1e97b1aa25848adb6ae2db8b03f6dab0b16fb67a5cecb1882a6f63a28a1c148adb6ae2c2b3cf474aaeb3c1696314bbd2c1119be7e96b3cf4b193db3c16a37128a2ae3aec2c58a8546ee0a389d2ecf6d2eeb7967b1d15fb410bb1414dd92af628fd9e8971fb3da28b38af15b69b6b9e2a5d5370c346d524dd5e4dc5a2f44eabcdf3d82d64989692f76f0c92edff4b9e951105ac87edb6a37722a074c16e38bacdbe6f4d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c293 : Batch (0x2000000000200000200080800009000000000000020000000000000, 0x1022004110006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x27d45076c64769df7585a8c3261650ce38287894d6baf42bd522a5aec374a0c628c515a2b59283758e3638ff18a769de3a4ef66c2d469731e3bcada294d15e896b82b68b6d28a40a0c8abbdc217b45076c64aecd0ed3791917a2aa0caee15196129a5171e2a592f1102455aee918a788b16b9524643162ae904794bd5035b61899192a90549b454a0d3232546635dafc8a8f13a6222daf1649590acbd6eec54fa36324454c9b4a4c8a81de0ac564b0dd737 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c294 : Batch (0x2000000010000000200080800009000000000000020000000000000, 0x200001022004110006100000000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x5896b410ed968c378d343b65a0cb76ac4e18cd2c5894614654d6d86bf0c31fabf54854986b10eb618a365ad52a1d74d3b450962abc56625d47e8cb75c1432c5fb56b6355051aeed16771a56a33d15b58551769fb2d8c87eb0ca30e76192e51ad41fa40a4d9625af13f54624c78afd86a91961973d7e88a8fd8cb0c48b2d0277abd8ac90ed8c8d71e3376183f4cb6bb2478b0d8a196950cb19b5955e2b311963ace3829ab19588c51ce77b3475b0c3169a3c4a3a5b5d6a35ccb27a6ac64618fd65b155e9f20a739de32c4faa54235cef39d2a45496bb6623b416a16a9f4abae222773176cb435e7632cc389bf4718e389c16324b49edbc579e427b6f439774f8cc4395e3c53ed51aabf09f7e857a1c9f4ab9d8abb097658cb3683b51951b247192e3b51551ac58e3f456e6f151fa4de2b6d1fa4862b3d0ed55e2b310d59e8f196c653e45432e5afd18ee922b310545d6d59e8f196c652a06962bf47eb84232bb78b541ab3d8cbb552ad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c295 : Batch (0x2000000000000000200080800009000000000000020000000000000, 0x10200001022004110006100000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x12d16f96db6b60c3adbae9a29a2ee972d25a7fc44a0a52fdb0b14ad889adb412972db0c645b4b6cb6ae5acb6d5e9b31152a896f968b4db49ec64bb8546b3671875b54cb57e535192a2565e32da592d1fa5dc62df62a3d46f96d048c8c92df6196d2c314c9b08616636b096aa5eb6141898dacbb8c9b7d86da2ec7e9eac3add3736d71619692da085ab2c9dafe7a5f417ec7c667a2d451a55131965fd9c5197f3f96cec758c57897942e2a32c89b0dfb41ab861a54cb18a41596789dab50eb9e8c3509961969762aa49693b385da7eafea20a154d448a9fb4109775cdc788cb77cc4186a97f8972a4c375b169a25b41186bf0b5cb56a20c93186a35fd44a8ad22c36f56e82584c29fae916fb08f1b5cc65b4d6b87e9d21e52e6f3ac3868a3b57ecb13d4c676244eb18effa0d5c8c896bc44f5db194b8bf1e2e31dacbb58fd1d321064b15e27ecb6821d2355532d0ed54d16535125a76890b162a56c85cc5e34d568eb35c6b95a631612b85733875a0b1f43e6c4cafd777f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c296 : Batch (0x2000000000000002000480800009000000000000020000000000000, 0x222004110006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x70bbc1fae1a0c9418ae118b417590b77c6412547f0f6d9c87ec968224a85db541076c267b37b48eb47d3d0a0ace7ad5b3d2ca5874b8c7ac948acdee623c5db2481d1477b8ece2fc74af51515a3a5c692c7ec63a4548fd3a563191eb31b5d34a18cb858b896d48ce465cc5da5053d27a98db4768ed81a13791765043fc4d678b13da0df5aa4648cd0c76c953da2d5c4f6fe464b5876d5e27792e6ab88cbb459b9ed77f1ea25af5a5afa0f55fcf6376d2c83adcee11465abd471c6439e8650d137a9453b4b99cefd8ce6502324b694b5b67b050d58cbb49691bb985f9db3f4b4588b5b2d1b05b6bd55351 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c297 : Batch (0x2000000000000002000880800009000000000000020000000000000, 0x222404110006100000000000000000000000000) :=
  ⟨verifyGroup 6 7 10 0x61c749257eb3432464a3c17b6356d1424aad649155ebc5462c473aecbd59baca587e97fa2d6f2652ca58fda8e4d66cb0bd51864dcc888bb6ac65d6494a8b5de2e3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c298 : Batch (0x2000000000000002004080800009000000000000020000000000000, 0x222c04110006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x75c6ee7592da40dfb57159bf9575183f48151af6270b2ce4b6d21395dbb42bddb95b08e738ced15e324af146a937c2eb230e103879cbb697830f110575c2c648c7499456abb5524444de2a55e0aeb0bf56bb446440e2ac5aba96e75ede46aa973d1e22ed0e52c788ef5fa4cad8fd146eb5e87e9de931c238c7e9022b34a8d926fa08c9315132275b27b4b73eac48873cf4e34f856b8431e963b57f6349876afc4dec759085d8d275b0bf49a7a2c260ec71976d2f0a38c27f36d710b498af1aab34e8bb508cd52d3f6304facce22225aac42cd6a9f0b34f8932c55e910fd828bf8ca74fa1598aacd4385408b1d1505105b68b18dbb4abbc42aef159e6cacac231e161fb8d9ed2c568e322ab3b1cdc5db9d2a09f64bac648c718e6f85d8c7588dac67ab313976c0ce3548fca092da683b6c71b0e750ce6b22b442d265653f63cc8bf13b590bfb1919a68b1276b27d17e5dac622b599ca84515c24459b9940878acc792b2ad8acacec73739d2a730ed196e16b8bb176eb28303b1bd4516c633c5da1c0eb51b271b3d1470ba596956ca2d8ca299b2f658ecf955885a67e87c18b0864b56af8d9e876854bf58e9385d2c661d705139c48cbbeb84569ae0c289c4b241db571da3b6af4b9c870bac57a72ed8cc2ca6871a56c20c976d36623f467bc4307617e821e96d796bb63258c415db5703fc146b9e39576d2e72b107aa760a3f47ec159656c598c532d277d708ef051b15d7055e82b73d8abac226c5519c6f115e42e96196931c2a3adbf59341378bb272b498315f7d1da7eda45dafb6dab83c592a3adab48988b76acdce59 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c299 : Batch (0x2000000000000002000080800009000000000000020000000000000, 0x226c04110006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0xcf9699ed2c15bb8b54adcf6124f6061676d1634d1965995b7d7ed443ace3b1d140bd15e5edf58b618296d1d73d0bfd8c76de68a1c76b9ec24a0969a6c566f1b0c9b56a229a2f6b2e3187b68446e2d5b1d46f20b1a8eb5d232c356a2ad7a8d732478a8c28b577ab2c55cd7469de2f5d232c5a97aa362baeb6414eb17ae3071aedaa55cf11775b028dd70515ef149c2d7a2a457bac4688db9c2c42dfa42de28485ebc51aa3152146bd2eef22eea2e364b142ee0a2edda1dabb758abc14cf2a2ed65bd6c21921feb1a8bf4ad8bbc296aed0b0accb0d2f064442db87a5a4c66ac22b4e91ab11b6e0ea219265a4c31537649cea3adbac2f526758cb0cba8ac2c935ddb0b0b3e1c6ad5c78d16f2166d50a966bfcf13a6a2e38c8cf2b6fd3b44deb6666aeeb0d57595126ecbb59991dacbabacc1eab10fa77b24324ff7e89576dfc5ace68d85b6a34b7fdc596077df6c258459aef33572cf710a32aeb33c8b373dfdd7832a25c5fe058b25d759b38758ff51b26aee39e8a2d64bf9775b1119e96db9838f1379b38cadfc39ee36d0cb589714649cdb4666db5951dcea38702f4c937a8cbbadcfc28e165c42b5e30bb68c99e8bd0ff638b32b6f15eab432c861c6cd51b252e1e2ad2cdcf572ce8c8be8f562f33579e9a72e24f6d66349cafb851961cef1c9878b167371b6e1ea21fac71e207db6bc55aa385d2e272d27a18b0b0ed2fe5b1112d9ebd47a835d622c5d70b969ce2c685a55791c6a18bfa56c78d78c56b21de112d571cb44b6da38e87151ce39e5a10977e3d9240c77d043be5b95566ff3dab876876c26333d0c296674a55da355e219f59355eb2da8896b545e8ef889aae3103abcf426e67bd43b59b195885fd8dab51035ddb2d8cc2e9b31 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c300 : Batch (0x2000000000000020000080800009000000000000020000000000000, 0x2222004110006100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x27b211219ec7696b308c8e79ece63a26ef54f6423d53d192abca6b6a32422b50e31586bb1fa0bd9ec743d67b211671fa5c0c6385ebbd76e31057894d74874bf441541ab8b6b16b3211da749451df630afb6d658b1d9c91518a4557e28dcefd051c55c21c2a363a32f118a66a2a504b5d35598eba652564aca2ae911951a2aed1da0bdb1b0e2af198c2c1ce2b6e36d071dc6db73a88bbad873c74adb267a3146ad8cac8c52ec265775f739c42ccbbafbbc788f558d775b9489ec241675f23c54475d21c315788bf1dabb73db423a78acc31aeebeef988f10e364c547fc14176e7468e7166ed0cf4997c78a2a955adb44f9763a696ef9c83d526bf38c6a8a17687916382a4ea25355f2bf638aace6f1b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c301 : Batch (0x2000000000000200000080a00009000000000000020000000000000, 0x22222004110006100000000000000000000000000) :=
  ⟨verifyGroup 7 6 9 0x7ec645f9d676c743d6c224ede27c739eb1d6ac845d56fb08f52a2eda6876c748ed367a166eb3d439d7a0d751dbd92fda0c9488862b84e923aed5a856a3efd11d56bb5922d42f55aa30bd4eacdcf392721eb210b31dabfb1c96b20d59eab2199b6cf6a32113d75c66e337 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c302 : Batch (0x20000000000002000000a0800009000000000000020000000000000, 0x22222004310006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xed1d7519edc49e8fdac84ddd65a4b4dc67b0513a5a5712e27fd4632fd1715649bc16dee99cc74708b58e87ad65519b874c76723d47a8af75b5457e327abfe7b210c92eec21923b63290d7e7a3f4c70a35bd517e885d860b599c8b695fc6bc47ecf41aea3498a321f375b145518a363c2e832516112d0e314bb32c65e6d9235351163616b84b858a55dacb2a22c495b68b3cdb5ed61fa78b242f60a28d761e23f4cbb6b15938d0e90bb789d28db7b5b39ac9670c95d8a337d6c889fe32c78b1c3a4c782af5ae31451b5afd15144bc5938d2b22faf159eda2bca35ce1739a0854abc4cacc548d559a8458966324c608b65ac4b349a54b0a72162c9c28b3176adcf5ab191da28496f51662a4ff6a8a3112af196a964b1407db6b15e2314325fecb7e87fac4b3a82d57aab6e23f519090db6b21d2b19cdbcb7882dc6ce1cf051fe31d9ef5b6d463b2d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c303 : Batch (0x2000000000000200000080800009000000000000020000000000000, 0x22222024310006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x2c64aed0a8ac65af51c3830b0cf66e1eae10ed27bad92874c166e33bb96127b7727dae1db250e1a8a7cd7b983d6df2d2a23c423aed67eb672176f1a0c945e8813a59e3a4ee06f76b85262eecf1d23c4ef6f0e1acd455f37b1acc7e85697a76b5e5a1fac717a2f4c2af9c874c74b09e276cb49c8bf31c31e73857ec96c63b458478a3e5aaf1da3a67224ae14755f830bf708778efc2c945c6da475d31f9c8c291f4508cafddacd96d8d470b24a1254fb5c92952ad578749ae4955aaf5e84655a87096b555a635d856abc1254fab55ebd32c2b55e28243abd7b0bb99052b492af42a5da2e6a956892b5c78ab57a078b2683251af3d62abc589522742d65ab13c92d15a41bff06cb4988ed14c6bc49291f4ecf4628c96b8bb212c9217594788ea045d9ce8fa2862dc42f6c256d8da08b1324c5b8db485ab75978cb48e8b6d4418b6da8ddc968e7326db5bb8cdc9c88fa685eb143a4ae9f1fe9739c577332e056e55e2c918abda08cbc6415aff8cc74586b2414f1a0c967208166ac43c55a2d58ac91d23a55a1e30b62af65a11d62862cb59371126a890592a3b599bd8c928bb3265a49418ac996d853a2a2ad6045bd936324b3915a648c9629610e94a8bd62d64d227cab98b713ecb5e21619c83858ac99ec842c6a257ec22da9519fa8dc67b2d7fe0d463c45ec7c0fe4faec7895f12ed58c95ea25063f2d151bbcdc8489bc753a27c5d8bb4f98dab3d18a2f46f1b92d1c33724abd314577309698d624f89324ad56285ad448e9419689f9298d762b24164b6f47d7b630bd9292db093f0b1b0cb5251cec525a8faf5e227d2111173cf48e9514095109f8caedda1fe232d6ae0d66eb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c304 : Batch (0x2000000000000008000080800009000000000000020000000000000, 0x222222004110006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x7e8e798c0c7a82c6bf5113178d65860a941b0dc60f11e3251da78cc6f6330ac8a96b9eac3bda0d76232c312618ac961d042a5861aec3a0bc47a8f55d8f124ad71ea8361c84568f51aeb1498ed5d8f50f55da0d872dadc4c3264a22325475860ee63054b16a3731ae2a42a6a2d764837d6451b258aaf093af95f17b59b785ebc706b3098dec6635d06bb898a2882d34a2ab3378e9591eb4598861d364b6f28aa681c72d8cd36e71f125536c251474a0c2af1db6cc6be32e8ed666f29b1892aa4708928a941ab59224d8aaf08f89aec2d4e72f4a2a7c9604f64b14e749a8c5d90554854a5a9f7492508773aec788a320ab54a843c1552c962b0eb6eb09bafe064dc78b25c62fcbbaf82edc659c14788e382af4718a0c95e2c92062c566ed54838d3e8d1fe8abc478afc758eb71b2456606e762862a0693078dbcd7c9898a6e57e4b51b9acdc31b1e2948ed9688aca5d2242af18e3255f59141788ad515419486199363593590af49d065b5b11d8f91d9091d22b5b94ba43b63a1d705908f194a5b19b68eb28abf1214a89ca555e5f87ea0586e91865192d5483f592c35f8c305f37a8d5ec5b08788f1c8d8c476f6b5d44315e239ced8e8a31d2b119aad8ad66630b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c305 : Batch (0x2000000000000000000080800009000000000000020000000000000, 0x22a222004110006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x25a5c459adb290ad7aa332da292d23aa2c667212eb589ec25d719818f10fd56cb43c65a1d72db9d04769d23a6da15b63a28ed92ce61615b6342c85d6465878ab617291d2788f50a3a28a190c9454485d5d032d75d06b71f11d1eb2d0e92e2e1c99611c371c1c6ede2237116f8e9c71bb58ac8a920a2a58ac3b8b245a6e31bad963272486060795eacc415d6cb8ddbc9c9131468a939b6d8dd6166eb1d6079b6d65676f1d62fd93158dd7c4962a0af62b26422d258d5eeb8dd6e825ac32d8a3b4e31ea78a428ec4ed7592de485d6425595c476c746aa3b6f898bd2fc2639375ace375f019ea159bb4769eb158d8cd38c9ca0b15232476b36f75d8c758ebacd6e8a1298adbc4c6725bc5bed24e484c66beebbdc0c3146493982b2dd65bc75b15663d6062ccf109359badc71ba6849592a31ea0eb9e873c66f371bdc4c57878a4c96dc465ae2c9c9865a4cafc1c6c1fac9c898628cc3192b1242ad758ed12ec909765884a433d64dee2638cc28908b375dfd5a1d6e364e4c32d5a32ce7838dd7c4157148531b687adb43d58b712b27adbcb8876b273eeb968f51ea356334d075e35923b67325818e315e630f565876b85662bcc91223b85ab24decb75a4e37730b11eabf38c20a76b846e3a467bc4c6b38d859a4b0535459b34628b50f192ab454b1546c91e29292518b2d82925488671524b60ac564b0dd7631ea42428ccb49ab4255464f58d658af25482aa58ac975d6ea337 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c306 : Batch (0x2000000000000000000080800089000000000200000000000000000, 0x22004110006100000000000020000000000000) :=
  ⟨verifyGroup 9 8 12 0x13711581cc4498c35493b207254a47ecdd471d15e8daec22b3127739125a5a771d818ed296930bda5ce626264ed14ac315937897a9af405c333380b86667af8494969d3b5829375acc2c33f9493f9893717a67a3d3e48446eb315237050b125a52af5463f5868f276b39c852e16bd236c31265490b51afc2af1989ace3ae9103508b1c74258714897c318709641c526912f83c72e9329bad5e11e14a5f49ce452854c6d271d6191d1e20acce696e98ec4c8e9e228b378abac1de9603c976971d898a8c1482d4c1328983338994cf5f75a4d664ec2b6c38dc1485a969dbc576c50be2970b11385b15260fd389b4496967f2a63a4871d9bc496965f099a888990eedcb843e448949c0d7e20647ac47892589857858246535306f328eb2bcdd062063a43a9fe731326252c2d1ebd0963793d468199bc5c6264f49afd464dc3c43c672bd25d2ca98b16098aeb0eb708369511e353338f137c4d8a5fa4d6646d76ad (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c307 : Batch (0x2000000000000000000080800009000800000200000000000000000, 0x22004110086100000000000020000000000000) :=
  ⟨verifyGroup 9 8 13 0x2a689b2c23b4b76c0c4ee3a3f49895e4c5c29985850ac45b47ed5d7a2546958eac2b4968b192bd68f1b5989dd1d963f48e8697ab5466bb6066f0fd1ead50d792d2e06097131321cd2a25a265e26d56b54198c62369539ac5768712a5685f2bf4e26e17deacb829131aee909fd6e525064afd20a2530b44de2166d77ee4457885abd8a31dfa895e8ad06537acc50962bb12d6be9c568d759a241fe6224b1da5c0c3c55e31dae4946bcc74e2bc4f1e25f44c2c545ea8a8ef84817cfa8ccb413b513ebf626cb768a13c4c72964a53d378569bc3d4deaf8dacc52cad7a91b27a8abb4ef9d8b12b626cb15e4655a768a9a53257e9051fb2922b3178c2dc2930d726e8ea4e364a45663b3f85813c6c8db5c17c58cb637477a9472273f15740ea6a3d04818a1df547a0ca485a8f2d7e89f9275b10e13c39d8d2238425af5a390daf1b08e11e621ab3122b43a3c2de2c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c308 : Batch (0x2000000000000000000080801009000000000200000000000000000, 0x22004110086100800000000020000000000000) :=
  ⟨verifyGroup 9 7 16 0x298e60d53191e8652c1dd5e330bb508ce57a4c5e8e1679bd661dc4c865549a43b91c3c89f7a92129b0509fa88b1a3cb6b33761c6c628c5145a9a76bdbf8933144b6debd9c8c52964b54ab96b9250ee4b5ac4181aa896297aa5568b96b9fc29452b5dc241490a4aad6289694594ab57a935984fc9faa433a4eb6d761896dc414329a2d0c4c6b2ada86832720eea50d55299476a4e4a03fccaa56ba1c769ea2ccbd9ca4e5b4b5dc4c1218ab858a27d8e11f3b18b87185185b19245e96113f5bb1ae462cec5e8bd56c4e5b4b0952a622b31a193eb9098d8caead5ea0d462732115934e2e70f6110f6789cb41215cd0ca1861ec32da5c4cae835d898ce43f6264c498a15d2832528996362856663155cd0c7e931263218a85297d8b4761c2c5193e2b48a95aaf1251230549acc89966d56285325a831069b92d89ce44b4536290747272969154e429a272d4692d94a8c4158a419132428ad4c8ab8526b35e939122b3074c2d073f1262b73fb982052933a4e7337025a9785ae50654c9bac5674761bac829762528d05ca7dd227c9fd36429284466f6196b149b8a99684e4eeaccdc4dedb2109f9bcb58a2ccc592c158630cbece4b6c84486c21434dd476398c5456d5ab19634a67228cc5058b0eb71916731a3889b1c41b0c28f6d61ca451861d6d3e8d9bcb57ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c309 : Batch (0x2000000000000000000080c00009000000000200000000000000000, 0x22004111086100800000000020000000000000) :=
  ⟨verifyGroup 9 8 14 0xaf4844de5a50ca1cdc9bc8632e317a10611b24c952aa524aa15d9510cfa88d70d7a88bd9cc94df1b59925464a8c4c7093d4e64b1b65bb45ea6e226d54deda059b5d962e249d2d77130974e6c2898b36a90b61b165a2e6b3c4c65cec4756628eb144d97378c863b84b095ba0a72b11962cd776b85db5d1e56c8ed4430ea3392b68f0cb9cab681a98bdd4c3786f2eeb358d2c6bd6d8f131862f45097abb30daf0b92bf40a159a466e545371865ece63a1969c8d7a893918665d45428d9684fd06c317ad71060c350c6dc2cb26e33452b84de0a56697a6f3face4a28b1d050b0d626582c733452273959cdc598505c2b36084327cb12cd873f8c837abc4b89d37acc8989bc742a4668159b54a094114d2613992a454625c484b1ce4ce6f59af445492dce6e19c52a3458e6e979c89fc663ac362bac9b8c39293d28632c32ea77732aa3837acd533f9293d9bd463628ed51021768dc289bd1c32d62585673b758658cb1fc58a4d674b13f378d8ac8b3e26e34b0b1a5c7627519686aa6ea38668495666f6acfc8ecdea6eb06ad4459d2c495666f9f859d2e5a0af628c365a366f1b90bd47e913186eb9c827b5961a7c8a97da193d1599e85e98667d2bae6f398d8c711e9eaf4a195705ed2edf6750e273917a3acc347881282c3628c72b246dc64e44b49af4a9a36c32b2cf59cde3a52c9fcdc759875b0835e9fa2f6762f696d71511c73f9b96f2c4c389ce4a5941b69599bc765ae9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c310 : Batch (0x2000000000000000000180800009000000000200000000000000000, 0x22004511086100800000000020000000000000) :=
  ⟨verifyGroup 9 7 15 0x6abf489bb4355fa7084fbf44fc94858d589cb5db4b206131bddc626a387fc4e863a4858d589cb4669fa1732d76c96963a4659aafd0cd7594765bb66e331d212566ce4eb252ff708b313eb9263091624fcb5da471d232cd57e866ce494bfc27e4a15ec5166cd9fbadc215e59b345991375ae44fb2dda6f19e768fd3167227aef908ed42c3fdfa355db13968773bc1fec35c962e31df1120665bf465bb66e12d899dc94d1c81d0ca287ed167227aef3a6421daa31270b0fd5d8ed65c4e5b4b15e3ad8615eeb298673b4c565cdc662731d29a13f5b9d85cbb68f2d0c56b8a34b5c63fd03a3890d6e875f1da516723fe4242c7486aaeddb1396d2c3b58e28ccb4f8e9212748a13a5d6e361cdc8e1d2c50c7569733b0eb6aa7231462b84a5ba67b212062bc66cbea39fca43fdc615f3f758bd19ecb7e8e3315d217275355db2d089b2cd57e8cb769d23a58b3737a3463986535311db251fb455e90348456ee21fac3afc4daa1db0b1468ec0e8e3a45c986eb1ab0328a3a4d571c4e6e2435b1fb031db0ba185d8d54683b5666f5ec4c23b477ec0c24aed5e8bd5dc2e968318a26ec5758e3639131fa75dacef03ec4d7a315c2935989f23a475d64e5dae16595b51d093acad9399694d8e84ab348ea22c59f91da1ba440e8e9690394bf58697 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c311 : Batch (0x2000000000000000000080800009000000000200000000000000000, 0x22104511086100800000000020000000000000) :=
  ⟨verifyGroup 8 8 14 0x3145e8d562bac71b1c588eb5e8eb6a9de3041f626bd49acc2ce7689b2c858a8ab6eb44e6e18a988c5adbac7ec2e8ec30eda2875b167a4e475cf4e98a8a2bb4a3aa22d7915669af52721ab71a28eb3b6bf1598943614818a1d468e9cd3481a733d948cd14a3accd9cdf45c5418a8eb2a3137ad14545863ace93d65215aeb1034fbd5ab3d9085299cd50cd59bbc40daa61bd4fd22a236b3988b312665c0c52926eba8bb64a3bcc5061b8c61a0c61b142c6764c68f0b7594777c5430e2ae916161875cdc6ad2c2cdaa31c8d963716191c338bb5899e2cdaa7fa889f28eb377bd44f44ed76a530cd5898b9172bb354a3b0e16fd0c1b186aae6162637119f634f8cb2cc5983368eeb4fae5ae2964c617632763d697135dbb65aa1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c312 : Batch (0x2000000000000000000080800089000200000000000000000000000, 0x22004110006100000000200020000000000000) :=
  ⟨verifyGroup 9 9 14 0x2be5abf09f8ea4a2af1913e8ca62a396ae44aa8a28aaf56831d853128b29151988959ec6573330954983991d4f8912530943d0c252a5d0cfe24aa14f94d731b08da54e64cd19a289fa0d1b8e9664cc284ee2863fa967630e3b1b62c142964a686b9125a58b910329a1c742a29f2a27f5ccee1615196ae41cc39d9d733b047ea32d5c92d2e53e4a494b1414ece465729f0cbcb494c657273b18bd13e162811ba44730815c81dd729f2987c8299c5c906af9cd1666fd25a24d8a129a1a0d3b5788f98b2d083276a396bb572494a194c50c4a94d8a4b573318d829a76c50516c3397e83153e531fab0d14515317688762d8e5ab9998fd2b2a189399b1586f1092d6de25153d17a52bc50614a266294ceb7a4eb6f10fe19d0516fb18afa58969de66f14994d8a0edb3a7c9f933a88a3a5e8c61d6c3f8955194c3568a2c6671aa769de7e2bc2953d4abb666835c888ab2bf8a2c66c22ae4168a75b6cfc3389f39cec10532db4ee0a53ca0a7762d2d66eb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c313 : Batch (0x2000000000000000000080800009000a00000000000000000000000, 0x22004110086100000000200020000000000000) :=
  ⟨verifyGroup 8 6 11 0x44c6b87f89a54266cb49bf4398c628ea1c6c32ea24aa3526f5082bc40a7134abf5270b1334a9332be8e42c0968143c4de21823195a877ab5449892a16c51aa82857a265b137884ce52930a189b1c6588789aa5fac902ba4d460ae4312c989579d881a593d277254a74e52c58a1d964c42c50f2d5aa4e2628c132a91325d46a0c5498217257a54e62c43d5529915e9531a1c519fa284c10f596ddd1a0da95204464ae25b517ab1d6293998c915a51a64648434ca3c648d74ca0c659ae57a4c15e4b4995215c2a4ae434aa1e16ed (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c314 : Batch (0x2000000000000200000080800009000200000020000000000000000, 0x22004110086100800000200020000000000000) :=
  ⟨verifyGroup 8 7 14 0x11e4b47fe0c9297a08e3356d8d0e5042e54a0ed5cd4456c7d2b2d1723b55b390a52644b4fe896aaccc60bd6b8bd56cb42f55a2f5af250adcfc56cb476c95e20ed9eab5ff8309576acd26eb15b5049e4b433ee33904743d6c7e4f40aeb37a9612c36f1db710a17addd1a0c9b6cf47addc64e5e832d0c9a0c945e8a5153196b99731d671d49c4c1db3d25af554857ace9323241672bd196c91faac913b8919a3b3c768ed67905222ed9e9eb770eda2882d348cd155e53428b6fb896fb5d865b9b468af196c90f1568f135d26bda0878dc4768eb51e32b96accc2b4b97e82d54ab9173390956ac65da030d34ee2bab428e5a67ae5e30b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c315 : Batch (0x2000000000000000000080800009000200000020000000000000000, 0x200022004110086100800000200020000000000000) :=
  ⟨verifyGroup 9 8 15 0xa8890d4482d66f6115768c378ae6173f2a24fe5a5343f6dab0d64a0876d44b36715a4c593579c8c4cb54127ea0d5c1e3618584f67f69bd905242b4cb6d74d2c2504a6e8eae44c76ddc9ed06ce07ac874b2d07fb8e7b05b5d46ff330ad0fd19e9578ae61743096b0e8a3c616186b925aab931566f7139f84663a44e522c3131da455e38f98c2e87871311c70599919252b920b33a1939217411d61da33a1e176d2636902390b7598a8c1c647438b331c168e226b92cc5be27331de0b95064a3b663638592199d1c4c5779087adde261dad7052a55e2b985d0ec24c5393bc26339023a1ecf2db1c2c42ec33f12194890bc663430f598ad24c43c65b6190a0b33a6898887b0d1c4e5e31f27e2c34717d5cc7ec70b2424c498d3539b68f542c7aa72a3c86c3331e2187412db477a8ef0b978d161743ab8a6ccc19daa3ac32d934105490d6a6725a998a91c6bd0ad6ada6324719a1c7a8a11d67aaa48e0a17a91c528ec284313b92d0794d12152b91323b26620aa18c8cd6ac3ade6c56494825494bfc668dc9d6dd620a5b6624b433b5eb6eb13d968a2b54c3bd8a0cb4768ed46b5eb7139f9211297ae6e875f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c316 : Batch (0x2000000000000200000080800009000200000000000000002000000, 0x22004110086100800000220020000000000000) :=
  ⟨verifyGroup 9 7 14 0x858f15e8998dd0b0fa0caa32abf672930a32c85cbc4da9f1ea6b8c51ae952ceda0b376a0476b2ec2166eb0388fab376d7d3e4249992d2842a58ac989bf4678cf5abd464a261af3349492849954219b42c4867996c4eda1526512a6d1664cd4628493899c42184951ac6750d592858ae46aa7e5a79b0bc51e571aa2c4ed828c51db334687118b336498c5c913648ff0a90db399683ad464b137884f096d57a8a3127130b54c875ac5464f0ad5e92dae192950b540a8c648b1408815195c768817598d96871ae24ad77e9461fe5308e049ac4f2350b99e9443fe0a64d8ca6a312a49824dea49706f13c84750acdd60f56294cc98a8bc4f21ea575a9511aa79126a1bc89f2779312d2d5da7ad8ec261cc39af939eace361fb3927b210fd9c876a4de23c4795ac94a8853ac8992384b50829bf42b8b92985714caaf133c498ad1530546af6720b3a8bb42a8b3d463af55acb6267f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c317 : Batch (0x2000000000000200000080800009000200000000000000000000000, 0x22004110086100800000220020000002000000) :=
  ⟨verifyGroup 8 9 14 0x3b476c143545c95e6665a340fb3362996c923c31522424218a6ed3c4164c92cc86eb4f81e2d55be360ab4599abc7888d4f8896a8244a551b14d564bacc6770bd0bd51a3c962f4d742c2e42eaf5462355313218b13543ad92c50b3ccddab912d9db2cc6872222844f854b547721d6b111fe0d2b36ac15d61fc25b3c1675167ad44b56614d1e19f2d3f8b12a50e21c31ac44ab5682112b31d6929fc4aa1e43057a812ab98ca34488955184891ab94f9dc1eb512128d414a6172b508d96a84967f0cb3e8cb0c6172b13565b19469332663d451c665ad75aa1dda0d546a7c3ea2611a2f562795186a987898af9e50bb0cb42cdab252195c2954667828d7259bad3e7710b2369f29889cb4cf18a9f259fc08f62af49642c2a45796851cb6171321a1c16325488b151848a550e2e4ef0d56285455796cce328d4f98de247 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c318 : Batch (0x2000000000000000000080800009000200000000000000000000000, 0x200022004110086100800000220020000000000000) :=
  ⟨verifyGroup 8 9 11 0x21c718e351985ac878ca41c6bd25e4eb6eb12d147292db3110f5b758548968789cfc548f53165a22ab920b8319329b091d3c496bd64a38e7f1b129768ed6b929252f5618262b943bc4789eb21416364c505192ef71d0c35476d64948efc99291879323d6dd628a4a96d98887adbacbd8c30969da8fada4cce12c78b143b6b6d743c4e7e50585152c2d8c48562616c7790ff9ca53610f10f149aa6523d47ab0e5b5b0ed15192bd60a56cc9ab76178cfe3633 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c319 : Batch (0x2000000000000000000080800409020000004000000000000000000, 0x22004110006100200000200020000000000000) :=
  ⟨verifyGroup 8 6 15 0x127592b337161a59618ccb48292d5661255c43ac6333d20a162fd8c91999859cde4a24c27d72a31729704c9556a15d727996d444184ea4cc6778a3c2e5a4b633312121c2c99293d2734d1318accc49cec5691550992e12724ee4afd9b82beb31b3f417ea3cc62a17f314e64b0b9692524a2172d6bd44266e1578276c29316242c9d41abe4b39828a312d51ad44f89d49ac48587eac677391695b66628d61276b985d1e32410a5c653e4dcbac655a27c92892d465aa104e49f0b21683274a192c14708830e19dd1d4319578570285c32582d4c15ea18d91975a7d664644655f7110e20d33471253e8ad28dc2c95f9d44de7a4f65a4e5de0875cabc4955e4ec15c251ca3ccca5aa3398cc449885dd3e2c4b946d2e5a4c42341268da8b5e5b4b049b26a33789a0615ac90852b4b537a4c49ace375f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c320 : Batch (0x2000000000000000000080800409020000000000000000000000000, 0x22004110006100200004200020000000000000) :=
  ⟨verifyGroup 9 7 15 0x15a48a4d1b1924b864aaf31779dc11a3eb5d62529091632d51b1c518b5528829752629456a4e3a10a9310aa158acc4dd424148aa84922b44295ad76391946dfe465729f020a7352a5c1f43eb5d6293638a115189a4cb11621f53782b8413b134987758c6566233471ae4154b2990541ccc5988cbae965351599cb42cdc2818ad1074799cdd3e0910a142e668757851666870e6c9266a54b8a12b452922b149bbc17e7d5885ca0a9752b1c52898975262d4ae304cd8e83ea4d62b30b164931249192631b7f8ad0fab1638cd285729fb89642d5de2844eac53e1f44cd3a4f449d2d62465729f27625b8da5acdae26f3108cda67b4b13798d663a29725052ad573112662d65b1922a5365b31a3899a76af232c926246e7a46eb31d13158937ac87d6bb1c41820d424c9bc4ea4dae1579da8f312373d5663ab32622334b9692d858a5c25318d837843ae5074799a7f3228439a5c0938dc15c2161a5994b98cacc648a9cc49246498c6dfe106973d5729f1724656220c66a5d662c48cae53ec7b89b45a82cf4599d1ec2475ea25a3ae6f5117f119289dd349d90599d44147b4e556b2d8c85acdc4a68f6121211b2d94bd4969459484192d4392347a8c949692da58b0cec5ccb69a2e65c9ff4725299b5ea319c292922296994b11464a56b6d14b1627d96a1251d3794bd4266b13860a4e424e3b2d5ac66e281 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c321 : Batch (0x2000000000000000000080804009020000000000000000000000000, 0x22004110406100200000200020000000000000) :=
  ⟨verifyGroup 8 7 11 0x44d474cc5184f276a35483ea4c3ec4cd75892d4cd9e4cc21c9358d1c236a98ecdc6b9211ae81a888ea058b4161ad41622ea54e625c9897d064a6364dc49c6d038e856a4c8ecc4999252a31d3ed2c4ceb615b3398d05c2bf028d634b968c1266c36293730c585625668e30e6f1b4ce4251d3314796a6633cc32c6f27d049ac4295629596b5c9091d61840a7c2cd271d58aa448552608a92669f61b16a224a18a939b93726e54d467b1b4cdc305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c322 : Batch (0x2000000000000000000080840009020000000000000000000000000, 0x22004114406100200000200020000000000000) :=
  ⟨verifyGroup 9 8 14 0x4b4acce42e71d173aba0e4a2c32917e2fdc255c3163a8164c96835328ab98af2fea64945664b059c8a2ac4adb0e5b471391925057ea392864db44384ea4c438dea3a889da08a0a767b251410d754bfd261dc588b36ba4ea22e464ab44990559ac6df2da58acd4457e0ab1105588af282a964c651d9bc4c0b6ca573a3c658620d9e187530a924b534ece4a0851aa68f292273764c0c47451ea319bd9470326cea358a1e9651c3fc5095ac951a1c2ba4ca3833b159337198cf0496830b589c2a115e18f257080af4ad86732523e4e52a4e5431958c1457857b164a23a40b166e15f51059e974751cb5fec93791f0e624c9f568c50be9d54b252f3b12627c4fa842a34550c660a08cd155f05678a38a3d16322760a97232bf619452733d22abf057cde7305708898893bc24d42a94ecf42269d82c649b94b142974e8971423ba4caf40b159333 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c323 : Batch (0x2000000000000000000080800009020000000000000000000000000, 0x22004154406100200000200020000000000000) :=
  ⟨verifyGroup 9 8 15 0x51413952d4e2b3113e0a94995f3982c6c829199093949c4c26e2c676734985ac148c952b12124388a95a9537b25461515ee6f21046c14c615a6f27b371630551d4c4de32058c66f66f51ced3ee31922a6c313d4ab258a0975992ac30b54ab262a0a33aad496a94232976695312d99a0d6ac32324b64a8ab26222bc5053d8eb14182932a52a12a6f05855e8d33672a135e32b11339e84dd27538e83bdbc54927531539bcce72c30c3508931264e53ec3106af928a18c8772d49ca3a57a043e89340919081a8ce47fa3b213baa58ac9828a98586373da3c548484fc9457b163a2be2ac923e52d5b928a2a844f92ead13e27d2eb3668a291da5d7c40d6c40d2e4f6769982cd26971262f23a43e6e975762c643266e4de3a13ab126e2c48ea1998adccc99abc9badeb38c864cdc50849d4e6f3914213932cf52a182932054b1b928af27457a0409d4999d2e224930ee8137acd8b0570bac24d7e0a59dcb44b676c504bcf5265791918b3d8ec259215366c549b8a0c755abf0972be123163ac9094d5e4a42c56e8b3313eb366c65c2ef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c324 : Batch (0x2000000000000000000080800209004020000000000000000000000, 0x22004110006120200000200020000000000000) :=
  ⟨verifyGroup 8 7 15 0x11d0ee4b89bc74df051051e46f78a945681dd324ac14f212a792054b5a915474f11e223a6734c14de464408cc4667a227198e95d2e9315a3c4f22127d25af14152e2e4454fb1d125b18af858ca225c9689ac826a06db418ec14b184bcb60af137af42254a2642bd02978e825a5c8c89d0a0cdd2e4ea045066e9982c74ded50993385ab0647478a5048c14f22948f373b86704b96896d44318933b8ce6e0b998a6e6699c9698e8f63139908f198d4d2ec306fb78acd9d4b8f8a5879158431e34bc195cb38f1a5c7d1e2a31d1253cbc5053b92513da2cdcb1945a58a2d7e6f1d27252d2996bc458e8a1e495a9c544dd151133d9c858eb256697378ec1526e7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c325 : Batch (0x2000000000000000000080800209000020000000000000000000000, 0x22004110006124200000200020000000000000) :=
  ⟨verifyGroup 9 8 13 0x12a6f0f13fac478a329f03fa55422950616b19063a9cc44acb4546321747aa42a5a0dc427aef96d1d3ed50ee5281e65a173675449d8b98fd8e32b14b94d12e8ed442864a6a9c2a5042bb63235d422d71982ac4de0a3c55de12d4bc4632d520a8cbb41be4a4fca182a32e14fb343b53e27c27a9d37ac44a89d4084ec953ed5829117789ba7411da2a760ae710527e3ad58c8476969313ed524a13e4cc75aae728211e20d729f9e81055a938992ab51378e8932ce9f3b64a2369512252e8e9f13a4aa4e7b0570b04a5a760969aa9fa3c44a0a6e8d941a9c556a4a40df6325663151064991527628d3ba3cc53f2d788c2d1c4aa4c24e3a1072588d2d4125227daa0c6d1d3f318abc42554b4ec474de244488acef6f2b8a58ae3ee770af4254c60754a98c98a069d4b91b1224192f631228d91c4192e0439cd4c82cdec625ca9a6f6331d44ee28e33cc51d049d1e6e11f171b12651c789269717ae7b3d4c47cb58a91116a4dc66d1c67151cf1d9883bb349badf0592d8dc247c5162216d70c7466c7e7e20a939bd8e32c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c326 : Batch (0x2000000000000000000080800209000000200000000000000000000, 0x22004110006120220000200020000000000000) :=
  ⟨verifyGroup 9 7 15 0xa989ca328392a5a9f1250a3117388f1ae529310ee40a62b94fbb48895ae711d56b856a142e10ea3f837b8c5a8ecfa38c3ead51e9f0ed73890c15ea8110535d1ea958b344b52a0939b92531892bc4b2ef17248a55c2c513b829421199fc1455d5385c556a18c41a7c50ac4465064a894bb4a943ad5ae08d24c3b84670277348792f9bd2ab511913f92cf489c760aa96289d0f19691d1c73149428f1596dc4b224af111585b8e429f25a4248ac8490b867a1e28f35c858f152c7e4a13c2a73773a16571c21a5ce6324c35cfe08b4741a7e62951da3b4aaa956b242558a2553f8f8275c2b902f94ac91652ac5b98c51727312e21915038a3d6ac94a97c4b4f55c8c92e43c592a9629deb61eaa12947aae4669ea5c89121c9762aa474a8e414b920ac548896a95929529b0c9294b107250ca3c511d5885d1c37d4cb33177810eb74728eef28f057491511177a7c4c62a131a3e141fc3fd1d3eef96bc49681232585bb672e75c898c5477c2496a3e38e4a1e43a87923e4484a2a5998b2442572212b941b9c8a9593a451ec73196bc55a2b53908d3896d2c96d2732548c144c498dbc1c4f363262ad8a88d2cf852cf794c443a72ad96bc4195e207f71c5421cf296bc4be1e417cf27f0f12f834a3490a6353299bd2a21c2349122b3d3792d139a990d0e4704c6ae6f3c8f143896214a211c9d905262f1a99bc8653070ca63a22a87115c49fe6f4697ce24954d1e270d042992a438f10af37198138cc244e254d2a2b37ddca984d849e3293bb258abd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c327 : Batch (0x2000000000000000000080800209002000000000000000000000000, 0x22004110006120220200200020000000000000) :=
  ⟨verifyGroup 9 8 12 0xaf13357a0c57a7c3b937a3aa411b829dd52242a91ea5fad852c8482aa4578a97aa0506485150b53cabe15b5ad36332d2668d84192e1dd27399bc152a26f0512d5aa7c49d7c5a93382c2c999375889525a9f5ac651ee91aa10252ad67251c2056315115969151e24b62b0b2a68e831aa914b86303d65b334b9dc42c9e1ab3125b0b2c6242f12cdce8e1e25999a0d3eb91374b91e2949ca7f1f13f8fa5417b3ba5d4a4cc48a1c9557e2cc63243252e5f097649dc17d2ebd04e3b8970e7cbb24be93ad8a92725ca3c7889ca3d4a20a875488f0be4aa4d5ee70295932db19454b6b60a129463730c98f8b998d8c425935ba389ca52af0e230aa44e64224e6367a9a5ca6c516a2d57a414ee12ab10e24152a20ac962a364cc830ba5ed8c9d1b86321aa50e091a0a945aa0c488735aa551e0c73f0ec263533191c23896ad473ad8f1858748a1ad93e7e1578ce6e66834f8a51aaa991599ae418c78a3ae95286698ca15885ac5442d0651d3f2d5ca042129f6a88ab24835a89992d4ec15624cc84a2a14e7a62cb54a9520a11c41a8e6399aa52ee3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c328 : Batch (0x2000000000000000000080800209000000000000000000000000000, 0x22004110006122220200200020000000000000) :=
  ⟨verifyGroup 9 9 14 0x259fc770bd17a952189d2f5c66f1da172eda987888d4ab24b92161da660ec82c2ea6b1379cc2d69625b734a8a591d929050a3c150327c94fa42d2ab564874b8c84854d1d1571b242a892c2d3f71c157a8301315a674786b9ce4318a1f55a35cbd1c2c54a8cc74925a592dc89254488d8cee70b0fa3382b466c54bbbcbe09d568ab9f58a3153f2d737338c50f10676fa59bdae5f18219cf162a3e26324779aebd0f164882b9d52272754a86517c496a62428d125d3e26de3c6ee1ff05b990913b0525af1cb9bc2467244a5d7ac52981049e951744a8952182d4df474084f1422f08ce06424cca1179841c33351e42434fb544089f2b5ce12177a84245024653eb96a8d511a8c8ed4fae42551ead70b041c49328299a9a20a25a4e97191e29f1daa96b8f142443893278d550a7c3c40c2ed27dcc31c7e4aa956b2451e5a4464a28f2d7491f1cf2525ae956890a5af11dab1b9d7244496a8e415270b6baf506af (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c329 : Batch (0x2000000000000000000082800009000000200000000002000000000, 0x22004110206120200000200020000000000000) :=
  ⟨verifyGroup 9 7 13 0x8eb14cd06f62ab7211723252527f2920b3915a5cdc4b220a7918664cb5e21733176b1c7189729906106731066f18a870e7544e93c57253074a3d6a3bc8f56862b8573712c8e300547084c1f3ea5d72531928390a7c38d6a48476cb57e38c778325432d76afe4a19aaf0cd8aafdd23b4bf1513eb347eb0d728112e3c88e1292ca5c78cb4be21ce21e414d2e7d1c619432a5ca68704f0b27943852c752e5f1ce9488cd2dda7489f1631a54b392423a66225b4ba2d1de2835c8e31c687139a191db1870d044391eb63a54528ab6d0c3a63b6310f5b4b97c7194b0e8b1d1454d5bb78f13a6c74d16356dd23c66375228b92623b476bc68b1f18a0d5a0aac794a105bbbb487391d31d172262877483727d0a3c4b923a2385619ba4b39b0ea1d4f20d2b9408b93a4622e45cbc42db398eba586970ed928ed898ed5c899d049d9294c6a73974b9c7e8f18c838bf42db4196bc5720716496fa0bf49d9619984944cbb8ce5af162889ac3332763ac75d34b478f11d278d1c3a97c138bb89cea274a1a3c4794cfe23ca18e506e70f21731f418b0d4c1a4989c51e3fd0c708e11fb2547a0c7220c3aa744197c1e51a19502972995c30ca6244efc88575a898bc47e8817894cef70a4d7ebd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c330 : Batch (0x2000000000000000000082800009000000200000000000000200000, 0x22004110206120200000200020002000000000) :=
  ⟨verifyGroup 9 8 13 0x4cd2517a1bc99b8496d85920e19297a46687394555a15e22a9729a7c96b1c2a739929252734d8caf4bf5cbb452e829482fa3ca0a442fcbe390be8f8395f83715dcf895695b1674fd84618debf24a5897e47423f63a289dd2ec254e4b395eb9d723072d126bf27225a972fe82bd0b08bda5a451e94894a4682c962bf49d889528ed25a618de3242992b6349cc57e3b48a8b1af65b315687e89f11eb196b1c3f686c322a12db0d16764569a2434312d9cd84c2cc54abd5c89f2729089f8ab841850e3c9634b810ce3630e339499051872d25a829968ebd0779c890ce60a1bc4a9e62a27c8989aa528ec396b258af1083505e28fa52141b6cce0a162e748490a52812423c662958a9790a52e4b6b1672bd121a08b6972bd30e72818e94120a8ececa8905a0ccc40ca71244d1f17abaca499c14b089598c5427d064ec90cc6ce20452e72bdb6c749995b8a82e672bd0c59cc4e3b572c28fa523349dbc62a2a333828b915398a7c66a063b710189f2fcb1037a3d62cf1397e9198eaf427c529cc5f298915fb0e9ae9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c331 : Batch (0x2000000000000000000082800009000000200000000000000000000, 0x22004110206120200000200020002000200000) :=
  ⟨verifyGroup 8 8 12 0x5f94796af4316721bcbd2fe2a1335e99b478cb84a9a728a89cc74b6cce0ae914a0cc57a5850d058a14ac925220e3e27ec250ae45297a4a592c596847672bd30c4787721d7a61b160a11ec90a0aa5926f0433a92d254a6c35fbf4173398e9399285eba60a1723245ea0ede496c3398c8b52f42bd92bf17a28ebd418bd22a1cec7314fae65aed0649351e2bc57a3c5f88161d1c15d7a70ab46188f57b246610ebd30c52eee0bd2bd0ec68f0975e8c35fd1c0de8f969c69f1155f84b9dc579bd8ac9218c514ab921c315726f0bda596130d7f4717a314de0d262cb52e9f17e1e4968e1a59a4771526f62b24a633c2e4ee0865ca1ca627c5c9c6872392922b311fa9d2ae2e6c72d2baf42952d98b2506f1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c332 : Batch (0x2000000000000000000082800009000000002000000000000000000, 0x22004110206120200200200020000000000000) :=
  ⟨verifyGroup 9 9 15 0x1fa6f0fd92c14418d715ac93988318a314ba9537abc5a87f12a6907f4a9bd5a1942c9bd5ebf106719861fab16387909112a5f428ed51cfee10fd3692a3fab42a986b55f8fd0c1588bd41c144a8d715ac9398d718a9537abc3784a9fdc21db311226f569310ad2b9a56a4946f57afea6174710d21dac710a48afcde07140afcbe31cbf3fac461ad4769de13b7e9de719282fe771d095828bf8accdd2afb48d43b592418ed11d739dae915ac904aa04972faf55e0b52b84f99a0d862541f505589fad7638224bebd0de2a6a5b5dc2b11ae5fc92d4c98a4b63708769e295378af098a56b2494bda5b84bead078b0d0624b6315e6f56ad57e61038a750607162a5d8677153338532557e2fc57ab4338de298eec505295a619884fa558b1512d899412b32d2b721b692d384579c6c30578828256d2d7e13f4b054b1e96c915abf6bc9494864ce5419288119c529bc6393b0df2557d4c6a3bb15fa494304ce8f098b26c627c4faf492858b26eec7a5b5c1fd8e07d379153fac437abed218ed724aaf07f2bab4c225b1946afdda272bd059546724767613d8a20c4199d7aaf15e20d7abf16a628b15f9294cc98a864c543338679996506c3748ac38d7a35c6ba04112817695ac923a08ea66e9a5a0dae0f11bc64e956af44785a97a8f438750ea2248abd0e27486d23c454088977a34bec557987052af499c4d8a97618a56381e28f13af492a44175021b46be9c252c5a1b84e22f4314da25a8d30a05125f0e95ea5a9292524abda5a0c789da0ef64a5c7f40870bf58ea1070c6cb22a7452825055b8a870d8c2aa32efa296490921a28789b6834b5eab43b63a3a51d5e925474ed15e4c4b2e177ad57e4b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c333 : Batch (0x2000000000000000000082800009000000000000000000000000000, 0x22004110206120200202200020000000000000) :=
  ⟨verifyGroup 8 7 14 0x9caf458b1c629255f89c9334e496c58293917f4728a294b10294fb6d4ba06a22c2979cae427d2e13e9725b165a18b1d464584a9236b0a9673057492d09d47afc8a915948a51729f9f88acc52da3a5c29458ca42756252cfc9f91598a5b474b8eca38b92a57e1632909fabcfc98d1d2e2b11e59c285034300f94d7240d1d2e7309d204ae052db6af130ae2f84c57a8f285d227d733f2720b562a15034325a1d4be1725f25a2fafd7a4fd1d2e4b17227f215792d4cc5c9c62b548e9324a2a4213eb1c5663472c85296b472a4989d29f42a0de2c3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c334 : Batch (0x2000000000000000000280800009000000000000000002000000000, 0x22006110206120200000200020000000000000) :=
  ⟨verifyGroup 7 7 11 0x15f56afd8a0afca4bd568f59bafe8671a4c908bfb68e19282958a930a682a3d7a25b37050443accdd8b054f85ca7c82a3c4785aa048296a9f6283b99a14e2a9f50cdc05750a3c8ea4d02bf7a850a4c142f59ba7c2b7054866e5642bce6bfa18564666713712743199debe8d0b550d3e1023babe6e2945296a9f23817d26af5fb15d205ca74a55e8a50ce64a85028f14a0a197dd2af16aa140a4dcec3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c335 : Batch (0x2000000000000000000280800009000000000000000000000000000, 0x22006110206120200000200020002000000000) :=
  ⟨verifyGroup 9 8 14 0xe7678ad15a28239ce78f58d8d7e71a4c2f93e13e9b8cc40b9d1e3a457857ba49bbd52a23d3f4339850d6a38d629b84a886c573a3c2bc0dec751a1afd262e4f522a0c6478ce0ae90b149871548a935dea2f4a978afc4995e5482a526c5828a8cdca1adf1d137478a55c8b92ece5d2e729b0c9698613d60b864a52c82b0d6a0ad92a4d7e19f4b2bf3720a24c6711e4761ad45e8a911e2bd267161afdd213e730fe9376877186472be2b467a5456a4ea233c49b0e4a3309f338c36b86191ce641457a5526b503bc154b4889f13ec323882862b864a911c2af199e4478ad49afde2b302bead5fb1439d9f4338d261eab10b5588b916af54fd7c274e647172e720a2fc4fae5e235c4aafdeae114a21d7e21c9f13ea50e799abcc62bc214103412fa756a2555ee713a0f129d4d5ebf49b158648430c4ab05c3250634f89ecb457e3b3723ba44a87335d82678c11632511d9d982f5709bc49824c466b8ccfe27c31d2c318cf15e77a7cce51cd73f8cc618fe1314eb847f4f91cf21154ab845c9c2bd33cdef109f39817a714ab5c4f99c6609f386968f0957685ed1d3e7f238ed0dc6aae476b3c66aa6334bd9ebbc7a85ed1ebe24c33de27d9b857d1ca3cec660cf92bc48ebb45cbd696e137ad415c78b851e23c47bd46b8b1398b1162f54a9fcde09d9295c2bab415ec362ba44c5c212a1fd5ae192bd4578ad2bdc2ef49afd663b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c336 : Batch (0x2000000000000000000080800009000000000000000000000000000, 0x22206110206120200000200020000000000000) :=
  ⟨verifyGroup 8 8 13 0xdead1eabf17e4c55b8483f592ad1eabfb89646b86ba957224af11932d5fa049988ede4788f162dfeae30f4b50c9e896bc667570fdbfd4eda326c213d998c596b26b6bd23a47706127254247e9af2d9e92d2ae8edfc98a5a1cf2d1fa76c76e2591579683d58f6d8ea06a2b30c789a6e4b8ed0ed5eab476ad57e2f74b1725f98755d7ae70cf2c87aab666173513d45291d5fdc50218b57125a5945ab97fa9db464d857b131ea8e88aaf4b8adb1dabd0d4651c0df4b92bf425dfa73c647aa8e51c769cf1d708e78c91c33c73af43d4f2930e9b199c739ce624654724cb199c2af3d5c9ce3b4359c0c518a3569de33421a7c8c91302953e3196db51978a8d7a51cef0a35696925a1bd73635ebc66ee3 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node374 : ClosedState 218 (0x2000000000000000000080800009000000000000000000000000000, 0x22004110006100000000000000000000000000) :=
  (branch 53 (branch 153 (branch 156 c292.sound (branch 177 c293.sound (branch 184 c294.sound c295.sound))) (branch 157 (branch 142 c296.sound (branch 143 c297.sound (branch 146 c298.sound c299.sound))) (branch 161 c300.sound (branch 165 (branch 129 c301.sound (branch 137 c302.sound c303.sound)) (branch 159 c304.sound c305.sound))))) (branch 69 (branch 115 c306.sound (branch 95 c307.sound (branch 120 c308.sound (branch 130 c309.sound (branch 140 c310.sound c311.sound))))) (branch 93 (branch 115 c312.sound (branch 95 c313.sound (branch 65 (branch 165 c314.sound c315.sound) (branch 165 (branch 25 c316.sound c317.sound) c318.sound)))) (branch 101 (branch 118 (branch 74 c319.sound c320.sound) (branch 122 c321.sound (branch 126 c322.sound c323.sound))) (branch 117 (branch 89 (branch 98 c324.sound c325.sound) (branch 81 c326.sound (branch 97 c327.sound c328.sound))) (branch 133 (branch 81 (branch 37 c329.sound (branch 21 c330.sound c331.sound)) (branch 73 c332.sound c333.sound)) (branch 141 (branch 37 c334.sound c335.sound) c336.sound)))))))

set_option maxHeartbeats 1200000 in
private def c337 : Batch (0x20000000000000000000a0000009000a00000000000000000000000, 0x22004910006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x4b478a3c8e8b08ca8f76cfc4188176b04506a646531233051522858a15a82d8616f10a1708285c28b4cbd67e42462ac23266232464b160af111e54aa632506fd4487e9ea11ef50a120dae3e8e4425de7e995da23c93893dc6b78313f23b4b3e8c71aa63cfc7e9eb4b458f50edadcfc458f53f683710f17a9db1d4792c23dea3d63a77cedc2991326b8ed1daf52e82b2b8cfc56cecaa8b06acd5ea16d521d48b56a3dc2b1599bc769194140ad6ad865a4960af109925426ab5aa2b423d7121aa5c2f59f8ad1522a64b0524a50e4e2a486fd44899132162d54abd5828716a7e982166f516a7abc60a2bc146c582bc4bfbf5924241fec263bf463982079a0a641f55b5105d5885756ca417562c759bd4968c50ad45bd45763ab0c2e7e28cad4494154462c14566962c32da89411627f0433bcfeb6f559bc5c2142f12327884acc6167acfc2c502c11c20f59fd7d4b297571187d212ad086b11ea3d436a8484ab5c2571fa3f458c15c2d732acdda93 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c338 : Batch (0x20000000000002000000a0004009000200000000000000000000000, 0x22004910006100800000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x51b84a1ca45b642a1cd496a522aeb0cb6769aa3493951968d52a224b5196b85660c7236a32705e6bf61a8cb597050c56a9595485c90e45cb54a4eef61532d1164ecdeef13b458b149acdc24ec9085e6bf25a8cb512f11259f9294ede212a3b55271177a8c965a24b3f2a32711a5467a546da0fae15b41c5c37519e59a0c166566dea9709b6c32d2a92510eabc9c52849a95665452b2d3cad46184cca5da08da0b0c2358627aabca5db912e8b31674170820d1659e4ea2384949c36167870adc254eac319e4b5c2b11c26a81d542cf61a0cb68b6d865a9aa36324d4a08d5a193db0c9c11b41509412b35bba830682e1b0cb60a0e15067f212872931e384b115b70a4d6612ad57582de3f4115b3fc1b55b6d70d870a12a59e4ea32d78dc49992132ea95a8cf26626b19ce870aa63ead16ac508f214d24148fbc5323b492b554a16b771fa90dbd9e2777511947c9526b3b684b5fecb26aeb1e260a2c141bacb56a276e11416aa9424a6f70a4de2b3b3856adc2bea916aa55cb0c2a52194870acde293a1c74a893503e5ca55d65bc3fe83511662255e6258b2d50862a1c47ab256dde23d666f0b9378ff3f8b94389fcb4eb4791d6af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c339 : Batch (0x20000000000002000000a0000009000200000000000000000000000, 0x22004914006100800000000000000000000000) :=
  ⟨verifyGroup 9 8 16 0x1191676137bb44659214abd568bd59841a856efd11e529da3b5422dc3c57a7695d5b0b2322b966284b347828612ed94bcc96896ade5b6321dcb316c278969bc869347c15d6232c9233052c24665aff768494fa6f32496985b398e9eddc588895285198e6f50acc448a94989dc651a232a32a592cf7eb2c9da527e8fd08970bc65a3b43858e384509da122ad045db6ee5770a95e2fd10212cfd7882c52681162f14a8b112d3c50ea51e2546a73914a618831065549814afd9ca0c2c54af132a545b8eb9ca86c30592894bfc7fbf476ad47582965ae125afd7fc167a0afa4dc24b6c217ae19ebfc78a24508f11dafd49acc56870c2ddec10ed85a0aeb8cb5cb88a8aeea57e849e4a8742c768ed11170aa67aff5a81dcff96bb49995b96bf4a093930c5f54ae10b0b854aed7ec95e25bced1e25849abaddb0b1e64b4a1cd5db0919e162b3af837ac441b3ee2fd2522537196847b3e7a2538bad8c11dacfb3bfe32b91fa8f8fd1d620de305037a0e0a7fb38fd1e6471e27ea0eb65dc96927a9977a0d9c9c9058590530ea325bc8fd1de4b5fb531fa4b4eb82b54c728a0a88b49f2da98690829bc2a1bc8b1694ca8925ada7e5da0bc6da0a5859faf1139998d4bc65b051059997596d6c1e30599a4343052d45fa5a84e65b0b272fd7883c683331fb2d82db70a1e2fd0a57e96a2832d06f28a832b275a3e5b0b12d42d4afd78db55a3f4968e17f89529612272a090ea57eb241465a385feb5096bfc59b55fa10ec90b8d4e72d575c167a27b2d2b685bc44465a2232d4791159bcc4968209540b5566fd1e22ce121533d82bae32c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c340 : Batch (0x20000000000800000000a0000009000200000000000000800000000, 0x200022004910006100800000000000000000000000) :=
  ⟨verifyGroup 9 7 12 0x2a3450bd71d047882c64af15ccfc27b319088b071c467a43968f10d6478e31db5b41aa666232465da4b5e2d708cb5dda8305c552435c8a12a58a8f06ab865a295e2719536ba2e7eff1d67993f254a9d85da0eb46a8c799daa18c8991dea10ee1c73f4588377a947189532ea6eb64c24708b12651e3cc2e54a7751846b548ea2499935172ed9fbac385423846dae93f8ebc44c850a3dc23543550e2856f3f4493f0cb3ead54b2d548619462c51a7896ab91fecb162788995aa852a16b4156cd51aa12d8ea3dc210a4b5288f58cfc25aa54484cad5db530a55abcd66f510e0915192d19761598cb549bc20d461acabb15523552a8775822341b6cb425454c767f257889e862cf67f2d021dc6a962ccdfe09fcb71a8912dbab14419d62347f13542a0ee2a111ecb11e16d96950d5b08a508f2964b839f9875852714b25a9acdeb05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c341 : Batch (0x20000000000800000000a0000009000200000020000000000000000, 0x200022004910006100800000000000000800000000) :=
  ⟨verifyGroup 8 7 11 0x145064cb58b530d5b0bac326a66b8d55cbb499919153b0a32d776816b2d88cf4a893d88ccdc2ff172506a62a6b9226b6112c5648a1ab6898cbf428353708ff1662cea2e1bf9291667fc8459c74a0953129a9cf53fc68ed2b63b427aa4df330d4cf6af53bfcb56a5042a4d51875112b41bfccc2252a59d0c28771468d51b45b9aa89549673f8cbd49688f7e8a1384ff8c899384651db5313f96bfe7a4cc99badc65048f25ad526a38e66abbac56e664cdc27ebfd8a23ca8b144d50a3aefea10a543884bb44d6c2c350a54528e149acdeb05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c342 : Batch (0x20000000000800000000a0000009000200000000080000000000000, 0x200022004910006100800000020000000800000000) :=
  ⟨verifyGroup 9 7 12 0x15796b144ce7a9f894a854aed25a25b619992d2e67ef125e24d123ac4fd16f307752a32ed508c512f49bbc17ac5586a63be5eeb64c244ce8a49499c6682c78a2c9ca0bcc3b88d47a4e5a50477d6c409dc7fb2449a82505ae4bd410b996ccceef1528b954d4125f1925af159bf41274170aa62249091232d4ab5133a2836bb46aa267f190585c351998adcb51d9fbc5520b996b8417294d05c2b50495e28f11e2254a499df161424492677adcfc24aa54483bad5db5359bd44787a889599dd4a166c512f9ea846614162d6c7a98a991160fa873b88b28d66a512f6ba84961132d16259cbc162f559a8c458893b892bc566a51ae4f566a1a983bd444fe5a6aacc758f1598f11e27ed6c4c952eb47b142c5e21e2b728c62a957ae325e49471cbd27a08a9bf4769d6bd9eb5c522f440ad46292747acc5b88b97a849781fcd35b71a941428f6292f6ba4c9e87ad04142e3a8cf4fe544294a1a8cf44f65b4162d4c761c6eb0a2db5033328227aeb978b10eb166b1a8cf42c54b4196d4d9705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c343 : Batch (0x20000000000800000000a0000009000200000000000000000000000, 0x200022004910006100800000020080000800000000) :=
  ⟨verifyGroup 9 8 15 0x25b3d08f24e833306796895284c578856b84e32a62b44799eb6d77f83865a8ead4b8a55eb3f0932bd1e1c2ff1db05469051ded71868f50b045089510ed57a92f0ed33a4c35cd68782bac54ca9b854216b532b6e17a8a992f162657693f13d65d4dc26782acc3f8a12822a6a170cfc516a699b051e3d43d67e3f65f5b13f47dec3f8fc7aa861419fa3c27eaf3bb06f65779895044bc5aea3132023529ddc61e3436b9fd860fe950eb2aa84709e23b42d5c24ae2c5747acc15ae15a878c16ce0408bd5ec915a28502e1145938c9998dc3fdc275878cfcc1bd95d1ec51661c3533f4f3338b30cc15f53218709fa25613531eb330f8e14cc666747bbc3b54228623e66f17e8545e28f050bb4314cef147cfdfe166f10eb938a1254758b17887c588be7e8f82b5d2628c44c14828ad264d62b456a251ec515a2d54ad70e3788cb7e89328e320fd5e88f48abca562a0478896a26223c4d77e83551ef17a8788d6891fad71e27a9fa3c71ac50fd64a14788c5495fa3160a59c88568e31121f469ac1fb11449de321da78b5c1e3756bcfd533f4568ad3ad1e2b48fbfbd49a11ec51ea35dfeb527e629fa11ec5828569ddeaf114aa496986162cb7a86a964c30b244e3461dfe321dacb0ff71a9471aa59215b610f55846227f2558a946a864d44868978892bc458c644fddaff196f55aa550e5b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c344 : Batch (0x20020000000000000000a0000009000200000020000000000000000, 0x80200022004910006100800000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x2b47ad44b0961a88f5bd8b6971b0d16df3328a4b498d76e23f6822cca127ea9239270f521eef3317799d05c21d74119e3c67eff3d56b5b076dee7e20b77a1878cfc78acf43ae876d0c67a663f452bb686b9a8c2cad89ad460a56ccf7e8a901baa666236828914244b1de24d44d51a3edc44a49fcb6e22966aa915b99935295720ee2943f415c542957ab0c70859c85ea1c6ff18afd6483858aff3f43f49e3b4a0ade2e541adbf6ce15263dbdfea122222331b796d4953f13fbfd05eab59694124b392df2d2724c58a4fdaeff1414a45b924ee50496a24a0b863ef5789270a0b1477528a514a774a8fc6292d7acfc52878c95c62835b12d7acfd8a8725a8492d59b3e0b53 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c345 : Batch (0x20000000000000000000a0000009000200000020000000000000000, 0x2000000080200022004910006100800000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xb942c4e64afd13f92859d1652f527e3b6b62e52915b1d8589cc9449672897e899564a295d9fc9430e872923b337adf4385fe1c3250b370c8470c75ea284779fa3ff0a3ac99bf47ebfe7ac52a63ae12e3648a9c745cc2c314add4e4afd2da948b69fb252529fc86fe4cca9db5438ebd5e34114a0ff52b847e9d62f0d57e9fe89629097187fbb45b6a64f4c52e2b9adbf44fc4a6eb3d3e89fab2a9e2c13d275bbfbd5423b49f8eda9bfc514a9cff1654e7a25265ad8e19285bb0eaef55a8a98c556d6c9faa6ff153c28369bc5ccc55b0b2aea287fdb67e7593f052de68333adbd5e32d054e5aff9e9393ac9f96e75c95c65055327e99db4788f1c1c94296661e34115199a7f2db6e149993325b6d0c3a9c95e275b8c2cdaa355d654ca0ccdff3d628c349461a3c25aa98fa245298e54552c525a0ce50c8e1b619252a32da9861a56820b7a0c9cbacb6e2a11164fcfa54ca9d0449cfe4a24e93a1acdeb0513978875bc42e5e2871fac3c590915996892bd50bb7db44c4789197fcb478ce6ba3d44b616f1ac85b65af1199b6c754104b5e2b985d66ee05ccb616f111f96bd6af8b08ecc5e24d5193b6123c4a8c65eb7b9f8abbf4586eef511f7e884ca5eac31fa8c8bbc752928a5df1f3178c2e861ff3924a3f42851eef42b247a8709fac51fa3f5fea11777aad67a18aa2c2450bf49fbb6172d1da9483564af5bd82b57b2d0ed52ae44b662c585bc6a787 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c346 : Batch (0x20000080000000000000a0000009000200000000080000000000000, 0x80200022004910006100800000020000000000000000) :=
  ⟨verifyGroup 9 8 15 0x105b08ed60e5b4527341105c5acc788f362e13311fa82823e8254cb5051d70bc5896bc4a2bac3ad97051665b6f6fd97d5c11f05bbb2e20ac518a38ed24bea24d43d5e32dacdbeda4e485cc40b9b0cb5e22950b1ea858a60b7150485d644e485cc44e65a9891f1ff2db0dc6ba3d485bc442e5a3163b05acdbc3b61642d8a11e9ecb5eb57c588ed443b6330b1db0910947b14a890979b8ef73f16d78859bc6ce3c47ac7e825c5851e23c5c67adb67e3c47a8f5508fd5e8b34fe0a2732d4c5e36f1057e896c95ea4c5e367ac871da4789c76d0ff216f19892d3f67a097ace0afd1ea64cbee15fb2d11d4c6ea2169fe5672f1b6dbea2028cfaf59691c31cb570818cb4ed7eacc3c4f5b6cfc8ccc6af3b098bacbbbf59242c62c245298afd11e33ca8bb5eab51fe14aed849610edb0ddc4f6a2b37e876d745289eca59e4f55176dc5eaa1968586a32d076a965a16f2d77c2c3b64a12db0ce6ee49566fd1296abd5e212dbabd496d8416fcabad619f824512eb1423f57aa5a08c51526b98afd9cc949c8e3978b7b15393f64a5c4b8e4475e5c2a6eefd1ae7185eb151f5196cf60b53 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c347 : Batch (0x20000000000000000000a0000009000200000000080000000000000, 0x8000080200022004910006100800000020000000000000000) :=
  ⟨verifyGroup 8 7 12 0x8f29566f5135848cb315fac90a965852a258a50476d4476bfc3ce82112995993f1da9fd4c7faa33b54bd56a3d4811fa7a9fc2e9021525319e6b3f8f51ea3d6a6eb51a34578f51ea54e4f413fa247f8c5849fa1d6550b1a0846d86e2b97aa3d432d0a5548bacb58a25b616b827f2d62d748ed461623c5bcfe15b4147cb44384edae7f298d728caf3ba945fd259d88f0a53fa26deb37e8a525a9f9251674144b544b6764ec51cce8247425b61b7d755b9fb85eaf11ea4b531c58c53b447bfc468c72cd462cceef5ad9672663d47adfc7adc67f5ba093f16f9f87ea67419dd843ccf5518a0bd56a1ea2450e4251f4144d6e8a3f4f5112b30f544862952c948a1c678b133d021fabd3b55a3b4f53fd528f1da3d6b611e48b2d9e2f411d7adbe768f59a8ea319 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c348 : Batch (0x20000000000000000000a0000009000200000000000000000000000, 0x80200022004910006100800000020080000000000000) :=
  ⟨verifyGroup 9 8 15 0xe32864267f6d1fb6709eb16127ed647e93fa28fda1d843f64a3f44393d47b1458bbd0a3f677530f388879a53277aad49f862ceea23b462c249dbf6b218afd1511fb7162cf47f95252cc43f54a5492c28e623f67a99a993b09fb16124edfb590c57e8a3212e3988ef9ed4f5e1511c7537f8f384a94445fea90ff54a3c79a8c8e1db0b1da18ae188bfc566ee545679d8aecf470c94a0875cf71b61a9bd56a3fc779e64f5db091aebb9533cd66fd28223eb260c9ac26de2b37f2b3679d975141646eb3d0e19ed84505c2758b367dfea6f550cb4b78fd3d6863f47694235f073f2163b6cf43ae81eb09bdcfcb68ed16b3d1da7191d7adb6df3b2d23b47eb1424d1ef5b3d0ea31913d96843cb5c650c4f59f531fed77684f6a36f50c28492cf6a6cb142c57e8e330624c92e2edf3f27a439257184793f4b50f2562d4dd6545092b367282ac8b6a3f062a3252c32d426de49ef73f25a2a32db085fdc32d49e4b5327a9a8cb2a62c5669393d0deb05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c349 : Batch (0x20000000000000000000a0002209000000000000000000000000000, 0x22004910006100200000000000000000000000) :=
  ⟨verifyGroup 8 7 11 0x296c9232b91192ae20ca0d6d132d62bc45c845b15e2b71197699a3c57a297192324e4a2d6c5e8bdb6d2e5af162a8c5064e28cf19f84fddad72f473b35731116e15a5796ec9769312c24de3211b199ab5435632ed5c92f27e4acb459846b566a3565e2b4b30b39eade6f1913745896a5e8b578b7106ad254194de1bd06bd51b258b090b8cd49ad0446d16322e45a97206b40ac424cde54ad542a31513f8b122458ca52e5aacd9a0d54d69719142b713a1ab2d50876a4d6ab3609292dc579032d28a56e8209340a356f19094d05665bad58af5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c350 : Batch (0x20000000000000000000a2002009000000000000000000000000000, 0x22004910206100200000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x971521e2a9478b113fada3af1718b147458c2432552fd6ba4c2c65a2c63a50c5ccfe122b462cb5fa0a58ecfc5655ac51318eae5e28b27e0ada265af12f9de1da505fac96b8abd6d2718b3f1358c8ee314de21c64b5c9a97ab976856c8996b15e34b121a58bd50e12232936b93f27f59025345bacb49fc251b5b6296d0632466a5c12db0d2d431ae4f0ef1d95e12c115962cfd16af13f0c527e8b4ed2e5a28464b5cb97689cb142858b2d7e91d116263455057ab91292b6af2965ac578adc18b4b96897153718e91914a274bd25e333527e6b8af2f4a5ab2466ae8b62cb6124d48f31462cb5fa14b1d1318eae48c9fa2bc2bd069d2a45791e2976db7a965ac578b0c2972d6683f25aad5e93114badc942d68741d14425ce475e2a51fa2f5da52c8ca0e6a4c63a975c89fab456e8af121215b98d15e2a50c2cb6b62dab385070b2dadd2cb607e9d552872dd06896280c756cb6b73f15b96bc5c6a3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c351 : Batch (0x20000000000000000000a0002009000000000200000000000000000, 0x22006910206100200000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x444b30c596e4c4b4b3182315673d212e3c987aa3a89b7d146698a5446698af7060c6642f5c3d0c59c544afafa95fa1dcaf1df570775187757d7e12262c524b5116e3f51e4d5c64f4fd504848897ed45af5f15f22359b7814ac392bdd110ad31526fda8bc67f7b057b24598b764b3612494a2cf5fa12d5bbb48ebc413b199a8c9668c92cddb0924a464788296ee61bc56725a885296ec91fec39ebf5ae26b3d07eb1c4754ac392bc4619714d4fd3dc7e87ba0e4b770575bd9d418b5cddfa24abd7be1566142d560c65724a53f27ef1061a941fe7ab3bb9599fcb49a929968accd4a5648e15dc2bedec18cc249294a3c5660a564cb5199ebf42de7e2dc88b9c348bb96d4192bc566f762863ab409d70b0ccab318e6b0cd2ef4159a4c30e520cac72dec3908618a56083f87f3bcf46a98663db56777161b7cfe5aa11864a53518f7716e61a5c9aa524d6de835992d16b96a6a2c5276f60c65eb4b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c352 : Batch (0x20000000000000000000a0002009000000000000020000000000000, 0x22006910206100200000200000000000000000) :=
  ⟨verifyGroup 9 9 15 0x1eb2d1ce186167294bbd65b451259083beaf2d7a8a89e3257bd0450566638b50eeb36192d1515189759cf431ea25743d7332dabd05fa08964d462e4e759cf44d6a259eba25c6491c96a26af4184cbc25eaf4308907eb1cb6225072d08f619113f5135f648831257eb1c7eb0de207eacc6184ec96227ee4c86f15c89ab244e9415acb44b451a2592fd193090b3498b7088aa65a9296d06f162892b34598a0b153a5bc418834085ba8c8ec7508b318359b1d2f2d7acfc648a92c2588711f487cb96c47d6d260c5569422e4a146a0d6e254c51527887c4dd428f0f54785aa3d7221d521728f50a0d860bd54a4c5b6e69e8c57b97306be5ee63749adc7a96a35c4c8cbdcc6eb741b0c3f55a5a96f152c550a8c2dc51ae67a48490a8413abd9ea7e30eb217b1116e30d52f7a0ae459e8204ec450ec37b851b25fac5928f517118a6bd0506b7142283115a91e222264fe835bb0c888c3408f518f8556850bd431682835b89516ef55aa8e5b5b448bd24c56e322dc937ab1c2c54216e58a858e284bd7788eb1cbd26a4d57a2f5075b5ca8d2e274585779f85ebc6b6b9099146475b89d3c4fec50bd8c84953b85041a7586f16b830e4af109eead3a57ea3195c89125b5b0d5b792dadbc58afd30e56567cb9290fe6acb6b612ebd35c5bb15c25c476c8458683271415e9ae62cb513090776186925d7a1e27f62bdc2a47f30c58b1eee18e8316235461a268281ad8adca461d6e2c546c74b84d50ac3126c718a2ef2d25b356389318ea35ba0c30f2d5ba5e3202796a64cd13ac35abd5674b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c353 : Batch (0x20000000000000000000a0002009000000000000000000000000000, 0x22006910206100200000200020000000000000) :=
  ⟨verifyGroup 8 8 13 0x126a330441b1c16297519821629308f6aa0d8e1dc4b95d86a10836183f9ddaa1fc5f63858b1cc38fd2e8ed4482e9f5c2650c7568b166d052e12735126c730e32304177949965ac35aacc1aaa12f5463d4b11628483fb55eac115b478917e82c28f96a5e12bd59bbc61a324d464b345ea52ed8484655b54a4c8cab631d5aa3146c3152186c7508a514a50b0de2b37eb5c0e744aa42f5fa1e2a947a9526212195ee8721232f1117b090cbcb622f1ad888bc67e935795b1525645665b5b44a1d861535125a648accb51d49dbc7e8445523711ea0a4e5b5b1260d22f4be932235b78a954624c4446eaf04aa057a2bce149a3c2cf2913d94cb5ea1873d50622b50a515147997ada4e22e70a53f8a5928544a8d6e332d88896b5496d6d517ebc566c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c354 : Batch (0x20000000000000000004a2000009000000000000000000000000000, 0x22004912006100200000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x54ca08eb11e4b49a8c5eba4a5aa655c5a95d98cfc4b98b4b618b7cfc495735155c988c524e83535185ea8ca58a0d2e531974bdc20cb76484d5aec93043bd5ab712da9afd26262b90b74b94b1dd5796b34c916d0a1de51731448a989924eef6b4bafd4646596ed141628c730ccb282c56493f5fbf45798a0b137b2ccf24a54e82c57e9532dca996ed72da5055d8c9414954628ce35bb15d633c58a8c52e4a33c32d626f19f439cd4c0b1a9c9672e374c142fc5fcec9d9517195d4e6873f3ae323ac54d579c9d6a31164c972b72660a54e51f6d9fb0dd24cc126bfbbcfcb598f43063dec30ede2b6f7759f8c70b53eafc639335fa8c5d67eb3b0e875905eb1ede5ee7e2d5722ef3f2d57f510ad172b75e98e17b3917fa55a8bf6ad4e62f1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c355 : Batch (0x20000000000000000004a0000209000000000000000000000000000, 0x22006912006100200000000000000000000000) :=
  ⟨verifyGroup 8 8 14 0x52d46c923212eb715a5ea8cb693d272252939ed2dce272aed2e32b362b842d51e325255b95132460b8414a44d4e732528a9b8b55051232432433a051eb1162b332c65964bc47ce45b859adce32516e2141968158a352615e5456f3f4ec65ae54c2de82bd1374e57a67dbc3051e14b2d926b165ccdd2152c908f192d55489713d20e822a6494a99c67ee3a89bd7aa3272a8827526bd10639c2dd4d2681a5899af4196aed51395eb5c9f96b998acce5419ecdcdeaf0a8ce497db454ee38512719b784fd3a6f1cea52727089d5ea4e7ab306b409599e9574cdaa264b5a8c9313a25d268171add8b051662a32d0d649ccd9606b71b156e2a22cc56c652e2a3195ab2dda132b315214157a060ac511627b41282f137addaa2322d5075d232419dc16a8f3bb2d9ef5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c356 : Batch (0x20000000000000000004a0000009020000000000000000000000000, 0x22006912206100200000000000000000000000) :=
  ⟨verifyGroup 8 7 16 0x272a51528d33c55c774b49bce51ab112132431afe96ed2729b84e6328d7488b232325172d1470376bfc5b6961396294b8cb0d2e122749c42966b23cee2951640a342c49eace971976bdc9d9294d412961d04b2b5186bfa59432871916b022f2f51bbd2e8650c2cec37bd2e83290bfa5cd49ecbe0616c4e94b7d28c5a99e2e586970b612ce34b9b47685b16a9360a04545c220ab152aa4a88549829370b1e6625c59b3ca18ad70afe424eca8d2ca8a765a54a0934b89325b844bb0d662d59f6d19e4cc529335499cde3149daea672cca95a829ccc52df4e30c354a8238551a5ca52f672a62321db77accce973796bd48c893a89351933b54dee1630515a1526f62b2476a0a64da54a2a2b11377693554c465038561a5d662945ca5c4e8ad275434b9dc52acc828c9416722e35d8caa59efd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c357 : Batch (0x20000000000002000004a0000009000000000200000000000000000, 0x22006912206120200000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x7adc43fe433d1fe2be0b6f0cd749677e857e4a9dd44648c92fdbde239caf8d73d4629fedb6f064ab5ae93bb83d527059fa9411e495067f5c8fd24a7e9297fbc5ae1eebf232b94b8e914ab7bfc29572f56085f92118b39b8a4c7acf4748e97f9257adbc628b718a5faa47fa5e32f79fb0c928ad4987ac14e75289711ec51fad7618c51af051ae2b5ef195b92513f4b8c16abd44867a4fe86ed5fc0cae84e832cf4fabf768a8cf4f12b20bd8cd9e72e982919024edb7792afcb9061b16db717e9252a32903858eb11c293bb8a52aeb124cc512d3fb0edf6d1e230ede3f4b7cb4a0a765465b0517d9c4960a2a6433d7a8c3127771713c430ee2e99c89ab0ed36f17a3d42f5d2505eb8561ca44b44b57f77788928c37abc6a2294c530edf6d0bf768b939c9291ebf70cf5eeb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c358 : Batch (0x20000000000000000004a0000009000000000200000000000000000, 0x200022006912206120200000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0xa28e92af699cc14a896d59bf43d60a4144c5dabf73c0c414fda2cdc9883f673050f549c66074302deff6bbc41feef0552939818bf26f6d082a8e729ed45c6152314cef72de6f2de5145fbc5ee9359d4c2c60a3c4f71417b88307bb156e56b267e890d7828afd45fa57d735b49c9417bcc46467a1ef3dafddea6575451ea4c45770b779cd4e6e31438e73059fa9546314f53f4ae905a2cdc7e87e8c546ce60a4dc6ba249bae47bcc5e23f44c572f118b054bd4c315fa5c5451ef571397ed4632092ae5ee7adbc4c5735c8fd6bae3517887eb14518fd1e2e352b5e0b3f61dec5895717ee1378bf258c50c5a8a143dcd764818b4170bdd7f3f448f520ac50f17a85e9924717a649bc649ce4b7ba3c2de0ad75288f105629bce72dc1eed57a9510fb5776afe0616d9689d50d8e4b582e114696926bf0316db514bbf4505ce1dabf1c2e7ab8bf1c2e7a8c0c9f96fa996b0e75d6db6fa8c15673b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c359 : Batch (0x20000000000000020004a0000009000000000000020000000000000, 0x22006912206120200000200000000000000000) :=
  ⟨verifyGroup 8 8 12 0x82897465fa7adbc5cb3c6384d49aab6df6d20462672a95187e9e22dafd9cdbd676918e1e2bd1e27a93f82addc63d4b9cfc35682f70fd66a047ea0a2f7413c5eac707bb152e67af5462cf831fa7ac7c7e87adb67f6f59d743dc98a24828c77aa5d461da971db031aaf559d5c2c58e286c70f144b5c18e89b6a62c50629dab7262bd4bae54617a82bc463bd5c612ee71e3050bd316dafd0b716f9fb858e67bd56751 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c360 : Batch (0x20000000000000020004a0000009000000000000000000000000000, 0x22006912206120200000200020000000000000) :=
  ⟨verifyGroup 9 8 15 0x19e0bed719e33b692e3b476ad41fc56b8cdab75fc0c7a9577e95d3a4b78c778bd417af1b6bf69615ce70ce7ab3e063d46290c3bd8a6f17eed20a3f56b37af4a994b2ff51b5add2e55c7a8ed5fc0c67ed63145f863dbd3d70bd45bc14c74b49acc788c514abd7481fd7ae11aa52d7eed8187892ead2725b6a3197e8bf17e2fe7ea916d708d55299ec71725299e2a2b74b91f33cdeb37a83151e4c57e324c50c95698a8f02d6af3178afedaa928267af5eea30ada887aab4b1a98bd1d27aac58e1ae38deac71da3b52e3b55a54c48a5d62bf8184e58a8f272e93c44fd7e0976399f6f153b7d9e5a09325edb3f1539fafde2f515149849c64de544a59273f2f5e215ec53d52efd0f5b7ace3d49fdbeba3b4c518a19f6d7a8e125dcec7a8c0d6639ccf16799874ce4afb7da42e6bf3199e0f77395c3dc362fc3e315221f55a634789fdbc38c3e56a3c7a94c38ece9fa96710cf2dee17a93f7b97cde17e5f046bc55a215662d6995f9bc24c815f824ed6bf0c724dc25fb8a5cbd898e1ed6131b6cfede8f25876a947e8b182a4daf5d17e678e91ee634787bde4598fd4c51f6f0f7bc8b32728fb79c4de1d33f2f2286bfb8979b4e1c988f7416f24847bcc6db6f258f51fa7acb43d505b7cfeff530b11c220592bf3199e0e35e97c7e85fb84cf7adfc7e90578b5d261ee17db7db5ea5f1875ac59dbef21c66296f5997c3dd32bfb692c789fa0b3b6b84cf7adfcde4f45fa5ccf1ce7bcc439cf79e8f79893135ee65ed39187aedd57d54edb6f1665ad73b4a637f1311eae3b987ab8c5fd4d391eab88c5a9bf6db3f47d45465b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c361 : Batch (0x20000000000000000004a0000009000000000000000000000000000, 0x2022006912206120200000200000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2947eb5ccf1ea3b52e3f4bd5693d50c5a5832558afc5e889548f10bee95285495e931ee2bcba3d44d6a2ff2fa5d8a078ac52624dea3dd121ea814bcfd7ec318a2b59230e3e1da2a5fad7498415d21eaad1eabfba87ac7e862e71f21cfd2e1d2ad089618a949b5c18e936b92510535552f562ddc315920c77eb5d2615a630eec38fcfd4a2c48c88cdb5eaad67a8c4f6727892d171b3ce5d24e49eb842bf6b127253ebb60624c2a5271920a59e32c51e24b539b68accfe6ee916f59e731f0ad4981e36dbbc957e0c59cc66e3517e8a0c94015d275f5a55b2970cf46193d70b14af8f1b78f128329b3ba5ee0fdc4d45351aa62897093a99658741033cedbbd448fd064a1ef199a8ace245beb3752ba546ef6b96db4948972d5ee2fe433d091cba3e59d862ef294f527437aacc6780f98c64dbc56952192ad0fa4c074ab6dac73c8acdec3f58e2b37b2598cb487aab6da5b47ab1cc76f24e7e9708d589192baff2da2c632f556b3d461e22a5d2d7078a3d3ab9078b5d522e5463d4788b551b5cb61aea9152b71eaaf41a2458972cf6186393d4bb1433dceed13d499e22b36d74c14c2ab24d6ce4e478d66da2e63e09392db4b90b7ce63371a8bf417af1b782ce97b7a758a1e29d051578774e8b74bc642f52e76cf572f71512ef41928f79a8b5c7cbbd44a8ab36f9683fa744eb546a8b561ca53519e225aa25cea0d562d055b2db385de4b51079b3aa25dd6b29a1861c945459e57d86b59ebd5666b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c362 : Batch (0x20000000000000010000a0400109000000000000000000000000000, 0x22404912006100200000000000000000000000) :=
  ⟨verifyGroup 9 7 16 0x25f570aeb164b5326a224528a55bb058a2dcc70c545b0de224a62b0c49d77a18e312ab8e16a60a99dd9eaf10b2c65859b156e67bac969359fcecce54c5ecd42757a25aeb30526af0a525b4b61bc5ae1534ec9423d3f6189d67abc9788d6186b26b8573b15224b49b852b0dc77b0cf26aa517359ca6bd2882cd7b774589adad6135d2c2543b13757862a826f519957aeb41d447f8c3065a5ebae3b38a8bae6f3326a15397a6aa5b492f4d5d63ac54e5e9a9dca9b8f3a4cc2e295a5cd70a25f512979d9b8276b34b2960c7b4cfeba2cdcf3b162656b20a561b8d8a2f2a3142cb186f17ed4e4a30f9505ed65fb2d1599d82f6b267a367f35b0858b3c73860ac5235717d9b97d97d447e9615e93558d2e336f157978abcec17b5151d4c306de1837d0a341af5020bd51d4dc7791c624cac96f60abea77392839d03873c686564b8d5c5e86f530a9a4c9db993f35d749d891ab93f35c678b74fd8691aecbc6197a5653f47cd6c30b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c363 : Batch (0x20000000000000010000a0400009000000000000000000000000000, 0x22404912106100200000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x1bcf117a59ea62f5d6282c378d2c9f9e25445ebac858a0b0c54d06bd2cbf697611371374196b49acc5edbdfa32416ecdaecddd719008bb8a9525a5b0dfa2dc8cb24a9849d465ebd0af64a3dd73d09bac63211ec309d52b2454858b1ede42d85579bcaca4a4de6630f537f830d26a56b850aa454a95933d0a124ec35993315f6b67c65fa1a464a3c182e1a9dbca592fab941998becdea31906095358d5d1f3d75b2c5b8a14ccaea6f197f8cd16264ad44f4debd25a46562cb11228c4cd0e51a85aa2257ab775b8c30d962f41fd873db7896b0c6a9bc2a73d969378ce15665bc49537a8c644bd8624b51a5cf67e116c30a8d9e5ab31662cea6574a9dbe7f25788af2324d537b7896a0e7ab3047a2d8654c48d2d67777392754d6f0aecb5e2b78f199a245bb8c54eba5455d9985c6cf5196cdca9885d04738c95199753b98a306f51d4dc7250815b9aa0b7a8973a0d766f192a225ea5ae891095498c939e4b53478a91520a938d457aa32ddc62df2f5c464d5c96841abeae55d6f5d6acf5d6c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c364 : Batch (0x20000000000000010000a0040009000000000000000000000000000, 0x22404d12006100200000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x2e474cd461b149b9619dd44b08cb9ed4c1accf17a3870ab314a45b0e9628cc585a0c296c33b8a9cfd8a750e15989ab85961c33d26b6105caf676a893d1c361a9bdd46ad0ad708b96a8c724acb2a6317571a1c38c53fd46976f0e1a9865b85aeb95289da2c32f7db0925b7d4ed242c31617572e23556fb0d2e7e3842ced69e8a362b566ea1089077518ad30e7a4ed4107d6187d63d2e4aa56b89726a8b0ff67aa454eee285533d15a1629d52c95961536f2de26f5926f51b688faa425b4b45b0e7b3f62b245b58a24a4be1617ac5192628c52b4b9bec2c324de1ae931885ccb6168bbba95462752518b0b27e9712f8592524b6f12db0c2e7e24c9796d496968b133316b30bbba95862f5850a0b5dc3252a627470e1470b5c14a7f5eab69630c9dae64b6f159b78d718a5bc285cb0f4b25e771f59bc465866896a0d72d50a5cddaa9d92db8e1425e97888b5a82975e85ca85ab7759861d44b08b9b8d2c92aa33b9f824566b912a5c55164b2d9f19 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c365 : Batch (0x20000000000000010000a0000009000000000000000000000000000, 0x22404d52006100200000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x12d2324654628d414664ae90a3232af7585b55eeb628a3504988a0d8572a50bd142b775b545b429587779f830d4a56db6b21a559a991913f7194b27ee34197118e4156db6aec596bc455e7a27ab955daa16e267195cb5622354abb1452d8b11738a0d74a18a1d857b191295a941252b55e92973c95d3030c996861a5d9a13da9b25aa1972d08b5c9973d1ae6594b2ae5a6976b9ec65c22db4b059e976f9ac65d20e11c36f5c9ab2d0d596b0de2ff0bd5989ad2d3a2d6bd5c8a3171ababab96282869fd742f4a1b3d2e6b190a5738c3186e76689d28d7b257494b12e38d932d04652ec3658b3099dae33455cb344b42265b53719ced51ce0b33ac659a5466a47ca5b9c55e67199e88d09ed4d66e7276a8aa62dcc3418e33aa5c30e9654e7e55e62c996b1622314598a08c2b9529aa1599f93fa5b0ca99531175998a8c2dd192b696b362cb4618c52ce82384d59dc95e2f7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c366 : Batch (0x20020000000000000000a0000009800000000000000000000000000, 0x1022404912006100200000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x831c2a30af9a97aeb1374c52a3265a2f73752c28dd6871517598e6aed054a3c25566b55e93f57c47d2c71c664a212c915388c95d7031212e4cb51865a3c709519094aa39a93f10f510a551d2ca5986546626b098a8edecb96bfc5b9de2c34b2e42768fa8b2ddb0b08754892bc4d60c9a0a3d4a5bc4cec33b2662de5b5b08f15a25b33a0d2cb61528f15b478c30ada8ab72da596de2a55182da3c6194154b259617e0c335c95e2770bd12ac3a58c3359fc508a17892524b4b17b1935a0d66fd0c2ab74b14b4ed4b37a88e30bda8bae6a4d45e94badcb6821d72f14175cd4146578c352a252a29430d4a57a257b2db693716643cbcb3c9c578c351881a4e8d658ff38d6b35060a356219623d5eb116221c60a3d6ac34a8af186991069d5e8b114b9ab0c84add672d7493f1da819d74b0eb85d043f49fd7e5e1faa338e6f518c859ac421562a316a76874b2d62a50336597e0cb3eac546870bf5185fa8cb37892f4edc6b718e31e4e2de5a13ab312d506c2a57e8a50d6b378b0e4b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c367 : Batch (0x20000000100000000000a0000009800000000000000000000000000, 0x2000000000001022404912006100200000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x192749ff110c977c2426e8b569de232e17f815ac975c24232b9708c378bfe5a061aa592465c2ff9eb142de422a5621632d6592d0b97594b11e5e54349cdd63358493125ac948416f4b75c6616ed16e18b2d09d9e8c9bdcd58625a4b70a9513d5fcd566065d855b350cb5685c8b959b85e22e4c308bbb977a0b2d432d52bf44dc759fb4b96861a94eb9a875cd40895ba8d16222894acb6da2c32718215ec1049a556222d4ac3bd89ba54a5a947ea84295865b52758a35973574951032d3ae9065a75d3033aea337052d26b3768e981864abc32e12b0ac5d7358c92d0c55bb84384c916259b2e5aed0a1618c92dc28896b16222eecba8b0d4a32c52841a84505432d49d26c359bf4818a9a76a22dccbb08326a72d88bae7b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c368 : Batch (0x20000008000000000000a0000009800000000000000000000000000, 0x2000010000001022404912006100200000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x18711076aa731518a9cc597212be4cc146b1b796b18951dbee73ba896fa9cb454d19709257584fe32bd2865467f2574c0c5e8b37782a228eeb3d64b15d60a1cf5924b6ea950bf59cd5db090ac8e145cb5860acab676a309596d6d12126cb2e4a088b5c89fa2d872d0a95193707531d5b5115fa8c942765b569872d458c32662b4df7765b24a885496f5b9693f4b586f1528cb0cb49b849f996c34dc27f254b6b6bf05ca965a5049fa2d3b92bc566fd0e9a093d9382c66b739f89aacc3a459ad36f9ac0c3f66a54e4b3f0c74984a96c56cb12da4d661123facc389269551cb676254277519aba57704796dd2c109d7e84ea4f2d26f3574acd962a28102757b419fc945e8930b337e1e7a54d5b9f8c13a45894659a545baf66f2d27aa08cb478c578c9dd70513b76a863f535099afccb7685eb1ccb7ecee5a05ebf65b3b011f5161ba54b358292720aeb212ef0b750c92a5b5b52bf6830b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c369 : Batch (0x20000400000000000000a0000009800000000000000000000000000, 0x2000810000001022404912006100200000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xb716152e5a908a5cb632ed0cb11970cf535908173d6dae7751078bb517530a8bc54a464f161874b05974b96bfc3154609ed758b197093d26a3264b3f758ae8b35aaf46696d61c95d30315d9a94309d5ed74c54189facd0b5f865bb4578a8cd5da2a2ad242564479855b3d15b2d62bad9309232106b705f45afc62b25464b44f62381ad88fcf40a370d855a0faa917a8962cb53526a2b683250a5ab6e1928172a9a5862aa4b7779694161bc54a1db4b18e4f476a74c745afc56d1613bb0b864a24a4956ebfa09411c34b61bc566fd060adc498a9acd3abd25a17ab74ecbc2f683277580d592597e92d3846093f9a8c90b14789fa4c6ec1a8bac30dc22bcc352bf52a13ba5d84146eb9fc44769622fd3a3ac9d5ad441622c5934bb092d13d12da9d854afd192eb0bfa1bc6a22fc52bf682959293f26f5149ca8bf4929822d25a60735a5897cfc97cdea2eb0bd18e3ad0965ac5262dc23d96b1162b3518e12a293bb45ebf45b8b1368b7458cb59bad3a65064bad264bc3248d7e8a8b25d737518586bf512bb4149c545fa2beb775cbd3a898c8ff3ac4b5fe788929c43f9264dd166b75adc78824516b712f274babd75abc0feb77e92a2bc5466eb775a8c718bd2345ed05d64f45e9875117a2246f9dd05fa282b730de2a5628a30b3588b320d6ec114607560acc23d6ab14a95d3f4889fb2508b419035acd54ac31664d52d7596213732acc4d5d62cc2abad26af4a8c12135d23e5ce4e2de5ebad045b8b122d66304b175cb53a2cc60b0c23e89298b3144934152af428d862543ad2a6f1d68d5882c50228d0430d1e3f5ff3552b2dd305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c370 : Batch (0x20000000000000000000a0000009800000000000000000000000000, 0x2040810000001022404912006100200000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xbd2dc54e4a54632ed23216abd0276bb195ac95d303172658c5081d7632e10cb90bb67a28632cdb194cc3b5422a252a8d6b219a84f643530c18cd2c5e9e216acb76d84bb8a560870b2ea71196bfcb5877cf59252c2c353969c73dba8a314b14329648afd4c3267b4b4be5aeb629431db3f0bf768ed65acca58ad2bc9ba96cb64bae6b0907082fa4c86a9125789aca583c5729d172a1ada2d861931129652c6492aa3adcb5122e45cb849fafc17f354e8bf4ab0d6638461e6b2d15a17ae115b2513d50cd6a24f462d4622c918aa8ac230c9d98e4af152bf4789512b35ba58f12b2295fb4b1e33fb68111ace1ee7510c35b4bed644c8beb73f0b35e859af56f3b093598bd5b9512a22b76db0d7cba8609a6c35961d2dd22a2e33ac1d6af2cd7a2c451a947f9c6b5618b13b4eb0c37ea9596e99a94b4fc57e6e1fa75db4b5937c0d765f518c8586a69fcb49d9190a571af6daa189fd4e4e52ce396ba4578545869d598a8d854afd1615b893588b10c545b0c9db8d4a17e951622c35f61822e77615f9b566f10839f83bb242f6a72d4d696eb9286597ab31972d17e65a3c2cd96648af186a517f374797715e142c359dbc599351669561d853afd0b1182b3a593505b99c774ecbca989d97d86120774ecbc968c1509352bc5ec0c60cb52b610694e8bd14664d3a4748c96a254c5b97ae388bac0fda5c0e6a30cbbd84386a71196bfe7b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c371 : Batch (0x20000008000000000000a0000009010000000000000000000000000, 0x1022404912006900200000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1d6931d6ad04dd0b35bad160bf0b1054bbad263dc7ba7444adc7e8fd43aa47b89a9faa91e2a59f89d12ea99e27eaa409deea5ada2c848b7419fa16e52a25e30b6183860a78ad44383dd0ead78878d6c41a95faa904b63e82a1dd6216a5479411fa4b20aeb2af0b2f8f12323c49656d229720a9bbacd6bd2124ec96bdde225aa57e8f106b9e90e21d5a4dd6f0975a2d46c50f112f03498a10989b552830e1768957885725a40a0c494ae4b525409dd12a31e23c57a1ef1912d4e96225af156e1463a6b31368916088512542ab463922a110231478c16e2a344a4e163dc3c448ade161da4725a8f245ee8909aa5dfa4b4446624b6b7537bb0d0312d768bacfde224aed819353849715a628ad5ea25fa4fc968a289eed98d4dee9345afc4b4b77f89697e8b7b93b2dc5689718aa35bbac12d52b0c96ac33f45bde122dac518b0b7886b096cee4af1162a893f9285eb165a1bc9313396d453d27b91097999615466e595bbae0ae320a2a456a8dc212f0913726f458c8a321cb1304b88b14eaa67b057584a95aa5047ccd534a83eb0c4b6a73162c45ee2b482a8c90884cc43fc9e87fcf4923fe6ead90a368a4a4afbdc24563099aa2c20ab175a044b8aa4c48750843c84498379a5463dd2f195a849bad623fc8710f3556a55da4dc5448756cd49a93b4d4a99e855ea615b379aa2c1f51ea9bba941c2a956b3dfacb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c372 : Batch (0x20020000000000000000a0000009010000000000000000000000000, 0x800000001022404912006900200000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x10b24a107093c4fd858489063c43bd0c78d44af0b12515e81858fd24a4152540c2cee0b646a051e8926a3b47bcd6629751afc3c6164d42f6128db587b97c3f57e97052b55ee25c7ecfd023f5528316fa8840abc2650246a1c57a3eb66b02961283097a289d25d52f1282fdadc2d860d244ad42444bcd5eebf07ba1d5a4649694b417eaa4758f125b539892d3c496bdc4894afda08eb3f496bc425d22bf4668a10614cd6b71e225a29682fd298f725efd849bc415d6478ff3dcbe87a8af546c52123dc7bbc509ad86f2134107bdb65b3ba9896c149d8c514b3588bdc5ad8a8592582bc48292e1e32520b3716b3551baea20d71118a4ee22f70bd51a0a1472d85bc48292e3c50542546eba2b8c5698652d2e30c2da5c1db51988712387b98c2b2ca8cee2349708f4e847d459f0514670bfc11f2d62bdc42e8228b6f8cbf552222a3424609251632db6c140ea11ea930e5ac588bdc28dee38e0aff14614719989624d497568a8cc57eed4a92d2962c45fa8dda7ec947b90928b05758f716a24b4b514cacf2125160aebb082bdfa0eeaf76b3c8489bbb60aeba8c6502cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c373 : Batch (0x20000000100000000000a0000009010000000000000000000000000, 0x2000800000001022404912006900200000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x1d6ad126212eb56adc768ed2334b2d9213f452dda3bcedadc64285de26a9576cc6163f47ecf4426630b61870bb44849ec65da1116abdd05ad8f71db0b98a2476863bf43dceb3b2d876cc47e92a4c523771da7ecfe1697518f70ed39e1615eed7ba244d5fa26afd7b8f71fa978c89d222d598b0c98a6b031fa4c47ea8c1f70f0b7683353aad1fa70a866a3b476c660a216ed26afd17a4d16bf0bf7b8a50f76188b5faa6220a96196eff1122265af715a5b8a285fa2e5aad7bc25aa4cc5bbac266b775c660ae31c62c42a6223049f3d75890a6a989dc415c23dd1a214828ad8ca748cbfd628b082ac5d681126245622a238cd497036a1d26b133a55da4d551135709fe153359eab458c65facb0fd6592d6184e8619069d52cd430d4a06988bdd0544cb6b62dc57a242de5a4ccaf16f2db3d5dd607edf60a96d441c6977b884d6cb3dadd7358c8ad30c518a112aa312d7892d7eb0d7e30c99a0dc63fc44496bf5473b52850428d2b117ba0b2d44d6c7b92d788146ad9abdcf1a19331472d7ecfc54e8a51426e8b1b49ead84857cb60a4a4147054495e4255b2dabbaeda12d52aa4e10c3ad8cb16f1175341b0c2975361cfc5b845a1d462a4a5a425b65a8b61d6e22f712d718d575c145486b1aa8b618a965bf67a2dc45ab427e8b14345d7e6a28caba2e5a4b41466a9c516ad758b777c2430d161ee8b528ff15b7b9b56e14651596ff09fb0eb64d496933adcf6eef754c4662c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c374 : Batch (0x20000000000000000000a0000009014000000000000000000000000, 0x2000810000001022404912006900200000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2a47faf43c4921bc83548fd1e222d1ef75e92c2b27d20d163dc7f97c9ab8d2e1e28b47b0c548a9566decb0bd25b0b17a2434578bdd461168308b4199c45a3d863845bb8c4387512110b70cb5e2bd25a8c7f93525af13f6161e2af25e2865f7b8f723aa47e9c6a545b0d2e2dc2433d08b7895388cb5ee3c60ac313d9092aa344d6c465c626b3d25a5b687090bab0eb606952a2c4b5162df5b9ab0e7b117b897b0cf70a8b0e7a4f422d06c37ba945b946897ecfc1e32fb58f7ac871a2eae0956188b14b1171bdcff0a0ab4babde5af1ad854def093c6863c47890b4f516ad12a4b8445ee78a428b5292d2b64b6db1154b0c7ba6a11711216f125a8c2b49ec45eecbbbcc44b5e281843a0c4797a0979ba2d96ad06b46897569411c2ad4eadc17a8311e8b9e88f65abe125645797b3d081578a35ed444b9522a41c6a2bd51828d7b515b9644b88f548aca5e6f1528f51dde0aeb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c375 : Batch (0x20000000000000000000a0000009010000000000000000000000000, 0x2000810000001022404912006904200000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x212eb10975adc829051d64ba7485a12ad5b844d4d0514a88bdc41512f1618bd4243dd5ac0bc42d632eb2224144b68b0b788ad7f8ad20ab575a0d46e307bc0d5a3dc769ee2b1457bbc546212ad15b031ee3b4f7158f778a8c225462c5ee2a449526ed24afd81d2cb62b435612789fac31254292e4d45696cfd0bd5692dee931da3b5e23b414a544b5c2ad4ba8e16354fd28b031523c55ae31fa96844cb42dd3ac18c827606c192de41359fbddc628c7eac5868f1ee318ed818fd1fa4a632f761856a245184ec0c70c2d5a4b49d0c768ed8189d276f1146ed85884ab488aa48189551bb5ef3145afc4151e709090af09bd4632b147c15d67b875a4c43a5c4a93124482bad26b11518cabc4c52514584a2d265444dd17454bab5da33c810adac93d1ee8ba9cb41624d50a496eea545892abd03517e8c325c296863b662a317e4b9b40b147c15d67b935495197eaa44e9fa2751228c8911a4787ea3d5223c47d44425daeb5199632810eb28a7f95ede2333126afd7ba2c260ed49cc420a97102af116a54481a67b053dc24562ed4a8ed24afd1db3156da452dd6163053dc3ad62ed4a8ed08b319623f5269d38d5b3511a11a9140860d0d162c40f2a57ed0d2624eeb3f40b134a75d62bd35769fb190af76857a25fb25479945e25c4b9b41d6ed5aa04569ee464bf1c2ad7eaa496cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c376 : Batch (0x20000008000000000000a0000089000000000000000000000000000, 0x1022404912006910200000000000000000000000) :=
  ⟨verifyGroup 6 9 9 0xc517f3b96bc4a18f127a8b5992914abd28659afc2a3355eba546f72ae74847af4a8afd2976c0c17aed0bd75d7c295aa294769d65d5ea0d464d44eea3031829b9379abb5d250c59bb49dc0d7f09 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c377 : Batch (0x20000008000000000000a0000009000000000000000000000000000, 0x1022404912086910200000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0xc170bd428e869d93b50f0a2dcb325232c56daab390b85ea2f4b31629d13f9a8932eeb392d45fabf242b786aa8ef64c47e89eac6df351099ad145b6a23a6de98c86763b46abd467c25d61170308b76c24544386a3619abf5962bf450cb5cca41668b3fc2432dda38533908e194bd432e6afd5f81c32176c0c7194633d9633e52f55acdc2cd7a19ea37f851af45e91654d46e126a2dd8a099b0cfd7e4fc2f517534bbdc5b8a9cf45caf52eeb848c51161fe8b52b2c588b95e8b09732570afc70870af449cfc67c7c62ced4626ae165a5dfa28ccb0b14d52e638a8a6aa159b3c2fd164fc586a24eced6626e9d933a0a5d96e1145a995308ba2e44f7908c716eb3a082deb6b35fb55eb2d0b726eeb458971d2bd1d63f4e142b143adeacf0a1bdc9fbb616bf498c53fc2f616ed16ae9076c2daa31431c31adb551a2fced49a247e9263d47a8f5a092c588e1629ae769718e162c72f5d2cf27e1ea939bbad463ac75a2ca1846bb6a2cf08baf87accc859ea7fd768622c9717e8724eaee11315f8fd1db3550ac597192163adea282504f7096ddd4af545b844595d1bc8b3ad0e2166f52b5412137bd4a0b554ab3106216eb458f51164eb5566b7628911eee33ac1d28b9880f34141cb61625dee4b5faa303168b2d7bacd7a13f45c2c0b7418582c4faa506b6aa24622173156cf222442c85af58a4790b71a9516a313f37acd8e25a3facc59b5427612dadcfd26b15986f6a81c29392acdfa27e167434b6d6937ba2c4fd1651931263213f422ca09658b2d49c2d7ef1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c378 : Batch (0x20000000000000000000a0000009000000000000000000000000000, 0x800000001022404912006910200000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0xe73dcff03fd4b6bb68eb4a6123fc42cb3b582cd134b8cbc413775dad2e3ae330970cb43de328481a503759fe43c65c3351fe3fc3fd26c59e8e714b59bdc65bfe6a465d20c55d52ee104fd675d70bdc385ce385de464bf17ee77bcd612cd0b314655d8aeb81862a8dfe2fd290eb859ef2d788b908b28e5a51451afdcef72969a846cd58a14aa373bae12d5011769a5afc5fb2e062cc5bae4f10bf17eb3a5b9dee32c65bfc514fa858afd166ebf14528e16f19088b161b5acccb12923f45b0d2c4d5825144aa8d724c459d1498cd57ee784887266cb0cb99a543fdef3d0b9678b30b159bdc49c2d7e5dc9bd755f0f750d634b65cd632ed065cde6a117412cdaa1176114622dd76b0b36a8576b6b3196b970afc5044deba8909959afdc216eeb1463ae6f5d6abc6421ab412c2a8cdc50e423557f350b16a8d578d1652544a0cfca8cdd291435064e5466f5d2ceb686557d0d5bec86b73fb088b2cd03252cb1837f8584aeb1ca93f19e676534bbbbde87358c863996a50c751996b101ff21b0cd52e11aa15d489638b5a8566cf17e046a858ecf518b956dd62834b2760e2a1aea835bc8855e7ea0a84a0bc5122fc5299ea37bb542fd5203fa258aa5458314de8b2b614b6a9bd1616e8b185a595b9ddac47d7e106a367d86da230bf1ae3e2fc9dadc5f95319d86b741598aba5c4bdbd96e196bd44f4659c3419a9411db338c8cf19f350ff5889767b2c161116f159bd57e17297504b68a19ea2cb365b865afd (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node417 : ClosedState 218 (0x20000000000000000000a0000009000000000000000000000000000, 0x22004912006100200000000000000000000000) :=
  (branch 142 (branch 133 c354.sound (branch 117 c355.sound (branch 101 c356.sound (branch 69 (branch 165 c357.sound c358.sound) (branch 157 (branch 53 c359.sound c360.sound) c361.sound))))) (branch 156 (branch 130 (branch 116 c362.sound c363.sound) (branch 126 c364.sound c365.sound)) (branch 107 (branch 205 c366.sound (branch 184 c367.sound (branch 191 c368.sound (branch 198 c369.sound c370.sound)))) (branch 100 (branch 191 c371.sound (branch 205 c372.sound (branch 184 c373.sound (branch 98 c374.sound c375.sound)))) (branch 191 (branch 115 c376.sound c377.sound) c378.sound)))))

set_option maxHeartbeats 18000000 in
private theorem node418 : ClosedState 218 (0x20000000000000000000a0000009000000000000000000000000000, 0x22004910006100000000000000000000000000) :=
  (branch 93 (branch 95 c337.sound (branch 165 (branch 122 c338.sound c339.sound) (branch 175 (branch 35 c340.sound (branch 65 c341.sound (branch 55 c342.sound c343.sound))) (branch 65 (branch 205 c344.sound c345.sound) (branch 55 (branch 195 c346.sound c347.sound) c348.sound))))) (branch 121 (branch 117 c349.sound (branch 133 c350.sound (branch 69 c351.sound (branch 53 c352.sound c353.sound)))) node417))

set_option maxHeartbeats 1200000 in
private def c379 : Batch (0x2000000000000000000180200109000000000000000000000000000, 0x22024910006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xc7182274b530596f526e38e6acd12a3d5662747aacd8e2757e2cc8711a9108d75ce426f632d30941d1d830526e314fd3d431deb4194943858bf08d7fb14668c516acd4fc96222cc8f9378489ba842ce4a9ba75aebf01ce83370da752053a47c9c94dc4cdc9bc251ac11094e438e6e9f3e845a8c4ec2c2ce6e9f48b160ab714360860a7e6e1562ad5abf66b9c51850b5cee3d4a5a6f63598a108550bf42a58b35409373f45366e2c36d99bd4629fa3adeb290eb5489f668b562cd51a35c59e7a4f662c50ab59947157374fb362223459b1415659927714f66e9f023ebb3742ec626f3dc0846a7b377fce45990b5a94626e2d66a4150b5e0ac30c16b894bfdfa26e9ab042ceda254438a35fa68b36bb0dea23c4cd2aeb2cc4889dc946ba9b3759b1c5466e2cdaebf1aea1a6a4266e1af374cdd6cb06ba366a2bf4d12a235af5d9b8d77a83b8ceb30594ea3c0ef854ec945993a9548b060ab121e27dae29b37628a6b15fa35d332820b149b5ca0ddd825067f37829432d7790cd8fdcc71da47fd84576622a57e334585868f38d2a143849cc28e854fc45b053ed741dfc908abae89db5cda1262cd3e6d6697f2e62bb4dbfdbcae95da194ba6d1e13370abb18d74188b152bf0a9126ad5f82a506d74fcc4da15a41bfc9bc252e51ca39af732d235ec21876388cdd676d9a82cc2a2719e6229fb1b346089342ed28884eaceda59c9ada447854da57f4d9db5e4abd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c380 : Batch (0x2000000000000000000180204009020000000000000000000000000, 0x22024910106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x2529d14d11f579adcca88b5d46fe6b867d46c22d6a2dfe63331c254428dae99d7c30ea373408b9956515c36f9a853583517fcdc4ce3a17260b8dfe4749aacc7bbfd6201728360cd53f3370858e34476635115dbfa6a8eccc25cee8eca59f43141a282c369a8dfeda4768618767dfc64d6dbf97fb5d842d230f02b3166cfc394d6051d60dcc33f022ac82956c17fd0e6a53433eff6d0a6b3def439496114160d74bdd144bdb66e058d5e6b21055e3b73558abc759e12e55e3b7f61bde6347 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c381 : Batch (0x2000000000000000000180204209000000000000000000000000000, 0x22024910106120000000000000000000000000) :=
  ⟨verifyGroup 7 6 10 0x15735408b358b04c51628eb3c52de62537d4d51d8f88ec7d66c30c56b8b716ed79b93b4dc599825bb5ede998b326eb1315c7050c5146812c73518a2e556839b8abac7352a2b1855d46664cd35abbcc15b5199a6b1d8f85ccd49d859b366b632a30f2765898a60c75c6d5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c382 : Batch (0x2000000000000000000180204009000000000000000000000000000, 0x22024910306120000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x142c117e970e16b8afca494bff162c4b72fe869326e30e7e26e8fc252e67a8c9991fb68b723ec719e812584ddaac726eb7798304a96ba6eb733d268314d949439a943093618c36bade4ab313a2851e19e94acd064953f0cf5064b670cf92d0d26143303455cca533b586bca458a5261cddfe31c5a65233def43185b4adf379a9ac54957288a8c76d6183259f951678ad16ed7266a328eb37085f9c6a3125a1acdaa4d430533a0d9c59ade2ccff26f4726f45b38b889f2dd836f2868e8d59bd1ed34d16e14d60ac5430978290558b8d2628b3338d461aeb3dbcb3d1d67611211474bdb5c6126b4dfe860d5b0b166f512d8b1b8cbf0bf92accff0b3a5a66e126e5f85ca7cbf71966d5126a8b3cd73b1aa2cdae33cb3ace524757f9891d51c48cd4b1967a8ca423b5194ae6861af47286f729a1aae3b685fbde872907fc7723319f892d043fcd72925235cd530e6f4724a9b858cde8e169a6cde525d16f9a851966b994b84286b35be4a30c2e586096b741b566e89143948bf92bde962c7370ff5888f67d0c28566385af6f0b76b88e88ed34f36759d1e768b1e633c4a531a3b1cc113163983374184292a08da6a266ec33051e19eb531c6a8c1a58d52420bf211424d69b6d6386ab1d2acf8fa0c0de956796a0becf60a3d5a4d46a8a113590b3e3e831aa62582267678f846ad4678b5b4d2e868f5c81ce3a4e847c75aac15f8bf09ac74b526a9d60bfc508b94b88913a6d60b55c64eca5c7cc2abf43059356764ed43ab882a449aa0c79a6a2ded59d90524e87251a93b20a49d0c976928e98852e9b1d51e7651c6469a5ae8f314d63e51cfd25325a1b3c2f941a18929518eb56765048f9a951286fd1aacd94ae566ab (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c383 : Batch (0x2000000000000000000180240009000000000000000000000000000, 0x22024914106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0xc31aa5197a20d6e891161923fdaa89519873f1298e8c3107451519c8bbd0e4b1da58b3c740d63ea7d73379dacc5066e2446a850aace6b3948a34fc48accb592eb92665363ec3a28bbd0c0b955d0c2e5ab4bc8859d0ce729151a1cce3abf1294dd6e2f4794f85ea7cd6125a5a7e7613ab727a9f4588b28cbf26e26eff2729ba2d3ebd1734ed3745adca8a764f63e5dd3b09da2d6f059bd35124a49ba525acd626f05b69292dab3967a8c963b4b17227427e0a795eced66d71864a4cd2964cefec3a28aed0caba8ea8ce45b586244a5ac59f2920b338e84dd92ab15da182b4cb4394b3dfecb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c384 : Batch (0x2000000000000000000180600009000000000000000000000000000, 0x22024954106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x13b0d75a8c113a67b2d6335065ac68f3726a9b825677210ab1577b18b3b18cdc9bcfd1211db59379fb245496ec54bb8c8f84f8e1b0a75665149ea664f4c39fc7c26ac984d0d7e26b6d092a763a4d44cd233f6496326aff5e892e2c92acd9aab7188fb0c16287a1c2450c61b3e6aff16baba4a52e7230e671d65bdc548a8ced66335371579d8ab4ec48c96871d5fb9c4967a9d8c320c4d49ece522b39b9394f56f1459eccc7f89706fb7a8d93376584fad44d53a28c59a4e6eb110b2176f928939baddae314316a373192326ba535634f6e73515d2cc16f51598cc59aaee72529a8e8b7d34b5d446495138c749faaf25bfcec5889d28444b256e55c5ab346689510ea1b3b2557332a250464a8a2de836f17bafd46c231455a7ec9a687d2e74d3033d9ccddc6eb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c385 : Batch (0x2000000000000000000180200009000000000000000000000000000, 0x22024d54106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xbf0baca696166c327aff9b9aef32625f867abf450c362d1c92dcd96f70c316f5ac96965345c93b92992cd6bbac66864b368e31531157b9973bdcd44f6a2b189f19aabbdcdcb1897a2a622ad379acedfe156c924ad5156224418c147aadab3375b8c8e89dc767a23a44d0e164d49aaf45cb349a8a113b1d66b2c90a6217b439ab15ee58c16735a1cc459cdc52c4fc857a27b3162b5de626acb11d61865a3aad64890d15356ab15d62dc27eab9ab346489aae42ad2ac92771d6abac4f556448c96288eae411d2eaf2a375addaaff71c2422d3e52d2115da184e85ca7506b509ea7cf2c1a5c75e623e0a34694550ac4a2ab59aeb65879af44dd661ceb35ea54c4c846593b16695b18f7a3b347596755dee0b959d9c738f7b3e049dac779a28d7263911ee52cf745ae4a5b2ebb1d04ad8e9624ca59976f29665d1dfe4ddce2cd1f7b8b0aaf1f4ddd735041bcd66167711676b759711974326a3fef24e4ffb8d2c2ccee3ad0650eeb45af96b6449fe041ab43598ff65de45199611f75acde775ab8a3b5c4a5e6608ba93735c9ae5546ff9fd2ccb14b6594b4e66eebaecf58ae1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c386 : Batch (0x2000000000000000000182000409000000000000000000000000000, 0x22024b10006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0xad23c112ab8fc2415eab4ab34585472c2a3cee5a12d55af451b369a1276915735093b6ae7390156bd84dbe6a28eb74b093163095e8a366d352e33b2f1773b043b554621c649aa735585caecbd8f7b1aacda0bd41a8c5caacbf4798bbc9f8c89742e57a11ebd989b42e662152b923a474baaf41a25562ff3b0cd4ee9a25e9767109b08ad4c49621d0f74d6c19b51b3ccc408e11619f9b4568b4ced56895ed0d2622c99d8c2ad162f52ab9384a692a262958f88b20c4c6bb1d2b6a596125b5b9fb249e15f6174a242e57a31d261ac40ae4ae9751afc2e5064e5214b55648466c152613a534daab25ea3943ae86d90cd6622433b4cc59ec62ee774d0ab5c82dcd45cdcd3e2acbb173558ee41ae50220cab2e4bbb0d2dd6d7125a18a3cb6764ed25143418c749847a055655a69392c22d527730939dd344d61228e775b4b8a3d34e929a2e52ab528627cc790cd662cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c387 : Batch (0x2000000000000000000182400009000000000000000000000000000, 0x22024b10406100000000000000000000000000) :=
  ⟨verifyGroup 8 8 11 0x2ec176c19a86d060c26c33f908951514489560d0e66bf015681baccc9a8ab1cf359fd6c9a8c9a2d0d7e1864be129525e438272cfa2d0d5e8165bdc4e490d46765ccb9a069635d3915762884adc64a7c9a315213c8929518eb251f3b1925b935559630c990dfc2ae438bb689aaaeb73f71bac4d586998e31579ddfcababa1af7f9ad848e8eb15d55c752f6b855c74eb71dcc9d95d38e3b439c83069a9129b1d1ae2fcd7b0cbc65afa2ac30d1ab171cd612e9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c388 : Batch (0x2000000000000000000182000009000000000000000000000000000, 0x22024f10406100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x23a25ac56497a2d48f0ad92d0d262d45eae492d0c20d735b61afc476624be3e4b450539a594b96b05aef3028edab9a3939272ebab94b18375146c5ae49c8b0abe960bf44a8e8ed596856aec4eeae28e96eb928569928319a56a4c4b51ef3102bf23a4cd9acb08eac55a5eaec949a3263679983366289a3a8e8aef04eb364a2d56247498a769323a25d2623c4ba8c35e6a8eaaec73926a47547335e82ad7e19b3f98cd419b41a5933658bd4cddf1d7bba4187351634bd1c30e6a4d4b0b0e7e18aa31614bb0e8f5b0bd9ad0d7e19b436589acc428d352624ac85aa0d55ccd686e326a4bcc15e821d174b62b5de635c25c29a8c959d890a551d9fb5471864cb451b8d2ac575858cec64bac17e93b3825d56518955dd165a53455dbc24e762ac506c745a5a5c4a88f5594b41b066abd0c99685fb8c197579da96979ab35df091024a459ec3478f8bd2ecaf30d7e3ac4cdd6ad0af51afc51af5de0a397b3161afc4e4ad75bbe9a09d20586bf075a4c2863e8d7384ebadaa1c68d1ab3127eeb61b145f99e2fc2fe86f733e8a2fccf1d238d8a2d42a471a397d7f31618bf28ce317e7799f45147b0838d0b21a6cc45f9c62fd4610a2fe7e97a2845d1456e7f2f02fd468534c8662295caf66a5149dd344acc44d572e30519f69a1269756afc568eb2b56e0bd51b84c35fb547084c5874d126adad87091279870abdd6830eb6a8b95ea8e3e028d074d5eae45f9674c68e97b0dc6c5968ad0c30dab95eb8c708b1a28854d57a05ea8ec6e10a350d020abb3d0d7ac36a830e524495109dbf897b6cfce28106913340e452e38af56abf058bad5a4eca393ba6ad57e273571274d05f8bf63a3cc57a2dca3a9abf6abbe3af1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c389 : Batch (0x2000000000000000000180042009000000000000000000000000000, 0x22026b10006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x6aa844769614737478a18fb149ba22172bb156338af46af52a3d542ef1522f4518b728d066b2c68ea2d8ad7142172bb0af0752abd778f56bda42edea444f55c89ba3d1f6289edac274d64dd463d5574b6b92c4195e146d5849fe2a31f7a8ab11f55abc25aab2357b091aaf577d6c2c54623d561628f6391f23eb9618ab2b699abc2ad5ac91225889b937a2c252a52c9baad72bd77a5c9789cdae9a4f64e22c58aae8a4bd1d49c5b88f244a6a4f4b55ae4af5e9275d89522c4ded62bd4693bc49b929a1a4e3de3ae728613b1d354b5af6960935e84445e6b5c87b86b5cd9d874ba6852d866b26f09ada0d8a09794d14a58618c34bcbeb7411294bd72514c716ec358e445585ca05aa89097d0ea29f7a861aac30dea4752f4a4476bf85186768ed508499e5577792d2daeb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c390 : Batch (0x2000000000000000000180040009000000000000000000000000000, 0x22026b12006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x5cc7c4155628b274aafc2bd92ef3d44a95acf2b62ed1f11ee967b0c64876ab52e2b59e25a64aaca0d6c64a5c56b3ee65bc829937b2c24b6df7f06bd44b0adf2d4749b9725bd5f6955dcc9b882aad1b5b1da15b0964a5c11a8f58846a04958fb3d4619a7323a4e4a166ac455d56334a110a1224139aad62ed1621db6f2b72755b3d66193410a964d14f515664a1e8927651ca3d444ad5eda51c51def8bb08739b8b9326b61374eabc20a814692ab174856e774515ba2a045fe76958fb3e661da82aac0ab06abd02c91278e88724eaf8290551dda4ec8109bd448ed155e10e1aa75563164d341b8811459bc24a2a3a2b751a0d359228ac95a423a812eabbd2d4594d35869705a56b49a75ae10aa166877142cd5894d12f1d0a13de537d2b64768a2bf1d94a4d864244753e831724de126163aab76acc24c192693b8eaa90ed5ca7d5a2bd0528a82905b5d843b566534b8d5c64d853e9115624b51157774f986811053c838a0556b14e94d112a91022a464a0546651610d70a550815795213a409c56305058e166e07758966524f9374a502f5468408398cd22ab1562e51a1feabbbbb45ae8b054ab3e86cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c391 : Batch (0x2000000000020000000180400209000000000000000000000000000, 0x22026b50006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x30c126a951b1430d565064a30c61aa592830b79f99a187610ce66883a0d8d3e13ed55d8ab4fc9fb0dd224c275273f126bb62acc28424c3a8f5893549d6649c28d1a24e576668dbfd149abfd7629a276662c6128f176a2858cdd27187450b561e2d1e2d490aa58b8d3261873d1465a95d4ed164e516677f16a16a27563735193726e2c458a8d1e9d61e6d92cb0b3588576833f628b304b16667a0cfca0ccd8650461cd4a88ab2de22544a8d9eaf331661359a0e3354bc2a433aaecf3361d8d3e24236aad2f0b14bebe285573f1563e93d3c8494feda14133d74654952696b9fcf6fe30ca1031f6747db51aabb1ccd760cda3e8b35213214bc9ea8a4f4a2e6ede1470926cdc142a92568a5c67a3344e8cb548bfd9d3e5d0961c8a9152a1254cad513a0b4694a95fb3c46a333266486e25fc90dc7162445bdf461d74bfae2606a33d62cfd92e3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c392 : Batch (0x2000000000000000000180400209000000000000000000000000000, 0x20000022026b50006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x15d6494d9295d02c56664db6e7350666838da6c95c76f0a6b55669ccbca296123b25182312b9e5d23392da4fc669895fd8ab7aed04675c745b7840a74649676d0b762ac35d5140c554b36fa352d3b363a72e8f2e6bc835f2265d435f47eace7aece6a3371376592171823c9b9aece476f2e3b193908ee1ece9cb8cb3cf4648cdd8642141c6b8d21928b32dae3b38b4b2c5b9aab31ae5859693272685690c9d0d867ee3b991d9bdbe9a47412aab9a93fbfb8eae5841cede6286bdbedb2147432ec218ae319a19aa371b5e424fca98edcc48546325262fb0962cdea33b057bfc2bd93376589d4ddae162ff35f0624e9c93b7fb2c928a0c9673672dab88cbdcc6bdb432daf094e69b37a886193930d673716e0b8ce6ce171a6c76d6939bb145ae4e4e45895d6193954b266ecb182d79e939024d073992b149a9253bbd49cb2c4fd3a27e9d498276c23724b6713565dcd024d53f2ad66d72c2182e94996bc09511ae8eba44e69a536c389b98c913b5bacca8ddc9adc49c8b3b5945c38b0daf2e93b1cdedf4b0c36296b7485484f6bb4b296a0ce55ec509cabb4bb5ba50615f33aec5468b3d0c0dae8a11dc0dac8ed2d41ae860672c9d7ea3376589fdc5570ab9c51e55d420ab510bb32351b5cfd52156abcfc2ed5d55ef23225addd8b514adfc478bcd8e8a58c2aeef6ba885593db5cfd57c5841aec5ba5c64aac23cab06d558aa3164831aac55ac576950cb64804e8f5895576a928258ea213c83192cbba8cdd46ae9fbfdb49ea8a35454b0c5091eaba893d13f451716188f11e325137755d46da0d69cd8d4511e25d116196d1936b55d452a2a44f9522a6bec315127864a54ce4d40ad1ebb2a29eb26aeab41d9c30d5f153451639cd452e2a25b55cddc733 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c393 : Batch (0x2000000000000000000180400029000000000000000000000000000, 0x22026b50206100000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x2ba0b35ed75571d1475e94d8ecec27a918eccc32e6a30d3f16215d8eead3a61895545974d9b862d8c59cfd47196d595627d8737ad82cd3abf26eb704eb1d66b19dc241634d4a82acb736d353b1425889755d6e6e1675b166ab2c66a0bba8cfca88b5adb5111b619fcec9a89fa7d5da388d2ccae9b5775b9082ac81b1854aecc39fa245d567378639acd59f8c3ada5e66f50ab18630d56979a861a5cb713fa18659926dadaae6e2a33f12f3b9c8bb544b6a5cb695151ca69b6e73f176a09611095d887abceca2945b0cfd122e2a92dcab4bd6e42ff25e4bc61a5d962a2c3186cb186544cd13eabb0edb3f998b11fe4d56347147a2861ac45086d58c266a97b24146b564861b252ecb24a424b39a8c30c359cd433c967e4d425ec6cd26af599aaeb6f7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c394 : Batch (0x2000000000000000000180400009000000000000000000000000000, 0x22026b50226100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xa1092428d5448c514357a5582bf1c2ed08fd45aa1cc3055620eff1f508a1354c15fbd41935b25d7e23abf738514a1d051ea12fc5dcd5ea47452e3b3774b0c2c66e56e422ff619c854ad44e56aab24f5b08ebd44693937ba56242440bd556c1b98ed0f5bfaac2d474abc57da557730ed9098b5b1da97519272b69f12137ac49095b2a2a0dce4eab1093790955ba44e89ace412685319b562ed5982bb27a3abc49d1a11b3967ac455cababb478e80cf57a0e3aff93859b142fd3ab1062ebb3727b1d4eaae12e926e2eeb633426f5dc5d1cab925171aecdf16a2d6e42474b309f598b5c7526ab1765763acf1775b1414ea9a2bb51535ff4793bd43257e4856a2434b24263a682bdc33914d15e2bd1a957fc9d9e193a8cec9dce497a6f0959bb43fe4e33d0632a93bfcaf961abd167225f09212ff27a1861629532d853b4564bde864ec4fb342bd2e16d9babd9ee12a213d4ed5e3a286af13961a568af713757986e918e162cf2bab5cdd43a389bd745ae87518ebd666cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c395 : Batch (0x2000000000000000000181002009000000000000000000000000000, 0x22026f50006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x2b6c71095da0ab4a1182285874b0bb569355c8c312a518b1097a3ae5874b9ba3c618a15d92f4d5723b4978ed4fae6860a36a9dc97a7c638b16189f5d91eb6b317a56d4651451d6e7a13eb92dc75a8e9613e8914611aeb6186193e895e875a8d5b374789515a4aa240d33d2dcebb58c9cdc49baeb64f45cd0d2d167adcd45845b9ad8624dd737a5a0d66c526a3063a648c312b210979b861ae66a8d0c126f834e92712e415d69ab17a8ab0b9d36d68b16658d460955cdc643350b390cb428e82a3c9c2ccabb592dadcdc468ab29b272eb315894190d0daae32ea2ad625445466eeb97963a19373ad75156b11479a947304eb62cf6d63d41064d9b84bcba4d45b047a8bd2e5561d4bd186f541acc9a9727a8b9598b94fbae96d712f5d8af0af2c2e1a5d151d27a15baecf66e56e5e26f5b1822f2ab2edbcb5a5ee1a5cd57a09bd3493d2d7a5d8bbbaa542f4b3a594b2acc916653662bd9bcd5da13e22cab58b042c424ccf5b1636ba393528327a5aedeaef (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c396 : Batch (0x2000000000000000000181000209000000000000000000000000000, 0x22026f52006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0xa6cc430dd33f2823142cd8ac374cdc1eb5da086aacd1fa6876bd4172f5a6a56a32f16b4198a748a132490a6af506365b6b90b55c65bc87ae4ef1da1cf0fb78bb30c7aac57225cc56aace5e51429af56a87ad35db3107325e9b2f1612cefa574b09677d15851a0cc5b8a8a162f53543992f2f1ab45a6cb63e2dec929a2ad7223592d502e67f7318363569411c74d87bd430daa08325ec33babd925ad712d7354a8b0a0cc359b166f5b073d9eea242d54b6c23248fbd459a3e2e44fbfc2565b7947dc6d50bb4897348596eda68c90c971a7a8e8cb98dfc2e449b15662e44b56ec9719cf67ab84defad52ea4dc9bbb5ea192e36ad341964ab258b3d0cf325971da8824d92b1095a68536c68f15825592ab36b54608955886a93ead0bb4a996b11582ad720974fae566d50b959bb4daf512612a876a8cb2bc9564b16b73b19625d6611e50b2457b842252e2dc4889d3ca4c4f5268370acd8a32c87b0dea23e9505a5dab425f4144acc5863e12eb759b15aa21eb933cbb055cd4c5a7d921636f5cb5c4f99225420e6a9fb89378eb2ddb4b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c397 : Batch (0x2000000000000000000181000009000000000000000000000000000, 0x22026f52206100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x1da15a97778b10cf1da6bb5ab66e47452c77c76d6ad0f560ac6e638456bd48e8abc752e2059eed51827d2ecd15af512e2af1d55bb5663149e99ae115a66bdcad84d556b358bd45889aa5592284abd6d3e4dd3d0addad71aecc4ba89f31d351227c2763a2a2d726f77135c0d2d3e8326eada96476aeab59bb686cb0b7335922e426a8b5889aa5d56cd355fe2549d26a8d2621835f9a8255d33512f37a6ac418d66d1e6a137a8d069ad57a8b13142624fe6a85558b127eab4b8a162b24ef09f5d8558ab9ba5c0eab9558285569f58cd59a13ebb6abfc275062e4b34f84bcdd354688b2ed622cc831670f0c35ca7c2e53e2ccf2ab0a34489f59aedaaf5ad94112e10eabab80e65a955d8b709eab14d5b8b7b1956974fbd43255608564aac2aac53e176c962808e974f9ac2dc4f9ad2ea312abb6abfe76e3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c398 : Batch (0x2000000000000000000180080009000000000000000000000000000, 0x22027f50006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x45a5e96a1618a594b9694b5cb0c28e9aae58743478a31ac5bd6d3118628e6e8f62896896d1f2a7aaac769eb4b0a3cb6d7310a127d263d52145b05aef31864d430eb6d541879a8c15ba5a0d5e81708a6cd457b145a854c758a8374bac879862e293222c3938a2ca4a2cd488b0c315c22d31d61cdc21ec3668ad26a2bd02c5708b123ac3749712d65aa85db73a58f50c556b846295a9f0b57a97f75ac41dacd9687acd527a5876c854729a5be5b4bb094109f3897547ac6a224e609b487a4eebaddcc9092d51c10c1e5fcd95155b063ac2c35190ded839b9470ed9ed4476d345aea3272965869a161bed473652c7ad45621eb4d3ad3f2db9a8e7611d93b148eb34938af66b84256624d69617214bbbcd50226a8d4ab3e7227b5b2b629b6baed1ca694d679511635d5352ab593bb449929a5931a395b098bb5563b5075d0837694b55d345aea20cf57a0dd31d938b4d5c29a9374b04a0a9b5b29a4c63b5187bd686cb08f516d69a98a2ad3116998c3eb627b6b4d4c51575b9b8176876ad6e4e02c59b679ace46ac9c28eb14f55612ac1468b1058de53eeb668a6a358a1626b16e62a8cbb6acb6761569cab64a90735045d8d1a25426b5b9fbad562257acd0c155838aacbd12146890a35565ecd59a4fc5594d183479acee5ab505aa7c4f92ea96192d4756ec574937095a0c9c588b155860d1e6f6b196534a6d44608c1a3cd430c22cbecb58cc61e33424d8255b2e4f4312a2acd5a694727f5726eb6d464211a33563350975c89751976d596cec4fe6a197430b92c55737879292555d1ab4d938b6a3466b544689daec46aacdb3590d6deae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c399 : Batch (0x2000000000000000000188000009000000000000000000000000000, 0x22027fd0006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x6bc7450d7e33e6ac324e167438e899cd58a5a42ac9aace871d5eb8c4d676067ac72594ae3374eea2074d466e97d6c18b73498ed1ded559cee9a1862745db5566c516659d76d71aaefa5bac24dd64dc998b3b7cd42e53a55c971728d0c69d4f8b9947abd0d671d658babbc2feeac726e506b6574ae95760ac4aea6f21098a7575aed6e861414c52aad03cda582b11721c5629f99b2dc24d43052abf1661674b58ede156832822837d1729f40976b3adbac14279ad82db5b97bad6624eb108746aa47587123ab13ca7d760b59be6e166cd25b674868f5b151baccc0ba874fd0d56e36a819eb9418bb6b89ad2cadced66eb7684be3b7d1699bd1c8ea6a507165d9352a423d82b1659252c74d2d293a88c2d9d5762c60aec26b579089a92ec1c1b2e8ee30506a26771845cbe6e4bcb7a5bacb38504cfb3a06ea5f420ebf751815d6cf51163b4cd4988c1b2d9f5da1ccd86f527a58d8693931166eb14d0799bca5d72529a14b59dbdd7357884fa546195ba1a3dc230c5c95617369619e46194ba8855b1cc1adc8422d2e3ad8630d561479aa9a9717629aa158cc6868f093758496df35a598b60c6aafb512bb47a18c72c631e4a51e5ad52eeb6b37a860a2c7a85cb5516b30b95e91d7684d6d225e9763296a08a10f2b1a6b05eaab095999474cd4b93aedde474bb186c50b18eaf44964e27d2762c4459d86b580ecceb1484a393524b512638ba18a0ac666c3242c155860b544b5ab21166b15dbd5c6f3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c400 : Batch (0x2000000000000000000180000009000000000000000000000000000, 0x2202ffd0006100000000000000000000000000) :=
  ⟨verifyGroup 8 9 12 0xc50c5418c564afc56ccfa2856e7b31548a0a8f3115b628cd4899e31593454ab2c2c37f6184bb3556152c30c3a3a2c9a92d30e8e514a2c964ebd011ccf47558ab266971334ba7d860a955a3ca2a669764b36b6e31764d42be972d14b92c9d7a59ce1176ed05ead6972d0bb928a5c957a76c9d2a2cf453b45dc9d72047d6e8b47127558f74deb72526207155acd3161cd5c62673d14792bb4998b3b1896a833375ad5ae0b8d2d66e113e578c0d1c4abc41aeb6f759d1459cc4938a6d2e6e28b4b0618c35ad2e82f70545074ba0c9d67250e37b855d8775146e10bbdc5c337a5cb41294dd06b3a584b56771ad8a8cb44f8af4ab049b8bd9694b2972547deeb3a28add1c27d773398cf58af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c401 : Batch (0x2000000000000000000880400009000000000000000000000000000, 0x22124910006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x206fd1534ed2ae32122cc4aabcc17087106190ea2a90a8aad531d7b8b313b88aa46ba12a115e17e8733d762bc57aac84a849d6ba55facb0a50c32877785d45fa7892d1ae21747ac885b5e77213dc294cfa393526e9ac0cac95b0a5b6a3a9bddea743a8bf5965444fea31d23a2553f47686294aea3e76f171c9427f6196861b2e7a30d3b0cb9dcf62230c23a891ab3d99aec578b361b2ea212d6a9091965ecedc62765b15e52b2ec230c5286188317d4552cb9eb242ccb62e2c3658cb186d5196e3b686ac0d3b92c75ee14ae112e8a827ea55daddaee314670c2de230c3850614a8ea0e6661aedcec51fa929c6277158493715e0eb255499152d564d6175961828d961963055735858c548a94859154f50b5592d31c9dcfdc709a384d5095eaac31d464d616c322a2fd098588709d9bafcbd55b8c8590b4ecca9e839abcc325a618732774314a6f5793b40aad12cb6b8589794e8cb2166f04eafdc6b715d9d865b8e6eab40d353d17e2da8fa58bd71852ccc4ce86c165a1759052b8e7e0abaecec31d6daecde12968558c551af4182a555b2c3157a2ad3f54b0e67418eba42b79ba8835839a35075196819d5683bf854b558a354c15f85faa466ca8cd44d6b614a95a0dfd42bb6185bb5cb30c75989bb1daec30a9618cf24ac3599ac50e4a2c23066f519a94b166304b3b0cd406d60a0d4337a389ed44546865467ab38eaae0621c598b35f89721d8e2ccd6b124254509a68bf1bc506da979fadc23a7f1aab7066dae8777598a112559b341bd2abf0876bb0e9aab096a955200bd4b51bfaa666112a515154cb459c864a2a443ac45449f941a6ccd06c314aab4aaedc6f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c402 : Batch (0x2000000000000000000882000009000000000000000000000000000, 0x22124d10006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x176fd17e50d535e9530b0a0582426c743b98b9156bf24292af546040a4506cf2fc4ee72bd08339dcc5f9395ea8dfae9005c9255eeb9ca0dda24aab2fdfa19251c85097782945da551d75c241e4bf6189cdb484d6c94afd46fd6284957aa31390cf584d73b51bf4226424944765292af5fa157254bd3f81afc4ee9a4e44a6730392ad5d34b157778eb819592af1d48454cbf17b3992c0dd218a3be771d84d0455de6051cab5ca55aae3028e7961946834b8a12252ac506d51596087b0b1542334988a34bb156e0cbb0b14316aee3648bb0b751a5c568b9a5aad7aef8485e957310cd908a399662a123ab905ebad0626424b4d989e4262734a890a0d4abd55b5ca3890a06b624345c18bad1d31a9b2dda172ab1560c39ca5542a528aa9894d14a6a8b615c9474e64acb095286c29484fec29716d50b5d1d9cb15fb2d0af2dc28dd6a98eb51682bd968b12822b6c28eaf5722ec16152af65a9517ab998812ab990953262b910ea39471476355bae5abd041af67e51c17b87a3ce42f67ebf98c75c625ab692d25b312dd0e47bcc15eeb9a9fa282af176e12ae2f437a555eeb968bb1424842584b47cb55eeb048ab43accea55d8eb26a75c855e38d7f45b68f31479685854b2da9aecbf98a0c9c861a58eb9a9fa2b6af15a2e45c9bd2a4e57aeb968bd0d2484a5d6d4aaf2433b2ae56e422b45c8b937a54a3a72bd96baeda484b1889ad8b0a96a72d98a8d8a4e44c4b0ce57b211462ac51b3e6afd1721573f5f931282988b6d8e7225c99568a30abaeb8c4c52e4cab6eaa516d9c96dab855ee6a52febb355ec75d2f1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c403 : Batch (0x2000000000000000000880200009000000000000000000000000000, 0x22126d10006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x2a4749537b1ea37acc7ab0c42546c908a8ad4bb248accdd6335d2cb192658b9758eb8a8cd21208975c9672bd748b6ca45f8b92fcda2dd4359c7494890cd57b75d1c4d6e62e4496e67f02cd5ee7358eb0c599519298630c8aae51a3056ef37aaac8a91535ea62c46bb25fa25c5f91e54d2e7318dda2cc478b1518aeb3451d9b63599bc5496618af30588eeb247478cb4bb0c598a331915252f361ad459d9618a8ac2546c9758668fd2a630e67bbd0ce6ed22ae318e2c6916685bd36121d68308975ce475ab57a4549ad1c4959a9161ba454d822a731668c118283a382f98b90b1d5a495090a9a8ca4585d74709aae5d6242a3d04da63ab5aa618419b4618c3358c141a844b8486e667305d6b979bd55737043b245fb0c619926b7e95142464851a94bf61bf430d6628c47546c984bad8a28c7ea4aab10955bb43f52e1fb59558fd08f759fb5935b0dd228cc31aa49459b5d862ccb1166d511e27566c335afc679664a421e52d761833d32b3043b85aec3358c3315d6b51060bf92adcda6794116392ca5664dc4de8f2905ae3e872519e5056630d7f1da68c31721d587410fe5aaa5d6ab7a8fd27a74843aac55b1dda3f59e1fac359e1442525749da51461ce51d7ed341ad863b56a1da971daa364bad974b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c404 : Batch (0x2000000000000000000880040009000000000000000000000000000, 0x22126f10006100000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x1eaab2fc7ad443d5564e4cf4bea26711d41b9c1ae919c8bd8ed2c7a8b5d6ccf0c53d68a33e9761788bd0aa264b6d8cce51b145f878ae59ef5a8cb452835c4954bd4b0ba4528cf158f54081dd4abb4ad465a5bcab25b5b25a3272dada944752d74b3e96c308f4267a678b1384a594b76aac4788151b266e4748e89ed3672c911d08164ce55e474e91596ba5454b25565651d152c967cdc03956a5d52585d22c2a5186c533e61a56a32d998971ae4950225c9ce1cf754b245882fe4a8f15e47a8d922a7610c2daeba732c292a3c52e4ac9559394ec54c742b552c967cde86cb051cdc5b9515cbc5ae0c3968b3a8a85ea4a47381226f57bc42ccee61b9e8a8eb142ce52f55d8b90b99cc745c83994643b0cbd969250e68ed645b6d73d9bb5c2ec409ce5a3352d186b3a8bd556f3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c405 : Batch (0x2000000000000000000880000009000000000000000000000000000, 0x22126f50006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x816289eb24106c3a2d2c10e2a54b3d64ced962ce28b31a98ab1965eb14cd9db2462bc5c64c4608c19ccdc566f65ec4fd56b9b7898841af512abad892c84334be224e624b214cd06ab9b89f870a55255a93924b3f76ae5e2d7051ae52508d5c87f26b6b9bb34b182dd7b4199c5556e30548a54a9ddcec579c44059cf66eed08ea95923b4e6142ed59bbc6485063ac97789492abf2966497f2ff4552d573776d0d9608d3167a9527a9dc7462cb40f23fd05560ab4acf43fcde862cc55d0c5052a2ec4b903375fcedaaf50cd1762ee62c564bbdc6077cc62a4a5eb411da0b3a09df9316197a9b6f5162a08357d1c619debdaadeb37282506e25042b73345648c51df5d2e63beba2c6e275a38c9166e19f8aed04e10a337bbf272d0ef5e8cb0c577b8d92314cf1aa77aac2f58a28c77aadc6c99b9cf3b018697186a37a897d162aa1058b0d2e11d5eb1546c90957a88eaf5deab9b8bd28e50a24a694d2627555992ef030e8b6162b865b631d2166c37a8e9141b68c34abd51a475c232430506a0aacf5778bd1c2631864bc6f5ec7428c29b0d7a0ea6317a6f59d1c9e92d61a8458ec29e93d14625aa36aaed2a2bc41a8c1469d9ea1d7ac962d2dd709 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c406 : Batch (0x2000000000000000004080400229000000000000000000000000000, 0x22924910006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x13a3793eb304e9bd66c50a36289fa0d52bb1265195123c38a169f18a13e71a89e2a35a89510ea50953fa7c10fa6a1d8a5344190cfaa95db2441811d8a7f4490f439520c93b8c909d2b64bcda0d0e1164fd2247137a8a7e1f6437b14b3937b154612a43c95199e4052c3ea7513f833a2c4aa760ce7d9b9fc529125051d4e91d8a6f598504a944aec3493d4d46f3facc4b53f41b5d3ebd16f458772733d2736f2d8779f8a0d346288f09f19d8e6b5b418b1cbca08c59e8b50478e2c5a8cf6e607162d442a43c4fea5a8ce4548a510f57bbd06ff53878349dc18a472e8272c578974853ba9412c1758a7f5281bb142a6c5b1a6a7754a4c1e5262941225d5296c8794a449e4fe3c41fcf24291d2ea94eeb39bb0c14a1c59a1c57a19acea61d443a2c908a0a3e7e4312a1157b7b1064ddea4dc646fe78d4eee2f49fd6c51d07630d264ddcb3515482f6e79543d5b13e4e4e2574a0d1ec627c4f9c4478f138d8eb73f16635d073719bb7864a3ee73b9a844af42551ec9095478bc5ed0444821ce2bd0de5b57a956bd1c485922257b3b85aac4889d64848a7d7a4dc6f13e2957ae926e55e762c227d9227cdf792238ba39f5122b6a6cdc5463a282a8d8d3a79137225514eb549f9ae4deb2586da476a21753b13f19a4d565b44495140c74debd5985d9fc0f2b33ba44870b33b83c99c7f19207919a4c82779b92d37a740f5229086f5981de7e9113b795ea8d8ab7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c407 : Batch (0x2000000000000000004080400029000000000000000000000000000, 0x22924910206100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x8927c23d62cb1413796ec511b4e686c3286a3855ce6762ac59956399431573b3fa44599569fb1b345998a186b31478db16824fd1ba8c74588b30ab4491d762242ecfa95648890475db258a2ac30d3ab30c34eadc5b93e03b27d16c3186bb52b142ac5fac5264f85a962bf2ed660fe9516ec552cec4a85ab153e25562186b55987f0835b847ac28b61b1450d860f2c3629f54b6d6b8649c41f53ec32822a2716b99250d1b61a746489cd4c9c95da8d0c5dadd12a58ebc44e5622dab3629115e92d1562454b39618c31029ad6c9dce42369fa757e12ab56182751610a9f3f9a57ab316eb18910bb639c8bb9fe3610f889e4217635b682815ea95ae294b49415895350d570f062a96be0debdacc6c2f53a30d1250d662a62ac58dcebac32f4858bd37b154b398eba42dd6a0bf49add3a2dd215494727779186e916a30d6e2d4f20eaa95dd0c102ab5a8334a240d45534d0a9618a913ec32ed6f3f44843d569d23630de2b1024cf29f186ab5a8bf30cab4e9fc0ee49bc5623dc90b355661aa4489264f85fa455227b470c7378f75fcfd3ab7598a9146b70792a562cb286a091d78a5a13e895b92d25a2a61f511224a8faf158aec5b8795894315334a0c22e7e46c45ba686b311b34a3c065b1d45528978b0d4af5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c408 : Batch (0x2000000000000000004080000029000000000000000000000000000, 0x22924d10006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0xac957539c862a945faf6822b22c628d935b97856d6427f0f63a1d05e70b0c92dea6326e6146c92d2296c6b79b8bf0cb4785fa3daeb1166112eb9c89c86b6d4f5ae09d2fd0d7e65c50ea25d14a4fd8b75ce55616e9d162931692b37f6b8939484ec8ddb53ed79ead40a941bae72ab9baf5d21725ba3b410b727f1da0afdeb0314d598ab859411ab437795b09fa0c2c2ff41b1c9c2e630cfe25593599084aaf45e987b1b34acc9e822b29f294566c61febeab17a528ab56b266343798d71d61574d1664fdcc566a3639b8ab17ed704a8bd56eba98cd29b0ba1af5d2040acd62ab0a3c6cf2c715ba397f22cbaad45895f2d351529e686bb0c14d56255d5922b699896926e13b7962c52aee867fa092f25eeb26f1b2820959edfd37528b689f34ab2a554d4c6095210a7f528409fe3b43a8b0cab89aaceba4d52109d59afc51d1e83071a395d8e98d2373d9a9e6a251ca896d5a717530ef24e55e2ea6adacc0b14f955762557e4855743a0827e42ab08da766abf98b55ea31c529438eaec52a5e7584eafd2123b8b2fec9aee862a45453a17e815ac74b10eb97a96a6135b1d44a696d58ea34316da89d7478db0c15b6920856c76ea08b54b141919897daead5f8d704dea6c561bac314a6a3a535432ea94eebb978d708b176eb54b142635b2f8ab75ab642c978c3c35c6bd6d8a24ec5618a29270cd5ea3e5a20d415f9e3470ab9386a93eab3c68f3b7b89a85e5eebd172cda0aac21f31b9d1d3711e186c962847b0c0ce8121d52cd5597d5650f167210dacd9bd6de6314548cd558a9aae1ebd3dc62d9205ecf5575387bae0711 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c409 : Batch (0x2000000000000000004080400209020000000000000000000000000, 0x22924910026100000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0x2ec5d89f9a98cac8af1767d5096109f4a98d824f4a916a2bcca9d8893b1da650a951ea7372a64deb31b9090312d2733da5d4c5484ecbd8b5b16a2bd521271d62dcc3148da0663bb8579276d97cdea2c913e4e6a623d6a545761765ad4d37319392bc47a36b554b3ca98a9d053a2a6c52829db98c1272a509547952939b9532a6c52962831da9a74a5aa654d3b6710fa589cabd52153a0a4d8b37a895314b87a7443d3a43d525b6a7731060af3588ec547941065a5b24ef37b79114849a9219be6eb6c31514e50e2834b04f31d4d1e02959b64cb6c28f46eb62b3471273b4e49693b9c94131b2d0b61b54339a9a3c9d8b316647a9c6ee614a224eeaf0afb6a5449832a555ea904a9d586152254f22b49ace6ee1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c410 : Batch (0x2000000000000000004080400009020000000000000000000000000, 0x22924910226100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1734ecb9a76a520c52d43618b99bcab9d94327630cab8dd064f39056452d045a68259a594d9dc6ee71d24e24d6227c4985dd0c3e9eb5c10d62204b313990ac5c26f15e5da0d4a3241c26f58accb69732b7219d939173a9d445d9575793845ac4408564df39bbabc585620f3595855e6d70a952a294408e41cd44c287219f271674719ea38e6a2e15093b4e42cf21a6939256b32714a632b213f5915e33d4cb09968ee144bb4bb93567895a0855ab6a50ab56455ddc57b3ee739a9896d068e4d4b0a3b391862faee52d04589739c861ce59f531af378185f8b12b247b86722ef5728f39a08abb851d15735ece8ee548ed64255c2386725b63b77a8d4cae9479c97317770a86a337a182965b5b0a9abd5658858956c2dbd6739059a25560d7c6dbd57add0676fd14218c50b5d3e018d3f5393821cf5aeaf042c8e9f93b054a35c6b8e45d68e6317f5112a2556b390deb3049c9d5213b7ecf5424ec8d8fd478a9c2cef1d5442a773859539dce4dea558861672750954fabc59b5c35d3a2bcc152c7556183390856084730507270ce418418b19ca963aaf6791b2164f5429a8fa7ed648d859ad481a36a59eb5c46d4a18254d0e171d61ba428e425287bd042cdaf215589ed052158860a832d04fd6d4a56c4a8cd825f8df2170860cdc4f63aa98189b861d65532123a2a6b653476b04a99bd441bc1769f27b04638dea5ac89e947599bc3b44aabd821f49ba7d4a79a8b8636236e12d3412be2a6b6aba8252c55895a5886b21535b28f5928e51d5779aec8463547a986785de6c8eddd4a5768f533187905da153e4ab04162ed8d88d8a55e20506a57095b24e16d40aae36b318630d0627556a554d4686f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c411 : Batch (0x2000000000000000004080000009020000000000000000000000000, 0x22924d10026100000000000000000000000000) :=
  ⟨verifyGroup 9 8 17 0x16a9356c8e92731d0c59947a18589828f50c599e636262a8d0c459271b54b0c6185668f2d3c95b13e24c5ca0d5b41a1b8476bdc26f417092d2df391879cb3d5651c67d9e2cecfa5ce454d05924743297d41a94bf1730f1391422854b519bbb48a8aec54f224c57c557e5b42e53f3728293c3d42e1058c3d56cf14a27c4eb3c1ccb1429413ca955a0b28b15658a954215a528e14f9035150512c933213af5be97e2e61e1392b351c3cddda2969f02c682f58ac3c49895282a12b2a0ac62abf708952961625f87aad9e2041874b9493e2ee8b27d0e2b447d2d0f58a945595d45c5413a332b562cf6480c19c56a7dc2294ac8b1adc54cf2bebeb0e1e31c93145575c276c557e4e42c6734b17e50458d4726a58d71479cc77565167737081a8a2a2c445952a5a5ca5923f058c3c52912c9708accdc55cfa23b4ba294b9eb26523243859337137acc3ea256c4568e5fd4c15b49b1e1e24c286af155fb8454b26825da1bf45a9472fc55a5420d5628d7ea96188dba45f8ad559c315778812a456ac457840952a3648a1da42952b1561aac648515c2958aafdfa236a119208356b259e17631eb74107d54b24638a9ce6eeab52bf42268e2ecd713944abd9256c988818d97d329594e51353098a0e8e08facd4e7373558a9cecbb2a62ad47475fbb65a0b521a94a1c548ab8447a825055ba39512b74147430e821e57d5c870d6d8f59a1bf61f0b0d7748bf17f437e9433f61e4bd5323a21ece1aee90a33bbd56a5fd2c5a9ea18ae99ccdca6847d2e2227b692cdfa141478a511f6f116a99b95deb0f618f513e2adea2acacd0dfb0f67937768a5a8d1529675bb41de9618651a95596b8ad15ab12962c522cf8ebf59303 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c412 : Batch (0x2000000000000000004080000809000000000000000000000000000, 0x22924910026120000000000000000000000000) :=
  ⟨verifyGroup 9 9 14 0x139a994b28353b796f2deb3296e10a13c852e875990bb5eb0f06f52862db57624cbb16690b556e2b5212965d84ad4d565364840850d04f266acc2e6b3a3addeaeb09155a2a19a2ed934b948bb2ac3d68635c5f6b32750d7b15a0857aad2d02f55715a0c9d370bd528e12d5276282bf2d9ead5674b888315424311652cf58dacc222a56480b3ac95a79bec9c98a957aab09f4a9274a6968daee1ef3051ab5d628f31878a10c190afc55898af4a9b252a14b2aeb2a2c845d93b1615de64cb3150860c8470cc57f2d2864d42971bacd0e429cc3dda2f49ca8c51afc2d672908bf58824c2af2eb7da6a71b14b8d8eb55ce57b410bd5b84ea52b709d66afd2610e47af4bf55c3dd215ecd146aca3cb18c1b3d14ac8b9d66a71b0a1528eb569821aeb10a1a550660d9d7aab17a1431b709730e1c3d0cb08bd2aec74757afc2b2385422eeeb55d4e724bc408952fd7a2e6931428f70d4e82304b6b546adcc506ea30498bb6b353a3cb45e8b1a9a616a8b1abaa6b56862b4bf1622fd76e12822ad26eba9c3e2b0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c413 : Batch (0x2000000000000000004080200009800000000000000000000000000, 0x22924910826120000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0xa1c545066e43e222d44dcfe2a27f4993ebd27ea0a6eb782bac5c8cd2e56e29427367a5ad58613a52c58c15262cc9b967054faf423d6a26ab53b823d6b37acb0c0cabd296c30bd87ae4fe2f482a7526b79e859c14668a8a760a2744153a9385adc5190e2851ec308b5486d162932529eacd3abd5fba425361a5861894b255b411869b8ad64a845c831d934356ddc13f43499065b4b69dcfd4a2b30b2b33b8a94117f5912694c742f652106bd0eec39ca2c5e8bd829ac5eced66fd0c1498a5599512cca0aa2bf09d49b056e162b514ac7798054a84af6f9bc6c948d623d4d9ea6e2c24a6820ba7f2de7ab3c5d2d86f5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c414 : Batch (0x2000000000000000004082000009800000000000000000000000000, 0x22924b10826120000000000000000000000000) :=
  ⟨verifyGroup 8 9 12 0x30cc12962bc4aaf6a65044e6968317a9c97f055a94a72da9a4ec2eb1622dd422850f0b150cc4da244879428b0535ca0d4a2541bea6399b42fb59a18a3cc65b150106a72d41a955627c77139a5a0dd62c29d2ac4c496d66777f2963255a29b155fd6c5f98f432725e93b0815d8ad5594dd62aca18e1b0c142ed5b0f52d4d26ed26a94943143a9a86a250424f39a9e2c5594b61d9ec218f430c93bb0cbf94b6193933b294168653bb86395693151584eec3ad870d644a926566762b6bd5f96349ec3418abf4ad8a1a2cc715aab7e96a606822976128e52eeefd12fa0856f0b4156c565af3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c415 : Batch (0x2000000000000000004080040009800000000000000000000000000, 0x22926b10826120000000000000000000000000) :=
  ⟨verifyGroup 7 7 12 0x1372cf7b5593949d9ba18ad27e24c4be826fb1bc4969419e8c0d8c0d367a0d0ce6abad9372c2ab11d55ca44a929a196dadbc42e66e54463959619459250cc1927690c956ddde218e5bcdc2528b618c72f451b0ea2c907f61947b08c92da51b1d5af12d8f127b3955a9414ae16386396e6e29426a9f35ae4296c2c37888309f2d9ac37d6c2ba3a9355ace96f3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c416 : Batch (0x2000000000000000004080000009800000000000000000000000000, 0x22926b50826120000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x58ae449ece6555d844853d5594158d319f8931b45a8c9d855996cf4b689596aae6f5b15ba18e1176ad52858aecc3598b7141a9aecc912f5d849a5e8b12aab64ab5d6039b3556b315954587a1b844dc58e9a2c78f2d37facd0ea252c118233fcdedec31664f455d4576eb7ac3c08b254c6a50959c94aab13e4a824a055e17a7155842aed42b30635d89d27d8618c45b0c5b49ba6a14e5a9f61d854a22c349162747d3fd844a86f52aec2ad2a28eadc9d3f4eafd66f115b1599ab04b78479fe7aa561830cfe7117a22e7ebf0c656410ac1ac9b4ff3d59ba4284384f250a951616931ac52a12abb55850cd44e92a2dc5b9d542c111e22d6e4848f254fea561830de3611c3590953fa7a9a8c31bc9f0bb37a1e7f0b8619fcab5fdfc2756a245765fd632c787a3d0ca9a424b4e912db6c84da055e4ea6bf0e145852a2cfec378d6d66f58d856d073f2825067e2dc4d6c6c978d2c59a82a593f09f599413faf64f5318a3153a18a9d4093f16e4fd9c29767b1dbc5a878a756f5b6491b0a5a76cf512364fd2d5053b5b5e89516ea116ec90b737906bd768245da4eb245bb145051b1db39b193ba9a0452982b314a2ac55a4c9d3884ea4d8abd2985bbb43b4d2a5166c10a17693f4e8af40893aad2ac90a53e8558b34e9a4e2bd32d84628ab9394b11b5ec9d6624ec921e59d41b0a751bc185797ac5a9cf427c2a29131aad6654448acd6e05a98d56955d81bd3ab360bd5d705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c417 : Batch (0x2000000000000000004080004009000800000000000000000000000, 0x22924910826920000000000000000000000000) :=
  ⟨verifyGroup 7 7 12 0xb6947ada1c4c5562dd66d505a4ca3aace86c387850a4cc309d1c5225451e21458a5576c127e0eee15d8e928626a754fd2751286f7b994709348ae62beb1bfc9cc3adace0b1b1662cd2250459d448dbdd6e4ec4edee3dd3ac15583ba4c5bd8c2cea34b0932cea31d14360e9645493908b3a8c3dda2b455b0421ea108b5be0cfeb36a9311660a945d2def732822cea28ac3d8703 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c418 : Batch (0x2000000000000000004080004009000000000000000000000000000, 0x22924910826920800000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x2841575b15b56cc58e0b7a5a85870f04861e7f5585f5b8a10b72faad823044855a205050c12fb5542ab63c0c2d4c3498c155861d4454a860a282ab172c181bac61922a388ebacc0861a7d47a8c6dd224ca8d2c07f98aa59a0e940bad82ab11b559c22a2eb0a112b6d8d88d72c387850b1dfa334a89120daa93f8eb458ed22cb11d2b5668566a3630adb798d82ab1462c42c5e6a149b1c5c82343ce918227aab36a866ac38182addb0f17610ebb2ac6397e1ef30c15596b030f37e8a32a222cf3a0aae06354474a5a896738682f31c229470a55871b87ae4176708b1385870f0c30c3a694b6d18630d5f63a8c163608b678a8a7c67a2d576309322d570f8195f18f370b955c0cc39516a94b9b85caac98aef170f79a86868f03868255bcdfa19a4ed3f4f860d84668836a97e8e35576eb1512a34b9a9275d8a5e4cafdfe8f1b828a5ddc5f2a651cbf1b0fe5b9da504b73b59a3b5764c4414df4128e8302ed056ef16abae1e24ec3a6a474479874fb54ad96361c9adfe8230e437d08ed65165764f8b87bcc535211d3590c18e94758d690c18edcd560913b926bb56460977b6c7697518282eeb23b4d5b183b98f3e732a24c4a3d44cac387c6caf85f79890b3d6a544544fe9f0811831ba8c760a22c282d5a8915beb16ab87c0e8616252d861facd0a955b0c5454b5dc9e1ef309d619762ec4fade5a26b479082834ba8c764e545412a33519a2827f5cd1c2e552a386ad364f5b11da8830acda948ec31e6a8c9e8208e7f9ad2c618c18e8c318705788a8cf5523342eea2d593d4e1eeb2821aa4a59e73a196f243059d82e63a7f0593fb0c5bbcc0c155dbca088f6ad463b0512967894b0d52b508ed367a0d56685c85b6a95751619fe830fa5c0eceb3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c419 : Batch (0x2000000000000000004080000009000000000000000000000000000, 0x22924914826920000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0xbd3142f556b901167f5caae062a44e586952c6518a961b160aeb15f82867987057594b2a731296b19ae06139a084ab0ea3053f4a09535466230dd7030a55bd868d809c4e54a5fc376f82b0dd67711b19e272a561bae0a7e8acb0c61bad0f18630cdb6381a26e611d61c6c5598a2958654bacfd0c3758eb87c0e7a8f0c3ae8da09f36b0727238c33f42f5d69d08dc9e0a9f07f8d88313e414fe1702a86fe2a7691164e9054f9b4a98f7368c35bdb4609da4e88339d3e46cc31fa6390640c294ff1b0b815437fa189dc0c818a9d045b93914b41618a55ed2e0aebb383c6a614a40c295864e57b0549d2edeeb058ea30520b0f8dd0cee1ee4749babc3395167a960b1b0b726a4754ac321e14a9306939a7433e2ece50454ebb519baf60aeb2a2878a0aae624d5d7030f723a4dd5e0febd2a68eb3d4b058d89d8b74fa1ea382968267087d656da89266e51caed4428e5ba5e2ecf05758a5d9cc1a1e0c36fb1cde06890b7d658640c62c148191d82d0e3630d5302958643edb0549cdc41493a59031262971d5b819d2c506db6361c166f6f759dee63f42de3176fbbd64a8951b48a10c3a885eb34324f5b8d92709cdbd574b0c362d4ca98b715d4e8559fd06bd16ec587d6c46cc6ce586093879c57a31b394d5833775c149b95975859ca0db696eb87c0e7ab30f71598e8af5e855a45662b31d61c16361862cf278ed048e9834b22afd29650e1e4753b4c6a6ed24e30eb646c2744ed65029360c16162c4668cd9bb0c9ac1455898c44566c6ed2862747abd66c3e06bf (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c420 : Batch (0x2000000000000000100088004009400000000000000000000000000, 0x26924910006100000000000000000000000000) :=
  ⟨verifyGroup 7 6 10 0xc50c14aafc23cbf55b0c5b85694355aed7e56d671b1662cc5ae8e8b5096b4182ed1ead1de30d1ea10899ea8e1fc4492eb6b355bcc619067785fe762cf47b1bbc25f7d12b4dc08835dd6d66eb1e6236c3286ab9b8a1112c109ed1c3f87f66aac9ab32fc4497e1534741aeeb623c890ab5898a25c50a7d9ab30875593331afddee3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c421 : Batch (0x2000000000000000100088004009000000000000000000000000000, 0x26924910006500000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x45c0c141adb8d7635d96286e91763a5969924227b43749a63aab27a5441e597574f85d9529512765ba47189e9e5962ec549373cb2eee9fa6903041b8d762d4c565cf47198a31596e9a0881c84628c565ba63aa50fe5b9434dc39877498a955b2e3a1970346c152ab658799ed0e6ab105bd0d661ff4d2c4559674d6866315a0f3355890315a5ad0e3a7165b3c2b58e5d8ad5b8c118256c85562baa8c84ea0ef9ea7c2ee42304abb167b1d060aadde598c510ebb28855966c13144a98a50aed3f414c850aac236979e566c51521275b5988771b1c2dc6f298955084f63650dc6ef3caed4a236b311e548a959aac5584bbbd1b59b0422d425988b71b1c4a8eb47941484f21d65512b4d2863bd2b5950aed62f31663c937908a95f93355cabd1c5d87f9448ad6465cf50b431e616faecdd6e3fd8b410cd558835b8ae9158a3fc9998d9ea15534d2fe2cca1b989bd0547b189bd36362d290d1c8d82ccf2cbaf8ffae8ab156e3abcf687354c899d445f98e5ad0c8d9524ccac9666791b5ad0c99dbefe1ae50cd746952b2535431a95128f71566d267cdc42916479350f28b3889354b2d6250d2108dd0d664cd436ba54485568dcdc3c91e4de361e4e32d347a18499e43ca2c4793220cf297628952c552cb52b0c97a3615a96c6e6e5f51d17e65d76665a57507965c0c9bbce8e56c16257bdc0c31c2bf7f63b2eeb33a0890cd47982fd8f335d822efe632fa931334eaa33709f3cbfd975d1752aebfa08992d4b117f33ae8cba8c7686284d71ae8b013d7e9399aec569334a88f116182c758a4d7e182a509d478fab13cb2e76e1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c422 : Batch (0x2000000000000000100080004009000000000000000000000000000, 0x2692c910006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1175b718e36a8a9b8c32e8638cfec32b6938cd4f686f3559431c6d516235d16c323645435495369045aebb916686b9de4d73265908eb14a1c59ac3038e4e8626b438dbb5d2ab0cd182eb7694d50c62d6ceb29b1b618608932c6835b1864bd2256e83352a34d79a866e27d5b28e2fd27adb549b895a38d53beb613ec33b477aaea6eb4ec5359a4dd4d25c29acd93aaed60ab9bbbeb6f396c2470947385961d24d596ab0e9558a3cd5962854a9f0e9a691b5091b5fb5ca8a9a4d63630461a3c41ab556f316e508a1039873c5ba55ac71621c5828f02d4974338b2d5622c2faad1522b710a8dde6a22e2b635fbb428d8a30e3628c49b1c61c6d42e19bc0c368bb4f830cfeb13852a30c99b5c5d85da7eb6e309ed5e862553d93b2d5613ba8dcc51dc24a8b5ccd077f1862fae12fe955dad451d8629499d7e9a5baac2ecb5a9862dade6e32a62767ba951d5493b55b2e5a30c055a0d52e96188f48636d778943196506bb031169dcb44b4f3a8865a2e2aa319e30496b0d4225ac36b896b3c47952b565a5415671cee5a11d54b0e66574b88cbbf8cb51aae06e91822a33b659e62fb5b1e638ea75db58f3142e32061e6b7bebb4a39519d8cb33eb735b0c866eff (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c423 : Batch (0x2000000000000000100080000109000000000000000000000000000, 0x26924914006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2e42feb4af6a71b1622c68629428329498bf55adc4cd43ae9332d729a6af63b0f03362a8b5fbb452861b357e1598e8cd45afdce27a38d9ac3236e70baccd9671cb622f719612d5ab0ca562843dc72d1c69dcd57a32d2706bad65abd065c3e7a16f0f96b1622236cb4a5da052aa66614a8dd0686ab0e39981c556e30b92ad4acba1c3e3aff1ce29b0f628a38bda8cde6a5b435e1eb715787b14738a6cdcabb9d9a51c4fe8e51c51d56b93fdcca3cdd7b35888a54452928694929a69473345c89173ca66b377696119b530ab5868e3145b58b11a9b0c6582dedb53668cb18256aac47afd72ed2b2286d726f115bc3c628a9cdd8615356afd9ae78ac0c51dd62a2b4ab4ef1479b87f759df412ae5fe6e77afc2aca515155d8d5a2fd5185b9e6a5052d147559cf3509ad6d0b5ebbc559ce2fc5faf45fb9e6b03668ef0eb196ffa0c3c598ef5ecd461887bad7a0b77fb8e232d62851e06c32aee71d654c9eb9e07118a8b49438ac0ca1943819438d85cc0c254bf0d532b19aaad2d15113e41da49a9c44dea22fe867f818a1afabf85b9ddb090e70b3678a1943ac9c6a55ec761e23ad723a16ad78db0c6182d5873341badfe0baaf5074d4a430cad4c871adccf13ec352c5418b9f8565734345b8d86054edb8d2153552b8c52ab42ac534d2a571a3d7a2b25bab4bd5fc7616f1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c424 : Batch (0x2000000000000000100080001029000000000000000000000000000, 0x26924914106100000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x628a3af6422fc2e516bb15f3f976c315a3245685cab556bd5f94318b5b97d062a2a29f052aee867928e2b456a5c61a66872115a2d5861574309961c6d7abf8ec3c24e5fdf58a13e5355227ea95caf6422dc9d94779a8cbe84ed5aa52fe82c915a528a52fe8216b56d4b4714b6714721172bfa6af65a20cbf12f4fb0c6295a0ad5fcbc2e6cf61a08b99aaf40c7adaf65e574b1ababda1c3c2e4a1946a56393f1164d628a510ab90c316e5f415ebcc52827f5b5edd58a50451a955ac98a8295560f2a556b24568a1969a9c56cebd04293ebd5c89f2f4b956c842f62a2f58630cbd5cafe3b0b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c425 : Batch (0x2000000000000000100081000029000000000000000000000000000, 0x26924915106100000000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x324a1dd4969de24f2d79cf454c506769f1354fcf5921929f1430b4dde869f1b6833d7f93f0c9a0cf5e6ad17e3bca9aba54c4c92250de75da0b24a3a362af751fe63ddf5da1c3e7a3dc14353b0e14a995b7b85b997617796d4ec5dbbc9dbdd3ec927625c54d4b851ac52ade29592f736c465a21e9f0a1aee1ef314a3dd425989ba853ec30ada2dee1eea15f97614af70e265bad5ac99ab141435b9a89f13f5b9682b7354b51671648214a09b66ac977877b2455c3c14156b1d93150ad4c838cdd561870b1374faae1e26eab0e2518a0c2d8ead64cd4ba8b5cfe2a2858b2d79b3451d535d94609990aac0b13aab592a3758a52ec56a8c4391210e9742d72ab798c550c2fe5a186c525a7164d6dee2b50f2ac9688ad0c8955bcd6621e970b756852d9c4cc858ac92761c4b99a87f3256eeb12d4b9371c556f30b6dc58a4b5560559b6da96ab45696ec564bdd3ed5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c426 : Batch (0x2000000000000000100080000029000000000000000000000000000, 0x26925915106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x97c3c43d5664b342a5920a54bcb43197ec311b5494a14620d86a59a84199654a965ac96289d14ac514a8913a9aa7b4114a2951211697272294b2ab5ccb5aaf7064a94fa43e6a30c4bacc5044590b3555ae59a0a57b830d52f7968add1d339eb258af327a2e42ad733d113459684e9163de5a8909da6f2d4bae5aa14687a5c1977513b54bde5a1c4969b49d97c5ad535f9eb258aff18a2a7632733726eb526f0f5e865d0454d6397cdd922f4b78a52f6835305aafcda17f635e85fd745fababd87d0dde066aad1ba0c9c648ab4f8a30895caad7b331759f85cb3466e1e8656d920a3adcfe5b0b16717697d6e7a0abaaecf631de2ae233304fae6b72fa0811773ac873ad85cd65870b09f50852bbc4fae4f2bb0e25654a1fc9f66864a2c2cd9b5b5682f6b321448a11173510ea55caae870f7985eaac5856f17ab0e16a72d062d75924fd5796864ab5164fd7b752820f343141a1c3c65acf2d4f88eb14287753cc3c88cb57a0d75c82b5575f6495f175a0aaf8f87d0d173d16b51475ada56d6d5858b539bc85ff15 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c427 : Batch (0x2000000000000000100080000809000000000000000000000000000, 0x26924914126100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x35642059af6b2bf8ec6c476c6eb18a50d764cc6ad1c2fb694cc0f2955ed66863568f85052d0cf20bdb3d0d5615b5caadab3d8a9152b62e45cd6d7b4119755941b38abb5c9c8792daccdc25b4d9bc6e22f319218ac924e3b41b4e6d5a9aac2735396ace36f70bf6a943ae83171b1b2829ccb6a6139a9994a29455094732c85da14abd052a557a0bdba8bda98aed9c5ed86861d44aac8e841e1d334391d132bb2ac585465dae6c6bf1634e575a38a0ab343156acd1f0a51c2ad8b5c9ab435fc3c066df5da89ac8b7acf59163ac865ecf632fe664bee5ecebbb0d4e822c7395d4a9e14bfa3cb62a2a6eb052d6642bb096d36c625b39a992147686a31c26485db842ecdf2d628c512d62addaa156f72c66870f4318a475aa85096b2556535766fc2a242adaa2dc70aec5297217695ceaf62a2b2951677594620d773317db18b7315ee2821524b29b16b35396d842bb436a91513b431527f3e81ac3faad46bd5c89928c4a8855e92d5091d5aa4dc2bf78c2c558ab5d9964b51125a0993ccf61ef30eb9e8a127a8da95762ed7ec9628968a9cb5465885fcd5930b12d448a1a5cc99ebcd9a26b7518ac9163a68935faccad89dacd2a11236d062aab143122bf8a9639a94750e1e0ab4a96949cec28caba6d4e5b0b21e113418a82770f59cf66a12aab1664f8ab518449534ac467a7996bac113154b53d5589313ab72ad924d48dcf61ef35e9610fac146c5d956f319a6b9565353b11e4f8a9a2a5c4e39351458a776949d0d9626a51f56a12ade73717626f5b79859d71a6d1c35d1259c7bd36c35385cb5db09 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c428 : Batch (0x2000000000000000100080000009000000000000000000000000000, 0x26924914926100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2ec2f592c5176b52822f4cbad84f94665b2464cf6ba4b450d96a5176b5b0c542dd35668bd26e8b277592c2649619bd1e2a2e40ed75a383c8411aa2e82c92820328e35d45a8c27516b764b149a96e978ad15f4aa7d9225a8754c8aadd56bd84bac9689912b2d62899a8f0b28eff8a885d34a0cd44593e36b34256822565a1664fa559b1119a8590bad90b4f45b8b78488985af4a19fe163474b4b1963a3a4f7385ab68315558ab023cd2ab56cd42ae6acd16e0939ba2c9eaddd6c526a2ad9a0a59eb0c54916a362c447fa8e171adc44ff9e851b1485d64ac856bfeba42c4fee75d359591ff5d2b26bbfa54558bd4289115a17cd69526d6e822ad3d4445696b458b755bfebf1564bcc13f90c55e624cab0ab4a8a1bfe2af30b1cd52a27cb716e3556bae12147b9a5417fb5c9de7091e6485c23cc9dc6c54e36b0a133db9aceff2a62fc5aae63a22c6154a892761757a95908566df478ac2e5a0c99092150d96ff0f31d7513f947197438a8bf0b3a156256b24799d67f15a50ca3e645fe875d54542719ac266eed23a1271d9988e956eb6491d1438ec6d86147798f3baa8c9a935b689ad868e4ecaeab733a688db0c5755b99a36bba9c85fef1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c429 : Batch (0x2000000000000004000080400129000000000000000000000000000, 0x126924910006100000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0x8d45a5c4eacc09139ace76b711d59aac4bc9caccb78d69f5bb149a94a1fd6a27f378e891237379c8c520c488fe508a562cdd521ccab13f9a95b15b2e96e36a50b6cfe6f1d15246d4b39459394bc316732d50c9f93facc6c2ad1a46d6a0d33546d4a11b9b8439fcd6e35b4fb0cb088dc742149d3fb5d6646c9bc7447cec23d52236d73cc454a27c9a93f4fa0c544fe4b496a4d6eb30f2468a93093938b15d6bd16a11b4fbad522a556049cdd166713a9f5887fad45491b475394fb0c0da6f4fac54acb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c430 : Batch (0x2000000000000004000080404029000000000000000000000000000, 0x126924910106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x314628c5b5855ab6d7b0cb432d625a5598dcd496935065aae9b3387a3a2dc5b8955a952c30c354a3ac518a3156e911335d84ceae4ce9b59619375ba845d82352b5b4ce6a2856eb175897aee8eac40bab73165e91599331760bd6ec511a2dd8a31442a3586a10e635d0a2557623c998fabb0de9f65ac54b512764d686b093b15733a68559e6b61864bede8b25412fafd6e5b6112f4ccdb4d529351770f122b70c54d4b0cb6b65f0d53fa55664b45896152d6c419332c5969f1865b84ecb4beb313565c0dd741 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c431 : Batch (0x2000000000000004000080400029000000000000000000000000000, 0x126924914106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x17a8f0832454a4b852d0ccb08852cb5354eb0c2959214352b266b09091a6939598bd52c744e429592a08439cd658651c558aba3cd612a11116489993329593514e5860a564b14284a55a5933584a549ca2a9d84fb0cbb0d652d44529865dce66622ad716a52b2c1b51a4fc9f52aee6a2221775b618bb1524ed76cb52cd405dc46da9f8a82ed5788a7e772d14a2ed3e4b496d5c25def818886b176a5a8ccd8a4e42236d14acb62c5413ec9c4cec6196b282abab6c3151b88c311552c95593f29577331337b899bde8205d5d96264cadcccb9cee22a5a88adaac65ac42df11adaee13354abfc4eca6cde6a5655f9c823d62bb13335af457d92998c98daa49995751ee65845766771adcd6220d1b2711a2d4cad884d6e6f3528b2f26a831865582c4d6bb0c958aa6fe624cad7cc4da45da3535b3ccea22dd472b630d6f371535d85d93fb0909a9d7d1a0e29f5bcb4516a23171b303539ccbc8d976534152d55bb241e6feb3dc6a2176626ce3ed442466eb79cccd422dc9fa445b89596a842a4564baa18d91d4b6be23a8de04378acc6cbaa1c4ce48e88b4748e95391238649f4a9a3628cb2bd9c8652d4b70ee9c8771e495998b3a5430d4b0f979745b9768d5084bea6c3166d509d5ec740baa9288a96a8bd2dec2c90a38e8b58d84be6f1b2ee2df47333591d0b34ac6c54ccc6f3938d448da3a09d8d9e49159846e1ec325ed55489d11ad514a29516469842ddaa915ed058aeb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c432 : Batch (0x2000000000000004000081000029000000000000000000000000000, 0x126924d10006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x35d7ec518a25aa14f95312ecd5889a8bad4e5aa124e5cc50cd6862a6c55dc3d4a32cb4903afab45d8cb2b6bb56c5421d4a12ead5887113f3691d8aa3572cd55bfc2965a658cb09f9ac3e862954d033cd59aabad8adb1456d9aab18b2d7b88ea942949550874a94952cea643e36c5759591564a69b3708d5f94d9b852b165b4721e2cf0fba8b3948bb2c44fd7c2ed3e212acbac3e5b530abcd49ad1d561571822c4e36965cd61f43162116d750856687352b25656db7cde1f1b7ab0c2ef153364e49c183b3cd53e49f16bb879294d460846b353eab2ba889299f95925c66aae6f2db593f2870f25a19c9ad0c5f5866bcddea26e46b0c588feb31664dc36ae51a9f66aaeb61728d05ccd4daf50a5618a54fb142b383618c5a3c3e36f304febf437f890d4dd6242ff2429abad3e1cc908735b93b55bac0fa9f58956a5778ab14193935759274b5e69526e47496a2ca114a4d516eb12af3a0ab62a2435b2d6f3135369c4485fe9f055a5ce23fd3e1c5dead0a0cd5421eebf0ff51a5d5a1e42b7354b5ee7155855a854a95668bb186a514221d5a25ac352bdc9a88710f5312e25ca149b2d5aeb0bb22aa311b3b9689790851ab4186a5ada0dee9f1fe4d6e61b542488a35f81fd86a525a24ea5a0bfc9abad769511613abfa1d962ee1fca0ddcf2bb5284b53b3fa941c42a68736a5d96ad75bbd8ac9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c433 : Batch (0x2000000000000004000080000029000000000000000000000000000, 0x126925d10006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x3ad8a545419ac0c3355618b5b6185a956cd4c84d55a87bad7aff1432675f2d232ebea9c3dff1d04fc844d6a21335390c7556237219b840e3aa5121ad921669271171d52aac9495b0ab18783ada5e433708f559861e7516a8bb1424ee82d5529299fcb5fe0952a56279957153b8db4ff6ad442be953bed21756abaea60c5c5b56b74103beeb3314d2bf3599da68225e59e6735a8c742eebb2ae256b6c1799430b3dd6ee50e3b53618ab2a624f47adaccb38a1e2ea654eee2ccb8d1eb6c10a13be8e56e36eb6ac861ef504acce825648ed0cb382ad8256717675d9270b334927bf8b9c5aee86132f5add04324add3535a1c85e626f2116e5cd042a70f9090f15387ae682bd819330bda9cb48ed0c2eea617a32464e258b6b15b9a93532d6a4d543619bc84286ab6589d9ac55e5ac550ca1cd53e2ec20d1aab24e28662ccca1cd6ea7919a49d4a49d432d4a93554cab9574345d05ff1518a1564d70ab35e9351662535355890d4cb36ac3dd6277412a603ea5d3ec32b230d93451561561a4bd62a95933badcb5ee22c529469511619b375caac3361e4cc9555d6419b2d5582952ac364d15e64ec9d8b7bfbac2565a4cc4a94b370794a96256ceb5cd059a4b53314d56daf3726a958aaac669879b85eb345dd7c559aaa999841953afa3515968a32dc9983dea333ad92d2fa9427c5dabea596c558ac915d486b656e6e176a91725da7c758ebc5cb6a622b5b13e079ada1d4abb99c3dff11 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c434 : Batch (0x2000000000000004000080002809000000000000000000000000000, 0x126924910026100000000000000000000000000) :=
  ⟨verifyGroup 8 7 12 0x96aac62b242e52d558c564ca42259215abb3253755d0446d6a12dadd1c908a3cb6b74b5794b2f48d859c6e6e59cafd6c90a5b77a5ad44b45da958ac9708b6d6c9c828cab96d6c2f55955c6edf376bc44598af13eb3282bd1663d516c1a5894d2ca195b2dd7a286ad8ed04908955985cc441ae9f88e4c52add7a60cdd5624c097a5bb51a8b2dc528a5369da5eaac24d4a3b556951164383b99576c564c243363a5c8cd2e4adb150e52c8b121a592d275987ac851b0a18a536bf6124252ac91371ce1252e4ebd22a8495b1ab435c890bd52759b05562422cdeb4b13ea1aee7308f94c9d770f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c435 : Batch (0x2000000000000004000080000809000000000000000000000000000, 0x126924912026100000000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x286bb0c500f35344aceeb2d02dccb5b9da372175b54315920af62b245be76ab05ed2d5e2fdc2b38dbdc315922733325a88cec2b4d794831697299389ad066611ea518a9ac4676c965bf42b57e475da053c1ab415ac5ad88f1627db9a9464cc196a3b536488eab4ed09a929162bb98d4afd0b152c755a15a15a5da0eeea562b268623aad3b40ada2d5ac552b24a58c53257e484324c6c1129a9a86a587aec4d4429bc930e65a4a9c75359d96c2a73b8ea6abb5e89915ba0a4c4a95943d26bd126b75facc4859223b372524d521a18c159c3dda49c87cdc9bc5421c506d273a186928224442ab4da9f59cd44eed217339acca2d0eb25d45dedf410fea6ceea71d5eaae362a6e12a62771d175a9a6b7316b35e6a22474acc2b31ba0ab63b3716654ca5a08bb2a6d788cb5562ac62556b34a42af3b59a948883cacd4b2d0ad0975cacc568329e56753a0b14ac84face763476fa5cd61ebd1598d89daae6da9855cb4558f33509f2ae2210f384b2939aa557a176cb20c15acb9790f9da3626e11e234e27970abc38b2ee60a0d7703290e32d12d578775e9e452a56a69362b25d709 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c436 : Batch (0x2000000000000004000080004009000020000000000000000000000, 0x126924910826100000000000000000000000000) :=
  ⟨verifyGroup 9 7 14 0x18709135589218ec0c35e524863ab502e676e18188e8b12ddab035f84ec4e966ce5a43fae687030fda5903908eb3f4a3c0e6ac31861fd623354381935334b77ebcd57410529daeb18258696adbce1238455861cfcb8d2eb6f37ecb446d6e3144e952e112a418d75b8bb62bac52cd72b66b996a235dd31b968b10856baac0f2e1a0841b84b14ea8a27c551aeb155d0c32d620d7b3d2c748d55d8c12adaf5ba894ba0bac32c37932b14a8a52e34335c1ad2a91a88bf32dd31b93858ceca3c0c56ed624f41103bfd46c29d28640ca0d2c93d868e197276baacc696919628e6342d85d25fc5fee781848c5a8c6e6a57ca89430bbb6b2e373b0cba8c9e3b0511d97a5a24eb11571953b35082b2e76a99535665e93e4475aba56e363ce4e50ca5ab31b9ae061235435418ed2859ac749391b14b61a766a194d54ac1425ab9af8a9cb53541a84828ed16e8dc165e33ced3f459d7f4ac166a2d32720aa919e76cd63a9101e5d70515375cb6be03fa4eeb828a9bae5b5f2089dda450cfeb98eac6a232cb726a81996ab54c979439ab0c9a858ae68625f2dadbcc49e9624f052064ee9b1da18ab94779cb6b6d5a08ad830de76dabd2c608cb67cec5a897112a53f861a94cb2835b2883c9fc30cf28560df43b5d75313b23b438194b18b43618b779ae4bb93bb785dbb6a62ecb7adc6c55d7f179abae6ce40cc1a1947142be994a8bcc758e71badb56430f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c437 : Batch (0x2000000000000004000080004009000000004000000000000000000, 0x126924910826100020000000000000000000000) :=
  ⟨verifyGroup 9 7 13 0x176f3848ff236664266a42475cb48ab13331158d8cf4266a2b35196e7430e3696e2e6e8f08acccfd878c11c2c3798eb2b24ced30f18238586f31d630e1e30484b0de659061bfde771ce8c1115a0ccc79c8716177610bb84bcc43d7621f5182ccc8490982cd430e0615ecd7e8af30479b0e123f475d465a157519984695eab304ac88da890570b0e373747a8461849956485aa76c0c999338ab0e1e2c4d51da07358c1583335dafc448b150dfa0ffa0d0ca8c6e0a46cbf16211e3047d49ac6a22c683055d83060a1ff151827ecd68741206384fb21a392111ac313f1b1629abfc27646d872d416a2909f418252d4452d05622c4938b952d05fe304998574f907510b4d0e6a106473f6674161a3e1ecb06193f9bc6e0a1870f1db2d2b22ec56e4eb175839ac403a6511e7358b055e2ad030aba5cb41575b75c9d0705a8881dbc146c37e8bb7fcb449d0f16993d0d9681c149992718657ccdfa4de062ed2d7fc5682236798c170cdc9a8bb176eb76c3c16152cd5862ac50556670a18d9fd76112ed3856aff908ab3043053230562c3142284c16193532c5d92737b05630517e3ad42064cb58bb612d7 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c438 : Batch (0x2000000000000004000080004009000001000000000000000000000, 0x126924910826100020004000000000000000000) :=
  ⟨verifyGroup 7 8 11 0x3a4386672d4a446dae1af1b948bb1af1b0d78db2e3a2ec61aad3f1569db2e5a23ad714d55b2e6eff09fb5e52385218e92159cd708b4bbb57e4fc588eb6b94dc58b4ac34b9fca450c866f0325a0cb97ccc52c6c2d27fb2d631da89530ed8dd6c32e36eb90c3c5f83eb2dc229ac504fb558a8f11d5b986bf07d11a0de4142869194ee0cae93ea95620d2c30deb138b2ea305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c439 : Batch (0x2000000000000004000080004009000000080000000000000000000, 0x126924910826100021004000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x55b0606212c104b9158911b09adb0de6a10ff798f345b145456a4182ae6a26b71bfc1430d5683509032071d186456064d612ab23699893bcd764549ac27270f5c879a8c60860c0dd23cc8ac0d72ab10954535558b514a4994e36c39ba3c4158630cab4485abcc2d53ac12860aba0bfe66c3419213b444bcc40ca15b8a35ab142c51b8290979b04c48c5998ab1571b84852cd60a46e06c39bb5c4edfa0c147a14206c110360ba50a713f47f84cc0d8640ca8bfd728d0ff76cb44d4a6cde067e8b913a897fd05562c423a6942962ab1062868374ae4505622429dae4b152bfc3051e12e274f28d5c83e88310a8990974449213e9e54ac38789a9c2a50a58d9bc5d90f2a27d2254a2d0671e676546661e64e18ac1116104511c26f60a94da2342c4d2a51761bd6210ab13054a1d0384a2c1529b66a8f14111e58cd582ab2660d2a5b0879588ff282ab18655d82a5368710d214a4db4d042bce35113b1570346ec21628f388746095e1c5566d9aa760acb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c440 : Batch (0x2000000000000004000080004009000000000000000000000000000, 0x126924910826100021084000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x2c484b0c5ba0c90847b2e82828c5d9ccb0b165b057f1d1d60ff58a3c9765c3c49894adceb418b5046a966a8f16aa365b5ca090a9fa0a32e5e565154748d88ebdc4df16eb11d4193761cfe9729b88bf06bb0d7ea11c249865a5d7225c35e0a8f61a949b89ba8423d42f38495751c20b7baecdc3fed343a0aae6a14a32d5614acba08b0d4d419bb042dd4a559412aeaeac2b52825052f753cc54ba85bcdd4255bae426d206156d51351b4fec107779b0d4243cc316f030c350bcd8a21eb94a430e0a43c30e122125d82db5421870f5ccd48789d4a461c24679827f162fd50894bf40af098790910961c3c62186a139cd5722bc578a152b0d8b37478af3fc0fdb9d2de6831218194657cdc909218d88da95761f4835bc3c11b48cdd6e11d81add825d93516e58460d454b1b61c145b9761fb4b0bb46c6d86ab6b88294245449d0d622b705558a104ca85af05455871b2529f9aa5cd868285b982d5296c3a08938791d22ac36bc0d7e2064d5c227586bf162182a547506132af1c26090346d86a56b858a64287358da9577050c3468c12e45dbfca191a1e5ae2434341b0d4a3fc67d0c29438a4d1a67135a099e9158c3d968b (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c441 : Batch (0x2000000000000004000080000009020000000000000000000000000, 0x126924914826100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0xf72664b4266ab58c3e76fd1097b94722a42446aad3ecd316062fd3526a5fd0c368a512dacaad53337eb0c5597240d6a0a116650a768584a07359ba5aed0a36ba1e0b59aa3cda30d2d03f54a9358c3d16296fd4b4ab0fd45956295630f4f85a95616a7752b3452b145598a35cc54b56b1125a5066afd10604199e86a555c7552ff1624193387851a87356b828586b511e6089761a945fac4da4748eb0c46d4221437a851e11a7111b9ca8526b126a4de3a8309aa068db0d4a2955ed7458589af2f2762c53b271626ba5a2c64e47458858a763727b89147e91b1bd6201bc9d4b4367822d4b1b26e7323a56d068f619b42642ad0645a947e8a1a4c146d29931a15af3559858cbc518b14e8af0c3529e5ff2713b96858bfe4e4746189d46d5e58c9ee2451da3158623460bb4469114eb3d5e0c6cf079a3bfc50d9eb32362368b47b0c9388d6184788349a359ec15284288524a85626d1fa1fe63528a52bcc14691b30660d1e1088558d845591b4794341a3805aa57f8b13887fa958a7715621455a34d21070308b6188357bfd4a2fb8cd53e11aaf09f3590646aac1333ba355e27dd6b10931129f46841a341d74146c74ca1fa850833388ea24d68d55b0c43c44ab62f8f461c0dfe1862be369f1664ce970f8888f024cca194a2771f4ce8d0a9c74ca11a49c084784e8511a65a08329f6a26f58a955305 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c442 : Batch (0x2000000000000004000080200009000000000000000000000000000, 0x126924914826120000000000000000000000000) :=
  ⟨verifyGroup 8 8 12 0x9f084d0e6a99c1459a5217aab99c3c998ffa98ff1ff33829ce830cd1d697a536759890ced7e3349da5e94acc628bd6697f431295b8b720abf1125f8499fd66bda091541439afd86d72f873acc3ad666baf413abd6bafd076d22276861b5d7e2fc5e85ac45d6cda08c34242ce873b7385bacc5eccc7f8fd6bca413e5d62a2b2187ae4628ad5e915152b513ec12224ce0a9aaf5562370513382a8e910566e36d9aa7d8622a54eff3b2422ad9b0f5f830d173546c5b8ec5f893126bf5e882d2d866b6b888b143ad8a8ac845e97f1d76dbd8b4db6973514b7f8bd75ccd062a215705b0855af642eb173a886bc24b7a7f05acc6c90a6a415d64d45a53f4784d2ca5915147ccc16de189666a305978eb4564260ca88c9d455a456e36f17a29563479aced6737 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c443 : Batch (0x2000000000000004000080000009000000000000000000000000000, 0x126924b14826120000000000000000000000000) :=
  ⟨verifyGroup 9 9 13 0x11d11d62c14bf16a295fad7096c451d7f8c0a3c17e8d55c760abd0bd4ce0a23a548c12a51a474595ec157e0870de5eccd4aff15b5ec15ae0bd1325592d88ad5aeff0fe6291d5e97724d3e54d7e1fc2866b3715611a7f52a2c27e8f9a88f938a89fe6ebd6bc1586485372421fe6ea125af70913c8c3429513f83cb0d8a33c5666a7f0c33fd6c9a47429586d7171a38c54d6b23276f32777a8cdc9387f6bd6cbe27455a4e16467aacc6910a8cdc379269f5eabc5f96a4757ac338c15671b056d4d2e54e1e3149a98abdad89aa5a87af5ae23aa50b38e98ac314b41883468295670f62af66e1531d26a10f5eb164218a5ed2e3a837f896d4c044cb4babd55db42de4e14b276182c64e9d3142e638cd42dec3274faf68e2dc5b9b4b5314a889d93f6f18b1b97a4ebd87d6c1fd665856e27c57c59cbc20ec327ad87f58a744191d5baad7ad704d4fea514ac5479ae142c319e8f548274deada8c4e4cac30ab418aba9b5d7a0a0941369756e9d11b1531d52b0c46c4b507513f82a2b6c3eb72f2971d5baf45293a13a7149848a5ca506f1227144a756e46d1d2829c99586c559cde0aeb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c444 : Batch (0x2000000000000000800080204009000000000000000000000000000, 0x4126924910006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0x5bdb4cb54432ea22fe8b090c3a0870d761f150c39f8cb142235874d8ac6c5dd5da18b13b460d062b3313f5054a5068e0836397ea115663858bfd96a5a88b0dbc5b4bfd76de3153f51ec2e90608db5db0961a3d0430ca5a684ea96fe1dac118a335434dc294d0cb58bac51ddac1b0d460a0d556d442e5d6196ed74879d2c61ba6de1d2830c12dac374a3e8eab08f5588da7ede296a2294295e66bdbc5b54b47d1d862fddaa10a5a889f18f51183475596d19a4115dc0a656211aab30ab8ac5db0584cd4264a3b2eba17f351062879365d74c618557c5df0b5976cd414365ccf1635e7627f0a1c33326b51bbd74f251d5342451e5c6196e3a55652d510b16bd860a630e99a8ed30eda79758b50c4b2cf219639d4d82ed51457687418a8f32a31b1c23cd8e24d83432a23b5d216ec1055d66a34ba1a0cc88319af43c290575870d762acb52c8455943a992f12152d0ebe2669fa5ca38ed35ea6ebb09332a73fac876ab4354b730dd6a12ce5886a9e777528e91ab6175aaea20d556a5c14743a5a84a58a35b43555b775288f75aae6a1fa2df595a70231c41a84c3d1d2e16ac51430975d2c30c65ab4478cb56a94eb558b718eab1862ea1420d47a5a5c629862aca966bad43512a62d4b7b5e973fa697d28e2c6eda997b908a9865bb6868b2863b57e6dc2d8440d362b29 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c445 : Batch (0x2000000000000000800281004009000000000000000000000000000, 0x4126924b10006100000000000000000000000000) :=
  ⟨verifyGroup 8 6 12 0xab25ec31421d70520b71b6876adc6185ba242ddc68d8294b4fceb76db6b3210acac51e0fad55f8b1156ed50865abcb73ac196eda1b060b452b60bfb0ed343171b1d6c3fd454a2e42e5575b7593f14dacdbc799d75128f431422a33f528b8d7cb7d65837f15613ec9b1b599f9515f465a0b7152d6f3a3b4f31e62a28b6ae0c5f8f315743b8862996a5a8a470a0af61a84ac905b8d6c56865ac60a186b955baedb35 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c446 : Batch (0x2000000000000000800081004009000000000000000000000000000, 0x4126b24b10006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0xed1d679d147596e6a8eb6183adaea179d04be8eb0ed5fe16c250c5c8c722d2ef319e35e5eeb0a1b0dc6bf075d06c6171aca06a2abb68ad5442c28148d2c286c371afc35d1a35dd656de6a1a6ca41d6a1a88a1172d514265bb4559423ce82ada28c52a36f21e3160a2ac57bbddb5b3a4606b64ecb893b97d6f22182ef193adae743c2d06ba41461a5c17eabad82860b5b04bd9c6b8b1c1cfeb74361b8ca0855ae441b1c55b0d2e22c2dd86830dad79fbccac92f2c281a880d7bdcbc56d85161fd2b51a98d718a87cbc87daeb630de6ebb6c84284ab2e6d61aae39d8eb16958dd63ac67867dc532b19dba6e612fb1b5c2c4c3718c31630575ba6b6414536b6e3050a9586f32a2186af09557ac60aebb38f329a5fcc6a7769a3921105c4b0771ada5cb898118e9dda68e60cc1dc6b6a5a185fd6ced14badc1458e8e2945faac5fb545753e5469ac3adb8c61852d445cd054256ca5a94c155bcc54541878b7e256b58cf3b9861ba4559af05adbaf3a3cc5660a79d6c17eeda18d5719e78319e16fb8d2c678c74d758a352de691142a1d070a2b6c318657563a38c302ad3f4361a5eb6e318e30d7227c30d42b911eab4bbcc618cb56830d1ab182847b0c11a8130dd2b955baedb3515b679da2dcb1051a7d8ad51960a54fb14acd36b6c371843d86584896ab14306c635ca3ac69729aabadcd458d86182d70c1b5d1e6a950c3b6857b0d35418b5d1e1e813bdd63aca692e5094d3356d5594775dac1069f6396230dd6534a6b5d575b15a12961995421875b1864d6da8d55d2de72d (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c447 : Batch (0x2000000000000000800080404009000000000000000000000000000, 0x4126925b10006100000000000000000000000000) :=
  ⟨verifyGroup 9 9 16 0x38d62294adac4adbae7e286c31874d8dbc4618c38d861a9430d530f0e431552295af5b788c1186a502967f8d8da7dd3592b68d8a559c8da869a3c51b748c52ac76b04bb90f7f86098aeb48d370a4fca2bac315ae16347bb5820ee9d52c6ec35113e2c6e31d6142b7236c352b5eb654c535821d68d13eb7adb5dd22dc46daec31614cc49c6d962971b61b849fa7616f3b46c2fae39fd6dae2de1e61e8ee9ac8eb0e24cd62cb2a64ce9a8313b3368d718536591b25e1868974b8ec656d1bb8a7cad963758add34565d31b9995d1d7630cb54ddc30d3ba6e14719868d9d36d62c3c30e9a2c4c360860a55d61831b058b2d2aeb47830a8d50aeec71969516e638d46588f6393b7fd34758eba9b054ad7a8cb46289f8b740bad4710333608c311b61b5c61afde31d0eb2db5117e385975d8785fac50f2c22ad024feb6eb9a89da8f5d4fe3a1474aa3461d7419baddb6a22be17591aec758b4d028e8dc2db6a25b4c5aed0e67411ae2fc6bc6d8630c57986c516e2dd8214a37a2d8ad77582963a8126654533a19dc559514cd06147aed0c4984993f71a1dfc6b93133544b6ad75d0e64749f851864fe4e86cf10f0d7c9d856b9d90f35e361569f2770f2ba2cf5d4fb5e875b0a5578af678a31ae079399c4ce9358811aa5459cd86eb659471574314387dac156d76196e892b68e95306bb0edb5b3689925c51a7c24e36c344cfc619562ac50b0c49b2d620974cb14a95bbadc721 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c448 : Batch (0x2000000000000000800080004009000000000000000000000000000, 0x4126925f10006100000000000000000000000000) :=
  ⟨verifyGroup 9 9 15 0x1d2ab16d2ae8e8ea0c498a6aa4d62a444d4556d715b315850ccaaeb625edb5114625d56a994961161a5a8440b1450b3458c1fd8645b5c5b850a8d52c5a5d465a02fb5b9f95b0ae97ced8542c32fe2c34b61982d790bcc335510c8a5e9aa994862c745359a45ca62a29b2914d04fcd6c3639dd465a2c53f2d4358a31512a37badb0d16a10a1608c15ac625e63cd9a8dadaae42e3052a8ca8cee5a162931273b909291519dcb4b58d71ae6726a9f9dc8556cb0a1d75862bac2a9b419994727630c9dc573230e374d0a526a17f1bb68e58632c6bbb5d35929a5c422b5db3e16862a6c30cbb39595cd0d7e2accb74d063a19d58c6d534ec76ba44bdd618655baea633c70b2e76116c11d21867f458a554da4659de3656cf3055a36eeb1bad065b535186bf3a58a56cadaa45de9acb2d2191acddeb630ac1da559b1c6e67519696f0b6dbeb74128e51d350458abbbc6eb76da589dcb4a5e748d8ef528a5c6daf6db7d649d8cfa382e5569f2662a54c65d0c9ddbc7996ba1d1d4a4ec65d1c283436585ce86c371c54f21d753067e24ffb5d1e5b5d0d53a6ba386da2fdda2364bea6d796870b2cc2ddc214ada0db58a3ccb6867db5974341d46430f1519a9352968e8b92a652aba195915b0f1462e4b1878a95fccc8ea6a15a935fd0dc22a2ad1d287ac4a890f4a50204be4ea32d4acccb0a52a891d5461f4367863d042adaa14b511574163cd4163508ab6bb1c5bb16a32d0b11ae8b20cb717756cd6a350866ae420546a555ca5e6fd (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c449 : Batch (0x2000000000100000800080000109000000000000000000000000000, 0x4126924914006100000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0xbf6baf62239c75af56d90cd42376d618b575c5432e4215ac596865c0cf125a4fe07110bd719034eea22f35da3c866aff0eb4b875d4c2b65b4d8ac244ed564cc2f7999dcd5da0a1a8cd49ad0dfe4547fca432dfe6bcd606fd081c2682544a08c38aa35ae151be8c8d8ebaeb9c862860e8f5b0afe975b6f06be36b73f46d0435d511cec5bece6361871b18a7f9534fd86e3151153c8d8dd63aeb339182285fa4ee3617a2f6db512a230425582bd44d6dd62f4a69d60a3c6d6ebe8d1864457ab771b5e5a17f5111ba191b9d9cc9f9037f89fe744b5c6ff2b73bb1a7cc38b1aa3037f8b6e0d799dd1cc4926186b128cb54791b528535860d56227f4d889b446d62ed31857a95037e84798611b24a85976d01ac6ce6bf09f2c42c5865ea5458a86da3064a9a44a9b54ae31420b1819ceba11565d754a6546b5e6b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c450 : Batch (0x2000000004000000800080000109000000000000000000000000000, 0x100004126924914006100000000000000000000000000) :=
  ⟨verifyGroup 9 7 15 0x90c0c3ae124fd517f81670f5ebaca58cb87bfe3a32dfac515a4449fc85c6214bf0ab15662d6dc6ff0cb12150ace36ed28e07314dad99c2d661419fd7aad55bae124fca3866da697110ebaec842856662859aac5895f46d1d7a51d6329b4b0559ccfeb376c2607350cfa689cbb5fa1d729163a3ce457e86a3cd4999da26aafb5d874d818eb206a1875b3cbfa3cd476a3a30c5a606ed9ad3613151352825663b1b26a1ce3aebb78a9cb6a21418eb0c1ff4199c0c51ebe30e122bea31b23a56487d465aeb109a0827ebd6bd06365642dc15f8d9bdd6bd30edf418e8aea23591115e88d50d465b7344815341ad95b8aa3424d7a55acc2c63a2c612cb26a46daf031439a84feb71b6b8b117aaccce3ac35f85598146a845c66a31c4a9d67346ac42f6c64ce9b1109fb0c6191b78b5e6a266a50b35ebc63a5bc17b6b78bac56ed73f96d647f8beb5c878f2eb96d443aca1d76129f875c3e5e43e6624c112474fb0c1669f788eb36af63612e771622c596a509707f5ba9502c528622cae9fcdabd8ed05c705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c451 : Batch (0x2004000000000000800080000109000000000000000000000000000, 0x4100004126924914006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 14 0xb882fd5954d363b0519e14a57a5b1d82b2c307410a8b5c5c58259ab66aed8494b0d784cd48e91db8d0447535a59472673f5fd660b1b23a8a98d0a9daeb32d171a3899dc6a656454e3b7162ce60a2827fc7515282504acdf63a4e4a5a8f5996c149a88ec249a8a6d663b05b79dc4756b7f91d2bb6b2a22a3355ec6e124e535272aed060a65b982c620eb6534b5a5c5456b3294d419fee7355ec24476662f45e8bd51b1506ff56bac4e42a73982a2b3322b21ae861b2d1b22b211969a94bc1850cd6a22430fb79dc9c9158d915909110bd5a9410995ec260ad79a996e658c9a915848fd46eb2d75f88ac24484558394697737951bfaf3099aaf40c1bfaac546c6739abb47e824309305575d0c155d8e6aff56c0c8e98a78890af60658c5069b1d088af606242bdadcd5fe5c4accb45897a62bac5665a2e35f12d61b1673532b62b7354e6ba1d627e377f16b9ad6eb33f0bcd745293f46dce6a2f339a99390c59fe449c96f96de66625b5915d5666b09add3423763bc9599a91d2be9fcce9a2b735061a0d4b33aed060ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c452 : Batch (0x2000000100000000800080000109000000000000000000000000000, 0x4000004100004126924914006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x1330cb7f8bd2fd5984c747e94d29a6d7f8a58fd5fd66132d2069c90320739a98cf3f499c0c4ee5a15aeb8ec269b15159969595063a25b5927351be939054d5e41bae73330acd8d4752dd72d1e31dae88e8c399b2e9a50484d342a339bec6c559598d8aed649cd45d72d1d623741b78c33162b1d1fe50481d36de15975cb6a27715346e82a8896d46fa4b49ccbeba65b98ad91d4b51aab1af030b18e91d3f612cb17a4563ac35f861c7446ebe2ddd7415444b6a37d2a22675108ea2d4aeb9cd7454863add3a139a8bad7a53423a8ba689cc7581aeb0c9caf54a7d13e759096393326696d457a1d496bfc96a369f25a54636d761a544e5d616e9d99a364ec2dd073346d4a2b34d05ba95031db895184b15c70523a5051db7859c0ca1105b8a369fa8943236424fdc4d447e9059d8ebc6d1c618a1a76cb768166c6c6ddb093f556545110c1b88bd14256f1b89a8c260ad71fa2bb4384c74ca40c3f60646ca8c0ce6b329b150d7829fa17ad78199481905474bac55f8b11fe30e0aa51068290536af4242c37f97a31e0a17b0541814a8d66bfc8491b446e2296c7054f8ff1fea103fa95865ec15ae951055e8ff109b8c1586c5719213f40e6c6b0433d42b37694d0abb1d0dc605ed348e33c1fe76bd39aadd7090e7a8a2a3fcaecee420ab4bbb45e9d62c4822fc1a6ba30af506296e717ebd369fcc584c0d5b35 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c453 : Batch (0x2000000000000000800080000109000000000000000000000000000, 0x4000104100004126924914006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x129a6c0c949963acfd196ff8e8fd16b758e31debfacc24c4ad628e97aeaa2ff96b1433e9a51d5d2774d8195d1db4d15d535db037e83b6bb4784c5496aa2476e215199b2e9a4b4a9c749995375dacbfa3b71ae91d25aadbac57ea31bbe9415344e62b1d14d558aed642bb592b3639cd45d72d2a256551bec6c0991a511a69acce5d72da89dc8eaa247496d46fa4e4545d72d476ba65b9858c744750b090c6c752dac82cec72da8c6c6bc0c2c71b6b9338eb0d7e27261a2c8acec21f81a08be8bee06a7519cbac2d6fb1b075dfe829c856673774fe9b331414eebaa68c5302a0cfc6298e316b34d998a6b0c9cb162b1d2b25644fadc88e258a58c536e75d2e759a8cb5c705 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c454 : Batch (0x2000000100000000800080000029004000000000000000000000000, 0x4126924914106100000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0x54c4e6a721142b09471670f6a95d16ea364c2427277236a14593525ca3139a889715fc0ce682c354845a942428eb54dea35e8909bc4b87d274de8109cc3c4ca831d37af44990f3cb0d6624c3244cce46617b3b2ccde7f05f409669725e2c7392bab1c756658cc95ea8d6f0525a2fd92ef21e3265a3342966aa1186c984bcc9996314b35b38b0a864216ea343c5bb26224d49a8ad192a565a7c12f115c9451433552a561225c4b4c69f13e3ad46bd04fd069a27d462952d48596a914d484d64b4a6c75d6b782bfc2d8ad14190bae1e2fc2cca3968a375af4598a527420d4a9f6b89d24c64af4b375adc528b691b2ea951629b2d14b1bac88ab253975b0e0af1 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c455 : Batch (0x2000000000000000800080000029004000000000000000000000000, 0x100000004126924914106100000000000000000000000000) :=
  ⟨verifyGroup 9 8 15 0x51ab456946b7272d51465b9aa284d58dc245f65e54449d6c2cea226a99c6c6c5b88dc3ea34da0843f13415448ed645663b6b2b6a9987a8cbe4235446d66b784c1416eeb64bbc469924d5425352d32622f31025164228c65a7c32d3ead2de120a52a53f0f25a45642c98891d283350a390dac43ea34d1515194d35852992a965c460aff25a186eb17e3ad87158786ba8c54a7c28dd6bd25a284528de9f6b824d028d75adc64846c6c26a5d52a2dae43c9a9934d75b0e0af10b76a92d3542b65ac98484c9040b6774592d4ba54499515189761ad4498772724e592489bd46bd17a2d532a89414bd22b327250493469512db4197864d4539968a8a6464a5c3c9aea390ade0a45475b25de27cbf1265186f0ee115a9a8e3937a8dd6bd25a25b3b46dae1224e94abd75adc3586bb182fadaa5458a50a54f89f296375bac852acc52af5d6c3788a6cb41933f96c25e632c9f0b54fcb44566a444a9c565aa315a96a221aaad2d62b2122a27d7a25c51af54a30c56ea2b713e3ad46bd9085bc24355d75196c15ff61 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c456 : Batch (0x2000000000000000800080000029000000000000000000000000000, 0x4126924914106104000000000000000000000000) :=
  ⟨verifyGroup 7 9 13 0x25c90af49a89caf5462f456e8b3590bfc7f92d07d6268b216497e3fe2b0908d78963121b3af6064d4d50a0aae6a6045ba0d4654e43157f865a947f8ab75b561217f1d14a5160623b4319b2915b9fc85ff150bd78878d14242ab9ab35e612145c3c4559a26abd335aeab7fc4435c2cc36a353ecd1664d556d57988a8ab65ab425d560cb4f8a1c549fc85573536b3487b55fe25ad575c26dab9 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c457 : Batch (0x2000000000000000800080000009000000000000000000000000000, 0x4126924914126100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0xc92721af434ed92cb1da4b5fa4845ecb52a2b6f33f4eda291b1562add6bd8ac242f5d6252ed087cd57b1179826aabad94b534cd156cb8dbb48e8ab598599573575af42adda26aab5e82853f3566bce124749cccc475564cd2950bcdfa122bd096a546597f457688dbb4558ab75af62b0926a4a6864e66635c6aa6aab79bf6c2b9121759fa51426aad508ad64b2c569422dcad649351932f5ebae1227227e12a10849e5670f79849894b5566eb0ad509922bc56d7eb38d859c3c2dd2d508b787b848ea5ec975c24fd11d9ca222dc42542a3ad8326228b528b559bceda0e15acb45b97e32470865d6d92eb060a8696f396c244a452b5cc979bf6c2c5 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c458 : Batch (0x2000000000000000400080404009000000000000000000000000000, 0x4926924910006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 14 0xbf30c59982157215fc0c58d7e58c59a7d7661c6c1865fda52e679330acc253b1bce95f1ef59c28719698dd7d592134d14199884b0cc18d8c30bf3188d509cd779d121156e346d7e565862bf832e290a7d77a911b748b4c6c5a6366d8495d90a83794a84aaec23c0d077f133618c3162bf1c699cfd2e2c59e38470956a1166b110f9985852152a3636c30b159859a8458a953ebb0b381b3d2a09fa0a3c4aaec2cd8a2a57f034194114271afccf2fe99b0c618cf76b848d91b5068ef72fdb44a986296c3182bf01fdaec32694b1db692face3612e49ac45db0c5fbdc3f8c53b8ab314e22acbb4aa7dc75b04f35d3a4cd8646cd7147ae88d8dd85d2106c10b15584faed83793dc55b8cc50ab2e39d609c61219b6915b7fab238470d6edb5da08a396daed84564b8abf5ba5c6ce3041b048d5dd1642cb (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c459 : Batch (0x2000000000000000000080404009000000000000000000000000000, 0x4d26924910006100000000000000000000000000) :=
  ⟨verifyGroup 9 8 13 0x5fc0c84871d6ec62db511c75b8797317fb4d1c2acb394aff1ff79a8d364e179cc8bbd6f0b4d13e17e6d2049f468ca8b1b49e25471e15f6913f51c2a352b6d2ea1c285bf8c5c28cb316db5d99d0416abf78927162ae95d368cb2db5d4f8e314d55b2d0333a09330aee6e669d9c4709530abb3d2ee21565aac4cf388ba975127c6d36d6390cf60aba65cffa6dc4b2cb26649c54e4e206fb7716261d41b8d35977919638c71dde0615ec516acb27f5d1aa5f8bec6d96a9998bf236a918f58b2e776da8c74355660c3adacdc610fb6d6d9633cb30b0df6a2576b6a2a04306a219e27ce35d3c88ed44679535d52aae4e544153aedd4baafb6165865e0d41c2b0425eae5049f21eb13b449dae87aad975b9d855a82acb04b59518db2ce39982febf5b2b6e306bd6c4a97ebb316b38d8998cdadb0ec371d642fc4a97ebb1735f8922da54d7ee132ace362dc8ea5d8723630d137371d467f21 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c460 : Batch (0x2000000000000000000080004009000000000000000000000000000, 0x4926924d10006100000000000000000000000000) :=
  ⟨verifyGroup 9 10 16 0x43986cb0c365c2448494acd1d76c0c59d962cecb54a661336bd34a6c74a9948aec84c2a3a584ff12e4091d38b3d972981ad42cc5cb86064753b23a08ec9cc68194b2dfe25225d0e5bc248e8b7a8c0c425c6f7058562cb7eb8432e122524ab2dfac35f8196e251d4b9a841b2c52850d762a9522a9f99b0c0c399d6dae22b334d53e22b2731d12f30bbcd64232c11b5b71cd58651d4d4545c4b1b8eb7351af2979c245b97e58929508284feb31338ea2490a7d7219ab9252b379c0c28ecb528baa343cecf278a8fd0ced449f65865d9e972718630dae3a5c7338e88119a8f1963c87eb0a81748a6a0546a523a57c65aeab1c2c5652ff55d040a1296d7948c514a2bf6d4fe3a8ab5e66c37f8951c2670ab6b8d754b0dfaf119632c55eeb7f5e4bfa895105662aed5f95102944e7f67d5d67032a22c6b225c5b6b2476a2aeb1d1b70b2e421e75b0cf3c6ba15bbede4baac75da0c54769e232c658cbc3a974da8c74a58cfdb456eda5cc71e5c2b597791e6768c75295b50db62b75ac9672ce63eb76da8865d44a999632c65de56d4597932eeb151c6385975baec865e172ab15d8aaec4553e2fabb115a6b0556ef02e577418a890df6a2b319a798c14488ea948e9215a68ed55db8ca6829526e95463a27ca8c859e5748aaa31d13e2bb5163c85c2cb938ed3c47e8c15d95d2bae1658bf2ea176f3b3a56f208dbaac70b41163454cf788588ff3cd7d6318661563152ea2cec5c2b06822da33f81b5aff4da8c766617160d04a08bb50666fd05dd9d3e57423563696196d12e12f674fae5aa2cd837696716db3b0c5a5ab6b2d31ba3c2433b47ab947aec866b0f (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c461 : Batch (0x2000000000100000000080000109000000000000000000000000000, 0x4926924914006100000000000000000000000000) :=
  ⟨verifyGroup 8 9 12 0x9790b73c845aa534d05f57af140e43351969c8ab99f6d998bf139a0db452dd652139b4aac9db9c5ea16f19abf485c5442ced15659e8efa02053b468feea09555c2efaa565842ec6d7212197096bd065e5046591b5e82c53aa3b2ebb399391b1fa38ec69f09152ce451e3646d66156cb15628dc6951479cacd4b3b27230442a36277479ca9596ff10bb18cb9c832d1aa58d8779f861a548db2ee628f1b9d865a54a3a3451edabd81b5e6b05 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c462 : Batch (0x2000004000000000000080000109000000000000000000000000000, 0x100004926924914006100000000000000000000000000) :=
  ⟨verifyGroup 9 10 15 0x2fe20ebf1d3f494a9682902bf04154a8ba59390a527e965b44848abc33516a15f95911d7f8c382a3430cbd449c44d612ef1e215940a348e9359f9c60abf558f717e76c24ada76474acb5c76c54276fb5156c2f66b6d3883fdfca08276a37d9ca252b0559c6c629724552166852e3735848fd1fabd09f9a9355ec15ae454212ed9dc85290f773884d7c84d2d5a126bd6bcd57f031e23343c62ac55b856bc54626aed21214d52ab63abd55894adc87a4c4d60ac320a4d57729aa0ab54a08dc1682bd44aadae2671d129acc54a0a661fb1d94974909290834999b3556bdc668cd4990561ad43be822d74d2373b9082c69342c6e66895fc2c7f8fd5f87fc24295ff1da091d11d2738b5cb3c4e63aff8789cc742ac5299455ac6721633911da3d04a08b19ca064f530a68aea968f412ba576a339938adc25399abfc5a672186b53b8a0c9c84cd4f24e49ada55f0af286722d422f1ec308146aae828926a2cd6a2048eb051a7752c6e0acb121849e2216f18a8afccc4e5564ce9b0f0ab5285cb0c08b9cae54abd85bc63a2fabd11ba08bd5c42c556cb9cc74a8a062acbd1971d58ccc2e36384878b0c2fc1173f6bb0eb246e836d468a0a7c25682d75ecd60ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c463 : Batch (0x2000000004000000000080000109000000000000000000000000000, 0x4000100004926924914006100000000000000000000000000) :=
  ⟨verifyGroup 8 7 13 0x3bcfd3c6731d22a4558f2f12fa689cc2e3a166ed8ac8416a4758ab9979212171d9c91b32a5a4f1c6890d3465d5c6bddf430b9a9dc3fcc72f51a212bd778f71db095991d13584899d363abd33414ab91fa5050abd55b5e1614abd14ae712187b5e06ad11d82a2a126bd59884cd46b84a567219aaf4486122431587bb46bc160611aab20aed65929266536424cc90cfe3a8911d498a32128ea4d7a25251c756e970576772176959829350b156c75e3158591d212f7141456665050b32e52fd0acc74bd998d79ac1586bf07bb0e1278844a950f05ea945ccd616f18e81355289aa9502c385bc62a21f41061bfe833327616ea52f45292f4199c748482c6e30921246d4b414f91b08badcfc46d66bd08528d6abf6bcd60ae3 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c464 : Batch (0x2000000000000000000080000109000000000000000000000000000, 0x4004100004926924914006100000000000000000000000000) :=
  ⟨verifyGroup 9 9 17 0x82ce484c548e8ab22a958da4e29b1d1871599dfc504558bec152b398dacc4767233e1e23b4108755ce4536829ca842bb277fa378f166266ab60c0e0acb2728789782a54aff93a7c186939399c5f64e217418ed9c93893a55262bc46d5eab85b5e0a2f44f966ed779090f167c6c81d9c8a90f3c672d72d23fe1e106d7135418dc2ac6311dae5f6ee8726a24e4e2395d4d4a0c76ce4753522a936b99e0acb3290f1ce3b636b316e51bbc6793923b0b24f5124e9a9e4939357fa0e0acb3bdcc475fe778ed598b909a90aab5ebf42f5e2518c14d48ea6aa555bbe161ce39efe95242d781ab44cd0f3c63a0c385bc62a23abd22ac51355e93316313f09d5cd586950ff529355e846ee33526ad761d6c2a427d42a56188d58b2e0ae320a23b05718f141636277212b335266832ba8aae6064245066b217b91d2a3330a98dc9c216f199a0c90884d362b5b05eccc8ecee16ef448fd41458c3c588b14e8b98ac7596bf1032130b90885c3c81ca69a4bc32e4f390a0d8eeb297e90f0c37fccca6c9cae859bb4566a21af7776df6360a8a0d96ed0ff65d764f398287fd043f61614d56af5de3fc589830f65a9426651ade1630c85b9dfa535337fb1430461b14576d6bd9c89cc2d0656408dacc2e722ae67712661ff3967899d069b5d65c163a090cbe77032769c8b1acc2c7e890856c863b4d19e09356afd635985bc48da66127bbd669a2b31b9cc162b91 (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
private def c465 : Batch (0x2000000000000000000080000009000000000000000000000000000, 0x4926924914106100000000000000000000000000) :=
  ⟨verifyGroup 8 8 13 0x518d7768d78ac2c949292535f6486d236bd05eafe52ab8ac247689a9099492956e964d4baca682c965822556c979bf44853313584a5d7e05eaae6b09a08fd26a4ce3a294b15d9395ec2de24848eccc51d664862b390d58a8ab2ede62f5e21c6b384cd61e3f44a5db092d426b592fc156bd5fc262b4102ed35c38a2ccdc315859faf1b0ae4454529359492935494b862af1858afc544e62b0b22af1878bf193290b370a1e24c43a84af07756b2d9335848f115ec926694b2c998bb64bcdfa1358dc241c238cd64d5333cc56167ed044e5fa0e352cd417752cd68b4b84b242bb352af398a85d99a57e73157992722b397e860cd6130f2422670f0a37085db865f0b8abc6f214a6a963051d04296832f70bc62b0b24e46dc30927279821d4acb94849d93291e31599bf6c2c5 (by decide +kernel)⟩

set_option maxHeartbeats 18000000 in
private theorem node506 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x4126924910006100000000000000000000000000) :=
  (branch 155 (branch 122 (branch 129 c444.sound (branch 132 (branch 141 c445.sound c446.sound) (branch 130 c447.sound c448.sound))) (branch 116 (branch 176 c449.sound (branch 182 c450.sound (branch 206 c451.sound (branch 188 c452.sound c453.sound)))) (branch 113 (branch 98 (branch 188 c454.sound c455.sound) c456.sound) c457.sound))) (branch 122 (branch 130 (branch 154 c458.sound c459.sound) c460.sound) (branch 116 (branch 176 c461.sound (branch 194 c462.sound (branch 182 c463.sound c464.sound))) c465.sound)))

set_option maxHeartbeats 18000000 in
private theorem node507 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x126924910006100000000000000000000000000) :=
  (branch 158 (branch 113 (branch 130 (branch 116 c429.sound (branch 122 c430.sound c431.sound)) (branch 132 c432.sound c433.sound)) (branch 119 (branch 121 c434.sound c435.sound) (branch 122 (branch 89 c436.sound (branch 74 c437.sound (branch 84 c438.sound (branch 79 c439.sound c440.sound)))) (branch 101 c441.sound (branch 129 c442.sound c443.sound))))) node506)

set_option maxHeartbeats 18000000 in
private theorem node508 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x26924910006100000000000000000000000000) :=
  (branch 152 (branch 122 (branch 135 (branch 106 c420.sound c421.sound) c422.sound) (branch 116 c423.sound (branch 113 (branch 120 c424.sound (branch 132 c425.sound c426.sound)) (branch 119 c427.sound c428.sound)))) node507)

set_option maxHeartbeats 18000000 in
private theorem node509 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x22924910006100000000000000000000000000) :=
  (branch 146 (branch 113 (branch 130 (branch 117 c406.sound c407.sound) c408.sound) (branch 101 (branch 130 (branch 117 c409.sound c410.sound) c411.sound) (branch 119 c412.sound (branch 107 (branch 129 c413.sound (branch 133 c414.sound (branch 126 c415.sound c416.sound))) (branch 122 (branch 95 c417.sound c418.sound) c419.sound))))) node508)

set_option maxHeartbeats 18000000 in
private theorem node510 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x22024910006100000000000000000000000000) :=
  (branch 140 (branch 129 (branch 116 c379.sound (branch 122 (branch 101 c380.sound (branch 117 c381.sound c382.sound)) (branch 126 c383.sound (branch 130 c384.sound c385.sound)))) (branch 133 (branch 118 c386.sound (branch 130 c387.sound c388.sound)) (branch 126 (branch 121 c389.sound c390.sound) (branch 130 (branch 117 (branch 173 c391.sound c392.sound) (branch 113 c393.sound c394.sound)) (branch 132 (branch 121 c395.sound (branch 117 c396.sound c397.sound)) (branch 127 c398.sound (branch 135 c399.sound c400.sound))))))) (branch 143 (branch 130 c401.sound (branch 133 c402.sound (branch 129 c403.sound (branch 126 c404.sound c405.sound)))) node509))

set_option maxHeartbeats 18000000 in
private theorem node511 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x22004910006100000000000000000000000000) :=
  (branch 137 node418 node510)

set_option maxHeartbeats 18000000 in
private theorem node512 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x22004110006100000000000000000000000000) :=
  (branch 131 node374 node511)

set_option maxHeartbeats 18000000 in
private theorem node513 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x22004010006100000000000000000000000000) :=
  (branch 128 node328 node512)

set_option maxHeartbeats 18000000 in
private theorem closed139 : ClosedState 218 (0x2000000000000000000080000009000000000000000000000000000, 0x22004010006100000000000000000000000000) :=
  node513

private theorem red139 : ∀ x : Fin 218, Bit 0x2000000000000000000080000009000000000000000000000000000 x.val →
    x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([139] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

private theorem blue139 : ∀ x : Fin 218, Bit 0x22004010006100000000000000000000000000 x.val →
    (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 124, 134, 145, 149] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

end EndpointCertificate

open EndpointCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro r h108 h111 between h134 h104 h124 h145 hred noRed noBlue
  cases h149 : r (Fin.ofNat 217 149) with
  | true =>
    apply closed_to 111 (by decide) [149] [104, 124, 134, 145] (by decide) (red149) (blue149)
      closed149 r h108 h111 between _ _ noRed noBlue
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact h149
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact h104
      · exact h124
      · exact h134
      · exact h145
  | false =>
    have h139 : r (Fin.ofNat 217 139) = true := hred.resolve_left (fun h => Bool.false_ne_true (h149.symm.trans h))
    apply closed_to 111 (by decide) [139] [104, 124, 134, 145, 149] (by decide) (red139) (blue139)
      closed139 r h108 h111 between _ _ noRed noBlue
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact h139
    · intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact h104
      · exact h124
      · exact h134
      · exact h145
      · exact h149
