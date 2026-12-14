import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/- The bit-parallel progression checker is adapted from Michael Siebert’s merged Green14 certificate; the search tree and unit-propagation witnesses below are specific to this node. -/
namespace OMA.GreenFiniteCertificate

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
private def preferPool (g M a b : Nat) : Nat :=
  let has := Nat.land (diffuse 8 a) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft has 218) has
  Nat.lor a (Nat.land b (Nat.xor M full))
private def rankedPool (g M x : Nat) : Nat :=
  let p0 := Nat.land x (tiles g 0x115bc0000000000000a02000000000000000000)
  let p1 := Nat.land x (tiles g 0x282417280000000110128100000000000000000)
  let p2 := Nat.land x (tiles g 0x21e068028c4050000100a0d5ece200000000000000)
  let p3 := Nat.land x (tiles g 0x8bffde1c0000013fa80416ee5400031dffea8000000000)
  Nat.land x (preferPool g M p0 (preferPool g M p1 (preferPool g M p2 (preferPool g M p3 x))))
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M (rankedPool g M pool2)
  let mu := firstPerLane g M (rankedPool g M u)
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
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M (rankedPool g M pool2)
  let mu := firstPerLane g M (rankedPool g M u)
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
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
/- A prefix-code table records each branching position and the number of bits it occupies. -/
private def positionEntry (code : Nat) : Nat :=
  let word := code >>> 1
  let base := (0x854068d07430649079f06510739074a078e07a0067f06570776073b068507a307450689069108ad0760067d079b06970774068c0681069207500647068306900784065307a50698089a07420762068765a40699064b0679074e0688064d0695086107a1085a06946123068b068f0655077a065c085f079e08a40778077c063d073f068d5be206490793065108a74281075d0796067f0657079d0759068540050758068906910746074f067d089c06970864068c068106920835064706830690075b065307440698078207520748068707860699064b067908370688064d0695077b4aa407410694078a068b068f0655074c065c077e08ab083307804ba2063d66a5068d07430649079f06510739074a078e07a0067f06570776073b068507a307450689069142a70760067d079b06970774068c0681069207500647068306900784065307a5069861a6074207620687083e0699064b0679074e0688064d0695086a07a14be806940856068b068f0655077a065c08a2079e5c240778077c063d073f068d083806490793065108404203075d0796067f0657079d07590685083c0758068906910746074f067d08360697085e068c068106920831064706830690075b065307440698078207520748068707860699064b06795d260688064d0695077b082f07410694078a068b068f0655074c065c077e082d08750780083a063d >>> (16*(word &&& 255))) &&& 65535
  if base < 16384 then base else
    let tag := base-16384
    let j := (tag >>> 4) + ((word >>> 8) &&& ((1 <<< (tag &&& 15))-1))
    (0xb2809770a2309770cbc09770a2309770b2809770a2309770dc409770a2309770b2809770a2309770cbc09770a2309770b2809770a2309770d0909770a2309770ab90a300b240bbb0ab90a300c200b2a0ab90a300b240bbb0ab90a300c130b2a0b2c09a60b1909a60e1209a60c1509a60b2c09a60b1909a60ccb09a60c0f09a60b2c09a60b1909a60d1609a60c1509a60b2c09a60b1909a60ccb09a60c0f09a60b2c09a60b1909a60ed609a60c1509a60b2c09a60b1909a60ccb09a60c0f09a60b2c09a60b1909a60d1609a60c1509a60b2c09a60b1909a60ccb09a60c0f09a60a1f09af0bac09af0a1f09af0b2609af0ab40ed10ab50ab10ab40bb60ab50ab10ab40cbf0ab50ab10ab40bb60ab50ab10ab40dc00ab50ab10ab40bb60ab50ab10ab40cbf0ab50ab10ab40bb60ab50ab10ab40ec60ab50ab10ab40bb60ab50ab10ab40cbf0ab50ab10ab40bb60ab50ab10ab40dc00ab50ab10ab40bb60ab50ab10ab40cbf0ab50ab10ab40bb60ab50ab10b2509a90a2e09a90cba09a90a2e09a90b2509a90a2e09a90cc209a90a2e09a90a3409290ab70929092b0a21092b0e0c092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b100a092b0a21092b0bc3092b0a21092b10d7092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b0fd8092b0a21092b0bc3092b0a21092b0e0c092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b1003092b0a21092b0bc3092b0a21092b10d2092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b0fd0092b0a21092b0bc3092b0a21092b0e0c092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b1007092b0a21092b0bc3092b0a21092b10d5092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b0fd8092b0a21092b0bc3092b0a21092b0e0c092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b1001092b0a21092b0bc3092b0a21092b1066092b0a21092b0bc3092b0a21092b0d1a092b0a21092b0bc3092b0a21092b0dc8092b0a21092b0bc3092b0a21092b0fd0092b0a21092b0bc30abd09a80ab209a809320cc509320aaa09320b1d09320aaa09320c1e09320aaa09320b1d09320aaa0fce0bc70ac10c140b220dd30ac10bc90ccf0bc70ac10c0d0b220d110ac10bc90e050bc70ac10c140b220d1c0ac10bc90ccf0bc70ac10c0d0b220d0e0ac10bc90ecd0bc70ac10c140b220dd30ac10bc90ccf0bc70ac10c0d0b220d110ac10bc90e100bc70ac10c140b220d1c0ac10bc90ccf0bc70ac10c0d0b220d0e0ac10bc90f000bc70ac10c140b220dd30ac10bc90ccf0bc70ac10c0d0b220d110ac10bc90e050bc70ac10c140b220d1c0ac10bc90ccf0bc70ac10c0d0b220d0e0ac10bc90ecd0bc70ac10c140b220dd30ac10bc90ccf0bc70ac10c0d0b220d110ac10bc90e100bc70ac10c140b220d1c0ac10bc90ccf0bc70ac10c0d0b220d0e0ac10bc9097309b30bbe09270aae09270bb809270aae09270b1709b00a1b09b00c1809b00a1b09b00b1709b00a1b09b00dcc09b00a1b09b00b1709b00a1b09b00c1809b00a1b09b00b1709b00a1b09b00dca09b00a1b09b0 >>> (16*j)) &&& 65535
private def positionOf (code : Nat) := positionEntry code &&& 255
private def afterPosition (code : Nat) := code >>> (1+(positionEntry code >>> 8))
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := positionOf code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (afterPosition code) (Nat.lor s.1 bit, s.2)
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
      let p := positionOf code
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
      let l := collect h (afterPosition code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (afterPosition code) (Nat.lor s.1 bit, s.2) fr' fb with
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
def descend (N : Nat) : List Nat → Nat → (Nat × Nat) → Nat → Bool
  | [], g, s, a =>
    let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
    Nat.beq (Nat.land (diffuse 9 clashes) a) a
  | r :: rs, g, s, a =>
    let s' := advance (tiles (g+1) (low N)) r (splitLanes g (tiles g (low N)) s)
    let a' := Nat.lor a (Nat.shiftLeft a (512 * 2^g))
    descend N rs (g+1) s' a'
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
lemma descend_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ rs g j s a, j < 2 ^ g → StateOk N g j c s → Bit a (512 * j) →
      descend N rs g s a = true → False
  | [], g, j, s, a, hj, hs, ha, hc => by
    rcases hs with ⟨fr, fb, _, _, _, _⟩
    let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
    have heq : Nat.land (diffuse 9 clashes) a = a := Nat.beq_eq.mp hc
    have hd : Bit (diffuse 9 clashes) (512*j) := by
      have ha' := ha
      rw [← heq] at ha'
      exact (bit_and.mp ha').1
    rcases (diffuse_bit 9 clashes (512*j)).mp hd with ⟨x, hx, hc'⟩
    obtain ⟨hp, hm⟩ := bit_and.mp hc'
    obtain ⟨hr, hb⟩ := bit_and.mp hp
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj (by simpa using hx)).mp hm)
    have ht := fr x hxN hr
    have hf := fb x hxN hb
    rw [ht] at hf
    exact Bool.noConfusion hf
  | r :: rs, g, j, s, a, hj, hs, ha, hc => by
    obtain ⟨fr, fb, hmr, hmb, hbr, hbb⟩ := hs
    obtain ⟨j', heq, hj', hs'⟩ :=
      splitLanes_sound hN hj ⟨fr, fb, hmr, hmb, hbr, hbb⟩ hmr hmb hbr hbb
    exact descend_sound hN hn rs (g+1) j' _ _ hj'
      (advance_sound hN hj' hn r _ hs') (active_step heq ha) hc

structure Packed where
  size : Nat
  red : Nat
  blue : Nat

def packedJoin (a b : Packed) : Packed :=
  ⟨a.size + b.size, joinBits (512 * a.size) a.red b.red,
    joinBits (512 * a.size) a.blue b.blue⟩

def squeeze (R B : Nat) : Nat → Nat → Nat → Packed
  | 0, offset, active =>
    if active.testBit 0 then
      ⟨1, Nat.land (Nat.shiftRight R (512*offset)) (low 218),
        Nat.land (Nat.shiftRight B (512*offset)) (low 218)⟩
    else ⟨0, 0, 0⟩
  | h+1, offset, active =>
    if active = 0 then ⟨0, 0, 0⟩ else
      let length := 2^h
      packedJoin (squeeze R B h offset (Nat.land active (low (512*length))))
        (squeeze R B h (offset+length) (Nat.shiftRight active (512*length)))

lemma fact_join_left {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (hf : Fact N c b j a) :
    Fact N c b j (joinBits (512*n) a d) := by
  intro x hx hh
  exact hf x hx ((join_lo (by omega : 512*j+x < 512*n)).mp hh)

lemma fact_join_right {N c b j n a d} (hf : Fact N c b j d) :
    Fact N c b (n+j) (joinBits (512*n) a d) := by
  intro x hx hh
  have hidx : 512*(n+j)+x - 512*n = 512*j+x := by rw [Nat.mul_add]; omega
  have hh' : Bit d (512*(n+j)+x - 512*n) :=
    (join_hi (by rw [Nat.mul_add]; omega : 512*n ≤ 512*(n+j)+x)).mp hh
  rw [hidx] at hh'
  exact hf x hx hh' 

lemma fact_extract {N c b k A} (h : Fact N c b k A) :
    Fact N c b 0 (Nat.land (Nat.shiftRight A (512*k)) (low 218)) := by
  intro x hx hh
  have ht : Bit (Nat.shiftRight A (512*k)) x := (bit_and.mp (by simpa [AtBit] using hh : Bit (Nat.land (Nat.shiftRight A (512*k)) (low 218)) x)).1
  apply h x hx
  simpa [AtBit, Nat.add_comm] using bit_down.mp ht

lemma squeeze_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (R B : Nat) :
    ∀ h offset active j, j < 2 ^ h → Bit active (512*j) →
      Fact N c true (offset + j) R → Fact N c false (offset+j) B →
      let z := squeeze R B h offset active
      ∃ k < z.size, Fact N c true k z.red ∧ Fact N c false k z.blue
  | 0, offset, active, j, hj, ha, hr, hb => by
    have hj0 : j = 0 := by simpa using hj
    subst j
    have ht : active.testBit 0 = true := by simpa [Bit] using ha
    simp only [squeeze, ht, if_true]
    exact ⟨0, by decide, fact_extract (by simpa using hr), fact_extract (by simpa using hb)⟩
  | h+1, offset, active, j, hj, ha, hr, hb => by
    have hne : active ≠ 0 := by intro he; simp [he, Bit] at ha
    simp only [squeeze, hne, if_false]
    let nl := 2^h
    let l := squeeze R B h offset (Nat.land active (low (512*nl)))
    let r := squeeze R B h (offset+nl) (Nat.shiftRight active (512*nl))
    change ∃ k < l.size + r.size, Fact N c true k (joinBits (512*l.size) l.red r.red) ∧ Fact N c false k (joinBits (512*l.size) l.blue r.blue)
    by_cases hjl : j < nl
    · have hleft : Bit (Nat.land active (low (512*nl))) (512*j) := bit_and.mpr ⟨ha,bit_low.mpr (by omega)⟩
      rcases squeeze_cover hN R B h offset _ j hjl hleft hr hb with ⟨k, hk, hkr, hkb⟩
      change k < l.size at hk
      exact ⟨k, by omega, fact_join_left hN hk hkr, fact_join_left hN hk hkb⟩
    · have hjr : j - nl < nl := by dsimp [nl] at *; rw [Nat.pow_succ] at hj; omega
      have hoff : offset + nl + (j - nl) = offset+j := by omega
      have hidx : 512*(j-nl) + 512*nl = 512*j := by rw [Nat.mul_sub_left_distrib]; omega
      have hright : Bit (Nat.shiftRight active (512*nl)) (512*(j-nl)) := bit_down.mpr (hidx ▸ ha)
      rcases squeeze_cover hN R B h (offset+nl) _ (j-nl) hjr hright (hoff ▸ hr) (hoff ▸ hb) with ⟨k, hk, hkr, hkb⟩
      change k < r.size at hk
      exact ⟨l.size+k, by omega, fact_join_right hkr, fact_join_right hkb⟩


def surviving (N g : Nat) (s : Nat × Nat) (active : Nat) : Nat :=
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.land active (Nat.xor (tiles g 1) (diffuse 9 clashes))

lemma surviving_sound {N g j c s a} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (hs : StateOk N g j c s) (ha : Bit a (512*j)) :
    Bit (surviving N g s a) (512*j) := by
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have hone : Bit (tiles g 1) (512*j) :=
    (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit])
  have hn : (diffuse 9 clashes).testBit (512*j) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases (diffuse_bit 9 clashes (512*j)).mp ht with ⟨x, hx, hc⟩
    obtain ⟨hp, hm⟩ := bit_and.mp hc
    obtain ⟨hr, hb⟩ := bit_and.mp hp
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj (by simpa using hx)).mp hm)
    have htrue := hs.1 x hxN hr
    have hfalse := hs.2.1 x hxN hb
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  change Bit (Nat.xor (tiles g 1) (diffuse 9 clashes)) (512*j)
  rw [Bit, testBit_xor']
  rw [show (tiles g 1).testBit (512*j) = true from hone, hn]
  decide

def squeezeLive (N g : Nat) (s : Nat × Nat) (a : Nat) : Packed :=
  squeeze s.1 s.2 g 0 (surviving N g s a)


def rawForce3 (r rm d : Nat) : Nat :=
  let p := r >>> d
  let q := r >>> (2*d)
  ((p &&& q) ||| ((rm &&& q) <<< d)) ||| ((rm &&& p) <<< (2*d))

lemma quick3eq (M d r : Nat) : force3 M d r = rawForce3 r (r &&& M) d &&& M := by
  let p := r >>> d
  let q := r >>> (2*d)
  have st (z : Nat) : r &&& (z &&& M) = (r &&& M) &&& z := by ac_rfl
  have pair : (p &&& M) &&& (q &&& M) = (p &&& q) &&& M := by
    calc
      _ = (p &&& q) &&& (M &&& M) := by ac_rfl
      _ = _ := by rw [Nat.and_self]
  change (((p &&& M) &&& (q &&& M)) ||| (((r &&& (q &&& M)) <<< d) &&& M)) |||
          (((r &&& (p &&& M)) <<< (2*d)) &&& M) = _ 
  rw [pair, st, st, ← Nat.and_or_distrib_right, ← Nat.and_or_distrib_right]
  rfl

lemma gather_mask_eq (f g : Nat → Nat) (M : Nat) (fg : ∀ d, f d &&& M = g d &&& M) :
    ∀ n a b, a &&& M = b &&& M → gatherAcc f n a &&& M = gatherAcc g n b &&& M
  | 0, _, _, h => h
  | n+1, a, b, h => by
    apply gather_mask_eq f g M fg n _ _
    change (a ||| f (n+1)) &&& M = (b ||| g (n+1)) &&& M
    rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, h, fg]

def quickStep (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let rm := s.1 &&& M
  let b := gatherAcc (rawForce3 s.1 rm) 108 s.2 &&& M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

lemma quickStep_eq (M : Nat) (s : Nat × Nat) : step M s = quickStep M s := by
  have hb : (gatherAcc (fun d => force3 M d s.1) 108 s.2 &&& M) =
      (gatherAcc (rawForce3 s.1 (s.1 &&& M)) 108 s.2 &&& M) := by
    apply gather_mask_eq _ _ M _ _ _ _ rfl
    intro d
    rw [quick3eq, Nat.and_assoc, Nat.and_self]
  change ((_, gatherAcc (fun d => force3 M d s.1) 108 s.2 &&& M) : Nat × Nat) = _
  unfold step quickStep at *
  simp only [show ∀ x y : Nat, Nat.land x y = x &&& y from fun _ _ => rfl] at *
  rw [hb]

def downN (d a : Nat) := a >>> d

def raw15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (downN d b)
  let b3 := Nat.land b2 (downN d2 b)
  let b4 := Nat.land b2 (downN d2 b2)
  let b7 := Nat.land b4 (downN d4 b3)
  let b8 := Nat.land b4 (downN d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (downN d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (downN d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (downN d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (downN d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (downN d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (downN d b)) (downN d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (downN d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (downN d b)))
  Nat.lor f2 f3

lemma gAnd {M a : Nat} (b : Nat) (h : Nat.land a M = a) :
    Nat.land (Nat.land a b) M = Nat.land a b := by
  change (a &&& b) &&& M = a &&& b
  rw [show (a &&& b) &&& M = (a &&& M) &&& b by ac_rfl]
  change Nat.land (Nat.land a M) b = _
  rw [h]
  rfl

lemma gOr {M a b : Nat} (h : Nat.land a M = a) (k : Nat.land b M = b) :
    Nat.land (Nat.lor a b) M = Nat.lor a b := by
  change (a ||| b) &&& M = a ||| b
  rw [Nat.and_or_distrib_right]
  change Nat.lor (Nat.land a M) (Nat.land b M) = _
  rw [h,k]
  rfl

lemma gShR (M d a : Nat) : Nat.land (shR1 M d a) M = shR1 M d a := by
  change ((a >>> d) &&& M) &&& M = _
  rw [Nat.and_assoc, Nat.and_self]
  rfl

lemma gShL (M d a : Nat) : Nat.land (shL1 M d a) M = shL1 M d a := by
  change ((a <<< d) &&& M) &&& M = _
  rw [Nat.and_assoc, Nat.and_self]
  rfl

lemma cutGuard {M a : Nat} (d b : Nat) (h : Nat.land a M = a) :
    Nat.land a (shR1 M d b) = Nat.land a (downN d b) := by
  change a &&& ((b >>> d) &&& M) = a &&& (b >>> d)
  rw [show a &&& ((b >>> d) &&& M) = (a &&& M) &&& (b >>> d) by ac_rfl]
  change Nat.land (Nat.land a M) _ = _
  rw [h]
  rfl

set_option maxHeartbeats 1500000 in
lemma quick15eq (M d b : Nat) (h : Nat.land b M = b) : force15 M d b = raw15 M d b := by
  unfold force15 raw15
  simp (config := { maxDischargeDepth := 50 }) only [cutGuard, gAnd, gShR, gShL, gOr, h]
def superStep (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let rm := s.1 &&& M
  let b := gatherAcc (rawForce3 s.1 rm) 108 s.2 &&& M
  (Nat.land (gatherAcc (fun d => raw15 M d b) 15 s.1) M, b)

lemma superStep_eq (M : Nat) (s : Nat × Nat) : step M s = superStep M s := by
  rw [quickStep_eq]
  let b := gatherAcc (rawForce3 s.1 (s.1 &&& M)) 108 s.2 &&& M
  have hb : Nat.land b M = b := by
    change (_ &&& M) &&& M = _
    rw [Nat.and_assoc, Nat.and_self]
  have h : (fun d => force15 M d b) = (fun d => raw15 M d b) :=
    funext (fun d => quick15eq M d b hb)
  change (Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M, b) =
    (Nat.land (gatherAcc (fun d => raw15 M d b) 15 s.1) M, b)
  rw [h]

def untilClosed (M active : Nat) : Nat → (Nat × Nat) → Nat × Nat
  | 0, s => s
  | n+1, s =>
    let clashes := Nat.land (Nat.land s.1 s.2) M
    if Nat.beq (Nat.land (diffuse 9 clashes) active) active then s else
      let t := superStep M s
      if t == s then s else untilClosed M active n t

lemma untilClosed_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (a : Nat) :
    ∀ n s, StateOk N g j c s → StateOk N g j c (untilClosed (tiles g (low N)) a n s)
  | 0, _, hs => hs
  | n+1, s, hs => by
    simp only [untilClosed]
    split
    · exact hs
    · split
      · exact hs
      · exact untilClosed_sound hN hj hn a n _ (superStep_eq _ _ ▸ step_sound hN hj hn hs)

def cfDescend (N : Nat) : List Nat → Nat → (Nat × Nat) → Nat → Bool
  | [], g, s, a => descend N [] g s a
  | r :: rs, g, s, a =>
    let z := squeezeLive N g s a
    if z.size = 0 then true else
      let g' := Nat.clog 2 z.size
      let M := tiles g' (low N)
      let s₀ := (Nat.land z.red M, Nat.land z.blue M)
      let a₀ := Nat.land (tiles g' 1) (low (512*z.size))
      let a₁ := Nat.lor a₀ (Nat.shiftLeft a₀ (512*2^g'))
      let s₁ := untilClosed (tiles (g'+1) (low N)) a₁ r (splitLanes g' M s₀)
      cfDescend N rs (g'+1) s₁ a₁

lemma cfDescend_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ rs g j s a, j < 2 ^ g → StateOk N g j c s → Bit a (512*j) →
      cfDescend N rs g s a = true → False
  | [], g, j, s, a, hj, hs, ha, hc => descend_sound hN hn [] g j s a hj hs ha hc
  | r :: rs, g, j, s, a, hj, hs, ha, hc => by
    let z := squeezeLive N g s a
    obtain ⟨k, hk, hr, hb⟩ :=
      squeeze_cover hN s.1 s.2 g 0 (surviving N g s a) j hj
        (surviving_sound hN hj hs ha) (by simpa using hs.1) (by simpa using hs.2.1)
    change k < z.size at hk
    have hpos : z.size ≠ 0 := by omega
    change (if z.size = 0 then true else _) = true at hc
    rw [if_neg hpos] at hc
    let l := Nat.clog 2 z.size
    have hkg : k < 2 ^ l := lt_of_lt_of_le hk (Nat.le_pow_clog (by decide : 1 < 2) z.size)
    let M := tiles l (low N)
    have hm : M < 2 ^ (512*2^l) := tiles_bound l (low_lt_512 hN)
    let s₀ := (Nat.land z.red M, Nat.land z.blue M)
    have hm1 : StateOk N l k c s₀ :=
      ⟨fact_and_left hr, fact_and_left hb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hm, land_lt_of_lt hm⟩
    obtain ⟨k', he, hk', hs'⟩ :=
      splitLanes_sound hN hkg hm1 hm1.2.2.1 hm1.2.2.2.1 hm1.2.2.2.2.1 hm1.2.2.2.2.2
    let a₀ := Nat.land (tiles l 1) (low (512*z.size))
    have ha₀ : Bit a₀ (512*k) := by
      exact bit_and.mpr ⟨(tile_bit l (Nat.one_lt_two_pow (by decide)) hkg (by decide : 0 < 512)).mpr
        (by simp [Bit]),bit_low.mpr (by omega)⟩
    exact cfDescend_sound hN hn rs (l+1) k' _ _ hk' (untilClosed_sound hN hk' hn _ r _ hs')
      (active_step he ha₀) hc

def rejectMany (N g r0 height code : Nat) (rounds : List Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let s0 := untilClosed M0 active r0 (Nat.land z.red M0, Nat.land z.blue M0)
    cfDescend N rounds g s0 active

lemma rejectMany_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat} {rounds : List Nat}
    {s : Nat × Nat} (hchk : rejectMany N g r0 height code rounds s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectMany at hchk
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
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let s0 := untilClosed M0 active0 r0 init0
  have hs0 : StateOk N g j0 c s0 := untilClosed_sound hN hj0g hn active0 r0 init0 hs0_init
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  exact cfDescend_sound hN hn rounds g j0 s0 active0 hj0g hs0 ha0 hchk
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma k (g h code : Nat) {s : Nat × Nat}
    (hk : rejectMany 218 g 5 h code [3, 3, 8, 3, 8, 3, 8] s = true := by decide +kernel) : ClosedState 218 s :=
  rejectMany_sound (by decide) hk

end OMA.GreenFiniteCertificate

namespace OMA.GreenFiniteCertificate
set_option maxHeartbeats 0 in
private theorem tree0 : ClosedState 218 (0x2000000000000000000000000040010000000000000000000000000,0x3fbe8000000000000000000000000) :=
 (br 115 (br 97 (br 119 (k 8 14 0xa98856d2e928b7895dc33891c0b018ca2ed9c6d878ba9549be239ae0b01816a72097a95f1e2ee26a08799742dfc26b816d72eb3891c0b6b816d7671125afda5d4ba2b640605b5fef9c772e9dcc4aa627289a1eee5b28f5edebb2598a9259243ca6a895a52cc50fb8312f5210cb313f08538a5721b4be1785e6645d3a52587ec649ff739069c8f495f0bb60e5355ef5e3ae642ed54a90b78856c6ba4ddddd202dae520302ca77d25dcba294611a4db7b0054f09edd816858c487b9dd48941685bcbb10bfb1260a417d935032af9a25cdf1d718bb24b6f18a1f70c548897bae313f7254d46dad) (br 125 (k 9 17 0x3f912b5e05afb78bfd4fb17c6651c2a374e538a66903ee23b6163efe88dbc33d2a40e9f63ece75341cd82ee51030e61dfbff879f5342394c18641f6c239253d4c5cfecc05a33ec3c410f7da2e6c8af20f233328ae8a28b01fb48a5d0f91c0b29871332d5157c0ffd9fcb67f069c26fb3de4e151b72abfc0ee4990781e568e46fe11c562f51a79231a96a0febff628b62fe48bbf9fd387df17f0fff518fff7ff10701451ec2c7f53a4a249238708bc93ea8b2e5b20309a90985ca853e25842951f15d0db53bdce7b00e0db616010cce4ee499eb8b2083b17336b81d41b5c4207fe4103ffe0718a0f3302d375fcc26112ffe2fb3de0fd3dce43bd7a2de1b0b94388add87f2bf4d3016eca74cafc3336882f5f8de8b4793bac066dc3b54ccc941fd28e26c585ea98e214e3af23837cb8717f2befd41521bb033443c9ad32242e57afbe91a62b531ae567421c57e8f72f3de681e3ccefa913ae5688f9a449ea6dd3417f7dcf76b9cd196f45fa685c0e17aa603c7e5f447c1797717c97545e9447f485133ae190b348640e2d265e87e887cb65) (k 10 18 0x2e294171df4e948a560c297d1729d28f945249443f758cdad990350300eb08075fa9a088b11647432b08caf7c3a50b0c9da425a1e62c4c7a84c5ce8732daf85fd0c5fd523e92509d6461fe85fd8760f8dfd3668d9879471d9599407118b68ccbd92897c6c65c38caf42cca508cf55842bf6c1aa310bded0762cd1684eb2233d0b4a132d24c4c19500f3f233fe4672e1f94e24655991b686454f12cd438a61fde7d6b2145ba634d03e7177a559170c273db0e131a0681c8594fa3ef484d5a17a385673a42449d6ec9a36219b3dad524c5919ea8714e2492119957cdf3a7d2d5b26164eb4c4c2616169369f38acdfc7889516224c4a0c18ed5cbfd9f47bf65ba3d116c6bec10b2e625295c6586f729306b28d302faf47c590deb8f888cfaf7a8d2ffd9885f5ed10996d94f47e3c208ce487c5c7d523ef996aeb4e3e9442fa19a713e868072db84f4f6a0071aabe9ddc10f9997d53ffc2c78d3df8b57300efba6148fd6a1978b9a3ecdfd27d814a6fbe87bf60cfbae283e961e1e8f8c52717e2ef8bb02dfd2a462251f1f558ef4a1f6615bab9c564ffc4803a40498ab0c8af5ef7a752289fd2494b1471e6fbec6496011f02fff1afdb50d326f7e29a469023ea4728112ef9094b464b0ceffdeb8b043443c23562ba7523bccc45831ad38ef8357f4bb7d39cfa47db9f668974e4b7de747d46dd09372e2e693b391c8ac2cf6729c95864a45c0599b67e3e91c330185d966528417da1f75b0b3dc00ffee548108c4b43cb9b01f1b72f69f6b672ab4bff05cfc258e2255cbbbd43ab0cc5de8785ffaf317f7c4a7d8505ab0a6ec9bfd4743a628ba5d8aac03ff2e8fdff0f2ec75a226d3fa7fee84a53a40b31566f42f414fbb7852defedf07e12daf5f9ed7de201fb563d192d930bf5471e5d104ca104226cae27d0e8fc5f229fe14efb2290583f89c54d7ddbd93506f2646a48f09a3fa2140b821e2b3f2943ee1f9f44777a87aadd4dea5c945f4463f9217cca085db1a05e9c66d239067245c6f99b67e3f83e66df10e9026f8fedffa5de98a231ef2d74059915b7761a6e47c2e27f7ae2c73cb7987c01026594704c71023e1dcc50f99983e21f3ff84a5376148103e8e8748a21e3f2914a102ca51ab288f2f443c0b0218a13f0ef74bb4dc50c6cc62be698fa9df652f))) (br 89 (br 147 (k 9 16 0x9203dbe3f342b8f8570b5f62e3c4951ef17c0d9a3e16288f93ea8aa3e07e32a9907c5faa4943d903346afbad85cbc9205cd09e4d49ef13e1a1754278a3afbc2f8d6b0b8f009245868879053e6f9f978d61b54368d6b42c783e172f9bfc5261c47526a8db740d1f9a1b4683ea3ad0b1e27d44df3f2f76c8d783362e6843acbf1b1e0642fbfc5926afc2c06512794d537c0f1fe385f513266635b4a5e2f8ccc388e97f26a944198cd1b362e68a9eb8f0ccbc6bc02ea9ac363c5e3e6b24d51297acfc4aa2f5f1540723934929406278ce2f1b29c40383ec5cd2e65f9cb90ad666ce5ca2a3b87148d28929154f882ec662dbc595f931e598420924dd91fbe03c4dd125449e01c8b89248668f7d510a42c592554b4f800f7e291442bb26c1fbb130f4a4b6301557fc62d14cf7cfcbf8425878d00f1466c2c94985f8518e2b5a14cd9cb9454770e5cc6301c7d443c5f0fefafc6cd73bd2f88fb0f66d7e363c12acace28a46dd336bf17b4f98d74433a635b5ed443c630f6fafcfc4233664ba1f8e297ab2a84a3eb3579666f2791ebada3c5d9aa5fdd8908405293e10aa80caa64fcbdc8dfaa7929b79891294f0897b36628d5296f017fdefaa992fcc6257caa4cff) (br 138 (k 9 15 0x2fc40cd2ea8e481f8a4fcd073164893a734856b27664d2cdce2e71cf78ea03f09cc4d4cea32a44b33411a7765fb5fbf534c0f26a8030789e722a76c4a75a9e3d6251664c29ee27bbc0f76b6998f1a784e4ac0f007a289105671d9a392ca25df8e01ced3e3933b18cf747ae719e4a185027bbcdbef8ceb7426a27687eb372ce07d65510b1e91c9473d67960e772f5f26d476f669e16303e9c32fc189991f08cb9173df3d50e0cb95f97f37f9ec2d89c7affb43b85410f0cee47233cdfea1c5fc4ad0e7b2e5c8589410f86066df5fb90f5ca87b438e77233f69ec343a5ada087d13fe757fd7c1af6989cc5c9ec7635c1177ab9c74f88f5663e2709f455627f7cde149ae5ef8e5beebc1edc86abe09848e472395f8d4f6633b5f1db44e44f1fa9546a2e78f588c6ae5760d4c46f318ef8bff37d893a29ec01e3a3ea31976edefd4bf39966b626632e2ee0e3114cecf4c92f) (br 148 (k 9 16 0x6b6f01c4a66e4b112fc51229a21de9c42c4e32f17344a5266c4fe92d52fa8d36bd6a97c24b722956341f2fdce2ee8babf26a0eb653eeac41c67657777482997f071b78fb675d8d74d61e124a938d6c5dc9bac43bccc16b0b16739f6d233927661c37d136a98fe49ca32ecd967f866ed6b212cd85f0b2954ee600eadd5532903cea665f0bed2a72718bb7be3211ee2151bb16e8e8b6dee616941284de6cbb0fdcc03c9ba5d51173c6b65b2ec0e4c2c4f0bf8d7626fe3c379eef6fc51f79a0fe30bb26f75848fa99eebb925fa6d11af1ef34937e978d90a38710393de0dbf10bdca525466a7134945bc023f51967f89774a334937fc23bd753689497e9725cd52e974e13abc75a9f792d76fc965fad0e314b0f87a925c9176973a670b0a6d0e552710b709c5dbf368da3e708bf9d709a1c5fcee27963ae3a558f6b5ffbac2667fc017e41f9d8fc7429b36343c1841f51a9b5861671a0ff78169d0d0f45137e7b0a4bf0b3be4dd8163e5f99d2cd68f422feec67f7ab44cfb427f49a427f4dafbb02d47cc2ec21fa5d6a6144687bc58d91442e8ee1149fede3c53e0d199fba96c4221c4eb6bd81f8d4344b3e70f57048aeaba490537aac0b6f1275529807d468019642e3c4f8f605cebcf12cda1c0d01965e236159eca77ebe4b31abcbb4b07d2d5f74a98a9bdc26f367baa7738f4a0c4f762123849fcb0fca5d7dc924b37cedf8b43d127d258b92f) (br 151 (k 9 19 0x5d2fd046919cde70cd042c687fc525ae9797679b5a124cb5d020f91f667383eb3ed9bfcb30fdcbdb174e70f81e69cf7e5f90c0f041f134a439740700eba35e5501c2ce70fffcb545b30bc03aecd2a80e165aa2d9cadc27c0f3a4b3fcd227c7e34694f8fcbc03c5f2695534cb18dd0237d134d8d25669f2e0347e71bf76f6115d1ecc4c3e5f97fa483303d6df6c42554b0eb487290d5cd1a072cee88f554b0e82f1fd239c1635140e59ddf234a1116bf9631ba0428f56e03ce6f9beaecc76c7aa8f887a5bed879551e2a7ce5e4786f860fd547aca060d178078f550b2eaa80f34f70f9881b776d557407b30bc5997f68b08bc58517ce6b1790c51daa8f37c1faa5eed91af2697355cd941a7105e1601e697407b3a388fd64f843346abe065d01c40e59741f9603b6b72283e965fe496ba04559617dddb35b92cfffb5b20f8345e53643af91e55039f9148a5fe4694296ba04399a2f4b05f1e84435521de40e4b31ba030bc8f429631ba2aa7d140ff607df6f11a21552f09c40eba438852d74087b2e3100ed2f3d335dd43f1feb32cd25045981c9aea27ab710ae90e59967f63f2cfbcc0edeb0c43e85562801d5d980fea5d562ffd854733e700e4caa3e349e01c0edc335bd12269f0319a9c55e0f93c319abf892fc5540d066858d04c0e621f8a2e9a5bcdf69b3e117d666f8913116723e5ea40d6b359a4de5fd9b300e179bdc9b1df2c0720617a480e42bab6403f668e17a492ea8c50aebd218bdbf9c5fa490b786f9a0705e5d6f726c422172f58c4801eae68d6b039367) (br 149 (k 9 18 0x1738266c9c46bf744e944f89f694583f432f8f1ee5e62e4434f81fb445832505f1e73da2e7becdaab03b6493de192dee97840b02c86de81887b7e7268bc7c436f21ab262491e163901e1f6831ecd989a5016c2734c51bc4e1db5b3f634fdcc4d64c0c0e0dcc6b5927bcbc42ceaa663924b1e0e21f69aa18c5ba31e94b39c4c0e630c4ab9712897c461bb2a676858f822c68de57adde5e49aa78c3822539e1dd1d8477a3c0707d1eaa1d49fdc227ef5b2243fdbacc6c41f3101c9e9b21e174bb76f7b31b505ef8f48e6584c0e0db73ba2eb4dcb8b9dcbf099b69ed2f1f522b5518c79248f0a4cc68f8360b1734937463d273a15ad1559be193cf7311590be5d93498bd18b86de81807396b3dcb8aed058bef5de70ef2f5d565d1b77ac5cc49766b96429a4bdafdf842f2edbc6b560700ec49b2e21ad9448f7a3f64f61e100ef71addd93df879c7bad976497c2be1779dc32c21b98962f4829620ab69f731c6313581c993a8497b23c5e04d249c5c36f67) (br 145 (k 9 15 0xd2560ff7bab02cbaa74a5d360bdeeac5da543d2974705f7617ecebb0246abc22376446ecb033a8d3d564bb767ec46bb2ef84bbec80d9c446aaecb843e9b2e85fd433e2e5bdc2f17e5f0eee8fce235518f64aa0ffbb4bdfa6c1feeb76f73865d1d7caa0782fbf5f0bf9eec218d27c5f76ac765180307809d41aad1dd90d3acec49817ebea17ba90f4ddbdcc52cd2bb7b8ed8f6296b6434f5a6c9d7917473c4462bd61ef4f52aa68be08077495dddd019be5d41576611fd575b64bbc3aa9d87912ba438223c8a3407d49f8c5ce3d5452079a6cb3c30e6feaa7c4357691bda2487764c68bb17315bbcd5da61c28768272fd9ca98ce81b1c261eb007795a56c80df62ed09860b6710eec43577da35f89878c5b4f0a244d497b781ac5cd5d12b7c278d73a1edfed12e6e3c13a9d51f) (k 10 20 0x363d891eb32633a24d7c25f3b526cc33cd08e0f33f78cf279c5d99c71385b733e3aed3b53b1459a77b5b72259c68a9b3eb270c068ce5edfc2768df3526249244af8bb93661f623785e8b1be3cecb91c30c940e0be08b9938b1896726a442f65ae0fba97a18ff03e5e3ff4c7ba77a83fa7348f179e289128fcd6d007bb18c49300731f10bfac9030cebc96184fcebc94ff03e265cfdf59ce9d1d71c7fefde5f0400f53bb44895b46f5a1d1324890fcd1ae186d1ad67f9acbe083e4d0ec2da00f763189261bfc4890bc761eb24866b3fc0f899dbefacbe0879eed31124cda131ae19873fc5fef0581847c91a54c8b4797b4fb56c80c47b685f0469bb09c78576c6488f5981c9a91ee038d7ef4930c48ef494d87d43e0071a1efbeb87049e23c54eecbfbc039714490c17f5a9dd931166d00e0070d1fd4bf535fc90f71a8f3dcbfa8c5ee317b87587f19a17668703671384fcdf73fcb9aecb9fb97c167c60d31fd6725e17b13c49f3167f8bb672fef0dbbbfdda61bcf6dfecf0ced0cdd59cbc3bc693feed340c5ff897c672fc724e1598d333f8e334c7e6cb19c677207f4ccfde25e982f4de770a27de481f35cdfe3ff199c1fd3821edf8cf8c1bee77887768235adbc79bf13f348a41d27451b0c0e1f275421c9b3209b79c21d1f8188389c6decefe317ce11b65ce2cfce77953922bb5c124b9db71f50af8c5762f9c552fb9d1bfe9d11e6877671931b792ef1ae40d7f2492da5cc68743838c386164d98da386164f3e9148a4bc6d5fc557764354c9f0838f498d5ce16dc98d0996677937257140e0ceda34e1b5dcf3827b94de19619dd970c9b7924d997e92be39c08a46deee4efbd09f9d36f249b1026b9b7cf557ad4cd3368d344ef4392f47e6cdbb4cdb734a133d2273636dcd48fdd))))))) (br 95 (br 129 (k 8 14 0xef1de34e4bf39930ca72d49c4e469ae865b52739a2d4333f9aba3d4987660fdaeed39ef1fe2dfece237208fab92a395fdb0848e392a27d9fbe194d9d5e90dd7cdd3b47e395bea5fce0e7add1c9787e39526ff59a3e4d179de767fc94a4299f83417ceb6e9a77d5c8bb24bae4ead3375c6f17f4e5fffda77c73ad9378ed1badb3bc37b51e9cdf35740e645fd51bd6c3eccf4e27dfc91ca58635f7c87e48673d6e81ff94208673a7eb549395c36b30396c07df10ce600e876aeb4e6928e6a9f14a18d6f9ab449ed18f26fc23d336ff5c89f1cfd1c8cf7f26a866351a70cd3920734df5c94f7f341becba34d4f833467e638cc92e7a9789f067bfae0f9688de86be7add17) (br 117 (k 9 16 0x1f172495e30e3fbe94059657cdf7f1e4916b047ffcdd4c9d75fd0642c11c69e6eb269c79fd5fbf16be6ea2d9fa2bac917aa0d22c35e0b5bdf981f53f6da8a3da5adf473a88b19f33fe1cbe38ec1b1f31f9e286635389be3b1bfffb316a4d3fd37c8c46df5ec5385a491c3787c874e8570b6b8cbc55be613517deb543cdd6afd34d5648b85adf1f378af6fd3a50cbbecce72a9a7bf9a14f6bd684775aabf06f38536bd557ee7e063ada835bc2946378139fab13639faf035fe3fe350211ca51892dee7ea39ed4a76f1034d171b50e06dd64b9c6f29c6d69d80d015a21c8e739cf8d949fa86d5c4944b85bced49b3087555f9d4bfa7922e0b8f79d10f379c44e6dc87006b6421c57fb11d9c47b90d3a9171675be70c73ffdf621d2570af7e53c94615e4afc86e5212bad1b248a2cb89e33cfd45fc9b128fefdd) (br 121 (k 9 14 0x11e7b9ff53bf8bfa7f30ec55ffd99e812fc398716ba9fcfcfd056e97509760badaa2d16b38d8765b04e1fed954aa1fba3155249a4ab6cc3fb3aeafc5c238ff16a17a0748d2fb357406cd17aea1338d97408f85b345e2e65ab7345e154d178d4581a352f6713efa851785e347f425f417c9caff746e42d2a1a3278809784657ec79e217a4d8b9dfe3ee0e44dac13fc31660c1ede8b45cd478bd7fc9a3fc5e6a7d17e381bf6f0ec79b4992eb48bf92fd75e47f4e2fc6a1be646de14f0c599a2f6f07b1c4ba3fe6c91dca00cb2022397369f3ef544786f438bba386d57cda5746f3fa32adb2395d34864b46aed53c925befdb09a48c8343126fd745e9cf3695df21f23c348dbe4e34d1130e22aad5d130988eee6c91c332af9f28665dbe9fc3fe6d24655ef5) (k 10 16 0x27c947af30c4f906950eec3ddffa32e1f79225d91ce99ee4de8bf151704f3390ef7157b0c4780c1f2a1245e143ece5e799199e6823b57ff9cff9919cdf462e6f8f8670269df5a23c7bdb8f27bbe02b2ff887ce437a8eec57135ff3323dffb77a85fb3ab8fe540fff5e09c57043c48c959df30c81ab93bf688e480cdffb21b5c876a57c9245fb3abbdc8657a887ce05b5c919c5e9b7e478af0c0b02d5f2487ce0d6e177ff09c058bf9c1099b070b57afee63d7fd02c4242ee65c668bf7c95b81b95bce97e2f47f52745ff50cadb3587644ed85cd3582cff16c2cd6b99ad764d3a963c79df8b557d639095a63dad6c80cf72b8aef75b2396b671fb09f9a893ec788f0df37db92a06be85c1b26146d73b939c3fdff89bf068ff9acf0d68160d42cff16c1a8b1ae5467bcee17340b02c0978b43d238af785aaf274b5eb9212cf0d0b78b5fb3a1c031904ff43ce8875b2a27c1687f7e61d0fe2fe274aabaf6104b55c1afe26bdeeb7ee191c5b7f072438bbfe55bd3f980b2761f989f05db6f1e6b70f4a30d7f44721c0f85a88d6fb07d7bec88709fc3f6d88b24d75f8596e89f67daf61bddb01f3fab4027a7d1fbbbe05b34bf8272c0e896a8bb72d515afde1fa2a187e8a86ce2473847277ed6dc7d43db974ee8273448f393bf6b2e0bfb42fa2b6406068cd7cd73eefbd23039cdd7d26443119dfeda8459cc6477fbae0fb4c52a37853fa865ec37fe858ded30cf60d7e9e70ed517efc86af2e181d102d37bc45beedfc9a4086f1a2fdad697f6fccf7462e8d27492b7ccf746cb91c722d13ed24edcdb91db3cda574d6ed6dc8e0fb1b279bd6f8165c834d395b2031f47c7985f1e9c597a4f2fce57b9996dee342380a312471d2643f8d06a4d9b98d78f1a9eee70f96cc8df3023b9f7467b87f4ae952ec1fb6e9b25450d690c0bcd6de4a8fb87d9fad5)))) (br 91 (k 10 18 0x117492c37e6c1f6c9362e02634b568c331a7140e63412592fbc6207f1473428f6c57ad0b68fa5bde437eb2d8cf8d2fbc416f728c698ba4926a6337de92e4287f19a2d16c9820786072e6fc505bd193043148c0e78a9133c88e58b4968c5f2b20d3f981fe40e539a4ae25498c415b7d8929dcf25df8e20c49b5df3a73b931be93eb0c0f190e50a1cb159e32d188cb6007770f182759e1bd09a3fbd4b66975865fab525e340cf130cf726f443134609a33cdd5efd07b467a5cba771c1da5ed6378e7a3e0068d7c579e8ad1f8a16f0f12f8de39e96c1b2d6e3237d580d7c1bf1467888617f10f19f224c31ca4d0c68f772b7c068cf7ae30238be1ff39d69c53b525661b0cf7189bfabc45f80cbf32be8c0e1316f1c8fdc462392cdb7cf57c1a3e8c868e6ad19bef7c41a1346137bd54c79e2ea0adda57c7f20e91ac8e5393ca60c0d9994fa4d28ed9a41b3320a31714e05be6b4651f207b31bc0ef9039ab9fc36de0de908dbcd60706f4c119e8d1c0cc6cb5f5fd2c0deb47b796c0fe26b5388cb514c6f4af8238100fe4331b1f1ae8ee50e5a20708ee5d7deca72f61b330b5a38e297a423a5a3eb8e0de33b941df9be1bd6af0ced7be33b5f533005bd9b0a37a258d87f5f1840397f9e83a38f90074601fcd380441af87c6c87e748038af2b7a9803ae23fab8e221b3648f6a2397d46d506cf1410cd397ed90406c1561e06ab33e4d7430be6b4ec11b79f711a746fbd6391f988fcfd0c90d190748439ee37ad08c71e97b0dabc43b363f9eb695ade31a337c19bd0d30d111af85b33df0095a3f1960ad197e6189068ad1af8de2bbf0d19b5fab47e221912aefcbf730548d36c96236f7354ff) (br 87 (br 119 (k 7 11 0x6f552a8c753be4b55f21d897249686190c32a6da320e46431adebe0a79abf5a323d8952492fd4d5fb2d90fc80236f26343426b9ae1ad6f19c2f2fa308ea74fb5797e5e345afbc7522d8582ff75b52d7ab045dbd0d87aa77cec92e1f93b2b6209b64d989cf76970d1dd) (br 92 (k 9 13 0x3859f6a40efae30574c2a62840e4e8558d0a98f0bb42a49d14a10bb42a7b2ac42077d71a5bd00ba94a3f7052beea8ed9788233ee03ad8b514c3b39bf85433ef347f3b8075b9a1f44fb4117e2934b603991fd356b1f5922f8a33421a9a09503833d4be20744a99de0fb9443363f52f9533b945be0db0b0a84e2b57e2b061bcadb118ec992f153ae3f753541f428da072a8adb3cbad100e20d18b56abb54c0f14a9a14dbc18c5776c708ae303f5924488eda7c03959e1398c3e4f0f57366c91c4654498a7a8624a995ad97a9ba03dbc216f16d506c43e40e521351e30fe1e3f80dbd43c100e3683646b640631a337b38aa364b63465380755b5f207b11d58d89f46de54632f52be290d98cc6bfe4c66350e539b57d1dd157c8367adff6490aaf568fe47ce2ff1a3afe29aec8b6a5a807e78ce631c5f8c49aa2fe71af00e5dbcd6a968f87ac3) (k 10 15 0x11715ac0f8115e76352f1e6798748cbdacc61f8a798ea5ed6bd9198c3f171b3ebc5f7d98c5292f2ec6cf5bb7faa7101f45f9b581eea5e35e14ef8087f258ad37d518dfeb142f857ae33787c6ce610c30bc1ff30b752d5aeeab5b816ebdfe02c7125ad916ad71b25f523670181b6f85fd9071a76a179ee1a28b74da4fd4a85e2be49474961d15e299ecc647743e8e5d1aeea73ef3bc7be305c1017042e75ef5d89c71da830dae0d78afa390c2e83399ec05a9caff32188a36ea38b7ea78e6b5d12faf79dc91f60f227a810b8d45d77d4d04ec54d9ddebf865e510cad2885fef7e448b6885f046f62f19eace2dba6ba0c4bebee8b9af49a01433c8ed8657ae3043a12d6f0af45458af3251212f526fae8050fc8162fa8c31b28a90712ef7dee7b95eb540f114730183e9a832afb1b0be5ea40d9cc298083e37140e1785ebe1f6f0398d9e96cbc062a63e0bc6bc731759003c654c7ca9a25de2f1729f5c718e1686198ec4a86f4864b47ba0bc061664c5164ffa2a0e030b0da8b109b4bc038b2474ca95f0c81cc75fee34cef7c5aa16195c613cb213cc7591af09e663fda8bf5471e41b19740e01c5fc616c3f140e9734c6965e1466944a81c51b528a0c1cfb4103ee1181b7542c960b683bb8a20e481477529ad4e8a5b2f807826308f4709e018109e08f472b16ea3168a7a3d1417db79742ead9a380c178039ce2af885b51ec2dc603c5a39507b03aefdf9863d08cf4caaa18648b3397af85e3e268bc6c1baa458619c5d0defd873012038e2fb03e0901c6c01d43a31f61c41379b0cbdd9de4aa812282f0a369905cbf7eea9b3))) (br 119 (k 8 13 0x3590fcc3d9abd2fd6a0b291a15bcfe9f54a3087e6357a2fd48d219da72a518f37a1a477661158e41bd6f30bcd5e83b7a2956346b798d5e85e0d59de77e16cbd78e1ee1efe2956368e05e6af434c3442babc02d603f5f98020f5781e766af40d96eb169a879eb5b47c72190c2c2f6a3ce90d681df21e03de804612870ca9b223ab5234f2339ca94704521a9ed6a20e160edfcad4a3087070b29016fef36a357c19c55cab92d58a29200f9bdf71e97e8279bdfa6a1e1a876576a4b02945ec8c35df08dc9f5e66af48f230bde66afe0348e033af14c7723a6d5a90ae7ae06c4e5303ca7363dced15496d4273ca5948e242ad46dfc218935e382798d51e1a491da1f075ad864292759126d8fd7f1) (br 125 (k 9 14 0xb8f50bdadf62493dd8613b481fddaf0167b1ffaaf8ae6b03c0e01dad9c4e603c0ed653b5daf15cf6818d61d01cb5079f76be9c058745357ed0d6af6a1df0f580e1f06cc2bc779d95ecb91c1cc769f1473bea5451d24821d3995e1e07873462f8a4c3e4510f1b05339947b518ca8df59382f512197b2bfc53e0d57d042c35b519ba263640e9cdf547821e4302c0e0dbd842abfc1b87e663d61cd1f57f0bdebc3b4e24109a30be82471dfc877e8ae1b233990716c3e8817f4a68e3af38bdcfd8d1181ddf0a3470f6b8d8b5a3918a25b356ec637d4f117c1f83859af5d6a14caf0f8c387524360829bce8fe21eae0683a1e35878a948a68846207ac3ca60d1c5229b55f1e62f866ba38d70c6cb509a08794877c40d0382a37e647d5fc75a70535f78ba97f2e38b576a21a858473a07b28773f4f17dc3f307cd7446d3e47b5eb85f90ff4c70cbf965131c31b0b45dae5fce85b7647afe24d6ef830c8e1e132fe8a917ea27f1ee37273dc47d7e608e768c0bdc8d5fa3dafefabd) (k 9 15 0x3ecacb69200f120b82fe2fcf75fefe4d411715feaf3a513eca27bed1cc930a7095a147382af092890b0f17e927b5aaf8b514dfdafa843de77ce80f838c579be38e4499b6d778ae44bdcded45fe743d8919b3dbaf3a316e245849f007279f6e07544af35c81636f88fb1b72f51c2db858b5b6088c61fbd85dd86d3d9fc20684ec385d10ce3611dddb07f4d23bd5a74748d48f1238afd54676249934c7730a7953452773a1c2576f629f79d3dd2c0bb62d8754dcd1845bef642353ee2905db2651137b4e5053e410b423c5d784824c4907f6847d6a629838c2e6ac3a571bd8cf444dfe74a98421f042c2bf5419b0cbc93b94f42bf8a301e5235acfb421acec3d19785234538581c0fbec2c6c291af4058073953127dbb03e0a3260afc4610176cb7ec5b042164a6f890a611496fdb387d81572300bd72347db50bc3c3b5ffc5046f78fe0769c0e0fe85e8acae2bd1c8ed857a384779bd5bae1d98361e2af03c3a5ed78e497d2931cbe165fa48075b0b29e502c3e363417c5f7f35abc71b02c9795080efd9e2ea227c7e85783fc4bf1c217f2b81e921d03df656361db235e78f09dacdafd5f28d861977f2dbefb9f55c728a9970bdf7ddfc9d5b572deb8614f89f6e549fa96c2f525f86bc527ec49e56ce549fadd931ac922aff0cf17dda84be293897ec3d0a31e284fad721c1f07f18d90de2bb218844fec4ad06f7124d48d77306dfefbbfb5c32ecfbf614951a4fabd8f)))))))) (br 117 (br 95 (br 141 (k 9 16 0x29925acf805e7e7d55da33a3d8f7e1fe2efd97ecfab8491e7e47bb247bfbb991a77e0955e7f3d0d7477c7d5e10cb7e2bcf930fc3fcd3df839e2d77f00bf3fb1f9e7aedf6f61fe1ffbefb1fb85a69c477f8ffd6af8ca2d7bccfd1914fbf323c70fc1fe99dc89f63f70c1844fbc7b7be70b4cd343f30a354fd0ed7a9be5b0ffd77e4789e7d582dabd9fd343a6c4544abc4f35ad85fd8b605ad9f57ffb33c47e465911f7eac5af8ffc69e78ef1fbe0b266ca5521c72848320e8907a7bf662abbb4c524d0dfc9243aa25cfba95955af7cec5c6bcf1fe1f9a76e68429df3297514888ae087b67ff98a5955e2b88894ff12cddfed1c244df753f0470e6e6389e70e1edd509675a61b817873692cd0dea8963c4f3e0fc08af073f87f8ae137e62b9ff5cd3df0afe615eebd6bf7d3887f9095cbbbfff5a3e3cf3ca5d41fb3ef12b8b3d7dfe5bb5f04be3ab7dc99ebe2ffc4e70937c6b87e6eacf6a0ff1a5d0d67a301b6b071d2d4ec9e1f7665a51df72d4d65314528d08b4ff00b839116ed7ef7f1c3fd741f2d9a9445cfba93a7) (br 143 (k 9 14 0x4a538947d270c8ceed9bce06c34b0b94e9569da69bb432bfd89b2190fb26770f03219b45962d33b92a47398186aa1c7636456525bb44ecb925aa455ea525a2fdbc4a77ca29420688941ad32bd69a7249bce5f8acd23f14e52b1a2a8f95784bf02e4c24c97fa60428f166bc970902c94271f7027925f9ee972612e1459c25f9db2612645f8d9251e9fddb1483646165f90772c9ea29148e2239ce5a8618c712fb56e9e4e79d6a9ca525f85811e9e4e7842a1c76e070ceb571d1496c8e965525c9fa8e710a871dc31b5b229058a1c772492ed863ee1d565d639fa865fb3ed164243f6e28abd5ceb6345b9365a91c8a362c82fad39ce5a2dbb368cfda49cf195d6aeb573948f13ac52e6a91a62954b3d325f2f59216ecd1f7e9610333342c19e92b2585fae78339e53cd4b9f) (br 137 (k 8 12 0x430e6190e05f0886438e7855c15e3cd31f5ed96db73934e08ca906fc72c3343be1c4f4b723344b62dc3bdb0ef6e085a8d529cb601a21cd1936dec2bd1ec8356bc860b255f08dbf6aeb4e295bb3e10a61843607a52c968b7df8867714612874db7b0af47b23b94ad94e0196cb72919a2de2914e47554779150ec4d84a44a4ec116f73ab81b447fdbe1922507dca25df7b8955f84df06d5c1a32068ad) (br 140 (k 9 16 0x35d2c789369a5646207fc955a6dbd8a557b21da4a174497a7472fd24b5692d9a6c29c7ec9a687471714b3c3b6d7e7cb5506844b38e1629864a1f95688161ba57712c35b243dbada7289872ff4c1af2d8ef3a295bd34e27326dbd8a4650c865fdb2d94b7bd3a38ee1f88f78326762192ff4e8a1a9ec94405e9db28f790d6cb6eb6cc7da9698a2a47ec43f7715cd24436eb0c69d114b13b86f0c1ad329c39a715efb8b6b090dc636ae5c38018b474b7b936510a6ec2c50c396dd87b5696f74d96c56a42b42b7a610e53b1dd9d387470371c398471ffe3c6d69caa770cf4f0d6c85861edd6f382914ab0a69fed712dc2689f62d52161534e3b54548d1497e77b9d6167230c4a3704b76121c894e6b9116abb38e59d197ec6557a255b6eede12bbfd97169b8ee255a3b9e2dbad36fd9551bfa6ca4391129de4a448f25323b804b656b2e1b5dcb5139f86e3b85b3c53bb94eb52e7c9d19f743e92d61208f6c785842769c7e78ed3fc22d38cea5b625195e1386bd2734ce5b643ce4ee7cd329d38896edff10ad96dd6a91f) (k 10 15 0x1de32c49d10994a289de0cd3960890e11c659c7c5c6995edfef13a3e11b30b582ef1fdf621cefa5ed033b3084c88af8ee8937ef07d28ee4bd317cf842627d31bf78770f8d9c87e53bba14a4b175a14a5b108d6a52c52c40dde514a64b69c2bd4e95bc3bc193adf5169cb179200bb351b77e126de98d39744ee2e4e96a881f11d76ef96a4bba52d7b7cd3cf8957e185177d7c21cb68b19fef29d3b313b6c72947d8c79c228ece2f6b4fc1871a165a9fc127463dbcf171f0e43f826e259ff78b32f9fdfd1104dc37e1c6e97de6fa9c0ddf9d679ae48bbb865753f13a42a27f4d877b9d439fbf9aecf1de7544e793c20b7ef1f635449bf5b05ae49d336cc4d20261ed461d6e3b5ca73f826e5397c5ade192d3716a44aec41ddbcbfc276a0ad0f88fe7123f7d24c858ac3e19c6e736b23ccaf84f5ab1cc77fd6a978e926ec34e7fde08e7cbf35c96f14f9f1cdf83fa792646fb3f8716f3ee47d29fe1c22face10ff8e2e111f065d31fe46cfbc4a0af3a9647bc329108a5291f1e7df66af15d154e4e99cee443b84f722e0fc7c2f04dc043dab91728c1d754377685710e6ed610ed755c8444f05be1f1d07fb030ffc39b71384746d722747f82ed70e6e6961cda2c8fdb7cd953042138cf3d1e08b7a9d5e956836b7c106db305be1c5adadf0758e472dfde709c9acb4a7e16f29d6bc5d2c90a71a2e37c1046cc33ddb78a267f3a79234f1c339f9e246cd27bc3bdbcbe4415d6c9a74a1699dbc491a5b22be3b4e10f784f827099e4d9ebbf0e12233c48cf67de1ec345fec4d83dda8eeef0dc70a545bdcbf3147b2e157923fb66d41fda8af8eeff338f10dda91ef16108733a8f52d44f04740f1e9cb51df1f5e4b90e45c2233c4f7dff3c3))))) (br 89 (br 131 (k 10 17 0x18fde1b5031702c7ba8e36d1a63e261140fbe68da133b7915888a74c7c15eac6b5b786dd767040b916b4a369de3db5ea63bcb09ecc7ae7799cd35b9318447c4d2851606ef06e819ec1fd714acc4cd37dc667346b40c6dc6111f134a28937289c6d39148db8e69ac223ec6269426f3608f79dfc279266b06c27e1d1e1afe06a977f91735d991e1a5b27973cc06ce5233bdd76471816f26b0d6f095df9e77cd47868f86d1a3fc7bb30f01be719ac35bc31d1b22be9ee6a3c347cefb3cd8344f86b5b794400c6c1c60ff1ee2544d706cc61d761fe4391251661e2b9de7f91c6523eafed11269d9f78befa170ce7b34ecd13df530a99ed8e6f07bef627ad58fd40d3d8bdbfb66d4cc5c3f77f99ca6dda47bdc8cef22bed45786867e5793da060d869caf2b53df68cee5795ab93dc439e48be857d20ff91a22dab4e99986f61fc42374c6111fd31bc031b8f379c9ad619d6119e2481f79de2cbbf8433f7c4af8e14fb5b7944893c48eeb2644895ad64d64f1e313de2e4d08e98b09c9a367d97f4c34e134e8dd04fbd934e6d43df91595f1fc79efc1c2674fbeab9f49f453f15d148f7844d4c22e7bc5a9bdd5c8b87344cf379c1dab8fdc26f3958e67697f22be83f829ae10b9379c6f9371663bb7f7a08ce2e448efde448b946093d7540da22151d651c7fc495784d66b77c483fefe1b3066bb5cbfd9c250ea3d107fe657ea692d97928b7cd103769d75ea62dfe7e571b62b9e73844fa913f4476c4a0a8eb0893e945c1fea27e02e4e4fb5b4f481e0deb7d3c48ab87fbec5c619c6ca35450e1a55d7a4a267318d0ef575beab976a3149c9) (br 119 (k 9 14 0x6b1dabfb57947f78ee8227cae3fefe135b85bc223f0ff84bf89077de82e13e84fef89d7660fd462974ee440f0aecb911fa8fd07e1fe3bf5e68a3fa28fc8f78ee22cda26e3e065e8c50ae8fd4a27d17bc34cee9b2cc77f644abd64c5f0be946f447dc1df50907dff3f81fdffb128693eae88d39e694ff0f93e81ffafe2fed41e1dfc87d7b5647acde4623e65e29120ea21138c7857b07e8a0efed23cbbc5cf86637cac59626d7f94581aa7e45ffd2258aaaf84b447cfc41c74bf77c48adbc77e3a467d13895f29b2b7d9deb3224e2ff2875adc9380c1f14221fd3f07e10b5695fe49e0f14cf99f4d94dc1dff4c115719f9f6fbf8254e21e25cd91e00c666f6c51f13e27cd649de6887af63369f8380183e9b113b64f1422f25aa2f6b362ba2df91e1ff5588a032f847ad628e2838460359f999bfe5a91a4e4d0f16aa9c4dfab23c672cc8f7b00663b676a18467cef9fe3) (k 9 15 0xcba934c52af18ea31f5c74c8698e2d98568b249c374c8578c6c79a75419c67d06577d906559e7773b8e3c2755b4f1e78c0d5326f39d6cc8247fd5faa4b0ae920f331a68b9f07ab1fce58bbf9e07837b5263cb32f88f7f452b8bd5773f1e6661a665177c2feff6850ea64e78477b8be43163c2f91b3c2187e722f7afff2214788d960630fce5f50eff54fa260dba18de77d38889c7db9e31c51dcf19d1492f65748917e8a1ca46dc6363d58b3fb31e993e6998d583df9fb8a3cba4ea5e46e939c22171dbc97e3c66d271e782e5f24a8f3d557627505ceee58a09e67dd41f07e83bea0f49d9fa2ac921711282afefd912ed12e7c3b27f70c9622bfa1b55b4bb52421561fdf6677b78ce343bb289188ac7fdb3a224c89c4c789926913c56441fdfa78f3c777294427a60c64f5517de13bfd94d82be3ae5b505f1cbf0bb3bf9fd5d6511de662299c26d45ab120a75a745b5a4ed5167c7dedd64c2266cfbce36e934b89458c57f674d3a64e9a74c13ca67484720eed57c238fa69c451ec889d73a2c28931e6e98c50f6ef87631e522dd07663e5f5e34e3415874c5963066da594a06d75a76bc67df346bed421e36975f42c31c5d26d9a4e9c8db352e6f3cba31fa1fc52e911888a2bfc4369c43c10f1447b45711cdb3e94312276c49ef3408f6a25dd711b5f4cf947b4cceaee38f2e85cfa19a33431dfa8be41970efd45570ca9b03e29f8fe8a47bc42d315fe81c4858189e0fe0be9166e1e89bd51f))) (br 91 (br 77 (k 9 16 0xb62dc925bdcce31697d664b5b6f4208eeb470cbdb6f0d3177dc3adaa36a58eb6632eef695f8f052f3a396bc9976916ebcf34c7a108f69b6eb473c5bc490ed9924390e9f354a90463eaf19d2109376107fb0b94873c455f2ccbfa6431e4b34fa9ca4ee9f09c2964521fcd56254c79e7998f3f270cb2adb09c5776bcc3f998e836a77cb5b4e37d2cbb69ad9365ec562ddff32d87363a0ada7026cfa49e17b9133d8f9c61911ef5ed3c2c76cb4a9f93bd8cb45b72665af80137e64f0e31124395224f29665098dac7db3275d92d971c3ded7556b79fe2baa60dd68d35af38cff3bd12216f1e2545c15838c6bf15b9e13de40b0ab6af87266ea57ce358a8b8e79c1bb034b5a2d49c74e341b4e4abbc957cde49c71e709daa49293613e8eec8c7c845ee1cd6a46cbc8455b1e12751386df169b2fde1973ca587527f70e65b20d69e3ba48f8a5454caa2907df19a482303724f176b5b75d9c3) (br 71 (k 9 14 0x2fe7c1f238deda0f99fc71e14e72e64cfe34a5a83db1d01ffad41212ffc711c97c95bfc81f22df509e2933a17f1e981cb806a79a72540f8dfcde7186d61fcde569fe0f96ad804866fe048e0f85544479521c3afbf3571c31320b31df8d2f2a7c62d7cde47e68d269f2846fe929fccdaa3c718a1c0301666d57c55b62a3f1e63148f8bd88e04c731e9cc747abf31569fcc31a213b0e0f8d18947a21f9d29b3fa8e2fe3d306688f1df1f0e5de2a20d788fa101dfb78a8e9cd0671953197d0b113ac338c1f63de1bde4c968a3ca8f44e3bf3fc112d5eca46b02473bdebc56da298ff3197113bd8f9876663a2d3bd271f285ba5e624155b312da51f1ee95e71cd37cb4938be21cb4091c07b785c1556bf9f11ebe16a5a73951e4a1e5b2dc7f31975117c64b97584a85f2a1f5fe2fb1f26b5284cd84ac7e4214a9aa7b45422b618da8f33fa4d2c75f34b1e9c37431fe3c5ca714b3f1e01e5372f9e399fd38f4cb64791d9f189877726ae5d26881c42fa4d31e57cd5cf) (br 119 (k 9 14 0x66c57bd7eacef5f8796aaa20d3a11d6ebb49f3df6a3a63a8f3cc30e8454e47bc87af6af18769820f2af929cbff35747088287a26f7c3c332fdc8bbb5e5bb537bce0d3f282bd6a57c822af2b8530fdf34accdf15fcc7c111c461f25f3331a8e3ced7a8e3e5f02a1d51ed4bf57f956190be50ef34b322879a665fa6b937c5bca5a96a05e6ced279947b52bf3069c681bb78debfc279957c8557f9e6f3471f00ad86e07a4e1d24ebfdcaa3f9947f38c3ec8e0457f3790deeccd358aa15fe379e74fcab71c551100b789376bbf2c5f5a83e44aa0457b791c7ff7c0f827ec8f7fd4e073e6f91e87d91bc5fdf424d63b57c8de49c88975425a7cf813b23360942abe43a4796e4d8aa0447af94fdef7c8e2531c7e7cabe68e6f9ff37f1f91bf2d8cf2df5b4e53867bf6615f4e22dfca6f94e6fe507c22deda190f925371a517cdf1e66c3885f32074afa70a916f1297fffe57bf1) (k 9 17 0x28807d1b38f1bc31a71887d9e78077ccd088cc78dfca1eca213f5ae20e5c97269c7dea7b0be8537c57f94e0f79199d4f6f10e85395d20ccd038f92b4401a7227aeba3854a775d2191cce11ce9e8833ea1efcb104f61fbd7faf96cc21d249397ce5c7b0f66b71fd45ad710b6fe05d74c3d87b613945ad711a7ae9d1c2244a6f528f9088897f5af526f96c208f2adedfcaed66d6e4717c3e16516b6f0e80b3591ecc60657e728b7f2e380266a7756f805d5e4a9ef9adcd65fbfae200b7d0a3f4c2a21d66b15613855ac37154da2b88851fa7471887c25bc95c7561478c4a9ad68cd5fe3c9520be97b5842b1e34f9423cd19a1d1b5463227cd8f3df545453f2ad18c1e57f685ed471734f1953c5a669d1dcab478b81dd84ec8f649cffe23e116ba9830ecba8f96c23f9b5b91c0ff517fc859bc3a11dd5e68e37f2d51e245f45fd38fc707bf24d14abc79f53ccf3ea72e57c91e6ebacf66b3694e3febc71ffcf8af655152ae98a99d6fe7d4a9fdc914f6bc560f539ccf333578f3d31ceb7d3d8de6d5a8a9c90895c74b19ba7f3e21d0ec875e233c9a77d07f69c77a8ffe7a615f515f9eba3925ee21a213c558dbd8ec87430bac9789114fe670949daa2558fae99e7af96cc01f2061938639556ffd4620e65438a3dffcc2d79999ceac4223d3813482bd5d4dffcaf65a8e75611eabf8fe4417b21a995caa48ffce05d5f231f6a49d6fce045229c5c6dc65524333fa5bcf3f98742a75c66975e70c408bfcc7ce9f946c3)))) (br 87 (br 77 (k 9 16 0x18c5685545c4b7ee572d833eb66769ad2d975de785234663cb608e0915d2e4f9e29b32d8a56ccc7c1f842d8dba29cf14ae25b3ad9a3c966d5de7f0f285f4494ddd6bb649d2f1e9966298f12e4ecde7ab26491d64d984abe69f58f5515c6b9d5d275760fc2386cf94af3d88b8893f5a39a6e5c710983927ea2b32eb6a49844ae28845282006470661d93f52622858a9c9fa8c7832a6bea6ed9841cacec6f59a8751ee879bf198ad725064990a95f31b4c23a4e4fac7821cdbf65c36622d4f192cc91568520907fa9f506aea9938d70975168be477952362914c9ca723ab260ac8ef314a985d4a1cf0b889f9021f3fcc5092a1cd3a9c9fad52a152fc31f18acdba319cdc3d4c65a9b4166350e279ccc74e89f095c11125453ede685b8eab04dc681d1df5306dfaf8522c95a98a4c719959b743fc9c07a8015aebad8c56b5752b06cc25ba08f78d32b7e4abe15eb1e728a58c631b5783fb44229279b1498f8dad6aa843954acf6ec827d6912bba793fa9c68b23b3fbc8b69c6cae7c315c0580c67956b595f2a616a591f590d5dbc5b2a2f66791caa920758648d38056f7774d35ab726c15dd5b0356e15e046f18868a545ec040ebe295a6ce117d470e2560fe4ff) (br 92 (k 9 15 0x153584f5e5b12573c3379e563c28958f0f5f12e54795cf8ba60f8f228858d95cf052368a563d081f3d9489b27ea2900a4e49c6bc3b5af0f5e507c00de538f58a150fa8e58429f5fca769885c3ff5792b1215439e06bc3b39f518c080ba3e449ca8a6f4f199bb7d68e1581798a6304fcf16b2766dd90b2a17ca95a91b8f262db18ac6c5714292a76c2c536f72bc25a6e1c7ca4ccd8679cb47c2d9316e9bd3ea290aef3e5dd6eb88aef2ec949308e98d8de11fadd1e51dba681b115234755308daf5c7ca1107b1bf220f9c4372b6d906fc91e295ba6b0dd6c7c4d07d11669bd648f3667fcf17d271443a268be41f13570b2b5424e44939ffa8938e22bc8fe4a7790cc23d3bc8ebcf2ac0af62b888767fea634966d54c6113152d8507020af6423af642abe43a750fe5488a408c655a22a73f21cc6e56478a2b80f2397b17b50e5dab72216e79cec77556e1c48aa750e04078eea60163b54bebca7970d7852278b9adfe742b952915e7b0ddff6e7642d57ca9ec2c1093d95a986e92764ac11ef07b7187295e744f18e511f9d4ea4aa63f2e9af2b346e18550441b617d7b41c0cdaa9d7e2950b03ec7be0215e658fca7cd6792b0cff) (br 80 (k 9 14 0xa62a114fd4a71cc6c7d8d80823956367ac526146d423072a63bd4a47972b16e9ac49e9dafa924c7a60445ba0e9186073539d95168f8d32ad637f2a11bdd42d02eb471fc5b251dff58af3981fed29a71b2649044ec595f5395ba0a47d8c1f0f0447cde02c7e9d5fda1151dca29ed795e36b4074887fa995ca73b1b2b0c299ac692148fef8532c8785905dfea63b2e8f958b9e5b156f96c08074add24c3223af280429f5a38df29964af1b398030896b7ef17c041e2d47f7c2c22430f8129937f8e6b3163c5f8108822af6f8b4af3977f0e51db640c9b37c1f29ee8af0afc754f8723db668e5d51d01f6c3a06adc1f2cc3e04b3df35b791cb62b9517fac5499be2a3e3b4027bb5e4357b7f18d9fe01288a8a256e81f07439a9f940dbab700fc50de9e8ad90f58116872e3e457b0074d148396c099ff74e2d8fa190d14a9121eb1b10c55fc3e130fc9c861f020f9ffefad5) (k 9 17 0x67de6890d483ef254432af21f238523e6f53838f90a47cdef27b057c8569c8f3443892bcd3151b83fbc862667c6e6b23a6bff18af17ed45feb71cdca3797c76f27b0355a955f0af95391c2c211f0471b3dea83684a8238dc30bf5331da8818be9bf8fe3ecab3e5fe62abd4755f3fa9c6c7f07a9cbaac08423e29861e5eecec1b55a995f2b267c2def2513d6779e4c9689836317df91f2a176a3e9e7c92df1b79c67f8bffb5d17c72ab398fe660fba7eff8239876be191cdacced4131fe730ed6a974e1feacb52b4b338380ff39b5ad95628e73f219333d85849bdacd8ece62d4ae8efb331a6425469958f2fc9aeafc50b0d79f11c37a6ba116b16423afc504f3e6fb3e1d8d9539ab114987fa2b101d0731b2617ba98ecff321fe446341d4e295f226a4f693af147ef31d57daf82396d7ad4e51dc1caa578139d38d333e31474c398af17b41df78e9db36654e67e2953bcef1b01d6679e045f655ac35faf2a1f6be332b1e9b174cd30f8a7110e8ec9953f28e57f51f4ca947d754e10f9b763aa7112e208f47d30ce295ba208cc32d67baa7d8ca9dac6c2599b1d320f6ed33d6a7e533611d7c66c6c9f65b2a19f2e7e293ea29c1933ea0e665ac578ce9c6c0e6cf8d958a4c132a1f29f9406fb292562a107c32225453907399529c7c6c0c9ccac5baa42eaa874ab47f21472bd74c21da71433747f2522ac74e2b209d9d79452c61cc769cd7cac5225f845d7b45aeb075c3b3)))) (k 10 16 0x46e545116ec7836122c1c98d20ea28b8f5472ab84256281b450f0da09b13218b9bcf068cddb630971cac58f09977ec15ba14952716cc51c7073c7a3b95f61ec3de782be4471e2d51f3ec8c53147d8d8af14568c01561dfbc962a1cf22beeaeb045ae298e03aae8a463c2b913e6cb4d754578e2bb5a30e51f9b11878d63622b5562e78562b5842a639b7dc8c516baa295ebb3022aa1d2aa308f2ab84554c652d66dddb8d9f5e1ca2b667f22aa1b398c7a998f34dc55a22a2dd6e6288231e0f6878a26719d13bb66e6c170af466f38a5aefc22f257036b8d5b850e5ff2eeb747a062ff3cbd4caf8e0db395563618459cc024487accf07a18d1ae0e0207aa87407ddaad1fc46b83a1a335d9ef30938f3c57b501a7119902c69ae3c6d5af0cf15ec78c95f8123ca2f6156b83809db9e234a1439ae0e3de6d7e632b0c2276a08d35e387ab155ca17b2393aac1f8428ebef1b9e295dc2f605582544ebda0e190da2541b0d31d66461bf810e44a947189444c75db8e742a218adde36b5a11093dd95bb26c01d60f9108b1874938096a455e3603c645f639b92d10af1b11c605817d0e434925ef678abcaa8caf90c7ef25a243d606e19da3f8c25f257ce29fe510fead887c15ea8a4b0ed349a3d5ea84c150b9302e4c9b57c47c5704c7f1b560ec9abf8805da92afb1805955f6327175e79f433dff06f5e5261caad4e5f0acab97a938bac3fd50ac6dca4c7ecc255f047945427a78c79538584422fefb0f395e54e5f118b66768af04829f20e782bd5bf389157129c3a4572ef858d06c2555cff9aebff612913ffe4e53fea7f2fe252273365fa3f6bd81ff21bc8f294e255f1291fb02046d69b0dc95dc4aef611536112fb61b52a9897fa9bf2258f2a2ffd8c61b21192df00f962f89ff9f))))) (br 119 (br 91 (br 151 (k 8 14 0x208d566319e7447b3b18d8e465c71317e65986ab4207dc22114caccb96b83e5b6f7e5841e5b90d81bb533bc9f72f7ea96caac60db63e00802f6f6cfaf28e9cac5d50f7cdbe865e7c47afdeeb6ac5ccc8ac68673e77d51128bb63e5cb86b5bbc67c34122984c945e55ef3358426c60bbf733c6663cf38b439611e17ff00f06bcefe8e3ec9ed6a3a533c84de68e167923c7c12ac1f32e63672fc345f8f33be0fb9c4c7be3136707dce4f1be57ec25cdf6f3839933faca2cd5a190fcc4b0dcb702117e3ae2fd0a5b9cf8361ca18d81b432d5e03ae5ae0d81cf8877631e18df9eb6f) (br 153 (k 8 13 0xa449bdf9651c84a7dfcf8c3aaeb6f0d38fc8854bc79f34837adbfdc25afb1b492c6ef94717f7d8f3e34d51a57c67b529d4a5ef8c3ef98c6cd347cf94ed92dce17af92c6ede0af6f463785ebe37e3b3e91e2be7ac6179e9a42f3996be8c420addaaa36fd607c96dfe24b739e257ad5bd184c432dee7f5c05bf967df06de5ae23b7a4d22cf94f77cd3e45f6b8b6b658ed38b5ee75fd28e583147ee09e01a3b78c10e32e1e7084e4645b91fbc84a5898da9642a096ed73965cdc4bc4ec7758d3d923b79f18fa437cf98e8cba144eb6f027934a916d1cb2fc7db3ac6d33ddb7c3) (br 145 (k 8 12 0x5e83acd25cf7c682b5783dbfe31e4b3169cf9a431728c34d2979f31c1bbe6b2a89e37ef46cfe30ad1b3e4e9c2233fe6c401cf99fa766e5844c6ca5abbd1ff4e16397be2d44c04dcc821edf6525ad5adde8f22ac8533e29c3aafd94ec70cf3eab074d98366325c915554655650088c058804c604a0e8e5e7c650cac48ffb1230ec48ffa1bdd372cc80d235265622d932cbe112da51e64d26f8f7d7c693c436c5cbdf31cbb3b59ce46835a7bc8a03fb454061566e8f1e440b779f7be1111632af6f867de6f8ded55650f11bc60dd51e2365daafd926c4d5e8e62de22990a61ccb2ef94ef1039f1f) (br 131 (k 7 10 0x1a48d616b158ef1ff30f2af9c3eca2ff4e847de2be5bfe8cd8cd8ff0f78437e7d497207d8b220f1da3ecfdfcf2c5659e920b7a91bc65f7217d0d23fdada7d36f033bc1bd67887e3f3607db42beff73cfe9991222489b4c39bf78cbae0e3) (br 75 (k 8 13 0x8d3a470e67beb1b791e3ceb30fa7447e628e37c88de5bc4a23e27bcbf5f113dfe40cee7de3e5fa68d74dbbd1f3b2fd0be2fdbf8bf2084120b46de6410f7fb8f865cde8437779de43b5a3272c6f3c4f122df336bf6bb139bf26d1cb0bda8e51c69108413a5b9c4bf701a3f30d68fc4e6947fbb785fc4e66ccd80cbfee8c6c19f7afd1e0c23db123c828713bdc691f8fe427934f3bf6b07de31e531f6e600de43dce7dbf3319d737980346c4b988fbdac5afd25bf82cb8c46c5a69d979423ef69f5bc4247fd5f892fcf3da37bcac835da17df8aaf990a38df22ca9b2fa9d19e246de4c46670d1e3129b7e03603f10bd7e3f1a9) (k 10 15 0x1ac79dfb5d38c4c6e7961f3302d71fcc37071e92225dfa3da7c862d38c96d2873e7383c4e86f1a586e873e0fbc63c8a211bd6de0873ec43e37d4876716a3f991fa212af90d9ce440df8e6c21cf9de469c539f6f37a6419671fdf9612d5ef3d625931ea1cfb785991f30f847ce59e6dff33e227389a3a7962293210cf94f8cb258f06cae8bac4b5526254249d57ea36f0eb90dea45f73cb06dce17af83e6fc702cb7bcf18bea5198f1d17a4012f65889cec7be087f3294b6fd67d4b2917cdf23f1c71e0b32dce5ab7a303c3e622be5bd0f658d6c4e0906d16192985ed705bc3fe39fd71e78d54ce11cbd6006238e3c2396439f04ade8477b1aa379ae746ff379fa35bbfd78646f5d93e533ed6851e39f48cf0b31a7472cb7041bf6b6f4237fd2746f4e8d8c7ce339cf1c61f1f74ef421d6d2de1bfd78f50e7c9d18a111eced237e429cf4ce5e644d8d1cbf71e69d35bcd3af2dff41faa0d7eede873e67c346b9d553ec66b0f285fef8f06e69c2fb0def3339f0c50932ced6842f9981c5e666634e8e5b90209eb479e7f441f3e8f6213478f805f794d51546a160e24b3f1f9823fdd3a64db8c7cb5e2d7bc7c022ff2874e207c0daf1f6f38eda98e160e3ef9cf430e33bd8c7fcfe8077cbec8f0238804c588d7c3fe41215d9d9f07fec73a8747072cdce49b47a6bd0ff9cb331764ccfbee0ef31f70731f9fd07a0514cff90483302fb17ff9838f7cd898c36e38f0f3fa67de3fff1e4c9de9bc270e98648b14cd333c620d4c47999d1f0cf5419e19617f84f433e548926d3088f926d8a2fed5e4ce3620cfded712764ecaf8bb8f7a09fb9fdf9324b28f6af3ce0a623f9c5e7c4618900346be5abcc1c6778ffddf65)))))) (br 89 (br 151 (k 9 18 0x6d8f5fe30a59c6779c7ee5daa8c70983974f7d6f30cb59a9be07931af4c5813aee197452537def585ce1374f7c6355b79de21b95fad931d1d8d6f648aede32eda655ba55ef318df5ffb2bdbe10cfbd7dac2635dc78e4ec99a63fb5de61a6b99bd0cfec67debefd79071a95322c9c55576f4e7562bfb3b24bb416176f4cc3e3cd32bc59996555b3feaa0794ef9542f77efaf8291b072a94bd6fe10a77cceaa557a5533af8d6a5be245fa919cdf2c6fba3b2c399f7cde61ccf6a62e589f54cbb85f03fcefbdcb6fe4d17f3567d93c993b26f03fcc4b1889c998c28e93fb31ab98c9ff2136acc6f237fb9fcc693bcab18e1af7fc38f98df073f865120925d53598f270359d77cab35b9751e4486c847e1c8f729a64ba4d12c6031749e3804bbe77c26de81a1d5d3162bc9f62c8e989db759730ae1696c61d099beec1c6344b38cbdd7b090b73c8cebe14f913de9dedf122aaf80402bfd9157ecff817a13dbc84bdc9f7792f932ee027dfd9827dff3f6416e4b7e5fa0e56ce4c79dfe3d3fa22c79558c1906ab450e9dfef93ccf46f9aa3e2811dd75e7381eef8e2abb8d4578c2351e1d57065d771e94dfb6016fcb0f3336f8dabf6632ed558c7fd33199c74336f8d31836403075bfe79f1f) (br 143 (k 8 15 0x155bd5c67cbdac2553b14c4bf8226abbbf8bb3bdd17604a60e9a6c521b09f2939edf096e9b0251fc84be146d229777f02fb7bba95b34aee38a13e85629669d30958eec24aa21cceeeaf0700be88d26d7669fd2dcb83846aac4ab2cd683f5fc4b25aef0e044b3b2f65b83d1c9253574fd975ff1dccc01ba1982588a4d60941e5804d52ab1b101262aa42c1fa96fe5551c65cc409226add3dcaaee6e013956d7d4caaee858205e4f8145cfb1dde90dcbafbac5d69d7c65d5552def43973fd2a85d99a6c4bd27fc740e7caabbb63e6b5b09fc6b70705dbba6d27c71469b391e4600ccf1233c1d63599e24d7071fd24e6b4f9277d9277dc1c4ebe4efb3dad4c61e3493c517409fa73a32ee3a6d4ab) (br 133 (k 9 16 0xcdc941bb6f2dcb1886514938bb675745fb89c63d91164fee33e2379d29f33d6d04db0a2eb7b48a3a46df6317860e6f95c251936a4b14b33c2b8d1aafe27ebf9174827affe8af2da69b17ecfbf92c6766feab86e3dfbf3f4c1f4c936f75d88a362bddb7867839e71447b59113c8967b3bffd86799e74dbca198e95475e69aee9b023cda7bced66e3ce755bb14678950d9e66d3de1a66e3c274bda0e673f3efe0aa67de8ff30dc1e0287a441c3f3e552ec3c46eab8f8d376961f311a7cd2cdfee6b2ffcc35b7fa311893cdf22349ff1ea67ba5beb3f784bbb5c434cedd8df2222eefedcc69bb1a6ecde973a37bcba4ecefb091a4ff35e37d36939daabafdcc4c85e2bfcb9be7986b7e3bc863e6556f109a6dc377a60866d7e17c1d3764253b2cbb21f997667f41a4d0fc314658c97a452d4a5148bc833d1cfef3227df279bca294cd78ebc525cc688a44cda08cda43fbc6b8c31234c50cc3c7c8be31e2087df866d2f22fcc9b40f41e0c26ed3600c8214d07add7e1e109892d60fd0dfe4759a66d1db0fbc2bed457f9325a907c779823bd732d59c69137e8f1098941225bf5fd93862959e2567bce0e31c3ccff407e39f59e1abab) (br 123 (k 8 12 0x8f73863e677ef113bbdcf743709ed3efaa0b9c7a52e7dff47def2e696e8b9c79ddce3163f79f6a9ce56bb15c57ab0139e2826e90e44437f08f91cf8eaeaa66c2257ef73dde11a7a484b4c4b071dda60659de22737c660e216ebc1d29b11df0296ee7c4785825fbdf12af61d9c3a52273c0b09ccf2e91f342c66c8b7d2c508502091a6077c3725bb9d17646187f2bf31169b770d51e4787423e9b8ac5bb8101e665679b139dae578eae15406c76fbba3fefedb) (br 148 (k 9 15 0xa6d19fc63a5485de9ba4bb617c5fcf9a517cb118a597edc1f845bd262536d253667e0eff2f4c52250183c520f1147ad77c78bfa2ffc02ffe93848f8a1ff02236a5fc7bfaf91467ffe2949f7dfcaba46faaf0c1c29aa234df90cf8aa4c59158b6c2a6f5b7bb8fa63ff23f7ccfaa98eef9be8bffd21fdbf6a8f1f4a5641637d497cb5f3e89e5b5d86ec748047097a97d97ce2ec9b1498ef9ee2278394cb1eea452eff7cfd83bfdf2188bbe5971973bb3fd220036ff6473bfbed916b2711dbfeeb37c1e7dafb9ed869a6d156496d3da07bb40f6036fd36b2de2c93fe4478befd7d4ab09a339a6ed2a977116a8dff27de952c4291473fe073e5377a48f6b6f33e222ecb744a9770a77cdf01d227b1ba4e844f9f6bf717170a746b9184b399f8384ad2d7cf9efacfb18aeced351ece046230333fb4becea6580349312e89e4a8f65c8485f8f17d2dcd48cbbdc65e12776726bc13679b7fec33abbbafebd) (k 9 15 0x45dc87fa1133dd1748b3e67ef2e8e472eff7583d72dbb4fe9b548c4b89f4b8ab6991e2e695fdded9752c97acba97de014e97714bb876c2ed2b6822c6497e6b4aeea40a4120452455442a51b93891489cbddfbeee47bfe2c89543ef8b29c4b65e5541c0920e04ffc4bbfdec42f11e5b86e5eee6f9befe57b627d0fbe5af90c45ba94ba6e116ea5219bf900aa90eeeb18b864941ba2ec57752dfc20f1bf43771dfef69c8aaee3b9ff7f3b55fdd655109576b33fdef1a6536ee63e6699ff77317f3ef7c87a413d6bf4ed07b370d5db0ceee18dd7def1dc8ffbac7d00a9b77df2b13c778f04fef80aabb9db24aa03074a97a4321fd0ae357f772fd58bf7717efff4557f622984863df87b52ebe8dcdf2b53e492d66fa4db3ef7c7af8faae1dde6e9b82dc56ce27fd3ea1ddd63bd8097ee876ab1ad6ee15c24bb77faa5be244bbab67d4b348c52df5fd7fe9852c52c5767d6f4c4553c3071ac0748a9db7f069f2e16796fa5d7d6f5fe1fe59adbe9b0c66a4ad96d5de60f0c37dd20b124cb175e282af17eed9667f5e8b62db3aafb9756eef4976aa70dd10e6b385e836d896c1497e7dad530cdcc9962fc5bb6ea56c1ffcc31ff4d9dafefd8c52c08cd2edcc30db99dcfb846ed4dd2fd746d3bd97223eefce4465bb6ea417c8c9c0273f977cc3fb670db1283afe9f452867dbb3f68e4b764d2dee9b1191283f5fedabe7)))))) (br 95 (br 153 (k 8 12 0x359bfc22a1475d6f7c4260e868e5876d72eb49af0e6bb381289717087ed8ce30f3bc26f9fe8f91eb851d517c6a1ad395748fb2120ece7fa3812363ce59e623bce917dff3539c96f75c696f617dca6cb3b46313fefe7fc33e1de785093ee18436f64e36bc82a26c6fe6ffbdd20548d39e6fd12d9be469f67c1c4246a4356f91e53ff2085b93e53ce21a8cf0e537e7481cf8a5ee31dd90b35e78f4a25549a99e729e8aa93b135f54883f09e9df59acd62f670bdadb417f6c795d717477beeb84c1cba5d84f28d3ac3b52f4a2d767947b272ee0451370366a4a90534d8ed829247461b0cebda8ef31dc8eae1b99cd38eb13be81d66b05fda731e0bfb544aeda5abc95d9cac36f) (k 10 16 0x1afcde574dfb63dcee94b6179f55173ba3390c8f79775857da956f0da6f317d4a4339bf5208ee924856f3e17fef24bb82a74954d2dfcfbb97554048aada0838ad5ff92a588cf01b600a10114ba40dbcfaa8bb022d48b1536661c9d218f61b81f2845f810b717eb90619761b8abb85dd07bdfc14986490bcbb9306e9ae5f35fb4a8ff454b7f087ddfb623ba67e7cdf00e9aa2ee096bc036ac5f4bf56a415e722f466f91ba18e1c01317ddff2279afa6a80e2f383765d9a7cd8be8fa8c62055a97a5d33edb3e3bf3ea8bfd2a6cc86553706c43aeeb2185ff9fb6a5dd72a2fd26e8da76c24a857ea8a96f890afb4f2e5eed4b70713506e9ef556c092c7202de2d534ec83ee41b7a41b378df073c9ecd76a18f98d78e6273188d02ad4857de6f95978ad6cabef347b810bed95c1155ddca7c1ded910dba49abf62a4ef5f9ccb1c81ae4703bb34a6210b08bfb7c30bc08b5dd1c3764e3853116b20a5740e3abcbe086f774b12fec17e3abee80beec16f4b46e75f9c331a82ccf867732f3c1df5cbd70de694fb5ee86f351af3dc9af5e5c24966f2d96ed42c6f4bcf045dd2d3f3a1593e37ebdd19e6a4eebd5045dc22bb9db6bd86f555dd6b60ed1ae9a6a8ee9db79f838796fbbd51f7becf96af2fe65897ac2a9ae7f96fa23ba7442749884aee6225d36f3e6927daf746204aec62d3bf5484925af75bc08d608dd08cb13edf2bf26b77a25916b15f9848aa67f26f16fedac8bb8233a11efe46d81a9137daf92bf433f030243cdec136dd894e1b7ee3383ba38677a06ecbff756213742fdd953de8b78d33393ed72f33e95356e58b997335bbd1580333bd8488f01a495fa1c3a404f297eb37ffccbf0ceebcbfb57f221b52e9b61c57a519a5ff2ab3ebe2ef4bd02138b91a86b4e4bd257e58a93207b5ab3f921b8425675735cf379fa55bc00dbdf008573c16fbe6a8d7ba67b5d138d7b6bd92c3bf9a5aeed92de9a79e186a7219d4edf4f8355cd5eaadfb5ef35c6a94b56b9d93904ef2542baa8af99fc77dfb7f430edfed73aadb37c6babf9d56e81222ace97b41cd204bab6165bcf1be08ef81ba4e8440db4b9f1f)) (br 93 (br 77 (k 8 16 0x52450d957860e29e50d716e8a719a4fe8a1b31c9c55693feb192ec5e1838a41bab8654f0f28731ac3df493a9578af1ccafe2f48a2902731d68297f728ebc26c1860e44e53716ec120be3af5a532729b2272f642c1c6c2754aeb855d605c260e2a17b358db860e0daa957f16a12255eccf23c2c960e09e0d900ccf27fa1664ea5e81b838a793a9e53515d148b270d87f45048d6ae7f9385af78a7fabc20a59f8b35e4593604eaa4f1475e22dda4e1b55839533e849ae0b67af66324dab8973f0718c564ff4c6aaa5e9d815eadee8ae6b15badbb02f5a2df25472ae96f9c6d6370c5da6cba97272e95004dda6d27c661cba734d927764984730f27672ffdd4ab) (br 74 (k 9 15 0x12026592a3c090dbe23f1ccf6b825440abc1ed5e838c228c1c968f308107694531ec7df3510c07590cd41847704838e0104a500a18454c7f98110375e01048b5225302a44a6b50bd0aa733e290e91029416a7602473e1a184f36c20d94cd73c337ebd7f99e14c1d02b5221a8dc3148a8645f9fd7e533683844a5addc3e08fd089ed923ee5d0a29b52f2cf8cfa523ee530973ef30d0eea4963cb974291f25c8a7579e86184969ca7a0933e579e6f4a7ee040a8df21b0612bde7e45f8fcd8ef7acc71a00e3ca60dad866b11ef73faf140f1c2ee96c66e67043f203090064d886cebd99bf307bacb8351e5d04db916a1e7617bcfeb824726b3b6b830a8ad21907308ee861dbb56e16b69759c829456f7600b903d6a76632d41d55bdd39e5c3223d7e386f2c079d8d5ae4eaab8d7e577b0229653d0e1291c4eaf04852b899c6b29ed15df29b7a148de716aae0252af2982314d79e3383aa7360685ef19ace857c62beb5fb9cd72b7412dfabced5f8a8d1aa982ac0196f308fc70fc9492dca77cf804074dcec2dd68fd73ddae0d799dfaf049ca7286bebf1c29353dc8a52ef9f269754350d7590c352a470d7c8aaee0d75cae7c6c5711c365a80cb0d54ab7f) (br 80 (k 9 16 0x93812ba2b80f99ae021d00aff044d4a6c3502ada46c1c958f8a089da19590d5c3b15c455ea7d2431a00cf33b350370c01a9f1d06cef5e79a4faa3de5d4a54dda4581b560d8a53024bb0718ace4bbae540b5517a1823a4343b35c60ecd5a528aca7c74aa6d3b43d79e28fb9c8531aeb81a95ef40a2a10074844d45515e12dd67620f9e26e9d7c74ba1ea2ddad866f56e6f86c1bbaf7971bea60e2b6f86c3c2fe3fbd847486c50af4a9a2bd8cd28f27244ac77e779778d68426d823032bcde7021a877acd70368b1a983826c6f57ee735d0d6810694e630101e91ffce28030ed75eaf0f370b2111bd70120b06c1bbb043c2a1b79c511f3a1ab4cb5d023e2496816b87600e329578069f48aadf49fbd90ca527f3086f5e707016babf58031a03c063b35cf9d79de2f251282434e31b4b848f30deba2c1b790b35ca2861e8a1a46e596813700718ce1df79a85bde348657af3c0f0038fd78d8561e2d903e40f3940ad821115879ad273d92723c1acfe5f30706837ac018a645e6290c1d2b1af486c518d68c60331d3dfb9f940dd1c4350d07c49c7d9c420750e580516ef0911748958775411ba948643b5e1a9d9b81b479d5c1587a2dd22910d64e1ec8e541b3cc873cc8636b42ba32c2147857bb2b8756e11019364e7131bbbac02df0a639b7cb224e5feaf1a817a359aafd1efe4786c509ab534710c04a62d558520be521025fc31a2939485ee04e52156553b0b6d7b9d7f0f48ed1bfdbdf6a598f1042c0efd3bf596bcdf5f812f355f) (br 92 (k 9 15 0xbe0179821615fa41522085b3ca2cf425abc83bf428c259d492c2c2732fc657d042c28dcee8dfef439e5abc92ca2c7e43a5ab3fd288ed29990c8cf13054e275617c57042c21efcf28b596a57e949ac82045ac1010b0dc8264160fa24ebc76198ffa415335e2d7e8aa2f4ebcbf042c72ad7bd073c82a7139a9caf207bfad40b67816cf45422d5e77cb567fa09f28b5df074cf122fc7a95605fb52ac1e0858ce33952eebfa143ad60a93b0bf195f2fcbb5b042c2d371b75e785ebf738b75fd17ebeed3b57f054812dc0e3e56a9601538e50314af3ce503a6756a47a4b06c99d5fdf702d89266e169b974b75f78d62b6bf4009dbd30e271433825045356a5c91452e1f27099d5c5765c6933ad15eadeec0f25ab9ca7ff2792d453ba5314882aa3752cc652ab75c496521d39429e8739c088e53059fd9d5c3) (k 10 17 0xcd912b98c94a772d713647b15d4e2bf9844aeafd61c3ca44c6af9f1df6a14c8514d5e1e252ffa7d222d394e77948852e9112efac4b1e67cee1f3fb494fcbee045da515f5a3c854124904aa5d219c4e6850ab5c10da44cb8e5b99be56ed2f6472913969c7983b974fb9d85d6b3b8a2281ff97e21d6e5a701f8bf41d8fa51c277d79eaee4ba1f41176295d970b55c2d57ab7bb096af1dab9fdca129cdd8a46199b096d4c6ef3b0787b2ec5cd92c2d52916b1cd0b755c15de52dcc5451d2df81d2d59f5d3abc825d0b37f3d0f4abb308822ce927fc06943b263fe041221a542844075c0199d25c93c83926ca4d949438ae8e07942252105cd10200f289f0efc262131c30088e76940a73af56d728e1b11e18473b2794d8ac77072ec512f1d0209d62d2906ca4534789189d5bdd0c0f4385076075ee98c7e3c012af0f01f75e4780ca625a3c3c2f07e3c06ca4a5f712b95912d3812592d1e47f38d5b861012af12d3c90c24794c06779f094ec453b2191ca9ae2ba6f188a762ba6c83a191f58dfaa536ad4842362b526bbdd0f18532ca9c76ffeb0b4121b1099dd6e26bbd6218de3296d904a3724ba96eb71de5bb5c9aef5956e961bc6538703a46fffc6957a3c3ca70794c4a0274a3c094ee506f481f0f8f860121b93f599f0120748cddd87e3cefccf614313cd7e516bc083cf33dcd165ae6f8107887a403caaf06564d21e536acf65e10a61a700905ce356e25416700c3c962931d5bae20f672ee501ab044a6c47adc61e5dfcf086617233d9c4ca700f9e9820d80807cc02443080c2f00f2b4efa51c8036fe7c29d86476296b9db478904c652a16e9be37d89fea194d9b058fc79abd))))) (k 10 17 0x355afe2d63df35dee22485ca6abe1dcd4b2b510aed549829875242dd3dfc6762a9d8d7ce90019899e91174d38884b4e5f29c88a4a74bff0845ef24490d3e91f74e4472f912fdfffdc08214ba44abe67948535394e646fdd1f4a4434c11774f7e7949a63eeedd9dc37c8dd1f4bd91f61e5f00314ccde748a41e14cff148fb9d84abe22ef8a69c8804df53ff720f82c1e07d5da40ff983fbfe5e740fa201f4bf7ff1fc88429748137cbe2231c4909da1637eea5d316dd981cedab8d4351f63f6c299d8780fda9f72c88636c76ae664b208594d394e0f93e2dcec52e44b47aba9c72b6a3ca32d6a1f6c8f2b92dfc2585af91718b527fcb8cfb7071fe535df1a19f2c0662555d780647c1cab1748969c25a7725d780600ce52f4d3d92e9c67dd8631e84cf33e0e538ccfaba4d41f12b114cb11528025761e71ab749cf1761b79d553a40249a58458d2d39d81894c030f0b4126229aab25b8423649aa3ed64bec7dc6231590d9a84294269649314a47259ce9c2fbb42c9f2498a50c75614497896cc4ebd663cb712b9ff810aa4c94c71e3e2bc9a4de71baf05a09bb0eeaae21ba3c199cb98d5e0b9a030160301f072ac50ec0abe4e90af0f168a67607169a381284a8949560e672c2f493ff3404932500cb12b1c7b1d77a17bfb04bff02f429c0fd8a3ebbd0a4aa07ec6bf9735d4e05e82658a768e87be5c065846d428d5110881fb35ca380744bdbd1c4e53d35d1398e898d7b1fffb3d0326c7c4a51011f11f24a442c69589f67a2afdf97291aef40cbf31156ad8358a7aa3a123c3e0258a5e30c462092697545361f53f9097dfebe2147fffec4a8f29e5bd02fe6b8d454d335d689566e7797716f3c229f1ff2e0d568b5dd49d9517939e586ab435111f0206aa404711afe5ca48f0740ffc72a196fe1ae489ba26ba923c1b45ca0f988740fd91e2cd2bb894bfcb5a6d8c5dff102d9e522e293ae2e292760ded8117c8f00c298f5f539a88b4d91f073bdf1afca637a6b8d476a453fd99ed33d038d3fdbf8116cf54eb4a733d7c6bdd7a65ce6bade383cb128292a2529f1417fa6c450bf9f5c7f3b1ff7f03f6017a2f9e876d77f29d5e2972aa1a9e57e2c1d8a3))))) (br 123 (br 95 (br 153 (k 9 14 0x1a158ff333b5872255c44ba71e0696cbe858eed2966821c8e3babc3b6059de65c56693487660bbb4284bc22aee7d058d50dafffba08fdf857ffe9be02850d7ff77a97312f985ece79ae6671a00aed160bc0b3e900295073cd70880dd84207fe5fad48626123ccaebdc78c7898a76cd214b6f342f5cdb7bba39d9148dae917d3533ca41b5d225dd1c4d17a567ef8bbbff4ec7a267ff4c479cefbde743d9ed1c25d225678bda6446c37d2e78963c78911cdb737fecdec9c0dee0bcb712b9dfba073e1dcbd34299b730bd374c77866b4220fae87745d672114b3dc8a4534eea76291fe9dd4d4db8fcbb375c1235e6936e64dd3431354a1dd9090d9e8e09f17b3cb73b5bdf96181a5f78fcf225f9b49121c0d2b9dfe7ccee1179bbc217b3c3f2dd0d9c1a7df13cda7a8377edd5) (br 155 (k 8 13 0x67eb3eab80ccbd6b7bfd4e72b8bbbfad94d632fd2e6e705e1b286ce7521dae58eb708e1b186d5b76ff6b9ed8654a6b93eaf0690f4f383383817bef6e911064f9176896e43411e521ba1081d6f42217eb0de752111cef8bc11b79e0cef97601df752210f2cec88f2dd4eef236d285d4dbb025d25cd22a45b77f96e372e910bbded2976d51fbe33ca528359a01bb6aca14b2aecbfb9f) (br 149 (k 8 14 0xa4314b49fb4114bd7be06c895cf148fcd62a6b5276b9c5589b1c89f0594f6a138d84152d7d635d5e6be202dbd2c01d6d2a5e81637e59f8d2f04399d06b644a5271bf9c3391297b0c3288bb8a5da7a292a6a11678575c2a7aa749f4720d8cda6e6a46cd09f0594abc3452f47d22d62ed0aaf3d5373089e445495ba1fd6d2c888a7e22ca02c72f871ec3f7be4671b8abb84273d8ee9be2157a6a3cb38aade907fbe4b0fed91057e8cf0d14867fe46d5) (br 145 (k 9 14 0x63f43bb94a0685cd176faca35b38c94b791e9a4799d870871b23fc49a361910164b1e6902d714ecddfed03618b3d20cc49070e2972af1c8dba1dddfa452366f38231211720cc49d444dee63c47b7930528b6f0ee14a2fa1db7ec919a3a9d0e57e50db7b7c5eca5d405b6c8c3148dd2a131173484a747f7627c2dfbfc031b99eeff00cba66ec091e06858ccd12dddf1d9259a006ed2dd67910e63c0b9a36a68add433bf1f3bf73e23d751216863ac7b4ce878b98f009ab492da73e09ec270f6895d0b4323da6766bc29865fc1663b4c1f84fd6e696f8818e7ef533ee06eafe34e7ccf056ff48815bfdea662061efb42cf1538e57487191fc68e7ec1b50650674ed0ccca0e1c47bf8ccc782e57c4f99e4fe1c672138fb6acf27f0e1d11e7535573a8167cf6bbb708b2dc9d5) (k 10 15 0x1ae2422e4a8338eae61933edac44a726d2a5e3b2453a39bb3b21a1b7b39f08becb92b34678667cd604d25cc6b5b78d66b57f68379c1b98f2bd6726a4865cd9f9a392e734a9350ddc29f706caf14b5bd26771af34ab7989c5465261315a390d89c548dd91e9a27c44e7eefbe150b855c93b1e51c0d3f1b5cc77199d2f3bcef93b9cbb7b0d9e584c67d226bb9c8d068794b772f31134f991b7e1064fc4496f9f2627c16195139fb3ee17733c77069f96e0c6ec333997e5d61b3f7867860fc5f048734e5dc3f13f9f266e12ca6e41acf91e1a0eb92dc8f0cf5790bc789eb98f2df5ced1919c4dca7cea41393af643a27c4388fea64f633e7e79f57a2745c96e46e79ae0d3b22837a9a8595aa14b91138eb30ef0464bc19522337486245ae114f882442c39e57b9c232caa55e4d058d35864ce77221ac091c323793e5524d058d7059129578a74f3837d97772289de8dfd6338af6f5227c65419e8d71af70abd2865491b98dba7c160d95a9394949f058f773d489ac4434b29936dd8b29f268583289c2272dca440ccdd9d48a5020cbbb6e1de0858db9c91194e4ca5dfcf89d29cf8a7c9d59c1a7cbba1e2a90bdbaf28af8aae05906a64e4248a94a417e5bc4f81b79d75ec1b7952598e5ec99dcf5384e62910a73bea8a418eee53e2b4185ef95274069582163bdc87b2c994fd5ba03f7aaaba44abe4aa00abba2bece7c088364fda0ffabd55f2390fcc906446f9f1d790e7513c44af3cc45e9b73b8dea87735b97972dcba44aa6f9f573c9e2ba44a4356bed175e244074ee667e37aa765747b1fde7e20f66683867e678bfffc78d361ede3e606bed50a1dbc69b798255e7d940d0fe4467f37357826ca1cda8e5b7eb773e1b765c43f78dea81bab8fc87177cb384d49744f5bd9641907e4ae2e7545e25cd557715de6e999c24d2206bddd3416ae4d3f1a0fc877099c673d5cd2c78f1650666a3e748fec823de114a2533773e02c667405dcccfcec79ff05ddd7be0f43538bbc1adae47a67fb3123688b3206999d4493aec865ee69d3d7b136ecf88cbbd731e23cc9dd7323e2419fec9ec2dfc4f63c21d7396e6a835722519f39bbdcf89da7234bcafd))))) (br 97 (br 89 (k 9 15 0x69289b0a273e91c08f79b52fb81b6df42c034b7563f94dab0480903f498b9fd2d5a5e7181796b6061b33bdcfeb93dcf1b986dfbd99a448338fbcdec4a970734a5dcb8bb0ba6cb1fcaff5b74cb634c48642f19ac36b2efe07abfd9dcf099531930e32fe27ae4312cc16acf465c64fee7de10a1dc3bc4f52fd0b71caa7de1725058951225729ab893494637615bc5fcaff6744ed835ae7d4a4ea261436eb0d7d0196dd95cc881fabf72edf4c3d1b98b5d65abfb487f6d3f9d338e3c626936d11a603d9265113146ef4e59444b35e51bb35c44e7e0b5f0f16d7f5228a528928ddb7b2259d258ae974c7f2b0c5fc1aac1218bf8127f419584fa19a3761b944caf948f729114ad234878fdb7b21a77c6c32199af290dc657d58642ff98674d1bb9d33dae2534e79a75eecbe53a78cbc3b7884daccc0b31ff8dad313318d7bfe5e746307394942f6d13520e597275b7591ec4a6c00e9b0493faacdf053769647dc01fa4cdf20feb1fb01e5b336bd1c4456238c69d1c3095eb523070c2b508e47eab99e29bc73a5db4c69e35dc240b37f3e77cb8b317efa91294934b71f75e5b2db474330786a50e7609a6c428bd9e1ef38e81d3741a9ae519b0495351bb1ffc747637fa013ce8f28f17f10af35733df416fe663fffed70e1c2fff4334432a38d6e3c03bf47eae1fbf8325e30e64e7be8cb3e8af0ffc8241fa9b321afafe4c05b3c0807badc4d6a671d35c7a1fe7474d5) (k 10 16 0x2b31bf8ae2b51d766f1b1bf9498730e7ca1b08fd85e16ade353b3d88e5957ba14396e5787feab23f8ffbea86d2f478296fe51a6b56cde1fddd1c993426162d85fd80bd62605fd95c6c7529938998f5bec63cf1ddd466561cdbc2d5f96e92d1e0d9316fa9f88f298165b9a1d1dfd84b299d4b5a70ee3a133b0d476428759b8f7faa3463cf0475adb1a5290166b4b3a7fcbff4fbd44a5f00ffc75f76ffb0eddfefb36e25b7f878737895f9b15fff5715e293bd22503beba79e5b0b33c5adb0b1b73b5a8cfae9016ae67e9fba38ff9bc3a939eed6ac0257b572740402164e80e78eea748ddd1f6576f15fe8ada4d269848fc56d206ecd229d5b48fedb78d8d2bb2270217b7f2930d3de044154fabeb3cec67beaa7dec62e47a5817a4ed54c9dbab662d29791f66934b158164de52ee8b9b1d4a962b2581e512dd17658eff5678c19dee52cd0a5bc3992d612ee24a79a044e824ae97f49d9809023de66594a0bcb215e639e906672e0c3e2334ad2f205e66594ad27df3735ec5ec353199e97989129a5e52ce62bda52fcc634a44ec330cfe92c3bf22ce93985704a5bc83b35d3e62334398d2d7a380dd805b2f75bcba4451564e9e5d073337bafb9a7078f973cba44ec6224bd368851ebca798f3e5337fc79fbf5c3f91a6aef71c8bdebdca206774658079a87610f375e892ca3ca04a2d3eba4f11cb9e34e398e47573ebc20677f189c74021cfaf28e477bfa067d772276e760adc43becd2754426e84568aff40d262063223270b438ae2f765cd7573e9fa27174b73c2d238b70788eb8fce711f98fd21c161850f2a99a20cdd174bb2604456843a595feeb0fdd4ec9ae43aee899ea32d7422b47205bb2ee7b239b9fd2a34d7b764fa11ec8446c226bddd1d6805d4cb5b77bdda697622fba77529e2563511267dca2553335e2d3dcc86689a4c43ff734e8bf6cdd8b6467b4d57dcc88c9c5a17995f3dd37fa8e6babedf1c7bd)) (br 93 (br 92 (k 9 16 0x1272a22dd7c8ed5d97a90bc769c94c5cbb06ae2e955b35ad843afbf3caa0f67d116a27f6135723d6a2635ba762fd083deb6ae20dbfb860e69c5ca25ea6cc769cdd7864cf436db5e27cedcf308ed45fa4f9485f9e8b1dfda11ce6678e6e4ef179ef361545c5f9e5b8643b382ee478239e8574a30cf2e4f95689480f830f48a44439b49759fca8f93bd33d1e5bba2df2c32d8cd53b4ed173b7bca9b6d99d0e0a6e10a6ac3cea73a6c521b75938aff27b8a555d08a4d97d770d5f19272d9310b1ad957ad131adbaad4226faff2db19ee2fd318c6da63936b09756ca996eebe12cddd898fb0f55b5861c978cdbb9cee618b9c4dd53342baebe6886af5a8d6a6368b686af1e9d83c866b5323cc8768a0f3eed6682a55ef0876bb75323cc974a56e69ed030c867138af6bc875333d356c73d4e1b388645da9c490d6e6a067316bc67587bcef36c19125b458dace236ac2515a1d1281cd1df89c6a63296531c35ba9e39546d832aa19573c84e2fa9813b5179534d532be7286b56ca1e7a1671374a867ba5d216d4db98b9d4d3a1be1eac10b) (k 10 15 0xb983c07e9426b2e6af06c3c9823a6e81bfb66dbe15cd5ac117ddceeabfc40f609b08dcd5f7415f8c7e336da5785a1d601e855edfd31410edfe11b9dd5782b9ef6e76bb82c4eaedd93bdb8ca77988cd352594b5816299b77ec2ff525d4ee3d2f402d5f75a435f1045f774ba96266a517de97a3eab8223696b65b06d6c2c1b5b82ee2dcedd02236bbaeb68bd20dd473dfa2f1135c7aa2b8b9ddfb16cee0beff36eb0366a1dbd3190ae87e93ec5d9ba48939850ae6bf6182dfd57351148b47c95f4977eea8632ed4abee8a4a3f65557350bbe784ab440f4d78ae4d856018c8dca7778cbaa748211bff8dcba42dbacbd949384d27561112a912958a5515572e633f3956d8dab513523d2085949511534a84c7ba9158b734bf61b508bc8a44854ec87ec7d821da557dd15884c7509c6bc217656c1227a2c0492a4e7ae42be6c8a57bd8ed655b12b95793d65d12f79acceba555dc4e0905f72e4d1789575f3b0dd9b48182f676b8484b771394c450757436457a731dbff1d9ec5ceea50da4271af0876bef6efc70b0fd72e1d8c0db7a7578843faa43bbdf04453b106b6164b8e295920caa1d33c6d769d17a6cc0e95e08abd59afec265783d555c1b10aa96e6aff3586fabd5b600c570fc67b0d63684ab6cfe29472df2915570e43132dd50e80f862dabbad524d81fe6eb14f61bf7322954b74079f81f9e3b4f6162e62b7528dd999b252a812cd9548725571e34dbdc0e8081b57816f17fc3b4dc51e404a60bd257c610bda1e25cdaa88a57f6aa80c32b89a77ed88b75e45018daff874018afbcd80b7dabdf1f60457f4f10dc557eb651143c43be5baa5b6bec876a18a45aa03e2916ab09c86abd93d89b8daca9b1add515ba1a719a4a9780b2aa194f4913495eb03c1594fbdbccac51b02abdd52287b7c6b1b2b2babfc71cfa671972225abde67e0895fea50a99319ba32ebbfa2bdff43ac21155c96fae4a755d0b065dcf7964aff4a8ee3221559af088456b7bb0163605dd3dea816864e7b889ef272bedf1bd8f)) (k 6 9 0xdf9b660258c8bbf9e4506ecf480da97da8594bcc7573448ca82873f58172da2cee733482448be78bd84e24733417328d6368a22c9ab425e1df18d2ee4618d)))) (br 125 (br 95 (br 143 (k 9 15 0x1546f30df43f0667eca0538377998e18a3fa7f27d05bc1bbc64ff3e0cdfffb11594fd49f54410ec4ee7f2c122e9eea453f41fdb968c296b9d96e58a566fffd658387a3b1ae7de411a87f102454290637faca1a85b3f961fa2bbe7c77f8a635bb086abffcd383b9af90aa3d70eefb650cbf6028c3987ff73fff7f10bdc6b863dd4954642b5becee6b86ca432912de9770e8887769657c8a7450b28a2e78f704ea73fa45fb38074b3ed60e232fd15d882e46bbee33fefca2b8aff4177ffdcd77707e108e650d6e2315b9dfed732b616f60cecc1a474f0712d1b3ec4cfbf9f96c52b68da473c2b39762bad7dd70c672e65140c8b96513486cbb233c3bb34a190d7f966d3ca06ac24f8c9174dfb950a623d720c970dae3dd9ff13dd651b2c0c96f725bdd81b81aff004e6a7008051f89643f51d273350e0179198a6fce92367cedef51488d75adcbc21eee54847d70cf2d6ee08eae7288ea5e8439389166dce413aec4511aeaff2eb4f2a943f72a29511de18a4a259784efe51452de79f54a2cd6b672bdcb8a95a0a974babfd4dac10347b40ccf5f410bfb6f) (br 147 (k 9 15 0x5f19e9c0ece94456e8df5f6534e7c41de6ca598beb3ffb1c1f82edd3ef87b91197ecb3e5f346cf0944b646bc3a3c09ae17670be7b17c6db2cc67a7077ceb305d6e9d6c96f6fec23cd6adbf385edb7df6902d0fcd7c3fb31cbe6d2968d922b447abbec0b1b810d64f9d23856e87e2a6796067afe62599c1c0b00b9dc74791d752f7c88cf9667e9cfbd0fc0bfb3ed7b31d1e47107fb1f9f63fab711e58354791c2a5b86fa03e624da906b67f2c888ff108b95f6199ff088ff13219bc6cc1fb39f6d8bb28e732eb62e62e507e65cf2ccfd39f7f16a9dae0ae7e2b728e8b658bd9067e1ac50fe5d382459becbfed4040b9ab1c0b7d437a7b2182a472cc5a72082cb43d99a3f5fcc0e88b1c6a17fe207469dfe7b64bd9f86b6a0846b030d70f169cc74782e5f35d77f289b1b9ae0b3840b67959d5ec3b41994167972f79ed7a20dd7c5fe501744d834dde810baf5f7c2598cd133d6ad72bf447f8869ae78b285cbc0d3db1d2bd5cff7c67e7c2d86ce07b4586418df3c33aebfccf45fb37cdf3d86faef6886b99a28a45fb3d2ba7c9aecf2d858f223c20dfcd101646d88bd66b3eede9f5e3bdc2456cd77dd65b6bd23bf8547cb0328b58fb17da7cd16b2d6d832fdd16b09b46c9456dafbd99e67a2c72b504174f87359ac5b7f0596d6844da36477ad05d1365b156bef71e430dce5f202cc9032dfba216abbeed864acb6f) (br 139 (k 8 13 0x717b81abddc8b9df13f441ef396276b6e6dc64766d60dd8d7757aecb12efb8f45cfcbb2c47a1ef7aef9bb2efbfafd23add8bbd7ddf47a227bce7cb11d6ec19ebeefa39639b207169bb071fa5df7089ef39f2c7d793c275c8b89d17d23a8e2d37619224e4b7b71c41974eb9173b27a493dcf891cad82eb7dfe298439a997ffa5d8e4765cc4afacced275c8bb11e99f797f3cb13ce90f4c8645fa8c4e532294bf8a5ae8b22467ab7fbc78348bf5bb02fd7dc37e748ef302fd73ff20fdceb37f08ef2f7ab1673bdb73dd6cefa2db9aee5bc08b5b240e4c280d5844391681b9e7125b7cf0cf27b45cfe87e43b9170fc45dd9e4de2ef90adc26da4351d83aff3a1ab5c9d73449d35c44fd5cfb8e5d47f6cccb) (k 10 18 0x1685df92d522ecb54ae3f61919e05f4b890e15d3e77e784fab9add9c33f50b571a6df6a5e85d909944e168889fde0d67cc90e328e4b4b719fc3995210a17cf05e741cb87b3d30998696fdee729673f08190a2f9bfd3a2e2d0f1e5d39c3c91345f6e125ce1cd78f33ad418c3c9e730e725a1cf91ec79dadb9ce1c89667fdd5e93c4fb3c02653f67ef07fde2ef9728379c6b85903efc399ccf094718fd88f35f7ce5eab432e38bec0b7c3a3d6c1fe8e759fb088d668d9728093ffe6dffb11bad36c78421bb2749f679bc53a4e5eab4232393ecf3cd49cadfeac4ffacc4f0878ffaf413cc386b767eab46fbabd30e675ac4df169bf4e7bd7e9feb02fea6ff73ccb1fde5886bf9f300e933ad3ccde76453e58a59ee17db5a1e6dff2c52c1af95a6902e5b7cd7fd8c4b5f09cae00f9ba842763e77cfa5a438798167fafb9e5f6cfcb0d3e5d59f62f74b0a74becceb5711770534e45f5d94b7b18aed6c9769641d99a52dbd0333e2efaf93bdac6a27ccff572d71d780b4d62fa04f227f3fee64171eac467fafb843fd89004b700ebbdd684d8cfcb25b7b16a5c1cbb37d6a5e93afbcd7bd18bdcb637081df9ca9016f2fde5faea91bf96062efb8baeff25d77e3fd2ead33e35da992eb59ca9638720e7fcf50779b13fb7e3c2dad2fd77dfa87bd483effd01d216eb5f56fb127f09663219df7e47f657567d887a35bc499f75328ca6b7327db3fc3f4d75b5a7381d6b87ff2ca64b659fd116d185a7e67f210919971c337daccf63c77f0f90a63cce22f933d38b4f7fec4e71e447bc5cb65f986722087e13d2d46650bda332fd1699421cceb68e5c1c20a904e709e69dfff316e3ce1f3f414f9c3a3ce7495b675a2379198ca47ff96fe16fb92cc39ae486ad22338f75aa45b6c5bad19940e77ea441df92fbe892d761bad67f3a4725b6715f59acf7897a1c32433c952b77e8f088bdf7bc5baeccf723d682f0239596719fbcef370aeb758b92dded27bbbc5a96f772345baf9fa84d415aa4fba263b4db07b168d61fc8f42f1a5f8d7d785f87c74b7220e3a58ded47c92c8f7859c12dc708e096e9d676b59cbe9ae493bde05fda72b6dc7b7c3)))) (br 97 (k 10 16 0x16de118bfd0b7d545c36659833fa8c5e59452c1d9fc694f67d499e4b3960ae38f34ceefb26c4527978a20ffff4a23f81d45a26c84e03de229f98e4bc71f7ea3e9ebfafb95c3cf951e3b3346581641f5dd441f5cf7eb871460e7f1475c1653ff17655efd63c7592708a85833de2b465b13ea9cfbae29c2c41fd3329df5882404809d1e7fc12c4bf225dc7704a3fe99f2dfc3722bec4a880972a2c1607b5e0b792c47a8e9e29f0e7ff153952c0bf7d3654392c27d1a3fdc4ff2b03073ca2b76fa03bc2a22b2c19e123c1e338c57dea654c23b95bcdbbdc545c7f6dd3659df526f432bb9a667bbc5052f42f7f77e51bc6f18e98de5628fbff0a6459fdbca219f7eaf63c048777bf4417ade2edf5ef527ac06bfbb8f588b9fd16670f9fb4431d6579318bf95fcdeee1e38ebf98d1a28d77fdeae67dc1c8afeebe58e1ca26f0ef8319392a75a3f428bdffa0e3d457f10657ab18f194ae03af83013282442e53282708f025ec4a0b1085e866ffb2fd7f1fc3d7f6f63bfc478f2bd59bbb7882dec2b8ab7bbb7d31ea4c0cacbf2bf9caae0b865f95fca88b0e6eda66f6f637bb88ff12cf9417017a657f26086d0ebe699245bbdb97009942af6ed88356623f5c7dac2e5479ca8fea0bccce5d7077c86e05cbd1073fffc42e53365a32cfc513f0c7ee4f4cbb16476130bbffb950166614cec79e3130bbf9bc2be5dc7dd39f6661ac8254ed5c1977214af90085ccf3c33011ded858e5d320e5ec7b0533b5a9b087707a3883b5359d87667ca57a8a7830b8132a09d2c1b77b67f66175a6a377ca33cc82f3344bb27dc6bfbaed08bb42f71ae820b02524beab89ee9735e7ba5e9930592dc526a41d70bdd9d49baecf01715d4c68917ccd18f28b5aefaf116ea4fdc6799febe74fb67c5269efebd1e54c9f504e34faa8cb2a28a0a871482feb78abe0594fd817f74b0ec839cc532bd5883893417921e045c4b2e04f06a4350b1fc02ab75d79897a48645f375c827f1cc5304d6120fd7f2906b30ed5e419ac483545cdcf777a145efb85dc57a5368bf649d32614fdb11660794a87825b22a9ba6b88af668bcdc1953f67781ac4bdb972ccf5bd94da1517ce7bbb2e9) (k 9 14 0x118d31efc3dd8e6592b0868be3ca6c49f732c331ca8caee2343169dc9872b22cafc7fdeb2284fa222c79516439598f289671f58a9b7b225f784ba35a8efda2729715a197a1c477726f4a2fb0f7ec98f77f04d27ddcab50619f63dee97df62fcdfe35e7da71083bae139ee4ce6540d37117dcca2bf7c35078e73afcf0886bde5c9c41a6e0d01d43e877a7350e3971c357c1a79b7de997eddf48544c47953493098476f5b7b6f359bc45b58861e9bb0cfa410e3b030bd0cdf17c39becfac69e52126b4398f09e32e38663f5884eaca4fe8c735b945404bb646cc7220b20bb9ad91ea1ccd95fc65065b9c7bf81a4f47c56bdf045163cdfd6de037f65fb31146f1c41f90db7c6e97711e462fe6c91cd2f234b0366cf523e508f298b88f5c73065414c5dae70c188b06d79af034f47253176b8360c75fbe130cfc85fe50e67070b98bc7133009df4cfedfcf27f1ea873ed7f8bf7c0d6723fec8dafab2b13f))) (br 121 (br 91 (br 131 (k 9 15 0x678af1662cdbd462c3665e8742069859e3fe2c1ab3ea448fa3863e6d256099eb391fd9ea8c6bcf3ac7b784bbf0d47910b5d9ea568c3bbf95a135857e6dd63dbc8f3c5dd470efe63bbf95a10c7ccac7bf03767aa3358a9db3bc7b7b03a6c1a0d3f8b8369c6b65118de7045fda42d4647b5d1c25f723d6cc5fc28b8eb35e7a3dbc3285bcbb30b5fda50a8e756946171d66bcf47b7cd7866c9f906d397e3c434891ad3c737660d2151c628f9c41d612ebb347b7b03ef62fe14bf2f6984c68563497b4c56346ccbd0e8447f523d76ae8e66d4ef303a0e2c7a96cc7497ecdab4647b7af869b322a38ea56e47b1e4496dfa3089bfb308c7b7c18bf692f19615a61a4bda7d0e8447f5a39bcc59a43a28fd594e732b3c6f8f568d640d672ec69a10b0f6b6fbc79e656d21169c78ac6bbe3) (k 10 15 0x1a5f465c669426b3eb1378b214b6a9858e60cd62f122341c721741994cec7d4235f75d232eb6deb881732b3e59081c4c1fd92c8aee37a249906175db1f10cac4459c86673124fa867ece58359f2606b3fd4aca8357e7dcfb1c5cd108986fd60eb903a5f94ed9a4c5acd64c5c56390b8268b39579f06667fa94cd3577e0891f988d88448fa94757af167517c5f0edb09666d2df01827d5bfe234a58748bdec61a7170372d4e13ea4bdf09e929947316be51c50ebfe25787df7b1851d3ab1a7392d73173ea5634985f1a63835a67acf7e13cfb10d34e990b89cb3afb8df7f3d63ad94bc961b0cb2b264b2b428655932c42a752b2661c4c8232268b0ad1b7dc98d9d88d02345568b05d9c9e9042dab992dc9505ede6b8dead1637b9279f0ca94324b72657a2ba70579f26de336623693374904d5995284e99d730f6cca5ebfac31e98d9a7140def9bde832890bef88933c6ca15bcb7e29665f0b9ee7bae38c6cc6ca85df3c3dcf78b3a3df1836bfa62faedf509271977f457a08d7c2eac3217ea0ba2467ee2ca8392afb122c9bcf434d1b16accabe645c47d7b731fe745f58d383328117f652345171beca1db33ad346be2334e2e317337fbfccee5eb11b492940bac8bc8adbda2b3236b93e8ea568cf7fac4de2c0be90551b190ab1ef8c865856b65ed62dfbc56fcf0c7efd469e3219623d2159db6cbdad15bd713a884f7c7a4d62f6f0b71939fa769cb1892620e24638d8862994df379ae17c6f73c6f95b29fc66c9f9378592dc8320c2f8e25ef886f06efc53d3a1dbe4185f18d97e7a3bdc5df655f778f)) (br 95 (br 131 (k 9 16 0x55d1d84b7844e57dc2617275d79e58f588ef7e662493d6f3bdf529dd4de7642b4c62c72fd7015a0f5bca87be637fd8deea8d76118bfe9d215037f5a6a1f6de379ef6e16a5b7cd24e7ae74634ea6f1bc6fe8704e7b90847c716909e2599fe6bc8cb1c85ba9e6bd2f98de0dc7068f6f23175b5848ac5bd49e599c8b64a539c422e5b77b10f69075f27c9a16ee4d56cb462b18a13e453b12bc716478f9d3a516f9c422e3fe448ca3b7ad97f64e8df6c846fa23cd6127c5eb49237f97f5e224f623217a4d2d40518d057c29614a011137faf93c216d18d3cd6f1c49dbcd26bfe2980979cc5d8137abd37e4119b24709a1255682385923fdb79ff222756433b30cffe04187e064721155a8f48debb56044aad0e737ac95bbebac3deaec87f5f97b0a1c0659b5ebe17f934ecc4b1ab5d6bd4616f0335f64b33dbb0216951dab659107254a61e97bf85654f7a844e062bac34b34e97ad6f8f118461b2e0639cf40dde91ce0559d92311ea1b57e92ca2a4915f76fba3686f299fca3d5c8da206c668849bce7036296f4bb4b7b9f6a2c7b4f13d0d5d0bc9f6dda73496f75d4da27ba10ffceb337dbbf12dfc36827386ec2ff7eb24755c493856ef3f717196799fc93f5a385fe13cfcbbc859cd97ba5fdb79d1d6b3b3e63faec5fe1e060d748715c442bfea3a767cfdc0ad67) (br 143 (k 9 16 0x3dcb46b5d027d234c973b3fee387497b1717ac42e3a5681054419504fa4cf8a6d9fea57dc69c92ef39eb1171016fe5568b4ea04e6bad2a650ad66e4f31fee89ce708e0d8390941e59ffec63c225f3ab1afa5d456470e6132de884bdfa91efe4b2ec19af5f491ebad68aacaf03188b891ed25568e4d6757276479ceb9f62a7a6a381c253aae5f47518357493c1c4f975eb3f60d034bc9432fd9ad5cb57f69ac5c7941a5cc23970925ae2af0697193fdad23d745d655789395ff6b882f5df7e1920366b91e314363ced449f78e844fdc26e7ace8e884fef74a9d917115e8e8b8b7b02dac1394435593940ad084b9831cbb534b8ac9f7465bd6f067d5c2472eacfe9cb385da47b4e483b579f650bb27168cb9ffb84816dbe997787dfe9a4d234961a16869e97a5e9458567b2dc8819165afbad08e062de5217a05f49cec5f4b6e7f7e11a4139cee10be4fee1ebec6e4ba56ae2d367) (k 10 18 0x7d963712e98754a961b73092642e5b2c2713200d6a57254103929d0d4599c9d0d01abd952bcf51b962064b69cde6913dea31694e9d32b236855f648922dcec3372654b67ac564237b8496f59c9d34a15a1c3ff22022d4635c84fff3ecf6cc7ded0bb99ca5623e1f5e38794acf67588ce213386ade2d65d645a84897e21b16a13fd95987e139485effced37a2482b46f2132166921221e1e5348df14d207ec72f6ce88ed393afafc7274845a9d5cc861279f5fa46f4485c6473ebc5a85b4459c8c8e56a52a738d77f7535ffeb4e71f407fe254b46b59707f96647f5b3a0d5f8588a02fe5f8973fd6cf4cbc17096f45d9d6c65fa1c2b6d7b3e67c5c83b94cf95ff76611ad7d497ac422fa4196467c9d91f7a9ecd219a4fd46ecc72db9da64235c56bd0ca487646d5d1c6bbf81d0ebcf7496cf732ad18c52c01e92216e9289227d7ae7f57ced41a48af725d866d8e56ae202d7c3229ac98ed7ed1c9b60ee60c9ede26dc646a4ceb7950d62e6204ea56048c53af5e06ec3d2b1731670a857b215b9fda27d448c9ff6bad224fab40b32f40201330a6833e81eb67a71e3d0cb762344fc21136e8d69e4b444e22677de11c28dedccfa5a4a393267116fa7699e1ec9ce84959e823ca65e19d1876f0ca8e31703bb16b380b1a33dfb7f28bf0b9bd3e2f18997d652fc84e97d4344b6722d96dc84c4bd12a59daa3e4d725b97a645bd25b5cc1de7fb3d6cc73ce5b25b92d834f5cce809cac45aff48e613d90db769636c26e6de54d7750e659909f120cec4732cc86ab6237d72b69c23328e7cd890796196fc739feb662be7d39a0c8cade70f55cd9f848e5e06437621fa016b9b78deca2fc0a184873ab42672fdbfdc2132dfae7f688faadd74c46f701223767b9c2f22377d4385e6ec1246ac8f0ca5109db424e29e2722d6c8da84fee411931c81b68819066120fcb95184b7951bd8329bce2facefd35fd902f4d7dfabf27d845f09f9459dfa4b3e7d9591b2937ceca67d25cfefc20091c7030223caf58dd))) (k 10 17 0x1663f906bb163c46b30d478b88365faf0fb539a8e51e7acc04db4743ba29a010ee0ce7958e3465cedcf44aec7c9c13e6a479e2317856e8d00a2c7ab26275e8b9e7b281975d96ef75be502d9468730e6a1df7661ee8bb9a4e7dd1e8f45f463d0a71e23848d0768339919ed9dd2a28a2d74fb3d11a2d7300ae6922b74682b76cc45f5e1f6ef141231f94e5460bd714b7b271da8b579e2f83457173c2b763c9e933c2a1663ee6f492890da2e4b1e5b3eee65eca2b02c6849d6c23a07f6568c8aef9e0bf2d19dc3b88eadfdae21695898f33cef603125ba3664c41cf72b140b01227cb327166da30e79bfc0894e5643993d1b3fb39c5558ac57f5be2af6eeb1cba4b38a7a82ea1b7dce46e329f7a47f15efbcd9f7d62faf5fe2cc37491e67cd1d4b7dc77e53ab3678ad2b667d95e8fff99eff143f954b7a4442519093bb28341a1d1046a3d18fe82cba48f23c710693e11ad2fe50bdac5b1e1a54bf125b57e09ceb7677658b6c0f0efca96f477cd97e5fb4c297e5e238a04765d198e57a0677d6ca42589c0126f2979b1cfdadc2feb73dea2309b1e75f0468c4fda2a1195079ef535a288bf9535b3b8440ec56dcdc7ab86130d18c65c9a32286b2c792cc413ba341dcb2ca46be6fcf04cec0074d9a6fe268c595ab2af9be3c6512ae89d986f6d1d6ccde9477279e1fc5c0b2c91af82bd6cc26df1f1759742cd088d8978573e58d6636632a5b947f752b2b9e942b9615f2ae8d145fc0196e5ea3964edf660a9cb8dfca6b49da623572f3c985744ea57142d65d732169bf8eb072e642d37f02ceff0190357ac2ec9dbcf5e939ffd3ea22b788c0658ca43f559335c26ac59ff9ae23ff8d326ace5cea77fffcd3135726cb18f7a2b168b508d88759898c5a8498775f17cdf744237ab0d930ac986aee083352c8d95c63b817b9e00bd1e8a9dd08df620d83676832a20c2f14f5dee8366f20f18cf5a849d9884c6c40cddb377126d2f1909365d39f))) (br 122 (k 9 16 0x6fb291b4863bed272f58a35d94b546ac34385ba6af41cd3f10da51759d8a341f996515a308e2465a22efe0cb6aac567ff120dda41ad912426bbf5b45e7685b3880c37e2c1c3fc5e508c06b578ab2237ce5eb14c5e905e6d09ace78b5ef2cfd253b21b0d0b561fceff0239f8803df6a06c2c5e031943dcd796c81617ad91979c5b5b846ace6316accbe5c0b116dadc5efcb80d64fcc8ba163f2c8ac7fe2110ff7c57f71678ba816ac687e3ef5007bf1400e9b3bc01d37c27f13568caaf8262140dfc6559055078a193a8b9f5d49ab46690feeb142533887f0d3615d1c1c08bfc5e51948ccf01859cf397a9933c3d5e33b0fc10e305ab01e84fe280b8a34708ac50062aac424fc2aac980b5615f9b059fa146de078c7d494d2bff4c37b48592988fd628ae69758b4d9157f95147235762c2337ad632122bf62c1c2be93161ec3498974faf281e11b176a2359ea7e1958b759d224e5de109577881dd6dcf087b4399d90d96a357cc85805ba99c6034432ba07e177662852846c5f64a2464ec538717870657d0a3407403325f25bbf55d99732ef4c6f5d931452476cb5d930f112ecb99d74fdcce308aecd251fae987f02a3d90defe15d24d69272faece7111d316cbaefb232ebb27f4313e98c1ffe7b8af076f00564021e41c6f51ca71748c6532a61662ac7288f0762cf12cffc6f2bd6e8fe3ea8bfffc14fdcfede5114cc4ba5f0b565d51cbfa50bd) (br 116 (k 9 16 0x46ac6a11ddbef50862e9108dbf4ba2f01816448ac5919508cfc1b6e7a642bb14d38b5a3bd6b870bc549dfadad3123b20485f417ab0187f23e53b8fc9642acdc4b4642549821a6c4d59fc4b4e97a30fe0465df7d771de4b03e23985e033f274ee31609c1dab719755bb6c98b450ef1d2f662ca7e5c42a398bfa72a35adc03593b25b1b490aca62bb51a16657c2fb4bb8fc789f8daee36210d8fa5aee03d09fc52615c5ba0992dee84fc4b4200dc2337442964d5a36f258ee119f95e5883c52bfd3308e29755dbc5b1d967165d7d8bd4bae5003394efd11dd3bf0e10fd5d6db510aebe930bd8de2276014774ef0de81b6a14a1030b20dc884e523e14a0532dd282cccb5634c4d68651d99855063f56841a1c1b35b9d8ad0ddd366450bd585e738d15b219518d315f09b5131652c519c4bad32ec2b787b5130af0bd6b7594a69cb561647f358a65d2649634e2c1c45d3ca4e95319ba4277e9ab225b328671b6651dab8dfe58a0ec094a961dda87640dbe1780f95587665d21f8c775d2d3e857bade3971ab0aca659ea940ece5c5a096f31beab260a67602c5ece27d2999803a6ba0126ac5931be94fa88c76df2c6f1d95d8137ad0eee840d24ec1f8f4bd) (k 9 14 0x8c477611dd88c54a2adbed80f02464511bd6f5a177de825b98b2fa08592e89769508b644b655b325b0fc632ebb62c412dc6462c17041e109f9923a08ea24e4b7bb104b7196d16caec6518bb543059757f42a6936ce87e8a5a1fa817eabe83242dc729f8f44fa9907d10cc42412dc0865da836c5f4156162d1715141d31a7ee72da1d876b52c3f437694df2b08c85687e77562dea02ce5dbc9863e5239d698edb64c827285b44605babd9634776934832475a6ef8cd277b61b8338c34817a3f43465b287e13ea1a87e2e62763a0568bb6f65a276c2502258a3f438b2f1155a59885a9ec91efd0b58b250337dd4ae7a573a8c2c324567aa7159eafd4c567b042cea578c69befa754b49159ea77e8574e7a9518029478bdebff076e45e153d92b21785e2c2d40c26316aed457a609a58b18a0fc24b692a7513697b2433444bc58236b148bc21bed482724d59efd2ec22d2118a2dc59a5158be183883f531643a74c755769076df14a88aaf0d844bfc42c0cbb2f02f4b507bb52bc0f02109d87b545ab740c2d4eca61d9ec3b57874427306ad2d9dd)))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000000000040000000000000000000000000000,0x3fba8000000000000000000000000) :=
 (br 102 (br 115 (br 85 (br 122 (k 9 15 0x823100e698f6e379e93cbe116eef9343c422fdd4bb1cd349006af1bf7f16006612cc3dea5269b73eafc13168a643be2c3dd722afdd1bc8acfafcea5038a9a112cd0aff76e0abb8bede8183f9d36ea5538903fedd7c7fa74b93504d322b7cff752d988a94dbfd7ab439c4e6bf5d52a9915afe99830a52e04a1f47b307f5fe537cdfb98a8752f742e747074692f544b87c7d25bb67147f3146003996dee8c50a535a2fd7aac16ff2c3dafa59d4e0ce63312e19fa92be2bcbe768792ec58be0f7bae5ccfba6233d454294bf4d2f934c0cbe27f6842c0cd310d4d652e38b82b0467bf20b03056fc2b049e16c136c1924d361cb3822e5d1654c7256863e95a6285289731dc225d6af8ba1ab6cc4b8680ec90d0de3b7897181abf41ad0c5fcaeebddbc318ede7df216a51f31cfa66f41f34c37664928e96636be33ff4077b14566139be7af26fc58ee436fb98742f5f8df77214a291ea5492a01cb61bf8547752378954ad20db734cd37a97eab90c8410fd5af58b9) (br 131 (k 9 16 0x2a6fe5a83d7e09a6687f6f2fdf85ff317f8efe0deb15c57a1f64d80c8b4d94d9ff1fa9b10bffb0dbfc25c9b01a9b3fe98fff63365b650496a6d18bfd37d8075582febe3dc330e98f99592cb45ba62d82fb7f7a15b6c8b608b5b71c33a5b05f6fe36f05f735bcef1b614d6385b75736fadb641bad15e7106ca43fabcd78eb43a087f70dd6d5822d5ccea8495ab80e80f4cdc634bf24a68c796038c79603fb0dbfc2597f62d01c4b2f4f9c41c73f98eb20d20e3cd6f0cc4a30afc3701e6e383f23f308e2f2877f1af48519bfe0b37e9bd42cdfa6dae3d3e2c215a17779de36b1c5eef1ae436af94e6ddbc2924b45f63d4c2a2c272b7fe2d08b97a62dc62cd387a50c4b7f977b25bf76e7d8b74dc84b4ed3ef8303dff2245b271d0601d2ce7bbde0c30a2d79cb38e2ca0f5f6e0b74e5b18b6ea59a36e4a83f300e63ab3a419060e85c3ee894d74d0ddb9b7835b06cc3f055e9ae2efeb30ccfe463fa6b790619cd7a41d989ade081ad44cd7a41d9e6cb6c861d08beef63083e4a512b6f7e44c184a1ec719cda7112f4206b48d7c6defd345c4b4a83b3d304ab46d96f9ea06fe46b3fb0dc6d8524a54dc697) (k 10 18 0x2fc859f0f853f65286f370fbb81c7a0ba7c698f9736990ad35cca500e17925385b732bb7819f7d706ab51232f2e971fbd9d962242f2c0d32638b885a6b4dc890bdf8b7f9ce98ee847fe84a2ff18b17e657fb0634fe9a6b4fa847c1f928d98e2b0fe712e0256d785c61b78a7a85a60a9eedc7e4bce801debd47d7db9afdf243283fa011b7ffc19c8b56d6df5d2cbb3318dcb3ef3a87fb325d68b8ef1fca45f1c970a8dc02797de35c8ee35d685ba697a99532a35ecc37bce71a697170dba5f5adfb06639472e2ac78e3f29f5e8eb7230f3adf5c3fb9874d700eb7f8de09d4f3a036d48fb477372d48c6fc20f8b4c244fbb876ff4d7938b18f5d5349d23d31c03b7caf365b645af1ac70f8ade8270cfee2cd1e2f407ad75c0f5fb30e52144f9ae65f0f02d44f9fbfd9a4d0d75ea78e0ab786e6de6ad0019bbbf5f18d827033ef5248bfc1bc0dddfc3d8963820535f4b87253011ae380506356dfd507c5fa99ade8837f6b4b8ffb5c36e3faf24419986dd647f5dff72af29c731199897ffe211c418fbfa5cbf3bdcd2fd373654e07e6aff4cbf838f8b106728c92a9a06199f79cf4835fdb837db8072b467387ffe194d1cf0775722ff5cc3f0641a681f365b643ddb8074195a335dfdff2e61ff5f9c73b941af88c63345fe577f7a3ba68fce26cdba69ce6dca602e44e9910edbc180fc5e703e6c8244e94bec183e5762cd754dfdc83e7ac59537f03e98ac0700e56be01cadec115c5aeafe296bab01f18d20c6bb53220c4a69cf78ae36f3464ab06e641a5e7404a080e7239dbbbc310bdcccc91eb59078b21496bfc8560636ee4dbcd1f8a411ebf6f06aff47935f6f06a4ff8c9b79a24b6e5a09313e9a0e1c6996a2c594ddbc186d1f36f06ac2fbfe0920f4dca50b5fc251f34e0e28950a526de0d5c0faaeb85c524b07a6a767741a984353312afc4f92cdc707ffe0cf814bff0fe2eeb56943c1745c075264d6f7394abf6613f8e3bceeff7e2fc1aa3ee33b572ebe63ef126598b2352643f70a7cb3379e810dc4f97c6f0427de8a98b92640e2945231043d7f74835419a7cf7faf558ed1f1bd67de0f9b85af4bbf8970cd3e8a8c5366be01c973a523bc9fc4eed9265c8d2f))) (br 97 (br 119 (k 8 14 0x33749b2c329725f883912e2ebed73205e3b5f46f1821da9c0f6f0ec975fbf522fc6f25dd90995f0fcf47619415f16c28a4b556ffdc85155e85e8d7dc8b3850968ccafdb042c5ac21332d55eebc905e5f6b990bcbed782765766f18a1850b409c8973506e973bbf9d155dcb6aa2d5d81ea5daa90cb17e854b8d77f72f89040f851ee1f4f6bbd6f0ecbba5bfbc96ca3a1b5d2fdafb2b453f892edfbf4485009aede0768b775f4851eecbb03745f6bd5eaf4bf6dc1e1785a2f7ebe35c5cdd2e5b42442de75f74753) (k 10 16 0x1f65801329425e9c4bf4dd2ffe2505c4b9913fb06bf12e0f9992cee14294a149dc48f43beae40efafd9a0eda4f69e85920d6149d0cfd834bdd1ac3e23534f06a3f0a4d5f8334e3f80e3e97fe5e0731fa9415f1585207fe2b0f4a077eeb6bf0a03d2ffe198ee141ea758fd08a8b0f4b0734094e4e60f834b9063307bd3e8e54a68a41e0794814bff0962854652e253ec1879a4df8aa57ee9aca4294bff0a6563282be1faa607a5021c8ecbbec82644123a1ff4625aa60c9d99a40ee48bf53e94c1afc53ff268fc29e3b8312412f05fda32fdedb8ab904590e01ce145a1260cfab5c821fef37e9d5ae7d2bdc94f2f29e75ff9175e6d4c893ea2b93fe393f2f1ee8233fb3688e48233175f882bf3b5f1fc0f3f4dd792f4517d0f4d16a0ffa53076629da69d05cd32abb530dadbaa6474eab09cfd830983dae0cfec1cd0a625afb1382fc0dfc63abfd6fd2f540f0262b42943cfda445fa4a22fd25f228c106d74c8b2943d7c520ac08d887952ffcef67fdb71670a64e629ffe3b0764c3f173bfc61b337dd5f4c9ce0c3f8d9f7e5d401c6c618abe557297554127d9362984039bc03ef9064a857f1b0f4b8ed1869d4f4287b3937cfeb300f4e97ff8b0de0203c64981c0374fb0b62a1254db994294ba7bd53dc2e415662868826b427542684aa72dd85d81d25686ed4c42ff8fc5fb30c92cd29e42a9e7b14febff17ecc327e0ee0cf1a789f34e5c22879b7fb13c87381f284dd9f705dee6f18ab4289c5115a795339832ccb39a94d0e157be9fd29e53c6d92870f3f0a1c3c4f9a12878774f0ed7d64a78239dafede4bd10684b784c1203c7e4bc294c01fee4dbdbe17fdc4d5c13160bc502b76f6560ee9b078a7ee4fa826de17a145b4aacaab7d7dc4a3efe0a7dc9ae8fe858a38f)) (br 87 (br 125 (k 9 16 0x28bbc2e016bc939c770f98f125e3d0e634878fde3abd3ab1b2bb8e2e39e48d6d35a2e371138e1ab3efd7a986f6d15224dbde1bdd38b469668b521bc55b42cd03c3a27be8966150e6ea32edbad174bd4e0c638461b1a432fe0653097638dbc82c8d5e8dbc90e76b1e9c3f37906d7f23569ee1f2d21a4a06ed06b0f1c9af0d41e8bd6e024364fae8b02fa7827d3853c634f6d73ec2f0f29d671facd2d96e744eada074461d0b4c8634f5c7e36431fdb34fad4c15873a33a904e10c873191cef9ae80d2aa2dea47ac7d429baa253869521f3763cd6c39868dbceb8743ce8a7e34e88747e6226746386e321c6e1886922e0d5b431162f37b9dc7d42f4485c11d116b08dc6a7dc69b586eb834fc1aa5dc86512edee21e1eb17c53fae3d388636eba614fbad9e41fae1cc6f0c6ad8228ada1c120c76fe3dfa8b8e06533dceefe7bf51ec1892ecee29f7c630f04a2a9f68973be2ac2219ccdf798a43925e249c731c9ded4beb17c61e8c1927dc976d0c68eb53433be4e9adbf) (k 10 17 0x1fe866f84bade9ace8eb5b380faf1b0ff07c6cbb0ff990e439d3163ffc91e096763d181f9a8fc59bebf116bb4264912542cd9f3c3b60df1662e3c4e9b926fcff00f0dffe61b820da500bcc0236b093e2536f35162dfeaf3164b91d36f8eb3d65fada487f8de080f02fb2bcd1b0d69253a25d165aea31d2d98f56c8aeb8b5997842815b6b97e2f2419f76bce9fe1783495065cb99dee6d857f26a0d161297fdade9c010dcd1ab41ff47097a3b3f53848325495f966172afe1fe4bace8e06dfc2a8b6f0b21b2390a4a05ea31f6de7a4906ca6a0cb34a27c736c2b44a8334d691653115a6b46d852cd29160dfc67ebbf0e585bb9a303e8d084a9d46436659ad8ffd3c5c6b8b22918dea2037c965bc767dd195c5c784b8106af8bfc592e2e230734634970fefb2a6de49f602b716de419e29296ce1953035685e2f7e2f85b46bfc20570186de3401874eb44246d7178253c34bf584a7f6836085b2f46b35f6b993fd484a8c7b96dda1e2a928cf42fa33db32f0a55edf12fa6150afb814e387874bfd08dfb6eba68c0235ee6d3eaf63c06ea66b92f3a6b19168bc96f06d6c972da7cb725184bab0b93ab3838f73225cdc4ba48781f263864d763cd4f8af11d3dcbc0fc7a98beb663ebc91e5e2c7a386cd77b3bd47688d66bed7320bf1c2df71b045844b993dc6dfa93fc26ad28e834b3018dc3a4ebdf331de28f25c346c6f87436a47f0aadc288b9a07a52d98e356705190a63cd12c7849c0675e86e36463497eb0f190c0269c31a70db0ad16714043db4e194c86cd910d9f4c7b7f318c77e430bc9021778cff10aae1959b3df523d84ff3d3384791f6e5b31c8e573fc4d1fe1ff765a47ec85b4b9d20f6e9a359e8e1fc2e7b8b478473ff7c63ad07fe3b162e0ff1bce2c8365b7c07eb9fef4086b8d25e8e25c346cd7430bbd06bab8d31cffa39bef6ec8f35cae027fadc7d45151d0b7c00ecc082b668ac5914e06775da8ea124810ffdf526dcb20ffecd1c3ff7cc59e81ea05cb4ff1475df52b6b8d0a94d9e3f2250955f64e72ade8e7a95b97e27e0ef9cec7d61966e763b601f249f290497e9a83be2ff51717e36c92ededc2c76c4f86648b8b34b061ce470141dbdb843fc9759d1cab775c6217b0eec1912f3496d85c4b063e28e7a10e02ff0e5841190f5fa91b5c25fbf9ec33bdb71992c51dd)) (br 95 (br 117 (k 8 13 0x1f44d1e779f46e53b7bb063ef78dc73c35d34c5e9e09f0c6e2f1a5d837229f745e6436f2618b0c181fc44dda8b56109f2468b30d5ec35dd78218eb70e7253e482d57c38f5ca4dd1ff591975731cbdc90cbb47fd5d6abc1f31e9f7c32f63cc72f4a08a470273fde394fff0c80955ce03ea16a0333126e9e28087a1fffef9cfd4738d467e2290e4eb4a7aa12ffd8fce1f50c97cf1de9a8f4f3fa738b5ce6e347a5e1b9ae031d98e4bcf142be9e1f8d12ffe9d5c537f40facd16327396e9f981efccfc11f1fad39ae538effe12fd8df1e2accd) (br 121 (k 8 14 0x19c6c0459a30ff3dc9f909a9d660307fa599bd9674705e2eb37f05e2eb31b79961d95619060feec3ffef93223552d07fe477f499aea7793f98e7f7931ceca7071f27faad84aa63f953b6c8c7a782f673fec746fef32731c83a720fc97e833b578bf50fe44c11167d9ede27d8d2a752cd5cb3fb5a6dd8e1a23a7c986252ba9e598f18f3a0d2486ce89f5aa13a359978571ad71fc8e9e7f8a786b906c106b1efcfa7522d069e0eab78172e6af06c90351952f036488cadd1f) (br 125 (k 9 16 0xd5ac57bc5e1787e77922e2061efb40bf5331d61814d19cfd4f6818eb6fb4f26634463ebdebff3ea1b1389f43458a25bfa87be6f5a452379330094e29808ec01f709b5979eb8e6f81af6bbd97150a65a6fe427de9bd2713ebaf3445a3dde08792fa2e0f9245cbc19bd1a8e1390319f521be9d53f8e3dffcd09f7f07ef77c7d2a37f23dd3e151ba2df7aeb83f1f3ccffe42d7bf389f506e8df6007d69ef2de35c87d5979ea2eaebfa8022cb6e77d64827f6d69e219316a1dac293d568d1beb27df27a79350e649d61afbd75e0822d4fd7dc6d6dce4b337a0689961efcfd4864bb7ce8dba2576f7ea25dd5be883336fd45c4fec19eefa1d9e7e5be1d8d487bef34eb42dfa752d86922e08e0e204eb5f467f7ea4c13eb2f24ea1b3891c4f9b89716c3fb6fbf) (k 10 15 0x1a1cc2a7c23914aa5027d7b7bbff441c109f7e6f97e8c82bf67e719c4edff64c84f8cf6446703bf67172d4b22bc0673885c464cec4199130bd38b3e4860ff021ff489b6f66c2016f8a8ff84bdbb10923bc9ff6719de77c21b96395fce396395e2e2177dca113c24fe7fbd02b42babdbe15d5e4c437bdf90664b651dbf0d68661671efc5e9c1b930dc545c47aca697e7f99f219866b5939ae51c7617efd3cb52780c275ee8704d8adcbaf2f09df19c8fdc09c0c3741aff3fea1c76b200f98031bdd6bf2f7ef507fd1c0bbf83f7a090f61d1d9c51c5c28ece2ef7e8dbacee85e25e12a25af2be2851d7a7e84322f2105cff5dfbe4677d07c175a8472b65f8b9fe793e946141f39a2b91669545f60c42bb7d17ba0f8cad94f172f28e5985dfc25170fe24a742f3bd1090aceb61ef8f27a6463c9171262834fc7c391a8f8e56cc89f172f1d6487267e9fe3cc575ba51c01803a6d277dbf8ded26ca7d1cfe2eb30a88e3ccf633677b0d1cb09f0ef09f2e19ee70719fa84b93f09759d9a25c53fdfa97889c2b3a7dd12486b124d77a06176786232b8a621a30ff4329cb2485e2a9253f235d0fcca7a0c0e2bbf379d72990daed85163b525ebc8715c4657f39d2d5afe60804e2bb3cd1fe31efc8f2a6b92b21660e1ce4e8fafd02e964e9b893d4354bdf9fe008d614c715c69b8854ade12ea9d9734639e4b557d74b1e06fec00e9e79ac89df336fad5c53de897a712a12aff6470d42383a2d547547f3570d4aff756e79b58062bbcc37f60d370236f24dbdf966e41aa9e761af994f3cca6eaaf359e1ad06e7f81a12fe71cdc27e12f2e83becb9a27c1a972f1e8a86ce7159d128cef52659b72d9069b9e6556c3420eab890cb0fcd3ab597867bf3ee48b64d6ce2675a44b9d0656184aae63acc7db6f)))) (br 91 (k 10 16 0x55c766affa85fbee7067bf4e14c12b97e1e768ceb96bdbe0d87c2b782fe48631f98131ab2186a1f7e3780f9a0797e3852fc32428c372e4f9571d01f057e7b2f5f03db7bcac87bf10bfc70a833990a83333b464ed4a4109a52dc2b7807f2251f0f08350e7300c1992ab8e844e1eaa93d6e2aa4d3d06250f0ada3a5eefcf6bf1e8cbf17a18f793ac42c36b358bfe90b782146dbde413d7eb34d79217fa97e31245facdf6700bc85319eff98e5ee86430bc9472c8217153a781f7e53d7eaf9222a495e75d36543847d407a987e683889bd6ec21ff114e0f19d3c01e6afffe415f2faa1bea82bc3dbc314207f303d8d546c19c6552103f90cea354ec8a2e4139462415b988cfee4c67e84c038879201cce3eb1ef42bc6466b3defc472c0203e8fae562db78fa94e2b462bf2a43d0397ea407f681f3524b77e2b11db01cce38f03ea4a37ae6586d9ea02564924a3b78cb65fab5224a312747a649420ddca0842933a65e81cbc29d6b9c377a739e81038070bfca00e66b57bf41789cd06cb9cec1c7d4e13d1300fce7501caf1a3861074eaf007a3da92dfce731f5021ba0a681d72078dca60c5251c1d0f560f9681fc842fe21770e508f886ff2c6c7de763132d92dc8fa3aa347a8310d6430d3c290c1716c38335be926d90d6a50f0366f9e86d2878b5b8c8661a5f0190c3d18df3d320ff170ff561fe71864943142d39a19393fc0f03ccfbe18f3a4a3872c62c62499119eaf979ced703e0e69de415f86073bc2e3e878fa1ebe778d823bc6cd08e37e187b0e6612cf785d343e0ea9540b86b5cc82f061789a1a50f214a990c3d290e0d5c8521aac1d39be03cc8d4281e9486ab068d4d98f2a40725a140f4a03d2a0c98830f9b6607bc835a11b0f6f20c940e418d3bf3220ce44dbbfc3fb52a98f02e57e40badefcb1bebebf52158d61432bede7f80799f7e585bbea44a0720c2d3fefaf8df3f9841ee8e0eab10afe361edf0c1b801dea9de4dfff34703298eefe14cdf079a80adbf1736b05d97239121db1e7b531736867343ca41716933783aa97) (br 119 (k 9 14 0x4d2981be608e5eeb400de21d93de8041b279ca7f59c71371de26a1b8b4269df3c696afae0ddad6a583617b44e02b6a6419d25bc85e1d84a1ca63dfcc11273591ceff37a575bf4c735bd0befe28e95e9d7bee73bb4645e48361ab331d583bc77f12d9c3ed9eff2bf5807cded10f0f4ae45dd780f7a57299fc67211b01e2b0485f6745726a14a6459fe5802f11b04287f9e3bf83b2794f590ed8e6a53c4f1b87bd3b5b8b5239ac0b7e126b387cdfd5d6c32d47635ab35e4e1e2bf2434b21ad3cdafeab86c2738ab7d793f982feff00abf587bd12c09fa1c2d6c3731550d6be8d79d550de3f3076877e853e81e939ead83af1c2a03cd7b41bce0d31d050a9a1fde33e20ba1a48be93552c1648eadca2c8a63593fd47d420fd07b01a7afcbf1c53d3c76bbf1c1f7fe21780fc62f43821ff1efcbf0ce265ea77d821d995f460efca4e2f81df20743d588704ef1bb9571aa48515df893f5230bd5990853b32399ee1737f21b86f7e9a31fb85cc878da5bfdd4fab6fc859a6a97) (br 122 (k 9 15 0xbe34d6e50a7cba86d736b9380f9252ff8e0ff7e72be4187a5c522d64fd41b0f03c1aaf661343d5c079ed58dbf5297f1fea82f5249de7af29ae921587a51bc707fa386c2542776f2af9470ed9238d87a5c984a01e3695fdcb8e394febe553ec26fe361e9742275fd8ceaa72bedc0d57b309e598781de516abe24a50f13c1b597f1e60ec97886abe398cc77f1287a5e180faa7d116a4c672959d938a403f28b2ac0f7295f970a6a83c3a22c458792e01cac53eb2726274a9550dbd8542b544a8401bec1f0fdc72af8a7c89e3c4bc298d4287937f035439f478f986932756e18785f6aae8c22d07e804a7c37d00f83f487f30677af864c26437f15fad08d84abda12026b55211335908d6dec9af603c9f9fd318ce2a27ede1ad06b01809dd3c12939a098e22b8c3c254287b1c11de5c99fdaced67abd) (k 10 16 0x7f6f649c84e84fb92c2ba9b7730939054387a9e27d5e75e84176a9f70c81c29ed6bb64c7aa2fa35bd4f86e729a3f994ba10f7cb83a7d8612b7dab89f15af9ef6e7d97ea25a8744c3c5ec139d79160191c5b7382731e9e35eaf347d83bee03d59ebec9b59ca24c136f354d90039a35eaf8c0380f3db98741853e0f3ee0eae8c3d2bb91781e29e1ef498be5fa087e38f34233cb109eda318f2cc75ab7b73bc5e16c3fcb809ecb66dc6eb60ce9ae851ea486eb4560e37f1f6e439c28fe3f9b66fd6bcd67fdf5f0ffbebf06de9a84b341b5635c292bd2fc6b92632f4a6b837f0f4bc31fc7ff241afc522926c705584dac5cf1a6c9c1c437f67bb1d08efb3b0475f3587bee1bff506cdba6b1fd84717de4f6ae9c212b26130e6c740f1cc53edf79387b87c9029c9b284ec74861bfa3037ae0a6bdb7c13921ee88d918785efc91a900e01d7b2306fee9637d44d2980e5fa6f5029a68791c2bc3cf6134705583bc6fafe68b21837a26de1e1c415f87c9d66b81f0d6c5fa98d1eea4a9887eea3049d7df8797bf9d4eadec8b08e0bafd0bfd4bf971c0dc6b90c746ebec7ea0efedcab4079d81eacd66aff7e034dfc8d4565af63c9c3e69ca4d1c41b2710c6bf9b7d7069720dae827dd136e6de19f745688e7407a08b51a1e6adfa385fc0791d8d68479d87e610c8feea32c9d36e79bf89b5c305b34b3f7446c7d9ec8cb208cfb49e6fba27ab712718e1effe62cb6fac1d83fbfc7bfb238264ec1f7c7d5ed5076c9e6a0ea8c725c6c98d694977d80edb570c257f49d1886d7823be4ee79a20c38308327da35c3c7117352bd03706850fb0426943de9050a9a3fa5c75909707897e52625c07cdc7aa49c2526fe8fc80f2f35cfa1e2f7a20c8c3c4a831168d49308e02a741d6a7280bd858de683a9d16254194cfb7f2dc10f41ec74b306079658e956c357b3)))))))) (br 117 (br 95 (br 79 (k 9 15 0x395c2770349d386ed60a06fd7a74524c7c41a9e4c5afd03a1b4a06d2a0daf3ca47c52deaf23c279d8994f41987074591b1ff9e3e7d6b1b9ff07efb729994730c9b09e4d282e7c4a35dca08837296e886cb91bfe3fe95dc7e0a5116b8f0c11c74b379c53c4fd61673d48526b3f3593c7c0de7837ff53e9c63d3dbd28539113f59054c9cd66dd491e29a3a9c11a7b7a5579ff0283fffa9f4e6ddde779f0da34ffa508c69ff4a83753476589dca2e1867fc982f3c910758e40f911fcd0db26c8d6a0a6e7887f470c29a47ffd4f1f097ffa9f4e23e9ede941f9e70cdca64e53ca787e1fd3e9c7980a2d3dbd2abc9a1fd3c3b451f82e7c63a510f8546e9ff12b5ddc7e0a0fb8b8e942521e1cde75a3fe799f83fffe7d280a1d86c133c01bb31ffa5d61660ed725cba047f062501534ffa587ce35c97ff83634d73b419bbd228fced12c922ad169d8b8cf90c7eb4dc087a3bb9615a91a5127775183051dc779a2520e5746e8639b6482928b66c3e713a4ee7c36ee67126749dcffd18ea7a55a1f8cfa7478d6e72e23897011f9841b7af4ec5b673a0ee8f8945be60e79d936ef2c3673a0eebddf) (br 82 (k 8 15 0xfebcf1bc3f8e678dcfbac14114379e764c67bf99e762e14e96684c973c7c27899f60c6987fe9b80dbb89d1c770ee663bffe4d89bfa505cf90422cff78a20a6e410ecce23733fb451cfcb705d67d1fe886da2de7d1735a89f7f49c1d50056392e44053f3703776e1c641759485e1fcd1dcffeb13c3cfff14fc15286bb1e687e0a6e0ffcf43d630ed3cf53270679a820537208175d53fe128fe7851cfe6694173eb408aea5c71ac0509d71175c7f44ba6d860983702ed8bff6b861c74a0a114f6f14a3b0892e3cde735805d683358fd9f4a6103df29ad07d6ff600ebf1d704df33f4a37064142983fcf967973f583f960ffcf960ccc6bcf3b0dc77e7eb088b3ad2e3bd) (br 94 (k 8 13 0x310b82e43e714618a30ca45cba289ec5cb4dc6b91d46990ec376b1b04539ec7c1835c9266b5b4e31fbd0c6b92c47c4b8331c3f2cc1d6f73c3b7fca3d455333f0fca30f9cea2d32ba8776bf50cdc2cbff9e3b966d43ffa85919c9b75b836d4ff5828008fa9c62f7ff1e2b2303fdab60f8b4376be48b6b77e9c3d976617b9e538e675b9273c3dbadd7646e4ea4ffe4967dbe660a0447cdf053dcf08f516bc7cb5e0a1879cf40e3a5) (k 10 16 0x1ff63a9c2b657fc73f9e38e737e38abcfd40d111fff39cde257d1fc702e26e7c7fbb620dd23fb486b44a628f5d14eb0b4e1c95229ddcb22d498629ccaee63acbff54a73ff584ba70fdb29e41ef09c77cb4b5924b2cbd33ac938cf5977c929c968d6a926847be93f68e523beea832fb96f60c4b8f658f45a0bca3d29e9a3e288d05b53720ce504b58636835ff62820a78bfe368d9bce029f56c7cff9185c19b0e0bbfda2c886bb0ac9fc5c4d860a53bfe779ccd632b23f240e5f7c7c451081b5e2c3be0a37c7d2e0cc7d1875b82a2daf2bc8c05016e5d277e9d6811ad5edd45a99f980c1f597a0ca76c5050aff39bffe74a7e12897c6683bf16526f50dc1853476116e371dd34ca50dcec144a8f29c8be2ca7a12f7b0cf97a87f054d3bd9d91e297d9339a5e0c07db494cc593bc76190533ea20c94cde81ce28ce0c7a952f9e4d2492eeacf29961f56f4e0e3c4b801f7a0cb39e25e98b2f4ac2dca46797a9303088e0a8f2dc0e60a2f77313e8b76793fb18a93adca79a0f979b89d9a1ccbc9d02ea652fff3e043a59aef4907e65d2f65548adf0d9180bebd56d8cb9278437aa08733b7b0cab7becbfaffa2553d065374b30f8b30fa953e486783aa7087f3e495d1296dc32415379c12c91935f6e4393ace67f85eb109ab54f4a708956a916a5ab1c09649bded69b8c7a786924141be3cd1371c63c9ffa5e78631fbc677af18f6648f674b6f5eec828cef5e9d2f16cb70e70b699ea904961eb20d1e04b1c67a933f588fed83b333ed63f9b829f4b602b7b765c3da7dcf9addf24ef1b9874ba7ada70b7f4a7b45929397ee7c52d6375a6b923e1afca97060d2d75d8e6ef40fad94dd4d06815361f3e988f23c5f3a7e5d0b2de7b3a379ec275c1f6b77c90ce6ed70c23e9e4d855b6bbbe67c873d7a2b95947ccfbdfa2d3d31c67143fffc66c7024b830fbe65053303607fe2740e3c9b33e7a19b1c198285dfd4e6f3d5adc5963bfe37d3e4dac2638c72c985ff06ccc7ce701a9cf76f395edd8d6e7d70fbe79b8e539be9f6a5d47edd2bb91)))) (br 89 (br 146 (k 8 15 0x67c4f9ce4a27c95cece510f993f5905395e7ecff7b4a254f8a7cf2780d5767f9c1ad74f87711ccfc6ae3fc9e3618464762b9f6278c9deb8324a69a910eb3f27f3c4fbbc530ffeb2c4ef0c544ff9c6796efb3399e4fd754527fd175854ce61f38a2bfd53f27e1ff19fe311fed605d8cecdee786af4f04f53cff3bcb227fcbd1ac95ea9e00a5b92eb2790f9fec8607c6c4f92b9e1b69cf34a793e43e712a962af8e457b88a660534fcc5e23f8447f9e37a1cfcafea731bd57621dd755c5dbb69853cad3e162177852b9cbaa7dc7c1b4f43effee12f094b114c51ceda9a70b157865507c5eaa5871d34c5e5a9b5a60aaa3fe0ab099e14c14d0fca09ea7e7c48e16d69c325f591) (k 10 18 0xdccbbf94f1bc55107f141fcda23e36822da61c4294dc146d109b97eb18e9e02a69b9fe6b2290f59131d11d11ff59eb241a7cfb1ec7e184656528b2639cb9048e8c24499c617eb621918a515cd723061fe869f9a359af95343f420a7d252f0cf6a35af8d71c7205279352c316ac7866b9da69fe6e21eb1de83af1c09b192c34fcd114223ff78631f9219f9fe178be5905d66e89c77eb63832efcf3580a338fe9069f0151e958894089fbb98d889c1cd0c3fd25190fe682876429a5e6e9c5e9ca729311ee5e131e98a49ab0b3ca8a02bb9c2c7442f0dd8c174cfc728298c5e05d331d4f27ac3b9b9aea79f600ed4ff18a794ff5f8ea2759fe3fa286e54e6d11a78cd3212f07e6e448ee97220bac2502884bf591e1fcda214559f88c51f07e6e44eb063ab3346e7ea7e33ff7c05016885e1651a4e0a09e453f0529f1e2f56179064a0aaec419252f16a4b9105d609e4a8a3f050dc94bc3f638f1f165ac6e1b93d4f27cff579ac395139e2fd6440519e05c613f9fac41cf838912c79ad0b116462941f1c9598ccff5889c193f347de54d212685f3f425e4d3fcddef680a2f3de6934e57937a212fd99735cc930d3239e111ca7e8a0da5cdc141daf8844264dcd3225fac08cdf70cbabfd0bd35dc054da23bae247817eb56da179b9466ce815f7ebcf028da5fa612cd263e275f4edc65221134b1e6b34cfc57358d88a5c376b258a0a0dddf3a77fd2f627781bc6ef9a63a78769a4b9b9ff9f135883f9b6631ab130b223f49445fa454aac42495f5b4894da2ae3ea75a644d31fd0ab1af66b27ec42151625175089fc113085893a6e6dfbac14057ba6e34638b847be9ee4d3310ec571f8d6d051b4c71be1ce528051992f7b3184d9cbb7d8dccf479419d3ed46351fb2be3cd87ce3e84ff9a27d33e4de8425bbe8172ddc2ee54e89fc18ce28ab621f0466c306d412ddf5893689ff3832eee4da27e187a3f47c3fa89fc33707c7f89f7d45f222c319ead1589114f893920ecc5e2133a8cd05f3cffbc098b85faf5318eed89cf145885c25ea64c70b6877c3bff121f9daef53fa0a36898c38cb93dbfd2a654cc3edfe8b99eb30fe27be0c7d7508c37a431535f53fa906970173fec5ac319c4fea2a6be9709f9eacf23fbcac219f97adce702da96af2be7f075d5)) (br 93 (k 9 14 0x109ba0d12dd8f2cc2b8a8425dfd16a88b54a88a844bd5a27e0355ed805b6a3147291ab8e715e4db23cac5ba0378b6fdd4508e5a23dde76c542b462d529eaa079492e51296f629e8eab0368ee5235715d442bbced952da98a4c7c8a2b8aab28e2b1bb663a7859fd8cfe7acd58d825a7e7ace2a112e1dc3a211526ac4b9f83f4bb1e2d5d64e8a986953832a6389ebaa12d4cae12b94aeee42c63e2afb92c96295ca83219c665c4a573e4e68d754d60a6ef44ba794f2a0edcf9276f798e1b069e67ca70da7cdc638718a9d6885746c70dd70379f4b85e0503de92e7e6e2a65b9e050fe08cf56da06c11907f042e0a6e18f9fde63c131e4d3f59fe0db9c548a5a8f1fe4915c11b761fecf23a678bb571a39ccb8e71b76ae15298b8e738a574aab01d6138559715c67a9158bee0deb22da152302230e38ec15e8c71135888dad154b80a157236b1e08d37114fd4496545aa9945df9faea8ef0efde7ecb87f8377aaece0ff590ffef14f738d572a1fe5713c61f83f73ac34e15e9e341fa5d3f466c3) (br 91 (k 10 17 0x39429e690ad3130841dfa73198f9a79da630f15567f85781e57ded1ebd87fa79596be6023f9583c88740529f4e2bce79f9618ac28e47567fc7f23d38105794f8e91d7f81e1fe47a39d6e5f5ef7c539fc5c0ae7ea16e3a5d97d7b18eeba39449ad840f2d5c2723823afad48e877cd51dec1d29fcb0c4fa0c96f3cf542d86017add760f8164f573c82190523d6bcaa5bdf23f3f471f3bc974fa701eab35e3193620d3ed7c9ffe223c7930b11b5ad59fe729de56da629b0c7797f580f829bce0c45d363ca2638718a8cb83ab661bef30dfcab3fce5312b03c7fe5230c2a65c79373fc72c1b11b4ac61a20148e2d5fcb5b4672b11f3aeaa5c0e293fb95c33cce327cff0859f2f6044bfb1099e95ca6607daf983ffb206da85ebe87c92c0547e7dd44dec96687cacb104bd6e63abe330525bca18631a64a9cd3fc67f956a1ffe414c239414b54b3fe4e6e39d88ff6f8d7ca968fcf8fe0213cfbbdb2474d8472e1a77b648e8e5e4e2f6c91d36159ea778a81c6d589063972c8f6142c75ca61d7e6a8f332efe67b4d3a0dd6a5c3f705f3a029b9e697a6abace516bd939677ccbb55f2435505f6abb0be4dbce765b122f40511fe655f2550494ebfc239480bce4e2b92c092fcc3fc429b57c9845365ad1c8e5202f3564e896f3351f550c88d1072c3fc79ad67c1402c4cfa5d53084afe1f02910945c52f31f02ab4b8aa31698ff334e5547928968726ca5fcabe45caa206edef64a8f2af91f10d282e785f1ffe5e653ac91eb55633d49df0cd6839d23667912fcc2fa1f259624b0fff25949cdc054c2f135ca6090be611c7cd513a8f5ec8610ed73a551bfe5957c917b144d1b95ce90aa83895c7ba2c7e991e65d080e3e62d52a4b14f25912a1c463a78de4fee2532e2ccafbc529eaf0c67e30af67e3b6aa63562f8be01bce3a780ae500b87015b6d4052785bcb0b484122dabe4dcff1646179ba83e02acd5e17c3eda1ee719ec3bbe9ce7b392113b909ee70152c97b3a178a476cdc71e7298e582e98e710714870872be43e2cbd4233c679953d5f8c2dcdcff07a964b9e18e18320fbc7085e43f94b2b558a3) (k 8 14 0x2c8053fcd4440ed5eb0d44c23547c18f97288f5ec07effe792ba2845a33794d4fff107c7f9caacaa7d56be0cfd7174c1faa46ccfb4500b14029fe6e45aa6100ba6aa4413551f0cf02bbc52beb318dcff1b4b88f2a9d0979fac8f2ba609f384fbc17be887c877fbcb8700a83f49e729093d6309c5659ea20c9c57d2b5447aafb95caa47aac52b952cc078ca58f128288b9e055903c33ca4267955639f6eef15aa4c09e308a4f3fbc6ccf27d64ff9a04dcc184e084e6827f6ccd73fc82c609fd833dc852c7884a775c43f413f9e4885282b1027a5eb9fe3ef918877d6852829bbd))))) (br 119 (br 93 (br 140 (k 8 14 0x3c0fed01e7a5cfc75cc816916643675c459aeb467078c94c1fb3975e43e0fb8c70f16b3c3a7876978782e3dd7339f01fabcceb857edc66140a0af33ae0503e1518d74590a5375650afea9f1c9e191742f5bae2d874f0610f2c94f3b1ae7cbaa9823a668a4a1914735349434645028ed4f8e4f2a10fc43cc71538529f1f193c8643116e13e39efda16d4dcd3cf739cff785e1a1f812a7c535d9f114ee9e6b9fd4c4b8649e0cebd3c6725cfe8974a78fd6c3371f5ca0914c667fb8e2b8a9bef5f2342bc57c321c57dc7410fe7) (br 130 (k 8 14 0x5f97e4287c110d697e2f531d6886b5b0618a7aff5a9c38762d860c87f38562a109cec3e8a1af97e32558201f744cc9b7824742b438284e2f9ca135687070ea4685767c57c6cad7eb8ae15ea2bc329c72155e0b54ab858549cab586be35c882762faa7d47e2d17f847e1303ccab52036c5c15b0c3b8ab903c5f67cee0867369dd4c2fb3e76675cbc278d59f14718f56f5036c5ad861cc04984f4fc140157f44a4d4025d9398e867bd8a7e42a0149c4d9238a24fc249cbfd07774303d557eac55fc1de4eb554c3df9e4af2af872995f04745e675c18436760a729e87c56173e2a6bf2fc26c995f2157e1e7e97) (br 150 (k 8 14 0x29e53da3a53c7c0583e270c7d6539e16f4fb5e178175c2a1fa1e3851adcf748453d9faca797a915a6bc2e4296f8c0a4a97d3c34efcf02e27148fc973bf3c17b1c242a09f5d160928a198e9e6315278c74f3bc56ae7c8663d7e731656d70be9ea415eb73dd2129eed19029da2acfc2e30cb3c2fa7a9848359e0510fbc542a5f4fc4e2925c13f594e78a429557232558f5d16fe33c5c2f6370f28856c26b1b62e18d7725143852a6798e1443474f3f5a73b1d55761390bd8b321a779dfaf3c31c9ff4b4338dce0a0280fc67e63b18a93cef15cfc2f530e056b81e07f892e12ed70fc67e1a83c639587e7a912e03cfc56ae7cd605e7384ac7e2a0a5f7c436252718d6b5245618b5da03fb41b5dad49c62b1feb2fa7c1) (k 10 20 0x6b994bf7223cc864bc5b7e7280469948e09246b992f16df84dc9cbf1910f185b8ceb82328246b995f98e0c9fd78bf1916c1d632a1e31b05f3b992f5f8537e132b0558152fd70bdc99417e39ee533dce43a639e8131cd4ca1a8a4bdac6523966277be309b9385e627c614c1cafd60af2fd7328242f6b11cb06b89f1c9fd785e208c8d4cb89c190797fbe3053f7328d758d81b0453ac2f937d2f02fa9afc2f8389c2183ef8d5f68d687242c2edd614e1f78355b7e14beab0fc26f442af58ae898705970bc3e2bbf2480f9386cbc49bac6292f04c241ae671948a45612c4e5e530c8fa65c7242a5e8b10e486a877e290c86bda54bd68c7522f43098564fc45a34262b9eadc7d66b194374854e71d87e382f06ceb8cf8949c4ef7673dc9e38376130284cbc2f96e169fb38be3f18ebeac3e0844fbe787bf2a5d7c0780bd278cff712e6ad7cf823fdd2f3a11d1582a3ee67b9335c4bacd5c49f993a899da260a213de24b99760ed53cfae707e12b2884fa9bdba764985709fa64432589bda790d7c867f24f712e6a24b1c1f84d30c357a31ee6ed56632d7d3f83ac3397afc3f964bcf81b2b27b3efa67fa85e7a15fbf89fe32e62d5844c84341af11dc48c7f732c9d7de0e56eb89735026b75c4b9a84d884a1065168374266bc7ad65c0299490bfda5e67cd7a79d85e6a53c4f8776752109769f223eb8c43a789f75595850fc45e1738fcbf764cf35390be7fbccf84e9e517d352fc0a4f2298e2789bde128beb484d45fc6567c83f98aee13d270d44f23945d5f7cab225f485446b8bad3fd61f9ebc3f6060fe093eff3483f824c062b6387fa475bf0b7824c3c1b74596f7e7815249f8c30e37b83bf85fcbc22d7d133f0639af83ee7da228c126ac6b7f2fc67c5175a45857ae0bba901421d7a9a080acd9279da722efa91753089512dddb7704995aa67a18768c97eba19505b7f8e850ceb8f45b7eab9e2085e675c2defcf124b582b61d3f58ae0dea25abc3e7069ac33ae5faae79a97ee720edc5fedeec562bdaae224b6480576ed3234b1f5c87070aefd0ed470dfa181834f538b)))) (br 89 (br 147 (k 7 10 0x11734be28fd5b33f3fde67c672bb3fde7d4b55a22ab3e0b6d3e19e599fb61fd13867df023877e887f04e04b7e2d510922c66ac8491653ccf7feeb1554f5f0d77ebfc253cc4c8c4c3afce17283545c013c1aa4d49d903f2cbbc0dd9df19fb6537607e886a5f4b88b4f8724d4d50a4c8984fd5056737) (br 143 (k 9 16 0x67ccfdd158fed853ee2962d214b104b385fa5d133f3873b6abd6521455cf33f33f386d57ac56a413f4799f8bf3fbb14e935c49f33f2962291fcb20e24ff6317be63397ff6afe8493ff317ff72c936f33cd889f39d7e7f76ac4f94e90fcbf5649479ffbffb1e7277dbdebd0e34e98f3ea7e317a1f81fb1f3fa5b24b1ebf635f51484f3ff71f7d4f33f29627997ff7f55a36718a7c154cffafd4f15a9ca79992df7c8d3cbcd530fe39ceefb30fc3e5fbfe0a2fd9af6b0883248514c1c384fe1d53053ede44fe7ca5c8832427ea60bebc54c140fbf959d7edc9adc29eff1c8ffc0dd414fd57057c834f584ec77c283b5f53e09df7f1219ea6a2fb349a371a97ebe97aa29778dca70fc6bef3877cd5fb939c6e0a5faaa689f378227e141fa7ca44fc95fb3e1136a6c80a8206e35c815079c7fcf8e70531e0a16486eefbf5f14bec7e31c1fe9077d8093f963cc1f495d3c1fab53cd75907f3e1658a1496d27fa7c904f3fbf3214cb25bee98ae5218a98498c45a9e1838a5f422e0f2cfe6329ebf65d96ca412f324e5d825e72c621860ef3fa1657fa9f8ff80cfe157afb8a5896eecc653f57d586ecfad8ff6a318cbde920f2c5b635ec63fb39d5e0fae5dad87cfca418d7e4e57567a11ddbdca56cffa8c776217194e98d652af5f9e93568729e6333cd29f3abfb47) (br 144 (k 8 15 0xa5d0ece4631cce2900fca4df0379e3551cf6c172ff9d4884b3884b3da8ae435fc7c776acb6523198d59eafe39cec6da8f2a88e0d31f7b6d29cf4f5ebf8e8ff71aee8dac7c709ea33b198cc272aa2743293194c9be06552750f1f998c6bd4aa2943b609c29ba43b6432df0e3bb08553ccb9ee8ac8503ae71a7dde384e9148f467f84f40dd8bfec8aee886ff6d18ed73a96714d5112a45f88e82857a4cf125b8da679d13f243f7099c9dea752b69bb84e36213ed62fd5a98909fd60a76afcf4c8ce53db45f53fc94f5fa6e3f390936828e7e57570936da80ebec6da3b7d5f91490fef1f1fd) (br 151 (k 8 12 0x27cdc611ec7c707424b6195f85dd4678d5dd8f33f8f4cf1aa8a47b5484e3ebee1b86fbe709edd80a1ed3c6e659c05449dfc3540eccd3c17993714fedb78e59be117bf6c1bcd0ffbea80d2986dfb1b89e67345cd6133fb5ae5f338c7c3f41c4d7f93d0078d5809c7c3f2abd20e1929e3318fa2c838ac195fd3d358bdf298d6ac6b7b09afcabec9e87c13090a7fd94f3fdf07ea86427bca280b6b379c9aaaf4cc3f0ffd848913f35e98f8fafd) (k 10 19 0x5d7d1773e67961fdd4e13fb10531cbe09fc21f827051723c45cd0bd7e9f6cbb07cbfdbfd0564f14f2790e4d65fe8a7fd327e4b1ae66ee7c0c39fc963543957bbc24b5d0f7ede7eb38ff9927d3aa983f2456d30ffd0a9b382867faa9cd876f9c02b697f246df3e63f38920a9f3eaff9734b6e6dfead9340ada6dccfb66d5b23696e0334a589fdb9b725e9fd1f79cbe34e5a7e486ae725afdb26a151e73a6a1516dbf64327c4255357b3ebf22f4c4597fb705bb6f7fa7f439fecdb626dd6d33c187cf4c9f33d7f4e53cf330fd924f219cf0906b09d318b6909061d39724d30a70934d16699ceacccdb9b58fd6733c0a27c1f753f3fe05348ff5d6668f253598b9c934cd59009f67bd419f99f8db10610c26a7e37cc29f0c24f0760a25c77127d8f5f852d5e4df5f80c7a9f3b4f57e4f0f58afab0f5da33cf0f40a9b49f5c1980c9627bd23d7c5663e4fe9e6718c7249224e38d4abb717cf0bc2e935338566e70aa9f620ddbbb45dc85e170bcc7a72469f518f4e1215e363f6fc1f65ebf961ffda792df71673afd58e139ff0d06f7f8cfb4f2e4cf9661bcfae19efd7d899520b8d33263921b71f584804b78d5449b79e355566355ebee6f89d53ccade318e4ad9eeb6659e5879d4cced85ee26bccab28e5b2bc619557bd4028c9fa1955e80a7399566631c915991b415164329edb9bee76d5709fbac963d068b9efcf74ba06b9028bb698713ada0a03f89dd416a60fb9dcdb1ef0cc4e017496c7d166339edf5a9cd258ed96b082c38fdc22f1adddce96c75c6b7ee1fa99871875f4b9ae5f2f3c98b1dcb72a4c9b8bfa78656618f8daf06b8d667b39c591adafa7801e78cf7e9a4deff19efe67a25348d8dafff966ff89b554fb5eeff1bda491921cd1b4cfda9f7ce7998621f0be78d3cf09f24d31773df827e32da493fcf371c44b39f6a61f71d67870358c48678970978c6c64df86e27df5258995f33e3733f9e63cd2a94954dcc7e71a4b4492cc92f9caafa3f4f7209e1dafc48c4629a31894f8c4fc27f509ff718bb9f2d9fa4be8f83bc69d5d0cde23b893919d2e498e69985ef))))) (br 97 (br 77 (k 9 15 0x2151398b520214f2b6e280b8ad09b6c20bc24fca414affd8b4856cfc179fbd1c4d349d8b17c05ff98c0a6112e5f7fdb0a2cd31176c1202a14beb56b94ccf3bd6ca7e3925267070145b839540a2c92de798b52ff2c6383975fc09aaaf6028afe551fe2c1c72048e60e7e5b8b67e2f65b3f0480f5ec0515fcef15e39c74ca154e25afc583c907e29be12dfb048c5b4c569b3fe5ffb7f012970752c47ddb1d8d85070b762f73bd6e58333f1cc3f7ddb85c74f7313be5857ffcd733371deb6b435c70b2711f470a6030e74e478a75aa3c75e47c1cac510a53011dbd08fc747b5f23cefed641dc2bfecfc5f518cecdb6139a6aa5ddd44e19ad419d76796e14a616a643db1661e8e96c4c56e1d2586d04a5db1d1d0e8d568e25a89f1cc970a619367e2c8c23a3ab47125968b59b2976dfc08b70a62cd75c68e028b285d75784f8fedb9014bb85aa62d6c2a5a89f6e14c6b6673e0e3e214e5ba47dbbb0c709b50fc7de3b500a6bcada7dc7ad08fb7071f2d9ce370feddd9c26b85f4c679fdbc662d0cbdf) (k 10 17 0x2a8844fc85caa0a1be7f4e51dbeae0ec147e520a8285c023f9e6a1cc5505539d837150533ea36a3d2c05ea0e4eefd483f9fffc5837216dd397c85292153e098b8ccdcec2ef9c592cc5eb212ba5d966e89c370dc5cbe35c2bfe39d396cd26e3f76045d2eeb1b4ac280a0bad9cf1630ebe25afbc9934bc8b8dab60a5b1f37df17c6f9fcdc1b816261168ffd0e02df1b0c85c0b8b42079a4f351d17c1e320901ff65730b117568a63697f95e262f1b1b44cc26e19e5bbdcedae17cc8dc96d21f6cf2938c26b0b8c774103c1f029be91345c0a028fb68c77487cc45f3964fd49a5d54b8ea0f5f2fc0b8b00a49338c928588d3de825b051de2f7f54ba5b3a9de30ea64b7065b6d9c9585b33a9adca93bcb91e1f69839ca93f5ba3add9607dd40dc50fbadd33d265ddd1c2f27dac5f67853c9a59997dc86ed7ee5316b141b934b3315e1fae6b34ce83ef33fd11470e960ff64376bf78389663e714e162c298e79647c742390704acf53b0371469bb4b8392dfc8aa3e66b5453c6d54c4374d17ca62e2d55c14f33355e1e4b33d707d2c33c6f4954aa360adfa1dffcb9e61362bd9e631552dcaa2eec9e697ef071cac761441fadc5359ea76798fcbd832a21b225d9fef0735c62abb8fe49f36227cf70bc9228fb3bc74c637afa462d474a3554796841cb0361cddac61cddaeec6bc5f640dd8bea62dfd69dc3e3b9cfc29d620fbd7b17d90bcebadce37bbba49c7749cbffd7893ebd8837bb772c35fbf507e887f04bb9c21ccef7b1147be5d500a6ed6ef2ece762553197072598f998b317f4205e99e7fcff8ef4828c7a48a0f9fef9ae6be998d2d3e0175f345599a02b5c610fc6c3f1843f1b423ecf56436184d71bc6093bc8fbb07fce840b10096f80fff1607c3c034e1c8cc0b5ffe0c5fc3e4c631e51c72d7032de8058dbe6b4f012f3750d40562028f8b3bbeada1163e6237b317bf52633fb504e7051dab3afa4e75b2ffbe5d5f1)) (br 91 (br 121 (k 8 12 0xd4cf5678866379c77b9415f8ae9e1a95e7d38610246307167491ead7c46599ae8de253ace4f54bf2bd4723d9e8ca3f8ac8b55f788be8d5833b30e46b3e9f17d4cf0bfc5ce2e5cbc56975f02f9ebf0bf5ecc6c3c75d6e9e7d16d6e9aa35c692e6e413e96cd365aa2bc5f68e4248376fb8d5ef94f17c1d727d03608cb112e6e3cdd46b3f162e1baa91e5ed8b161ba5d5f9) (br 125 (k 9 15 0xacd2b422aadc47048f9145b53492f7a427fdb611d4f778e79c6f2c5a1f07db4a9925687f48691fb63959c46da5b6bd2b57b1680f5aef6da187b62ff02b6d48e0114f5b6c14d165b56e010ded91e5ef8466134c50c59c8c1c5070e8dffb0cd197ca6e423621849d331f258e27d0de5c1c9af2faff7c4559d22e19b164b851d10e9d04b10ab5fd57e4261356448b88df6e44d06b9e705cc4b7184c7b76966e18b175b5abbd6633b7580a2f4d4fb9ca72362cf4dcf6c91d35cb32fdb1b44f0201bb0989ff52c9d15dda5b84e2b7d4b44ed8433788cf5adcef266ba329de239c9c6dc58b844e03272e67af103a028f1d7233e9d665f29cbee1392cd6f6c26f2bb315672e2d1ce5f298095a30662fdab610e2561d0c71d2dc9cafecbb16f1d62d6eb238595ad1ccf46631ca4da68fe26bd41e84db6131b101e23f13082e5997ed998e56ed47c2d8247cfb2397070b36db65a8f81fb72f7c07456e83988a3f89a835bad1ecb6c3d46b1cc5c2f91db611b9c6fae6b175b6c23512f1748e720e3bb05ba771b13bdce370d6e3518718fab1b) (k 9 17 0x4642bd089c55456c14565e9f269355f3807d9adab1689acc5ba3f89ec2835ff5f96cce2f58f75629e8bfa1316e9269cf6241098adc0909c9c82335633cd4ad8827176f362211f349259ec48709f57b3c564c138d81b3cf959c33d8f987c9e3121ef87db443a78032f8de95a03caf279263c2f91d17e93b5249db09919e8f1d73c48c1f6c006b36d47ef805ee3a0cc796c981aa301acdb64f0a03fb20e97b2bd470af32bf29e6a494e5f8f29c03cf46599ee6b9901f888f02f564262f81d0f018d72ebc3c7301f8832c6cc863723c4e6833eec5e8d84cb5a3844a6934780fc41a1980c5f935f4644898321f1e0d07dad9abea1b99ec43da6809a46fdc1b1197d88b9be1cdbe7b1e61e1d2d505d68e07afc4d5e03db45786d8d989d370a61e9757e7185a57a9f6ca7f7832f4d733edac97e0f3d8535d6e9e6799e5ba4b1c635e122dcdc0d32bf3160a53dcf393a5b26e135bd017d17caf1bb9d18859d00ec9e142657b3d65181e5f01229f890b666b85de8de3ea269b9af8b35e9e0b80a18c65f598d91db0b3b60485354345b6108496f7f8b8f4c709212b75cd6f5e53d081048a72f8840db2ccbe7bae62c6e2e862c86cd4cc9a73e2c5bc70a789ed3c2f25cdca611ad35bd16d196c6f1f5df06ccf6214750beb19189d62691b03ee317ce51377231b112e9a6e118d67e2c5fccb))) (k 8 13 0x7a573cfc8b62a0a9f1e49e0168ef26bac570f53e5135a275df38113fbefa7d03fc2ef1bab926d90dd4aa3ba6b7d3ecfba781f4fb9d5f7c07d3efbb67399c73c3b6ae8c27df59dacdf7da3e658017baecf1277d8fe071c029705bac0bd4f82d02fb6cfa5518042dd66a49c049fd4fa7527a9ee73bc7381673eeb1fdee57453fe6a8586fcf33be597efeeae453dfdd6081ae4ba2aefbf0d3c3a4e3c1e713e13c57e46a08ae1c93ffe127a8093cae35c7bf18efea70c3e4f2ae63bc9ae78b8bf57b31a5ffa7819f91a9f1e4ab9cd4ca9))))) (br 121 (br 91 (br 122 (k 8 13 0x6ecc5f65098aa329c2abf5f2291b790620d181950e1e975f6d561307a28c6ee67d249b2864bef234d242d3431bc6f04907349582516331bc65d9f5fea4d1d3c6b09b7b6f0ab5ddbe86062e2644e22d048e853d06fe2e5f8a5992edeef547daa31e9461be0cb31469bb4b860b864c0c6fedef659d6083197f3317630d0682e321e970361e1b66ee440a993dc9f921896fb064c69a75fd1d0ada1ccd386619966bfdb3c58aaca2b462ab2836568e24831b4e7b25f9c92f0d98ca6738188be4a9c2cb54768db0672e0d0d91d0ce2913849df28c5cd3413b241b3c3518f7a7b3f68d346fa94988949369cb85f6d5f91d1b7df1b1) (br 125 (k 8 13 0x1acb6544cb625f58a915664b930db6dac54ecae64dbdb786721d2d310eb09e25d9eda56ec37b5cd8733bf8cf0ddf21d2d308ee52110c692fbfacea7f21b4f290935a09e54279b465c13787d6378cb072b27f46f0ba9c1737c5158886c73b1d4f7c6822a77f2fc8e886fe89cbf41b7d99a422db476e9b24d438e41b05818db731b6da5c45df1049ab009027671c3c0c8b6d0139db2fb26fecaee1186c4bb17e5072b3f98b12e36479b24730e795fe33fbd05819664b97f8da11e09cb0317e6c9a5073ff03e519eda5449236784770be2b76b6770a0e70abf2385b42f677f1b7183869df5a706e46060d50f049b2b1) (k 10 16 0x3d2a0c637d8320c6ba31b11ac99623a993c4fa7383c59da6d251cc192708d679ccc281f2a214f60cf886b93cc9623b8eed63b98dcdd9891dcbb63622d8fae21197b63d992ca2fd89ac64a8bf62258d2ae41123620a67313c32b23f271629eb67bb4c295394574ef276c87d892dac23b30bb119c968c7f166b19ddc236392bf62cb3a0bb19dc1a6932541f2dd9eb42339b52c21f71819910846ebe2a51152894c92d6d385712ec46c3fa9e62eecb8f4c577b8a8354a17395d0ec59c6d5b420ae156d28b6ed732c5700c29b5ecc4294dafe45635a7628c4a2df8a2d3cadbcf10d698350f850890f491b03d251b1c64f3c0dfefca4c1b420da5c6d29de4a8350f53cac998a310b4c2b462b6f27142a1105ba4a98a39d698566e692a6b95eb4206d4f2b0f2bca793931a5b251ae85a64407f6bbcd31332c6cc2196f7173c65cfe8a7abcd7be847ca786ea7ae6af29e579f49262e6af17e49c2337ecfb1651dedde170954f578a93f267c634d837bc355a171fff10d274e6bd985706b6c95009472735c344a53c97b69b3ddafdecaeaf3ee7c7f165e0b5e447c5622dec0cdf15ddedec6030c488b98c7377b41bbd4fa708b7c3f87afc22b5be285a3e2b6f027db313d8567353fc69d194f209b8b4936bc7c77df9cf38c63606f4b9485968c57bebe10b8e8c29395a315efd38d1068b6b69855bee71846d2fe4ac88d07278506146c4ef20ddf2c856d19e83399e2728743d291b30b4ce73ddd1c168fd1c6c1656cb39fa8b396fe10f98f9116acc5a63ce128715a923e8f1605cc3d81a5ef6230df7d5c1bc12152e3033df03cdcc4c25fab24b7c77b4a1ebf1b5f0db730670a2522b442b917db4a9137f06971fdd41fdf129cf39beea116fbfdf89363e3bc8b1bf85f85df214d844717c8e8cfefd64b2c3))) (br 95 (br 84 (k 8 15 0x7d8bf5977c31522321e3af4f1a9792cd26a4b5713c39cf1613983192676147961504c24fe769c92b11f4126792a2c41928559f5557ee7032196fe67c94abdac49896fe62317dba8f320b99f3b0bcd4230d6d38ef617014a3e9309e9c1839f7803009ccc731f0fded28ba550da706445ff78d3fa136219f54a47a1ae89c1abd98cb813884ff442321785e1afe06bb6dd22bd9f83845dacf8a827e78052c962117684b745e69e7e7c2b88a51673e488a44568ca9984f11e7c34d2c9219ae8a5e72e451b5d22fe1a6961894034f2f12bbc024f1a8073f9eb47c31f6eef5dbf1af74c9a6ba5df12ed982798eaf0d764a5e7) (br 98 (k 7 12 0x151543375642d7acb91a6bab3ae41c298401853bc040df7f80883b13f875673c2f64ba29555833989477f7b24d9ca04ed29acdfe3910324b76143307322eab39e1a69de273348e499dc1e7cc70970f0a429d82e6dd64eff0119a533e2bdf9e1075910fcfbde3df814de697379cc6f753b8357) (br 154 (k 8 14 0x12fc9317f444a545c5fd116a4936f19f83497d127bf58af0ce4a50b81d1ec3392547c19eedee7f3589f3d86c16f0a79ec35bca87bbfba97705bc3f24675d82bb3c9850c0f3d25281ade0d49b97820f6c3a494f1ade31e486d3dfad2494f0d7209e343de3dff3c3098c462b231fb09ab5c47d2641b0e39921ac78422c998aecbf09c15b0c49a7b3c2634ad50028e0b5cab06bf39d06d75f8234f6babdc83ba7c9104430fbf9cc6706d74b81549a7c1255fe394f13de401f7239f457628c6dd0369e3221ad19a71644459576f8f) (k 10 17 0x2a860111084aa189e98480554e72a93d21121b3aaf5f734cd367219625c238e1e70efcba54d5bcaa262a764874c53d3c026a539186b420d0aed743f94233908119f257467e385e75be7999cb8678e26636447cd717f87c71bc3ee5244a2abf2fe4c30bfc7c3855ca4d52fc00dbc2f4f41c79ca261ec362e06c88b52408fe7906d729ed7578bf3daa904957f771cbf14e1ec77d618df769f2492322549261ff48b8942e923f9e15f933d074e7563b7c7a06b223c5e545927e18592bad106da41c481b0d6956f1ce244345e1c39eb5257e29d6a586254193e545c1a705258dd0e69e3b0d87ce0e53e41255967c57db4f15c57da3472e71385818c4b72515f6e78fb70d567c41f72b064c4a3b0d418b4e4331ec36da1293ced59939e3e2489f2bad6f248b97e1bce4947973d20ce90bd75be12961785e641af523e0b7fb857862f5a5496435ae7d33cc2a63893c1d4dd399f3bf7ea53c4f790ac24922a09f48a7d521c9113bb228ec24723209cab79d1d70321963dcb8a12de7f69894a89f2bc35a4c194186dd0eced1a5e31db56c1ac7edcf1f40c925b4be72fc5792ded30bcf7765c25a765c25b4e5f92a5b4f91253e2f7f172a889f770c35d6f2af3951a41382ba4df0934e5883f0b4cafe99e1ad35a4c920d724a8310b2618371ac28614a5e2d129ec2a345a3609e964e78fb2e8c0d5ee84b79a4baded84f74b3bf48ebca9a408e0d6c29f398b55fe73874d41aa383a8a1d7abb7c305726c52c576f8384d4e1cc6adeac4a1a8612ab8aedf7442704f0ec915c686a379e3e33c76f24c5556152b3b0ad3f4e2e434be72498e3553a50b8095ddd431f045861f72959cc053e0aa306e3d3c560215baaa5fe79ab79ec3141f842662ac2da773e98442eaa12bc70e8939e710ad861aa4e69cf8cfef4190aaf91e4c9d94917739102ff15d352e916f2a0aa2700f64ce0ebdc22a847dfc2ff0f8e31f9c6c2b5c80f81bb14f5f8ab9496fba0b905bcb6a94f41c78644c225fe1a69c45b0c329e0e562e250b9a44fe3c91fcf599d)))) (k 10 19 0x56c4560accffe947fc8eb8770a3f8ff3ac74f1f1b4724c17abd6133c525df48a7d297aa0cba42efe10a17772a93d255d67618ee910197fbb0a971e2574f036ae570a2b974c6bba6fe45942b823737f85194ba44adb518fe78548a65d634f58a978574a1952b6dd164646902654a254512ab8730c9de9ba2f850832a53b819068b77d3545736b490a5e165293107a6ab1b32a845546991572a2291552bd6197498c04a0e7f46ae0b89b182ec653dff268d5b18f0a7c7b288b9e1a6d17ecb6c6f743708bf84436087d8ddf72ad04b86c1ba3745d519fba06d3d8febc4547869969e851b8243285e369e7dc28de4e197eed8232f9383d9f56171fb20ab1972e2fb77aa4cb30ad0a36e8b71e59932ceec52daeacc566d09db8f4620ca642bf90a834584dca7ba383541b6e84a8385276611db8f572a0d06fd85559d90b856d95c516412abb6b8456cee8938ef6fec2f135d56ca17f995dc6541c3b2a5fbbc518efe7b8ab876e22c2705dd58cf0ddb9057ecf7759fdd5d625de259d1c7759874b6ca7977d84b996090abfeec0179e3805beca63964838b23891c59f2e8ed9bef337de672b226e6bc7bf295165e6df3fd13cdbe2f9651f97167eea9ca3f874cff1318d3c4a9aff1ecc8e90207ee27ebe146e2cc595ff0a37bb2cc67d9b68dc885903f1ecc03c8b1ecc3a4931f9d94278c242ac85f8e8edab8b35aea1c8b37608bf7920793f5f0aa78b4dd7f84ba3598b44653195fc6e6111d3c010f13c27cb17ca95f1c6b8f2fdcecab36c232cad33dfc018fe467319567cb9be6391f971df969b11967eea8724ac73685bbee16cc42d9ac99e2df6133ccf51d074b753c5f63c7bf918a25c341b75126d1d35c1c07fb8e2631ada3a6bb577231bfc9d3baedb0d518c8d2e1ed8c8c695154f6465135dd9ddb0dfc10d647113c4068a4286a2ea8854b98c8c6957394c0219758691cb2c6550744d151f516efcf1e701e8503eda5ca8976386b87047c70e9f67b0d7c6abfab86118bd664c32dd9770a16648adbba2cf9d2618652f0379d261914ad4f1a64dbba328bc45bb53c2bc915b667b6dd04e27093a372932d8cadb750cba224323b65b2984c67b6dd04ab8b32687f70908553cbd94232f18e16e8d318b60906b764e8c8b4f33e7694d588e782cabc286d8a36c323668b1f6f))) (br 123 (br 95 (br 93 (k 8 14 0x261929ee6e90d1f3ab2154620c8d982b0615a790f9e694f009e21b1d89b29a470d54f4ea69ec4fa331c4b4f06ee4e7920529f375d648339d5ecc11a7c472a1aeb1ce5459d7e4b6f341c4959238a4f847cf571b7239076636faeb245b0a2c9d45552cc8ee847e4b3228422cb2a384562a76e89d2a22871389af2a672cc2b348ee8444d7f92a861209114a87758489d3e6bcf08cb29f922d9186431a95c6e24911aeb36e5b22959a59a79245b230f9c25abbca30760ab29f8489235d61ac18bbae87ce6dcb34f1180ab29fc4e1a8dc358324a1f38b7345b87256748bf59f4f29edb8f62bbca324aca7d1653) (br 125 (k 8 12 0x384cf26146b8b8364b91c326699ee71ddb74f88afa4399c33e2bed3f87c99e42f392dbe6529c337be69e7e3ed3cfb0acfcff7810ef78b2d743f738349dcf4fa309f238892cff7ccf1fbe9f47e4f73f92741abf99eacfc051b5cfdcf9503340dde1192723fb7c13d8f25182a7c9bce02e7c63bb45c4b73de116c274e84619b7fb369f6c436b9e486446b907e230c6dcccb68b2dfb346b8fcb70da664596d6fd0537) (br 97 (k 8 14 0x3dc4da65d913f970cf174dd33bc1c13467e19a9e381c2439824857f0d444cc08e4730639850e519dc153e2760c320439a0f7c39804cc8a5ee8cf461a9cdd822970d73e1251dbe4e93b47113539f2e118a6e4466a7e0286e971f9ca0bcce147217aea3fdffe4d0d4be9e9416e197219fba516697bf3c0ad014834b80a7e08f223fe98c446fe640ffc1941cd13e3f37c0829982713334231f4f4a15eecec8115dffdf06a651805025dbb309239f6ca78c7fe7959998e40a2f4f8df6523128bd1f3a47f640cd58252779933f2cd34762e9cc9a67062cd34cc770a0e6646fff4b8b34796eec9c8b7369f6a765a63b276b56f876f246ff8b638dadd788d6adf29c2441bbdb72d933880c46444a6d2a2332660d4f611b309e35468b0ffeff656e7fd) (k 10 17 0x39d06e11ce032693c8367570afce27e4db04faf74d84aae27a0c9395d3f14a8836b9d1f820de5f3e7514ad1c0ebc1b33af2e3f6719c3f51f5a13a1d0922d7484d62b47fa739f64969097d13e83570bd3a4273c33f6709e67a7c5ae75724969fdb19fe5091249ee708e9f8a27fe823c9b09fcf418245a7929ed99ccfccfcaa313e53c054f88e54a789f23eb3cb89ffbe4835b2d917b5bad067848ba0c1210a4f8a4f92e531ff8a66ae108a76c674e908b88443340b060ceb52a0dcf0cff7e589f26a5cf5e4235427cb867460ebdee7729eb46c17fbfaf19dad09f88f170771b21e6c1c06c9685b8365dcb9fb90e17eb119470151dcdebcac50cf24f506ef14ed34bcf0c3b64a88588551617bfe59165668b3121c9383af04a0e84947210aa33320d0d172c1d797b25a311faf0bd9e9a87c80a353c88e4d85487cf5c4fb9435bf4167dee4679dad0615599c96e6b41fd033afced7242d5c8dfe19bce838653cc7e735c4f53e19ce6a7fd4f31c9e10ee1e70259a29cc1a531c2f12e390684e8c2ca2cb5dc53dc92e29e971f6e9fba12bf84b1ecf34e4e4d67eff689406e3b986259bce0d78851dfcfc4b692de2912ecfd050962dd2a4241b23cf23c695ed6bdbe0a6967bea1337b23bc0a8f4acf7dd3077891b8294ee753e68d3b9713c538dbc5a6af73861df4b0d6877a52780a33acba63cde70e4478e0a31cb3dfe6381cf4fc9b644250dd07f488213360fe9f9065bd7046da5027a51bcd0dcbfef687f33cd7f7b420d970df85afedcc8829805ed33fa1bb5a108fb6d9fef8c7b63bad9f8310de78156419593f0149fae4886842b88c8c3b63935e48df220157867fd2dde765)))) (br 93 (br 171 (k 9 17 0x1ba699f6ea60bac79f4f4d1b966cfb7531748a9eed06d279a3721db2eb1d4f76915279a3721dbf13681ef98c72652f3188c30dc839a0a2d8ee4e1fa68d85badd3d8e43239e0d935e5c1bef6b2c7127ba8646ced78b66386e6841d3c839b6bd53bb129036d0ca95ad8e173c67e688d990a9a37054383826197ec7e8b7633e65fb455fe2ceea1911167446637a8b764e769ae4b3e370a1fb185eca2ea1e31a6b1b77a54438e3e9e5d3190aedd98d7f8472d764e319f8d8d284b347dd23343d05371193a4793ed0cfab8fe14655963914850c8c906acf9c2ed1cbbbf14b309f1e8cadb298dbb190d97274ca135d65ccfb1faf5fe31dd432222ce9477d262359b1dd93906d6cf88718dc28af63a29b7637a17b2869ac549386f1c7d3cba45632115eedd9c2738c2c709acdd9975fe31ce9062afa4c3273764e4321124e55da42b16e9119f21d44a2d38c6e690cc634dc32810bf259f1b23097211b09a33f0471ecf2687f621d1c92ca37b21fd46ae4789d8fed492cf9c47d5b958b6eebc28dcc679d11fda3941c283f839a37272c9dc632867c6c8723f584fc9158a4ed855731273e88a78dcfc9924fb7a2ba5081e4f99f4b84bf9115ec1bf2e59994098cc7b3195648d5c57111669e119af4461b48d996c566c5ba09) (br 162 (k 10 19 0x1445674353293961ecee303f454a129fd9897da939e4ed86e65598f5245414c6d71e6b635cc511b2306c50f13f273d08aed665c59eb691648d5d84e133d16e4e2ba44627d655e74e139ed85b2367ac6bc790766562dd07e1fc9ee6087152dc9de674422ab67fa41b9f930acfe290acf0290acf9bfdce631b46a88a9d1669e4ea2cdba2edebc4614839a3742511d8d4cb5411a2a58f22d5b631ed80b54cfa78053b0d53d8f344b90c69b859acb1ed80b54cfa78edc62aef03d2cd12e1a6f5304b8e6834dc45ba876c77e7816ae270b2a7b1ed8efcf02d5097bfc833d8158f34551b02869bc44dd39e5272cc6c016523a6c9d435fe111cc76c72308f8f28874d88d67caae23195668f597287895f24341915ff144eae8450944671c299e8fa7894d207a58333e9f34c755e88f7a2fa5c854db33c4b339e79f8aaf442f8e788d8ca7cd1a53caa8f02acb2fddaf01b239627660da5ccf33c598fa79ebd742284a38e14cf8fc1d1320e4f340dd1aaf40f0d15659573e11caf028dbd3e81d868ccbf60d08e3f23cf57097679f84f2f9ec2bdeac9068ce7b38a611663649c1d466793aba424347e38523e9e110744cc7279a51aaf4a38346caa0e96c984e4e8cb5e57b2fd80a1f91e78b25d6385b35724e13cf6127b64f4647acace2c1c1ca0e690cdfe89d7a6543c61b86e9a7d8fd7ffaf3597faadeec3f1b3491420af273c0fc9a58f09f930ed85959d14328bd19f8fed16af9dd782314c718ceca227af55e86e9a1bb1c313e6b9bd54b8a79798e1b29ae3d94f9a31ca8af6d18a287a718d107c2b63d53c4554bff184a0dc1cd6dc8e194f46b0a27ea86a78914eded3d8e7b13ecf98ea86d8e8c0f31adc2a9e225b77b1d53fcf39c9d4b35c1f6cfc85cf8872c8683ba554321c5b646cdb088f4227451930c4e582a8cb2b3ba73967ad0884cfef3dcf78f338e1432979f52c36656dcbb4eb6e7b1f8f4655dbb76e3cf318a8b200c67c58e963e9e23ca90bce53d27198cc776d3c8aa30a07fa71e7f7d524acced03d8f273ced22951644f931e1289f85930c42b3e499fdf56d9f4d7119e87e318f9e8f18f1e5447a1abb4e3279661b064789594343f635bcfa7cd0c7a7d519534b2460a6e53) (br 180 (k 9 16 0xcec6ba516b422111ed33d1f4f3190cd014dc4277d1aa0d6b2ff1568a747e1d0fd3ab8974a356284fc9876c5d76d3c0539aa13e023fd2576b5131c940b16d9cf340537170933a878c9d59a6dd1da9236428dd3559ac8a110a8b1cc0c42a38747d50cbac1b32d110a8ccaae011f97f87eb889f511f8750f492739d198747ede2dba98427e571138fd3a5b865d572dc56f621db0b2b357bacb98c337486e622dd2cc7e87598d6c2a9284f5e606c3d5a37627caa973b5573c230ccf99f111c41d28eb28a764ef40e843e5d13809568a1fd88f7a07619f90c2a59a6adc9baae35c9778abb5346e1bbbd3525094f4dba13f25ce2b6c3d91d58bee228fed97487842f73a3f2a0ac5109f95f364215de105f3aae2e95eabc22763d54ac5613854ab6c49c175d9b55e76eb2e184e59c5ba3d2272ce28f4fd0eb085138f3a5279d0d609d3a84fc4b2a2691bb16e612de9940f439e26a1051cf34b9e31fd5a209) (br 168 (k 7 14 0x289333b18adebd090d16e8a24ccec642bbae215d2eb2e21ed0ca4d7444e879c43661463cf2e99742c312c7d3cbac734866e7b855cb6e6942263977d1aa55012a9f9544e8813e4935d28d58a0d5513f261db) (br 159 (k 8 15 0x6b218fc3a559395cba16eb97b71493887ec7e572e85bae5edc524e3cba143fb1f9756d5cba5cbdb8a37feb8855465ee9544ed86c82532f769e12e39a029bad90c9f679cf16a8bb3405375b5518e68dd6d54639a375b551af18e68dd6d5656e215d5b5510aeadaa8d7885756d57b5b885756d56ebeec9a375b550dd6d5656e61838c74f2ecd1baa8bb16d8dffaef09c2532eeda798e68dc42276ccf4345aa2e1b8ca276d5431d3e680a6e2113b61145ab2b70c74f9a3719516d94516a8dfe4d1b8844ed92745aad1d10ae8b8db5510ae8b889db5568e885745c6daadd790ca286f486ae599f96d5628dff7631cd1b8844ed945f673c5aa31cd1b87e8b6ca2fb39e2d568e8050c86ae2e81437a433f2daac510aeadc9bbbb5f687) (k 10 18 0x8f7697668dc876c519acf02d51db4f4d1bad80a2c2e6a84d934053724e26738ac5aa5543b6612ebb5346e5db60289f7354baed21db39e68dc2f27c4fc5ab6bcbaed4d014dc65b61793e738ac5aa4d12e6e32db0887f16ab474374d21db552ebb53405372edb5595b86e9a43b6aa1ba690edaadd786e9a43b6aad1dd2137af68700a6e43453d7d1aa28d543b73b083709a2d52adb0dd6d5426c3709a2d52adb0dd6d5426e761baf0dc8b5465b6598cbf6557a32ab96e2dd79346e27ea8cb6e0e6118e68dd6c268b54cf06997ec639aaaf4ae5b558b75e215b5510ad916add7cec209c5c0286437a435733cfcaab714260ea4e0d571eeb2eadc5838ba93b2ed64355a23b597161cd9265db986c8849b747261ce68d521dbd71cf34ba874f1b87e8a876c4fa2d510f190859a7dd21a2db22d5d7b4390c0287f6435733cfcaab71443a227c9b58caae5d5b8b072aa199e7e63bd21ab9756e286c8b8f2e4c1a1d49c1aae33deeb2aadc5116e6d64355a223329ac45e8fccf572eadc58388f13cf09a5432daad15622dcdac86ab446b7afb33d5cbab7160e23c4f3c950cc6b6ab455f89b116e6d6431f9331ad99fab446ff10ae90c4edc9b0d910f18ca85741a49d3e8b544226876eebc478973e9e639a3722a8a1db2185e1b4516adaf10f18ca85743f45aa2e226876f5e76100a1945e90d5caa7e5d5b8a5b5d09f8a8486517a43572a9f9756e28dfe511f96d7628275c7a3f2eab96e298c85764d9ac42ecd12edccd6217668976e7e26cba865db9c9bdf0d9288fcb6bb14a23f2daec568e90cf486ae3f2ec59365121fd90d5cb33f2eadc51bfc43fb099f9755cb71436676185bb)))))) (k 10 17 0x288309d2af63f06cae886677184b3a2503740fd5ccc1fd3d1663f4b651df4992c97a615cdc56742b9b93461a4c8ac288380bf91ba6912a583b5718abfa15c4e68fe8edeb8372bbecc25dae8d8bafe452e0ac9fd3f6509d1afe5e8e03761f80a3115a0aa5c229f25ba0dc1d31465125d312dd10730335e1fc89f27934c52ce8b48b0cc5793964ae6843b127f5e828333100a8e924a8bfeb8c4a7a2267e3b7bc6e09a2ea605e8ba984c269f1fb9a785e61e4c286e1a93e3f2a0a03e881e3f4584ccc39a2c66bd0729b2cda26549b8c13690534cd374bd535b18c7f6d40cfdd617cce33f3c432b619fa7e276dae8129e08bfafdaa53e944abae3f3b2abf4a96a3b5b79a321e49193fc62e7eed321203744ade12a27640ad0b66b4c6563f52bd0fdae2150716e84885e8eceebbe864fca84cae20e450afe0fcaf3a7d26d3629518642d99850f1c81422657c3983c4ebf88d898407b103e68d8c45b30a15fc8a54bc7822d38c697668efa4c9affb494723747d112ac669efaa01d72bf8fe46e8699b8c4c7fba366dd8c9faa970af7457b65aa0ed21fb48261215eb34dd783b7959c74aa6bb789cb62bc2c24a61595cec1dd3c4a83ef67d95c07e26935458acaa561c68b58b2ae66111b44e992577c2dd3b24248db0474cd309eee69998536e4252de76b6f1823df55fd94a38671be98df53e18dffc48f59394ceebcfa62722cb6ecc7a7e61d9a2d6b477ba4b2d7668e3b2b4efba040b7d3771dcbc47a24b727433703d3f732179e713df8cc39d984968720974399fd8501f89cc68b2d56894ccc60d9790bf6ebcd34b1ef8d167d3324e51e9e1b5be7341fc6655de0ccfe55df75f0a134f98dde1995f3aa198964749caf34337d7bb59aeaf8c2d308cd640f113f973dda70716817f22f43f51c22f4852b5506cafdc3a552b265d3bd8ee641cafdc564e4e16cbdbedd85107ba455c27573e8e8f7ba41ee74dc2835a6ea8c6026e84fb7070122fe8f3c2f9ec284e0c850157c27067e0157cba269b06970cc27061e2ec182e9102a9acaf885ef69a660fe44ac0ffcb6623d5d2201592eab0f4a03fb442ac8e6d6112bb700f9a365b590a67f0fcf4730799ab0fe1e5d39914a0b66ad9077dd323060caaeda6aa85d4a1e5511dd3991efcfb3))) (br 125 (br 95 (br 151 (k 9 17 0x227dcfe564e1699b2c48fac72f38d42cbd278126bc2f6716dcc31e5d67e7db587ffb4f9c24f384370186efe7eb307e56ecd360143f7da3658f083f967db17fe71f72c3ffa4d943b8285d45bbbef08b602fb1ff3acc862dbbfd94e7fec2b41dc564efb4f8ca17cb1b52d69fbf89f1dc05f64f0bcfdeef84f53cfa774f8fc2799cd2278ff58d7df4f8679abf3753ad1a75822cb77cbf567f770ad9e6a7c53a5b7cada5dc4fcd2784f8ded57e7e0ab31055b49a4ff2c27c7eafe9aeb4984286bd214628b2a7babea6dd744dde19d5cd4f8f45456d2efae3035ccff9fc9d4728535394fcaee1dcdd5f90fe971669fed3e791533fec0ed2ecffb83274ee9bce678caefacd42606fc3ca1a9159fcaee132be5ac1a9ecfe1ed67ee9ede27c548519f79e2857ff9ce71073fbecc13f843bcd782afdb37693affc896c4e6a1f96e7913d2dcbd0097713e2b2dfc1467a2c83760dd5fd279f) (k 10 15 0x1e911b4fc87338176de11b4369f96e209fce8bb3f6dc13cfc47864f3813fd5f5ef084fb9f8489c39f0bcb493ce1720eccffbc4fbe9279cfa4b4ff79ce25f78dd973f2cc0ae707fce379af3492c4515fd97cf8b3651b73e1f867f7c8a784f83f2cff79743fcff386513c7e22cb7cb03369bf087e6504fb0317af6739c265d3e0477b03179ff909f6062f22ce5a1ccf1f96e20acdcfbe0891dbe7451cccb345fdb6ee1979c6e19ecc6f4193fde19e4a0c1a09e364bbdc8e42df3c79bce16b385b3784dc89de37214b573ce7e111b93e4d7b49dca7fdb79e23fb31b5347726ad73cf6e18314fb2816ec427fd2ef50c62baf7829b0ff4df87c9070dc676296fe0ddddf55883621de43cb838caad188319fbd88977f1de09089c12ee73ddbeabf207323a30b8f78dd9fa9f94ecf115dc66626dfaa7ce13ccaccd04e1ebf453c0a9f3ff279cbf27c77cf49ef0669f12e05fa6f9f33e1f96e1fc9043cb1bd6c3b64c17738c3bd435a06c2834fb4bc1afc109ab7e78436c21c5693a8776496247db8cf7dcf98e419cc8d987dc3829069e6b93e870653c36f261e3df84c620a20c33d5b9eb23add925890d681113c17850cf7effc33f514ea39e91de423b7dcbd568da891cbd5699716dcc4fe85dbeab75f2755ac4fc29c3fa39eef9bc2ff17efaf6b433d6ef9bed86fcf497d0fc6314e07f56c8046f8a3f5a6916efcef919fa442af3e7083f04b7df7c83341564c53d1682decaefac966f23004feee5b736f51bc89c058a33e4cb24186a36dfa9ee7708de57b44e2c99759f50fe5940cef175c9631e0611d029ca875cd6cfcb7259889f6bea07797120b14629602c500a9f42b5f52dc26b322415138c4ce10f2d043fb308725a7c5d84f9e3b9bc279ee27f5d7b44e3b5de6b59a789e5dbdf3e2c8bb7bd368db74d4ff513e278379ca78968dd53ecf8620a4f3b04d3e028eee79f5e289f178c4eee5aeb67f2427cec27faf98bc27d132dbc3f67ecc8a4139d725a7c3950eb99ff3809d767709e8f83103cf087721f99e4443c1179d0dade1bfcc9388e67eb76275bdd7dc116e5667bb7a06170f60e24726f75272e199f7087b9e8312769c9da25bd11f9726620fb467fddcf51705666621fc13ffd49e04dbdcef2c17e95)) (k 10 16 0x7d3193e31ebd11b7e1faca0bf6a0ffb660c4f36249e09f27cebec18768aeab524981b0fe451932f9c05c3c3b23607e4269dc485c9e5197de27ca275924f1368c7e310459ebee490ec14a33589d514f2eaf3a39b2144a682add445d75163ebc3dfac90e507dd17e913463c45cf1efd5164be91205a32ca86f1172e88f7566bc9c626b8cfdd3e54c6dfdd3e49fcf4ca78fef111cee9fa92cee4b331dd2d160ed65b73de6f505ba7d258c50dba699844fefd4dbc1830832dc4f564df33dfaf388b3b81493a5cdfe937a1e74404f28f83b12251e7fc70f2e1c824f47c1c0c27bdb867ff03ecfcfe9ae06cec9e7d268f6f1f79454c389e53cb31fefd405379ca213dc86d4fa517d77e5c380a209de793cea3bfd2620ede3de8ef5f878f477ff88e7826e5ea41afed4835f84e087fdb317b189de88cfdb9dfeb2ab11e651bf3c67ab23edc4eb6fee62fe478c5959eb233c26f559bc0152ecf6d0139bc9bfbbc5d60976da22a0a9b7a9162b08739a9e0930871b508da5435c1561cc2bad15fc9827288dec98471adb454dbd932bd432d11162cce607d3c126aeec2161c898f1bdb7598747966db440dd95593fa41009657f1946fb310997c8bf17bf9bf970e5996a25c7b5f651946556bb7d166acb32d595ff81998b3584a37632c9d16da0975cd530dfb2f5eca092e616f0413885043545b79661b8b765564ddc6510e7d4239f843e96ecbe70e16e44eb384a9271c7816f8777b287f5f4bacdb475fa1fd94847f5d90e5b9c22ce0cb7e76324f793623296ccbbf8597f8a5b1fe2951dcb6de2db7bea229e99543adbf930da72e71c957796e05ca913df2588376792ee46a3fb286eef6061b9787f65b74659f83dab1e2a9c19cc72da964853bea779ee4cf72a633b8425482ef3a21133d78995114a645a0bbd4f5c822f0ec77a9913ff0518cd1d97b9d8c74ede3afd421537be242f4dc6261f4477fbec3faf964a9d94f2fc507617a798c2eb21e778b7152693c1faf25e94f1149988bb459458a0bbebb2842bbe31c0d048b77ef1ef0416f05dc1ddec4f780b74bb7b9df1882ebe265c4f0793d60ed6463ba6d623e22cc0b0af4ea0285dfe295cf03f20bb96e54fec560c0b7d7dfe2a6a397187802d3ffcff8db1d374be9)) (k 10 16 0x492541b6e5912ffc1b37c858e9e1ae77338d5924774a4425ffe2cbc210d9649e6315a1f2631aeacb28749e4d7d227c28de37ad07e77269dfa158d0fae276ecb713894b7426e067ae94887d333f0950ad914844febb85afa7e1789f5ffe2c425b638483f42c4193b27c2b327e63b6692b2286fd941efa1770c59ff98427fbe1d89f893ff8b08a10dab09093e3bc51f9cb8c676ff87eeb71333343abfaca318d84bff20e25df77c5832da0e667c831993b35174a6c9939e985108f6394c27e06d27a9bb857ef7ff370eee56d31a5229705042facb0a2ce2c56c597747217d0d285f717e49865fa2bb62ec532c2856eeb63a3bd5a569fffb8b1fc882844ba2297259a6fa96ae53f48278063bf734dddf55b2e30ac6c97158af6e771fc56f13a59ba258137ad1dd3bf4597970ecb2640312e2be5694b0f17b0ac3f949f8c4b132f77309c498c45bb26319996762d28e03763dc3c4efb99c7cb4f0056bee2c27872bfad7d4a03c67b79645ee78828421398c7a642b30a3495a120fee2ced12a0e9897a604ca2156445669c252cdb6c42fd08514e65fd2329f485881cccfdc5f939c64655f6d164ac438b18b45398b2be4528283314da62c588b0ac583b8a62c5c1f8469cf51316974c186296441c522c59509404ca838562cc5e9a5e432daa242864c3c1b536fd0848b85699ff07b6a557740567894840190667ee2c2fc64fc5564cf576c986402f6c900f56c599a2194898b03db55a52fb33943f2b1b07ebade2714223b1ff579f4ed5a8e1055a1e51773c5694310f3f1b0aed9886496140f2316cc631b07e370a107b317f92e0ee57f8a452e428479442cb29ff442c4fc03a2e87656e29e3f710b107eb50494f2998d8fd56ca0ed64308ed7c3f0abeedc338c3c7d3f0a8fccbac843a62519bbff8261e2ec4c3cce3a797649963fad7d2218d0a518d0d136e118a63659236f742bf287eb17a18453c19cd4f128b427f417ff8b8f))))))) (br 100 tree0 (br 97 (br 119 (br 128 (k 8 15 0x16d092a682b64250e906e234b6c7c65386d90887c96c9e75b886ed2b130e27ad3844a42e31964a6e989b8d68c7a684b8508942f44693481007ca3291c1f845ba61f065939180cfedcb03e425893c17f22db14a27508bbf1b7a45bea6334edc1c4a17a32ee61e63e2eccb126424d7d2792513638c6be9423b24d68c664311f999af34c4d4594c6265bcb458b7765b21d230fa4b6172786ecd935bac2611931f3104c7c5da513636c8475312788c849ad7214ed7f327b0e387cce17f2628a6bd946578ebcb2ed3a4244fb2b4329555c8a449e1196113168b769462fb222bbd36c356b8c3a517022977dca177) (k 10 18 0x3ec96b5e3deff68c5fbad817a3c584f220312c8ef954fc038da5e23ac4cce76f8c79b37d9b584e67973f6cd3c476398478b11df05c26c76a83b1f08ed5e44f17c581fb513c8998da1ddb47ca2ea4f36e479c586d1f22089ff18b56d1f317e77c02c58c222661537fc61fcdc11f6e5019fc763503f9b0f0a3dd80eaa4d5c0b9f78db47d999644638a0bab83d941f258371a0b8f72432372f1fa38329b2cec2db57f464d16ac42696d26e3e2e65ea98c6092c77371f884f0ec996a2783f32a9a69303732a9a69393d50658872766e01da668d89ac3da89e45eeb8199975b9787f467aaf0fb968c1b7a760e47cf4c8efc5283bdb58ed51133001fcc9cdc65d870d7bea9ce47b40fe1dde1dad0870eef02f87c76a8fe1f22793689e6dc9249637112f07b2f1dbc437553ec88d320dde84c7c1a2ee75c038071b66c5213ef156306918077ab09cc36f88ec938071b7bae3286a0388b01c99ec730075900e3601eabd02c6563cfda189306e4c1b5af33e4f1a7212278abd4c49bd73343ecf734fb3b003cd1b7a494d17a30dd4d81ddb590ec6f9bc3801d7f9945eb5b9183e621840e4c6d2e3ec8b4bbc3126117de31ca48f8df8a5ff8039996e08836d5462db44b6c4b33aa25b4ef9c929b8bbf8441133e21155462d25dbc5882114a972af88af8bb5e11e6c4554aa0175b78b7f3362211f119b2983a028c3313d9bc580c7c03807aa01e686e662cb17d4027186c6e2dc5e97a3ab7cce2730c803584cc279b41bffd9b26e44b170dc999b2daeda647198b11e6c7d29d9da1ec25d746117333718d646e1b9a4b05c7ccd8cddea884175b8bf39e61c2262918078c17b017f03a0203463e2332f903c2c8bffdee79a46667a277c3102353adc8c533281873cc9ae3188eb7d3be2efe25697a0d718f7027fd9433079a993fe6784d931b7b33e0998bf92e5c1733033a52e258757d3a5c096da32da5c7c6d4b5a25c4af4fff90c24b3d92f4e6407abcd207f94b8bc90b58c46af0955e97a700375c6754256a63d24ac5e81acb2a90b13249b1a9971f99a630dd5435ef6012971f12f8db43adc8ee8f87a45f78d28eeef31646b4bac5918f8af23329addf171cb1b53418d3f78b761c1f6d727fc1e753115f874ba789b50fb4b998970779ffc31aac7d40ff2eff93b85)) (br 128 (k 10 16 0x8561c6545960cbf45665bf97441ff3619f387067e66dd593cb72c15f95d9e5df0e7d03ba7f32b77278ad471ddfe5d1c58ae15bbe2c0ddb918fc5b2e26dff172ca8bb2d762885ba2e5865a3f425f3c25cdecb9bbb9f9e6ea151fbf9455832a2aeec5169b27e159951e1fa0d466457da7f314ecbb85fc1ff0ab77c58728af50160357761b9971fa682fe8667f3798dc2addde930cb9b6b8ac20febe9cadd5e8642b32f090be688332b3bdbe2c9e6dc7e56454b857e4feca5d944fb29a9bf27fc5cb0774e2b998e1538cf17e6087c5bf8192ddf716ac9657ea4d89ae03ddc7bf7cc3d0f561139b019f4ee6e00c1e079be1c7dc58cac580c1e417d5d3784f911be8cfaa37770cfcd99b53e2c6eee1b87f8bfbe62ad4de662c5fa8541be79f85a6ef5bc2d90827425bc592d90a363bb03c6e62c6e858ddc06f69b87e77c5fd564c5d754b86877faca5b5d9bc69c1ccf0d2ab4656232a8e373379eef14c4eea6b9afd6146f753717f4eeac5e944231a6e0786f50e6195ddf4ef3d58762b65cea568cbb2d06b1db83df341e9c7655c3ba7df08eaddf164f2e90bc42cc50dc030bca33d06731b4b884c40f377a3c75c5678ac87b282d9eddcb26620c8e20d0adbb964e78bd231066cf16be9de2ca8c3998772074e760ed975cdc198e4ecdcc4393b0eccf164f4bac2b3318413967625792d933510afe570f076ae564f0b25b8bcaa1fe20dc361badf2932da141de6d0a7b2d98a15fcdf1b7df0e86c851bedf2acdd0fea396f96589e2c95c33757f1f93aa1337cfc852e72dfcdf5746970d4354298426f21855cf1136913ca827b4db5ddf3eaeaaf296cba2e5678b954735966609e35cf1188b39eff11c03833984c5640d64155b968c09f6577e8ae5707017706aa723894899b27edcef162afd5d2ec2462f7c23373311ab27862febb96c2c2baa7e274abd47e551931558b77097aa7e15195b472c684f1b7797296e5d8877972b93b93066ae4ebcba513a439aeae4e9527bc84c2754852b469de5fa2562d5432c49d394c8ac2dd3160ddd4ec66d77974af26b93da56bd1f) (br 134 (k 8 13 0x41564c1deade93520d917361b8b43f551bf394157ac76bca5803f69db049e6c20e1de96af2968c824cdc2333768073366a5704ba2a3772da3e259301b2b9af46d2aa406de9b8da37db562b01c772b3b0fceede2580f1e6f588c13e52e9b4ba1bd34b87b2512f683bf76d479b2e852367ba6447f3c412626bd1eb15215db66cc46fad943dcf0d33c19bb6fd04e46eb08c7e660ddb5c8ba8c45f60823f7cd8bbf74b81959d3769ae78fe2c3d83f62e592d6af2da663cdcddfda1da37607e41f6d722e67e653d0dd8736b907d2c6b1f8d6da9eb92cda0e5eb1ffb5e692c6b17c3dfd5) (br 125 (br 150 (k 8 12 0x173c572ea21357622b4186ee75840ccdda2063b4e5dfdf6b09073dfaa74b086e2b73723e0e6e6395871d2107d1833e669f87715f91f5deadbf584b27e4de7e20677ac20c8bdccb62a5cfbd182bdfe23f9e1cab3368a5167abd63c75c0598f933dfffe7eca1071758fe7fd9e856f3f33c63938fe8e147d2e1d9de3ee70fe662e1c930bcd01c559ec584474ccc83b261705dde3f9e36e77124a619e1fc930b99be78312f0b8b) (k 10 17 0x3e835dc42bbe2dac8910bf60f215ae6668d732e58872359e3e22914e642edde90a8312e106e5278512f5bc3bc53bd5e3248970d722fac631a4b872a76bdd00a9fec4b855ef37abd62418ac3ba70ede990cc345f160cd246a14ef49cf1f2788be47bca0d069e9ff6bb2f935ccacfe5a207e67e865ce198bbbe2cfa8342813fbf8512dee73dcd71e13bf9163377c63167615e66f2278d17d624b170a0877b9da37b506e664f325d1b86f6ae469ee77dd10b6a2f9e3f8712e3b51601fbcbb7ba75e01cc5970d8c7bdcbd3dc8186fda2b76493eeb603998738bf69df9b03a018fcddc8ee039533163f584e662ca27b2ed44e6818de0398baf6803babd62c7e62e668d00e31634627b40c351e92e1e31751bda336c4cd988d33644b1ffb90fc39bb5d1a18bac4aebd072c55b3618b9eb8b399ac7e4b88d4e2f7e4ff8b0fa47444f995fb71d397bfc6ef4ce0c7f2b3780e3fe97316a234ff83c01e88d3da067892e25c3c6f0c5bd79566fb5e316ade4de7b1bda3b80b37daf02cdecd9ec687e191ba8bdffb90b324a3358b176ba5b99b76fd9f7ff07a5c18bdfaae26b63bb5d00efb4469cc7749788a761d27c5e87731ef0589e343be2c7e1dbd4b99df8f701c8b66c4580ecd9ed031ddf5ee2b1effc0e03ed78f61a83d59dfff4585a967fe0f7a1febda09ec3bbffe9d78ed4dff81c1f9b9ff9a8b0fde43e0fb16779b722c2ed00356073b535ff26ab4597e6de6912dbac24d72edea733dc04ef31eab770ef8b165efd1e81cef0875b15171f33cf03e41a69cbbcab83e4d62ac7f753f188fe7eca02c8ebb4726e1dfcc77562b459880e157bf59af75c98a28a4c1a2e1346ab623c7fe1dd45bde73c7785cef27e419c779c688ae57f217c840fc4a325bd2e7e198ff0a0fe89eeefe492830de70b92466dd4e61de499c18ef3fb9de558d0c3abf39e4f1616e4a5c3f6271df87493234170aa888d72f6e4e78fcb)) (k 9 17 0x7625d38f4e64b3b850f7a8f558d3186eee0dda6f4a9a477dfbd263d02be5c6377a4c15cd117a541bbdc5a900376e2cda1f9c959b83b8efdfe01db0e6e29e6eb8b1148f360d91ffd59d83f11ab425d8dc8a373f07b8a214b46ac9b787ba55a34adc582afb122610300c87157bad377a1369894279a43fbc430614415621629596e428caac3ede3d634e312e941b5b06e6c9823da1ed26145a08bf95fd6d1b4562b1ec36ff0a6bb73a1292db5779b164aed93461ee956897e82af79d69e334c8bd1beb56c772c91fd11305de927d832a4eb4c66ceced699aad08b7793eda52d96cd4b6345cf5e6dcef4719b928e5e2c7f3c379ee90d20c9b0a751b8b0378db93722e6c0a803377ab4372600f8a7bde830acde3cf0a73b466dc8e0c756fb9411b8bd637f4c24fbed2b2ff8743b1fce4cf29ff1b1735ec32174b8e46bca253b7a6b49df649c361deb197fafe7baba3119e27ba6118108d5cfe76da443932215fcec927232bb1c8edb51e6cf1336228c2af1394bda357b63bad8b6e5b48213797241391dd2f4c6d13b6fe699b7ef366f9eb11a493913ab724e4e6274c239cd9d8ee0617f37c32af3da5c6d253b9d8509d333237e7608ee0b62766c9d059ddb5c8dc58fdd))))) (br 95 (br 119 (br 121 (k 8 11 0x493d893bcef7a77d3ad07b8e58587ef1705cf463927bddcb8af0ebe5386a73199dea75a17cf0b57cd25f79171b048241cf20eb8ded764163d3ad10f496b7457de311bce1a71ee8bcd062341ab1cf15afc481bd79cf73dfa85ed7f4cf0d622e3133daefe679ce171bd56b9035672f0b975a4cef469a71c99cd73c69e71899de87b009411c5ca67e46877ad7f4b2b1e88ca85f274af99) (k 10 16 0xfb93506d72671f1a33c46947fbc0561c65349d431ba45f199da0415333a86ee1df6ff1efd8f43fae3bbbe9c2a53a242fde09c32179df30350e229f9bd491df269cef0ddff235e4d83e0feb855269fcc3bc9c3bc9ca72be6fe07c6efdb0c8aa89160bb0e5a1d8fcc4d44ab62adc51b902e8232345b4a1717e79124a630bde19ef6242b3d2dc4f15050ec345f5f5fa1a57335fb47d5e69218fc14679c770b77b83ee71115b4d1e1b3869350bf97159f8961a12480b9bfbe45bef5d9afef50ce0a1f1de7eb4856b93818476ce94d733ce064d59c174d42f7b5abd186e30d9cb651b983fb6ce34d708db2d8d697705c65350bde2d0bebdf965121b3be80fa587be7d4b3ed4e07e48a99824493dfafe00824e1008fdde931c0be3b5d5e0bd7daec7fb224851f0b84b8bd7dae64cc7d3ea18fb94d1bbe444b5787cd334966e21f3d17d70c8017a1fb50bb9411a076af19bd076d2337a2e19151f85ea194d0d01fb50b8d4281a2e85a26dc8a73b11d14e76e442c94d11d2d5cebabce73845568bb928541036d50ae47c820d721bcd17c716f0e5a85c683e94b50bc101f03ae64bd1dd0171f19ddec4cc25adfe0953998e21b8fd013306bf69fcc35025f4dc40bf8ef3f3bd9c777da2d6ac3301f5ec6dc69dc5ffdff404cfcc7d871332140b4e02fe44dc404e18b0e6e2b7ccc396875c83b796d92d5e4b7b98d124c7cf3318736b91bde05c68ca685616e9766e23f0ed9e1af56ebea259682a145f2d42992de796c5e17c399fde1eeb9e61425af99065c85e14cc85fbba1c8f87f965331cda961fa8b3ad0c4b4eece394d196d4bef0ef742ecf0ccc98ed79b871a61c5a347dc3828175dc3c29125b9faf7c0f913af625b5f7c96acfc1f07c1b23f5a06c8fe5c1c5d2e998f958116ae8a9ae6b0567dbea197ef6e20fdb0e45c0bac32f6cafd47547717fbdaca2626b77aa5566dd4728dac4dc7d36cd66992867cd9a9d979d60a0d7bc0170e61289deb1707eb6ef463533f496c38ecdf5dad669871deb83767134dcb8770a30effae2e539f647bebe37d7ccdd65)) (br 125 (br 67 (k 9 16 0x1dc1abba9c67d0e4608e3f2582c7e67e5880a32b1199f52c968e9e0e39d940d43994d0cb52ddc6bc625af8a5247f22592ddfc82cb2662c83523f9a7f333623a685a4d18342c2916d19af047a22ad63af35b28524c542d7216edefe1883f311cb3addb2d84dba69f6e60479a34528dc8a251ed6e04ad28b71cddf859c742e7b77dcdc49639c18d630a38511e78573d88e11d18d838238d25bcc1b3cfa86655d4b0be35e23f9cd8359e8b17c2c864ba2b5ddbca2231feb05d066512cd6b61bb65b09f417f93f288b9f9fa1d0fc665a2e25bcfd259fc18dc45b87e2eb408dbad28cb8631cbfe4decaee25d1c4b1adf0710fcc87c253ad0cb0a7971fbe94cbf87e463f98833f7d3d7c3f201baf58ef8b483678dbb14b67351bc0746be4cddc3308e43f2de21f921cbdf1a059be2aee19817775f3205b6e6e2391a32c3bb8282aef0a6dc2aef0774775a81bdacf0b8ef870097767f207fe48e65263cfb88edfdc432d11f9461cbbf7f1bde611c8c6fdf9617c084dbd4805267438fefc1ffd3b98eb652584c534d99e834d8634308f633cf653350e5c11e18d076c7688286a4b134b9eefc11debccaefafcab) (br 77 (k 9 15 0x25ad22cb9e4b4effabbc207e64bc97de778cdd6733c0a1b6d41b8ee6d8fade391f5caeaf990f7399ee7b6f63cd0e50adae8292df4fa37dbf7bfdc49a1ab386f1a37cd1b8b78deb6d9c0cfe330439bad173dcb6b6485b6feb904273d9970e1bcf60b66c6a686645e7f78a46fe10df6d68de0def6e22f7f0c6d6dc64e705b6c85734f62dc6dc1404f34b62dcca2c1f2d014eb342e6ace01bb8f5f72d1ee5aa56c058ddc5bc1f95d9db886f6c7cdc4a7eb91765a350a3222cb73c6d1b413aecb43f9737bc2b3f0b618fed833f77d0cb7ee37e709eb71ba4c6e2960f93ca665c327beddb646d2dc6e227990dadf34f64d192582a2c5da594d0c1f36f2cb43a17a9ab3849d72f92d762f491a64fb9e4b15ddcdef03484e9ada0fed96ccfd4dc6747c279b5b8fd229f44721cdc6746f52148243785e4e0bd3609c27b1e9fafbb91b46d961aa0eec1a834df7ba546d0a855bcaeece11fb6e6fba81f80f7c56edec2a3f1c463f09973876e3f838b74d8fc055fd1bef47e37b7dbd8df863f1c44d7bd30e6d33f0a1c1d6eb) (br 127 (k 8 13 0x15f93e823bd6261d0d6ef852bb6f034e0653198b89fd0ce0293f7d68ca2bf2c437dd8ea83bd5a20deb123edc63d1c5abd807cc371df79db6f1bd94703330df9e83458de5fefad17ef2ece019149ec7c86e2b7cc0cd5e8e61d6db057f3b6de2109e3757371df006278dcf6336de569d1ead2dfc84c57e4cdb7b28d78d721d3f990c04ad94eab15b28a75a29d6d1c5a9df2436390d3a4f7bbe2d5b8ab857450fcb791ddc57a9c23a3099809012c57602fd562b6504f00f95a41b3d5e2d08fe7bd80535c5fc99ef84cc4260bbdbb1c0c8e0d570cc377d6f53f1873b0ef6766f99e1c146209bbc90b733edc6f6d0cc5e0c13c2b75ef60a76793d5399df8eefa6275266fadcf59) (br 82 (k 9 17 0x19d0c4d587726dd7ad00a9a7b298642c6d91dcb7cd8b2394c949eccc0508e527ba71dcf2ece097337883ef2e533d82cc9488e090efc25ccef443b8ee9737cbb38339efcb944cfca64263cc1d3d94c63caa4436710d081344f75247563948d93272a910e89491dffc85b9e40559f33d85fc839fccc3ba7220fd8a0e31f30ed9efe0efccff9b65064a6fc7f6dc166bcdef28bb4bed7770eeaef2eff11cdc488a3731df0d47cca2eeb8d5b97e4def08bb8bf0b4d0d90ef7e6ba166f38dd78a457e43e39860d02845cee235e6b3ca2b8bb874862ea92636950a88bbc1b78831f9317e1ab884cfc3972ffc40b26cdcc627095b71bf3c7bc0279a010b1be6391b52fbc3a29c054271fd973f1887e74c38683b19ac82edc1cd47e72140217053b790e74f359cd721409b88b8ceef5) (br 72 (k 9 14 0x5f1472e811f0963e5ba9e0e0c9b645ba9ddd7e539ecadcb3e618edc4af981d3bfc6ff03be72cf32edaf3d03adb263b71a71c5fc883f02fbc6e5ba9c0b03a7f2c1a05008eefcb23bf1c14f952e3e9b94bd3df992c965b9b887c1f9d007adc5333d7e8357773d81d18cd7ae945b8bb858ee098ba0e59de77b3805dd89f8240e9debf0b0676227ec36ff18e83a7e590141af63a342cb73dc0d673b83a7e77afcee16090a1caf0f85c68977e5312fca7b5666c863f51d4b12e7324877048d5d0bfec204a9c3a388ad4e5392e7be57ff203be4f48567f7829d3df83b191a395d0509ea7bf0b29ca7bab3d467d397cdb9b8af8c3afce9b8ad5ec0529d64027bf31872dcc725cf64341d3f907cf1324182cb0071c3b8287c9e07d5c7f3f960dd45683f8743f2343c8d0fd7cc8e614a763e7f785b80541ab808dc5dfc9ec0179eb729d7c03273ca4f3a29c1507b77f09665870541ac80a177451f23bb945fef6ce2bc764f106ee872c2d72b6861fc123d9269c5f71bfdf) (k 10 16 0x1d96bd7385c33bbddcb877e70be1c6402f7c091edecdd70a8fe3dce94455de1462317a2a3cd3bbc185b5779a7014a78530802f94b147c934b8469c4d088594eb20a4f3b1063bea6fa589a5c3b4181736279cc13c145acd924e52b6e20a7bb7238ca02dc45be4df18f99d2580b7105323f9db9ec56a77f0bcdc4142d7c39897538f34e610f6a739c28a739729c737a3de7abefcc4ecd98fd4b46f37f819beb4039b37d88badedf18ab1af1bc57c0cb59b23cd173df19fa9f84f31d29a4e025780a611c816d42c67168c5b88abfedc2d7ab7d9cfc393b1841d935f6ae43a17efc3b5ab9f31cdd0b2596867df0e7d4fc63ae405308e6d42db66dfe06be686e161beee6efe0f9e5ddd9c370d782c724393447675715a901dbbabb7833fbcd05f5dc42d473ef560e61f17bbef82662cfd4fc511cee276cf99444cc49605f9df83172166f83a7fdf35e1ecd3f8ac1fdf07fa9fb383edc6ee6c872cb816339f8f87e18ee7cd742c98fe3ab39fb1b7f82437950dfd77115c0558b52b52f42d572da4e03be2d22ee1e931be192ca9becd9b8adad7737137d6aea545aefb72381dabb7802760082daf521855eef858b7be2b0ac9b61077a9f8de7bf50571f7c097f04e433dca96cde2defc9c0463efad4898728adf25b2ea2c676b9bd69e736477704c1399c7099fcbb844cdf9db81f2bf2097f0fe1856aafc83e13d6877ab7b619c7c5aee47188ef62ceb9845ce96bbf9df16c9ae649b2ce5a877a9f827b7016fc051b57cc84f0bedbe200bbf8e8ffe38e08eb68146db5ec7b572165b8ac2bf99fc2962290b21889fbce60591d5f903b1cc09260a73477b884796ae2bc5232be4bf96f0a65f0d711ede3c9c0418afab3d3f19e3e106f71d07d5f8e0f93c6f0fcb571deac0b0fd6bb81d93c03ef622b1f0b689e7c21adc471859e1f9df3d8d)))))) (br 121 (br 140 (k 9 17 0x2e8f455c87a37b9355d09916bba4e61dedee73512e08e9a9ecbabf474e3ee9cefcd85a972ebd5e25ad31a73bf3632907156991c8fa9a9d8baaf349ecdc5d5a5b7778b4aa313c34ab3d8ef3613d2c6f0babdf6ba5fe94b83da06173d0ce474dbce36e7391d3dd38af1698d3b3666fa9d9a9ce14a70774e6f0bdfbbc15f9a70f52e232b4185e9ce7a49d789777c28ef85308e5ce23989779ec21ad5fb78557f4e1300e97a7335cf10f9cf43dcd9a9c8a73dd3de1a5d58f39a5d45eee399b0b87b0e6ea562e3aa4fda5a433bd5e6c9f918e47a47217ea1cca3f9108156f40be90177633b157ce5ccce0485647058273b3f608ff6336238272188ff76bfb4048bfc47fb103789b02423fddaf721795e274bdce09c09009ef384bdce8c2a96f61025f647398dc45b2ca8cddf82e8944d95e4b8a2d730c2256c33be596cb09c85933d82a471ec7283891c85944ce2d725f05bc68642e1c8b9d4ca4fda3bc398d279b3711c8b9a50db8935a0b4546930b9d82f4b26a221abfb40d2619cd4f1d36bc1ce5abd6856ecbc7bce574ab78c469459a46ace2ff4eb1ee8d2c5439061162af8915e2bda516137244dd0b3eda6103769cc2bce7a41af356719c8c326ae4bc0b0bd68458f7bdd7) (k 10 17 0x33e90aa4b4efc7201d6bf3e8880b2eb24b22442b7582d7a6e418b88b964c49d6ef5f8da27b92a2deb1e85d2c989283ad7e550305cef393ec9d6769df1213cdae4a8efd64996368b8acf4dc9a13a31a4ce36650d34e331b34f9e8715d1cd2692b95b810aefd2dbc1e8b8f9a52caa31cbbc5a17bf7f1cb5afd66743d418ba588915821bfec9072f62477dfac516f0bdfedcd212fcf9b38ae8e2b2ff4811c9046b48ced220f9baf5adfb781f3cb3f438bf961fa39a4e75604350d73d06d7168f3577965cef4145a28d6f01f29947508ae8e1ee9027d8970d498233a4ad20dae2b8d29b791f6e3799ccf33e97794e11d61d2e37b90ce4df872673533f48e5066267bf9d34bbc495a25dbeff6efe19f4b586917cf05ccefd6426703381bcfdc6704fa47239e06779c82731d27739e843a64f98f85ffb8abf96a5f8be95a30fe21db90774e8314f7ebf24bf66cf73c5fa0f7b9c6b7924ceef02f9e738d0b8ad0bc9bf968e18cde7833cfd2720ef5fbc3d5f19df84be8e912fdbc67e933cd4cf19dfb3ce9a5ac1deb721e9a8075e787a677eb26270eddef0e1b8af1c68ed77bc38ef7875f3362b7a66d031cce8d8219f5c5a8234725f0679b1a81990a607d0f36579eb38de66d7cf758ac84e9defcf068e8c2731a33029ab158a6678e924cb98414cef36bf7e8c40c1bac325f0d724139065e999e23b5fbf0b2f0723e2649178317fa5ee0ed8730f261506025d5c0dc8f84c3e5f9c8bfd1b512411a41afd064893f7b5abcb96f0e58705b99f1386f873b850e5bc2f0649bf4274602a8c7c7f62091a40966ecd2578ae34f77f35d64f71546df3a0c71a837ae4bb37c15f8583b0ef1dc8de37c1191a1bdc8cefc0f8714e2248fdd85c4323abb6f83dbdd)) (br 123 (k 10 17 0x8c92ce34d2bb8308ef061bda33aec1aeeb4bb34f9c9860a9a94e8f3c02c69df1c463572338ce77c70d5cc314e8f3c02cee66438ce464e2b43bd099b7fc978df3f0586feb5923cf19ce447de5fd7e8053a454336e0b21d3be60be5fb880a548bac6c02c6b3c05f6eb9794d927861f90b20b231641643857473be666c0b1ad61b9ad0a3f223ebf41346db8b889b39dc3537d1b90895e19ac23da23939f6dbc4582ed21535670fa2b06da4a34c1bdb0623b72759e4deee34a2c3f1ab4b39beee0a03f322e1ffbb4864d59c2f9f8b52f785b92eb34c5bbb9796da45bdf29c21f4c8bb96fbc7bd362365cf2e6de9b32e441a3537d1ab8a73f916f9de8cfd9e1cb19c67e870ff9bfa0b8af07be35d5e75b85bddad4cc5ae38d4639cebabc351078fa48357bf857eb94e838eb3b718fa54e0abf9642aed933083c7a71ce9a2c722dc734ed35a097832de1c371ce45f05dc054112c512abc5e0d4379cb5c859137c04d715ed38e2bc8396b57fdb9a6028afd7175aac8342fa9c2571506a04376cc4ecd8ae35b66ddb8832dcb67b770af11629ddebac8af0d0ec36d835b42dbc41c49ae138b3c2c930e5cb96f0e940a49831def736e1c834189dc4d86dc384e2ce5b248389b7fe390920c64e069666d5f0e9c483398aff498d70bc13dd28c9790a18784c1c06ec41f5adf031bc6f1a835720fdcdc4afbe2ae477c4a48ef676187d6b64711d7723844cec5e1bcedc90d6cc773874a30fac94556c1489215145ddbff1cf727248519b1dcc1a1392441c937c16280a924c8261c1411d9c460f1c6bac833779b03885d6a471115c773b705b89ee120cadd80a11736c2c20f5b71966bdf0ce34df1852a096e0d5c217aa56f4d90bac858a56751dd) (k 9 14 0x3906a474e7b2542c82efc6dc2c69306fae721df643b9d35c05058d27342166b3b480b3bd625d4e539849d05af8fb4b84702d382ceefc6defce44d240b824e88b3393116e668d8669034bc2f0b52b784a8829502c5e227015105261def5f0e77984722dd6ef3b08dc88e08d86de840ec17a9dcd7d20597d345fb381656192b7437526a193af5bfc8612ce01320adf6c198d5dc37918d2a170d4b896c8e86fdd8bc51a6be233b9db2df8340d05677786dcaad8282eb6970dfde343cddedcdb9bd0319c5c08eede8eb64dfc30c3bb82834c86f028c8d1fd9b5f08c5ccefcbc0d1d893f52ff7e8e0a36f7e2d8563d397e46df014642e87c97e4325c5a6b0a0a95e6bae4e85f7e4e8bed78b4655e35be6cb134890a17460fe7a8e1419bfb500b345fa80559014009d933d85466dc02db432fc5d1e9bb0b2dbef8df3b7f2fd3a02edc850d45e6f55a02299828dc3bbfdf7f22ee029b7bb2ed18448cb669b0a79a7735c3ba6d648b7d68dbef918d405177f288d45142dfd7268b9de76c8037d9cc229787e65dd00b1b057e4ec29e4675a452c0b4b2302d2c69b7016de36fe68f7374b2f0fe4d374b2241cfedf46193b24c469a2fd6efd))))) (br 93 (br 123 (k 9 17 0xd76c98365b3569427d3711ba11cdb467d82a8e14d36ee80a66db46eb608e2dd20e985862e82831a38b7616a99b0dcf7dc4378b3a0dc9ded321b80b1b23dc44e8db6b902c6d28ee3ca6e28e0a10849ded32368de09309a2827b8ad85884187b736370e49db460a105b56d5882af2b9ff05c52249028fbf2b6e45657839b8622e9016e505b432ed6c399cd64dcad857720588d5e0b6e6ee88c0762722c6bf91731361c5e8198de43adf562d7a0605afbb7ec13426b8b9ff23ed8a6431d3d86f6b8719b76978ed2f77951bee23364ded5d730540693eeda28f91a8176c9b901388e31d261609955b460b5468730a04389dc82b39873cde2783b89ff20e6c47b47720ce9b80d9ccde1ae8d034990a21fcc696bdc5ebcd6438d8d21bb8ce86e85fa0ac2dd052880b6a0293c511bb8836eaba4eabd0be5e0500e2ba2dd4a2101cf47212c990f9d68c26fa8235a37fcbc68848f69747eff88b2ec977f89a4ffdd8a35fd27719ffbaf43dc5b8cdd5237c7e1d692bb3915a718e404bc9a9f40aef36e94ec42af5a385088fc1cddc389f784df5df4477e1f1d534829a0ef804a96b0f460d037b5077c3d87ab0fc89f60fc0f1413d66bba0ed2b946512eeb1b9b3bd46ab687e5701496285746119311776284d887e20fc9a1c515e93917366f92e4ead1f687bc9c46288cfc77f8869de8d5ea8cda319b46ae3fe3f26427fee80f8509516979b47164dbcf) (br 121 (k 9 15 0x6b370461cc1b5cd4f5e4ba6ad46937a1a919ee7dd124e1dbfa5c510f7b7e09a03427579f64d1bc9d2e1cdd785535030726ef17dcd0e8583bae6b55c2d5c5e23726a3de377103bed70e2635c827bd1f7ff4bc298713eff5d51588d0a560ec9eaa0b5c9b8ef564e11c377de556f498d28dc22ec9fecf42d93939b9047b247a4d77361df15dc135ac9de84feea8faefaa25a320623019357af3ca2727a51289466ffcbf5f651eea33a39b98f79d5cd1945e9eea3546837fb3d2b1b6aeb0f75c26bd56768c9da6783b88d047ad5e79304c7a44a313dc46952f3711dc98cddb06acd9ed58ac561d3dfb22d57c5f1ec3d9b33617a06dfffe1d76286daa5529e2984c644afc411dcadf56f73c55308b64d2f360e70e9714373ee6e9227887304bc5a2d7239831231c1efdc477a872bc78cd039067dcd298cf3d8e79b3b59b2870f4f6af16e3367b6323ef2fd6ff2f82ac684d03ac9f6d21b9842ba2cd1bac91736bfc572162b13842c94d59458832630965fc85cdd519b352155e3fa12968c299fd9b8a24bc5674db3ecf2f441afd93136242e3dd4749ab85306c11f737bfcd759d3b899e3b17d9e412fd7c03a087b37870bd9ec273d8530f79b03caf8234bf73f882387bd56ca1fcf1aa551fe14c2cd80fbf1ad764c2a0d643b8d7964fe4628836c7297fddadace904ea88bd05a366835c945a4a2ff7fb885fc2984853b194ef747074f43cbf17f3b057c4187b9bda14dc9ca47046ab4bc3) (br 115 (br 92 (k 10 17 0x1df78dcb645b6e1dabc5c4b681a4a5c1a8f6b0903103edefbf09947bc0e91d0dddf873be4990e64eae5fc4019deb89732d0e4f5c7d80d72e73ea3bfb42bc3a019ccdc07559e97e77fba3345a02c76102d4393268dc3a5fa68aa0636b9c2d3751ef0197f25c95330e92be54ccdc940cfa675b51ed2e626007059cfc427d50316cb673ea8480fdb3477f944f7da7680705a15f323ea31aedb28469a031de4903aa7b817440b3beb42e44d2619d1384efc627c6b7730b10899b878e3b990eb825e3b40ea22bbd84d38ccbe22d3731968165ace6dc89268bfb0e6ed1da6116fddd924fb40ddb4407be89e1d257efc15c2de26ccbe217afc16be027329b976fa05a102c579ab7edc8561e768ac49da5e03df78db7d63bf1a69b8c75ce375e5af2f8b5819b7895c41166d68749a4d1b111971d03f368185c1862108b77aa5fe7a6275bb98cb0c425a2d86b64c0dd0bb2c4ecad70b66a09da4e182bd5d273f87db1b72a6b1ffcb6e4d6d04d334366ebcb60d78e87b9beda656e7f0b17322e56e22c6bcb6bfe684daf183eee645aff0d7cd16c3de2536435e1639415b31937fbaf16f6e63a2df7fe2766c2cdba24268bc615ef145cd136571145068e05e4c476c3c448257a85d933ba8d50164d6904ee7b93c61e91c8d0fd9ad89ddfe41c747f3bf6865d257139be281855fb9a2d26b621c62dc24b5125b2f8216cd4114569345907584d556cb5c8ed6527546abb874f25719435eee07757ed05fc897392f34422fc3eda335d6d0f1c92181b26b46b04db28cb0c4ed93a26878cb641b9a88ee4c77d602fc48f4a16705) (k 9 15 0xf7f31eff636ea133906a1e1cce4eefc7d83e1e903b2395c9eb5a04d9cd5a40f169deb422d7f6944f65117a49ccf1179f64603cdff8a26bea760a01daf5ea8736c7bdb9d3d072770ea4e6ad217eb427d872b6472da1d65da317ebe3b3c43cd4981303cd3ec1efecec28f44f61a9cc3c038d57efcfb231a97e41d475879f635153c6dbeb3b05aa693139270fac3b7269349da7207ffcd054b5ee5ad7c2d1309d103b59cffd28726ad2079b73bd60a2d16aefec5ab6b975df885a4cf6102708ca83cf6fb7f5f15becfbe53d1fc351dad01c6e8dfc34b8d6017726511de7658be324e89b38d6b89ac99af1b21f6c03ddc26ce6a3b8efafa4f73beb425f9f09dca7a072fcffb94acbd81c3501fcbd12fc6a7d81cbf3fe0f038e201cac7fc0ff7ec24c42216315e476d58f7c6208277ba1fbd607a58d6ce20e8c3edab8599a20c296efcb60a1e2da54492e5b7d8de6fff4c3145de77ed06bf6e43d89705b9144f61f7e3949195f28ba8464d44ee5175d61e3b84d45c9d759d82877ef3ccd014e75ebd51f66a02d44f60c935b821a98f584efcbf3ecd5dc143c01ddfda7ba8b902776a3da737e1b8e7ed2ffc10ada3727d9a84dd423b704ed0bbf5f2f65)) (k 8 13 0xf42227a43d262bb4950ad0eb06fad94bc771303d6c1b4bc568a9508568c56778a7a4f360fcee84df5e78967a544b8a897a27e17bbc2e33cbed7c3f917e233defcf2783bb91acf6d0567b9fde17159edf93d754157a3ec1f8c56298cc6fb07a5d641565c2a0fbb2c85a2ba407f9018a017a366e22e786865571f9e85745cf0d5fecb8ca31c5cf0d0fc6557ab7bb33cd6f431e79cb83997e8b1f98a379b0a334da6b631968e6f3c416d209b854f34668d56394101e5f8a9705bf6a7414aef16e3cf223c8d0571b46685fd625c571b46fcf29ad6a214785b44fbf3eac3)))) (br 91 (br 119 (br 142 (k 8 14 0x1cf2465c4461b9739d9b75b99b739870e66cf6a629c9845aa66f8dcf34922f1ce5e93e231f19e803f8e91acdff8073360318953c767195e23939f0f8f042d31061466e5e067db54b99ff2f3937f132be09f93d31f9c5a2af94487d6bfb42a95fe558aab08b998653712d6161eaaf990478e6516cda3e47e8b4c446f223ea3f55c8b644ca1b863e55e7a2a6e2b71c11a08855582e235b8e07092447cbf6cb9a2475c7d32a6b996db37c54f77a5a6e2c24a2e68b54f1e6e305c13171f056dfe8704e3681d7317d9d88ffb7d9cdab6ae7854d09e9cd3ff3e83f54abe2e419f7c26f7188c3399b11be8d6d5cf03e8ce467a3298f1890265924b691e9acd85) (k 10 18 0x3e37c5fab7b61b0afc76bb3fcc31e8e018dad9133cb78ef1ea7b95a1f9c66321751cf8e44c72f99eaf73a31e52e2ff891efcb33c890a957ed4c146236b0e16635b371b8e2711d0abef68dc14c80a76f93abd9a7696cac10aca2b78e65104a8cad91fa0ca0f9ad96d18560ae71a6622eb6032f9ef51ce57f52b6fb282e2bdbeafce30ad1994b5df07cb636bcbb3645c066e2bfd457e6adcc68f10531c7c0d98ed7f34615fd91bc7ce300fb18deff89cf8e2f8cfa7578cf5fdf73a39615f9046af7e58ade4b65b3098714d5efd53caa89df379fa6faab9e58a38fdb2218ffc578afe7562dcb21b108fddf651a2b07c6cb4e7036be1a17c6fc4a747bf2c235611c3697bf54789e36bd47e716e8e3ea70c5f7cde9112e9c2fb10c3f77d94d59c2de3b73017951261c0563d4c35183600c4fb60db0bbeb42d85f21b7dc303b6b64c70d3d2780a36c14296e36b4fefae33dd6c33ef9b433efdbfaca750bc851700a2e23b7d568930a54c89c382fdaa2f9273c930a66d242e965eb04be3ff0d34a18a9d487e79b11adc737c79affc70ac8e0e895d0ebdf899f1463e79046a3114085ec6ef8bd98e1d12c5f3b5e336d7467ffc493aa90558d0b5190a1e3d1c7c928249413d8aa8de273248cad78b637468be61b92e8a2e661dee4a5ff9240f85e4a5410cf242e5b371e9c66d29e36bc7b29d26c8ce6233312529dee6ffc0bcc8336aafed2d06666a8d3185cb71fc8939e18c94a31c358c12242e33b18aad9a13cb2aa199132f45b1db6cbc5653e38be788423cd8adb4a0c26e37fb45558385197cb33d53212e2aac2a7b8f057c0e0c70d29d18f91b631de3ac894d1a159eeb8699b5f30e5b5b8e187b6320ad70a8cc70a6c3a18d009fcde56d19126a18d4b7ac63f390bbe8d97e81b5632efba82e49c62ac6217c76e615f96fa13cb9e68d3aaecf13286fdd635adb7d682fdb32ef8caacd33d132dadebf437150ded8fa3aa5106e36d48c1aff990aa242cffd8e2e0cc6957fe65e8ac2ec70c75b37ff4e6b9e3ff0c39bda86fe42ada3441425b478e3e0c750c6da92bcab66ca7c75f03b9)) (k 10 16 0x8fd10cb0ce317e63bd4355fefaf9ce35e3eb8e1aafffeca0d256848bc8ad19e52e6b86244d5ee303ef2468423d31dd0a5e58c4ee06b124bba10355ebf08fac96fdb06846bf7f2d9414f22d7d22028237e3fb3a5e585fddab313bd7f2d9618775f12c3e0aff835a98471bdf88ccafa5c353f9e7e867d4351f7a54c356b054dc717de43887c5bfc7b1f838570fa58d90fcbf823a5a30615f6506e323e361731c447323bb59b88f95635f7826ced6f5f8e85ad85aee633cd09b5a3ea36a85abdbb26fd1ce54d9d1cfb89b88f9cfa68c22dc45ba663b719d7a371e73cd7c30f93ddad1b942dc77a845f0f7df186d9d2169eb09c5ea4bb8fe0a687c9ff63bd0cafd7d8b29acc4771de2907ace5214d63e423f13d73873e22ff26a871e979effe1899089773132bf3d8c74cf8afb285fbf0cc73834b9ff05e3f53112225df0e2f060a9899ba3ce18f9757b371c62757a0cce7c5d49b479cea2e21054c784b42a2ee446513142657c23213263a424b9151b91f1b54c65b1f06d5ed6ad86fe351d97a625efbcca396d38638123bcc7ccd83ebfccdb1f2e50d6be54b63e8d08452332515b4e31c5c7c1191ddedb52cefc75f35a89158f9aa553be24555f24aad3991df55254433d5771734cd3bf18c9c6ca1ec730633ab222949d08aac48cf2863d918d5f24eb4cea65197d847bbb8a9276232eb5ee24ef06bdf13ca3bcdc77b9e047539e8afccdc70cde1cc230e615f1b8c9b18b71eb73940437f3bbff8bf04f279d38948b1f7e7bd9cffe6944b4308b8f3a77386117332fdfa5c4a0c29778df830a54d2bc731ddec612d58e6eb817bf18e7aede70dd445d8e682ffb1a8e73d9ea4f9a5ffb283e5117491518737116e2b41b9163bd0dc55b9b8b857e3ce368ce6ea23e39c555afb93bfc5f41ed05cc37e2d18fe230f39442ec7e45a96af3ff6f9bbd9a344a2a2b63f79de13cf3c7797b1205f173666c23e74e09e55ead3c9e96928f7bd445a96545c6d154f7cf79e6f3447c371a56a8cd69e3cf8607)) (br 89 (br 119 (k 10 16 0x4b839fc6e3ce7afa31c06ef1f531c8b3921f7bdf39c3b8a0f7be31fecdc43fabd08bfabcb60894ab43fa437ddd461be02f5480b6c494119e71bff602f6e9b8bdce70080eec86738790fec92059c01b9cc7024330f35ee63f68bc7a425117070e06bddecafa9a09782e634a05eed4cfb06495477b6fa0a2abb907eb9d62bb59da3bd55f15c253245ade86e323698a54131d1449c96480c2f7b37181c03def50bbc7d7ec7f7516fa8a456876feb91b8f517d5f7a3154f3c663ebee6782e965955dccf449b466d5db15d5fbac6319cf03bc767bd35e4a5038b226abf5c4d856796c143f493c7397869f03ea848b8ed076daabef2d9bafc482b5f63f7e305f8e14d7c5f3caac61773857c49b46e2b5c61dc3c99d96a6dc9bdd7006f208b5789e60603c609ef45c31fb789873fe476e9a63ff75b4c74afdbb388bba5d561e7c71136bc622e0dc5e030b9f625e9e5de67e7ed9a6e237eea8d53138c26e2ae315e2e0bcdc2f9af40795e474ff85300c3db79f5c3763a317a074a2ce63547dab6e2317a5cddf57a854ed4dc299877d7c26f9117cf2c2ff93716ee6ef21203b3978eeef3edcd358f699318e7c69734c64c9d43b643fa4d31a59331a8fd459ee44fdd6513b6d9dacdfd06ecd9da6d577051880edf173fab6acb6f719baaee516b03d3663a0297d199b3b04de9beebcf34a6738d0e66c6e3439d82f73c38bab670d56222558c5efdef16a27b712fc48f403bef68b814fbcf0dc86e3d4ad7c57e407befa9598e98e19b8c712632f9a44dbfde8f24cfa0a5d8671895d6b09b21a26dff8f360badbe8fabb2f18f7977138ee60ee038b9f49f90671c44e240709fd7a178d6864362ae257fb608d) (k 10 15 0xbaaad24c52226ff91553488525fe55883e74934d2feaec40dd7dc80f5704c79e7385cbf275759122f1eaa8b9da136fafdf9ce40ddac79a06ef4afc8c75aab5f09b36aee4d23f9dabff211791cb8451382deab830c63d60eef62477324e9a64e36269ba0eeacf5884c722faea8fe2b463d8920afc945c51bf252625c70c9e1e95d8866de930ffa6a97ac437d65e09bd09ebaa269b9485e895f2d5767fd2f390479d28b3718a216ef254118de954a6c8671b0ded3df3349c3d72eb592504059dbfee4ffb189cd03803cd7385c89494dc7a49a1ba11b742b6ce2dc494742ee16794df758a75fb2249c5cfa6e84367b603df6778cf73ba1d60a1df592426e4ba6428f93227340f54329a2fdf834cd7b1211b4cd171897e072624c14dc70c3be9147b65f3eceefc31df3ec8fa85ad1ca3270ef47b61fa6e8eb097b98d88372fc577d60a4f0a52ed78acf600fe4984c07208c89a17a058a1cf646eabe0bf6efc769997ce19173d25ccbe217aacd69d13eb071801e32f8a2644c0e799633b19f7ce1bbec074c89d1f27a02dc80705995f5600c35c9b93b3d78ed35e8c6657fad51040e70af856e457379c5fd517f5487dc42c4a22fb94d1e4f55c1039300e01e03006efce919bf263bd57071c315c739b7fccd87ae7fec4e72fcb39ca9b1ce505e8968d8d7fa870c11c307ce3106248265eb9f4dd0ef2c4231f9b13ec09979b319ee424c7ef2b7a98f726233933db127f731c7e645635d55b522cbea2fe75094317fe60e81e576717b772a9081f6e56e1610f98aece15d9e688555dc51c3f18d78557742b6470615f51c673b46ac464ebc8c44e9cd43c61180de21de691d1ed98d0ce79a5aa3ba7d9757651966b77a3a1d20a3771)) (k 10 20 0x209a98c83cf74029983e6b541beaf6374923200e76e4bb36a98c31df18bfdd057a0ab90a914ffde64493bafdfa697303a7ff7c666dda0ff548cf7dc8a7a460733385e57ced63cd1c232bf7e15bd0c55a1822257c0b3b543887c957846a3e2f8a78443e4c85fabcee4bc31fa5f0ef0b1dff4bdca6f3934d70bd5c1c617d04ed2ff65585e5f76a0fb8f5cfae18fd7264ff159ce798db2fb56bee42b5fbf3ecb456be3fe3830c197025070387c634d848ffb933eb14bf2f9e87d5c3fce70fffd88d7326dc37048e79d6dcefa61bfdb90c6074333bf0ee3e3fe0bfdd169dc0acd79a802660156ebee4dd7097930e5914c5e645ea79a5ba86ae7f128e2f45e556432094dcaff8c57311535aad4b114cdddfee828d0f6a8ee9631338cdd050eeef17029fe00a76f43b014cd2e028d076f41fc14cd2e0f83733051a89d4383b7a1d87f05334b9ff2aab07d8c0a66340d86050bdbcd5c9716a974ffe870667a0aaa233fc3f9995558d53678418dd07fba66970517ebe2fbd63d52e919fe2adf8767fc6417a313fba9555828ddb93c2175c602b9c63a6dd0df0157cd52f452ebe27f80a2e82bd21833a39751ba82a5c9e293a807dcaf198ed81b23967900fb9e5587f97e8ede305319498c08bf52ac536cbc3c5f60b2c5f5216cd08dbd95aee0e38600889a9e3ea02b9c88bd80a84ef36cdf2791123862d7a9ff0f806ed1dbba340f61efb7366d10c572abe6e1ec326e410c9a1d0ccd95c4b17b9e073639e971fc1b6680ca98fe38c637e20ff9563fb1b7bae314d18f710f83f1462f67407d19da025f8932bf414dd3208dc3e0ff91b8a35f424d20a6e39d43f9b00bcba1c1eac98176de0c6e2671398cc134642bf7e0da8c37892c2368dd9c4cc66fc83e475c376f98af9939c7a54c6682a44c7534dbb88af1782f1e0dd0c57c6ff885ba63ffe200e3ddc6031698f75e806fddbe73c63df99a768dd34c6261f371274dd35bdda8631b235f7906dedd857e38be445c4eaf8df52011b7af2ae0c30ae0215225704227af334ed152dbcab327f822c7df0e63666e8e769b4298bafc3fc5a8d8cdd7c1160588dde8da1fec4866fe4577910e4e6e0abc4bcafc707cea8a542b0c8bfe78d03e9))))))))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000040000000000000000000000000000, 0x3fba8000000000000000000000000) :=
 tree1
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000040000000000000000000000000000 x.val → x.val = 114 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x3fba8000000000000000000000000 x.val → x.val = 101 ∨ x.val = 107 ∨ x.val = 103 ∨ x.val = 105 ∨ x.val = 99 ∨ x.val = 104 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true → (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) → r (Fin.ofNat 217 101) = false → r (Fin.ofNat 217 107) = false → r (Fin.ofNat 217 103) = false → r (Fin.ofNat 217 105) = false → r (Fin.ofNat 217 99) = false → r (Fin.ofNat 217 104) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h114 hmid h101 h107 h103 h105 h99 h104 h3 h15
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
  apply closed c hn
  · intro x hx hbx
    rcases redBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h
    · change x = 114 at h
      subst x
      exact h114
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h
    · change x = 101 at h
      subst x
      exact h101
    · change x = 107 at h
      subst x
      exact h107
    · change x = 103 at h
      subst x
      exact h103
    · change x = 105 at h
      subst x
      exact h105
    · change x = 99 at h
      subst x
      exact h99
    · change x = 104 at h
      subst x
      exact h104
    · change x = 108 at h
      subst x
      exact h108
    · change x = 109 at h
      subst x
      exact hmid 109 (by decide) (by decide)
    · change x = 110 at h
      subst x
      exact hmid 110 (by decide) (by decide)
    · change x = 111 at h
      subst x
      exact hmid 111 (by decide) (by decide)
    · change x = 112 at h
      subst x
      exact hmid 112 (by decide) (by decide)
    · change x = 113 at h
      subst x
      exact hmid 113 (by decide) (by decide)

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := OMA.GreenFiniteCertificate.solved
