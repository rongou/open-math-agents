import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1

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
  let p0 := Nat.land x (tiles g 0x50400000000000041ad900000000000000000000)
  let p1 := Nat.land x (tiles g 0x282011181001000002212082020000000000000000)
  let p2 := Nat.land x (tiles g 0x11183a6c1040c400af144026d000000000000000000)
  let p3 := Nat.land x (tiles g 0x29ffffe460c0826e0f2800008000410fdffaa820000000000)
  Nat.land x (preferPool g M p0 (preferPool g M p1 (preferPool g M p2 (preferPool g M p3 x))))
private def tightBands (f : Nat → Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | n+1 =>
    let z := tightBands f n
    let x := f (n+1)
    (z.1 ||| x, z.2.1 ||| (z.1 &&& x), z.2.2 ||| (z.2.1 &&& x))
private def preferredTight (g M u b : Nat) : Nat :=
  let z := tightBands (fun d => two15At M u b d) 15
  Nat.land u (preferPool g M (rankedPool g M z.2.2)
    (preferPool g M (rankedPool g M z.2.1) (rankedPool g M z.1)))
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := preferredTight g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M (rankedPool g M u)
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := preferredTight g M u s.2
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (bit_and.mp hk).1
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := preferredTight g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M (rankedPool g M u)
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := Nat.and_le_left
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
  let base := (0x78207a00798069e068b0684065b0786083b06760653068806580793065d065a0741074e06614142074d07a14721064f0766083c07a50699068c0691065006a3089a0695078907a406540657065c067c074b06640690065e079f06650678069c077b065906670651079b064906690697074706550656069657440660076b068f07920748079d069e068b0684065b4044078a0676065306880658077d065d065a076345a306610745596141a60744064f088d0743074a0699068c0691065006a307620695084c077e06540657065c067c077906640690065e078706650678069c07940659066706515941064906690697077a065506560696078e06604624068f078207a00798069e068b0684065b0786618806760653068806580793065d065a0741074e06610840074d07a108af064f076608a807a50699068c0691065006a371890695078907a406540657065c067c074b06640690065e079f06650678069c077b065906670651079b064906690697074706550656069608460660076b068f07920748079d069e068b0684065b4002078a0676065306880658077d065d065a076308a906610745083f41810744064f59870743074a0699068c0691065006a3076206954748077e06540657065c067c077906640690065e078706650678069c07940659066706515844064906690697077a065506560696078e06600837068f >>> (16*(word &&& 255))) &&& 65535
  if base < 16384 then base else
    let tag := base-16384
    let j := (tag >>> 4) + ((word >>> 8) &&& ((1 <<< (tag &&& 15))-1))
    (0xbb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab117f09ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab110a09ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab111209ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab10d709ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab111609ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab110309ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab110b09ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0e2809ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab0ec509ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0bb209ab0b8509ab10d709ab0b7709ab0bb209ab0b8509ab0cbc09ab0b7709ab0ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a210cc09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20fcf09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20fd109a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20f1c09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a2101409a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20fcf09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20fd109a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20dcb09a20ab309a20b8109a20ab309a20c1d09a20ab309a20b8109a20ab309a20f1c09a20ab309a20b8109a20b2909520b2309520ec609520b2d09520b2909520b2309520e1809520b2d09520b2909520b2309520d2009520b2d09520b2909520b2309520d8309520b2d09520b2909520b2309520e1b09520b2d09520b2909520b2309520f0d09520b2d09520b2909520b2309520d2009520b2d09520b2909520b2309520d8309520b2d09520b2909520b2309520ec609520b2d09520b2909520b2309520e1809520b2d09520b2909520b2309520d2009520b2d09520b2909520b2309520d8309520b2d09520b2909520b2309520e1b09520b2d09520b2909520b2309520f1a09520b2d09520b2909520b2309520d2009520b2d09520b2909520b2309520d8309520b2d0952094209aa093d09a609390b3609390a3209390cc709390a3209390b3609390a3209390cbd09390a32093e0a2e093e0cc3093e0a2e093e0c21093e0a2e093e0cc0093e0a2e093e0cbe09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380ecd09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e0f09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e2409380ab909380bb409380ab909380c2609380ab909380bb409380ab909380f1509380ab909380bb409380ab909380c2609380ab909380bb409380ab909380ecd09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e0f09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e2409380ab909380bb409380ab909380c2609380ab909380bb409380ab9093810d409380ab909380bb409380ab909380c2609380ab909380bb409380ab909380ecd09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e0f09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e2409380ab909380bb409380ab909380c2609380ab909380bb409380ab909380f1509380ab909380bb409380ab909380c2609380ab909380bb409380ab909380ecd09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e0f09380ab909380bb409380ab909380c2609380ab909380bb409380ab909380e2409380ab909380bb409380ab909380c2609380ab909380bb409380ab9093810ce093509330b1f09ad0a3009ad0cc209ad0a3009ad0b1f09ad0a3009ad0c2509ad0a3009ad0bb80ab70abf0a2b0b340ab70abf0a2b0a2f09ae0b2a09ae0a2f09ae0eca09ae0a2f09ae0b2a09ae0a2f09ae0dd309ae0a2f09ae0b2a09ae0a2f09ae0ec409ae0a2f09ae0b2a09ae0a2f09ae0d1709ae0a2f09ae0b2a09ae0a2f09ae0ec909ae0a2f09ae0b2a09ae0a2f09ae0dd309ae0a2f09ae0b2a09ae0a2f09ae0e2209ae0a2f09ae0b2a09ae0a2f09ae0d1709ae093109b50a27093a0aac093a0cbb09b10bba09b10b2c09b10b1909b10c1e09b10bba09b10b2c09b10b1909b109b00ab609b00ac1 >>> (16*j)) &&& 65535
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
    (hk : rejectMany 218 g 5 h code [4, 4, 4, 20] s = true := by decide +kernel) : ClosedState 218 s :=
  rejectMany_sound (by decide) hk

end OMA.GreenFiniteCertificate

namespace OMA.GreenFiniteCertificate
set_option maxHeartbeats 0 in
private theorem tree0 : ClosedState 218 (0x2000000000000000000000800200400000000000000000000000000,0x2801ff100000000000000000000000000) :=
 (br 119 (br 136 (k 9 13 0x2b0523134f1ff0d59119e2af580786f1c23ecef2bee19ab06b9850244ecd6456130a2b6efe394295eb3ec6e3fe5b960ec7f05dc999de2d0ab3138426a08bb4e6f911ffbe27d51344d6b261746f2db9f1aaacfe09c22b3544db1cc2cc11aac16e5abee1de4b87384e1de3fd8139d6efe77851139d7f2dbd46233715e359abd7e44641139de1eca827044e341a27e7ac5a4f94fe49c5a81883be21eeadd51bad68dedb1764704ac27b8f814b4052dcb126a8a49bbe13775aa098236d814568f588c34778b5f622059deff960cc6eae11af02d699e589c357e173bafe3e8ddb9e68e5b953161ab9f5854fec1ef7b9179c522540ec3e8f23c44f7c9aefb4784e75fd4cd50ebafe751e2db80b1eca903bd72dc8fd07090c0cfaa61f09a4dba9fb04a7c7aacfd20932239a69cfb868dce1cfbcd5396ff0c260bff208d0fbf7c384c83fe352b84f3f704cadb13e4e674f931b82df7ff5854e5099f0a9aa8f370b36f) (br 140 (k 8 13 0x3912e1056b4e7b9dc1cb705ffd63d8fd7d9c8726e1cee99e39d70c1cff5ec94e738399e6b35db464e3f50c87ba77ce72b47c7282b2e2ffc2a124a2508ba32a2c8b78556cdd12e72212e72debee25099577398a99857bb0ce79ffc584b9c4425ce3e1e4e4af38ad9fbbfeb457a50973b5f72d99dba94cedd6bff46486e11476c6725cf70cef788386f86ce53ab1596c12a62b0d9fc413d9e5f08a5eda31629d5adabf) (br 144 (br 134 (k 7 11 0x25c155c69c76756d867cc6f6cfce7243b2ddac0d0a6e7e5c9b99ecf3c11cd6df4b61273ff0d827313271f13e3ffd6b12e40e7c7293d609950d6b353fb6355af99fb0738390cce0b677253a4b509abf) (br 126 (k 7 11 0x1c2ae5b245a3e431fb583f31a928692799ac26a202cbf3920dd573ffdff0e70c371a7ffa0f044fea9e8cc72f93f5a3ee192cd6cc137d2d3fff3fc20aae7eb41ed8745c83e184c75ccfff42aeb9e7249f1527c2f80cab4c4b1ddf13b644249be1ee81e134b9c6a86cb28c9d65b5871681d29ff7) (k 9 14 0x3f1a13ef24edb71046b9807863d26676c7c2dcbc305f2ab6dccc9910b72f0c1fe58dee0ea50d07d593f6b49e66b027747b726e87c304f10e2507eef91f4b449fdb0a83f160ae5493473a52f83f6587f5f27990c2c17ba733fb6440f9bf7493ac0fce3e9b969ff71aad82af0edef8863f12cf797d024fd682d12abae5e45d5fa33afd44fd4a06b9fe855ac6bf7edb7703498ccdc94d4e803f35b95827e116b2e7f429ca9eb77f25cb91afc97fd40c5cb71aadd5b73e06b987ed513fa73d612839680ecf7a1fb5a7f56d8f8b98616351ba53f33c2d9b784a9a3afd5e54d47b222eb52f312ed46d7e4d4435cb0b8b597e704675f02ca99e8a509db218a8b52971e64485c6b44165bdd1fa5ef245a6602d67afe19389dc3d9a7b7f67f122d3f85f6ba01edfbe18b7ef160b677253973246fcfeab5abfff))) (br 148 (k 9 14 0x2afd9d6e78fa25c32e7f4437ead66246e14f0e86293f6f39e786e357d6f0ef2db7bd1cf586f526ffab64ecc21eaee5b6493fade7ad068fd6b1ae6b64eabf14b3dfc2ff9fe7726431f8facccfde081fa08dfd094ab99fa7ffe129f930710d9ff4376e618fed83f79fd49a790c7e790e8997e939fbad391a8fed7cc95ca39d872be1725925b77123d90ddc496c964ef845de5fccf06e7ee355f67f86de49775d8bb7d9fe1895ccd4fdbdf45b86d65d9d1bd2efc11ec441feb35ee33cef1af3fb845bedbd13b70e1e73fb1ccabf99c533f953a3fa53b8e7bafe9604db2484f712775fcfd682c39fb5077f5eca8fe14fe9fce8d0fc2ebf8575f32083a9a54f3ac26950bfd6f6d93a30e7fe2627cf09dbc120aadc31bc6be840d6c4b3c9d999cb70483be0e8d73135aed9385f1) (k 9 13 0x15e97b9f82807860781f384fb7073f391e84835dbf2f49ce65b73b91732758b4dd2504fdfc1d4a41092dbd86412dbd0939a5312b7f22c7a41922dbd9127ede7e849ccfa262d092552b73f7f02fc817fa3e9e45db3f1bbfb7910df812a7fa7f04df84c90d445fc127a1673cb05e7b96fee0b46ec30b0ea9dcf712792196cfe089213722dbeafd197679d6298ec96df5b9f8176dbd1cda64e1d510d7382de13b52de44739214c1116fee152fad8a7beaae095d96dbe0d5f96dcc13a99bf91fe7c0d513a3faecdf9c101f3ebb2267849fe53dbf939c9ee7f8e7fe4706afc28ef6e23bd5fe783b57e24676ef0e530521e78476864be63b57e6e9f89ff3b8dc7434fceea7d5fa35a20eca2778b47e27b8b4cf37e627764116c4cf938c29551f446e7d5182735b137a39b4d049dbc77417d139de8f882ebd1ce4c128dd889cb3fb))))) (br 133 (br 151 (k 8 13 0x2d32c092faf830271d1b48b024fb39fb272817309a5fc99d1fe3ed246a4206252e172256879fe6ffb2e43a63665cb2c6acd93b638e7ae32d571de45cfc7bee5f622f1c5a3ee03d6833ce246adf1c3a059353a47723a596e5cfd1efc6673196fe7618ed7eab8c6ffd7ed42609b345c7d1317720b1967f7d3f081a59042d06b231817133acc4814dc1ff3098ef5cb2cab3523afcfccc6367721f8c772cc481d6772b4fb169f8e933907d13b68192c5784caebe775b6a2d185a149d26fe33b7a559ae5f351d0fc3a5f0eb55a1d11b52fcc38178cc0767423cc3a93c3b85aef8be3a47d05cdf2a21ef89a75a933951c2e2acb9238fdc6a5f0b639dda6923973a458d59e1cba7) (br 143 (k 8 13 0x5605abd2678e43956b4219df219f7ce0be33539dcfdc3c67b304f2bdde76c39fc42fd3fd87e57b33bcec63676c33b7e2ac496d84c614330bd79e0ba79e48198e9ccf9d90d9e0b6ccfc2241ecd3db56036dd3e91ae9c5cb554e74be276c71be74a709a53df3a5f1aff585a09b937cd6369ceed18d348ea7cf0eb3c5e10ea3c470fb03ce0b12dacee783b4e1d82afba308d48c3a48c094b3ec064dda74094647d609a6e53e748751e100e6a743a1df035fdb4e61059844c7f104f0744ed04cf5d413a251f73c48c66d2fe1305547ac33125c4128fbabcb) (br 71 (k 8 13 0x26c61fc5f9511878fbd51ff856db65dcb7274fb11e5fde23e50983887f487f89fdf2b54af13925d25d5e260bce91e0c07bf5f0149817fc7f84caa1b310ffc2fdb4814cedf1fc446418b20acc925feae20ee45fc33ecfb461fdc2313b0e9f184aad88d3425ffd7741726dc9d0b7e061779cb8d3249af9247fc9ce090a091cd64bf2638058f242fc4e9f10c326391847febba0bf76a13268593a1d26030dde22cff0bd34ee105b183e8ed20facff12d7c3905f108f7d2e7faf98417c455b62caae83718971f03719685c76e4b9764d7e48b5a4049dbb694635ef80e5b2e371b1f686ffe6604ff83d692e3e19adcd5cd50f08280e0dc6370917e21bf95ded8e0b44ff91c8bdd88e272d1f7a7) (br 159 (k 9 13 0xb6c62b8164dae6d3488edb6bb8b1a05745c90ae85ed0585e1a77b95c03964f7953f07cacdb1c0a01717e8cbcb9079720f02e472fc4d69d01af9b5dc5b2e1d26155b17db492bbee346677164faa83e96b30b10cec8385969dee4b802e746ed2b8d5d0df4b45a495b127e1b44839b569d0b4eb680f6c3c07cc3a61c6972d9056c638fb4eef8b956078386e3a1fbe4c03c33942f8b4623c63407838b22a2c9f550eeccdf561fff1be2c7518ee1bef2657074a92eff01e39197e2099c146df5d0aadc1cedc807ff130f8fa8c3c07ac77661faae0eb3b91b9c97212261305b7e27884a5c3c598b4eeae1d58778b706e3ff1f0ea93c0a098b6f61c3b84071b8b16f7c371f886617e2dd6109db1c78193638681385b72c1615d63a4f49d7e9d834179f91c585e76c3f70819f8e83e57d7e15bde7e6f8b37ced87b66fc43259d13b5851b5) (k 8 14 0x1dcef8c16977ec3e78cb88f69d3b877ff137557bdf4b599e984fde2c070b2d0abc10f82de32fddb4ef30b5fc47dc47ae4b92fddb4e8ff56d22b0abac89fda316be1c95b2c395fc6feff7ff0619abd8c4a5c2f8904b31bad0f16855499cbe16c33b73fe049f9fe6312cc1217c47f25d249372beee10ee4e99d7c33c26113df68672584cb7920f3b78961fc319e7126332e0d4f31890be31c16c7cda24edc8243fdcc63b979df1a59dc3cdaee7fbf460d09a91184d7c1f3b722f99674bb4fd05c83abbbf08361058f247f19e15b13e3a43a26ee2311efcaf630fc75189820ec17755dcb107582caba76dea8ab8ab9c8274833ff592ff5f833b93fffcf82d1c4c37eaeffa3ac906bfe3255b5))))) (br 137 (br 151 (k 8 15 0x2607d5d15c37ef8678415d937dfc0f272a743a27c61384e6f89cae31ca0305d2a4e760c26750263baeae756e1fa30183d35bb58ce92e63271dfd31d267e1be5cc64e2c970e934a9a36b38afbe233f77e4e5e331b9bce8ea7ea427199d11a909dbf1d09d4c6ab61c1fab5b2d27446a7afc379dc255a8558ce50fccfdb4e7423151f6309dca5d0fd8e9d48827798e9de857630ae40d8c4881d38164e4f7e63fc4c23f7bb89728f8b50615df39939247179e92e5d6f5f0749768b4931c4a8f391cf45d6f3bb0806c663106c74e6ff94a877b952ed0ab7b4c6f36859da934f0637b502f39bd7f7c66e633f69bce929d49412cf193d1) (br 139 (k 9 16 0x121ae60eeeba85f9d5293d631e598c4cbe69cb495318d345e8307c2761c596353e6876d32b8b26fc682b8b14cfe4904827e3ee0834afb440e4b1f3081a0a48d7d93fc3ac68caf06633fd0c4cf28d546d870abf0e0d33fb432098cae754c663b875d385fb2c635321e192731acbf6d0f9d63698662441b58371e9f2167981a2e838a9b09d30e3da2062fe4d3c78233f2c80c1f36accb83e4c1adf8ea7f041545f9a69fc85f85fc5778f8cb8aefda2718240c2a8ba2cb189f3197e990726550065e1d560c93df8c6c6aa349ae3f912e8f692e3e417b0e1789b57415a4ad7fd5d0185a4d1f655abb2e137744d3f0fa9bac9a51819185e0fa6eb21e737cb2269ddb85a834f4d2ebf61a8ddf8466e2cb0dc612ba62b99ee683a71074ed45633ced3eb043b09b88bda61b8fc9be418d06b5d05f8da7920906c91a72dbf7d98c47f39625a63d3807649df208d6a34dbe1ac637f0417ed30e2769f6d1) (br 163 (k 8 15 0x1ad061fb509c3f6a960b26fcaec3a7cfcb0e9f66d4d201859b0e9f6b06dc27d99d48cfda866d46b07be0fda93520a7ef2ba0ce8538dc9ceeb318b2033fcaf0605d874f8a42c5a775c0f3086e9df846b223b0e070f51ff9f80e72d4a81d2b9d4253aac9f58745753c18a7ea37461f37d96f4630d0f09f555b52f1ea7c34ac84bfa75595c7509e903ab31715137ad41f3a81d5939961b8ebf8d3ab4c924c37fb3f84e4ff839fb03d59fc1c632c86b71fdf6776d3f31bc7f1a4601f4fdf81ef7a9aba192fd84ecdc9d58df8d7d95ad070dc0e7ad31a79627d8d3569cc6e56d346355598f7e37ed77c746e93483947fa1eae758f4c74ffbf67f1ea9e4ffd1) (k 9 13 0x611a62725d67e81dbd3e2c8a9a9bf4a014a88f5b4c6fcab5939dda690d3f7b4e553c7ce8d3062ca90aa0c690713eb3a69a3bf1441e0e51d2ac4fe91b8090e3fa41dbc838cffbd2776d38550c6fc9d98aca4fcda0fd59d54953ab4cfc180e6f4f8d47d7c27029d38f2895c7f9391c7e0face97468138fab3487cd64bb2f69d27c01ca9ddb4e6b3583dd47cd6eba5586f0730e929e271f25515055bc36113ed7ad3043954ec86953ef59d27d840d561e7da3ed071ad3e8f1195da66a29271f01f4653d27b4c30eb1eed4fb4f2c1f6d4f8dd25de611e5dcb574e5027c84625bceb4c126a35660a05a22d05356e55d0968b4c4e3506ac89f541f97ea0f8beb43f7e3f82ff43e330f87baab358763cc2796d47442fd96d5e9faeaf26306c1cf846eadc46ea6ffeceeda72f)))) (br 141 (br 139 (k 8 14 0x950b9744a664c2daba2d738215839eeb3a1fea6f109a0cf29709c13babbdf72217e6197c9ae09d0f01b052e744d481c41f099fab25ffda6570687fef6b904573a2d0aed76ecf5f06c18756c4c26135b55df43ab6260e1317ae9c3a6d37a1c65248dd712a1719b24d76db9d48cf2ace40d3a7fb3dbccfdad3077388f6d3d10fc0f6d1f0de8ffc1a3cbc5464caa752bc2df4d34d71a7e2d664f38944b24265b5796c689d872aea53f248949e704d34afb7ad5b5) (br 142 (k 8 13 0xd548e84ef600cd654beb903b07fe9c68dc4abe6b0ae27653bcc2f8e8d5139868e7fe262aeb2e4352ae7e7209dc83677e3fa51058fc3f3933834ffc7f426a2430a93e7ac0f094730c261e3e4bbec97873e037576fda9fdb6eac791b9fd39e8cacf1952c7e721dda0376e70dd9be41a151457edc3619f1461e7fd9441586261bac0fdbf8fe86fac76dab0a1f8a71bb420e9db834f995cd4f415e66b4e74860f21b503e9d7c7c9f3fad848282ba9ce97c4a9d86d1dbf65b27cab8fce55ad368d4fc5c8b02b98376f88340d6af64ff39721f1296c20dbc764b1ad4fd5f5) (br 130 (k 8 12 0x35418cc7e4e5f104e8fa5ad30eb396b5b91aed8dcdfcc4e5789b9adb57a1d3573418cf7f14f90a0d09ca8be3bcf38cf3a3fafada71f0befb22fad41d38be2fad41b5035d5f53974f7268c73f41ff2209a6572db5511268a9b91a8de1cc1a2289a6540fbd91a6575db7a5b2d87907721573ffd248fdfce63d92ea0f9a7461383ffd6b3a261f8e44da80efee7498344a7358fa7c40ca3af24d5154187e4c3f0aeb3b046827a70e899fc3a27aca2a793043f3874a674f8fd984c575b4f98a26bac4a1d2539b32a1a6f44fac7c34e5c0b0fd59f1cc549cd4fedab) (br 118 (k 8 14 0xd6a4fb4c2551a2ad4026b6c351ab6be013530859386ab4ce4e542b99e044b19a0daf3b3c9c682c4127f24b67db3a1d20c55da61d272e924ea76099e22e67a7da72a9ac746802741bac5a9536dd1df874b6e696ce12de59f6c09adcc9c6988ed85d34ff4136d8ea38345e8d76c3f079cc176e3b725c6face872473ef51a96b9a34b00f7b3d5f63d9a641b78f9ca2e61b8f974272d883b1f3a8e0f93ec1d7b8e20db97c83732f9d1fcfa730828a39c6f6e67c31c7eb73e8fa96288749ebd842a6a373f5f1) (k 8 13 0xacfc14891bfec17d1cd94b635e64de81fb31a35e7063cb33ca50acadc8cf863f6e67a3afad0d67e1ca587f9c5a27419074e5b7be5b86a74ed904b6d5cc1ff967ba64e5c92dccf2d5684e1ae7067439eb4b2d96f59ade79c312c276fd4e7be59cfd48125bb9798610325594939eb12db3f568c73668f4facc3a3eb31210bdb7a6b7d158adf4b6e6f59931e4adb8a7655239b712a97d09abcd467d3895adb7a73834610c94e59edc7f25b38cbe59e745bcf5f5a1e11878a4fc46057f02919fa58d47413957b1f6a46a27dfa9c686ef79e70a43d5f5))))) (br 87 (br 136 (br 105 (k 5 10 0xb4339accb65f6b9dd28e9fe5bee2f742916293766543fc5dbd6137b8eea59e7) (br 85 (k 6 10 0xb64c17735723375bc333a7cc2dac7aa1587bc45a86251e485982e6560c2b8ddb44fc17f95c04efe0e728e39204e13073b1ea8dadc73e1d49fe12271ff060d64ab3) (k 9 14 0x11a1c3add346f4f892679f5de490b255fa211a1cdcd52c9ff2580ee88ac137e8e3d33a179872692492be1bde94e61e8912391e48e81427c4946e7a37929a23811bc7fafb792379da3dcc6d623df8463eea5a871449519bad6493d5f6affedcd5118b258f6c6f6d4f8c6475433e60aa8f8c385a2cc6ce559278a4b1711949683c9534375f081eea7d68232528576767477c5ad623a311b72d1673472d61665433718b5bdb495e21fdd444f1ef8c7bd60537da9a029b96a680608b4678489510e73518cd69aef02734b50cc2cdbc47efb689dcb399cf54833758c598b964ef8d9caa19bc7b934da8e78183e48835a67ab477cf131a685a678e89d022b3574372d167fa3b32e9535887bad6942ad676dd78df36b59d1b58ce914d0dd1c6767abbe6d1ef19da220c9667abcc13eb2cc5281906f46e0fefd1ce9745876e19913b1e542237a727c9fdd636bd502e7c259d2a26eb2e8558dadedb27))) (br 120 (br 101 (k 6 9 0x12e178104c881f7b1101b95f00a8ad9967b012f2d8bc8efc5b1f00978c63f7f0fed915651113397c7f82023f957208feb2f208fdaedbd) (br 90 (k 4 6 0x37c8c3809780ffa7e5fe742f917f8b) (br 79 (k 6 10 0xeb822efe9b874317c088e44ee115f7fda2c36af82ef814bc1781096bfb4ac182bb784edfcbc7f4757f7c62692f69d) (br 46 (k 8 14 0x55d1c88b739dd59bf773bab00c71eaa0f809e55adba8ac56aba38f78ecd5131e951b949ffdedcb91cdff53bbeced4b164963697af85a5d0bc4fde0061a544d6fc96aa3bf6b77f03eaddc757322efae861e15a5823d42afedabe0d36bc90e5443897b4bdb801a1def88fbe411a5fde0cda36a683f7f825425ed171413d9e87a7ec796fe5e1f95e6078db4562d019965f1aaf70fe7e26edb674636fa68dca89a536c37dbff11dc3965fc6fea63b65e1bae5bade2b3775473f0bd5edfc7dc3f9d05e457c0bdff2c2f23df68b) (k 8 12 0x1b60c52819b4e87e7a1fad0b2609dfd1cdb062bf18ffb45813effa9e47c3677f1c27137f3f2f1b4582f1f6eb69d1fd1c6e52441fff07cb559fdb0fc3fb64b0bc2a2f83098b5f0ac04fc9d8b5204e9af609a4e5db629c065e741cb6c18de022c3f87e9c17813747ee4e83e02a4d6fd09bfc13cbdfc0f9fdb57993fafc2663ff0750e006dc77747c2ac68337e7e165e671487f822cbc0f418591ea1ffba742c11df959fdb1ab9f86ca589772746fcfc222d7f68b6b23a9f85a903c2a12db066d16be636d0fe8ef6544b1edfcbcd5b677afc3a376fcf4bc136e3bba0e97e304c887f82ce12ce85e32fea1fc3fdf9785ebe12cbceed0570420644f7d33f08ed1ee3b6417a4f))))) (br 140 (br 134 (k 8 11 0x4e3eff2493b0ddf87ca3fe53b087e15d41cba733d904f90299fa8383fce671a2533e34d2bc6f87cf698417fdec05df8dfa06046fd99030fc081b417c60fb7faf5457bffc0cc7446f09754d7b0c6adb24764d1459ab2ada26efc3e28d7b2dee49787925b36ca18d933430bc29f89a3705f2ffd609ab7be1adc4b7fb30279356f7c342e3027c8ba3f06b7e0ccb1c9bf12cf3f7) (k 8 14 0xf6a72f99a7e020153497bf2b2f10625ba28c9c63f1997c6aa2eac09bf6f221106f6d033f0599f74cb3bcce3f6313241989925128bd9d1324db03dc4b161d458bd39bfddb8be666fc663a8b3360761c6f33a2dff40bc3ff4c8945dd35682b8475efcd25b301c23d4ee7e3bf359b76c944a73a6130b575789ef0c2237e7edcdf251faf83792cd248bfa9e4cc4f7cfb42d41d87512d945ec12445876f4e74ce1f915f16d1720d4676ac7e9120cccb7c9ad58cf383a1d5a83b0e20fc95a50ce496c0d16e33838dc756a8d78371f7391bc2d6f0b45c912ede9372be4935b19d31a93c1761d45bd3961c95e9b596f198cb7afc94455d0c393f4b27b8f64238cb6976f0582fafd44f4cd70c167e964abff)) (br 132 (br 105 (k 7 10 0x33002459950f18ec4d11fd01de2adb85e4b112b6614912bf9a4d1dd34af664f78db4b7d3f0bd963be5a68675e7709c7dbabd63b924bfc4f10ba7755de2b278be78b735f8be0f41d57094b8ecfc4b35dc380a90bfc59e7) (k 9 15 0x1e39b031629354d5b6967e1fe73c46f6a8b9d9b4630fcab9ab22318fe48ef7660973f71595ffacb4762bff59694b72e08c765674fc17e586e379dcb4b912b7f13e6bf7e8af373f37a7c3ffd8ec335fdb21f9fd58b19d282a44ace8567b4ec898c44ad9fbd166b4378277af0569f8eff49f0a0a838bf39ef0f60f1d9fd69f8fe2b770b2dcfc56cfe3fa2765acf055e260c6ff71792c78b7809055fdf381747c5fe33e178dfe68b255dc5f04e6ee6a9697d7ab66347d418172c17a5ce11128ee5bf88ee76165bd5efa2c152210ed76b15f19f6784da3f014fdfc04f4678edcc7e221f97b6b0320c941e6ab9b3054665a760ad9feae1f4bc2f6f90ed91fc1e4110e5e53bdf8845ea587ea544439479a4ecb534ee3059053e1f3c4cf563b0ac3de26b19a559a1c67cc156612adb4b0aa97d673faf20cb6966595a0c2f4be21fcbcda443c27c1c459afd20a7c0558b05e26966db031b561de2542ad69fb641a3c69742f2bc6fbcfc0fcf83e44521f27c3e5ead9b727)) (br 144 (k 9 13 0x399cc4c32bd8c693b2703fe6a77ab837185318c68727131cc48f8a42caf65892243318deecc1a00efc9f2227ed839383fb64a4db8759c873e5b1f03c143b3aeb4167f01ee4dd0b0387b76686724164b6f98c6d761cc6b633934428b9b3b908b9ad87cfea8cf5e12fa63adcde4c051f2d15e3fbe9bd48ef5ec625996c073fd870ff6e7cb695b9fff892dc4bcf83f2b24ba0abb1eafe98c3f6efe1bb341bab260866b57f41b2449e613a0c839234ba09cba0d13c105b63e0689b540dd583fa07f5a7cff3f09c36082db0709cc6d7050c17c64ecc49ff29c9dbb3420ffc91ec874c6ce0feea81be49fcab5b31275b7265fe22770c860d12ff661d331fad07eb47a7311779712455aee7fd9b781f3f0fd69feee7fa76ef9c7fc92ad6cebc332daf198dc601cfcee1f8d973f5dd6c97253f5a43331fffb739) (k 8 15 0x70477e253a5f2898d9d2f7120d37088de9a7416bfb467073383c4a7fdce43b933f0dcfffc09e5e49e679ee6b1bcbaf27e613784c1f88724b8d7f8f1592f890f3fc9f0f3784bf73f01c1f0ce4835f1ff1d81bdb91db0cead25c2bf3b1f7121c8c63a4bdc487875df68ee247d434b01746b0b34dffa07a559addcc9c7b133e3f5bc92ee273f887a4e0fb72a5bc3d89f1ff661fe9c6e13e37a5874fb19c813b766792c3b0913bb427d98259cff570682a5ffe4f9fecd276e6f855cc4397ad9387e371f8851f)))))) (br 83 (br 135 (br 144 (k 7 11 0x1d5a7511bccc0e4b8ff30e8de663775073ce91e8ff3053ffaa1171f7b6da62595e754437a7f487f98de9f0dc3c1c2a3e0fbce9b65d03a55d0db87ba9e47eea01f11f005bf0f1facfc852cc4d296effa4132a4b9e23e6bf25dabfa7fff824165894d510e6f071fbc1bc14ab200a563a24b8de26e3cb1480ea9d2f) (k 9 15 0x1fcea0e4f87ee674e5b63e42e432ac66934f3261fe03757f21b48f8cf8206d8a2558cd2371f8fdb52039e5fcb65b4d2df31f01cfb791f6980419ba48db99babf823f25d1f82368387c15d35440bd9da70d3e5b428152c5b0b9e1d7482692e9d5ef5733c3c681a14ae7184e894cf04a8969f2f01e9a26f90bb3e69cfb6dc338ff50bd1815ce8d150bb6f4a9184140a96ce2999e79d3c92cd59f34e7db10e968efc07f3b1060ec07ffa1b35b8385309bdfe73cf095b83bf6decfce1f92c659f3ef38b65d3dff87b3b9e147c0bd9a31b34b226dedc2f65853696c2a584adc03ecd2bf6142559136fce3d809cd6c7f3e39963e95e2f6dcb4b12e206f60e3d8fcf8832e25737b47010c2f7f6af1fcfd7c425b3c7c1537a30a8fff8c2867dd21f4de556c7f99fe0d37dd21fe63ff489669ff678fdb2e9bea234ba954a33bfda6028f8df4baa69a689d2170ff6e6f1f029bf4ba9510e86779bdbd)) (br 143 (k 8 16 0x5432bd8c75983f05e573a153452a25f9f19a03bd9d6bc77a70fafe733a7c5c95edc3acf48f6efd72f09dc1d39da6d6661336707b68f8eedc3bda61d1ed069c82b6f421cdceadf76683bd243bd9f4edccf7fa4071ed6dea9fab28be02839d059bf8c30abd1e0e740ee7075f2a19e0e74cecf5f1a1cba8dc146f9fa68bd9bf788af6e0a9602f8b7e05a7f20397c6f4e03b4f8b7f9e576c2fef8941b8e484d0a07630bf0690f4f44e813da73caedf70ad9a0ada5f1c3a10eda2a15d4469d826f86856cf938cce65e33d1591f3e89dee2bd287be59c5c5baace97a3158764281d2c3a82342f856dd9ef47c821ba6d8ea0e258f4e80e25be8713710152ce06410e95d24699e576fb8ee960f0f55f89793) (br 159 (br 139 (k 7 13 0x34be17d8c6c923c3449ce49ff5fdf21720ef98486c2ff2e8add72c1c19fd87d95be7f9feceea341d8cae1971c78c704ce47cfda34e5f9a274cf75507d25efb901de2470cdf3e85e92647690cba5342642fd541b45581393a7fc970d1332e7db) (k 9 15 0x27f655865fb28fcf0cb8d34679fe268edc1f078507018d31c8cd2cb4452c6da1f0f2431f3b725243130f07e6470f8d5c67295aafa4523f354e8386985f5416617a0beaa7fd1171970d2a1b618683a89d0f47c9f32387aecfab3cc7ff0cff17a29c63e37d0ffc0f267f9fe1e146a8fe1c77507b6d3348d36d71194f255c6865b63a55ffce53feda25b292d956d2d885d7d6c68349e9161bdb2d8ac3ffe39a89d8f0d840f6927c3fcc99b45f9d54b48d072e9b463650eff8f8b6ca6f8e930e96d9ae61d26f749b465a3f26907d1e780acd1ba3ff7f1a49874736e7b21d1f0bfe0e1cbc492c6155cbf4fe77fc3ad242e3e8c0f0dc3c1c2bfe371d15f4935704926f91d9f2468a84701ede3d377c1b2718925237998c3fb4ffc1309942ae68f8fb4c61bffef9946547957301c68f9d7b)) (br 79 (k 8 13 0x17c7230f4bad53961dff8f6413a492497a0dbdf348bc6fcbf1caf54ff7b0ba697b17f28d35524ceff82e565238ff822f03a3fd9feac06894bf2f7e3c9bcbbf7dc194ae1ba4dfc70655330b7d28e4ff5077b1fac66f5675c2379a7ab29b43ba4ac3ade8de84a5f2a3ffc9bade743cc7070cc07ff6c861bce80c34bf95a6692b34a1c43c70ee72f5ca8c2a3b848e774633248524aae414939ff0187bff230f5b8292617b65fdf075ecd71ca3c90bd6c779468da9a1bdea4b9738d2cd6e82ec90bfe72cfb2b5d) (k 9 13 0x17403db1597af9be2b6e8ac2838bce80e01ed8bd7c7f86ef887ba5b730a0e3795979dd503bcc6e1d0b6c1c1e4ae59d2fe5099d41f4d11f904c8c7d59ca336fffb6752b15aae13cbc2b659bfec8af979bd1d52b9972754a4c561c82a389558388de9d05f3a6e21bbe2b2fee0947fc446acf1077fc8d5c11944cba09af87660815d4a60e746842eecb7ce898073a3c6e417a49f309a685d0acba01cee5c3b7bc6f715b55ca431aa758d486eadd43fc0ce56fc4b9d5637f97de1d84cb22b9772a52f0f12678958d37256437641cef31be26be03ede570429e7073a346f7285f1d9772ab2f0cb3a26134d09f317f8181d6f09ab822b97877dda657007f10d2e84b2e8e92ecf24ffafdb1aae53a07efc6f4703faf89785d32998bf3a8a68c3ce6b70c39e393a7b8c63085071781ab60ec62fdf9d1cadf979aae5b6be01c3fd40ebd97b782c0a058ed20fcbe2029d1511badb3c41f696f7572f33a97bd196ca7fb3034ead97e75230f2dc306e9eed38f))))) (br 91 (br 135 (k 9 13 0x7f6fd2613fba87e8c7c3fed36854eb3e75db1e2c3ac7cf9aa1df0f6b318e5542e0fb6958308cfc753ff783f06a43f8f82f69b496661a72f68fdfe08dab4348e7f466dcb03e8f741f6d6e54ed388340c3b2e16748b21ecc970a89a0679cb4a0aa30bacb6321cfe9128ccfc4b3ffefe3560a7c7fd2070ff50cc7e960ba54e855c883f1f974b6d582b6e0b8c0a7e0959b1cac3a4bd738876b63b04a71340c53bafe187e05752aa4ba059cecac225ea54cefd753af63e27d99aa1fbfadab099ec7ffc3a309bdd5ee384f951d7b1fdbe25b19c9a06052c99584ff3f07f33e6a3f4b78eb5e1299ff8cdf13c7ab7357676f1f0dc97a43e4b9992faed2a0a8fd0f93c2aa707cba3afc1e548c782a452cf9b48f2241a3c95a63abdc3b12f556f1bd) (br 79 (k 8 14 0x940637b68ae539cbb4657dc5bd030cd967c6f634fba8de1bfecf5a622ca692d43dbaa11107dfc0c19a0d6595ee4caa37857da9f27db7542d81da1bde43833decf2c6ba3d070c9f236a8780c863c73b31dd683d0fd3af85c61491bd4913694987fda608e5859cec62067bb69c24914abf49e691d567cba1bfec6d6fd211eac6597a3703c2b19cab27bcafe2ca328758efd3755160ae7c65cfd55985b8cff3a916f6d4b5e546f4f86fb43c4f83cff52795698dcbeca2caf3c768ff2adecc78ed1ab806593fcad7b7a5b60b4afdc729165057fe0375086032babfb95e2bb2c1168ef1d928571567cd3bad8933f53396e785347bade236e8d2d33b215fb8506f5aeaf42b8f4698983debf69d) (br 151 (k 9 15 0x12bf957308949839ae07ca9d5a22e0ed7bd8b1247992ca2541e1d24f8060b26c3d46f1bdf42d1a90260ec6946aaded34cf9a648b065e51de123e57826196ed3a3490506072a3e10cba0e173e6a8bf271a9b905d1d2a0aeeaa54dc43320654be15d49b4ee58be6ba91ef5a7406478e8a93a71b42872053bd4e3e1ff50778f89f6e32e3eafe2936fd8b4524fab7985961526636d31c7f516bfcf21d824dbf4bd0cca96d28c694524b331bd2529d5fb49e572cce37bafc94acb8b22ccf85a1694a9316cfc41758735e7c541f2da49f9f67b3ec696bc0593920de549bf93e27ca8b33250aa5dbeaa0cf93c5ab0e74a8feeac61fcbfbc3a9297248b7ad7867fe52073abe8756934a570cc860f293f41d05c3a1d5b3ff787d2f9f8fa5b3e4975ce9406ac26b6d73de8f3a4a230e5d0feda06252be172bce87f6c0b6f12e727e990b82cda6f5a6df79d132bb195e19d789d05c19c2f5ef6003d7cb0035b5e0b2d26964f7) (br 159 (k 9 18 0xd51ef2cc13a333d36829d2a02a2ee497ae0b3a336b82bb4ed27b4c414f974157546e7425eb8e8cc2eeb9e8ed2795cb1a6d535e486e740eb77ad301cba565c339f261c3bfb0b69506fb4a9ae6d612a6e2d31275c6e0aa2efd92b2e01e7c2acc4fb395164cda1bed631f58cdadcac19b59814538cbe7e37aa98d3e42e09f1666dcbef62e951b4a9d0aeb19d45f1dda55a60545e301ddcfcff9fcba4f3545748190e48157fc86c20e565cc61245768571c1b7770a9d1a0a8fa7c9c78effe6333bac1a31ab0b9b4e9ef0ac19dc7e2dda74dc72c0b34c5d2a368b3f569d9701d8cb415f78b0596b301c3e67ed3a343e96b327c581f77ce74995cb64feb805860e764862b7746fa6ead3f098addcff1382fa7a2b09f75acc866d5a148395d10c7db486ec80f4b435a5707fff6d764ff13073a8fc6fb56c13a03) (br 71 (k 7 12 0x728f859aae50700e2a827ca925d5f0937272878aa37b941f69925df10dfe46f79cb4b9a64f73485c59b79b458da5714ca8380e4b9ed943787def487794e507ef60f071bf499e3e5d5f1b5a4582b1da5d41c7b83f1368de0719edfb065ce66de3e36890e97d85b5bf4996372f9563eaf485c4b95ce8de079fb1dbeed3) (k 9 14 0x11ab7d15ad418742fdb7d1d55ad9716a0f9437566f7a4ba39063556db5641f883f5b5643296f7bfe1d03d0fd33781e8325194ee70296875956dd4fd3e0e0385adfaa5caf9cbe20f907abdda42e4b95fe98a40d5b5f04e8a4cc949f703fd7e4925c7d2805ff5215ffa5f13687c4b246df7eadc85992355bce9ef0565c8c3564d53aac49ff0eb2f8c10ca832a3289a56d106548297481dfd5a41b4b6a3e515857fab4da8ccbaa5d0876f7ad85cda29bc4ea39d5defb93f45c60b2c3ca4e886d39c661d16de4d27b8def11ff2eac660aa45abe2520d497c5a833a20ceff8be14cb929d070183a832a234a130dd2b21bc1c3a34bec1c3e5d5f0de3ed3e2ca2b20fc441eae9168a4fd064a0fd45ad24b8a99dedbc7da5c1c3ee516929ca2ee57c0537b2a5fc7684c0b264b9065d659df03098ba97877dda657)))))) (br 99 (br 151 (br 79 (k 7 12 0x57b7c09bf3e6feb8da5485c54dc4237dbfca80c6d3edfe032b9623b2b5e07a18dedb1c8c6e00eae86492b1f39f6d2d5d0f08dea77e0c01b64f809b89b506d7cb1e99799db5070bd793e0f0c0da4875a696d8e046f3551f39a67e18dea77c5837b71be9ff0cd72ed29370583f382fcb57e346379b458b5567f3427e732d5f8e3a5) (br 97 (k 6 10 0x6e547c045b3e36d5d08e2b4ba34b77a2dda6f2a0a857de2d8fdf1ed7813a3dff640274f7ac83aea1c7df4b89c78b) (k 9 16 0x2d4c164a57a065d3188e8ed722ebc0b53df921bffd0c6d011629e3af3a4905d795e2b9d266741826b27e078389d125655e94063ab6b7158ab96c91caddfe1925bf33ab0ac051b49717d3a949d5b7388e5d6ff083847859c9f3780b77a11fec8afbeafc6941b88ce8c5a13d0cdc72cb933c764b5fe068f1481f0f36a3476e237f81e80ed0f380e0c0ffa65200bb2073d37fbe8da8e0db894ea0e6d757a00d5f079cafc67e37f692eb0e3351d2ab00b693bdf9b69c37bfabcb19672e50b5fbb43f4ef60fb69bd063fa38b68fedeb4ba369d5b5ae39ebf1bd4d85694e6fff7a74a8df32dbe3729019518406b2007e99bf2b92754760195af830fffe8e467bfa90d487527f645657ce47c26167590ea547cde5221c7c35ec69475237adf99d6443cf1ec67e137bc49465737dba6f3de4a0fdb5e12a3057f4ebf18f4270bb196425d7a5dbe7030def7a303facab1e2cc607bfc7c3fad19c4c7da04ad7fbab79d2f))) (br 79 (k 8 14 0x3786f3c40edf4cf86f592488f724b8f2396fa70b8d2f6efbf9ce52d81ddc08dc6e0e37d33e174dbdf5c3c8eee1de3f884e96e9dcd93286b769cc2387cf34a58d08d1f573be911cbcae7da3fdeddc672a5223865ede1feacba025a66fd3e97b1597cf861d2f6490eba739a55eff7030669349745e6934c772b5d33e9c6f96d69be9dd248565723b23efe786672b52de33e9da753fd58650d85c1be1bdefade99f3546f9fdd4df6561d2f619749a76cd72bc36171baaf7d6fb811624950931ffc32810cad746503274bd8df0193dc37ff75159b79518f6e537cff6bb26397a5) (br 143 (k 8 13 0x4ba420f7cdf46c2574695c42dda75a79cdf293dbe8cb52c5b3e6d36b4c766adc8d3abd54eada652b90641950df1683db2472e767ea8af42e2bb7ce1ceb3bb9ce2d01737e792cebd8d0ca1a2c6d1616e7959d69db087461de1d47a457c908f2c8f65579dcf31885c972ceab0ae15ce8df13163f1ed1d8ae76bcdf37cec7e71962cdf21774d5e3d9a72cae7442eac0b6b95f2e48169d2be5931a47abcaedf7) (k 9 14 0xfc6f7a6de5579643d6f6d3a3287a55b4ff2b6f3b6c41fd87e575961fcb881883db97ca342ba6e83f1dceb225169daff4fb9cad50a88c1f2694561f80e5c6f03d5ea8f4c964973abca5e0be5c0b63f4c743a030e97f818fefb0377f9617cbc3bee1d693d289dffa0d0f7ce1c5a4bda7432c33aab19f86533f6838de656d5a74ea2ce96d1634072b3a95cb8b978b7bd9fadbca5e7f8752a8697597dda6570e9fe2c1d2a86750f2f0ba0e2071cf07f27fc9545f97dc309da4f03eda6f3a83df1d4fc8ee5da3d72bfd9ede5e32dfecf954cb2fee318b1fe54edb69c786da4f3a418eef83ad30da75a7bf1e0ca3edbaa261d018da74da2cae15d969f2e8c7062e82cd39dff244916039f8cfda1f3a577b1a08f2a3e03cf879b58cdb1e2c7a3fc0654cfda76d8560a46b236c18fc68563fe5b7c3ab43f0a9d1a265744fab72b4cae6378180ed38f08dd4fc7f951fb69d019788304cae77399e23c5e7921d0d17a3f18860f668ac7c56ff927e690711a4af960d05a05cae773f6f7a7)))) (br 107 (br 85 (k 9 13 0x1fbf965dccf63f11fe72e9ce67b3522b3d8870b934ba36e917754522695e9921946582962ca69e256479cab70de74a4af167aab05eb27e97419fe953bca41ee031ec2978bd8a5e2565fef01c4a85525ec465f4e00c1653b71f624dffea99215a0629925fdc19ee4aebf543a74ef67bc3974c3937af0d5478d79df2caf33f7e57aa033a042074e6d3a2c9a548ea9caf547bfc4474ed53695e04ebd89a40c373f15b3292a0f95cf9749ce5179cad33549c03ea9a4ba6f93e54fb92f62fa7045db8fd9e1549c74e1749fc4230ecba72f49ef1e17bb9cad77d610a7c41edc5a666ea6373308fabb4d3e7ed3571be794ee893be3f5b97cf8eaa6937dfce0de9e09de486f4eefb5ba72a4cfad1f49669cf670cade7d9c2e34baa9057a67d9ac905253e491ece8bc0d7d1) (br 79 (k 9 16 0x3b8a4ca32f28a6bc88ea0e1abfeeaacea0e030d513a40eca1b94eb8ef86f852b9dee0880c69a76514e745fdc2f1befe1f215d7833416384bd94e90dd1f7fb8f62f7732d38258e8c8fd46ec2a714b28a6bf491939cce3a3f8274877939c763e780e163a03ced047f249fd3442e2c76764485dbec216613bdd687ffb750ac7025a63767bb237efa59ed39504f60ebda4f70cbaa5785595ecd56fabcbe82e3dbb8ac15e1e9cf35474772bc315b3bfcab33fcac6577d261eaa5a615ef8972c663fabe5349294867d5e95d7916f02aca56578dc55974a91fc7f95f104f5027c4a7495eff56cc3fff8fe07751e2df4b28501c1115077a00f699ecba0e6f1bfaa93a77e4956b67c232f184ddaefdfa70bf945a6fe19f05e87603184ee591dab86af1f3a7c280b9cb48db9d46687b53f877fec82a7b0df7c77bad19e4b9ceedd3a19677b85465733c1466cf848e0e8546c20333b08cfdc465e141cc367bf0b8232f2a1994ef9bf159130bd9dd7798423e715222f670bd781) (br 89 (k 8 12 0x753780bfa14d7f5ce3d00b72e708834edf84ef73c7a97695e37e0455c66d32cd28fbf8c53e3226337cdb5edecb348df68df2e9c0853a32dda7f2b8c6dffd14f9e2b900ef1ed277b0feea57010ae89c4af12c9fc2d23ce4dda577b0665d2709c0ae9809cfb447cfd6bfc0ce502ba613ac8b46f1cb6bab3368dfaa5af01912a3a61ef7f187bdf00a6f00ef2c37a7df4d021ef7c698b47f7e9bd1e5a695c3df963785c08532542f9757435d5772c0b64f0269cb5f2c0ba634c5d658479604ae03ee7ebb99fb4db4e3a6af2bfec8de16f515eb44ed0191394b9d5197dc47b5a619fb693c678fb6efd395c5ac2792b3bb94af3d1882de23a708e9dec29f6a9b0eaef93b610f44ed11b94aeaed7812f) (k 8 12 0x9d0d48a7742e27b2709c2c939948f5513e27222f019ef09d64aedc114d0aca488116f0bbd149b8665244061127592a12c2a01b729222177a04bebc022b87a4e6734a93494e27dadf7c47a79229c239d8f769395d023daf49e3cabd834b2b719465df53aa53c90caf4693de949c92cadc6533ff9d49d4952215c7d9222347028f4d00822277f640a3d377e4f7c6194ae3d0199cb92bccb2aea804af566132a99231a557e9bdb8c66e2639554ef94e32a90293edc6ea40631b2c795221ef6e52c20311db9e39d84a77c5acec2535e5e1b7094fec85710e0406639545d009f652aef8521bad47f2438101c90ae61018818942bbc90e064ef97f7d7)))) (br 79 (br 101 (k 9 15 0x9e578ddbf3ee3ef994588ccaa4273f4ca573fcca542b9d119c3ee82701b70bfb9ca222765f20ae585715b4a3e79bef82b9565939c0e649756cea0e1eb772e91edca57c92f1a4ca77f737457492031ba2bfe8f5e7fb2d05c590aeb3fec9bf2b8c077f6457019e9a4b94867dfb23ed5b7e57cb19bcbed1ebc89a4f4697f5b56473df893b796c2a2f5b6d7e1df3c733a3cf08cae96de246cd05ea65b2bcd1bea62bd456e694e30e35f9aea576e2d83943872dfbbebbcea986ea45e2b78b6bf2b5e159384e6574c2768f7e4ed595c2a2f295b119dafdd023a918eeb774582ab5be3d773291be91f3f38eaee2fe692c00efddd69a595f59ecc6f2337e8fd4722347cf0397a8f74eed1b50e32efcea3ff9276de2baf61bf69bf47ea11ebd5ae244201dadcb0e9e5b288ef7b31eadafee7f84efe653d8ca2736bad79712254823291922321c014749e1fd3b3c7af349da1c9c462beaf4c478bd797e3) (br 89 (br 118 (k 7 12 0xcbdf8ea15de6fee21c72f5688e4bea753966790022d682b1da5991c2dd168ba651e27f0e40fd9e3d443b5f4e599c9bab90cfe8c28fe234b0aa2d6725b29aa23a72f171194d37a53e5f7184b6e433678e24afd24718cc7f0908786deb413866f712cf487f53461a59fbccfab8061c7cf) (k 9 14 0x1fe220319fe98f657ee05653ab54168380c2a01f5067e061e863deffb81594ae0699e7ebc104d8ef18ec12fe756661751fccc88cb3dfe8bf3a9edef7d20f6bccbdc3c159c8f7d5fe4413f5612f2a5c999fcff2d16d7f708b28fe467f8a8afb0e74f4b3c3e4699faeb5e333d939a444d33081e93c235e2a82fda634ebfb854d269a1cea5c75cea877bf65838cd26934f8b0335f5734f29e51872463492d9f5af168e51c25f7479e2d0e452eed3d599a48ecf3c9d845a7a8345a465706c2fdc00ba5c2eca1738522f2ba8f349e9f932c3974c8e12d872d22f675e54770889a6174fbe5ebbc070afa912392ae5f7af1840ef62f2701cea447a1fd1e5f765c647647f4ccf25850e5a51c470a53d7387af652611a3f97814a48f9fdd1ee8130ba90d6853d2675b2dd5c6be72353aef1948d3b11a93bbab1b0ad8ec1cad91d6d7b759fbe16e7b741546695b8dfcff14e7194e6f733f52b8ffb66533f52a6909579bc395c60bcabff0815f4f73fe7b36f)) (k 8 14 0x1689255dd9419434eada65f03d2328787b7f9386fbc7b1948cabaa328cb0b8083e48af8e3692e3bffde3fd5879789fc2ff185d912594dcd31cffc109d5e3d496522611032757979566158d257fede7db42a3fcab78fe377af1da2d14edf4cfb29b53ecf0e5d22ab48f74150235df728ec56df9f6693faab4cda9f00a7c46eabb61736a7d677c69df8093edf80bf93e03be4e4f8a93e75030bb2b716013b7d3cd08f5af34bfdbc195babc8857fede542baf3fda5b9a4d224e56afffbcd269f12bc277fb757bf3e1d90097804764af34882732f8cf8727d4bda1ffa41e7f95eaa3ff49fe1e7f958f0092ba77280a062b7fea8d1584a3bfebfdf8d9db))) (br 71 (br 89 (br 73 (k 7 11 0x6f6d25cea96237f3f1fe5e5aa8d2fe65e6ba93b33684b5a6fc9ce57bd7e003d5f383e7bfe01ed55feb7cd5319dfeda3819386d6ed5ded6f7fc4289611f34fc476f74da69961cfff1df3a8d326ed2708e9c3fbae593978b5bf5397203967a34bd276f91c601379e2d3e4026f179bfe534d22d059734bf9c385ef99912e5e233f2231f08ccdeb7ffe1) (k 9 14 0x5e328454fdc6787b48fe70eba1a23a5bcf783cfcda179b73cdad76ebb25b772ff5703f9c7e13ed1dc5a3f9c7e32ed2ba1f5746795d5794ef66799fbc25dcaf033de71bc0fdb9ed336d38d3271a3ba31f81e1bf68dfdf3c11ef5eb4bcae293e1734ef83734f6d279b475d1fdfa700f6fbe4b2709cd2ca443dbc9bf2cca29def7fb82738194e02e6f1265abc4fef198e0613a6eae139d568797e3194f127061df6f8f4814a76529c9f68b5bf195e911a59f72f10fdb4c2e98daf1cf2b8cd16dcbc6bdec69a49a6ea58dd0b9e2bf55bf2bde91b6613399b03370256878676f098fe2369fdedaa3ddc9b5e42419a3f9eff4e67bf585ea32f049b82598531f8d1fcf7e4b6479a11ad6d3737c28cb8d343c59bbe57b31a6e4f1df3376433af2695e35ef38dc0ac6b70bbc52c1f33bc5b638b74817726fdfc968f3fb81)) (k 8 13 0x5a1655b8cc679bdd59f88cebcbc039fa9c2701da603f4e02ccbfc468e566161507998deda2c66ea7fe2016e843977d04f0daf3fef6c1395115b0fcdf160d1f8871697dcb62f1f8581417e589daeaf2d8bc6b3f78391a3f057a8b4bf127c47fe7f8f49d988c4e7e150db4fa77c3ddf2709c7ab4fd341ed26176f8b0cc4e65a7349717a548815f7bd83dd3953f1a1a5ef7c37b8474e023bc73ba3160ae100a1c023598b43cbdbe3)) (br 75 (br 135 (k 8 12 0x3c42b6e1e01e02de3b0dfaacb8b5d52cfcdf8e4f3f566d15f107edb04075de6bbdaa4fefac852eaadf2a02f599d4f4ea233f520bfa8fc2f0bd2c2ff7b3f1c60eadde91dd7c44ed596608eaf47aa43ab734d1d5ae244a8dceaac156fe23aab276ebe3ef13eac9ff1592f047ec93e209fbc57159054047c69a5c8bdb694f13c595ba3378ed1341a033f33b6bc4acea4a15db667e1aa875dfbc5ec973696b31a6d2f2b9e285c6d78bd8d368ae0db35434bc08954bf186df233cef66923f5cb19c7c6526b3c7134679faf88474a44753f1117cb8e6b3088bfae5ab13445e844ac561fa30ffac0ec462fd6cb63b165d478b7f346174c56b47d9974a9d) (br 143 (br 89 (k 8 13 0x77b95d4eab4c2735946e7bd748de2e2e987fd76825a47263eadf8b465eaf4472deaac88ac3729d215b347c65dc8b558eab4caf48805f94694cdecae9501daa1d4bfd58203968b77e0bf17b1a431e256dc564b4efabb21eb28dfbc41e3ef8da226d412baf56db2dbf45613e20463b791c4ed02ff413b48ecfc28cbc636639199f8654d5b0d6e0e4dc7e9ab61ad3217263731b32d2b0cdb2334388cbd6f3cb552342e63f1349b73c7e695a2d66a63d2fce32ee43937df25038adb4c3a61c45fae9be067523997d41c2b82222501ecc872207f9cb5a6e88cac45712f17111b4c5b960e064c2fd72ba3385de80c4b16b31fa4dc623161c8876f5a2d232f5342e75f12bf7) (k 8 12 0x158462c467ea42f04c1f1027c49a1b2f195436482cccbfb8656e411a1bef5989577782dea92219bd03cce4978522c370bf5c354c6fcaa2f14c030d4b06a9cecc3710f5983e43a5caa1a7fdc98292a157b11bc4bfec8f6217292a44f114a32f7a2900c6b9f933697f74a692d0dfa5941bfbd0dd55030acfa5ade3b168b43b3ef6fd52cfc2937fb21bad7a47298fc5af4531fc9ee9478ef8a4474bf10bd5eef3c43f6357ef08958ca96f44b1f9efc7dd9db)) (br 151 (br 89 (k 8 14 0x6799c7e9a2f1340f2faba2b2ae2e74958f8be082f663d2b15b78fffc3f2ae3ab71f1ca691d8a53439679ca8ccd2a6751edd31c0d34ce4d37e56cca8daeaccbf185b9c4a7e2daba6d15d1be82f0414f4e712adc60b7ae7631eed2f5b11c6fa6e4ea6f1be97a19b0311fc0c1f9c53a77e1f92edf0f549ffab6eacfafd61c3f4aacafd905e942f1bd6bde1787edab52fa61eb78b67eceae080e75764526d665e473791ee46f7a332556b4a80c16c6755a70eda65194b7a9536ba9783bccd5336e58ba3317fbc2d4d16e37bee57) (k 8 14 0x2d92167094a689d87e16acc2eaf5b8070b2e9649f159ffbc86438fdea92a258dedd841f70e86cc9f37edea4bc25178b33095d55a583f331992ab195d5e951f64cd283cbdb8d9371b232e986038ca2c7517bbc32c333195d45caa039d45ac9a4caeaf4a80f569237f52f520b6e86543679c00d4929ff7263d13eac3c7713ca45649dd05f0dbc86659f6e940fa8c07ea941edc7a7bc955bb89e7e0bcb55b682f6ea621be969f87d6e3e9ea92aced8ca4a3f3aad96de9a49457ee963a9aa8c588cfd4e3)) (k 8 11 0x5598b5ca7a7e169f99f55053dcfc17bd77664cb62f02b6f6cfdb5e86e7fdd29045b7a54152b6e20f7ceec857482340d8239aa6c24be9f739443b6f4aad23b331eed2f3a3a9d05704e8d1c3b692fd4e9790da466a42d78eae417bc2f8770c6f0fa932c3ce9efc7dc149b9517b5de958c3c5eca8b468bc5a2f018b48dba1237cbed3a293c4decc527e15cb8ba69cb0bb0ece85ecbc7dda657)))) (k 7 12 0x9cfc117a2fd737cd5272d04ea5e21cbfd6b2801ea13bfd5b73f0ad685a6537c9dbf510e329d55be4edf48bb61fedc7f94f84f7bc54ecadf48dc2422ca0f5bef82a2f6fef27ea2c2b25ad2db68bfa9fe304b5669755244954cb7a0528445e3c5036b8d19858279c2cbe8bf1058f1279c5613d30d49ef174ff3289d65b8592fd74a57)))))))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000000000200400000000000000000000000000,0x2aa09ff104000000000000000000000000) :=
 (br 107 (br 135 (br 123 (k 8 12 0x935143fa91982f8989b3a9a467d548363eea7f85f10a80bc8f67537e2fb625d94e59fb03d48cc17c5a6873a9d46d36572cab15ba8590f3fe95236aec0457f2253306d0f8fed8ea89db382969d5ea5816d2fe117ad78687a90fb6737d410ec23e6c2f882c6a1bc60be235babf71fdb1df8d7f62ccb94e04f4df1abbf8c6b6fe305329a1ff18fe174b32e3ae59716303dabd2a44d685c664787e38a36f93afd8b210e3e07eada0fe1f13ab0a1bf9b1fc7bfb78863f6012153c8eeaeff153188ffa440c8bbe312bbbdbe432e4f22b3f7c3c6b7) (br 132 (k 9 14 0x239a5fcba0fe5dd53de6174f7b80b4a53f61e8ba547bcdfc89e20b7f1fdec51fc3de63ddf87837a78adff8a394e4215918e1922d3908a48bf996227894c5fb00f22b881e05b53207a1d952ecb91455eb3477973bfd9fe7d91065b22acd4380e1083f880ed2fedd03362299cdf886ea7ec196de9dbf7f7d8fa1b6fe2318df89dd146fee1dfbc0dde6a5884aaa99d76a77ff631efdcc670d21f9952bdf6a7c54cff259cccfbf6625b7e451b6e1d375b89666a79bf82a870bf6e735879f8bd1f1a5e81f6a1269097acc0f7997e540db9c3bf784b6c9f5fa562daf883a11ebf2a6725c44ad9a11ebf6a1d131c7bc969d8d54bce3562b7c6371f4dd0fcc4b0acbad0fda0a47d1c2b2abb1ac2e9ccb736788f432cd438a4190f63aa3d2bc64d8a60f1ade281) (br 130 (k 8 12 0xf16980be29a6737803c7dc7f8a1a4cf70291bf9b059563335526b626c8a3f9b2bea9dc00e2eb089ae28f5e2547c5df97db787db3d6c26c8a276c4c636172c788503d880d9a45149899b8c62de293137aa870c7c4fe0531fb2288914b7bf9037c47c77fb6f1e233557580be38466fe19ee6f9478f34f1533115b9a78a987bad88c4630baec2ceb2a079dd4cca063c54cf17db1669b0c2fd699abd0d4c9bad677b84217c434c8f5b1f21d2b3cbed887d66616b0acfe245471087f585a6f47c0d335d2f7c866819dde95fdb7f3) (br 122 (k 8 12 0x3a0183759fc7b1033d2e8f79a534c929dee2d0e80c2dfb2b1be9ee2998821dbe9ee15b77fc6231cf48a62a111a98cf4383661eae01f362174f6738a311374f76fafc8554e5188aa81cec798a29d22ae81da9d8eb12ca5fc19621899e506a176f8d2a6672cc73132cd1cd8f9ee6ce6a76671ab9b8c1ecd3c3e6dc3a1dce3395e333e7b78e1d0adb8562d5efb8c0b7d21c130f9b11cd5879d5c694e6a2be6e36e371be7cfd20947048efe8d97e9f50adda1965f8ddfd6dd53a3104f9d8626432a79dd62dda1d0c8658cedb47a3baca841736fbc5a6d6bcf3a35ecf12911d90f3b087a7d6c4d863aa2933d8efc6d1ade281) (br 124 (br 152 (k 7 12 0xdd1f14c2719ba3336b237ef68a156e8f878b645577ef6228b8c8768e151614a98545aaa6e760121c62e1a01f90f855e663134a99e67a1c6bd9bb14375267b31a757e66f583e1b7901864a722e31bf3abf7) (k 9 16 0x2bf3c697ee78c81087605550f40d7804aaabe19b57637f3b0df7fadb408b55ccf22b721f31cf5fe8746e16678cb550be7b485d14da25c6d677b82b6c85d45557588bd7e110f97ffa1197edf90ed5edbb1aaf68a1b0ebd94f17586e7433cf7b16c51bda07c854041a238c4a32bb6784b7e6c37f1a698c660eb79ed798c59522457798c76bcdd16340bc667b3362b691bb745f3da01754d9e4ba052b1967bd9ccdfdd814df3c550db9edd60de546d379531a6bd86adfcdb20f4eb19a950d5c89531a6bd8cd8c85f3c6d7805ba19b76eab1bb78df9e2ff41f041742e8bed32cdf7bf3de381b265bc326d2fc8417e9a4b8ec32d96ecd043b45813cd5feba15297318fbb6f34af3652c4a66e6659afa19e2c6b98f6e667c704915bb3c597e31daa95523b7a2e19aa657bd1ddbdb45a1fd1ded54258cbce322811b6c85f1)) (k 8 12 0x165a11f69bc5f31cdbff2fb08bf9ca18f4bfc76697d86dfd0ef52c6125fd9e5fc53f09fdb6381b7ff79b5ac6de70fca3822546f23ede62d5803e41f068d83fd86db4040187e473dac6022dfc63c21b7f18feced6b8f4e250f78d34da2ef18fe948951ab2a98e2894a9b7adcfd08f9fe07b4fb477930e93c98e3ed4d10c2d1da67b1bbecfeb4687fda3f8f83e47daaf99d0dfe97f0326cdef7f66fc87616ab8f68b8364c9b34e3669a4d47e3f7)))))) (br 91 (br 147 (br 124 (k 8 14 0x7f22893d1837a76eeb25f6c311dbc0fdab445eaa175163c6c688e870cc32492791de20f8dffcb9ae283e5ded7d933e3c2ea4aecd8d07db5252e0fc54aef77101e87fe43462d7f85b25a61b87649e03fad261a38d3ff1a6df2e637d931c79f637cb9f68dfe6c6837ee91f8fb8eed31e23ef34fae2ce21d21dea91e49adb46c1d15493e5c776f63145a679a7d71436caa2b1e4aabb3ff59b1bab8de473786f8792632ecdee1cdbf8de06c7e32171937dc2b8dcda8edcb124bf282e57177fa5da2f7239fd0dbc472fe4ee8cf74c498eb91fea6a41db0e4b860fdd1183ffe1758239556456e6c2e2eda6376914d7fe1b8c4792bb3603) (k 8 13 0x5a49e3bc10fc50d78879fa92da367b9b59ecc0185053f581729c7067585c20907e5c5d8ceb498f0cbb1d11e1bf525597624eb8fdd184793ba476f0ae3ed5a63495d83e74bb6b755a7177de3c6623b33754db9b1a724307b388fac7c210f85335223fe9fd58de41a73f4fdbb3f4eb4cd2567f36f40a61fd784288ea3873f88c61b044769f9028bb2ba8806f39cde741a64631bfb3c51d9a16a390b4fc9be2f7ff)) (br 139 (br 122 (k 7 10 0xce1b46861b1a23c333ad34baa30d85c3ecae2df39c676e23dd1f2396ed3a0f83edab43611698ff960d9466e5d0e18ed3695c6981c972beb1b26e1853433634c9d416bad13785f3885f779ee334a9e311257e456f131196a7abbc975c7a8fc5) (br 132 (k 7 11 0x354cf78354d990463132458824384adf092568b0dffe5acde853fe29439fe196f09c214ff8d10eff248916ed4b065686b31691e363449bbc22fec6a123e93437c77632cf8435cb04949add8df11288a7ad494d8d447b72d4a1324227a67d5c2494678e2d76c7) (k 9 14 0xe141ece843462fd9eaecd2a79e284bb19a24b029df39c8e564b2eca65da5a3176a68e17184745de4f111fdc18a5390dd9a4d50c9659326c33322d333a34c51d7adffe0a68d2c693cabdb0cdad6cc5a224b24b5c3337a49198cdbfa63d335c95b3277474d1e49a20d9b986d27ba7d637c63329c846be9b70dccfc92ecb92d9371c0a66067585c2331be2727f915fc250943968f192d97fc725c254e65a9c0dc6362617359b82774e8350c8ed4c82bb794faca76ef3dc71638835970d323a0fc5228ebd1e98f8a26be985ed8eb881f460df9218fa10aea225f6b1b51b560d22bce3057e469b15a5f6d381ad45a964dd82566e3119b16ed19fa45a964894a559b486d76af7267e906a9a70f43292fbb40194efb8c32926c4fdb1))) (br 145 (k 8 12 0x14bc47a33a2789ecb8a47af15569f5885440a66a5e2fffe29f58a23647a7d7a5e21e0bf7a291e39cf16f69d12ecacc7e27ad421d854887f1361ea3c954aed333b5095b949b9718d84ba1b94b78db1bd16ab2278865e252473d14f8e3669767a0df11ebc738fe52f13704297f149b87987c47c1a78ebc9a7ea5114910a68a5cae1ffa945bd27747fc1491fe440606981d39fe47ae328852ffa215e5da66b8c9183e85c66191e369f5b1) (k 9 14 0x3a2925590ebfcae00c39cb0c524597a5f8928caed3a21eff9b1d7087262b4219cab463f855effb508cea6dfb03c71827f9b04ab476f5119263b13c9d4dff8c5fe7e8c6487263b6713ff388e8761ea6e2d30fb3fc1ff3a8db10073a72268db1db961894de2c615b1d7b4092bda479ac96998c57b40eff82373136369c49379c852533dea3e15b71d055b8ef578ed11e2b82b4c0bbe76a4d38471f2a49dd07d1f6b50a7d62bdb0c476a34db10de53eb6987ad6094ec20f94f537ff2e18d8a2e524930ff924d46fa88cc5fe318c38de2ca37fce20aa1d87a9b88b20e292c6634a6a036983d6a546e5c886ac2e3b446c7fd12ecd86c37b701d80cf10cb51a15ed0eff99dfedad475070cff9b970ebac7cebb478ff9b248ff3dc3b3a49e03874559703a72ebb47d755d637789b1b4e3aa2e523a9d97234f)))) (br 141 (br 132 (k 8 13 0x34948b006af7a7fa287d101e346a87c56a3f9e9b1492a97c07c11ad48a12caa7adc56b21fffd49b973ec3c5bbb27d83d9a450e39c1aadffdc6e6691434bbdd359175c373c91fdf63e3d92b03d699ed21d8bb6a532e239923ebc52ed9c56bb6634dd387e8f8d07cd8100274d42fa31cfb7f9bf46491581159b8f5e191b4e804ca68bc77326e5c5cc74bbee291) (k 9 16 0xce0dd68c37da0dd71c3cd1eeda5153eb8a1e2b37e7ade513cad008d0914bee2e99f18429ae666e1aac30f93d06b7f241daf7b6621c280a7459372f1c34b5011a0d970cf4899f02f8e358b5e472381351a1fe2090bcc26e387433923b4569dc3a29caeeb803b53ed48e4744bc466e1d80b8422ee52f004e918e04957176d40277cc3330783a463ad0175976d4746b0a773b98746030e874883ad74f911b48face810776d39788fb91c6a8cdcb8326d3a0492324ecde4ef69d220f76877753e4466522923b336ad3a04dd6a5e1b598903d6875181d222f031e887d95b31235462b8e6ebc9f27c75aed75aa41bb3ed1dbad74e2d6d23eeb5169191d17024e8f92e470417f6ea83e16a6ed3af60437c23b958915c7666c69c88a1b4e57911980e6a148c0da71fd64b857d53c7940f34f8eb9ddaa23e53c75d1fc9ad767a8e3f9cb908bd476f00566b97c4f4ff441a8a3d2f6a3d233e33788a4798fe38417bd02f8eb08ead98523e568e148dfc6bb97488dfcf7b9bff)) (br 145 (br 130 (k 8 15 0x15daeabab230699b8c67f11f0ac3e7c8666f25390ed77a238d3b943c0a6bb955f88053375daaac0a840a239b562fb7cb85f07b4e7cd7fac8e4fb5eb8d75d8b7d98e3af90c0a87f6a40f98c6e3d383e41d255797c7082c1e3d27d8fd8c69f2e5bc58533e0fbd07e5c3d121f8e21e288db1c117e7c3e2597c1f52631c7ef5c4a0b25a96693e0f85f3eac6f35e7c0f19cfaba20793e6fdde66a91bd3e0dc6c7545f8fd4c629c7cd8140ac67c69059f6327c4b0b7d6935d0c538fc76154bc59a6335cd93e37449f29c57c6c41bb0bd16b28ebcf81f0a666c620b8d4ea8c63bf8324bae0dfdf298c4a47876434792cb9b66944873346b431cc213e221006256ba2d3e5f26bb7f7) (br 132 (br 140 (k 7 12 0x1bb75a85744561e2de5d2811dde7b4443b76acd366586d44be44d5c1f4e3517c8a5cd7e17cac5feefebf08836a3dc45285f37d6c6d59bb425a2df97c12b7372ede1a908f665d4f9c6ef6ba4a2f56539ae1aeefdf95d135c957c8c91294598365f12d17a44fd1fb97dca74bf89917c0d14cdb7094d8c99d176417c1de24171bbc46b37381) (br 84 (k 8 13 0xaf664ffd86f45c5ff89453eda1e03e3cdf6a3c77c9f85c6f4f99a2233eccfe384fb439b176fb12f88b4943e88438b10ecc43f89b371dde094bc4b44c26c5984876606688b1e9176604318b4a5205a508a9dffd86433320de14a8b8a4d4bc25320deb9e94f397fe2cd034f7fda588c6ce115b4aae2529fb16630ca8e13de359833026436af4a01351a8c8d0c8a79e8853ce6cbf29d441ad414f3e121cd97f88161a43a9250507d687bb20ae651e479a97807a9af1983d0e031ac58035ecde22d0fa231f898c3c4b1be7d98d623d07845768c2384a714f3883c95aed4bcdd375bd3f443516256b510599c2466c661b02e634f8dfbc9fd731878d7f) (br 77 (k 8 14 0x6a460d021ae2e292f30d11b0637a0e6f669886c63b546e432ceab8116670357e7ccfb4674a53bf0062200c3408a4be0b452c368f6333aae3ba510ea5171d96e8b7389185294efc5fd8b417eef0ae4ac6eca599c5ad41688954179b7b9c348752290563621e14b182a595984c834af2fc6c673f898c4623dd634b19318d910a5f4fb9d91d850d14e19f7f) (k 8 15 0x4bf886408fe8c66fb3fad2bcb4ac5a2d85c94ae8834bb34bde0459a48b84fd8c6f42dfd7c5116d6c63302c0e31ac412290f01ec4080b4b675f4605e2d8801c5c5afad2bea86f289aedf4d247f1487cf8d56a238c776c8df3e99d7a93570943df446a744d8a236c25a2ccc67760db57b906d9a1f4bf60d6725f8816d5fc9f1fc5bbbe487c3e3b01e8c670f5a57df86255eec12f414899c4d2ab8b12d769f05a2e7718d996b112d7f6fd84ed2f19a5f6a43c6d1bfb05f10decc6f2ae08a7dbd9817d80b4b5f02e7666a5fc6647a58cf8b347da914f770ecc5d8de8c6d47d522c4b2d290fdf8dfd115ecc14020fc6c41f73f8b868b5f138b37d8c666a22dfc9f0f53aa87)))) (br 134 (k 7 11 0x1aa5ebc35592e371a06d9adc7c6f2b8f9c0cb35bbec676f8e56cc35924391f0851caa73951d584e70a7cf9e0d56dc15b3e8c90a1e05678cd2ede12c93d2e3555400f18931801e3e68fd6b7632de00c2a1c4b72b3ce69ab7803253b135e14b78de5fda67eb19f4e19038c6b1) (k 9 14 0x15879f657e421c4bae24f4630bdaf3f684320916828d4054f9dd03eacdd05f3acbcda12463ca153b7477f1fc515214f9860d191492f0e25da63d62cee7904f9c68b315a7c5167b4f2cfeef45c81631b40b1fe8cf5f0376b768c9008059add35d71c43824e2794619c32920bb72885e5247551dfd8b7857444356dc564ff0e63ee0153eb068053ffa10a1c375efc0a460531a3a70dc93cb50bf90ccd1c9f35e1c37787168e23b56eb77f0a2067ca3ba62ed75b786a9432776a1bc08d5a678873e6adecc661acef171a8dc7b58dd8336bb48f0aed5bc43e31fc011ac17bda17cd3764a72fbd90d4ebc5c14f876f17c02cc5f33764354bdf68534e11f90bae88378166169bdb40a98fe3bc79aedc612d9f4fac6815b7b9da21cdfc8a4be14eb985b8d0c2a6e4d60ddac4f34f44082421da12bff61498eb886a4a2c7540d5c4c236eb8d8edbbfcf872eb56212ba26b35bd86b73681759ae89ca3589ca5170f24fe10e6ed372eb52672e4aae799e69f91e63c02669cac0555f97b87e9)))) (br 147 (br 130 (k 8 12 0x6d3c10bc062ed4817c4d81fbb18c7003821be33b3c582e070f59977e4660be221310fd607eecab89f561e5118958df19daaa0d34ff6a4be19d12aaf441a751239986429bf1c23d15cbba70bf1ef617f58c4ae8f539791e34cb5d8bc88c47a11d382ddbce71e58bec6633631dbc7b3f47f44641110dc6196a8be7c8e426205c1703919b7f28869443482475be7381d0f0186e3067edbc334554106dd88f961a64df7) (br 134 (k 7 9 0xd87555633b125b689adb466cf24d9dc1d63e4c60a650f1c0fe70e5b598a492cd0dfdb103ecda4321b2e8eb1126d7719862cd2cf27c91d8e3466d21b0a0480b3824d8fb4cfe1) (br 136 (k 8 14 0x10452491d7ba2ee3600bdbb9dcda1f446ca24701517b771b24f876091730d18a31d8ec70085ddcc3337afb0773c37771c93c2db916fd9b4263b13ee7c6b8617c6c67b34168c9774628c9775a1ed300f4fa08123912a6d0136b136878067e891cdd78db0ccc05f63317c76e4593ee9dbc71b6e47edc8119ffa13f6097f0e59e331d887f3ecff77fa3f899f36b598e3c67e74f965b43bae888cd878d) (k 9 14 0x179acd6dc331f0db3f5b115462c6538457ca76e0895623ffa19e32cd8d88a7c2c64366dc15cf13b6b1a6eac63b922bfb4da227a19eb2cc2a158d8c916bc88f25a2f4d60e2658f8745fe40db93333f59452c98e191d078486cd6371e187f0a3a8c19dab409f243b3c8b8e0d82455cf2d0cedfb3cbf8d63dc46237a33fb0e9b44559ec7198cf177206b59d35d1f26d777a08ea8c87b17dca5c1566855659fe8dd5f6319eb2ce487b561b321ecae7eb8e6306469cdcc3ac845e998f9a33ba7911219912fec42da26e2d390b689e9fd8cfb785bbf30c1052d36ffd0ce88ac63fd8edf685be435b4fca4c7ee2fb1847e43b1da6440a5a2b28947ec371aa3e56ed9f2885e54f202951936332f8542c7865c856cfc8deb90ef95542b670ec4fadc73c795339fb009bb4458045d14a9da6539b9706ca8bf0e38d0b2a75f1fc2ad7e42a313eda6df7dc81aa33f0c2f0d2a178d31a056b1bb)))) (br 139 (br 126 (br 122 (k 6 11 0x473214a4230281729df259d0c8d148a47c5f2903ba0f6921487438e1a37e67c90a8f58cb0a0d9df3219d66a8c34d864ac8711e02370b896cf37cca9a31d34791e646e3) (br 134 (k 6 10 0x18c09ef7e4c63664693189fe4c6650e6b8c9bc0cf56e0cc76623d346c990bac326f8071f8c3212973784326f27667ac6b8c8eda4d8d) (br 140 (k 9 17 0x6b8beb92ae746fd10d1e9dcb02f9144279dcf14eb892e1af63640ab44627e5993d32191dc8a68613d88cdb200d4443b936708659ecc3880300a1def8676aa34236918daa92e332bad9aba1ed0a9c339604a2356e336cc98e232f09459871fb22766782e049d33625616b53c917c2193566d902e35c2f11a38467d1661132c09d7bb4221f0c8149118284a04e8710964fe92405eee8026bbe65b7c00befb6409bf1e9a5da3cf3ab84929a8cb3d3a15bcb64de481018beff1b8c9d925994464388531a49df13bc63723c2175259c711be33961c7ec805c172ba2627a6dc923245c0ac66fe5b205cd83b9e1b32192f8e9bf4443dad34d57c0c4a0cba6054e6a2b5f2188709ecd64698f1792d1b5534a7634ef90ecfd37f85625cbda06f2cc8868bab022e6ee48a76622e69f550df086acf7c13cce1dcf96ceb) (k 8 13 0x6d11a9834a9dced86035819b6324a98276b3188b7492c0d36c6d6cc16abda2bd70fc8531f5af5d19ef33ca21bef691b92f2a8bc34ca98459ef7b48ceb9a4427b87634a9b6aaa2b0bc4c155e185d9d0d1784f5a4b25c2409da1d2f09eb61f90b5571b6ec4a3397388c39632e7113ef015a4dcd9c24ed44346c9f5a4cad531ad8432365c82da13c48317dda0d0bcca9adf2cc08445eff1692fc9b4224ddd6b1bad605b55701204e9af986510268ed3ff59ff8d9bd)))) (br 130 (k 7 12 0x23e170d86d4571df0df0dba00dd3134553a3496a6a88d969366434f9c619fdb78443600cea6c556c8fe2f8298bafdc10ff8f4b350e4ba9c67120aa33d60827c9bc32c631890175a1f210571fb6f69824452ef20e96d384505710d86c550556c8073704b4bbf634e31b7f0491e15a7c59bae34975bbc0060c3b64ba6cc20a7a636c6613485d687cc7) (br 132 (k 9 13 0x18c25bf18db40848252fec02cebb005a62ef48480a6e3161be7008508f4dcb1bf3a4b37ce338c51ce6c3c34ebe73699de84a21ccaae04d24a25cc81fb1621c35dacfbf6635370d925eb92419da16cddf9be70f5a33b785245a77e120bc95343629a1c4adeec29b76be735c4adccf885e014d2e43a05f64497788765b813231efc3ed17765bdd8b2ecc6231d8fb2234efeed0e5da5c4a0396dd9e1127ec040264526a351b0f1d301edcc81cb25c045bf6ac523f7c45369b71677f7634356c8f107b64d8425d318de5976672ed97f663881e2b4a05c6a4baeae811a71717b721c47a670f5bad0f044cd9f08d92b5a944222976acdda33015abd12f891585f9c6be7221e3c5726f87b646123e98b45b5339763648b3e13756a59215b388b915c44d19b9cac072324254d2b6702ae588bae244e845de2d9045d9da676ebf5685a9a1a0dc77c368ae2640c7) (k 9 13 0xace3e1abed98d0df68dc1758dc144a05026a84273c7f11b836427b3738521cce340acf0dd9f9d699e8c33cddfb9d699c14478dcf8e67678b572aa99e23bf47243746af4879f61bce9ba6f3204093c5fda31bc922b896320449ba09da00f96f5a18c4fda31f62538908de4613a4278d01e333502278274813f68c5f196eb69bd6b350e6eb57378fadd8e234e5c8663160b7a00e5bf8138ca277ed187f29b78d774dd33dab9d1fc1ed76ad3c86f3c018db5d1ab75add333c279697a3c6eb84ddf1bc42d6389b46f2b018be9ad30d9ba2791fb4c60113cc7a7f4684b1be1ee856ffb568352d2fed379ae160401cb8e2fefb46dc45c326323b4cf11b3f699fe27db743356e7866d90be648445a6433ba31daa83205e5b214bb46028ced55f68736ad348dcfa71299867b46c13f181719edd023609ed38e3885ecf7a240e20b02edd0977c371845db26c92f2796c9e44f0f68bedd6ae3b1)))) (br 143 (br 132 (k 8 12 0xd220b862d2ccd2a68892cd1274d1355f0e433db84071ba9ac56832dd184385f2fc65ba30af481cc5c649ac569515873e22b2d33da2bd27883856b8b55a40ecd3c5a4cb077f1b04160b3dc21d058eb13ec2d58fd3af568f4d5781afa317c33afd796ab0ebd8e1711358958cdfa69bd5a17f5c7a62dd18be12999d7a3d129d2fab8e54d51c86ea6b11fdae39567ab4167b84315cb4c5f66a317c2a65abcebd0299968b494cebd5c7a24439188de5c687229e5dbe1289ba319c65b9967a4639b) (br 134 (k 8 12 0x2f1fac648cf0bdf5fac67624843b3292fbeb10bd587d693314ccdbd0e6731d719acf3d8a6e4f190cbdb1338ad48a6ccbdbfe80fcecfa4f8bff58891a0e46c5e17e70d8bc28fb4e11999692be0524e788bb78140b3b074674e149390d6929b8c339e510a1ef6150dbbf4e64f40aa2fe9c690397e4b4649b09db5d7b0e733a51fbcd351b3846c887f4c8df9c33b5b5fd56cc2b7b15c921c1df2cf84297c7) (br 136 (k 8 12 0x1b888a77ba215d12f9ec1e6aa480ef96f67a1cdadded88d05b8ebf2966d8667b58a2d3578ac457f68b0447ef97b1bdf0d7f0286bb41bac1b0dd7e52cbb150d76b0bd8886c339108bea2e1e49fc2f950e8d1bd61e8c539d1ec35894425a2f61a1bf2b1a07fe91d1e1e4821f7c341e55fc5f17dfb3f8569b4dabe36917a06e781adcc8dd39bf0a3bfac6e9c3c3375864da6e9c12d1f236d12214f47cb7f9f258c7) (k 9 14 0x1f7b4da3ec4f2627a565e2b3694ed6da3ec4d94e06d472ccb3d8865e4c54fac364552f9e83f4f8462a792351ab59eb7036e4854e6790d2ab3a129d355ac6894aafed7b28a76da5f288cc243a5fed19c962330b4e9aed5619ed7a4408bca98bf0d18db0d692e2b5acc7a6110d58f5b97f6bd8d524f48c71580bb97ded5b3e1d1abe6185f1c1a2f6619d1261c09fe4671def87012cc527a6cf660311f0f44bf24134f674d45f1eed555e3638477210e32f62522371c58fa8647fd67b40ef943b5c361d1b2e79460659978d836e98bfba196af71f590cb48c1a6b85ad236e1d17c775ccb4b9fa345eabfb16f056dc69aa0bf5b6b70d688e86ecd9e5e276dadc6aab53efe5c68de014e9783e37540b7f3182f96e8c477bf0bd0e3f82f6b75ac42f1109188759848d02e11b61892c59ad29c5f36d3c13197c8a339bb)))) (br 137 (br 151 (k 7 14 0x248931fa8be6a379d11e339047727f91dc0ce417addf862097f9d39f21bd1b7e1194f577a9874c7c9c92492fda78f80ef7c2337e2d3be4c66f7a1ba6bb4254e74c6a737bd8e723792c6f3a0e74a9ff0df1c5911dd92cd3b70bf1458f6d3bd29ea0bfc64a2f0b768f25fb7d124bfcdb16984bd45e7517c10d5bdfe3911dbc3a4bb7a952ae855a9b97) (k 9 14 0xa50e1b6e3e658bc519237f42936752f0e6187228b4e48d1265924392e8d1aa7ad4bd68da27d6475a65709f66949f5f8f02ab3d47929accf867e24f96b18f02df33e2ab23a8fb6938bccf975a8d0551bf1545e1d5bd245a3ebbf7798462356fb46e53d655159ffe25223e59095b12e8d5e9b971d7498d8847d6c7c9ad8cfb7531d50cf2ba818ab1991f6c5e31fb469333e32e7c527b4d97b47f0486accab59e38f68722fcc5c668813bf8f9f1a5d054b2a22d3201cd36e29df9fa72367c66377eb7eb769783918cb8d3a873a70867ed37f258c70e43940c7ff3fe6e9cd2612dea2d623f93b51628c15e9c46231f3d6a365e612d2314ea33eea34a70ae37f61b7a5e3fc6f75f111b1fb0e8f83aff952fc94356f2f7a876986995cd47fb51a492b3fc6d11bd534ba86bd4bc2f1ffa8d348bc4d17b10d45f55bbf0fd1a79493ced335a4346ac10dcc3070bcfd1a1b51c2751754e5f31b1ff288bf4e8fec2aa71186f0197b50c26f6994e9f6d46aa49e332901e2e354b45e9cc1)) (k 9 13 0x3c45f3fd9b79e235f3f50cca958aabaffb3b7b53c447d4438feebaffe6c78ed15c91e3b4f1931e6123ff9ae6b2fcff19ab67afea6e5c1b0701c36ffd46dc3e34e0afea48f4ac355a6ebe28bd67b4626c8e47dd0af5d1f380ec2477f37fe6707cd737fe5a0712f96071d50b4946eccabd288674558acaf67b95f92490ddf5f72cb5665b680ecd7a6e382993ba2314e136ffd4ff791d569d7fd984a2543d41ddf337fab6fc4a662d25064ab3fd631c330be5f9517dbf4a53d7ec14e5bd3748fbe293d84e5b17f6f222e497fc0e6fcadbc6e33a2757ead7fe91aeac3575fffa843b57ff4878d50962d24b84b4e10c45f2b66ebb57fdfc0d2dfb30bf9e5f67dfe82c1abe7f13a42c8fb49be23b6e0e566b9fc6e0e572e18af94b3872cc48d35c3ecb07e5c331f1459e91387c6480e12eddff0968eace5e1b490972c25fa351f2fc3e217968d42f6a9b12219b976f06f22543eb3f5052f0a2cdbc1a955166ace40b8911baf563ab2c88db7eaffbd9f))))))))) (br 134 (br 89 (br 143 (br 99 (k 7 11 0xdb848f2518768b3ae38e32d9f84754aa7c7086c449f64d5bec6eb8609533c47606d39cce866dc2338b638e9bdc3169bb86ecfd6081c825aa8aab4d07577c36e7ea39abb53622c69be1647e591d969614d8e79b5a55db) (k 9 15 0x36c3678e3f676b6daacbc6119668cfc267db1267d3c9df35892e7b354de0f50c4f62ff798db4052fcbd342f2b31a9e4ef9ac483d6bc2f07396db8429b1b119ce7a893a931ab8567b69964eccf09576bf187226078504ccf5cf1fbd11be2a05a21ab71c4cc22a1ab63e054b898f4f2ce33bec617ea7a31fb84e1a67e133c533d47765469e107c9399f1c2b105c49d44348f2ef63d82190d06a8930cb3c7efd415510d29fb8cf8f53edc702ad9ec31a7c1270f6349878331c666eac560cdb31cc81ef6cb3331c1cb31937576aacd0c864dd58ad9c656e3d3c1a7997087c8555c70ae436e4e14bf59b4a7951b4dfd6c6c4a795517b028d61f6637616236a68df5852731828931b6896327dc55eb8e5e35c31b80f6e6f6d8637f2cb4d04e34c5f1f5a58d64e4eebc2f6d86aed84cc64713ea0fcb1efc90c4eefbb5)) (br 135 (k 9 14 0x414ac5d46ecf32d9978dc14470a6e9aaf6a3f988dc17af3199dc284217fc23ab616615d1c2978476add9e2dbd4772856221b31ec29fc0a9d9fed46ae55d90563c677d8832bb5311ee69a579d94b7bd426b702adc2a9bc92f1cbc7f59fe02c72f02f42140785ff8bd59cfac10bbe6a6737a35f3ff23978fe71bff26ae5a3b15f1c8e1645dab1dfe9cd1904feb64cb355cd34e7767773330cee7707e0d785953027eac7d65ede75479eb54eb5e47b5106bca805ff3958c1017fc9db17ba208f44d589f61f72a2e7f40c4a00dbf8f03cbf7bdc4d7707fe68150e9aeed4135abaa1d87588e819fa41ebab5e5f8c6e6aa5e3959ef6b510a7305134355e0ae5cf705c0fcdec5d8bcbf0f79bd95096dccc15af514d0c436e0be4e7964b1cc7daa641aa243e776c4476e6fcfd677bd4df8f589085145355e5d9eeb0dd2d77cd587ed) (k 8 17 0xda12d9c26af6d3d7612d9caf69bc0ad397bd20ddcb984d2dc147ac45e35a78bb66c20a696e0fa70f7498a39c839757648f137caecbb23cd534cef8d4bc7c511a1450850e6e782d1d3fe078e439df1788e13ab9b83c7217cc359ce90547a3e4d2695f09f3348375ef827978fe72892e5733f58a39ecc4d19ea17947ae76f0f689bf6a3addcb87b446bd498844b1928e7eb1f6832f5c793b36b4b3a384796aa73d8e0d34e81b37ff1f72bcff1ce718b78135380c5747bb2c64713a3ac039fe05274433437647f584c3b2a3ffac128639238860fff7ce28b16fe67f807eb677647cde3dbbe35fe5))) (br 92 (br 123 (br 130 (k 7 11 0x72e329ee5b6195b1085c9e61b04eb3cc28e9b60be7ace635361ba7ebea83455424d72fca4d8f7ebb72e18d8bec2ce9e68907da4f2d21f42dc1f3ee0ec63f2d70b138415d04a8bdcf3c2cc91fa1ed7d5c17b033547dbab4a0568e337c5eee4c1781638b71beac565faad4ee3c8562671f094264fd8e5927f566c593cd41337279bd) (br 105 (k 7 10 0x4bb2d81420d1b2ed4c2e9efc938a7e67bdae6fc7b99b7a06e5df6124e1b7ac45d96c0a116584b6c396122f486c362c941ecc92a10b0201399b7bdc7bc1fd77a0932ef4d8e6fe87c0d79244b9b35e9de9840c784e3f5587c0eb2f) (k 9 15 0x7753c35dab4eec5b179a68718c565fef796e0ab697eb810f5ec5e3b23def8a4669bbd2f3600fbc1f6c163dfadbf6c2e90a0b51b2e7d8827acd396e47b2fe0b41fb625b4129cbc36f47c69a70123d280546d81f694388fefaed72ca2b6016a8038d4c2f34ccdf21ff1b55ea1c8f5b009ee36e77251a7b82ac4bdaebfee11e89404a2e64336f493c28bd01af1ec38ec7a1b832e5b0d09406bc6f8673fb1cc551cf58ecaf0fee0da5008b605bf5e2dcb83e1a100aef18f91e2c8a38f0dd8b75ec29748910ede42d5907edb409af02c36201252d8db6ea95c2f478ef8c6de85e042f635bd63d31773de5e94bb6b2569836b7b4023f7c85ab2fd5438fb4a7a3bfd95887ea1ad5a9ecd3b370319a1b28bab10ff62cfb532f009ebaed1fa3df902771b7a2ed551852b347bd7ed883d9510e5e946c15d2dc0c02a62aa45c774ad3f21b7a3edc7a1f772175d9764a563c69b05f5f327))) (br 135 (br 83 (k 8 13 0xe652021305b0e5b15cdc2a4dccc94f0a855ec982e7804533d22b68bb0e566d2984d845a39904dea3e7ea2923811e77788713318087dbfbc8f46c38439bd87bb081b7e38f78126648e6f9649e72f0ad48a63517040afb21f235164f652a661051790f904dccbf7a3ffe1e7fc6429fb9e397fd0886dc02159d9f1c026fec388a04c9bf47cfd413fd09b1bda294e17a5e0ffab0f) (k 8 14 0x368738ab22657a9e9d95362178a1b2b8c20b5c67303fd5aed18c37540907857defc861a2bcc538d266eec3f978ea645f5e13318ae17a215c2f5e6d4eca9b3170d0ced1c39fcbf1b503ef05765ddc0acf0ae545d8d09f8fde33fdeeeb7440bd0b572ed2fb41b8fde0db1bdeed46a95ceb1d6c36d4cf3563b1ab77a3ac73adb11fae30bda81afdf02ff79feb26f012a3b891587c5602d925f5c6378ff12e688a035fd719df3d1021cbd47de17d785fdf192eef9da8de33ffdd73f310e7d8b159bfbcb71cbb6222ab0f2287d76cfd461fb309b8f96d5ff9b4a0780982e5f9282f674bdc775b63ca05fb7deeed46a6db62d8bdb219f787a575dd2f1d79d41fce6f33856ef6f38f)) (br 143 (br 87 (k 8 12 0x61068d86c2bb777835146c457d0d8b2bb2aa9e5c8a7f61753aa38feea37181484c28fd76fbc19f79e9ef3d01904a8ac8b76ce6c1577eab263f6c38d97bccb3c72fd6510eb1f7c4c691636eff7da66c53ca86ac7df1336a2f6158236d1734da96097d5ea8e78a6d25b3815fd8e7e857593565f5e08fbed7cf143ee722f526454aa631b7637d76363c1bdf0fe96cf144c0980f5c2eed2896bb672f11f691f391c265faccf7) (k 8 13 0x17d7b5d1e6157f8188a1aafb90bc657782fef12caf336c66ba8499c8bc74a035aff64d709c7d39ae1a5765c0f3d3319ec7b1e502613803bd72fca2946f11c38d391ccf8a5fc7f71cd0a378667e10c5dc2a18738449a5d629cd1dc29ba5959df3e39d45e4fde09f76d36f34316c91748de1a591da188b874e793b7711f17ae716c99d47da55d79b177ef4361073a5d6281453ebd5b381e6905639f1c430a0583c680bfb1d588f0ccdb33cea0fbae5e102aec659f1417b3414ac4501803ee64a39f1f196c6d1433dc3b99678e3dbf55979dd154f2d990288e0f4ba1323e8c83e7baf565fef2296c3c778e7e88baae1f565edc9eb)) (br 139 (k 8 12 0x14e1bc5c7864f3b48f6fe76a04f5c591e1ce72bc262aa3fcbff7cd834fd3498f19f9b1d1117995e5e8f6f9bef7a3f1b5025884c1fe410d789f5ce1307e7882d5be39eba3e4ff9b7a23f38ff0c8bebf18cfffcf4461cb791e63bff19fe1cc313ced412365a44b89620ff2ce6129e6a84e513fe6d284db473ce610dc7440921d2751f06e325d876b504bfc0e3f64736ae57a35520aa7bf993377633f0872733532ce28e3cf8e1273e9d4f1f5bec617fca7899a8351fcb0bcf7e4c86cd5e4d929ce1c83f3c554b943ff2e61132189e728e78fb2fc1e63554732fda5e50ffbd3a944369c756990c369f9814d8646c5ed4426221390b3ce487c9ddeb) (k 9 15 0x126bd58fe0ad57d5d657a515bda79247dc969ddff9b467392bd6692b1b75c2b592faf734a3786a0b25d7aaab6add5e8d6acdf77147b3ad78275f24260a92ea5f9d456ea1bce5acebef83be7516757a33f5c1babf4f5925d42613396aabaf2f8a31751affd084d2a9ffef160c178fe9ac89db6fbcd5ca50d675cbc2bfded65e472bff7b4f15ba9086dd7dde219548243efdf187ecac59acbc560a2153dabdbb971fe3f93f785fb9b58562cf797cb8178faaa0fbfb6babd8a4b8987bef059e8be5f5cce49248dff1305eaa5c75fffb4bdd74f1d7afdb50492db2e45133ab6bb21317cc61050d34b956ffe6fc523c9ebbba73fd1d91715f8b878622e5c67b11a64abffde94428945b27ffe2e6f1a7fde89c7dd8af0f125bb0abffd281393fe09bd0b327fc1eec984dc599c6986ffa2d1d61bb5b3ff99c98b27836dd9f240abadb43dd90f758940fd6570da1e7bae9c7fb3b6a135bd8f7d368355ec4362b099673e4ff8b0c639ae299ffe8f3e5))))) (br 101 (br 88 (k 9 14 0x1784a28109beb2f02e500617819f2607a293ed65e4e4ba7c826b7ecf8273ee592846bcf9cde59d9ab99e6bc96b4ec0b8034b6ffe01796b86bdc05e8be5e6b9af1d8d79775d9f3f4372e123bef91e02456af4e4364b2f97c31cde8bc9c13f709cf79884f4e400ce27ac0de4bc984e1b35c4b6e038223e7c4e5413eb2fc5164964792dbf3ff1f08a3e724f9306fbb948a0436038173bebcfe11042d4f9f0f5a6261f1eb7e530896844b4760f6fdfff4914498aa79b0bf84a3ac971449eb2f0207859e6a237ffca079458ffdcac223d46483f3c25e30f24c3e461f25e846ae1e24216c9b885caeba19a51fb89bef61c44f0be1c43cc6a39e73dc0b24c13f0eb2f278e17c08646fb82f9f0df70dc5702e0f0b03c2e3b47e69382c8ad4d623a59f45d196a4735974668f74f9ad4514d66fd119ee041f35b9cf939323c4c47b77a1b6b372fc76b8dd8c9f139c0c5d0dde827598e6e3b05d1b7a19d7e1f0f5) (br 80 (k 8 16 0x6b25cd8e4d63347a3e6ffc26270046d9a26272f0d8bd6c4c7a4e3e30305b343fff3e1529e27363f87c1f7dc765b0b979f04daeec805dae3e6bed06eed4f0f7f4fe1ec91f9f83bc23544f9acbb7130986f5fb27bb21ce7c0b82786f9bd0deb8f8d5cc26fa2e201976fe5082f5bd50bc57d71373009535761362427f7e5c1627e63d4e2e60089451a8dcbebc7125c0401120b979f10930efd27d53b8f49c9b7835f3dc046b9efe898d74d47624292f979f396214f6ffe1b9b1cf284d6aa2da11db7ff37dc451539022f8dd08877cfd1cd0931a897d09838d44c67f37fc735a8d89173fa451e51fecd33c7c612f51f3dc7aa262792b2f0227394c25f0239b1272a3b97ed04ede6b5789c572e5e2d55caeedc774387fcdc7) (br 84 (k 9 17 0x4e4b1f07d64f30984cf09e0f6577b649f364029f13f904efa138b6f35f8f27783b6f92c1befcd2707ffc9f271db346c806293e4e711af3c9c793c8f0127ffc7a4e8196d3895c7d1627c9faf1bd9fcd2707b3f9ffe6b4f938eff453d451ec7dc1f632723c4b0b279f09dfe6fec19d636770100cf9306bb3f1e4536191b03842586cc9bf0f801db27d02e6bf0c391df34161b8ef0cfb3417cf9e85fe9fa05cfe1fb27ea35abcbc579b972bf943acfd79d629e4f5d47cc60db5b539b8fde0f1cd366acf8e69b4f9cd016339b3ec0d9a10e55bc597938041f00f50097eb04fcc5f3e4c179ac9e7d8c8761bd707982e962557367c6e96bf6686b8c2fc1182e2cf4bc01db9f0925e2c357b2077dbd36c0c3d9f729ef3d271fff5601630dd789f5c42c9f8ef093e4ca781fd6c629e2c82f4df298c7dc766fb9be2bcd8b639fffd211ffecf0e47c426239f3dc13a3ca3787c9ccf1c867a8bc0837d1e505e3e6f270f54759d57c09517dcd447ad465bcf7027fb9bca771793e30e47da2e973209d8f910897669250f7007fb8b3797fc13a5cbdfeacdc7) (k 8 15 0x678b0e53eda47514f91c089f189e057792fc39cc87166b2381733f87606134776421c5edc25d984a26a4cc3b41c90f15871f71a83d65a5f870b6a736d8fc215d1e4e7c1e89f1d9dd2c2c5f6b04f290baf8a0574eb8871784082bcf8dfd7a8b9952884f357761c61360b96daeb270c69633dc04359f3b81126d6b027b51a85ebee9f0581262efb88ede989bada9ddcc7bf57db1f3e0384f792cac64eee62ad63e0b023de3decd165eb6eee73e4fd5f4fb07df5fe18fb84f6681ffa7deae1902ebe7df449cd27f7c2bd7e787d16190cd7c51e8cffd164e138c84f9f1dbc0179f1b295639f67d1f45a1c47cf9aebe10642b98e3b47e69393e4fefc029f13e2c9cae09f1858daae3b8f5e1b31c9fd72ec2f05efdaf3f1de1eb3b)))) (br 77 (k 8 12 0x3a97e14130492eb4e09d399c7f8af6ef8bc2cbdd99c15d4eb4e02f939f9c6aab470a67eb2f144b9b36d3d7c03a9f2ebb288bb6a3608354f3de607c0a0f2e05430913bb02babd373e29c1545f26383727fc1f71f5431a883d62848d1274ffdd91e5f51359cf39cf1b519f1d151e09e66de8a4dbccbe0b22e39372fdc0c97eb291a5ef1a451352d4579cdcfce6784ef7fde45a234eaf791f5933694a8c30a6c3ad7c510eaf8f8c62056bd2348d822385433617e4baee3fbaf81) (br 86 (k 8 11 0x536d6218f9ac4485f3ec30d9bebb5f2e5f73ab0371e18026cb346cbb20d97f7cc6e75ea6c49d8e6dce935b99dd7cb31f3e799e4342fb27d8d145dcf96c093d2096be2fa1da1ddeb37184bb634db4235dbcf031c0235ffcf91c4f8c02c607ba727ad77cc7b475fdaadb8c71d9b23551f1cec0231f34b55439393e024c2fed6322818edc4f9bf6a91ed6cd27c60d5f36f37d18e3826bc2bb9be8af3623e3aff373f5) (br 80 (k 9 15 0x6d2f944e13cf8ac09ab47364e1bee67059f33cda371cc403cfb6858f97027e7b4daee6cee369f0be553e366d1b4fc718ec6d1b8e624f859736a7c6d2e3c6a673bcfaf884cfab8842b3cdefbd148ef44d33f6c07dbab4f82b535711f3e784ccf8e14d83e6223b877b1b9214f7c6e0e1f31b62dc7f75f0253cff02b3c731fb9cc6ca31c2fb9d127ca1bf3679ca9f7ebbb6852703e297fa28845e3e396eac2fb71cb3e38a7a1623518be84e365e2393a29ffdf7c2cb827b6e67d1f5586993e0fcca4569f0fafb7087c887fcac2772a7e9c628e2789aff3ca5a7e3c281f8e6e279e23edb982f1f5f17da9cbd0331cac198e7231096c0cd284731c1f56ded856dd48dcd21f3907d5af87d1f149b9f4378f474e78dc26068d93d22f423cb762101d9a5bb34cf19538e140eb14dfe2f0f9b41fce07f580d070ff3dadd5843fe731b8a45109b27a40dafa1027ac13d66fc88209f57b7128aabe5fbb42b1bb) (k 9 16 0x6839fe269fa78cb1906abf3b3e385ba7fb31b3c6e638e164fff70a9cc6cc86e498c1b46382103d3a8b72f8e74e53cdbce88527ca0985238391c4c27cce62fc7f63d81c636ffe412f561516414c8149f29384399f5fddca7529cdc519d5b3c8ee6df0a7298d1fdd3edffc6e5baf0a856deda1c2da0edb852117fbe4e33d896c6de54ff327d7db8e637ca1a6dff2da4e513fdee7c2937a14cecea4ecfb9ec44762fa98e64fa8bf1d9a27ed91d7fec09e7ed84fccb615cbd7d5b715b3c5f1baf0726cbfbe1b1b9c7d1785e34070a9345f1afa229b1397930d91e29ffdc37b6264e9fdf0b2e1b0fdea5687271b8c5bf9e0bfe0590bcc9c14f05c29b1a13e27e6dc4ff3453571936149dd9d4870ae1d63b6a45c6dceb5e75439385f7d4ec5fce754ec476298172b8e5570877ffa14682bb65f6e0bd0ba8d285d55702f42a63da2f5fd0a4c3ae39d86c8cf0183e54cf8ecd966b495db28af9a4ac57bf8db8ac2b9e0c9b15979333c6850d9bebf9e381))))))) (br 101 (br 143 (br 132 (k 9 13 0x37090dbdd14e063e99262f9b5ecda1315186cce397a4569191bd717c511526f48ad233ae963f44e135e6e8e9ba317cdc4bbda29ce1055457c228af4018768f726a7f62292c982fa36e26a61bd77f3695f3e36b1f76a364f8a35ec4289cd789f7530d836406d46c7da3df5c19db2d7b86c4e73489b52caebc7e89f79f7acc465a2fc51a445356cafa22f95f54d29f155128c51a4653547b8deb9be32064da2d79382b5e2ecdebc251460ad7a7d6b7044a9ac0e3388d81b4af910c0da57cf62d1029caadf60639b9f48574cd1ee4c5845ac0745115f021cebef667070f652c5fcf141baf01d7c8bd1ec095f22acda3db70d6d9117fd327819ab31b9b2326f2c09e6c8d99d96b34b91219b967b45c898cda2c09d17b6e2bcdb3374dda2b558272a855450c22ab6514b5d90e4ab855206f79fbc7) (br 126 (k 9 17 0x69d6da8c5a46092338196c355bdcc88cb794ee5a6d28a9947bade5944f68f48c45db5fbab1dd4dae25b395bdd2abc3188479e888db8b5b447ace8b46d3bb65ab10bc2f5b16f76a74b65beedc31da13d6349de2bdbde8c33b848bb6223b6ef7d3144cce36451b0beed4fd68d2fc8c59c262fa9e8d2c1be1d2228de1621b2fa3530c54c268af4b73e0f6570afc3fb19c77b3425b36298c62575e247a2f5b16f2c26b624131fde7c8ac26c566d16e31bee18ed6124899570dcb8494403198bdfc9845d89890dcb86d9e2f7d7001a8b487fbe77ad599447b566d5b0f6977b25bf2c4f4ada8b62f866e219be786f173bd0ce6e8b97ab05e74f4c66f458eb23c629a6f99caed18c55f10c77bd89a04f6d6e9d633736b1b3a237d612d99bcb0cc636613d8b345a3daae24d169e9374db44a217dceb87e466d22984f5c3cf055157698afc65af6ac5f2897ca25ff03a6aa2f8d9bf45afd30992cccd65f86658bf1b6b2f8710f64dacbe75b39fbc7) (br 124 (k 9 16 0x4f8cea8d56bb5d35cc8d984228c438cc59c4585f864611a1c51438b6bea9ae04f43a98646c5b77f0c8d85eb73eccb619adb35bf6a233621c523d7e457d12778c434d1b9b56e8d7a5cd8f42f3aa3acc60b637b455f8e196b8bf9b5ab58d843b5cf69a2ab63fa302a475cdf2f0822b73eb42fb5a38e0a68eb0459f457e2e913e84ac611647136a7fefc8904f3d0b05e13185f3eb425e31bf5c5668fb16b3648a6c6d65e37849b72c12d33362eb8d405a2f3f8425b58a3ccfad6e3ed9fe43da2e3df9566797c3d3bb40bd9b1c5f78cc26c4c7ee1ab786edaac36de355be2c310866a6378b43822a616dc6a155fd7c21b55b55a2f857e5ae6ed51dd84394fcffb3313e57aaecc6e4fb3f7ff6f42b92c15c0eccd30b3d4f7e6112ab89f6e16b761668871219add9e1bc3bffb1617a28736bd9a6a9fe1c37a2973546adc3aa257af4fdb354571ea88ea1c9f6fafc867a8bf676c20e8967dbaf158cb3f5c727) (k 6 10 0xfe35aaafd3ff9470587d586cd6fb8af4d51ab58b4703e5be51f7e5e3bdd8112ab6dcdde4d115b520a9108935f09896b7be99f)))) (br 137 (br 123 (k 7 10 0x198cbee312f8f05ec41667dda8dcfb62123ed8cb9b348d51ec4316bfa33691202cf589b369897cbc3398595662312f3d31678743eed42f0495772fbc7ad0312bb4f9930df97f50168b86f7ff66b0bff7cb127) (br 135 (k 7 10 0x3e1b0f119bc0997facc6d629ebcc7c0ff536f466cef2360f9ba5e6e96628d58207c56a45a20dd4c135c50ff3460ff55637431a8579b79d4f7b530baf3c625fed1cde17f91cc54e84b2f15735929e27460eb0d75ba88f0cebf784db1) (br 103 (k 7 10 0x189112ef64847b7d21074d147e7ee1f6de5c19ce7db7ee033fc0f7fb33ec22ef1d8a1c3924f529e77eadcd2eaa46aff111263f73ee5d8e112e2e9ba6a4b92795bbd1ba6eb7d28fdffc35b761ff110dffcc2571fb8ac7b4f0de8ef711d93e85c76d65d8c3) (k 9 15 0x261eea0fb18baa4c6210f0ab1f57a0982d30e4b97e09d10b2b91cab785192d33aa9e6b2e3e9693da268a68e0345c6c41f6f5a724a257b5144947b4ffc1f6d0fe50bc6f498f0ba6782738ad48a8f319bd268f28e546c6017aa8e8c7f7d89a2f0884f49f525c6ac5137f31c762de4704bacb883cc98f8c4ce4e4915f026574e437f4ffc1ee62ae9c9e9ff83da8631c62b413fe1e9d147b4c47980ba03659df79163dae309a3c31b711893698398ed2131f49b0d8b5d66309eb04d8809e93bc97fe0fce6e872dd5affc7441361b1109581fa7380f03fdeb439ffc6d6088e5a1e10d5b5309ae3627319e113ea3e19e8b98d48f45ccdc5a6510595b47fc47a272dd0d3a3ac98134d6a1dc63ba8d4e798d721c73907d11d7984e8ee8dd136990cff4d6bac55289c0e49ae755931c79241e63ea44ea239cbac7eb0ce38727d86311bb1ce41dd5c8b8d97d5685cc3d28e24f362731d0bea4e885e09a196ab62189263eae23a1f19c87dd7731f598d98e160bc21f4593ead76f7)))) (br 140 (br 135 (k 7 12 0x15ede44b63e8c231f2bdadbc6ba21efd57da3756e6f7e0b2a2de8c9711eb2f560ad9cf4e8bc56fb361e089e9d081fd9bebdc6686679d733981e97e97875ee655bc14fec8f3ccf6f1a85f2e2ceaf9d630d7b98d758cfa27a1e68a0664cb2fef8c53cd5b999dc42cb761fb0670ea8de46776e09c30cdb1) (br 139 (br 103 (k 7 12 0x11fbfba3ed670998afdd00eb3861803a18760b970cada061de3543e477131fd96c01c61e19450bc7c96ffe6f95edc66881ab6755c05b7af167099f7fec1e917fb33fc65b9846cefe78fea15b733944dcdfcfe9aae34b712cdf2fdaf3c79c8af37a23ed5848b37c92d7718ddeb1) (k 9 14 0x4796aad406bbfbe9bed1ea6dcff1cada21a9c8f855d35da2376a72113d320744f4daff8738f1bb5391f05f1e01d0bc7885e3ce48febcc3d8f3fe5da82df4df68fea7342d77155ccf6eb7e3ffc7710bdbf1e47bd390396fbe1f464e7072cd750596e871fed74ff313dfb261e9cc3a225fd33fe1b51cd9e899c9a65f385c1cc3b6672f8f184c39c513555d1edffc3b30c8f35672f1bd13916db8bc2d8f90d47386ce0e352f391fd66b1105ed96fc349745ed3d6e71e0bf2d5e5791293cea2f8f6b69d105f1e793a913ad4928a75d65f0bae644f2920be4aae17bc85f27ee88018bf26176f8174068b44c8c4be3dae8398a08f51c989d0f86a47c2e5d92f718510d7d355c745325c7e733b48d4e8e7e59f1eccd66b8f0aebda9e9b58f64d18672678c7cc69cfa22d636a24798f3cb51ea4d13913bc67dad56c4fb18f3877991339570573b195a6675a8ceab845c8fd8af22637a7688339cc62f10392463faed)) (k 8 13 0x35c5178d7163c6b8ad40bcf55c50c459ed3cd8dda497561bb09fffcfbeaf457b79269ec46231971fe818de546de8ea6c1beaacc62f30a8581392d7689249dbfc47f5d5c71453630855f3b1eb7e8cd519f6b7f1f24de6d0b6fcaf1f537415daa9545ce479aee3ff2f5f223fc49391bffe8bd06b9347fd59146bd51659b382dbb0ffc03bdbb3eec9ff7a6ce66d391eff857fe44159ec9ff1cd15fe5))) (br 146 (k 9 14 0x7fb957cff72a7c2ca7d893fffde3c2b31afff886635a37936263ffef448a0fa4b1f61931b89eb6362ffee37b48e6c7093b4339b30f7551e0b17c36fff3ed4c63ff1b50c5bc7b8dca04f6b1b1efcc298597bb8638ffc63a46ec26fd1898de3d0bf77e38bd57cd231971bb9b55dc65eae9189ea5c27ae105ec4e7a42fea757a1351efbeb2e4c3377cee63962f9305eb3aa3105edd5cb8adeffcf911b9cf080cea89612362de3118e123d20df7e445227d8f308f8a443d979f6f87a8c43146a615a386661187e9e73222b06a8e38bd97158adecf9a4afb88c7aaf95bff9b1ac3e19361f72ed56f3fd4ea06f55bcfe9358d85e74117941c63199259ba28c5a1b4f8dc3f4f71686c1fa40db1916683e37a7a8c6d714a24421b7ff1bb1a59b46f41acbd1b780f8217b77940fee11007b7f797c11bf76a375d4dd465fac28c1ff1108eaf3c64308bb879986bb6e7aba46a978d5cc8f59f0876e6fb30f2dd2d19fe470cdab27) (br 135 (k 8 12 0x3ec7558fa2ae8f6ec4828a8ce6729ab9feb58dcd5cdafb93b0ae6ed5cdac9d9ab5efcd66ae7de0e73abbb546b7b777a3bee9dc495e1d6fcc7f75608f7d1478e8a65bc388cdf58031ecf688f66514625a5fdfce328988ebf728aca4c5579777118919dc446633b149f5f6f5410efac4dfb9f52764ed4a312eefbf9fec2dbd460f59bbfea37ee7d58f0e6c7ddb34a90d85c44dabd48bd19f8718dbfd9cc1b59d239ac9e91d5560cadfdf79f) (k 9 14 0x4f88cb44b9b3386acd9cd911abcd2db57663d3548b79f08a88ccdf2ab0a4579c56ccdc53946ecebe3555cfd3ffc45361353dcc0a6bf7ee714d910458cf7fc4e7fa86d5bd5567a6d3fde97c15eab99b8a4456212e45913569e103224cb6b67c27ff5b7999c6b924c928d7c33c9466f9748ac2233396bb9f51ab5dcc1917b4daee78ce66d8804e31a7b6898da98f9b107b8db689ae9198dd562b1f35f6f51ac06a2d723dbb9b106dae907779ee9af8a1cf1a998dd67633ce6ab374a38faebb9e70ee2758fd77372b31a689e51fac01b99a68e73ed1f3e6b479a86515a68e36ffe37072fa1cb7a23036ae6c8c0dabd123dbb50d5cc49aee7d7683ed9a79e6d3490e4e8fb2e9ecc9e44b6ddde6d7b1689e48a3af5ae33ecfb227a6e1da86f0bb7d24663e7d6f7)))))) (br 122 (br 89 (br 143 (br 99 (k 7 10 0x1cba9b4ea24da4b8e446bd223ea6b5d88fac12bcda843953093a92e3912a12cdfd7a4051d353f5e915f57b3684f580e13d7766d2beb0468231c6fc714d6e93f4251fadb348b59c7d1cc447cb23db0d8d54df33d786c2e67aec26a30e56b03177e068f438d64b8e5a1fd34359d768f4a9f7) (k 9 14 0x1536959b4f6c468dcdf33fd6d2f33c6fbe756e94d2c56ced85e13827e9ff9413a79ec1a8f2ff78438afb4646d2b850bf1a6840dbe67faea17ed3742bef9aba599dbaf1ec678d3ad78929cc66bb112ea0ef69ba9cad0e53b0e41376b5d5199dba29f4a0605df1b213cc4606438cf50efd2960506e7b18cf530e73b6d7b38fde888f1795ccf6ebaa1c0bd59bac46267bf18f295c67b333dbac50e209520db085597b727319dfa8cfb62f53958f6a7ee725b210c8bd4cb75e3481ed8bdde1b709656dccc2fc62dbbb73bb343cf43c709cac2a1b04a7659eba93434df678cb4dc6a64775a3dd19d4f6051069eac693d66a84dd336d3c2313d3ca805625745ba0bb429ab44ee396d795220c56dd91cfd621036afe8873782ac9cbc2bc9a556825ee8ad789657ae38dc544baf12c2f4dd64f6c2dc6da32e391c6aa4711ee8bb46afc747bb5)) (br 135 (k 9 13 0x23007868c15082f69210a6fd1a9887bacf3572ee185620c9aab159bf2bb0e1421f4e7b308c0fcd6c85c62a7ddb8af73fd05a2d4b33e6819cdbbcafdc6791a98cf56ccdf585715bbd782f2b9beb3f5f6d55d977af9c1ce2b35839abfe7b03ffbe8993397e17597bbccef7b9acfb3fa063fea9787ff7b59adec7f6b2f32c0a2d438fb5bca6e8185f8de3def7f2069e6a1c35ea57a3aa3f958addebc43eb2f838c66c653eb1ae086745acba2bcbf237e5d02f4386ebcb7f0484409e6f7dc12ac77a253f59af9d380a51cf220704dcd88904dbabf241178246fa7b814d6dd5bfa06318bf01a57cf8344826317e82d5342b845895f3d50499f1c13d4826a8e135068b5f5df9fa8e0ef220bbf62134d583442fd606974abbc2e0f357760bf77a22cabf98af2c9e35d47b4c5b82fcca95f8c56e64ed6c45cecf32e89a5aa955e6f6697547efadeed) (k 9 14 0x1f8e2619de8fffd3cc776371bf1d4f69da133fc96f4ff6a9d5fef4bc472acf763e5b09ed0abab39d76bd0b4375a5769b45affce0308647852ff693bbe644233d31ff1ada577073801faaffd3aec2dbbfd1f2ec838c3ebfca331cdca14fb696ffe2980fccd576237a5d8d4f5771c076fa3d63e5d9cd774e6ef1ce9fed76571bfd2ea73dde1a62da740fec34f9bd395ceee89a424bb081db785ca7a4390e1da79fa68ad07ab7ec6fa7ffc8d71c2de7a5d4e68f1cd6917a116b1056f3bb1fce313d5da9d1e395a60ab4ebb3d23d37fc85ccf5323d35194e35d17aecae8f5f02998875ad47a3d0185d3fd0316bd1767ab7c88e0b4cf2826940c2fded7d1c62ed97d4eabb2ec0b91e39b175a2f4487a31d1bb1229eed58a629d0331dd9ed1eb1f6f7))) (br 83 (br 143 (br 135 (k 7 11 0xb645d77eef1a85f8fde3491eef0d88f1fbd48b623c293d7799d3fbebba24ecb71ccc21c8f7ea41303b6c13d9d4862b7a719eccea962db3a220db6e2db72dd1da728df778c6dfde3dd12f561b3d96f684b6fd0e259334b78af4679482c76679baa50e056799f1c5733c7b5e53c36f6caf15c874716d3496dda9147b6ca22b8d0af5e1785a1f1b1) (k 9 15 0x8e33e3d392e53c7562b15832cd18e29de3e8c561fa780b15244565a5b3ed83e8b4e56632c38aa3715eb6779174b8a12d9a6745c4f16c1c7799d176cf78e7217ca54c52cc5b5621cf6200a864af8cf7d951352b041f37ee1d7508fa3e6753368c511bf44df512abef60d51ee6780b9c439f24cf2a326c6fb71be58dc152c64776f9f6e38390f8d3289cb301677a5c737ee5386f9e6b9ba5a11aad9cbd10b18a0fa7c197b5b6e33dbd127a40cdb12f1ae218b4cdc586d6c4b7a19635e096f628cb6c9b5b8b66332dd0e5bafef1c0fab27c92ce9f74ccb2fd1fdc7eab6234361f19dec512c539cc667ba316d3ef46e1ec4fda1f564fa86c31df9bf775f1dd7e5c68a462178c6c370c3628eea48a561c9bf7c60d06f75f4615d10daf93bb)) (br 137 (k 8 13 0x53a95105687a7e7dc2f67158ad8f91bf63b49c0a470d0a6e9933367a221d49b05e6d7c4fa91331f31dda6570bd3e007ca9fe65fa20c937bb510e4bbbb97fc72b12f9337e99cdd4eb9c3115c9c365f8fbe14ceccf62870d32ba8863cc9c3174cbe6c681b63ccbe09f9882e632c4be6c29305174c671f7138ef243ebe8f87099193e13729b3953e27dfd11b53e4edcf21f017fdb49c26a29739a389d39b621b348da178e3a1cf3fe0fa312dcc6c6f70bc6d7e3c2f0bd9834981bdc051513e54fd136a7c4fbe9501ccd38adbae4f0d22a7db4c8db96ce549f991ce64cdd6c803abdd3567027e626c51c2a583a68f268e168815baa4d94434a21bdc5e02b76381f1551e4cdafc3) (br 155 (k 8 13 0x2483fe41b9e0d430be2ab118bf1c218fa3d870663d0d4c0ff337cfa6e2f73902ff4c56a6291e36a7af96c8723357370dd7a386c6ab06e5f704d6e2cff50de7c450ff2f30bc9fb60bda6573bd383e9f8f5f05fb73e4526adf76a4711896acd7735314d70581e38679f70292416645eac0e8bca6ffc3bf93aed6e13590dfdbf20536a411baa937588eea74b0cad8bd4d279b4ffd87a967547ee2339f55210e64dfe7bfcdf35f22b67ed63c39dc8edac46e52ab86c14f31b077f98974b7de9c01d2d5bb8ad889f0c6223b177da9f8f27) (br 149 (k 8 14 0x4ed857fe233f9570fb481f53d628fe13d247f5a7363510f2d2c39ce57e78cfd434cd47de4e6299d4f289ae6f489344d4e5194f7322ada4a9ee6ab8d7186fa5e63fffb81b86af0da31abb2f98a39e566c9e91c80431ec6dd1da6bf25e48f2c8b25e4902bf95124fe14cc99bffe5145ccd55fd44ce61309c7b1d13509a2d3ffcf852098562312b23bd2dfc8e6a4d8dc159ecfb4260537b69f16c4cbf62ee66c263bb7b60997ee66d571a4dd38e71437f36f1fd8476c6f9b3cb6db74c0a2a6a6db64525a8e3c5cb74f10e33d88c4293e7c39ccc5dccdb69b4d26c26f627f9c5a7159f48cda144f86258ccdce6eeb65b4d0ef21ff37f9ec7c9cd6cb6966ff3d9f684577fb0a28c53dbbf59f8f27) (k 8 15 0x4f4857454ffe7f89a7e9e2f8bee62f2b8abb1d10d98b4893446ca2351b55f7c375fe986ccf440aceab88757eefe1c56cf33f48db446fafd8ada4730e38a60d94e4c706f7e92678f92638a3c3a1bfe93383e67aa33ed2473c609b8d6dcfeda657399255724e3a24912557e1c01a897dcd6fec73b70e9c479219f1fec8f0e9cdfff73486c4ff3a24c1bd21b49398e0671f71ccc95c00667989d38544e882a8b27db8785e482ab995199897c98a4c5dcc9bffe501c2ebf5dd5863b46e38c4210a46eafe064df7318fc38c4fd77562ba70cd589e159b8e00673cba709eff0c3bf904e9e7f980e6219ee10ccf313a7363b9df9990de097e3fb27))))) (br 77 (br 143 (k 9 13 0x169768c9d93b4391e8e2944663ad15314a244518b8e7c1f11d385eac2ddfa08ae5d891c560fd3d1e76721491648c5ff876dd204ca86c11e8c689133948a429764063b345e815bac6c62f52ec345e336315f2a978a4063aa91b61c2974c661b1e15701991897c52286cf91463955d32ec88c4be8f76a07cacc6ecaf11bf8c76e903e7a8a46a4c7a88f1a19b1af126be5c0713215762114b51931c14d71df190fa0a525755f249224c70ff0fa453d5195e6791da4cfd600ecbf28c78535e662f736088de9054888e44d84644411ba46f93fa86c5a3e62390a85488dddf0e41288a9110559b18a0822dc9a3e9da27c511b22b8ef93e29b6a1c6ccf21c6d883bd9667aaeb2ff638e992232d0a7c9e391a2d0dd2438dddf75f) (br 123 (k 8 13 0x750fd6d57a45273afeb1463af18cde2d3944926ca7f33ae357fe1f61426d545249fcd8aa9157fe1a896538c377caadf6a375f1422c7c71045aea91e439ab5fcffc22511b8a4fabd07f2cab0d5660a6eada97ffc221b3fc4c8ab0354898a4dc5eb2e7511fdcc6ad98372e0506549b738b0c6dd26fdcd5945140bbbf873b86ed3289cab868f1a62e317a2698d00e14ccd8a3d436a21436ce293bb) (k 9 14 0x15bb19f441f579c31bbda3acb85724fe6ae20abafeaf43fff8daaf488cfe413fb6e92bdb54e19d4d7c1eaf42b3f8a64ff95e70e0ffda9eb2f14ea493fc4f77a690dd798ce9ae64452ff3172605134d3a9d62f382355587d7305cb2139eae496dcf624975532f766c223a951d4a911f6321892c417870fa858fa9b0887c23b69ebe15eeb61c9283173866fa4945ebb467be83583173b6f3249beebb57c0737c0e75171c4fb2d5c8c8f92df339cdd9479903e567315f4174c9cc662a93623c5ed30bf478be283e29230aebd347b7ce3aeae6e1f72cdd98cfd4350c2ed23f1b519e1f41ce16fa683b4456a45a28fc7cc03c34923f1af829ea638e873ab9855e4c7ff17c5fe68f1a310581f999f1e19bbb1e5b629a51e492fda64320e72ef6869d1c7cca2be196af23b0e23a239c18b9ce68fc6d46a08cabbe73352fdd8a25f95f1f240f97e8f3af38a6def7))) (br 92 (br 143 (k 8 12 0xc60acbcfeebef168e9914c8bebc2b5de0bfbc4386c7f70aebc75af3c95e3ef6e88d22254343abd8a10f44dfbe303eac3245a2afef6e7c272ec623127fd27c4efe03034f4cac10f4a9119dec5ea089462fa6f7a3e764511cdc9f7e75155756ec7685e8aa200c01c551ce47cf8ce5f8bc9dc78d144a73a7cc9766fba65d97a3f1f76a09d76d2ac8e2de9757a3ac72d9eda49d5d116c9da4045eb527d548e53aa1c9ccf8ec469df856698b5e1a726796cea57bf5e495bc71fb9b) (k 9 13 0x9c2731cfb71b49d893e13a7da8298bfe13eacc754117fab31864e1143ee6c9f16c9d88721ae673da37df4df78f970ee27c7442ccfb510e35266c6a1de3d78ef1dcffc974f9337e98e7b53e7f8544c9c6d7e6ba4dc304cd89777369ff4c579b145a8dcfea89f6a21d1c1356626d8e4ed2ee6e1ef8ea09f2e9360284dffacf9b436d1f7abf18260a847ff3eb3e4e116179f1653ed56caf6fad9b02785e8ade3ef1ef4094fd13190e7da85727e89b53ed4dace4799ccd486548744d85a1a861b9390fbb5da0cc50d36806771270ee24ed7198c2b51d53b9cb59f36bb835b7546215520da2ee27f8976a4fd30fa6bcd1c4e19bf79b5dd4413527b550fde3ded4365c87dcd8a237aa22ab0dbd77873fbe319b1fdd5b798e5364f8ae33946f7f44e69f6e3693b980bca9736c4391bed4f9b48a1b3fcc3cc53de368e31f4df78fbb)) (br 86 (br 137 (k 7 11 0x395cc1386f33deeed718a21a28ef86e7635f920eed96bd47bc9f187d563d383d4479315c36fcf685217bbe36a0d1bf13a245dd7c0839b726775ba4ce136eac7313a1c34e64c6cb4b3adeb3e4ec5f3b8a3bac7273c73fc1bdc4556cf87a44713ab67b104c05ef09fa62fc7be9be1b9fa9b) (br 143 (k 9 14 0xb487158b73e391cfe56dcda67db17cc7ddb4cfb71d8b65b8eda8d98d6fba061b93232d7f10e8e77465a964316e289b733d69dd1fbc773bc5bee57467affe99e6e2fa37f169dd183bfbb6adc74b8f0a44cd688530cd93e1b5f1b96b037f18f0e077c7dd2b32d1d193e6ac6dfb8bfb4cf33d8969448e8ad53ededefe91ab189da92778c416e374d545358dbdf14edcb6f4b6c63c9c5a462fd7898eed4626cbf2e579196899dcdaee1322be2d631c45f978ec62135f7f18e7c46d485c4d6d7d2c43852d42b1abfaa2597e38d58cb6bedc27e3b25bd27ef16d8e7c276e89d118bb8c44d4fbbb7b6c66352d47d47133636c73713035a4c7542647da638b88d1c4c88711b87a4639b499c0c0dd50248e8ad912bafef8c4ee4f84cb7dcf48af8dd8ef8c5fc3177c6b61356c896fbafa5c7f5) (k 8 10 0x2f2236af8dbff946fcc769386e5fd239b72ff59f0dbdd7c8a292db12718823d77e8fdcd8ac4e2db715aff59f0efd4b64fb41f7bf53bb136759f8f970444fcc22be3bb693e3168d44facf84ed221c4d3bea4357b136139b5fe6d63eebe472bfa9d628b65f9c3a1cb938d3bf2bccf8e3f73617d8facfef8624eee3ab34d86937ca2fb3b18c5a4df79210e93193836459c63ee274bebb4271dd9a25b7fed9facfc7bd))) (br 137 (k 8 12 0x85344367c1ce73bcf82bd5db86d56de7c2b51dc9dab2395bba58f3c3b75b5885158cf8fdf38dd7a7ca679f469c5c9d113efeee6549b27c9fe1c05210858b5039b3495cfbf86c11071f1e9ad9f0d8dee7a609d58281564f1f5afbc27f575696056af4411d21f4727d455b7dbcc1f4f807110213730fcff0e09a9c45ca6c2a362204d33efe0d150c77c88018d4782462524d1f7cdc9338053e726e671b6f8dee169cb94e51486eec911e239cd47c4b89c1779f595f) (k 8 14 0x1a57c27620da28ae7ffc520996426a4da7d596db58938ce8ad4cebe37dc5f09d885f73ceda37de3e5c17b754ebe6a09f9ed1acf84389a910e778e26d4daefccd8e7dc5fceda17cd7bc917c27e654352717cd7bcf8e7fe053bf31673e9371e130b64e14438d24e4d48ef1f39b0dffd3e1c949bf75f3391da426abd2f6c9c458fdcd8dc4e399f6bbef45f1582c715b717cf7d3c5b6a14571df5b5fee7211e5663be7a6112691f477dec372a0de4f7f09aa21bbfdd7c470a1fc9a93be7362d36851fc9f49eebed4a25a1b6a539e8380e5a3bc5a3e980e5aa31e5786fb86c557c5a08af93470e22fe7efdbd2511b0c96b5148a498da15a8a26a9a9f1ed7dbdf16de98c79381))))))) (br 123 (k 8 13 0x4de8c6255834e64d48f4a47c139f66f69b71aea9785bcc02524c698b798a4049a2e1686f31313dc823ede9493b6b75571429ae448796cad42675cbcabee7205688db9bd17225f6259b8ff7da2289c761307314244cd7e0d9aa8c1106289848b06e38ec6a4b1ab9d15bdc5a16f9fd0e41bc3eefd6bf314c62558d4370c3436e64d4e902f6fd709cf2d36e0dfe629c8c2272f0d2294ef797984b437bc7872d46a270abdf843477f7a3d6d1c66fbde3d8f1a9af0c365c4e6c0d438a47938d5da87ad63d6f3069ad1fcce66c9b1) (br 91 (k 8 14 0x271ea9d4426a2430d1349a7ee069e61948a8f93eb077b7034ab4e784e1768fa350b1a8e6b35be9335939b168ae8f51145a94911e859b2393b7849ce054769d6d323c6fa2c54e671e588a8c4f6194eb2704ef4c42a7ade164ee7220ab7291882e9c8f6bbd92290cfa7b9356efe6c5cd394f2435a1d5cfa67c10d50a8c9ce7a605fbc68fa6bae6fbff8a43e35490fe716ed0dfcd36a1c2ab4ce4c88533d1f04a3ed27034d64d89b5ab9a83748872adc438fa4d49bea22855d60d37bfed3245bb441b91474b4ca32428e9699a8d6084e4e72396edee12f0cb768daf49713ef9c89dcd70aeb09c7be9b39) (br 103 (k 9 14 0x26764d677094513efc276b778f44c20b261bc58addd1723ed76413f784f5bf9ac049db84e3defa7be7622cb847beb9353d4e520b0bafbcd728e2facd68e49e5258fb8f693afbc62f0cd57223f3f4eb6ef41309f5f78a7756e21daeb521f68ba82e697dc764cd293ca691b82c3358fdffc2669536b9a4afca39447d72b5a9771de894a03b0c3984c217d3b7276d6ac478d014d52d477c4b27dc6bff0fbae4d4eef228d77bdae9db958adab808344f4f709a9cf390afafdb4444e021312d8c577cff3549c61c5c75c5f5c9fbe08ff2a1d3c3443da70529c163bfc4e3f940a3da71a9b94fd76a8e46afd9fe9c53cbfe23e9c74d4f824cfb791eb5055ba91abe4093eb1cbfe05358e1abc1df3d069aba6224fb87553fe29264762f863761056b8177c864f591e2f30f530d3cb9010a544315d7796f984589c69ef38743154d62bb8b9adefa79720245acbb1) (k 8 15 0x310480fbc8e0123edf7b94e87f99ce0530367ed0e99c9e98063c8f0bad323e2f81e908f3818bf2c825ced0e40c50df7e3ee31450e978c4a88ec44e194944d2ea623453b1138a07217cb1978118435ff4e6901ea004680688508544e69c8fd4e8321d5397fab872042b808d27df5845a72bea35de501d9b5ad0ecdbef0bd175f778ae19c84befc7384df8558ce569bf1cc56223efc378766d167a0fbfa3f529cf7fc167e9bfda37e5fafc8972ac6d71d89398432ac33d47249ff0e4bc397f8392fc4688395a5e478dc6084ab9347ea1347ff0b496b286829202803b11f77a185eb3ab81bbbf19ce732d8c876fcdc6bf5d678e3ca1cdd1d88a2dc1f56d10dc6720177e221fea5fb7bb5))))))))
set_option maxHeartbeats 0 in
private theorem tree2 : ClosedState 218 (0x2000000000000000000000000200400000000000000000000000000,0x2a809ff100000000000000000000000000) :=
 (br 125 (br 89 (br 99 (k 9 16 0x6319ee9a9e474bac6ba7b9f28a794f864bae5c4a822cbd9cc6ad80b6fe7ca2555b12e03860fe4f1eccf0cf10fe7dc07e19f686f1d20feaa53f59f65d16f5e59ae0fc31bdece6965c07339d92d1f3781eeaad7058f95a6571bd6dac0b4aedfcd6f94e53d928f6e56ba6d03c2f38b5b416dfcd6cae379283d6f58941f6d0f3944ad34dc7de3c33c782d2c7072a62b99f9ba407bd934e7ea11f9640eec211189cb2bcdd8f7bcf0552511c4b763f387e049edbc553498a52552177b638f02768168cc42e2e9b9ab54c4b3123d1e3cf0b59a1cf348e273825fb769bdc825c4432dcf5dba63bf27896cf5dba6d7434ddc1a78d0d2a6dacb4d239bba4778f53d8e785733e9e8f4bb6040174c6723ed031e6b8e985553cae32ccbcf5d818f368fd8c69154465a47cf1e043f72798e3d4ffd0ae4d34da1f474307c53822423c6636d5a1e03ee010b359dc0ba6728080301421633c0ba62a90cd7a4069e347feb19f4fda29f05dc0dba7) (br 91 (br 151 (k 8 14 0x13b34301c6953dd7ecabc4ef4c5b9721d912d6fd93a6277a6214132907349893813abdb95417bba690f8a7ff8ff43a5d60849e4a1f16b487cafdc53c4e1682fd95789c7ca80fd7f582f73843a442b71c8e15cb279a64ec46590a385da787fc1734b4c9caa0bd29e578281710944b9421c4535102e2710b24f10bd932bf7da056382af7ae73ab13f4ef9cc852a7ba03bb98905e853f) (k 9 14 0x8f51035d317633b4afcf46091e02927d135de24f374168ba7ac675ded378b425872a6b7570479d09e237a1b9861fd0816fe8c6ffb7b0e54f05a9bc43eae9e2f20cad530b54d0ee186f1086c1fb168fe907c3da605311afce70273aec694213041397b46724f3db7d12b80d5608ae80a2674f5de6ae49fac7778bd80feef1318203bc44643b8629bc43fb8170c1ec5a65701cef9c77ced30ce0be20e5a3e0b2d6f8f08f743d8ab4c28077b3bb4c21ff839c23ee579cddd1962df4794d2dd07cd3df38cfdf684d970676864ffde0c6bccebb59abbc5ded1ffbc35582233ec3c79d5d96cfa4660aebe23cb782768fd895c791f1d47c4b678d2f79f6bd1d738dc67e6b05cddab853b23e05dbe20503e5d41466e829fb12a0f8ea0e1ec2864ddd91ff1117174e53c8fc1620fb30e971887da5a6697b7a053702e5934696e478534ed37e78d26e27b3223cb249f9fbeb27)) (br 83 (k 9 14 0x32a7928c59e1cc30e548721e4ae999e24f53c43b37133ca3fd9e6bae9a9e03e42151cdc4c80f1f691a69e321fb7eb6e9a1eab4e792980b0ee185d0f268ffa78d29f6cae5b2d95c1a0d0f25e51e821da6fcf5c41f1edbf95ae8e50f250d5baba0fbf3a5084d0f69c74f1e017c996a7db76378ded914f63040a67a7fc47a9e15b44b8d2c53c2e7a23dbb8540377cf5d99ed742e834c4da85ec31f247da1e050d5109a699ecfdf4c784c2cc12a15d8dbb4437e7db4a04d29b88da1fa10dff61fd2f69a64a25b69849e6792db0d15f4c9e24f2b04cf512686adf7a7938bb1554f1bba4c5283f74c9424fa79529dd40e73dd30e9e782c79d529508f0a96cf45eca7b7e7da3d4f620cf3dd30173e3dec35d74d4f82344379a780b1e1d96e0a05f34f4b1b82817498e7db0c929bec6d3130d5b12a2d7e13af0426e24d328f2b825aee761ca937133c4ce06014e457134ba210e78d74c51638f191d3478c95c4e9fb81) (br 79 (k 9 15 0x11c05578170c83c96ae95d176320173d2ba876b84b764b0f7a995d324e0976325a665702872690a574055a570b4ccafb44a29e148cae8654f2bc1ce0c8cf4f09a50d5608659ccea46e8ca96995d34a18cad9995dbc3332231c9bc2ba74d2872cc6f236fd1c66735e1bc4b0f491930e4d5f484bd746154c5a1cb3578cf084b195a4c2b84eec642ed13b470a4763ba1904c72669c052232570163c9453118b12c732d93c2ba6839675f9c09caa71901ed745373693c74c88d20f7f0e06c63c93c5db5d14f2a9914b4913483e3fc0c8f193943ca4190a474e299a568a6148fbc1112dd1c9cade946fd030e72cf41a6871c864963e5a577847cb74c1181737caa6400bcaa66aea3d715d81c6088ced097c89693c324ade1103da693defda572bcaf6f6d2a188c4c8c52c114faf26db1e50b8c52c111e32c795ec081c5dc07b4f78f0258bba513447eab5e299a5682fbc8e327) (k 7 10 0x2e987ee54b990ae69c6444ae534b3d4f8234b6efcd2a7a5de9be9d8d93f6244a92e7b0bb04692e29ef4084774d4f2a5d1890b49e69f0434ed7a46d8cf1cd2dc320d56096c467e665703da48f019371f7))))) (br 135 (br 134 (br 124 (k 8 13 0x637318c483fd4152c827dae2728fdb43c3f973214def1f7ddd8fd6f14ff66f3c867363cb1491ee70d357637e2c7b8e65d4434d1b28664fbbbc221948f8cb634b7a19be7942a2e1cd9a177cbd20f286415ccc6362c49ac147ef61f47c82971279fb4a3ceb39b780304f9eae6cbb79729e9fc342578e553ac94d62e9460e3358a5ac971b68f4ff9859d6e641018f413f7abb7e6f54376186374b37f7605cf0281e550f69767f4f) (k 8 13 0x982cf67c279e39449ec31990193fab9079fec28cb08bb6427cf3b340545fcc71aacd108941ec2cdce156b1f8f66e18e66cf66b3f437cd3f1ce7c7e73370c3c29a9079860cf2735387f633b350c3f1b7b8e144fdb1b02e5d486c36979f7bea0e733301c6758f5ec0f3dbf47b6661211cdedbf3984df0e3ed06417ba9c3f3ecc6330ec2fbc0a867b21b1725c9bcd49deaef3ba9e1da9814a76712b1b5e5b704996152e383f0a3dfcc730bd7f0cea9466ea39eb0aa51708f4b7bf998bb99b1030a696f7c3b02f91206dcd4f38cf06ab86c6769f37af67bde52a11492852f5983aff9e5c321997854857f1f)) (br 124 (br 107 (k 7 12 0xd6325741feb4d02e8ce929c61f929a4a719522633198d34cf703f4ee50487cba19ee1f9e466654c85ec698c25e3368fc4bc7ab2a86f520fa5bb1646595fb993de478caec891c24cb751f2e95e6630d06837c61bef25d5954122233c5d1223ab0b8678d6bd5df32c1569cf623911bbc8bd0e2790f9e8cf45e381e1244ba5443b863c8fbed49d52dd9b) (br 91 (k 7 12 0x3de65baeacaabb03ed8fa2692d9a23dd11bb886fa95044d835511cb813bb366d1e509b593c3b89523ed0a9b47ef04cae232b1f0c6933c4ed37961ca6a4f36cc72a912c8ed39e59261083da7c9359f6cbb08cba7907c1d5cbbea543cc1593952fdcceb07c8ede5d8bb2257182254955efbb3694533644b0a0f83fd7f0c11ea1e237537a9253f) (k 9 14 0xfcc201f723ca753279903e654f8254593dbba5631f4a7b7131bb744fc82be2e4a016d7b23170be52ce51a60b79834e29fabf7320289a5949bf29c0b7cfb66b12dbe15861525b329e778f11fe52f5db1bc326ed605291e25aec65982b05dd2e3a223813b92d9864ea97acdf26bc8a50d2c8e955dcc9f86fa21be8997ded8a25982517b11cfc8954a30990552865980f32114a176aa242a0684f467e0d17cd044ff74438f77e04c1d51e889ff5c75e6a95e27458c53ebc16863f2e8995309b81e1b8509a9f30c097de5422f35edc34fc6fd7813aa446fd9a6ee9f22f9a4765b2d9f6f65a42655484aa27bf1f0c30fbea6f8ec2b2e151bf74fa1fd7b1ef8b04ca56e9e62fe75a688f8cd2dfbcb7219e5b9de3e89add082ccce6b7718906b58d3e54b1a30ab1a88575854b03c52c3f6058e0d34bef5b311cdf63f3a402cb23b0effec5e78c22ac69a37e3f2a6fc164bf74608fbdf8fc365c4a2662e4a37471fd3ca98bb577f5dd9b))) (br 139 (k 8 13 0xe54ec4f995b6e2513e673b1adfb0d86f96056e9be766c7064247c09669cdab83cc62738266e1c7da1078c6b8385cba51338aed70613438e320c1b8c13debe664668e1554b51e66b25290e7ac6e1a5db8867bf472ba1b9b0f8dfb9b303eee2dfb77f20fd86dadee0bdb1fd0ce6cca294470a663d4aef33d3e33abb7e190c92ace7d64cdfa0ca21a640b0782d577935c7cb32dedb0968b593dfd220c1f8c2907e31b85c37be36a1c7e2bb58570ffa4a41faf98fe8e0f29c664378b20879ae182c7ea6da3) (br 149 (k 8 12 0x47230096e8fe8840573f38e96f63db691803b4fe432d81a7b7015fc1b3f6b46a47c41bd8675e3eebb60b32ebcb6f7abc2aaf1667bbcce4b35777eb419b1cd67b3e0ba89ac67cd67a918e5500e3e5a634decc172e955b4be7a40cc527f5f6d06348f8fc694b51dbcca80f0af5e73e393f54afdf1bf20f2dd601da9e2387974a9beeaae6a24c7515ddeaf4bdb367511a939999cd6a8a4bb07a7191) (k 9 14 0x42fd4711ba9ec830f2200bf8447794f11f28cf27b1e4d81da3e3de6c0f37fc82c0b15d46defbfcf855458c8ec3f6cc172337acc67b151fde468d7aa2a6e0f498d6c7e155b47a503ccc3d955b4b5e2523c9a4af63d77481f3b29c7edeb176634d4eca9a4d69af60c953545dc6360c16d76452f50f6027ed65b0396c8a5467bd5e06ea8ac18279d6f59989a60bbdc46b63d55b01cac762f49b3dec204f7f39b16bab4db19c4f088da6db1eb19d1ba98cea466c88cef6376737a5281e0d1bdd30236c55be6ebdaf48d71f6b3a3bf1ec7fea0fecd67160f05baa3221f415fc37738639f93f463e2ae0b2594c22dc836b1ff231f3418e797adff483fbed4c7f024dc14f8b27c6c3c169f6a8cd3ebf838fe29fd8ff5106fe2590695af39455ed607c198c4d363fcfb58b6e578560dad9e901ff2961b0f12cd21fac29fe47cfd1efc331f8663f368323d41f8a7f9d63e8c16134333a23719e4cde1999b0dfb6dcb687d66b1aa6f18fef2360f4d3a9))))) (br 91 (br 151 (br 149 (k 7 11 0x2bc6d3ec631f507ec7d53f2aea93e163f3dfae4ab8e28cd07f37d4cb43a412ce5d72e380fff750de93aab4e9e06c7f96fe7536a0d0c73a9083e5397a4755a0b9a74f2e9506fb94fd21b8e370aa3d5e6d9d3ecc2a3d32a6d449f8f164c3f1a768fe0b186633eaadd44adb) (k 9 13 0x248ef7d9063e108f87925f61f4a2107e843c929425c63f8a1bafa3e0b363fa7ff8b40a236cbfe0c3f53c3c2620d644e4a9e941742e0d8c4c7374cc7e1b0f8783f8b921f4a24bf89ea20c8324f0ae941683ad7fb4957188305518b3245ed20c2a2f1a6906e4f16648ea96eccb53cddf769254864cde93ec144163bb4620d4c3e919fce21f4fccf5c1fd41f0b27d512b048643259f0710cdc1b1e93ec1fb1a3bb14c67ae0f10e12462c830380eff0767dd3fa87d82836e90c15eab042e7c830bc7a4ba5d95741907ba132ae6983055b8b363f374fb3ff50ef4972dd8a683048d8bd38d8a911ea2946916836333a198e3b0da7d67ecc711edae1b4fa512e302e12793e94afd73492e37d05d4abe987e570deb8f7f27e30da5bb31906f78aa1f8ae9f7b07fef20e550fdeceaaf795cf7a0f1a7c38881855bb321b4f9e9ad238385b3eccceda0396cfa5057da36699f164c755330b259f1192cfedf7)) (br 103 (br 139 (k 8 12 0x6b893c1b0c2bfbc232feb8cd643feb927bde246767bc891de17f5f2d3e1e4f8fb9d1e943a6250e75beac846a4f7a5823fb29f7d592feb84216831a3b21683d725e4f08c49283c695c5bbde9bbc1e4b2f2ac509c5abfbc682c62d29f2fbeb1eb91c4a40f9752e248e28793c4b8d1f672f5e55bb0eca12557d11838dde97f4ebc7a6573d333e0bacb31a7d315c59ef0767578674fd30767ec85d74f5723bd8f7a567593) (k 9 14 0x1b94f15fde493ec9743a78bb5fdec47bc6887d55e9bdfaebe1efd71d41d67c405d75f8a3a8bfa4dde6931f14b107e225071ee9ce2c97c33d2f7fe48d7b91babcdfe27a0d6bafc50eb9872e9d7de6bafddf27925765d8eb4f072e9d4570a6b324d34ff137799a591965d05d1f7dfbeec29b5df4f78ba7b10966963967531e99233d89274d3cd2ea4b349bd4f62e991d99d7bd2a3317416be052ee1976fac43ff50599b79e9bded6151629b3d27a619e9752b4f7a4c01f2d77d4ea1f07dfb3ae5957c503dc82c3e3c83d09fe7ffd87e0c28137b39d77d7c4378fba842a7f5af7a0ff87f64307a10a3fc58cf2aaecffa91af84c5425156f35c2b9529eab81e86edf46f248de5d95467b79d4cd92545f53cddfbbb1678855bc0a252bddc1b1971d458fc2ec1f4c31743f00fa61dc835d05f40ec773a47f5df55217e09a69e21128ecc3071d77797c5c9f10d77f33ea1d5598f82a26ffd60bd9f)) (br 79 (k 9 15 0x4a620aed38a149e20e6324a8ebcd70e666f6d31322e57c23b4f692482d74fb4769ffbd209170799c1db441ff4522b3fb1850ccedcce141c92d6c6676f8b1fc45deb630df0c1ed3003f05c556ba07b4d1745954c67f7882b06d6dea449d647796f22ade3ff63ca1a75e19ae2c3319f556b2e85feaa377556645d76bb919b5c2bafaa900eff3681e7bff4215d48205b5a13769892d3bb085a6d74fd3e209c120a558a1d41db4a89d05decf8426ff4c57634f86bb1e9318789696099cd28fe53e5d04be53e5d12bdcab144a6bf784263acae0a6f73f2a872e7d6b24c0a6207b4e3081ffb79ac2fe9f4e7ed814e7faaae25a0f293d38332232172aec4c64d64a66e3098b94ab144f38cb799c2ce72672dd8ced01e4214b45cb7848f4edc12e4d75b83174cfb5d31aec5926b6832d8989f8abb1e9cfdb02beb24f27730c132ec4cbbf67a3e859999dad3faec663954662e9115778c9fb6321e37a7cd3e5762632a4625d8997627e7384f689562aef1a569f7) (br 71 (k 8 13 0x3a82caa2be20ae5ded954558809ad25048bf4c576f6d2192c95f0284d0ee437bd86fff03b4de8b20fb30f4a8490c999d66380742638e418f85f11359eff55d0bed745501f576286bb6379386130f69b1e52aecf86ff4c5c4d767cc64bed0bb3e69dd8af17d29e42507ce6eb3c55dacfa62d455d8695c4a212d8a0b52975aecfcaa6b08c5e30bf0c25a495bedf7) (k 9 14 0x52e9892957e5c09bdd683255789e97e18be1e1e23ecc8c836362a794ea165089542ba83f89d557e7c9f068c9f98e0c2663794733ac1a16fa69f3d3d664bb1ad0a29e9f2998770c4fdd9ae1b14077a6c69f321e20d8f5dc9e72a7eec7d03b19913525d898624f589f9542e93594bdc37bc4d5135b128aa137b03e7fcaa962afcb8cc7b7d9ef2c8f851161ae44178c50f6237a4a2adaff29061a25e303d8c7b9540fe4f8a1f9d55adef764b9038967e0ffd375566b40f6bc63952ececb3714aa3ed4de22193553ecfeb50bdc1993587fef093d8ccc6f17a4c6233f0fb6659e9974f129999e253877205a99f6847de72eb2f48f78b33093f5bd93ee0387c1f128dca7a41e4885f74f198597d0bca0281796550564a5dcab306096552ccb94f377868c977730cbb0fe56204e1f551c9ec6ddf156f943f433fc928bc9e53c9a5975f12ccc7e9c411fa67ed683530fd07e419139c47819913f23c9b5b88db2647a65d270ee1914345ac607ce60cc9f61fb61e0de1a644c265dfb1d559867585d831f05b58692ae318f5a0ccc5d3dda657))))) (br 99 (br 143 (br 101 (k 6 10 0x15e1d45d795fbf2416260b13bb1d5bace29376793be23e711f3e926f74447e70a6168f9d77462865e931bb176ce8f449f7) (br 98 (k 6 9 0x1dc692aabcbb0171a6c1372dd5710d84d8236ec5518d346c9f08e090455bb1ae98923403e73625b3c5229198b781af649368b1f1735cbb1b4f) (k 9 15 0xbb0dfd3e497704698c2797634d88fbbee11f3e2e3a776338367f1727c29e3e74fd11b8f184c5c6bd98ba3e298ba3cdc985cbb4f9766c9fc5c4707d103d1cdc7ef867d2f6ee47a9e6c991dd40b1e6d69a78c73c03e2ea7cfdbd63783cee37ed8e673d3171ecd32ee9c4b7b1f17a8f4348fb4c5c5dd18f8a0aa67aedd322aee3fba313f8b8551bd3cb61b3dc96ba27c2ae2e8f04f38356f3d3ed777c476dd9e6fb7e268f9f586eb77372c4532fb8278bbdb79f09adf3dfc078ae6e43ef88f23f7dec6e48a2371f146f6d2c1b23fbb73b9329d077f77a43def88f372462ea7bea3ed86f47c5cb71e6947e6e59dc36eed748ae986cdfb951edc7a9f9e3b2dd378371ea7b7728826d177f76c459765b348d698b79e0d9f10ef5eefb9766ba688376346c1b1ce9b62a89ad610beb2645d7a25d89fdf495db5d1ae989f8abb09f49d3be27f7d77dd346f89e937d77dc47ce9f6bb7e2d11a5163977ae69266c07989df4e59a73edc78379b248d20dbd206ddb1a7c3))) (br 159 (k 9 14 0xf82901c5ea498e0d8b2482629f81b928bbeb7afc4bb00cd2019749f319ae9a573180fb82ed85226417a9a77132b9b07ffe3d1ce91ff26398c81a090bade784214b67fb9049fee3e9bbb74c477fe9f248f4dc712609244defc415c268e6c591f586dee9c5dae96de2e521d899bee9f7154470ebf2e9bbb6218cdadf887a6e38f80bc5cd3365b7a1bbbd26d1b07dec91da73837a73d7614f51ff4cfc5d50d30cd86d1436db6c4d2cd54905a3c51324a289bd9ce33b58f8fc0d10ebc50dc5972d3aed9ac99b10daf5735de066b95dbc9ff0d236083186d23462d29283ae6eec920190cc40d2cb5e1e9379f4f0ffa57633c934cf8d7fe9fa2f63c40f51631fefe2f484c7b4d8f2434e2e7bdf137a05caa2edd9b249a759a67c860319dff24d33f4447df0df48b1c9fae47df866e293e8a1b4fb5e553687d3e8b0b8cb1f03c2e7cff4fc501f3f77bfdc36da0982c8187e39b8634e586c0f258fff8d26db73f5db8f) (br 103 (k 9 15 0x359a4078fb4e7678622c1a02f81e2faffed74ce6f1cd09fbbc16d6f674ea84c4b34e735fff93cb78b8de6fc9d57a6911e788da5e39e281a2eeb9d337c7debf278aa1bf740f393e485d5bb099ef3a98a9093f00e6badf8e935dfebb630c5dadb11896fc748ba7827be0f6dbe243ff42788f85027c91be5713125fcbbdf88f93e2dc5976fb24bf86f7d1bcfbba35e8a903dc8d5a79aa8f93e30f4834a134b7927a8a2c07453feb3e5d8ecb185974b65c45d7a135d8ba2a87e7552c86c31e9bf047acf6bbadd3189074d3c1ef7cd36f587b6237f2cf7a459ae6e10974f6255b6dfcb8f0e3fb82ed0851a25bc4d562ea7fbcb662fbea467df137b04d6e3c92b78b87eb0c4de31bbd501cfa02b38ddf3393c5c33a9ea634f3f03cf4bb108783e43fe148cd76f8a6d70784f7d094f7d630c7db76715f4fa0b83c24f653c6fcb1bf3c37a909ff03ca6ed88b97) (br 79 (k 8 13 0x19d298bb5e28cf16172ed8b8de8a977c6fa50cdd6454b8c0b7dff9e22dfbcede0911f492a12287165edee33caa23f3c2e1de3e72591decff3123525d8987eb125b43ca45847b15dbfdbc45925a479e18f18aee6fd1a5e50730c533bb70f3c429f8c32edb5fe1e840b0f0e5ff0d681e7f9ab154f510ef5826b278a473722d23dbce30cbb5b136f883f649f1830e43743fd857f10991eddfe1a99250653c4247b7930c3c53e0bb8963ba98af0e2eb8df8ae279c41a3fed69f65db7dee26fcbbfb8ec53e2dc5e99f) (k 8 13 0x14f2527acb221ac89483c5c74e170cf538befeb8a4f9e2a4970f27c9fd70ed88f0667a7f58ea63063f5272bb9bfac7e1e4933eb20dbed73f0c6800d2841bbd562e356e5c4a5d8d5be5026bbf039556cd22af70d7c5e28354f29ed55cc59f04b8bc537c6853f587db97068962adf28df530d5b4193e7e4e2d706c3b862d9f61f74daea9e1e0dd3dda6570930b89f2895ca9f1a6038a3786f87cb6cbb1fe23a5ce5d5dfa601e6fcf0c2cae029b81ed761cf98dac6bce6f4fc31b8df8f9d280c37b6fa66fe30bb3e6f9bf8da69a0f90dbedf78f))))) (br 107 (br 159 (br 79 (k 8 14 0x6eff8642e87a4d3d4694d46473483df48fba3c74b7ce06b0ed2ec6fa67c07c77f82cc26fe7481fd73ad03c07b3432f7e21dfec3c765feefa422eff8a47a9fdf5f9229aa3362b1735566553546f16171a6ed177cbb2a6c363de73129f14fd3123243f9e4721fa4f4d3e33e146185dbe1912795746d67557c0cc249f0b8df9b6d67426d4fb7d233c2e34c2ef4931e18f45d917d1771e495d916e5d992acc4effcccc237cc0daba9850f49f8baa39b1d93485c567c6f87e72242ed66be7a7b7d2354dcdb1229b8225d37d8bdd81ea7c536354fe4455485dbc59f1aeaba3fb72327aa9) (k 9 15 0xbb40cce7e9f95dae03e8a64af8c924f9899238fa7a52292ea4e914dde30156085a627e57326f87e6758d264f7a552e866ef1f70313fee65ed3415c3d95d893fae0523c0ad962051fa594eb8b8b815718c5eecc8bb325723c0f23e3997b14a3cd28f24d26947927beef18c912a14e329ebb209ee49773e1b92f49bea71a68eadc2d83b53e0cb7c7ef14f85c53bfac621fb1b734a936b18fc1fffbc54c3f3734f64ff233d89bc77710a9498f4efc12f48ab707dfe37d2a73f5511da3e73b92cdac49f6eccda62156eb44769621d1db11dce4f7d23bfdd2df1c78d06637ce0f33cdd48173494e185c592ecb3dc663f6234eaa9df1e9bfacd286dc16d6436e7e0fba7b9be967978b7ce1e2147cc46e43b7fa90c7d67efe953ae3e91eb267f8869cf66c453cfc9563db8d08b54620f02e6ae311211f70f8e23baed8847e10dd2ddf447d523e2bd3de42ebb4d19e5545df538c66c6111ffc4631cba470f74a393ecff18f34a391921b9bf47631e1f5b9ef5246eca9b)) (br 151 (k 9 14 0x13b27c8f3b2a7d91d4fcc93f8d3429e8ee457f54a0ab3c766305bea6e9361bb75688b934946eaf01fd5a6173777cde7002e7dd26f091d9c15ea0b1c98466b724d7c77a4db3a23a9513475b969362bae09a2bd6e443a7190bb551431ba7a4aa581f64da7c2ebcaa05d45839c332ecfc2e4727cba568bd3fccc17704d97657fc7c3763d7124ddf16bc7f6feb9b15fe9b574d066036e075d950dfd72e64e71fd727a03f393b67fbdf9b35c0e3e82bfcfd1ea1bd78dfaf7bf5c3637f3eb99cdf1a695ed7631bb1f55125bb7e7a6ca90766bd3cf4496fbf1877e61d71243dbe71b8e4f259152e80f6fbf9fa3a5484a31a305e781e1648554794c6660a2638a42ca59243760cd094dc62c82909bf1375449bd20f89a1ec795c60a5b80cfc49d2370bbb37d58945aec61b2da6c7bf5cfb2d29b8e1706e889b8eec36d1ce3f338fcdb47d30cb09fb29b8ccf7) (br 103 (k 8 13 0x16649e69fa493d41c8f9154fea5d3a8962976674b244549d34ff10b3a4ce95760d3abe4d39f0baee9fbf0de94d625a376c449d535e9ef445073064e93de591f14f5d8f9744234c1a78940725dde152569c9f114441d8b3864b7d24945ebbf0a78fbac17b3e23751bbd07c6fd409d7150be21beb8df5e3d6678851fecc6bf885fb27d76177fc0e29f5f17aa905d49f1249ae17aade0a5bf56e82ddb1971f675cc7ef28a53ec4a84061c061287c16d130b87b8f2523c9508dc3e46de20d1348d0b9d3052faf4f8a23f3bfc8fcb20c5df1cd054232f186997444ddf7) (k 9 14 0x1644febc513f2a98bac8d0dfd6c6e992f71887899598206fb933438bdb194f01f7097c4167c4abd8f118ebc5d2ac51a7182aeb90da41e65a5d34cf76995c032a65ac468d38b2e3d0575646b59698d1a717946f093c4295d315c9543794674ad73395c33ace5c6d746d677b1652b5cc66fa5018c7cd36b5ac8dabbde3c10ecd3734a9b301ed71edbe70a78998ce6aefc5ea1be70964bc77c574a9057bb2eda7bf1aa4a33146f49bb6206f69c2faa6ad3de8a7c122b4cf4d2167acca7a49ecf4291445d562e11db733834fd2a67c6266522d230f56ed7f82abbc5c658c127d240a5a6231ff2a6fcc4cbd9aa31820cb16ba00bafc9bd3f8b8c9ba95a717940a2519095089577ca4734a169f9ce0ceae860f3742d28130c2129bea567b48a336ae1985d5d4a65bfbd1)))) (br 103 (br 139 (br 101 (k 6 10 0xdc5935e71f2ed9c2983e89bf9ce46ebed4c6ed14523eeee4a2bb45c176fa400d2aaeca36dbb10638437a2af2cfd905eb3bc32edd7b18933944b75e59fb230b34b3ad0c7) (br 141 (k 7 11 0x2935b1ae148cfc3d3ce4cffb631233f1eb3d5c0fe735d2e7deaecc2c481f3f04fb90683e47af14136c33fa7accf5e51d7270c661f19f05886bdcc31fa3523c8abd3c5218586f9effd76cd72e5e609ae9c9e9) (k 9 14 0x346c9e9f6feb829a77d902ec2ec61f49fae1cd8e3f64680c37c2cdf145dd7632b87fa7d98f622e9562e7df0f59e31bfa4c45d785bcb09810988c4f4545c4713cba0f74b323dfeef0ba34d784e8e5e61c6ef261ac99c0cd27fb7961444932efdc47fd793ebb13c8e27d1a00c7a22bc36395e4e184ccf8e2c5b014cd649e78723369fff589f7fd7b589634fdaeba635bdf0b95e3ded27b85f5933fcaf26bbdf11c4de842dbe0cef697262c3d93dfaf3490b7c176bc5717ae2e38f93c551af9c7a173e05d178cc605eecbb2285d66b22c816cebf5e5504827bd8cdac3cce7b1985cfc585c32d9efc723fd3f4e4fbfd718a18e9e38e6ef7c43cf34ff87209ed31c67bfcbb71e0875e1817aec6241e03cf6cc6d622e17014cf12a729c150eb82404d22f1dd8ceb2df348b34949a458428cc4fc7d23a134bd0b675e04f6d2e99c2c93c075c988c0f2313dbf0f63b07a186f82edf17a6d91))) (br 155 (k 8 12 0x4625ea23073a8b3fc8a4502fa174e0f82267d6e411eaf6f5b8a7ff03dfe1412c50283ff87e3d66de3e3cb7a32bca7eb8d77d6fc11fd4f19cfccc8bd053f5f39f838d77d35c9ad6dc8a53de9177f5e2faa91bfae6137166b85789861e27e1bd08565844cf40f9c7c35f907839fecedbf60930304eae03fd824070f43be144faef7c53decaee284a539c1faf88536bd3c04de09ebbb1b802ded803ac290cd686a78508a7d39ad4e21d3ebdd97a00f5309ae140be4fe62e8f7be21994eef2c909eb78150486ef7c222dd3ffcf2de53cfbea6b824376fa093744adccb11023ebfc469fd43d6ecff123dcd1b895f7c91dff82ad9cf6f1b2378dfebafa2186679099f4f14fab77eeec5b1) (br 123 (k 8 13 0x3d07e53e183f887fb6f8c30def5e2cfec29ff78894df879c3d2cf88f17adcd71bdea9663e4788544fb0cf27f1630985f58cf22503fd89385fc5b7df8947f9bdf4d7a2111bf35760f0c7d1aede8b3147de66371613177ef87af4e05b7dfa93547fa7164ec908b20e3551f0cce894ea22e4869ea867aef27bc5c1a7f8e9058cde8a63f128b0e47e3f9ec5d382ccdeb71fd763fa5339f821db9f5fd762c3ea8dc845eb3523325129e83f8f5) (br 143 (k 9 13 0x37415b48c57b5c72bf5f48428f9c61d608e9af6604f3eb25460a8149ba609e9a718638279c599d7bda2691f85de1d23f4d0834ffb3ac19ecf4bea88cfd22ebc0a82c7f6d341fd7f648e46113781fa8b7ac2ccf510b67a6bde826bba7b7783e24e91669869a29e4b67a4aeca8834f261a455a789dbd74edc0f0f8de8c6bc50381607b322f4ce8b4fd4d66b29f5f0ca2cc727bd5e664c6bfb26efafd707c8c16dc33c3ebd9efc14f8216a24dd308a9f5ef41e42e9fef82434d37e6f9ceba7d2a4a70fdd32ef172ec8851932aad9032dae26bad9d330adc7816556e9f4e61256b822dc864b84aad844971eef4d085d474dbcea6f135efa78712a371f98ba9fefb635fde6fc7ec6d7a729ea7a3770429caadd3c8e96374737f911ca88f4f1e29caadd3f3c53e0946494f41a7bbd635c7fbe6b045e8cb232a9b5f8683f834f0e254a24abf711ec8e4777c9145b8fca7bd238ff2edd7b1) (br 151 (k 8 12 0x2382f48dceaa41c127b731421f98fec98daab74ef429a7119b9a5487d16c5570a7d22f18471dd40dedd3c33a8bd2f4167a10b1bb37e63622153bd8e2ae3731422109add3bdd3bbd34070594a0edcea6ff4a9238254f6955cd38d880e34aae2489a06d507df8a7b4aaec6c4d57bf713a9d41c6e217a2ae12c63825071ba1df885884b3342f74eefaf3ab4817a7de01fd461b65bafd2ccea579980e922f4b7df8b907f50992c160b4d57b7d2f415078e47c8c5192a7886169a371cfbe9ca72dd3de86e942caf67bfd211b39f8d2fb3daf665d8cd1f9037f17d5482c7e5cbad3cdfb5cdd2413aa0f4caa96186664f49443f6b8971a8a688ef5c2517bf6afbeed8c1) (br 159 (k 9 13 0xf6f51413d209b574f90fcf1863e34ff813a2cf0c8e25e9171f247a03ed3ef7b0cd22e9e055b8b63bb1fd1cd33d9a4d33dbd249a777bbd3422fff537e39d2bb0a8543693e9e3c5a5ae96ce98d36f177a696b9d335f17bb059e6d8165693c756952cfaf4f4d1d5f776154455b6e3ce9263d7906ff9f9d5a45d3fdf0467e90dfab4ff8fa3e0dffe89a45c706e3f1c1592b63dc78a757c4d511e4951bdb13d2f401f7b31db774eac51d5483db42eb13176fea8544e3eec4106bee3aa4771748f3442d4824f3ea68d29be40552b969ff10f4e7db20849e2ec93fdf0cf7a17134a2170bb5c5507d24f4db7a498140b83fe34f93572e5a5bff8a2deec3d0bd39f1d863fe31cf1058dda2e21965b882c453a5d918be9845a695a7eb) (k 9 12 0x3e3f8386bbcbe8fd3c03fd87eec1f1bd1bac513883f487e4ad58a49bb00e3e69d711f9a7dc9d46767eae933c37d22928a51fa3f34f1d7de7bd487fd2eb46ef7e07fac2ba82cd26f09d504a58a1be975293d9e69ff04baeefaf2aeabc0baa4bae48240543f78d7075937ed71b8b0e7cd1d2eb4ff13c413a4cf3575c0951d516de35bf8549a15d65d0150becc63fef058144dfc42ebf746ecf125431f87f7d19d11765d2cd5dea62919be8a4ce8eb824fe4b1084ff8273c6ffdea3762e9ec41fba60f917af3ec8d39dff5e1a43f26bf170d3cd09e4c37ff9fba6d7466866b75d76bc4d57892bc07f17afdf93aa6ab5c2aec46fa434b4ffd9f24ff7dc54172e95293def3dfaea23104f0fdcb4eb35c6656bc981f694d10f4f934e7dba7bd))))))) (br 123 (br 93 (k 7 11 0x775396c25d3dc09fe1bedc5e91b8954f52229149a7b81af3b914f1b61a07b30038bd4eaba69c1a198a69ee07584d450d6e0296b640f3fb702a994d1b8def1e10fa447c5ea01690c879e3d543b87c2e2b1e45789d409993f48757aef143c575d980b147772ba672eadb2284b0a66e99d4038f85f5d1) (k 8 13 0x15caf23f5935ec57b705a934a6910f18641db5c5b77508bde1614cdc8eb9afd5484401da63def59e207bc429eba9d30c287569df845e8b5b44661f4f59d795e1901d6030a5af496a68dc16a474c1ff4ba6230c28239cf78b5b47b88f148126bd80bd24d52442202af6b109f607e7335b1fdd28d244d20416808045a6b5e9058022d343fc5c5d7d69c12caa5707dcb4fe201f83d7911ac1d4e07a82183d7910581d2a4eaad63232d289a522deaa64081c83dbad5791084d22d6864280264960107b76657ee789e284df1f584dfd33fca8af6e1126a7a47a7dd686fa5e2692983fb8d21e3753eaa3b91df667534baf3427803b7d2045fdbf5f78d2df9a7b91df163b9e284288ae9b54ee034fd2ebae8db)) (br 139 (k 9 14 0x2b857e722041bf047f2bb7e908c88c8136e129164307988c7743fe90123e19fecdbed885dd3478de47390871c81002e9fa611d72178ff03d223fc0c19bb021ecf18d7413aba778a6160b5bba371b84dbf488ecce42bdbe9dd026e8de69390e5bf5e0794df59ed06ffb1bdfe3942b4079c8db04df024cdf4824726eed229964c0c7ce10fa421d9b1c74ce5dd09bb11c063374c336ae8845d69cab1462cb11f69132d9aaaecaba1c8711099aab4e299c6941f99b4ca78cd3bde32cc8107e570693716f9953f090cf67f4e9a3680ba679a78e99a69f86881fed768c522c2e0ddf74c00c3da47fd18a0ddf8f0870f1b23662810dd89e26c83ee5e1c2a934b741569d34ce304c196689c719aa789b1018b2166aeb96299c9d14a190d933ef114ca9e1e19d2017a7cd3c3f0788774d0b935d540f692b99a73fc1be9f34f1bd2d111ce4a7623ecbe85e9250234bc8ded3ff445382f96c9ba34c2e86152e3edeb) (k 7 11 0x7b6e61a211ec504691e53990d0874b42e8fa317185263bbc47df98d14a694ecea8e4b31991f0dfd29d87dbefc33e9edc758f01f83a69e96f41e8ff5041a73d66b71e9c8cf7fa549bf371e774f214e553e7c71eb783f33d58db))))))))) (br 98 (br 134 (br 96 (br 80 (k 8 13 0x17a685408da9bdc31da13e7c6ae6fae7feb09bfc0f568e155ff381839ef3de3b8acb57d64e2c91d8185925ff98a1164629f1ad7abef8dcd5c596d6fae32357f78ff9713aceb2f3645090f7ded74e6fcb89622eb3f8af6fbc0827a28a7b1da7f27177042f13cdaac7f1fdeb19f0c86ae5fef0217dd8df82da9a310bd99f50e6f98189fdda84e161ffc1cee36f4326b2a4fef0f5fddc273eeb4be64509959761eff2ec1e7030701b0454022af279040345d547ef9fe779f7d1bef4774b04f9fd63bb51bbb2f5f) (br 105 (k 7 12 0x8f6f80f7672bb837de042cfbd1e13c7f010be5ddf5de8792f9772879975d8372fefb93df70bc17c76f9e9505f1d2e47bd7b0bc279f44d6ed5c3c9cea17fe8d925c703acee77456fbd39a754b6ae0e6b7d0f5972e5ebe25cf5ec6dd70345e05c2f0dfdd7ab8f4326c271a1e773597819f) (br 85 (k 8 14 0xdddda9dcea057c330f977d555369f2ec2fa5f689f7b4bb10227c0aec77ba10ffd66c2ffea38113fef1abb51aa6c07de22a3bfcdbdebfae4edabeb771159764702ee1e77ff3de5f9fdf070bb43be2ceb1dc590f47df2d55ff1e0677e5c328a07ded48f05757d7cc5d87a7621cbbd5c0f21dee3cce9382a4e029d93e5dd3af807efb5eecee6bb73bb6fbc0b52f358776adeec9f6b27db8874fb5fbc0e3) (k 9 13 0x8317c6e5e28ea54ea01c51a9782f426c085ec626991ef4dd65f16aa2784b2f6cb51bee0bd085e6dd5dbb986dcca9768f18c1990f7de77830ab9c7e33bb99d3bb585e17953a1501e67ba2c19dc0fed1e63c67ba68a86cfbc43e4421e016b8e5ed412da8cb5a119f5eae6f7c9c533e8bedd3b17c6c37ca359b272a139ae6cbe831260b9aed919a5884271f7d6a268a8d4befa9d915cc0b93b006d4552c17b1eb857392d3b81d82adec3827fd04e54037f03cfbdc217d59c17e68be13fbc9f1d418dd7cd66c3c5f0c9b12770bc4b3647f76c84b36ee0f97c123b1723e78ad41bbb0c176fac9caefff8be2fbeb18660c7b8b1064d97c32bb31756a5e0489e2c8eaf4a86cbd7bf1b514cc85eeee6749c13c6613cbc2f0cf7eb1c3239eb8e86cc890c95085d74d77735c061539a75d42b2cc2c8f8032ca17d6bfe87)))) (br 132 (br 105 (k 7 12 0x34cbb8f22b53ecaca7a2aef39b09759acae12e3b23b66268252c6576fa0bf5d1cf73b50f73aecdf71dd76571aef4d85e371f3e1eddd149f8ed9a4f8cfe958fd2b7acc367648a77df7a4717e0e1b179c62f156caf2bc06b7ddf40847d79cfb9f0aae7423d4b8a7aaa85c0ab3eddec4fbe9cd47ce859a0f68191ef758e974bb6715aed9f58a60f3d9ffd27) (br 135 (k 8 14 0x10edfa3b7d93e6f9932d3f5ffa2399312bcf53f1d8523b5e35bb1ecf85b0f4760667f4af14ccfd95b3097ac8efd01e8ec0c831a6ae87fb23ab32357fd2685572c8ffa7bc77ecc9bf03a3b7ebee7c4ad51ed140f4f575f3b2392c41f351f2c039ff9b3e1ff2d3f1d8153ac17af0bf6aa684b5e1dcb32bb3681cf67ff432bb419bf9f01f3e348a4b22e5a7ebfec8e36a2ea834477b516be9ffaadb82f3a4ae68472697ea781f1f06348f0d14964777cc91e1a3bbd164dc3c8771f7da8b26a738f0deb22c183d1f77660fbba69dafce635b6b3bc19ef3badbd05608789a2da9cc95f650b8178abdc5a8db064bcd082c16a4978f9a77153ec834fb3958170ade85feb7057de4aae6efa914ce6bd4baf1ad06b2269cd5a7fde877d) (k 9 14 0x660a4da0cc97e765d97c33061902fa3b21933008dfa5b57d013cdef8c8ee7ee0a5a806671937062b06d5af94f83970cb3b2fb9063352c7d323d2fa0c6f3818b5e4f8c1743fd9f7144181658bf765d80cffe9969f06eed3e0c3fd958cd7d906ae29ef770055aed7c6302bb9f0563c8ecada9ef190307fadc450227c48969f66c7604dda7fec3241dd80fbb04f033ffa20e9c0f0925e29b20db40ab9d93e8a01193ba0eec41819ffd1af767be7fec6b814556cc0705edcec82dec37070c38170e906a641879062dafcd20cbe419497c0b8046cbe3783e6c509abe2f91e3b2a6d76f06479ab87b5dafe8f641907577a9b5cd5c3c5f162738d0978af6477cb20ccfe9dfecfd455609714089a4199fd06ccfd9155cecfd25804c95b306d07148a0441b72f805dbf6bdc8a03811bb2fb8d0d62816f60712cbf1409cc37be17debf3c7))) (br 124 (br 126 (k 7 9 0xd6c0c6ad920c7ac716bc8e8a458ec4ec0ba2a3fd93e77831a641d3a993f3bfd1a3ba535cb8eed9421fad96a9f7a4c216a1de5c4d09ebb223c65afb97cee7a833fbe770f49cf88e7ec5ee9f6a5daf97c3) (br 138 (k 7 11 0x734853b0094a999914f209f3e4e17933c89ce31d80220d1d81537b204e836f1d89e106c0cc907761ae340cfb3fd18d5e04e69523b509ce24708ed44f2709c9feb6423cb2d4be5e352ed3eb235b5533df15ea4bb5927399cebc361a4c7f77006d904eeba13d65af3417bd90bc4e7acf5708b38bf4bc524f9d76076d5f7c7b22dbc3) (k 9 15 0x7b2354c13cefec351d26d904c03faf642627fb1ca4c6a733540c57398d970caec32bb555fa4e1f0c8a1389785bf853271f86451327c9c4a18713e5e4f93c3fb114069c0226d5920b0097d3c2653f5402d553d4cd5f2164ffa3d0b4186bdc4b02352f9160e9cdf0b41d7c71aa4d35cb04ff25b779f12c643f6d813d9fdf027fe8f20317f70d9aede69391d149ffd1160c4ffe81c6194f978049622ed5cb1b4bf6af916c0cf938d0db7cee9f2f3ca7c9c98a7fb3bef81efb167287497be30da7cbc1f261c1e6a9d9658bfec9ffd9a7f827f79e8da044e710094a9fe8593c9c4cee9d9fc1bb5560bb03fffb3f42c9ffbcd0bce6baeb6933f49f1bfbff6c8be9f29cbee51e9367cfbeffe4fb95dc996c962ab8b8d73664b7ab9df7c1b35b62c0affa833e5f0b3ae7a6cbe5c2abac3aeeb25b62abdc3d8e3fa4f0d0b7))) (br 140 (k 8 13 0xaf20f57cfdc485f7b04ef7ab9fb0c37155813ed7b09a8b8c88badc73f71b4ca10f64089d155b71aa0c6a5f86131e5b2d5f635679cd5cef9c4813d79c7467d64ede3b9a808de70f640d3c6bcb672706bdc4f967da1990d5818c8de7421b19673593b7b72f25dcac1722a9c425645a73635c301cf528857f94b63a72a51b22c6b8c33a5018c1709a6eb059b6ca1eedffc03f6c09785f012f638a096d9666f996f45f3cb52f8604fdf23c04d5e8d4bf3f739) (k 9 13 0x41b573e8904ecd0989d084ede1386e76ee24bc0f1653b0be55cd0be84e13aaa151f60a16ffe3b933bfe9044c77435e2409e4b6ae65f867239a7d1235c31ac9df45dfe833ac6e1b709dbcbc1393b830f52e4e149525f9c1a17d1fa424e36dffc3b89137d3b84e71a8fbce19c84e831bcdcd9cd0623dafcd062435979b6ffe1790dfefa319f51df712364266c97b784efd06a1978b0ed9ff6f3e4539fb661390dec27135b07b03ef6b8dfd09c4c29f0e5ed853ff60dae341c273d84327b6419a93b271a0e00931f20e2878346b5f1b8a720569c7b0de5455f2d86cf8b75e1d256a6581e03d64e0b29e6b8bae75f8fb40ce6a5a57a6ffcb94504fabfa2bc7c48d4be0feaf0c860dfd1abc303daee7fa0f3e1f4f629c8f7135db93b1d96e1e06e4b7fb228be832ae6fbff9c5b020db5810f09c6d4f0d9cc51cc9c4febc935dfc6b5b9f01fac9c7b06fa4f8346ad6549c2525bd36dffd9ab))))) (br 137 (br 123 (k 8 12 0x2185068244fb9ae263d7dbcc38aacf2394ac87bac9dcefe4f5bad3ec5a399aad591ab9ead4b034b5a8b9070dbec36eaf686ab217c2a10d5f9a9de70694bbb30c5daad62b7561e259b8f45bbf3ecf7f4bc3915a582dcd1afe83456d56b703cc0c26face56a46bbe829cc689afc51f65e4237f9cadf6330bc2f38935c1ffa346ef47b537edc96b42b8a4d93efd4056a52365f60a0465812b35c285f02560b2e5c8be0400e0d49aed7f4687a6bf0ac175b6802dffbe4024bf64e09fed724a524cfb0cdc928ef8c087bfa09e66adaad229e9dee5e47a250e598144ff2ac3ddd37442dfcb68e7fa17c539fb10498d70b15fc8a459db58dd8afe0bf5c2f174b3e7f5be1b1) (br 130 (br 99 (k 8 14 0x1f617a1928b1087840fb9142593deaec78f453c345915e704d641eb165cea3fa110f27bb5029f61ca16275fa287287a80a842f0ad3f58147342a7be94fa0b81f1d854bfacb9248effca47750a64a1ee6c8f01e5f81e54b0e20b511954380ef7c2aa42123e2aafd6f9706ceef47a68d4d93399bcea6e2910df7dea034ba6c181bd9fd2f0577c4c891c8ed973ee8180f427d9f60f42c421fd3fa31fc7df5fa2c71109cf58205233a91f5fc9a7) (k 9 14 0x4a1d2f029295148d1ea0874eac5d30de558c079d829a17934622f2bada800e3de8006c75c1a70e9faea8af447feba9c399eb624e7509d0cea215cebb5078eb8d2b1129d0facc7dea3ea4965d51a923cc15e62185d615c63391956a3586ee815cbd64c85946dd1ee311cbf0a54ea153294d6fd2c9d40a4146fe6590febd1be38deea2dab10facc1ceeb12e44ef77ece692f398c43f37deaa60c090a4790f58752a6a9a133761eb7adc3eb38f99c4d419afcdf7aa905e3fa137c304adfafd83fc3b6a0f0ac4d80b4dc62064d321a09bab4c274e47895a6a74d0dd61c8288c461e2352819d4571483e9e08755321524b27983d2fce4240a35e1b38242aca111ba8aa81c4c728609fa0bff5d0bffd238bf0a84754d055e6964b50e4fe8efb0de3988d4242a11f6a47d6fd4df7)) (br 126 (k 9 17 0xaf684517a87b61db41a4d820b52ab16826fa66cad6ec71c5622c36217ef035a87c842d91790c04060bf5d1e359831867d0696abd5c128caba2b9e608ee2235540a133dc1794f1408d4428c4d158d63a586276963d3a21256c8d49534991c85146f7d6318ae8f16d3b14516914c9f58c53452b8fac697450d1f58da71e2c9250b19ab90c30d104ca36a21148a4cc30d23d05256d3f7087b9487ac4a619e9925b22343623ab48f33b81379a01f36223b72f08ed589e91085a808d49627ba32389cfeca63babf27a1239b120978f48887ba31b25902fd6d9156f1e187311b5eeb2191b23b8bd476ac4f22f0bca9dd1e2a94976f996eb435592925c6bfadc621ae1a1efe46253dbc701ca453feb114a1885fa8fba98d830bdca1ed8704a9f708d1f7c424c8842d4e714179acb8d628d2280fa735426bfb463ba68693821165da91c8b7844eb1421434d085ae8dee057c625f106dc428a075f10b11a2901d7c8e19ab43dcc499b) (br 132 (k 9 17 0xc420647952fd352e2c82cec114e3b04624405b129978a0402f4d1e013a6314d008b6551786ebbd31b8b39c59471f61c01d717c53d30b1349a50a73829ea38583e83bf0b3ae02250f701e34625e061c5e1b141a14b186d3c502473693268684d6a020ddfa10963c46d4bfbeb0462cc8e68b6a3d2988c5e0b8d46ab44e351a56068fbb5a928344f7590876a190d534b06918a68fba232d160546a98582ad63ed6e22938a616354c1896520b62077f50768c42d2af47c9cda3784e5a9a231f620149d0e5a743ea1c8d4910ae8f03da812b48a0894524a26481ad4a7352fc5ca323b7bf31086f90e1705c9c05c17266e9589487339f77c9c321ecb8ce7d557beb93520fbb42ca4988f831adcd87a530bdf2c9cf5c11771243c73982bbe0f8f5aaa65c880bdf22a74b97804a46f97e221e09ee627b804fe296f10e262a305f2e471495e9c41df41b50e9ef9b06c7c7e8497fdcd58a0468290921d09e914505520aaa01092ffb8a7cb8128477911f4041e5304d935f) (br 122 (k 8 12 0x25c4163c382c952e4d59189055ed1884704e87456c7870ad8ed49026589b2e2b23a3b0e0d190247cbf0497864125e0f97e57628d5d8c486624ad0e97b80718c517842746938c54e37469d022b21d0c341f1178e8fbeb0268e144bb7e4e16d510d5542ad88dd451389ab526c2527028346cc356c40393889d11a91e51c3e2414430d36ac29dca395a0874a47d1f7e60d81c3eeeac24310f9d7e42ae5c2468626c9856121fee1b1091931c1ae6024bf22e3e0b22f1fb84ceea44224931c8a35f) (br 124 (br 96 (k 7 10 0x79106587e7e63833361bbf23e3dc85f461a139e8444f1cbf2a3d082e8b1c15eaa41c789c105c7cfe3fa1370ec2f451eb5dfc8b1ee6184eee213f97eb906843dceefe8d175c2709d09e62bd3f5247720b87d173bae477b0e5ff98ed41b2faae418d9145e374eee3be41a3fa317e2eb81) (br 144 (k 7 12 0x29ce64e139b1cd065fa71390609f7798174ebe1bed0b6e9bebf8625d7c4e33071ee10f747387169870f4d867e4be374e53e5c0b79fd1e7f44f6b593f5fb53ec1b86df63d73984e266de8fe2c83731ba199f5ff95215cd46c1ac3372e418c7ae2df209e2da8df7398d93a529c74be1a1aefe8c04ff2d5686f73c82c689cd81) (k 9 13 0x357f0d96b1ff42de65f5c8d92a3034ed4fd9accb72bd23cd5689e182f9afe8d09c986ec1f93c8f9fe18268e5bf6776b23affe84e07fbb509d1c277bacbf0cef6e15529e1b268b98c4fcfd81355cb7ec3d0b45de4f23e290b7f86dd08292e4a60da647137341910d92a524a4e2f812c38477ed7168b05f9102cbf25278ed7f4358a26018feb2d609d2e6c5e291f25c4e5d1689c4e0fae91dcd6ae2c394dd777530e1660dccb0e268ed48e16bffb0dbc59219dcb2dcc8b2796e16407ba3477022b8c7d80ee88fba270c022c9785ec5e28da41745eedf59b4f445d6de8e5388964f02f8afe2cfd08bfbd089fdae3c19e474de1d0760a2888b6bbf810075c01422c21f5c7ca71df1fbb505969ac9c17e52443ad64e64538c7f0d9c6efae164ba19fdde3b5e607d4d1c59130f81fef1d171a8986b2e22b2de470050b1eb8b24a0217413d0ed45bfafa3))) (k 5 8 0x23efc35f91f358ea3d381a6be7e4351ae7b46ad66be71558d425d715ea3))))))) (br 140 (br 135 (k 9 14 0xee1a99ebf7d6cdd1030a7733ed56b26f92840fbb6b30ac2b3eb3a01c06d8250b45c4a0ecdee1135f733bd2108b7eaf6b70f095af384bdccfb558776fff5f60a6457e0bb7f9c22daace824af0715e9dab2bf3ed4b1fa44fd0c38b4ac58f66ba70cfe8290ed5f9c1c7a37f9623fa354185faf3841efb5fe92ed7bf57b5bf507c791f116e17b68b66f6bdd037afaed6fbf338f7b4b6da6d4b22f44ab633f0e22e27ed562dbd37e0cc67417905c875f74602991bc88b20adba5ee1b9902a5eb198d5c2cec97c39ac743ad749e85c7756950e8b86fedc4c81e4429eacefec9e2b15a173bc5a2d2dc2e962d33f68bee88bb7401df86ff68bab231170d78709ffade2cd53d80acd10c4f6f097555fe83a5f827bd8ad2f73542f971bc0857faee1696df9044067ee58df8793be1cf227ab1ca7b37e98775d14f870f622ab89e8f6b1) (br 130 (k 8 12 0xd837ab361aeb085ac90bcdafc520c625622ef4dd3c7bc87adb847b7975f4180b6ef44516206857d074fa70def50609565598f30d9fd257c6e6283249d473722137bd5f2f0f528632e5b7bcc4a975f41d3c884a3aac051d8f53bd2183d88b67f7a1b2dc0186850f774076f0c1fac6e91eddea5363f8dd05d61b3aff4fec60c479511e5759292e0ac781e6f592c9398070a5494dd86febfca3515763c427b6a21360aa5a47bdb5d4a191b25bbe8b060e46e2c8b07ae5c129d6c87225560bcc3180e9c861cbaa58fd639839d459e9b40c6b03cb81e6af4061f74362c4b10ad8db76e8391e6a2136729648e5865a06c5545d6dc149705a505420b530eeba67e1c86ce0acce7cf7) (br 132 (k 8 15 0xd34199cbe6c374f056dcd8ad7e29bf06e0c676abf169c4ed7dcc256e5f366fc233fefe0c0dc784f06decbf216e4b08db827385dc9f7bf5f2f0f5b86f7bcc6b9357af81baf6e5f83a7910667b6a3644d6831bce450cb383d3872daac457a1b572f6281f5a587b2206bd81f59d0ac57ef85e77b06f38386c9714579c0caf13cdde7bda1c81caff790e540bb936457c08148c0a441cb6eae2daf561abd1bed529b5bfd79c8f24bd16dbfef33022b674a0f76aae6ddf864339c1e0c8f20601c99ecb99929b22b7e2b67dbadb8a7339281d62305047f45aad2b53a0384881efc36011b0e26fc8e705a0d8d5af8b6040389e8af44603b7f9c9892f799bf0bf395af8af3933ed15f9c1f5a5f7) (br 126 (br 139 (k 9 16 0x16cb70cd64db21792ed64f68566f2e835a5b88f44b07668ce0ffa578d777c37cfacd5c74dd994e7b4b55c360232010de717eeef12daedc7386f2cef03aaf376ab46a5e1760fc8960ef9c4cdce3733f35a2f84f5979e60fb5f80e117a191302015f1ec0e6c1967072dbd3c97eb05d65f98320bd87066d9236a23173ae185d2e64b509971ec8f11da92f46c96a76660d77db2dc930e0c8f0d88d9c0667da5af71158af665b6ed923198d90cedd79cae8dc8d0d9c3673eb419784c1de8d01d8d92367668f5acaf26f65797e189e0508051e01226d09f9c7a11479de606990ccb8c61c413c1ffbbe364159c1846af2103810cc19b53168bc8f357a00bbec71e2f4b084d97f384bd6640c50dd35b340fbd206d38f0c811bcb0b4e6b319faeb645bfa35c795e425b6ed44b37030fc86e865a2783c02e26cd586ed417afc317c6f7c6a4f3a5) (k 8 11 0xdd3c15eb1b5f8a36c19adb49737169c9715fcdea0c4962362333bd18ae7f57cbc5f8a445623deb10b7f56ce8222f1b69c6b70663c7ba73f4cc8b1830447c2f22d786ed5f017cb9507eb2507a6b2a72ac60cdf28c441b1361197a9cac1b324b63ac3d53b71af77a9d14458c9064a717e7ade0c1d3253ebca7b7d653c74451186c441bd88ab6a364a61ec460d8811834656dc6f9585655ebda288e75fda189589a31af86d48acb1d1bf4edc434b19626357aed81)) (k 8 10 0x8b9cafbf2007efcee92e7a6ebcb73bc72b3445c3360fcdaa8fe105d170bfcb6428a60abedcb7f1de1ec82e8ba31e4083c026bb58660f327905c79735a79833c9fc5d87451f68b887f27d8b4aac5f53c86632f9cd19838f1e90e0cdf293b2320f5720e18b0e5e8ad437cbe0c6deca7917791653b169488653b04a75a8c7bbc775906c6bffa6e85fec9e2cd7e64856f476d816f))))) (br 143 (br 135 (k 8 12 0xf9d0dd096d5cf80a845bf6561e03f39ab9606c59f0541cfd8aa4d674ac1b6d1f3399d49f6b69715ef50d81bda3fe4d6a42f6b3a1bbe5fdac1fda1783fb4e81fd6a77e369b12c6e2bd083e758346cffb55a30aafe87c8b815fbbf3590edb780a7ef50177fbbcc81aa305da3f9605efd5aae4f8b7744b191b25b3edc555ad6d58642aade7c5555effec20e38937f43ab7f602feb7e3775fb32356d8a795354dc10a868d865fa86aabd80dd74f6aefd5878f64fc50bd14d517f0e3da2ebfd045df6cd6e421ea520eaab0aceb7db036428c147c1bd557b7cb1) (br 132 (br 100 (k 7 12 0x5792a3c26bd08ab6ba268892e55cfeafde379fc827b109ff2d342a447bff4f7a3322aa55cfead884bdd6c447b1092e5863fa4534622325ee645bebf2bd2ab3a2b1355e6ad7464ee94ef1e4b8f67717def80f1dfbcebf159c9bd88122677b7ef31bd4b9f036bc734590e65ba0d29dddae88bae6f8d0895f79ef06ab22d3857ee65b86645771bef3d4b83) (br 105 (k 7 12 0x3384515a9167c740878eeda58a47b112ab6d4ce67526d3ef436fd3d8af376ad63e2db5149b22ac1720edc43a5d78ecad8f4cb32747d10eec86ada5eb0acec80c356ca47422dda87675cdf22eba937dcaf33ae71733915726bf79f03c2d58d37c05c1e438f7ef2a23f9a053e9bab022f677f39b5f) (k 9 14 0x887f9f19623f67cd67d32a4476cd7d82a587d672b339e8387d48e8438a91339b5f1a8326c03523a5fee7353e418de70ab90ecd7db3a58e6b1be837bbf38fde6a7c961bcef548659cce1b32dc097d674bee043c76decd0643db7f4329f41fdb118b9be6f3afc5af0971d843af8c8500f739c7b23c0a67be582fa93f7e08ab9fe0c2d5a7c561d02ded7f693e3a525f07208f627f701534ac6405421683da4f8cae5bd8fe9dc8233af8f8be0e1900db7bbb27f1214b3483fd29c312fefb5f170dcbfbe62fae5f8de3e7c7dc1906af6e526462298a71db3419832ffda5841f76e521b5fcf14683b042d0620db9b1ec7b1f0f7fa376f6237c760b5a0c626f2d341895823d2fbd86a030d8a0760e5f74b368b8904f69a3a3db786c37bbdfd88370412818b883e29ec6a293737bbcda3eb1a0d551570ef9c60906d62f2fb991e80bb9357bda290dafc51818dca4d8a474cf7ce1fd881ef5dc3789afec433de0c1fdbb135c7d67df526c0598c4f2e76ea8b9af929a361bb3ae292557c8a3))) (br 138 (k 8 13 0x424c4558d443eedc74ad688bacb9ee8ce437437b2e1c2f27e0d982c6f06278667753830b35ca61904fdf420cf7832d8b872e3f88497b8278e4ee873a04fee0cf7b62c73467beb996f47f1aedf6a3733de0c1e85efb192f73bdb9f5a17c5f83e1c5f924aa76bf251d6a365f7f0d91e3fa1d347f2256431b3533dc6ea19ba68ceb4601a03c6af1fc25f3dcb6f5af343bb66bc178f71fdd6d9a2da11e7b8befeb738c31aa278bef64f2f7fb3e4aa4e2f2fd0b5aa319c3ee662b1) (k 8 15 0x1d151b5baf1322ac237b0991fb168d42f0dd68c5b56247c6fb192b72bdae47929553384eba1978e813fcb76a37831f46f0c122c3a2a59bc30a451309abc4896530f38dd06b47c66324920998625120875f3813d077cfacc987d40c278267d06b5581872d3385f1b53b91491464ef0f1f0b9554abd87560cb58deef359ac4fcb0beeba25f34b4675f25ed061e71030e5a2bd2f6aae658459618732fd76e50a30286adc150884e4df251f704cadab32cac3a8fda15eb13c3f89ffa34335b8dd08555fc28d90be27c31e618f9cc50fedc6e845336413e19c9e5fa1fff5a86b247e8d3306ad6809ea77270e13c6a64c633962284ac13c223e561953fded0d4c8888a33f64198e3fa19830750ebe37961d1aa19956fe8d8f7)))) (br 122 (br 135 (br 149 (k 7 12 0x1508b6fdf28cfd6733d791822cd6d3a6711a1066459a9fdf82a442281a7ff54822cd16cf8459cef02a16fd4ce46113a11455b6e206f29feff629e5467cc794314423a6fb404f557f46f8a52f5ebf109b8eed22ac6fc81a5d3437fbf21b9de0a33481fe8cddf881fd91109e42ff8ebf1611457352f2359def3b55b1) (k 9 12 0x72b19b58daeed5cdad033a772310ab15b14a2310ab37e56c60c5617f706f0cc8aabcab6265853ee3d8bddf5b9a06741900f4e54ef175863148aef0ef7c755672b10b4a667ba070633a7db837beaf3a9f48f6eb7b8099db3f51acaadb7560cf52b3fdbb14bf66f9d503290ac6b72288bbe36a140d5b11cac63cea756e5b7315f6db8ebccaf73b6b2ac5b418db9ab62943a91198d088ae0dbaf0ad9f33baa1b42a133013d55fd12aaaa33afff23bdbd46f8cd32b62fea255a2d6cf700ff6a709477f512fdf71a89a0c5ba7eb2dbba556dc14f83b216e66ac6e428c12aaaa455840ccad8bfbf5527508fd84dff4f0cbec0bffca2d8c9088b535464d96dcc6479432ea109add3f58325d19a45ab063770e160ab752f2955b197)) (br 132 (k 8 13 0xd59377fc920c1b82e7fe4b9e9322058d5ecf8fa4a57bd3610e7da9a760b06c42b6fe5c6af41b06dc19a5f5dae7c1735eadf646f437efacef7119f7cfab22f973608febec6ef0dbdafce37df4d511af0d5706a6282d62532e29ffc221a21ff975f1cd169c8aa722cbb505f2e460e9e14ce86716c7fe94c6451a37d4d151c19fe299d16867fc37160c2909ff23c456a5fb0bc6a66990398b5e0dc18d563729cb1034109648aa2ab4fff06f7c3641a061f322db62f232e7f9fe739f17da71e16979173bfc2fe7da9148dfe6c1a8712069f5a5b4645ef7) (k 8 12 0x19df611464b8987d147a8322ac6af2b90e99db20e0cdca3168a68c479ae711917a22e7a6af232e578e88a835adfc8f88c1be46eb9107e47e5d588a452d6ff66f85864460c527cb8d064360c21daa553e2ab63dc3717d08509436865cb7aa2541910d88bd1ccd32ba9cd522015899eb37caac369f4ec9f1895aabac1b9792149b4fdb8a4182fab9f6989556f997d0644832fd389f9554e9241eb5b6b4f0dd0a0566bf5885f2d6e1219adc2fd88a1d53b97e8d7532d17dbfda3041a90b55d888255e766ff623331571a94b75550d94a0edee55f7ff))) (br 107 (br 146 (k 8 13 0x1727bcb72a30172de5086a4a6558199f7292e3497395ae17fab435223df716417bbca8c1e51c716a23158b785212cc06bc3a1eefadd5a0bda94ec441a7115f53c0b6b991a99b17ba3118f6c4456abe10bd8f2844f70a0cf70a8cf282d33dd4fd707d828cc5d68b08854dbd57fe058b42a15eff9ba1543a72b3b9ddb8b1b86d152bd464e32fde0d9f0d57c7d5206af86a43bea9f7c527c4a0d6e5f1f54c515d3f5c8a297d1388a5f7d43868be6e8c626eb458cd0512efa0a3e9b1582910636b38be95f342fbe82ad42a1ffc6ab445a71b02cd4bc8a3054d9aa2b2a4453149def5) (br 149 (k 8 14 0x219188fec4913487e447bb16f0451968469e178484519cc2f6a22b7b9c89f524b052d4529718d492912556a030a495b9b8b5e12aaa77df99c4a45bcee25191ea713e2a94882c978ab70cd6f62d56f51994f354555b502a455cec178ab514f4617cb9b19c5f0a3e1b564546aaeb158d86e9e18b5088ec8158b5018963553cc6e29ba53af8b9219f1be0b52fea0bc1c17b5a7fe88f12b9b5129b8bdffc1b007ae286c6d36259575564e6d5230ee625abe558b8c6b8a7531e70b8253d91fd15ed128f7fad63ded4602955d6199288d7123fbfe198ba847fa13675fb7eda47a9527) (k 8 13 0x322256232bda2d453df93788c4bc30d15a3a79c80035f698dc5d6fd024552d11835ec09294263535c77c7b09252192ebb399053cce705e5a611efa0a84dc5effe4f8974aa2117af85d12af80d1ed3149b18d48526f7eda4628fff7822b5285c517fd48ac322985f32b881a49fed38f53864a4d89ee25cda9c8a469fd40ce7ee3ba902d288acd0fa9df9dc4f51bbd54e56ee8c0b29ea061f74ee773bc3bf785a2e1906e1dfbcdd530b5bb745efcdf9147b4555758448ff5dfcb127))) (k 7 11 0x466c135f4509cf910d4533235e6c304498e6b55aac6a8a2615f90b5adfbb123c560f56eef311af91066ae7c57dda87a568c7a296e85c327c57dc06dcdff8d4df23360991af853cc7d93235f8a4411561348939fea399e85ab1f408b35f5e95f53c8e86a156e6de904455a327))))))) tree1))
set_option maxHeartbeats 0 in
private theorem tree3 : ClosedState 218 (0x2000000000000000000000000200400000000000000000000000000,0xa801ff100000000000000000000000000) :=
 (br 133 (br 119 (br 136 (br 97 (k 8 11 0x11a117dcd3e08afa7c4f00955a1ccebee9c730e97fe72c9c7d0b1085b648621c5070b0e9c3df13cd9846ad64e46356b4388c19824e554804a3830ec237d0df844712228c5e58160b1384a7118e058af5d3a082c8a3df0f205ec85c7caaa15dadbaab9f6377f01823f958c77ed5c2b82075416d66ea7e1705d5d47e593a69ef1ae9d05345f9e45f02eb562d17dadbef7f27a58168c536b41274dd505317ef05a699478d) (br 90 (k 8 13 0x1e49c03d3e0ec1b31ca7e5180e00e5f88a46d4f149df284cb1961c7ec84eaf19a13c72cbf0cfc42df486a4483647e5bc091635a6824dc7055f2c4f88cb00bc76f15c0d4c12d71fec8e665a41814def8de0e2d336a1b298e85a3f39873de3a3743b74bb52148175c0cdd29f26716eb8d8ef0ff64509baeab8b81a9b5fee18637606c897ed60737dc8b7c8b06d4f8a14c2a189f15543a2a1d155232ce87506a4299d235f4d0cb0211afdf37c2cc9b154826f81c2c0d2fd69de32cd44d3a7793853312d5544382165b96243ea987d122c36530c0b41c513b76f7f) (k 8 13 0x29cafa7b708a135558a6860a7d835be6be568904825ec5f220be2c6d385d838d828c5f14e85d6f30f8e74e17c1e08d0352ccf0cdc50e8070f12cd40f47e4d5d9fef9938ac14de058e3e8cd59e5bc1a86149c65aec0e84523874217ca3008379c146852dd0e1e37207e6539b865c81405427d4bf2796fc52843c21e65f168cce6ec320db865b3a3f243fbe64eaa88470e3a84283ebe190294ef9b1be6e38cd064e2aeb10cdc14ef14868a61b78a40a34df352cc31232e180edc1426381baacb1ac33746b6add483b9629796e149c35181a17e67312d0edd0a106efde5f736e779e4459624d5398713d885f54dde6355ad7f))) (br 134 (br 144 (k 6 11 0x39bdeef0cf7285f602f35ec3517260924176e9c3ea0c289248492618348bb5609ccd5b74f145c855921ef5866d811ac5d3c7) (k 9 14 0xf9f0c17ca8dcfbcd08a72ae79ffe8a1a9bc312492d56d0be9e59e0c6f3fcc2250885e56df47f84986e06a64509f307f6cc67c5364ff610270c11dd96970943be210983fb049bc7b29f3176affe5b12479ae670a123c36677c10db6e299c3b7e1170caf0865c681f43fe39eb84d5317840955c2cb604a9f34216dabb21aa11f1075dbfb5fc30ffae39adc30a8d970a65f5b2da9420fe7ff8de47a9e1f5d1873c244bb0b5c1ea6f287edf5898bad8ebecd633d3f0d865c8286c224ee018d5b21d83fe8422affd976630473536714c7e2427cfe1b0cb9e4b6a61b2d4fd9ffd0be9f6093b9aefe87fcf209be5fea6cfae6b791484ebfde1830a7d9cc8bbfe18e664ee7738cf9e1a8533a49b23eda1df0dd85b233db8259fd8c26e9da99842fc877f5851be145c4d5ce8a82a5fc942356fcf060865fe7c93ecd5d859f0c5f0db7611654f9f9d0838dcd932cc2240953cf25d25be18022a8684df9c5c7)) (br 120 (br 153 (k 8 13 0x2eb579af1709b0c975787ac88735e2e0b4dd72ed987579af2e5413d0c2c86036b07e162564b909617ba03a989290771298c3e187ae092921fa632d5e7e8617aa357530b43d785c7a65921e1975795e6296135d0b9877c2961df5c5f4ee23852fd2e8452e614efc303f585787e77339a9d70736026e54c078e290f3747d13c4d6e7e01fba0be99e45605ff74c4d8fdf14f5758cbdf01caf545db) (br 97 (k 8 12 0xa80fba1e1381c4226d3958e3ceae2a2117e02e1ea6057ca9807f233e0a9fec3c3527451340fcfa78fac0d89b901e7103e0e971d90fdc807a7181ce3f7ef1bdba1237ae427ed4c1f1ccc83805c19072fca65c271aa641c3ff61e110895b3d08854e1967cb938f5dcf078f0c564337374e988c1df1b209861d9865332847da9887196e9b253135adbf9270a62ff74dd69fe6aa5fde2b37ce26ea99e98536f29d5a61dbbc2b456bc3f97d3f00e8444e629af890de65f71206995772379ef678c838224396072e5bc4cb8246a53149c41cd67d57e42ba745064bf3cb7cb8df2fc05cde4638b) (br 139 (k 8 15 0xd704f0714c0ff4daefa64cb038cb430ec62423dfd8dfe59eee571df1f79e217864b0fb0c97d543e9d929c31f4ffded6258ff93c23bb2849707f4c764970721abdf75cc8c076031080189d7cb164646ddf30163c34120d6fa1bb0fd761a0ecc31faefdef4dafcccb514a1825f62d1f0f1bc9c41f0f0b3f399bf1b9cdf1eebc7b4bf33ec6c6ab61c8f05f323d4f2b9bf20fdeb85c17e38195ee9b3c1c4e160967abd6a9853fbc205a923eb0163e711e05c0a5fb5a9802f3894c2cfd09d) (br 90 (k 6 10 0xbfae0119e5404e8a7ae4a80eb9ae36039df2a60069c1c1550815508d4be0fae21039d8e1bee46781d4c03f3d7fb19e84cf27109cdb26e0f1e1914de071cf3e38b) (k 9 16 0x7d3f0b355ec7bc5aeba53fda585375d0cfbcfc29fbc589009e960faa6a8fcd7461d0bc784f8a3229c1eec3c7d6729d762c4d4b2a14c1e871c48670e532a53a087fd90dc3d0c540b9bce83f3dbae82ed4c48bf799c2989bb0f1347d1b0cce4b4300b9bce955f064359ccf0d090cce1e0e6c3562af8d58bcc0cf3d52707fef048780e128a2e081e3787fc80e738bff2ed402ed70254d9cd4073a03aae2c259682b5049d0f10d7c2a5a77ec35d1e5465a82dd7e292fb3a11d301cd7e8f533a6f9b156760097ed500f0407138f905584127039d01cd81f232dcc9c22e59054c39977707ec2705f9545022e55814076b770508b91f03f7e53b54a72bb907c0e05084254456ea4142a21df1bc549ce8ac3fcc7d2137e4d5011572133c1e9c65f327fb554fb2085dc9bf7db14701c4e3e790a80fd85f81c4e3e0bcc9e41714f2e2fa3cab8223f327158bebf01c1fe6360fafa981d0f5cd38876b9562ec3c1e080e5f89a1f0501d480bbe073a415f37c64d81422aeb))))) (br 130 (br 140 (k 7 12 0x58bfb79e0502c3cf79f246ece1624f3355b4e22fd682a6b9c611559d38c3073bccf375682af7061b156762e53eb16ac3ee1e117324922254976a2dbc0f14e1ff60b562b158b41b33eccf56b4a729ca7d667a9cd82d9ea6b30c4977b9125715397e497b1df877921a0c1dae71f60f21d17790dc3d0f3c2a1) (br 144 (k 7 11 0x16ca849ddee7104eb83e2ae1f6a2dce21624f7aa35d685a6e05c039b2876dfde7e43b03f076eb7f799cf7add7861f44b329c446bf19c9305cdcded67dee2ee4d63a150179c4dd3e81feac3b6e0d355bef0260a49cc748eb8dd3ec2e3eb3db8cfc5d68b7f) (br 148 (k 7 13 0x19ff61be0c4f0c1aca87af91456d8fe0f261c6ab986fbe6fa418553b4904db7d661fbc82127c06a720c88aa5516767310d389f58864e70a5fc6a3ff21fd4c7ff24e4edac42ff06147bee43ff2679559d86a0a85fcd735218cf5f9c91bacf860a7bd3894c6fe5f6dad) (k 9 13 0x7f2fc7fc5c67bfbbce233d661925841de61bdf39c389c5fc48b67e0e3fe783f832061fad87ed46b06b3e5f44e27e24b5629ad26ec3c0f3b9f9031ac3d247e0fe2b559f20794c7e3e8fa39a1aaa487a59e4fdee207bc8d44bc171f4fc490e29e7acbf851bc37f7453fb64125bee4583c0f3745bf96ddc11ede2ee4bbf3241205eaa0d0bffaebe92421c2d6508440bb992de6a90ba3b10acbf8876a620659d715afdf45dc8986451f848ee4421ee242599db8be42d41dc915535f2c487e03d2c7ef71219e43d650bf856229d4bc8f60f261c0f3ba9a1cf1dd08777c4e779cc9875384f1e2449e633d4c13aef284926ba173637db7d04a764e776183663e98b99df5e509ba778fe861d7b0e87e78e615de8e2c5c3bf35b8f39a9ddeedf44ad2291e13b81de7bf927b87884fef63171deedf7d7416bfe59dd0a58920c4e65a4c1d8eed6b7be6bb5a1c9426e1d62e6ca2ced485fb)))) (br 124 (br 96 (k 7 12 0x3bd06421f0d61970ddb93feb9ba1e1ac2247f7914c12765270eb67f1a846ad735c1f0e0e28d5fc81a0d7644878b7dc3435f2ecb75fd684b88756d96f7e1e1be96676c1fa1efe49c62ed5ba3767eb093acd77c33128704c38310f756c7) (br 144 (k 7 12 0x2488bbd88c18ec927173794e7bd62c35c5cfa0e239b5ee538d1abb869ef2cf22add8eb46abefde3555716539ee380285abe49c6f3cb58a5b6abec45d256e396d27c90c7d165546ec33756e5bf89) (k 9 15 0x4ed5e1b14830b8e5a472d6c80dc3ae531ae2599ba5c890846b0bf83d942fe0c89b96f1616a0ec3e242ec6bfa10f09c4b0781e61d553d99854f77162427d0cbb0896b5fc0916dfebafa16ac8b7743bc59425a298adc377de16f7109e2ae16432e298b843bc9f1387d52598a847c139df1c591f6db09cc8184f0e7ef7f6af372c5f1b7337585343652e7cd222dbdc4b6ee81964c853e1db5c2ee48321716ff3e1924adb74b67f7d617b27348e8b97285ab960842fbdc8aa90bfcffae8176ceeb7cd2dee8cb191185c13ebf0f6bf121f6e5388fa5909e14c514a1d89b920d144e7ea6108914c5331f4b213dff5c27e5c4e8b57481d8b31e10c5bbad7e2c922709b24445c76f8641907149f5a79270b75f08497b07c74507795de7d27074cf7e20c749ceeb43d30e41b09063a4e1d5aaae788a14d4e18233d30e62edd690cd66bb63a1e678a7abb2d4939de770d1fd872ccf53a7e5c011a53d4c514c67aaab61e77f24e8440ee9e7f05da79bac2fe261cc284fb003bd72d87ddde63a1e09d068bc72db57c89fb))) (k 8 12 0x4bd76767b13b6a1afa2edfc0f0c1a67ad3cb3c9cbb4ec3dbd97f08b97f6c4851b82485f4491cfb8967be896427d370ee7c35a2296e7e71f22812741209c0b84c78d04f4e6ec7c30a2db3b9e783bdb883f2145f5b1d35f9e78710359d7c7fe78b834be3fbbf37d5bf613b38876e85b719853d5dbb0c485dc3d5c6b5b45c0edd08b5ba18bee87c779176ff62596cb7be5b92de19be9d9bf37939f3c1a08b3e5daf7ccf2109438323c3a6453430db6351d5b6bdf270a624e79eb42c7)))))) (br 107 (br 135 (k 9 14 0xb7d99e3f523ed0fcd426fbc4b43e33547e25ad678d0f3a87fd2355ffa8781608e598f57efa9a457c0ed8fa87efd48d3aa6df2292c9a475d213ab0b8a8b1fc29f7835fe122fafd9aa7bf6810b5646aacf58eac018a630d11f2faf7c1a7dc5356171b63ef81ac6df35c2faa7dc5d77eef394e6f31415d62bdb1cba091084810dfddc6e66a8dfb0cc69acec12f26a9a81217153577e3edf78e60a24732e255be2b3989d5fb044af6c759623a8782985fda59a51f391dd768b4ab9ab8c2787efc3f867ef0bfb1fccdae3f52390cb5ff6ab1aa037303c6feb4efed5504b090f024bb54d247efa84d67c71340ed627407f910b682afcdedd49db1fb0f7cc45d4c638d71c22637bfb0f3a4b9d3479a88f85710529a44eeff7) (br 151 (k 9 15 0x3ecfb2f620f879763a1f1780f630d84491c4bb2e4e8aa5c45fc715853ae316a2983ce82fcde756b089159ef2cb11b9a8c71f7158f6de2fcec70d903179deec2f3bfe0e8935cbbc63bfe16bfdf1b40874b95f310f188c4eaa4be6115ed15f53a04482b53d4ea1ffe2b3197cc6388ea74eaacdac59884ac3bd4ea626ef5f8e20deef6ab7c5f2f19fa9dfb2310bd7c09daea74bfb98f5e7f85477156a5e3ded72170f01985a9d7f148557cc2019dfb0d77c6362534170038f6bb1af86f0185ee67d95797c07ef3ee275af2ff819ae168e0f6a77541b0db563ee15af9517f542beada078e5b619726d671c9d8063d953ba1c6acd69b5d709d03966b8fe8e595f0bfae750fa39bd6754ee752a14f30df1c2a2daacdd8c55e1889015f0e4148f4f00f51640ae9abc01af817189b4dff5d5c1cb6dc98c3fb20a9afc5a66860aecb58e21c86772dff50ffe42d1d897e6fddc6ac5bc61ea0affa1b152765c1b6a85cbbc615ea4acd8622ff5f9eef3aa7621cd9b51d59fe9db118dafd4d7e6a7de630879debafc5) (br 143 (k 9 15 0x453ae11d5bc70a70c2e184defd7829c5c128e5fbed44114e2e6b2fc472fd71df19ec425d6288e5fa0978d0bf23ae2bb18bac5c661158594b0eb8bb2b6e2bd699b3d8987c4c2a468c4ad87191c6eac8aa4658a8bcafd5128e8ac52bbc8e75522d475630c7f120bfbc2d33936bf170ad5e474d606d226b3cafde347bc87125cb5c785c29b93cea9a36ec5dbf8486a34276976cfd62857d43dc764b4bed6b158872c75f790e24d71d711d56dd955f02ba86bbf0e6e4eac4eaac563d86b1cb5a213ecb93cbef0852d396d276da4ef948588c573d65c17c118baea9e262554fe1ce12e4c7ac713c41a86ac9d868ae1b102e1e3847c7f6d6267ea5f854fec215eaa4489ace2bd6c21aa10bf1209eaf699cafac73a148e8bf772e2e23af66587618019d5a2a89709a6ad7962a8422aae3be65a5eec10f967cb8b584f79490984b7c870379971572ceba62e4485a6a3a2d1a26099e0d1d12334150cb97f7) (br 103 (k 8 12 0x92c3e233e9292b31dde242bd5ff1aea45fc50eaa4c77c120a8e22b7ea7a925762f6fb12388adfa9ea37e48bd76c75dfbbc623129bb14853c9f24eb175c6e5db11a5d1fe9f6227c4ff898927f27c923c8f92d5df1bfac4766535e5eb32e5d8552172ec6915762fd77eef017c4a4ac3fff84b12e9fe925797acf29ae4ba3f2786b01ff9af0813cc69851e4c2e04c78cbf7a3c6dd8f674c4974c550d94923bdba62bc7eff7) (br 87 (k 8 13 0x455f006ff591aab22eb5d115fc43774171abff574554c3964f95bc858918c50c628bc744542dafc57abfe1a46b089451fcacc7ffc418bfff815d46d86c4487fe2ee6c62878495631cb5a0639685fffc1a505fde5f8b77043ac50c40777be1486dd9ae06f89aec630ff64ba39950a717478c79ddac914d7495dc61cea7fbc75c0fad07ffc3cff5dc72abe02f96b86ca1dd9bad7ff1c5dad2ba3c0cbf1682ba654ecb9cc1b805d1e30f2fcd8c36ec5aabfe3f7c0ba66aa0374c4b80e9e749210ad3c5771c8e5384bb1776aa7583be34019877cee597f7) (k 8 13 0x3e6e8842b12e5a4eff60ee70f3be58f631fb0ab5dcc3e5d68bb4205aecdfd7ecddebb6abf8ffca0b3760b2f5f3a9d9709a758c00d2e779f7ff1fe8bca33471bfac2cb815cc74c0d8c3ebbcba733705fb20bfcaed647bd367c497278af3e56204bfc06317e4f1cb8b9785add9cc5dac295975f1ca0335e5cff63df2485bbef667616374c2fe51bdc78e17f83fb12bfc7ff94f135d88bb0697b178ac85e1bdb9fe879caafcb8b5fe02a18e06ddfbcfb085179717dae1b730c4be71bf2f96ff0f11d8f7defbd5d8f)))))) (br 134 (br 89 (k 8 13 0x78ebb0552997a7028c41f31f32e00343be69072603b1a9e670794f31852f42571c08b74e8215ffa5c1c8f16675da084bd3c723c28385f7e60525ffc4c16bb1f6c59c165c0f35def1e23cff612fcb0acbc6898d22fc4ea8ada6ec8f2f4e091304c103886da05cd2778e5f898b026bf1815f1ab96264305970c44a38ff8f2182999718ddf70282bc312053118e584e113196f284cb5b6112571c0b5) (br 98 (k 8 12 0x9f4207a701f95961b884295d38dc14dff9de387347091a8a22c7b5afd38620aa786baeaffe7f54d645e6136b84d1564035f114634fcc7753ff89afc78621feed4a70385e24e51b82d3ffa29bbb0144d7c4d2fcf8164c2c939faba5b35adcf80e162da1efcc0709a10c63cbd7e9c8e02aaa840b633e23c3671f42afb506f0cd9628e3578623aca779c177c6f8507188b09848e47d9ae668e861b735c2687ac2979b9721849ac9839098604f7ce21aaa6e5f0a3e0dc1508e618731588255833ce676e0a84b624ae381) (k 9 15 0x1abb3c4214d872a1628e0a6841c2814975f4feac799e0a03af83937b60a5f6a0414d7e487c928ba40a4942c6ec176be85f4dc039e45d20de3e5c6e132fe7818e2c369f1dffd16ec29fdda8357d620abe33f399ec4472f0a6e5cf791fb88fdda9b57c0eb96d1c018167cff5f2653b94d9a87d0bf4e6adc379ec46ecf8e0be4d09df7c5e165c13d2772fb117da872cf0bc29bbb17c3e1aa162051a32db8842930e62817f2d0b729e421416a790e7c703ac5dd38fb160b02e5e9f59254f7602daf4e8f975df7e63992e4cff7313abb1e7fb5427765b97a79f0affc2405432e23dbe267f99971887eefbb511c43ff4ee502f59ff3faa313fdf6056709e37a3a2eee3fbd9df427f8d962679bb0fd8b0cd04f4292b2a735e9e7f10c72f971ad85265cc7ca6931c9a7318ab8ba87bdd9b15914cf8f8cee6e6f83c565fef266b0bd8cc62ffb3bbce51085eba706e9647cf668cf2f8645d24757ef0bf3cb3aee3fb9b03d1c7f6d36e0bfbc23a1db4e5da3c5e0fa399eed40b3))) (br 137 (br 92 (k 8 13 0x18bf0ec780aeb2e45c63af701e03328f26048f08ac5de3f1cf87dee3ab6cf80f2e90317e22e930763edf42e71ef4e09a904db94d38cf5a16c4195a9713ee47994e2d0b6253988dbef1d8218fbc01d38ecb9844f58101f9762573e0fb2eb4322b93b3efa64c5e0eb7cc3ae046f9d927df4c91cbfde17e6f9f4c8bf580c219727dab8599700d0eb9aef7993d327cc1900f7c87ef3fe3c6f76a3a80558d324e7d69db897cb67804454efa14ffe8fae5e0d61164fe36262e6fb53fd0f5c6bad49848f737d0dca7a8d77d1b3bffe84d70d6f8b1fe451f8fb9b) (br 98 (k 9 15 0x13478bf1dd18420f467400db8e93026b0c49c7cf831231ab24ec136cb7fdc272534623a638e6b0f01846261e17c31d65ca872a1876178e8acb8840326d743a87a380c3a269a18f52b4f1e1300c01953fc4d26748bae07508bc2e5d144e3c881d35faa304f1a9a430fbad19502be3acb9ca9f624b81fc9e3bdc4bf70653454b3ac74ee2f8d45eaa358b4eeae2fc317cc446743c063aaf98dc9fdc165a763e9c0bfee63987118c4a7ab6bbcb859192fe291e62c8ea8d48c4128bd5241f05a33111caeb0c50c919ccee9a10b0ab5df7acb8210beb2e7545138f22be23cc96400cc8649fa613157462f73158d0e4cfd41f461957dafcdf29f5a3c399720bd8711e3462052cfff93a9890d9dcc37fc17596648747ae05f85ff11709471c19461b28d35cc5a1ee18cb8c463b4d70beb4e135b40fd68ce83ef543af82b5a75260fa3b0e790061bae23268b43dc086be71a318615acbbad9f6a0163af948ace48e2f887b85ff35c346fbea90986b7ea193514e53079302a1ffa11affd1cbc8e2d89b) (k 8 13 0x14f54f8a51e2d23029feed45a11915227da8889fe4f8fefcc7fa90fa0bfe8ec4d8873ab872ca307648f53efccea5569d46a81e4f70e357c398f805b0ed453e71fb8da5ad5cd88dd3b9936e6a46a210706898240285a81dfc6a6203c70341d1f7045184f491fb91e9c09aaa858c95f8618bb9df18c5d48d4b53a9d549892e1bdf987ff55267b136230a4fbc9ee1f5c6acc39cc5f2eb23a811a1195d1e1147ac935f1610ec3a7fb8be11f72ff0e39f72fc793eee5f874e21a90bd7c5fe518d38ea2c0fdcd834631452ee155f4606af9303ac22a71d69f30e00f7cb1c3811a1100bf807a930efcb4e29d048f2fc991e67294e10d39303ac2232d69188c0326040a47dda9d))) (br 98 (br 143 (br 99 (k 7 11 0x47047ab6a311fd4daea24eb1e17d52762bd6312b4176446fac6751efead68ceb1d712a1136837aa586f3c51d46d2c0b37daeaacf7a390b8ae708c42d75d353d5eb0548c7931dd2e8cea120b475e3aa849ef74d08e5ce0e236716347bd58f0317f0bbde3499d) (br 87 (k 8 14 0x18c78631c1fbe23290a7dbaf330fad592e5b19d6c423da75523172632ac82fef16e088f58232bf7ed16fdfd44d5b150af693d6dc26efba9bf6c43b68bad882a8d6c57d54d384c64262db623cc88f5b6d03169d498add6388ed933a947be11991bf465faf61cb6069318dbd7788db5e42aeb889ad9123e7369891e328edc43bc441ab71e322788d1cbf7c18ae26423018697eba1ee750291dc83e8ec482ac6d754633232d5609bb5d51826455d327f5f85a37da39560a2b2395ed4761c5a62311cab03d1c28142fda0870a9bd40907cefcb2bee8d09d) (k 8 12 0x11e2b3ab1c65b7515ed3a04e8f0db9d52c473758c3320b375b5d63ab0158ba8c4ea971462eb1c3561717a69145e96328f19e5ef470e98bc6580f93d2fb88cdb4e0cf523ee752356dc9814ea02f9627dba87938722bea0f262b338782aad89b4ce0fd638ac3e05367afc2693b1c2e258365d36fd78ce73385428ceeb1182b555188c2757d5b88a1551917aa90c8ecef84e372f065be4e2ffb3bbc328f6b9aab633ae9c23d61a0d13b737d6ebfdec4cb6723d2c29813ebd0a35c42588c8d7869337c235e25c7db25c4b35db80c2147bf09e67b9b))) (k 9 14 0x26033b84f94d9a81963f64e7753889f64e7309af85a0309af9135119dd4ff64e819d1a84e9fa707c8c4605c6afa750feb1728db26fdcfb6e9acd5b827731bfbea09f7e4215884e6e9b11b509c23df84629bdf19c8da8eb148cdeba90bc5407260d7fca86cbf593e0395d75f9708cc4d93e233136235fd704ec4977503afc78af73273baa7500fb57c0b039b0aec3b52dd3f7369594ec420bf72729c44223a8a83f2d4fac9c16ea259fc5bcc882b6a0523a7b0e2fa9f7369888dd69cb0e57a9f72740ce84663ac5cb58b12f1af85e311de60eb7205cde2c4b3fe35f2257b98e74e631e3511b737e6b4e3dab1ed0d8eb27d50174e0b626c6aac3eb0875d38a6da6d466da73a3c8b31e353b6db46fccbceb624e01c267110dc8d46a74981eea0bf2d190c192ea716a875f729dfe223ae710ff839fe8a26353a2c2c9b08fa82c9c797afcbc7)) (br 89 (k 9 14 0xdf197dc271cbef4e1ef5a3bad2be58a5debc23f55da7f264799ca0bf2cda4e9c8ecb5787f6ba4c8af8448e47dda8fe397591dab104f16799cdaf23d8708e07613c81db9b5e7da07613f5c2e31232ae13d5e7d87bfb81d84fd6a7dc47da47ee77476a039dfef5d39380d57c786bb1ea7e51fe62eeb43dad2e459323cc3fc788e4e9c8e3fd69322be29e3b948241d2412ffb37efe7da3823f7dc7ddb8a76c6bc9f7799603f9602eb4cb090be3af910068263414d0cfd599be4b3ab3635e149e8f4b33a708b1e64faa5b6d19a765bdf623489a43f5a710e19df4ed889884633bfb94f62634302b398c14c96f3f7c4e9e3881a0881a0aaa31a68cfdf0e2274e6331a9f747ac0a4640daa23f2472200d0413a5b7d3426474d19d74e4732de5bf2705fa112c48e47dda9dc8cfed6773fb59b89b56c02e8196c8f017ee96d75e12dae399c4918d096349af81) (br 143 (k 8 13 0x1ef6a6309eef11edb1fbf58cc438f7992603f9fbe07876c338cf78b7ef2deb4b672da6b5a70d9a8d24e8a47acf7b5c66d76a753aa2a1c1f1b864547ae9d498ceaf790e9c2f1929e2a3e3d602eb2d8ebadaff67779d4a58d6fde16f7c586487d65b8e6b5b874e6cd66b4bfbc21d0d2cb69a35efb5ccd3b562470cb6cc7b63c8a7388c46a6b8ef89652644713ed9b1e9991e5d3478666c94e7115c4128e5e3147b60d2d1ebb971c8ccd876bdc0d6b9fdb409167f6d85f547506edd71f4428eb8eb2a06a3d68b47a6dd8f6a23d2c1e1b5db0f788f5c1119b4b23c8935f) (br 161 (k 7 9 0x1666c4d8ff7d3aa92288c883e03a3970ff2ec4d8ff533e1b4f868874e2225e49fcdf2794e0dd79185d7f5c9f1a821c5f56de74e10bad93f3198288a9cdb10228d5fc9e85c0bfa9bad08a31609f5997924fbf846dc35f8f) (k 9 14 0x1dfeed8be8d1c629f3fd3ebe4c0fe58468f6d96274e1917c9f29b1dd19de3b51f70ca48e190cf3fbee06487abf3fb624e4f8cc5b47625b3ef786d40b049082c36229331f4586693c162986a7dcd835e636c47a6e4f269224e7355901edaf866a5bd33743e625b471c41f02b1237dee16f9b11f7b98bb93c2dc5cbc2fed91dd48c9af8b04fcc6c0b53f327dab7357751c9cdf7bb38f3b99cb7fe9f5f0996e7c118b03dbee03a3c2b248e162307b626bf4e31040e1974c88f4e238533624c4703d3825c7c3bef6c9c62529f16ec3f72188ca89afb537d6c6c85d5932051143fffd42722efa352053a82993d91f42fdd05ff1f5ba0bf942f91bfe1c7d4efef3d882c0a4c07b602ffb397af9bd614bbf30ca484324640a5ec46cb983f0c07460523758aa4d94e0b3621c6c590da1ff4fc61c6a3fda9748f107fd3ed64955fd797))))))))) (br 119 (br 134 (br 140 (br 138 (k 5 8 0x117860ceae865b2a49d7fa249ad7116373312a9e6b9e0e2996373367831f) (br 88 (k 8 12 0xa737ef279098bf93eba01f164ce3cd3c83e255912939201d06569d4f6e22c919eabb96886afaccfd7921de58307c9c284c7283b49cda7bf919ef636098d86eb0d86e1d20f7becf0a17ecb3d93ee04e5010f7cbfe1280c0a2502ed90d99efc4bcfbc942771de4c504c066cb9b7c136f81d284021cbe4e592abc508409e484e7fb27bd1390fdf21caabd129e2d07262ab) (k 9 15 0xce1184e84dc2340b45ec398a0172cc84214e8a2649f7184d2dd084e1419860b9f6c67938cf49158bf9f3b33f0bd807a725cbeb8a4db02541c9fe3384b9cf663dbf5a46aadb9dc2669b7dec6183b937fde514190e91177da850e5842fad94fe7f667fe9cdfeadb843fe217de795b32899e0f0c6577213fddc6af1f6dce88efbec306164944c306272d81c66330bdd0814d28419ef062692e89c88adca790fe8075386450b9e56046637337e80e27879e1df7e0c7332cf270a3fac618653a4aaeb3c290c87fed22485df4215b3d99af08cd84303ebf1cacd9fe42aae797f927ba1a23c8ff86870984484553879e45562c19799a70b719edffd95b314f2b8a35c083e481e642c182987f3e1924499c73cd285b839b))) (br 144 (br 136 (k 7 11 0x339f2189bff380e22714d86653d667c8a7346b85bb8a133e1f3fe86f3e36fe09f2a2db0054f66ff07be501e4f1ca6cc8a7367ba7930688704d8dc43b3f23b27d0177cfaaba0c7e2eb) (k 9 14 0xfb605ca05130c67106659bb2193577cfb0cfd7b2df2883b65b5486084dd8d1f4e52dbd939524f655093026f66be7ef117f24e1ed0866ce5544d608944a6cfbe7ae1176e2ce61aa1e16ecb30506655afde3e3e99614b62adcfc3f7543c33822f39383f0b864a0b3643248782b8ba5821d6b1073e130d153f5543f7f05c97be5ff16f954f2d87ea7fe8d02d818d845dec6d6f97fc2cb5bd8f66d6c98b73e73d61ac103c6ad9f938374f2763553cbffa34e63606c11be5ff1caf6364c4a25823952d11a8d165af993e70716da8b29d825935e3203107f468961a2b9adb3f18baf865ab6c87cf59ab9730c0f8d7fad25ec92b694d8d46a2dae73351717d1cff56c9d067e05b7899b1a8f66be41e658b03cd75f5b301fd7e0df241bcb5c7c7d4189cfc4ef5b5464e56ba28336141af955dfe07d5735ffd0c55c1fff43d6413787e76aa94f351452937f81ed70b872406aaab20d6a0a09e0b668b9ae7209fcd3ff73c5)) (br 136 (k 9 14 0x8aa7b094f0a417753c5c629c9dd4f420ff04686561fb3f84f31bfcb0ba177fc4dbf42610b14e184c171db313dc0a4241e10e7aba16fdaaca77134f0176c496d82ffe2e5081c9f2cf82439b2dda1418f6b609bb2a21be90ce472c141914e4266542dc268d10efa0c2eb1f14f6509a573107f6e5396094ff384e51062b943eaa850516715573941ae6cb72c5827253dca32bfcfb27dc1a657d98439ebb2fdf772c13b9de9fe482e532ccb27dc7d0e7208d707ba9c0b698869e9e77309fe9c3705c17e5ff0ff4e197cd3c0bc20a0b43ca4c0d43138ec32b8b954f398cb94a7f9c235c660d4f7285289cc51b26130efc33b898a616f38599ae6b82799f9a235d95860c2893602877b817589f53b684eeb61ec6f5ad84afa6fdd08f6360c92e5f75b39084dad9dd6df4b667d7442932d8fa830a659ad97e4e62833cbf23c8b3f48396678b4ee53f69eaa88a28dce5f9391eceed314c06a9bd93277bb04d4f3fe8a6510dce0b6b3b9687081) (br 96 (br 148 (k 7 12 0x196317198b4e317d79233cd8935c25570689a6c65018bb1aff06e191c5c38de697ccb046793dfa106833960dd5da8ca42e7e32eb67e64fb5db16f959d572d8f65fb0e350480db822e06d727bf1979a17d21b38fc776a0cf33f39ebf78eed65f9cd0f90ead83fe683bf64b2cbccb7be3571ab6734cbcdf54c9c3f1b229cde64e2ef98ff17fc737b09296583) (k 9 14 0x2d95ca229f44d735f95e0763f8dffbcd7ec0ce5f27f808a7fecf9fe024189e7c20f5c1f24d7f03b03d81892d51cc5012dc4cab9e5f3ac01b7e820660896fce509f3441209658336078e5ff32c188b0764e7e00f90077ce64e7e4b865767ece33e114ccfae4e48323419530ce7c22604dfadb990cf6ca3e947c0ce5324c7f279f12e2a8a79745f8ca2ab6493cdf712484dd85f9347797cf705feb852987f2413b9b1239be8d9dc26f73e92fe3d9240677511b6c8be673b0797fd0892277f145065d0dc1e50a738fc6eec263d997c8e7acc0c5113f35303fccf86543bfc24f783d8190412ffa27fc1a9906dff26c7fdb895505b8c153fe73c28738f2747943be737d419ff720c0f1ba9f23ba0d124b954f8336248dcec41b5d483db906e738fa83139fc5fb)) (br 124 (br 152 (k 7 11 0x32a2c1879d5d967e799f2727f084c187395de6e0fa7df7fc727a9e120c3e363373619f4c387d02e07f5a7ff4378555cf1e4b8d122c1419c90641d711db3f2729af45066c49ae0f3fcbb53c977fc925c2609b2db9cfa99fe0f09f2431c8b64e07b7c4f0cb7113b7ffdb9fa1) (br 80 (k 8 15 0x2494ea7a7c0882f6538bf873f794c9c7c02298fca31c564f0094f8e247b98db5506aecb7fded707f6c5bae85575ada487853e1c73d6365d9f87eae1ef3bebcfbb22db9cf89fb6054cb65b825b2a6be63efa840202edcb8b3af3e1b0d8f9cd4f9a14daf3e37ab8913e066d954f91e6fded70eba6d3e2dd90193685d754f0847bb33e3f4e21f905be5b7d519ff7904575c659ce7d76854ce4764b61a546c7e5aa84f9c432e66130317dcdf5d745707d018ab9a13f49c6a986cc5c3666098b86ccef854d4bee6fa26b9d1d72bcd4e63757415ebe88595b7b2dc7b88ecbae9cde1f084db62b96cabe8b6f) (br 72 (k 8 13 0x873dfe1960cb64e13eb1f17d6c27d62a04775b19dc0fde77d70b2e405dcd2db5c4973854e7c41a99dd1473425dd72da289a1a525d16de25336b8b625847b2a045b976b8965b534ec53168427137fe784ce4533f8a773867c131f211c842a78759ac6561d704b9ac2a6128ab285708b6ff5d2ec09835b19ef6b65408d5ae2dd5d331639eb827aec59514fd5c830d2a53d4a9b7809668310dc0fde378a4ce0d4c27418decfc835ddcf5e7c42015329e32e7ae679bc73e453ca9a8b07ebfd) (k 8 14 0xe6a7639059bf9de78f35e3db29449b7308cac2255c688cb06195bc58ca2685b20fd64f09ecf0784a3aa21d839c4593d389fb706a0821d76c749c06813b440d5f05562ea4011a7f06a614c378d6a917f20f2733cdec3446f0de34bf8366378e453f5e78fccf160bc21bf87078a632c2164febcf9d87e1fdaa85b0241a953cf6e3030a75e279ec212aaa83b00b7b7675afc5213d3b2ed3ecc9d9abb3124ece413c2c173b2bc4d9e78048ade3907c04ffd5c9f6f665127e0ca2836f1c89e494501cf6f1d8cc39d603c9cd62c37a9c5800ef93c8204c121a21bca6d7845824049d031e4421e4e1d33d9d139a2cae67854d5bc7306d9fd)))) (k 9 14 0x4904e49e49ff4152517ffbfe4ed0c4ecebbbf3880fe475d70ea63d91ec9e530e9c5d747f92f3ffa0edc2617ffc537b2a1a39aa41301a5ee328d7ff9bea102bca8bfe211af2e0f0c5379272486c1c4e1b77424f3c7d06fe9bf0c2632fe9bed78684e435ed7e1d8635fd1941afa3289a111405f9b07388a4132a4f89a9fd1099e4f0d4c650999508cb07aede378dfcd3f5b9ae0f0984c3d81835cf3873d5cdc3daf0d08a667917f21bdc0e199e7f9bd9ea79c9c216ecf1bd9e2fc6ead7e854ccf09f267e7833fcee4cff154fcb8bb7f9dc98ff3f4fcba11cdc0c1912e69fe4b8c8967fae9ff9c73420d8310dc0ff54c8a411cdc0c77262a8731d8727706db432fe47325820d73421e07292cfcc96081bdcee65e6875df49f0e47c33a127e9fdd145b8e78493eb7127c4a1ff185fef6135370353309b892effe84774a22bbc1e6fa20c5a3ae67b0986888b860c2777452ba2be0c6f1edb9395e4396ddc9be9f84c43fe8b27cfdb3)))))) (br 130 (br 87 (br 153 (k 7 11 0x773cc53b8eecf38efeba7eb466160f1bbae0f865d8abf7059cf5e1fae8e7dce6ef77fa2deb1e9f85621a7cc7f3872ae7ae450f1f02dcc9f0f7477fd116dc305d613544f0305e7dc17ed316b9f7bbcf1c47e651820789783724bbfcf8e63997478a07ae4d71fbab) (br 123 (k 7 12 0x5128a10390d69733b3ceb3c98e107c3ff202a12dd521865aad397b605092183f7b88542fe19c3d58561f2e20d1fa4695a240e1ff234e5bf938ac47a18a310bab448b40e16fa63f1916c7c5f21f5095b48850c79427e15ffb847f36af278ee978a2ecaa26a8814b7bef8e1d0704abd) (k 9 13 0x15a300fdd0917ee210b986f76b116710cb1773167a312d65afdff2c1fdaf17738abe0665c4eac3f3b8176b83e28fdd26b0e7f55bdce3b8cd38acbe85542564287f0ac48a39c5b641a0b98839776277f46fd1a4579cc57eacb083f2c82a112cccf7490621f4e3f7ce119f998280543dcf5342708e0bd2a34bd028076f1dc5b7afc9aca74b8bf1e9b871f905e0951fa7f2bcc2a69d76c4e273ce5f3f4ec460f51d38bef284fdfc21733fb633219f94efe29b90fd7c8f211eae4bed3b7ae285f8d6778f27e3f8cc7e5f954306ec7f0fdafde332d8aeb7a2683f7f82672a5b3395d7e49c7cbb1062eb9ade93b3cb71ee90f6e558f48a7b7245f2c4587b725cb3f34f27adc3dce3e1eb756792dbd627e791cc7eec274ec5575b0c5016ad084827c84e3155cbf73b8fdac55eb316dec76f))) (br 135 (k 9 14 0x562c564bfe878a4b81e78743fec66216fb11081e53df0a00e7f822cc5e6376edb14c2a31be3bfec03ad05421ce0b5c510efe935b08dff51e7f234cd69a091ad35ec680b5933b872bfa3133d7cc323bdcfb1e88bc53fa319db9f48c150f905f8d048a990a8375464e82374def2a944631dd0ca17157d077b9fdac2f3827e210fc1e24733177edb0f563f4ac3c7ef33f7a255b970fa0a85fa734196f7c274f91280643292b0a0537dbe97f09465e93dd5dea62d11767850f01cc2b7147befe48a13eef7ee7c299f8abb3017f1c54cfe5c3490455d6b6b81a9fd88a941527acd7cc15d76de88dac0b6c73fd0aeb35db2fc29a308caeb5bd3e42cc3251cd1e903774265568cf86215215fc7c230b19bd1187e389f8cc29839d96659de0d5de35db777bf6209f813fac44a2dae25bdd2fd18e6a3d9b7c7a8f4f96f) (br 137 (br 103 (k 8 12 0x12d0d4848fe0693552feb0f1be33417106a642240992093f0d7577a9b5c22f6e59fd9f63ed3b7422f4e3fee8ff0ee19e40a42fe33f77ed487f6c87ff5d7d109be18497dcf09a1fbb9029fc554f40afe92843d89f6737d0dfbb0c39c97d6613ce1fcdfd6a42428f8d91b99953954e37a1016dfbbd7e1bf9aa71bf76e618cfdd050f8e03f04ef209ae44d78b4e135f44d0849726ff91f685cb07b81425fc20fd87cef22994ff4e1485538ec93421c83705f97587f3ca13d530873c18646ec12b0c1a2acc156e2f0e9) (k 9 14 0x7e867ca23b915745113bf485a2c16a713b942017148e45a0b9ea639e7eb9ca73391dcbf293bdefd80ba24dd226a9045f7043bc5287bb94e9ba0b0623781867aef47eae230f30994af30a4281a14e9149aa2478d26119de234223dd1185239b9550834715fe9f9ebf251173df59be6722be62eb9432931743ce6b6ba194ee91c468f49e1d382ca579c917c832fc51ca3be08d082ca778490e4f31ca7442be8a0af04687790a4f3ce133971709b74294214692442930449b92ff9eb0863a036faf8e53a37215f8210c11a34c922165226917e4293079951f228a8530b862a64dd1a26b5807c14d15dac69314827b91e34dd2a74df01e8c0f225403f93e08d455f00f0a139616be81e15087d530b29069514eb2eed61e8f99f88e66dde619e3f339b3b917dcc17fcf9a0d1d06afac914340b620b8fcf7618e6c48c7d661960dcf9a066088b31d08af8cd72332fcca1bcd64475f30994379ee9503f6247cc3fdd0a63f4d2f93527e823ce499896f)) (br 139 (br 138 (k 8 13 0x368f34b3119f8c456cc32524a127f2e36416fa6b91417244ae6f79a0e565096dcdf61867ebc3128b05b727133f5c2d9ab24848526d6de8a6457a7e0af0c3bd48b46211f51c42c8e2cdee9b90ccd99c5fa3d21370e8f6e59e9f24335d2852a66e213787a412528cb90775e88d7a20cd181d8558219e13aef2f71025714959425cc184cb9954cf2178ee3deb3fb) (br 123 (k 8 12 0x2189738a63f1ae170c4907f5888447499ccecce1c58179e187d4267af03db9fab1cc1508163e90c3b9109fb17a1f41569fae1c3674dcc97778963c2539213f6209450862dc9177f4f90fa5cc31214bea10a50851be904ded5bf9cc94d77f00f38bcb5cc93b0fd99aec41ae6b42fc6c8bccc29406057f1982991446d6dd32d91109903227572167f3abbe0762763f6625ce1a57895af0b86f30bf329033f82ea103994c38e98882ea1320de7577caa37c65b28a2e3a435f574393ccc285c8c3b7e48ca58ffb) (k 9 15 0x5542e1147026bc37ec8e460797321472c8db3941cd4ee519f6b4485cfbc1fcc747d2db6acfc42fb10b8b3add3305d720d47cc2b6e9628a4638474c2ef8961606dcb3260b0910685fc317f0b5ccb80baff66412bd832e6b882d581d0dc807beab9734bd0a7573716e78260e5b881d482ab5f3d081e5207e7f2895ae0f57f79c393d67986b7c5c8d26252e42b2169ce205c4d0d1d9e7ef10b9a3953158b3207b58680f0a19466e9ae674fe091c6fa40cc185df038df1284cbf8e1578ba4ef077e9077c7df3922972514a526f9beb3a498a42a1ce34a11de3918ee86267ab873a498ca1ed977c2eb04ac4e4244a2926120a84ffc8948b6c4a47606474380a3bc27efcf30e99f6bc53447947a688f14477d935b45290c6b96793ca2d735ccd6630e979e70136f5e4d4ab65b2cf33f0f6b9d5c3385d0c0aa7991ee76f585ca179623d04dca3208c412cd172e50c55d48b29509be21d725157ec257386160f5633dbb7233e782878dd84516ec2b243dd4b1cdc9))) (br 145 (br 147 (k 7 11 0x189f9570784a7e4e26f4fcee5c4ad7e4130e3983f637c7793caab848e470727d692e55c1ffb47790b529ff35525de555b651393cd97d6c36b67914fdd14b24c5c6485c6688fb9f6b1a47af89f867da9b657ad99e8a565) (br 69 (k 8 16 0x7fef1859f5c35467c67935e02a3e8eb10f39acd22f17208d5f05b38ccaf333f17f380cceafa2943f378ca1954dbc77170e4601b099738641f0d5442ca097f3f822399b781e4ac212b7b2e70c9ffa63306765b967ab9f6c170590dce91fc3e7c23a73d91c34f7ab982eb91f4851e903f054e1fac6eeb8ca5cebeae1ae8f747e6b9982e08ff3a593cc3d3b2cc6e67ef07e343f0a20fd95b31205197388ed31fe08ff4fac0ace9651387b967a4d6298fefbcc213ff36b0a2994fad2738218f92cc3c29a3b4c7adf825135f81ea9be438df24fce57d1223ea88beaf95467c7df8f1867c47cfaccc333bde37f0d7866ec9d3e694d9cc5f921a54f997dbc1125f33f04ade5c86be6c6239fa6d566d2071cfd36f887556cfdb) (br 56 (k 8 14 0x6b3fa30aa9fe9c77e92b0ca342aaaf59f877877e917c5575abce1c8ef09025fd8835feb5b567d8aadc9ff4cf86ce6fb674fe15b00ed334c1d62db5b4ce64b04372dd33f961fb57291ad18789f3623e623d7a69c5a3f13e4390e4ac778bef20db9e9b95575879d3048337cdd384b2815534cf669f5bd2db64104c3aaa8c52169dfc7cb91ebc8663f7a69f2aaeb1bb38dd33f9b38b10cca6e5e74a3b29e447b2fcdc91894dd871f0b7841b9794606d2eb99c3fecf2058afdde1eaee4b98e445236b630d7a5391ae41db10fa38517dcdad1bfc9) (br 186 (k 8 13 0x2fcfb54ce33577232c9da137b4c03a1dde0e7ec1639562303fecef17d72d543041c87e08843f4e07cde4304821b4fe90fd3dc884af5555d6330ff6433323f0e1614fa6e44c3824e7ee09b1a4662477fdcfe13ed1c35d9a1e91f6873884fe09720a5399e92e42477fdcf9ba5a42120deb23ee96d38f8d3046663aa02bc362d306e4431dbd943dd65f17c43ac0f17cd9096d38f9bc3287e9c222dcbfb16eacfdb04a252bdc0c12dc0cae099683bbf5c5245c3fec36732566160f7d81e061c5abb906586114bccbe00f61cd343ae3c9) (k 9 14 0x19465918f199f0cb793ed66bf0e8f264920dbd291dc383214ddfc4bc792b29a47bf657c7c23ec7f32a12b490a0793d66caf0af41120a6f54970f972979f8f107052e6468ddfacbe97378be0143e3f5c91add33ec8834f57fb0f7f350cb999fb633b30c8940602fbc69f8dc662bcf3e3d93118a5095850f6527e7bcf652cc421eaaeb0c4b5f4333bc27ec4ae6867abcf9bc8f4f9c9f1fa9ca43f1214052f973ce7c4b0bdd27d4e6fce3ef39b972ccde96507e14253f1b9b4609829f814d8155c176f87859f4225a0c25859f1181e17588cfc0785348dee519ba7014d88cfc4bf8d68cfa5ace136b1a6e4db3375acd26c5e1003af6b13ed7af4467af016176feb0880b3f1fae6c29161bd75f3399c06579b2be8a53c91dafab948ac8d2f39212cde7393ba2f9b1ef97733f148b43c34d253b425accfb3f348b9f028ac8ccc4b12e3c287ebb6f71))))) (br 147 (k 8 14 0x7eabcc13c950f643e16ab85f1b921e7f055452ad894a4df9463ce733a304b9c4fc1ef23eb4131b7a7bc7f165b7a3f93f6e1dc307eaa82a4f8d3f7f7b276b60fc6c5a5c2af5572dfd8dd5a3a1fa7c6dbbfa502d45b23f9505a88a9101c3e6c7f06c6eac10f5601a74d6112b6e184a5738cf2b0632adad1f1444d514a5f7b2889a67a294be440bdd1032a6b2fcdd4b6e482fdb998fe3367921e155b038628180a5d7b2618cf256c7b8529b8e06c1a5cf40a9f6768cc458f4831f2b6608c460d4c332e84a7305efd87b2256e8c2317ea4258f90374bb0ed8dbd0f653b860dcaa138f2a2d071dbc55c1e6114dbfb47067046f584c1a1c4770b6bf0dadb086dfc9f239b0a47ce4fadc171e9fd1e9) (br 149 (br 136 (k 7 11 0x3339212bdac9506e66584e9cd6ae0e70cca9045594fe1049949057ca8ce6e579eb1b9cf74e62ff5db1f0e70594a2e611412b841582e7ac2e9cdba2a46db78caaf2bf93caf3f9944a17843797ea729c17575ef9e444c2225f8fe65a71bca70e304a9058466aa9059482fe4c5f3afde41c69c2fcbe46d9b) (k 9 16 0x1acd8255f825493cc19d7c132ff5c12a49a2376e8539569ebb61261b5a920e70554f08a494778b70ca69db9b46671844fd9ba49ce8d68ce4c10b9fe2edd9d7c379f11b3cdd7d28ce9689ac5f07c7f971fe0a52aa2f6135115e5c5299d7cce2f9f932a442be7f543f198fccfc3feb59fca9f67d893ed2839fb03c193cc7df36b399cccca8e6d3d63e4bb590c5577799fdb19905570f9aa82557585f699f6d583240a2553b77f095ec8adb36ac0d76ce5b87f2a26b79f4e17e778956d2e3742baed8862a625f9ba979b4e48ac260a84c20a9afeda061de3e02885a65fc9371c09290494bd923dacca92d917ca9b00315d621bd9155fb67d903152d96e18b895b91f6cd484f308f2799be174ab588d552bc8ed3926c3649374dbd91508603ddd6475f0871da7ced97e4724b642e95218adb08bc95be72e2b0a5b233505cab9e10be818be547a70c579db222302e899f998faaa5c836e6d51f399cfdc90e6cc7c9c58b2c16f)) (k 8 13 0x5b0fbed6837fb661f8169754fdf2c5bcce666a9abfab2790ef41b9c22d134b9a396266aefdb029bbfe90ddfc3bdfb2e28cedfa7da5eda06137b16e7120c3cb62f5559f63cfdad06e955f01edb712e733288fe44866c41fb3ff3d701faa1176efe67b916ae490ccce6dc73825bba0b28c1855286798f286dcf83a2b4e0b79439c330b26b6538efd53603fb942b41c538f94e6e384a3bd686edcc31f90614b5ee53bfb660ff74258b7cb8b435ee5e588fbe63ef9eb85b36f1cdec12d87e62542d3538fd05e6463c965)))))))) (br 136 (br 123 (br 146 (k 8 13 0xa4097d1a263e9054c37c5091784328a49c27cb6065b7385dca295b6f996d44827dd564109f2c5b17aa17c5ef8d7521772048b0bf175dab78a6e6824097d16c4623edc81d4e1862889cef14f14a76555432c141c2e181d101eaac113e584f9429ba75f80ea784079ba0f1413d95ca03c590ccb072c6b2973a76a9aa04155872c9d55358a75d0cdf3ea89be4ea6113cbae9f45b78b97e933549d5b7) (br 152 (k 8 15 0xdf81c1f391bc6f4385a1584276f554c2263e8df045f8310e868594e4fd11dfeb71b8ca730c1ab41c8a51261b73ee0897596171a765db88ce3b217191340d940709e199836360f081585badf8278666de1b07b7577a980e2d0e70c18dd8528617bf7ce424827b07861de5a129620d0c6fc27230c1968967389847eb085d6374a108525e1c10f6db9ccdd68b42a5945acfd09f706db2bc8edbe12bacfc94f731b194cbc30413c265220913ee1de2221cb025958413de0c5d722817f4265f22f3d605ee0509c27d64adc1cef81e1db0f) (br 158 (k 8 12 0x25f41384be8b1ddad4802f17980236da99ccdf0392db01c07b90e63b26e12d8795e00db2723c999402476eba4764d6fc22c65250049c0765b696dc5b6e057ecb755f854c0dc20f831dccbccdd01dbdb4b18b95e4cb624af74dc6ee1cb913553bc2708b5a6bb59841aa23651e7ae0cb2b09875c1a9821ed939baca2df35a961483133778340db0f6aa9b3842bfd3b939dc6f84e76e28140dfd5900db008de2e1b712ba35e59cd3eb79dd84ae9dc1b8ecb70e64f18629ac946f54048a7eab2d8302ed30da0c0c3907fa342295a10c3bf498cb0205ae282838b84d5ca2fa23c6a8abf0adb9035584e8a45fd591ae53145b7633ddacee120cd10d8b85ab3) (k 9 13 0x169dedf8c2b448ac5b2b39b8569de04729de2ddf8b44dd85bcb426f1475c2cef168b896c3b0ef168917aa378c22cc2b4ef03ede2d3bc1b8313aa159de32b089bb9c59814b426137b28c5d67ef73f5144223976cee13d63303835096fedd86c4ae64e2d0e567f4291b8a452b27b7aa1e3570529420514f75681f8e23960ee9c381bc3be83faea5bc47107df61d996fd089063ecbef165ac213bca79bdf59437bee1533f422cbae7239b09bd9e1d9bbef1ad841b6e28445942ca5aa6611cc8b2eb8385284e1d6906e1c536ba96f0a2a6b4615b96168f88b29cb31996c0bfa34664c4a66b43c6f6fceec2395bfc396b4ee0ef868f2270e8f1be1f2844dff72ec0b4c2de1c6f021bfd7794472c98ac84d6b62ab841c673badaddd613bc1c39679a8feeb685be28bb9)))) (br 138 (br 125 (k 8 14 0x131bbf86e7f439f6139ebfa98600bf8b005e8044e09a9b7fb1ce080905e9ba4efe0c4df75fc5836f42c027acc514a513a0afdc4b06db9bff372c161377584e6c372a6296e9ba0ea0f9aa54c56bf7d1cf779a2d89be4195ee683e6985be469aa60ae8dbe4d16dfc865bfbcc10ae5bd62d92a6bd36e8ae32edeb83dd4f3b8856f2c3a7444ab69a5bd70409aa020ffcd71825b2b9cd6f58e707762991c38e799dd2883e6a90e58b5f8be05cee5913c20f9854f87fb108eba837a3b90a99df5c2f89baea0defdc30a487c8b0a42ff50c0b42df8f6715cf359e7) (k 8 13 0x1adba6b966e9ec8017b22ca6dfc8297a29e6e59ca64fd22a0cb8ea9e8c2775b61e6e59ca6ec533722c7a567eb55726598839606eab2f940414c141998a03aa60a988b075ccb4516442230f31339ee8de5bd7f0e8a78702ff7798139dddb621c2470e7507cd52a6008d0a6bcb636282ad7ccdfb64e70e11592973105ea2db462c2604d789fa6158d1332cfcb11dd288d17998409a9e1cff67284dcd7a72991eab3f4677a4fee19cd3b9e9316d0b54cef4e690e6bc3e62b339)) (br 103 (br 125 (k 9 14 0x1f04c843e77813d1484a83535c41353dbc766e81cae306a63717cdf229a1858cb2641d384e9f1d8a603c31b8bdd2181426c2cc07866bf0984f2d4f8efd3059aa42a78cc2f2cd7e14a31c82cef8ec17bbcd22610504be8140bdf14c1e18778ff4f57581866aba0e58cc2c2643607417199afd080aa601fee1812fa8367ab84c03db888682e49e0ad383ef34f02d44ef271d82dcddd6f7621891c9182883760507c4e5d05c25026fe5bcae214a31c803c73fa987c47e5bc7639890fbcd18291e182c0edf752cf223aae827208f96ad3c41fb11debf223dfd39e4cd0c2c390e682e4d543ea0c535eecd64c93c3903853d1a992c2fcae2873984dd6153309e45be8a48e7953c28c137f30b5cf306a64b0e69df82e2db985ba52166e83e02778cbc26e474efe2330a087f7c4c311908a7a305a1f230fda39ce74d) (k 8 14 0x566615eb0a33af10958a4b6af74015216181638576c29a3bf8a619c3b75e7585086af5b326733d09633cdfc6ebc85672917115137ae50c9baf3cc0770f9ca62eb06759adedb172e539ade5ee83ea7ba309855ce68fcc52bc29998172603e42043cb96753c25aaae60b17ca333998d7f1f58f219021234b94619c35f599333855fcd12141c7ee4725258359db04d14950641212511c1f9531b2516e4a5dc1c720c537d045f4dcd2bab9f3459e1393c9c3bc96dcf75fc374cf73f8f6dc71fcdf2099ee7721bdb624521fc2ad9dc81a9863943cdd865daf856f6deb1e9aedf456f59931fd1c19534a6e8a665a937c8f75fc8e69b7c4c3055715db30e55572c72e5efc7f122f0b1)) (br 148 (k 8 14 0x11cce530aeb14edf93748a2ef97f0dcef212084d58576d188277c71dd1299ad89969bad6b68fc904844cdd1beb21db46a43c260a68fcbef396e20a263d21addd0cde86aeaab7e0f335be47b1f3f7075fe5c37a435a10c9bd2b6c86172ae1931e81985ca70ee4e7e51833071f59c9bf02bf83a17c87434e41cc3520c9bdb198ae96fde431d0661db254d82331daf0723e8967064329e0e51acb7578cf32a1fdb8b49477870b798b528ea987de63d6e0a0c5cefd5cdc7d47cd6a58e1dd7f965c8b639de12052e4ef32d1bfc3dd149ba2796291c96f2d2c2a32fba2f309ed9905314f7e09de437602747cd6db8195325a3470be75855428dd054b0778753463702a5a112d1c877e3ce59cde91ccd6909ce765) (br 143 (br 125 (k 8 13 0x32227359dee88667b29825432c88cd1ee08a915e443bcd6052ba113c1a226b59bb755e54614d29fad5e3426dd7e9e4e4520cd12605d637dd3bc2605ce05d687b9d0dd74e88dda3dc53e1a3d9c54fa0b39aa7e715323e94eea682c322745ba29e44ad7a53de28b716853ca1ee39add3473534a8478ae77f70ef1ca6ee84d8f3771701cfa16675db37cfd673a678a14e2af27b1753c689a6ea5db5f) (k 9 13 0x5be406a9f947c2791ba9d60ead06c57f0266a8d68341b9c285f463742bd9029491581b71f4e1c2877955afe0a428173b7479ced4ef2bee70e130d5c422b56ea47b14c0a851c6af854a274d59eb034a4284b1aee0293a6b714429ddbeb149510d1c29cd25935beedb0f1fc5ba709f7f8416dbf28417d7153bfa30cd59186a5f2546fe3fe109d04a6d950b64e5b8a845b27563d8146efc56fe1b91a95b06ae42f9d63f94846a4e8febe61052bb7bac416f34e85a74283425e68cd126289d25dd04d9928953417e52748a943dc727448f191b9c06afc1771ecf267de38a2827b1aee4c296a5f8bac831332f759c475f1d1ace8a6aabdbba684dbacf445a2620d4fec626f1cd6cc6869b317ccfac66ab931730d18265f231cae1098349b1c542dcb45014dc777d44b63eedb39)) (k 9 15 0xb4eecc37fd00edfa9e1fb390b5a828277b269763413a686feac80a34bb14bd47ac3a4a25a21ca191f31a8dee1e138877e0f72c87ece594303dd1c9ddcdb206f37d13413bf8362ee89addb62989ad9c2528c4d11c4e8703315d91fd3518738798ca46456a0790c1a9007ab824e13a909f7b6dc20a37f2b308f653456c3629848dea9e25826dc3c4b0991ac9e458ec430e1c8fd2620e2a9e7a8c3ee43a196e8ef0e1d195300ba5b2851dc3558341d56870f0c373dc34e598a638753fd6114eb119588a275a2573462bfd59068a51eb0dc9c0a6634373bd6f70f14f39c55a39a99cd2d18a637e56b787fd37d5e1bace1ce653d2a9e1238cc95691c25555bf5bc38264a66b4877784ab51c96133b88378766ab885ccc2df4b1e37e56b484ef739053d4a9e10b9a7aaa14526fcf49d961d0da746268b497dc7b96a739208834a732d39a269a05c75a61a174d341ee85973f9)))))) (br 126 (br 139 (br 140 (k 8 13 0x196c98518cf3ac30c8320c7c29963991074190d68e61c46bf3252fce6bb7a272486465b0e2112597e5b117a2d26077420f2cadec842ae14cc0a664cd467c7db2e4f687ce48dccc17c8e79e0732d260c7f58518635efbd9319b5096f4d571e074618f6df8f4a3d8f62fda88466b52f90944f24f31279838c0c14dd68f9455e792fc0bac66d40cd1e6b74d528665b5e5780c344a8a22e27d12607399c034512408049628d909febb4424f346250ef49e79c1c00e735b326843137e62cb3032041e05dac2c19b) (br 92 (k 8 13 0x1f4797d439f276357d1efb936619f924b8a7c01af266b9e8d9f2d73809bd9f199c4799f029b12c4268609e705229174b8ca7783e183f6b86ceee2f41a0d12794393f0c22939742453289bd7d069960c7d1733f0c3a456a5790da93ceb47c438a791280c6d6c986755e286c7e24338155d7235f24df44a6abb15e6c4d125c360cf27bc7d9c413aff27e3ec898af6afbe5af9d6ab) (k 9 15 0x62240e169d131f0c918aede2b01cac08e632c4adbc2b5a0779911953251fdd18959cd61ccf531fd60990453e62588ac283ef79cde90b86a9ad9f0af744219567b9d57862520c299c1ae612e73a3e0949e742b4fd6202409a8d738f8dc55f3ab229cc68149b14bf20977f9c5a83b22efd0d89014754cb9dd67dfa31cf2ce644d79e1ba1cfad0081cf4e647a51d5b9c7cd6360a6b6e39a30d8d43ceac3c7a3d364df3aec9f3d5dbc8905aa6ab725cfea98fd6e29dcb7a325de48646f419861b06c426136c8978a3d270c2db76c87aef96a5b6efa1ecfc30d4ae013b9d69766b92090e868f7bdc4c9335028d0803063d071ce19129cf9ab4b907812090bee20f972d92b9bdcb05b72a62dad0f2dbd227e82883fb9cfd09ad5ccddf435554ee26f9d6f91f0e666e43dbe8b48ee4465a3e810fa07332e05e7108cc9976c824c3e991397171135b04f3207de37d0634ce4c35726adb5737d3de3db95289eb7c83e679d915b87ab3f))) (br 138 (k 8 12 0x63cd18321f11464ed859f87fb0568c7c72c3b069279a99245d00c1d712fcd6deb1065186e9da3223d19110f54e71ffb8601c854c3b894c37a110d4510dee7564194cf4f2530f643f05f4d6b6f629e4f48a3002e5346864343be0dfc94d186c182b46276deb13f1cbfa830baf467e61b831f19c7ee732f5c34219677817b143a8311720ff6196cc4832a3f5b98c32fc7922f856c0918e5b51418572efa3e8848746391cd692d4955c504fec5b1b4201a2838e4421d0d94d542671defb2db59abb88b6cafaf44f8cb2a3c18fb3) (br 140 (k 9 13 0x14fac5bbb6c2ac251d6f633c72e7657b3746faed8380a743aa2330ebe26570875945f6edb222f9bacf856c5f276cf19b7ae28e501d61332ad8fd3a3df3ce447ee72890eb8be43dee8837bd6678e5ce12e767bdd10cad3377bdf333ed838b65403e8850bfe6b627ba26abc7be79c884a6a2516495ef9e71280e5b8b89ee8b6d310f9bd96cc677ae2c90f744930609bd9199535f7cd7334219055979925982432070c19115fbbdca01faf3ef8d35386bf49268628a69d9cd2c258ca3377edb81e09eb0cbba960492973839b0ded8fd3a08c3b7ca19673991652d844dd33f5db13ca716f5e5c5219244774cfd632e7e6f40479c9dd03bcbfa92652a328ce49b33c9a1a3653cf79eb831947288b3ff4cf86541187ba035cfd75818281edf3ad1f) (k 9 13 0xd6e1cfec1f25185307cf8fd681d656113005944d9fd9ba3f14b38fc98a6d7258fcd813e5279a30da7c262d0be049aab3b0fff45cebc9564479462aed5288e67eb7cab1fbcc07cbbcaaea24f83fdc52e4261d33c479a3fb06dcc3f1a8ce61922cb060cca931a7cde834929d975ca4fb28553ecc7ab93f19e4878b93873ffd398fd97cad1f0e6a60da9b775fec7bdae6d57007de536bd1198fd682a93cdeb10be6a8c6b2744df85b3e5d1a07f0d583f464fe1fbe6083f6a499b0e72482051842570c2b1ae67eb41c660f17fec6a1643f99f8ac6207ab3f0b50b37dcf813ccfd616b6be4c223d620a16a5f020a59fd9ad59b8a07534274447ba4197ca81108cfef389a830aaf8b4e85a034532f33f00426cfecc4d91bb)))) (br 122 (br 135 (k 8 12 0x1dce6b6525b29074615b70adbae2ee14cc8ad5cadbf626b7d85a57fa0e0756fd95f708b9ecbf518738baaac4a117ee77ee0e70aabd8f7f607158e667efb91462557580e7322f17f407b616fd95f7f2317d9cddc0e2aa8a07420d735bd55704fc35e1c7b419d815837b41d635535aed9acd47e2ed9c6ad5b072081758d685fad43585c5c675a360c0531d76e28116f55dc0e7e90c1bfa0e290d0a84426e4edfab714b7dc25a61d2a8ff1eee17ec79427eadea89db5adb7071ffbab9f) (k 9 15 0x679d5b123d15c196e48b6240ee8567f53e29263eb02d3bdbfd8830b53e2ab3f15868ad9e0b1c6ca0973cc49b008343a7acfe0ff58699efcd932d124dc71a874ce9aa3119f49f5a698d6cdfa5a3ca98d50a382341547ad6d319e7f5a6b4707983eeb66128e6c7c8e06b9a15a1d2fa88570468d7e4823fcd1838a24d5a10ef89207d699d1e61c06371d24e7df2abe1f9a7cc218e6c193f376888e14d93224f93ed46c733f4fac9963bc413bd17209bbce7049aaae50839c142ad55d602cf94e33ac2d019f3560b520b394fac1a5b3fcff44f85290294b5029b27c6f9bfc500628df5b3e6fa686688073216cfc78d158499c1639b1a8fa0313ee993ed628460345592199208b3ac6c573e379859ce03eb0173b59be1b1aad870b4ef16f287e02254c092b0344ef7bb)) (br 124 (br 135 (k 9 15 0x1aa7e816fc3d9f1ee78f90dbc1df7607d187a779763e0b430dbc14cca305df8ac159def5bc560bbf35f9f9763d6619ef59eb2d87dbf0562e08f6d950211a2e0f7571eb345d58ac8c177e7eab8663e619f158de7cfc86465b3f4f96f7e4f8907c9f4a2367efee06a6255b009f8b6e79e3e3d88bf79f7bf605735b2ed9e540a117e7763de7eb359acab8ad177b1ca269533caf5a2f6c0897e60125c5d2a7eebb6df1c6bb60ff720955238647eda308caaeb5b1efbfd85c481aedbc1a3d8ba3e02545db39f1ec8185dbbd6395bc14fff4fb0d758fc0e7abeb8f9e676e2143df71cdedb56006dab19b9feb787e399ffe81516de7d9fdb29c5d1960eb468b90515ac8a2e955b60cb983e9608baca0517e4f89ee84127b27d28031e01bb148eb9aabac399492a9b79ce7c29418d12f33f27c175fe895944f8920a2a927d28e684f9f451fbcd8206deaf9) (br 138 (br 86 (k 9 14 0x9df3628a4e6a5651171be573e38b681d811c3f352948d759c39f8dfcf7348e73595bc77fa10eca6ec737426eeb58dbaee123994a985a86124f02329cf09530b5fd6c824091a0945c3720f6596088bf8cbc206891770595fc2900a565f3eba1352835481b574ccaed604faba5db32bfafa2d8dc13644d478ae375742c9fb5398d86d16ae8068d78533b21136f644c38d93c2bbce6c775d2edcd0da38bfa3f0f84b6615b83b1d56da551de688ee0eed544d73787dd308ff1c426b7db27964e6a3dbb55308e6a68ca7edbaeb73f49f5d8d9cd1776b5f88a9877e9cc1aa6ddad7efefb0cee521ec930f03b374542bce55398ac78be27a684d4a0340d7805a9f8d425f35748a52b744ae115adb73dde68d4be35e6355376351a8adb1cde1cfaa426a98e1e8ad95c55299462316f76391c8e4604a82b8aa34a471165cf5e51b527615b609e7e15597013e0aaa45d1bf9fb1e1ab) (br 140 (k 6 10 0x6ebd9866c36ccd426e5b3caed86e95b661f316ff4028a1d7322b8869db16db22a6dbf45117b441fc89d14c53dd1a86d2b7024c9a9c3eec3e6328870ae7feb383) (br 92 (k 7 9 0x32e710267dc917c867dc9faa6f32abe91c5e46a866be132d12ed850d1c5e5f608cf10e6510e3793e7110e7d0b212ca4f8dfd5312ffaaf06581976fa5637cc1865194ee24c43b3db2873884d5bd) (k 9 14 0xd89117e1c9f5871f44bfae91c71e1c7d39c1ee85d932793fc3bea95327d61c4953d5522fc390507ba10bf70b7432bb7d53ae14b29f452017b68cdd14b779b9614f71f429efcdc33e29bb7a04f4a04f37fd23b60bfd5c547d234bcce69f46ee1ca232c1e79f7f54f9045d7835f374d42799ae9d8fdd77d521d2504f29f211eb1f52bd1b23b86e13f43ebb52fbafc3882be15e630953f54eb16c44677c84dda27409d160629617d0470a34aa63ae868879c45f6b374a77ce66e94c17d0a77d3b2ca11b8a5f68a994506297d04843be9ba9fd288dac9844fd71c3a9e8f110aa523d766f09ba01827ebf30e54d1df96576c3ae888efc21dfba496fb711ddc977ebafaa5ec37f1b265430fe4cca4610f388171b26fe4374d2fa98d94343be6e84605b9b20b2879c40b8d66ad9374a5bf9374a5cc02e632c50cf71aa7061946a4c65136cce207dcddd0987d496d3e6514a3c949faec32b04f12a0db9e4ad77ac4ad51bd3f)))) (br 137 (br 154 (k 6 10 0xd884379e29a386d981bd61a14ff5706f3c84adc8cf1f50b28356a28113b518a4f8fc6b5) (k 9 16 0x5614232c0a310c3f6a1695d13474b7f40a11960518a63f0c3a1c1f0870a98fc43b8622af8fc3f0a04d50e08e0eb11a98fa47ae06df50c3be1d550b61b084365458283554ac92052d028f7432d1a2b508c90ddc30cd9167cc2613ea12b0748ad4fcbe8c08b37443824d14a241268a15840f8d682f14554986f0a15224e10821594824d5524a327c5548e7103727afdbbae237bf60d07e37d7f0c3f4fb501568e068dc186ca884ca47040bfebf0fd0c1f31f45ce67f470d3e6efac8a2a298a7bf044329157f42730ab57a3e6f90968eed5cde9f9847f3d21a18a06a13d14d1260d2b5b3e07bac7fc30ca2a49883be3fd108bc342ca3bbd8e6cef0d8b48e09fa46a4a7416a1b0b67dacee21658f84246ee2cb7f3f6a1332918aa8ef7f530ec0fdfd24a23f87f986eb461f8743457ed68825bf6526a4cdd0360f5c72fc39487871f850fd19fa1de8c7c0a4185a38f72228d108eb28ee1aad68141582747f6b6a8c0f9)) (k 9 14 0x33de424832d812a02c18be15e72472db2f81dd19f2445c099e2ae830be7580555e88cfd6e6f4862ca719fcc164c19b374467e8e7d8b40ab10a0c3d2665218acfd1c11e884ae0f98f83f335cbd098dab1e89fe1c7bba6af9f7235cc888d7379ea46e3630fecfa5fb07c6e39de23ed9967467fda120cfd3a4473fb4720d1c7c430bb9117fb03ba21ee94cdd1ee82ed902c968b5c1666083e85c29b5df48706648e7a172799b0430edae35737a2d3d664317721abf37a24f3d7fb9f1221014ef1ecd51bf4872c35259c42d58e7963209566c296e0a05361dfba1de447c229f9905fa9b7409eb8a299111235051bbff4480d196a0b3a7e19368f2c19824bbf5ec0b3f6ee5ab025b398533bf0fe8656c491e3219b61aed72c6ac26b8cc383ce287e7b09088cc30c92c7ed7524a4e7dfc4b96a10ef1b90b667103f9e19cf89fd1086c491c8e5f86c49de20ecb4ef47097b07ed5ee4f61225a9e50a00991dee50d84c551a87ed675d309a7e3695ed588e255a5f9ba9f022d6795bd8b44b4227efcf7)))) (br 135 (k 8 12 0x1ec954c7b65612d834a9a8dd4ebf23510bd89d9d05b53dd107bf2b4681005b85fa98a7f6de0d4f6ad9e083d6afefb6fee095fcfcb6257f15e76bf22761afe045315bf48b9f84bfafedf1411755cfc679533f5bf8e6fe151ff99f9f66eaedfc023ed17cb2b3fb81fbcbb2de7976a7dc0c5dfda389f97609eabbf3dfd4c0a9f9fda928cf17faedbd02fd4c5922f0e7ffa3d868a795e6ca0d4501fd3cba82579eb0954cdd2d370a5a8a7afd092e325f9fdb0a8d4ba35b5258a00aaa35175765fc17ff20685250ae8fe5453c3d7cc268cb3ca8879e33aedc71f) (k 9 13 0x22ef7e4736eb3bdc904bca5f7b1b0208759ec97c8cf0ce54b243bc840c51ece54a7313399ca944d279e496c03c3086bd2e16702649081f99b33899281220f7ca920e052fadbd06c282a4798950f3c18f81de430468b5062983cce6012149820e33d1054cc19259c7e0ffec83e3f74caf32243092f884279c5bb09dbd9ce5b3225128bf217704cfd984a4dc16256e53cd17c83ceec6bb621c114ebe6514a641ea2f0c52f22c017b2419edc9f88bc7cf142aa12a6070a67e47ce7da3b5f9c183f5229cb06ec33772539de8fb790b90ed8fc65c31b038846c4c10779bb9622fab8e545e1dc86c65c3b3f12259730c7a7ea47c1551ee60aa8f73e682441dcc305a9320f61dce76f0640667048529a212d9f7ccf1474cd7224cd87b7f1fd6e2cede12090aa5cbf43eff965cbf4324d9dac1f093f42740f7)))))))) tree2))
set_option maxHeartbeats 0 in
private theorem tree4 : ClosedState 218 (0x2000000000000000000000000200400000000000000000000000000,0x1ff100000000000000000000000000) :=
 (br 127 (br 131 (br 136 (br 92 (k 8 13 0x35730a58b8b4ed79a8d47688f524745927cf3894fa6f994b3446a3b042b3ab42cbea88d4760857e679d5b9d57e5704c4913d7384c265be45244279c49b91f549bffb783ab626afd4c926524ab04f502ba95810afc15fffd133958b1fe5ca9e6c16f025f42eafca895494ff2aca1d0ead8ab29dc963a616fbf1e7f9272da9fe6fadf72da59cd751d50f2a9d584a9d0e8ad1afc61cadffe5cab39e7eb) (br 101 (k 7 11 0x21def944a844f17b3a396e4e53d84c8bf82dff112e82ab1e5fdb78eeac5a24195b96bf82bf157edbc2a353b8e08e66b84ca39931dee17596223bb76fdedbc5c46a7718656e65c7d7e46a3747a22611d71df1bca3baeaca2674377f6b1ef5470eb597f09944caad81) (br 89 (k 8 14 0xea69b7c4cca9a6f996899e755b5e6fa1abf587b3dee6784b280e11ef8dd969caf5f90a618a65cc3df1730c1c33f9a6b0e88dffb04ccaddfc72a3b9165ca19728635e0bf95cb9535ade47238ad699d9e568f7c8e6799e2d4518b96f5b5e2619ade37eb97b3bd94094e4aa5395df08d7866bcd388b29e504a7790caaff0335829a34d4f2a8c2d33eca89aabe0957a334d31de391dfedc79df9e63a31356ef91dd48e8cb95b5ef78c5ac2b63f93579accf1526e15bdfabf) (k 8 16 0x5a9a14d4d78cf457cce776fe63bb7db33d8c7fafef8a8a59e37ffdbd60b8b74ef2b357aef9ae85daadf6f55f8dd3a84c2f5e65148ec94eab7fbf2415eb2d76f95465b55bd57e3d826be4c2e21d847fbe9e2ffc26e278b29e9baad795e64aa2aaf118debe6eaafd6efb50e6b3dc1679e7f1157fcdb87fdd1fd72de75329ab5c0aafd7c67e68652adccfd4e6a6a49813329477f75afb85f6fff0a88f5a9b6611d5fe6547dfce473ba596c55d7303b5f3aa9466f806391e8cf173444fbff29fce10ef1129fc9cc572d95be31601e18e5b91605799ae132f5add5f8dcb596296726b7045a659debf98c2179c984ed9cd6f5f92bf)))) (br 144 (br 132 (k 7 10 0x8851164b3b330208814399c33ce353fcb338d49a7edc99f63f00458ff7422023a1d3f33c6b441022d47658778cb8874b3f04e483a932e40cfc85c4b4381161d00e7169f804b4271b300ebaf) (br 134 (k 7 11 0xd63f55fdb7e9acb67e22efd8e63117334fffc2d8b2a039f936e15f9b9fe1763eb0afc4c13e39fe26dff4248fc0612b03dfff1ac32176baf9de7318afcc67e147aec120906bc496e382c67165d26318498ee60ff8a7b60a8b179316aa7ffe8b8c6cf3b1d94ec5e2767ece26185b9257ffe67338b179329e3feb3) (k 9 14 0x16c08ed875166672bd9854df6a3a6b4b2f0c378440d12bf1c713bce0a20beb3263399ce8ef9d2c30a3e73b1b30d50ec396d29ccd4afc4adc33af4ece9fad0b7726bac6a9673105bd57f6e18d7e47df0e114186de1abfb5bf40a5008abf827bbe793799e04bce68063a7744b4abf2afe9cf719d2d9170fa4ff4ce12e75931dbe6802cfac116f55fdb778e0ab58b2571d3bc7f35f97d1e430e45cd9fb6e635b0bf0e172be88fd027db7a59d957e67897ef759d68b074be5796f9b8e38031adb0d55f6ec3a17358fb6d2b73de02135fd6d28766dbb827bfb55a7e8c863ba5fb098b19f72fb6605fe8fd8e44e1c25df155b86331685974ecb84a1d25eeb60b03eb2e9af2fedbc665b865201ff52e94377d1a84ad668b64466cbb78d4af1fda93168b4dd347f2a7609f8e1ff56c5be68cd0e5ba4f698d65e2b963ba51d33df0fc6a12cebf18963fae618fe72aae13fb1616f5f9f886293f9f857ff7d7e430bbf7459c9ff))) (br 132 (k 9 14 0xa709acb04465a33594824cfc1ab3df04ad0e82e3a3da7d877bd08cef7b0212948b1f846f524ba129a6ec8822483e29a090fcd341f17b3ec4bb952ca6fcf411dbdd7c71ed944fc4651352cc4ac2335a25610bd6b4c2d4a04c73a67be37e8e743a9a1d5f7365208093dde37dec27f6291ed28fc5274255f291e9d264f83b0fc1d3f461fad07609303a4bbef63defe3b03172741daf8e0e895a416fc9b30f674253710e92bdef8417b3a7357bd2aca1c7386537293f0eba2a9610e05b8af6b6535a3522c23cad1670ab574b667894b5c538c6f0a81a22361d6948f0de925d00598a4873fef5e4c35975ef6e132352734552c016fe38fc27e2945a2d26fe985fafa148900bd462c1fb1f7138c9096f09ae5e27a04c62f8e78a894e723a5d2d9b51e27e7730bdda77296f1e84c7e67de4f3cb0084caf1316be578998d94e82983b21cfccccb32f68fd8e3925fc20666cec3f520fbf09d9ee3af82646dea4ba19718ca7e2d171c71c5a0f4e32cb48c3bd94088d8dfde91) (br 152 (k 8 13 0x4ed1bbb5191c8cb5a6472d0e8771a3df08eafc987a5bcc4917ebc6288afd196a50ca14927247461c8be8f6a5e585a942a333a2f8253bc5dc7f77827e1e8517c57e5a66293da0857f0fc143f5a67de498c636eb9821d2f0afe38093b045eccb65f1ec5deeb5bffcee61f13181db86fdf8d7e15fc71eb746239c824eedffeccc2318904e3b6fff005e8afd1adf20cb4f8cde3305da0ba7b7f32d4f1c52df8afdbd188e7e25c4c29d1ff8d99c9104ade13dc070a04fb8afca5bd983bfc9be3813dc5a141d66de093bb363ed0994e2bf8e13636672318901c5ecd0bdb84c63d5c4a26fa2472cc00d95844c2f8e7) (br 100 (k 7 10 0x96e52c29f73bb34fc2c48b9163f6f057e09e75d74733ff782c796e7ed4637a2bf4afe29f19bc678933ccf6f4e5385af8759e179e5847bcf3a27bed023b54e74b96faf8afc790ebc866b659e71297ee731c6e29c88df9ce97c0afcfc4857e15f917f465c83a9638decf0c633a2bf01d0b92b73f39fd) (br 140 (k 9 15 0x3902daabf3a15f87bcf793a8c369dcf2f8be016a97383f35b099f3dd9e5097383566853fff17ddccd013917c3bdc3b3b072747edc73eef129c24ec3da0e7e85f6f1844b3c167d75fbe59edfe237ed8615e74bede0be5913e39f9c5b2afe9ce855f9444db726da75f089afc984236eafcafc0903dd18b1a9299e743a1bdcdb25d6788fde519ca8ebdfae857912bf78ae2de03b0c96aeff4c1635665b4a8188b9e2ec9514fbf72ebda1aef994675e32af8248f7e075ece43a8fb8d4156accb69467ef99d9f5e77c40d13686fb57c1fa3df8cbce65a3ee15e77cb7e6713e25e118b32845ca74097b1b4da947ef6228f7e0fc759a1ab7f20d59adf6879127467793a543ad51d386b4e02768f226bcebd8756c1d7b6fd181ee1ed9a1cfe857a5890d9f24b67b35facc37efdca2bfb995844e71942f8e3) (k 8 13 0x758d4fc83f1eae7cd3ffc2bf771285cec7eb74e81382ca77da0e816d4a96077699408cb4f00597bc3157eb255fdb1772246e9458f7e74a257e12970370ef2095c6883aa56e08e53a5f730c372bf0532427fc9283b174dbcb9cd6b7e6e4585f02cafcd7ea617b18d5f5b9fb78387ff67fae8eecd6c99e796799febad933f7f076a60afc4d83b22ff31e7cec6d335fa0afdec6f4b07644661d9afd1afc15ffa637ef69b077e41ad3f90fa7ffa5aa9d759bfedc16c6da0aff7c63dfb2857e3a4fc82c57e44d6c7fe289d0740ee877689718036febcfb97f))))))) (br 125 (br 134 (k 9 16 0x9b7e59931824dff83ea1591093ce09087684acd734e6247b26de025be19b4d76f7db713273131cc4899902f9f34864bb4166fdb9f8e509dde258fc7960910f871b28627b78a46fb604b7f3637d11528de66bdb7f222a50494a98a86068ecfab3ac8ecd9366fc8fe539bcf1e7b119fc80763e51edaa4e6fdca7772a50dbda16e1b3699c6d9af633938cd0d9d0a5c21b1fadc25e6ab9cd61bf7c3f39e7282d8e2845f94ce3573d8731a21f76e3aa45c585ffb42f6de3d3151ede98af9ce7a62a7e6fc33f9ee5dc60cd879e099744dd5ce6c4c72e4a47f955b24f30f7ad7de87e361b6d1fbb893821939db688197bda3f7d23dccd5c4819d7f6a4e5732b8c2843cc7e73c66b399f8971a688e4112f69711cf5ec2416950853ac2dcc163f4bab9c49ce254149c63359647ce7e9603b1873ddef665cbb796d8e099ea0dbd98de5e8946b9d2fc11aa82f415fc17b364123dcdee312209d2f88f7a6cf25b37ac798f3dc74e0d751f5e039ea9f59b23f190c6fe2fad7c33ec9e531d90b36c6d7ce4e9) (br 130 (k 9 15 0x31913da5c1b637f319af9c57e339acdf6e54836c6a466b71bc535d3e9c53ca7a5dc94e927b7f5f07ea798dfe08b9a79fe4bdea1d3d19d2c4a2d7c3305bd85fcf8601fca5ce25c6b41b661b7f0a840b52b918d4ae4c74efe3d8a087ba2bae71cc4d82432b90f76f635a25a49af18430cd8524915dcd82613dc57e4152decfec14c97dd287b5caf9ca57ede1e950cfb9421def619dd29b1b99fa829bcfc10f74a7b07ed97edc94e35838ef21ef0cc6b437f3551fe7f31c421edcb7db8425a5183f61697425ed4f6f29c27045f09a78afd5377e58b6de9c6fe4d582f4d82c6e52cf1ee88a9d135ad282d7c0245547f7fb6f0742c982bf8241374de8f76b4a10dcf3f20984d3cf4de7208ecd38cd7f0905bca0bd1343b5ee64718dc6c69f31355ee663d6a43763d74e3d5c82dfd7e4e9) (br 132 (k 8 14 0xabb123b729163700a96639a93f0a51f589544e6dc6f009bfed48b0faa4d56e7e9a45027bf81e09051719ad141f89bfae51dedbcd71ece8c64a9a2aec7ad8811bc2c7e198fe0dc9ad8c7fbfb710b64a0588040edc4bb787e6362054e59900915043d1381e08940752cd3f02589e87b7f1fae4f57c0eef00f24d53f189e81cb4b11c7ef4474b1e9fdc8f6972905a3afb7854f61bf540bd74f4a05a68de91ae9e25d553bf2887b326f013a19eb8fd48749202fb47163f5f139c134a9d398feddf0718d701e39d0cd3ac4077a04c6e7243729b6c614a3b66bf4018ae73a251b92c7d538c6fcdfc76cd04fe82739d4d1880ea52799f91) (br 136 (br 88 (k 8 13 0x398a616be15f97c38857e7a6cfb5ca917c8e169a208084b0405343884a2605efb82ccd484af615f97f1737bf309844b6ecd218de3e787a374b38753b913568a7e6aab0f1d19cc1c415fc14d04cafcd8262a84cbbdd0f91bf3ba4ce2cc926794b3b9129681c3a43c394859dca61f91984e5cbda9edd15477598f63fb6f052ab8b0777c96774a0b7dc1da9883f66f929cd2fca119a77f31c1b29af733ec3eefb34dfdd989) (br 93 (k 7 12 0xe61bf66cd37f78f0c458112ca733af2c337a1637e063e7825cf4b11fcd160b7d1cd48e6a689e0b1ddd530592d44a47a7519dce69d5a23fb864336aaddd6773de6dfc95ee641734d2bdcd491) (k 9 15 0x7b53c7b326a94f2a29773294464773862694f3b3cdb9d3750cdc6ea6d87bccbe732f8b1e97f5c91f69a251882db96f323ed8534425a28feeaf0c5de1875abb5d4f9f3453e1b082ca529dcdfbda9e746984fb89f9a6f9087674956fba9e3ec9f2daa19efc16664c09d182d675cdecc85f7f4e2172a5de1f9092c7c8befe2f3dbc33e19d35d98b626a55c54f169993160b0380b2745ec2337053bd2cfb0b8898b293bc0f965787534f61dea488a44d4784ca68a502797dcaf536c3bc84cd3deaf26a79df2a60b12d9ebe1347984a4ca51960b6fee536c0a6e2fd3caf1967b79ddd0e83a6a68c10ea68cd6ca79daf2a0ca502a9e7432536f5810ff4e125b15e6802556e19bbbe01c078f0c52cc37e3d71476dd1604c312449bd0c2adc5a6812a66fae20935f8de3b04a682c078fba97960e6b625f45853cd85183de6c4b7dcb939a7d62a6196c171d82703c323b17cd3980f6d2c2a26520bc29adfc8fe8e210fef2fadcc31e190c6fe3927c84dfdb8b05824df5ed63d1e9afcdfc76559e79b))) (br 124 (br 135 (k 6 9 0x49bf3f1b4cd0b12ab824df82777993afcc7cadfe58df9e63231ccb411bfb0871d1b3ce56f059d66c5213cc1297541744a11ec8f9) (k 9 15 0x1b509b4da85ca643bc87c83bc87cfd8cd19a6c259d0eb9c30cb3d9ed32cdd1b2bf33409cc2d8cc6fe09e168687c891e40889e87b029fb18cd028b9fc5ac7e794f233f698fcdc86dee9c334fc7ac66c6346fbf277867e98f544a80b2f92e5a2e220473337a2be18b36174fe3959a0159e58145ccb1748e3131c8e3f017bf82043d66160bdf8fd031f3c3f0fce8a30529b47fcc8d3c5222e2c639c5727e72c7238b8bf484e58e2c22e2cb58cfd344ae62516f39544a7b7713ce62d171e7325c6253944bde8874ef8e3c166c1fdb1d63af0488fee974bcf9a149b09a523ce82cb7991ee60bbdd2e34df22507bee9688cd7342497729ec98fe3f0b4ac69ad6e61f8d7863fb90582d2b9ea8168d0e3db89ca66013f0b59dc8f71f2c1d022d7b1ad4c7fab8a8faa426b582e5d19f52895adccb6e627dcb257b9b59d87e4c8dc59d633538909d23b2d8e138a9c12d1d309c6cc5b1dfd1f5d744b9bffb1d9befa946c9f4a8bcf6f)) (br 118 (k 8 14 0xcf219387b32319dcfee0e97c08be941ca790c29dc9ff7123f85b785c9f8933c45fccf33d9a10a00b3c024a87b8be9d802734a87b838536bdcb7ad084233b3388853bad0702fb8759b2dbfecb667f304e3398cf1b7f4406fafe1ae4f6cd049eccfe84af2db1ebdf822f3727ba76e04e164534225c812e4f7ee35e1089decf4b90cbdd3eb0124255adef33a5384b847b6ecd0cb398dcf2d19e4fe16c345f3c1dd5c73d636f613020ce1331644f3a542319d0dc30082e9dc79c32c2cf6627b8e6d5463552cd56e5b9625cf02c7ed5dec24c5d4f02118b6f84d26dfa2c6973afc7) (k 9 13 0x18c77810050a586c358ea985a1039e1087f72543b0cdfa52081127590cd80e7d3cdf86e186d29398c63b93f338a6162a99d8ccc1098c72aa2cec65ce37233c3098b4204ee7dcec79a27a83723ce71b434f121b9b2760b6ea4157163b253e7384718a4f257e6d282df624d70c3389de57e1967924779afe767d8f457fe4f2fedc9d8fecbeeb413ee67becce7f1641f257edfa1020e250591711709669f9cc6e2bf268240e979619b0f3c3344e73629ea76e1eee54e74d63d92e72bff21ed576583a84ef0ef7a0979b91081b7b34d09de055cb13dc33f38cf9eaba153c67a13bf7e06390c272d00e33f2717d8b0afe389c5ae7e14ce22d1f9a3715f8dd48df9d1ba909459726f04afd34a2c65a52239ddf853728e03b72bfe6f935ca229ad633a1f8050dfc3f43b93ed736e21fae72fb8f2a68e373fdf944f20e097f5076a615dba38b1289a896caed704afcc84a57e057fbe70e5346e618587d6e09e735f6e4eeb4fc2bf31efe3e76f))))))) (br 119 (br 134 (br 79 (k 6 8 0xa3a14852609f2bdeaf2a04caec4acb62b1dbc593fc14e8acef1da803dc4dc5ce53780992661378ae4f3ce21b0852ceb) (k 9 15 0x465b169530074864abfcb621357ae09b33109e7f22afdacc33b67b32dbecefa5fadcd6531b0ae5dbd57f0c4a6a7e9778e9849e78e1935196c4ae5cd20dfbc37aeaffc0861bf5f6659ec465fd86d9e9c3047ed7867feb6709cd387330c0670b3376c8042a028adffa153799f57e1bf3cdc304d09fadf9e38dc531e5d75b9c3c33fd9e1d235b3db8364c6b6e8706d819bebd981559279c387cfcd370b39f3e1ab1637a08130213ce8429fe0c859f9313b3921661f8500bc5e4887f49e7566733832a661ce4c0986aff4854af33f08661b790ccfc357e33c662eb62fa29f3cfd19e0557f0cc22655f8e8bbc364dd9098bce846e1b9910e7c3a40d94e45cfffc92364db8d7e6abc430c924f3ab070ff135f5bc5c643f4a165af0c329237fe17e4bf49e717c3a2fc5af0d72c4a3666187dcf0d99c23793621b22c2ad66136615babf1fb2e450a8dcb8b6f86108ab58105b7aafdb8be266a117f45b7aafccf3ba5f23b97ea7379e382584613661abf860863898155fb70e5fe01261c9bf43873e9df)) (br 136 (br 133 (k 6 10 0x8e5a6123eb12c6ed985ad6c93e1d82c2405f37b5a17c748b386cce1354d54703aebc2d3a338ce1361bb7be0d8b6bb7c36656c0201c237e2e3ebcb) (k 9 14 0x3fce5d51de897c66d5e8b5846be17727f65b1904d1911dc8f856cefcb37e2d3bc46fe7d91c891cce123dbdd0be26fe1fb0d7c4c42a799c2b6543a5f610cc7d63d864af6e829d1ed449f70bf1f583227f7873810af1317ca61a791d84cb397547fa7ff7a1532ed96c9a063fb08fe8c3ff2867b85de3f957bfe7719b5fecfe4e087f4615195b8e2dab6702dd357992604d8b8a9e53cead839661de42dc8c98feb63729ecf095169fc5b8431413def6f745a564634c3daae4c4d1356b9a337cf7fc29a39c95feac8431c53cdcead14faf0e92a68a43bd1d2d127dc2693239cd4d2e1ce3ff3998477fe599059993ee7f0991db11f39b8599e1366fabc217bfe470eb733c2149b184dadbd093d5f4f47afc95ee51b9881138eab3052663717dc980b664f7e2bc58b6fd164f96e4c25b4614add130a126365722321ce1d308139c7b7311610857dcdc5931ae167e4c226135309b70398207533bb0ebc3048984e0b3fb00222d5df4604f0b468624018279112e937f6f)) (br 130 (k 9 15 0x1ac58d82ef7f920960ed4c530b7eb721f21fd0815ed9f9076b912d09b0f486e75f91fc845c6e64c503a7e6b37043f05dcc9ee4ec7e291fa2cff54129afd4c16fd6fe40bee8a410b9372de0cc8afe6d08508be7396d25dcfc5cc92481c266bdfca15a1ce484accdaae7e888b4733922ecd574e27e19b78d8666d5719840d575a7f2e49378dd6ece6c09e7c1d8c907724924983b16e5ccb78d8b059ae4938b5c7378716de3d4919f0c06a736cc672de1ce1dba1bf5fa1739093f4245be8b4207ef0b3d6e0e1d7e72fa5a377accfee4357d0be2dae3f37f5c914edcdbfab1b8a70c2de7ae0533148154ed9aebef3ac560739c90956f9ce796f83bde08b6addde81c03ab095a7e3d14edc1c6bc941ee73671eb75621a10a24a13d1084f70e4255b33612a997304ac2612251d1382cdbfec7339679aa282e952215e548b968872c340c8f1172956b162105f2a5c7f7a611ea5ed859b7dd0312e2dbcd807fb0d8d75b32d0e44239e6aa17e39217eb584bf78630f9fcc7) (br 124 (br 133 (k 7 11 0x1ac37a30986c2299cd2c536bc319ea632d7c6f5c47e5d9424ec47c30c3a616b046a3ab6877c567f2e40b90ed4c7f410feecaafae2da3f2fa15db14a3a1c47575ec22b004f6afc9e44d2a7952de4ec67fbde466d8946085bcb6272ce6447f570c5816be2b6a2b3a1d23ed8713dad) (k 9 14 0x1274478c89b67d81274336c0ee867a12b02f3ac10c5aae33218bb9127f0cfd9389cf5c2d584fc9b3cb94262dddfb0c8b0e4b077c6a3574c436a95cd69ba13c5ab3f3edac927e04e78244d59b33c7d8ff7e8c118605ceebccfc2243ab40d3c2b163c9c96c48be47a5cbee5b7ba67824659f849ddb2a17dec5fa788bf2eb026137ccfb6f4865b562cdc714de4667f1fccd4c295333f2453995e748c723809ffaa7e7d768872f911465c82257f449ca231c579f9cf75ae2895cc156bdf8e1f8ed79fa7dc235290fd28279546112b0cb7f2e1ae267b2ccb920272d9e5d22f2e23f22524a3ef8d6bccfc273464ae1fefae8b075fc02e533f0977c6ad93d03b09e0ae9465cb8640b5e68b2e451333a3ff21d249fbf93354cf024e2ccfd117fc24b9ca7f3224bfab2713f5fc8c38215bf9967f862b5786ad93fe104638866e4ff0c5a16f)) (br 126 (k 8 13 0xb5076776fc32f2df720b97d6f3f14f039fadfd0b9030de4134306be7bb3ceb508922d026b39649bee619ace1c26bc6f67867933f73e931e7bad663bc1039695701cb40403f76b02f3884c6c462704ef2e2177d2d03ef37c6efa09e8a4a77a7adf25b16abe9e39ad077a7eac32226756333cd1039cded3c29bcc12b336ffb374d4679d02ee87b3bc3d93439fb82a21cfeba659ba8bb64a7b7c27297c5f2b6c7b3513b35faf80e1976544a28733f7edeb11bbad8364ad68f603ebbdc206b7f7386a847ba3afc9accd9c133586ceec86add9f7c222df2fae82a450d16f09738279c13ceec8279f7d099c1cdc7) (br 138 (k 7 11 0xfd0e711725c9ba53ff2182e7e87cc4d4aa6250e6654fec1c865b73531fc26a9f92288c75c40f445c9f9fc3e9fce20fa7f726fe46e7983b3387fe6e54e0825fd12c1da98ac04cfaa7f9d87789a2c99154331e15cb29df35b8fa2686129967530778aa8f6e1cd2bf894a7872c88a4a53e44aacf5dcbb7cdb90451704a9aa845175c422f2e2df0fe7d7638b) (k 9 14 0x22fd08bb72d35fe874d67f72423f408de7d3c191ecef0a6873c0f73f524030ab8b3f5fe76191b07e646cd4533a04cf93dc7e81492487ffbe69e53d3b4905dbabf1224ee9e7390cd9e45f7392734f2dcb6d9f9ac179ce66c1d35735a6e7fdc3673926b025784b59e65c94edf5f9a7845d0c7b22e2ee49c45baff60b496b0b4fc45c5dbf357eac4b9eb5cd7cf3b2762ad612eafc4a054c7a29d51cd13425a0738abf6e8973cecceb5571633e48366444439e05fc36562255f8099fb0d31b0dc1da986c365de34ca46c0a106d4c369622e764a45b7009175be41c43425b096dbd219283a066167076e4d75f9359e4423bc1c3bf7f8451053a2601f39bee042129c55d623cab8554225cc8399e2f081b6f9d98684a74b83833e5fd74e1db2eca762edd5fc7))))))) (br 134 (br 89 (br 130 (k 6 8 0x1dcae05d70ae76dcd5cdfc814337f5b4ed59f8532b9b88edc14fc6a47696e33c3e758f633821055bd91f4e2523b4c7f2a06029f8ccdd29e63dee3) (br 144 (k 7 12 0x1ac6aec8f439f7ef858c6cc1fe7339d8fdcf0c492e2592e2db87e14d6cc3dd617af82fd67b97df009be162f6e00eb0cefa8b1b305eb201eb9ebc53a5ca20a07582eeb55fdb007380a075fe9ab9bed871c412f1ef98d6f6e54a0b0bbd091cbe5ce51f928da55af9bd27394ce3dede62fb95286fce3f10ed9737cce2d44093) (k 9 15 0xf6e53edae8da4e6d8faa2bdedca0512260401ea8619acb9a005ed9f51cdaf07e04cb4efa1c70f7a9cd058e4e72840ded28a2f604984d6b2fa1c71ddb639adcdea4e139ae9ca818e5a2049871ce157e244f48d9008df66cb867caabf13844e26c45792bd1fa558c4d0715308427bb5e7026b5babf1facc0acb80fee71edfb0dbe3e786f37612715fab8e584489842e6e11c984486b022a98c07bb6b34016ffd027571c9470fd85bdf15025babf6d0de39b0e0c9cb0b3fdfae1803be2763394041c0709cda0ecd863549c0ff631b78e7f5b802976f1c99e6e970133c7281f71bed1beb3af3c70c62fdf6720142a78e632bddf3890093d221318bf7298dbe38cf364b6a2c6cebcabf3f5be189009fd6c9abc36f027fe99afb6e7ee7939ca13957fbf2e4d8f9))) (br 98 (k 9 14 0x1fe251235eb8e4de5e6ae6f04fde536e4e23d2e32bc727fb77a25f5c7be1eb10e2fc37a14054b190f738f72c013dce3d4b8d58c0e58f4a436b7ef9f135e02da9eef9aa3fbd8f05eb059ebde0be6a52711e6bb147bcbc4e16f637ae06166b80a0fef9f01f2e5c127e8389f197d6716049f51bc19af250e689edeea2c4b797b144c3dfd277f609fd8fdfbea729aaf59adc8ade3d0a4ec4177ef9aa57daa85dfbe0e2f3ff1822ed501f912b05c2ab572cfbce4e19b57ee43b6245f318bffb3b0cdb0f6d4c65d2feb6f338981297eeb6d70c2fabf2cfdcef426b655f8ce4cb0324d6f97fa1ba58976e67ec6f89abdb95e960defafe7ea35938046baed65e055037a038c2c709cb62ab984cd76cb664d7cc16d77f1ccb8dfaf1556a155f35e30d8dda97c5f5b3ab5f7b5cff04f6a861746b15ef5e2e6d5b36ebb5f37a2597c9df504cfa5f154739c7349c0737feffc7f5b1f75c312ed49b704e6c3d7f6ae6cd281772331fbd4c6cebc49fa75161efa99e38e2fbde75164c0ab) (br 101 (br 136 (k 7 11 0xd70b21671b19fb8dd0e6b35811b871c1aacb32b1993f0f3c590dc321c9fdf6ffe70e164fbedf48e1613f97e46fcfb363b6e18cf93e6a7dd601370c9f353fcdb31e79b5c6bc76dcc62fefc7cf84398b7b05f28ee9f7b1649bcb9c51e52f997dc093) (br 124 (k 8 12 0x3663122fb798c6c3d6f3e1d5bc766c8e78df417fbcd271af19e44865bcd6122e2df1cf2335fafb9f1ba588b8a65cc93a1c47e36d1ae1517b4d70bc69a2dfe8dfecc66d31b35e85b64d5155b0738f7df67c6632d3ec0ff5f600bb9ac0c8eec887dad932181fe8f42df473c6d9cfc208f7b279f6d2607b3f96720f67c6dd9794205d764f764b7d7e775bf33e6ae6c49cc129a09bf84cf8979f05a6b5990e44d1fcb7c3) (br 132 (k 7 11 0x2b190ccecdc47a88df70ca68057f382b8f78177eb79f19c64d86fef355e85cff349c1ab98bda02379ab85b5e7d9804e73edc973d944976f28818e26eb9cd2f8dfcc6f01a22f393318db3b4d23b6b9ae2cb5d033edd75b9fa47fdb33de6626956b198bb8df67cfb1d96d6c991bf0917ca595df0ec268ee1d1db64c6e1fef3e1) (k 9 14 0x13eddffbe2586f3e4eff4388b9df5cf618da647adb3e006d5e7cde104ee66bc7cf931cffc17feb6933f4e7fe271cdda4d0887cad79d98c4bd63fadb5a2c31e99a0b3d6063d0b36c66be7ff3593be68e66dad9d643f9b63676b6a4135bd88bbd9f27055fce6b24db8ffe533b5208b26b2ee536631ecfa163d9395cff1b93b59f09ffd591bdfd6f9b3567e8086f438670eb00e13d1d92c6ca3bb556696aa7313f9a3cf76b8c17beffcd6b6acd86a7fe1361a88bb37be308f33876b312ffa022fb096456f26f6bac5b0650f76e797fe1361aabdb0c4d134be2fcec3912fe49756deb3fad66f8dcd99e3919bed9e27c8d424330c3dd12607b8b25f1b97e1dbfc1ca3d67ec1c84f9098e42408598ece6c366b67083670a113ba2de09efb57b73c7)))) (br 149 (k 8 11 0x1bc78dfde47cf8698ef3c15a76fac2a17791ca97825d4545867c77bf3bc7dfaf0bcdcdf188bafd706d5e963597ab1babdaffed8af00ebc5cc20185de4e69ee67eb04e567c177adb64975f1f8c66a38e4ce7bdadaee2e696733eb3acfea86e8aac2b031cbcd657e30975f9c61ea15633f1ed4158f33ff9e40a6b566c3593959f6d438d6fa124aadeb6d6e6b0c2c8b1b45ebd7f3) (br 143 (k 8 11 0x1904a2b0f91b53b8619c3ae3a8874e1166f89dd7bbd134958b19ebddccfacbe398504618e5e15d7b08b1ef6a1877fe4ad9f5fbe6c9f2b27d4c57958961f261162bd2caf560be1abccc7b62985b5caf8a3f67c33d4fdd38423d0e35dfee3f4bf7296d3b7967f7af158cb3f5c7c64f9bed772a7f778df8e3547b955e2e5515e6433be1917ebf723c576786432abef96dddf4eafd35c67b91f6c587ea18e3dab2ff793) (k 8 15 0x1cca8bc9ce53f5e9ab6767c7014d9caa705b64943e7fe3de549f322559f578d8b21b262bcc32ffb6154fb5e4f0d4a99e9f26b68184cb6fa5791c2bf64c596cbfd309f5977af187de7bcf217c75977af36309b31717d79ff1f6c392b3698b9bf79bf27fa958b06c9c863b5df0a99fbe0b17fa64311e1bfee432a6d90f9865e4562c431daeb23959d4ad570cc11acaa48ceff8f2ef0bacb55f99423712516bf7c31af163715d7979b1f4177d78be65786d5719c59d90a8afbe842c9b2f27af2e4f8371da89fafb61677ceada13abd67984f8bead2676d8ed46d4b197fdb8f117a984ffa4db1c128a8e49ff579b087578b51e7ae11e19902ff8596fe7b38d2b20bfe6c7d43e63fdfd14db1daebd5)))))) (br 98 (br 140 (br 130 (k 7 12 0x973abd394442fbbbd844635f31f77b6ba943a39bf977ea85f2ecd37cea5bee22ead2ce509535af18ea56bce894d70cfd2b75ce3d0abe3ecfb05ea1870aee47bfa721c99a2e16431fbd5283b740c16ab3a6b5f177b7835d38bbc1db85de3956b1f73937f9) (br 126 (k 8 14 0xbf9ccc0de75fd614e76664612f7ce74b61d98bac5f19c04ef029a89eee235b735766196c6a3a25b3eb766bc6e846bce8235f6c2ef45256a6741d875ad8189a9dfbd7f7de88c22be1d1ab70477d7de8bbc9725cc9fb9c8f12ebcb33a1f9ee5e35c337cc8207cc4bd70c2614af6f960fd9c4cdeed92bd2cfb57b7ce2f95e7488384beeb63dd6351dd4d346eb035f22ebdf0054ebf186a9a56ce70e3343da12ab0099ee19b6c49dad97798cce565bf2d5b89d9908fe845b21d5c389e9da6961d0bd7ab11e64dc24f6af5f9cead) (br 118 (k 8 13 0x2c4d13c09fef86531ab1b64676cf731bb9ea585aab57f2d92bf39d1e82f947a02d796be118d58db3dc67467472e75f12579f657e7ee6ae11eef327d910dfa3326af5f9ce89d9137c16df46afcebfd422e27827b05dab82c45c244f46d9357759d9cd7dc317c3a4e0e84d7bdce259c3bef5712c27aad567288bbc8f4668bbcfbdecaf6fb395022749d4f6a3d860e9bf2f6375d18dbe8b8c1722fe27a303a4ec627ab1e8f6e4677a53d5fe8cd7e8386ab5270c95b3bdeffab7) (k 9 14 0x44c6146fbf85697b885f7f593b330537f0e082f49e85c5f335f6669433c65ade3b2c6150e8b85a649d9107aacefec9e2b3f475fbd56778f58cb7ed17dd06bddfb45c09ed92dc36f163ecef374b6d6fb3bdb8d6cd04f866b35dac94ba39935b277f5bc63ed7e4a70ffa0125b60bd61d1afeccc092a2e0b637f57e41d3207477a2e818c6f6deac1645ccd17dbc89cc6a2f387172e1745de9435e1c2a4ec66fcbcef925c7a3d8ad4dd861e9defb4a1754e179d15437435635634337f2ffac9733bd0778b22e818dddf84b20b996a6240f715fbe8f0f4bbfde05ab7912977bbb64df0a9aa56b6e0bf9a05b6416dd59db68c17c8efc6f9d37e3a055f2253c2d7b7f37e47b27ee817f9a1d177b039d9bab1ba30655e74af5fce2c4b8df7b1689f552e76afc673a5f6f00c3dc89797dc44089045b93b4b008cfe829bf2bd7c6b87617ed511f4c235edc2df4cd5ebd2f383f5)))) (br 143 (br 124 (k 8 12 0xac6f2bdf2d827ab16196b252bd0ca61b817293d0bfbc3aa7077cf253f7ef4df1fc82eebf0fead7c53371c3bff90ca9eace8d41d4ef3535acca5162b0895b0311c5bcfd7f438eaee9ad6af327df9c68c5b357a3786518b13e5f6b439d419df6bb7d7e38a478eac174d163bc7b7027ccab75f7d78ea65bb1f6cea53dd534ea6fa6b71d48841775fabaf3a3175b8f35c76bc12caa607dc39ea9b8c757f11e4bdc74eeeab62c33aede793f9af2e1966753340c7ffd1fce4f15fc89eadaad) (k 9 14 0x6625e1857beb326635b251778949f7d6e254ecafb6756ab03a17ecce679d84db89a375b09a9e76bc2ef3b27f0ea06fd6ab55ed0198bdc6a3bb4487405de43ac7aede08ebbcbf8da24fd566fc7dfd6f18f5c2dfddc45f3872ffe836326f8bdc1de13c482d5ed3de3ce3d7098bf145bff3431a5f73197799d7c4d258df9cdbe4ea986cdf320cf73cbf80c5cbf8fe09f72af6832de7f319fb72af5b712cf46b9bb515e3ee15845fda9778fb29f725b38fe7be4ee773dd794f4d56756a318d2cfb527eae4fd66ce351d19ee430e80ec9d85332292f9bceec85b1b6e6ea97a190cb725f70459ace5de5f8b5e13581bde4143837daa9e698d2f2c12630b3a4522db898f2fb89c5aa24fe5de647a4a29c63ded7af5f220b17d5736874c8f4ddce7466b8e6be91fbc67af3a674f86ee57c9f1972e3a646589390e97fdc37d735cabef895ef157d77d1f59cdc5ab261ee717d8e9ef6ba58aa82cef7d9fcf7b5d2c6a269fa7bafebf13529d562bcef0d77c95819beb7ef2da5811afebf253af43fbb20cce3dc15b5f7b5c76bcbbd6f5)) (k 7 11 0x1f666daac37561f55ed5a17c5de2fc1da987355ff8bede1da7dc84b3a732ef5a0de0b92fe43eb5b67feb6e8c1dea7b704fb92e5deac2d55c3a316c611f92b14c2ce9bad6f624bbec0b6e3dced58f4ac9c2e5032205a06f64f9b9be5c98fafb12e81ab5a0f6574c92e33629effce1c25ba16451f5))) (br 143 (br 136 (k 7 13 0x355a61d479a97f7c52795bee7daf84ffd9cb1cb024f1ef9754b1ebc85561861de6bf22da61eeb30c306ef5475f90cb545e587acb0ec14d1fd7f7d18f33e5b565b7a269d0a3e72ca26a747a47e5dbeeb48f351fc3dbff2d105b0816537b7f5f042abd104aa2cefa397dc98df98afad85f1d698397b97ac7b211ecef108cd57c94499fb6f2fbc7) (br 132 (k 7 13 0x1ae8c2c27f61aab8e14c98a6fe28947b945593162f99fb8bbc2fcec4cb55c760613e4d2c7f25eb8ee7fc226a60b5375cdc6a77a24c58271335b237fd289be7cbee4bb5ab066e5f74b8ce2d34bbe3990bbc477d9905df1f3e1233617785de0bbf6b3b51b97027ae32d41f73b1ada223e5c7f71e8d7089cfb3) (br 120 (k 8 12 0xdf94d114a3c6cbbc3d160b3d9482e77442ef0965ded47b29a2e9c13387bf2744abbbc74764d34ecbbda8326a574dcb864c2127899d8f06e9d7f6d274794c616526fd1184d77c5a172e74019a74f1a8e8166bb67631c31c1d4ec482d3b566d25dff7e1ff7e4429bf8fe122ff4bbd345162fbe36d1266a8e4564c2a2bdb1d818fe158b6f33db63a1c1ee893e55f37e4ecdde88b44be793ade679b77e512fc58e15a7eb) (k 9 14 0x4ec98f5dc3aa2ac6f37e65f7121de897c9a104f67abcf1c3d778ecc7a3784d08cb131fb80e6f09289aa12ef0322c75348ee5a23b93476aad6826acee1b5a8ea8f7177b31badc30d547bad9aea2b6cd5ad0bef4ceac5f0bed92efc23719ef4a2ae1eb288570f5db3c958adb98cd443d1184d77cdb31b26137530cee8cd6e9aeb862f9e074d54cb2068a457bf4c03c33cb31080e77bc87110319af675b39fbc73917c667e8b6f319a9f71da5fb92e1919624af19bf7276be26a76352fed1e858726589c7dc56a7eb43c705deb8a7c56396a378bed6ae38422f8b6f8a13ef5aeccb6a42c1677b717e9935c721b8ed4be26182c112ae2433bf66451104cfbf94ffb12e6c43a686ce33be59918d7c896dfb9f1f096c8ed7dac60cba611daed228078fbd10b6df2e2581c4f6cb33de3c7354c2c1ca3ed6a0d97d9953c23f8ef2a80d871a69de7d6b1)))) (br 140 (br 103 (k 7 10 0x11fad2e11ee99ce5207fedde90c661911eec34b25c43fd88e1b7566fa7621db8ce96ab9ba2ce110edfec0cb64979c19c6de3cdd1b70b75b24b05b4b787dc8a79e51e62b5d3d309feffaa5de6a84ef6139dde824f44f2f961eeb7705cbab10cdc9c6e2c37ef8fcb1) (br 118 (k 8 14 0x3ab54f611f967cb89ad69719fef26b5d1df887cc8fcec6cf0cd0f3ce844cbe5a2f44be7058635bcd2fec2de6672d973a1d357294799475c3560eab32cfbf21d56b4c6cf0ee2d744dd4b55cd655d8fec535137db24b8f37c4cee70638f3961f2cb67b3394accb72b3fd3394af5c3ee2b044ac59f63d2b7711d9da30eb542f10875ec2fd5abbe93c7d936f896dfa4f6ba72935ddba9df553942fc3af3af8be4515722ef44154d110ab5e7bd0330dbc8d84584d326ac2b44ed7c6bbdc6bb14e644f71b1) (k 8 13 0x9666f037f915dc8bac43b5aafe99cdca72977988f7bc783dfff2845ca8199d0ec2277ced97a7431c225eb0ba5f3fd033deff61c806177e12ae91e6fb5d4bfa617a0607407216cf3518c3ff86baf640f4f711efec218a6a88f6192ec786a74729d17c7a07df18721af7ff08fef8739dcac1cf72bb0f0c970ba8aadbf461ab7234363afc85de1ee3d88818a881b59703aae8f28745de65a9e22c43140c3116565c51319d57ca9a4b96d598cbbc9731a2e4d63cc6729a114d9cbc22dd67161172e35f1f65186ac631789f952e748afb88ffcabe298cf43ced0d8eb6f))) (k 9 16 0x3aa67fb74662131ac5fdc497459c44b93ea4115daf5c7b139188a46dc2d97e6d53ba5c9b1f22f827d25de05f30594d69fb0589102716dccf3c6e6621eead138971526c421c55adbb0ce641114b933744f945a356de0bf8a417b0ccb7ff943ae12d22e50def70ec17d71227bdf139d45f466f18f98bbbc5f771ffcb0ec5f3dbbef9caee4e8184423d4cf17c8a31188cc63c6ee53be42adf394dcec17b8c860bfb0c0d5b30524ee4479337e4edc3f5033dab67a411d73325cf5b9bf3d276123c6fcbe57bbded2e4fa9aa6acb8de7312377597c23bc12126c67ce5374843522cf9d838b939676adbc574f1bc299f5bca7ced184b1d9d9304cc0d18644f9a0937bec3620dec61b33749c4efae64447713e4436a1d1bda93728e6b1c3b3b930bbdde5f9ab5bb4d21e93b1b9a3348dfa92ec4c824c42ef311cd8d2dba3f23118b4c33acb89e7c73464b99a23e586ac177a985de5ce98666751ea31ee919aadbff9b)))))))) (br 129 (br 133 (br 119 (br 136 (k 7 12 0x1380e6b0c1422b46add09c29ba12f9855bc391ee61b20dcf9be443126a89dfd348f9c36e664b905bf877c91c21685dc86c17cbc413851ecac456bf883731b7a64df21b227332cf856409a749f2c290df30439e59da72e48db) (k 9 13 0x228876b24e3aa0e7f03f2cf98a3dc47b5914c9c53977f0a0d4fdf48ecb30c73b6ccf29da4e70fdaa10a9b5dfc595bf2147c920559da4c13ded71f459127693aa6a89c1f79ad22feac15bfbd85f7f921aebee724bf16a0c0a865c1b921db74f1c67ad6707f86241986cf9e3fa496cfe4e095a1638871c861ee27359ff117d5a2dcb848136d2638a636fe150878ff8a561f0cbfc8616ac3f721f558e61e33f3160faa398fcb9ae2b0380eab8b03a04494e57ea838782c1d0f0b021b8e2acec4bc78f3042fd1f2e53a5db5febbc0fcb87d9787e980703fcc9b1e9c5704791f10c7973b6cf20711703864e8ecb7f5c322e3e135c24146a85fefd79b23c01e2e5911f09675f988f1ffa76e4a33382812cf059205c3673385c21bc5db8e43053cb871c367fc19fe3f7d0a39ff829263e7423d82754d5024ed2514260abf1)) (br 134 (k 7 10 0x1a70b51ff1e19d79be532c8a30c1e58f996acb6014bf83c31c082aa7f6112618e075420daa8224c31c0a9dca7402e520c3f6f8bcff830a2f8bc35c3079c7c67830d60e4adc797) (br 107 (k 8 12 0x59d97297ee240a059da4a106b2f245bdc7c35487fda87fb5978a4bf7ea65b94ea7939ff986aec780f25e58c7c8243e050ad05cb2842a0bbae0373ebfed65c0ff90b15afc28781b17aba49dfce60bf7da80365b7e3c7b027086ccf0f7fd527029fe2bccbe35c5799ae2abf5747f750287bc8dd669bc87fc22e8feb9da81e4f2f1c7f43276b40967ad1f3bc7116185eb45c4ad9f3b25c972feec46bad218ad6ced84e405517f9684c5c351d1572c49846be5ad47d53545f8c3aa2697ef665fa81) (k 9 16 0x1e3dca23ccbe0edb1bf4e1988f30eb8b2ebc53855c0e651e07d691cbb0fdc5a09620ef8a13d48e0b516e3c5b4b3ffa614cef7c6fd89bfd459bbdddca23f75b08f5af666ccf059b75e3b03eea246687c83d51884b7971d2c12febe042d398b57c7c887fe6af08effce3c9c23579d60b51b047ab6af81d50cc2ab62c8f355148ebf31175c6ba3ec3f71982cdaeece3c9c0ab6111905276a75c5229222c11ea75daeecc0b5058b62e3c22531fed40dff67c61c92578701469dd6edd75f971ca5fb90be440e27d50ee44755bff678fe60447361fb89da8441f778f5f973545b270bcd57e5e396c5645c5e232e558d5b06f5069b5fc0d0fbd911ea47db970698ba3c6775fbb3aa2923d56ebc1ae472d2e03c7dbf2b460178f61c1a320d8f1968c8f11af3a2380c377c1bae87bb510bd782ff5ded51a2d86ebbdab1e197bcdd3505504fcb33dc11469d9ef29eb5fbe6c3508d2cac6ebbc42e3754eac5c563caf1efd53a634e86d3fab25fbc564b43ebaf813f)))) (br 119 (br 138 (k 8 12 0x6eb3c32ce2734d4e67ab3fe7e13a0c65b7139864f6bac8d7fd6be220e713f54dae1661b39abd1cdea0d6e239ffa2b5393f43278fa43afe2cc374fdcf1f93b1773fe0d139fb17c4108d139256e2f882cb93fff6e088e61b2e7af314e44ed6e710f4e459cf24b3c5dcffb35616c85a6f421e65f10eef1656e2dd2fe4893cc2b6e5c6c95bf436ccfd39a59361ceec33f48345c6549ff1fa84f4e73c51729c61b3892d3451b83138fc71e89c75441655b30b2c658338bd662d9ff846633e63382caf40faaa35071eee8c23de1d5566615b1716e4734b2cac21608a2ae27f8690e6a88a2feac8fb6c3d2a093785987aca2ce15b083e6e15b6623d645b7f26e945bbe9844ae2a5c9b0e62b8aae3cd05ac915a91775bbfe9) (br 103 (br 136 (k 7 12 0xf10b28dfca71129deb2836d82cb9115db3c23c54d389e8b9371608d16609f1c2094e2f7813e2a64503848b37e12f59432dcbc4597b6e08cde27a6f8cdf47382a78310b7ef5947b6c237a837f1f049bffe25a30dd2cf3296e1ba968ca72ca1ce14e892c2b288fc38654c55444f528583d2ffde83166bd9e10f4bf11c1b6611068db82bff9) (k 9 12 0x45788937601efa53e4fe7b17fc07bc618bbff7d1763465066fa0ce40d657881b1ee63f998bfe140879a87e2ca3d1ec90838b9679b2ffe71f14c965b3f4196d86e4c2b6f45f41bf8b6921f7a33c910d487b3273bd0f30b9823cc7dfc5330c184bccfe7367654bf20e2124a7624837f1fc88d59d8fedc33cec3dec81e841c6510615fc7c0a3045993b495b2d9c93b495bf18a12f367164ddce48d50f9d9fc7bcfc12b77b0eda303c66f417da6f42e4925fc1672bdb7feac5399e1e2c862fc71420553917339fc3ca2af197347067a0cb992893cd2d181e078186329e23907c9ce0e02a10bf7a6705f23333c84ae19724221f5d2bce210b27fc6725027db6724f3860e1ba31bc331724ac8c8521b311e783017fc6ece8de8fc7)) (br 98 (k 9 13 0x3e89ff08bfefa720e4de184ed6ffc1e248a72facc78a7673922d03bc9eb29ce70ca34e6fa7327032cbce0c830145390bf1432c11a09c4262bc5960a4f3ff0a049fc08e6b624193de405fc89152472b9c5b6495d8920ed7292fffe1390446ec2cf345927906f0e730c9eb2fe20fc883f2a60af3270e868165228e5dd37350ae8fcb0aff9e4a6649ed8fa30ca654e6a1cbc6180faa6cbcd43f11bffe72ec43676e24b501d26dbeff8d5075d9144409cad2da487f3d20f91f272082cc1e63e2376064d7170d8a220518e6011a3e0f37c3eb2a4f3f11769d9159609ce4ff85423ff38150835987bfe1eb5395a33f24e2118e65de3ef028e48fc8d5cde8f83a54347a39788f8083a5434559d9fc1abd3909c391effbeb3034b5feb22b8f7e2e25c7c64f6adc973d11792e52e3ef91b9abd1f476c2f9ac50ffce6ebe542a2d6b6c62fd54077abb08872ff7b2074bce4ab) (br 78 (k 8 14 0x1a446d22c4ed5879fe3178ecac3e4865cbca312d0f491e7620c2815e68c479ce6152c46d30c1ae6f4c563b28f4e383c8e0f3a69052d4b3488c64f01cd2f4d2327dc8f45638f40e1f0ed80b9e430f096b42708ad3bf492e174830af35569c977339c1e596c5be6575e99cca97e8dfc7c560396e2c708b6e387835510d0782611c972ff144518100afffe0f1730c8a1e20c319d287b5c55c55f945ffab32d9c73ce0e2516e2f141ae2f143ce67315bf9cce7172d99fccbf3dff8e2bc9a1581c3d1c45e68b29a294c28613529e8bb60cb8ba5a18ca2c20f327c32585f552ee3c471f166299e0e947f81f09148afab3afcd1c9) (br 73 (k 8 15 0x330034edb83278d5f0e9864f8215cecca193cdcbe3fe7bd90ccc0f56d244e97653bf9cd1989651987665a1967d3f0e0ca536f065d949ecacc67b30aeb73ab3cc2dd200cd34b8bee6695262ee6dde8dd9618f4cacc4baf8652267d38aa76d96ca48f3b14b9adb703279d6bad1278700b9ea49e3fab20d57ced9b53fc07467887565847acba47a1987bc7f4f19dab119cd3500c33679d59fd33c59e6ca23f3c3e43ca38e5e20e5da3cc3afffcc03a0f9abe03e38ac699ec5d8ffed6493b33d2432cf49e1cf19d864dd94139d418cbcf30fcd033c3f3a703ccd9e15e07adfd3bcd64f139a4f0e5919ceda8fe708c2d390791ceccb047b6c2d20cd4be8e0ad83856721cdb0e461868d7c881) (br 88 (k 9 14 0x15080bfdff13b1efe8783a3198fa2dae7a1caec2acec3301c5ff9cd12ceccc3c8be3faac05b9789cdae167a0b06b378feac8738be38478ae5ec7fdcc539913d65d27f89616695346697f91f7c39051a734cf05534601d4c8aad1c0619b509c475744707991c517353469567f47f81d182cf34a83d222e9f1115ce0c963e10e69cd641d18a21474229422aba268aec1e7a48af4e3b2f908dffe4ff6643f135c35e994e57219cd5387817c6084401c51a90d7c6832d715d83cf8708a28684e232daba07bc60f359fd0a4e88878ab1cb32f8d10fc40f20fc7f62cec3d729c91d1b30ea705779ac8be23a5b5c6bf8c1e615947c46139681e9d99608be3175f820e340fa3a107bc4c273143a44088f8a33cfbcd08a2acd11af1407a3e282d18322abd7c477fd112b5c83a315a8033285763c8ef13c48c59e2cc397f91a30f1eb211e3f9a11fffcd35c5ca2a4f3c630eb294197ece2e0f91c1c478a227203a2f89767d1145ff95446f13c48b1f0c61f5f9c9) (k 6 8 0x9038fa0a841a663e33c16dc70b63e140905b71fc48602b28f91639c85f1a252fc535c5116948a3))))))) (br 131 (br 136 (br 138 (k 7 14 0x4f0613a56e0e94d68273a536efe09ccd7eb70fd65616fe4c25b722c612d1388f38761a2742714be9bf30a4ab5cb14ab068ac2ab27f5b2720cd70f9e68838ec7459271f4a227af650d6089c696e704e3e95f99cc363c5a6d27a39ecc3295c13f3427dd6e3d37cc2cfc8f67b72d30cfc8272213e5bf8f4b6b6e59a790f5a66b72672895d9eac3) (br 88 (k 8 12 0x6d2d0cd07650cada0f0c249de8c5dc856cfdf8ef034b265d5165b67112cc121ee0c778f665f71324cf33c4e778ee96247e388f66165dd5b50657b2a1a138a9499d780aca6ba3f7a2740ea3433289e8a50ca54c265a20cd8fbe65ef060501595b519b46d168ccbcd0cbbb0c4b84258b3336bb9dafe7e457ac841efabe4c719e125739c7839c17b121d0b45945cc192e118d9904e82458df1) (k 9 15 0xf1e61979c18ea65e6476ab6cc2df9a7107c959396c675e44e8ca26bd8ca43b0f337fb95eee2230f90dfcabc8a0950a6147f5a78c107f7b47e689d1079bb8ca37f232bf914a3342991410cd7f9235ee51fca30ae0a484e6561f2dc58579ac11863d5e44a8ca416986ffce17ba2579ec5704695e32d11951e37b8ca78996bc231f6d9e315fcd39db11da1d84341b1e11af23ed8c17258912d9eca10e3bf7a3c9f982465f34964ed5985f089de134ef276eea7287d6eb9225d9cd37238c5122be11b68c5db7789762372f384585165661d934c53754d168c2b9cda84b7d1351b3e8c34a2988706eb850aed77386052ef082bd173cf665b09cfe345f84d23fa47bd6e7768be0aef9e96c7f25952708747462595c643029ba1bfed3a1383e8c465a17c88cb444ea6fe370a68a32d4b24c7065e6571391db4271f6b0d2847f28cdf6e1bf932ca2cafe1ab5d33cd56c79208dbbf8ea8ee768bdd))) (br 132 (br 137 (k 7 11 0x1aa3c68574786705af311e3483447a3d8220b51fe7b45a1622f06419fa2f758c55cfc5a661de7e3e11c710ef1f0fbcc7e2459dfed03585a9bfa307b8822c3d3bcfe7e118bc2731504e73f85998fd691) (k 9 14 0x1f853020694d9b786b2e664a7fdc2521c2acdbc6a7e5e094fc02cda9ae4bcf68f13197b69d0be0cda2f4a37409bc6f2f0592edcb4d05a7f04b6045e3da4f708c4ed0fc230f6680aca5afe1959a7df107cbc822d413f168f83e9fdb020e2d334fa47b5ec83341c9266f73f015bbd27b8100eb48f6e5a580d66de0232859841ed182cbe28e730d3f070652a61e61be24b8aff1e603968d3f1ec6a35cd98f8971f027c41372de61070f7263978d43f1686b30237ee661264f83b10724ba0d677204c904818fdf38021e00dc8b1f44bce7e271676f0fdaa0598973f1722c9408c6942c7efe8c021bd8ce9bac695fc3759afe2ccb0acb88ec976ebc039fd2f99f89728efb51bc335b24b035ecd6894467f162bf18b71e6bcd67842d1f1f83e5166e31fc2c29e67e0e51289d251edb02ca444af1008b129f98c972539a59fbe9739c1fb3cec3fee1f663f648a32407bc71440598be1e305ab3df33859982c0e7fae013a3412663b81cfd57127bc7318058c7e45fd6ab)) (br 144 (k 8 13 0x490ffba76318f87fdd99761f853b87d99cd6c1f6b2f0c77ce0fb30d5739c51c635cecff43bc16b2e3412fee720e319ff56c1c3f224e1a84c912bc83ff45b6c339be1fe9cb6c1c636667334bc3198fd69111c1db0e85c961ee809675e1b8c513a4a7337f459e7055d6d870b30c2ae07af5a94ffb9c87e7e87efe043f3952c91fa2541c9dd0a3064b2739244eebc59aa7719783a4bfa12919209776187ad4e67a6d65cfed8f82ae1e3e290241945061e47179c0785c149c60f8035e4101ed7f49e6fc77d873fee8c272189d27983a3567fa341f93db027667eb4d1ca9aa938c479230323f92bcd56acff73978fd5b2707f1) (br 140 (k 8 13 0x398147b73cecf5a3de333d5e1f06ffec1c901dd008d52445c0adce419f8f633d7c9c7dc7b08f3a4b9d9e3e19c4a9fb94ecfb6041c04f3b8c678309ce950d18e1dabf9ad98cc63e63288ef1625e3cfe482af4e3509f962477b7e07b99612c94b31a48636ca6e124dbf24961025b213fbe72f460fce79c2bdece9527135ce0c1d1f99bde30f6cafd5b6133e780fc770667633a3f0a0e0b3fac26186510ec185f2634d16c2a586ffd0d5ee4b0e72ff1) (br 120 (k 9 15 0x63670fee3b9d253986fcd2984cb065780b6a5f92ed066d4a1c8ef339cb768bdc8dc4bcdca39e1bb09709940f98631e78ca97ce31c798dadd834442225e7f7021e096daaece1cd524be673497b420c718ed2e4b6fc844be2588ed022aecfdc0539c79aed0efef767e3e0376c108677682e765e63134861745291069f31f18d28fc2c8dd8c6ca20bec199cdfc6027a9a8e32eff4e8c72a86eb8781f0f20ce6cb730c33ad2aecd35c93cee458ab9764171f56866ad2ec7d4cffb893c894fa334bc09f3d76743b06256a0ed3a4f31fdd176e1c37236c05e5766b948af92486eaa8f2b976d72bcc585dd3b2c8f2bb574273b8be9d2e53bd95c2f3d953a1d2888f30cd6fc8b54bb4cf14f9e377ee5f717c37a29488107be60ea0e9cf7bfcf0bfcaec13b34654a471822f2dcb477116e3be588ad6685e1f5b9183b08bb75d82ff7477f91f3f7f) (k 9 14 0xf35982c1c02dbe59ba6e459a335bc6625fc35f38386ffbc924e304688cd4c0843eb8facc976890f20b18df0ce437b3c95fc37679d86219f449f8759e373f3921887b47e44151f9139096446ab5bb1220df50f3c3c61f104ed1f52e72430e5f45b122d8987e52c356e5c90ce7fadf9a094b096243c1940b34e6b70ce4881b8c6fcc1286fd6a0fbb20c06ed7de79ecc2cb28cbba3bc775b9e6793b328cabe3286acdc8cfefbf39a716e9dc0701657d4b1235595fa2d0714bf719408c7dfc82411e6ca2bfbad3f04968c75ecacce4578915e2648663420ac89f3fa735fa479654e720d0de0abf99cd65bc822594738339a5c3e39c67c3195dfc8558d98e6ca7e37c4b668339a0d94a8cb8c7e32865127e39b2b0c1e704f8f3fc433dfc6b0de274c6b613f325c441376d598dde98dc8aecff6851f)))))) (br 99 (br 98 (k 9 15 0x542f2b88bd5a80ff8ef8dfaf3fc6b2834dfffbb364722e73985e57fce61a62e55588cac6256b88c7743fc517f5368deca10f5f16995c3fda67be64955d8a78875ff931cbe3c427370e3e73628a3d893ff15fc10fff31077c6849ff7f218bd40f06f8ed6b2e11ed7639fc3fe3e39fe0c256a732556209170fff9719cae36ca210de5a5c0d6a370455d8f3511fbe6e4ddf73a8c0c6d564b4399411bb3d4bb676502ba83847bbc2356eced82344b239973896672fc6c5128955865d7bb23c97383a10c16fdb77daee98dee2bd943fab068aa5fbc4edd362e472356bb11a590d5e6b9f7cbb3a91b173b9ddd62efe78f36041961b3c73fd5802cada8c03c778f1bff8e62dc47ceff460e92e73e98b92b756cd19e38ff7f6d4624ff065c5ffcd92b0ac38e7f82d5b1dd0e8d86d82071a04bb3b8f64ffc785e5219cd184695aa7a2aef7970f049bed7461be8707fde8ca82b1e450f5ab3a3df36044307f3843be17fc97072577d1dd91) (br 107 (k 8 13 0x58e47156bb11165ddfa817b7618f3bb50ae378f03d2ed4a8f85469758ecde88ee2b13c3cebe2bb2b81ed43d78a59e28e948aef2e729cba4548e5e4723c7f76ba789dc3c03d14bbbc7abb247aee8a1a61e5711cbd142fe512e1fde3c770f476a3f9c778e772b81f4926f78fc632976b916670df3f5f1055ed165c65bff76f3a89da375072760398f52a135d31971d2f702343a5a267c5e281) (br 101 (k 8 12 0x15cc5e4b4c6b042af1e1263f3b6b4cdaced62823e792db1e5e19799e2d3318d39231c78a1bb26397c78ca823288ed3cdc64769dd9223db479465470cf2639fd7632d8a3b2d125cbb9247375b91f3fa61bf263995778e3c8ebb23b6b3cbb5ee00c1f37cb8de05a3da17c911e036fa2e37f01fcffe7549461e44368b4621c10eceda2cfe8e89110e4b670e51c464ee3b0311a3a1c47cecb46288f1e21f5c1cb5d8ba9d63a68c5d4dd63678f47b81) (k 9 15 0x2f0bd0739bededa63e502cdf3f41db608d5b0211f9db65c75238f08efbd18e08ee2237bf26ec311a37fbc70891fba31dd1b3db4dfceb408124fe547c17c914fbe7df9711e6a223e5b36f46e91cdc906c68a8fdd836151b7f37fbb033de0a95d9fbfc38f79147db030c02c6ee2eceb2e43dd1f0579a15cf044aa1c83ef02c7c38021f589b82cb8d3b88702b76eb83badda3fdeaec7c88ee838c3fca2d0a687ee084daa6b489504bea25ed82ee344b32dfed813a1e18bc1027347f7177d4c41fdae95c8e6c6f6d8fee731bda6498f97188c48b25b63ccf479412f9ebb626ba3a374c06f9ac72c8af4dbf9f17115199ebb631e0458574923cfe2d976f1bf1f9c2efde34348dd5df23b9a3fb9b06c6813e554ba28dadc78186630f124fe672a5da6572db1c78155d34789774c680b1f6c09d65)))) (br 91 (br 134 (k 9 14 0x33d45dfeff8756995c1ffcdd2eb9e8b286b9f088f15d95842bc50fcc39ffe5c5918f872ca1c6e29a3c926aa3af9f0d39767fc198424598a947d90710d8d0614c659ce3e578869a593710599a195d267eaca335d976337b1e0291f9f0c1d39b1fc32f9071eed0f4a6f7be8f6191e6d3d0ac7b3067de1547c333650d8cb8c652b061f8cb653d2a833a144117ea6610f6609a645d97c8cac2f738f8cc66f45b1f02ed3a1b31b7674a109ff9b06ac87661af5b00aca964a0f1c9c1b6986d9a32c14920c74c6ca0eda3e81f0c4baecca7e3eb31d0070614bb328cac3062ca5194ee71f2db68273f1b661dce4199ce855607f387e3d8f956320c944a3f84c76c32c7a0c67594b26387b1e618330b1b688fc39d28ee9e5) (br 107 (br 138 (k 7 11 0xa29c5af7231f25c8b90bf66d3a2156a62e591536f45a3d0fff86324531f65bb35de4ffdc82923ab2814ffc7dd596ae95c7b7722c915c563c7f4116648ae3aff956b2e0fc65f27ec7623fe927) (br 148 (k 8 14 0x3aa1c8e0f4613b28f2a78462329a7cc304eca7e791cb318ba91bf90cb20df772b287847e48ad246eafe1c9fc36274bb97cb287f8ad50acb9caca1f15df6aa1381f4e6ebf5841e62e576ae8c34e27c60a68e3a1995d45919ee6c3615c6d8eec796af2b282b8df73287daa94e3295c13b2b0e31d71a171937e070ec9734f91946ef98614cfde51bab4dd9a5d5e9e427d24bf50caed8bfaaa7931750a68cae796a360e56b0bd39453167c8c66932a64b574ae1a61b77172c97654db28ac675af26bcbf716f50ae6736ca1f040f3d807f20f164fc3b9d4e6eb3b582165a8c8a685c747de1c532d59dd197395c3d5d9ff8709cd5644197ea34d1eca54533098babe8654b3f8567c63add9e8f2f49cc265855457fa7729bff) (k 9 14 0x1aeca692386693adc8b07b726bfecc072b22f50f0dd6507158788d1ffceec27713b2e9f26a84bddd639e863ca6a93b28ff0a6e53a37f1a5e9a4c4ba8a7b1fe1434d958f283fa3c34e69259a5b8cabb0a23f94652ea9d8f7f205753a9f919459ae439dd1857650f838c073944eca23a2ffbf9148a07a7ea250ca64ae3f9971f73fc0afcad313b288c8ac5fc192b91c0ac71f7f25d81c0395d942b8ac3c59bbee16ab3b891941fac13f2ec62d2f51cd2fe3d309aa8dfe9c00dfc7fc7c3ca1294fd639e8d30c8a12424ad546fe12d9c1c59eecacd00eca5de122bf86286597f11b4e1a70037f11e1e50cac485c672c0f43b5dd39efbf93bbaaec21d87abd0dd07c5cb21e839565826c8e3286d2a08d3a7463d53f51b2ea231b273ae0068c388cfd66efb88f634a53eb8fe65eb1447aca171aeb8a425c7850f56b53f1768ccb8c466536c44769a29944712f39c471979a8c4d4391ed7c38f4c9))) (br 125 (br 135 (k 8 13 0x6c898c6ddc4c5c552f964be708ec7759ccf5e2991d2cc8972ba23bce5564fc323395d1bc5c192bab207d57473fa5cab32ec7901cb87b6ba3123972b91cfebb0cb8076e9964d7693c3fa3972a7436d541374ae595780f9b6aa0e2eaf0aeacd27823aad740fc103e44af2e943a234a23a332ce9503cfe1183e0c3118fa5ad20e2f682f192a868fa74c572a693116313751a5360511d191d8f3462960c60a5993ff799ccc07e71d5b2b83fa3e5c33302b57da6f03d1f3953392e38f) (br 151 (k 9 15 0x6319850fd8805f2497f62630b1348bbfa31ff9c05ff3f029b422110b1b698d1aaa212d63ff3199c14aba71ff1aec2176829f27e8c1f047eec31793f10ed07e8432b6b47c620cfbc239575cfc66918bc62cb19bee5d81e1412cfc95f474c7bbb0c6e3f1d0f6e4e4259fff85014fc72090fce3e25338b1299c5866bf8cdf216bf02e37618b294422df4860f0b528c1c1cd53cfe42ca9bf87a3e6d671cdcea7e4fe746df78b40f3880add2bae411b7a05091de67420533485e832dca4c0cce960fe41b072d7f862d0ddd93e9686f5767531076872139f5ceaa8f0aed2bf38dbd66478cd00edc2a8d65bbb49c5e739ef3de245747e31ef47e33751d95362f487f16336e8f81f9c3f8bc61fc59b1aefa01df568b2f7a1c07af2484b5d8f9efff2982032bcfa570a964d9ff5) (k 8 13 0xded207ddc333252efdf8b9ef1a0fa3e128b927b8b83e92344ab26e225868962ccc5d97738c333eaa3d5dfbca819a64f0aa1a3e0f90c5368b39e8833975052d11285ad8d38b1f8cb64555d3243119ffbc53196971f69a89d19ccd64756e3cae20e3108c7c86e304f6346667414ab26fb8650c741723eb4f78ea3072e4f7dc626ec33307d7623073a5d8f28c1d2b4cae23b4c1eca838f8d5d9d6cae0395da4501c171da72431178e3cc65d907bed0931e3f3d1e5))) (br 101 (k 8 13 0x2ca89a9af258dca134dc446674b0af0c796ba33f0186b065c881384eec66172e2ffe6c4608c8a0f9fd3ce1271b863eedac50e0dab3718fb9b58c6d5b13bf5af02b3f22113667fd590fedbaa31f47ec10fe71caeefbb45df7c6b43cda2dc6360fc5a478f30e0336a171d0ae372a86dee59fa2d23756688cfcc636f6281f5a3fc583eb4af2e0d56cb847191e5937dc361b2b2dcc3a5f94660fad0783796d5d20ae8aea612c7cfcd5c6368c9dfc1451f9c6a7f248f5de33cb2cf25f95ebb926fb86e83c96311ecf258e888aaf8f37ca07fdeae8d377c60fb4863aa8785dcd93c7) (k 8 14 0xd87fa4f289f547ff289dec7b5c77aba2a740aec5d818b7876d77136eae190198c934e0d6a490acb83aaa3c65d4aa0323ae2315dba13853a04e871d5094c685670f51d2e18fa273fcc7e5ae16442bb1f7471e07c271a7e9f568561ed0a9044e34d924159723ae2884eb2f7c112e44da4e54a26d272b9d25c3749e439ddb6183614fa16346d2a4f1eceecdd1d4fd0e5a09ca854dc30d81bb46ddc40dda2c3601c36085ed861b20ed368b1ff55bb0b3aef16434574592b84f8c8e6f5437619563394dbd0c48fc90c7c751a87b6ee3c9715d22c101f5bc3b695168396b041a0b4ba03c777df5c757782728b56dd48bb9f87abbff2ed6b95dc7c5dad772ec84c4ac9f69d0f))))) (br 87 (br 139 (br 137 (k 7 11 0x43a54d08887434b44519541b2ea55323a11c874d10f4529b8e581f0fd9604c82d1f6daba6ba3c0a505b9c438e76a54d9728842e98cc7e4442c31f2aef90c22334411d70088faad870c85d9701427e37dd383339fcd73f0fd9ffd841c8176bc307d263a5018370d4432638f664786413e3d09f8d) (k 9 15 0x88788422328a19d7002e1a7eb761c7faaf163c3e5c7ff55478575e5bbbc666e1f1f4dd8f90b40b8037d6e822b768b44f9e5c1fd5d10b2cd9ba13e7978e6d1b1742e86e6f2f7787e6dabb2efe949251ce2c91def9b630db19e7389464df6be763fb31c400fd3493c83fe9a4e712528c9b12e302e63fd1963e92228068c3f1b36bfdf0cb3adb90951c58f9096aea488be70face94072e1e06c7cdf967963378bc2399cb37bbc25abb2eff0647bd32bc375c1b8e37e8ec0db598dfa3ef8b1971aa9d2550c8bc061baf61c2f19169191a233979e496cf1e19aae5397998a194782f0186eb9be8f43088c85fbe2b3a17ebad0ca3c02e0f8785ef8e85e17a1c675d185e4e22f1c8178f61c17b1ad96ccebbc324b92fef47d77c7844db2e23b7111f2a8689e2fdf08d1e332a868b5be671a5fae029937cbd6cea11ae966fe737d964b255cf1e037dfbe15dd73314fcdf33b3551175c4b2b67df2f08baf2a99e88a7df36660c560fe3f4256b76ba9b4124bc563e41fb175161d5b65c5adb972a924bc3912c658867ac5d70eaae4a5d971d281)) (br 107 (k 9 13 0xa4d79d9bed7ea59c5c2dbb3205b1ff4ff2e12f1f87df1d3d7b1fe7af16f2ecf73819a4f6fe7a70465741c0d10fc4e754ecae21dbe4ecfe4f8c671ff89d43e086b991b39cae8eb9cc3e65c098cf13d011387e671fa997c5c01c625dfdd4fc41499711daebc813c93e74a031ea9c674a15d32068c53fcd27533141ebb355e8f415676377e5b55fcdf90e698f849cdf62e37dfc6fe2f1c550d24f8b964070f91de9dfd510ec25d915fe18eadd8e0fdf334e4724efd04618e4761ea753fa3071553fba8470199f7f8b8ce11f07f4665f54a613fba998a04d837df6bc5159bf143cd7006541b01ebbc01a287eced32baf423077883f1b7fdf19f5c493f8f8b4e23c93fb088d2c11c16afe9fc8e5b2558c3048b4e64c215efb874ec3cc28f3812f) (br 143 (br 101 (k 7 10 0x169184ec247e4c5de9875c2295ddae992aad86d6c0611df0c50e39dde316105ad00b92c122d1c14d3c843ed6e8b338439c44476987fc80e291e2d2b8b4ae91d36dcb9d43f46330fcda1aab123f21587f6f171346d1fbef41f9bb1750ad8daa94518b0acbccb8a1b25fdc48b2f1c2fd7af) (k 9 16 0x16c0a5e1875c326d2ff7c120a2cb86f9b6d45c5d1e67338f86743faacbebc973c4df8e5881f1bb4460ddb30bd6c448e39366abd30def823be2cdf3a0db10e9788eef4d0e93b317dacc0dd50cd5836ef170251488344eac274b2ff7835e9b7cdabb16179d4d35dc38bbdf8e6761686ebf5087050bcea359ebed74e085a44d78ece1c3ad7eadbbe295b4b0ae3b22c7377515b3cec75d737dacebc5a863576b30cf68638b9582796e904b73c51346bad2a44176e5c3c2f0d8382ba662836b714881bae37cbc35d3019435a3e465e362d2bc5c0a465c92d58df781ae986c45668df7f5032b7df6e09b41a6262fb608b48819f7ef9ef788b4aeebc50fa64451e3b6e5c221b6bc50346c7c4b670733a3e2823df3647a86cdf6be2e8f0a91da47dbaf3f)) (k 7 10 0x24ba87c101fbbc440f83ef1be44333a9fffc1bb02e4848d35f1433c9ff233391c50f3feec460708ebe289afebb2294af0443d1f2e7bc7bcd8791e7ef4da1b86110376c13f23c0dda37ef67765d92e15eac1f11b5355e2debbe0879d04718237f66987c9b16f77b54f787fc47be8ddc113bc623360dabf147af2dcba527)))) (br 135 (br 107 (k 7 12 0xfd7a334bb282b2e6730b79d18496f71a68ff12c96bfd52778b853b2caa5702aea82ad3985ef7c6fcecfb8aedbefe1985ba6c5d94a8788f89aceaacec7b6ab28f1ffc35e2391c7caacec7f850b7f07c8e7f463fe9c264d8019d88f09bf7fc60f4bfc6032bc697f326e28ce5744d134ae12b7e39b323a791e69dfc26991be9b1f1f1f7) (br 75 (k 8 13 0x159eb18e6e3df31c798c02c7be1199e38f0f0dbbeb6c6f40abbec6096fed1bac6d813f0fc9600f139e171566f799c628e2c2ce73f354571f99e3b3df0dc3223d54fc70e53324b03f9a1911eaa018f676cdf3752c239099bcd6ea33f1bcce4b121c0c55bfcd678d94dab68e354ae2a3dc619fe8af691f6c08791e323ce922ca5b178345f9c2ac71c320114cb97abf13a03f743db67e6e8460f78db3f8225edbc437b76db295c4677789951c66b4daa893c51c2f78a3febb9979a11e88bd1eee307ec48ccb11b2c884b8223e40711d5650dd5f89aa6ee5c7362b0dc7047b674d9a471264960bff48f6cb6659b65e6b10965e61368a8c0a5) (k 8 12 0x1ef19904fc6a83d99ba6e7e3d2a33c7ef0243001f29906794a9f89bbe068ab3f7dd9aa089f956302ca868358fdf0466a39efd2869a37f199e37bb29caee7bc8fdce52be300505d30ae9d3e523f73294f7b7d6c2cce7280a3ed8c3ef5b86ca6f9e27a2bbbf782202eaa8f65b675511e3b2387bbc7804f431c2db77efc6cc36f98220bbe31ef43ed0ffca7295c6d4d43810f10e26b95580f1fc4778f01c609ecc8576734e322ca7402791bf7865f20f7550c7c813a6328dfbe091e3f997187feaa6c07947f470fef24431379682cbdd2d1))) (br 107 (br 143 (br 145 (k 8 13 0x634d2817e6c0374f5de62e62e8cae0079c2301e780280c3e18c60346c3e4636101a1cf24bf7eb836942365c961f223754b0db170d97e7af18b5c2bf30e69e5a535cce94ae8cfdd6762e33d78ae19e72fc474e5f0bd10bd441bcb11f0efe312331998bc6747f41fe5bfcecdf21dae232df787f5e6b95c33df1ba3a5a221c7e6e6fa8143e1b37e8f502b751e129c5752aa8996df9fd18478774ecb0f0df25a397d7b99) (k 8 14 0x70e9d88fa87653b46ea0e62e03d1f0e169c83c8c460e633b1186588b41fa950746432ce39682d18a41185f2156eab679d019ba0030b1c0a8e8847e48703f13c29480f5e480f971583d68747e8dfc3a312d0cb3b5526399d1ef91c8cdd56cf971baac659ebe7609a77cb3c3923321b31c26f91947bacf84bc9dba8e5630c1f75c22bc7c57b119ebc1e499c140739c267eb1c1ff087fc6c77e079fdd433847c6ea23212e8abf39beaf19c2371fd2f183a3360a643cf4d37c8f1b5dd33de4391d87c857539e452b8cb9d1e77d4f44bc289b30e39690cb588b587aa51180b465769870311a3897ef88edc8e5a2f238abbf4e1c0cc2cff64570cf7d847f4609e5add678f4437c2b3a36137961d5a72a9e4be5ccf7)) (br 159 (k 8 14 0xccc85e0bf3cae744747b0991d19ebba3277432948cb9e571bc79042b1e332b991dcae7403878c373e2bb3d1a7b854a597c8ca329505f140b1d92f5c750f78aec6cc7df9347382bc519fa9fefe5eee15ddcf13f978f6bb2a64fc65194ae1a6f44ddf7b1bb1e21c7ef629be0cb295c3232c7a6f7c635402e7d8f6508e0769bb3dc247311e70e965c5c24f329fe658f59057276cf6ec7ce16493d1db3d98ee7fff3ab75954846ea05def19fc0cd90bf62fe63e1df24ba9d72c127c7dd88ecf7c74c0bc5c550f59c7b2951ab49e24f3559454460aad5652b9fe46c23d8a15658f338750f438d98fba691fd18cfdfb3c713f7f18c25dc3ba4f10e38ff872c43617f43b8a167fc871c8f9c15ffd1f18861f8f877cc9b) (br 103 (k 8 13 0x92ff24867ac519d0c8e4a2879a437bc77c547c51d50718c1cde03b4a59257c56505f95630bc94c5c942ca5087c38b9b8ebbebde8070a8fb28d51f8f9effdd824156764333d79724a8c4b16488763e7a62e3d9266494b1c6924f5119bbc200dff941f7c9748f246511e49ef7ce50bb1876fc7e3031f26f65364f1bef693575cb1e3e842cadd2d137de47b1bf4adf0d9dfddf971c0561cb7f02bd27e5b7eeccf7) (k 8 13 0x7abb2fcc78b86fc1d703dcb8e292e6f12fae7e5e339d1aee98d774d2e3ee450662f8854336be2f159433763d86eb2ba998a6724c52f9731aec743299638a492fe50e976650ab8c454bb2aecc69a2f33dc177caca641f999926bd9ca78bacb97897652ed347f2fef574ae318d7407148e325e1524c5187741f1e2964e71b99f5cea64fcbe5c3f2192cdf399c9765978650e2aba5742f2b99014df38932e498e7f3fd739524bb461cba55d4dc7de3c5d8b07977dc09e1584a45297944665610bc8f85c5d997d34b2404b5d8ebb066c7d3e7b8d7b934f9025ae89595e5aa1e3fdae80ba5d597c425d234ae63b3325e684f7a75bb839cb979198d566d37a3fd65baeb76f119bc9ffbb7d1)))) (br 103 (br 101 (k 8 13 0x15faa077886f4d01c17a6bd9469af3391879a48d9628ac56d3e2f432d119bb11e6fe31a5957704757f18d1bd2ffde6fc1ebb2ec2ae83bf15f4b2a68460e6fc1657375be901c7ad5561f5e448e6763468218bae118bab2887e47f4302e6eb3b0a9a31887e3a68ac0f845077eca1c89622922b7ea14a5a18fd18d301f2c9db0ea89633f71276c2b6ea5fc7af02473fc2ec723d18ffd2618e474749f0ecd269ff0640a318e4ad8a4f8f2ce18ed30cc1ffe014607da671293d1e5e03818f5e34f8a3c5e522bfc0fb331f20cffdd91585fefe1c95e24eb14099c3f39a596ec405566b71b8de3c6f5f9633efc596f074b2944bb330e04c9e43e5b6501af049087de4ba334abaae91c4babb0192791164b5d18ba812fe3f7) (br 125 (k 9 13 0x2ab54d57bcd5dde869a058fcab18ea376efd22d346efea2375070aba99e8a67b1d8de191d8bd35e441a03889507cdf888b4d0abb35240f8aa2396fb880e8a077ae4ffa91ddf5e041a02950c5e3b6e956e051bef046ec9f5b88ee177a62c9198bf5dfcf5e21c2a1a7e151bdb4d0a8571fefd78056e3fc5c6e0ab73f220fc6eafbe184775f9cbb6e1135d045f59f7c2377d48ecdf6f1aeb7c9604c62b76c458d344b218baa1c72141b9e5b3aa847d3a22a0ddfc61279b4f15334988b8ec1f810f3548a37ec4091f4c1c98baeef52784409aa74c7bf0303d1d8e717d779aa74e17dfaf6704028d00a7e34a6183f622c518eca25957fa63fc6a8f5531abf7d9ba6053d242cc2e88627e07b31bfa45d78d22f1910af397d1887a38070178f0c6e6233f38388cd02f1c5c7f7) (k 8 13 0xe523e714b3bd0a50ee509614dfcf1c08a48f9eec9d82588f407a8036c5d92e3c578177dfcf1c588e1e10ee5ff453dee58e4515fef82e5f17a0e676b6867283e7247a1ebc0d578fbac51596ccbeeeb5e0a28f7cf8e57b18b63f1c67af8be20421ba6546351efbe187fcc31c93cc5cfa3437e35f7bc7844ff820defefbb66069e35fca165e223235e3c44646bfde17e2224c7e58f7a12f74542317ee989653dcc853d429eb144592eeeb1c1f7bbae7475e6d2b39a4bdd3737ca80dfb2ac1a81da3b336ff34b6975fef19c7dd477578f8e68cb3d7f58a7967191dd176ea5c739a4b2bf381e651c7811ffca3bff9de3990842d1fca6fa3fb8dbb3f))) (k 8 12 0xaf22eb887e9db3ca091e9c1197ea757a1c5529c45713a04b5d1e1acc02da67068104ed6676ecf202817da3fb7866a9d8568728e140866df6c02f93c9fc8aecb89d0dffe01bb02eebb34048b3c6ca0de4ff96a1d9148adac7c8939cf215aae8f938e39fc82219b885565c91d56edbb082faccde3ce947ce0c7cc523974630462daf2471b285aac6649c6dd0872d245fe78e16abda1bd6e3cd0b5bd1d9a16993eabc482f68b4ca8f8d88675aaf8fd40a5)))))))))) (br 131 tree0 tree3)))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000200400000000000000000000000000, 0x1ff100000000000000000000000000) :=
 tree4
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000200400000000000000000000000000 x.val → x.val = 117 ∨ x.val = 106 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x1ff100000000000000000000000000 x.val → x.val = 104 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 ∨ x.val = 115 ∨ x.val = 116 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 117) = true → (∀ i : Fin 217, 108 < i.val → i.val < 117 → r i = false) → r (Fin.ofNat 217 104) = false → r (Fin.ofNat 217 106) = true → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h117 hmid h104 h106 h3 h15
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
    rcases redBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h
    · change x = 117 at h
      subst x
      exact h117
    · change x = 106 at h
      subst x
      exact h106
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h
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
    · change x = 114 at h
      subst x
      exact hmid 114 (by decide) (by decide)
    · change x = 115 at h
      subst x
      exact hmid 115 (by decide) (by decide)
    · change x = 116 at h
      subst x
      exact hmid 116 (by decide) (by decide)

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := OMA.GreenFiniteCertificate.solved
