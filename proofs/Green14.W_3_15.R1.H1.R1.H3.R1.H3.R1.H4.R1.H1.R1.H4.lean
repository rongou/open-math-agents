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
  let p0 := Nat.land x (tiles g 0x8aca81000000000000082800000000000000000)
  let p1 := Nat.land x (tiles g 0x9003520400000000884b20020000000000000000)
  let p2 := Nat.land x (tiles g 0x8475005e32a80002801b05c242800000000000000)
  let p3 := Nat.land x (tiles g 0x22fff7720000008d500089776040159d7ffde0000000000)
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
  let base := (0x859074406970762075a064e075c4048075306950690064a0757068f077b077f079e065008a606796ae10665075e069407630745065f068d079f068e068808340789069b077e065b074f067706920691078506560741076408a806540682083f6f02068659c8069c07490832074806800839077a068b06840742067d068c069308830747069708b06b06064e074007a4078a06950690064a0798068f074b0838074c065007600679079a066507a30694079950c4065f068d0781068e068840020758069b074d065b077c06770692069108a5065655c6073d075506540682073b07510686076b069c0796074651c6068007870752068b068469c4067d068c0693089d074406970762075a064e075c083a075306950690064a0757068f077b077f079e0650084306796ac10665075e069407630745065f068d079f068e068808350789069b077e065b074f067706920691078506560741076408a906540682083708a1068608a0069c0749504307480680083c077a068b06840742067d068c0693086707470697085d0878064e074007a4078a06950690064a0798068f074b08ab074c065007600679079a066507a30694079908aa065f068d0781068e068808360758069b074d065b077c0677069206910861065608ae073d075506540682073b07510686076b069c0796074608a2068007870752068b0684083e067d068c0693 >>> (16*(word &&& 255))) &&& 65535
  if base < 16384 then base else
    let tag := base-16384
    let j := (tag >>> 4) + ((word >>> 8) &&& ((1 <<< (tag &&& 15))-1))
    (0xa270aaf0aad0a330d140bb10ab70a290cbd0ecd0ab70a290cc60bb10ab70a290cc80dc20ab70a290ed70bb10ab70a290cbd0dca0ab70a290cc60bb10ab70a290cc80d170ab70a290d140bb10ab70a290cbd0ecc0ab70a290cc60bb10ab70a290cc80dc20ab70a290ed50bb10ab70a290cbd0dca0ab70a290cc60bb10ab70a290cc80d170ab70a2909ac0930093109b30cc50a2b0a2c0ab90b220a2b0a2c0ab90cc70a2b0a2c0ab90b220a2b0a2c0ab90b2109b20dd209b20e0309b20bbe09b20b2109b20ccb09b20f0709b20bbe09b20b2109b20d1609b20f7609b20bbe09b20b2109b20ccb09b20ecf09b20bbe09b20b2109b20dd209b2100a09b20bbe09b20b2109b20ccb09b20ed109b20bbe09b20b2109b20d1609b20f0e09b20bbe09b20b2109b20ccb09b20e0f09b20bbe09b20b2109b20dd209b20e0309b20bbe09b20b2109b20ccb09b20f0409b20bbe09b20b2109b20d1609b20f1309b20bbe09b20b2109b20ccb09b20ecf09b20bbe09b20b2109b20dd209b20fd609b20bbe09b20b2109b20ccb09b20ed109b20bbe09b20b2109b20d1609b20f0909b20bbe09b20b2109b20ccb09b20e0f09b20bbe09b20b2109b20dd209b20e0309b20bbe09b20b2109b20ccb09b20f0709b20bbe09b20b2109b20d1609b20f7609b20bbe09b20b2109b20ccb09b20ecf09b20bbe09b20b2109b20dd209b210d809b20bbe09b20b2109b20ccb09b20ed109b20bbe09b20b2109b20d1609b20f0e09b20bbe09b20b2109b20ccb09b20e0f09b20bbe09b20b2109b20dd209b20e0309b20bbe09b20b2109b20ccb09b20f0409b20bbe09b20b2109b20d1609b20f1309b20bbe09b20b2109b20ccb09b20ecf09b20bbe09b20b2109b20dd209b20fd609b20bbe09b20b2109b20ccb09b20ed109b20bbe09b20b2109b20d1609b20f0909b20bbe09b20b2109b20ccb09b20e0f09b20bbe09b20ab40a2a0abc0cc90ab40a2a0abc0b200ab40a2a0abc0e050ab40a2a0abc0b200ab40a2a0abc0cc90ab40a2a0abc0b200ab40a2a0abc0d1b0ab40a2a0abc0b200ab40a2a0abc0cc90ab40a2a0abc0b200ab40a2a0abc0ed30ab40a2a0abc0b200ab40a2a0abc0cc90ab40a2a0abc0b200ab40a2a0abc0d1b0ab40a2a0abc0b200ab60aba0b1e0d120ab60aba0bc00bbf0ab60aba0b1e0cc40ab60aba0bc00bbf0ab60aba0b1e0ed00ab60aba0bc00bbf0ab60aba0b1e0cc40ab60aba0bc00bbf0ab60aba0b1e0d120ab60aba0bc00bbf0ab60aba0b1e0cc40ab60aba0bc00bbf0ab60aba0b1e0e0d0ab60aba0bc00bbf0ab60aba0b1e0cc40ab60aba0bc00bbf09b50b2409b50b2809b50c1d09b50b2309b50b2409b50b2809b50c1a09b50b230ac10b250abb0a2d0ac10b180abb0a2d0a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260ece0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f10690a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260e060a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f10010a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260ece0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f10080a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260e060a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0fd40a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260ece0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f100b0a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260e060a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f10000a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260ece0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f10020a260d0c0a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0d100a260e060a2f0b190a260bc30a2f0c150a260c1f0a2f0b190a260bc30a2f0fd40a260d0c0a2f0b190a260bc3092e0ab8092e0a1c >>> (16*j)) &&& 65535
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000000000200200000000000000000000000000,0x1ff540000000000000000000000000) :=
 (br 118 (br 88 (br 125 (k 9 14 0x13c6f7a33f8728062e37967e5fac58ff358b0ce2d6ce305c58fe2efb70ecb027a009d3d0f73db09fc6c73a87b29beca31c18b8e7682e653fc53b8b7b38b861754c2fca3a833e40cee2c37f58b7b761482ea81681dbd516b9179e0db397f878c77f8116c5dc77fb96c7c86e772aa2ce99467c74d1fff91f348344d722cee39c1ee472aa2de8037fb900418538bdfaa18dfecab784c852cf0781ee4ef1781e179ca98536393453da7a1bb94d8f0f7cb3ec76716298a611315dcabfc453cbc3243ff9509b6106ba6b5a430dcc716ce1b9762ecbe9c5836ee2d31efc96551b3b6d6e4182d26e91cb88b3b8720c2c19ca08ff339041969ef77a8367f1e316cb5545b9a9c3915dc73fc44ad2d31b65920bf6e044b5f630b7580fd6ff1c57dc80d24061edbe106628f9699dcdf371701a8ae26bcfc9c7599defb) (br 134 (k 9 14 0xe70cad490b4343b8cc3c304a488c26c90f0f4cb232891f0ec3bb0867f61fb84381c63e1ff529b57e13dc50c59fa388aeeef036e0ef0ee7182db2fa5c98e0f3bc6133ca729947c329932987bd6c1dbbdeb68ef3b9de0f2d93420df39de1e2bc6c7667b6f7e593f25faf2da3b33ce568b7020ff73b43c86308ff921f59cbde03cff0fc932d90cbee6618f74a01b737dfba5c8d910098a7326e0d891667b8f4229c35d7e9e278898979761c484d1c123d6d199b3e37dc493320606dc175cd6fbe1d9ba1818be73bd9e779df6f643b8481b1018ff1fe6461122f28ebb7cdf710301de4098c4f5944809842d037f80c0b29cef4cf0d52e9be030e650896adcc231edd535995bd718b6891fe0c6271ed18f94cbb5577c95029ed96eb3412d4383168c5b47dde1c4bae013ca7734eb3689df10e2456c81aea3d01aa2280b882a261cedace55b06c034fe334c27ea6aed90c76452ffca0bc04c8b6b6caa14aae54231582646dc6d4acd5bb9030e58160bdb0eca651b61c0fbae7b6186a8b6721cbd3698407b9f6d7fc39a68c25b0fe98c631adcc25b0ff163f943de10b65aa6457aff1c2d9618ff69b3cc77a63adc595f94685c8ffef0f93ff) (k 10 16 0x2bc6214f6101168c11feebc2dcf31ef27b53a3d63e459b82c162df79e273dbd0f7dc9121bf4ccf877b9ef74870933dbd6c300824028ccf6861d9f2ca1cb03bae6c534ba3c4892e7ca6974635a337f1fb249df0f1c921fb48629c5535f3d8a487fe1ed19f0c33feaf239dcaeefc91bc739c63c91b1762abcb2c65bd0ca29558974fe3564f083380ee139b7aa167ce58fb6dfbc1cfeb7f1c6715c9a5799f0d27f5bf6e3633c69937ac396040236b9ed8367ada64ff9880b6c318fbe31c6dcf98ef5b64879100b9c938e1aeda7becb243ada907cefcf3bc87615db721a1c87fd4bee5ae01dfa94db6e36d0fff7207964cf1afecb293deab1b2a9a60964e7bbab18dce7607f7bd037ec1fb4639c3770ffff91ff0ff92378e1c8dadc0b842592866d7fcc879104fcf756ee23020a720e7a2f9ccf1b995a199fc633f8dcf8e7c53f1ed38defb14e92027f8ff011fff67fae6cf603fc5cf9ecff00eb1fe6e3fc588982dff3973bde1aa31c7f9886b9cfd7fb3d81cf073f5fec04ee0dd76c473f5ec736f183cf66d86aa07a83362b9848ae3ec04b2ff73e590e2beb27ffb35f841fee4e157affb3b77634ed21f3ec8cf1bb3d57b2c196467f1c3192bd4d24dd123fc43cf7fdc4b22cae06ebaf24879ff02d9eff830b61f32920dfbd75e036b0f1a667ad87cc99e1b1dbffec7ff5b6c91273b3ce73b06375d92b9fff192adfd213fffbeefe4cf1d8b21f1ddbad04b8f64c79210e65579f0c6c63a509f3c925b7bdbf78ef19f35c92703f5f6e49e1ff910cf292bbb35c3290196c5bb10be198486c702a440f5813219df6d92bc6b6d13f231ae9fe0fdcb258b5f5b6e9384f66d037fcbe7bfe2e98911754eec75dad764b2015fe1b716ecfbb7185db773b9b3cf4486f94ede5e7ff08bab945a0b4380d50dd77f223579113db58e2be598ee408c7281b053bb6f2cdc1cf936585f371bc76df621bd8d8b3b8379b8b5bb8efec0dd9c5f065badf621d76d721f35ccb0b40d1b8ea95e627247a954bb295795458977625b885c687ff75cfdb557215eae0a5bbabcdc2eeee25e68e7fe0b8bd344b6d9cedf6f471fc96d0c9c1b0478eda37ec532706cf755cc9bf))) (br 96 (br 125 (k 9 19 0x598eda21e8b6879b416a9c26ce2c679fc2f0bcb0c0ff5316ca136b02d4c3c163886e131fe17cae1c0f8b6ee71bbd9e0f8b4a3be3994299b88d4e1fe778a2e5e70859c2098eea670bfc0b30a7943b8df97eb3e41f66dfa22eecbf079ac2ea99b9bea7a235a9d9c59c639160fda63a5e2ed1158cf0b97ebca235f8873aa2d61e1c6dc581ed88663d126d18e6fc63a5d607b29c809b54c5ba2f78bdf924b1a76f41c96042ecb8b577430ce24bf285b2e5073b3f8b0e6eb6ed09ff7de30dcdbfc4fa6d9646ae897b3783887d0bfffee7d8a61fc05d588c338e34d61796dcd79eb4e367fc83e8ef1db8868d7883e0743b9ff995230fb8c0b461f719c61f26f8fc1c0f03c2e187f7fb294109b21b2a3f587c17c643475040229ca61e0edb8dc3ae22d977fbc08edd6f08fd0356db8baa64163a126eb91cb077c49970d73b67849172e17f79ff73ac0b3f9cfb0643f8c14bbcfe38a35cdfbd16f545fdb81f6826eb773741bffaba2edc5307f42e7fef91edc80f37536780cb170bb6fc604b0c66dce3975aba299e9ef8cecfe14deede59c602f61d96e47ceb234b7be14f) (br 134 (k 9 17 0x2fde909fc0fe517f94c25f81b711e781850ecf9fe047f8781f7e341722735cb8d6bf3f83db6f40fcbadf2f78921e07adc083f810677dac3dc7b402490fbf01f6445332659ab7a1fe2422909281dee0d339471ed1ee52defce08427317824cd39a3c9c1a10b34965cd6bfb7ef5a5f97e8f32b5a50fe0f3738d944dd1b43c76c64fef41203fdf64ce53b8d17594bf650a865cd69d87c37335cfbc010f0e61cdc61ce3ba07c69dbd1df751b7e05485de77b3cec217dca4e77864e3158831aba1de8f32a24acfca1a2480879bed6f446d60785f79af3f69bed61fcb2ff225fbcca6dac85f18db16cb8fa1bc20640f08e2279b90e77b6c3e24979b61ce5dde8c3e645dbd538cba42162660e94a578203d2948ddb6112d16b359150257bb8f6c610f6d2184ad731576b8dac1d565a36ecb98c1cb356945ab39e1a6789edbc6e136878bf710cf7e20edb0c539c575997eda611dee354087f129c6ce5b703c3081eb766040c1872204d70055e441eb2f48a0f11dbdf94453acdd09e0618e34affdae658cad346d985243d65e37d270f48864b1364ac387803bbe264cae3c07f7c3c9b93683dc23bdc7b459c20f8bcb6fff) (k 9 16 0x16e35feb7dc8d70fff84a870f0e56ecd0c09c2438799e109fecc0f308135c28a5438786133e18120f2c67b13be4964c46799efac524ff8e0bb6e8f11beb1fbc872c084a479b696fa01ea77c90fda5783c47cbc779fc3ffbc8f0fdf1f27f70871321fac4a1b95fff255f1d7fe3c50e95ccb7a218d6ce8c0803ac3c39f61cbf11d5cdaec70f03cd7ff8e6358dc0894043fa96f9e29c0186af0087f50440853db87beb3cd70943c6714ecf71184cf660483cb03cefe33df503c190fe37d18848617b751280be8784c639911091acb40c3cf3d9edc81953f787c9da01491c696c52448cf7d31fbc4b2ebc3dc3808d7de64dc3bd30bbafbc7de34b4a1ef634d63d718916e9605c70c35cff490b52dc36e0489ec5b8196e33d8b0f629ae496e2f859d51ff1f08fb77fc2547aef7eb054ff82a60e957c297511fc2317d0ae6b9e266773feab14f0478ace3c776f2c960cbe83c455c93b426ea44bc884d84e1fae7fcce38cf0788a3c338e0dd71a779de0d35b8c9f3c291383446887592c1e124d5f0213f9f5de8f0fcba53bcfa50b844ffff900d77cbe7bfe14d242eec16245bc21d701961f236f57290e4a021ff27753edbf1974373b3f87d376b061f7ff72012501e5b9fcddb9b21c04945352fef3b6923f805ff722501f0e026e07b280dbf791174dc9427e31ff0b2711a6e7feff9013111c9dcaed639da94753ec688a2b0eeeaa774dc36ebcf605c26f5cffc6738c570271de5f433c392f2543de4571f4ddbbf5329b7d9dede59de007ddbcb71d5bf))) (br 90 (br 124 (k 8 12 0x7c3d6d491eb6fb067b39e4dffc90cbb39c67bbec7177bf61832e8baf6ec39ddf65d1d877f2c05db43ee8c8da1e2fee99f2c0c301febafe485f2dcd796da19d7de83f99f25b6cbae6ffdc6843b4bd6df5c037e3bc3a098765ecf9604961f0c7fda527eba5e1f32444bc7d87ba03c0467163e6476df4ef11871f74975eb8f8e6fe4836eebbd9f8e438ec3cba2e18866796f90e67d33e21a9b6c7ae17536beb9bbec292dc60349310e81bde12fc930525e0f843abf13c1f38b028d779313e28e42ea5b41affdd5) (br 136 (k 9 16 0x2795c4db4b06797d477a60d9de338272c08ef4b09e53aff813240991a2211d4de5614a4bae237aa4a3c2463836a729258bc0db8b1db7dd1d37fc1b01edbed6e145875c56395a5e9fc671847b884f28597e5bcbcbf871eb84f2813b740d9b5956914192c8e7827ff836b709ffe06d6e7b8a4a836551611164188d5cf0fa4e0788b6cb088dbffc8206caa0c65659131eb73c67d78cb8edb6fff037ec1bb716e604d1bf6af2897e4d2bd6ecf74c7baa881bb083756bfc76d03c36b753c688d29ca467af5b91d35f07eee0dfa4492a2b33caa8d11ca9ff0b5ae61615f8d0fc57cbf304dbfd2263dd6ee98a2365b816538ee9d93368e8ef93593dd5de455cb1dbbc18fab20f24a8be23df5d7712ac516509cb03cedff22558a70278ecf96679d96fde1341a8a76d146c8a1477e3b6c684f638d945b59f2c27ff8ac1b320cef2fdc6d38c8dbfe746fb4e331a7fddf264b69e2876ef7fc2646c20b0be868211f3e9381e7d7236079f4220b2e3ff7bfe0dcdd10981a110984ef843868ac189e02068ac133b2ff40a0d98e1613730458f7f108a9c62cb79c76d7d02afcf6bfda172436b2dbc68288c8e78b71b1fc454fe30b258edf2b192fc270ecf4bc09eb8263394ead0157f8e16da7b0284c73471e0884c25151ae663dfc5262fdee4ed7d0588d459605c60b01d38230ea2624d92d3f9582c1196042676ea5) (br 128 (k 9 14 0x594698e81e132de47a0169b8862abc2317a020276f955c627aca7457bd4b07d2f2e381d4596f48b8e0302cbb6c88c2303f7f4d4e699bec78df75c5f9387ff81b05d36ee0251235f8611cae2b368ddf4b8e3d7ba4389026439e80f2b09fd0ffdf2fd3694e8a617db6bf6f91b1e1b6eb81f270e2b026bf6fa50fabaaae40604d2f781db24cf19f8e4b7a695fa5e50be5751d367b770fe28e5cf97bae259bba5f8e061d32f4bcb8f19f8e25e99173de8afd35b9a73f2c3dd9b4aa47cbcd3289ddf02f595db9a5343adbbe5daccbc69811ff2417adf2fafa4da1cfe38eb6c93936ad4612fd39e39042e43fde6d0aff5f487f2ad3a55d37fff4b71955fa7d732cbc70ffc7caf06cf1b746be2f8140fda8c62cab32f2886d24b77c0a1b31c6ba5f947d299) (k 10 16 0x34f05fe973820d8d3e4b5360360bc17f9443b0d3bd41f831a23472930e1a46af9c20a8de0de47b5996578da6ec2230286c7c8d2c2be46adf60da59b636c81a03f4f1b25ccf919b059706c15fe693499ca72b3491990d2e78273d3c6c99c270fb17f1a0b246d8356e71ff81434f6bb35ed93852e73543df5dbf24e955240d74bf4e17dac92dff5bdded1155eb7b20360f6da2ea155fec398a398e6627ed6f762ee88caf557ce51bee6fd24f4be42838e9dbc49c738b6a38d24c2ac9efe9115cccabf93f92fe3688b5c13ac546954ab141da58d11994ff0aaa8dbcd8455a5667b6b1e341b7caa9f2aaabb80bed76ab142dcf6d8dd397e168dbe41754c4caa12be2670aee299f1b79731617e8dbe410f9573bb2f2d3c9ff8f62eac9830ff657e832ed6aa8e10671b87fff23ff5e0f5fc6a6c5a0da34d2721f0a6469a31ed7be4ff851199f5f1bec0dd791aca164814e5c6e1aacf520651e6994d670416916db611e269aa8d7333cbf162d2a837ced1541aff4e5f8bf715a12ff3ec7a1c6cdb2c19b635cc2ffdd51ef1e871b36c687e2364bd269f936c6ca68696098ffd1b36c6b980cfbaa2c4bcdfef6d859d7c3af903efbdb1a1d1c885c4ff650ec6de4da3fd94ea6ec24b778363a77c6d85fa0d9a78d5ae6943a1d308743a610ef1fcd8062c6d9de71ed96a9a5a6571b1941fb63433ef982556d8e75b8b07b2e93a1a7ed8215c1a34df3adb2351d89991b5946c7bdb1a696f9d0584d99cdb69df3addcda184ecbf1e2fd5cd2b7da338ce36f91603db6182fdddfa42bc99f492f095e33b0e34d946c7fb2fc8d3ed1d8d4b263fee2657c8e692362c2ab9b1e7df6b2439465f762593b436da69739aa312799a16f5b6c82d4a870f659276e89)))) (br 98 (br 124 (k 7 12 0x1310b1b058538c2c76f5f0d539c2fd297e25f5c2035f9dc7c03e346719e89f6fc49a72375a55ff638c1b553d1662da0c3157858fef48a4f7f765d110884529917efa5f813010179cc8b1f3b8e1138f813255fd61a7a08c8b553582fba0d7f76cc73e0a2ecfa5de97acf011b4e828bf5c369087f7a18d1e4bdebeabac067385f639c3bd33fdfc9) (br 128 (k 8 15 0x2d4997f3ccba60f44dd499d019947c311aef42be56d098be9e2fe3cb3bc367a4bdb2f0076a34a6534c7ffff86a954b4d25a8f1df6407a35a6b329d1f9307f4623b206c3c3fe51f4a0d8fe690fe507af992fc7f33f1c5f9fc315f96f41f4b02f57eb6dd225d7ffc311a48f21af5fcfcb760652e38e8ffe3b6974e8747c03c71d3bf6e9f5c1d6d3b8338e3a07ed9325466d13df8299fe7f7a7786d9f8e3feef3c5754c7fd9b7fe52a8a79784ef128f866d28555ebe1fae49a4d30efa6a4d61799f2e07dce65474e4c69d6513a5de9dd0330e6dbbd20ba1d77a633d1e7fddf27ad7c3a923364de50e9eee708740d1300e9320e9ce0a958539378fcacc85f969784ca90913282a91f2bc52bfad2b3) (k 10 15 0x39c57b16171765dbd1d13e68f7b41fa75926ba6d4b89d362fae8e1c7bc8a2626f5c2f06a6fd85f5d3135e4ef0bc4e0d4dc939d744bad25d7fd81b07e38eb6c909e7a742db6ce9c46ac4deee468ac0d4d8ed837820bc1a9b38c8d7e4c7a4b85e499fd688e492f7b23b2e664291cc527f24d9a2f177d9df265c329d13993d726c0fe113b30feef0dc91f0a43e578a598471a0edb72fec8d1db07964afeb4a2c257b98afffc9991c3ff04e2ce151d338dc3ff87172899a10e0c679cb44ee62c18dcc5b8c39a4c1f0ffeec73d51a47c31e9b356a3ce12f9c231c91f9311569eb9764f4c27cd385cfffbbd61eef6264691ae693a26592083dd39c379f6693d922b2ca4b4e8a669b1cf9c3eccb643359934546e9c0f7084e8803f6df01f18780ebc0a8cc8e6e118e49ed257ce106cdb923fad2d487bcf7ff29a6ffc91b43f835382dab169de5f62cf6177e097d835f924a70a8870f96f3fb161429850a7af2858d779305d93feb41f08d2aacc69fb0bbf464b2cbd19e64e70fa58b81a0cf67b191f2a466ef5e51a7942deefebc0db6c909541c2d6b6b304dfafb46f9fcdb2de9eb836efd226c131f0365e50545d91dee7b25a0107c5b2c999e3f81f0d3ef3fe9a604c341684c3b0dca4e0f9fd1e64e9dcda07c68776d07f4b7b9e160c621669c7703cf536942d05f0ef4e30bdb7438d6a1dec99d1978473a9c5f8a2c161d65e1309c21766a87fd9ef473a9c583029d6be517fda64c9657b18a3ac2db74ddca3e89efeec0ad2936095aa59c695f32a5b082c2bc58e8fe53b91a0b07831a769a4a23e2f28b21e699543459d933225dd2d1a6b59c62510bba64abef75c68715583fad2fbd4a73a5e90beb5ce2fa5cf2a48d43aaafffc196b8d70eee2161df68773e87c63f5afa535b685e90d6be935a35afa5cf0d773ff5f0fff28ff9f5e9b688ef7fec079279f1a77b4bfe3dcf060bca98accf7fd8c1b7789b5a3fd7d2eb05fb728ffab87fdb7e1fe7f0b136d677dd06ddf261eca76489))) (br 94 (br 89 (k 8 13 0x38c66935e24d9dd9c6e1aa25fac66676f0a37c69d47537b9551c6eff4126f136dcfba2283fb196491bd6dc758daf5f8633b28be13ad4b55bf2e80f209d75f2489e4e340f96a1e4ce8903287938e7a3ac93771ce3c92130e0bee56f26643c5bd789f28876618f5c90bf0e6b6f91c999e12219c461c13b797f7639eb74aa235e0e70d56f2fda9b76382c7b9ea549361d8670b388c3fe91a468cf4ac4aec230e331146f55f2ddce4975f6298f442e75bc90f028ef0c99b835b9f920bc21d1603b41ebf9ce10bb7ca77) (br 101 (k 8 14 0x1c2ced2223b896cdb824b709b8668da94986fdaf86ff6cae13dc30e7db2b84866546746eb843f6ce8f5f13646a3e4c49c24414b497e5b84eeb425c692d9fb2343acb2624287da5b84ab5f3864cdc34e30bf2c223adbe11f0e4ebdb846fe92c2d6b7286846d964ba8cd9786a4eae124b84dccae123fa04753648eba8a2625620f0807693bc981de59c86fd88d8635f51dd248813a8b02f08be215c8ea690d9e55fb71fc467c63a8effc5a173ec4b8de51c7a10775a22526daccb1a172028e889bbdb6f84ca1a1ca8d85c9059d1bf26d0f0dbdd) (k 10 17 0x972afc06e5b20872b8c7c19f10f3b8d7c07f283f7f0c7b643b108bf6e1e43e31a13dff103c86fdc8a60f03d6fc671dd822c6be1f11a86bb215e4fe2219785270b04fd46ff12fc8f2160ee42dd0cede03f681f957fac5f08fcf4a33d2ed12dfc32acabda6933eaf29eefc49acd67600b1cfe0fda5aec731d825aebb638f9523be9ca078fe7f1305cdf910674798f2df3c3d0bf5d532467ed2eb1766f478e633cf4a5bbdafc304724cd28f596ec88e478a83a5edcf7ce770ab446a8803ed9dbc67172c8af67f633c93a808b5bd9eb05864d984ece8c666765af2345acc3cc9ac6fba2d24eeb3bb0659a883b613d96f25688d66be24850eafebcbb1ae75a508dfd7233870cce97f2568292c8a6dc9cbf9231deca68dd0cf3c5df74411dbd84f77f257e197e39c68875bbe11eb59c72558e50ffa39d3be69671c9d0aef5a4477eb64c721d871cc6f4d91eb528e25108fd6f63431fb34a4db9cb3af8ab8d1caef49bee891289469b5d7ec787922fa1c9618db24e91fa4f7f7663adc12b466085201b7d3645f2518edb5f9d51fe8c76ddd04eeaeb808befd87d2e488761d13feae874fd27873a9d64c3a27038c159f2352b687618e7a2ebeff42775bae4a2328633945d637d9d4642ecd7c672eb3bb371b0d0fcd81ebf13741243915f2343bae9d114a2acf4e87b1a26d74e891e8c67b94ee0e84b118fac2f948d90a4b475c953af2b721f053c623b75f05c5fd6119577e0a345de0a375a522250f91abf37af9bb301f1a36df9dca27a1957aa2bf1a16edbf1266b69743cfdb72fc7c0a751defd7cdfd8655a08eb96dcc48af87aca47f40cfeefcee1228e53d2376ecbf32809d39875d447f4a25fad156fd0d01d98b0e78f1a22373758d06dc604f281ddcac9ae204e88a5029c7d123409a3dcc23f59d0db72078facf516f7e3a77ba511c4cc28ccb6fc55f58d1295eb7ea457e1cb))) (k 10 17 0x19ed66918da59e1ddbebca6bbf05f91bea53f9243f6844cc2edf96f96ec2bd285e5b25d31cd3af2c91194cce21f2a6521bc81975a77c6bca76cc9c5fdd24911196f9502d181c4af115646bfd0492c10fc38316e4a44f657bda31badc115f3eaca503aeb3e70cabf731957ee6955c3df63dd787746cc7fb39c614adfde5cf08dc4f45703c274e50491b3afcaf07b3d63db18ed2e1c671874ba3b7da11865eebc32b7bb712bf29fe2d681e010ee7a3393df9b8de1fe9574b59844cd7fa759be1dd685cff0c166460c6088c83b38e217bf16289ed9f11e392fec1fb5c8d8d6da753e8843bc3b89a495fee43303039eff79c695b9a56fb4d2b71604ce23321fb6cd9bb90ccdc37d89a898be7ba34ed3e0e1fea087fdfd66b05907ba0d95c7af63d5706f1d28f73c2f9c576938c42945370e783ef62f287270997b4a0cc51ca9dec588da4075073dfeb42837e70dc9c2260e306c21115558af079915dbe240e11d294a24902afdc9b8931bc24dd6e4ae76dd06ecfe719f249cec32d791e788f68e38719f6b78a72b804fda4db9274ed125d378f7b4938fa702b3799f61d388c7ba75e5ccc994ae1cf4ebbb4481eca452ad8d1c3d42ce1027ded00fd8ea0f875e910e4169371ec075b6807d45db83da339b7da1cfb70995c3a47b467b7214d18057f86df58e595c2492efa99786dc5ad3d8bf9423f6caae0726dc3dd0af09b80acbc249371977c5706e62f9ea81e5d32ad3283bb03caf676d65321cbd51f6134bfdf0333c90ff5fa4b2dd8dc8c49b2b3c496bd99edc6ca38fd80f9d6eca2c7f8ff73e37bd0a6e7c6b9adeb365e1aa0ffc79239e4e78be5089d6f941c9d74b24cc3caa1575b9f34e59231dad2b3e12263b8c6639f6d921e57e509b33ae8fb26e4920f5fb6c49be8be4726dfdc699e21db6378aeea6cae333c49b6c6f15dd4c0cf8be26761176f95c7fa391ca9b28e78de21dc039e2be4682f9c552741ce12aaedb67181fca2edc0ef0fa437f0dd73a10bff)))))) (br 120 (br 94 (br 143 (k 9 14 0x1e6ba7f2fe29b1cbc30af0c53922bdfc8a57f7c25fbda196d540bb7f845b141fc1f978d86d4436f2bdeb8bb8837a365e18ffb474482ee5ab9121bd87f4362af5f11a896ae496f224b8d7f9648d8646d7dd0f33f9ce6397866b3cd5f8428de0ba2b511a7fda257c621fba80fb573ad0c6d453e767f9cbc31f2f3cf3e421f37ff9cb7964b38890ae8df334114ade5afd785bb43a5fcbeb45781fe79cf921b8bcc22be5fd432eca6c191bc48f7e65b76d41fd6fec285bec1fbdfaea3760bd9f9015ef3e7a08e27f2679c533cc53577715d76658efe7fc15e1eecb61fad30ac8633f02bebe9bf8453bb8d4b5838b4579cbfb18fe7fedc7ce8b1c2179e7f1116e909fc01bee5f3c7b1621679fcecf6622bbdd9076fe2c2121acd590e767f37c6bec33af858c0bbf97fcf272ac6a8dba7085885fc56aa8e1437bcf0b3bb70f57f18f7f3b05fb5cd7109576b1d97082364ab1fbac370dbcb4f) (k 10 16 0x288d749556df60a376f6932ebde857cb4d92d3c0893b4097f839b74f14f26585f097ffff8496db8e13eddff6d02f932c09ce1d9fcfff0964af932de912887fc9225d6f008226f6793a68b4bb1470fb6f37c7bbbb618bc3f1106b9c4f58b7a6c7088c52abdb7967c5bf0984f64a787b142df68a3e0e071beec3da7b29515cf9df309ec9125d9689fe618eecb7e407d4cc9761ff32eee8deb5c419d3431bb3e544c8fa4bdbd03f24b6ce2da8633084f35d889b1aa7e384f960ff146d9766486fc9975e3562f40c8fb54b219c90eaa7810fe1ffcc3b164efe5ebfe16cb53da8b3a1754e4829809ec96f249d3702d73db6f13c25b8a98b8a6ae390129efc9e13845b1e80b9ed8f6ec6f8fea62e9fde9c206486f9ff084fb8a36dd8f649f2490edb7d9ff4e7caed11a0b1eb7bb3d792a62c16a25127f50f3532682db131f139f6f368eab9f874764914fd877763dc475b7cc6fdb8edd3fc30a393d9ca6cf67b729e3acb2d1827b9725a7fc8bc12fbe14f9179f23382f26a92b16b36329fac178a91217fb0a6970a29c499a63738bde9acae2b9ddcf32d66d3dbc2b8931ca614962f05e232ba9c26a92b1bef166c653e4f08969e1115c467e0ecbea9fac047b0766bcb4f1ce2fdadf6402fb3b0d636e9a085abbeea95226b687bbb553f42de6f85c716f1ce07057ffcc3dd537f416fba3a7e029bc9f1a378753fcc0a4fbbd61956ff8c6c71f2c66dfb16f3853cd63cb1785afff385afff3e38f433e663adf629ccd66c765a6c559ad68cdfcf08e71cdf16bcd9b33ccfb14e3373e2783b363373e27839d969f5e1e934ce7b12f3d2699f413bb9a1bbb92f3d6d3a39fcc635aba338eeebbbb78d42bb515f413bb8cf77719ccfca98d4f9bc99c5d3f2f267f93bb85ad4e8636af9329e197fc715ac7157e65bec60957e638ad7ff9ebc05c9b742686d8714dbbbb4109a67e688bbf811b3ee4232211810fdadb835d0a30fe193a98610ac9e0e8739a1bafddcb7a09f0e58113dce7112d9b0d739f17d9b3e4ca6f1eff5e0a69b6ac4da799b9445d72b74fea14ca41306fb7baf3373ccb519f866b6d1896db149bfc8bfad1cf9be40ac4fc7268136dc56c753975fec09ce7cf422d09e2e19477ff913cbffcf51f23adb39c19bfe849c1f14efea12e9fc56db9f8bbf)) (br 92 (br 122 (k 6 10 0x5bdc8f6de2f1a8e8d59a1a66f53f84e754f1adc89c2f220093fc805737bc09fd189b1fc4fa90bc4d93c2f3a12fd8bd2953ffaf0237d7b6a2fe93f84f0bdad4875cb1) (br 130 (k 8 14 0xf90b2973f536f9bf68dece366b37832a62d4f167513d6b10fe54a79bd9c09fbc9e17b1df1de62a11eccfaa7f2e3bf7c9e2f219ff6b5249542ecc163bd9fca987eefdf09b5305e84354d85e7e8b9736f7b78153f7537c6b89464b3559581ceaef7d25c73d5dece19b7e8baafca78e716cd1cf99c16e39e38a539fff5f7f1fe70d517fd61962d41262fad6e79d4273915ff8b4723f8aa502e15af82e9e0fea73fe2acf4910616d142729f7f18836779ff6838a6d26bcda509ca7dff1c860fe9769a6143ef0fecc394b984ff36c3554f0231efe0ffb53c59d073d7a84535239d4c43d798a84cd293f13cd0b1deccd5aed35f52e1c05d2bbd7e3a5909eea860a9abf9dc80bef0de38a6d4afe727bf) (k 10 16 0x10dde54e52a48844d61f888ddac0fc4c4959d0464b62b0af3f0655d7db0346fd40bd5ce10d3ff523d89384185afcdd98249b1ab69995faea40657eb3f0184f7e6fbe07c2fbf98822ae0d1f9ffa9e116c76f59ce2eff5e2ff2044830e57ac82e7c993abe75f6c34b217ecbaebcd65f8b818bf5c1fc59aebd67b67e3885daccc2bce37e2f343e4c9945c5b50bf175fffa92fe2ce97fe48d77faf35994d414fc0a4d3a9fa1ae2662d5caf07ebeefca035fe68e1ca3ad483f87933fb52bfff0c13e485b502f4e3fb7c6a1b4f067c80dbe7eafbf37bb05ff6e1c8208f5776e1c0e09c873f209b406db640e6e3b641a906e116d7d92bfaa99e1be9b22a007ed9f9fa6e2187ea96aee41388be113f5700cd47c7e2fdf9bc38113f2fabe919cccbfb3c2f34e1ff9a8d57e6e0feb2ae06d99be915bb0fd2d7e7f83f7117f5dd1a87f7f02fd63fdb0c33ca199bdd037791db6c3158bfacb880db5fe5fcdad619646b0c562b8dc1b258ff6c3e260706fb564b2371b3899ad7ee26b1bb3a9bb086abda1b32d9bc8b394cb7fe262ffada57ecc540f836a9cf06da87fff208879e0db57fd5cf6666e00fdafebe67a45c3416da36855fdae57957850c0a1b5f9b83e1b5fc5e685fd1e970c6e0daac96f10d4a1b8897f135be1bed117886da8e7fe02e1cfc2b8b19b6753a7a9ac70e79a9f8cfb25fc5abfd73582b0fdc5af3cd497b66b0fc178fd8390eaa416bcf0585e94068ff85aa6cbf8dfbfeb194fcb13d79e1f89c2f6a0aa586b5bc6bb237cfe17ab97e152ffe43f9cf52c9649cb2e749b8ca3fc38156fabdc85eb4278bc36bc65b59ffac30ffc98af1fc5d599b661c1d89555379de63351ae6c3ad0879af10a9a1536ecb5bcff92c7fcd87ea1b8cd335e66d9f91766e168baf05d9d27e1b53cdc4386efbb48666d7997882f1feac6966d7ad1acfa96f415d3e59b5f6fe1fd2f1c0bd396c869d))) (br 98 (br 97 (k 7 13 0x14ef1ef3dfc63d797fb236c5873573f51909d03ecc0b0adb241d7a0fedb77b9f6d905344667a0947f4b2747a7e8ee3ae90700ccf1c2db4c2638b51c6dfd28016f1ad8fcf7fe113dec67b417028c7780a36243864cf89eb4a23e05ca76d5327dfc5b5065526d7d66051f76c90c5b5add82c0ec9b8f6660bbb6a57cb041ee88c2c5c6b471b7fcd) (k 10 16 0x2ca3fbcb2e71eeca57339caf3e96d64afbbef167bc56886a963e594a1cc6d3a6187348c266e5c737f10ef06ef780c179cdc4ae70d65dce8def465d83ec41f01bb6a3762cef4b8c4bff754db241b191f02eacbf3239c5edbb371c1171883b6dfbaae72fe7f97ff61d5fc5cba32fe5dd5817d4d05e1c0777265fd248852975bc22fe079e378ef09a247a49768dc1218bd65ef2ff9a743bf42e73a060bdfcefca2ec8d06592dff060fee74b7a74e70a1ef70b9cc21d08a6c2c5efe05e5b9efc3fac95d44244b9d5107d5c58df4affa6f2d79f8cd3b0f92e7e82eff0ec658450c39b4e621370eacf84c4875fc5b5e701da5f9dcc59ce7085b1b55a0cd42cd107b65e5db1c355257f04b3d077c149f79c70948fe765fd8c0e2a8a9bdb2a91b7f411cedf0e235fb898509db38293b0a79c0ecfa99a633988e5c6a52b528656a0a81bb315320f943fbce2c2879ebc731f9bed673b5c660b63dfd425fc6eed0887d21f5366dbe1ffd482ee70e9df7f9701afce7bf8789de2d4396bc76c2ef10ed5866ec6dab49be8cdab1ac98f9fc31e71059ad25fd281b665fbce2d5fffa933d2cd2b5cfa3300c7c5ddf386dbe875ddecd6d8a6eee8fa351f06cdad6ee5cdcbfaac31667d1fa2eeddfcff94eee4c12f3dfc4affe5a91ff679cf9d752eb784165d91b31e9c4aeda3ddd9b9ce2c18cc3fa5bd3bdce2ce867b04fa3b77cb84acf9cda0b998b3b676edfc3bce9de2f48f6cd2e5b21a109f4e1096685b51d70840f943516362cdfd97bc23c70efb274b294548548459c39f94336202298b387286e65e192d44627f092f32a7d9030e3a79945d7dfcbb804e71607e2eeca96669253bced9ca29c021641c7f9763266c4bbb538429f3b28b05997853ca704536738b77d7dfea9a24b53855e19e3d9bf83f6be157ace506578992daf17f9716e351996cf7b9f0e716362ce382e2efe54953c269b394ec709110e7dbfd483fe12351adff9ce0ba939d19521d9937bf27)) (k 10 18 0x234479c7e3a917d2341fa3220701ade465b89ce637f408e5ec2cc67fd11911d49c7e460d6a3500e15b7250d57c1a650393c69d815bb4680a44b767d475d6e45d913faa655797e46446f02f2fdfebcbf2202c32fe0b0eca7f9e08d902fea974a0fc6c043ffde5b7da1cf5ecb7f0518c880ae59e1bcd3286cca4437c3450b6e739e20179dbcbfa319d9f52297f472e9758676f651cedeaf19e5007466f33b98cd2dfc25dfede3ddbe50a2c66042e207466f9be8c334ff26a990fbf14fc6235b33ea3222fb84c4268b0ff3f8a7b8d05b7dec17aceb7ecf2b55a16f0abc0350f14de5784a35a7e15f1a2a0d22919c246446be12fe395b8516de5febd6e8408a4c7f770e33468a870dfdbd1a1a379186b6794d6dfc21ce14e7bfb78de6794597f46d7adfdff83355eade391f80bdfe1ffe7fcbe0bdfda8df3faa8c578b093dafede02c3a5c0bec64da6b562914eb9406b36de59233132c522cd6862af5a25c7f6a4e722bf43ff8dd24309af108ab8575f5492cdd98ce2b911faa82e0e0ff44827fd5c6ecc544b9fc0b8a57b228ef91419f8d554df483f37003c31b80bc07df031422a5033f268fde099d159b870546ecc864b1fa51c13f7114adfa03b982f453f061ab07259a81cdd5fa8738a5795ee46a7f3702c9a350999b2bd5c1259063314ff49d03f584e836fffe83633ff91151284b60e55df828a338d583956c294e87fbbd5528e8ffff874c5a91088e874ff2a45d559ff7a83672ff8eaff2107f2c732f874ffbcff8b8d436ff871de3f1b9717f351d3faba5195e4a1f1d5193822e3a322638e877a875528ba6bdc886d48b745e17ee8745f8bde21a2f790ee81c3ab7ea2b8bf14ef47a4ff1a28a2dd00e0d8954bae863c0ed2bb2cba3714192eba0d87f97141b6946cc05a7b289ecb6ed45db716e9e65efb21fd5f572c4bd2ecb28d9d3688c0989d42302627f4f074c4cf07ede19ff29de057143276ed7c68684d05eecbf5e62846d413a359efdf00db42e29192c2f233a0bc4e3f1ad4f502f46b3de9e334504b1198b19a2f091406f79db394623f05ee18a337785e8c89ff2188723145fe1d184e17c6e7858465b9fe7997bd2ced7ad5b)))) (br 122 (br 92 (br 145 (k 8 17 0x2b8b2bcb0721ddd601371bec1d774c0f013a6b1bbb073e804e8041e9e6df07aa68d3e314d67d80b043f9d9de3a31830ca4b88435314d37ce3f27d18c04e8df7d1d4f3637e187f6f09efa0c1fdf4e6cdf036ee433a6b9770a1d30c888bc437d7b3f8c752c1142273d9fceda859d774b2746bba593bde1b964ebe8926f7d1d6a1d0ffde0dda75e699fc1fc858f66587f6ac12c83acd94ef67f3b7a11938746ee4376690d361267a63dccf82af0abd9fc6b537e1905e94635104c64955c0bea40bdf463f67f6a433bec9dca18f4ca125d90d0e6b788b9aa590865b1599f042a538c7ecfe31bbc5e6383dc61fdc7edced) (br 133 (k 8 14 0x1c85e12d823d5fdf5686835efe2edf6fea4a2d34720bd4a6c1fe1d3cca2fc71825fdcfa9c653f8b6a4ca2f573b6538a22fc709cef4b17aba5065635d82bb2cf90671eedfc269ed5d8f7e192f976322f63e5d3174537b2680483805ecd79607fd21f2ee110ff6582ef0fef75631c1b74b2fa7b4926cb7a3d14c08a626fbbf372ec25832ee8bd3bc9bcb642793008f417e506b463dfcc7bf0bf4fa25fa6de85b32b1797e9bca64e873afd48bfa633c2fa6eff52a1002174de3871a949fb07b91f594ca1e4fff) (k 10 18 0x3d0a69cffca126d409bbb413ad7fd87dcf17f4d98043b7e14dec2ed7239ff5d4b3e6b02f1a99ce0a73afb37dcb89c739eda8f766fbcf971c6d49ea4020ee56d0130875f41f6fdb73c69a05b5a8e827dfb6e79a84f5a32da754af046b2d8297def941e4b0235bf2917edb9e0a448dac6159a18c2afd95b57f4c2ee97b34bca8afbddafb3f8d34d854ff3fe4bece31fe5fd7fedb4bb891a7ec92dade7b7eef440f7b3f850de9b3f5a1f66845410879f7febe0103dfe35cb07a99b4fe3785385e31ffde682de09ac552893c707ffcda932d3bdee43083c9e0571f73f958e92655fd3c69983bed7b54a9249fa697f6383d4e1a983bee30ae94d658ca9b2487eb531a8cadb9e7f1aead523076d125b4255b1e9fb17c33e45a679a89b14814554c3273eb38c4fbd397048293c5a0e996be08a56c5aea66c0f01298600b0414faccf775439f404e1b5ad17f9eb7ecfe6d0138c45c1c223f94895260985c2474514de38229422a3260e81ebac54936d02b6cb8da14fe2d0ffcc76d7de31ac29ffdb90ef1ae1fff1f25f02d43553bf09ea71afe54efe4e51078a38f2433e9239f55dfd3c72966a7cdffd8d41e07a9c77dfcd41f67ceaf91ffded17a303997b3bf10f6a4b50e6fd271c3b6e6fc9725e887255b1c95c4391378b8238773b7b61dfbfae182f053d72ff3243c07bb6664b6b867f03c9c1ff6aa4861e6fa489b863eb322e409a103fabe4e767cb85f0f517229808a62fbdc9b7e3902b1ed17ce43cffecdc1bc3c3ffb9633fd80d50c7232c0433cfe27d80d75339fd67f0f7a638234363d6696f04fdf6b3af40acee39fc7221be86fde7f020fa24ffef69ce37cb873a7eb11ea13f3c4ad3b5f4eadf3ae39ef6dd7c84fd63793f689e0bf1e89dbf8318bd5d44bf81ed1b7bc156313835287627afec6136a12ff390c57639197a61366b26d429ef707f631786089baa69ae137af69282f09bd62a43de772d9))) (br 94 (br 124 (k 8 12 0x6f6a111fe587f679d5254cec6f1b16e0433ebec631d86de83a7f0ded2c2ba1fe4e5d9095a103d9ffade18d2fc88d515e9734bffd4ea7f9325a503c0a51123619f5fffe841228bb84103b3368ea537fee3d5f890cf337af67f0b75c8d4360d9a83c88b71b7febc5fb2a3aeb743af74ecfeb617ec4af921e18d8b51bd44ba6df5f615e95272c62d4af5f9fde87f7cbfe0ffeed4cabacb023e1fc6bf9359125e1ff595e1fdbfde3de8ff86ebc39150fe8fbf089284b5e546a3f9ce3e881e34131f9967b6b2460828136b670d648c7efe4d63607adc21affff55f) (br 96 (k 8 14 0x23cf0da52291b39757f8617e642f8a090be04975835d821b7fc179d328c2d7fdc402c784c679e1add1dbfe4e7fd77a804ec3e31a10be29a15bd903b6db8d4ecf1a9382f2f87c6bbebf930c4a7e836ffaf92f53fe4e0dc946447b971364e178921f7f8bf92a667fbb709c7bcf1d8617c506cea3b6ec4ba491d07dbd9ca016ad8f3f4e87c73975a0142f452afdc3cf75114c9dba398f70d14e6ea097a317b6eeeb87b0a50d898f5d5d7979ed26cd398e993d98b2e3cecfe31c76fc67e3dfc6856f7ebfad1edc8cd73eaa6876aedc6c1b3db1dc8bf6fffaf) (br 128 (k 9 15 0x3ae69e5639b4e9c31b1e2a7bb35ceec29ebc53b11239b4a1ac8a762de2c3eebb0bb15e693f8223279648fdccf13a6c2394d09d3c87ee59234dea695e2799a3e09913611b332d61fc738eda0ff2fbb3699f7a212ded92ed457f5e264cb26f751d75dd485fc9fa9b0cd21fb23df1ebcc95e6d5dafd8890c697dd83ffb9936896ba3742af187c1f2d17c509c609765fdc294f0764e66f551660f8532cb45f0c3072d1dcb8e42f6085a9e17fca31c89273963e63afd6d78921d98decb1e8fd94a2331e4a365d8a11fd263c86dfa13587f6219af0c67f18e5d9176c4335e686cb98c55eb38f7a719ee1f97b1e27b195e2468618fe257ba3322fe8f5d12595edb318c5655ec10c8e71e6b6337e846b2373e1de843bd32f243303ea86dff75c5fe548d29f2ff92e5ec78ebb1dd89764f90dbfe8f583065bff0d65bfaaf85d9fd894524393772729d9ea3c63dcc81ebfb7975ffe32ec3bea1bdf36a559e3bf7f5cbfcbdb626efe18ff2b9821895c6f4d931c1b7fdb628aec6dffd27fefebc2893b5c98e7923527f70ed28e57eed38be67afaa3fd) (k 10 17 0x7b2e96dfc07e50ebf42fcbeadf6496a21daaf18cf4951f649dffe5180bc27d497eb09cbfa9db4f76ade1413ddd73c40263ea1e3d5bf9582f1eebbd3b7cdfa9a7b92e2f06dfc556bf4f47990e73ce26666aa72491e39ea14fb867a70ab7fae11f2f18ecf8c3ae26ab09d9ebe5605e6f47aed2639f733fa5f9562f2ad7e145f94a792f37b3a216aeb316a786fcf1d07663eec9d1145983b292d554f1c857881ba20bceb3d83c633fd9a83d6e2dca5d0a817fb6099ea3c614b6c2747b78bf5b5ffa512fe292d554f0841fba3bf701ba39506f1e2abaef7730a0f968bc1d5a28fb07d5cd972a8737439ba5dd98ba524b7236ce4bb850bc3b1ccbcdea947eb8abcf635d0b79559471733dcf7c7fe84cfd37c9076ff89583ed174ff567fc7726177ee5c71af1ba224c8467307ab0e62acb0455d13f556df540f5b8e56f5fffeabf0c92a215f4695a89a6c5395c271b7be3c89d1309e9596556c4d3ca21fe89b321918367acb5e2b1478c3b9709b663319a257b3955ff1dc3fdf703b5df70c8c0fc3ca5d16bc6bc4f2313e88bfa7b3fc89e4686a3c6943e6299d78637e0fb8dec57bfaf321ff1f7bafa2014ecfe7b5ff183bf705cb0eec664d9ed9c16e78cf75c2747d853645516737ca3c70c57a2b3876e89ebae47a6dcdc4861fdee8ed34e0c4eeb4f44bfabcc53657b395497ffc770d4edf520fa583e76330f9cdd2e9957c3da9dccbb9e0be89a127e3288cf7133f62dd2b782f33c4f6f97f406dc7d84eccf66ade35b6fb35a233eaccc4db5cb2e2ee78db7689fe19c67cd483b7e03e7697ede9fd88967b3b7a5fdedbc62dbf36433fd9ac4e1ff2678cff7acc4a3be0a2bfafded09d9f18b42dcf933fa31ea5b2afc177265f256636bf176a236f55c0dc9136f49623c6d28237b078dc93d937103dff53d789)))) (br 100 (k 10 18 0x1c6e44e2fe45c68c0f01378a3ef8e185fd347b5f1597f3c4bfe8598e327514dd7836caaf036e7d563b09f7f0db04e778910179fe40a4329df4f5478c7fadc8a26f8dc85fd3435d94561c6befaa29bafffe3865af25f174918f5978c38c44c6c3f817f131e27fd599c3ca2c8898fef7d84e4ae73d9bdc61a5c6fb5ef47d7bbf8f66b89b7eb4289ffeebffe1fdecedc4bf917d700aff2f13cf78c02bfa31e84746ffed4e2edfd945fb92ff6488ba5b0c5abaffc5e302816e97e767f2fcbfafee89bffd7e3e78171b0105ef70f3daad7e2511f389c6c490f1ffefff5e0c99b3de8bfcf39f60d81026273dbd0f6f1ecf43c2cbd4a271bf93d83bcf3dbe89efc397389ee84e76f4fe6e05e95ce2724893bf0d1414e2e1e3de5c0a30f5244eb61737eed8912fdec7b978a2889ff58e53285a4e043ff3fd8242fa237cb7d83c5393c180c0a30b65d6e5d1789e284e60afd8f188c7b970bc14f7fe3235f93c52abdaed258fc90c19be97f4fb88604337d6214d9df93823144f0933460c939c6bf7b7d86b4fed411cb822cafa2f1fd68bfa30ecbf71ad865d99976665292c433149c1798f386a1b2704a4f9cdc3b0bc01cec9dce1982849fc3f91e4609d21fdfb7f5e69235f9115ef79bc6b73c0bc340a9df380769270073edf829ed7f9469ca017edfd7814cf3edff18bbca456db887c67f9c76e31efd684890d178df24e07ea0a89cebe5d96c1b5f5081e4e686debffe0d8c6e75a0db3c6df397f65609102afa2de9551d9956cb8b6ffaa8fa5be7ade304f097de30199c45a710ee664df2d123605e0ae6099311e7f94aae2781ebf9100afede3f8f71472c78c720c2f60d18de5bf1c51bc7f71b17307ff61fefcb3e7f85fe9c456cf6de7f8a14eb407c611795857ee3317228c5d227b6fb39e2daa87f72169fc5ff6c8a31edbd96c87f65719c78f0fee373621316d5404dd6f1172391bc5e113fc51ec1d90fee362f4df2cffb22afcb3be32b2cf94efaffa322ca0bd67e649edc61fefc863f9cd9eed23795da494545d6f20f6cffb8deeec7be97fc8662977c38d2e9c97dd82f3382fbadf168ed) (br 96 (br 97 (k 8 15 0x38c4a451844dc5febc5febc34d63206030d38dce28bf8fbd87fd6e3860ffb44f71b51f6fe8d69c66a2fe531cf4d4dfca3145e313d24b3947ac5bbbae31d9ef5c66a431349b38dac1e5194626be931d19fbbe3d31e331332a49958b77c7874da457acb9e316b2f0e6b4b70d08f4222831aafe8f1e00e4212a8fd264fd4b9cc3c518dcbfa4142c1ab31db7d47301e6ef1329aaf81d28db17c6fa45fd3d18628c75dfaeb0ceb178cfd21a52191890c43cdf7e1fbc0ed786874fd5a1d038cdfd17f6da5ea66995ef3cf743db887fd756ba097cdf0d86018688f0c81fad2bc4d6bf1436e395ef4fe6d097bde878c5a9bdd) (k 10 15 0xe32fc3c0f3edfc718100afd4c02ff3bd8b525c9e0257555b7ec77a993d8a5fe406df73c0fef14c1f2ebc017f8c7beb1009a837d53cea07c901e13497f98911ecea06587d0275f6375f6e08d2492644607bc3c1f7bf7c778122d49cdc4f3acb0d0cb9a1cd4fcf1954a99acf8aaf03cdfbc1b9146df54b2c7557a29175b6a515e1e6fdebe1bb3c9c00f54f0ea3604892ebcf706d7cdf6d259d21937afbf2dbd9025184a1e45bfc3094643c313abf013877502a1c35181370d6bf1401337ff1db59f0cd04be291ad7e2a331c96f4d35ee1e39f298cd829702beadf45ef026e44bf0ecb18e956fde2f98e02f70e29dec0fff1b62adc3b2c02daf7ff47c626c03bac30e097fab7d37147abf1cfe9a69a01f54dfff1cbf917ff9e5f87d66f568659d40d7a7b19abef5f46c2ff5ff80f7a0addb31f7c0f79b897ee638194606dfbc19c7228cbd4d9daf721ad8abc3a36b1590657b68e99ed868136ef61c1d4ef677dbb100fbebc62af3a8f89d7c7b0184dbb15786ab9de016a0e6dab593994ebacc79ee1c660c9e2d07f45605a84c0376c82707a9afbc0d3b15f7e77eb7b5b9e43808870100427c1e57fa3101a4d02e213db456c78083052a54877b9be1b6eaf327618d7a4ef3e89edcda2fc151ef10e28f6b191a72afc1418684f089e99c57eb815c427df99e0e78640616a7990d19c676b712fc149e678276297e3d8671eff3c960bacd600c3fd1171c0418157e64e8645acd98e53b73d7038af61d7bcb6ddec263e8c2f6a7018a7327769b432041962da0209538054af041f13c4f02fb6e27948ebb3433efedaa302fee2798fa70909f7e5d7bfb15bae139ee03dd33ce627f3e0f9c83e4f0bfbbaf2f2bf1e0edd0e7debbee7784f740e3e8ee9321f5c97e4e5f8c7bf660eb9baedef8705f1f13fc88653bf14dadd2e9a6af8a68bee75672c5f753e4cccad824b03f7d7e0709dd6e9b57efa192ae61eab5b9def026e7f)) (k 8 11 0x35095f0aed77f4a19096a8d7d57fd97497d724011b18b511445a809de1f249cdc194f5d0953cdc678f4dee8339f264a24234a013d372703c44258eda007454a6f966ebf643a2ce7ae97c486232d488039a3bc03eef5b6c8137439affbb9fd9b9fc35114e83ba5fc3245bad4898e5703e5a23d7f5c53da482871cafaefe8ce736f7d94a0781f646d0f926e2f))))) (br 124 (br 94 (br 137 (k 9 14 0x9ccaa944dd5ee0784c247fdca1834c56c26ebc727c8faa8b3274aa351d2ae78b64e64f934be7a9f39e179df26c489427e7ecc736879e6f9027cfb928c2bdc6e81baf1fd9c3f8d5553ce8670ad7caf1fc49ac58356795dcabbcb6a7f98531d71fcc8cf2bb883fe8372cab549d8c76fcdd87f09fd5c63f9d04fc6313f3dfae909c67851ef95967f2edee7e04c75fdfadd31c7ac71598fa76b223afb21cc8bf77f314099ed3c6f8b19ea6c46726fdfc835322ca64d92f3cd8219bc7158bb04fab3de6a6c78ce73cfd8cf53975e17cece4d269a29949db507fe425fd54c065853e71261cbe293b24dcf99fd983cd4c047d987f0ffa69c6533d290fdd81ee73f5b47b2de0ee453011cbd9231aa2ee84bc9f8669b1f955d4abe774c4c3bb8fc66969b1d59957e779783fb6f) (br 125 (k 8 13 0xd62cf49e37ee8445c1f3a279c2f43f37e5c5d51144f3a6fb7f51e7c20f97074df752cfee7b6678dea629ed31c9791a9a782f638e79c39dfe11e6e4fef4384cfaf92c7ce172043fb7c390fdd26c3feb6f01397b7e88b660f99dac0f8265b53170fe037becc2ede2c10fe64d14d9c09ef8b8785373b4f33854d8e9f0c5e54d8e1cfa98ffc38175315dc44cd453d2a7e117c87c439ff498e6a7a7feb8f42e67ac298b6380a336b1c0471011c4da6835c43791268b804e768cf023fb353972479b97382e0f09231b17628df170f10d9b7d3fa9a42684ddf1714cd2f397467e1ccb3add10c9a4667e67f1a78a69fa83d5f8a662431f14cd7d575fcfb) (br 128 (k 9 17 0x3d6f19cf734710b99c7a6715914ce3e3ee4b16da8bc4634fe8edb5d4416f4f0f7326176c7a7ae065e67b9c7f1eb570a9b31bc6fcd1e8d768bc3a6ff72a86cd53c326ff2b14d89c64b032f0765bd6619fdcd6328c1788d3e28469e390557fa954be417bb7979190339e92c4bc9ac56f54c7f99e7aa72f1ea5fdb66626fc4aa1b0cc44ce7da9ff7a1eb789e74f5d2f67fa19bfc6a9e06dff8a6f7b790b3ee70b37f9ecb0e87c45b178ff1ea9b327ed3fe2993cd9cfb53fef4b237c312f6acff41b7fc32d4f6f20bc9b27817e167be19812199b196009d79965e8a72769bcd81e23027acd1b6abfe19e1cbf71a9e8d768bc4b0214dab1493d1aed663538c6d3d7376b80b99f0bfc1f19adacbd384d53c4b7a6b243573e4bab16ce7fe04ff9547da48c1b7fd54663f692395dff4927fc0de47fc0ef8ab43032ed706dff13ea954d4d6e37a5535ca836ffaafe9070d53c6a04668af6f21aa79ade9d89eaf1a81df1ee2ed72edf137c02928c4bc953cdf0314f734ad8cb5b30f4ec2303bcff5bedefc74d1ce13fe0f9ec47f0df0ccc64cf1864b525865886f7ae33d72e4bd0ce33246ac4554b1d37fb99bfc9e1925b37bc2065e8bb58616212c57ee1789b3a47243c9a1efff05e4fedad8c44dbdddb0faa0ef1337d5e7fd189e764cc8ff87809ff388d49a2e5569a17bdc9f16485392f72d853871beda61299ec9996744da16ca52446d35ee4d876cc7da872608ed88e408e43c6c0bb4d5f05d3622c905e1fb85330476c4f933c9395fb83ac4045dad9cbc7) (k 10 16 0x29e7fb0a673fedac60b421dcbdde16f0badbe1f908af784cf6d3df7c61bfa9ecf7c6765d79ef9ad0e599a7b36dc72e6bf90e5bfa8bcd92dc625dd6f0efe46fa5e9a25b7caefe605e5858763996dfd544f6e702f5f2dea98c773de4e7df1d8f6027b5f2d821ac044af53cdd78cd7f2a28c37de4160f654160feaf43f27964d081f2ee5bfcc05fb5f2d9ec1f546f734768eb44868a147d890b467e3ddd965ed19790f407acb675e04d912e1f5577f2ce36511ecfe7bf1a8c51253c5ba22e14a487c33e5f3a94fe9265b78be379f8df749bf901ede24849bee9362fe625b79765da4b7b880f6ff3144597910a5c52ed252dbfe5e8c7bd98faa7b9226dd10dbc3d8b970beefcc1be5ea9747e4dddfced0c6ec5da9fc8f709920b533367f24a7977459c677b0fcce37a6c9e28a6cce385b6b73f17541fc7b8714b7fe87f18b6b7f9c32def924ba0b49eb44bb26cbca5b38a22c26efc8dadf8651164b927f0b6c433eefb122f3d44ea22c31273febbd61f1894be2f8656ffa9b00e55addb7f6196e9625c7fcf63c4eea765575db75bd9b5083b7c5d1f593b1cf676964b356590fee76f9893bb2d83b5b43291fa3b3f921a5f241f2a05f18c68909e7be2adb63f9d8fb50b65dc865207e9e3065e2cf4254fc7b200f2e142cdd3d4756091feb91b03cda3841f7742de6fbdc25edf7c6dd1160edaa79f8d41ee1f908aa71607bfcf49edbc7543d66079e8c6ed0ca46f71d50ce86940fba57c98f926fd09219c726ccaf71a6dccb0b6862c3fa234e2fe4b083e73747ede06727c2f405b78c73e7a1bafff9d)))) (br 98 (br 157 (k 9 15 0x1b1c6fad083fbc453791039618eec3e3bdcf8f4d6ac0ffb0a5daced970360a3e25b6b784d91adddd00a3fec1b65dc67fbd6c1b343df647eb5920336b5bb870282ce83b79ca8bb6a0bfa384e829aef8ef65612738bda07b841d53f019c110aace7c41e587daa680dcf96444bb32b69a66160eade8164d046490739f55b50756dec244bad8b1a94d9ed3bcf72e337b5f0a7f052944a256a253fcb86ddd4b967a86adb7de707ed40d24e725aac63301bd0d9e6e770851f01f17ce6a07ed719aedb7c3ffa92ecbb7a03c6317577ca9450df2c6c39f5aefe9c3bf5598962defb31937fd851ccb63996c1b59ee6d1e16f4e328c6f092ad6c5466bb078ca6cdf3eac9bd764b5bba742eeeaab6c5b3bea8b3daa9f65d6768b62cd132d9759ef8b714e1bb061a07f113145c7797eb7d736d4113149f42324f43641c355b2beec1b66e7c6556c4236ccd76930fff27) (br 101 (k 8 13 0x71be8fbeeef8a0781f640fb507b1115b7bc3b1b067e5ca0e736db53bc3c39b6c77a4aa879c59c605ff13cd421f1d8d80f3c36efc148a0f9fd829e717f42116df09f81e07d903d88105bdafcc1e6a03e3f625da83be725d8fccf335ef9ef146ae7bb73491602cc77decb5c52f79c3db5df433bb0d6cdebdb7b6f86a413ceb68c6d473284abb5f9c1e2c0be707d906d98f9c59fa33df6d6a0f62359996c18763319b7f13038da333136f36ad8a8da0694b714738b2c85b78d448c271dff60a557ce71be86752dbe10d) (br 87 (k 8 14 0x599e16db0889efc3ffb3f40cefda7e0db638e36de8ba1bec2530845ef0833e1a178da613da992fa5d0ac5791136225d1187ea130271fdedd120b18a99eb792f37eb1a70cfdc25ac56eb8226265f8eb8afdc8a45548ac4c38a67adf241fdf81a03baa28307fee12e2035f987d88aa0f2417be803b55f93974e991f017a4af2b1e883eb174e7cac5f9f44f8989a797fa7f72a4271b2083afd2091552dbee00eef2ffdde9071cc0dfd1d716f1523f139fa7fbf07d7e62dad4c871bf249d07fbf385a99f2fcd4a4270bdf58c549376105f74df05f7417a6dcc6fb50f1558addf7e7f0f763dcb041ccc0c5bd8d98ef6778187e362f6d9) (k 10 16 0xe61f2fc9f717c485f50b855226c5f6794d03ffe9db09b4363a6ae7764518f19ef3f80f1cce88bd03da93ad83e07f79ee2fd7c5de95fb7dcfbcfe129aeb99c78d87f42edd767115f1a8f16d8f4d51ebf5b116ed247a1bb2e64e2ecfd94d58536672cb98bcbb09bbb19272effe2ef8cd7dea45f17c3a3e641f22bc1fd8d0f7d91796d8a7e819d927e16c1b67111c6d436421d0ea6cbb3ffd20e198b450d888363f914367e76f20ffd9dee57ee33098ef3f03cfa4eb63eb86ec18bf120e9f99cc99ac8ce31bbcfeec3f97e6a4eb7be1a9f992ab27f7fc3fb185fb4c30e6f8f41b688a3e64192200b847f587f70adb3386ecda0d8107d9019e8f41ee10a0ee9236b07ed1acfee16b245daf9fa3b6d671dfb4671d05ca88420fed84ef3bc7414d7ddcc239244f63be1e483764fc0a0d82908361fc29d8593b55bd050fc6c18f73fed5b710180f11e16781fde3841d5bd249248381f20e42fd0647d77bed4020f1b1eda9ee4a236ff79ff69865c323d716f5915fc908d900bc26130e5b923b6f4b61364e83a3213677c6a5fe39be57f51d6d84bc09e8f425443a6e820197549fc45cf79baa9825af85981a2fdee797e36032bc4f7fc6316a35e1bb0dbdbb22586bb6cc54b3ea0356c5bebbe36acb7964cc49be64961232b60299891a4344eb6fc4298b5f96c62098cfb9c225b9b0df24b7d628cc0b8a0f92048cbdb27435178bf357370938cc6abf27a91ecdb4b25e975cc7ad9ed7e1485f2de0e6fafc7b2c4a9ee5c36edc40696107b636a5891509d53d4210d9ee5b09963d928ac1318215ad8316c1309db14bc85b7a0c3fcb0ffb4e8e1271242dade47b7d708302f6bb431709f8db318685f2eec0356c67bb064b136f5b4e92c52af0b13dfef9843a0ffbe1d0689e290e7ada27ed914cad9b5be038a03c2deb69db25785817b4f5bce10f7d75f9fe2c902ca6d52c32009eb4aa4beb257d73aa99a5be1f9709ea4fe36cd52cdf29aa445ef0b31c6fa0be582da8d786ec83dd)))) (br 96 (br 126 (k 8 14 0xe3aa305a137fbd5f752e1d1ae3fb80d9d7f87618a82d54df336a435509ecdbf76fc3d1fd45be6106d574e0de38d4369e0c961b188369f6e745d6601d7418e8ef1fd50360e5c0a7c6cc4ac3ba092c37bf74341bfc7755599ee66745456eb84bb274e36a351df7155996436745419f18ccfed4971eb4e3d6d09f18fe0c3f36f19d3130f554360c3db21b3a31496addf1e5fbfe108f4e85386bb7f2ce30536776bc3a06db2e36799e7c109c7f07d8fea4218f06f11ee9b513375dd6eb5036f49d3fab2f) (k 10 16 0x33301cb09e27d85741998d9be77a79a5768850fe55bf145d44dbfba2ae90fe4f25d1ba0cff98fc4ce13d2697eaaff81da40171134268acc7a2600e04277488f30a19b6a01336d3cb02d121d3d5e0c01bae3e3f0f784d65e63cba065911714c43e90af32fcbf5301b372c79df807756aabc63bc29ded5553d5e1765dfaa9752eef25b49fc2d11e6be71b8981c38d2c56f121abf507d2c5c3b4b49578a8023ee34b8a459fb80987556abf0cbd85014ea36ff0b9543fa9d248b44976b0bf5d2cc6fd5756549738eae9063363f12ab410ddf2a8a87236973ffa83fb317f31f89ff8a1db6998b87fc39be8b2e0084c73e62fa40dbbe1c0f016d6f80598b8b77d057fcef05331b7ff51ff0dbfc214b1d817689fbe662e5bd515228c0fc96445d572a7fd56c213f980ac3f195e57b8d95bae25e03c6799ff4e1fc3f8e647f7e547376882b9ddc2560712e074792f26238704e8f438db4bdd70707607152200706dbde9636c2e86973b3ff70e344da7232b89e4671b1e8989e2ecc46232c85eb7e562b91e9dbb88cce5eeb8cc973fd187e4ba31b427c662608ac84c1b59c7496ee578cc1661172ce38cf8e5f8f368b71fe590f6f0471433feefb73fe4e426d0dcb81e55d2b03fd138bee25c56d6774097e9611ca95ce097454d65455991a506cc1c11707bcab5bffc2606db671f04e37071f81c1b1b5bee56fff8a11908189fb4da2f38cffe70fd45bd54b114c5bb856020b6d0133de3ae158c809551afc3546bfea1a8d96e6b54fd3c87156c27e3ce1d54dfbbde7786e5e89e69736bfcf34b86592ccb35ba709de2eaf18089be8fb6e3659975e1a0fcc80b50adfbc0b77d1279c217c67f54ef0bcea1ccc80b1fdf6e0cb839ccff0b9fc8402e37d43048bfe39b8f7b9077e61101d17bcfe1fc3f1aa69f7bcffa95a2f5157bf412293d5e684ebf1ba8fee76e32b790261217df06dff55da1a84c2e0cfe1c36c5e31b708845b79b39b167a88f6c2136c52b766c43f525912594845b6e0e77983a0855c8d0f1813ef0dba0daa815544acaa1b1fe0d8b15df69541839dbe6aa0963ce7de1b2101e176524ee5f49d)) (k 8 14 0x1bf0d247384d99b4d21f0abff301bd80db6c8bb4adc179b31b13ce16613fdb68d08abab31b5f8662aea037fabb0f7c28e3ba5d33037f954589e286832309fe6847fdb0fe223f8b0e35971a8b9c62514a83d8f873faa357987ee3aa1a015c998d8157e050ffb5902c91cfad9f9f54634be92486de111702afd9f99c65b910c122af925786a05ef8df4223fff0d53c72de7083c88e4220ba2837de3abee3a8b718073890f0cfe0fcd6d0b3e10fa0f8ea9e67980ccc34662ade37d9d78f3da278313cdecfa8d87bbfe0c1782e5c4fe7c60131353c181a01dff8721c18ffc3feef9f86080e7df33fb5bb)))) (br 126 (br 98 (br 96 (k 7 11 0xcb14b784059716a2e53f83b2eaa69cb646ab245235927041cf353f8d344e1aa2f9af052e7e19f17843b704420b973f80d3b67cfcbc0d119388a427f1f80db42c8a7f1ff8a464e555d2e830d0e10794fc5611938fe6840c3459aaca7edddd72bc0ea9ceb9f8215a4fc21f80f3c3ae7e0d3b640a0fc5795aca274a2d4ff8f) (br 128 (k 8 13 0x2cf9cdbf8999ff94d3438ff6392353fce37fce7d66b6a4e292b1ebe983fdeb1eb920ff3cc7e9e534efcfe2993c38e527e9b5b68be2893358b74d7c3a17730a487cfcfe0c79525ad4b12486795271cc731cf24d444b7aca7e74ca69aa47fc7b6c81d3f8315fd30e9fcb7a4b359a674842fe98ff3ca9ffe51cfaefe2793633936ebb1e1fd9e2f9d7962b34d26e5e69a4d99c7af) (br 100 (k 9 13 0x7f5a7606f2afebf2705a76970b4efbe264df38b782f2861f9ca0eb081afce728385dec26432d7faab7f6318ef7c63f859c77b1b1fc5e688b74bfb685cbcb4f164c7a272f36103fe72671dd13c0ff7ee2bc8b73326d0343f792a0af2e618c34f7ce655fc7e4cf77688f6bf1b71819e7342f6c62efe9b1eb2afdb457e57117f538c7245d8af5c24d066fe57e5bc86fe71fdc2cf5e9867c20fc26df162e8fc571425e2e662cc413f1afe2a6c271cfe7d8f15a5e5e4f4621724ba21e163d6668829781a17727c7827df7b1ccfe1c13afb346fe82aac78937cdbfaaa622d8e8851d68c46bf35dfe297ec41b70ebbce2e8ffcccd43b9cb9e61fb9b18a37f271665a88a4e68594933190e6350863a0edbe718c63ca14ec745a84fc62cdf14f7f136d6cc872aa1db67d31831cf9ff9784bf0a1e7cb5fff) (k 10 17 0x228682d7ec87463778b1786a2f1ac9e299a29853e98bc251b21a19d91af2d788f01fd2ebca6956cde0c515f2decd53607c5abdc3474c69e734f79a628d51846d4fe31e63e105f6b853e1209648bc3a4339aff868fd6343863fd18d0fa9b240fd126d64e815bae19f2d630cd9c45e1f84e14b85adac6961a57b86e9c3ffc7e9c984e183d410ac46594db8e782f0ce2b30722b8f0b57fc179c236b3a37413a367d2117849ca27f18fd2cd17eb24dac933071f387fe35e55fdd1363aface19322dd7111a4ce1d670dd667093646ba708fbfecfa6be2455a4cfe2af58bc5973386e9c3adeb868afba69e4c0bc9d41157c20bddb162f97fed97fa835fac4f0bc625febea0bd767d31ad4e06db65fd8d46b73ef1783617d78a62c2d75669c9993f8a7c234af8af0bf4bdb9d9a201ac1da74447bdd5040dcc178bfd1d3930cdb493bfe98d4fe270cb68bf58b24e178d57f0de9b3a3f3167d776cbf465fb294e6984f7e33fd73489b1728b11aced1be4d8b174caf4c27d315a89b317084dbd0bb274495ee102b287447faf3208dbe6ebb1e2b1fc5561d6552ac7857a616a2f0dd3f4abb08d4a79c356088fbd572ec6083856c7e995e26d1786e9decf97386acbc7ae17aefd19d7de6de14efeca04f7f65162f1fcbfb2d78aae7bfa333ac1fecb841fe4cf723fcf9d7439de63d2a2c1fc5e6847acb2468a0cfa1dcf4a97c588b648f6e91a629ce974645e12592deb6d9cf10fc3ff063fe170e6f86a1796ac18f28b35935307794c7653d32b1ad4ef26969b3dfc1fc5838a05abce8affd1de514e01b79162f32d791dfc579774bfe0abf8b0fe74d77cc8f631162f061556abfa3da0b1de2f2994ef4b7a76cd13f)))) (br 96 (br 57 (br 165 (k 8 17 0x17f7850d8704fcfa97ef1dae8dbe655666d59061a06d9c576b662a07feffd0a87f3b0fefab73c51152c868178a909b436e674ca6d6596591b05813f616dc11a90fbde2f709e63ead1472bf10a45becfbc1109fda8afa90e90fab9ff8af651b0fe43cad4ba5a14a2743f2bdb6e323a61df44fc17909c251b3743faa384fc0a2f1fc1bb32e06cd6dc1b55973f4be1276ffe9e9) (br 183 (k 8 13 0x311946c17d8c55ef40a3a22ff3d9fe7a3fda6a717ff6d32bffee20d8c4899f7f57288f4ff062c62597a7f9dd3857351c4cc5fae2feae8c6a3d3fc582fe0e1e8b715ff7c1bf7247fbd9eb28cc62cebf8cfa6a71ebdb4cafffb88ca363122bfab97f161ffc69625fb835a4fc3fef9d1bf2416ff6a610a2a71615dcfe52cabde817d954d43f857f8d5884c0823b4441ee944ce10723a639f37dee497faf711a82bfcb394961b32bd851bf25ac3c7) (br 174 (k 9 15 0x2ba29e27338ea4789f83fb5111d16bcc44f31ab38072d22e0eae1fd14277fe8aa4272ba29534e305f94d72eaae0ecc39116095fa109ff479a5e53fe541a896b66097eef8afff91788cd18a80a6ab4135e3741b55665d304db15f8c7e474cf63f4b3d8fd2fbe24b237b75c1b050fce8aa2da6ff87e76c4fcf81bd37fc0a2cf63f4b11bda5bae237b4b3d8fd2d1be3f379e0d8287e745516d37fc3f3b627e7eeee028b06f4dff118fd2c463f4b75c463f4b118fd2dd7ef8e7836230b0a1f9d0145b4dff0fced89f9f8f3606d55b6330346964b3f309bef64601dbbff2e480c3f9b7bef63303461fe58ff1fdccf32d501b82d316b6f1977bda8d3e3182967f019f850fd504976451b26587b4e8682f590960e2bf10be7f0bc841fcaf59ca44653f850dcb914118a4ba366e8e13faa2bc6c3f8528b52cabc8e9e9) (k 9 16 0x967e05353f83a7e05353fbddc672be19e63b440a6647421f8d4fe0e9f814d4fef772bc96446a7f089f99f2bc446a7f3fe96aa7f9f77712c8abc7f089f87e3f86a7f0e9fbddfcf8447f0e9f86a7f1119c44fcfbb9ed2c8c3a227e7b4b23089fa4abddf3c2333672be19e63b440a6647431e6c2bb692da4e90c58aeda0daa8b0fd2cef9f074fcbfa34b2ffef3c3a05335a1133d32a80ce868ba47440f4f1e4ac0611d322bfed3712feae5943da5143031638a892c7fe7c979e2b99f19d8f3617f576d28818b25b7cef9f15cb3b4062ccf9eb874fc168d2cbffbcfbbbe9c656d34062cda14a28acc663a9b076195ecace35a26535220ec30fd9c0cbf9ad1076195ece35a3a102afe033ba7f3e0ff2abc6b4444aabf8288e9caabf828ce05a3a1f3e555fc1447be25780f288dee88895e1fe511bdd1113eee338ce6744474292a3d7d2113f4b7b19c0d193e39f92b2aafe6a055fc06774e6d2a8b0fed4576d2a8bd39557f35f9b36954587f6a5fc44ef6bf3692a5fc44ef6a6d2a8b0fed4fbb9a7a727c4cf9955e3505a2692205554b11d3954152fcf95e3f8d6888fcd95eca0333a2221fd5eca237aef744d244fbba4a95eca7980f4d1110fecaaf3cda689a489f770fe3f11d393e39f777098672be1888d4df174433f5c3fcb1e94f7cbfa37be5637d9c3b0ca959a27ae44262b9ef6814592cee9f421f8d474541a1fe98240c1b59a3a7cfc936996a9b5255eca361eb2b6f1b7c7e708ff2ce9dee31fe927f6a2370abefe12c7fee3157691221ed3dda68b2b69a57b32261)))) (br 165 (br 39 (k 8 16 0x591a8bc35676f9f9fad205972c8d43417e9efa225d741871063b44e16719c0c76192c0bedc20bda99f2a48c460c46ce04c8caf0caa35861a3ce1a5ce154dd152ae919e99040b1da25506385c4ff671eda828af7f0d1e229899890ed11648d69c2b3a59c0abf87a1e321988ab6e2c161d87a635178b7aa966bc39455807655ad43dd34e5ec29fc3a54dfcbad31baf) (br 48 (br 63 (k 7 12 0x1cabfa1dba111346a0b9ffc11cd524297572a5981bb721b546b47e8f16556ab8b518ffaed11a938eb3d31a62469dda2169d861a34ebc5f8a59464557964ed10852e45ba38b2ae11dd3121fd648e9) (k 10 22 0x7619b4f5ec7f1fef794182f1f9c3946a7f06ebd9caf17d7ed314678644979b0457d56717e22bb4d982706f2263f3a2ad9c17f9843174d11747f22e5063848f8c0a7f3872836bfd7b38715aba06579d8615ca9a7e269b32c9d2acab174d105eb247a83b0c3a732d06b4b2814fe0c572305595bf47e70e5029fc1b5febd9c663a152ee9834b2ab45d34438afaa4575ad2451e2fe71d32b9c27406862c161f9d06f4dffea2cb84e81554595437a64357fff8c1d867b1fcf794182f05f955e3f8fd9c979b3cccefc407a4da8accb27688ce5fd5cf488f63f9eed3941871063b0c597091f1836bfd78fecace052c8d964ed105eb247a8caab8f33fb316a31747f06a21a1f8888c1a8e920e7857234d97f0d8b0368c7f6643230a0ab4c5a2d26bc45a789a79557144fecc1b464339adda61a10e92080db77fda4ff86f4d1f8fdf11be692357b301b64ed10f106b89cc7446558ba418715aba06069d8669b49a6da6a8c178072d4dab95e69a366ce21ac93469a785eae66441569974b44bba5a4d788b4f134f2aae34cfecc69fe992aef1092ffc4fab519450c163ae6656dc77add4c36d5a61a553f8cb82f21d2410f360582f3ad37fcbfb5037a6ff836aa2c179d2fe7d6a411c274aa2dff2fe7d6a69bfe709d2a86c597f6bd7bcdb77074f166cd31c5e245d24d1ded519a46ba6cca286671a9157059c275a6218b70b57ffdc962d16935e22d654f1570fecc1b3bdaa334cdad434aa21d2410d55c7fd6b981a74670311d25133e983b0c45ca0cca3fb3874d6887f0bc8f736511fd5e1ae9a664795a3cc238564eb4dff21b51955733231e2ca8a844cf4cd336b50d01b950fefaf3d241164eb4dff164eb4dffbbb8ae593a5516ddc3a55d37fc7af31e2e6273eb515db474d466caecac8af7a69ff32b69abeef0bc6a3a9b1a8b33bbb8ae3a55165fdab775bcd83b6e035839525a42d4a9ff9e65ae6233cc1b4749474fb9b2dc3f91b52a7fe39e90ee9f2b47f1fcd853e99a6ffab9c274860dd11623708fed41b06c1459c2b27473ff3847f6a7fc216ba78e3e79968f35f4bbbc760bee8cc4aee3fb2b0739830d1759c54ab1d9f56e78e1aa6785b72a48677dd1785bc1109fc2d3fe16a2dff87f591af0e90cd89b74b435a2cc65971f8fece6789c8e999f)) (br 51 (k 7 15 0x1e63cd7d2eef1d82fbb9eb71fb53ff1de7f1ccfda83f7dd9ccf3cab6e1fc7ed454f31e2b735ba1a0b0bc7f578d784ef1fbf52e8d69fa4b9c3fb743f7ead1a8fe474c1fa334ebca2f33f846c83fbf9af0e9) (br 60 (k 8 16 0x14fe33a1e51facf5e1d69835a688880a7f6506d7faf0ed111014fe5faff5e557bca1da2231e6c5faff5e557bcaa2223e22ff5e3f88ebbeb10f2814fe33d79e6d306b4d111a2665029fc3abfd788bddc5145d20d1a59d19fc4f13fd5c17b30e968b4cf4c0bcbbb257480c37b9be31ff5bad06b49ff0de9874b41a1dd305ed3d25bbfe1dd3084fa7379e97bb8b41a51d31f4e6f3d3dcdf1f7c49711ad0697749ff35d31f0e88d6834062277d1d233837474c77ad0680d444748ce0dd1d37bb8d37bcaf4d85e0351166969b3ee6cff87f0bf4b4cda3a177770e9545b770cd68d4343ba617f2af339e97bb8460d4d85e5535160bda6cfb9be3f9b) (k 10 17 0x7072b9cc741a0fdabfeb4223fe9817f78ffa47075412b9cc571f91ad0682fd3019df44474bddc3ab7035a9557748d437a69e3c446b478e997434d3d21d118fd6835a4af1106e8e9d130e8896835a42770e98acbaf32e99ad06b495e220dd1d37bb9ff2d06b481437a7a7c71cc746affad0695577492e13b87f47e3fe9b771cc7410ab91ad1184ecf4c5a1a10b4c8b774f185fce171d306d6effab9c274ef1fc581b5fcd2e3a60daddff57384e9e61b7fd545879b6ee3feb41ad27fc37a78fdf101bd37fce13a0daa8b2a9f57f6a398e9ff5a0d2ee909dc2693ba61e6dbb82c3f3a1fdded4afff875c227d33082b9d735b8213f91b52a4e7fe10aee90b683875cc4fa7c7f360cc8d6834bba41bd33ccb41a79e93fe1bd3e44c693aff9ff0de9b7710ebc67ca3f8143744d24443ca43af1fc961ba2692221e521d78fe4b0dd13491ee6c4b553f1fc66444b2d3f1fc179991ee6c4b553f1fc1799918f362fc89e788c178fecc46b42267a61741e7adda61a5d55d3c7df107f66460bbdd7883f6555cccfd46b4467884e5da2cf4cba5af30d05e0bc84efbaaa97d21e6c693a57ffc3fbbda9c2a3a60fecc8c6555ccc8d684ee1d31ded4340bc7f7d0ffe7a4c2233cd988d6844cf4c6d6a1a1fd9579e9e3f9b2083a357fd6834aba46a3fe98746affad0687fd2351ff4c435116693a0bc7f6a2d11d3208741a332bad08e919c45474c571d01a18b3bdabddc3a2bad0687fd233888d68e9d13a561e6dbb846b478e9834d3d23feb41ad2d3d387446b41ad27fc216ba6ddc0d8b26c14cc0d8b26c14ceeee0b0526ccf5dcba5a0d6908e9f7365d2d06b48b74e8986646b41a5dd2d3d39746646b41a3fd9748b74dbb9040d82cb95f750c3fe53fe1fdae9875ff21b2b50fc45474c3aff90d95a9ff35d37bb9ff32b51d3fe6ba744dbbd2bc71f))))) (br 48 (k 10 19 0x11570fe0fd4b323088189a54b31a88abad118ca8cd7ab48ab9fa5da257b39c6459e98df2dda66acc4d9d1224ef8ec33ccf6dfbb44357784ac319a7eefaa2cf7dd161b797061a1995f8d955e2bef8caafd334d5d159c3fecf4d543a73669f2b05eb3745566df4744150feb2be5d6574c88b344ab148c1e91be3b0c331b24a18d2e2df1614df3b4451f6654beffbd1eb3e48a29b3847f7a1d0bdf30974df51860d73fe5c715458e88daa783152c56401ded7869fefae03c333c4e54be83ed3eb8bf7f14885de09a7fa1cfeaeafc30f4886ebc39ade167f715cbaca8a88c46cf4c0aaab70b699a8e8688b742a47a4572e8a88c46cf4c6a3a1a1342a46bba74225b4fae316535c168dec4633d33f59515028e8682a47a78c11d31d7fc2fbe22b919774c657f57454bf9a8e868a3742a47a7cf8ae465d153d91e98d474345145ba47a743aee5497f5fbd9ed4fa65fd5c7abf9d0285da2a67b7f1637ea47a7f70b5927b2bde9fe3fd4e3fcf41b4bf6e22a5c7fe051129ca26771d31a636bf81bd322ae43199c689ecf4ff062c539c6df7f8227f597a774e07689c622a241ee944f5c88f5c8b3633a8907d308ba57c67520d05b848405163b2e3d7a23367d37106cd415fe0b57ace5175de14d31b0af6ecf96496509b26b16b0f1c70ffc3fb8564e9a8d555ff162b8cce9a9450c7f8317d438e997f160b7091b516434e92e54908b74d5c8226cf4ff29cf6e2ff8e3a65fd5cd31f9d352a9a8b074e2ef0bd958ae533fdec577ba697f1d4d86ad312b6f88ba7a46a8d9954d45f50eb7c6a3a2d78b363db7de24d0fe26f4d983f4be0a5ca92116e9ab8ae166a8c820e9be26b885e1def65635299fef62bbdd34bf9a8ea6c2d5bf0aa5a6ccf35535168ff9b07688d4a276186b6e8a5a1b67059ccb3a4f616e2069d06655f912a9ff6989a69b3712b9c2d4d35de4d999d1a8bea1d0e8dfba5af166cdf3c5a49a1fc6daff4d996444d436ae0d9aa3208ffb4c4d3859b895ce16a69aef26ccce8d45a3c4a9841b37d7e3f3a1c8d8476f545954bf7b1bd31882f163fd1b85aa7b77) (k 9 16 0x2a8b1d69bfe0d8282a3f3baee2a8b06f4dff0547e75bb8df1d866f8fd9c3f90f7d94181437441d38bce18e2ce0fe1b28334e8d898fd79c3218fedf65066fb381437452571c0bfbc0a6a7e353fabc7c0dfeaebcc6678ad3f55437a60daa944e869e6670fe0c3a1ba3a4aa1b34834e95e353f874fc481baf1a9f8d4fe0b05f97bf59a697196c85fde353f06ebc6a7fbbb8cbde353f1a9fd5f27e6cd34b9646a2fef2a8a6d4d21474fc433fda876b70a7f06ebdbb952ca9e2665710ff5e63c6e8a8d60dd167a60d8f1aa14aa9f5a86974cea2388317f2a7d79e9e320954361fda86fb3152d2a9a868e471d31fe9e33cc7315034cd68cfa639698ff4873151995d6b4cfd1fe9a560b7fda6799f5c2d5255eee550d9c2d4737089cd3e7c603568174ce12ab987ff3d22ab989c6bc27fc3fe9f3a5606dcc4e35e137cd5ff0ffa7cd255eefac96aa778fed45fcb05d534b4c28a6dad78c264b328d996a87f0ba72a86cd4aa1b0fed758d3de79a59fc7e1fff4d30b354952bc6a7f1fd89945946a0a7f57945946a0a7f57d899e6e13d34d1495d6f77196a86c3f85d3c79b06c14d4aa1b354952bc7f1fd89954360a6bc632d50d9af79b0287f6aaa0d87f6aab626050d9c2d5254aa1b051eb5e32a86ce16bde6f595414f33eb5029c2d7bcd84c65aa651b0fe174faee67c0ec32a72febcca9ba3299d0c55520a9c1d5ca966ca81512a978ad06c5ad74c2ed78d9a6bad434fd79846155de334f2abc3a7e247eafb4c7ece05f56b2391ba3a7422cf780babbe533f1a8e4f5ec29fc3d1bafcd)))) (br 89 (k 8 15 0x508aadc59adef84e75bb2919957fe14332aa9e6ba6fa6ccefe0b0ba16f1961910a72739019cadfd838e84287bdf53b516e1e31edaf28f4436bfdf3bf2e99824da7f32d5dd08b33320b33d63f599edfa01f42b47227ba9bbf8c7bf9acbfcbf291af334e47887c77a12eb182c16dc1ab877c45e2116fb78a9be2eb6d6e0c34031622a4a8ac352849303a6c86a200f260c58e4db0a5fcb76ada24827995e44b0832d7337c6be6579157873f) (br 119 (k 9 17 0x3eadc77ee0fe3ff9b931e61ad33f56a3c5d0d09f4ce31fadd08cc3f0fe959fa3f47ad2e99e987f1ffb991d4447e14bd9fcec29fab86dc386afb81be623d6be8bf65295fcf77d27168bba65a7999ae86e84f31f8545733cfd6e68cb2e3f8fe4c3f1edbe0cb6193622f19b647dc5617f3ee38c3d43b16bea3c71be9c63f93084ab6e06bef50f3608f3b212e974a5b611e536e05fd44687ee7996a3df7e6c1f9cf8f133a0fd4f30ab4e4c2d57334784f066f9138d37ee2546d918b4ff42ddc1f8ae3fcd0e68ccccaae8f5a2ee848fd30fe3ff732eb9ee7996a3c5d3fd08f35d2dd0836ba152dcd1e6ba1a5a1f854b735d7027bba12089fee2b0f165439cbea6a95e859a4787e4bf38a88fd30fe3ff7320a47f342733f3b3e89e5fe7ce7138fc1b49936cc270fea9d4ec188c433fa3c5e5ccea7d87c6052a095c41039fad38d449754173150741931eff5d4297b3f88cebee884fc70c67e69ff98026427d27e31a15b90406e67f741fc5430fdc6c48c38f30d1384ef3ea5d09fcc758a86625b8b5bc62d13b5a1876bac4892e2702fcc4e7605a37196e7d47ad3fe3c3f0fc187e445f7390e7f74ea088aba9be22eae0eae7546312f8c5c29e38e191b84482af6082c15d3f170e1ad3da7c4a9a4bcdf130181c3f554bef86f983fdf84f3fa310daf288a3c0cf8bcaba7e34d5f11892785f1ad63) (k 9 15 0xde10b900eba39c0e2be55dbff32e90e63cb5443f98e76fba0c937796f81ad0a2fd96bc2d716fb78d8721554c716fb1b1caa87f3cdc851e7fdb1c6c5e698eda43b9cc15d38df5e9b47dcf887e2bca5d09c8b8cba31b04427daf2bcab1d8bcb7f1e8c55f947be1232e8b0d58ef28bbf8c4cdaf02b563b177fe61fe8c730ccd1d8b0ff8a65863fd945ad071e85cc5342ca2ee8512e1a330bea2bc35d59a3bf70461caf3219fb6fe705ac8ca535eb45ff3b1cbf71e5271bcf0ed54707f476aa442226835c1fc5936fd820c66fd67edff38cc9e178e38f6fb1b088268aabdec582a1aea54cdbda7848bfd3888256c95eb679412ff7ad1873ee186fd67ba22c2f997f07f13556fc1fcd72209bac9b11bfb04f6336f718d87090b6b18440feb75d98aba7432feabac597f115f09ca39e5c63cecfe15697f3772fe718d82e399e0b63cae104d331b09b677f05f7774c7d6d0ec309f43e86af31a0e6db0e52fccfab3d9b72c53db8d181fab1632c51bc7e2ee8509cbf5a67cb84e46165fd7fe8c76593a11686337add6065791ea361be4806c1a79bfa8b0060dea2f28cc310fdfe2f2f0d5b7))))) (br 128 (br 98 (br 133 (k 8 14 0xca871df0e9755354e090fe2584f2d95fc5a6484960fcd2fe0feb5db0c8ad5c4915827171c36df45fd5ce7658a73b28c72c5cfc0bff17097fe70ff29384bdf5eafc926794ff9e06d9648c8178febea9661faa421668beffac0bcb18e2f646bca04b5a596ccbf15cd6cf29919b6392f25d66399bfe985fd426d9f8e1171f72939ce6de9ffc1b1985e4de532883e541f32d9211a6cc7b2467bd63d9961c51e69a51e89bca6569d) (k 10 15 0x170e984170f99359ac901d156999f5d2f34e5b31ab9cff1ab1ca6539ce6b6b24cc9cca0a25f9404c21edd64a87fbd01a907fbdd72e35a5699ad7f9ea72401d20fcbc5729cb71b33f8b3fac530139c0758a6aee7c02a714cb3febed1b71e0271a566015fe48be284acc38c2efa1f158f59465622be8af698451172b990b4cf5f308be71c57d076f4d47d9967d8e63877d722eb7b24fe36c7a6b24655769b69ab3a962249f8d46d0f353f698bfc9915297f0781f24fc5129efe9352a72e2789598d4dba913caadb284fd88055a1f3277c91b4c2d3739e62eccfe1abfc2e0dafc355f5a1abfc6a2eb6642d0db10782d6aff02ccbf92638974c17359af3a9dfc9ce307817d34a702188b40b5056d32920674d4e9239f4f09b52a0ce9a9f6dfc5e8c4512455f329abfe7e0513f6cd66a01313feff39cdb309f8d09b6be5e44e9d522918aea28abe33daf2bfe0839096b5270bed41af290afa517894d4d20f9ceb52eba9075c625bc908ab4b2c539d9791dd505e3fe5def2319611a5a9ced7ca924d7c5573ee0a55ba6cc6a29d8fa614e2e63e953f1b6d3289b894e1ffa63f6b2c4d87fe9a9cffb3dc58e8c5363c31e2e794d28bec7ae4817c71993f582a5a33fdc9b098a7fc5cfc27ab9ce17c712f12664fd64e39ce7d3ac4f6a2f13ccc4f1713dbc5729c579789d3bff082e2fa951debf14a91525b9cfcbacae7179dee73e9948a17bc1c66c9b0bcd7b5c6227e516b36654d8d3945e1ecbe2908fa3fe6826f2ab99454e54966c5f4db3258bfbeb9c9c7e333fc5c72289ba938271a5a6c1fe5e47157ccae717914ff6a5063bc62ed22bd2fe4e02e8c1766f8238a897f3d336ae5211ad0ba6c7ba5fa4cd7787f7de31c417c74621c865c55f0edb8b6b78f47ae25ff1c7bb629cac7f01173fcf2aa59e83d1314122e4b6f712280b4d129355ce739d2ce34b24acc4ce7b5f688c461db378e28ae464b8a4beba70950eccc9c27a2f8fa66d2a93cffe118926587fdb8e31d4469cb67c20ffd7921a72d823b6238c5735cfe1f85ed397b5e8976b8f71b71e384df7ed04ed3664f7785e4394ed9)) (br 130 (k 8 13 0x798178666bfb53f4c1ff97f01ee47d3071c81d29c20fb716e7e18d131b7627cef76b5419abdb84e21f1f9f3c73b36a365fcf720e308df0c43bf101ccc5c8655d79a05e1afed7cfa8f705fd0965cc61f02aac0bfa9268786dea8c7078d98e4f07b53b382af0c78767d4afd614fd4df876ff32bda1307ffa609f3c27285a1078d0c9b7d36b05cea6fd31bc2fb5afcc7f887662e43982d0e9ffc43f6c0baf82efacc17bfb5d21281dff1bc95f46db72ff5e8a351a81cceffe9a2feae6a45dacafdc3eb503c0768bc35c52a70adcd7e0e35656071c92afc17adf69abe839dafab770b3a782ed663b0472b0bb539585f6be99c020bc392ffd99c66d355338f1c6692042ad) (k 10 17 0x5fccdb25bacb3d679ed1646c861db1f3cf11e0f856716b020fed76391f8f0e3ad7e94356b022ffaa5c76ed72f8fec14b9538c142d904e676c7f4b44c4a5fa6c24da14aa05879a13872a9a70d7a9284c2f0c3527bfab894c7334561230ad90e9792bfe9359c27aaa342d2bf7f0e39e1ff6c98a626d36a517ffe1fe7c335b3c92cfdb65bc1fd28d478ef8255d1e2b8f83fa9c66dfe0fe5fd972a78a537f6c73a5b27febf59141fe1cc21fcd5fe43abd64c45cb262f5c632f2cebcba59ad38c43ff90daef886d5ff9796427904af0cda6b92b10d9de62b2aafeb23509d6fff872f87062621b515ef8fce1579887f0e5f8f0379e70ffc0acafc6e1316a0467ad7fc6a6d97b7c4b7e3b09d9e36ffc31b5687fefb57fe4894255f5aff8fe24ed6fe35ab14315fd643f879e0b52bfeb786ae5fcf3b26fc3dade0d55c6a947557256dcbc305839ff5bab88f1a8fec14bbe16a52b8f86a7f3f442ff06b895438b87365728b1cd65e35f5f28dab4d65f4b3f71db2d8912f31a7934f32d2fc0e7132fc0fa0b7c17e07d357c6aeee569b38d7e9e5fa889a262fd3c9b0e0f3d361d7c51874f18c70e3d6d0e2748b2e2539671c86d487ff18b86afb98e219881c25eb90cc65edb3a95ef775c78afea0472b1715e075b0987d27fd7f0b59de78e3e17dd5d70116aaa55909b5fad98bf89fdbd6711adbecd244fbfa9c14936e20553f582bb6c81ff307d9e18761b24b86ab16f1c61f3fc7f1fe0f8a54e5f87d364e00e4ecfb786639e679f5771532b360fa6ec964cd89a4bfafd682ed613e65bffebd5c69c6da224bfb85bc723fdf954ae6fd6c12a80a60ab9bd6ae9c3ffe3014cd68d0f0ffc7c0bf257f6f1829751130e3052fee013ff8f5b06f72366bd74c5d3))) (br 131 (k 8 13 0xf302eb5e67e37c5f8c33c3569a7e6de2789e06f3ce37ca57ff1f4e2bb78325e3e71c9f612bc6129c08615913dbe04af13e5e53a26b655d385364ae1cc63327cbc045c4f709eca6aeda70bd8b09e47b4ec1d8f2ab4ec202a76f6714e4569e39fa667b99ef9fb44d6c716f18f174e388e3ee1793c5e8879a7b8cf7f9038578345e939d0f41155284a7eaff707fa4961c0fbe6780e17999be6f06dffaf24fe458b82a8b3f1acbe905fcc51ff479f2aff738cd2ce35693f07e2c15ce1ccf71abd6cf94ab457b31bd5e2c06ad01cce33fca7e9991e65ac1c077fc7babf238c71a3ec28af5a73fc8bcaa065c4ce7ea63899dbc1c6898379ebc58f6a673eaf663af09d79c67f208784f9e7f3035d8d4ee7aa5139f85aa7eb) (k 10 17 0x73ed3846b089b6fbe309fac09bee3278b0fae7f967541ff9e579afed8e0ff7d5e2caf1a6e2572bf4d03c047c7dc6bf60f1229c5380efbe4deaf0deff579f2af539072ddecd716ce7c81e71fbcd1f26fbe456e7ca6e3f714432a728cbc4bb9fdff634bcfda989029fdcbef94c5ed3582f34eba675a235ea68d39914f581c0c3094fe0e07adcd71ad6b7dcfd7b31b37c0cf93e5cef2013714bac873f37c1f99184d3187f59c4f3fc1ad9acdf670cea61c2f31664277cfc36dfe36cc62f8c8a69abe134416ed8b6099f5e6a2653ea8f77337c0cfc07ac16ce3980624fc27b8b6eb5a033e546f23ad51f3b40e5f59c6a2cebe2ab4dface3fd541adfb19c09b5bcc6219f60ccfc61c7ccdab4fe02fea0e886275799f7df18f3f67f3dcb409f53fdf866b24cced7f20c13b5b09dbe4f7d21b5ad3f915d68b36a1dbfe086a8efa9543b3f1fc8a7fc821a67613fe663ad5670386aff87e1937c30ddf219999f4c395bd5ebfa34f8c2ffb336a3924e99be66ff24b88d8cc4275fd15cd47b6717be7b010b0757487f01bc6070e393d61fdc624dfa619c2634e1b78be1f1bc05cebebe63901218650f7c433ffdb3b6f19ada61cfb0d769ccede19ec2f9cfe6b368ce2cc9a7926f82d9db61b78e41672d0d5082576b863ab859f6e72ff3f5a7397c1b738f8e16d8e16d8fa5cf617cf57e4281609c86fab5a8cd8a4697d31b9fdf99fc63998cfefcebcaa79868f32d837261d5748a6435b0b8d53c1467db82ec62569f86fe7550de366a7bf313eab39b4d68810855aaa1cfb34c5fce1f51b66328a48b8fa1fe73d85d5f9bf))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000000000200080000000000000000000000000,0x5ff740000000000000000000000000) :=
 (br 120 (br 94 (br 143 (k 10 18 0x76ce37bcc5de92b9bd9da8f325dda2e92a9565ab92dbc892c76798ed88cac13af14d41cba96db3a908bb4ad8e1c69542bd5ca8d46adb679d82522ae0b95eae765847a20c776ad2c770e374d16466ec32a2c72cc53799534909a47e633b18e5dd910c7765b37c5dc763ed48a195725dda8d51e77657993ce1c6806d1226f9bed44f918a556f12bba5bd229918a190c9bbe743117c7f46ecdf16c6a3e661c6b2b0455c671d06bd95731deb8d72ef7921a89bc745587ebcb7b2ae76510dd9c74579aec723add5e596447aa436a2581de6f5ceef832ae19a216daef56970fc38dd37bc3c8a56bf2e2f8f914511f115a80abd7e36e857324a6da22eead2e6f8fb528c6f7862d43dd773135c571a6ab9dca86a47d2ba253bbe498fcdb0af6d52edbeba23b3838a551573780d5f518a451a22fae37388e3a69a775656765fb8df62239a6287ec6ec5d8eeac290a74acb98c301386621541ac6a68fec1079792142ad2f1a87860ee352437911ac6fb5f2bc6ddd0e8c634ed6cdf1bec69463f9189dd50d6e81a8a6f220cc5313a5e4df920b8a7bfec1ae7667e4513235f619871a3e24f90aacef9d23d3f3b3ccf36a798bb96e7754319ae189aed4e8c5552567e6f215748fe287eafb40ed8c93f9b25b0958cb3deb721e9a23914e93411e758cf3577c5b1ed7cb6c401ef1b6ef6798cee1c6875c2555dc50abb76daa8d228e6d67cec3969e237591a3b3f057518d33e46977d22374ad874d2d76e558be767f0c69bc8c6761d8cfc87fdda1c68f975e623852ebcc2fa5c3faee4f3b8d054c6d58ec7fe7d8b) (br 134 (k 9 17 0x236ff573153c398a21db89f14c3248a35d8822cb0a9e05e04dde17b2b2f219bbc9ae9f54aad227cfc4fef8505c9ed5880898f893ea88bbe144f13c29153f2e4802a5ef5b028153e1804fbd9592c492d3ec8ef4b4f10d8c2c9daa6189cff79244f62d46b1cc5af13f2658930c92c4282469e18512fb625e9d4cef4bb3e9fb71c15c321b16bc221d954d77c7afdb05ebf2e292ecc90d76faecbbab2496bd58a1d9dbdf220493cedbf65888b2465615f7d2c48a69f676bd05f97ac97241992da6e190bc17c96d460977c5e1232b8d1c8e53e3bf7e4851254c1a19d7d5c4788f10afb997146f88986135c9f16f6b10f04f628b544f6a1a6ac179076fb510c5e1f8d77afee7ae624626aac46441357e2de411628bbf572a13ea89ed4b73503ecac9ee7cf7be3411e56a8534514e1d565621d54fda10d8eac1f0447d57a6f790d761297e2a7c5b8fc91297c6fa685da52fe68bfd595fb829afc55da48a70c5e392aa293edb0d3e581176865dce492453173eb8b6728cda157a68c30d257c35ef5b3f11af4ab2ac5320f95468eda8f8b) (br 125 (k 9 14 0x3b03d3e1ac3c2e5c168e37dbd153cdf62078d296cdbde298a7dc87aae516f6b1adc9ac50dfbec43d8a299eb1bc8534b46b78a6e13d8a0a7bf143d3f54571ceb1558ce424631d81b747e5dd2399646281cdddf25b38b6a92fc6c50f175e6be46b4a91dc8bf618b78f5a41cfcbf67a4629e6f90afe6f9269e6d2e22eec3b5d9ed5cb09c8eca2a96bbe7b19a17fb14d3e597673de638589fecee34293913f1a1bd28ec8a31f6e77ee82e238c62ff60b8a7ecc53e39379eeecf6aee25850e29dbe70cba22bd1071e9db6e902fda2f96cecfc5d2117703c2c4f7a76dbacba2bfc82f7919cf4edb7d82a93e4f1f1ef0ae1771278a74fa9e3c5d117ca98be5863f78f8954db77a9503c97f6e4ef1ce913f740b9c6898fca98c5eefc9) (k 10 16 0x1f5bef807681ff60fc99649ef1ec58de6b9e249373b2297724de37b6a58ebbdca9a03a795e57b7af95e6f49ef02e6447ec3757c916548c860fee03a7847c32df7efe91a18a20e4596212a9457c8c4f0b1717c8dbf68af170edbc168de8c4a30c3b2aed6f2bc6f494f1c8b0917710658858722d245c1da5b90ec7c67e97bafc52f25f6d17cedbd9ee876da0ce760a6cbd4b68bb67b7ea2eedd28423b6f8c95768bf6ec62d731a5f690c2c84399212165097cee4fcc0bbb1885b924c647c93196d93f22dc583c860429bdb10dfee4f03540f019628bd8b010cabc779ae1d81e1b16a0115f0e58e4b60d7630da801df2a67cfb6215c0ef90f11c47ef2781abbe2bc083c6bba2804c8f82d6c62e576d48a391cfaffb2beee58d7ec12c42bc5310f09e8c0d5670765af543c19b56287abc6ac4afd357cba0d58da687c4083ea88abe01a32fdc620a7ee5878bc25c56b471165814f4f8725b46197b124513d1811f3761d9aef57ec582bdd96ea44bbb2a56e28b69783fbef666bc3202af07afed7c6457141dfb161ef4ef350118c1788fef656289a33d94e18ac9e19431354470904fb009e6ef6918eeb539cee1af88c1e0cb5010ac9f0c313b122ac76617b16b7b63407b69e60ffcbd3b0bb35c42c52435f841f1f87d524aee5876378de93a5a80f5737d507963b157c68bb491f1beccb2a8d4038df75e9d974af496797a6af88abe1bd15add1b5ec6f8f8818a3de6b787e6d461e108423e326a86f24d9b152835c35ccad82bb1423c5675f3daed268cbf708a4d63aed289fa23396769e9ad148b249a1ad8bdbb17672c431bb398a314bc9c701f546292d432bb7adb4456453789a0d2bcc6ec328d5da2d165613e7bac0f13f5f448d2bf7d2c0846d6c77b274def0b679edab0b775e6d42999f1bf956d0217d8b6c1cfaca99b408a699a0126aecd76310d537c15319f8b68ce76d88e6a3fde28ed1174e1722de40806ed645f17c7c6307ccfebbb4e2eb187c5c733ccbeaf9bec2980b9f3d6d932c5e1ed59a94442735437b391b75f2762b8573b7a6a46d519c6b8f556eefb0435ba353b24f7863edc355b63ccd73bc76075d7c9f857469d9eea8f47b25abbc7caab2512ec5f645932c491)))) (br 92 (br 122 (k 9 14 0x67b43196f6975987832d69e6604f615d4c4f85ed7681fa7fa857eb6e75d21e03477abf5b71d65da86bee086ed7f484fef348fd7cee50e9a565c6a678efb99a7c533b7b53c0c31de8c77abaa47bca428e183954982b6853da0f3a0feecef05723a9fd53ac3d79a3a9f97ccd0fc57de19ad058fd9551fb8f5de2f2a4653da8226308dab65ff60ffbc05f4463f1ed5c8c56adb954b61d727d177cebe43f714c281594f53cdacf4b115c57d2d60cf9f7d70ef6c33e09b95f55cfc0ef6d1ad8f5c8daedcd62f17cbb3587348e257eafa7f0c574bdac8d98462a1bd88ed8f3f7269cd407b57749b4e6f7a15c9a2eeac576997a9ca34e2b9cdf50addbdbec58571776c02167576ddebe15c5c3bdb0d5b0485b92a417db05abdd99e18efbab51ef9404ec3af) (br 130 (k 9 16 0x34add4c79f6df60f03cc225d2add4c84376b03db528535e88ee4d26d4a0a5b7adb810594ccd85701ea655cf8bb01eacdde47566e586e750780a3ef86e33d66fa38157b722d9cd2b70595715bb6073b62b8afa805f22e0b99ccc554c0b975973e0abbc43cd15848eab7570dd3e02cf7f68d827d1f581078771160bb1067171613eda2ec56c13e4214cb1da79bc477793d881b8bb387ef6e22dc831ed6f13f58c617bdcdf4f6354f66225ede3153da7bbbc2f4f8aa4ffb3bda5efb4f70bd8efc36a0b0362fcf816e7d5e504522a93fa5415f3e39ef3a81e2a532bb82781290e2879bde318053dee25606c4ff7c921df0e5a836436a5041b2909f474319af15bae6c87bfdffa125ea7862f5981fde3bdcf8b3b1db43d66613ea60de38420de6bd92558a76e0f0d81960c2175b4300d531ec81321f782e862b330b531f202011790fbd9590c57be192ccb965261c2e29a3806a82c59fed81869fb4e8740716f4964e492b62a1756d64b72531d515068bc669c96e4b2457bc3a39f6d91b77e4896afb817d044a070ef4ad3b46da82e0eb151caa87bdb25a9c905c6177b11e94d9eefda6d0275991) (br 138 (k 9 13 0xeb5ddce738a953f20ee686807018a8153754fc81590406ae0aa50d0eeec3b33454a9f90ff43cd0dd61b8ce1c739baa7e4177bb548d61fbefb04678a837151536f20822a03f6ccf36e6c380ee6b3f9c550f76335c8db9efa33f6c38683b6b8c63b0ed838796db5da81614dad40f6d593b9a02e5455e84d769760edfa9f9523f06bbe5dc0c762a0e820f6fd72be68d45553f236873db2b9f8f186d43f548161dbf50cfac8cd063b720ef343b4b0e1a8f17c5baf8d618b3945f7e23c6e9bf505270721bc4dcb7355ff712adc365874bb05f5578beaf0df5c5f3366d0b39ba91bf0eaa69c136fb83867d45f333acd85f3af11eeccbe739befc5c1bb1537156f24bb9c1eefbe3b151fd5bb25d543bcebe6f9767e75a9046ed7e1d5c5f33368d9761db6f50a27db5bed61e9) (k 10 16 0xd6a93299dac5b066e15660fb6b3ae937359d74d4b315feb9db3f3855e17522e690dcd2cd3f0ddf6487e1daa47ec437de294dea88f693d869a4dd6c0a876c123fd8370ab3d3655c0aba9b80d5276dd4dfdb7c861cd90c56ed845a7da76c1b7c3709441862b04f6dbec1f63d2f9d4dd0c01ea15a9d22b8ed81cb769eb0c3360cde5b3f715ece6b6618e5579124abf7c683fa3b0875cdfe90e77ac05fd2bc8e92be59ad2fb6be0b348b994c80cef23ac11d66b0b8852e0fb6651ef2b88161599955e455c342b8b6f8cd95c47caee0b3b6ffb4b1c28e387356f255e64ac722562f5d481ea5c9aacc6b935b85b5076dff62ac3babe75955255e6b17a52f2897393e741f67ceb1c3ef2c7ceb753dd20cdcd60bfd8a666d3e77bdf7c7b6fcb989fa2fcb6f8daae505f97ee750d3ae9061530ecdb4e0cdd64a4d382e30e7b5bbbc34296bd3fa0ec5397bda3ccd5bcb341d3d42c3249e8ef87be0a77913618fd268b0a0d56ed3ae4910a96f88ab8abcf8706be40a8637d3fa35e91bcb3bc2cef286349fc8862b3355603904e0eb0d3a82cdcab7587a419fdd8af5f43019b8e4d773d57ab8b7fd57c3f3e15cdceb0f682cf3e293b3a833aedf5caf09f506c802dba4dcf723c654f7be987be15edc1dabaf9db0a0bbc36bc532ab2ab974bea115ccacfa814cf49b85bf04be2bf35e3ee7e9958535fa4fd3c46177b686805c4c53e2612afbcd3b7ac39602fb214c1f67b61a17d9b2c9e2fd77b686814be052f94852b7dba41d9488fef14c076f587ac18eae1c77e6976c659cff90af574f0b1ad5f0c4fb23917e7ccf6699ba9a87292c90ed70f6e91f50e6dcf1e434432faa8350e504394369063b29077642bb423b6387b7a9f9d)))) (br 90 (br 95 (k 9 15 0x709f87beedb308dc594070eec0bc86e0ef60cb246280b0e3380489db00ef5981d508a1598c78a0e1827fcde9d2429c7ca21850972910841dbab9ec7b246f2480b35d8aa51ba1e05f740c5060ae6bdae59378c74fc5062d9bcccabbbf9ca66ad71553f8f0bc29b81ce3c3fd445671c14566d9a7c8aff0f037561843fe28dbe89f0ef069fcd7211b38e24d3e1cc58d1110c63398b950e7364c2fb089db22ef81bed9a62e6957d58e6b863b7e29137d990707f94f14191634369f021b8639bdd8e0b36377b6744377c9ecead773766ae69061498f893eac5f35dfd750b845b7563ab8fd66d2f0d8b951ce1012bc1805ed5ede920de4d29fb0de4d29813d9d40b3867e8cf867c42ab15d8ea843cd49fd098709e1fef6c1c151f35c8efcd5d1e20dfd1f078a7e699a8e178e460c3bf47c5db07306ad7e2b51feed887b757035db009eb9a7d372abd7834e1ef419981f240419b9bfca65500fa699abe53709f72aa19a943c4a3702cc12c3b8aac94601143eb924d4054c7ebc45b3f3494af4f8a1d7d5c7e878f7e699a524d13ed70ff46e68a71ca563c71efae47fa34fd14d1569e7a2261b1415e4a9892ae0d71cdc54f33c72486671b277a7f1c714fca27c35c9f335e3148a27d4eacef14db89e360619d195c2520be2256a9ec1bf9bcd4702966a7c1d294f86753e867f36adae5ae252dfe6c63b5ca6c887309c4f6b28e318a67a45039b545bb53aa2831d862f34994e9ed983e9d86aa04224339bf4b60c5b55036b8578af603b7b08eab677d9f9003c333e1bd8380f55ad5ed) (br 83 (k 10 17 0xb2af128a92663a50a84a4958e71f831457b98e6154b44ba4557a500fc119b57b9c32a98f92510b68e0f7c7c81f6dbe0311151bf0e86076f129a8d5bf746aaa0c4a6e6d7912c388eb75b23141afeef88aa3fa4486517838c5be32354f12aed9e83bb183ae8faabca8c1d741395df0ae642bb9adaec55ba04abe81e1831650ca47dabb45dab8b714ab2ada8946e1fe9d0bbab8624dcaa876ec3b0f34bbb7157b68651bb738d3f18f2ab1ef4fd8da0eb710f8f508f4235e7ec6949261ecb9ae7072ec4306fd3a7e6e1bf7c75762ee4ceadcd9d59b11adf3f1bb751d707865d8d7371c8fd1b1ebaac3549a235ce3954368da2bb8bc10df7aaf571555c6e3537a361f51b4dc6e6e19fa5906ae7411e5edf235270c6ee0e1bbf55eedcc454699a8ee4a564560e1b0dccfd500c67e2860e8e97221b5bdd8dacdab645748935b9ce18dc36f6cdb0cae74a257bb043079531ffa7476c1dd90e374a8156f46806c55e299b95ccd55c33a46bf40eecd73f3a8aa2a43eade490131654432efb48642552eea6ac2860ce84425628637bc944c41dd81aaf510d76c38df5c5dbc4062a5db361d03ed866d8bb76435788546bdbaf7096e35af3f4545b5d9fab8bb46a39769689b4d452283b566cbb05469adbabc35bb0fc7820a69281d1a74fe1ef894860f6518e4416ecaf8d473597b6cda6d1084a421bfe873f92501dacea83bbe11f3453b41cd1c2d9c473bfa3621d2e86432efbe2d8bb15c90976931770f561c5886eccc8c46c4bb95dc5fd16f6b5071da512160e1bf261c1566946a559c4efe910ea157312048411d32b651abc1154c8d598d61fec6a30440c4836239a0122e51cc8b54d35c7ea345538aa8d49236bde8c556048d0fcd3a03c181ecb54dc29878e6cd75021cf2f0f33473ea046c1f8830f1cc11bf10fcd06fa814f9a48d7312f73e71894d2f1214c8273eb951c19062aff47a0c6c6939bd8d162f2fd16c260411fd468dd159cbc818714743a5ff55c0e875736fc43a8afabbfd228c4d74bc191634c8c4af5711ac40518627eaf861362efb51f) (br 107 (k 9 15 0x2197c272a31652110fdb2831a43f9a490987651981c3348c7d908f6df667b430907c509eef1d284f983ecab3f1bf49247c8c177975deac02923e31f298e05253f0c3780fc4c5715b7cc78a37850058f1b0cd2a63f9f499bd1b16a0461e0b6ba7c9e1e588248eced0cbb6df2b9be1f665d99d911a3e5dfae7387e5e29c5383fd5dc548d3fdfa237d9c3129565927c89f96ee72dc7d20f50903f347c6689587eb9cd2a7ae54ea2118f67cfb1afd293376e98a6f8626381df8d288c7a2422ee380efb33abb68a0790b7c8bface0159298aa290f63d1da8d1c3d76fc9335707cab044df492073fed8c41a36b1cf4ffb61bf96dd5ec87d12fe9f9fa193f12f047e9ae3f5fd2559f5fa46b7dfbe7c7073906e54523f146d9faf5dbfa4ca8e74930b2b14ca523e32afa250391ba4ab6935fd3f862dc7e398fd839934d7ae71e09240515e7c52dbfa8ce83b0d24e7335ca49956d7dd2431084573e7d27fada8c539569fec69512b431fe7a504978cda97fb78313d6097678a1d5f9ffd22a1b2a8995c4da54a08319cf554d25e3387b9f18825eb04735b9abe4f6b7bbabca8f8b) (br 101 (k 9 15 0x141de808a70881e6b1860fb152cc0f484519091a078de0d1a2b2790cf90146cc1190cb805f4d246c69768de2988debdb3164d71766be54b22ecd7f3e1af6bfeb6e53286fed8e62fb1a773cbdede833700db5bc6676caedfc22ee4814f3407d776cfc5f576f6209489be0624cd490960fb2d766aacfc1bb780633bfc3a433e2accf81318fc51c48a0c29ed8d007d9db97b30c5ecd70cfa983f62e48af6c7bf0c8a3d129f5fc4eadb726362184de047a0255a5d8f6a36a0617d14f9c843386062b9a6ef2b6c2116bb6c53cd624f084ea5e62fe8d3144fb3df1a62c6fb72310609ae2162a637da88a34c50fd99a23ea1e07ceba62aef2b1836cc2e11f18be852da5b1a9c26b8f8e686d8f8254db0a6be9c829d2c7d40a380aa55d8a21dd21af90f7db66d0dd5d0ceb14399ba19d62fae45dfd205eae65373cf8be31a852f958a22e5618f8f5c63be14d7a6d14ec8f4a6c45386db2298b91ca18616204fc02704977d1a79f149087a646e4bb519d) (k 9 16 0x19a5dc5fab0f992a14d337f883ec10fcbe1fab472a52419f37bb2d97c3e234703a651c686d9058f0fc0e2d77d139b65fab86fc42ee66bf8aaccf87f9839ae40cfe697755af9d433f9a923fc10ca99f49b718cf279f273d88e34c798c323e685f33f564219f2d8f9bdf63c3f246d8a0c807a9df867eb84a9cab6a38a654de4e7e37361c10f7c46471c21cd1bf164a51ca1c33e3ffa07fab98f7763a4912e3c4bc1067ff695c55f971c2421d40b1c1a3a347fa1c232e8d0c73c8d1637d5c1f3f233b56f4183f55b0f79dd439f597126d3ceeb66ac239d46beed06f2e349b833ec67f76b21f1b62a5f8a1c7354cbe909cfc1bdae16471f7d1446ea9d26d90e509c6fc3c90fc873723bb2d84691d8dd73431464e2397727e8c88c888d3f7ed58fb50c13f7b6f84e975b0c13d977cd11ca4a32ee4439c859f8f6e63fa37617e43a110ddfa21ab7a1b876c8375b2106e3f3afbb43aa23fca238e82c16faf40d3f8c32f85f06f92102c1be405f76852b5f8a33a217f4b3c2cab3b0f2c69c15132b1e184b1472cd1a01ddb46b7c494b1583ec0eb839b8e7823ac3732c2393abfa43701dd423c3df18f0ceb6c727e14236191b311b9ade7b01b79186492a2360e01b8388d83d410fdce346f1f2428c6f8d20f6c46918f81c436f07c1f86cc2db399a3ea249f8ab370cc31f0b6f3ffa8ce83b0d243fd223b49ca301a253047ed30d25f497722af4affb0f4838e0de7f44f9e8cc681319063f15add))))) (br 98 (br 154 (k 9 15 0x779ec6e941b549ad8c93ef0586d94779c0da4dcd5294038d4cdef1235933f06d6bb1e17baa4c1b4afb2435970e9ac391a178d448366aca2fd89f1a45e53f5a9903d5619bd434062b2675a91530e9723a5663e041668bc247c1d212ac03b324dd45ee611e01ff58c7693cd02926cf4f380bd1ee6013f708d6e621c0e7f44a9084c6f101f9a12366e05250aa484059a34a11bc40859a1e01d8380733e2a33455e28f0564c039264124c2ba4624785045734fc460339d9a6efc403bad13e82aea674688f268f73efaa01c05240c0f494619af12f6f81c0feb44af2347083490cd781c0debde2b0186fb4c40662da6463ec311b9224150546547370386e7883e2a24ce7525e9651a0ea7018abd86b301a01c77bcc86ca23770ed4f09c471f1187d4a82e55a48c9d11c06d59ded9f866bcd2a30b6fb16b62585e1a06c483ed2292a59b329bbdb3368bf9c062ab8981dd474480d953c3365209377b6610aa8bd284b73336520eb98bc7a11c2b7306e5af003ef8ee9024e80e9473ea6e6911b3e4c1d81e9a4f09478af7d9) (br 124 (k 9 14 0x190ac9e510fcc8bca12bf46c7af764182db402388b6a8c4bab24850f779d392dc728edd5da04dd4bc8ac1bbb1b427db06de2781ece1c555bda964136894d1cde2881cce2b14c209914c5332f6b600e941ffb3fc835448ff4fca007bc9e360bc3c013def0bc9f6418f694abe73281ad84fbd87b90bbe7789cefcf1777cd2fdbb34bf40e6b1d729a4e92adb6462bce0556c031d8a944fa41ba13b9ff47c1b549ce1f5cb9ceefa08a6b23844d4b362cb984f538f2cb6fef50e64b9cce6c1f4bd34a6365dba80f520365b2959954c788e5c02ca3e1f8ffdf4f1b16c463faa7266ad704a3c7c3c19bebbd923d77a3d10753da33878cf2d9196c8c96768643f2ca5d04875550e9a5931ec6e773176b295ce037e8fcb8b2aa95ce4b1f537887e12dffa6a8433922660f6cd35fee623972ed67d7177dee70fa9d59d) (br 130 (k 8 14 0x3a9290bf4e708405de9768cfac10efa59ef5859ded67b16ce3bc62cf48a68e17b46c0f1bf55b5883e0f9fa3fab9bac5b16cf8d1982aaa1e8a85c7da75849bb6cc8202b33abb40e94679e4427250c51c172e17bb16b96ba38a58f4bc989e1216c60a6a46727d5c9742eaf175993c8def62558b5b3f4cabf51c0abafedd0bbbf65c6bf601331a3e391f845b52d56a3bec9cc5559398ff82e2069cc7e46b0707e3e236e854da1ab7c1323881a6493a6892da653c0356ce43e645a3c06c916d3c2f03e28230b699160171307d9cea1acff4220fea8786733abb4626705e29676529d) (k 10 17 0x1bcb2744f05282a82392db98d544d2def82e20ea3c3a768d6d32359ac851c16f6d79a6bcf3d822e75b9831ace897659a506c65c1028483fc1539263ec92d87c540a13ec2f07c2a5d8d47d4e178dba08cfb1605e12443aca66bc530eb36f61daf0e8becfae6f85c3b6424acb8b59642674d603337601e652577ac2cf784ceef85d8875ec12ff0891a0776192340eec3abb657de491add8bc927225aa5b0a01dda7894744b10748876c87666bc3119171b649d14d2633762fd708e0c920bc9fb4e8099d01a34aa7dda6bb827de2b2a9a8561d6562f16d54e42846b89d4f624682f7783065e9d0cb5af02b686b9b7d73a1ee9cdae7c18bed9f81cb1ed64a781384f56a472a9f43e95988edb64226a37853b623b36cc6f23a784b11a8493ebc7b1fdd87efa333d351bccc2b90ce663625ca3e2ea40175859d80bac2fab90879320831efe90386d95fae4c70723cc7a6ecc798f5d97956928f1ab6c5b5997d7bc2dcbc6375d22bdc91b77ad2c9c663aa5e8f697b473de78dbec5817aa050beef5f3844227b4bb7c6c83366e8392dbfc12ec47d8d9be36eee4d28e268703817b68d0e428485947eda1c337bd1d6c821fecd473503ef9ac05ed8b171db55a9994cac8142f13e7bde46ecfc02e6eb05ce70fb3472bc7e393193b5196bc0ef4173ec235edd91adbdb3f1602dd8277c383a9cdf2936b7fdb34b5219f38062e7b663071505838579a23c59ef3f733bc1f2de55a12095fa77d1c27778de7e6f827f51a3ed401e91f248cfae1933979ce3d73ec59673c111724f7cab1bac541f0180eed9674136a36c2de16dc4c47ea353bbcb0e3d41f07e8981fa45625edcbcea32b11fa80e23e936e822b1c7b7ed98e5646b2a6f6c6447350c8b5b171fe66590dabc0a7b67951cef5919fcf249bda8af1f988cfae3933978fda90d8cfb163f43f9a7f8e27ae75dd86d1)))) (br 100 (k 9 14 0x960e7cab6affb490a69348d803a51aadd5c862d87d1f4cb66552a850886b780964202940e008f803ba9080a512b9d2cea800f6ecc343a942e492624ecc39666717a46c661cb3fd008a53b7d661a43111cb7d3c2c63c509c1a2e2299d289c23c573d59e96a8c2de48521c1a059611fad52582a5b868dd847389c6c4b5447651552ade4cb03b312c284b2d992c3d04cae6214d14a14960d2a99b2d2b387029981f8a36353b1523760b0ef9c4e25939579e4c39aa2edccec0fa3cb5f3f4fc1fa39a99b6e5bbe9cffa2ec856e6b2c5d97692ae24532b76ae761a1eedf9c4e3f16fce229880db9fd511e463f1ec347ee21fb070fdccecc7aacd40d47960701f7b17ce0b5410fd5c0b72e67623d5152295589b61872790fb4d5f2586daf9e447722393b32ab291abccf6d869e0f2570f3799f0c284e0fb921b50e43ecded0cec5e98d) (br 122 (k 9 14 0x1de050b14807cfb447f7c50e6cc9e13cca3dfa8c7ee826fa288fbb788ef3a7eddb9c30ae7457053a0c505b35838319b560518576a1fd3f0cc9e77b9ebcfd1f8b57064ec30299858a43a17de7780b423bdb157c1d8b335887473af0fc5af9de3c83c77e6b4b10eda458127e0fc5abff5cc1b6ef6b5e7e8fc5afab8fde0815ff77d20cfc11d2bf14ba478c4a60ef4e53bc09d0ec023e271e3740fe5013105fb7bda9ec1db9b35a4fc5c30380c2e66c06120903731dec55ebeae0b7e81f2823f060f8ef470c2765afc5328c405a82b8338e396e8a04e861655de2c1d9fed86368827304ec1d5c48248613a09cff51f50488f12fbf83142b82f09d3cca3c105a0941707f475733aab89463ab99e227991a89071d04ef73df3c51e1d5c7bf823c7f619fbb8eda1b8f045bb8a3c451db7143a7f4fc1ac35be24d08f2da40be93f7e2694b1fe39a55e436a113b47afc386ab7960c17d208edd33d6e7615d7c8fd26697cfa45963987e7475ec2761dba5042fd588f35d22c3940bbc5add19cb04998ca7ed38b3bf3e0736916622feb8741d83af04d0666308bed91803db3325b8c302658795b83c44ed5f2a21b88092c8d981b06662f82f07153ccf11aeccc5bd00e1d0ef3e2584504cf98407a69f55c23f4875199ef13e6d84797e2e913e7788f3b867e23c6457128c34e2bba4baacefded0d) (k 10 16 0x3484b668e361612092b4830a690d847672c5769ef2232a3600e0581cd71b0760765403b2a6bf79f8b71fc33bebc03c5963bd5cca886ccae0d6a656a8f8ab0ec0e3632aae87aa7e2de187314b2ab870e431cc566431df140e1a3380706f791449655e5577c54f0dd9abcbea6555486d457af80dcfbc57450ed95ef026d46dbbea80745a267e3523d741d886a9a90c7b142f9f1555caa1b861a84cdf2a01ab8dc115f069cd1ebbde0d8cc7a9f5769ae2a8cc84eb74dc2988843fabe033f17c0c36289e29b2b10e7efd6d80745ea22e3b280d7c39615d14db9a1a948afb40e9e01c01e195dcc03a29ff787b150c2efe93a778dc8bfa0d07e9472b73fdd200a788f25ef0053c5439f7f50e674251bdd11ff4541d128a8fd251512be266bbba805ec533e96754a209df01bde0b8b3a03ae7a7bc1716ce2dc6f7422813751ea0d00314df4b31b157f451250b09663b746f8e6cffa026ed12cccf74673bd4ba1a1d27877bc1d095f1333835990ceb745e96a0ef789598bad40d8af34aa5d0b8eb5662a451168b307e74516717bf491461188f7ff40c33ab9d06d5437516d86ea23f51e2cb23666506e8acc6d92e3eae46367e80733141308cf844a5223013663f95aa2a0d8e92c97de448a4b0db319bbc88ed841d1b778d4ccb276581c348a17c7ea123c881077e2e7ca87bce7633a2fe8a13ad5908d83e45cd5587445c7ca2352b477e22b8dc55e3bdb2a390ce90cb10c2995609d6ac461be5437e20d9448aac793bedc85a9145723654529e51450a511c1cdb3d370de2b306ef10e9427e23dcfbeae9bb))))))) (br 122 (br 92 (br 147 (k 9 16 0x597a1b80e1919e90f6be8b7ab10faadd8ea90c6362d4757198eac27cd3630dc659aced832a4af642dacbd3d833d8b9b8e27b7eee4d03cc72a2ddd18d27522dba838625e6b1c371771867dc6790742e6e0386b64bea3525e680fa86e2ee363d357c69ea44438bb6d5b462761817471da22d8774e7b1737044ed83467b5bb3cedbe0fb47618877e13f0e597fecdc56655f944232986745fd1473e50da8d44fcbc6a8dec5b69efcf6872cdf4d2890ce8f70da8d46b2f7b230cfdf9ed0e59b8f8fb85bac790b75e9c69dda4f8c4606372cd1ea11991bad8d56446b6a121c209e5260cfcbea2599f5b0cb6f1af867ada30334e5b3711d9f44655fe78edcbc8f6c3f7165e80c8cf5b5f4d4627a6b4363aa1198c9a53979a9e037ab937d17ddc535fc46303f59ae49bed50937d06d6aa1badbda1b51a787b4586e37d181e0ce7b65116e744f5a728cc80632c42346ec964623970ea1319463be2637d3add077e0336a34f0d7355fb18615edc2fedc3f281593f3c46d79af4436b46033e518ac06469fb6cf782dbdd18eff74b35d825faa8d3872d3e0b68c188c895057915fee4b6f225b3705b753767fb85bee5b2ad2fa832386fa3d119bd0c4bf4b8cea8f68466ef5f4b2beee608d70b6ea6e7586fb7e5fb4dac8f2c9607df9a6ea8fbee8d67a17373dc1f0f2b3) (br 143 (k 9 17 0xcf90e2e1046ba6151228bb6241517931aee67c2451470b1b8bfbb9c3f25ebea37c3f17ed952ed8315c11333ef7acbc84926693f0618da91c17ab916205eae2baa4c84d789f34b5cbc49efbd92f3f6b1def722a91e4e6c7390b3ddf92bfe24bdfc46127dec4f9de8e67c3a4729348e95df74e25f5dc9f317fd1bb0ae08999fd60362af34afcd3695fd7993dc49baaf82fee6e7b85ec53e1115ebc06d62c3afeee1463e4c17eabe088b81fb9bfb5a69aa4ae25e8e17445731054589f2b9bad15cef4705cdc2c570bd6be28a382e6e24e88b05c176092fbf69cf7d661d578580c2d5e1d0ed785f6c3432d60784e96be0d06ae695f8077933e694b7d15d992cc26797ed6f53e17def567ba5e3c75baf797f66eb643863d8ca4ec0c6367dd86b67c6b2f4b079898f17efb56530b5a676bb03630a2eeacfd9797614bf1fb11a6ecb60c5b83863be8b108eb560b9e3a94a1cdafac62f0e87369163b761b45651ed8ee9057ec3b2c186276bc6313a5dafb8c79a756355333e39d27e7c6a559dc39ef8f21076143f6204c18b39dd4b757819ad2b3dc31f576e21eb61635f018c40317f7c4c22deecd43f0667c5d99eb73b0a0f18c1948735bb1037def862f85e1836e73d592c9e17909849703c854c476d1d576b08ada6af84d219d55c198a78ea0c1e2f630c64275b72389e5724d6e7ed60c6b321b8c2ae7f8788eb72df1e3b63de2dad73586eb6ea27b5dc17a3c5feac6420ac671ded9) (br 146 (k 9 14 0x15c27549ad53b4ec116b157bd505475157b89c84376b21ea44e777e1895246637ea618ed18dffb118b3687943a4efce77a438f277c98a8975bdf97fdfee3123cb35d82152273b35c71d538ceff882e97989f0729c3c84e7678ddade97e7b954dca9c7fc4f6a8d6e59e23e33b0cfb8c6b3b2d99bd5ccb2a69ec0dcedcb3f1c62a667f18d31bb3cede8a69ac47b4638e314bf6315318abdeb053e1db157ba2379b88c6ea20e44a32ee8b9d411774416de1b91f51bc479e5dfbb980cd3a3277900d180cdd6c0b5539a3a71e9c4dc66f6980cdcd3ab8b0589f7a15d6e3a3d67b9ee4100caffa7be9cdeb42393d315d2c17e5457461e4180fdfac30a2382887a451068f699e7267f7df92c6111dc8bfabcff6015068f6f18de1d736bcdcaf7b7191e7bd2bc49d4e9caf370debb93a202bbc266f862df4a91b829930eb85c182f5fee0a5cabe1f410aff7371897e76c2e97bc30dfa5bf44176f847b60b6b86a21a4114479679041bf3b3e1c37358decc98a80a482e40919f75d9b664f4cd6d319b7b9b83754169f6829dae4f6c7b3443ca1c96df0fadd) (br 149 (k 9 15 0xe323f938c0bd2265f16fa049fb4e740e8346690136f8b466eb61f5f22e510b6f1474fee24c5c056218d116dee431c745662160c0f2fcc4c0603172f00c59e4dd6fb6056f85c573a1ae08c396de20f5a719aded5055c8e41303dc6a70bf66c560a12f588d3bd02a2415cd1323935638754c0bc3c29f8c1967ca729eb461c96f3422657ee298bc530ac45339a29f019ad180d7c0f3e4d5bc2bf70c8260f03027acbf079b92f3da20562fe9b36576224d6a21098d88bc2889145ca3d60f145c8a7e3061406a21a75715945a7978928b78bf65484feb461fb1054465f7b8ac4606978a6c4485fec6b46a9056c71cd664acd38df31330b1944ca5e246b466b1263df88c7e745608fe4e9441a7bdb20503118182ad0182f5029a85f6c6a04fb0b63b044f37c49bdf46bead3ba7b34eefc70a7362a583812ab4609a91afbb04ab04d480c6f6beefa196f9ac6fed87673be416990e7be95687add31c5739530bf070dfa5a0b7c05d66fea0144b5b18c952dfa7443133dde171cec3) (br 151 (k 9 16 0x1b8c5c40c23b19c87fb18b2682df4f703cc40f17be09a2c1e6b69b17135c0f25e0f16e7c727d05e1bef8630c2360e60eb71358dc19ae5783dcfcb06ff7268de163de18cb1df3592e978b1ef0d8b8814d2692f318dec5f417a5ee836a0b05e1e324331530dcd394e178b065b90f4c6e0798a390d4c28eb47720bc470bf4ea22c9a140791eb0a6c460eba1f0c37437ae0c31e3d5605d7758d6c61818ad7c170b59a8f586b45adbd0caf71834f1ad8c079e2f01a0d0c8e0e686c6539633ebdf4dc04e1b5f73583752a4d07b8cb5c8ee486a6153e15c49bd4426a8819bcdc0bc19bf3caf0cb16a34d183c09a6e1ed357c46608c7e4a374499e556317864241e17584bda797a90786a7d9705cae1be9cdea357aee078bc5bd0cf96c727bce1b9a88d1d8c197b9e0e26bb1ba8c66e6a4baaf3cbb9522a47e376321d95b0463f90c652937d0dda775d7064a68c0c536797708e2d1f10c9aec6cf0b68d4dd74f10e09633706e5763d312ee51c281455c9926c75204c2e69c29e9a68dddcfd593459a16382c5c67cbb0bad957d41bf4c8e1752148aaef385dc25a7af88d4bb94aac213597635f16e15cf09a2d54cf24c543ee784d160d7621b1b59702b63594b1758d614729f7bf) (k 10 15 0x866a7a578655e87c65d879878e13eb4d432743b64b22d326a3a8c5b591f88b78e1e27c34e2bf7eddf9bbd31c87d4b224bf2bf1cf41eb6ae0c5d27deb878f5c3dfe07ab85d0f3db22984fbf7a15c2b5f1e850bc3d3e6e13e1e05e6429cc857a5538d69c63bd6ad9a754caca7a30648f8cc74bc59fc70b7e2eef8be0a29b422f4f87c3d6639e83c27a7f588e1cf6cf72d8bef70bd6815ca7c3cdc71a7ce4197ab6396f31efc4f87d78b827a39841853ebf0c8e2614fe30289f0761854f1ab4eaab209778edc985737ea627c0f2161aca780d64e51f1caf1adbc280ef6c4df95215c8669d0a0de4efea8cd120ce6b1ce9df9e33c4dfd97b44bf3897e14e2b0bd3fac19095397605e6bd55f8be17a7f586b82a38e4ef1fd927ced892cd102677eb86754c2b9c5be3b5406e6bdccd4b17a7c53adefc3c2ee1777f91c4f3083a2483833a6f70aefc10f374c745617a7cef0b8e592cd12fc489f12776320bd3eb39a278285fa75857120bf58563975c78739ade0bd6b957358c4f0933a6f429ccacf94c86431f1f73a9deb62f3a87ec624cfd6f9a5bfb90c67bceaf7178ac197d14cf6aa7b5625105c797bb82e5a3c88992f25fa54df0fd6e2fe7ca32750469e8a984624460bac9369d113c19342bb50e45c3a2795f7c48ae4f064bc17dfa354c237825505ccf9030b7ddccf7b0e9c37f39f944bf0726511bc0a57dfc98bb911b7c4617373e5a706b7db09317a82310fc5fb634f7edf126fa7eae09a3c9f9a705c9fc63fa903f73ed38b9ef6c18055a05b7019e9fb4fd702abeb2a9e8282ad7793127be3fa91e68dd86a7ec71aef8bfc718efeb0791783cb10334d49fd10a77e02b1efedc184faab2f17ab87daa0f2ba0efd3e18b)))))) (br 94 (br 148 (k 9 14 0x1f97e037519ee93962e9d852ed492f051a8bc75960af73f1efdb134c797d787b93659ee73bdecf8de4da935833c4c53f6c4bd358485f649ba8442a4baff766be4b7b9ac3cb39ef262477fb9e8f75f6244fd12d26a68a8f0a1398509f5f19f622a305a5611fe8a23dfee7e4b1dd4dd85fef0288f0d3c845a93986c98be2f98ce3b3e1fe9c5462e33d0bbb0cf87f9ae369c0fb9ec7bc9890f255cb1d9ff5aa08f59ee47f4966635857b9b92c073dff44b15233b132612f5e546b0a49891115218486c23e6cbf75f31c67d444f6af86312fca46279029ecb89ba029985b78499092c0ebe3771cd8276ba24167184af8c7af8dfbd4b90072aabbc09228a1126cb047dc9311baf46b09ba3f04c9a315f0c44132609ba435d9fb11bdee3d6615deb29fe247a04adeb046f268ba91f) (br 134 (k 8 13 0x5f47847d6a81547bad918dd850403c10177c30a308cc2bb657fa7b87cf73f5f03c15c4058a5d6213ffa8f588b741e1ee0595855f7816bd34eaeeb3e69dea7a332b60c82ffd467e8502809b5a3dc45d85233bfdff4fcd605e563dfd7fd19ba3a812ec97d4e56bb04fdd8876c78f2630abf0c7a078b02ab71fd9026712b984672bdd87374575d9ff6d8892e87e59ba8f19c14f448467b650fa90cd296befd07ce6efb80a7937cc89f193bc3cd35e815b37) (br 99 (k 7 10 0xb3747ec3ef077ec164fbf3683bf796cf974e701c5b4f0b3b97d48b3de1d95e16b64bb904afecdd19b74bf3ba97a09ef6cc05a876ef2d3903207becbd0c8cd69c803aec85327fc1e1ed34d0efd81cf89abf6b49700be6aec88ad2f9971a5449db9bf461c8954a28587627d69c9b8a9bb3977ae8726e31d3ca4ee185) (k 10 16 0x63048fbdea407dec48dd9c0513ac65056f3dff61af8090f231f1772d958c3bc0abe1fb9f8167655f7154d59c9f1880b051876156c1effa6f5f86078b519dfee7baf8e473ee078fdd127b99c16baedfbc99d744d4956b277b10b44d4823fbc76ceca2a5d72a4081c3c673bcbf12c1461da5e1dbaec7855b19c931bc67dc88bb3f2deb0ecaebb07c5448ced62c1109620faf1ac7c66572bc4fb7719b04c99c70452a123f5ada353b98be07cfd1e068bf6555ce2a575d71d7979658c7c48440f91a9bb0fd17c5776df338e775ce302cc88bb6313ee02ae893388f586657126715c3766676eeeb81f15e76efabf3e3388f0febb1397859cdef01fdeaa6bba3e056c4f39d988d6cf703c8d6d9c4611b89feb2a40d1fc9b9c466fd4ae92c97952354bae2b05abd6455931fbf5d724c12beee7b13978fd6264ab428cc852aa59191f393f57c549dbbc3776c676dbc48657e54b797672241918b189b25d864c626bc19f74645cc13c2ea5bc372ecff595223dde726b0d5f02eecfc48378a91e46241de68be233b12e42cfb5789110d0b5765fd65955127f262ef1ca947953c603d1e4b1524d18ff05b06a448f98e556711e1fe69b98e77e69125977de27dc1dd784858efaf0915fde47dc1423f5aa4d66e7e89142d0889946b78f7a7b974e3c10cdf7d26d8cac1849f6efcad1fe9eebe11ee80a8c4701bbfa5f2e955c4aa96ba8f00b61aa6565af9feb08cfd7916196351bb827caeea3c59f73dc263904eefe8c1c14390bde11ede307056ee09cb5f861e41b28518ce0de3c6747f70ec28d55639aaf902ac798c3c17bcd631674396be31f2c0a7ca317d55bb8ae46f6ac4be56307460f8a9d88f7bfec981bab218b687953b3f0d779b25911fdad8c5eb87946cc31878f2591e6f22d9cb778774486708556cee8e44304ead7e584feb13e047ba7d7fec2ffb43670b627e1dd0985f8aca7ed4e1e37704c663e49bf5c836336bbab68c7caf866baec79dad82c2398ed75ffb72142feb1226bc81e8a3e4b5ff66b244d7919d7ec803ad6c96234b7e2b5d8ecde9bf5)))) (br 98 (br 99 (k 8 11 0x7e815ccdc118a7b829ba7c23121d8b0e66fefec1b8647bec8fb8586e14ba9318cf7d897209f5faad8cfeecef0884ed3bc370977d5df87e498fd1926779f833bc125ff7d590f9b75ed906f141b8cc5059504618a4e359b86ed62fd3ccc5baf445270662dd1704e1a0695dcc97139d4e756394bdd3706358cc50a3d11f68573731c041f6c09dabfb2032ac4fb0180c0641ed9aca26f7d3e2edad0b8e0dd069d17e9e0b14ca35b) (br 69 (k 9 14 0x14629564b225d8cf783310c4fc628d4c25918aaf118fc4fcb060405270ca9cb2130f09f960798eab682fb0c8656c5dbdc8c50b6651546bc1db7ac48b784b51eebb1bcb37744fc2c9fb10fe889045479fb887e47fa2ba2af8be733683cfc184806f04e68ccad9d3d83f7111fd73dafad9761f1e82fb016a8f6edecfe884626aa41e54de6a8c776079aee5385ef7d890463fedad88ab65496c5b3fbc9265bedd538c8a269fdd8f3e2b0131fb062c17fdaec48a326455f220524c93bcd528fb08926cd85a28c47bcac2f46ecfc7b7ae7e570b1cdec789cca47e8c193a77938bfd62adeb0083c7a25ce7eebfec3f399b5bc35af9cfabdd3e37848d6be0ab9f51cc47dfd8f7fd3db5af99721cf9c7797cfc440f73f7aa0307877a37bf77b647bae9afaa308dac09ec5bd1ee29ef5858537cbaea8ca6730f02b75d8f31d1c117d17c97d5f8aea5c0835b37) (k 10 16 0x5864bbec484fce04ad396319c1f319f8cffa2d2ce5443e384beddf7359c8eb957efec33e736439f639b3fbd4f6da0eed6b12751d9e7db65c28a65fbd4f3d8c22d6c231cd111930ef068cb346e9acaf06321f54e3a1ab61c87e89749ea40ad844473bad843a85725baff47259ca89c633f8fbbe85bed67add1f5ee08f508665df6e9eebb0e1d76d88f8255b43a0f55b37209a6bdc2f1b848163fac49ad0682f091fc786e0fad9d08c49ecdfa864315f0b5b2702e2c275d12930dfa82c247e8845fa7525dc8d6326ea23f74194622a99304e6423121a3eaeba9bad904975d3dc4e1bfe826e8f9ec9e548dfdcf60d16c6ea0fc5bde4c27b107c4e2d6ed76a1568946e9457c49eeba3ec9911eee7a24b27a91192c8df44b8a464eb628c98d6beba5193122f87abebac65193220cb585a35b6a6b2ac64e56426e811fad7e2894d067e835c1328d6ce84e17f5b18fd18ff6bece11ebe4577dcd62fb92e9ad7fd976cf52eb1e4b3a4b97c9c3dca16fa2f9a163f41eab66e425f926d64398cb3ee3f101d772744fc2fb19cf262f264ce3197e8fbd4817b1a4c31a5ea4bb0545e8fb913a95e4e03578640d1a9d6c755a73d92898cbb2caee8fb9f80c5783ed807de4f570b565b418a7579946b6747bd4847ee4446d62332b6d4f65d926bb06555dd13f0be97655b7dd2605ea87f76499bce77bb8fba23dfdb3d48ab4bfb0ecfc7ae7e03571bba3673deb5b160cfb9029d6997bd602b0e47ad596fe715213a7c6a6b4f2fec0a65c84101c2a3b540af7876e97ec8ce31e0ccfa71cf7938b4ede19f23dce656fb84e3b02b906ff75a7baffb1bcefd3d9ea4b078295dac32d68c03969f4273257de5c3abe36fa835b3773))) (br 100 (br 99 (k 8 14 0x660ce22e62a1fb86f7a6a0a0c6f8e5f76e00e9e166501c4b18872821ffb4df44c3df4a9416d378136d97dab2dcc6087c17f1cbee3785d24e31fec04f4657b421cbdeeac8f9403a7875df5987bcac6356d657d120a9f5a4294ad1686eeb803ab5a410ab5a416f1cf664c3317006ad9ade739c69e390acd330e5f90ed203d580797020bae8746f6d39ab7746d95e430a17a4daaf368b4605887953d69c84f93f2f3fb1cf2f21cbb9260706f5aeb8b6074f12f5b0baec58930385455bae4798d68934a8e7cfb2a6f1cc985bf3b) (br 85 (k 8 12 0x93334cc6c7624c6c76076918d680af74f87d660f1bc2866fde817662bccde45b07d9bdca02f262d5b665ffb8137008e5885be369abe08d7e2f26231e7e1efd6d9853bf122181313cfad17ee4498bb359804641387a7dda86fdd1d837d18a1bbe9cdedf3773db01f06b4b73bbb1efa4024f3709eab5fbe8363f6f0c69fdc7d9305d185b877ba4efcba7baec6c7d98b0c655e518382f280f7e0ab4396a1f8509e9f00b31454c04cdfdd0abca213081ee42da7998534e40cb47) (k 10 16 0x630fa384d338c118d9cd700e2262eaa59ee14b77b8075ad4439d9a4fc296d5a1fb18968e370b728b1f00e00e6e154481c59d81f87ba1c94d1c2d6f386a16b5c8f0dc2efea85211da6f5bee5f8040d1cd45bb41f6d2582a39eed5888e6b5e2d49bdc07dae97e731c1e023e6e16d985cde7b8c2da69931db5b5de542dfeaf831a9577d7eda242d5b0fb38b53b987919b34beb61f97c2d5b6657a781a5a24235fc509f02cabf8634c9b2ac7dda843b30257a78074399063f77e2dca2421ca0adf7373dc71015fe4f01d386f2fd2a279ee16c199cfc4f31283541e4a0e5308bb0fc0eb613c4ff754df1bf7ca8d2793934fb95403b4831dbd2bb867f262c0a80e79118c6df683e5b7b97f8e2da5813716812b58c790039fe931eb7dda9ee5d8b56c5befa5431ca610075b7be5437185eccf699415bc584c1b2ffd92c178caf5f8100806df695e579e44f5aec7c9914c55feed45fe397fec258f96b327bdc09b8cc936d1702b7955b57e24184e3dab632a7e06f2ba7f713cbbd39ee92a5f93061a984aa0b26185ef69bd9c5a9df4f71bdf444f73327831756c123ef703ee41501cbb0e7e5d0cc7d545407e707cb6b4061b63eb7ddcc16cecc67e5af70fe3cba63d69764cc616d98b448f83e6318eafbbe9b846c4735e1f8c5cc989e12c619ac5c9562eeadcd8f6311cbfbb50d4b60bb9ed82e2d6ff604cdecc2b9a96ce7b63899ef9549b9dd809b4faee37a9c69dceffd8917fa70fc3e2dbdcf63f0263ee7e7c56498aae7ce24dcc7e5e17ddf2ab60fc6e4f1e6d49b18307e46f7266f6716f43c89f3386fdc7eb48f83fce3f34b92fc04e71cda5cfbaa1a64cc61a091f9603f0ee7751c09723f0fce58c4f15c49e5a86fd207eaa18cd3bbb3f0be76ba24ebc7e07025620b98a8936fd2e405407aa38e5734ba2a895d81cbb0ee7ce0e576e39a05d205731c99bce39b899bc7c6fdc5d1))) (br 66 (k 9 17 0xac2e0bc51ef147347ebf04705eba34519afa2bc2ef5cae8ae36e7e8f09dc13d72b9f85aae704e8ae3acadeba3fd074022c038ed7f6c23cec512c4f9523d5d7c079885869645deacff6753889feba7e281daf87ab83c795a3c277509f958f1707d7fd47ac1148f37d7e088cd34cafbd1e3dcfc8ff4c795e8a4ebe44af0e83b5ebfdb17eaf27571ee2fc9d7ff4779f51c57ddcf7880a777e299a1d7d558e7ee341ba3b27017ad571d39c3adf4f73478ef139413ae13bc44782082d43b337bf413bf823c71e35705f7f51992bc7e5782da8d4fc16bfdb1c88f5e104e6104e62c73bf6b6a8c3a06fa9f4eaa1463d04c7658c42ccc6461275712051dfae5ae9ac2c461962d4d616016a7364e0ec0423f1eeba43bcdd60116112d4b04a30cb16a13382fd067822d47a30534f9d9c85cf0086432e08fff51813bdf8247b884ee08fff4af2799595fcad7d88a614d3e76197214ec30e9a094272f408a3c7e19bf7a4e111f95e3e89dacbcaf229f9148bdf70d768e51c4f13e29efec27b5677e082ab27b51614ce6e9eeb430ac845f44f55b51422773de047b0cbd667b3316779e8a1558d81af460d27ef72a7bb9827ce9ed5aef50e7bc764e1e21949f5ec732987913e84df3b4f83f341eaa609d1cbb6ba5f7dc8537) (br 62 (k 9 19 0x19c6a669c9d06c47b57891b4db92acab983076c9df5e641705f820ba3c443a4725d91a8b335a588b47606d7ac87fe925e6b160e05dc4cd3a8f066798f23e6893f00da80c7e743a1d3d6b5e3bce4760c63ce54ac1bc47e2d7fb63aca68b3d5cc77d2b1daf8ff66abcda2cfc3a47878bfef3bc58bfef624e2f964188e265ab99e2ef823f23c12d1f359fc10e51da59e7ee2695f67076f3eef3aed34bc65341de6897fbbe93f08452b1f9dd2be0c0502f04be74ef3c40bc1cf331406016201d581beeba2c62021cc09cd85938052c32c4d343f1599830c207e54179a4ffbc584c0209c73a263e08fa2756273f13fc663b28093e5830063cb8e38ebb1e3c84cef4f195779f81623489a06c1ccd3f2adde23f49d853b0c5d0cfbbd1de130f077766117169c2213063913a5c5c0f8976bbe6cb5c7fa9cc1fcabd03efa34b37bea655cd4e4b5d2767845717a4b3b67e0c52b5ddd25429a25b83d4e9dbf7e5613bdcf7e0e9c3a2e04273839e213b3db9b1d09deee666c4c29e82509c9942e323f11f813a00a5e0c03ab654282e9780cb16b9ffbb99773fcf8979f88f0f12f23d953f0a693bfacb03f2c0314d39eff70abf3eefcf655d6ebae054b02bdc960aa77d0199a7fa9cf76efd4ef05365938bfbb9e8e07fd81fd04e63ff70ec9c06d09ecec2804f3e21ca016547978f37) (br 78 (k 10 17 0x60e1b46ba0178315c45d8a09ca1e08d356bb2b7347fa02f78caa3cb5f3dcda95dce6238f3ad18dac1dae28cd95c184fc170bb47cdf7e0c57103f143128758e816abba5e0275debe821f8ad7656e68ff411ccdd59f6dd9a0432f2aae7bc55f6719a5d82b072fb10abaf159a74131e736699b36bc583823d59f6dd9abe02fab1623b11cc256bc37d70bba45850b35deddcf5d4e8e6d33d92a411d0d19e1de6b071d2adee50e93f0411c8ace28e393abf14ef03ee65f05612a7eebb1e693c92f0bb5a38a12fb344f33e261d308becd9377cb0f24f9993ab84d01317a2bc48a1a5ae358ade22b86a44c75c4f8acb09a6eb5341854e7ac1de23070df5c579a904abcf0a41a57b95dcd2ac457df9b22e68eb9e7485b9e208eb85fa4739ba9a27c366b690a25e69a766d59dfddc1794239cd60f29a195abb70e4e82e9668292874b34a0866b1396731c9a39d382b5760e7e238c7ab1b59348fd6fb5cd18309a7d651cc62cd9f817a821981d58ac176f86d1584c15b30bbae0bc7904670d8281357e4ab42e61bba5f8f238f3ad18f6b20f06c06b37d47561d938b36eaf337dcb57126799e2f18e4fab231567614fd5d09a0c2618b88e34f0a4438e0ce85aab6a7e974731fd583cf9792c0f837b8af2d74a0821ab5def06a7f5655b35e3956eeeb86addc290985274f20b01758ef0a2c62af6addc650516d67e81b50980bc1114ae5041bf4be771e778e9f426b072e9c466995dde09cff44b4f3317733c77dcba979a0e94add17bc18cd5bcb5f030c559f45e4b508cd17dc1b2ad9522dd94d08fbccd976e0bbfc69397b92eeca69ff2f2e8672d74a083e3bef3372adddd70362c1baf18ef728f67629a7c2e3c5d138b8afc70be7729562c19b42d18730c9f0a02a7cbb0d643cf22311ad75717969f1c5767e5063bf4e66bbf7ca6e4ca3ea7ebd1c0f356362acfbeeb40f1c17d47de7b8c27bc99ef957786653e26106f2a66c9bbdf892666e55dfc196694b2adb63bc535e2337dc8a77820f2130f457be0b17d06e8137) (br 82 (k 8 15 0x1fac245db360c0a2d5e0919034617404478f06d445d38fc2458be11b536977b68a27a31622a84ca99560e7e5747067bae890efc7014732a77d082698a197ae118a2ef71980da9de3bbf25e50ed461d71963e1a280c585cf1d702b8814fc57cdf22b897f58ff05613e2b7e2cd846970c46e62281e44c4610415ca6c5283a70cdd227b6b98ad76173f0618f6c96ae2407a31188df8b2b03c01282d34cacef4f47a70088defdb4345df327438e78be38bcfcbc478f1c40eb2e8ae6eeeb92c16d68f1e97892ec55b34fc59ca976cd9ee7eeb8ac6d6acf978cfb235238f1199f140830e7ac57a3453a3debc78b4e228c66e2e7997a11df40147042bed6588ecf66845add1a1f3e325588e3cec4be7867c33f2e4223dcc57a30eebcdef27) (br 74 (k 9 13 0x3717c3f1bcbfcf8fc45f20aedd7119a09f89b8107e29a7bb04370a0fd19a95e6e06fbd262dee3c7e25a11eb446fc59c9601c314dca7b91b04461d8e5f89b850180cfc07abe5ab9ee0b853702807626b0f38153d1a9c3f01e0d5c068c32df2d13eca0a2e6ef5cc455f11419f8648a0d1820a2a32283370e68f2f862be448a5d2534e68f4664af2b8fc94d082b51894d7897c509fc5062e8a69748d42960a6ea710c7e46d4d0616a34782d7c2fb7c2e41370988c016683da0316115d797b1e395d4b812fcc9bbd7d02875f4efd064331ed3bf4c8fd282860c23cfa64cd3f13ae0e53518960c3dff48f3213ca55eb7068cf7388c965b40beac14c8386e61ef0cf771fd1f88f2e72c82b8b8f2c83f3419f806c41f81b10bed81e6583573dc2b192eeb1fb4ac3c9d841720e28e3ab4b0cac9f2deebac43c8c8586be2b93c65313c782f2785f4bd58b09fda14f26f81a9581e872eba042782e9c0a39aaefbe64dce8e63f167d563597c3f721dd06d06fd37775c17cbc3b3227e3e185168f4286534e6626015d7d388914ff1c8a5a2d60ed4d7d2aefc1852971abc47384dee177347a3cf) (k 9 16 0x11b9846e63e0faf9d08a747ff431076adcedc3efa3f486320f731f1cc0463df5aafd5086751e0dd953ae621b98f886669f90dd73abf2c2088ce8d4dc45711bc98a16683b0c8c193b1783fa03a0c0c30e9b80c068ec217eb7c464e83e41860c9d47fae7de10ddb2085ce0aa0844de2e782084194d3714ac82befa1b97cedd11e236a682970768dabd11a29df0cfd57008b027ff526412ed5a32e8eceffd49c36a1f9560854ffa97468e55a4c2ee1f9737270045896f157002ae8c020109c36a1fa5c1051aba3847aba18f197377d3823dca083ec3e08a5d706d9f7bc16dcfd1e118df4e0eb8ebd89d5db9fd84322dea9a7793c31651f047ffa74499b91974db1e2fa2c20d74db7e88cef41f5c5d053724c771493067413b46a63bc78d5a324c9d5c77f0436d2613fee82139f8315627bf00ed467ea4d76d085276161e79acf5c5caf1fec42c15fae66c19ebb58cc3ba713e97eb04c09a4a9ded3b598f09e95064bcaf47122bfbc0a8f047f7dbb5939a7695f7328c6a037b91e2cef35008b2703b11efb5627065fa30ed626a0e173c3211b4ae9cda03fc496ff0676183838ac8c2e7e0bbc4327b82e787e7467e5078093e951267dcf0fce8d4049f25447e84dc0fcf1ef0bcbf369534f175c185dc1b9d3ef7a305e75c04fbd182c3d1e11fde179386da4fbe5abb9ad)))))))))) (br 126 (br 98 (br 157 (k 8 13 0x13c2c6a2435653f45621f84a26288e1f9da228e53519d792ac841fd5acfe8caceb5e9bfb86b5603f94fc6acb1588362e07dcf83e35dad3e08d145169f9144d0d9bd5bd273591c2d6f8d9aeab30cc8f14a2d6d34cc9f24922437d8eac60cb8b6a0ddac858e6a0c75697478fcd3251f1796a4cf1d19f564f956f554dc472ad54dc10e50daf8a2cd8fc5a1b5937efd3454a2a56789228dc8a6b37ab359386ed752cc35ce7c370d72163e54f2a47bec0fad3bc6cdc77ad8f64e281931d5e52ade81ff755d53f160c3f0665fd84f9c9fb137cd6cd94e6f819fbdd11a54fd2f7183f633931eeb2fecfd2d12ef6f3ae285) (br 151 (k 9 16 0x38831e98b55f85a3f4a5b08b7cb4a08f3f3fa544a6a47291c5948f262dd316c5a8bac258a73818ee891ca850cabe32f1acd449983e5fcb8b31e973347f49583ebf5f17a239ab5b1047cde7358585dd8fd33b0c88fa7110f59b3893da548fae5c2d486ae52e979ce5f9832e0f97f2fa4ade88e6ac434e5b971651470bee34c7c2ee03b379c67b51eb3efd18ca6a5cdfe88e6bbe3d67adf71e6f3ed0cb88fce0b3b0a1ce97716569518458f797739b8bff5cc4bf97cf07563534e73ebca672a41ae77b911974e05653f02b2eb11d959c3d6a4bdf897f7ca0ab9bfd1ac89ac2c2b29d837d38d312373f32eb338c5ee12c50a4569a706f0e7e67df058dcd6170df29086fce0b2ff3c6f2e0d8cd63735153ac6a618700d21d62e084df28c7bd18e712265d631679212e540acb8fa216526259dafae98373ea9c2213152d594168a3cb) (br 63 (k 8 13 0x3d316a0c9289bf2fc49e55fad436a106c3f6a67dfd582345146a2c16a785b502cdc17137e8c1fb55f88b16303fab117a11b88c51c5b176a7f13e8ec1b9059f577e4e010b24daea84e6b97115253c7a242d8da8d647018aa22f8499b123523559510f64908299348cb2f648254a241c09148efc112118c6bb8cf5e0e0471c490763a608e98c544e9a8b81bc71884688dc0a3cb19ecd246429deeb0645c6b548ec413cd76a5339d2ed2cd1c73c274bb57b1411d888e9ea60db3f1c3b10876b9b155a87e128a6fd7796fbda20fc5c3f24ea4c926a9450bc7f44585) (br 139 (k 9 14 0x66337bcbc16f7d9a30fcca677969de9263f092a7e4e24da92be8932fa9d5e3f7325e1fbd1a99a337321f836932d87c7a7feb869710a0bc6e7be91f8b6fd1d8f82f690ec7dc7283ece5e1fa4cf70b993dc6c7349abc7f53bf441708d3c2fbe383265b1fbd0dda749b7cd396d263e0b968ec3b268977cff283ff70b989d0c74bfd77a4bc69faef48d3c29ccb10fc5efc480fe6d49d4f4dc0d969b8a251ee6c4a8e323509dea357d417ed9def62ad8474bd483679a83b8352a70f74e5a55af2d38d9b85ee63dd283f520ec4a3f5228d4952e088989b9507d7d4e191787b9a06e901b794b164c30bbc3b1ef08c22def157a4941dd4b9c9a4a89e27a39145c12aa9cba54471ee55f3f0618bd0b9c41bd589caa6b52cc3129fabcc1b7a3d310bb188e1727bf1447c4d07c7ef46317ca4988d2979f32a0a8d49e61dd4d071ec51e8cb1ca3be7e5549178524caa8c93ed926f5ddba0e1788e76c5cede53f0eb5213aac6fccdc1eb) (br 147 (k 9 16 0x13b1230c5ad49a6138fd1e592d2e55d5063116d486169826e3e518a3cb12d7e8e2cd145ca0c510b93846a41b0635d78dcab23d197a6af8caa489d8851239513659199ec70dd165d5476f1d1c1822af451f89d88d51823a6479667aa8337c29f4706cac0defcd5184d11967084fa3d10a28e36b26e0f4def088079a940623a4a2113f3a0ebd5fe787e46e1456a339b8d45dd6445221bf195325c5541d7a6a23bf9719eb6925145019be3e500cc4c516728efad87dd24bcdc747158638a74f8314c9f228e08d13a4533b517f2e470196ce667ca6e3e270866bc29d5ece8c13e0d951c759f44326737d37dc8a23d63a0be50b45c27f2a5ac48aa32c895435c8b8f9418bca929ac95253e106f2c22d7535e19c6e27f5fae530c99dad4e8c035b0188ed396462b314e5f89f068e6b511bb50dc7e0daa528d64c0667f72a40d26f733f44c45d63715e6d4e233124cd6948ba43773068e4579aa46ed7a9a6555388daf184662d474454fa5cd7541e692e2328a28331475b4f) (br 155 (k 9 17 0x14a30ee245970fc479c313be29ae3109e2bc48acf2849aacce707f1553c27aeedc9060e6ce5b3372e22dddc6b94f54d396f9efc16c41e5e14c4efafc965ffbdaf77707c429d4a5b6c30b9c1ff3fde27b19ae4bcdf18e5e9e6c4f5935c84a219fdd535f8f94dc3f11b380b7969c46ce38e2abd448b88457e1111d10aa701712664425cabf18f1f334cd2919613efd182e3e980c019fb157fae2c98912c83ed864b4cb2c327ed919d6fb96419b8447bbcc896444ffd7164ff7e89d01fd569b36c4550a4912ac2cd0a521d96819fa31aee526f9f8126fbcb7d4ee119b62cb44e1495f94729b84f98913befc73e3c4aa6ba50c49a4f973614e24c6f39a7e8ef4858bac924607e244f916b0a08fae13eb295921af96289e4fb2d1046931fc51229d122b389faf84676b08e983f958b517e8c3be2a891083bc43b10ad13e29ab2717c63de315f89631888b2f7e1bb48fc626b95f2f5fe5f70c7aad7e44bf59f29f5c532b122aae885cf) (k 10 17 0x6e8a7994e37512a4157f153c3bce53c618a09fa9b3f464915de0c99d4e33c572cf0178beb1be8e1117670445cc9aec41b8cf8b2fbf02e6730c925e06578138a6b80d648cbf8b67d3c27ca7cf05f58226bb4dab1e304f8305dac908e0c3f2d3a33b5620ef31b771f11c9158cc2d53f8408eacabf8393fc2d474388ed10a4b06ecccf11cfca7674633d91a8cfd59f16fc26b7c0a9e13e6623716785a2438a2458c5e484ba822fc26a0d48ce8c2344a2670928aa48f054e157dc2e743a470a69df955a9f97e667567b3c511ca251f718c5ce9ace322d45ec54c960aaf0281a78c40ae30e02c95fcb97e033a0587e711aa4174c0a02883c3f395246510a5f99822c44d965fa3288566c9211516241f4c5b338469e19d182e9bae298153d5f8f167ea4161dc5bb80ca2468b255e05189861c05923377f2e06ea4a262179c11625fd49184986f34ce885d34a114a767a6175798cbc6759359ba2abc67f385da6c4c87576c1f788a6277a7c18c4338a41c8cb0462b5052b4467370611a5a5f4628d944c428ce77895f5d628cc069e6f7e8f8e032cfbdea4a95305c170dc1f6ec92f19b172a49e170dd9fb7c20e6c663fa9096736663747f79787447f70759b1f99fee1117e9a25e736245c4712e398e2b11d8e5915f786e54889256f3f70bc199eb3e52a1f99b4ea61688e19628ad8ff48069e660a34a83c74a3188470b38a74470b3936587f5231d9c9e0cdc1342f2c14a353a6050bb50b7a57e0b819fe7c511d9e73e30b1ce131e586163d49340d9c26bcb0486bb3a91c233a28e513767fbcbebc2115661ef04556fa1f55630d2426d91547bd29dfa78e0331c89d0cea3de19cd7636a691f8cd3e1daadf73d8e5))))))) (br 100 (br 128 (k 9 17 0x798f3f7228505d9868d7e612b3970e678567102641255a057cc4a6bbe019fa56208418760abf9fe8930f2c4718da928f7579eb74a8070250386e9abe0940e1a24cc25478ffdc15258b52f4d5f1ab3cae2471f996fb9ec4b2d994130941d5e6b23b9d9e3c8769694299e6a4b4a243ae5b07d2555cafd6554b4acc679d9552c45b77042896d062b30ed2c4a53f47b6a7639f98965afc392cf33cd5edc6596944b4ad496f347150ab60bae36c0e01cfa33e2e51225d2af9bef5cd2aae6f95e1866962855a3e95cd48e12b523d508ebe15fdcb8735fb7f3087383dbab9cc956fbe540a2569a3512450a130561212c50aae3d12d907e2b3045575a94258ad45af3471506cf34b3cd2f4d5f0b529a8933c5a9694283e9667d925d12587e2b3873cc940acaf3cf1156bcd1fdca438c51684c8a636e1ebcf3758ae537b4721c663d0ab73dbc21caf951e93582389d2b16a5c535f992cf325d37c7282ea237a6af956abee0965aaef47a79df9aec11e8d85af30d7be5121a9d8f56b412bf5945b61f07e5b30e75af50c5a967b35bdbd3b6279a59ecee885d3) (br 140 (k 9 15 0x21b528a3886fa0ffe8b12894e66a47b0831e69cc591c3d1f499bfed51264951585f86937117f266e0ded719b1c6c7faa37937ea086fa773f309c94791cf563b1b38cdb12adc59568e55ebaa310be28c4bc6256d8d886d46e16d997d1e581c0b3282a388f5d53dc8c6c6b672ff411a388c468e16e22092cde4c49b88de18de7e19858db288c2ebf3ea0b6fa42970b6d48ed632a3ff7da91ec23523b5fed50862df47623b5d5827861dad81c516a47b084ffa3602b517ccd1c10b517d1c0e5bfecb07e3dcd769c3fcd8643712c2669fd417071f5563047f9a41154bf9a029839a657f5d73f4ff5f98683ce54b8255b0de4ce77bb981c73fd08e37e7b08d84a3793398c46e470fa3e2d6c211deb0fc731639a387e6e06ebfd3dc6e471c3a54e7ca8bb0d51c28e2381c7570a3fecb082375e4707104666f3793034de7e3311dbdeee624d8237e51bc2c2ebf315037ab039827d0dcea8e3d138a08c10fe5458d80700e460db2ebf3e2ae1a5f8c732d80d5f86db04859fb511c0fbaecc733507d1fdc243d3849ac125e7a361f8ff3d1fca2ea9d4944a920712b30912afcb218735b7510ca52b51cec758638e8e1921e39ff9e17c976aeed2be7c7f90f7f2a2c2ad) (br 146 (k 8 14 0x6c31a32c1ddf8e44636abbe1bcb0397e3a9ba8cb6ff981b39c2ad2fcbfdff33ccf33b3aad1215e8cec6bbf45ccdf4b04a656a58510e94b52da8f773dc9688d8eb832126b8f52fcb5435cbfcad469b1118a4c9e74428cd9ee01d2efba88c3f446dcc6a37d540efd17ffbe66423d504ffad403ac237464ef218f2eef75a4b55039552c1bb0954d375c78b7c56699acbc0ac7988f6aa55a249636d2c0e05d5fda2b63d94e572dd3678471b05d5a2299262c73ad0a2397fe61dd841f5a3616e98079300e5ae754ce9c017a9c21a25673895aa650596058f5839c27ac1aa1eb076a4bd2c4e14e2de8d8f5ec3ffd7068b0ab4683d49311f5aa1babc2c095f59782c5efc7af664ac1e7f594de2562c2f9eb) (k 10 15 0x1eee62c360e6362efcd639adc362c28924606879eb0c29ad3c0d0f21543834ec271b1606e1fbb50ae47269223c309f0e0dd63de19adee1ba7c94f9791f81b4f27f5bd24c9e491224f1e9710e0d20b11f4369e2c87efbe0ed3cc48e6b97179d6f6df4b1b1acb9bfd059da58622f7eae50c90cc45c1705c34d3098655c5803c308595979e90c5d3c5715ccfb9ac2443164f0935cf71ec5af8e9c860bd6e4870af794f358b21fb9b93434f0cd39bd0cdfdc865e4dd3c6b2f89ae3711b9026034cabe9c5b888737007b7354f7b839b1c3bdc63141d2a43ca8f752a7b8ac98bdfbf1ad9659a64fb29d8f60b7c1c8792af0c3b32753357369618e7859edc9deb269ac49c39ed5d9f0ca241c33d9b0e1c1a436bea760a7d619a647a32dc419b7bac7f95c64584f9eeb19623fc474f3a9226750f3fb6e66c7eaf0c27c16f541d4e3d6529258a88793149fd1bc85f30367dbc816922465ac9a21fb9ad3d3e035a6c324fb93c43462adf78dac5b8887ee120bb9d89a430390cab3f7d0d8bdf02503936184a5e4e2dfca8a61803c3d37dc0d9355e328643f721af88e35326f8b64d3703a7860934fa00993619c40e7d6a388f49a135826540f543acb87e5e7a271b16013ea19d3de47d35a18def9acc5ceaa172689bf05832afee2f89ee6e4d13c2dc5be9603f6e164e926385bd1b16c638631d26196fcf8b65faad67d2f31868f21b6c191613449f8268bd6d4861b81c37f73dcd5ac49566318c5c19430983fc32f3118de8bab943275d60ff099a727c3fe1c972abc31199e452294f52557d667c42a7a45ca28229337905309fb1ec6b24a5a6ae33e290d5c48caaef669a5e4b8e3950739f7bac4a37e79926816756a494b0c25166417af7c2ad)))) (br 96 (br 95 (k 9 15 0x3688aed71463e492f1e6fcdc6b5318f308aea2a7243a6a289d6b53627183bad4d3c5f9b8cf58375aab3a29b57a00d8a89d01bdfac0d51a92878fedb8f1096fc747b2685ca81b81de20c6b0a8fa8e0ad710b500c0ecaa53bc16dc343895da8dc5b8842b75c638f013bee0181c6e516a28af8073f3a050753de0fac624f2dd140d508d5c0b2f21d30c14d3da83735f631533c842aab71b97ed65e0eb3e2351de0aafb81b375566045c3c52869a6efc74877984052914a56fc7486b7e3a7cf9ae4bc37d263c0f8af04b22552e3863f1d281a12b37c11494454e87963d643b563d4befcdc84372b87be9ccd5c6f7907cae1306e2b03f8e0330a5019215cdcf7862b8b90c1886616276df2814fbe4f35d881859d893f846d89e362793fde3393ce126945c32f13d898728bf7230fb2c83a6bb6cf3ed2a06f1321c98d8f7f8387483afdc89e22beb31d71eb5f34724e0d9a693ccccfd5984ef89e6a267ce43a3fdf8e17ecbe63b6e315a19a30b8d8e257e39109e0c44ce2823144f6b33a343268147) (br 125 (k 9 17 0x1efb60f598fc1beb806dfd3dbd60308e4758f769268d7decd9f8dfd60601f79f83c831daff6c2d1219b5baced927d767d3626f87ad497b95896a0e3b331cc76263a7bd831fad2ea4d0cd9d879fd66550612e38c5eba7c4af56eb0f7598e2e31efcc4257baf4cf68ece8c3d217e81869d314f505c90ede8d8e267e50b1c42cd3adef787f9e8f54f9e1603470f5884f2e0dd6b62809fe8f105c8868e33cdfba0dba4fa82f9db28cf9f71e75f633d1c94530de3ca4229317e905276499cd9e7a718fb77f9e2b43127f79f52e069d8cef64f75c1f9d67a38e20689ef0712a3127ebb8e2dfd69435ad037e0fe609cbd1e117bc34398e64f8ebbba88cc726eb5a4e359cfa33c47e84f4c3b3cf5e90261f9d0d0752f085deddf1e0b3c87ecf47eb567b6399e34837e8add71de7ecf13cc4ccf1f8af1e077f4fd1c77e3c5b9e03f397fbc30c488f21c8e4a40d936991085a679d214847713ca9a4a488f211dd51bdce7d327e6299e807145d501a7e05ea726358fc347e9ffb87e17e9222388f94f42e2f78ead3e308fd51849831dd841e6d75592f47ca8682c8fee37c47faa12d755a5cef48dd1) (k 10 16 0x772b30d3948affcc3a798ed9d441db322d43a0bc8acd9c1799910599d1aa0a3a728886f7fe61e47896fa4257284479211db62a28ed41786ea28a9e28a2b04377d662dc949a51452a68e8620fa84f2698afa2ea8509ea8a2b313ccccaa4c5868d86e3cc54b48a0dfcc54b69584c6a66cf41bb509bc4152d2ac507c1beb459876f29e88affcce33d0c23ec98baa2d1e5ae9188362ca2f3472c86ce9d4a28e11aa216a1b560c6a35aa1b0c7278add73d883e3c655fe3967d3d1c4a8470baa6a718da8427d67f2bd89e6eeeb84f0838af289e20e2f1e3ab3e30d2eaa043fcc228ef93e357f811fe187abbacfa79e6a38e8f5610732d9f33eac1b551686d544a95542219d511ae7d5a38360da84bc82c6eaf3a55a356045c015f821c791f2f797fe618f955ced83085a6ef79b39be67b2e97996c36a02c56eb8675314c2e4fdf4706b8f915f4220666d17bc0d56206f952bd50d8740cc235c707d2e5103aa06f4d2e7ae35d7f55bbbae554b9caeee5ddf4ecf07febb7decc20d8887e1f35dedbe2b1a86c166bb7dedbbe3c8a511b1de77fee99102f45bf78a4b32e0a88e65b7f333cfdd3ef22328b0c28e2d018f9bd51fba64551470e60c58d80dc26f818b19819b8eff31cd8676fb16eee186d65fee7b82e77a3d58027bac3d7d16338f5827d07ba62fb91542010bab66338ce042c370b7b7f541e44acdf4f1a7fa67e9ab0ab73d2f335ad4f8ce778b526256208ce069e8f09f1364d42135aeefe26eecf3dab60e499a48f208aba5df56c1086c41512b6e3c90d68aba486b6adf5a817be1fbbe26fc65655abd0d17dcab12ce0a81bde1231d1fdc7a3ddf160c1a4828aebcbc6920a2b9de88b2f3df713e979ea840d11ec2d2238bb884eaa213be750683f3ab66368c0f25a1bac372302eae462a0dc9a10a9fb8790dbf0e3a22a0d33ccb6eb46506656217e3fcb9ef7bc88ae46086dc47dc1a230886862067ebf23f7ef05356760dc630ce86e39886181c23b838c48e254f5f45703e0e1817e097e254426f956b527))) (k 7 10 0xd9a8ce79c31f9d1fa979ee907acffb57dc6099c330a6259fcefc498fd839e6c13cc059da867fd24cef67f31b4613e676a27c367784bdd9efc0bdee49b8e938569a4dfe79479d416b2fd9cc12ff29565f1ea51bdd4f5464c6d9865630fc08b80999b38b3ee7ef4ecb)))) (br 128 (br 98 (br 150 (k 9 17 0x2c8f3edbaede25f6d2565541f2a687e46664ce70f947cc73ba3f8708f8203511525819fad914cd691f258af37a64bd245cd258c1f4ce6cd10b184f9f0e16830fc3ec635668a964c65c981d9642cf25874fc533dd79a057cc0718c5d2b62388f9a25c3e98d2213a14a3ad8184ed5697a625d147930eca24f9fa6af8ae4617e4c515c27d5d176e78af46548d22a5abf15a9e61957513a28995928a2a7c5a97ed1c0635a92a44898c81c9bcd5c32f346191d67d116c6a2a67ad8a2b3ccf35751196c915453e51f68e2bded7cf34625854b57e28425b52d43d65bc8be0c5f5b9e3e2799e6aea23d655fe795e034ba28fa6fb865e631af9e6d6410bed455476311f9d1e511fbcc04de6ae10b4c5515ff712db74c5bac65a28e0f9756b593178c4ff12fd33507e2b4bd6cc269b3ec85f6332afd1c32bd8aa2d45e5e979a3a631e7fb0cf6235af5719e7744c890346ad3637b8937bb18c9bc2fc51ab4e8c3c9019537bcd6237bb6f651325dc6f5e463ed915461ca266d714ded1c324391fdcbb908fdb035263f1ed958d7c5f2ef7939cf75f2103aa2345047b1e79f8640e4c0ea3c8473937b9173d7d68d61d66b3ce1d2be1924d1c3447679fd111c939f14978ca35b0a19f744977cc4b935f3cea09a66be734fbd488e21f4fcce304f8faf24de67f99d8afaa7b619ed2b7e63ce4cb6651b3) (br 154 (k 9 15 0x372398e945f2fdc28a94260961c8e8f718979dbc31f1e63de3fc8e142fd60501d784e3083f498ac2f097d620bdee0a8c31235a233b09c18f991c4c0e7b8a80a942101cbfbc5034a94ba61ab4d8f7a23be8f8d3fb88e735391426128bc14d3fb8e26a1c72ba625e84731b9fdf3d6fb01b2618d481a509cc78a3bee25e3b8c95a70199095fe4712fa0e6bfee3dc481c9897f754a55a51030cd15877baf9ef527b89c5b5224d9ba654c391e5a51f664bc8e63a5e4384d3e04fd81316a7c064664098b7d8b474cfbb2b1443c51edcb03230180c0e108a8eaf839b150dd688cefbe9a0c72c38979c068e0a809e5238323ed80cc8c423fb854186e063d8b2c8cc22b10e47f711c54318723cb189918a2fb124b2593421ceaffb815c50356830779d1875f9d2e0dc856b84f9b0e0d80a38ab35b169176944f709b3e26d49e610b6f08765feda21e32bd8bbde44270ad0a23c6a3bee3566ad97e0238492b18fcf6a54603d97bcf6360cde43ab463da7b2135c3ae1657b308178560579a5def223cb6b40b10b611ec7ac47b79b9951c9302620f6cb515283aa1934c48cf5a5fa2ed2f25adaf415054bf145bed8fb82413265b00e39ad02717dc37238a83056d382f23cb669c9bdcc82f6f466389484026f14b0e11a5d33bd1e58098acde1ea8a5120a96fbd4d9) (br 146 (k 9 16 0x5653dcb7eb9665e16525efae5997b6cf71d763d6caa9519ce27e321c0dab138930a622a2da3549455271bdc523f712b59c6f6147fb1ded88b68cbbde46a513a351bb598e12b05e9d03ed46e590f9d20e351b87a3e74c3746a379bb583eb2ab0509449bd89d7f81aef4e83fac7b9b87463152e3e51965ef601099ec05fe1cf131458984370368f79464f1d1c54b7974480d5d13262f8a0f2654c3b347d2e9cb02a4992ddd30d3ba24be4b1437fb9740ae299c5bf5fdde9ad2dec29b86e2da4cc9ee95196bb9c37f707c305cd8f973ea5a95a0f448f9ec8d2d2952bae712e8c988cc88b7445963197bdd48d32de08a5ed151a5c71452a5345b151178c514b2ee8640f1934dde2945c74a8ce897b1e0587195b0e17a0b74638ac651813a94a6f373287aa7e103ebc9712e9b9d551eb09c55852338ded8ddcf3b01f569603eac2522add89cbe5603d2e4c238507875a58ad8a8c7455170bd851adee5d5617896cbd28879db12e9a8a2b1ba4bc3af44a25efabf1496f747dc35b36aa6295ef526b35cbc4badbdc085b262d0aad8f5ce96fb990a645c7158c7159575f6c06d13132951ed0b66e4987beb9b813a228f391c0e6b239ee5b3715159cecf105ad260df1e475b3cc1a6384ca90384e513586a953fca21320a5ed800fdba924d1a511e786f038b7eb9bad0bfee0542b04cdcda47d2b6699333c8e678ff7dda7bb8c2fd41638e96283) (k 10 17 0x8e6a2a5a79b3d274fd707fbeafc5649248a94e14e26f5c5fdb3b7c2679ed1ca905fdbdb6429d3e38ce35392f40bb43dd3476d685322a9aa723b35b5fe078e262a5befecdcef66896cabcd7440f842b6beefd34514a2f0668891de7fc970abc33449ced83e17abe4896ccb04b92da133899c216d326e7af47dc6d5392dfe2f9b4cfde17f6c31f5b6f6f842df6c3b02fd6bfda668878a67aef433b5c22397e649f0cb91ff568850b612ce6b541d30c712e2670f6482b4febf5c0ac2fd605ea67f9eb7f6c0ac9f0fcc2b6128ac24bc93faea8c713668b13a2584c1bb92bd93ac1eb814f9fec4f5bc3fc717b24f6044b92f78e1ede52cb5bccf1dd38d43d5b1eafaf26e3dde4b528613a131792d9213426bd6f17e4fac8e3ede8184c6206a9d3b2bf719f2463d8c3e30769876f2589a38e4d481a501c9827d05c6268422736dd7a36dd2593589a4941ad9252f3689c10ada4cb7a1c15b711756d7cba9589a4d3264a0fbc491ae4936a47aed7256496b6f43eb79ad655529742ab6c4029325079a7199e3f0dfd70547aaf5fd2b638eade46d099fe089e38041131871ded912fda063959d22d031f01dfa7c7ae73a5efde9ebb193ee2b07a8f6f1a6f22dba25f35a4f69242bfee01d5592d09c21f7035f4a11fdc5a5f6f25eb93178ff19e4ab6611fe4bc71c697a567b4ded931c26d49881f9d0ff4fd718fa605f67dc4ffd6f648134bc71620634fd704c04d0f752ccff7717bec486f55369fe7ab7db17ea629ed05f109aef2e2c42f5fbd921bd4cbc9ad6bd4f82dd625098b65b8f7a0b6734ac730fac13a221c13313359a82fdacd98f32566ef0e14fac6a25eec669a57193ec2c5092f5b5bc6db2196daa9492b2108eccc9815f3498f497c78ab60a9683e411db19baf36f24bb61cd1eb43a1cd1eb4ca5064e96ad86d20b7924db54f33294706c20a99930c9a0c52eb49d24c82b62b0a2412d1d5b19c5ba25d284ca51e99dbc4febd37bc23dbd263792d51264bacde4992995a27c32c55620e12b372e253d99e7555b0a2d03f748223cd66ae731dd79b78d465ae4ccd36cb87d64b528bc5a0c9d12265b8a0ee9c9332b6e87b9e193a5116b887439c71599dbce1eb6d931cd3bd92339c7d8067afb4560c3b4e92f5a665c67084b7d84274d4378cb2b1c46457b6afba3)))) (br 100 (br 90 (k 9 15 0x270d19eb99c13661c38f0d2431f0e9793cac7f163e1c27149219d9be8b5d8dc96c23e29b59d7c5cdf08628de0b94e27b75718d6e5aeb39a5be3d57a6668929f05d8e3d56d40b99d1471b02172be04d14963053efd847c10a9c39a9c0384d455c2118c0e5534a1337dda94031f318074a6e2ad8f7d2505d7cc7b18ca84d265da81e027303f142f451ea855a31045634b3151aef8d45f660dafcb5f6820c38d3a9abed618872fb56d9218d1c104616d632fb5aa2fe619f958cfa733cd5b4263e8a099e4a65d3b95e55c269cda067a13656129ed5c26921463f4994fa3e2b1a76fa53dab898a1acbcd34086e47352af3ccfe263567984a087bca6e471ef2e7949959e13aadaf088c872f1178dbe2b09da2e04e5053280e0a0530497e5379bb5c6701c23e90a34fa43f974d1a8d3cbf2956272af9c472e171c3573395873ab173731e79a2c3e91b59492b8e6592651295f598f76e7ae0af980629b8e64ad2b7da2c35655b1efb9e5f83ccfca587da3b7ad) (k 10 15 0x2dc516c824914ac41eead894df0c299ed6455b25666b35873eb87176619e9426553da4afeb2581f97ec97246d4ad657aa246dd25715c484b03cac3d9624aba7007aa134ace286fc3490a12ed2aab8934b582a959b7868d294257d12e9ade24c380e5e73eb1274ed64331e484d29b48e3d6790e47e7d613fac72cf098e59f252c513e921ee7f399e1c76e3b73d8544d3e6d9295bc2825c733c92f6972a195a587098dbac3467fb5711cb22bfbcf6f1207c48eb8495e475bf38d2de05d79f0e36c039b8c79b91c842bbaf6e18f149d9f56ec100edbcf10e174ad88b74c785289a2b9ca268a65e7379bb5ca0e05a26e702afe9a30449597595d71ec8cec0e18b057cb5d8f24cb85c719683861a266951304d0f14c749095f7d4acd690e09b250e5896a80e16d184d6fba379256c946c25a56b8769096f3d20fa5b59361c5cd2d62d4b4383e97954a555b570eb928c4df88f23ce5935bc555b16a5eb125556c00f45c354e7f34b87170edbf4d5f3498e39928c3dc39d81ec939fdc39da32aabeb10f1c69f7e48b758f7accd4bc98a3dad55574a21dc8e75a9f38618761df39be674b25bc280d1f16f38f32dcf168f8077986f9c3b2d1e45a3e0356bcf9f58799d8ebad4f92c0b7c39ebb4ed636cc16916eb8706ee0fae0857d9cba1f16e98a2b1a81f44c7e1a2616f0b3c03245d6cd388dae1c0d96e3809c20da589f6fa9db64e9c2682eba261181c5aa266b4b5f6707c968e28ac670ec35bd2b333de67080e73f99c2a344e1c6a25fed66bc344b926fd1316aa9578d2cca3e1b143c8db4b0f8ace7172bd6c4b2587f2a0fb9de22b25f44d291451799d9452f1314f5e0ed826da5b587666f87ab4df3dbbbb9248dfda53fbb3e1d8cdbf7466dff31ed8a2add3b78353b39c3e0fe3ce6b41f96f436d2c3ece886d876c15b9e4b17fed9ee760f9ab89d3)) (k 10 14 0x6f85c09bbcbace592dde17878ef21dc9ceba4f8f6c35d7ee0e3fec26fbd0a3bc61970ea2dd3cf9c49450a662e157740abc57394b89392af00ee8150b32a84fbd170a2a8c13c502eae974601c5195a3ef144e1da4d274d04a6299ecba30a0094cae019746708065de9e6138bc07172e9562f778db0fb8c0e0c696a21f4a7cef67830acd6832b4aa2a2f815bc40e351ed78643d94d6a68ade2b46d9e8db3d921699ca4baf156624e3cf30afb4270e1190b696990e139ba977a0f0274721518f2383390a8e5e0e25473aee4b00ad1c819740f2b2584dec505581dadd0a667c4201db75497bd91f98f424ca0bed78ae3d5581b5c49e3d0ed45077a6dadc42d22ab479cbc041f36cf71e47962fee1e70e6f0f233d119be580a9e6c70e2e09a2e7ade43815871737e9abe6b378b66f0f1bde944b24f8131c26bd31d3f244fb2b0df0219a294ded7a6a3ef1bc37b5318b8691737d58782e256f962894e01d354224cb607d724cba317867c996eaccf799042dd59c61f20bd0821eb925e7b2e2a1eed3bc0a846b2d8157d5a30c7d66f9305326c917f59bd2cb6634c91d34b318f43c9466fa898c7928a25c9662b11e9d28f427dea31c93ecf58b649a1d6adc4f8a85b2663d6cf679a7e1cec23c98cacb91e1dc8b80bad394f82edb0c4fb3096a62e16bb1a9ed3d92de140f8b8e8c61f7a921c90bf40f8be547216e8c6210ea4b5085fa2a0ca52f995bae6a8de19378798ef5c6f45bf7a3f71e8fbc6f12f8a1705f41a267ede40a9c8b9bd7c177082e76188b75fa33af925464d9cbf7d3))) (br 124 (br 98 (br 154 (k 9 14 0x1c61d69921dcfec5482c3c908c7cfd4a0eedf7aa116480745aade21e497fec48e26074521d68ecc9ddc3deaa7c45f711d544fb078a53dd9baa0ff381e2d0b0f242699b226031d0192bcc56593d739c0eb5bcb2a90988cc8647a550adf61117dc73c97b02d56f1142993fbc81497bf3d7ca096c2b4ca3e6473df828172fb01e757e3d11c3f2d9049796df71199a1552942d120e894788f232f2df2d0aa94b612fcf33a32b6f9e6752b9d5d39142280ad6dbf1a7095a01daf7dc3d219604afd71b7ddd544c2bf3155982a4755bf128cbf6517feecac77df9e7974d1b524eafc487807115993f91336a2fb88b2fd4ed9b41fe744c31309be63d758a2b03db415c509835b03c73607934975506a909a23c507fb9626a265f8ac477b49ea7b0ed5f7d3806a94a1b6fc76afb84c2adfd908f7fecbf923d3abcc9519d6a598967018c814bf7b241f152cc0a07259be72fc534fa38140dfe07aa42d209345a336e6fd705ef666ce5497c06b7e79431f985bf316f898a815560f2a40f872d8a8f30641ed9520fdf16ca920bd708f4ace4912b4250b16aeb) (br 158 (k 9 15 0x6b0fa27d975ad0e21da67eba24c88e47b5975ec48d4161dc8e611f75bc54b388f0eee413bf36e89289cde7aea81ea90fc47dd6f11aa5a733552ce3334d1e1d2081ea98732de4cd34d1e8767ba2fec944a9ca647becfc4806a9aa3213bf552cf58f84e2a6f2e65491e32d4c3841d388f3ce1c479e70f79ba6695564827b592cbdd913873f1209a1fae8b5ced72e9cefc8209cfd74bf738709c7056b9a3dbc0a3ceaf6c2732019040b0ecf5f39a5a60cd64ce24f6b3a7fdb08cc34e28b7828f6f2fc653bb99fd8de378151ceeecc4dd047de5bc473dad3bece9dcc73238b53e0f8256b3d7d4018d9a0d4dd0298d740639851b07e7346334fce61467baf10fce671b9d9aa6e134ef6ed8ccb87876c78c6cd1040773709144101df6a6a80c8c8727c6b17db0f05d48247a2fd878a307aa4c827bad6cc7c6542aa4ea3ba7198f4e11d0b79541ba015bef27074ee61d3d8ac24659c7a76ccf875ad4a11c0e1226816593aa117fcad95ef164ee68265914cabf324ef44f22b30471845aaee7ae8acccb4e3d7e0bcc562ab311efc4a31ec27322436984e8b0f061162ce54b25209be6f5d14c29e01cb409c5660958e7e6009c8ac0e59098138bde0caa39bafb06cf42caaf72e197339b09cf7d73bc7ab4361e94bbcce9a3d8756cb994ec295527fbd4c1ecbb362e997109d1dc855b) (br 146 (k 10 18 0x38c4b2c9614962a4631e3296a401f3b780c06a909f5258b4192ea52846077996552131ed68faa3b5bcd77590b5f58ea3b553cac4667ddcc96060f9041de7258f8479e230cbd1f20891bc1f1267858712da475c92ba0c501b7814d040fbae87f5de88e8c4f512c0ec875680fcc27a4faf144bfd725e7a2b1693448f10992f1aee316852296a33294753d77a450a4520ffa457538c148ceed1e2b32c383d628304ace175e0866283226a953ab0712b7dc0a11c7c0ff9f23904b223cf09cfa3eeb83f0e247a0671e78f47dbc6ee3079791c71bd871571552130f78dbfa83e682aa1f1b01d907b7a24654a8251456b43d04c654a8575294f323183aad64b241ed8e8cb67a9a08ebf58a439cce0b959bc654a83ec1c8a2b5bef7911afcf345c709f6383023ccf5e2bae4a2d578e92dc71795fb871bd05f7250983b0375cb25a9471beb3c4ac341eaeb9c69695b799e39fd771bd09d9ef74666a092cb44bb2055a6262d54b89d2b1d4ea4958a6264a09f7eb44f24ac5e57ee12ad1d82d4bc4c4beb89585a9695b782d1df5ccf8b0e2d168b789d2b0ecb782948a27abcdeb7dcc814e32310721289ac9a6e15cd814f483fe8f49135784e41c0a1d597ab9b3b09518a614e3579bdead2958de47ea4bfdc5a965893bbdd3857e470e6b4bfda23cb978734b956777e6d2acef4975948f2c281b559d8f7e37b5a55957ee0bb4c78857413965bd064e83b6d508414a6b966c29df8b47cc95ab20e5fb89abf9cda8e36a845ae7549791c530b3d323d2899bc7e2622ad0ced032e8c0abaa898e3f3158d8075a3af99dbf5c5b44c13da38f1c049e13ceee0afae2b182138a0d6c4a257bcb129d4484a69f5132c2594df84fbcbc169d0bbaa9153fa1d5a97ee0b098baa94a49f7322be5e3fe5b8c53fb12f42df725e7bbf53a96a50765a945ad2bee651b392c97748c0c4b5319549ce120f904dab7c4c5407ea61ca94a23097683209e6536d21ea457b67392c7ca94ba60ecba472cf306360fd4823b92ffeb8c25fe7db66f6f51525d2096c9638429edd54d2be261296f89bb6378cdf1376e9580c15b9bf5c4b4a23eace14deeee264bd9deb85329dea5e2b14c9a256eb) (br 134 (k 9 16 0x164e32121cca35d7e67f45fad825673675a2fdc675f4e739f9c6b7b4321d9fa3b20e5a3e6dd2128ac130e3244892a6af6533eb85ae2671cccf19642f859073b2c841ccfe82430557c12dfb97d69db19db7f74921b0bb0ffa0aae9d9938c7324cbdfad273dc9f59114a6be6d59ed87ed399d6c9166e86be55b9632dd2d9face33b69b74a9f95564aab3a4ca67011f35c7f8c8772492ce55ede312556a629c2b095f183aad8e33ad6def0ceb5b7defc394f9a733c9289ff6402b72c3c116a89f64b74e94675e45d8a67ed96fb9a713e8ad8ef8b3cfa53e27056dd0b78267731a698982c5a9f156c189b4feb9611f96d7629a6aace94ca309e6f0de9ee44f6d5bed809c56d4f85b5369cbfa2299ea7841cffda645a452d4f083847afd6d50edc4c866c5e97db2428b267735e4390f6d59ed82b1cc56d595f0c7f04cee6b47372b1eb99dcf4e5909f51b6484f159db16bdd38275407e9c13b294739f8b5ccb25b75bc69c8c4f6de3f309fa709e2a2b8a5909ad83) (k 10 15 0x6d0e6070b4e6c2b12e20482c96d268d4134e22b698b7c4efe889f31dec9f0d3bcd5389ad7a1431d9b0bb759d432d6d43ad133abdd6957b7a73dccdfb38b22b05ae7a7ea2cf6c044d65db3dddcf4eb528abdb2dd613cd6f7d716403db1536f5f35b063a91c564f0c8b0617b1217b4094b2692435daf843292f62de8f625ac71328da8765a7b65625d4e4f0bef27bb596c7547f6318a6964ed384d38cf13026d6d3b2b4f8d3d84123374f73f0f696a662629a4a3d456dc41ed2d874e3f3b627c927c47f7ac27b5f6ce14f92f25ed6c9a144fa480b2467330e27828cac967a9aa4b277c9974a04c5fd387797d9b93afa85d3b4b1588eaa4d02b8ad896da7e36b8ad9cac131a695beb3dd6e85a962b1967f7bf0ebdd1f9cec74a054b5b169c2be134ce4bef294f7d40a0f5bd38ff12d6cc21c4faa32f3df624678501379872ea44deaa4ce517cce548a9a39dcf6cbe7e2a84ced97cb795dd17cce16f2b04eef50a9d06aac8d06af6ce15f2ead4a3d74f06112a0b05ed846422397eba71bb8839821304a89702f7db09f0271a7bdf5385cacbef456b60e28f33d1255164f11a588d2dc45a4aea4bfdd2f6836ab1074b2aa49ced0be1917dd07cfce6d6b5eb51e9efb49f0ecc8f426991fe9f5a1ede439f5bd5b54325e53c53da1e0eb5ec90a289ac9da59db5416b69f685ada20fce7b47288f649f6af1325aa08f49e3262669b9cfc7a7bfbd386759346d1da58256916a09445a96f4eef7412e714c04f649f87b24674ee37e35f6c7f8b0ad7ba71ec9136b7a92da1256d67664a8232193f1e67e24ad4b6db0e9c7bac9a12f3b77eb52de9db1ddc7a7e3ff4f25c4f60296190a0d8ec76ca72f6b7b5a96f6f39427de4be69fa944c1b59bc81ebe2b3682b523cddf64db797339c15aa7e6d541bad7db3823dd4aee8fc69f82e7eb825edb981d6836f))))) (br 94 (br 134 (k 8 13 0x69c421fedaa168fb8deb81ddfb7ea9a04f2b546f09f3ba3ccf3673ce18367ec616f187566765a3e1ed53463cad579dd170ec95612fcf74ace0abdd6c5fb7ea9a6fa8e56e8ef1536a51d9f86375cce753f5df30b7db191b0f02eb4bae4ab5b1ee32b0ea13f14245534bad9a72d0fc0eba5923d76c296a866b63659250bf9a317c952417b20a92850afc93d712a9d92d3f0e57c4a55dc5e17c045f4d1bc4803ee454aeacee9ee33757b84c242ece1eec67b8117872c8633d3487128b6d59a19489e59f16d79d38a89e866696a809df80b8b07a98a7b4f65c14dab32cfb7fb629c34f726d36e385b7ef4c72cfa9a7c913dcac234a23ea39f7d38e473ee39434a5b0990e3943631e45c3f16dd6f4f85) (k 10 15 0x1ae2e51979e8928ce1230b7a14f6bda49eb91c7b5ece3169277c4ce33cd47db84f53e1e8f575e6de66947a7b858b89f69dbc23a7d98a94492de6636c2cc62e77945e5bc2eca672591b9c9599be59f36508dcacb398e55cb0b80564656dae51b3ea653399d1155ec593c8a6fca135148d9caf0e7add1575f2ce72bc07aa366f46c69379199f50cd41e889e6f32a8cce4d53dc8cf72333507a2233787ba99359c92acba3fd65826bbc26583d524b3a895d65cbd981337838ddddc8e27b67b3eaf128fcefc07cabd3d5981324b786deace5f2c32b3361cf597b3a906bb7f846702774bad3ee2cea1da5ea40fe95df704cb660fcdf33939679badd6f7a1f377eb5c672f743ab3a823ab33139333865698f2ef51f1e62ea9be7566b68c4f8c84d92384f2c71bc9acc49f33852599898164b67bcdbc9a3dd7cb41793ea08de3d49f73bbb8897c22fe783b1feacee846dfd23ddc4eacee96ad84d25b3c27ff426cc09efc31e6e1aa1cf8b7229b7de6cf04e192e4b38bb50a2130e427a5c42a4270c4309dd0263861eb31eb7a77c2581c7377dc7bb9d3954873ae973ad9c25d616ccf4a4d789be6b66c27f59361c8721dbeb7a568927608feb0f7c3b12db7ab3dcb7ee88676da514b6d711eb6de7cc709a77a9f13e4821ec3db4f2c2f6f21c93fc3beb5bc7a13cdea6c719ae4b637ad7a9f3ccb65a6b3d1c7a82c4fd7e6e7d869d6de47ebf77d66f0cdebf32689772e32519eef633c916a494231f0a7c5b27ded24676fc36a0a618a727fb3cdc4cd648e15a55bce1a7cec378f29f084a70853ed73499be68e1bf77a83bbb950a46787f397722e0254436ba7afc14fb473dc93f32ef5972a9beb45abe2ffd8bf4ac79498f92763dde6eb2e7bbf23b9e263799e69eb0cf70e7f4bfd4959c24e552b3c1b72ee7add19e2e70b3c499e67c725fea93265f82e58427a56da9c22ea1b785d4ca22199febec6f7a3864a1e3a7d985)) (br 100 (k 9 15 0x19b360edce8207373db4384ecee8cf48d8bace589249d296148733bff30d617725b6a16c5b07545b1b096a817df5b6a2c551ac532d64996c5d9823b94993250cdefad850e448d6cd7f2c338918f7238fb162395e25ac7a2ecc6c1c53c9f0e2df4fed89ecdc9756da85d87921ce5dd3ce7bf19bed1cf319e1cce5dc86d66da0dd5b0bd518d47391c7b56fc48f316c1d50192fb46cd6184c85da8b06441eeaa9ac0c2d1c23fb3de70a5f9aaa864e149aa0bb5ba92b5161d4977da90f9448252088fd5189447eba44a3da3f5571ad9b750cfe8b67e3f759342ef5d632ce3da1890f46dfbace733bf0e1628ca32ef9949b7e2473934eae7df38418df03eae701e79771614b4a6f9753e93d7f770ade195c78c8d8b64ad44b54af5faa96bafd8f6a1cfab1e323c5bf55c1c4839bd138d803d47a95a82b81bd5b1ea5aa1140ad92956c7f5965dc7e914c9bdcf0e63c8763da8cdb7d3e4506b625891cd9b39de2738f5c2277c12e76f4a22ad8cdb2bcc2970b3eb157a0adc73c78921b5b7f50a7525b7c2c37943df126f994a4b5f8f1df18f97d56c0ecd68bf866719d19bc6712c366248b818cdbf5d5984e73007abf4cc062f0d6b53d918862ed46f19d9dff984986735a350af98b4fd8a176716926de026fae13d8a1ed8fcc73432958f8fa7fa4735a2e0c2499f63e5c07ce66a515c0c7d9d5f7) (k 10 18 0x2e86d2c0a9abb9341f9344fefc384ff0b7c0f48509c0fb555138b95417701de2df152ad581f6a4e0c75ca9c1c02269e85cbb817cab9130af4ac71558ac2ef12ac73c7f5038d4f40383ef965d0a97e76694b6a3861956fd3e3c5d49e66c53ef830acc3d2d1f6e83003ae8ac1cb0da1327830a1242c9a7996b8b52e85b2f22ac8acba04a28f2c51164bded536b5062e134db2f2e87ca723804539789b7f2c4bcf42aae4507541716b736ed9a4545f66c5581c2a3362eeb8ef0381f17ba057cfb1e875af1368cdda04ebb1fd5a84fb925b4b531ceba4c796f60c2b3f710cae2bbcd1413c89c3ef90e7e4b2edbe24b0f3769580c970c2e71817132c852eae38de8cd87c5d981e0b0fd4df37c5c6fd5350f53c2c543c80d583085de03558bc062c361d85e2ac262fcc3c4a0b9e40401d95f78022ece5835f4e1e45c9227d8e924fe563d171be07324d05c64337e96cc5352b13c5adf331473e744c1ca9c5195873c86b0f6e1dafdbf56130ba4150560c06b72d6a69c0107c66d07dff990e779f82b7e140f288fceb8accb8f01fc15d032fdce8aa4d0f1aa0c475525b303f54ed841342681bf1656788aacc0c0aab3b4496aa2385c2efdd05c3355e6d5c66ac8983971280f9d42f109a663d063305e260ace85e88d455660b8c22cbb8610ba841b1dcddff321c104f1037d1dba1cd0e74a22be7ee052cfaacbfdff30368e02d5f98e31b2adadd662598fe68e719eee6b04f6ac8f3ab5136b1b25c5ba0c55f9800d5987ce5c55f9a289f3376e898075613ba2ef04309a094803caf6f98b9dea04a4fda92161314e29d3d9e81345160ca563df5d15983a2c73a843b2859b56cc6c3ad345d3bee0bb3960261787288642efa03eb740e84c5d56a05c32174f9ab31e88f7e3d04c5ef82ea56198a5baac2674c70b06143f1df2c4dee2a2adefce75d405e83be6f8a80777a9ce6fba833680d413a133aeb37ce76657ba8ea75f410ad41513a2fe7a4489815c6026a526d805554f6ee0592f10c89a75665e77f826f80fdc6f82fd4a4f10ae9ba08dfeaf30c2f33a37efcd474470b85d04bcbcd9e3bc2c934ef33b92aa60d8368e17739e7555c3a7b877e6e084d501afc0696b085471a95614745c3a0eeac2f3b99d57e0aaeaaea825746cdf25183874ef4e7b06165d6a3)))) (br 125 (k 9 16 0x41042940fa47393f613524cecba974cf312b36ef51e7d5a4a5413a7edc7186d3e7e31efc969e67ed291a7e6351df5f65d2534a5887d5a7e6ae36c36b4fc987029eb6e3b3f43bd2366923cb37c8adfd22532a2b6f99ecfa635a7c8ba711c4f8a5ed2b38e30b4bbe1cdbda28a41f5bab610a5c21e2883a4096693d6e9e67b1f8cc01ed7cdb70d1dbd04df0d9bf7482499281f49c60a5578f9e5d17d61be876bf39d74bb91c27508d5f2d210afc9f713374ccd47b5c11c9dd5254e5c693b39c8f9a7e739ead7067c84d31898a6e229c32ee9ebf0a7b44f6b2e2788b449e33e1ed5347290ecdb5f9a6e71dafc099ce87ad3e354f2ee3cc2f365228f5cd470269279a4af89acd4a46a9e0bbf2ebcd1e5fdb904b752ff22dbdc63e28fa074ba401ad8fa972a036fb7b8434f6ba0865d2adf4c3f457b16ccc5b060b23c311cae240339f6167bac0838e6e1b890c25ad982dec1df772acd72fa572a38d7c5c166aac10fb0862cb896df4c7bc214e59777c0dbc19f63f4867216f81dfa23afc9f44c4f3dcd29eb54d084e7d6a63c198f1a7be66e1cecd6ba2ddc22937ebaa6b1ae1d8f37e93426b296d37dbc331d8f2c4d2ccf817acc7b8380fa147ea25ea86a1bec2af6f0cb71ccba3fb86d948c1cdb9724aeb4d0cec3533b73e8ec69b9f1ea4d865f1e945133b55883b4c168e5b8fc691dd84a61e784717729342bf34cbb9d8bb44ccf5d1dd841b563cf4c94b0b9cbf3ad) (br 119 (k 9 16 0x19933e7580c3e62a50186c29baf9ebaea84706b6799e6fa0303807656e96e5d79fb0d0185b06df209bf57a618d6df03f657bd1e6f922d129a3807550cb6ac327b727b186a8a70e5f692f6382fdb3e4c8cd8a7172acc9e65a13f77e240256de45ae21f96cbf31c950b6cac2be57be640b87c6296c8b559c97114ab3f7d3aa2b3d506697e96d54b46352a37f49f867cfb6e24df4df09b3de7ee1fb9ac9f35ae99359681769e934eeb3b7c2dba0d6c22d13cc2e71d69f358fcd717b6032d2bf254af45e56646bf304c7103a3edc875f3513dd66b1dbeacf14125b7b3dcb4c830cb1aa9e31e5d18cf59e5d4e6229deddb36b4cca79acbc81b5fb2eb5bdc94cad0674f73cdf6d5e553f18f3ce5d8d2f3df6e42d2682d7d33be3abe8b5d6e8334cd3f838614f05da756ceb62fce36fd59f867d54dafb6e5ffb862c6b35bddcd62fd4675109d32d34cf75a72b0ed81cb6c4d9a25afafc1c2d66c4bf3cf4a6df51f62d1ac0f5290dfbc9bbf5b73a9f4f75b5f565d5112991d6f296ce1b7ab92dd7f20ac673275d66f8bb8864698924ccde46399678a3d7122d32191540e7d120b95ee64c6699bb50469bd7ba2d065d69d116995b2abf4ea0df13b16e5b387a2e67ad33dc27bd75a7b3) (k 10 16 0x1e858ce04533d358119c338b3dd393e13f5815382c250d4af047a1cb89779c3c862d75d604a42b94fa6da79a8a380dea3901f33dd629c5fb1284712337469a232b634e2d9e286dfb29894580399dafa9281b711cea75f32bdee98755a8ed3f718ef6ddc5300b9fbc8e2a71a665e8b01e64f31d6afceb3ce18c67d0b5d8f4adca447cd0e68a18afdc3e5ebcf4d6e471214f2e2f686406f53a943a75871538ab1736a4dc50f48e2e62c1e643ce21e49dc98c7bd2ed139e4adbdc7c9bb8772f75cf3c7a1c07ae99e614fa757f51171e8a38b45b7b99b7e216d6bddd704ef9a1eb6ecc6c3e95dac7116f41d949c895692efbb4ea1ef471d1c12295f56673a1b691fdedc539e88f5e38a1ef8b1b12b58c4e227ed3a969c75dd0576d4f4b0c13d98116c2ba7d3c75d3b309c747962d9d53ccccd33f73abdc7a2402cc029e956e3378ce33d8fdea55bab9f216f3749a7b65a2d9ecf4485bcd4f00b3ebac09fd7345bf7028e1f74867e4b70f74e29dcf907b63e4414a5b3d8ffdf7c07efa9434fdf716f4c5048e6b64a31a5fdd692f39f09e22610708994130841c4f1132adcf97dddee54673de10a773e4fdbd45d50619c86e3a469df00e7d756703aa23fc8030fcc23d57c99fe63e2678a62d030279be7da3e9a3de55259e0b5ed51e6f9f7a6cf1a71b0794edd5c04fd9444bbef497a4a9ed1e6f9f68e69956b72382e6721f7f4fcc4a472e99f4e5897e71c48471b3904b4e3cd4ecf2b99530968fa70bfb02e3269f7c6899a64bf26dab0223b4c2b8910fa664022fe608ed3eba70b84cb34c97e71d98c73d3b1edc908ed85f3df5f234f1cb757009eed0b6051e5835d5c968e23b6a9852576d027b553cea7d218c9387b7a6994dbea7733d803c309ca89fb421d3ea29d2f0169c9efb54670b848732733f20b5a79f134f1cc843cf8f5098ae732f3a624024f21b9f578bf98bbf))))))))
set_option maxHeartbeats 0 in
private theorem tree2 : ClosedState 218 (0x2000000000000000000000000200000000000000000000000000000,0x1ff740000000000000000000000000) :=
 (br 103 (br 118 (br 90 (br 137 (k 10 21 0x6e47930bb86f6b867c256581db5cdf9db634c15215f10757c565821cc4275a664a94e6e5dd8c2136884bb893ca82a377360f7847731088ec11bbb8c1bdd12a33f6bbe96552f311431cdd4e45abac631be8e7de43821f3752e9ccbb853f3b5d8e899de04631cd1799cc637d966e00dd753185b117a638507904ef0579cf3ec6e62e9b888061e9063b5d5c2a72427406df37d5cb9c49e95d6336f7e9831db6255f47d72095653cc858c4900d943da799cc87bd285336f9c079d753eb904b9dd4ea608857c4213edaec63391a5eca6dc70107f7a38941b06fa894e9a430695ac2bfe6be24bc29a4bbb25a5f9b00695928e34bf37641b129d753e9262ed4d94608163f3b5edca403f4f5053d4d30a74af8879ed290a5cc435d9490977596334945cc5ad3d4373adb1cd7410ddacf9db8c701c951480339878e4bf63117f36b212e39777d3c8213eb9114441ee494285737030ec3043d4297d39c6821ca8db10b98daf5f48ad03c01871a5d8f44b8f248f782900fbd33db28b5db6c4de9b8f4e886ba7a3b9507487a9a5f403113018576b98baa12ed2c9d2e8839517748da452be8ce0607b69b88e45cfe469aa05925659e319f0a58d820dd42012938dbdf4b28614b987312b38dbf79ec6313c555c165d3706434a25e7a6f7643e72e089d23874f4dc295b8a3f26e10b4cef475b8dd3eb60256dec2157c803e6f94b5b3496e476d926b769633ccf4856fb0543ba5a677dbd911c173ce5ecab208bcc6ec6b732cbb5cf679dbd84082c63de4dc1c30dc964bbcf5058428e3e0f2f0337f307323a6017ca59bbdbbab25be417a45b08dae69f49b92c3cddd32582c6f54365d16d546852ef221334cba8e1607889bd1730dc1bc7925d550d99437bb1bd411510f16e45190d89d0dc8e162380cdca9b7ca88a2fbc4a376f7d1f1266e5b8aea26eb60b251e6ce8e19fe4deec224a113a5114d9d1c4746b29ba7cc71290837ca17b79249bbc79bbd9c04dc0263e9511d4ca43a1b31fbe2c327) (br 143 (k 10 19 0x34cbb2101db82a37bccf01db83a0e34033721a50ab45d84324dc3b9d0e84a5f918f0ed5db8d8472099511ff5b74ea90c7a444963ed24909dc22a910c85b4eebe221c521e950ee7b642ff882264974396c90ef54937cdd877866e1d2ecaa773708b36ff0573245643b80c8c9018092c30f018880ea8458e371d9218e163a2b064b0ee8140603315722174e831dc77992364c71dcc73263a50ee06180c0bfcdde4405e4485fa1485e0fe6ecbb0dcbb82d0ff437435a3198edaa6be919c372522114f82a0a51c6ff2b6085de97f911c8dd82dcf251b910a42c3552182f05ecdf14f86eb733e0a79ee12246dd08a37bc4bf21b2916bb69b9768f55b60308a7cab0d828a22f11e291bb00976441618f31dd1c9731b9cdeae9978167ea3d50fd472080f49de97e42db71b3e40e34c70228f545b129dfe7f4221162b47fadc238e3fc5830267cb13e45c3a160e36898aab5d6e6e12d1c718c258bde8e3492c5234dc5cbcb706ec723b6fbc031a69019f52fc8375cd86eab18ac353790c5cd6d535c7c5d378317418130b9100fa945171cef6421054e873f90a9b8b0810e8adbad8ae2891d318e451c6f760deec371d023a8efa43b9b8e830ea898116dbbca4098fe384a5861b9646bf9f06b9bdae21e9698df68789698457ef2ed8c223b85c0a3d5962512b365952a25178ab476992cb0e9a66b8b6128e163e05e24ac4b4ac67f1dce548b817e3b6c9d219fcc770903b98ead8f36cba9516c5e742c7c96aed1c922bad9d210ce7a8df3549148a8e3cd4aa29d3be9698b57617692b8e4784c303f8edb252f226431b442b6ba691e7a54aa29dce91458398868ad84914ee8ed317693f243961b4bf361d23b4c94d32392b6c476990d2cb018ee5d81c3d29e00fe6d82d20e8396091d1b0ce0634035d949f5242dbef823b46e2d2ab1b3d1c470b25e71221bbb0ddb4cf474f845126e1c44e781b897392c5d8cabcf470c6e7ab28989ee7e5c3e2fe492b70ee9264ac7c9f0d74f3716be73ccf1dc3e55aaa78b0611218da13228f06cda16b997dc48890970bd8f6c94a051e6ce3ba388e1733cc967daee1322031e664b3ed770991c9581dcc85c13226b8b5ea88ff23791e59babfb) (br 140 (k 9 17 0xa62971c81f20f26e92c15fe09f056e6d4a9ecc6f20597c30165c9706f9edd5c386ad4863732ac98c602b5e1f99c20a5e41e0a5e52618ac4959e143171c7792fb7dd03c147b26a2c33b85aef31909df2e59244d0c8abf748859e0bfc0a2d3efccb8ef1e652fb64e4735b74a2639dcf7261a52ca198e59e3bc94e433b83726df683e91da63b8c29b4437d2243708ffc70ab455bd12efaabda0bf2251ce9723a443cd4992a3efcf2345dd5bd156031a1dfe76835f487fbc694bc3c938e169ae2d29cd252a35d3d8c27dae4be5dcfb0a3693f8c37f1bd13dc629c9f27dd51fec9585e5d8e41e03ed4e1762812a85eabda4bcae1e9f966e0b78cb32fcc2af1f995496f3610c5445ab3dbf30b65d2924dc1b78eaa4824aeb7cea086e4b7973258be159b866d846373abe6ce1577db679aae92acb0f9dc2f9d73192a7892a54db793cddf9f8e1bb3c0c322aa81f64df9227b858f7936a48f6c956df1ed91a0a39965579b56c2591c756c210b95f2c2ab2352de86db9d55a12a78a5579c7018774e8fa31d51ef69761dfd85369d65f54237bdc887b415f43734c524c56a90797036e4b5540a468d8bf571e1f76bbc16de45b2ff649dd850e99ccdba93183a5e12e7565d4e21ed0213eb19765ee7c55b188992fda237b553c66ad7aa25ea9aa2a21bedbb119a73334e6e7c5084889d51fe1ff566b8ff4bc838d8f8b) (br 134 (k 9 15 0x2897c32a2b6084f6a9dc4528de4a3be51dbde2fad220851b8fcc1bb98b7f424b388adf33ccb796b603ebe44aa77369683f556c36a3aaa3f3b0ab8b46df37d0615b4396798d89e6c3bc39e6af5443f31b8aa5be6fd07d2d7c884b5faa7711adf0ff787357aa1bcb5ba56219b5bf54ee0cd55b36aa86cb488ef2dd4c4e8dc7e761020c4f828a4567063e5f83be1f326f85b462defd105ecfe60b7bf2464ba210f31124911a9507cd296e0e3d295385e4b8a44bad2970a629a95da490252014917954fd1f539dc7ec90464e91ef187c015b966ff22d8ee52b1dcdaf94b5b0774302927068dd16c474b93eea95291b45d29a244021db9605fe1677538f44b2286be4309ba3d305c61f0efe0e6cb5b0bfa43e2fcb3bc50fd4f9fb2e4b93cd7d2e30f83e4fcb3772043cbb29374485b74dc3131f6d91b7487c8c0d984ffdf9277115683fd6ed323125edb2114c27fefc9226d3cfbc495a2d77e385b8c28b3e036e38ec3146cda023129847c3816d8c407b72e1a5057286aa4b38e624491905672a87dccdc239ced10eb53e11d8b6d91be6137dff245faa446fd91ff24738d8f842da7a34ed0354ee36d58e746e3f31b6aea88c3eb4aa0933a3cb5b15) (k 10 17 0x34cf67b462c1203ed74f93cc41dd1848061d9da513d0af2e47da31dee1a49e9250f68de7b3263bd8f7a7db0d6de4922e9bc50ddc4d797a191ff476fc90cdba45721de487b7d84b0e58573705cc87725eb747e457378de646225da4bfdc35a4d0af6105dd928a91be9c6f3b85f25f5de68b0f4887861dc45478607a29bb919b0d2dd1442e1e0ca9c6ef62c5b8bf2e2451f22d156c9301e17f2bab74492157da3c53b84b74a32f0d28ee57677ae969174a58787be691bf4d9e471685b52f3b0ab8fd3b99e5ab623f9dd87b478a6f491695c58a871164f86e9e432ee66cb87f8b19b142fda3b9670a452d8de5b675133e18a92dfb19c246ede867b0bb68781f374508f57d8b727b06fee286e1e1b954c21bf6c1239d133fb17f20b03c17446d23b785b3d48e6246f1a733fb1616e9c3cdc540f11e88f62cdecef303cceb607859edbcdc961b25ece67a7c97be0ecfdb0c0c68aa3d011785427f1c4f81b734d9e3e4cedf66d0f82ab7962b836e23e4cecd99eafb4f7d896227d645b76015b929651fbe2a984b7b223ddcb095884fe68dd6e27d2811f0738ed3ad144c2e041bc7b2161874b813dbbd20bf2db6dc0505e88bac1c417d711f55c5d2fbee94713e1dc477d570e7e5e38637dda9403f552e882efa8e026e1eadcff71425620bed0293e456228bcd29cedc718eda9f129c82e97a7d1ccf63ec5a11fe92f5bdeaa1b25f2c0bbe0fe7b40c32a86ddecf04f9ef7e984f9ea37b0c4f7bc14621f1bdf4b8e1efae3df66e1dcf41e8ac778ba4c731cc8a62e09a305c14f77c0566d0d57ded92249be5bec28df31e48aec53e7bde490841fdf4a361e67a2e1b91e8fb28c39619aabef4f894e6e99a4966f7a585ff757f21b6a548604fd9ae7a721768791))))) (br 94 (br 143 (k 9 18 0x4447eacfef0b61ea9b714dde3e59678d632b4d63b8441a2e0b988ee26a87731e970bf5c9630b65c5ac62de79301e2526ba49a908fbe96771ff91fa44fdf33cc458862f339fe484ee7c9efcc2259fd6b6a4d2798bbde417c8f790863f311fdffa2a758f326b3ad0a31f6e19fab088ee33a39525fd65f9bb18635f1f977619131ac23eb8c89a9bb76413576d341fb5d67b6679543f6b9adb6ca9874cfdac459edd0766c35c1735b6b3ea463baa602e5574778618eeb4da212d983c6f31dd5366c35ce7752a758773a4251daa54a449932356dd43bfc9a683f6bd9f02f523ba5dd99e9f3712fba110ee7521789d6eb88c60d98fcf9b8f3edb0eea0e7a3ccded72ad5358c426b9f28dcf33cc7b40a1205e261dcc60b762fd84163ca9cf24b3d764cb130ef9533c77abe7b73b03ec6439605a16188b1a59340d8787a0fd61d872cd679c30a8f1bfe6590ffc886744659dc05115a490ec7d2e18dcc7729f9a9077861d0984f27f5b31c567c9f6f1cd64923ff375284d088b81afa6ac9d87ea43a220ffcbccee1e61e8f0c934f31705cce08bd07eb03ccd4810769af107faed607cb3b87c84cb64baca91342e447cbfc1e7766c07992a75952192685c8849911d79bc41e7752a522a75894d79e3a44f30d76d6f8eea9772cef6e2d8b68f0c934f317178f32db380b53accf05de9108e1614d63244efed5cf3e63144d1ec721f5965d21a3dd45abab61e319a57e37972aa58f8239487d56a659f07abdbd49f27caaed2aef82376872cee7cbf5b40fd1df07e58b81) (br 137 (k 10 16 0x3d530bd649124918c795587f2541f55e9b44eaf3230375279b392449ac8a98bbd65d8962799aea42f353acce3d22af41d9b0e9527eade5433d48156c27a85a761429763abe60bbb19a13c897f36051098ed7249c8782dd1ed93ebb7a5539cc6e459d80f12a931c88ff043b18ea81e3e2abd16ccd243e883e63051741d4e6398f0c1aef58e3d4b07bc1d5cc73d0eb8de0fdb0090ddb03d2d5f1f4a81e1ae041aeaef74d12e5e358d76da916eebd24cc6141dd6a2921ea605c1e7bdb0f6a52c1e3d4b07bc1c0be3e95045ee9aae3af981fac0f124922a6cd87aa654ab8ae4953222b94c48052cc70a17860b6f41e422a4154c1e8e11a99eeda2a54024bc72597752f48d09110f19c25181e221227d76cea64b0571808edb92dbd16cccf30dc90fa2a72924dd467136480ff59789b2c752dd1338b6ea9e924bc589fc70a18dce739d952bb2e5b16eaf6c97762d92f429f1796f3394e4bd1bc22d3d1016b3bcb56c29ca6053e51921e6e03c3b0ab623c8c432959ba9411bb21f380252940780948170217564fcca90b2a409563655f79652eaa6383c8604a7cc59ab0fcbea230b8a6142990bbc3e4db8ba25ce43ad81722550d89175552c48a70c262ec6896f267117ae623c2e07967cecaef900efd23dc844cf7624479bc63431711cde31078ce8c2ec6264c5d124347a52a4e637ea579931b8c7570b9143e7f311b74666e31a58a6143cb6dd86549b6e83bba14361b83f76585759098e4ae24de1da5ddf9b3f501e7bbebc888dc17863d67926d07b2ebe5b258fa9c7ca5bccbe1fd382627c5c2387f4e59f0988e2e29a7770ec16226799083f2c177b77701e245f24c45c8b96ff406eea35484d3aa32cfb4d176303f52232c088bb90a7b568fb) (br 134 (k 9 13 0x1d4de7535a511e5b2c9e26f4a55acf5baf4099250c134a1d6e9bb7892869758e323f7c4a3bd6b6140bde7d45bc30c66488f9da3b026b4b32f5a50a155f78ef331a12f7ae944ec28ce13d1eab3255d1aab68c55059218ea8282952a4b17d902f6393b427cef4b4af9db8e041ca542fb3b4d60bd0fbf25e8f5ea9577c11e5f79f5abb45bf53936c396041f167711a0a6b010772e47dae7b6111dc11ef02168ed6f5a7c4f89f7a35b1876e42346f796aded0d9907fbd27e5d90472cf9bbac1987227782adb31f32e2efc877f33b3693ef337c17ebf9ef0eed61437243c37d6c889297589f05553b92c487728877ac3eb60ed6d240df531d51e231ad1fe0a9c2d3bd6d3e05921f1f2a62dbd3cc0d5178363b17c92b21fd398f67d295c6bc707a7c15cd7aa1b25a7c0dbb1) (br 125 (k 9 15 0x5b0bc5df9876b6ce22709778e5513eabc114a99aa7290bde9522dd112e3c4a5b732a7afb18c3bb947d609f4f3ff84a90a74f6d54b39b4ee27cccdd4c27dc8af54d6cc5b76f5bc17723b1e0975b30ef76e0ea0ea72adb837daf4110723b9ed9c4df2ccdc33f5798ee05fcc772528b58eff2bb0b6a27e7dce763cf98cef1ea719dbe33a89351fd8b04bcdc532e47723787ab4b7ac5b174f9f227cecaea21704f85ef75ad13e516b0bb4acb91dc817dd2d5bf616d4952ba9470eb1c8b96c88de4a725ba2cc3c93678f3b766bbfa8714f0bc523acb2df77603ca43b99a2ee9f3f4cd14d54714d3fdb91e65ac636f9a3c43e685e2794cb1e68cde75677528f34f82cdc2ad8f4f5313e1e5204db52f085ce9f0a6e29e0ee09b8b1f6770c29d6ef6763e453ce6314c524f14c6be0b36f6c4ecbb82ba9db8a7084376e27b1948f4631bcd3cf837533d7b4f311bea60f087da9ceed70946c37d1e97bcca942766f99c9e2fb163c7821b72a896eb6c8755631422135919b62546de3cc729ef178760a772635cd8aee638e353ae6c53415c3d4e4f08fb63909b45df38a70bd2e3f79ecbc9) (k 9 15 0x6b1e70c6e2e43621bbdba963d9e8f5d75a338576de0a69ec90328c6e76727cdd8ba91188d534449a35d92eb1b89546196475a90cf9a3058f3970f37095777c92b5f25bba9f2c64be627686ebb248aec448eb74eb5249baf9a3671b1c45a1fc716942553bd6f82a70c9e89f022f0cb1c324f81b70ee31aacc89f17f64b679e8f7682f05ef784324f99e7bed8954ef5a9627cb6c7da049627c083bed5347d625f526d173d3d92dc4962bfbda7b7ac448c46d028d2e18b5f2798e731ad7b567c87090a99ca7cf319b6ad7a761dcba94c670bcc774f827d1ad9cbdef21846f5c8d873ed0c2ffb33434a5d1f961e27cb463f914cd61e2983f6831f9d6da377a766d2e98c31ed14d5cd8f6c62261f3ed8c86a83b896ea7cd2284c68c1fb4df232eb6def79ec1e66bd0dfa94a3c4958d4ec71b92446f157ec58122c1b27c1e4c6cf97acfed38deb7d48da030c1e899313e11c06acef47b3ad8e6eb7758a72adb84d0db69efb168c4f8440be40fa8552ba2d91eba0fd4f054e75b71b42610d8f6f98db0c27a864069d8937bdf611d8463577c8bd88b613edae6130ab93dbe613e04eeed0df50d7572635fb5f31e5d9772b215676ef978c80adbd0f0aec45fd63d6f1cd447c5f5d1ec3cdfacb8d))))) (br 92 (br 137 (k 9 17 0x87d45c6375499a7a2676f0c63cdd82f26015b14c08b19ae530dfb120d7f60f0612c094eab2b3833b7b18ce87d4431243170499dbe4c43d395c86236702b7b6dc14baebb2eb79f275c39c6a1d2b1d71d7bcaeb794ad0c209fab7d4db095220b99d7bb63054eb8416f2a40eecf22996baae5e510a3e6882aae1e1d7159b65e02f56c2bbd15c3c518d2b891a41dd8a229f3a4b8cc4c1e83aa2d8dd3b7c9806ae665b9e83c0e34655b426666fe3043572c86bb2eb7e9ea6e2dba91b2628bd05032097697976f40c848631891953cdd8155332a796d5b0b7d8546f26e61b9262e1d61e9549dde90ec63ab02272e67c239787901624bc298ea804973cbe87939eac73cb8bf56c7eedc585236e8446eb8ac6d07b996106854410d7d0db813cfb6804a4f251310f277b1f6d2448670deea1ed779a48c1412a21e53d4126da217cce8dd33b79d1260c24026df64451926663d90199845c80ecb3774f3e2d93779ec2177e394964e453639e9490701852459be711ae92ed380d2116cbb9966e8304652a52f7668b88ccde120b62a47ab9151ca31ca5b4db2f2891e1ddd0a7b620a71c2c23b4d22b34dd8304fc7012914c042edc6debed1c34a0d739f6c714e97b1c58c617c4a4534c1778d37d93f56a609a73ec86a206597609863ed29fb120114ce7dd10264c4f5b09f5db896f57d59d1805ec027b6312a0c7ec89ee8c6851ab26804f2dbd45c7549a7c0bcdb19d57cb4e7d9d598535711bba90a655b0708abfb0f47) (br 151 (k 9 15 0x198d828de46cb39f27c03630a16dce6323940a66b188c27a87711e71b0165c0bce026472a5571c956b406b19dc8d1e4555a39bb26de2ea899d0dbc8677ea4b05ea64681f261dfa8f242235955c4b308d706c646f180a63b5c0363971bb70e488465c318301dd66c0ef2eba0dc43070997597f87215aeeeb0c1b05e9763ca9768b2f423c4e536813077320985d5f29100f69e80f2c6e781eaa07ed036cf97e506c60b185049bc0b247a0b8f0361e0ba483c2cba9c0d92f3dcb2e07824575db7e5abd770281704c2c300b7821ab0f05f2a7c3931a1852184e532c906be549d2e34f370666bd527c2ac3c881e631bb42ec958ccd16b6f511f61730c63390f0a0d72139d4d9e1dcf9253e576be27367c929ae12ad3e57d766ebac7951c31a5f546d978d8c61dc268397e516bcbc979b42774586d73c85155e91aaa1431d503c6cda12de4765dc0f6dba3885cf2165c3daa1b0ec2e3d4e0f457cb571a4baac6f5dc75aa13634713978773aa341d5e54f0eb523e6f29795ff51a193333ad0a1545d8d2f25e172a38b) (br 123 (k 8 13 0xd8324c28062dd3e182e53c90b9e3319be429deb7833709e0898ca9c180649196715064180d9d4e1458b6338ce6233e792830cede1341d9b0b6e646e7b480d28a85aee734490a5549072ea72345f2d59076e0d853b78337da36990559c0da26d0a51197a36990f0b0cbb9c180a65456ca374060b0d28a2675b1b59c27d40ced7a0624478b46418975507610956b9851d3e3612f99dd1e81b3b79d) (br 95 (k 8 13 0x1f955c0cfd5e53731ccd0f2dcfa2177e52340a38e6b700b42b472d081c66b1ee0e7a2a74c70d7054b26b879086c21530dc33f6e1737aec09e4e085e0780f281e120187b6dc705e27203dcbbc379a29cc7f042a420a90c0db9d1947d6698484cd7255b37bc393a8d028e0e8ed8f31fdb7215cead8de06cd7600b2a7c2f23c337ea5910c5c772ab790d66df68d77ab2ec5e6e012c846ef2a388e620139ed82d47b7815215b892e8efd6c9d619d631c20f061d0318ac90bfc7884f29723913cc5f598c58e18ca76d9ba15d984a88281e02451c035131c8d90eecc6391bb3e6c238f5bca08ed07b29df8e656d32a781a78f7362546d63833358e16c2111b80c476809e5013bdb1c8158efb418db8eca77b6813bd61a5) (br 130 (k 9 17 0x7597924b8933267730ce15e2eab60ddd86397234748e4eb466bc4d32e5d96dcea9241dfad51bd687733dd82b08a516834e8cee6b63a91c60e471dcd0ed9b9e5d8efa49434c799e4b64255b5f10192e4abc4bb08a52ad450d6dcd4a81d7ac733ceba4940cb9762d4a5b7366f820ee5a1dfa81668151c8d00bd31c87616685cf0683750f69131c87613681e6854a338c968bae7222980c34a7e895e201250382bd2770aba2675b008cfb4efd4e948211d76b1e91e8fd319d11ef1e854a01b1c07691af73c5e5d96c7567aa3381b98151c14d66944ce23b9cc90879318f79ce72ad6f34ee19d6c7aeae770ee12bcdea7417378e0f4ad760b9bcb5768fd20ee7446d1033385cf0ee1ef7910881854a2a6d13eaac4433adb241b1890e485249de1b4f815281edc7016483655857d15c5d120ea8b0e967c117d31d5ed13e27ce8e7e37bc31fe27d0c7f89f4cf8b614f514d0d763aa3181767ea36041756cb488eed0fb7) (k 9 15 0xb6aaa72ec54062a8b8502ab8b422b6b3b6dc5d8b1caec1816161e791a07858513ebbca8e0d8dab610f6f78eca478ad222d21ac25272434f854a11128924c65476317128475b25ba5bb1b1008c62c162437932ea5061043793a90b674476609f1d773d6544ae0eae252b84acc4ab757a561be540e1291128d894ebc436dd253bf27706d1a2354e468ab98c41e0780d7306245718fe4707e4f1cd3b9d11a1dceed16c17909762d8b83dcf2a381657ca1b01bb4ae44123c4ee74b2871b6e0b622af4ac5a2d431d910dbc4721af94a8fdf195bd765d8dc5c3792e5061b878bbca31f682e6fca0c1b0f15dc1d3b83b9d0f0da489a19dce83ea03c07740f86de032187f58d19444eeea23954de4ea41724cc9792f8c9dc1bc90324c5ddbd1ce7712a3414bf0c18f2a8380948360a67eec1b06c14cf99421a0e02527381ba26025233e9f5a050db906ec831e53721ed32a38bb3c8dec6937517565e110149b0c2173a3418ce39060187d4660305862c8300eec31580a98f8244d7776e1994a52b430184e4286fa0a6a57821d155bd90581b90ebb4ea1d53b8faaa050dc5b911e15ddd618b886767d0ee3d673a00cee86be435a4bc76e428b3b486b46c499b816182ece1d8746fb4ef55bc6f076861458c6f90aec644107fd1d9685ca3d110507766b81e16471f554477243478b86e3924f91318d262b52b218eb2b707549cef4ee6bbbb67b7618d680c22f5f52efe9)))))) (br 98 (br 99 (k 7 12 0x3188fa6bef069f10ee762920b8d38cc47712a33a2d24c948d5afa59ef09cb3df560de87796ad92a30e9dcef1262569283da0153bc646648ada638599d6119908e5272b8bac0d298e0bbd22393b9acdc28bb2d33e23969df76527392852370397b6c096ee2911df49443ba98533fca59b16c540a851dc0cdf583eb1a50481ad00eaf9fde5) (br 84 (k 10 16 0x1e3352e24970fda08f3def24c6c84b4079cec55c71d676311c61cc7ba7f841d1e581e1da5ea4627722916eee07b360bd8dd23da4413f2cd729bcac515b1139599b45d68f09f96db744b4a6f2b25d64924e31eb6b32d1e25d6cd6cc12d724511366ebd11ebaa212d6c40c9c7824452b29d68c0f0a7681b6ddf6b923e81e1b1f661b54af042f0f7694d93b9d176be089cd1e635a398ef6417fbf1e29138963fc17f8635bce2ca3cc6592c9d9f5e86c779497cb43bbeed97037243bb31261324e31dd9be9c2121dbbca4e37d3b676c893e44d626398ad6dd0679f6d05e2efa6914735a36dc6be2d08f3ab6647b76523fc8e0794cf4c7f7b8d6c47bb3bc76b53e498a4770bee27f91dcfd82f4b8838871783b5a04d161ee8c7ef3d9766e48518ac85fef1d98f1e1430e471f1383e01f6cdfa20f8b972d76d0fb2f1e3fe5c1ddb6c7238fb37c100fb64b64ac93744767444b109dcf4154c1d16c8bc43bb35703a764fbd28850db92ab293a23c4cd5cee91300767b67e9eee6b75d4c2da4ff10eecd5cb22163b6bfd9b2902ba2325135d864d7b79b0cb5bf1a57c4c54991dc0e0b031d0156aa64fae6f8c8937064a4274fb7c03bbd2112eadcb08f5db08c41faee11a91f8a318bb479af1c2658284781dd873bab564845e3d3139c287611ee67d970fd483b4b9dce67dba0491cc32c35d10884c0f8dd9dd1ee70ee7d1210b6c963f79439f38e60b7dba5ae17941d49ca1d471f0c795c12a61c02b6cc6d4d3a2cbd037d382e7749231a83acb98148cef39486392013926e3be4acf0431ed49fb3bcc652e604ed0308a354becb89f0fa49c4cd2a6e5045da4c5112927bf) (br 69 (k 8 13 0x14b263c2a5987227611dfc48467cdbba118b119d18f3bd61a0ecb2582f58528c2938d741dc1453824b05ca92cee7040f8d259137c2a3e1c290684729e086edbbbde0689c92735def035520ee77fa584457dcb182f07763c84fa24ac3ad7c46eb3b720b11a38e541c2a8bafbe4c079dc1b2706d5648061e6e087f3eca938d8b1df551c3112012ad192c3d6c0dbbc3cca8a4e0f7810b3b9d1f1880c3b7b639e91920771f1b778784f312ee55ab4b85016480a505de1e6e5516dc4f432aacc39d5061ccb851619d53d8547026e8aab252b37e1e4a3cb2e60facfe9dc0f1de1eabdf0c41f0e47d611e8bf51ad9de7) (k 10 17 0xf870a8bb671943c0f592ceffa0903cef745861c8f0a8d6b492bb27fd24dd6311e06cef779c0ee273b8709c7bce2a0ee1318384d89814f4563e89e1eead8771cf521cf944b82b62a01e07ac771f3879ff446eb3d8935f38772489632348de72acec3b9f782b77415778ab3ef06e8ef970a8c17d0d0d6b6a91502e130de342f706e833f957ffa3e32aab1539587ba70fef3807aa758effa55bac60a85e305df41d8f195ef3bb843bbec9a390449277788f4b0507ad32b4103d259b71dd1567613dde70d6bb5b52126c24ffa13af817c9bac61adc2bfde970a6144f867c2551e0b83f5e5272591be8e4d646e11dfbe4c138512f0eea0fa0eb23f2f38738446e8fcb76037d85d5634719c138782991dc620f6d8b2f582029d89f8cc713ef4470f17c762763ac0aff10db87293bf1e7782a1b572cfd3f42a640d5da28c0d05223f41870685a8f155b11cb2771475c3dd0d794b357741bfbce2e863ad7e4b19d2106e2a7d08cc847991605373b00715075c61e2351e64dc9ce085423cec591c340ef0fc121d8f291c1973ea3858141e3b9bf780a91995b119dc5df9f3ae2d9dc2fceed70bcf3f2f0e6e0c6aa4bd9d8aa77f360deabdd58b4378797160854caa2c97ef47e70abe7358efdf543b9de6e172411471bddb18c65a0d3825f911dfbc0abdd543833e7c328f5b1dc5c9b982ebb04138e1ea44b87bbac87585c1161e0dd19c67d27f406d850e65e11482fbd1e77027d6733709ea423b92ed249caa92bb31ee7de771ec0d93ac77bac6032edcc4437cdc0f5dd043a9a870760754e0c3b9859f3eef326bbb43a3c0687789f9f2c9c1abe1fd3bf3870eba903e3bd616707bc7bd7ce77072763907ac73b48c9e9)))) (br 100 (br 95 (k 9 15 0x187fb2b4a8c594c244a081f07e7c60828ff6506bf2919a4414a2b89fe420318e5247291a55ea03bc86f675386f671109994ef6eae5f8449ebff9b1c8e2ced72fc776422d3870b3f5171459dbc77d208ad755be8cfd477b7da3070c79487dfecab4ea7514d71965ed8dd128871fca8871ffd2aa1c6f3315bb9a3f1655faba1575176e213e55b6e3ad90e4961c331b055d783894e485c4ba398701fe0aed9337838e4845c0a750290ae837f894e11fca709d42d5d3ac0637ed1b4c2041e3783f1e03378b43d946f07e3c5dcd03c84bba7c755b5632d50089f0f16bf0e5e08061e079bc09c396e8f85b2e974263ee62d92975bdf4ba8d65271db7b33ba37e5eb7e6e27ccd33e24e13b34c24237afd8eca0f2e929ae1130b6c27c3cbfc71d734bf1ff6e4da0f468d34a7f77e0fe56303f9465ca8c2da445b8d0a2b633f5cab6df8147) (k 10 15 0xf33fd895f4376786ecf7d33eade8238fb9f2a1b821733ea52394df867d60959bd7a44bf5b30f6ec7bad5c473d9ea5f9e03d2f2970a509e508f09630fb2e5d653b4a005f6dd9eb7b4d09f58f3996cd637ea678cfd51c47976b62d73b4ba519c1df6c13d7d7283590f5271a7acbbfc679770bb9d814d73972899cfd5f3833e69c94e129895ea7c85c6b6138370b2efcf2403ea1b6213b24cba55a4b859c7ac39fd7a427349bcbb85b2116dc6d74b9b8589f514c9c851dcdd0a0f272fa730737e8e69372700fb98b67f386ecf33da45b900e2323e1da49cec730af6e239b45b388e640fa7dec64ccbf57375b0af7e03ca67ed121cc7dcecf6f5b1a1dd2494fd5dd63a8f9b8be01feae8f8b1611607c5867d75e91cef4fa6933ea6e5d01c21d295c84219ba0e37c51982ecb26dd5cba4a75b71752e2173a758cd2541cca9be2926dc59a4a566719d3e6932e467661bc199dd9b9386f1f18cea4223c7bce1df57337012bb736b1f318e665d7d6dc37b5c398c671c4ff65d7d748256125d24fb740ff9f25f6825bdcc6f99c92fce63bda6fd69568d84439feb32ef50dc8ef10827301aff49a4e7741d82dac1e9ea5f81f6d98c9721f601f51604cfaea06dcf27e8c6b5d2e4f165f91b840a46e1d6017acb93d7e2f485f81da64d74dccd10ae8ce0a6967d51dc80abf49f611ca2e8a807ed96df5974baf12fc0e01c92fdcc54dc3f41a4db80382b95a2920503e1cd032d39d95d76cd1a15d1a2a0dcc597441cf67b22420e7d85b30e7d91fd1ce351f9ce70f8ea8e420f86d8fa38507f3eea76189daaf9c5599f0a76341c7c5b99765b32a3e05347d4e030491d9cd08081806ef5f50dfec732dabb58c7b42e4db837b380531324acca0b6b91e23dfebeba56d5)) (br 95 (k 9 15 0x75c784472161c8d023bd89644394ba0fe5d61890843955db4e3778876bed38ce5dfac28875d71013c76d8607f1f2dfa5026fc017d138ee44ca334694ee62edf81e15949c5d80e55dfd7588d650933df84e3b97efa455c5aeab7d7516489df6db91a6691089764a6b9091aca7b0a9ae1dc23454ab6c4557335284fe52ff1eefbc0f0fb1e1146e6b915d945120ecada446b718d09d447d53df81471e219556fd5d6810ab8a84a133dabbc4888e27c282a571e81220e6a72fbf662e81c017d5a05c8b74a0bbc52b0f03d7ea795eb1a6e1cac7073bab91b070b3c16ddd19877a5647fa704010f1e5566eb7ca872427308a50e6c1c0fa0ea70739bde4bc1334fd4a5207760eba94c7908ef4a3b11ee7362853da4f59f1c53e1dc256bab81de284b070a0feaea5052befd1c6d725036f0e078948844c1d561daad4af041160ea70bba1218a09251281b70d048dc3710edb398ded70211ee60dd3e5721d08ae664614c3a55a339440fa0ea712848059ccd55a9516a9f820775f52b0ee1a94d09c90b362876216683bc3a5291db27c3d565a6e0714c38eae88ae6e9f084e4460f6d895ed906f5446238aec5b6440f592d7a613959caf599c5713fcacbba7a204cdd98a9d) (k 10 16 0x5f896e97e19a5bac4870761c4f96f965e8f042cd471e297a55bb6c3e771614713e723b21077273443d84873bb710f7478a3d2878e0a52dc342ea52912f04ab09d569f5fdbc3a30cd299e4e042ae6694215b93896eb10ec1da3c2a94921b756ef3b6e2b956db2ac4e8f210f0c8f5d1efd3699b711f9e10c2643f051e154a8d6847a70a6746e1f61cf11e37774a3c479fbf1e2c16608a55147a718bd83dc25f88e8d4c3725119d7a9f2102c54cf83ca7cd76e513aeb4bc61e414daf0e199190a396b9983ad06d787371c1c8cfd7896bc3a5722fdc4ff03d1c0bd2f74d63c51a847e9d6f80e044268bfaf147a53357e3c50f2ee4df01c6b2112ef9119c4641cb7df7501ff6ec293163c8706cb8535677de0eb3877ac6bbb176ce86caff4d6382fdd79feb99e7133b0751e9c1dc33fc8e9f320bf6ba269f87134325fa7d99b878a1c843d32223290b3f58a9ad0cd3aea33f5e2013327443099c132461d1e956851cc14b0b428c0294d2fc9a7ea32704257b084e042705d0a3c23c3c128c23d1887fa5f19270643ce0a3b08102b9ef3a864e82bc3b9a3c7339e1c3a1a3071dab285180f1e75879370b5dfa08b7cf853c7566b1ba8467f3bbc0719e52735a1913fac351e142db5c1a69ba081bc3f9fbf2dd19156fc60dc07069900f8f0421e109bc3a3c9cecd0bf4d6be121f475c8f5f5849051c0853e024e1d80bedb876039a6841ea7c84db3b14c306d787182077204c2e5fb95b5bd026f763465471ad7cd744e8b76d8580800b6dde74cf34927db7627b7466018d0080758e6530157b7032cf34676e2c516651bf471ae1c2a558cd8706a3c5a2d478a99334ea0a8690d13a8c1891ca1e768dc016637c7ce65d80dbe547002e787df008f9d3b81a3def1eb8dac6e71b58dd3fa10dd2f284e3b3e3d71a7c543bd4d1c5a2eec2d5))))))) tree1) (br 118 (br 88 (br 149 (k 9 16 0x6359bf8a1318c764097f496990dd4c7e6aaa60b390cf7fcbdfc314f8d77973fe0b8ccb8bbf9ff1e4fff525721dc94c601ea7fd2e0d23f3ece84b2bf90ca712b933ec810f20f3a4e667c3ce8429fb60b99021b697d3e78b7d2ab422caae9f3ccf3181552553be86fe395fc3bd5532fe3af9d9392fe11f9d9c7812bd6a81b7b3e04aa76f7f2dcc619ff7b92b91cf93c30f19c4ce2bf798c63b4f531a67417189844bdb32c033cd9c15799b863a786de431b99e53a3c6f02c3d386e37dff5dcc88d0c1758bfdf37cf915b892f3131a9cea3c98fccf43e8f2ef37a7055f3a9b9e243f8b04a6c60b24f33d1e72f313d6f5fc03fe26bba7fa325c763c85e3f679824ee3a921d490a5fc4a13bae6c7fedc75f72e2575b21dc7525f896554b3ff3d9d6ccbe92b269f2155492bdc96f91d3ffe692c76b8b3de3cc18092db9656f54632cf78b20c06dca4373b3cc6f7c9de5d1e5fc757f9d08f7faec32a9b86e51b6176cb6e5bbc3cc4aa5d93dacb1b71ef6e4ae4a9393bc736fee799cf510cfab7b201c3639e525b8e7a929a73fdef3e5ca9015d0d9cf077975bf52a46dcb4bff063df4530d8814520597f67279c70f7fe3ce1aff2e0d6b7b64da1a9cff7263d7eff877095cbd1c872f073ca9e5fd827ca568d394c3621c99433ffec77ffe48b0f) (br 139 (k 10 18 0x2b9f21e59f0fac4673d8990cd3ce2b3e4f97bba3c1f234f34acc959cc38915c1a67fc99f0e770ee2ba3448ae8dd7d4278c831dcd3adce663d0fa44fb97f6f8793a54c68761ff94a1d87712a3e4ef5673cbc0f7f10ef9c3c87f4221fb92876cf3bbedae5aed24affb924be5543b8e9e4037dcf6d9245feaf3de643d5b71ff1a7b5cff5f55f61c8933ccdfcc7c950e9521c873c8aa1a19f9209e6ea079e7fe35b9f21ea9ce3381f5f3b723555e61dd0fce3fd54f2432ec38ee3cfbb997f00ef20926b2d501b299fccd66773e7b4bc2b1963c770de1dee787bb99f4ac3cb3e1f58aee721e78f27711ba71cc87b71f05687e7234f224d6031dffe556546db9ac75de6274f519c771a7cf0f2aae60c5d7313efc4c3eb98aa0ce6dc65d2aaf3ea1dd0e1dd0ee6d3ce2ae92ab9fb8ce321dc8dad92bfe246a19571e3be9c86f66f9e05dce657f0ff836f8b9ffecf37ddc4649d6799973c793e4779cee1e4923bce69f3c486e55468315cee2feae67122ab299fdaca4ebea0f3a4aa3cb998f55e7fbe95ca806736e79b98aac70973f73ccb2f90c95eabcdcda79cd255733c84f31d3e7847a1f9c87738f24121ca91f7bdb954aaf31f034f2095431f3952bbefbb9865686be652afddb8dddedf73c126fb9f01a570634e0c2635f2e2397a95abb99e6799f0fac1cc5647a1f9cd27908f52bd38df3c49561f21e790cf2770498e43aa993534e5744be86f89b2257dc43d591ad352469e48d0df2fca5e2607967dfd56ac7239b6c7bcbc15576e3e435533d564b117f9798d9d2be7c65d2657eb38b3948703bf4181ddf7c496419db04c3b3c69fc4fe267c5fd25fe378700ebe432d7ab7d09d6e790d7f1fe3a21830383e7d5fe36ac2d877e3e97ee749e467cb9a4ec3ff20dc245f066933ce16ab8be5a8df32e1bb49a4ff8aa387e63e74e7f8dc171931152fe697fc4864dea41e52e65ac283fc1be8fd1287a4e73eb9fbd5931bbaf27a19218cb89e8502e27c3bc8649a2ba5e7f8ddd3dc6fe191d9295f29e61937189e893a59f490b8533fdbbaf28c7f8519e65edeb3b796524f773d516e97aa13a5e1a48f6ce790c32573b9f239a32b892f243fd2d6ff3ef08e4dd416a37be9cf7ba0f127b5537126f73b11afc751a040f4b0c2f96fb1d51aed52ed919e4ebd3) (br 89 (k 8 15 0xd0824b2aade413d8ffbfa48caf62f5f0e02b64b41db2416f17c92cf3aeb448d0ad3b82e1ff7f495712df8afebc92d357e0e1d8c33fdcb8f3f75e7903bbd92b3e1cb437e938e5786337b3b584e2f7e21c9c8763936e231a683ab3588d5f170f20d8c7287a9f67995e0ae7bcc9ccf799dcab4317c5415aa17c57cc1857ef8561ea728d392bf84e3cad3cd7ce43e4c00edd7fda481dc0dfe31857714ea1f72e43b3da64e43b4de76f7f2dea87f9d0571c5f892f81ebb20bf8b99f43e617fac2fa196e7a8a95fec225c318eff07dfc0ad4c9870f221d1a504b3e7e5af8d7a124d4b94a2a5cac8c6a9b71f) (br 159 (k 8 13 0x39ea43393c9649373fc9d7ccbf9e4e459e72ccb21afe792c84f9b99d07735da7169ceb1183435da757f30e4e8e44eabeb2edc6b09622a47cc84e3173cb0ee13e70c0fbfce75f079b5e5c3bb6cf3b7f627ddb7b2d70f2d702e4dc22df00e0c7a931a07fb1923eb29717fb5de7c9fe472b22ff6e0ef9f21d3766accabf80f87864f2c0ec36272432709ed7234e44fe7cf294624f815944f810c265114fb1862289d4e2cfcbbfefe05dca4db279208b1492deffec3abf9acc404d61d6203a9a6b831869f09c0ff1092630ce99c92031ba70c4eafeffb39e07afcb74b89f24c8df7025209d3e4b030f0c1758db9487fc393c90f2935a218b90cc9ec4dfc4ad2ea970639f57ce684baf7024b6e2ac09293d9d3) (br 79 (k 9 16 0x3ba9b286f47a4dd408013b91e93a868620dbfcc39876538e1cb0a9b3eed9dce749f9955b64b79af9e64e6e064a71dcd72374f7f34f246332f55a34f7f9649b9cd397c8faf983be555643f38db050dcef262c26b9523be9fad557127db283ba3d563e1de4c11a3d6a34558107d475aa7e8f88dc9c6632ffaada91ed8cf6b3d65eb0a69e71b12bc6763ec32ea1702312599fd875d42e04f67bba85c0dfc972ff8f2532afe9f0eba86f29d9cbfb88ba48139b25c3a942721e3cf6bfd5a7c5a3aea9207257a9a2fe9f010aa054e5562736013135d7c433b127a48aac48d92a61d3388c38d923860c5a27e1c6810d727ca711b89ee38934aa1bde6c437127e34238d67f659578054e030a0964a5c4afeeffa73e6c1481b221d1e508b49c47a1ca6d707d4f0a4fac61ac8178d43dff1e5921ed725abfe227c27e1e1aa955db2ab6c875ff66f9e3781cdc93217c08af262ffba1c5c88c4be257ea68bff7a75d1202a7c6394ce0919cc84b02444b02ce2ea73d988082971b10dec728c4093bcdc47618229f57afd243a2dbfe305f283b44dc6138ee9dd40bdeb01d75775362525a79bafb5537d3) (k 10 15 0x271ddec1e7a5faad645fc9d5eb2e674315ffcdaac967a0f0a4dbf64103eaadb0c9e93b99b8bf87db6432725b5d9394a0eb6c62525fc9d674c43f9b63c43270c7e6d8fd27413fcdb1e1cca680c7696be27209ccdc63dc90c9d28a114cc5eca4bf93e9a9c59d4d156ac3e55b2ff0788756b22ac3479d7a40131963c8ff571f28f068f3ad28f62feff20f56436211faece98f620f5634e1b104f947cdc2718ac9cf56139b60ee5d9733a13fe6d560a57cdb139046db99b8db39592193a504ec41d86aabfd59adcef7674cd73e6d8f09c13e3f49d1fe34a1c82be273718f72274a1ed894887865a4fa6a7f3e4b3e58c3b9e43c9bf53260f2ab2e4962798f2964e798c72ec9ee926be3077931cfb8925cf9b27bb9e7d27492bfac964e65804c4f203cbfe5c877c90f2c7927bf88d277cc95717ca91f5925b9d69436d89fe315300b917e772abd04f9fb12fa54f7aee39fddf9e63234aafacffb6377714ca1219cf41ca1274b8be18f2a79c9cb8a4ac0fed81eff29f6011687b9539b9aeebf076196a4b112ced90a6c4aab2f4e7f302f7f2735c5fc9de609570c8c449d2c95463b2f4e79218d693eb7838c6551cfeca5897f0790f5a4e01ee6f3f72ea7d3b5c0c2c15589f27bf92e00cbd92fe02ddf420535e69a1d8d92bc8727bf80bd7874ce4fb15313efe1381872c5fe5c27dfc0338d9f03641ed92963d2f5e00d9f62fa1253ce89e920c3192f44362922ad0d255589d46a9897cf88ff57a86ffce09b4f27e1afe530c64e5fcdbab0de3b9526f1dc837f977f98f4bd795427c9c96db86c728a0f56af36c31d939d89657fab291e9f5cf2e0b89f8653957588dc42306d62d12871a092c98a357b392e57164a5c6fe0b89f8653b595e46e22bc1b584a1c68622411346af67052e253dffbcde9c8d21b38ce8dd65388695f2430263d2eb35ee23899c5721b8dff4e4690d9c028a27e1b894e2d46ebc958afbc95e032d1a31672aefe6bea686b29b22fec1559721856d756ff0db8618b6d68ae877caf9bfbcf)))))) (br 92 (br 143 (k 9 15 0x750f8c275b912190ec263b8d247c06b528f6cc2c01c731cde1857060b2bb3bf98e27ab9119809d53c2bd925dff1cb71fe4f24e843977f98879dc0898f0e5934a2337bb3cbcf70697938b309ccf7cf6ce490b573b8aea233fe4ae2bfeaf25a96cef43705fb99e17f207dfe6df60f8b0d077619bd078c7ad5519b57e99798e571d0ee4d83fd705cbc7cf77c96e29518dbea6e4acbf9cd9983d5fbe0eeaef905b6bf8e4ace739b3ffd886943b27c6640b6fd9e630f9b8255b7e55df128fbc49a0797588ee0aabc9a2197eeb37a457af8742c9cda165797c4e6c25ed83fbef15db7f709d2ebfaa8c6be4b8ffc890069b76c66554ddddc66ed9543e9b7839b96e18db9bb3c07ff710ee2587c1a6ce8277ae3e1bfb06f6baee58cf7eae055df64b2ef292cbfe09315aaa315929b71523bfb97da0565e3d4bfd8b6f0af6e5fffe6bb93e2b8f89d4c1bc19b9a6ff9e2033757f62ffd87cb76daac45f34cd3295fc675f712febb57af1ec48998267eec1dd27ed7c49cb8ae076f54b71b8f8b17) (br 145 (k 8 15 0x1e27f949b8e7ab14e79ceb22c4b12f04e7f76475631bcc6ebce75ef29d300dd42c7ecfb544b631d4dc74f24bcf290f868bfe757877492afd86373fbaaa134cb08cff6a15afc116be7b48a83ee7a0f64e75fa5813ec7c732587c84e926eba6142e7f612b079132f3c3bbdf494af9a629c4b8f54d141c3e95a64337b5c14f9dee12746e590fa52103cbeb9c546e2c9cea43b09d4d359635f0961aebe839a5ed84aba9a671c3b0829e3a3718c11090c190f6fb5f36b4c4a7bf786b4f70b92649bc4e3ef8625bafb8f129257cb4ef71d92718faf01b438e5933e1811a686e760abfd94897aff4e37a7ce7160c6aec1298b20d3fd9a11bd8c0a3b265911fcd8740eafa81aa31f42e315c25878e3e2342ae14c739f4a94ce743d08b1fb7) (br 149 (k 9 15 0x1188d425ae97630218c3bcbc0d91188ed727ce3ff82997dfa982c66c9bb22fc8f35c82c5859d74151bc992b9d088653815fc7b64d21bc992b914e3713ef2322df47be3c7ba3f7c865321811ee645e905c74de5302fdb33cc8b0e7d4e3acbbbec8146077bfe84c608fcd69c2fdb167355689813bc9ebf94cc37f6f67ce316bdfcbfe3cbf29530876bb1e95c85366589793253fe4b72a67f8e5ff1190c4d9073bdb96f2f3d0a65d9c7218592ceb98fba4d98f7fc472f267fd8f11f2e95c87821ae6d67edce429b8eded7538e338ed7b74f807a57218ed7b714ca55479bf155f453305c6c6305c76f64aa210a6a1108a12fb4d8ec9d40fcd72142c76fff1c819f6fbbff0171dc76e185540ab7ffce7a8979dc15ff03dca50128cdfff01a198f6fb7630498c318924cc6156f465dd48956e77cf1188e5e05518dd9ec629c613fd0c3c53853ccbfb) (br 153 (k 8 14 0x2dc6b8e6fe57bd38d7ea61eef9a68d7bf160f4eb902793df5f8b0bf7ae4bf53e705cc6270502e2f7c3a177e31966ac178edc44c3b829e81677053d35c7bbe0b9782c166b874062e5e1e8bdf478f4b75321aa8bbf6ee03ab74b7c080c778c39c3b9d739a298e95edefc0bef956fc5d9f21a48d7017a93d17be21be9c94c72bf8bbf09c031592dbf1e385077d4a1d0a1ab13dfec821532ae83875435e668d3cd3a10b1e69e6a572435d12e98736b89c038f309644a98f21b7962cdba5ce42abc4e7555f0c14b0766dd5ce719db974c62e55b1f2cbf49430ba602f3abc21e6857276c1dd6bc40ba6053a835fb7372f2710bf6e0dcaebf5e0cc717c055c883bcbd2d9e792f1cf56b3e97831cf67efc5fb) (br 139 (k 9 14 0x57b3de457b38e908aab2cffa63c6f97595a2a428ae7714c5efe1d72a6f972ffff5935c07a9c6e33804c82f8e57b706eeaf6e7f8081ea735c7c2d0a57884b5987f95c2e7709bf8a7199b8aaae0ef9537a4c5edc7c1c5985cee12a2256792ee60bdb8347cbc077cadae971a6e72700aee5dc1d4e0333d79ceca84f2613e3c13ebbd58675f5ae2739ff873f8e979de9353abe5c5402333203091dd5c662e1905c254cba04878ecf6e8c23c1848dc55062a833133fcbf86ecc5e4c32bf8659832bba8233d38373047760c03bb0bb3ba330bc31188c4979177bb3ef8f476d9ca6257a055e8ac48ab4469c4abcbcd09be577d1efa775b702056cf8a7e725f6e2e382a0ea705cffc31519cccdc8643672ed995c73e2f6f8f7e2ff3467ff9ff036d75910cee0b6e341ff8f4141b6bac8bfb3e9782dbb77a0e109f2725ffe886f2597c1c2569527bbe558e7bfb3e978a70ab9b17f67c672f05d2ac10ee12cf1d71df9c67977118ceae244777a8bfaf3d4974c7071b86ef1094ee1b8b9a7bb662ecc4c2eae23c4a3ff21899fe1735ddff868e4c4befedf2e01a8450868420f2aa85ce739432633b7cb9e4121fe641bc98b831eb3d7fb) (br 134 (k 8 12 0x18e7a3d1eb787ac7b2877ece1be4bfb6e43c25f6dcaca1df832ff05472a711a6f1eff446383cee05230783946d38e7f9defe1917e489b903c59c7bfd39dd690dd4bf4bc1e7734dbe5b316e27570eeccf4735425321267d304f8e678637ffe1f7fc921886ff5792f59f3ff4acb8ff4bcae3e10dcd9f18ee4aa876ea643afbf0181e0615a504eb746060f01a532f7219fe272adb88f69dd58f2e775381) (k 10 16 0xcea286e7bb08d9d447b07909766987fa55df1703df233a301ecad999930b3e2e4497a22cfddb3f519a181966e68a505cce0b9183fd8912ed763cc7d79ec960425817b878fb7025c7ec03b77b032e2c810d725de93e094367f62bcf0cd0bdfa1dd95e5902de1edf85dec48129b39a1f38cc247eb9a294096ebb9cd10d109013eefcf75e37dfd9fa97f2c8112d9c7a0ebc6721b30ffb25387969526d3e0fde7944ff39c172fecf6f7e14eddcf5e578790cce0b83efcbb662c3a75d432ec24a084d3330825360fdffdc4685f225765d11eabe70ce838a6524e2fd24676f81465fd9dbc98bb75d8f0cf7e9207a897fb177ee5c5f21fb938f7765fa48ad91241ef68c97dfb48c7dd349dfa87dcffc011ec9b221fb09f860526dc55dfc06065f3c00a8e903c0c347a964bc3d9b939ce74d8cc06838a0ee4fa2a4e2c9feccbf8e43e880d0c09569313677183848782fb9710c7883f608c3030224afcee0603052c9de1b3b74b8e0b3e4e72134e54d9c0bf2f72a6cc14dbdcd1bf2885c3c2fccd424e2fc3ea76e2ff49a7a92f4a29c0f978fb9027fc3e3ff7e6ef41c2ae6dfa98f4041582030114286140a1e3070917d55437f2e433790c283e971e43c6f1a6df79177a65f509f226fca4060a37811cec134f6c12f119b2c174cbf7f6fec1102172ec2ece3d09f96de4b17661765cf1ed9fe01f0ca4eaba96e4635ba61e8baffbaf371ceaa0fbc7b6cf39d559ebe75183cfa67398e73fbff9ecf7ff5f1a4c1f6183ed18df2f4ec866d963f3dff0445cff90839a87ffcebe67c40f4ba0e73a594e9d787d1bf38714a4224e83853932925d7e9938bf8797f67cbf83dfeb207d78773344278ad7ed8c63baf9cfa60fa51995e0f3c17333797f59060ffffb9717f24b20bf9f2534e4e38cc97b1efc29bc1d8f26fe02cb82f5e5d8eecc5e6fede377093cf92e385cbcb7df8c60b27d855e9a5c2f5e33c9378236ee92ce553d8b911bdf81b757))))))) (br 94 (br 124 (k 8 14 0x439dad0f7958b18c798ad0899ccd7e5828bbba5daf85ddd3b392effcaabb632ecba96e52e3c0a2fcbcf7a09a1e17335525dd837a3d950aba96e6884ffe84529fa011dc994863478058e01cb26b4f924d6804f6fccc9367bb0fe38f267eeea56947edff3b927048059372aade3d07993a3791a674f8ce28dd8df62ea98cfac2ecc2ea9b317ecd9eec1d874699aff5) (br 136 (k 8 15 0xa456171826d8cfa4c8d2661c12b3dd9c170dbb0758c464e0eb18bfe927d4d04ea7a22ac4dadc9f1c5b93a9c77f4310791c68d21e172fd1ef8c4728d9c4c98bb4784857adff4d2264c9c0a5cb1e279313f958c633f2b4780f118acdf26631324076c54a89f0113876a54a67bb953948bb6d9772e5d8eca463fdc7973ee8dd03d2c4b719cea6c44bb212d3fa10c9db152a52011cff73b33eedb60ee8b3e5ce40a490f4ba0e2c2047be9ccf4f9d92c16eca7d8f7236705c89998f3131c90c75bdcedb8922e29bd99edb5bb107d7af8058e13db6dc93ec283a2737e4db84eb7af7b6210e4f41c4393a4d7873446327d8785b9e111cca6cc9c2ddf1192337b9d4da5) (br 132 (k 9 15 0xbb2939439390f2c5af0e348bddb197636cc8c117729ba61fdcd2f91a11db9c68b4d673637bef8e5db0e7df4119438f7738d7c96b38c79a0b1b9b48692739b18afd61c8d49f23a2d3dd798d1d730e8638d1dfd197e4471b793a83cf96319fb51b8eb3dc2e0e7d82f6eeb9eea7b3e21e585775d8fa905fdc4ac888cc594cf964b3aa32bce7dc4ac5391acf1db73dd6e73eecf8699646eb96e31f64218fb53ed675f341089eb90cfed6f543d8d1d3e59d7c635a079bf04fe7c79d2e4275aaa7c874440e3943e909d6b3cda9cd22f31b5273d581e1de70edb88d6b180be9223a235a4eeb91a31633f51a63911df72fceacf674624c69a488e87908737a3dd8f73447a5fa33d85abc3e48e8a2762daf02f9c1e14e3b927df9317623d778f11ebb737aa21e3adb648af5f5d8e7bc39d0576f1f718cde2edff55397a31c2ca76ee513105f22b37c9c78d0576f116aedd727930bb39f7440f273c8677223454d3b684bf86f2a6b3a35cde4379d8dfa13dcdee7b618fdc95df491ddf5ba08bc47b9a37dd01e8f1cea57568bb1a49bf7dc75dbdc863fe4a31b524782123eebe7ebe4df23d29bac54bdf7e4c47b992c03d4bdc8c3a5) (k 10 17 0x331db08e7f4b4e0bdabc7c9d3346d89f2b0755e597b7b2cb2c4b77b0a1397cb4e43d1e05097616776b2337224b199b2d6a6cb2495a3ab346b9ba1617132ec9dd92f011766235d59e7ae2576f09cf6f439c392997e6f2378de46b4eba45d93fcb88b24e7a2aee25038155f27277c5d0942918b6ec4afd73a827f5baabbf044a07349a44acbf7cb4de4272efaa4dd9367ac935d9bc38b7f5e533cdf927b07bdda16193266f8d1cc8dcf08f8d4a73a499588df2d379119bec326ccc86f0a24b7dfc7b9edcd957a276790e2ffeaef546236b0e7acb1d59afe936e6bca00f549f75ece312a9ff739565c4e5f83dcd072fc1e52a706f0ae4638a49cdf737f5da6ce77fc4bd7c74a9cea72ec3b7fd7d54ff85f4affe9b41db6255d9ff739ce46e7c6df139e83afaacb853b040a9e97076c7e836f881e63e9a07cbd07723973b5dca727cdb7e53ee8d48e733c5ce0ddc39a7dcbb153457e261db32ed4accee0e5473a7a8f795dcf73b05ca7bf9ae345db385dae585172a71654af0433dc5445c648d4bd7ec654abb0f51db7b3e0b8038bea68739500fbaef4e11c38c1f732753a92ceef952887901da61dd518a2420a2fad9598f1ce3ca35d85e1ca9295852b7b0d5f50ebb4ece32a1a6717f712b5f17c7903479bb18f47dcd6661ad9d4b3a3439175d91baf83d6e955ce31965ed279c630373c5c18f8267d260998701a8c15b89c69655cd2872aee2fb385f021a2fd45133c972b12c099c5c304dbb3e12a67dc6b12b1e23afa4d30fc11d49a26d5ccaaff7671c54464ebac36eff41deb1b62ffefa412a8c07d598f63e08b76334fb8bfe927d4d3214aa97ec71d1c1bbadc9aeee88f72bdd88f59ad7911a47af4105c0dd70fcac72396bd0469176bb09aeee89a4cf1d16fa4db27b3e63cbb2712a67f4095908ec039ac4ad18ff879ff4756230bb184610dfb072ac42fc412b1b76267e257adf41b0fbafc99edac9235e8297645719bfd84ab4b18ff77295a36a43b4bf75f2584e969b00f5249f787146fcbbecbbaccd96e5291)))) (br 90 (br 84 (k 8 14 0x593c48d0ec32821c4e8394367cf8db59da6d08afe867434863d98e3b690d4efa2d30541cee08d9433b6e7e9827d0f81e038f0ee22018675b5c9261221ca0a4c885043bf9f01ec7870423f95364ff2318858f0be2db3b10fe7d275658442047db6cec343c6d71ef1df364b1216196587dc347e3c228dabb710e97b6ccba41ff961f193e78a23983f3e398efb406229b3e407d836106220efc108c5718724c0f1cfb2101f05fe11e640351f3e6f1cadf69e7ef36101848f761a2da6f731be24e3067ba32621ca0918d0425076dffc46ffc71afd5b4938ec57156d24f8e163f96a43b8461d1a2bc2d0623edb70c43936af6d8ea34af221a1a61e397610dfc223a170df49c16da7f11b61e11e5dd8f7dc77279) (k 10 17 0x522ee5e8f36c8673891e64c210b19c2dcc793f4cadb23cf3b83cb98e63c8b05c310f2d758e065cf1cb2478532c32db7149e79fa74883a7912ec222930e223eff73cee1a0793b8933be68b042439623fa2fc8453abf4c99d72391e4513cc316658f2772ac3bdae509b6838ff7b6dabcf62bd9aa579e7fe22e52ccb1e4b292579922313eb28f21ce38e55e9e032e18423c8739764c4e085515c893a054abf70c8a194bfd8919a43e913f23ebfe5d43733c8b0db061ce2ba4db3a3119c5c1c4631dcfb9a0c62cfeeab9c7b39b3c72890e32c06b89cc73ca80adc6590fc7fa0c03233118c05254e6e2b48aaf3a652ced5e431daca0ae27ae57c53a7b139612918d7b3e98634c50796562507b252433eb285247b491f3d78524373e395e4505cc273f13282590768f19d1b4b129710439a8a084d762ca02afec8e7af8b2e4f6ca0f3b164c55efa1560f8c5a8f9c317d73e38ab97b8f28c4b39a0be2526db13b0771a031117c791aa0e2cf39f4a4db286afde783227a68e29265cf5f1057254e099e2aff31c4d85728c7a23d93eec88a1e1ff1729380bfb65571cc4ee35fff1c1453216b4b05f2248d7fc5a678334c6d874e388b5956d060fc681f6f8aabea0825612a0abe8241f07956dbcb991a15179d3ecbc9a77cc9f224ff9c1cffab827cabe5cc1c9994cbf27b713b97f0e62a5fe2abdf43899c72bf297e1f143fff6ce2ea41d2200d3c04ec35d328b083731e374ee148527d4391328f108c0c76c2e2ab2ad8f2ad8f75f4c30ce932af2bf1739563b8722be36cb0bc4e7a0e2ef499c4455fb06e669933be7839b8d84ca584e6e2b493584ab738d1bc6f67091df486da6d9522439972a019c61c06bfe704ffc72ad1371a7fcbb5722eb842085f54e653b82ee7659263d579ec107773b2ad0e4874f5a9b7)) (br 100 (br 89 (k 9 16 0x97393f497e79b8a655fb6e32b71d78ce07a49bc2436d8275c1e541bb3b084ffb2626da14b9f8844c1e342263b429767614a3d63c4e13bae3d1b61f93a1ba319764109e1c26c88d048b071cce0e3ee85713418899d852894cacb8dbee838d6504d7e7d95af5f3f7717d54cd9c2560ddbc6f358deec1e54ca9a0b3b086f7a272bf1f7455a2613c3ac2084197fbf77fb26f118f630ee50721ebf3c609e2f3edac6be33598cec223735c8e7668d5f2c23bb430e9435b955660be732e0cccab1a09c1ecd9e6d4e1e287065d872b7d07d9a0adefd9a35d7072fc556340c2f8cbc1ecc842709da0d9552fc8dc84f0fbf26071ea496115c736f75c485f7eeb07ec22c2c7a9a1ede2c61f75eec73493187d9f0e07d98e6de1b83f6f0e7717f9711599bd8f7a2fe78e43fd36f6db923791599dd2ad1a9a772c24132561c87585a11d82787af63248b7873b8f9a75d111bcdfdbacca973ba51a172aa5516f0eaacf36a71cadc7c33e1f5519be7c94d09ddc9fb0fbf27a4498b00776121c836f9363c5516b2e6f4c70f6df262fa5da738de6871f2639a51744af0f7dd9167ded03cf71c03e4f7dec5c904ba77cd2ce22695f87d99dc5fec246c390e57b333af821686c8776dadcf15) (br 84 (k 10 20 0x8d8a27da75d83190c8eecc33d39a4ee6922ae63c789da5f3c3d07b9f2c98a7c270f9779b7f8e4686e37e4a8e38af9e443751ba01cb4e0fc9dc5922f93307f7c872f87cef585af93b9f3ac15176a564207007f9b3595361c891a8b778991a1f2eb98ec17d67911471ee8072d31fe4ee6128201c5bce7f803992d338d229fe3c4062b3d944eee47b4d2b10634f6c70ae0dc4d0bfc1093e5bcd84e707cb63403849442636a091a2ed9a340e43a35680fe6f2e61c74be47f8ff2aee07456677048eb98f78833d9ef1e8dd39cff0cdf634066651713fc3ea8fb0cb89fecb79b0944ff738ab7d0fc68135e15a823045ba17cde5cc927b3de3d1ba033493a8b3f59f27f9c466f9ca77d2a23695878b4c68f92143de6c205afe6424e716c6e9c15aec8d13505cc7cf3964c76794ee2fe1cff3e79cf79758cc78dddde2636c4e2fee63bab84f8e2f9f43e335fe6807679dbae0b5cc27b0e9cc7dd1dde234f612caddcc7760987cf98e5fae8e6bad60c4406ba22cdc39765910f74871f01afefa4e0fcbe3924b4971fd7f20ef8e3bb98fedbe3ff59ad74ff6535a5cd794ffa57c4c3aeb12bf5c65513ff1e2b31684438c0e4efa595bce0c44a2913d7666119a28eee21ddac672aba6c16ba2ffa4cab5c46bf5c55df82cc69dad6ae830a22ee87a6fa78d6f0670f6118f7898f6861ee83061c187fb2eb09efd9a340e5076783ee748d676283b6c3bcb8ffcc99f2d25b85fd9db9cb8c39646b36f42e56f7467db9cc685861d1ae48db7cd1ad75a7a9f56e2ffa73e5c5af6e278b00adb5bad2fb110e7d2d67fb970fbb886c9ded) (k 10 15 0xd61bf50a3ef5ac8538eeae75d76e3e5d8a77d0261d2e3fd94599a6547eb3b8c5ac6d9559537b9b4adc5c9348c7dbc93e85263d2f6e36d6e973701f9ad2b7d677630cee8ee2a9a7616e625d2b1d8dfa10ff6da5cdc2f34730ecee11fa11debd252b118f8a41f295e3c4661870c7e6c163f540b1fca3dabd19945cbdbf51958ad71648734b5c7fb2b1084638746d9291b604ab436e30c381626371f9eb42fd9b870a518b5bcbf66555f8b0ee6f0065d6769652e2f4847acc78df2e2edc6f34f6cbf6d8de662cdc2096748be3b0565f906dc593bd22c5f1d8aacd7477a45d936fac1dbd1dc67d4de4cfd5b90e079dcbb452749a102ba107e934db8b1a65c0f87334db34998bea6e3ee432baeb4fdd27eb190f262ec850fd4ba04aff1c71c8047e58429759f57845fe1e4b127fc5e7f1c4f8ca499878b252afcba4666549a7ccb2417651fb7d65d65330dfdb33721bc199dd976c619dc8ccca0eee4c625b810a0eb53e321e5b98842b3effca3e6e651cfa8394d94b7283c4c7f96f972a6f2e9972a5bb7f51cd41cd20f65af2ecccdc1746b2dbc98b2fe15ea602420ec075f2afac3cb141d8f55c39fb1b6e2ff0efe231eab87b7c712f7669bf8e369bfa481796d6cd7c4f315b973c9c06bf03bb30303877f993045e2be01c13f1c3dd0e45324775a11f507c9cbf3392333b975c61dc5f12b7181c5af24775a0be479522439bc182559f5d76e02a25d70c84b5c38ee09df54ac0f9f62dae335d3b07c57cf82a3303954fa87f91d743c6c98af7b66de1dc3be95175ae1c6677ca8d664735d87199dfcf82a0add7018076664779319b7e69e7c8d931260fa89d246677b71607d262cbb557a1cd748793538e52eb5debe9fa5f99ad3b86ff603bb02c856ecfa832e41beee503f0e0eeccc9cdc19870a964e218c97a056cd5833590e1ddad7c2a1cd1877f6d726071ee4e3598ab3048f87188c5183b628f5f225ae59cd0f446cd88cec94adcfe7))) (k 10 15 0x9c6b73161a49ddf760bc980f933a10813e6830bc38efcf6912f2a29cd47827cdba5d87d2e5f0c7a3f35a5cc9eb221b74dd0e99acf979312c7c3913eb03cee687427d61d3ce92ab2bbc4f9ebe2418e9583e410d0edce1f4b88f0d9339c1fb0aaff4b29701bce4e3dbfdce9316e6154bfe793720e43fdcb804a0e1e4e0f79cff931fe1a5939dff2e39d1e26ff49ce82a7bfd5d0762e7fc98973f5c172a711afc55ef9c5e69260edc45399478292739fd1c92623d9ba0ef60ed1efd29d6778f61b262c1e4376e905988bf8e94d9050dff9e5c69bf815cab4290ab997ffd27cf3b822be19fb633b32e9eef62609d459e1a8da26193997e95873dd72410e72e7217cc9993c3eb17e527d11e3e03ce7bff6172e0cad332707cbfe70587cbfe7ba7b73feb93b82a5a16127d6939cfe80fb94f83bcbfbba19cc8c52fdaf891b63f4eeba2d5e07eeb90abfd061e9048fbb2e289e835f1c6c702af0b125429eef19cffb7e21c53ce63058fe527bb3703bb6d647c46d58cd3fc85ce777d0262abcbb371ac1de1d4f41c6e1f6bf4a8c250435c522c98724be974a0f0e8d651f018ef67cf974bb610478dc1bd87f4c79484cd36ee8f88f1c48575f42263896b0884b5f3cd92466e20fe53fe839ac26bc6f0e9b270ca4db1308739b12d729a03c38893d99282ef221ff0e07e53da4c6eb478cae6d610e8df3ee63191308c6736bef12cc6e6d7b407dfe0fe5ab31c9835f3d975e95ef61e1ac77665d1deec5acf797f07d4e335d876feff579ac42cd63b3fd84e3bd94d8cf6d81473fb3bb043f265903c479e59fef6cba5)))))) (br 120 (br 121 (br 90 (k 9 16 0x1be961d25bdb7fe8e727f912d8ccd14ff11ef4a5a87a89652f6b71bff4473788e1747a84ff2238e859f8e0eb77e96139ea13fc83ec787492b3e459fb9f0e08a5bff406d84e7a8fd4fe6c238f9b6349d87ce44ff2548e5bc6d8bf2c8fe8d3ceaa19a2809125d131f4a94d1fa843dade11c8c51b74a9b5cf9b54ce9fd0703423d1eaf90c7ffb3c5f3b0e25af8356e8e4423a3378472314b71c8ef1ce9fb0438aa9156e8e2ddb623cb788db694bfd223913fc8d255cb47ea378472314b721cb049db4371c73a7e9e0f87f2c4b5f139f27e4b3a8fa384e2dcc22feaf89c8a7c9d3fd23e6f4ec7494a22af8344d97e2a2841a278bfa13f5ff8f30fcb0b6255822d9f80c072c0aabf9f5b7ca11c1a7223812191c5be81bce1d13837289e15d1576b79446cf2291ad81b7ef) (k 10 17 0x23f5ca052cc8a30cf28ffc93ff948dd8ffb3c88cd4f0bfd01aeaa11f5ef3749b42c1233338b2ee67bae7bcd5ade7780c18edd3cd38b07da57cc72b8953c5717fa15d986fa4abdba78ae2fae50cea4661a13f2ab910c10faf97e2a0defbb025dfbe0abbc691fbe94263dba5f54f39d2c23cb7a15d7c4d95c541b8e4469cdcbf150549c7e0325abaf83e332bf50dca74df1c874548a32a44786e57462a15ceaef482aa97799a04abc42b6ed32e0fb3cfd68a566994d9734f048c478a8026ee4cda9054ffa857ef3db33d8b3353c35bfccca693f1689e0c2ba7910d0454bd45acdbc4339148f5571c8ce2b915fd2778b74f221b761dfbe7e6f99e88beef228c1536a5393bf7cd296ef34834fd3c62348915d3f1cd0a5bd220b15d157fde693f04dc395fa8ffd2be4b5f86e53ab611d68248e33568b1f36afd94668e328f957ed7e2f9c328b1bb789b7b00e670937667501d5d28295a3c128918a99a335de2a8ce9440ae69cd362c3b11fa87c63ce6ee449b3c6f03a7874d08dc824be7864b66f85dd70dc0fa49448da746f020ebdd09b79c3b97bc36f39eb93794e9a45c59f8f5ec1d37faeed9774432193a6f371db52a3715329bcd22e7e0bb2fb16510ef6c66f9f0ec9b3632f9f1fededa6e6381fd0a5f9d94545598f38765948cd9b4cadfa08f52c534c7db31ed42cd394b25bd8f64294f7d4ed3c23a5df4da17ce0a5cda72f786821ca650f87366cde73a651e7f28f87e3999789f9f15dbc734df38b02f9cba960be7c7cf152a279f66f8265371f83f10b8a5ca25fb3e70ee54da527f9)) (br 124 (k 10 16 0x12e0616217a4e918df27e917454a20ffbf7f4a31759855a6edc83a5a7e2ef4812a52165562b7bc3a77ef9a47274b53c6933bbcbd6dc0b3a2d066fc6a2d99b4c4e81674fd4c061967443d8a0c2d2a7e1e65e38df9d4f0180eec0b8a5acc290f9dca1a3c427df196dfa8b7395b21c4d87d2c7e1a7ff4c321dd7b6656674682d36e6ff782c4e79348ff0b0d3bcff0b27cb762abd9f81513adfbcef3fdf4621bd949ee5c2c5de92efa99a18c0ecdaa31e711bd9fe172eb6dc0bbb0ff0b8662975a4e3f47eb4270b23d21a1bf4bf388e4c545fa31c45f572390e22eec4f0bf63342e1595b6184e16cc35bfcc2d8a5fdd84f21f7d68bfdf0b467e09e4d21efad0bbdff312f9ab6fc09055bb4021639d6cb96ed25bd59b7803f50583629d4b5bc7b977509d3c38fe9bcfd26bcccc5dde5a9097635a1d87fcbd54a189487b60ad05ddcbf38f67e8c8b973d9499a0497766a56d8f8644f7f84f2d9843785094f8ae658838b2ef89f61bfd8b3f07696038062b151b697d5981eae177149d0e8c46f16cdf42bfb0e9905473fb2936d2ecc7c6f0c9d11d94f6525d6d9765d9ad142ca7f8db19cbfb0ec255563495bd0951f6ae5c07f5e53fdb60ece7fd1933e23bea845dd8690e778cced1c3b971db0ab35d82bbf7462c785230b1f0e2311948eee8ef3b1488f351c466d8745cbf511e06a843baa05f51dcb97607ef99a3862ccd6d26e6c8e8ad70dee22ee9e4c9599583087cb8e230c381e0a66378838b28999bdbe26e805df0f4b471f3b6334666848c59dae0514215cd37c4d128b4a944a3c4c63a57cf8e276c83a6c716f17cee43adf1fe62316f230c77cca74cad1d43f750e2ff7c74c8cebf278083ae22fb6e42781650c80c741fca92a137fa1d653392a2eec13d8e38ff0239f25458d2ab72b327f9) (br 91 (k 9 15 0x1a488bf4fea7b9f89e0f5fbfe3dc8a5c7002be7f9105feab5ee9e3f7de8a39a4056f5bac8d0cf153c1fc6d103ecea27b3d993dd1bb04dddfe8a6645c5a7f85c8ecfe40ee1dce695305a18d1f2fe389ffa54fd5bebbcb81f698dff93dbc58f9666f11a6fd2ac111a45f26f5311c2f423dc88491d3d887b97bf3bd883fd364bfbcdd67797f9a74d6516623fbc6224ef28b309151fa3926fd1cd7c4fd19091507cfc1c5cf8faffd8b3a97c752235c9bdfcb317ed42d5347120b51aa67e6f17523becf866c73c9dfbe18b38c56bb3a25fa9a381e516f92f53bf0a6ccdfef62d4054c8efd279d388a791fa98b067657fa195915f1bf14ce23c34c9d5b0cef77e37be6cf3e6f60bbd88ef26c79d38791fa99bc59ceaa1c58397c8bfa3e7e8795f6274639e43cbbe8829f91fa7ff36ef31cf2a68fee6905734668a8d536f65fc26d7c2dde74fd4c3a093f0c51c77bf7c6a07e48215f77df989d3bf5911ecc5a867d27116137d4b75b7f9a30d2751a05c6d497f6f9be4f3be637d188f144b53279df73f11a5dd10ea79fa7ea38e874631b0e399e3a77d6c12addf19a7f9f782d713316f70cc58b758c5edaf9b782a19a35d8254ea374867c24318d37d988f1427b7d89dc7f73cc3) (k 10 18 0xf71a7ba347b8d5dcbe51a401d29a89eff6d94403a9815ff2e3b667c5fe6d81edc5a00b50393c69f89eca13805965d4c7b9f89ccd9733415ef6eff3f4db2fedbc2ffe8d7a8fc0fe9a2907fd94e2a91218caa9f94f6b80d6848803c68075a7e16ca6f5ed8aa46a99efec89a17e8cfa9d7de55f08e7e6f0d7569e1f7fc8e45ff6e2fc5dc610faa824165340d468deb7b6034897f957c0d5dd15307e5a9e6b67c7b611655f234661b47d85b330d3fe053f8d014fd94deb5ff2e24c68d5691a6f249117ed4aec7cbfa034b5366f9705f4aaed66bd49e285fd261cb6345fc13b8c38d1e777d53c667e8863e7f1b44668a3dfe8978bbda19fc681f69edc455a2bf9fe9e7d6ef2839991cff65cf3e5fc4f7d4d9384f8705ccd69f4ec03d4e5da6c662a39e5fde68cd7695a47fe45fcbb3eebbd596e86bb06dddd8436eee1ce77d2dd2a7e8b4fb6faef2e0e31b0c57bf8f3b7bb4f015bfc39fb764b9aff47eb7fe3d078e7ca619fca4e1ffa13ff95b6169ddcd38f337f65c055afd0cf9efe7b342ff8db71f6f161f4ecf937b28f8c63d9a982d0e953d9aa780abde9f737d29d568b4ff29d8d0a532a38fb6cd6064cf29d866e7ce8e1d814bf67ced4226fcf290df8d3f2372867ee279b3dd3e34881a5a70712561fbafbb7db8a2d58e21b553278eacd0f293b11cf2e0f9426d9cf2fc10a6db39e5fd8f69753293d86a62527b6df5115ef9dff97a225c2b5f01f2e73b3d88071af5b76614fb910c56fee3ded121e76f7f338b6f1a91af316c16dab3ecf8d54d95f7847011dd2cff733c491af31beb615f79ced3a49456c3abe0eddf54be77ad8ac923e3ee23b3c4a85881d0ad6fbc356081e6a3e235657ee11f4b3c488d5f182531e7ddfe6b679afb6d843a2db7e34e9b02bf9f22da84f35f7f99e096bee5c03401df656b7de3a813516b7d6d361d9eda8916b8135189dfbdb8a116e5c193af707c1f6d9420fcbfce9c2dcb8641787a68357a2d71325fc31f36c91a1573cc55f37f53368e27cf9dfdbc59f9de0b05b53c9d47f858ff0b73e11751fa9fcd9c1451fcbd497e9202bf8792ff2eff312fcc43b257f53136ef389bbc929b73e0fa99bc5fc97f1fe63be313fc886716de691a5ee3cff134f3e3a587eefb73dc3ebf07e3e2c86c5aa9f993a3)))) (br 124 (br 94 (br 148 (k 9 15 0x17584bde7cc3597671203c8e5e28663471348643488221a4d170c862ceba25980f1bdb6ff19f6b8dea637868761da84930d293e4d43787a597f6350d45ee92e1e2c630ee4c4784ad74ac6a82a3839b2c75c356f0bd842227d87dfe91a22230b88d1baec223237d99baebe68237808aee4f3410aee4ff61c5bfb64b1ab7b3ba36a3c2a75056547bea2a11f7a3c4ffa11f8f11e4e69eb74f223c2a13bdfebcf9c13474347b4b12d71a2eb38cb3122633158f774152d4cbf6ade5130f2be63fd85f22271d323cc4b3472669c743a1a054b8d2348dbade7b2fd7588289d2d9a57231db6d2d6e37b38cd6e34d938745c272bfd88ee658af6711c7af75ecd1dd80a0b83c8be56e868df17311a8783ae49f7b0ba4ba13661193a0c877a6af97595ef05228c6a738d6eb11a850c4e5ab9dec316da5ce71d1b35b) (br 85 (k 8 14 0x4387ec60b093c833f2f261e526cc31d48fdd6930d0f2c53e3782ee791bd8d1e318f241034cd9a03c995e0239ecfabc17185a6b52ee7399f08b2bcf836f7d7e5ddaadd3f0e19eb38c7917189decd4fb78a7167c54c73b6224a61817a5c60b823ec2054271b1b715ef658b0a78c45f39f222e302b629f8e52b0ac1f8ac17026fea16b32785c984bfeee2b52b1ad9b38a1874a27b1e5b26b11692c20956774c7b3567f48666911ad78466f59b0bb609567d46b2f2608abcdffa07cba502da97e626afe38e5f988df53a7c3cf25f9fba46a8f19a3e77209f8e3398e9ef6fc964f6689b27a847bde0436da4e8decc4f69ab227b9bf16359352f4b0ff6631f7867cd7645bd1ac58be5bb) (br 134 (k 7 12 0x379ebb6c5bd2bf660bc312a5e656fb25da1aa9b44de5b2431eb2d962c60cf1c056c69dbe2ccc4d85bdf170e330b93320fc583bea22cc5d1872b62d897aa2c47b9ed8d35c9be6f16643c4f06f019700df86fb3e9ee7b6090f22e2d6f660fc5e1850be5dc86bb290de5082ebe9b0a6decc1bd4f686f536226c894c78dfa11bff64dccb) (br 155 (k 9 15 0x5de305cfcafff8d091725d956c7079a150a3ef0c1ef14297562bdca5e6847315950ad73b3f881f9a1de865d29ff05c64294bfb5a36d2f5422128d1c6af128c122f647eb38cef9bb76c60a1686e8a13f3b2ccb1fad0d788b91cffc34374467e76ff9c98e32a998e8ee82f7ad871a84ecb20a0fef08fba3787b92c9ccb4a7b2faaaec5ae6efa17b11f2a5d963c79ac2e6f19daeec39f639666bbbe70e4b49a38c4b5a33584b312e33d0b96f38c66df772612f54ba96e5bc67bb2ea5b34be616a37429631dae03734c6ef33447de2caac5420c8262999bd8862a75e718c72abfd94955765dcb2e837341623d782d9350ecd89db6c2356d66a41f883e545b8d1da311aa12ed95468ef426b765f3c117ca3469b46dcb6601bec6d8db4a230d66761894943de4bffd6cf6af3e575b6655b419f177ba772e7b5794dd83b7fc3b7ffd863ffe5509fffe237cecc9514f7941fffa10d0afd585faba0e11ead432ec86d9bcbb9ce5f95ec57c46f2ee5225b78a14b475925977cd368ece7334eee29a0cfddd0447aeb372e119991578a107a59a1badfff12d992f4d01e449f8e5d3e51a5dd8ccfd4bf947e3dcf5) (k 10 16 0x65f6bb38e291a22de559569b1bc465ecc5f090bff6de9b3584ffb6f2ec5ade9b2ecdf2f672cd66b32bef278497e27916f0db3b1f26f5a36cec55520937cb66c41bd4edc63b3621614ba1beeb88596f2586c981ab60587222d3361129c9ace5d1bd682352ba0a763788cb662e1cf910158b8804965beefc2df609aa09b22beeddb385b16dd7af18f184b5301af71b3623cbb23d7fe4af0cb122cd1867082cc485cfd4b2d6f0f966674617bb2ac2a2ae1f582fb375cab0ac389029b72095618f78ac3b792eef9c17c5f75caf874624554387173535540fca4830c336dd6b8a482b40ad90c4a61c3b792c674617bb6315ece7b08a7f595e12cc33af3915ff072bd4e57dbe24d1befd22e365b5c865a738e2e3f6bc67c77639ca47394ac36576aa73b90c60766ad1984f26feb690e65358667be7362a7f4cd96552d39df6eedf2638c14e30f1ccb6f5d95655b139c242b34be63e759f31406911709bd71a157ad19ac284b572d982e6f358d7463785fe0e14f580b77259ab1cd34098ec6f24680fd7142ea7023f5fcb4c50b92cdf6eebcb7f6c466fb78222e6fb7fc1c27e3463c6a2b3b770df12d68d1a316b0927c518a5b7de47c835a62a342ea7f64bcb70a627b31e065974c7a912cded776f225e9a0d63f98951aef253ed0287962959b91142e77efa31be8ee82e5e442284ee2e91b5181411d68a8d3e55aefb8d06b7588446ba4286aefdf1891578a131e346cd6c21f7dbc62ccdf46052c52dbc8c62cfe0e27c8b7e23234e6d9c96cf3c7b664d8cea48a06afdbc6f66c45bb9fbcda2fb3891bd365d6b668ef26f998669b963d915f9ad9a36ef6426fe5e626d982999d9cbc6715ea667669b9636fc84ded7118f1e54c4b12b5e2852f4be36639f69cf67900d7b3a3198cd4e3392d9f98bddf5))))) (br 100 (br 155 (k 9 15 0x8c091c73e1e592383c8835a3f60c1fc67b6f08c192c09bebcd603da74ad6ae031c60fe55f768d01aa9c95e3902d62ffb657bffde6b7a6c05d9dbe37f699f8c635e8c26b7dbcaf652bcc5edbe34156d76237e535cd9f1e6c61f2efaa30ea8fd98b6c4532bb270a6c6cfc8915f1a13c53355476f9cedd9f72de57836fafc967dbdc8c7bf6527bb4f0077c451a192993c4629ceaa720e7429f18993cf9af37d8ffc827d9f72235c96a7c2789ecf94cc4cb7850072e190d39f126654c32195327c51db4f05f7e34fc932aee2d1270ffa4d0362965ee3728328d775e69cdf5922b7fd8932af7ac6bdf389c5323e9287c1f07efbbe545d320947f2ebe26da04c3928ca6eefe47234f2f34fbedb762d0b56260ddfcada6446ebbfb6f160b529a99549dd8b188bbe71626c5bae5dbc2dd593c5b26f9c4bab2788f9f422351ed224f9d1cbd781737c682e6f9f5bc34882e4707f282e47b2265d9beac5db98b52f3a29db5913a7f53346f5db9814476512d2cd1f2a8968eab8f2a9fefa0f93a5258c7dda9f12ed959f4b273bea5136d7b7afcb3) (k 10 16 0x1ce31e3417f2327c95e171ba74a08abe342096a35b114cfe44852a2dc6afbb0cfed64b2ae27802e53e6685d92fd97db78ff1bc6ff62e28446bf61467123396c71f62d180673a311a847c4530b3fc285af9d633893588b7cbc471db1e1f5996ccca6a27831426559133d7d60b57a6e5e96ceec5957358dbac256b31eccc5c50599801290a17a70581ac95b6b3d63399b8c6667af128c37f4a8cbbf956d16034f01a6caf0e7f2bba095e4fc787303dbb3bbbcf503459f9167e7b6468e567e77c820fda709198d038f91666867cb98a0b335bc6617ac6512c6b43fcaf729f11d919b31f1eb767d427df80c8b27fc937283ff28b2fd3c187feb2bd36ceec0b878093c4f31c0863fc96a6f2d9194498e0214c74fb3e00b313e2dca029b27d78de07f29bff464ab2a67e438dd99f516736058f8e3460ffceb0ca3e63f912469f315286609a672fc9c6cb2e17f0fce63fdbb165187feb6631e03ca8cc0efd75c334db98ceeddf5bc939d43ab3d607dd7412cbdc395cdadf6627e433ea0b19fc1c5caf39d6957d433ebf2251803ed834821500b9a411af9e1d6873db439689b67d40285f6c1a4118c1a2a05dc482b361c0a7eb439a415a0285e912622e737afc1c3b6410afc866c3b186872b3db05b3ea736de030a65763bddfb69f394495e34e0c1fd7f26d6f1609e1cde1c72fce06db9c64ec6138564c60b41ea9e11b37a9d64c37cbbe4c7b356fd7583e31ecdbbd6f2ceefcc321205e34b5d18b156353c34e2d2aec62468b13f211ad8db4a45c63fc8c0f175e358b44a318dc6afbbf3063d6554bf216f48b6b519cec713caa2f4e27abd6c64af131a2531b8d5f76e61f2e31f3246c302497e598322c055e13c1aff8eec9c2d4fbd95c273e5ec5c53d876b68c39d6d78dab53c1389f966655b42406736b664db8c4b675e1a83334fbbeaa704f06676486661385c50d19866b633b3d518de058ba2844173f870fc0eb60fc56182e1ef342c5e1c17111f81c964b6f1f8ad98d0593c16462838a44ef10c4a44fd59d78eacf2b8c3ab32ee0a02afc82872ef5cd6f5a0275a9b058772e1da5bc403f5675e0339c4df566de3d8b1fe2685d9e5bbcf)) (br 92 (k 8 16 0x2a0adb81a3bc35e8cc151d6deac3418e56f2eec1c61a0eac0507dfb8c212dd22a1d59b4db9a5c82b26c14150bb30d9674ea143d4544b2d693a9e22b5e26c157567c6690a91b717c23a42ff5871a1af05c88ab9334ef28b302bbfbe344c0acd0b2ef7d9f085955d2eccd438852fd542be335dfbe7787da166d10e85c885f21eb561a8c3a83ab0a83d0777740aab82acc0674ab0aaeef9561512e28485fe4746d3f518d29ecbacf58b3610bafa0d9b79be516b142cd19741dd8695455f387ec8edfbd611b681fbfec49f9ce73b2a142963dce1047b763e10b4f5ba341307a8c7a5cc233475b1572006752d91ac19af7d98042c19ec4c8388d2bbaf3fa69daf7de8c7bf1c6fac7020fe53bc583bb27f9) (br 96 (br 79 (k 8 13 0x4380bde412d8d38c7e0a9146bb0c78d0a830b59a36591a14ab19b970b4429702877f95e8e32a046f817d08e3c6a3097b311030aa30be3ec7b36585b144f8d0addfa87183114625b303bb15f9a0ab4755d061146960b1b9e7513c01ef0d2341bd4ea2a0caf26c22cc5f6690fdf560b08afb34540b177180a85186975f8c7e3828d5f66f5960b8c9db1977ef8fa729e13d4d8e024429d) (br 91 (k 9 15 0x23d7e2fc87ecaa5c6aec4b01ef9db8bf24b8d5d896cd1457cb8d5d8870ae3c8a641545628ef2fa08ecd1b2c8d0a31d1c3ea863422ed331e54d5edfba8c08ef81278d614ddf33bbb87133024f66c05b32581237da3c7b77018152d992c2e285f36e5aec692eed4fd408abee8cdaf971a452340c69c5d2099caf7ef805be0abab303af05d0ec781a157d1df14bfd48a301b749e31ecebeec4bd2684820aa5e6847466d031da3c3b154b7319a3129f9b05376d72ecbbe8b5ee9ad760f90f9bbe8e1903389b7f5c6e54154b0bb5fb5c0927a85de41bb8ff97a19032308af38140d1c0a15b881a137432960f0560cc7badd8a3d25e3c47620532cfe43e71f74af9776584669f52543b1bb89b9afc443f2d297088b85859e93ef38bbd215064c4f21a2d7321e58be8410ae3c128bd6ea3a243188c51a840b8683e97d205f482e1a8cd20b991843d1e46a187eaf1796067e47911cb9a4d22d64d28cc4c3ca5cc3ce06887937072a23b080e0081c2748b80ba618a9d) (k 10 17 0x1af29ff0ffb1ce74f9062a46dd0eb17e4f9693a1d07fac6cb08845f2d3447c8fbbde9ceef3a55bfeefea8ce31157cef4622af9be8d42c496db054db2843bf9778b0bb850a329af0a1f92ce846d88b8c7c4d8abaf672cd21425dc50d5907bc5936da13b4b0ed2ebc22835f2795ecf8c7cb7c154205dcc1ca51a3c5947abef737a054db7794847189776d846c4a56b9d86405de2223afcd2e8f6a1472f9e2fd41c060c948ad13158062b57055cac2b6b19082e56d605035d15974ce5432e7be5d00c562a2e8acaa677c2e5d19ae27f24bdd150be780dbe037c8ab9a311955c60eec5f3bd6bcb858075dcf3e42d65ce2d101ea103db67180faa0502a332e397f671bbc4f13c888f8ddedb38ddea16204f060faa6233f236fbc583bba9625948ecbb86d904075db9c479756119971cbd7be82c2e653de239d8a10a3e8291a9743a3118c5c60e890e1f21ceded5845b083110797fb291fe45455956c542b22353609510b36dcbea3103e5d6432170c87a3c62970a63a5e32639e50e020f0515e6102fbf0c4bc5ddac83ab19b347c991605d98b32f6fa7b11c69e5da6c1f23160c1e1422cea7d970a2a136860bb36233af5996743469c2b6b097a00d8a5c2864d6321a2c26880d06312f848aa5ab8f6141e27b4e1ed58f454560d2c0a1b7dac83161a04858aad8a3ab3c16450ba7bd07d58317a265862a13d949572e163449a790c58492f2be1dd48bf20b69c2e1a01cbe7c90da70b868b15060b0f0a2fa508b1262e5c288d158284cb3a7c9d634c951ce8daf508a197d3406a1eac6fbf1156970d20a87bc4fbd853320f94fd948509f7dcb85169ce97f935c68937cc4df0d07d4c7306b6c69a53ed9f23a64fffb5092600f6c67bdb65c5a33f))) (k 10 17 0x1f752d1763eeb2c6dbcf9defa10bcf9363b0e8fcb4a0cd20e78e720bedd1748f5a67d97311445cf1bdcd6a3c1ed57320eb0477337d9ea6b7e88eaa31943cee61554273d598dcc18bf2c11cc68f1e905ccfa335424b6da5f3eedd8aabe3985ff6bb6306550f32a35a693636c23659cb0747c2a50d00dfd31d602b37f5bc622487052d487cb9e6310f6132541aeb9ce9706eb18a5ee97c5899d04829048d6503a51f320f8c462a54eadb0b5a32eb378e76f7d7309b66c62611bdfe3fc97947d2865ac62257d9804e7320b05fe9cee6de584ce4baf8a1ba24121d4d89e7a1d4d89b5dfddc563d2f37475f4e1d4dd2b31d2cd38ce5671e7f8c105f51e6da5b9a5b2339361af9c5fe84dd841370f92acafe961325595fd32af8413eac2290e37a26534bf74e6c26ec213761fd1fecabe58529a43bc4bf774d5087fd8407ff79f599a3c99bcf7434063e87d3633b5af97e6702c7f58bf7a4761fd31cd4ea1f03cb765cbf0b0a10235af98fdf94ef160c67e563b9ccb64527198dcefaf4ba872fde7f1c718aca54647931be9a97fce9b73bb270cfb5dc0fc72ea1c13d8574477347b780fdf4518e9766d1a4e2348347584f7609ed709ff47d09f0f19e393dd122ec2b0e05b7aecd0885a4d0dae25f4151d2ebe8b0b59935dd93fe9744e235d69c6950c384eeb96baca3dbc1049c5a8fd613ddb9f392e8763c0ab1e257744b09d087b3e65764e116b28895daf85f4798ef43bc4bdc782a20aec9ee8f97611efa0913d056133122a149c1c7e8482355d8db4b9c1f590897da9670576d643a48d09b8dd64691a2893490f9ade08c4b88c266c6fb1a4cd10d844d904376eff44399547cd1d7584654c7a7e348fac857c9700c6846ddc8d6fca6a3860a3c47dd3828d01d688f5d72b2ce86299a4722de2389b8d12ecdb9c06468fdb17637d88ecf584e285df76edcfab9075be4e452f93c2d883c14e3058df624f0bb22785b9e73183547b9c28273ae73c3dae138e90458fb78b40cbda85896b8b39e70274fbdad6310f6b87fbd850b20b1e00e41a2271fd6550ed90b0dd3e90f957a1bd1f440a744e2c9386ffd1d8677e888f0a9d208f8b5c3e6463cfaf547db18457a11c558d918c8a3a8f1056e78921c0b2e4525c7fd814ab02a8458165ea847b8df5ce739388d132eca53f))))) (br 126 (br 100 (br 133 (k 9 15 0x3d0b25e16022269a5effacffafe8c25d42113cf1cc8d7e5f8898b7d1ff3fea7142ae27ebbf8bfd3678445fb41192767ac8ea633236f864a727df8b0cb7dc66f94e570bbf7bce2fd4c172330827f5b3110ae537eddc66bf2fc09aefe5ff1bc1c14e608b6b5f91a84f3ab157fa55f527113b709f27dfc53b3c5f88a78bf3226bbbadd9eb19ba6cf33d9a644d7777199bfa3ceaedd5d4c570acbf9ff2229efd3614e474d849566d6fad98d3359352f274f027199a66ab94fa6ff97eb39e477b2c49513d0cec92f43334faff3c863c6890c8da2f7d342b030c6d14d897d167ff712dc8d0065910cdade5b3cf218964d4bc8f9a489f5fbd572893c3d726a7912dc979e4bd2fcd9eb17f5fa6c13747abbd597f9797ef45fb0d3abdf867db7c2993ecc242f584fdf8ccae17edbe11c5eb171fe1233cc8b1fe32ddc75d6f71a7322c24e6c3dffee2d67ba39ec5d19787ff4d1bffff77128ab91c125e5a7322dee5) (br 136 (k 8 12 0x235c40a8bdf1ec342a0c69fb8592c19e6cf09ecda293d9f0afe6cf13887f31393479fb072f942785ed6505028145e840bdaca0b2ede00bfaaf7eca65713f309c9f8d21de67b91ad1ed371ae215eddff2cf9369492f6d77c18f0ecf5393ac9ff67fb07c62581259e7560a61c9c268ad7c46e98541a24a50384abf270364afa6c26cae944d85f4c8e9e14d3c4bec284e391ff6e05f6c10344a0778892a67b89644eae5fe9fefb91) (br 139 (k 9 15 0xba2e08f7eb575366f95627bf954f3b7bfd611cd5ddacd052955e2137ae1c9a351acaee1a136e223b9fb833d8f71a67a60f8a9261f19550d3f4679cc1bcfdcae63c7197955292f4767d689be6fa79be244bdb77c9e641f065cea083e0fd84e7791260fd84e6674e1ff8e0351c64979f59be4f05c49a71a7a727a9537c5667821bf797307e4c23d9f11f1f4e739cf67d8fae83a9c288f8ace7d67389da803d74c1f4907d24df0fd1ca957a8a341cdfe0be873e5327e82f714cc93a519944a28f9790e4a6d91fbe73a838d4e0e9eab4beb14e7b7ee69b129a7461ea6efc5dcd251f39c73f7f39efc4f6bae28b20299970665eaf9c60a5c947c0a7a51ab3bf7f21d87c1f8a25e7a77ec24de9be0fa951507e29ce735179b3fd9922d533ede5cd3a285bcaa4fd70ffbc8f6f5de89d9fa733d16e9915d6e39bcd9fef58327fc3f2ff747f4284ec3eb70540db7979ad1c7b5beb872aadd2f5ca1e6a83cf263f79ee9ecda7361cd93b3cf6f74e11ba7f744fd7997f8a09b94cfd9e6cfb7d613420fbe2e9341f2d716fdfca27b1a191cc226fab714cffe77b669b6f) (k 10 17 0x49991119eb0c8cf5887cab4cde455cf72798e27b601638f74725cb4427eb19248913dee4913db358cc8ab89e6b66ff13ccd94c74b6566c26a5f504719ee6bdfb6a57820ff6613a625b1e4e78cd1c3309d31bf3c8e9130488f441f166a9a952914a99b0184f6cff2fc64255c6d63a56791cda4752a36b1d2b3c8fd5de88a8937eda19f2e4a98719f41b5d9f33dff6991e5bd1ad7ed09f6cf8104649f37f8e9b003db44f46d633d929455cb249de98a0e73a20accc27cce393ff0ae24069b331ee0f8c0ac1d10451a9b25d9b7e7fb38c16f57ea3d2d3ebf0f8537b3fe4b3c5f69956ff00c451aa73fd83c638e49c79fa1088de239e04a91920fbefe8be271a587f4d2fe217e94969997e39d957da6ddd27d82143afb4c1fe331e9ea70cc0eacd63effeb6e34f8c9e157a9eb3efc5e4f48a34b78c7aa23ea676c7fcf9eda9cffbb6f4e3cf5f0e77353b3cbf7ba673bfe7c99a3c7fc19bc4f8de30fd1f66b1ff97b5a3c7391e33591c7dff2e6b13f8e7a39f024bf29ad3cc72b89faefc69b5b9f2839a64db9f4b91009adcfa5e89ad3c38c9019c4093c50bd1ce97692b3bb94adff1a9ca251bc99fa72587cf9bf0d7e51bc69b09fc629e5896af7e75251f223e49a3e536e22791d6a60154e9727f187c2791d6ff271ee0c3fc1b304a4767d688d3ba11efdcc27f50febf93fe27a392e69a7bffec471f11cf74b7e0d34febf20ac241ff91a69e4d87d644da08a7eb6f73146632176fccb5239ec7fbde9cda1266a7ac305a107c4eb2a54a72909e29a7ec684a54a72911c53278a67b4fdf509dd5a669a337fac94e5233c180ae3afd8bfb6fc81419b48ece2cbd10a2e314df920ac2443850af898ff7b3e456e3ac020127590d5ad9b2dcc27bb4d39c2b8fb07c63e68897f60c270f37252b67ca4bb1453b70a3e55064c57d3fbb7a3)))) (k 10 15 0xab4428b0bba5e8bf2cf612fa3264a2afaafcbaf221367b5e09d36139aeebd16245f3da589d360b63bd85861465c289c7ba3e60c8b84a9b27123ddd0473425949c0d14c5f0d222fd56a6265866cb9311ee897a625e6e6bc678593816a12535465c3c98dd57c9793349d57cc7c9b913634dad36a3a099ef131da66a17c11ab585af9389052f6af97016e86a151e5083e97f6af726985852afd64fe68c7b0d238bf0fc5160cf447fa5d36be0d4a06b4c0d69a38332865e980c06cc3528961ad39303e3bf70e939a655e7944214d9d28a3cb5f222e9449de87d6514bd868319d1f99148ce41dcd6904575d8f50dd4be78874ba6d2af82e739382e4dcb1d6ea4d1e989b3f25d0dbf75d3dc2ba4ade8d23d8a7ca6ee9ce3bf719ce3068d422340ffe01e5f3e7fc11ff8efd9ffcaa1686acaf7c8e3ff9ff6eeeb83effcbc6093c577a2be5471b63427671d5ea6956f14b2c0a830e60c38dcc1d58e306a14bfdc143b78d5e8c755f69a69cf15732c30bf95432edc4f7b8a374d72de9ee5197808b831dec57476a30568a754b8a99e17ecf70b3aa7957df6e0c34af754951342ca509eebc2de8be287f4250c36e88b08df6f439e7c5ed6f2faff71c76e970b0a17caf1263cf6afd225fddda2cc1ff2e4bfb57d16747a619d11440c6871dedd31d6fee455122a8bd12a9cbb27b9ee254537b0a0527cb863dbd25e73bdbdf73a90ce82fac7fd9af51e5d786a52b70a62447671ce3e9723ebf90476efd4f225afe67d75e1df8e7a8e59f25f8ef7b4daf6d423bd2bccdad7f3d7451b95b)) (br 128 (br 100 (br 138 (k 7 12 0xa6630c036427c359751cf9a3fcc6de49e8f7927bff2fe2998c31a69b27d9cf712c8c4f787e659cf3d470249d55ecf68cc4473fe39b2708e23b778776fcc754dbde7d93dccd6ee7bf98a6f79f0d5c0a594f03bf7d59eb) (br 130 (k 8 12 0x19d7ccf4c7569a2810a3a744c01575118fa71456be25f4c2914873052fa61a98415b4fa7d59ad8d04a42937f4e1c35af5b0bf9780e78b6eba66a69d734fa8d3151ab62b5f0d3d5a81598479cbc04a73c5b037ae9b31713eaf0784fa99ec91a72a6939de7d4a41353e1465a983cf64e9af8d0a7d240fb05c629e5fd85097948b8d2b77f806ff25e2e53d45b31c1bd74d9eb1d73cc769519b9585da9143f0ff898be794105617228f4563dd78be7948ab1cf4f52c287752c2e657e3ff467b1e2e920edd743b1f8ec1d3f7) (k 10 16 0x2d85b4f2682ff52da79361a24b1eb62c89eba413e49357e0966c4b0d5fa6c1349e4daf9e62588f526c8e36f9379a67af8af39a269f0e1c4abf9a56cb72daab115ecd1582e9b359ef2a78f67a626c739d2efcc44d90d39b9e4a278ff57d15b86ae1cadaf3e1cffa5cc7e84db2bc3b6fb160ad862db3820d0e57561670684e86598e513b13259577c561358e0d8760a51a0b1eb735c7bc792d576e9e25e3c7b4ba0d91821db6da4725f96c7ab33aa885657aca1e9c62246794936053fa4fa62ff2f1250daefafcff8d368937a624e9b52bfbaf3fe3180e791ec84db52ca384d8a7f4779e0ede260ba87672c7b3c864ffba6c45c12171a6760d256d86bbe8f11c7c159c4c9b148a8c7f609d3a67b2ccbc5c316a59c7df6088f11f488f64df63c6b2f2f2064bced1d8f567ee1a89faebc47096bfd74d884da528a38968e69ebaf094a7d33507d2d1d8b30259aa8967d66bfd79d41f472bc4de9c7aa2252d957f902e3dbd12ccf60c63bd13e531e480add723a1f9cc66fb4e185a62b4a6985635dff734dbeb63de799e611ced451f7cf291673d362f5e00ed3158cdcf13e4ad9be1fb7c57ef0c75c57105a6be6634a8707dfca936d48e7ee99bed3e57ee01d790dfd315c912b4dcadead85ca25723857b5d8ea3a6258c687e03995d227e9c72b282291c8a40e2f8a74ad84e5f279362e052e7a8427b176a491ee5c4e2415d364fa74a073d6f2ed8959b0e255fca8ea14d2cd1253afe4270957ccfa85042bb3295b0073c8e4f11ce2574d8b8f692524fd61a5b9c8bfdbca6869cf62305d6dcd35e23b95f0e74773442911dc853be87f245723f5b77f8ae73a1f3c3192d4cf07e971c493f6a0fe1aba6cea1de79493fb82e0b82ddb9ca798e27d8f7e5663e9c43a9caec713be31e484a1466837c429dfb5ff5b043fc0a4ff72e7eba98f305ff936e5fc4b0c9f8c2f9cb4e942ff5170e53f58e44cb16e7209f1e56d3fefb80266a3b9ea39493439e7fd6f8f1fb6fd56f4e9c5))) (k 10 15 0xd4d21fbef696e4f7191ee1512b0552895f17dd4a22ff6119fd0cad98e6657fdc24af8ac5f67ad189e67a6ca20edc82b29fd062e324657fdc67feb781e2fb14b0c25268358e17e591b771ee591e7862a65b81652717cc76b4663b1921e0f6b8ab968e4b7bcf668e52f1ded918869fbc9724b1a6e860bf106fbe9956099667b4fdcfebc2dfaaf8197ad4ebadc8f7704c9def7fd02b6bea1992bfa68c46170331c02079e233d95c1b77ea12d4f592dc44a46638f241fa392d29be72efd30373ded95b2fe189480d75da76b6d8d3b5fb97096521b26be3be2c7ad8b6f73dc56550a1a857bfb290b7de35f7052a87dfe26c17db6c02bf5fc6aff05f934d8b617dcb9f8f7260f3171593c70bfd526310fa5f49ef37598f2fcc99a2102743fc3c779937b16ae40ba3c3572bff51f8d68f7bf9867e39a8b91bee1d35eabe4e3dd7cc784b2c9724751715c4b5fb5f35dff4ccf0eb492d29a85297cf5b3e6c31291397763e4817cf6b29efe7e4b29c2705c17bce541946f6421936c7ef71ad427c5676da6cc6314078ac7917d6654421dbeb9d2ce80f1de91ccfd2d1dcd7802fa960a9a2260bf2b0171638f769c26285d7cba961a4522b8b1c7e0b94296be4e1f97c7b018ae27ba592c3437c522a6c9d5ca226d989b573dcca654d93c5c74a738f658cf9625a527710e7934627042965ab8be4b69d28c8f45c1f9391417672c4e3e99ee1f939251862a631c76533c479a41f2a2302f949c841ffb83fc727233b09e17da49d56a60bbdcf0c57ea627bd65b5c0ac38d35f75c47bdce561f4da5c7041d4c0ad7c4a2420f249f8e17c5f290cb3a25e062a0f824fee85fc177afa7fee0c15f1f32941f1c4f5783febbd3b13cd35af8e068fda6f6ae5a3d9f9)) (br 122 (br 100 (br 148 (k 8 13 0x21beaa801cfd5f8f0073faa2c8a69c30a4557b31b42c0734c53f7c9ec4eafe31f4d3e712b8df38fcafdce310d3ccf4ddb6f88e8633af4a0e68ff3ee647c9ec3f2e15e19fb8c7331d2f4a5739b1538df239556ee334cd7d54e582bfe992e692c4d4adee2a2b9281cffb62ce38199786b3b4ae2caacbc5ef8905febdc53623a78d3ed7f238b08e9e2fee29b18faf0fd1c5a3c578b0fd1fdc136c1ea09ee935d2087fa4ae245c7f9cea67a7fc410ba290f4dc44519c55a54fc1c7b68aa7eb8ce5e2cfa6d2f3df62c453f719c6f071cee6cf90fded6f) (k 10 15 0x18990ce2b0936717a7007fbdf1624fc16e5cbfdbc52dc3ec78c9607e99185863f4d17da616626b65fd2bf10488cff699947d7831e386430cd785bc60b9fdbab9c67c89f467fd7b505c9e13c4fcabc582e120b434f09e2fe46a4302c52eb1b7e30c41ed42ebd4efa0b00c310eacbfa1cba7859ff70f8c7b8621cb8bca2dd2eff36fb156977fbdc51fe716d2980bdd9015bfa19f84dd9f4bfd8b6f3f52e0b876294bae6c4665124f0b3137e21377f4325bdd926964d30b4d8c6644dc30d1efcac864de9c9799168905ac8ba3cb212a871e2865df6bf3c4ad2461a6cd9c9b434786f87c6596997f166bf2338d35ecb0c6557b506bef5ea710f8f3cc8ae53b3c5c86b2ffb3c862dbff4860343d387cc5cab4c43ca9370e2bf2c99915f262e123487c5b7cb86a24095705cce29c48bbf85dc071be2fde1825e73e8bb27e4e368584353710bd0b79be4b6fbdb38d419ec6bbe242b9a85ef8251e84354781e63ec8c167ff4d3dc2d1e0dd3fb5e1db710c529bf7c588adf4a1471054c781d2862a2647db34e6fdfd3ee1885c625dc0bc389455422c4a4f37851a4154b0cc4936d279bc5abfdd9c354f0619cae2bd85cf84f175416d418a7d94cfdb11efe9127e029fedb1ec2db864ff2993817b73f49e28640d187fc56bef727d78d58f1864258eda13cc84e981da501e947d9c5825afcc9095a61e6d6f3dc247e09f0f94fb0c84cb89f8d188e136447329a7c624476f621744ef84bdb3b68e9e3392b4e171a1139f6c8fbec0fefc913f24bc2729ecce7b4db78b09712f75a5b1cda64abe29c9e4d9931eab4b98f14aaccf977e3a69ec9b0aedf922446649a26c96a7678b4b6d4b28e09d9c9b168f334b39e454a2da6c5929ce39e47321a0925dce11e3d2ee44ed42b9c6ce78f7645bed7bd)) (k 10 17 0x2aba5f1a8d57c9c49acc1cd6139e0b64f5b99f8510b238972251bc2f4463d692893faf3dc316f730c7dd2877b7b9807efa0d15a3bd77dd0fc8a69cfce8f6bd28311ae89c534b929f850aac4f9a3c52af89b2043bde19d657fa4383acadf89afaaf878fb3105e9c18057efaf19d54cebbe245f248789e1d5f961d9b667948ffb7f73aaad2dee24f73107c33a8741e8f0a5ff9663fdc7b5e7a895e861433b560ebc509d57cce3203190e9e74e3aaf83abece12323a893f1e54c4912351e5de677c491df75d077dc013a0592a67e3cc3063df5ea3864e83ac4293f4be39a8e17df71fee34be80c581ad6e8cd47975ee43adba7abc6b3a7b94ef077e447836bd427cabead189ecaaf3f5de64393f3aaf8913d9e930fdc189563b4f653a13e184c91568ef4fc67bdaf09ebe2ad7d9c7a0c7227acb01a696557de8af0d2fc975bb656cd39bc3bd1eb463e4cb0f55f0bfecc7c911dfc59fa3bc0a3ceabf646218f7f33490a7a3ec283c5a5d60283c58791dffa63c057f8d183ff70f2df0a0f591958ddc75a73c9a7df465d17fdc2ffbbf11e40f51303f95a3ebd9c3f7dc7a921f5e23c793bd747367b1ea1e31e8be351d47989d7a332b6077c7ecda12f97e3f6cc3d75f6270f1f3ec4fbfea7245a5b0f4d75d33395351621a17ac5be0769bd69259f6226c5763d5de9e0aef648c127b1f913662df64460f31e9755bd0b6f4de0543c5b47247ac407f53abd37b288e4e9a0798ae6df880798f6c9b5a49755f4780f6662ca793d8a72bafd1af288b6aab27239274d8738f5955876ef31dcdd13bd0a66fb2924bc53854ffb6c457fb37fb61e2bfda31624f71acfd7c174fd1e5918db7fb9e193a678ecb0fd93ba6b7b88f127e4e9b005ef8c273c9262faad6c9203ee09c5945bf2449fa30f2e3279c63c87ee31e53e33d9b6e274fb5cb76d0b38fd93e011392a76ef69f8f04e9f565b8c75393f9e5c295e1ca7c4a7363fc2c054e4e15ea7c7bff243c4a4f13cfdc611e535e579bddeaa1bdc49f12ef89eef71abf2a71abcdee67671abc5db73f31fbf1f241fabdb6aa6b0653eaf01f73589292bdcd1359d3f43cdd253dc2564b4fc9d8c3d3)) (k 10 18 0x322de63490d68926835d6499916f7710c8b62dad2ffd4585bea5f94e7ab4497f7efbb38d43b5b865afb8db6e6d2dff92ee7105148ae7da893a8b6b409586aa35874be905cce1d9a8973e190d018c8117be6987df73ae541f93698b11cfa53a4817274a9a6471c8b6eec134c3d73ac3b0f8bd08ea8e698e7262c7b5e466a7ea273dd72e0d41f1726f7320e735674c6766b50ba93339a2c4ef9ee170d7dcf33d49933217f68933f3ac5163a94bdb3d6353337729c4e18b6948fdefcc23a7c6a656417f6f439d9e9c912a619858b9a65fb53218d27a66a162418f97f68bd4c64522e68feb73ff21fe315960927a118e6aa639596082742a54622753948d5afd9ef145918acb047262b3a10e77cdb5532cb04b3a152a0f8a6c44ea729164b273f36e7ca60d5d7319498f72c1f61aa983ec131e1f5f85f536851dc8a64f17a84e739aa9864b666b23fda6b90d5cea6a7290b7a4e7ea0edcebeaa5bd331cd42b330a7d614f918da895f11a9cf9e0ac14cc6a274ca7d8035f33ea6f9a76624baea0d009ce95b8b2e0828bacb6ea1be6433c9c32de91214cc14701e7fb9fd128a19ec18ff25c09a14bbd06ee8ecfd0a5926dd4c29d5f23d1f10acda159fa2bbb9f1c4cea65b8ceda15fb60fb843a293b453317a0199d5c73e33a9830dfcbedf6241348bbe64d6496f89a66fe0fda133e5cc9e70f69ec5ba98084df6ddcf59c5b7859d7b4d6f975063db88f9d7b4d6f901bafa831a81e9abe37daa89b4d462b71f1671a70f89ec579e6a69c3e215db83f71bfec7cfb15d8b39ce35aa620c6202bea5a0df3ecf903b3b44859fe70fbd9499e1f6d99ed335271ab4e5c0d19c0875f1e1f55a5ec263da83e3fca7bf8a7936b99e53a4e86dc2f18b613feceaf41867172285cc8e21ea85edf27b3dea0c56be07ed77cbfd102bcf7fcd48e0c32bf9a7ec3e239d359fdcf70316c47d38d52f011ea38bb38d35fc6bbf265b07727f202574e4cb72e6473adfa8d3931c48fd49a0bb4c78be56807ea8f1e2f91e7a0adfa86eb6629818f5a6a70838c2171ed9f4d5c0ba98a669fb6703d60509cb3e74b7a8e050a9de9792d6fa9b30e5e8cd4cc9796f8cc3f8ad6b53e2993e7fe5feda8902ece1fe26b9d612ef56c4be4c4e23afdeb92ad2efa641bf92b7bff1edffb491ef58f72f1399bf8baf))))))))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000200000000000000000000000000000, 0x1ff540000000000000000000000000) :=
 (br 105 tree0 tree2)
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000200000000000000000000000000000 x.val → x.val = 117 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x1ff540000000000000000000000000 x.val → x.val = 104 ∨ x.val = 106 ∨ x.val = 102 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 ∨ x.val = 115 ∨ x.val = 116 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 117) = true → (∀ i : Fin 217, 108 < i.val → i.val < 117 → r i = false) → r (Fin.ofNat 217 104) = false → r (Fin.ofNat 217 106) = false → r (Fin.ofNat 217 102) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h117 hmid h104 h106 h102 h3 h15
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
    · change x = 117 at h
      subst x
      exact h117
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h
    · change x = 104 at h
      subst x
      exact h104
    · change x = 106 at h
      subst x
      exact h106
    · change x = 102 at h
      subst x
      exact h102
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

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := OMA.GreenFiniteCertificate.solved
