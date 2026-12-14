import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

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
def rejectOnly (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
lemma rejectOnly_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectOnly N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectOnly at hchk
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

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma check (g rounds height code : Nat) {s : Nat × Nat}
    (h : rejectOnly 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectOnly_sound (by decide) h

end OMA.GreenFiniteCertificate

namespace OMA.GreenFiniteCertificate
set_option maxHeartbeats 0 in
private theorem block0 : ClosedState 218 (0x2000000000000008a00200006000004000000000000000000000000, 0x800001fff400000000000000000000000000) :=
  check 7 8 11 0x246a68c71a6a988a1c84902306225347ec46ae9f05096aa916f16aa94fbf69a09f5a8855fbf414aa37ec063a5442d69f5fbf66359192619012d53e1a6c32a27ecc50e2a5310738e8d616c5a982734da7c88a12c35f90929a8494988d4563832b288868a8c848b588a7dfa2a311698ac9594faa3112230960cf422c8d06b4256a28ca134d5259435ab76baba7e2228d62cd

set_option maxHeartbeats 0 in
private theorem block1 : ClosedState 218 (0x2000000000000008800200006000004000000000000000000000000, 0x200800001fff400000000000000000000000000) :=
  check 8 8 12 0x4745244c8bfaa89b1829f13e5de1a995ad65fb112222d46889f60c1428cb7a7e22fdac8c19ac24bb96b2d765222426db59c191d5b6df3920ac18b132464cc42cb835be73052ca5fe7b11ac8a9159b7c5c566defb2ee3470620a3ee22b5b7ce69a22f73109b4dbc1424257e21da6a961e0e6b510a3a689f117a8a8cd620b734d9652cb3913f1d2728e8ac949b2bf5336b4248ec5c27359bb9595a63a47551a691d4e48e97b6bb295f06594b2d6434eb2a8d34508992b29f1525653ed360c74a68a52f6cb39b7c048889f152d36196d16b11588b52db390d1518a92dd6a2a4a52f45eadd7efd8e8b12225a854bf6b216ec19cc7498a2209f4d8c151b4c51bf63a57b589c85ed66031d446ca1a264a23314266b5b

set_option maxHeartbeats 0 in
private theorem block2 : ClosedState 218 (0x2000000000000008808000006000004000000000000000000000000, 0xa00001fff400000000000000000000000000) :=
  check 6 9 10 0x445090b733e5229e9f16acf88b344790967c1409f60cd6133d14626b3d4fa46fb0cf2d2a17e8d12a427af951cd6134b16a0d311654ad42a56b4d66c46a24767b2b

set_option maxHeartbeats 0 in
private theorem block3 : ClosedState 218 (0x2000000000000008800000006000004000000000000000000000000, 0x8a00001fff400000000000000000000000000) :=
  check 8 8 15 0x13d2730d31c669622dea212660b1c5a99b39a08c7152284b59ed46232b17e2a4d61f26b999294d494942cd1825acf51630c548a92256aa30aed857ec727a4f6de0caa91f20f92ba357f6b15954d85469bad89ead49aa8e9717066a6c3f9414fa8e672316a2a2c39c864d453d187358b9092dc5bcf42d557949511a261ca6730d95c0cac8b5051b0e72d1132b1949292b656e7a608b156e522a48b648c356e6b098b8ff8ecb45045fb2428d522d4a331c296caa97dc46520d164cb480d345093d45c44296bf2854b290a1459f69f19a2fccd28d367dd062e1a34b0b7ad89b5f85aa8c5ad2529a5c5e3a4a43ed274109f5a89f69849a669f509770cdbbd967b1147656fd

set_option maxHeartbeats 0 in
private theorem block4 : ClosedState 218 (0x2000000000000008000000026000004000000020000000000000000, 0x800800001fff400000000000000000000000000) :=
  check 8 8 14 0x152a50c715f179488115209f40d6451eea2c440a7eb34963c44a094d0cd49d25418688705311d029f63be421d4615ec7acca66628c578a951c345487f28df2cd91c5419b411618698f478a8992a4a1ac65215f5b978a94bca3c140d73351858b3d5f0d14657ca647090326831525e4bd5329998a0ca415f41868a994cbe2efd0a38a891a0a9f84882be4a3c26fe13f09b782b9fd6f08149abe5241482a12bd04fc5502a3ac58f27

set_option maxHeartbeats 0 in
private theorem block5 : ClosedState 218 (0x200000000000000a000000006000004000000020000000000000000, 0x800800021fff400000000000000000000000000) :=
  check 7 8 11 0x3f5110a0b26ea3e8c728294d2d6b15064a8eb67e894bf63a192ac8fa40494ac451b256b5b283318acbc2c460a7d9a162a95ccc151c8c115549fb2916a8ab1c31d9a5be2b7fa4c9c41652456625244c6b32d094d45a305868a5c3447696117314e65b151f280c8e9f03

set_option maxHeartbeats 0 in
private theorem block6 : ClosedState 218 (0x2000000000000008000000006000004000000220000000000000000, 0x2800800021fff400000000000000000000000000) :=
  check 8 8 11 0x504b0a5a4f6ab1753c23427d4a53466ca51b152531d9691d82941444a0a234f10227da62dd1596b344a65b3d08f8488ea3d6f05939332522bcfd64cf62f6b0b74f6d63234728315b098e534a4ca494c749a90d6495c2d486a8e3ab78188aa1ac931c7c95ecf1095a9297eb0e5e4d43e552c931c9793d7eb0c0ff0d51ade2e324c72dc2d652cf1826498e4248f5b92961c5c8e89cc74af03a78c721416eb58e90997dbe874b

set_option maxHeartbeats 0 in
private theorem block7 : ClosedState 218 (0x2000000000000008000000006000004000000022000000000000000, 0x2800800021fff400000000200000000000000000) :=
  check 7 8 12 0x28c3e62a46946455095798e15caf8184255e8f15ebd31e4e2bcbd11ec70af13d1f030a32bc8c4759effa789497aaf0b58ab1e874b159688a38485ac25fa1fefd8e8589922729f63ad44889f5189f2d58f0930e2b5b

set_option maxHeartbeats 0 in
private theorem block8 : ClosedState 218 (0x2000000000000208000000006000004000000020000000000000000, 0x2800800021fff400000000202000000000000000) :=
  check 8 9 11 0x5aca43e48d498435525751c24a098e16ea394bf48694384c8c414b5b0867a8dfa20a9363c9c2051e4e9262d56e2d2a9162a31295a8a32d63acf1a26089cc75295aadee61028f274a323a48c919b546cf17e54a4e9f0316a304b58e8a916b40ad45a90d3fd32a32b854c548d0c98499ea331e5e2dc5bbf4225470307cac61a5a9fac78b87c884ad6928f05751868ad56f2922ec793816b155fb1c67a8c27b0c2ddfa2d4fd63c5eb62dc5bbf425b61949fac71532305ba3c5ab3ed60f967daec21fd8f2711e2d491aa44c88f58a8cae15ccf49c0e9e6b

set_option maxHeartbeats 0 in
private theorem block9 : ClosedState 218 (0x2000000000000008000000006000004000000020000000000000000, 0x202800800021fff400000000202000000000000000) :=
  check 8 8 13 0xcd324638a542454bf5460d12d602fd8e87cafc438812d53e3e51ac70c92b8b52953ea38acbc5f90d1245b952fd518a30a38aa5b4f1f21317c9c6129f05d4fad58f1722e91ade28e8ac36e61332be5b17b583262ad31a22be12505fa2527fbf63a266f91f2852665ab048693e64881698588fce61947c9f526af0a554a8e2b2f21a2d43f886b04aea31f2ae89db7abe122fc8e89397abc94868d061aa37ec5eb69b

set_option maxHeartbeats 0 in
private theorem block10 : ClosedState 218 (0x2000000000020208000200006000004000000000000000000000000, 0x800800001fff400000000020000000000000000) :=
  check 7 7 11 0x80aa453d4a7b0b18685b54b0c688d14c9623f417c4f979ec5890e1227521cdaa9648b134469c7468cbc3d9fac31a63fa1d4a2a4c91ec68952c320a849f66aa3098a52d151adc7d863ac5461930d29f0117b093d96eaf

set_option maxHeartbeats 0 in
private theorem block11 : ClosedState 218 (0x2000000000020008000200006000004000000000000000000000000, 0x200800800001fff400000000020000000000000000) :=
  check 8 7 12 0x2a454ca486854cc6222229f80899152b52229f0a988b0d0f590d1869394a6df3d11d4a60217a8eaa58188afc9aaca19a889fa426cb312625946497ab6d66032f098b34c384cd57e17a2fd53112226692f519113f58651d352b31d26228dfb2fd1b449887fb463a9ad7498a033369d541fd6a4d8c75189ad742f4c7b2ce4b610e14a3dc74c33fa6c30d2f688d163a8c2d5a280935132753fa7da619b494246698f294d57f050f613b0d2a5860d331e5230e6a570be31eca14aa918eb1948c719aa9272c39ae3c162a994c5c1e61219294df42c50b5930da23242c47e912a51f9ad532f5182f4ae730b163a8c638b1122bd979ed5e26b1113d978aa9b45fcf75d9ac242d5a2595596091115335a8888a1d0550ce53efb

set_option maxHeartbeats 0 in
private theorem block12 : ClosedState 218 (0x2000000000020008000040006000004000000000000000000000000, 0x800a00001fff400000000020000000000000000) :=
  check 8 7 12 0x12b16ac72524b6eaa34f40c7948a331e5eb5a09410b551ca452b1e5a470a363884abcff6489f13e5798eb11924ea8d6a28cc90af868f632546b523d7c5e9093e65e17a7cd06c228c7cd06521f28488d0faa5519ac5a849a4446cb61212309839ed8ebf0ff3f8a30bd3fa6c7e3fc979f2a543888cac505f2152877fa6d3e2a480a229f5a854c444755301256f93e8a9152c927af961b4c3e47d498548f6c30f952a4da624c2362e5b063ad463c1e822f61241e9e7b57854c745a929649872f21231e5205724e52a931cd71751d2c528b1a0828cb154815d46b163c1c61846a958f17948870f94391131a7c31e82252a9438f94453ea32b21ff499d8c913ef92f6822a4f994a4e66fb

set_option maxHeartbeats 0 in
private theorem block13 : ClosedState 218 (0x2000000000020008000000006000004000000000000000000000000, 0x800a40001fff400000000020000000000000000) :=
  check 8 9 12 0x16b4e468d649cab33b1934116a26c97aa421d52a568ca43460e809051494e5a2a56389c96ad10a383aa6531d2665fca58afb6a06822bc9492da0ad46094164b4e563eca90cd4a5a72b888c74a434e5eff8e864d0413d472911150452d53295196a2a44045751ca468b1d7e6b0a095f0d97897aa652fb27a4a57e9b8bbf441d5e50457b256a2bc64ad457d2c6392f0ff075187b1529320ead57bee524f4cd1faa9888b0a8c5f8b516b0d0bf668469f2bf0dab5a5ca54608d51afd8e6b0c951a52274a321a94abcb6153295fa6e2f09

set_option maxHeartbeats 0 in
private theorem block14 : ClosedState 218 (0x2000000000000008000200106000004000000000000000000000000, 0x20000800800001fff400000000020000000000000000) :=
  check 8 9 14 0x7e9a34d054ad6d31d20aa6a5e426cb391650c75ac14b293982a6c63a9bab3f95d17e69a0b4d222649ff65b784fa2c698345467b2dc9213e8b34d022c48b21c82a7d8e6b23a4a57e24f65649114e44cca5a60b13dabc4c8995a8cd468992364e16a469ac7b4da8e4657c1d249daca5ae966489dd75a73123a2f49f212af19a17b114757ed328c66a765a45891acdc1a6616b593fa6e46474c73360a3f422e2e5b6b3152ca48f060a958ad533b4923acc76aa59511564c92224cd32d398dfc10e3ed9482d343060a132a9a59ac13ec182887192afa5a2c57899438ac8fe534fb4ede3248e93f59169a69312c51dacd545e91d4f8d627d7751c8e674f

set_option maxHeartbeats 0 in
private theorem block15 : ClosedState 218 (0x2000000000000008000000106000004000000000000000000000000, 0x20000800a00001fff400000000020000000000000000) :=
  check 8 9 15 0x34e2a8115934e6707126206669d13f6f15228da6ff22e5351534ec234e668b22e5cd4622a4a66307698fd2d52d41433496a0ac7b991c5185195d1e11166c9d3ed345dac51da61fa69c9e22276de07d2d553157f949247032724765ad3152fd94cec5190e45d8e45dfe3fe62282424b597c5434d2727b08a08b593c547e8fd4ca0a5ac743454723b3845c91a06cf4781b48b4795ede33c2baa5231fb17948d37fa8c4b6c21fb1794afc8a857938b58bb1e9e22c8bb1cff18f3105ea362a24e4f61246476de18ebf49d9c938fd4e6527f8af22e87b79050fd94afd274f298f95044588aa8d0f6f25e3e4a4d064e4bd358bb1c548b5c0c5a952fd8e89ad3e2f290a911d2d552a38abfee616ac72522d62e91abe874b

set_option maxHeartbeats 0 in
private theorem block16 : ClosedState 218 (0x2000000000000128000000006000004000000000000800000000000, 0x20000800800101fff400000000020000000000000000) :=
  check 5 7 7 0xbf2d63a2d5593e62a2d4c75be534b0af267117e927223333fc638b157ca62afb

set_option maxHeartbeats 0 in
private theorem block17 : ClosedState 218 (0x2000000000000108000000026000004000000000000800000000000, 0x20020800800101fff400000000020000000000000000) :=
  check 7 9 11 0x49c57a224b496b1c28c979472764ca62efd057a2d4a49c7cccd3e0f62c526af21a4a5f2a307b638913049a18f110f643be502a53f8c7126f966c5457946566fe0fd61a8c444ae57a2c58a2234412240ad67ac135a7ede116b508b63a968e5644fb4488a537f0d14fdbe671b

set_option maxHeartbeats 0 in
private theorem block18 : ClosedState 218 (0x2000000000000108000000006000004000000000000800000000000, 0x20020800800121fff400000000020000000000000000) :=
  check 8 8 11 0x5aca392399cec40d23064a8d6a7edf6764544565228c68ad63b0349c5bc8e966b1262669f9d93b3d849d3ed34594c127039d8a54443fc1636222b48fe99c6da63344fb4e464ec4ee223360b1b24e2669f14ad18db4c14b1b69c8ca77f18e4b48f13d64c5ed63f4b5c0c22cae9ca5f1d0b5b26525056193c546899a638d130d6a10c3f546c30a37ea4cb611ec945c5e9611621a3fd8f413fc544a45ac9d4697bf6762fc2fe1ac90b518e4fafcd3358c945dac48d62648b118e432d89795ec945c5c8285fb045bad63a2dc69a7c919fa13e8f82a22a39e888a8c3356b5194b463773

set_option maxHeartbeats 0 in
private theorem block19 : ClosedState 218 (0x2000000000000108000000026000004000000000000000020000000, 0x20000800800101fff400000000020000800000000000) :=
  check 8 8 12 0x19a96ccd2f1472324e2968e4442968f1599b1c4462aff1164b46495315698578af45b248a96588aa5fb2913e28c82a7cfe30c8ba396916222afd4fd652f28e4a65f7f12f4fdbe671b24e187290a3aa6530d0af94c5dfa256c784845aa445a956b2121448d88cce367712f4567622a7eca466c9ec63f468cb49cc6ed627c69a2231e1227ccd8addc499153f53f6f998c32369f13ec7958a089f63851952fd94ccd2f28294c8c27e2b27b39ac8a8b516a8aaa6521f21468d588c12c54b150c145c5d8e30c162b5888d32b315b08acaa458c26ca606ff3307f5193e14a9f57dbe367d

set_option maxHeartbeats 0 in
private theorem block20 : ClosedState 218 (0x2000000000000108000000006000004000000000000000020000000, 0x20000800800121fff400000000020000800000000000) :=
  check 8 8 13 0x8dac496d644351b5191bacb249d8b58dc14b588ea2b039d959595150a568c7418e7b9dc441b56a66c1636bf0c7436764cc2963ad1262c92771113b6484ed3f3388da42d5a3058db4c848f98a9051418ac344d9462d62b299d8848cd689ec99a7ca313e69813d6269d1cae22f1113e2b563093fa6e372326643486c544fb4e4634d1640cbfb5886a2c58aa5052524a64eb511d16b1581afc9991513ecf0baca62b3351c8cb78c92d652a384fc5666d39d85ac742fd6b2909994a3aff1095ac9c549755f99f2324eb794e976720a186d119b330fe5793f576991d10584abe962228d3047e986a97f86090588962b50d19c8f2d363905282d30fd8eab34b22b2394cac16ab1648b5828af4144a56eb5a5a4743

set_option maxHeartbeats 0 in
private theorem block21 : ClosedState 218 (0x2000000000000108000000026000004000000000100000000000000, 0x20000800800101fff400000000020000800020000000) :=
  check 7 7 10 0xa3cac8b827d1af98ac9c50446be45eade2458db0c462b33141126cd4b666978153338aa8e470d1118abfc4e52f27315b792f152c322e8e2b30929abead25feca0b119b65bd89fb7ad6b31199c6c4554615e1228d51c554a4450d0f9a6c552d69840851ad497abe1ac91862576588aa5fb29

set_option maxHeartbeats 0 in
private theorem block22 : ClosedState 218 (0x2000000000000108020000006000004000000000100000000000000, 0x20000800800121fff400000000020000800020000000) :=
  check 6 7 9 0x11d2b297a96c941420b115793ed312f414a8ac56a4151520b1169b1c11158b351a64bfc162b552e2a52dfb29

set_option maxHeartbeats 0 in
private theorem block23 : ClosedState 218 (0x2000000000000128000000006000004000000000100000000000000, 0x20000820800121fff400000000020000800020000000) :=
  check 5 7 8 0xa949d17498c91268296d163fc8a881ad652638af84944f74b

set_option maxHeartbeats 0 in
private theorem block24 : ClosedState 218 (0x2000000000000108000000006000004000000000100020000000000, 0x20020820800121fff400000000020000800020000000) :=
  check 7 7 10 0x12369a1c5fa4c49d265b1a73b14a6387f578bf498d39d9ec52ca5cbd6a0fe9f69a2c2128da59854a60a48e662d4849ec6889dafe2215311b4b4caea1266c14999a217aaf27cf723bf854a1c3fa7c4f8875f884abc9fc19ec2bc9f82a2ee71b

set_option maxHeartbeats 0 in
private theorem block25 : ClosedState 218 (0x2000000000000108000000006000004000000000100000000000000, 0x20020820800121fff400000000020000820020000000) :=
  check 8 8 12 0x2de361fe47b3c7fb0e965b063a4e764b46396a47a59ec69a2e33482888ad509b2d4491ca6362d48dafc9c99b051fb2f9d91d2d693a2e4e5718ed44b09f234cb58e893d868315192435151a32d6988db2433d17035a92745458cb58e22c2baa4cf7eca6962d213f8799c8c94c1469a2e30b058ddac3350382866a068aa8e473b1391630916e5051b45b2434d4a63be62a1f331272b8c745ac9ea22a4d11865f90eb52368a858d865ac70c35499efd94d2e9e2b440d46206a35aa0a22b035f894a2a99a8e473b22a2731d0fd5f6d7298185bad64e344b0c552991d2ece6b

set_option maxHeartbeats 0 in
private theorem block26 : ClosedState 218 (0x2000000000000108010000006000004000000000000000000000000, 0x20000800800101fff400000000020100800020000000) :=
  check 7 8 10 0x68c6c82b4c688c788952b515a23705589e48ba37812da869030b18dc155a3352788d4452c51b4d922b466d05f31514b34d22143a5c0d62247052970368cb416ac35487d02bcf691869dc3ed5e8110288aa592fd

set_option maxHeartbeats 0 in
private theorem block27 : ClosedState 218 (0x2000000000000108000000086000004000000000000000000000000, 0x20000810800101fff400000000020100800020000000) :=
  check 6 6 7 0x8ea6422b3122a66ccda711152468a52228eaa5a6d113b5189b0a92da8dfa12397a6c22b1154a8da6c9

set_option maxHeartbeats 0 in
private theorem block28 : ClosedState 218 (0x2000000000000108000200006000004000000000000000000000000, 0x20000810800181fff400000000020100800020000000) :=
  check 7 9 11 0x54d2cbf4145fa0ab72721fcbf60a9416b059cb24b28cd296de5570682c4413b5f8c35ac45522df1117eb717ea56091115998b0d93150b2c4646222d341484982346772329905222d39583265ea90f616b0d60ac497a72d3152619fc5a952162a93a8b166a1c2a4c14bef663a2df7470bf88909aa91116588a6c51d3e46182b145453565a784f962b5acc45f733

set_option maxHeartbeats 0 in
private theorem block29 : ClosedState 218 (0x2000000000000108000000006000004000000000000000000000000, 0x20000810a00181fff400000000020100800020000000) :=
  check 8 8 11 0x11123a88bf484a232722f3324e22f4b3590522a88b4d161fc28e4e99a7c42499be62a4b62e7d7ddbc96a0a6991722e91c569628cfd16a64c0e764bd232463e451d062b337d91d2132324645ea299d3ca591a445fa6994c5192f7e96b4ce5afb3b91722e91c5448cb551cec8b851d04f98a8d311191ad6765b1238a88aa5eb59d9ec5a91169a2d1e4752f18228e2a0a99996b759dc8c4b62e978a91536540c7ca831591dcc9794714715918f94443062a8129aa0a236f17db39411474d8aa227399bed370d

set_option maxHeartbeats 0 in
private theorem block30 : ClosedState 218 (0x2000000004000008000000006000004000000000000800000000000, 0x20100800800101fff400000000020000000000000000) :=
  check 7 6 11 0x8ebf44f63a4f49abee361035a9a71d097a95f71b6090d64ce428e1a8b88bbf5f6272a0c36760c95194a28c2d57e51cee070d1f6335398dcf5a22762bca37dc548db3563292768ba464ee522972f14645c5cc314691bee2af9

set_option maxHeartbeats 0 in
private theorem block31 : ClosedState 218 (0x2000000004000008000000006000004000000000000000000000000, 0x20100800800101fff400000000020000800000000000) :=
  check 8 9 13 0x10751c86b248ead215e3dc3592fd2829190d8e85a9f759475478d88d8b586c74556a22372f7da958222b0d64ce491891cd53a28c2a5a68b13954656fb8abe499a5a8a91550e46455232667cd0416b4b8bdbd3a4bcf945d8e2a4992a21d682b11164b54158ad428c42ac55e256b748d6a8d08b26a8aa8d52133595056a28cb157b261a4e5358dc243488f64a0a2dd072388f69842553234163620ab98b59197369c348d85197ed33f552162b58ad3e7645484a0a0eb6b1fb3bac845946b52bc518af58c5497bf6cf0d23622ec93e428d6ab18a9599c8c314a1fd86a314a7c91b61afc24e124265ab154d3c58854ac523849177ed0df631d2322ad30fb548a92656ab11a60af8dad454bf5f72f20616b0384c165729

set_option maxHeartbeats 0 in
private theorem block32 : ClosedState 218 (0x2000000000000008000000006000004000000000000000000000000, 0x4020100800800101fff400000000020000000000000000) :=
  check 8 8 13 0x56523236d31a691d9c30da70723619e8b9d92f18699c6da7310af28e361f2cd46cf77305b24e978b6b513ed34587b05b5aa2c454acc353ed39d9352b28490594d3c4d6126193369cc6365323634c96a83099792342448e2af96692d252fd25a22c9994c24849f315ac92724e2b37d94a5b090a99499a4a6b315839272662a653152a221caf548a39185194754ca5fa2bb3348e2b0db38a0a6b0925a26b0993909213354b4fe42666c70a3c266b1baa894a8c27ce64eccd2b8b64a53b12951c8d1b2389d95c82a7ede7f24e4b62a2fe529333c9aa222c3159490922af966cce9efb0564fe99b1c535598a92fb7ca5f743

set_option maxHeartbeats 0 in
private theorem block33 : ClosedState 218 (0x2000000000000008000000046000080000000000000000000000000, 0x800001fff404000000000000000000000000) :=
  check 8 10 15 0x56c4beb621b654be764bc9dc9eaac912993812551ace528b8a9292531d0cd94cbd7e2132f0a6c264f6108496d66425014865e40607291298ea42ff5ad2c2666a8e96a4d5271ff1d60929435932d0d12bc5795b4994b6586a5222a88ad417b1105952f3b4bd7a5362ac1a491564c3492a6a9d15f2999bec94890ad622129a5ad63a2224a4a895bb2a53114bad433456eca9788b05f629a9f14d4fc44a68b58ed2e4f37

set_option maxHeartbeats 0 in
private theorem block34 : ClosedState 218 (0x2000000000000008000000206000080000000000000000000000000, 0x800041fff404000000000000000000000000) :=
  check 7 10 11 0x47a9e92c9c68c34406e6161b9c9c4a6871526b0d4190d2bc93ad52f2d1438e951929310b5a6c943596f23b08a7b253125a3456b1d29f237f866d24b4c95350a54582cacd48b24b58ad0e534b272292c18e9390c19ca561a50c5aad2b3aa34b48e532b2924056a262ff0b558ca56e2528ba8898962c9098d956ec11594b5064e6beb58685fc348694b94ad63b3b

set_option maxHeartbeats 0 in
private theorem block35 : ClosedState 218 (0x2000000000000008000040006000080000000000000000000000000, 0x800241fff404000000000000000000000000) :=
  check 8 8 14 0x7d9e4097a59656b010ad7dbe44b45868efb7ca742bdf63ec5ad244cdf6f958899bec45cc5930d1254b490bed6222d119c9392bf251f7234cd92ff24e9d859ac5271372b918f9a5ca44cd1648e72136fb13345b26923ec26df7499092b1214cdf61e646a69923ee722bf2b4cdf29b19295a46b786827b337d97196be43edf216f96be47fc76db394eb041331fd06a107f4b8b71fc3fc9542b55e87cd854d4ac4aebf2f0bd5896e29213e7157ac4a6ac2534bda4b05372386859ab30d17e2fcb141897a4e8360be47da462fc99dbd2f2972392af53a43497ab42352759ad43e531a594b92b365309

set_option maxHeartbeats 0 in
private theorem block36 : ClosedState 218 (0x2000000000000008000001006000080008000000000000000000000, 0x840241fff404000000000000000000000000) :=
  check 6 8 10 0x93be42649192af497815b5fad88da5cbe4a93dbc3ee5e3249ca5b5b959495cc9a935535362b3492ba83b2bed2b91c34938993e8a5cbede26b338692b2b72d2024965e95d2c95c8d9b29

set_option maxHeartbeats 0 in
private theorem block37 : ClosedState 218 (0x2000000000000008000001006000080040000000000000000000000, 0x840241fff404008000000000000000000000) :=
  check 7 10 11 0x1291874b13e45cccaca8e193654ce532b2969b8fb26ea39294d8684ae8f2916f4e897c149bd3468ca50228d9325a8a3426e9995adc1068d4b42f69a4fcded620292af451e4a9d4bc3469e173b0cf603291a22c4bda6cde964465727

set_option maxHeartbeats 0 in
private theorem block38 : ClosedState 218 (0x2000000000000008000001006000080000000000000000000000000, 0x840241fff404048000000000000000000000) :=
  check 8 10 14 0x17b2b2565f9235e888cdc9bb25230eefb58a6c275014dc9592b3da7d7a5341235ecdd0d4dd7c44488cacff51588abcac4bcf735095ccc4865ab17ca6d5a970b186a964d54b192485f22fd2359a6e5ea304dc941f76f92a74536a29acdd42234835984ccdc9ba356e8b09717b3704f9b966a3b58bd059d964a9d0f680ca45357a4d64337a593d95c9c9794f9193d9392f49ede48c4f4b14b8aa9559ec46424ce465bd7d3526a4d42c6974d9ec9e6e26f2353420489246831c5629717391a8c51d4d29290a5d622e72351db495adcb2cd61ac1

set_option maxHeartbeats 0 in
private theorem block39 : ClosedState 218 (0x2000000000000008000000006000080000000000000000000000000, 0x841241fff404000000000000000000000000) :=
  check 7 9 12 0x21b3b13b45bfc4d89acddf23e55e2d52f1376545935039be6a29a8b545cde224445252eb115182949888af4c8af1054b52f4958a6e1afb2723fd4988c9448ed25895194949292ff1427c84f9172b2b2fb252595f29ba8a87372b32388ccc94925908bd1ed0548cb5ca45e96a16e8b24b5195cde2327

set_option maxHeartbeats 0 in
private theorem block40 : ClosedState 218 (0x200000000000000a000000106000000000000000000000000000000, 0x800001fff484000000000000000000000000) :=
  check 8 9 13 0xb533451da72319b210b12d2bd5a8b4c0d9a28ed391925126d3282fd88a3c5a92f64a22267232d445a66c95189996a970d611ac91f552a314b2256a4cd4b59d928b16252445ade0b216682359252c9296aa6a557b150a4a4d5b82866adc4fad4525a22a64abdb2c85a6ff0d3b39411f2acd3c51941b3c74b3c9c828fd52ab32f4e8146835bc84a5a5a146c914ba7a2d9a52da7157fdbc969924756a7e858c84a4c9c64bf59a2a52111164ad490a828eadda72917a90ab219b651a7594964610ab5335258291d1fa8eb4533aa92941417ec113ed38282fcaea3a5dbc28e4611154a7cd35f8919a69faccce9e48c9cd543060a2cac9a5d74a594baab44b28cdae939116cd0c15b90e4e53ed32534ba7dbee71b

set_option maxHeartbeats 0 in
private theorem block41 : ClosedState 218 (0x2000000000000008800200106000000000000000000000000000000, 0x2000800001fff484000000000000000000000000) :=
  check 8 8 13 0x1652ca1a3399ec444ca42484a90994bafd7a264b71e43a97a1d532214519f56f9560c74294bf4f82dda22debf1a24cad53f590b52f6ef5514fa4d96222965485ea8444ad44fa2d8369306294bdb2d244c8d15b97a132c131ab5b457e11e99102529325f14b25c9bc1a2c26ca4daede1a25fadadd6b598e8cd17a5bd7f5919268869b44cd5b949324a560cf45b95217e50adc50a95822fd7b1da6bf45beb2424c0dbd33a686393f591a63458218e4fb357b4d09eb0434d9abda6cceee24b4d44549b2d4431c17a895ab055d8e882dbc48e9292e0eca13db4c76d727

set_option maxHeartbeats 0 in
private theorem block42 : ClosedState 218 (0x2000000000000808000200106000000000000000000000000000000, 0x2800800001fff484000000000000000000000000) :=
  check 7 9 14 0xbf2ca2e6c18286495e96594bf29260c1447a2e11ec92fcaeb9d2d461fcaf3fc4a552870a4da4478c13f8535128f29a7faae4cd64a43f8fb4db9adc536e60ecfe9f69dbc9485ead63a18ea32a2bf16e336ca5653ed38287eca45796359057b25a67fd96975b27a94864aa69a2f48ea7eb217e17b59325a74daa84f88aa7eb217a9ed6529bbb4e4733

set_option maxHeartbeats 0 in
private theorem block43 : ClosedState 218 (0x2000000000020008000200106000000000000000000000000000000, 0x802800800001fff484000000000000000000000000) :=
  check 7 8 12 0x3248eab333222566ca152bd8ead4d12ca979094cc17b33accbd2e42466a42334bdadcfdacc5cacacb472ca64c5e8754cbf6b32f5f91d3453369d5450929668bf17e8eb056e564c11923257f2fa8804f9cd6ebd4c8bd2649ca3492a7d6b6509d5e95d242995a9831d69c14266124742668e494f6d3578c923a578c92c469abc7f8f2b2326cb2f518b6dc40a55ac75fb592520a8ad54b1db88fdaca8e2f4b

set_option maxHeartbeats 0 in
private theorem block44 : ClosedState 218 (0x2000000028000008000200106000000000000000000000000000000, 0x20802800800001fff484000000000000000000000000) :=
  check 5 8 8 0xfd20a7ecbc5f8306431daa894b26124153daed9469866a1282db4aabf65e416734d

set_option maxHeartbeats 0 in
private theorem block45 : ClosedState 218 (0x2000000020000008000200106000000000000008000000000000000, 0x8020802800800001fff484000000000000000000000000) :=
  check 8 9 12 0x579395b9a25b1922fd322fda27b0b768868b04d2b28a8b44f6a31628e82c6ab174264634527828fd21268ac460c769a0b732583513f531246828d12d4c97f8b15e89cb44f755bb88b574a696e5364709b2acc2aab530646828c97e868c16a21d45eaa2b523ad169a6c7e864a97171935d5081fb498eafc2a6aa41692b35b85fabb1da8882a13214e448d833d0c9a5bf42d63b51bb8a4adc4e4c99e9335d24709b2860c8ca5c249cb469bab

set_option maxHeartbeats 0 in
private theorem block46 : ClosedState 218 (0x2000000020000008000200106000000000000000000000000000000, 0x8020802800800001fff484000000008000000000000000) :=
  check 8 8 13 0x2cb27ae8a5324bfa582dd3e8b828bf17eb52dda6132bf34e623345bb4c6096a25d7a978972dc52d6aa90b75ac9d62491512dc66a0a9f51905459a68125225eb5b2a0a69b1e9222ca4b34458a3146cd91aa49cadc5f9655bd442dd7e64bf4b28972663ad3aa95d3443264ea6c8c589923255e34d7f4b129132a322e973123a68869e64ff25222ecac9a58d11525956eb510966a34335155a8aeabcf72791d2447423aa368a3426582a19184ca8cb75f8c916e0daa34d8c93dafdfa5945fc76a24755d23ad169d54af83

set_option maxHeartbeats 0 in
private theorem block47 : ClosedState 218 (0x2000000000000008000200106000000000000000000000000000000, 0x20020802800800001fff484000000000000000000000000) :=
  check 8 8 12 0x2d45fc4411148d244baa57e223332224ad2536bd2b244536c92b21fca3a5eb34b897d955916551cfe7b28e15347bdacc9796216347bd91717b6564cfe99a6d7e3445a9a31108db2d1da7550b36092511264abda63342649f5ab4c860a8a7eb2a3b44a3c944d9a7933fc142cacda4899c74b2b36aa2bc3044f89f57b3563830b0b3653331258484f97a4ce7aa1609fc11a5ad2525b28c11a25ad263a48457b3652a9b684f484d55674793899a7c9985f8a14fb05322bcbf24a7f293335e94c4c860a6466b27062d464c94fe4f51d99a6da723

set_option maxHeartbeats 0 in
private theorem block48 : ClosedState 218 (0x2000000000000208800000106000000000000000000000000000000, 0x2000a00001fff484000000000000000000000000) :=
  check 6 8 9 0x535350a390bfc4754217a2956b1d7e9211833511d6096afd51929152a6a345ec74469f3511218ecd57f17252b28b14d612149b2ad2fd34e3a32535474af27

set_option maxHeartbeats 0 in
private theorem block49 : ClosedState 218 (0x2000000000000208000000186000000000000000000000000000000, 0x2800a00001fff484000000000000000000000000) :=
  check 5 8 8 0x123152126a9639170b13e96a29ec945aa547151460cd51ad62f21

set_option maxHeartbeats 0 in
private theorem block50 : ClosedState 218 (0x2000000000000208010000106000000000000000000000000000000, 0x2800a00081fff484000000000000000000000000) :=
  check 6 7 8 0x5ac5d0916b03242d324648cfe45ca3a436193b34668b4d0ca1cbc2be872307b59c9e12146fd4bc5361249d9a0a554afdfa651755356693d062ec9

set_option maxHeartbeats 0 in
private theorem block51 : ClosedState 218 (0x2000000000100208000000106000000000000000000000000000000, 0x2810a00081fff484000000000000000000000000) :=
  check 8 7 13 0x84c8c93a72908a1c8d21b8be492a4217af969c14918cd20a7f3f4d390d6449d62206d33f52f48ca3c9d7b41054c564a5664214d83aa65e5ac49d7cb29f3212927cc564e16b151fa5e9595ac862ec70a0ad4a96488124e06146c915228d934d848b54262e2d484a5ebd8a89317bb2cbc424b55ed064e29b0940c19269a4e83270c0b4e8f23b388aa4f41282504b593c5d23a7846c24c90b58aa46cd16a8bb1e868f

set_option maxHeartbeats 0 in
private theorem block52 : ClosedState 218 (0x2000000000000208000000106000000000000000000000000000000, 0x100002810a00081fff484000000000000000000000000) :=
  check 8 7 12 0x4851508b8a9259095c324b2aa64b2f1525064a3e53523a50eb2b590c5c668b12cef98288315c6b69834d17150cd22e2a2f4cd8ba4c8b88b45e2a7f64c9c599a6a38a087eaf66b1d26aa0c9606146fd2362e0a57ea8c7e99a8d978b31fa69a8c28d82b105b3f95e40c53d359282d60725699ad7ebd2b80fea560962a309ac960669afd0e0ffab1464595ca091d90951146fd4d593171fa528fd43864a2ea92e6fd51cbd8f6f

set_option maxHeartbeats 0 in
private theorem block53 : ClosedState 218 (0x2000000002000008000000106000000000000000000000000000000, 0x202000a00001fff484000000000000000000000000) :=
  check 8 9 14 0x182fd3fc2f4a0ca45068ebf83abc9b8a94745057b1583b4c2be2a4a5335aafe96a0a41464ca417c9f93b1c6695e45c19ac1b24ae25acd4fc9d8e47b99332533d2527c93ecd09f409153f59241eb240d8317551e4f7366d04a3c15062f4a30992f4ae45503115a3c1d6e8f12db096f18e9393a7c16f0796bfda617cc123ab711d9e8a7c459a9f1354f84e93d50a7dfb173fe6e8b0718b92d8a85eafe6a7e88ebf5462dc2663abf3fda616a4b4bfb7859c248bb3652af11d17b1583b4d375b

set_option maxHeartbeats 0 in
private theorem block54 : ClosedState 218 (0x2000000000020008000000106000000000000002000000000000000, 0x2000202000a00001fff484000000000000000000000000) :=
  check 7 7 11 0x10921325064d05fb15092c16425062b611a24859a4b686505fb292824159a2f5a62fcb14244b6831526a4d5a725212595591a69ac9509909418ad858e19a69c8458a830994c1c3352e698d33364a34c59b262aff

set_option maxHeartbeats 0 in
private theorem block55 : ClosedState 218 (0x2000000000020008000000106000000000000000000000000000000, 0x2000202000a00001fff484000000002000000000000000) :=
  check 8 9 13 0x4b43396abd10a345831d25b6d0f94153a20ad12d63a3fc5aaa57b51094afd05688bf5ecd44164a9984fafe2ecd17e4cd825656a506c225dfe504524c23042fe2ea3aa95f96aa58f1525245eaa45c92d944ba36be5644be2f41a88bd13792b245fb066b0919a2524a566a3a0852acc60d4146a8d6a2529ba8c518d18eb1d7e17a2d54abf12e4d54131b595f8bd2958f6f22f2997bf4a0933909418a8a0adc2d57b15b78a94545aaf58e2a490adc4c9215bad65213390a5c49642b77fb4c84a2a51d3592a8220b2128315978fd2b2b58b85ecd54116a439460b55e95d5f2f2b317b792d12564ad48bbf4a090590896a5e8645dfacd192d3948669417edbc58a821fa992827f5fa8e6e0990a927e4a99af44c93eb590b4dfe9b

set_option maxHeartbeats 0 in
private theorem block56 : ClosedState 218 (0x2000000000000008000000106000000000000000000000000000000, 0x2020202000a00001fff484000000000000000000000000) :=
  check 7 8 10 0x22e930fd13ecd13ed3a684bb34d31a75983ccc5065e25cd35660e55469d64506ab7f4edbc9997369bfc978c925e4e8b825e5e8ba4ec234dfe304d31a64bd9245eb21a6bd2d567a0d843266a69b1ca69a629ad3a7bfe668b

set_option maxHeartbeats 0 in
private theorem block57 : ClosedState 218 (0x2000000000000008010000006000040010000000000000000000000, 0x800101fff484000000000000000000000000) :=
  check 8 9 13 0x7515a9711e45cb515a9726a4b2305aabeb615b99abc15e76689fcea8314d849055864209799c2499a2f2140cdc57a562d44d8b5495473b09b5ac6e46257499b883d6c3f8599ac7551ced06b72b61a22356a83b0883276974c8a32345989b5ac94a79752669246d4792cec8194d92cae46112495375b10916b034dcae6ea912b9294f8b8a38490d53454c956a13340ab481c968216b2118ea7c6ca7a12ad23684c448187b46e97258281f29b95ccc22e929ad462865703050cae22136a156c866f511094860a598b510963a4c4b8b391925097a4c86963feb67f3d89715e9324a45eb67f2064556b96ccd37431091178ad2484cdc82937849ee9620668a83499d85988d518454d6a35ac8e3727

set_option maxHeartbeats 0 in
private theorem block58 : ClosedState 218 (0x2000000000000008010000006000040000040000000000000000000, 0x800101fff484010000000000000000000000) :=
  check 6 9 9 0x12534cb2a2f5b0a37c91a495a640cd354cec829471b0bf34eb61e64aaf09908128e4a8d84840a6c8b88b9ba349b92b1476b45b4df2b7

set_option maxHeartbeats 0 in
private theorem block59 : ClosedState 218 (0x2000000000000008010000006000040000002000000000000000000, 0x800101fff484010040000000000000000000) :=
  check 8 8 13 0x12522c548ad86cdc22e2a256a184d2c5195e1faa5c5c44c355a3f445a4e675987ea8caf1fab30611aab48b410615492b578af33820612bf4ec57a2d468d28234c56bf42bcada0cce1a2bc4ddbe1252e2f2f1379593b1a62b5fb0da08818b32048ba5c564a31c5f9fc3f97ea12066b849ec08e7f4d87b34c971173f92ea11f28b9a615dfaa35f8c91357c8fd3dafc88b4c0fd39a2cbe9757a64445325f931212b5c9c84845cdc4cb4dfb2b64899102bf2062cc40a56125ac488897ecae1ac9a09110a98688388b4481afcd20fe455099584aa2c36c260653d5b8bb242453645d1151b444196645868c45a6a946881a0c81afc8aa064552195b4df2b7

set_option maxHeartbeats 0 in
private theorem block60 : ClosedState 218 (0x2000000000000008010000006000040000000000000000000000000, 0x800101fff484010042000000000000000000) :=
  check 8 11 11 0x9c8eb4b2862d6764952716739a594bbb9ec548955a8b32d676276a1969250fda492b2ce4b650ae4c4849b496831254254339a5a34a486b2727ba79732eb490ea879d8b317f17add0436902599411ed5a15a41a04256827b458ad292b8a468104aa6cf69110224e86a0e9e2b448bf693415aa24a0881d056a102b5469521068d848a3146d37c869cac4888d2b55284d2ca78d395ddc59845ace7645eb684d04b0a86ad8d395be4feb7

set_option maxHeartbeats 0 in
private theorem block61 : ClosedState 218 (0x2000000000000008010000006000100000040000000000000000000, 0x800101fff4c4000000000000000000000000) :=
  check 8 7 11 0x4b491acc9d9254dd2d5295791afc2365a7d92d495621fefb24e548a986ac43da5a4357ea59082a451ce6dafb8db1c21d1e12f86cb486a36a307f13ca252e5b211063a83ee43074caa58624c8e9c51b1078e841a961b2d0fb83c857ed30d33587f0d3a590396a3cba29703236d3258fb2969ca0e8da4ed308728e730346838c8490ab241e5a25b0da5b4c69a861a75996c0cf61c47b28628649b0c0ca594b91c2562b5

set_option maxHeartbeats 0 in
private theorem block62 : ClosedState 218 (0x2000000000000008010000006000100000000000000000000000000, 0x800101fff4c4000040000000000000000000) :=
  check 7 10 10 0x28486c84468bf90acc56d4b9087fc7441d46915bb4c51d2a4844b4db1d1468d6996625b2f0889b51e4ae128d0349c4969112da3da6a563aa446846a5e86938ff2573723625e56fb4b4a69255f90d9b94d4961221b3b96c0d5225c223434b85fa5e367b24e46eda49483d8c8ddf51a20e7a52c83cee5b0327a13c43a5c3eeda6b142a1aa33312f7dc1e9a4f4838a1c0cf68d92c256ab1

set_option maxHeartbeats 0 in
private theorem block63 : ClosedState 218 (0x2000000000000008010000006000000010000000000000000000000, 0x800101fff5c4000000000000000000000000) :=
  check 8 9 12 0xbaa352d0a1c88a1ba873446fa2a69a5b55b5115a968877dd0c276a5a0d6a5454d2b5f7270b58a87dd254d54a0a1f7494164f1b0c226e5a1254ae468d22e92a6e4dcfb512969dcb55224a496d32b2d296cec1ee96456574329a4ee5b275ac0c1f69a2cca89f64a12ec307d236e21f5535125a958830fe7b7dd0c3ed0727639251464b52e30c9b28df649492d0c54d466612e8114b2192ea9419c56a0fb2512e534fb83a04a6c343eaa55f09

set_option maxHeartbeats 0 in
private theorem block64 : ClosedState 218 (0x2000000000000008010000006000000000002000000000000000000, 0x800101fff5c4010000000000000000000000) :=
  check 8 10 11 0x1032dc8b897848a0c35033088697d16ad0a3568a1a128bd2c2848f51bf51a494fb97aa45f8a327b0d2a5f645d2f2fca24ac28e9292d2e061b4b717e7b0f22ce4a992da4165e1ec7da8e0ead24a3ed7e4943d9f6bf1f6a383a3612af046afc5988d579eeb620aaf2a65629a5364f41143ad9278b9272bd172d8a8a915ea32a22be832f06d184b335afc5264a52ca5cbe2ea515e50857d061a4bca5d062e7d7eb1c4bcfd15afb0ad3fa2e1a27afd888a90ada0ccc4a95e2bd52fb14612ab73fa2e2ad3

set_option maxHeartbeats 0 in
private theorem block65 : ClosedState 218 (0x2000000000000008010000006000000000000000000000000000000, 0x800101fff5c4010002000000000000000000) :=
  check 8 10 14 0x15134c869521f656d2682fd15a9185ac8c5a8c72555afb3d84a86d56a0456cc52d61d64568af31dfa31e5a8d92531e76048d251afd15a46d4ac77dafc284da53e4e07fd95fb4f4187ed3c3f69e15aa9a1d94a7a8763928a0cb4599865449e5bab45195a5485ba34b54899308b2cc795195b75a084ba46a2fda4816f4f7edc42cdfa2a4b756b0c508976185baa51b2b0a3051bf51a56d4586146fda0c5eb74b16a2d4f615afb6186115ac314ad3097418972b692b51865a8b52bd16122b5599e69630c368c2c70ae5ba62ad95b16e6ba5c5c5095ba5cb43d91645d6644586a50c222c699fa612792db6ab45983da2ce2888c322e3f5064340ad546143a5c5c34e6213b5aacafd12d63b4eb741979412222b5f62d64ec70ad3c8ad24e31e5b415ab4d2a89

set_option maxHeartbeats 0 in
private theorem block66 : ClosedState 218 (0x2000000000000008200000016000000000040000000000000000000, 0x10800101fff484000000000000000000000000) :=
  check 7 8 10 0x3049e92ba1a5c40c60cac4762f4350cdc86a4abf90d9dc8c9a935668ad9694ad62cd12f90a4626cb0aa64abd15251cb0c8cfec18496118e27a52a6d824f59b5f50e2afb19a48d41609250a95e8bd66c860e25e48e7b612c321504485615eb34a095b3ee7a9594f1f75b2837f1f7613f88b146fb14630cb6954fb062ad3

set_option maxHeartbeats 0 in
private theorem block67 : ClosedState 218 (0x2000000000000008200001006000000000040000000000000000000, 0x10800111fff484000000000000000000000000) :=
  check 8 10 12 0x12124abd2362c33119a4bd525f8a963c949891b31e4ab17dd1c4d96d8d861eda9b92c8c544fe23691c843aa572d54861a5c48d2f2d2b45a97e254a996b053617e50993ada4618258a6e7b375ed643ee42205362c51a0fe490fe7712e12e3f9257e812defd6088a9328d12a48d6a246cd5085092b48eda7f60a6c15924edb379093717f2beb717b7bf57b410a96392d618bf23446d7e17f0da0a659a236bf116996095b15b8d84faa454c6e4afb29e92c8d7b35

set_option maxHeartbeats 0 in
private theorem block68 : ClosedState 218 (0x2000000000000008200000006000000000040000000000000000000, 0x10801111fff484000000000000000000000000) :=
  check 7 8 11 0x2b7172071d21b6917e69941b49170bf9bc6eb223a1a65fc76376922e50cd32b7618aa375960cc44d45097e7daa49a84bcd6de1f7351871d26e4d5f6bd54b1c20ec34c90d20f3508b60899305377fc7552d304597f074f917a090724648eae4d60f6515155e1b415e91758b36d250c305462fc51c76373713509b58b352e19a9b5f835d6c294bd22ef76169c1eb321

set_option maxHeartbeats 0 in
private theorem block69 : ClosedState 218 (0x2000000000000028200000006000000010000000000000000000000, 0x10800101fff484000040000000000000000000) :=
  check 5 8 6 0x1f32d4247fd6c445927fcac31e22564a6cde123e4af95ec70c7afbfe2afb

set_option maxHeartbeats 0 in
private theorem block70 : ClosedState 218 (0x2000000000001008200000006000000010000000000000000000000, 0x20010800101fff484000040000000000000000000) :=
  check 8 8 13 0x11d524f9276959f69712b9b90d09f2be22bd7daa44351229292c444ee92292a330552ff2770d7d8a49f2304b5548594b554a5c3fbe5371145e6ecd1495f91125ea956488ab2449594c497a8ebfd25829b7d91714628c2fd2e9b2a5821775652e9b66c466f1b1414ac52622fb90871534bf0cd90bee1a51c4d8e25dd5b4bbee363eca929a535021529b88ad41f681214ada091ba6b343357a3352ba0a9a9729a45d92f99bc24436824366f03

set_option maxHeartbeats 0 in
private theorem block71 : ClosedState 218 (0x2000000000080008200000006000000010000000000000000000000, 0x1020010800101fff484000040000000000000000000) :=
  check 8 9 12 0x9513b4acc41f5f6f91314abfc534f93f8ad9fcbf4b94d1f6bd12e3e881649c55e12e51d054d5a88922291a5c3e4fe3e461b791148d2ec19bc24648c95791d24b095a90d9dc0c928af25c594959f74184ab6710fe28249a055e21297ada0e1a494849f2a307e970f988a2e819312844bb44225429f0c96092e25da281849fe6ecd16a9d8ff2d656435f64448ba22b51fe444fe4355efb6687dd8492c4417a57beeb3210fb5e864c34bd60847bec7db259b318a937819251114bcac98a4afb262aaa9b0d051cb6b2aaa9b3784aa414d86d04256c33ed8f3164827afb66d85f221a8ab24456c2f9819252224452f2b0af51bec9695b4ac56e2a5b56abda096598c34334c77d888d06562832b08951becfe12e9b5fcde128d

set_option maxHeartbeats 0 in
private theorem block72 : ClosedState 218 (0x2000000004000008200000006000000010000000000000000000000, 0x81020010800101fff484000040000000000000000000) :=
  check 8 9 11 0xa6a3a59e774117e5653b4b9598a825e1a24ecb4926f5966c8412f7da4749b282259a990a35a96b66b06822d4fba6891a24a6a5c13e99535122052ecd256a6a46c19b8aad1c668cda4c8c8a947b789717ec13366f4d04baf56a2d45aaf5821a2fb0449cca18bcdd9b598dc24ac90d0c17d84bb3647552d51d12b3ee0f599082ab470c17d8cd19ac18dc8e93651232ae8bcde424dc995e8c14de5b5926e24b378dd3612a9

set_option maxHeartbeats 0 in
private theorem block73 : ClosedState 218 (0x2000000000000008200000006000000010000000000000000000000, 0x4081020010800101fff484000040000000000000000000) :=
  check 7 8 11 0x4ac566632d146fb0fb51c6c21abf10d98cb47f9493fe77232b221a7fa38ff91bee2a2ab2321afb8db044c62a1f29b0ff90a5e5a0ff90983492362928f21e2b591fe243498dcbca498e12f498dd1df62bc9b21a09786a8ecf3b24a1f69ba4c6e46cd121aa8a3bec4dc8e92a68aca8efb638bf147a4aaa33555ac8a4d94a4cbd46fb0cda497faac8e3709

set_option maxHeartbeats 0 in
private theorem block74 : ClosedState 218 (0x2000000000000008200000006000000000002000000000000000000, 0x10800101fff484010040000000000000000000) :=
  check 7 9 11 0xff1a6293217fc44a1be4525f21f2972fc988a1aa8f93e89545b4d8e3ec969f7497fa940d3a4d062250c40982d37cb3456e1231ca4b04ac921aa916a92c26391ea0be5a63e47caa4335fa4855229b5f848a6a82d37cc3433552ff7daf456a9228eafd96622547eafc6987130916ad17e5fd9a28c3f5f6cdadabe82504d32fca48bf286833b11e4a8cd30cac69a2d8ec9

set_option maxHeartbeats 0 in
private theorem block75 : ClosedState 218 (0x2000000000000008200000006000000000000100000000000000000, 0x10800101fff484010042000000000000000000) :=
  check 8 8 12 0x18ef92462b456b4c4aa7a526471b3fe22504a4c4586c11fa3e44faa4549118dbf42d59a11acd388849451b3fd2a9b1fa485527f98e837d890d543fd3f491ff5f9183e84fbed1112b1bacb048887fd955990aa49192f63be5a6bd0a4b1f022ce91d245e8958dcf62230418266af5361a6c751bec28d821f6bd50eca8b0c7af8a169b0e62555670af8698e2f4cd50d6caa98516a87a493b19b7dad8bdac95915963cc463d6e5ad30872b71786bf682c9

set_option maxHeartbeats 0 in
private theorem block76 : ClosedState 218 (0x2000000000000008200000006000000000000000000000000000000, 0x10800101fff484010042100000000000000000) :=
  check 8 9 14 0x9512aad0fba4bfc4aa7a526471b1238d92354c743ee424f4d386be44c45b5a6c73484344da06460fb45a6e7a1a67da2c56a054669a492318e195461fb214fbecbf548afd8434e42c77ca949591b223492b241a2d6a4448dd64f969b0c31e2234cc77cb347c8ac953213e6aa20f3b0d363d6e8243561236435f2d353e46bd2b6334255470da48a19f68db04a6a365668622d1b50e061250c91cf41fb91b29f234e4749889592be1a755bea3469abe17f0d10d60aa45f916c77dd94ac8d3aa8869ff5b4aebec3988fb15a4edfa63dfc31c86dfda7312767d8fb7ed2445cc73fd9aacd6e82c9

set_option maxHeartbeats 0 in
private theorem block77 : ClosedState 218 (0x2000000000000008000240006000010000000000000000000000000, 0x210800101fff484000000000000000000000000) :=
  check 8 8 11 0x29b1724757125a8dbc2a5f62470924a98bed7e53d09272fb27323ac951182526a339a5d94988d34a8a8d2e4b7709b4b97e535592fe920c14aaa3394c69623c92ab456a6cc71255687ed2536a92ca306b228f494c5a6957db0c5fa46444aacc4869233ed9b49548af2e35b19b490a992a62a4d2c17e8d6385aa4a9b23552fba88c71172a5f6a30fe84ace4eb10c73f6924a87db1c5d692955889548e7a146c712f8ba968b12e6992fa5b0c8885f6b3518bbee6211157866a55f643446d245ba5586d325e3ecc3a4d467289

set_option maxHeartbeats 0 in
private theorem block78 : ClosedState 218 (0x2000000000000008000040086000010000000000000000000000000, 0x210a00101fff484000000000000000000000000) :=
  check 7 8 12 0x56d3b2773915151aca61866aa672fb1fa1673b3ed5b66d04618a7cec49676cd52e832d1f6a0c8c7d8a922e7650c4ab0c56986fba5a7b31292b8949a08fb5064656c5a98ea8c1e5e3ec9695aa314617b7da887dd9487a1b1c4f5864f5f64f65ad398a243ed5250d510a959e935f6384b445d464ed8e56c7b59b364b5f0a11f650a064b51a0861a344a856a8d867db047d88d14619d1aa961b1e62b1

set_option maxHeartbeats 0 in
private theorem block79 : ClosedState 218 (0x2000000000000008000044006000010000000000000000000000000, 0x210a00181fff484000000000000000000000000) :=
  check 8 9 12 0x2b5471725ec70c726d6260860bee4749071568b7256536467f0b716e7f204a6ad52a5647dd34e2b1c0c243ee9a4bc3ed2697d35833912634cafceece2bcb2a3457a2e56526fd10e28d86d3ad8a5ab2d306090eb56985adf42d5a6c78395f8bd6c45eb3499683597b3fb4e47410c3ac861d669618f5918f177d9172968ba2d6e182b108d97a8c2c43fb053717282282c18b88f17546a8d8efb102448fe1173faa58ec3af82b5474116549a8209351d065e8b0da3fb0da731

set_option maxHeartbeats 0 in
private theorem block80 : ClosedState 218 (0x2000000008000008000040006000010000000000000000000000000, 0x210a04181fff484000000000000000000000000) :=
  check 6 8 9 0x15b2834b15fb5830b51a7d06971729652d5250434e834b83cb419b4f50ed6524b5d05677d8a0d25679dc9c14146c26b6495392b741a596756e772f

set_option maxHeartbeats 0 in
private theorem block81 : ClosedState 218 (0x2000000400000008000040006000010000000000000000000000000, 0x8000000210a04181fff484000000000000000000000000) :=
  check 8 10 11 0x92a5a1fcec98d2c9692d2a51f2b0a0cbd27a5888a5657831522bd9a2633b2825064b2f46d6c4690796911958af4ac4a9867b1064aa2c8b93197959959af064bca88b596d0531ada2411b2fad92f95852afcb8927a887ed6d25a0d2e2e49c97a230917a19a8393d0452cd3142bd29eadbf683253092b4951693041a35f6282b59695b2635f929412965051b2d2b614a54a35f7318b8fb42492c46561f6afa54a7a623ec7dd7d9a4ecfb58a0e4e7f

set_option maxHeartbeats 0 in
private theorem block82 : ClosedState 218 (0x2000000000000008000040006000010000000000000000000000000, 0x408000000210a04181fff484000000000000000000000000) :=
  check 7 9 10 0x4ec969532b07b9394995e0ca0a562a47ca828d96d6c9d92d9584ad0c22e4f17c19412eb174ac469418bcbeb6890b6a365e2828d3d92f958854942a65a5054b929ae2e505274aca0a4f171f2142bda0c94c222516931f65069656d412834b83907109b885ad7e82504b8a835b8ba365a284549428d3ecaccec4e549afc46560fba493b3ed06b12f6544d22e2b991f5141b364e7f

set_option maxHeartbeats 0 in
private theorem block83 : ClosedState 218 (0x2000000000000008000040016000000400000000000000000000000, 0x210800101fff494000000000000000000000000) :=
  check 7 8 10 0x34c9392748ef67f2b649e9e9285099afb9092324e919fc91d5c928d348d2a3c89517ed350c86c29d0c3698af34e5e282971495052e911094b941699fe470d106106fba1846ac4a5926bf928a52c22c69347296d39387b2a41627b49a34484a192b4e5ec7

set_option maxHeartbeats 0 in
private theorem block84 : ClosedState 218 (0x2000000000000008000041006000000400000000000000000000000, 0x210800111fff494000000000000000000000000) :=
  check 7 9 12 0xb7147b0abd7b2565867a5c42dd258d92520d3a9117d92ac51a28f6552451cff6193ad4638a895157d6cbe8c749a365e52c2d6a5d852b4f2974993d044898e8d863a8ea914ba8a9b1b9291b058aa69286d1e560af58a049315e5ad8f412c34793bec5ec7ba5943286952f7254e86685bd956a5945a9fef7492feb0c963616e7f2c252c97a4d7e1b23

set_option maxHeartbeats 0 in
private theorem block85 : ClosedState 218 (0x2000000000000008001040006000000400000000000000000000000, 0x210801111fff494000000000000000000000000) :=
  check 7 9 11 0xf27d48c7f923b2bec594d259512b512648eca28f652777563d047da823edfe504bf28e44512b563ac41ac959f6891172d6fe9d6084a8f29d2b652cfba1b1d63592aa4ad8e594aac44224adac35969b0cada1b4160ce4bf895b1e9221a7fd24ada96836188b14b63afc7fc8e2e0838ba1b5b27658575ac8ffb285893ebad6565ad8ff49d25f62eafb1ff650a169ce64aa9

set_option maxHeartbeats 0 in
private theorem block86 : ClosedState 218 (0x2000000000000008000040006000000400000000000000000000000, 0x211801111fff494000000000000000000000000) :=
  check 8 8 11 0x2558f592a42558e3f952c318e18f4128371a4825d62c7acbec16e91a545bdad6a2367f4bc46cfe66850d0450ac2b597b4ca1c8f2a097d6d4b5ab4c8d92b46da76b16e535a74f9ece47f891a7d41669239e91b0b57d8fb46e46cd127a088dbed12c75892311e3ed2341a344c63691afc2d423e8ec77d8fb46e46b1066a4d257d88d9fe4799548d32a42bc7f58c8c182891f6a92871798a56c70fd988bf16271aa8fb34e471bac88930d4148e7311

set_option maxHeartbeats 0 in
private theorem block87 : ClosedState 218 (0x2000000000000008000040006000040000000000000000000000000, 0x210800101fff494400000000000000000000000) :=
  check 8 10 12 0x7f1497f87fb4d27112d650526436460fe83242a7abda64ec137099789b8ba4d7ef91251ff4148e22127a59fc20536116714694f2828b69a749184dc8d7f0d7cadc1fca32b695b1d2e1f2910feaf14628e369711b8892584a864618f410579524fd26374d0a4c8e37251499382caa9a4c6e4711222097a5b1e9220c9292551d2d53215a9271470d2b219457a0d3611aa30f29b237598b893a8c938919128d3fa42af7ca04194fe1fd0625c918d8195027f5784ba3c870ff418fc49492a351e9351aa443844a34ae25c3f359250af3fd1b5b12e25e4f4713a2052e579fcf6534a1c44525ff3b08f15d0252e8f2741b1df6b1

set_option maxHeartbeats 0 in
private theorem block88 : ClosedState 218 (0x2000000000000008000040016000000000000000000000000000000, 0x210800101fff4d4400000000000000000000000) :=
  check 7 8 9 0x97a5a23a9550927a7dec4f5f7211464e47dcf4fe34d439793d12a50a8e4e48cad8b750c5c618fb48efb4390d8415a9f1f6bfa1820eb2fb9694b4b65e20d4325b4993b1c52c9b5f858a6c28d36bf282d39793913e57857db55f3fbec9eb4e5624442536970d6a325a2de829d095b08b7a0869d3cfba49fe470d

set_option maxHeartbeats 0 in
private theorem block89 : ClosedState 218 (0x2000000000000008000040006000000000400000000000000000000, 0x210800111fff4d4400000000000000000000000) :=
  check 8 9 11 0x6448ecc448d5b8d8b6a3ab50fd3fbec8b8fd7daa451a2e5aa76424bd1725a5089d0c396a5552c717f1b98d645a87d8c75a9ac4a87d1e56a0fbbdd66aa7f8d9fe2467dbfc8b90d7dd5449c25cfe6963ad6421267dbfcb2c6c8e8fb7f8bf17ead8dd5428dff2d98d24526ca20e2221a47696b511b4ae9a8eb4e9e095a5c6d8621b2128c7fa1a7921aa914ba6d944192ac37d84752a3fd1d3eb4c53490d95fefb49841b0d3d48c30d532d2d4518831f43ea05215ac753b39

set_option maxHeartbeats 0 in
private theorem block90 : ClosedState 218 (0x2000000000000008000040006000000000000000000000000000000, 0x210800111fff4d4400400000000000000000000) :=
  check 8 9 13 0x15922e56e8228d86c7292ff11b5f8568fe2a53ad3458a11431b5b95907fac952d361cc44e8ff2756a0a12d546ff16b1b5b84a8a31ff5ba0b4c698953f87f6187d0a345a256eb540ce45a869c9ede1fab54193b1213f4fefb4a856b4c7d8bea56567f6184752b3929a4c45495b2169d25fe1f75b25416a9ba492b3d18e1fa9513e4acf5f6c311d5fa46b70fd7dab613efb2f8fd48d2a3ec4fa4749246959ea2637110fb988bf4845a8977d911056c85313fbee8645d2d3ed52c712a98c6eb24ad273fc545f61f77b91c6c435175f85492aa0c353d7d80d3113fc750d5ac8446d7e5047fcb5f731a484bd2ab512b7d92f96898bed2da1895ad4b5a9afb93b1c97949a68bf4bc950957da5f4d249522461f69ab55bc343ec91add5e16ebf14b48d6eb5a4c6e12b1

set_option maxHeartbeats 0 in
private theorem block91 : ClosedState 218 (0x2000000000000088000000006000000000000000000000000000000, 0x210840101fff484000000000000000000000000) :=
  check 8 10 12 0xfb16b88d845660e4960a416c21594dad448da20e29b5aa5e1a7f8b516b2b17ea5c5c9d90d95d443e60b2763c8453536a5941958ab96bc3cacb9c8ebe4aea245c12b57afcad8e2caa6d9c979513dd2c8bd6c4be8257497ad8972d52b2b57892dac97a4efb24b4bb7c245aa4e4c6c24c5fe213411925aa622b2aead68295292a0c8e1b031239280b75ae86db230957d96e2bc8bda54993cf4578fb638af2ba7da97515f8c752d66524aedb647258483052e7daa49e8bab34fba4c8c7dd440cd59c8e93278895b21a19b653275591aa45557ea5d46431b

set_option maxHeartbeats 0 in
private theorem block92 : ClosedState 218 (0x2000000000000008000000006000000000000000000000000000000, 0x80210840101fff484000000000000000000000000) :=
  check 8 9 13 0x5656d2233752432505223371117dd26a29b192828a49499bd4622b749c29a972de1a22ea35b46054ba6c9e6e5347dd6412a7f5fadc4b993278d9270bda8a424844d98317518a5d364f37117aca9b0d26e56488d4452d82b72cb27a484d92ab717a4ac9d331b5a84da569092b5baa30d14da589b5f889b791126eb61ec93992fb0bd3dafcff1b57c2416b17868ac89fa8cac9289b8ba8e6e1fcaf5942b6fb13697afcdc204ff231377c9115a91150c5e4224b612d737938912625361288a8c495f69b8a69597dc26da9b0813266e0d64de0e46b7262117c1a8e13278db348d88bcdc8ea4f1b5a8bf29683989370b5306371724e5cc546e62b38349e93378dd361224b4b12548e976114d8b8c195cddf303

set_option maxHeartbeats 0 in
private theorem block93 : ClosedState 218 (0x2000000000000008820000012000200000000000000000000000000, 0x800005fff400000000000000000000000000) :=
  check 6 7 11 0x66cb45959a4963b3324ec5141498cd9494ba795923a5ce9aacaf4a0a3a626b29f02c527652e6c568a4b8f7b95f96c3503

set_option maxHeartbeats 0 in
private theorem block94 : ClosedState 218 (0x200000000000000882000001a000000000000000000000000000000, 0x800005fff600000000000000000000000000) :=
  check 8 8 17 0x4b57f0d212869094963abd0935f8bf27c14d86a3b6b5ccae1729723b054fa4ca55e91350592fd17a458bd0b6b949827b5982af53e325572724a1a3599e90da084fc144faae721a34d192b9d05fac521a283132a2505fb0db28a0e352723afd8289e9093f692ab40d8acd13227d0dc6a42475fa2d73d938b9345031faa8c36ca0bf0fd82995429f2064142fd3e4ec75429b62b0486961252252c15469e546665cc9f19293a0c36ca227411431d0649cd7b0d629414cc8195765142ad1564752350b164aa9

set_option maxHeartbeats 0 in
private theorem block95 : ClosedState 218 (0x2000000000000008820000012000000000000000000000000000000, 0x80000dfff600000000000000000000000000) :=
  check 8 7 13 0x1032d6485f765212a8d5407f46c467a126ab7e824d573d9381fe133d81b14274fa3f5560a55fbf52e4253d81ca453d6b498546ab092a2fb4b90516993a42b92224a60ab745b3c316b28696125a0ab9ec458b0940ebe59449b15fb331f615b55849032c2fd14f13687206b749db423a86a4dfa81d96523ec172934fa8450ca450bf41423b3f884cf4fd4fc9c4253e17f1149c0d8a53c7da5c90a2c4baae1115697d45d7eaa1f650a2d8aad96d142c594c259e3f5032121730967d5459e7a15984cf47ec7542c599b041630d9984ceaaa14358a2a25ec34436ca556672d668908cd62ccc31543297e82c64b334a606a9

set_option maxHeartbeats 0 in
private theorem block96 : ClosedState 218 (0x2000000000020008800000012000000000000000000000000000000, 0x20800005fff400000000000000000000000000) :=
  check 7 9 9 0x2869acb4928cd315471120a25a88a8d9a2f44d5053fab58f210c194a224f642d321a446aa50d25908c50c99692d63aac96c95fb171869099f6993e1824b45ec95531109d5ec74cfb4d3621c24a54b1496b36229f0d3b5a3d56f7

set_option maxHeartbeats 0 in
private theorem block97 : ClosedState 218 (0x2000000000000208800000012000000000000000000000000000000, 0x20000020800005fff400000000000000000000000000) :=
  check 7 8 12 0x13545c9ac9c9385bc848ec9d9a17a24b6d96c5da623ac12926991366c9c8bbf58b3d1f617d8bbf6924850924b17508a49fa182d37dc365b2926a13f7309f5cd26bd082a7e9e1829f68b35139384faf53d23b1717a69c96430123a9aa5244c89935b4c9c969357dc859a4a49eacb0511d275a24769229a346ca975ec4dfacf26a92ad22f4496d3018e88ed9c1fb1db9e3e26f70b0ca5093de4b03

set_option maxHeartbeats 0 in
private theorem block98 : ClosedState 218 (0x2000000000000008800000012000000000000000000000000000000, 0x20200020800005fff400000000000000000000000000) :=
  check 8 10 13 0x18966c0480c5c212c56388bb3488bf5471316e478c718f4389a4c3159a638b73309aa4a5e9ad3e3f429b11a0b145287ed04c71029d6296e264b496c348f0628c541d5e229f99bdc57c88df5779e89eb166627c948ad909fcac92590ccd8e293270a357eca969654b643010969214d6227fb1cf45444bd8e42cf149918a8cf643336689ecb48693d496433369becac8cf948c118aad404848c534d9b3d8e89ec74a190947536a115fa684ea7c4fa6d8aab928f717a6685ba3c5197a66a7da7010a3286a17ba630919a3360250cd30c525abd3353e51c05ef110d39e8bd25b1d063b463acd80828e1218a669ae028f17a2b6222f4cd27b1d80a7deeab93860ca42967b1149c24ec524ecd9ec25f6564cd18266ca533252fd133868c19e858e93337eb147ec962f6b

set_option maxHeartbeats 0 in
private theorem block99 : ClosedState 218 (0x2000000000000008010000012000100000000000000000000000000, 0x800800005fff400000000000000000000000000) :=
  check 8 8 15 0x45c41692294b12729dad8b719b6b80c745b9122c51a2ae6a0c182db4b696583883ad339c88c1bed6d4b0d092ced2b918d31a72b2564d95182895962a569d9412634d0eb1419725d4aeaa37360a9620b51a0cec5ad33a7cb61af71569d9f625a2cb4929e8f69c063a0c19eb14535414b556cd8bc9c60898acea3a585b547499685bb14b6b3646122d39288ea4b4b8bc0c6698a7d8cd1f727828cdab849546c548c9289319ead3365705819350ad60bec3355656c365a26292b1c41b0424d829520a50e4aad2564ad6e2475763b154309

set_option maxHeartbeats 0 in
private theorem block100 : ClosedState 218 (0x2000000000000008012000012000004000000000000000000000000, 0x800800005fff500000000000000000000000000) :=
  check 7 8 10 0x31c92aa4a7a56276c7929f6af09db1e4a1463fb1df6a115da7a6a292c77dc9c3fa569292b24a9596e7f0abdb6574757c2428d3b9285c9052deda92c26570304dc962a2bb2543857d9d4f52457c25f64255733

set_option maxHeartbeats 0 in
private theorem block101 : ClosedState 218 (0x2000000000000018010000012000004000000000000000000000000, 0x802800005fff500000000000000000000000000) :=
  check 7 7 11 0x51afd05263271a64352b24b175fbf419a4795f0d8494956d25266fb8a949495270bf2be1b2b7e91522a871258aa66525257ec5d02ab0a17e845542d340b0ca4a4e1fd2755c8aa4f496690717f2b60880c9c7ecac9390d4adfa41d2b84aad5eb7

set_option maxHeartbeats 0 in
private theorem block102 : ClosedState 218 (0x2000000000000008010000012000004000000000000000000000000, 0x10802800005fff500000000000000000000000000) :=
  check 8 10 12 0x12f0a3a4c5c9792f4ad5f09175a48a39292597a571513184901b9893a18b5a8cc322f011013292584a2b6735854c9657032769288ec064e11b172772523a98c9d8e4352529250cac47587030a1a7c5dfa16d19b3d959735ad278388b80c7449a5f0db4b4c2864a126d333656524c30b74e8a8a7587312622bd425753b2581866abb01938ab3f42aeae8b30e2a52d2f20609355afea331e4f311720735fa4cb6da4b68cf50a2d824f42e7152d8715f8b155db4509632557cae130515e126af52527292c115e518a30fe932bd625f49ddd58333146204a52b699aad5e20c57a044388745a9452a7254aad42c78a8bf22a4558ea12ba678b4dcc8a8a386d4482b043892f829154a952b14989999ea19aabe12fb

set_option maxHeartbeats 0 in
private theorem block103 : ClosedState 218 (0x2000000000000008010000112000001000000000000000000000000, 0x800800005fff504000000000000000000000000) :=
  check 6 8 10 0x63cb425a0fb2dadadd2a48c48e672d52b344b69e27a9d8ea422ba33ca55ae9f27485162b64b53b217dc144d6664cdef0d

set_option maxHeartbeats 0 in
private theorem block104 : ClosedState 218 (0x2000000000000008010000012000001000000000000000000000000, 0x800800105fff504000000000000000000000000) :=
  check 8 8 12 0x13b12d50676294bf7e849a2da72f1758a9361274b0b5a54b5a96932d69c5c15e3fc5692266266af58c5677230b78285cb4c4b5a73d12d5bc153a0bf49d050527a5b54969cb536212bf186524934ab4c829095f824ca14c89d61cb5a69bad94929ea0c3677071262931715bb6cbd6552a120b115b97a961ad328612743b6a7b0982818ebf50933a7933266a119eaf56d841fd4656d6d969334995157c34698b926648e8f672862852d93d2d4b498abec8e92119ab73dc3356ecf5060a33cc347467abe2a0932769d15ecd90c141f6cf57a67150fb30ca1c8e0a3ed3314b67abe2aadb090516ea09412968b69899c55f682d94a0a2a7ecec16d46c55f6296935f87da0a9320a4252ab139abe1a10369c74fb2da2dd053eecb099e91d1233ed1a53ca51867350c56932b

set_option maxHeartbeats 0 in
private theorem block105 : ClosedState 218 (0x2000000000000008010000012000000000000000000000000000000, 0x800800005fff505000000000000000000000000) :=
  check 8 9 12 0x55d04a7cb4506762833b4d9fa0afadccda72f156296761576314a4c87d1570940a74829524ce5ab157c8c2eafda49362eb495ac282fd8ad3da62945ad264e69e506b71555c5c5c92a58a062930d2cb2111752ac65a25a9d1374709da1d2d86d3e0b070ba23aab13d55c5c525a655a2c9cd952a2473310d91c5d4a0af93d3c9794353e4e8b82c0457606869039a965a0893d3ca094f8ea64265722e6070982cc4595724ce1a4543f6c2586934fa59430ab2ca0813ed855efd5cc24a491510efd5cd3e0a2e4869475cabc57d3e460911a7334ec3490c16832b

set_option maxHeartbeats 0 in
private theorem block106 : ClosedState 218 (0x2000000008000008200000012000000002000000000000000000000, 0x810800005fff400000000000000000000000000) :=
  check 5 8 9 0x303552c3414842f884c9466c851757c1c2f92508108166a83778ab148ad7d5efb

set_option maxHeartbeats 0 in
private theorem block107 : ClosedState 218 (0x2000000008000008000020012000000002000000000000000000000, 0xa10800005fff400000000000000000000000000) :=
  check 7 7 11 0x17b1527a4fb145e92515182cd58a24a9d1f63ed12ad0bf20351a688d8eaf44164e92b162ac70c72bea39394d426422bd1111162cd53e29a4f642fb21290d2e72cd17a92834673252932762bf48489a8935ec9696f7

set_option maxHeartbeats 0 in
private theorem block108 : ClosedState 218 (0x2000000008000008000000012000000002000000000000000000000, 0xa10820005fff400000000000000000000000000) :=
  check 8 9 12 0xd347bdc5e93d17a54bde1325159888c717a64c151129e2748f68c76021a6bd1a6c927a5263a2836d92afdef2d15e2f602152bd7bc84928af2c2c72aa18f41526974f15a315462b49cc859afb8a862890bed46cd09b90a127eabc5e896d3ca7d2e4ad39e853d8f2519227c5b94d40abd9b2180c5ca09154153e3dcc7a7896a7a66d256727aa7abe021ef6931c9a905282568a0d853ef792884c14accb67b7f07bda6ca2e488a5b016689f1a32d0e623da76931cd74fb592da180ad51c55920735e97cd6c713d2f847a154613d5262ac92b890c548ad253d49b35f727

set_option maxHeartbeats 0 in
private theorem block109 : ClosedState 218 (0x2000000008000008000000032000200000000000000000000000000, 0x810800005fff400002000000000000000000000) :=
  check 7 8 11 0x137632b6aa84f92624caf66d66c224a9d2933b0a4d06776717b594d8536b2812fb77a79119ecccaca922f4504fec18aa022c45893ec12829da5e9b9982862aa520ad122a80af58e53d3d2829ec5cad92f2036d2db3d4dc953b2d2d6494b9cf62e0cd40d244ecf428d67a494fb59499db1e2b27

set_option maxHeartbeats 0 in
private theorem block110 : ClosedState 218 (0x2000000008000008000000032000008000000000000000000000000, 0x810800005fff600002000000000000000000000) :=
  check 7 8 12 0x19215ac59d8b0d2e8f1308f18a8b89c245b62aa1cb4a4a4a4958a4b60250ca0941b9a5b4f056a2ea244d5e50543612eaa1ace5aec32511696864e259a28551b0965a7d262b27053686a1b08a92da89ab6aa15e294fead0bf4eaf64a50d27051a853a669255ec5e03210a4cee2a908c515b3b4854733

set_option maxHeartbeats 0 in
private theorem block111 : ClosedState 218 (0x2000000008000008000000032000000000000000000000000000000, 0x810800005fff608002000000000000000000000) :=
  check 8 9 12 0x2f464ced17049ab449a7552b94b49e850a8ec21436129a5cebf3d9085094d90d8451d257327062d06ce9e8ac95956a5456a8d72584b0a8c51d9cb0c853d4eccc8a8c526715b0893a42951215ec4e7a48499c55724bc9ecce1a43424e4a0a95692da5c965ecf0a4ae64f15222414a0a764e3244ea4c8693a64da65ec521a4be4a4342f64a4f62aadaf92f62ccd5f0911625e424b6a029d54dee5a0a90b94bab52611a9308db0a7b5f578710af80a930d13d4a8af80a75362a446abc9351c5666414535922bd2d52c04b290115f174dcf44b8cf2aa5555e9354ae642097909ec454fe22b215ca2c44c57c56c217315a491525eb2897abe029d9ea8e4ecd

set_option maxHeartbeats 0 in
private theorem block112 : ClosedState 218 (0x200000000800000a000000012000000000000000000000000000000, 0x810800025fff400002000000000000000000000) :=
  check 7 8 13 0xa0a675b2d296a674f1332ba326b74120b1d97c3420ad31a7679385f8505a30d45496a2a9b69a4c628c7509694b4b0c15a63451a5a561aea94b684b536d3282fd86b265e14f64d2c1536751afc57c59d93414753a9b81c94454f79288a868a8c33da263d2dfb256483452562bf60b13

set_option maxHeartbeats 0 in
private theorem block113 : ClosedState 218 (0x200000000a000008000000012000000000000000000000000000000, 0x2810800025fff400002000000000000000000000) :=
  check 7 7 11 0x14f115acd6e5a4b44565b4f69c5ca5a5a50e6629ed38b92d13f4f50e4f010b4d8451e5b3d69869c5d361695b8b72989ecb536d31faa0ac252462692d3207618bd2e9e40c6497ea5aa493b1e8645eb7252c2126bf0274feb727a9396b4eb63dc63d0ca3a5c51def0509124cd6d34594124af72021ee53da6bd9284bac49eb4c3899af786cb53707

set_option maxHeartbeats 0 in
private theorem block114 : ClosedState 218 (0x2000000008000208000000012000000000000000000000000000000, 0x2000002810800025fff400002000000000000000000000) :=
  check 8 9 14 0x169a7c74a089dbbace2d2a9a1c94ad9a22db1522b75153012064558e22aafb1eb7256492d25a152809ae4b4f69c5c5862a8e88bb14848b1df52da0c56b62e7151738ad0602524f723a4b53e4557ec722a0f6ad84abc8ab4c4b5ee4558f4392cbc9289ec351d11ac796a0610b2d11d4953b03518b725ad324b4712581b142fd822fc2a58ebd92bdd2640d4f0af5fc242076d17e28ea4ac5925eb4e5a14762abe132519a63c84f640c4964228e070102f65b2563bdd170718e7e89e97a8d18a63bf64a19e404c754c84b08cf688cf45e92234ad57890c558f25648af344b09472c3154858e57c9418b1511d49a92fd92a8c5e94625deec31a219a57c264218a51e1aaf929ed7f13

set_option maxHeartbeats 0 in
private theorem block115 : ClosedState 218 (0x2000000008020008000000012000000000000000000000000000000, 0x2000202810800025fff400002000000000000000000000) :=
  check 8 8 14 0x4dabc5062b17648d12db4180cbc4266a25efd31e0b131214b4c78b9058494f18f099a8454c564cbc5b65f011463dc1e824715a31da28085b492b1d4642537171250ad8ac255e22e2bedb0d5188aa4b094dcbc25f4922f1122ec13dd464552557c4d9213a63a7c3251d92a8c525fb13828668fe314b9308f62bc2b55f094db243dc628c583d05470523d7c2763a92896c749e9ef258489ab1c7bc2541908a4bf492c540a149c245065b15928bd45602c70c584a023f48a98b099291521225b0992a7536af97884abc2862a4949291584d555eb989afc9a8c123c479ec4eabe9b8e854d05111a2a7c742be8288880a763a7b0bda0a9e61a6e5a4d49b9985e96199a3b0d12da08f725b410c586a2a9bb68fd8ec965ed3

set_option maxHeartbeats 0 in
private theorem block116 : ClosedState 218 (0x2000000008000008000000012000000000000000000000000000000, 0x2020202810800025fff400002000000000000000000000) :=
  check 6 11 8 0x12125c868c16191e3155f5f16d8a860a7caf0c757dce130510769883a5c9ea9ed329886a0e9722a25b0123b254e94f86b4d3733

set_option maxHeartbeats 0 in
private theorem block117 : ClosedState 218 (0x2000000000000008000004052000000000000000000000000000000, 0x8000000810800005fff400000000000000000000000000) :=
  check 8 9 14 0xc711162bdc688ad62c9462c5c22693578bd7bcac163a495b95b159a7bccc1a2c515f9d95ecf0a0a2657b1693179283369317999175244953a4ed5a5eb443155e15f5bab857b1692494b9959bfc5677419784553d57ce45052697aa45ed2c23d5211e62d05ee44499d055eab1417b93d52a2a9795b24524689415ea9325a5941091a0c562e22b4b9788aabc49526a6825612bda0bde56bf2823453d17af70af15e5cd373ba0c565e5849dd442aeb65f8ab0cd4fa2d26c5139a692fa589312662aae82f7958a8cec88cc48b9498a9159da6341292a7a775599b4cba8ad1415266651ca392512e1c5536bb2d0656bd29e1c4a929656c97b8c94bd9f2d

set_option maxHeartbeats 0 in
private theorem block118 : ClosedState 218 (0x2000000000000008000044012000000400000000000000000000000, 0x8000000810800045fff400000000000000000000000000) :=
  check 8 8 12 0xf715f4f1568b04ad935f9792f968af91c242a5262a5094b8a914160b251649152136a5860d3ed6adcb62e212c907d42562bf16225e76d39594f4ec30551849ec35a56d312595a6e467f19a25ca0bdd5223497d044d895a6e8e4bb345789f11a97358ad256a4cf4fec117e3265ef7af94d19afb22e53d09abc8ea291149a58ad2b6c589892d2c34e922b6b36b968bf2766318a7b29e3d94f9d9fe462125657e4d97b1ca692318ec512a0e2896687f13f4f29b3d6084bc8d6b58b4e925543368efb0d325efa28f4946c8ec20934db04b0b4c4d8951a763b0b34b095a24c9dab68d4dcbe8333

set_option maxHeartbeats 0 in
private theorem block119 : ClosedState 218 (0x2000000000000008000044012000040000000000000000000000000, 0x8000000810800045fff400400000000000000000000000) :=
  check 8 7 11 0x7dd3c638c938aaca0ab48095b53e82b715222c459fd4a2dcfa0fa60612a356b04a8a8253d8e2a2715c87d1517da8d5a4ac3ed5aa30d345a7d833b08b16e9115a1a7599ea8c55b1e2e2aebf4b4548a945beca89f73b958adcb4518d34e89b22d9341137179794925e9db4caa8d3a4cb4b09619aa76fb09711eab568fbb0d06669324620d9248e9e2767dc8c3e92a38cac9d884afe57573f84da46c913691cb491bec13645b265e51e47411a6126fb5f9571751844afc7da6ac915225a9338aad8e5543ed8a625a7490699f64648e7aaad842aeb62eeab7d8fb177b0aaec6192ad9dd0666af

set_option maxHeartbeats 0 in
private theorem block120 : ClosedState 218 (0x2000000000000008000044012000001000000000000000000000000, 0x8000000810800045fff440400000000000000000000000) :=
  check 8 7 12 0x1334d4c909b518a7a7d3a53c97a6d4b011f63eea2324b9a0aa44cc95becbe2b52b0c77dd1c5198cfe679f46389b4247d4b8529fc4f9373309f63a562c6673b7d89b1239ea9f331624cc3f8f27d52ceda6851168489b5295a526962b456cd6822772f2132b5f826e832f4aca4a833369895314a3a8234eca9dccdf69329aa08a5af93b958998a326e2e8d117a395f4ec5251a9b99ac4af829a0c519f43ed4695469fe461368d12b46a548b88d63a957e116831493f889a2e6aad64abc9784aaab1722f2f9c84ea6cad15b4b53e82051a676b6989b1febf1716e52d4a5b43095b754dc8e932d

set_option maxHeartbeats 0 in
private theorem block121 : ClosedState 218 (0x2000000000000008000044012000000000000000000000000000000, 0x8000000810800045fff441400000000000000000000000) :=
  check 8 8 12 0x26651b4ca0b1c56a562a49d1461fd36a5404acd05a62a50110144a74a0ab58e1ee89267011ee4953a56d04d32d22653d2b2b5522ac56aa51613347d3c4797e4cd4b3563858bec3fa2c8ba72a0a74137173fa95a693080a2502998479d47d9fc2ea258e1225bae61224abf2028934d4a15b99a6a8156abc48da62358e48eae28ca0ccc2fcaba0b1d262fc4ad161f6812475dc684dac44dc8c4dd0666d308da896ba0b1e764ac58df71712626e5e91a8cb3ac2504fba484dd067733156a3842c8ea213467d8491856c8d4751388a314b9787f91d74ac95191a974758c2428da62fd560ad91a244957e1c6a2b146b1d5ec5

set_option maxHeartbeats 0 in
private theorem block122 : ClosedState 218 (0x2000000000000008040004012000000000000000000000000000000, 0x8000000810840045fff400000000000000000000000000) :=
  check 8 9 13 0x125135c8a7b6504adb4af9592f29264abe4a10a4bb34d1aa8af5244aade7a28f6528eafd5666b112595b3c45cfb3f8a5c5e924aca594925451a96d7174985eb0cb596b6196baccaeb61373b808c10ab91cf42ae464eeaacd2b6a792ba08c94f48bb36629d27aada7657d171913235b66a77652fe32f759da2f5d98907137234be92b199b4ca7855d3ed628c28d1eab0e261b4eb62acafcf4326be5d6775b04f23d5255d3e661635b17e9b09d588c32fd4ad318e2cb4f11a559536d38815381a0ad36b16256d229b4e89b34e5e29ea92ae66bd928bf1564baf4589562657ecd1565f8715e82ad16951c592a90a568826eb6d12eb391a2add66762fc494a6bda0b4e56f7

set_option maxHeartbeats 0 in
private theorem block123 : ClosedState 218 (0x200000000000000800000401a000000000000000000000000000000, 0x8000000850840045fff400000000000000000000000000) :=
  check 8 8 13 0x1091699cad6a7b4c5ad86a7c141ad7a548d12be56da656d56bd9cc9419a4f454b0eb65943054abda7c749ea4b5f69a833318a56d3626cadccda634e4b2f21231d9a928ab4946195d15361988bd17aa992d2d7e4e4b0a970964c4c608c117ecd628a909f688bf5494fa8af69654464aa45f891558ab584c15b525548514e42ad92a962838a66ab316a2bd18a5457e546f73ba085c8b9428b1584e2cd1338e933a0b045c8b9458a5688bf19ad1828d142d5c5c94d0a5b4d66721829cdde9e15260c76669298d544a78b9ac94e82bd131669259c951494c5a0ceda72b

set_option maxHeartbeats 0 in
private theorem block124 : ClosedState 218 (0x2000000000000008000004012000000000000000000000000000000, 0x800000085084004dfff400000000000000000000000000) :=
  check 8 10 13 0x2c42fe2ec50f2266aba084cd5723aba147d9563ecfe2c43ecfea9227354b864a6aa08c597c4c50557175188bb24fb99a4c64a463242aca3414744d8ff2399af4192b709766d06562933391842a3b2b085498bdc8d33a4ac6aa23a939a933123a4bec418514a93d2273549afd8ac1246aa8a992892af45eaaa17aa992ac66613589aad23246267235ebed8ac7152929224f495d04a0cd59a245354959217a85324999922acfb1e50a3ec99c8d2b551233268f25588b14d4ad963252561932f192b192bed9e304a3ac4ad858c9458cf53349a6afb0c1a491799845e92790b15fa36a3230bfa38bf48d8248c3dd1d3a292fb126aeaace34124a4e424d5271a09252b652e8f3958b258aaf

set_option maxHeartbeats 0 in
private theorem block125 : ClosedState 218 (0x2000000002100008000000012000008000000000000000000000000, 0x8000000810804005fff400000000000000000000000000) :=
  check 5 6 8 0x7b88ab4e672520a19b11808828cda094b92a4e2a4d4bfc968f270a5bf64a3eca4d2e2b17

set_option maxHeartbeats 0 in
private theorem block126 : ClosedState 218 (0x2000000000101008000000012000008000000000000000000000000, 0xa000000810804005fff400000000000000000000000000) :=
  check 6 7 8 0x80c8c80a632713156891af60321262fd24e9d901918f78992788cd448e9e5562e1165597b0930e2615a66c8c4d6b6af089b9a4291af5f715

set_option maxHeartbeats 0 in
private theorem block127 : ClosedState 218 (0x2000000000100008000000012000008000000000000000000000000, 0xa001000810804005fff400000000000000000000000000) :=
  check 8 9 13 0x12549ca5909adb14888cd90c0456e4a4965e4d52589bdc5064e2ae2e56e4a17f4b282ab8987f31445cfeaf445f71504e4fa90c1498a4a495fac5a39071419ac4c7e9074458b257b89ac8d2520a5059b270fa66c860248d214966649c2f6ab93d3c55ccc459561268b15aaba0c4c3f8569fc56a6b3357bec9395e2a43d926b16992f5f849c9c5059b115581ad2fadafc29511a7aae4a4cc99d3c2b70245e724e8ad2ad52a12b6106b199abdf6c511a5683fab5f6c18aa04848fd8b89d33424e4abd809050ab2858a4e4a95ec9454925a593566c4d2f1139a8bd92c8dee2422467daa612bd4d6664bcbf17a4cd8a2fd52ab0c3a59165059b1317e4cd234257b2502f64317ad88b30cfe146af99bee2a67

set_option maxHeartbeats 0 in
private theorem block128 : ClosedState 218 (0x2000000400000008000000012000008000000000000000000000000, 0x8100000810804005fff400000000000000000000000000) :=
  check 8 9 11 0x4154902ae269382889c8d319ac249784be931398bf4929495062e283251a26b28250512ab8991325e8bcc44c4af15ecd89cd417b2f829357dc96135b15e48d8a33523aa95148cfb0897e92362884aac90bed7f55898b8a94b2a74ad95b3f8d6bd2b6141ade05113fb145c57e93a474f92c548e91522a27d7aab052d8b05ad9a32f928305314ec7498c844b4bfe36d613f9316daf97b2da585289d5ecb521adc960e56c5e98a2f736ab48c292ab9191d4d6623f4a0b14a0d24a6af64b4b89bdcaa87bc4517294668c569c766257c97a2ad309d5e99241d1569a2c90a2a4f90757aae4a24a88c849a854af64a4958b090a6a055ea7c55f733

set_option maxHeartbeats 0 in
private theorem block129 : ClosedState 218 (0x2000000000000008000000112000008000000000000000000000000, 0x408100000810804005fff400000000000000000000000000) :=
  check 8 8 11 0x2b6c7a6691af4ae89d20abd9891d12d8eac69e4e5312871d16ba18646d765a7cb59b27091b166a14366c465a222c514f8894b2a53983af64a5ad131574e8ab54d9c63e5a4b6674f8ebdcada4a49d254754a56c5a6971d2b67dcb459696428cf255e893a5afb66c8496896ac50a0c6a309d43aac9395d89a2d422dac520acd4f896a7425b5b7db34aa8fb4baf4a88cdaa85e97566c4d77a086697b137ddcd1257490d6c48c91af52daa8a12ae26fb13a62c957e223250fb3fc8c96857aac27682a1dd59b271f696cce9f15

set_option maxHeartbeats 0 in
private theorem block130 : ClosedState 218 (0x2000000000000008000000012000008000000000000000000000000, 0x408100000810804105fff400000000000000000000000000) :=
  check 8 9 13 0x12d31410289056e050333628bd2872117a4ed5aa7ccd7315121adc1c24709629474bc48572fd0fba3b1497956848bd485f6bf0c3545439088b97ab62b131156292da39390ad90abc8acb62e17290bde0e1093ed5b151eed10fb17f3b8a9153de3a3dd092866ac589db493a725ad27969052b74126a8b917a3c247ea6aa8c9d8a48452e9f1d23b2f26a68855dd535a0c4dee555211a71d99cc4a0a2e8489da2efd1113d8fb2babf5ead709a3921424c599838d7489d0483923246a0c4d527e923a1d94899215057224c69a2cab50a74a19137eb4454a0a28483ce69615b55c4e822ceab34646c57b828d42c92cead9772b771aeaf4156a14e92f5e98a67054ced1162a04596825c5235f9ef4f0ab6281038150b16da303411215c87f42542c94eab62b25

set_option maxHeartbeats 0 in
private theorem block131 : ClosedState 218 (0x200000000010000800000001a000000002000000000000000000000, 0x8000000810804005fff408000000000000000000000000) :=
  check 7 7 10 0x10910992909918496472b8aa848a93d3f492a4715519252827d3f55311212889119a9232132182927113a0cadfac9089bf64e50480c9c324fd93933919a6221058acad134cc4251395afd26cd14123e4e999054860e2a44a93a54c248a9091fb15bba3c1731584a7e5652d23898fd26c499629d15d8887d4d84f3394d28377133a6a475d47aa64abd

set_option maxHeartbeats 0 in
private theorem block132 : ClosedState 218 (0x2000000000100008000000012000000002000000000000000000000, 0x800000081080400dfff408000000000000000000000000) :=
  check 8 9 12 0x48c889a72722248c5ec9d9a49da73d1f624afd5ec548b935939173348bbf46695f0924a9091366ac67a41482c844962e334494e28f19a57dced649642d38094f089699fb270fd5783ca3da72b113283257e92549ca7cada6bd0a9458af22c82c24458b990bee565052b146fb202b7226a79f78f93b362a9308ac450990892c5dfa26b211258ac244ac92c5682fd5789092530e2b2b69d6c628c518b3d8a848e9288a4a556564f54115e47a6d7b1569891a229ac842f49a98a47a4c408714dabdf629f550afa68c5a4bee5715668a094184cadfb33

set_option maxHeartbeats 0 in
private theorem block133 : ClosedState 218 (0x2000000000100008000000052000000000000800000000000000000, 0x8000000810804005fff408002000000000000000000000) :=
  check 6 7 9 0x4f4a3a6649c5ed062a52ca7d6e2f2528e7b8578bf54d1e4a1551530957afc2e59ad3888c30afaad3c285862e69ed318a5c987058acac7b8a9679314544f94195afd9a2969dc94a0bdd9313

set_option maxHeartbeats 0 in
private theorem block134 : ClosedState 218 (0x2000000000100008000000012000040000000800000000000000000, 0x8000000810804045fff408002000000000000000000000) :=
  check 7 8 10 0x3ec7da0cb920323262a08569fca384c4c7da4648c2f70152becaac26263ec649f72b2272388cf46996b98a46282f789cd469a4e246bf84867af493a4df63ed030fb95d347d838c2457bee56730d35b8d33ed27498975edecfe22c49a831315e051e92b146a4e4efb5182e581102595735595b4c11a9b5e8d3162a34997710215a41d64975f57bee6715

set_option maxHeartbeats 0 in
private theorem block135 : ClosedState 218 (0x2000000000100008000000012000000000000800000000000000000, 0x8000000810804045fff448002000000000000000000000) :=
  check 8 8 12 0x4ed0712392a0a51935416a303105247255ebdc574bd80911246445a6bd7b8d32f606276445ee34d2381b166aa915e106af649331521525089d4cb144d8a154af646f717a44483064d6e5e14b839fe8ebf2672362abe4a08367b156915b92a8c49e8e12b3fd1e4aaf82c2429b03a58f7ad8a7d2e4640d2729a81d3da61255fc0c40d52d3808a7986d30b7509526994f424d346852b4ef67f181bbcce564bc2a8fa97a4c53da613b0991bdc93a2630d090a984a36565052314288a46d3bd9fc3ed5e40488dad4f69ccd7b15

set_option maxHeartbeats 0 in
private theorem block136 : ClosedState 218 (0x2000000000100008000000012000000000040000000080000000000, 0x8000000810804005fff408002000800000000000000000) :=
  check 8 8 12 0x133020cfe7dc9e1248d332e6a3c2643650a32bcfb2971784b1490848541b2c2656116958a190b24a5a5626fd24249d411f67bb362735147848a3bdc9c9478bb4d7a4e42f672f717a147a5afdfb1330e2fe967d8a1a687ba864709b285e9fb139d91722e84d7c848fb232964ee46a32f4fd81c948ba5e30e56494a3caeca45d2b8192f20725a092b13346abc2569b5ba86460a5c9e2f7356c8190349d7b2524e24abd61a672b6989395ac10be60a848493366abc45e425054799af5f715

set_option maxHeartbeats 0 in
private theorem block137 : ClosedState 218 (0x2000000000100008000000212000000000040000200000000000000, 0x8000000810804005fff408002000800000080000000000) :=
  check 6 8 8 0x92bf4456462a4a30d38abf427e72519677ea0e4b4b17a4f6462133d48c5fa9efd4ce2a24684b14fd4ce4b2b

set_option maxHeartbeats 0 in
private theorem block138 : ClosedState 218 (0x2000000000100008000000012000000000040000200000000000000, 0x8000000810804205fff408002000800000080000000000) :=
  check 8 9 12 0x4140c19ec26562fe83151f63dc7bc860e4ccfd414828c533d73270f75f9f63160b25849091730519a50c66aa572fb4962b650f78487bc150790892c26468a824c459edef050b795c54be1ef0508712d463dc2482a2ab1256b73f9071fa3de0a186c148e2b2baba84484b73ea4a24b0584892cadfa454fd2567ea7a919234ccfb8a90516ea192c258a0bf95867bee664ccfb51c5426ac9999354545ca03057dc859aaf1017d8f724efd9292724af79189eb147ea4690c14939234860a4152798a0c3fa427e9279ea629529641495578a113723246bf7bc96122427ec962e17c1fd424cc50c267a9526634d8684ae41433d908cd3153d99bec4688babc04389423dc69bf57284c962abd

set_option maxHeartbeats 0 in
private theorem block139 : ClosedState 218 (0x2000000000100008000000012000000000040000000000020000000, 0x8000000810804005fff408002000800200080000000000) :=
  check 8 8 13 0x8a91345c14d324e90a4a4ce8224b4b5f8a0c548a9152fd4619f13454fecd7d9131099088393b044f91351862bed16cd82890c1c92c55a76512319f278288b0c390a672b8a85bd2c2fcb73fcad137e9a62b71311669caeaea11354ce4224b2169892c4dfb3b22e56c4fcce2a45d2b7e83da5e2e6570519e1c526fb8491712590c1489a2efd27a1ed4b928812967b2424968e1ee7b2b82c25920fb848fb3fc9ca389ebee6a4ae0b211a699a26266d395856aa5f71566abc9584f60b0992925147698c52e60b2b8a84569f4b8b9150c53fa672509b5bcae4703

set_option maxHeartbeats 0 in
private theorem block140 : ClosedState 218 (0x2000000000100008000000212000000000040000000000000000000, 0x8000000810804005fff408002000800200080020000000) :=
  check 6 7 10 0x45d2522ad324b050fd1fb4f13e67a2c2fcd349864d7f2e6b928a391d2c91cec4f6460afae6133d48c69a9efd4ce2a314fd4ce4b2b

set_option maxHeartbeats 0 in
private theorem block141 : ClosedState 218 (0x2000000000100008000000012000000000040000000000000000000, 0x8000000810804205fff408002000800200080020000000) :=
  check 8 8 13 0x4144ce831520aadc4c56d3d18b1553e0b2b127928b73f45cc141f6a995c949284ae0acf5c8c95bc9e121a64fccc99ab43060a4cd732b4962a32432696f71a23ed06cd89d948a99208382c54d10954591b0160890a949993316eb990d949588ba392180c149e89ea2d722fd2b156691324a2e525829150b71320b25a5a4c8081c656919fd7e9b7b892c5c93849ae6564ae67151fa48e0a53e2b5112a8088322a7f0fe9338a6da6bd24e4ad211163fc9e0a22c1367f30c908953fa2e0b2b1166197afb8a91544c8aa8c6097a0a384c95927f22e9598abf7e88324e89a4c10982c557f2b115928bd22a830935ec960a9b7b89c85baf70325098b167a99c5c56e7a3ec93d964a16c9991624d7a5f08b5e9fe571569a8434cbd9294f17b2591a0e26af712567bf6273b

set_option maxHeartbeats 0 in
private theorem block142 : ClosedState 218 (0x2000000000100008000000052000000000000000000000000000000, 0x8000000810804005fff408002040800000000000000000) :=
  check 6 8 9 0x24c57d3c8b92b4952640d9e28f2b7bd2c579ee3165618aaf92b2451c7ba8e4e31462abe4a304af12e29a814fbdc5797e61c56562bc61c56270510329e52d8b1792857c44618afa7c5656d3

set_option maxHeartbeats 0 in
private theorem block143 : ClosedState 218 (0x2000000000100008000000012000000000000000000000000000000, 0x8000000810804045fff408002040800000000000000000) :=
  check 8 8 12 0x3dc9a85767b2315b2182b0488a0640489bdc7bc864aa912b5783ed8aa9054bed7a51d8aaf9292718a49e7a2b642c124a9e93dae892d1c92cf58aaf82c245b92e2fc44b4c4845b9a65b308fb15a97369cd5e3dc91a57574cc3dd4321548698a88d2d3116a136a8c918449b5336987d2567d9b612af2562bda628df6a9628fb17e2fcf750a9489ab615f21e0b3d53e5648d2b3ec458fb49a96668d2828295b5790912690c1523959274cc909464cd9eaf7dab5831522648c80c9d4656c57a4ccf12b93c26424c521243550b74ceca25709aab2444642d32ba99c8e7a20b2124313246c59a92712f49d47411173325e918ad8bf49a8e831310548eae34caaa4757a78af2cb5599cac4b84ad9e9719e22d5e9390806956a4d9e9710225c9aa359eaf999270daaf51bee2acd

set_option maxHeartbeats 0 in
private theorem block144 : ClosedState 218 (0x200000000000000800000001a000000002000000000000000000000, 0x8100000810804005fff408000000000000000000000000) :=
  check 8 9 13 0x1112748ab4c4444190958a15464ed641ac9d3b888a6469ac50a7d11d28311988a6c464aa9131438829053ea044c68296c44ee444889f4476b28118a31662b142b344b67a2a64a4249ec4c548a94dc9646bd149848fd88864cb66614d53d531129ea589fb5869c46662a57f91af64a2134909564cb6562f4cd8993c4a84da864a648204e61032533a858a1158892308e1eccf1350b1546444bd2622f64b071332b5491d26b1325a316824267a3f505316932b22244d273166afc8e8c54f5258a925999411532591898893a0bf4a3898454a2c510928a8c0eecd4093d1a662c96234d4f92322ad314993a56257418991522ad3222c592d34a498a2233154931455a6c92b8a51f4ac8853e888bf55244c41ccd46c51235c9fa3e92399b350e8f

set_option maxHeartbeats 0 in
private theorem block145 : ClosedState 218 (0x2000000000000008000040012000000002000000000000000000000, 0x810000081080400dfff408000000000000000000000000) :=
  check 8 9 11 0x24c3f55b5795929f4d49cac91850a8c84abe261a6a11514e6127eabe56c50a7b4d7a56c6693369a358a157a8d3cc091d90ccc4158a66c25723142357a29b214cd264cd8acd7d893212af12bad97a4852b49b36275505fd7e224cdf649d35899212bc19d021f68190a4c8893340840bed26c526689ae59a215212b296ccda73d102505fa2847d14ac929ec529a4467aa7dac2bd625288894aa1628a564a6da725

set_option maxHeartbeats 0 in
private theorem block146 : ClosedState 218 (0x2000000000000008000000012000000002000000000000000000000, 0x810000081084400dfff408000000000000000000000000) :=
  check 8 9 11 0x92a0abd12d888934b60ad31f6172a7b4eca47484c86aacd1464c4a4da6a2292a3126265311f6b151cf59a24f2b1f7111319aa7a22735ada148989cc9d1347a4cae935227050da88cf52647492d76b6af8484495f1315f2b049a8e6219b1150e57517eb146288ed549aa747d87d9dc935195ec512a2bd36988ab95e83d5563216689ea4b071319299a4960eb11314957a20f3d22f3166c85a6141988cd84cadfb33

set_option maxHeartbeats 0 in
private theorem block147 : ClosedState 218 (0x2000000000000008000000032000000000000000000000000000000, 0x8100000810804005fff408002000000000000000000000) :=
  check 6 9 9 0x125adc2415f139a96592892aa4545659ab3642cf2422b4d392ccc95849a56d312e20d263054d57b364234ca6abcafcaca0d966629a2572160a844994624d2b90abeda152bf14d95b4e4b15

set_option maxHeartbeats 0 in
private theorem block148 : ClosedState 218 (0x2000000000000008020000012000000000000000000000000000000, 0x8100000810804025fff408002000000000000000000000) :=
  check 8 9 11 0x49884a4ce613aa7a4d16c11150c5aac25825796c8a94d525157e8f722a84cf64e9708d498f719e8b22a446129766897c9497c549ec149991549bf415599c54e69757b2419a82c24414cd49c0d9e3055115f550cdaa8aac46a30909357c94c38a8910974ca9afd7bafc15e8d8a8af62c8c1276b66925908fd56c1c6a292abd8a49462c466620b212671d0991a247c16ee3f4aebf7b87ed4447887adb0c90c949e965aacce2ad3

set_option maxHeartbeats 0 in
private theorem block149 : ClosedState 218 (0x2000000000000008000000012000000000000000000000000000000, 0x8100000830804025fff408002000000000000000000000) :=
  check 8 10 11 0xcf2674f267251ee82c1c57884aa3734552623def1326a4f64a4f533266475ef0727a3450757def2569834e9f2529e98c9d0782dac8a88bc4c8a94992bf5925f92f20b25263137b92524b2f6992108aafd5e69c9427d065f849afcae25f3d22b4149449484a262abf57c4c2be13073dd6c5d6e6b292322a2bd9f21aa8475ef23a490923a305039eb14f78393541441dee2fc9ea8e071d151282bd6691d7bc4c6992f84c8662212af2423f58b5b09d828d390cf453d03a0c549392362a2a7e923549153f48b69bde4b4b

set_option maxHeartbeats 0 in
private theorem block150 : ClosedState 218 (0x200000000000000800002004200000400a000000000000000000000, 0x800015fff400000000000000000000000000) :=
  check 6 7 10 0x113415b9170854795245d05923243e916552df1b8895c494c71435db292b0a995c345b706324a93ec6e8347105ae8a9202bd1527dc44ae17ec908b2050d64a26824063a93

set_option maxHeartbeats 0 in
private theorem block151 : ClosedState 218 (0x2000000000000008000020042000004002000000000000000000000, 0x800015fff400008000000000000000000000) :=
  check 8 8 12 0x11116ad1111958a14451ea9099b4a22444ce0995f85097da34b418d1294a192b4b4ae15289a0c450e46d110895e92b46e226b4fb1c3465a25aafcf622404348c980cb47fc445cc8aaa5928895ede2644791b236a9264aea123711a384f23c3251e4c62218e7d969ac222d13d941474496828ed2498c46ce57ad88ad0493b1c4295293bec2a4ca424d144844aa42fb46ca45498aa289a09010892fb463b4b22a1a36f3ed6d26a326e648b614d88993738d83464a11ea995c3417da2809512af41bbc6e8e19234868ddc774b1a244532cd49a2c50622478a0c44ae31cce1129f19c5aa3cb617e18e54cc513411528ea832dad85cc754128247552a124aa0cb45061224f0980af6964242d48696a89a0b2656f7

set_option maxHeartbeats 0 in
private theorem block152 : ClosedState 218 (0x2000000000000008000020062000004000000000000000000000000, 0x800015fff400002000000000000000000000) :=
  check 7 8 12 0x4fcb42a32f57c242953e324d1518a957ce44064e49d12b914a6490a28299152c9498a312a8319293578328653267a931274745941282bf928c12a445af45645eabeb7112022cb5b88a965b0d05360245a965a29445af422d7b412828aa7e4ec70a35f822ca3a4b467a0c95195f5b29347a094122b492933d93856d064b1b111a88a3111518810f7114f9fc459469333da25055a5dca6d2e7b37

set_option maxHeartbeats 0 in
private theorem block153 : ClosedState 218 (0x2000000000000008800020042000004000000000000000000000000, 0x800035fff400002000000000000000000000) :=
  check 7 9 11 0x7b2ee7baa2344bd4b6df5911d688a14b6034d0132bf8ed760229b270c7a4a731d68d940d15a9fd7e404a6a84649410d1b4d3463d46225bd437351854a845090ec7192334855aadd171b11d282a17b8abbdd7e16b1121460a2250a7c16f11284c9c1d445098ef74594d0cd4fa2c6491113ea163d45272b

set_option maxHeartbeats 0 in
private theorem block154 : ClosedState 218 (0x2000000000000008000020042000004800000000000000000000000, 0x800800035fff400002000000000000000000000) :=
  check 7 7 9 0x109565250a54192d25aa551c345e8a551880a9492da526c728298a5a283254b5467b0c947864a4d5e424d14458f2b222325111fd523247f0fea6a85112bca3a82446625b518c119b110a388c340aec950a22d12229f2f4f71b

set_option maxHeartbeats 0 in
private theorem block155 : ClosedState 218 (0x2000000000000008000020042000004000000020000000000000000, 0x800800035fff400802000000000000000000000) :=
  check 7 8 10 0x1c51d24e2a65b11084ae49963c14116af28cffa08a5d564ec92967f9113261b3d16a28d920a8ceca892db7d2d829f6384594144454cb546c98693116ac77fb44648c713ea36885299ea30a382a7e9631c64a8c518c9688c75acec688b75a94164d2cd616a1930d68a8c84abcf6146c90cd5ab1d1689

set_option maxHeartbeats 0 in
private theorem block156 : ClosedState 218 (0x2000000000000008000020042000004000000000000000000000000, 0x800800035fff400802000020000000000000000) :=
  check 8 8 12 0x19ea330cbd13935916930ff3f8a38d88122a9346d16a10c354886941549a32510d689172d51b2461824d7a918498218ea3688a30f651dbd4715e50d167f14622c45a132b3458e930bd17a9311745a958e153117fcb54209e4b51135b048e9fe88a8c1a2813fcfe146d18e9090ca849fcf7889ec2048dc453e27643622d12023fe22a951b3c2a47b88b0d6a23613a8d97d16c312d25a80a22b58693913d179395064b0d13b3dc6da23452d0ce4794192c6cff54a8c84a1a095a3e12bd116a9b295b2a51524f1ba0abd925b

set_option maxHeartbeats 0 in
private theorem block157 : ClosedState 218 (0x2000000000000008020000042000005000000000000000000000000, 0x820015fff400000000000000000000000000) :=
  check 8 8 12 0x4c449c249384a96cd32fe622d65a97f4916a5fcce131d1fe9e93d0fba4ccd2a24c82bed724f49e941546cf339bc444f84fad4fe27da6153290f71b5f83ed3eb94e8a109f8db4c4983db1d2abf43896a931d07b88bb9c25434117e818b98eca45498e206a110ea95f8b527ab3ccd3f119ba640c746d16a118e5cb4cbf8e85f9ec5cc542757e1a69ba2ed25cc745f9a634cfb8dd94499375f897cecaf7dc36524153726f3323a31cb4aca3ecde9e2552d99afc9b91599b4c66a9252676fb88a944f56a21294a5445ae60a1271d0fe34606a1292b5a589f25b0307381a4d7e13e44607331331fd6a8b2521fd7e44493c74338fe9950a4e6eb7

set_option maxHeartbeats 0 in
private theorem block158 : ClosedState 218 (0x2000000000000008020000042000004100000000000000000000000, 0x820015fff401000000000000000000000000) :=
  check 8 7 12 0xc34bd0d064cbd7a51cad8c92f68f610fb5e993513d89f2f48ed4513090892dc50a94529567b1a6a595252e06c38d861c14829874f8a8fb156296d352c76e223ad331c86915a4a1c1329369a6ecd16769cbea3291325595b156895a94d28f557d8ab156fb127558ab4f89f292adaacf737668c34245de8f4d22a15e7b16f73a38b5aeb1556e9e56c9f9dd240fb4fc558e51d5f558284fc0ccd18619b374fc267b1118613e84b1cb65588293a444a545b0c88aac14781a758629288b0d0e0bd619e5565109d4ca4da731

set_option maxHeartbeats 0 in
private theorem block159 : ClosedState 218 (0x2000000000000008020000042000014000000000000000000000000, 0x820015fff401100000000000000000000000) :=
  check 7 9 11 0x504186a55497494c5486a22156b521aaf3d9118a8c3142505eeab0f755ad4a791555b4c3e8bf97abce35b13b94a724a57e9e894c1494d2d278d9271f7298ad244d845cb55617f1b4355e277298a90d2c2a925286ce54b252224467a4e43456a54c44689a6435113695eca1116883fd3536b53d886bde8337

set_option maxHeartbeats 0 in
private theorem block160 : ClosedState 218 (0x2000000000000008020001042000004000000000000000000000000, 0x820015fff411100000000000000000000000) :=
  check 8 9 13 0x63ab427d5e91049a7cc32894713e55bfc2ae4e9334a842ad5215e669a4c312a9b9d5432904153e711334f53f37508c713e4155e27d9aa12a557110fb2e32554854561a3a5f254e9119baf449a3a33413eab66ab41659e9a556b58897a2ac5047dc44ba4587fb3556950b58e8fe4f4cd889269f2f5422f45f93eaf07dc452a12b114fad5222fcab16a8505aa543b8b54abdc3bb1d56ff15a63a4c5f88ea55560269a5420a2a138a556a1565f90f492533763c45327b16d5e91d688ab27d4227c2a682ab7f88eb44cd5b9692acc72a622126bf16a5fa64344a9a59490ffa4aa31d7b8d182aace22bcfb2c2579412bd4715311b399a5bafc474d22d3114cad488a3a1eec74c8474e27554aad2a89

set_option maxHeartbeats 0 in
private theorem block161 : ClosedState 218 (0x2000000000000008020000042000104000000000000000000000000, 0x821015fff411100000000000000000000000) :=
  check 7 8 11 0x14f262bd16e49d563367212766aad531121a46c959889ba36fb13166c453209f8dafc2fc8ec44e651d16ab11155b1c8891d55ad69224c9ec46727b2825061a5a622223415263a2830516a2a663112928891199c752a2a4245a62fd529f088a2cb5348a98eaace289

set_option maxHeartbeats 0 in
private theorem block162 : ClosedState 218 (0x2000000000000008020000042000004000000000000000000000000, 0x821015fff511100000000000000000000000) :=
  check 8 8 12 0xb52bccd16a336663ec4f94b0563a1c6698e12705388c3988c38eafd5b1160c3156389dbed9a13e7b5a866a3a63afcb231e722d4c3272fb94a546690534c9491d55b3516335f62dd6b3730aaaa529988d9fcbf252d30cd5f96516b29829c45dc895a898c6cc75f8a569a1e922ac2fc8ea252ab534eb62fcc749c7d2931d2ca9392717e7148a3a136b52fc474e6ab6696516b29639ecb48a134c3fb1eca8ea966e990a523aab9b85594b37177a4a82fb6682d4c38e89598d544f91d55a24a49f696a957ea9

set_option maxHeartbeats 0 in
private theorem block163 : ClosedState 218 (0x2000000000000008100000042000004002000000000000000000000, 0x20820015fff400000000000000000000000000) :=
  check 7 8 11 0xd18ed2c54aa2a30a9a0bdc34e7a44427c4cdf6221599bc445654b2d8eaa5ef330add5499cdc9bdae221a34b29288c04add645ce96bf2d655c68c46b62b35799cde3a1522a6934b9492912928c81446e783149adbfc6695284868b343baa468a12ada8e9228c84b3430efa27d12a988cce831b0f7888a328f2d6187bb06b5c468327

set_option maxHeartbeats 0 in
private theorem block164 : ClosedState 218 (0x2000000000000008100000042000204000000000000000000000000, 0x20820015fff400002000000000000000000000) :=
  check 7 9 10 0x4451d0a0a6eb65ac3463b4b9b92944492c5676ff25a4f8b951c14b0d61ca4545fe94c7696404c12feb3a6e77031154f6ba92849ca51d26486d0582475a32f1a29988eae5864a442a04428a39bb444e9598089b94c0d322669f2668ecdcac933012b2b95e881a644e90e51ae54a2953309927d7e669c463a1c508bf336b62649f99cde231b

set_option maxHeartbeats 0 in
private theorem block165 : ClosedState 218 (0x2000000000000008100000042000004000000000000000000000000, 0x20820015fff600002000000000000000000000) :=
  check 8 10 12 0x3dd522a426676957f8f763c444cdff1d2d652c7b9491113f1ba087b946ff2b629439a7d9b1b8ecdc2069d618a313a694992d22a94cbc608a35cc0d1618623d16688d160c0c518d1a0c9cb649c68c766e455290c35cc9c618c14fc0c8a8d1126a3818a3252c79396c31e52b5ab737508a322ac717a5ccd163cbc424bd28f2da58bd2dcc3b5c9c6788aced254f95116e92ca63b0341c1488854c451d4d81470121aa930e534b81886d24296b656cf6c7978b5ab61ecd1b9c744c8c331e9281ca481ad253d5b88a5f5515bb4933b5854a14bd13e285476b04fdae66d18ecdc3454654982266a9ab850a8cc32f419d328707355e669fb58ad975abccd6e2a51556cbe915b0aeb3388d0636bf

set_option maxHeartbeats 0 in
private theorem block166 : ClosedState 218 (0x2000000000000008080004042000004000000000000000000000000, 0x120820015fff400000000000000000000000000) :=
  check 8 7 12 0x4a4b388bb99dcb9a6d06c91460f6a53255e102afb389f14d1532932a8c64929534caafb98bd8913c965b9d2536fb14bb283dabece29a2a6522a47dabd936d29759a4afc7d96d17e09351a75f6990934597e7da9652c11254b592536024f6b29cb4413a83044ab5163049351bec2129351afd321522beb2bf17f091392b75969b457a2fc2a676a30beceecf59045c25461a2a35a93928c9c9dcb9891ad87349bed5e7b1461dd57578afb296755eb216a87b6a259341

set_option maxHeartbeats 0 in
private theorem block167 : ClosedState 218 (0x2000000000000008010004042000004000000000000000000000000, 0x1a0820015fff400000000000000000000000000) :=
  check 8 8 13 0x26e23372fc2e516d309bae6a280aac4065a2de074b2de5cd4b498c70616b29b88d8d4b9b85865abf99beca59097f85b546c929626d7e998184c9f7010a9153117d89981da48488b2a45655281a662252e032d34d94b2851a7311b1977a595b1274b2973b7f94b819ec5a95228c1c54aa913d152774183bd2ce32d159a597f0364903a885654fb5ab72d2c654bee22c30a39d8b52ad9a2d69633455d6c5dc2fd837d3b8608adc25477d96d2e2e2a53b2bc264c999afca4d2df741

set_option maxHeartbeats 0 in
private theorem block168 : ClosedState 218 (0x2000000000000008000004042000004000000000000000000000000, 0x1b0820015fff400000000000000000000000000) :=
  check 8 10 14 0x5245967a5941a25ca7d6b0c8a64eb775acf6b311159a48b5ade172d327ab5bbd66234d14dc18bd17facc46a22dcbdadd0488a9aa88b951c8896da4d34a4c55f64f4b6a7b4d2a25344f69a9fa4c5e6e2ac56e92cd26e608bdb685f8bf44a659b1b15259d9315a0ccc404fb9d93b2bea58a5c067765648a5cec2d676d11462fc1061dd3aa39da1cf6c9a0c949da124054b64a8256c56d922f5a3590c9ad95ba5983418b8a7a7645eb62a682c94e4186a94cdee5867aa513db1ab60b545cf461d6e2e27b6b81d66232d

set_option maxHeartbeats 0 in
private theorem block169 : ClosedState 218 (0x2000000000000008004000042000004000000000000000000000000, 0x120824015fff400000000000000000000000000) :=
  check 8 9 11 0x10514b8da2f514f4a58c713ba5aa6362fb4b8bd84246822972917f4154856ca6060a5b0aa4ad8bf5ed063640d2f27b3917f41142978548a19eb0e72a58bb2427705277418d8499fe46c55bfeb7494e45f96a9cb3e3ad117e4ed92a08a593f038b95517b4b0c9a5cec1934b9dd04528a5285528194b9dca6361a2b51a65fa4c252935fb3c94a6ea58ec044be5a24434ad60a5263a2d45aca42374b4a6ca97b255204bd929b5faa482abd7a1fe9f0a128d56618c797b4424d53292ce27e6e52c2aee32d15f05a38fb18ebf18e1ff514ec165ebd3688dd252d14696b2428d271d12d24e0a5c8ff17e934cb1c11b828c997a455e4149963af4f709

set_option maxHeartbeats 0 in
private theorem block170 : ClosedState 218 (0x2000000000000008000080062000004000000000000000000000000, 0x124824015fff400000000000000000000000000) :=
  check 7 7 11 0x9f9e93d1465589528d3f6f56eb31127a9c85194b39618aab25390a364d26832702b93699146abb784ca852628ea30a1a7d244aa725d5531161854a974f089ba8a12a69749a0ca42f5a20a095f5955d6c4f9573d88861aa449a82c194cb4504aaadb39292b9b7a365cc565136f2e73d2db4315212657a26de14aa9b6d6e532f

set_option maxHeartbeats 0 in
private theorem block171 : ClosedState 218 (0x2000000000000008000000062000004000000000000000000000000, 0x1248a4015fff400000000000000000000000000) :=
  check 8 9 14 0x524bd17b6b15e2a4fec928227e7a4be52931492792931cc33fd1c295524f53e56c688c71568b14a24432ddc5594a8b4fa8d5256eab59069ddeb33d9b87f26eba86514737b2986a994c442acafa4855c453e2ab3b2b264a5349a08558a180a7c56557415e8ab0bda0c0430d532993c54a082065f0528f41a48a333416a69a7eb233eeeb5cf4a0d6c64a7a13db7d653ea0cce2256c29347a0c9c22546318af444f624f49558306b349293274cca58e0c9b28b2d666f11137222996084de669f44d04508a1b68528b945d954b193410b988b0e9e4bc2d622c328233d874f25ea3c9c61941ba857dbc67dce5f6da4ca5524142fe9b33088d653e93c54508af0c9b9c9cadcdcf6344a112b0944d057b1b

set_option maxHeartbeats 0 in
private theorem block172 : ClosedState 218 (0x2000000000000008000200042000004000000000000000000000000, 0x124824035fff400000000000000000000000000) :=
  check 8 8 12 0x81ca4ac9275588eccda6474aca3b2f5fd545f9275d45fa46922fc93aad5217b5964894b4cac99294afc93aacf7412520a98ea7c94aad025293b64aaa27c4fb4c679932714a698c99d8a52cb6f50ca69e28ca088eaad4329add2c5acb2d56b21a2bf1a227da61a36f55d669a324596b21a2ab66c46820f74f26c688a966c4460949182754c97ad32ac528a566936a115250833d52d116554a6622344c15b89952afe3b37

set_option maxHeartbeats 0 in
private theorem block173 : ClosedState 218 (0x2000000000000008000000042000004000000000000000000000000, 0x124a24035fff400000000000000000000000000) :=
  check 8 8 12 0x26e558bf4dcab52aa42ac9bb5c745f9594ee525562a34caaaa2aca7434c5aafe9652e87298ec0c5ce82102b514abf8e852aa54b94cbc4dcea409371529ba049d8b9b08c19bc453e252832529ba2d6e4a4a5cdc949116094b358f74f4c87b2965bca452d8e4bc52d2e532d1464a697375084a552a32524a4da8b15e7b094dad4151c451564888d04bd146af23a556229f28228349949dc4f8c93d94188a2b61345572724e25ec90a397d2c99a5e9b0a0d26665264eabb789f5545fab3410aba0c9ec2126518aed3d1656d5614a31377aed3e9250e074b94941142a0ca4ae94ba49591434952c766f17

set_option maxHeartbeats 0 in
private theorem block174 : ClosedState 218 (0x2000000000000008000000062000180000000000000000000000000, 0x800015fff404000000000000000000000000) :=
  check 8 8 12 0x4349e8a90acccd2eb545cdc4c882a4ede4e8bd869652cb0d458bd1922ca9788ae45e8a964a230d998b522c2cb331822b7655a9d6b29709f5952e5445c8f656e22975ac14adacb359bc84548a627d2627cb54184ecf53913b2d0b924d7a16b592cab988c86de25aa69274b9bc4c8296a4d6e62664cd2a9f13ead0852669745ad4a9889110e65ca54444acc852f4f873214348f62f705b6a5d16b508b64aa6931b

set_option maxHeartbeats 0 in
private theorem block175 : ClosedState 218 (0x2000000000000008800000042000180000000000000000000000000, 0x800035fff404000000000000000000000000) :=
  check 7 7 11 0x125165929352b32d1ee2d6cb1193a2c24365474889654752e7b7fd6c29b3d938b2cd64225b4d0834b9470504faf71335262a68c3d966a7b898c1c04aeab22dc274ea97b2c4cb2bfe3b4b0b72d69a4cc9aaa6ae29a9a9595263ab55e9695bd3505ad667a2d6aa32533a682d6b33d3dddc5569a16a7516a852d64ca5e7a2d6669f26a566aa536e60b79e6b3015ac76231b

set_option maxHeartbeats 0 in
private theorem block176 : ClosedState 218 (0x2000000000000008040000042000180000000000000000000000000, 0x800800035fff404000000000000000000000000) :=
  check 7 8 10 0x14da5c9c4aa0311097c264a24d393252526a192b54ba4a7b2b632539b284f9263da5c5a8b54bce6df3b89a742d5069285ac4488ab33b8185a8bd4bd6c5a593259796508d5192f5a85adf5350f73b4bd6e270d

set_option maxHeartbeats 0 in
private theorem block177 : ClosedState 218 (0x2000000000000008000000042000180000000000000000000000000, 0x840800035fff404000000000000000000000000) :=
  check 8 10 13 0x11b23625e4bd07099289f1fe8312e8dc2626bd0bd8d88daf62646cb792c74ad8b723a5665f010b75c84daa4b74acc4a3a6b258d9312936f125b7cbc5e8b53d9ee1eebd4ec4c4052a24b1d819210f71323b255ec6e96bf05652f2f9092f12eb98d84bcbc9dc9c25e8d519214bd5225e8525ea95f8a9292b54bc6e022373b09cced46831478dafe4a49493933ad890c342e52f139dd957724a4ee2612e0d6975ed6c90a733b86cbebe48490c6c4be124d6372509d9ed2e4942b5462b64a7b4e87b7f81ad0aa313b5192e7b8dc4e96c911b23b035692f2931b4f8476931b5192727aad3fca398888ad45abfc147358889713eb325ea3a4c6e2705

set_option maxHeartbeats 0 in
private theorem block178 : ClosedState 218 (0x200000000000000820000004a000100000000000000000000000000, 0x800015fff484000000000000000000000000) :=
  check 6 8 8 0x4440975ac3642c9038b253509764ad61b41080aa62226a2d5929716a2d52e1329b5faa61b2d24a5645ad0492dad365065737

set_option maxHeartbeats 0 in
private theorem block179 : ClosedState 218 (0x2000000000000008200000142000100000000000000000000000000, 0x80001dfff484000000000000000000000000) :=
  check 8 8 12 0x3248192628d92bf2f496866af5114692d8eaac2f6b22a6224dd598e82a622fb23b2d23741ba921242c917a2df1b97d6440edb4126e8d9571daa89da8c8897ea99a8bf45ca32b31110a2369b5ecbc66a6a27ab988a3417f1b4dd362ab375b92d55c756a89027e231b7d9032b3119b9379692dba88dae227eb2bd2ae8d89dae55969c76aa40c8e8ac972734fc444bd3612a734faf56a277554b66ac11594d45ca1b2f9094126f7716a9dcbc5e8fca0a22ab0b522d3d0b5bbcdd3b88a7e364b4aac6c2ef5988cde3a97

set_option maxHeartbeats 0 in
private theorem block180 : ClosedState 218 (0x2000000000000008200000042000100000000000000000000000000, 0x80011dfff484000000000000000000000000) :=
  check 7 7 11 0x4ca244c97a2cb093a896a7c84af52a21ac92841ac4fcb6124248d47af56a504b52631b2631dd2a5c434ab172648c984bee428e8a0c35591f63ed2f099692d49464bed419ddbc5065e2e484b26424ad252431d509752ab1d0c9908938ecac3264242c36ae4952f22e9912ec9968fb2e4c99daa44b63a4ad174368303

set_option maxHeartbeats 0 in
private theorem block181 : ClosedState 218 (0x200000000000000800800004a000100000000000000000000000000, 0x200800015fff484000000000000000000000000) :=
  check 6 9 10 0x4948996657d7a226c9a0888d042b284a757b2d125b291f054f96b24a326274b61d84a085ac44a32b9114f84194944d169fa583076589d065737

set_option maxHeartbeats 0 in
private theorem block182 : ClosedState 218 (0x200000000000000800000004a000100000000000000000000000000, 0x208800015fff484000000000000000000000000) :=
  check 8 8 13 0x132b32825ea6c2d682416633b0bd416ca16b4109fb7c16772519218e2e52f0598825ab5648b526c7fa5d7b5b868c72e45c93b41dbcad866d25062f65a20a4edbe970915f5e8bd2e5a70d92cbc17f475e849afc2f6d29b93b524a4d9572970bf12da3a5d7a2e52f64c264226f212132d27a5ab249cd3464a4a2dabf324b4927254cd061b2b05713c31e5a9f418a4a63414b827254acc97a0b2464e829288d0b62d5464bc36bf2d0bf16affa08972d464846dbe6a9d969eeb6524272bd9a84cb1d49a0c9463ab29c9612e73731e9a1930d2ee1528d5ab1e832da58bd4944e8a912e54ad682c917a2b29f5a8bd13e4bad53a52c27d06a92d58f2d9d8c9193471399ba5a1533964d34126bf4c8a9214b5648bf12d5ab26d2324b52fc5abfc548bf4cc3422ee73746d065713

set_option maxHeartbeats 0 in
private theorem block183 : ClosedState 218 (0x2000000000000008000200042000100000000000000000000000000, 0x20080001dfff484000000000000000000000000) :=
  check 8 12 13 0x9bada909119e8a7c443ee42bdba897d64baaf407d4fd666f1104f94eeb41a494f4ecb5cdd0329625d7e97959848505136da4af63ab50bdae95d8e8bd16f1fca4ab23fcf66f11149b595bac949292acc466f1dc28fb13b4117b2f0fb5ec86ea950b323ac14c89f17e6090a990b56698227d2f90af6929d899242bda39212434d2ef41156564bbab2bd909779ba771d5b884d5c90af4bbc0d3b6488e82ff1b6f1465b85be3595b7e0cb7d6eb3372824dc9baaeb32788d545463a2971d167418192152e7725

set_option maxHeartbeats 0 in
private theorem block184 : ClosedState 218 (0x2000000000000008800000042000100000000000000000000000000, 0x200a0001dfff484000000000000000000000000) :=
  check 7 10 11 0x524a313e5cc399471155c9c5194949ed634c8891e2225fb5a8df623c968c981d2c876f2265342cb89b9cd4a4aba44eca29365b9c769626c5593e810a355c9ed62cb7f5dc536ef4b25a93dadf69305aa7ca4c75a627ac94594d113468bd4f8c12a4bd4ccd4a49491524cd952613f27292acc4d7b1da591122244592b522225e6aa0aa5f67f2424462f5b

set_option maxHeartbeats 0 in
private theorem block185 : ClosedState 218 (0x2000000000000008000004042000100000000000000000000000000, 0xa00a0001dfff484000000000000000000000000) :=
  check 7 8 9 0x13b0a9648b52ce832504fad57a2d5920fb110b3548afdb56b41091b0cd65b130549d62292c5c2cd522fd323244299afb132648b6d064b2d132234b564ced462a49a99226c9f5ead4548b94c93610a934fbed164d49a97afb26b2d0d65ed1616ac9126bd4195b63d0424d7a264b564c852f2f

set_option maxHeartbeats 0 in
private theorem block186 : ClosedState 218 (0x2000000000000008000000042000100000000000000000000000000, 0xa00a0401dfff484000000000000000000000000) :=
  check 8 10 14 0x4b51724a2d55725f659092f2831396b249694355896c9ed71d0953264e96c4449d2e6991749e22132fb11ec90b5ada5e7649459c76061f69734c8ecec8ea4f110bf8ec0d12222970871ed4644d2e850fb888a31ed0a99135968fb88a7d8e3249a93244d932d1f65989f0b53d9031d287270b58e93e3dc4d2e69af45064a2045657e998ec0d3a27d1123a5e8638fb4b97e5b1316ba08975e96b4f5139685d4449ea2644d354bcb53e4454347c9d576f0b526a52d35116ab5aaf49a9355e8b56486b16ab722c122b52fa5d562d51163cb6263253b4d5111357da7c88851a35924884bc4c55a76cd5ed94b584bad6765ad562aca5d1e2741938bd49425455b4d7a2a52788a7c9ea4a44d119aa343eeaa2f66a24b4b24b5b59d062f61

set_option maxHeartbeats 0 in
private theorem block187 : ClosedState 218 (0x200000000000000800000004a000001000000000000000000000000, 0x800015fff504000000000000000000000000) :=
  check 8 8 12 0x25416b0da08c921b419994113598c766f1126e3b825acd2ebd1114b94940425d7b0d9785f8977fd06267b0b58689d4260a0815ed6c2762b31a08bf2435b4c66650450c745adacb29018e8b18b6a95270d13f1db5cce6e9b25e9b92f868506632f44c9b9ed4243426b379390d97c057a47421b4198c4c9b91594c9c848b586cbe934b14fb78d35c8a9949492425265ec90934be534b22a15b9095b97dbc7d5ad061a444a0c144c95b52cce6214907d86a5d1d5ad06273b12926290a6432466a4d7e242a12f52f098284f6ca456932904ca4c8ad26534f0b9252a1b297a2d69309a589514b63ad48991d4ee0b3116b0da084ca131d243050a58e92186d94848b5a084a96b498ea84b2a9a20a93a0af66f2b

set_option maxHeartbeats 0 in
private theorem block188 : ClosedState 218 (0x2000000000000008080000142000001000000000000000000000000, 0x80001dfff504000000000000000000000000) :=
  check 7 8 11 0xb2d6cb789adbcb2ca6b72d094aa50d5193e0a9ada857e2377345d2c4345657f1baa8a688eda6ab732b25652349a5c5c8689dc351b23656692bfaa90d2b72996ccc52852a5d3a292a51094a889da54952d361a2aa556db490b9af6aa4f54952d340bdacb242f4d6a590a7b658d96d50c5653252a545789924c4e92a5356d45a952e2629da8e970d2b3170ada96ca0ad9961aa5b6aa652fb

set_option maxHeartbeats 0 in
private theorem block189 : ClosedState 218 (0x2000000000000008000000142000001000080000000000000000000, 0x8080001dfff504000000000000000000000000) :=
  check 8 8 13 0xfb2424852db7a1a26499b4e36bd13323721266a5acc5c1f7159991723643526fb90884c4e5a2272d081cf66f172d21424594922c4e422bd338d8b926d338abed4b4d2d6296bf117a5b1c14b2da594f9da76de40cb714a14252d3d6b4b16aac9735bb4e362d4a50fe9987f52a842fd42225162545292b1b4ddac69ab25942f62e954988bafd4b4b9bc747d92711396dbd8e2bf3114a5aed32d86899b4cb588b6795999bee365645a959103acad6df4f2b3172df3314d157a4cf4698735a8d366d66365955993dac2d6921224ac6eb24b53d0bd8dd64c22553d4b91354bee6f1122e5660686881a1b4b5f8c7242b798f596985fccc86a6463a1b09968aea2c51c9c8ea262a3738b92d8490323b65acd2e6f35

set_option maxHeartbeats 0 in
private theorem block190 : ClosedState 218 (0x2000000000000008000400142000001000000000000000000000000, 0x8080001dfff504000080000000000000000000) :=
  check 7 9 11 0x20631d7b3510351d3c16a40d335910959a2eb78d8a7c0c207594c8b51ed4b1b1424988ba4d4a294f729a5afc938b716e4a8bebd212529ed3a524a5c9e532d04cafd3a2de520a5d3e528b2529b8b8950f63b92e16b590bdacd2cfe990d622a953fade36d32965089aa842f48b5b87d2e6cab5b98b52b6cd117498d351d2ccfa78bd111294ff1b4d89516654a645ba8452d6b131a6a4c5d7f37

set_option maxHeartbeats 0 in
private theorem block191 : ClosedState 218 (0x2000000000400008000000142000001000000400000000000000000, 0x80c0001dfff504000080000000000000000000) :=
  check 6 8 9 0x22c54c441330d94c0ca587d9926554a223ed729bc9c40e7a40c5faa62252d3d9394b2cc7daa6531b

set_option maxHeartbeats 0 in
private theorem block192 : ClosedState 218 (0x2000000080000008000000142000001000000400000000000000000, 0x400000080c0001dfff504000080000000000000000000) :=
  check 6 8 8 0x96aa48daf5171312d32d868b4dae6e26f3d2d3318dc445a6221f713968cd1f6a50bd7dc56674d2962be7a15d8d888d75729921a0a149d2e2ea505b59ad70b29

set_option maxHeartbeats 0 in
private theorem block193 : ClosedState 218 (0x2000000000000008000000142000001000000400000000000000000, 0x80400000080c0001dfff504000080000000000000000000) :=
  check 8 8 12 0x25b1306564a631b0a193881c553b172a225a4c57f5f5ae1a26235dc47ddae363ed6b9bc4489a12a494f26e2e62acd2c684cf6661f71396d34a5a2e2fcaeae62246c244ff171f65794b9dc354a33c52ec6b30fe57a2c4a94b22269cf5177121a436973b5aca48b917a5937898a34b55e1429b1ed7f3522a4f62e49c2864e59cf6362631b0958dd1d7a1317d931aac6c2a2a5c2aab0d12db4cde223242073da7a945be7a2c7558b963276fb8accd2da691724e28e2f6f296b911396c344c6265754b9384994b3fa2c50a6e2f379a8b74442dd13171327dcc48b917b890d67cd496a36534a6a7afb86a9440c3ea8c3ea1e7a598cf1367d15f094aad65389

set_option maxHeartbeats 0 in
private theorem block194 : ClosedState 218 (0x2000000000000008000000142000001000000002000000000000000, 0x80c0001dfff504000080400000000000000000) :=
  check 8 8 12 0x49c2557b1b2530d1370bda5a0e4e26e9994ad4938bd4449e96ac90875fa96374f1724d61a25a4dd7b4b938aad1caaa9ac98dc24324932b99e264a54a92d16a4a94952d1d2911552d361a2744b68e990b5a3a958e33c4488966abd7afb14f528c78885aca60618e9ba129717afb1374252e1fcc715ebd7d9a4599119b8b35c84c97d8e839393724efb17ba3c24518a1648a15e8a3bed4a6914a94db6376512650d9e4a54f8184ecb45ecdc4c966a3898c90af6494afb4c431e9e1fe9b3713153e9615ec77dca63777

set_option maxHeartbeats 0 in
private theorem block195 : ClosedState 218 (0x2000000000000008000000142000001000000000000000000000000, 0x80c0001dfff504000080402000000000000000) :=
  check 8 9 11 0x55e42c926445d363faf44e97a4b4a6cde963251115990b4e367508ba669d6489722e9b5ec54a7a2e19b0d2bdf646c3a926fb1922a5f74f518b70d62a4fe6516f0d4da949384ba2ca106545aa6362a527888d3948286373713752e4e2648b0bf284ff378dd3c5495f8688bb68a4c9e2afb5292727646e13215e89bc6c93d1c54a4f111a60af45aa5932907551890ca56e2248da128b10e9b6482bd664858f2708b6396d59c6c8dc0d32b523646e124edf64dc509222a4fb285171b66af4af65

set_option maxHeartbeats 0 in
private theorem block196 : ClosedState 218 (0x2000000000000008100000042000081000000000000000000000000, 0x80011dfff504000000000000000000000000) :=
  check 7 7 11 0x8eccc99ab44455247445c0e66951fe56a1aa51038e88aa7c4fc0d063fc52d1d81ae4a5ca586112bd27aada5c4f9375ea0e13051118d886c4d0315588a071b4c90509f88cd612bf09bc453e152b913b445729f2230d22294929979cc5457a56e2244653374b959173114a488882c4653370a594cbd164a445499c795b9bc4636fb

set_option maxHeartbeats 0 in
private theorem block197 : ClosedState 218 (0x2000000000000008000004042000081000000000000000000000000, 0x10080011dfff504000000000000000000000000) :=
  check 8 8 11 0x1494b496cd42924f48b4bd356a22e6b1b276535f616a7b3345452e51c4e6e0b5649f49ea9452da65b111f62d515978831f71511622d064bdf6a52764dc83425922945254b3b7daf6ca1f69ea5430cfb9ea945c88dc4c8b2a33b4bad622212276835ab245a92a24c255731113a9ea952e0bf5a972a517e4db262afba6c849e890d86762937d4eeb616b679b92d14b652929512a25526bf0a92caada5e4222e7b3725a5252d56c45dceda2bc528a5b9d245283cabc5292654a2ee75d9dcbdf729

set_option maxHeartbeats 0 in
private theorem block198 : ClosedState 218 (0x2000000000000008000000042000081000000000000000000000000, 0x10080411dfff504000000000000000000000000) :=
  check 8 7 11 0x137acc6c96ab41378dd26222da5b6931b0afb088d11a95a4c5652a90975a861ca5150bfaa929b6c6c46e9a46e533d4a90527b291052f6b2256224a67b1b13e2229b24cfe4452f375684a97e22eab1122a274a54f8a5225169316a41511aa905b089356abd732111d4a89e95b2d6188da54b9052ae53f3b7d8b51ff910817da247d82052eb5a8ae42f56aae82d512b929a9bc6df749236618aaa6b1b4fcf6222aa9ac6cb52e42d52f8d9355cd6c57e229acf61313

set_option maxHeartbeats 0 in
private theorem block199 : ClosedState 218 (0x2000000000000008100040042000001000000000000000000000000, 0x80011dfff584000000000000000000000000) :=
  check 7 8 10 0x88cac4ad64aa850c6e82bf2b22b31d5c840d729f13e7f4190331d29a084a93ab70a0a76075929253cd6576e65b494d24b995a4da68b17a40cd631c4aca4fe4d52912a29eb94ed65a6c328294831d434108d2854b29a48a918f0514b4151a18f594fa967657d1b11b3fe3c4fd8e2218e9726c63a669f24ca0a757afb

set_option maxHeartbeats 0 in
private theorem block200 : ClosedState 218 (0x2000000000000008000044042000001000000000000000000000000, 0x10080011dfff584000000000000000000000000) :=
  check 8 8 12 0x4cc2bcad3885497e3ed5b333f8873ec49a2d12cd0fb498af274ca16a5edf5129115a3ec224c7b7ad69a31c5693aa9a08972fc205f67f578ad0694e95afb4983fbec204f2af1f69327a5693a49b254a282890c92a4ada08895adfc66952282a94e88915b410575793f3b49bed7b211678188bb24a7abeb61136709344b4c498a91068b66b26762d42d6cf0329e9356c648b9dde2e24e0749a58a59fc294feaf09d4894b52a4df729

set_option maxHeartbeats 0 in
private theorem block201 : ClosedState 218 (0x2000000000000008000040042000001000000000000000000000000, 0x10080411dfff584000000000000000000000000) :=
  check 8 8 12 0x63d24566369e91b52683332aa256922f450b25124f4aaaa53a1271112a25526812ca4f93aa55cc84498935b42bd8e2955365b0845a9444890a951654a845c51a26d8695a4ca43ed262553d14f5fd244757e9ea2636126b90fea7d258e126a5095a49475c87f6187f7db1ca48935ca0a28eb50b9a6bee4f61908aea4c49bec5796530df61f6afa7d8419377908b730c5bd7410ec7324b73f9770b7c3d85274fa5d26532b1525ea4e3fd4231c8dab69224e5c9eca48b7aac742857a4f592c30a3ad95b3fe93410b9a4863a85925257a2929f9d949a0bee4313

set_option maxHeartbeats 0 in
private theorem block202 : ClosedState 218 (0x2000000000000008010000042000001000040000000000000000000, 0x84011dfff584000000000000000000000000) :=
  check 7 7 11 0x9da941fd86ad1728ddb49b92a8d84acb62f3d13216b211f6a940d4a53c61c1533105594b2cce129dc86c21f71b2ca59543099ecac3f8a513230da7358d89731c49c0cad11628586952963b3109711b5108d5ca2d4a266a52a6ae4bc4aa5e9711a97aa45ad047d96b4b9d8ada973512e638712451a25cc734ad42b717b088bd84fa2436124297cece2a596843b0cb52da5b667372972d16129b6d5ad06070d

set_option maxHeartbeats 0 in
private theorem block203 : ClosedState 218 (0x2000000000000008010000042000001000000000000000000000000, 0x84011dfff584000040000000000000000000) :=
  check 8 9 11 0x1173d2b44c9032134b5f9a6504d3baa5431c4cadab98ea220a9b2c469ea50992e94a2b6ca596c29ec142945f9061e482a84e69590895445522962efb172084c156e8d1f652dde2222c5f8b350a6440d2a2762ce06954cc14285057fa963b3109bd959212b4cd2cd3242fb4d52a52464a5b6d0ee3895a1f7611163bae4f23fc3bab4698fb4b9c65a691160fa8b64852d7f2ba788b116617d9ec95a062547d97c4ba8e8ba2e7a45ca4a2f2d15b5cebaa4a62fb97895097458d37dd2483a5a354b0d

set_option maxHeartbeats 0 in
private theorem block204 : ClosedState 218 (0x2000000000000008000000042000001000000000000000000000000, 0x1084011dfff584000000000000000000000000) :=
  check 7 8 11 0x11b083979355fc343265a3251b7d8b917a7dc6c529724b53b295930d4b8506da2e63b2b12a13745b254d52c35532116e27d1b7d8fb30893155a084b53f558ecac254935e85ad065b0d17a3ee5b6f4b8952822563b552825065afb12f4592b0d54c2486a364b496a54bf8e90d2829dc6c508a14a97f1d5485fc760731

set_option maxHeartbeats 0 in
private theorem block205 : ClosedState 218 (0x200000000000000800000004a000010000000000000000000000000, 0x800015fff505000000000000000000000000) :=
  check 8 7 13 0x15916fadc244ecab4dc9bca5520ab4bcb643330b52ad7a11e51a2cab54851a6f6b27a8ad2cab59c9c596d62835b9096552e5a5042da895ac84908b5a0cb6760b596d6d5d0bd12eb3ad88f2b6b327715b9d065e2d53716d9bcb4ab8336c7659b8b52833726f2db5aac4bcec6791e25b095b556283679da0c506765945065b6d25aa0cec2b5469d94155aa6435b99c34bda4e3fc88c365a13d4e95b55a14a5c9ca690142cb4af94d4f64e2b65ab50a8a85375fa1a4dc86d967b358492717e8524f151352dab5b0817ab5a5d864f010ab2fd521125fa762a0fa895a8ab134bf2c335161a5ad65b0da0c4c2833725eb928e9ec9e125b4a594ba4d3c94ad62a10b41899294e45a93799c8423c712644c9ed562a4995993b2d32d5ad061b2b

set_option maxHeartbeats 0 in
private theorem block206 : ClosedState 218 (0x2000000000000008080000042000090000000000000000000000000, 0x80001dfff505000000000000000000000000) :=
  check 7 8 11 0x5b6b72d2db5516b09054abeb60afadc345cdb6aa2b21deb6af9d91b2fc5297f0da4bec8488b2bd72554afd243ed0f6586c945c9498d909898bd2cb2992d44b9ab68d91b428969673d5a8af4366a26c5296a46d2954a2c24ca91332186a5222c9b8dabdf62bc4c94ab4a6b0d14bb2ca64b01

set_option maxHeartbeats 0 in
private theorem block207 : ClosedState 218 (0x2000000000000008000000042000090000000400000000000000000, 0x8080001dfff505000000000000000000000000) :=
  check 7 8 11 0x3ec38c343ec9ec96273927a2a4bd9290da6886abca5c9653091298aa3642417f255ec6df64d42f68f2509d92a7b3989dc42071b0bf5ec264a2b48dabc3ed1b92af6275115e96854c4e4e44c92c6c46d6721a8da1e4a44e5b659d8bd1532da69095443ee27612068a9379393b49e27899a8a5c9c81c3481c6e5301

set_option maxHeartbeats 0 in
private theorem block208 : ClosedState 218 (0x2000000000000008000000042000090000000002000000000000000, 0x8080001dfff505000000400000000000000000) :=
  check 8 8 13 0x57bec568975784eae5170d2222e44bad60220e4b030fb13b80c9c8095b84c947da4a9d11380a430d21226d2e2e735535f71b578895aaf44d892a443e92548a0d5e4948510aad518830898095c849211c64a652444a50341a656ab315e09780c9c5a92557c4c3ed5e2be4a24a9926e031b5e8992b41331b5cc2466851c9e6e426370126e898af8d832a8c7fa0e7725598928978dc06061256684b947355ac043ee6a1f49dad65b111599b8b5236af7dc861b89092c0c5694713a58af7d8b515a97136fb203290fb5e90394c94a68b31474d88cde3777

set_option maxHeartbeats 0 in
private theorem block209 : ClosedState 218 (0x2000000000000008000000042000090000000000000000000000000, 0x8080001dfff505000000402000000000000000) :=
  check 8 8 12 0x94a8c93c9492c4c21b0989929819ac11e2450abf10aad5484ca242fd227f26e81a1d671b1335192128d732225eafc334918897b378da6c84a3640d379491b26f118694b17a9ba532714da5a6f1b80a2c5788d88590abd7a092c6d32af45bec8085293b250cefb5c8929258dc06060af7dc84ad08b5c8a526e7284c944951e1371b57c057a3ec4edf7210710fb39b093b90c949385553b4dc8457a77258d92d2274d9bc055225a4ee4b0113726f57a78549f42a4fa45a965b111374da3646d162744ea2e4a116bd11b4da761220c4ed529b0af9dab5f7218692d4957b24a9ba6c51a067f9139bd2c2e6424362244490a230d13692cdd16fb07dc857212e54c466e2be4a15aa940d464dc92c845e953014dc6eee69

set_option maxHeartbeats 0 in
private theorem block210 : ClosedState 218 (0x2000000000000008080200142000010000000000000000000000000, 0x80001dfff585000000000000000000000000) :=
  check 7 7 12 0x51937650518bd4497f65a0c4ca0915283655ed642f4b3214b9ad52e56431ee6bad06962b289a66af7d87da83595f9594dd243361b3d29a49d7721b73c48bf1525ebeeca2fcfb283274ed124ed655c8bd2ff4117f494eeb355

set_option maxHeartbeats 0 in
private theorem block211 : ClosedState 218 (0x2000000000000008080000142000010000000000000000000000000, 0xa0001dfff585000000000000000000000000) :=
  check 8 8 14 0x113227732e65b44bc26be2fccd495153dd6c96825d27134b67a2a49751ee64d959504b9936a909b8490919b41b6941282cdaca0c9e9699688926e825b66697ad8999252951349abc22533578a549a8c9a8af4d4daa97d8a0db4426ca2f6b38502fedb7b52546fb0b2bed095194916b4163dce96535590f223546895cc5052e7dae69b9dc344194d3ec45d4341518cd2770d17a28e97170a39dccc418b551bed1228c7dc3486ace7a505092126b24a84d2c51bed7e1094baa42bcf6bd0b3969094cd2e12e4b17e7d95d5f0d4ddbc998cd2969dc944b53bb6ad682149a58b9d26da1de76a32bdf6296b312e7dabc2ce97250b34d88b1669b57ad612534b52965ad262f29

set_option maxHeartbeats 0 in
private theorem block212 : ClosedState 218 (0x2000000000000008000000142000010000000400000000000000000, 0x8080001dfff585000000000000000000000000) :=
  check 8 8 13 0x8915249e6ea512757c24505119391549c49c95724452513692c5e6e0975e9528f0599f53617a7b329d45e8a325e4e898d8a52369b91b14aa932d94699039bc9652cd03fa0c895188bca50d225674b14a2f83ed29519947dc555e2dc28cb920cda252cd44abc49e2b49408af14a6266a84c5c7da231b8685095f1b2969aa2a8b9298dc9d673d14a13703929338a87f296a33ec59a6e2e0a952c44a5c0c3347b5e8a554c6c4a59a4a457cd51211b8a9fc49abd4b17a78494f6548429ad671b26a59c5e12bf088d0546116a9578a327b37022526af7d941a5d864e0bda5a6b091524e9352d61b41968fb1f74d504888aad84a9a3c9e3713

set_option maxHeartbeats 0 in
private theorem block213 : ClosedState 218 (0x2000000000000018000000142000010000000002000000000000000, 0x8080001dfff585000000400000000000000000) :=
  check 7 8 9 0x56cbd2ce59ede14659c36970313a5a8b586c4cbb89b2ff0652c52eef654ee4a31c26d6ab394c6c3355e2be0615650b357a52c19b491ca24a5d3f062eacd22659adf61af95516fc4d8489af6a5dce8f27

set_option maxHeartbeats 0 in
private theorem block214 : ClosedState 218 (0x2000000000000008000000142000010000000002000000000000000, 0x1008080001dfff585000000400000000000000000) :=
  check 8 10 15 0x29ea5925b1e1417a85286e65ee8e94929ac8adb1cbda79739dc6c66849af55e45857af63630643526af09357d1d351569acb6131315e55a529b8a329e52d26b90fe46e6ea515e3f8cd44ad58e1fc8496b13089b0909b991b9db357a52c4f6bb5f59c9c29496dbe1a16725456964dd2515f4f8dc0c4251eae91b14684c4eb63ec93b348688957a8c89afd2624d0922a4b966218af498fb2d4b33fa8c1b48f9d92718efb3fb347e19b274b42069d1fd4635857c4d7f3514f458a346e12057af6df1b7dd349394b40d139a8a7a2c8dc269b832b9835bc525f7212272d12d89a073529e96c449296a59ced0e49c2b7658d9552ca106cd5adce4f0929693c945be3614a51b1e4efba3e24bd855a4b550ff378d89ba531ba7890af46b51c51c4c518c7478bd49cddf777

set_option maxHeartbeats 0 in
private theorem block215 : ClosedState 218 (0x2000000000000018000000142000010000000000000000000000000, 0x8080001dfff585000000402000000000000000) :=
  check 8 8 11 0x10353d33142a7c9c4d97e09b81ad50f590a33356a1f4195025eb3542334ab102b543a243e894a6c57a2cea4954205d50a2c46d7eaf5e843a8c16cfe9b5aacc21b135593646c9aaa57e2bc42af41d552bf1a8991321650abf0973f8a91258da157e9b04ba157e35598bf237571361950249c4d92f6f1161c46b4b93b53d1f1b54b362a2d42de364b6275744914a793644c5e9134ec9c4d6270d1469b22621e36bf4b84561a2bc3290aab9aa744e9162fccd50af51269

set_option maxHeartbeats 0 in
private theorem block216 : ClosedState 218 (0x2000000000000008000000142000010000000000010000000000000, 0x1008080001dfff585000000402000000000000000) :=
  check 8 9 12 0x19413b51c862a8924e4248da2e42a1115369094baa42be3646c4dd16a381844a2caf6386d54a1493a360fe3f26f271269ddb426e4286a37157d90d4ec8dd1e4aa522aae89ac9c45857338892fc9b42c85f626c5f8ab6695ea59288da84851b612bd17a51e4a2f4810be6b909154466623697266fb0a999c441fc44d26424de6611ea91728512581a74a7a96e24ce2317229031124daf41426d2e94f52dc450a5a9292d99d1c508a952c44c23ec2bc97868c744889c1844abccaab09754a6c9089d3a92d42b4cfb77

set_option maxHeartbeats 0 in
private theorem block217 : ClosedState 218 (0x2000000000000008000000142000010000000000000000000000000, 0x1008080001dfff585000000402010000000000000) :=
  check 7 8 11 0x2acbd25a166a924aa3456970303ea4c8b57935598579173596841a8486a4d357dc4cb596b575562bca9212132895c82ae6f834556aa39a94b20654996525cc2f5f76f1125496a484a95ed868f2722653d9a3364e17b09494284bd7dc9e8e17b091162a4fb37a68a10cd1367d44ad6531b

set_option maxHeartbeats 0 in
private theorem block218 : ClosedState 218 (0x2000000000000008000040042000010000000100000000000000000, 0x80011dfff585000000000000000000000000) :=
  check 8 8 13 0x9e92faaccc48424d16910934592efe4697f0bf97d16932feae2acb30c7aca06b543d04a59a653c88ae44f6362b6534910e9e94f88e14439293fd0d6a5955599cac0ab6386745d9422d5e7b9095711ba495786ab467292338ab5250d49a2e83132ca2423692199abca3034aad1663ad70a2442158ea317aab268489358550849917b788b0c7b7d36cb210ab95a371116521e4210287a0ab6aa2b34922e7a2b2af226a308b126af899ecac933bb9272910e21ecb3b15e4589343d061afb

set_option maxHeartbeats 0 in
private theorem block219 : ClosedState 218 (0x2000000000000008000040042000010000000008000000000000000, 0x80011dfff585000000100000000000000000) :=
  check 8 8 12 0x14914b1b29e61a97291863d94138bec9488f2b51b105a7ca4698c743db51619a5724446aa454afd3d7da847d8fb408a7d2c54902cda089d93ac73fe423ecbf2ca14b4b94d445995a10ea95f8a915293146ff66d04e23fc639473917e25765575662cd53291222cc5e9ed9b410ad2fd8e54bec7d9fe20cb1acb4b9482358ead15a46acd0e0b3a0d3c59ce5468b50c944955a1674f11b54afd2228c22d66a91f69107b34902ad17a152ffb2a6a25e6671668adcd6b228c2b456cedf73314d2c8fb9dcae430d

set_option maxHeartbeats 0 in
private theorem block220 : ClosedState 218 (0x2000000000000008000040042000010000000000000000000000000, 0x80011dfff585000000108000000000000000) :=
  check 8 9 12 0xfb41abc102a35796444c81e46b226c2be4228e6b592cd04a8834d942be1b59908a94349d8af86d6682ad17a257032f5224965221caf1f621e4a2872b9ca143392555d0a8b14395af642b925290863c84bf9593329f39272a0c4eaa117219e8bf4eccc9722972f3fea3652e2a39864aecb392a24097e54697292064da9e2f5234192a8489a1a9d965978b2cee725465240d4f21a5959aad0c789a06bfa09292532b15a5f95ba0c3666137490bfa5c0c9097129681d04e24515952e930d8b85cabc5c89b55d245193d57c34415a6485252b50d57af42b54644c44cb70d2b55ea97d8b916655cac1f76d958b32b64b2915a7d84093aada0c3433482aab1195842aac42becca1511ed9b2b4f4be11a2f9c497599253ec7d87da06430d56abd1693

set_option maxHeartbeats 0 in
private theorem block221 : ClosedState 218 (0x2000000000000008010000042000010000000000000000000000000, 0x84011dfff585000000000000000000000000) :=
  check 8 8 11 0x29ea5414334a54169f4920b3d2661736584c840f6b92b5465782bd1aa58b8ad54bec4c861568af166910faad3d838c245f87d5ba451a28cbf29e3eec3659a8833ec8894ba78a37d9ec8b851995221167928cbf88a354b0d0af2b541868af1526b15ebf15ead15e9b90d568b09949bab552177b0c3656cd599394bc5f8f70d52c941ed5e1ec93458934dd5a59422d7317b688dd945b6b7179e89e85aa5d730927a4f54218ea140d731b95965186810c38b8b5818af30d02830f69b89731c1f68197abd6a2cafb0af185f67b30d4b2115e568af0be419852e5b455d02af2db035ad061a2766115a5789796dc3d06770d2c28dc0c2fe0648a964a9d

set_option maxHeartbeats 0 in
private theorem block222 : ClosedState 218 (0x2000000000000008000000042000010000000000000000000000000, 0x1084011dfff585000000000000000000000000) :=
  check 6 9 8 0x565574ed172de1d49ba5c4ca95523ec4bae69b0d1f626aad0569d6430d548594b590c352f09137909215696d4ac5f96b3717e8386890cac5e93b4b9039b93b16b6d41c351341

set_option maxHeartbeats 0 in
private theorem block223 : ClosedState 218 (0x200000000000000800000004a000000000000000000000000000000, 0x800015fff515000000000000000000000000) :=
  check 8 9 13 0x50c1482aa32512f92c54594d30d1258a88b495158e92923b4f82cc458c559321325caacd36b9b8ab26e4dd7f33988938a9266634189c444a90d4491112a9317f055688911281102854456a1067d0ea2633736a54144ee47497499c556252a3cac95ad427aab889114951a8ecdcb0949586562cc8d15749a229f98c15724ac44ad49893188cdc17b2b4a61a55e6341548b309f49a5c13e934bcdc25692cdd7a59895bfc95cdd3e7b24a949250c6d263b2b9ba6c20a9938892cd49acf47fa3c9a95e6e2f4f626eff598829c492905496a29ea3b370792b8504ef2b7facd26ab50c2424a94c9c4352984cbd6a25c24f11b09369f094a6e66bf10d9884fd864e2d666aba090d253416982f45253e594f6a18ed2c47696475114faacad9252822d6b254c76d73314da5c4e6f01

set_option maxHeartbeats 0 in
private theorem block224 : ClosedState 218 (0x2000000000000008000000062000080000000000000000000000000, 0x80001dfff515000000000000000000000000) :=
  check 8 8 13 0x8da4a29b1b2e62b012622be262664b0929a9aa631125e98845cbd4a0b9c6cf7354c42bcbd131ac9ee37114c841c0446cf698cd412a4d56a7b8dc45730d2aa5563625d6a2372f5285ead5222d45ecd42567a5642bcf76586c453220a4d67622d15596229712ead13204157a6944a2c569ed2e0f640a2c9508a4a916933284084aa0abd348f68941abd7321133888a3af42e4b58d96590c45164c45e88b097b2af61a2aabd17e5ad2637219789ba4c8a93184cd51aa9

set_option maxHeartbeats 0 in
private theorem block225 : ClosedState 218 (0x2000000000000008000000042000080000000000000000000000000, 0x80003dfff515000000000000000000000000) :=
  check 8 9 12 0x11b1218daf44050a26a9f2f4f713206898b917b258485ed852980a0c9a88923ab990852a260226a44c2454c057a49d5b15923b014588099499518809ac459ec52603274bc6e2337113ad94917a84cc45c85ac76922a57b2124254a4a2d451ade3b018d92522647606b922a97ca41ec778e87b9489f07b80acd7a1295ac06071ba594d4d4b2966a68b99a82ea6a7b04053ea9122b74d9cd7a13f091529b0478fa6b54932a31314885b8d365549ce231b9bafc25e27cb38dc2413f21b28a5ab4b394c9427d2e4a64a1069f45cc57305

set_option maxHeartbeats 0 in
private theorem block226 : ClosedState 218 (0x2000000000000008000000142000000000400000000000000000000, 0x80001dfff595000000000000000000000000) :=
  check 8 8 11 0xacc6c44ca44755246d0394c944b88b24e835491d4489718e894292911d94a0e0646c3f94f3dca542b50bdb490d448ab46d424cc4b9aca30af86a4eee46c1e57e2fd6a910c793a3615e8f9d91ba6a24f646cb2aa51a11649d651b97bec8d96b05aa44d71bb2846943499e8616933d09eafd3f598b84696ba4ad4acc5c5fc945aa07659487d8a94f6671b0a7a451a22c99afd3f17a69332d422ed2bd24c524855aa2422d2a254813f94d4494d5965245cb5a4a863b37

set_option maxHeartbeats 0 in
private theorem block227 : ClosedState 218 (0x2000000000000008000000142000000400000100000000000000000, 0x80001dfff595000400000000000000000000) :=
  check 7 8 11 0x26e5e22a8da12455098bd64599179b87b6396f594712ce374130afc4590d2973715e4fc6e2ed30bf2355222d1b50857283330ae1b467504ca4a88b29a6d8aa0493a421072f4861a9357bec26e36424ae2068da6cf646c3dc847d8fb9791a39a387b10657883285662352f4108b4b93741c750223b2107f45846c6d634dcdd6eb5

set_option maxHeartbeats 0 in
private theorem block228 : ClosedState 218 (0x2000000000000008000000142000000400000000000000000000000, 0x80001dfff595000400100000000000000000) :=
  check 8 9 12 0x7b0ab339844a8ab32a049ba14939654ee4a09f4589f4b9944b99c17d56739ba344791a698950be8d3996117d2e59814ce645a353e6b15645c45a54117694263aa0c966e16bca8bf89cdcfea114f8a82ce37155948d21a49d179b9fc2fd564694269a483bd2c93a4a2acd34122e4dcde7224a494d68d5ca4450441d3d6a23c388ea835f82288f26cbb472aa1271d92cdc51d1a12f39d1c57a4eca88becda23ab511f4713e19481339d4349367f1375093733a4d2ea9

set_option maxHeartbeats 0 in
private theorem block229 : ClosedState 218 (0x2000000000000008000000142000000000000000000000000000000, 0x80001dfff595400400000000000000000000) :=
  check 8 8 13 0xa916654976376b2d62e45cdaca79a681b78b929e59dac69a0636564a49251728b4985ad96b34b05d508b2975276b9bc7441966237335f8a12bc99a72b56985ac9c5c8974756a2d6671b9bc4486a4a153612144291549e826988892ca44d8518e6a15fcde3a4a412e6557aa45c92eb3468a91668d12610a8d48d241027b27d6a45cfb469176988d4349510e12eb59ba7c27d2eb3488b30b546a544c6e62feb64c5f71554c44d62cc59c444c497141b2cde229f0da3ed2e25ce2af0b32a5269488b27ca912e4facc338952a546bf88a44eaab0b58d80ceb3206894d92921c3b8d633ace36bf24e5f96624e17ee7110b32fa4d22aba091b24245d1dafc548d9172368bd065289699252360d71b5491122d56b31368195b948b58ea266eb7

set_option maxHeartbeats 0 in
private theorem block230 : ClosedState 218 (0x2000000000000008000000042000000000000000000000000000000, 0x80011dfff595000000000000000000000000) :=
  check 8 9 13 0x95c0cc711751a069512bb2c2484d040af114c85716647a555211b354957229ea513284cc481c95422b49714a9286943b1ca0a4b17223035fcdc8690d9a87b928991024ad173788b4c2fe9e53d0956890d94b5890a663a2ce9f49099b2db5722929908da7c445c91159c2662156b32d3310599b5430992c1495845cacfb639fe3ed3d4c6722d652414948599e517311569cbed262ac8b0ad262ab49bec15930a257a2dcaac745ecac5ec35174969615605ba2d6a895ec345fc96825242550d499a5f7215489524b3122f4b04aca6968d11a2226b409162051711d4a88e9c5172b55830afc3c9172b5eb4c94a6305105444d21533146899d843d822d568d38cc412aa13dc857afb11624d7e868d33ec4fabc4f9a44ae6645df682af64234c69cccfb98a257315

set_option maxHeartbeats 0 in
private theorem block231 : ClosedState 218 (0x2000000000000008000200302000004000000000000000000000000, 0x800055fff400000000000000000000000000) :=
  check 8 10 14 0x5f94958c74d1193250519a227d7e6b1928ea6e9260e4a2db8723a8adfc5deea9ba78b519aaf14d0d1a6d3c688a6db4a6c757e2dabfbad24d6a3142324f63249f359493fa6ee723068c24294c94dc56b213b231a2a56683066b4fd5d7e2fcac91d336eeb50cf5fab33ba78a7d345449b9184f99f572d59b1db9d542d70e918acad5778e852c753bb794d14645cc42d69329b9d2cac8bbd65658895922e9a5364b37

set_option maxHeartbeats 0 in
private theorem block232 : ClosedState 218 (0x2000000000000208000000302000004000000000000000000000000, 0xa00055fff400000000000000000000000000) :=
  check 8 8 12 0x14f2461934d92d845ac35ddd733bc34153358bcdc5f91a868bf8a89aa362e159c3d86462bc1e55e334ca9ba844fb4c2a506252cf27c4ca129335aff3e910a5212af94891c263a0a549afc5fa7c5790da7857c257e294a968a0d4392da423416e52cf418cf0c93c88ea05627b578cf29e5653a4961b1d084a34b94e8acd3e1a575259bcd53eb511e4a59e4369e117529849490d4a526d113a27e6e995f90d0feb119e57649371ec8ed2483c5486a0e6785b2b30d5888397c7f64db48388d4e62b355a8af2763b8c95f95c3451d94b3c4b5928691d24a0a58ea76ee6bb7d3c8b8ae27cff374194d2633526e4dd3f1726a4d4b586c742c47b4c61a8eca6e6a3

set_option maxHeartbeats 0 in
private theorem block233 : ClosedState 218 (0x2000000000000008000000302000004000000000000000000000000, 0x200000a00055fff400000000000000000000000000) :=
  check 7 9 12 0xf717366b4c64a521930da792914283222d366888c34509a69f7bcb4949426992925a4b466c46c2949ad7e55468c8eb208109396ad24b53a6b92a52bf838b54b45fed23245fc465a4b55991d8419215d06cf96dbe9e48c49afc5196912967e1e4612367a8d7e6b2b2b7923b0899324d33b869b351d23a30ea391c35a216ab0d7d552465559e586be6b5fa0ecf3b

set_option maxHeartbeats 0 in
private theorem block234 : ClosedState 218 (0x200000000000000800000010a000004002000000000000000000000, 0x800255fff400000000000000000000000000) :=
  check 8 10 13 0x13323a13311284ca0db114daa40faa94daf4308b93356a445020b2b15485094c96a126563a1c6694d9692d5288495349919dc4754a14c57368574591347410d9a47693110a53b94745cb61a25a99a1414c8b99aa57a8f0b94e62a3fd2324f6b368b933484aa54b26a5ae23271114b4db3322a918b649d7a22b5949e2265b0885123519ec93923849231465094954cb6666d3b85b0a9b0c8c4950d0a998c44db334d82987e7b1ac5e9f44465a732662760a49e2212754cd65b6183a7c48e5a504a3a632d23a446c29bc8d5221b512223bcb426f1d5489ba1492c1cb5a4aa596a8d32141adac32d47428e8e9ac944368e9a93596c4c32454af6c29bc8e1247412530aa59b115244f8a948cda474cd52cb666bf

set_option maxHeartbeats 0 in
private theorem block235 : ClosedState 218 (0x200000000000000800000010a000004000000200000000000000000, 0x800255fff400002000000000000000000000) :=
  check 7 7 10 0x16a710fe1029d5eb4c96896ad697131254fa3b331414f8a311368a7d3a50c8f14b96c4c28725a5cbd8f6f0b517ad34264a34cb519b271434198f2d888a505b93c4454a4ebd8ad846489fa582e622649b4a59991d324b2b46270d11d528b9b3c969a2476e69f9382d71db991368a7e9737

set_option maxHeartbeats 0 in
private theorem block236 : ClosedState 218 (0x200000000000000800000010a000004000020000000000000000000, 0x800255fff400002000200000000000000000) :=
  check 7 8 11 0x7b2945e94d9684453f2d998bd13f3369943918a90f6bd4ed844ecf62f45e99ea90b154ad65a1cd158292d0494da5754c548eccda62a48aced4391bfc344b554a9228c8708751a0cb597888cb4a093ed313596d3e670d1112d6e21e6d25c4b8c242a5425ada63a4942febe3053f1d998a914252c7428552294f325066a964a10a9f19aa58ecced737

set_option maxHeartbeats 0 in
private theorem block237 : ClosedState 218 (0x200000000000000800000010a000004000000002000000000000000, 0x800255fff400002020200000000000000000) :=
  check 7 8 11 0x1070778698e898c769a6ea307734513418d19b9a69f17a9692514b2d63a26bf2d23b8a12f47707729b1c18f232472d5894a835f85766a2fc93ad612296732d0ee4b5a23456a20463c8d7f490c24e85369af53f4b0ae2f50d16d1e5bc7f86896a87a08429dcd32babf96c354634c9d2d45ac345a8b568896c4ca76f0d1428d1a4bfd3f3b

set_option maxHeartbeats 0 in
private theorem block238 : ClosedState 218 (0x200000000000000800000010a000004000000000000000000000000, 0x800255fff400002020202000000000000000) :=
  check 8 8 11 0x19ebf0b99293a24709608a12132d5aa7c3446896b4924f394f82c56b0d14b3307fac50a21b33608b94e8b95aa7d0625b332d45c8b917283998b95aa7c8893a2731386b45473b054a657e1335a89996899a5888ad52f1324456b739d89d2a488ad5a29f26e13788a7c4fcee66bf4190d4dc8aa3b492261a70d4de3b1119211d5fa945487786b26da1922fcc94dd52759acb449da21922356b0d238b54bc4e86d86b45061254353f335f973152ff91ced466b

set_option maxHeartbeats 0 in
private theorem block239 : ClosedState 218 (0x2000000000000008000200102000005000000000000000000000000, 0x80025dfff400000000000000000000000000) :=
  check 8 9 13 0x235312724dea21a731b2c442be722447dce56209cbee27690e644cb942a36234d2a2aea96222a36883353ea919b37509230c727ca74b344566ba9ba6d6a0e68d0772e6d15b839a353f5715246db43f8b716a2235746a7ce69b12a28d32848991328563891a22a30fea5689ed7e12a1f5529b13a4dd36991461dd322644dad50a17eb514628d328db78b51328dad891d242ea23593f88526e992a6669f69c744a99a334bf2854a254a12e6bf0f64cd1652542fb1a62362e19aaf7dac69a564acc8cb596ba4a774b2b2286469b18e29552bf8e95929f550f64590ecd29e2fca7d66ab4d88c542bcf62bc955889c9fd3e1433923ab15a91d4c94f0a13fa649f4589911145d34a88b4d3e9a1174f5782dcaf16e9fb7d3e7739868b4ca4a6c45a305

set_option maxHeartbeats 0 in
private theorem block240 : ClosedState 218 (0x2000000000000008000240102000204000000000000000000000000, 0x80025dfff401000000000000000000000000) :=
  check 7 7 10 0x93d449dce5311494f9521629f23d7a1728d23d5e5342357219a8f54c44cb612b64c45054d40ce6e626652d1ea90872b2b13f95999a86921595a840ce4fe566669f273739dd3c4748d2f416a7b248f2b1a48b113391a229f54afc4ed620a334a869210abd2c592334b11114f87928d6359222a9368af15ec924a3faf4f69b

set_option maxHeartbeats 0 in
private theorem block241 : ClosedState 218 (0x2000000000000008000200102000204000000000000000000000000, 0x84025dfff401000000000000000000000000) :=
  check 8 8 10 0x23b270a5c76ee49e6f5112a4f89fa8b3417e6b23b33ae8a4ccc559ad9a9b8ab2a23363b7313ebf9897cac96a1e48d40a622bd922b35116acd888a496b112da66ca60a2e45aaa4a39234f962bd152142a95ed3505057aa6ca16aa916a68b356329929b4558c75790d438d111b0d51864abc4c992bd8287f4452506b4284fa157f1d10ad1246929594ee22234b11562ae6e814450b0d5a89153440a742993abd05ed6e8f252763449dd650256cd124434537acad6230d9c888ad45aaac28df613e815aac4429361395a94711558b994c4de235b4fb459a7b

set_option maxHeartbeats 0 in
private theorem block242 : ClosedState 218 (0x200000000000000800020010200000c000000000000000000000000, 0x80025dfff601000000000000000000000000) :=
  check 8 8 13 0x2bc868a5578a50ee3685f27c994293343c44cafb0877d932a113a2153ebf14a45442b34bd0feaf0912955e797d84c93f1113eaf5a885252a52124554a2226b4fa4442a1224b098aac44750a2f612995f9ec2bd4a14aaf2f4529e5f64cc9907736af43ee6633652a5508d12233308742a656a8b262aa84ca2aaac8c5566311b99118988525423b114ab444fc9cd64a4a0dac3d852a1d424312a429aeb656ccd4344c90e28249e0b6bbf89cc14a0c94b2996b76110d53622d1252294994a45aecb0992afe8e22c7d9dcaaabc5768221ca3282a98ad24989378e85fd654f8ac4666ab

set_option maxHeartbeats 0 in
private theorem block243 : ClosedState 218 (0x2000000000000008000200102000004000000000000000000000000, 0x80025dfff609000000000000000000000000) :=
  check 8 8 13 0x1d4459ee830d16e4d9331d15122e3a4750d8ad5c2a63aa117a2ac9cd2e1a2f446a84254b15669216275a0c34548ab13e9d42c740715fdfd4fb2c96462e7235b8a917a851170d0bdb2c9592af1115a9362660c658d34da9b57891156af10f110ee4894295518533eca7c443ee22910fb51a662e681267114f8914cd4aa145882abc0f7114fad42b67b88aac22d05559dc1b5362ace21569f26ce621242ad47751ac44dd6227c9b888a4afd46294fb2d51691868948a38ed245aa520eea5478b545ceca6b022acb59cc45a22845f899d8443d6d560d2a391c448894d4dd3e1948aad422ab58889b57aad626d222578a1222b545937222bf28546cf15e0a355d342ad471daaa9552cd

set_option maxHeartbeats 0 in
private theorem block244 : ClosedState 218 (0x2000000000000008008000102000204000000000000000000000000, 0xa0025dfff400000000000000000000000000) :=
  check 7 9 11 0x2842362e1ecfb06b2b93749b4562a32de22c669398ba8d2631cb5dbca616a710da4e88d27436a4ce222e7d1118ba3546d135aac2f435a4e9622d46107a0a3aa916b8382a64b6b889298eb4416d6a474b1b35525355a3c419521c42729158af4f628cb50be3bc5c1dd622c48f5494d562f51717a94a4df6af26aa594b9b8a91176b20a505592b292c5e963ec8bb5a77612d688cdd262c36b1354eceede9f

set_option maxHeartbeats 0 in
private theorem block245 : ClosedState 218 (0x2000000000000008008000102000044000000000000000000000000, 0xa0025dfff600000000000000000000000000) :=
  check 8 8 12 0x1261075ca7d162ba92d2cf70509cd1d4615e7b52bec51cee163475091d0b1299151f4ae93077b9d1d5e25a9d4faac8289f1ed8e1a29f5ac68ced061ec3d972a3295f6282a350c8896b2deba3468e5713a4f834b44b58d1b1a3c9f519ad576f1054465a25b0548a82093a5ae4a5ad4a0aac55a944996a4b45a9c4f67d88aa4d56b163851d049694125aa09c5571154d84a58a15585b91155d8da28e8b531d3b16aab2961ee461ed576316ba196ba7a765b29035aad3e4b552444b5ce51d272272a5b7cb42ae225063aa93284963a9f09382dac96bec25a578881b5465f49aada337

set_option maxHeartbeats 0 in
private theorem block246 : ClosedState 218 (0x2000000000000008008000102000004000000000000000000000000, 0xa0025dfff640000000000000000000000000) :=
  check 8 8 13 0x9aa351d09f5c9529d09d09f45a84a0a9efb5c8358b157aac3f8b140bed5220aacdaca09415669efb29ea48329ac49562af54aaede1635d2f428df64b4a555aa55925b49b0b1c18f6f586ba107a0d857a4bcaf18e1375198f735089cd549cd3d5f5d1922ac83a5e2652aa163af66a2c47dcbc5755e31d2f5ecd64a13915707aacd49caf7412ca2d6829b8c10cf5aaa6534b1f631cc924664d06c21934394cbe5a13760dac5a86893eb59bd2c49a460d699ac937a5aae3b09

set_option maxHeartbeats 0 in
private theorem block247 : ClosedState 218 (0x2000000000000008000001102000004008000000000000000000000, 0x8a0025dfff400000000000000000000000000) :=
  check 8 8 11 0x3240c9b0cbd0691a6c4a56266a4689aac9486692b23a78c7336c2fb17a163419692d2dede524a4cbc325233dd0491c761a31c4994b45c365224c7d9ec45c3acbe1a304a994a6c3ecf6c70f6918a8c3626ab1fdcc5b96f9a89f3254b287830e6a5b3e46297291925fcd4a5c8e2f5d107928b99370d9192545ed64948bca43262f0d0bf638b0afd7a7b25289889cd62eabad92d4bc97afc55c1cb39354bee70d117ad935b9ca45e9234be1a3252992d869747

set_option maxHeartbeats 0 in
private theorem block248 : ClosedState 218 (0x2000000000000008000001102000004000000000000000000000000, 0x8a0025dfff400008000000000000000000000) :=
  check 8 8 13 0xb723ac11f64551d60d647d83b886bed26b14db344b44b5a28d948a10ab38aa44dd2a24d1ad18e896a7c0da931ff2d55aa49692d94a6ed15884f9a34b1253aaa45263a4d65a26c495532d7f83d91b411574ccd4b684dc8e931d86a1454a856a434948990f61cd2a2dcd68d5fa4c86a6a2d5378e8b73345bb443aaa6532d12954a8582a30ab9489ba4c99aae3a1931325a4b51d9b87b16e8d12f67a661a850baa15a9291139aa3b3714227c35c750ab5126fb60a2c11522b2549ac45491525b2548af57e17a3365a26abd22a9383afcf60d2bd4dc17532b54584943fd46759683ba0d42b114244e5a990969950645af5f624648e5a2847d928a14b6528eb342857a23a8aa843c9474a4db25589071ed32bf2467f9132d8a95e8870ba8b50a7d56c7

set_option maxHeartbeats 0 in
private theorem block249 : ClosedState 218 (0x200000000000000800004010200000c000000000000000000000000, 0x8a0125dfff400000000000000000000000000) :=
  check 8 8 13 0x162d3266ab53d0d2222f5f62468229b1191a5e3ec82b066b6107f918cd1f6b1999230b121df63ee5b33348a3c8c4896a47ccec22945587314aa321c7f7dc8c5588514a87205f60e243bed63335fd244be6a0b151d04518b129aa596bee26988b597aabd66c252c98ac541a78af8b169d6c50d2c968a358aae0f390a151823e0ed325a131a09857abf0d351d2cd62845ecd444d7b41474a0896a82cd2969e19b414b4ff988b58ec4443843cb4faa35584b42bd62cda7c442d6a22fd433530443956a57daa4262cd88897a2cfb829173ed620a19cbed4a21cb125f05162d308188ad48294d58882d6eae246cd88996c22d469a2cadbec7dccc7dc8e9e24cb512ad30a7a4abd699ee0eb9

set_option maxHeartbeats 0 in
private theorem block250 : ClosedState 218 (0x2000000000000008000040102000204000000000000000000000000, 0x8a0125dfff408000000000000000000000000) :=
  check 8 8 11 0x5a9628726ca4a544da7c27d6216264a6cfe1374999af455851a5a6b8393616a26d470713651ac50e3ecad99460a6d3ea9063195520a94fd3d464d8a31471d324928ff9695eb124a1377b3faf60e15e5b556157634da9f2506ba5cd62e15eb91164d8a958a1ca788f57aac4084dbfc81a484dbfc21a05529f99dbc12349562af4462e2c6174814fc445059a2e8a3a6ac5522e4a91fc5f9592e4a958ccd7b611f6649255369e4d8bd149a0cc428ea25ecd62e09fbfcec5ee938391848e934d19a4d8a95fd06670d

set_option maxHeartbeats 0 in
private theorem block251 : ClosedState 218 (0x2000000000000008000040102000004000000000000000000000000, 0x8a0125dfff608000000000000000000000000) :=
  check 7 8 11 0x4aa92a3142a591d15e51a6741559f76f09f40899a953a2d4929472965aa307338a8f33558a0896bec329566ba7896aae0ea37f88b2c455d042d541999412d64611e55a965b11b0aa448d5e48d4a3ec54a8c1ed022a4e2afa0c342d672093458888d28b46c1446a67235c8af1f6a313a5ca547da2e2e116a51f6b922e4b5f6ff54857a66fb1337dac44cdf6172af4a9168d25a246b946cd61ac1

set_option maxHeartbeats 0 in
private theorem block252 : ClosedState 218 (0x2000000000000008000000102000004000000000000000000000000, 0x8a4125dfff400000000000000000000000000) :=
  check 7 8 11 0x13b267294d4b0929ada6f112da276c148893548a95a8b52a64a13f05152cd8882a5474f4ce3aff2d619b6b554346535bb1899bfe624449c94d54847aa6222f4b528253696a964d845b68e2a54f1525edb5936f09bbd86b1529bb5bfe4a5bcb596f7fd2c1fea3a5aa42a6b7298ec1c66a0a4ee1a52c66a6c9dcce9f23

set_option maxHeartbeats 0 in
private theorem block253 : ClosedState 218 (0x200000000000000a000000302000100000000000000000000000000, 0x800055fff404000000000000000000000000) :=
  check 7 8 11 0x99d04b694b9cc6c16eb51415ace6cf2919a41d6a44565436aa34e9f2d2724b5394e84db4d7a094ac536d31115495d9491bcd8bd2bb29b28b3a0afd9a21a8daa52916234d0d4a6c6cd0d3a7bdca0859d7e0f4b27257eba324b13c88d28cb72f9272bebf3596f59d9d6b252fe5b551a78c7d3e965245f8bf66894c9cb75ad76cf1d

set_option maxHeartbeats 0 in
private theorem block254 : ClosedState 218 (0x2000000000000008000000302000100000000000000000000000000, 0x2000800055fff404000000000000000000000000) :=
  check 8 10 13 0xbd222246528d14994c7420e7f5bd04a093a08d88a82b5929254b61ac90fed32462d4a3a9b2386923968bd434a88b4af4b1d9ec23266e5a4a34de1b4d0b5a1ca42d42a6db07358cd1536d51821d6b6d59d67419285fb34494cf5faa496aa2a317e59c2351e07e8f52aa4d335892c250d287293f8acca59eb58ed2c6988f14d4dcaeb70bf2db2335a9449d6b9b4689bad56214faccf417d6a4cd04699625a4a5a6899a0cdc88a822c5a739868cd1622dd9ea308fbf99e9716e274952954650652bf155abb4caca9648c9eadeaa2ceea2b34f19e5bd26bab58e92323abbd5416a795194d0b53dd05374f22e544d3a6983a0cde4b1b

set_option maxHeartbeats 0 in
private theorem block255 : ClosedState 218 (0x200000000000000a00000010a000100000000000000000000000000, 0x800255fff404000000000000000000000000) :=
  check 8 8 13 0x1613fd4b48c296269a85497a5284aaa59a9ac451e1529aa76de53e532d02a53ed30febf668ff13ecd09b7faa491ca427ebab95a92d19a5ea7c54a52bf83c945e99217ea52c59a48c9a8b127e4f115a83364b2724f6f5c890a5c589835d29f2d08f4d92752b365216a5c890b0532484b1a4a7c295821e5295aa6dff050bd2e5a6282a95a8a955cb54e65234c94a6c326cb5f90935064d852958cb494d0666414b51925aaa4a092d4153625c82ab29bafd6e5e16150452d95524e5619acb6270d

set_option maxHeartbeats 0 in
private theorem block256 : ClosedState 218 (0x200000000000020800000010a000100000000000000000000000000, 0x2000800255fff404000000000000000000000000) :=
  check 7 7 10 0x11341489a5f0d0a3cf49acde4e414ff9192309f468b94d53abf20e49d3ed30b35466ab592af49489f5dd4382d2489a1a13ab32462353abd4884257a44ede9d14189c36f64bd2353c9a99b1363884c35372461ae4e2c3094e91386a6ebd11a27e4e1354fc9ca0c4d169296d6b2d

set_option maxHeartbeats 0 in
private theorem block257 : ClosedState 218 (0x200000000000000800000010a000100000000000000000000000000, 0x202000800255fff404000000000000000000000000) :=
  check 8 8 13 0x10d504504a0a7ee64bcb427da627d2e1fc8f1925712d5aa7d073320a44496d3e662128f5ccff91a6c242b38685ec945e91b2f82888c96821934110d5a8a0afc88a7d52324436831359d7cbfcd65a4845ec944b66aa0ccda626e34e1a4349baf60b210bf838b109f66ad623252824951e2829db7925638bfd0c86a365e4d49ac36272d3d8bd26b211fe9690916a8392cbcaca6a5061a57d2d88ccd375b0cd152b52345b6670d1a65a8cd436669b9485aacc5ea6c2c7119b8a6c265b33132504d345c1e4a16b370c92b9fc0ae8d88a0aa314617a8d9bb3c2e62226a96c466e69a7e4f6b

set_option maxHeartbeats 0 in
private theorem block258 : ClosedState 218 (0x2000000000000008040000102000300000000000000000000000000, 0x80025dfff404000000000000000000000000) :=
  check 7 7 13 0x1294d43345aceeb69ec449a8cd88cdc2a49d296b1a68b5c968256c5067325b784459a7b5ae522c294d944ca8e1934b5aca3dbe8325b68a916a2ad6f41a796b2936f1212d56e16ab7b5ca63b0713b998a08b588ccec227733a7c8c2f44ecae4bac4b70bf9aed6abb78912525e99b1114994c75262d455a776f0d68382ad6a66dae236516b52e0e19b6188d0453e52a4c751e4eca4c749d93b8edbd3f27

set_option maxHeartbeats 0 in
private theorem block259 : ClosedState 218 (0x2000000000000008008000102000300000000000000000000000000, 0x4080025dfff404000000000000000000000000) :=
  check 7 9 11 0x14633447517735587728e364a423b49b9c6cd78312e11d4ecaeb15189da8d6e2351d1164bb342d56b35af5576f2420d6919291d9b85ec860a2c445dac82bec38871174daab66a4c0ab8897b256693d2f416aab88b34ae17b2509766c168219aab20a5b28c5b8668cd35c4556b5468a3046ce26b5597ab58ea3c2f6363ed3b19a892225e89d9d90ede13a6694b4ee0b6114b8ecdd269f

set_option maxHeartbeats 0 in
private theorem block260 : ClosedState 218 (0x2000000000000008000200102000300000000000000000000000000, 0x4880025dfff404000000000000000000000000) :=
  check 8 8 11 0x434a6a6f3d0b54284ad563a1cd1d0b71617fac642cd2baa7a160b4904fa7a5753986d6429323aec756a1465352eb127227d379e95d8ead494c159b1113e3b959414fe25c566de9f099243498e9694864a9bbf8aac345196f0523a13e7f82dbee73b14d4e559aa9390589cc449ee6f595a89dc8464921506ab33121ac8750b19ca169b7586866ac55913ab9097275722429d4c99435897998ac92f559086b60a54b58e8609fc9e8cd53cd7231565b8ab4b8b751d7e16cfe56d3f21829694e44e499242aacee8e4ed927b08f5588f4c9b64abd

set_option maxHeartbeats 0 in
private theorem block261 : ClosedState 218 (0x2000000000000008000000102000300000000000000000000000000, 0x48a0025dfff404000000000000000000000000) :=
  check 7 8 11 0x36a5c36c74256aa03abfd2eb182b34a594b8e93a24ab114945eab1d4159a9304bd342b697589494fb35fe13e4a56305274b586a3b3b02aecb07928ab2e69f9a844aac559264cac44ca9291a7e0a254b908b4b88ba5a663a2733526b0709358899525234f97248d5705b08c112f330972d66723869332b29aa3a20cff4b0b98ed6e6ebd

set_option maxHeartbeats 0 in
private theorem block262 : ClosedState 218 (0x2000000000000008000001102000100000000000000000000000000, 0x80025dfff604000000000000000000000000) :=
  check 8 10 13 0x46d1d24664cd43266b2d226215f623b55ab8ff123306aa17e9313749a352b1da48b7246252931525b8b7389a52b1d286b49239c89bd350a2462369aab92ac65acd055a5e6a9296e494b7589352ca52d2794867d965f61054b1e5f256488da1b5925ac90c996cd50ab516e2fcfe49d1d0ab9696e93c844365a7fb289526c3fafc399162c32322e663fa364a4dd254745590d4951d4d844cdd6e26e9f2ae4e7319e4790d4b4968959ace447a151a2373907b3586b3aa15369719e4f91d27d6e11266cbd1d27d360d69119e35a051a8b26a26e4a435254743dcd66e08ea5cf6bf07b4eacc7f9254d4ba9fa590d47535969fd6a46c8690d9a9352424d6b69f96a5c22e5afb1719685c5598dc8d2d2ca958e823696970fe7fa6e752e28687f43467bfe9649e6e8b9aad582bd

set_option maxHeartbeats 0 in
private theorem block263 : ClosedState 218 (0x2000000000000008000200102000101000000000000000000000000, 0x80125dfff604000000000000000000000000) :=
  check 7 8 9 0x88a34a50975ed549c85fcec5b953335294d5545a5555f9395aade230d136152a5518b324e95136a54b8972544843dd46aaa55f92725e0929725692bd5ac745187f5e893ca54a4a444af63a28c7517b3703fa5d7a2941fd2ebd8ed449d8975ec853305

set_option maxHeartbeats 0 in
private theorem block264 : ClosedState 218 (0x2000000000000008000200102000100000000000000000000000000, 0x80125dfff605000000000000000000000000) :=
  check 8 10 15 0x13b2524b1d4e48292317a52d563b4927a4853da49419c8a4bec0e6b194c14ee14a469415ace49e839afcf64f85fa3d4a894287307b2d512a5149829dc9b87b15c73039afcae1c51eb50e68d11e4091a9744af6a29b17e28c2354628d7e699d9392471d88aa45f9561245991d21512574d8153412e6aa90a8d3585f911469ad3f4910a2344150a235666b8897d462673702bafca4a34854da24e64845991eab11247cdd16b70091389ad7a4de228f55838d1c1c56a6b13eb34b8ab04fd050a5ead45e89f82a45162351d13e23e461ad2f3b1498ec45472721a4769216b4115652d24668cd9c9238ec4552282cd137668a7d756b1d151b8d264ec7

set_option maxHeartbeats 0 in
private theorem block265 : ClosedState 218 (0x2000000000000008001000102000100000000000000000000000000, 0xa0125dfff604000000000000000000000000) :=
  check 8 8 13 0x41486a145461a4163b5705f95282a94b58ed248ea4a3266a3254d54cb4558b77fa4a5245495631d0b6f9692f55d3bac89684da5e1a8912593ae4a4972554fb2932db78fb7fd349789b4bd657a1f73d16b251532d17a2f56b590852f455d265a3eccea932db0d35622d36516b3d03433b60a96db2d94894d344d94d5595b5457f55069156a5a4a532d09b2b89b39ad63a26e14ac7166ffa48a527d124de867f276498ff06b9da7d16b702dc939b9cd121272f94a6c2e525a5925559f627cab13e4bae57a9dc9e0acd

set_option maxHeartbeats 0 in
private theorem block266 : ClosedState 218 (0x2000000000000008000000102000100000000000000000000000000, 0x1a0125dfff604000000000000000000000000) :=
  check 8 9 12 0x29496c142832d89849d052d82d8453ca7ac65a415272909f2828511d9baf56a4b4bd172518a33fa4c47adc2f63a9f82a2c8884bc1c9d96851ac6c7aff6924ab98290525cb92931db794994cec48d412965a24c4dd0596905a0ac546fb091498348b948a4cce15c9d519375b91d04bac48ed66227926e5051d96d2483a2641e4b39388710433a888d8c7135a5c444939b8498eeb138a8d1e25ca32224baa53eab

set_option maxHeartbeats 0 in
private theorem block267 : ClosedState 218 (0x2000000000000008080000102000010000020000000000000000000, 0x800055fff504000000000000000000000000) :=
  check 8 7 11 0x13b56486c5cb2a2a416a31b1f69281ed5f25b79179488b07d60abd33146578579f6cb258688bc842be773328225aafadc362a5345ea2a82d4636cd11622c549169d8a841a841951b67a2d7a49454c5424b0d49af55e2472d0958692946c5892a57c35476508b0a357d6e1a25d238dc545783d9272d596c22bc4aa8e1a94c959a3fc428accf4ba1f70d358c11ec46c543a8953da5d3abd26651d1e26b0d12f2917a8fadcb4478e64e8ce22c48d9ab32babd6b09

set_option maxHeartbeats 0 in
private theorem block268 : ClosedState 218 (0x2000000000000008080000102000010001000000000000000000000, 0x800055fff504000020000000000000000000) :=
  check 8 8 14 0x494f73fc35b1c3fc95848b345e4acd18e52c51b364a2bca37d8459c4bd06b28ceb351672509351a56122964ce766b1668b7bc344c9417b863af428d16cd1f62be978f848246a5d96134d5047dca44999a0b55be970967c947bcd6c2050c5d8e9329a0f74252a778689308b5099c7720d9aa3109335164253b22d06afb999446d1552850c6cfb6684ac3445e36cd5992d2f4929158b8bd3357384d2c99ced06bf0b5968c724d7a2d449af6963de7707

set_option maxHeartbeats 0 in
private theorem block269 : ClosedState 218 (0x2000000000000008080000102000010000000000000000000000000, 0x800055fff504001020000000000000000000) :=
  check 8 8 12 0x4945451707b63d062a4ec9dd864acd22a5bc7dd866abd2522e692d2d8f2d0b38d8a0931506cb154958e1076388dd562f1518f255e929173a5b1e5a0b596c24929158bd2c84bee861135a95e2db1545eb62b2b6c545662b6fa5b1c5048b8a55a830af4b545a262a2d6130d9a9c44362e49e3612a9ac3459af41ec3d8ee818693555c1ed26bf5eabc2cd7a2535b9681cd7b652085e9ae0eb5848495270946c2d55e494b5848af25ede276367b16a1ed1b57a2c25546116ff27b1b8a89e9d56a3fc3097f15a08a392acc27516949518dc5d9a0ff8a89ebfd2984acca09419ac35ee8d

set_option maxHeartbeats 0 in
private theorem block270 : ClosedState 218 (0x2000000000000018000000102000010040000000000000000000000, 0x80800055fff504000000000000000000000000) :=
  check 8 8 14 0x5251117357959a4a9f1b3fc5cc66d2512a78cd237552374fb7c9c5e82be369b668bd4295d88ccc5e9732374719a5a6b29dc0e46103b4a266616d81a2b2313791a6f3a52ca5d1cb693b4255f2916d44ccec226c3faf42ccf240d46af13628d5f5d4c9230d391d76230d17a9d82557a4ed669b20e41d1ab98a8b9083a7b364e2374f0955e936a78a35c8a34eedb6929e5cc5607251ee3dea2146af08d8ba4e4dd0abd84895274888bda7dbc81c362b350b34a50329f754d9130f75596616f033c9f4c48b49235e9c61a23cc789b351252c55bdd130bd18e55aa69689db45ad5b3a94f49e9615f6189c260f2d

set_option maxHeartbeats 0 in
private theorem block271 : ClosedState 218 (0x2000000000000018000000102000050000000000000000000000000, 0x80800055fff504040000000000000000000000) :=
  check 8 8 14 0x84c8c84c6ce248c91da6222072346cb4c452b6530a12eaba06758493b1a606554abe1323b0d545093607f5491aafc494f3fe9a2a37311a3f98f4953e2e152638aab1cff517d844d94c2e244245ba2f06146fbadc6e6215e4a952a32ca5d696c70af5262e3f83d9c58e890af597222ae234f9388b061445568d92ebf1162357530a26671504d91b613888d2251622c4ba6c54b1cfa53c56e236f11359bfd0a2278521a49c93dcd4f88a268b16e5987749d8e18f13ba9f52a56c7fb12a6c24a78ff46a2e2b2d07b046c55073b40846acd52254699edf621a40da4208b33d90394dd4598772fa0caf4588da9f15236a7c9d8e2470d0bdd961a8b9ff152969bc0ca7c9cff25

set_option maxHeartbeats 0 in
private theorem block272 : ClosedState 218 (0x2000000000000018000000102000010000000000000000000000000, 0x80800055fff544040000000000000000000000) :=
  check 8 9 12 0x48c4d4a998dd4818f69b1038d93155d8ebf15263a6631df640d3345d347b9338488d7f94d22d8f2d0ab1568b698c7968b2b1e1217eb30ea4687723d16975489513648e6a44c95247354bc243ecc8cce9a26d0392c5440e4a20725b09157b89ad86272d4ec34456a2424838994ba0c4da3699abe061ec918814c552214ac9c4559ee6b1507b496a31b6388b1679dccd2d24e3ec478fe53ed7271128b8a83fc9e12c74a84d6122ad5b968205528f0af41bec8b8ab1e26247352262a61227422e6aa9b0911b784e9531386cb4ada9e31e0e24e8945c55eebd

set_option maxHeartbeats 0 in
private theorem block273 : ClosedState 218 (0x2000000000000008000004102000010000000400000000000000000, 0x10080800055fff504000000000000000000000000) :=
  check 7 9 11 0xa50b78da2c928a5c0e52b503ec8d2a26d6a60d3d40c596964467ad38d84596ad37bd744d6da4d56a2d5311164d56a92d2da609922d529511622e66a529eb6cd49489753d5d88ad5ef2d0bd27b33a68c129e4da2c45d833598c5492903988af161a5cb64609757ccc5b9364f6671516652c4eda55f25a68b5948bf0c15e95f3d29aabd543ee9a5cd673eeaa98e245f89954982247575ed966b09

set_option maxHeartbeats 0 in
private theorem block274 : ClosedState 218 (0x2000000000000008000040102000010000000400000000000000000, 0x10080804055fff504000000000000000000000000) :=
  check 8 8 13 0x49c889119a95192ad427b4d557033313d9991357e6a5eca68af17ebd9ecd6a24945f9135ea2f7b20626e12b514d4ed7a8b96781ccee29d0fb495313290925ab513725598c14b489cc466c957a52ca497afb1339e9368ba68afb344f57b311364f54dafccc53dee9ecb622ff2664f64e13392b35139d9732fc2bda6284af5fb342bee73d8b88b49e2215f2516a92ceca78bf92af6ca29e5ba2e9a0cd5aa6c88abc5c66230445abe4f1708f2bd133297ea97d8bdaa30929e5dc99d5d7b2124ccc391aa94929b55b9857c24a8d3ca78af51c943eca8d3c57c954791b2b349385ad26e7831f688867c9ee62f4b9aecf64634c89857c5da653c8bdcc669676593a8c545120458ff17b9a9f27b8ad6971b

set_option maxHeartbeats 0 in
private theorem block275 : ClosedState 218 (0x2000000000000008000000102000010040000400000000000000000, 0x10080844055fff504000000000000000000000000) :=
  check 7 8 10 0x2972706b1b1f6426362cb1b91af446d363fc91c6d6646e2e5ca144a56653c5cd46371122e89903b08419f47dc266f35057d957a9d8839ec54af64e4ec83c9da626c2e60e4d93b5b494c46c3698182be469a91b0d761b2af4839361ecf30384c944e9fe3fc4dc8c9bcd493ca6122f53712b293fc66cf42f51e1eca7a2dfef78889ac26272d

set_option maxHeartbeats 0 in
private theorem block276 : ClosedState 218 (0x2000000000000008000000102000010000000400000000000000000, 0x10080844055fff504040000000000000000000000) :=
  check 8 8 11 0xa3acb1b1274a6cb092665093349d4a29a204939b5338dabeab172061cca7bfd1345855d2b293fc5487f1fe8b4ad56124450399cb42ce1216e8b1ee4e27494cec9492941f1b4b8186108357a2c41e07172527f8ff88acc24e6552a0ea951851a066b13727606a599c941828b999232ae536671baa9230b984a4727212abc6c919feca14b7fc8d1322289d544788b3044dc25fe95968951530317e3dd09bd91799dbc91a228b923abcde6a0653dafc5989d3db344a8951521ee12bf0f60f6653082399516cd3fda435cce4abd

set_option maxHeartbeats 0 in
private theorem block277 : ClosedState 218 (0x2000000000000008000000102000010050000000000000000000000, 0x10080800055fff504000000400000000000000000) :=
  check 7 8 12 0x424929094bc8444b1c9d8974daa41ccfa4a466c543364f251a634c69a6c3c8e234cfaab83cb55223697086a94f68f63c44848b796884a4a958b915494888971571183cb58e20f25073a38c735cb552851270e2329fd1e45441cf7274e841a7442a4a20c9d23e2b17236275a70d40abc66838c8c91aeb112b226c4dabda7298689d0815193a831069512a1eec29b928a7cec51d2e5b03

set_option maxHeartbeats 0 in
private theorem block278 : ClosedState 218 (0x2000000000000008000000102000010010000004000000000000000, 0x10080800055fff504040000400000000000000000) :=
  check 8 9 11 0x4d8feb30a948536535332a6aa1666391499c850b2d083b1cb3b89022cc7fb1cf22775510796b1c7f8cf329fd524f4b1d353b166498b34dd964325093909110cf2cd367f3a8a924c908cf2ccfe9b9294d1527513626d6e26cf7254e8909365ba7434e765bb049d96e2acee16c819fd36a94a84d8ba26c7bcec81c965aa952c342cc94b1c31def2d3c8931374d18e85039a75a60e67b1a69d143071669b66c964305

set_option maxHeartbeats 0 in
private theorem block279 : ClosedState 218 (0x2000000000000008000000102000010010000000000000000000000, 0x10080800055fff504040000404000000000000000) :=
  check 8 8 12 0x5ce4e5ce7a40eb29d2622668f26e92214b39e826ebb1192b3423d9a2be2b0d0b349c7fa426ba595616647c9e3614281236455025521a4dc795491b0fe3c9ed02650af8a90315271a69d536204a90cb0d0c73dc94638af54c553a2dc49e5a4c492d74caac8c12de1a9d25a608ff0ff3d4296509bc489bb8cb53d5662a26c2a64263d9446d3723091d96872992b348b0909b276499fe1a4347f8a986c54939273db1d4a29a1fd8f15093b4e0a8a854c344d8c73d86542c56e6af0932a4fe15315161536430d69ced3a0624eb3b51937212428a83dc860a564586433b69838c548dd341e42ec862b498ba044566620cfe485150fe4968f655264ec70a59889b909312ca88a3c4992157a6e2a1468324277049994fe9b15ecf92aa59afb

set_option maxHeartbeats 0 in
private theorem block280 : ClosedState 218 (0x2000000080000008000000102000010000000002000000000000000, 0x10080800055fff504010000400000000000000000) :=
  check 6 7 8 0x1132277b11e448b5495364a49969c6cbd903123a19fc94a46d3a58bd31c19ccd5ea6c264fed38dd3c638af1471512166c6d3617a23cd6a3c6da6fb

set_option maxHeartbeats 0 in
private theorem block281 : ClosedState 218 (0x2000010000000008004000102000010000000002000000000000000, 0x80000010080800055fff504010000400000000000000000) :=
  check 8 7 11 0xca7f274868831dd3b0305966a955e893d1e5a2769a936a313a84a5606b50adbfd665ea062f481a0c81d3d3127613b0d91a076d4d9030ff4d48e862ac46eca58d4bb0d1c7da0f3b93b346693aa18b7d9c52e0f219a855b3484a97351f6a5d1e4ec722a2758e12acd121a6a8e9d5590d246c721acd5782ad0a4353a6b28e4587f42a5420d5e41cfecd5e89512a2bcfabd17222c6b3e895156bd669943357a1f5034ac1c0fe856687f4aa6d6ad3

set_option maxHeartbeats 0 in
private theorem block282 : ClosedState 218 (0x2000010000000008000000102000010000000002000000000000000, 0x80000010084800055fff504010000400000000000000000) :=
  check 8 7 10 0x1fec125a9d1831b4349da2a4564e27b278da2c52e4617b598d91b938aca2a93cf4ca4ec9dc8c9d937acc6d36b51039a88f9d866ad4a5c0e461eebdc464e5349398f0510e247494ed6b0d8dd3c57a86434af4d8579fd8e2d5376985e98f0529a5664243662d38d9051479eb364e27469936ff26a205a70d15686893b356abd13a4a8d32cf2313a51d9b27449355fb1e2afb0cd4b55125a46cfb1f6b99fe7b27a386693b1516a49c9b6684db36e32d9188ad4452cbd9692d8ad0e9a25b6f13a26e5ab525a286a7cb6de07f4ac9c5ac4e6ebd051a54b58998391c366b09

set_option maxHeartbeats 0 in
private theorem block283 : ClosedState 218 (0x2000000000000008000000102000010040000002000000000000000, 0x10080000010080800055fff504010000400000000000000000) :=
  check 7 8 11 0x579f492a5a9502bdce363facc254e65588db4c84a367f47af4668fa3352a24b5d1272be4acd639351464948366abe061274ee361fe132511e23c55a5507355e99427a85668ab25457b357a33466cb466a5b0322a1a73d8daf69e890af38847a5cfe26b114a4a5c9e9e2432d0af38accbd20628c8f699ac255a67f92c1c9699a818969fc3feda572ad661c51b2367f16d6687d82a3d7a9b

set_option maxHeartbeats 0 in
private theorem block284 : ClosedState 218 (0x2000000000000008000000102000010400000002000000000000000, 0x10080000010080800055fff504050000400000000000000000) :=
  check 7 7 9 0x27b1b25a8da648d90523d8e2bc55d0d1621a41636c14cd3c2be362631b1564d46b52c558e24d3511b57a6c57b4e42fb14a0fed315b83a361fe46c742857b4c46ce646d5e9b24ec70ca1954a50943459fd9b2521a639133ec91c6c5593855a5c86a36af4d842afcb3284ff09

set_option maxHeartbeats 0 in
private theorem block285 : ClosedState 218 (0x2000000000000008000000102000010000000002000000000000000, 0x10080000010080800055fff504450000400000000000000000) :=
  check 8 8 14 0x2cc55b4c57442cb5561672d93b1caca9e53d1623693a8df6c1063c2484b066a2e496aada70d0ab8693d8d8af15ec71a62bee62ae868ba7859a848690649ce29511b9391b49e423fe5a8584895236d307f0af328855ca8cab22a1fe0aa145851b0446da74d4ac842ad2ac77d869a4c909f45587f57927137211fd66a1093909432acb34585594793c84d231ca341a564acd24243486b1e2a46d4315663c9d9a1f68da2c49d9a46d0345c544566b0da788da8c17e83db62ac714640c9b98f274990731cbf28eaf3fb364aa5

set_option maxHeartbeats 0 in
private theorem block286 : ClosedState 218 (0x2000000000400008000000102000010040000000000080000000000, 0x10080800055fff504010000402000000000000000) :=
  check 7 9 11 0x28f1b20e7dc851114f0898dabc136a9a7c459a3354717a53c8966c6e4e1febd90c542129520e55a6f215ecd4156cd9387d31c46d36b35784dd748d9362a50ecd818b327b2741cb692731e13355ec94224ea28c2a5664a4d351d2cd60fb3524f3d07d88a2a894596129f4b113272da51d1f075589b911948d3bab3459cf47f95b83c85372d

set_option maxHeartbeats 0 in
private theorem block287 : ClosedState 218 (0x2000000000400008000000102000010400000000000080000000000, 0x10080800055fff504050000402000000000000000) :=
  check 7 7 11 0x27a2ac9b0c14a9530d1a6fb9082ae267d24289a2e5a07f32a842de4226cfe951075591b57a144859ea992d34608b79e8fb15281c36622ac55ac28dcf64e4250317363c9e5a34c45b3456d1b1365097483a159a41da72124ec792d1c558af5f886a5454afcfe49422e13130c12ad2b276395b1836f0a5b1e0f251a656d6163bee4335

set_option maxHeartbeats 0 in
private theorem block288 : ClosedState 218 (0x2000000000400008000000102000010000000000000080000000000, 0x10080800055fff504450000402000000000000000) :=
  check 8 7 14 0x4241fe12c7084a2e6a28c40d17155bb04638cf31c6d32835936ff3e9131153fc0c16e367fb0516a907f0af5f8b34d865b49c55249c2eacc9389b8aa36a950848696a90955b8b3284af09323cdb1349d52ab11e4292a50c6c2155e1d45090a615192921b2340cfe9b848934a41fc59abe433d1ff2d093cb58f4f10e21c9363855936950fe46dfeb390c94fa454679425d0751fee64869645506c12268d9fe81a149493d939378dd744b6063048ac464e3fd1531e374f14f51e4e16e950a9a5a8e06254af8dc951628c4aa6c2374d459274ac841431593b1df6cd

set_option maxHeartbeats 0 in
private theorem block289 : ClosedState 218 (0x2000000000400008000000102000010400000000000000000000000, 0x10080800055fff504010000402000080000000000) :=
  check 7 8 11 0x57c0d2727b1b1311833d8d863a1a2e5ff1507f4d89badcd71ba7a2c548d30d61dc6545b34fe2548da7a8b13641d6ed390c942bd276989ec6d155a4da46c8da2a46c335162851f1544d1c1528f8d9ad8e2ac5f9564d9ac2bd36cf90beca59560c1329f516183214d8cf1b51e26d570973589b479f41fd1e1826b0d67f4d9950a07f66a3c929741fd16839954222d2731d2b09

set_option maxHeartbeats 0 in
private theorem block290 : ClosedState 218 (0x2000000000400008000000102000010000000000000000000000000, 0x10080800055fff504410000402000080000000000) :=
  check 8 9 11 0x1b496b1c4848b55b4c5996e2dc92a2ad33c822d56d3368cf0e21dcd6679f5530d24a31df64965a4ec7fa2c276c1908a3136c18abec8ac961aa511bab92d6392727b1b1fe8a84ded711939371ae374f458ab23655d3c54a7b271824a89549e7b2107fc855b548c727b473fd1621491bfd1555cb6120fec70caa9143090a38a9a71b2361fd8e9ec9c5093d4564e28417d12b92bda6126c11831554c85f62544aa4f031165cacc4797e28493beca7a8e8bbaaa459a1a5090d4543bbfc22c936792722d4a65549fc428a59ad1ba68ab49d1ba385996e8b0a343d84bf9dc864acd

set_option maxHeartbeats 0 in
private theorem block291 : ClosedState 218 (0x2000000000000008000000102000010000000000000000000000000, 0x400010080800055fff504010000402000000000000000) :=
  check 8 9 14 0x12566ccc9b17a4c63618e5ec566626c51b345e95e9d90b4c9e9254f59a434578d35593d4dc56b243447b362233448e9f150af8dc942ab1b9e93d8ad661226c126a99093d45486d251199abc0d688d3d52c723624e42524af43666d37d914529339692329420d7b3d1025293d5ea6c55a7a0c14daf5f606baa9369d2962e898a8bd0fe0a551aa65acd1370392852c34999337d886c8e9e2363faf67a242bd4dc56b24948da849e91b668771829b86a962246cd34960a610fe0c77faac88d3e5a45d094842af813ee434d25b1186891c6c818a9908b7123a4aa47dc852b0d21a55911a7cb6ea121578fecd267039287f31cf724296b4e0a7d

set_option maxHeartbeats 0 in
private theorem block292 : ClosedState 218 (0x2000000000000008000000102000000002100000000000000000000, 0x800055fff514000000000000000000000000) :=
  check 8 8 12 0x712945e898c46c72511e939ff7b08f4591341448dff15a088f3fc45a0ab92636992a445064627c51ce6bd928838eb1c4286d1698893d8ecdd299294b3308890d8e25b4f9987720c8f9386d17c5794649440c54e7172cd1a484496427d07610f3329c5da634c9b91548e42731158babd36b10b37f88d1eeff3391724a41e2f392f8469cc770956986991b179c97c8290733869c1ceeff0958a8952a646afc084dc849ba83391218aaa422b4148bdee62cc8aa665f1524cc2fc9ede416534714f58952416532307baf51a2f5a62cd52ff96a742e5171a73d1a61b5468f1ee4dafe6e4dca5243172422962e45d1f27948c72660a6cde4b0936851c562e1dd668d0ce3b966a91732f85f133496427736b4dfe93

set_option maxHeartbeats 0 in
private theorem block293 : ClosedState 218 (0x200000000000000800000010200000000b000000000000000000000, 0x800055fff514000100000000000000000000) :=
  check 7 9 10 0x20c39a549394a9310646d2a22f154999c23cae4982c64b27b183a926672291d0ae4b92549d26b1389b41b43695e2a4943cc5493a68536226513b0725aa55b92d29e55541b3c5455541b3dbc25e828ec345894d24652c76aaa0c6ce33311d0734d3a85893f4d09fa6a7222e127ddcc589f624f4792d94ca28e8ea9438a5e5b21

set_option maxHeartbeats 0 in
private theorem block294 : ClosedState 218 (0x2000000000000008040000102000000003000000000000000000000, 0x800055fff514008100000000000000000000) :=
  check 7 8 11 0x358ce11a6708d33a0d4a2d4359f52e650839992528d33359290fb115894318e6b8ec1c928954b9255988b146612671d2354a770d621d31a785199c5ec7451ac60e22c5abdd4a294b50e23bac52e8f23a35893d862228d11328536c3113fe0e5041ad7b230ee2b71535c452e9f11a38ad22966610e6b17b093ed8e1f66b1298388d5298546bf

set_option maxHeartbeats 0 in
private theorem block295 : ClosedState 218 (0x2000000000000008000010102000000003000000000000000000000, 0x40800055fff514008100000000000000000000) :=
  check 7 8 12 0x16b292829b87dd9541989652969f1b2628393141ebe13e6d1624faa252cce6ea0a460e36b50434ca62354b372869f93c94368b331c3894b333089753d1652499a0d6a29451a2c9b937a7936b58d8b546d3727e4f1d24a23d635aa6608f4bac423e662fd0e8d7d8b50b1b1951a7d848e933a7c6e462c646e9e8f02ed851e23ce253e9a6523a5eafc93931328b14da5c5face8315

set_option maxHeartbeats 0 in
private theorem block296 : ClosedState 218 (0x2000000000000008000000102000000003000000000000000000000, 0x40810055fff514008100000000000000000000) :=
  check 8 8 13 0x4a49529446aaa0ea714a94b1d24249492c866e29494a82254a58e9de92162a309b8a94b4947a4c5aaaa468b52344f9631b918244e247c6c6386b8dc8eca11a639631b0cf09a695516b69947a5d360e59465528b11364944da4ab19189f09f91a6ecab5133a68da48ca6c1d2e8d17223d7e0fb230fa9b4bd062a49521162484d7231725f81dd628f4bd061a0cb550ca194a522eab4d05fcdcda22cf75288d8679b9b6cb2511e1168f5a89316a8f369c63abd

set_option maxHeartbeats 0 in
private theorem block297 : ClosedState 218 (0x2000000000000008000000102000000002003000000000000000000, 0x800055fff514001100000000000000000000) :=
  check 6 7 8 0x1b41f69746cf4458c7438da650a0c556e22e6725d1a531661d5722e47125ca645c46a2cca5f08151886ccdeebf

set_option maxHeartbeats 0 in
private theorem block298 : ClosedState 218 (0x2000000000000008040000102000000002001000000000000000000, 0x800055fff514001102000000000000000000) :=
  check 7 7 11 0x8d11616b114ac9c7b8fb136b1a38bd053459a4214fab1a682cce25f9a683490b55993e16b112c6bd17b6d4d8a7dae4e07117d6abd6983fd16b32821c516bd4e8418fabd07b41d7ad30fa222f74fa6d633916e34d2145849d6ab34362329

set_option maxHeartbeats 0 in
private theorem block299 : ClosedState 218 (0x2000000000000008000000102000000002001000000000000000000, 0x40800055fff514001102000000000000000000) :=
  check 8 8 15 0xb1234a0c3427c8f2fc9b8d8fb90c14a7a660d391a4e409f67b27c7f8e240a34d619c9bc6d0d14d46c5434e4624c15624f54110738c144568208b38c551a48d2182d24d23dc48cfa5bcf4358929f5ee8d1478289ec8490d6da7070f7398d60d73d47a6e7222b4112a5364a11b9294e82236532430782b4c338672f8bf1f61ff5f8a94cd62824ce9b153aa3572bd2660c7a3c8c1c57b33b086b11aa0ccdfe4cd1322a282675ed3c3e972752922835b53e729b0f222cd22cc8b46adc9e90d047a7cbd9bcf482a6eb250662d38d8bd27d470a68389f3e9ac5e907598459a4a0d24e3151a658cd634c69ac57325939071164cca8ae48a917395ea34999374f9332674fa8a6c9ea4a494478d73386b4def11

set_option maxHeartbeats 0 in
private theorem block300 : ClosedState 218 (0x2000000000000008000000102000000002000000000000000000000, 0x800055fff514001101000000000000000000) :=
  check 8 11 12 0x11d0be43c342f49ba0b25b29552ab098ec845e9370d68ad06233324223c8ea5440a4d5e2833316a1dceb1b45e222d28f14188ccc4989592a67215eb4c3dd165561229b15474b3bd91717cd616620ceb115a8aa86d92a2a1b4a3a471bb8af44966e4dd158bc46668d1239692648c3ea048ba3c4cec2935788eacd2e25c51a4c2053a14d2651c63a4d06af083ce4ce1de2e8f938fb1724b613331094b8673e889abe4e1313324d5e0da2fae4e60e61cd5e5f40c5cb3468b49b451c6b0ef334691549c5c24cda2357a16b391174993b214092124e99a43492b65a95b90ce4429e53e7d6983a9099993386a5c1dcf21b511137889ece69f02db3938ad5338d92920a2d505a4c6e4244479484496421dce26d869212724f939368aac2666416431b4a4446661dcdb0dcfabd36b1

set_option maxHeartbeats 0 in
private theorem block301 : ClosedState 218 (0x2000000000000008000200102000000080000000000000000000000, 0x800055fff514002000000000000000000000) :=
  check 8 8 11 0x9f2be6633c6748a6c22e734d82fc448535a8c13e8b4883ba2c22d22bd46c144d89b22c8d4485f22c87a0844a426b0a32eeaf9986bb9a6e4614a9b1125f23a33e9e40c67a2d12266a54dd249e94fb29251537799d442834951c9e6eb5048d050e11abd16a5716a914d8468ae892422ba0460a7ce60d6852062534159915426920814f8a9469ae66611378190354ad546bf0ae0c657b987d242486aaa098c2d486731221213b95cfa15287318aeb625488aa41528d888a912a850fa77a4a8c889115aa3cd6d3

set_option maxHeartbeats 0 in
private theorem block302 : ClosedState 218 (0x2000000000000008000000102000000080000000000000000000000, 0xa00055fff514002000000000000000000000) :=
  check 8 8 13 0x2d420a9f5f8b15a92d126bf8aa8c2f45062aa92227d9991d2f416b295f88ead51ea983b4c9392792854895113038692194a0d6a2d45c9295aa8d7e252b525327698526523fd2199a0c5f8bf5c8bf998b91237fa34fa22b0d5aa8cd73b2429b8bdc4c4edff4f1721fd6727485061ac998ae7fa247f81febd54c748d3882252996cee428311d4491d938a542cdd6a13799cb44549d44a3c8a8bd2987745d467f13760917455129f28e484fe4862e25a9d20e677b09f13eff609291a48ad049892149e0a9f44ceda68b090c14bfb092194844cdc88afe2e16b0d2522d61b3b12199a1a253219dabe464952912991dfe069b

set_option maxHeartbeats 0 in
private theorem block303 : ClosedState 218 (0x2000000000000008000000122000000000400000000000000000000, 0x800055fff514082000000000000000000000) :=
  check 7 8 10 0x22cb0891d661a9b0af448d28b834a2d8f430ff9d851a3caf9197a4cd2531c5865a9cbfe22a925a2253a1ed8e33c58d243f8bd4e8b19ba25361161166597832c34c714641bfd636554c842c425d6281a485788b5ed94baa1b1154c6c4e854a3d262473745c8d91b0ab1547aa54600fcd74758a8c414fe1dc2d62a89a39ed8f27

set_option maxHeartbeats 0 in
private theorem block304 : ClosedState 218 (0x2000000000000008000000102000000040400000000000000000000, 0x800075fff514082000000000000000000000) :=
  check 8 8 11 0x11b11627c8d35a4431cba20c9b38ac446e4e4889f234d620c9b18e49eb2af58ce441491c954223446d2c40e4aad9ec3f903479629ba18831ec81a443f87f599063da864f2907f4f9034d83d8e30348845bdc8191743222598b39b88b8d87f63c9c3fa729b509e422eb225a7b5e87b0ce9b0f68f1233db1c3f88d46c939ed5e2d31d81a04e248c832cc8b1ec4da5e3da844ecf6bd9c845a3c459373db1d0a8927697841c96e20fe9b11641c963a11641a4f25474869294367653d0d47637230b122d224eca1a2c4dd8c47516adcdcca3fc4d8fd1d38cb6225241c6931d4dc5d6931b13649486d254626c92a351d47ca606a9

set_option maxHeartbeats 0 in
private theorem block305 : ClosedState 218 (0x2000000000000008000000102000000000400000000000000000000, 0x800075fff5140c2000000000000000000000) :=
  check 8 8 12 0xff13e52e4ec724f3709f20d5e24f3726e835ec144a89d142c72988ea84af4590731d3718e8dc8c4da4e919279d8938af9da7d17059c91b1432309b59a07439490329f3b1471b032a362246e522bd2111b1b29afd532504dafd529484faa497a6c4d95e2a496ca57e8d1294da84c21fe8309b6085d1ac4fa748f54a5c26c8db05433745ccc27c59a351646d360fe9b252252a38d8a34da36462f49b8a354c8494c0c90d6c51827cd6a354c6c18d2f51a6d7f17

set_option maxHeartbeats 0 in
private theorem block306 : ClosedState 218 (0x2000000000000008000000122000080000000000000000000000000, 0x800055fff514082400000000000000000000) :=
  check 7 9 11 0xaf2368a88da8417f4d8aae5221131b4256a8d13792a2a2c52f8d8318e644c6d229b15e4147f11b3b832c6d5e1dcfeb14dc345a85aa36e21947f22a8ddc562093bdc548dac622a9097a3689236a14d92f5485095e7f2361ed1b57a6e0a2a454abc5ec414e6af91a6e0ee73123aaa0b7b8da6d6321

set_option maxHeartbeats 0 in
private theorem block307 : ClosedState 218 (0x2000000000000008000000102000080040000000000000000000000, 0x800075fff514082400000000000000000000) :=
  check 8 8 11 0x4a64e8301d63b0d1632954a4ea324e23a43c0c9bc455219c33a1d671b11b4b6525e89b90a2c51d81a36be25ca91468511523aa7a6f1b54c46a213e970feb313d8da2aa3939ac888b37f890ca4891127124a90d6e864a42257a496bf473fd1a12ebd11daccdc59ca48ea4b3b2965192e25e6f1b939ec4bc152bdb0a532720b1b4b92f129819fc4f8ea173112f6c294c9c2b8a68d4188ed648ebfc4684fc464f6b2224751193c6e6e8b

set_option maxHeartbeats 0 in
private theorem block308 : ClosedState 218 (0x2000000000000008000000102000080000000000000000000000000, 0x800075fff5140c2400000000000000000000) :=
  check 8 9 12 0x28c9b0b12bd471b24626e5a3fe2a1469b4de36a11720aca464e7b0af8da6d7b0511d8d89bc7497968b0c9c23b279bc6e0a3fc8e8538dcdc509614194949e6e46e1b05a7a2c8d8ff0a38dd3c195370d919233fe5a434ff2c217a9b8d87fcb51b233a87fcb44d89b8dc8c9b927ac92d7f8284bf51c6c9b91c76aa05895e8d285471b21a234bd12e2a546a18da6c508ff47546436af2d23646c23637571427f5eafe2b09246519294d8bd2cd225ad722e457c6c27d2251929a795f9d9294d89b22aa38dc8d1a4a52729f1b4b44d84da8e37232362f446e3b27a79234444d9175f49e7b3750850ca440d735f0a38d903245735111a4a6768d88898546444328febd4daa57f25

set_option maxHeartbeats 0 in
private theorem block309 : ClosedState 218 (0x20000000000000080000001020000000000a0000000000000000000, 0x800055fff594082400000000000000000000) :=
  check 7 7 10 0x54afc8b0895e90ed32461dd6f4388bb9917b590534eb70d0ae8b845c5ed7370776987340905888bf2e6d3273372825664622ee60b1a4ce66f8315e089a0ce5a75b2b891304122bd5fdb44456a8b359230ee2c456d32825042be9b4f91db6671b

set_option maxHeartbeats 0 in
private theorem block310 : ClosedState 218 (0x2000000000000008000000102000000000080200000000000000000, 0x800055fff594082420000000000000000000) :=
  check 8 8 11 0x8bc4c2ec74852828891d4464e444830fe41af67b25049c9d7a106bd7f81ee4abd9b824d432713b99aa52f2d0a92e89bae451aa62213788a3c41d525d172175524d09bc4552bd3590726e911fea1142833fad45c9ee2f490946b9498bd4de2246c31eb25d24c49c84c6274b9468bd17a3fd82a1086c458283282893fc147f8a148853548999337fc547fc5d1223ab5cdc498ff2992782a248aa3a4deb24de2283608a9081509fd6ad3

set_option maxHeartbeats 0 in
private theorem block311 : ClosedState 218 (0x2000000000000008000000102000000000080002000000000000000, 0x800055fff594082420200000000000000000) :=
  check 7 8 11 0x88ae457911519f426e931ae0a46e12970538888f589eeb52de478978d98c4892746cee142af23647af5120894891b9cac49192749af69e1461273b90923579235ece64a14c28637370833c9d413d50ac6b2889397fd6c4081ba0cf2f75ab4c26ea19c8ad9fea18487f96488a548eab61e5097fa856a7f

set_option maxHeartbeats 0 in
private theorem block312 : ClosedState 218 (0x2000000000000008000000102000000000080000000000000000000, 0x800055fff594082420202000000000000000) :=
  check 8 8 12 0xc111e24703519131fd6fafa3428e121fca30a384a5e460a381a04a7c8d7e10251c0d6aa9125828c391ebd0a9969252d4a359d0416b235e9214952705b085aa4b1d9bc9c4454623c88a8c9984baccba47d7d1a4444089b98622bf0a388ad5535b20a5a87d0b988ad42cc9d4bd7d1a11e4854723146bf146b554896ad4bf96b2524b6f93cecad86b4b8bf30448e064dd0516b39889ad4623488afc45622b55489705ac0cd60819ad6b3716a97b7a8e4e1f4174fa732222c69e506b7330a3306de1dc2c69e63998609dc41642631fe73ad8eda71b

set_option maxHeartbeats 0 in
private theorem block313 : ClosedState 218 (0x2000000000000008000000102000000010020800000000000000000, 0x800055fff594082480000000000000000000) :=
  check 7 8 10 0x10523a2bc15f158ba85021cc3f92d7b2315e284fe1268d9cd7a46c328af3cc5552fb11b244e63f8790e69b8731fe46b58682453bb6c8e067b2228aa6e8d93d454897d891cdd1b84857c2488a3ab51111f90244438bec38c6cc715549332ab7b15f150ea18d128891b9c952b507515e6515e7125b5bb6c261a97

set_option maxHeartbeats 0 in
private theorem block314 : ClosedState 218 (0x2000000000000008000000102000000010020000000000000000000, 0x800055fff594082480800000000000000000) :=
  check 8 8 11 0x1330fba38fb99a8c4cdf71b15290a467d834d7b392a64a22ed30fb40a86de22eadaf50322e45ed62a5f75f2064cc8740e222a5f7439b92d48d051ee45eb743206d3949032062127b9e93912ea988af43ea0a1947b2a5f6930369f5a68291145df677869fc8195221254ce4154f681b785aa4b0324aa9948b548c5196b3b0579dd3c5aa2f5b0f6999264441fc7b25a06de2421b4ca812bbee1a3ec828814cdf65fc5a953471522a54f31cce476d28e9985aa24469b4771464e56a496427b2bb4e36af

set_option maxHeartbeats 0 in
private theorem block315 : ClosedState 218 (0x2000000000000008000000122000000010000000000000000000000, 0x800055fff5940824a0000000000000000000) :=
  check 8 8 11 0x5be671526f112664552149bfc46c8acce8225a90bfe762231bacc34908898aaa47f82e98cfe1fc3893aa928f2753d1e1c451e4f2d03bd1c7f93a5cf6c71113e893266ff5ae922231bac917484868891d6427f4094922e494829549d173b59c68e0a1a498d1ec793818d2e6524a106759693b48463329dc478ca9326e49846eaa713b8830878aa4d134110620d821f4da4b5253bc4552a324213a578d88149d46161445529711247a0454a1a3f063c143f259fd0634d5f051d65a62064e5718e7f3d92122a90a2447aa499921409250fe23ca66554c3526af

set_option maxHeartbeats 0 in
private theorem block316 : ClosedState 218 (0x2000000000000008000000102000000010000000000000000000000, 0x800075fff5940824a0000000000000000000) :=
  check 8 8 12 0x2463fa0c932cc4cc4e9fc9190741a3d467d103939a640c22606a951ad47fa42918a35a8b507f46acebe1fc9b8fa5aa8c24c949f60a25d6ac79387f292499dcb525da651c47ad45a91759d7c5ab4eb617a4bc8cb524b5f0a3929034a56b279d9ac0feb30feaf91831d732749824d7aaf9d896d0c598b3938a32f435acd1b4b08d5e89ba856653848af15ea108f3892126ea350c9c15e8151a341ddfe40c91c352157b4cfa21a9724281a8c24e83a3d2ec75a9ec3b9118692e4cd4f13a9994d7312e5051186d6d5e28caf11297206b50ee4b89757b4d5225c2d55e818af16a97639ec2a62627a8aad45f35a8c469424bace4f1b

set_option maxHeartbeats 0 in
private theorem block317 : ClosedState 218 (0x2000000000000008000000102000000001000000000000000000000, 0x800055fff594092480000000000000000000) :=
  check 7 9 12 0x6323a31ad4fb09650488cb43492131c55f69711eaf1255797e17e7f47847822a3cc6972b631e4a103375a8318892bad4e2444cebf35848e8260a229711a0e361a0a22af7da0c928d335897a1aaf7da4c4ce2a2e91e23c49bed5e8b21a24b478d8b50fe5addc5a9849191b31a5e823047da4c24681b0a374d0ca5a9f613a5d0fb31c8d2f419782053b1b0e2609114bc34889021a71749cde3a9b

set_option maxHeartbeats 0 in
private theorem block318 : ClosedState 218 (0x2000000000000008000000102000000000020000000000000000000, 0x800055fff594093480000000000000000000) :=
  check 8 8 11 0x4b44687bc549bc6cf60af1b59a447ba36a111a5a91722f370af1b5085083fa860b2509146c5c3d8fe50ad4b3390634b8fb46d5e2b3331f63da3b251332d31d92cdc4764b1b50c244089522a8d258fb3d87f20b2107b4ac543ec84a36662fc8d9788accc7d83f92ce2b591a3ec248c99c5c3ded623e871d9b87da4c91902415271d2127d9ec1d5475f9216995c476124bacc8e92f1ee8e2f71d06b4793b3f9ee46b586839a5c3382e99c409ccae15c48cceb53dafc12d1a51cf608d919f673998204c24ce82bf2664ce82d33ecaeaf1f65549d999154154254482bec1ee2a15d1a0c66722c96715aa3e3689

set_option maxHeartbeats 0 in
private theorem block319 : ClosedState 218 (0x2000000000000008000000102000000000000000000000000000000, 0x800055fff5940934a0000000000000000000) :=
  check 8 9 13 0x6b1fc8d03f964f69108b828830ba8aa4c24e66455217da5da622b330961233749afd1a9d089a09410f78eccd1608f44c55f622c2b909ae863a19fc224ba1fc4498d1e1c43fa3cfb41927276384b18c9ba4c52e6e8d9ed7ea113a274f62d52e12c3dae5161725f17260a5c4e8b524d16274f67fa892f4dc8bdac2e51a4b0449fe6e7ba19232e4b5cdc4b9dc82889a087bb78b595e6e7f93acc25e36127334786d24b213d91b1b424df6276de276373346827506c70d392916495f721938fb11622d025705a9c5020fe69a04ae13afb4cc3687338b4c7f348b5106fb46d1a4b082a05f67b10522afb1338aa268d242d3b08fb1ee1a9344893c6d82af

set_option maxHeartbeats 0 in
private theorem block320 : ClosedState 218 (0x200000000000000802000100a000100000000000000000000000000, 0x800155fff400000000000000000000000000) :=
  check 7 8 11 0x18a2d64a96d1d2f11e4f98a2d45a8b5b0d9536594c596c8c9b89d136b50c7ae95dbed964616b4b86892ab30d08d3dc8e5ab116a628c59e87131cb0c8e5ac913127ab57f8b547892bfe864de4e484bbb0743a486493eb527a48d36ff247371234fb1d8b0516a9ea0a296a909d599332d536b192866c942c57e2c687054985892b052a2575515895d52c5993723b2c954329

set_option maxHeartbeats 0 in
private theorem block321 : ClosedState 218 (0x200000000000020800000100a000100000000000000000000000000, 0x20800155fff400000000000000000000000000) :=
  check 7 8 10 0x4d44d48d62a849184fafc62c8e4abd09bc957a4a53512992c149aafcfecd22693a46c1092cd62618ac993859c964648d822fc4d5929d17e91a3cff3d88f24b05226c945dec23496a52b11372357a4a494cb496c35627b5f87fa842c52f2d21a6b26a17b359292d9e9ec83896cd6262f44bcde4e8b4f85666b130a94d59e4d53f2524a40c3d8cf2de6d1a2047b4fcdd66b5

set_option maxHeartbeats 0 in
private theorem block322 : ClosedState 218 (0x200000000000000800000100a000100000000000000000000000000, 0x200020800155fff400000000000000000000000000) :=
  check 8 10 10 0xc919e4fad65a8304fdbc64a0d0d31e5b130bd436662f45a952ff91a6c63a8626b2d868838a341ebe8d2386193f074b9350c3a18a32226d30d67259b85a93d16aa988c9419f119282c5524dd9f2596ccd376b2262236f9aa1a10a3fcafd250725829055653526a0b518b694fb341cd5216a2d57b5f99a6e23259b8a327c25d114fcd44453ecd28e82a232524a2d451a344ea1a9718ebf838a161466c36267b24a17a5656225cbd47c453599a6e5b5b

set_option maxHeartbeats 0 in
private theorem block323 : ClosedState 218 (0x2000000000000008050001002000100000000000000000000000000, 0x80015dfff400000000000000000000000000) :=
  check 7 8 9 0x3344b99a22cbf55dac6289766850ad4cd3d858b3438a5c3159abf55d6c40d62324b1ad83269655d6c66ab2336b76d6288b2366b0d26a28c9318eb1628a318a2c64eb5c987f2548d31c63b143d82869b4b9ed62b550846ad447aad16fb

set_option maxHeartbeats 0 in
private theorem block324 : ClosedState 218 (0x2000000000000008010001202000100000000000000000000000000, 0x4080015dfff400000000000000000000000000) :=
  check 7 9 10 0xb5588b55c8a8d9e4b2b2b22fc3057e8d628b70b5c4b167a13366d464b370da66a4a54636474cf0931271d5bb144685b9b49b9fd62cd09ed5d6233d598e8c933c23516b762ad6570520a868c54355250cc511a0832864a7f58b36d226f050cd2ee49cde4b5116e122bf32467a0e4a0f67f9bb15464ac03da3ecf25679254ad6ec51925b85f967253fd0d6b4b

set_option maxHeartbeats 0 in
private theorem block325 : ClosedState 218 (0x2000000000000008010001002000100000000000000000000000000, 0x4080035dfff400000000000000000000000000) :=
  check 8 7 13 0x1254acc93ec928ab9584ad1ab7608c14c422c7f598a397c959b0505fa3466ac43357f1d6284b98e15a58db51d66cae0b570831465a9829562841a34931826689c99a8dc4986c59a8aecde3a574639fc15a7f3683287f56b3d8261062cde56cd82882b0431e0b1d20e4e53d16a48583057da0c4e4c19a99a8e961162b5126c182a546296a1572b668b516a51cbe9652cc791c96ca0cd5f8814b8cd628c125d2b2b48c054b16db1d05bb06ba18ec125ccdb6c165737aba843159a7d84dc51acb395abee7a4ac66d0d270b1939357da0c2ad6a63a4e16593cc59ac582830eab62b345888b668bf95cdc95c8e4b11

set_option maxHeartbeats 0 in
private theorem block326 : ClosedState 218 (0x2000000000000008200001002000104000000000000000000000000, 0x1080015dfff400000000000000000000000000) :=
  check 8 8 14 0x4b421a9bac59230d7f2b26a8e91d5092b05bbeaac9ebfc8e8695667a28c519a55b37888892231b0b7888ba8d88ede116cf1624bd932d26a4dd5996a3b115484d9f73d1119e92d25a146699ec455b3712d67c34a48565f73d88c6d0a23ab70449cc23a6e8b5bcae06b51254d49aa5b114742c4acaad276f398accb42555644c7486a3a4be5ab154b1cac9599b859d3f2b13f1b9e8c0c366a09f0a99ba852a27cb724d7f2b8eb0448e4a49492c1d5649421e5b071b412b96aaecab724a28e43cb60e4dd3d369374f495cb56e8d156608734f66e91a7e2228cab24a9d12daaab3378e8830e2ab11b10f119e91196bec868ab46e4b2324a15f9ec44da44cdd62cd

set_option maxHeartbeats 0 in
private theorem block327 : ClosedState 218 (0x2000000000000008200001002000180000000000000000000000000, 0x1080015dfff404000000000000000000000000) :=
  check 6 8 9 0x8e95b2b0fb5eaaa237234b66ac12220ea43cd52e4dc9bd6d4624a8312f2b1358689795cb4564a910e979591155e37372224351b9a8874bbed16b5

set_option maxHeartbeats 0 in
private theorem block328 : ClosedState 218 (0x2000000000000008200001002000100000000000000000000000000, 0x1080015dfff484000000000000000000000000) :=
  check 8 9 12 0x8189289347aa6cb0d08d4b8a323606b5246435922470dab87db350d21ac996cd4ab84baae6e48caad5d4281a5b1d23a9788925c22e0e2e52e854689f24b373f89f136449fc4d91a11d4d91b2536dbc48e5a1d47f2369a9708d4dc0d6a16a9b21a13eb509bb7a565a26e476521a91cd582bd1259592d0a136c941535592854c965b0d6394d44486c8c95a46435f68511d50921525f6286464353721a5366e8596d54536221fd4229aab9691b40e47256688d8a325e22fb2231d0b616d2e3eede2dafb222ab63888a5e6f2d23a2a226d519baf503a6c34558b39cd034d88da8c7f943222a94aaac1ccfe46c8d9ccb64b6069b3692b034cb552ab83c956ab1

set_option maxHeartbeats 0 in
private theorem block329 : ClosedState 218 (0x2000000000000008000001002000180040000000000000000000000, 0x21080015dfff400000000000000000000000000) :=
  check 8 8 13 0x21c88a962357e12540d24889ff1d2d8bd11a4fa1b25359fc8993725c5084f9cd7a9b862a760725a5838a5f357da0c2c4fe495355e858a7e7217e7f1629f4281fe3a4458a9f39a0619495a3c9088586a3abf2268e895c351d3a87d21a85a8a3421b2fad9068ecd52e7b040d1b4b2069d9284d67b1326aa89ee6e046b253597cb425ec94d65a7b8693540c56c62cf62212f05a4c4ca687ba4c9636a308d82abe9b8236cabd03da3eca23b89b7c0c93d3d37a59378d91d4152f054d853f5f105479727f85b9ff1da889f1ff1d9ed2c5095f475114faa33724e11b3796850bfc9ec463a979584baf45657b3728e9acb61a46c8126e8dcd41378db167b111058d9529aa5df68b

set_option maxHeartbeats 0 in
private theorem block330 : ClosedState 218 (0x2000000000000008000001002000180000000000000000000000000, 0x21080015dfff400040000000000000000000000) :=
  check 7 7 10 0xada8c7531146508a35f851b255b251925f8bf48eae12591a8f1b51c3413e3ed3750c6e7a16f0d5e93d5945083fc6d7e2468d86b163a46c8dafc9b81ed46a18d91b484509fd7b131135e891d5ca3b39170d9a88ea2c1d51aad121958b948662ff18a142316b35b1733d9589f25c5687b1b542a389c6c4d65a4d6428e91d315358d94625c811cc28636912be2e516566375703da8636a39ecde0ac1

set_option maxHeartbeats 0 in
private theorem block331 : ClosedState 218 (0x2000000000000088000001002000104000000000000000000000000, 0x21080015dfff480000000000000000000000000) :=
  check 8 9 12 0x1394b4111469c4da4589ea371124e8dc15464b44ad568dc156e1069b21a1c491d5e367325a11a6d222829c636a321a7f58b34889038687b8d88dc94869118da067b4d886891a3c7d9fe369b14b9ea4a86a8d62444a10a358c345f88b89c6d6e22c9ac348d92546d461128b27a48e4b613fcd31155ad441636c10e621c3b9ee0a1ed2d8893510e3dc15fe4ac93cc50d23628c3baac39a4c889267b8291b91c941f73944923111bdcacf63ec39cad4225e6d4acada567b92cb562c7

set_option maxHeartbeats 0 in
private theorem block332 : ClosedState 218 (0x2000000000020008000001002000104000000000000000000000000, 0x8021080015dfff480000000000000000000000000) :=
  check 8 9 12 0x11315311098a362e24e26cd0c997a2e0469c556cd4951788d8466aae2acbeb2466cd65b0d159223318bcdc1c5562feae564abcd44d5f69bc454626b571fe4744dbfd62a100db3758d667a4de3a5a66b115a9375247d89edad359bc45831b0fb508cd9688d2573712b46cb63a1cc24e5a7b829371fea12272d12d3dc149292d4e92d9bc75564949ba4aa1092a0d42ff1179b88ece5259684695f1fcda4ace72582a4d62c7

set_option maxHeartbeats 0 in
private theorem block333 : ClosedState 218 (0x200000000000000c000001002000104000000000000000000000000, 0x2008021080015dfff480000000000000000000000000) :=
  check 8 7 12 0x24c7f9f65f9fc468ab46e220fb9bac526a323a1f73958a244deb22be8d14623d56a10b18dbee226d0ab46d2fac89387f81942b72ae0a46c3fa36a308b958b18dadc5185734aae2246c5687f5190555cb48d88b5591b51c459213722e57111119bc747f91d9c8fb4acff2aaacc6e22b108d16e7388aad1211e5d206ff11b51b242e92a4ea7c958648bf2ae232b9b903868519fcbf10a9aa7e378322647535227114f9490b0cdeb29ac463681dbcf6b5236284336ae86a4e3a26f1b21b659a92b2d60735a9eedf1b88850a7c7f12b4a8519fe6f1b4356ec1

set_option maxHeartbeats 0 in
private theorem block334 : ClosedState 218 (0x2000000000000008000001002000104000000000000000000000000, 0x2008421080015dfff480000000000000000000000000) :=
  check 7 8 11 0x86ac491c7481a4a49c358b149c960a0a191ac45ba3440e461c56e6b20a4dc7d95d1226eb13da4d464344dd627b3fc22e0ab73fb348691b9a91d11b8eadc28e4a4963ab150ad47f96b2ac95c8cff5092b26b371563dc1526c7

set_option maxHeartbeats 0 in
private theorem block335 : ClosedState 218 (0x2000000000000088000001002000100000000000000000000000000, 0x21080015dfff484000000000000000000000000) :=
  check 7 8 11 0x1232464365a25c7f48cea49d4948c86cb6aa4348dc8e4a24eab24292bfc90921b7c6e0acd09b50a4a08f9390796a5d565554b081d367a4f56da4c1455523a4c96361373d495fe12e3f9254daf5032061c65aaad661ab5049c88cad0d5ab365a48c98d4495a63278296b46d270bf8d886afe575505fa4c499ee575f24e95cb48dc8e4ac7

set_option maxHeartbeats 0 in
private theorem block336 : ClosedState 218 (0x2000000000000008000001002000100000000000000000000000000, 0x8021080015dfff484000000000000000000000000) :=
  check 8 8 13 0x10d3ec4852e3f9d4aca9a3ad545ad1ba6a22485115589bc465b251fe2757e1fc0babf398cd338ff1b4d91b5591b15b9b8b78693c535117d92d1375786957446367f5182e8bf2b9cc39c0c7da1a8da8c558734d8738187d1ac8151a3427c2fce69b8d903444a1519fcf62848d2dc9b9110fb2b9345ba56369b2ac888889fe264b48109eb786a8d1247455c44868e66b49c8e90a15689d7e224b51135a3449d1da687b0f64f9ce221b52a0d24aa04a3898690d29f419fd2eb5

set_option maxHeartbeats 0 in
private theorem block337 : ClosedState 218 (0x200000000000000800000100a000040000020000000000000000000, 0x800155fff500000000000000000000000000) :=
  check 8 7 13 0x20c81c8c4fafcb18b181cdc95aac315622f5562f57e6720e1c656156959492b9ba1a730b350a064bd29929290e2ab95894aa32b9b85edec4de0626e9f0a8cdd3e8d398bd23a92c0ed2bdcae466d04cafc97838a10b382a3a2656117b47a0afc9795894a82496a32b9b8bd0bdb98b14deae13f5739af72b919fc509255e9255888887b8289991c948e88715250a7c2c53e5e9ee4b374791128454ac65258d5613271206b186ad42f42ad3f11b084bac5358690d9493109d5f982254ab2c52f0da085593abd4a64648d1d21ab52229190d8eb1415650af62225aa90bd88a859e91c966f33

set_option maxHeartbeats 0 in
private theorem block338 : ClosedState 218 (0x200000000000000820000100a000040002000000000000000000000, 0x800155fff500000020000000000000000000) :=
  check 6 8 10 0x13d0bd9bc941b64a9ed7c1c61a48d7223b0d25b2b2468ee152a2e43897b0d5a8b8d44a3a9b2d13b2392aa412a991c61a92cd40e3114d60e1531148cdac5

set_option maxHeartbeats 0 in
private theorem block339 : ClosedState 218 (0x200000000000000800000100a000040002000000000000000000000, 0x200800155fff500000020000000000000000000) :=
  check 8 9 12 0x4f498cd40f6852624dd42959cd3ec51324a85caf51e1453e2cc7f899286cb3538895058c957ab905fcdce6a1468b11379aa858a49c92a564acb2c9d934b13e2649f929611c6570518a2a22f6c32595c8ef64149a92b62cdc11da8905629ce5723ab9b43d9379887b1dc3ba858a15c959cc418f6994690718a670339a52a0a267469cc959dd5224a21a950e62c65b255487117b3dcb41b4e6a162cadfe2271108720e22b10a24ad1345906a114220c43a8622a904198457508574ca353ec713218a8b32431516a918a46bfce22a44fa0d62246a910c23d52c5096aa64ab1095b0a262c4b0862d865a91aa64a6988888a64b1075598b1869c44fa350a0674791ab124b0d2557ab5

set_option maxHeartbeats 0 in
private theorem block340 : ClosedState 218 (0x200000000000000800000100a000040000000200000000000000000, 0x800155fff500002020000000000000000000) :=
  check 7 8 10 0x31c5998ec921a88ad43fd4215c0f6a13fcdd9215a112bd0eead4c8b319257509fd8e470cf598cf2069f5a8c90a164a3c3f99eb313aaba7ef6830bd9a89516656cd5922b60a4de6613f1d20f7311e27e262a61b4b282b591d23b274790d7fcad6a97

set_option maxHeartbeats 0 in
private theorem block341 : ClosedState 218 (0x200000000000000800000100a000040000000002000000000000000, 0x800155fff500002020200000000000000000) :=
  check 8 8 13 0xb111abd1fea1acc2a2ff50a7c284e2193614a541a889fa1afc3889f60cfe5aa5c496da40ece48c9ed46af37162434e23052550850a7cb381812aa12cd1b1d15a59c16925e90d254898b392a844f8952cd434913e0dd3759c0c5364a0bf92e0e6e5852586af4fe1fe9f21abf19c09359afe1a19250afd1e4adfe7fbd84b61a204a15eafc09bb3d027f50acc4084d66ea12c58a20429bfcfe9f5ad2c3f9352d61a2f4a8cdd7e2d4ff17e2c47f9119ba84da26ea12156ac51fe568b54a9fd3e1070d1064b6276f3fc4d64a95cdd6612c56b24b111e5f9dc9b8bf4faf58f5b

set_option maxHeartbeats 0 in
private theorem block342 : ClosedState 218 (0x200000000000000800000100a000040000000000000000000000000, 0x800155fff500002020202000000000000000) :=
  check 7 8 12 0x2751abf12a870815aa5c9ba8631d1a31c979674b20b376493315a7f4b8ad50d7e9326e4b9152fea2938595414c4e256b24869419b88d13e7f81d444b96b9bc9d661374faa42fc9f998c54945f8bf3884bccd1f2d549a48528221b414dea244e6ab3ad8971069f09f9391ab304faf44ab25667f043a04fe21d2e4f8a912eb31528141ad6966b

set_option maxHeartbeats 0 in
private theorem block343 : ClosedState 218 (0x20000000000000080000010220000c0000000000000000000000000, 0x80015dfff500000000000000000000000000) :=
  check 8 8 10 0x2929baca6aaf07f25aa8a5d623252531535579dc11b3da5d42172af08344ad457907334684483dcdc8350a5c4189aa0e1a2369ac364aaf4daf43161a07357c34e24466e1fd11081579112bcfe65928c515e9a9c41933339c965e25e9a89aa4a7357c844b91a7f13525b2597955455354b92b25c8d3fccd26a90dab98979b51e20cee4855210d5aaa4455724348d5ad442867a27b375e973354b8874842668d5ea84234ee192469dc6e435254d4699081d9dc8d3faa5264944965e1536588cac929154692f330ca5653624a9b64a6b0d1724d61a234c55a93525e9ab254d9981434997a6c92a6aa990c6d5e8b

set_option maxHeartbeats 0 in
private theorem block344 : ClosedState 218 (0x20000000000000080200010020000c0000000000000000000000000, 0x80017dfff500000000000000000000000000) :=
  check 8 8 15 0x52c27d5a13f052384749f3255b339b91d252234c1c76a3035f8c9192a91525fd944dd421c4a15fc74967f2bc93886cb5521431d9b8a8a43372434b35a5c2b427b373fa7c8e5f8949299cd2c22a6d5ca344dc46ecb13509215c93d46d3f274b9ec978933888d589379491bbd894afc33c6d6e16eaaafc4684fc8eae1ec9196bb4c94ff0329691abea2147b0a374b27b3793accb9a4648c23b833266e4757f333f8a8cdc5e8b121a7147a6f3323a9b937416db1b4ba6c5c92564859833aa44f9fd26a19084fc4446d431d22351050c96228dcccb6ca45488d998c52249491a8eaa49f5a82e6e11546b24b6cb45857223b55549050eb1d4d89ba6c272109b509273255e22ac95c9b41028fa49724b61a2151a2364766ea12222a68eb993ad52e8b

set_option maxHeartbeats 0 in
private theorem block345 : ClosedState 218 (0x20000000000000080000210020000c0000000000000000000000000, 0x2080017dfff500000000000000000000000000) :=
  check 7 8 12 0x27b3725a26b3d9ba8c2a51e24d729708d1fec24944957a8d16649415f61bdcf57b27a687f2bc4ba3c90dbe8e25c4bdbd379a9ec23d2e19c3261aa30d84d5930d12d90a5cd75b17e15ebd088cd52e9f5a89f9089d07b5f9dcaf598b52fc325353d9350bf8aa3552a12bc2fd3e9bc45471b

set_option maxHeartbeats 0 in
private theorem block346 : ClosedState 218 (0x20000000000000080000010020000c0000000000000000000000000, 0x2082017dfff500000000000000000000000000) :=
  check 8 9 15 0xbf1355785f906a3b9c8c64a2c324b1968b14de536b07b4b8629351829aa5d372d97d6c9a9495f8c54d49a8af4bdb4b92a25e8b2a6d2e162b0d656b499191d17e5acd45ba6abd9bc6c3162253e0a27ebe2cc939b9362fc18a54afe52a305bd36c22de52b516a18b2951c8c32505b2c9c9aa4e5b52991d3c96cde961422ce5a27d262cac952d5f2fad8c916651a84598b3518a3818bfd1e93552d6153295a8326cb350a959ad49a8a94d6daa3add2c2cc28d4361b2ae22f4648c939abcb5336c1a8eff2308b99cde37250b796849652a3a5894a6e4dd476b0bd9aa8e2a6534b938bf0b289b829ce422a490a530551d6c519154a6e74b978971524fafc4d57e4d6434b15b9acde3731

set_option maxHeartbeats 0 in
private theorem block347 : ClosedState 218 (0x2000000000000008000001002000044011000000000000000000000, 0x80015dfff580000000000000000000000000) :=
  check 7 7 10 0x2244a6221fc4fc0e9611f4f22636a3146526229b0e257892c4438893989944450e2bc9338cac14693389462a2263fce32d8389ba0c496228724cdaab0893c83f90ea3112495fe779689b293258895e0ca43a8c99abc7f8f24349ca226d329fd26fb

set_option maxHeartbeats 0 in
private theorem block348 : ClosedState 218 (0x2000000000000008000001002000044010000000000000000000000, 0x80015dfff580001000000000000000000000) :=
  check 8 9 13 0x7b51cb44952d5189b3f95efb1fe52c7182892a8ca4a622c72992c144da1a26c4d9f64b2312546d4615c499fd373736c0c08f3590d0fa6d4d90427a7b9593d40e1a137230d64dcde37495a83fa241756a3fcfe7b2475d0fe3fec61fe7b0574d9ce6e6d5083d90eb90da16a4ceae8528291cb61aa32bd569f262959051f691c955e091a66563fe4a714c49592549d569890e5aae82345587f7d9a4773d92d44a1c99cdc3e86b146fb448c69211b1108d11aa13890f231569b91127d0e44450dbd1a2ad2f157130ff389299bcad270511a3fcab20d42257235790515b6f88833cad3749c94da057a2457a0d46fb0a31dd0e3fc1ee5a774c86d49aae1ac7

set_option maxHeartbeats 0 in
private theorem block349 : ClosedState 218 (0x2000000000000008000001002000045000010000000000000000000, 0x80015dfff580010000000000000000000000) :=
  check 7 8 10 0x49a8f2b056d3f3739c6c50486ca6c64344e9f4869eca221b032b73721d064c53711335883459a51a236771f694bfd42a31521272d0ee5186845a8d1a2a4868bf54cdd0612b293fd427f1520933f8ee515186b3ed0613da492ab711681a8d1a1171726295a1c348870ba9f39cdd4333

set_option maxHeartbeats 0 in
private theorem block350 : ClosedState 218 (0x2000000000000008000001002000044000010100000000000000000, 0x80015dfff581010000000000000000000000) :=
  check 7 7 10 0x214419059bc0c418a34a87da0cee21a834285ac3426ea35fa4c4690d44d6b2d28d046383b9fe1a2070d948931368dc0e6a40e0b310fb63a3a2d60a1f645b1c23663039a81d68281ad61a1ed1b11ab717e5b9477fa06b54a9c45049ecd626a1

set_option maxHeartbeats 0 in
private theorem block351 : ClosedState 218 (0x2000000000000008000001002000044000010000000000000000000, 0x80015dfff581010000100000000000000000) :=
  check 8 7 12 0x10311b1b0a93fbec434fe0fb1b2371135afc7da0c3e91117ec7418c70d614e669f39aac5a899a7ce61ac43aa5460e65721a9f3fa6c5089b142ab9a88b25703a587fae711136a1129ad8a31fd36bf0ff5093a18ebf18e51e6a8d474e2ab968a118e31d1b117dc1c9b8478ff33c6c8b5a84dad4fe22c7f8ff5a9fc5a9114589693746e235b518ff1feb53fcd53e2d455a2c2fcb52827f9450a2b7414c65a1dd26a386850a8c1fe9f50ab45188dcd49bc453eb58183f9c44d4e21c692bf20c2561a958ff3885a9fc95d1e2269262263118d91e28dfe771255fa4d8e7b

set_option maxHeartbeats 0 in
private theorem block352 : ClosedState 218 (0x2000000000000008000001002000044080000000000000000000000, 0x80015dfff580010010000000000000000000) :=
  check 6 7 9 0xda22e6622b115051d8b87186aaca394705036a629ba4e060d69b9190541881a6c27c6d4ce072b042a7ce627c6b2627751c6d7ec1

set_option maxHeartbeats 0 in
private theorem block353 : ClosedState 218 (0x2000000000000008000001002000044002000000000000000000000, 0x80015dfff580090010000000000000000000) :=
  check 8 7 11 0x1610e31d2622bd3e10738abe2e8d15f0506d46828a6e4f62e8d4a90549495a4682a1d374fc44968ba45424c499d4e3518e94126a9293736a7c2d51e45c74a08af27e5a8e9d4a09075965a5051da48a320e8b4b64a6988aa42a41c55331a09419a87b26e9f929250f7378e9252829297454a469e84a8f6ff96d942b66e27d659ecd42a64a20ea33884f9ee6f1d348874c445913499b410ec7ada7e0a1cc49537889b439ccc4cce64448895cda9f2628890722d4622c41d165399c5c458e6106a312667033bfe4a4c62335288389cc3895c15d7e9336b1d1aa1

set_option maxHeartbeats 0 in
private theorem block354 : ClosedState 218 (0x2000000000000008000001002000044000000000000000000000000, 0x80015dfff580092010000000000000000000) :=
  check 8 9 12 0x12b2672312b4d495917253695b3dcde22b52224683d8e651a4c51c46b705137a08311fe8d9a47514426e4a137259b9b48dafe22a926e40c514e92b4cc4c66a236a3adc151a1064d8829b5338d9cc4dd1aad8adcdcf60d2890d68d8da8d7ec10fe1fd264583f9ec39916c14966e20d2324aadcdc13d49ab6ad3d91648c5bd17378d9a6222ef112e45c98e3fcc445c4c2d66e4dc8b46c1ed5b1334d448dd6e0a1fd1b13315c6d26a519b95e9b26e3f93736a2d1aa1

set_option maxHeartbeats 0 in
private theorem block355 : ClosedState 218 (0x200000000000000c000001002000040010000000000000000000000, 0x80015dfff584000000000000000000000000) :=
  check 8 7 12 0x1214c50d4192f89cb449c90c4d7afb21a265120fa5cacd9229a7faf5f6751729c8c9ab83faccafcdd42434fb5790d5665a0ff55a84a695996a7c9694747656b316f0d428c921a7dabc86ab32d3ad542be1a2b2a6a854b5995915b490869feb2bd9695914d99af5f71509b2bdf62434744428d4257622ff9688ea9a9f0febd033af5561367f09b3fa7d426d156544a6c9d42b39bc94a684d99d7a222bdc8840abca6c6e92564a8a929b0eab7868834dc4188dd348dd1d36bd103518bd9ca05121ec40ca41ed3e28dff5117a252a320d032711b5e92d12e3693e27ea33788a6d42b5

set_option maxHeartbeats 0 in
private theorem block356 : ClosedState 218 (0x2000000000000008204001002000040010000000000000000000000, 0x400080015dfff584000000000000000000000000) :=
  check 7 7 10 0x11b11b57a6c55a4646cab56844552ab9592d48cb8a532b093236af3893e5ea6ca31518e21a9b14753552ab968a3c3486d445bcb8a8e8ea97dc1c0ab958bd1267f4dd1eca31ca35244ddbe2226cc746e9a46c55ab4475290fb54c6d5e9b9183fa6c5dc4f98e2f55b3fd7ea23ee9b1140e6e6d

set_option maxHeartbeats 0 in
private theorem block357 : ClosedState 218 (0x2000000000000008200001002000040010000000000000000000000, 0x400480015dfff584000000000000000000000000) :=
  check 8 9 14 0x1311477d844d044492f2d4cc348e8c4becb786a1413697038a6c962a546891468e97aabd4425ca34dd261ab5060ca4bd95f7d95fadd061a2ac7fa5686cb426ecb230a9b68ffa1bee92594a144440ca94d8972b557412820ab51a4cbd86cb454abe2255fa089b24e8efb98c54959f64ad5e237314ad424de3a26f591fe5666f21121a1b1ca9968325822b42d5376da495b46eaf410fb4b68e1564babe462dd0a1f47f09f3240fb12a6d5271a0994856092dc4d94b29652575fabc761b55

set_option maxHeartbeats 0 in
private theorem block358 : ClosedState 218 (0x2000000000000008010001002000040010000000000000000000000, 0x420080015dfff584000000000000000000000000) :=
  check 6 7 9 0x4cc1425d325447d166892e62a15e54532895ac3449c81d2e2a20688a045b66e225066d82cc44d863acd564aca92a3039b8ad5a450ad6964ac5995a4dc0ca8ada1febaa10a94d8a918eb995abe4725

set_option maxHeartbeats 0 in
private theorem block359 : ClosedState 218 (0x2000000000000088000001002000040010000000000000000000000, 0x421080015dfff584000000000000000000000000) :=
  check 8 7 14 0x22b2b1272225ae372b7d92b46e462df1b13663becafaba1fd572d4c7b68ff49cae0a2d72b0c77ddbc3ee2aff96d242ce4e18e7d908fb0c7569f72704babe372b8a863cac9592b63ab65b551f60bdb8d6e5a5b493cb60a1ceab3125a2a696156c756936036a1d572b20ea37f8fb16a2be4eab246ad08f246af5ea6c3ed376f16a369660bd36bec57c8d36a98dc940e22653944e54b6d456a2477f04dabe474917b91d5eaa0ee49bec2ad321895ad567112e41b04ca0fb32b05123ed5122ac12640c7b6aaea32595aa48d8752e656b704babd820fec11261b4a3579c62a25c90abc578ee7f0af55a64ea484908daaf0fb9695ea392a6eca20c25d363ed0689206126bfd6e5a48c4b5375b282bdcaeca2b69b1f72b5a9212fe5ef125fe432daa9c45ecfb838ab56d26b30d

set_option maxHeartbeats 0 in
private theorem block360 : ClosedState 218 (0x2000000000000008000005002000040010000000000000000000000, 0x8421080015dfff584000000000000000000000000) :=
  check 7 7 13 0x146b512357bec4b9262ac4995f13478a34943fb05061569705a752d423c7f51c0c919024b8c747abc8b9f63ee9e95a4ce22bca313e1a546b51465e89d23d5eab3e8a348c51ad4578a349bed12a91920b597cb456d2fafd072a48df6041b2502af51a6c83a5628d365655a28c51abc95a4d7226c226364da8d6ab7

set_option maxHeartbeats 0 in
private theorem block361 : ClosedState 218 (0x2000000000000008000001002000040010000000000000000000000, 0x8421080415dfff584000000000000000000000000) :=
  check 8 8 13 0x56a9b510979588db1d5e535033925a4ac3258e3ed2b40abd721572724f130933893e1c4b959cac9383fc8d2789882ae48ed46568150d548395b7d9395650516643c46560fb63cb415ec755c9ede246fb7f8c72b72b44e361f71b227230839f765a6c9c46838a8622446372b5c859bfc55942c72464b52359c4c82a372b56d24a097a505054995f888a30a140d46b9152969424be722cb2757e22c7be87dc4444af4506b6a18dcc4bd8af5a87dc4d8e57d2d888a8d7d4b978ad4bc2a6921535fa8c45fe52c5ebec4d97ac1c8e3725

set_option maxHeartbeats 0 in
private theorem block362 : ClosedState 218 (0x2000000000000008000041022000040000002000000000000000000, 0x80015dfff584010000000000000000000000) :=
  check 6 7 7 0x22c869fc64854b261aa321a23c86abd5224b6f0c1496cb0d649351494d8b954d045788147a357b33

set_option maxHeartbeats 0 in
private theorem block363 : ClosedState 218 (0x2000000000000008000041002000040000002000000000000000000, 0x80017dfff584010000000000000000000000) :=
  check 8 8 12 0xff31c41aae998b9a2d8ebd2221ed0689844c35135ea5c4d831d726b26d1a26c38aae3fcad6e0f73152c1fd1e1fd363da857abf296146b993863a0c50d16b918e5caf65e2b431d3ea11495e87149d8eb99584788b63845b1d3ea112b4d58e26a9f51ae6270511627355958a12e3559282352f38aab2b2663287b5f8bf2733d8984bcbd1195ae6fa2e33325ec708b63c4ede0956088b56cc525948b94bc5b97225f5f92d944a8952b4e2c122645eb64e4ad266b75c89704adcc8e8b2b62052e7b51d061ac9111569114a828a5456d066221aa322cad388a3146690c76484cc9ba0b261a7111119d5e2bd1e12d88cce561b53695548476aa436833310244cca254ae8ea8d7215c2b8368e657469c444c952ba8cff11a54a3d42ab

set_option maxHeartbeats 0 in
private theorem block364 : ClosedState 218 (0x2000000000000008000041002000040000000008000000000000000, 0x80015dfff584010002000000000000000000) :=
  check 8 9 12 0x2564dc8c409490a291c9622b515a7fa1a8892b43646226ad82b0420c929edfea117e1ff119289b1029d8683e92a8d2624a9fe4f4b2cd495c8e1a976095126c5fa6651e4a2fd23116254f681b0a7445d2b23d16c724aff50af421a3a9c5064952b9192b5f92321a832fd82b725a3eede3edfe24e7b1172b508bd4cc3ee66ff9e8fb1668b0ad8194b2cb4150ca6622bca11420b34a9436588adec716620d167d8c72ccf6ff2ca28697299289eddc4aa536517a2f4f73115e04d9d55271418811ecbd4a8bd22eafadd061ac9

set_option maxHeartbeats 0 in
private theorem block365 : ClosedState 218 (0x2000000000000008000041002000040000000100000000000000000, 0x80015dfff584010002008000000000000000) :=
  check 7 7 10 0x2fc9ea845097e25ca1306571d06089551c0cd62bd368d20656cda56d3151c14098a34aea325645ad42fe5733819130b5459c44dc8c8990d38a0d5eb71275c84692b3311ac74e87f93aa1142495989708d63a744692b415728111a4b67aa19c93d0cea1236235369712e20c954eccd8244c8108146e2630489a85f74916a23699a05777dcf69abd

set_option maxHeartbeats 0 in
private theorem block366 : ClosedState 218 (0x2000000000000008000041002000040000000000000000000000000, 0x80015dfff584010002108000000000000000) :=
  check 8 10 10 0x8687b26e0e8da5c20e8e26ccf031566487b1069f0e23264aab578832544686741961234f6b95e846a2c41af410721abd0620d0eab50b1c4699211ab715a2dd2a45b260611a8116eb95781ed029b27a40a3415ce20ce81469318baad42a318e648ad6092b81832506812364d6b6325f741578a9125978d2810e660a342997e06e8357aad420c141d8420eca9b16e60a54234e6594256c3419888b234468a9b0d364aa11425bae57b33

set_option maxHeartbeats 0 in
private theorem block367 : ClosedState 218 (0x2000000000000008010001002000040000000000000000000000000, 0x84015dfff584010000000000000000000000) :=
  check 8 9 12 0xa94cc34a5a46b9028e061ed42c960a542ac60d961a2cac915a55a8663350a198c1451a0e468f6414a34cd56166a3167051662ccc73d95150eee4cc5493355a86cb23578834dd230f69ba462de96a32473381c9430592112994c50621ac95c93d11215e9b2de42282b9b25830d157314a860d9417188aad1a40e97319a85cdb42e51a2ac9acdc63ae64f3182859aad2b2a3032b69a84ad7e509b6064ac5cda450a6ac759c14818546cb2b15e1ed922bcb346836cad6f03b4d2e4a93

set_option maxHeartbeats 0 in
private theorem block368 : ClosedState 218 (0x2000000000000008000001002000040000000000000000000000000, 0x1084015dfff584010000000000000000000000) :=
  check 8 9 13 0x9b8fb8daf4608971365048ac190a9e9193148d7b2d4741267116e8510a2dd321369760af425d321dc9360b261a4bc3ee434d9e8a7c363b6515e25655add0a1f616e50c860e24c35adc1961aa960d944a8813068269648a12051a0b7b2afc2a52eab17e4b4ab0e25ca652e28697302a1afd832b8ed54255924f89f9689b0ff96aae2e2cb554f4aaa7aff055abeab2315b9ec6df6167abafc4d967408ab38a5c20d32890b95f9f613367236b991d449691b5f85e9648364b061b3515e1ae36106bd284284a623506af5592f28423aaf55aa440942bd4d85ba54156b796af496cbc63a5a818a13ed7b4d15e558c0dbd7e1ff657dcd60f25

set_option maxHeartbeats 0 in
private theorem block369 : ClosedState 218 (0x2000000000000008080001002000000000000000000000000000000, 0x800155fff540000000000000000000000000) :=
  check 6 7 10 0x989ee2f59f610f726296895bdd3224d5eb35692b14649d8e930dab14a9c45a827241a4b6148abd7ac511b9e8ff4a6624b4bd5a8934ac94c955e9b

set_option maxHeartbeats 0 in
private theorem block370 : ClosedState 218 (0x2000000000000008000001002000002000000000000000000000000, 0x80800155fff540000000000000000000000000) :=
  check 6 8 13 0x1633d0a1d5d619ec44b0ab72d95a54b30b6ca6570313746d2a4c44aab4819429d948ff20e2ac124e2853a49c9692d569fe2ac71668194b57e4ef7

set_option maxHeartbeats 0 in
private theorem block371 : ClosedState 218 (0x2000000000000008000001002000000010000000000000000000000, 0x80800155fff542000000000000000000000000) :=
  check 6 8 9 0x9b8dac112d9282de23919ead45a855cc5ef2126e304ad949290a140a744aad64a52c9392a41b06630303f91b93ab582b3041a853a2626d5683fa74ad1f695d1c95c943f94796cc64ec7

set_option maxHeartbeats 0 in
private theorem block372 : ClosedState 218 (0x2000000000000008000001002000000000000000000000000000000, 0x80800155fff542010000000000000000000000) :=
  check 8 10 13 0x1f420d7aa112a98c5424e9598bdc1c56a13aaf24ab581961031a3d22af5eb145785ea2e621fc95bde862d45695f03041a455ebd62ddc2f64a2ccb515e1234abfd667fa192b3dc95a624adef4708359e4a15ebd898b516b250e24f56ab995b3e4e2cc46d4292af45aada8aa5536136b509b5a85c93b2557c0c4942e67211ba3a3caeae64a9157af58a2627f136c50c595bdc989437b888ad43dd470362bfc9e98a1275ecf44dd7aad089abd7ac5ac93d49481c9e9a44cb9ab695cdc18aaf26d255e8ac98b2b45c6f063144dd35fecfc494b2962b53b25095c54fe27a38cadef4316a13a1732b46d22af5e94b2528da56af81b16ee7b

set_option maxHeartbeats 0 in
private theorem block373 : ClosedState 218 (0x2000000000000008001000402000180000000000000000000000000, 0x801155fff400000000000000000000000000) :=
  check 4 8 5 0x55c9b2dc5ec748685ccbeb650c9bc9e56f7

set_option maxHeartbeats 0 in
private theorem block374 : ClosedState 218 (0x200000000000000800100040a000100000000000000000000000000, 0x801155fff480000000000000000000000000) :=
  check 7 7 11 0x1fe9b1a62143990b0763a6e34c88cddfe0bd86b4c25da615a4f9cc3fa158f07358a51064352e9bbfd375b1a64a5362b69b9789b1825c95aff9883fd368549e4b3b1fe398528ff5eda52e2e449ab4bd15a2b65215a935c8930995caf4e697698b9a19654de4f2b

set_option maxHeartbeats 0 in
private theorem block375 : ClosedState 218 (0x2000000000000008001000402000100000000000000000000000000, 0x80115dfff480000000000000000000000000) :=
  check 8 10 11 0x2f4ab0934ef1a12e39a4d7aff2571b20e959fe34c2ad2569bfcb7c6e9210ea3256971061dd4649adc92a5625d57275cb348d84ba6496ad5a64c45cec32b93b1c86a6a939274a8bf17f2d20e1fe97869ec86c7496895c74da9512f304b736ab5a634cb72c24dcbc5b91da183fceca08ad2e65f6d132596e71d69cad9a2849749c2dc938e8569a495c752a2565f6b6a8a5d235292d49d6ad312d1fcabad8932469dadc9b0bed6e5a4bd26d38688ea4d4303fa6d4234d490349b4e6ad12e69a65276d95b356329

set_option maxHeartbeats 0 in
private theorem block376 : ClosedState 218 (0x2000000000000008040000402000100000000000000000000000000, 0x1801155fff400000000000000000000000000) :=
  check 8 9 14 0x4956f262b14a4132cdac860d6525a09499785061b691821cc55d659b1195839c8c5264b6fa3864c4488aac41c367a44441d56cd1314958f4711155cf5622da0f6cd28225efa14a7b66db40f6a558858d743372f7531d273badcbc4eeb60c1addb52688beca7a4e21d47b1823d26b70b12dd2761526d65f488ad45b91dc79cc2958258a5c10ea53d887558b70f71158b36b70794b4c222b59e85668e1074798b1492a56cf869499b97f173b5db53794c0c49a922d6935258e2d7272773110e16b5b4fc1c58677290cd9db1cadcde2231c63cae462d34f2d6a78c3316b7592770318aa593b818b11622c4bf5b95cc442a06958cd222c516a5855b95a26d3410b10a538ad67620e53e776d6993b9aca61af7

set_option maxHeartbeats 0 in
private theorem block377 : ClosedState 218 (0x200000000000000800000040a000140000000000000000000000000, 0x41801155fff400000000000000000000000000) :=
  check 7 7 11 0x20d8e5fcec69897b1ea3492922fe772917212e8726b3b9493549e62137599376b13e9bd6c20c9b18a9f288c753d260f7075fcee4b1105ea7c5ea4c6292624d061ec9f5fa64b9928c52b65ccc65626f4b4ed350833d962d30b5438b514abf929069b94c34162a14d84da1da64ec6284d8c54c93b4fafec250dff4915a2fc9b2761ed7e6b528b316a9b58ca64b23

set_option maxHeartbeats 0 in
private theorem block378 : ClosedState 218 (0x2000000000000008000000402000140000000000000000000000000, 0x4180115dfff400000000000000000000000000) :=
  check 8 9 12 0x2d69234d0d49cac5d45a8d397d06920d392d26df1b0d6227414c546257412c331b4c9c50ab64ecadc46b24949791138d6c2aede97981a0d1e920ff5d6932b4c4476635181888d0498d4495913a0a62536a36993b145183f9467b5289b4dd1d5b839e2417e9995d942ccc534cd220cf70d0b9ab94659c75264ac499366d0b334e4a4ae6e4ec9b419fc494a10fb3b4dad42ce4a4449398a6ea35896d156c52cc558234db512cd63258d89dac41729329eb155cc64f29

set_option maxHeartbeats 0 in
private theorem block379 : ClosedState 218 (0x2000000000000008000000402000101000000000000000000000000, 0x41801155fff440000000000000000000000000) :=
  check 8 9 12 0x27c4fa4c44527290adb48ad4f6564eca3107512da2556f2b8e93728cad06d2db5d6997f4dea2a58692b4f49ba1a3fe3b3114628cf64c8b74c52ba397d5d4aec745d6764748ea96da16e51d766f0d49ca58a2d5730a386a973117223ab99896123a5bae45b89322d8a2deea24ebb6d94cad9f0329a277591135b09f50a649b8a1a8a8eb7a091105bdb6062fca1aecae5249ca6b148885bc0c5c8e35d95ca59f1b1725f8b90c5b3da68215a26c8352b4c5fd44519515681b51b0352a4c4bd4a5ccee5215dc4ced278882fe076d0bf69d7646f7

set_option maxHeartbeats 0 in
private theorem block380 : ClosedState 218 (0x200000000000000800000040a000100000000000000000000000000, 0x41801155fff441000000000000000000000000) :=
  check 7 10 10 0x13e3aa346389f5cd241ec5fac5a64ee6b291739e843b4e532b13e4ae820a5b9cec4957e28c519854b41b4e530d17a2969dc96462f45ec368217f6d2db2524a26da70d286830bfb696792a0f3b9495b20c9da9449f030708d94c36236904dca54992841ce258ca61b51

set_option maxHeartbeats 0 in
private theorem block381 : ClosedState 218 (0x2000000000000008000000402000100000000000000000000000000, 0x4180115dfff441000000000000000000000000) :=
  check 8 9 11 0x1255593f1112555911b091194ac4ad95627c42d44ab5884fc9486a4f1127a277472db3da484dc465244529094db57f2b27a94c96d2129b6d250d11da4c96a2b169c6c9591ba488dc967a2dcd3038db57f2b041adc34d4abf30c965224a2356f3d0b15186d5b87f28cf7296292b0b995cf45cc942e54f9e965059c6edb3d95d2452d0646cbf6288d8681ed42c595ca59e16d8dcf4958b128f1ba4b1495a4a2e51b2ca9ecae92cf24e3d8b6c942964b6346838db4576db255889da96a52dacf435064ed4314356a4433e4a5f4adb6cac33cf62451b0d62ca6d303

set_option maxHeartbeats 0 in
private theorem block382 : ClosedState 218 (0x2000000000000008080000402000010000000000000000000000000, 0x801155fff500000000000000000000000000) :=
  check 6 8 8 0x4548dce42d48b4d93b4adee314b187ba2e76d39cc3422eca29656eda936992151e4e1828b142952f636fb0cd939270af63b4c594b2adb0d4db3e4325

set_option maxHeartbeats 0 in
private theorem block383 : ClosedState 218 (0x2000000000000008000000402000012000000000000000000000000, 0x80801155fff500000000000000000000000000) :=
  check 8 9 12 0x4448d895cb61ad308dab527638ad0a52b58f1104a96f5b83cb5a64b434e1ac125a12a44c34dab581863a849286d2b33586c0d3b2925a1110ef39ad87795cb61a12d3fa6c1ac44c44be2966d49488cacfeb509d92d4606c52564a425dfe98c852a3fd1b5992d2568b6982aeadb6ca4a4856db6527f1a64a4ff3181842ab456cb5271a698a749592d98896cac96cc55a7f63c54638c73d9564e52d16663c552127256e5a564ab31ca5ca4ff8ad3e621236b4d55d56cb58ad087b9d2e0640c81dae6b294861af7

set_option maxHeartbeats 0 in
private theorem block384 : ClosedState 218 (0x2000000000000008000000402000010010000000000000000000000, 0x80801155fff502000000000000000000000000) :=
  check 8 8 12 0xf75449159a1acd09d7b90d24ec766ca4669298d93d1a6b786ce44ac81908a34a5a62747fd44434a34e8a11470d66ca414626cf6cd94a060634c69c844e89d2b6df276392911b253032377b488b72ce42cd21a21455a369125a1ed3b214ab4c49ce60d39d9ec1eda6939de7294b1cfb2515b2da9369a3646c1fe762532149b4d2a11147ab490a0c2b66256e428d89d57b4c41939495312733ba3c9d8efb12e4f4699f451cfb2157827497958a344c343e8a344849491579f672818188324e94c958e4b43f93badb4c9ea370d22a93b1c92a8e8ac0c7b87f20c95a5c9294995a6e072921a7b98e2dca492986a4a9b81c44428c79d89b215f62529b1a6b78689398f4792c852ab5

set_option maxHeartbeats 0 in
private theorem block385 : ClosedState 218 (0x2000000080000008000000402000010000000002000000000000000, 0x80801155fff502010000000000000000000000) :=
  check 7 7 10 0x1294dc62c4c1736d8a98b2b2968d91522b6d15e7bb16575d0b2cad1b6798e15f511361fd5ec52362bd2995b3e072522a262d3629254b48d851d2e06c512b45c54fe22c4c69703272a8c6d9e1394558b2b7bd3c5463614669c54c535857cad2115e62c6d9efb

set_option maxHeartbeats 0 in
private theorem block386 : ClosedState 218 (0x2000000000000008000000402000010000000002000000000000000, 0x80000000080801155fff502010000000000000000000000) :=
  check 8 8 12 0x67d84b693b83a2667d2481b14888f79e8c11a71186d7493a1a24ecf316564549dacc8d9438acac7bc365240c86bdc31cab958c51a7159da2e634f0b550d514e863d463607f136919caf42e25ea76a303628b546c870bf24eb524f21959278d9432369b4392b24f1b0fe45c8542cd67c942e4936989b67947938a117acf17ac58d850d2469ae41469d989a6950b92ae42bd1a628ed398830a62ad3fb1e2afb25a5b51315d3fa2c458569fd8efb8a862cac88d3dee40c4f56a34c8b0fec77dc549589da8711a7bddfe44c455729bd0c2d606c526292c9c7d8a1bee435911b7d92792d3425e56257374369e2b290c3493a1a4de9f2b5a92724f1b2970392e0c929030835aace862d58a13721a6bfd9f89

set_option maxHeartbeats 0 in
private theorem block387 : ClosedState 218 (0x2000000000000008000000402000010000000000000000000000000, 0x80801155fff502010000002000000000000000) :=
  check 8 8 12 0xad2629d24263a546389b2ac4da7642bd0bd44466a869244493c85722f4698bd3fd3e628b02acaf69c6c639fe92b50fb908fb4ae8653d5512145895c857b2593815f214d96abd2360cabd50a1a8b608ff2753124a116ff95d0c95939496372781b3c4348a8ab88d3d162ad215abdc2f6720919caf64e585114c65a21a8b2d5ee14657a2c2bd224c53b250dab581b144ae4a242c18d88dc94928972e6574381895d3c5ca3689ad428c43a6cd626d9efb8a88b09da8c944d9469cad48692b9c91598b4d8a2575d2622630d95d3def77

set_option maxHeartbeats 0 in
private theorem block388 : ClosedState 218 (0x2000000000000008000000402000001000000000000000000000000, 0x801155fff510000000000000000000000000) :=
  check 8 9 11 0x8dc348d91b237519a8798695123aa3cc606c526e2e541988b72da812e428c57a4d7e1ec499dd070386ca45053e27d724d49ac0c4ad7f4f9883fa0c4dc9341a6c3d9374a63a5cafe1af713a8da1a23b318193117241c368e43441c4498911237519b828e630341d3d9e2e69f2845091b58673131069c9070a14f8a124ec33109398a8d734f8a8d34850716e598b351cc4b7ace90c3483a3634e564551b48572485076d20640e1a486573794a2c284b967814657ce636c511654642cf86890c348a92167cc57afb

set_option maxHeartbeats 0 in
private theorem block389 : ClosedState 218 (0x2000000000000008000010402000000010000000000000000000000, 0x801155fff511000000000000000000000000) :=
  check 8 8 14 0x56d292521b5214a532ad14d48895a46820bd48cad29485324ac5ec6d217dae490862d1c63ca53216a90d1caeca5159d88daac31e2b7ba789dad42cea34f838c5546265bca1a568da4218f2348489c6d42bd7dd2426e4234e362373925b2924215f1b4b672715a82af51a78b581c8d2111ba38d37bce44850669ae41374fa8ca4fa16b81ca44a6772111e486c67b9292462d51f3ba8a6c2d4da40e52b72064e65a1ee7b418f755b15330d096af50da39277b90312ba3c9ed621a93bdd29a784898f157dcc4156c7126638c75a9b447926bd18ead0ad1365458e5918f5d2f5ee99b48c716fb4aa307277232a234c43a0ca88da997f8f71370d5ac0c958d37f99f21a48a3c9c34d56f71a69392767c85720b5136d3aececa4a872b16b34d569dbde5325

set_option maxHeartbeats 0 in
private theorem block390 : ClosedState 218 (0x2000000000000008000010402000000000100000000000000000000, 0x801155fff511010000000000000000000000) :=
  check 8 8 12 0x27c9094353e567dd246388f419f731172a484fae662116bd7d9491333111b2594a4c2ce920ffa8d245a98f290c7106ffa48bf31c468f6a5949fc4dd164d893a355617f299da4e4a23c63a6430a5296c942ae4f4198bdc2ce562448acac95c85162ccfb2563fc41ca64a8b3f85ca2e4e4a42bd2795a52b92caa7a2607f45c85f7491f7311fe5c90394c94f62e4a7a27492cb31173254fb3c7d9494c8a4a66ee4568222c4c62a7b9413ee7249652ab23617e5f4385f55a651a4ac95a6e8b039ae6564d8731fd324ac2ae2ab920ca8cdd174f2561ee9998d042fe925ca4f254f8b9045b3c9f5ad245ad3331172a4a52a8c9606c5

set_option maxHeartbeats 0 in
private theorem block391 : ClosedState 218 (0x2000000000000008000010402000000000000000000000000000000, 0x801155fff511010100000000000000000000) :=
  check 8 9 13 0x11aab14f4fcc44857afb21a43457d3d1692ca449c2464e8b4f90d1164f89f5ac9d56f724224b2193812e91292b595c55210af8d9318acd495a6292c9cf64544565698a4b274fb3c6394655883c5495a4e4c5238a92b56e734f1ee8ad049388b2ad077bc953ec52065b8496be1565fa393b4fc9caca269595b4f9352b655ce40ad4f9a4f60f6a35f838d65575186c6c2fd46498b516aa33d85197c92adc7b4691b4953f03628b50c555a0615707639a425b0d1024ed8ec55a89bc34bf31c5fd3d5a3fc7fb1d567b18e31d8a116c75c83db15568d0b998aba56d4315a87123bd9759dd2491a0eb992a7dee99

set_option maxHeartbeats 0 in
private theorem block392 : ClosedState 218 (0x2000000000000008000000402000000100000000000000000000000, 0x811155fff511000000000000000000000000) :=
  check 8 8 12 0x51c0c728d2667d868f270c78e8ab34c63c769e18b0d18ac792bdc3153526aa112644af6c20c5509075ece4819039a88d126c75ed869e0e36109d5eb1df715127958d325727929410975e8206c2bd358af1fe2c6c2bd49bee2a0af5ea6afb23649e56ad84de5727b2c959f2117148686156b52069909390b4c3dd6b43a490317e639671b18e5a95b150b7a0c86da069d25ef6b0f63dd674f8385bab481a666217e991125fa8c4cad45abdc2b4b569c861a156d31424d53a48d624d5671b0cfae83da671a21a990934ca1cb3b48c50bf5095acf5a8c517e9351c0e4b29

set_option maxHeartbeats 0 in
private theorem block393 : ClosedState 218 (0x2000000000000008000000402000000000000000000000000000000, 0x811155fff511100000000000000000000000) :=
  check 8 9 11 0xa3cac5268f0d0ff142c7a49430feaf15186a6d9efb292137492932ba3d047fa3626cb513a7fa86722d47fa76832ac2acfad307d69a4e49c7fadf07afce68f2518e908ad1129b0f2b786850bfc8acac2467f56acc24d370da78c726c558a14de564de06c509b81a5a28d2d2bc26d0703b08af4b6730d5a841a6c2dd13211464484ec350643469aba5aa1c436bb3736c0c3d94141e42236a14698a4c64ec74c831d67231660fe9b34e1a9303dd2d8f490d34dcec5795b508ab15650a1d8a4ad671b12b26eba52d4634c3f8a336a845187f34cdaad0a136a671a266d22dc5b8af2dec29b5ac0e4b29

set_option maxHeartbeats 0 in
private theorem block394 : ClosedState 218 (0x2000000000001008000000202000000000000000000000000000000, 0x801555fff400000000000000000000000000) :=
  check 7 8 11 0x2dd471d4dcb38a55c8b4d9e4a3432511ac12af592d292d2e6f291529989994899aa8cd19af792d0494892ca68250458a7b3924b293f8c5172a6a3b2b18b1b2daa0ca6ae0a992d04628ad5b8811ec958f6cd00fcd6f72569348a354b29b4b4c17ea566899106b12b55204b52aa4cf08328d7ec5be82bafccfb482a5636d4ed1a4ed332ae92ac68323

set_option maxHeartbeats 0 in
private theorem block395 : ClosedState 218 (0x2000000000000009000000202000000000000000000000000000000, 0x1000000801555fff400000000000000000000000000) :=
  check 7 7 12 0xc534c57d4a6495f2832b495a78d2374714b6984dd52c91ee296c13d87f2a56283a3ad35280baa53fac4d36289b33ca09419da96a323a969072976741852d2e4a2dcc552e6eb15aca4af85892b253695296ad35c857d67accacacc6e6f3d

set_option maxHeartbeats 0 in
private theorem block396 : ClosedState 218 (0x2000000000000008000000202000000000000000000000000000000, 0x1001000801555fff400000000000000000000000000) :=
  check 8 9 13 0x9eafc8ec8c2d67ab118254896aa492ad5624952db591d2ceac925b0ac6775f052ad52dac93b2772d7bb4c2feee9283de6f694f582494accf59a2774f1069bd665ac527a649599b864cec99acaa3db65a56496cec444a55ccf5a7310a99692b4b56a172b48a3db56b2b2be2d6d25a65b257b92b0b58e8b92c6575f02dcc9aed9e762e464d545a536b595db667411523049db357e13650676b15a82fd2ba5c944ed7eb4a6f89629250bfaead416ebf5aab2ab925626bb370bf62abb2325b6b187b38c4d9e820e2b12bac596ceeda16eb52820359275746a95820c1a0cecb716e23aa547afd6b5d29a24cc51ee8dab8bfb98b99882deeecd2d6b2585732b32bb5846aa42e737a6a945a96392e5e976905adaeda9bcb5a729

set_option maxHeartbeats 0 in
private theorem block397 : ClosedState 218 (0x2000000000000008000200002000000000000000000000000000000, 0x801755fff400000000000000000000000000) :=
  check 8 9 14 0x544cd304549414d53e13ed309b66afd7b5724619355a0cec5495b9b88d2dc267375fa66822974156497a7b395e94f2b7592b2ad98f392b64c4adc4ed2c107126e8b548152a3ade06b2564a096b5b9cb3622282a309f5a89f28da67128313151a0ccd479db149d93b296724ed52222b509f42aa6b618a90827cb7adabb595ac444e66e21572bd9e8974849db24a08add7622136779daa6660a354c84998a95458b4118a2d52199c445295548e8e0d6a399ced8e1f448e8f590894f8854cd2e1a72512e25e72b54daf408f91a8c4da5d6a4cda73b14a13e1cd36790acb4e7b392424dd1ea95a92334c56e727115256eb33762c459ab126a243694e57a48e760a35aadc29b13b4b149bcd622cf

set_option maxHeartbeats 0 in
private theorem block398 : ClosedState 218 (0x200000000000000804000000a000000000000000000000000000000, 0xa01755fff400000000000000000000000000) :=
  check 8 9 16 0x4bd0425d272b12fb0a564bd378f1252d6822fc52d8e93106439415aa8e7621409990d967613e97ceeb22fc8d94a94a087194ad4d632494ad5164dc5064b2b17a17e459075926f2952a5c25e76566821c4a594ad5376d17e325261954624abf2822d6b7113241072f9d91356eb255caba7e22a53585aa7d16325390b592d04ad8a0d6e762b76989c451a2b35b26e2d537b4ccd375f28217a3dd6d33888b4ab35b1622a6433b0cdad95b2b75f4ee67111332676bb6a6f295285859341192acc44153612c36bb6ca56a15fada7711163411633992b4c2feb2162a9648c95668e4ec30d93599c88d0991473989b26825653b1475b26220d6552854d6d4fb4845aa593331575667608551ad450446a7ebe83adc4e22c50a94e69e0c3b6daca7cce524e4a58cdadd062735

set_option maxHeartbeats 0 in
private theorem block399 : ClosedState 218 (0x2000000000000008040000002000200000000000000000000000000, 0xa0175dfff400000000000000000000000000) :=
  check 8 9 14 0x2fac90a964cbc3254114628d9b5983c4423682276cd0a566d66232b0b58889d1113692488ad592334aca242b2858b95922f37afa9488897d6d5dacad672052dbd8188d6488b2432317ac856d135988ce58b3d2469a8b5236825bccd62941066d6d35ba91152b145d49dac62256e8399549171531118a2bab588ac445e633d276adcbc418b50ee56a829d54c8593332769e899a9559159b7893b9cecacdac5ad3bacd3eda14ab12fab68b2db6420f6a50b74488710e4b9ed4ab16696bacc1c1c5522b436aa592244b15a817c5496ec37d19a58425ccdb098293bedb466d644397d5bd392f88f25cc53d8609b4126309b71f5d16afb4cedb3b52cbeb65654b16b4ceee1fc4e97c876196d16b392db9358bee6f29

set_option maxHeartbeats 0 in
private theorem block400 : ClosedState 218 (0x2000000000000008040000002000000000000000000000000000000, 0xa0175dfff600000000000000000000000000) :=
  check 6 8 8 0x5046544bd6eb2b1060a5eb65aca424aa5077b2a759225f5b33458cecb59492b09db25414eccebec7

set_option maxHeartbeats 0 in
private theorem block401 : ClosedState 218 (0x200000000000000800000000a000200000000000000000000000000, 0x40a01755fff400000000000000000000000000) :=
  check 8 8 15 0x17a20f4119b115c94126aa0cec5284dd6d9a26d3b262afa96bb11549412833b9cc94295723f9374d845ac6accde224be962e52f19a928a35ad06772905ad0666458b516a294d6a92836314b59092ce5362b4aca952ebdad85c95964a946492f25aa492ce41c52e9296b419dc840b14866ea5121978b919ab6c94334a947826cfe47e3e6e5de6683a965241c5ca152513358b3683654984fa5ca8ce42d35b9ccbc24d7264a9e26e25ecb5929d057a4945fb16772b

set_option maxHeartbeats 0 in
private theorem block402 : ClosedState 218 (0x200000000000000800000000a000000000000000000000000000000, 0x40a01755fff600000000000000000000000000) :=
  check 7 8 10 0x4a52b13b57d5225ea36292f9ace4499375688b09320d633b2573752c84506765469625262d04486764a66e9b998bd4c42a2b1a583db15212bf25a0cee262f414a4d91b5194cdc335262e50a334bd19b3b929251ed8b4195afc486822b4979634b0c17f840a8d62242a364851ac50b419d9512a292da44b89ba2537215e8566d2566b7370a9b495913e26d62a990d0622b5

set_option maxHeartbeats 0 in
private theorem block403 : ClosedState 218 (0x2000000000000008000000002000000000000000000000000000000, 0x40a0175dfff400000000000000000000000000) :=
  check 8 9 12 0x26cb29555ed04b2aab1d09712ebf09b5fa95272909f5a8a5194ab0714945ba16765645050ea988ad546564fb0695191122323359560a538a4d3aa9049418714ea6d2eb111d4c8b5949294ac5aab75728220df6214949ed6b3b5892b2775b2569dd44528b548e762473ba88f22ac959575724a2c50a49ced3b3313256864a4d3a4ec49b254a4456b2954b1c2953795857eb7377d8b911d27d52a50a956b245c92f6484fa3aa93254b5714a2a5933b0a52e59abd01fd26a564955668a6a9456e8311246a09411fcec28d6a13b41a8d4ac954ac66633420d52a5161566b6b51725692b0b7b3ccc548a54b8cd2d6835b58cec8e972474b91755a15a8eadd9a2240e2871fd626d0adccd9a1fcdb69083ca86d28d7e650da569391ac35a5c4b9b4f6c952a4e52d3

set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000008000000002000000000000000000000000000000, 0x800001fff400000000000000000000000000) :=
 (br 122 (br 98 (br 155 (br 141 (br 153 block0 block1) (br 147 block2 block3)) (br 65 (br 125 block4 (br 157 block5 (br 69 block6 (br 61 block7 (br 165 block8 block9))))) (br 173 (br 141 (br 165 block10 block11) (br 138 block12 block13)) (br 128 (br 141 block14 block15) (br 164 (br 47 (br 161 block16 (br 125 block17 block18)) (br 29 (br 125 block19 block20) (br 56 (br 125 block21 (br 149 block22 (br 161 block23 (br 41 block24 block25)))) (br 148 block26 (br 127 block27 (br 141 block28 block29)))))) (br 182 (br 47 block30 block31) block32)))))) (br 103 (br 126 block33 (br 129 block34 (br 138 block35 (br 132 (br 87 block36 (br 90 block37 block38)) block39)))) (br 128 (br 157 block40 (br 141 (br 155 block41 (br 167 block42 (br 173 block43 (br 185 (br 183 block44 (br 63 block45 block46)) block47)))) (br 165 (br 155 block48 (br 127 block49 (br 148 block50 (br 176 block51 block52)))) (br 181 block53 (br 173 (br 61 block54 block55) block56))))) (br 148 (br 102 (br 88 block57 (br 78 block58 (br 73 block59 block60))) (br 104 (br 78 block61 block62) (br 88 block63 (br 73 block64 block65)))) (br 153 (br 78 (br 124 block66 (br 132 block67 block68)) (br 88 (br 161 block69 (br 168 block70 (br 175 block71 (br 182 block72 block73)))) (br 73 block74 (br 68 block75 block76)))) (br 138 (br 100 (br 141 block77 (br 127 block78 (br 134 block79 (br 183 block80 (br 190 block81 block82))))) (br 94 (br 124 block83 (br 132 block84 (br 144 block85 block86))) (br 102 block87 (br 124 block88 (br 82 block89 block90))))) (br 163 block91 block92))))))) (br 124 (br 155 (br 149 (br 105 block93 (br 123 block94 block95)) (br 173 block96 (br 165 block97 block98))) (br 148 (br 104 block99 (br 98 (br 145 block100 (br 160 block101 block102)) (br 96 (br 128 block103 block104) block105))) (br 183 (br 85 (br 153 block106 (br 137 block107 block108)) (br 125 (br 105 block109 (br 99 block110 block111)) (br 157 block112 (br 181 block113 (br 165 block114 (br 173 block115 block116)))))) (br 134 (br 126 block117 (br 138 (br 94 block118 (br 102 block119 (br 96 block120 block121))) (br 150 block122 (br 123 block123 block124)))) (br 99 (br 176 (br 181 block125 (br 168 block126 block127)) (br 190 block128 (br 128 block129 block130))) (br 176 (br 85 (br 123 block131 block132) (br 71 (br 126 block133 (br 102 block134 block135)) (br 78 (br 43 block136 (br 57 (br 129 block137 block138) (br 29 block139 (br 129 block140 block141)))) (br 126 block142 block143)))) (br 85 (br 123 block144 (br 138 block145 block146)) (br 125 block147 (br 149 block148 block149))))))))) (br 126 (br 98 (br 137 (br 85 (br 87 block150 block151) (br 125 block152 (br 155 block153 (br 95 block154 (br 65 block155 block156))))) (br 149 (br 96 block157 (br 92 block158 (br 100 block159 (br 132 block160 (br 104 block161 block162))))) (br 152 (br 85 block163 (br 105 block164 block165)) (br 134 (br 151 block166 (br 148 block167 block168)) (br 146 block169 (br 125 (br 139 block170 block171) (br 141 block172 block173))))))) (br 104 (br 103 (br 125 block174 (br 155 block175 (br 150 block176 block177))) (br 153 (br 123 block178 (br 128 block179 block180)) (br 123 (br 147 block181 block182) (br 141 block183 (br 155 block184 (br 134 block185 block186)))))) (br 96 (br 123 block187 (br 128 (br 151 block188 (br 79 block189 (br 142 block190 (br 70 (br 178 block191 (br 187 block192 block193)) (br 61 block194 block195))))) (br 103 (br 152 block196 (br 134 block197 block198)) (br 138 (br 152 block199 (br 134 block200 block201)) (br 148 (br 78 block202 block203) block204))))) (br 100 (br 123 block205 (br 103 (br 151 block206 (br 70 block207 (br 61 block208 block209))) (br 128 (br 151 (br 141 block210 block211) (br 70 block212 (br 61 (br 160 block213 block214) (br 160 block215 (br 52 block216 block217))))) (br 138 (br 68 block218 (br 63 block219 block220)) (br 148 block221 block222))))) (br 123 block223 (br 103 (br 125 block224 block225) (br 128 (br 82 block226 (br 94 (br 68 block227 block228) block229)) block230))))))) (br 128 (br 98 (br 129 (br 141 block231 (br 165 block232 block233)) (br 123 (br 85 block234 (br 69 block235 (br 77 block236 (br 61 block237 block238)))) (br 141 (br 96 block239 (br 105 (br 138 block240 block241) (br 99 block242 block243))) (br 147 (br 105 block244 (br 102 block245 block246)) (br 132 (br 87 block247 block248) (br 138 (br 99 block249 (br 105 block250 block251)) block252)))))) (br 104 (br 129 (br 157 block253 block254) (br 123 (br 157 block255 (br 165 block256 block257)) (br 105 (br 150 block258 (br 147 block259 (br 141 block260 block261))) (br 132 block262 (br 141 (br 96 block263 block264) (br 144 block265 block266)))))) (br 100 (br 151 (br 77 block267 (br 84 block268 block269)) (br 160 (br 90 block270 (br 102 block271 block272)) (br 70 (br 134 block273 (br 138 block274 (br 90 block275 block276))) (br 88 (br 90 block277 (br 62 block278 block279)) (br 61 (br 187 block280 (br 196 (br 146 block281 block282) (br 90 block283 (br 94 block284 block285)))) (br 178 (br 43 (br 90 block286 (br 94 block287 block288)) (br 94 block289 block290)) block291)))))) (br 85 (br 80 block292 (br 84 (br 87 block293 (br 150 block294 (br 136 block295 block296))) (br 72 (br 73 block297 (br 150 block298 block299)) block300))) (br 91 (br 141 block301 block302) (br 82 (br 125 block303 (br 90 block304 block305)) (br 103 (br 125 block306 (br 90 block307 block308)) (br 79 (br 77 block309 (br 69 block310 (br 61 block311 block312))) (br 88 (br 77 (br 71 block313 block314) (br 125 block315 block316)) (br 84 block317 (br 77 block318 block319))))))))))) (br 132 (br 104 (br 123 (br 149 block320 (br 165 block321 block322)) (br 148 (br 150 block323 (br 129 block324 block325)) (br 153 (br 98 block326 (br 103 block327 block328)) (br 103 (br 90 block329 block330) (br 98 (br 163 block331 (br 173 block332 (br 158 block333 block334))) (br 163 block335 block336)))))) (br 102 (br 123 (br 77 block337 (br 85 (br 153 block338 block339) (br 69 block340 (br 61 block341 block342)))) (br 103 (br 125 block343 (br 149 block344 (br 137 block345 block346))) (br 98 (br 88 (br 84 block347 block348) (br 76 (br 96 block349 (br 68 block350 block351)) (br 91 block352 (br 85 block353 block354)))) (br 88 (br 158 block355 (br 153 (br 146 block356 block357) (br 148 block358 (br 163 block359 (br 134 block360 block361))))) (br 138 (br 73 (br 125 block362 block363) (br 63 block364 (br 68 block365 block366))) (br 148 block367 block368)))))) (br 151 block369 (br 97 block370 (br 88 block371 block372))))) (br 130 (br 104 (br 144 (br 103 block373 (br 123 block374 block375)) (br 150 block376 (br 102 (br 123 block377 block378) (br 96 block379 (br 123 block380 block381))))) (br 100 (br 151 block382 (br 97 block383 (br 88 block384 (br 61 (br 187 block385 block386) block387)))) (br 96 block388 (br 136 (br 88 block389 (br 80 block390 block391)) (br 92 block392 block393))))) (br 129 (br 168 block394 (br 156 block395 block396)) (br 141 block397 (br 150 (br 123 block398 (br 105 block399 block400)) (br 123 (br 105 block401 block402) block403))))))))))

set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000008000000002000000000000000000000000000000 x.val → x.val = 121 ∨ x.val = 159 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x800001fff400000000000000000000000000 x.val → x.val = 106 ∨ x.val = 143 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 ∨ x.val = 115 ∨ x.val = 116 ∨ x.val = 117 ∨ x.val = 118 ∨ x.val = 119 ∨ x.val = 120 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true → (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) → r (Fin.ofNat 217 106) = false → r (Fin.ofNat 217 159) = true → r (Fin.ofNat 217 143) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h121 hmid h106 h159 h143 h3 h15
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
    · change x = 121 at h
      subst x
      exact h121
    · change x = 159 at h
      subst x
      exact h159
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · change x = 106 at h
      subst x
      exact h106
    · change x = 143 at h
      subst x
      exact h143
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
    · change x = 117 at h
      subst x
      exact hmid 117 (by decide) (by decide)
    · change x = 118 at h
      subst x
      exact hmid 118 (by decide) (by decide)
    · change x = 119 at h
      subst x
      exact hmid 119 (by decide) (by decide)
    · change x = 120 at h
      subst x
      exact hmid 120 (by decide) (by decide)

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := OMA.GreenFiniteCertificate.solved
