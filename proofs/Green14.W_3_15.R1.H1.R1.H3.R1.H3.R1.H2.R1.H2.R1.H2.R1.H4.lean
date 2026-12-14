import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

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
  let p0 := Nat.land x (tiles g 0x21c4080400000020080284000000000000000000)
  let p1 := Nat.land x (tiles g 0x10d001410090000000425028800000000000000000)
  let p2 := Nat.land x (tiles g 0x80420808b45924d00406152d410c0000000000000000)
  let p3 := Nat.land x (tiles g 0x86ff7f8d063202a202280b88a0001273fffb800000000000)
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000000008020010000000000000000000000000,0x40505f041000000000000000000000000) :=
 (br 124 (br 142 (br 85 (br 131 (k 5 9 0x9d30c1fca36289152c2496a4226f534ec9ba7625c88b9294b2bbad42452a2456a1bd4aa7) (k 7 12 0x10310347e6698d7c4c56b190b52cabb2d20248a5a31642285215d44ed362ae91864b52199a1253d154272207d4ecccc311f4de7b092c83ea74778ae7f88b5191ea5ae85ba754f1110a48881c2447c5d461f4ad2329ba145c986465234d5ab2c4893a13345d3b0d11199cf499cc499c7ebe2635d9687b23ce91334eab484ade4623e42a74e91274eab4cb0c584a8e6f39)) (br 157 (k 6 11 0xa714ebd0b5a385aa5c4e96aa7afc8c96c5c5aa12605215d561748a7172a3978bd2b6724c5378db9c6997614f1b2a296c1d6a4bc53c451b9985dc1e128ba7c5a93196893ad45a98c5aaf66e93) (br 94 (k 6 13 0x80cdc638639272f3fc56996e745d3c658a512751dcdce272a51bc978eb9ca7c9c92c9cd4ebe8c92196c5c46d3aa721a5848580ad41e65a9090d489114b5214e53a4356b33) (br 166 (k 6 9 0xad13ac5131af8b14c66e96ad42129512d5bc553a16e9d62893c652d32d1b5a98c5a89ca150347c849315ab2ebe097d4596b58c898ab65b17) (k 7 12 0x8aa7484b149ca5a3162aad0cbb08ef56ad448ca3a7c8aba5071871b32d4a3ad1517709628a741c838c38da149994ee9109628a78aadd3a1014c50b1b5a98c99a421de8fccd6a27b1574896c546595ab508092cde4fa943a54a29ecb5aa44af94996bae5e28cad11fafa5aeb146bb084d7d8acb9c9510efa4a632d21a4bd39a494f98d7e3717))))) (br 134 (br 140 (k 6 11 0x4f622a5186b51865ea6a0a9989fe93c454a4a87fba56b2d1ae29b2f7f92f5364f1505accd8616e65cadfe14ae9454889d2912d64f45) (br 150 (br 107 (k 4 6 0x157534cc2ae4f5b1528aa4f3b2b72b) (k 7 13 0xb13991b173446aad4445413e9a246e660deef8b8d15a8bb1e49ca74444faa92d6621a233134b593a9450d2241cf35289cc5d2b2447d9d943938ada77174ad273989d26aad15ad50a12689d40a550f090875d8b74bd1f65865b4c58aa5279d93995855ade664ad3b32e86ff312af9de4cd1b9a91b9395b29f1b4cce635454a9452a7479a36b5ae88b1175b32c8faecafc6e86c3)) (br 160 (k 7 11 0x4ccc33fc8f852c5d1f998c38d8c35ad74444e9529113a46f7f9862ba493a461d356a53497c4523450d5448c69d46b986c554834f0aa55146b98652b14619af354ece4a19431aaa6cecafa87398f8ac94ad54e51b9a8d53fcd797c5419761534d52af139883bd971799957287391973320e4cd973b8f865d849fa66d54e65709) (br 175 (k 7 11 0x93a37312ee8fcf430d49aead4237275192f49d6e49dd246d6f25d274888da5c5196f275ad1428d2a34d45529aa29d3323e8ddac62a0552266459569dc9c9dc7c61c6d3b3912e286cb4ce2e2733b93961277398fc245351b938d79784e70291212a13463f15) (k 6 10 0x65ccc2a79b558b73feb7274ac2f5ae535ff2f1454e4ff95a5e30c30eb68b286bb2869ccac30e931b939154241b4835298b39be93b46c7fcbc5aa5f4923f3d2365164f3913954a125acc6e6e7))))) (br 138 (br 90 (k 7 11 0x119081404a0906b22f68a504d1204d2eb10a216ba2146d96890ba53a10b012051a2ac90a355ab91724dc5da69215691f4e85cd74a0d0e5ac302e90a4d196023a4655b5a2a50b768842ae424e5da690a95a4823d6e6591f4bde74d08d9697a858c92d2744ba35d291) (br 86 (br 84 (k 5 7 0x142c35e418795348a1ac821ce35184cf46188b30edb01) (k 7 12 0x117344a1a6e8b2869e8ff9b92f1973b68893d7c93a3f2d8b85c9fc349e54e44c62cdc345113c90b3d84a8c21d3526e9a88ba19fcb73691722cc342b1c809a290868b5c68bad090f31164f856be2e450c24da18668a1c619a27545e93430d1564aa348d15ca13273f8b91bc50a3ec329d095b8889a2551a40d33550c258a9d)) (br 94 (k 7 11 0x97a72a317252bcc22cc242952cb137628d15d42a54b119ed741d695d25018b8a10e2c52551618a4aa8da25525eba830a7491a6a720cb508a54a93f5ccf47fc062e2dc75a26a36888f1d689a8c50e5e9bb2c89bcd166b17223d4380848c4ceb13a51ae69244e331b) (br 78 (br 164 (k 6 10 0x50435ebaac90134511b695448c877f9177589bc45874508fa54a161917142c35d97716556204d73fcc3539a4142d524ee9186b737919639170a12556ec38fa44888a1445d2b9) (br 65 (k 6 9 0x3450108fa32bb97a72a32f28f9378088f28e7b110b922250b167a15727234a9808c350632f325e9b9a225d4e49e2ee9) (br 98 (k 6 9 0x1192322233d47eda5f102909a227ad54e5431317e284a33a51155cdc14339b68d23ac88b0e8a84a542dce99094d4f622b9) (k 7 10 0x101508eb44868db52a550c3508c34492a690a72260268a949d94179ae44f62214f4335c53ba6022e5a212e55212619a4b9508651d2a711142ae450e022fdd2504918ca249a909ae8911727f9ea842b5f16d688a6bcc47c4426b56020b9b4cb4489734d1a3454e5d24d5411744594e68d3453ba6321425c8a12e51a254a13fbcc50add111d65b97e5cba67a6d)))) (br 82 (k 7 12 0x74cdc68a831910a74845c66ba14f439e68b246a2c5eda8d1a2187014649a153014652b2d0855d91722d46548a32eca9ae83f8d328cc237c5c47e23093445da2cd619743197393a43463e50e471108b5dbcd2e3cc549ec54a15873d) (k 6 10 0x194a910a489534d050d0edb2d1723a8a926848aa4bb3d0eb21d6e5d9728d14220a8a84972172bb1a6ab28ca91769a2b284aa428d2a1a45c9153550888c25526d9e845a124fa5c8b91f84a8d1ac5)))))) (br 154 (br 90 (k 5 9 0x11ecb424eb20e84b0c3cd1a4e9d6618a0a42e934484cc489c04fad51d661a132d) (k 7 14 0x88d7d230c3a2a623e856c4cf242c84222c33695a22256ddc2526290a726d2155d3eaa415a7d90879c4c26e8961c468a29503444b6a93139ca74223379093b445393ce4e15b3b91c2496879216422be9bc443cca0e354d2c91a2ed4f13055d3e6e91a832112389ce52d4e91311644d86c52233d11161cc55213a51976d128291cc612d5)) (br 158 (br 106 (k 7 11 0x2951151cb4446722e450a94519771141e5a852721428d1f6422845d07a731768d046c5cc342c450796a444dd2388844e232311199a0e62cdd4190850a63130a542a3f119c93114291294528a542c4461c1e5a9d13190891295318893124739899392a331123214b62ea9) (br 98 (k 7 11 0x5d98622227119ca7408f65c643e88f9b5191876152c46a21ae4ce63119caa47f9d62a58628c8520e88a757222f199884eb0d17a2842aa483828e357388a74fb211112226591189cc527161b58a922ea3a8c7ebe47c184a92edd4938cb8fd8422ea999a4311a0855a772149c9da7265c7e6f09) (k 6 7 0x41d4520e2e6ea4468a850e62ecf2445394e8d1242398b31742a544e62e5060e164a7a8a853ce22a5))) (br 150 (br 90 (k 7 12 0x3a5012468bb4c4ee0e84bbc2ccfe2acb34b96f2714d4bc641f5fe4659311b5ba5c8caec465318bc9dd6214d326280bbc59957275c88dcc50110b19529644269e2ec8ba95099d83ea945dae64e24e5dcc45359674c6501425d64c5012a2a6c65fe8d09dae5038d9492365450a588adb8cc62e1518bbacc33fe335d28e9da32197197f8a52e4ff819274ee0e24ed124693cc61343) (br 94 (k 6 10 0x8ca2c7d172568b91a2ad2027db2a144e8f246468a33432327348919202851e483a76ca2e45ca14a4a46ea952323e875254855c9d6465ff4504ee156d68854c449da9f1b808a2c4632a5) (k 7 10 0x2e448972952b42752a5684ea54ad74de43a8da2853a548bb2a4426b69ba749a27484aa55b310c38389112b7f842adcab2edd661a762f49098c264609d849e7311e63cd1b2b8b8989d717424a9a0684d7484d0e3f6d))) (k 7 13 0x8bad537a88b1c7d414de13310a923e9d8ba6e4c61339226316c28085a9f68321090b142466290a134d3689093184b4c12ecb98ad4fa0cb8bad51148498c251a123a48499438124539898a18dcc43166e91c8449e02988c325eae921c68b6c2186bbdf44dd8a404fb8d2c87d42c442db1315737628c598c253b45))))))) (br 128 (br 134 (br 84 (k 7 10 0x4b5e6ff2f42cc599d65b350ff4d662849355353a5ec54899fe6b8e712ecb61ad42d52e3487facc79a5cfa12ba08b556d1596bce12950e2504ff39cf3848798f3ce9c453d4379d841feb630e62b4c465a11ba08f3c49c44be82995362aa5) (br 78 (k 7 13 0x4445dd34444ba2ed03a6db44ca228d0ff9f903988a6bfcc30df6d2352e7505b9f62625e122fcb72edfe25d86550f36b93161ad44452e5ea9a4752d23ab5c48a69ec8ea9a8911b8ea9a972aa544c50e4c5863ce1244488a5d3f96cd4978c38b897b0cd77994d7fc54888c3223353f830a2a84d34e91434d68b11469151d288d1488cb64e13317445dea5) (br 138 (k 6 9 0x30dd2a0a7649c31eb6c397b9c29f2d9aa36958d730e5ef3098d0ca0a629dcd45ac9d4a196b561c5c50d2751893a956aff) (k 7 11 0x950fa4468299a9434daa1a71d1de519a7454a83fd2ed51ae953cc84468c70e6a325d5a24ea30e663976a69ecb31e6974a8a1a4ea30f32aaed4b091662873b49d2e4fd311e6978996f2ec73a5b270f396a5dfe40c9749dae1265dcc4b30f3738f39690f65a5d86263433bc9ec9c81a4e3bd27659e709097659e61c6c24c92774d1412ef338cb54ab5)))) (br 142 (br 78 (br 132 (k 4 6 0xa50aa5b87f2ded6d51155bd3496a063be7707) (br 144 (k 6 10 0x32cd541c7f91a3acc3236f610aff30f1210a63c54b5b6adc41daa4be2a4bd072a91b270a761bbc48e0e2f65f35) (k 7 12 0x25c5ec9c6a9032f6375d0855e8d1964851bcc7698bd12a5e9bc85186c75b83792a2167abd9386ba7ca0a6f074bc61c466b151de0c35686d3ed74328a13a55b490c3b48c3c0a54aa1953d46a3230d6132c8a9d7112bf2f9ad145a877ab4a24569a4cc56ad67640c61bbd565053314a5a80b6d1165aa557b2d))) (br 132 (k 5 10 0x3acad2949da6e95ab652a461b515296d6d51036ad34a9875adcadaae7e9ba4640c5abbe7707) (br 90 (k 7 14 0xc356c5a57aa53ac35c7d296d2224a5ada4611e6bcfc4fa0715b5b541f7214548a923466a249e8b8322b5f4c859c9e5229465b0e2e3bca53acd79d8eb1464ca94d75ecbc2153e4988524ccb14b0355881c55214c851e072d4865225b033be7613ed72957b0712b45ceba89034ac52c5e4e294eb77877a56eb30d6f1b) (k 7 11 0x7926ea3246bb09a92a97698d3518f242ab45953542af43c9292ad4f0a255ccd0a29e99a157a4cc2b52a4bca0c1e6a7952cb45d88b27d462e475a5c55a2ea31173f96ec75685ca8c69b1c2dd8e2e546611d65d98e2e546855e863a54bd235271453ad76283511e4615191163cd54b15)))) (br 150 (br 94 (k 6 11 0xe714a0ff51a147fa74df33075cd6da1e6c0cf47fdb4d222315215721fca9153414cd4a8b05c9ce79a8d0a2e4a54eb44444bb31d0a0d7baa1535295527d091c4ceb3fcfa4656d08f38cf4799f54ab5) (k 7 11 0x1870f13174c4c9094395bfc2530956a5e27c94c3dd24ecab27655a160e216372311e9f85967e8f849fe2cd8625c856b8b32da852273f1672b52bcc2ecab2e5160a14c56ec7618b968891d36122e54f12375972d11355498ec3043986f39a89fbce9b09568a95042cde69e92a4d55b0930c61a76738ad91b454a25e8dc8cff13552bcd6b15)) (br 154 (br 94 (k 6 9 0x3e87d52879c4d175ad446b8eb1d78134879b5cebac8f30e24a9545a8c21f68f4f5526b2b54b1510f27cfa6b9d721) (br 138 (k 7 12 0x61ad45a898c4552a50c32133d5a8cb4ed111664453e32c8bc45533d529b430d7630d6a0a94ad343c86554db410abb2d53e44566445533d52a343ad1387913167274bc2d58717af843b9e6e4ec61b9c44d8e54a8646ad0a9799ce61843d971748c54bcc61c4473a462a5e629ca89ba46c335c30ca922265a6923b6888a7cd19ea96f6152f3898f3445569d) (k 6 9 0x10f4445062ec327e98c4c2267d5454a6b986b51ae61c8429abb3e8b546861ad452a8d5a18689897294ee5598c26a34818ee559fd3b09))) (br 138 (br 94 (k 7 11 0x13a2150eff35ca689e9250a4e8ebca9a4264ad759236bd6410e3f9b497a15461b4856384ad34aeb62b48c34110b3d4eae43fa32548519766d2a44cad49518eada891748c95a083fd0c8d95b272a31911b47aa67aa5) (br 78 (br 85 (k 3 3 0x45d031e6a9) (br 137 (k 3 4 0xa0bcc90bfc79a9b23) (br 189 (k 5 9 0x5ba4e6194b1729aff10331e622831793c4498a4295bcc5b692a085914a853ce7a276854469b23) (br 46 (k 6 11 0x88ab47fb4c3acc34fadc31d0956a4e3fda6505235be241a8849b4d1568a6e05094a954848a54252145852c44e72153e426068d1e64f491d36da53612528ff3cd1198aa47fa464ade719) (k 7 12 0x206810854251a698e790a068b0fe69b4473b1ca0a9aa918e16b2727d0331c8a2131740884c9da2214c73ce4229a85246c73cd5231c3cc79c9cfe4851a69a2c56a4e40d6e698ad49ca0adcd3c491746a044292179aa45395))))) (br 86 (k 6 10 0x10925e46917a193793a8c2357261ad47589bc8ca6cbd11223433f9235bb1c48dd6445235c9117fb4c61897bfc91bac5365ec3b68f30f39da2f711d661c466253612a9) (k 7 11 0x32ae45cd344f8bb3d0a34587390abb4fa34988cb5c8c32e67a30c8190ab946ad44ad433f9238c84cdf4889955246423c9a4aafa32aa4ba5c43ca543556ad11ce3490a45e22196711ce991318bc4488a149a11ecb22f112eaa67a45c8186d28c9ead62f710bb28cda3ca54a68a69350a27b1788aa51aa5)))) (k 7 10 0x29421473a7e2e4bddf3115d2b663210fa25d5a55c8bd0d1b09127ada424861249cd348488a7cef98a742524ee6317848ff0ef65c3c34cbb9dc8e434d0bb428974c468a94a19de1fe7d24731c48c346c853a246838852052eb90ef27e42409a27d0b25a55168a956b3d)))))) (br 132 (br 106 (br 134 (br 75 (k 7 12 0x18a39d1f4792b206ab2eefe0bb8bcb4e7ad9c49a847e675f43e9a21e8223f2945e861dc8f2bf1f2fe76cb2be18643d4ca35b9396293345d2b9a88769a0c30d963fd419d93b73a9c2c4de5184b6c3213c893cb494ae6504ded328d222c49112db0c855295) (br 82 (k 6 10 0x8b07b58a7c4c61e25522bb0776586b23c77898b12448d1633534d064aa8c22eab478fea90713462a0fe8f29e524c562b5) (k 7 13 0x93a8cb50f3499ce65aa423d562ad0349d6a1f6d715281a447351cfc939e62c63a286cb40d1f94985134753152916a6f35c89a8e621ceb730c61a0629e4eb521e969cebb1036b8e648a8e7e7b26a146a92d5a2132264daa30ff51aa4b598851a341c4fe20546a92d6824c453b44c50a0cc5527148c541dd6a2accb548775d8b52ede62ee3b07))) (br 152 (k 7 11 0x4b49a9f475ab41f4ad659154d62273869abaad2bac5968ad316428b0a34ad3f4865a4ad4d4b49fcd55aa911f39c8890a73c554d0e7568519b55d2a58b2d8b856cb64231473ab66a9f03aaa55a26e20c45174e8a7544c52dc5daba8da285a826d44b6ca5528d1f4ab87d88a766a32d1f3ec8fcdc8fc8e9a0ee419348a93aad15388a468bdb49b91141b165ad1) (br 104 (br 182 (k 5 8 0xa956ca49ba574513794a474d0f2176851e53a3e8e74451b351ae207434fe0e35e6e45e572d) (k 7 10 0x4e4c6951be891d0ebb4517d4e91132d5b3515f949298f91f91d343897223ecb569372471f4a9134dd8b2d19d56923ae88fd7c9191fafadc48a572722294d0c4aefeada6ec59692348491a2f2d29e40e7e4de3f29a6d84576522b49da29110fecb0a7c6917bea766a2531f3ed3748e9b85)) (k 7 11 0x4dd2b24240e234512981a434d1ae20494c863e1a7219b89d95cb447d21a692116f2b8e86b47cb722e95c9d439695d1d69522a83c0c4fa064acaedab923a9a92b4d49ae44822569527d03041d3fa09b65aa9388954ad035c891c5d2b4843ae2e91921839119b91748e572d06ba56564de431db091d45c476c247562476a32b16227d1788cd6f2c5)))) (br 138 (k 7 13 0x9dce44ed6e4dc31aa73b65bfc4b5435696e39d971722e10e34d4c9f9d89f9ba4e57d378f849e9a9ca6aad4b496cc44b62e1b55f8fcf54a4b49da6f3d6292d0c33fcd498aa4c5263274ec449493747cade1473db6725356e47e2323) (k 7 11 0x32c2c5971709da7e0e2456f2309746a4e2cd22529aef32ca9d8bb4e62e15a8d15aa55649cd96462d67b1e68b262a1aec4fcee222731728e8ba76f314a598ef98c467a41d17166274bb61bccc69ae22e9f51c466ac50cb9a93f9d85aadc2d66252b2dfe2dc2d52e21c87a5c8f52b2e2e15335119a28ad9aa742cb474d65a9db1453a264e94644ccb54a94aca6aa692e5dad5e70d))) (br 134 (br 106 (br 90 (k 7 13 0x14912b9f92f8da67410c39fa6693ca42673d4a5964ad1b49dcf3126212b7f858cfe774124f291ce4a59731529276b8a0c7ca0a62cb61d741a29194868a94a1a468214a48b9c9314a61922cb98c54246c2a484be76a53fcc335e8215249d2e9113bb699689a96522c28d92261c5c44a2665bfe632d1ae618a73a493b45221273dcfd312830727a94a5cfb21) (br 84 (br 82 (k 6 11 0x3fc9fced11162c2cc449d0f3b997291351071fa08499964d98c54459a2618c5266459a261d6cb0c1e22344c394a632d13232cee44cd62c5061b5a21dc3fa0c36a3cca2c4295e426d852b39) (br 72 (k 7 10 0x23e94a9a7b162174f6314db3114230d034aa5c4c5ce4fc7fa5c6bc1e8253498d948f9546d87c844a6c2798c3ad8c3156971a26d9f87550cf32c66225ec383cb465a0639c30cca3a850d04ba36e348623cc51c446a85e64846b8e789d063f15) (k 7 11 0x36cc479c54499e624d4e1f72f4f91155b5c439414e44be04aa25d6d348bb32c5da9c991628b98bfc43c6b9252e2841ec93330e2689b427f2da0a524ce7241b6897c3c8792990906b244488ce52134933504fb1970f4b662c3))) (k 7 11 0x5293ec549c2ed8a2049527d6ea312ec688926697ba8b72acaad314a296b62967e116a55d88d2dc4c56245d56d31fe458a0cfd318b9a261aed232d1328e8fa4c5463fda61fe973c8c550d2707fcb50f62a8c476829990725d4ed348c84528f239ccb488ff29468913409e435e624c54a6d18a5ba45463fda715))) (br 104 (br 127 (k 6 11 0x1152448a98abb18a49d859c889906bb15ac314acb24e8c8de465e6a7a28cb8aa7422321628cb13b32f0b395289d2b62aa908b539665d9e60fabb0fa7b5b86922d5a1233108c9b48347a9596b5) (br 139 (k 6 9 0x314b522ac296a2b6b329c24e5ecb93854ce4a0c552d9da9418b2d4555223e992b4cb4eb0c2d4a5968a59c865977414e68b13) (k 7 11 0x4ed2909997a4e12d2a62b39237319da949893b48851ce4cb43854d054b13094ab552264ad4eb0c9ca6214aa908396a3e22d969d6193557d1912bb68c54d6b72d6b85aadcc516b3521ea989bcc22661b1461aca8da4e29ab49b4552629db2b5d9c8949744fac53d96a95521f4898bd6598e53a942b58a2266a0fe9952b0d3b11))) (br 90 (k 6 8 0x232d744c1769525e5ac3094c9d22585415291b29ea2cbc94c9d86e712e2c54a12e30d04b16192d45523171295892d489199084fadc3ea8a90c64a6ad296d0e82ff) (k 7 11 0x2542565a7912a52c54698389b4949572a46493a8cd3a2a2a1f48ca9c9691f3fc9f8cb0c1ed6ec70e25ba8c1f63a8bb4d2a91097969133fc2c5fe474db3f10614eff44caa890777f845bfcea97a29195255d4b4a6a3b3904b9f56e8c89796d94488489f48e9b67e44858bfd2f454a9178a919177270a75d9569ca2a910d39cac54a9d)))) (br 116 (br 142 (br 138 (k 7 10 0x18b4918a14a54a49024a93526b394a430d5b49c8a844c9569d855cd5662653b1229d63c444e8d34d5161f7350a5245462453b174f8a50c342b15662dc8516e9d63cc44d5164f824d726bb4d5a3ac63add274e8cb30c42ae442a458b21) (br 144 (k 6 11 0xbb49c4a52ab74d425d164f89da289d4a84aa756e5164e4f66aad075a752a938eb35e6abd12e51830d3ebb28d0a2267d17aeb2e53a0fb4f8e721566994ec7d9aa9ec5d22c5) (k 7 11 0x13d52622bd31c1f72b4aa929115a6287da3317588ad29542464c59888ba94c548850af4368914492e52c5d3b3910f44e2e13e7fcacb3156699463c8d54893b17629292ac98c5c791318ba755a2227914288a757b2d))) (br 138 (br 78 (k 6 8 0x2944869af3242738c779cbc49d16688a5818489b497bad8f110c77d85dbacd723e91295a3231e6445310a3889b4975c93d10fa99aa4fd25d609f9ec44913454b17) (br 86 (k 7 9 0x5bc5c9189f8b9236b8971e427da2855284592a40c5d72d304fcee22276a5739e6107311a693ae498a3eeb8ba8c5c8eb2e4fe222755356e11ad711f8ba22eb2e4c21fc8d42b1c2e62e9a9662e58e688a2b0c94ae6421865cc5e62b5) (br 70 (k 6 9 0x27c6989151b142cda61318bacd4648a945c94a308b913ea50793ac44906c38b90662909315f53d52459c8522b5) (k 7 12 0x3ab91864a572b5172c51426885dcbd3b5c459cd5299893150e22a5048a8d8a173215a8b8a4430e2e91b444f9871152888922a50d18f9e63acc38bad4bb4d0ba1226d6289aacc2226d9aa7c48b454a27cb314ad11724893598a4239d66294916893430a421ce30cb94f96717988a5689b56b3d05d50861a5c619a69f2ac2e62ea3628524ba951725252351122d14c56b2d)))) (br 140 (k 6 9 0x444e7111ada0c68a7e90cdc2f62ecb0bd5acd42ac7fa8d0a11b17488d1157174e86ba757a26b1313f43dd661c5c59a52484908acb0a629097d2fa6bfd6b2d) (br 144 (br 150 (k 6 10 0x15aa3235434d45d93ab711748b4c5ba6abd29e9d9036b9864d4d312e61922b78984ad2ab77fad4a693b8898645d077585da1cb72464fe2e970ab8ba7e261865ad9445d3a47d6b4d4448fd05fec5) (k 7 11 0x5c8838f389a7430ad4fb4148c65a3f0f262759133af1a14387bad31ae90343e9a31475a7f3748d5b452462354334e1e3ad2388a0e17265bfca0873ae61e7dc5c2ec975cc458b3d1d644e8a9889ba47135e81f52e438bb21cc34fc4d8b35)) (k 5 8 0x49d036aa748b89d68a6a172a30a32562e911a29d629350b951a143ae8a5ca757b2d))))) (br 158 (br 81 (k 5 8 0x22c5488abec8b4fcd41dd0e22a5d96e9f9da52d112e8a8ad22c95344a9528ab2ddd717) (br 107 (k 4 8 0x2ac4a49f29e6252a424c66aa9) (k 7 12 0x242910c5909a2bb0d1968ef9c88ea5ceb90a747f9d648877a6ac53454aa91224e8c59085c9234909162c85354f891275de1d652a75a22949154869a14316429110656916778eb295a29d1fe758d152922a903e346993a44ceb21e75cc41fd8aa511a9154862a7443ceb9894aa9688b090ac5287152872311fa8a86eb9084b58abba9454c8c50d1f61baddf73))) (br 150 (k 7 10 0x11722e61cd477ae435c75d0d4f8389f89851b5e6ed11de30d033bd176285dc1d3744da379152758345135b3aca0c8e26344619a2970c368d6e6e30c5db460f61062a155d21e4554256aa62e1629d162a90bb028bb268c362a15a331) (br 142 (k 5 8 0x2744e98c83c0cef13a1314ece5de4ce064dc9b98653d2642ab1154853e3ee0629ddf3b) (br 154 (k 6 9 0x4fa4254a34116a334e2a0eb2adb53154ab4939a2989312627d296261de45ae287112ab2627da1f176183eaec3eec2ad52456a2a54cc5d69d) (k 7 10 0xd3b69f491c844a91a91123688485d6ad14a21d1761b46c212744d6d232467dbae9207daea7c9398ad11a247c68db55d44bbe629d0655c8aecc48b2a52140d1a1469f13134cb28b23e3491f45e62a9568b6d244298a56916285520552eaa4c568cc53b15))))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000000008020010000000000000000000000000,0x105f041000000000000000000000000) :=
 (br 122 (br 138 (br 145 (k 7 12 0x1112238d0c388a02850595dc85a49418f80db5d54c451b3a67a504aea02a911e8d96ebba1c5c5a9112c829cfb4f91711bb85a8b52ce3422e2377a9888e34a1dde2e2234145e3ebd0b75d9f64e4e99dcfc286a14055a42484a7d1f4fd6e5765f2b) (br 136 (k 7 13 0x10b2712e0fb428d68d046a666297a7c50e5e93a2c50e522b54d93a55465353d11e4f91647d2a8d5d84194a4ac7d2f262574afc7cafcbe7aa69b4524eaa6ab4a4a9a2a32f47e7a8d54c5c8b943524afc5c8b9671a25f17bb88b9f7538faf48fa625455757e8650d1f4c47da7737a99432633b29ea1cbeba46d3b1ce61cde92c7) (br 142 (k 6 13 0x29eadc5d033798e4ee3f41282cb16ba494298ba44ee524de02524c52dc31e2e31e935f98c6c4de52544a331e02576632f05b98aa3818a726e8fd057a186b70fb5b9fd8f39) (br 127 (k 6 9 0x4ed37202bb92d42a3e4b52965d343d93156845a8ca965d0c23f7153d324a54e6192da0ce48089dcc4a1d061a4ee7e506072f) (br 139 (k 7 11 0x10125a94a3f411529493b9690f95941a6b2c4a52250873a5b3b23f3f256459673da889ea44afd5e62e925298a1e2b731af88faec94b2e834312da8a0214f93945afdc4a19ce96943afd66622879b292e712da7b0e531b0b529ac7a88afd654d8095143d5f2bf599892d9489918f3b14e31546cb3ae832f) (k 6 10 0x18ee946c2caa931d5a9697b3926e9593fbaaae4ae724ae372908faf52d9cd044ed8e2835b458c7ae8bd276c7a98a08bd45d6d3b9f853aa494ad6572f)))))) (br 132 (br 136 (k 7 11 0x2aaec4ec48d0d31a688791f4a4438d23f739eaa498a9a13443d526d9e95729d5a10f9eaa49546a8c54a5234c5355675a76a9276bb8f93793bbc0553e85546aec69c422aaa4a18a52ce9ea38b84bc5e262834f1df3793cd42522ea569a5349ac5c52ca453cc55a262a93bc4ee533514a59c5d1ac7) (br 156 (k 5 7 0x4fe1a912568cc149498e4ee7e294ad9ab9c5683ad6e2855aa99fa6b23) (br 101 (k 6 11 0x4789114e47ad447a8c5f9774c51ea952899d3543152d5266a6893a1d04c34b89ea5698bbd0f27699a3dd71725657e1a8292d282973ae2f29276152a50aa54a5e2e50e6ae7) (br 161 (k 6 10 0x2a45fa8c38a025c8a94aaec415167589748c91966758e6da4eeae39c1d75754a7f233d8c795ab44a95273859c7e0a4acbb8b89fcae46b7) (k 7 10 0x1414bcec98bac4ee3f0523ecb8eb56875e5cad9fc8c96a061f4ad16e4fd532d8b898a83172624ee7f2986886a06d310a81a8c8693f969519a95d4b662a9ab91f414b493fb08eba28973ae6b171d645e7f29b584fd5234e1b2926b2310f2452e52893cc455a7697295462a3354a531549311531f75c5e9ad5))))) (br 150 (br 84 (k 7 12 0x14346cb0a3630daaa5236b32c28fa2f3f17f66e274d1aa8dc8c4bca6b2e1e8992b48e370127e0b35b99717a6c6458423729b0d3d163fc63ae28121e63a8463d45873913b23f4d7f8b8d84d508d30cb165d345642c51a51d361e81c6e2e0a3a6c5d1f828d51de80c6e4731) (br 90 (k 7 12 0x91cc52924645e32204c794a0a7f929113414c6064a51f46523a1adc4c62e3bc49e630d40ec22630da187fc0c47a5216367316825449198c5e9acb13b8688cc0c4651fa6cac9fc35fe91898ab294a14504da2367a91a5c36c0c59c9e2ee914128261ae9191df0142a4e81cbc2a3598ba3248e02176244972ee1e81c5c57e931d1df2398897c0e531b) (br 72 (k 7 12 0x5d9bcb131c4a6c2a8a627d206354cb89a1e2d2d5868bb0c281a8ccb45913434cb3ed04599562dc21c869bd4acb21a94c6d7621a4292a5508b5f9668d1d2c51d297c642f8813089f298deb751881ba51b2dd8f1703ea548164d0a28d2e3151931e0733) (br 60 (k 7 10 0x14130c74c5c9c8529c4b1a08a565898c3e3674aec5293e479d222cc345d5ac720663898c0c6199875a04b14c4294e240962450eb409629894c46d66618b83160b2f10ee724eff2063f8a7c0e6a6291b93c5d16a3) (k 6 10 0x39d23405033fd0518e3fe1e8d8ff898b32ecc73ed3c51dd232d1b5d92f1ff291ff311d69fa62e951874e04ada635163c5c69898c0d462635140c73a2f8163ccc3bd764158ec3))))) (br 156 (br 84 (br 62 (k 6 10 0x24461cc4a8a4673c6c465fe9188582adca8a62cb0a7d346348642a3f5d7789e95dc690d1f868a697a712cb192866b1126a86aa24a5423fd059884a5de1b61a9a9c489a8622ad) (k 7 12 0x1110ff8c829e33518287526b518881d662991114aa9c18a715262231662c3a691102dbb8c342c167a6d0ea4c4da41461aee1866d9aa3f11628912844b89b114a8c31314c9617d931619b44f6235d52c3423d3210d614d5162226b9432353af49183aa861a48c48ec2815447d986a19488fbfd234166221b8d3143bd2e44dd6919c463a5e39d4f4ce4e91d2486cc44592961a8622ad)) (br 66 (k 7 11 0x1670f21e2450fb5a6489a1f4f16e59bec77ccc2acb74f966167354ac5ad3299bbd2e166fb48bac828ef889112225da68ef9e8599df0f166eb8e8a1206779b41d69f88943352523be7a953eaec568889348b3ed66534ad2c250ab249c7606a322629b1b828eb4c4618bb4d1f63bd16ad88852984a6a7682d4428a9a9da2481ca63ac7) (k 7 12 0x40d3d1134caf4499aa27c6abfd4624ed55dc34529aa3e911232a7b5888d348cc750da08bd9990d2068693d4354f6b23a4be1b4121b33b087d21a435034cdac77ccf1a4308cd345dc76061771d778ab2dca314a1b5aa1dcfabb868cb2dca0aeceb14a75a8d7a6f27e4cdde476065042cd46994ce1b1f20a2f6223a4a32de3ac7))) (br 84 (br 168 (br 148 (k 5 7 0xb350db452af495a2e9fa625249559ab44adfe0c35b99697c662f4d) (br 140 (k 5 7 0x105267110615a94f4d22222eb74469a7d111b691126297c5e9a8d14abd) (k 7 11 0x8bcbc12ecb2de2e89a373d0a1cce2e14a758eb978eb8fc5e7a25e93bac82abe93ace9222f5b0afdde7a5ea94ada9243d5f9ebac4155a2bf2f47d1b9eacc6191f9993d43cbb9635f8bd366b1115a3eeba32cd59e8a72d47d2b480d7e9a197430d52b4cbada872f4ae1e4de3e0a4beeba43e7a0b1469470fa6c5e3731))) (br 174 (br 152 (k 7 11 0x2ccb50ef88a949a90f918cb4d54d8b9fe43daa5cc5520271286226d087c5d962b3178d90f4cc87dcc1e5de43e6a55889f44062e50ca33ee1e1e44d0f2751272187923ef70188ab42b4993565e3544c95b5921f4d8b843e5f7d535fe58c58c9c8ccce230d) (k 7 13 0x91c6d3529e25eeba1893cd4b0cce9a1d691cccaf8ad2f64727a4829377604b2166ef5250b2306dc4a932f1df1f2b63edd63ae471b2b6758a4af647339ec444ae7e9ba5e2c31b4448d981889f488af66a44459a4e99c3488af69319)) (k 4 5 0x46ca19176594f8dca44368648e3731))) (br 90 (br 162 (k 7 9 0x59c5c8dc144ad2fa0c349b895a4ecb8b9374adfe5054317ae946e471929a534a1a373db888cbfd232faa6c5eba203170c58bb1aad5769222f711ff4d4161b310ad4a94332ce946d7646d4323645c5cb34b8b3122bd9388f8fb97c5c3ebfe0729) (br 168 (k 7 10 0xad3a48dd245d91d938e99f91da4af48291b8eb1c46e3a32c8caddff2b14a59a0a4bc5bd063a5341fe1e29df75d23b499887ddb42edf74d9482546b5bc7592e9fa6adc62a8698b2c49e9a0e571aeba63317) (br 180 (k 6 9 0x12743493ca444d0d45e662071d4354d93b2c2ba9ecc5298b893cc435ca61b4324e98ba415b494f60240e5223b0d40e631b) (k 7 10 0x91d26362471b9ec0458427c8530ac69a16261a4c644bd03404184da3ebfd238ca3a11774cad3327673a2f2f86d041dca362a0210a594349791765a04428c540a1a490c5a689ec5d23a1881a6517978c70210a81a4f2f17d8bd0c8ba4606f0e8fc6cf331)))) (k 7 12 0x6f2476f2147796686a5c88a1b2720b030b1c5c7d8ba10b293ea569a08ab6d2445e22a69b51a11788ae26d223492567a237192c245e3f115e92747c45d1b88cc61abb22e45c94c0cda45e7a40cb346821a3eb35e862b1a4312e989bcb129a9fc7e1aa32628285dade2e4c622c7))))))) (br 130 (br 155 (br 99 (k 6 9 0x202a510ab52f481a7230e2aad2123ed1b61856d253175aa441dd6187453ae3646cf395c649da0e48e72222931d6b322e5eef1f64c6764451b0b538cbdae8496b56cfb22ab1ab31b618aecbdd735) (br 81 (br 140 (k 5 7 0x45bcc4595675996ff0d74588710e3f3fd672f2363fd569f) (k 7 13 0x915296a36d343454a5acb47ca7e2933b81ab4759febd262454b56b9d643e133502d53f3b3cdae75879ab6122ccbd7f875cbc59bfe860e643c244fb5ceb9a9fc35c759bc81cec5fd1d564e5e640cbd2cdfe22c799feb3439091cc872a697b5cff1091f6848df02529a33b4fb141a32d988911cc8710e4f974ad848ab75898c0c2462a7587998c8455cfdfea9)) (br 84 (br 117 (k 4 8 0x50a1c971dc24cfe4bb2c2b692b32fc3f9aaab) (k 7 12 0x2accb1573b25e56ccbb98fb9f84e67a969745296a7d2429d11b96a7290ab6b208b3bed622ea68757c22d1b4394f2fa7b0c5366218b8d5ce7a31eafb0d9631531465e612d61b4496b15aa1f253a1c22f1eaf97e538fb22d0e4fb0d5b0907f598a140d11539115f8c33582f55aa72fc4cacd16266459dc8ca42a4c45562ac41916bf2628aa9d96ff)) (br 117 (k 5 9 0x1de58a1d865597e9d1075590759996970778feb3839aa91) (br 78 (k 7 11 0x14927c8b2768dbe480af498c0c8489f618d715a9ec244453ec33fcd4569963e5864c443a851122298e5c65a0e88dec88cd5560ceab26484ab4f35fb140c7214ade630c61ccd0a2229f40cbd4c853bfd97190876593b0cb84a1d560c24450a8b1cd86ef) (k 6 10 0xab18641c83a94ad598799bcff559fc22c7f59956d71563549dc6dae23634927152368561a7c5bcc22f4cb8aa06a70ef6a87f465e64ee0e116c38d83bd7252cec90b0d9697)))))) (br 141 (br 142 (k 6 10 0x4beb6a792fa4c053d12b808b50932fbee9245e7a5854f139a7a5f494f58613d4a50a3ca8cc4a7572094bed2a252fb50d253d43522b716a10d48d84b19c92b4344aec258d2642c5) (br 107 (k 5 6 0x13d29f3b2429cb1497a8f19163a3a469dd0c30ec648c5ab0eb229253a7e7735) (br 97 (k 7 10 0x525434f42735b4f71a37e04ada869eddc9e90d4f51f5b90d9a8a4d7d1f8c95f2be8b2cc5296a5dc5e874509ad253dab95b47e6626b5747cafa2c8facd17a1d644a916454b7122975a896b2a7d29486a4486a7a48693595488aa72b7266acaa58f4f) (k 7 10 0x2569ea3e9d2474323e4fc6418df2518f963a862dd8b4f23ea198b3b22e22f5f0fb95cbc24cbe47a7d6e51c2d5272f598978fbafd251963895adc47a7d7eeb0f927e32a789f2329ea572f48d177591f2730d4f48bc0676a5)))) (br 129 (br 107 (k 4 7 0x4ed2147ca1b5495869a9cd528e773926311) (br 82 (k 6 8 0x1194c498a86ad0a9a8e6250ca196d51cc6761ec9f99c448fa8e29b2b7f93347c58a3b318bb2c6291168939868699df4518b39546632f) (br 142 (k 6 10 0x31519232731aa6590d465313e92b39bfc6a9194c67227c516562769298ade5eb923286a624346293f8ca8e722633b4acbb3ec62a8c5c98a9997894d249cc35aa91) (k 7 11 0x27c95a7e45c976322f4f28698cec4e94d276c6a79319da442633b4f93b4ad6e8b9cc4e88fa576123f3156a1c969199c897c7c4565f2b16f434668a25e930b397a1c77aae9e12f8acae7616e97921c6a5a9d09d5bab662b9099d34b39093f94899d363e4fe322333f0b790a728cd365632c54ab465a5eb50ee88972b38b9ab93b2eccba9a7662ff)))) (br 153 (br 156 (k 7 11 0x50d2b29e34d437f852cee3a61c348e94dab91d1df2145e768890f3bd97311678b91d3ad7a476ca0eba8a6317ab855931658bd75c5e233d18b4f9de9792b09786a62d3545437f9171df2148d8617a911dea1a144ba7573490ebc094a3ad1e27ebe9789d2f5df19) (br 75 (k 7 12 0x12b4f51f1091de859d9319692b2ae3e4ac45ef22e66285276959571f5b93b2ac75adc90a3e8722e13d178fb0d974d1865193a28c51a84cb109a68c35293a7754bcc8c996196c33acffa487fc34a3c865a32e3f432762ad720eecb619d70713a1870d45cd19689ec5cd1848ff4243154a5693523ea1c5c438d08fa566a8b8a51ff2d869545291784a8d522b661c364311) (br 84 (k 7 13 0x544889972d2629483e9a32d546233b09d534aa21d461ce7e13a5528c79cfc3463f4d3d85529b1f4664629b314f5f227b1111e5fb2d4b092321f38d4fe7a56c55cfe624851f01c7c94a554fe9e1e68b106ab15a43cfa4eb2eb2c313155a4623f210ab2b0a72a94731243231214b5423bcfcf630d2f11655c454aff22e2638d1549eaf6225763213a56d253b444bd32e42eb) (br 174 (k 6 9 0xc70a52e54663a140eb4aa158e2e54721143536025253d43475c66221aaa123b0121b11968449f291b0c46512b90b9a4a32eb90a745c9d661879dd4a4d3465b549e2e48ca950ab5) (br 66 (k 7 11 0x1111d65115a509eca525ea6ad4232953d94a7ca444a8ff30d6b5111d3ad2b809019e87cab2c33fceba48afab74d446632d14d1d749b6a6a4c475d25de3ae332116d1df4d988eb9ea33091867f861ad4a4a023be629d28e5a21d4f09d98b0c98c74ff2928c94963922eb9082456eb528c8ca761393) (k 5 9 0x48448b1c4891984a8c46535289353d898d7cc50ad37bbc61cd65a3bd19a28a6cc53d466129d)))))) (br 154 (br 97 (k 6 10 0x5d9d74325a4845d9972da1c3c32eb61771112ecba1c5cb58439ed5741cb1b2ea6a1c7c3aeb62731947ebe54c96d0e1e2754947df72f09da4a3e4fc4553eb51d6a94e47dcbd5a2a3311524ed660f23) (br 132 (k 5 8 0x50c446b6a191146465d0d624f539277434fc5c27a58c5d3b659e72b13ba19e723) (br 117 (k 6 8 0x41ca1a928ccbc889194cd7497a324be1e91ad4918598f6499434fc465efb1624f898b375b58cabcae5f17) (k 7 10 0x5ad1454d448889a5693b1527247cde53d1f4388fa1c8f95669a98479468fc447dc1d3e45468c8ca8c7df227269254a1a4695a3f4558cec2b434ca3539f66d8a8ad272d312a3ed5aa3429014c52d1f72121a142ad3f98a8cce53a0b3559154fc1cf310a8a8de798fb4fcbd6ad7)))) (br 67 (br 78 (br 132 (k 5 7 0xb916e549df3116e5492b47ddf3d27247d2b9e9213e662c513319) (br 97 (k 6 8 0x1072321774398a5b1728a54e6296c7c268733acf25dc8c54dd61d7812688b31c75d4ed632cadbacf2515772f) (k 7 13 0xbb1442fc548925cf90993155b8b8a1539f73b0bb32d5b22e2e7dcc431c6622497349627cd3c2c68a18a4b61b111df019d8fb1f296a2a4d61662a51076992162a32d716b4c82ee5f217d92b4f4ad9de3bd97314662eeb0b953d1622c7b3548fa7d3248490e8c95bcc6f538a31a6cb10a8fb5442a3e9f23254ac62eff))) (br 84 (k 7 11 0xcd51077a2f11628994a9a33b0fb25e8fb545d956c5b988fb14459f6adac8fb2ac7d9cc8ba7b0c164859e8c5132953693d294c55cc553e8429e48ba3d5a284ad5ebac53cfa15ab32dc6b2eda23549f10a7b4c8ad15b0115a5f0aa95458bb2468b53bfc0d2c51194f6e62aa54da18b113ccfa47d2b31453cc43be3e3ae2e95cf55b09) (br 72 (k 7 10 0x2948a9a242632950ee8aa72c51a2529744552a344a528a68a12952e869a54c536cf49e8d152884cf5493452a30cd10f45d9466d62cb4628ff4a86d12f88d152d52c343ad664f8eb2e48bce5461d72f5b8fb0cc759f69f1f67b88890a2a993ee0ebd) (br 132 (k 6 8 0xfab9106464daa50c736a545b4fa1e46d9e97d4548a9846d1e65ac512d9ea56638369fc36b1546ad) (br 66 (k 6 9 0x2658e51add193bc1767a0e2a5254da0e25ccf4955e87f2dd5b15232a685da547ca967a1ff195e8c728d5b39069b46a6205de4c62e2b50114ad13685cc5cd130e9230e0f2d) (k 7 12 0x35c8b0ad75a5c5ad297596b4a5fea318a75986bb1120ff34a5456a2499b68bd132eb30e8a14663ab66218f53263174ac330c7a9a567b14e9f3e54a2e4c5156a511f5198ebd30c54568eb2e57a0c58ba8cc713962aee5a17a2f4a50d15697b433f96e2cc8b62a8c2949962aec2967a1733d5eb4e2a79)))))) (br 68 (br 78 (br 140 (k 5 7 0x9195a63451231522a4b8cb2f532565451f73142c845e8cb4c8a1428853ce2339) (k 7 11 0x22230d5b80a63150d665a5c5c987390ad0deb9a492b4b6023fe1a3e48b9f69f98b4c1f7494053175842a7d861f69527d72b705ac0488a434916b31758b727d724454a2ec854e586ef056cb51598886cb6221965d19699196ad17311909214746194b1718648d211231db08b49697a509bc61bce72c5)) (br 90 (k 7 12 0x1234ec476a2a2cbc51cb42dce26a85b946713549930d747996e23cb70869a6a932bb1196b92d4789130d6e4bd291a3310c35bc843bd1e2acfe286eb30d6f2dc997625a4d254499f6ba8511d83a461d707989239491d9592b65835d573f4c43fe8b2b8f94522f5119679c86762867f314ef1d661ade5a970c3a68d12626d968c58e8995e830e93211870111659cc55b15) (k 7 11 0xbd22c9714a56a8c1d697699763acad31546146690b327d46d730c219452c8deeb8a9b46297a56895c5c3558abb1a2a39685257ad30d196a3a1855aa38a9e456890a72ef2dd762f4ad0a5a88ad30cb48c8f998ce5a62945c8da96a3a950d38b9f6ad51a1423d8a23e321698b9f71d5b911355a64b51d1316ac5cfb75825da32d18b1d11d4a93952c354691))) (br 69 (br 151 (k 7 10 0x264a32a2126cb8ea94bb8ef475313983fa4cf3a7ae4314d33d86f498d34ac31642fb4fb5c28cc73d92b49869b5d3eeb029d530f48cd33d8bb378a91fc346b6d34fbfc54d43758a19fd9643c87d0ed65441bd8a8cdcc9caa28ba328ad7caec8eb6c3) (br 149 (k 6 10 0xef0855a90954d0c549261ae9f28493ab8eb35cffa48ef2a4d396b546b862c569e156a97fbcc5f8a71bca79d6938b9e61ec87d0ca3c65fecb) (k 7 13 0x27b532a7393cc27eb64e6a74727e2d6c33cc54bfe5a3cd4790d0ca8a1a8ca421973922a75c450d9683ad8b59eaed514f33c44b3a9ecb98851eae30d9688cc47598630d9630d31436232dad9397d830daa56d245dc4449986cb2628498721a1c5c2d49db08ff5885cd250a10962cc4a1cf65a15661a75420859ece461d0d5a187310c398c2447aaea1bae2242455bfde723))) (br 73 (br 149 (k 6 12 0x8a9332f3543bcb66985b34e9e50d39b18d54889d152ad39c24699391a7152f869c55f25988cad49d4bae416d8e568a97985392ed313a549cd96a51a6d727ea9a8e11ecb8b9192d4fb45e5eeb) (br 157 (k 7 10 0xa9a7f1510d5b9df1d14a34c63adc53e72ef8e8869dea53ae222e4d73ae424c5438acbc09d4bc8469c5572455ae5147ca631552897244a51435292eb984c7c4f456cc61250c34e2a5f3e465a5d72196f9196b14744c5a72f52856cc497cf5d717) (k 7 12 0x22f3f27abf93f83cbc47ed6f30d39785c9872f1871765847d17699534f23e8cb5d562ba2a48ac656a2335f43d872f0afc451d4be7a152ad1c6624be331775d4c4bc274e651c5d97432a6a1931223398b921514a2cfc5167f6b0a9759a75329ea2d0e5e30e3efb))) (br 75 (br 143 (k 6 12 0x61c457630cd755813a2ec365d4c61957230c35d91765d0c2f8d53cc6f7f8f36bcac488cb528a6aba9fc249fc5488d145693b215c88aa42b9294be1e6a1c55230f66a9634fd35fe454a1c85af3b) (br 157 (k 7 13 0x1290d198869e2cb5d6d4f86c84a38b5b545cadcf39f8ab0c25cade9f2b10d948ef8ec1c2a55d5396a848d32eda32310a23ca305ca14a15b947610a15b8ef55dadaa43453d6eef9c8b72ad53156b11d651a7e223ad1d039e7dde6f2ad9651d8753e8717) (br 101 (k 5 8 0x30e6296a8e3acab30ea630d21a1c5c528be399d72b) (k 7 13 0x759770f1d72327279cac488eb549174e84e96a588ab3ae2e95b5461c1cf33b848972b51fed11fe4e5d717286c342d24476b63ae8654d471d65dd0e1e3442ed6e83b0e462a6a6ad6d521a5694691ce62e2e4b534447c5c69a72a1ab4759fe4e5423acff42adcf395cb47592151e1e50d210a34c50da9cb62e156c335c8bbae4711)))) (br 148 (br 74 (k 7 12 0x2d448aba730eb5a9217d8c761a121a7233aeba1ff5111d3ad6f211d72d24647c2726851a630dde41c61c8cc7bad6ebb0ef9e87d9869186ce450da241d43a4a33150736187d5dc34cf65bcbcb1246c37f89ccf5d64ad434f612a9) (k 7 11 0x31c528ad29506a10569e485908ad848ad2f62a2f49790d61a9552164712b4b95aa641dead848ad152ff3e9d628cb56b8b52a5530a93dcbc7fc7454ac54a8f1a25483ea156a434d1528759ed1d0de3ac811bc7b5bcbd7a91)) (br 149 (br 121 (k 5 6 0x53c64b70b78a90ab531c3984317e73848bf2ad4aa9) (br 101 (k 5 10 0x3ac2d51e538232a55aa3ca737c5c1bd1e2a54eff1fe5c88f75adc3fcfa5c89d2a54aab) (br 91 (k 7 10 0x14d3542ee869c85dd0d394889ea144ea72a139c24549455357617b2320ca92469d3985b292a6aed22ff1324885f4e85f2cd8eb907f4a85998c73091a492f8ea3c9d9fc7d95a5f9ed0a27309247173ed4248490cbc8bce57aeb) (k 6 9 0x8f5d966274a9539ec539bc2edfe17cb35c8a1202bd758699f7211a7396ba7c5f8bb212d34f869952a49dca153847b4ca955b5450e2a18a9d0854f956d39c84e53f093fd52ad)))) (br 151 (br 117 (k 6 10 0x8a95290c643d96f6b1234560245587988cb8cad49f8a9a864fcbbada7e42fb1194789e9fc7da3d6e087d249619d6c3bd4c98a7b3b4fc5c1fd6e5987d90711106a116641a14549dd3ec3) (br 125 (k 5 7 0x619535129252662a790d45e773918a5b8b35c91d53d861a69f6bc846996f45) (k 7 12 0x43cd31af430918e85753e59b4dae16ab329c9faddfe57d2361d6c5c8a522ec39885bdad5d45cc32c661d4c61c8e3a2cc698bd5e6b61ad9b56e469f7faec3fcc33b8b930d438b87f9bc529ecc3a9b2c3d93e1cd6e538486624862a9f4fdfe09f8ba7e27cbf1541c31546798bb4fbe5720a34fb144fb4dae2eca33fcf30d36397631d463bd4e7b0de418a31ecbb69a7d4b3b))) (br 145 (br 157 (k 6 10 0xf311ebf0ff314d347aec79877d7cff3da9c9c931ab8eb2ee860e743568d3314ef1d65dd0d57889514e60e9f09ca3d576a95788a0eab13d27a737f9094752231d721f7494f477d0dd6b7) (k 7 11 0x274b51fed11af5d2228cc24218e6c311d426ee11ef30c29eaddfe0855498a9f14e418429cd3eb761aec4ff16ad888b4dae4fdfe27421aa44faed86ab27e2735350d3fc989d2d81dd3ec35d89d212a939bec54854a7e860a14fcc53d6a88f29a9ca86968b9aba143be86a12f56e233394c451d5f8bcf622eb)) (br 143 (k 7 12 0x13f27f6b0a921298c45761af3d2433f177abcc48a91598c4498c1d561567f2fd2d11f3165d4c61909a794920f5398a7efb1095d92d65d0c1df4d5753f848d74fc79cc45cbe6424c465c24989f32113152aa6a2344a54fe8a2a6545494fc44a8c1c5496f6b1724858a525a34d0bf4fd0e2b3b) (br 139 (br 150 (k 6 9 0xeb2b45d93d75b5475a1a98c4447b2c27aeb6a847d3d963ad4753d0d29f3188d6c6a91e56d463449f2c51d5b996272a5868454eb4fc4475b567b3b) (k 7 11 0x145b0b2c53d974d14f7d8bd0eb51d24cba994943677392863ed0150e7646673212b6a184e95a85a49572a73950d420bbb095142515abb545dd0c5b8a1315462155b399d853553572daa6d8c5dd1423ca3a9a865d54d9dce46288f2155a2a53b158885fa0c5ba143e87d8494a0df5375a3d9731)) (k 7 11 0x4b4b58d1a4a9e5ad7d61c5b8d33dcfe1a53cd198c8415350c56623cc7daae8514f559f6a11d6bd90861a9f5b9687dc852da18d14b47d8ef558a7ce56f1d9dc1c4b6a67981cceb4fd6c9cd4c5593f2115355c768e4fc61861bac61aed3f2d1474fc86870f))))))))))))))))) tree0))
set_option maxHeartbeats 0 in
private theorem tree2 : ClosedState 218 (0x2000000000000000000000000220010000000000000000000000000,0x222a82000905f041a00000000000000000000000) :=
 (br 159 (br 129 (k 7 10 0x2e6a38b9178391741c5ce2e83a8c83abe9159a7c24e2e47457ca951c5d3ed706ba7d5a51c23c5c4667292b5d46cf1569ba4a2527ca8c94a545aba43ea9a0f5314953b058c92f2c497884a4a7182a4480a6292a5e9d107558a1d26bea38e8a99bc8292d74aac3b60f5f1ea60d624c4a8c960a2449d1253bad5d3730a32add2566a6b1cde2eb7) (br 156 (br 122 (k 5 8 0x1734dd8e7d8afadd4784c6c4a4cf25ec7698c733e6f0b047accee7799e33daf0f) (br 132 (k 6 9 0x4945cc6c87a2e2631720a9ec652542d5c4a45bacb1b82a3aa11175ba0e6a8b14153d286731629e92582a156a41d8e3fd0720a57d0b9ec5d472d) (br 124 (k 5 8 0x779bbfd0b18e85c6c9e892a7b735e925ab9372173d9690b1378ec6c26ecf35d465bd8e9317) (br 118 (k 6 9 0x2370542d0720e85883a0b1920b2542d5c7d8a983921858b52daa93b848702694c483c750b491538ba1e7fa164a60ebd0b7859177f81fa536318f5b2167fd0e0f2d) (br 116 (k 5 10 0x18f1b43c21685a49425ea5b1723a23b492f52d8ba830704f62f05a4bec45d212f5464b56aff) (k 7 12 0x1614c48ec94929254c62e20f252631742d5c2d55a14a9118eb58e892cf42952218f514c56b1d3b816a95589131d1171a51d4a9733d24a42e2ead42d240cac74285b98ec3121a4bec9e8a58e9515751d4f6e6abc5d2230cfb2eb1754a8446eba51c5b18a98aa64a42c98a7a5b2a75f15a5098aa98baf4ae90f618a3cc4b595da9cf62e58d614c64b2d)))))) (br 84 (br 122 (k 5 8 0x12f639094156f1b1a67798f0b43c63856d4998cbd254f97357c3fcdd6f17) (br 94 (k 5 8 0x21721135496430111b92be420f318b94341e42406363ec591c4839f4c52b64b05) (k 7 11 0x92c3d0b1015b98f1b1177ca022031b26e97c6483ca5257684cc6498c944a98a6d12a62bb492ab60a3e492c047c91982a035d20a4c5f23b52580d149aa2e8d8b79490592c250b571aa4a4b2c85da41c94c6c4665e988ed94d5c8dd960aa11514a67a265374a54d4f4da495314853a24a8bc855a2a29bc6497a872120a83ca525768aea6456ad4fb12f90bb60349))) (br 183 (br 66 (k 7 12 0x20298af492a62f52024652f494c22631742d23490f5989318d87acc497c063a3e48bba50192da48c892d24f58bd14a9a8e354ed1df0510b3be0a93b28c721682d14769d57a2168cc5d253ec63b0c7dba50122e85bb693212ca245eb09) (br 57 (k 7 9 0x5bc6c485098d91b4dc46e2f21b9a843b498c162e2b717a288bbe4ed21656d0b8b9dd6a274e940463bb64349092adc8bd153a10574c5d1b5a8d726e51922b731e42bd04bdf71725f0b16e6bc6d6a46e12f5) (k 6 11 0x42c4992f495ea5ec5c1eab723e2e914248ba6e5149290549ad4829db21a48a2a748e8e992ad44d60e7f9da495f28097750e0b215e88d91d161506335d5165e46e4ab5425ea61))) (br 174 (br 132 (k 5 9 0x45d2542d5ca11aa92cb46aa4a284f58da4439b1c6783ba7e1e7f87ac6e2ea3) (br 150 (k 6 10 0x46433c7f99e77ab8ada7ccfa3a6e6bc3c43e5e6ac2c27c82ad67a51ec625e4756e8cbe505ad95b3561717) (k 7 12 0xb17c88ca5ea182a0245c5b9378e8b78c8f98be044063a92a2f69399194bd35494c224abd165499422dd7a73a8a7445df24a4b0afe1b6e319829258090111b8ca0305216202858dd9526355250fb8ba1e3a6163a47cc94c23a49e7704aac60a4c5257ca0285a48f905b1064b0526a45e4ae95e91947456c1c88136d46328ecbc8ea3646c3eeb72f8bcc487898a3b518bc95eab5))) (br 66 (k 7 11 0x2f4f598a531725e4060f1d0e98c92f3562e415172031d20b194ed1441c85e1c83b0ced8e8ff202254a376c1e3217a77e1ced30cd18783e56f2f1f282b542335b76c1c94947b190523307adba62f2d1565b8d72dd223ed17638b716ea31dac7a2917344ed3a882adc911dac761c846a93d838b71d483a3d4623765233570f650d077fcb53b09) (br 132 (k 4 5 0x11b2376513aa11465abd4ad90b3fe872d) (k 7 12 0x98c162e8c8a12f63a2dc7fc75191da82c5e8a9d27a4be3a11da4d6d0b499294757a42d177a87ac651d1ab17a2817b31829f27ac5c83a171db4ad4404ed8396b6a91722ee922f2f23a8c9de68a2f07ad83b60f1d20e7fc644056b0fa1cb43b56e4583b56e3117b1b518bd17ac717aa33c8619f70516eed488d71d2cf050973058b98676add3b21)))))))) (br 155 (br 119 (k 7 11 0x11927256e5a25b5b8dc5c8dc2c32e3a45d1b7cc242852d0a959c955a4b56a25e9ecb57b01212196b15a95245ece27296c2d039791743d1b9ebd42b47fa4a5ae3251e2f639c85ac74b1c5e8a0f22b516add8c81947a1ab69d9084864aad1578590b81adc8b8a9a6dfecb8486796e9d1295ba448ba5c56e0e45e5ea6e045b9296ad744898e4b8911e9434590fadce492c0e5b05) (br 127 (br 75 (k 6 9 0x8bcb42a71796c74116b327277a48f945d4245e5b3d071619162a7498b8b32c6b781c143bab6a98e9b9845ae6a11dc428ef53a48e941d53968b1ce60721) (br 103 (k 6 8 0x2b44e90554b2c275d2ab0e925b930f76327aae1dd1722f9b3fadc7491d495f231e65d4e42414e958e2ea3) (br 67 (k 7 11 0x1fc5897ad315a3a57a2f5a6a320e48844a736351921524b19fd8755ed622aaba148aa844162abd0bd49517425472da990731acc3e5038a9038c818ea63d56c81d064258d5b504632b64686758dac4f5f274d4e2eb720a40c69a09033d9053b56257d41535f2ab) (k 7 11 0x10a2adf228e2e26c9ca2aa35e8ab1329d132a38199c3c85ea6d6a20a9690384a6cab4887b548aabe45aba4b1c15464f22a455f25e882c9458e0b1981d5c5257a1571d7c8a0aaa1dcf22ce536356c4c97b53908b1d24a28e2a9cb4adaa6bd8b9632c6a9c5e067f)))) (br 103 (br 133 (k 6 9 0x2b43e67a03f8ba8e0b391464b60a28e7b2527a31c5e973a4c5e0b1b0994d87aa2c1fc5d461dd6f2f0a18a8d145e72e9) (br 141 (k 7 10 0x17b1d17b0523a25c3321287828f91f70527dec909098e82a50a65c860a2f4571d2977ca2c10a8ac7602848508853a6ba9ad7d1d1f65ad260ac7038adcb0962c51635118aa4c849aba60a34c2858a56d6f8918a51e4274dec658c552527517c8adb2e1317) (k 7 13 0x2731d4244f4a1c156e3d5d3150cb82874d4d3520a9b20aa35e9096890142484a4b0590c3c32e422a3939c84bb2e2a455ea0c5464a949ae6a31192a52ecb828c3b2e124b4a2921a88e996c1432e8a64e5af9426b63e5051eb250935cd465b8a8a8c588e2b782a13390a8cb60a515157acbec613a4e6a6ad9372f163a4addf717))) (br 135 (k 7 11 0x21c85a14998dc5c5687ac5d332f0b18d3c999d1b8ba5eb309a98b05152f50a62fa4e2ea323a4e60a2f44597c6f8589c99ca38baac207292932182a3a11b82acc819da90903948f58eaae8e3b5771176b54d862ae46e92b32ae4b6870385939206e90a8c15d28daccc312661b2e2e97) (br 151 (br 99 (k 7 9 0x2c641636930b1a4e0e7721c8daae439073a52656d6b20683d8c8ba1682c6d6e4f12654e0a2a6938394356e16126a9c5e064550b29301173058d9fc8cabe11982c6d03748b128458d26b3838b522ca4a06b34c87b2378f167031dd6e6f) (br 107 (k 5 8 0x1631bd267d8b7d6d531276382c5c2de5a56e730b22e415671b) (k 7 14 0x2cc909dd030b33b9465ace7870b1858be505b5c5c42acd2642c9cbecee58e066720757166399462cc73236a31663987740d461fb798f2fea9ac703339bc838a34b606484d322f2dad88baaf2db5824d074165a455eb1724a8b96b03b185ebe5051461535b1391edad6349c5e364f23646d535e91b7c8aa8773cc152990839c158f2a74922a56ce69ccb454bd62e54c8bd8e067f))) (br 175 (k 7 11 0x22a4d65ab340c20b1559c5c8188da8c1f1365a84da04955193c9e9037495b5ae0a978badcd70951ec875b840d2e3dade0a20e22a8d8d96f1774b1c838c7096d256f078e90507cb1e0ab78d8b32ac54c9351b5c8390782830d5b1517244cb53974b1c769ea4e6ce4e67a46c4e6c298c74d525ac382881c545ee072d74ade2e7f) (k 6 10 0x10746d6f6b16e8398f0b055c1692126a36b849c1d8e59d21242e917a5d22a3a6428907ad055baa95b31ad67317a5ac71a4ce56f17))))))) (br 151 (br 175 (br 141 (k 5 8 0x3bc41454bd69256e6277c5c44531292fb8b90177adc5251e778efad8828b57ad26fec7) (br 129 (k 6 8 0x23a7d9514e60f5508ed153a5151da88f516f1d43e5a5148ed448bcb6a74912d202a0c547dc456e4558f43) (k 7 13 0x1de54722aea5a2a331a2a2ab1ab705063a1c9cadea6f9153b289ec5e222860ff4950f26851439ac565a23a88cd43b63b491dab7d4caa869a4ccba9d8e73072328888bd2511b591145c5ba98b716ea9c5e8afb2ce55d3e2cc9f8388b126b36b84da1c7aa4cada6256dea7da7e2f0f))) (br 125 (br 156 (k 6 10 0x525225a888d55493c9178d94940c7ca0a7aaa41de927aad6a22cc24dda88c5da76b045c66ea444f52a47aad6a222f6f16da75324274a0a509ea46469c76923d5052c467cd6235b) (br 162 (k 6 9 0x51c222d3b58d3a9c5ca3bfc2d4ee8ba36a9856a74b52a53e0ee9d0ee8baa536cf1034a4bd8e89f2d62e1f27ac5c54c444ec0ea6214a913a4d8829ed4703a1a36b7) (k 7 13 0x22eb5b7929445013d553512223d55222ef55ad7424a8e99e9da8c0c526ba1ae9f45ce65249ea6a526d717131ada8f5d5484fc5cd722eb75ac6c02a57ab70b75edd60a2ceb776d2541b58b2d354108e8675eade0a2dddb49ad96540c2660a252b776d246bcd6a633cd709b20aa38188e40d122f5054fade8721))) (br 135 (br 107 (k 6 8 0x1a2908a94162ea310b54c9e21d162d4ee15b989539ec1454bd62e9b143c1896a98b53782fa4526b3) (k 7 12 0x81866a9acc2a6b383a3c51eb656c952b749b387aaa450d7a7741c7aa0717658688f32d0f3211572190745e5b1515b43a2ed308f7689945dea27b1782a4441d7a3d62e2166741c969dc9a19d26b559907152872627ac5d869f2ce68a0640503499314f88b206a32ce93a3876aa427e4b053d4a1c0d0e2a4b51cc2a4b29aa4c4e9529b3b8a495b9e854d6e63051225abd62ecf)) (br 105 (k 7 12 0x9ec14141bfc9531b189ca2b555a49ecb6a60abcc6cf632ce4f52127b45c889ed14b24f6bb5382c5c9e8b731e925053db1a8e126526af6bcb93d05b96e6255e7b8311761d26abdaece1324f60a9f29290adccf1da4c60a7ab1eb70b28e59c8ad6c4960b53439632435b54d6eff22e0bd9ca5ab5494536c624ea71782939117b1cb5d307) (br 195 (br 65 (k 5 8 0x147506076b206bf8cf3bd314f519b393d25a8ad360f63) (k 7 10 0x2c7172a62d6870322e7f11b8ba3ca991e43bfc5492226c8f5a87b21d964752110b2d618b759bbc8ca0ab1a06858ef8db3c40ea65fec651e365552d3bd03a1b1c519967f91777881a2a9f23e0e42c90dbc8d9cc4164219c7f96a142f53e599638bc5426cce4b56a20a7b26d3a484a9a872d51c0d6e1330b1431ce5a8ac1c7793e5b8ef21c7759c0d8e6f)) (k 7 11 0x11741c41d6ab31154d93ed720623b035e896d4d632c70b41cb1c0e2eb721681896bb60ec70b3d5d9e10b51a0a4965acf24a8393ec781833e629ea33671ae4e58f07b190709e379464553ed713985b3c20a9383b1eb624a98b3cbaa8241d3ec70d7abb070b18e4f6fe50481cc53db39213bd0383d8c55e2e7fd6f5e83)))))) (br 161 (br 131 (k 7 12 0x51d35088a0a97a3cb4859391573547dbc163a4cc461cd62a223358491b42672444ab8aba7d5661cd474a0b4940e5b5f0c6486a620b21068cb6224b63b5f142909038e881c752f47559114148f22282a7d870f25a4b6022031d84854b0cb582bbc4a62a4a477a931d9c8bd3be5aff) (br 135 (br 107 (k 6 7 0x1114744860a8ed4c4860a2c6222075f1d3538eb3c30e571bd3654c4b9527717a1e6428b5584b9bd670b) (br 163 (k 7 14 0x2b90ecb854aacc3046e5c9ab593940cf26715259986872f93915c425a29acb480a0b21b38a919c4b4e254a8c3a52242d46b332cee9f1962b86a8b645aacee12555c150eef11a40d564e5035185f26c76a8d0e1527b1cc5c9529b1d2ab3bb3c2d606689358d8d14d5038e8d54164297) (k 7 10 0x57d566187ac450567881cb5fe1664c52d7fa169f26a2a536cf3b8f50c396a430518667c74778ef968795ae42444d59ac2d2f670ff98833cef0b3fc4f99e2accf3b8ff43d4e4a2a6bd0cf85b4482bbe5a111559875313e30d2f0b20a76b3e6b57))) (k 6 9 0x25c90aac929732ac9794896c744bc86ce48496a4387105484eeaba3bbca389e9d2475b89f51c7710374add5655d7751d2eff18f4b9f605acb52e16b2dafc04fb678212b758d7ddf1b))) (br 163 (br 135 (br 75 (k 6 10 0x1da2172d80874cb5eb490c596a522132968846d8a85cb5298b83cc2e4220f094866b3d121cb911b39218387a8a982a1317486b64456b859053d60731) (br 103 (k 6 9 0x26c9328c51b2e6f08e9f0cba4c81a8c8e146c52f93d4c535b399c2c4a92f888cb6ce87222275d227d9677) (br 79 (k 7 12 0x76a228580cb43a63a9a883acca11a6e996d243beea849a641e364266a46c83a2245c85d24efc9a1485ace46d11add741dda6859df39968d5272ed90cf420279829354e53d0d3adc871612a82ad483a4454e6a85a8d6622e9acf5f621696d7469ce5d3252b6b79071df5b42c34488c5e5a84a43811453bdbd0a1a677d6d0b9c921548f54160731) (k 5 6 0x15351accad8eeb3aacb58f683858d26cb0f683aaceeef)))) (br 141 (k 6 10 0x2ce2e5256f07069cf4415a67dc96fe18c7b25cfb55c3ee4b8f6b8fb12e7de3c9ad7e0e9f0d382a122f7174d5099e9215253d1a65272e57eb72d808a4ca4476933922249cd5f6cf) (br 133 (k 6 9 0x2731d16f2120a96c949284b6733d25b25bfc5c2ae5a4871f072729a831e0b398e884c164a4f5412730590883a7c489574eadcc796bbc24a96aad3e13255c852eff) (br 119 (k 5 8 0x13c27ded571314968a416723033d4155d4e65b530b9c1672444a94e6624b5739289cc160f63) (br 103 (k 6 12 0x12d09cdccb9acf6354d5b8297354d5baa96340d972c76756e5b311d29c9094b6b73d272aa8b1d753996c945ac49ade72fb) (k 7 9 0x14d969f69e9094e662b716e3b5054252f0727a9090720aadcf65a2730556cfb92905425632630314944672fbb787dd253d2c6a2a13311498190784cd420f31b184be4eb72dafa7c698a9b4d461a757599415593126ca91059e89cc164ab19f6d34f95b166adcf490a7296c1d2eff)))))) (br 141 (k 6 10 0x24b3d57c98abe5f5fc69afecf0afadcb64f5314ba3c8b89ad7c57e6a974fc1c4d56242c7ac5e7aef26a4d58606bdce7b351ae4bd261618b9acf482c9425c479de9f7acc62f0f) (br 152 (br 175 (k 6 9 0x4e5152a28a9919cd9c5ce72a288e909c8ce6f2272cba88b92ae5c9662aadc14aba8a5765a55e2a196c9aaea8a1391576733d) (k 7 15 0x32d25103a69919cd9c9e94982905c59794553db3d5c414e9a88cb9e8a8dcc8aa72d3b385cea305115636e73dabbfca292d51539b38a2c152912d9ccf6aeef1970df070b95199647dcc54a167796484bd60a2e483b2e327d882dac2a51921d44516c63d6a2545f67916aaea8a8ab4c9ec24e21a6b3ae6a309c9f671a4a4a8f19eb3b2d1624b5122309ad945426836f)) (br 158 (br 144 (k 4 7 0xcb4e5fee94247f99ef91aa92996ed) (br 148 (k 4 5 0x76ce47ad152d161769eb09) (k 7 14 0x15f5bda6177bcc5482ad6a349232afb2c446ba222a8bec7ad062a1f711a285ceef4932c416a3579cc94425a2426c227e223a511c08e944488e045aacc7f4b90f0f5749b4a0a123d493c0dd465b1474981ba98a314ac874a4f028522274a5ee63ff17872e6506ff572235fae8b72129f1d2cf3fe2a57c23eceac95f59dfe84c3c84ab2586aeafd76732d))) (k 7 11 0x1f321206e91d24868b291216aa229288ac94ef2e2b0b0281a2af5a4cb4415558385460e77c14e94b521a496f20665905a4c752d8c97f12251d64b7c84aca42f92de5bd7940979b096f9085997a91132b513663aa6a30523a5eba64b39)))))))))
set_option maxHeartbeats 0 in
private theorem tree3 : ClosedState 218 (0x2000000000000000000000000220010000000000000000000000000,0x22202000905f041000000000000000000000000) :=
 (br 93 (br 157 (br 139 (k 7 9 0x12124b3d4bc24eff438c549c8f3bf5e83082a3c7f5b823dfe87419254bcdf8711e3fc8f5b884a3dde41c2f023a8c56770a93bc9615a3d3eab17f4787ac65215bd3e10596c1dfe19683c14f57787aa13195063e97) (br 127 (k 7 12 0x27d470ed5f8ef47c9c1de832ad1e4fc1c909a2234a9278bd0833dbe4a52a4c62fcab4f90757c97afc6f59892e5e068713d2433147daa3be0e9727e456be0be9521c7f23cb62ea938d365505563bd2eb7) (k 7 11 0x2fe6f5bcbc07b4bc156e88bbc4450e1eb115598e2adde23292c0c2f63b015bc9c7c8c784c7c9f892a3b3f5b90e16a84c75050ef47adc849da87af8639de8f21d0641477adc8fa1d2e23c5e93f8ea0a9f12d82bbd5707))) (br 151 (br 169 (k 6 13 0x40cc73bc4d8fe4790eff12d31cef8b9fe81a0222b0324eff25a81a0b17c39bc40d6e20682c5cdf5f14d4a505928ff76afc2ff25438b3a1d1709b1fe0a774f9253b57f0f28e8b9454e44ec856efb) (br 173 (k 6 9 0x6f0de3ee2e9f06f1f91713cbf1bc868710e1de6f5b887c5d3e43d1721efbc185e90f8ba7c5fa1cb7b58cc12183bec879f7174f82dd7cfb5b9173ed0e4b149445f64b6bec3) (k 7 12 0x10e8323e6f0774fc3cbf083af40ef4940dda28ad5495f3174f882a1d7e242770662a27f21c97035bbec3ee0e41d0e3ed6e2be7dc1c3b5055fa0e870deaf9037dadc9621ebd1055f841dda9f87a1c097037daded620a6f57cbf02191e3b4bf074fc3cf63ed0f61d0c7f9de2fe8fe1cde23c8fb1cef41861c1c7cc7ebe47d7f63))) (br 139 (br 169 (k 7 10 0x11913d769674f5ea4f44652aa4bb672b71314f65a27dea23c82a7c4c50a96bfe92d514690877ab7318287723c96bbe7b112de23c989bf0e3bd2e4c484a5b3dafb2c3d6b225af90eefb9e8ed3e64223c4d9528ca7c47b1c96bbe0b25) (k 7 9 0x8fd1c41d1f21e4968a9cbee8e0eeb71ea6391f47bee7f6b131495671df0725b1fa389f23c83d7c47cd54953e5baae7f63096d7d3e425fe77877c45258787fbb477bd43fc96a3d6ef9938aba7cb71ea525574b60b251da84c1e7f5b)) (br 147 (k 6 10 0x88afc5fd7d471074458e77b0c1677cd6c80d4d03af90141e7eb727e24ae93e4ed28f7b819672ccef2ce7799ca2ace77a75514feb624af924aed22292c044065a21c8f92ba6a6ff) (br 143 (k 6 9 0x83d0c3d5098e9394256327afb88884c74549df1155d1c22307b1874c744f90ebb8f5a3c44f9a1b0c27b5f1d32db1874d8eaeff) (br 159 (k 6 10 0x2dc253195bbfc4f88eaad6e16eed4145e9862f484d0d0355c76be0ab8ea7c55ade8e20c5097b5b3edff070ab3b8ab30e0f0f) (k 7 12 0x16b0ffb9a63031579e84f9df8b5ce4b531de4ea12969fe2a4ef55d6cb381330543c96ae25b5757d5661884c95211492928792c144864aed29a829514b5092b8634bc741c4a92fcef3b90e4baacc3a389d2070913e819df2d2067796f3bed6b715f4fa1e415dec309aa06978ea425449aa932d48482a5e1e77d1e0f43))))))) (br 95 (br 132 (k 7 11 0x4ed371038e9039089f8f84a5df0b3fc779fe818e7375bd0c1eb0fa39039f8f540e6e26f032f64de8f0b20a7cbfe7613a4787751be63f2528e0b182bfe7615d9ea7692a3a8abe63f111219d8f94850343e6e152f98fb2c9493228f358884fdeb0b1de9fc760226f2128e32e6f352761cca9508a942cfe0a51c50cfc92c7c3d451a84ba284e665cddf31b) (br 138 (br 118 (k 6 9 0x47c9b91f65d3449e8290a6249d6e28d97430acd24712068223f49989971127990c9440d6e939ae1f28b27c3cc0d3a21681d65453d55211ead2658f2f) (k 7 12 0x4be32123514866f0508d3fd1d93a6f012c68dbd418c8f87a363e4ab3fd0b9391b2acff42e6e3e43a4f91bd548f4a65e8b2ea11e9da69374591146c81a6b2f8089925e8b7ad049ba4e8f905909059a81646f50c9d1f7cb0c8f89dbe4ff93bec8188193763c2c63c45ea49c4ee42ff809274bc93a6e49d3721ddc488bd4e9bc97b1c41a9262c7df325)) (br 144 (br 118 (k 7 13 0x49c93a6e4149bc0d5b43047c8f651cca4a7d524e8399fc9f2ca3993ea95b88b0c4891529f4c93b56c21692fb47d310855ba4f1951cbc4fc43e4e819e54610483524994e96d5644596e5191c519cc47d5a47cfa9f54c947f9378194647d2ecb) (k 7 11 0x4953aff25a9ac0cad0a32cdfe42e06c509d928244a9ba90b41c957a42c2a49d92c0d8af91867d87fcc4b39291b087dae6a9926afb10b4e84fd5b3154c957b0119646d0a88881cbc88af63112e8932c80a3246e6f5d4c93f0915bcbc8dcdd860991dece6b91b2d61ba756f2f7d82dcc55ea4465891ae95d398bd3fd0a4bcaacde069d0c55e91b568ff4eaa64b05)) (br 150 (k 7 11 0x7b2e49f9544057a4148b0c23981c9481bb47aa0a619da9724ac7047df3271f288c0e4a24e5bc0dda40d8e30ced4b9e44460628220e4abd8091f47492af5f2444c3088ced59ae91181c960a4648cadccb2072576a744957a74885c95ea444446ba81c9477b0e0a91) (br 162 (k 7 13 0x444f91253ec3ee6a7789ead1de7d24a47df6bd888c3445251876518692a7e16f50774590b43e528c93f4d49ecbc61cde370523e5ec9f43d1f92bb4888fb504ff1fea58e809981c457b25475d2444c517b1d7c8c326afb26f1909930e6f1d13d978bd9b9199ac6e0a474988a980c95da9d) (k 7 12 0x47c7315d5ec3c82a02475f31b125809da639357cc9c8e88ec064a232993ec97a7e9bc960a24b1d76c0c88a163b53a1623166a3bf0e4a6c68b2761e0f58ca1f2f20b259f82f48cd944ca7e16187834bcbd26a7d2933d88bd4878b797a6e63c1636098af64b012324961628efb2930f49e22f5129879258cbb49b9199f862c95298789bcd4c78dc16a2a9)))))) (br 143 (br 116 (br 90 (k 5 9 0x45d071fe97096c662e859a62171761a7c27e16d713b8a849c0c47bee2ec7) (k 7 11 0x13f46c8ca369717ac71f6d320e7f93f494d1818ad31c3fd038ba8cf32d15612eab62845d2e790f94bb155a33cc75ec8433c41d3f3b277175189930d174b82a27f49cd33692d42ab58f1518a31dea20ed12541c54242a7cf55583d5038bcb5624949fc751552a4417b0392825d8b3d08540d275ec9642206ffa284962f033e4a0bfe5a22e3d49c8bae43e49bc5c7a52aae2a9d)) (br 122 (k 7 13 0x14d94c245a8a925613452372d2be8e929b088511556a36b54094210aad15a970ad84aa23e636a94385ac6d6235c40e7292b3d475913e0b5409aa9528e722a4a324e426769588d9c28e4a43d176a8ef8d8cf4d42a5671275d84a8a57cc39cbbc426771788cf47d98657cc334dde244b512d4de2ea3679176b89ca06455f2ad4458f2f) (br 124 (br 144 (k 7 10 0x2e4ab3b4bd085519434b952ad12da1a7e12f2da394725b434fc838b147aa8ad3ca7e2aced2f496a167dab4ae35463ab6820c792ab4a393a0c2aaa32aaad8a82ad2e51ae498ab5aa6d0d76a867a6d5a6589bb3c4ee2e84b5d46156d524e7da82ad28d3a4f5154642bd5456d052ec5) (br 151 (k 6 8 0x16b1b54457d3767841a7dae46d8f151f6afa764dc8196d8bd7ec631e37390bd33c63c0ed68d89cb44a6e045ad46c657e872d) (br 158 (k 6 8 0x1510c565a4b0910950ebe42d43296aa7dce44e5664ed176b93959d17679190d188a4b3b1ae4d52f434fc546a947b188ad06872d) (k 7 12 0x1da8ece47696b2d10977893c559e152ad6b877b54a1a764e62e4ed4384ab4cb0c584c6d0e4b44eab4cb5892532c9d8afce62ed72729f9094f939496068bb3d47591aa65896b2d625dcd5273112c69db2d2a4ec58c8aced0eff2768889bd8d3b9cb3d4767)))) (br 118 (br 144 (k 5 9 0x97a6cab27cc718e4b59f031664b8994f98f0b28665c249b92d5068e33c979d8a3a7e5eff) (k 7 13 0x8d9079fce4859ff2d149354cb50e5aa28a1cb5632bb3f9cc744c60655c1ece62f0918e45c51ec72d1638bce60e51c4fc5ccf81896c951985831d2b3f1971740e13591634f851ec72d839034259627e84c0c8b9fea3d8c7fa133b9cd9c45c83cfe723fe8a22f073fe5a1533f84cf49ca4a3028acb539839f6525fe2bf6327463cb6072f)) (k 7 11 0x50e43071a24ee2e90bfc2733b272516773d4bd3efb23616b1742e5a3fcb51fec59295d3bc9532c658cb2b52a5750351d649b99632d2a32d47670b59c9674bcf63a22f3d8a9034fc4b93b4fc5c4b93e5189f4ad9caea069fd6445dae32d2e277174fc85ab09))))) (br 147 (br 122 (br 84 (k 5 9 0x119444b3a8c638a490e69d7cfb5bcbc4fd6e77cf45a91a2dcfa465dab1) (br 90 (k 6 10 0x47adccb16e3e4bd45d9e33cb7b3a8c77a2f3d14a4c8993c961167014a840d172c90acf12ab751cbc31cb78b89fade16e9031addf233cb78b8e911f1b639deb1) (k 7 12 0x5dd61218ef40cde638993b5253ed0b3923a97a162c5da60c87d5c4b98ee98b8a39289fadd534ed1b0e94be2f0325f0b1318b8de45d630f48887d0525156518cb3a52e63c5cf32d1535e8cf11eb77c837adc6786f5ba8c978b856ba456cbd8f15))) (br 128 (br 138 (k 6 8 0x31c97adc5ab3c33d467493554e5f110e91febe57d1e2a75f97897ad59f1d0855b8f92a7755193b9ea5e4be42ff) (br 90 (k 6 8 0x4fe3631d6921f4597bb47f92f8c897be63646cb38bdadcbe172d20e4d503858cf46d197cc9420f671265ecf52a23cff1039288b8db3d4620ea1dd48399761588932bed7994639ecff16651af65f1d) (k 7 11 0x31d512832d0a1cdcfb90863d1463cd53a08f51a152118e988fa7d91e9d1115a68a48662a992ab418eb12ad0a494baa4b2d18f454e8ab2dd434be42302909a47d25e92a374554bb4518b712f92cb53a26a9d90952bd))) (br 124 (br 119 (k 4 6 0x13b6a95a8dc5c2ce5e58a4311) (br 127 (k 7 12 0x4de7ea315369869cbc18b253c94aa35985293aad55a1c134950c77f59911558b5275868f2629e8a9ba66e4551da1a5c1d29dad89ea54e9a18955249ca5a74a5e58934909d263c08b31a32cac2588974297c4492a773c85597c559de7e34c85a877f2b6a9e6d1eb7) (k 7 12 0x1d43f91f1749a8c97acc45e7e2248bce51eab14357cfe9f8b13a51e46469c965ec71373c88caea455d3811e4c09033c9febe46531262a18dc7d8fb8b8d33ed7a4c6be799790b0a32ac932f95b5ccef179f9431158c92d444be354c538d6c6296a3a62a314e245cfb3b4b52fd247d8b58ca547491797c951eb72be16b310ad4fc5aa3d47252168acf65a3b4b58c94346c92c2e6ecf))) (br 118 (k 7 12 0x24c9ca4aab097ced492a4bd8badc9db1c5e8b3a8cb14f62e12e25d6f5b54c8ccee42ff12e519354fd5227eb75e89da3ab1093af9072f63c1c9ea2a4e53d4bca39292590c2c41e3a4c64201a97c4751b3c978979e642b70f649b1e4b03) (k 7 9 0x8ca4b0312d8ca6292bfc4868292c1c85921a096a18e8f61823e2ec71218e97325f3b8baddf616ab7535354b44bd3f5b98f25819215346aa433d04eade429cc7417b21518b75a89badd3b251535e8b781cb5fee9))))) (br 157 (br 160 (br 99 (k 5 7 0x7ac5c46dda445eab122a22b077694940c9bc5deb2f1db2116ae9) (k 7 14 0x2430b3ec8a8fb88c0c81abe27cfb46e5e40e7ed72127493f7a851be4f56b9033a4274b510f1a2d4d5b08b537be44896af527b094fc5cab94945efe52503af9039785bc0c76ce4a99fc1c3a64a12d4967a90a5ef925f018a98d58490ba424259c692db092d58c45096a89cc6497c5525103142a95bc85daff20e8188ead6024f5217c8b57a88bbd612ef)) (br 82 (br 99 (k 5 7 0xb115a88bd423cad97be42665e466224de364e4914464a4548b9f692ce60f05) (br 107 (k 6 8 0x1032baa927e27c8f25e36b522e4b911ae867d9d59416072d12f7a88517a912a258ad60a45d257cce46797f57e0e978379a6b7a7ccf4be2f15) (k 7 12 0x1466f3ec4e4b98cb2cbfa7a8c91982a122732f7db4c3ed221bcfb519964b86f2ad1f0710a3a499489075484450192acd465587cd5c7741d17479151198bcb4a3a2e83c953e2ad2eff13e10717478a2a361f33d96c5d2e1098ba7c8ba5da61a6478a93fc5c425528759896cf488c1556ef10e5893751903223177a8872369780939455d2cf))) (br 173 (br 131 (k 6 8 0x9aaa31526a2138177cb49a9df3912ea49098b89ca129377d8c7f9df5715f96a1225a8eb1ce64d525549093b6733f) (br 127 (k 6 12 0x1170234991f91ea913247a450eb30b14396745d1eab20a8a8ee496ae4968e4962e9f2529f919446723547d9aa5893f0510eed908b7b4c276428ba162ab72629488bade4297) (k 7 12 0xd72dc67cdc485a69b96f6b937679434941bda69bcbd8e484b53450977c2c5260aa2a2a18afb17b0517b45131828b77dc553a20aa94447da6f151aa88d16a213ecb8484653f6f33caa8e9444f2b7121a4a3292dfc8aa128f26f2fb190542484b3cc717f4f92d679deab2324166297ab8929f284dcc92aac74a4a97bee7f17))) (br 186 (br 131 (k 7 12 0x12d4548a8bd9ca4a2c7154e5f6236a90f67f97a7d9518ba4b395ac144b4afa5f159491b4b4afa5f158c8a9a3b5f22eff0b739a533f119afcbe72ed2721575f8a915123398b9397d89cc656ae923a5698a1fe47ac5aa3fddb09) (br 127 (k 7 13 0x1f6213218ca5eafa7e4ff4e16f4fe5ca4a077fc3adc9e905888d5414ed8c8ed4262a4f49ec448293976c64689da84c550e4f482c442ddaa829db193bd9c8a882ad48ab45093b6321f24faacd392d5c4c53d90882a7e4b4727a27ad53b5058c96d3bc9ec665a13a2b563054541c4cb524ef5bb56621d29f1d35311e1dc8f51be64b17) (br 139 (br 125 (k 6 10 0x13935cc713abfa3c4654647921a4a4a4652124325bfa7cb58e95b91547b3c3b64233cb7a299f5be732f2625c64a1ae67cbd39a8a8f3f) (k 7 12 0x5544be0b6d0cfb3b2cab97951ece4b555cbbbc16591139b7a7f7359e0a7a82b642a2c15df4916b2b2a3c143bed755cb88aa732d0f968a2355081246723164288c16fe3e4f5414873bee7252122127cb3d2f2baef96884b2d4710965d9d2f1f284dfc7c91d84bbeab3d097bb454bd6162d5813028525ca2aa5f23024292e54c85450c55e551a69db398289f33e061de4fb2e1319)) (k 6 10 0x1438e96f5fe168da7c88a36cf20685cfc55e122876712f57157478592524af51055ba4b091ab1181bbc8282435d3b6ced316763e1e1617f3799e63e1d5f818819672cf6b232ed90addf72f)))) (br 56 (br 84 (k 7 13 0x466d668a53392228c9a24be534512fb5a5268c542328acbed66885898f2f9487fc153d26eafcbc875124a42e521db194967210e1349e8531e2ad3135a883ee5f1145c88c968a20b17496721da26317c6964854d62a791318ba4a5341eb2f76ce5458ccfc466ce2b6b24c5194960a24aff26b1741e7b091093e6b24653797883c6477cde7a45d0729292b1e0b1b) (br 90 (k 7 11 0x1312731d25f2916663c64464d151919588d19ec244fc77a3e167d92f81bd432d0746515b390bac8ff22b079e8a2dbd034565f010ef55822606b7518ff25aef4b8952cc41d56ef31d1e244832375f10a8f2a2546323be026118e456063497a6b1064a87fa151eb14fc14638d12ccc7478f5244d14049a98e416be2028547934639ac8dac53ee9) (br 72 (k 7 9 0x1671720a6890576e048587fcdc77cf62f5d26e8c9da68a4b031da1f72f7a855a5458566c50ab4abb45babe88af60b391175b9ae6784aaac7ca0abd378b327c5e9543162e68cb48bc6d0a4b51b63c54368a34a972415664155709) (br 132 (k 6 10 0x8b9de8522e779e44450b18b1b77896cf467cdc659ab198b93d22f057f9675653d83a5c83937678c53b481c15fea312a588952b60ac7) (br 138 (k 6 11 0x6786f5baf43ed8d2ca6a6d0ffb5a52688ff1565a4dc6f8da14634b29a8de46c68d5d0a7922e1e4de16eff19e515114fc5d0ad3107769a225b3d4de2e9717a56868cbcda3e4d34b50ac7) (k 7 12 0x26292ce492c0c9ca06c71f27a901689da971a23feba154798193d1a36926e611da68e05a61da7322458a7d8e3fc7ca2317206d14b96b345291e4979ff2d156af8eb3f0df1b0fb3389f3c95f8db1c41d1976a5c3ee3a3b4fb98a3292b4e7285)))))) (br 30 (br 175 (k 7 11 0xd54b4515f72f10925c829d33983882a5f4313fb384e96ab731e5f4981c743fe8a5453f9ca5a3fe13191437d837adcc74de5e27c5eadc8193eab079b1935a8a5ab331e0e40c96d9c68cf5ff1527e4dd8e31cef41eb241dd24de5f1b) (br 125 (k 7 13 0x10967cdc9c9ae6396f47834e4ab7232495a6a323c90a3234e4b7f4f96b1d2b72728f67c5c2a38f4fc1c4a68a4967245d674f62a28c8ba7c526ca1e6a658ade42ff1510a89e56e9d34e4220a8ea22b71a717a296f34e732f090d262e4d4c59288ba0e9f33cd731e333f) (br 155 (k 7 11 0x10922e81b5cc715245f0241ed6414e9404f22c703948a36b87b132931da1e60ab363cbc2ac1b8c5688e93ca8d098b8ab22ea385b3c576364164234c80c6e8a45e5a40c9ec6d0784bbc20ea943862c951733d4633c58a1d561df4555c8ad2484a2a4d0d2a98b5c85aa6322e929098a9e43a60677ca56e5ac6acf435566354855bc152eff) (br 140 (k 7 11 0x7fd9cc3909b7c5c5bd518b9ff3f09faddfe27eb72c69fa3e2e08f54adc47acc47b1f0e5b1398b8426dea8c5d079f874c5cb7cbf363fc90a8a84b0281c5c81c1f0e6f27e59c63cfe1655c59e42b77f90910a39e044760a84ce43b8c543aa62ed32ae20b577f8ef8384fb542cdfe515097799f6b1aad125a84a3e2e97) (br 150 (k 6 8 0x1091177f9df311fe779053d456c562f3d25e98c74778ef988ef9e9054264ac51de274a3379151433fa4468a4aa3558ff1058bbbd2f07) (k 7 13 0x2369f9032066f34cd731e5e097d24b932d3f3104fa64c59097f2c33f9cc945fd3e59e5f3d8b8a1c2484c94252a4a4ab75592f03262525a62c74990a8a84c5dde54539293154bc32e63214a49ca4284939a492162c95fe5448d8b1aa3498b91746dda92ce4769318bc560f05)))))) (br 101 (k 5 8 0x9bbbc2a2f94259e46d0977c5c9093784a2aff22b07) (br 79 (k 6 10 0x11522b1d48420e5e8d896e1e3246d071a72f8ead46a9078e8ff41e2ad11de265fe4760f091de1a70b979fe83c94839fe4865efb) (br 68 (k 7 11 0x474496ba27f6981882d7636b523a8ca4a1d2b1345015ad1408574c5c88a02d13b70225e77c2cff26e92c5eba464ed222d122297a0f1720f2581cb46292f495da23a58ade0b210fe2326f35c34d66c797859215ff15) (br 90 (k 6 9 0x2167cc6c83d9cb3a8c6a8d5b3ac441d1e779ff051fe41c92a5b1746d1ee91de6b9461d24ca0e93638771a67da3d6f2f) (br 57 (k 6 11 0x25e877f90977acc242ed85876cde0652469c95fe40e0e1a73f162ff1a637cbc8f8b90977adc2b52e3a56e3e51d42d4658b3c779f623ab723e2e4951185a0e2df2545cabbb65ec7) (k 7 12 0x4951b484679fee90ff928ef4fe37732124662e40e4b7f10396a2a84c1c2a6a23b480aa68a1ecab28c9790892d757d28aed4761233cff16e63cbe2a12e699093ecf6b70ff5b9aea312f3fe2ab3077c5d076a896a4b053a52185aac2ce74a42b78e9f285a5ec7d3896c951b237213a490917ac9d37f2167f8ab28e2f7320284a0a74c1ef65d)))))))))))) tree2)))))
set_option maxHeartbeats 0 in
private theorem tree4 : ClosedState 218 (0x2000000000000000000000000220010000000000000000000000000,0x2000905f041000000000000000000000000) :=
 (br 145 (br 157 (br 125 (k 6 9 0x1474cd271ae1ae7b19efe0cf67a1aac5f8afa4e9f9ed8e8f0c709db7c5d1e9f16a275095492131cf648556b7) (br 128 (k 6 8 0x4fc7689d2a66ebf0a95f8974f890952b79fb5c22ad14b96a2349f2c552cf157659d292bfc828971a29d96a4246d6aef) (br 132 (k 6 8 0x18f3f14d8ca5717196534ed8c93950e5692bfcac91132d6231d7f1f19e5596e256a912e2a596f931d7f37) (br 127 (k 6 8 0xed24ae924a495d24e5db1919676c542a4ef17e69b28bb10aba88538addaa0b38d22e2f56b6116a998a923e2e854f9331834fc5d6305) (k 7 11 0x4548baa4999a24b64a2fd3715d4eaa31f8a897176872ac69aae24aa93bd1e8d858a94bd3447d65a7e2ef915d25692b1e7e2fe6e272aead49fc94b3ccdde23c77a1cab07f1de9fa3d6e55b542de77a7eb72ad1eb12ea495a65489d8c89d4c4a290699cf525b784ec667e2decb23cb777a7e2f05))))) (br 135 (br 132 (k 5 10 0x10126a68a43312ae139bcaa3575684bd0c4bd5d9688cac95ab24ad7f252ce55d4395a7f1f) (br 128 (k 6 9 0x49458b4434576792629392b34465cd6a29d13d7aa4a25e0a4949ac16a2a90a1ab51b76c844ca824ad862434327b2f6895735e4b15042aae9f3392f3a4ee0ee9b6b92eb5) (br 127 (k 4 6 0x1252924a67a5464a45e630523a45e4245e4ae9) (k 7 11 0x28eab1219ea4aed0ef246724c4a0976790b18ba465a13e6b92f2b283178a8b8ce5414c56a11661a4a4f62f1123669cc552f5222778a3bbe8644458aa2b530ced15a6a99623d4757e2225c9f74c5e7a27d5735c7698687157459114ea5cafaa65e6af179584bb0c0d34fb2e8e23ebe2ce9fabc5e621533911e74a445e57a8b9535115311117a3935abcc64b05)))) (br 143 (k 7 12 0x139272abcb62e35c9a8c7a1cb427dae3a58e5fa745a9578bd462af908aba45fbe6a20b7d355174c553a1d28f4667efb0bd45da65153a9689d544abcb5f25152d74bfc1a2ad068ab5ae63a56b219ecb4441a73950d5a4762265e0c6ad65620c550e4a50d96f95fc2451da63d4eda28f9848ad156d5968d53a67f0b) (br 93 (br 139 (k 6 10 0x4eb2c971968f31cbf911ab9112af254788cdfc16f82c66a6abbfc21e0a7c91984d7d969f088cf451d3f9ec95f2464cb1f644a3262d252527e65a4b758292d4fdeab7) (k 7 10 0x20b2520ab7063a3d3f5b87ac457f2704cd9e0226454cae0a2022a60a871f682a7d7e3ec4557b011454e92159ea29692550d339f9694444056a619dc5ebeeeb055bcbc4ea7e13f8ca7eae212424d242be65a5092b21d2755d961d28aa0a9b1327f1154156e9f0998aa1d7aff)) (br 75 (br 127 (k 5 9 0x8f2dea64e6bea1917aba148295a6a84ec75d2a11871d37f8ba863bd17afaaf2d) (br 119 (k 5 8 0x1391397ac44236f59bc2c7a96b0113765a224c96a1a73999890d3496c4432da696ce62f05) (k 7 12 0x50c18e878f11184d7c88a36bf12b8292180a12cf18e2dc90ba45460a20af94852b84b2c1e51663c6d7e484c742c28637011970967cdc2fc30d7f117c8cf858c718e7f18e68a42cf18e54a42bf80c9c15f2dadcaf89ecb6fe63a3c59ebe4ad19bfa7df223c8ca7e120c3afadc233575bc30eb244d7d6e8f2ce29b67abaa6cf2563b8672dc35b2ece4f4aa94b19bfa7e0b17))) (br 99 (br 130 (br 136 (k 5 6 0x46d3ecf1574f858d7d1f1724aef2324c8aed4d8699a4b2f) (br 150 (k 4 7 0x855751516eef273311d24fd6f2b11e4fe7325) (k 7 11 0x4e4a997a64e92dc24b3f479334fd394956e48533076e0ece57ca94e7173f9794723aaed7e3646c8d91b54d743a56298d1480c545dd599fce6ae8524a4e51b10e4c53f2f4c854c6c8acbc3ea633956939748e909d4ddd4245154d9c56ebd12f4f91e5b84ea3d8610aad274a54d8569849ca15163a49fc6d2f2d84fe929bc6c61cbf0ea1))) (k 7 11 0x11d26f153b45ec2c4d64e49552214bd5a8ed908b55745a9da2fd21aea143c8bd4e96b2796874d254317f37141889555e96796cbe2b0122a3a4bf16a7692f8a946be25f153a89ba5f15439258b897c94486368525e45642ad25e90adc8ea4ae95ebe445e5b09)) (br 78 (br 84 (k 6 10 0x3e4689630922b0120216f053bd246b90597856a1c8f8d8618efbac156e415aaa105fc05325baf4988b745e4224a8aade0245e12cb21245e2a3bdaa12b1dd7e5bcbcef27a98c5e0b11) (br 138 (k 6 8 0x43afcd712b809f2b719e2f57f37080c8450be57e5bc9c16ebd3185f99c87458b74fbfc4799e7f8829f33d4953f17) (br 147 (k 5 6 0x1f685bb5111562b57e1571d4b56ef916a76a6a1dabf2de5b01) (br 66 (br 132 (k 4 5 0x7ad733c58a4282bfc3fe42bf) (br 144 (k 7 13 0xfb2027caf4d522e4d51999c146797eed1565b93e33d16286b3bbcffba8a6cbd370ed97a6f430cf2de5e8b92f7fd4c415de85d1cce292cbaab6722f533fe4c52467a2ca1a8f75c09a23bc9f19e8b1fe77dd476afc4d1de7f98c4ce0a80d54d1338b92cf752fc4d22e63203553fd748b888afcee3b505438d51194c6ea5fc156f6f) (k 6 10 0x16ef90f9588a198c14415de4162f1122e858ef2631782868bbe02405317f898c141857b0130c80b44ed1497c93d4c60b17c091126292be45b9ae7fc06bb2d))) (br 57 (k 7 11 0x56b3c15b054259e2f5ae9f1dec315a74afc2f43ba2375212bf828ef6aadc5b8d5202b716f2d3b8b75e8bf212b75082de0a7ccbcb38a299e8eef047a7e0a6ac5e235d1012ea5fc156e11ebf1deb7508ef0b782c5e236f) (k 6 11 0x12f4841aa6790a5e5d15626c5ca7c5aa3c7a2ad1652c14558c52f5415ba1c658ef50a22b117a809f276afc82a122dccb55d4224b178888ba7cbf1459297ea0add7b6f)))))) (br 90 (br 91 (k 7 10 0x80a542a65e7f9ec2167e3d49fcad5220b2f157277c90925af98b87946d2d77a3c2a63fe7f2f5e8f925b010f22be719688f9fc15de9b20a8090106182d5d0a03bcfe0b2f3bc9ea2b177a8ef0e2a0c5e5a07d829d29b2557a9f) (k 7 10 0x26cab35ccf25a49c9e98631c5d9632d9e13382c5dde45c9b6ba3c3bc479ff57338ef33cee236bd4ac80895a6b3982a133f1158093513274af60b2f6b8e9514c328f9311574d5cab9ea27b253a4ee8f17a7ac6e2e9f)) (br 84 (br 91 (k 6 11 0x2f48497a424bd80c545583ccf50b3ee2284b541874d0bfa4949a68c39e9b442542659f52a284618fa85568ad2857b050afc5e36495179f93745e12f5) (br 95 (k 6 10 0x415090f55462a8288ac044fcef053d5332f27e848bd2129fbd5321eb5747c944bc7749d9945905a8a131107745905a8a12cb0c3458ae4dc7cc9c9f3bd0e1cdaf1b) (k 7 10 0x8f0cb4d9371fc876183cc4556ef05e95b0528f0125eed4d956cf027cbd0e4059e23d56d71011deae9fa8e7f947779092868dd1c4455a2657b2f6b9050ac55a3c77c6c7aa423d56206e3b9843b9acb182b2e2e9f))) (br 72 (br 132 (k 5 8 0xab97e9b8fb4e67ed733c48596ff162559053d56f17) (br 138 (k 5 8 0x2949f1433caea96aac5f9fe2f45b7713e2ac7fa2e9f96a368511755921196abc5d6e9b) (k 7 10 0x17b253ec8c8ed2f63aff1f276c2c17b2f7a88bcf5ab11149285118b9111b53d475de26416d2b928ef99a2eb75ec144d962136d5136bd88874c5dfe3e4f53b6163b45bc5c929da16e738bce4888ab2dd3645d2b58d74418ef999da61855a6c9ea66b78ba160b2d0f96a8ab76911156d52645257a315494647a266bd5fade0b21))) (k 7 13 0x1151fe67c247f8b3d751536917849fc2e5363fcef558ff35c2f5f27fc5d3e5b84f96e88be50b1ae51dde2acb71114c55a32d629f8bc1445e0aff9c8ff22e9f132b78a84fc5cff84a1485881133312c60a45cd18891110565a233949e4233d173fe122ac9f2de2a79))))))))))) (br 153 (br 147 (br 105 (k 5 7 0x4bd8e8f083cf4bfa0f217fa5c7fa0eab25e1ddfe22a88be51eb7) (br 78 (k 6 10 0x83925475fee913d6aa6a4664a57d194de3a18e5ba1c7915a2d45323d6e9518e5bba62af911192911116ff8a8ab2f53b8ec047d93124325819214bdfe466024560eed) (br 69 (k 7 10 0x1ff1d1f317203190a98c8d5afc44679ea809f62fdff15222404ff90a2a4845295b156391116255c85221eb1119f1554e64888ff31c8896255a464245c7ac455245d6b511aa769013fe2a2ac55c552230c76a22bf32d5233d6b87) (br 168 (k 6 9 0x3e4ed3d46a9da314ce2fd761aa76a5cf21f2d53b52321107769197c8ed808bf7a8ff33c76afcaa404f53b4f2a91014a962748f945cce41cf2b5) (k 7 9 0xbf454286423ee728527aaaa328a9011df1942a5c558d53b64217aa117eab8aa4483a2eb52228e93d909538a90720eed3d48ec06aa475157d9391eb1744498a7b15af91d22e54d143b556474ed4b8ed54c8495a2e3fd07a9c570e79))))) (br 131 (br 130 (k 7 12 0xeeb725c1dd6e4bd6c5b92e2ad1e2ec34dfe9725eb723d031713f5b888a42ff4b8286a33f47aa41a72f5baf48c97a2635113a9cc662e274bb25c56a225e996a99084bd4d474bc5dcfe6a9f24a96975495199c8a6a8ecb05cd353a56d244b9772d90bbc58a7612e8f6193f8b88f20c5bb4e5e54c8ccec25ea64d6778f4fc41cbd3ec7) (k 7 10 0x454ff2b23fe42d504d56b17968bd0e6d590896aaa9bc5e2ae90bd92a2b0122a8c93f47c8fa1eb25551b47d012764d62f19588bd25a4e5515f454d2633179e823d8f872a266e6a8ca0cfb97bb43a62a5e9414944befb352433d0ff4a9a227a90a5cab4fcb5ab11)) (br 143 (k 7 14 0x2a44184aaa66a959518bd7d4104bd9c4ba7d9e3a58e27c57d519ca5ead11563ba430c4b96b2e2e097639af4127227aa9276a35f88be4242c75dc8ed7d864851d2cf1167867d9c88b1e761af3d3546aabf1109b678d53b53ecb8bc24b3a6e5f8e90e947ced8efb11d678e98b8768ad7ca7cbf97c0c35435682afc467a1a6d5446429788ed05374b5d2ff) (br 127 (br 136 (k 6 9 0x4053d4b85292a9756c7412547cf5f280c54bf8ee2fe02275d2bd10e1524fadf2e21c4dadc5b8befe3452b45d1ed5087a985bc95318187dc964250cb79595b3173d4ae2f05) (br 139 (k 6 9 0x2a4abb4c8282a33138aeb059cadc0ada4ce45ccc60a4c537908a15252d1a73b9eb544dc5acf556618910e69d2d56ee9) (k 7 11 0x81a0481cc551206bf2773d1aa4b4a9cde0651d2f10e4bab469b54275095dd3fa68fb97ade0b211d23bd6e595370b58089fc789f3e4e9b2add7a1d3471439fa5eb709774cde5a1aa9726292ade071d13d4bcbfab8d59b89089b5ed4c908bf5ea7c9bc0d6f15))) (br 139 (br 129 (k 5 6 0x4b5410cfb3b2f310cb67882b2c90b553f1916e3fa7f37) (br 130 (br 119 (k 6 10 0x2c53121298a42424a2cc5215bd3490ad64b6aed527a3c97a4f56334c3d22eae9d8d3a4ce48c8add26432f) (br 79 (k 6 9 0x19e556bf2b15aa68d38d8d55352f7c8a8d5d499c98d12f32ece3b1423bacebd88cf45449ec25962becb9c86a933514865e27aa928a9d88c642bf11356ae478af9c4b95b8d333cb3d7d9731) (k 7 15 0x1fd3f4bc18c87418de8f04bcde5a1dc9ccf43b97b3725a88d7cfe2246f27a8cdbc4f65a889975f478bfcf49697b379f88f0de57cd338ab73d97adc0ef5b222212b734d5bc4ada1cd3932ea37f1d29ca23679e888a73679884d52ecb44632088d9cc6a9a5e56272b712ecb46e6ecf))) (br 132 (k 6 9 0x11d3b52d25b314649ca22465374ad9c65a6e8cd644b6628cc843d636276ed5b830c877abbc7685d9535f7aa7c2c70e9bb3d963d6233d) (k 7 12 0x9e95d8caa4096a9cbdde2c49c95f96ba43565b219892d312d31414b6fe27d2f33ecf51121aaa8296bbcab8a94b5975f9e89f0d396951aab3c55e7aef0cb4f9394547490a58cb56f5f9586746c3a65aa4adc770b774e3c5459ecb9b84fb542a53ecb4445aba4548b5aea8a909944bdaa888b5748c632f9)))) (br 129 (k 7 9 0x2429f1964ae422630588b3c232b767cfc2fd6f3704ec644c68f2182851d5f828972f4b580ade3aef09f6387da7d9e27c82a2a3a50188a1d7e2428ac0482a23491f65f9018ea2a88d0c3bd9b378735f8772ec9b7dc956f2f) (br 125 (k 6 9 0x67b1cd71116b8a4c6d0924a245ea4d52b82c459f4708ea53151362f56f0567cdca38774d83d53b8c827aa6229f6b888aa41dece6bc857e222bd04ec1525404ee177054fc856f2f) (k 6 10 0x1194dc2de0284a335f12182a13472be20b5f30c5ac63a575f82b3e6e284f54ec9dc04214a963c167e088c053ed72fc2ff2517f2b2a3378293784b3e8e0adb1e329ec1437abe3bcc720aa95fc065f1b)))))))) (br 149 (br 159 (k 7 12 0x23649d1c1523dafcee232fb43dae15d8dc158f2f0ee1398d95277c158ec311b258f63a4835f8d711997a3a993a51b4f8992b526237010d335e37054251ecf2ba4864a1458ca42a90edafce63616b1d49c2be9bbb55210a7aa3d6b1b8084bebe5fc760617ea1a72ef1eb1b84adca388f9388f5dc8e8849ec8f5f5b868c733d8c33fade6eff) (br 155 (br 95 (k 6 9 0xff3dba44553a9689d748a992adc7f915818ad3a61f2f0c382905a390597c6caa884a43053b4fa25cf93b44b9f2768bd42275d2cb) (br 91 (k 7 11 0x31c639ec3e64e8ba5c5462ab08a8c552da6a7227230e2f058d9fc6393b3f880c745ee8e24c389eebf058da4e2a4c70d67f0637ca0a978bb3c4e62e5544860a809e6360f24ec56072f0c7398f9415092791d45d3d48484a2f054bbbc4764e2d484aa49e284992a44764a97a74fe535393a52eff) (k 7 11 0x54c14871fc4754a275725a9520dc8711549d3a425527f56b3c25eaba2c7f21ddec3092aa65e4bdaeb3087b0cf633eae2129d89cc162eef43d96105af909a3b3c87c5e36972361271b679de46d0140e5ec7))) (br 127 (br 75 (k 7 11 0x49d6661b546aa0b110d54162217f5f54c93d1dd258c5fd1f2628ee9d39ec88a7627296aa6adba4de444e944a3c222c3bf88fa232d20a6197f09a385fc26ef43222287098e90952484c44a1c0eee4651119e4cc764e16231986a9951b1cb49ea0b111da82cee2eb7) (br 91 (k 6 10 0x438ff530f63fd8c3f8765ed9c11e5b4ec6e277672789dd9cfe93bec2147320aa91b89e2764ebf2122741f9692d0f76340c9e3ecfe2229d4b64f5f) (k 7 10 0x2fc4fc3c5f99621ebf4e821f2f2aacd524bccb5da1c0cb0fa1f0e10e7b4bc9f4710e13a8721e9f6585dcb50913c7f1766196765c3d1f170af8f68725a1bc7b4ea3d760b5749628f618474f245a5a8f5989d3e5010a992bb57f27))) (br 163 (br 132 (k 6 10 0x3b53f1f2dc8fb543455a6a8aeac53d7a8bf33c1eb5d4b4aa1dbbe0b111572baabd552d77c9423ad74f97e35cbf10b6523b116784bae63f1b) (k 7 12 0x283452ae25d968d93d214b15bcb433e36fb141909352c65a575277a9f7110ef19e5fc9e3a2fd2f2be474ed2d65acf8dc04978a925f5d5a8c0b3cef0d30935bd7d3e18a9a96e976791177c5e5a13567c6c77a6317a28ed13261e4aef90c143ed6719eb14156e5165e4b6225452d8f8d120aed5064303)) (br 139 (br 130 (br 173 (k 5 8 0x6798e832375f1d288a8a8a9118495f8da5c989de4c5530f) (br 158 (k 6 9 0xd34fa5e09365a5d9e5361f6718a4e4cb69945574a2ddd8777d4c446ba42672263395851196d7c4f99e5b8afd8531ac834d4a45a7cb75ea4b57) (k 7 12 0x4c43c9761de8b46d2e2b45e9e555295a7392ce2dc9dbbeae2369cd254daf8b1aaf49514f22af495153b4ecb44c4cfa2855494bd9caa455e8a4467654c2dcab579cc244b69225f6359e8a25b49515db8329231571488af98e42a12b72a542554abaa6afd26224e4a9cbc5b98a9ad5e6315))) (br 132 (k 6 9 0x157658f58d93946d2b591aa0fb5d356222af45506364b455ebe87a3eed9cac457eb2b08ed2aea9abead2beb79c81d9aef58897f55e373d) (br 124 (k 7 11 0x4763751087ac8ad9bc8547dd20b78d9d3494ed62157c9a5d272ee7b2d09f2dd53af95f0e950d669215269a7e7611e65aae9f2a6abb3c698deb79ec544b8b14f93d779674f4b1678b52a51597d149e95f3796232e3e3b5251f6afc547695557e2a928972222a55ccb9ed7ce6456ef39) (k 6 9 0x12eafc543c97625e2a2c4a4c55222a33d46458cc55225f313a56b0f11b4f96e47c4e6a6b1d253b769631e48b2c71b7a8b50c74796f154e5d2fb)))) (br 151 (br 99 (k 6 8 0x13928a2935f2935b28b578dc142a5158dc04a2a4259d411da54d7c3b6be43a88ed5048ed7d053c88e9018ad7d411de9ac153b03) (k 7 13 0x28b4358cb187d7f871035f9fc40ec6adc3c8090f67881e1c40dda22e0b0f5fd9c1765faf9a61a69f15a936790511a54c0d7f5721e0ed26b054f99f0fb3841bbcbf17e24d9f0fab9dc3ecb327aae12682accbf87b5c12554c870e485de2c4bb2a45496a949776322a5d83fc85155496a790f6574e65d86f3f911aba76060b50dc7fc3d8c548fe4570f5f2024f54582d5e36b7)) (br 143 (k 6 11 0x2b4a13ed0f23b090ed3d52e445de1578abe57f772ce12f5543d671d24461e4f6ab5750eee0e946e2a4566af91d31d4a47d93d84c46becf05ac55f231df631e133b) (br 135 (k 6 8 0x2ce7725c426222ec971767782d5cab905446ee9390554c828f588ddd2ec315a15a871095690965a5e0a2c4a49253ee9b7712f5f8886ba4cbba5e52cf) (k 7 10 0xfb9dadc22af927a74c75115bd7c494cb76901888ed3e56e474fb15fab8eef961afc1a32d2d5038e854c04f588858ad42d4ad4bb45257cb3ca98adc467644492c145fb0c84d4c2fe4a88925446133bab8a1c2429b055bcb496a731913d27af54761216f3d9693d9cc44849095bc6ebeef))))))))) tree3)))
set_option maxHeartbeats 0 in
private theorem tree5 : ClosedState 218 (0x2000000000000000000000000020018000000000000000000000000,0x100820925f041000000000000000000000000) :=
 (br 138 (br 130 (br 121 (k 5 8 0x99c1c2a4f644df22858625296d24294c3509733185cfc4659150919a889ad3d4580a632f) (br 128 (k 7 11 0x276233708ed2498d5dd226b4f5144ecc6224cc4c57aabd6d2b97c5c4ddd2464a9256b727e9b97c4c28b338b8a7c8e7e186a52e461d1467c4c5bc766e28b5f4644762e9fd465f1b061d6cf626a55d3f98a5f5327f5b4cd364cd764752d4ce3707) (br 124 (k 6 8 0x14aa1227191a2274bd8ca145e94a2771997a72a30b95e89ca845cc653ab70912853ae906d14a856889cc2d352149d2a542ad) (br 125 (k 7 10 0xd723b514c48ea442e92228ce941cd33b0c3368b78e88cc6d4a4c55a4c4619b44db3d3aa1099a7f3183af44742e95148d356b7489dd4461cfd338384debec38dc7c0ba95a68d730c6198430ef685186a9569552a7315e856d54e92f648cc53b11) (k 7 11 0x13b5c6329113b8cd441af07a4a52d121642d1f9793f137532af3b4ce0f31122429111a29aa841fc95add866d1722e5a62e4c33f92d1870747c68917134da155a16ec323ad723a5d840a6d5a5ca142565da856e4da32914a8d754456a5b3108fa55da96a456a172d3172b746421c9334a5e8e91f3da6d3ae9))))) (br 95 (br 122 (br 66 (k 6 9 0x10b49493beced1e656931404ab3f12585cb47da166710b929f62350123a4fbed0b8bc6c97873c9c526228d8ba168b) (br 84 (k 6 9 0xf6a68e32f13f250718d830a364a8f25a94a623b5893892fa69174be4af3129508a6c24438e729a88a798a02ad0ea46d7a46c99a5f752551b11) (br 72 (k 6 11 0x11e7f0da7103a8e6163ccfe38a5446d4a4f927237191170b51af406f0dc5c1ae4a8886b8daf4755184cd2f3087137a8c328e2a50e2a129de622c88a1b1b3edd28d) (k 7 11 0x3e479a22951028d1758ba1642c85ab65e284811c41bd4a43a3c1ee4e85ab636266e728685cfca1a6242e5a99c5c8da1645ca7a8cbde62b44095150a35d26d1422054349c22cea40c2d5a0ad38c2428c973884f47cff1b5287324a798f342d5b4111b97a9a2925ea8e4a7495b5115a435d2a12a28491629b498dc451a61)))) (br 128 (k 6 9 0x3cd3ad711b8989d84a1c2b62e9a88895a5ec5c3fcbe4e1e69d8cae49a9352692ba8895a762248c2764f179282167e9693abb13a9fcae5e2338723254a7636a5) (k 7 10 0x8ea453afb0b935df64bc98ae61684bb41c4509b404a1aa1e12a956849c44a1142d710223e922ed06871267991e09a8d116499fdd2914e91d0c2b915a871e63591d44e36915e88c9c4ad2362b537a0c94a489d92c454af9))) (br 137 (br 122 (br 160 (k 5 8 0x47d3f5191f23b3f56ce4568d386a7f2f09147a3f2525e49e7ef3) (k 7 14 0x9fbcc92c2c2172d9294e29c96ad702910d347d2714d9ccfeaa5144bd5a5ea3b39738a6a3b399b90b464949274665f33122a714d56c270225285b0c9ba9ee2a11294bdd2928979e683be9690f997d5497cdc23f3b4bd29aa88722c97a0e6f9d568f94a57d5e897c6537a6894a17535265a4e63b5123a54d3f4ae5f01)) (br 128 (k 6 9 0x236f90e733d3626d6f1d09fd5dd3231274d69e48d419fbcc998bb176719384c88e9d28299af63214a8f548875b90d2469f1ce8f33d372f) (k 7 11 0x4ec745da1af30a32a2e95c9195d952224a110a23c439bd437710e8d5b83a573515044789d235d24750a915a88f10ea3142f352879a4a6b0a938aa22e5225551950c6d7a11da4909aaa0497935b993b918d747e6ed123e564a97397b4114a4750a1bc694753a5561254a855af9))) (br 151 (br 124 (k 7 12 0xa1933266a12678b4d9762352726e9fa669b2eeb624e69c95434de771713f7a9ae5d91928493a868cd048cd4676f31762ed3b4e93b55ea31f0da1cc36cec9b7a86d55dae938d34dcd6172d34dd470b03d5375f5460224f01ad94d49d3b8c857ea2f51ea93aa301a78afae63e29e9dae4f528a7aa775f2be9ac766f1b) (br 128 (k 7 11 0x4daf44796e9d08fada0e79a36a308b2762e1529d79a1c26d5a4eba43cd5a5cd3a22e9d888ad0b29d7391d35d7a3cd1b7a90c5294573a222b553434275768da964e2f5116b826e2ee78e92b11db5ab69b3cc9ba564667f1b7a9748ea0e79a372d) (k 7 11 0xbd1ae5ccec28d274cd3aa8848cecbd9f9411524e90ad19693356c99cec4c47250a6cbb74c1c989864ee0e1be162770774bcc9c9294e49ce454245cf3a08a79886f5ccd306fc3ae78b2622468375262466ca4c496d46522ae9fcecc349e826d858a7c6d531378dcac26f3ba892b459378dc5e22f5))) (br 116 (br 122 (k 7 11 0x8f85ad262e46ee29108da451a45d0aa1137468e22368d48d442927ca342d51a71a88b59885351d4a9195451a6d11a8ea154229a8daa2552f6baa362d67e6711d4a96a2d51a8b48bec4a4da4eca4c5d230d022cdb4d4752a34c8b29b5123a8530a2cabaa49855a4cd1d0426055114d34850da7c8539fc9fa498445a451b11) (br 131 (k 6 10 0x2ccb51272dd5a30846ab50a5ab0c569315a901285114eae44690a4352a2768dc5d6a45d111725dc753a912769491f4b4c323ed74ec5696a4ecc62e276220392850aad2763a9b) (br 128 (k 6 10 0xff2761972444e72e4475239aa669b3087da2e9b42ab449a5ab5088c5c968de3fc9d726b898c5d369d) (k 7 11 0x874ec2e67e1db3b30c61c766e13a5aa449dae456b0e4f1b1722dc47686855689b2dc4ee22b94e893a456b170b94e8919069b972852755a2e4d124e915ac7c2e53a868a7b0cb914f45d729d88bcc73a3e2cd0a26cb911147d86445726d111d78c326ef620cb97ca155a0bb98a6c47dda46a456a23a91262263178883f9b4cf50ae49fa860d3318ba6d3afb)))) (br 81 (br 179 (k 5 9 0x4fbec2632779a870b04ac9cd72e49b76a03072d62eea6222f53e67627259a0e9fcedf71f) (br 172 (k 7 11 0x4344e61a2a73b8cdc44fe3351109549194352530925435234115a3893920e859453a2f50d48cc42768ecfe36286554852a6733f858a1a8425d3354cc541287098b8a0b9d174763ef52362771b9f9258b9194349da83259385cc6c152f541ce48da83258fbe492943839318da6639c5f10937cfc8f33e4f01) (br 159 (k 6 8 0x2328e8fb5c9aeed11949676434a0c964e8ebe45c879a2f274754a6bc044062e45d0d40636152f3152b5a77177d95528298bcca09f73950e16f5) (k 7 12 0x9dd5e36e713319f3b76a03071097693b475f21f6a1cd53328699cc60250531131abd0c92adeab94f8dcec54a87337ac5c8b931555e63cc8b9ce4cde66fa781f2a91da8d439271742c8893b57e36e7155afa9ef3478a1c6c425da7c9eb3b42d9f27)))) (br 74 (k 7 11 0x84d045064a42d078c8e72f61a9115aaf90b2b84255ab51f68529a9c90b71408b5a088550bd4569255a87aab48da0f1d428abae46bc9d3a2d450a748628439e4e9d17ab51ae8ea14bb012221277da16b70bd48bcc5e9764ee670776893a168fadc4de168fc444ce7e4fe4ef37a8fb24ef341e0367) (k 6 10 0x262a0922fb15b090a97991b73a3e2631b4342b4e241c262ef50abc6dce25b0d0f32dcada0c962e434a0c964e1f6ad1f627576b7276524b9afc6e3ef915a308bd22e93ab50a08fab97b1739d3b01)))))))) (br 132 (br 137 (br 122 (k 7 10 0x23de6a912d79c9c859e73907996f4d3e892aa4bb29b274693949d5af9043936ad9c849cae4ecf07136888ccc8890d8d9b51e0a936d350d2732d519270e23c88b30ce55aa50b53ea1a24eef2fc1acda41cfcba4fc73c6d114792d21a951e688a354613f96a1a951368d09b8d9767d5b84fcd623d16f31e694a6b1b0dac8a9e22d3f110c214288e34ea23f0b94ce55a97) (k 7 10 0x3bd8b3e9aef31e7010f37c873be55b2508f28cb707d2451eb50bf26d46a51ce50b424e95558ab5f216e2ed52f346e030d13a13aa1568a5444990a19cab45daddde0c32d458a54db4d119369064449ca86fa4c461a0e9a9d0a988843aa542ad26e4c4839fcb5e705)) (br 130 (br 121 (k 6 9 0x2361628795895c650b6bd1c51d4f4cc30d3b8cd5e56ef15a4ca624ae3691856bd4934b64b3f0ad4453b92a564ee462844f0c39aa3297222498c350aa44fdea88ce63655d1946c50a661737) (k 7 12 0x1eddf3b0f59dc5c8fbed23262968ef509ea3d57522e1da958c9c56e1199fa6f0b45d473927e2b66e9d9378586794b2b77830d741ea8f264fa2553a3e4f556aa44e8b72647a5f94abb8fc942866e57e3e2bb1f7d88cc7dda2dc9c9b44e67eed12547825e6f5f1b56f4d26a285520db3f9cab5eb1b0a6a54da12e54c5c95c6d5a29a951379c8b333d52ad23e2a66e9d7d856caddf11)) (br 95 (br 118 (k 4 5 0x1351ce8f9ec47d52b312d958931632d8ba46f3) (k 7 11 0x28ca51358e89d92ab4438ef4951b4a92b46d254754a4b55b01129253174691e3e50b28e4a5350d4b4a6a5a86a548594d27ebb25e3642cbaaee2e8d21625c46d347dd750d8d97f0e28d8b9f5e61f225cb326ef9be9675d69a8d8888fa4ab79848b9cc9da3e21e3685a5c4b8b34088da5d3e3ed0e1e643c6d1f42cf6a90874edce4ee2e85c9d5af5)) (br 172 (br 67 (k 6 11 0x1625b7cc7c93b9c798509d479a74a57c89d24c91b9e030d11b7384eebe41a671f2be2ba671b7c899c6de615a972cc79a962ef504ac7d175b919404f5166958d8b379867bd47aa3eb14055aed) (br 81 (k 6 8 0x47c8091f56c744e9f62b492a75f249e030d09324f3b47e1a122958ca02ed2164dd3f8d847bcc9ac6e2e2733b19e9b35c99a963ef5) (br 74 (k 6 8 0xf6f34951d23a28493b9e1b011e647e9a23f1b0779dbcd2e46c4cc7d66464774b4b18e68da4c4bc7e0eed23679a9a2365356e8d1dd2e10162d5a5729e8bdd5661e54af5) (k 7 15 0xd17cad48ea9485a3ef51ea76847df280c34f53b6be17586ad446bd4ed20a668ec6c2028f5a9da234599f5eab725a33ca51069d86838a3ca512620d1e7d7a8b376bcc495f23e51d5293576c1c929da1ae39a5dea0f69722caa24ae74b468c7c25ce280bd4f221b354953aad)))) (br 179 (br 81 (k 5 7 0x40480a9493a3f0d049cee0e8594520e958fbb44fe163ed0b938aec449dce63ef5) (k 7 11 0x3bd0147ad485a4ea6bd47a8ed9c886a3b3551493bd686ad2325364e2772748dda27f2b19f2386bcc528308f2ad28a8d7ac443cc91be61a16a52be5018e89aceddb071073ee3a20f1d16e79c36020506774d8fadc49e76f306f1de764993b8fc1dda49d39216b723226b5d5364ef316d5691fae91fa6c45ea95)) (br 186 (br 81 (k 6 10 0x14f1741c3ce4e3b493bd62f4f12d24e4e838ed3d62e21679c9c869554edeb17bf88711af31da49deb17a7a3c41c7321cf5568f552b3c11ee78da16838ed0ad98bd62e9f) (k 7 12 0x3cc3e65a56c9496880a3d4a56c744b47c856e7478f34a8458c2a110ee756c34067468fa7b25693b3de613b93a0c6bccc96c951129a86c6d1e1669512b7799e8d19e7d5b8950a54590d4b984869317c9e55af516a4a8b35356e4ed5a1668f7985550d4acee0eed)) (k 7 12 0x3cc79939274b526aad7ca030d27288880a95463bc52be50156c7456a9a88879a232723f1b0e249cf346c9a9855a889071646c79d3446d2ead12b7799f11af877bcd1141bd420f893881073b8fa36b73cc5a8a94ac1e9a2d479a0e959c841bd4e747d5aed))))))) (br 141 (br 150 (br 84 (k 6 10 0x52ac49d08cd660eed07d284a593986f91ae5197e30f06293279792989c0453eb69ba4a2d49f4e6161d4b18694760ca4cbe0225e26f51014a55922294d3d86253018985444b7cdfd6928deb05) (br 93 (k 6 9 0x74c1d0d0e9838b941c49eb3258b8b526c97a944eb0e1af92b217f49c193b45e1a89bd42fe46839de16b494365f01023d875f4d883d7d2f47d6e12e91a6e6b05) (br 156 (k 6 10 0x2d44360ee925e2873583bb45a9368e8c1ac4e9619755652f5284364e8eaeab129286ba686f91517492576861c345469f252b28ecdeba94c142535b3e65e2d61a4dc7c9465ccbe0a53497d6e26f5) (br 147 (k 7 11 0x48e0ee912f4754a10a216eb255694145d255e814b2547ac56af90b128e0eed14a2f4ed4295f0a3ba9d25fd1c5fc8c2f6932f4e88560c5cba5130a5a4cbd6b0125e525d251d2f8092f85a2628f012035b162f94c4f22a34f25f0b43513489833a47ca9b2f44d6af5) (br 75 (br 174 (k 6 10 0x404f528cbf1da7a9e4769ea910f9404f55897f8326e858d13d61b591ea5aa2286a02e914f6b8a4a9ee98b8b98f83e56eb928e6f05) (k 7 11 0xadc14f53b47693b828f97a92444dea7691719f4982d4476a0a3b505a8a743e54a44e1a2c5da2035b3e5317a8839f2853d5111724728ea7ebe0a791177a8809f4c31d317202d1828b1768899d30d3b44057288c153a2946ba270d0fa61a2e68c144ac8726e2e47d86f50f558bb4f2216ed41426e2e76bd52381)) (k 7 11 0x22c7d80a2ebd02cd25f234dd244cd180c14828f98b89f22586f51015b96640562ed1f2749118290d1d2f9416d242c2c54af922305248f91d305a8888be50b0a57cc3485bd48885ed7d36474f55b94985c15222dd111eb0b1ae7ac347c9d288c14f225e9b25eb7262d30e9989eb511da28deb0b444c188ed1dd3011f24dc5baa34f61880d25ae9d89bc063a2d251972f97ac150b5d)))))) (br 156 (br 130 (br 136 (k 4 4 0x53c2e69efb0a92ce5ef5) (br 80 (k 5 9 0x1eb4d4747d9377aab44a5734ed2a42d4a3cd7a91232799137c85b595737da744ddeaa9) (br 122 (k 7 11 0x25c8516a2164290b27d533fb8a0452949204715682949a8f2b47c9f452a9223c8525e7e710d72cefe7da056a465494dc3b5472f54d4457e6e2dd0b5cc2a55fa8cec939f8a52ccb91da4fec2a8a8e5e91) (k 6 9 0x47461972671514a9f2475d3172a42751d7493730d13476ca930e91c6a235d13475022e45cdcc9348af4a48f9233753cc711da91b0913466a2295132e448dd2799a4528ed5ca4d633b)))) (br 122 (k 6 9 0x93d7d4f0ed85cfc86d641ce9da3a9186ba48ca6e262a923a474ed93876aa546918686195a8ea1461aa6232f27e7c91156888d561a4dcf929f11a6a3b13) (k 7 12 0x16a44d4af3052a8c2d586514add654ab114929d4b2f16a4ceee5554f13868a514aa310d2b54a4388fa95475928e2f6ee53c4e4a29452936a315f86cbc9bc4e3af905ec1e3a18693ad44d83a9d3cc8ec1e1ae923a2e51947df61af732628e89fa5f5b49586e71366bced1f8695f2f45c89360d6257eb257d2374cecafc7e0e13f9d91fc1ac44fe768fd644c51f4ee1a8ccbe16ed))) (br 90 (br 174 (k 7 11 0x10d17a7ac048ea0223f197688fc961a16e4b184fb7a90143448bb44ef0e5bbd6ea1aeed0e30d23a47c8fa14b798bd706b11ea4d447663177c898bb456be493bd61b2f1da92892c5df64960235d27292f586ba44764a11e5bcfd2f8c94f4ec5b3d63e14a8cbd51d35d7a23d25264e9186a91d2974983e8914ab0c8cb5c3eae44dca3abf3f4be32f51f2524f580c750b05) (br 162 (k 7 13 0x89be5010ada48e98fc144c55a76a9af50f5589d2434f58984050a4990d7acfc7ac5c5867ea6c7e0a3d46190d7aac43d61ae91297a8938fc148f9297ac4f26971014150a3e5055e9ce3a51322e8fc15eabb07687186bd5624044d9870d9788fb0c2b652f58294d0ea58a030d89aa41f30d40486917c1bd5622630d1eb019787ac35d228f2543494bd62727) (br 168 (k 6 8 0x17a177137cc7459535749624c50b4065eed23a7d92f85a024a51d89bd4b291da49138f94d27f1d7a894bd47ac7c9491f9a8f58ee952e44c92bd55244c8ba3ef54757705) (k 7 10 0x11d4c498af4e71018e91d82d245264a94a62f50f5588f5899d24a49dcd60a21ae725298bd726970ed5890d97880c3626293254d45eca60aa90ed4750a4757a73880c95294c5eabb20243480a565e3b4c1bd5623d6264d480c95d327)))) (br 84 (br 162 (k 7 13 0x529f61f489af43e88f38a95f230c9d25457e5ea51135292a932264e92aa180c34434404daa6a1a9512a50a7480ab5864349fa5ef33e627050e747d86ed20282a26445252274d2a298a02ad2f4ed17e8991ef613122ab4bd3b47d9863e9da47222445315686eca12f8bcc42b60a89ca44bd4d469134bd5a5ec469e29a7b25c469253ebe458cc53e1c5192ca58c4458cc61af5) (br 168 (k 7 11 0x17a938e761bb447c94d3d863e47cd3627051f680a260f67d2b60a17abf47c5355a76a145f8bd3b67f7523e5f91ef62b5253b45e9db7517e89a0a4cced9791c7dabe24b3f4beea3b4da3ec97d7eba1bb29292ba80cc525a7888cd5250bdae9da3b69b1920285cc53ef5) (k 7 12 0x1f325097a95f280c346b922436b2ed21a3e5314f85966387263a10da3e4c5351494c61ab1c194f4fc446ca80afc86ac6ea1631916331ac853a4f312cb1197bd44049fa6e97c65117a9111499fd6494d3d8705))) (br 78 (br 168 (k 6 10 0x1275ca6252af603251355684d94abd80c748589da149383898af602ed11161a3a35d1d2788ed251f4444fe328ee04295ae61a3b5d428508fabfc64cf4452e2b2c324b134757705) (k 7 13 0x22674a03251f280c74496b2978e7285764b858a5e89a3c89adc29ca12252252a8e4e3ccfb6891308748c9cf37492712e9324ec08c2a180c3413193a449b30e1a4c61621602ed1d230e222dd3542d1930880d251f44488da4889e48c8b9329013e901b49013cd748091788e050a3a4a140480c452e4d48fc657705)) (k 7 10 0xbd7cc7444e229297a689d30d1f624e932f61a4c616ed1d242e523ec58a5f0b9894d3ed0b8c87ca9a8d2f622534a6cc5191625e92b113a61af523a768bd3b726434ed1ea76e4d2e2f488a52b70b93d50ad342c2c5eb19ae89b12ab74657705)))))) (br 147 (k 6 9 0x91c4c3e4e9839ec3d456bbe1b3b2032b0b512597af5f224ab3a8d1325aa0cbdea2627aa8d25125489eb2f76c2c2771d5b85654658ce6160dea32de2efb) (br 84 (k 5 7 0x80c1537311f280b5c80c4c3b67242e5e44e4af5) (br 66 (k 6 12 0x4ac91b1695c7d0715a5a92958c4dd241d1177c145ac9b4ee2e1ec9b838d785be4858d726e0e29f052f4b589c0449492cbe1649480ad626f5) (k 7 11 0x494e92468592342c91a1649b4907a88e9546ba41f027311e5b8e93f90b26cce1363f3d6de42c6725e829d27fb1882d7489bd47a9163e4f533d5c5642c85c1ce7391f282a5244dea41529226f5ab8f941489bd6de3e5054a4f51e9053b45bbd52e45d0b1d30739a44748564150bb4905a88b92024460aad226b74b8ed102779db051f282d76729d)))))))
set_option maxHeartbeats 0 in
private theorem tree6 : ClosedState 218 (0x2000000000000000000000200020010000000000000000000000000,0x925f049200000000000000000000000) :=
 (br 84 (br 122 (br 138 (k 7 10 0x5bd4501053bfe7247d6e2a298bfc7f93f17baa8c879514c62f592862633729aa1c5d96253514045e90b56cc64a13f1726f0b8dafc16f1f7c9711965bd45ff132521c5294e6a245c8bd46022b50d54c2188548a36632f) (br 156 (k 6 10 0x10f82d342f62663451a6c97c7f02910a344c5bcbe7e245661db251da817cd845988f9c5617c8ad2f4ed9f89ba568f9c48fde519a6d445386d9f92e315f229d66a10ff5190f82852d3482c365f31) (br 150 (k 6 9 0x1251aa5296680da48b8ed45e121cccb2d65280d34568d76a894a033b25f0b4ad6f3f0a1c08a10e2b1b888ba3e71466a22fe02f91053fd17659178d9055664b31) (br 168 (k 7 9 0x5b88b429aa4a525b6a342fcc232d4e3684be2ecb24a8badcfb4d24a2cd7b1ce52ed17e4954e22c9f29d963e438a4b315baf48f90917ef99aa4a4fc5fa3e972ce520a78ba16bf1f687cbc4592953afaa6c1662ad) (k 7 12 0x80c943f9ff2916282cc4c69361c63e4fee245ca6dec959cd42588b12c34d14258ace324fc8ba5c16e732d62eb38085f9ff19203257c88ba6458a53252534d1294ca4abd20b0d14642cff5f92982ab6634508dd35454c43f5b84393f51a0ab73f89aa63174f85b99656c15de252b71f33b14d8d8ad65c5c76c2d7f09))))) (br 130 (br 137 (k 7 13 0x9494d8c84ec454d4be634525298c5453d4d88a532d13a4957a4965a25f31a6d448ca4a1f4a12b66234e1b39067cbe52ed10e4b94e0f6a79788b14f3b26cce07d3da5d6eef0cf19e25c88cf2fc25cfab7bb856cc4a1131569f54ef9) (br 127 (br 149 (k 6 9 0x1dca730e87a1c4245987f0e29e1e2de7e7310f438ad53a2c4254e2452f27d6e7f06a8fe8629cf6223495356e97) (br 157 (k 6 10 0x13a48b544b902b11aa6314e2c56e51a1c4393e599acab14e1a5312944b88a4fe8cb24c5191655e69b258493f4c5622eab7429ec439560fe51a1d662631525d4e9b) (k 7 10 0x444d328cb31259f8839988397adc3eb1a5453f2c962a70d51672f438c625cf68b14ec5a6c2eebdd356e266c49ecb118b318f29f88aacc0ad66891747d9e0634f9f41e53e5f08b34b3c97a3e54e6e7b9887b14e6926e2a17e4f9dd4acb))) (k 6 10 0x3bc4b5de222ef9da9415b375f9174ad25679310875bc963e19ead19e9d7d850d55da096cacf71113e0e69767b2c3d8ce4b922438e6b7090d55669f925a6ab5df09))) (br 124 (br 146 (k 7 10 0x1ff210a532c04215da29c9b5e9c44250e5287fbb4aa33cd633cbf8da5444d6e2157a14ecb1624694e46d2ab75a9f47f93745d074f97e41ca36bb148992f18b21242484aad711fa0c4eda0417f8416bc849cc4cfa2a6abcdc62d5451a273909b90cb66220421cfe51afcafc4c4ec8612ad) (k 7 10 0x84d564222cb58cd34a2a7240642ed06b9f69a4e83eb5c5fc255a6a8aac2447d5a4d8fb1376cd4988b58c8d7809191af01a19314650146cb442456c4d422745aa12ad08242543550569c6a379628d72960226e9fc4c5abfe3315)) (br 118 (br 132 (k 6 10 0x29ab728c679414de9a2265fa048aa86aaad28633e3683c044da364e6fa29a9733d1541ebe28501aa94d2cd153542352e59ab4485fea32b307a0c342fd6667a0ec5) (br 137 (k 6 12 0x24b21504538675b92e20294cbc95a77252431b67894db55915a6891b50d162a2ae0e8713e5392e236a78aa0e9b0ce4b8cf978cf9289733e36839f48a9074546285d92b3e5249467c6e4291) (k 7 11 0x58c3447eaa86ca521039d672f62945535a228ab333c2dedb4da49498a9434e487a3e8acbe5225f4922a536434125f291215692f254b15b88b4fd46255ab39868346434d121b6921a29231533ca092f68a7e28b2f94ace4aff))) (br 128 (k 7 10 0x12f20f212c25692f7391b4be1619e52a2c899f4b55ecb44256d46a5a48498a6c5fa957a4255b2514a14b2f7387d26cb1a36a51ae1a245a8d4b2d88893cb4929334526cd785c344d4a526e5e276a535e22262d72622fc59cbe76a511b5fc262f15) (k 7 11 0x859ff251fe5d54689c5428d6d389064254e43ccf8987120df62b4b732c9096e65ac412e53c44f66596f130ad5396f2f7fc34232baa8cb1485fe4548492fb6acc9d07fd15668392f8aab4495455992552a0e8acb6224ac4e54b3b49d1342489bbc455ae93a12fb1855a566425399f921213418a88ace422f0248c8509a6bfe1ad5)))))) (br 90 (br 153 (br 150 (k 7 12 0x41c83a7ccb0d54fb5c4ad254bd5a8391365b3c20e92c26760739ed2e7d898419ce1de765ad5f959ec48aadfe6b87328c5180f6f15628e773f077a24de3b92f3d92f59c77d4d5f2584c6aacd9bd5f2ac8999737b493c7f9de3bed280a5d36b7) (br 132 (k 7 13 0x8b9aa8119ed14041f7435b8ed839966a91d92ac426d6e678d54e56223a26ddab74ad9c475255b9961f28aadccb4a89f47ccf51d6433df22ddda3d45bbb62e4edcf131438ea1a50ccb769073e5aa3e64b211fe6599e50ca332d4e5a47f106910f6659cc496d24ca6d6f05) (br 159 (k 7 12 0xf94054682c94d51354654ee913b53cbc8e89f4adfe26daeb71ae678a1ab5071358b9cee9538ff35c9da6d6f1512f679434944065ea1ab47fba54e44c95bfc2ac979da6d6f4507fca52b86892a633b4ae2620a9b5ad3b8b880c9480cbe3b69) (br 78 (br 186 (k 6 10 0xa0d34cf05696f258ea32f910d3ccc4435a23fd628087998d147ca6235d025890d68ce41a47d7f8e96b925475055c92f3bc7cbfd3721) (br 213 (k 7 14 0x534cf1aa5bbe47fa2f31202a09171af1d22e8ea1a31c08f94c4f221ae9488cf14e5bbe5312787cade4e1ff81184569252f5d125749da244b122f318289aa9ccf24ab77cce4538d75b8d726d463e4cf4593133d0714e44d6ef9278b92a6a7bfc86b5cfe2dcab93c844586aa7ca712f4dadc9e22e1e44d053a52f15) (k 7 10 0x2834d33c2b63af919e3a4d5226b77cd14495d2768912c60a495f3391fe3b505449054b91383905679352e4ff475f32107f9a51d2e6423e68226c4da9c74a5da22e497a6e031505bc75f2768ed868b129f31828535f3254742dc974dbb48e9ff0d1727fc16423144ba6c4dade2b87))) (br 69 (k 6 11 0xd70e9318e73da9c7faac1af6b51996cf0e73bc77bfd4e6b86ba8ccb67e644d8ef3fe62314efa69f228ccb678ff1275199697c747fc4ca1a4f17b48ff3bc6ba7ccf908539ed2f32e2b87) (k 7 10 0x404749ea3bcb782cc47384daddfef921a76c1c7c9317aa0acf13e29c378f6b74d86b936b71d226d6e65a9cb60ef4dadc4d9ae67a7c939de26d6ea73989f25298b3c7a9ae19e71939366289b5bce43793e67c854787)))))) (br 131 (br 116 (k 5 8 0x13513f2d17245476d5d37312ae529155cced2709b5b94e2ad2f1311b4edce25a8aa6e2ed7) (br 124 (k 7 10 0x9a97592ac44c66a92c4c127a4cee3a4fcb14bd13929419ada43ece72935f8e9419a91347e4b390a9cdd3953493d064a33c4dd366a64c9c99642546569063b212828084dd0d27141afcec9dd9d4633c9f1377519f675893b9794728f312871d2625cd3e432d) (k 7 12 0x14ae7242d511b3ed3b739133edab09097da454e6b2192890c5c4dcbe2a525471139db9e5a2ac49e9e9f84ee5acfb3a8ca089bb48cf27e5ab127e4fd4653c9f9bc9f4bc4c9f9558a93b32c9b96cbca38ab26c27c984dd5456cb483218ec04809624048ea52b3a8c9d9972f44d722cea323a98ac44063a98cbc254774bc4d3625361504b121a49e52a0a632f44d22ed))) (br 135 (br 101 (k 5 12 0xf551b3c2e2abc5d0574a024e5ea3d69a1eb173fe2a262f54059ea728e6792d276164b62e97) (br 81 (k 6 9 0x26aa71437f93573b5c3fd4e39ccf6ba2c9b0ff1fe551d2294f52acb52eab12e539270f2737a8b352898ba5fe29d370b13efb) (br 151 (k 5 7 0x26e2163f9dd669f1014cb3c4593622c9b388859b4f626c8e843369ed5aa7) (k 7 11 0xe90b38582e5d26aa5c27dd26a9dd5613e4b9aee90ab4bab5360d34f8ab42c4d90b459754ee913629c9f45ab4d515d5c829aa4146b85721568971ce42c8585d2eb335c1fc8b24e710ba9dd3431392032144c98c155a27daa39c55a5c53692a72167fa7c292a725e16505477395f265ff7112e4fb540ee9f598b1539b5d27b)))) (br 151 (br 103 (k 6 10 0xf9404456622b5f20b639a9e0a1169980ae449d6e484b91df3176a0a91073a8e02a5089a3f3921a8fa2696ca6c25892d808419a7553ee62f5) (br 91 (br 138 (k 5 6 0x834888539bfc80a62f50792791b5e8ff28c4f4a88d9cd3e9b) (k 7 10 0xf51eb2b32d1b3ec2749e9b1d22270d4852976913829ec3d4960de4f4d8a0bd4da3a5010a25ebd43fe521630d9c9d3053dcfc90913af896bd48ea6e2e4952d1a280c757a2c44dc749cc4e0af90ef4887d5d49d4fc3eb4dfe414d127c9fa378b21a5a4a382d5c82a0244bbd361a78124434f023bd235d2369fce5eb31)) (k 7 10 0x770ef9d84acecfe1327b276a5080cfe769b1274c89b519dd66e709da6e2e26e3bbfc10a9b3f8d52643edeaa32b8a33bc5d669f0a3278391966d3785b1cc39a2ca34984d916411c43990145516ad4f91528a8a9c47b07b4da8c5c936ad7394349c8591da1a4e3924e47515a19b5fe225dea7))) (br 137 (br 81 (k 5 9 0xb71d232c64c50cf589012fbd418b174f94eb929445a3627c748b6ff9db5c3fd4e276ff47d6e9b) (br 91 (k 7 10 0x27c57e4e9f84fd2a1f3baac95a0c49d3f1dc5f4a81f4e8374f9ec244775581dcacab4985f24c48aac3e87d1291a9d1ae9f3d89bbfcef4d93c13a3a65a5f559963fc0bd2a41a444249e1cec52b4de7d3d8ff2371f29a8dbbd3697) (k 6 10 0x4bced25276e914e5ac5393e4bcec7f571fe738d729c99928d729c539b5d21ae9f6a9ec1573db9d3e27dae5384d4629de85264d61f46b8faad264f69767c6c3fd4e29c93a5d9ecb))) (br 116 (br 127 (br 150 (k 5 7 0x8fa5c3e562a094d908e422d461ed664ad6e659b458a8246642d5) (k 7 11 0x1ecab2dca71569721626cab1f8ab42d6e2530d133193d8aeca455c5c53c6494c2caa4c52913648c64356334524b6918cfc4841ece651ddd66495f245cf52af254142f64a82dd6621571724a94c367e791258ca621ab194c68a434913447cac482cc67249495ac649d1f59682aad353190a7495a4e4a62e9089727e324652154c4cd044fe1a92ca6168b)) (br 107 (k 7 13 0x9b058c6e8e1199fac5319d89b4ac9fa328aced6f0502dca394cfe7693a5627f258d9319094957cafca498cd62ae71162dca31d49fa9e5b9d8319fca1a6ac9a7e371714e13d364b8b714e4d92f4f3f85292f690db3114f9d94364e2f154fa3f0b) (k 7 12 0x202b3ab94a4ed727a9055f09724cab1ea939bc4d8c6559fe9e5ac9382f431831fcc63d49b37c6ca39f83f50c45c6c8d9c4ad64d3ea713e8f8137314a6169dcfc5047236cb44c6c64fd371f7a92d2173f10b9f90b8fa464eb713f5b96622b3f237574d925454598a4c951553ced27528b309d92a9d72e7))) (br 130 (br 119 (k 6 7 0xd51ab43039b3d2ecb05f499361224dcc4b6224cf24a2763a4fcc4e610691121b49f4859ccb4a6d2eb7) (br 127 (k 7 12 0x119071b096298d0c4a4b8a0494b44474849c49b53a6f31a1ab45389f4c89d936d729d472506f4d92e4ac8b26d3ed511953b2c436722633bab88cb5498ce68a4944fe8b192ca8ace4b0aca8e9632926eabcc686232715d4276577727695e249ca42d52571d17947e564da7e9ab7) (k 7 11 0x2131b039a9d5a29d46236735bcfc53d2e1637a97c42d464ba6d6f1f08da4c97568f55188fa6c98a168e89b58bd56e115569ab430d5a2abea3048d85212392f1b1ea1cd36b74f87326ca7b2c5c936a3286485f62e4f526e62ad53c5c35422d5b430a54fe8f1b2368ba76a34f9375b858a7c99262ad1194fa8c6784fa44b19f9094b53f98addead7))) (br 144 (br 124 (k 6 8 0x102ad0fe4fa3e7d2329129e2dd3e739318fa6c539ce25a9732c96ab59eb91aa1cf25518a7658a0aa71f49caaacf2b0cba9cdd6eff) (k 7 10 0xff1157fb548ea5a29aff928b36ac2439e1a2b6624353114186a62697f8b3315491ff0d18a56cc5362150d14d4c56ec548bb43bd663be622771b4959e4c4fa08b8ba7c65834e3b178db3c46e3aef5c84553f17262ef4d91514f8ea5b1b22f25355af01)) (br 88 (k 7 13 0x6ba7c5363a968ff868d726e02475170f7250953d96c73136977a89ccfc9da2f312134d7688fa548924a1ec9e14f273fcb67d19e7f9cc3189fdd62e9b7cadc9d8ff858f5349ae4d8fb26e9a3e44dbb672112f5136f914a7c9013d50967dd47c9ea33e13599289b29e36a319e20c9d11f7ca6d6e1098ca6eff53b2c1ae7b1ae899f94a34486a252ed5) (br 81 (br 179 (k 6 9 0x205eb2d0ff9d9f7090d73f99e5049bcc5fe19e6b9fc399366f56d0c26d6e22e7f3fdaed51274b59ecb1ae738dea788eb9e7e29493bd59e232b8a048ca1b411f3317fa3f39) (k 7 11 0x8dc344a67ef524a8c89fca5ea252f5b8a0435d177ad04448b940889112949c4817acc44d8cf8484db9e1ad1053d3c9f8b9176b8f525aa5236d767c045986f5383451d4c63e9b1368fbd56e2330112d8bbd4a56784bb44a51439f8fe9b2e5ce0fb68c24f52528b91b8ec05af59)) (k 7 9 0xed345010cf45602406369908ac05ae22a40d05017a91b53480c5448be49391f4da5e12b714e3d59e33ddecb06b9bca7202970e73792e4754e7ba19151fc970f5488ed3e68268d347c8f53e6c23e68268ce56e2c2a0bb4a0bd48fbe59767))))))))))) (br 78 (br 72 (k 6 9 0x539314fb2c2e5364f887559ec55a64224aa99475113252268ea55da444f96a8679f2464e99f8f47ca7f8f27e98c360ab7) (br 135 (k 5 7 0x43aac21dde739ae9b07729487899fe9f0ab83996a7) (br 63 (k 7 11 0x35cb9172b3a54455726bba432cb7208d73fd023fe23051ce538ff5b93113311664988f9889248891124cb4508cf41e235121a8ea2339c68b93feaf2f029e5f1d4d88bab44c8fab77f8ad2ddae455013e42646220c157321) (br 54 (br 144 (k 5 7 0x6791f1f29f3ec4c2b53e558992627d5bbfc8396ed7202b9) (k 7 13 0x23a769318293c76a3a4c60a97088a63053a49e262e926a98c1480c4d2f150920f665a7c76adc9e1a27b2acb90fa68ab4a09dab74bcb49a93182d5c5396e439fe5c8d53a54a2ac3dadca71628710eff294b91565b8877f94a5c8c45390e7f94a5c927022dc5ba1c74ae474a945bbfea214e5b9fe7d12e7fa1ca52e4f345)) (br 144 (k 7 13 0x1447b8a87b9887b2ddf2678a78393c1ee623fdf2678ef33e0f5720e7c99f2716e438ad1ecb77f8ad6b8ad20eab4d874c55055ca5c1da74cc4cf0d739cf64756ef914f072787fa24cf18af91af071da82cc6ae15aa713283a3ab79387f936ab2c44d9073eab4b720ab94b8942aca71feb72787fa2482cc4f933eae33c5bbe64e5b) (br 45 (k 6 10 0x1dc55a1ca70f95c9feb714a7c99e21c772dca7c0867a1c772dc76a9c9219e871dcb721a82a9cf216e5f47cff33ea219e871dc7fadc7691182a9e7357) (k 7 10 0x29cb70ef4b96e53ae45596e5ca1c4bdce4c5de9b15a21d625bbfc2c52e2c4b94394ea5101929da49531828a72dc872e49b1da829f2ff10d4b8d14394ea5a29251f4993445b82c82907749da3f0f96a9da3b61a3b51782ddc76a9e7357))))))) (br 72 (br 144 (k 6 8 0x11d1ea1b05166c51f282af45594e2add21d26d14e834756e494c5166d13a532ed12b4354d4b9f22ae0ed5) (br 132 (k 6 9 0x76a1ab706f27daa435da356ceb118a354ed4a8ed43d642adde6786aac4ab2dd3f1322247d178d88fd1d6f05) (br 150 (k 6 11 0x3550d3b4166737c87aa1ab741ece951dab1125769257c9eb2f12976892addeb131aa3b56f050d74f97227d665591709f89bb56ee9) (br 162 (k 7 12 0x8e9aaf904f8f243adcb39790d5891d3e492a1b314a626ed16e2dd2516f0d23f299791f4347fc6467ca626f52226a93f45c959f698a1b2f2c689c7cff5bc142cc76a9e1e44c354df2720a9fa631f5b8ed435cee9) (br 66 (k 4 6 0x829ea7d20abd1f282c74474715995647562ed) (k 7 12 0x2f46ac34929ea82bb467a3e4ed1347cf647d1765a0f7b1aa2665e10eab1aab13da0e65c3cac8ed3d65e354f5898ed1ab0d748993560a20abd0a5749ab0d25e74a0a58bb44b8d0fa3d5058e8354f665a0eab2ccb78684cbd5055e84752aab11d4a93274accbd2c5da5510d5b9aaac8ed588ed43487bd65e156d52322f49538a1ab78287a9f4ed0b14a8b152c35d35d)))))) (br 66 (br 132 (k 7 10 0x1eccb2dc15d0e46dce3fd6e4f0875b843bb51d8d996970f54695a414ada687321ddb5711b679fe778b710e7396e4f0f9679fe7799e8a3fccfab96c23280b5498bb5622b467aac8fadc6ba7e26262b12b60a6d0b32b459d652a3fd1f45e0a7f) (br 138 (k 7 11 0x12f1ce6b96e4f0e7a78b79799c4b9354c6de16f13277053a6a214b053a4c244c7fc14e914a5ca632fb49b42cdce21d6e21c439ce3b4d15b93d3f22e6888776a5c924bce91ce1db134156f511ce7fda4db4520e8b87cce507203594a826e62ed24af93d65e15ad77492b47c74a2297cc60a7f1ae25eb32ad0e21c7fc5c89b9d3f0f) (br 156 (k 7 11 0x1fe9f33ce72dc56a3a3d5da971d27a9db2717a569db571ce6b893678a12556e136872dc8b96e73e34678f55bc9c24d9e7387acbcff5b99e8a35ccf1eab7ab96c7684f99f51285317a84953144d3e671dc4ca1cd782c3c768b3bd4f94a8f916ef597892895b09c4265ea810e240cc511828b92b5d27f) (k 7 11 0x33c4db9cd712ab72222267da78e94162e1f4f5769a2404e91d31720ad10fa43bb6f66d1058b8a1769a21f51716250bb4d1b4855a1cb719e7396f6f19e26dce5b8642cdce345175bd44b61f3171d27ac9421d42ed0977396ed124d14769ea1f3594a8f94465e23e98c5e0a35dd27f0e93da5e65a0e4051113ee9b48b34c54d33d07a88872c5053a4c30f)))) (br 60 (br 138 (k 7 12 0x7399f4f3fc439f289cbc83a2e4a8ff8286bcdd3b20f4f7489b3fcf93165e7f0d541e264c5357486f4d65e6d0e733e9e7f90745c951fe8fc1435e6e9d90735e9ee93f888c14a79aa83c4c4c535a78d74fa3ee936dec15aa78b8b95b92f4459e263054bdfe12f4dab474a95cf45117355fe2b5ae2ccab2e26aab5363a4d55cc8433c87599561ce8bab4b34f8b906f36ab54f0f) (br 132 (br 144 (k 5 8 0xc5236ed15d4750d59a0ed507fae9513690159a6267a0ead) (br 162 (k 4 6 0x564768ed569aab12568fa63051f24459f13) (k 7 13 0x3bccf0cf3be3629f1bcf8cf9384732cce2527619e77c6c6e33e4e552b24d60b5d13b829fc3b562434a8cd6264c60a6d0f65b99628ea7c6d511b8cf338679df1b14f8de7ca3a9e671294f19633cef8d8dcaa44525ae8952729aa77053f886a6ab144c98a6b0536dec4d5da8689adb49dc34edba8cf1de679547799f5d2d8951da56c14fe26ab144c9ac14db57))) (k 6 11 0x6bd3cef10d6abfc74a023be0a5061a3a497a9f0d1ff05bb90535c82a031dc2acc86856a6cff768bd264b71da7dab60b311dacf2027489b86c1c1feab2dd2a5897af9))) (br 132 (br 63 (k 6 10 0x23f395b996838b7ac90736a542e5aa768b962929354ed4055a172c51da33cba35ab4c23b4c523ed536c8425d32529354ecc225698a6a9dab4db05) (br 69 (k 6 11 0x14f1eccb11744d37339373d997451fe678829629f3fccf248ff2dd5c3fdaa65c8489a0a44d0512941ba87fd5cb6354cb9098433c9f889173fd966d) (br 54 (k 6 12 0x769aa3b50dab8d5a2ac43591b4ecf66591b444cba2aaf13256988a52544ace63eab68a2c4b71aeadabc1426eff27d1f6aa228393715b4f8d94f6585cb5456c1456b14c223ed5416a321) (k 7 10 0x11326b0514d9da829a9414d47b750ed58a263b60a550ad898ad588ed1f60a1a2348eab115b1314b052546f45099629012e5aa20c359f55a132c5172d51061bc6b3eab46e132c50ea3bc9f3eab462a0a21ad531505c68ad96924c321)))) (br 138 (k 7 10 0xa789a0a35dd24bd0f0f13544e9e95a6e3fe5f210b96291a26eff2e55a9727626eff35cb99089b1746b1fe7aa1e5e142d711a50bd5d21af2b47e0a7f0b93fcf59785b94ef52e5d23fcd782843bfc47d6e53ae4d79085393ee932c33d664f94f2f458216ad6b9175cba42e4f64dd4fb494d3a68b131ae7fc146b8d55cc852e6d) (k 5 8 0x444e90ff59b543fd3ecb0ab26e8faddfe314d55c8ad6b9fc6290e15ad57f9ae1fe8fb557297)))))))))
set_option maxHeartbeats 0 in
private theorem tree7 : ClosedState 218 (0x2000000000000000000000000020210000000000000000000000000,0x820120925f049200000000000000000000000) :=
 (br 135 (br 122 (br 84 (k 6 9 0xcb494a8cbc2cc59cf64b011aa92862d15514565f3111f23f814894225a3ea94b310256c56a228d2f416633923e4ac4cd567928e7a1e45ea56879788729e0b11) (br 138 (k 5 8 0x13310f234dc4bdcf5325f3f17f23e924bcd729e7eb310191a224453197cac748ad997414c65f0d) (br 90 (k 6 8 0x40d0497cc4a892f166e9ae984414959281e6bb319793f4ad0d749cc7487725ed7a492f959de851d214681b8865af52ba892b3bc7f9cf0da08bd17b3f4acef13351c366339) (k 7 12 0x2469b08739d6685055bb45630851d253f27eb33bd0d4d895aac39d46bd37851cf4e944e3e0ad4fcac739ae9a91d3b4ada488739cd795acc2267721d5656966ef42ce4778ed53d2559842aac42d4674acd232d)))) (br 128 (k 7 11 0x1473ed3310a25b0548553230e75a8ef42a2a25ab521515988e71cea7a7ae42d4e642a2a132b3153234545ecc64a48e0e88b5c8a9521528f969157395311e3ed473f45d0a48d96435216a92d4dd3322b1788bfc968ff48e2a34474a7d0a48c4794f4d15620a774dc1d5313) (br 130 (br 127 (k 6 11 0xee9f5ac23eb644d465ed3e8b1175692d22e8592a22ab18b5182767254af45691f2d129a89a245e62859296b9789ed4d3388a6c3ba2e157919dd1ecb) (k 7 10 0x13b494762ecf1368e87789a7c44d6a4e8a56592688a9c23f5d5a95d16685968ab2cd2b257178a90d4ac95a5b179cb5c9ea4a566722436d97842ba52989bb49c93d5268a4e496a942a4afab73991a6e624c521122485314dce63a0bda3ce626ef)) (k 7 10 0x98a3afb3fc1cf39569967d855c4cfb1ce2cd0eff6ac34b591110a8ac75564353622b31115529a2273498ba431d7dba49294e133254bd664bdf609167bec74a4a45d230b8ea26243151214d9624a50aa9045a7e42d50b36a890af4e7569534cd473921613c91a2d3611ee70f67da1d664dc9b90a50a644d9f6874fcbdfeed)))) (br 138 (br 153 (br 92 (k 6 7 0xa18ba9c80b5c809f645df2b71ea485117cb3c2a7015e8b7405a228c18d0ab77c9112033d13645c162eff) (k 7 11 0x89b9c4edce4b85696a7b4f8bb9ecfb5b85ba0f1348483c1556ff1ce838cf7a8ab1564317a45d56851bdfe8711347d9e4762e1166a8abbba5c446429ecdc3393747d47177f91744c0d2bd82a02ff83a6c4be268b9ea1d288c5e022ac9ea432527a3e54739056a2c9f9ec452f7f93b7d9013a60ed70d57f8fb11788bfe0a1ff315045ec45ea226e723b171119ea2697bfdf2a5)) (br 159 (br 144 (k 6 8 0x5dc6a964739bc4b96e731d239cf639c4bbfd46978a783a6c5695b13192ced465dd1f5b90174b5c495078091f748a32ddf2b9) (br 162 (k 5 8 0xff0f55bd347da3e73ba48f9019e8a789c94504b944cff5ba2e3fdcf2f) (br 81 (k 6 12 0x25f814747da768327c74a5e7da268f92f7f8ff2fbd4679ce25c2f7fa6c1f69f3fe2e42cf91f26abfdce3a60ea50ed4951f1ff179d8ab24b3b8993b7db5c7d8fe3fd174b8d1277175b850c5d4eb9) (k 7 11 0x11335435d1e3d8f55bba4859567dc1c83907ac8f93d67a1aeb71f7078288f9ec8f23eb72170774880c146b9eae9080c1e0a35cb93d5d24c65e6d12a3550782a5e1aeb32acb974a1441e0a495079e8f574a5e79c69fc42dd21d2d739cf61d2d747874a26f52ee42bfd6e2270120305262e98388ccecf51ea711ea811fed11f22ddeb411fe7acc65eb5)))) (br 195 (br 63 (k 7 13 0xff41c7fadc2a694c15217f826ed6671ae3790ab78bcec32c4dced1741cfb90840be47dc04f59e88bc2dd3371fe41d964dce72dd179d8f53fe172f1f64be2f2b1ae73a2e4e42ce03254bdff231da829ea41646959f71f) (br 144 (k 7 12 0x20e6f27c839079bb3c5ccbd1f10e5b8875597747d3eff14e2e46b972791fe6baa443c691741cff378d78f86b9eccb41d364f26e979374bc921fe979646f3684ab5c53ae44a9664fa6cf212ad71ae538ff4fa6d6a44cd714e4fa6d526720e4f99e284e7445fe41e3e97) (br 90 (k 7 13 0x45c4d5348c25e6f7388f6ba2f3b04788f1e2b94a4ad17388f55c5023e46bba5a23d46b1ea81a087acbd131ff051a2e99893c3a5055297239d1f6b8d720ee74d8dc8f89b5257a3a501689372172f7c8ff35e2e67) (br 162 (br 54 (k 5 7 0x91a3e82c454d23ee90a77a8d17f8ff1b93b42ccf2f) (k 7 11 0x9da16e745c5396e152f53fdce4f1ce3fe2e47d2f3e4bd2cc4dc5cf23d4ff5499c689057c8b7274629e61a21e2e3fc8ba6d1f1313455a790e72ca743456e3d4f9739058ba149e3e5171014162e7c9e4ce21aff47c3e5019ea0b174b924405ce8f86745d01355fe39d1747c5bb0a6aa028bbfd3a44c9ea5e4bda32caee8fbfd5237)) (k 6 11 0x226afb9d1713b82a26ff226415f32f07fa2f314a6760e745d0b3b91917958e99b8b921a7cbfe5e22f4d23e3fe0b1126e8ba3ee90e99bc1ef66d))))) (br 183 (br 90 (k 7 11 0xe741c35e16474a52e4ffa9c5c3fea71f0afc4dce2ddfe20ad739e3e5653d273051ae52ba62f3b07aa3e7fc953973a2f231073d67a3d4d7748cf2027ca7e27370e98b919205f23fc5c9fef9688f917a7cbd682414ff3d6632f) (br 162 (k 6 9 0x1134bc273374be2625ef925ef591b9c7a9cf1f080c753625e8ebe54a10a5399ef9277015cc5c48c92cee7a47d234ee0a8989db9c688ba7cade5eff) (br 63 (br 198 (k 7 12 0x23e43d644ee2e3d63e48cd63fd0748d0f3d0ff9da3f0524635cf59bba42f622a0cbc9d880ced318288ba468fc45079e8556173747d2374941153248c5b4cc65e6d26e9a97a3edf247da21fe9db4474cc49d9f7111f69dc062e85131a9892a23179d86bc2cfb1f73d9b8fb2233b8f8f53fe463e45e8ba62cc47fd065e79) (k 7 12 0x2635347cada172f2173723e39dfe1724b1a273a6cab8bcec9ba3e42c529fe3fd373b8be7c23b3d20f59a9882d4e3e07a9ccd774c2cfb9b87c89b808ab82c5ca6a0aff9d88fbd53b3fe477b098c149cd66a613182bfc9cacea791d504a5bf8ab3eca5b58d72156f179d83d4b974c2cfb9b9173fe462173b18b3121a7cbfe5f69)) (br 81 (k 6 10 0x12d4d44745c9367fcc6a717052c2dce10d9ccc473c95fe14a21dae9f33c4e66292bfe2f3b2a6223053d6771f04c5db0d7f8a0c35ea4ec9dbfd0b2a3137ccbc42d137c9ea809f737) (k 7 11 0x19f2591b9cff123a7aa69dc5c7c9ff2f117a691f1ff058891f4de0e10759a1447e6e9da6a989e421cb93c916672468f91f9ba5dd22a7171fe4f4e98bcec88c8c1aee94f84bba59f37131829da435fe4f5137ccbed26d))))) (br 177 (k 7 12 0x16e485af2f3ecaf888a7b25273770a9ce5259ea166e1ed0b06f4f9673b26f5397bfca9874d4e6f071014ecfb20e41d426ac753609dba4fefb4148ebe54a10b3fd3c19e772f6b90520e82ba4679254ae5ef919f015c93706745d4c928de42cedff1720e5599645ced1da4460aff3d6763d65627c909ea5caddf71f) (br 75 (k 5 8 0x42e9ee74dc529015cc5d1f26e3569a22ea31ce8fc867288bfc1ff538ba3e3fe6f07) (br 63 (k 6 9 0x24aaf898a6eceff4ad2319e33e167d8809ab217f9013a60f371ae4eca526d9e4b4809f33ba795348ebe20b534edff1720a4e5fe7da0f1f) (br 51 (k 6 9 0x7fdfe2e3fe3f531f2262ff8b8f58fcec3fcb9a9a161370142c8289b90bfe7610e1ec8b4db9d07898fb495078fd3c10a17aa34da1dfe2731345c444435dc88a6e42ff4f8f53ee3f37) (k 7 11 0x11723ccf22e83d7c35e16898c9a7c5f33e2e44e0f4f26e9dbfc88a0f1f13b8587ac4d5f738e748c485ceaf89b1becf3b7fa0e4ecbfa7d5f0f95396e64d07378fb3e53f4f105a998b1b676ff8b8205f27a9f69f1f27692b7ab3c355463e6261aa21e346aa6e42ff9b91739cd741e3e4f))))))))) (br 144 (br 84 (br 137 (k 5 9 0x1966a9df0d11f3d9236a8cf9292586a16ed0fa4a8ed5084de442f5477762be43fe1a65a0f01) (k 7 11 0x274fb1f70d067a8e2e4b60ef924a33e0f011162dcad08745b561a4345697b2580892b1422d42d57c92f24aa312ead2768f8ad256721d4b516695978b347e4ab7232206925690d3490ba289528522d5768cf122b70ee9f89d98a469f1a32c962264a34da1ca484ec4507354ee2b4d29782bfc28cb73ec48d5b0b7690780862a8df2d7)) (br 75 (k 7 12 0x314fb130758381a52ab12b5aa07d56c1456b5622ff073c04f96a86abe4e962ae488a0ed711d3e58a314958688bc044dc749d9f222cb98893b86bfdaa2e483996c50ff6aa54445fead829133fc6bcac498d275769e41dead2dc878990720f1d10156c4d3641dae2ac4054288ab4b77f82467b779f3055ca743fc41d175cbe5aa18b451aa5b9d5da22277b14953b60a91) (br 156 (br 78 (k 6 8 0x20ee9216475f616e7d2eb17355feed276889da14eb9778889f4d5267177fc14315463fdaa2eb315b913475d2f9) (k 7 9 0x10d0c583ba46a97af90ad7d856ae5de2b4ae87a39a55ff0520a8e84ac2d056b8b11316597aad7fbb44158a262f95e8ff3e5aa41485a0ad72171d0b73e9aaff76a446a9d21176bc2c6bbec147366a9198bbfdda276fb11d5cbbc5e996ff8291741d1d12227d37133fdf2b5)) (br 174 (br 57 (k 6 8 0x7dc5c8b8cf1f7173bd231d10548e2e7dae43a69e2175797b5c55d3261c33e77574d8d54453e48c58ced6eff) (k 7 11 0x1233e445df21ab17808fb3be0ab909d4393649511106da2229f26c5696e9d3e9055c8ed16f0535522ff1ae3b522355112d47da44ce45d3725e53e2e3fe6f631f267cccfe26e9db3c9bbe488a5f23c3c7422f1d4d8f91df055c9053e5ae0f95196e56cbc5bd3482c95111722750e4db55fe4f)) (k 6 8 0x1173ed0719e778cf3be7640477c1662b91ce7d8fb8b8ad27477ad60e1f7173bc97a7f0748c74c7a7e216ed3ee5ed715a415114c8fb48c73ced36276d516656c453e0ed97c2c142edb091158ced6eff))))) (br 84 (k 7 12 0x82bbc7c841e7a4ec14f9405373110d7c90780b5c22294c15de768cf11e9fc1e031303aa6cb145845c5e222f47d25e589cc8d7c892af492ad60244c97a4aa315649616b7232d5768929c54924a91a762b4589f4b239cc44353f92c044ee4a54e2e45e671110d58a5f2982bfc465fe087a39ff05918ed2d46bc961642d058f84bcfcef39c9fade26f5) (br 66 (br 183 (k 7 13 0xe91ae27e4fcb32d8eb197fbb41571333c9fb5e2e8391747c679af137685ccf54927e2ce925ecc5117f883cc4476c298ce51177c14bd9365599626cd7998d714a6d27b33476762631791892a22d78582357ad709b91cc51d83892963752936723292cbc6aa0e8ca233d7fbe48591d3fe464dd0b1a226d6b231ae7fcce0e35c9faf4d189c0448d1f20a97c2d6624b0b7c90544ddef5) (br 159 (k 7 13 0x1f282b54809f30720e8bba422761808d1406323d6523a468c166258489b4492c043e6e24960244da231cc874d8489b44839d3013090510b46be492ac298bd52393202414f96a87ac64f9978f9267018391345c8bc1dd38111782a02119a9dad3b7fa175d0ff768a4dc4769d2b11de4a5ff610e731828b72175d7c90b44deb39) (br 153 (k 7 13 0x1ff173e48b9fe83d8c452b4a6a225368a3b4d1ab8ad24e648b9073fdf3511a2778a51648d3d5f2610d57ca0a9491a7aa443fd07235f241cb71fe7496529829ea2e4b11f3971fe83d8cad0f5899fe6b9b43fe2ea31ea914b856a5cb710e9f1f2ab0ff4d96c949ea910d727d36b53391d47c3548d7c8749660b171f268c44ff8123a98a2245e0a80888cf5054bdff5d) (br 171 (k 7 13 0x82b4489bb4769f22e483a62472163f1725982c5c45df282a0241501a790541e6242c8fc1dae1df05406263b4ef12f85a46f90f965c5dfe2276b2274f23e85a26ed0efa4c95eb931238f89dbe62e3d61647d171f30b1118bced237fd74292ff768293318bbfc89a62ef82883b5c9e93d39abaff7c8959f30b44deb39) (br 177 (k 7 11 0x678cf82c5c7c9eb0b41c4bc7bb5996859179dbfc8b917b491f45c7fd1468a2f812168b917c0da4da3fd071af0b5a882c5cff41c8bc2d226720e8590541e3e1257c9ff3b4ad0b8b9fc42d1647d0b769a23e4e905ce049a6890752c162e97) (br 75 (k 5 8 0x11310b3fd4f36a2c598ff588f95bbb441d1f82b447685cb55f23e4444b3313a60b17) (br 63 (k 5 7 0x85cdd2b2cf2320a83c7c748ef3a60a2ac5341c9da8c95addf317) (br 51 (k 7 13 0x39cff45c8be0442e8e8bda45c8d13495b1ff0b48d13a892344d1717244d3631b489327c89a6cc2354e941f023a6ba28ea7c14f91f2f59cad4768ff3be0a7a90b2cf231364fc5df2912266bad651dda688938b9472273722eada274fc99113a6ba6d) (k 7 11 0x3b445d074396e3fdaf0526e41e924990b48ce641d0b45d1af929e2ddda92bd474a0e41cffb5905688e91f37d24e2e47c9dad6a6df49376e0485a2e3fc52c2d46162ff4156a4450b1f282c5c7ca0a415ff51216829fe6136d74739de8b9fe41445e0a76bfc9b917aebe47cbd5461df051fef90e240bd56b39))))))))) (br 78 (br 156 (br 57 (k 4 6 0x82c5cef1db0b2170720a91a16ff) (br 174 (k 4 5 0x1da77c1491a16f91da4953d4360aff) (br 31 (k 4 7 0xe908112eb18b917435fe4c5df051feed) (br 171 (k 5 9 0x829fe414835f22e6bd24c541c478ff4f8ac1d47d8b9a2768d13b4fe97) (k 7 10 0x9dd9c9d9ff5f2628ea273720a7ca0f4f1f23b5fe3e50541c82bfcfe3d10768a5c7fa2e42d070deff518f942d07162ff5a91f42d073fc85a0e7f9371d282e748fe6ef63d3f9694bd8c749da26df23fced3e48b93e07158e735cb720a749fc7ca0e44dfea31ce3bd050f8f929eff41d4648d0b41cff3f8f468a5ef6414e91feed142f91ae4faa68b91727c0e2b2468ba5ed36f))))) (br 75 (br 63 (k 3 6 0x8394a8e9feab1feb7) (br 54 (k 4 7 0x354ab202829fe6bab47fadcb9) (br 36 (k 6 9 0x8bb4b63075b4dbc7f8fc749648d1023a84097cfa415013b47e1ae5cba4b246d5c1a6a23fd011f85c95ae92c91b33) (k 7 10 0x1111735720e7fa2635cff44c88a26550d6348c6ae20a7fc5d11aeda47c9053febb512161f8b242d17b19230fc594ff02344ed2239322242d17b1da49187e2ca7f81188f93fea22db8b15a4047e610c63497f1587e41cb351101415d23fd011fe048ba3e7fd766637)))) (br 57 (k 7 10 0x7fcec9790182c2c7399e3fd3e5bc8c4162e35e164452342dff5d25651d5f9192b1ff3b0e9368624f1d27fd8845ed26d2a2b52568b9fec624645d222d81c4ed235a90b48c91a468b75b7891a6c9f1fe3fed6a09da8bade7f81) (br 174 (k 7 11 0x3a474d8c1ae7fe4cfe1ff9336dec829ff3320a859ff69216445fe42ca0bfe7e345411a2a0cfd6a3e488bfe6615a6acbc82d34e9117518ff99c47024150b26288bfed23106ac5d0b7c8d7829173e5ff511f25c8e96b9014163a1aaf940458c45fe61) (k 6 10 0xb92946794b3311e5ba662e4a5ab96c6a9d2b514a6d11d7c9078086aa4af97fa8c20e9b1ce7d21e2626e3a5c90d7f8fc6b9015e8875896e8d))))) (br 72 (br 75 (k 5 7 0x86ba422e6f6abe44a6666895d8bc14998faf5196599623fd1342d6eed) (br 57 (k 5 7 0x85a7c508b3528ff42d3f611bc9d90720eb52f4b991a6c4162e858f9839feb1) (br 156 (br 21 (k 6 10 0x414f91fe42e2f6920a7c8ed415ff571da829f2414f93389b22e6f1da8291d7c99ed25255345eaf6f1177c86bc5e0a355057fd743feae3b67f2910db796126d1fab88face7ef5) (k 7 10 0x3a4ed13658be41f4a54997b0511d7c90b3be0a3b4d5415ff5d1d27690d82ca45b966f50e9416f63a4f9216ed0df05b78e93b49da6258be43497b05ab8ff1d28290542c82bfedf7b1f2828d5293057fd5eba3a5053b65247c5264a76e348f876dbf1a7f1725bcfc05ec244d368fd5dea3d)) (k 6 8 0x3b4e906b37962f90de8f963051da748ff475f28d166f5162888f5869172571f8291d3d6164bc7a9aaa32c488c15ff5d)))) (br 156 (br 57 (k 4 7 0xef829f31742c7c9d3071059da16ff) (k 7 13 0x3b5051fef91d2768ff7cdbc5c9ae47cb17fd8c7c8d7828ed415ff5d026ce240962ff829d2768fc829db290a214b0d38902f51da41d715460a3fdf23e5051da82bfeba3b458903051f8ed94941205ea611da7f9f23b4ff1f8f91f282bfeba3e5ea45d0725e82962ff22e839fe3e4ff0fcf50fdbc85a0e7f99ec63b4f9098c161a7cbfc44d1f869f295bd6ae2b)) (br 57 (k 6 11 0xd53a426e470727695885a2e49c690b45ea242d173391d45cff631aa74a0f3f07c9ff179d8b12832f858b71fe9f22e83a6e476f15a6a9d23fd1742ed2414b13a4c242c82c5ea35d) (k 7 10 0x7cb4497d04568b96a9d215a6acbd4d3a4638121a3e62e858ff45d0b0cda4858f97fd445c9016b91f42dea4f4434f951cbd052c5fe35cf51ae8d23c6b8e93ea7c7aa4c7a9f2a51f2808ad7f90183a6ede61))))))))))
set_option maxHeartbeats 0 in
private theorem tree8 : ClosedState 218 (0x2000000000000000000000000020010000000000000000000000000,0x20925f049200000000000000000000000) :=
 (br 105 (br 147 (br 122 (br 151 (k 7 12 0x42d4653be429d53350d733d4653c3428d6e538b08df0d10b3ed46f94d49e19f0d45d9c65843a8cb79dd4c2774511e27ad56e538cf16b0d2f417d6ea951cfca98cf9181beba92c3cf629e53eaf830cf2dca7abd6c6796e4793553dce160de7b2830b9d8a7ade3610d54addf6b30a78d8b0c35119d85aa3d96ef) (br 137 (k 6 8 0x8aaa4a3088d1ddeab2566787b33d2377a5c48ddea711e217677c84468a9cd9e1a2730b9f8549b49f99e29c562ad2e91216a0ad656b7) (br 116 (k 5 7 0x5b96af923a6a9392d450a6315b7a5ab30b34896b0d) (br 158 (k 7 10 0x16685202a909a498b732d4eb51de435095b8ef1f50d659aa42e369111e25ca78d8a96a90f3fc4bbbd967908abed6e455964564a276ef8da1c4e49e434f93b8ff0f99cc2d162b70b4ed1b598596730b46e7ea3) (k 7 9 0x8d2b485cb4405663fea6bd0b54e5fe67be446d0b1f684ced663fd0b458a7c2ea70d050531b4ce6167d8b739e373f21a3ec2d61a84ce56e3bcff122b76a8ff6589dc7cfb06f5b996212cf88c2c7d89fadc8aa1a879dbfd4767))))) (br 128 (br 107 (k 5 6 0x41d1b20e8dabe6f22283c3c999565e8a929cab28d6a8f) (br 92 (k 6 9 0x7d4b9e48ec242c4e93ee3a92ab4908b74eaf41bcff5b8ff4b94e67c5407b37a8dce41d1b6794eb5) (k 7 12 0x544a92d5211235acb40f3255691b41d6a23daa3b5211669519eb139c245b99625c7990883a3c974a84eadc356169758854eca869963ed3b33c8fb3a8c84a5ab10b14b96eb099683a4b21348e732d211aa83a54b13ebfc1eccb5b9564557a2dcb322d3b24afb09d5bb2c8393392aadfe10d59b561287))) (br 124 (br 85 (k 6 9 0x21aff22633d472514244d1777b542c5217f87b23ddf110cf9592128e161bc8f222cf8993d143217fadc2d6be91aa61de6627290d4f3627e5516a813beb643492a833d4b61707) (br 91 (k 7 10 0x7696aff0b540c1d130869553151d7a2f48ad25414b62f0b11eb288ad34a39fe6321a8aa1c2d6e6b1c5e9249459cbd7afb0bd5989151e7e2e4a725f4f8bc6c10a912e51317a6fa790b10eb39d289d3c7daa75f4790b9f851c97b4c5c5de271b42d9f2b) (k 7 10 0x284a919e33d163b9210e986a450e1d4873a497aa416ce24084d1d5229547acc2e4b57486f41c9dbbdaa47a9c9591141e162c43d9094b493571d289d14869aa918da5c538d79f84988ba4daf2f2f849a9ce7378e747891678bd1e4a523c67c2c678b943a167d859a1ccf3dcedfea3))) (br 118 (k 7 11 0x1564789765a449085ecc449a9c5ba4aab25dae22f1d13f25e7298c348f89737c85230b047a5ed7262915b89153bec988ef658cb22eb7a689733d234c6724ac2452eef8dc249889748d316a85a9469e95b3ee42b7a6856a5c21d96ab0879e9622c51f90adc86919435313490ea39c82a4871527b90adc90aac908cf4c52243a8e4a10ea32ce1dade5eff) (k 7 12 0x20f1d27aff3ec47841c2cab5b841adc8723d9610659eb6b77dc3416aa5139589565aa461a484ef45ca6a2f092460875992e8bada1616ab727ea325e770d7f8538871429da456f0d7db5427a4863ab314e5ac361619eb38d845e929da9c48addf6e9))))) (br 141 (br 149 (br 73 (k 6 9 0x27c8aa9c8b91d2fe2c8ea1223eb729c9617248c74f52fddc4b8cf5391f1eb2f5b83e5058ea947c9474560ab94262f4f0bd1f34f1f3315c9ea33e1287) (br 37 (k 6 11 0x7ad7dce2b62e631ae55e2e3d5ce7309e398af93c1f2b93d4d74a9ad2f3f8cf4bd0eb722e7384e7375f658a91bc7f2d88745c97adc7ab9ce6a7) (k 7 12 0x16f2f12f1722e97d5c25d6e21d9f47084a1d130be4462616d0f77678c7877053ed1f27e8fadc25e264250ecfa38475114f96e44d4e44d2ef514722b5f8990ef9738bb90539c750951c84d5c22af940542ab8f94165a2129f65d3e2e6313e33d6e599172dce7398398fdf61ce970d747897438633fadcd76b))) (br 119 (br 132 (k 6 9 0x8896af92ae8fbb41a33daba6610e9b1629f9bb9c141898b1acd7dce29c67a5cb4a62e7ab8aec855929a67cf66f3b262a7b062b4b121eb2314ed90855d0a65bb67b17) (k 7 11 0xb52463a89816b394dcc44e56b1d13e53c4dab0d1629084ce5f3b528bd2d490962912963a4b5215c82152f45484bb94f3989be43493a0b53992f218e8b52431d4b573011524384bd15394ee264c51127ea7a6f2326f3b9e8a714f134465ef5)) (br 139 (br 132 (k 6 8 0x58ab225cb39e890a9e6248467cf66eed21a4866e98be453d961673d4c4d52630dab858b3c6aa8286a7e7701) (br 107 (k 5 7 0x136e909f85bb49da5a8893b769117dc145a8b53990a54846ced4f4fc88ae69da7e2b01) (br 142 (k 7 10 0x254fb41465849942a733e770116e5389d4bbe47da0a25c9f7ca9425b07748972ccfb76a0a5dc4b9bc65ac45252a5c942857ca444992e07250be5ce4044890a48405c5a7a952cd9e2f46590af916b011159ec153e9b) (k 7 9 0x14efb14e678a92153ef90852a53e2a4d24ec043a5f625f9b0b128e4a96a7df2115bca229f0b58686f7390b4c52525b374fbe676a51f64ecfb82867c948a9f692d1492a5a2de2b4f121928cf96cc5f225c9d2d42146f5b9112854e67c5602b9)))) (br 159 (k 7 10 0x10b0d742a3f05097adc5ea3e9f6ba16ed1aefb0694150f41d3633d7225c47adc17b1da384aaf646416769f6bc0424a4163a9112e53a6cb9678afa8eb783883c75311468acedcef9054a9e1e4ed1347d6e2cd2f2462145456a48ce60a9f14686842ce60ab76b90f1315ac35cef5) (br 89 (k 7 13 0x10ea789186891a4bd48285aae5f253d3b12d82a031d1f309a3847643012124ee3af99bb3c2921eb2dade3c7a92180dfc48603374f92d21aed10ba4bd69e4ec2d5d30526a2d692f597b5c849f67ac7c4250e23e91a6c7aa1357213370917a92384a1d3e0fc6f1573d94f43c8c7acbdae2227ac8d4f0f047692850cf8ea85d215798d260255d1d4245097a96d3df307) (br 79 (br 124 (k 6 9 0xf544cab84bc4d099b84dc7492c268ecf2124ee26505354cc496fe434bd16b1d89ceebe1d2a4c4e8e42476a3a1ec875ec4e6ee7) (k 7 12 0x6b9db053ec2f5af010d73ee0a80855d3787931739aef51056bc057b491714c5ea4157a3d55f7387d9577ab5c0e6917aade5e55caba9ce78788abd63f0d0abb5d0f33e124242d5aee98290f0da5193187ab44453187af5ea1af2f0a58799e6bd1df735067d749723ea984a0a26d3718fa38a9a7b5c54c3e0226ecf04f6bcbdf721)) (k 7 11 0x4759e9322a346924cd3b868cf90adc39da247e4241c9db5e1a970f91ce2e50ecf4987cb9ccf4b9232be87b9c73b3d4e41c41e7a8f14783d7c7c93b475056bd3c4768ecf1eb1f5b814653b460ee90a7ade1633d211cf0d84bb45e90f47e1af516e67bec3b6762f62644efe21337a3842d47a7adccf838cf28e23e775f73be49f7b))))))) (br 132 (br 131 (k 6 10 0x2b69b4bc844756225e42d111355bbc26e5a3989acb51d42a2a21491c7454c9515569ab0124648d1d5290d24a899338bcf51d62892aa44c56289ce48ea5a855a92144daaf9090cdd3388a3efb) (br 136 (k 7 13 0x24aad054a7d4a4ed2ec51338a9219288acf54a08f5488742cf58aff09f62bec1139bb3c9ba66ff3bc42c5e7a0ff42cf5218e83fd179ec551d52be41631724b217f9f6d5276999538f93b4f49dc7e2e2771f9091f7d8968db3d0939ea5aa5059a7e2e5391f4ad2ead77c148990f44e6a47c8fa1f3d44e564ac95cf4a28ababc4ddef5) (br 146 (br 138 (k 3 6 0x91abee73fc68cdd1f) (br 84 (k 5 8 0xff3bc485ff4d21647d3b7facca507d2b60acf203231de13bc1ac53d485fef9) (br 156 (k 4 5 0x3bd3543477b44b09a2988ff1fea32dd62f9) (br 174 (k 7 10 0x12143cba9fc85a1e3463ea31624ecacd14b64f5753fa421eab32961e790cb0961e2569bc84fe2c4b32dd224dc9bc2d2b48c52a470f3c9cc8f99e91890b54f55990b48df243d051a33d2c47f8f973a8d4a6118a5687ccf5ea2960a85) (k 6 11 0xff19f2b2ae679cf3523e95a26ef1ce96ac64f6aef92262da663bd0d878ab877d5eea5b1670f3c9051f33d3f8f94352220a89bbc43e0277cd43bcd74796ef94293713d7fcec9ac8ce76f))))) (br 156 (br 81 (k 6 10 0x67c64aecc5da32d332633b7fc5c44dea7dcd465a669da3e87839e771f7a9f64ecd57fc34898a9d7ccf3fe2ef9) (k 7 12 0x10504cd8a9f8b9334adde7fbe487bd43fd5653831662f91ed62ed08ecf5fe77898cf44bac5da3bc8125677c4dea4ac7fc5c58bbe0aad22e1f69f87898ac4f573825e1ab1415fed51f613d7a9db1f958ff8b91f3d49dbfcfb8687a9f444dea852d489a2e7fa55f2b7)) (br 106 (br 171 (k 6 9 0x1230977690d7c8b325e023fc5c1ec91bd439c053e48d3173c3c4f96e7ac7c276b1869234cd3b8b839d742b6624ee1aa909dd3dce8fa5e42ff) (k 7 11 0x4dd33137b1a673b90bfc90c7c48cb376923808cb24698cedfe7cc5c10f3589825d9696915809f29f8ba1e13390b9ca3a6e4de672d22e1dc4ba6ccb90cedff6b080e053e9689f9d87aa7e1e1369f2dcf53ee3e2cea3414436768fc85ff4d)) (br 101 (k 7 11 0x4ac2153f171ea6295a398779ecf942cc416256c5d3e4394ea52821eb41ae8711ff75264ad548b739cff42c8c3b62e4ed2b77a3e97226919332dd4f262416467c94a9f8b898cec2b52f332764f62f2b77855e633b27b3720b237f882cc5238fd8453ca7a9c1b49776a7c55e7699bbe2e25cb7276ef8f9238789bd4d232ba39cedff4d) (k 5 7 0x11f99a4645d5789aac3d63e0d1909edff3b26e4863efb))))))) tree7))) (br 135 (br 81 (br 77 (k 6 9 0x7aa34de970de1be86263438587711d308ea6fadb9c4b91722c8592e839ddcecb07f7389e15c6f8b8574584a9bc7b3ba9c3b92d1edfe0978b50c94a2f5b46dced7) (br 107 (k 6 10 0x809ea4b1eacf080c5c9f95dce39d9f6b2020ed1722dcf1b3ec7a9295ad1b73873c05053d65e7f9ec224ee3d64e3d58a1ea3fcef0d1ea96c5ce22548f22e7f9dd52ab) (br 82 (k 5 9 0x54a167722e809fe8f0ee8ba5c3452eab08d8b912cf0f608b3793147b9c7f9de167da36b3) (br 92 (k 5 7 0x3d47703b98502b303bc2d66e70778b9a265966971ea45d26a7) (k 7 14 0x1572d2f4e721acb0a909facd17af8ad54a043b91261a888125e82127738f3171ce3cc353f98844c5c44c356246c67aa6bd14f3f26249d630d0978c8c212f1958a822a4549e4259567108f45952b19891b80c5cbef5074cfe1665821616b31660deb34f90b3f2370d08559933215967da37177a885ab485aca739eaa72361ff2d39cf585acc3fcee33c978bb2e1273))))) (br 75 (br 116 (k 7 11 0x2470d4844d9a22e4b19dd2a19c431ff634f87724c23e2e86bd516ab1152870d7383b9170d7a88b49a9c688f54a849c5d23242f345b2c2337b968853d4863147fb1a5635c39d453f858f58d8b9075969ceff3d5163446311a8511a859dc46bd44c4ea37b9d36b3) (br 130 (k 7 13 0xad3546199e59bcc2ae0e770b94a5099ea6246e02236cf30eae1370746c89bce9285242839de44de71f20e7790746c6a904b1809e6932029c9018d93979bd44cece45886cc5ea0d58ba166f24dde30c39933a1a0e8d8cc7797602cb) (k 7 11 0x1da41e5a8ac041e6d5848f37693c79842c6c4d9561443baae7b0712142bcdda236a8a049ea442ad1765927564a6cf5e7417a8f546c55c1e029514e101618f553a3e3611d42556ed4060e232ed1ff0d2322127186bd5e6b121a116f31219ea3286c6dda46e0221af346deb13))) (br 57 (br 83 (k 7 12 0x1e6216d7216ff1337fa629b74af4798ed4788489f2111685ac5aa0f392a2a18ce23da6c92a2b0b74b9c7489b19f0980939574adc5d2b28ea6c3486a563706d86a2f6f1d24250b4ae63217fb2c74a0a4d874a964e3b63a3a572202b12550584a4c42454ac6362628da13174344cd1b8ba1b6f65847c5cef11958c35e622f2f2630556826d7b3f2628c931a8a2b1723293c35d2f5) (br 89 (br 116 (k 6 8 0x10a3ba641ecfe950de9b20e8f047af7234d88f27ea19be164c656e711b12c3bc2c86122f53388d184f29f) (k 7 11 0x1fe5cd454113256bd48a9522f4e78ba9295c045687fa7c9920e9b808d527c8455ce71de027a8738ef019081352598a82f50cf27d0a73821a7cef01979e4778ee41c689725d1de791de691de5a46d7a45cd77ac148da0e1079ea4aa4a14bd829ea09b91a169f1bc6320e4b4ed4297a351fe5e8d77ac160295)) (k 7 11 0x631dc3a4a31541c378c27d91a8909e5e55f4a92339da27b12621422dce95a2e953bd1e0be670be47c5d074fb0c262839dd2622c7f1dd3624c9b7785e9524341a89f177acc4255eb152563ce2e0ef0d24f2b2b7172886f42bfc0ef3182bbd1ecb0f54a8a91539f828991eaad12184c1d3ecf))) (br 63 (br 116 (k 7 10 0x1ea26dfe8f0774faac2362e3ba0e53c3ba0e46c418ba6c3bbfd3eb307b5288d4a9231eb170a58be545998485a4a80cf4739dd36d70f5a88d7858f532d364fc7aacca89376f309430617f9ae6f3cc5e9ce6590d7aa6e72262f58a8f31be4ea7) (br 130 (k 6 11 0x46d669f126cf18610ab34f8369569f33eae671aa3fd967706ab0cb3778ab1aab34f99f1723b071ea08b9e8eecb7f8f51163bb2d36a7083a5566539013d456bfd36d7) (br 74 (k 6 9 0x8495140871a0842bcd223cc42ab642ed04790d5140853b2cf3488918492745430e1665a0491a0bd48389954cd1548991eaad41e2a2cd0b01) (k 7 10 0x3ccd509e93953090cb166f3a0885a46cb98bd44e6462ae0e67bb4344322cd532df6d344c22b5255480bc95078ac045c896d045ecc5ea1eb3d15325153454b46193715808ff354a88a7a08cb26662f507b53bb49392d548cb196434b62b013ccbc6a9da35cc31524b4ed42a2a9b80868a4f092de939528ac046a95aed3c8429ab0909356bb49f21)))) (br 69 (br 84 (k 6 9 0x15dde5987b3145287b3e95d968f0a52b8ead7126355569f1ea26e463d5050f3151fe7ac8cbe1f4f652566a70ff659e6cf) (br 138 (k 6 11 0x30c7984dd6d2b97acc3d55a26dd2d722e3d5ae14a4dacc80b0c0f397a6e7a2964ecb73a3ccf15733a2e4dc7ac5d8667a7c8c8cb2ca6a294b921a8bbd5e63cc2bb2d36a7) (br 147 (k 6 11 0xad8a51dd6661b9c1ddde1d2753156607b4e9f43da4477a959639d868f166d70a558a123a4f59883dbb479ba458bd69a202cb212f591a9c14f01659e6cf) (br 66 (k 6 10 0x8593609b9ec5c7777a3c478529bc3a9dd6661b9c61a7c388711eb77258f52f9fecf20242c8d4c92a618c51c55622536d7) (br 156 (k 7 11 0x3d490b2d13062cbdda828ad7a9744860a245ea951ce41596b10775e84da9dea2cdce27a3ba9d96e91e66a865b4612136ff828d73ccfb19673bfdd239c539675b1af4d48ccf7689b102988e9a9af48c98b0d05a37a132b7a8ac3bdaa32cd58483bbbe0a354ad768ad1decb1235399ef37a8d71af0b31427d4e6ba6dd24f) (k 5 6 0xd51e7051e6ed0cb588cb166f3a092f98bd44f88cbd5315386f26daee9)))))) (br 141 (k 7 11 0x11f171672d136538c34fc84618b36b8b37ad74768d72e5d23bdea1271714e47acc24d365399e61a7c564146bba4f530ce4186b34d92630cb3478498c27da6ccf30d3e850b34d9261ea93538cb2cd1e1eaa705f4db0d3ea9) (br 153 (k 6 8 0xf5539eccb19e0fa952454e2a5151b50747880c94d5227074faac41cc34f874af48bb2c54bd54e11f1de4651225ae9b) (br 177 (k 7 10 0x3ec4f8bd1e6f5539ec1ce77778775391ecb12535485ba5ae24e5512a71538d51fee94f8cb67aac3ed6683874acc989da829d24fae87d95661a7c74a3c83966d74287b2cc82c1d521d283b5c8ba9c7a9d282a7e2a9b) (br 33 (br 189 (k 5 8 0x1ec23c7185842a7c8f62aac3fdd23a507278e74dc53d1d17ad86bba50791a269b) (k 7 12 0x53b2c479353187a9968f3883fd0a9f62aac405a235c7fa9d7a186d739d661f474a0e8520ea730c85ab6b34f90732dde9b09927c8f558b341d36099409224f8f547aac7b0b3478e941c7b4fa6e2a3bc55936e915641d36ed2a69f96677bd67219e3fd1e3fd3eab083aacc34f8b341d1e107c5d4c8ac2d5b6ba6d0bab)) (br 189 (k 6 11 0x24c24d4e1ea5f3fcc34f8f5254b11aee947aac3fcb330d3e3a51efb07d5395b47b2c33d66498f524d4e3fd3e7b1253a6a621347ad86bc955b51e463a50720e44a9c839d2d71d28f27a269b) (k 7 11 0x10b4fc854924e3ee5f53093859f665c5c7384db9c9f429253a4ed938d12f4b30f5405ce8519e3b4f553c9e8a525052928b87de7ea6e93d6720b942c947397aed1ae98ba435d7a65c144bd318bbd6bb75059a6dae24d9e45cb3478ff4dc7b20e9b96661a6d0b4fcb419eb30fa4d9869f1664f9532cc9fb7aa52790867d4c85acc859f69f9a89325a7aaac67b2e2f09))))))))))) (br 141 (br 143 (k 6 10 0x2cc54c845b9664fbe442bbc7d8ed9e87daa642829fc2cd0d4852b7692b7a8b9172cf7c8e73e50b77a5c33d66a3) (br 122 (k 6 8 0x11f3f4ac4fa7e4ee1ae716648e1a95b5ca7abe28c5bcf5053f8a35653d4151e26f3d4fc5c45d014c67a8988b29453a5d62ef) (br 101 (k 6 11 0xa5519054bc5d2b24e8b1ce8385bd4e4b96f4f57e2e6f14e45a567f1ce3b4acbe5058ba3c26c8b5890120e4bbb67a2a44d87d244d64aa5e42ef) (br 115 (k 6 8 0x4fc9ac348abec8ebbcd515a8a8a34863a244a31171308f9cac61af90ef4d85b9c44f9351e1033d1df13568a0a430d12f3d4a972ed) (k 7 10 0x4045f55a49531a6be45b91e45d3e67bb45bbbc67a2a1de6796ee616ebe19e1f9b8cf226ef4b853a4e3e501a3b3c33d3e59c1c12e6b678975bbbeca9309f33df233dda3cc59ab4b777880c5c809da7cb3c254e62c52eef49823b018b93e12e6b77b3c0fb018b89177add0b3b))))) (br 147 (br 81 (k 7 12 0x434d5242f9076a05f286a2ef519ead880cb51f3d55639df6d70cf3cc53bfc79a2e4b15a4a94e14eff599ee7613b67c5d963cc9ba63390e759c961639df6730b37391f6b94eb91fe23c268ea3b87547acdce0a945a3c80acd9ea5) (br 137 (k 5 6 0x4ac4ade61a2cf6596c8391765ccc39d1e0f579a9dde8b) (br 88 (k 6 9 0x67b2c930cf1ed1e4e926b712a49a9c354f39593b4acf6858f355a5c538cf0ef7aa9de66a82951e53bfcef23253b3d968b) (br 144 (k 7 14 0x34849ab49e2e9d455996414acc30a73d99e5996c4c8d13e4b31589954853a4473a4c9e20cab29cba20e7cadca72cd2b6307d1dc832556e53ccc3b90639d6632d4e2dca733d2673126738a733d968b0b929daa3b51d2e85d1da852b52a97) (k 7 13 0x10d2a4f521a54bb467966d10f53b5524061a2cda2730d1798d1928cf65a2c1ed6e659071863dadccbb1a662cca7399163cc95a16b710d769eacb4b83da9cb3068adca732cda434f6599fc8a90159a2c79a0e3bc95add073cec65362a4055a979e8e73bc30df2599fc599cc42ced4056e3bd963b51579a5eb295))))) (br 153 (br 81 (br 156 (k 5 7 0x8f9eb0d11347e62f923e7d9e6d1089aae3e738f939d9618af919eed3fe7717) (br 138 (k 5 7 0x1050e73d503410ff869058bcc49aa1a55d675662f011137c9f6d1) (k 7 11 0x233073fc9d8cf65c5c90913475f247da21aa79a0f630ff9faae7918a68df62e3e5171a27c8d73fe2e4f20e7fa3e7a9cf3f0ee2ad3e1ccff8bd5f268513e41c9dbfd1fb187a98af927c79b46fa20e9f5683fe5a7aaac9b156cbc98e73d49dc7c838cf8bb2f4a970a77f83fe5a8f9eaab3edae276ff45ce63fd3633d4aa9))) (br 69 (k 6 9 0x3bcab35ccf082b3eff928d733de72d1de6795a3be4af518615b25354f353b9c7382948f61c5ddecb) (br 63 (k 7 14 0x34476a2ea922f391ce798ab2de2e6b1ce769e625d078b8cb0d75bc1ece10128c547b0ef659e69723e8bbe6b2951ce6593b39ccbb7861dbd0a1073cd0a4c9ab631df7d132344d2ad1563cd369d8f339c5b30d976f1326aafa56e952e0ad80cb50d3b468a1ad51e67cc955321095cb468a433b7f87f92261ade3e47dde276b73562f05) (k 7 10 0x8f9ceb719f5b0d72d6b7969ea1dec5add4f8fa6c7c8f317d3bc1e5a21a90bb489a9ef98f9eaab1ae1866bbce5a1aef37a8d58fcac4f60e3cd075399e20c76a55134041a4854dbbd6f3b08fa2e6f0df3d11777d652a3be0a0a99dbbc4dc7e424ac1151e8fc5e26cb)))) (br 159 (br 81 (br 57 (k 5 7 0x1e69b2733b277070539ec80a4a5b9dbfc83bec538b3739397f87ace59f0b) (k 7 11 0x8f9ced726c688e2a5102f50f51ead72e50224cf58091f27ae76887a9c43d5ae5ca047db449f151ea22c8faacfb6b873b5c7fa9d3633d4aa927644dea2adae1669918a3fa5455a16815c847aad4a0d2950ba569c4599d4389a21c5668d4da5c838f33ec4192a38bfc58bd4d239c7f8e78bb5c68add3639c3fb5d7239d072ac68b3d4a85)) (br 69 (k 6 8 0x1ea7134435e5a7ad0c7f926969012c5ced51f63be5691a27251ae679264ac59bfccf12b3490142b5e5a35dea42dcef3) (br 57 (k 5 9 0x13b172e70f55b9aa42c9b208f52ec14839e695136479aa23de683ac48387f27c95bbd6e6b) (br 177 (k 6 11 0x10b0913463e569e641cf3b3894cacad41cf39ea549593d9ca9a405aa4ee0e79ac41df435b9173fdaa8393b42de7210d7a189ed0d6e6a9e705) (k 7 10 0x15a798f3b38f3454ad9ea5441c8a476fab12866a96e79c144dc4c35d1396a3e7a8e750c41bccd51294d95707228b1172868f368c8479c1513be847e0a90a6cd723e7ac4d5b931a235e861df3b12b9ece485a57435b880ac47fc15aa2870b1673b276779fe6bcade65b))))) (k 6 8 0x4d52126ecf44c3ce022870d769137cc1c1cd1e2ad3e29420ce79d9cd9f1714d456767c84f6a7370e626d533b90855a14cb1573b8bbfc26c4dc3521769ea14aff44df31f)))))))
set_option maxHeartbeats 0 in
private theorem tree9 : ClosedState 218 (0x2000000000000000000000000020010000000000000000000000000,0x925f049000000000000000000000000) :=
 (br 129 (br 93 (br 135 (br 115 (k 6 7 0x2432524e8ec344953251a0eed125a28c5465fe4b66224296da53193ba426d6a4b69e9389b22a96a966301) (br 139 (k 5 8 0x3f86ad0d2f43afca1a5e6588751a9c5e64aa4a621ea87a19013d69e9f1154fd2d262795199697) (br 151 (k 6 8 0x939bc3b64e7f9ecbf08ac4dda44e0a44c76c9d7e34d277fa1c34c9b2fd0e20b57262873b83d93699136e9538afc4e0e9f) (k 7 9 0x11525c2b14e1dd2e7b11349d2ea30ed475114bd7c41c7720e5197d2e41d4f4723a474ee5dc89d5ea625a90bb48990f05a3a7c9394711649c8624ee9379ec37a8d4e1ab57142539ec22b514b4aa17c6f3ca8d2e24f57152218b358895acd0a7b26693a8d0eff)))) (br 143 (br 119 (k 3 6 0x10509b1dd314fe0ab7) (br 95 (k 5 9 0x518f9afaad2f0fa08d4cd5d0e4b8a332e4eff07fdad46aba861fea392a5e2a296be59717) (br 91 (k 7 11 0x26305097a8f1382ba44bd052fa1293892d0555213058984ec4d0943825d4cafaa71320b310e31d4dbe42d65a86a0a1d281414f625ae94152e41662147058a93946555212929532362b4116ace8b53fcb5f2ff146588e91365fb690506d48a2ae941a4a28258ad53f0b15abe48bace74c552a17c7b25cf94548bcfe26f5) (k 7 10 0x28c55d5d17234a8abe31a6c4c946a91aa659d3190e9a69f327084be6be21e2e2562e49590b54a893a24f4d96ba5fe971a64c68e438e94b91d0e97dcbe0e24a7dc146a82591a6f65843aac4b51be492bd62e9f)))) (br 131 (br 151 (k 6 8 0x7d9a6871063ec9da0d2243936b70a8c75f69f0b0d8d4f252b1a6e3a2d4f93a48abb66222aa52e4b092d546f21dcb7afc7676e7) (br 79 (k 6 9 0x1152bf251568bcb476917528fb4dcc4438b528f83588f918b17ac94f51e430915f4885f5189b5881062f4f51e431d07ce0d62404f9ac9153e51174cec4eebe55ca38c58b99d564ec76c5d2f13) (k 7 10 0x29e76e722644cfa4dadc49ebea394e439ce113afa8e97161215224dadc2e5d2e79f97c2be879d843a5e2e2431d12e25ece908fa43c256e2b274ceca1dbc84ace26d4674cfdce7f16248602122ed5593b44c44dda9113376a6d6eef))) (br 119 (k 7 13 0x3b92e2954f0509782a36851474f9fecb01ed4f254452f7f8a744556485470f6a725d3e090cc65eed73a6444ebe50ece486ae3fcf51fe7aa244ed364ad3b7a9fe97a6967136b14bc8489b2463b0513382941425db139f844c4b234899dd22485133e913484974dbb44bd37013d412e1a8967d25e9bb4886a449b3b92f88c1662b7) (br 115 (br 124 (k 7 11 0x18a0bc4725e5f8da1426c5cc6d157685ac95154e9150f642ad65a137254b57ae91194949d8a84dc5c9c9d47497287768988a526e4a26ca33b137171d56a2448713b379313fa6d7aa32121375f3193124498a6d7ab7) (br 128 (k 6 11 0x166d521c9292f8e874a5eb598a6c13f254bd6ab91274d52f438978b969456760f68745e22455d24344565f1d4c8992f450c96a9c5ca1959929d222a5d1dc8a8d72d97ced46a5) (k 7 10 0x22b1914a4ed67250bf24b695292b4bd668ac44424995dd4a49d3b5989928f3b213299f897bfd098ac34434979467b25e7e43490a5e9928d2559897a130d123258a89289126cb997a6426e5e58adc26c4d9c61a508991d572a398bb42733f8ca2a4857243428e7f197f886a944352e16b0d52da427694a44a586a333f9387d4b44bd3b48a368abb490af662e9))) (br 127 (br 91 (br 47 (k 6 9 0x414e92a654f57131d2bfa264fd31cb88ac9489cc6af3b085af95fbbcac4d931b9821b879da6c8aa650669cbc20c86a5dd22630d978f94c64327) (k 7 11 0x9726cc61c4449a49f8ca7d3d9571d33f1538987c3f4192b11333439132deafced2b1d22a6831ee273fd791c26df226e2a20c4ba6c2f7f0f6112833f87b232958ed98a0cd2142329ecfa1968322a95162894380cf159da0d376709f96ee624e87558ed0fab53d47482c9b5da7ad045ac643dc1506a7)) (br 67 (k 7 12 0xe91d224eb4a2b3b6ad5c276b59ac7d6a855cd7154c5321369d64dd26720a44d334ad276a92144ca3aaf0588895c6527749ec20d362342da6c7fa8911265a644498c364f2f28e2a731115a989e2e0ff5110dab827b3b4e5e4665614b4d1532f8f73193b2c21a8364c7b2cece137512a55fa784d90d30bb42da646f2f85497d7324e831bd4ea3) (br 83 (k 6 9 0x28c769ea495114693b4dd446594617f0d74c9c5492b494f5a88ed3d64f4124a0c64fd45361067b54c1413a7b19dd24ad276593f2127b13a469bd4719) (k 7 9 0xbeab25ed3131a78be1bcd32bd1c26cce29ecb28cde55c5c9791599898a9ecb0dea30d641917578b86f93afc10d31b56ae2271123293ba4ce21b214144183ee5c8ea7c444652723293ebc8e3169ee93d91949c6291a4dd3cbf0d54e67e9d86f9397d4697)))) (br 139 (br 79 (k 7 11 0x4144c54a8e9732527698a3b1912f8297992a3b1311d7c897c753182bec5ca4a28ab926e624c4aabe49789bb48987f0b54c9136aa35195c91544d0943915224b34d9154748abec6a9466f25d4b010a999a6a226a3968974d4a7cb4a7cc5964b5315b92d4c6362a47f20a89a448aad64af5) (k 7 11 0x43936f90438ec9bb3a5d1509b3b97f1127737cfc4890e7f07f4890e4dcbc28c659474f378a33f8fb2dc9283ed54fb769413ee0244e0a6f97a9c1dc3b85e861fc9514a7714b25445462951103fab88953e86d524ecb31836a5a848774ea947d06d7a8d57ca44de53cab8fd2f29f1b25e88a36850abb547e2265e3d636990a1c544ee4eae2964e4bb2d0ebf)) (br 147 (k 6 10 0x1db693e4889f2869db2f0f95195f10f3b6aa22ab11da6850a44877c8244877cd7cfe23a7d0ee53a44748fa489fc1f2e9489137a97e7e1bc41876c34e93e4de1ecf93fa44989f220c6f89a1e5eb7) (k 7 12 0x829bc832a6fb099414be4c6764148a9325ed4d3b4dc740a72fa1da626455e769b41828cc48aa5a829aae93e417e2a7c8b5245129b20a449019f951989f433a1cdf131133b94e1f33b0ed46ae455d1a54c4d0ebf))))))))) tree6) (br 93 (br 135 (br 130 (br 75 (k 6 9 0x21c7f9862cc95438f31ea84a1e860f68730e6a7f23a7688730dea445fec53bc2ceee588c6378b14388523d869b) (br 67 (k 7 10 0x30d1317a1e7314262207b3eaa5eaa72268484d98731153138083b98a4dc4dd221462a444d93147aa44d4f3097aa7c292f5548f5424fe424f562afcb3897a648f698a710d2c9a28f2229505b479e67d54949485532c49f1214b6da14a9896749a8cbd3628c9f222d517a88cbd8aff) (br 83 (k 6 11 0x4745489931a5e27e2e3bde64bd171eaf3cf9cc122f51dd3e1ea9f3cd523cddf13133379e68487b0c6f30f70954bfc549ea1e6a93be22c31154f9e61529f23a4f8d5963d4bd4c9469b) (k 7 12 0xb155cab07344de617d1355afc2e71618ce623ccb4d8ed3a62626d434bcd5136cbb3848c5a97deb772629b28e549de4dc4eae9f0fe3bc4489b4286d4584db2cde354a33f91c658d528ce632d36774f89b166ef1364458aff479530549dd3e7312554bfd7f170fe24699cc51d09b3bc4d3e474779353bcfa4dc4c77b0d1f07)))) (br 128 (br 138 (k 7 10 0x1279299617aa714d5ea1e5eff2829a898af44d986992a695a1e5ee7142738a739c53a3e4a6a890c9dd20aaa725d97232625297273847bd451b9e4a186e797845a9c379169f23c9765c5c22e7a2a33d4a822e2e95cf51a235aa1519e9e49ea2d2d52898cf498cbd7a11e4f9cc5285a23c2dbd8877714a5ca145ccd43ca6d3b11) (br 90 (k 7 11 0x61a5eed2623d54e4bbfc17b074f874af4cb3d54e2c4e92524cdcd2f232925e93d495ea29c9765c5c58899749464ac97d0f5eb985ec8c515aa92c5c54a4f2912737cbc6a1324dcbc90899979e47f972e9266a3b68bd147172653a1d253136a324e61cbea6e7) (br 132 (k 5 7 0x9952b2c25a215cf3583bb48b9075ac505353cd0dced50cb0a998c6e2e14f2546e46f5) (k 7 11 0x98cd47f986d510792a6aed098c5d35889ce768cb39e1b452620fb312366d2a67b11b428fab37a893a26ed22e29b3d88bd6a245ce7166468daf50f659bb68aa90854d62641e4ea2a1a44c25e8543bfd7a246cb46deb2d12f495fe899862561a44c4c64aff5e8a2bfc7fb2c9e9537fb9dab21)))) (br 122 (br 132 (br 75 (k 6 10 0x12d1645b62e26ddf5d1625f8b144dde5993f3522e25611cb8ba9c4854e448b549ec448a245113ca54738959231b8ba4626d1321de70d) (k 7 11 0x29c9aafc53596436369f22e8693f4344ac5d7e5391109b65947174f88dc5c3b8fe53bcc9ec45dea51e691923196e71daa70ab536664ca7e6a29e5648cf31414ab9e1a282f3444451ce539e5de7b22221a21d2a41ba98a28cbf1f63ca1d32b3)) (br 138 (k 6 10 0x45c8eaba4e48ea2f512a879acd2e9111d74a84ae92e22e9748943410f3a0a3a17f4929c5fb2c5fc962f3111693a865e854cf6562fc544f245cf62f11) (br 84 (k 7 9 0x3ccff2a2a524b3f0d549562b31238992dc08ff4d6a250ce42357e56cb31a68dc8c91d1469a373923659ab6a6d467b112728d95d88853d650e5653d518ef21c9f1168f5887946d3f27f5d1fe1b62f514b57f31) (br 90 (k 6 11 0x21ae9b8ce51911d9c917184918cd44236978cac41ec6d918a74494a22c9ccb52e1e71312ea30bda392ee93093d44d2245cef58d04659237490d588ff45d4731) (br 150 (k 6 9 0x45c3a56661284167518cac417e8b8b925599df3124648d2a46d2527ef35994186844e82f37789ebcc9ecc5198ba442944a94a711e69124a4d5aab1a0877d7474ab3490e29cc366279) (k 6 11 0x10d13d368f38697b311e64952b7fa2f1917511b91a633d8b93d77c442f4a9c34a8a7f6751888d1cab23f23136ff21a77bce7a4aca3a3b0d748ff48c5ec76264444acac4f8ed4b93573acc89bbd0b39)))))) (br 116 (br 127 (k 7 11 0x6ac944ae42ed2572d04ca7dce48459cb50e39c90cb5114bb143b50a39d6a54486aa24351785288a70de970a287b788710e89294973e81668590a1a8721a9796a6c4c6a29692129b5397898b9c979589729ca9b9e7f1912121862c846ace447ad45ae1c9e8b392d44f24744368a910ff211ceb5458434aa8b4ac3e97e634e8a9cae5b27) (k 6 12 0x1454fd210a559a425ecc40ae2b4652f130b3a487f90c9c2f54e14f1d4fbec8e876accbda49130ed2ae8e979ce3465a8ac767e869234c44dc752744e4307)) (br 118 (br 131 (k 6 8 0x589152672dacb0c3b9df27282508a1ce515a4891aae5b1d2a22862a17a77a3c918bd97a7e5b13129869358c9434ce7a27f194f65a435970e2429154309) (k 7 13 0x86a66524bd1669ca832d1ce99166a39284554da9a8c91859a1d0a5092373a665e0fb192424ae32e724a4ae332d6abfc29dfe8a8872e51d59bec465669689527f194b5aa4653d1cea18dc248b82ad252d4383b9ecb37788742443c4cb95f87faf44e966255359188b8aa854e4648ccb44650a3a90d4652a4662aa1093c64d25cd252ef3)) (k 7 11 0x1133ec7994229d96ff24a41c97628ff47d2d5ac249698689815afaa725c9288753e1ae722610e95738954b9175fcb61205fd1d0729e6a958a78b9aecc62f117d94754cadaae56e8ecb0a09e53254d0ee714e939ce1c43ca565b0927aa9892a62bf2673d8ba422bf3d95c45fed5)))))) (br 138 (br 131 (br 116 (k 5 9 0x11d11f5b9564393f61b4493c348e92f90a1a4ece7277572771b9aa7c93a764edce39e5eb3) (br 128 (k 6 9 0x4cd3e6893b49d674912f5993b1cf334fcd44cd3e97c845566657c9daaf4f3f94346d334f899bfcaad3cabd7d1e39d3397c5c4254e266853cc51c24e642499262a71ceb54d9720e75aa7c9729d4b3f) (k 7 11 0x434fb13f97a42898425cf0d799f6d52b645d574fe76535314e52115269d253f99897799330bd98cfdf705266599434f9098b8509a493a3a912e67e11e912669b2e44393634493c35225ca56ce2cc9f1664fa1c426822e54221a216333f48a56b230c2e67f318285e8773f13f7fabe9f8988ba0c99b9e5eed))) (br 95 (br 147 (k 6 9 0x1175c891a2ea952c0445cb62ad4273be42471b73bec48ce77ca1a1cf235988739d1110b2510ecb8bbd422eae55d9654ca9a2c42c5c47946b392859ced3354e2221a8b2ce5eff) (br 139 (k 7 11 0x1aa812228d1634cd52ff0a31fc6d46bd41168dab9330ff1b849514cc54c6dea870c5828a92144393ec511646ccb4f86b1b5528d7aa445084ead2a4aa6022362226b011018dbd44b552ff1223894280c249a08d5992a1673b4c553012c69fa36f512d38a22f9a889dc6e3aa510a20c429b47aa44429fc2553242d7d1a3d4ed1ea7ca34769ea7fa1888c066ab9) (k 7 10 0x166ed9d88d2648b91d5d3304269b671ff574387fc252f1f095966768ff45d5d0e2a5571fc529fea14454f2f04455323266ff2668dc24e655c8dbd499c250e424235f286bd5222569511b9d83743a7c3ce7eb32027d91b84aa54ae7))) (br 115 (br 116 (k 6 11 0x1eb0d25e49caca5b3f4bc9da7e4657d2f12728eb33f8d8c32d63ef90c326e5e24ea530e470129e474952369f8f8c39f850be4952ce4efb) (br 151 (k 6 10 0x90acaa0c34f324a9889b86bb446522508a12464e4f63a2ae1ad6e51af42cd473b7fbe44d53f14e234de3fc5d2352829e628ec5d3645d8613fd3a6454e7a99a7ebd27e1aa6d079bea829959cedff01) (br 144 (k 5 7 0x272929f6ed2aa25461a867a8c92792be46a9e61319dbfe4b01) (k 7 12 0x197172ae99d3d5f11b7c9eb1f13f47e3627d1f9287f47cf5405e63cece95026d3b53cfe3693829e369ccfc9f53e2e27292be450bd63e53c4062e436367dcfc53e2e9f09fce4d59dbfeea263394cd1713f4ce731fb3a8c4c61a1035107f5c4a39ca8492d042853a4758b117c93942492d045399731272a112b54851a7e2f117a88baaed529e9fbcc91a571113f59c96033d)))) (br 127 (br 147 (k 7 10 0xcb27ef32764ed664ee7e0a792dcea622ef3b3a8c56e2e659aa276d5ab9177993f45e4b3d0f3b3a3e3cc65c9511538f34452e355572822ce76a9c94f34450f212b629a3ba9a7e284a91e49529c8745837a9c37a1d672f) (br 171 (br 75 (k 5 7 0x1174b445d2d51ce459a2ef325a0f99dcf50a4163ed50d19d931316664163f11) (k 7 11 0xab1366195717092a3f5111a5cc6646445562ae2e9f13b9ea0a54e5e1373f18c26e7b1711f5b48fd462f9b4193347c8991c9f8c68ba0ebe25a8ba44695589d4b497da47a94959c13530815a93261a3646b717a17a79baac623f3da890d2149b4e9172e644ebe4721a3188d8ba0c5060282c8d32156a32e4919328d76826d962e5e7232ad1687)) (br 153 (k 7 11 0x1e63cd11bba5c8889baf87ddb49fd7d52a727a8f91fb5854a8e720a6abb498fc15212a6ad95bafcf6222bf3d485e7172429789ea3ca79f853e7e9b2793f13a69a7f2110dc697a23e9297b77a9a7f3d31839a147da6c7da2297e3c849373b0ce4bc7d3e23f0523f212dab593fad91fafcf62eb7) (k 7 10 0x12f7719647d3b5bd9ca9a771713d19717a9884adc82c5e765a4b797e1c20b2da9896d4e3e1e65396f6720a5a54190c5e7623e7f046d56a28ca9ca9ade5f630fb2a6adcf505478d50a35ec945097b2f538d5136a8bcd2e277210c3a69e71317a9dcbc25cab9d8ab89a8c8092fc7923a49237a880ad65b3d12eaf8b6c79134852f9dd4d6f3f)))) (br 91 (br 151 (k 5 6 0x11726d2717a4d92b43c4c246267489fc4ddb0525661837c5d3701) (br 143 (k 7 13 0x26c914ac53c4b4a9334fe3a57e4e48e2644c6892b094391d4d95f2a612f53b8abe63089a429da9a568713355e7b052aeb1c5d86f922624ef974a0af30c68b827e669b338c33f95f3cd1d93bec2852a2a2a0a7279a56ce4945493ea315287109488c350957a091b88a567a22248a55d21533f09191a7e26f5) (k 7 11 0x90d8c25e7b1b2127ad7c61a123d496b0ebe7f1ea8483d5438dcf69e23a3d586b3a543d6af3d18705afa3c7a897618f51bc9b4269e1cc9ea0ac32ae9bafa7c4da124b4f3618baa8c91cf5eb3f043d647aa133d8b87da12156874251e4b4f537c5c8bbce9e3cc1f6854265621e2e8f0fb42a12799fc408c63eda23cd7a14ea38b9bebe11746df2425e69125ac305f4abd67f27))) (k 7 13 0x1e6197551eb41378f328c7a9bebe1eaa39f873244c311aab836a347aaa64e874786590ef919b41911afc04f39786f25c869119ec2429e6d65ae447b0c65c7484bb42233b57d2f9989753c4bd44d32235f8d93b9f92318697abc042169288a3efb0cb59d2a23c57e67111232529ecb9e87dabf1b2032527b1151bd53f17)))))) (br 132 (br 131 (br 118 (k 7 13 0x81136714048ca1a4650d4aac449cf232d2d1d92d9fcf44fe5b130ef1de3ba3e761de372269ead65a2335922f3d73ccc27e1a23e2e23d67172b125b3d44e7e12e1dd27aca7a49d624b626450834ad8c659ce7977a44868fa4d8e7b18f225c86b9c86a1eb22d4968ec42a5b5925b3f9e9fc1cdce22f3b4cdfe45c8ba043daa4772ccfe25a872ad1e1338bcb53ea3) (br 106 (k 6 9 0x4fd694ccb992d9fa44a6a5a214fe3e52226a7c9fd0f5911e26d3e25b675666643522b10f94793f131e680893d053f1ce96ccdff21) (k 7 12 0x28c5892d5cad42229d9a87d8f465a77751f68523e9da349d9e93d156a34863ac50c51d4284ea4ea442858ab28912853b674a9332d56247c529fc5052a919e93f23e77284cb51c344693a32e3a0fe47bce5a2744453b3514690c7456513485df2d62890a761ad113b09fa5521739971d143908a7a166a23a85242e79fcb56b01))) (br 89 (k 7 15 0x9da2208ec04f59dc6d114f92d3cd1b4457f1707ca55255fc7cba98a4288ca54b996838a54b92651d5ad4d8f89da8e7247e4a18a8520aa124f2d79895a2f631ab2788bfc768a1c8c4f97f1717f2747daa28c90a664a3d6224fde6e722e12a58bd4c593879c9e4a1eb2788893bcc2fd114eeaaa0c5e36ef) (br 82 (br 119 (k 6 10 0x45d0b1b07b488bf414ff11097938489dc9718c99a366f8b9fe1ce8bccc45dea914fb2c6287f4c84b9cf3d2c4bf41666f3) (k 7 12 0x7cc8c28df31f1e63cd014a858bd501548d532c37a8df232c444fef35388523a2146e4766648b2c5c92aa312246d0a21443666916583bafc6f2769751bd428d97014fc5c25a9ec5c419330d7a86a90d79c5e0206f0b59651c5c3f9d496a1a8717eaf92d2d666f37cb9c8691654886a452a4360245e0a13d889ec43b2c4aa8df2ff)) (br 75 (br 60 (k 7 12 0x11109553bd51f222ff0853e8d24dbbc7aa1ae720a3d6da414c59ea3a46cf37691f1f48786ccc4050d6a98a3be0b2111a1869f26d2a7f11a434d16a834c14ed1da3ebd50d4a98a9121a688ff0ec9c99686c5d2a39cee2347fa553ea3) (br 177 (k 7 11 0xa7adc77c6c3cddf2721a56e4e3be7620b1195bfc4e5435b9aa50e361f2d52b6f396850d2ab746c61a4ef37a8809ead546c86bcdce3d427ddf0588c5c7a9057788e91d1197e86d549ed7c6acb48dc15f31f) (br 190 (k 7 14 0x911fc444f557d3e5f9ce2dcf3778d53cc95c45fe3d54d2226abe63f331219da265ac88d6c44d9688d4d4f1aa9ca233b8b87ad3499be63f6f2262d489a8e7217f1747daa1328bc4de73f10d409163cdde354f37cc9c57d6e79a4e3be3e122afa0af50a3a7cee2e27477a6ccb29dcf1b) (br 34 (br 159 (k 6 9 0x45cef12a3d73e3f895cf5275a8ff51ce43d62e39d2d7f8f98fb548ba3e778ef73c6c9ea264ec9ebfe663bd32f3) (k 7 10 0x13b8ba276f1ce1eaf3779117fccc7a9ce2df3b57c8bd3ddf1b088bbd2a35477bd5625197f270f34462e7f87991388c5ede39e363bcff93d6cac8fe3d53e5fa4e8f8b1485ce3cdff23086c5d1316a90c7ede1371f39c79bbc6abfe6647c48936ef8d90d13d4abd44aa26c31ea691ea9eae64ef9)) (k 7 10 0x1e72d2033b44442922f508f5b97f2717e7ac7c47daa9c90d7992b88bfc8f9595190d58886a748da4eb590b9c1e73b4b5117f92123693c35ce3fc968c586be4f58f84ce9ab72de93c44889cf1b27e99a4ef37789689f9da22ff1ea7fc7c3fd1f90b9c5797))))) (br 61 (br 115 (k 6 11 0x21b1b16b1f0ef93a363563f311219da4e8f88693e3594e951db214f4265ea6aafe373f17e59c86c842653ebf229212fcf323) (k 7 13 0x434f91bc95c6c8dafc2ad054887f4397e434868a1106957caddeb1f17e2b87cccc4869b3b243234ac50a773f5b869c851948d2b47c31a56b71f23cd1d0e414ed1e6a11639da56cb4454e4fc869f26312d7ccac4397e8b93bfc2754e29b3346c2d9233f5b91309147ac4bf93879c9c55adc93886a74ab5bcfc8a15682adc7aa9d2714e3156e3d64f3124e5391f5bcfcf2ef)) (br 124 (br 33 (k 7 10 0x3bcff1de7fe1c50c5fcc62e958c38dc4f18a9096a678fd8c4797e739de57e3f1b0a38d59da7cd3ab237a3e2e4edfe57d1d2d5218fdbc96a7646dde7f820d22b78f88da8cb73cdcf3f1e65b91e2dced0b74a90af517ed548a422fc9dbfd4727) (br 19 (k 7 12 0x3d5bc7c2ea4d9e82c5225d96bd43fd1f658911e56e14291479470d0af90643addea8d23e23cb728e1a9d05361b1f24b2d12246bd56e24ae73fd464b4e7798ef3fd1f65ad40e68f7797e7f81e63a9527443a356ec516e2357e9384693a4887f13a914aadcbf8f892c85fed5) (br 40 (k 6 10 0x12a42bd48f9ea4458b3d1ea6a8b11356b2d1335a87724e5727b331aa834a8a162c346296b1d03bedf1729a9cbfd9614285272955b8bf49cff6a8ef8dbb45c82a2e50d999068e8a121443c458a9d) (k 7 11 0x11a8f19348d3f4788f9384787737a463eb723e47cdee70632ad6e5391e3b488b150eff13f39cffa2a42235222048d51afc2ac86a0aa77988b9dd963fc258b637bccab4788d95f39e67932df7712a79a0a55cfd6eef)))) (k 6 10 0x7f18679101478feb70c26296280a7c9fa36bf0909fd6e2ad7f2717e4fd6e7dc7c588f5ac84067e7f27e4221ad509986bd4ed5fb9c4156e6583564282ade9a9c8a14b5e6ff))))))) (br 147 (k 7 13 0x438ab2f495c6d1721df27d8e91f24ae8e91c4deab70b54f61a1bdf280b9c5a956266af9668f91a5f0711141d568bbbc16217d2a831ed6e41c86a222a4f32f16e55a551e0916aa0e951aab11ab214b9111a30d242632228b2224365e47a0eb312365c5d0eff) (br 141 (k 6 9 0x11347d0722297bbc3bc5abd61a1d33f0e99fc760ee71da4bd217ca023e421b2f7ca0b3b52901415721f282a4482a94738f94fa6e3b17) (br 144 (k 7 11 0x11747d070f9629076a8ef82ae48391727f074891741d371d09b4f89f80a3e77a0f1312e888315f298cec39e776309b438ed4348bc153f576584f89f4392f0524a21e5eed4c86593b73a7c89859c947ca637b167639d8f941e668721a8f8b923e9534a22976a84bb4447cfb348fb48a5486a0a89122a120276a0a39d11bb8e7262cb2c88727d628f9f56eff) (k 7 11 0x1eb1f11d2ddf31722e47dea80b9c89a8e6591388bbc43a8e246e751c898f9436475745d9645c8cbe45ac35aa4bca9c5c7ccce221eb1320abd1315ac3499be42c5f225dda82c5d6eff0ff2447fb496a51ef629f313feae16b1dad917244b5898a7a3e9f9df3112f7ca02292a89652982bfe6707))))))) tree8))
set_option maxHeartbeats 0 in
private theorem tree10 : ClosedState 218 (0x2000000000000000000000000020010000000000000000000000000,0x905f041000000000000000000000000) :=
 (br 117 (br 137 (br 95 (br 146 (k 6 10 0x25f272dc90c2c9fa8e13a8da2a1247e2af915248d2d8f92f4d4c74fd1ef5157a39039f90310397a129a98ea91762f5524be069da89032ee5b05) (k 7 13 0x2749109fc25523bd734b9ec49dda4fe12a324e12eb748e6e4868e4cc58a6212eb73e90550cdd1f49ec226eb725723abb2c3d68223ef58494799c444d4bb8a9192350b2dd3a465295151554876aa5454b481c568215303206415413b553454b6d62ec45dac2a60a7b99cbc16ea925cf64249951899cbd171b)) (br 155 (br 99 (k 6 11 0x425934cd27a692d1c5279cadc8e89382c6c24dd28dc7c4996f3f068a2f5325a8ddad26132872dccf4d84c9bd172f) (br 91 (k 7 13 0x244a381c5c424b4cb62e9749c237930a8be69a8dc545aa123e4e22bce482aa49e133a69099ca364cce22bbe43d69a74939424e3174b9333b64ecf21241e2e2e7179c8ed9391781876a668b93ccf54cfc207512d72d46c9e40cce4ad030a97693eaf2f) (k 7 12 0x7ca0a84b548aa0282ba422e932f90ea30a9658afb1e634fe362a432ce9489524f4984eba55623a54e2a80b448d82bbe673091059cc5d46cf1ae8f9091157c93a968f984d348283455a3126613391a28bba480a0a95c6d9e51c54b3e1e97))) (br 133 (k 7 10 0x96a8a2ef6f9cc5c67c9c33e4f5b22e4f8b7778d731e3f571060fda62932d1a745b3845ed6d329323ab867a0c6393ed3adcbc63a3e5148fb3eb7c8484a0a4147e7ace53e4249f1529cadc45b1ddf47145979d28392f41c97a0e85b782ae0a7cc5c7ad0455c267222eb731e4e19e5bd44c1d14d520a5ea7b3920a76c1d533f) (br 131 (k 7 11 0x81a7e076cb63b3f5bd7c23dda5b876c75059fd4c909095bcef9c8ed4148f3be661533107f392069cba42ee5aed096a7dda1772d6ac267f1715f56e9299a4e49d03196b510f82aa6a234d0f1a65d87bc5d7c939775b181a4a076b9684f98f3540d538a869c5c69ccc879a6e99ccbc4ce0a8088ec0cb509f82aa6a240642206ed848778ef92a664fc3f8bc167347) (br 128 (k 7 10 0x2369f28a3b64284b3c638a96b94174854b3e373f0afa7eb7478ed67c9c3b55249d6a22a54a7ca36b89689b2a75e832338713f236385a8dc4b57a2069b28f0eaf9bc4daf2a0c8d6f2f1d251e361769f35e5f0f) (br 132 (br 139 (k 7 10 0x1624fbb44fc1457d4794a46f5133a6857eae8f5b899bd4a9a674d28a4cc4bcf60a48deb574fb2c08a8fa988f5889510a4b952ad4f92b27b5708d94a6b4513f337ac443e58a2673d4b499aa69f9de55d1e544b12c33d4fab60b3913f2664cebe9fa3d6e344b92b49691b79242989214c48640ca936bb4a68abbb47acb48a344f256ac456a753ed5) (k 7 9 0x1da2dd3582a7c929239ca364d5253d622cf1234795f25b234f91b1f291ce59e2dcf948d8f3f27e48e8e1db4748dae48d8f1f15592a522564e68ef5888a3c944e68f1127e2ae8eb782bbc9fa5646dda33e5215b391574fc96470f)) (br 130 (br 139 (br 156 (k 7 10 0x16f4ac476cf334bc4f9df572e73f12f69a7e27f312c465d456a4bc8b5453f548b52448b28e3beaed316a33d2f54d445cea25ce7b3f12e449faae4b53f15a2b562d34289ea04316925ecc434e5f512c56a3f25e7793313e77d5da6ba8cf2d72fa895119e6bcf67f77) (k 7 9 0x526633f2633325e4bd522ec972d432d3ea9998bb17681a7427cb797aa67f511518189f4b8ef0bbafa7e3f27e60d36699de599882753e58d345dcf6232d058942d532e3214d55d3ecb17654b544ad6a27aad54cbe624c53d27a850977791e23c5e9a69f2c899a7d2f1fa742c6629aa662be9f97aa62345)) (br 135 (k 5 9 0x4bc1aeb5ce562a896b61e62b53b451e622ae2a68e9f35ea325) (k 7 13 0x9ca7c9ca367689ace64a20654d4454d149ace666cf0ed438ee17a76a4a9f6b827d9c99a7c2be9f1de66f92ae5170e76a4b2b26637c0d6e09f2dda691ad6c3ad525083b5ccd8f2f316478de5464a76a66042ce4a9928a999add9e14748e73253b5ae4bc9ca5a2eca9a8c953363cfc263454b4b5ce56a28f394b64a139509632f2be4bade66ef))) (br 129 (k 7 10 0x9d4b62e9f12d18f3525e9fc962ee90cf9492d45497a7e5068f398e94512f9489fadc9fa7dd22de832d8bbd419f4747cc3cbc678ab5bcfeaa4fd2fa095119f45456bef912d43d3e5352515a4f90f51cbd9e27f1727f2728eafcbd6eed) (br 122 (br 138 (k 4 6 0x24e9597acf0f9478f94ae5eb71515065ec7) (k 7 12 0x46d254a449d2f24f178ca4a49e5231c9fadd535128222e91d363294845e9b191df29097a3d1f92a6613f5122e2f1154d1448d1d9291d16e63af68233e6609fa3d7947ec32514767aaa8cccd0a247254cd524744663a94d848ed448e9f3415ace425c4ba042c56a25d2225d8340ade2e0e94b9195dc5d3e4a53916f41778939762aee94bc5c4b9769cc758f2d)) (br 70 (k 6 9 0x11f8ea6a475354e9535117a3562232cbd5a8a154d145e98e2669fc5d3e28ecb679de5063f210aae057a31eae2f64e33e3f15) (br 187 (k 6 8 0x33ca0c951d27a2d63a44467ad4a99ad448e89fc9646496aa17b25a0ce45559e45d3e2ddde8fc8457d9e2f55797a3f15) (k 7 11 0x12f25e444cb67c64a9869b3e5e51492ce456c862f550ef5bd04aba7f230a9a891d26a92d552324b419c93d4746ad05332a6a3c94ed908afc7cabcbe2a24e54d449a93d929238ece48ea663568251d53929db2115f8f95797c544b9123a9a847bbcc718a2668511f276a9dab7a28a6c951d0d5779315b98f4523b515a84eb544bab48fbb64233cafc7c63cbe2a59)))))))))))) tree4) (br 99 (br 135 (br 130 (br 133 (k 6 9 0xa9d2447d4a598a998d1ca2925769eb1b1de51c5250b1b29250a62ad26ea37ace4a28a4cb4a8ce5ea214a93d6632f0d130d471872f9897730e6ef3) (br 77 (br 119 (k 3 5 0x7b2225dd5f83b0c93) (br 122 (k 6 10 0x27f254c451d2f92a3e9888fd4c8ba5f5b15d7c96a4a8d859c6c16b2da8d6e5f4908f4f9864b953222c314a9fab72f3d9094e59f33098d7ca4d46731d) (k 7 10 0x2936d97b5c49890c965a8fb0d0925230e5a4b64a33c98a7e0e5b54526aa8c4c57d51adcc65e53cd74c623010429ec9f5692f27c935a8d71a31d31624d2d2f6b699cc6be1232d030a155b1522698ad6da4bc24cd224e5e4fc4c4e89d5ecc6a2e9))) (br 119 (k 5 7 0x11695b0c47a8e999331a448ac51625b333dbcc45a5723) (br 154 (k 6 11 0x186ed3d4769eb3340c619da7a9e63ccc63d5a65acf3bda2c5258647dda445397ac6c8483ea1d8613e8f7a8c31ea85264c6bb0c3425da7a89923da63b456bd5532b) (k 7 9 0x47cbc24dd27ad6c478e93d65e496f645c749114c5eb2fb5a2c4e93f4bcc2126e914997bd67235d133b489c04f542c6ca99624f889ba4f597cac2632f7a84c64af5ad821de7131db0908f92a22f55d82869f0142480c4c84891285519c94988bd63611161a270122256bd656a9))))) (br 116 (br 77 (k 7 10 0x131262476728515a4bc5cc5d0b1522e5c5725da442f5ce18c8f8bad4bd92fc5c0c9292d4569e2d5ae2d45acb5159885acb51589c04445292362f4a1a1c759e3d51d8bbec4759e23a952d64622698c565f07) (br 140 (k 5 9 0x3b4b5474d702a9a695235222cc8eaed0a16286bcc23d17175abd47a9e713) (br 70 (k 6 10 0x1270716a8abd481873cb5157adac8988525ab50e78b8f3bd850ab6d7157aa2c2d5eb1b08f8b96a117174462a81cac5a91d90845c5c4593eb921c4e8a145a462afb) (k 7 13 0xb51dad71228a96af524613b155c92389a3a4bc96a2b1d445ead320e1cf2f7a92f11397bd4479ea525e77b45843cbc819eae714d0914a9432da4abaf322a218f23d51639c7aabaf3969c43cd227a98d761eb17958f523a7ac5df727)))) (br 122 (br 136 (k 6 12 0x22c91117150f2a92ba56a9b09084c9e167d839ccfa4a2f3353d53baa8c2361254ac45e9515488ba34ad84885a2e2abf17a186859c9315495d54c5b58ba8cae2b2f) (br 121 (br 156 (k 5 7 0x46527b3a54b39593895285a8c9a9474d5415d861d345cd053545c4c8da172f) (k 7 10 0x29b1b2d51510d68563450a928491b889158cb42fe8e46e5e4be9256d4d8bd44a28a6d753f9298107158dc65a5466b0924a4dc9bc5c59c9e1253509435255a96b1ec2ce92a1c2c4b94650aee5a2872d2873349d2f8ad049789114a36aa5151454b5528a8771215ab122abf4bca2162a287ba8aa4baab32d4550b31)) (br 81 (k 7 11 0xe71f7171370b0a9426b217b0b14196c5eea89c94858854b4acaa5014262f1b04dc759e14335136add05ce262bd19f5985ce42831519f2d4e5da1ccd721ed60e75ea2f1511d3b5a7390d38a867b4e736b4587b57d1733c0e4f643d6c1ed7a67e2d3622ea91db398d9394c48aaf456e5a8ac5c53b3e172f) (k 7 12 0x45c5994a8a9174392d424a958d6485a2ebf44c95962456024568298cbc5a9524384bad4a95d498e0d625fa264e49caa65e39d0b11d589175fa5f312170125f3942c6c4262e40480d652a214a0a563dc256245d7e2025890f592168bafd1392951494a8cd50117f318d826e821429b8ec4e724b51516a26c8bc2e2b414c419f2d26f15a8a8298ce65ead)))) (br 128 (br 138 (k 5 8 0x1315298623d372f0e7928a92629b97c5c939272269997a4b2324e5d5465f94554ca2d465f11) (k 7 11 0x16a88d4483c8484a36121b2b5d27187459790983bb48d8b128d2f8389d0ad459da3ea157a09b91c1c2e50b1b5acb490945969212669690790a744c52d97a42a95e9211a6619314da74a94255a25aacac4266162b62f2128a96cbd6b251598b92b91921206ad2b25fa3c73a2ea39285ec5c50c8e3612d5a9c44ad1ba2a5aa924296a6e5f0d)) (br 118 (br 132 (k 4 5 0x139738958fc347396a25af341d2b19) (k 7 14 0x454a1a16ba90b97c9427359929672fe534f125478a6a2b1f56825cb5e623e96a552f83879ca4346523a9e63cd0f5915992ac521a7892a3c4863ead3ce8ac31078c9415d52f23f2192a1a5248ac6447d3a96a2a33d15baa5f255c88fab50761c9c46c91c96162529548d2f83b5c909212c485a8e7297945206588cfacce64a4b6361229b564b128cad9764dcbe0f1d)) (k 5 7 0x34bcc569df251117dc7426a8b226a11258498689cb5e70d)))))) (br 129 (br 130 (br 151 (k 7 12 0x5466e69cec9bc2c599f2292b39d8f95b4d3257353be9e1e4d319e3da7662b912921b395999e2931b47d257c93998bd42dc9b8a8bb0ad4fa6df3130bb5b93616f397a899166b777c7434468a8c42ab5f2445dea5) (br 119 (k 5 8 0x1ed0b10b9cab4256cf2cca3a6f319c84ee127b1ea4dc769ab713b3d96f11) (br 155 (k 7 11 0xbf8cefb0b51be364ac57df31b4fd1c46d7e0f9af89b2a69f1b4391149454579afa9a57e2b1b4fcec7db264ecfb51854a924cd45352135f8dc5c3e6123f8a6bec3e68f1b8f92b3ec63e633b1f298a2a9b4fadc4ca9292a730b) (k 7 10 0x3d9fd0e2ae7b28d1b4fcec4455728c52c6d3e2232b2128ea271b67d1c99a565253529a7cd1e364c43ee624c68e9f28eb7748a7cc490cd467cce4b1f276998ad3a4748feae1f62ce4aad4444dba4ce464a926d0b51847e5b474ec4dccd6e29e9abec9dc963717)))) (br 122 (br 81 (k 7 13 0xbd05dc962e8fa6e17e41d055f4de5f150ed57d3797a4aa9137978c25152215a9bcbd5210ba0cbc2174197984a9ba99c25e92d455254438a14a99c9e45da5e7491f1259da172f23e8b8a44a87992915da10a488f33b2ec9ba4f0b37cb44aa8633e7242e4b0927685849afc49cdf4f03097c9607e5f35cd69f8b95f29e4c66f170f69ba9e5f1b) (br 116 (k 6 9 0x25f1b47c10a48d465f1512751d260b596c7c9bced3e25b1f5b93b2bf1b97be41e662b48b326c545f259a631b9691b15f4686156d462b17) (br 91 (k 7 11 0x852a44056a2ec8fca50a5490b23e858fb67ca49cc76ce950c65da523bc77dd484d6686153599289bbbd1f8dac45aa2e50443a772d27296936d6041a45da8b96a9b22e87aa89b5052523717136b594cbc26df24963a26e2f13) (k 7 10 0x50a029523e7793eb10938ba16bf44c2c5da26d6a173554de2f2f0794b5625d49da16b3d0c1029f21cd71b5f91b8987d13757ea29caa498aba9cad469a364dd410df5fa8c541e4de214a93e880a7c9b5acb65ead)))) (br 116 (br 137 (k 5 7 0x45c5f10e4d8873787f2f47c20e769585acd5193597620c8ab9d369f) (k 7 10 0x45d2d2422ee4aed169769cf0d0e71fe9e0b5a7a23174f88aa4b178f91b4d45ac945693b1597a6c51501988b594a6a23e8bbb48fa4246e2eb59681853abd0f6b509d5e96b312ce4a0ed9bcec2a2914b5da4edf32f1368d857d3e97c6e9e13f8118d6b17f559dc5e2ab908acedf22365acb5251362de9f9dc562ed7)) (br 118 (br 132 (k 6 8 0x13b23e9b1724552a3e47b10eb356d0c4352a5688ac353151ce4406b24353190c6cac93b5893b26d4707) (k 7 11 0x1171fe9e5153e8f9df210ad3589d4389093ab72ec83932b53c88339d472f089989074c61a236a348485cbe4b272422ec98c6c0e4ef3d96f3b9792f47d46113311330d495231d092be44ca7292cc496c1d3a4a49692d97c952215a4ccbd6a04ed663ea32fc7c91b4892596cbe2ab9)) (br 124 (br 138 (k 6 10 0x14b2f1138da145c92d0ca92c6d095288d42c9b4ea8c8989b5a8b926d3ab711fb3846e6e92ced0b5f89dae51d90852ced1d9791b26e26ad) (k 7 10 0x294de29490a14fa20e852dc84a5ead5acb42271b4289b5b889dcc838b9519ac8389b5b89d51cc444eca8fc6d7a109589095fdd44c53627572276132113b4dcbc4dc4d5b2504dc6d0a26d6e44c7b13685136a35e88b9135ea145ea8d4a17e90bec738fe5451a93cec28d7252c6c97a6d5b1d)) (br 128 (br 134 (k 5 8 0x85a2242e36275214565e9910e4dadc96a121e5094a97a42d3aa310e425155288ecbd36ad) (k 7 10 0x25e4453b5120f210fa39d0b5acb49692735c5491742e43315e9272424d94b312170956c942164225ab913a9b2869a92a92c255a17e8528d450ad3e9a32d15a26d47095289096289c6c264ef5c94a4c5372f13650e37075ac747385190f5909f4dc84bf8b84ad1b3f952a51263f9768da6e5f15)) (k 4 5 0x4945694b1d2271514a44d5a20df70d))))))) (br 144 (br 130 (br 142 (k 6 10 0x6b8adcfc5dd8d3661c1c4b52e5d95127f0b42c6c4ee2e9b93783bec17b012b56d4d9a64b4285365caf56ef912397a7226f5b48e0eef) (br 132 (k 6 7 0x16f191e64cad44b8f33ea5a76a54246f3419254466624a7d2e5329d1112238139869106a1548a14b51147d2ead) (br 97 (k 7 12 0x2456e7d0b3929333ea14266025c8b73cc2c64a2c6322c662853ead4548ef3cd113d8a124c43507451274f5b8285e67d4b4a4bb50a3bc3c9f50d4ca54889117984d92a9304bd2533438faa15b841862309193bcf64bae4379072f877ae4f64ba541bcfa4ba850a47c8329c499f5329d0a94563e1f7458889ca2a9d10e3e506a950925293614b49295798be50aad) (br 107 (k 7 11 0x11b16d1108aa7546404fb4cb4c498ad4f897e4c5b446a24bd07b6a6c20c754450a172a3264ad1f68d9fc9b4e8f35acd42c50a5e9815553f4e8f35ac645682bba8ada49494e60e51d390e64b904a3a76754ad330b) (k 7 12 0x8fc952f0ef97a649ca5ea323e859f6b72ea2478b42e027788aaf4a9c7df7070fa20d491f6994e8f33e57a3bc8f99efb5691f6943ed376d1117dcd491a56efa788fa92464ef4d69a42ca147f1a4965a9d23ead02fa749ac050a9c8918aaf66226e7b2cc5195af907dc2e7e1a31997bcca493247c7599bbe76b9))))) (br 134 (k 7 13 0x14528725216a1ab4b52b6444ad2d506fb044a751b6187da751b4d895848fb08d34c7cbd5684dc2cfb0a725637094c90b519190ef349270930de6ed226136d749c2452b1d83ba44541d5532d568970972a872791267387d51509c7aa52a24c91a3aa122a4be46e74b53a1d226d32e71d24ca4c2b6532d5a88ea6c4cb5d7b01) (br 138 (br 128 (k 6 10 0x99089a6d42ad2469790683899bcd1717ea124eae1371da489b73a744acfb29a4ca4a9d13a51a15723e531475134d9aebd) (br 124 (k 7 10 0x8d46525048a35d2b510a2dd4292a32bd22244c8fa26834cc89a2f1d7492f145749e6834ce3211291282b90917491949d7283061a25222f5733392a748f91f2272324e99a3b3774889a3aaea14b5aa89d5b442ae64aad) (k 6 10 0x2e848a34ad5a88ba6c48d17939278ea453afb1424284dc5d6a2931d24f114ec1c9ca4a5ea3e1a29d1524e8a72a23ec335cba545454e5254ecbd47d2230c9b24616ed))) (br 118 (k 7 10 0xad47536b55146bc944752247d6f2771d4d8bd6b8c323f278cbec1525ea5b1b6b85a90a132858dcc4a1a5e8dc753646d87010bf799235684ab44919e5322652747522264a4933314753625af361c2c256f39687d988b523679a563247d5b09) (br 94 (k 7 12 0x23afb0794fc91c6e6a96c1c568ad12242d1942a6d1224446430dbd0aae94f93ae53a2828cc4ca9c1ca0a76a3c2eca46d2542d0709142ae45550a2764ad796898aaa852d63af912f429524c5272622254f93a757245d0b6b9070d22d8ea49d3ab9216d70b5749e7139a842d3731152d717654c4e5a28c4d96d2b09b4a8d726eaa9aa744cad63b01) (br 90 (k 7 11 0x1cef30cf499e65b8b2d350a09d4dc7d5af91cf0113a5b54d8988fc5df680ba41262529b42d24e78093b7cc7425cbb798892e447509aa885928429ec549e44f98ab5f23cc44c5b7997479c9433d2ead1294d8ad5c9ae85808b94044d89bc08f35dc1dd32d) (k 6 9 0xef0a183ba412a972668596c044b53b9a9114ed0af921679854a6c84c4441883888a99696c8985a55e62224b13e972857ca0325))))))) tree5))) tree9))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000020010000000000000000000000000, 0x105f041000000000000000000000000) :=
 (br 123 tree1 tree10)
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000020010000000000000000000000000 x.val → x.val = 113 ∨ x.val = 100 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x105f041000000000000000000000000 x.val → x.val = 102 ∨ x.val = 114 ∨ x.val = 120 ∨ x.val = 96 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 113) = true → (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) → r (Fin.ofNat 217 102) = false → r (Fin.ofNat 217 100) = true → r (Fin.ofNat 217 114) = false → r (Fin.ofNat 217 120) = false → r (Fin.ofNat 217 96) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h113 hmid h102 h100 h114 h120 h96 h3 h15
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
    · change x = 113 at h
      subst x
      exact h113
    · change x = 100 at h
      subst x
      exact h100
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h
    · change x = 102 at h
      subst x
      exact h102
    · change x = 114 at h
      subst x
      exact h114
    · change x = 120 at h
      subst x
      exact h120
    · change x = 96 at h
      subst x
      exact h96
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

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := OMA.GreenFiniteCertificate.solved
