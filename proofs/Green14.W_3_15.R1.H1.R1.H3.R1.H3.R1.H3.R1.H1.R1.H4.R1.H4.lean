import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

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
  let p0 := Nat.land x (tiles g 0x628f20400000000000020200000000000000000)
  let p1 := Nat.land x (tiles g 0x11070851000000000202c2808000000000000000)
  let p2 := Nat.land x (tiles g 0x260d005a8cca0000a60541d4a4000000000000000)
  let p3 := Nat.land x (tiles g 0x8fffbd88000002334000859da900153ffff78000000000)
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
  let base := (0x75e07a1068d06540747068a06590693085f07400686077908a207410695068c077b064e494406770797065d0755068b5348067a0689068f06840652069a0683079c0663074306560788079e06754121077c067e08ac0691075c0648079d074407874346075806514aa706990690064f52c30692073f076707940680068e066107980750068d065452a1068a065906930749087806864144074d42440695068c0881064e074b06770745065d0746068b074a067a0689068f06840652069a0683074c0663075a0656077f073c067541010785067e083706914a4206480753083207820762077d0651083b06990690064f0796069208a90742073e0680068e0661075e07a1068d06540747068a06590693634207400686077908a807410695068c077b064e086006770797065d0755068b08a5067a0689068f06840652069a0683079c0663074306560788079e06750834077c067e08380691075c0648079d0744078708a707580651089b06990690064f08570692073f076707940680068e066107980750068d0654083a068a065906930749083906860833074d08760695068c08a0064e074b06770745065d0746068b074a067a0689068f06840652069a0683074c0663075a0656077f073c0675083d0785067e08a4069108a306480753400407820762077d06514a8106990690064f0796069247450742073e0680068e0661 >>> (16*(word &&& 255))) &&& 65535
  if base < 16384 then base else
    let tag := base-16384
    let j := (tag >>> 4) + ((word >>> 8) &&& ((1 <<< (tag &&& 15))-1))
    (0xab00a2d0a9f0a2a09aa0aad09aa0ed509aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0fd409aa0aad09aa106509aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0f7409aa0aad09aa0ed509aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0fcf09aa0aad09aa100409aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0f0f09aa0aad09aa0ed509aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0fd409aa0aad09aa100a09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0f7409aa0aad09aa0ed509aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0fcf09aa0aad09aa100209aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0d1d09aa0aad09aa0dcc09aa0aad09aa0c1609aa0aad09aa0cb909aa0aad09aa0f0f0a2809350bbf09350a2809350b2b0935093109b10a2f0bc40ab40dc50a2f0f080ab40cc10a2f0bc40ab40d1a0a2f0ecb0ab40c260a2f0bc40ab40dc00a2f0ed60ab40cc10a2f0bc40ab40d140a2f0dd00ab40c260a2f0bc40ab40dc50a2f0ed70ab40cc10a2f0bc40ab40d1a0a2f0e180ab40c260a2f0bc40ab40dc00a2f0ed10ab40cc10a2f0bc40ab40d140a2f0dd00ab40c260a2f0bc40ab40dc50a2f0f060ab40cc10a2f0bc40ab40d1a0a2f0ecb0ab40c260a2f0bc40ab40dc00a2f0ed60ab40cc10a2f0bc40ab40d140a2f0dd00ab40c260a2f0bc40ab40dc50a2f0ed70ab40cc10a2f0bc40ab40d1a0a2f0e180ab40c260a2f0bc40ab40dc00a2f0ed10ab40cc10a2f0bc40ab40d140a2f0dd00ab40c26092e09ae0abe0aba0a290a270ab309300c2309300ab309300bc309300ab309300c1709300ab309300bc309300d1b095b0b20095b0bbd095b0b1e095b0cc7095b0b20095b0bbd095b0b1e095b0d13095b0b20095b0bbd095b0b1e095b0cc7095b0b20095b0bbd095b0b1e095b09ab0cc609ab0b1c09ab0b1909ab0dca09ab0ece09ab0b1c09ab0b1909ab0d1209ab0cc609ab0b1c09ab0b1909ab0d1509ab0e1109ab0b1c09ab0b1909ab0d0c09ab0cc609ab0b1c09ab0b1909ab0dca09ab0ecd09ab0b1c09ab0b1909ab0d1209ab0cc609ab0b1c09ab0b1909ab0d1509ab0e0e09ab0b1c09ab0b1909ab0d0c09360b2409360a2509360c0109360a2509360b2409360a2509360cc909360a250bbb0a210ab70ab50cc80a210ab70ab50bbb0a210ab70ab50cc20a210ab70ab5092c09b809b209af0ab60cd30a220abc0ab60b1f0a220abc0ab60c100a220abc0ab60b1f0a220abc >>> (16*j)) &&& 65535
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000000000080020000000000000000000000000,0x17ff50000000000000000000000000) :=
 (br 118 (br 88 (br 78 (k 10 16 0x132a88c72fc9238bdc39a4315c7722da588ac7e162e6fc696d2d25a49e7a203938e14aa05dced272e6e4c49a317c77a1b8692b81623eb81397a5b19bc5c1bdf8bfc2b6e3f7dfe61f9bbc3456268d7564d3f08aab18ac9851158fe6db8d606fc3da3014b6ac6f9ec841a795cc1a5bb2a7a51cb46bb3949972b9e5dcf7ca32b855467f566e112c5627cd258e7deb1c8890cf557d9575cdfbfc31fa92c43f60af8eb02b7ef12185f436b87cb0a3ded96c392140d815f10a92f5ac07f9f442f83c759a2bc76e2da7dd64d3973509e0e45b5c46689b8c15622de69a8ac2263d67e853f267b10dccb1459e4823ef592d242c706f72bd371ec919c7bca056357f78f4e535aee945b5d7986d1a473f292a79be38f57c60bee17ce3fa512a86470b314eb49bd51c5b51f9d2486d2d9e64b694eb4a2b31ca8a2c7766302cd7162df19ca548b30238c116603aeda6b59c26b5122c461c7f7040ddbde86cade2ff082e7515bd0297f87191ec8c334ab4841a0a0e4cdf33d63e01c98ce6f97eb394d7153366ec6b8e4707bd8838d19eb265fba84a65e8f54eb4aac6cf08db2d330b460698e9caa55c6bf2a9571a39e71e5fb9b948c2c1ad6df6e5fa693045562dc8afe9dae38cc7ed1946d8d579e2dc67147bfc22fde75a3cf46578e168c52fc9b846bb6d3845eef793a931ca75f8a74da4e2684934bc26ca7ad6271ca72c835ee135c7e108bf12e1a4e5f9ae3fdb33cbf6127b2e13c996d33d6394dcccd71de8b6cc65eec2a828d498d7886da2b05b0edb4e53df87d32572d551766ee2f7084866b6cb57f1ffce629f95e84d8d6639e12aab1e627bfb41363e4eb11caf5cfc784d8e39e5948b91722f197589645f31e630b9ef0c9efbf8f1ef26c6b31cf59d22c8e67ef38bd99fbeee4b1eaaeee33e51e9909acb18abbb8cf946632fc21bba31ee3b88ec8edb38976e246a80bc51de9ee92ce88b72ae1ea553d029dc7098375db411fd2dc4f89ee7bdeeae238599fa9) (br 93 (k 10 16 0x5e3d5a6beadf2cfb3b42f09d17a1875f7dd759466bddfb358b4c3d7db3bf9be512bfce06fb0561a318f094629a63edfd686bd193b06db4e39cac45fed737c57a16b708afe5191ef3260d177177a0bc3d68c61b6827ace607afdff0efe31170b09b084c7d766b966167ede410fec99f66e1915630a715ce88122622a941b87c5289e5d317f0d5ffa19a89add5edbf6137306e4dfcdbdf09adcc62b5e28c244ea5c3d668e784541b06cf2fbf875c5fb5f09afbf8cd635dbe382257ae42c548d16604f0986fc5e83462cd1bf6887dc2016b2048941208498e1a3005e151fdd730ac8b314db2f2daa7825436ee3cd78b8d7ea8a6dd928c560fb8e13d2a9c53ad6ff971477c3fd3846fcbf3973fe15a593da642114a378f143706934a6ffedb67bcd716378c916635cfc3e5911323de5069f5e78f5edfdae167b6b5dc477a57af1012714f22710d2cfef20ba9063a7422f791e096a73b5653edb9d3edb9dd97cc4dc755b6bc4d8cf53a20b9c8ffa3f99a3e1d7388f39adc79b48cc66b3ae5f7973ccf73728fb7ce99e64dcb69063a745c7a0b8912386a453a2799cb3ae5f79c4cee5197337ab28326e23bd23f34ef085b1bb1077720b8ae3ce2da488f53a39aaca23c385c4785d62444ef323949398f4efab2dd8b44eb84386566e4586664fa23eeee567959bb9416f3a779939a791d9eef5ffcd7399b84ef797bb377a17b09ccf53a338ccfe8f875e566ee6706af794afef0cc67fae3bbc58ad2bb2f7eb88fa07093774f0ad32b2f1765ec2126ee9f1973f45e47c2275e5f8ff913f0b3a3e99ce573f1e3f959cd8c73e4fc21389fdd9b9acf4b3a09cda5c797de7330bd634ed188ef4fb63399b8dc78f53a44e7454e778fbe8a9) (br 81 (k 10 16 0xec1b9dd9412bd6467041dfca339c159a716d159fcb15786a3d5345a1538d0d95ea89249c5229fd4f08c2cc376f812f7a86e2335c58aee7be2ba85ec73d8931c8257905fb679db06feccd1efc7aa2b3c40395ffc7f861a94ebfab6c292bc695f84dd165f9bbd78a37609ff730a669219475f76f649ecaf47a0b4129cad95a0adcc5dc97a7529c6d792b0be2f5db5c88a6a4d09024a12945e21b5b61b5ec73fcaf22fff7712618138799c55d994e7ba2cf43b4520bbf068eca314dae23cf1c25681f1598409530c4dac1ba97ae76d0a6f88cb6ab4bc7a431708dc47b84938c794e690d25894e29f390a86ec47243488c29c8543764ef2d1084debb1de678b9b97eea1f933ac7143768bb6c8badb20095adfed22e63de9ade3edae49a734e336b289277745ebca711708be2ef46dd9909b296747aa71f8d3fcf68c6fb3968b6cd783cac9a2cc8543142dbad5f212be8424b2733d59862db1fb44d8ffe47d6377a133a6d783fba5116fdc48bd4259a8a5db9f61d5570c26eb84bb3a9b97915ab0fbd8a4991d848b3bda7d78bd0e738ef6cbc29e3bb837075380ea1bb8bb69c4f78e3720a2d38fe8e7e9b8ea378e984a12518b3bc8e2769ca70f9bcad684c578efc20b2c91674de695580e2ce84eee6ef16156a137b66f4907ddce2c79acaaf3495eff03c59a8410955bdcaf0795b3221e7bf758e7b8d3098e57a8d3ad23db405495985ba84daeda13513dda7656f12689bd55606a49bad1491cad91766e9aa6f492fb66b9ee34c9e67bab9ef443f567459649fbc4fd09d4916622e92421145b195a2dc85e1b6138b5f589ce6538d8f7a2340de657c221092656f745ebbfdfe5) (br 90 (k 8 13 0x165bccefe338e87e75a15f8b57e6b4deb5e3aef915e93074fa1febb683dbb0fdbada131e99db8ac75b76f8bf5619dfc3b7e0cdfd3c671d22bea6d79a7191cb6ab8a2298b2bc7e22391eedbc5a8f15e8935e23bb157d61f9bdeb30a1170cb9885739e988ded32a2bfd99c115fe3c69ad0db6f429e5b8fe4c743f0fedc3f263d33af142dedbfbdca1f3e3cd098676fab19df867665b8ff7ebc091fbcf5fc7d62daae7f8db50c5942afc4a15b4a18ef4ddcd6ae7acc2a5) (br 72 (k 9 16 0x16e0f14547141ff1e137bf116dd5e1fdc70adc67d787835c57f1bcdf0916dd5f7fec51a90537f84ddc6da5795e03dae8d8c5fcca4dca129e217e3a467456ed4605a314982be1a31aebcbf6fe13730f11ca2b866f526a8450c2e484fc1c48799d685c94250c2e7234e86dd3cb70e54386fe2c72686e9bd44d2f8e7b8ea098f16477a542f052d07affabea28cae14a32bcd8fc450917b935bc721d3a849dc1736741d2f8988fc3bc62caf3681a8aeae4b334531d57f61eb9bf8af13b19d546fc687e8f377db61bc82217edc759273fcaf4fc67a0ef358e93d5c6f209273d0edb27257bdb576d3165d8fd465fd1003afd9af8a5a8a621ee3baaff5897055fd78975fd16d3ee03aec7e5fd10b5d5341d14d4964b13a082741ff1fa8cac96e645eee3f409975a5cdb49762f6f77705cef2208d6747ade11ff1bc6f2f9caa6ec0912fd42708a93f046fd36859d5752e5149f0ba89f3a33722cf4f73df1e02936330d78f55e9898d5f197bb1e899d536bcfcc627467333ff92b31affde8eb87ea7028fd9384d4486a3965e8486a2e5047e99f7e29a7c66b16e0f13fd2dca59e2fe32dc67a93fcbeb3bc9cf71121bd09f8cf4462c865a49c227a24e0e8278717aca1692759dfb6517f9e8de44c65db93f70f3f2e1fdc8ce97099aefcddd770ff45a7567679fe3f13d781b29dd88f846d6eee7ee1b5cc8e8e4b3) (k 9 16 0x63af592ec888feeb6ab81d13542de69c60ea29bf943f57bfcf75b55c28dee404b77861bc59156916604de5f71fd91bbdd918b16d1b91661f9bc2c514d48bca455f884c8afe451a22dbc463a1a6df163772337abb91bbdd873768a4d354ad5c1ab9025c66b323ec451a06dff2837f6d1737225f306d7e3df3dc49dde4e8d2ecaef7c2d328564a71a47331be16f039e14f091add88e7e4f8b11eec29bb4f28b5c54a2a62abb916d372dacc5b55ce6a136b654f1ccdb373acd35c6e92cdbc3fb99be98b4db1b6ae2ff0ba9b7b281de55bc79174ac7c1b45bc0750ab9ac51483757e6e41b5cd3cbb0b4dbee578ad307ceb354e667b0faeda66ede69c6698b68d412cc6f95c246a6e8e7e29d1d6857e6ed8c2cc2466a72de3eca9e19eca8b0a99df8eb347f373ed976e7678dbf9457998b56ded119d33dc495bdcdab6838cc25bc7329372bcfe524cd946a09668e7e06a4177e2bf12884d1cb6ecda15f764c262853d99809ee3c98fb19c9510bfc7f4a74d24c73da8917c6b49507f24ae1f9455eb480e8ea71173bc473e2ca78cbade437603a9d1cfc934593916921ad39263eeea40f1aa6807531c1faed48a5773a94f137007356ca09558a32569fa53bb85edac40f16cf94ea1a96295c538b3121f7bb8a745e26745bc8bd)))))) (br 92 (br 141 (k 10 16 0xaf5128abeaa53181b7fa20e7c7ad26bcecffba28992888bb79c7dc4f5bc67616d9ca26444515b3b35cd666fd298cc69ec251b7bacc7f5b842ea96d9c579272bea96cc8d7b737dfcb7aff387f295db3c37d76f8fe0da9337e94292f9283cd7738a61c32666ba9b7ba19f770a949f8a628a13babdbcede9eed72fd6e0ba347efe180d1fbf5be3220f8cf218f8d0cf1afe870de233526dde9045acdb70dd061ec9046e5beac03ecb3ccb7c724ba4b1eb80b916cf21adcbaf6d90c36d9e14eeea8d16a1ae41a0c3d1a5ad9aa24b3f1c3964830d8c3d5dd8cd4c67a5dd54f085d7aca1c1320cd7bfcf45503dde83675663df5abf81317f5ae3926ac79fe73fb3d6b66dc08d512e0bbd1577c4a2266bcb5b2c7856895748292b62507d258432667f824618194a2524ec16093a51fc35caac2c32aa1a19823f868e0b072e2e1916cdf2c8d78e44bfe0cd786609044f7249d82c22c5f724a9e25ff858327735dc9eed74aaa262893ff5e1628d6d12c17172a96c8b578ab459dc34c91d62621dc4b5cd5b7c6fd71296e5d7834a2cced37b9d8896fba41aa69ada783e198fb78a8d6358b152e96dbe59113bc8376b63eddffc76d1675c36ecb3c5967a5f9e21b5cb0f876596dadacf0678ada22aecc94addc795e305a17acf486f38dbb5b2bb842e5d7a887eb6eb0ad9f3dc86dcb2da646b439636d9ed88cc876d36cf7cf10c7c5b36ed46db3d77224335d462d5ae77519dd916a768344253bd6148e7b9faef6fcb54113c324f3b3dd60c826b1fe0b3c3e38a8ec9668b5da8b9facd7875eac7) (br 132 (k 9 16 0xc3ae1ad9cb55fe1859ad9f4479cce17f0dcf145bc6479f456b3e48678ab877f5c5d8d373c235edf0d75debde9ac235ece48f43496976db1beab3cbfdfa242c7a770ecf4b3543b3d5572e1ce6554f6e7c52a8b5b2d676fe0ecee7bdf4f4593b9f68b6f8fe8af337337411560831e9cc7a7f54ab0708aadddcb0b3ded73259e6fda21feb4c8b9e79efebbbd10b5a5ffeef91585face4954b63f6c9eb6c513de51af4524cdcf1af0b72c4f1a31c456005c915bd0f3cc8ed0e788bf405c9af430115b6d8bb5b3b16d7ef6486bacef272a90e86d76d9dcfa5dbde8f8d90975d115eaaef6f08af928222bdc2ab018777e33f3cf3f097f047f846676ec2ad05d850325369b6b62fcb776e264e356cd12a2d8c87e6f6633cb6b69b636c86cfcf2216d9ada6d851d76643e371e0ed6cd6af324367e7b90a8db5b2da6486cc2cb0a3ee28a53feeb39748b33fdcd44c26d9456bb622ffc95a2cfc8646da64d73f427c95a6be105cd7b69af7ef4a27a449062dce112259c4dfb6827febc5c3208a2cf92b4d7c2b62742220914ffb66b1ce5a0dc8c382cf2bdacf547de3f584fd13af54ff1173b55d6a27bdaef78a90cb7c3e5b5be7bfe0a7f7086fb9e7f29923622db924dfff9beabcc5624bd150ad5b25fb882bbbdceafd6c22b35689545af15a7db0fad79d5fc32f) (br 123 (k 8 14 0x5fb081eb807ee372f4b01db7bf920c8956f085dc37e2bff1ae2b852409dfc1b6e178301c905fcccf08ac1fefc0e48972e95c20bbd24857080eb6c1d3b061db925975e3999552d9ae87715535d6e0c7a8bb93b1ceb695e7ff381accb6e77e94b69cfce22eb689bfbbac871e9e7dded77f0f5bdcc18bf4a5fdd0f8bf7a3edd13af7d55b841fefc3f9bbde1f84bcf78b6b9c5ec3bbc6d8d965fae80173ffd6bbf9d8aa5baf1fbaefee65d0fcee26dbaf18876789eb625e271b8f3de42ee78fe9d0db871b6fffa2163cf0e7f71fd8921643b89fff7ded89fad73f7df71f54c2158703dfc1867f9c1e1c456b42a1f846d83dfc7396c3e33587c2dad2536c743f9cb778d8ff27ce7692866961c7ea57f39b6c6dfd1) (k 10 16 0x6bbdc226b9dd70eb716f74e5ca2b7739d8b722db20828f4aae245b62ee34aebdc3d536f3b2a3d73578d7aa2272c7441a86b17d637bd24f32898e5d79d81bac717aa36e7fc3ddf38e71a47a6a35b38348b5c11d6349fee72ee652844431fa2dbbf16e6be17a2de0906587f9671b71fc61ef0b246ef5b43cb02216e9fab9e55a5c30cb7af39d2506d5fe791241d7aa57e30ca08db1fbfa21e088dee676318d43ba5d359aa5399ccec348d56fce0f844d6fc4b4a735b0892ffdcee87b30ff2ca4537e5782fc30c3c86737fdf9febae61ecc6b7ec595ece2986cf320cfd6731b8c066e07b19786ed735c489e7e1b4da83a86cf22a6a896822f0bd0619104ba78dbbb19821139e5d7852962f5b1907eeff950b60d8644253531dd0d45b29bb170c8ccb7748eb0cee85dd6cca4c97ed75bffe218c22ff8615ac7f1f920c85044d75a903f24c60cd7c26e0a4d759efc22ee3db5fb88a43e497bdb68938c3528a0dda9124fe078c4f5276590149d3fdd912bdfe4fb69640f5d4f3b15eb2db2c9dc5951b61b744ec07d67dbd96d8ee2c3b18c88a6cb6d6f89bb87c864493fe27f330d783e255d4fa2cc43db84688e3faa317849536e1149a2cfbb2da71b77db0532566dd9e9e5d2986d8a31f28eda92217914ff8dbfde0d26d1aca02c371b798f98938d46731be51f7a0b2cea62ed93d6f1bbae8d2a647de17985772dce6e720b0aee691770a624b65123cc5e1e16e3bd65bc46ea79cc5eb7511775dc23e01c9eed89e7627a51cc89dace1fddbb295eedc54b2e2bd8f08c6a6081e2344d2733777322db0a5e88ddbbaa0d1471799465d9137bd148a924b3bf6ce22afb6439f0adced0a2cf1d304e99d52eb90324e41339092b789e055bfdb02b0b9c33dc428d234407c90ac11ce5d87d1af0360a88bb8d41a4f0f923f978ed1ab91db3b4778d7944adefda14e3c17b9c4a1ec7893045f1643b0890c3117211a5dc50b77fccad)))) (br 96 (br 133 (k 8 13 0x1462bd2684e8aec881cbfc54d7a4d222d5b83a4c15cb9a92cb68343a4cdd345dc2709a8832da15cb8f4bb23aba13fdbe5afb055b98eda251eacc501e2707414e5e8c3971af6fe6e4cfc7f9bf772c3a99137a757bc4ea84f8b7cdc7f0f6dfacd1fe13197ab41922137bd628acdf09833d8f7e7bf34ff24bd04fd918a033423498e6377cdefcff2fdeb99763b910643ee485f109fb9296732daaa274a8fbc488fb6644def7a14131cc97a7ed539d5f977444ca8aa736beecc7) (br 65 (k 8 12 0x6c38f42d48531db481fe4d194c77a15f460602b56d006ca1f5096890618a30569ae5a9cc90bab77746cc72a191e8456e1f92b56d07c361edbcdea09b5d484ba99a0ade782b79ebba163fbcf6b8ff7e541dcfa5557f6c87dfd1ed1c98fc4b7238f5af6ea43d1f1edbf11e98f98f56d223d73b708a2c36ad8f242dc6118704723d4c472551ab42229330c7d451d06f8d1661c91493c65c7321075352b188bd3197a0e9d46d781bd7173d9807f58e4f3df) (br 145 (k 9 16 0x467f9938916e35a47bdceee3b47f211a94cc910c82b4211ccf4cc39c9e8cbf057c9c89ae26962bbdccff8e342717d0e9f9fe19530a7fae21d3f3f4b5c50c1a87bb90c34c91665919b8d11748bb6247b862d8891ccf1ff2c96423ffc4fe6ac41699ed59064fa44825eeab0c9f62e1ac8fbc7fc10852b37322bd5dcdf54c732c993baa9f838cc38a19dc286a68871c9bd4bf67f6c119658f3e96649b99935678b3cc91202d79f86e66e3ffae3f8f68fda3f63dd9a3d5d0a4c08c7e233cf70908f1672d2821992d82ea41f66e0f3adb792115b85661cad0fa33dfe1c109bf4a227c46789b5c44b6c4c30b1c25e1b884bc3515bb316fc7a9fae2b23f11f7342db3c7fb963116611e32eec117b3d098e81b5e8eb411267bc41357b2b3a03acdc6584d658f0fa44465b351efbeb4867da3709fb3def5938ab1c72fd5311e8899ef10163abd695e3fb26628ab23c58cf5a264306ad0c9cc5d7b99d6c81) (br 147 (k 9 13 0x3e8ec378a25320cb91cc85ce934e52b191744bde45f757a245c198b85014c838b65d9972490d09855a008cdda2e699f48667dd561c9270e65ab9ed1cad239332e2e014bc7167b26f547112640ac7ef2f77ff0c8151e585f1b8ac2d66fb1b8df247f4d05978cf66f037d99150f3e3fb970c7ebb133edcf6febf47a22164bf6977a6066846dd0c9b932269a2915a6dde167b284f7898ab1f8a1be9e36f22b4cd33de26477722b7fe96ea247921b2a2857615c93f83614351fa846973cde471de5faae6997a10e0b248a6ad2b1db82b21d2d15a0ac3415e321caf50723ed75a9dc1582bf3df4f3d24fa8586dfda316c643f11a0b0fe3ed75a8f3e1664ee2ecda26c2ccfb96a7204ac72d5ae8596bfa2856e8e5adfeca0d5a8cf9a7e67dd9) (k 10 18 0x2b96028fd0e051fa1f193414572ffc69cd05397a7b751e798f96751b720b5e056af9a0a7d2609ada1419d1ed116599d7b91cc449be866e78c1596493cf2d981b2f7c3cf2c6fbaf3dc93be3ffba217e159bd93248371b7f0dc6bd4c54c2bcf6387c28456c6cc2c937cdf37f98ac66dfaf9657b1fb0cf963d0a4c1da23e743b3d54f63b7c119bee88dfe622034e65b36f837dd7835ea99b292d0b63ddc4a3f56904a3c5c0df692050cb997fe25c71f4bb2f957ec89bb8da6f7b17fa0e4c9b86616befcf8ee45afb477d198cff6ff0433c35077f37c23edf47b873ad79e7c7732c08a24226648ba132d987b4638537c3f48d18e514b265f84638d3090417e7b9aff7343f87c231fd8fd8f4414a2008f8bf1f1337f634116600c48648fb82088cf24e1109660cf24eea64f71157f663df97bb875377b0c8ac10071c91c8e424b61fdcf597fe16dc9f4233902448e4fb0ede6ee8be9d79a6f4198f86ffeb11ff2d29bb8e54266ec8c58726e1b8d007d8bf22ce09be393e8496c7feb2c73bccaa456d0aa70c0adf426fe2380c56b57223f9e15ad5f4159ee1b1bfc11cc192627722633d077f3186799a2195163ff114a3bb32f48a37b3223319b3f9b90a2e485e3ff37c3bb3e63322fb240adfc67bad786f0e132c46a3d871d5c8cf754a8b5e0e1fc4c5631ffc39eccc13f6044674a7140ebdf41113b18dcb683a11a41032cfe62247457b24158f442ad0236f319fb325ef81fcb43f644048acb0565db4b4398306e397be4d136ed9edf6b8570679cc42e7c62b96c8cbf75e1ae156e1f92151ae1f8adfede81b8715e6a7b8fdf8cd6854bb6ff63faff7e8823ec7af6054a0c7b5691b4a9be28467d45663db78cd5799b8125b964c7402370dcf4983992cf3d550b593ccf5568c5dd1066856a197324ac712e01c6038ff1ca33463570257a8d34aaa16dbbebc2c8b553dd54dbfa51a685ad1b1ebb8e543e8bbaedcc70775dcaa6d5dcd26955fc4dae6e67dd9))))) (br 90 (br 80 (k 8 13 0x731430b43ad1e70167b676609d8ce524aa1fb8fce1273af7ca23ffb02beaa23ffb92157b82b6bc15e0e580e4954af4baf7c45e2057655efe06b471d6a20165b5ecedc43b78fc4c636ad622ac415892d271fd6c3814fffc15845abb39feb218bc8750ade64b2dd2d04d21fd0f1fb20a5abd7db41392b204eb13fcf1ccafac7115d928abce657d6b371e24805cbaf3b4afacf78cd9f3dc9445d1586e0cb3fb7fb2513debb88de9455c52c95d9f5d52895ea324193de829fe7857642da2405a2aac3ba2405889f3c509024ae67252c5c8b536805c5339feb066ee08cdb445a7e96c2c5bbb8cf47fce2d626a2ae1919ddf319e79ca8a1fde3642c7) (br 120 (k 8 12 0x19962318e9c8aeba161c010a33d77e31cb27976e402bbd75e0b721733d0a2acbb8b019cf1d71c8e96820ff0f8cec47ecb7faf72438e86b2ddc3a3851febb558256e163777e7b2b8e77ebc2ca496bc2cd78b8b7c63eb4a19f1aa833a7e33cf0a72dfebdc802ca639e2cc1fe58ab8ee6ecf79ef062acee4945b935eab38f77f099270bc8bf163c55dda5d6253d0e71deba57c61b4ce4a7139caeba8f77ac4c29f8724b8c3ffb47af37c731de8e4df4bcc12f9e1381d78981d4f57b9e3960ac385624b3e6157baf820cf32ede85a1) (k 10 16 0x15dce693c35fdbf81bd0e7e5d7667724daa399e77fd6977ce69a76b93d9efaa9e4955062c69097eab3b92eb663b4524f58b2fe2af59dc823fadcf64e689ea0b769eca4986e3febacaaf5d51e917acb25deb35b9ca2398ef105eb7f558a2b29f6e516b59ed7213ec8929e97e79057ef3c82f3d553ca2e5fc733faaafffcf3e88bfd7b27e9fabb939a049d4125b7233552cc57313cc7ad97e8ae6415b9ce7c2c8b7b805ebac96516d71ef3c6bb3c19aeb354d7bf8b8063122f144c47e06b7c75a58e0ab8abb33bf8cea45da5e31af6e061ac97a21e5a4ff87f73815f163f3835937fad98f71658fec4b3212a96d571431fd88dde2f2118f1a8caacda6b284d45ce0bd6642559058abaa2cf6b5b9bb2a9ad9b3c70fc1fbf949a86ab43d6b21b584733b0e6b3fbb03cd67f2cd66acca2359ab3cff38d93fe88ff52e2a30ce6fd29d7ae2db8cb05e5354458bf11213d63d6c9c74a29198dfbf84387cb4910c3f98f7dba4bd660f59dfc0c7f8c95c90bd8bc4e63df25eb35a33c3dbb4504de95c82f88cf33289535d177a7b4a243f7fe26d1c466c848d72acda6ba52c992c9eb9ddadc7a10a229be0f585fb93b176cd697416cc27d5398e1ccb012aae74723f8f076973bceedebdf7f13c772399b9b726b183b5498f38a83d98500e682937d8e49e6b9ee58e873e5c731219ddd4d992c9a4f39b24d278b135a26edcc5c70745dc594dc8e648125dc5872cd154c1fb35d808eebdf16c2ee49972590d273253d6f691c8e12b720ad0ea9e97d88bf66df2d21c77f721309bd054d88be27d884c261973927bf8898ba0b8e256a6676734d73db30e7723fea1c8247fd883ff1ee74165f8e772ff1cb721b91c833b179c72fe7fbfac49078ab30a944d060aea129cddfb0c89658a8f667dd86bae3399bf21f50154c0ace02c3d982b3f8b7721d3fc90f6cf7f82b435efdfc5fa59a34eddda3fa5731c0e831ff196e4ae47f0e91dd5ccbdfa1af))) (br 98 (k 8 12 0x114941ba787caf43937d2dcd71bd7ef80dcbba7a555261324ad185449d5af1f47d5b0937697cdac1aeb26942b337c00b699a9303ce64563c1a3f0166a4d28537cdf37e85687ea118685680b14d49d7bd1c8bfd6264614e4f334ce4cdc437dfc9709bbd1ca6a149a9184f50c9e63fbe86972948a59b38a6355091cf3fbe81046e78c72731decce60a73221ab9bb1ef1b395e73a11c9a83cb13ca4e6939879176311f661df1fee4d52ad84494fa4ad166a660bb535f043ebf8a4e4d2e137ab6d) (k 10 15 0x754a3aa5bbbe12f504cdd6d5076c2d76d7732e48b5916e1411c6c96608b70aee1ceb35e0b0f676a8133fbd223b5eb91acfdc3da3f709301c1fed01fc781e1f76c3629e070915a50bb92780ff1e0e6afe41019d13179abed53f1c8e57e286feeef83f5dc2d9a865ae5f6172613f759bed79b7ef47f1ed775fcd218355c7c5b92eebfd6cc2d039f505fc7e9b4fdbb3467bf487e3c825f20973cfefd726a397dd63f5c8fd72094f3eb7c2a43f7ab0b53cfa4f0d54b1c198a0987b0849f40da0e126b8a942da29910d4eb81e7e14ebd0807a57f143154937a5d88b1de87baeac4731d2995a1ead89607c926438f745a2c51eebe8bf0778784934131c1fbc47c991c3ee9f8c78c7932189b5dd88f0c4dacc80fed38dd969598518528c29e7239257d5a2d394fc672d5b18f19e848bc59346e017af5945a02c32ce6d4accea03dfc4e38d71db291cd5f476c36324726fb3c79beb29344ae8c39afacc66e339f7d9b52d522e02878320fe3d9ca219f734f6df470bfd5c8dfea2ac99d44d8fc2097d897a899b8ce8b666b8e7e7b078feb4058a7e8d4d261ba6f51fd363d0bdaf1cb943b85184dcccd658f542d45ac40e217671cc596bb6d956c11677559856ac51ee864441990e10ceb10e4247d7740700584845565acd3c52785caaab30ad7d16c5b1de0235997970c43278b5bbb064b7c45e0ee4d401efcee3381c2b0d51f5b938f284786772384850cbd015628f745a3498c07bf3b8b79485c04c7325f96826ec2ad90ec2666b618e0f3a986c70486734fc26f57b4af14eb1b42f070e2e56c64e2320f2c2204fae1aa45aec0a6d03995d3702b583e398bfd01617f165d22e644e7ed194ebe2cc2272bf44f5354e532ce7e1c8075bd6088500f7e55eb863bc3fb96110d990c1f59ac5596e14426b0bd85cc33bd42bf5aac352bd565afa02c38bfd71d5e0e77044abd611e18522cc7eb0715ec79bf16e4247557a1b191e49e7b1cb7f0d55e438fac1bb8a5b1e2dba3be14f4b6d)))))) (br 120 (br 92 (br 145 (k 9 16 0xc627343b179349f542fbbac23d274f0b6040f2a3a017bf5acd0ee2dc485b022a3be705b9a251d050279d34aeac45a241409ac85b587c70660a396a5e573111e681d0979c3fbbac4f0c9dcf26b22e93848513ee9bbd7e3a1e5fff03f9b746bf396b34c81ef42200c5803ad9dd2c92759163f4715ff3206ebaa0d7b988aa33340f4e8739b74b2640826b41e139a57561749a3cd074822fff0f318d03b462ecd3f05f34aa9ee47a321203fce37597e6c5a39cdb7b1d035e8e4b4ccd81a762563a441b360ec9facfead785476020f0ed687e027b5d3bd6224ec39dd265f8175ae30cfbaf7acfe6813bd33225d23dc6cf1531cf8db701568b45aad072a2d489938fa0e346b890231e634f9afa53cecaa7b1daf02814a814196ef0a9d02950713e3a4fc48c78773214080a037422ccb5c2d2719ed7bf8ffe269916bd26d506a3eee11c243759dc06ebba6bab12293bd8d47a308b03742a048397f1cb515026402e0e8ef7fe6e188b0aba2dc487f543b0ec9a3b3fba4c2af62daaeb9ec5b55ba4d8f13e4fdd923d2eff8f4fcbc155b8900e448b3faa9e4fcb072d89dcbb460204a2c7711cee5e01bbfe35ac9da6844b31774fcc83) (br 151 (k 9 16 0x2a81f74b794c53053f5b27d56080c4f6ee96e24557f0ee25045894cab36553f2637c4e7a16fdaa34430e8f83eb7892181add4cecdf36d54ff1a78d712359bf8cee1dac4180b16df1c8a85bba2ad6e3a04f6768ede0ed1dbc1de31888ede673bc480b1f1348b016762b63e045b8f9cef62def9da9f90692638db6f9ef5812f38301878b6f2a63e11e48311dbe77d67616c65bce90faec1aa623bdeee7f546f42d1763df4db90171b6dfb5077bef7ac76bcd60f0db3b4d06030a8f816359d815bee4fcaf339b26c54d6720e37f59be3e7e6f9da9bd37c357b6f9edbe0e5f0c82a241974adef866830b8dc05dd3f0298f13fab16c4e5d2dc38916f7c08153e37cb4cac6e6f81644c38e02dcf449991d852ebc5d5b198257fcaa678feb9e89e242dfb4601d53dc66b2dc6e762f8ab6a931fd8b9ee2f71d04ad9) (br 141 (k 9 16 0x721d104c9eeb7fe378ca786f959040f90de322722419be57a0c944a50664b920a24064c0626550387e48289ff705eee107fe180c1399f3ef24fff932586d7809dbe7cfd897bc09ff52cf6c552db7a593e665616f7d12075841ff867f81a7c99044a9f5b00c4eb60b1ff0c9f04e17e7d3de498138d4b0760d795978b9547bcbe16c98c5bde942dd539254fd62a9c8f8dbb7f21129b5a940f6106e4c691f5d537c3cb792712b34a2f7792e6bc321defcbf3de3744c5cdf4944eee9432df17b9ff8592c92d6963f1cbfe565f0dfac324185c38e2ac32ecb10ee9344eab795524c8d04e858823f5e04f041d0fc9260760c32a445bdaa482f1fed4196a7b604ab61c905cec3fed61889b5071c3f4d83f833b7f979ae4874be0ea686c79d2634617830be27c98aee0dbc5a060584ca3b58656c89b6e067e8f8bf1abf36a3e6b19dadb955120cdf492bc4e7b604e0c89b74305cecd6721d16ffcff959ac3e7e3c8f8fcdfd33b2f83de896f69bdc4e2f9120c85bf61a786e9636d55bc88069627af1a1e55f163a79017ff890203a3e07ab12c7c0c4e5a84c668fc313edcae3) (br 67 (k 8 15 0xecb2237459ba596d8b2db8be2298fc0a1b4bd279837ff0dcde3e86fe089cc9af7a1795f242f01e4e08b71d2dd69cae91f92492dc8cb2a3a47c6b1271c2dfe3e13c4dac7f563a47e1c2e2c8fb79136fc56c459bc29c4e682cf922be4a59fe22b304a88ef4b2547f73e25e64309b8e746c1a320951fdacd644f40ea78ec3553e61d83cdb0ee3d7c9076bb8fecf1513a5e2ee112b045dccf37c754224986d96c7f1a79e85f35db81a1a4ef18ff3227fc3951ba648a8e659ab1be3afdf) (br 146 (k 8 16 0x16e827f2dd98df3b00712de9bba7b8a63f6f6d8378b44d5c64f9fcab05120caac12ec4a7eb0c906e86489ba4c0eb6c17d6ecee8de2b57182adb19a3dd127a4e92b5403dd330c882c59e7ba2e92899de63369b60f8da773e6b6336cf745cef7c5d1f09fba3e3a92cc4382257fb3e1148433c8c1920dc8a271d50b66c7e67983783a171f03a44059dc1cf18e8f8ce760307531d2a314c9e3fce6c26d4c7c533b1fdc9fbd09bce4ef736787649731caa4b1d6d8ab05243c74c9074e6581d8b8e5e952ae3dfaf) (br 132 (k 7 11 0x287c33cbbd1adcaf2d79fe85f9690174619daafd04bfae490f08ff2fadc3e4d3a57fff0daf88492fa1eb258f80a959690bc0b389ba1ff878a339fed7b0828e6affd39d1912af2b6444d18e7fb25c7583) (br 76 (k 8 14 0x5b5505e0cba78b54f536d8e64f16ffe4ef8ffc602ac483164ee8af72ff1fc39e48772ebc4c3b16fa5cee3df31abcaf1f6d8321fb2277419ef27857c9033b16e5a40b8ef7382d84ff9c865553c6f3f656b73bdf16ccd048277005acb996917c246f5b9dddd6552d8c364e3acd66b58a2d2c6bb59bc63314d54189158964462d849dd2249e31adff9c4fdc7cf7cc6db9a578b704dd0be325bd54fd637d6cbaf3c84ba37ddb04c18be1536940abbd885e8237e50927ff866af8b2bc244f6d89b45ff9922ca66b3b6e56c110be2d3c5b53aa7f89973f5dd1f0189f8c824c1f17f5cd0f) (k 10 18 0x6d9dc1807f91d024db4f03dc8f942af1b69e0fabdc912bc0c0b083af1899043e6c07cb0d67c8336078518d6f7ffc6bba726b16e3f74178fb903c7489ac1f7236cb63ba60cae8f9075cd949c1d35028bc3dbffe15e444f532dca344c39b5a134d84ebc13b52d07db8e8495de7dbe6fdd08bd08b4cc89644716fc2e58e992d4d6c7c9f41050d2bb8891f3538878af920bbffe9d0703c9b864498d053f5e9b5a9a22668af3bb9060464ad00db616c664ad4f00b4da686ff2b4243d7d1b63784942b7c81e6d915301a598d664b91f22444a6cd2355dce724a5a087b7ffc5a4db4caaba445a5d224ce23fbf6489d93d1f318981e44ddb20c02c0f36c12b436d68ed7822f43507b7d6c45adabd04c84499d13858adc2e4102eeffbb616a9b095b8ab5fadd4c9b1ab7c1ee4b25fadc8dd1f0a7e4f7a78f3db87c88295e87042aaee0f5d1fb2b45ddbe4b410fff00bc67c824c579ab1f4383256e08da96e1f2c741ca822449c6fe6b24ff444dd0367cf87f9f15e4c4b83079ff7e58c2b7663563e32cb8fa6e1974be07de5bcf3165ba1c4da9fe969b73cfe303fcc9f614bff2dcc6e65a4087588b0a1d4489f8bc767890c37b4c1d5d5b1fc6258f8be064187fe414baf27ec95021747c743b856f84c0cb109ee63e27b58e269e76e16e4d78c477890fe36d76197fab3f47b66b2e5f37f59765e31e5371ac8bd2cdfd7c4b9e8239c12d7f922ec2e4c37f5e307d0dae489d7827dd6f838886bc20b2e9a403aee3aa5081fa5622d436ee89748729e071f85c791f38eb3bdb9125081c2ea7e3591385c7c50a2101cdfa1f1f5e26b9c07b550889b375623d6b5912f5e7706de37c1c9e37e7dd234ac4d677318980727869f597b513ddb50ac4b277062e7a2506170694f50ac477b7013873f245463d7bf5fa60f95eb7d61ef3ab7062dc6f174ac7736c6b1bc5ee84ce906af5bef8e76e36c1abe5d0587aaf527349b64facdd1eabf7c7aaf96225055ea4e696f9cee9385ce67ab24baf63cb55096ee707457b7c92dc0e9380dce6916aa11f143241b6c3763df4f533b)))))))) (br 90 (br 147 (k 9 15 0x1a1f7236caeb47bcb5d42829995d791f8534dcd2cdff16853870f3f9396cd14c6dbf33de7bd2569daf2bf3a97f1d29365ab624597e7e6ff8acbf438fa7f8e23c5d43cc8e5a06f48e17c2ccc3fe474eee8590bf27a2756bce4823b3fa547cc6c30bb9a4729f496d815db81dd4700c287c033e6b96a5f224d88306ad61c72a4f8e5d73d131e8c5aeef6ba7c9b6e5aa18352490dfd7cf0defce45ac77507eec890a2ef7a50ddfabff06c31373e37d24f6c352ac45612fb22536ae0fa6fb11f5364da558df8334d07d88ee015db91be0c9bb70e7bfe73f9be0f5694fc1edb9c29758b37a255cb57502105e94f6fd8040686977fc8a53e4a3aeadae53fe44bd94c3224a41c7d61fcda7a255b136b139a778cd09e73d3bc67c9fee637cd12c928ecaee693a4e94b3480a63d4a25284eacb587e1549ff2dd27b60e84b6624debbab887509ef509ff526835352c4807652c67a6e687fad4dd055fa14b5e93583df260ead4fe12969d605f9b6e4d3f8f89e260c1a2f96a137f1f1e79327832cc372f420101f9cfe1b4e668df062fa50987c1a5f05fda7bd65bcdf179b83d971e737dfc7c27b7807de660c2f2f8f783396bb772e3599f620172030b4eb4bab3f2d5e73c54b7037386d1ef3e5b5dce7348eb16592da2dbcb789570ddd2fddf16a7f3db17fdf90be7f968099c309bc9c9aeced0dd3cb904d2a6adb71583fee7ad624545e3e2b9137498545f2c891bd9cddfe3) (br 145 (br 155 (k 6 8 0x17831ae3b9d2eef46bf54724b56b5d64996cc3d4ea252564a864f82f771c971fee896bab80ecfb) (br 215 (k 8 13 0x332c952c8cd1f589fdddce68f41fabcf9ee89662bf6d3c8e6b6643cd1e91d367c9a54d69acfed84786ea148facb2d6c737561b9ad99ad8e6c65e6cb20697caf2bacbf8ff9a077e5f819ce858749c660dc1c042f679f15edb5d27c5dc3898fce97643030257ed8b214b334062caaa73af56648cb9965c741ae77e9eec805d213e2b1723afcc85ff1e40a399c4c3d713e3e9fd77348f402eff9ad73e2aae1b8c80d367c56e8879ad7ec991673f739d7a3d046a6ae11999f08d259cb) (k 10 17 0x143a727b9f80a7ece1f9cd17ba05791fb382aaa232c9fab81fb6258ab93f17749393046ae33bd33965507542015d075719a68fc07bbee0dd2d5c4fabb3230ae02b33e666b8b9eaeb33fed9e6c237b9546e66b12dc23af2eb5cd917fe894a6eee92aba54c7ba2cbffc67120e1e83f38f5759d6eee9674f1b635f6a6cff6b99d8e3a5553ce6bc33b30626774b9d5588cce754f684d6e9253939d53fbb3583fa1370fdfe3fcd37e130673ab3443cd89d338906e670c9bfa7ba2e5ffe0e7b9178b021dc95c580a846bf6b3362b4c59fb394257a84d21fa8429f6c49d1773aa73766421b347ed1e419dc5d32166dd5f8cedd9e56e071257c3813a4e9588ee1dedd0e43d78160657618523cd0297646238523eb322c53fb42d322a8ee675a6f9ff112b8f864306eca0b858d9ba01c63e38521e6ff85f99b24f1ce59f7e6d433f6ba0d8fae6cb50c78c85063d016b2345899d549668895d063cfd897757fc9b3beb3f9091c8e8743ed019dc5babeec5ad625b703892bdce1c087709d1ba43bdbabc5a938702cd69a67177348faee90e04c74f156036b2f5911d7e148fae190ebf5bda10f0c12ba145fdd9a2183aed3db64b3771dccf9ff2bdac6306d6e71ac779b66bbaf7fa0d4d014abd83b25d99cbcfc1a0d8610e31f1e18510ffb37fc1a43cd5a218507e4d0f3436e8cc1d27932847f642f43ff3ce9a7f8ee0fe6d45d964f813fe68121b1f5cd932e2391cdea84f1e5c699b363edc58a6472d5c474f4dd50dc37072c811666c7ece667c2600abcdb5c1b8380871e2367326b8dea9eaee2ee2ecd031bd51ce6b279fe186e8985977cccf3a21a16c613c4917117fdfb6c73e5a869bb31ae2e35dcf416bab86ed7859fe0637b3ed39e09816ff0f6ec9659fe17cd9fe947fc321ebbb8e12b8b32bb016193f4db395571e7fc2c1a1f8376c4313aaf76a4581c8b4d8fd9c737664dc0daf35d25e80cb43718329b9f2ea3c9d6cc57595cf2c89c19871faece3cc78346babc1592a430e867cacc4817d))) (br 141 (k 9 16 0x35ee78e52e139a0debc688ebbc9099464bd7cb098ccd7ea01c86275b82c3fcd430275d92e36bc82961a4c57a211dc558e670c668906413f9997cba2ca3b9133eabfe6f8bd2eb1ae3fcfcd4317636bc9609e0932b2e209302766822e7ebadeb60b8b8f24c4337472fc13f5962d82395faa894f7a4b99de252636bc557f12cdff35c2723d52bcfaf217dd4fdc8f7f92785edf8b9ae93bba5d70b12e26213aec13a5cbf0d74bb9ea1a3aa5c1cb007963e5b06bc7d4b10fe79fcaa7f85cdff0ff2c2d65b793e4a0609312ccf6b84e0e9366fb19f0e7895a84e3fcf8afdf44833b87fdf0e95fd5c8df544113b7ca65ca7d52eb57359bb9adbc1c94f725f693de4fda9fa2a6b6f1fc4213e5fd7ab06bcaf5eacde862ee82d6cdfc6f7e86830afdde16fd10e2daf4f09f96f03f97d687dbe090b2bff469b954370dcdb0b0fe9ed6030f8171edf96f04eddcdffa2b34373defe1ef37fe4df99a01d78d2ec3aea1d7571737ac084bfbd3e3714cd627154c46b026bbb15ede236fb38fed6a6e70de466b9b1ff7cd7ebe406b5a6225f5e2c57c59b8d75ef3ee3b2f185e17b778590cc95ede2abf8876bac7f79e2d75ea87ee7a90c6c71affe36dd6de687f44da9ce92e5e2d52fd41926a3b78bd775195060bd16bb6ef0b7e88597d7efd07fd4fe1a686d5bc2f1cc9249fd06d4c9bd9) (br 144 (k 8 14 0x365cab5b8fc7f7a013d155b15496679d34cce57858c2e9bad25652855e6d28cccf95e0631cf81209b9045aa271cfcd5dcd20375df1d525bd28c1bb7b9916263120718831621f189889dbcff7491cb9f3a41fdd93a3db07e6d0626bb7f975dc254e9fc0c10989edcb2aae00e5c593ad70098cdc3772fcc219974d1874b05f910b60b2b8161d9612d82fc87718bfa85bfecd1283890a636bcc420fd9f5abd0c51cb1563098cbdded706ffbe07d0e7326c126c4dff620ed3cd124d820393c15c144cd8eae735ad29ab3acb1b81beac44d268f9120d624144f6803cd4e841a03d6591cd6354e69669fdd) (br 149 (k 9 17 0xf6fe0b12773a5b19ef41adbdce482e493db665b81953c8b74207482cb53bc2e168fdbd4249c43c2fae0ac3aa143a78ce6e7c4ba68af5ba980bfc7a5b45c2e7971f8092796179d8aacd9b2a9efbc4d19e6f547f7a1136f367c5ba5a7c1710d6eab734d3db150d663bdce3cebf661ce4b32dd240eab3c66737d39d087d50b7a785f36973e1b46e379f542ccce7fb564167dd807de395a94c660e58cd3bc97179e5ff366dce01a68dea9e816ddb7c9662bfb5e49a0289a105efa33ed85c4d6f24e44935bd3c1bb7b4c5e3ab7cd9b9f5dcd20cf371be6bd268096cf4a858cd01cdc6f2d9662c0cf9ee0e936a626e4ad6f13cab2d2366db06e1bb3ea8b73719f2de9ef359af2fce5ba5df9121ed977d7eacc598227498cb2a010146fb50be566836b7b3399b8fb6532db79ef167989023e22798a8cdbd3c448114205108de022b366c29b79362c3723973eae018dea942e7444bfdccd2e759e7ba24e727ab302f1fe60add88fdbcfd3783fcd99ccdc448f9173604758b973e034b01a59ef37fc0764add0eb0c5e79dd42f6f670619e73c90d371cef793a0e4567fd5ad5ac4a6707ce8ea60bf273eef0746cb258a80d0fcc35ae05f7f9f0ff5fecddf) (k 9 15 0x2fd420c2a14151cfafd417f9e7550cd37c5efe150a0e5887f39e7e9d65a997b8f05eea5afea6b792031cbdb84b833f5f9d22a73970e34050292c1ea6b9fe5814ff246bf5050d3de6ef2fc7dfc39faeb8271b2c75961cf50d8f25ec2c330a1f3f8b45e2d7fea008db2b052e1c21d9ad9217a7c142fdfc7c87eb2d2447bb27e68d7a07e589f82749312753f2e1c8229cf8d27cb7df37eec9455391f7fc73393cc5617857a836ffe39afe41847f2e7d4a3158782217465f9b97e0c5ffdb790c93f6bccf59c912e414911ff67f98d8617736d1c1856057d43e79e0dc874662afe04ebf1597e11875cbf8e91d0f3c2be761c55aee7a9cc1573e787239f77efbf839621c565a196c1199d3ae6f951c9be6fa62a66fb387658bf532d03bda496bb7adcfd3773764b2fccf93cc3701805b98e1cc9416d8e40f7d2e36bc15c4ebf15639e73f2c44d182fa3dafe8147fdf962f06027f7931967e8cf19fedd9f1a1916a1b3ffa2241f486ad77acfcbd713c2dd0f563bdce356b11fdd04f7bc77b9d74ba9425ebd9c18ce331de39c2ff573df19dd967e8d7f3da6f0171e4eb07f1b3e2d63c905deaa7e4d187eaee19e747f9f065fc92f0be4f810be862f8e43014d4f8d2ee4974449b4964974898e5e0cad9)))))) (br 96 (br 97 (k 8 14 0x7b8222dccb3562d87c222e59d54850a58669bba163e916e55fa9bee2750d9fe62b07cb40934c1e68121bd6a99ef7798fa030acf9cd17752d4ee4190a90a0af3ea49ff7344fda93fae39feefe1ff8609c9f2a891374ce62c5dc596c8c2d2de69a8b4079b363e9fc1cbfbcf3e142b347c4fad89a0e7f8b97e41ee3f3ede4f91f3c60eafb87fc1ba7dbdcd7839eaa40e4cf552c7c47ba91c787e995233f1c5cf8fabb00f749a1ff23eb95710f08271a05393ff08e7aa92387f882cb173e64ad9) (br 67 (k 9 13 0x1b2ae8f877166bc682fb23ee43b824aa9e1cc91f388bcd5e1ea412ff0890be8fa0e161ff8e75ee1dbe1183cdf1a3a028be382f614e89081c2c787fe5d3fea9fe14297a43ffabdcf50664bf5ec1fc9c63e7b248bde84644f78c0d860daf19f8eaad372bc823a3988e33d0570d7ad0c438fd8298e08f904532d4393fecce257c594c15af3187887c62980ee6bc68e829b97a2989f0f8c5314dcd7f514c5305ce22fc60e83bda396faf1f046e4370a5d1cb197828790b9cea91bf5ff963903adc17a91ffd91d7fc5849b76b566c4ea5f15ff8bf52f6c27129e606b2711882555c8c31d41658e77c8e2a5ef419678eb161989e217fb3d828075d32737e56c82fa1cd82f96f63e039d55c463d112b6e356b11aafd87fc42e9eba73070bd87fcff1cd) (k 10 15 0xd489bd0b92b119dc37b9bb695912ae7323ed03c352cd0b91e43c247957bb367927f98d979849cae609b27e1116e567b96c8c73a3154b57117ca05619091772f627ffe365b52d0af0c6f4b4dbcb9e30f7739b571fd9ba07d0f651e47d64578774f205860c247ba382cbee4657f221fba2ced8c7b9abdd0edadae86957ed090f2c2e59959fff89b5a0926822af0ce60d238c3fb3745d13e3fcc6a99ee571f8123f13a05d5d1c289d477dff375887ade3d15c122d4f5dc736077d953cbb64fc6175df0fcbc6b95f7fe3fcc9e925c4f5be5d7f833fc2f6234c64697534fcae31ef919dc1a57348539587f1623aa6e06a6a79ccd31fd9ba0ee3a61c849f847bbf9a754d1f6185ff8e6d2c8711b36e427bce1e4117b892bb3d47f411f5369dee65a978587fe592c95ea6699bca7d4af06e42861c69774c1ade10efe9d10f36354d69ee7be99a6a60d6f1d208fe0a1e063f8281702c787fe6e31abc5357f51cd4c6b92842f942730ef45ba98699a7dc9de4bc5cde304ecfc39a63953ea02134e77b98daf1d0dcc7c4f71b9785e5ad785f8c187b9dcbd360a1fff2c0afa98ed41e27deb189f644daad93f2f844cdb4caa7f6489225a6729ff27259e53cee27c2f8edc793c9fe30639b79e4f36e509bfe7b74cb2ece83ce6b56ad62350b5cbd08a33bb4fc8ecead67d54e7446163cdc33ab5ca48e6371ead88b3d4be13f18311ed536790b0ffe6839ec232c52050ecb16c915c44df0b7a4d937cc0f4dff158e43a030ecb055687708b43a36bc5d1a06dd06a7ad1cdbc073d739b08cb50927919a734d89b075d231d11c28a423f737fe183e3cf36ff5a9a163166b8ddbd120b70ade6def4b0f918fc171363a09c236b34be09dc49637fb86f96453144bde16ab5ff0e4951c87eaf233cf7b9f488879fe6371b3))) (br 98 (br 75 (k 8 13 0xff250fbfecc7fb99a1ffe669fef2cc06bfe9659e5986a1c8fd0cd2fcac350d5cbc8e5bc96441acd1bf3bc23ee5e99e473c4729bfcf18d39ffd27d554cd1cca6235a47be9cef969d0ff72508d74cfff334f2cc3d57b90d4ba3555b8e99c56fe65950739877a11c9a8769529fff24f8de5f15667f949bc379579766379e48838ff1ab973bb9627c5f27549bf2d9d5c523994cf86b2436c494c261f6f661bfc8a61cffcadda6f359a1a8623b83bdf827b43525536980e4adf2c8cfb6439f0b3955c2a89c602cdf3e8d4c3ad5e464fabc639f6b57f6a874c4a434390b8f850d45ab730592716add5e7c27cd75c5bc2e4c55ade58f7ae8b4ac7f1f90352337b7e7f981) (k 10 16 0x1ce1c2991c303cb4269e0b4d48f98460217e98c5bdd3eafae6c02dcccffe1176f9b391291268446f96672b2a579fc29efa50732eeccc9602ce59c723ba6d2b2713694e66e672b1a0666a0f6f1421e466dcc2843c886acee443f5579b2f69bf423fabcd74c1c9f6b14b3872e78c725669eed7660d2957998fa2befc8ff80b1e5eec45f68d59c4affc66a69457dd81c8b90df3ef7e72d5de93edf33044df34cca86697ee6712fdffc7b9b8c7ef2f4cf64492e2178778d67cf7338ad3efa7be9d225fed325912a0e08b966c22ce3fc3fec9d04c3e44de56684bee0d7dd2b9b379ec548cb2567bc5bfc52f789378f716c5cd8358b27e56de5f3dcab35737c1acf8a40843695f6df9a2dd5d3e16e462cb708c2cdeafedbf2c350462fdb7cdc3b477350fc48e91debc723ede0774ef570efec245a9aad9b66460b137bb1579f003cf905bb11dd5ce3c4ef4855c1f6f3491266112696f0b6255e7dbf2b1123699b78c2b72ae2f6df578b86a1acf86f2536fb6f918f6ce078d425f1fb6f01c58bb682cc69a96b249c559652e77a570b93eb20a39966aaf1607c811ff2a5ba189f8919fbf327ec82c47e2fc86f99beddbdd17fe0400a5f5291b7d86e21dd5062e58861f359b3e1ba686a063ffe7aef81218aec2ad623e27cda1ac5f686ad6e6a6cc8c9a79b73c9e6779f4156ec44642119dfe47d620d2b1162942c533b0ca50bf9ff199c45da9739a964fb39dee5ed09709cfb108a1719b1e7d2558a9ab87335791a7e6dd6278f0b719d44259e4e50bc98cea212cf27b72244d9f6ff3331f27788de49de34e9c3ed07ba01d3a2d0d5c97c53792512b5335231437626345b96e445b914e838dfc6f66ba91a15fec6d858dfc7ccff31e43bfd3c35bb52466e18cf286875ba9574e8b74aa12f97464e6f225429a50a5cd4cd48e68ba2902c35532300e95b797e8673870d6bd4c685392559d5)) (br 78 (k 9 16 0x56037d050b4d7bfec4ed2c4bf3563e68ea753dc3f3d6b052cea875f90c3eeab116fc8521c2ad622d5ff63da1573ebf35157e6684a55eef2d20df8092ae7c862ff624a252d2ac5643bf589165bf3ac3241f79cc6919f72194dd86a2d7d5bc204d60276c3c97fa87f7783e85616b35b0818625019b7e0d758a4030d8416420d50dd75a784c7058b35583747877e33035a0ee24ef7559691cdfec4ab61198509f27624f1dc3e0efae69763b87c55cdbf0ce180d1f5985ad56614f090dccda6532daded0cc6eb11ac2638aaab9a6a464b4d1d4ed9a08488416cded09eb4ab4a4cbe130b5b778fb7e098e2ac9e259a24304b7e789e27a5f712957cc4f7689e97590b92127aac4f4856beac49a19c28ab9bee11e17198496c8402abd60cc630b9d4e51f5596bef9570b119831f395d895601707a8f3c3eebd88b100b01068f21d60301bcf762127622555f5c22ec8c14990162c79c5ce7ee9479d7458644b3f87944f8dc8c1aac49bf2ebb223ceb827e3f0f2c8417dfa5933d8f8e78fb6c7bf4e5d6c75a5565f8329d473ed95870a4be22fcb80b878597e0bd497f593676dda17c7d8cd3f) (br 75 (k 9 15 0x6ef02f861617070e765095b9323924e7b6f85f1e17078b031d65062e41896eca6fa9918079de4d29b944429de9a42efe0e64395203d49942f2c2f4ddf3b83b832e14071a66815c74f0d67726858e0ee17c8908513c3c0502058fac3bcdd9785c6bec4051f0c9dc1c61a65e42163b29d88ef11ddb3b11dec21112348ed9dc1c8939ef83be997ec75966df9ac3334234f5a61047ac230bd893c27b434b7cc2964eab8a88c0a72bf116b20e884b3cc3b6ce5f9b4bc058b3b65f9d428efbb8e3584f0c488cc3be05f40a7d394d1bf73dd26f97e561a4abedbe099a40a1e4ddf4e86907bdb7ca839126b61df0244936a85e4d2697fdb3b9abbb031f67edb5754ea1b7edc5a78bb458e58f0a59614ef5dd530a6c4eb82f3b8bb0a2f8b961cc5dcf7e3a50b5b28222173d6757317a507785c7dbf3681df08ef59193c5ddc708cebbe754a1f40f17772c72954723d5448fa1df59c91b31d4b42390e1022d5d7561cc597cbf39871c8e63887720e0259469b9f62d6508d6f68235a11b7dccac32e621c1d28078b730bcd3503cb537c096b1f580c33199d065c5376f5f9e4208f58bbd72100de78507091f4bb01d65db900851f1641970a073e8fb84590700b7d820bc1cdf4a22cb4a5645a9bb73d4f38dff38215a8b51deed9ae53d476a566a55f76402c5202f77846564c3dd69f6976208f0accaf1cd3f) (br 93 (k 9 15 0x753a81e571f2d27e03fa81c9f574e9ec8c3b87c1ff8f4f2f81435071ce6b350164a0879f829639f413aa1c9352301f04ab31284f113527c5272f529d070be294eab899d4acd48c6efea3c9a407355dce727d5cd94bb83eca88b0be174ac2f61526a571138f7cea412becfe6802ca4fc569738d20f6637c1cfa3329ed0a4c8a53cfd9c050f13d5c9ad7ec2fefa5067905610e649d429d7080e685e36239cad763f465a4fc5194f54d3a8bd8c3778ad0f0d48398c82a55d3a3d8ccdb0b1913edfc7cc353b46a0b8da53e9d52466e14a78038ac31734f3513fb4d69a94e6442fa1641cfafe14cef2215deb1f45321750a259a43279f4bbd6750a7b9bb2f0b80e18b99f49a1f4af5034a19d2bc85efb0beef0ae0e22d0bb7cee2567703cd9f5dacebb10ed6069e43cd0318b5d83195f54ae403cd8861f67ed07d0df43e8ef0c67b7e6a5bf16bac79d6c3210fec21e01653ad3cb505e94b20ebb725d8bd9cb304663af87a8fe3fc91f21deca669fc7) (br 81 (k 9 18 0x7e023aa5094073cfc3c07349342f098e1f8416095881c0e73e6a55726a18bb2ee1a6ecaa48e7d0d2958098fb2f9ea15d56479abb82790397604d638f31eae33bcc766253aa0838f711eb1cbcee5188fc4bc9f7b4cb002b47fd8867d60d6171fb9cd073657d146876beac27239bb9ea01c88fb2b01fdc0bc1fa80f0fc79c4f7714f97a4f300e6173d4470ac30f65520398f4910e3d1a5863d263fb136c9525967d964aa7e2e17dd82b352c871c8c10565853ac4b8409ae3d79bdb1c798f39c95d84df20e63c73248b39b106ec82fa23c923d791e089f028ea75854ce68774d26bc7a907e1e4d1dd5c9b1d991e085238fc4dd954a097802e444033f0f05407d8ab0fad23c8134802e40273cf9a84de241860e7ba0ac466f69f6706ae416ed5c9a6aca4356c5c8187dbb0b1fac593e034d27c5e5a4fc6785fc53a07b7ad87d80ffb64f929ee77209a55d4811c53f4676812bf865e21beb09d4bf3b10987afd9349b0b30b8eb208d70a12bf86a63925044840a3e100e45e78fde57b81efc0d3f34ac49bb855ed5c71d717858bd42c92ad3bbe585ff7d49209c9f09e171cefd95eb008ae1af11ff4f797cf7cdddda7d308edebec43cbdca7356233369172bb38fec245f5f6237fed91f99659f012b11999c37bb576f8098edf2ca013d63b7fb10a1e459657acddd4c19ebed673773c849bbab9d54c1c82ed24b3104d765bb72305934278589b0b4b2e24316bb7b8248b0bfc7a43da3904f93ec76f86e2420fe4bb03f6ab916fb6576ee6a7723) (k 9 15 0x447d02c3efbc23763b8fa459163c28ea8614860a458889c8f2758c7a2c566cd80a44fb1209de260fd4cc2800f5a48b32f809218fac072915e08459cd00b1d9b7c476644dff711df47dc201defc4533e14029058127e3eb57891cef68e11350d5ecda0627eed1d8eb051133848189aa9b306ea424e5473ec5a01cd5ccfab8c6633689395faef9186a0899fd9a4353978847ecda23913385335236608d4c94896345d9f7c231ef0afe3902b7e426faaf59361b913dbef277c2e0eae771ecbc2f710ad9ea00e3e6a2f6f8e22f7f0be0ac89793d5c8468efa048cc0848c25963df5665f03babc484fa9d77c09d406978fac00f1129512d5d1d9fbc2c425d888e13219b004543cebbe15604ce1dd29215881d5c0219de2f8f0b852163fa092b017d7de03a4336046b4fb476f8b445caae49c02558fc07726b362fc8d33a914a337d1e48efbae12c72bcb23979dc85cc7aec962a3eb1e4bbb7f2ed485693f73825d76e4fc3c7d1c82b59fab8bb72f2397d1fce9d65d853f8fd42a47ea525f161125ab8e7094fc0e1e438fc05c570ab815aee98fd492967d6b61af12616e2f700f5a516aea66c03d6c2238fcc7bbe591fa7aefbd))))))))) (br 124 (br 96 (br 75 (k 9 15 0x9692de06d2c18e859a2c6cf28ac95054679c7cb870084ab2c9ffe79a54459602293ffcf359fee10e5b3c03f9112ba62483074038e97716e5865944d79735ef504c742a44d111347ce19e632b25053b4e3ce4e950221d9e19c2820d690c494b6789a73650cb4ac49fa86495ade0e7c96952304592b69eac701c8a3a26b091874530bee1cee67d49aa890e4a63e14127264f4b0f8ed383a27783acf24f2c866f24876283a49c722ac28756747c1181e69841408cf15966a0a854933a6268d307963a2752dbde86b8a60b7e3b2c94298f969ae5a3b4e7f9681879f3dc131fa7010a9d27bebe30642c042db58e062d47cb5635a074f245af38082b8c1e100f0cd37bf514e8a1d5583a4cf7e60e5ef9252c4b90b1a08b456fa3ac70308bd556bb96e4298f905688796820e9ca7032080f1976e658e9e4b35406c4e2a0c741d59eb342328e9c1f2ec97acb0463bff81036e41f370fb) (br 141 (br 151 (k 6 8 0xe418d91c3e860f92539e418e7a8e40dd6198c765825963937ea0fc20e66ca8c3e7f53dc72351c9db78ecd) (br 136 (k 5 8 0x1f4e7cf165c81968ac3903963a010ee103a2a25fab90741cd) (br 76 (k 6 8 0x4d268383ea630f52c91708d0a987acdff0b29e35854e55759a1e39c7d53a9bc86f1f6f9349a58e83) (k 10 20 0x3a9143c8a67baad09e47fe22c8b53322337cf4754f8b04676c49272c8dc1c792793d4cdd8b2379b0dc8c3aae0277c6124eeaf264ae331b86f352d05262dbdc84f89752247432897bcb283a4b6f9b9d7de2980ed353b7c4b90613c8c53320e9129bec41d72ae5f8249a4163f7cafccf72df3e2d27d0e4643818a60f14c19dbfc19368359eb6241f61c6b0ef809024e5fe5a0e33d3c6b0a6cd809cdd124dd9158a81f54a37863c36566c7229ad7fc48652cdf248e9a964b2a07d45dbd08e2cae3a448e9a08cad1729e2ca7f82d772294cf783471bdff34da415949a30dfe3c23bb84447fe6e0e91ff5841d7ecd0df189be7876091e4ddd520819d4ea0424cb8b3d7b124a1dd5f489a7f3cff2ab900cec3784aab910ee777860cc10b1e42e4846728a0e45a70aba9ef63763fa7e86e0858f038464a79764bbead23d91a3abfe2cea8affb221d9eaaeaff357142297b60848775bb1a0d929eb456792c81fe44ff9232a0afed53fde415d9eb3421bae2107218690dce1ba6a2f5722ecde6e43d399ad229349e26de0c74551d29ca71bc74fb140d17cdd4e79029eb41ba6d526f91ab5a551a9a0b934945d9a8ef17ab9004ab353ceb140d80eadc8781b08c09b949bf17ff0b084065a49ea49410db8c43832cf515be82bd412fd65831ab1d879541967af9e032cf515b908792b441c42f3c7c551b1be583a707c724b05e192fa8a304232c18e84a6d211f22505d68e48aa7223e12cb1c81b15a5370e6240f5c2459850c092b364309c7ec584ec95aa37888e8a3c2b21deb36173a9680c43ad15be892b4063f4e01f1081709ad20831d03c0f119506c2727d64ad51fe07f2b3d411063b3419ad07bfca84bd408ff0f1b027227fa6a55505f0ecb81f09225259e37f914a28dfa875bb3253a680c5af6c7e9b86e92de1b949bd7b6d89346ff225d47d6e3c37f926849359e25faaee26b3cb29a1212e2b15ea75b8f0ff4d5ed9b4ff4d0924b3cb2c22bd7cf16a689715eabba522489321be98c16a257230600ab80437ddc8c1bc5e98cc6ef78ce4b7e326c46698cc59121d57055fbe40f0933dbe7c0d8e3722cd0cf134deef16232284dff95a52999268ddbc370acd24c7bbaa194b08c1997da37d3092c9caa588f24cd1912753297bb8cc3b8cc7cbe3344c3516f23c21)))) (br 135 (k 8 15 0x1ed668cd14747d0e83b64b5078519e100a1e0e30f5ff9bee1122fdc1208cef458cb3c3f47511ca9e1f192b54032d678de0a89f21fa3e1e065b57ce7483a3e8907424df08c4b3c0eb3276af271ee6fb503af7b59a1f2aa247602fe8f878a392c2b5b4d39ee530499e01f37f4ea0a827572e12a0cf1655dc9d9a038c15067501bab3e1cbe4e05332e0e82a249de8b02992be45a930be878d9e632d4981df937af9c477c16024efe867c3961145d44a82d3da53c345a36d3a629c8ee64b09fa274a83b473486fd074e536fc15f72b9bf5e5bd0860617ed476580d28736a1582b08107524158598b239863e28da818e8b5f267aaada78728d0c7eb90f0e7a8e49d072c2317c07085fb900878539d530f50ecd37) (k 10 18 0xff8b0ff2b366c053b02cd6f14c0a969a0c743a75e685773a67a93702a4a6830c7fb807f700fefe73eb4807f75dcef14d5c03fb9efe73cf75da2e7783a29e157e7463c1c7abb692ee490e2c536f60b0a69d4d00ea6e407f25fb9d0d9f2c1ce152269cc58040fe45339c32c4b3b9465d81e5cd9bde814729b1600f142805ca6f906ea6ca1b3cc96436a5d0e2ccd0121cbf726934750d662c9a4db24b864d4bc26406519a1c8eb08a70e5bd2a03438d7053571fe10de74cf5233c0a1fe10de768cdeaf52d4ff398725f52ca19d525bc43bab99b44b3c39f28639871be4bd0b59693160e60c5c32d4a7723cf9b22c8e6f90ff393312399bb254a303dfe725472a74df229d0e57f4438ddcc3ab1c821b8187336a547241b7ce438324bce0d878e22c9148d28d7651b6912be508ddf3b469ce60d320bf8524354b19bd501ac3361d5233c9b520e88ee5866e8e4bd0874e9e4fbe70206418e08c11e638468c0e4991dbe743864de19bb2ecbb1d2794c8d3d50731e49e554f3d3c18b2ab42624be101b0eb9856e138aa8e4c7be1c1adc2b875c23448985a83f31d2e360e428692e0dc60c5a1dc26e1ba387bef112aa6f5edc4bb9d2d7ce0e9315c2a455b50e8bfb52d54cd71d1b00f126b8e8d0575c4ac61183f70a9114c3a7313868825caafc1a183a348b2989712ee70879ef1924225fde7225d0f6b1c7b6e12ee58c4bdad112e36913a312e26460225cae15b241d015d36ada41d6790e49c87018507586d424530ea6bfc0a1d07e51c29ed66bfc3a4c6f1bc22da41d05ddb1da46f7111af0c2385bc24f706259d223dcf41b7f92a08bd26924f223891ded0147cb59a630d36a3bef7f2d9853808fd128d8fa9aea313a5439fca186ef71dc60c51fd0c8a7a3fb4637b9bf7183a7ac6546806a7407f68826cf5c5a2da71b8abe7075ce0f19123d25c9d075db05cd77b84866fa1983f7f257082369d19d274fdb28e1649c0dfd0970655e9d4fd1a74afed40e8973ccf0a75deefa42fdc8d2399dafef3198183f4e37c7242ff570c33c4ec634cf476fc697e1a4f14c2429b09bff873a98130cecf31423068a6a0bb56361f71d0629bc8e6189514e708237b83aec77acbdf)))) (br 98 (br 93 (k 8 16 0x1fe39cae0c3b06be7ce067eb35937e1a936614fb28ec98763bc9a4d3b06f6a4c1b86fcc8aab4df24d3b2d49b9c453d2d7ce37f23b3db350999d355e7c2a4aca7a23b0a7c24eb4b9c4aca924059d82b2505469382344a71500b3b921582e7348063b68bcd1c527d9d5d68f3ac16e29a9e8f3a1cd67daecc87063c935d90e6b3431e1dee70368cd26b885b3050fdffe54835ce8cd4dfa837dd9dbc9fe7e83264d27b5c3e7e939f0ec3b6787c496745261ba843ba7bb5a4d1bf5f6749acfc95a98f64de4e935f2d1c53c9ca79fa59c18ea3b5f9dbe79f6b8b6bb3f5ec9661dba279958fc4aced4e9c5dc2c0dc60da3e531f337df) (br 99 (k 9 16 0x2939a95d3e2ed365fb087772c5d92f2d9f7ca2066ba4df924a80d0a8305ddb097d2138d3a758a2667ed306cf359e739c184ef9ac5b7233cb60cf72677109340e4235e597effd86fa712577671b92c6a9b9b3e7617e2b5a5ce1275df9a81f7381f739a479c9b7e7b64d739acf87f5feb4307f678a82e2ee43e6e75f83df26c07861cb9d7e3e0fe5949bf581b1596df0f83f7e45dcb50a6de450d112e39d73f1d253ae22cfe5877375a49b34b9c0a8edeb85964b0772eedf476cc78e72acfb2e846bb31e5d3af7339e4573cb21daf366d5cff0a873e211bb5e5b90dc4bb9d05fb8f13cb2207ec0dd7491b818368c4bafc2f8d97bfd44dab83ebb8177c7923ec6ff902a7cd7109ca9f11621530453eaedf6cb942e7069a13947cdfebe41a124f9aff8fa1fa9cd37d09284fa3f3b15a469738dfedbfe419314bd8f6765751d62b8971b4ae7d1d1c226cde76033994d1d19204e3db352b8f7a293be3f44e07ec6ad) (k 10 16 0x29f9f4e7da01f69bf4e03f63b7cef6a7d94ff5a9a9335bd8e55c92093dddbe639a10082357909b29b5eefbd47be129c6929f7c87357b92b411a563686fb2a2dbca2ce1274d81617f703bb799e56049e56de678b87fee06c7f2cd63e4f5b02ade6795a2e0f93d6d771de0ef6aff0fca3e705fe9ea0da8dfeb07fadda37726a087072bd7144ef1243bb5ae2c8711223e757fae7c4f905b97dd5c6f7b8b657378b2cf8232d80dbe58e71f08e6cee1a867738f87f6f96e7d804544595a4e153ce3fb3a28dc373db9f28b09464b335209ae7c873ce4bc52a44b5b3570be7f0059e9e6319f3e23361f06e449fb5a2164cc7d402e0e730c39e9c6e0c7f1fc7c25dcebf17fa8bf02e0e730c1f00be8327c0d7e17c571dac91ca18e7a8372f82fd272160bbfad13ffa2b6a0a84eb4c62ae707845fbeb09fab712f7f6a2bbdc73a5c6e44fb01f4e18971bbdf5963fae3d2c3f11e318da65b3f0131918d32d9f8048c19d5dcbf17c8b44368dc8c865a2d95efc0aac7b9ee5b92ccfd35c177522dfcf96f31167e57010dcb133916048d2faf7fc893ae3799cf3fbcb18f5cd8bf066b5dc7797e725dca29349cd23ab93a986ee44958937a877f3eb35085cbf73ce2a05ebaeae0d37e393a99275e3258b7aee41f7dc7d2c7d3feb83f63b5ce571486f8c344f4dc9663f81998bb9cf4e540fb90cf371259e26ff8c59260fdad0b4373db352b97e3f82fec3498d67d9ed1082135c3f8be9e9b5aea1fc1de17fda78d59e0feb69ccc7c8bb1ebaf6c4f4d88b5af38ef00ab8cc6e6a0ceaee1dae717e58e73ddf8f83f2f9aefe6a3aa982b3feb9b9a1ce3bc964f3495c026b663735e60fd4c43095f97e0e5305c822bcb064e7c867b8dfa9460df9e329ca831edfcf70c9729f5c372eff4a7e92ec04c5e9f9e3d63a4e96d2ed8cd427d34e9cc649c667306edb3c18cefac7d07e73dad130900f51a29fa4a20412ee7e942f770cfdcb633bbe7244b8e718a1530dda6e619e709c738c68ce06a1eacfee4216cd45abf39cf8f598cb70214421fbb67798f996e970fded6e4c1cbdf3b))) (br 94 (br 93 (k 9 15 0xd89536137d1a03c21d657458cc609dfe7e680793c21a4f99dfc7592cc727f1f452d7a11b1c2532df02815c16884a19de196faee05260c0a91a20d7f67e6bd0510f55cf9e7a9277cc603d561443c4f5755b3cfbf949cae137478dce2ff1f59a252b91492977c1819139163052e72344511dedf318e7526a1face7e1f3e1177efc3b3a4a688bee71287c9663f8ffe41dc9ecebb9b124a5777d269c86bd88b346fd6bbd1b52c7d63770c5994668362b1c137a637e93efece4fa4b33acd138c70b24fe8cca8164f8678f2123bd530e253e910aec0f7551155583499ac342715fc32522ac4e2835ac26f46d4a0c0acfe6beb5dc4c50ad2859eee387a446acad9077fa13836bf959f9bec5dc19d735cb4ace925ae1b1ae13939e493eaee67d85bcf1eee1188ebbf2812571186a64e13ddcc79101eb6ef992b1102e3b35c70fab58469befb6e646668c9216f519f240d27868c66dfc637cacaf6901b24acaf69368cfb8584d1c3b476703cf3c3a4ad7c839d63fa8523b9dd6e7067bfc923eb26c6ad1afd4b70a937) (br 99 (k 8 14 0x268e4fc4b1bcd0a6085e5ca52cbe8271cbfa23cfa7613f8788fef4b067b47131a390d612686b0eb8d9702c57c24d12e173cb1db25bb0341bc2ae4fad08921e03f96521dfaee71aee761570187f525a867c5d9a4ae790f00b6163c52962b164c282b466b8286648b26444a82b0b24d1b5cb4c2e27f770a96542c85eb90b4b051668caeac9f0ca5f5152d32b099e446684d9f1373897dcb15c9645989c5dc70b5db0c84d38fd2d225766a4e50e3c5189e56bb323ae12d5712548c3d4e5934644394ef0fa66f3635fa48e2fa8bd9928fe9ae2a1407fe9ace5ec07c5fd322b2424ad7b322a0defc270574fe8d06bce3703c20ee1c3973b0f512ec20c1302ceb846cbdf) (k 10 16 0x3f8fa6e7c6ac27890ff1c064baa6fd850bf8f9849a6ca84b121bbf4f753a906e12ea3ab94a220dc689fd8a3ad867c728e3953e134e566c0de6dc8180ca8a2046d33cf919904e3703c0c2f9686e1e8fac4592eba4e121af56040985a13b68ba7471f06e145dc37558952fac9787a8070ad6053df0d08ab3bc512ef38186f844b8d4913f1c9f2f91688e70a12eb46a4d18349ff38345a42713f462d19243638341a2b2f1742c23e66ffa03050d492a5f9e41812bf1a13ce5cec3d6599df2247d1f4d23abe833226c7711235352df9d41fb002c6dfba40ca9124d990fa0c44a79f4497f0ae852fb1fc4a9e197d2ab400b4f9235fa58c0c093dcfd2eb35bdda61dc374a276312831a4b21c19fa6e177c4b3da1df45626d3c095f8381e26d10b9ada17f3a8fd370f0a26e385a947e29635ed821094fab4019b250912b673f5dcb3cf59362585c0a1bd092df936893f9b3e7606e47422edf5680e9a3b7424da7942ec4fd4c7d0247974afb1748b1279a5dba11acb7a80eed90b36cdb381222e05f79f84d9b8e3922f4e3f09fd8b1acdc723aeb053f738123bfd531163fcf9d42f62e5024169c3b757d2386d3b35f59b670e4cf366fa9c682345bea9e4ad323f40594a9876c175c58b4672d908ce8b36be8594672d13949e5c0b0cec9c041380b36fba10280f092633a2e387f1392b69d6c5deb0d068a6158f4d864e6922f5a449e8432702c44cf161dcc78c78500b118b22e6c39158a22fef82b9bd608ad1a9bec0d8ac0ad7e665ce7df4deb142b468bfd604830d750a6faca0b2a561937531cd3cfa7bd8e4b5ad1e5d170b9adee566ee6ece458166d068a61a4c33fe80b1dc9e016343c0922d12a11ab69d287d3ffb5382306ea365a86e0ca73fad9201c39d4dc284ba1c1b3ffb230a61c09c1fdcdcd1ce5716c972ac559df7c3fbb60a7d024aeab233561651058ef2b01086c4f122565a9edb271219588dcf13f8ca4ffe79b07e5a425d5c09be2dea5f05f09754d8f17afcb3))) (k 7 11 0x3b3483b73a982b443c04cd9441a27438ad5f60a79d0e6127ffa1e15f603cabd0a6e7017ff47c6987ff4c878503c4f7394e24ee7cf38ec4c27e93931d9a4aa4a55569f23b73bd954890ccd828494453959db217393de9b26dcba99fa5028159cec3d987bace5361dc4819720868790ef653ac2512cd9507e944b370ee6ac7)))) (br 126 (br 96 (br 144 (k 10 20 0x38a48ce08bce2711b3f5991d4e412fa191dc6895f3c6eeff59f61662fd9247ea62924bfb24e0b912874967934feb717b0f1147c457a8ff2f8478254a7930c25d0e4dbf9e26d162eddc8bff9c55ce3644e94e2663899c9fd066eccc6feca73351389997cf2e30ca96ad5937c89f1cba860ddb8443743b169db11e92497f63d0472493b3c589750d6f4e378762f9751f4361557e2bb88ce856561b8b7ed5c462722490568e3409e2e128d3651ff91c7cf30c11cd3de92cc07e27e9268c51e537958eda4178d0d91e4c2ee8bb2f511ab2a20956784ea31f072e1f2f1a8e485ce92d1860ddbd3882cd1c53a78730a9ca3437f069369eff2ead62c701f0c8736b77fcdf61bc930bf642c85889908c479d19bd512e2291e22ddd789efa3342d66c7f1f0576e228ad6bd789568d9136890be478a8e114f467f1ccec07899c9e91e6e8b1339e73d5d387a5e2bd187b1c07ddf2339e188f79da78714e27a519e61dd9b147ab23bcc322f4c2f7bfe242a6ff11c97fcec3b0e14f3c4bf522897eafa399d9ef4f45a70a15bd3c2e11ed1e54e9d8a3a25dfcba3ac5147d5622b3b43b5884160dd62559dffd08a309dcbbcf07f903c72e774f3422f7b4c58d39ea1c282725c6792e13fb820c0e9fcdccc4ddbcd034dc1accb77fcd19e4d5b713572e3b542118ed620c8a5f156c898c9b71581d4ac680b9fcec04733b01060aca76036f4e0317c2f838aa6f8a37570dc8c858ddec0f928dfe1360bc50066dfc7c8a665fc23313a044ed381c3e30556c64a7aa7a0d9ff35062c4b942f208e2e110c2c7ba3351aefd915e88b1c36435bd1a72223dd08d38289d25c6c2757756080a13c526dff98e18909e15e6dd9b29c0ccd4cf611dd29d3c44d3bdaef93d8bef0bb4ed54d61371d50ea67101b7008de6c3d9b0e82ab7751316ca9) (br 149 (k 9 15 0x7903ffc216cf5ab7c564d3dc9b078be4f78f7b7aac5a7861ea7479df524533cc5f7f78326c5f0f935fe41861f268306f97d9f3ef66ae5c011f06e4620cd8186274ce789d72e0c2a2f22d92ff9085f586062f80c5ff780f7c561d83b01923e0115074efe26de788cd09f340a6ae5c33873c1d3e8ef2e9c83be2f62331bd093cea0a926a1ec92ad9f7ad456339e7bc5601b219c2c296a79f363f91765de3d3e6f903e0ed973034c96f4f3b05788e74ed12e81a7b73de4f1cd6de516ba177e7a2731b540df39ef0619f24678d4eb7855474e9c05c9d59411ec1739d51a6e410d03b05d459f2598466f39da892cfbb06f92cf4f16f74466f1f0286cebc7a0cd818704e73af70e92ea3ce7f8a5d022eadaad3999528c02f71e5f19c380bb65de7db81b46b71fa6f0e2ac393ee254bf49c33f3805fc2f9fe28fcd9363c78f9e4ee9bba0f94ede339b4f2895d4c077950d76c9b17e56238bef26d145b29fc8b66f29d17cbb6541f61d3dfe09d8776f98d1e716906338717e884fc5c87074be367765c8bf0591efe1) (br 139 (k 9 16 0x1e5ac57feac8a13d56a19b2f851eac9ffb65e2a7eef82fc5b5860be876a44815ad61dd2d66cad91e795821e7da8f94e078ac33c56ef9e0e48f3ad4ea518d5ac514637ff56013978976532179b23bcc500942f3c777dd238f3168ca333f8e997691a9f5360153f391d15e8bbe74bb7bd4e9e1854fd19f462a642bef0614f383a8e7e33a27d3c3b0b94c6ff1550886dfa93d20ac287e95f79f8a12e79e566a385409be2bc7fcaa238d5bb642e769caf9e3e7e92ea328de78ed11bffcea3b9e5d6ef539e7538f9ed265effd25ca83155ceb56f975fa457d27c747bc1973e7fdca97f08b5525a8788f6b6425c56014719eced648c9c8840f4e80849e92acc2bc7082a04455db597753ce86978850be3ca9ed5480843a27c57f6cf3fe9525cb5337b37ff4fd2b0e6db8256fed06a424a1d86f3aa65d96239ed13cdf1775632f2116cf7aeeaf3a7376a553f38e9df4f971e619f2185056dd0fa7ce5c7886cf150ae906b996ac3ef3fab020d8e9f3e13fc281d1582b1b21bfc29d29b3a53c3b85293edf3b528861585dbced3f10e52506d43b0b1c19f26ab30cd4c0d322529b93a7f6835240d12c967997bc2bbede3a86997bc33534fd58387) (br 119 (k 8 14 0x6a6c0fff08a6bab248ad4f0cf211315fea44f857dc5a3d589b9f2d7d8f317a97c499f7b3df586007cb57d453dac91f7f0bb8fe1592ecf0be0e856764481fde200dac90a7bb01678d8cf89d42c0bf1520dcd5856953e762ffbb71e75acd80527926d629166e8c4d82ea75614bdab80db8ea2a858179b14716a97c09f8ba5462ee1380975569ca8fe10be299bbcdab8ebab1b1a6362995a715d71e13aa9b838f0adcbc40e3d9ea67c09caf04f79f2a061cf67bb9e717b1c5ee2d50e94bf10cfb9bb526c26e8f8c30a25ce65c71e51a17cbc4ff3f5cfb28e7e1cff4d885f11f3d9ee6cbe1e7c2ceda7e22aead6bee19dad5a1c39504fc227ffa6e8c679e722c2c1bab2a356e7f4b53fd18f96b6e39079f61e4c7) (k 10 15 0x268154faa4db91a356346631c3c291cea5f238becf11c68731e48f9d5ed2756fe4917c2d95112afc555485437aa3edfc22ee1240b905d580d0a079f52c71c828133523313c391d988be1bc38fe0a870d542038e874ffb614787a828e494ce1c75c28e4ad261d3ce2f62f8ce1eef5601c91aba33a97cea4f06fe0a3572b768de1d9e21649c0a7125f0eee21c69ef862fbe0be2f1bff9ab33c539129996f8313e9285d2b2174afff566f8054dbc0dc917a0a7fb4df37871fa13c3a9d14dcbf90bb59224efb564967f119ee297b7e62b0a74bc385efe05fc5ecd5837f9a29c1a3827871a4709db708eacd5837f0970629730f245ddfaf63fa3c91768b36a46ad4a5f08ff7f3cf0e147497a8c0bdfdb16affc758a5f3ed99e75053234e4fbc4ba8f7c183b921d95f884e8d8d5c79297b703b0d73aa74e3f469b99c38ac5b87dfd0e2de691d0e3409d8f6fe1398bb2dc73325c822dcc79253ca75069782d94dd8c9cdf163c92201f25c4bc4db62877fa90b0b7a37d6bc42a897e92ea4b5f60bd48df132f4273832d5e78d7dbf867b7c19a67a23eedc1e5ca7fdb6fbdef3d6a733d0cffc5245cc8c29e6040ad4fcc15a9de9dbf93e3927f9bfcec46030f24291e7eafd955a8e77519c91ced533d4885dabfc8e47dbf96a92017d11d3c8e02e5fc477fff27f9c3c11bea106f3cdf105b3c2f1579e6d088e65e2a0d3ef3f887d2d53d7488fbff548e47042298a7ccaa4413ffd0867d39feb16adce4f955346ae5c9fd59bf1e6dfc9f1b14f8326e67ff561c69ef3a994d9d4e75d61cf8593e53bb8d65c3111c5cf75d5705e53ee6fa6e48a65d9b9fe6473c94fdda60a58f7bab88ee910ce7c505e9f49298a310bf9d757a79474391de4670f49c8e87678762c54f5621e9383b53ab20b3eec8e870ee9391d0ecf14277ab9b27f7ffc2c3))))) (br 98 (br 128 (k 8 11 0x5d225565d1087b253f9894ed344c2e379dcf2d5c51e8d4ffba046e95ea99a52dc670e5b8ce1df4ff35dbd3b3eec6ae8c2c5852bc97c28a5d59acc2fa4fbdfc97e28e63d3ffdd3a7922d3c9c600adb994ef315134418f5ac2b46df7c662db3ac9cc6e29283163dd31bf4e87065d01a1df487614a6ff9ff33112eac5da707149893ac7f3acd330de57d94516f358af469eac677e3d025c573d16af0e761338d273dcd47179fb485fb89f3561876b5727c5467f10f2dc33f72feff99b) (k 10 16 0x12c55a8d3512f85f25ff05fa20d8ac8b8c1ef8cc6e22d1804c715db00ba93c5ed2f8df2be37f1f0e375ec098decdc7a4d71a20efa68915e2ebdf34c03676f00e172c4093edf0b6774ffb06e774f878b69deaf153edc012a8ded306230b8f91244efa17116ae3542f0e1f37cc9c23163fa0e983ed1be359a4d1b9b45b2b810077d9cdf4bfe257bef66f8784167eb6225c2d30a5eb7def073fcb8aa7a1e082db127b4f7fed8540622365f81d1a31ad939b122447093d5e29310418820cfe3e3f92ff8f437ff1a68b8d4418ab0b176a8ffe7188a3436577a032ac5a23e0ef0e43d1b506af45229cc45fff154f629e7bf8f93c22dbcee23709831871acb5bf9ad444cf62dbbe85f63512fc37c24c2beb2178c0f2676bde8c39be5a947ab37cbfac2bb7cbe3b5eeafab0fd11bf98949c7fdf2f8fe3f8c6351f6596338eb5700e993e2adfe5b713f8c1dd9d272939a4c21f3b7949f95807669a6aae510f27c1bc122d9e3f70e6f83c4a226fbde0e7f9737fed894468c4a22354ac8b11e55727e43bb8a7c66d64f8d2571ffdf9c67131b3a27b1e68719c68b5db8ea4134e3083da76d597442cc52933b0b7a17f142076fea1bcec340e6e00bab98c686d47086f2b8d38c449c528534938cc64c397dd268e166f66c550f04598bd9b097b53651d59042a5ed8ff835041df6a6c6669c6793de5107c911bc3b69f16a8f9ab20ff81f34c9e1fab1ce2ad8c5149560f68309ed894451aa51bd6c7b451aa4c3624c4babff0a3291aa2f66c28c9905f7c809cd5746a8bd3779149845f6a8f8e70f8a2362a1536273e3df07847a0a9e836ac51effeac0930bc62657c8671af4260795aa5531cf9d8f801cf6accf0f7b1eaa854761e3e261363df06fe3a49576251eaafdb2170367a79e4795dc1ed8afed413819e4ce7d3c16d88360316034f6993ed1e59e1f52bc9e93ff0763caee0f6c7b4663ce35982fa3625ddfc1b1d89ed385dfe4c7c0d510253c66faf66e1c22c7c9e13dff23d917bfe48b5452f46c8a03ded6cbfdff219fcca5e9145246ad101e490d8ff955071bc795581c6f1cf7618a7c2e2d8fa1a56c084f9a79a24fede18ee79fcd2e9d3ed1adfca512b13bb7a7)) (k 10 17 0x224da44ad9921d99a85e33df2ed52f955bf842f28d7e27989425f2aafe1cece62db4d758f0f6938f4771c23bb760afbbf49fe7be2566433ee216ae459ddd1be77a66f8a4c9454cd33b61874a143c7a79d9d39706c74f67756ab351e9ab3ba12610eef8f1fce5426a3f9d9c44595525f8e3abd0aa25ccc8a63955ee92d5c27312b319816938cdd795e9fa66710dfab9388532053ae33b12b2f92bc2458dd2b5313ceeac3cd853aa2cf56b138ff8c4d97b7c26d29d8d61e3843c65cea53ab9b3c79b4efe11fc7f1fe1d0e6ca4e1db0c72b991d7df7c28a4ea2a756ad0e9977f1ef2e912a25df1b0044e09f312a92c3eb27e412e2b45ce5184e28d533896f8a930e74cf518d0adad1130a1e8d2aac8edeb0aa8c9389715c4235d5e77081e09d2e6fd1954a9307bdad7843529815c2ed80dd2798cd8a414dfc202f68f4666c99366f8a93174ed8d5f85d591c323b7746b63fe768abf6ccf5acd88b1c45fed87b458f0a6a65e886f364e1fe55487a6a3472c70cb9e8cac32f2042872fc4a479f1d7451d573ad4fd2b442ae61b821054c538b57d93862eeef0cb7dce0aef8a2554664282714676a214545b73df02b46a89e77124c18e705112764c1aa2fc80c14c8653c32e4d319a2c6e6ff976f35a8c49df681b7ae61e65664f446ff9027312f91b3cb989759df970f5cc6e8c251b02c6ff33d1aa6795d37cd8f68baab064d5db73872e0dca4c325d53614a2ec84df53610bfe30a78e6cee9cde9460485393235b9048354c6b7364e2213c7c2eed81b16369f566e1c38fe8aef93fec39f598f35b9a780a6b144fd55364e4513d10c709467b41ac34f4528810a989e37fcba9a213b5364f45088ce2d4c9971b0a643c5945bfc8a53e6408f4f7b7fc9446c7ab2c78ccc6a7dc39fb452a68bac43fe83553bf14daf33bb7a7))) (br 122 (br 96 (br 141 (k 9 15 0x17479faffe02eb2c602eb2c714d7ffd5854ff859e7857cf8c7c79c4b82e4602e342a0618b3e727d55988ac0adfb3e5dcba73e7c33dc1f6aff4bc3945d5bffa887e79442f76c39f0fdd5d13cf8756d638b50a2b7fbbe1d9f0bb368b0cdfff4a08ed40df92d95219e4b63e3a440df912c37e44655be34c3ede798a3f3c96c88e8314639e1c52e80f9880e73c39b1e43b742a1e3e113c9f8306c9ffdffaa4cc65a9b16ade79abfdff098fe81d0dcee0bbd3cf7e8771805eebfc98f9fa0ede8ac4c18ba5df70382109895f3cdf15fd0a8448c761df8e56a27d8c3ce40eb0b90eed4b21d29518bc3e2eac17dab5c2f6c4aaea3b61d5ff9b280ef68466cd585cbfcc67391fcf0e76880cf9adac305ed89e45e1d588f7f918f265fcf162fd0e8bcec1d1787837f1efe5641a9dce74f1d8e4e57aa1fa6d29e3cee0e09cb2279883fe70555c46030cea0ad0dcb80482ceabb4c85871086fdfb189895f2e278fc0eed3b8555c75f3d85ce0b84b8a910acfaa9d49f2b8f93dd054563fb5c56161186013a82e2b8d64df15077f3c6bd68b91671944f72d9058ccef3e4facd51a60cbaecd94638470c8da8c61580482dcb80bf9e34de9d83b7) (br 138 (k 9 15 0x57b2fc5e4f28e06c98267f8840be1ba0f53f0b91c9c7627bcda82f7f0f072c9eb901fe4143b261afc9fcfc37472bdd761b4d9571109f9ba2ef9d30a3e4e05ee9c8367f475f87bd8bab2c898e21e262b1478acc70f41705581757012777081e0ed122c3ac24c0dd2a170f0971becb8741ec9f84c5f97875e8971529b314be1e49afcd4b22f0fe7e15a3f13b04f8bcf9e1cc3746524c3de51f8aebe107f2f1b2e7e8e15f13b1fc4fcf6c423a7cec6b643dcd7cb9c523d0d73b463dd7c3ab114a4bc15915fc8b8fc4264f8acd594eee42d57847a09cbcf72a5364bffe3cc513c9769c2e13dcf88bc3579fe42f0e83bc846be6d41c6bb1f9e590d9d2c9327bcda8e3e78ec5f05c262c6847e8e1dfcf27ba1db4c6e1dbd736e13142f7562dcbc7a3a6ef377935bf11584efc0cbfafc3fc83) (br 123 (k 8 16 0xe4e7eda971e9f72393fe3377832a807bb3e06449c9767c0e8873fa261bbfe34f09380f176ee13c7d6e3f455a81c397b708e18971173ffd1fba03be3dcb8a34b8f83265d554f9c81bd62f1ee5d877783a235e164b8df1f929c38f1b7ce8590cc686395af6f9c8bd398f4e7cf38de5cf9b1196ee8de5b5dd3eb98c961fe38b80e73766e378fc3f065ed46f0da76e6ee96e69c3070dc66e51db793e37d307efcc6f45228386433a6198ae42ef0a29c9dbddb0f31e6d141ee8552c6403dd1922d2e99e5842abf2f6f06f479a21a55e20d17699087e18508716632f1ae2077e3f4ab862dc59ae3745f106c3507f24c4b35c6f8f982ac6463b517b1253f12ec72bf735c6c514427b96c63cccac4aaa7e5d96c0fee1ff) (br 135 (k 9 17 0x1bfe2d7880d92d41584d715b7a211379ef14d74b4a450be5bb9707cd839fe228a462c953cdb8b6157e0618fd550eb9c27f67452a30f1389b2ca0fc7e17088662f14285f4325c13cb93977524779676a4c3296052607a18ca5899594c6ccb84c565332e127322ffd659e7f8888e3f1f4b135b1ee4a4564c8562f88de2a4428e3f22c08b7351907f213be6f9835c6c8c9c460703c0c30764e85fe203fa13ab8f39b3e1cb3f68c99462b45b4e984de787427ccb7130cb8263e798a133fba79efd72098f806187887844c1802e64ac8c31cb83e881f648903c4e0a0eda93e65c5a83e887e0f5a9317e263e0743d6a5f5bd91cd2b01d944ac062a170f1cef3c03fae5761b69a70980f85c27c9c279881e5f9b1c81d52d7b55913dd9d1ce2ae4f36b4409ee998da93b71ae5d39fda21e74dfc76b95adfe31fbd9d0287931f1854e1ab09cc7f4dc9e576900cd82f4eb197d84231fba178740a3e5d3c83cd87c300e64579b16cbce617839187926c3e7bb104e2fe7742317e9861e261f3365a91865c4bfdfffce3909ff83c078e3db49bc2fb99779c4e0fdcf1d16fc46fc66bcb0a435b87dfe193795c7607ba7931f67409717210f93f179ff07cd83ed74b4d8e950dea3714f3dcdf36325ef4b70306bd0fed881ff946524c4e80869ce5fbf5462734dfe5f0c3f47c15db9e78614aa0f7fb9c37cd97e337) (k 9 17 0x6f45064b138e81e259d81c377411963a5401ee83e280758a2830dd1672e7fff0a0be07841542d0c26211e2571e10d72a360e87f75fe07c49854f38abf954549d11f03bdabf16a4595865a8af935c749c13de152204b8c483a17d0ca2860d8cae13dc4689bf965129ca3e7891562de44482e07c44e29d7e51f3f9b508944f4a27a3bf08c69e5d227b162ea1b1c598f89ef92b6e3de798b0c7ab9cc8cb73f23742211e74e216f3e3f705659ef111d8a86f17a1599c56452c2e3fe19c371a21ff0d4b5c05c85fff1cc414ffe627e9af875603c1c255701ba162159b1e4e7242c2b3621f14010bedf2790b0ffc30a0530f9d21c1099849d87d259435dc4dc30a136ad6e511f09d73be796409ee4672728f9e72e0f0fb3a17d6e3a55e1e21ba510bf64077e81fba699ecdf9f0dc851b2f37401f336748f8be01c06e87c592b80dd058a02555568b01fccdc30f2fd55c443e36452e3160cf2726f09d2bf1ff3fe542ad12a51fd2885556dfc8216d3f3c97261b046679e55a6a725e88cf15970c397ff6b87c25e6d54be4b1ffa61f1b517e34a544b2a254294e8fd2b46a81bce92e11a2f407d2ffe162d7fc567303d1081e19d347897c7))))) (br 92 (k 10 17 0x1514a2d66b3f872d4e6dc723e16c7c0ff23f5c58c7eca88b2d7143f1c0a13c1c4931e5bdbfd0e8a2a7dc1d17a279dbcf803d779bc8fe306d11e739c1f2b861f83a45f99ddb9ac1feacc81f3784ba0f0227f74521ef76a6b5d1487bd89c449d868e5e8b9c984c9b228fbb63b04c89f9e79ed8f07f779da8b2265f4397f0c3c79e45fdb2e42d66e187f0fae3d504eebd81405885c777412de3e2176ef5f93ff01f3b26a60afb2fc29ac3a1383696540f0a4c079790c5f2a0b1c2a0a1ddb82b87d81597829fe0f2b1fda628541b2dc39ae9b0abf42cf89b63c3635ffc3eb62ea6ca81e5e17d0c2c58f73c6bd10eedc0f0a256a66ef5b8e8344e51870527c3a1382a1dcb9308aed8eee90e1ed71f9bd01132ab376a26c961c48230d16f254012521ad82fd276ef1d10d4d3755ce4d81f2d23f43cbe7e1a4f81139988361874cfa080a3d270d2fda88baa0ebc913756c5dd744b78535893d1644a930be17d73c748e0fc893ee84c3e86b64b1209dd4707722bf63963d1b2b843f2e8552cd9c43f221fc5823fa29f39faa1749a787e443bd7136e3d0f5cc8863854098e1b2b3c818603f18dd1f008a6ba3618e70feea3ff93023e5df6c3a1be7c45afcc3b79f7e4e35c75cc97ef0b1cc7cbb37e7c6149b73008ed3de4015bac44f9b035db013b8ffb3a1d8ff109e4c6152639e8e210e7a25127c9d4c51f26bf3b504ee89682a24d7e94a3e40abf8ffe2a80974be4c5dce7bf3a5557f1f5954bf12c2c9e8beb512563b7a6bf30f87663cadc744ae89eb1e511b26cc6a214a2d71c4f03b2b2eddb1dbd0377fe4985163f3ca27f58e5f791e5744cdcf17e612a85bd0f6ff58f7e24f9507d11e70e3f698a03e8b19f6c0e933f75c5cf77b1c53a9ffda24f887fd4ee372e22fac9f02ebd163b9eb62d9bc8beb09add3c3b2389ff86f26b74fba632dcc64d3eac498c635b1921c5f2fedd285f43ade2fac875127d54949b1a7829931f1ef46dc1df5ae97ea70fe48b0eda566d6eee5f722cc7eedef46eece1b4a2056cd74fa2ccffb33197e5e631297976766337a2f7624a28e394772c4e525c374fc2f9761c27708376c4b7106c677ee2fdfa13cb0f554763719b97e00597ff43c45deea602ca25e340165fc73e7eb18ec321384c18b79ffd3c90e778ced227cbbfeb1dcf04ebf3f67ca38d9ebf3df) (br 98 (k 9 14 0x5d27d6a9e3c3bd6a239f623b5527be0dc7c269faa2ecb4f90f8dfe27ee93661755e89aefd4b51027180c9f317f77ff7c2efa9fe4de8ffd73fc15d77b2c868726cca2273c3bf99e84d7fffbe9428d6ff873987809ed2610e6a4384878e666de5ba519849310eb74a4384f57a6f87e5b8ae7cea75336f7a773607e3e4d6e0d49915fe35eb54d7615b987d8079bea0d82b15cb94455fc9bea4de96ad6282c7d365d350a17fae1ffb8f9147f2cf74fcde106a1f3d8d5318b0d45de50fc18feb9ac87e704fee7c9b3073d14b86219de740fd7063cbeba7c8bc535e5637115ffbbce425f2e9f3ff1e35f565f8fa1b691370c5f9f8309c234fb44fb5d9987aff8ab04cd9da35f5cac6e7e5f8fcf4d74fad9af2b8a4c064da2b9cd97369bf750d38ae5dd49dbeff9) (k 10 15 0x13e224600eb0ddd662ef57a3f8226abacc73cf8e7191566bd6a9424fad894d73ecce225d61bebbe13e39fa93aa17e4b73d6c3f00b5bdefe28944faefe10aa76e7be18e5a8b9cf3e7663c89ce4f38ce2cc370a89de895a75644e9bd5ea12b73bdbc83757bbd46ae7c1ff927f57d6a9cce775e46ef0d159e4f74a7fd77f08a452270ab331239fa80da32937358dc8bdd14fb9faa3c932e15896844a2852ecbc2e13e64d423e472bb60208f957baab13d0b801ba6a11f2abdde262fd7142e27ff6560abbbc549fb313e4a637ed5891e67d542a3f4acc09c7e9557aef8441daac3427157f28437e250e1eaf49cd964b30b0e7363466e0962cfd42792eb69d317f8cdc13e4e7e8ac6f567c3b0cdf8b67f26614d89b4b575da179eaf426142af2de8af0e2b92853e645b1f4208f7b6ec7c8e3d46bb1ee64cfeeb338afc4c61bbd43d3b7d47b98f5590e7e3d438d3b3b12fff5ee0dbbbf3bb4271753add9b00c8597fa8ea0ee6fd26434390b2fdfa5377afc86ddebf3a8cdd68cda41092b45b77b5f99707187afb973c9f67fbe77c28485cef5b2955be7a6fdfdd21d7e131a7620cf974283b3d9f05552a82c2f49c7138cf829d844ce4329bb546866f555ccd80b7432673c783eb605b30be7f06d45c2d0e5d0da8b85a1fb10a12fc46750b084ed05ec7a4ec02c26b30e512921ca78eb2d4533627ec5202eed53f114fe148a19b9e7bdf6dfcbcf7bc792b450165f00bc3d4ea16cd45133ade1322fd5cf1eed8c7805d059e3fb13fbbbe43a190fc797e438b350f7ae7d6916f7d9cdf755d8b2fb327cb29ff64ac260585f8a1386f478f76cae3fba4501603cacdb54e271d73da92fc7e5e38ebd90fe14bbafe163fb5ca499beea2f0bd4b6279d88471d65a4e165712eeb2eef18f2ef6218f45fb865cfd7e5f05ee4fda1d89ff152209302e1ced28350f8dfc23f8fd32e1abacbdf85f954382b31852ef88be52421f07aa7e769db843ee7cc7)))) (br 123 (k 9 16 0x276ba3f4ec1fc5bb4e9b155fc9f669433eee2aeb83116dee9789fb3f1708c5f97d2846253faa229fdd29cef18fe5b22d55da3da0bece2ff5a9d6c0fd2eb1bd514e1e1f8987f7f14079fad98d8494c27fd6eff87611a52d944b9e03660d9da40afce269cfd74fc5c21a54d9a88baecec8bdd3f72432d80db6538dea83696f5c2df9772c94f846a3ef77083ff1e0928d39457b68b8cc5b72af6c6d998efde48bb2da108cfdf5c4379d98f397e9d2e7d1206b6c36dd1767e76aa6f8f99fe72b4d76fa69dd185f7dcfd1fe5b385f9ab0a9eec4ac0eb125787de28bbed200f2fe33701a6f8c1a5f30a81a5f03920ac4f5d9834f706db07627ac2fadc3c7383c4c1bf9cdd28597f2fa9fbd05602e5f3f98405e8df842d6ffd749815afca2fe3e5fdb845bf22b9f19fcbfac3f916fc7c7107253fa297d6fd4e62d9b1ff29ce66e5fc51f229158422ae5645ff2fadc3c252241fb44b368a4d96200b3c50b717842c211ee44b3cd9ae2cac2da54519ba819d5dc03fbaac8b744ffe19fe079ce3e28c575c98091fcfc1734cf7a899aee65c3f64e7bf3ae7867409c5fe60222a74a8ed45739ae8fa411bde427bcaf9d0e5c9de4ea329c6ee7d7a0b02bbbdce82e1e8571819d5dcf7558b7cdce1b9ef507faee749c2e0fc8a2262587c2fb419cfcecf2e95a7ea80489e60327e7589ff2e3f999d29716568b7a39628099a7cea00ad806ef5c973fe5c4ff58bba0492d3a4533908e6cf08ce2e67f757) (k 10 17 0x5d318303c0c1be35fb5f99da47f9fe35af8a582bbbdae0dcb896ce03dac7c0f1bf9fad707915ff0c7e914cfaf0b83524b3c9eeae5422f22eeebdd5f880c8587e5da5e279c1dd0d7e3175822e7466ba937aa63338ffbb4d8b12ecfc73f90affe0fc31789c44d97d0d49b83f31fae792299cfc7c1843a4e43b8f4e89d1b615588acff01c7fc8af8445a175dbb617e161145f13fe747fc304e03a747efc1d92b459fb0597ec26b3f5715d796f7a86bf9e5ba90b438dc7c448d75c2ef6b7a2cb08b77a8f80bcdc30dd242dc13903f0eb80f921bb945c9207ebe11584c7ddae5da6e48df1f309b29e5a50f757907f76960561eebaf77fc712631671263ee6329370a8680c5630dcf7ea5c306e3d73a8d443d5b5eed2c6f751bc3e6e4bd10e7e534517f24bbc47d0d574fd9f760fd7f8c37a25ee7645d16f7ba5ff9e23e293dfba895a50f1efc55e6c448e7fb25c898a4b39138e5eb117e282377f14b414c402964c5c6245201c611d1a098d4634dca318799ec300c3c91e78fa18b643ab90c571f075dc425d357d4350ffc0acfd4e4de6286870f0561cba7eecba1cb3a1eab9b629bb0b9058f3f07ae4d98261e17c3f2bbd1deb14e533b01c954ef4536dc303b8ba2ee8d61de1331098cceffac3cae763a9982e73dd3f2281e8bed9d01fda07c5bf0cfb5c914071de45ba573ff20fe29988b8ee1f4edb358d2550f35ab8b78b743b4ec3c072c6ed380ef3b790f0ed5c8a6774fc8a7245badb59d1f07be7a81de7e22eed39d90e53c36d876f93f5467e09d474e3e0df65d854f0c830e4c36e1974766df3a044aedb8706587e0ed771de0ecfcd7e55c39c4cfc7be472bd1dd3dd09ba86e51a786dbd785caa55a734db6251b2dfd394e516faa7a1cf967da04e8d506b334d45ec529c0d7a6714d60d8bb89f8517b14d67fae6b1d87ef6597c36f9d410176b5f8cc6b3c05c9d07b5a0b9d960be2a1faf0e10e04cefe07225ccd334913174e2da2e5d53f32b9ad74e7cb306673a38bac73670e3716ca645c3795b7d3d52292f5c1be2cbbf7a0f6287b6c7cd46b5703dad28372ee69365390ff59a9152d5c37395c52d287f4e1bc1caf143de8bf5272ee135705c4a33abeb04d8fc8f3e3d67a1e7610ebf86e43d4a8a1edb9b9f)))))))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000080000000000000000000000000000, 0x7ff50000000000000000000000000) :=
 (br 101 (br 116 (br 90 (br 139 (k 9 15 0x453dea01519eea73dcd58bf762f15a29f5def2742afe53f10f7c533461b70e5ef83ffdd48a7597c388ad6badd7566b4dbfc3dffc430c093de5df7e22d4aad996386b8abdea5a8ae54f7e2757b1c4307cb1ae183e38d7f7e3bfd2137d934ab8ad065f67517f10ca56396e1b3ad7a3bd238555c1963ad834b4a3d7be6b195e850f7a9ac1f1c86d60fdfe94a3d0a6f53546178af15a01fe4f7f11de35e6a9c1a862fc505c9ae296b61cfa82e32ad473b887bfef8d79a3deb2dedfe257bffbc60ee4bec0151b3c540fe2b4e296f47a2d1acbe873636ffc3b8f853c44bfb1532fb832f13afb1fcad916cb52a7b247fd78f7e0b798d0f83c2f8a8de2be5cd314cdef2f4e7a9d3a9b4e97e94b3cd01e9d33c73f4da40fa7148abd1fa0b934683c7fcdb5f6877f023d585e238bcc7b53cad14c8a8645ab695cfad22315534645cb6190bcda5be9c6f7a0575d674c3f19f) (br 135 (k 9 17 0x1354229f3399ff35fc9bd4298b95c079614b381e389b7f06a99a2ec5caf14ea4b273e2e4b14c753a747f7529671b60ea6dfdd66bd2dc3f29d39175ba5177fc3e1fb4cb553b79a53b4de78bcc560cefeb4a70dd7b6084295a490f4503e9c6ebb87f5a5387f3015f60bbf857a8058532b36ea1f36bc07db8bb85e9b52ce69bda8dc628fdb57128d685eb71a17d6e1f1c2d788f968b753148a99d6a7e1f4f642dc5e27abd64f5bd771ff6bfa21d683d4b384f465dbc2ffd733fc3e673de87f2f82f978a9abb51f1d4175adbdb417f4d5e579f837fc732f1ff38b5b7f7347f39d1834b51bfdda6ba3fe72dcffee287716c38b9fcc0f7f578f802e4e7db5ec7c4f73875303e73876f1fedf4c05c4af9da87f1f5babc3cfc1a051f2e86f9cf3ee2d385d873ed96b73f5c7f4c4b54e78db57aeede2d5fd5ffa05fdf17c5dee1bcaf5657cc57a1c77873ad07bfa93701e141b0eea5781e1405c361cd3eb1603cbe8739da3df13117d0e565e323b88272597cc773e2887c67f87c5f439da49a4af1dcfe621c9cf8b8084bbb385b5dcdf55e78cc64d89e6d79ae4da328e29475e87ea0ac73810da88f36470d8bab0567380a1e73821af3fcaa7e9b13664b66bbcf56297c39e58e7372d78c3a9d616bad48a317bf94e622904e1d179f8db298a5f04eea538ff016e700b13d529f7d243ebc29d633b8f525a9c3e1c4d533a82e75b51487db93) (br 121 (k 7 12 0xa90fc459e3540f5d22c7ba75ae940f5d079614e1ca36bcdade6bd16c04275aef6596a1aea5a8acff87c6da36ce36d25bd2635d2409ae9c7595a2c0f12f71e3ce3453ea0f4efb9bbc9961339c313a938f8ef9cce21bfe35fa85469d56bc6c81e291ef1ff863aeb9554eb16e7bdaffee5c2aa49c7) (br 149 (k 8 14 0x28a758ff6b7a2fc4d7773a67d51172c538fb5c922cb65fc4b717a595b69fef253bd0fecf1b60f5a803bbdff88a8f8579bd571d63fb9d1bdcf88a97ad0b6a2bfa6d509d182f5e5bd26a595219245ed88fc5b4097628fa8f8f509ab67f07d37abd2695573d6c9bd443377fb68975e4d34e9d14771f0ca921d17f16e2b6b650e9dc94ddb612b783af2aaf82c1387498c5d7895b626314879a002f0b92eb0f77856452ff12bc3290baa00a63261898c39c41940a2a625f7f5bec1fc13d7b79b804e6f5ede1ee27376bf3d613d14d79ae2de7bb5f9f50374f34fcb795a576f7e65e09d74058af0b0b72b03c839e3ac34382e195b29f44e756ca7d5bf74e8f31413f319f5e1941efe6f2cfd15fecafa7713fb78ac9df) (br 72 (k 9 14 0x759b3aadc3c52ea8ab445d6a996e550ddefbf0f99d41ed5a1c6993c3edc8e753aa216c4d34f328285fcdb37f605ea0b9d5988dfeb0e7529db8ac3acd87825fdc7753286ea70de8ae7a8a2bb99d4fe1c2db8c77535f995c7502da69e651ae3d5b4572e07a90cbd6dc99d4ea0bfaeae6c5a8a179a7d54e18133cf1da4cefeb7d85fd41fdb14313a0b1f85e56399475ba133291c3edec8650a70eda3894e1a1c561950e7e2cfb18f7b570fea8f2f365321cfd05329fbd5206e55ddf76f7909be6febbde2e1966f30655896e7703bc5c77b7d4c6b83edd0e7eb639ef9be9891cb45606ef91732836dcfe2eb2580f19cca6e964bd66dfb26853158ab6d57a896b775329543c96a33ce7e15ebdf147ac7bde7aabf88bc5a307fa0ba4e014c4dfdadaf) (k 10 16 0x372bdb622b6fa9aeda1678c53d8110b57fb375a2bf7716e975e2175fae2e3ab5cb7a7b85e6fcf7c024aee67ff9531c3fd5fbbacc914e02b56d0dd263a92da8f2c1fe4ad0bbfe3f531d6d9e00a9d692eda21a17fe49b31ca8b57fb5db492a7216a75d6b8ab4859af562f8fcd7360aa8ec9940ac5f0f0d04efb8de170c53affe3f1216e223c905f8fc7f48e544d8fe382dffc7075391c0588bc73f67521f8ae432b760dd39e135ddde2bc3fd53a0e2bc9bab3cb7a6b8afd673e293fa751fe5f5ba1c3cff04e1e9343a771084efb8de161ff773d930e58f25dd7eee4b8b95e8c8b95cf4aef85148dfb6978e752568bfd92b1bc7fef389c5b49318b9a167db7842c6fbaf16bd8f2231ffbddc13f62f6f166855e65fc2fe613749c3ab56d526e0eefe1f5be5beebc45aefd9aeda39ddef9fd38d6dee60f9ccbc38f0af5964b3170dd5fdad00e6a572cdd28f5967df58a592db0c5a0f0dffc19498c5fc1f95192cb5b7ad82af46f1fd928f5f51ae6c1586526d67e11767d7491bffa9035c4a4dc5d9febf31f42b16b986fff0c1bab9afcc399bbf94ff930e3c57158b67e7b09dd2b646ba48ac75a3293fd7163d50a638a6da4b292cc923adb3cb69ff1ca936ff22ad359473632821b6fdcb7213cc5c8743ff1f888e6500e43a18ffe4b2ec0f1e6de95e59ea065858d31b8587fe754dbfc37fb16f8996c9ef5c7148a39252648e544786178adaf8ad07c4787fed76d037fbbb06fed6d07961b4d337dd9d5422185ff0f83c75388ea48f2c13a4908450b7ebfb677a770a865c455682fff0bc3f65ceda4ac6e1794b98ac07f906ffc30db9b21ff9fe3a9933cda1080bb31c524792471b2b79b9087d93613435321086e05cb7a6906f37f66b22ee65eb4ff4ddb49bd402c6535c5142f407f2d736286e7b98e30b7f056a7fe3d5bf)))))) (br 96 (br 151 (k 8 13 0x5154dc4dbd976d08a0c2b097eaf05a3be4d0041abe88ff6ef0b0caa4876f3fc09b93427256304e0e595e3d1396a329e7ec7198c2b44198ea8ffb057a57e5f8e6f39887869be44df96a2b54375b42c3ff0b52b7e5943aa3e431eb88521df8a44ea9944332944e70c86e5cb11f5e4087df20ffe2ade5862838e26ad4a8be139f175a95e71ff9a2b04734349b182bc4e747467c456ef648a43a22d4a716bc8aba4d5c0394d766de859bb3627d4c0e2a7803cdcd28a38b63529838bab672fbabc526a281f212cd94c043294eef9f5) (br 135 (k 8 14 0x1c50ffe7e874187caf635a2d6bd4207cd8f72bf908dee57ed0de87fc08c886edf5e5acd848ff2a15a885b72f6ab9448ee808e2d6fb5421d04611e983091448c9096d5eeac6681e5d2d8701b172bed4741a699be8cd060de9595af0baded34aca9746e3224df447c1a0d25b065a2d8fd153a704dc5d3ca6b457e995e07e3962ab79b8e96a50cb1b9a69647370f05e26c66e37fc2617b4c461af9ff069e9ab1fcbf8d466c4df9af9a0e0d1eceebb356a17c0e34e2e467b57af01d9a5f16a5f47064c2917d687dd4e236c82bc4e5a30a3fde4fa634cd2715b191476ada415e5e65e9ca3f74403fb80fa61115fdda7e725fb0a469be38a03dab9b16d780f1d14c6ee2b61c8e4d7a2695af34c9d4726750769cf5ed0f441a5) (br 138 (k 8 14 0xe6a70e078378dc3dd21ad9b15c44ca2b975bda65d2bc12ba65222b9a645cd4c181bc6e1c0ee95e652e844cb767914a1d0d5e14fdf1cdae8ca0f2c2ca8eac51bb1f03ba59284120786658e3cfa242f8cc79880ac8f13280f5b5bcf3a62dab1220c01848e80fe586be68fa072ca68485be6218f96d7b5aae25d6d7b01adf2a6250326f180e682bca063e9e0463f716cca4846a0e0ca1fe374378311aadaac47f7f28a60e5128a2116824a72b28dc9ca60fefe45d94667cafdc7291099ba14cf70667d9108990a5c4848acfb14624e52247b374512be675687407f22d642c2c767dd5cb2c6070304ec60608a9c852e09d8c0e16f1a99341fb921614d63318394c0fda7c5) (br 141 (k 10 17 0x1ba283c17c786451f0e846454e79ff6a650cc45687fe7aaf9a0dc2f1591e1ff90de865b247a28420c175fbb807455a0ac3787fe192dd7c5c1bc1cdd4e9af44e1e3c1cf1e9e4bbb363c7b7a6dffe4960d194dc3fa616b78197656fdf07cb56c89578a0ff1492056915e74d1f1a66f5a075bc6915a6651371604dc32a246e3fc6507c5a632cef8c2f0af6ef13c5d42c71263009bda716194843ee988de8aff319ee99b8edba8bef39d7128e887e87d2e2ec62771067f54746243d638b31805087dd312e94d17de5945aab9be898b90ef41797d1d8857e37760b37e2e57ff1a6657b0c26209cde2e0ecd7bebcb53f4d8a8d0f7794273b71fee438aa6245f7d10376ff200fb96df437c655adf14897bc1a329be9e33b8316c2ad1619e2653fd44bc3a6ee6f1be2cae178ca64dd622783f741b1d16c773e917748b2da99969c37714b0fbacabade4b077f2e928bb7ad89232a82d31117e237f93dc93eca2d1585e0ccc505b63d48ae598b2d86596c9c11ab9644717bb912920d512f282c5176c49f653299bb223de3797562bb23342be16c6de168bc686cba65234e0f1f174f12b225bed0eede59262e2ae7bde3c90f276117eed68bbaf26c3176df8c7c5d91592f8a5d846bb06523bbc2c4ad770b5922962bb226445571ef58a9d764548875dd790ebb26139e858d1971b79b8988a9c524561cb8cf10aa630cff196c898a4938f54ba0308ba1a21484773689b87c4b6a63e81abc57e129cdaec501bb4235e2ae29e3e6d3d68fd4b4c439c689955370c8f7fb28a28626988f4a944f56593eef0a645352da625516abfcfd94a20ca2b287bbc1e7aacee64465128ecc53b4c5c4dc35d04619dc2213425787a9890dfae20cdc5d1de3b8362adc66505e8a03cdc30326ef417eca44ca308432f9e79fe3c1e0c55a2d86be68067699432d52251230881fe3d2129cd85b654628ea5) (k 10 17 0x75e9a05ff02a899400c7cb21648a30a02a1d24d20e887f8592378da6ac0a680fdde8707456d9e09a17840a76f06cf37c60984e136d21363e770a906eda4118fb3e498ce70dc981961b9ca71b936d206e350e530c3726c7ce97d5019edf8d463783a34e9a6105ddbdcf19483377a43a184c7b24a48737060d01031f147644d8f08535a4f794653ee0cab6bdb019c7dcf2d45c7917bff40ab5c6de10e64b7faa389a23fe161fe658626446f2ee1b6178c7b8de67b96c8599a25fc4ff03018f8275785f2601b2c7847fc2d8cbc9a4a3dfc546158c7bd2777a1c970744aad015958f83e6f241bc3154df183009c554df080711d57131ac952f26a164d1582fe207d362c9d2b8e5db414c743dc1f1c50ca362873ce9b7b99b830e9ff24e0972a0c5b7bff80e2a378d4fc617ec7766e63f7e65e1506e302b8c19784c6cfd1fa3719be101c0385ff177182763ff1a3fefc07c734e64a73c66504d82cf2ffddc7fc322f98b867fbf33fde85b7b838cb8c1cb087fd518d3fe1ba4863d438d4dc601c051619c9d6a863a53996fc33fde33fdc3a5cb817e22d6789afcb5e65e9c4df79343b4e17cfac374bf0cf133c57df779a66f7a19e349f0e0e8ef87728cd8013b830be87369e2841c0897e880f0e6e6944ed3d08856fca70746e9c4b2a255253c7c51b51b2a1a8da8ae5fd1ba3e11149c526c8ba5f2754393c84fb0c2ad02ad4e23722055a931be5b727a72d5777792f441c51554a594fc412258a4261f315c5dc5224c432db3dbe2b9508a4616a7e34415a292089dcfa5117d0ca9168f8d917ffa0ff134c1cd33bbd32817f1bb03b99e3140bc65e3760cbc62b62450a7316ac68f4a179e4e193a756aa17d0785da754db61850a87c070f388f5a655bf0fa4a296559548a524b6cf6f934f72b89a5e6415c5b058ae5cf2d4bcca2f9de242d448b8619b254793e9b46feee8bbb34cfaf20ef6fc7d1445a65628c9ed226185e6e6d02b7c552409e4876a16fcb27077f3171f6841c64e8bb0c5064ad6524a303aec45926df38a5c4e244b5130db0b92b3744352936d0e3cc8b5d99a321856a4deaffc7))))) (br 88 (br 93 (k 9 15 0xed2566f3ed39761497c1ce6bb1a2adcd76ae6e29c35eca618a75c701c67470f29c6e298e711b9ce3cef034ae6e1ed0b9c7e523bead0ddc42ef0f38fad3c7147d60db1cc6b44a8faf9844c7d6a4e52b81c1b875b86bebad2e71fadd0f3d7977cc5afe0ceb46a937256519b12163fda6beacf70c33c33a9f10c1c4f4367f1ea445cda2dbbe6791166e13431ffc30eae8cf65f14fc437520d2f491765f3efb86432d5c4bf8d5e610d2bb24af38e3f69f02ab490ddb216bc56c38e3e2d0398ee98d67df528dc49f28d697c5aea34329f732e49714fbf49f7698f53ca17c9ff24a2b8fae28fe0a61b1978af38e331a937c21ba2886fe8be3cfbed6837af1aea3c71461097fdf359ae6ba9e63db8d96b8b1cd73f8074bc43dc2d71fa99403bfdfdd450fb0bdc5ecb6a3a9ff8581978f50bc43dde3ccf2b68a63ff8ac9f7b43912ebc409cbe32a9d603c240f9f12827ad79ece0b3ab7e24988f20fdf1846984beb56d373985e7ed19fa5a4fcb7291a73292f9c4acf86eb72da5e3982e3d7f9f05e0b84e43bff54ee33c9e77ca7150afb6b5a2742289e31cff11ded483db61cd) (br 81 (k 9 17 0x39a84a426a5af26bf86ea7d9ac3e9b3e0372161ba9630dd8e114fcdea7e8c26ea2934623aeea421ff489a3a23f9fb73d1324138ea1445d2888234765d19da4e008538f29cce37d954b3c370f3c93a62d95295e4ad764ef37d948fb09425140a0491251a048c7c53d1c7ab85946eff453b844140a4a5d26245d43b2911a113dee7838f5312ae287651c79de77814954c2909cee0afa512ee510f2ca8dd0bd24a3898e0d912a55f97894639a2bad18345f53ac53655e23b393a2e7a9e245162369b9ea68e8cf91224bdf9865f8292513ca719fa20114e288fc425c28b81f71178dd53d909fc3154f5e55681f435d8e2ec725e2114fcd26d093ea338979ff2f98cc5e73ce1e12104c70b0ffc09358d435a449ec895dc8a7e6a91354c6af5ddeb6d16b99eabdac22e95eca2ab4374ac9892bd9454ca57802121ba9ad5d15eb5ae29dc455a4532ba88bad195d5084d211568cbda757f22bb4ff565359168a10f2df88a57ff91569dc73bee1e9965694e2179bf289c7357ff9fa2ed1a3155a14e6ea39cd158b6bc4e9168e880ffd3aa2d1eb9fdf) (k 10 15 0x57cd23ec37d3a6cf81d96194defc14c7dad3799ad4db431d14ff33f812224f525784417d56bb6f7f28d8f989e22a4dc634ff39ab46353142c63a0e3c7a790eb457b686c5ad5ede3a61c654f11099bd4114d071fc3f53fe0dbcc749b684b28b74a7cea47654f8e0394c7f290895dd32c0a1be229370f3aeb1d61d5ed67557839d54e697e0dd9ee257f9c37bff606f8f50238765509b2a841e399528d69408fb968e0e13f5e542de8a981e0fd6681e1f1ee1cd238078c48d7c7981e07ff89fac2a9f9aa46b4f01c740727d4e6f5b682f83808a28be27b49ce226a5979f0f389ae7cf638a44bd1046d48e1401861fea14fbada5789ee36ada238bea758a4de7d5c670a41c6f2bc52251662079febc0794d7709c4ff3e1a526abdd4f38bf14152fbfe30a777249b417dfd15be7fdad3fce657ff8780f0714e2f53ab1089f05c1dfe14e7d0c3e695e3aabd2a78953e31eafacd11d285f9f2fc8f0c5fd962eb013e1af1d54efc768dc0515354e18e70d5e1e3f9467b6ba314beb77fc8ea6d3a838e55247f6ce4f8a6af1425d69a5a8e3946eb4d653add9438fe6a45b850d863e20f2ce51c56642f78b3cb8528d9642f783c7394b11683b98bb76cb75703c1fcbcdeaf46b8e2cfb9d247885a4aae438af8c6f448d9fe606eb3596b8e6a90d5e36b9f22caf2d1cc6d7c7adb4519a5a3a459756ed09d6fac1b8d0da63a706a8a3a5d65fb1994a7255a3883c4e7e83daf3e2779f95c5b46cce9eee52bf3b8e6f30368834bb2f94cbfc3ae284f79c603d6fe49f44f404fc52a2832e39bcfaefdd))) (br 98 (br 93 (k 8 16 0x174185032d1949be12edb85375e4291b14c84b647d90e22e30a8d94a481e526e0c37055fe48f885a565d22a4730cb0ba32ea93708e4e10fe1bd27348525f3fe421fba5e110af22a48baee2c8452456f5bf6b42f0fa9c2f9a0d119bdb40bf9f14ac63e5733703c6ef6c272dbeb8fee53961671fd74c9df08cbb34fd7482ff952ce15ffae90371a96702c9595dbca114ead20e1a1e03dd08fd8a55c885b290ddcf747f39caff3f914fcc075e037f26a9260ac4d42155b28c37c7cc26c6a43cfca301d2ba70d435ed1564a6d1d2ae3fbbe712be66f2937035bca49257dc59f05d873fe227c46dd5f344a595b87ee84567dc50887ece3cf75ee28de8a37de890a2113ba7e941f5) (k 10 17 0x2489b454817cf6cd4a21e17ee8a55e7caf13404f6cd41e3cb83ba2bfcf3e7fabc3f163de280ab95144be5115e28a21e573b8306c0402affe1cb97cc6fe3fc407830774522b32e0d295e06fe0bc27064c67013dc46297fd839e32937061fc7c1648f1e5f3cbf832869bf6e10de234f445d03d0e06940b06fa23f67111bce5c5b7299d4dda72855e5bd301c6f2a1537d103cffc834a3128dee7d6907e95d396e0695bf9cf8fe3f2ac1fd69352911fca4b6cf4e5780d2d6c5affa615088d973c568894ffcfb26b881816580c6509595e1fb4067e0da98ca769e63de9b9a9cb49f016e66a2d03f35e4d36205328271506863c96e11ad7bf80580594f5a5b484e79017165395524c9a1fa5338033f29a5e62de847fa600d299cffcf57a3a8064c090f75e67e14dfcfd3acb02d9c1a91729849ba2f4cff1db1426243da0b8384ffe1ba8a7bf35651132fc52fcff5eb409c2b26bf2dc1f82e5afe09c85c9e2b27e3cbf16ed5f55fc87938f6b601e67f1689c52f89f2f855687b450eff083099eda64520b9f1fa2b3e2297f180d5f7e692fcee36503c504c1cff96d41be9adc8601ade996f13da1cfb52b1b8309db9f8b7fe1fe4616ef1305ff16dcc4de67e51138a5f3a9cc566ef39a297c17185342fab769cae716885b72e8914fa9306510341ee5dd49dbdddf14cce7f911d41f4c0a2f044ce577f3dcce5753fe113ee671107119ec092d5c7c3b47707b5077070fb7f25b9a654ed070a64c8c14c9b1bfe69ce5abdd34cdf15958119a1597a61ddffe40f5b90bbc78f94e9c1c7b27d4cd3cbfe5ab84b34272c8c4bdf18fcfb02b76d)) (br 92 (k 10 16 0x490a61c1f5cf292b7405b8b527f871c1f730375a9ba142d9516c23c5488efe5fa912adfb328149134fb3edabd6cb59f127d889f69f368357b535b6f0edad6241dbff8e5e21ff8242c58d5ff8128a53061fba14dd07dff03523fb7c9156ed3f994ed03836e8242bd1fe128a0380c453c110708993a2e9e0ef1ac563c1ac5279c799432832ff887fe4ff1ea42204852c9956d5f16026bc5ac9194162b7876ffdcc2cc84289c5ba656809670b59dfc2d4fe615eb424527d69e098bfac532425b82a9b78ee0e296e7fad8778b37c87d5bfb91d459c5ba7bcb780ae5dfe0d81fcc51db4b7481fc544eb8bbc9769eb6224d20dbe5c693de50d56a9a1947f8fdc76c093f5b0d4a60ef09caca4714c5e7e25329da48e1794cfc6572f17e77435899fe2e05ff7bf117f79265676bc791cbfee0cf79fa3147f9fe2e319d8a4fcda2b62535f91460d3eb6bcf74ff333be0fffe15be7f94c536f0a80a3efe26ffa98b1fca4efe41f8d97fcee03becb0ffc2a9733211e42fa394779f92103bc2c3224147c1c6fa24bb16572c5ff8488ffe890edffefa780e37811fa9ad84494ff9506e4d53ff1c1f07ca4ee0e1bc1adc119ab60d1cbff3549ac3e08ac66f33fbb6d024070d8ca9e0cace6be55d96e328c6e8af9087caf9a592d837cee81a1b892ef98b6bd3c8e0716a3a79acb2b6e774cade631496dc69e475d1f0e67727c7329cc8b4f9a7e2510d4c71ed68a63838653653e96c32a597f60cab4d2194d41893798655b8e9e37ba4e2c60c64235e674ad83f06b71954dd22790363f064c1503f901935d9f044f9064c1dd4609070c3289e2aee8241d9148fa0d0c51f92feb8e0cbe3c1968d7605196ed3213e8fa3eb62d5) (br 93 (k 9 16 0x3b7ce7103bad60da0c11915949a371f6748c912d749e224eb7b07be3b577ce51b8eb28fdcfc512493eca5682feb9f0e972eb616f9dac33ee2836245a275e0869db6c39e7af6a4182f492ca4fb5a03d562f139f7f671563ff90f5ec53767c98f1e9e8a5d1ffdd08ffe568315d1abc853ac2af65e149314e39f3fb6cd0fd421657116cae45c124f2ca165a3f3872e145d43db744f94d19cdfa53c758a48b99f71471b2017ae4aced8bcf823929ff690ed9f8ba57cc3cabc522cfc5b5dbcb74e53312399f93eae0c5cd3cf742fe6d224e2b61dc121a9d22966b483c02c5fbbc8a5b4eb27044edf217bec4a285ee2a6427916cd62e1fbccd1e5e87597a4e7905c13ee841cf64feb9ece9d75b24bd8f6fab63d7ba1b9e518bc33ee2476ada7b3e921950d2b2dfb7f3ed8fd6d2fb7ac67932da7a9d0350c287e65d70b7ac07aee67c2e4a9670ce1df14d7e6077e11799d167e2da76f11de0c77717a2cd41afb09dda1bb8e16c2ded21338ad4ff2976f693216bda794e22df628e3f2dcfa105bbbc2c9fe510bf61186d199af3189a55abaec4608fdeee51b9d71e58585ea37b2ee2abccbf822471b49371f1e470a0fa303f1f30c265118fa35681783a76da0d0e79595d3b3e484b10249e86ce116133c52ef990e863a937) (k 10 18 0x194dc9f67077a78e6af76c0bb2a9ae832eca095d8a28a490e922fe2512a139dc4d76cae4d2bca11ae83004cea5244e95116427ba2e2fc4289a6d2ec505e775d4391c2b3cff6915ca484690da028a9a54bb451a477e37e2bcdc55c505fc6ec889a37369762cf9a86ca05761dbd959d4abc064f82c75b7d13efe13cc42700a28048c138b74a847f6ce0db4213bb1648ba3273ba8628a3ed9cbc43024fb3886bb4c84a15d2fc50be413d35d2e5d6c1f95fb4ab1210bed2960513e98a133ec485e3f4da6e4f93e4fa24da473dd8f97ed139a1a9560a3a5cb938bcc5b01e0ebc6701d7912afa4e12013396c026b7b67898604dcbadcd0b4e7558865406b486d884f832da11dcbfda2ed32101805697c29a6baaf44938be445d683c7917d56431cff5e5b13997fb4e6fa578654389112f7ed2ae2b084039e62f69cdf508473869a7ba262912e684269bf099da1dd74be271415a2eb613af0bd2f983198849ce19cc69c9ce5cf263d74bf142837af2d86de65d8b3e677c729b9e66876de41d763b6cf1c9a4921858e0572eb605023ecdcca0ce33fa6e0d97bf5e2786a18b4224cbf8e651690e3857f2388f2456e81e43265a35b3aec342a79a145c38e1427bd96e38bf8e64caa5e88b5200e5f167b230bd164595c8d480aae2b8da43078e23cfb7d9e27c87722c86772f0528c9f9589b47da13934f6043ea2f8847dc787121dc5e4323268ee1dc29340b0c8f6519c0a0479f59989ce0b0e3c4a91bf3417c7369bf77ccc8239a76c70b1371ca7f3798124f0273e4642cacd53740f243e7279747ce2f62f86793ccef16b0cbd2c1c43c2220a056b0fcbbb1cb846a4237f4b225be2f5d83f7638235d1f23c84960781bce871cefe4438eface23a9117f27df622f8850a4abd91812f38e31c161ef812247b06433b9184657ba6fae8ba0c867723f201c4e1dc274fb1f6a174ac8b4488d7549a82fe53f9ab76d))))))) tree0) (br 116 (br 86 (br 132 (k 9 15 0x28ccf33f3527f9c7997825d4b5ff89b4b9159f60eed890c281dfdc37f2187d2f90f6662a9c021ef7664061f900ff69789711fb323df6e980d11a6b605658bc7c2f1f7dc333640272bb47196712ff71ee023c9deee187d17d99ff6d8444ba225d1ff12e29cb224b3dc972fe6643dd2ed70c1786d2fd7c8f2e7d6eef8527ebee5b06c1b16ec8c7a42ee3625fd9ec86b7291bbb0238cb0c443974607d252fdc5d92c3b3ecc83151897291be60a8dbd87b530392c397a61ae9f1f5b9ae4e9af73d466bb05b7e1cb2c83f2fd89ff385b53860502bb6a3d54b3bd19c0a85bda9e19ca14b3c2c8215fbff0546cea9a1f92f4d71d75dc7a5461777aa75d2a2ed30b85de181dfa87d8644e952fb26f948a6160d94bd165299eef3087afd226cfb67d9c50c39e0f282a9d4ebaa1bba2cc88b74d18bf9659d231e12f0dac632c614b97f30b70f3debcb67006885ef7fef24674a58abdc10f63e6b83edd77a161d7b5b11ffedce030a733db786368f) (k 10 17 0xb3864d52a5517e043ef405860c5de7b8425ce55dd1e17f47cae65f817b446c6700acef4083299e610f06187e0781d7554833f280dc79a3cd6e7546b230cf868708f87462506e344c97852732f3217a3c02d300f11bc23a6b63a4af1bed479d2164adf88cb292ca897996d84ba6b9e318c0a91759da609d60bc6197bb3c08d3af3f1596004c7cb67a8c2a063cc2b76071f48029abbc4ea8948052e015df3bc1594d204f49fdce5e900a93ba677b058527f7027bf31671f4b3c25fb91fcad32a36f42f02f906f9ac924a4348d964be162cb1830ff88bbd8d67ce7185dd2ce985e52af09e9d19437cc06e3661ce9290fe49d2348dbd02934fc651481d757a897a67b84bfb8f86c09a638d7b7ad81b4102288db7a3c1196032ca8f5822f2bc2308c0c32ef0460e88f990096c03e411b5814780401e2067faf35b8819fcee3fb9c4b88e8ccad01b4f13cbfa7f23e2f358a5ac52565e2e296b8594365682b0038e087fbb1b4f12b8d9eb542a1b12aeea9652cc8974c22d2e12f17bdb1b01ff25b762dd38b8754bd780f7530dfa5c7c8b29b08d96fb8116401f2ea7fd4baf258f80251b63da7f5a2ec094ac8bb0209d4a78279636cef7d9d22f1a667c6798b8ced37b2c39a3cf7a969d5dab7ba0f65b3f902fe3ccc6de2bfa83e59691add718ba47f32f3a9a6f46f69dd79969d3f14bd8c6ce79e673332cca16ef5eff6735234d4d1667062f68f19cc97ee222e6b167fa9b6c7367f32c090e06f64b90eff859cd5433efc4ef53aa5c0297eca5e9daf713d2fd8a52def98614dbb09ccbd778f22f7525c1799d585bc2f11f879718d8448f1fa2fe519f2d9c2fe7799f2f4c7967022ea778d93be5b78259df74e57bbd1e5dbc9dfca8fe61cf949ec25e52f601df83e599a272808c98d45bc3965bd2ea7e995df28cfde2e6416373524129d9fd8e736e59e52426d5e537e32a9e974bc9b8f99d25d79df96135c71d5328676f12aef2bd8bdd2965a4fcaa1ed5e52be09a72c210862fd45d06ae32a17b18a79d10bc192f69ad239f)) (br 88 (br 123 (k 9 15 0x571cbf177c7ba6d8144b3be62f39753c71610cb3dd1a1e3999e58521434229704e0a232e3c316d479b62da36d6d05c1c6dadaa6ff863d23c0a43b7f21e3a08aac736c8e36ffc1c4fc7530b7c3e73310170aedca2c7ab1a0bd2fcf0f74ed434387cd0356e638714518a631e8f5e61757a18e98d46282e0e3d25d789618d5e36219a73662637387154c25d77abc1b388dc6274367bd2e97884159ee6739b08434bdea2d88d00f2e1c17ba39a9adc014b0ced43cd2398f8a5dd0fea3fafc27bf92f0c457feac5df98abc477f25c361f8f3d803fe35636bbd454e11faa4c2a2364ffb0f3de7bc0ba657728d81b2ba917f33d9ecc95f759d4d683f59f5fa4f72afbfd8d89ceaba4fd7325efcbcfd2af29379947d38c19090cefa5fa990eb70fba13c3ca7e65eb) (br 132 (k 9 16 0x2aa89e8aaedeb007230dacd60aa1fad4e62557911e72e4167b865cbf8f065487c304e11b9f69c54423ee18fad0912104f9c79c82e6868f39fe68a42f5da6423dc235b10ee85c038275685c972b06d2fb68caa2ee9bab2689c1b7355edd71cec20243c2743e1607aef5aa73127d444be57492e7d57b496f6551b138f8090ee90b0854a5836f6bb8b632e667117289c4b17990ee05cefc1b0c978f658514967d832cefae7561ff9cd213e8fbd455791f2af5071b647da809d56190c82dcb9e598e1218a86ca3ec7d69e48f3d9e412a6a85a12056a7ce62106aa94b1efabee1eb8a23d6d6b10decd164f7b5e453aca335a9cc43c9edf9dc7bca73794a097a25e1952161ad08f36c68290a375628fb407afd6a9cc495b94782c690ee09e5bf05e96648f0b0ffc72c2cf3d2d303697ca0c97a5bda54cec3047cb0df2865ece6d654fcb0da504e06decce27ddfa7b4056f2e5252d27b877e13a7e5623d6a254fad8a3ea679cf78a64202ebfc23473ed0b2fa671ef3ed3948f3dd94e667f3d473ed795a4d28ca57e37fc3222d5529606ffa2f4ebd5965ace90da58b5afdd18367fb5d573d70341ffe490d5de75158ae677b082ab1967abad4e6206d7785622e42097c1672bb65907299cd6333a157ccce069165d6dbf7ded0bf4f866a9692586def93c2d4427959ccded88d9518a3e3b4b20b88f3d5515921f3d4b22afc8fdbdd) (k 9 16 0x39c1179043c1a925adba08bc74510249f38e65fc47c55e74f45ded58131a2a9c2f47f9c74a3e8c03c758e69215838c6baaa4e22a4a7122c621cfc56a97cd35855e74675d180788343a3dc09efe245698ccb1f6d83a0ccb1f2eeb7bec2f0075723cb63a29b5c50239993a51f4601192e8cf3e21288978b78e69ee73079841ca6d69e34e58e86983cb3951f74e900cb2e9eea63735e9140142e9e1e6999881f5f340257198a0e00f2f4c7f251f13e2a9833ee4fbadb0fa0171b7cef685ed479673e83834afae28f21f0bc3e3d9a0b839343c9a0f7b23c6cb15355f5a79048f399cc9f8457679a7bdcf8ddabd420ab8bfa3a649aa547bd73d5cce75678f48a6733cc33974ae9d0dd615f5ba8560c3aaa441710208e1abd44a26c5674c67329444d3495920d3804932b2db3844fee3efabec4788f0a4aaa23cf54e9d0875df844a3d2346690de4f42ad3d3515b6fe3954ef40bbead0e8f2a3e8c6c3fa1d4977da06aff566ae1e887f5feac858f97f0ebbc5b5e794f5687d636c20956cfca8f3980a4acfdad338fb9913a1b150dab0cbd685572958217918f42b569c55e93f45524bc6daaa934c5dfea2e82148d67aa3de78e68466b2da700be314eb6107cd16b5b318b463d134ae0b868ad522b6dfcfd2ac931f3e2190ff4cd36dcb9f))) (br 96 (br 81 (k 8 13 0x1fe7fa08f64b1e2dbfe34e5bd2bf28ba3e21c7ff3d996c832838f63e7103ba94079a11e1a891790657f71b317de2a95047dd11e81c7a35041a03258f1452504bc0797ca16bdb8c53a814bb29e698b2aea47a10ffe3a2df976194af14891482654a4550ad5ef4107ec222bff8060b14038a4b73ca371e5a207dff1ec978bf2a67b88b255c4f7a85fc379a3179174f7c4a061948fb97ee1e60a87d81de0fb4d0705f6d2efd80ebbf22fc273b8afd29fedff0a20c7c02b45b41a7e6a78511f8e178327e5dd23) (k 10 16 0x11e35d77bdc511e8abb9b425d58ca1b6295268d75de1b7dc5523b7a84736ad8ed42faa3a3d77811a29b52d6c8e8f2a08d39fa18a3de832a3c23177f942323a3cc223f190e064ca80326a26d4b129e4464f1b4c74e0d1fec4381d1df6f1b08bbead8ff8e446ade5c6d1e23cba8bacad918828f045f5ef8e2d85dfd51e3623d3e47ca3d8625d4d76c0e54871c461531fb1b6f229ca8f0df1464e820df2a3d3cea2283471f12f35f451a3cba8eb69512fed3e46afd24b3dc1168d8b46507bd4e903f63e9fe476ad84bf520a2fed3c18ecab9531f118e8fbf78a3d182c23fa95873c47b1e11fd447c76f8d8f2b6df1886f1f6f832c5deeb647fb1d3ca72bdf18ea55ee0acabbe892c9c3613c192fe85a3650ba4ed4bed1e0b59e5de36494b189e584b7dad918111412deba5daf037141bba445d5b6447318fa1c1dc98301a6d7dd065bb10e38ca448b72d98bef0b68322b29a43808aae1c159f665007950e01f7fe00e77e5136bdbeebe8b6c55d0047d3f171481c45fd8103e1e135a23d17fcac100e54e51a790324022d8b6492df3ce87ea11fe722bf8b41fb1b4faa1f408da5945bc8a2def7eda73b564fa7b2316fdd295e3dfd1eebcf61897eec90c7debe41968abe683879960e3dc73b5665a515c46f70245a3c57995fa20b18137e5c317cd091d46c47861a477d7bfb1ee189f678a917edf5ef2c861a47f7bdd68e5960257a57bdee477b4fd38fa98152ca4f9fc0d7704419b547ec0317c10a8140cda01a9f29bc6d1e3a84a845f3463f69f0b10950cd0ca79772a9a3c2adf4f967d83cb1d13f6a5a13f6aa65a3e0396c316994e510d4d16fa0dbd91bdc17be88c9ab9172d9176f1176f2b8ebde63379edbf2fdfc955eecc508c6508d14185adf1b17cd1bc54fa13238e228383283be88e5ddd3)) (br 92 (k 10 16 0x144bc089b4bc9ff7a621a2830f98f5f491c262debe927f98363dc6d3bf984f1b6f1db5b516749b476d6c44276c244589c3bc3bbb67fcad567357fbb3efdd0622f1040b4c69f6018b02367073e01699d2f69f675b0bc14f4c883a32a515ea3d334fb1bc1d19528884ba655c62c178acbaca12b3b4fedabd6cd3739f5a06f984858c18db784f45d60983ffd5eb44f06c7455825ef14185bb277b8ea293ccace6b16e3a7bc5062dc75149e65d3dff21332719e27440287849f8b6f2535d8e31c5cc60ffb7d09b7c8e5b49facb48e655213c663f6ce04bb3ddf423be91cb48cd63e5193bdc059205a2b41885dccfa296b7fd2629aec7045fbbb89477022ef5297ed9c6c5b16f94de5d88fee3137f9394e545dbee83126b1f291e90a39fe928c6fa7ff5aef76796277d18b4df3de39959d48b44d1c6c1cf6e1fb696e4c32cfe3e6f4df0ce95e67c4382110fbb31c25472d2222e97c838de5b01b479096fb59cb2e67e5791cfa2d3fe73424f227c9adb340a87cfada3e0fc987f6dd60247ea4549a2f699cbcc77917117d382195e3cb6cfec45d07d9a4e61bdf5a9e0360c984e7c010d1feb05434ee0d0a0eda5a8f764ca7313edfe418e20c7bf3c3d71c4309905b97028ca05bb4c840b6d0fad8a5b4958fc992b0bcfe688aaf1a8e07ada7fac79156cf3e7b8e6516f3e2cdbc71663db47caf2bd565957a50f3c1abe420f26b6adbb541979a092c19ecf2dd24d7f8d9319fdbd0de36378da4d0bc68ca1bbbe62bd6e3a7694e68cbca26d12dc94b72aee826a60f091a4d3f1939959f7c03394c163f77c4eaef369cdcabbd11b34c4a130637ec047f50b67369fe132ac31ede53b45de369588c7fccbd6856933d8fa2aaf633b9443a3ccbc230de9b68091ccce5e9aa70d6e7b329d20d8bf987e530edc87b486ed0967ff12e736981e86cf2c2f151b1f8e8f) (br 94 (br 123 (k 8 12 0x528c1a9748478d88f960404cb3e96c2db8fa4098784a3cb4785205e5c06ab0f786f40fd613f72fc87d6ef2c3e8de9bace0d471fac43bda49c84132f368865e229fe3b693ee9ed17e0d8e1aeefed22e369351c6257156ce4ca28f6d3edde61340d3c6cc6010be6feb385e2da5f341a1b060de21f4682c7e754a20f049f42ef51fd3d976f5465b383ec326b8f697976a404b1e18aee5f3088b6865c2f55830bfa417de7b114188979da7d01ece165fb99) (k 10 17 0x5d45d2504fa2e8de601e5a4fc9a6507d9a07746b38552504d68a036429179cab21be7ed1afd205494153ac19b3eced133b42466eb382f0bca7cfda035b1ed13ba35d9c4ea0a9d7cced6ee130576a98ded94fb4bc27db1ed3a4981a970a460fc68287ef24c0d6c4aae5260bdace8f8e3383c4b67ba33f919e7c23c479a837753c01bb06c961b359afa11e365783bc8f1bf20ddd67260ccb2ad9069e514d5c6c791b187d99f73d80d46f6523608cef15940ac16f64d0fcfcb678ef4672288e14f60c525ece030503e4454302a7fb472f6a1b397827da220625c28da3c01b38768d59f15764fb3f3524523b38f799c9830fece239f3dc8fb07f35061f0a8f7bf353dccfe619157667520d24d339defc8e14569679fed2f321064b5c6c3f24a5635640df922ffa50f8f0c80cad57ec030fc522e57ed285db0cbc43b77f682934ff0b285db0c275042907949a91db1dba12486cfe263f89c39e3482aac8bda0ca3f50fb6b76f8f037dab62ed0876c77f6f2a78ed15647ed909c794bc8a3fd08fe2647d67e066ec859a63f6a9e755684eac9ee163b7b11dff4da1f56c8fe523a907c23f27677bd6911f9582c075d99cc206e31c8f867120aca780e57f719e9f678a01a74e52a8ea486479fdc48a1f106fc461c7117ddef2cb383f66433c8e21bd0a3d06cea41defc4b83f622ad9ac3fe48fc60443233ddef0bc8c1cf2413204ba49635b3de66293e47ba4fad84753bb95ccb383f4767218991a3fa471e92190ee2c3da5e27e884d3e7f8ce931a3c8fc4a28f3f740a9f06a0e29f6dceb8c338a299fa4a24d02914d4fb0e3a933cc05071ec083e64e5d331fb44ac1c4152f605563b4e5f3c840714e59a7e0562831ed8f587d04092504bacf1c27f1a490e0f2cd7d18f5a0887f39795c9a3fa696914a74fc419a553cc65202e09fe3c692f4eab8a63f3ab6d)) (k 9 14 0x329fdc409fbd3730a1f6dee6949f1ffdb3831e7ed6987e933f83f60428dfb4425e8aef151b1288a0c9fb06b0e45061f2f4787b02e23eb700b8396c51ce69cf8dd008074d6c27e89040e37b10618ce838fa42755c4672d12f47db49f0ff8a5aec1b9a0d8b40a0d493f2d9c7306963f5ec6c1b96cfe42768ba40d679628d7799e2a5a7e854624dec6d1e0982bd44d1e759a3623fd82a8f754fbdcbd37a14b183ff796ce38a5db8534a0ee81d8a55b8983e776280c41a292eef98a2fe2782830da5e865f72d9c2ba5c97ec0f90c7d3ca2b82afb4f7f4316bf28d97463caf42357906cae12559938197b5288ae8c7996d7b08b95d24319427b4b69ec24c9d4cc6f62f3dcb18b3a3c9a965b0066d8a01fb150203cbf22de696f2ee864e3667049c63ca8fd3df)))))) (br 118 (br 92 (br 71 (k 9 15 0x368eb6b898cc7cc36f4730d4316f28c366d2eb4c5dc6df1676729bc4ba6699be778366d6d93bc9de6906c2de5c5e36f1052cd3a7e4b2a31ae0614ba35d78c36f6be2d6ca0a58db1b15eaf9d9b67a047ace38cb0ecc79e47c6dcb8b1a74fd81b6f094dabaf296ce259d917e74cc65d791be7be25c7aaffe84479d70a1775b0fe9c82f3a110ecb7baf2e4f27a1632f33a35bceee8b8d76e7186455f07c052ae4ebbd18845b93948b6c5bb77e27b530e808f4627657cb7e2b6dd0899c39f61a93eddbfce30af9dbc9a87d2c8c7299c075cbf25dfa3e0def8971c6bd5ffd9695989524af8fb639633bd796310fa1f4b85c7a6a12fb2d4f020e75cc36e5accdf30ad1be5169c9caf87fc9f5943396e757db857e349d61b590db7204255cbf7a625b303a63c6bae1f4bf6df675b) (br 76 (k 9 17 0xabec55b35f0aa4a6d67157b5ffca2aa94f9ca1b54d7f9955cc59aae74655198d7f9a938f166a84acd559dcd674aa19a536cb277da7a338b95fe6de1575442dfb5eff66592caaebe11f5fe6c7eb835d4bdb398dae0d5077ac3b796a8630566be2cad228de775f1bbb1ce683b5dc7ac01ab4d2d77ed115f1bedae1ca2d6fe1cf16251d02ba2b4cf6e3d7f9daff4a5fddc237be3357c6f3b5d2be57f650c783aec31221d8771fb6afbc731de76d16d94033abb95fbb06c82a79d51aca151e030b5bbcd6e7ed3ec390487035a1435fb4c457fde36fbf873e5d3e673c0f2dd6539edcece66ca76eecd6f48f209ddb53c6ca8f239feafa3b34a1115f278ea2d65bc57d1edc57d8f45d67da0e993e6bd7f99d81167ca6ff339b7dd1caeda221c3599165371d3af1caa75f596dcb) (br 61 (k 9 15 0x3df259abe149f9ab27b1b3c9ae1a8e9f22ec7eebd64026f0770ffa111af75f96716117ed70ad7241a71d79606b6c3e3336c6c7fd7ec25d7b9cdb1facc052c2cf872e3d66bb5bd8dac8fd861a791dc3828db7f975f2fc66af8ff57d9cbd70548f97ee3b9047cb8e1566e39f06c1b0478cbaf06de984b6b38bf1b4bf2e38c2ef9296e3ad9846e61762e23c6e7ac5d2aff43a11976bdb3950f91b0db1d0e7872740f7628fafe44eb978cb0cff3a3917630f36c4faa33d55c4bb8ded9af87a9233232dacfac7a1bf5ebe3657ec8c6cc13d7e5fbb71edefc21ef867bd77b8b357c2855d7710fe9e0ebe55f7643d0a35ebe0c4b8a9643939d9f5fd7b7164ae10e7b7613ffb1b5a35ebe21fb3ddb4505cb1aaec6f4f4d9d1c78d34f36a2ebfe4f67311378e623d736a2ebe7623cb398d429f396bb4d9d35f5d7d1e09f467e977cdcbaf5f13e9e3fdd9e4461ac9cb5f2a35d39e0f1ceeb0db680f862ee1f9d35473f8c5333cba9e57c8751c5eec3feeac1) (k 10 17 0x22f5f29fd0af78ce49ccafbdd5b2010b9e99d89460e5dbf84f53ceac118528edf2bf25b70513d4160a27bf867455f4a13d4164b6e6b8513dff594a13f9ae14b9e8bda4be5f9384fc26f90f5d3a82f7b9c2587053f8d34e8c6c1b1194218e5fb31f7645c36b6041188b30477d5f1be53c897ec2ee0d3e7b96838ebe631af8e69af2445f5cc7ee5b301d2da2af2279ebf11644478fb424e2337f1f91b6f1ed2c47970d8c89da2da846cb0f772d3b50cb57b6084bb92e77d7c29fbc299d93a7694c8cb6fd7904366397e4277dba5d7cafad52fdd9d314c8a07c69a2294cbabb875f3f4fb5e458faa6445d45ff4fa5d83f982256a63b68ad3cb81fc8d91cd7f766ab6c661938d8360dfb9de2563eec277c50b4b2a6a79352c5935143657d16cad9ec6baffbc6bd7dec6c12c5eb487ff68fbbc1bbaa6320b5fb13f04b3ec45e7dbf8ea88222ef7c159fdaa4118f11cbf65f928a6db2cdd16fafce3af82768acad077458214ef22ee894b5e6eebe16a7917da327f3be361184bec4663c76e21484f38d938d811a2f0fd82b17d796cdbcaf8b8f64e494b348079693ae255dfd665f84f8bdf14ebe1edf89eb6afad1b3589a957719beaf8f568d8b4ed8f06af28366331ae92d59f2e9ed2ef9da3185351343f7e957598b2f604cc861a8df166ff2d1591b5a0f40a97b12e92ccd6df35cd7ed9cb8ece4713d29be418e41594b544a34a2d5f11745a99296ebc2d299a84bcb8b22b2db0c7f68de771bb93dda44d4f2e63e2cf67b415345969eecc5cef4dc866afdd1aedcecba4a198df93592bf8af9dbcc3f9c4d4a57cc3bf741b01699ddf8a18715f96b36e3355d706bd33b97ee388f3434dee3d7ec879ef3fb867179c68c6f604236f69c39fc36515d337fb8f2c1f17f477c0d7380efebe1fdcebff636db19bd957095f35defab64077bef7b5e8837dc38075f1fee7f6fe399ebb16cad883bf2fda79fe434bf467d715db82abf1f0aafe2954f46e11b5a19da73e69a2c1f5d9b7d80d74cd2699b5b61bc6da7e4d33baf89f8ba2c5df38feb47fb6836958fef14c4fc5dbc0d2595bdbb8da44d43536d6d14b0ad1b6359f15f6b531c6bb56afdddd582ab)))) (br 90 (k 10 17 0x4b5f0aaf036a5069aaf92c96941b68faf968db78a113e0822a16dcb47e98b4091a4953f6e2d1eeb528520812f7f65b5e41b6811fc6f0a5b7d9256831eba5b79f9252f4db6cc7457c1836b3d419a2afbf87ba2f2ebf0e41594d17e0123e1d6235facded16a82c9abb26d059f92fb5fcb27f1afd66a5af3b42b1ee0466c9e786a2b1d668b5ffb435282ddb7f4216bfa5af2a92d64671722d3dbcfc07792dd8c85892f6b78135bdd9f9b71af2c2219f734c4b562f04022dfd809beec8bbdd2d98e010ab355d9291f5f155a705179f1554a5c7359e9a66f1afdac7cb2ecde378f462c9c7aed63c6c961fc84940c6fdaefdc7170bb8ef0fd426936cd30124993547f76615c896f7af8ab11fdfcb30c9562cabe60849b715f7bcbf657e0813dd252d98e8abab4392cabe28b1aecc7668aa86ab2be05663a550965aedbe2c2dd9872b103daf7f236008c96f57a8148a197b81b7af84aae3202417bab1ecbe89accaf8afb36dfe8576637999aeeea8cdb657ccdc8450b5f4b24a6a5b333ae0d95f24b30ab447aa2aa5dd8a3326f8a035f820c95ebe450fe6d50311a4195f7957b9050231b5f13dd2c870a31ddebf2cedfde4f814531cb2594d5266fc514baf753ce36b4c975f3e1668ebe0cf55c317757ca914613d7cf33f2e395f2a91d9ea58edb0428ca1532e0c2d7c1fedb056467955fc0cb692e87a30aa436b4d615c1e5de2d47d7c79fb46d3d9f0a4d23d2ebc3108502c309d9af814d663ee78159e05aaa52e3eb8052cdf12d7d3eb68e89492d7ab2bfe70152943141a39bf2fc91c2506963ec7afd9023d2e0cfe36b6df98c6828a2ee0a3c51d98f5f01218d7c18cf8b35f4fdb847a901d7d6f33deaf9242df1850dd7cf6b79631075ec05f36e2be1569b5985a39478948f068e063daf77b975f17edb5b8af1df6055acdbc57d6d25f97665b62897e7905fc661535288f5f16b32cfb36e997641479440b259bd9340a8f1fa15359a91e427723306330a208c5ee7e59923) (br 96 (k 10 16 0x4b157fa4fa3c33dc1ad7cbe227caff2e319c90474e585fd7bcb357fdc29ecde2bec7855b1fecc94574eaaf91e0621f2c78717717f7541a517af866bc474e085daf8c418fb896310a1073277bcbf66419ba03c3bdd51ecd4afbdcbd3b20119a298fb51695f3cfec0a691e663e333dd76be23fdeb8f287af81b5eb3ee59e4a17f1daa6f37e76bfde61f7c6c7b9641570aff6895ea3c8a2bec7b951eae0268f1b41a5fb6f1b3c95c1b4b0dab6898377f14e5bc1da9794de3637cb47b32084c13c60c6c7f135ffb04c27462849831b479bf342fc98d8e52725987b8ef6600f224e851e6fc52be07c8433af8c4f3e30797a63a08e995ff72bce73dfe95eff1186f30409cb45d315ef32d2598e80995966357318465d7e9882ae27e1d7dd3a95ecfde695f15ffb16132b8135f11e96fdaf5308b5fd309abfd8e80207d35d7bf91b066580554364bd3ea190cfb84ee8332ca18e50948187af838c5cbd35511eec9694cfbb2fa23d9269650e3c10162e326a90117f8269858a3f9650e09142c7af81b6bfa66f4d1b09cf6325c4d6fc44ba94d0181582f9b71b39464190be4290a464b337ce537d7caf8f7ddde5c88a1af88f28fa45d8fc8863bddaf72231660623debd5f1decc79d37bc50938e64269f52c8c41cccbf7845c45985198d95f4116daf83e50db59851a73e5fb39a063fd997be08c75f0a9bbbc306c1bc6d8bbb6bca2aecc26f7946362bc1097650885c165589f688cbaf8e83fd7e08a4a17b9fba639d33c6a1c3d7c28f6fe1a87e1dfe43d10281931b5a4b0661cf2bc10ae8f1edeede36b31c811b1982949666a1f368fd676d7b85f21928c69a7482c6fe04a38e27796f4c665d7c47afb4c729667dd923) (k 9 17 0x16bf8984e8433d926b0f32696934f787ab94a1345384c3bbce7ed1e9ceabf93499f89bcc82b2e52c70735a8fa10b21e120cc77b654d04eba0c72aabe1b24b35a7e5911e43d5e6332d4772942866647e2d11e23a9323cea58cfc168561e54b07986667df6d238330ab507de09adbad8482475a148c0efda20a19dea1f4b8415cf908f54aa6fb3f937d5443cd66644f992cd53fd712ae8d0d6875d8f54e76d82308d8198f56cfb7d04672156d02494bb0485abfd3351cbcce5285169a6e64ebcd3b6bd2084d68c3be63af8a5adbe9d13f0435af8156f9c09ec0213f6b405132dc42bf2506a144e2d7c12f6ef64dad877c1857ec81e2413dd16afd7095ce0fb709fb01f6fbf2c19c29abde5f97e147384bb9f5d7f85c809c93ce0cd428f7576f9ef1491aefc2b4739f443c9b6806a23692965a3f2627c94fc7d37c3e9695ce1f6cfc9a60996d78b42b307bb33fd71f47adfc21193f613ebedfb70ce48cc3b8109831b5be49230e334e4fb5bdb56c399a66ff2fe46c0aaf82379bece2be15296eaf055ae4965a04ebefb6e14fb4fb5e20d7ccc3503d2ad0a2be14bb836d0915fed3d0b686bc23047ec4a4e977e737c1db8d96f2c1ad7e0f90976e4ccc25db93afbe86bd7e0db4628f1d)))) (br 120 (br 98 (k 10 17 0x82057bca35bd911f06be6980fb07657e623d174cbc7bdcb2599a62b812bcbfb7d67fadc4b0f34d3229cb5e8767245b252c5fe1293ffe1c2804d3453d9ed3eae07c94e9a27d5c0dd18f519bc15f18bfce5dd1f30c7d7f4c09ad7cf8dec0a3e0aac1191e3fb7d7cb70f91e418a01e1add4e478b65772c52f11fef4c27f082918467b11b7886afc3cb8c2bf974ce511b7c966db398e6675715cce07c9cc1ace4ef33804379e106c14794e2a29c6cacae72b0a081ba11f04ec24a7ae918825446de24952be47ca11823c61447c1576d86f8b80434afcc6603ef0e70f18f7e3ea2f0a4357d8e08dee724d209d87d45e31f280798c68f4851723d623cde0214d3c6a327a30157821bd9c955f49ae2f0f97e57f9446bc17df9fe161c29e197abe31e14966db0f30cf3ff8c5e5184e4addbfe57cb5af29c38b5a73f4976657c0c3c211ea3c6d700ff800eaefcff8c138d1f18c7b6043ce8f6b2e3614e86c3d608d9c9e905fac2f24f485fe7a729c9273c29789e5d2e51bf745d58a5c2b2043384657e65f36dc31f9028b7b0ec21f1936b81af95f0bcbbe935ebfe74d0ecd71b46177c6afbd8147c1188ed5a079d3af93805eab56a01d70b94cb529c683ca7d7989d20a14167fe9d60a0183e4d77e3308f030403ee6c47ba44bec4bd88c429b7e6a05099d8d8a6c6d3a9c309afc7ea96c40a93ab0075a4f49452567d874a74051f07fc1a9a0d4de4e57d3f6a7482878c791cfe4e2505cc50bad21872f2766246287314ab49b6a050f9b3d8762ae25e68f82a67b0051f07fe1c3aa8b39208fc692d7e917fab35dffdeb1ee9c39d7dd3e73a68d1e5d23c0c1af03c2f74eb137cdd217b1e98835f17ba7cf4e1d2c68f4fc13a5cbac092403af886b85ced4dc339394f0b96b0f9e339a9047ccbe6db84823d20de63d2ef28e35f6f0d2069b788b74f7adfe66f9be760ff92de9d382308fa55cafb78aeba318d7bcc05f25bd38a1ef39a3d7b671f434e9869459ef128fabdd2dded6c08fd2512bc9ef4afd8f095f06e30a0d11697e9d606bd06eb18fad7835af464b3f7) (br 92 (br 131 (k 8 15 0x3990e7e30ef4c6bba3b18d7c008c403a66934de574da8b9f0e6a70ca25d2613d989a66c13a8c927f2b5e4d876078380a98521a0ee6297f399fd9cf8b0d68079f81f17560778ed6dc1564e4576c061cd238681aa9c30ec2776dd5eab2bc0f5db73f35d5e5d2e9ddb8c759747f749a41aa2db318698c08221eba54623f54ff6b2a8f96a1a2d75bfe1c72bc33fb3a9f6386fe2ed687e18eb3385fa747ec9b1b63f4f0db1fa7a6ca3039f43b57947ff983436b953bad073c7795eff15eff4f6ba6c511da7bfd368430d39e1ffd23116a6d56989ce91ce8978f867a3f68f) (k 10 20 0x27d508dd3dfc822f31442f5e1fa8db81a7ad2eff88f553c96ce5ba051c29d523c99d12763ba341176749aa47f25b8aff04e28047c2636e8467608d5ea6ff0cc756b72655d78ab55631bde764785c1d8f877b6755621ff84edd1d8fdf90c69ae1d8769f5eff5a16c1c2301ba0d110d78594b55d22b10df177bcee776e31024e239b00ffabf942f762279e96c0223bbca1d9dedcb70d3de2db3802ce59418d32300b3cf8f799ee86fd656ee7677f61ef323c5b7916cb493a46177e37b020afe3bb0c7988def3b398467633ba478d115fecf1fa4245a45cc644e936b31ceb306f16fcef3fc020f161137fa7c93bce7423c4da7623bc59a7be760eedcaf99b18d2675fe189bf8fa5e81d8c407a400dfadf18cec7d3d88c7d3cab7ee6b84e95949ca14d523d3cba73aae58bab0bbca124f451d32b29456c404a2f4e63fe2dae8cd55cc4e7b04fd32b2e88f4f6faf05e6726f793cf78d16fd804ceabae0c39d58a330c4ce45d523d3caa227bcee76062e522e603338bddb73fd615757acaa0c45063d219dfb8d00abe2f00419d8cc5e3edb2a96c03e43deded97bc822c793d4c19d8a6860620d0d3c091f99c0953798bacf2294506014787fe1cf1a49d87fe347918cee2347fa4d6177fdb79751931e70909c5027319b13d140f6c409cc7fce6674841a31252ec8c28a51184cd9ccce51f7a42238a11a8ffc3097d712e4c5552af85ba23b2f4f05e67d7fde0d68503e3f1a395ae86e2086bbf29be4d166552a21bfe480aa88f0d3579a901f36ff0a61225f7118ac31ab2ef434f7bc197ad06774aa6714881f6606e3aa9edb18d9aa8c6cc5ef437e3179545e54a4886655a2c9c589d85e63aa7e9e0fd9c1db1e5e55157f4fc4784bdd4f3b79a57c4506d75424d52a1575d464d84a3075f19d4ad0a2b43f541fd36d85ad53d021b5ccbca40fdd2782717c535dee775fb70b44f3bd307e0c1b4de7fac15a35b57dd9)) (br 94 (k 9 14 0x473223fa48f5f08e648f6787e5bc6041e7f57f0db649010e3e90f2bbe4ad6672bdcc663bf2496a1fe57bfeb6cc61967ae43010bc6dafd0e8f0eac11041d44c604124bccdf8529706233256b32311d487fae28b32a80a90a514fcbd68293fab059e68e5823f3dd7604af8595765ef6643960cd1ca7f141f9ef0c50be6994f15f238197bd992311d04bc279b4a45fd12a92c72d4199f6cf6435c96622992f02b5b0d7c660c856bafeb8572a2f57e091cfe0199b2630247e0c79324758c605747109d28899c3ec2be47e457f94cf74d74925cc894aff935d24c852bf04ba7db1157cce1e9f79aced45439aaf802f3e438f35485723d52299cc867ed13cfd1e142ee117c523b389fba0413079489dc7da0ca751cd51fafa47bf09da4a077885e7aac197279f8509e7e353383f1aeac4d1e2903ac0d6190ebfed2f128d42664e2779d2afe9fbdced2fd3bde73f38a7cd4ca99ab42f0bc059a8ea59e1914b1abcf805a38a8f5f13aa21a9989f83f0f0fd5d9dfc861fa9639a298f54875191c284fd589e14d11c291f58319a5f96e1ed3f452b45e75c27e2d51ad48fac2f639a757db132fed709aa3e0f3) (k 9 15 0x136cc3e9e21ad13c1c50bc06f4ba7b83a205e0de83faa9f8c11c616b30c97d1239a0afaee166b47f03c4f28f90614865a6ca22f225c325e9e0f0c50bc0462992fa337de07c46044f086ff5407a89e7d1f8a45115f8f74c7d02229501d75f43f2187ca9e5f1a7d59b6466aa8b710c978e917c70c831778b5d6972bffa0dc6cc2d66192f9a463a83fc6a107d2437131a2e37d0a98d22e4381d0ad1425e1a1f9161abd68f3155446dc26478ccb81ca14783318114c7e9d60466371ded97db84aa113cfcbca104d9393cfd4ad9a4723990aea41b8e7c028f5f2d5adfa532d0999e5e8f83cc0db50138a5e87d2431a7143d706229795f66b40205ded45558d871e08192fa227343b917da2bf9009e62d095e01d5e6cb7ed0bcb517424533f3ee2c45a1dedfc8cc3e0d06b7a110c68cedfb46205893fdb345f21de844da2c3038e1219d7836dc25dd893fc8bc2ffb60cff5fbc1f87f175402048febeae1fb785e47f66400d48a9ee838d5c08027f5400833f6f0ae63c082f8e9a0ebb32fa16e5f353c6f3de980cc918518d0371af82741db9796e1906a79d93b)))) (br 122 (br 92 (br 135 (k 8 16 0xe916947846a8e9267a3544041f8e85e1ff62d61f8e83f1d5eddc7845e742cf43f79fd887efad7e5c5bd569c5c5b8680b9129fb3e31d355a674b7802b657b6cf40fd3cf7f44f3d18d5e507fd20d667acf24d31ef4866de1de9c5c1a23fa43b609479fb3cb01b5c11e3f67520c47e5f6e0fcb7189790d1d6ea568b9f1c178d7a098daa178a6313be9e674adc45c47a6e9295e22db0da767f92fb4c6178c79a3c8cd3062d33b39b4d1e35c5c8b8cf8d3c522a441a8fceac1) (k 10 16 0xc60deb031746c6200f946db64b0696e5718bbc971be905e8be24382a364d6c69f12c8364d6db67485df6e5ba5c9b33c4e88d8ce13c2f32f7a03fe6cea401726bb84d4487c239cbfd65b75de1d36e068645fe546c5ba796f3639c36d4bd1e6128c4f73524c51b3126663866c1ce92d1530a00b574505144b364e18a343614f20930613398f4687746a60521e47a7b9933f085ee927359eacb9f3a594b370e3cb9cfe785708bb84ff2f741392a22ae73bb7aab406bd7f8528b58a2cc56ba66c6b515a5d253fff08c6bada23b5b72e18c7d23e4c555a13ba02eaadb2e8ba9e227ab4a36be63365d0f1e9f75b63e17e1ee4bbd25d13e2bb5b70f082487b9fd3089f49441beef19636d7708d03784f3cb19c72c6df475ebc96a21a2ef17b09575a8ad2d574269e4b7a01d7d30e1d8f75c4c6d898ed3c711db9ca23bf3afdc8af091dda8923b1778dbd1ae367b8e75e4d15a26f95eeaf16a2d3c4f579d88c13227f7408cd5689e1f88c24988b918fee85fc9295a292f713bd76ecc69a2f88455eb639a2f89650e511f3a6bd6cecd63a4d74a6badb386b89c5be9970ebc5d76c1b4936afcb6443ef48723f67114a24ad749cadffb302b04158317af1c7a45e7627d492b641564e2d348627129e914964ac1220a73626bb3f1372125090c79d505e356e12fc7a41a39b774cd96e6d84bf1e926439b619dc8d1cdb89d25dc7a6592c9296cc1899a8fa75de85e698b766d374f2cb1496ee928eb9e99f2d9caf7f918fad7043a7b6bc5de1cc32a44e9ff12e2af46c0da58bc62362af0a568be1d6e7e290d8bc279a3e380fc23b5ce513d7ff9c1f0e7fb5df8cc66ce7fe1bddb45acf453cc29016773ff870a6e3ce7cebdc1ad05a46ca3fa09399a42203177856c70fcc339dbcd1e73bbfe7e31e1691749709a46c4a0a19f461ff5c8e6766351ba339bcc7cdefb8d09827756a3e13279e836d8ba3b3f7b85ebbc5fcb25c728d957a15294b0899ccd57f498cf711cb89561ff4251b5de2a55b5a209799d8cb85d1b4be2173baedcc604ec69eff1b1fe36670211f7e1387647a90ff1f3d7df)) (br 96 (k 10 19 0xaaad3fc4b9f8ababc255afea037d202310588d9106d6f94354972ac990308da7f2a3c3b6360d8c488352bcf64a0b1e289796957ca1795e31b26427e3097b7a27519c2ebdbfb43cfed861f2171571bb1cc4559b860606f7d1c7f08041b1f03bf16237f971da8ea1e502509d833641edc8bacbf4958ee49d2660e611bafba08ef48ec34564bcc98c08e57a5b259bf7c6ce50c4e50c44618968812038ef8d79851637f1c6cfdc17c9630186addfb2cc6360cf29845a8bb7eda206d458d621df972238cb2d75b2194b21c725cf924365fcb675fa6e42bd74f7aa7fa43f77c7ab62bfb45bb27257a8fe51dbd5bc16c9ad11499066faab8d9148aae478a2e4ed47a2b7b3146486d2cf29797eb701642c744b275af0715fda227f2c6fdfb1a88bf1f16db91419319d78de98e8040574b1e75b264b76fa38360232e4753a82f5e0e2d8cc37ca0dab82f21cb63ccff8e5c69201378ccb394ae360de8af7219ff2bc33b282f33ff1c33be192bed45fd7b931a88b5e2bfaf06cfdc0fceea1090e8ae09ababf65b501222b23e394459380db90ebdc87505d6b5e0e098d8fc0e93572840975d5b09be86277ef4610edba180edf5e0f4c21d98e23962f566fc5b1db99d1dde3f0984180c6c8ec4f76ce52eecabc2e3b8269709cb3cbab84ecac6dc00c38e550ab86b206fc1b0c4aa1b95836af87fc1b2592e18d397c6398d2dc43a13c3d469cb12fcfca8bcf92b1ffca8bbdf7b63b1c7951785d9d7dd7d2582b2c4bf4c306d5f81bff5b2a5df841461ff992ca8ab97859b757bffce01bad30bc1b06f0ac8b65e54bbd5c42fb497478aec210b07b2a25e67a8bbce9288105fe75de5d3cff3b4caad9d22f3225d1eb41abf0bf975ea23a3ce57a5ca2da5db1b57f843fafffd44bc134b89736976c51134b9b4a2cf5acc020eb31785f0b009d4c86616336d3742f4bd39f230aedfc23ce4b849ef76380fed01e0613a61180cfee9daba9e290dab9305e19971c34e2eac536fd6c8e31c9233e58223477c59d7832df963ab8992f0dfbe361930abce20d9b7ce85dd0ae9d5a3ef) (k 10 17 0x130cba7a8bf2e8deb54720d15291fa07bf96677c5d3d149ce3d662946b5fa974e706cd4355da435dde51b9f310bbd48e7a36c56825f38ef7cdf2e9c8cd535613eba0f50cc944e0bccb9095a9b0b912b536167256c3ceaad8727cba349f0d320ee7c3f6650b0bde94110fcc3f670fc8c1fb0b388f23558873f4f3a49446e742b49cd876a850bf4a0d270bace65ee341a871eae86beb2e0858466e6677f07723a0b50ad03bc1f76ce26a64e95b1075d5720cdeb9004cdeaa90cba87ab28cc865e52c7846974666fc21cc7a8efcc97fee346b25d9964ec4b9ca332def48b3560be8bace11fcce7d269217434adda5a55823101c5bef3b116c6d3d076717f0efa645586195fb5dd2f476d2b03f6b90ae33be74bd1dfba50985fe1e6f7dde3953e4bdb0b0bf85d48b656edf3853d223f5f58aafa29399b076ced0cb8ad42b49eac4bb884c44c32b09c50efb68c5e551fd697e5e5ff117e8f55c2a5b1009f99a8ed29c90564b236ac39fc71be3317ad32399f968e6f784d3cfcc9d8df37e1677ee046ccec2ef2ba3b30bc3f66b497be6433233cf6747a5cbf17e65985e191d8a332fb7ed7418e077cd554823d4e1978ce2366b61c23a5720ca56723ba867962ff73aa3f488f2ccbebd0a1d6eb5d5389d5c92d9de8f7f1031d767661335c37aa38eb64667bbd67617d09a3d08f4cc7a673647a12cbab06a088259688668e350616333f4eb85e835066c39419f3347a1d593e4783374e9d75472f47132ccb4cac9f23a3c8274f51ca0cfd5154afd24772f4f788c2ac31bace4acfc8ed6e5989ebc3974d782ff3b4edc8b2da7c4aae1f8500b4e6c6104d5dff0f368f5a4b6ba7cd7253e9cc87579b4ff493674cf806361893b703736b5e95e1da775f7e2e8ed6f3baf0df5e7fae0516af381b48fb5cf74f79bbbb4afee2b919dd7f486ac98f598e104d5cf5ff0f36b59825d68977e1e8ff975df7083fbf008ff5c25d4ad0a11e3b9b3a84e85847b7efa34daf99a60bfcbb952f9dd3fb7df1d))) (br 124 (br 96 (k 10 16 0x6a7c636fa2cc31b791f5f0de23a70a3bb2347f489f7e9180d2e11a7d4648af95510dc6cc57f1887af833d8b43f5fa704b8fb1a4abe467131d7c6b3f7e13a4e5d308eecf63db7f48f72e9658631fda7ebdb7adf4c1c2e97fda47ca769ef0f4c03c32fc68e923b537b685f0823ed5d2ffdf1b7b33938170cff5aee9b508974ec7bfd08c3612d78b91a7496ef7a634ebe9f14fdb90084f4cec183b870770e69ba417530c7eede33e5ba1fadfec193e29c7b51fa70c63a47118fb31c59f28f75f6f2e8c60e3a06efb9d30fa341ab125077d41ccfbe580c1e279454c7c4f22dc466a677ef187fc8c7519a5e21070df2c1acd4c0371d3d7c73a0b8de05de71acc18e98c872ce934e5f525cf976237bca7c61560dd65d7c920de3b0cf76983079d88c0f6dd8c97f77bf8823c57e0f92359b90a25a3fbc69834f805681278bd55fa8c1b2ca251158bb0c683f6792d0180257ccfb551b0e3b91ecae7b32731fa68f1d31807d8e4f63ef7e98fd495a011fab4f0419b9067b08afc6d663e1ec1d3807edd5c80d0fcbf616e0dcb3fd8b06204e2d23e39eb0b823fab9ed08f01b37203a7738e4079657c97ee9c7d3967faa60124f720c871aecd1ed4145305013c3a98774fc434e3e00b9ebe403198fa94f3d3dd15f7b13a7531f0afbd817dff01e2a0c111acdedd5ce10a9ca6faf8dfec3d06033d261dbca6f348356e3121fa7a83276f07ed1e10419e9306fc60fdd390ebf07772a9ae9c8d0a7ab09cd77b6f067e8badfaf6acc746c39e930fb1d21b0bbb8990dba41c861ae9bb720d06838e5d376fb1c2dad1ec4f2ab6ab4e9c158e09f54ae5568362a0d3ca8b2be3ea042fcfaa71f1e8bf67991b1c69ad9a6f45fb3da667a8eba60d33ee5d9) (br 94 (br 163 (br 55 (k 7 14 0x9ad4377e1ba6ffb9ef53ce4b87807b3926fe3d66b39878df0f73fa248eac964c8affb8df97adcdf8f45919f2f8c71747426967e32ccc697be3409bd5c967ac55e3656936963ea6d84672fde33551bf62d0ec8fafc1) (br 37 (k 7 13 0x3c7bb5b9bf38a4b08983b6a1bbf0dd37fdcf7a9e725c3c0f4937f1ebe90faabd41ed9e31c73c697be3dfc598d3084dc967ac01e36568df020c4cf2c23c092d9ccc74195a4bdf0675a5b3f78f554cc6fd85a764788fadeeac1) (br 28 (k 9 20 0x23eb1eb5bce5270dbbbf56bf7bea390f0cf7adf1a3dc74674eb41a0ebdfecafc12d025ee7bcc8ab3eb9060d3dfecafc12d6c4191a7bfb2bf04b765c191a0dbdfecafc12d85c0a03a3d09e69c1aeafa751f46a51fc1407a1539ef53a506beecbf49dc5a5572320d7b2bf04b6acb835ecafc119ad165c191a7b9cfb2bf04b408bf47d602eb506d1f5f51eb7c6965683c5d47d615c54ccb8ef398392bce8fd47a3b1a595a0f165fa409395cdcbdcb2643cfebdb92d2ac119035c9695608cecb83235ecafc12cad2d346a60c8d7b2bf04b46f998d7b2bf04b4b48afc12d0f5999d55cdc904cb08405478fe0be4f2274e337d0ed2f48fe0a15775e69c0784ae8ee841deb2ebdd7fd435f4f7aca502b1155cdc9688f55823dc13202f906d39f45a3e8d4a1fc17c9f4f34e2d1f46a5d97e93bbc160c8d7b2bf04b4191a19f657e096c2e07b2d9dcdc9695608cd1911f4e694e5a71f4e694e5a7f690769ebaf26caf2bb423947781cce66fa734a5270d2da7d583b4f5d79282c0f423d5d7d39a51ad6b49c34b69c59703b754e53ad3489476cdf331b750425e52b88d6aac16e6de475cc672dd38483e81733b1ed9defb84b677a25478a73de50b636cecc7a0da3ebaae4231eee5ce0bde55b26777) (k 10 21 0x7947d66315135f8fbefa8fe267eafd04287812ba3b251a3f89ad11f59c4558d7e25fdf52fded043c597adf1a7bd656cd8ba8fac8e073e80fe4957ef7d4a4ebf197b413cb90f37d1d42a72ebe916c294683ab4ee417b955c8c83653d7c3d6719963933bdeccfc4a675391e662533a9c8f334c44a675391e665a4a723ccdc1623839281b1d9d4e4799eac47072533a9c8f33cc447072533a9c8f33165c4a675391e05662533a9c8f35b34c4a723c0acdc162533a9c8f2582b32d22533a9c828f02b3cc44a675391e2386eb05662cb9f94e3cb9d5655797f1301ea77966148ea7339ad9be9ef594ab1166391ea702b311e66594a0da74c48e47a9c0acdc1623cccb2941b4e5a46702b320a3cb2941b4e2cb8ce05660ea3cf7a506d3e6277e917e8facd6bf7bea3f898cc2878f5be6634b2b41d539563353bf898f2cc288fadd46635f4b295622d9ef573388f03d09f4f2479ed39ef53a53bd18f28face22ac6bf077df529ce43c597adf1a7bd6568f28face2c62abf26c97df53deb2fd5fbda08783ab2c2347bf7acad3f15655797f133c853a86be96528ab2abcbf899e429d435f4b29632e7b03e095476347f13255ab67455955e5fc4cf214ea1afa594a5a47947d67bce43c7d25135fbdf537ccc683aa75a2cb84cab03e847af34e2eaffab587635f4b29756b102f059ec3641af8647acf2c1b6635fb411eaa998d2cada32239c4c36bddfc66143dfcbf8982d088f09bd1c96b3a73ab581cbace790d642bacd4efa59539c8154e320dfb41391f0567bc20bd43d3367591a5a94620361dbaf67a4b23cccb31f596a47d61b4fd257dbe6f8d06fdfb965ef3206d281e25ebe425fa86c77223d582013353bde15b2b777)))) (br 55 (k 10 20 0xaaab5a092ab97b9eccd2cc904f75a5572334b33b2e7b2bf048e6634af99ad188648ee5ed049f555a0d7b4119ade1088ee5ed04aa4ab4725a825933360c8d7b410992ad8e783235ed0476c956cceecb8e4b504f7ac992ca5f86bd9695f820c8d7b2bf042ab4191af682155a594191af657e08956cce83235ecafc112ad8e7ecb81f691c8646bda0955683235ed0466b4191af68213255b1cf0646bda096cceecb83235ed04af99ad2ca0c8d7b413dad0646bd95f82155af0583235ecafc12d99d0646bd95f82255b1cf027b2bf04afb7ccd1c695f335a315b3a0cc6bda0895683355ad04bdcaae44a66aca59688af878e6fce75fa72f719991a57d68e4c673ef19ecfb16abf06162c9adcdf84cfe39874249e053ba1156bf23b97d3ce4ba55384cfe39874249e053ba11564772bf7d3ce4ba553b82c267f1cc3a124f1dd08ab5f91dcbe9652a9f8423f9eed67afa19a5c9fd7427bd65284e9c7f3dcbfba7afa19a5c9fd7427bd65284e9f8423e7531a4eb2c87d1f49754e1d8ab1a6ebe9ef53a5164ecf7dcdf47726ca593b2cdd2ca52ccd991a1d375e758e939d6c3ef07d247a97511b2ad9f6611ce8f58aa54abeecad1ed2bc8b51f07561caac4cfe37ccd2e33d67bfdd08fe2d274e2d99caee529cd27555bdcb2f7994123b97d1c8f6c9eebbef1e99d3a503c59337e3d473357c6969ef0d8673367d8f68f830b15f331a5a0dfb413d86d5f0ccb06d9d59434a090424aae5ee7bcfa7bd2992cb445fa3eb35afdefa97ef6821e6f865e966a998d07505656d1969) (br 172 (k 10 18 0xbf47d65275fbdf51cafded043c4791d7684bafa5da730aca51a3a4756568737e19391a29c25ee07869bbce7eae7da08957e9f555b0b11f58824c59e98e34478e7c8cdf4b297a8e7130f0348ef682ccbcd899ce7f5bae37defdcb2648e3deae4afc103b7e9f555a1903c35d5ca084c9568b455e573723e9916956084bcae6e47d32f05d183235ed044ab4191af682255af0581164c81e1a3ef5728213255ab3ab10646867da08cd6832341b59f682335ab3a0c8d2cfb41075656d191a23a4e556267f1e5fc4c16840a2d41274e539e8a7ddc31ba3d1dfb96414c91dca0be803b97a7bcda0395cf79dfb986e81a04825aed81e0f4e947c0e9caac4cfe3f9740a124e9c2adce332d7f06d0498761684aa7a553df6929cd2559177295ca734956b119aa8c5047bee20c2e5591c6966fcc91dcbe9ef1b43bf75d2cbd0cc1bbb811686bb607a74a37ce46469efed04b4097b954cdc894cc73c37fdc6469efecb4ab066741d1559cce84677d538363db2a74a1ffca9c3966fa730eeca9d281df21cb37d539ee09394be3c0ef93ea9ce61dd953a58e7ecbfb49540a767bfc9be7b4e5512ef4cdf472e63db203a19d0147c249f4e947bfc872cccefaa7398f6ca9d2d5953116824e5ee2532156b41272f7197058e4b50464725a8233ed3b2e44267f11e3b15776854e337d09eed95c7694267f0daf715776854e5383acdf427bb6571da5f69099fc36bdc55dda15381d66fa13ddb2b8ed2b82d62133f85a66976b03c77ee847b4e7359077efdea74a552eb37d099fc2d334bb5854e7f74209bda7097e6b23afbf78f69d2954bacdf5312fcdf471a0ccb0dacfb2cad2ac15b3a31061efcebf47d63d6b5fbdf52cafded043c8e479747742337d539856528d1cf5a0acada31c84c956a08c8f6648ef24ae4264ab4ab0439bf155c8c8d2cfb19abeb504b4ac68965) (k 9 15 0xfe0aa109d38cdf4b2f7a503afe0a3f89d395576843b553d4139197bbe86d7b9ea52ca238d3de1bf65a823116955c95f82327b0d94f5f06cb06d99f8b4aae50464f61b29ebe37c6cb06d99f9c79ec360dd7c6f8d966644191a19f68213255a35bf5c8646967d84c9569560ac457dfae4323433ed044ab4ee596888facd6bf7bea7bdcc3c59aa0eacbd07598ec683a82b2b45fa3eb35bcebf7bea5387827b28bff3c247d614a3b1a0eacadab2e23eb06d7ef7d40386dca9c3ce2b21d611a0ea9d6e6235fb03e0866140f75f3cb37ec6341d595bb2f460daa999cd54cd622bf04eae4e6b464ee23bcb92d1906d54ccff65c82f72ab92c9920bdc8ee46793d5940d75725a320d966a999f8ab509f4734e0d2d4a7706af2e4b4645a557233360d966a999fecb812f72ab919025ee557233c9eaca71e33338ce47d08cefa33a70342a0ac8cc6d28c75c33d6735919395f837efa8363272f61e553d331a3dfed5f335b0b)))) (k 9 15 0x11d272040d4f847d5b89cb24a093e57e90cfd2494103ec7311829ec6c6f1b4af048203f72c08ba9e5ab9c018c60824996d3d7c3dfec0804294e67c2008c5a645b3cbdff213e7369ef83cb1ec6c09fdcb410a907dad1765b69cbdf39cf8100fd97784ee8098dc7cf7c099f3dabee95b4e76037cc69efbd83cb394f6afb785a7ef25b89dde74e232e7b13908347fd65b3bd1bc6fea5d0ec2774fc68d7da2ecb136f00bae8fa0e58fa7f4deb0907634df8de960fdfd86f0fcfbee1a95c8cec7502e0e6ad0cc29296de0cf7011bcfcae31fb1a95c8f5f90fc11b9d562491876156b12373f68a35af57dbbd226d6c1fb5c7df6b7d47f1bdf4118c4f7d3013ec696fed3b1d5f4217eab103f6dd1da87767b96ce95fbd918c4ddc3ffb6b851ed353edfcb74b392d7e7baeeb83e3fcbf6dfe5c828dffcf48f2fe0ced7209cf7f151d637944bbc2ef7f1dce7df90d4e77689dd08c2bcab61cfda7f4d9dc95acc2bf8c6f06361183137d084d9e58960d6ad625ef8a106ba3cf2d86d6be31b7398317299d5f0359dcbbf8c16f75ec63be0d11b3961be90bbca0db3f50f46efc0d956b7bfa1029ac426fc03cb2fc7c344fac759d897b28d41dc73f560d4770b86a3b1f0d54d6207ebda3786c46e628b367f2e40909ae813c4374e6197e0d7c9f7ce0d4a67d5593060e7bbe734de576fc79fe701848cf15631893b5afc1031392328f99d2f7ac39d1d7cf3a8fdc15a8f))) (br 126 (br 96 (k 10 16 0x34c26cce91992fee131993b5f2310e2783672403661d3175674bd8f93510a97793a557b0379d11b3fdaffbf08cc665e331d0be9c0708d384d44741953874bfdd2e3dffcab447bb959bd1988bc87603531f863e43153e9ce9331d922b85e53a9798649748bc4ba926a221d778e5a74e90ea74e7d7fde1e577b3748798626cd48cf08897573696c5719f25e4394e9cf07e72c5a74e8674e177b38719e9fed7c8c28d3d590e5bf9d1e0634209e21758a134a0c479cba601936f6611fca0113d2497e539616f45b750b7cbfe37f95de0d418f204cedc6ac08f3dbb33f41e10ede72748f1bc1c3d12dcfe4d87f088f87afb904f0f8c5caf4060fe15b8938b70ff2c846f72bdd2d11753c67eb8fe3f5f057cb9e52efb61132772e59703bda8703243177784faa128acbe5ce76f08ae9218bca9d0281bda2efd58fe1274e176a9986df622e9f9089bd3c258e66ae4cd33793a7e83a21bcd38a37a5062ef6bb3affbcd719807caef088183102e67bcb32299ab9e51e61492ef5b2628ccf5b00fb1777b4786ff6f76744a3119d7eaef21dec4e7b4d8059faf5f231b00804562314f547beae111756071c2af6397beac3d10bc63c5ed30111e1d45e6ab923fbcd307fe77c91c8d5a786033cc70c91e46031d0f20fd9740ab272314921b4fab4e4c0761d1e6ad0dfc43bf88c09a66b898d8f6ded31d21dc8cf7ea2fbc1807bf89f62678ddefea3870ed14ec53c19ee1da294dfe1d3d7e0865a63dfbce6a857d3d5da639aa13c9954465572cc70d1823e9729ef3257def4d55fe29d21b06fb284219dc34cfb0d8320fd2e415c34cfb238e1128d6c532dd3c4eb890e8d6c1b158baa28fd946e35fd3a7036c165da7476527b831bba717632c7976323106d8b72d51e8a61d5d3c6781452fe4ed7c8c0d9) (k 10 16 0x74b7ca20cb91456236c457fcb88c9e3de1f27c3b624522fbdbe3dc1a7eef4a6b065c748f9cc1a789d154b8afbdaef237f08a69bf1103feced41495f84f0e9425e177f8fc3bb79faa44f1ec567e55c51a6f716c88725d1e09fdc1064c1eb620d28f79ff11e6c47fb4f206198d2be317b8fa5089ca614a51897b4667f989045ea36c7fc27527944adda95ca3120a48cc69a47cff450ecfd65041933a4f466336c7fcc29261e4e9f0d1f008a835e904ec1bf83b79e908843fd20fcfb624f8cf6c4d7bf7383bbb0fb779aee75583b3d9f037f03e13f29041930de138c43b3c91e690ec62f7ed19ff8fd2c3d38e6f4a3072cde91e7b84e22e9f3ab074f9fc91faca3af9cebdcc4667233f71fc2519054847f291488123f4bab3da08cf5cf61a70d1e62088fe8b7eab1f263f96789988f3327c94ecbf394fcaf938e46b35dd9ae39fc9cd79883be4fda23e17e901b6641479a9fe1e3bbfd58f772df9c892cc8fe94fa904eb19d442ff027a3b20a3c92cc4f0f3601ecdc4fea453f9a304c47ebd38268fa300f1129e78e43cfd9802665ff1523379f5c57d1e674737988f4092547835613f12e941de484d4458ef6ca35a77a47c50cde904821234a3c3522f7e7737ab0e685cdece2426b15e8ec3d99d7f8f799d8a6211ec90973fbce6a25d5dbeccfc4f015a5cd75c2ef67ef14efac7c813663390a5c27f9f74a730311b17b38f78a6bb7d63e4c429276279628fa7064d9287e0fc188db3d3bd24235d5cbbf08de37949fa6c662046794437af4fda6a1ed86ce94e87f90bbc4c6a63d764fa72ec9e941ffb4a409ef663b49d38e66abb15fde94fc2503367612ff8c78c793104d209bb27f6904821234cda3e1c294e51c253eb2ca486b2c61e6c6b49e21ceb2c8562798a17d59adfcfc089419a6f63778316d3a3676852889c93a75d39d8699fc5339ccce4e82fe676a20c44f6ff9c260c6e9de89ebb1d3cc1b6f0b636ce9d1258529c8b2278dd7c0ad258793fb4f9655fce0c5be2cead9ad5d3a04733b119ef2745629ec2f4eb3892bbc6b94d7ecb5817f34c05eef78243655fa45752274bf9f106c5de2e81affbdbe30aef57c1bb29e37785625fcf1b260fc8e49d0ab0aeec9fe71e7930621767099620c7488c8494d718a769d362be3105de37ccce23f29bc213af2ee66711f94deb13dda27f937d764f4a9b0a8fb7)) (k 9 15 0x360c06d70d3f06da60d949ae2187f89cc1e3e919e0fa1dfb5e5bdea06bee7d00d5c721e7e0442fb435f70183e1d286a20fb8fc3e9c4b7f805cc315d4e1ac5d6539ce58b7439f9c810f34c87749c9efb7c4227bde25d74b5883f26ca4a09e9c51454c344f277b9c0b8de4c19a66f0fa76d9cc1fe36f0689d0f711cd3c3f35069427e998dbe28e6e473737e4525b76bcb7a0183f184aa0b9631242c2119a67bcb8db6729364f23e910e7335d708763c6aab7396e4720f1b418d39470e2798fd3828faf8791b319d830ec1ff207a6b370c35e31b1fbf1efe4f75dc872230afe1e757e0bc30fd5f0ed3cae1e34c6c7bc17e75ae0db65d92e2501f93565a4fc6d91e25d5cbf3cf9dd4108b4919ef3de08479f79b45d8460871b7823c6ae766bb8a49d40b83b06ead6087181e907e124794e27a1cfcec5dbd57c0f7ba789a518d3c634f21fdf5f6d8d660ec87d75b9f8d36b666999de8cda676e44780297a67704336f0bccd2f4db73e4304b85e6187c3c7fb5eac7b9ea579860d8fdf876a2021b35600a17138062836a419feb84b7ec21dfb8012906767e341f869cd5de8c7ca53f30a7c6359d1e019f8089757f239895ccafee0cefa47486f9457c6e9b6c0ac4b847ef2e45ff9d60d8ec5dee710d2f9c521bea0c9dee61d92fceb01bf3d9d86290daef0fb7df))))))))
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000080000000000000000000000000000 x.val → x.val = 115 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x7ff50000000000000000000000000 x.val → x.val = 102 ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 100 ∨ x.val = 105 ∨ x.val = 107 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true → (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) → r (Fin.ofNat 217 102) = false → r (Fin.ofNat 217 106) = false → r (Fin.ofNat 217 104) = false → r (Fin.ofNat 217 100) = false → r (Fin.ofNat 217 105) = false → r (Fin.ofNat 217 107) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h115 hmid h102 h106 h104 h100 h105 h107 h3 h15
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
    · change x = 115 at h
      subst x
      exact h115
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h | h
    · change x = 102 at h
      subst x
      exact h102
    · change x = 106 at h
      subst x
      exact h106
    · change x = 104 at h
      subst x
      exact h104
    · change x = 100 at h
      subst x
      exact h100
    · change x = 105 at h
      subst x
      exact h105
    · change x = 107 at h
      subst x
      exact h107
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

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := OMA.GreenFiniteCertificate.solved
