import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1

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
  let p0 := Nat.land x (tiles g 0x1901100000080031a20000000000000000000)
  let p1 := Nat.land x (tiles g 0x4360c0000000104948090200000000000000000)
  let p2 := Nat.land x (tiles g 0x2f3c041ec0450001140444f980000000000000000)
  let p3 := Nat.land x (tiles g 0xfaffbd08082200c3a00a2828210047ffffea8000000000)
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
  let base := (0x690068a07880686075e07790839067a0680064d065f064f074a074b0695069f083d075506840674074c0658075b07a50765078d0653073f07a10645065108a9076b0668068f068c0782076406570660065906620793065a06540685068b0687078e065c06670741075206760778068908a00691077e069d5e810683077706920690068a079e0686075651c70748067a0680064d065f064f089b50c40695069f07990796068406745f2706585a460744079a079c0653404807970645065107a308a70668068f068c0749076906570660065906620747065a06540685068b06870794065c0667083c076306760835068907980691075d069d074e0683074306920690068a07880686075e0779083e067a0680064d065f064f074a074b0695069f8722075506840674074c0658075b07a50765078d0653073f07a10645065108a8076b0668068f068c0782076406570660065906620793065a06540685068b0687078e065c06670741075206760778068967290691077e069d5e420683077706920690068a079e06860756083b0748067a0680064d065f064f5ea350430695069f07990796068406740850065808460744079a079c0653400207970645065107a387650668068f068c0749076906570660065906620747065a06540685068b06870794065c066708a40763067659c3068907980691075d069d074e068307430692 >>> (16*(word &&& 255))) &&& 65535
  if base < 16384 then base else
    let tag := base-16384
    let j := (tag >>> 4) + ((word >>> 8) &&& ((1 <<< (tag &&& 15))-1))
    (0xb3009400aaf09400cb809400aaf09400b3009400aaf09400dc509400aaf09400b3009400aaf09400cb809400aaf09400b3009400aaf09400d1d09400aaf094009370a2d09370a380a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a360975110a09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750fcb09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a360975101109750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750fcb09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a360975110909750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750fcb09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a360975101109750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750fcb09750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750d2209750a3609750b2909750a3609750c2c09750a3609750b2909750a3609750e1e09750a3609750b2909750a3609750c2c0975093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0e0f093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0dba093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0f18093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0dba093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0e0f093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0dba093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0fd0093a0ab4093a0bb6093a0ab4093a0c23093a0ab4093a0bb6093a0ab4093a0dba093a0ab4093a0bb60ab509ad0bbf09ad0ab509ad0bb209ad09a2093109ab0aac09ab0a2b0d2009ae0ab709ae0d1a09ae0ab709ae0d1709ae0ab709ae0c1f09ae0ab709ae0d1b09ae0ab709ae0d1509ae0ab709ae0ec009ae0ab709ae0c1f09ae0ab709ae0d2009ae0ab709ae0d1a09ae0ab709ae0d1709ae0ab709ae0c1f09ae0ab709ae0d1b09ae0ab709ae0d1509ae0ab709ae0e7d09ae0ab709ae0c1f09ae0ab709ae09420bb909420a2e09420bbb09420a2e0c28097f0a27097f0eca097f0a27097f0dc3097f0a27097f0cc9097f0a27097f0c28097f0a27097f0dc4097f0a27097f0fcf097f0a27097f0cc9097f0a27097f0c28097f0a27097f0e26097f0a27097f0dc3097f0a27097f0cc9097f0a27097f0c28097f0a27097f0dc4097f0a27097f0ed3097f0a27097f0cc9097f0a27097f0c28097f0a27097f0eca097f0a27097f0dc3097f0a27097f0cc9097f0a27097f0c28097f0a27097f0dc4097f0a27097f0fc6097f0a27097f0cc9097f0a27097f0c28097f0a27097f0e26097f0a27097f0dc3097f0a27097f0cc9097f0a27097f0c28097f0a27097f0dc4097f0a27097f0ed3097f0a27097f0cc9097f0a27097f0bbe09b30bbd09b30cbc09b30b2109b30bbe09b30bbd09b30c2409b30b2109b30bc109330a2509330bb009330a2509330b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0f16092f0e81092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0ed1092f107b092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f10d6092f0e81092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0ed1092f1012092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0f16092f0e81092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0ed1092f1013092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f10c8092f0e81092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0ed1092f1010092f0b32092f0b2a092f0cc2092f0c19092f0b32092f0b2a092f0d1c092f0dc7092f09b10a3409b10aaa >>> (16*j)) &&& 65535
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000000000080400000000000000000000000000,0x2a827f040000000000000000000000000) :=
 (br 93 (br 91 (k 10 16 0x5b84acd0f0379ccd86ee5f1097b7ce33132cf9c29261512b9db012b77694378cbb2079c81a8788e39a1b6cb6fa151be076685bf023cfdb7dde5f96f8e693f334a2cdb0bfb61e5ffdb716c58b73e8b7ddeecde3371930be76dfce37dd940e8f6c662fdbb2143959b603ce6fe2c1da50f22c8451b634bf63c4352fda57c5fafa11f6db8886fc690d652efe09bc4acde25b6692ed0db6ec8b36db77926cd00a641b2d092699b7c5d81b6d6e593b2c8ddf7e2d966fd7c6a170fb92ee206c563cbe0db61463c1b14be0215696a379d8907c98156cfab696c80b540a378ed16a1e9f062265c1a0b3e3cdce4264bf3b1349f75e773b7bc09971282cf92e2a0b6ec812ecb276143127779a68964483e146f19661168c98b324cf3851cc9ce08ea3137e7015986e862a5126b7ce3eef0e654edf1f71a38bccb41df14f2c044e6231050261a10e38c585dc3e7cdbf38863b7a1132e6f5bb34f74a1b87569c7334d50879ee424bf46fd2716f42711f0856f89677fb8d16e1aa0e69289c3e34b6bf5f0b9ffc7ba7f78cd0f7d379bde636d9bc8b132e2c92f571c13fc9437cde222cb61fde3497689434da970488fc12dd7df4471b6f3cb749ad2ddb41dc3df57c36dd971762e612cafd08976273ad5d954e72aeabbcf39cfee7637f160cd0d90871c21e737bfb717ec40f18df96c589ca815e7bf39cd44ed3f6c851dd9e05ffbea2e7c4ffd03e2f68855622f9c2cadf9e9120beecb9ceda458510bed910bebbb3de1f6b7639a0555b342797fcd42abce7e05c784ffc35e7971606a2556754c8de752cccad015e7b2e633154eee59557cc1ac5121ad5e79ee0decf393df9f35fcb43c7199e67c580dc783ebbce87c4b7149e74316d6fc5dce75b8432d6f8e781b6cfa545be7438bbf4e2ac798adbcf16f4909ce39c5ed2dbbf12ddf56efea8b7165a272ac5873e7b7c6d4712e8ec779f566a12ffaaa70aa5b9985cb6e5f8d4bf1a15091417e86a049d4f73be236dd9097c7cf132dd9733c61a93f8dd86a07c5a51646bfc02b2d2598bf51618f2d9f924be7b62fffa2cbf3bdb1f39d0d64a3ee377f9) (br 147 (br 95 (k 8 14 0x6b99e53e16b9b183cbef1cedc5fe20045f8e68bf02b233f197ebe67bb17e66e09ae0ffa9bec6ef33edfe8be05cdc17865e9409c1304ac91d1249f07fd4c6823fb8a037f83e91dc075a8ee66a3f00fdb9cb8b80704c31abc77e788c75f39ce789259072cfd8d165f61e94a82e25fe39476f6c79d2172539d124681bc1790ae300d198c779a23791ba4c64a1a2e0d255e0d0ae3379ca31180f778f480f4abc9771170320ff2765149ae349549f650e21912af389c9aeef9d88d7e273545f6bab8bcbf635f31b827937cd1f7cb197c6b8caefaf4a1affccf47c467a37273b83e46c58b) (br 107 (k 8 15 0x11db8c7bdc8cb9c5263550d1837c85e9463bda7e37fef0cf0d8cff1aec467ff4fce3127862885fff5c33f1ffbed399ee6a85d3ed3e306f9027186ffb3c45e23c719ebd2954020ceba5364e714af3a2f638edd089c235f1ca07f711af1bbc255e476ff43823af90daf01dae67ee1b6b9cfeec1211a0c67d18e5ce27a8fbaf85e053e94f27903d8ff711bcf32d53dc9c67fb9397d518978dc379ce72f2787a22f790693fdec8f26bb9fdc4e0e37ff10dbe81ae507f3ff21b571c9dc753979c6f939df46d3951188f346b87a5b7b616a70b432dec474cd4711cbe5f1303fe3d75e76dc1bdd3cb33742fee9b0cca6c7e618a50cce98e337318329493372a55fce13891928d7c1d7c91e6c38b) (k 10 18 0x6106bc7344ac36f86a5ba2f3748b5df1a8b737189abbf99ce23a013da2c45e3c8f7cb83c2dcdd6b1c74203d2e040fb65b633d4538f480fb29cc21a8cfe4e81bb1f1bd508f275c4d435b6ee217145bd4b76f5bf8f0eb7bd40ad01e97b67a82eb635de0be2ef36f8bb86a45e318dc62f486be4ec4dd800ffa98d0ec3749a8378cee078d8106a7837ca10c103fb993148ca29c383e9fbbc4a079a4d41727e77a7eeff5148d20e8bbc5247e62dcc76793fe90d6ddea843bfec6292132488d759b16740d34bc82e3cf4c641b14fe460e84423635d3e0e2e232f34523d3f779a4941de9fbbfd403e916c5228f65a8dc8a48fc8be0ba977172e34e68f2b7d26a6485faa03a2ff11bde90e91537ea9b8b2c8b7d38cfe637fb20f021d5a43af2a3135fc637fb20e6935799925a9fc6e9d7024d4d1f50ccea4e34fd7cf24fff8d8a87881a0d86753d433818de1e0bd979e538217655c13fba8b94eb924b81ff50d25cdc970d86753be51c916efe1e05e1ef395931c9be795084fc1231dc9f2ae1143d67dc8e7e6c42361bbd4c2272f957c73d4c77ab0403ef7d1203adf2af4ce079c626b2f2068ce4fe3ef08d82d5ca9d40d092378dc73f878344ff5b33fd26480c0ff900d92e5f7e080cc87797fd272a5c5f0f7d17776f3c233be1b864547b6347d360dd208cead32e69119d4ea1cf08c77e32756d08337b4211d44ee9fb6371c6634cb99fd0ccd5288c5a483f8ca935c8c1c46fe1aa9313a50e231bc766871863d08538fecb854f19ca6a744f89049a92db76041038ffc4b99b3fea512e77f77804026fc7b2597289e9f9b3fe9cfb7ea1fddacdb0a5d835f23787efb4618f7c778e1ae7e342b6740f6231bdf8e871b3b705d3aa40cdb09703d75a13f393f06a33a4b86d193f3bb79ee4b646212de9cf04634488d9e871c1d427f678c63cce0ca07527bdb77bc4fddf635d1aeba5be47211b8b2e348d8935c6db27e4ac6cfcc59549c0f19ff0a1f7e309d49cf8a311df7af3b3e281effaf3f0681bff3ccf025c1aaf8f8f1e4fdf66787baae371cc7f54618e33fc7dd955071d96f8d8814239c858884ccb51ed8aacfe28949f2518bb54c0fd57f9feb86343bf1e691bdf685a699c42d2752abfb827283cfd1c5812843369c709ec12087e7fea2df72a1155ff7e93305bea51f0c6721cfcd8d1165be370e7e6bbb4b6c9f93f00f0e4fc0747a51dffeec3aa8706f7c63d39e84d78af))) (br 99 (k 10 16 0x33ddc9849eb94e3233fa4d2db86bbb9314a78b037ae1ba923c63449aedfd16946bc588ff8dde24d282b55af1624d17ce45bb5a0a9d93c5e78fafe55d6cff508abdaeac5f91ad19d9e4ee84f3fc7abbbcfd0d6a544635e250dd7af17bc14476b64d2823aae42893b95b163f8d7ffad9fea06fda96b3e2fc89970b5d8deb430c9ef4bacf512c9807fe2dfbbf3c28c59f6b4fbcf790e476975873e14abc28c37396b3c2923516beb8b35a1fd0957b3cb7fef973198e45e3760db0be98ec7ff79be2c696f9a37e1379b31eb37853bd9f26ed2ed9f128da3495d8e73cd2edb8e431df3c59aeaa6bcb9ae4fd1c8c0fd44bc9225e1b9fe63bda00d1fd4019de13bf8e977af08ed269c71a3c9dd1c63eb86f68d5e06cc99289b343a8de7037c37bc6ed77647acfc2a241a7acfc265c51690322f68e71a03faa2ed4b71dc0fea8baa7a8e7c74b2613d44bcec39f5cd35c73f51b6407cfc0797c928e44d648ced7c765f4a252ecb2e45fcc6bc3da3778248c21ebb9de6734bb68d22f37ceb3590d64994b29722de6dba4fe39924bfae7e090061355c390319da99e4e4fe1f2487355d7cf2722fcfc2ade2cad6d4f68d1cbce6a389fa39ff4b588eb652fb911fca317c6fc7378d2fcfc720ff9122df5137cb8943a895ff34263928680786aea88ba924bfca3b9757f043e81bb8bafbee192491caf8692ef03c5ffa255f6e03455def54da974f16ef3ed89716e5c9fb5aff52a9388b0797d527fe2fdbcf22f1a317cd68c1b5ecf3088e5cb5555faed8d68e2d29acbd16021792ae6f05faf083f9e4ed91668a2d1e31af789edcdffc07a65dc7f97d76d7dd89fbe62d37c6007f64f772d18e59efbbe399024f4977c0f1cf98a2b527ef9f3008a91818544e3e31194916c3dff9c07d578be2fa9237572b493285f7ad57f5267e3bec64abc3652df5d13fc72fdb0bf56287fcc7faa20b94b72f55c90e414b8ce3cc978a1e273d08c259d2c7b432af4ce2fa93a412873c776d2f8eeda05d88219d6a63867aa03bf87397b7845bb517cf32f543f5e6f1) (br 138 (br 107 (k 8 14 0x43aa2d85b229611bde4c80f93029cc83a5ef5f085ad17bc039b0c13db61ef1a8c0dc1d7c84b29412f2485b2dfe49901f26213301f5ef5f4714429359550ee193925cef1922c8c46147b42a2b2055bd510adc0f398b638caa1cdb9314a58d9b51ef1a358de89094390d522d8a55e1dce6a98a2c5e395573d806535f168c4a313551bbfdc4c9dd7d6c5ea466852593848e36bf1477520e53c8d7c3403228ce45cf4bc684461a079ce6db930285e990b644ca365bb211c0d650dddc8cdb6334be4a896f65af22f915ba9c8cfcff3c89352073166a886e7dafad0318b361c5a7) (k 10 17 0xd324bb2333cfeb717c58919fbd188b923614d4521a8d752bc53efbc4f08faf6926b8ca23e899e6b16691b0d6586ed62fd2a449af2a14d2e1ca435865c3850a40d6eaad7be493e6183bf8235ef5f43a3c61a8f39f14fe6fa1d785faf087bc96913fc3248f3438d7a1f0890a2f1a809d70a7befc2ec6b92427b5f2610ce35b051649de8fd4b7dac466cd637a2138a57d9259eab392d6170a5129ac8e2d7716231b984d42e683d758642803ebbcdfe45aef2d7c8147ad566598c15688c873ffc537b820d53c1ae3fb0319bac73cf366f4649a299b2c5147eba422f682ad3d73d3829de4211d48ab5c2a6c291e3057090984875c8c5993369442764137b0bf8cf68c5f28e614a2d509ef13e4d1faaf33cd6dd17a6517c3b2052beca59305f65289c23b5a5afb51148a6d0f4796a4352193febd9f3ea28721722a2d3b8064a2438194c026d7c98bcd24b295ef60aaf3764281bf6a0a22aa93b9cf3f992d31324c15e4f525bb7206b62c0dc613f59ae58532f86ad464b10e788592368c961bcff31423d67acb17c873c2caa3d4eb0a6b462b55997f31d90f0748f63661764250e428c46492ec873cc2290a4b6177ea0ce8926172357ef132e4584abf5825e4cc40af05fea4ac726ee079a791fa92d2b1c9ad0a35fccc69a3d51c5690470a2d49ad2c3a3c62323faafde7a80bb7484cbb850542ed1c98532165a7017188fea00cfc14038d2afb23d428348c948a024623db8c235f0f34f79f50ab4de6fc62fbd42bb9fd6e277af916ab42835c60d89adf7873e44c854f665916b718916432614fe63dfed7c896140a1f8864c4af5ff644b010a5ba31abd47ac646ef5e16ef3d447bfc80dde8cdfe628dfa216efa1c0adfc39e447bffafd625987dad62b51f6b5cf3ed6bb0552bd49614b73d42e91ae2a14059f8975c57696f9e053699c9ade5a7129f6fe158c1b0a2505f597029530190bae2bb57d912daeab81ef636fac309fed6b1a630a25d6b55cf6368e28b32d9e01ecad0da2c8bcf2ccb2d97330efd4376e911bec6d165a0d42bd4c2471acc461ac6291a827d42985ded5e6b9445148735ca21fdb9b61fbef9f0358578f751499dc0447032edce788c4f23cf0f3f500a95e1abd4730f16511dac3e280f034e01bd7dc67fa9eaa57bb850280bb4760b2c720a9e9c0543f0a50d055f64996d26428532260ff50dd63d75a18d1f5479619850be8f2d9e0a6be1bae28d7eab20a17ca6cf4b47a42abb351189e8fea11da26dc30c19c8ea46af0da3619b4461bae732a80d473c026031e70e580fe4c6093dcddfdf799a01be16ced11c1a47b32c59238061fa911e1af00806b596015e4fc174eb1198f68a3e7fa88cd66127d9238d1a73f34a85e8a9e1a29fea35461abb0cc6730e486636f74f471bbfcdb)) (br 135 (br 107 (k 10 16 0xdbdc01365b0f1c86f93affe0a2758630f325bf2d18ff140dcca3c70973aa386397f232328a5d1cff90e4b7f37a5a397378a64d3d789388d98837d2f04c36ec62367631f804037b13788ce71288ed8266fe66785bbbf30f6f981aa8b62a750df07f9c42a9e1efe73f85388b0fc5bf05864393fdc0f051e761df3e28f1c02458e51675f208f1c9f92299e62f9c7f930a2071673a5f14f0f345d0087e26538638efb275e0aa7139c589757f38bdc456aa781e03fdd3c0f64bd81e3adb8c7970489cb3749c75e57f8ccf320cf79b16f32c47b715b87e399e2df9901cea7ba581e3af4694933b2298f118707d6539e2850e45db2143dac8ab9923389f2e4cd72792fec07c8703ec89e3841ef7a380990fc5bf0873c423b105de9fee7d9ece086d6511fe3b916f8e38f8544090fe5cc77855cce977df14987a35f1389ff8c3ee4fd19fcf72992bd80e4700fef545f0c0fb13dedf3a799e862993cb7cef09fe49473cfc52f623bbe64c33aef13c2950b68cb69e4bce14c957802d54fb6252db9d3d88f639a796fff72c8c44f0fb6fb19ee7d74b31cf657fa7e2713d83e9e63954246d3d789e5a078960ef69ff81e0793f89550c0a3931a1f6ba9cfb0f9742a6fe4135e1a94a85d7b9c92d9175fea8ba0d0f2ab91ec8caa63da6fd8559e97fd384e33808bdfe58940f4fcec7888a8c023107c6fa78ec9ef98dca617c346e3eb79cfe392a14c0e2a9e0dc67335ae2bce45cf00e5bda705408f6e23d81298c738fdbda700b91883fceaa9ebe4c07e1dfb5e371f6937b3bc7188621f9de38dd6807e90f8ebc620f374b6e7d98848bc3c315e371786717cb048bc3cebd9f66212639787a3819ae3a2705f8a9dae1f26271d23fd8be155e371fe71edf61f03f1239c75787dbc5e3) (br 101 (k 9 15 0xde95f06b9a0ce59411be47b50e38dbebe8cb27937ff2ccfcb81e554f335ebfce8e3541a03e8720e6f90d46e693a2a9be6e34135245e2dce87a7c2fc7b668b343a97e3f1258d9eb142dfa853d78a73888cf137ee3dc6f1c957a780ba2cd0ea715b5f8fe46f96238798e4abcc7368c45de8b3cfa88d8c634e5e36669d43ce8f5f33e02b3744be1b8bedf2de5e3e39eea7a8dadf075c66329263370f3a3d7ccf815ea5fb6827f318e5f47e1f1a79fd42a9d45f0ed9ce862d8dabc7dc55707e3929bc2de393c6befc46ff116e460827fb1af607a5e2638756c338dde8c459d079c577f483a8374d57f524255e551d52c3fe7c71cfc93590de0e5923cb5e790a6b9641d0cd8fe434fdeb21aa2fcbccdefe27a33be69e505f2e76c0f767f8a460dbf3ea4308d8dcd58b3190c0873ab4d5463dff16582b7e77cb8e72fe564835c78debc87e549fde6d8e543de8cea11ad9d4d73fdbefb2749d24d0c66bcd16a8770fd124dec07eb96658bb8f0c1376fc84116d834ce1e2a6c7bd96f1c10632ba4af078f6e71b3ffe7f0d71e63c1ab05be7f1437ae978cfe0f18ffd3c695e139d61cb80f86961d74b96d40f6f7f1a8f889) (br 89 (k 10 18 0x8b1fda68705575fc7569eff100fe2df845bef909aad0e47f2339df76090a9af17e43abcbf852c8a3bc36f2fe17e61e6df4bd737a33c927649977c3be3cdfde0a265cf207c9f87f98b18ad90c8b513d89de3bfa5ca153a9bc3e69369e4fdbff853a7286a5af3232924305f98c783fcbf9a48b5275c6bc98836d67dc7b3ecaa39f896d3df08e2e181d9fff34b951e39540ff2144f13891c7f1afdf057be25b71df1937926de68b4a65cb8fc40ef9f985e76634fe930771dd809afb873e1b3f3edd93f074947a5ed8ae3e10947a298e2401b155f71b4f143cfc49a7808043f1d1f1344d18b38d0e04f7c688184c3764b292715b032ab83c483473fd9e3ef1981e4f87ce41f3f01f3e7b8dc7c24fad92ce40467273f19b796cd74bb32b8ffeca524c9e763f84b33fdb9ce0f818c1c201ffb61422b30ead818c7e1ed29c8289f5b661ec481e3ffb25509f8df7393eb83e140c39fe5207c5ad24524f8412279fc641d4480bc7e06019646f966df9fdb3a30472fe24ff3e11a722cc7e1e4f82db972cad89c741bf65822cad44a7ce759b78f0e4827bc7fecfc85d07cfc3b8f176d8088bc796a1e35e2c9eaf916a3bc7e03ce658371eb6c53c7200e2487a31c87b3a530ee5a7ffc7d469799ca9663829a5a51ef3122d49ce7936bf7d8e25459393fc72284d0fc1524464a7df0445e09d4c6bf043051860a35d4d873ec56646f8e311893fd84ff64fb5189fdf69caf7c34793b0f2c28180369a1c552920e3a9ce066fd38e019afa4b52d953cbef9a44eb59617e60189c9afe0381c1308fe60ae389fbe06a9803937711c60b7b5fbe77d284697e61e08b54ea6ef9d4462a6f2333215013651e5d467e78e149de8e49bcb7acf7c140c01949df2c11efc777c17489970a663f2dec877ca65a35de5bd905031fc3553bc1aef8b06bbd66dfe67044a2324e4b3237c70577c0cef828754b6998fc3a998e95df03f9f104bbe63f1dfd2ae062dd743497e61e2d24a9b9789ceab173f394462b4386c467e7a445974ea69903d94797519f981e3862ffc43197bd67be3ca2d6f09aaa3847ea1d48a806b7961449d0930a1b92899c5be068ca698f23d26bad4b7ef943a5f9ef00ff331f260ab7b3c3921d2e25f78a3c4b92eb57b79de2d51e2c90f6f0993c48c39f6b72df826e00d286862048f8230e454be0aea7439f64f250c1a67d2ae304934a4677fcfbe1edbf1e1d63d2e0470eb2a7e8f1c63b471e1a810bc59e3) (k 10 16 0x121a81b97896e12257df16624f7999ce2df93f72ca7e2ee7296f879ca13fc74e07c4b28b39f781b148c49fd6eb3c59ad37917e497310d4db9462b7459678b3e70c4a9996eb36fa73a127bddc59de378a3c9e256802c100a5334a8037f591be6670ae3cc96fbd69ceaab21a939667ea496415c7aa241bc70acc8dc0ddf8807f98b06a1e14a70f92d9b70d43531e71ba996096a2ccce6be47f018c44e3e9de34810c71c3518e6627d836ca72bc4e9d47bf14f873269f4bbcc0df725ffbcdb1e6b6c63d7f8dea71e90a6ca721bd40db64ab88b13facfdc7479eb3fe4e8e29cb6b2dfee38e8f0c13b3fe5dcc77a9fc9fe77b81b8ef59fbcc3a9f02b41e60e35e24bbe6c97280ed8f7b67bc9b7806c664ce0dbf72df900c7d81d935d6edd3f17712ee399c2cfb9ae9f8a7f1d69ae71fe1e6d7c6458df22dedf3cdb4e7665d8e49f0cd057455393e4fe3c1a8d9f9ee0d3b5d4fdbfe0eead5ed914543980ceb6d3f90278998be2a9c63f89ae313e7cceb9a14fd43462158b1ba0659666b8c00f5c6e0d7af2a922332e6367321a9ba9ea35c245e3e7132464ddcb540ae3c71abd7741af53fa2f1cb9d7c9848bc664b09866423a78b2c1f24fff9d6d87fc919a6e06a48346a01bf9b9d548be389ce3a7bc85db38caa70dcbef50dcbf927f378ae32f9ffd7e67914ff0aa79c80fc6f3162cbfa92c954ea48466d948a812a4571fccc66e0dfcc696fd4eba4e9ca3d67e7a89389eb947fcf48598a37cf77984eb237dff9d98e23abe07fee1518a4dec8e9e35c07349f8dfe7f1ff9cffa4e8553f9524f722dff49fe7e7a8f3eb3f8a4f813c825c7186953aad24d6c371a9d86a75144ee653899b601b883e72553a7837c531a927ee1500f8932cd3e30e4a899d7455d2ca91ea24f503198d666df9770a01e0687ea25c350f0306b361c581f6e0e9af2e0608b0362ccf597e722d6eec27f50483e2fcad048354e3912cc79e75bbfcf89d2613a7807e6dbb9858cb70d40cea5bbf9f30acc81a73d56effa4e853f846be1bce4c97c0c5aff17d32064531e71227f846a1a8c66a75f25be93a77cf28b2e620a03f136e2f8d462279d98148e13fdc946a06294798e0aee47e739dee7baf86c3b7bcb7498296e7439ef93e15983377ef93ea20b6c7cc51050306f06d85b5fc2cfdcf51501e06138260907bd96dc90c6a2de38d9f8f50f767b81ef61a89dec3f3e17f80a9733123993817fcf87711c6fe38c7bf854e7ab9049adbf3645972090f16d7ccd0de0fb80ff53309464f8b7ea350f0df21fc49a8fe4a6aa67a8f17cb237be07bdc8dc13dd7cf718a71b0c0f06f903d1facfc336d79c0def8b75f1ae681a7539c31dfe7434f4e3358868879a33643af86e118a7fb90c3489cd350d2258faff13435c21be5d85f4e3b689eaf6139eddf3a7845d1f50dfe1a86f90a2f8d5ee4ef211e682bdb440636a9ec396bf31abcde411fb77ed7c346aef9c3b121da7fb0dfe311d0d4fe0f4f6f86a4ff76f8f8cb)))) (br 126 (br 134 (k 9 16 0x3aef7d823a8f4a391a68e303618e75da4b04fe23c6ba08f9d2b18e4bafe305fe491c93e871accf5238c16f467f1a07d341f4f23e33519e5a9c5a2367d57211c94ed783b19c140dfd6da806866bb041ac7177805b55a35ed4fe9d7b306b8c3faffd4d8ccdcce3f8d66aa7ae0ce0a431b2c1f35f7837fa909bbcaae519d1219bfc72018494cfefb5e06e6e9963918d83f68ce88bf6336593f8bfd380de71dd711b1ff613d186b6d5d331b8f1f0362b345e668d84c9dcd51f7c7e345182b34ec0c2294fec1ae7ac39aeb361863e5ccd33d5d19e606eb8b56d788739767e9c0dc55e396bebaa08a375f799a798d628f28c50e7af5ca6a8a436478a05cd4fb4290b7fc566a73ec5ed6c7b9aa633041b177cb86a1286b044a1aba05cdd703582cd334d6c10359ba48e24a66686b3f732c1acfcd71a6b0a05cd52743c46305d845511debef0cffa704852c12ebb07d19d4a19a71ad826b5d333b8c1b4e29233a0da7119d0df07e611849d1d8da7879b7e02f924671b2490a25d80a8c4776154671b7624d43053c5e3e4b13f1f5ed68fea105c80a740abd9f545e3acf1da947f38d283ac2fda6b668e3b0c90b321d82b9ed3a4373cb016ab9cc7a3af678479f915075c9233ea814cf9c8e6a1db58f83c476b10e090493b3dd0429b4bce723cb6bd7d11a27849188e6c0a96d6bf410d91dde6db) (br 149 (k 10 16 0x270f00fb75f2907d19d1f6132e23bfb873345fb70f0d449d3ee7d68343a977673becc4762476179d0921e73836879f47048743ff93f6e1d1a48cedb8ec3b132e233b573c66869ce77871792ec4ec367c0fcfcfb695f2871a0df9da7343f5b903eb4b73a0fa87122598ad569ce032ccf2ca7f9d9f1ae2d4f2e35f49afacd29d57684f2cd12f525f3871a8a457451c2bac2dd89af33cb1827b520d2a5fd2743c2894d268a87d614bdd4328d41afb0fe8bb09a51036e8e777ae17b9dd81ba687132e249471fdd889b0452e1c246535d8a3af05e8cc51cd12f988e1d19d45fe5761887ebe706834d68da25f6088c9fe888d7d8e93a4fda42d8a2885bfb796d579a3134703659ca968e2317f943596ec3ba79c3abedb4e617f49dd73e2513c682f3a7b02989a57b0edd46234bc39ce3a73ad0680d780b8e235e1b43834d4486b9de717eb9f67bc143ff551a0957d5b7e7e2dfaa350751a5e887de8b340d553957dc17d19e6d7030be8f943e79add473cb2f9dd9bdae3a72335f60618a8b5c779dec727de698f0a7dbbfe1edbe8706550fb4e72706b91799af3b5cf17dae76ae925c9f0a1a2f17818dfae4e6b9de77b0e46841965f63c2ff39c230bb6ab3e212e0fd19ae1985f98ecdf9cd6d105358e43f11adf5ce0e8bb5f262d2292e04ff8d17f7633544b51c0c23e68ed9a0bfc66a3fdf3a702a1e2fbb4b99f388c470a5d11f34cd396e0a5ba350e03dde8af3a3d8ef9dac0f5bae896eff9fd3f05a1c47a2331db584761d989ccf83f363e6837763d817fb30dd175afb1bf) (br 139 (k 10 16 0x2ca2d60b9c1ba4965ed60f96a9e6b5f3bc384a1a2fe3cb25c34970dd2379e2a609289eb08e19678528e1a33b1d7db11c191ad1cbe3389497f59f86ca29f8eca60e3cf8b4c7961ed9875330cec736bc7f4355379e2443366397a516fa3b59ce8b2e7bb15fbf188245fbf930adb3d823dbc9691ec066386f3b36796c1b13d631ed98f3e2a9b23895e68b3c6645d6bf7fbc1211cd67d7eb45d1ced6bacca13d822a2eaf8644ff0e23bd9a4353329821f867438d57a7ef18f3e3d982250de59f92f7ffc2fe51697b047ce8505d27cf16d2815ad7efc31bf7be70bd347b28935af8be2ffb2f0e2f4ba687ed8cf2f86052fe717f5cf813a204e8e792e0a4be702fbafdfef134df3e67814c57efd680abe4a1a17cbed88ee73509a0cdb13d88d4eea76507c1a5d06829a98cfd3e17e191c5f0a06ae934035fcfb6b29cada0a23bfef3fad1fd7c96fc0d4925fe88aba591355355e2d8ab96dcc4f0d4b9af38b635ea3fdb5fd2c10cfd13619cb6144d1a24ebb067692fcda8701f1c765a3bcf3502932691466429d0cd6c4ed2742cb051b715a7586c1d8e85b60625dd8d89cf00ceccdac430fd881fb5a19bbf5f1aed9ad98e8bcc5cb99c27d1d78bce762b45f9e1f9ac745f6ed4e1c5fb6436b9f97f51d84f8fd239f58b44b301579b73c5fd76cb63df0e73aaa1893a35c836be2197a533d7e76be0a2c57faa78c45f0a7a84afb57d8e72d2f967396bae29ac77cfae3431866b81aa80d7306ebeb17d58a1ec6837d401eb67afe90e70d57dc557996afc67af835e65ba4abee1a3ea9e3d8d5f9eeb6922f25cdb1c3dcfdc39ceba3fbd9d96cba1b6b8b9478c7eff65d104f4f751f31e4fde13f7fb2d0e341a0cec7358da1cc96bd1f51d9acec68b6eccc6086e945972d87d6a5abd9aca6157e2633c4863c998f6d283ae763ea9e16f7e3c55288ead779da79a2f6343b24c67970c9772cd3ac4f7ec47634fb499b5f54c2f123d863f57ca3decb3f21b3c48d007cfc77a9bc1ffeaa368733d92362f0d77a24c828ec24ce59a73d7f9468b58ce6b67afdec09233693e7ad7c7b0491a1466d218fcc35a75e3e6f1) (k 10 18 0xb6a1dc93e140a0f894a0f92cdea44f6c485de0b1cb71237eb97ea40f6fb60eeb97ea4df6fbe02b7572cbd14a4f8c4e8743b3f24fa96e07e97e735760c568ecfc47cd31c1f9f84e620ff3cfed823f0fcf106fcb64e2fe9c7cde26b2f0d875459fa518f3e63a3847bb28d79607ebe7699f8dde25b5863f30da7bf16cde7e698f2399a15a1f1d9e2d83d6519e3eb02fa924ce7b120756af07baebd73d240934397cdcfc6b93ec2ff5d2d6fe6259f92cab6f3c3c3a0ca6ebae6c5fdb2a8bb2fae38aca5b3acb625f8137e4bcf335687873bf365fbbe3ef8cb629c17f8fd81f6e388eeb2c6c5a4b5bcf0f13a4124b9b6243a2df4904f7c5bde1d35c6fdfa5e8a50278fa8ba48cfb7248912fdf6791f44d57bb03abd1d8e2d8a539d4c798f4bc7149be90f743904cf378b9a4b0821ea43536887cfd28b466bcd25271c78cda67e0eb05bedeb89fb1fc4c7b63e2f6b9481f6cd8d38afc0936cd73956e75ab829db07d6e75baaca0e81335b57165c7f9932358717f322d678eaca4b1d61d38cfb61b1747d8fe2679ece7377f14678d5be95f0bfc2d722fa7c28821f4a08f7ee441e267afc2e681ae8ef379ce7c5e39e7db31cbe3452afbf762d89fdbe211d79c56f3dc8d0b7c73c737f9a2d29157680c7239df9f6c11ed988796ee6fc0f06eb97f8bbe0831777e5b078533c4e311bf7ee40dd719b11cf3c9f03f06f3db5e25bfde6b8341a153ad03ef576051da7c3f34cf6399e825b2fb1e1439e789cc6597cfc6f1ffee3e66dacf7471f64f3f4a17cf9ee2fa1d28d73e19ebe67a4d73e738db4bdeecb3f0d8bfdd1c6ef00f9f8f93f436b9f0e92976512dad7cced9ee967e349663af8f6826b4b47f9bc4352f693d4124d1afb0c7dc5afa86af7d863ee964939cd471d39b2c0f1d03ccd2f3b7e430ca0714658d5a5efbd4831ffc4bf077ff1fb17fee31048dd3bd7dd8756ccd47e17f787caa9f834bfbc1f6e28be2fa8896b7cf9e5b4be20792c66a92a7f9d4e078ab9e3397bcb66d5fc506cbe3ee16ceb5e393f5b358ece9b7b8d38837c56f3dacde1d9b6eff3abfa4351af1ced28556ca1c7dee12357854f)))) (br 132 (br 139 (k 10 18 0x12af0babf2625b70683baf1b17c3f3eddd89e5d358786a1a2faebb89f3a23a7c0920f4f77359756a6b4f1f027d5714c0ccddc03f157299dc0ca79d5ff50bfac67af83f9c18f9355ac689cba4f5f3a3946d7c4f3246dcac38d01e27092bf325eee54285fbf21807f990d2d451497e72182e95fd62f88f9e19807ce01e95fd7ea6b99f54bf678fd4c28cc06e769971bd6be0339e4ffe34af836fd9f0ca87be7e67007311b5fd6091a9ca36bf9e1fdbb90c30cd10a61c71a0d4302e3e699e6a6789e068619f8f1a0faa1cd3cc21face524963af35b453c33aad6347fd7c9f62730b97dc30e6fe9c15d14f0a3b03fabe1c71fc69ac6f473c730cacf0ed741e1f866893f4f0d724cfd843f339acb7c2d1c74a0730ba29e610f1a29e94c7176d40a729dd9a78ffa90dace0867cf1843efc278d0a0c933da3fab848125a20f25ffb071f34bf0c6ff24bf6631d631e2ae5d7602cb02eb6786ca2637f140db756109786e49e244be103d603cb1ce7e9014ee5b3c7d8501ceea2637e9c67afedf0d33cff7e9feebfc41a34cb2f679a46c6fa789e3471c68bfd4a60a21fbdd7c5fea1ae476c74a4fdfc77a26a3b2f801854f06a157c9ba20797f585f0ffe057b8795103c287e79f70675fea8e278a205d2f75f13c27e8c37f6b1a7b97a59a4fb2817a3b5c9235807a4cd3f47d46b1b3327ed4d24a78d0e7874f804c150ae69e25e7c579ccf6bd227fbaf8c74f35afa50774f0acf3502f476b924054fd1f512499e331b0ba29e340ae52893fce67b5e913fdd7cc74a678cc77e1c29a9d94620a1a214ea78e5690a72343b85679a999d2cd256512ee66b511afd940e1b7712e26bf25afc1c971b2ca290f774f00abf13359aff8783a6efca9eae51dcb88ea33e3d61b5f90fcfe791a4711d3e11fd435a51e2ae11fd4371e3396355e2f13c0d0c07fe610d0512981afebd23ceb836eee62791d47dc3b9713d442a146a179ac3f338be0fc74a79278de76089a0ac71ee29bb02816589fe769d6e4d60a9ebe2789fa26b7bb493d7f3c25ddc3679358e94762ae9cf35126b67afc3097c249829e14679b3319eb3ba89e1ad502b5aff2467fa928d5cc31d6336be29f5fbb285f8cebe67faa3f01aa5f24cc2bb9ea1a97c2cb029855fd61aaf0d4e55fcfe1e2ef) (br 134 (k 9 16 0x6130814f00e387f3b2dacfebd04d64b22e7f289f855d3812a71d78f99ed66c07b040feb1b6889249688d8419241574e35aca5e2f6a78e3e8e08204dbfd823f949d36bb978bf58fe10e5a2273c6a14de050da43ad5c449abb348d3abeb8c969dbee1209608ba4f753994bb06fbf9b1a30c33e7c70d58f3471dd89e013fd82cca2f030cc91dc079f1f08bc6c3b2fd161f709fcca7da2c3ee9e613699fbe3a3ef10e7e14e885028792d92b7c14b7cdd4cd7a398f8431d041758159886ccb84489cc38e0a3e0517f0c14a6028790c5e1583b46088ffc47d119e1c708ec30c84ffb91dc66bc47bf4fae186cc30e93b5d1c924a429b2a27678c29e188276cf057098f770ec89c6a1aaeb44c79393c6ae6fe14aae15fed103e2babe1c7e24b04b1c6085da1830ca57b3c5e72adf6f473694a1b94db587536b3e2e49b51423ff5ecc5e64b9f5e1dd4c7718202e75e390173eb27e63a087e588f9edd484c84cda9f2496427ac63d1d3f61db0c73b8aced2d65b3ce7d6e61b25b5e488263b6ef47522afea34c2304e6529e1da91230ebf502708596b4f737f413be24b5f81b861b7f84228cf9e1bbf4703c63a783dcc36d2a4295cd) (k 10 16 0xc7b32cc7d601b6e7965765612c8c11bf5b3d7eecae1d87d44ff58be59e1f3cd8d004b20387d414cfcdb34686c071261030f3d6742981e58799bcf5f0a19a1f2c4cbb8efb40700c03517796ec27d2e38ee6ae4f899927d9a1bb5d99a63a513f9a4fa55135c246cbb21dcb2752d7c28ec07d7d0f8e6872541fe236fc5fb9057347294f51b6461721f33d7f9a091bc407c6aca5f83456cb043b849078bf7e3b834ad98a1dc24b1c1e03f7706954fd912153d3804e4414a3d6491eba2399267e6f1aa38d0085468363425f5327c04b2d63548506c7713c397e3ba18eea73edc1a86b21d2e244721899fdeec14ef9f34408d1c720a52c9ea926194974de6f368e340d9d468093635f5306c683637446aa42a797e378fe38c7e263d9e1c09b2a46b72099ca9d87f88c1090e5651cbb63cdfdf0c5237a937cfa390c60d90a71f78df5069d81a0d594035bed78e4cbbe20d4fd903e9ffd4dc3b1ce1ddef866b5952970af2fd641abbe217bbde1825f0a06eb691dafde1d17a7e212bb54ca66799e04736e068511c0d9185280873dacb01424b9a7ef09e6927092be277602eb394c79c59d696cfd39a099dc83714253c6f119eb772068501b20d09d7c28beef88be014702a7eff652c8411a77c41bbd530706c69ce3abe0d43e1d4f5f0d58e1aaf84e158e3e34ef88cf71776e591c769cebc330f8daf8a02140147cff55d03e7463b3423eae6a16c863e14a239ae373f1a30fa868371c2ef9f06a4f04b45871ec81e1acfc4168b0e3f111cc38fbc04cfec99e27368e4f72149849cc2bf1ec863cb2fc3bc0dd62f93e7e2ca7e17294c2e211f3d7e1e5f84f47cf739a57f92c01dabc9627afde397f179b41f9b4fcf17c5ecc77efc625ecd049f17a5b913c3fc44fdf8528731cd478806c703f8cb348d91f3c7217f0f1bfcd2fc0100a0804ded0e579e61b23b0ed93b26931eecac27cc4fc322cc59918f37c0f27b4992fdf8bdceaacd1c6656390f09b47fdb21c3aa18b2751b4390e9e8f3e13c1c0717d3d1c5f840ef17998d98fc131ff90cefb36fc666fdabfc7c24331ff9fdea872c7986dcf3ccf3989ffdfcff88d308861e94994b5f03239f98071c0fc0f414b7e2f17cd80d243f6670f06c3f0796fd50cbfe78e73b879c81bce2f775b9ceba1936975ca360d9b46f0e5d0c93201cb6dc3664c623faa62f07299fd85488e00c359c33fbc620d863757318e498f07988d86af90c414a3bec7c939a18d25afd7f08632c96be35ffc5d81ecd121dd91c19c5eb2ec77595f1bc388e723bb9cdb646ae809667c00b95f00fae1198db3c9fde7a869ceba6f9fb20fb1e70e378ff007d44fb985352c20d63ffde0d43724e2decc7c12594fc6a6fd11acd3630f13fd91dd7e532fcdafa785f7))) (br 120 (br 133 (k 9 16 0x1eec7c3bfadf6b1b18dfcba9c53ee46ec2a3b23e1cfebad4c383eefeef443df82ec8f341cbfcfe281bff5fae02dbb5a335b877f2cfcc0a8b332cd62fb22fdea708299ddc84cfbc5a1572a69e1ff5f79c9505173ac23d62dfe15742f4659fe3fad590ba2bce5fadc9fc2f2981d3cd6577899708c7f9fbdaf1183f8ddce74b5a7f3b88ce77f96b49feb722698e288cf9e3e71ff1c3dbfd0ec38d7ef1effc8ad7c7640af3af17eb3588d7ef27f642f46144b30e1f097e7e511de79acd7143b31d9cb03c46ef5f38eecff71d88f0984ef699afde06ed1b4ce5a72f12d39b7dd3c079ed6517c672f1cde3396cf9fff186299e50ffcdf875c975fc7667c614fe286ccf5c760d5de1966133cdaf914dbae5905387772c969e003c266e714cfd71c3bb978d38299e73f1d868a98d71eb85396738738f5c0397438971231e13edc3cfe2837cede39e7e7659378f5c5be5b80d49c201bb97a3d0d780f394fa083ec61ce7f14cf5f13cb4f10dae058b3f2ca1cb02af8df71db82965bb596ed7c1991329cc9324cfe66199e7c735af868bbda9664eb8631f0b444fa1c5b9b6bd1e4fd4389f9b6b3bd186bd1f1) (k 10 17 0x7b9ee5f167dc6f193f1cecf1c599f9aff17afcff8f845e7f669f17d3f2ae1e2bf723454c0e70ee206b2cea373f8c7f798a601c4cb890ebefec7c452e1cbe59c73fa47f0230811dc3e5c1a7fc7c4611b7e6338729c33ebc1cf190c692d7f88bec33feeec1a27b1af6b00bb84f7aa38effb589e1573b8acb878533b8d4966e94cef8c3bed2f6b12cc68f3a1bf88e64b499f3a1cb0cf9cda8e86ee1cb6fa97f5cf8d3ac2fa1cdb0cd161c71a287d1c7c45111d92d7ce23c539c2f667fc38e06536c98636fd184ebe738fe5fe7798beff2f1876c64e6bd2618abe0ef1f385fc201b14e2a63bf984fb203352fe9979a27138c20578f8f34536341f3b0de331e69acd7a2febe8fecd2d661c91ec6f15d2d7a3cc247934382a37c2b6ae62366768b1c6b478c4631bbac8df2caf1bc398d9a591aa4f72e8a435eff8dfc389c7f5e5a9e5a8100c55ca6773f81bfd79dc47ad74465e541cad59274f00e30e5a473cff31ce6e64b4ee8c015d1180d0e39032078700a95e265c17a5ff35969a5781f026ee8fd40dcbc7c082d4f61dba8f188c46feb47b0b62ff5e34154f01002bcb46835f53e1ccd01730685a351e489660d25b37dccdc20d06bcd8f06cb011ec51dd1b25a77bafa792c0463c68bc0f0e00da32cd103a3c68e3d2c595a40b98fbd27dbb1b5fc6209db1c2d1d9ae3f1b34275d0d71e3dfd9a436f73babec9d3d7c33e1c13fdf8713c666bcf3f07cc97bc79a46d7c6ff1c3d50bcde881fc7cd378de77a3ce1a5ccd7c9db54c76ffe3496327e68ad3ad7d1f10a8041ba1cae8f3e61ae600eb758d9f6ed7c5a0279b5c2d5f8bfc2fa785d25d3d7e298e0a732f9af86c7732c91cdfd98de7463908c7c1effc45f14e314ff7b3ec15730dafe319234475f4633c375c1a8ffae852592289b5f0535f0d46520063eb4e4aa7a704603a3cc2a403ff18fe6c6bff66357df851bff8965f5fe306ad3c4c252bc08272d0fb7e3638b57f889db43d7ffc29ea14e8b0e33f9a80297fc41127f31c5b99fdd7c1adbe36dbe37d716af9f72f1f136853b71cf89614d7e3bf7617c664b2fa70bfa3c5f20b9e9c631cbe0e5d02f2b0ff2599e96bfefc436e3b219e331b1f0f19f31c39adf98b7fdfe68c44d8c8893cea24e27f784e5b8f8afcde6b6686f1f15fe67b7cdee550e354f80d787c7bd9afc3f00c93aff15ffda3b7)) (k 9 15 0x1d2a396fcb43da3d60757d3d3e1bfcc26b464bf74a0f6fed72f48b53997ce25e36b00efe287b63962dd613bddfa3fbe24f8fe14e8b49a6b13cbfb12ffb18efddcf11c9eec67f7b91c93f311bdf1c470efedc1a1b4a258a1f68dde332872a3c807659af4b3f1285f0f4650e5948e116df69df3f1b9e1e4e708d9d2874b2f6617ce8d99db8a8fbe201f6826589fdaba99b53f1944fcff3f78dc639949ef6e971e6dc5e3bef5e72f54de779d01c749cef8bfebbc4ff663d2fcf1766f259eec9bc1be4597be1ce9b427b2f66ff7790f0b4c41f30a53b6e611b70e48d8b460af67bc662383de8e123e67960d8d9f8f61fc7d99f199f08067cc072d92012580e8f03b331eef449633c78bc6ccc0e30cc6e7e3403f380e7b4ef75fe214cf01fe7d43b18afe7034962f9e211e78669719b413e7879d35cbe03c5ddb81b54af3a7d803a2149538c4ebe743c17a93b3f6e148bef33f3a293f9d0f4fd9318069c5e04334e317f5fae3246ecc5e2157479f533c2459c6cf9fb716748076e1370f911f9f7a73c96664bd2729ff098db8cd87ce31e4f3fc7df0e79fea9cb013fbed7ddf10ece83bfe7c4fff7903c973e9ec833e727967b810cf193bdd7f885cd35))))))))) (br 126 (br 133 (br 134 (k 9 14 0x1acd33a1d738757b31fc56c674d437e10ad996adf675a1571acf845ad5b35e1fd39fed59df8c2cf59c47f6bb555662d5796bae185acb96bc57867fefd3cfe28bcab17359aeadc618b5542f6b67bc864e7f6f676aa98455ffc5aaf0eaaf5c32d41bdfff35ef673fd702d57f1c3145fffcd06b73fb03f859b6bc44ff0b34ec316bc472cfc639f87e096ea1300e1af3a6a399fefc36c2107fdfb8aa62ce3e1a2249d5fff9fb3963d8b1fb444aaea860b98ae39d510dcce2ab2b833e5e2abab6a3e394d4c30c1b4f433312bf19a1d5ef4630ef17b317884f7eb1afbe5c3c36732d4b566bc4b99efd75666837ff94b5866ea19a801cb33353973c09b57ac30fcab1fc4da90fd578e69ce919019b5bbc11fdad9fa86b8b56465fd56cd7dfa9) (br 131 (k 8 11 0x9f3dba73993ee6d6e99e6e1b8ca2ff68e6bfdd11e7fcd3e69ba5fb5e69b5bad64bb889e7d7e18a678ea462b178accf5f9f9eede1787ff09fe637cd761b8b44ede77746f2737a93a27e7e3b47c57e1e50ea28b47538779c73a281334d6a15cefce647f8ac6344e459911b9c998bf3dd39c9fa4c3bfd39b8498fbd80dfcf1e7ff8b51f7f14be7bf0af661d0ef2875988e283bfc6f4fce9be7d1f3801e8f11ba8dae77dc73fcc4b2937a7d1fccb59f9d27d6b2e1d71032d429c3bd9af35) (k 10 19 0x2e2deda73cc3c4e398843edf39b417972b8cd4e2f23865b2923353a7f075892e6abc62b57f0c42e1f99c5e4e359feb8c6842f62cde5179acb06abc27fec9affba9c63214fcbb68b95178bf44971d3527c5d1ad0a4d8da86cce5259b353a1aad0d4b69725ea8432e761e7866433633c72c21d5b9b699eb2d4aa6cb3b1b12d156da670f5a38a0d998c71e58b4353aec439f80f15e18dd61a8fed73f1fd68efcc359e31cac4fe1f5a431d9a9d21eb47ce19959afb43b52fe862888e5eae781e4ca5255635c3c37b60677c0f84c0f03e1c9ed1eaa4359eb172584f96d606432d1aeb673d5c3d6e635c5c0d1735e1cf90c2f6f6844cb7fcb06eb66236b8d74b3a8aa9724e123864b2325e36677dc2a9d455c355511ae6bd53a82a630c8cd573a8fcc14eb9d46bf1f86c87e6e56ae7ccad45ac0ed9566227b9dfcfea7946679627bfdb024b33a8767a33f89e46fec606a4d4213329d41542f6234654619d2ac42144dc5526b91854d68e7c155114eb878d7dfb62e2ac4381927f0918ab885afbf0e5ce53fb44b39ae53843cf9db172ce3ff7deeec2e1e7df7be187b47f12ab073fcffd0ec3b446121dab27d57ff198429dd4c0f57ad9afde1d19a5b1198ab6d2f3cda03f0e5e9e134c6669b3f9c06f67d83c5f1fab8d396a72a19993e6b262d407f60f6209e12b2e10d0d998195aebab01b84b542f63ef090d5c613cf87cb52a9edae64f5e74f01f4e0fc9d5c63eed401bd6ad88667f144372bb1341f3e0f8c43e7e07926df3ea98078c553c29fcfaac3224dbd99dec1b571eb8241d3634ec0fe8864350c6aa1c60f93edfce72d51f73f0d0f8742bfcc6206ee1e19631c7c36355635d58643a551da8f15372f0e1de72d40fcea73313c1e7aad5758e1b6bc86d659d8cc451de18aaaf6b9f9ad7e282f8f8d134861e1feb80cc34983bbd3c9a13c982b8944d8878d1de631ad31f9607d651de892dadb462ab6986afc20c842340657a5e8b5a7dbf70256555ace146ae32af5855ef862af7d53e67ab7a8f38873cb5da71f96b57aed8b9ce2feb01f9af6a12412ab0cc309fa186d67ba58bd885f453c27af13e184ff9b37b17b596ac117a1b59adbada4b5eea4b075fa29e6d6b032c6bd764cb397cb390c2eed741ad7e1aca6e81b733187ac0cafd14fb60de8bd47b2185f477b1817e505d1325f2afb51f47c48a3fb5eff71fdd857057d71477cb5631b7bd875ae06b742bc99450d717f9b863865fdd8e50f1ebcaec38864eca524f3d75601ad95a263e53783e2a15ec4f77107cc7f6f60ea78ec0fbea787e880f3a62f60617b1042bd88f81e10af636c03e85ef1fdf386cab1b9fb185f566eb6e6bbfe9cfe46143d5bdb5af055ef46f62fd7c41f39cbfec636ed60393f2fad16cb0ab3763ce312f3bff1b3bf))) (br 121 (br 134 (k 9 15 0x5a7f4e21c26e52725b5ff836822f37198d1faa0f78faa1359ad3b18f372d0d659a263f0d51fb52d48a0b8dc3aa4b4e17b3ea8369c2ba594d5fe0d445aa2f3f72df2e63036a8fe365c1818fe81a1dacb1b5e1b003aae431fdaa7d03b596b5989096b4d50dbc0fc522cb896e4c91b3cd2f69a92edb0ea9f5fc3e9c3c296b861b75d1d98979a2325b0e33e96e6b3117446fc7e108ba3bd1825db361da839fdc78c7e6a1b90cd9b2ccd37fd3df855d1e553a8e5bc3f037f8348e1e369baff5513ca079546b9cb36a33948d386d37ae21107b46834febc6b8c63ff9b2c5eaa66b6cb46cc15f786e33deabae289c6aa3182420d6639769a81f9b2e183e34c3de07e58db7df81aef510670d966f7f362549d0e8cf585f21cc2278d15f8f47462f67b5866bd9ed78f17b3c872c60eb4f0d42e1e377866bdad2c2b6b3959d53583c350ba897fca5525aada9aba29baf471cb6a2f5a86cb02ae54f1e2f72dad5461453f5e55cf423e67a18532c175ecfaad6198d7685f21d2e251ccf4211efdaf34ddb) (br 107 (k 9 15 0x1bfd06d7a391853f49f7d472d9f7181db752ef0f296cdf3e07fd074c77a32d8dd5beb8d3bd4bb193bced1e1863fb89ced0931c8e2f456e9178e146390dcb797f5871b3344668624fa04b125c18fe6fddcc504b3c1d1269cf27f77940ee912dd86ec72bfb59efee307bfac20199a5b18a1d3587627a234b18add868d7c13fd1b2b0a7bfa44e53ba271b853df67e9c9015e5f48b7e26375ec415cdd7f9c4b632e74e11c518c9a4be27bd4c51fc1b8b6df5388ba468c4d157b10e8f6471ee27bd4f28725f39d6f99e29bc1b8ae448b7745b8d98525a8dafd16e8ae1e672bc2bb9c7520e265ec56b1434b1291dfe4e37b533b1b5e261d58739dc1cb25ada4c3aa74906cc297b96e90e56231295251c7f726c7f7396a2bb951c8d894c1cb388b773cbc63fade5b967142d4e1cfd1b6615d4ed0cf58e8ccd14eb7740aeec9641a88ae1e0ae075f3be263c4b4ffdcb134eb12d3da8ec3cd) (k 10 17 0x5cab5e50e335f037492c0996b2b3aa0d4e8bd9db8171acfd8f47c606bc39d0c51e7c5f568c1d25d5c617f48dff157551e7846cd86633efb97b318c8d9a7d6c5f599a08f7538cdc646c4d2f70ea3355a119293bca4213af94d584b0fda55970be47ce74d73dd829cf03f753ee61ca87547be6a70fda2d553d95508b45315fe8aafa1ffc559b0b8aeb51acd9f4e5132d88fb152cbe2fd58cf5f1355ccb80c95c0d319eea8f99a476ab4370ac12ab798af543cea9cac47b7b85e994f6c44a7e5b966332107b132c6d57f93e1ed7dd9543596847b3b1ee58257f343c377f3b2d4342bcb2fe689f8792ded089e558d463e2f9180f5f3708f942b90c333aa334c46abe6c04f2b143027943d87f099a8b5ef8ae2b2f672dc9d832ac47558f88eab367622b10ce15c418a311a89ba49df0d44a2acabe18b1e8e1925b1e15caa74772dad9ebffc2d9663c5c4d351dd5867557f1896769a09e5a78b4ddab061e3b33d7dca10b4ec0daa3b0f54f5c1d0ae5ace0c43837bb4eb5f00cafc1b183b3dc1b7483d6c43c68c19397c7c4b869d18d7cd71d7b0d4fe6e52776c7fcbcd17417333040665c34dd62be76e4cf554b0765876abd9dff19fca15d55782f976a9e1684fb516ab31a3e8c6bfe170c75aa9fc8e5af8512f4604a7118be3986ce0f1f0629fa4898db0c3c57ee173faa9985d79bb7c43333ceaf8bffc2f97fa232430ba88bcea7886bf061ac3d8f43acffc12d1c33e048cf1c82b3ff1b7fb9dac03e90bcfc84ece9e0dafc36c6be721b5c190dacda8acfdc29e500c1bb786191437b59af344d18a2e8e0b628b8e72d8accd716e3ca774c73ec19593e720ddbb39ba68f28259e3af0974fc197a925d6c5f3eac9f9c425c3cb388b9fcd463f875f18fab5605c265c471546b2c4b316b3c7b4f09abfa31ebc3a0cd79bc64d28389ff0cca45d1cd1033b310e25c5c6b1305c6a666e335f0d4ce5f380aff39629c25f67ae7f18cd0c27ed6e8be978c6eb3189aa19de1c8927dd74819df75c72511d199672ffdd748775f33dbe21b319a19d0fc430c92cea78723a5ac110dc8ef0e0bb94c98619979f3946d1a9711665888a352e5f0998caa35a79598dd5f36e1374bf46181f7faae1795d3292e28afe3f35c317e268b3cda72e780317335e76510c6a17898ac17335ec11b5bb2c66bd9fab92cbc2bcf8b6c5ac6170c99783dd3458ec6bce51585f3ead18a435eae6b2bed0a578935eec3149bbca77cd3bb0d7c2f622f17ff55520a44af6ec3ab0961fb473b110f5fdf881272d5438321fb8be47ce74d5def))) (br 105 (br 122 (k 9 15 0xef29c84bad0ae74c65fd8e6c791cde6fe549af88e33e4f1f8c03f6b2f1f91bff847e568e39f0a3d91c21b9835f1f62897ef00d35ec4b5a8f8d082a72d6fe64f9e51e7e0ecb3deded2d48417c3df2ce76f01d5f330e5819d7b5fbf3f06fc86c632ffdb126997b5c0a2f17f2a38c5a7fc6bb1e7978c633a09833774921d3e4734adf4ff75f767b883de7636bc0a055ef27d8c7c187e1b4f0ef98cbd85be5062fd70760cbcd857699799913dbee8e648ce260af8f33d7c5edbaeb44107f1e5f071aebcd84d729876ae243e31362deaed2dd4d7344dc4e5ff2d8bcccc475a7bc8a3df7e3cbe0e04e98b6246ff9ebb1962f0e65b11d37ce3df459e45678bd9e994486c9674b7efb48377c83dace18d348ed531ddb3dc14433a67067be7af8b57b2d0e969d4d331e703ee61ccea4d69fc47c642c4471ec3e076b06738c40f4cbcd) (k 10 17 0x2f17b92b8bc4b760ab64c3c8d0abb5a34bbcf35c9a63fae5831cd8c2d53ecfb0be1854a6a890a6ae376617f3b1de30a17f38d7523b5f0cd71d82fcc37ca4daa3778152b81bae10bdb996c4a4031c9baa086af9055e154db762494462511c7f54c4db75c8c631f8fe61ac75d68e40503ab9e132e6a877552ed4c6cd05d09b4bce5968cfe8c82e66e92faa24dcae79dd83974788e32e6a914fe45aa6681cbb5f2b4217b09aec4b34a3762342e6a92c5ee44b5eeed73cfe793cffb54996add3121372a4eab983132e636686918e4c7265e141ec7ce6a8978e4c39aa669cbddac18aa7bc7bc555abcc54ab2c3dda839aa2fb596b7c8bc962cf0dcebc6886e7967f2cf0d7a3de3925f1896bd19873466ff24f9c1959b546c189661aeb572e716bfc52f7472bc1805fe57cf0f772570468ee40ae6c44197a38c6cc17fdaad0ed7837afce0d890d856301c6ff3dc245e1b128cd735d4bdc6c301b8c5f1924f9ff841ed1b0d98d1e70c519ca1d46f442ff0691c373df3e1d86dced237f828b6d51be412396ada81548033ce2b1460d892103fb469d539c8dfde65aed12ec27bf89049dfccccb388dded1a053df6a0ce4634fe64ccbb6bb16a19dde88f34bb68dabe4da034d9defd10abcf239b51c19fb68842884efc9f30ed1bcc264d735439909a8a97b85eec14736d1b577e7db33cc62d79509ed16e7b91c8eed850060d872d1319b971b3c1a7b7f1d8de8edde6eaa93f33d1ad18c84367e6675aa5c34778d18768f3dc8373e1a03e1edd978c28368c7ff988f6bb14a5908fecce1fad43b1b10e9e8c48246d8437fc6d678946347f76135a206feab2f1ef5e0f99a47fcb6479e636b97c84c9fe5461da3cf7227fae5f5b27d1852d81412eff8ece568af87309ebe33198c341f869231dbe2f049b0fc7b1a4a3d1efe72df2da893f2f91ad086a9ae18f943f0d46b5c9c7ed727d184356d85025d908730c9e2ffe344243760abe554305211b4cf9c665e5bfb6a9b618dd703412494789f6cfe0d88771fa7890be13fe7d1eff700c72f317842f7f62fb910b18f8c63e4d5a362797d8f7a3379651c98f79d94cd632b98dba86598ce45a8fb7b1a33783e8cc6e4698d0cfc1a2f954ae0af2c51f8cb714fd85a57cd7315468ff8dd82be329fbde16f2f1803979a00e1afa10f12ea983edfca37eb8d8d02bcb1fcd18d5327fca67a6afcf8859a522381eff9b2c23cb2166e67258690cfc4caef8aa3598039bf2d9ebe258f7546dc8f7fc00d7a656e8bc6c376b3f7a3130666855018a76a3e0dfea981f96363301a1ef521edc81af7bd19bc1241e6a1057aa2103729cf183e360ddea43c766f464b1b6594bb37a3120495a90897a2124bdbbc6896340fcb466991dde39f81a0ce1a25d842244255b51a3e232ce9f8130dcea259c2768ddf6fc9d)) (br 101 (br 99 (k 7 11 0x370d0d7bd4bb668a23e86eb432b93cfed118b4e4ae2303ff80631951210b48946e6a847561b8061beb511183eae30ddf2e2ae310f78f304c5aa859a07ea92e556351de8f8834559da100f72ec4b3455ef1bd1cb8daa0780f519703f687d3db) (k 10 19 0x54be22fc286c5107f34f8457cc6e14357f8e68635f7e22a5e322a5a7f1421c6ab597bcc1a0dc78357e298cad5841a8ee8e3ff4cc6e20380f3f45ab5e3fa33c4e7efca3b31cbd192e3a1d5b1241a32e7da34bf4b174e20e8ce273df8aac9992f12292734b8d8a093c8f9ddb420dd0848f2e61b971a0d3941b14671ec7cf1c35cbc9b460d3c8f872af12eedd58b7c683235b004d6846b79c0f7f1d82dbf6e319d7102adfbf0b4eb88156fdfdeeb190b4296eec5f853fdbdbe1b04ad46ba02a5dfb883877fc1d768edf285be0b4944f6ec2dbb1be0b4850dcba718c9f35fdbf07922af1232aa2dd7519b7e0c5fb8fd87c8c976df4bc671033bdb94684057307355440adcd5e7025568d6cb9ee7b9ee0b3f156e48e0cfb43578807a5d681312eb6320569f3dfc55f3ed8f07d1ad8e23abe7da37b12fc92cae1b9d17f2cda978ab45a7b17e147c4fad1d364b76dd42fc870b65c48b78adc67f86e119b1b9d2291a5ade70b7e5ed06ebe098a472e7f0783659186ed296bfc47f0f793cbbb754da5b233b6f9a9c0eadaf20f1dd8ecbcb78e8cbf03abdd87a7f18de418920f6ff1a5b96d186e2b96edd3857f7028e0bb05f72fd3f079220c68d7bd196d7e162af84bc5729b8bc48548c9740e6c0f0dcde4b971c49b7fd5f0b7924978c9756d381fee6e8be6f065f96c48b75103e35e0780ff724039760c9dee03adafe5763971c835f37914daf4612f1519afdcbc72cb8ec19cbe46d5893bf3dc93831560de61e35a5eac83bf4f851837b938795c15c3981b58786ffc18e53615cdd39d17ffcbffb5b3e9ddaf9cd08cdd83de1bf916b5617f7df836bc56373af6318786c83373b6e01f7bc88bbc37ab07cb9bc360be6dd542a4e5348ffbcd890bd0646338d8df7e6fb617bdf79b3c924effa4fdee5bfe1e25d8f2ec697bef41cfc6f9f9d8916d1b8bc9e48dd83ba3d2707b46815ffa70e875bafb824fa9e1df7d20ecfc183283aec830309e51a5cec14500d7e1233cb8e354d93ebffa8cf70ec19ee1d839f90641949b231ab96dcf8954efba65389d8d33ffe076d5da312357c7646232a2f0ac18836b19c6d1eae729795cf73df827bb57d214aaeae7d2b8a5acaa6f160c36d6c707ce5f46e0d1af8de338e5bda98fad4cbfa4debf360ce705a4bcd8e7ebb1204671f55e7c4158db4ef0df111f906f8fb9bf5b987dab14f28cf217eae91194979b132e152ab9957dce8dab1784fd7868792e3af6ec3a1dd2095fbc7b8d31cd98ebe0d7be25b17ec75ffb033d5837578e4c8931c19f887515a5ed7f786d8e5f728c7623de2307eac69c4a49771aa07c3c34eafc19f355852b75634d25e1c8e675aa976ae227ca10ebf92da5fdeeec5aafffb90472d7c3fc4bf1493aaeae126a2a55628db3e1dbf2b8e35477f301efd0c1954ecaa6df7ce6c3)) (br 141 (k 10 16 0x1bc13bf17e750c6a3c53b74bb1c9ecec5a2a963631297751e3bdb06558543aa5d83aa4718334bb632f19c43b5ae38c348df19f3ad34b19d0a450da3d60ab24ec6f49ced6e643060535d689c82899516c55382a754bb14ad9389ce9bbf0b475d9c47428743af633e70cf49ceac184e3a543b4e66b42a4f377ec3f042d1b16a5b117ea32625c1a9e51a6a90654bf36cc7d8aeaed22e5ba7c84e61b4bbf083632cbf52994793a5a5be22dbffb076e63bd275c57e9e199d19ad19df9561c9613b992c725748509caa5ad19eb076d91f107c52ecfb4f9ccd8b4c468fd83ce958301cb43b3a552c69333a3f8e9529234e6effe78e063d2c65f13dc667fe2b427d2691da75252ce8501df9e9627cd9eb3884e75ee060ee916773ad03cea77b072e5c763c231e105667dbb03ba71cdff34a299ebbf5f0cf190a7c1fdcc2a73a73bc85f59ce28a7790bf13881ffed66bd5e7c3a1d7b0ed5420eff556b7383370db85d81ba72c735a83ba417b573ac44ce8ef683e4b9883eb01fc2eccc4998b9ad75cbe271359ac6f6878d6be36079509234f9cfbaf49c4cc72391f079d4215c152bfd81fc79302bcb1f153b3f0659dce3a0a8a32f4c45511ecece477c65b10a872072ce8fa96c4743a1d42312bbb714f4e738a9ce6c71621b0aed309c29c6237165ff0c65a31f6a27398f0e51c8c3f0a544772fef5705206efcb420eaa21cfa494cb8a07d3caec43196311dfc78573147e65d5c77ba038a984c28f2c7f4c7d81fa62b9500ddf15da72cec185aa8a493b9612f1f6bf44e6fcdfc3) (k 10 19 0x63ae03b7a90e83dc466715195a624c7698f83a5b6f3e1d715f8bf962a9c9f376fd4e889fd72fd4d5f28b5e4f3c44fed11cdf3f2fae03f69be5ca9f69755a7de548b86ddf3e0747d3f108e338fa6f450373a3cb3c81cb42d3eef473dcba1d9812cc50ed1df3e50e456ea87aa1581fdeef4788b9f4f635ef7d89872b4d7bc67ab465f8dd6584f9576961d01afc9c0f4fa9d1e504ec38f29373fa8713f99cdf8fc32d9850ac06158cc0dec2de2bf475b8c42e971daa3314557c847bf8856fef53378de2e1e661537a93a63c6bcc8ead0cf1fbf88b7157738ebe83a9cadf9b8c463df2df5c273a73df950f606b70eeea9762ddca4e627401a4dcac47b3b4fc4526218c50303ec79c623b6f7e2dff98ace245470309d6f383b7f6ece5a1028d63b86053b63bf443973f91cec423385e5dc3de24199417442b1b8a21290dc313bcd72a8b96aa7cbcc363b1b738470c46c779068996add431efe12d9381d0913e54597a2038ed38763bc3caab6237db1eec7ef463b0de121970c484bc3ca4b438c36e51bd87949684df56c409aa1bda625db16b12eab5cdc379956423b4be5229da5a752788769ca4de2defb58620c438b5d8b884ded70c762e8c428616957bc439df762fae10f7a27a226fa10b8fbbe18909e7c0a842b7d2d8b8a2a77c5372e290d8ed37d894a12266914d37d1312345da5a278c76969c9641bcaae26a79410cb12d0c18b597e4f744c622bdfdfa277dee21966f2dbdea8865f10b6865f9130ce9130531f7bcb388e6ce0a6c10cb86d61539d68e2430dcf2cf2e2de6e29ac7b03a7c9b571319cfe10bdc1984fee484d6ca6657bde5a9fcd9686657bdfe4492f61448e7de8981221c13131c77839142e23a1d135a3388e3dd1c47a1c02787f9efcf2f1b30d8b7d071320ced39066a677879476f207c18834716fdddef1af78d7bda98a8f73e8875bc4bb1bc30c20ca9adceb44382412d4c7ba3b58cf13127a40b3e1d2d975f79b66796f3c8560c6bb7bc43843d79f35879bedbb27cd7de6c5f68d)))))) (br 99 (br 141 (k 9 16 0x738e777b423a909a55774769f200f4b93571537f0f7d779e36bb2d08724b821f9e946d9f1ec527cd61ea47dbfcf89f976d0f2a4b96a5aed0f1f598ed6afb73ab0a4fb4e6dfe54fe967c63d6a36edf48f983164229ae60733ed8f47a0eb7c7e1ee9aac262308b3ce60dc8ed7a357db6d38d225439e2f92c187aba1e954d33d08ed283ae79ddb19f9435eebd21d517c21dd7ab4832deb4a13ffe0ca8462208eea6bd2a97c05c84f25031eee91db19c0a97fec940c3cff7ab7ba468272e0e6066e15d5612251440eef6897071beb087871ea6bfc1c31380b1b6885f7066b84771517d39347a2be417f3d69da12d49a5a90dadeaab988c67c37a9d28ee3d3bc4c3dd3bbda252a95cf128d26f57aed878862b8571b8d50ceaec762b8ab8a898d569131c76446a12b98befb25430e0c03255db7312cfb4ee89f4b0f5b1e2169a8f47b6c7a1ae11eb1e2ec2d1cdeeea195457375691513437bf4437a2a601c4c6ab58911eb8a189f364fb89ae3394f4c3c5d8572d169a3cdde96c3bfd1ab813792cfa53bd364768dd77cdc2cd583bbf0c9f0b380d59b9a48ee877570d8869416d2227f74da44dc72230feeb3187bc4776c671e8f6d96477b60623857d65b77b7ee7db9c5e415fe8b70cd83fc420a19b0d8fbd104c9dd0dcd31626b488371f2f88443555f0121bd4bc4367f4afbe60cf2b71c52db2d85bc589e43c35ba87a23c47f4be74425f21cb1b784c0316b316d988ee8b6cc44dc12230feebf5) (br 135 (k 10 16 0x19ef1aeb4dcef86e97d4715a1655bad2b0578ee833b36e698ac0d2b67bc37189099bdd12e996e5f2dcdcac34cef6553165446cc534372fa799e26b8c34d8ff31aeb4dcab0a808afc4031440fce01812af7bd8625d69c4e76f7b0cad285639db2d2dc1589b764b62a3739f4d0c268934f1cc8c61e57c4d5d80af10331b827f7293f84030fc7f989771f99c40c9773b337155e86ecbfce7cf731fe61e9d415d89581f131cc72b670d28041e5919c378a1a6e998cedc037f18dbf1c67f38add340df36449a88a9f733eb30379f0fb701f2e9ff26ea297c0f5a311ea6862bee52f1f5832d8b46f8833adc3b990cfc4e3069a471984926de6c77e5dd8d1e65ccc2da6541120b78a0ee88ac741899467083aa99504480319f74d948a7971d125c5bc774dc01d1048e7be339a38e6fd43b5a039dc461fbc1b9300e6e31e6f57bd98328c51c0734c1337dba56f5300fbc37538195370d429bd24c080728d93d2a24e651519b1bc9a7ffb2a7aef8e300431de62bf30d40f7db007d49f2a11c98aad008483e0c00fbf6d57be5c6398eabc7bc6f77398366319db440cde8386b731ad8a9efd819d061fea5509330729cc4a9cf6c8c0f1c03b118cf86d6ed166078a55e3fd500fa9ca3f9aa2aca187868345f1bc52183fdde2d31fb9158dde4c59f50925d92a88de4e7cdd1297451f7790f12af1281e93764fc0d9fbe601abc713d7ce1d2ef79894253d77260dc3c4f5f395289ef2377b9db1193e4fb99e624aaa488e55b35617d698fbc94de4a5b8bf6568cfca6ebd424498ce411bad31c37c7bcc763558f44a55e5b487138dedc372ac25461b796e696e93d95a175389d78f7b63baea8d50fe22a9cf90370faa3f80a5b7ea16d44ab09238694b422fcc475e86244a8c7972ffeb5788c6236efb288f8956e5b60e7d5b771341eb7e77cbe78ecb2563880ddc18376f95629a5cea0ce6bbb2b5e16faf01e26e3e80e338568201f8bb00dc4daf1e8ac7a071b5f0c661b09965cea6b8eed95af2d9a8b76437c43abd8737c48246c4ca133201cd9415b4de6526e360aedf1b0ac8e6f37d7e3036c8ea6f72d306acc185369a0f339c4482441cffe8831283ea093ea0893aa5a63071c96b4f827d34d68919d785bc406b9bbef26619a25538ad4116906eff7d4438f58331884f1a3b4c9f8e2b747d579bc51c4ec6513c350262d7aa4c5bbe5c0c27e415b51ef58a3e88721bb0b6a3cf552628a8f01c5378307c937671de0d56eab786e061e37bd621b81dbe5c3de26cea3104b1cd8c7ad2798cde9e3293e4fc719e9af9f4c403511b867aa0e2cc86c3b35a670ec6f37da38e06a757637d31044fc75d137f55fba16ea96e8f26fa883ede7634218af79a9a421c6f14b734c6fbc1fe93f24dbd042b765be3a9baf06fbf88b5ea793753f7825bcde8276343722c98378a63c9e0fbfeb985fe27913f777cbe791) (br 132 (br 121 (k 9 13 0x3786dc493deee6e88e25e894abde1ce2897bef419c559b136477c95ee3959bc127d8a56198240c0ff46c4c9be2256e8e1e5c4fd3fec5deee4512d0e6ed5956751923ede3732f488064346ef8735472391a23f4487d4f4bb0447743730ee8c403c7ecabaa62cf3e221b89ea2e64c27b9fa9758ab79825165c2255f227039575788f9ba01d26e51be9e456eb90462b76af783401aaf96f461a9a7911ba46afe9df453cac897728e26fb927f6ca455624d96ca5b2b90ab02232e01037a219b057572e77c0cd6cf7822d6668201849991e155f14abc4fc686a78e1d53c01af728e0dcac37d21dc3c3726ac1a3bcb877e3f00bdd3f55c9f4feaf788c4e341b560ebe72979ca5e22ab370bc1d3cab2ab98d1f08c972fab11d339592e5f23d6946b1a0d9f96518048c4b89f2045ceaba7a388ed2092b06e5f2b2ce99fd5fdcf) (k 10 17 0x1e579544cb9d1c04151b5f3fe22a84d54ca8785615dbf44eaa39b8bb9bb237788d31255c4c57657dd9541e69fd0bc1d56dc7239249351661d58ce26fd0ee4d35390f2a1dca9648e04c39249f0fd58cf8e498a921c558fca032565cde7d84950f0b7147828f7726b7864b72ddddbf83f57c2a19c1ae19519eac26a7c8995b580f35765449c4592ae423acd5ef3771c1a81d9c39030976be8f3cda04958a236738e72a9c1bedea5dedb27cdf46083dfc9cd5ed557c83624d715b58dedb259930cc973714336b19c66d621c15c373b59ac67763b9a3d199737b77af009736d76a226d508ca5cdb4dae46dd7192a5cc55849abe41f21cfc86258e7211d0ddf6bb2a4921d9ab4e7e17cad92d3564922786734d7cd3773f31c158eb7a98ce77d7c476bc9ab7335e5cf7465fcd3147dec9ef0daf6efcf1a6e92e624bd55f04e6eaabc7c4e1acb9b5ba1aaac675e0d448bf758bb0ef56352f178d448354d55ee8352ea6e7b4d88200f47a5ddc798a606e7bb81fa5c1e1aba25f74bcdd63c4d363c54d046bc787ddfea883383df45d2a63e6e1daf06be97d90e7775876bc39bbfdcfab260f8779f54727ac40d6a8dc7c7776bc7ab2593d412ca687ba3c0339d503bbfd073772fdd09ed9769bb717cd5eac7772350d8660e7652af575e7d2f82b776b35b0f561877772d30ac5139bb9a8fae403b7c56d666be28d75e971c8d4d8d75e971ccdaea64bb8c989e23a8719c59c691c369f6cbf769a69f83659fd95153da98f4d276eed6be0db57698eaee5ed757ba792794463d59569e341ca6aad1ced7869f9ab9717c54c77c1ab13468f7e0bca39ba2ad47dd3fee7ef2210f9c73c35d7609aeccd74890db455815e17b33b911cf3e77ddc86313773776e39e7cb5145dc88eee4936395045ccef6fac2b6b391ccaac977124ed3821e13768d5d0f5539f763b2680f76d6ef6e1c83c9772978b28786bbbb2b9e2a615839ceaa159d83810ac93db3e00e1a261b0d8ea9e44335a4c4c54226a561db961926476bb9f3019b4ef8186b7a9bb0f9d0f541f2791045148e8777c0335a673be35765624ca9bcc4f148177143cbb5dfe7cd98e6bb9c0721dfc4f22cd795617d51109f574ce560a98ce9ac7779e0efdf5e110199aa63b17e7c9f2fb32c989e0499f2cecca2081abd7bc363a90c861bdd3abb1d8ee19580355a270c6a375d8ec759721b74d91044d844d4addc12c709a994978a4412c7063f45234ce2cac7c26f3b9b243b1ccab9569a4599842a4ce2af79df77510ba458534dff376bc223532b39c4473a187c92ec46cc86226c3b819ce86b2893776f87680f5172844b74d2aef2aa5cbe99caf3c5e655d9e3107ad5baaa6176d497732abbc98ef9b8132e627de1863baf04612e72f9f57af8a5)) (br 138 (k 10 18 0x5713ff11c821ce2bbd9220bcde311c8c6b67a38d6e5ff189970e7656a68b1b7599062393ecad6291f5f24fbf99e2b05d9ea6065e6f59841d7105475911ddc8a4e4c26b33dae5c48668247cfa87729933d44d63da1e6eb69dc5f412af922078a486f7ee7e0c3315b6bd154af3c6d0f4fbec6db503ac0f10decfc1954a6305ef3168d5060e41b589f65df1fa81ac1943a3c61e71e7847e44f77f5970f0d7591a2cbf8d6086e86c62314eb8d07cf164c5124c60f06224b04c60f9fea1cb1e7868bfd4f53d709a715dde65c2cb5cbec7066a1a592c9ee7789207832ff567563b059760e97cf5f20c074baf88d785e6764d7186bc3da6d1b61eb8daf3dc87af9e34b26bfe15647839f8b71838c7065e866beb6621af832d72adad0d465fd67c278bda6a9bccdad39f1496aee3f499cddc1c95b5333cdd524573f3d5ee8e278e51c0c6996cfcf5479704f66526cfc6a68fb42d7331f133757c4d3d63cce922397cd2d663d1de9d4cb27f7317ed01aa64ab86d6a656d667861f3d4915b5cfcd317855d698f727ba7a3deeb144f6ae39d713cb4e7d439aab23769ee992725a6347051cf61c51c92d4f0309e5bee865596fa956d3dd7313c7af32d34c9e2ae69cfcb851c78d6062df78a01b75e93ed327a9da0e0afee362130395ca3ba591a677b2576bcf8a2d735f3cbd99c9b8f0452b772f35f3d9949a345f59c2b2d67cfc9fe3c0cdd0af8f3de2b5ca769a8b48ef727e5c5ae627debba7a15af79b121978dc5e1a97c4f441ba26bc6b8c3735d798da3eb140d866b9bda06de6ca78e71e1ec496baccfeeb323bc01f18b20f03c8b671c1d587b0695cc0df1e7852ec8cd43dc294cf11965d9a92cfed0d98cc7066a2c9cc191c5d4c8b4326b2fb927c5f57bc77c5b157c6f078fd40667c3d9f83394acc2f2bb5c7a1b95c9be1baf0ae37bdd6ac5057722d39de33dbb8ce40ca7ddec839ae26a4c5ae6a9ae2b2d13e0eef64d417c52b989389a3d4eb216b103245f72b93c870263b84d47b217ad1aef08ebd0de80e2b9eae0ebfb28936fd70be281cae2f4f21edf05720dde28b4d42bb5d15791496187e16c535bcc63b27aba67b596839b818573b815eab9d622b122493c98bec7b95a269c8ee5fafbc89848bf1b742b2d2f325de2d9079a7d04a1cdda7ba23af2ab5c573bc37accd6359b8b41bd9f492cbbc5f5089acbcde9a3c6ddcf5d7ba15c837737eb0dc252b9b7b0dccde15ce7645b2649e3c4737b985bbce4ae01fb4e7f1364d98a0839239838deca9169925a1f8df5ca1c83d12abb828634c7f4598475a23e4c50ee1f8dda6baf7691b7) (br 144 (k 10 18 0x27c25546b0713fbab46bdd4135f3b1baf44183d51e86f3e5d1f1ebb5e01cdd9f5a09ab6ab8d60f562d35135561af82d31ef41dee9aed89656f9ccc4be2a3f74bdb518da13f75b50654d35ea55e3072e85adba33ef4d8559e16b980457185eda55d9a8361b19ea9a69078de8bcc628388bba36311b5f9f23f636b8a3179927666c4886d76466a1187e781e34a86617fb28acbd59ea189abb1cd1f1039aa75684d888cc52fc41a6231354f220e0d9891013d44d1b23c7dc67e317c5fcf46418ab5fa21e97d5ee81f9e19af374a4ce0c71332bb3cd71fa8bc1b5fb41aa08de312edbaf9e341a5e366eb5327ed6360ea6d2e5fc7fa20ded0beca7932075a2fe9c26179ac9919fde0a9a8ec5a22ccd55e559b22049a89d6a4b99d512f9eb46c681aafaa2f5a36460c35d046cda6a35c3c4164a5eaf3c68a46c5ad134e139f33db45b14cc526a348ef04579c4338322111faa631cc3c4778970d11121c93af17e1c66fd7c9c46d761b2f849131b092ff3978e6daecdd33374cf9db71c19a88cbc23e22dda1f9e096782bc1835de1f20d7c5e6f89acbd9e300fe7188d95e0c0de3e200fbf1b35e17f1cfabf5b70f5d834ef3cf75ba4f586163dfad9e276e8374e15f7719df1b7a0dd7073e13ebe4c41af0f74fdec4de866c0c6ec9b790c68d7bd88db99133cbcc3ac5d0f4dcf8b50f2d448a67fcc18b441a794c133bd2d5d0d7bb2bd9f9335b19afd944420e31aea43c47c919083065ec49467747a6cd68cc91b41926abd7af3fbc398a3c73dd032e339927bf5cde8ccf31ebab06a5e30af197199ee624d613ee8f75e0e7cacb9265a8737a1058c9be5ee9edc2676ae5b2635b0f97bef04709a4f5883062d575d950f009e8536a4fe4361bd13cc27bc29bdc1abb26446fc237c2693d62dde9b1ba1207c928263a1c0d437b860e7f6852526f4124fe31106adda7927f7835de44035273fbe871ee13bef5abc6bc2a17ef522ff21ac2463cf7d0eaf598d3e126341321b12f3d41355c2ac4f4904f7d438244745786a080cb189032c73f860d9a5) (k 10 18 0xb5223b67a57a831915ac41b23f63b0b40ee73e0de3660788cd91b36e633b79002bd8a516b6f85ac6291e267807953b525aae81519dcc5a8ce45360dea036a9a6b1e1b46178da698a784f6ea9f231e9ad1e0718bdc0e9ef2064411aa7398f4c77cad4d912b181b87131444a1e3656ec4d7970e45dc3ce8b1c4ddf0efa2c69f798a395df760c4f251dc9bca3b89534ef855454879a506373dcc220d831481d7b3de0e6aac8b45ac4debc5e6c0c8822d527e7b201ec906550f728566f7bb82283aa72a2bb9df4eb5cc3777c5a6cb2636bef5ecedc188089cae8fdbc8c6dc319f319cdbfa8fbd13cd900dbbb0ef442f636e942c95dbd34ba2c8393af3765c13f7a697c04d807027bbcc4a2a65d5b15891e35607c9571a7ba1ebb0a6b76ae9ba766a1ba338bae568baee5c1a8517bbaec231aaead621dcba559b8f846ba11bb8eeba3eb44626a7c3ef327debb5e63c01d11a2393c352b8d2e0a9aa5eac10f1ef335e23478aac349733f5199aa30542aceac3567f1720ded36bb2c83bb98bf6bbd10d9db445e676719a95624907b9bbcf1dccdb44b9b5e6dcf1a33daf28f308d6ce6b2f6617b5ad25cb265fd67c5e6263c0f1eb11f1883d537986d331f5e2ae28d43ddc4623a68bc7f89b40f59c8d8cd4371ccb8e46ac78722988d57e7c8ef13e557706cd59fc7e042f228cc6460a6b48c5fb06f79b5c5d8371b7de30378f7a31e63b968ef3e3cf8b983779b5f6bb3527c06eefe887ed779e6f37b3f506bbc771dc9cd4bab4350d4bab5493745d26c491bab45a371f3b6f030b47dbd9b101fb306744cab2ebb5a1d8186af3aa2ac7c4d55ad19ef27dd9baf236e178a8e5df798ca60c106d785dc7beae4830ab966241f3865e66526bb7a0d831ebce3ba0e1b5b90aef09aecd68cd64d19e8386d6bad4c0a8ca135eaebbd1118515d7a0daf1b8186f6e2f63ebc3b43c07998c2e667c39accc9fee2799e9a57785a5486f47b2eeeac69f3877a2c3b4dacc8615b99990f6bb86e5e28c3145994d728985cccfd43728b9d6158de560af9dbddc32ac370265251d60df588cb779dd85661d7bdcc435baf6b3935e3661a2bc35329ceb73a8f986f3adcd877cedf0f6bd07aee1b583543edcf2328a71f9ba37bc3f21cb3b5c5126bd25d7e190c1be1da676e3d70e2fc25fd7073e3b8f33b87819a6aa6bcd6c47c4bb36b106c57dc8a7ec3ba689ac4d12f8a6451abb8c7dc3edc720fb1ef119dc2894bb07d1eb03dee88766646f4a1e0d34731a989072ebf3e59c771441a0f7754f5c0f5f0accd6f8e49b2e4b9a23383cf54351d68c3d65c99c3e099c673109a4ce1f92134657a92f6a6e93b9a89ea334d5af57489ee66526becc65d220784d76f3055ca61113865c6308d8fb985e3f6aba272d5821f2188a881eb383eb298e9fa2ab0dcd6bf08838628a0c8a6cfbd0c4458ecf2b611b0dcf980c461c184cecfd6be35cb9f311da3b1a38e22561b33da6afae181fa28a6689581fde0fbbad44f0f8f7502625cdaafcc76112b515e8f8a593)))))) (br 96 (br 105 (k 10 17 0xc639cdbe7a2e5087f9438ace7a40381885fde7ce4422154fa3077f3d172ffb62aca255be959092c2a564206441570c48088d35d8a28473bbf9847a412840ed8931081911bbbed855e3b1fede7cf524dc926165c213c60b264b738720a56bc15235252dce396be9109c82af0339ef3ecd321c5d0f03d19cedc8ad08ce8bfa1969efcfbcaa865b6e2268a5edd2d40ce1c4ffcbbf6145a962d667026739687e2ad6fd8b5cedc8811fb0b2f060877a5f4845be18cde70dd4256cd2235f5708da8ef3484223bcd0f69a874e31093e1e73a1bb39c442a069e17cacec0f3bcd1ec550e34e7d8896ef6327e60317c883815f60ec0bd917987309939947a6a10288806757217b134afde6c18b711d73e76cf537864150cc1ad9f33e707afa21e60e3ce29c845f30ae9d74d056249c96fae8ae7e5045ec1e6ae73839ec55da7ff2cdd1ccb003a6c490b70715ffaf2c6beaef53fef09efe9a87760c7f071f321c6cdd7145afba3997d215b5cfb7f2a0bff6066341db8552e3ec9ebe064748b701af9f60bff942924442fe637f9f68fb7335fc84fe3907d1e2a072d3ad0850e7c76544b071513e2a474a78f6399112ebe7321e70a97c853e31f645bc21724b01fb0710c9fec459a42560c3b1b22134ec450cda10c60534510f394a6b89abe08af9af0eac434d55a1dfee0d391afee2aec968320eac03954e84155e32560c6ae553fd9ae465afa241b486fdd3486d30ae9ab00e5539122bdd196b9196bf28078a9c2ff2b85bc38ece1c8cdf107bc94edc381b2c0ae1dd806970e8f0569479bb862501f8712894ed6e23bdee9fd1e20f5c0412ec2b00bb4b0eac2a76b7050196a686762a62b852ae894de11c8950c9bc553ed8778f278686ca4264f2c3b8622b74d23890d9427a68553cb2ddde330adce702535570de673a92610ae3034a8427f5d040e898798385bef341d75a08c4c4222825431a742630a2d891a1ed347b4e4658b64d6fd101cb454cf72c6f2b951273b78148f2f1bbfebf8812cfcb43b72dc2b90ef34d0dcbfc8f9c27dd92c959add0a236e5beb668f0b7fcfcbe29c424f8baa2ecd75a10cf8056d75280a514a3fcfcb09a845bed75d4fff5b6e158c6a53eec4fe131bbfeb614cfe0246f6877af085ec0a42ba05fb109ba530bdbab46d76dc44ddf3ef755311bd8e77b421e62f7294d533749af7ff7c19d) (br 121 (k 10 16 0x4b8069f066633bf20cf7587b9f2090f584196cc88ec763e3bc22fdc9ba3a43bf77fce533199b875c47bca67ba25ad16dfc5c76e6125a78f52ff883721ee5ff6627e7a41a1cb1d9ecdf1212c4bbef95496b628f4ba2372430ae5d030f4abc0f03c63deaec18b44d7989a0f7a969e07a32a88263e3ddffdd07c0f0faf03c3fba2e81fdd0a0eaf77843dcbaef881e63ee85fe31fc4299d00e11964cb21c731d41dd3f8823ece0edd0883bf15cbf12efcae1e5f85766e439e32439341f06b43bf7f0c79b31df66c38cd0c732cbf4625cb956cc4723bf838a00dfefcbf6eea2881befe570cb5e7c5a231453efca609ee486a37e0fa41474df97e3cd9cbf710c0c20d57135241c5106a52c8e1df8823653be8a21cb4526e01a1cb66bf7fd0423d23c9dd6b108f4217a04c7a6fbad6064422e95a050e67f7bd1685d22f774cd12c3d72e4b216b318ba8dac8896bc3cc253d8c8d685119e673bde5b59ae3cd4968c6f7229f96bf7b3134e455fd2ad3c77857822f621afaae7de854c1f1518ccc25f8a146696514e17a19ad55e3b7bf931eef312ee828fbb4a79b3744525f767bc14c9e1847ce3bfbce7492fdceca30fb89d9a4bfc868f5706e18f71cff36c9961e62f92b365b9258966788dfc4179d992ca3a62df8b290c48718695ce8c299f5cb374eb1bc4f9b06e53de9fa45f94d3e9c4a8ce97e213955f103c7c86798cc1973f4217223078849d74220cd5f14a1d942453392555844f44251cddd3ca00edf8a5593eab724a14daba29b84ba32d9ef5e07825c82837cd09c88f3730c670eac25f82c541099877ed621dfb58389ee2226bf4f725ffb80f3f2d7c4535ee850520e9e5590ae911f06d43aac885f86cd2172039341e6b2f5de294dd55889bbe53392532494e556765258e44b13d6695e26197e5e5f9135fa212dde53744fe9bf2f8bbdedb) (br 89 (br 145 (k 9 14 0x1f64bcaab37928ec9441e8aaf7c493ce1f1083df0efc0a345571310f465ef12fdc2bae959867260f59eb9502af4898609e5bf10689a5a9043969af134bfe087157af134b86cf7fd3792c97884f0eb92719cd2d62494bf151df112efd11149778ec978e18609250ec9788977e8887c47224e2970f287ba5e23e8380e4f7d54c7f2677d0ad3fdcd62089e3392c39fdf561efc65821c94726ba512e883d9fd5eae261844b92597bc25de27e2559db20ddf38b089119a78d063382b226628b96fcd133430f7bdc66f89198ccbf9313b4f8cdfc613a0c8b9ccc4f388678387df34cb506698e2460cb5e67bbbece2cb08322bf30a0fbfa21befc75c53c48f31d38dfe37655afcefb31cb7e21f7d9eb867062fdef78f8df7e0789f6c9bc7dd2a1) (k 10 17 0x20c06dee26b0253b4dddb17f6edff46bde39fa35e99f5c93dba1c0cf1377c392ddff47d724f6c962a5a168fef09fbc299395b65b9ff7fdd166419a6d2ecd2339f40edfdf379bfbecc7bef08fbfe9f42bdf6e2d59a45615a0856ec6e43106f627f12b9615da4ec7a71fe4f86150ce410f535d90c832b9737c483b97061d89e839737c4f86243713c01e30627926e3070c61d9cbd1ef8fe4fd1224875106a256f31da58566e766fee8f31580c66128234dea0c6734c5a0f91f82f46983fe3fc07ef714f00e3eb71ef88ac1cb0e3a3fcde2a10ef943bb708efab2580ff0e156853232ac8ef662ff9414dfdbd585b6e2d23053d15591decfe9a456e53308fc10e95cdf1c51c5714b716f1dd2dc9be66394e99959a7bbbef530748afc2d2201bf930cef750e81de012df78238ce1d7bc7ade21d2d241fb9789537024f313a922d275b91e2715b9d2defc5b818b42a9f8afe2824a48f62a757fca6f37b889cb6ddec73eece58f455df6e8a489a266f8f75ba6537a5eef28ba2ef16f153a14da64be23dc9dfbb438c033ecb550fca7da87ab18ed95c389f8b57a3cdeb513c8e7c5d4fd0e5ab7d5c3e208e35a957bc07d6e35a85315de11089b289f8adb28162e17d4f871e83e6b9f0533ccdeaf7a909fd1962b0d9827ca80e1915f98439b70095fe013d523941c367f4e23d716f76d61defe51e80803af7804bbc598711e714ae187f73bc5de2ce871c8ec9a0ac3b5e20651477ca7f6b67bf08f452ff7e3d930b7bf5a80ebaf7d1e2ead61f1143bdd3c15aa6f70219ace770dae7f7d5db1bed96f8799b290679e89583386e4e5a832ea76ca36520f440f89ced74c8a26883f7c5b815b37bf0fb15830a67b15de746341919b28a1e7e2b6ca27e7e120355e8f11498f3f13eddff28c7b710690efe061bdb9b280300c31f8cb43806e72b12c0c83feb7efdb28efc1957c4b7ce2830320fbe074598060df9c655d3f2baa0ae3201ab124aae7798b43289397df16d0e07c403739bdc507df39cad980fe7018d10fde68c1adefe28547a03156f62a74c767bc0ae8f0377c3d9cf0ece0c665bdbe2b048cf1d19991449c5d00974ae51e655c9e320627e673200974a81aea64b00d65259e603339f9a307141370a0c9e04cbbdfe30d0a5)) (br 85 (k 10 15 0x1a5e98e5a8c3d6b034b846b4e78c51a78b788c37b7324f75fe316ac00deef106571a5d957bdef186430a98da5698f7e885b6e3d7befab66318ac50f4ab30098dc833d73169eb3b716b58cf483979c5f71ed0de826bd4f0f59add113eaf7fd3fb48f78b2c2afe4f0aa73a7d9a51504198fc9a698e667d31d3d7d57bdedb03bbc4bb490552d7d15078e913c279d3627a2cb02a56b4753e3169c538e2b474e22b2f4ff1921929e1ef313f8cbf71ee9e9316f150e392d3ea7851c163930aad84f5944fd33e4f8ed3f3dd78da483e3d9ee9fbc9733259df064c1d744be559baa33178a0806c61e2d15721c7b41e0921da78edde8560a15cce30e712b77e5882c9667f3912dd96a6804c39cb41b725c9cdf0035aaa07930af11f4b4570aef8af240f83926faf62b2e283a9371c90077b265b93f8bb8706843982bbd2d676e03e0c08afc508b308d58461bd2a08ad0aeb0acb099c6b53914e32fdc6b866f11ccb38338888224d1ac8855f8a6b11ab27cd64b95ef088457e661814d7452264949b9ac570cc9439966f64c8a7bf11d3feb1851504773e113b930d7150411932ea6f113d3e4503bdedb389c628abc45b6eccec633a31a75a379d71688540d6e0aa33b86f4ac1bc537b8fbcb00dca713bece64711d033387068528943a13d144f0fb322f4284419855b22f44fbd69d726015d83e570378f3f2dcc1166b4051eb62ebb737a019cf4eb10423f6054e2d9ac14d9293f2f1c298491ecd7055d76f4edb80244453322078447ca8504d2ae672a1a14b0645193c1394ea6b8af5ee7b833fb22f43d4b15fb834d1a6ec0aaacc4bfb3edd88d559eaf8c119647e05663e7175cf9ca3956c18c78307ab5348a92110a2450dd8ae0dca9d083c961c6eb4ea31af8dc8320f248315cb6291968496d615157ad28f9f058ddbd3f877ec94fefb7706288afeee635cf70153df60ef5d844d6be08a708a8bd6b8be8d6801c564af85b148815f6b7f39625ff051fcf70697f6b66b8574e0af19fb5b22574f1cd) (k 10 16 0x96bf0aadf5896ccab49a1108bf664fcbb7ffce0fadd564fe685bfd6695e299a1f336df4c00f5c59629498c7260639ccd79c98f99a4df64c9eb8cd7d7b3196efd74c62b5f96cfdbb37a39c3e711db7d30e8f65874f4ac15a640c3e2e9fce67edd6afd9a704dde6f15c94f2fca615d30eafd386f7bc7e154f4382a9e3d4d2fd3af8f4d7df0575afe2d58bf1ceb8a71f717eecbf1f0dd2edc77c470e5f72ab38e9ef7a44901955989bc60e4c07efde800f16fd4457831a6e655a0efdedb9ac517f6bd2f717cfe59d7f4c073dd6f43b955bddff4299381ab7bf8312cb7bf4dfe089388f769dee29e12d871d5a7792f8ff01c543be32c15e5b325ae921ee5c9dfc1f7cfe7a1e72e0c4b7a38e49df9706cc5bb7bd7f2de0efe2a104e9e1483e0ef70601477e349f42983dfbd1a5e91eb15b6006477eb520c23b4903dfa110ad48cb1671141cb10ad8f3aa07bf16c441f5af82bc19072c23c1e99511c613aa58913d6c4b03fbbf34eb77c41b1cc6dd8e72de8c2eccf883ba428e98a6e6389cfcff91eb0a67b2ebe8533936699ccb009c71da673fc8efedf34468a5b6988d9fb8d3f72316ed5dbcde9f936684d2eea13c127a1f710857668e5f127cec4b9f136d90f116fcfdb88d148b2643bc712ddce5e982bc5324466439c5028f478e152bcb01facf14b396f1d195b37a2ddebf8c2f40fd325b2b46cce83bd1228ae9bc4446693f43c473213a137e91d3126738ebd8570ac5796e78724c88c74d108574dcd109364f8b38324cb7731c708e2b28e61f167c4593de153edbff0cd979f6f073273e71b50fcab66a4f9c935b396f118a8c6badd2682df07ad2c3))))) (br 105 (br 91 (k 9 15 0x221bc4e2df565b804292ae92ff458ff575b8945537cada48e2713b978743776c25954ab7165ceec5ba52df349f93f1576865f10cec8bab27497c42814de741da1121a0dd4f39fd59742dd367e852f15f8412a89d1cc164c5b6176010239219b69788b7ce8601ca6adf47328db0c9ce2f87877fb8251a97224bbb1744b3e14de0a6f0109dd8895e2572da4c7b39c9e7c28fa057322b7bc1a0a096ecb926d25703c34153f1963eef05155e76c156f0f0d0573034141c969f881425bb2f9e2c955e76c590702983f96212a798395c0f9dcb08954fc44984e552f8896ecbaf1280966a797c407e789c2db9ca5b5e35773f7de77f873a4cb8925c4774fe5f9e291ba9d7c29640aeaecb9805e7b2cc27371fd7c0528ba84cbeaa59db73e8d20ffcd2a45f213968414509116ea2e5ab733dce639ff3a7f7bb4b3de165530716ebcf7732c83a68772c55384d731f672571dd9070aa7ab0229e58ae68b255742a15411b839d7a7b7e598f179510cb77ff8e327d6c04b9ffa709c1b6e58f8f31671e63dced8dccd0172486d8977327ff2dd9159a5d4bc45973164affc26a1668bc73af97fd39fdf5cca668cfe8bff890ae2f4fba949611b22a92ee79a4b91cf025d8132e457db2a2ad486e3ffccfee72d3802944d1cffcb3a39998965d84c4ae676adb8cf3b1173068377767b999a912ce999cc733352843a523be1e1ae573fe134489b8f33fa2cfd211f4491056965e3be7891b6f7f9) (br 94 (k 10 16 0x3ed51f11b919bf89afe77d45103f5a19b6adfe2d39014ef68e4899a651ff1aaccc31fd7246df16844cdc87f541f10daf54421f734d0a2e3f5f1c387a34e02a086c435420d52d7308d68da70f5d218e5e41794f2728573118da7fe76dc210735d9a31b6b997dae016b9bfe74114501f5dc9ae33c2af82baf83ff4fc427412309442ed44cce0feae7954550a7455fa4b9fea6eb6bc9b40f1a57b6ffd70d161c75771d88ed733606b98459e5e1f8ed9e07ebf82114f4bc6d8e2a22fd70cf255e1906cfaa3cc1db8346c899e115a50e6eb997d0cec2633145ccb71117c3e20e9a00644cd78079ea4e22fab2dc8367d54306f1910bc8999ba2f8676131988aa4f1074d0334d5e454a1369caf314c72ed394ed501f86af03f5be0a1b9fae3684317895c5fae0e1b57eba907cd7da198fb5d688c71d70f108d05cf02993ae268efe68cb76668f8633c157ccf0547ca0782ee9d73fe1a54452576b813d7e7f9e1454af03222dd45ae4384c3b05516ba935e7cd732628d75ea48ed0361189af3bebb3fa08b99ce513479f4fba3f6d501a07914f4fbce3c225373771b4e6180c5239296629771300dcea27d3e80e8f13de613aabcd5c03c916fc4f5c7d22a221648bf49a3cab5205e476c969fb573c86fe347e8883fc09fe7cc798fb7c298ef1e1f81ec78df26d1cf1e11299c80dab9e1b5f249ceaa2691774f3b6f78c6632f07ad2203f9caaee17915b06199104d6bbcc8e7a51d96e8c4623b7c375c3ab1825e577b7ab0470cae0dd735dce7c7741b1e06c193ebd189f5e77d76650e86fe6b993439343c9f1a064e5ae396bb32fd23bc06efc91c8ed3ad179b1fdc8b71ed716895dd1b30c7c8720ee856035e1588c43914e71311e4ed3f8bcf3c78efae46cc885088d85739ef38768f2330c26e3734a4337a69bc765730456c64def3c781f0a770ae7301c369394de230c1173d36f88ce96e919773795de6be17c5f1a145e441a218d66517e880ba27b4f4b142f050fcf653bdbe15998d028cdce863497241a178d4a0a6c0a3d783ebf1157e8ba59fe851cedacc03364feb89f54776f0abc4a3b739cd535d3e554fdf9e648cdabb25ae0d7049ee7bc1def0fdaeda6f8db93) (br 90 (k 10 16 0x3b8977300637c03289dd3aff208bf8ee43e6283b91da7d969c01e37dd88ed1592f2f48ee6b8d34a308a15f640465a71fc865c436ccd7d9089fc75cf0cffaff2945b2da769b225cb92ed92d3e11fedbcf3fad96dfd39df3ea15642bf189f5e8c3afe03f7d87a3094eafcf1df289ba966c07a89f66d38966c3f1ff5718e5a15e77c8daec7dda06fb7ee9c603d99edf0f61efbf68cc3e40710cb03d2afb36e3fcf8774e11dde2db0fb6c4628512b3e9e6aed22b6cb4e113fa508838865afb203c47ec2e8784f8c8c8d93f81e461f836bafebcc6cd0d80f7de3375d03fe7fa73b6e1421cf0d935f327fecb33c1ba1c4b93130a36fe63e62d8589cb661d0ce264b2d9f0c11108ddb965be7dc9db15181b9ddd0567676181e1a37fc057bb8ce89a4508221e36213da36d828bb1448c3056cc2acacec37706e781b6a633a6367a10684b3ed96fecb0fc9f108ad927325be8191045dd9e211b976c1a28db08fddb17c8fa456c22571f3fe1e7559237fbb4ab7d5b33164239237fbb5dcfa9f1096ada2bfa4442634aa6cf5fb6e5e90ed44d79f1b44b189fc614359803944ada4ef696705630331b3220d96f2f1834b759c61e268902b4b8c25984df2287978c8a1036420644d21177b4a8f15110acf8958c0bf3088171fde1d980df05ede476c61aa9fcc6b9b02bbd10f354c4a0f10917b377ca69dfe3495d6a44c51360631958fe530a6f69fd70ea032b8d776b7cf2570ce827a0ace70e19c8bd89a0759c25e1c3391772263c95c0da4578d9d58da87ab8ee267d9636910190c45193fff5c2aff94d3e436df2744f233e4ee3feb95b23e94cee1dd47b77c8aa8db5fbc3dff013449cbe1087fd1fd55ec5d3607a7fefd850490812a8fb525ce806129ff885564d25ffd50d277cdfb037fe75ecd81e2d71e0f54c9a7d83c9b5642689390cae455ecf13ed13acdd945ecf06ed7bfe5442ab2ad84bc6d34ba0d89feec269106fffbe43603dd8141ebe08aaea81be30df4ed0ffb6433ab03f186cba47ecf2374d9dff6e3b37533b3cdb9d2cb5cf20fdae753466794f9de3f2cad5ae15cd7739f0682b30e1d19de88ec48171869df98241be30dd0f3c144ead1f8f74ea11f6ec551573ed53145aef78c2b84fc76598dbaf3ff467869447736e615cfaee44d7b31a2c7130dc1b0cbf3c27b0a883cbc6f74ed5ef83) (br 92 (k 10 17 0x2dc7b715b8534f85311bdef3ecdea992c3fb742bc3def15307f6ecd01bbfbe51379da5af430621a31abe492e1e692c861b28cb3a8a30626fb7659192c892dc4976f8d7a1f219af9bc0843bde610ef1cfbedd189fb76f0873fbc9fb7799bd19f79a37bcc534f8b797f303ead0c18236e33d0ef1d90eac43513787a11bc3c76abe50ffc886b3bd6e6f5b94cb7774fbc823c5e734ef9df0fc9677e19d50c1a6b988de4fb10f983106be07fafc42f79aa41af907ae1b06f3387bed1db96e1679edd19c402476fe4765a5baf8b46d196faf06e6ba2270635e0f7433c24ef02b7fcf690638f39c5bd78dff31aa99aee737993cfc7e6f39c2a0fe7a220f5c83e7ab661786ef3d40d61092b539f8ff7e8889ef3cd5ab8609f965b64289404e397e7d44ccb7d9e4b42f135c76a98b32dce79b5e7c6397e77f28e225e0fcadd6aa96f8b79f21dbf06be1e42f396e3371fadfdebc08e5de057d9ce4186d7813def6257d9ba1bdbbd6e36ef5bdbe531282fd155f393fe5deb79f46728531b9bf960c5a050a7cbbf9c14cb554077af79c6405b71e6299cb3fbc7981e7ab8e8f16f8f94764a1658f30118747828b70a77cb2cebe4ab2e8a6f22d551b1e7e6e597a3c5f6f0fc6f299c67de5340f3ec29ef36ec0904bbeda1f8ebca17f9428ddbc18f4946778e5def3388b6dd74e2deb79f095e603e79dcff8e5de255d02cf811376ef5029ca09da6c72a1bcc5338fddd3d3fbc055f3b2500a9eee9fdfce8c1b834265f102788c1f53644d51e3946d1ed3683ddf1b77325477843ea0d05763ff1397d4d823ba84c46421e213869664ed1a649b069df2ef3a805f53706fc5d81b6732489defe7f227cd884ec4a36ba7dbf94c4b767f37e788ec0fced1bfdb8844678b6ff230ea510abbcce52306e329e532c86d3dfe7c2b609845444677b7cef5f6c0a07e0c5bebe483175fc283bf0e07aebf9bbb3f90adb7014c697880f5d31e10ae87e301ebb8407aeffb70608f847ff1041d8fc7dcc76511756e3c5d30b1a10f18e0c0f5d14ffdbdbebe1ff69b27d69f61bf306f50dd5f3b5a175685d0f514a6eb69bb746715b96f37c3870f7ddbe31f7c5298c7b83397d9f60287e419bcfd906e29d90de19e4a20a07c47302e3cd5c87eedf34712a653164284253e2f612bec0922bf15b87e2df946c5b8130a6f3e04bebca25732dce7687e3d41409b5707c9747819eab76ae3b473192b9370ae0fc7dbd87c96a3c1f8923b4729f9ff2c1752a8894ecfe7614dc4feeb68da17d56e6c27ace0af3ea3f94c121ff3c446ff6f2eda7) (br 100 (k 9 14 0xd29a5926a13341c836f08a7c2ff37bd7e853054b907c42a4bc502839193097ce0311cbf91b43fd41173252a2508859319afb21050324c9634148f14e349160e4c2224e5f3a72d85422e7969e2486f234191931bfc91db7996c590546058393973c8281c075d115a77fd03ff673a0c525ca8f782c98d5dea72eff205476f6bb8963a980d07e413f9f513bfc18149f6878f5cf09affe60c798397ab24c9c2ae63eef107fc5d730bb4df0c3bfe9324df77e9221e7a472de8c72dffc0d2adfe42a15f27f1e62a8de77cb1bc1519bfcbbdbaa72974dffc11962bf43ebbefb67918fed9395f496da3779f5bc9322b61518e44526f527cee1415d2c0c96f2c6478a70fa46646ffa711bb748ffbccdf22afc8ce2179973782b9be4774b4b857efa1c23c9b4b5ee3215ccd966fdbfcf515d2db6a9c5e488d27c7b3f91930ee0e5aba160d984bc42de29c2d15e200607dbe772f89c4aa74208f9711c52950280ff1e2d3b420a03caa5e309ae82bd90504709ed0a61143d5c23134b67bfe8f22722cc89a59dc184fad4bb21414d98d767a3c5573a30108a7f5e33bff8772c07da3f1eb433c72c886bcf8d13fb412c6cd19c48605d9f52c544652f499e31a7874633fe4779ae11b5eccb92c2468fc7afc4b26bf10a6d7decd2906661778e8f1983ff85930f32f88ece41fe21103f8607844eff94c1bfce1e7a3ea8e7c79cf55fd3f92a2589108f81acc97a48518537388622cddfc829b3213bffbedaf) (br 101 (k 9 15 0x49f386be4ed145afc749c52f06039cc0739a134fd06fb5c571c6c8b21e211a0bbdcff8220291e7c6713491ff272c0a4df68f7fb73d65c097d67ecb989f9b803a0884dffeb8433f55889eab7d3d0608e94cff5f035a734841a0bfe5f14e069e43f88ae1cc5fe29fec08a17300fa5b7eef3789cf3e20dd2d3b9f69cee66d07cb75a3cf7f183931c539ea1db9951a48ef46394a9cbbc9fcdb773e63d50e0cc98bf46f79fee60ed76dcf5f29cde79075ffbc3c6f79d236ac26bfef5b826ffde63931a791fc0fbd6e1def5bed37adc540f493fd0f3967d27da1488150f0d084ec81845e7f749bcd2de545d2df22e92aa21de908658a3a5cc77b469ead276dff41519bcba6f2a6f1a0bfc1ddcdb4690fe82f9b61a7c88b6f8374a3b60a3ff983108ff2c4bfe1fe4d36fd65ea801d0a69affc512dfd7fbbcd2559def34ff0ac84d16592e39324c4b8da4d3bc0c2b2ebf8ff560c165c7f76213b121527554a498a24afa08a37fde6f112bae1d4e743b7c96464230dde9aaf311da434a32bae0600d65ae1115c53cc26565ed8b40e03c6497258a8380f19b217718832107de69347ad12bbc9a8807956fb609a87792e4f1927062d150360c877ffd70ffaeb442b6943d92a1969f8af) (br 98 (k 10 16 0x24c96e72fb2944197918e7462f036f8ef2c72f39317c83799fe5d90a392506f4518b38d08844b4fc65547f4c62f4bff7813af2a2fb2942755726183b71062bfcfab71573e44a0d4626a11786f837cff3497fdde0e45e77fca98dfc155ee4feee4d28e7ccb891cd0613fd9f6c8504ff6cfa9cefe7614cef641573b9fd742c98c614dfc3846fbb75d668eec6224f38ee73b3bc476f263cef5b9e42ffda1e728a2e5767f3cc55e60c2de0d7455e538b78320f95dc3b937a8ffe60e5c27c65b8ee01f19decef5e6f1dfc259fa1cf0bed478117c5e66f2c4d18fbaa5bc98fbbc84fb6f65e626bf9ffc958367561198369179c88c287e0e02ae817ff38420a6650fcb705c798f016cadc3f72fb2dd060bfd39bc05dffcae107e4a9c82a9fecf53e8369cc783ff0b665cfb1642add740afb0beceffa06ef01cb74e17fed015e6dc7aa517407fe143b99ae813069b6f65f628706851060bcacffef739f0e60707ff9fdc95c398502ee9fd6e43a4071158c1d08c685740bfd7d91085e0e2b9ae636966e7ff7815ba334280628e3fecdd334bb7832597dbc51b7d24df096ce8f01ff8f33fc58c90699515f2611c1ef1a59333484c6ab212a1ef1affd818cd9672212ffddb8762f3365a50a97fec5e426772d08be170894210fd72657cfb2b8c93057da7d917c2b951da299a0397e45f636692dddb8373b8313ccd772d09ae5f0367c03f32c2ff4fc433fe25ce625ded3ff137ee0c0ce1317d3ae81e4fa7b1fd09df67cbbfec851fce4ae13c97ffa45d233fd7d90577255fd932da1df7d78693f0d0bfd3f13e89d341b4d7309d771e398daba9c3c66a77d7206dcd340fd743cc1f8c1f83fb5466a71cc469d77eedc33775b9152f892dba5e2681999ccdd4b869152d7f112cbcc9dd770b062a65d0d34af1d99a505fe2f07adc2fbb854604904bf2e1a3cd152d79a44e1e4b2ffd057a3d7db85f2b334b0a0ddd1e739f9585e994df96cd2e39300f5627bc82bd203afab4d2c94382e882981d53794d374beaff8ee1a0a05c615fe0a7b5c405e1d1856d270ecf1857faf9336954036d33c64fffd202cb10bfebaf18f4df3f7791) (k 9 14 0xab11db10993998132c9767b7e7d42dbb3ec8a379199dc0fdb8edc2fe30ef6d184f96dbe42d911b9c73e324c572a68de67b2df908ed827db21aa68de67b0e5136c04849b709f996398d28c8cf9b6efbc69fe08bebe538ffe65c3c774bd59f4daabb73ebff923062ce24840f59c68cd2e7710a7220d1358c03cbcfa5930cd2b196d8c8c8db8d21f9dc60bfa72a93dbf93f9b468b3f4ba43fe44236f060c7aff4fa06440d15e7c9f11fa4f877270d19ffb40fc23fa25218d932b8c7264f9186fd034a62a9fffaecc55e8f15666db0c451872553ffc2795379919f3546b8f29afbb6326bb377b7bc5d1a236d8de44b2ba31b7b3931ded88c0e4e5d37c98ef6df53e1cde6f229f2caea4c4fd96f12f14dfb4684fde46de8f31b78dfb43c2ed96f22b639d388cae6f5bd79ffe63421423207eced84261fdb7f973ecab2e87e084a87ffc1ec89414876cb7190961a891486a28c83c980968aac882ff02282762983eba212bfed8298a9a7f478534fc67fef10dd8046ad828d1f8d2c9eb896842adca107015f6f33794c4a8387264fbec14f29fb5e3277d2c425443141ff95f8af)))))))) (br 120 (br 81 (br 133 (k 10 19 0x71aa539e211b332ceabd633ece0d763326bd4f50c9104549c759ad7436638257f5b4edacadd47334cf99e6db92962a6994a89ad9a43df0f0bba6d71a1562759f756ee9cb9d43336ef11526dd3089b451730f13ecdb4e7f4736d37ae2bd259381eab3748bd19e1139d7ce19910441d657add44beb270abbe1a6b69cbbd3a92c07cff58cc0fd6462ff0fa1b6703f2786bb1138974f538a79f4f99cc066dedb59433961be20da69cf3c73d7c16ea3993da6ef88443a63442dde53a8ab5966eb77c663419917bf4962af7ac8beabe3671cdb759b8bee31f9d2c1bc40fbd0ce7d6bfc88f44fb3b2198f866f67f7d9c3f91d63f91668201eb7bc32fe2d43201f6d9c07174a910197fefbdf796e5bd7627ec807fe441fe233c97ee9e4fb884bd2b1ff792dc44f7f6beff700d3242699899322b382ffae3a480fc1c22576bd663d6da7d9e2da6bd4979fb203453994d13e7f88136cb3b319836d94c5bb3edde6e870fa44b5e238aedb0c9c4dea46bde5af1b69e1edad48467ffc3cc32b38883ccdfbef13e6c12579ef6ac0de207824378b792d9eec0f5941f55f05e98e96cf31d2e67bc3d5b3626fbf14f0f5cedf2e2ca5f1d9ff42bcf70572ecc6de201f6ef4213987f10fc6f7ab268acf1388f45739ef29a7897bc072ea28da590fd3fdf8d51ea9363d1c445a99589a19dd9647bbc5de2cc25f19f14413c467b779b02229cb6637b8cd2411da24ac4bcf93ee5c419c8c99e3ef37438de6ccc065cfc67e33235603a581ec7b263ef2ac1e4fe285797ba965c445ba824457d9a1cd2fbc46ac07f2e5ecc5f669ba8734bef11abcab8e222f3333783ce39a7a88967787ee797c91bc22b56fc93eb3d166edd68c5ed312fa3acde4d1373469c5668e6bb2e1e12e7e0fb75ee982bcfcf4efee31e7ecdd635ee9acdcb83d5db3967cdda3dc69af2e5ece7c924f30329b7317e5c5d45668f73dcf69b5c926b0692ae1b6b8c83484bf167e99403a326c514bd3344857fcc2f1374daf44d79bb41bf73373cbc0c9735af67c41de9a685df76b771f7dc4bbd29d3a1c9725f5af9183) (k 10 19 0x6f7d85fc93f4e36ebe2f04f6c3cb713dbfa24365b5e3ee92f5b819b626ac692fe0f79c1271a7249dedb5f76394bf78bcd9cc83bf5b16d651c57e6df53cf74f9cbc403a907ddefe0d7ce20df15fff06c3df53c4a11a28ada6c0ccded072db1366336d36268717efa7653118567b838c1195ded38bde0f445fa0cce26233757bc0ddf99bbe226ccdebf37b4227bd989db4d89a1c6f662fe26973f38b789db6fcd8f7dae2bf1bc8c6e5debbd10accc6fd2671317e1927ece4fef37576c1238afccf46589c2514da11063e7f2f3617b93cc55fb906eee635e0ca476835f7e11e7c837670687dbbc35f7fbaa8244fab799ee1227d5b98075efe6bc1dfa109cd8f3399a3b4799cc6fd1da19f7032724e1b0de8ed7a1e65e4f541baa243e109ef64bcce2e6187361bd1dbee9f6f3c68fbee3244825a6038bca6047de918b51a419dcb5aa67cb5e25af7be26983c3df7198f60f07f6dcf735af0ac5e091acf1c44f48bf3cfe47ac1a3fb3fbeee409fe198919f7db5e8cfdf4f78977af73dc7af7b7713dc2a767afebcb57ba3c7299ac6fd68c7d66d6f407ef00ebddfb8e36a5bcfa3f037dcde2f0c9657a19effe0673b5e970d478fb4f7027ebd17db8ef8a70f71f7a0777e197b6e178f992ef8e99ee332f03e981f17bb4de307a235b4dea0c5d6f0a28ed8790603ef1a60cbdb7f43941eb69cbaf81f5d7b8bdee190aa307cfa63f83ee152fcbe2b4de84fdec546ff38747bc5d1afe97fb9acbe0c2fde8edc551ef78d34e5caa44f7833bb5fc6ac455e0bf1ca64e1452d7e981f6394c158ab69ce5650ec4851d3393ee48e65c51deef05e8ddd32f3dcd31a972f8c89c5ebf2fd1fe98bc37cfab398a7114c7b8d2fc733cbeace41cfa1a5ecff9ba3317d2c1c071ce58de2b774c4b6677dba0fef0684881b2c8cd34b913599e9cbf6b4b3b13e61d1f8b5c935838933f77e82276038154c029e3e1da934eb36f46b771d83de93d3e72f1f7359672f8d767fb65c51db34cd3221a6e666f5c65814c9c9ea42a960de0e9bd13c9ce497a7fc0f0d81477e7b85712e457ea207c3c365e9c1853271cff3888a9efd3c55bf83cf426b69918f64be269bdddf288dee7f14bd020a5edfbb363b2309ece03367225f8f339e976f7edbe684bbdd3cd8345e9e27dadf8bc9e7d47ac4beb35cb3dcf70f36b597b90535204d8da4f023ef43b365e0da908fb97864bfff6e17ff0772ebdea108e873dc76f46bbf456e9c394db51b044614bdc7adabc6815f5ed474397e972f35fd1937e3452d6f747d1036fc8b6af76b5f4f06c47ac179ea7db13e7c6647de8712fad7dc8ec443d5233b5bf02587199d8d94d7d5eff5)) (br 87 (br 121 (k 8 14 0x2ff6e3292dc7f4a4364c7250d0a6876114b08955a7f1ef09f87291480744853d8c2ef0ffc2af1280e96e44aee1ff9d5659ceefbc4a5be0fc0fd283816a84f5e2785961ff5d789fc56baded3fcb3767dc4ade259904b299df7a38a4e0ee96c8299df2ae01a9de2c94cf396bed40d225b9c3a55e051081c21ca51c92ef085e602bf01f79cfd8fe1c2a7822c780a879be0894cee35796949602178713f0d7727e1bce0882c5f76973c60e787e3f3448ebf1c9745fa244a65fb74bead1ad3ea64732301ff9bc994b2fce1afbce7e92c95325bdd14f7c2fb8946fc6224a6e0292f0eb57eb) (br 85 (k 8 12 0x3985648b77e0a6c0ac904224274fbf0a6d24fcc2de54b98d9214b708fe61214de38145b061cc2a5f59b85aa4a260a63418df847b8d073f23da0aad25c1759b9adf46c831f60d8dead86d2e8e8707b8d072481782231535cfade3e10b4f7192f0686652802fe378a25012fd758f445ad3151a6b457247aaada6f9a1693b4ff1a42883ac8ba70615c411bad0afa612a08ddb54bd1a568417a215a04da7eff43dd30f3d15b73eb0377a4e32afd6cb91) (k 10 18 0x23635b7f319dd44619cb53fad898b724c72ed942a02fec7a25aa598d696ac63e2b9a3d067055a2a6314f793f418df6af72d6a60502e397a2348314e3033a5e33ba8c76edf37c5bb7bd7f2dc171a0f4406fa5e86f8edcc61737e9bc8c461ef7f08f7ee31a785f60cc6fe521405b53e82e3e08b3ee38bdbd2d794de6ce70b8e630506f1c6be1dfc2a30292c36f71a0caae639b20fe9f30a8e8720c6982cfe2829854659961b7a698b54617821cef779a33de5ad9ee3e1991e8d836f53fc259c1628ff438f5c70e32d43e29d72afbc18d3dcc7f4341ee341fd9be0f49c65365d12241b9c9c2aecfd057a6b0f37bf4e215ca41b9c9cfaf47f570ac52141cc877b2ee503045e8460ca40a55b9e5c7a8301757ff52ae53af5c16c18233d4c52f37bf47a5215cb6e6e94a1ce1edc6bab18fa2abe1c3697439c3aad4ef1c408368c5a078731cb7f92c299b0d895fa90a2d07c55e3c0569b80ade14d156829ef2d5ef881b9e58f703a6511f87c07fb27f7c249bec70502f7f4ab94ce00d9a1d17826d08c2d11f2e8f47a2ae48c48738fef59b61eec98f7d581f637b5908c557463ef1f07f1e11188c7f44475625d92cdb286ca2cd0eef82db2877ef82c5c2590516a5c1e8bea7c3847eca2b8c7dfa23de5a7e462b840aa93f368be98f0890d1c763b2831b4f7e7be7cdf57fcab1f43e2429df167ab374bb24fc18d69e35f0e3e0a62bc3ff35cf87b676b3971d5ef5227deb8b79c82c83a5bd2d7227aaf8cfcb507dfd6c184b03a1c5240e374bef93f092bc620c13667c0337a0ce7e6d1fe7100cd945bf3c78e8528b56c3398d6c282a95f417f9b5064aa4fb369b28c7df6d21301bbe946bb4c4db4d94eca4b31a518d29b2a93ba8958c2d89a59fd285b653e8b52f887b289fe4d07c4dc6338fe27eef9be38bd01630dc5f8f907be4a3384aba02143d371e952d659bcc61568058c7a5aae80b18ce630a765e1c46fa6f01f5a97c414c7f78ce5bfde1cded66d277a2df1adaaf37c4a0aef71aae6ffa20bec8c942ff1ee530df6a0cb52d47cff3e954e88d3ee7d174efac2de6fbbbd1dc7af6a4dc3d52405fc4aa41c46a1d55c7a4623de3db79be7bff5b56634520883347fb1f7e598c8ab4dd0913f8a84644233439173857fef5a7d150f772da4412c7ff7845fd685405da83de6f2d42add105263cdf7bbc4dfdeb6ae26229ead1137bae291083914f56fba50144a41e8c4ff937cde6bdaaff44efa122226d7f7e7966f639bc28155605218cbd81494022bbc690bc3895150f39bce259d8f7d0e6d2537e8e38dbc4924429eebc385fe6c6af))) (br 75 (k 9 17 0x106b216ec8b68237b77aa442da693b0beec5fd214f992f1cbe86fc2123c71e9b8437e96bfc569c5b40a77ce832acbf702a0f4c832c948a7f96fdc83cdda38cb264978e1bee715baa2dcd36213998d2c157c419079bb52c0adad5d6fcc6fba9441863def18a7f85bf1f6341bc6834a3dc6bec5bfc2f1029bdd8471a7046dd86405f74f11c23f05d88e15edb2c8650ef8c4fdbc18b7f8776ee341313b4c525dedf42639d19f74fe21f32c9ba7c66e94ff1ceee4503a983bf0355327db42068520dfcdd4f31bf855bdf97e4ab79f08a346f2cf4dd25fb98d06eebfc42ca78eed219f70ed1c5364776ef6de6859733749cefc57e4516efeef48b7770da9c629009ad5de0ea3d7c15fdc3d5bf7dd19ae61dc1df8b3ee597b6d4b4fe638ada76916ddbd003b7772983370d3bd06e65b16a7699df88835277bf1b579e1e96db98fbce2bf0a1b58f8aff7ad8d1c3bfad4f966d846b5ee73acda9ee5b438b5e70162db9f345b3a3f8a5024234cad6587a99463d32958f775de3319159f2c689669c554c0dc6830ce69c59f8b40fb54697899e7b849e65baa81f67e6034b6c1ba5da8684f7609e0eec4868374bddc79f7e846f832120cec48426f77c4b719eed0dfe31c56e26346fb62350e6326819f08ee57674788d0f14b56bcdaaa7ade2de7d6c05b63d66edf7dd01bf70c86d3ed84fb6843df7b9859f70cdbabcf0840c77b5787ad2a5543dab5e060e6aadea90f6ad7db852f4bed8a56a31e7af85bff5) (br 90 (k 9 14 0x3496c627e0f6869a6d66e3f84cba7d6d7a506d7992377fea358dfd41dc6dc1b6f42cae0dbf741e780a9ff52de784af56c8ee9ac34bd23ba09c26d8d3dc477abf0a3dd7fa64e473c67db33e7c6785bff58abe12aff746f1a6f4abc5bdf841ef0da5735f8ca418f4d97838deb3ee7a5f6f3cf5023afdc6081c073bdb7a0dd6e0f079e16c8bd044236dea0f3f77249f5b93eb6345badfd0d222fdeee834419b915e6eb3c2b1b5e591e978111b65fbf8bcbf378edfd4365be2b1b5e3d0880d7eb4b16ac00e2eb35914c7ac8ed047696f8da0cdc4a1dbdb65f85f99ee5b2d82b9875daf5079208bd18fe8ddb877b6048df25ac8afc2c5cf155e62741a89ef64ee3b1100ff5fc0244289ffeb294c20ca3be4bb6918f7e6eddeee811dd7a011edbdf8d3b56c975fae69ea2da5de828bdf98bf16fcb27cc562dfce5bd0f9bd97834a3df51e906335491d4cd5b96f7241d5e8dc7fd341cb8a4774fe7a2aa7db319bfdc649101ecbd0dd3f067f2ac37026445f6f7db23df7acd58ae61171bfa7035f4adbb077f9e2c88cb9dfbf3d4378c940c4bc625e35bcf006b32e3781acdb4bf3009afcbfb70dd2c897f644af51b2845eb2c6e07157a1) (br 84 (k 9 14 0x681e3641ee8149fb216f13b292e9ffebd2863dadd0dafb20abff5014d24774bff50298508db730682f11a4eed30b7f9e2ffd434ad23ba0504629ee77b6e60d11d0617882e85fe83bfcfc95f1ebba632d52af1e81e5e376f3cf7068e3c3bf915e08db8e76f3c117308dbfa86ce2febd2c52cb8bd42d2283dd38907ae717a1dc327a4fb79f93560fadc9f5fed16affd47316dccdc7bb44b5243eb0fa6051b377334d2efc34a0ea3c696cdc7dd2476e48b67bb4b66e7d052fcdcbf98db9202f15faf8bf0bfc7b8457429ef6dce2e797e1959264a3107c483227fbf8a17efc4494a8559e5b37548bee0eaf59e835fe9eee6906f51c4977a5fbd92e5fa32fd2e05e3141c0522972ab42b9c56fb8ed063d5fe687b92593f8defe291d3dd0328f52f2446569ef5628b4d34b1a0796858927ba59685f7b0bf3e2591e8ca08bb8467e29c4519fcd1dc9f6dccd73ec50963efb7b22a5fdc6452281e5ff0f6075aaa9f7f9e12e15b007ea1bc72486e08cf8acb86f7e1b845440f449608bee5c4908bedea3706f8cdcb932fb1b0a6999637bf9be25c06940d0f63361101fa98d9e965f9b0a2ff19c52fdc50f71b3cefa2b3c67dfe39604a28d3627c5319f3e720fc4152cd33ccb9c5b072e01f89560fb36d2fcd7a1) (k 10 18 0xdeb669e8f12f7ff1a2f264346e36ff5f3e358dc5f55f47b241a3773e2716f592fb69436cfadaf1697dffa8c602eb23ba1691389a76c68531de0cb4f7b6359b915f85cf19f6c6eb7adbff502b4c1ebdf88501479dad7af723ba38d5028178ff0292f8fb84b7bf10a22f41e754ee14953ebf83cf12f3e35a791db02dffae4af9ba6efa96cf4dd8320d54de78ed9e1a73b79ae6fb628f6906dfe8f068965d7ffd79ea1edb5fe782f799117adefc6f255f2ffc0f788dcf1addf15b3c8846568344c6c6af25d7fea06e78378fd57cf534f3c1163e29703f3dbf5ffe6f87d4b91dd1c5286805eca71772269db283495df69ff5e2f0d069791cf0ef9edd0f65d7ebfd74786b23ba2d9a6abbc688e799eddf5738a1a63d41fd4b91dd377d461cf72de0c7311255b7bf4f525361ddefa5a6373f26ac7a8ad3107a61a3710714c902c5d64768be253ded9b3dc947b6fe8f7b634027a1bafafc7ba7db0f41fff92442e780dc870b7e358656485e27bdb1da0d2e3fbb372496d2e36635f85c70c70bc4d31dfbdb61c2d64e97b97e5fe38a34856797e7ba3c735a7dc71fcce2c3af9ce6b0513faedbd38a7e0cdc7a16bd7b8160f24d37d4b9ada50616291dd1a56bfbdc769401d76fd7341b97f8c715ad37be398c6e1bc19a72c5b3294e220de682374b907a62de2befb91dd022b777d4fe7a27db1bfe808de9f6c16ff3dfa44d37b9de7dcc7a83155a625ae6969a5fb8d0f9cbf709fa6a9b028f0923d96d3de628ad0bc44b45fe17fe9a6360eff3c25cdf455a693b7a3d5967965bc9f27b94a3d79db11adf6b9aea49bacf3745b19d1ef31c8a63d221a4bcf18edf4b8921b2ada4a0c514656bce6f8754b169b1f7eca946e77c56049b1be7a922ada4a0cb5e714361e9bc71ea5e3224b9c68b33e55726b8c79f39b2a496f8f64693194bf3e235d19fe4f8956d3eb29eac6e6c80365a754455a1da5cdf457a465c3625bd223bf37d14367696f719a672559c92ca78c378339d553f3efd7a1)))))) (br 132 (br 87 (k 10 18 0xf52c8a03b5c8c9dda6c9636087357898dd58899fe6f893de282587724b81c8e8cb586f5cd76a37cefa2810f0d2ed474a6432d5ce21c183099ae13f618e8bf863ba3131328461fc3071af0c26fd0efbae3b1937b77884f682bdfac6f29b682585cda8db0dce749ca8abde6b19c32744ab9be69ef8eed697177884234fd108c67ab2a344cdf889fbbb85339966c55957bfc9bfdc2fb955b4cd3b77bf42a6b150a7c53c37561c757213715a71cadc2b2a24de6f2d5a618286fa78544633b90d5f78cf57130d90885caacb7345f557bc6f824e4de5aa7e89bdfd0837de3756533e9e44274a956426d3f7c5a94c14f7d58f72d4a7bc55c8f53c55e1e613de2a1131bc27bd79ee154e147a791219fe854c7de09479131bc27bc4e55785aa32a0d7fde142f69ef909c313c9c29b0208fbdb76ffba3b48a3dd3c154f69f1fe888bfc8e131a50539ae5cd61569fbd6ef7e872ab3ada4e1d4cb6bd37ba444e59fa1dd872dc5749b2fddf0f488f5cfd0f48956fcd83bb6f939bf2a0f8a8681f96151bdf4bf1863d045cef436373a14d37bb9caa392a76fc7d1bb77108ce95da0287c1d55f75eee68f499c23655af13f84bf1c3d8a1ddeaf027d10ece6cb2da9663ebc2136ce03b57c75ee4457a23362fde8f6ad791178bece230eaf22698e85f875b92a36e1068d8da3a6f823cc36bb14d69659cb7c7db85e9c12262b728dc53598fb70fb86d2e4bee9caf9ed461d27109198e4204114d7cd74d5c0f5600d0ec2ab6652ad821f86cab611ffb01c251e0393dfe8f4300a17abf884f84936a5e3bd2c84fda978fee5fb58e2f339d2f3e777a0d6e86d1315acc3f78a159ca37b4d66d08cb3615b5cbc3466d11b08a6af58e2a9a7cee0df711b085757af5c3b8f9af08a519b7fda844fee4a1c15e8a37f0df0ed3a3be461f07087bea1ddc7253ee2787f880e3baa6fe04fed668be6ab873ef57ef4a1e65819c1412358423dfe6f9db54251be3787eee0711da25fd59c4bfdf84da2173e40387e3941ffae0508d93fb93ff94ebc77d3261da6dbc25da8c4a373cd5e7029df028fcb253be61da6d381aaa37de0229fdfbf4c99bb4de93beda96090a7df6dde26f8901557a213df6d3603f008ab94c733e9579d264e5da006ffe9df6ddfe4de6df211f12211fdbf8a22f9089b42bb8952d578a70a51bfbc8228dfd29f5bce2de03c27d6ff26ffe6e4312a3153fe2281a1f996bed42ca64e1fa1b46b0e23e1de4c9f76a337957c9b46828e6ab2fce1125128a6c83afd6738e2348a165897e496eff4fac22cb570387ebd29e4fa07187cb329e5821f9c44caf09dccb01f6d9265b4eff1337ee66c7f3663e7c84fc80e04e52c9b6aee3f06d3de6133a1b26fdbe327be8ada3429c90387fae1b433979c47adcf78b224958f0cdda126c0afa5912996438b29c628170a08234b3202cb8a3ea3974e57dcd2ca29e787687e4df4345259e4db0802737f9bb46d5f7f5) (k 10 19 0x17c6f9f396f71d3e91dd2f084750df4f07ad613f34265f93fec30d3a313e513e294c158870f74b5c4c8a0ceb3afe19bab0195d88f438825fbbc30c28c3e5da3b2f1dc30adac6ce097bbab3c89f0cbd0868f2a30aceeac46793b87a1c73f9e5ef64c91ee8e7647b4bf1148c674bda7be4d0f0c63b4fc83637cf7c94f42431093ef25621c25e2a195b5c4c8a30f0c1bfca6c1d517cbdf26ac68728df2ae2a30c9073bf04ab05218a3946fa37a156fb17244fc5d3f75fcf34dba3dda7757c27ee86e7dc91eee97d5c50075e9e791ee9e07f92feee495627bcee97c54234fc8be429e00c75ddee44c6c7636c39abe4b4c3a6b0f34e5cbc6d753f356108a69e5523fb8743afd4c9572872113d9357a3c50fb557afe61313da60649f57f61911ca8635c38a8c1a36228ab94c970d073bbd30909caab2121b948455ca6559441c036d775e14c7ce187e35e8f7287b0cdd52132cfccb3caa23cdcfdc07786873d1518d653039caeebf87077ab7f5e7cc2ffcfd942ff9aac1cab777a268f4865ff65f990cbeafdc08bcc91bfe36c5d630bd17e8856763bb5afab4262fe5873e9778232dad9e37e797faec8ab22379beac7cd452c310f7f2e795422ee110e7579fbc146acadaecc54602ace69bafe2ae1a323a40a05113a33775a765385fcb03ce8c90dc0cc7d9433bbb9a19b928bba079ae130da7334d743fd1ddac76ae191394051bc972e68e5c96bab325ca0eb939a1cae6ef9d4ee3bebab0fc0d860d0dc8d58b7d1c0afb92379b173fc8591a4bca1bca66bda794e3483ec9b4369fc851299af6efa1c2894c9f08d3686d389e872209bbdda87614b0c6f86b227bf9137a542bca87786c710887e62fab0236fcc07a100d5afbf0533ebbbd12d0affdc1b87afb20dd0cfb9c3832eef40dfcd56f408065ec36b167017bbb673455a511afc4686c8ab798f4e8befc84729ca06daf5ddd8bfe0bf93ef4ab5e073c0f592fcbc3215682bf17a1e08be4ebf0cbd17f0d191b70babe234a3dd7c971c4afa1d0414f361f35a57ba23d1e9ff578612bd8b5627bfe687a3e17bd368489ab848fef4eec3142fc26e83a8f9ebfca2f8f47c4f36842855be87ebc35a8b989586afb80a9e67afd86286d0847e5317e6c3e9e2f4b0c39fba7dab8cdbf070f928f0db25859a420561219ea621128640a369ec3a3f32fcbc74bf2f8617f0c453c94da692e5e5f9ccaf75e6eade8be4a5d1e7ee252ebdfe6abfe043d00fbd57374a62f2fd9ebf145e4b3613db758f44fd37ff30f4534f1efb89f3f0988d9261da00ebd456a9ff6185aaf67a31650c6bf856cf00d7a34f3dc4f0d5e67a3fa17e260e97e27fcbf873fca374ac3d86dd1caf74df83d2b8b9e1b1597f0cc7e55f57bc1b5e33d2d18c75e8e02af02dfe1e53f87c2f19c251c47466d34afc6c6735891a069ad3f244f0fbe94cfa9f441a470daf6b1455593b70c3006376eb3c7c45965e09cf368409e1a2dfb59b06efcd3afee6f9f5)) (k 10 17 0x1fec81e0bd36fc8abf0ffa3870717beaa65f85f7e3a4ab8775c5ecdeff85fd9fe5443cf27ccec7e17578186764bfcf17ff3437a4318ff31ba1e12f21879dddfb1ff34bcfe3bcddd2ae7f9831fec8ff648914019d59c63ed922bd9e14431b1d90e5f7c67140f5598e4f0066c486ead98e53becca6771af2ac0a6abd1efb32ac963729c501c0733ef9eeab69c5863d1e8f7250e323d64a1838563acc27cb01725eb4e2ee91106cc632a3d8f821d078de3fccbf5f0760e1ee867066e5a4b0a32e51aef62b0c865592ae5ab19ee8f3febcb9df018d759609af1903fcc07e50f747b5e2df9fd56bf06aaff533b9e8e1c0d671b35e94288d9343f191bbeef354374522f9b22f17c640e3f878bff416280e1941a0a14c0ff62b9912a829c35e6b978462ff0bfe614cbe1a2a3008bc0f5586a883535fdec5ffb06304cea11c688bdf9bf2326e8d883fa4d1572981f8a2467e686bc8335ffc53d7b1e965aebc55fcd1519f412597bff060e21c64b2b56bc5f32e5913dc3bfc32c87a5f6930d823d2f21c18ca377e62541c320f2632773f781d9614da77e334a00c37c17a078df941918612cdbd10675049666bfd31b8053aa59d18e4b21df64bd3bfcd00fd3b222f9de63419d31e1b90e5d9437d0451d37a477407e90f7e00bd6627f08f598f574e921d65f60dd58f52b30de778e531d8dd581538cd29dc6419df86668a4579e4f407adfd71d89a8d443b95fec07e388a1d53e9061e25c877dafb37e0ca864a41883e54b9203d744dde03f4d4aa2057f02f90329743c160c2ef2af370fe04f7407a7797f37075c71b97f94d9dcfb70e60f9107dfcebd1daa92d54226d342219914db5075ed3e20dec8ff0e85e753c9f10e327538ff91fc20c09597d5cb897cf09a821fdd22179ba59d229fd2d78255f2ce80b2fdd9d9f5))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000000000080400000000000000000000000000,0x2807f040000000000000000000000000) :=
 (br 127 (br 137 (k 10 18 0x1386e27c90ac50a277bfd148a454280e52f7fa1da945d61ea945d3db9a01b5cfe37ff63d13246e965a2b9a6908cdaeb817df4469a5063ba90737c8320f4e89079bf768de094b6ca44c89ed3653be667da44c4cdf5ecc03128035f9e3b4b335c92eb1f4bd1f9924a25d1669ad7c4e9ff1871d93ebe8fd6e17ccd339637fa6ba5d70645669438d0ae4649ce5ddbfe807d7295fef0c66156f26f96adf17eaf094bf5f83358828a4b065fb5906576fd12fdac07a897e57835ffa0aff7b9f4560f361b1006a80568a8aa05344a7649955d1ba81241299eef750488212533d8139f0da9fd388625318c3de39a197cde6f259f97e2c9fb82f83bb11cf601765faa0168803df5f5a345d80f12b42707da9c955d3be0a314df1698f7f48c3bbf0c7dbb15db9a33749afee726963f60c7b89d895c15298666e72a94ed831928714033e86ebe922a91f619ccfba7dcfa47e6945126ff7d3cf379d04ebe0215f435b4cd0574ca72659f7c4f9e649dedd2b41234bb6ea66456aef712cfc06d30256dd5fbe6d834109677ba9bc2b1333c0acda5047b37a684a5a1d7ff3ec4b6a379d25c1fa217d56f4d1293e553ff0339fe7e68e796da84d12c7effbe4865e6618c3332f0fc63a49f97c0c2d7d6f01f7cfedec3a3f3f9c8c5e5342f14fd4dde24f218a699e0a4dfbbfdd3cd4714a2f04b3c626eecfb1040ad14a508f8c7986aee1fbc1a811c554d5d8f317bbb8adf78a5c47a6bc1cfa54d06b183c4b3fa26b8a22a7ae9574d710714d4d66b0c8960e1afc985f3535de44fde34de790f388b7c890dde5bf5e5c2d351c4aed70d88b5121c14a25130d9ed4c5a094adf43affe06a5dcf120963c174ec4af17d2d8fddc2a7ae0ab81954c48e7dd040a30f5c3cf67d6a0077abda3130d4d75f147b9cb4e289a4f071044d9f9ae78061dc0ff78a7b83f048ad787b779ae4d271346ea6e3f4d8af411f4e28a26bbc662f350d469894b16d7c882de6f3d8923d6fd71ea703dc8c5bd36dfe86b86be1076ad0da87643cc5d8e7ee68b87bf4fa9c1b81b165bd84f0d8bbc2ee48f629c5faa4413e8e506292e68a7ff4dc5c695be3733e583815cb1215c6c415e3137e58dfbecc1be78b839698cfc1056e5a624ef92617cf699b8a4d3632e2af3e8f7723365e9ff1bd3cde5ac53ee7f912f4c9ffd48de9e13f7ff627d33f797c5e1826da89a1bbfc824139213778aa0ff27e09c904a097d3cd508b2be7b35d69261ab4daff950575d04c3524eab9fc93aaeb44fad44392713319b95228032ccaff123bffdc3e3415e268a8bc572d4e2714945ae704f69f1e27d9938a864d34d7a336b31e1aaaa6f9b539fa268fed4c63695f1318f2ea7e4c6badfe6e541ffbebcd7375afa7d16ff2a820977c89bbe1995b4f19b80903acd37b157d8e349) (br 129 (br 116 (k 9 15 0x25c705da66d0bc6265b51598be4ba70617d8c2efc6b2a5a630b16acc4a2ba60aa9da35a515866b00df80718589359ad998c0fda758a516fc2c0c66633c8a2f21feb00df85eb8162cee1caad9c86b0b07150205f9d7413972d9ecf7049d4c844b8ee3410e44ffe5c5275ec2c7f277a27d75a0a4172eb7fca82a9c0b3fa98c8fbe1c036bcbc518f1c72f7410089665f82eda5126074104aad0c8e3ceb94a080713813efa18851dec2c7f7ab420c491c067874be3fe027f83812a0166686d313fc2912042749e8f0cfbed3fe421d538c14a0e3ab4b7490b4c6ab0bef8ef8580b41d7373c85505cca55eb98c824f69fba54135e09aa4165b124f279609eea86bda865e94725faa5a630eaf1ceb5f8593382e34af6b0b2a1b5497ea85e862e545eb42f024ed9f89fbd97efc195a78c2c48015b55e1d280b892aaf62f92694b463da2fdf859338b45bbf0b4ff70b455133874abc64952f8b809259faf0e4967e12c359758bc3291f18c7f901252f8e5eefc2f5c688b0641ed075c6152f92c1a18976e9956fc932d168ab5308f8d04c6ab1eadb94abc01a1c72030c7b4b9f6e63a017d9ec776e3005c80200d49971def91f18034384a07df1761cfd798c73026341149ae191d17817b31afdf85e1) (k 10 16 0xda4512cc8fb923725db6704acf6b1f4c2e4c8c4367c7d668b6bac0b59a3c4cfa27c43956a6639b84d7f2a1dc0fed2af0b408d67b4b3e2f18eb1888e2e0431d616a3b4c08fd5d33aeb5b3a4affe544a3faf810bc8f7bfb18b68fe82bcc25f56df18d7f56e3e87bfb6ef71e1ecf8f7ea2d6e9a6d2d57b9c4efa9f18d8812b9ada644d32371ef6b37a331b8257ad0fa192b8e8cc6e5eb62c2d5e5f7db7fe035eea85ffd9ab417bdff31cf77b9f4b2617db9ec7ab406709b47ba36766fd0ae4ec2623cd14a579adb50cbf9943a176b1dd781a5fb831cc0b02f479adcc321191abcd2ebd3414ed1769825aeb41296cfeae6996cc806c69f0b5e9c18c0a5798cc4ce36d6b0bd71ec12d5c5ef69549d148bce84789d7f328a49c740c5e23c11ef76e11e11e940ea84e3081cfd7b58596fd8bcb4635e162f0d17d8fcc2242dffae9420dac68661931e9ca57ff0e9fd7a69518f25ff9fecebcb383245b4f1fafeda8da54472cffc47fa7f31efe8e16276d08fb3b1eaaf0bcd71a54898dc17f75db0fe9548d4c5a4cacf5504c66e7f4a9c4a0a8dc957a7d33eeb12823cdece6308f0aaac5b3958045a4b8c23c47fb67da253f952d5e2f4bbeeb6617b68df0946ebcfbb408b409fe4d2afb322ef7c8fef65a5f251e8c4322713bd7bfa1697c1cfa2f00fed2b116fe86d03fb4aa40d2f834bdee4c624ff0fd984bf6c2c08b5288fbb6a9f6fe9548876cf5fc0ddb54dab4608acbda69539a63db59d0271e9c01c3f62ae1b617e44a0f53ad1f69d2ed0a46206f226bfc5a55e34d38937dad25626e053df669d795bff0c5e6528bf622cf67f5f1947bef8e541cd930bc77e2f18f1f0631bf179985de88b1213894b8f796ab9b59b848b1a3d23dec3102317a18813d030633fd63586ebdedec984f3f06eaa9def927c4f7e1749f8eb38c44ebb6941706af726621ce9cc578d4efb6bcade7fae18db82166f726047ff231b713d4dc3bdc9bd5a07ba1c7bef87bc2091b0e7ebc0203bffbebc0dffb67eb4d75b16fc80d51178ffe00e1b716eaa516cbcc7f8c78f5bb74113f01aae01c21af77e015b3ceb8ab86bc12094ac48b5b1bac2c0b82d68f6ce2a9edfc3231e9a8bb380569673ff1f96ef6f5788a6d7ab69c5e59c061b12d90d8801876ea85df98f2195d5455c7c5ade0c0b12d9c0b2d41604480ba1d079bafeb9)) (br 117 (br 134 (k 9 15 0xa6ac0618530d54d9414afc784304975c04a5744a6a050ac64c796b998c6d8a35cf4d0143cdb9e0b9cd6eb8d74bef8290c15d5f4d7914aa5a5a4a2aa6c7eb886e6449b493ec5979e9c61d6e798e505af1daa66d2dc7eb87b9b2b040ac7e102b3962ac73e360859d92813bfc2dcf0bdcad2242c99678aab4749a9c056273eafd1675e04cb83c57cffe54662b9fd1674348960a29a60bc25b8fb9f14ceeca2d1d2a9e58750c2332e0f1695c9fe81716f6b70162bbcc4640c5e5a245a9c5a576bcb8ec160a4d3bff1ee40b0d7440baa0906bf950efc7e86ec87f42afa390bd71fc480b3bc3762cf0fea71144868ec6e638d448ee378fc0d2a0dfbc1349b5e62cff4edde1d5cf1d83c9c3b862e8197641e65aa01625d8a867890b4e2cfc109abfd781a051205410b0e51354c71a540b1cf9c391239609cd8f86375692faa1c89feecedb368dc2b9e1716f3c0c559dfd033b1f195203cc73207bb81a713e78e49f634d66f619b925ce4c66aecf8a1e9ca407a701e9f3c4cf1faac5ccd3407ace1bf47220a6bbb75463d32140bca77c25c2b3b1e159932022e157545c966bd54f9ffde8964b2b92eaaf16f2c96571576e3b03ab9e017fc081605bd837449770d6ea41571b3d5cc36f2ce83b7b138ec0eaa68768fffbdfb) (k 10 16 0x20595c65bb5c6d660b2a1b82e5a713202265395c62e1ec0c9e12967cca21ec32b38f7338f04cb8b01d3e79806c7eb8098e5db8aa19a7b1a1930930cb1b044fa7c31642605c9ae8b54759c02d3c7fcaaf17c052c54c7f5f2cbf162726499376d17093e7555d33391ffaf2aec2dd69edf71e7f11c1904a7fdb609e2435a998d0cb00e8e092ac320651c5c47e05ea9ec4a78163a63d5b9948f8c704d34b1231b041903aa05beeb8b4b3afb53495ff9524df6b627bde18bc122ef747126b6dc124f05e17278deef63e8ad59ee825590448b625652d426ce1042c571ff022ac6713e38499cc33dfd0cca7277863b6c482abbc31db7ee7d0efc7f6c7701fb2a91d565bfb0c8b80186065ee4c1d2ae4294b47ff69e7b9f7a21d127b85cbea3c5e7b84e97b219a4d59bb492405af4b0b92f48973fc9f3914c5855b9072a8b95037172f5297f78dde78963d91f6e386e251bcc98e4a37da26cbb3849bd91f1c2d64dec8e2fffb381168f6275ffbc6390aa7df615db8c37019d3949b9d4370ddaec5c11f6aafe99afa3a54fb15c6038eff4f6e44f8f6c68fce47f47e73eae3b81b5e49371f67bd2f9e380e6d694b932584bded8d779e0398d98d224cf61def19008e51bbbb90321313539501c7dd5e32633b03fb01eb39dfd1d89c0fec7d776ea8ecfbc659cef3389f4c8b8c6041f3ff89f02663c4c2d252e9d35fc85f40c9f7d13e9ae75c2696a03fdc9c11da7fa2439763b03fb07773f4b39cbbb68ebde8fb395bd30580b72cd3a03e7d69ce0333c168fccf058900ccf13a53c33c0c9bec059d1abadcdd339fa49f17fed3e3049d815fa1e5daa24ece0112f62ebedb93e05c5817c39751cc723f0556ea9ec4a79c381efb31efb01935dc63d9288e07273e6d21654f982dc3b1812d9ecb6d7475bcf8164bf785783b8b3a078baec0f2792c33f64c015e499f6a808be762f410f770baecedbf709f37d10f7fb6df7543e8139900dae6e8e4b1ae8eaa6f9e1dbefe8eed8fbc2b6092796bc1fa8ebde96af735d2d38b7d33316cdcbe162dc09a736a67dc0bd2749f7bbd18702c99c076dcdf1e7a04da4f75ab4f0427e59ee14a16db89fec7b3b93c6bc7ba2c935a0b4100c052dec9f7b85f24d9fe98c379246a5eef3ff85)) (br 105 (br 153 (k 7 11 0x9667dc99e202fdc43898b8e9fccd05fb85717e25aec5b85ccc7fb71bcaff746261c7f9ee7c1731fa1dc5cc47676dfbe14cf862a277fb140effe20ced568ebd926ef9b0602c059dd5f9c0b1581651994e1c5dc5789a2999bc774c61d15849e5a17ee24dbc6bf96b9a3bffdbd9c185) (br 141 (k 7 10 0xa84afb6c4f14387ff2ae40f7d2dc67020ba5cf73fe916ddc5c3cf71dc5fe8fe04578877e53fe90e697d39e0b82f51fb56bb19e3b8f02c5b26056cd75b294e01295bf70a6b8f345becd7015af663c7b03e2d480bb368ae1ed4a6a7ceff402014d079881e0239ed5eff8ee171dcced5c9583) (br 145 (k 9 14 0x4fcf204dea4fadf6c936f1ded8144a8abd9fa712449b7cfcf204a45d0bbf8efe6dd533d0602ff9bc9417167e793ec181106ffbd4814f274f39f6c99c1d459f9bd4ad8a56d1c2ddacf05e99f1bd26f641ff179e73d073e20d9e67a0e7c3fb7c7399f0c0b67cf87fa420f45fc8a0b67b0f127d94e26d5a832da4f3d1ca956fa3b010521efb613fe2debf087b59f7817c4e2dfb4d2e27077e788b0b02dec947bde17f876bcb443de43779e2e22d68fee4a89f93327fef08acf8caa88724dbf242ddf13fa68a2cba31f2643dff5dc1eb8841282d78a39fbe284a0bfe0169e1902dcc98fbbc3baf4a02af1cb7e785c5116e40b933eef1edfc5a0b479fd79f8334ddea46f67a10f7bfe8102c14fe1d6aef09fbcde15dc27ed36bb13d29d1bc1986fe8927d6fd705c8a86db6f80f798a9edd354512abcc4d3a02e6fbfed2674f886ffbcc9690b4fcfb7ee3d816b3ed2a8aaee43087174eaef10e19f7c2d78937d00db0c93f2ca553d8ce00ade90b4f37b245953f0bfe6f1656a65519cb6092de5519d67c90b2e498f5b01d217e73c7fde7f2a7f45f983344e4c7b7937e8a4562c02f0f3c320055368f3802a9895768c300d5f36dd89) (k 10 16 0xee83faba1ba282c2963d046e1d0bdbfccf077f8ee3a166bad1eef39ff429fc77fb068e0ac6701598fc3d04fb1519e0eac836f2d20ca80bfc9ff2833eaac0bfc05fef33f63fd5c1511f9946ffc15f2b7561e6ae796fd031c427da6617f807953154123fd83d733db42dfdcf02a7cd7295bfbb7248ad73eb7db89fbd9c47311c71eb614cf0eae5da9c6b83f3f48cf1db611d87fe33edf07dcda6d15e25a16b7fd378de191be6dfe1f9e2e2691d16ab1abbdf3cb7e8a4ff8f18f5db617c856865be0f0a544ac7739a5f4e796a2ae0ed1aefb26e3cc795efc1bb05961aa9ec0adf85784d762e559f6cfe41d0a382ecc2157ff33d67309e6ce21cc21700f9029857ff2671785de5fe7f994de19c733f55875148b816bf3c05a2ff290a37f9134abdebece0601575672d95daac594147be0886f73f8578c3bc5e5aec7053ebc289c4276032aceabf3ff87f7053fbd79bc0356779e2fae710a5654ff0956ac31866199157bde57d9ce5389687988ab72c300e98ad7bb3ebf916faff14fe034ff5c04a4296c5f54aa1580d78e7ec337a4dec5e762fabff9fee940b16f93e817ff787d020cef0096c957f2390a553ab24df40bd872f3563949ad81b700f63ed42ae56fcb8a3805c5e3c045d02ff95055c92f109f6c02b6e44d01fa34e28cd0450ea9a4d28d3df0bffbd65105df348ffdf238185854fe397fb90b25e20d94673fa503cf6feef943a38fa8e1dffcad217e67ebc8b179509ebc2fab7df7115b482bffef0a92f12acd10f7d1bc439167b4abfcd9c13ad7f80b6dab6cb63396a6dabf579e4fbee7f3a55854f5c53749fe7d559b7f811a66d8754e5fe9abf784ffc02ffaf00bfebee92c433916fe1fc477c8ffd8f0e62c8b2388f3f63ffeb847fe8b2a5596bf40ad7600db278e45c168bb9116e415f217b633cb885162cee404d217776c0ba09a5d9bc85295603e90bfe0f7ff796cb6fe940877b67f2a02ffcfc41b3b9aae2da393c04173537637aa649812dedd58cebc17d525b609a2f6c0bdb8b762df927b916e822f0ba50a9e9763493778f6ef44410e5492385d0ffc287a6702e7ffd08782e0c9ae0b95fe4f2d4fe174713dfd35d8776af55ee238b8572d41727fc080b2f35f4ff1c14fff810eebcaad7f74dde16f4fea6696dd5c72570ad14b7a6d48a9fcfdcf05f54d2c95a82055bd8727ff922cfe8b7b134c526ffbc36517e79549c5cab933dca77d79a28b347f852beaea3ddc189)))) (br 93 (br 153 (k 9 13 0x126f601f7138b39befc42a3e2b4ff34ce547f73f9ee4f0f88e3149dee7bdb21b33f0fab4abb2e22e01f145ba565c7f9bdc45e7fac4e771d01e3a5a8527bc77da6841712a9327643fade4c87be30b0ef9e68d343be5926b3af189eab698dfee2def03ec8bbb98c8b6fd2740e93d3964b7df8203d68b64f189da6717713bfbead17991881b64e3fd390c075b0d24b25ae266beadb0fc1f73f9ff79ff8e9378b79366deeae5c72c6249b7e319a121efa55b12796adf8f492e2d0f7d0d17d6eccd16fd0e9f30316aca71bf4894f00ce6ad95872de11865a6538b1fade580e45eb91763f5beb8a5ab7861f5d63f5beb10586586e45d479dd3fcb71822dd6e3cb1fb5d6e824f933f9cfac7b5a3b178c499f56f79fc9eb76658c2c7266127db7709e4d6fb8506f2e076b01e64d39616c99ae3b16117e92d6c416d897f309e8b0ad337c7ce4523f2c89116140b31f81e058b33fc4fc3c66c990f13347bfe3dfd0b8430e682818639ad3058a7380bcf152fe6699be34e38ff0a623a1de016163b230e14c9eff1469d570294f08ba4f01e0dbf7bf) (br 145 (br 94 (k 9 18 0x6f862a66fb7fc714293176dd916cb6e7bcb69c27399fadc98e2bc977ec449cfca404036ecc49137de92993d96ffc4c772d8c927ce3250a4cdb6ec8bcdb2e18b69324dec54d6ffc4cb6938c927ce2f67c30c16f4239931db7dbb2c39ce86597ccb2bc5f0f28f015796926b79e3cdb6cb0fa4316f49926f65bff1333cbe32182de84df6c7b93b21daf182739f0edfd7009497f6c7d0202dfb3ed97ea62480461bf67db2fd4eae38ed21af182737e3cb04b6e4db179f6f802b66d36543cf2daad16dabf4d539ce2df0c54c0b3f37dbfe148df270081e37c9f8fd0ec85eb27d79cfc037e4eca738b1966f3fa4eca9178def2e79e07be976fcf25db36feea6f0e6594c98939f80d901578b7f69e79e7901bf0052d9b61f804bfb6520133d7f6cbf53ab804cf5fdb290fc45011e6db6f3c79afd238ed21af1cc7b4ca1edcf5fdbf5499c7d10ecc989cfae40bc9d98b3f09e4cfee7436227b32c2aa6ef09fbce4eca901258ba86bc0263b945e66f7d28ed00bcb9e78730c9848666fc16da79f486abde49bd8665b238b7ff2db4c93df66abaac4fe4dec6f71599f9dc34131659e0a872ca4df6c67a1cb293cb7db0fc596782a1cb2937db61c2f4be3f559ed0f4893b259aaeab24dec71599f9dc34134f9f) (br 157 (k 8 17 0x736d563eadaca598a3345908a7e8bb6cd6b214c9966dc490432ccdae24886d7124a6c3fb28f6d635fdd7be2c8df24d6feeb2e433db5ac87e087aa4cebc67c32deb5913f8a7d9659526fb627f14fb2cb2a4df6c99feea33e1b5ac8d714fb2ca4df6c6b8a7d96526fb64cff7561f4a796df4435f3f1c97dfe1287436b28717e09965cf18538857df965c4d3bc2f8b50ec2e67ffc76c28b2ca1c62f14a1eb2af3c2996d629cf6989654c9de770ec809a2147fbf679fcc1b284183afbcc7da98f7203f47b431821efe1ef1ee4693a776e2fc9b414f6ad2c965e6873f9dacc35e792a93ffee47960955d0d5656c85306586ef3cb5336c8b29e4fcedcaaedeb17) (br 76 (br 193 (k 10 14 0xbf793c9eeca722cff26b6bcde2e2fc17f9178c2e0782b3fc87e6f00add92cb3fcdbe0281fe58245bd96dcef217defac39ac32a1b34c6f39e064f617483ddfaca73e6994268abc6bb22e2fff85c0b8de45fff10e30b96fcaeea1f9bd65e4debf2dd9793a99bcb765e7eea6f5f96ecbc8bffe86d65bb23a4aeeb6f9ced6862f430fcd65ecfb7ce25b0a5bb267be6865e67be6865fe947dbe52afa4a827bf05fec65bf26b0567a1af318b8e7fe1eefd6539bc159e86bde4de2ec38b29cd686cf5e1717ed743b342fb39e05ecc30fedf1ae8766a18fab73cb6174cf8bf6130f9634e7f6b2642b3ce586bccf6b171ff9c3ddf98eca72cb59270d79e5bc5f28f1e42bff9c5996134a9827bbf4e336b05679cb0d78b39e07eb1761c45bfbcf38b2f2c13dbea735a18f6159ebc793cd960beb78b88710d6539ad0d9ebcd62f6f9acd6328f3ae1b3417273cb04b2b450fb475ce781e7b0ba7d94631efca722c60db5e1739cbf594e0df316f5e17ca3c45bfbcf392d7e9cfabcde9fb58b8871e5ff9c5ab2bf4e2dcb5e4fcdfac5d8717eb29c5942fa8b5e6b17b7c5fa70b9f34269935c55e2fd385c84d326b8abfbba98c066dbef922cf9db5e1717ffc438c066dbef90b9b4b516bfbba87e39ff97eb29c5b96bc066df9358b893e72cafd38b72d79ac5fd94fe5faca716e5af04e19b6fbe4d62fddd58717e9c2e6b426993cd78b29cb2bcd62e0336fc8b29cb2bcd62e0336fcf7750fedf2a02ff22f1887c9152d785c45fe594ef237db5e67a7ed62e21c73ff2fd392d7887c8cf5953f1761c594e5bf217318b765acea686cf5e792cafd385c0f3345af61edf9f47) (k 10 16 0x5fe139d64b285178c72deb22e2d87b7f90e5a99edbc73f4c1fe0ba29b57ff32871a9e7cc978b29c0243e4bc2f0c22e1a2f933d19433cd94e1080c32de7af33dac5edf3e68667af3e65e67c33e65e2f67c3e749b7ccd7ccbcd664e7c3fbae931a99d439b476b655f0cfab79e5fe6b0e6353397f4397f9a0b927a3ca25b0bcc964abfebf3c3def37bcfd05ddc3f651cffc1effdfa72df9358b97e72c367af117c8ff7e9cd62e6b1654fe196f3d7dbe5f9ad7e328bdad7f0d9a7925af379c8be7b0e2f2199ebf572597b58e493524b6bf3d87179adf3432fd5f9d27495e099e6bf245bc80c9872bff9ccf2d24d6efcf36539c3b08eec684fff4f316bc49cfc61ddb58b8ffce5fa70b9f496676cf316bc7fe72cafd38b72d799ed62ec39e4bf1eeca73e9fde6d9e62d79ac5edf0e7fb196df7c85c39b639fa8b5e2da2f92fd39ac5c5fdb2b6afb7c6ffe6b1733d78de87180cdbf2c395e0a3823afc2211cc5e31c87316f6fbfc1cbbb639fa2d5edf62fc872c13cfd2ad0f79c7e86ec5f1e16dfc5d3dd94e5b45af2cb78b80bfc2e49a2f1987c87e3caca722d26bccf6b1702fbc15e47b1dc60bbfbc91693c6bba87e54598a5ffcc939933d78bc2f0e7d04ce717ffde58d39e58cc78578bc5c7fe73fb1a72d96c6fb7916c526bc862f947fb28b2e72cc5fe2d95bab0a2f910e30cd3927b4f31672ad5e4317c79e4ffce4324ec99ebffe9ccf3961af21986cb58b8ffce2d5faca70ed6e5af1db58ba38438c597b6ffe61f26f171ff9cfe5bb29c7f935b5e6f17f65319f5bffbc9bc5e7d04c615e45e31c916f6fbfc4e306d90fe8876ab717e4ab4317c7b0e45186599b5af33dac5c7fe72ad165abc969cd62ec380bfc2e49a2f1842f6c3e43f185785de49345e33782bc8e63b8ca55c0af237f1f8ee31d240adef3f752a39ff93bc8cdad799ed62f3e057ff38c72d384263c32ccdad78bc5dcf387d62feca39ff8b4e517e4969c5943966631c5eb5e1baaf2af3ce739d62f8fef9e4861ed0b47949b29cd6459bcc5fcea65b45e3d1d9e1ddb2c35e67b58b8594e6b2dd95e6b172da2fc8b29c7d45a3b3cdeb30d7965bc5cb68bf22349165396d268b5e596f172da2fcfdd41eeca71ad67be5bcf37acc35e67b58b9ad6543b3d0fcaeeb8f1d8d76fc82ebb2b1ef16aaeca0987f6f8f75)) (k 8 13 0x3c8093f3cdb609e7e84e17935b1385f4e248fa8b3f3c813c97e94f3f6d9ad7ea6a9c414b20af2715979ca3ed427bf2dd9790fc792dd90fedf16c296ece93f887185c066df91cafc14722fbf0561df75298d6e41564fab7e46b72b20a7d5bf3349b50438c2e59fe0336fc87fddd51c2718af0b8bf4e3a62c3c49f652a2d8524efde449a55596d902bcacb0e7912694b6cdbe31b90524efc0b953dd979471e582fa2d8559fba8b6145b643fd33e259497f6c43b4c9f9272ca40afb6f491667986fed8157f263180bca524deec87e3cdb29010e62dec725bf3f6a8b3fc9c8b5b5e172280a5adf9b5267)))) (br 141 (k 9 14 0x139cbef64f7e238cbc609f67940bed4b00a5f12d0f7d763d84f17b205ec91c8bfe5922c2eed2d440bd9238ed1617fea4878045b172dfbbbfb9e03cc4c263ff9cd1ec204c991d6544c5396cc7defc4ef70034bfe14cbf70fa670c7feb3fbdc96c458fd38c7df04efc3596e9270f35b10044a785bf4c7ddd89c7647ef79301e06d797359152efd8e30d2ed88a4c798f937b0a3b4f33c72fb7fee2d52614bf2d638e49f982bc417b2690b9a42eb7f82ec4201a796c5c297627295241714ca5443c1705f5e5c3b17fb9e2785be993c600adf396fa517f85031b7d38cd2058bfc00b9aab635c3ec8beb37054a2fb4ce9669304c5f5867a738acfbf04d6cfd26b67be8bbb0d70fe089f8425cc7ff047b391ccc7f853dfc3) (k 10 19 0x29ee3cde62fd0eedaac278b5b0f009afe401d49fe37adebf9d23f533985329d7de93f72c7eb62e3b794ff41dc592f6c3c02f2794e27e77534d49f71c8bfdf9f043ea1173e9f5ba9fcf3f6285e4902f6d2e49a2c174bdb22e870f1d98f01a1fef06643917116b7c110ade91756c5c3c964b4e2dbcf485d9300bcaaed8bfd866bbbe8a2acb75cabaa6ba1da96b1605d73ff5d0e4c3bfe864f21c590dabd5db0337a2cbdd4725be9576a76c77ffa1962d557e8067f233f5e7263cddf423532102a7a2c7f77576f482a4fe293b9043837c0c764fcedceb8e5e53db155fdc806ee4c726ea8921ceba920aeba181d9175e168e815879cbf8bfc5afdf26b172d9642e8417763bab615e1b479febe7e0b8557cca7f791279e2e3cbf9dd45d26814eceeb6ca55e09af02a650c395d012d95827fd7950b4c36431595879d17f915f7c99e2e309dd47f013b3badb28d757826bec7e19e86bcf29ccf1717e9c86cf5e17fbadbe1879d17fbc85c5979fe02c276bcea627790b91532c2bc1733d857dbe55957ab9b950b56463ce8bfde4cf1716c099ea1ffb09daf165853bc85c61533d47b3cfa424edb0d7dbe0caa1d0c0baf7dcf37b1ff0433ec9879d17fbc85cf27905fe76ab12ec893e2b33f05c2be7f5c7f2e93c7d0f1e57ff9f8febc7daffa170817db0f31e0b45d9ac7057e7d58199e05f3f823ec927927e0b097e0a5ff062cc985e4cf4e0843f3c5e180b328a7ccd62ab69732058a75310caad80be8d4d8543ff558873ea7ebf37803667e3ea66eaee1893464ba27e55176fe622eda8799cf30850330aac767750b36d268b6a62dff42595577dabc13efaf125fb3c96bf1e7ee7f044204c5619240f7d61e0cc8ec173cfdcf86021e64a4f280b86599897f30e4067e5961828df0c7f873f3e85c26ba196fe6ec5bcfab035fee943596f065c2dc33235e5dca6e1d8aa70553ad0c7c93df14901e7d5803d927f7f7c8f8578e4aa79b57daf05c6e01a5b5832999e6abcc8de5c5a8ccea7d6ffc2aaae5bb3c8e33b92d45275556ff6bc0658ffe14711dfefb0b4d77ec135d2ddb96324814bf0cac4f3c13c954609dfe35ff626d6bfb37d11c11be79f31beb0f67799c1dccfdf14e7afab8b0b759ef89a5559609773d79f69f391667c27cfdcf0e6f38fd965ca692e6b5fb1055d1aeaaf2e3b156f5e065c3b1e17fc9216cb5f964b4195df2382e09cc8b4154f7e6e2af2829fcc4b15ca21d6f859e1dfdce91ec4e5b6e7d9eecf7cfb1ec97f855f8496258561c3b965f9da3fef9f7c10f73efb31e67b7a9766fa32670e096086fcce248ea9847c204c2552c0a2b565471840984ae098470f4b8a40704f3cd3008aa385704efcdc608a4a7fca667238274e5c19c69ef632c0ce628e1be9dff049373877fadce77f0a65b6fbc1b9d5af92c964ab7824134cf827df2288aa48b89f6f8253fd222dbcbcf308c1024909b05872cb7adcdd652131883edf1bcc455c621ec38a480c2ac7ebadcdc9624670a8fbbf59608b4e49fbf828ebd0e3)))) (br 89 (br 149 (k 9 12 0x96b47b15256d148c5e41528ac50efcb5a4acf084a3154f5d8f29ab1df5a7fde16f2c97be5949214bf1edbcda971c17944a3fbd3f815a1281b9e5b3c20a3da4c47ab54e03a91c59e82293d4a68f7f31006954ef8a1693ef699d8e59553b95f281bf0e52ffbc7a7f02b59d5c986ae55bcdcef96939e3efbec5d84e82156f3709bbd2e11e4efb3d0569e5280ed5d6aece76b8efb3d07c8044db7071ecfefab099723396ae294b5272a26b5735da86e6bf7d9f24aaddc58549fde305d82bdf0ae799e9449ad64764fef3735951c9bd2d5d70ab781eecc2de55774a06551dad3696efb793170c4ac22caa3873bc54ae282f9e05f7817319be56f530f30af5c93026be7ad0cfd70733e4cb76222987ab14d4ef3576bbbe3169c52a6e330d34dde2ac455c71bedcae4c62f999f7c49a729cf09d48072649ef0c44b5701958b2cb255592b05f4c0b80dae5913f3ef809934e5217cf379ebbe37f38c6a8a6c958c42fa7152a1) (k 10 21 0xa401c9a2e1d5827434f9337a94211d24bb00cdf0d648f561ae6eb43651bef422e09e2993fd930ed48fa9ca6291615b4fd87560ce43294114cb423b7d208ecd7039e407e8b7f301e196e49769a79292492750aade4df5066400d0dddb22a1fd770ea79fa5a845c49161bc0dbb2fe072c77db1bece41aea7dfe4e19fdf62d7fa2d38dffd65491639aa4182ff623922fe8a516f65bb25916b16930a83ffca294596ec8a4f507fd982cf3fbed8b5f3170f087a6b00d95235ef1decb3b67f2cdb1ff78f76548ed14cdec993e293b71b58bab0ada6ef855ae0345a700c01effe33d2ded56036548d3b6516b2653f30c6aacbfaea7ca0560e594f266f2ac06ca904fe3547bfd8c51dfb27cd671d99841249d99f965bd2ddfc73fe7c3421da0e188bce0186b2b590677fcc26110e6b7f26730aacee7f994aafe1dc9986daaf78ecfb84d756ee21e3a1033790984eca8ee7fdea6721b1f85d5945d3cd5eb175e7f8b2b9d545dd677d82667adfe0ff2a3b43009756517557ac070083cabcffb1fa08f28333d658663aaf5907fe7f5c79feb6557f4d31c030c8ae74320ffe98868bac41eafffbf6a3d03e4cf203f5dce28448ba5094e9fde9e44b85fc7f4a8548f99138694c27a6ffa4b43158906f225ff161f73c439e50694cf762e44c8643fba82e427534a7621966112b31d8b8b2b7d2a12a1985d134519cc217da0be7fb2819d138a331d8bed0ecf317cf473684759172119c3b17cfc784acc434a762e61421dd7e0e760bef4b2d02e0e96764985f79687e226cc2e4254667f8b199da5c99085e7c9677eca4b3bc7f7cda0be7dbe6d67b0e3dd4661085fe61d513867cd0edf4a01d775287439f44d6f9bc1719c41ef3e8ce8e21e290cde4ac2cc2fb41d43ac34517cfe65d7199f4e543c218efab1dc6bb64393decc7d4d3ebb8b8870b7adfd99267db757131a62ffec3c218d538bcc359432cd667c376243a44d2cab1665a107056ab214a76970e4c16f578a5943f9a53b1650cb52157131225ef8a0f3d5e28f9a27be1a5620736cff27bcb757132268b2c4244e692959fb8d)) (k 10 16 0xc7f85d65d8173482487bebbd618891887331f8571f0a708b7b96aa69951161e2762effdf82ba63bfb13b58eff2fdc803a5b0e07857fbabbdf4c3d8083ce7eeb93144571d3335b99af498f019dfd71ff8af8e7edfb11fd657c77762f061ceb29e4c21b2a4fec4637e0f64d16f641ff6622d4989f4297ac59eb1da0c7d662beb171899bac054197c83c7fb083736321abc1107f47a8b0ae5258acc7ad8d8fd98ecaaff0666eb170319bacd6621df5dbe0eb5eae54d63d6363f666b170058acf59ac5c1d6622b3d66b17ef883d637eb1710e18b31887ac59eb20c49eaede73d62f63f410c598f2cf5867ac5c31663cb3d60afac5ec7f3fae1ef7e7b915ee6b09ae2d48539a2966f2b5c9814c38e61991b906c64b293df76b8d3f9efc5e62c6f59c36d99acfe24f471fe673b59afdce76bd71a13f3b59bc0c6be0eb9b8bed259b4effbc8dfcca24d35bd8c1877fde44893da127674798cb24e0fdcf25979b38d3319383661cf3bc839fa6217e7f5e4e0c52458d1cfdf7d638bb35dee1a127380e381e1aef589c0c93f329b40dee31f5b6ebc18bc34a6999234f83f31aea4853d1e6e14f74923df98f4dfe8aad312d727fdc68c9383f31e929bfd3fb5dee36acfa096b9c58fdc6a125b1cc7698c7c997f31b4c3e4a28d1a65bab9f6ddae6e3d1cedd581ba52d0f7d38b18d429c41eb9dc66a5f728802d601bbc196fdcd24e35d6f7fb8920d2fd107ae7f127712c39efb69e01d2d3e7c5bde73f4b2e23bb99176956f3d1fee36185556427d5b01b932d6f344bc6455bf2853874153b54a203c7448740e5c8304f96b7bfd0d3e47449f7dc6c38b0fe1e1da77bbcfd125a92ceed9eefe83931a090d3c953cfd251ee364e87228943c4bf486346ff727cee4ef74f06ff12f8e648df36cf71ec5d0f833e96eaf98bab0dc1ba1bb25150f3dcf40f2fdee0fe8f5248b74e6e14553df276a5956281e030c68020e772ffdc7df74f1dffb63ec9c577b2d938784a9cec5e692e12b4cb6cd97f33c9b8253aa5ff827cc30f097f30c598a79872c947be483af986097b9cd2f1778d04bc51bbc041de28df3f50a908f9a34ecb5e3916b66343325b13e69a6524fab8a75c066e430ea63986245b3d2ade2db9b7a50df6cdc670337894edbedebcb897211d93e57344a15cdc13371d85d37ab1d890dd28ecd6526ae29036ba89af2e6f9bc1108b49455742a23aaf7db0826b7cdf371c2a2d8d94a89668e66bd7275504b5e5c6beb514b0c3c6b9ba1aac4c9dc029bc13c8094ced615e7e1b2bb730c496e10441e0bb01393702bbbb9879bf46b99192f3d23cce714b24994cb275da155b860ef93143aed2df8614c516acb9f69bcec9758949e1f77509910e6b61f68fa21d9314649dfb2e92daa93c3e65d7055a7ef7d24d565a55fa339b28dafeb269abbf246bda0cb0d28d7325b18773d2da2d8cb0ddfb83b88764c56d432d7d264fa5324986ec48d17cf))))))) (br 129 (br 137 (br 103 (k 10 17 0x7f214b82a74efbd7325c73d64c8ac72753fe93a0f35b32f4650e87734669dd20f33a9d2def8b5065737c14cea1d4ab2b9be0df0ebff24b639fd8c9b7bddc3a80e73c97aa45a730ac328579275385a4f61c2d19664837320c13505eb79d65c5cc93d169923f86fb9e93b13188f3aa14c0aefe93ff39d00eb40772f66599fc29bd01d07f6b63be1d4f2983bdfab41cdf37415c0fbe35c8e7577c5737d3869c62db92d1313168421fe9148a6571e56c6f83eb7c54a7ae14cf3ae9fbecc44c034cb8cb624de2d1d5e7ba2ebc899df00cd715fbf13027bf32cc18dcd6cdf0f35bdfd2154b9e67da5ce7065b4b9cddc39fbf131fc37ca6e76b9d4d71abfdb7a937906d959ddd2ac821bcecad1e52018effefe88971d11c0d32e30031948e994971d5a45737cb6dfdf1214ef7d9af6d2e0ca14cea156a77959ddd5e6a1ead9d1567548fe1beab3ac43117dedb89fae8097c5ebfabfb18884ea7b30041f412b032b113c0ab599bc822f13188b7d68535e5bbf663d7d8aad9cccd3f7f4414d0674f47b37cba07108b77a5fad1d19538476ea15692fd38565c65624b8ac7a0716b147171bc287a2e189ead470589875a3c9cf45fa55fbecf182e3d1d66648e9cc5bbd66ba985a1d4eb10b9322d89b30e1f1935ae82399bc571cfe99c65169387aa7243a44d6b30a312bdd213009d290b59b1082f45c13956bad0cce6c44ea5ea9205de89ce9d464a90bc19924df63af34dcab20d7e9e3117dedb8bf6253f62fca64e151cfee0c17df94c39adc558c1c4c5e1eb7ad94efc15d7ec60fbfa21caac01d9b9997a31399932f064b9e7af742b8d5c032ba3c182ba0df8c75e69bc9e5b0c53f794c14d8814e65eb5db722f1edfa7130c77f746e11cdc15ffc3898e4622af38f32638dcea31c83df0acabefe92d9b96eb62dbffa49cdf6a97650380d4c3bf0c5c8f7c8623e6e88231277b67fcaad1ccc72120df837dce2bcc875158c66748153d678e27b1cea3995ee84166730d4efd323af7c1be8e2afbec6566e748f) (br 73 (k 10 17 0x35707bdfd124f18f9ab98c0f7914d5dafb4a87ab4f22dd9bd1f17514ccaa7169a233c63e5bde2e05c7acf68f526530ea70cf69abb74a7bc6db51d2aa46bff2100c73ae6380daffc5bb51f7b5ee8f22a1663c8ef6c66f47c337ab44dfe1c85065539fcb5fb499e85319edde1d2aa45a2ce88838c7cdbbc5ee92216eb5c418f884aa735874ab7a907dbc5d04c66172921514ef5e156f4130a926172727f79bc438f16cf95aae359273e5487bd04f745a2a15aae0ab7cfa09ebcb8f6c6295b3a6314b37a498b5935bcd1ed8f6facc61f3d879b5f1dfd51145dd5c79eeaf8ba3e695f9cdae5f9cdedb92e4bbd03e05e726b47a6347104e48ab67f7869a88bcea741f0f7a6a2b4f4dd45d654bf3d16f3473b7009a78efc52fb5b3a1ed3ecde8f96e2df1dfd527e8a7a3d9310afce6d72fdedbad11c8a9e1538a397ad79fde3774c5307d6839ad662d5f1316e695ba48bf6f0bceaff57d215423774d6926345150ff5a09b10cde85e23939cb37a2f228c5e6b7a77e0cd4bd8a574027a3353f614cd35db65b33f2747c10b95a83eb7d3bf0cde6d75b3a5b797b5413b37a077fbd5cb491fd310ee96734c9c9e8ecce950f534043d0bb4c7d1c311f0bef33bed38b26736e3df26981f476655691e64909a65e5f97f2f52ae4ce117275993a604da45ad30d39243a6e6478c92a5a11e8abd7e375a7274d3823cac2bdd0550e999a8bac8a45d5f4b1378478f84f9ddee4ee855bc772ceae3e64eee99923cc07175a91a255bc5a4f63c99d3f27fa43dfb27f793f2a59cde194fc83ccbab8ba073d847b34a9177819df6d669c8560f5c2ade6ffb0ab7a7855be7c4f3d9be7d077414c5782594382b6268366893073dd4ab93381d23d9bc12ca1eea3d591ec9ad9338130bd3c7ba6a47d98518f696468f1f5bd5132f565df4c22dbb9bf9bbbc79a2d507c73b77ab423e32de6eb0d5dde291513d11cb4c8a53c62d6bcd2137f1eb9edb50f4bc3966d37f6a16b6eff4cb75a4788e23a9208f775bb30bcbf15ae13e73676ef568f4b4663b81af1a6ddfda877592a11ec932ef6c41b98dd9966f74d39ba3351fb317a74183be8fdeed19938a6bed4799e5dc572c958292f59ed116cbfc1e989f7ab600c3f3befd6a42954c42ba6d472796a7a4331a3b31ee6f90d7c6dadd07375b59ef1783ef5aed80dfc615c37f6d90a6077217719a20cb1f3ef6dc5c159980f783cdcb37a5b8574f6998dceb0d716d8f6defcdd6b8e5ae7b6eb58fd) (br 153 (k 9 14 0x119620a3fad0b51c5a5616a922beffd1df3bf8ce569df7ac41ceff70ab1099d3f695a1598cc62f325ccc5ac66401c2bb836562b471ffd3442d92b02b626f59fa8fc0283c9b7a118acc1dfe9812a452149be69c669120578d8736563ac1209de6b2a4577d04c89999e283d2acfbe19cc9a67421df7e3945d625884f41c4c6b61d99e2883cced3ef889bd0ce645765ad7e594df5a9af2472d3dea349265a7df13f618d3171dc2bd3b2270ce674de826ef5966b467ac773da7cd652544eb4996b4131a6f40bef5ad7f65c4215661584d2b971a57a9cc8ac2b89b35a168ae9055990f4cc9a4fb5a28bbe54ace84f12430ba2a88774eb6234a7043c516938854e49ac9fad10b1da48561d99411e9a56c4d985dd26419414470148e4ced2d4c3d16e55c99da51fb0e02b0f14f70abd1d2defb30932b5a2e0cd69597f174c5a0523f1689a759b4cc8aa74b4af748f) (br 63 (k 9 16 0x1ec7a7b5a1eb5b31674d3926d3350767d4950d76d485c8a3ddd67bc29698a758d4a817ddde8262fc592b5fa9164aa5d7e9f4c830ab7a9d66b6f20ea8533f81307d6499da56b334cb45b4f7d8b4a854b4098f47442deb499c3a5ba598b674975a9c7713fbde9c10af79d53ba16a7294c82a7445b39180ad663337a9d7b4b22c9ecb69e8354935a1b4cd3f446ea3b3ef350a27a0c1defc5715bba616d3d0715b758d36404f22ba5dba3ca65076bd5a1bd3d07ac2b1cf5e9851d337eb863ddd0157efadf7add6bdaa4f72d1b56fa5d6b35f82bbd591656e2dfe9a70839ad320f339ba105e824d9532ed172d8b7785602a65da3b883b45cd7015a15e9d935fa2de998edd0bbd3eb49f74efc3d5b8f7cb307ed89da62096ececca9d2a84e57f8c71f1dffedd2af4d36e85cfe5d0134c547c3d1f4d6726b48f) (br 163 (k 10 17 0xb2a4b2bfb66e9070c17daf459527ab61edb1fd482e470fbdb3f41c663505c33da3329874d54af1982bdd350a436eb105c09861ddd62053dbe9aa88175bf8f18db3dda2c6dadd520b9df66f41f79df1885f7413b4ef98c17dd11f323be0ca993cf7fe88f67b5ead1785669ed194861aedb7c6d6eaf053a80be33188fc7bcc9beda33dd11f6c0b838478478cacdeccd507565070c23cb277c8fdacc3f87fbecc0fe883e478cc4b53048c7195af18967e98c2b12bcd442167fa118c19d43ca73d996619cc94931eafa431126f17b19f0d4c7195ee951674cda2e047c5d3bf08f6915b69a7157964826625b289154851e91e047dfdb318f3351df527bb6cfd0705cb26a1a853113286a6962662578455ec42e15b69aa88258c695e73333534e28350b9599ed07de456d369a8478f628146afdf23f6b31a5a799c15b4c7d3286256d312bca89be23d6f9a58d37cea4df0b95af0d42b699be2fc62723e643569832b3da158bf4cce2d5365349df09660bd505ccd686a0959d9951bc5548d45a41ed170f568d163ef87bfca56a2779aeb3956774931a0da504c21b30b896b854b774dd5524d687bfca8efebb74fe1729137495e413972fc1aa903ea4f6ab86b3e149d5fa7ef0730efea8d315ae7ab40a4a274ac5b3ba774d2bc7f833fad665589ba41df8bc45d37ec45e3df479eeb3fc2fcabc3722cda9df6e9df6ea3f1359ae5eed3fb458e0c04cfe29fce6f56b30077ae47ab4dd832c965bd4ad8cdeed173685c566ae14f7dba57666bf4622d2fbf18ee9a22970e2455728303fc1095b14038ac18556ee852ff6a5bb5996f8ac66f7c5bbaccd4281747690b7de8ebbfb4797a0f955acc8f898f2f5ae0bef55051ddd31d2a499e6d8a993cf7549335cf53ad16d26cc0ff0e33fe9ca9bc546a2d558c8669ab22a0e2af90cff954e6bbddba4fe893fc7277495e2fea926b4d73d1ed572793f9fde3d376e923319ee8130fe257867fd57bb3f0bc3a73dd2b3747ae66e9dd3512ac4da3505ac774d1e426a56398bcb588d74c39cca1907b45c0a687b6c8576d7a3d455a6ae7bc51edb7447fefe304de1dffbe2b1cc312bd98bc2b877ff46e9a715388abc15c5dd62165f5bc99cfaa38f5b350a0ea2dd30ba39087a0e1d2a3d3f87caad6647887) (k 10 17 0x2425631038d2c49c65057f45cd26b8e9272e5737c4821030bc65d225c7530b9592fa66f8966964975a054cb3ef9a813f4471062b4cba215895e1a2cd4f41a91ec3a9a0f447b7dcd63ace08a51c2dbfd1056c42b5ffd12ce282e23857a21dd3e5467bc3b9511f7dd244af0566ad677d3f3ff040cac3bbfa2cc29ac09d22b3511c592b122e59187470b7bfa2cfeed0d334931c3a80d1da4625699578f47bf5540fdbbcad0561d026aaefed4c95662d7d1723c7db10d428f54391e557310528723ea87ba6b559791efdad047e9bec11fe45e0a23e4d689abf17ebc350a23e4de6abd81faa0b98f4ef4c7da8475eb55fdb2ce0735b3f664542248ada8f67e82d6d5e0256c56e8276fd6634e28277589bada2e6eace21126bbc5aadbed89ba14bf23c11f7e08f072ebcdad53ed65e568bf0a23c5fd52fd6c9847f97b0eb58939f219069d749b55e20c41bbea257ba6627f7758673eb55ec445dd6b0a3bfb45bba18cf8ced5791e54171982f6c6726346d2412a9dd25785e8666d6a99df17c50abef74ea61328977ed2588c46a1779670b36cd656ce6ecfd3d3e6d11e7b471ac6a23b3de4245bf13f5a9887179ba860a5f06052fc8f2d43abf23cc6a8f48d156b313df62fe0c63a40a3d23d9d51fd98efb323d6bd81945c8e1b7453ec62f061cb6db02e1fa5c29db6b646db25abd5fd51b5e84783ccee1fa5ecbcb9c55acc172fd641cb25fb96d41d51cc2e62b74fd03ac748750758a1e95e17a0c0cd411e74b45a08ffb5b0fd33bb97490f768d7e98829b4b48f334fa24c723ec7e11e3136fd05134cf6a0ee8f0eb9875488f9f66548a59d9a6a20c7f0278fdcfe9fd888f5b141211fadaae7b074b2a391e094fc2ed19bf49f85356616a2d13f768b9a4472acd2b718b48f9a48179f9c88acc63a5683e01958312349a50632b13339a81fb38b55799c2d4ac196891b56e367df5e3302bd8a49a9ffa15ef01acfd353ff40be915efcce26ace057b19effb0b506c42b350b58b32a0ac9f66549ffa33df2fbbcca6e89ebc836219bd5f91e2197df83547418c59dad51c166335e0eb323cfb62b45f91e24ddc11f0cbefea83524d8d5724c28b7796647ad7b16adcb69e4b96d3c72972da7d33bb8b3b31b4b598914ada79656d1ed53e219ec9fa227d9c6626ffe82e23dbe1886aa7742e563e97a922b74bd89bada2fa477c70f6a24ef8e4f69f1355d78f6451dd53d88d14f27eb2248ff4d11e93387f469f3f1673552159ef6a713)))))) (br 117 (br 131 (k 9 14 0xbe7dbdd57d3ebdcb768626e7b8383db17bccd50a8551deeee4c87bcce4e3932629c62e5e9ce5b2df9459eac66edb54009a3b9d566437da54e8ba46239ec3e043681347160111c62f63e547f7be56b30ac0284ff8e55c201d32bd6ce1516ca87e7747308fa1f9f3e5471491caa7aa3dbe4fbd4ada98870329a99ba8d4edf471b4a96b33e8ae98984703fd13db49ea81f4755739524c238f955a822d7d3f9e88ee72a5bab8fb012a23909efd030a96eb8f210eb3a0b94aa89905cb8c7cdd78aa56d2f73b82ad1031f6371f7dfee70aeabd0f621e72a107687945ff41990af941f36ff73aa7462e755390879c064c43fd6ee83a8b1f49ad8fbfa2a5a31390771b697fda4dec1be30df696d7a3c642f37178396ff2d97c1d2f4117f296ddcaf38ee158defc1561c21c1f37da0de28a83f6d7d5d33ed260f78432997234d5f21e59883a6d919f67b792bce1ef091c08be02f22317ed9ec05e79c79e73cd51394bc8a64def089fb628bdbc80e49ae520286fc29fb1c8564382abdef9c0f9e576da2ea83e8b00db029f2affb47029bdbcc20aedb11c58d75bc763f3fce8e6627211d181f7b2381930064de7fad0e4064c7dfb1d174e4c78481937b264615dc921aa1829f0c8086081930556ca51f8f35b290317824a3fb47770b) (k 10 16 0x2ab494128b9506d48858fdad8547da14abc2d1547db8e0b45a560de32e7dacc36b3614d3bee86e4abca84acc4afbb43b8b86e076656255f6ece2f8da183d071f2d1bd107c1f42f60aef7fc63c8731cbbfc5f610de3bdfd86c0b1b68e107df4699599a5b3db0cd28d9842c0718216364a07f0b329d40f8574d6215cb64decb6ee59c0bc3b6defcc22f8f6fe31b7038e5b918cc4d7a95afd9cc22d0bb69785daa2e989bfb17ede382b5f7d06ebcce4ecef40202e1aab04aa3e557f5f0efb35a3336065675f168ae2870df7c3f073b817b1b45f8981606f608d0858066e188cf49e2137abb57ec0d82ded18178f02c99065671d7b2ce3bfd7e2c7d8631e0ffc59fe89576adb02981d8811f5a986367373085e3cb3db02c07317b2ce951dbdfb901f2a4a36332a8b8baa1d566de8aaf568290b2d3dc3b421410091320bd5a3fb5320951fd041f13cfe14a55998b6c17daae1027fa10b5f8e143bdd5916b617c3698f9ef08ab2646a080499041ffdf66865ef448163305a1cc816bf0d338c79ec68337b130cdecc8902c0b996dc2b28a1cd23682341a2d858d93a4a28fe103ea4f6af04efc5f9ea86176d21dfa3fc91825d14d50ab4efac12ebd3e8adb0dc7a924d1b6d4edf03534abdec52b16b6b4c64d52dbf0438dc957e10abb4f6437a3e1ead4369ff31ee4da7a16ed0b5042bb4bdeff39c731f1621bfbd02cecfe4331b154c6dcad7c218ac7948ffa436c216be68bf8853ef604fa0e9056767fe2c20eb83e935234c74dc41aa1d0bc78f6211bb4c7c0db80b02058c2163604699b86e16bef319be8dc506cae77011d53f77e391797c1c07d9ff5a33139c9587f5a72ce64d862fa563e958b9133ebfa0847fe9f375e542088e2b375e1ab9ba3f238b8fa5f075566175c86f7e22a722aad5959bfb7a14d50169c59f1e2b55784ffce569fc361b8f8178fd7199fc2c086cb74647d489ca44e523e54e8c2422b5e113372b170265071ffad06e5755986e0b98ece647b552b36f7ce3)) (br 132 (br 134 (k 10 17 0x612ce6dbf05d78d2fcbcc939877fb32fd48517ed7847735ee8505c9c59f459af369b6fdacbf6b1a1dc6677688277dd0a6e9674e355f547c2b167dba60d61bf1b5448ada352facc71cca21cb282a259da4abd7131cb8e6ebcd6bf0eed1676f7c8a27eb39dda2cfb7be34bfe51ba29eb970a61b96789ed5ecc0dda2e59cd2bcd7782e0a0b82ed04789aa8df785623ed34c1799b367198a4d4dba615dc6e82edd2b3749c475566173261edb381f6615e887a27baae696ad34e2cc537966ab8a7b46d4144cb380b7e4c3537e06adb13b38a42e273d57fcca21cb286820d51da626a20b3a0c34e6e8bd50a42f67375e4306fb5cc11eab8ee9787a2cd2644e4992298df1300e6ed36e9a906acedd6684bc4d4592245f5fd037681ac7da2ed31bac72b09f8ddfb429d30aee2c8502a769864ed0acce8c712292d53998872d4a43acc122e8205c6a8ed21d1ab38996707f08d3da8e6ebcda0904c56e9bd19427b599a401c56ddea759511cb384470cd1d0ec9a4ecfc737f0a6ab9a4ebb423e098a5ff1c6633fe0933c999394cda420a394b5f2769d11cb2cca460836caa91f25dc288e172c7e71fb058f55860923ff0cead8415d5c04251f1c63d1cd2c723ff0abc18225ea344f63a392e0fafab155f246d514bbeb989eab63a926fad4be1e111c7329c23fb071c2eb27e20e684f1b565501886c16fd71cccc99c9f71ad994047f0df8580baafe337a770f618343513543913fc7f0b470491c2af229562ac3c2163f85a1e6df89e4feac12554f393d26ac2f59b) (br 131 (k 10 18 0xbc6ebf313c0feb03439ba0deb69e8f5f09edbac03a6e65abdc0f8ad33804d917ef588bad7fa7926e837d1ee1d78bf4f946ea7c540d8aefacdd3a0ef9237d6b50a9d298b203ee3bda855bcdf672abbec6f7329864de0759df669640257ba753c0ae8f7c259a10456741d1f15d7bb8e6e9ce17cdf59efff7813afe8d7ba8b545fd536e45f164ad7f920f9b964b257bba62c8381fd5166aa09bc2a68efd6b58981f9bfdc7769b50ab5cee48dde09fc3bab8775dbba270482b7f34df6b30be3715ba44c6d7824b3143a1beb22df81c905578f774ddc9c7012378bacb3ba23ac9ad6448ee0ab7ebb3147fde053c7fde2b8e531a6fcbc02b3ee1799ef19953a1d0e607e8a969203c4f7ebda1dcfb64acc9d6bf1b967743a96504d6b221c6fb74d497e5e05f9789eb39c29c4d78903faf344f816f2f00fbc06fcc39ac5e9e5319afcbdadc837d673df97e9c53f9a578e84f8137b0e9e091a5bc0a7b1ca67a8db7beb913edff3d3d7bac4f7279745f83af8ba9f3b8e8f82b5f9557bd01315bba767e8d3771742b2ffb64dad36e979d2a27de9dcbf3b8e4eebc326e979d369cd7550dbea6015230436e5bc07f81f2f9cd9837c07921e6c7c91c9baa279e64fe389e1a1829ff62939cf8642cb1327e0cbccbc0a3bb89cc933da3939e65e670eaa2eff19a7e5119b2768ee799d51f1caa4700d493e20aeff5e74c900e736601487c9e713c72ba27ebec206a98e47e038c73b3e20aeb313cbe6ffdf8729e5d3f81bb794fefa0627b4dbaa398e471b51c682a9f9a5f97deffdf7242ffd17dc9c3855cf3420aeff660684c4c74bc0d15769edd364bf39ddce72a2ff099afa2404c4c2497afd825317c24c2379ddcd644849024855c6109092bf73029e008c386c4d1d84298e819049608028fd3c4ed06bf82ca8c2574bf0706bb8b29980d7e535f72150aaca3b83e54ff3ec107c4e3eb0b06d7499798ac0b6f27be8a605beaed908f543de26cf7807d9ff29470b016348e6d784f59f78d9bf9c6d3cf246ea9671482d3cbb648a3959a64bc2cfa336485ed477735) (br 128 (k 10 16 0xd5573ec3667d13c683423f2a5e63f79887ee172b7709e34661241a8d2b3a6100fd1c2c2ff4123a0b0b8db23440b4700d9c207f94dd2a69f219d62578e05d441733239f6cbb82e39f8fcc986cde862cce87702198919a51a153153ac4d301fe9bdddcd37bf4ac7dd13ea38c715817d7a1a83599ddb670d4c4882cc4d0cdc8d449b34c02439f7384d347188248d56ccabd21ee06aba38b2a43b8f99a5199b9c38036fb4c300a90bc38e13f44e1d282eb7d1c0d643aca50d4c42e5952d4c29365208dd1cac35208c62637d214c6a4a487727a07626378cb9c071ee9a0789c3dacecebc0b2288e160685b04a609614a1330cbc4e980b5f02f09f4fa0e777b8c416673e25c8dad3e1c27d9c231f566d058f50b0ff08493084fb35670e0dc54f1a6be7d1c338261ccf8077bfd4712af82913ea45474f016e486947d4f890e4494c869626b28c46c124f54c1a361f89f5f63c9ec130493d5301ca26d971b0fc51e0e44b1049b04becb0cdbea362612417e1891f59ee8a4e667140162431a9404b53251bb4ac01511fcacb9b42e0b1a14fed99f9f43154c970fc248025235f42ac4724ab28663429b10931300867141733da3403b9b122b740107dbf4ac0141300e10d34c9ff6c90c2e255229030a27aa42fb4251a1ba26a59afb3eb09ffb8d1c9b068e66e69214c0b072cfeec1179ee6c5946738629df02c0bb1fbdd89eebcc26cd11af0858f8cc6c89866d76754d8a5128ccb3b0a9da4fc2c6810536dd109f15888a9ed31a634076a91ee4f01c2457baf85fd34c3a467fb9c1bad991312eb34c979d88dbfc69c530edd6a4d7688c9c2d18a20ed8627ebec2c70b9fbf) (k 10 15 0xfa0cfeed12b68490946988595dfe95d9c0d4bdabd4da25219b89849036641a25373e1bf52bd60cf6b59b97cd6aa6b176aba59700e3e26a5638e2180686b7525b8b959567aad6cfac1b2e384aac4307b3b32a8d7b4cc1c666e3e1499bbad7e819cfc4a50967f566d781bed00fa3df1f1b6a93f4a347afe1f5e3d1ec312eb128d11a4bb6afd1a24b3f01de90ddcd8d6661a5e3e37260697836a8f8075e94456d7321bd19bb6afd1ae29570cab5e6d49566b4f21a2af9a6cd1f0f74fe87a1483eb8a19bd31f59ba56217c367e1bab0356507cc1b727e2f86cd63ebc2177e0d068bb557ce1c2fab17a30d4f4a290d34c2f3269d605d1bf86af2a3b85c091dd9e985cacd3bf1dcd206bf1eb35e34c324f2c7e3353efd98094f7717d7f40ddaf71ea0bd6bf5f017ac3dd55e7e2467675e6bbdc6a505c33070b09a576702535ea0cf68385af07304b3da4bea1740fc1f69285eb1f6a6ffe8102c942e85df8ee017ad2aa615617acacb9f64737416be4a02f595c2009042c6b0d95676605288c2385ff2abf1ec894d266ee0d05fe958e706810b30e3ed36803ee73a0859a633f74a27e0567fabc7d2ca56631189656ff6ce5606b33086a505cb7b3fdda16766c26e30c30713d53090e7e09b3fd30921c9f0c808e89374940bd57f27c190186267e6d7bd1b6a8be5ac310f6b35388acd86c7e956435bc50061e69b3f8ac6c5e2b1b4e552cdb29657c4f13fdcbbfd9a50d8d363d5595f0d86bdc36bbfc3b81f1e0103f99370c2efc55af12e5f0f08689fc34513ec7748addaa06a8834b33f63cb97e15727f1ec42d7c1213d471c4f094b8431575f621b3f144b32e1a636715598be166207e7a3703f0b02d8c3c2940eeb589899f964eeb5b382e2fc33d6a9bacd376617f0c1c4f29825758887842ffa809021f98c39f85fd3478596657c998613e256517c1574afb3f626110df44aca17c55df67e166f5b9)))) (br 147 (br 89 (k 9 16 0x593ef79ae5b0627e0506de371420a2bbe072ce6b8389ef1ea0d675a796f362454c04f47af6738f4328201fbe413d5df453714ced799d8e0ba99d6ff7e27bc31c0bd09f52f6094fffde6f18b2011e95a1f99f854ca70805bc57e42990e6f01e1ec86e2b7b8c3d80ef0a7be869ea7642b437b674a016b0f677c7021fbe63f1f1ef1bf5d3f01f21c3ffd727f1477c1c0d90b6600c9bec059b3deb0080297ede812e43993413dc182bd527ee429364e451281d5fb2a92da9677be4012089ded69e40452820645205ec2cfb35fc85b190380ea40a5b2498c6048cf7f98f8b18201238c8b7f1b317167124b0c0123fe63e2c2c721cebb771e304dd6ba09b08123037f1ec6f41c6b8301724d0eef80bd7641471c2c1294c0c2b36f5c77a98f641a89e8f6557ff8de6a77cb867fcc4c79bc946a6f790bfe258b0ff8f7b1799645246c6a79591377b384c79137785a1c590627d5301dec75c05e3a31fd287cfb8306e943d87d49690bb2630f5fe79b38f75306bfa9965673a96741a88f6fe1b8a635b38d377a90dace27dd2ce940ad29ff7a90f7bd893e37a7429d5deed73ecd8cd0620c4c62666e7d906e4dc520d648a3322c188720d04043c377d990f48d30f5c4f786313aa00c4da46f8639f58a8321e39b12208cc3d811d52454e6f19ca3722c9f80ffefbd4fb0110b5ef62793cd94e2df331bef8cd15cbeaa528de7f0237e8f37c5e673586e6c3687194b7cb7f95af1c5be5becda98d7fee72dfb221fbe004653635c651d75c30bbf) (k 10 17 0x2c3b85e134e5ec8590bc2621bb4c1621dd975a3118e984b8484d4b26214f959c21e6522a9ab7d231421674360dc31219ef16cb85ae4abbd89248dfca37cdee8247ab2942c9aa1a51a1bdcad375eb1b386a556f06f92b746ab598dfba353a2d019ec3569d934c6f565c7b1556ee568b5a614b3699bb75eb10e755975a25cddbaf42729dd149b96e6a74de32b0d77acb9b99b0cd207b531363e6897171fdcd2ea49be154e7719b837733edfcded2c47aa42bab2f148a4be6c336304d130a86f79071b98d7c66bf29d01b18fcdc159b8b8ccd05c7b378e272e6a668c26f8c25cdf1b3463f16a5c6a87131dcb41a62be1b82e0e5b8d5eab5e60c4e8ae77dfae0c7e898dd0caf7c2a95cef6a44d5415bd2ac4cd03f9af4b7771dfb77ae35b15985592e651bce969b8171dde3d8f7fad07bfca90c4f0aa0ffde8272e3d324a4fb887bd547b55432a74633d66b708563d5154915a08f6150eadfeaa21c01de2a05cabd0f7f8a9d0ea5d6c4d8807e75500a7edc2bff02b7a9cfec4fea4e8171be866f7b31b1d0ffcb9bdd8312b7466b337379bcdcde9619bc3a0173b21606ea50cde16e614859d5105f25dd3ec54df187b02c89313f491ec1b95cfe36650e632b0dd0cae740b59c0bc13374571af1416b718fb2794c0e2792bee2c12afcfc5b8e7e26e7bc02f1e2fe36631ef2130b3ae42fb9913dd3797e1c1b11284bbd88948e25cd66336260cf7d9d2c33cac8967e16346324df65f31c7e0c8986313833741605a1c4f04c8a520bc7bdcccd0adf3319bb118e3cf1b91fe873fadf1f90b3a6c4f0afed9a4a0ae7d9a4bae1894e33601f349619e4433dc19cbccf9dc393d6217d692b30a9297c5f190618fa4b1f8261e8ca2b02e0456f30e26390ad7f1efdd0053f8993f635a31f13639178dc839ff459bd4eea650e6f73e0f91ae0de1c1cf216f06ab86ff3f824ead2a6c85cbeb0526f484a376eb2cc5ad2d312f2889ef3f9eb6eb45bad6fd27384b8ff896df4c3389867135f31a5d6c416ed6cf25687bc909df847f9739d396ea4feb7d231fa8c7cf9acc2dd9ac4ae3795b354eb3714d76f199b309bd88da27142dc0b14a0759f296ed6ab84d5c3fcfbed692c59564c26a5b7627d96eccfef29c62d7266f19b8a4c5ae360c41c1be1b5de039b8a324c21a0e016f3631f9adcaaa6b1a553581d67dec4fe6e26311bc71226f8c627549be22e0c041cde6c31ed8cde29b2247fb3ae460a7c9d550827b5d7f29b217ffa2ca77f287427ffe2d6f8c3afb024c7ec13333bbe8713de0df09fff6b8b5be30111347efbdf55d89f63a29455be339cd7293be44d7914fd8109a55aaf43bbe8672aaba1e3ef360df4df13e49e5bcd701b2e603c3007ec638fd934d8fbd4e12264fd8f3fac9a687bd4e098d0bbf)) (br 142 (br 107 (k 9 16 0xa019303e9fc85ec45f6622d7b6a9de1d3d09ca4c7e9b42c2984cdfd9f4c4faa7784e160da15f263e8583bf6147eef5217dc92bed88daa4070b2f9389bd80b3a05fd85a8fc7a6c370396c586e05c59dc62d290d86e329c5a3b1693832d43af436a40650714648dd28d96c6538d73a17e41d4f11bd816be14f7d163dd0e29f51216aa628160e0ae6c8ba588130750a432c7da7a05cfc497c3cd48a4c6d24620b60bdc677ff0d3f497bff1affc2c4a058bc16d31d268701da67bdf0afeec47f4fe46217568d362454e168fc0b12b117cf539bfb0fb1d66d3fc410f85419b428d0eefbdd884fff892f85ef8b07c6c160f8dc18b5071995b4f6160428b6af04e991928b5c2f7c9f385fc263363482be3f99b83efa4abc8b6689578d5c1da74e2b117893557c902ff35e2f69927d2b12e6c51280bfce71d8bc66ecc5145b4c946f8b255e01308cd846867136489dfb5480e52199b86f2ec40250fbc9f92ea2e64c459b9d06cc93bbc1b9b3dc9eb85eb03f164588b126c6ba88c5e6173222c2ce831d616649c9b02fec09f4cd37061b1ae9c2fc830acabf14c713f5f618bd12872088bd1c268a3da3bec4a99843f7328cdace49fc5828f2f2d7e8e58b5389984b2862e4b58b9faf8c4c7d203a26cd041afa16507c392459b1235f58c5ae6c2f7c31fd0cfe161b0fa93a7d1fcd81918c3307f54bd18cdc0216630137260ae3e2d3d928b5aec79e8ff38523e745571209a1c84f0935c8161c83bd9a6269b8f8729a940b1b7) (br 131 (k 9 14 0x1e8d3332a0a9d37f66e8d8bd88b529da3a6a2d0e95877683552bd9ef0c4a9c854a4571d31fb3e988ee6d5e3aa778fbfa3e83bed498c4dec4505b6bc8762c7c0b02c0b37d5c338a149d0b37f60db4d4874b436bc2f78730a9d311f0bd4915b4da6e36cc3a3874f5a5e17bc0b02d1f9145e166fee320586a6f0b971f6b50b1aed1ee2d7e94bb81b1645b6a95fbc37f60dd6bd671347168520f8642c5e6cb4e8741d0b9fa287548b5f5efd8a466f497149d3627e356b949d0b1eadf22d65c53b43942d19e949d0b5075a1981d48d1668d782dc6cdec4c5e5a2d1d9f84f5a059d4601d78ea9036cf1bd8ceffe35dc80bc7a7ffc1d6086cb40b48741721f8b3743da280a3f6e859140466f4dfd8733041c3ad78b374737beaec7fce1d1623fe6a075cf871ae762c9f8e53a8ff858e6015e059d34deb1de10981fed6a6ebd4e3328323d661d0b5d0ae0e85ef8b2bce6e87ab48b2a353df13369eed78a1d04b1da2f77724d17d8a8098fef7e6f26e68f1eff16b4dcc8bf62a334dc15f999eea2c5b108307fe6678d9a6e649ae6e319068b89ef738a1af69201cae5f061441e27bf6a90daa222c4cd75ae7bcd74b916e6c439ed1aecc73d355df76a18950abcde4e85eb) (br 119 (k 9 15 0x69b74dd4e0deeaca3d39d3873bebd17dd3ee9ff0cd526e350dc357bc4c5c0d7d8ba68e1a636064cdd02e19fa1b85617dd36f6dcdd7b87bf3d386289ba6cfa1f78fe9ba90b9844b3f7ce1eb0a89fe33bad3586e3650a3de8b403e996dba1f7c5ab7132979f9709140a96c5124b3227e959a13131692e31a3193fd8c2959a275bbd8fe6e27fbc6f43d8b4f7196bc7bfe9146bde5a951235ca455046b54c57096a939fa55eccc927e946f1254296b69ff05dac176b120bb5eb951af5c93f74a347a3735a18d3e743798521bad0caef3bc6b9f9e90cfbd6a52e10f61a208df08051f7955c374704b5c695056ab8de2504340cbc9273fc2957834d0cc3ac3257fb2dcd61f132ff019fed7f78c15a95bbdbd3091c29798acd657c7bfeed3799ada5479b5c54de2a4d0aae8562f08de2bb44b0c68944adfae2abd98ffbcdfae6a1b458dd1b9b06e6fede85e8e2ef38ccadb0caa70bffadcddfb1ba1a5ff6541a6b43c3bc15949669b8df195b99bff74da93a22cd24da151ad4ef5e350a85ea4cf79d4c48432f52666317dfea436d2d59854d4da3744cde934abc5e8633898bbb75eb85384ffe4773d3993117fd6874f42d4e637bfca8258c06555f1ff35a1e1de1ede98f7fddd08ad6a428a97a2f691a9d0a9490dea7fb149ce9c527417157bfc8b72318b9191ea2e2a9de21ee94b59bc057c99b97) (k 10 16 0x4a3ba8c4d80b8d2a61c7da3118fd8a6dc15db26bc1f2918fd866c119b12a0bf68f8bed64f5874b473129d622931272d25c2332866599fe208bc66d66f4ce337b0cfd05ca49c4e745a4a1baf666cda6d2f838cc5e9cd8f63d8f6362ae37c39b3199b9935a5c176661dbce964c5ee5359ccd33ac4dd6997a7374015f2e239f699f68b950a49f745a4e6c522f4e743e9bb0e7d1d27d5cfbba0b91579b66153752819331fdac32a48ca7fbb7ef182f622b8c643862f336c5fbe711660a715c8b17b3636e05db79d0c435e9712ed93387179ab9d636ef402c5f3766c43d0725ccd8fd86b85e35b87c3abf1602d781662cc39d442c9f82ea29405b040b511e8083afcbc9eb7203424b30b8174711d7657982ef72b15ddc6b8ac582b8ab9ea9016352ffce866e7d10166627f9f42e0d3efe85a3ad0478c817ce05c3c243128eea6caf1c3a3a9a768526e170df4c3a5a168e01caeb519b6bd0d999d0cde8c4ebd82d37361d06ed0b1e8526e5635c6beed668f1314b4469b685a386ccc6d6637fc1733369985a3ad00e7d2b6606beb30bed7a3d1a82c798a9eb10f76a93b191dc15da589d02cc65c452b9fd88f9bcce9dcf986bd6618cb9dc798d4c4e9d43a49cb83341351a36333d1d62563b8cde9df19f2a5d6ede7c61249b12094702d0f082b6274464eeb4c212e598523ada8e287521b333b3fe0b8e96fed1e94b3478980b319be50ec2a4c780e886677acc7a6ff8daa46204f51e3200b101f691905cb98f05c09fd1275d9f3e31a48c98f9d0d9a0980ba1d8c74efbdd8d99b11623b454c64e1c6717ce0131d61e1c75e4596928bfba2f2d0b0e61316fa8903ea983f22da61908ea4917e61313049bbf3226a2058d997302c69aa62589b13a0937517e6521acc7b278686267ba0a443b5364ed1eab42f088ba230a968ed36979685a3e0984a0b1a0584fd055c5bf5890c0b8b05c16b4434a0b6eaf88695ba6b9685b997063148cb5c2d6844f4629ae5a1716093ec8a7ad786be95cc5272059330d2886945f0b8b3a0904828f14a2e26124072b88eb46824072b96fd0168e058906e572dc20b75c438a4ce262d0b1ac39848b1ae76cfc170bcdc95482c0b02c68d7370b82fe9a62b2d05dba8a57622d36e60dc7bbac4f56bb745cda6baf35d685816da464a3ea36d7532e158ae45b6a936859d3e615a902c6b95bd7e9f72e22ad633f168b7d7085f1303f3b9b82d1d9e3d7bc6b9d0970b1dcc33993d02ce93f1d066b4767e340b97da6d33059bc5acc3ad70b971bd63cd14b5d71aecde84fd28776b31ae8f0d76676135ffc1a9d0f4771958353fe8f696388eb755734ffc67443c21af76854fb0eff4a331b1370e38fb6f8cadcde475baa61eef09598d4effc6bc6310f0a569ef7d83e1d1b91f9852b4f7aa634f78effd6a40d73ff1d3d0f708af1c73b047a3bff1886a56a15fe1d7a0926b90a92f2886b74d0e87a2bdf63d9ffc7073cec10effc6bd3f9)))) (br 107 (br 157 (k 10 16 0x279b53a455705c70de366498ff2e35eaa5d8eb13e90996c99236ef928112bcd9cc9bdee16c1bcb1a7057037f522d4b539bc936f36a4366f0194c4ce615cb44666472ff13df2ec7485936518fd8d33a617c28d989a66f648157c6d3c36954eb2cb596b131ecc8b7c6990b367fb92940ad6739af26640fd2e0b13de7baddea98fc6bfad37acc897192e31cd0589ad39d8d1302cc9b67140a1ae5229e8417364a2f09e4823445c4c479214de69d91ecf34659326d628aaf927334ffbdfacc5ac78b75c8cb57a9c0a1a24c684d7ff2b7412cadcd30d05f23f54664135998872cad402f626028c7e1beb380e4fd1534183467fd04c28a2cfd1046b310e057f4162834f506d60e0d77c159c4c05aab28980c3ab821d41ed4faf410e0503d793bcdee5008c97a5659d62d5eb3fa954ed0a6d3109994d95ba2c6b524e395b8a6c83fd079b95bb127aa20d89988bc2458314b599b5310e287831a5899b538987ac4cc6941ff5283bc20dba2c022727e46cff96e8401fa879b3efa910c5dd24b7458b745eaecc9c836b5355cd6208f41d9fd4a00cdf26f9d5a5df4522d2677e6f84195d2fbc0b2715488b44dedce3bf8e4520faff661e7d4162a736bc62c21a032e4057cd306815b803840236c8c920e113948df354555245b9229fd554f9021c7b137264f99907b9be4cd273254d9b38d307550bbb5a6a47a69d5f207e831f9798769848b27b17d0098874c9ea9867f5843f6a60ccac43a084f19b5b9458c7e14da68b35887995f0e9888bb5117e915cb1d20bdec0ee4b5da318b66183b49e13d887ac7eb9d71308468cfe8a516033e83e1c9de45853028f1e7eac62e64c914c0954f7c8937d5ec91f5edc8a4d75f17bcdc3009489ca4e9f5144ba7d772290114a70367e77f8f3fc7fc6432667e01a1a8b96217c7c4b81a1b927e4ffcb1ff3b1610af61105a7543a6be334c9a058db81a46ba1dd48f87f1be3ce667e35c509f1432be46e4721be290c81f423dffe7c6391574c7cd605595fd7c362f89f43850d7b0326011c8147c3136040c39360f9ca1861b330079d0d99509aca2659926529e03f79fd135f7cd515315315390e9e2901e2fd79d602af919260454c9ed31f27e343583af8077994d508fe2b1faf61c9b3c9ef586604be8fc84a674363a30e4d8a7e9167b79972786cfffef178157cc21a0dfe391ef68152e9f262654316e0e730ffebccc21d406840197edd600e1909cb805bf6e4a919b24fe1f9e4065cda4e6b72375ccd699a6cd5177cefaf01c9fe8845f7239fd66851f5fdecc9f2d73240e5e2d90b) (br 167 (k 9 15 0x230d1aef51b1b06238b037e8daf1b8fb21d8f0b46c0a78de5b131a612106f090ae8371bc20733f7c179b8ba4f37846f89872ba4f368c37affd09bbd652604f71bfec7805fedcb2512d227bc27ef368f4628bc87f41ec29a7eb5346333ed9c6094a3c68d4dcca0b59f328d10e02b33798fc37a36a65bf7c7d611bd4bfbdf328d16eccdf4768c4e5da5e22fd93caab77f415a18fd8d5fee2af85929a78661fa438f4c4dcb3a0db84e53b4aabcb71ea70f6ce02c4dfefe84e1edbb3370a5fd9af063f4836e1895379906baf3f714de32dc2d972f1ccda681a1eebdf1eeb2fb5f8ffcfec7166672dc6defdf35bdcac0df5d9f5fa3585bad2b1cfab38a6bbd4736e7aa2eb3718ffc7b20c0fed16bd88c63feae36cdae2964029a1bfb3bec7febc1ec640f6f8ac2b8ae500ebcfb03aafd0d67b549fdf41b7bfb459ca66638be53a5138e83bff19c90c875445eb9d0746fff23fa2de60040e5c43ca86a45a2d1dc627b9054d2a099fd3c0b1228755205391ecea848acd387204723b9ef8fd18e5ac3da18cbcc02a6afd846ba2dfe09d3c36641a4619722797cfe838c1a6b06acac106af89e1af6064c39ae8be5d157069393cc61a94327935d779c52f233fe74c79853c34d713407c75e1afa940d910dacf68c0ea7a3fe63c0af60d87e59e0e12abb098894de38108fcd607f64abe278be946ef0b) (br 177 (k 9 14 0x304d8ea58f66d2174c7d1ef98e3331d74a0f83e4bae0da72dd896e5bfd96fdf399a60bfd9bdc66e2331d483310e371bd1ef9df0cdf7be6e77cde35e1f4821574b3885fdeb82637887109b814dafd10313d7ec1b3414a6b09f43acf8279a3ee99796e69b581598f8c4b77dbdfa6e279076e13bd29fb362120c6e874b8e281a21c6ee506993140a7b1ec7dbdf71e2e8cdabf56ca337ee485bfddd4dcc31e9fd129046ff7a6492a3667d3c87df7dcfa4a8c0f92f97d3ec99f2b4bdea71f6038f9a3bc33cd31f07f42cff735a9887068de37459a823cace790f8df41d5029bba86face83fa3595c1ba3bf2479630c837799a1ac706954ed309fd8719fd9a1a63ccfae23f155d1f8597185666686eb61c78f263855ec8df1dc14abe463d99f087b267d76432611ff1ec9fc1a3e147d9b07f0e33a610ddea4c26163ef30b1dca30b) (br 172 (k 10 15 0xba66bd8cc17e4f2fecdb39643e867ed886cb64c59e72c8642f18937b0c5276f8c1f2ed91ef78de3a6fb51b6620b0b185f93198edf33eb80bfc9cba0d6321e6bd827f2190f6aac60fe8d11bbc7d035b9bfdc7ba09bd0dbe02e68871c539c7463e6955c771a0835edbf5c2f1e1b2a86dcd7436dffc050dde0e11fe310e8fd1f68709b438d06e871f6ca3fc67fc70b04d4b671282c686cc7b1d674131e757ecc6070dd698c2c3de3367cce5fc9a96dd88100b130086ccde67d27b21b6b93c6273d59a537359e689c3108c60c36f70a22dbdc9bfee3c37f66b3fbe8085d119b5a5047eb43e031b623da71a6cec8c5ae4f1c506a6e4f6847ddf841d07d462c0402736461a1d0c99d3deb280130fdca104db0a74918fc458132886c6cc830ed4d98d70fb53d7130a116a2e436071c1b01b95e68a011db25b29364f185af80d03bcdefb095cfca6836f7b7095345f67f3fc8c8961312b988c9bfb2ad9129698cddbae81a944a1a0484c54c08975a4336bbf61b06ecd6837665e96dd880f8372fc66d77ecaa334a2676ad0e9bf29ccd6f19a3e1ae405fe1bcd0d5d16dbc9bd18d98c66f4967253ee483ae98b3f75838fa2bb5f5a88f602f2de3ec3225027db4c1e33714638c9de37df1670313d11f57c7fde6bfba3143c80bd87ea82b86407e804de6c3069e58dbc63a14aa213ff98c7df47a941c1a63a50a64a4f8cdaf068d3f27dbd869f9c21a3f5455f2c62ae303f434d046ef0acdeb3b33edbf5834ded7b569c1a5da1d1ae191d63984771d91846f9843266b09df27d8cd45d647e2ea1b2041a3583a2af83a3e1b87785a9) (k 10 16 0xbc057dc9459f6e65908764a7da7d1b864985ffb07cbf26145f617201955cdb4d60fbc2c1b4f143e3668f8e6688516a6e859894b737621ecd98facb2842c07d178c94dcd64118f65085af80eaade1cb33950858172e7040b3ab9e3c2702b3da12b3275e6f2fb1c2d1dbe3dbecc365e4f200d53def00d90b0bf5564fb08f0ef00d90bfa63cbe15c7618742e2caa009dc1cdeced46d2366b40263668f97f59849ade01f5bd8cd7b6f0fe3c383540b7a306c1d857c2e4c1ed166b93c66e860fb788b0fdeee46bfbc6166892ef6639efec7b0d1efeccd058fc9811a6163d80c987217178f62f330896ce3e82ecae9f6f205d9cd116064f7f6c4410dfd90c9e30d142d1ff4b5596f73378140eb46e4c2df0c984fc3642c3d87e4c25b3fdadd881334d36b370070ef0dee64384336b8b1ed0e30bc783de3c93594f72022ca7fd06e63f0d85fb09ff7443db5b14a308cad31f76407510a16036c49dec6963afec360b02eb93c6be6b117ae1894f7de6f055a36cc5a369c05936f0b47143def15632b2551b42673b70b46e1316b9f95d1747bde25c0d921339f94d16eee2dcdcd343db54372fa19b50ddc773ccaf190f32b88e5e1337839cfe8370c5e0feb07168dae83e1af61bb79303574043e0d7d1281de1675dd650e15c51e22af90c26f7f607c74083e665f8ce6dd89a24355fb590cd1f93134bbf6f6143e37b59fa7d2d1b0ff94ef415c747cfa4a63de8613aa182ea8ff904541fb8d8f3ebc954c74c7edc1f1a63f6e17a563c05a68f811749e0159d3466e1208f8456d29b98ae3da182ea8977b437a19fb641ef1db86c08b21b039a179b55c6631a6a486fd9010b1f9313cd686430b02497d8e6d05e14f4621c1928d60e1ed059b0ed30858d068bec74a450d69858f841c322636bf445f16a9fa31463af4a00f0a19ac1c2c50e358e05bee1da077a9))))) (br 92 (br 167 (k 10 16 0x1a15da4bac830531e1232c2945d2a20c0c5663c23ef09f6ba5579b50c436dfb2a434bac372f02ee9fc6fca6d4897119ce14a20c17eca8467a9463f2318ca63595dfb2abc39719b9060cb8f7405419c8cabcda7014738cdcfe5a014a1edc8b60edc05d102812a011a253418188c05ec25392b41c313c27c1bdffdfba0ae34198c95c873ba1b9ebbbf312c3dfac3db95b8f3fb00add16940511e0fec860a04aaf622f310f3833dfb086b57dff5e1be4e53c9c80964d75bf7ffaf1cb137128836dc3ca458d0baffba6bed0b545902593d92a31fcfec7ed6e39058b79ad0dcfe5247b4996d1ca6507df36f2e10f74ca5861eff0f626a768d1b504be3feeb69b8513cf6f51c86bedabc30a68b3763bc05215d1ac8fbd19067daf0948fedbf68d0da15cc6bde0ac40953797c62f33d1ff747fdd990a053d22dcaf36ccd71eb131bbd96459fe72f34135c8b7b117ae835479fe45b936052bfff90ac7f7b795f65280c7fba147209ff0631394ff0672cc9ba56f300a2f5c2b538c0dd7347a9dbbcd406f3955c37f8375c582b8f01b17aee4272a13632c25d53f6268f36bcc8e553b41a37ac6aef3291caba77c8ecf5d7fff26b86a470d50818c5fcd9e4dd79b31dcaafe7fef86523bcc6254475275117fc458d7f655c248e427c5ff89917e759fc1b160d399506eb8036bd1e61d2a76ef25cfb25c21a005fd4969970a5f60709a46ed1fe5c07fb46eb069742ea9fb06af6213e5d7fe12a902bec855232f86c5b90474e622f2d5d2a7985d4753f613cf6c4a47317bce1c3437534e53f6bb646bd91e652deb2f6099d1c5e9f163ef1c348fe7f850b) (k 10 16 0x8778161f1f6e7bc7fb2dfaf8f00ae7bcfe73b2040ab700a3e0d7fbd8592d90147c1aa0d0e306a36a9ff09598d40ef520555179b2a8538cddb85e9a20f745effb58d4ef7a6d1bada15cc83058b107170cc60a2c85730b17b6836c834283a97851f07c41a1c7bd487b591ba0bb214342c850b47fb006141a43063e9ca88e1fec8084fc2e57e38e4596f532e37ac31e045ffec855e8bc36334d690b35cd44aa77e309de99a54cd0f66ffa983168d9fc03df00e3de66951f65538ddd735035c7bcfb2aa47f26705dfb2a04cd73ecae90bc7bc7fb6f521617339ca0a362520c17bfea35e11b0a9f6e68b0bba0d1ca0e2e18e43ef742952dc55ea70da0c7af7c6cb3ba1487ad489a39d61cacac67d9ce398fac0df6622c0981cc850b5f0b3b5c5addc866475e36a902e8739e38355f67de7dbd45fe53bb341995c9da3ccc72f521ddcc3aa9de13da779cc588e6b1f1cf7950b0a8c7f1481b200a30cdeffef1fcf6dc367ab3dee41cae837f859b548d3de6f72c75829dbbc01b21485ef9700405f7d8fffe44e1553643485948e4daf59ef08f6d9aaebc45b9015998877ad575fbd887277daff856d6775f21982d7ef378e009cb3116e58964e6ab8416634b219af218d31de8ece19c4cf2527a2a8217a16b18948ae14a1088384347ce45ec21b6484d166253bc2c6f0077d57626f15366bc23bef26fd412e10f5046b3da30f7c4121c7369ff5d0e169d24226c2bf994720b57b3fe8233238e6ab9bd88de60f9c2161a9c9089c1aef7f53e454de67c6610f45768d31e2abc6e978f9ea70f4cd2bba155ec4fe2f2a66b697a51b521cb342d6237ff74297b395e2f6335cce5f833785574d7158b042da5e3e55386b1f2f2a35eeef62374bc7c0201e1d17bc2f1f6f36a42706b1291f0a577c8be2f232fb98b00804c162520d2787c5f7317bc52def3642c289)) (br 157 (br 82 (k 10 17 0xbe46b45b060d85637a1683307fc2d29955dc5f4f0f5ad066d847ae1c5abe1575c9ae03975c87acfdca0c72157c087b1566467670dbd79e28ffcfaf3f2f963f460342dc8e56850412fad1545f4eb5eff85faa2f36e60e2c2b8147ccad033549c021463fa2109d329066c193de3fe3bb18ab8d340bd2a15cb499d68335c491afe8645a9a0d93f07e2133410b5e6b8aad4e7d7f0eed7f71e7d7f63cae3fa702c66355b540bc7c505c738596a7d7722f059aeb4456bad2a9fc2d79afafe9fd2da83426aeb37e85ffc5e9accfe014d520df0bffd9c2a031174cceacca77be4d30be0587583d73a7ca1b178d18e6e2e19a6169ed9c013bc53dc732226b4f428ab12402ff193774c7ac5b5830f985dd2651387acfac65a2544f58f28b89da884dc98d296bd5ecc63056605d319fa9ff746916b369c504f5bff760c41c520d9b4cfe03dd437a3d0162683dd0e4ac4b1387ad884674f69b486d31b515abd32489b6c3d60ea0ac7ae230163511a9a26364bac35ed25517a0f59c4ed57a93fb1c693ab6e30508bf4288bf71bb82b320923b8a83ab959446317212626236b8aad3ff9d600d1c8c81d87591584d9eaccfe378e0d387290214334df1ae7535245a32cc7e5510f8d785ef0529e8c66b049be40683a68bf2605b797c4d2ab78f6f6aba552040b0a677932a82cb538f40460bd83b90f5aede0e3ceba2859689ca5099501627ad54c29de296d6b0b02c9d6bd80b3a85ecde817ac6b43010bda56ab85a0b7b7935951bfc4702f58040b29da05eb9f84294838c5f0594853f948bd38d6ce1a82c523d72293d2314fafb28382b6b527be47aee69b582cad338f40b7986a0b770ef672b55c0b08e9f85eb59c1782464720e351fdbc72bf5c5f142c4605eb9ea704e19aa7a6d6bfe6d69ef52f616c515229a939ace644f7a9298cc0b33d600af00b7eb9f8cecf0fed9) (br 72 (k 8 15 0x1e86989141b8ab388eefbcfb644a36f718deb3f4c4b313638b4fadd7a456e91532d9c6567d153e8a63ea3bbef007eb515b1fbf816f0bb55c99453c7f6c9842ade86345a816f1bc0d9cb22092a65c7f5eed11da211c2e4c2a4642a3fbc4f0f83e064d69a24ca2715e83e16c4c1bedfb47a3d02733f429fbe6c8537bc890eb5266ce05e3b202e647adaa93e443b21eaa487f21c9fbfe9a3c4cfaef1a0a7bd88df132f81bbd26f2161759bc1f0100b376b1e122cabe44227f16f3ff78fe4114f6951a0538ab45b166e9171778fe8af4ab1165e6a96964a83493243f0e0778583) (br 62 (k 8 14 0x93010a637bd6803f6c8946cd3dd7a2d3d0d31b38d3de6202f67e98cc8c71cdd05367ea087bf4c52e32b1cfbcc7846f5a637a340a817f6fb223bd1ed9c5a0b94d91edee3fbb471f81f9d19315a8ee07eb50d721ddb6abe387355df436ce3e7ce033e904efd9c8f13c7bc7d4586cafbc150dff6be47fc759c7ddeb7c63fa56df22686c1959dbf1dcbd5e3e8c64dc80b267d44fc7f6c81bfc68fb27bf7ceb0f569fca8213fe56d45b55d7807557229022dd2e3c2459a7bccd2d555ff95621b2b258cbddf37aa9fcaed3becd898d8334c55642cf0fbd4855880fd95a594f167479650b9fa11a789e1a29cd1f0d8f4eca42e42d0b1b6486d4819339db4315a858daf07ce56c585) (br 162 (k 8 13 0x1ff7964f40846b403bc411b7ae402dcaf1b4b409cfdd608f78f5c8fe720366e92bc77f79bc70077916e46f466f7355c395ab4cb54745ef358ee2a89316cfd082e46d9c5a80b6b0fd6bae00d135ed6a40b2276a5a7d7712eb8bbc0b10dd24720384d72916503f6c9bd132c9f733a08dbdc62ca2d1516bbcfe56e92bccd1eb9c2459fcf4a8d83154576bb903ef4a8543b952dc90aa0931f96b58548c057858f48c80c03cebcdc988cd3243839481007df63dc912555ae7bf778411f6685faa5a6bb485b90f6be527a2bf6c85) (br 172 (k 9 15 0xaa706f8ada8d7010b1b150a5a98d530aa08148fcfe538e27bc498380be6a9e4abb4075ee7de2f3db68c4295830162abcdec66f5ff47d2a16c82b810de8ffd16025f8a739fcae5568aade34b2de35f7a93f47d49e497c28525310980e27aebc14cf7bc7fde558eb06fc8c3bbe59aa49839fca9e4dcc98c36bc36148b0684d36b80ed40710bd9fca8a7cef7a05dfd6b5ac85aefd637ccc1af96a360a437f01e2f7955be0c5af93eefd62f052d7ed9d70bdaf782fdff6ca93f8febed4fb645fbc3be9daffcde3ba97b13370c19bc93c94597c842950a8eea36c26497c8428de376834c46e19265a7f2a0af326c2bbd7bdfd4cf2792b86353b40be3fa6d15c2d914b5cd729072c8877965be2808586305d70a657de6cde557807020adb6a9e4be9c578a4267f4e5568e4796fd7057b2dea4fd0d1bd27927d5f0a6f00e26614a0b5e6f1563ac01b2f201fbe01dc87e0df94d1281c6f1cc837c071b990aa2c1a124de40a56d40d7b35c0e04fe53e77bdb4920cf25a98ef590259d8c936f0a05b22d37aa67f02bc5a98d51bc2ad8324dfcc75c51bd7b5eb96a6bde7db2611fd7b18324cfb65bc2950578317d9521b24cc449b93cff412a8de3992a80be4d9065509e456d41a2a79fe63bdec49) (k 10 18 0x1c85417647b39de796f032b2b55a05b7b9d616b647bef168ad9aaebcdec402de6f1c01de23b237ed2cccbd072f504de5b6abc43dec47a4580ef1b671e854f54cf327d45857c864c920d9cd1020e432f77b35a780819fbbc28b285b6a1dcad575e669cb11c8a4be0708043e5ac4cbe410a44dac0e3d2a1ef6d51b060289ab5fb64b53d8def154c519de6f4d1bd7da9b4bc14dff6ca906b93311f0a0fc18c4b50fcbf7814abf6c950aec270428d884da3dc129fa1bb411c5f69382eb4427917a673d8daf3e868e5b579bf586f1c7db5b3c37a1356bbcb5b2792cae8aa63b5de5a97c86cfd1650a703f14cb7432615e2e29e45abb83e8cad578f219d7bcd65e6f0b6548b5e4aa626d2f6bb5de057db2546af8c2b42038af32631cab5933205e08d7f4b38d7b1b8a05d69280e5beaeefd338b456ab9ec6d784f55d921dd6bf4345c707086a9da0d2f6b0de3acf0deda48ab8aae4937a0178c17ed92c965bcbe03c7e418e526b5648bdf14a4fadef40a8324de80bf6c893028b0190bf77e670fc053cb7af41c520cfb6548ee3bfd167ebd955744efe05b3b7f97a0156a0e296548c61f5a36aaf4098831cad8a52167fae5e87e823d458f47b5b261c87dec5e7bfc63af78d00964aa5b071477523ed91cbff91dde77bdd31bc09148a073beffa22ad8b1852819fa45eff36a5a8f45aaf6bffe436627fef8d7783e01936f0a135ffd248bdf3f9ac18072cbfdf4fa16c95017641affde06b9d61e404a9beabaf313cb79bc70def7687be664b555700fd5e623d22f78db385403884aff0ad575e274994e1108573589928981d54c2412a360c311f390090a2c02a64c7b90c9988b62df77926fa7d53642cf5337815f6c9b4de14054286bc93d63cd511726b414d8a2f7c180abe43662815fed913c4f268d24c0ef24cdec47ca9267d05b2a4c6dd3eed18a4cba067e9262d555d02ec1fb4ce1ca0a4dbcfa56aba650efa62ab5e08bc2adec4dff4cd1af6052f363ca0909dc2aab6a31df0de8abc49)))))) (k 10 17 0x2a823b3d58b2ceef9ff19fd1955799ee8cfe064c7bb9ea8ae1aff6adb815763ed7ec3705a5e4f596a2f3eed77358e6b5a60d2fda545a362117ff2b264262e9dd399ada0e3bdb8b46e4dc873f4c239fb54726c1ec7d68bcdc9e37a638e719bac639632b3ece415fe72827ae5c05816e49718033f12e3da10c1dc8e65f5e10051c7a4a1df44414a57670ae2fbb83e477a01cefc7e297b2b009e6265073b88ef7b7188e727a804c479f8581097091f196a66bb89f8ecfafe8821071fd14a5319ad288eb380e7b1ebbe3fa6e7a9533dc071f7a250f815a31c539c19d71f7849fa3810b3f87cfe1fc73fd9cfa0702557d90f77494239657c47028ab47afd1b26b4bb86d8f23bdc623391df1d8c39c7ca1653c377aa3e3fa5611f1d8c014323e3acec784462c8586fa28e16e8d9c7aa3e3fbb47231fcca65c44d1c5fdd08f3f0b3ec04299dd1f446096a2c5f4fc7f7598402c0e122c168eb283e6121eface39b4fb7d23d100a5b384727fd11ff8c7e120b908e17159b92a1c6bf78b3b91c8ae454ff63fa7393cc8c1f032639ca60711c5ef1bece544508e169fecd701673ed4768b9ef0a847b3ad07c1af6014fc351c2e4ddc0c86c16e45a3703e048c2c6e3239c042c54e701360588e8926f7eb8299df353936570a914d82a32bbe169d78e5f65b280bc65fcab8548b8a632bfcc4f53bc8a37b53898df8f39bdf246fc79cd8cdcc607d18130b93d618c7d69ee6c360f9783fba0e23b45df78d1ef8ef146f21072eeefd8b397ad69957a02d8c7d9a35c53ea8e3d5dc553c3ff42b98ff6502cb575ee7bfe278178f3358f2f8fb904758fc2c0c05af8a8f83e297b14ae8a4f41c1f2bbbf76428c7bcfa3bef2503626036aed6eb531af74b5db924af302325282503b6a84a058f7a92a8fb799ef79bcfa1b5768fb930de87293217737ad7bada30e4e69ba94a89e02e3ff309871e4a0463c9708a5071e671ec021a633d415a0e6a8b6cbcc63b2a40dfb5bbdfa0b3bb99c098f1e5a9694a798d0778fe2fd1ef8143768b2c781dd2a0d375ea59d649fbad5e6437aa93e868340954b3f03e1efdb7c60f956dd286e524c8c7e7d3e9e7329459772d3cfbfea1a2f7be3ed96f4b0d7cb72cfd6f12879bd0344392edaa3d3b8976951957c66fa6597f1f7baf517c7c28fe5dfb0d017f8fbd24cf60fd9775a12b19492fef9841f1ba61525cd2cb7fada86fd1e5f0c3bfdcd09efb0331ee8be3e175c583))))))))) (br 117 (br 91 (k 10 17 0x9f0f83f8e154b47e14968a44ac47e0ab1728555e903eb75b220568fc24a8ba3e151c628b109c4887b07fd17c5f73211f0b261ce47037e21a5e21dfe850eff4948db22ce2c44a7122259125e6be85930297c1177fa2fd9a5b619f712adc5f0336e445b2dc32e41f27064472f87ed91cf06adb671f79e015f5611f3f3426adc4159d9a505d9339c7ad082cc8e010c8f91e22e66ad87bc7425b9096cabb721cf7259d8e2df3eacb634655c7b96a6716e3e7a1e259c8e0bee62c036f5611ed8d0e8099a503c042796720fc1339cb4f64a7395c7437e1078815c7626dbc42ab7676627da4aa58cda6da3f1c9cef60fe78e5685aaa82272bc41fb68488b652fd2c7409be659cbf9e33ed9165a3fc90b52e04bfb64e1df70e6b45fbf8acc2fb38e73da2c7154747ed9ee043a7be7afa383acf7b07ed816fa04079ed047bd163cb420588fdab82c041beaef796f611fa0692bfa42ff095789425b78e15c84879af71ee941f1b67960dc032d8e844f95396092a04cfaca07ede3a55fc409caf1fb17db90d672df1c8b304d8f6d396fdf347bdb1a153d9dc5e935b0f393f969ec5e1effa72bc50df81fb663af839c9ad17efe28165fd24b16f2c108f95d8e54e8e493147b44976ddcc96ea2877e65b1537bf4e6392c02c99ffd47af8d7dc6aed26e7f5be3e76fcf8755be84f9e996154a1f3d5edf690702bcf90cb3527d8f5b07c77472a9d785c23f8e755c24733e65d5c66954b47e15011f1fd698f0109c77fcb7b1ff9d558f0dc3747e8e397f12550896f64b5a21082a67d24223f32eae312ebfa3f2a268f9103597c447e47cf5f98f290133d7eac02d2def892c5e6f7e84015e77d04315a29ab1318f8a18ad02526e056751faf8fa2b47e0fa19646dcb397c552c55e923fcf1f7558f4be20551fe9613e79b7f160bd778a2c7d2a3a05904be4be28b15621e18859cafabdee0ae3b16e23110889d2a9c7c1dc78084b2b96e3cbf162d0dc163e2107f1f2c04bf6ffc3fbdbecb3825421612a07575f4aa3f61c7ffa1b8598484a86e198acdf9cbf9940b3e9ff1f2ca43a551feae2e82cf630e66c2be27fb6e3ff39f578fa5538ffd85c622ce6532c4a52545a7990e59f4ab9128954886e7d5c3e66dbcb0892829509628457e5e548b5b86a5e140df15d0dcef61f1ab912bc65ff1ce86fe5471120263bb379cb7c86199af9dbcb729c39ad0b5ccfe14088b84ce2fe8b8616dba2c5b9d5a7fb981425ee2286b71ff0a509a426a3e9e58ab135c87d3953a3ef88e76e3f8522cfe1757028f8baff6e1ec3ffdf45f16f30e76e45f11a9be6371a8857858b8f22c4d84c8b86077570edbff18f5bc51f7308ff571c5c8902b88f9c4e76e9e58c384d7d7239399392ff1254211f2dc3f7ea6a8cd112fc6eae2f12036fc4fe384e7a10502a085884fe2fd872099e26ae681e44a99a08fc3f1e44bf1bf4fe63d50242a10873c33e0b0df8d17ecc2f5142447edf9) (br 93 (br 131 (k 10 19 0x3b1651d448aab71384c208712efe30ccece8543b3a066fcee8f9cb7ee2dfb828f11dd8d4efd1a89fd8f3c31ffc720aa7c9b784966bdf88d2ce9a9bb3f8477f545d7f3acfcc93321281004d9f24db168b704c42571868ff13f7e3a2380ddf0db30887195074b7773aa94e249763b33c607edb458d99c2a52fe13f46de098a56e49c3e43ef575b9d67e93714b69e7246499f7dba86697df2d8ae4e13bf8ce5075ce87743b2cea0eafedb182ab44addbf1ba75649d2dc75e92532d3861c93a97e429152dceada7f96774fcc22cedb150a8c37e153bf328a70e37e77b697ee055c974ab6ddc7fc78a9fed9df332692d75c22d3bdefc7976ee7f793b6c13eee04df34ed213eee3b6fc9561f1c935b27def8439c4db2dfb8774a79549d2c5bd123e78eff3f8a6a8c780ff3a078ee968221c7198901ffe74ef86df908fda4cf4419d51e3dbfedc2182ee2892eef268e8fd407ed8ba1f2a02265ce5d27b935ff9f60733818039705539b9d4990a2c5ae12fd8aa7039622c54536e899d46bb68ca09c20627b196c75a8f31e0a9dd1187c6128f94010575c3cb6fb775b8186e751afff94139b9d461c7f3a6fcb51edd51c9672a2d1c316bcb8983ed45e518a2f36f96a8f2a4136c04b6f704e3d3a484ba2c6128cc32c0c0112fc7efb3c94ed9496a0929eb8187cc0e5c6e7506ec7eb875498ef267ffb7ca397fb9c7db1270396dd400adf38dc5af1feb932e74e060383e6e753c9288ca4c7b7165bcb7a9bb31cf224638c0273e389e253a486e007f312f5972320e7535ca4c65412fe63f9b7ca309a36c4ca8b1039684898470c9848ffd8c0c1f07c3212e123ff00e3267119da0530393e3f0dcfa076c032b95701f806332601a700da855ca01370ca14c6f3274099fc032dcca70ddca1bcc9df2cc23f213c9189638328ea63b0f843ed1b0f8c8b344258c078fc8b49bcc3aa43a0796f62161187c71f646c3e32a0064d6a23f72241261f1fdd2ae0134d25ea0df4ca63c4c3da3f345d8f5da738465084ecb51511fbd53d1e88571d8718fc3fbd908c3e1d105587c71871be398fc46c708ca68b3090adf1d32884ecb495ba3143a3c603cae3b0e2d96d874f032bb8b03227a5fd243751bf195ab91ecb7197d2989f9e95e33cee5a06e517e069784145cb3cee5a06e54b7628e49982ea2d1c26766b28b4f9dfa5e119e06e500d2f0867b753981b952dd877734b2fd2fe625fea6fb51c90126d87d9a314909ff6ecfb678f9c4c8df08ee3b1cff3c37e0629277ddcb19ffc2da8f7ccb6a247145f3768c962d1df996efb5b51c3921d669c2d19c052c5fa5e16324d6c0993384cdfdb5129126b6ec468f9fee117fcb796745b9be7e95f) (br 134 (k 9 15 0x2187e10fd56f2cb746252ac12acc32cc207e9a8c3c8b5be3c55a59568f8a2cabb7fb1d92d8f15c2179579ec7eb8ac64c62f3d65a167fd3863c54688f19aeef682a6fe9f88521fb9edefc46423931918c78f9cd4aba70affc214518426faeba10e3c5d0fbed1c657872843946525bb8ebae843fc46ba233cedcd70f9cfac673ea89a11a5fd84b770d3472ba07dd876ba67ae3b97ff88669c0f7f5a20b0a504aba1efb462fcbf097ecf2f5dabb725985482719c7ce4948c72ed3420af679286882128cb0bbffea3b0e46918d9fc96530dd88c39770ed25820d9da3295d2591b38b3a69714b5f8306180dfe10554d4e4f9fd04fe571d790dc109f0f4436fc63c9e1fd105ec1a670ce241a120d8c8353eef8f9e84865521e8af157339861df837c1348d8909d0e8e7a32492f2fcaabf33861d7bf1fe64ef7cd1139dc5e1ae44e788c9d14cc79870d31e492c386b07681b8430f9eaa3a25c9a21a41268823e2f1cac9fd4ce898b18f4d108f8759e4b5e253c3049a5cc1d1b54da0904a709c4d55e1cb052490e7c8727c3e1ba20e8a9ebb5709d7b3c758239aa243fff1dddb) (k 10 15 0x579cf2e4c2f984ae3a5035982ca8d78305449a8f1a3c584716630970b191af6235c8d79848e5b1a7b73f9a28cfe73cb1ea1f5e0509fca998c25ccffe598d7c4d0f83e5f11d788fea062fff0e43f0de74716ec7b7f631dfec0ba913cb1383cb7e9ce5aad07dfcfeba751c585d516d116a24921bb43c8b11a89ff69d1872f3ecda4ea98b91bbdb0972684157495ab25bb18f48d8135423f5f097b7f768e2c6bd5999c273aa587e34a7fb476e13c351c0f0495348d8bd1c67467f42121c491d7819e191d181317fdddb720c6fe0f26842193174edb819cea59434c77f426d776c0e78730c771fd6e318878992a96e538041e30ef9804df1f3863b3f1bd89e0463e1310f0a9180b95e1fc8d0b907a51ce3abce71d4f2597ff897267b2d1fd994f675182f76943c76fa17a3a3c655939ae310343271edfc0df1bacca3818dd43044bb1b861fa3731618fb85356bc623a2fb7c9312d4588f6743f7da33dcab5e1d03f620cff68c08999250cab5ee43de3968beacf997a3c76e2e8751757b080fc37448e8ddc237f8b3a22d3876425345af068853c5f065188c84670690e3fdc3b215e4e741a86086191d3d38be1bee3b13d0af7708f24ec3ba79750f38788b608be1a1922f820571d0985daf07747030ad5055193c2b861917fd3b900e756d1dc3e4a7f76bc305f5ddae63ee06ddf896ab1dafb1e1bfcab8c66695e692a9bcf036a3267b39bf0be7bd2678c5ab04e1dc9a23e0921e8ff768cf543349655e17f49a4de784ebe4f391873387df882cf18fee6399a7bf1a090c139121c890d594f707d3e8e12ab441238712b298f0fb338bb17a30d18be25d790e5890411316c71f31f1ffdddb1786f3c43c25fbf198de306f19188f48bfc24b1f234e341b0f3aa27ffa73c4f7e5f5630bb87b3b8ca459dcf70d19fc5e8c5e06a3c234e0eba2ee63d7f1f9a4c7b1af79999c4fdf09ca70e5bbfb0b1f99e255c33f040f1caf1b67aff33dbe67afd8fed18d70edbe1d6be95e0dc4ff7a46f3c73d539d8dfd5db93e2dfb85c0bae43f6c9f2b857e386c707dc415e46cefc099639d531ddee5f6cf721af97842fe701170bc485f0f451bb4a4b21a5df9ae979e03f3cd75b67dfa306becbf020115c7c60a854eb8c31ff9523134ff8f6efc46b79e31cc86846cf0f1eefcc2ee19ffd65a718ffd8c7996fff230df1e783477eb2f492c03e7d53184ffdd89a0d0fbf621df1b3c4ed797267f33c1b7e1e0698b5efd9e04c77f776fdc7ddb8e0e309fee72640499aa7396a4e0623aaba9d0e6107503a200a300455ce119c022a7bbf3443a9625dc30c39fcdf4424014b60e3cf0c38778267bcdaf8f0bb849e10633fed8825b9ec29a0f0494093e63d3cc7bef1807f95c72d8083bc7e629e0ced14613aca3b125b01c7ffeabd0f1))) (br 145 (k 10 17 0x3b110eb7e0b8e822cde8cde5feff5c172ce4122368bbb1dc7bb32276b4c6766311664b318418a459ad19932efcb06d2debf91c3bf1398eb2bf8053c4ee534bb1b39d565e3cf43262d16527bfe78fa0dfd2ee7846c29efc747c0fd501f558255308fa916aaaebd0a1f1ff5c81d7a6c1dd70ee3c4ef6a8457a1ae7d517e9fdc66b3909d97ffcfa9fc563f95d2154707c86d3ee6a7f551e919ea5daa96f61d0f6f569fc969bee3e2ebf9566390a91a5ff2ac3e63ff18a6bd3617c55384ecde87b6669cf4609dec54e8f8937faa7f3a558d589bfb06b2c310f7a310272992ccc95f8d4d939f5472cc8890efc43aa3b9e6c3a5a353ed3cb7b055d3ff3c232d0462c797ec69a25b12dfe5499435f92cd5da108fecf701f359674393a2af490e78dd533c15678e2cf2ccf356ff0f4e8d71d465e8f47eaaef930bc8c5b462da44d5619b382c28acde8f44b4d07b1258d4ce4fdd2f10559bdcaa6cd211b3b5128d4766fdf69a42a7fb39db1128956767ef2caa1ccb8634d5da7f0e71456551562d0ec3330c27abb6ce1dd3244d332e19efb488266a86d1cadb6ce0ded223be561b0e78e45cfb5d8b8171f01cf354726caa56551cff960f954dedb389420d525104dcc80fda9041c7db53dd06a8414737b4c72690cb22cde88eb38233aba7da4479b3954aa26904ded4b226a3cd51515a59ee464b557a7ff36706f68da6c4e5587230ae922cce95446539e6a9d0c539e9c7dccd7a8c7c219fee7961cd5738822b7acc7e14c9e73130a9eeef1f48f354f71109dcbef56584ee53a30fab1fdc1bf515d5d200b328038df22f2f4b39674e4ac7e2349b72ce64f74b1eeef4f7c3cc6252770fc23a4d96a793a0f8da7b1f2401d2dea913d894cfa2376395e9874989b722ada8ed89a4e851f259d4989b4f0c467c8ccfa0ee57a167cd2cf43f94e3ca733d23cd55201291e91bb866f5ced356d4899e7fb9c07d5738bcf0407fa4974dd5f7db7e1e6a9592c8f48f702728e0441c7ad5f2a672b124cb423e05c6a68cac4b47a48e5403c0565d2475f1dc741ff7167f29c021ea9ecfe5822387bacb7e1e55f22ca4702557f23d9cb391c8a78f49c59d38560f5475c9b1ca96b2931fe9056190e433a4b2bd368b381594436bbdf1ce73913a7c81a93aa6f3c7efb170487960a70ee9a6ba28dde7db36b4a64763bf525e3350ad2c73b38ab2f1b318e58ebdc732dfb8ecc45b864377ef2c763bd223da9674d85715837148f6874c5ef2c12dbdb8e07c83541f3dcbc6cf888cfe46173f85f1c39dfd9cbc6e4f50e696994125fad9c233fcb678fc82afaa3da73cb11bc9b0a918bbb5a13d3bdc3da32b046f65faba459ed919b154276a6f68c47a426a336e4967a8b45b5699cac4cd5d269291d16fd539bf22df912eae315412f6d4cb627b05650ead8487f451bbcf8b) (br 147 (k 10 20 0x11dd01d7823ba3b63c8c057ad0dc6388addd0051bfc301c0776375f7e17bd012789ec7e3cf0d9d99e31bf2f470ea319b2b16af403afc2c6ef445fb12f1dfe104cfc60e2283a4ddcbf01f3cad51ff1c6a2b1efba39d8c3bf0dc82119d5a0ebd0176bc771d0bffad178c77b87573d0856150720e5d0927fc7aba42a1f86431de9350dcf7863fa79542ac7ec8f49b0c39a856cfd21043f54b6281faa4e6e2e693b8c5ee1b172b8ee42b415c4e74a9eed21776750ee8caf7469fe412d47c07e28f58f374715ad00ec743fe0ce9eed79107445cc3a0fbd5d154a8459e3af7f854f5c5a8c2f179bbb374bd68fe126abd17e23ba113a158b954fe789fc825a209b3f8bf1eec5d63c8c7c003fc1d7bb1b2d2a93f3caaa673fe38b46c88bc3a8257ff08a7bbe287d4f20af290cd829a8f3aee9c4668ade969b8bbb0ec1abb926b4ac5c760ea32bdd135ea6c88177d25eef4464c43b7c4684444311219d7a278177c5787f5a29273a55e2f5dd389ce857dfa50378c0b8de3e20d8d4ef92b1ba2e1c8bbb82b79371a88f74e823c51b8bb7569108c6744c1dc78c6c409b815e3094ad1ad221497383e4476a88cc791911d5a2dfc2229788159d4a11a75a2a67da3abe5783ca9fb2b8eef77f17c6f1c998df63fade235fff918dfd7c368dca70a4d89d69d349fc03afb90fc17f498f438de4dc2fe3713914f9fbab9e18ff9e733eb874dd5a4a04fe0fbeaf2a98fbe3cc2551bc655f2a4b7c5e861fbed1dfdb8edba15857ba743d4ac37762e1515eead16ac68c54dd84aa9b1e28b1a3e2556369f2bc52f71d0e9b8a5ee1ece4d8f654ee91267f4eb5ee03df7ceb77f3bba35d8f37250ed883af052466ced88ec54ec3bf1f7c5e41537118ce1153e3235f067648de99cbdd5ab8ae2371076a65611bd88fe8392baabe1d2ba4e223721d55f26c3cf4817aa54faf20ba8b18bded4bbcf8b) (br 81 (br 101 (k 9 15 0x458b71dfee4b70211c7c57884123fc909e1343ace8b13aadb9b06ed91f9074f92dcb3c596f832959f45748ce5be45958872df0e51754ac398b22cabee9898aa572c27acfe4e4f73bf10e6a93db873562cda304f50e4713c8f7652a238d8f837671ea3fdb62797484d1caa96f61780a29581923471f1a6a9be24b2086da41b77690cfb8352e8ff90da3b7220c3ed0d49c0fd8769771a544ee4e01c99dcee579b4129c39b4897d8f761da4be7c320267d3acaf4032f2e85eef671497808f6cf3e1f138ee6a3b97b4b913e43a277ada0973fc4723f6670ce18735d106703f4bad538d44a3b67393bdc7bdb3dd4b0e797baca5bd254796c1ffb27a89fd8efaf2f60ae556de4b55b4bfee5781970e1ed1f87c79b61d5d59c1577bcce2739c515e32b4b0fa2146d8f7fc19c7419c126ab9128e2dd8aa77c93ca73900827c8f98f3904ff31c9c9f72f5d992114e967f26ad9dcc939aa6f889cc791d6513aa812ed2d78f5c7dd3c3dbb2f1cd5ff2600ff03f57cdba1) (br 107 (k 9 16 0xcda518d36c880453a6975452dc7c89edbb005d806720194e5a112fd414d540e3e27fa77c5327776d48499c5e583b49e49b9460447d23929e3bda27b9b66de2f4222311c926445ce912c2b2ce9622a36fca7002b388bdb693001114fb6f4a68b22c7715d2dd9673b8ac59c076e5f90510315db229d49b0899205ea3b09eed0f10e766879c8ee44a844e4f48fe9544f85fc075546eed846e4d70ae54a5dc5da844fb22c3f4649add0821e2b77baa392d8096d6ee73426e489f26b6fe4e8427906dadc8805c4fbb7459165b4f2719c8b7b466c13d0c98421e2781b6b7334e62c7c7f278e49fef88f453271753ee6d8048af865a7692d81c390396bce22b857798194b728e2ddb101bf94e3e3ce499a23914e2323b92a0dfcb1c63c3fe5388ee5d8370f46e96ed3863ffbb73e7d40fb9b71aecd9623b34a89e68a32d88ed1463717cb6088c465472d777e58917bf9195ddc59d) (k 10 15 0x3dc7c5efe70e8dd868b8746ecf73bb34a232f272b6c5d25fb92c66951db8776c7f1dedd5f70c7bed446e2aec3ed4455d88b77a42dbbbb11c9990a928bab6c79cdd958842bb38884d1f7f2652ca62ccd0f9a28b46136dd9a8e5ee25c712d9cfe7713509ed22ccd255b398e842a44da0a89721ccb28b4c5813b05ccbf5766115208a2157b39991fdd99b0faa55e77c98e2322089ddd3e985c9f40984056518485c856071c46442b5be01b7518fa48865bb5e2f17b9178be5910ac6c9602bdd89f963325a15e3dca51b740cace96bdd8fe5d6ebb09a574566452c98ec0396361105d514b5eed29fc969c2eca9aff09fb83387d481d2b77ba3f8569ea824919ce53477fed25165aff3ea3348fc9c82959528f5aae447e6ce25158eeabb4226b2b75129ce13ed1cb76145ee52dd42599c9129cb69d944a625204d2968488071bbb1a46c8cc84b6710809cdf5d95ee8c74a0ded27e5b916747e4fa4ca5b1f24e41f00a2fdda454a4598444e460221223e11c8fd0ccc7420463a16172949f0752a169175e5ee39fb5402f77d073c851e9f96ed7db7a27084ed8477fe5b107b1bcb4e1ddb0e528fbd5deaecb7d133797e4e80fee690442a9debdc1bbd6b8458e54ebb096ce7b84655ae75dcc8768c4751e232ede82ba3075dbd6257ba251e509583e11959148f6a5b39b47bd51b8f96c2ebd23b513d89507b16ce0e95a34a44fe0ae04de518e6f446c427889e6ce943fef2d98239215a5118fb26a57a571da7dfc9f27dca2d1cb0b6ee8c2b96715e5c5693485d4bea42f6a9ce7715ce73c9195ceeec3bb2aef28c54c9a44ee64fe39bd3e6e5b627d19dc9ed05b765b021f96d3d292653155dc5cbf73616f90b48ce8c4419c8cd1232c3346554b223e7d8cda6d8d36d651e5c8743a8ce6ca68867968423b499908ce7f6a69644a8d5f1c07b5311462e8cabdbf8e46cc4603f456505103817a7ba7e3a107b3e1fa670e9d49f962587a103f2d989685652643a844206394f87edf299d9e3e14a07746d9f346f222d196cc7f1fb5ce86a4e4f13a36200fd258f3ec08949ce9e92c7917aa22e93986d80445e9f64e746b9a9aba7625469462ebd3124fdc7bc593cc9fd162169b6744246a8736fb1e353d3e67cedf2de9f7073dcc47de10b724893dcc70a6cc8f499d77bcf84e35ca3c03fb12814226b9484307c9089f596ed7f1))) (br 94 (br 154 (k 9 14 0xe652f407d75f5e85045fdcce1caae1ffe0e086321fff541a954b5cc7af285119e539a1fe744b17d2c288ab52c8ff4e689389c9a8428a6911e921e4d4ac788270ff1aa1ce1f7e1465bff16202ff0ec17fa31c417fcb3b1611f341f1b464a63a11fe5978632cf5363d5c7e21f9bd07bf0de781002ab7e96be1f108be8cd866461fd14bc45fa43d51f7443755186787b1eaa1f203ff9fc02ff2cf500666fc1d7c4290efe3e2af91a6a91c3ce0b25efd0a07914878242674c92fd9882847c2992ceaf8f5c114fe8b3b34a1eb981c29cb083df17f3f480f79f650ba9af55940769b236c3d52c85681f964af5d92c4bcfe713266cf2f0703ffe5bd1fd38be3eb4292c5e8c4e4133c82e63bc627d2156c4fe89ed292c9963e796c9abd0f193) (br 64 (k 9 16 0x9c0d76b993f917d2e2ce279710c96e8b4d38914af190730648a1eb62c5fb3f1e117d73d7f2fc8be46678399edb544221bf3cb397c5385eaa5f1cd28512df879d56b809ca5ba797e45e394be476fb3551c7ed7666ce52797c466d7231e59bca5fb3971677f832496587df8289787dfc584e63d6e361e4d964592afe2c45263c28cc0e332f63c5e99e3d6787532cfbfe5047bffa4a6785c6aec7a23cf3349499477e1abb1cc0e84c9c89bda3b8284a74f6647955253a1b25e20948aebdda08f7c01f5da1b11a599bf661a8c5caaa07761afd394413a9803c5080ecd2af02b3c4afa63c95dd51298fbf12a1fe2ce3676948846037e2200a5e36e0be46dc6d778f1dcf8ecf477c4ef8d9d914a1a4822befa3bb1e9f7721cf50288cc984948a44eefc76226c334abd065db1088c849695680e3dcb324da8e0649acc7f66944e8569116b9425a75acc965abc760f13bd8fe9d6e785022cd28967c4bf4767d236de8b7c6429f27e3263c1efe191fc1f5c66cf4b4e210cedc88d84528ce5a68428c5eeedf193) (br 55 (k 9 16 0x5fd2bf0a49ada117ccf5f9b1efd24d6805ce7b3882ff1129570b59ee61b33bf17a18922f9696efff75d18f468bd7f0a1685933f9fc88041e85e78954e3fe2cbf3cfd0bf6938be6aeede3c0d7680ebdd97e7bf43363e4d69fc055b267fe2058b1e8e57676d85a445e8783551c712dd9c89e439bd01b6ec33730059e318ecefc2861f36d26847a7f1106aed0f104eedf7f8b5ef91f42c59e6de3c2ff122d888453e5e843c64c2f805df3db9f3cace79c267afd845f9bb3e6896cc3767227d0119af899672c28e53624c6f1ccf4f2d0db8cf0a498b7f926448788162c55e27b6d1e439163d487f83f88f2226df460bbb63d03f8c99ca7b7399e1a85fe24d68d4888b4984536645acf735f90c4917ceccf2f8cb9c0a45bbfe23afeca06ece44c214840573336fc87820be125cc229a425bbf476e110fecda9b0853ea116f48e5d39e01f696af778f2dc96be5f9efd16d9e5fceec220a7f797ab67c2fedcbf5faa00e7afcf7e8e20bfcf42326b4cf1b6d9fe2d7bb47cce0881199bf678d71fa5842e2646a16298e5b761a915e4b547a28d38ff30142ecfd2216732331d679a92663adca603816a9a96eaa717a3b21935abd32916024b5b45f1792a3cda6a1a96af0a2f096b46abc2a10d5d9ed1b28678e5abc8f04c6172f884bff30290cc814d4c68a01f1c6ba48f7c319b31bbe52fc6a3d5b37b43a319b03df96b33e96af1cacf3a8532d5e3ff28d89d26cf1cbf541) (br 163 (k 10 18 0x46dc96cd21123b3eacad1738f5c4e3e7f889163df211b7124e71eff11d5c8b1ef92fedc871c59ebffe935bb7f52fc33b1cf24733c61a88ebc298e455a445e843df2798b1ec99e5c4f6d9c47be479aaff16551eff11b6bba85f4bfe931b52f8dbb712ff888451319c6499cfe9338dbb7298e227bf3dfe221ba9144c6719267d5fd42fc20b893fe5baabdd9086bcff17917c887be7fb34a75301cb41db6e28baa39eab9ec227faafaf3e0d52cbdd8bc29089045981708e55e7945cb7633422d3fd571d474072d39dfe594c4d5b1ff8d573cbd8ed526701cb4932133962d16d571d4775ce2f2b63ff1aae3d7b3f9dab21fd4e72ab8ea3bfc766644fe223de71cf55c7524dee7e249ce79222ffe534a21c0739e581a97db761df1424c978513a4fa5b7602fd6696ddc4900744f7192df38ec896de7f9f59a7649adc64b7ce3d5f8ec878ff12669d9a27b8c96f9c0c89be488b77ee25b7bffd40249bd80319fe3b225be7334eccd3b10e00e8926f7192df392607db222ddfb88436de8efff516f9ccd0ebb334ec43d51d86566ff124ce3c8f6dbb18eed096cb7192df385334ec3bfc2f80853b8c8f56f9c0928ca4c8885163df23d93174befb6e24fac8723201d2edf39fc7b2626f12df9223e02e10eb30882a101708b598152d094edf742f8089e59d2fd88c7cb0fe171f5418fe5fe4f2c04e8e6f7c84af40e1f38c8385b19aa399dfe0d7f8943d8f119f14f22bcb19f144f2c2f851faa1fe5dfb13484ffe59d8b2a95463eabb8c65f131c357606b32db552c2875705a48954aacc6fc9d31c7666945d29daf439aaed334ee2c7cf57454e0462b33b4b7f6c223491cf1ba66ee77da73cbc28b7892c78d214457d6f8992335a649799a57b2604c220a0527fe27138785a9617f9d21331c96fd88c787ea819f2ff2796027463ff397d5ef90f41c1bc70e63e3b8cad109938e39632b6a8cdca3d733bfc8a7f969c63e48bcd44d2587a52763c4336fe29e5c6584f2c2f851faa690cffcb3a1fe5dfb18b0bf8887c8e2ccb3b1f36fc9917fa71c6a14c6abdd8ddc917f33162f350a374bf1c945e6a46d8cf31d6c95ebb2a96f3476942f768789ba962f764b2f421ae9220bf124322f8f4331917c7d6c2c9a65) (k 9 16 0x38a4c236c71930d9440f6c5fe8857ff171246d0ea70e9adb16f10b42b8c989aff16bba8e226c997f6e249325faf9b48814d47649b35ebba97ec22f45664219c52f4ca109dd7e7cc6a5ebbac4903e085be71d911eff1d24fe2224d6f9c49b33b223dff349264bf8a5e994e77f11effdd499d280a422f77a27b13487f8848b5b7649ad85aa3b3d926b7ce2dbb21fe212d89b16ec5a16a9338b7e59a1c7ebe971667db760d78a11161eb6336797c9855dd448276d365103db3881f7f165b45b88ed7e05932df102c5887aa3e926b66925b45b887abfb6e2718b10f5499d1c2d4b7f3a07895c53588b426ad221be3266786695f6feddb9e52c15c2b344d22be08c9887fad0164cf4bfb7f47a0a9371138776db778f0d39ebe7a421d87ff83f261dff127323e4400e3e48d50f103b099ea9e5809ef9097c5e734310fcb29766917ebf152c2c5873f279bf06dcd2679aaee55e27907f1c765f8fed7b6c050d2be145a46294c98968bbf716213cb3a71b76e61330d99f933c5b377e31e598cb7c7bfc26133259bb3e68b46a2dd7f48d9122c6ad21783a5e122c6a1d3d49ad6614fe7f1ea5c98509e59099cdef91fcc43e9f97160a6931ebcc93a49a271abb89a01bf1f09ddf1e22c6bcf3f6dd924b82f507d6e531272cb6c79933eec93649bc71e73c75c5399e5e6a8532c87))))) (br 151 (br 89 (k 10 18 0x635ffd8114fc40b16f75422390e858b5a68812f6d8162fe8b7b396763fa82b8e843d1e83fd00f6f8c4aea8ff6e8b5a33158ee27e3df40c212baa54283e2fc86d953824ffa44bf38afe2c16f18bf50c7b8746116a2529f099ffe493e93e924ae89842b3eff8e1415b64443b53051e3165fdb16db862b5556c5b6e845d18a68b5f6dcfa2b6c88cffa111cc5add6aafa8736c28f2afc51e3162fc9b6c88fb6c1451f15fc5fa887043c56e8b1176a08dbfb1faa0d50888e48446da2ca8739e7bf6f5319caa5131a6afd6c5b6e22c3f54545a9462d6f1063ed6135d18a689afb6e1efd2fcadb2216a3f544d5b8e62d696fefa872f04e5d1b7c3d2a3d5acc47e12c72d4cffa2da32ba3cca5522d68f445c1fad4c2c4cd707c882a63e46d9b5f4b42df32952dbef075c6d2a5a61554ca5b30be9095e08f8535df4132e3c282e46a844f3010eb83ae89adb70890954b6dcab6df7d5041f03f2a6ba0fa68454e3e18ad4d2ebedb87bf4544e3f6c635a87adc7d4eee22cb45539d4cf2d4ef28dd5141f156252344a5bac4cd73576bdb4103b8f4e0162536e1349511be2ddae7916727796df0c4a46516ec4a5ba959165a0187d6e5b87c99f2ae310a9d3d02645a966145207f193ca8c4d7aa153f98eae31033febade2075c950fdb052144538c58403fd6dba11cb8985fed8b77f165b45d507a9a448463d88738f4f6e8b5a45adfdf53718e3d154d0a81ff8ba3d4d23c47a5d0041ff8c63e18fa4b1eba39fa54c70f539a36bf5ffec280c89bff338c57e7f055a5407f1d53ed44b50a06503b1bf07c1f510ebfaaa6ad46311d0553160184b3c7207c253aa6f4bf17e775c2a07550e9b8bf3bae5f81f3289a3d9f12192d467e3dfff0d5c386ba21a86ba227fd25f46ac11df1ea25f838d163d8709aa8edbb) (k 10 16 0xf509c29ce7b6ea805ce63d85fc8e2d6eb45b7aa4e2649fe2927ce7708dc4286f6e9d699211e4f3939d388ec73a33b8be469c2ad0b428b5d85a148b5b77ce1b96a73bca6a1d0eff0ac22b445adb11dbf4e711d9389ce8454db7a1578e30e88d69ebb2d8dd14b6f4aa3bfd8eff9472b73b8c6e745e2bf02aea1c23f6dbdaa08b98e6e5e716c8a7022e76de9dda6c070a9de4c071cf69c4e40bb628eff39c37438e7071d292b3ed6dce151b3fadf39d29e5465b2d9b9b5cc1b851c9ddbe50fb6caea81437b605d3677b6db99d01be9e3bdb6d4bd38b5cb7c782bdba93d46d3c35d68396f3ffce23bb6f4087362d1b3a8b77bb7cf57f38bdc9da0aebffa5b365b762d9b3a5ba902b898c8edd6f28633d43262117c8f127ed8a45f11476e569f3c44c285a6ca01d6c4c22066fcd8457e9b320e916e568d96a5a9cad1d0265fa6ed054c46f88449929377e22dc87c5a8f916e4098b3b9114d5a18df8437e2f855bfe2847b57e2a8defd881c7eea8a813465f816a8dff3a093357204c23088193c622c2ff5bce0ae1bbb8d86ec6fc6d15caaa98f108e2c4cbd5cacd8b5bb917e856fc40f937888edc8995705f3653fe4c532768be2a6e04c2ad22c54da6c5f5b15373a9c220db1990c7994213f0e5d0bab64c0fad4d23c472b3b1c13d87bf4531c8b9571c93a6cc83efa37b48db04988e8fae4c4740982a5f115a53141f1c83eb499c1f026526e15eb309f18efec1f3b8b2a9391118ec0373fd950ab3da1b6386a46ec137946adaefed6e55134d917719aa938c766aa6d4ca7fb099f5b380e3d53c4d726e8a271b07c6feed2213aa9bbbb6f40cdea6ae89f26afb92a938f859d1b90548d38465755dc58e423e38c2689b6cb26627d7246dd681faa01cef57ec7a8389a71f5aa3d01521cfd1532403fb0d795dbbdb27df4b4720e527d7709f89cd5b7cf17)) (br 92 (br 130 (k 8 13 0x4b84c1b84f9496bf73129f66d4804337f96d784c4ae61b257da91f34c8cc8837cd5ec96136659b3d7c3572815a6ccb36d4a8c3f0cd7de4627208afd2db2afda30159e37b4bfdd22fd4d7f3ff9c3d8157dca2fb9d5087f92ca71919bd213518b391c61cda42c596ca46c940ae32ca60e65e30d92a3771986a06f9bb35a33472cc0fe311354d18f34da991c9bb31aff964663095343c423ea7ca700428cc889d088b01fb11884d5843c4d61723f851e59911e53a11f96029190f2d50bbfd163fe8935f3620dfc88b3796469d69ea15de44d4605fecc63a688d6e65eb84852af) (br 126 (k 9 14 0x330cca43ff206fca5fa9317666bc20e68a5d8546ca4cd1e934978543efb461a7efc81f8bfec57469a390a7ed4909148e4a95d388c2a304824a12eed8bc24f2571f31b8bcfde8c64bf348c1b6d7371a5d877a57ce569d733d7e8cd8bcbe36e787d1ad394e619cc8dc8c3f3e6374e25051dfaaf3249c3773d21db24d4487f50fc5ffaa7062efd5781f86d39c7ee7a42fe20a8c099ea1d7c8eccd7b4c4e5ff0e6f5b60ae05e51ecef69a8f5da72bc936659a32df0140ac68cac5b26cc88d338c28a3b57abbe55e375d8ed79ba14c67fe233ddf9057302b3d3541f0d8ddbad3fce415fd4663f6f873fd8de617b133d71d929a5ea02aeb9d5b62f17e333399f6729ca82a15d10e6bb56d8b46c5409e5aa3d57bdb919ebf362a39d5fb17ef5e651a9c415cffa3e7) (k 10 16 0x1196681f9a998cd3322aae60cd348b9d387b8c88b1e110dc9e323ea44b1b29897ca67b43b375969c18def2999b113298f5ccb121ea71a89d9a0df19a9ee58cc6b571e04ec13396823046a6e3e31dd8f70a5fe2900f4603ce17a36b8bccded55d0ce589c6a1a80269dee58dae62eb1f28f65e6b54107692cdf576eb5d6e3c6ebd65873dd7a39eba504e6f8f06e9dcaf47ff85188ffab8a774527a3e6e1b804a4f5922ea8ee804a4f7574a0026d29dec15c53d5dbbe7fcb07be7f8cc5fca07f95eaed5fb199cae61152116210afc1f66f60847f87227d9cf3a7062f5ce7d89ae53ee845c16109b328d9822c57a52a6e8d8aa8d79e485e8f4bd957790f7cf28f5359876aabcf4411eda8f879668dc9ca0fc03ecc8cb5e0948b37a9b099e43df2441f39c374ae3c3e45eaeb98332bf61f1287c1da6bd1995fb7b0be15c7ce78703f2ccd337a9a4415fb0ab93871fe74e39fec22541bbabd009cb129194e57edec4a3bc78944534e575886cb442fb0922dc782796ec426ca6268d447ca2f39cf59c260dbd34cb621a8bf94dae717f2c26624eddd4422f6611dbe7b1925a729bd9a41f1a5cea8c6bd685213198d55317f2a15d067ab87d68cea8663e72d50ed8f94dbd1cf5c06f1faf28bcdd59a39670986ae60fbd53cbf3ff8854be0aa35d0f83999bd4a042ea3009dcbaf45e351b8af976678dc94731197f293950bcf26a37763d3ccee3d5faea52fcbc0acc46f2e60fa72ba3ce1993950826c54ca8733603dccc4af1f85221625578392a853a785f4f13cec3ea989e01d5ddc5fa786d287d75e9c7e2ea88a86c1b5d2a6a22f2a76506d7454c36baa22a6d1272ab284e54a98a9835364aee272bc38546c4d4abbaba303aa1370cd351abed3ba7c7bb0d427a0bd0d43cd8cc0f3453dcc0fe3d395f244159dbd691e5d9b1e8efcdf84a845d7976bc2233f69bbce0aedd28c38e9c93488c3e11dbeef3f6f97308854de6052fc8aebd17ef5e726b4b75b518694f1be1742e48cd4d72ed09a55cf966089df38edcfe4f242bcd6a814ec94689104bb3663c3eaa13c249b1d87de60f86de94d530f4677e943bd26c36e9732fd98ed7e1daf0bcb5574c939768cd370d6a8732c4bb0ec49b31c6e3fe7fdb))) (br 101 (k 10 18 0x3f386c86280e108fadcae0fb988473cffe4c238b39c44232b119bb7720d90c507c44436f2c429f263c888e66ba5a3f0b925b9b22dd926b73ceb933ca08c5688b7c7e33743fc2b693cb4e6856d28cda2b083f749113efe236dd8ba72dc7b6cd211fd83fc389687ff131bfc98a24593026f6052335cd28ce2f6327381fb276b496e6f9a2139edc42fe21fa144494bf1f8dfac534825d81e3e1588f69bb7e45f0ad186e1be9cd1a7349779714636a5f4858a793bb7161ebe724649b8f3eb2dd96ec9117ccb42212d88edc896c46398cb262dd8edf6233b723b6db7e749a8d2145f237b00b17f9195c35cad384e571484c8b5b4e13ddaffee915c462ab7cee439d2690874e3ff842e7272b0e61327d28c17e4f48d90e3e21a7ec28d2448cfd89c568788369e158d9d8e921de9fb6de838230eff858b5a1e76c513191852a633f858b0f037f6438c45c91b0882e921fe6d11715ce4e562fe947c4cd237d3b3d479969ae4e28f1d8671e63da44ff1c6d8d4b7ce0488e48ac8628f8cde20bf7e5cc083148e488fc5f25fd5186efa26bd5a9912b047e41527345ba0910448fd7d1e908e2c12e274b934bdb6ec5ea9e4b67d49addb96cc6be8fc7949dba0e69e53e2fdb8544f5f47e24f89276e8244f544ce21a910a81d1faf80e4f2d181bb914f94110693f53852dadc2cf56df913c8a17412df48b6f51f9116fc84f6a624caa3f7a17247df108c47f69edc7927cd264451db36791f693071eb98f493e7e539d38518f4cefb06b5445531aba763a7c25e8aa0359cbb8f0d44f91a26a228edbb13876a484cc67ed6de60e4df64845eb142d914fdf9631efb5be379373d43bf5e75bf2a17702a6ae135404d55bb533651a98874b46258dd1f8b3fab53225620a324b460abea31ec55f48889987a1c32850708fef2e9232158b7c6339041c352a8ce169d45bca837a990983acd2429a491aaddbe9cb7455be516e04dce2928a5b9d6692d20f2c8cad8b7ff9401fe0e08ff41114d7715b83e95715e3374234a5d50513e4cf36c55d22b8c9190f7cfa87bf5fc1a96e31689930a5a8352a1aa32bc58eee7b7ca4fbec044ff5032e91531b47ec2857558b1ca2ed838e58c9f4c7ff7d850ff8efb425be96164c03a38b31c2b72d3383ff76d38aa31d54716553d394574ce3926a7cefc7efbb62eed783cc59e6d9f76e8cfa15f873c93df8a912b3c8b7e7345b7a5b4e4461cbe228cd82aaebdf246449af277b18cdea850b55e498b8180f49ad5793bd8633717ab16551109d8ef47747f627376dd86e7b03f6cc72644798a272b1bd50f69c8de6dd0a9) (br 98 (br 130 (k 9 13 0x1ce4b0fd9c59fdf372be838f205c266b1dd9658360fc1f8d857c632b18e4389b3ecc7766e1c78ee059f2f87b3b96933e1fa6a2d18c7cd21337198dc88f880264bf9cf98f178e4de5f90bfd38ba8b0429e5f913845785c2a69fca081187a6f97d118481f8dde60f8b72039cbf9858b01e14f9f15d1384f2c3cd74b73f3fea92c4bc22b4e7393b33f91ee86edd59d2c1f0246bc964b25f3ff23bf10b3454cbbfc288649d1f100598cc9c4266bf18ba5f26a30776a6560fbe829aa69a5d662e464c7227f1e5f3327e58513e4bc780855e3885d4de091170a9b5ce6599856424b39363926b34e39199117134a9814e44437438f10815f8c96bf25211afa24fa70bfc5f86c8a693235135789a036bfb2dbe09b332c28a726af0fd1b1) (br 126 (k 8 13 0x3b03f3466dfad5c8620cbb5e3b17793e89d18948d8ad43b5e11af93318ce896a62f228877ca97b5315e0782b8e4c23bf72233311afb50a96a8e329dec762f0f0c79a461446270f19a548c7ddc9815a3c60917cf68fd40b95c0f4e90f3ee79ccd0dbb2d5c896ed782aec5cfa7ab90552c487dde30e4d5ea178f827b5e1cc6124f6e40998f0f9c52ee544b389c2e71f89ded7bb4d4648702a088c9a25d1e373e6a84fcbb381bcb678cf9ace2fe1bf3ca50bf0264d728c23fc913fba31e476faf0829fd5ce72f0893267114be4767739abcb02613e3fcb30a1b17892d43e6d4aa98942f4a1f54e597c17728839a0b97a52a2d4098125846a9a8ddff) (k 10 16 0x63cc93b4663ce747ca6a277ce587a83bd270e57a4ea4bb08fd7244657ba7f0f9b46a044ce0994ddee55c023687e89b251837073bbd026cc4b766601309da88ca13bb032839592d9fa8f45d4633036a08bd1da30e5981775e6130af17c77c38e1b26866f6ef67007ba5e96232b004d1b30a0b918ee3d8f8f7fc234d5d6644171ba9ea23dfdd1babd25783e3dff967f3d4d14de1cdd2f5d46ed2827034f232646e3e7cd32370dc03a701fffce59b1cb188803ce6e5f99a2bc67a851048c56631da206e707c887af6e503ff2309ef60883c5234fba08aa663cf5ec9646e46382bdff08bd49617e88c9b8f61b94d89ce4bc641c0af423b15363223d88b1ff1792dcc4c97bd66048929706fe9227cb663cd2fcae42f13774e79f0d42e26b3417c7dd35c9e586ba0e6718e3affeec07cfbf9104d67fc7f676a7f25978bdda6b10213d5156135d308f69a0884930bdbb89e864c63bb6118f2d0ff72940891b10b49bf211f4fa7dd0bae43e24dc844c2f63e9c220f81346cc212e96ace4cd7109911f62088fa75e14a8ec5a8197a9b3e1f17d67616687c17175ebb07f440c6eb107d98c518cd84ed78069dec23930baa2cd1893bb0f0bd75c87aba3f541e8fb440c4ef625878ba3f546613b36ed9c9f97fc281e13878bb197b09c3c4ee6a89c4d31f8f3231e682cbfe8407dfd98562f145ac983e9f683ec676bc1f1ea4ff93381fd11c8e7fc261e8fc988c734f390a8fa70036636f48c631287ecece29fc4ee4cd1f976ca104844f9a0bfc99f2ae1ba0e1cc26c41f392b82bc2757f8e47b1f93026345c7e2f84d742f5d3993510c5982ee3e4c9f13ef35f16720b38ac45c1771f264b6bb15e3b84f623321ff3e9c4f3d87c7319a735d8f1532bb19f37484d9aebd4d23c4454b4118f966e11aef1174299a08fa878c3ea3e347d4f5212b9eb190bfe0bd71f55826b9ea6e99f18c8e61e33398fae81e0fd5fa345cc4fc65398eb3897a206277b21303ecdcc01b36488775391e23984b76d1030dd53348a7f54d7a2fc280faa7b427a9eb8fcd1eb55344268cf5742b9ec12c7d50d4cd671ec77ab2c2fd722f1357e737627f1f0999d8e04644a72a1ca7d799333b1ece1acb7613a680f905eb3c72219912fd2c48e60895c227ad78ca79fcde202b8fb37a6b928e63f546159de8f6c66ed9f1e21398307570f81373cfcb4e17ff9))) (br 104 (k 10 16 0xaafe7f027f22cc2b0add888459b1154dd8eda6ebe637762e271fd3f901c14d358bb01c04620776843903003978ffc5d22cc42277b0ec1ea95af198ddc703e7b0373cc8cdba45898e22a4512320e23222a211010776110a8a6072d784fbdcb0b884c242f663ff5e1f317c71492f74dcfe6ea7ff494b5eec17017c7dd1cca329ff1d7bb1748c822683ff43baa2b1d76cecc8a5930d8febdd85d17775d912594844a77411764641c0396bd09fc968a20ed4e2e92ff8c23e614a4b55110dd2ffbb4ebc15a51b1742092c67f93d51704ba3c0c96f6375d8d911a3d2d50f6ed571e2df2787b766e06221bd51f53e7d47d7dd5312900c4e44033491933e61127ffa70ad2f47ec5127057f71909fcd51153ba3ed7c2a44e3f38fe4c03fffb9905493267cab8f3d26e12ae85d4fa5fb00b44cab93e04da48956211638452a96609fe9f633a21747df488ba7d2e83ff1d99a1300b12700e88949c2e8393b9aa6900e8b2d08945d720fa76644a8ba13bb25139d92c6744348df5d097e9741c9ea8cc888c9389fd941cba9ffff6212e9f49d19d1174b7c848cfd4f549635d2b33086f32b3803b49452659cb4fffcaf0a465e4ba3ec74922b6e30702254426bb54aa2e914aced4c71f3c7da2ae3954ddd99ac61f31bf3a777f63309a063bfe9cfe4f57c83e639b06fb5284bb9a68964f7427ff2ed513ef2cda4ed391173748415660511dd109a488dfc7374cc26b36ea1327ec8c83251145348a787d83af8fb11dd7600c4d0bb7633f6057d247f954e04d7b11372c3091bdcc9ae6e0ae9a4598567b10818ba1b3b4d23ba95887fe5aa3b0f839e41eb8f760e1566476822edca4641f220e530327a82cb0438ca88c1486582b8a72dd81a3201c288b2d0d50159909eaec8a71741901c08258463e923b96014bd103051623b4e0633135263a49bac65ec4d2e8baec883e42072ed54abf88075a8c4bc7c28bf21136ce04077294962fe22f638f98ff61b92d7a57679053ec6eec766c0acc5f25fcc03eb7e1dee998f50796c56a138dc794f2dd8ecc4774e6695784acc42f20a01c6fba36ed4807330225fa3ef1df5daf8ce8803a7e58959b1056596ce01090dd65762fce09cde906c1e59a42894cba1e799dee8f32eb301f37009b483b3b508c8497a7744f1e47f69c1234acc074b690ebba273736a4ccec77a8943cde504dc4efa0eccfba4b385953d04d8db8eec5c46fa2927038fb49085103a5e3bb5e44114a113b0455366114c84bdf39ed4e2e2709e647675dd12b304faae092720e9f96c40701d28669407772d7ff1d96bf411aca8a9e0b8454fd13c941b22cd53798b38286dca78be761df0effc4721b1574f1d24996eafcbc66a797e3e44ec114f73f41ccab8be0fd20ba6845ca074f348ec04da41c22762ff5dc334ada33290b97e76226c74917886fc63b30a76dd412aca122e53e9205111cfa480e113b1777faba109d8df6d082842b02d33bb4e265087741fbfe0a9089d8b827e6dface76209137e6adb) (br 107 (k 9 13 0x856e272308f9b67913a4ded6e23f62df2948cc73da8ce2b70453db42783b9b7a43d78adff9b64f9c7b3e622f5f29ea8462b344f6ed394815729c7da31ddbe7aa7a954f64d9908857ff14220dc8bb9fd55c9578a766710453c8ed87b7f11fa116b91956603a91c8ef263e68fec235d7df119a229efe7139476eae93080a6e842a150cb196c5499c2a04c2a9aec4201889508a8a9348950895f63dc593c0df7385c673ff77ca3d88bf87d25031907c89b87715c89566bed445ada71fe28574e25009cc8038cdf9d999a63f51f3a8f158cfd6642207e03b73e684c9bfe29161b99a4a22fd245777f3fe3d7e68f9c71fb27ed823b7cfb2b81c58d1e6ae518b0311991eb8cdc71110fc6e4581c54f2c7ae69ea8c441cb1a38b22c08cb736c46cd055be20ebe2dadf34b64499466c2b06f88c17279c2da7911746ce2f68e64f537aa2de3831f8522fd4f511ef9c4399716b62ffdfcc3645fa9bbbd22ddc88e2c27397baa044dd98b66e96847c058a963704b1d0a517402c64f4225e211a714fec72e271d5cfe8406d92dce0f895ce1fa22330cb7b0dc0922b9ccbff16ed7b1) (k 10 17 0x16c4ee524c14b5e262bfd15d22640cd2453b3b503f275b03c79918e4d13e6514ff60139933fc5cb7b0acb7c57547dbda7d172c395bc21ec8287822222e4c28e3d3e3371f1983923b7b7c56673e33f54a14c0e39017b1180ae84f27f33cb2927c1f93d1c586a012988d3fd8fbe7551a3ce45d5c234f3a334ffb6ec1f13fd8ec5601e9155d8ade61e1281811f61f0ef1b48781884895cab10d114bdc98e62c2ec9a2d2847ca3952ef6892a7ea88f36b8936604d36c017b3e91526e459e61dfd8b3b98b4639b75428ae9858c774f03c07446649f28eea49dec0c5b4c833ca0134f54d23ba92713c8d991109aead93f395b516f848b2b846d8feec445b51129d9b9fcaa70dcae31ff1da653d43bbbb7c7e3bfbaa2fe579ca7cc7763da8c6d66731183f38fe574b6dd211d9d8e287dbb251d92a33f9a58c0c77ce55396e289118ca91855c8b7b3889ce22eeda7007e5720ee678fc3cccbbe5b754272322159d9ab856a24528ec944cafb9ab26ee022eddd440fa51ddd851768ce77f2a9c252b12e1083327711e3775578934a0f889de3c27c6fb2506a8bf6c63bfe457c7ffb498102326a2254e3f9b0efeeab9318fa32b8b867324264d095176c4236a2728e29ae72466b9cffe70233ee516397f1c845453f74c6630f15845fdd9ae9309083c11c6561173bb13256cd38cc1ba71d844ae9349b33c6265984473a49f75186dce458ae901c22553ff044d85f26914a01230dde6ec5cae08a8a2c22429c8b0851a720d50288844d401e34f8442257fe9ca830b996391d75d6e2c194560a6a01849ffd49fd73f84db16d8545189a2b954eec2edb079866411f3c59742a647ce259187dbe19f0ec3fd400a0b327ce58f84c2ed345d153d4ec038e9e0675146852af620453bb84a544f91a7552b8441dccdbaa2abb2a0d5df2b4aee2e112d950172322942322544ed357685403f026d28ea95d9844111739f946b9ab11ec44e551693776010ac2bd1e711bd88c88229a6e1124cc79d4528014231270a06213b64fce13ed9893912a2505544dc8bd2110ad2909a32ec5c8ca4d6c0baef1a38be504bf38b154f557daf1))))))))))))) tree0)))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000080400000000000000000000000000, 0x7f040000000000000000000000000) :=
 (br 123 (br 129 (br 137 (k 9 14 0x3db50567535a36a91b44c3d636b5af530df7f13a61b828814fad891bed17138a5df2b33379985f5ee9f601933fad4a4c7a76415ed3a6a6d699a6da6add368de0ee70beeeb41337ad4b513c5cc7a618d3c5c41d32b0821f14a78b81f7f41d3db64175da9c668261ed6626441daccbae9bd1bad3b60b83d4d6ba6f42e891ba2eb54f0ac7acc7ec89e14865aeb59fdeee2cb7ed6980e4fba369153ec9a87bb470f65bcd3fe3877f9fa7a7e2b35a0f9e89e31890276cfd0fbccdb507c9f6f5fd132cd0c27e4f3469a6566c30973ab495f7758de55c327cdf58fae66985e5cae3d4c1f0249b6c5409f60d6abef7b378d49e7ce8ef958dd2b350745f3cc559ee87a9ccad62691a5df8980ae329a9d3a8753241f58e69be524e2dbece9a95ee831d23d4c6b4f05d6bbe2bdd9905355a65e95612cdd70c148f9564ff6f47dbd26f80f7bb8c789a64c7273a8ace807312b01cc7350f59b9b) (k 10 17 0xb61d1fc861c2412168fbc7a82cf408f547f22df0b0bef11a09cb8ee6605def906f85bea090b036468b307295e8b3460091d989dff46f00d90b37ac9ae1013136db61289121d2e1a2768c21bb42c3e89f5308685bdd9012b626058b5a6266778dffcba7a813e9b04b3225b45bda1627f6a9c3e42af0956f7640ae5b3f840b44eaf789f55e1f38265b3e80997898fa2769842c0d91ec9ec2265b44bfd07026d9f0b6abff1209450b667757c2ddd05d5ef008d84b0f0986afccff586e1ba19fc120556162505a0981786c873ab5b05a17aef5970e9bf25b3b86fd44ae51bf27290d88def2b2d8b5a65b0bb23c8fbfef1a61eff852256c085d91755bf214811effef167872ea8272e2cb4db16c0e9801b2f36f5e1db8e5b264b61bb4da9acc26b309bb6d8b9f61a05ed8eecfe8cc2e7ddd990047bff0c4b848a8634663bdbfbaec8d6ba84f036c6eebab36a646bff2e1ab5aea041da2ef403aedfd37487af0f90cdaf440b62ccb313227aae270c7d67175890e81aee2e3cdbd6092d8d67b452ab7f16b5b10240fd10f5e1dddf673f954c1175cd0b55309ca44bd882c7a09ff97610531eeab8159cfe71fbcc4a0e59ddc477b2ce2d02259fd0e8e1ffaea344ca76b148d70b272935a09cb8a4d9d0373e747c293a559aeba9565d504e5c0b2e8e69cc7a9c22cecfed90178425ffad3f9d993eebb5f245121d6b4c0b5ca47bfe29f20b51c3b9538a529ff4f2450116958aaf3fdad7f44b302b526093f68a74c159a8732b6bd30321f6bed770f37300b100e62570cfd5ba371990e1ce28643a8d92ef49f6525cafae6bdaad9f3745a161b2d792b13ec4ccdd97d7563086e7dcc4b86bcc1baffc0d5a6f30afaf3ec415eea6153f22aea4eef06df4dc2eba6387face28c7d5975175338bacd30365944c566699a715753fbcbd4ecc8ba874baa918f7f5d74c0d5d45c5b8412b699a68e27e85d7f8696427ef2b3daf71804f71a699588e1bb4436d1769bd264b386c927d9f86cb3fdbe82e0b11cd81033086ed770c7da04be610646eb368e5dae66384cdb0c0a6178e4b86ed522e837e47c34d37cc064b81637681b663c1b5dfb1f6ba8e7e741a698e6da69efd627b1ddc09b5ba69c33a13f784d7a34c0ef35b4ecfd1ac1777036c2680fdf32e24b64b989b8a2971ddbc1d6b0c031a5696fbb8375b9846065c524527490c6face8580b15b5b98ea5f4c2b2db10b70f5e135cbeed58c402f31a7bddcb5375a7f6327745163d3de6f18d59bb920d0dd8e9eb0093ffb2ad9270fa7bddc05fd817bd6b98d3b60598f4c43d3d6c40582b1be6e9cd81634e8f6b67def1f4a779ac06d8d01a8fa6dde5da311efe98c8e0381e1c36ddfb1f5f6b5d63b8f1e6647405349f9a206dcbcf8f53)) (br 125 (br 85 (k 9 16 0x1a4deb227dbf7037a43799ea3c32964d277342c3b3a1dc6f7620ec5875cce73a8c93bb43ae7a718cc799ea3c369719464ed6bef812ef3c5c69fb89f3b891734c3ab0a72ce09018cec22f7a98cf4f923b8a22880e2d5655c4cee913c349dabf20180cc9356154b80e7e4b83b24bb4fc4a32b08e7e1d42601fa24924128d9bf31880fbcf738f9b757ae18f31cdd80b07a88d99ac7882b29310af9649249cd3958c32924e6859d134b4232b3a4782a8d8cecc67799c11ef71db12b847ad1d9d6b19446779e3109c3ce8c789a48fcdf9f0434c2c0fce31d234dd9dfd2552b3091e4a719e9afb06567cfb1832a306577d9ed3762e271d4c1d4f92232b09cee98634d44b26c46c462594f2e07c0f154ba3633ed16ed39d19ff494698bbbb7c199378fb5a3bc29c5d35db032c4527cd8aa616fdacb7c266933504b24f9f4e4cb482bd47a64d9bc1927bb4d172dcd2b79f0569c2e959b8c8b71590e8762d64ab036c9f0093edeff75f01c0b0de310cee14e335872487ac56669bf26e324e6134e91e9c23d1549ada6199a2ced6781b4dfb2ba70c5f4bbabbd331e0cacb780c9b31fb5a1075a517149acb7496cdd4df09909a5c478becd369a21ef1446ecfd170fb2b8b9656a74f116d96fe88f10feef31f71dcb33e7db7f0e0dcfdc14d379bf4936ad191) (br 93 (k 10 18 0x4712d44c4763bcd5247d83f340f898c924eca4e681e4796e512d82275240ce88e478944a32836c3e681d623655a65a8f08d8e2c2e32862b4b3ac0f31e7319dcdd205f3c0cc6cf96308df15b08f2e1b59e72d1d0300f3a8c5a3aec31e2079dcdd238e691e5f07e618b09185edf02f6feb35e908c2f6fb59af48ab47ccb3492ac8e23e682e0ea3f91f64137647c3826357c2cd13d3f13f0bb1a4eb3c47aeae4961c1d464bc2230beb4b0c23b7c5be8d3289cc2a4a52df292265925b44cb57a44669234ca4fd6c47f0423da9794e20f9d09f9d5bf28e23add5847eabd2379a36a59b79c9c02290f55e93a55b94067dede28d872df11d9ac396f8da519e8e669b03154eb5b0aac5aeb117acea325c3ac46b733ef874587e6e903a9c47c3a2c3d6c47cbf999a616918eb461ccb6fa34703f85ad2c3c7359ae2847cb11f68e2b5ac23c7669d45047ad349493bca669494932c6bc25b69b371c8fb5870e86b3a8f1c249d68f34d71473e16b10423f08ca20e69ee8fb4c2d64711f365fcc07f0a70d7d7b45c5bfb411f8659dfdc0ceeda4da1d6fabd68e18d27d6e2c9b4a1cf6a7cb523c1f7a3dca37c3975ccc4fb27f7c59d22c03473751162a3e6d0dfb6f37ce8a8c4a43b7c2daabb988fc743c2679178e6cc70eadf051fc87311f8e11e962df040c036ea8e1a6e68be08dd46bb129870778206d352463e30e98a31c4b671aaee623f1c63a50d878445f0435d8793ab7c10d47b7d386d8c33da6c3c9200632b4f8f05d8d37636345e64626b8b16f8f80c6c257d9dc2593b8776e4a771a71ab93e6c4f9db7c61b4fd26b03f8e87846673a07c521e748be38ed3c65bed20f8a4ebadf5d583641fb5ae68293a878d86dce01a73a27f6f8dbba3f937) (br 91 (k 9 15 0xfa72addf6d9f4775d734b8fba42317687361c710f19a47e9b99239b0ed3323bee6978a9c4d6f054e9cf499261c1ba665896a736f08f6fb25ae28220dab61d6e117d1edd89d30c115d0d0bb0dd809221b6c124cb107f14b834448f0374823f435d8b244af6aa67d6f1edb3793f6ffa67db035994233f9f7308f102b3b23f76834448f0c8560d27e4628e6452218bbe333c1172cb78c4620399ea2e76c4f8db272837eef0c823b4c4de44f4c37a728236dbe2f07dc1f79a6e4522e623b1cb6cf08f8a4433515cd161e25fa5595637c8f3708b951665398e1f7273db469158df250aed629108a5ae9736d0f07fe88f3752083a4da8b3f222e6b239927dd7142e2648aacab3a55ebd30fc861d6ba461c3bfa3768be696b238d8a794f8f38f35a517e7c79c79e51f997570eb8b688f1f03a9c3df4e2458bf3e75888e47db9b884c4bcbce7a1716fc4194ea5d3cce3) (br 95 (k 9 14 0x97388bf6cb612b9fd231445be95c1a232fb4967d9a6d8ab1a28aacb6dff48b9c521314906f8eb7d479870836fe8d01f0988a8202cdfa47691430ec90fe6f9f69430e427b66fe9324c6df37c95e9ba93e661cf79637d598727dc41b6fe61565635f48c5056cd63fcccd30e84c9f5bf98d3e98723b4d27d4b9a58cdbd370725c74459de7389cc29e9632af7bd621d25c767e71006dcb8e8916d05bc893f09116a625c1cd23d0fbdc6db0a6c47bcfb48f73bbd6b165b1cf6ce7df007df6d44326d8904a3971168d8cf5305c5306c5b53f993e223db61d111cdbf688cf4687464a6fefdb874796cdfb4f247be1d2dfccb6441737ebed5135c1769121744a39784c251179844225311c5b9824128e5c734f847248266f89e0fbf6fd1bc48fab76a110eb0e5b5b94f4999f7bd37bbe4580f6dbc6befb85be90f25ddf7b9cee785f7c87a5ab1e20d33f47944c5cc1743f47944c4e8265d1d5c3) (k 10 16 0x47bb1c56e5a1347e114fcec49c41e52771f047847958380e2a993eef862ae18ba9ce823d399211e75862da38dd5df2bb8747b70eb625cafeda80cfd730eadc3772db773952efbbd4bd0869c77cdd483b9d4e968647e48478f4e87422e65a9552047bdb3aacb388c5a672b087a3d38a4a914cb8774e4353ca8fe45be9647879bb4b1eb795fd1d875f9a1f2fb92e23c06767d4b9d91edf12e8e43772cb7c9943473be522c23c1ff474224b8ec3522665c7a478f4ea6828c33b3e08a92ac44070eda8987bcad18f70713e0761d488b7308cfa733d1401c561c234e558a1d23fe61d1ebc91d512f541c7ac667947a2722149159df985115cb54914c4c547d57b95c50e8fb5922caea83823c7159d6333a418e36a8c39d99192e511fcce8567de6d5730fb5b7d7a6326a3aa595bf70703a568d9a091e4ea2c3c0ff97d91f8e7d91755ee4fa2ce8d3be23547e4914fb407791cd381757d87ec7763f29f4e742b8e8c675385713b49df2023dbaa2d9c069c33505bc8e4847ed1e9bfe4a6f5498c3371f24532ddf53bd626e6c3df9a261de6f829337f89922b91e5b0ae47a700cf377c707d7a4796c0d3f7e64771492961c2929c5a8df73d513aa95fe612a94df27dee6faa39a7d3b0e1cdbea8f2e69f4ff3cf01c84cfa9e37ce392718b047f11c4a6c90395cf262797d23caacfb6f4550f00fed94e132e4806304248f4eef325638adf04d2448b0be1a9e7cd2bd16d3ec958445f114d6fcf08f7111cd0882b8ac688fd08f4b8948c26a411de115bb3ee0188f08f1a69151e94ac88c915b9856f399778a1e82b8d07379bc68efe10d3271e64077a4ac8478db991251e9a0acb751e991a1cea3d3247e8456cb767dc23c61e13184efe8d2132cb7fd22a40f1e43cddd4321bee71f7e51623cc915b4f107ed88fe61b0ac6dcc71cdd2c3e39a5921947616bbd3df3ec8f1e6407a7fed6473d93db6344d713341b9f327ca69a2bbf6710683e7c030dffb64b6511f6c8a7da7d13cf97c97464b9104eee0fbdb61333f47c708c39167bed10e273eb0e8f28a5c0c226efbb94d1604be67501a73a9bb045b5d84f6cf79f2abdc9c8fd3dc129f47895167d7727511180e5c7ac4ac4e14c9de89ddf4c317))))) (br 85 (br 128 (k 9 16 0x7045bfb0fdc7bb3eac7d7b95b3dd90c4f34c9eecacd39623da16fefbe789352ac566944e58714f878b65c5f3d7c010081310e3d3e69211b4f20896846f33d47831798e9d5b46525e99b482293dce8131b8243b57a6560e93c6e1d4e23b2f33d478971d3aa65ac65267be4bd30b06d486a0d5d90f2befb885ac5f3f193e3599cfd3cc21d456673f970d62f3efe25f5b3d1af92e458d52e69db3e6b693a11f0e25d6b6cfb3c609feed2da73cbcf8f790e374b9d76074eaec2d1dc656cfabf51ad3cb61d53c7e0e9c45d356e1334e4c29fb24cfb52a269a194f7c3c1efed1bf8965a06669e6b1e6d75a2e109e4b4e5fbb134cb5acd7fc5a7f90e7f410e6c490eb5ad3f4914799cc8b12432291486544c793ed8b4fe9e9bee3583d679f16e3c997050d3c5fe90c67ce2d94592da9e5ad31734cb62cb83ba7db292ac9efb461a96a6484f68b829f26a6d173ab9cd91) (k 10 17 0xe86f716f596d08b8f70be84cdd28c1aa19fcb334f7232b394ff2e27026d955e62e1e846f3c5f26515ee174a3108f04c3387e6eb0d44799ef733c5d7c0f5b8bff79a7b9ac5d2d9c62462653350749988cda2c624998cfc4998a7a5cd926cd281e1b86e1e03267049624638ffe871f1076580f2fff7b9b45d8cd4973ec3cd23a8eb59f37bcb639a4c9a65b68c53c2e21c925f464789c3a45a72645cfa9ac42afa6691c583b21da76ffce297930bf9bf6b49718c8cd50c3c27e4d6fefb9ca9716fd1c1fe29c62195a30f4e25ed96fe9b4fb971172e2a26afdb0f17cf7625cec4b32dab46d539e6b22f899ed611e37c7fd531bd4357a86af53d71eaba3c97cb84c66c157647882972ea2ccd426daa48be722ca748970ace66ea53879826410098a505a61e3b67b69eaf797ca36bb23c526c0b29431e6d7e72797fe74760992b1e6530cebb23c2d21b9c9ced9d9e43d6946b3be08759ed70c1bd6766f9bf6704e507be8dc30873c973a3bd1351d81a958569986ece91e01fad1fadbf20eadb2e3b8ae4784bb647fb839db279711fa6553605dee0446032627fb0d72ba5ee4ffc21c92d8d74cb626b886a93876422e6d4ea227ef96c3b935b173cb6a7fa7d817d710a7b72e2aa7379e1b7d389b4aa709ff867a4ab101c84ea85133d2c4464f95454ff63cc17da270f06619f71445c9fe89c2ec41722a797935a1f6bab68cab7d92f6ff86894d18fb62b47dff1f6568eaf48a5c45db6632a9c5b23fdc3b9590f48ee84ab21327fb0d442a4529c3d4415f3842569c7642752af491e43738c9529e5c52634e0eb99cfb2b3537e4e9f6b669fa36971a509be88de75ed884d29a6ace9f52ef723938616fdfeb30a6559d6231c98414bc98a3f6b4aab65b629e27cfaf313ef33b87c9ad96c0926b7ea31fb4a2fac89ce08ff63d2217d8b806da9c25da7adbc20d45c9c4e27db3e0d5ea8c96d8f5c6cc2164e78466467ac6485366476856d71422469f0b48a7d04f566b188a7bef499e399585204de4576a7fba9e463f5173d59ac623a4cf00cacfbda9fbff4b388a959bac2d919d4f9e12f1139d0d7699e300739ae9c7e84fff39b474075ba43a8733ebccae39bba796b68b82a74b62bb5391363ec5c9c77253ce999e9c7b8393ed9f1e6132905fe82f26293ce986a294cb3d3c5dccf70b939264e1e0bfd031a66fb24c9691b17da441108f05845c1f5dc5c8a7987dc15cf3b06d3c8a306c4887d41734fe8d91f36c0334c2e75334c0696844f922d05e90871918856c5c8a9c3c1710e3232df937c5440b29258b5182b4bd305f98a03a7c542a742a4cbd569d414bbf2463ea129c6561d29da5b3feb94e7a702c676c0b7334cb64c2d9f1fd53f236ff1ff1e3caa7e79719a1df5763753e62b4637516a3e711fb88c79f9a13ae78e74b884e9d466561aed0879cd7294e21f7cfc60967f144ff71e508994dd456ef9e5f2d9)) (br 137 (br 121 (k 9 13 0xadb474193b41fdc4564cb3d25925645da9fe9b41fa29141c5b2b4f2e1d2909af5fd382b4e27d9d8f6c8f13c1d44f336c424ce9f218a7ef7a192ee9e01a7b232484dcc97baa823d874e579e6f26f88f69990fb65bc5193aa00767e804bb26ef1568b8aaf70713fae9c17861ec32c99e43daf538cf1dfea7c86e171b5ec302bd1374367a9de21b6b0e1ee0e4fb4626e752c84f0ddc5cd10d07a9f1377db44e9b66c9977c9915c56d18fdd15b65827e573bc54f12cef16d52e01cc75769bb2691598e5893f493788e4ddcde7d939602ff64d643bfdde571400aab1f8ec98c26e3021ec6beaec98fb177cc845fbbcfb27b56823cdc31f923e6420ff5b2d9b0dda7598b470efe9fc7e7f0d83f8784c6dd217fa2311e487d79b14b88c3d284baeccad0cf1b492e8f6c9886f56a1b2a603e5c6e13fe327f9fcda9192e6daaa0bdafdf203fd943d9930e12c33a85cefb6e9127930e3a9b748959e2e06deb) (br 77 (k 10 18 0x3dfb6f0dd9017b2fb1a6b8a919c5bde9b733eda4717a1bb38c1bb33eba591508ff279c69f0ed55c6a5f7a906d1a28cf489ef28211f1790da7efb61b699a64b8b8d40e91ef5c47bf6b2bb190d41ef17db32c8b875ee6a3468a7e8cf5f63b8f53f7b89b0b5e88cd3648f9d0b5ef17d91ee66987411ee7ee6a1d175e846748f3be6d99ae3bc64777317b61a9c4f7eeaef9565c27d1d95b38bed6de9b0734c7a1ddeb334c6a4567fe3206e199a3451eb5c5ed9543d17698d0010feca35b08ec88f1cfb4f2d7a6c1d7534d1eac9f66f7d9b0a87b993e0d07ef27d19cd0f53ff61187efe1d487bd99f01ee2f45267671ae90c15cdb303cf4e8d318cdb37bc405f4de8354677ec1a17168d71918cc1a37ee9e4b8d83fcef08d9d94d05cd3378eeb1a714e2df0d98d358756549645c3c866b9e86b33619bdde8c6cce91ffc793ad31e8f5cfdc820d1b3dcea278375746338bbc5267a6dc266313fa62e0564ac7e263bdf718c489bee46b4462df12df7351a5e9a7fe98770df7fb228bd1740568b8d1bf5b4c5a6a23693d5229699dc01b4d3408d5cb5dd7452d39f170f10d1b4c466a288a25bf75018a51b5c5e5e4c16b4d990f7bd27c0743dfee0d81f53ac12791f1293d4cfba99aef633569b66f43335d4ef0d64fdf18d3b263de34f3cc9335a35f7ebfe2ead30974d99e56d8dbf5bd05b8cef26399ded86a15dec9f0d8650e334d29eff78a1054380b347ab6b3a6a4960ad4d90f7938a84d69a8dd4cd77b1b7ab237a69fecad67a43b8577329aae36866b0baee1e7574152f6d8f409250fd8fddc0f9f34998243faf1c98067ba651ad329870d866b9e9bde07c9e0615c1cd20977a61bb4c12b42b8a69ecc0fa651fd04a6a6c8bfd1e534795d71847f6935b771fd69f6a67cc6299f971d8e6564798c2b2eb17e85db2f27d773ecc76548b7c7dcc60ae934a65b22ea15d3fc47f6b4c674d47db27126543137ed19f628bed95206bed908fe36c97649e4ba77767d31f95d40f6699be4c977d2f45cf2e2f71e457fad1a7fb19d1fd2623fb5a7bb49d1a15d6430f55cf6b7eb30b7f93e4faed9193f4771774fd8eed20b82be6e94133d9b8fcbd27de468a6fda305dc7fccd2e9d2a3b81f778c87ba4076ae12eebb6cda7) (br 117 (k 9 15 0x17fb0f83cc5deec5341a99b10b9df1ba27a7fc27fb0cca1f96bf669b9aadb7718cd4624fee3fa1d39644c754c9a4d2c4a5330c4e7da937264d392292e731e64b50df44374cc26fa37c71137cfb8f31563929e219e62bbcc5234a15d2c2b8558cca76606e3b489e4a6e27c5177a18dcf1e6331ffaa1dcdc4f2c3a9ccef0de88421ff54f7557a27b5e234ed47a63ff54a84ed363c8c9e9a15da84b15a7e8b1d0db2a9dc174311cb76554fad4ac2b37f79e5a8213c792e9acdeae87a4e8a63ccb36980ca797fc1cc05ee3c1e232b52653b369ff2a31e3c4cb331cb4e09ff8232b88dce644f8a9acdef95a0cdeae839fbe3c8ff89dee5d1f008c43c2a69c7ca8940ea82d2a9977f8d24d4264f0fdc1aae86bc3a3b61b1293b33573d9356a1bd3fc3da7558d51fd86361c95984acc61f4cdc0eb925263d39b89ce6579e5589a77214e66d386698858e58769a430cd7c9d) (br 81 (k 9 17 0x310c53f24d3567b88ca62e1ded9750987b8d4f4d38d59b3dc2e6a0f4e99b0e3ef947e348df7d3358ea5919bd4b6b34d323df4f5e9359d467ef88c1a989bd20dbb9e8b827b22e56966482e61ca9a7b4df527acfa623d1707a9fa43d59f49a71cde48d3ee593d126ef8e2e5317501a75d8f599bd7561c3a3ea3f382edee92c8ede8be9c4c7dd63dddc77265e9b126ee7a2e5302e2b1d5dd2c3a9d359be1eb3003a7bd672dac776b3a9a6991d430fa7af4f7c48ee085e697b2a4e3ee0f468f7ea79ee2bab661ef64ac530344cad2f34bbb9a8b8e2b516ae22665e8e2f2f75d65e996ce62adcc5ae9890f34cfbab1a3d1e84b30a679d373fbae29e43d4b66d63e19da87acd34489a6c12ecaeba67106a5a65eb316c043cf5ee7df3ae28513a013dffe7a1e7b8d1df132facea649980f932ac0f93774feb165353e6d186c44d895cfa36f484c5d4f93f9579310407eeb174a34e4aac697a6c3ebb94c5c5abd0c587693ba63a8c461d174e59f645c92adf5df3ec52986aef7efe903e2e9ebcd00c707c939d13e9f04c760942f412d5c8c06ee3cc29b99567758d65b42f42b2af5a335938ba88946a1aaa61aa6aacd74e0b85d3bb7c0256d68d04c3510a7d53268d6946b099aeac510dcea9c3e5c4e556b558f3558f47ae69fee4ec38e08f8d7e4f448e7ee6bab1a92e9e29adee29812f32893ff73b9a9ad2951e974494e2ff41cdddeb9c9c4f7b956c7de429f61c4f935e627d28a64f2e3bbdc9dcd19bcf) (k 10 16 0xd617358d366f7e82e7a3ac41ee985dafe8c6f4d62ec4d619bd6bfa1d623fab8a4c46245faccf2797a2fae0b8188cf4de54c29b4f44d71bd5a916d53689a69a2e0df5d38a4031722a7119385cd941705c0cdd04c152b4b318f6632add537c61dc1c92592e56375649b9d7c9a64f558dd50998eafc91c50d3765d6d43a9271504932eb8c8a4bcb42f469b5926a2571e65d347f9aa13e2bb9f67f26ef136dcb8b96a7a29fb49863931dedbed74cd0de282bd135cb62f7c3715e8ff259357fb9f730ac6e742d4ae2cba70f25d923987e58dc060f8f30a6e697d30ee3f571415b4cae2792cbf71ad564af43795b985607ee0e038ae01e28acd66e37c2b9df245316fcfc8456b42b4a145751580e978a6ae1f37d31713f2613eec84dd1410e8b34dd2d16a3c3b9ba28ae248f48a82cd24d6ddf25cd2e9fe864f97b9ce0e77d3959f632737c8eee70725cee4f9d4e6e6f3cde0d1f5e6572d175147ee7d51f73d481ae62117510e4caf37716b3e5c1d4e27fa970095bef34bbbcdf1dd2f130b7dccf3774bc53ea5f3c5cac0999065266871dcac77c737c0df738bb87753644ef73ba64310aa74f792b5bdf38847652ee2ee59c127db3a3f215a990f35a4b8b8b53949bfdcae2e9017c989825e7be05deef322b9914352fc5dc34f9ef817c9458987987be8265e644bf915717195d9025eef31e64563730f02b8a265f3c2278cac21c732774c2931adfa44d8864c4d198f9d14639be3538ba4425be432eba9d0e1c74785a42262e909e7e45438c5a59523be4ac8985715fc44d167e438f4c7624ddf479443be8f28bcc062373a2cb89fee7cb35))))) (br 128 (br 101 (k 9 17 0x45c3e3f2d859c5b6286ae3f01e1300db42fdc7a839567614d7c52ab8f0de82781b623e22fcf8b89e42760af1cf9569f22dbf222d5b1bd264b7ea55806ab5f1176a261a30f28ef4b6f27a7f3fbd7947213a93e427af22fff8a035b7c45c492b23fbcfbc8750e30a68b1a8a4fe745f7a86921f877b6e207e7a76d5f68eabf295613db51c27a3db119a316afd44fd75175f25aa31d90e7e2eab284d5d56f82213e68626809aaeb144f47ee3e7c14c9570de89359f37afb9e8d7f70b829f5f70bb9cfe3fa2135b398589e3d9df1c355f86431aa9157c12d94a312ffa2c6a0ddca754e31dd54fed642166d3bb94b572898611e3916c71223e35275f20091c844bd4350dc6aa7184721122a8586e35538c9fb5afff2d435c65f7aa38a3595c5d5ae0ea35c6c7daa479bc9ea5fb6e3545d45731c935f7ab9a198f6bb8b878feb68e5203c4c311cb732f5294312f822111607c1990aae0fb7dad8203ea22677eaa4d601f502dae641c0242e08857c45b895b589868c3f0e50799432646f8cbef53822d292422b12292b7c57ea8c99431fd1ca71bd7cc51562acaf1a2fa96c6e5baa6d55eb0717c6b298ef68986f47f473b21a335c0337c62d69af89f5a8bf51797016754522d59c155908990b1efc61a3c71e9e484ea33383f4ba390c525c25c3f99c72925db415ed14d17c61a31201ff9457b8598e4f3d46f56a719b) (k 10 17 0x3f8362518e745425f963b9149fd3ee09f217019c5d7e652cfad1117dc2e4d05c1c6edb38561a0b86c4c7b85cac69f7efe88119d73cb864bd3349e48da61b4e6f85351e3bf2a1879a8fd2563169ccf7c48f7ef82e5661233be2bd2246169f7231ae1f77171bb5d8d2751589372bb9272e7c452bb4c173cc177334c1ddc6b937f4b12d2293509e9cbe22262be5057cef7d3226395130ffccb3a29229385a484cd9a43a6c71d2363427edfc2d23799ea3c375be767b94aae91943be23ebcdcaee52793a57b7186252f79f5b089e3e501fe659d16fdc1afa31cb3ed50f5a16fbbc226b97181aed19dda0d48b0d8e56433dc6ac71bb43a0ea9d23de5074d76e3362d85ae6979f639585a979fc62e232f8e1d6c50e863ce8ab7e62d01d173e2e77c031b88dce171ba65167dfbe3b884fead8b8cac791be31ef8fbe11fd2d40a3d6bf56e38b2c1a4fdca1a8c9f0994e1ca7f568e9ae028a6f1ed664c82e0bb9d98669e8b37c6264492e71fb313e67166f8e6f86e7ced831d33263379722cec4c45a917df3b6292d1348913e2e538e5c27c5c689f177be367df10f0b4985a468fb37c0e678c5b0706b301e9be5b0719e1a3dbafd446219629267be4bd33bfa2ec45f2c71681f9d3303c0f608a297038e8c5479b28c599a71cf24607e3a3cb067610cd125821f0780cff58db3e27d820274613a9ff24b791c3aca4b8147ce6d55fb8ab9f35829bcbf89972eda2304ff3ba5dfa84beb8751ed0b7d6a1f83d1cf773f7da72c0c51da72dad7525f11af48b659d074ea1758bac175475a34890fbdf4e5fcf820e3a52eb4ee187e508eac2749d3a81187a439d11f161c362768cc09f2d2742c7e473a09dbe48c3e5e383a5a8e7d7f0ec58ebe4d708ea1c4a3e70d80fdf1700902b5168e30e00f389d3c1301e3624fe07c5874ebe410e310750878d8977f9c2f8e00d19e45a8c3c2d45f922f9ce8d34277c409d35d783320df38ee14d1674ea289ae69521e6bcbbe9ae398137b4e760992e665d7bfacdc0ded34cbcce1d10b4878467fa4f69b18659d4e870e9a768ca1a65f1d335c611d86d8e26d188bb611a1132cf984845e3c053fce1719a39934c8efa47b450e25f4d323cf91cbc610a2e592cdbea09c7a43a0f5b3952f9c22f9f6e946389d45d48b69a1f196389d453388ea470f6fb9327b969df68bbb3d58c55b4c303fd519b45cb63bffe296c5e2486dfc8c5d71b10b69eab2dc587916ec9f77deab79f58d0b)) (br 134 (br 121 (k 9 14 0x36b58ec2f089b2e0fb19b3940b14ebc21a939fd49b0c764c7afe87fc7b4db333c67a77a1d6b3d13b5fd1cfaf0ff18205999cc9d34c3fc4f3d9a515824b4d33dafffdb32e240db5ffaa277a6b1677333d3da87fd6e684cd70c360aeae7a77b2e4313f679a768588c461f9ab98d6052d0c6bfc9f875430a6172e2c0ac8f8c510b9631e7bd0c7aa61fa5d1a73a1e0b82cc6487208fd5118048dcd16234e45b9c374e3e6799f8264b7b18f77b402c7a5e3fe7466d9c4f8cfe1d7307d48ec1e55291f26bfa7cf33cc646562ef48f18f2cc7067139e02e598fb405cb0eac3b4e9670bbd394032e3329ddb7e88a9cde7a380b3363ed06763cb0ac438e31c0c2bda8f9e13f60a78161fad1db11d8c31e9a9cc297ff6442860d43dcc0f03d180b0f969ca4b386a4f8ff9d0273c6b4f464fd671d0de7a3db9f) (br 133 (k 9 15 0x31a72130da717da186df7288f9630a925927b7f68585a8ee3963305ccf1ed1ea582c2f9e25e308cadca960bcfe086cba92e2e3308d8d385f5705dcf682e4105dcc8f16f9982e466f6823c2a77099cb0bc7f99ce7a8a4605d768ade91e7a718ecc8f27e2cf7ce7a1f1b3c7d595a633f5a094389a04571e0992d438552f4c2a479fc11ae59fca9191fe7e462ae6119d8b0fc048115fe238be708dce2b84cd3e385cc874d654cf70be80bbd4e1eed1d521e23c2d475487967e88f03a9c3aa67e1d0202e9ca43c47bd1fd5c3a0b3e84bff45f3858754eb1ff9c5d5380f3aa9cf0baeb175cf17d719a1617175cf03047b4dfea847847ff00879d3f89c2e1ef6dcdc1711817844cbd17569999d9fed00b2eb84668e7e2d709842ccf1e585d4117448bb8460a2df4ab03f8355d6f3f00984e96aa9883099c40f3a178fac1d2b0ead758c73a85d757288c0fd635c3d75971ad185fe87ab28cde786cfbac4febc22d5754b8a517acea5a93e6cb5611b2d7eeb8a5a825e8bd9e188b0c2e4399151f846ca1cc3a732149d34ca6c95e30254ce5659c5a87895d73c0ee6725e87699a6476f98cb314ae7e5903efe76a3d322de7c6707ece3338673b8f0cb35) (br 105 (k 9 13 0x2babcf2184dc7877ec677621327b63bd531e1f3b670751ca1c452b0ce8f2c19c8c2babcf00315e793fb5750079e01cb6d47b38e561cfb5aacf7cdad3c25bfa07cac7dcf9df3c8f77a2149d59382fa1d594669a1986a3c3b32845b9f0fb662a38cf2c3be0b4db50176d2f646db2711d0ecbd312edb64da761e10d32f67e84cc33a47bb0da9676dac967481e5905edbb9674c9277d16d455ff9fb38b6b58a170eedf287643fc76436c8f09a26815d4fe4d0ceb3a3833a10f0569c0bda1165ed5ecb577fb9e2469cb05665b423dbcb5a07909de792e07e787ea8463b132e3982b135fe58903d1cbad114ae270f1742ba5e2f1e458ff1b5117ca3a8a71e34f08e7376991e363e1865f284703970091e37fc52e734ca48d384c96cb123993a34d259487e2c528b738f982e59ff689a2ae9d1c3ce8da2bd1e05b4e6415b6e8f0d893a27f144efe543b8fe21b148923ab12e37fe7ece3) (br 117 (k 9 15 0x1799f5c4f9cf271e31f4c172c120b956ccbe9234d35ae63cc7cb4f8db4762311b32bddcfe92da69909d8de31faa05d489a05b3288f69dea8524637dfd3fd887ee1ba9109d91bb99223dbae6d23263aebbd507dfc097646cca31d0919d447b4462684bb774f6c2a05b4e582ac7e7b69a72c3bc7918fd503e3bff549667a34ff62e8e0e7a32585dddbe201661f3f820678cefbecf926649625d47b271e63cae38f9cb6d31e66aad25b683995e7863732b138cd24b9b483f8f69560976178ec38166921c64b36e79c5fd38994e6d3ca6d4b0bc7f98ed8c1b332b1219e331d0e2b1d8571e7c92213b31e2a0919e3ff8547f1e3cc8a67cd14992e63667670ab1e20add8ffe7385538fe33182dd9b8c73ec6773bb19a47b5992f4c0adcc16c39188442ab5d4eb9f0ce909be63764b946ae6e9c738610cb13284ac2764a1875407545c9430fdc68fc64342a47db5c066e11a186ee66aac098684abc759c3fe3cc86e9ca719b2199b8e66d9c187db8e0e94ed371fcb3a6ad139d99c6cc198569d24e3991b6ce69766d279124992a9f19b859f68afbe39b4b0e55f9877048a69f1cce38bbd) (k 10 17 0x960acc92fce7d96b40febaa037dce753f83cfa7df9f058f2c4d0bae61e4f83ffccad3ea2c4bf3ffd76a2d0c7ad7345a686ee713e11b1f09fe3b9c8ec3ca35f9cc28f2e2937fc8b25a64375d4e872d45acfc86a3c36d65bed642367531e47a6c7e22f5c8f9c36b05495c70a5389afeb452ff8e0fc5a3879d1af820eadbce024b8d9dc704d37b5acdc63ed13f1939e99158f39c7403977d2a9e66c83a847b596d78cec3a7138e39676547b9f5f04360eeb10cb6d0f0e9d86f683a1f2d871096bac3587f38acb9acdfcf1c4f9d3b0eb1cef686cb71bb1fb9f59b9f436b39ded1db4cce5956369d0ead71cabb3878d9567a4bdafdd70f345942e11886287856e5fa21457d171752da10b394761617926643f8788ff6d4c130ce9a5211c3c01a5aea76d7f46c2f822da30e75676424ca7cae5c4722c4f02ba908531750b8ad38862e5c2147ca1e0adaeac155abb6bb625a71cc9edad5752285e5fe8431445f1466e18751486c2c7625c078267617f3e0829c13e08a42e6aed74fa3c4e03971ae03c133be512f57f4fb5589e7cd9b9564eb7c775a89c9a8f9209425aeb156da7523e51aece5be76423389d6f908756bac3e5c0f35a5eafe9b4468b2e6e1e69f4132e3975cf42387cb4e1709f47be8d9f52e1de508fa3df45ad7970bf9f044b87e61cfa8b1263c5649048eb88d7975d7827d170fa2ae8e7111c4a11ea5d753f897d7c7856e57b2488e7668f4baebc14f321ce9c072e0a9d5a8f4ab4bb94e9576aa469bd1716ee75d4c7a123a70f1af6aafe8a4971d4e6cdf19098dc7510884ea16171483a37d6b8f38a5b6a34e36cb36e3c23e3705e8ff6b6c96da8c5aeb0b25b69b4436cdd4896d66b61f82704ea086d8ce60a38605de29de88ed8be8f0ea291754f8c7a3fa14e2fdf11c473ab9c2b4e1ae560373058b8b40377c42210f1217320b88e9c058b819b804a7e09d4358a61e245cab1083c4a3872e08f8d5708dcd6afe8b11a10f1c56f5cf48c4217322dd570a5fd1c52843cdc2af82752acabaae210f470f949910ffaccb8216337523d4e1e91a7da2902d3cb8798d2f561523382470f89bc7cf))))) (br 143 (k 10 16 0x6d3ee97a0a63ebdd31ec92b5d3acb239c043f88b831fbe56371df6fd86e3bf8e563bedb60f53aa932eff609a9f684732ef6f887bb5691e2d4586dd367efa8b7c625b169e908f25b118e5bbfa636ff633a9cda7dadbb8b9df69431596e265bdbee0fb2ffb1e987d87aded0fb0f5bda9d49ce6d4e7401e250f10ee3a8ac4db00ff4b69c29bed6d4ed17b277c479c532639be2ea17519cac1333dfd211c26647315a67be7d23f9413b26651bd45ba3bd71a6f88f9609e4c0f03f9fb3f471937fb71186fded5a6a7b8b70deaf5c122c7b6f8c9f5b4613db1716f8cfb4f8be4f89b68f941edb1710eda31c17ac64f964f58f6d1a09cb896077cf826337431ddae7a639f3ef68e6ba84764f65c3d136d387a5d53f261e8089b7ee27c859b0c26909dc4b19a8bfd3950c355231919a88e1f382df19b8c155afa911c37a1ba1bd47cc6a8625ea092fb755945bb53bf0429fa2eb26b70e9462f19fc2b5f04c3469c9f3bb68299ab822ea2a5b9724393cb6552e3393e7736586243bc3cd04ff72e2126db5f1754b9248d76e3170f0ab7bf446aa16a7b5319fd19d8b1389c071d2710a961de9a2138aed44e9abe8c26d527d39dc5fec7a2dfdafe4363bd61c122589350ad2d7d189a7717b647e79164b88f3b83ed847fd84780f93c67d84786aa2876d1f38f67708e2d6ceb4c23c1bee73b87cb4e396d96fe886c7b647fb811f3286ee02019f6b7249ae975be0878b80ffe020d9f00f4fcd0dfb3fa7c4e75086a35c5cdbee36d84f9635fe6cdda678a56f68b726532d393eb62ff6c80f31cd3ec8f1b75c62b5978c63a18d4625b11a88f0096b2d3c1d2df6eb8baade5e310d8e351e916f9dd18b646ee233b325b06a3da0c7fe69f34c8d71829c323cd311c31b2d38b65b3abb96e4606f3dbda7043123e192662365fb88d9a3b91e2fc4177b82ef70a326b51dd224dc50be89ededfc79fdc4311dff6e2105fed9d716ab3fcfafb2d5278c625bb1f8c6bff48478479c50a796a5bc9e33881cf65bc5ff4e49acfbcb1086ad3fdee24df6345c08ff1649988edb837ed1ad0b) (br 146 (k 9 16 0x4b175d60ebe7b463b6b58b91c34a1f3da96d7b6634b62313fb1e988d8d99d23c693a0d253fa4d1874b793c7b41bac7bc3165078d96160ee2ef7b39fe58c4948719a9ac05fe78e0aa6be65bfa345beb18bee319a5b5af92e0bb1b1c7372dd320788f1d3463b68bbb92d0c34a2dd9d8c465b69c73e8576ecec6cc3bdb16d37684cbbdbb3b18b91e0edb8279652bb384f14aa9371cac5cf989e2427896d1a038ea04cb8ba5d76fd5e9ac631a66521ea933373fbdc7535a386946d7bc31a6d8251bb6bd7fb60e257d87ac6bb62e35cb9a45a63d62ff59fa84b8e5b7f0070c93c68beb1ebfc53ef2c2d1d5086c3528cd57f718588c73a30cf2cfe17b39ce34cbfd21c66b6403d9108dc99f6b62fb343c42b66c352af1bd7e88f219ac2c4286551d77c5b5d970b0f16e594a166cb65b7d9d23f9ff8b6ee1671cb96cb72e1bfdaa0ae6eee0e18e254541772df19b841218a5be35f10adcabb7eaa42125c47bbc505d734a1087a88d74b2e2123ceb0de81a85db10adc6d072f9161db3618f0deadc5f17e267985d565c7b6478f7efb8d60e7d8fb971bfe1b2665c1ca71dea6696e24595b81e867e3baa509a15fe521e3ff1362ca597c7863ed97d9679dee6a8c2eb656c1636db38a19305565f6e61dd0c986ada9f523ccc72f9a625744d7a81f736bf7c52a2ef6c3c86350872625751a626dfd3882ea9a55e846a3f66b89a9f12158d7d6dcb8be2ea05a388faf6cf48f17cf) (br 116 (k 10 16 0x12c3dab6d2ea4b59feeb06cac3df0a2e9cb097b53eb9bd1fdf6d4b6fa0664c3f25a662a30367fdf59ae033187f4c03df75deeb3701f3f06f09c4cd1e3882f74510e7d1eb034d819664a7586ecf1ed4a01faff89fed31b36b9f2108c2fac230dd78e1589f2b1706ebb3db3580fd68ad2f608e65982d26514cad98b82d662ed3af1fdf51fcfe1e94d21a18748db61b3fe14b8e068374a7bdce087586f59f89fb0ff3870ebda134fd8344fff6f1e58b6347d7b07b1c2ca362ff16cb78e34c7cd17d6157ac4f999f1c3a4e7cf71f0a8b474ea3d9af3e2bb499d7fd28e3ce273a27199c783141dfee38f3f87cacca10dc34370d1be36e90beb1c18a2b33f718582e4636cf816d29e10e17d01e97f8da24943af68e7f2c5f2516c5cac694f7f97670d82ba6373269939588a2a46692b970670a46f856643c5a690b9fdbf469fd15856079766789fcea1c66a11fd84e9e46c73e27ece5591e3db05ff7239f09fff3a9f424fc23e38ff617e7e70447559d48f1ed84314fb5b4fa36319f947a4623b6631ed1cf8059527e38bad9d8c5d4844e5d6c7e2af7fe5c4266ad88625085d496842ce53a0d44e9f3ff085745f2ecf884d092bd99a14fdada3f12b353e25ea9e27d28f65d438d38b6ab0c3edecbba69c3eca69e10ff7dbd9754bd3fa7d6c522ea7d3fd854f884313c5753e845c3aaa2e8845675ae18b7545c7b2e83a1fa5c967d38854a30f0971d7bfe25f9c469e7c45fe7a47f67f2e9fc8dec461e09c6840b02c322e8790c9ecf6cd8c755ac357aa925db5ea04a7e5f1ff18d0d48a46d86265cd321cbd5adbd1675b14c5b3ee6118793f8f685359c42f65be232b31a119c29ace7b1ecd3129fc68f2e9ccd6336cfad8bfdcf) (k 10 16 0x9fe8b81bdad355fdcf03ccf175dbfd285d759986b170f2ebb4abf511c9e4fd282b83fed5975cf930c4e81fb46b3bea02e4e6ff48dfce50d9fc3d39d03d75cfb705d6719acf2c3def8478f2e3dace695ae3b1117ce23961fac1705d336734e583e0f127ae0f8b8c52e8ed4b6ab49bb847273fac31e9a718edc62ccd75b87f5bd16fac5cdc612316c8dcc937717c71989cee33863717b386e0bc26234fc9eb09a4ef41b661b8bc9e3da94d31e8f5f62e0f96e0bfda38d2d3b634d23d17cddb8e5b9eeff6c3d992db0e2dbd13f2fde2b306fb5322f6725827663e8c624cb6a5ffb72644d25ff66079fe5e9a1c6478d237cee233a0a91a713f19a3937731c9cecc99a61186de91a1b336694ce35196e2dffd51affce89f66db9ae94368e4f1ed01e8c0f43cd0ba864461e34f7239f8b7620f34c49bcccd5b24fcc3beb53cc84bdf2d74c6e39601f8f328a21878b88cf60fe8f1f4b11187e680f2cac7fe07965021c75863ef5709d38e8c6eb0b00f9f3eda53c16a52127cf8b684bffe7f2c3dc6ed055385fecfe1708ad2376fbdb1865bdc11f3e2e96ce27c1e078fcfc0f81e9e5e1188e9b007bba5c9cf8743bb4b7db65ffb70c534279645b10f264b7e5ff438cd446b3b18473f11acb1317c6a64c3799f6b4d305885930f1c232b3f91cfc4a7f4246f610fdcf4b29d49f90a3c708edf129195926fe8718f45f8a3d2dc64363a319f944cbd0f509fd576cfe7f7a7fb7f75122dffd70ab9c0c7f127b630129f6df66b21ff8e8c4d3d09d1fd8baab31d1db19c630316e647b13f1e1a34139707ab3b1f3724466a65613854f1d5feb63d82f8ff68e7f3d0b2ffc6183fcfeb28f71e3a123caa31cb9df943e7b4c657541c31ffbed1a2926b7ee1631d87087de280b27d650c9ecfbc7470cd873b54980bd75b19a16e7abfcaa4563858731dedda96a8b561a31dc21779322c0b04825450dbaa2e12e2fa610c3aaf42dfba85a864c5b6a3fa1257d88d3ca62796fd94fb3572db549aa6ee10bd11858f416537b0bad571825b6efb3191da85d71bf93e4e7cfe217fd710af80b8942f4136c10c39721daa35d17d6e2d387e7f1)))))))))) (br 125 (br 129 (br 93 (k 10 16 0x2d44d39622688e9ce5dcc61cf90071ec7f7843b80fda3af01cc923cc8083779ee00f0b7534cc16fd236aee4f3823c0b320611e410f9d4590a2fa3f06806dd670e48db841b3fb7cb73659796f0d82b7b688f028eee0170c922f8691e7e31c157cc707f3401fb00a79ce3e17086c156ade8e0606ea297c26391c286edd64fc36a6ff0e23c651a48f290a00e670d878401a707c6e7b8dda8ebed89feb2dc477db7bb96afb06fdb21efd6e6239ce86475e5b7718f2499a0a47524e711c322fef9feb9709ab5471ca8ebc23fd86c8f6ddc8f11fb48f6873f2d5f63077a3873ebdb068abe87ed5bf5ed9f06fac7211d646f8502a09a926f336c83f6e0d69d7248e4c6394e84c6509242fd855bd19cc642a0aa9260a78c184f340c0eca01a93ca8e0535c6e482a5db2b7d20a850a8dd7b405d2d62f4cc920503eb2828995ba3730faf08b292e37ac4eb50a8e0602b5dce4f92d2794b8286ebdb6cb62dcc3e47c4e79fd8b5e738fd3dbc90e6190d8e0b556fa45b8ca7d9ce39f6b67dad8df4736479ac66a3f2f89e8e1b5bb5a09a922cab734eb9241b9ae3725a466850dd7b67cd2553630e5ac31beb1132c8cba5ca9940cba406530f0c6ebda0d88b195871836c15dfb31e4f726f4606458c46d1c361b7d4cb2a57447121daf1c8f8fc8be1b470ddb75cf9ae36348b243f3917adca933f3a1f6be14132e4a2e68fbe716f253354fb7b0a3d9338e8cd863da9af86f8e07f1d1eb0652fb1cc663832c35fd6047cfbeafe4a3f39ce5aa6f7b0be328be6f0786c7d61edac6537e3dbf3f21b5a43803f58dec63492863e4373e41f0d19237e6438369e1a79011fd76c1d1947b3ec7f1cc91cca40c0f9a396b64c3b70be329930c038fbf0df9e4f36cd6e4b7640300cb4bc5ea485e8f15a72e239680928e87adcc86d77fbc791f07360f9b66925f5b9060e9b76470e0e4503c593ec49fb1edefe71bd6e249bc60db0708fbc47847dee6b45be1b0cf2b68ebc39ef32463aeddfac86411c9f6d44b52daca098570cb88f2d968d60f7ec46186049475e0423279c31839ac3964650186223f2ae9fc4c1957859dd4d6fa430f840f5830e07ad1c347ebc235864688fc9333b1d9a07f340cccec766eb5907cbf6e1bb94068ea49dab) (br 99 (k 9 13 0xc721dbe08f9916edd237d5888b36c46641179a5d78540e51da5639a5c11d343db063d31f7c23d54b76e19a827523ba5b96e1195d523d6cd2208ca1c91905dcac8cc93e00c65104ac881a55133fb6bcd93f37447ecdda87ac5edb060367fac9708ed836a677c5e876f823ba11db068208ee803195df5e6c4393e3980c89ac6ed8e711831b6b970328ac88e51b77b73241989adf3b60a6836241fd733746bfa2a265e19a4557a772b23c2def15970837adeb59f164ad06441159cadaedfd3491fb6261582b7a5bdf0471cefb1f48efcfca49b11fb1f5ee8836f9f1748980ce60e3cd891348133f23f2b01f5db1dd06558a683d72f0cd3434875b8b286edd64f6d8378e1dd1f9591e6993f2b20c2b41bcd888f31c566c8ccaf8c382babf31be5c6bb620d048fd01959a824644d8ee2b845e91fba728b3db165aed88245d28f0ac8fe7f477596b7cc688fda5b1b1396c36442247bb9581ae7a6270deeb4c6599c9) (br 96 (k 10 16 0xde7572937cae183a8efc1dfc3032d9c5733a6379e76cde2a74b75b7cc8f5e5baa822f4754a2c2b15c2a76188fdd01f95861e2956650f4c73db1d27d6c9f2a47af0512286aa57ba2fc541337e18873e7cdcf77585f83a5cc3c52d8e5de7447af2fd54bffa358955aff7c327cab59f7eef3281a5607e2a18fa986572cce9879db0a9d3ec8f5e4184554af7504439df2d916537e15e92fd6f5c526fa2c478b73add48b0ae47e11cd17cb321d0e7ad6f3e265cc329135db082455415f0db91fba6c37572cc873bd9a0b14fa59d57bc4b8a7bd54ac072dea8377c1c31053215e28537e45ccf29b2ad7e29b604fd1504ef87ac116b2adeb985439d27acca156f147a133a218a3d09cb8c755ebb7bb1322b1c14e5156ce4b8683958098994778a3548983e986158f3159077f14bf34bea620df538a238ca23f2cc9df4c9077f0f4c15fbe992fe297e2dceafd6e6794d8d35588b98d373b6bf2d414513bf4bdaef152fc2211474fc652ff08e689d583c3d615819489b0ada46cae4b88f5a057a465037cddba19d1a417e63483c345d7babe056ae55b73575b96e1f16c7f1efa570c3a86f23ab9098f876dd4902863fb0eac73ea9b351f822749bf7fab8fb7e3b6fa45bdf875ba95e9856b627d6aa9904b65a112bab8575c47699a256aa269cadb723c2b14eaed70563f6e75785f23aaf4d1668f3d898b76b9a009e76c2ade744dfaa2b8c3f61dfb0e37aac45cc2b9be1df8eeae1121df8b5868b57ae21df8e8525847df5cedf58a48478478ca11f0cac1f633ef799a8a4fcb7f3072f9fd7ba39537c5f15458df1cb8df65c4bad45b9cf93efb0edbdf82b41238e6dd497398ca44c641610754fdf1593efb4723cb739045e9df3a9ed9b37) (k 10 17 0x34954d8b5efba2df15bd5e0d3939c448f6a1baad1593574caa326aed074dcd8113664d53af7dd3744710e6e88e2b8abe6e915bac3e483ae4955abadf49be9b98153ad3d22da09f6b66e0571ffb5bd3471f78e0e95a30ee4586f9dfb5b4737ca326646e2a9ceb7245a6fb464bee5c3dc923c23dca64ad3cbedce22b254e9ca2b0ad7fdf74089555996e8568308f144ac23325499aa1585665bb7a9af82b3edfc50eacee8bfaa5b114b8837ff667240a324898c28c67570fdffd08ceaeb7d21d72461d6ec92b23cdf4ce54df1e844a96f0e2dd1c8f25c5b8f9d16ca32b974796f8fa4474eca26e8f34c5737d15cbc384f8f9d8b395a62da3dbe5b9591e6ebc2b69022e4eb97be5fbdd54aba629e56e73fd845c8e57a394349ca3c11f6e11f572337ccd5b11e32225bb71be4df39819d3713e47884d6edcc9227557749f0ace89f971d3e6018cb6cba3c27fed6e749f06fb91d3bdbe1d16bcda71ccbf2baa8ab03707c37fbf5839cfeff717fa67d4b9b52fbf597da81f39aa27ff654d30576992af1917b0423396099224d657c3bce85ebfaa6e8774ca8bfaabe0eaff4f24b53ee99ba703e74651e55efba0916fcd242443af06fa4aab7d1c0c7e3adfe4e991f0c6f8a7cc21c5b37bd2b41c4c033cd5047fdffaf7276803d9dbcacdf0637e113a0fee48c9c2741dfdf84c235f726d619642cb99b7eca8878779d3083e0e0ac7c9ac75411fe6e48ac3376e48e6569d07f4fa77d0f0ef7bba0d0522c348e0abe3ee68e6fa565f85c9037e63ea62fd3ff447ded4e265fa5c21c0793b4de5101c6807df2e27f68f6fcde7b2ff6196da3d2e31b0e6fd03f3e14df58633bdf5b0ebbfca20dbcae336ff94bf13edeb8a64adc08cf9cd39e5bc229fb7c7334b79f837a00f92456eefba00e2223cae6691966dd940fc9c0cefd8223ef22727e0fede93e23bc77039ac753c773573a9ed9b9b1ca47e23f29a0d5672a8ef15156f41c9f5a8d7f41cb655a7d6d44975b07de6f209510e15c4ef4fb2a72ef16f37cac2b69ef854e1c7c29b847de9f0f5ba913be15cdf17519f99d13db36bcdd10675862caa8f907f4e5de26fa295b5a0da988e834110e089872b1cf5820dbfb7e0dea22b9e7f436fe18f47377ddc918db56cb39048fd050ae479b80e0ef64adaed9adba1475c5734b85723c22d61462b261dfafe9a9)))) (br 117 (br 130 (k 9 15 0x22b74d82f9202cbd328faf3f3112fe0dbe2f30f9187c816bd04dcc626977ce985f9e79d30c63e0e362e2683eba22c2c729be9e3017b5168c03a2c2da6bc5f69a2c5ea9547736610f18428f81605a3614702c77175f0e66e1739cee161b9bc69fec16c582ff45e3b8b8395c2ad19845d8e2c07ed32ea2ff6a955f4175f16b4cdc4630af5ad3964f8a6f22eb2485f1739eae32233ee307157e4533b81c77e1c3bb040f7b4dc216632391877e74bc26d3b92a97c2ef9233617718d35d45d534b9cd5c0ca8a7362c7ee727c6bff639b1985164643787ca70d8129d0d05a7ee25959192ea392f0af1f1c3a71782d0ccd4f16e4e83a693601dc85bdcfb0f69a0396f94c2dcafc21871c6f2c5f1ec4e3e2eabe6fa67da652c335bab0a737362d1d4b0b097f6f609a6e0b47611f5f8c365e6327d34c69f72b45c5a269f34c9b0995e976f89f55720f0fdf616c11347050987ee405a73926e670d8e5172feded1b13e8898e05ed020e6ae78b3b0e22ee5e3378aa62e2fbe8e5da4e6c55cf170e4d4c8216fabc322f2f87bebb058e04364e17cd0d82ebee70db) (br 132 (k 9 16 0x727abe25e6e1027e9842c283e0f9bb381917ce2775f8412f5d8343dc93dd2c17a57c77c5c0abc7b9eec62678c578ddd89ce6632c3960985d82ef3922f86e90b90fce30a08f3847c1655d44acff43920ace458c5c895e2f0257acb8490e39cf2f7aee18729e218de5e6826e917cde682e31fefa46c6a0839fa2434beba81fc70bfe891753d7baf851e9ee5d0cbb0bff41b1234f48dafb908225ee679b1a38835ce10640cb8975ebb594cf2f174c754de83472097bf41aba193342eaea2431fa46d046f9e6509e5d1dfbf109fc5dc3ea7bb975c8f74f2ebd1847c1739afece27e68f7d2361bb398f846f990f544f0fb1c5fbe93a7af81a5605cac4dc91f2f83e4f376702e47f922789a1a0faa27afe902fb48fc029e6d04da389e833aba7764405be851847c69aebf46ece3b93e129c9ff713efb36f57c9f0498fda4ebc4e2f8dcd8c15ef4362745afc2ec0d8787c4f0fdfa3f3b17a1b4d048e8860a29b0ee6f084fbb1531fcf133ca2fce89a9f526e55da6de95407a781de51a23b4d8059e01770bf709fe657b9042c8b208c67cf70b18272f5d854de80708faf47) (br 134 (k 9 14 0x5f24268b959f49a6c7d2699ed347f9269958dc5167209b5d18cdc341ac721d8e05c3168c10b0b84d30dc7c546ae436e91b0708580be681807ce226cc68c98cc71534521cd83190b8de105c4641d2c233d2d3949bcd1751b0dc871ec829a611f5daa0de68379aa4aa611f0069cda681fab1657fb03eaa87845a8663eae68863eab2ae6b040f309b10f08fa904ed11713af2a64949fa983ccd974f540b812519aa9c0aea88a70894d49b184ddc92ce226d39cd6a6814a0e961aa5a2322e526d7452bb2b5c8a27e6a71cc5e39dd9545ae07847353e3cd110e2a0828f847e3be4a784768c714239a9c6ee48dad4dfaf4dd17561375042c634d2a0415de5aa226c0d731495308045d582ba1611361e1570c26c34e5427226de82b4930c55b462c86225e9b192a88bc95bf0f08226d747ce85706d685cab0b4e1d02e2cab66a2d3f386cf4371b3e858bf5a050b0322f9d3bd8d38cb49a6ba8d8ab426ba698b7d17109ae846ab615d7d8c8580b1b9c43f72c64d31b8dc50dc0dc26f353d502c0bab668d32a0b31cf709a6816ba05c585f57f61b9) (br 136 (k 10 16 0x1543b2c3b0311f88e06151f6088e4b2eaf7ab85877743af490ef7ce61bcb362682dba1ddc4e57c44d8fb7e6785da80b02d8747e4322ea88ee873aa226ce830f939e4d25a4d2c38ec8e0616187cf0c17b0bb1f8779e0b1f0770c44eee86147c71c8e8c1775f01c89b4e9e02e3218817197b1baafc1605eaf551f80c1be89ec99aa6cd30eae847d305c59a6364b0b63ce4b0eb9d141f37d3006fa9875248763262dd43de38dc370858c2c38751416be23beb08d00ccde650ad7cdcda7c60af3dba679928e1637724cf966900d928e17f3186acc984617be7015e7b53e0b0d51a276e8ee6cba68a69112f09a489a38c13483bbcf11c68a3b0b750e96bce4653e4b485987761a3072ee0e1d324575538564ec71f5d9754f520bb55f619f4a76df8fa071ed3d50ee464aa73a70e0ee9728dcd2e51be9e135f42b1b8137b2333e77c6eee9d48229ce46ec4d80e09a5539d368030df7b06fcfa706fbefa9e0aea8de3a901ced8eebd1e8f432cf0117c5fc211fafbb31c2b67afe8818546ebbebe1a6c4921b84beecd3018ef748b71019b90e02fe7a3ce7380f327d738e732ee03fcf1657357018ec7c8f3ea8d209b8e4fdd6d368217d389a5f4f76445c065375374bc64b0a4b46345187d47ed5cdd2c178f489aba98c693700cba8f660e90b0baa796170954e56115794438ce34c7d046985647fab80ca8c210e8add4c21e69a098f947cdcb531119aa4e062e8ef285a383bb43d258d376a910f6fd2190c8f6a23b9d0caf16053523975715d3a6837db472bd9dd38a7f4550fc633bcb17191e91973a7139a3cb160649fe838376eb750b9bbc3817e1ca6053798ee8c5b122c8b6d31f51f99c609b0428925878785daf) (k 10 15 0x15c3c0a2212310f10d1a6da855b108a7e1c55b15d1a22a6e1d391c783c5e4cb3e19754d7a01ed40f11a6b102013450ccd45aa221e0dddcbc5e44b52f861773389c28f34be3c4f6d274d36b44443eabdfa18bd1e98bd99e3b30f0f44bf6782c05f32c33d258d7a382762f605806c25d5e8e14867bf42ebeaf062a3ba1751d7bd223e2398eac594ee7bc261024e3cd016b491574f8380fc3cc55d3ea82ecf0dd7bd03f13f1e22af7a07e5abd7b0e9ec3055c0ca665eaa74d00ebc74d334c30b82e1611e95f9ce170981eaae8c78ae9c4e444f17bd8602434326ef05e85d7820c8bb183cdd8640b3345d1f8ef7476253eafd723d1e9a64ec43c4fa770e5d1f156558ce729b5d076baf71e1ea72d45560a70bc2ead88784fdaa716a9f87036a81675747d189f5d1ee3c4e4fae8f806e7d6b11705a9c6e97ad633e1b16576baf534890c318679417542a02c1fb9eaaec262af198d744727f9dc395c1cab2f8248e23849c26780c4f86229a1690ddbb81f874e17e7c2faa2231b051c1c0cb9d758b9e23d9cd8c1727b196fd13c0bc614382f635195439a1fb8574f9a23a300b5fceaa7bafda58f343ce85eec0bad064c6f79a431ec6a30c2bdd9eec617cd0f62234f82f977bfa0ae05ad4e4321aabeaa6bc2e3e2d0ae2f18216b43042caba4bcea34db50e72d4b52b98c312ec18bb1356134161f857e5473492efcbf360516a1f770cb5475f84b573aa8b8ec2b558c176c3540b135857a3e30c7a702ed4e762f6058760b0fc3bcabd1c6088f84705741253467b754b7b1827bc7d5074a80fcaea876260e8afa4b74ab9eec632c760ce8e170d1b98b))))) (br 141 (br 99 (k 9 18 0x6e4935d58540cc2294b9527c9fb26f68b2d7b46babdd0b0e2a4a0992e3bb623f6b14905bbe32486177b659cef88185a16baaf82d545d98402ec2c6ec86cdb8467818076bbb6230035a010fed0bc236e1167687bbe21b5d80aa93b4ee1e00b044f07bb517285d91ca176eba8b5185561721c0c5a36cf9b0daacfbc217646e82f8d5c73882b6575077c54930a09ee802ec4f9cabad95a16bec383aa0f94fa01af8de9023ffba507130eff724c28223f6141af96cdc50b7ab73157a5af88b604c0d2fba5b186cad308066ddc2652303d617ea1d99ee76c0b3b970d60ff554166ae02d376616b13dd854ede7c410e007e83c4cd25aeb0b2d9cec36eedcc3bb5fd20ca89eee5eac3bb49271d9d5062b90672bbcf033e84f6eeae70f3bfad07b4c28330cd245f059db0e7d038af7d75864926bab35aceb602f0a0cc905ebab730d99e0baa86d72e55914c2166187ae05fbaea1b4330906c89256d075ed1a2f85afb4ce3465c868ac44f6dfbac62faba9924b9d403a6be81f524754e1d5dc27d3a9351fb4da09a4e087877e084fa6719c06534fa9e83ba165dd6bf437a21b41da1f44f5161c26869241dd19e1bb07c41b5fd0f9de8b1c5244b98beeea1bb22a1993bbad06acfa5f16d5313da21e6eb1762d63999d3c5a2b89ce6faf56f69bb391) (k 10 17 0x13ef677375696e6186e539565d44ef7bfaa0e61fa4b454abf36a055cf6aac07cb81ee73e16fccda6f8c4f11fb1cf8ef569ec8eca223b5a90ef188fce7c6f2c10b348ae4fe9c30c1c68669c1bdc0f10c3f4c699b96a595d3805ed1d0f3dd0ce57dd5192ea7e3547c0f4f8bfd679d38602f6b8d503f6918f48413bd2a48f2466c35821669699ca5786740b33db4c669a89d0f33da614c2f88f9b6a3a1cf80639d697dec8e6982e1dfa7fb0e3e58ea841307c9d02cab972dce8c6c761abc4c27b02cbef547bf4e612fe0cfa0bf30dc8e315e44ffde9290e315a51957e6199e96da2ba7b58b157dde467ad497efab8cfaa1465fbc569a73947522c75033e88b3a07514ba3f30aafd4aa053bba35d5165820274d96ae2070bea2399b770ee6c771dd7ce628c3608140ac23be4af8eee6718b8a9e9c0fc72be8638cb3b9c62d0d38e087e3e7c1065075c724e8667c5d51447771e708ca8865c73dcfdc23dd95ab8c15d94c247d5eab81ac113c8e8316358506e1185f750a3cd55452e1bf2a0985afeb9882470a21ac12d7ee187e42c590a7dda06ea8ab81f586ddc771dd8234bbc522c0b03cdbbe14e36d52aa88e61153efc030b510f02c024fab67dc76b74f8d714d67bedd3f42f9a3f7d945d46c36750de9608d3ba0feb3e6bf37153c1f03844d9ba0ab845cdee6d3c728fdb86c23bad3fbc13e837c7774bf3614dee7d07d785e80b7e7ad603aa8eb608584405a7d5116aa08cf4baa61d6c1363084748d954f75a786fdf2a6d8ba886ba90f8cb0a9d07277e66c3bba1cf16d26d2c163d92e2e1df8f5370eee8366edde5168ae1cdbaacb2ac5d7e7ae28b4dd30f2c39b73a1622cdcd637143a7201d6abff639e20416ebf355e90dddc585f39ba1bb7794bf8a710ef0e5b91faf8757eab8b0b4f8cc9728b3832e091728f6b7f98a52e7114cae39a7cb7eb93ac2695da42eb13e5d337168e797363895f58bf61c30fa488e66fa7142dfcd57ace21b3b6e3d4ead2106d9df04b6f5696b8a47741de92234911ddd00e475afc22dbfa192adbabfc30de84423ba2ea3a3bd27d733e87efe18738611dd2a31bd5572e433a12fd4475f8a2f85fc7fd34c7e1dfc5c187ae60f9cdf85701e73142fa385dfc59141607809f35f80bf9aff82c2e6586dedb34c77ba395f85f1f71eb2cbf360dd625cf8052cb65cd6fbe22772a596fa4e8e7274be4847f9cbbf0b1ebad6fba0742cd72fe63585d584ffdc911d061ed87c9961d4e392177f0d1b1)) (br 132 (br 96 (k 9 16 0x4c5bb1da512f290c925c92a2c2c27f5dea7d6f0a697575516fbcc4bf30703b6fb4eae170c22d6a4d60976df175645729542c1a9c50e62f2af8ec5d6197e8e172c4ae522c2c43297982985917ceabf3ab5e1a6d4dca39e2dfaf81ae623af807479645af0be0fb8128a94bc2691d33edf877a6c7e50fbae1869cce48e6d67adfc3d222792bf1b6b8a08f0d871ee0787a44e2ebea503f48773143223adf82be37c512b7967d32ce261809282b384536d941faae2e87d5d3986049533e19ab7a3d6438be9945221bb712869eebb510883c30110ca09f35b2ace04866ad2959f5bc86aa95752aadc07e23be6afa70dce4cd5798ef9dfe751265beafcddaf1bc7301e7dbeac7aaea7fe8648b0250529142412c70356a9eb1708e6c71aa718671e7bf07ce717ebb0f57093a075ab3e6a30c4b1402dfba2e6f00e9788e2943b05a7391ca55d2acd1e5bc372434a0e1461b59bc9417ce531a5d9292f7c5fcc430baa614c25bae4d6fae294f56f8b798374be5059cbce2ea2e19d5e5596e94157798dfac54edca62fda30ce2fbac8e0e1cfb281571f1b594ab3935a58a3912baf44cb48e786164373eff988e724af3375e80b257988e1c85c3f9cb3491623c5962f85dffbe1) (br 99 (br 159 (k 9 15 0x72a29ea032ea163d665e999deabc9f8940c5fd20184bb12aea38bbda02c692895753e6da30e75728940c1a551275376bc6f76f6198e864327069df28ba85bb954769de91606a5b7c02baafe70169c61dea3b1b05cc876a20be7379d82e1999cddc7267d401dbe770eabb8030b2a3c8b8754776f00c2c39049d4e1d5766b9f539f6a9b5e37818ed44772927361eab298213e9355ec87069d8efe61de3ce7565a868dea30c4bebf40186c73ea51af0dd9ae342cdefa21d588bbfe63bfaa27a94514f55f547aa89f6f55e1721c762f6a6553bf98c9efa1bd7e90d8e0df50b59758074e039eba3dca2640c9943da9c0b347839326dccf5431cf946eabb8990b1b01c0087eec2f5ce539dcb99c993bc37ad55e059920b733d6aeb1f724e53954939b3edeb55edb9561a2f35a08f5411a1627fea21eb2fab59fe827fabdc687abbbdd3eaf79f5f67a8d36648e4b3fd771cbebd3e85d510bd6be26733892664775194dd4cf7c36e3ce700d5890fc1235f70ddd9) (k 10 17 0x1d9f4b38ab8f825679f0886b1d741204af762c9b06c4fab1ece6f3d37c8703dbc02bc09d325773daa7cd1417ac68958e36a563cdf4522a998e7a9751227c4bb1dbd58f671d85e8337c4a25fb148864155755e8212aea2490e0dcfcbad5017ee159bb2342eaca63c26a80fe57d02d7db8de1e7d3787cc9bc6d9763e8ded2f3b04a725683148f042faa058bcba8c77731dea0d5324c70bd6340945ab6731c8f906b720cf3e82946f2b69167d4d9f337aa60bd607ea856d7bcd26b87f58584fb26e7e137792aea341f6f01a3f55bf241f1ea36aadc1b64dd9c59c9b3e5d19e256709a95322745af19c9936048496f12bd1a550687c275ac87aa61eaa8959c4d09e1978919cb26c4d2cfc397469f63dea8d82edc3c3259cf70f8d174d999c82fb174a20df7b21fc177248d65d5781ffa0fb588717b69b22114c81f9061a5c31e3f3f174045d534675e13e194d27e4110782bbf4591945615ae87cdbb2198fe09c15d417bd532c92596b0f5db5c335fafccb2d31445605eb87b50468b23b222536bb87f4232e36bb1a088a206daed7855452fb2566ecf6ca176ab79c3fd1a991fe49a60d86ec4cfa9b3eeb1c4ac1740e9c7da09e9cfc28a7699cbbcf3e8a6717d0706aebd00e7aa5fa1754407970bd6192dcf564aa0dc49772cfb8eeb314ac01aa557a00bccdd1759973b3a603fa65bb99f92e8fca8f4cbe6ef3f8272a5c05fa8d0ef64773d4d2cfdfd1e845dcd955c9fb5fd044acda08164e37cf80cb83d4d19dbfe964da3f1ca1b65754f5f1ac24b88ec9ac77a2ea1a2eb0cc7d61e7db259b39ac1f7a3b1daef11dd91d9287c3f9c7df5639557812d4f4fa5f21cfa03540fd61ddef3f6778bc25012b696b0823397bb864fc4d418a445d1750d861da8be806ab7c8706911753ef4d5c761605c871eabb54764578133e5d71045cc08178e8bd663c9f1a01e7f94f56f01c2d78253ff6c864d243776485144d21e18731f22d7bc5d48b1a268fd521b3cbdac2fc9bc1679079e41eee2eabcf6a856d29f8dd42ec30d4d7712a7ebc737b21c095e2d62c58be5e0759a4cf2ff650ac41f58a17a081221dd7c527a8c3b240dddefbc3ba88ef54cf45c9fa01bdc60c4917a685d94fab)) (br 90 (k 10 16 0x6b5d4f813f5d8ec59c267fe87bf7dc4a01e5cd3f6ed7864fa3ebdd607847edf9ac8e074b5e9e01f93bc112387978f8c92201b3fdf2167dcbd2828829f0d38b1ff28e17b83ee5ba7debbe51ac68df0cba6b5b87bb1af693edfa28e0343dd8ec9fd1470babe65eecb23402d147e0fb85e4ffba38b25d46c929e0cfaa35a0c392468824d05e0778bc7f451fc858abadbc0a0d85eb3a7702ca20ab20884959774e08b5b4cdc595c1cf348228fd3cb7e0ee89cde0ce986dad2837d3d2ae1b6b33c453c5d14c5fa79283865ba9656e6992864d66b369e3293e6ea4fa68ba9f3ba734df60a69b3d37ee4c50d3fadd4fb925b9744bf4324b86847e9bf53e18c1639a669a2e7afd65182d3e089feeb3c6d3f95e8a2b2de0100ef37d9e0872a8ef594f05651076ea185369f2bdf75f17472a5c67128d7d9f379d93e8e11d46fd649f7a0a20f150f5fb81e7ad6008935cfbb3d53ff4fa436b9fde696b0b5e01d448b2ee55f807514beb6e86eaabf32774472ea169c19d7edd02d1cba8de020fafdc3abf0df582f488220fd27e5d5ad28dc1123bd073585af4f2185d6188705d61887510462a1c4cd686f9b94dc35c569ef8756945732eb9222656d645c9179ccaf4e573371f0f4efa4bc0f20b3280fd1a7747dd1e97cf1f61df9175d53245eba877488a5fba9eb0bf35602d21c0c3b0d54022fef00b7d50ba1677581764b20be0babae9d03a0eaf8281a88587a81859b774e104be7dc986324dcd9f45310fe838f5860df8abbace1c1beba21fd3bb221d9c3cfe6f51be2f9db7dd7a23921c5a8fa38181a166ebd4baa2aa0837252dba2438d07d1c2e18ab9be0d55c920deac0f5f906de8dd51375e605edbf0bf150f5847f98697fca06a38285a1cbf73572cbbe470700696dd4034b5d40336d714ab2c887182011d0fc1db7592387807bf5c25a8f175ee32837d460aad1c320191dad64285874f40df3add44ad5c6e06feb88e742c0c7a8d37d5bed9e51ad28eeec36a09def0ea5d5c7cf79a5e8387447250f033f606b040778580b51970d7e1) (k 10 17 0xa275af799f54ab72874e3553cddc3ee35c75d93c764a4fab04b896b51039ef55d8e1ed5ad2874736b2f0af04d2d4f78a129f57bc6987b9496bc5e9fd9cb56bc26bad46eab563fe417f91f253b0d82929df281b127496bff712d7bdc127619eeb58b843a0d87e76192ff08abc4753d7c0f92df8aa9ef39e30a5032ed7d5a713e722ea04f5963d67e47f9e1657202728dcf9d5f0bf3f6117c1584d8d182024d3583d58061b01371da4311d7efc510f85f511b05d5ce873d5c737d1478df8a32ca6590165af83876fb924cb98064b2dce88f7ebe2640c7618990373510475f3a6ddc510eea206dd2c91cd89f7d47e1f1b5940a00ddc0e9f512c9b01c01a88dbbcd258201d3e593bbea6be714f8a677c92ca7c5300ca2eee6718b8a9e9c394708e0f566b0e8e7d5d3bb37939828fc38ba81eec307693928c11d47d11abda493a7cf54fbcc4e531a75dab83d5c31741e27df7a28e63eae2c5d427cda3e883e3d66f93c345d5a78dbea06ed4700f64bad58da4bae393a11ed4b73a532c8383565dc472c8d9bfc3964b1faca559296fa7d5c044a019c9bd2894eaa8abbcc1750f6fd70a9ef73da9aba72980399773481fb7eb8010fdbeaec899b7da6a83c3c2bc2ac6eb938512cfdd53878faf31f30183a8b9c514e0093391927d5cda5e360a0f643f3e80ed78bde239a6ac1e756be199e2cb7ebf5406f13cce5e712a2ce723e993a8e7956238dbf730cf7303e2dd8c7b1ea80fe1ec8e1ecc9234267946cbf69c3aeabf00e8a397e271d86c5e79674c2580c67511d9cf28ee6d1d7f820957592ea346f0147d111df4d239472ebca27692ea008ce038d4751349750a555f9dcdaf8bcbab491f8cf514f569e2517d595532d71a07ec788f37c9c63c68ecb67871dc01a39642cb18f21c028f7ebe25b6f28e772e2de02175ab1994046d93780d55f0ce71bf940aa24c9b770088e36fdcf0fb8776bf509ff4d63ee60f9ad3ee60fc5e38399f9ad04418b865eea6ea6b41f5175104e620c5d51ce8b93ac298e3d545ef8f31f21cc731ec77302875062ea81d79e2c41c9d6d4cc92abe38ba993b57e0fb5f59b57f21e1e11a7a87c6c4163d748b4d007798e0f22f94bc7f444f639c86c7aed6f1b1a27638fe4835bc4ec71f733dc609edf56f31c7e1e1471a4733aa8a5c6af0f9437c3d2bcd5d85925d40dd74feb0bf5dee6bbdf79147d1f7530ba9d4b86e34b997587ca17586bd340d775fe9d5f90b)))) (br 126 (br 147 (k 9 17 0x41bc969e41a8f880649b190b890f1931a6d522b4daccf6b86128189a8dba15fd45c0769a285a88e74317178588ca922bebd797013068a467448b573c07c6be67d378bacd31e4ada5ef9e289af37c46941f07d70c6b0719fae285b991923b5807d639e9c3115185dfef0d62e630b970b40b5ed72ebfd72fc4beb5b8b95cf543058bdea67c305cbd508fc405af2ae78e7c7aaad975fa772374ae5a2310fec1eb047adcf1119af1819fa73bd895f43c73ad15cdd23d6e65c7b0324e4a1e7ba0c8c7c6b430c84b83c383737ec417aac3178b9142c72c7881afb9e0feb731ade4d7f432065f78708c3205f97b218bc5c169e1683e3c5ecf4d00c0baa05eb08f3e1b9971a7196b0df928c69eff30efed42787847bc54652e8dfa48c7bd55e2441f7dca5e570bbe74c69b98c26e5a2a5705eb4543f07cb454aee44a1f0f4e178f8943c6eb0e0fcd7a4c6bf7a9349794913c8c52718ca079495d0b05e943c5e83231f374bc1b96dbf286edf0cc616e589d) (k 10 18 0x5d06eec3b515d0f3a67b4c3a71c69f5ff67d97fbcb733c2a3b375e329d52451b83b4f879a7edbceaf622f1c47fed3e07a7fe85f14ba27cf810e96bfed1c1e5eb3f2b5ed69407ed37cb8b5514b3a6ff712e1774f687c1bb12f3e5af11d92a59d17975c39be7dc4de273c07dcdb778c4eb8eb3d409df2e6bfa6f637e8e18fbe2bf1b17ee7dc1a5e0a206ec6edd5f8d8ca5f848af193a4cb747aa39f61fb70ec95479d79bb2e1cbed7f13edf6fd880d8ca0625af1bb73abf523ed6bc472f75adf84b255ed7c4991bbd6fd88fbbc6bda1e7cc37eb7ea6292e391a7e6c44a1d81cbb5e20a8871a4480312546eaf7aaec375035be94126209b56f96741defda6f304f72b9d3e6dbc7582b8994a7624eee8271ffb2d7e96a3587fd9ca38fa15709c90e83ec65a3bf8784638503a5d0ff26f0fa78d10d6e75ee2d67dc45d3a9eec54c1f8d33f3b2fc9578671aa2e8bb6920faa7ad6e8c559f8304ed55be907c9e7b550edbbb0c71c6382b751a4e8cbf3028d2fd78c5b9d13fb51c766d5fa397fc1f711c2ec3559f8873f23cf8ba7dbdf11c147bf46035aceb04736d3907afc472ca2303c6b04eaef96a66f3109fec77bf6862b40643e8d8f78fb5a45df2e5a8ec5e8fbf6cf98c46c63281eba62079798c65318f9e30f627653187cba62b285d2787d1bc8bcc7180b8c4270cc7cebe7c4f179de3790f609d037f672978d8fa36303e8c0b8ddf103c460f6221a33ca3efbfd10b05a571f69c577239b51070c278dd61dafd1de288a2bcc92895c2882d38aee4436bd7109c30bdd86eb2bef0fda1ea5115e743134bb55c85fbc5a2eb9318bf477f383176e5be18c7bc5d73ae7c5115c3754434e2b986ab90d65719463d18a2a95f0ef0aed6c43e5c4376019196103f38ec961fd8ec9f4a5a0396b92b98c948c1f02d8f4587ecc6635d2658f0b9aa0ec3cab8fec2f4376e58886945e162657d5b5e22e0e4eee90c8e43fa25988ef2a1b9bf0d67429bffa0ec33eeb9fde1d3ea3f6e874dfd96a5f8e9878fda74f389aefdce4fa91cf7e9c5a2dd39d5f85ba73ba7ca02eb34dd8ed39c43ed8e3829dd2178c0aec4e543272a85b9e23eef13914168ed6e6fc5a8c81ac3be19df70ebe8cf464eafcd38ae43edfcc8737f15883a1e2ffe9ae7f7a91c8f9eb4bcf84677cf8aa972480dc9d02be3c3ec43b3e00feac5cdfc3835f)) (k 10 16 0x1dec81cde33f7d5591a0ee0607de678a207553bc5b3ea67b7951ed7847ad95d043a264b146b3bbbe51b26b836cef07864537413a6ba6e838ee35ea7adb9bacf0d2cfaeb12ad4dec1129831415b2ba592cb7bccab7707873e17ef0e6a9e9a457bc2ba6f86facf66287a15d440aba6b8773645a28e9856e4dd4fde0e2dc257cdeec7a7a936cae81fb22af1e55a7ef072a9e89fc1b4d91eb57bcd2d76b140c67a1b76c9a7bc773d34d9edd43b2ba34d32dd1461d92ac4d4fde0e135ead40ad474c9e4d2afd77877898078310e55e4d98ae64468bb1b0a49ec857afe60ddbaccc87637a2b716bab96adea3ad6579ac6b608ca095d12c52ce2ebbd11d9289dad470c335ac8d4dac6967250900f06343dd677636d94b3b7e8c39f21b7974de0e598a22a1cfc64aed9ed94f2b51d93eba8a3b418d83d91da281f7e891da0789f1e4303eaa680309aae466563c9a722f7aa1e10229af464d5b58be47735d6b3e2270cd737534c9f52314f23d50fc87e113c7aa789e2ae44f56b34e1cf83ef155ad7c1bd16b555e2ea2c321cffdcb873d72713e3c191843f3388b55e534d27701077aa556e9ae43ba6808114d8be6d45f269eeab0d6090f081b566b5f2abc9dd340628040ab8a3d341f784d6089a0e4a69a64d70d7fed751e8345c7a543d5f168b9063d41af8b5bc5c89a6172d03f6eccef44fef01d756e63d0b956830beb0456e55eb7a6e37b0a0c5d2c399e619144f339c1eb8612a249bde70c033be1d596eaa6f86145be1fccdef3175eba82b8784d86f49f20c51e2ac8f48f7064f8b864724d7bbc2736dd05e7cbafdcb86e5bb596fcb846f7322a9ab3dcf4554e69b5bdfb5f0f51eaf3038a3f7c1841efc94b4609231cdb84ebff6f61dfb10d73f46230baa782ec35a335a3f2ccfeab9678734df334b5af538c0d8569e3165bc652ebbd11c1b492dc3ba7b3c38b3c113af17199ea3cb76b17d9194595e1548bcc3bd47b2c928c2796961e10bdd9f33ed7e335a2a31a78c62c7bbd10eceed62ebe1c957913d9015ebac2b65492cfb28ee96aa2fb314070cb9acee5a0bb189e8f788ac69cca3d140e2f64592f119b29d3c5f8c8c862f2e433dc769e466b59c72482fb237d2c77bf476cf82e05d6be75dee7b93da243688bbb09b248d0ee9dbcd65a2e6ff75f3338ee7b8e5381cc65c30774ff670ee45f6a170aea06a1ef31450377f91a3cbee4c4015fdfee61391521817514e661e17b19e96f6ee5bf69efc795fa5cbf4ee42ac56a6b17d4787b524c118337dc3e780e620d27b06197fa61de18baafcce4b99e0ba2bbb9fa85e8c0ef07743b491de28f58a860e2281d6b3f499e9dcc4e6b80d7cbd9ab0b)))))) tree1))
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000080400000000000000000000000000 x.val → x.val = 115 ∨ x.val = 106 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x7f040000000000000000000000000 x.val → x.val = 102 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true → (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) → r (Fin.ofNat 217 102) = false → r (Fin.ofNat 217 106) = true → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h115 hmid h102 h106 h3 h15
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
    · change x = 115 at h
      subst x
      exact h115
    · change x = 106 at h
      subst x
      exact h106
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h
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

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := OMA.GreenFiniteCertificate.solved
