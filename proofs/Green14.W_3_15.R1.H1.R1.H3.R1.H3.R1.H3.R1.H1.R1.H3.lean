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
  let p0 := Nat.land x (tiles g 0x10420000000080426640800000000000000000)
  let p1 := Nat.land x (tiles g 0x1404844400400014909880000000000000000000)
  let p2 := Nat.land x (tiles g 0x208eb0189169008230d003b608000000000000000)
  let p3 := Nat.land x (tiles g 0xdfffbde3003832812002080001041f7ffff80000000000)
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
  let base := (0x6890665065607a5077c067a064e065b074d06860778078c0651069c0682078d07905467068a068806595441065f065c075a0655074c0695065206620835069387e6079e07a106970749065307a208ad08430683068f0654084407980692066b0785068006940763068e0674073f069a0760065e067606570667074207480677068906650656074b0796067a064e065b074706860791087f0651069c06820784074f078b068a0688065907a3065f065c0779065507690695065206620799069307580745083d0697078706535d62400207610683068f0654079b079d0692066b076406800694079f068e067408a0069a87a1065e06760657066708410746067706890665065607a5077c067a064e065b074d06860778078c0651069c0682078d079008a9068a06880659083a065f065c075a0655074c0695065206625c630693084a079e07a106970749065307a2083e87c10683068f065465a507980692066b0785068006940763068e0674073f069a0760065e067606570667074207480677068906650656074b0796067a064e065b07470686079140460651069c06820784074f078b068a0688065907a3065f065c07790655076906950652066207990693075807455da70697078706530839083c07610683068f0654079b079d0692066b076406800694079f068e06745ce3069a67a9065e067606570667444807460677 >>> (16*(word &&& 255))) &&& 65535
  if base < 16384 then base else
    let tag := base-16384
    let j := (tag >>> 4) + ((word >>> 8) &&& ((1 <<< (tag &&& 15))-1))
    (0xe1b0bb10a2e0ab70b2c0b320a2e0ab70cb90bb10a2e0ab70b2c0b320a2e0ab70d1f0bb10a2e0ab70b2c0b320a2e0ab70cb90bb10a2e0ab70b2c0b320a2e0ab70e1a0bb10a2e0ab70b2c0b320a2e0ab70cb90bb10a2e0ab70b2c0b320a2e0ab70d1f0bb10a2e0ab70b2c0b320a2e0ab70cb90bb10a2e0ab70b2c0b320a2e0ab7093b09a4093809a70ab309a80f1309a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a810cf09a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a811d509a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a8107d09a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a80f1309a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a810ce09a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a8117b09a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a8101109a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a80f1309a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a810cf09a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a811d409a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a8107d09a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a80f1309a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a810ce09a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80ab309a8110e09a80ab309a80c2a09a80ab309a80cc109a80ab309a80e1509a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec909a80ab309a80ec709a80ab309a80c2a09a80ab309a80cc109a80ab309a8101109a80ab309a80d1709a80ab309a80c2a09a80ab309a80cc109a80ab309a80ec409a80a2d0bb50a370ab00a2d0d1d0a370ab00a2d0bb50a370ab00a2d0cc50a370ab00a2d0bb50a370ab00a2d0d1c0a370ab00a2d0bb50a370ab00a2d0cc50a370ab009ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0e1809ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0ecb09ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0f1609ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0ec209ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0e1809ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0ecb09ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0fd309ab0ab409ab0bbf09ab0ab409ab0c2109ab0ab409ab0bbf09ab0ab409ab0ec209ab0ab409ab0bbf0a3009ac0a2b09ac0aaa09500b2309500aaa09500b25095009750a3309750bba09750a3309750b2909af0b2709af0b2809af0e0f09af0bbe09af0b2709af0b2809af0d2609af0bbe09af0b2709af0b2809af0fcc09af0bbe09af0b2709af0b2809af0d2009af0bbe09af0b2709af0b2809af0fd109af0bbe09af0b2709af0b2809af0d2609af0bbe09af0b2709af0b2809af0ecd09af0bbe09af0b2709af0b2809af0d2009af0bbe09af0b2709af0b2809af0e0f09af0bbe09af0b2709af0b2809af0d2609af0bbe09af0b2709af0b2809af0fc609af0bbe09af0b2709af0b2809af0d2009af0bbe09af0b2709af0b2809af0fd009af0bbe09af0b2709af0b2809af0d2609af0bbe09af0b2709af0b2809af0ecd09af0bbe09af0b2709af0b2809af0d2009af0bbe094009ae0cc00a2f0a810bb80bbb0a2f0a810ec30c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810f140c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810ec30c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a8110d70c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810ec30c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810f140c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810ec30c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a8110d60c1e0a2f0a810bb80bbb0a2f0a810c240cc00a2f0a810bb80bbb0a2f0a810dca0c1e0a2f0a810bb80bbb0a2f0a810c2409310ab209310b3409310ab209310d2209310ab209310b3409310ab209310cbc09310ab209310b3409310ab209310ec809310ab209310b3409310ab209310cbc09310ab209310b3409310ab209310d2209310ab209310b3409310ab209310cbc09310ab209310b3409310ab209310e1909310ab209310b3409310ab209310cbc0ab609360abd0936 >>> (16*j)) &&& 65535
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000000000080100000000000000000000000000,0x2a827f440000000000000000000000000) :=
 (br 99 (br 141 (br 130 (k 9 14 0xe073d5ba78b6da7e170bc10f9c0e7b74db6d2f27c36fb03c2d6cbc46db9fbc8205adc12d894b04f6db4bc0e0b0bdb4b1b46c382759871617b65fdf24821bc945b6f829675473d93112f0e696e3f13112f0c0e2520dec98c16fce5b832b696cfde05c186e185d7bca0eddf9be0dfbd4a0f697ab1e5263c978241c67ab791622c4fc1d7e6914f480a03b20901554496e6703b722a8db87a0cd209ce70e33af90496cfed5f0c6d679f96e7b9a1eaf1dfb3c272b5f15a3824bf6edc6d7900d27b27b7141d53b8bbda902527eedbbf04948a7da157db43f7ff0be576e7f21a7c13a1a7d8148261d89f858ac2de4567491d5cf856cb8e20d91ba22e3c2e2fab1d6159e613ff70be2f9f99f6ffc7f5f24b92dd5c717c93727f30abefb7f4ef097f4100ddefe8500db4f77782ac11aa8c2ac4e83b11b49cac640268dd2419dd5c7cf827dbc77b9f90627bfc7b999360935dea628ff24610dd9255fe1f60986dd9c93fdd5589fddc45fe5edd3) (k 10 19 0x5d8ca8c4aa513f782e82bff45132c7823bb7e95599dbe3bf2d36944a4127c07ca6fd84d26a98f3e23e70e5c3ff3ca0fd624b12d9ec8dfb298af2f6d8408daac23f61c129c4de7b9c50e903b127b0ea633c58fb03b3d815372261963ed59ec0eefd4c9ed811a2ac53fe32e9c19fce9a61702244ec7fbed882efb65d0079e5c7042e5466c56022fffb63bc7cbfccb68ea27fec3681d83c1779048d4559ec2f6c6e045e71d22572ce32c49503172cfde450b184272f6c0842f7e78fc2eda17d636f98be42b2fbe2ff4b07ec255f1c678334f1c3633c18bdb12042b012bde5b6d4113857957c4609f2db1131157b7d844c455ed3710df273371397fe5b2f8078dad97a73403bbf38e7b4fdbcce197cf69f8b7ecabbc9cf63db9cd20e39ed0fedc152985bc32a945e715ef567791e2bcb4d8e2b173bed8850eb7b7dff2f0fcfe7fd384a7f6c3fdbab0d58e7e3fc19fcbdbcf1c7f88c8f6cffd91ef6ef13738fe3a88bfbee2db796e43272d90c09de82ac6d1643fa1eead6fbc1fdd8736c9cf756de5e166d87e2cb1cefa0044e7431de37565e0bfdcb2157f2f6c159b996ce7162a94a44fe016691fd2c5bfa12c86836c7f1397dcdf16aa7bbe9de12960b2f7200bfa58cb449f53f45e5c47e9df46e8b8455ff05953bcb7f6985e7f00a779df24df0277a0ab10fe80c3495d845eeadbc52bdd5856df797fbad50e36ff8b7ffe86f5602fefa5b2bef4b1f67c5f0fab2394d457f98be1f3f0dc3e2c221f5b4f8b71f98be1f3f07d76fa2dfbf10cf721ab9a7392906461703f95dc01d8bc8ef6712a671036cca2feffce620cadf30a648bb219798818cf9507cd848252ab0b8ccf9b23c09a6de1bedfbc124f9384fde2daf89f836f4f38b6de5e218064f80cb8dc82bf9c5f2997e08bfdf6ff5746122d2869f3c1c719f9a0fdc168a9f8f23c366d1706532e012b92295eead3e6e3df98fbeaadc13a78f14edc9f008bcf07bbbf222c79b46fbe017dce0b05ed30950dc6c5bc7c53623abeeaff8458ffe52a3cae20f05f5786e7babfe7ba37fa093fc181dddca0a818fc67ca2c2e363f0becd294df5c4179e39a75bc7a92cbf8be7717a6532f977eb886c022ca65c56bf9e082e7fef127f5f2cab06e0c5c08aa677f2f4ed9f4be7d22ff3706f62595b5f90611372fff56184d86c5ed837d3b3cfecf95581799bd4da4307fb6285d64678ea24297ed0e11cfc0ec1e7cea1cc397ed9213a2914b3d4d81e92b0a188c1917e3f80a25eb3e0411d5e6e67809802f2f773d4d830e78abb6dc039c38be1b2a9e81c06de2ff02ec22293eddbf27d9c94367ca1628ab359ffd34f)) (br 132 (br 130 (k 8 12 0xacbdf4fa4a2a8e49aef2afbeff81c3d897565e08f3d1cbfd2d8eaaaff19ff504fbfd3edc677b4d56673dac80621fb2a4173cd16fd8dfbff8ae379d8f53c382bf65e3b96fdfd15808b7efe929052f88c772a6e1b87779415b43cbe5bfbeff82ab11d503104a9051bfbb83d8e3bc13cfb4f3f09dfc012e49fb1d25c03ee3bfa12fd84e1fbb8865c6617094ee2f1c576f03e7033558f03754478184a3f77177b828c362191fe87563d357460fc9fa48ef60c89425ddd7540ccd1ab1c6661e8f7b52043d81e4e4764a67aaff4f9f) (k 10 17 0x1fddfd0a73e570ffd3c560e27a3cbbb2f02b281da7533e04ca82793e907d913293ce658c7c709f186239afee53f0793d4f1f3a2789f027f4fca5bf593e7f1fe575f311f4fcfa4ffe2a1583cc27cf83965efa71d13cfcd38e89e7fe0507cfa7f947d02f703a7d3e0bb804ac6b1acd959f8374f0e13ff8747742ee7e3a889f8e7f0e0475d5e66359de3f07fe3ff33f871f810fcee51ee7e7bff1073e2b022bf71d754f71f8ebbc10df5fb4613d18469efa044f29a3013d9194f37cd3b9e79a067c4f04fd74fce8c394f27f3810e25a7c9bee097e832bf13f341f381567117ecea69e0baa49b07e8275de132ee30d3ddf8dea62941fb1e33a98cc4f35f593e4f828ce88d1c9f11eb80a78707c03bbaca6505e8e0a67cc118953c38d6386cf1d3ceb913cd513f991e4b23e7c6f4f359d5f8254f732bec724fd30b75fa9f5ab096ac1cd3857a9c7079f027d039c38e9e7d47ef89e1f5f84f8f4cee79720c3e589ee0208ff359d771add63a025c1d3f7b804221f3aee1adc9f6997cf0fe6c25ab2f260fd58fa4e013d79624c4fcef0fffdcfa651b0131523fc778ff3bfcf810d62b83b9fe44fa6b2e77d8ca418f088e7bfdff3e91e2a0dbdc7f9f29ee23eff8d7e77f9f020bfd07ff5ac1ffe779db2dd6c1c567d2505fcc3d3dfd3f6b0ba7e20a316ecc5f979b886e8ff45896f984403ed9f88ce43fbffee0feb872bb1c1eb2c7710463fd07cbb2237eff9ed9c7a08e3e7711cfbef11c7f77f5ace8fe2ae19299e7a9a1cbf8ff3c1473de596ec3fe53cc1488fad553ccd86c3e3f0fc3fcc4ec7a3e3ff67d2e9f5ac52ebff1ce9051e84ae408b87b112b937c547ad75c25fe1d3f68a59f2c8f96c234cc27c99ab667c9f27967f878e01c760a78cbee1c8723fc1f119f589ee1f062c3c2254fc4f13fdc4f1f13df4ff3c5b3627a4cb76e3e13c574e793f5f853a7149f8739c3f4f1f0ffdc3f9e8de3c3b948c77710ce22bfc9a3f066790e9e1b0668caf667c7167fe27bf9f9fc39d61bcb3fcc49f15d3c543845efa713fc43d4f83a79b13d8790518a9fbb81802797dd655c5482371d0dacbdd1c9a079738ac77e51644323363ff978862f8eae83f47433706f28832236744337fff4cf276417f250e119b9742b050c571050e3913a00505ca7d7929fe7d5d26be84aef04da781b84e57709eeab2a313df51e6713d074c4f41ff8e33a30322575b27899a33f003cb9df47aa9890d3cd8bb754acca6cfe7f75608bf6eccff30adf4941b8a96c250e019bcb9c3f094df17dfe7f298faa496e4faba6cfe1d3f6f5)) (br 138 (br 133 (k 8 13 0x5ff8f797f404df5329b3810964d2eb029be3311926cb2ebe38aa01f9efa506ffe9f4df939437a9c72989464a53092bfbe47a7f608b16ecffc822aff0b88f3bafff8efee305caf0b88f2ea42e6c2fe717ff86cfe3bfa06f1306e5f1657e9c898bf163e368c4765f0147beff35efa270109ffe7ca6733a99708fd394b2a27af14cd1607ea46edd5c1727cfcecf5) (k 10 19 0xe677862dc4fdefaba2c9ce377874034b7f197877fba4edded54db3d558239ec10226f556077621ce31c9d3d1b813629a71007dd8c824b3bf2151c9d63d88dddcf3786acbc3d8ec782399d05304ec72e10669b977afd43194ea0af5ca73b1ae13ae91d8dd5582b8dee12fdd742bc7f7759ee8ee63fea6ff4943ac6430e448738fbd74c6714d095bfa9d594eb647b67e373deac09296c85dce3048b9d1cf50216e7b178c1f8e9d7dbe38f4a164e87e0b3bdbe38f0420c7b711f1a99d2e21e7235e3f2ddbc3fa5b204b26fd7e873b3d482ea2e747d838c16f1fee30e4b9d164ef55663095c825723ac6d078eb6558eb30c12eb3b3ab90e6f5c31b7a18735cb3de1c378fcb222b33d977274efea5bac966382a4567de35d0545791ed79cacaff18b394e4eab1ce6187f6e1fa915bacdc22b22e74df02da0f07e2c83ef5e0f5363b01fd8a7272a7b0138e4782a5b20b7b5287a8f25a1e7b2ee71812f9239049f6081cbf682e05de09447dfb104a8d998ce5d5d71d28c47d397fa2b0fc3ff654bfdc46b2df03b9164f46d32dde3fd822997ed53e8fbcf394d9cbfb3967b19dcd70e5ceb588a6596e3fb7ac17cab98ac5b45c1b9d6658fe62b10ef46cb9dc4b7fbb4ce5e38ae37388426540f1fcc5624287a4bfae3b45bfd20c4db70758c797cf0a85bd7045172cd8f26bbcacc30f43d4b77b90130b97d62268907ad4e7e8f4d58c1458d704ae48e99c30db2daf3d32cd026bd1fbf3f332c2a8bcc48f869170e45f99de247245e628691710773ba11f7a3b05f990a1f383dae07ef7249fd37e0af31174191cfc2726ab2695932690d2cb47ef8a0f30c8a00eaeec98e45798e3dece77953bdc890466a39343c7ac7dfb8aa6b3397087ee41cb3dc7f9e20c5f2f988f8053df5e14bdd5a9cd20e5c7087a9c4ccb2f1dfd0d7b2dafdc37194fedf48f9e683f7747b3872233beebc3bb759f2ce2377e9ed1f3cd89e51c799a085289c73e9f8f7f7dcfaa0fd79f4f76e9f608bf73cf96049dc139600f1bbb84e7ef0ee4e83e2a89467f7b9f719edb24e6daaa67b68f9b12d14a4b913172262ed512df2573d0e76c90480f79b0f47745ef259290ecdd3dca91cde200330ce79fb87158e539248940ec25e660e5e3cca3bf5e2323e59b1303b93dc373f01ddc7c94f70a97e3e6c0104ca40e8f155fa391dde03ccbe70b7cf2fc71e66d52e651df4e672f1ccf38c7f736904a799dcffef50b85ecfec4b0f49296ea9dc5fa39715b863f09daf77c9fb38623bb9f8efa60bc75fb71ddaf77c9c77f492374184b551b87a4b755621f838dddc2f2591f6e0e5c83025de4b755620af92ee15e5e29240908a5baab1057c348fc6eef9e3bd9c88cf052701c4b94e1ea6bbd9c8ebc429f83d7f6543d7d38bec91b8e8fb5c0e4507589b8e26c22389e849b58c97541f839bbb82f1d5b81db3838a552f78e7147e78ea80f8a5c3d4930f4b671e59c1b9f92a4915c33dae0723b08f311703bbbbf67f79c3155c64c8ed79ffdf6e71ff)) (br 144 (k 10 16 0x45248b2784d7fe24f13df4a5cb9e5c565d814924a30089135971c579f5de23e69672e3c92e08c331d5c10aba7658048ff51f763ec745ca4720c55f9ef474a2e7c3f0f8279f87ffbb8ef140ae3c252ca73e478ad66471fec1176055cadc4579cbc58099cf8ccd39e22880ffc735c52045249a3186efe3a7be8bf20dd672179e48373029e35fd8e8b96053cbaf07147dc2632ca4af778e5147cf8f2e743e55a58360e5efa0125abab921279a1893ccd9cc01303ce4874f002fb04578f929e1792d589a9e05c7fd5d3a3e9bf12c4a7d4f5513caf2438b25e12a5ab370e66d140c4f3f0934de6863a8a7127b02c71f799014254cd8548ec6fc6294ce9c59d5d711494ba73458988aee12d4f32205f9b95250caec994f25217de4a4e86ad98a5e3c4d7790649ded5b21121db3ecc713cfcee1b0da79949f9c0cf920dcce75c24a89b268b1e01e72e1fff51070f295182ff341c7fa712b338727f3d144ff111e77d17d649297e85e094652d591c3667575c732ace1fff50bc8c475735c905eee7f88ae6be635c7ce3fa1dd706d5576d7f4e8735c8500d48326cfc249fc2873a9d344fe17c28e7a9b0b9d2bcf925fc494fd117d70fcc1f03c61bac0e3fea230cd93f643f444fe5592f9e012e5bae9aa94c667c0949cd78664d70d7d7251bff0e157f8e7965cec74fda70cba0ea35911f06e55872ac473ffa4a4796558acbc2e565dfa86479640e171e5e474782e97e8a35c5e1476feb92dc83f0b39a5faac1907379223ccb4917a523e3bfa36e5bbcdb44ae924a2b9f5b63e5a8c1473e4135f242b93973eb923c772c5b6388fc35bd7927452a3d5d060ca547abd129be819a724777d128325c0c79f389e4429481d710dd2cf1ddb54c73f13e049f1713d7288130fe0a41af243a7e3) (br 135 (k 10 19 0x28ed36fb8f7da51c67e2339359b46bbb3bdcff36ba8c7251a588f05d7e9d079415dfc7a9ac00eceb94e6b80928ef4dea83252c58967f2a1ff6ba9fa2a78743a5e12a58da7471f925c5ffde258053c47be497147e3bfe68678e73033bb77ea7e35aecdbfcefd5504b5dde1afae4a15effe3eed0136fb99e7e3ff7a69fc9629b1c9acca77782377f7f9d1940494d62c7fda67fb99e7e410828ce6b9952e49acda0f6bbbdcaeff9d1ca39ac3d3dd8c5f2acb1e487f1effe1df94e6b2a7296084eba6a7c50a9c9ac3ae5ae026b11fd5064a58bd887fda9e67fb8d639653997bc73dbf7f9d3a874a7ed13c828ff7af3269fc19f5fb9e7e259de2f6b16ab83b0fbb53cffee13f689bf7a9b4d9f86bdc47ffcf43aff3d4b07a4f1d5d67a0505ff343afddd7ff7c5339defad67d12f63245899eec9a71ef8a3cbdc231cef39fdbb3ebbdcedfe7425811d52e48b66602a964f9d8545e3334f3d0223fab18c68771c171ea56f1181009bd2e4873ce7a0bbd9187a5729ceaa522b9c79d4eb9457de0a157b8e9d599d5f37f9ec4deba733c8f8c2977ea7e1e49b1e1fb3c7ebcfea18250be55922f58e9af1f87f7675b326b8044a670f3764b5c02ae8f08fb875d61d0bf58f10f89d51c073e507f8cd3f5997aa31af8aabc8333ebc0959a7b1178b3e53ad1915ed9c2bf1ea73f7bb3ab1a3833ab3ceaf78ae657bff88fc647a97a8efc652f503b26bbd18ea8f93643bff9d14494252a36335dfffae54b1dcf7f60b758f3189a2dcecc16b38fb2277f239c2f791f351877ffca736ba85fc9d64e52f3f82f9fa72898e39f87fda779fd563e883f75d180073c7d397eb1648d7e2b23d19340e732a3d2608473fe933dd928b09e0627cd2c8589fcc00ebd90075d3fe75e5d9f4664b3ea7afc23d7974ef6667d133bb00f5e528d7d5e05f669749fa715d1905dd1e27a6e5e79c52cf1f5769e52aba3773fea116be7836d5458f3e87a6a8fc0a7e39f0eb75632f920eb6452c7ee497964579e7fbc23e71d6b03bd729d51accf8e41497a09d11e3f61df1bad9107180639a3efea564847f29f0abf53928c745d676097acfec4f94fdda7d70bc54f9c7bbad71b5eeeb5f39295e4875ee111ddb4e85d9fae5230a71917a959a293ab1c19ee48f717ea29c657bff87) (k 10 17 0xa971b2689b9f9ab00c8f1f17a87d2949c5aefb89e3383ee4555f5da0e4b97c46861592ac2fa4ab14b257458241579f60cf3c5617de7fc789286563fa195a94e170aacc927e0ec5d2bb7531414bee8ab24ff678adfd49fe30b98c0863a28d9559ac6b307958d71dfd3e44f644536b2679fb2f2ff3a0244e3e72abfe747ca32484928579cb8b11dfd27812ff961da28f188ec6ffe8272bce091395ffca4f1bcfb4aae568facf80b027cab06f99662ffea012e82fc7c53af3ffee2b27847afcb935f5245a66450b3f1c3022e7d5d3eabf915964b2ef1422b22ff33bf5fe741fbb8b82ff39723f6577f8a2b15fc8b2ea8446ddfff52488d9558ac7e04b1d5a67f45cf82cb723c527d140c8bec9f0555db8eac52e013e918aab171e23db8fc2b14158ab10fc0dec1f57f1e8f6e4780f8a5c59922d487e8a27824ea622b1158917d8d508dab3e012bb723e297cf38a8bdc922c024f85c911abb7056493ffc2aacfe719256a59e7e0afb269fd971e3c7f2b2a7f379e12a98aef8cfa7d6b2289ad8e57d3bfc251181fe3792bb12489465599e51770ea951be9fcae743f17967f6c105a29583657f272a68c5623bbc0c4d578e22797bfdc523dc44791f1edd597008ee24f2ae7107c254d2f9ce35d1e0363eee71154797d8dbab1355dc4dc5ebfc9267a78ea802548c03dc9700c91ca9a7ff017a31e8e434b1c86a9cd1fb24550080f2ffd58ef23394b0ad2d74795700cef1ee226bbd5ca9068e8ce7d83687a095d1ddd3ffc508f21aeabc90a64a78711ce52c019e55f6249a51f34bdff432d1a5ae8bc63595c0fbbf79066ff19e3a589601e77ff6e7d20bbd1d2c24fb4b5d196e5ac582a2f920597b583d6b23c94f0e0722cad2cd63bfdd1fffb1de9bff898d4c5392724a7ba0c3d8ffd3e2ed1f64ba47532e89450d952c63a267e9d5c0ba31ff5588f962bf65bc78da47e38e49fb219799457f94696ba7497449da2efb2f4124a0c8f57f6712969d473c0f49c2792de74d324d78e5d3cda166d2f36c101df49e18b909e77878f9cbf2ed615fd91e6f19132b9b0e76247c99b1b7c623f1a3c5772bb2c6ab3c7c1e84d981313ca5d9c9adde3ed3d99fa70ee9e6058e7bae6b0d5f6cf23b2ea4c78f2ffce9af5bb396f255c047b2fbb804d7c24bff14aac178f1bf273aa188f57c663532f04d89ac7f37e026b43077178f35afc18efe8eb2474a69a4775ce67d72e3bd7e3a81ce368bfc90fff10df4a6b7f3e6b8066b3fb007d42c16ea018f43fb760b7505fb3a9045fd05a2ba9d5ef5ff228c7057f31f69764284b1d58b0ae380fae700d1c4747bbf502bd89631e261fda750ae6b691ebb1c9af6fa092ec7e797ff942488c77f77077832452afa9ffc6536c44e749285da5a22294e3bbffda23d973cf65707cf833d91f9f445da4b781d9eb87cf0d7ff84e55ea2334e3974f9feb)))))) (br 96 (br 141 (br 121 (k 9 16 0xf73a5d63f8087057a19f2681c04667f2f1aa2f0aad53d42d584f7771a23a9412ef486c29f272f4475f9f42a654b3243608fb87fe5c9f758365c7f2f1fde281a447104ff804dc1bf117d2ca51332ea103640d6129d91b8baa64202592749e6867308ef845dc7335226e096e2b1b72ccc26eaf3099a580b8ded956159b89a4426c98f40f5e97fe0f5c7f833a76628372b6a4d020ee4b1ede85caafa126b3d39fea1aa10d50844334fa93e8a0669a7a0cd304739aa7d095270bc3d2733d3098874543d27509699088545d45fa8d098b7936777e35302838cc1aeb3b85e1c77ed3ec488bf0184e5fbb86ef8efc33f7abc365981bd9a71a17909d746f4648e09c86b35ebb86f50337b44066f5664c254b6742beac2fab09da9a9c4e1c5f17cf6296e56598aa6c3a2fb8be3d0cc4be1fdd1364c7b148ff20ba81ff82f9e8738c5420b908ce997a360bd17dd055427a1cb33aaad3305c66ff6e7b52a6d64e3) (br 97 (k 9 16 0x490b1702ffa306b1cb8ffcc37eed82a456c6b08365b472e1e9a812474e34a88c32170626e29f64422b6490d5c3c124e44b950444ff16b435e6039108ab231600f731abf3e83116d7ff648b6bf6757f2135664458965c2eba0b8d67b2f049df4d6d950ac35181a1cb893f64eeadda927f6d84122b666342607ad50130e45df84d2327f45fff72af353d96aaf352a0657a1d081ad42fc06a5d66721821c2d07a4f27d86db0dc93ecb7062c24c09c96a0742cc684c2bb707ab40267a85578707ab5578b0582e8a6b577e0685b6feec61e2ad46a4e2ec3ad2e5b8128f6ede0b418988685d99be5b8e1a5dac90397a5d973a4446b5423311c592634bd0185b544cc3d37c75b23b5187ada9126d55f80edcb8064924dd95c99267bec2b791e925a9bfd06f0a1ba0c8429712ed510e5afc0b2898559b908195782dbc0304c179361ed4246e9f1926562d7d31b78b3ff33f9fcffcd0c4316e7b67ba9a2c29b60269a5345bdf970c244df16157ff71fc8857ffdf2823fc2affee05efe39221804ff8b10d276cbb547933b78a592fe08c9436a0265a1e4136a5da4b78b24cde191e4de1c0a9994b592acdcce6323d90324a749370dd0da99dcc111931c96aacb36d0f5) (br 101 (k 9 15 0x445ad134976cb624cd222fdc6f85cbe559cfeb4581997af696d42c0e6a2974924ae1e27fe6596c1c2f95178796e4e9f82296f96ca97c62d8be1e4b187ffb7054b8bffc5fbc719c0304f4a3647f8b62e55bf3e2c072dcd854b45ad971181cb88cb72f8f33488b08eb7e9a45d36fffbc18563c8f3ec3fb82ed51cfb0bf5f24806be7ff76eac309db8bf5f37c98663f9b9ffdde438be822f3f8c08c9845e7f8579ca5feb44623bd9f17c491d7057e4daa24f5856f367ef18ba219c3a7c0bac47e620f28dc69451fda31ee8cb4b81a2e4d5bfb5881a0403ef061ec8ac817bc7b60fe576fee886e03a7d3113ebe0e87ecbd232f1f1b0861370d2686f1c6f1a44bb151b971492ec90a49911679924ba594837e5b92dca9b540d225280a8e6e1ea4c96bf7ad47f2e0d1ca580fb8936a94cb97ecdb3dd6439b3945bc71be691c636f9a6ad59228db9bc8ee4b8b49a73fe0c2abd636df897014172abbfe49b3c15f16651729c186702de6e1cf39299e0afcff5) (br 85 (k 10 15 0x24a88e55a9455808b1dc376c0e830903a7ccf6e39728994482e3312994492617199579284fce7033bb6719cbc70b892a2dbbf045dc136f4e3ca8914544afff16b4512524915dce68ff855ec24cfa33e04e70b944251ff37eb2092741d9fd04df2e970b4ba0b3177e4907bf19cb16a903a9952e3305da8ae782cd469d330648c0f24d9eca9704e36e96f538229ea70ae1e1a9527ff06284cbf262d19984c5aa77669cbede066be1b831bab0316eefc925d9719c70b4128dcbb5bb1064b797a77579e15bfbc8f2b45c7028936ae79dfafdd1386b3116dcb81ba709cb4b7939edea64906edd22c9f920c1a8abe4053723fc4e30559c582dbcf6c6d54ccec6a7045319b3c2b9445c6219945ad95532e6305c674e0c73382f6f242ace048a09ca8b059299cbad53120deb4ac5a98430e560cd9ef66f1d12d96cb88c2a8b246e452f9e01470915a384a3114f4bade52984857ee8affff70ce067cfe19b5045ee360641a3f3107391d9e5fffec19c8cf99cd817b8d465311da952d2e3d8100de9ec735a5ca87bc1f3a6111b7bffb6049384e5d8951ba5a85f03a647418f68fac1a86ac0d832f8dccf2ffbff8d843c82e4c09c3017100bcab2c966d892d9a716de3ffba2aa499d6891756c2dbc1e8ce98b4fed43593ee924b5bc5b5a245b5d1ed32132e3993efe3489be2c30de85e318dbeac19d334ffec822d4d3b78b5fc4819ae8333da65c6a69dbcbd2cff6f813f8b3a78a246fd937f1ab9224c58685d6431bd02f144808055ff045ef26545a09012bb3bf95aa55e496f0082dbcd76fc14c94314a5c05338080558de03764a0133b7891e42c40997a213d3c982bbdd3bcc050f757cc17ab1dfd38babc1e8262a5eab6bfcdc5918b18a8277c1553fcd3b2cee1dface5b4e498265c3d1a7fef26a7498ccd38917147722970c73c04cb63d3c84e9c68a6864d3fc15f5417a74b2af0ab55319f35f033e60ddfc884a23ee0dc6ac67531522532ec73e0a894a6bbee29bfe72f6ccaf7195c4f2073bfb1824227f4b061896099098df9ca98ca53b2f7c5c1f5) (k 10 16 0xba0c20f3e09e9d42c6c41f5cb3aa88d60f1f11744e174a98427ead433fa8a97a637eec2cc654166797eab449ec04b47bdb16971cd7c66c20bebf0bfef86b404c3c9f633aeead19907d8c6b4bb7c713b54e630c3eec6ac61026527ed866b7867b0b6a238cc617905fb7ee13e382df0663751e8ea19a0db80c2db71d7427edf3c07b765f313fce3bdf9cd446f30f066076e3acb8df6f9c71749f10d7597cfaaf85bb2fdcf78f6c5bae85f2fa81cb71cb703c7074c0cad3aa8b5533df8c76eb60662b83c39f0b5f00945a9b96e6a55e6a2e0f884fa3755db523d30a96ecc8edeb41a8e414ff57bf0b1ea8e1a013775956d6bf8b83035a81ad4de0b03cccea011637f33ca0385b8149f07cfeb37154c2070b03b05b86b49f0b02be13f6e4e27c9cbb4663e96a341e156bfcb700d26375e1e179fe19bd696c2cd40fb1208970d86d66d96c6c5fad84b623db2ab4b259e2738e2bcbea65b3c79031c51e4ed84c7d53d55f85a2ebe9dfb0aba638de2e5a47eb030e4ec17cfe2cb6b8d0e7085065fc998dbc4ee885fcdfb54833bf67e3e185f9bcb8a9d3ba5d6aa0c663ab55062b01252af20f87fc1c3bdb3d44fbade8332f8d0e580afd8be3a21be32d5eb014ea6f18c6568bd0bea6141ab0de63192e2b2c8af18cf59233b70064cd40cab25157a0d580c13860220f2eaf35fe4980cc7968738eac0a250e4b934c9fe6342758ff1d07ee0d61338b4652456836e20ff90e582c6f5ca5124fa82fe3b5084d69737cc2290bb549f56a8061a842b8e6b06331ee04b5ac756a85b6e1a4267530a8b3f0f4ef206ab09f2a27f1ab31c96f1fe4cde152fcad24660595a48cedda893ce30cec0c72028662fc559c254156152df1c96f18e02894bd184ab7cacc72466d459bd6f812af351ac052771fff5061276a3aa09871ab184098e48c6effe0c0d75b0854c2b3d42fda7b6355a79f09367de976a41b4ecb74c5c6857c1a5bf711ec8bdb2acb27f3df3c6b9cbdb05f2ebf679fea2496e130334192de0dc646afebe4192ac69ed8df5f9f126f45f976a87184e319538be376bd5586bd649578b8e648dcbffc5f14b))))) (br 132 (br 130 (k 9 15 0x6ae9a1b85d0cbcc1a47ca6bbaf4aac885ca58becf17c6fd027fd930873d31089fe70cde4111d9e5ded0fe88404de421cf0487fc429a6c5448f860cfe8defa8696aedc233706ff4158ef94b5d06ea5b3138dd2a9c5eab952f591c43ee88466f37f8cf026dd37d91daec6ff3674885294b1785ff4dceb4d2586ff57472269b8d3e9544dbb1537f7fd0c7d5fb3c2f67973a4684b2ee421bd12cbdb803345e1bfd10c7387a5fb56d47b024d561655805750fe8a55d16726ce17cf2c8bd0c8e724aad2c0d552f43508845e4b7d4d3519eafeaa6dbfbff6c026c559ecf6ac476f784ce92eba2b37fa0de8815487e7869dfab9c41f6599bfd107d9f243551bcdfe748273d10f13fd82370d86de4fb0436a26ffd3c384a7b178219c4b79089c222113bbf5084d885dff8de026116f9aa2025332e424fd31d8d393904dd208039c96afac0a756439a064b954849ef4427481882be423410fa5bc41124e5b9bec891c0a7bd030bb7ad38d055e636d7bee94a834276e94a4d28a5c83b1a7770dc1a4097706625d103b7550bdb7824b422a94614a26ec109884d7f9370ce4e25754b8245ef33f9146f4cf7d370a83ed185f9afa10af97432179a6f866b891a9d70520bf55cdc190b85cd89fe401f61737eb086d3adc0ded4e7bb208f9ce215783ea9d221823320bff58060d23adfbdf333ea9809a8336f7a0663407a7154f645ab341741bda200dec09b4f9f) (br 122 (k 9 16 0x2b01dd3aa04a77c9f3aa8f981c06901bfd1786e9e8656044313f38de7f9bb873fc659f1ba30dd584a04c9a6ebb7a2fc5fbb8d3cd1d7a7094d0eb10435d41c26219355e7ddc35870d637fa4d352f432ed967faf986a8717535449dd026b1bd298390d226c3495e2c6014ebb8373af39fc0a4c383727cd0dca4ce8303f45e74534f1489e4ee89ba07e99cbc7f93299aeb433079bc75e7bb9fe71c88969f0713ed3adcd5885784c6f20a7125c79a0984258c6913e25faa4ea255e58cd77e12cdcbe4f8f9f7a33c4f04f384fd79e8932f373098be414fcff542935faae279afbd6f8cab1ff35aa6786ece4fd098113d4477e0057ab26531f9d904eefc7f9ab115db804c257d852fef5a827dec289eb10e26a1934434f1c34ec7a865e047f0e13cbd350c880e9eae27cd83cfdc3793e3abf17edfe61d4f88c44ab7dc0b0ec3a0721c98fe8cac092c46233e011a8079a18e644e8baa5056618ea39f1dd5bf37cb337c107a94e2c4bf37cbfe73ba3925896d63e57add9ff54412792c9415ca5ba59f17e52acfe49f2ad700a27be85dfa044fe21d4b4cc41e641dbf7cf0d569c9f1993896679f6f13c9fae27604bf98436a7bab08cfadcd04c25ab1f67e084fe5f55ac4113f9c96af2c0286bcabd4cc4b3e4567c2bcfb9dec127d748f58d) (br 138 (k 8 13 0x26ff25811fd3e07984dfe9f2581f6135dffb09f757db5417a6faa26fabec09b02f2a2bf57ac17a550c2f93eb7abcc3b9e5c398efef3cfd9076f45f8fa7562ee758e9df875621dbde61d13fd27702607d8ce57d620fd3a5c679fb31c7c9a74b1948fd431348884099bfe0902722371d8aa8ce204f2e79f074a1979af67fa2fd9d2dbc9dd173fc02f333d7a2c5cf38ca47fcd3a20b58ba74b58f79dd33e3dbb8dff8ec08a5fcbfad1fcd65e174b0bfd73d6342092df50c09c50558eb4d1a03e74d113ac17c99ea6c1f606fe45543ce2217f385fce7a9b079fff7) (k 10 16 0x7f0e040e26819f037a33ba740ca6df7f32bdcf9952c2eff2b9356937f81a79b04fe60413c869f03cc27779adf8fa7d8ee77562748c71ccd83907f88533848ce7c0d9007cc030e0257ee47135f4e8d886ca62597bbb80ffc2dc89d4b0ccca686446c9a067c0c0310ab86e831ac79bfc596a837031fe8431b03471af47ce067f980717b7a69d1fc86d41ccf3e0bdbd5c6f5dc73a442f7d7584beb6a9345eae0702eb03367f33cfd90ceaef4670e5ddb9b328f573a0ff35f3f7f68c5f806348d8bf4ee8bf33b7a6c0299e6c5f935d73ba38cf9fc96014e26e4ce8790ecdcf2ff4e7b1e4be130a10a7bee78fa053ee98e1c0cc5e85b301d933797e75f9f43a4f1995e0c873c9f1f40a94e13e4f031a7a63f30bf7d5a0bd6f585e7497507e81009b06e9e01fe167d29e3ef4f585e050c026da8045a75b5bf9784143023a728dfafe879fe7f3543373b333a093904b5d3d69e1c7f9a1ae70ac1270dcfe24271bce041b93c13777a0dd76cb9c08d51aaba6b412bd73e27fa50435ce5fb58bf3520c83affaae01978433ba0f4bc35e7fd4cdbbcc5ebe75e4995cdc839ffdbe21e572eb7fe47746fad13e6f76dd9a09e33ce7f358916a58ae9f049c4dd391df31ccf3b4ee657850bc5b9d7eee4d2ecb49cce1c0c5f8e18eee9c5897f079e6c724980dcc70e1a4b18f9cfa2d3ee0f6f268bdf6ed5f5e5ff59d2206e68f9360e1f323f2865e4b0446f28dfe86e099a3288de9af41a3f31bcf3e041b9f6f9f5c95c4783f46b2f26a5ebc19a0c208749b7c70e45e6b4cce666f9e719d2c433597afce805c4fe1c1eb3ff2097f3f746344b14d3c8cfa54af984d3774a79d6464d0a7cc89753fa50cfa4b56d4eb09cb43cb3928f7a53c386aa7d21aa9f4896ceafae7c03b5978bf67145373ad3504ae39e9a78a69e70e69c3cf3e410bb1da0f3fd3a12cd558383cf4a7827b55aa7faef42788fadaa27d3c2febf5447efcc2fd6919b0eb9f00dd6e7861e5d71f382f8e035f9df63ae7cd4eae7d17f3722ddf3a41d27221d461d74874afae3e710ce61c228f3e5a0bd66d506b3ed52209d3ed5738fd65417f33ac4fe96a00cbc6f4b3a259cd3c8e13d73ebf1a3ebdd5896389b4f5a01a7c964f890492c27c9f397fe053e99dc34f027865f95f3cf8bf4bf9199f49f3d16227a1162351f38aed627acae2bcfbec7626637067d572fcfb9c68d55ba5c10841a5faece5fa78860d82cff5e4ee797)))) (br 138 (br 133 (k 9 16 0x8e20fa474e78fec10fabecd831238265c8e36044762295e7fcaee39af8def72c2c72c1c47ceba32d7e02654fb9c2fa5b3faa0aa5b3b793804daa29158e53673be5f312448dc2a1c8ee09cd9e2ec7cf34b8d4e2d6f01a42d041e04e972c30285fe73c2ede8846fcddf98995e1af5ebd7f1ce619639f28d2f47c9710df49665cf7a4e1ba27bd0b1bd7bf1621397f99a2935ecf979d9ea3fb7c17927104dbff36097f21e98ec25b389714a5cf36109b770da6820ecbf6f1a086cf1d07d2109104db9bf6b44bbb1c1b8316e6d7e053d2c72e294bd52938136e6fd5026dc43cbf1dbc5eb3c79becae31627fb753259feb83583d4c5d1295297182195ea672e29dbcce2d2e8232e75315ea15ffcca500968eec0a7f220153f9ce823df94c07e6c8242a2eea172affce29cca294a948072e704d91dd3f886370ccca2b0601531bac7a8639237cb65290dd9cac716bf896ecd048b7121547704fe97260ac183328554add0269d9057c693ab050c9c59d4ff04839cfe17ea86090174806915fd422dbab8915d7c58a3fb17cffe3b11fd88eb12209363a858e78f4a365ca84b43679ef38f79c947bce24122f8b147f79ff837aadeb) (br 137 (k 10 15 0x47731f70571bb8e90539dcae30f493cee63efec43413dd2c5817b2dc56fc581ba0e1458027f43fbc60132f25ab8098970a23b1129efe8588b04eae5fed6ffdcd827f67b363b9701b9c899c08b0dba42ffb2a6bc6d2c36e92946dd2b4f656be304ecb8e24c9fd9c4f91282659a859bd70e25f3c2cd7ab9959e6c0e9327f79c2e5885a5fb8342cf771410dcbc1e9b8372e76e8e2839c5f354b27ebea9c4d4be0a75e9c60a19a73534fc4bf261c8084d98050ca13162422acc5a79308fe46b24d7ba9e9b9796e79014fa9df2241b045f4bb316e25073c1656296a6f5c74968d3df8cf9338a0af808a712d581bd4365795cbfee69c0842beae3569c0e53cecca706b29cdc3315a2ac0a6538d526cc4161af7433186c114e7b7bf3d009ee21e203c30be43c43606767ba33195084433b9ec4d6fc85acf3dafc999fa73d8b25ce4165adc65970dea2de4905d3ec775e391b8a64cbfef59f4fa9246725e44c54573700e716b406f9657b2c4c44caf15160aa595e29d6a4bf50a67b045f370b107a87dabcc300394de765e24de55c67cee9633b4b24cbe1081112b08e53cec6bc0927c312ceb16209819dfc896224a1a9b8864cbe24cbc096f4cf73fb81a44525c74e70373b933f2fb9de600be9afc8a82d18f71c226ce60271cb8cf131beb2cd2683107f22434e44f493f26e074310c4314e2922607e42e4334e04cdc8e716b4ca15e01e2bc94582588629caf550af1df2cdc77cb1333c9665370f92be3b009efe5bd071497ca67b9cbf512c4552296494a6e06900517e4dba63b05f4acb2919c864b226dd2b48e7720ca58e2c49c1a3b5fecae312c21c50b9163904585eddefc419229c178a458e41161ba0f885edfe63b06cdc21879271112e545f0dc94601258b18a45b71138a1ba5c70699e5f885c1bf9f64ec579f991cbee08a1a08452cc62597148864b035dd9eb1572bdd245693ba1a1f3ecd7f323ef94ecd) (k 10 16 0xb735108076b275ab1979148de5f8a4541b6fc759bedcd753ae8906789b74d5d82590974a086da0f14b52cab3719c08ae761bd69e8295a027a74cdd29c1b8cc569e863e9295b360a0efc9d202e274cd5a0c8cff2055f0c3a633d00a6ae80463032679560740e718fa4a66812a5c404f56ec4e24d5d01f19c568e66b2e2b5e4640e635e83811c55bc8e2acea3ac6064d0c21a97137c3b6649acf50241a4d7448ba7b38d2ba4a84f64430266182ab124d06eede048ec4d936f5df71bd5c6301a5bc0959d8238f5127d5bc213039ef33dcf616de05bdf5e5ff3b305b5e7bdeb7cdf592dc7347bc66c6be691af46a295b8c82a4cd5cf59bc92f0c71dd5480822b31b08f5979b9d42eb27405d9b7d26372f03ade3e38208847e4acbb9cea678e6e23f50899e39d23e3824a7b8a8b8bcc6630b9d8e176cf5521b95a944956372fe9058ce451cc62cd7a1e63a52f3dcce2fa8102eb26fd40d24fd979d2b70b8f8c22c62e17b2760a1fd2cd9e5519cef0c17e51705ca8bc87183d812fb275585efaba19626b3d41933b18ac72e671c9ea15a169645718acb8038c1e81f7831c2e8dc080275583a87835ccf431a1fb170e6ad2f16807e41b372cad3d421aa76fa9a6e0dd2fcdb2acca268d06e7898e63cecadea8606eb797b6665cdc6eb0558d74b4b810d9f6e57199e37f7831c2a5be30a9cffbf0adbdc4b50c3aa52e95c98b77cf726e3372f318ba431bfbbad080255f73dc5885bdc6b917037bd379c30dd9fafe60def457bf35ba3924c093d9eb24df06ec942f5727bbaa14a87d352b8cc6842a3bd558c610572d5f7de38cfd68574952c4256232f7d0581795136e82c92dd6f0578a9cef91626010962ecc2f6ee5e61cc4fac6f8910e739a9712f5965d14b8a2d9d71aa2c5cf5e0139ec42ff29396960b85b7904d7a594d4f3fb67a857b38e3d484dc8a24ea758b0401358e6724b785791d704a6fdaf51cf3a14b0379d9bd9f98046703cfe4d78d9a952f11d2ce925b5fbee7b8e5f4b84bd797e0735ce34722cac44b1bd482bd06b92f6e88c84125d046c4f524bc37deb7d2c9c37b3f521108cfee3483cbae752cc71072cbfd338dc52235903f2148be5b96f97f30faf98ece468a4bf59d6b))) (br 135 (br 120 (k 9 16 0x75118d71a1196d44812041712d67c45228e905172663516af7e1eda70267bf80a1d0babe4c34faf513dfc9874f5afc85c2e542f940135932182d1f538073a356636710d9f28a5ea2e54030f5e0eae80e76f35248098c93d5efcc6ce460b773f34099d8f4f93392ab1c59da9c94e27a176526a3561ea6b5fe027d58a1622ebd8d585bfc5b8dac91cc7a2c73f5511a9a75f65899fae10a32d18cf5360a3dfe4636b36ec020735e019db5f96b06baf1ac986dee0db5033bf90e88c59e8169311b57bf126d7e66ff08b4e7523e61e9e4c6de2c31c3b3a39c14de2e4cc6167b0046bdde890319da6c9b5169a847a90535165ea84ca55ebbf00f4f8c3c92f02fc0decb811033a5dcf9050f8e88e9ce2ef63dc9892061c22f6d719787aa5da67271888d4cb3a352488cfd28d149a8392654f3e39e72fc897ebf417a291289fcbc1eb58e5c178e099aeef55d117e34f) (br 148 (k 8 13 0xb42e9e329790a5f9be37de56906d3e522652146345a69f28a2061aee5121479e4d8a740728e7bb8bf711057fec15fff3cb89ab1092109b949ffc88cfca42125e2fb8f25233be872490f1afd2ff61121090a9d333e80f59912f1a20f4e2b0e8aee0712d9c6b5e0cae34ecfff9d089fae27d5003cacfbe924bdbc6a35cf19e99e9c34ffde5060c071a8d7b22b25e4513349f07599dc772e0efcb9de6e797a9f0bd353f261dd489e3af3a72687031bd3e4d6a1e7e87f7471847f2112508958295a474f34639211fc9eec665faae70a7145088e90ecef8f4e456b7916a9ff5c6a9a1726c1834b15ff8fe8734432cd8cae8fffc8f703dca99add78a7f9f2538e4978b) (br 92 (k 9 14 0x9dd471340ec9651cce22b3ed181c57566a2fd9e1cbfb9ee0c59f641df71bf0a67e5b2efc215df9ab65ee1d35078e9882ff723cfb4e4f877711b7c2f33a58f26ffa444b898f21dd2d3f13cb1dfa3acc17ebccbcf9457bf6457922bfc95de7538f33bf7e60713ed41c49cdd3e78ad7e2769f7d7df95c6fd54aef23e676fa5fccbf50bf6788e95beee21215df9050a2942bbf770bcdf1bc31b3fa067d1f6cd59bfd85243bbd032cfdb547737cee07a73a44d4adf3385f17fd80cdffd930f5596bf67bb8b8775207a79f0f277f1ccfb31e479cf2e276925e7c9e66fb6a354149d8efda7925e00e61a4c3bbdfa94ade7e91cc3d3fec7fa50bd581cd0f8c9f35e43414012b6fce230b8d488bef7f761a75a456255e6a46affcd0d60401fe1ac0fccec82807fcd389bc1c529d8d4df364c18b5ec6f324bc14cec4ad63188b880fe4f2089d6353fc52b360ecd4ae4a7eb8b) (k 10 16 0x3e951a152e3a8d17562384e318e14cf4c40237ade8934111ea17d3c86947fb8c38e27a15ae05f2b53deba5c517c2492157bffae2b9ac29d72a59f2925e2c3d1b1fe157f8b3fa4b524abae353dc77ea4a0b32b5929603f5248b2f1a83477d78a859762b8eb8f91df2f541cf3edd1d5a8ac12d648d62b012517b94a51d064a59f23d3198ce9af631724bcc6ea00f19dfa4147105211c4d7aea79210b53d19e08ca528298cf6495f50f50cfa593e4f89125a92558c796411b3fd6b8d45fb1909926167a5edd6f1a90a7c6a9e10cec5d254f8725a4f3d6a1ac73fa0c1afa582aea3dc8ff0a93fd43bff287b060cfe9f435c19625ceff1ce996328d65c183dfe65e7158fd7e8024150c0895e2c77f8b4049e21ff94e7a3fa1355708cae2ce85fde761bc090ab9efc8448c110e2e80a1f5fa5e05cabaa791c53d59c8e85296a96197fc54d4e9dac7a803160bca83075c0d33e5f5fa1d127dd9653d4fe3d005acf7fff26f8f79d8f75f24597d980ae58e057ab7af88443949f839d2c412c7f904830667cb20d7fa8ad3e86b9fc1af73f8b01c892ca7a9e8d40f0517e426499ee1cf6497b77988e4980f5fa071d1a96bea19d42d8e49780b898b84a2f8defc10fdd3a21ad23fc6a9e2317043fe5fdc11fe744f9710cbc5e509f83b08c07f9fce8d3ff1726753ac50bc58925efe75a86a5e63129d524bfe82f76a52c42380a6b17fa18eac66a5e170ebdc8ff0e353ad713c0cffc91422bb8bc7c617178b229be2c6f8b90782d1c2b15dc2bcfaa90173e2b4f0582f3b7c4fc7060c253e80cf93e01254b1a8060a7c7158b50c4107bb03928a44a8287f4015635e055d058a6bdaa78cede33a97c9283b91c704ae01ca8211733ba9d7cff51be77ea118b5513c2c2ae515e7ceff511f2fb971542ba502f7c601e1611d4be568d78dca744f65f734e822fa91cc133be510f03b068099732a3f9ea47f807ea15d911c7762ed5a78777b8d41c076f9ea3516e9c591197abdcb97a2e21e471ff0c6d6691e9750cbcdf88a566bd4564129430451d4c94b06a150f8e38e674d45887ebf4750395e3bb168d50f6518d77ea182dbe03b95f2445ebc47fb8e49782c17be639249f7017bfd404fdc5db52943e3319df9075eff2452ba29d0b793a88abe2d49ee14af8b15de4c6a4edd87729122622c63aaff82aacc6ea15431d5e55b505ff85ca96447ac54fb30afa8922cab53d4492257052c1629c6121df28c62324accaeea7a924ae0cf8eaf96f835eeebaf05926acd45adf7b87c724bc0b35077bf118d6ec8854c62af252ac162a913dc74522c295a464c4622d4f43dc99124ce8392615abd5e70b602aaf0b77cc68da8beabcd4395fcff6ecd)))) (br 105 (br 144 (k 8 13 0x7f8a23c52eb4653c94f323934879714770d56012f8445d7ad42f93c511311caaff8392ff3430b82e4e8635dec5162bd26a4f35767a802832fa48be5e6857a48be5f982b199396627e624812b9b6423830dd571c56822e148a7ffce7c584ce8a28d934bf0ef97cca22bd103cf0a56c52e658d3916e89fe186479932f899994dd22ae6926564e0322d5706445a5cd8d3fba86c227febce3b04eadd45f9445828c59d1a80674562c2fc35085c92846a5e33360bc181604161aafa8acd4bc176b1e68a596cf27e383a9f5fa39715ce8fb4aaf3e5b98143aeeac0e8e3) (k 10 17 0x16350b91d18b0f98e8e284997d250c92d4bf5fe0d3da3755a0afa8d0b1f2313aafcea223e48b5977385f8eff973a0b0ca032a352fff15889773c72e0d1ae940cc760c951f64c86cf94bf59f22b862edba7c5d17518028ce4012b4612ba8bb9ddd6627f2ea7e3b4c42f1086d7bfc51925d2f8786a5f0ecdffaf3f81b355f515cfc993e01fe4fae886942a20b8eaf3839bd0d9d1c8bfe5d2f4345b818fa7ddbfb7f744171d5d99ec5c8e5ea104f2e841bd64ca366acba0ac9a1d9263b9f190e8d7de868bf51c974a5fe7ba31a978e0eff2e97856061cab23f611ab15c99bcbd143c67f3dc466beab564f716db9b32da719e54d8a4a6f55a179d684ebea21a210ec5342e43c37d1445fecbe2e86759b19afa9e1d689469421d1eb5a4f0bc84ac9b7c6ac44e388934b8749fe6c7eb23934bf55ab27b3ad7cff5c17ea298f371c50b815e6159a5c2793fd64831d653fd7c8ec8d64529763b590349fcac9c62c23c9ff0bffe28ff1cb842de7f9a066859333f4f44375bc8f340c9f219b70674eb48e8d28cb298e1700727ee8f5842acde31cd1bf89eac51d7a68848dfcaf2e267f0bfffd5227f00f32f9e72e3791669a7a211cda523b2debc7d49249251bcd7af9acafa8b88349175ffe2e7c6b594f8929f5a2f8bfe57e1acbc8417d438a7ab4fc6191dac9645d6a7c2e178b57f39c759fbd1645d69d4845e7c2f29108bcd89ad3832936eb48e8abc670ce1e0f452c89a441e6691435a4d27269a72cfd79f764cc673ae598a42be2fb2abfe75dc92019a136f6282324584d168c16efd7f88a7f4917ee33ab19f9a29735e7259ff15e717d6c8fa03ce0d436785146d89c4b2df2475abcdf348ff55db9eceb5f20eb91c7717eb3628fa835d00edf5646e8aa356758ae6ff178c564f0581a8c925d7e2326be970bce9985f420a76b1f6dd7405b6299a35626f519fd4ee17af0ebc302579ecfc8429e108de92b90aede859ec526c96eba05f34af45182deecab10807a4936492499afaad3f19144daeace663eb4d5ffe749aae57e22133d754e38d7190a9f3ab0e9f71854fb8f4a726b38758d09e887a0a63b70ab1f1098b3caef414e478e6c935eceeb0560f1854b28ed310ac19373d9fad76f31b5e39958e633ff510543f5e42864d0df8dd5ba7527cf1ce3b5f9c157fea173a3f8afd0ab78b1bd371c1afcfc1)) (k 10 17 0x4924a7924bc3ba7cd109d7e8165e17a3108bfa4327a278ebf45e86f212a68d7f47d6b27fc802073d4d2f0bc47d7ea1e70bc2f6b12b43ae75e8b42ed4eaafe4820d1326b8b42e9aba35ebb240109e190402867a9204b397f96b2f338f25175ced6e9086822d599c3cb90a507ae76b2ff41048c78a174bc69ec0bf7903a39e1af0ccb5fa98a6865110fa489773c72e9e74f9158c8ae083d5a4d5d08274020e86bb24bc7543170cf67820666bede4c1667bddbbc8bf9d0e8abfa1d0eb901de42f51430ec19216e0f46cc439e1ee8d9935f73d9e08007e1e5e68bf9e38e25f077967a286ad3f18033b17acc64845c1df0d3b114ebaea7ae9a4edf4605279b0bb1994f3b27638af84f0c945f53fa745f3d8a70ebb8bce1d0b0d85a90ddd82df62fdd1485af8748e2e99eea663755dc98740cc6eaa47593e2ac63755604357b9b3d98d7d362846aa2e2c2ea4eecbd528a744fc82fd5ee37e5f533aa0a53b77bf1c6af2e97c0ad5f76e36eacb311fb82acc5a7c60bf3ea5e26856deaf11a9c902d8e8baaffd02d45d57c5d2fab24cbc0ae1f57a498cc745d57febc9265f5310a7efdc8e64c04bc2f1ca4cbe06e93aa9fa7a0bc76783a1d2fc717660b157ddb897c07dd1803ecf7443b1c5f1dd7e307bac1e5d03e4ca4bf5ce861b598689b140245938cc7d6f4ea5b8d8ea2e37717459d291c90be2f6747ee5987257bbaf4e8b83fc51759a3617fea6ff0ea19c97f9a2ffd2e0bc77504a2f1c2d9bfdd50cf42b9a0aa6217cfae33dbfe89e5ec3b03a9a18549f9e7a5b8ff94fe9f343bebc2e4778e88aa17b70a91ebf64e085c5f01fe1d1332fd47f8e17eb946bff8fe16eec60aa6b78569978e15e333c44c6ba5e8877113a60f1fc4e54f55cf5574bf5f918c5d257f1bd4cbc7058ba5c5dc744113aca32af976ba5faa19af059ef1d115bfa9c7195dc635f329d1a2e97eb0738b48a8e479382893678834fcff03bfcff033762a5c2eddbfea78ec2a589be4c7bc6066ecbe7db9d4c62e5f0dcfae570bac5d25d804deaf1dbb857feee113abbb58d836542a446a1d6f5d2ff21397a77ff073899f)))))) (br 132 (br 87 (br 133 (k 9 14 0x3257149719f5ddfd99c368e3f2bb8bd8d77ca1adbc84be07746a3834eab7836672723eeba3057ceef947b2e65531bd206bbff0be342ea683c7088d2e57ac2e1a05f4f9e33dd8a8d1902393731b9c771185488d20ab71d575e72f36385be733c7a6176dd9cfecf373cfe9ace36d810c3cbba4648eafec538e1a21f7c21be6a1d83569e3addbeb8af9cafec3a30bbd9ef3c026f53105d3cd2597b0ec02cf53b71c6a72711e9cd08f78c8342e1b8d6a41b7ae5709fd827ae3ac8f78d0e5718cf9a12c687ed9aca75c074d368e071f15e09ac3d36340247bb07c133635d1e70d54edc96258976cd6de3bc9c1a8e049db4e37a9c7bbcfc234e8e4db60e23708326d31bd0880e19377ab1209546ae52f9deae6fcec80334779390bf834273606d8fe35ac01d89fbc2c4bf360467891c1182b119f8d64589f827934d8f7a2303d9085de1cff990594552bbbdc5ba8cca5f212234af5) (br 105 (k 8 12 0x16a1b840d4c48e5fe738994846a197a0d35728bae21a873c2ead13b4d5a86778deb417bd03c36e778be842e1a0433fc837840ae84d1abe2a81fe2183e378df94ec025de14d5b276c2f2f45d7e385bc6d17e1b7cf01fda2f6c2500f0dec70b73c5a5e05edf58f85de10fc7f6d4e22a01633df6c70e12205eec62cdb23e3bd3f96bb9efb73c2113f08f72d58e71a7e368de78d67e5b1ae21b15f8637d85f33d76b461ae69010771bd7f27b35ece367610df2025d1b3569d) (k 10 20 0xc7879eed89a811778796fa494f700db8376cb76e86071ef3480db96c1dbb04020e6303fcc7fee5a1b0f348be079a5c6dc01b65a411b0eddf907577265be92df1054b48b8fc85aa23645d2e2864bc31c77743a1b0e42a607f9b59a407f92da1a0a7ca15f1a8d8e3f36c0cec1d8e35369ffb8cf777b0fcd46ad0d8dd13e539c4942221e203f27b0d138da1843b12315836cf4038ea1a73f0c2a87359d93b129b9ec7cfb01f639f8704363a36c7733dc5a77d81cdc881cb615da7710fcf0c39b73d838783d07496691ac7d21e81b55eaf6c73b535c2507d64b2f66f621ba358db13192db06fd9647c7b9b037d500f3b6750f94e2b2df06bda8b99c76a35510634bbf677e469f62ae0fdcfb9d48572463923f62a1cdfbce606edf30073ddc5f00fc8f676b48e750e01b667fb9b485185d8dca1beb08db5a63b39c63b61f8d072a0d86f286d0db1de3346a74894599a608b5045f07c3dc7e7861d2a9acec36f0ce8fce96a7a6c437d6717b3a1ae5710e839afb59f9154d41c6a7a5f37ef1a8b267598e11e71bccd6d94c351a8e61ee977a30d46b9ce3e7866ab4e617736d1be1fb3a3867ab87a091fa4110ff53a9c918defce119bf61ebb586c340d1fec5e437ee713d8263d9e8d393afed15b606204fdb187069d6140d6f213dc0e506a141b942763466f5a8da1bee0dc647bd068372a19f8108cdef500464d601f746013f7fe7506f5ad362375b18cf0deb3a49da8efda7b2fe3fe07c8f3d8d08eb22e95a1c0fad2107d8c3698c6bffc5a1eff03ed109effcb669369688442bffe4c8893a62f8fd08be42a7fe09d653c7d2369cff9efadd47c7bed1a213fef1698d0f116e3f9a4f75d11cbd30df105dbc681b79ca6756799e1bccd9a71bde5ee39f56d5a7e055690887f911be09ffbc652122b20f73970277887ff136908d0935b812e434ed875a12dcf0f378461ed4046aafec54e90100ec0608f7ce821536fbc3cf61d5d93713287c0fcf0c39154dec46e1aa9cd261e59535c15b607e6761b182f9b66d3f1ef2969d3d009e5592d159a00bd8ab55310408b2f7cff87b9bfe730d748e7d70f5a1506ad03b1e182766270f079ccce6c081c345bf611011bb15a7c8d9bcecf6370dff077d9d23569e8dea6377f18794adf3088d5b350c1a0d3a0e17753a50d04a76239aefab6bd94b8fcb581c5fa0cf29d8bd1fed151ef1dde1e2e83fda2bb17f5dc99ccc7ed49d6c7d2d41afadd98dee1f9e89ad8c9ae938c3dd39ce61a7e74955ade7306aa91dcc7c5d2fc35ccbd3e12f))) (br 105 (br 128 (k 8 15 0x1455c0ce25f85b4479e2ae066c11ceef2916afc67ae4f276b40c7fa9ea80c4644fa4f3f1bc3b8f8b8a7183dbcbe9eca0dece445c0c3e3f46d607fe8d7b38187d1d7047291db0883d36111b0663ba8c0c6bc9e9a445211ca6ddc13fc975b9e6d2d86b9daba31f1e4b45b6c1faf8deb912b8cb5f68b55d19b10ccf2316afd331193c56b7e4af7a5fd95c22f6d63cab9d5ac6bb629c56d387ecf5c67ead61b7391b7941b87eaebad8bf05eaf399cfdad186d5f37b5a78bf0fde4566f06e147a7e1b047af59bf879c2e86e450dfcf74de0257f33568d) (br 133 (k 8 13 0x3ee9d1888da507a5f6f0be8fe8d8debd8bb58e15970bb1d6fd97afe56931bd65108531cf2697c68e26c6ecd278a8be11abb79d80317c6a333cae9e94374bedefe2665e8be790b45a82eacde70affd8e11f8b3cab86d84da50fcd61079edaa7b00c3498e9cd5bd18239a6e75af8d5a76f2b5f18b236c61bb61b6b0ee9e26ded90c0b7a7752e38fc41f10f2b36019b115d2adde8c68df5ddba2311b87197b64afcf0537a11778e6ba20463bb965620a9b8bf9c0c41818377a98b5415a637a1b86e998577aa40dad70aff2bd6f3faf9f4acc6de41afe9c1395d2a384f6e4c6f5) (k 10 17 0x57254dea0ce840fa9b17bd6c820dcb7843c32ff8f51a3850c2315771c88766f4fa369401d1179f46ec446b223594c5d75f18c69a177bd1c7fd8fe015d8e2e9ff19fc0fb2f0438fd85a63e1422f5f8adfcb63f11dee4728611b7be929ec8290f13dfdfe6704bdef6e57456fe13bffbb1804e69374bfd4ea392703c26bc73d4fed7815a34b2027aa6f4dc606e7714d10a1ad2684bdeba011286631afa10697d34021a9a5f58bef7f085ff54559bff3ce258948635fce3fe3e2355052f8e210e1438f8afc31deb6b5470b798f8a1cf33d053bd0501343013779ab9f9401e12d42709c32631f0a1af8dd3db1ecba517b02863a9d57f45c4791cadf67b8e56e7a7804df5bc217569f467bb9346fdad0bff5750c2f778724ff4b47b17cf03c36c3959ea2c91d117b3f18b3d4775e964a2fbb7fef1d283eea7167e3b61747d645d683e5d137ad9173e99e23a22fd8ade3430bdeb64ea6cef179eede3e1576e1aa35784bcf7e263522def437b68965ee429790acf5c214de6eb99d678a927756e6bd48af0a449dd5b94d9217de886f7172710b73b8ab9b4cccab2a4cf6e3e5708d66b8bd85f714e9e8e3030e26c0c36f771388fde9ee22b72f4e117db387df8e35f802e9139707d8c06570fed388baaf06792eac8287c1fda733592f6c011526b79798e89ff88ffc55cf42f51793bc5de116fd4370dd3f1d13dc9e5b60f7be3e206f8d31af0b7b1cb72b1b25dd69cb2ac526fa8d3916313ca594df311b1018eae0dd283f5c4f13ec9878fc7ea211a73721a50de386f5f187081b2709110e3b77a17a3e00c7cdf50d65a6d3c7f85653fdbf7da636c55cd61b5af700db2f9e630bb58acfe6c98b68bad31be85c7de47f46215d7a9ce1e1f8c46012ea0cf25c5bec48342ea7c6ac222e46023c8f298a171dec718f885de11f3e87fbcc64d5a1acbb1a625e016331db83efabb1edfb6a4d3ddb15ed0e22efd07cbf6f6c700c0fad7707cbe3bcdcdedcf0dc935f0e60a372fe717e793857e146fb81b3d5a138d2f49aee0af5a518fec49aa9ac6a33eb84f75d23a95eee4791de6e7b96b9cf37b53c52fd385e4d7ad3d80990a94b46a32f49ae108dee79c2026446cb2365fec77faa2d7f9a7790f08db60442be9f7db915d9150737ae95d1edcac8aff0a94b6558ac67667c895f47d27f79f2b24f43ea8ac666c371f614853cfb7247b20d217da31af353cb91ba7d10063ea63eec9ed1806f65401829f340dcafd0dcbffc2fbc8e6da12f41a793dc7d897a1af76d5f0e33f))) (br 90 (br 141 (k 10 17 0x319069801b6333598cd3ac47e6b31dbf11ad6f4cb6eb2d9e9e54fff786f56fe5a105fd7c23eed8213dbf2f60970236b78beacf75a1bd7c465c08cc565ac60f6d9196c7a465c0c71d68cb452825ba3db023aef4013d70dfeda386be18cc5b0203c103b701e091c33b62ffaf9afd33bc04d38fc198c7def7ed4dc63b71faf819b53ac7fde3e75b6968097e25b1f8862f8fedae9c4061f8ba07d4d8931ce1fb4c3c8c0c6cda01b51f00c8cb815fea8fc8918b810e1e5c5a8f27e1d7ea8188a0873fdbc68739b4d5fc6715e3790709de971ab3add18107adeef0dff10c2e8f3e07883fef00e337793bfaf9de2adaba429481a60fd27dece0a7bc0cfbf4e7e32119fb585fe6636d779fbc85322be003222e07ed0324405051e72f46ace8c14e723b4f43a14f0df6c0cf38716e6f0eb78cb7d42b39b6391b3bdc55fb9ee567bff0ecc42d1a7bb54da69c1e69830989e64c1c5bdbee06c9835bfa8f86c39b7eec7edba1c8dda94c6ee61b9fa18f72db71f94a34d9046b47379f29927eec61eaf0a83cb90fdbc7c9f37ea5aba3dd19effc931ba9ad2dd4a7947bd06ffd0cfe2db707c076de7f113ffb823efb5ca9db208337bed2d0e7a5e84a86679f11e7fa8432532cfa308670cdec277a1c0f3e5c1a0fdaab106f7872ca360cb3ec22720737b09de97b607e8045aefd9475de91da79f1f950f3b10c8cf7a1c670ce9ccf1c1e7c36b4b9bebd7b93c5402f710a79ee4f19fc8fe0d19810653c562773f7ca7bc10b81cd85c0e6f0f73eb467589ebd3f0b5f73bdc39eeaf691c1522362fd63999fdd9339eca886f5fc885fdb87ae39cb810084aac7effef6c5b252dcf9a71f8029f1d333987a37085bb4a21b77b644f08575bcdf566c650311ab1bcd9065fb7efd47bb78dcbe1bc6e192fdd90a30dc372fdd82d95e443a1fe0c8dceb3cde9a7479f1f97a7ff76ca810db2bc42337a1f9aa0c84be34eb413c807dbf6af1cd) (br 133 (k 9 17 0x35f4edc2dc0db005bc3fd35e277f9a2c9ccad715d59343fd0abff9be681c560edd55ff64e08056d4c061874f10bfcd05feb64ae4d029e26db2a327f215314ca81d3cc6a62adf5e09e9f27b193621956fa5bfe0663e237c88e083729d01e156c0858fbc61d0fab803948ec77828c3b78ac04d8d707e63290519d7b9add0036ca66194c1e4ccab257874b95c8797c573a1c19bbc0c76262155d1dd8d59ac7b2b6c2965025c647d43c020ffd199f75e2fb07977fa184707574674f62f8c9f049c329d774708d3ec84ff544f8e5c5d177a93c7c4f3da3c7440e193bd447c23f78cae29bb098bb81c33d7280eaff28ce832537f0e6c40f0d35d3cd82bea2f94635f7b2a1b2b974f0e81cd81cca04b8de5f076b8ec0215a60e863a8be52798c34ac1ebce0336a020f9c17529afac55ed687bc75b50abcba034a336f1afbc3607ebcff4594f1d7eaace719d585cee5915d38119002a2eb19dd8850c3f69f3d28b2232a5dfd1990c6fb5e0446553c017dd3b9e78e33fd0f34361d0ae39a419d7af0e75e9c2bcc35c66bec98fe8e7d58ca8ccf6b2754f11b1953d074d857949fd6758380f4e068cdaf6a233af63cf3d737) (br 121 (k 9 16 0x45749abd3f1b24c3f6f1afaee4ae35a15f013a17c07f8714cc1e5c9412ef8dff26ae8a6ae7f00a1e195fbf6257257203d729f784244533b3b29f7ec4a62cc89487256b0045dbd3f0940146e422ea46d60877779ff0e6d499b5488b89b0e4b8345e4c43c12c291d310b90d842d7d61c88ae4a573d522e813bf39c0e03a101ca1ac255bc3778cc0e1b10ed7270ddeba0d9d5b0a0da387ce9de7e0ea41487ae217208b7c525ce8dad3d076b909acba0b9d269b5af232369111ec457fe1ac8a333ed0b7e8fe45df3799b0dad4de7a1aed1bef0b4dfd0eeaa3734fc1fe692fcec527ad40894e79d803295a7b5c231e7f910f3b54fd0e6e3e931e65773fe17c7b9dc47908c0c79a2de39afe834de5fae747bcd1397a7d77367e09eb9d7c32b82eea5747f28427027a5701251068caffca2eb1395edf035bcf207e8782398fc1d0894022d5f007818be44076206643f22f92d30b4978f0ca6e1db8b419a4e9cec2d6f0100861804b45bc3e21c87068dacad427a1d575a85f198a4ba362323af5a2f8650cd3625a16bce0f03866d784f04f43729415d2cd447e21dbc8f2d8c72de61eb7c5ca227821c0fd43) (k 10 16 0x3a5756009d0ec7601570b86fbabce1c9d11ce81005e417031c3ac75d5c13626a0131d7562e9d3715ab81c220fa95a1e7bcf61f52ac0bc70d3a1bce5a838fbd8441f52b63bce15067761d07cf40ebb9c072207535cdc2b94c9337cfb13a53b61e6bab11d81374755dce2b75bad70f049412de98fd84ace3413872f6d9714a08a70787483f41edd00f6e5c3cb963d7a08f24a05582df5e0ea673264477523bf116e3d08e746df02b42383b7adc080403040e0eebc0cc3ce20e1e4d03dba91afce0e8d0ec70f8cc8263d794db81795d13484c3d252af01009280608618343f4d58a8945671f380d6a753fa500fb803cc3f775a2d2b0e333743130c3a03d383bc3086ed5f303fbbad422521cb62fa99c9d3acf912bac894878ec52393bc84e7538e549d19ce1a86b9cefc83b9c5465e419f63de747318b399fbd582acf3b0e9eb50d7e73d0e6e5b167a870e18d7207dcfb3b045212f107275bd4c1be39d750f043a560e2971431c9be1e0bc8720e1d07c3c887ea42eaed5f780ea207d78d79dc3c89483fd89af7c76430396f533bb11ca9a18d78dd6d8e741fea1e0e706da9de1a8fcc1891f39d0efdb9ce6da7a7e29410e6ff5ac422136aa9f9ec3e426c362aafbd9c47c36c686d82f8f92974ef711a5336742ea6ab39a687158083fb0b6d9d6ac021d7c6d5b3ae3a8af9341fdaa8be65560e3e75844080e8f1a1036ac9a1f281cb6afe84d0e4569d2d81fa8085781c263b55fb8cee334096e53dd2b075516a103bd8bb560d93fa24cbe4569d79f90ea3bad4c9d8706f863d4203857bdc464f294c372677e8ba5f108381d7f38e3ee225d18d7dbe22aa16913b2610af9ecd4310801e47b143c32996d09e9f21cc741f63c3ce5b9ed71191d86e51ee77ca7ba359f6e3340775e53ac7c0f8681e07791e86c464cefd8210cec6a1b63427a1af6a0f9c730700ca5ae79d874d4f6b95cf7359327635074eeaf57790f5438fd62a28f9c476a7bf42b6b15fb9eeebe2afde3eb8bd8a87e2d0f30cf6e22a7b157d11079f4d66993f90571889efdd0c2d15abc5a7bf16a7a0ee9cabc84fc82ebe6210f9e69bff)))) (br 75 (k 8 13 0x6b9c540eb4e4aefe22dad1518fd96d100f19a17e08d4debff035682b2621b91bff359791c0e0c9dda134dc86d4ce5f9d071a7fc69e24cbffc6a0ed63f9afa8542b03c464c0fab02e234008db6512e1af6adbe3f6860eb9c28e655ecb81c75ec23cf680ed7d40d7b6a0f8cdc07dddb7a83fccd796c7fd86be4c429171e19d214541981214564f992602625021c6c1fa0107dab98441a1f2107d0ae7f438cee98eaf697a735e9519c85f43ed2e0d08af5a959c434df50d6f410deb5eafe3e9b578c1f1ee68be1103f469f5a75bf11fe385c69ff997dbe1) (k 10 17 0x6ae2ae63288f962713fa7eb8b5c4463a6afe9fae3e07d47136714ec7c9f2f89e2c57c86dc3727b849f35ef41f11efa74fd1c6bf1c38c5d6e17962da2e717f17c982eff4c5d2fb7b64d1df1ad8ac5603a713d36dcbcf81f770d62f222623fb49a53574f2e74004bf08272e4f70cfd3045040c2541e9778d637414f3285d3e7eb85c272de13587a9e5e1e38d65a2a753ff7e778060793e7b30c6b3e8f8d7d55c6f9f8ec22ea71b6863ac75b29d78263754ec17034935be38ee4c50a3bad3a2f87c4fbe8f8ebbf09dd7baff9986229c3a3bfe8fc2db933a90c5e9f03f6f842b01e10ea7841fd01e127bbf8c309e0981ef338698e633bd3f6e0c5381b9f08a7d05afa9269f1624c7be3e524c37c6ea08b28b9d5314cc2a7c70d20982b3727e313e6fd7d5472a08a7c37930dfbfe89e6d7335e952d829f42acb3ee1023eb5823967c829e7614383e1331deb94544c43727adf826653a95030330028a8ef0cc00a3ebf16b6b198defcda11b674719f8298d5c233e9f0ad46882a9cde475f1c2fe5e0ffd16cbdf4e945f67e4cf70f8b6e4fe04bc5a634c4bb3840fbfdb710a8d8c6bb65111ad8fa10bb187c2a7ef6bc6fd6bec2f573543e510050c6b365eafee0b669c2d4bc23212fe7ae35b8535444fe7ae063b95c6753432f231c7d5a0d68739340cd52f1048738439c0eb9bea27bfa9874bc3533d710bc34c672f5103339c34e38706bce9efa748811e7a6aeac23e10fee01fea31f51d30e97bd8fed10a2fe12d169b54f8639fdc242bd97ab9aa6c0873ff35979c8fe5fc3ee23c29f5190a41465e0bdf60a7ddfec7ed8ca44673a5307f3874670be95cadb1c24f2f13e986d1d4fc3ce114e7495e50bc072f4d77e8f389f279289e8c076b33aec37e94d9fae5638f75f85e6b0bfdd5d185e5b87fedbf65cfa362d1bc5f1be7e116adfd220b85edfc23bad1dd3c27bbadbbf14e0b9d3b63874c7ce1b15a5e07fae4885e6f2b839b1396bce2bfaa2d221b9cb5fdeb9407c9e7f74c767bc1ce7d27a1c69473d509f7b1a768674fda3853e9870ed0e5bf43843ed2d2f074b44f9bf4e7ae440ffd2d17f86dc285c77852fd1c2b1ac9ff560147299e55ef52a37982f15ea15c0fa9b03849d3c3ed0a84f8ec4f2a3bb4e15717db231c2c70f0757a03b78501e3b9bded23b9b0f2f42fe70a19d69bf76c7c7d5b61e2bccce534f34fc470d32fc4f70e7c3cce4f24cd3e79f09e9b3fc4b65e13ad9d2279fae56385e1f4ecd604e54bc3f6d5fd972380c7f8f18616f8afd1f0f06ab4e5e394a8e352f03d7032a1625fde8e36ed3bb8e136772bde81c28e36cb65703b73505e9885f6dabef1a9))))) (br 90 (br 120 (br 121 (k 9 15 0x73339d3867c3d387387da37e7c7719cc1c75186e0c81c95e4221f7be70d4dd66387392a306f30c5707791970e3a2633191fc8235e9eb50f628f722c4f686d1f3370f3de8e2fcd17e9f0ff0ba070c87ace86b5181922f08f88bc270e7898359df90a9ac7a3215530068e1f3f091da1cfc81c0948aed5bc8c8320f5e5a82fceda7198a3c97cda7a2391ce1f871a11ee8c191b23f62324884671de80f8c6c106eace2a73e69ca4e89fce8237ae17ec6f232e9d443a84219d4fcc313ff243e79c6a9f19eba3f337124da7f876231c11e7bc69fbf887a6379ae06e029c9d4270d31915867afcc77ab6a6e00e88d549d6b037c32fe0b38c3c295f77e999c283b707b248e3e307a3210f0d4c29439f8768563b06678f3e2317eceacdc38ca6e6382632349432ba69df6e7f77f1361181a0c3fb97) (br 101 (k 9 13 0xa24f9ac9353ff30c072e5a6b29ffe6512d289b7bdaca21d2d8e81f30c7bb26a67a49f3fff39c9f319ac1eb981295a26185f9e79fea15e36716a7c0f0ba7cb79d105e88b56f987293032dd4b89eff4301f0f1517e2af23f9d4f838542ae203d387917a24ff50fb7f30c5b7f34e5c7c922f3e01a41e4fadc985cc607a717ece1fa89f9a0f440f07d2649bf9d00c6b7fef054ef1f1a71c7d5a839e80fb5f786ab7dffc03ea354074799b80e3303bc85279eaa2078938c0e926e5eff2bcf82fd42f440f2d8b82f6e578c0e6e9fdbf9863d8ddb60c6b039bf5036d95db4eff3d0d8676b2e0fdb3a4185faa89b987bd85f28acf855447f791fdbce096c6d3dedff2d9fcddb453033e5e0c374fb686e3609fded86527033e5c7b9b2b3887edffef0b5b43cc917b260e30e07defb4938d584d47627025d8e7e883e1763734314d69b0a537abca5033e1bce47c3636df5e1) (k 10 16 0x341a6ec62173430871884dc42b4d91ddea66d6342ac77f11680806690bf2601b758890bb1c5d1f11d7568d3c72fe3436cda2d1b9298e094c04b8b448b4292e32e9ca4b6d385da8f91da23e9c56466f1a10e0f96cb83ba78e00f3d7098db4713d70dbd3930c933d3a14ab66e7ae16a16c5e4c06380f9a108e8cf75be12e3a23e9dcd0d312682e26c37211734eb7e210c9ade097a06d8476bb7682e274488ef3914d3a2915a703d59a9b914036e3d1ae73cf085ce28e3b9e981edb1de193b6a1c36f38a8d3dd6c757c8a3a451de1f102ba9df2e1b609f87dedc4f7ff38bd8a55bbe7b3e7dceadf5abf3a8bbc3c946a775927b8843cd27512a18eb24825d2f6ede269bb2185edf88365c846b47de316e39b58d0a9436231bc7d4a82ff55156515286faad2d8100806d8222fb423032ef0fc61c8e0203e687382b4379043376a77c593158b4e86f142d3a17719d4dbde282aaedc0f9863291fb968934310cdca8f758909a78f9f985c03c59cf70df8b3a30d4dc37432a19defcd4dc3733afa1ad3d0b7e43b9c5a15677bf77c983b9c56dc4824ea1743e61baf46da8ea6c77bc96e37bc51245defdde37e21491215718bbdd7c2e06d8db131b036dd2fec56f18e7efdd5f0ff9a091b870cae2adf5e5b91e3f61b9500ca9d4c51c6f23198cf4398da9b9b407b321220392bac512b42b373a9d7b2f4b63a8b9d6df93bcdf3a307a1229cff2116ddf5a450dda956b1b4e9b121e66a354607f68b86e5b89bb04b98ef136e8fd9d58cc76c01e38a548ace2289f91a9badff5c0bb7e69b8abc0661e705c089024b8379b4a6b04d7f61ac4b7c7789fe3f97f6411131aa506af4df51589bbe5dfe529ac1c09711dd70705c480140d12b1db9f284989e36d5b338af8d6cdc0186e35b8f4a1ad26b90c6b2956e686b4b5cdc52b19b97c3f9fa83e738ec87fca67b0d07c358fc0b5e096cdab6ba755b3616eb1b6af8c342bbfed92df19f6c18e24a8eaff34ae25126bf51fe6a19e924d612c029b61a56e3af0d6eff3449fd443a1fea757f8ec51c6b617cf437cfaa188ec94d636df139d6861ede02e217a71d44bb03801402b11235b38d6254c6b675358f79de678231c1bbf88c7d4ea025c4db8136e5de705466b71585c0e70028de17ea35797d599d4a1beab4ea672e05620956a1cde19f))) (br 135 (br 124 (k 9 13 0x5ff66d732a751e76f11a804483835efda35e1005a9c47fde241ffe70beb43d6a16bf9e9146fbf8a782aaceadd3a8395dd98c7e472a8601ce0bf106bd788d7d5f9f285a45f575e41907eaf3f616f06975e22b5b8e57f8b4fe652e831482221103c82ee5917417fcaacfe7f22e26d3e687a5b9a4d268cc130a1fa28ee55a67339098f4b73408b449afa695710cbccd79fd5e5b039ff8fe3f36497f8a3a3abf9559b7de3bf150aacc667086caacbaa0186c776c28e7d43bb4ce5f28e2e4e6da542f66db54b36896e76c73ce740d1b258d7fc9fdeaa4d3bce6976c677bfe4b3a3bff89e59d9d8c5c1d9fc4f59d399f998dfe2ab04855cd9c7a060f7a84c52490a7a9a96d4ce7b9200e763d4f0f5c03fb5f8da3f3635ab1b5597ef18da9b454e6d1f253f8e4d47369966f78da9b060aed4def0348b7b47c031aa5d7fe3b877c6747926c987a20ba078185d2c6aa23bcd3a13149ed2ccdb60050e956c8510f8535dc3d5bda7e183f3dd90a67ca061fafd) (br 128 (k 9 13 0x198da16b07bc7f81c55f3b0e76cb509ebbffe7066473780e70d8b68739131be2717b07bb0352327e4abc1218686353d2af03a1ceb7fcd168ceacd6763e55f78d4f4122b827528a0a3cef67533c1b33e411ba83640329128c61ecd6907dc93620d15e47124a0392b909a47d50193b4dbb0f5cfb0f46c3766a235e61ecd5bfeb86c06731a2ced9f807ec3f0c9ad6f89de19362935d6c3b8f84cfbd0837ab5a314499a1049368c11620333f30efd7b58b6df26f7ad9033b11098fa84357abff9a217f3d288538fa8f737fc95a961f9e4ca7a2eab8e7de7b9c19a68e79ecccfb418c1c100d1c7e69cb2579485958a3e72b96269e3e333bbc5a333f37f3459030079c7c0e7f67d40e3ba0dde6c930348b92dd98df301f39e5de0c60d1f696c1d5ccf762af4958abad9bfc4ddf2af499dfff3bc22b3346269c5b351c790f8c738e9b9e8fd) (br 130 (k 9 18 0x7b2587a9fce3508256bcf8b7de3d11cacfa5b787547fa7e296f44f1a2d2ed475fa1c592dfb16fd8c4aff54048c4a455a91c9e7edf664ed1cfa3cfb2b8c5a964b2310e07109d5e66572d07198f6b566d89edf5981dd52765a0fcccbd13cb8cc7b5ab36ec0140fff92d68795bc3c8fe85c77feb34f10be4f212d6dbf60fcd57557af7661a4af04f41bb95e3bada2657dfc3c37f5528ea970039f6f494cd19d4754af03a67674e7d03ad057aefe93c7d279697041f879de45eb65482ed281eb6451fbb8bd461a78eae8dd51ee94876c3f7737e0952c358f3efedd16562f62ed5b529477b27f665669beb20ca7c3aab196a0e9991cee0e175a0bad1982fa73a8c99c3843d41c66ea8b40e330644249fe1cb61a4b261e4607965377f4ff215cd3f871f8df3be1eb3a7792bc424d7f21790fcbd9f27cde9bb18e12fa908c96950b90a0c9dca8ead9ea1f838b3c3c566ff53c20967e0f0a294196fab6a3eef874cc3e9f83c280f4bed48e2969a16ab6a7516d988e388eacab133f2bb4159a7d672dcdc3c0f5c3d2b92f68998d48c9e466ebc4b03d72ba081cd7fcd833393f5c962955f69c24b9bfc1a3bf9a3cadf12fde1108cb73f095e7c0f76b8738998b48b8cdfe2d0ccee57754af04b36d2d0807ff9c929f03ff9a214296926da589f0f5c49b0a6bbe95fbcfaef0311832dfb33470c711e9c4291e9f7e7c2ba5ec48567191ee68f6d55652de8dd993e37bed46a3fad1dfdcd2c93eb8198197eae019249330f6fc19bff0886feeef3f43d1) (k 10 17 0xce98ab6f835ef18b39705e695df46f98d6676fab339b6a0f449a4beae9300f3b77d7ce115ad7115ab59eff14a8cb36c3f3eab23c108f3518674cd135637b7fa7964fe296c825fcda5db22612226ac6b36876ad2a7784b3446a5295af15d3cf87751156546dadfe66532ed0ad2b7da95c9e3381a7fe8710623d395e6fad8b64a9f9a3fdb6fb749dd52831b76794374559a8c9f59d2950bd46578b4b69f2f5af3e51ac46a55635a967cac0288ccb4a359aa950c3ddcadf3869494cad6ac6dfa1d331a2d95e15e15e8d4adf8d25986b2a8c69c326b2aee0ba87393e2e81e4977fada7d4fcda526be9589bf43efa667e234a3385dc59a30d67eee9985dc3c556c4fb78340e07665ea7c199ff081e8a32bc4f01dac6ecfe71aadb6952ce3493e07771583ed4cf287e7d727d5d388ba43351767fe8bd6a8a963e9f8bad73f09976d28f80c72db13e71b734cab7b74e32db6d1b74e998da9e6fc2abad44ffaa59aa8af7c1557b46d369bfcb6f996d443cf7aded27c2d4b7db7266d36a662593df4df96d75a9b628f82b3e4d6d3bc4b9aac4dce4d2b3fa71b5331b52cdf975a8c3c2bd1e9c6eb6e53ed136b7caf38e737f27f393c2a5bb30aedfa5b2796857a329407959a7f132883f4a0f9bf442d9a29467c20381f44107bbf209cad84fa2775b8991451fa1f7f0f0ef729e77a7f39c4fe9e27f4ee60f9e689a0e9e4dcf447aa3103e71153d2df467d883ffda01362436a1a70212dde79f137d50fc5e1ca4d134dfd13e7840e4da5754ef511cc1f399ffcd3999daf0e5465c9a4db64bba0ff3335e9b6dab4e510e1f66db0531e6e9c4f2956e69f89f9a1d621fa2833be06358976c4fd73dd4bf5477a792c6a5b3f07fb6613101b53eae8d402969fc22359b28e1cb4a32bbf0d5bb1ed93e1e689a9fd389657192bb5b527c3d1bd13c965b6f8ee8dfd3d134e5eb545e12e26a3e726ebcca0e656fb0f8e26e76f81e9c073f158821cafb33d5019726957faa4d5703ca3113d34fa7e5b6fc70195195bf1c3cd703a3cecf5)))) (br 147 (k 8 15 0x4f158aedc8a5c4f2ff3115ac367cd957b4562ff345fe1bdf531471ac98abc51ad6d5c7fcaa22b1f99346d6425278f824de374f3fd467b2214f0fc22031fe77d15a31bc2406c8039c43c4674e6771279f2ff6432de949afcedff5ac3afcd9b606e71aff97f67b235edef628cfe7464f95fdae74e221ce599a26b3a1134579d0e9c647d563f450abd90a6233a1d3d2935af091c3a7151b436c2a27c4935450f4e7d3e80db164999b12adeaedc6dd39fc702b3ed513109d39ec562d7c67c96ca98d642ac6098bc3246c6c8a976b914862cb7813d95885dbf39d1c363396f384e48f391cadb02387623aa1a866771e1fff7) (br 141 (k 9 15 0x13c1bb6b4421589688b9244c45e39ac7112ab4519429fb44d27cf82bda2f8667c940672ed4f1f169b79ad85fb3c02cf8d19431677f2d6a2d8a16b797c333e3e429caf0672db2e6f8a856dd158ccf9be0993fcd8b73409da2e4d34f6e3ba0050beac86b65b97e692f4d82f95a50be56dcd238653e0289e27af8bd4f8e0981f6afe35cfc6cf5127bdfc7f2628bccd0a843bd3cbea2ac4535ea35d3c905787ba81edf1d40f6f9d4d3a76079bf34e9dbababccc5f855c74e459d8cc563f854232157d2150c6a75d88436ab7195612927f90a84fc5642a19f8e1713508b8cc090ccf856295fc86ad1217f3facca9fcdc282e337f52b40c8d8ac9128123724b8b4191b920dc92e254210e9cbf3be48578aafffb78c0d5a2511ff07eee0bff754093f853a89424e7ff2a182e2fffef368949da17f8de5c48b4e454254dfec7d62924ba067d544ea2e2568f76af49fe6c2315271be485f2a04fa4a1dee453ac809724808251f2f936495034264b9ea2c4e277b92694d1324720443351a939557ffdbf7) (k 10 20 0xf73ab1ab11accf884fcea2b1428e3757ba37b07e84a9fd46c8a38c42543ff71efcd17af81741d8a515ea217378c1fa12a27edc10c4e3f345ea591f8dfb80142d2a296685768de30539b4a98d1f57b81e4f8de153dd1cd51c6231595da1fa7ecbaa7b8e9b58c53877d9b58c1f3af7463aff2a1d528bbfd9108b29e216d5a541f173f968539fca9bea08e695e2127e9cda3fad9a5475175a6c11cfdbd1c60a9b1ffb8eb3e51213dc6fa8b57f83d7a065593e435b8c2b95eb7f9d37e16950d3cd3795e2d37b695064d96e9fa38c9f31d28a89ec6fe9f37d4b215363ff70d6fff4429e17b23195e731f7b96e7bcda2b4efcf331c3422d2a2ca11284d5a446d67f9d13e4fa663e4f973885b6e3e172d0337d41737ee278092bd8a6ff2b9f2555a84e84762e068fcc095b6e178bd42e9b1df7c41e38684da540fa3ab0d66d6917f83e899fcb8326e7fa86fdf77729b56404278aed1080d96b0dae86b2fcf90bc9c6747c8564cd8a213f5a1d4aed0fce8549ab45a5295924d7d0664a7e3561b7e845ce837af3e91affa9442bd3df4475b8789a578268a3c73e3303769c718b4da3bfaa8e3576e07d133d537d4d3a88de39f0da853c378dee7e6d758a16d99a70fa1158ae26f7159b0de3ea16faa2d591f3bc0e89edf4a364089b0ffaaa2b7f9d8513f1cc69f1d0307b5ab38e88f78cb8428ae3562fd6dc1666e38690eb68fc50d65afe7449ff8cfd48f624da599a3684111b9ae7fc8e045d16a1a488c947110d6acac5080492beb89f86e50356289adfe3fad04b38d77b64b9d1f272d600e75d056391deaae928e4b81fdae6fa4d472c7881b5501ca0f9507d185c1a3ee73fff70a974472aac2eb46cf63d95e6e829decdad10d9f54562b2e04c97f0abfcbb94e5401fe1d4912092b422df3975a10d2d99a2a9c85f2a72b22e158ead3e24891724a15adf8cb226d9bd390b3af0d1903faf1cf28d722ccd007e46ccee46a19f22a026dcd9946b992b412e7392319c6a6ad151dff22a499a4ce2f959b65581dcf94f90f7e634ea30273801270cdeebc6ec83e1ae472368ff0caa55ac1735ee22d13e7ca210fa359f90b83e8c274db37a591b2b3e0f8d86ce5c436b7d5194547f68ca5cfa751cbfcc5a2a876bd0e8be79bffadb0e76cf929775a30f425102519569f424f974fda0db595c351d585734b76d29361b2e69dcc6ad328cb138e1a717d22ad2ffcbd0da6c93fa69726a124b5e9abe1b12568655a7d9ea0d14494255d4fa30d91f105ed805afe804252ea117dad3c109f913a949b10bf8f8443e36341a710187ddf8a70f2eb4e85b87ac89e5a6c295a2b4f093d4774200e4975a067e4a53f0f04a29c69c6fc9d54621b33429239f1a7428eaf682fddfad2791ac852b5deae6a06529f252b6dc1093f4ead3f1e8e3df))))) (br 105 (br 141 (br 101 (k 8 12 0x3da497ede32d006c993afdbf727c7bed4f8b1582a2e7e0811f58bf7ff062f809682d0612bfdbf706fcf6ccb7b8be199bedc285f3f538e382dff17f65b1bd61f9fcff6c7e37dc56df3dc5fb7fcb65f1f782b9feb7b86e2bb72dd9dbe7e2d9fc74410f98df3f449f339fd7ed8de5bdbcc68736c5fb1cf96c52e5a3c29fe0c58bf0de145fa917f06d78f5) (br 91 (k 9 14 0x667c12c7561fedad16c7c5c3fc4d5adc72d8ddbd6470d3fdbf701946e9422cd0762b6148968a08b36a5e6fa11956218556626f8cd98199f5b2e7c8eedf5537c650ad34e2d8fcd6696622babc4221213674ed7ff86aa451597b949fbb8d4877c37891aaf65e69c3315cd6a78e43b0dc9a1b72718492f5a6741948999d5df0ab8fac9db86a9c525e49b75643b1650e717e2de183ede432617edf6f6c2dafd8d0883d620d7ecea9d58324cc19c6ceb67c70d9fad062df7759d482f6dd675e7418d6d3a95f84c6d85fad071cb6032ded16ec8ddec2b5ea353978eb70c642f7a8c93f4afbf1193f4a064e7ad6ca76ec509b53e396f1bce5579eef757cb29f196a4e09508192f0656d0e30dfa5422fc79f19762a532b7c64b36faab084e1b566252bdeaf1086bee909b388676bffc37597f148d77c77d89be321bb78c70ed9bcb6d7de48b) (br 92 (k 8 12 0x179f398863f1bee2111f9b57587f8f133391167b106e99894653d597adf671bd3e7f68678fd612ef81aa326d5b662aa48660abb702e86bdeb16a3efb536958f2b285be7e23865585d6cfe338635b78b30a8fb47fe1924b5bcc262d6fe686355eec262d6f361396cf8aa02926fb7421e57596596398d6403f6bcec42a7ef32da825daf20c56f9c6480a199be5eb55f5) (br 94 (k 8 13 0x5d74a694abe848eac37a106543b11949ef6285f433e0c9163ab4fda049cb3bfe50d837bd396716ffcbcc56dafe3c8250c6cad6ef872de092fe58be778f8be2dcf3dbea1fb686eda2cfecb0609d25747eee490bd6846eb94131bf6824bf39386efff17999c932f90b25ffbc5f3fc28e65f381025c8073b7dbf71142c8a17878b67cd38dbde15dc0cab05ff9473ce5a1049e56ef821c3d59de1dd1bfde49681324bffede3094da5ffe171bea0de4fb441756f2bc6095a3c90aef125fff14f72d95ed3fade67f012b96f2707ffed3fe3162b2d9feb) (k 10 16 0x1bb7809524e32694eff8c7ffd885427e31e5adcfe2b7fc6be05f582fea7b78fd831293fef006765f16db8b58f2cfe7f5a216d2fe3f631a1779fbc87bc98100af8ff014ffc300bc84a82df1c36a7bde947bc92e2fffef04c53f6831c63c8dfb46fab37adeb420d8b719e7ac7fc62f9bcaa9318b77dd6b63113cfe177bad27e1e2fcecabc9e5f21cbe7d669d66fbc801952effcc0b2a251685b6b19738653fe0c7bd29cc4e7b27c92e39291ef26bfffbc3727a1a50620c6f0bde278dd0c958e153793e689e83cb3f8b6acb64efe557c1580a59b7c03062f8cb1983d1078cc5fefb7ea650b11c07c30c7ac658637a65b96ff51ecdfd6b78d0b518dbc5d0dfb5a7c7c318d68ccc62d191aa0676210105d7e933ca76b475923c8f2bf77973bcdca898642a426243436c92d4e93eb6f9a3ab1a10c76c85f793ef0b7ef267ba1815f3dc2af75a7b808426b4b80608d54d630096a1906d7adb9eeda2623bd62a4a8b5ef0a7e2432fabded9879bfac6f65f30da99b7b2c2ecf9695831fd7cda7f5af227f7a91662fee5bda0136f580993b3fcd2252ef3f78a0136a7fac6a96d77de385b4212b59f09c2a04235b852173fff7161fc5c29646e4eff885795b9a7dd058ebe1de9eeb902e77fdaa0ee867c85b60df28bcb02e142a3553bff14df5120b85edad0a53f68133e2c56235a7f3ff329062790d50bfea78ec2147794c427d28b84e4b262347cfb7afd96c1e50a7ed06a267c58ee3bc5f33fdbf73f1f1fcff9c59fe285489ff07f3db11c7e5e8fe2803f6219066cd5ed4f0a4a8164e3557083c1383ed6db7c774565b04ef9381f6e864df92d41324c75c709c66298acd49509c1957be4d27e7da0c8324a70d46558e649b8ef1e534b56623c8a9c158f27de65b592abfff502e56d833b41fc985b2b262e896a55ede4e152fc5fc716ca97f345f8932b347fde2d9fb5921ab7759883f1bf79ac955fffdcb3751724c129c65beb6d493065a83f72eeb7b1422a75ba4c8477187c50beb5b6f175d61ba905faf0f06ea7ab7dac90bf357bb247b23c1bb9a753b10ea078d48c3db66a414fbe323dd9db561a842e7775988aeaf1c90cef9314b593ff1837e3caaf31b7b524db8b76a123705cab7aa96e9da68482e558dbf631475bde2937a824de37c686150afb115331124acc5edf19ee8485fb3f319ea6cc61a8c9bd988362e558ecc6375126f430498d35bf3db2d913da156f99cdf50a56e8aee0dd4ef8296bb6cc77eb8d5ad2f))))) (br 147 (k 10 21 0xdbffac3f2bff3a7f3f8daebff87b10e857b5d7fcd1b47509b475592842d71a5736c7eb0b239cebf59fce33c286f689fdbd6f7368dc42e9c3f8f3e2c4f93f7b9c37df0ace99e7fff5e21ea6bf825364a7cc6924dfe2fcf8af253f30c0ec372f88449fc06681330ebe538d8c7529ffdcea3b5e3b27cf75f875b43b3ff21d1b82e7ef42f575111f4e178b458375e36f2d80bac09ae74a251ebc7ec9a3627a0b1f95cdfe1a75756035795cdd54e01120d016f1e81de1812b0ebdc68ae8cdf90b66a7ae758d5928eb1d6c7b3aeb5e7f3837cdf9b8fe46f9d6325563ae2675e3fe0b4182ca38cb70b837714bb77c1265c775b73fc5185be634b657b4ae1fdb28a0fd86beb1473a0dddbe163fed8d3a35adb685fbd9f065d7e6bfffa93eb64ff59d6b766289d34fd647b79ceb0c77f198cd7cf9b4af3ede63045d5ace91ceb5c57d7b5cfaf8eeda4ff534f8cdc791b8f2ea8f8c0c761cc685f597afe6c489be2ce87f227f793a0479d7ebda2bcf8675f9f1bde86fbe2bafffeb94759f1b8da2dd58ceac7b18e0ff19cfa86e6c54559dae4f8fc4d9f6d174a00c706b8a941fafd6da3fa44c44ae6c44dba0bb3371595c15928be3d7686eda388b83058fddc128a6737d7e632cbb0a2497930cdf14496649986ce7e4511f3f3ae2fd1f8dbf70587d702bd9f82caf160ddc2dc2c6766048bdba3edbd9b7829cddb2dc3d577d59b78faaf6a905ee36e41af4562ffff717af19f4b6dd3291ad93825f45b25e3b40dd9ed8cb2ea7886c4906b6521bf29e75fa85e81fb46f1bb78c672fcc70669e3f118f6a2b9d73f99c005ae27ae7ca8fecfb459b69f8b0f47f7be1fc9142e482e7ddc11f88b5ba2f50db6e33a87e2c63be026136dc7e98c702fb78e8a5cc6631bc5771358cbc569fe22c3a2b21a4e3f76c9a4d8a0217bd9fe29d009590ca29bfc9aa22bdb271823cdd3ac4b7452e1b2dd5a2ed056cc9259ffe22faa90b67dd7fc9f4fc2fc76fbfc6b5704dbce7400c766f8a6729339dae672cffb7e8f524b5397c01f9156f00804becbff3fbf3b210ce6eb6d667fcae7563fe3df38116dd405ac2f3af3758cbc3dbfcf7622e85de1d7108f40fc87e3d2b975080928b7d647517fc667512dd705f1ebf5c8a3cceb519f064d647ec1ffb841ab21193eb58efee74690570df2923de48f4eb9f5f0cbe7ef3628ee1937dacac22a92e33d1e7648a566e2909ca55f498e2fb38ccff51aa51b70fc6c1a2f45837703f9a377c3f07f673402fa6cd3d15211c333f2449a537c655f5e34f) (br 144 (k 10 17 0xb8fad07cd96726cfad2f1c110bc25dc65f324ada7e68d975b142b8e1aa47446a919793e346b350a55a333e2cec9c8955c74fda0641956231a5915aefa0915bfa91f53365c18a709383a5092ba950b74aeb22775ca85914fff39fc5fef3049959cb61f11d4d72a878542b5d246412c757b67c591545f49e38db3892688cabab1148a6a332700849b510b9aa4f2ff36b0c3d45f7861b2661b0b52d5ace2b20678951244a329eaf6914928ab726096ccdd5538be9ac9e4cc49162265f793d4b5248a39c549e4aacdc2df9c90b793cf28fad40365f3520cb52ca5e00b3fda2266379a181a861ad726d10df90357e3c96f355e89b5ac956399b184c9d34b86c69649a5c37e42f398d43b610cd1cb586bcdb44e2b9bf2068914b539862533454573d0bc866e5c98ab4b21b556514b6a888b342f982f452a6d7351b2c0b1c32a1e13c3228daa85f1ba6665b8a96a3e72abae2a85eb2fa2c5f658ac519dc5f54b56b329484d9224050c520af3436a01e271e4a4dc55a06e4a551665899144993f333cd2e2d65376fff53a95c58e645d56c68ea2c37896c0d75ae0db79c0c92a7f8a3037eb5c51ead60bf305f98db7f47505c9c68c8bed69e1107cb9455c3c94818cbca65a9e66c516a987819c55d472cbf50d8b8ae061f9d8ee1aeaf0197cb8a24e681711839a0ff3e663acd0889f9e5022e3360c6597e6f20bf3b63569d0bf471481be568740cc912ab4f590715779ea65894c4af0622f5095200726c93c8a29035a333617831ae17e715853f1068bbaa3fd0085c641dea42ac0942092f3e0a7a9d431dc5c0257f238a3e1e01e5bc85ed85c06a64ad085d64d906e49565e211b8855f134e3f1a9f341b749f82dd31c3f189c415a67f2b41d1a9f064509ed5f5df89e455b878b4aeca9da2fc3412734d56ab87fbbbf21d4f8b4fc665979032b93568bf168de66278065fad1987435c3c0c1b96f30634e0615cfc761e35b2a68e30d4b9188797fe91c8a575cd794eae2095597518b7fcac168ecbe02d7f42e9e740b2e5b8993cfa1c84a83f861527b56b09e320d720b0d338ac789abda7d01b4ae4472bca5a28d599646ba0e8dc92886ab4fc6058af6c71fcae3e715ffa48af1ed8898b8963ed08c52a2b4f0878ad7ffd47ecf88f8c61f8e283a44e2ae6c3622471410e89d27836332718188c42ff6c3391032b885cc62796398c4c463f5e644c44cb365724d124b88ddb8a2065f9d0331e7f191c3e4d038aee0931e2651c6ac0663d2cfed127abf9fcd59f3a8bc5f89354d784bfc99d368bdfc3bd799d21887c3618e1f146adeb) (br 138 (br 153 (k 9 17 0xe509586f287512549c2af729413d4d85a55fc9c2a7bb908ad23a3eb43c7bc71ee55f4b9946fa93e5b4bf21537a6813d4d8042a5a249c5f0bc340829dcf5aa8294de7142d9a05fbfa4de2b12944eca9c87df49aebe3fe3854758c7be21ab4f6e69a1c96f31f26f1fe3897ff928907ca51af61d0ebad19cf13adc4a81feb5a84230595f71d1d657180d73d6112a75a6e35a5e3e5bc3e554687d6be9ee57ac3b055681ab719f49492c65a2512231539318aad0a89ab719ca1e1ed6e3a52f3e81ade0d5afbf21f46e51b72178b4495eadd3881de3b8b5fba31753e476311173d848f8bdbdc4a82bccdec66544fa9d7adc873af31c711c6f5fb7a10a39f81523e7ee3aea755a247ff711ff9ffa823cdecee53ab1b93dc75186d8d3b1ea6ad2f169fc845884b63f105dffdc741de7d40f60a03fdc8ffee3a651dea8c5283fd5df81feb9568d134f27bb2af8bfaffe637bc702dcc6f5fb9c5a2b0ab1ad2f0de7d9b8c1ba4e32fa53dc74b9edee3a168409e38f86f73cb1b1255cd2f01bebdbef456e41f2b17ad9) (br 135 (k 9 14 0x6cc74a1bb64cadae7a8bdda29368436da05f94ee6cc7780d28e7a90ec64c529b3aed1c96d99f574ea52e352753ad42115c675376cab01bb4ddea7d1d3f0fdf4e68f5d142bb315b29e68de3077c1d9ad7131292be22f5be2f52a52a480ff3a17dda57217de9162421327dc71da38ed6a38ed4206edfa295625327ab92512473bd49b27265170da12bee213a32e72cc676ee50ef6eb78379a3bd1bab3362fb131ba9395c865c2b5711ac52bd5ac7b3aea7bb921d95c84ca565ce543d495a67397d0a95dcfb8e84568e4542acefbd4742ab6cf987dce1d54973eae311359b939e5f73659bddd4732133df99b395231aa4c878464ad9a2b86beb8b90e6cca8b32a44f2f5226776ff0a8b8933509346f18156f3508f38d69256bb741bdbb266f59f) (br 81 (k 9 16 0xfb69d4eb645ce9de2f21c61380874e1807beccbc3a5b9ccbf988f71d1f08e4cbfbd350855ee3a5d74f61f1c890544970e8347c5fa8b75d577142b423421ae5ea15c63a2263e462a10bebdf885998864cd7dc2b8c21467574941389393dd7c04553ddb5c9e8ca5c6c22ac3df6deb9d89260939ae0239d8f78550224d68d9a1b138beaa73f4ea7d9a4328d933d108691dd7eaf9d45f092a7bbaa303feee6b9285c5a5f222bb8cec5fb13bc05a994cb3b3ab1a1eacc6757b8f8b301fee365c89a1113ea6c7df2b917cd477978cbdefa34d64cac9c5f00f7239666328d931d5cb50d7a8eab256621566917e6806961eaeda17f73e87fa9504e03ee3a1b17eb94ea10fba7355f74605c6bdd9309015bf3fc2fff2c4bf2b8bc6f75e9c7f1c34fe5f0bd0854bf3119c9097c8e5f1628fec474687af691c1f122f0d0bf471f2ca12fe9c12420d5fe60fb5ea17750879837ae52b8bc84cb0dea8cf6e764eb592665155f0357f5e0b3ee30af582e9523aefa4a7d0aad2e734998d7ffc72b8b4b858fc8475d7ff8914a541f461bf7fca5a093eaf9381ab45f414d6b8cf59f) (k 10 17 0x3a91c7284153937e636a4aba2482ada3bb7fb14215329d25118f7477a2bd5ac270a92848e2558d097a2a1527eb3e5e8cbeee473ec1bf2709caf13f3b3943ca8eb4d43c6ae7eff0d91375da227d6378ce3ee7b8bcf7426dfe1b0d6de5e378d3dc7bc7aa300f15e6e8f72731f59efb4637b8afa81e7595e80285eeadd213109fcbc632bd6215e5c2bce26faf331d78c716b2efbde95055d40f0d95e7f03b1b7e842a5c2e37d41395fff999bab4521bae9a09c6caf1018f1272f66971c5d64a7c9f9a86c82510f421dead61d5d3acf86dec87f9d49f1609c8dac2f5df70f727af1951542a4ea51ad3e093595eb641f01aba0d6b421fb8fff71fcd94a5d38bdffebc6e431849cc942268dfb398963cff893f22affd56c3b4c4565a5eac855f7bc725d2f92159f168dee2715b247116c73e84b22e595a5910bc535686f392f1c8d0324152ff89f2367fa9d4742b8c4610f17d2b3e18fbdcae929942f2a5a1ffd3af89947bf58d81e1b169395fccc759293e4e6d1cf589e2607639badc997d9d7c427fb7bfcea2f7a93864b25f80c6cf5bd36950a5f92b8d584a1749128618421a2f9330d741f17217502a24b859e257a9c5650c95a630d0f8941a158e5c3e4549c5b1a1054488e54bd5ff10deb3e0af896fc9347c95eb5509c2be2fa75adf93ab1aaf3309caa07671154eafdbdfeabba528abd4a512ae80d712dc4c942b427049281ae22d8d089224472a5ff13e46f59f18fd98dee549ab42a95392f18ccb58fbfa7ba721289ccae59885beefcf1ff0ee4c2e0917722bfb170bc700978e57a07c622b67aab119c9953568b8bd747263f617fa1c45e5447a5738c75d5581fac4a56e542ff40917957df73e9d0275b19edcca8eb72172a153fbfc60767b6d3adb4698cbdd61d85e0d6d121b63dbf00ba84fcb756c90738e3ba873edf57494ae42b545731645547f202f87cdff36f71461380d97dbd0084837ab911dd6f42f162e2c7995f71185eea576b58548ee647fae3ee3d953db9c63a7b0d735a2b49863faad9898c276bc4ac654b46beb97fe9bf0240554252ac995d586bd89deeaad9888cef013ab1d72a63f65afa6fdfdf81d98c04f7407e46572027d5f37e3aa1df62ff30a8b550f4cb0a1e4e4a96b8cee98d48eb508a38bc3ffa2ff1930e9621d0ebabccc7ec157d550f8b3ded7f7e631cf110f39fa7b5bd7761d8f746631ceb8cc78fbb93dd8c75d7edeffb3)))) (br 135 (k 10 16 0x7b9fd698dd67ca2eada2a3f97e34e823a38e7f4e0b688cf44e8d2ccb336494f854f9fed1c61e8257fa3f4be392795c7da7e0d470afaa0971498fecc7789362cea3a8fba4ae1256cc6db6288e2c1d1677ea10f422515e281327e3f56f1ef144503ea1d0efb8bb31efde450b122f362377b3bd9643a0677eb447d22ec4d7dc0b45f77a8e9143f3a45ea4a4522f504b5dee77f87e1fc54fdb96145fb18ae2d14a8c6ac999745a46743a2b14497257452a2e144f228ea37b229513c7f5a454f8c302e6a8a37b229537e6bc454fc6388b452a330b4e84fc62a9f1fc69dd38c6b36f3915167f04958b0aee0b0d7f58a16e43587739ea3a4a9f179c45ea457522ed3bfc4f8f85e3bd8f78e36c2bdd73dc2f5c247c581fb300cdc52b960c4f157d7b0bcf72e17f53de8e94e7bae88ce89e7d3dd3c2bd6c61875d51bdac9ed5cabb83ad6fa7ba7969d4a8ca712a79aecc5f89efa7e572aee333abdcf70af5d29cea74fa4f7b3aa3592bbdcabb82bd4cb15f705ea3b5d53c154f2cf50afb82bee514f11f58762cf52c8afb8c6cc4f2c88fb996462bd5df7745eab9d65acbe9b5ee9e097d4527eb9519baa751b53dd44ff74ccea7411a117a660b8e237b8254fdb4447d4df965ee5958974fe747f2c628548c588cec3b0b2b1567b8b24bf9d1883a39f7fe0eeda22f0e7dc5ea265d7ea6fc59ea591539f71d009ac593b5c73ee31756ccb2402f485e6c0b9312626157d25d8803defaaa759f87677a7c6c12ec4af6875ef47999442fc1a41617f51dd087ddc877d85e1fac4f78e7bd13dfaf331d555ecf72f03cdf875ee167bed13c57a9ee589ef1c3af7a27bf5e663ab93aa303dd5778509e4d5a5c472e113f8de54bc5f70face4443c4299a31a2d8a74920bf39d1095cbcf8b1585ed617fe2a1174ed65a179afdc9f362d75c621510d19dcaf068bd455dc97a358639c8a541a2572dd2c96435682d64fe76b927decfa914ac74361bcfee7b8556c9158235cebdff81ba277a765f622b254fdb9798598b66c52e1fddd69d22964598b66de1d23ace9c2b16685c6bc0ecd10899454b9667239d78ad9e7d401eb4af3e492a90c03ceeac2b3fa7269f8b25bd48e2b4f2d599a2d593714122f2cc66096f00e8b5c615ddfa8b36f1595dde6e30b99ce99c2e57ae53ab98ac860cc99a36b3b27324e3722c633f1d1cbfa48b2299458eb33328a91359be8ae3329d0d66d3cb5a9f4898328e07acc250c81da786725ea4fca7d495aaf6a9) (br 150 (br 84 (k 8 13 0x556fc3abf472151f68ac4d56b5b4d7cff50e4363ab566885aacbc1bc256cf9d5445eaf8e30119f8fd4279445eb42f2aac61e47855a4f9fc7a70e8aa382f030fa3ed35e2a8e17cbebcc85472692493fc0c56db1f19f87bc6e4ea3a1fed1b6485780f578d3c0febcbf6307e75b4db8e1d9b4758f9983a7e17c757ad0fe7e74a50dffc76441ad1f9d665cdc656293e7363721771953f9ff19fe7ec8b) (k 10 17 0x7501c8fd1ffd41bb41aa38cea7b47da0bf8837ec868e3b75605e69cae3ed4f1f574fa9e27836a9c42d6ba1b5a37dcf542a57b4fe6c2b16c1648b3fcaa56845a6752acc706f6bcfba38cfc210fc96388443446d8e4210d9d6d1a51bc6470de5ab8379624049b22637963e1b82d1eb3e2889f23a2bfc62b2d27c4624942b466d4f2d421af3be8a2256ff1a01fe1ff1236cd21f8945bfc68f24fadc747d8bf10bfe59c448f55a7cbae06f2f39ffe8c6ad18ace2cbd3add6d1ea747f2c895a24c5e7fb425210be136412b7f9d1684f58a358f563909de25742bfaa3e93d456f54de378c561b22d9fe74752b31b75bc0fe9519afb2fa4f3e2cae9a2f99c7ff91d5c434718cf1d4768ba28f523ed0e48c92b68887c71abb70b688635a0304c2e584489e5b19260747a8a2e2b43fade38d7e173e8ce256ff16c98d31bbc5ea233ad127f0c9fd6c98b45edfd9d048b827a9445c5bd6dc0fe704a8e30579f2886ceb7ae9ca51c7fc723a7834cf44a3d413fd694a7f5bf64e7cc61bcfef2939aae59a4c4ad05f1c92939a9e24f1803ff5cc624a8095ae4e1a4c8ccae40fbc80d6ff00ca801ff2b8fdc51fce8e44672acbb8ccefb3e2fac2df63ff52386ed1457e5715f1c1e66ad278dc6753aa3ed248bc46495b471dbab08fb4fe37ac7d07f4f9cd3afcd3ffea1b32c6f889ab689960dada36e2aa48af1c851ab49fa7c73e168d19744342eb7f79cf62d1716c9b4e357e226362b672235d449fb0dfa32fa913490d96242bf24c88d5bfc9f2b08788bd3c4d425b9796ed3f134f5c9ab769e8adc6747d1a09ae1c9b09714dfe17eadfce8e4542aacbb8c2bce1d6b84b7a6a317ece75fffb3e2c634f1e437b4ecbc65f1c6b27c1ac724c70ed681f5a5448d7827f86f1ad0db19695ae034e98e03eb1c35a77f996759bc600cd8b9d78cafb8b06043fe3421b92380d0803c0ec07fe282e0b8f898a55688bfcce4f7d2e3ffd3fa359173e7f2fc1f461ac88fe47e87e2f174f05c85fe448310d12028f4bafd69448789518d27c477ffe9668cff6458bf06d1349115a09b3fe29d057ce214f5d049088ce8d9c30bdbc2f4d4286b468d63900e75d17ee15f3ab2495ccb12d62bfb90d19455d5ad00568bc5a82a2892383b97c30f396ae88a9c2ee4cb1260ed7c2fe7575ff849e5d11979ebcff50b4ce0fa107d1ffab3fcff588a1f8d4235f14726c0fc676292acbd3ca227c71bf71946c89a75106b2b5d44d818d7ee08a273e571fa8ae3f561289e85ac2f84d908fdfe776f3)) (k 10 18 0xf6722a11235a1be29a8bb6e1b179f520b4f9fef49fa231016d7b4463ab4ba450ef0c16d7f8d6373f0a7b9ac9e5a2d721c5580a32d05f1b6b9ff7e1ff626b386b7f7466d725bbba1169568d4a9c5ade35028cc65285ed730ec9f0d8b548e975a8fad4af3ea9c1d5a579f6f02f6975c85ad40c7698847b447fcfeaa63362e8ba6dfbfc58d67ffa35a781a4569d18db4a9c8af8db4ae75198c8c89ed5aaca5110d8d644ae5ca85d3e7e0c4ff57f023eaaf1872af6a7e39b5fd3f4a1c7eff2efb8ba4623fe233a9f10ab5b267f0ead7f9b1c88d74c66d0485f27ee8ff8b3f89e07f68879746d63aa35a74c66d2a02cd6be303f13da35ab9d4652b6b922675a55aac47e24709ae4f1b694456cfe71748e71a56d08fb68ad5601cb55acbfbda36c91cffc601fef07e8fb3fc7da13cb6894bc55f1ab057bdffd4575616a662d53ff19b6a15918d797a3a7ed0686fa9ee1bf68c73b56c520cb12945386c5dc99dc4af968c72ba03eac355f8eff81ffe2ed29c4bbee3d8d6b727b806f63e8f6849a5fe24975fe95ce3162b7f28974f7253c33ab475c1b4563037b5a76cc671619cd4b804fb24df5fe7f17ae4ba5e974e53e2825ce2c3fc9a0c5fce07e0ca39f4e157f3fe779d89fc7dff06177e489bf82da725d8e7aeaf68b72bf3ea1afa8d19d18ce8768a21b27aab3f834392f7f09ff7f663fec446dbf21b2b930615f52111ff938ab46d22163581ab7e75ebd1d558422ce61a0d57d5af386b06c4c1a926fab6ff3a7f1fcdf939742a3aff15907915d4621297bd4dbfe147f927f8e6bd4f1d85dd5af1f7aff06fa9d51cb9583057d569fcfe5e381bd6964c026b9751223a4af69053782eb978e2b971b009896b15d62afae79fca049d79dee57a9f142ce2bd1557b40bebd8a9f2416ba20c4bc4e254837169c42838a9eaf18a257418d6245747d98cd7c518db2459e3566345424d3c8bf1ae25d3ce97ae2091c5591d9bea2b23b5049c5a8f8e7075cb9524a7cf8ba560ea31b26ab4f3a846e58c07ed31b6ab926336a8d28ace61a6facfad1919cb8cfcc34e217f8a30878b9168a0bbc88e3f5fe7f1fcbb949ef20ba78c80d222e9e069175ca2f4ba36b3a39978267ccbc68fed4ff34ffcc4223a1ea57f1ff68c51670a534df310319d14df30ebf94aac6f55a1d34488587d1ad6328d37d47f21f4a6b0c979f0a55ffe2e8ba01ff1d9502f925c458e61f455a78a521e03fc02195d28ab5a2ebf8d4bb90ff1e2b8893fc8af6b4bcfe3a15ea557451e343))))))) (br 87 (br 133 (k 9 14 0x34f9dde39ac08b70275ef191259dad1c7cc1b38debfb115ad6e22ff05ffc18deb9fc22e9cd77adf1aff8014ffd3c40b0d22038d208b8503f0a071a0d58f51b4eada8305fe6f05ba6bc7cf946b1dff8775bfe02c971a98c9c33fbb9afe60c5bffbe637c9f3267cffb7094f9eaff3435f50d9286377ea2bbb95c0f027fc2edb175dc963b095d42ef500ff771b4cb77ead6dff9ceb45a0a706918296c1c0d6d0e53b705ef1276a0cc6366edfae37f6b18446ede73686e2bc7619dab724ce0028357aceb137d4df0b1376c5b37f3fc34e9b7632197639e383e67a76c8e1a109af427cfe0574d71de3474c7ae1cb8fea76ca71c5f374defe47a79c2e376f8c64eff9c1af637ed002d78254270116cd0bfead6749a8bb7623b7a99a9384778797fc320c1a3e5feab43623dd89cb81ce4715238109c2faec98850de5d31516e3832ef3f502e55b69c1b7e1) (k 10 18 0x877f21d5b824139cb2dfb319516c758d1893b654081bf9e5a324c639db5f66e36ef81cdcda1a319df6650646fb62d991d837b7e1b19df06b684439bf55a477329b1b79af63f6087c761c7b83c65423c56f18c6c1a5d1b636e950e6a6e6d298aa7607f9119a9b91038d41cf5480e4a215af51b48bdc6a0f1c0e27351b67156d792229d11dd4ebde535e1bde87422eff93bcdf3a303b17e4f93e6488bf3c30a7e4f43924111a17f2d568025aaa2d0e3880e707a341dcec423ae11ed174eb5329668c0fc9f2371ce58393b0637f607390086e2efad925ed6013aad0b554e3262d0e07dbf198da372d8a2d16095687bb3688f8db4b85b156fadb8dad674809de6aa60fa1dac61c64c956db007dce64269faad36378f7b5a88fb509264992ad163bf9a38d4b4687ce0f4ba4e637b8d9076e48cfb4938cda2927066ed24b8c727ab522ad83632b78c368bef4c6716450bb72dd014836a1c0d6bd5697f08f7658aea719885bb1033b0f793e182df62bccd7acc64855499e87b24dc026320aa6e5c4f445462b26081b93e645194edd5ea0a30063ddfb0f4b7e1f10938ed95f913b1e88ba9dbf6e4d23d3ddefd0b2701445b7a62f669196696a76e934adc8b3b92d7840dfa799046e36dbfc8367724a0ed8b9436e6163df6b18de2a3f6631b0dc838e295094434836cd3b8b24598dd836fc51aa9f91a9badae0e8da4eecae1b0dc3fa45fa386f10d8118cea4c166facd6cef487789283a879080c10e85ebb9310c12d8b45f1086d81f9175d22182021d2de08d40fc8745b3a37e925d4e7101059d20396364980b88dd89d2e2932524c43c421b66a07e45f1a81379d85ff10134e019335370e456d994e87efc6e8c5c13d0eab5ee6cf71dd68b03edd1dfb4e71da7a215f22606df0e724a08aa89f08e9c4e3c22ca62c4599c5b4f9a2867935a2a35efc161d8e708adb38fb9c4df8ab4c1e455a7180a0ac502670eada60adb7b8342d6bdfc982d151c45e36ce3ee730b5b6ff33465ae4503729d055c5e443ebedd89d4e2ce75ac7b921131fda8cc656d8366bf61d36bdcf7e31729945c8abe928c8a2be3b657e49dbaee872462c5f71158add0d914682cbfcb00f1229534f9d99865b9f79330f2ef38a914313de7151f1ec7d472da9b837d5b43616756dd8bc86cc3c8a4f8c44c7d276db20d9c6c7227163dc98de2fbf0f7ff)) (br 75 (k 10 18 0x251753cfa43ca55f3e90b905b7c736c5f03e6195c0474a56f8b294e47207db1885fa4d6f6c72931c34992af9d168b77fe077257d5f3786f2ff5d39d0bceffa2cfa18b50effbb45e1dac2a566a356b0f404acef21ce7b1502fd98cac516d1719a00f4e0ab8ec628b799ec8b9558b5ad7fe4d1e8b5ded61ac28e65b0b18b55b24bc0e6375039295c1a5f243a74dbfe310ac1f1deba70ba49ac49ea316a17c94d60be6c90fb7e1ac741eaf1b7fc915c69781e89fc8981c8c9ea078fed39d350d7de2f0e7a0c5442f7fdab607128bf6b2dff2e0d018885fd51a83b5f5e7f42ff187fda572eaf99354467dac65e361de35466abab6a2af0bf31ef78bc6ae93bd5d10e9e6e1b8a82a06a25142b42ad602d480c57c3cc6d62ad388921cab59780d9a5bb9d72df8ab368c75c94a2e224e3ae5cae84e8931c1cb7e3ed15a4e3a2490bf428af7ab1a1d3c642a0ef0dac75e20e8d0ae31e8564d736b887bbdf95c57167cb37f8e22bfd3524bc2df1813195839b96c1c0d0eb6ac1a3763024a0ac1a88e8b75dd1c66bca38c0913110bf19bc91bece5c736c3a75e60e6e386740d722c1f6b5835abf53dabe33a0dce6028aa87db17c85722c15b663aeafffd0e856927638ce5f9fddc675644e8d0a544bf1466bedbab176320cc93a490f8d3e0944e1f1168a86bfdad1af2c5efcacac53296d10f78cd06a28cd566e0d713a5c1d3507a22be38d3c2d193f844326f5bb1074666ca7828b6558f62b42d7142b910ab4dff9e8549e7f0c8dc2adeb6686e0be34f1695925e1d1ac17c29b85eb488e66e3a41fb2e7b85f0a0171cb0b4bf99af41fbb600ffe359d022ae88e91d73fd68b1ec3a24c5adfdebff852cb030b2f059ee6190af6313f8b55bbd1c60ffce68b46ea4bc08b573031fc0f739339811a32c0d0a0e0d7946b2f9d1ebf50c015615f78dfdac74485c53c77ab0105815c765928dc5d1422f968082fbf8e709504a5ef18dbeb5080195c7d43bf6fb3195fe55e5f9a80a0c5b2fde3bcab3f53a8af68aa16bffc69d4c76e7534e8e1af78da98c3855eadfe38b5ed7e227044718ba2011580f0c4f6f00f7f19a318a6dfb059b4b816bf07edff8319f686e67dac65c1a5fb18e2e4aedffef0b90bb467da2fd68b0bef62f1d103798030df78d6a0db7d7e8fa420b45085aa2f51888739b8855db57d22a1033d4354228638707ed9501303dd96dd42fe8d4078dd0e7da2110dd86b76fa0b4543b4371aa1ea202fd2691f0f756f017b63a8a110787b7c4cd08b833d5ac9c63a9b114650605b5370326c6fd48718756a32356f2a1ab7e75a2af1ba29471b533296b27dd9313c848ba77d1d5495bea455b11626bd8765bcfb5c98dd5cc2f76c28b1b61629bff2fe1) (br 81 (br 141 (k 9 16 0x5b0d88c0d360dde2a712704bb5a37423e37808b86e1bb6c2ad96cbf78255a30f5f16aeb786ea517ef018e0b96ffc186e5fad98d6cb817ee49dbffde4fa94b41fb7d7e96c27c7e6378df1c5ffe2e68d1ee5aac69cdc2b5a4b3e16bdc6934b1dbb2c7ff75f165b91d6e47939f0dd267f2d5f0b4945705bc5cd0b487ccd48e378948d6b189b5788d74dc5a1a23bcb8bffc934207d0a7c02fe2fee10c983fdfb79884b120add3e0eee779685f03c8c3a7f68da1cda033e5c25417f1cc9505fd7c7727f9b69b69505fc7cc66d635f1fbf5d427f2f6e396cda2fdb2d83e4fefa518e0e09b4b871b45dfedbbd446d03cda5a4af78fcc1e97516a3402f040f12cfc73997c1a3e42b4213613bf970691edcd47edf5a60d0bf506fd45b8cdac6a535deb5007d4c7ecf634c6eb6e168d75e66c6f087a4667dfcd6e2929f7b53a9b47c47dbec362ef5ddac6864ed87bfec6417bbb64c10aa88577076b198780deead6f0d506358dc82a75add3f9e9b8b1f40ba31684dc21bb0f49c8e8f18351c23e61af7e3709d3c17e60f64cdf1d0ed18c2e0cda11c66e651bd291d8c11c3c5a15a1cbc5147a621b6470bf1f698fa8f717defb4025e3db05e38ac07a88f4d4cfe9cc628afc07d6dc2101e305d7e03ea2dff2d975107a3fd46b508e6e5fabc8e17e393b83abd59fc3757de1b87cf769e0da8cb1cdfc60dd265f8fb5086e5f0be2f4612ed42b45f1) (br 153 (k 9 17 0xe35c4ff7e834e7c9f3aad18c0826370bfdfe837172f038fe372f03ea0a4be1458067f5b89e605359d29cf839705e4fd3fe2e3945f472372ff60ae4cd674fa9d9adeed4e97f164717871a535b8385d2f0ba5ff3c32af2fcec0ba2a60d4f058397cd16836af35ebff4058bd38e53eb3f30c0f0b8bf05e1c88d0b7f8b7e8b67c5803c45efa0bff688bd6bdc2f0f8c9f06ad0bdac1bfd29cf87ea13e68b45b05009683ddcf8025e0ba20160f1281cdfafddbf0b8446944852f17e468458f63a160e5f8c2e850ba525e060bb3e1c6f503c6241b5e211f0e5083a5c2e3f10593effd6984fad8e16fd14ca96d6cff50a783b9335168bfe34c6ea00db9fc6f26dbfb67b0d06f50dc0402df1ce803a53b620dc6fd0e119cff18d0b87b5eb45979e85d1d786531ec0cec27753dd8844174c1e6ad2f2882eea75ac1a1653072f006743fd56fd3d82f3a342e2fc69e16edcb81fb617c7c5ad1a71fea475b29ad3bfcfa7d6f3eaf81b45c4082ead250756ffa60b496985c6879f770fe2ff7d861ebf007edb832d9af5a9a17f3e1fa95783c71a2d27802b7f8cbea16f55b8313c2e563cfd32396812a3fe841bb596fda21708dac6f11d311818e0f5c91db3a1188c0fff72ec426bfc750eb7f4dc476f53014eca607d89e81c7fe9a7341ef49af03f5697f3) (br 147 (k 8 14 0x11ab0395e36d1595c39b95c1d6c73aeb60e6e4bf44661e2a749f32f058dd2fe1eebc454e5fae18d18aab5b854e5fae21e3c3f90a642e456d96caf94e852ed7bc285e21e2a68c59e91cd3bdd1f8837f93ded818d1568d96680d7b9320e98eb13635fb639b1afd7fbfc8e3333883d8e5eae1d46b79d57fef0ce95c37f0cbc753a0db7f7983d2f36fd16368dfa87a373afd65ae476d1b97876b1c55cebd86b5715873a3456573a0d084f6b87c69e2b15bff109dfc0e005ae2c5064c3738f4c47e20d0e0d06f536baac6be523838ee2e6fe3ae9e29b74d39aeaf1069ddb651d38d7845bf06343af9a70a24abfccea1ebfd9f) (k 10 18 0x5bea4a01f6b92ea789e7d5b9b1d3d97c586c7728422d1caefbec3afa36d8f716df135f554ef736c7b47161f7db76d81f30c7bcd202ae3a2fc1ff61a07fd94c681f6c465a0f80fa56f8e4a5392f81f6c58c42fc1f8e1721935bdb17d4cccc715fe194edcb65b267439423a12ad16ee230df5077621d0af2e8b5aee38655ae5bbe17a38aaf71de914e6957ef298681b7cff81c71fe1171422e978e6763783f7ec40bae6f0e3c33abe6d2977862e67793c687251c33a01b349d54ee460f573ade34e742c3affc35f1de343a5e1feb59fc5c01362f8097ea1afa86ff804bd1b2a5ed805fcef7f511882eff5d479ef9f475aede47173ef50b4d7f412baadf0ebff5f3e8d3c75be2044693a488d04aefafd4011a70eb970eef3e0a2079296fd1d4e36eacf76cf67436715db196a3167d2f836994cbe879bba932dbdd98ab0eb6eacf76c745a36462e6181e6532971eead6c7bc4c5a318edd28f7563a14d1fb968be00a0b170b45a31efec34efc6eaac0f188465b4c2316be09cbc34be7d152df74465b4e4c6a04f438e32bf53aa3a96dd58f647422f263ea971b7b614d08ba3eb458b7f48f94b4ebb8a9d4c8e7da2232f05fdeee4c2bed46ea17ebc7030bb54efaad2607d1d3ef3dc0f3fe4717c58ef7b51fa3eb78097f3388036f98e4be2c3954e2ebeb797c04ef0c0b05abb778eeba71fc5dd486ef9d728aec07eab1ecde5dab39da2bab017fbf3e803ccbcdfa3b3a755ad42e23a3ae2d8d1be397885d4356876b0d8738c398c5cfe2f26086bae96835ac8849c7da7fc6a4ea785c93ea49ff158b46223e500ad77a21df4a528a8026f2f502b1dbcd5de5c6870256be380dcc6a87b785a2c3bc70bd3880525e6be2151dd48eeab1ca31d11af55aac47a506bbcd8c72e351dea1eb82f1c8e1b831a97ea1817a9441f1dea4a0ebbff5a7f1fddc2a5c691f6a7d31a7c6162fcb8cb4a2fde21468315fd11a7832995d58f8bf2fd42fe329970b97c5957a9c9c7e33ff234a7fe7d3a7d9f276ef3bfeb501fea061d4fc7d38ea7def178d2bc70e27657effe9f1615ff4f93eccc2f7d27a7c4f7d3ecf81f2600674ad3fd44f1d5b05f8cfc713b2bf7ff4f8bd38ebf44fc714273fd6b909f4bc3cc3007ff1fc0cec4fef15d57fffa5117759f00bbdf4740dff6c9dadcfc981fea13fc71aff4e1f4039feb5c5e04bf4facb3fd4fa5e34383bf8cd24dabcbffd3e2c620708cb439dff47d0e5ed63331d38b4e2d6662ce21a393a2d17260f90a155ff13bc6b5fe16874f1a90f01008d6b9505eba7cf9e8abc9eff343e01a2094891c840c230fde74bbc2c6ed59aff08e4bd20303f7a794447560460aa31fa4bbacfd716c6bdbbce977963fc07837793f5fa85a345f49e5d1fa03f793c6665510bbe4c9dbbdaff088bbf9afe97f337)))) (br 84 (k 10 17 0xd64d0ba0ebcf951a8df555b9795dd67d6817efe304e1c427768753e5d3c51710ab8ff9a0aae89aea57f9789f2e170b97e34f02fb7eca27f7b2fc67f07d6f5fa31a7ca8fbfdc853ff35f45316536e9142eaf0198c422c397ad16a7c5c1797c69e7a8627ca914072f8d3c00e8e36d75fa24a69785c2fc69e3ae33dbab6d29b4385e0ff5b7f64cda359c7f8d66dfff5c8ff8d3e549f17ef69f2e2497c69e7b0469cd9f41bea17bf8b9ab48e4dea53ef9f1a7ef3f9fddf8d55f9a07039df6eefcb777e9cbc01e9c1fee3117bdc40335f45b97837d42e68a7d7ead3ebe4898b87c2f17be2a13e387e9ed14d3ce269c1e9cd0bfd1f6dc16d4bf18cc4ed3c31a784f8ffe9f79cc19bf93e38ff249f1416636fa2019fc9f1f8cd0b94cd4ef352aea24db69ffe318e28458c383f6cfe2c49c65b352a49a65bfecc4160b0fdb8305efed2f3d86a970f96ad96fded03f6c1f5bd4175f81cb40def1fd931f455fd4f689f3e7fc6249efddefbfcdac69e29913112538442ef769271979fcfe9e16ff8aa9ed14e496ffe32f66326173fa4d6a7c172f23ff0bfae34317a4517b436b53e0b97917ae3df08aeef616b4b62dff17b4a629ff2fc671539f833de11c8bffa69c1d153ce2ae542f577101cbdc98cbffa07454f11719503cf672572a3bd5d5a78e457569e572ba0ec6472572a34f8c6bd7e9a707454f2bbe9f5c93c75c654573afd6a7d9f22878ec1f389aad3e30b8503c722a07454f191895c356597b91505f6ca22fda11ebf40be397135584a1f6a7f3115c668ef2e21f57ffa778c776fed4bf841617e9c159b1424ebdde5e453bf9a73faccc0ac59a27d739fd560ab8cd1cfe6b9d7ecf8b4be4edafae7d159a1e618579ab5c5f4fa03ed4f04f8fbed780b8fa7c6083f0f01ac99d97ad0c6d4bf8435c7f463da9f0a3541cd46bcbd5f9e59a74700dccc61cd6b89b8e295198a270bff19a3fcd0f89f8fc53cea3df7a8ba8c4437fe128f3fa4edc4277ee4b91ec62e7f49e01e4977bc92a56bc25f261dffc1cbce2072ffa7d1a83d72a573afd02ff84442fa860b6b0e5eb47fc674bf973f83ed4f056687dc5f4931096be872fe13d37) (k 10 16 0x37cbd69ac2b97752a5b3e229ace76a7cb53c03bd56d30562ff9a076997214f074b8b73e35510d5bd49f5bfff45b7bae8e42365f7f6fbfcbc1efeb593ce9f40be901dc38ef6e5be4da65eb4532695eb3e1686a9cd3d8054d697beff3d4300192de5e27eb95134ea7d3c4db626cfd7fa3fa30e4bd5fd89f37d72a2b9d37c3e2a720bffb7e8ae5c47fcaf3e9e7a4d26a787396105ffefec9e5e14d367c385be585868be681f3a9ff76fec9c10ff34a65fee3f8be6ad1de05049bd67ca653211789ecb9a175bfbb437d37d14fa836038a84a65f35682fdefa459b3e33209ffbc27e3962b7a69e06d6f523bdff82e5475b715ffcb27d30a93c6cd05bd1da1c7fda0deb6c0deafeb7e85cef7d2f42f7dfc6f2c4b7f69ed1b698d54fffb97c98b68e4d53f7fe21751cff0bd154c2f4553876989349e3d90bbffa99783e0ff64c2f0d3eb2e9a285c197a17bfb44253ea2f86a9ff7d10a9bf97ad2696f4e7cf78406950e3bc6819f7d14f1fd3c0be1f1ca9fc5bfe54f7f67f4f8b34fe2a110cda85fbfafc19d5fc09f7a69060ff7fb1ac4f7f9d9b527051adbc4c36b1b6af490fdf47e827c163bd87a4349b7927de7781cfb27348e7d9a42b2df5aeeeef9ec9351ef00676fa70beea72dc9b50c3d96336a2d0e017d939a310cccf4333219ea100b513cfb6ce127fbc9ff2893b51cb0d90cdbee39b60b6bf6248673b087ecf422f7356841a38a07da9faf2f08c4fd4fb10bdd669088ca2ebf4a29f7a1d668a247a7e9d22eda9fbe27be9f5df30c5a4f3d047b14d4f7d3d93df661ab3e9f4f5aff08365db3637fa8d06b0e7d6c5367faad97194b96c9f2f83c2fd31cad737))))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000000000080100000000000000000000000000,0x2807f440000000000000000000000000) :=
 (br 127 (br 117 (br 134 (k 9 14 0x21506418253f531c49af96e0c69af5b8b33a7f9e5b6bc18b5f7a410b208b3cb6be74c36270eb58aa67949d14afc117cdcfe3b0189fe783f5ef48d8dd67cc6a61e1b85e62b1b3f61bb0696e258dd7944a59f7a4290a8f32525d92d6f9e7e1f8167a4b8e1bbf944b1df32379aa095cdbb196be6bf49a4ce51ad6ff75e29678ad8416f723b3cbe50061a316bfede96cc215b0dd8c29a1ead986643edb18827ae41fa570a9794ffd99e0978683cc9f1211340a45b3e64541b796679446cc3cfe8aa096e93ee68b131945a27f77d19ecbe6e8c2ca82bd8199688caa5e92b32c9c1e24d2995054936a0f04b062b5f2946d5415e0f52a50bf4d98832f9286eed86989622cd12c0d4cb81fa5e5566593f21f93e3f1079714927badd32d36af518f1307929cb8a5c49938653e14c5926f7d68d79f8577a6bcffd9af299d2d79fc75212d66ac9b3e4926ab59de86c6b3e47599d2495deebc3a5fa661e6f7d23acce97cff3c411497bd2aeccbd3dc6d7baf1be98ff3f985b3e5632cb53b6a904bd930532d357f9efd9) (br 146 (k 10 16 0x96ac1b6c451f17eb04f6fdc5a37baa678699f01466048d850bf584b6ce82d19eb09c4b6c588bee47877dc8a610d9dcf0320c6b1e1bcf060fb38ff78a5c75e5997340f9289d3e3756798996fa4fa0b7bab6caeef0d881585ee06308f461aebf9e748d87d960dd9adb2d1fee3de387fae2f33e99e41db3a3bfeb08d0af2ccbb607ed89196174fb7c132d0282e570487d6205412b2db319682aa87c435fb7cc178a0df8cd0aeb430ba0527e0c78ba6248dc3fcc36ea812c51ff61b2e1b2cdd314ac1a39d77df76fdc73360d7b56398f956db08eb5b1ef6f98f33ad04b8e62507ebcebcb2b92fb23c116185413ded8d3a4132d0282f8e3ef3a225a67d85e40a3713d60b684cd624822b6626b20fde766658d9582f190bd0d695cde3c0d796fa07f783e12c3b2bfb9f55dba9612bdcdde941b62dc84fdbb220b1c6a8d9796c3153aede355344055fafec1763feecd6c158ffbeb03fec027de3587e8d54cb7641f1d36e381f73eb8a2297fd62dbc45921793e75c527496f07c24f0c311f6a83e37bc7497869d715a842a0b7630b9e185e5f0d1889fb6eb27d875f5fd89117bc1f5117e5ede1afd8a7dbc7598463eeb85117c7fdf5983d85594457ecd385b9d7fa961abedd818b5ff6b8377541f82cab6de172cc5cd9de12ae3fd66bc344a0d6e95c64f681437e1d851bfac8b0e7de8ebe60e75c97e840a57913cb1e15e3e81e2bdc88207853aa94c6583528e7862fd3ae0957256ee58b168e91e4795e0f2c5c50961396658f3289455e1fa4784bf596741548c7877eb08ddf) (k 10 16 0x35930a6f85ee1ac01d9807af561ac06830a7e2b722be54fde9d08f17b992e13ea99c8a57bc2aca6b4d8ac371d2bb31669f562bc92b731e36feccbf352664f091c4bb324f0fddf01fc1fb18647cb02bf7c2fb7a73a632e8996242bc8d2fb84d7bedcf586b065d7edc968577bc2a43abf5c3be32c12f657096ac1e1305773cc4b1bd1afbd1f9687ff634c28af96214a6bebcd794de825d7fbbe293f8f97a4596672494f95bddd394926fcf8e55c79bea2826ff4fd17b7665fa393eefab2f64f08536653431b32f4ad3dce9727494eec573ae63ca649eb1ed5a48be11be3659b7fa4e9d22d6c516b7ca68f7d2d1956eff5984df15f7e1416fcafc655bbe731e30fb1bec2391f9b9055fd3a3488f78f5919f94f7b2fb7a3dd7bec6586f597ac2415eddfd595f996459a7b818f79b04824cddfd59a6573dc57dda299457a599e578f3659b2bdc527df6a7d796571ae48f593ad9564e7f6f49f106ee282feacd31f45a291c52bf2b3de2e5914db9e91a8fbcc5efb6b7610f994daf08b7cf2654d5b933ccfb3384cffbd64521c7fb9be7317fec41a71f7614c79d6b3f614c79b1e4a6ae0796e46ffde11724cf7598461297589a668bfe57e293a7acc37a2fd5c2181a0d33dc2f1a9bf07afeee3c57b71796e2f36571a15e2fc6fb1eca4bc835c125253df75b591f4f96e48247df37c75fb73c323b3d1d882d62f734fe81ff61aa5f94e3d9a90e6cc53b38f1e3aa5329fb87ecf3ec9d148e40f3e4e4534ecc9acb1e468a43e248cf2e2ef8df193e49ce415e1ae558db09c23970a91cb863ca7663e5ce516b4b869f6232a27b1ae27044cdf6227afedc835ecbd8b9ae731af65ec5c90e9d90948ed95ac14e0fbd16e6ea911d8b935e5bc055301d81ac27c316f015624767b797b5f6307e8273f1976244e98cb6e4e17987a0a3a095ee3aefc3745e5d89af199895b93d7f6e4a7c214de95d321cd783165eb84220fb085c83ccbebe612941e117bde932e7dfde90586bebb9c1e75ef83ef66f8af111d308d07e57994435f0bd5fd911603e3bbcccb308e8d3e4e7d85eae7c95ec1e2faeec3b068725fd8df07c7746f582234725ce8aee4a6f92bc2f57222f999cc391ff607d2c44688984a4798e7d8cf2234e8f6443e2ba58d6106a9b07887f2570d2b92b916dd39bd845c84496117276cad017f5c2575a7edf12c5e17cc9131e76fc8a4b5dc94ca6de0d4284bc20d14e0dcbf4111a2e2916b45f8cae9167e3a5d51286b9f7cccf905a9f0c107ca65c2fd4cbe7843392b90db7e44ef3183cfc0bf9c125fc84b907b9f76425fd3856475a5fd5f2c8abf44b5ef55db))) (br 99 (br 133 (k 8 14 0x40b34e23b6e04f630a30ad86cf78d6370bb0fd11964b21d475e48166bef09255168166965c36e040b8f0aa2e9558925ccf2d9075cd7cf6841e5d704a52aaa5926dce75e68bfbbe2dd589863b6e041dd7b2cb71ef1184d7dbf75cdaea32f7c585f16ea2df9edb7f4fc6111d84a22c1545ef94adb6f2d1b84eab6031363d965db6c85f4edded636ff7cc241b6e1b7fb4ceb55e2df84bbb34c2059a35f78137dc2afe45d90c23dee6c7087373c072971967cf123bfbb77cfa097ef5154f79455fbb6dff) (br 129 (k 8 14 0xae52936bed0fc931f926df3c3fb8dbe79723c939e47ab818f2ae7f8ccf1c73edcbb3029af9ed3629719ee5c4792a9477a0c0c6b7bf338693f68cf72e5ded3623cda9474c7baa47bafd8ff1ef72e32dcaced558a2dd19eea5bb0a5df359509425666b7475c47a315a638a3c8fa523df1acb8cb4bc20446e139d71556f1e6516fc4540f0077e3dc34a6b922c3946231ca1f5c72e1a6170bc538e78d7ade3f9935dfece1196f7dee71873edc76ff1c22c0db003c986178ee2aec82aafe3fe68033b1781705329d774e6c943) (k 10 17 0x3dc2eb7563a7cc5114ab8ef87b713cbac12e6ccf62558a177b7d9b789d3714af7b70abab1ab1e48fd58c7973f78bc2731fdfe58b119799976de20f75e1f36f3f76c39f663175b1de2518e97277a3f63dcec7b1eb270c9d891ec5f78dfca2f6fc2042fe7623f86dc7be179018663abe76b7027cb853b0cbc7e4cad3f0bc8e3f223e541f0dbf0c03ecbb6e7dac82c72c76c187c3deac38fcf0c9373369f99564e9e839b7efbc73b67797e28be8f71ea3be2e3e1fe963df847f3d372977c8f6d753694a8f7b97cf34ef7359f91e0fd97b5af99b1940dcdecf6824135b097006413097b7c607ed6c3b55873b73dafc7bdcbb37ffc71965c7282616fed6b3a359de5d897885dd2c7efac8f7112694d67fbe1e9c7bcc6374d796be3df8a88c71e3edf84581772caac57040cceb056e9ec6e2fbda30ff2a59298c15e35f31f7a582bd8b91f85e9b1dbf09c5ded797c8edc36e737b0beaab7ebbb0ecf7632dcd8be71b72fccc0ef3158b98ace9d7b9fb6eff07fccc25f786ee0f21e027a6584bccd070766fca63f60f07e75622304c3fdbb117daf3755b5dbfa1e9c5f26f90eedcec2e63611c61da0db3d4316cf5ac3636fc32d9c729ca55bf99d906f7c2acb71c6d96ff3c337c829b8da1ff6414078db3d1a779398fcf43fabf87f83d3af87fc1beac600f88b0ef5811ca76750be23775c164853d5cc47cb713acc3ece873eac7c2ac3714b24caa57babe11600b931f09ac2ff88dbcfdffb7de5e0b4144791fd76f24562b611bdd80482b25bcaac567b020ff0765b932d9198c0687abfa4a387c50d2c5da764eeaf430551e0062caaccef7e49785cea10cbabb70b9d08655d4f6434714da8ea51645fa8ec7ef9c48c43c4a39fc92d57e85dedc403dd223654bfbcced8476c98682876af5520a0af3abd0cdff8f70af5fea667919efd43ce33dcf3d6dcd8fbd4fc2af62913175465f7e7d48fc6aca67f53e63dff1fe785f037b232ccffbe5ca94dbe37c55622ea4ff9f8c115899e061b23ecf30a9fe3cbf58a21addde2b5bfd01154f6f7e67fc17b7a76c5bc91ed2d6e3281a1995eeaf12c5fdeac17cb7b030eec3550656dc0930c6556b10add86aac51cdf83b7fa2f86687256c23731958ae76119ff116cdf983c87ec430ced5b911dd4610f6dfb3f1bfb43918763b4d9587f6f986337e1158db20f7c5fd25076dc4714563b94737b47c760f63c3df6e48f258ccdc35b9ef104b749fb2dc4f43baf23dcc7b6ff6d9f4fa6fc12e685feaa8aa1f258ef7cef12d54713d055cb8f78747bf70766ffc0b1d36c3b38b02db9587480aaa0b21f6e320aed1715f1158efd82397d0e9c45b41e6e67959ece8032af714a62fae482d043ac238f7db1fc4a7ef176ff94948282fd9cd1cefd18446fea6736f626f914b9c4e5f6da83d99872fa6edb0fd855b5d7))) (br 90 (br 129 (k 9 15 0x1cc694b3b4f72e156d3f3d8a9481bb45c19c663e63c470d28dd190bb5e0ce3b71c34a2623097199a18486c8ad7bb1ac6b309705c671810326b2a4921134a8c898d2e31c694d7b4fcc6b23db7ec958b7a7b3adbe54778192669de9a7e0c893c4f449bb9a45aed42baaff1071ea50cc9b7c60a5b78f0e7da3faca7ef248f2951fd671f7fe5cef1f95c854f994ca6426fd99843de451fcd930a94f89341937ea714af76d47fef2edfe69cf8445ae5dc79c4d55c664dba3294d63775af9d94ade1f21b21a8255edf18136faff60671a996ea5359ff10260cca326b2bb4d8923fe212a624f101732e38810dcff183897fff237a98a50ce3e326dc270fc1746d6ec8a3f036a38eedac9176d4c62f57ff9a860a9b591c26b2edc54e3863de4691b29aec7741a31ae49113bb3741cd20edcca1af2c763bc6b7436e6f784d85194c045ef17b49eb2e062d791c8614a5216fb20d521bd2efe4621b6f94b94fc3da7c465bd0debfd9131a8c9acca6fe13033af37c761b2335756b95db3e5e94a7b213db897bd02375cded7a8c3bdc8123c89f0ffc61cf7aba99ecf61fe3ffdca65310f783fff89af1fdaa3fef6db) (br 135 (k 8 13 0xb61190d2dd8cc92151982a1a3633249ef124896b06cbfec36f72a21eabc3f09683cd78ff02a1919dd83d42529a90c94306a1543250c117bd5e192f8f76b26ef84550910a1823ec3a3fabcf7df2608cd24979389349bf1d3d6bfe6893eeb61d0aa7e00fc1e933ef719dd893de710eb99dec1d9fb33215d636b6393a4d2a5a9eb58e21d296f49dd5ed4f43f479834bafb97b6e4fffd09f1d9d93e7a7090e69c3de84499e8de55fded6e1157cd17edf3ff49aef2af55157f7e0ece222f74316db474d8433b95448f717df793fe967f090abd2ffaa9249884825d6b7a726bef33fa4c5c1d87afe478bd236648bdbb0073b3dfad4611d1849365ef5e478d7eef8b3d44c5147a128cacfd7) (k 10 18 0x4fd73fcd7d1be450c42fd7f88a1b6b761720d47ddbe33ddd42f8d17c0d186b76b7c65668de4fb527edc01b79fe698cad3e376ddbc996e5bdb3dfbc26bc8353249bcd449b0b71e9e78f0855b149adc2bf22776fc224e134e6b5b133fde0aab12629a8d57e2b00b52b7624ef857b1066ec6b271819d886a4757dda49543092def78cbf046ea066c938cadb8e1026a09bb1beb5250cea2db62f6f3e2489a5a976e2df7bd5f266537d696242492a7a8616fc8905f98085f7dee10f99a8bd36f72278e2c9e1ff342d358567cf417197f3585d6dbe15199f122b35a7e0d703ee26fd3b99578b4de57242a06dc4dd3b98e3fefda8e68edaa15833197f30edc66711a98c9bf233bb389266ff047c936f777e2a5f96f1dbc98d61af985bb7eff6e6c1a1fb67a1cd595e7c8fb71996e7a0677647dbc9c1fbd63f9d1131fda3935897dd8c7d0db3121ff3910f181bb41ffdf71ce37f7f0ec201468be51b3da943f37b417f932ff3a26c7b88ccc989fcbfdf70a694a5378f9983bf45abf04f94fab7e41f6d03e344beee4738dba318f64b4ae43a8f9d460f8be5bd05c9c02e43ac6ac4d565a42863e75f3f64fe4fed630ac93fe9f31a1cd27c2456fe9f21cd9dad0d83e83dac67cadc25b6ae6b3bf42e1a170d3a5b0b4ae697fe71c7869c30c9f7dfa10f5353eb43f49ba8b4eff0fd26b7fbc77c6becaf4e2636f56159288dbf3f5c3d4d02368edb9596cac941d666d62bdeb7e7fec10d86dc88aefff85d64620fb7c6d7e7d2d0137317cfc5f8bffdc46451091fe6f9ba21195a41935de846efb2fabc7c296012b0f2066f466d45f3fbb1585a44a7622fbdc3376860f569585c0db9046a26b8df37cd7de41ae546fd726a1804846b5bc28b73fcbc204e7a135e0a30b36e04a6bd476c6b14cddb826b819bd2fdbf34bcf9766b2af0b81b71c577348c7ec025ede4c3f1506c187c5a5c6616db2def4f46f00db86eabab0ded7d79f3691e5edc66709b5ad6e7a2ee69068fdc4839a332da3ede4e0fd03e2e31094d62d43d78af7ad795f7e7cc63bfe4ef72c6dd0e58fdd93bce1420f8bfd23a681bd05f42fa8c2eae7c8f1f6f6d9d933293508312fc438d58bd473e018d869dd385b6c82742e39c6ac4ed35bc050c01b66357c2379bff67edc087857e141a6a9b47c35f7adcefd31b6f13f4b61))) (br 87 (k 10 18 0xfa3b62fb5857e49206b2d99e0f1ef83e4c2acb6a6e451abc917dc4583b7c23f8674eb67170b58b62c5c17af1be2ca25f2c8a6ede7cdf054b968c9ed1608dc37e2998b53928b67615ef1bff0b7866ad616f7d686c45d48e361a5cacfd7127765345b7054b60a45475b2db79f0dc8a77c99df6fc21524adf9ff34571cec6769a4d370afc874952d8a7b3df3324dbe37bd36658cb5fd969d9210787b1276e1b56b031e1e4716496b7841c5b7a616b53b4a76e855765a320c54e4b5e12f058b8df5a17a7c22c514df6cb718cdf430b85dbad056ec08eab117a7c25b170bc71622f978a3ad686eefc03a738669e2af8b0f2d3f331bfe686becfe742c157524e33d9b0836ecd22daf09243afe92d4dc5a4102e100b583778602b1386d39a827fed9785f3fb1fbb306ea71acd4e3dfe6fcfdb1541e8d6a9f37af1e3079bb7a59f93937c3a724a38af8647f3f051677fbc01da84e691f36c6fcef7770789de0f13be2b2bf051c2b2bfdffc1dfe5b3f8b1c3dbedc8d29c5a7cb675fb37e6fb19ad3e751acd71de9a6f92a31360bfd9195be2c1fe132f5bc6837d689be118fc29bdee2f08109ce5667f4fc989d810c93edd431adf231fb9da6a7face231fccec2a8e8c8abfc1a19439a2c8c8da33053a6bcfef96c2fee110462ff6ff50b914dfef1f0ad4b10ce76e11fc31adf531b362a76eb8025c1380978e5be62d057dd1b639d83a04b4f7d85a44bb13c98f9e1811a0bd228c1bd20a8cddb5533d86ade11ecd86b5978014338db86ead1c2340c9db169f84d5a341897fecea5964a6e9010051ea734bc716c37af7a2bec7115829a75b11b5f792c8f0deef4656b8d9f611c26c1b59ae748c950aacbafdc597bf31a739c70da7eba3ca8c266c87ee345e9b144d90fdcbd61f68cf623fd9b00a4cf94dd20c81610e766eb22c7c91aa2fff72e0949d4c8370f48e3942592bbdc86b2683e1fe2dc9d4c83e9106321b272f48d0c0b0db08f5727df2d97a5c2a275eef812f415af6673343b70ef803c95dee1b65d8a396e4bff04bde083b27edc9cca72183e4a6eff23dbe0f883b3be6196edc08cb1f17a64d0c8a7363c9f77d7bb462c3592fe20955902350536f15df9051b8aa439233069be2f4e53356058e2df079249c9227ef2489da8e2a5d61fb081191a9bf142a462eb9ec1e9dffb0f50da8d5418476fece92f14fe0dffc4dbe1ba3171e44c77ed3f080ba6de30574e7926c71df244a9fae5ba88c20dde96ffe531a3f6126f6b9527d16ccec1924f0c82ab8a515acec7a0d8695edfd95cab2fbdc8a4c2790464e4a9f24a7e1dd73582572476dbcb74f96d2576de37e7d6fdfc76a05) (br 96 (br 89 (k 8 13 0x18c9fb60eb5a7d8437f866ad6f224a7cb8c22ac63492f2184e8d76cdf9f3d8218518c25b6b7218dd50d0b5522b9868745ab1f786d611230bc5308ac5cfef88b662fdb22874aa57d48ec5efff4b399fd8c598dfcfeaa964d2efe9f494fa0a9dc9d92389effd89347aab83b399a7378d0ab18bc5935e4748d05f13d6a6bc1a167a23752b3e6e11daecacfbd9ef1446f69f452e37c850641fbb70069885c6670d3b838b8c7bf3359b66f8279a7b250ddbea73e8c551e8d4f76559a1b9aff64bfc377330b7ddd3cef8dd060663a3245a05) (br 101 (k 9 14 0x5c988ac725e4c7b3a3fcd7b176617ffe52c935ecdd5993b62d96fe57e720955e3610129d19adc984e569fb732c1b26b730995f35fdf27d24b7379ab54df0065ca96e9c186eaafb720dbcc6fedf5f4b1ccd7d9bba7333db763b1bb076c6a7bc3c06022cf451e61a288b925b8131d6dd48330d0a64aaf2f6a0b24ff059500f1cd6a8098165ed4a2039b060b12c6976b78318c5d15f2d97e0b61ee7fcb7720ddb90b44565f8fdc9f08363b8c4d47e76c39b62cedc3ab7278fd81d8ede0ee324efcd07ad66fa5af8d27c9a47aa625af93e98c765b73299db31d699c8ac19d4e58c564c9f49df2e31cd1e98e4c15fd4e48ed82dd18bc7636f0bf8ce4564c927bc22cf19c8bfbe962e0852d4fe460dea69c49b781bde33a3592c2fbe17dacacf83a46d614abfccffdb37) (k 10 17 0xd27c354c6846b510604198563a0da8be210c465c5d305c2a2c6c6f8b8bcbe20ba617058f7f8cc7065b4220c331e82620e2b51c2d565b1c72f4c2e1d314b80f18e1fe32e9886de6b245f140b6e177b21066b7c41e2dad2b10d06d6c65bfe6bd44562b0bca05aa76bdae3926c3dcfdfc906a22b3fe510b5c72dcff94d7ef87865b96fd2ea3a709bc84dfabd598d962da17b8e044240a650201d5ffe76309fecc5b0218dbab36d6bfa1842fea51f7cf41d0ea30dd931db6342e7f3a0bfcbfcf8ff64345d5f50525c076e129dc618eaf5655e371dfe2f891dbe4639d8f78f845970e36f5630ad85fe420d5f0e30bb9efa1353863522cc7ee7637a4cf4082c8e98629e1d4e2af16e612b1fb9d82c03269f3dfebe9637c5a0c3493d4329c11a9b8e90217c30d58d54e482c2fd48aeb4c7902c09acd21a97299ab54e64981afa0c665461e298cd1c50662c7921dacd06336b8eec5637a2958d880fc3dadd97692a46ae662d37818b4aeaf2a70cac53277c923da686530f569cca66b1648b101b99be2b94a65a5c16df5339950b8aa0644c5e392d50f2b4d54e0c2e3c8f71fbb7e11654ab6acb6b456b604025baf0342eaf38486610b88a7c867569d42c164a0be103be7b10d18bfc20df3a8c94083bbe567b432af05e28cf0adc69616ee91382e4e3118b7464e55bc71450f237bb9241f4e324ef82c374655a9149f460aad541ef8b5b0237c5843030bc68320c30dda1ba45943925e9a0523b2497ceae6b77bf17d58cb248abef26375233d044f6da186c5cb47b2fa1a33ae53290ed859e7945c2c22ca777d2c92496aa0c924b248bbd9ebbf116485c2c5e64b54a307a70ebf68c5dd56f28abcd669202957cd22b0c37920cf486941a5aff08e66034332b4f260b14be4479823163af7e5d9193abcdf495aee9c577f21e6ec8b53702d14b82ca58a7c9bc634e2c457bf0a74346218deda05ff34c6631264cbbe31cb98fd83ff09bf220263249711c3b386afbb1a06a33f97035c86ffc4221e1dfebccfe721521eca30f3352e4d02bc376d468425c0633121fec4255e5c35edae336086c1e5c7b43c6c221730662ff4e03c6f60cd346f0ab149fe698e08492ee45997fe24970dffc7d66f8bf463e47abf2ec21ea6918b3cc6a9a37a884436f3db5c66e743a352e061ed541bcad119695b7846dd2eeaf6bc25432cee9d7ea9752837928c3a205463440a2a6dc855f66962343055e7a5d25074261177e17d3f0843c86f6928d028f23cb537fe127ff59028899666daa5b92777065099dffbe11bc796a6f8c70ab1ba0302601e9dc31c33452f0971dabff91dc53409c46e2aa495f0b5df16008b1a8d0e89fd840a0457c27bb2bf1499458e764825f2cf65f9b386e1109e8d7200c159df004ac3d5a8674a050dd5bc38c3cb89e96e353ccd20252bdc2d02805c339a13de667c9c33d3df0b77fdb2f))) (br 84 (k 10 16 0x4f971beac61b8b13b933cfb07a4998cf7d96c5e971bea5b9ae3cb2f724d16cfe2cb7c65e178c9e93b3fb19e9fe68925e32f2b44d531783d9fae5c17452fc65417ea1ee955dae31ce1d93f7a5eb9b617018373eb635ab97ea5be60f8bb1fb83f42e1963dff4fbc07c5fddb16cb87c6fa96f1fd10805fcb93e2278c5d139d305886b76f17b8cac59a05da96efea66fa8037b6b8c218e65f37bb6472f47cf78e29be357b925bfe08e35a2cbf84daea2bef84a7e2c16f97ff606fdf145e3a6d9ffa9ff1d7005e55cb73d0bd96b7eff60b378de2b7fae1be9d6f3b10afe2c7e435b9ef1720772fd96ee65c09f82af929f96fec0c5bcbfcf696cff3e2fcdf514a7e3ddb8fdce3fa399f4887514bf51590f193fb411ea7bc7d61bb66717ddf1fdfb99ff4f9cccdd43b62dcbb6b0ad0da1d8779fabb303fb3fb044c5845a2db72bdf154aff8635a31ec55bfcec212f713d1697a3f63d8bfcd431fcafafea1363a2efed9fb203e9897a876cfe5c21bddb611095be85d643e3122ff34ee6b75ff517e173bc7c0807a48e59db564d711be8622bffc583f45fe175a37cbe83553dd377dabc7c2962c9504ff15ffb30971643feed9c20bcfe93c54e39ac9244c06dbf90790a483c5f1cf5ceb9517e8a2bffb33639709940bf970af07d1370ffb62c20edf88aa77970bb89de3df7fc371775b7e4b92296ef44936bd032dfbb20bff2297a171c3327842c4067e01f14386ce262cae31aadcf23d5322978df5d96f28b329945ada7e3f11133f9bb61b615d87f36176f2fb23b2819bdb3b2631ac3cd7553f1138f3e00689c7df24a99ed24bc6b2de4d7b323e516576a05) (br 105 (br 73 (k 8 13 0xc50a3adbc18ad997cc03eb5b347342db31f5fb0e85fb73ee105fad0436b993b61f97f3e0070f4fdb153c28b79a0f87dfd1c25ad51642eb286e1eb962b23592d70e318e14c7967e1cb1cec425a7a16d98f7a050adcacfcb87d9791c8fec2e2d1dc647ebd675bc9d65fba8c463f706753688fb152e3610771f5c28eb472e41086d541f09defa2be1dfea27f7c8176f3a20fc70ab7d00d6aff19051ca7c72df5b43420bfeb6fd2adab0cb6d596e7c2fabe1fa2cdf3acb9be85069f0bf87a8c7264c47926b18f4f298b0821c3f196c5a5e7a79eb1c8fc16bf1871c285b8e0fdf1) (br 128 (k 8 14 0xb632c37ff537c7e2c5e8fc5907683f222ccfe276fd8a29aaf7ac60bcfd44434fcd37cdfb66b4fd7cb17ad65e9de7f6c358c47ec75fd9b45fb798d9621cd17e7e841fdb560c47e6b37e7ebf146233e58e098d59be561cf637adf826bc613f6321def9286e75dfff5dee01fe67e1fe5251edcd9797fdb37c752537c8c762d9fa33d8342f99ec37ac1bf55bcbcad7f4f90dff11e30441b9b1443c6063e6697070e4e6c19e468037d223c97e7be4d0889ff90ec713d6ea1db2687e17f9f6c2b41bf331934fc8a733f0f298a4c5a87efe6dd9) (br 62 (k 9 14 0xcba515dcfba293e38abb91627f6ba9eeda70f48b85ca4f8fc5b1435fd1e788b058b70f3a83cdef0966e45e5916ca624f95e2882bfabf113fc4d6aff45c1ef80bfdb911dfc6f095cafffe8b059f4bbacf8219a857be13dab9ee6ad8bd621567190a4757c67d2bda7e179f613db88374e658bee22fe58b32ddfecfce12d8a713db4e713f66617fc7861fbdac9c56cf9e82be2e4e3c20bfc46b2f4e3df0969ef662bc9c5f4f7c232dce511d975c47433f9bf1318dd38c65f9eb5e1baf9f8afef16143c8c475fb3cb917d0af66fe110ee6ad0acd393831ca01e15f00a68bf0b5f3f0093ebe2693127eff7f47b3959ef2c96cd8a3ac7e9b960f49fd97996188e67fcb4fc65cd25f562f835a7ca7dcb3ffbc285f56595ac3c64ed83f7fda7787e4a2775f2dc85c7f2f167ff775e122ad8df9f2bda57eb64517927eb8f7155e6ad194fe5cafbe2c6f2ff506eb795bfb7ef3) (br 51 (k 9 13 0xcbef37a691cbfe23745e04c7d04f8a68fa057c68bf2c88de85ee2e47dc3c723fd62d16edf9c5f70fc7ec77e17e3086f0b1ef7890a65be826217de221af8d0e1f563e2779bf8c2ffd77b08d57a70dffabef62d969f4b64c6cd3d8bad96fac5fbff5e33e2621ec72f4ef11594d3bcf26fddb0e91bb63c91f615affd1a1f6d8df71f4b4684387fb0b46ef804e1423bcbedd4d56c38cfc5906a306a6f51313c9ec638ed9964d5a4debbe214b468b668736c1f461bc7efae285f1a9a4d3bcef3f73961e5de04c02be342fe59f8df37847f361ba0f28e48c77ab1a1f2768e1eb597f588ce415c9f78f8727a7f932fb7ec5eb18af7d7cb6636bd7cfc5b41f7fb2d96e4d0737e93e1c8e4aee82646969cbf4bfc13cfb842f826a5fff43d07ae5c3d60f63ef83f39d889c6ff2a1083fb348cb4b57883fabeaf88b) (br 183 (k 10 15 0x24e6976d1364caef21e55cbe346265830b9185eaeb3ea5717cc2f8d26bbe88bd5faf2c5f13e1868eeb83daeef7217d9147bc3fea7778d5fe107af2aeb614e170c2d2141d72396979e85b265f2d84bd6f3347f24c30ed83fae8ce61fb08f22f842b933ade5cf7fb03d3f463079eb90fdc26175809886be5eafeda1126855c0bf9a6dc9f0d5935a70f4fceb9f5bc417e0b8798e7260b831cc11be51b493567e0fded1cfb085737cd3e26fbab8beb208be6e6bdc41fd98dd7e14f61a7f16e19e819f14d0be35ec0337be4edfd2bbd9c9eec96805f4750b9317d0f8457cb7b7d371580be8ef16ebc2752b8b3785ca12603f4fc17ec384b47cfccb7b1af21dfc249fd1abe2d77a4ccb4ede4bc49f09681b27f668f6b4160263347fa02621af8f7bd5fa1e36c164fc282de4562d8b660b5993e7a577de6577185d4e388b168f3ee29de7b796bf9a627b17884b668ffc2be21e286169f57c69df44fb3443c64fac717d1a3ea146886af4e7ccf8855a63e236c710aef5f1bf4fd867744ff53d9c8846e7e2c42862631984c4f63d71ec63de0960a70d3e7bc47f0fd16cc867d37853843f77fd18af8b50a2133310ab4c45a2d422f43793d8dbecfa7fde0046f09dff57cfb346d5a2fd0f193b63efb0b7dbe8d16f10be34af4e9f04b7a1adaa25da4723a6203c62d0dc46ef5ffa34012db63bd31470f6ba308af47937b442af8fd9fb0801f563d39de69d7c427a79087da68c4583cf09cfb2d8a0b63ea231ef3e8efe17d1abe3dfd9a386ac9f5a318b43c64faf4a7) (k 10 16 0x1f46bd8b57e6fbc91477fd711a0f83fde63869f7261f9c786592d9f07fde2d9a2ff8c98f7c27b5ab2f238f0d3e16cd1d57e218fc64ccb5979df4c42f9fa7cd3bc8bf0d08cffdc98373f4f9e4711a21778fd3fee4f998b33e69de4779f88c697e8f2698b093e37dccc98a338b916384b50dbe7b3df096a62f22fa6a88658db6759f0beac0cf0a117c4fe4221168a9ff727d66a7598f28671931ec43d62d14e3262b388b4577ee4e105f15105fb5f95dc5ec9fca24c580902f5ff0e45ffa2deeca1691fb6d17c6b09fc287e2ff88027f4697ef67a06f17b79269f5967e499c458e4b4fcf4f6b2f20b2683fc64ccb79df4c49f69c933f0fd3f1c0d93388f4f3ccc98afd848a161edc9c321a3167a65231c0a4c70f2da7c2f2e4fac05aff883fec397d16f73f34e3fca2fa385dd6bcf6bfeb0bf1f8d6185054fec2ffb9d9bd185eae179bf5f2c1bdaebf6e41bdb6f9d6df725b7596fae5fa170bb54f68c1aa3d4f62defc22bef9bfb5ee5b1110f5eb5bcc4fed7535e3f1616a19ede417c6fd0ac5f1931f7bd345ff11f4b4fc5afb267a709b56acbca621f9f6682cbfe23bf69c4f22fd8c42f9f8fae15f1a3c97fd9051ef7a0fd2a10dc04e4fef185b60bf93fa17e2f88fa2d3e17a683fc64ce20bcb794c465be9f996fb349f45ae630872c5f118ef8e277fd1a3ea1468c635b55e9c70c2b890a5f8be37e9f8236f05fb7e34a3e224d7fe8d9f610be35a723bdb4e17faa3c9cf89bc25a4298c63ee295ce17d9a0f8a5cb0f63a1e25983d4287ec5f582bb31be516beef9646d6670c313f97802f7f455f28af3b06abe5beeff53a46c573766577ddf15937eabe5167f2d57386d85a7eaf97dc2f8d3ecd0b77eb8ca5e885ca22e87efaf995dd9dd)))))) (k 9 14 0x2ddf15ae359782a1b3439cb1ffdd6fd9793472535a5e7a860f6b99649fb2f13f6cf6d61ed7fb043aad0f5ac418d24fddbfa1976e99878abdc53e8a8d9a0850ef492e45bbe1a90c98f7f82d92331ed32fe102b16687b1af86f4ef723132f7ccb2dfbfe5e7b0d6ecad709f0bc7ad46bdb586d3e08f56b5c3ae97f3923b7f4dc0c9acdbdc573617a1906030f91fde2a311f2c392f0bfdcd6afecb9c2fe5357462d0288a5bf140a7122836d3c52a2fcd48ba7c7762b4938b2def1822b77c1aa3369e29543055ee29c3e36e45710a9b8e3a722aff0ff31858546b89c22b1502cd3f9fd8eecfe7fbbe25a2ddccd8814b79314ad730f42b2dc41ae4e2455a7106ad18ef96c18e59c2b43d70f1fe1a792ffc210fffc442a186a3369f856e301703c621819421fe1ea4146b51c26c37be06f4de893c2458e2952f79)))))))) (br 129 (br 141 (br 99 (k 8 13 0x3c109ceef118e6d96ca90477b941a516f06ec5810c6e4382ee4d84b7780b9b601dbbcef80a6377aaf721b70ff66d47db9b73a028db356f578755fe7b9de2c6307d7fdf6c297bc581fefb76e17aec5bdbde3bdcff55319de2416067c9c4d03dbf0c4d5b8b020c71e084db8b7b61c8b630e5ede0a2e22dcd285e31b9fea53197b7df241217ef31bdedc2976b193cf82f6e7bc5633627f2d340f8bf3ce1845fbdfededd3) (br 84 (k 9 14 0xeb0537f662df1feb778a5d984c1ef433a9e79b5a27d7e4fc717a05246bff3facb88e5cfe6b1f94dfcbc516aec6a7325fc779de873c7fb38e7e1f9fe388f947f3d3fb26fbf978aaa21295347b37d0c5cb1aa7ff6421eca26517f1edaa1283e7b5031536aff14bde8ef425103b5bb22629c726e783da71533279fda150623f15270192efbf7789c0e9acf760465b33b8d88f9cbad0d46b665e064b57e5d06486b2404d14b91e4d670f4261be1d7e178aefc92452fa72383edfe2c3f1ec0d91ffd8f99d4c7204b9248e84a8cb9e8e67531f9a8bd5521ff13da0a853ad0bc4a4e351c9792478b304cd85c4f13fe2ed8a62cc67691e7bb7d24e510bb53df494cadd88e0fb59e0b6d8330f2ddde6b6d1e0fec8f0afb61b0e5ff82d6e0e5b20876f0b33632091364cbedf786cc26f76d83d30640e6d2f09b303837878c857db2e07fed64e3) (br 96 (k 9 17 0x8469efed19248718ffec58ee7b85469efed194dfc2f924f832d50e33f84e5b94583871daa5816de126a5e539a0b8be481d4ca627fdbb314c4461781e4fbaab6454b05f6e4be623c90962f6a01539ad531a7908cc70d6201219d8d527908cce18d527cdd39ade42dac5840ee31c496f2f068a94f1a13d3f94a3197a235ff244b0717fb00a786b8e69c5e4b6a875385c27e39706a11afda3118b85544fe5ed5160d5df8d445b7a6338e1ac97f2f01cf40f6491876a871a631d826fab6cd8748db62ec20d118714ffb8dbf71a97692fe0caefa438037be9066d39b8a2de2ba6d84e5bddcfe324a2806d9c8245e54938c898aa2e6634261ae377e4917d3ff17063f973b85e28ffd6610c2bf53109546771ec5c87f84b428c04aaff12d0c9c66c49510f49684d9fc8c1ea151c65ba0b897eb03bd908b9ec4b428d846a8a56f410a9b0a30104f8c428cacf804016aa73e4f885af1027f9ff8a7edc029201ff342de3b54bb79e2ecb8a88443d22101d0aac9c64905c4ff1fe0c08bdf1c7188c7bff6e3da33a71b5363f973adee8c4221e90b90ffc61c097d8bddcf85a02ff063ff480fb38a1b6006b405fe0c02ffec5e7) (br 90 (k 9 15 0x3f9ff98a684a5ffd610a98ee868bbce07ffecbbe6c209065095176df38d35a07099ddb8d2f58679bea924b4cffedc2d7fb71cb5e3ee5cbb16957705c87f884420f87a3117f9088eecfdcf7438e25c3f350742332718d65a415d870fcb3b3143f24fb85a2484abb8c260e45daf75a077b9efae49141ff9701256ec4e0939472285c0d227f7229ca087fe3dcbbf832d4fe427e0cbde28dfb74d37cf43c9c6aa0871a097449c808c244f6b18c24921c67f1cf6a25d80b094e092404b8673f35d4e273acc3cd08c842bb258f7d65da842216bb4fc17ef218b4a085a9386a84a9c437adac2c9ea17f10bf85e4c11bdec8537bddb9ec873dd85c672fd6043de885347f12a76e218e497f3fcd05ede9fba07f683527ef4253227b5686c35f72ea521922dc48d5ca9ffe20b8938ff31a124824b4b8c7067bb189ff6e099a14d8cbc904a9ff21ef8a17beec8b884a81049bdde1b0df8cba964855682ec2049db8a69a91c3fdffc6f1bc66479d8bf37f11c355386325d6a0ac71ff7a14bb6033b46aa656ec120944b502b34966fc6b12de27d32706ade2309cd6334ec4a58a658f0cfbf299f7e4e7a0feda391d84654dfb78aa6b12471849e9f7a123b064b85ed85fac1138e4e8d6ca819f) (k 10 19 0xef2dc387a27e3dbd311462212ddf0ba2af46e98b7f97834fe5e279b72e9cd0bcc66c1a4921da1ac9c61c3312aa666f9b6d1fd546f18ef3621c77b142f77915a9685e17b9fe2de46b07c6a343523f7c66c2d2f36b1d311eecb40468708f4c9c067c4981fe2e7f9445efeb45e70945e44c4adbde5b23adb51169455b7de842af78844e556bfce26ab417921796f88daf3c355e1dfb4eda5fdffcfe79715bee85ec765503b16d540bf75bf7648b7f27b85afc129d24bca938bf22955ade2dc99667ba56a2a70bca9edc2f03e832f4cceb41dbb5923d8ffbc4955793ac333e1c0516e1454d4fc64daa10b9546d6d68c8b7de5b9a9665b2e4774bdf249300ec2f70e02bc8f6a9ca217f3b1a529ced97c9f78aa2bba2a9bf095336bfdc914341a8b7a0db6418d47c52f78d16052cda167f03c903fb058f98d08bf10e33185c518bb9de5a2a92c1bde842a160fbda385faa659a3dc4f6ffb606a10f81a1f6a0fed84450bef3f978bf10e33be288a85fc07ff6e497f2f05f7c2bb8462c162fb42dda179447da2316efcc2d2e47da5321c6c2cc40747da16077bbb82e2ca22bb40b5a0e49f7773f82cfc82572f31ffdd647f89ace83b0abfe53bc5a4a7b9ee1a416b147fe017f2fccc420773365ff0b6c420b5a450bf707eb0a65c3f1c2ebf1b7f8a8eff1fb36f36113fb42f16071fd2dde2f857712595eff84a2a73d07fbd0db037ecfe2d1900abdc6417f21dbd606a116ddfb6fb618760b05e5759840292c0a0dc905cd85fff71543f9ab4421d98c985515b4bb22ad168116070b01fd8ef163f0aee04eaa6bde6db702f29ac7117b4625b9ac179417b6141600970f8ccd60b0595ca3dc4c2f6a627b0f8025c3e333f8582cae519459fd4e27b64ed914465477aaaf76804596d14ef2a3bdaed3bc045a625b284c1de49681e331fede5f70549c04b5fc59de2f062a6d76c9f303728a6b404b8347c591763b62d65359b07f6c3667f3dcb86b19b58c0dda2ec6aa633714f730b1871840cd3da2a186383e39f17e7247a6fe4953013ffee7f185d23e537f89ed0bd96f71dfcc7ca85e9ab7087f9ec36834bbf69f1db1a9b7bcefbb17e2ab4f907ca812db68efdb7d81c4744b9145a8cefb63ffc5c18342155398a164f85629fc5855274901216058e0b9cc91b557f9d28438ef277480b582eaa36b77c017789f46b6de34022c6d9f094c6c36c022c5a0b5b6dfeaa038d008bcb066d02eedc569761902026b60e5bfcb86aef272d13beffe5bda2d7f1627e982d6fbcb674d9b51a2d27e9c71f01f1fdbe600b8db8e84fe0e16873adae1e352700cf82d6f445e7f1c34eedc7ad4ffde5b423fef389))))) (br 133 (br 161 (k 10 17 0x47128b0cdf591e0923c79299e8f4233871bcf9124e06d10fbc0a4d4ccdec30d9cc7986ef4479bf62899dbb1a4f6e21f36358445ae186ba973c8e368a091b1e551889c7478388f8a57cf421b8325e8fcdf3c37140c8907289b8db0c13ec8de791a46c6b09d2df1d361c5eb770ef9e8a5861880fbd024649a1c77b0c6a6f8f5f8ee4d078c3233d8d1c5dc778f8e00bbe7e70395f88248e1e3f7ce267fb049be3ca6a24799e91bc87a31dc320584716a91ebf1aa47ac35ffb135dfc5ed1edf38a3e98f674073c73db7c12586deef5f91f9c531929c78bff724ce073facb8547b6114cdf9c1bf8b0cd8e150dfdd7071223cd0eb2e33242e8e0c4c2218c342d2f10ef27d95c24a2ee5761461b0df588f4a619a573c00bbf24e1ecb2e771a72e51a5470bf486d464f12b83fb1d77a55494c0719b50dfc4379737d0890a287eee85c4d3b70048d0f6781c66353866f7e4a6594ba40f065ccf1d30606533db7ea7038ce886a04256bdbd4d84178e37e786899a20d84cb0d12425b80e8d70dc6a0fec9a51e92f9e3f183784a9c7a3008a875dc128c2a4610775c650cdefd32ce00a677cca8c48ee6547463c9403303359c47463c495103334a14f8bdb3cd2e88eb803334a0068a9758c8de26c79265471e5cb2090c976f95ce647faaf734ae47b7c767ca993a3b0c585253cf9207df10f01287c70e4a5302738df12aa3d9544b02d723b6719f2e78c99e2967a659e399c32243970cf1cd44e37d9e3d15214fbcbda2313b99dec4ea2339e13ccd28d42e466f0e0dfb788df2241181e774fa64e37c4aa8cf29974f7b1dc77cfb23361ed) (br 116 (k 8 14 0xb65b4313b6743c16077c27017309d5d2d1e8c77cd0dea6b84edbc4cf47d39202f3ef83e8c23b64e1b6f918116d6252156db7833c6489049a641b3818f2f5488f3e691e1611c7e30964267bce25d9b64e33aef58f6a424f5e307a6ed91e7f7d28af1e7787aae4e3aaca6cae478f35f3cf009e64e3e12daf27b22c41f1ff3084ca5e66b3ecddb06c486eb7803834764e47637371e049b1189cb66dbf3f195c6a932db7a9e79be926b524937954aeb64e276a108667d2d919fec13fb4310657f6434aba4d218a4249fa718244a9a216e8cfb247e31c4d700a349d1b08a5027ac6ef47557a4f8c592716570fbfa6dd33cc0a67d75281b7a171e4e8c6b1bc3de2cf1c04c98286d949c25475f6c1) (k 10 19 0xdebf920d6bf6f4274bad8426c4e011384e87a42ee91577ca212a13727182ea324a20459b404b616dbaf369964b1a160b4921e18122f5f7a0dd2d327e32c96cf1a162d81f91b5082c0ef81909da128b3fe20b00fc86c02d7b0917ac2e2ef40117bf1e758e8515894d7da1d67ad813de7cd7da4e118636d99e5ca516073e5007c784e6b07571ad2c8367b0cb0c5dc42f1e3c69240ddec785d61e0f6f20ac3afec7cbb87f94533612978f8a476219d95fd86a80cd8ea9714e0c5c68a3af538e3f6f05143e980f0dde1289ebe70363d1f8e787e531f04cb7b39aa4a0e019a5e3994e626b7de9d1f9cd7a5703a18ecd99c7c018ec07a29a87a097cf14f3c24031e29a1e532709c0e710f0094e014018ecd9d3892dde840e6b2ede34161e7250fe0147c5f8073814e4b7a5c2f449391e04dfb6137cc26fd707125dc03172bfb6199248de10775c43e952c2117a524d70f4381bfcd2f16701d87de79455c5143e995c04dc10f14ebd6151f670c25828376a9613db8276ad74223b2509dbe87a27263f181c3d32f37b3bcd79c6bd8dbd2c656f09738943c2669243944b0408f9ede99ebd8c09e2096f3f0eeb6243b321eabadf3dc69882b7877e79d0fd3105778bba77a0ade27393ed1c45fb1b7c7006386f275301a51724a9c19920981427ae6b09ed890de5e895327b0c21a74e74824d6f928dc5d2533031f6925799c034a3e462df8a09af94a649536f29d298c06e75e8c78b462c31f24e85dc4cd32ae0e19f4c9ec346473b91f7c65c752299b6f9df3c0e28a663d38f2e138084e3421f309ef47e03f31f1b3e46fd84a35194c434211e9a18950f087a1897a4828c0e678c812ec22994d0f021d38e87f481abf14c673cdf10c334e3c92e068bc977eb2992c294c970424e21bd8f3607266977c095d4c4e4b1336f8af209149eb8861f3d184a276f92c21977b5221e28d301432a8054c9e3fa407758aaef3215e75c3b570f4386c673c309f5977b04a99bba90060e83066fa9638a7c310fa557a213a8a18f938c5e88494381c29cf4a43b0752c943c6f21eaa26401ef9b0cdfb78471d4a878ae00f4761f33bd32719e14d75343cb89677a9a90b94e8e7c919da9e5864784299a3a8e7a305542ef1453991d58f264039d4df2ee5ccf09e4e155dc0ffd939bb62e041f0bc709c775ea10f97a5f3c0e13afc7e13fcaf7da3612f4e34c9913a7677961cec0dc541e4c91f4a538229667bc538225618cf1f472c4ca9c15863b877471f475e21e27148a71cf921e8e3ce94a04a523e8c99a2c20e138e8a07e66593c1c13143f67f618b9bb8878860825577cc26528fd9e3a290412abbe13a892608aa85dd48d7d735124664c37e4d1aa3d73ae87b78d7a6a1e1b42246543c676a321c4f09dbdc44fcf4f3f6d9))) (br 117 (br 134 (k 9 16 0xe61a164a1ac93bc4c30de8d73bf97059243f77898829ade81ff972386877b71319e1cb984d6cbb04ff21cf3606426ec5e7ca0241e38591c6fe75e454d06f981838061b932741a61b1706f785ca6d6061735edf3a0e37760b17822bc185c6f9c5cb05c2c62288b17ffec0ef321191538d93834192e36060b470d858d32c6cae41d31a07f786b1317070dc5c4a2c35270c9bbb038581cbc1ce8c5da48729c503a2b580fbeaa37cf7d31cdf03c9550190e84e74dac4994c7678d5d314df03c9550a63b3c5315ad333f0274cf7c191a8792491240f031aaba9dda29294dde8ad6340a59e992864537614b3d303c388b051766ed6f4532504b4e3b0a6c25207933193a5ccf148a5ef2ca634e90a1db3679fc4ca653cb298d71a5aa748c3770a298c94c9c196146107965277a632a93f8a1f94c7ea4a63fbb0fe2e79b4f113df04c91be5c2eab142974c4ed82546149f8bd4e4966ca5c58340d2533c6482dd877e61a99e71a99e0cba0ff556e30aa9246aaaa0f22a667e24aa8249d76309dd8d0249d77177c8a6a3981a299e3bbea827c291f339b7cef15331194ad8ba66d685de5ef865d9b5441b385520fc1ddc677fb353ec1204ef83d3a0eef0a20a247aa6381d5dbfc1b30cba274534ee14d847761ddc13e4fba2a96dda0eff307ea325fc92060c493eea91544d77893a653b9b3fa48a632a43dd85bf4769274426e0e7d9) (br 138 (k 8 14 0x927bde9327e0dd8beffc139d06bbca7f8c21df7d39cce45ae0d2906e59deafec9c5543b2654dba290e117d533f989573be67d94c0fa9b77bca73ff1322d665543b17e8a521cb3264b8274ce51613fbfb92e461174a6e4582c721f0bf60b70d268f9c72898e584831cfb3781fa79c581fde0249fdc899845327f7e609fdfdf4821bd73659fc14ee7dfbc546212646e489993ee87221d3213a4c86d322e4a9b2470f913e91679bd84a5d482559978a0fba407cd8e6cf37b19c94e4ba96119e985e3546f8287e98b701f130261faea45ad) (br 118 (k 9 16 0x6f85dbe5e81a2b90528a29d32df7220befecd329ab8e63c9c1ce722c7ef86f358f234915dffb2e20c28ef1c386de6b1f84c9977ab9ad9d9bb1cbbc73140197451afbc67451911d9782fbfa62f5bcaee4728fdf2715f2ded9c24cb060f99732360d4df4c6766570ff5f3062ce1b01eeba71e653813264d6b133937226671b8eb9df0071e1d1bbbb7ecdda308f4f995cae8f2c99232b9d68f32e7d8311335dc8de430735a71e5701838e51801d7720e39a71fbe071163c368da9b87711eff339a3ca6891e526c07f6feeb78de1cbb779954b910e9ccd9923b8b8ae745f3bd91d163c8aa645ae8ca6af642e1d3acbb915f9a8a314803afcc5346cc692ba762920a30130ae62c78e65320f0e8bd93bd657e07cd9d6741f775985177cc6e778cc6cc7d1e7a13077ceb2298f0eacc69850b817cf4c2e25c8ef657e19776731f140973cb2261aa27afd976038f8b8bbab39d1bbf3ac8c03ddbb89b768f38e7be4977b275b990518b713163f4ffc11b787c4846672fce98aaca71285e985e69645d3433f32f4e4eec2e1b9be69af3786ef23fae0b8866f985e3e98f26f0fe68bc2e59d9a7ee9c32ab29c4a9a59a776063b8ee3547d6429ffade472ae3bb2898315dcbf8928c772f4e3e28575d174663feccd9943316572533767644d17e8a6c0f14c676667ca5d4ad) (k 10 17 0x7f2786885e93a7d827a6627c7e98ff70a6860fd65dbbd84f729824556507ceaf767b27f7873fe0c29fc9e5a0907bb5f821bb933fc177c73a5dbbdee2cec8dca6372cff0deec0c4f126cfbabbef24884dc0ffe09dcf0b4ae066c095af63e0dad1a6574b2c34724f2d1f1971e15577befeb4d9d8aee2efdc5dfbac965aa18418d25ddefb8705eb45a24f4e0f6f2c87c13c31cc8d31f65beec09e1adeb9d0c2f7363a07dc3612186da838123e39b2133b2899b9dbb1ee1c42a6373b073cfe210d739cdd9681fe617d112ef9d1c8d6ec1bce35bb030d97677bd84697a41f32f5aa2fdfc0c5af63e32c6813cc7c123706afc19139d6b35b4cd9d00347b3e62f533478f11f7aba39659426cf658fffef1518cb06073513d7692fe267fe53a4affdd58b1e5329a7ac82fe3e2bddd8374c3643bb099dd94dd58f4613e2a3c8f36658d53ece48cf66509915dfc7ffe65310c6eec11b7d9c93bc658f8bff3c3f91e7823834d0f999e0953c74c7474ca65346cf4213d1e01e8e388f6fcf921c533a43c71180dde539e32b3caab735defb6bd619c6d321778a6860cb5bb17ad427c14380f7befa4521ab584728c332d18c2797be29a361033a71e736f9851e09568eecd1195c4f37907394d319d994cbbce14ba5269a7869dbd968309a65357ce8c036598453250caefa403d4c7f58efbb17eaeef539247ff9937c92d62cc72b3cbe68c391ae9833b33bf31de0c47a6b3529e0324a7477cc37be770368d97cca6cd699603006b7ae6bcc0eae12df3b9b32cff6e37c79911dacd8f8a7781eeca42a7aeef35530da383a6e1e03a19da785981a6e1e099dad13324bb7221825d976e50518737653825364521cb081ad6f208d3d74d038f268381cd40c72bbef166380c3ea40742a7073e7824bf32e982f739c5a536fe5a3c1f1adce737e53155ea8a79a17f3b6587767b9ce678bf17ecf9eab1e6c53ce65a78071fd6344cb917e155643f4271a44cabb783bbf03e7dd81c0718de8e607a65d670df366e4eb4c8d6ec2f4cb7afe49342f00f3ecd68eb8d20777e0907cfffece97)))) (br 157 (br 99 (k 9 14 0x3df3c65aa88daf68d62af7430868caee227a1924ae55571861a53591ca28f4a1b8ab5aaed3f07fb47fa57b970549fc324c9c17722bff19b4bb017f2ec05fd999bf14bea95d347e99f0ca57bc99b0b8fee92a4fc67127ed551c54e6a1c509353dfef0906e4c1f2ccb9bf21a31188c577cd62311f5b2d2ed047df8f52cd0e3bf4a6bef021c83ba77df28eda535c91624d3b3ff1829bce2e193b3ff182a9cd389bda9d34e6637eccc7fca092aaae1d70938e49e5b8b90aa1325fce21f0974a2e41e33f8bdc2cfe3fa72a37812a63e6fc5d9347de537f1ff29fce7de5554a686471f89d8947efe1e7b6010fc2f3b6f1beff1e7ff7346d36f0ffe7059fc5bff9f28c2924ecc3cbbffecbb7fcfb5c81ce4e1f1c93476a79eeeb309768a2c126136b68eb87) (br 105 (k 9 14 0x3a2721ae391095ef0063c8a548fc7f87210959d890aff0ab89c5af72153b7ea7055af6f9b5c0b6bdbc12216f2a73de1d055bcba4e2796caa10123c57fb3337e7f1ea683a8405ff28e38c54e6f1bf3b12093bb338a7781f69d167624d3f12f5bed883fe718e7f12094766fef16543bb1f7a7aa9fcf63df7cecde8cfe7f120fd472c75c507ed96c5fbef720f8fc3fcf22cd1c81fef9d9bc495229b4327e3bcfde53c8296ce4df24da3a15b684a520a436fff1931b47a0ccd466d1ea6953f8d663cb460c98c2c0c7854e878648f0254f6529538dc3257107c760b24e365144c2cb17ec71f538f48e17351837bd4d2de7a2a0a0def4075cab78a3050c3af39b686fcbb6c85478b8e23ded1d4e6bc577f2af613c7c73d1b47c5b1f4716f6aa7f651cbef720b11ad855bce49c6f57414191b9ea1269cff0dcc6324751732788851c4221478286d4ce3c93d18e88dad617f7cf3dd1e2f7a7b5) (br 96 (k 9 15 0x8e2da76843645f73085b50e1bf149c70cd7a4682f2c42295a1c4830813e1818c2f7170b0f4cc61769ce9d609362e21e38a3fb33218b05c2e0c278e151bf1a16bc4212e17636a45229a9ef139bac2f158e9a7874b7cc838a0d71145bf539142c53c4f439e79d39db04c50e8b6666fc3a8a160ab78d1e7883306612cce76730b3fb333d55053838b9667a28a2e54ce842b9fea22c0f864538630fbde91a2145288be2d6b99e658eb1234a66f0369ce8061bf0f6599e06840c2871cbadd3e6387f22395599b86a9c581844f48d33c342f8b51efcc6d041af6b61ac6a3970bc3ccf3da339bacb85819487ce175b0588ef75e00516ec8c5ef804016b76450b478c011ac6352a2ecb4666fe5167b8e9948cbb2d232538ba22ed540ba6d49c0ba213d60b8d0bf5bdc5b233bf2de9ff96c5e99948f7c58e96a8a528b3da28eedf17760b478d5775efc12298b1571ef8c62317448a1625740b462a9ae3fe31b3e898e0cdf125c538d785eaf5a2702eb43805c5a929c5a098a0eef81e181b8ba35cabd4c01683d5403c33898c0b53dc3fff901a741f3c831d004e8d7b4629f4aeca6b4b85def186bc6db0cd) (br 84 (k 9 14 0x16470bae1fd286755ae670fecae57d781f9dff2d9fd84fe3fda1f8be20fd6ce86c427e35071f07fd96c1e3ed16f68bcf940e2d8ffb2691b6d87f1e0bc46a5b6589ef369bc8e47da16ccc12d4da1c1f0b07f611dece9bf35e35c930326c2d6da83827b657219a9761e41e797b3a55e43352969ab835d7a3ed0fff3b900e241b8b059ad71ec2eb87cf3b0f98e612e1714cbb0db039556c6f681c20a27fb38fd54e2abcdeaef22997022e68c28ab644ccf0933a137b46583e1e07aee62987da39c99a83b097339ed0557126721a4c1e39156cb6efcb7a7fe2cf5691317b14772bf3b623b3d1a55769f892ffc54da72488f5d54fcae23de9de6c535c60c8826bb365da02556b9af7c5aa6aefe638f6c5951be74eb8a23a66478a37c7d133a7b2994da8ff3d14d8d41b7bce840f9d8ea21f68743d81b5871b62e58df3bc453432b95f3878e5cae36ab90e39fa2e34f) (br 87 (k 10 18 0x4202ffc48241238f7fe3f17d92413c990e0bc5c821359d915cfb0d6346665b933a5a93b780484024221432dc9c178a31bf142c8a163274fb88f144990e0a69d0f1b654499a83c140f242ecb369f8359a628d7a469143e1e36fe4c5b8ad49c3507e901d7ad0611a742c27f722db0045a3e58462cf21911dbe200a48c9053a5bfdc8ae36ca8b6d107c83c2a6f05aec6f8b4fd508c5ce8ee2c08746d76e916c6a385d36783ade47c3c3bce2f0c398de97130f738a860d8b45185a0f0b87fb70f3a59e158bcc15dab64eaa36e1e1d6cd0da16aa2dfff7942661f1a160b658321df736db1ff62db33e2e43a0e85b7fb83f6f710347edee26fcd5ace907c1f73ec1bf6b0b6f183b2137fc6da31b4d8550ff89b38e30b22bd866da2a74ef98fdb02c687c0ffaa0d0ff37261edfee57bc1b056f676d4740c48ce8b5ef6870a846de72741e08356c46f6746f2d0846f7a55a8bbf6277fd687e9238aa277061f20e3f0c1fd883e189dc18f883e1c713b72fe1d68828df99a87c54e2343b5efcc72b14277c3f611c50b2a7f391062ca8f8f6744ef8641b331797df5cfe2dffca7f2a737b0d83f6c586f683e5d687e06f86d476b8d569d60de51577f6870e85983d69052d210f27762d8d2ba387fd8543607d1e14c21537f6f861b16db550a76c5a36145ac287cc5f9ec7c54e329e856770a35e7a5b9a5846b516b29188f94ae8ceb1aed5aa9c8eca46c21cb665099a33a5b371a8e7fd20ed707368a87e0e8d76844f047baa71ee6da8e9ca476c5bca266e4bb4674feb66b0a9f866675c586a233a342f2c6a33dc89a73d19d36875eecf7b24fdd74a304f266ae42a71de77ccadb118483def98a3b60ef0d270a2c7cc6460eb91523b633d08c8cf74a36b3fef10c06aaad93199f78747e878e7) (k 9 15 0x17c3c3f4a4d163bbc7b4c5a2a1a478b34475502d1a2b331538b69f0c0bc745e937f694d69be8c3d71760b398d455b342d27aad717e478a3fad17c40d4f0ef22305c69b1ac46b4e86675c7bf781fef46ae5dada61cd29451d6f11601f0311b0f2f1c03175c52c9b685d329aec8eb4687ce0061d15a804020b82f66740b50e086280ad1095a64991da8016a331a9680c71aa1d29c21479323b5923ad0c8f26476bff89e8043f550ea2875b42701613f666008cc370ced6a27941e358c3c454661e8a91c6b3f7e334fe19b4835d8cc5430b5a7b50fc2a1d4f8f274c8ec6fc7a931999a8d594f7898fd8d69e36a94d66c376caa1ef2393c74633f06e3e235b8e379f8da7e15b7eef798c76ec13e39d033c33f8284109b5afe36f30ebdc06ef7621821c219d1090cfca61d5b432606635ad8676f783285af1ce3dc1fd531aa86145a5e2329cabfc01df7fe27fcf94d78c24e0728b5f94fec277fce528656f8a30b8d7baffa89843fbb8c25ceade53faa3f9b184baa9fd9e399c8e61c3c4fc568aae226635e255fe1fb096e3959a37d0ec726da8b4e874e7b439c338674f617f77590a4fda1c550a861726da8de1bf3cb91b9d3adee198433bce1eec0c70d3d9c543534ce2a0ac7e76c27b3b331ca9f0cef78ce53e19d075b6ed243c11e4b4c67b2e0e1f831acaa9a153f0c7fbe2d7cf)))))) (br 149 (br 99 (k 9 17 0x369d13bae39ef8a0d9559b61b07f8ed8ef9869d9bc1fdb23c7811602c8a75eecc304816b687819d887904bdbec9650483ee9505cea795c5e1d17f7b9507f0c3a8a5900a98b1b4ec3b8e45008025ee45d28f74bd8d645c3bdc97a83edc982e478e697194bb4d859da1decb02c70ef15b4a6c0b5c0953420f2f1e7429978f08f1e5db47747d9a516659cc7ca5160e79b6ff1cd29b02dce3008018e2e96c91e7cd92f6edc598a479ac479deb2e478eefe2e3babb7e9628b78e51ae7f8c7b03f9f5c1277302c7359d1acfc4f39c777877b2262ed08f02c0a21e17bbdc847cddf034a3bd96e5ac581609b35298ff951b42cd9fc4bef09c6e40a72ea5b36d5463772988b8e1dc7118ff1718a7ccb85e2e3c37e28ee7f8ca62e942f2343b0bd9b68635e47dba6f0c70cbc39e94f96634fb711eec632f9dcd026bc418e31a96df9b75e8346dcb2da7c9cb1fb16ebf6330fe1c736b867e5ede11ed2148b1e2463a29e31c184cd8293b2769a6bc7ec6de8ce919fb58cd78b52098b642372fe7f1c973a0bdc8b11e3f63b8312eeb1ce88bf68ef8d3eb87) (br 90 (k 9 15 0x26694adf59a22ce0a2fb827c629718ef676827c6094d3bf8ed3f295beb37bbac175a51f61467685df3bd9da1d5489964649aa27bb3a50434bfca5359f9130c965acf629f790f1a56a210a6cfb10a787da29718d65ca58a23cb87eb042326b529f95bd3f8a8554484e210716dfacb72bfd1944b34a43b3aa073706efa111f3b12dd6a2e4b74de3ff1944536f29f1e6222cecde0cf14cc71123dc3bae0ffc7c9e92c216aa23275697689ee203fbb36f8d41caeea829f7e3c0ca7b8bd85b87b8efed12c24714767ee0653c12e6296a04fda3facb9b02a353c7e3a61dc328fa241f723fac39c41b46b38c46c6544db86bc4e259a6542fd63f93824dbaf19e8ee2e17eb3f9500e5c6ede35f76d71cd43009e26c0936dee41b43640bf3bda9b724db25cf67aa9bc7ffb8e666c271b425996668dd2837cc3737f9507c71e622aff529bdb6c8e3bad7b17e1b3fe22307c5367684b4644f6d9d10b3736c5a452d71b2ee0483cec1b7207b3ecb7c76ff04e514623db66080f8783787ad0da8c791e6fb5adde8efae45778972513adc81ca2b4a31ee3beefce20e9a38b541d3448e2deb3067696def37bc14ad9d81dbc9aeff601c7d1188131e15e8981ecd6ff0969b064da24d38fb86c68913dedc7bd7e4577ab8b70f148262a0b7915063cefe34cb9d) (br 96 (k 9 15 0x3594a436c2f3dd0c554107832e6fa09088ff806418b10fdcbf30dd13002522ec899e32f0f77e6ca27fc5b8e21c52294dbf1ce9fdbe0671e98b03a2bde32e0abfdbf8c37c39798e0c24b8a79a5e8e8436a5e9cd0c0303cefec5f918eebb00f3bb7c94f1ce97087ec3bfb37c0c6f9714bec7750cdf553def43e306ad917c2623b21978e7146c631bb984c8cc6ea96eeef7e039acd1ad7168d43a9dbfc929cc6714629c5d11f2deae2a16a3160ce30d46b0ed6f1843b62c1746941a72f5101e2c5518161ed96cbd2de26cc4a544caa22c3bbdd3e3fe235b152dc1e871bb5146dc121cf61ad634803b706b519914061ba7c6844326871a83fb0d36fd5dd55b26a8ef807422f8ec0e8606afd140f1cdbf70eafb0380dbf14e94ce22f01e8c258276d145973609049e887bfcd0ee4714f759b66f9bf14ff6f186f2f4118e9ff176e02f5e0498682de20b7cd00f11fc59ff1d32d8e89ddba6c512860b059d24b43cbcb6c7fcb62f62e342d49c2e13ceecbccc2e354be00bfefc168a170fbba27c118cffa9d1c3b0586d186ca77b8c574d5511c5db88f45a88c3455c65ba6c70e5e3b0c74ffba447a603e1f8c0e47a68cba198cc7348290871fc58051416a71b537eb) (br 84 (k 9 15 0x75b59fc2f1f95b2ee17eff663bb7c1fb307dbe0fbb9aeec5169186b344cbb38e14c3a78bff7d65cb2599666970849b4b64adb038741f907d981c2e2a0786ca21f098542f9766d500fbf645885f667f0ab617591b11317b33a397f0e3f9bb7ec593a593f166dd3438d627aa82fc49365b2174f3ab62d2dd3c3ba0f8e0be4c270bb55a17f60b8dd324cfd3c770131fa9efd9036e7d8d56817c9d305f267e9e24f7c49bb9fa9d9741e2789e9987ca513d0bf9b16acdbe5c35df1dcfd4eccd317683b8cd936ad062e203b90c4db4c9a7eb42993ed2b6636951af276d27736ca1e3bc2ff6e2e429db9adb648e532f5a5c7b0e073bd90e6d950f41bb6b3e6eb16f4f356ff062a61738bdd9b54589bd7e6532f10d793bbd98f4453e2591907822c09b75701c4bbcb707afec072f0abb6085e272283ed02db43d17706e96dd90d41cdc5c0e89ed01f6a8ef877fec4e52b7db05e8befadc87e52ab864d9c4d41947a68651288c4ae7a190f5dc3a7832770595d4aee7e75c509d676cae3) (k 10 16 0x368582d7e05ed01d3cbe1301f6807434f2e171c1f3f9b6d1dffd045821d38e3de9abb780b21d38f963dcd65eafecba31fcd9dcf7bd07f6c528a28c61a9e1c4f2d1ab29693c5469df1668dac69e6d455a2a5e05d982e14178c632a5b16bbc82c2f571ff775e5c883af2d85bc810581a9b142d331362bbb78f6e4a54f13ce1e53bc91dde0bad278d519a51177f21e21def30ec37dcc51c8ba53dd1bfb8cbee89c58b9b65e3db9278a9de47bfba3707f4ae4bc42d29c7bc77a0f931fc5e5713fbdfbf71727793cb4879fc5eef72a9c77aa7020bf58742c2fe7663a79856d96cd85e424e17eb4c42f06de05d2ac8f716c7fcef592d2e211cf783668e4bdc6dc9aa818f784793eff677cd093eff63e150a96b55965bc600cc316c0b936ad3f1d71c374a26237c9db0026d5390adeb7d979b4da6c76883bec49d18296c93194210db6fe36e0b05e516b8db05ef435c53617d609fcdd71406629b3aef769d78cb241f1169982c17060bdf0e4b4bd446d035ec5eb0bc2f6f2d71b76e450decc4f43cdb45fc5521e37a28117e325ceb54b1eedf3f353885e772a38a1b36c1c65a3592c802b4b9d001e666ecca8739603efd92d952ec3696b76f3085fc9c6bb311bdc46f7b306f3a8facb82b661cdb2775e305dd2838797683264b0ef1db1c4ecd7de4b1ac77f75b10f411711cd7c317fbb1905dfb72d19b534932daaa580ad1b7f8b9b64c5f9de2218fca8d18ebad85fdc6ad6131b67f6ff305edb7874ca267bfb616c9661b2e2ccb32fcfdc77eb20d665923426f97dab477170689a536f4fe345edfb9bf8c59ef168ffdeccd546f219331b4e83b7dbc4e91dd0f0dd998cc7ccd67f98e0958a3dd191f685c540f8db41bdb960cda6bedca235ede19b58e29b43bb81bb3411dfdd18ee59966312fce971961f3a36390fb79873fc5bf14241997f8b9b06cad998c39c64e2cca9b5bf08683270349d08b876cdbc371aa2e741f2bcc37b6d9767bb1c50b7b346c62e6c232cf6c4c466cb32e77afd89))))) (br 85 (br 165 (k 9 14 0x16c9cbb13f7a996c5537026f8b275dc453a3746b40b73ce975dcdbbe1f838598c3b9e06ef25a300867b7cebbad1df681d77cf038925a3b3a2011153c4675deae4e530108df7eef5727b306e8d130dc8764350746ba87978a670d696546ed0cef2db790f5302e4caa049c47b3ec906cecfb6325d8a6b8bc46db44551edc73daf79bd285bee156f91e33db18434f460073c4e43f76ec835bb11ad811923c19533da4c0a624315594744939b2d96d68eaeb08960bef030a1f9e418671ed47be7df7604819c7458fc3cc1e070d0bbb45e74c07cf03a9ae80f8cdeb8cf193bd0f118e1a1e866719a603ae8cf6a3376746a38f78878379f76d4cf4c67694c1c6e1b8324a780a5333e5230df7c07cf4514d3e653ae331745d6f1b875ee8eeba1d0f22917291519c353e6df12b4b8b210d0f122cc996da810d81317dc3e50a969be37ee82c6d1e06e0cadb2d125b05ef9834b7d074a04b25a1d546a3521c765a592d2d99fee5beec99ee5a24ceb2e223a2db9ac782d6d322848b5482cce5b6e45b3eec61cb833cd878f03e521d85fdec85c572bd4412a713229eee7d9775a743645a51682dceaf430a99eb41280a04a357bbe4c5a9d9765b57ab8707ae79e172760515c63da9bff) (br 189 (k 8 12 0x163f771695cb3be8797804b4b81607cab41d8982416b6d46fad0f94b73513e9dea1eba2785b27d943e9817c302786a28784f41688743a8c45462c4d988c536d856a186fc4cdf90cd44cd9551188c5b1b6abd133c3a96152d0a97564aa9601992f181467d9f7155689b307b2aa76ec807b7c477a6d0da66c1bc26f655c6c24e6d23db48ef43a234191ef723ec9d43e98a7ee093796f4e3d5c9c0e9322d193e386f82954ccc55e1c78b3b2ca1c0c1) (br 181 (k 9 15 0x5b08bed1de88a25db2f94b237e4c82a96178a2786228953b732b187772cb288a16df020b0f4a2d0254ab4a503057f37550f77a1dcb8b1d196c8743c2e3b9df7401371bddf02c3d2aa83fb58f074607414b3176f770df8f141e94dc160b0e86e2ec82514122cb83743c2555dd6dd96c2d1766038effca294c9ec38a71e9945258b12edd281d8763ba37e31a31555dd049f96455846aa69f7a2d2969867a30eca3bfdba2309070ae8f2887464cd281e2c174674d7a4d4c6a1c26f6ed74da02ce2f42eec162c81b7af16d163ca49607cfaf4a258dfa9859c3eedd24ba212cbc3a26cd4a2f62966cf3a3029efc59701ecb1b0a333c4b43d7659b3c87c05070cb127e2a955a0b22bd53b4ddc6423e2a794a0e8cc24bc14a5090ba8b5ed44791976bc232e269dd88c13c302f5f4a091142c48cc2b9f665b615a451ef9fee874ba22c7aa9680d678a7f7602814e5cba05c7aa96c1448aa8291ecfabc8f6a24e0a0b49d5ec0a353f10160aabe64dcca0b550e478ed3fe861f91f83b3c83847141c1fb783ddd705d18e832b3260e1133b64ae1de1adc1d1a1e03a36d4188a8cbddd3328e9188cdb97388d8d14462e3c931b83fb2af53e3fcbd2957aeb8a2f4bdf78c38192e746fd923267288d9d331e2c0c1) (k 10 15 0xbf1e953191bc6ff744771e71cf191b53e999482bbec892709c3ba94644fc49e04171b666232d06fcb81930a65f896b5298ce5c087164e93c52c690ea6783b2d96c589f8ca55bb20581ebb2622e7b52708e98059994dfc19032623b022359a61e0831d982042e07b21b5295fe0b592d952709c17b614db17fd6aabefc1908e08106482769874aa6a4e0063ca453469415125a02c21380c1828615293f78cab7e831524c3ab7f41e791187ce1ad97bf10166edadfedd0585c48ef3b9e0d856f628e87eef4c8b5d0b4b83b1ccff72d5d90766d36b0807f804c27bbfec832617fc6066ef091904ad2e33eb8b45beec982d9d334cddd4189ff7e05919b119fc245d920e31bc1619d30e8b4d812fc016dc416f1fcdf1e5a24828f0fc2e943b895a042e3f1d208b3755004ba94aea62d05b1d2c723cb68b028512e83a704248e120931c798db757756fc67e77b4788f7bf4cc709e623c8a59f442676632b8b83fe1c2e3d97e614cb8cc61d78795301831bff8f039746c0cb086ffd183377807f97cf6b7629b09441994f5ec282592c984a89828d796c2c4c15694ca7046109f74125a076a11f8c8f41465e9b02dd8161c0b0eaa1515676026462b9c555a6fc0268b64552a0704c154eefddfe865e81db34c8ec0c11ed651e5c2311b987039cae930bb5e27b1846ce8c25d68c8b467a36d4f0b4e85a8db53e4c234f169d6a4e6d2da309ca96c2e8b2a05ae8656c18045b5aba294c36e21e616a4e0183ec4130939662f41b244c323093ad3a0bda839bb743a5938b751dc10ee3bad3a4ffc2efe1d741e05a1ea61244d8c3b1c363b64dff0c8a45121dcf0e826282459bf05a26264597b5dd0e99f7a16f58b5d9305c4f17bd8a3099fec986e66d016177972980a79b2098e0dec8f4c97163bcb4483be7c4dbc2e234cdbe04edb8c22e1b79064df3a0b8c9bcf09f4a1bff308337f2f1ed4412e1d007bbf0edb85976050596e165c47d2a0c731b7e8816c6471ffc25efc2d127e7f3fd2a0cc87bb23b21e23c6480a8786ea32c9d120e93cdf8dd13eca1ede4e0bc57135e1743fac0df8b5f779ed4bb2ed64b9151c8b1e9e30a0c23fa71a7952da285d1e9e76982c160788d6fa42f098a1745dd89e4797984611159f66613a2786b453072e09533a2af5a2d37ebb37fe864a7)))) (br 77 (br 165 (k 9 16 0x390ffb15164569908139b8a1380dbe39e3db929d91095520a8089ce5bd2c1fb7b8aeca63fb25d89dc8426399d951217f4a1792c2518168d4768128c13649972747dfd31d62a253b5a1108644c9d7204216f53010f76762407f899156f5d1b6d896122c2f4d7602e641d8428cf77f2e517fda213f14c7c84e5641f212b6c048f9665c85197eff1467775e8097432bb1326fbb722cf3c43dfddc036ec9d37fc31086bbd0fc2e940804658109b20b294db1a2827076e49c7112027b80d90b629cda94aff552985508259380fb009572531ee24fc15a635bc020f85c546d31ccfcb6363e873802439cf66f2da990e74637b3d92954cb605cb746d7202fe1380b2c01e180738d1213808bcc9ec342315b63b9e8a86764767213b78e439b65bb3cd45499c8ee60bce8c529380b915eb16dcbf96c0cc97c9846da2c476c2cbdfdb04fb9d055ee17a536528b8b1dbb0b6e4de87932137642212a265c8128dbc84f7bb3aba7112609cf9d846da6c760eec640965f64e976294d9ed976dc8324c92e96ced1c73c6f539923b3db935ede96086dfaaf6c625193899986530aa1d89bb08c550edeeb626762d89e3fedc12d53a1e15a6021492e94cfb7883c09129d0f294f76c9cb64605c8136f761cac8a9e5499e846b1ad968c5433cd8cdd84ee44cec0ba2eb3ac3e35e7a10656cd74c1319a41f9ddb1080b589ce0b3586e021b86768d61b9ac326faf3f8b5) (k 10 16 0xb22a4f43c040ebbd916cbe50135dee2c4cc4eda3fe213dff8161d6058e016251b78753fdc476d0f5d2643b4cdf020b229dfe141e6bfde41666cb3168f0788d0f0df8e68367894cdbff0614783cbd2aa1e2643a26dffc3bae12c03328794c4604c687b0874b81fda0f8af36781fdacb32954b0b87d943b1399ff6c308ba985c2d6d0f4604a2a1e742bcb316b6633acb81e1bff74094cdb9aa1e0dd94496e65bbffddc875b40b77ca0bb2264bc4bb32130a30742ec91b02832d9f697b90bc86c8398ed4d8430a3439e1bd1804df645961729659b19c43e7b23b2c6c224dcff99b61325ee472aa19e761f72593917a83cb272aaccc52cf4c30ea9cc80c677648c80a462a7876e44dbd7007899b7943e7f3ae44d2cb7774d902c499bd2cbc1626cc2584a1e84376d984cdb0a3f7270c2424e075cd30112c24da39b6c24e6fc025ced30938b225085c542c0aa8c2393089213384d305554e40b56b13cba37d6e9b913cba1d1727b9ae39178c8e4735d9882aa4253493eecceb22a4f35ece0fd927938cf64546413e593dcb58f20c97908da4e729e1f821462f9e21fb4e81f611710f0ca1b613e945c862b5a83c192b84f3b4dc801ceb22412e4095915ce7232d604dd8bc195d00c9d7dfd304a6927ddb9025bc3b9c0f89b22a5ea78b22b9c64a6e5acdf9d6123d909cb7576ba2885b0b4b6f4602879cb5c83be182317e73746451152d864ebefca517a640b933885ba25a659cbc6e8c2a5266d97b910885f7e216e82db4961d992fb22352a79394c2a8499216e8853eee4c466bc2f0921e4261b24e33d336c43fdc990e89aee4d79be30dbb24c359711907485bd7412296dc18a5c427d82c30b693db1f16e64eb96e95ca4e39e0b1d9934e530eb915ae26eedc1929ae99ecb12ec8ae20f048640fb2c611a25ac360cb59509c360cb581b39c0376455ac673f88bd6b119ac9d3c6b733c804b66ba6a44f1705faf8e78f73756e6bb30eb08972278a9348c39fc4ce8436b73c89bb6a4a7)) (br 165 (br 69 (k 9 14 0xa64221524b1c496c2299b63424e7b172d8bb6b09131742b45a022e23a1e35008719b08375a020fb089008a88f89699cd41cdc5b98daa3270b9488c9e5b14050d080415a640504c702009844ad9303e3a042eb438b4175b348d7ad6b00449bb51107929c0221e20121120c81315cd3108240aa8136c0bb7895a064536cbc362408b6e42e334cdf170a96db43261738a9b08371404c22d2e24b62e85a94ca542395a16d85c810efbf0d696a612d1cb896c206b7c5e2895a670ba79af5a3ddd7150d084b53613ac168f1e5e125b0ca103c3059ccebac5a722d39b733c3fba2db901e3901eaa3901e3980a2d136e05ad33c2ce8731b98580f6aa4da4794a397054f6e0ea4bc43c13b90d4683adb301d6971314213cc782d4adc1990b5e20b5adaa5d70a402971d8a40738b72a478b7bf110f092cd327056d9148bc7dc6e89d689d96c50107c4fc73c8a38c5013629c5278f0d5c64d2fd512c524b8ec524b099d893539c12a63537e3b48a025329c50dac818f12730c02af3b29ad52354be63dd423dfdd2e499a9b88a24e28a6e039447a94d950ee2d6f5ff) (k 10 16 0x11260e6a05c86a06023ccc3149e4d63bfe1f8a62dcda0f0a508c2d29c0807f87055485e04e2a2d7846d6874a75d8479ba90dc840ff6b9c271482937c49c47a3174a929d0817378cda85c6d2fea8cfe28b4b4cc6528e9743763503a10431f774ffdb8e5c45e0ba42687b781d4f378185e53ff1499e2179087256029bd4db875a1eff325b8ebffba1d7f8a109d7f521c6781a282f15218fe22110b5886dc8ece5c4bd4b5ae2101d0bf81d6893988c54490bf978174ca20713348ff1ea69905a5fd8571b689b701e61854e7587ced790986398626dcd7a7d70b5fc383f4c1334c9dd85eae039786abe7298ce432e84b5fe3ca6ff3221e175910d3c7247a1a1f4cc1e0e97432ea101f3886bad03fff7441cd206647ff0e184c3cb9b688ce9db9af0df9099fedcd7a7d7bb0323ca68e5c4c87fe3d9ac7a1167f8990e6aa776726f0b9aa3756574eb0eb4488f4ca39703ff3d8a85db75a7b47971649877675adb7fe26b8f7f64f1c83b4dbc497c51960c613a4f31a101a76d899831783c610ec70e8923cc79e85182413004c3aaf3ad53b5e06b9db6f076db185b58f0b61dcbfcc823831acee71adbc4978103ad6de0eb5a78328ec6ae583eb844dab78488c9eba278ca1064b66a5b0bd790f7204172ac5049dc3bf359973a730c9af1844b9b6b48f1bf4c86fd3330c6a994d22f8ec77269e6eb5bfd2f860d5849c12ce1d4b5a2dad35819364e842d0121550deb42665e5b61024c313cea19311508232f720438d7b0a880449081b370215521b39139d2f09c1c853dabefc13cdf8129635098ad6844b22914193a962568e6996f3c9a8a2e6eb1ccc9790e70bc1882f0791813ce240f0c1d120e048b070205d68eff0f0112d4636a0e840e23cb44b78f6521b33cbc512d4df17436e08d8e8908735e03329f7601350dcb6050926e20dc59ced81120851ac8cf4203ea9b10f30e357308c3b88d5c4abdaf3537e063c8a80a6a5b022480a020dedca5283d93acaa92f0864c5e8b6cc53acb42f4daa9689f8c0538827bd8a8452638ad44867954dfaa55e43cc33e3c0ca6887b7005e5c413c986c0484df85a85544a5ff1686e13fc3a162df3307bf8b0272cea58744cb916062a74c81bcc0c4dfa660c4c5e199e1647c5711d6e6a9c80adfa9c5330c17b99905c277f366d6a82fff1c502f2cd51b0ae35226dc458f22e79d6e663a2a4cf1539bc2f375233084df383545a918edcdf144b505ce884251bf8ce7ff773d32061788cb448e627fc505eecb616512eb4a3fd487af3b)) (k 10 16 0x22fb477a2d97ca22890cccbd5d41e5937e04e5b1db9158c3bb822e58b11a5f28eb026d0f4a52a0a52ff375511e246db21c43c742cda1f3816518762409b21eb82c421cdc162c8701c4d7775b766d67039d6db148a165cb2db6e940b2cccfebbd2e12c0458cfce76265b309173d1e574bb28c15b312d0f2c8bdd8e2bf05955a2f4ea29643a177190da5ef212229d2328a675e03cc978964cc5264a84b8ed33b50fae0908d9c4b50390f07689875e1173ce8a89af76038900ea5144d718413152c0771126f81df7eaea48a965eb4679925897af0d4c68a1d46b61df7e0bf58c79d1e67865e04454b038966ff3cae8a1a1792c6743d944c281d84d4e93418031f9c4bcf14e05a295e1dbd15cac690e9dc6fa71873cdff33881cdf86a5eae3b9843a9059c6da5ed0ee478a7167138893a478482d487a20252dc45385225c614e2742f8a114bcdfb5ebfee48f05c4b523d83daf23c8c55050bdd89020916624bd681d9e4799c49ee0b45b21f9816c624c616c3c394a07018f2f3899e8f139e89014376a4502333e3d7fd0ca639230b5a33d1b1a1036db5e1f0370f6be3cc79ffcb22a0d5a2341014543cae0d45fe0394ae6a43c5bff952c0b81b6590bac93c0e33ffb8b60e043f5a5917a641ae355affe773c1541ae1495a602ddc64d7a1ad19d98c2308920d9cbc6100976a74301d080c100e0467a19cadc3c03a9c096660e6a07835eccb62d119dd0e1ed4edd6f3f8341b87f482c0c0f140403014514e41042ffee37a515ba0bd307698750bfc1452c8b81cf053cb279d2e1097ab8a96526c36c3a5a53fe2d482fcb8c9c8840609af333498a9eb8ccde4d7fa5f306b4a2153375dc6417a617b5eb5c83b4c8609640b4587645a5226176dcff168756d0a08308d5ae4599945ef465b31bdb73fd2c230e971916899b0874bb907698750c107b734b7a3a3dd89dbff9fb43a0be5294dd541bb8d134633c9e742cb8c8328993c5ee38a630e097f170409f83cba10b811185ad085c4dc2e054ffa185c61118e97a6294c28d698c1f462e046a1665cc6aa29c37851636bdd1f632146c50eeb42f1e77fb9eb3d))))))))) (br 117 (br 132 (br 138 (k 10 18 0xf892b039fc4f787e2fff6a0f83f9ede911a843d08afd31df4cac731f9f05ef442e46b1ac662fa7c2de0f8fe44eff70e86d09f8adfc7f3c4fb7bbd5dfc138fbdcae5d5c727c365f07fe0fd2d58d03e4e5633dccfd08343e42177b8687cf456bf4c2a89c88aa6fff08525f8f8fc748f8eb1f7b9fc8bb8e11fbd178e5329ab8ffbc42ff220ff4f3088227e842277731f17e5c22773ca62b0a707c75df809e53ffbbde0eb2ff222b7f1fa58d7233d2ce66c8ecf5e8cf1ba27bc25e929cff31f19e1b1fef0ae4d2c5503a993cf8d479c0d419d6e63e3ae403c03d480fb488ffcfa41fbf8703f0a14e474c9c0f8ff5e1a2974888772d653298f8b8d6d8bfaf85cbd252703728de6e9cc34f47c5dcf0860f577547dee0d29748352dac1d6be9635ee5e86b98f92873de2fcca07a906a597560681e520720abfb42fc3ea42e96ad77e83f0ff301a3ee437469b3e457974b3987ce7a4084fc3fccd84d8f9cba90dd05570d627e6b9c17cea41ce7ca6d854bcf057f589c2ea6e72e2ab2ed8e172108474fde05c3c4229f0cde423f0bcc77e67ca092f87799cf3c2886fe6e8dd59bddcf26082e7f764c1bbb113c289394b1a4568bf1df8fca41f5fde85204ef5622e8bbd48c15ef7548579752d58b5dc7baa4965a5f3c70de918993eabb55485d4dbd4b563bad8e231c804ef54ab0b8af17c3e2ea56f3b27c8650fcc4eab54561f83b5976389625b588e7c68daff94fa4213be81d0de842aa2643884493ffe107c1f37e2bfc85feeb79fdeeaf99c37ff20dfe25688459b9a67078aa4e70a1fe37594842ff74ba1ab5c910697a2f49c8e1fb3cf945ba91ac0f2ccf903d740f86afc1ffaeab91d17e59b91c89dc39d69705eac73fc13f09ac57655eb9fe0cf7bf35ca67badc81eac728fbc0843b9fe47dce1230099aaa44cb54995d4d4b56374de9a1abf252b9227352b6cfb) (br 134 (k 10 16 0x8feeec88cf4f06b3f3976f84f22dffe047e53c2e23f5740d1fcdc32a6ccc1bd60d12440d6a94e3896188373a9e797e10dffa4a22fe11651334f5d09c4a352f90a840d853cfb23c253210878739c270915a07ad4dc9993534f15ddc23c26bf6aa7e232137d9fe8656e8539c97eae90a2880f192aa13d9549c08e0f8ec33f0f7b8ec29c0ffa3bc4738e7de0df81e469a36b14aaa2ae50ca4555184ff7f87ef6df09d186139fb7fe85dbe113f4208c76191093d37f05bf353bc693a660bc89fbfec411ce6fa9938345c45089927398b622723fd5467be9f40f2e7d1384eff3b09e2fd890af64e2aff6a21d933851b7ef3ec691bde10e6717e98bfd435f6fa5aba13146d6577d3e9cd6afbd88fec35f6b574d62d8d27e5d90a3523ce23f6061fa58d46b9cb5f5747bbb236b1a0427f9ddf94470d7dbbf3f281e239f919eef4469776b0bf9ded56efdc67ad15f9fb2ecf95dfdbd1681fed30e959c70d6f5a7cfca61e6ab40db34767fd0647cbaf9dd92d1e72eac7d35e1addbe73a3221ee8deec8ff0fc46347b15eec979d18a64bf4bab088770d41f07918ec0d702a1a6efe8ee3d8c9700f0c81d4e3b229e0d0375ff2070199e5d1c37381381910994cc9fbe9a36b3a0adfcdc74113f7aa873c5bf018773dd4fe44694cf9429ea8de079e0b8dfe5946e7461f81ff87e6f0cae88442d307fe3e5bc32ba37e6262fe3e5bd74263fcdf3d3c3f2c456363ea94870dc37666f74ff3c3f158df621bc9f3398226bcf027de1fa58ac6f2637e834355be78683533ce2a84edd5def83503534c2ec52ab0527c290a346c5270bcc53032596ea73cfd69b) (br 142 (k 10 18 0xa60def5a94df472ce37d3221c5f95f3827f9a73e1ae997ad447afd4ceb5be79f1c8bd27ce4f84ed74c3f4968e71e0bade5e2dcbd5f86e4096d5b7358f132d53eae97a6afc3515f99abf7e4a2d9a0f4c5f15f98e74ce75c973ba4a5717ae9d617adfa0c382919a7373ab0ae069f4f0a45e6739ae9e339787ce6534d68cf67f70f070f07d31d6de5e9e149785f1994d35a29734cfd77e2fc53e65337e33039cc8867e4394f15e7eb4611de72fc03a670cbf3a699bf1984e2fb794f9a6fc86f8ec039da90dea71d8a6333b35eb8f3a61e5f976d42764b2bf0f2fcd5bcc3c42d473b317f36c81cbf739c675baec0c5f996f67c395d4b8f0f2a497f4278c4214f5f85fe66a0f4c03c9612d583b58dd3fe052dc0325b5070d86e0e2be6cf8ac7d13f87cc1dc84fe60f4cd39aadd7ee05136ec96076b1a839b84ec1e2be7c67f24d2783218de96e4f87cf9403f878722392fc0e6b9c0c57dfd68c6777f5948bf6779338971e67faac472883f0f13c3346338cc578ed77d71f3e23c9ebf11e4f1994d33989c23d79c29c74f00c3b96b3a355999e683203e61cae9b1340cbb3078192c6608e701bc8b777ea4eadcf3ac35afceb13cdef5a87081f9c399d7a47abfc97b967c6b032253eaedeb5338a57f3e17a4f9c27721fa4b403c47cce67deb194a73c637a3adaa5d0bf99de1dc91c8f2ee86bd69a0788c6b9e8f7a2333c8faf9e702f6a97535a9348a5aa9b6e4d5b8bf9afd5877e076b725f8445bf463595afdd50a133bf2759b783fccaf37e49f3eb59f5581f5fbaa15afce467ac11678c4b367e7159bd7ea42fbeab2d0e55b5bc9df608f58bbf63ac8a3c7cf8e6eb8f7b6b074538d7299c72bf8f2397fec2fc0f0bb9fbc97f558e49f2704e8483a73b27ce4126abf8f17fec2b5fa9fd0d80ee7998d477f34de67f2013930e838198348afef2bcf8cc2b0e6b973a31764b562689fe4f27568d) (br 94 (k 10 16 0x3375e72ec19bafbc97f46f9bf3b4f075c85d1f379c436f83e6fe93e9aa21bf91be9e708dfd1981faddfc618960ebef1f1e4eb9ce399b3dcef4e12e81ecdbe005175be35a577e9e163de4b0b1ef258017e8a71a9fd3c3905eac6e4ce856e1f78706d3335b5ce1b0735fb94561d4b20167e3c266e40279cd801356330ac7e17984a36d41f3b76082876b39269379dec2b13d0f99359ce99dadd81836d4ca67199c30dd290c2871d06e1c734cdf2e473faf6ce3a2cf3ab6b328e7e9b03c3ef3561b6a065c825aceddf78be359beacea599c564a1b9cd4537395d3403f563e348bb2b21707e707cbe5655fe42d38050d61fce676e9b9f4608dc896348afdc6c0dd3518d25f9fcaecc42a79e119d214cf8f3dd1f333b2bd9fdd8180ffc37679d0843a315b2bd837fc5d57f4fe9fee856d62b8d2f71bbbef0f25ffa04b4ed62533cd9d1df9f49e5b0a513c97cefcfca267ecfd2c4623d7e47e78cea6747579a380514519d69e212b8f8d267a3cdcfbb81bad854795c85194df45affc316bf91dd89e4781a14338431758477627a1433e8856fdd66cce1386f3e15ec0c5dff33d19f4df7b53f9bee110a186b946e6d68428dad372fb2e706cdd97e8b4372ffff67e27bda3c49c7f509c6be191ececfa51ac9e8518e15f3dbc8b153ce3846e4f2113c7756fccaf63106f2bbc986b3b0dc8f3819f49e677d55e70ecc4e70e8b9e0f10a06428fd2f7ff0e09f84274f0bd5d8fea6501c9d3ff8ae42be0e0dffcaa86a356bdd91ef684dc0e57a64e8e7c13a30a6075c8473f95d89f7d68bb8f6f85f078ec12a64e8e7c33d721460f944dd46375deecdc518547944dd13bb97623d5729b09dcc7d7965a2e7f9fc4e1cfd7fe19fc4eb104e9e8409e1a7cf6d6edace91) (br 122 (k 10 17 0x1c04d7ef70e94abf1f166dcef0e650f996ccfc703e2966d99f15a7c39fe4438e85364ddd08adfc29fac47f0e56599d1f2efc67d9e1e4f9fcdc2a78a56a27214883f85b3e107c59ef864d90a45681f0e8d28051583e752c6e887f33e8c2790b507df22919360fbe432ac199fb2650aee6dcce1e6919ed4a60990aa50cf2215488d661b1d85a244fe0da7cf8cf4c386c42baf3a33a3e3c88c3fb81bcfc3c0266ce1230a7e3914d0da8b343149b3f120f42919fb3cc40ca6597bc7824b7ce3814316b449f27c49f8e05026eb0fafc097547028138f0d64dde352b4b858e2590b1c360ddcb3e3752da8976f640e3e78141ab7d9f9429fe7965ee3c96f9c7d1e2dc7d48a41fddd14b53f16462eb0ad4f3948fafc70c3b10b4457c23f1c77e384bf42db8f8ba42f086d0a1bb2333f0bbc31f3e5dd288132fc0f9e0265f8840c9767c97eae79b17fee02652295f96f9e3e708aecbdc6546e17aab39e49bbc27b54b04c2ba2e11f8e988ac6ee78d4216a7e14912eb7f083fddd258a31d8bbc2d435cf3c8ad2dbc3c9b1acd9dd910945aab88cb236321b5dcf33c4e42969e01c7c5d3635b39e23b79a9789ff929a6390dbaf4e0c95b5ae33f0f087774d61482bf885ad93fce063dc6f3be976384fd486e7cbb164fd4eaeeeee8377622677d0d87e14cf6548e8ba1c425d04839b9f8ec08ff3ab70702336c8247c6e7e763867cad2d637a2e89fc2563abbe1d59f4611a146229e1e358529aba333a3b4ec42d63fac6b3bd261ae9e13702984c6f5716b8709b59dd0a6333cc99491f3eb7e03e753eb8e0a73baf553ca2384674c107e1e1c36b4c199acbc735e142137d329d12ec4f6f2f33d74606447d199be294f7a108cc425d3eb5c765099c2de42b7e470f043c244df077e96915bf853f10a2147d6cf0263eafcfaefc2f8526844bd1b54c3cd795c234d6fd3b41cd20be4c1cde2d23214a46485dfa68670daf79031ac8577e61e855bf3f361ac457a3590bfcda7885b311e117b7603a0a434f21228c3fa1918ff715e151e359a72edad3e530afe62b5560a1b1efcb157529c1136434fadf9a8f7e589f49f21d35bf4ecd64c9f16a1b79fd3e1d3c08b5bd047e8711cf83235bd566e2195a4c35bd071eeaa97aa69e864453432b030448dd52b8cc21a35ec2cf94cfa6f3f52bf6799de4b119963c274f9f3bc859f3f27c1c8e23033a377614fc5a4f19df4393cbbde4b4f8ee93e67873bd3e7e998f8ef1aeecfc2ef78704f76afdc5d7f1e44bf94f12d68a23fef25fd13e3efa197be536177353c3bf4574f2b8ffe8ae747eb44f1fc6e77e8eb3a7f36b5441f0a2ee7cfe1c299fe4d0c15f773fcc8050de4d3e763bde3cfe7f0e47cfbac6f29177) (k 9 15 0xe2bcf9a93e1ef4376f4e8e6860e1d5bf0e90bcc627317eddd75594434f8ec2f49265f1b85ed45ec7a64382d6f578f3a060def4a299579f133c361337873e5950a763910934f215ab3e0c42409f9e66eb04ad7892b95a5c29d13b04ceabe49a4b7e2788488316acee15d7cc32b334179987614027fc9f8512993e422d7c2f30e3e4d07039661dd3aa5f9cbe799a15aa03b781e888f5f9b7a27d3c0fcf81c481c9d8ff7f3301c7e179d9038aef43bf3597eec078523cfdc0dd3d367c7ccd3a354d09dd79c38445b919a4866c39354eadc1c7c7f0fee298f921b5363ff0ca6de1b421c1bfca99c9d221b1aaac2bf93a967c82783d1f9c1e21b767c7744310bbf4f84f030fbdf9893e5f9eec1e4ce98bf2661d212b2da7e050dcb4439f10dea87defcc7e46600f030df780f9c671ddf9533923d7cc4fb55cc853a27c1daa3a0600f0e1be15d675cc7ce765efec37eca12d556e19361b95a7c1b4fc764b6e86c647cf028970a0af3767c5697f3642ecdcdf89984fe058503bf8433e0e4d1b6a6ff20d50f081c036a6fd646f4565a2b2df5459465aaa5e8fe941f0acedb9fd3e089d030e47d38677dbbc3d3e033ea59f9a7144963e74273ff02c289b3e11cfdb93e1c2dc3d64fc1f074880edda700c38a7ea806de7f0a27d18e832b436f75633f9058c7134846607a71fcd9fe7cce03576e0dd01ff22217f9f0e7f06e6d0ac93c094d36b4224b77fd3fca2d210fd1cc1ef703bb0dc5b9d1ca18061ff9cc9a06b4887e358aa6e747bddabef7977cf)))))) (br 124 (br 136 (k 9 17 0x5e81d961d1fc730988fbda176b8bcaf96f60c4067e2c3a13cfc673a653ff7b43f132bb5c58993ec9838ffd89abf1f8b18bb99d4c2797cb1027fc22834c7200cec1ae208721ddf5197057a410e12e09dda20d312ca707f8e4376b06eb7e8ee0dd8b08fd9d21aeed195d4648b2f4a66b24a9c13a28c90fb5df989a7404dd2d499599dc07ccca821d30a86771af573a3aa77e7051fb26838ad0bcc5f8b10e07e62c45685e726441d58857a1d81344f98bc10cb7ad42dff33a97d499384e1caac6b0a7f32ab0752709acc17daecc5577477606387e8bb5ce19259967c3fd2c7c9d48f3ab49038bf37f85f551d1749a7045c780beab3bfe3bb2c90e3f0b32ffc6e74caac6f15cc82dfa26eab2ab9a066decf4c0bf1da26935d4ce94cfc6f530e16fd13e6e1655734c10ee9e3543035bb412e3522ea83fdb95588f6f0e46f1d8ef24d6b8ee24a79115c1a64ecd669d0313c1932ff358dce8321f4d430db10623f9bb72abef0d68216ff3af1fc904ff3a3e47f24462ffd0d2f3c991245bd8c446535793cc3a6739d756375c327dd0d77a3a461bdba39e1929614c1f8648efcf1548f7bcd5911086f30f25d721d89d1b1a6428cf9113e54e26ac14e3b9f996cfa7260db) (br 138 (k 10 15 0x75b4274ed1d915bf5e4c9f83adeda79bd0d60fb3c0fef07b324c898a2643a691fe15fb0d3f9355911acba07fe1bebabef1ac275d09ffa5e70e714960783f22e92c2e8957e77a74a29595d1324be5bb06988a15d783f23745f820ffce9452395d560d3cb1748e188d6e77a072bff14bd7fe91583913febd83ec12fe095d0249c5ffe03e4e4224beba967fe9298a767cc2b2ba125036990c4e30c2bae42a6ee1ceb90afa5c1ce8c6bcba24ef25e78aeb8993f037bc491cfeefcffa722a0b5d312d1477ecb0ec5bc9362553734ecbfdba7c955fe0d7cb238bbcce615bf9dff30e7e0df0a2c6569fd537c70fcd3e5f3ae12809a761ce6d39af2d1e981f4995f580ffcac4ba0d20dfdd77e25b5f31a413fa581fe63f1defcfce177388445b735c933cdd229ad9fd667f3fe2467ff379fc9342641bbf67f311574ce12e7fc9c3824d7827d5272488d25ba2b276f0fc77f97ceb84e575623941faf3bf2cef0ffe67db905eac6f2b00e12df248eae30cfc12f3ba7bc5b891bd2e495b93388a241c4b4c88aaa25a0f03b16e24258dcf42656039f8beb707124dcb22a642a915bb6e1c2f37dc0507d9e071a265ba0f9622bfbf375329a138af374daaa1fd81f07cf448dd0f9fbc4b0d3dc50ab24be1daff0b97c5e6b1ac2e925ede0d0f8fe3edd068b8347cf461fcc357f3d3e102b7fcb2ff38d10d2313adb5e5322dfa660fd8e4d6e11f933ec6eb3e791c6597e83ce348e7e3df932adb7d82e77e29c0fe3baa622f95ef3c0fef1abf994eb72ac2bcae12533cd82be16df61c2b1cef79e1c883f852fc3f14e0daa23265cebc6eb3e5c738470c34a3e70fe64fe077307efa4e1379c25d5f092bb5c49c93f3fa4e7b90fcfbf2a9c9ba5fd) (br 139 (k 9 16 0x57cef65c2edbc21597104b9f3b628188efc0cb8db6e6faa78452f6f05e5c3f9c92e41fc9e106b37d514f901e7cdeed4fb31cc0f2b10cbb8409e95982434bb90f732e714f93e49d5cb3fe4504d1575078e5fc839f622c8a6cad1f589607797c8ae215dfe5be8b7b09d96fbd4ae57fa570dce730df6adc84e0b059fc9e10af6eac13a1807abe632c0c830a49e623f312e1768d634fd3c82bd19d34255fa4962cad1bb84e923785f38efedc9cc45637b47f2b17edece29c56feeb77e10c0ff65c56ee9e1dc5ddf8f3ec3f35f74b72bef1b4da5fd1fc576f27d9c52b12c8575c5368f3c453b8593c7b564b3d89f904b9117dff118ae3e7eb0967e5641f64106f6a58d1a9660682491f6cf68251a58b0254ae127ed065321b5e894716140ef600d5c715dec72d5c2633ed8e7cb3a31706368711a4bf9b219b477f74729bde17238aaf3f288cea3d970374ab085dc5c461a6c0374abe63acb92c7f7b2fd2d4ea3f970311867afede488ffc174873f9fc654d57ee8195c6b245ffe96822c820cbead9de9b0d55ddf925ff3cfecfb32b804e0a7bb7ff94b8f7af13598d099ac2f9e5e82def5e4d1b2bff951c58f) (br 135 (k 9 16 0xbf4503b987973da7eee0b9d39c2fcc59ce2f5823b40e5cef9e69c36a5c2b3cfc0d81e7bada89245d21c035a7ce741c2976c29fbb8d41fac6f0ffbcf6079f77f4217f121579d71de1ca2eb1273afec5721770381b5ce85fa4b3ffcc420fd62b9d03ffcfce6799e7e3cb387fae4491617ab0ea2eedf46deb08e78beeeac3536fd0e113bab4cf38096f850ac25bf98f277e85cf3f09725c86d65bcacf98f20dd9c2e785fafff08677495ff9708f51d57c87ef3b457da2fa6abffb3e615a3bd971ac73aeac1f68462f59f43fbb0fd9d062ff9ab7706c370af7b4338722429bfe4177a2844eeefc2277850899cb9dfdabcf4f3dba86c6a7a37b68c41fed1b773f8ff843f11cfc77d83a1ffba83b46ba8e1da3a2f3834bd4916358a966724911b739ff852c7fe18a261445f672d78d4f717f80fb482e12b179c4592fe27ac5717c73e8d0bc6da9d439d435f7b4e856f9d79c8ae829aed3dd2bec4d558ee717067d4d19f4e74fece26ff670325b5209f4d40c38d7ed3ebb9f89a6a9e6d17f7173f280ee6cf770ca36d473221ff817f879ee4fada9d62fd3f9ab2e384d558837a77653a0ef7726514d7322821fa87a7f8288f05126bccfff34f55962f5581d78a35571aabf515cd75e3518c90bc17abe5d79d61bcae1ceac36759701d36edc247f8b8f) (br 137 (k 9 15 0x368eb9dedc84423d53c39f6860b8a7279b608ada70baf8476bcf083e0749da55e6abe1076f086d925f8517e0a3cb0b9ac5fe107c820ebe8f395d14858d2536b08868baf847ccc1f83e1ecb7903c2ed4fb3e6048221fded10497b468db5fa9c203fb99259b47227e113142bae1d8e0703970eedf635474e10e360f2882ac5f8bfe635f639ab8e5c01ee13879abda0494f2c82b3ce8c6589537204d10ff0831063064b11f0835450c574bb3fa2c12234ca78e1dae699392664c70ed23a313ee2f580e061a2b1556e1f69d401838a703e52e0720ab462281e0a31ce29101f29777e4d2280c3cec188f4754bf32709c33b0f0a9e0d558ad53a98f21c0c39363a307cd29957de4bfa26994df502728af957c0377a7ed06c29ecc0fc207ca5c17279b2087479c37448e1b74d0e1ab9ab20871584934d43c54608b2ab208064d8b943ed11486f22287caeb2fef3c4f09ecc4d6ca6c1a5ddef5268f90ec2d99b160eaf56201e1df33428569ebd83cce6653c110d05c887761aa6a7a4f091c9bec07962872062f9f4e15f0eaa70c916445514c8ae648be8aab66452a95f08e4aa862105998d099cc1c898b5f67c1096d4821c26c72a890726abab8b95186b03e795d7ecc361601f0816999322ee809a2f09f427cf43e66ea824be2f80fe666538be120fccecfe423c992da9c243e600ecc9b1c5f58ac444b6a26910e00fd5026de6407272b9b172978f) (k 10 16 0x15fe45fbc9666733f33f92bb3de5c932433bb585da4a789ecf67cc4f2edcbb892ae9e1cd753ce26b78e6bfbcf26bd99d4cbb72ee2cf0f33a993b98a716b81827496f1cd72bd3cf8f823c9c88a45438f6b05c8b67cc29b9161ca3f6ee26b7a98ae8fd8a65e2c7c1e90e4b8e48811194f7d107986519ecfa72440fcf33819970eaced06453c75519d246f92fce50c2fc830dce5cce9e29baa8e0c786c6b1b7d1346b3fdfc8fc3f0674d3c8cbb01ee66851f55e89ee65e5cbb84e3de7a3e6817ee648a0e233b818ee4d1631f90593244ae369977724cb3cfc369a23eaf2f04eeef6ea478b6fcf9558cf0e0c7e4eb3ad2cf922f5f3bd096ee3bf3679f9f237b2fad060a71551e7d30108bf9eb1f22ecca6ee8ce187f661fbbfd2ccee2129b33299bf3bd54653daca2fa462304e331ec0fcf1469f5a78c807ba42394e118c30f27e4767fd2f47feeec8ddc4ec996f0748866efd99e9e33c0f1d0bfa2bfb7d3dbeebfe4fb7a3ecc9f73cfcaecf1f9bc0cc1979d59e079f4079d59e313ebbfba60f1aa0c30c7df75d7af239f2ab0ce2d17ac1fb29e34a3bb99f3c67c533ce85af44cc29f82f0d5642ae828575ce97a4f9f299e67fb32cde1dd7fc99e0b2ed583f30dfcd07974c3e5bc9c6c57eb9084f4c3b9d69dcd594d9e1a1ca62f3a3827799ed5f41a17dd907f458de0e41978bff55976fa650beec659572fd167d1dd4506aa41a76455c618276f2cd4a8ed44bfa75154ae15dc07096fe62292dab3914adbc6afdcf3f33c67a7c50fd155423cf39b3f599646eeae9f0ed)))))) (br 134 (br 131 (k 10 19 0x27df411d5f5cabca456f3362826e5cf9f4506f353e0644658acf1172819712734aeaa5d899a5ab116b92ed89655f5e7c68335d8fb4426dc582fe7e5013373e7c2ec86aac653bc77b9f3ac3765830ae3a15ed48b0e6afdfd053cd5885521bf3214a7d8b2f1d644bb56363465a924ba7aceb0afafd91d3ecc1a61e27eb772b9b10b2f1b156f265a3a909c9232960685c1bd89cb14476a24c64ac6f3425ade3858904628593e8a164f8922a5a302edd3e4e4d0b75ad90696328dd1a489296b5c526c44b47b60ccf9159cf1d61ac5b6566784cfd7026d8267d2c68afefcebc69f3c5be9e61299f3e062df32df3c1be7819b39801e9f2803ca6f3cb8322acf966aec8d5065f05797dfd26d11ccdcd7a696cdc1847d978b16ceb41a88622f288351cab66c68a56630f73e152f58a22f765122175394214586e53b9b0e607813d8995a918d48eb8d468426bb15d9060beb80523a634449cd25d2f8a5546ae64bf558658bca773982fd84fae4b8f467d3311a141a23a2fa441125b60c92e7ca20d0ca580babcdfb12f24cbedbf12fd5783c2e114670c12eb37e2959199f23b2cca8f9efa0de959611ca36d8d434f94bace786b946994079952ca7e8291794d3b9b2c342e26b3455fce723996e661bb7628a2adc2e90dcdf30de79963d9125d15974b3ca511d3302e4b759e26b2a6cc17e83b166a2ac6221e13a4f4179ebc8229f1a5bc5121a913805026ac708c9c224ae7c6d2c20a5efb1cc3dcccb352a3b762a903d58cd258a5094b8516f35bce10d896af0f139ae716eafee7e511374ab1b17e7c2b2f790d99cf2ad2cea1a8a2437c290a35d401d728ab4579228918885a2514fd9748f26f9964155628f8789f588971f62277dca379eee295487ccf9f296b3096539e3c4c3e73d627d3efcc722062453e522f284e35283c5ffa8a4bd20892954555079bb67e1b1f836b2a61425d11a8aeb8efe89b0a4d9f8185ea2b69f146dc065d96d549fb7cb364f972b807446ca33f6465c4d646ccb291bea42bad13fe624d3c294cc258ee8a5d24d4bb789853cc976558dd09f3db064bb3a467864d5513d969b467e383f1b551590a6eec7cab1b4b11317552890a2f963cf8d08533148849b948e762965429f90a42e9c68f21e5aa74c1d711cde690e5c4c83211aaa8c3d090a0365c1db9b1a8cb130c4078780c54a0cafceaf3981e5978bbe67accb3be39c9ba42c6f8a4184fb36ff3679bf198b2e967d99143d579f2b04e9995f815dc9f229b59158333f1f7e14b33e8accf3e9993f45dc56178a57679fdff908c30a79db386b172c0f077f348b9607f0817558a1617b3bea8abb332c1b8502e07cd172d5380c72f9d915a7e3efa92391d546a73fa676586d15610b4468df74c2c71138e1b973e22a32b1454c917d60ab3e22342c47850685c3bd391c2ccf3e8b9647110b52138678565c70b25e9055df270ab05419092816a465c1c5926edd3) (br 121 (br 94 (k 8 13 0x4717a3a8bd6df8522c19de429f83e78936a259f84438ebe6838a2ccef154a4fefc3b188333c8e90ec773c8764cddc4fc19f2199e79a177f4e3cacc7367f900de5dc7d21e683030cd70a4ffc91c06f3be07339d1271f9f5e59f2791d0f2aecc42818627792d3312d3f13df0966a9d1c0a11d8f3299e59da9be6fbc87eba20f73c8b0625a0f7c4fbfc1bbf158382f9f7a27e0c97bfc3268850367b50ae69a8457e7d14fe5f3c8718879850e1b32c7ddcf3f0e8ac5ed4cf3f1deac27fe1f3e5) (k 10 18 0x32d446acb1f9dc624f9454cdc186c7f6737943fcb13e37956765483113f97064f9646cfd4ac4292219d5d128ef93ea6c819aea20f54ef9dcd836ee296c8da93f8535e9a3524977862ea685d6aa75e04e56bad739785c6d642fe58cb5f269bbbffe17f4e59b7f2f860d7a477fedf5608ff08c93a2cbb8bfbf3e311539bc54f962b5fcf5c5ebf9be6c0ce90877e7cdf379606207fecf660703d9efd9a23b89a6c5274afa6d96a9d611750da3cefa748dc2faa3a4b8eedf363b8ced6cec8193e4f8d93ee9b30a1197eb0b1abc6b2e1af7cd89383cd5b2a72e9836ee4cce929b3166cd62598a596b1154cb6b59a2d51d258bb889d1df12c89aca91ad7bd3670a2a9ac77bbf4cc49dfb23ba34b2c9fa31312513df3b9bea7fcc3af92cc8ff8071db352599f2efea9139997d601ecffb3a92e289d3eab2c387fb547aa6cc3a0eef641d30b1a4b2d5b309fe985773ff61674d4847f2fe29a61afe54faeec3b3294be412a9a75790675b4ee9e6657481911d2cb32ecf980ffc5983e5d3525c32d96b9ac18efcc1bb2fe5fc6a80fa6a4d8cb5b92d96143701e5bd986eb30dcde80290991a79986ba53a5330f4d87527f1467b7758d85f6a2bb71487b229a92f40fff29c20634407fea66b536617c9f18b5f7a07ff96c934db546751569f452cda7513a69facd7bf9a71dcf94eb08c663a3169c2fdeb3e52e7f1a7510e65c3c8874cead2c708d4be529bbcfd91dc326f0ceccc88333e538a1ccf34dfaa6716744e88a31108d583d5e703a2ffca2927c3561e31bd3eff2f4f556fa7cf94b994f9d781c6ffc35371dc6ede6542a9ce3bd3365134f94d3ebc2f9ae5188ba6b4ffc8855ffe291e91e72ccef4ec8188c304c73bed41da00a4f8eee510a311df4e1ac84d9d48eecf96263854acc4cddc14fbb50767d4d21589c36796c86e1b9744a766642a1a41dd58a62434bac5367f9e28ef9ecd7d27baa60775327a1c0e3219c393af7846e73499be1fe5520ff8453cfa4af142f9fb3a5ab032777099d1e575976ef06f84dd6a77d54453bf5875a90fbe1c24e1c03d5f4b583f6f0cb6259864dbf25a48672ab33dd37aba7584e12bbf49b14d119968aada0f33a0a8be0514a0a8a7f94a2aebb0ef4d545156bb19df9f4cccf04fd610e791641e3d70e5fe03e517876be70e907709acc95272c8fae9853cb3a24979974c3a7f7cb8a45366771dfa42b57ce45ff9461ea49ff9288bc2f514cdf39c497093fd30a474fac899596a21787b9d324b119fcf5dc7927e677e14e932cb7e03df0f48ddf98df190ff2966ca65841e00513f3ba655bf74b547aa470874cb7b24caafdd13e3fca7f67a23872a94c47fca5f3ecc7)) (br 128 (k 10 16 0xb67d9bad0ec62167d699e58b3eb67834cf899fd1322ef4489888ba915a7c27f5e3f562c1bff0fdfe4818967f3af12cfc4d7725ff571300392f9d790a7e2b15676bbfe446c4d99edf9f08b7c0689cf37fccf1b0473cfc2c34cf0deb06a391c07a7f5f960331e26360c4322d31564f84b56422ccf36217f23073e526906e647cf238dfcebc17ab28c1a6265ceb86aae1306e657734c84fcebc1a57133bb129f33e2f7c2f35a7cae2f834f2c0312816acae6f3596226239467c142a67aff61bd5797c37f5c3376220dfc8061a4a965d8654ceedde4b8981ad7abe522366e1b86f9eeb06bbadb5842d11a156ec4cc9caf281aaf7e7c9f1460acb4f8d1455909cd3f4c599ea2ca44cf6597839d1837f249dd86e3b044cb03ca71dc91b5504b66df00c07e58df2552129dcd8441bf937c952d182511b302c946f7c36ef761b1108e719c8a260787e11f616311fc88dbb8f74d8952f2ab0be41e7189879e94dbe47cc75b3c62530723a2075206839b11ffba99bfe522731cc96999f91a4c26eb67a66343281e4b4cd7af9222587e3111b7f2c23e74425ebdbf945929066f8f5cf2ca6a4b8831a5123b5de1311e625b639e6e0837eed9738d1dd76ca7e12f2926653f770fd7724ce8e261ec0c7e3129248ef7647443507ce3fca44cecf33e3b23366e01e3bab1bc55a61ebf8782125dd5453924a25c4c51c1e463b19e078378050be63815deec3b8199d4fbcce968dafe87e1e84c701e8fb299187e7a03d101e148c63eddc65b5441b38504b7cc1b3f64124e58ea408ab0af0eca5452e0d99a7658d80365c291a3d177e6495990a51792ee3b772ecaa1b199f2ed66264621fb38c935eea5e55603861908861d89f070c321776b1bcb726e7176decea0f5bf0f5cc42a6ef1d8ceaccede328c4a57d2cbb3ffb29fd3e576df260e7d9) (k 10 16 0x113e1132d6836549c36c2664396119aabe135e679acbb3be42997be2f9f996f90272f7d191ec932ae026bebfe4537a3ff6066b8aa19bb02e975d5e7ca0b0733c0e341a2fc3c6797272bb3c371ad422832fd15628add58385c101cb888078131e9bfe472f817af05e5d723d11a8ac0d2367c2efe51178d46e7338ce849c6f67149fa9b5a519d59accb1a92885ac582d9cbeff0804ef54a5120c14cb515f14e76cb0d6ab05288acab4d7d4d983504cce13975c5e41409fed5a26586ad1188de7f9917ebc2fcea72904fe8394e414cbfc6a8d83d1bb14fdde10d4bc534c1886ad503a33b0aeed04240db56ed0798acbb36a72c5db8464a304af3ef994651887ea46f67a2be01f3ec467cad50e7d93286ad9520be5993a26fe5f36780367d2aca90b3ce890adf176ca9bd3f3981a312ed072f7cce51839458a4839644f2db077f74a23f83260fe0b78eefe70c293d5517834cd8dfa20fe141a31ce05dd90483bf645d491737cc37cf0ff7a86b2b6a0d8a2b3b85c667c2744d3e0c7e57a09fe42a3e7160962ecc4d17142b4fc52cd96188b0adafcebc4f8b17bd17ad417cf9f0314789c5fe33c8ea2cfd3896d5588f44139e351b3e0d488be78d4ac68719766220aecc446c2815d74bc3d05518e2f3e5025aa42516f06ba41b47d8098526fb160ba27b1a310245e2c0c5a8d02c6e5ef8276a09fbc2b377b6a3421c3c21bd2700c35ae78df56cb1a8d08638ba39cbd16c6b3c29f716262ffc0a78e511a6f3a435626231c41d11b0a19d5adc4c5f2e9f08ce2c4c8397299bf322c170ef2cf69933e78443a299665ef85f9c5e519cf7debb10a5c71107197fccba632f99ce3e7174518536a970dc8831651a32c6db147999d6ecf32f9972dc5103e644062f2ced441e5823c34798d564145f1be7029c0f410dd26edac67819459469137c658d14e7e71ce0997c34cb870cbe74c17f2ffd721506428c4822535e590483579468ce258265fba15784e96b339ac5e0af84cf2cd7b3e52f7a55fb0ceb101b99139b54ce70a0f347445fdeb)))) (br 128 (br 99 (k 10 15 0x16514b36c7f07d7f67a89e1ff511fedb5891c4f4d06d5a7f998eac132e2a337c2237f51e56239f08c463c3f104ad48bf45ab6767a81f46476588fd3e8ded659966eaabb36f98e4451e214fd1fe958ae3f4f47cf889a31d2cb8ff441e766d89e1b4dcb2271c4f3f8a7f7d3e9b08c716ff4fc3e07eccc3da78e1b07a3673ddc2fd4ec997f48f0a5aaf5798a5357fd44d4f0a6dd363c4f1beb6d6e42377f34396fc10cebe5c50209be183b923ffa9b545ff544eec8fe795d6e2f69cef413bc3b58ebcb461aadecbb255e32d7ede0cd369c785352d514b7c57fd4f2fe85e497d57e19c3df2af3bf70ff97e7594aaf14d9a69f1cb8a71efa6587ff7a473fa1badf246fbbb203b0994d1e5be80752479632e9c7be971f7099bc723fbbb2d65b926b84b298cb7f2d194cbf17c18a9b307f0b96c859f9d795c446f7cb7577235abd38f32d6eae6bc834e39cc21341853ffaac656fe58dfae35abd38f10d5c8f6556653bddd99f1623118b059351cf82c4f4d4764e6679758f25792457a932c1c7cb85956579f1607e141f0b828c238235db08e09ac41b3235bb2ac2b0c32788ebcffcebc4f3beec463e4ba785cd69fbb3869316cbc3c96f03eeaa3c2fb23e430c6f2fbb56bf35e2c4de8b9609d77052efbc38dd3635df6087746088ee4e92deae5d3c49bb2edf5e4925db5f78b6de5e70c77d7aed1f5d5b90ad94590aee7d35964e5955db3f0fd1c27b9838f8ca462bb857131955fd07ccb3bc4c45cdb2385757ace58cf59573427ac4faad7c775b0e5fffb) (br 97 (k 10 16 0xa646294cdeeb06bcca69c7653272eb233fc91defacf275a91962f4b90b6865da4fbade1bf9583d5eecc1e593d4337c7f244829c8cdd26606d745df117ad6c8aa648eb5b22e911c671424b7060b4552874c0d51df228451422377c17d3d621916dde4ea2e2aadecc1686a435e2fa567285dd224f375a90ddf74348db72b4577213be8713d1e55f76faae17fed5e4b799ce5f698bb4913fdd6f248d872b82feb9089f3474fa429a48b3d3986ea4ddabc7a3b206fe74d26c9d6309d3e61fa3b7fdb70455e1cd40e096a0b175b6f271487b1da09d282de1bb76c1ee7e85b3d8ecfa175bcb7222db4629b34c53550076254da8f730c0374c79e46a24a43c96b0fbcc39c9f0c49f3fa2d80c69b7e469e74d16da77de64d836f1bde4379bf3399e99bc1adbf7cfd931bde707cd26707327ccc1a437cc18f1049d460c83058c5e4a223c5cd5241b282f7cf6478d03c8312d49bf1ed51ec463dbe8ed77437e4783444979ca64c25e722858c5e707d5e20831b6de6a3ab55b527b3500c6c788aeeb60b1185ef846d9bf29c1830efaf3aa28c5e6b8ee479dd0488e483f6d91c2c03e282e07db6f07e312583310458e6dfde6173ef352170b8fb31dce68329478b0df2679eb44cb2947b7c524b47e53725586b6f91e8c236ade3502de5556b743764cac726e8aa5776b46ffb348aa03707b903b5fd3d018b96f0e4b60f5e55047f7e4df35e18a3bb6a0fdbf767d0db7fcabae1fac8d8cb72fa3d8c4bf1fb7c99edf439131be88dab17e3f2cdd7af3ac6838de23f5fd623a2d61196ebc7f13590bf168a6dac937) (br 138 (k 9 15 0x95975e3877239e4d1a359fcff661fb78ceae69133889fdbb13f6411ac48dd41ae3ac68d65c380e7ea6659beb8a5be6ef50e9cba6afcc6e8521c8e7926820f911b9c0ac8e7f5492de217f84e4445fe75b5c912097319d58ddbebfb7246929a34959282721bd39d34696b1cc7decf55cf2c688a4b5625b58d682dd89a307f9e8e216b83d1fcf0ac7c2c5071317cbf63d8f83d824bcb1bd62fa99ac32ebaf984e9c1068839f2d58d66132cdd35e0904ef74b5d31d2be6a6f1d83e376268c8994cb88b9e603e6bc4a44ff9883cd20f20f0c7494f33f241f5e38bd233bdc8f9de531c755c33fcf6ffa2348f852572739b747c944b7491c43ebf67f4503fd696ee3ad2c68774b7495e3d86a329a1b7626735bab92ccf07f9ff398e7d868af4c9ae7fd005e6614ba43e7aa749f87f98f32ba6fb03fcc9635ba268979eee12a6f30d75e254df6398f8dce441f057d9914964e0764d148a70a410787f0f07fdf3332d344d0d2bc3e44274b26a9ce5d6896575319e578af2d9faa2c51cd388e5cb1539e57f607d1cb8539eb115904aebfbb32ba9bd8835d4fdd65b75bc15d98f8527e531f07d4e777dd03f3efcaf188961277d31f3eab9f69a96a8720c4fdefe83e2b52fa14a1b7d3d799c7e573c0a18d38215c4ca65787d4e5f3298dc25fc8fd4c235d583faea7066d9) (br 98 (k 10 17 0x148705ce7be776ba606f8377cb5c166772e31f91cdde1a0e9b349ba1b84d7fe3f0b357f23f12d9eb33e47ede9a441144ff8fddf28cff543cab6f33c372619e55b7b9d70dc49ef11fe25cfb0af966c13e3173ae063fc9dddcd03149efa63913f83618fcbf8255d377eec7f12aee4366fcf80c5afabe68316a6bebabca2c355f8af069bf8cb6aae359b762bf32b9ad05bdc978f0d9ecc1ebf2bb903fcc3698bf5365299b419f29acd97a45201e7854f5e09372ff22299b2b8fd4d588f4c7fd277a9a48cfa75c7bfddc295f8a4874c53410a7e67f9a078bf1b397f0674ddc0ce3c5319f32dcd565a3a93d501e7d9974f068325659ff362dc34def86bc7f5c199aac75e13e90e54ca13ff666c58e9b36f82c42bdfebf29fdbe7b0b328d4017998375d341fe62deba68b15e146924cbd3edba0d8bfe96fcd12da9af396fd7abc1b23fa6cc1f03c1b0ff310ddf0328fae47cd1efcdf18a5e50322571e668375c799acc461e8f0f9efa7ac084edc49cebc2d0984b5dcd06f7c7ea75c662b8fe78271bae1b43b1208ff9b95dc268dbcbb85319c78a633e6cf0bfabd4d989bf25753198337903f57a9df2eb41267d98b4578f57949b0436c1e0f8d8c8320c9283e4568096faf3e33c453e375d34dc32d2da9961fae120dc99acf2cd18fc89a13d21f07c2bb337f22b094101f2f9f6699afc7b67872cccf47b9fc8f6dee70a835c7cd71b9d6d625c834171e577311e2e6e5ef99665d73508fd21f4f03f1dbd97cc575a6b1210d5e84c15668c5d2363323b5c7b3e9a3) (br 94 (k 10 16 0x278afd6230facdfe8cfd3c785bd66c8f3919e1cfdeb47ffe188eb439fff44ce3f5e13344dac6c723947b5a2636069cf941cf5e5856af97441b929ac3cf375b94ccfa309dd8aaca794b5a6f7c72fa75c7984cc271e6c15faf5e3f21739b9067c836733edf8649639678f5794ce43b234adfc797657f77c585637fa0fa7c1ffe9e0dfd037e7f40fcf0534341569e073cd083f39bfd086ac92366eb7ac75b4e3ae30d0b44001799cd9e147d3cf93c8c3cd87c14f47ac34e2430c1fd7c2ad28a0c1ec28d87d47acd38e6890a3fcfeef804ff67a2419b1335ece060014c261f8069cf1301d11a8d568dbf034e7370a674d339bcf0b7867209258afeebc5b9faf29348fd67595e4d33d18657e9c3fb5fa79b9486969ccfcc42ddf01b3e0cdc79109cbbf604d78f37d3c120e090722623ef282257b2824dc781193f754ca2361fe9344e9e1e6ec75c76795e0078fb2c69084f4db740ff3139f5ee89173fceb2683eca73d6469339167af41eb1044af26e523df4dc19f5949fc1e4d2b93997d607c70e738e7d8e644ae80ac1f0a8ff68ab12d5dcc3772cd33bd8ae4a7fb44fa3f95e7ca3ef7a0b9366e1b1279e89be4e51f029344e2b6fd1f92889c6f2906e67d4d93136ecf6ca440c5696f229b6fd5924bb5fa3ff0551f8d2361b23bfd6b5dc420fa6a8af99c45be242fd9c9c384e834c2efe90abb906f2def5e5d90afc24e88dfd1ad7ce6e07d477cdf67ca6f9bf967c2fe686f9c776fb2894b5a478ce5f33d7a26f8bebf28d3fa0f841e04b4cc4fcf2ce63e3b8e64b4cf7e88d8bba511b656aab46007be4795fa71d51de4834c839f2cfa2fdbe839c7c47e9c23ce3e234791f7f2cdf85794f4f34678f08f53d395e1f7719c53b2d1fbe4e0b57e677dcf7716beef99e6f80c7573ceeab1e6c677dc3d1e6f8cf87fd17fec7c61ff4558f366720a3ce7a80eced71c728f5fe5f597) (br 90 (k 9 15 0x510f945df8de419ab35880cb3e7643ff31033acb367ccd84f82361c87a6ebff0d7f48987c7ee4dc3665723aacb26cde87b82d395e1fd62dd0af38b1ff37284db707f744564b4f93e1c7f5a4f9a6c2dca2d23c0d2cb445a851312dca518f360632e9ccb4442b2e9c9b46271cd380cc6244af3ab4e14e69e14d84e9a4d2237458cd898d3ac4de53f1fd9c390afe5607f6e40e598d9b9131b5d9cabfa0dcf81c93cffa78259149781614f22bf95a3e26862018ddcba7097cc7cf92edfcb7e8029b58809e63f1c258fca539b3f9fd77047ecc792de090483eecd2369a4f87a365dc28fb73087a70b5d7f2cf94370865a3303d945ff5d103221335eb9cf935aa0c96a7c4b4d2fa6e066c266b739d38c1f3e4fc4c530313f991a31c44daa3ef3805109b0704aedde2fc9e855e7c754ee3aa59c2a0b33219cfad59d625f37b3bad1f2cc9f8761b8f1667bf987647006eaa67a7086eabaaccd803b31fe6643b13e8667377540f9b8ad2ecc07a2ee33037a28f59de83ea3eca2ef0a59933133d38f6dee63e29baa0fbbd183651823c0ecc1181d98cc4d2481d9c1077f57e4b3198b7f547bb36ac12bc622681e2c81baa0539d58247772bf4e2599e69f48d1e77e9ad523c8c8f1911fd6b392066c0f4bf4daa1b7b2cec818eb77eb31d484b21307a973b12edc73b2fb348fbd6b33d8873bef330f23d3929f4b419466c23ce2cdbec8dfeccff438f97) (br 86 (k 8 12 0x17e749068f1bcd78393831eb85cb1a423dbc82e903eb18c3eb852fc33d18f8f7a391c9b84b922925a3d5e53e91f94bb2972226ac37bb8366cc0f9481e0dcac7d44a6cc2bb3379eac194e50be9a311bd35440e3c880fd9f3062599d5e98f0310ffcbb81fe6268c5d31f04167fe5ab9fc25225f8ff379018d997fcc825f8bf2dcbf9ecdbd48b701a3f4948247c8f5c1e5d21fe1b3d9fdeb2e03e2568b7e8129305038247fbc4d8f6a0c5af0df3fd3ad3e27e887209cfde1dd8b44b921386f244b5b83c1376429de3589e625f58f86b272d03c906f244b5b83c3a73870de6ddc7b781cb29617e3bbaf3a58f84d67abcbf444cf2c780ed7e735e70f3affd561dfb909b1ed5189242ddbe15d62507af3aceb16e79eba3) (br 118 (k 10 15 0xa698ef6b1242b4e0ef06af2d70268ab8be74c75709a604d339d115a7ebe5a313e75b7d5d320dd68e1d6ae99050f3a21a8774dc1dd575c47a212b625535118ebcb12ddcf93e4fe58eb4b2500cdabaf943f0afa4a4fe2689d26b7f2cdbeae98e6c1dec4aa1bfe41abaee738375c65d704d319e88c5dc821bae77a0d124926994e8bbf30e704334d5c5f9bd9e88375d4728575d44834ecd4d91cf39d6790be197783062a669d265af93499d7c8864487e29215dc3647d6247c853ae0c53f2732970c53af725996796598efd70bfc3bf3293f0a6cce68c5201f3ea4ee9d7af14e5c735e35907674edf9cc2e7ae7c90c1b01e064291b30cfcfe4ae12cf0aee748895dfc48e9117759e7eb0e923d6172b2b95aad9a9a6b465ba63996269032fb2f99bf1f38e41e79bad7ce7f8cb7912e148f063b9fd9ecdbfcd5d73399dfe0c44d260ba4e95a232391bb9df66ac65a3bb8836483976623ff9d137c6f853d54b1583d836419996e98532d660bb976e90e6cc455eff33ffa653991106981c0645aa38142c72adff50dfa6cea473063836cab3014aee614227d6b14bae0a41359eff099fc07ff9c256225b3ab277485eb14e7cac0eb8b3e6c267d0c57adf67bb062df7f672ce9ab08c0ca70b5ec015f7e2b19e3d5e3592758b70984150e9b3b7af93e5f199845588e7c0eb820c7702e1332b7d6fc8e516fb2910314c894cbf5820f0a4386bc26574c4b1d6f7f050cd7c2fc14487f7f765658e727cbe29b3ab35f3e075df7f20f3f907af0a6cd313f1d8be2dfcdbb20ba906cecf32989467251457e02910adfe68acdf9d6fc57d782bb3b34daa061aabebc1bb34c57e7fe15d52b81b237734e4a2fa6b00dd6be1177ffc6b16965af098d6ac8ec03935e98cb6a7596407457c562dfac668c43981c83c2b030f557ac56fc55eacb18f9d54ce535a4701ab00d0a4fb745a675766de12c12ecf3c142e5f332c01adf91e73eb509362172cbece03c2b513f0a244fe5c7eb046934e08b75703564111fe15d79fa3c38f) (k 10 17 0xebce242481edf03f66776f8cc192fa4c1e64120bb997bf0632f9a68f7e563df95aad9b7d490655e0ea425ce27b3b93a51f5d3019a0f49bfa7007b7e0e5f31d304cb776fc190566df525315e739b3a3ebae4d003b3c1e03c7bd63b95e0672675cfe58493efecc4e21accdf8cc26c18ca4c11fe774cea6a53b2fafa4b0052681ba4a637a94e0cced27ad4c79643e0fa3c1f523fbd12d834809c1a42b95e7a2eff2c5177e7f130fc3fc1a465d71fbbf360f8379cfc8bb9be526138f03bbd60f39faccb068f2226c19269f219e7ae26ee4789c6594c7cd119349fcb298feb2f1c09026ef8607d316f23d0de857a88963f24e98f89e75ad36ee10652acdf4c09699e5f5c7975f8b25a24098517bf549f90a2d67eb471f89fb783124fd4d709a57996a4b856559b663d625115d34d8a31e295104abdba6d9d96a818b4e1b0c6dd36b89e5fa7ea8a3d613e57d753077439907bbfa2ee07745b84f7caea7d612c77425d75177eee6c062d5b32cd3bb1f6437e41e9f37d2ca6b86b7d8235a9a66fa774ee267d71e5f2c49e595f4e175952297d3bccb93a746382bb21b22765aa7d0af1bb246cc51683b28c3b147e4fb04f23189bb84fa611fa93be7fcc4186f41bbf70c372d0fac8c7e9dee18d5deac5e8c4bf6f4b1df97e18cda220f30a2f2e6e483735f1a9bfd1fc9e5a44eb3b8f9f4d818f365b30a0d5e462d7b78a594d7bff583eee1caa715397dfcb15397cebd38cb5f37f3032adae7ae7d166bbea9062ee4292799f54ef9f8445c370adf1456fc6fc2b5e60dbb8fa6f7e0c59b32143797bea6981f5))))))))) (br 122 (br 133 (k 10 16 0x8e1b09074dcf039a9fcd40d2349a3744d7b2cd4562eb8bd531fd28d41fa66c5d4d70c5d4d28deafcb64cd2884d9f85fa8861d36f0fc5b3bb5d3cb09c9b760d4d560d8325cbfccd69e7e1007a91741ce796998bd0466dda67133840df559e0795e09c57de8ac4f9c579a69fac0f33ff2837c1ebd2113bf84257f08cb2e4d16eb35e512acd24d172e27763f9103a2a8c72b8b33bfe5e5770a4772bcb9acce5e8d062771794cea6064b8586def0d2c788f526781e1d5cf1cd3315f1f132f427fe13e7ca0327aa005218ff981e2f46729b00fac5d532cba9113328265c9a363e9407e0c53b2c532e47231e570f8fe940663a6609ff95f39711ca115cc53cd3fccc4c3f2990bead7065050acb9e6ddd3c03c037f09f3e5064064ba903c0d1feb33bfe53675858e17cf5b28d0a7c207b297a50fd9c2ad1528dc28ae243257f27c844339dff28be15ea2ca442ac71ff4ee79713299b19eb8cebacb123fd6ee4d2bb786ed71fd5486e83d7c431eab886dd0fc43f95d1221886feae12e72bc361ea1b769db5a2df9ea8c40d8765bf1c234631e0f9f2822ddc01e5c9ae11a071fcf11a47c42ae2ed9f242c7807e784fa25110c3b8f06e7c102de05851549ff22182ee69c161a578372ca66f2993a647edc4c65d714c581fce36d82c363c69c57970d0fe7d2843cf03e36d9b23d9e06b74446e88ebfe4378906dbc9f9e470b062363ef45f2a8dd04c8f28a6afd72bfe52aed5ca55d958bba04ad2b2ba683ddb7e7ca8c73331385cd7c65f0b5d3574c8bd385325789a6e43a70f9354bab9e118b0891f33e4321743418c3109546ea64649a6e84fff33044d65d3e17563c16375aff90626e8326ef4bb28ab0dadce33e680732366effca2f45eb79fa120d719caf1cf2d56993473a686b6dd9) (br 136 (k 10 19 0x4c872c5d52b84b77e1881c7c0746f49900f2c583f5885c993545afc9acb0977a6b4435794c9f81865a3a59786eb8d41e8a6233849b7081cce137a03a2124fc5ccc2ef827dd82d2c27a18386e2e1d8166e578c4415d0a53800ad5551fc8a79b2b81981dd8575d2c2fd35783960dc0c112df80d7c23034f17c034fd077e050fc2c82856a80141b93cfc4f030aa3342b5463444c9e6b8d698e566bda22b9b9241c6dc97a2a8dff13d5824d64fbbde7c8bea6333397e14abdf5e499537d14e14333ca194df4be4c1b8b0dcaf29fbc529c876312be9ca7962cd2633429e6881dd80343bd38b7294e1880c6679a22a86a6fdf29e6c889304f33f92b8e1c9d11993b7d28ab95e5bca5849fa7e1bae6599713a624e130fd4c0c89bab460eff3398887f7a5328a9b50b7e1f588b7fccfd0ca51107ef55804ef435a0e132bc58560603e860fab07ef5622b0df31329ef40cfc4c42fab7315e81b51f6dca6be1bb5e35a606159ad3cb0620309e8617c834bfbf5bf3fe64d65904d655828d672826e1ad069a657c5d985bf49e60af6b7a2c4fa066a7d29ac45aabd4c5ffb7604f9a18bb492ef98818aa0cc921bd1de5eaac145fc927f3365335513aa1bbd196b7e9d9a86b0acb97749df7f35673126649ab2c6aa6999d95f38bdf00c990077b4451bd17b7562881b505e99d79473932311795486c18f317c56376e0f9f87e29863440f98370306e060e374feec3f355215db89ed52ef6cca22bb7158429aefc3d1b81a5b50734ee14c97ca03f76553f289a9cc7f76ac3f1eb85cc730e3f907c11fdcd0c1ae7b726e9d5a596e6a3ea6ac4fd4bab9e27a14a244854b2ec9e922f0427d3026a4734b39a9144518517c9f9fea90ad5474b1aaa6f5a84b29b7109aba734eb134e992e0d72b4e47a29647537a0662283265bb4e61344f2d2c57a6a79ab084dc4365fe2c4a3cc58b9c9912696213d6fd1d9464f317821cce15cd8985e9804f2d46393496e8ed52675e3f95d98bfc39637d5bfcd4b13253938e537c95e71beae6889c7309a27ce8c10df876e051aaa60df5ea70ee774b72f853bd6acd04cbd15813b306ecb6637dec296231522e3c0c40987ef43f0debc92ba4884369992ba73561fa9f0fba2f42e14b115d6285cb07dccc2f574cc2c7072b4accb925e991c8aa6e575f99f273727ba1bebd36f73d2c2e9abc29a3551c1f3551ef53133c15fc2994d5f970bda72f4fd6229cee862575304c586f2ba610692fc2f4d6fc6a8265e8c79a933d5c7dd3b2c04d9ea5620f698b0af2e69ca6af9615ea42a8ad7e98b0af2fce0db) (br 137 (k 9 16 0x8bc219ee61c8f177623c5d7461f983c222f761c588b42ff597cc2e5dc13ab1e2c478f65c5773e8b427fa5c46d76c6b2316e8a3eee5e865a1f3385f5aa665ea3c0db7f40f2fd6288b2b104f36e568051f11e2d14acdca3244cc529a6ab4f077eb7ca0ab26a14a22fb3cd822d191e19e6e14f3533f213e6a65e47d6bd65ccb07c4bcb46269bb141f15e96b457821cd74bfb6e260d46ab1ac44382fc7cd4c91f6e11f355b523c9a4e1ef0a66291ece5f23e643971d51100f11b704a6c513317007b748877713257452bcb834dd89dbca1f9f49ed60131a5d35a6617a471e17f9fd02452bf1efbc2aa2c7d55248a2355519146e45555a22a3baa455b1b9439ab1a429fa7c4c0d5a2917c586c78341fe88c298f9a4781d1d111f3784dc1aa9929c14e8ff7559443a78e141a3c6e52277829c8b87899f98f4cce106229cf98f2bc450271ea42aa189cb49e22aaf088a0e861777962bb523e283e52fbe5322a66dc7e0e6f42c4a98f82535761703ea9e30c1396280de66a224534e7628890eecae4b7135c1fa70ab4775b758eb77e5b75e9d682bddf857e9f84eb463bb7c1b272e58ba2bba5a01312a7c275ada3196ee5d6f9703438377c472e71c8387e5217148f929d6203953f79e403c8f3dd88996eeee6bfd07f32511f87f3211daebbd7721debab39b8455f929a601e7707fbe93cc3a79b) (k 10 17 0x1456c6c5bab351162104f7873624275ab6a01edc921147625155ae07378a3b1ae19e6ff981fad0e7721107ed85eae2cacae0c60c0b126fa15d7ceec57e704b656979626b790ab9b121b60e2bec485a896f95d935d65c44f96b579d199d3416de09726df245e9f83f6f65c54222a108c96a0339c899c6b4a4aaf84ca4b291191199a4cd4654b29ae37dac916513505fadcd0871056a9a05e5d78a6c4d54566eb3625fa8dd84566eb2660ba28c251352c5e0dce47855c78e1a508b7ad446aa45d8d71af9a573f07bb0d73823674a5e84118f335ce3f898e14cc0d4cc941a2538cad7dd2234e3f65f334ecb1fd189efab4f011e106f5d09d285ede75d71dd4a0a786944f70efde9f8bbdf05fa13bb23d9e19d29636637cc1f4a162463f394ad417cf9fd6613157a4f79bebf7744384713307655b315c7c37aedfd1be6fab32c34df30939e566c294fcf7cfcca670af659a5c65ce6c583f0fdc24651dfe68626e9c7e2e671a51e6ac1a1ff30d7ae98377cd837cd6642a3ddc1a3e66c7e5160d5b872517783299a75886a163c590a1de177cfc06f9d58578b188374e0d4927d11d7249ea627ef9be734910fcb63f8e2fcb90604c1fdb5f94638b23c1f9ba61fd1e61b0b02c4a6db93456345325841f9c3af9869b3846e2dba531b4f07eee42a3c59d68f1a4d24f288cc1fa98cc18a9f5a94e533775fcd0c888d219d30fc652e2c48a7cc7e0cccf945cdbb931be17caacb333e5166f9be37f0a6fbc90a59abeb33b7f29b1186c660ff7fe4df1477f0f790e4df582eacd48317940f37c6bd6511fc28170a2bebce0b358334ea22beb10a98aa4fdf37cc899e219d6433c9be6384d833673cef9f88536ca2eec0c08ef8b7856594cba2debeff31360601886571c3f222981b2cb73f37cc43651c85e1fce2ba66c588f5f83137d7f5780c67db9583e8f6c5b3601e5179cba90277cdf6a70b7cee29679737cdf2ed470e73ac5dc8cbeb29dfe66c220bf3946b8bf9aee3c8d28b3c8e9acf772697b719e266736675717ef3bfcc111be62ed558a5cb65068f9be659dc0fb746b9361b87a4dd386e43cc683e2bdde26268249f7d9cbdb4b0485eaa0953430bedcdf537df86e89e18b6dd01aaf0fc0c372de0904cbbbc314e650f9ccd9cc361d87e5d5b06efb741bcd17d5e530dd4e68182534aa099326db8aa099332db8a726ab097262a8972784c2f57a53826481de1e290f447f0ce1e1e80b6e241b3f0a4db9badc97845af1fcd12734b62e7b4f6255e6f1be68723fd88b772de24b60b8cf7e99382ed7fc96cfcb62f4c36e61a658667ce52fbed62ad)))) (br 120 (k 10 17 0x126a6f33d3c157fcd8f363286a9ece673573fbbeac6a6f3a53c70deba63e2913851e562f78415e25cff32ce17fcfbe4919c8f08239f285ee7a4581dec0e33ddb5e90cf36d48f17fc47910c86bfc4703d1f9f2857d8aeff9de7bfa9abf0d6be74f565c35afdd235fe749ec23f648778fba59d962493fbfdcdb03f060f8439c3adc726ad87dce3ed78706c0da83e1b0fcd201fde79e01f89abe6176bec733a40c897ae66a99e8f4d2e903362ba79cdbc6bc4fb1f8a2be591365f617abf33f9af2efb2be597a72de2417c92262273761afcd7048ae68c415e5f9aaffe3cf6358f26d11ad717e7168c731032983fbee9e603fcd0c1f8a6f83e99987c19bea7145fb3a99cc77da9b1a59a3c361fe623526c5cf2380c831101a38247e2f3228acfea5478a3fed184b56115d89b0155984c3e833634571f10d269e271c1b123cd71f07c6cff94681d85e470d9a2baf5785e2bae32913f9b9a0715dc6ab2d34536ab5e9b1304ae83e65d37d726733ae85ee40ca2834299c0c51ce12bf07c25a3cc888f09ca1fe0c48fc50aeeca4a714e62a533818fe9a44c5462e8dc42a679d4c12fae4331a137dff660fb28579bacc3704afc56129be74cd4c89b268bcff5c51465f842a9e39242fd75d0303c1dd7f70dd8ceaf83cceaebae1224d098aee17e46578647fae658aba15d77d3eafc12579c21a1a64a092774c32dbaa732c297beb939a29f57e17abe71484b910886bf4c8f48b1d31c6c65ac45222231f8e3388d0a3ecb3629b3e1e853a6391c7c8f31e60fa282fcee90af8988b13200ae6625e71f8eee3ea5a384a8d20ba974a8f131ff67d39b3d314c9417b75cf4867a6bf0bf4d5c5e1fe644ae2f05eb10becdfdf95c496a87cbf4dba07aab4d5c725f9d48b037ce671895e529b14b0ac3c7c2fc4a6905cefae6962b8f942677e6e28db6b44f671ac52bb8458ae4b734f2bc794ca7c28f23c691360cbd858e7ca1ef0f35ce67afd4d3cb91e4f17feca28f708b0be965170a3c5b99de3bd7f9c38d13d1e6bfdc57713c36ee29b78bf5ea9a794c6ecb1e456c8f670649f4c4caffd970dc2b51cf9409a3c22fa4930911d9e5d2e4704c5770359e5f3e5195dc8e65cf2f1e0bb1d9edf29fc9722a697c27a6ee9ffc53c266f80c1fe629e13651604b397c7d94df3634882a80d5e77f23e695df22ee77f1226afd31bf1c8d247034f331b26a99fc48b06e3483ebe28e1e85478bbbcc68de37cd26d3098aee4d2bb78741f5d7c55128eff23bff6f8908660f57558291c36a13678d830ddceae3e0342d577745755986bf4edad9f) (k 10 16 0x70aca0c01ea4523f064cb514dbbcf94658a379add87e1f9ba10337a4fc214e52ec6e1977b3d237e3c8f26e7ca6733e53b8cebf0331435aeff090415e6b1d1871e265491e3f29af6582bcd6397f377ecab017e6dd978f08677e62fc8f8f3546cff066f9338af822e8a559cb1cc7f3fc9354cde53cf0453cb0d0df5c370794abb0aee110626bc9985f7f242de8aedf9f28249b64830684f094d5f994cb35e672c53177565c29b9f7c7f121b97c246a64ce6aac9beb86eace5b399e08de4f4ed817fdd281e2a8dddc419a37df2095cde1d8337c94e095e29c120fb05f9a0794ddd54ce6f44ae17daabdd89c359a99099ebdbecf5d5e58f4609fa4d0761177efa6c21f494cce3fe11c244dcdf8cca28986e5fe443173e9b790030f91361b268d8c9ff84ba90af149714d9214a4d86e9f4511d91546e850dd49b876298cc92431bfc8a7349a6ee12e3bf7d0cc22a4d81f1e4697d099e70b85cdfd3199646e142eb3f206257919776453199f46fe14d7bc9be62fa2617684c87647f6a809c14b285268bd98d0982f4c666d4d984e45364d09c376e8c45fe4171b22134bfd86a30bba63e72b848dea227e91772106e5ba33f09159049c84739b04be4e9ce8e142708cd5934ecb364d590abd6e5c5665c5473463f2114723d9099913600c348856df3ecb479c12b35917731e42a29c8450b9c511f9c91e90e52eed9d90f601bdc83c885f1f39753944d5f84abb09533ce3f165d3cc8f1f4c59d97480dce44d9d3e058505f1e123f04b5c74edf8944b908c53b84226f3e52cc124e23caf659a15cfa2a32ed3f67e43657b21b4981e17e42e77f3644831b8a513e9b70f4bcbb8243ffa090dd9a47a93ce9836ee7331f0bd5c9a42b78926abbdc186fce1d9953ba65188362673091f6e9c27d198bf7f3701f55fea66f380fd7e660fb743d8c4af06e514ddcd86c7f3e1e3f857a1c3b3ea98247dba35ee634e13747f3c991268ce6caf19c951309caf22112187ea64ac1efe2dc6cbdf41bb7aee5bbd219d7448ca2bc48d1bcce7aa65f3fe26b87aae0f4bf0532dd35f989aaa25cf4e7c378906fd7b90f4e9e67e0ff9a6ff67ae1af857b725e4927cb2866e89f2bae82befdfbf197cc8290886bede08a12f8bcd90788565f31650e682f34daa964933b672fa6a6dad))))))) tree0)))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000080100000000000000000000000000, 0x7f440000000000000000000000000) :=
 (br 123 (br 125 (br 151 (k 10 16 0x5d0061b5c827ac3d42cc4ef95d743de9160c33b754ae1982065d56f98548b312e2817683aa5364413d0dd761ea570da0514b7fa458fae267d73d2dd5c48d7d75ba767125cfb4aee844e26cb0ec80ce709a2713689888d0ef4419b33884928360e33395dc4df30890460985bea63819df30848d1e45e1259d7e615c4e7094af07e861796c78e7ed399c76c53a0b0af9d8412a39fb42c3b28a111aee1760833678c10b9e6d8461128f28eaf05dc192e9c6cd9ed3a23ecc2ebbcaeccdba40c9b066946e866cf18c267d280cc13a8530d9ed01d0f102961b749c40b7657077438cbb8b2c28241fa0e672f0d67a59ae24881dfb11a567be1b5d148efae13ee8a559a00a77e364374df61a348b0dbaa31c47a41f111b0af0afef049df5fdd1005e22367a9be2270621fbe713892e7399057bce226a5cf7cd3a261706802c70aea4277c44e0c3f9fa90ecd8e722110701f131c8223ce1da96cf68138917f09d3ea8a8e91e52e7d4752dfd71029eeb891d6cf3db1728b361852dae943d61db835b0f30c2d761f78a2e943c675ded8208d9b0fe89373da24f9f78cbdaa28f1f53149f3186c37905813ce5e308de986517579524c38f288c3cd1f0ec228a826d45414c4f98fb33774f2f936a051bc61e67b062ca1e2cb7f780d6f613ded839e3bdbf3966c3ae6d36e59d4d8879b60e31645ba88171c78a5da614775102f7e79279f8aa87a5147c14758f678e916eadb46dc828a6dcd7de36f51d63e88bae9b0eb8ea31c7d143dde4792f108ba81a4163abd996659fb7087da0db3ecc4a0e7537e0aaf1f8c4c9) (br 141 (k 9 15 0xbc7fe92314a5358cb1ceaaf45d04ffc3fb223dd2d91079926ef284cdebff66ed813245912092ff6ee3bff91e1b618b36e59f7d1338a3df4a0aa5f6bef1ed87320d1f8b36744ce00c39664edfdfd1df4a17d5ff41e204f6e4c22abcdd3be6558aa04e23ee67bc205cb6e1cbc2ef311149ecd04e93a44f960c824180a7793af8cb64fe6c366e88f4fb0d847a444c9ed8f8916194123f619b23c712644b572809e6d5269026ddabee9c72d7c2f5d5523ab9e3f64139ccddcb646e83564af6b38a9433d560c3e57a49bb62efbca79c77d333edfaf8345b52cfbd1f04c95dea374cf3aa946ed8797dd3622ec3bda66528131c1ecfdd2701ffaa34a0bc2fe63878d547a2fb9574d8ad8bf61865bda9b0c3ba4d8ac3161a90e03e503d9939decaa81fb642bde781c1ff75483ba95f7b0fd9157a45d0bc17e1e5d12fbee8b0d543e52240285244e36fdd1e47bb6ff8a6be8349b0f9812805215c5f7dd6a85879525aa7174c19d25b523f963edb83e5ebb1c77ff5866532e0c3e5f142f2de716e0ec32f409f31b13da6fa3c7747fb124aad8bc9bf1d1fd42f2050bed8188938d1025279f6fd7ca21324355c68aa8365d138933a3c27125feecc2ad98132409b704e75f0586c1c4cf66e0e3) (br 156 (k 10 15 0x8f35ac3b35d23484f1d661063eccfa4574999fdf041666942f8c38517b61a96396186be63de51091aa80285f57ddb8d9d90376c38d30a3747da558732a31c47a43f0f82f22747aa6c17ccd90bf9cfccefa3ec244ce364cefa441f08bb8f76cdeb08e63e2256391c7ba04f5e6ad91100f89c1e1143ff84cf311f3b939b11a47c9922009f7a7dc7f9b2a07ef55fbf2258764efb15c8159d1e717d258e398c1457899ef71b312358f6a5de4e5e7d670a4fbf9913fbb0c5db0a40cb0fa44156212f17db63884e5a8d982fc3d057d22039b3a45892578317663f9970601ee2c26c255868c3598bb617b620fff1d7d7ba29673fccc14d88b0eee0a7aa5b1ffe3a248fb3e8bd06179d3f43d49f1522e81f59f6fae29886ac2a0c9353973238d7499c43212b7a4d313eb8c15979c167f1d224294d932cba25ce5933e58978898e11e77fd6628bbc5e1c1230d718664fe5f3b038c35dbfd85d1f089d1098e7f3df8ddb9917419c1e04cbd5f38612bc16f185fc3fde7b42b499de2fcecdf32a499a23ddef1115a92667eb8430bc9f7c1f3617eed3ed62430a7dfeb9134f96cd892a11da75247a33241359fd455d724c168e031f2fce0bd48cf83cdd4cd127d06bfd17a89c70999f29b62c2ddaacb520136b9fb31e36c1948524194e59b36d9126a47c8f07d48b589b46a9b2f47c6ad927c8f294c57a2e1420aaedd6f1de882f6a8966424c4d664c822f6c715e64379c0f8f51cc0e8e3f99220f85e57179d11d61ddc142ee0f2650ffe47692505d22ce627f5e252e890447ffcb7d664a95c47db3257ea7b1d64cdbbea4bc21e27d78a5cc380fb45eb30dd6beb0a39d9fb13645f05fb22c19bd58eb0c48062cf50bcbaf1e2cf50efd7d516c949333b78c5) (br 161 (k 9 16 0x16efcc77524ef3c7761161ef84ee92957664415deb3587be276fc4cb1b081cbeeeaa10b9c24755493bcfea6785e29cb67dfda3e292cf3cb0c07cf1dd0388b320740a2707bb9d0df44e3869ccab67a99c47828712476f43448273a5f8cdf08f4b642660bbfb7ebe591b5529a6648b8f0260a6f86910da7dfc6faf87ec8be4caab0f52ca4bb8efc3c8f290e2f3a4be1f122eba6645953f8c6f30528b99d2b361f7874e33a45b6d110290ffdb85d7f1842dac817bc58744c6171e31bb8ef44c71e1c8f8e6d0b1f8281cb37aa492eb786c5c7db904ba47a05ce242cc577164815ffbc2506e4cee0a1de3e7da592ccdba45cc86c174a1177007c1f65dc24c641f69b2706c66081c9912d66359a3d74bfd88237fccf74df37e6cf67bb21fedcf21cd83e11219ddfc1e4f89dba670eb7cc8a59ed39b6383bd8de6f873abbf42f8815bc6fc9287b62f21055f4c902bbb7c8290540b042982c98e1bc82d1c649ea6f98cd8b8f0a681443e4e327fa8df992cbfc78b127e48145fcfb6946784bb827a9d73b5f1) (k 10 17 0x1dd75ffa88289c593ebe45398b1f0da7e4ef85f3b8d610a55d2967caa2c9904acd333b133edb7e55ce41096f22731cc1367aaa48824e2afff66ed99c099d91fc45b1f04fbce5b755bf0b63f9c666cea572260f9b133b2da98ab5f3f303f6dd42c17db30cecb67704b6dd22f881fea75178bcf320eebbd5d20d610aa6c4482492a928b05bdb98fdb6f8c30a5f659f31f107982f930bc384e27d9b1cc63905571b19c4faa57096f0bdfe67d9d2df8a07f7c0927611a4411b32081e1795e0631e99a5267a47f3884c1b624a0db07ffd99b209670620891f49df16417498413240bfa41ac24441b66fdbb90482330822caf6b0ef0524d8b35b1f2aff17c1c5e579917f38b743cdd6f5d0580f09e946e7c4f900a457c82358cd5587a81d82306925e932447c6725116105f485d1f17482aa6725165985ece4e576f3d85cc91b618488176dd2aa03db9d6bc977ca7127320f5ae98d61d94e67adc9fae4f932cf6bef6f1f33e366b21f124cfe6b0ece13167ae75996f26526109b7f1829d59e5ec79b45163038f088562f3b3309c4b330adf917989f27c939618cceddc30bb8ee71a51615b0ac3e76c829de05cec276f828df9e64ef1d49e76061e712528dd37ab22b58cfa527ae32dac87c76fc3ad2e5bf8ee4e74b38efc50c160b6a8eeb7963bdbc3b5aaaf8cfbd0457ac3cd14432c414e71999e52df7a2b9673b7315eb081f5148754de78ce4fbfb47c4ec88863aa7700ece884e5f8c2c351cf3619dc50ffe2777da21852effc29772f8a15accbc5761db3a05f3308b777ff51cf22c78c23bf65bba916eb7e5876c090c3ca7038866b138918561cccec09365dce18561db16c896eef94e4997ce64cc486bb0c225f333b671e83f079de5288db8b3fe2977b1b08aec3ae23d72ccc267dbef990d77a185bcd966b6612225aa0376d8430f7cbba4e0b2cf6ff14a3cc209cd9334b6e0a098de60f3bc9cff26586df322bcec13d990fce0fb7893d2f45b52cfa51856cd8245396c6efc7dd902edb682d3e1b1066e0ed1333e08939b067f56fae5b9ec1b6aa0526ff977a9be2c7cff2e95d1e0ed1f318521f681c2d8cd8b66c566ee361f606cbbb56d4844ddd590f884a12bb847e713b66791e3f1c101aaec32b974bc1a79295bfe4744d06b620f98d8244e9f29f139d42d0c510b75434fc1438e785d6f53d4dfda3e3b845745b22ac867429ae29b73c9fcabc3c98c216b6afdd91d29f1605db7306fa9cede78f8ea6d3e3bd974882ff3481b82de0f5d336d54afd))))) (br 141 (br 91 (k 8 12 0x5a46f334265bb78be4f264b49326f427de3bd54b704978bfdfee93b5bbbed3017f8525e1bb348f738be40b762797cef1ebddb485eef671e9bff6a672307c9fb436bae75fbb18f389e8c1e9783e5fcfd7620f8ef5f1eaa93ffd30b7d437ff34837fe7a0e6ddba0ddeb4a7fb73496d1cf548de6e8f5e43bcdf773486ffd6f33f46aa62d3879aa99e86d3dfe5a6dc391bea5a71a94cfd06d69fe3ded281472b4bf89102ccf793e49b48333d4cd267c91bd6f321acd2992f3f85bf6374197cc9e7bc49b717a78376e854fb113d98f7b864eda75b85f86d107d97a96d949f1f86be0dfbe673ab) (br 101 (k 10 17 0x5d9e45109f3edc8f28e7b7cd233e6919fccdaa6dc7fcf29ef2dc5ef357853d4de291493ba9d3cf69e85a7ff78f42a7346ea7f587b6de642ddbf32919ee76c6acfd467b9b5671abced6e99e51678b0faa96f39b3da8932f5116dbfae79a45edb178b79c4faedbf3c5bbd3ba9ea5b288d4f25fcca48ea39fb574b48b48be92d3fc0333b3e0888b4ac54f50f3d4531ca65fb4f47cb49ddeeeb1de8eeb479e2655e3161a3cabc94e578eeb254de23c88de795d3be66ec52df05f7aba3b9f8cf295d1f162cf47d92ec8d2f50ef5d4cdd83d4cf787ad43d79fe586abcfe11b0c8e3f7bf0f9e8f23ba95d14cce7174557c9e97ed3705d3f511623a92d347a8f25bce341a471a8e9db1cbc47da7e3782c3d1e675522d8d7ab7459eb579763c6da214dbc7996a8eef77585ec2d866fbc8221f98e64a2f26484c7fe6d58fb4250d2380ec97647a9b816eb9cb6ea0d2df3299a5ba288bf6ae8da7e1a7a3f947bbb88dd6341a3bb995197cc5637aed879030871c88528ea2cf771f1de79bb2db78dea55e8e32f293eb79c46b71e3c5627dd2df1ce92304c69ee5da22c67fb9ee791f3dc68e96a868345e6e299e8f929c67f729d861ec71745d03cd579f74161f0d52ed3174be3a627b8064a5b7b9e5aa7b957bc8deb398d575162de7731a733a699d25e531f2f6c18295119b78eac6a5e4a603aaffef23c32e3ed25a6c3bb0ebcf2907f61b783ddbff7847da6edfdacd22918d4a3b6fc6647866867fef11c8fb7e331d4dd0dfde458776437f6a42616f994cc32c331da4b4f005931b561adf33ab6b1a923c78cc3f2c35a73c1a334c9fe99e85156337f790632bb4aa719873d5699a5ab74c66a3deecdd5d3a8cf4cd2f78cfb761b9239b6898cebdb9e1c726e961ed63566d36d29b7f9b58e0d30471e2c8fea1d5ab1f8ed36f246d494cff1781c54eba2a79924c3f4737abf38b0e4cfecea9c5d36d5e5ed4475868603eadba75b0f73abd27f9579773bc85a7fb3b331b64cbcce1b9497aa73d04e57266d5203ed10726adba11ee62ff918f772730fb6af3dc2c48ed6331ab2c37263b4c912602953a4d693d1761c8c54e58683014e64aedbfb) (br 97 (k 9 15 0xcb06636d4f20c53eedcda36ec53c9dac3f79c4cea72691beaa8167605f8f914ddba2139a4815e46e83e29f6816dc4f07ce7eed2477b293705a3a28dccbf624f49d9d7293cf64794ceedc27ab15cef39262abdda4f6affe1e98db4758adb069ef97b5560c3d1fe3b9db0b77a77122ee7ea32ffa8ed1f362fe40a5d4fa64983fa9c43fe0f93c4f1bff9a4daea8a0dffe20f2eec31b2ec57ef1883197a9c7f62196f23e7ba3cdff82d14da3e7ba3cdeee696e9d6527f8f11769b42f2c193b5869e3af3857879a9e4e3cb0d4fbabc12abc2352fba6d73260fbdea75863d8dd18254c9333bcbdd37db76ba2d2ca6d1ffe815a85357827b9935d530a6d2653d87533a9bae8da1c7b1623e5eb6902dd6619bccdd875535794cf637f91d5490154f9aa9e8b4aaa053d9b439d4de67f95792636a787533d29a0501f684fdb4a3293f685ff7552073d80fee9e7a23359b5feda05e6215ece64c8313bda41d5e0c64fd8799270cea9de48329abc0271d0637002794ef0bee026c76fdccabef) (k 10 17 0x1185f471c40aa36e17f6d8606a3e75864e28db8b7829e7b96fb6c392de2e97c29a26d67a504f3ddb619394a2dfb84f226faaedb0e4f78abec320c2ac05156afb0d7c3d926c3171e2af16db44b62c3f64fdb9f6e2d85c78839a48340a2dfaf8d3df3f3816b2a4ce6755e93cc68a40d6dabc2b2799f82c53b68f7ff284c0ba13b7284c4903b9d9d36f61840aca748fd0987a40acaf6217a4447c05bdc8b41ebe0779c9d88a3f348533b1edb924be33d16693d1ee82fa562db6f61c0510288173ac32691b5878f886cf619e87a8149c41275b89dcd2756db7b0e4b79fd24da5213f4a7edc9d8db26dec313b5bfb3a4b0cbb760fcf7f9b9b44a7b87ae9b7fdd47f3b5338816ec587064f9ef39e858aded9ac4a814be4e65418e83cdc41bd8d3d16eaa2daac196fed029c313b0c34d2d078eb7ab159f01433f6fb804f687275ffe2dba9459fb6dc0e228a8d9d81c34552acb9a4da2b6ffc3bfb96eff6d02c9ef122dc139c4f10c9e7a27dbd8603d8776058476bb6fb6c392de2055132b9fb2d3ee2d22fa4f640a542a97dec391cdf6961a3f529561881440a2d8d1961961e500e0c40becbfb45876ecfd49c6db72d28164f78242aaaf374f17c254266d5a6afb707b57e700ec13fb9ef2c6db0edc496cabf6893b49c382a8d6dd6d232d1f6ba9bf7ff14729ee6e217dd6fd86f5f052bf349efff78cbca736edfbddb7b0c4ec9401f0ff9efbf3ab991b50297640b6e15e35b1aa8edce33edb0c1adfe67bc461b2eecf514614ff97b6c307bde09dfedb18ffeeb7b738b7fc37d40dce7fcbdb61c1aa8a3658cba359336e14a6557ff787aef3bd5459ead606f5c1d9d5b4daaa33b0cea06f525369ee346d1775d71c8fd4f72386f0e8c13ab6ff0696fdc41a2fe03db619b46dbb8e6da22dc0f3992f536d87b7e5118fa48ce1ddc136d8614edfeab9d7cda7509ed902db89d96d64b3fcf7ad8615111d3061a0bb7a563db2d96c69653b517f8fb4da9d9ac03ca5258e59b0cbd2f57e3f92c70d8db7d738f8ef272b1de4e4c9b7be2d2825c63dfbc4a29a5db4417d589f6d861dfac29ce2c81dbbbf6ff4f32c478cc14c4f2c1a33db619dea52dcdaebeffe1576d869e4109e267f368164d3)))) (br 129 (br 77 (k 9 15 0x530aa4fda1853d19eeb6743a7bada35d43c3bfc266daa8c27474b6fb16ecced916930d70be2825696d2d31601444eccc275193835b78d79d649c5d04dbdd8e417969b7464e0904dbdd84ed60763baec29d9da1beba35d9388d0145ee423276b4f077cf2ced0ef64e50fa2115332716dca1e5e1f8d634570cdd9b613a4a73f89946fe2d9504ee769cd3237b88946d5ca0251e59ff89b5ee5dbf8b2b065d8d45d9b0d86edb927da35a32d22a5d1dec82569ca1b55ffeca2087d10db0b7a32ec87bffb09d761dd0fa221ea65eff64efc85435a3156f5d9ee06aaaded9adc9ee551acdbfb6e7894c24bb6d6a636f8f6e4a6ae9fb50fa227839f7b68b3c51727928b7d70d76f11ccc89e2b4e9423229571df0ab1f48e34a393799fc6dc239933f8cef6da49d8abec12547b9544f1ff242a23159d81d43d25199e55bc0a63db92e419119bcdae49c4687a78759e4efd8d79c543a2ace7e2ed53a8e5891bc456f3a492a7ba94df8e6b4fa604a88b457b1ec5b19ac46ffee061968e496d8cffefee3cc89e6f9bf4b766d5a425332412a6b4ffe24a0a39c479f4a33b3d1b0b78198f5bed2130cde56488f4446c2a54fa61d74cdeb4e7f11769237e5d6f53369251da6642343c7b464e923093bb4d735899f) (k 10 19 0xcd769188c878cd71a863615a5cd7bb0caef640dcb1303849eec4d69bb1cc483ad28601371bd21aaff185c48f120e18664244798f38982939690644e962ed842347bb13db896a0a96edc7c6d4cc46c221e460c90fdb453e99d227a32ec829af5a6421edea64e13aecaac6cf0ba34a5b6315087a984dd887a98493a3610e6a28ccfb50f10f0cc50f2132782266ed052dd05552af417d8163305c147c194761815ed1ddf0c5521e15598938f68eee7769af3e13c75b6dca2124e0ba9fc313aeda8da2976cf846da9fc3b7a636b1b080f6e11e5e9f5789ef247066c2de068a5df1289843943c9903c07a25361bb0304c51ca5f0c1908dca1e09025cb0dd84b29b21cc052f1af6ee8af7223ebc87b7b0861528a249e7609e8d84466151a59fae47635b722d712c4730c354b8ec2c87af77c30d6295786daa91af116d4849eab98771b71e41bb4f14b0a4488d643d79dfff91a9322735288d6471e9c146a1bf538d49e0a3503e82da78ff4b007da9e27a1f4c99075b63873553bb14eec1d0fd32d9ad3e9d8982938359d895324c46060fd1e0705530fff39280a4969825dbc6385299c603f3294ceda30510f2950569d78deb4848ccb4a3dcc260a368a718a59f1e089ee214f147d2814ebc996fda9e8f43e89affe0dfd28b6613e35be0892130d64f82867eda2b4b786d7345fd6979d4e09390d78b63032d2363c1b359cebcf3ec829e4b484ebca821fb4796bf1d103c14fe18d415e945121489fe59954e939b3f6dd8362c67fb71dac6b106f6b1a9b4ceeb9c55cde1c53e0a265bd7e266d4d4e1cf1828d4e99b5252b8aa43dbe0c715d186f4f2339c6388c89f43c4fa56f10f0c9ee95ceda22a7fe960a76c14bf12da9767be9711237f185996f644d953f69d223c3b0969ee232390fb6cc11e0677df3df4e30b0531d3dedc76d2d11c49e36a668f182db44fc73f0408e3f7c588f23e9c61cf2d195ca827d89dddbe4cf19e3b6d203cc30a4488c3cec183cdda677c7fdbc9094c227e0a24308bd69192d22352fcb5843b73135da46e42cfb2ca7a38213dcfc837ed833e87d70fbf12096a2399c7c4c14da464130cc32784782616f097df82c8dac25b91bd845e3913f35c9c0737d733c8299ed7695cd7ac6a39e24a71039b5bebc18e5b98d498d9fc6d206b7905e2105dc8ac3d5ceb7905e28c8a4178b920a41ae544c939849b6c9691bc48cfb48495923099cbc6f1209b276999cce24db692261b2618fb2fc8b63eca4a2d899254255a47125f6199895a64a33dcdd3df994f6ad232e292dc7e6cff3d)) (br 87 (br 133 (k 9 17 0x69540fec36da1b079903ae8f86fd040e076be076a72f8f4caba2c44655b46d1f3d27829af23d741a82a649dbc3fcee9e91eb6bad42386aac196d647e9976fe0d7da77fcf447ff13aed3b175be0a1b7f9e9055f2ee7b0c4c87f2cbac6386f6bac0a20a4e174aacd31c7ac936996368c38c93657fdb127188f8c5fcf18e497fade99e2ef5589648c6fc7ec5d153da37f171e2c455da27b0edc3616c65a7acc20d087910de908315dfac9908d87b4587d22cb630836d85f481ab0d04882e3ed0dc6cfebb6b41eb9f281b6c44c216ea3ac885b1badd8c2ea17963ccb4732fab19ed3baa66f976383340513a0abe2c161a1e9d63b06e3320f8777962dd7b1d905bbf60e93d1ac20d434ed1aadf186e2131eac316de6bdc303786aa828dc1a74c7f79e84c8e03626e05434ed1ed85071e1e638a8c41fb3d9b24ba446221c46221bc4d7639d5b47b67ed5d3a4d8f96dd72c6f984899edf5a50768be8c5f1bf51a08f48cb6946df1654da4174db99eb0d7c377b368fa83c0b8e82bd8dc1abec9d7f5e39ed0dcbe2c6ea891a0f52dfbcb0c3ecd8ca82878cbea90518677ec9ceb761ecd717cae5fb2572a2645869329275837685e5133f2b0d1fb2640ebf647f5f06c92b3b3684efd8dc3b2eb93b65cc80d65b3343d7738615367a3150ccd1b39acf4eaf62b2430d75d2be584267e2cb545df76ede197fbba4899fe7f936c1e957f86e4b5f1ef) (br 117 (k 9 14 0x1ddfc0d776124ed01c8830c723b4522fa4e90ee344cd1c3489d3f9164fb8b4b597458f71330d2324f70764bf9177da3a4a3bf7613b59745d86eed22345d9b0691ebff3e501b3a348858370df2ef81a4587ac78ba748750e98ba43d88df3b9b82ff7f56bbb044e8a37a588be3bcfa836aaf62c3bfe48ed83eeddc5daaefedff645b593a175bfa437ceba6b837ea0be96fbb0686f3d4c845bf5edba9cc57f7f62be52b8f96fd8b3dd0747c5e9272d80df76fdc52bb47f592e46d47987e41a179416f6ce6fb62a8dc74c223c4c6f68776fb6c2be6c8f9161a6d9241664bf2776731efd762ed7f61a3de539b099f3f68dbcd9e0b8f0bf5f3925be6911ff26f8bec30a7f36b537e5932222637cc35e0ec24564b62bfdfd86e57ca2fa41a08e5da165b67fba3c430596c84e0a109d76f8a19f25bc495df617527db38713bf6be36ab9b86b774eefb1a062f61b945fbd8188b03dd36c16da0b75bb74c2e5f7a3) (k 10 17 0x3a86e2db46b1d68ada3430c5f9d8f7070c34ec7b83861a76f7e04d149ded464c976efd8be0bcb17d6fec67afceec849b4a651d8618ee793076f90f763ad695f499d9524965dc3d496c5e461e8fdc5ba30d95b63bad8b39e758dc3dbe591b75a891db07da7ab5f13ac82a6922175dd042211e0f35f7479b5321e6906546b7d222e383cd5ac46da4c8cab6d07af83e5f9a488c1ebf262ff125e183ab11763e3ad54ce6daeb4157e76362b712c7362117125b607e84fdca133af07b58e24b0501bea9174b52cd33d2d83728dc74199db7b9281beabadacf40dcaba65b8ccf7e70c3eeedc1bfbb79228ef1d8999a583b0ee82ddd4f7674a08231a450669ce0ee365774bf77f3c305868554a282b142ab2dd7efc0be9ce7a3330d5b85fe1adce19eedf107dd8cb0d9a73f783743c1a168509dcc8834c2bb167991c3cb4aca14155927732314662593d5394e0d735a41bf3759554c11d4e3af0fcf768c220fd92cddbbec4370d8dc4ecc49a4f6ccf3f7855133683d91546e8ce611c3c9a4a6cf80bde7b526fe6761053cfb32e3f5381846cd244226ab330f4a0e717c8e5f6a9b7e4ce7d787f17d27553963fb0f227f30f4a28d9d830f4a2a32294d90dfd20d3a74e7184b49d75723db0fe9454629b3b13d1770439d884edbceddf50c244bb8a8c0df53dd880bed1eb33bfff25a5fcb65eaca3f60d580b0a58f533bd9aa0b75cb0e1d72dc83aea917d5185543a37ce41e5a33ada9cf3ec682c34eb5a7d946caff7b58e914c73a46ed631dea7a863efcf3df98213353e1f0515d31c65e6cf20db1d79b3e774830a77d11a0d3ac1d4576428def0b7eec637a4b7353cd3072d18ee115b169e18d3a45f71740fc83c5d4cc6ea763488ded0ee74828de7769f2eb5a43ae9838eec3a4e9b3dff9665de5b482135bb798eee0a32db6b1966cb6973ec755898d9e8b7a5b167d38cc6bfec63318ecd244c6636ef48df046c79d20d22748e629b844374ed91314a0bb56fa806c2b7ed05d6ff71bc8db82149b88d4c112723b729db690f4363baec766bc52220760de66111b0f3bfe564d720830d1d94c79af76061b888a937efc187a9c3a1f03cc84577391d80e6cee8249b41f76e3f3c33621b405f907d9888cee06e0f03bb91fccd21649d9891753822bbd4fb100991290aacbb9151fcd79d9014235c7741d8be470d5c7c1143d0149dd7f6829508be44edc6f59d54db05188a3e3a14d7f764f4991e89a47b3b4145a5331ccee3ee4cc7f0ff8e42eec7869db50e93b8f4d0c2c93d7061f63b67fa9872d55cceba119cac997775caf333b183d05405fe2ccec27735d4cf7622edaa98e1dd8b4acc5299db8fff96b2f))) (br 133 (br 134 (k 10 18 0x5f3796937fb1bcbe9e27d30418838ea9cde8780988354e938e3325ff89c4b0d64ea5483e2327bb49243e49831060d61fb6fae16fc49e7154e5b6f43cf6b22a32d41881b2657b0e142541757feb0ffc7ad160d7d2c3623bbb21e8c4637130351ba93ba4e26f2fc180f1caa1fb2ce91abe29c73f8d4f07e1c74af9bebbea8fb3a868befa31c143fb188578e1ade65af84f8541a706ee2348d17c0e351947185382af9949e1f8fa6220ba69c1c7df1622f995622c1fe52fa0cca3f1c831a651de0987cd9946dddd3eed852baa0d76f388d393d75f3e91ca82712c74fa613e3a99d4687ebce7b05816d527c723fb4c4468f9658657ef758a7b23a622bbda347cb3db8c5833d9ee28a26fc4ff92391e2e583074a62cb8e9e1d34e3c187ea6be1b4528ac33ff70aee4515df46645cb062899984f9374e5c71f72c5883af16177cce1386fffb3282f2c6d18d532e0defedb3d8ffc40b8fef29b11389401e8d2558e25a22987e3ff4f29fdeb9910b4422596ab18d524f2c773f3e8bacbae3eb13e8aac9647df9bca07d465a780e9fd6112ab22e8be0eee7d83f41e03ebba503effd08a780eef661a427ccb88c61fce4153e9c98cb4f6533a66c89ecaa5a26bd976913ec3e98e32c4a21f9f29254c20ed326b95176ffbe836459327f776f882bbe9477feb0d3e29f5327d8238ada1e5f3387fe1b6506f2dbb481e884566c3f6a4594175a65f06da4462afb6c1dd3e9d863bcd8eb77645dbbbac8871d5bceabe4cda5d675771dc0dcbd44ce53bd10e1b28d9b0c58720f7507c44d50d83b675515a4b4857adb3a8ef4438cf4d6ec3fa0f80516c8ed0627cce59217c1ff913a22bc4ed220d1e276d19f4ae6527cf041a119fa667533c12227bef595df626412bd8765df62517d1f6dc9f327d13fbc65270d7bce1c5b83fd6701ff8a6c34fa726231f64844ebda519f60e5095af29961d7cb226377c5811ca7ddf04ff6dda4b24fb0fa7988c4fdf099c735e11abeb951ef5e0e4fb22328906d35ca21c5f7b27d86089513ec9d5443ac3177630c08c0cdacfb2bbe8f877b0d3c15922b839b59f67d1f27929c03fb27819c5aa11a94540c8ac86c6969511f8c3666631191ca9f455ab244735e1ff9bf4401e6c429b77b0d3c6aacb1fb162a203d937cac71f4c47bbb03325be9e3ec96f846095eb1193c29d78a7becc5cf) (br 130 (k 8 11 0xae831e1dcdfe9beb7264a215e37d63bfa753ae8877a275451fbd79e06fef53d97a77fb454dd94a6fd11d71cbda3053e490661671863c1bf3d331bc57757395e3d849c679f26e42be7db09b37c3b9ad28ef5d2c772140def3caebd0b7b8fa2307a195fe4a277e7a3fa8941984aeab0cca31493c1195d3f39af8f270eaafc0629f732c21774a86df2948f4294deb0d1e9) (br 118 (k 10 22 0x7d23d21054bd63ec83ad7e7945f2dc5f19f532d866515830e713b77d32d7a31e8c4cb9949c4535c67d457f761bbc0fd714f183b6654ecca9d818b2ea94d5ed8ca8fae4b46d63fbabaa7d4159b6575124c771471350786ef62c36b32853f31f47c2bc339483249c49a5997591eeba31a41b8cced21bb7d708ec367a655eaff4574657b0cdf4937d1d2cc945d7c47cd2961bb8eeea88d04eaee578a75dcdd652ccef96e48c0140a7e67d53275132f5961ccba0f3fb39fc238f73b4d7267bc5746ff61afaa9fd619be15e98e8a3bf50af2664933be8d331d2dfbb1448eb769587d22bdbeb94fe52f532f4fd37ca5b655ba651b932a64ca9faa5b232f59cd77676d649514132d86fe5b3b8cf6cb71f4bd5ba654911d124f78936fa94ff9948e0853bbe923b0e34941d9eceb514c8ca4eeb6a23c9d33148232a3ea7491d87ce34932eb0f4a761bf7e5354e5b232d919aee86f67d52b99e994da9331634b59d67737ceea9c754ef0a8aea1ba4a3230cdf3aa778e8aea491bbda3741e74a2ba8b0f991f451afa66a0f2d88e41e47d2877ae520271e42b3877afccb677520271e33ea350bf648e9a64475c5291d780a11d7138cec329b39692dd2ccf79d2717733a3df456d883251c18eeeb049af951f30ae068e3e8c02e58eb6a0ca4905379aafc796196193bac238f67a22596cdf2aa4494649df8fb4d711837ae528ca8c6fd5beec655923a532f5273a9df699332264eab489ebe52bfb208ae9611adc02c7a1e37e3ed327eebc2ef8bebb9f4fb1e47ff15df1fe3b24e5b66f9ddec99ca12e3d6e4a3250df15e756f15ae092df1c6637d7fbccfa15e7f067695868dbf5e3c2fff757485f0a7e6a28f38df477f42c6bba9d64e50ab5c4e57e632f5415a5bd1a58d0bffce6eb6a514c34761908e89b9d5d647d13ff35f195191e2bd421f9e9561b7d739918af263e99764929dda39939996891e990f814e3efcdfa3296de56f133269fd5d) (k 10 17 0x3e7cb7cba2bd3ca673ca4f1949e1d4cbeee340ffd0da386b9e5b613a3c07221f87f981c32231f29944e654b10acbf49fccfaae6b1e398afcaee08c799c469ae57e5b637a41b1ff3398223f25550dbe4dcbb2c36f288de06e6e050afae1b5185414fcf2148f4cbaa25b99af993f2015af238de5fae9e7c97aea8af0f64fa09f052fd707273bdaf12da44777baa5de599222107c2be56c857c95f29111eae064cb5e09baa6fd84303cca5794eec25da5c4946f71029c4ea2de15ebeb4d716c57c18debf4d542bca62efa51f5c2bc53f33e92c15f775ed24195d3ccebf46348aeccc578965d9ed999ccafaf69038ae9ef6ccc9c88ae6e47fb3635188f0ae0e9efa7d358f15e3ed3d23489cd2427afa9ff20bf91fdb8c577249131bfe32c343ffc491a29fedbeb1bf1c0cebda4b4acb7c4735fa6fd709ec25a77f3cfe378bfd6759ac4f824ec39c69109f1c6c1b031d541bdb48063f20c7e64711f1c9ccf77da6282bda73c7db4c7c349f5af778afcc6bebc7da44ec21849ccf11b4c71a8c8e52a2b3c07228a1bcf75562678256e89c271f598f7a23984a514ede1626f0e19e45675f5c9dd67781ff9bf6410b149839bfe2f6cb0f3b65403cca32dc4c2947b3ed22399b2133945694cac25a533647ceb3599608d682c244ed86eb791ed78a5528fcbb4d9588ebcb38928bf363af2d44758fafc858f9c8e51b31e475928a38fe79441f52598f0b3c695c35f8960fa9196275189c7c7239447f3e5dd2d9444e52adc4e39af11e6ecb960f646ca2515fa39652c77ea28f9e297e86eca91f4c444ccf33dbdba275a63875c7adc4f2c67fd308f88fcb07b207d4b3cdac6f41536b21850a5421e6ec91231c55df21b85611762b8f9537d65901875cde5e621b0df595d84ca57ebce1847c6d673c2aca61120fca6c1bcb654de819f5947e1d6658f1efa4584ca4788324bb1e260730a98618f1e4411613f462dc92881ebe5360191e47c172c1bae2b8270528898a66bb5728fa9932eba32bb59b95d444bd79268fcb2b875fb3cc3efc4e7f0ab989d58056bca7d152b9d6ba831e44aefa2d3fc4e9396d82be7fa2a3e927303e1d279f29b0333aac213c15b39a3c6115f0633eb95d2d7d548988f2bed2a26e0af754af056e4804f9a3497a8d257857912ba3c97272a31a03bf845131bbbae5294aae7e2eb38fc73a39713465d9fd767f234cceb25c4f2caeca6f8926475f83e3f2fcdf83f4c3f576524f307f3c395c0e2ad7a22ec9664dfebbf5)))) (br 117 (br 134 (k 10 18 0x4428afab1620d5aaf379c34157e3d71a978be1d2fc2a0c15afd735f743a5f0c5079634498e14614fd74679359894b4c028d20a8c31055d8a4583290ba254b74db1677877b60785e8f04998bee1d277d8ab2295e0b24cffc88493ade49b48f21deaf5f551aa65386e92ddd7994c234890520e70e276444b320dfa5041ae53b91565f77ec19705560c2aff095584434531c379f04e8ba5a54b04222557ece6520d14fb0a73c53ed99c619cdec531e0a23a906c1cb9213852aad3fe5d094dc5d04ade4eda9b8cfb70e131199dffd05a7263b15883fe82aa03ff08a6558376982745a6095fb0853c91776f822eedfabc3bc4cf748d73719ede41b3ca7bcef0fc3630c8e3f4c412ab5a72c662d3af3c844d5beb825375a41c8e6ff3a7059376169bb5bf7169d7894ba0e209d354853ff74bb49829107ecb0374818fb6fd98baf9748fc934160c884b74fbb62c04c1be72585dcecce15060dc4a5df55690b20b7ecc678530a0c8fba2ce156f2c69044477612d2570625db24a095ec44b3dc0c568209b7c4bb661b332cba7df8af388f490674db171c07928206c4c44dfae5fa0d264374b8e15d5a09d03c91be7889d11b08b0f30abcb48c6bc5216382ee696f81d73d55a42cd62800e178655ea716b8d15d4ddcb7f1e0c17ab8ccdf37c0e1457bb7d8235157ddd78bcf2c5dd30971c5f05cd24182adc97ce88beb3061822068e9611d31936f9e1d2f8e796730b5f9a42ec72f9098e726debb78654541f70af9706e62d541a16a57bae9760b4b2533c474b1af828318b07942aff6123ec89889ec6eba25a094c226e89aaff0d9944729cae535f55bb034be965d04cc777e99dca6f64f04973a30ab5c7dfb62f912fd3e8bc4ccaa3b9191af7617eba9a647722360e71868a8d4a446fe43b911b270a6281caf4d184c73cd8bb1a8fbeabfc46b31968d6634b7cf298bc3bf4cc85f56bc510a79770bbe7d3663dd1a1792ca62e5225d8339e6c379aec452299d8473d30f383fe92ab22b3c51cb1f87f143fcf228d4cca252cfb7194680fee14c5117d5cf3f1aa98d4cc013df1df2a661a53f78e4a6f84cc0fcf365700f1390b1dd323b0e2cf07b62ac8877a9094ef21c933bd53d35592598235c6f0de44dfe8bfffe42217807d7563259b07966be59807acf62ae4aea78f7532be3caaf33d7d321c11bd5e69f4c7bacb5f0ed3f92cd942fa391ddefaa8be15cefeeaffc95c657436521928ba4a39f6657178fea377324775539423a7996bf77beacbb2ba98cfb4fd6a9761bd1ebb57294c6fb499e96be1dc514bb3e629adf8b7fb691bcbe979e747bb66226712e15dcfaaef541c075bf25bbf32900ca5f4960f9fee0d9) (br 132 (k 9 13 0x1284f995ebaa35e4fbb13d2ec8855eb9ddfb85eae27839ac9cd7896d211f99baa57cb32440ffd5512ed583e361b227614fa11aef2572b9b8064b4f3d844e86cdc570325a7b8140311eefbcb2f74b06c774b4de969f646151e79949ef6fa177f4dff0968f94ef25fd0e52fdab03627bbdf2edac3747bd88f0348af13b9a79663797f912ec5fae7d5306f381e09eec8c98553dda6b8379c0f2ed5c88186ba6ae13dd57abf5ec3af6358cc0367c295f2e7ef17c2704c12d5eef2fab17eba5a31a1fcac683a4e5756e41a8f381a7425888dca7f0eba5cb28ffd17ae6aec88f94b48d0573a4ee44cffca4423eff705eb552d5d9f76c2219f7bea9cc41fbd3607ef42ede81d12b9aa35372baff30bd9e0fd39d8ac1bd7bb6fb207c9cac6bcdf0b5c8e5b1a115f1ba31e4dd51003ae6ebe0da8de80c7ec88f44d78dd7023ead983f444e36372e70865db93a0d068c4ef94b211fe5d1f1c8e4899e231a3fb30e6cd137fa176f43ddbd4b077409a9b223ac49dd23adff3222ba4c892c6c7f5) (br 122 (k 9 14 0x2381a9673960d6583688d85e1b94aee738271b1e4190798a22fd7cb9c931df447e2ecde7871634fe817d56ec8988e5df057aaa4b2a38ffe12c685e49ae13e772570372e714d5e095d2f2d185d6f208708e0d32f5b1138dea514d792e7edb03c91dffa37eedc8df4cc316597657a32ecae6f4615c586a32be5ce0440eb90a11e67e1bc7f3fe9f285658fb32b86faee4df8f6e91e6b3965176e417ddc4f7c32eedc8251f32d6713faee2e86976ca2cef32c352e268e89b8d5177ea9bdba23c4d9e678fd112dde52a99923c8ff547dd78a72c1dbd6228e5a396d1e1b5305106d8fe5696831e52be59a89b94a5986289ab23ca6ef28b01323d9e25b77d50d65700a5d076f1954b3cd92667f791d2ccf5346f4369917a8855360dde68804e16677ca2991f665477d48371d2ec963f6651bdcf031f64c1c58abd33f8e7e87b4c735daa23b2e3ccb32ca27ed511062cb5103b31ca0db3a071c3fe57320196e087aa69841b36f81d75f1b1ae39fa599acb3461e6befdd85eaeacdf9d9) (k 10 16 0x2bc7f4873f68f3704e59f34ca7ff222b2e84f5d2bcf7709e8a3dcca0f281c998a17f98d8f13dec99d7916b9ec9e27f3333c1e79ffc410e8764cbb9cc7773075f1aa0fec56bb2675e41ae12f9995e0f34fcfb22bc1107da4c780dcf4f069f2839f26cc57821af6ee45caba8ce909724538571d9c4cab49f79403fb270fc99f7f4241e1b5fdbec9264dbfaeadc84506c84a2ba595e0a2aa835172839afcccf53576f7d924cab95e0ba447998bed1db01fe81f22898da78bb20aee2637f427599ad131b4f26566e558e41b853cfd37162416f5320d75e9454c1ff95d320f776427197ea3cd89e8fe63eac4ca735c47f35a6ecdc01f9e7ddf0af1b8f0de556650dfd278af9ca3edf4dc3665a227b2ff088dc156ee345267d99c8de99ca13acdcc7bb365e939a67fa7806358f1e2275c990bd5d5847a53c1f07c6f4ce5067a48fb778a7b888dc2223f29dfdd59967d577739ab9075e0f1f6442a5896036f9de0c267bfcc2d35c0e3c6a5a6ecac1b4c4e7975cdc6843bb2ecb34751af040dd3844af07dc77c72095e140e89666d59446cdf3c18899e5bdc99ca65bd806d4f6778fd232ed2b3378a8c56922386c4e082225931d97a1a570dce7486917dcce1a47de50bce63c8dae2f6b9322f35ecbaf20f0df637958dd3cb99bebe715ab84799cc79cf6f32e67eb915d1554cf577245252388e83e7ef132d2e635182208ec7eb9358b1378df4c7b73d8d7822c4b32cdd5e607ecfdabb36ce82947dc8574bfa2cc7fd825b3cf96d96d446d766e514c86b1e59d7516a801c7d9ad933b7e57514ce55f2d8312f4a31e0604ecfd85dd98dd737b23ea3eccee2befbd81136dfaf1e6e2647c991bb5c1c0fc83c37db92983a3b1583e50fdec6e88d773f6dc90ef24faaf9482577720c78834d5d544b4120c7fbb22b932ce07f78925f1a2b397ca4d7031ca732bfda585ea706d924921c6a5e25a290632da5463dceec379098e6df34c91463c23cfe6b9ba308ddc3db9527ddf11c528323ec574cc2a0fe9455d1e5b48a422cf94caf642e710551af76234bdd792e4579273bb466e4915dec2487f2dedbdba4e89b92268c6b05ed68993924f6d7323502773975c7b0773f5bb96d9ec6e511bbb90a4c932a63e5b3d22dbd8963e77a9c903e934e3bfa215073954df1b8f7bbb3dc839c1afcc79b1f45fce3435f92dcd615063c4904e98d4ad4ccb5fafcc47fc96ecf068a315f991f4420f3b3f625a094823e6beaf1e039aa075fe7beab67f8b)))) (br 121 (br 130 (k 9 15 0xac4aeedf259c49657cfd636c515fafda90ac9914d79d8962beb29efd8be4df47873b54fd15faca5d259ab1c9577e48a6b30cc91b976272654c33277ca569d967df737d4aa5592c712477a33eab497573c15bab7b1e2f5586e8fac7de91b1ef23feab12c4b832ec979e239ee3d2d58bea60e711e52c677c990f3ee3fa64d98f9f63d95c98f11d2c8c0652fdaf55f58db240ff681fddfa5019b3923709686258c91d1e19b3561b649deac6403a547ef92d1053bf76463da286a94e7b3611f5a64888dbee98ee46a4ee98a51ff50c14ed51d8966a3de5747fd565e2bfcaec4cb79320990b5c4bf91286bfe6bddb904ea30a5125fc8cfbd3b977efad0c4ccec7afa47853f689f665cf4b08475c039bdf35c9cf44a20a1c47b33874789ec351c67f0e8d79209d4b3c56af1e2b222581c6ef8e9b31388f52aba327ec1) (br 134 (k 10 18 0xdf166758a7462ec3efb91f4eba7ee714ca98c87a29ef7d0f2477a5bebdc234b1956759487e595314388e94cf7c92ef3238bba5c28a73b1e94c06e3f49612e7832b88894e4ba532bec5053593d609403930507c4a22925d39faa63d29f5be3623d77d7550aff6ecfaee2bdda3227d367c88f6e41a3909fd08ee1d723d895fe50f03f06292652e392812ccb79a8cee1ec5f35ce6f625e7fdd7852878692c1f86d5e073dfa33c6fce79d8d7ef72572bfc8c3c76b8d69f7877ea7238ceedf3f57584f9350463287aefbcbb7cfd0576bc3f906577de14fcfd5d15790f13843f86d7e4157f0d3b99ae6a673ad1977bf6223a907a6b1c1179ae1e87e7f5c9de29fa09706ceee4191f3e5d89de0673ec50f15fe90608b548f9ec6cd5978469e9cb2c8180ee489927dd66cdaa018c274efc6916e7eb23a64fbd9c291a4d53dd64b3ee819ccc3367ef006ebf74b463c80d6452d53dc6ceb8d2b385185d68fd996f64b3df3807cc59f36a9be0324b7e348322abd571ae0e38c9f7b3853bc96ce8c686a7b33dd31eb3ac614c44b0fc0c93d30b326f85dbb2b03c9eb790dfe934fd7df9c0d615f6cce459b339bb031640c47d7de591aa0b95be6ff5a58ca9367d3cce959531c92fa217860da1f242150f936e5912fd033ea93eb38f7e1b53dd1dbd2c5f0dac8188c216cd1fbacc7efcfa20f8aedf85362f7b31a8e00dde8c7bc1877ae6e44ef41c50bfbba791597837770fb108a29ee22a349aff2537b86e2e9160d457d4eb8ef2524910fa9cf930f22573e97818ac560fa9fbde4f73db30ba3d2f10b1e991ccc427d4e1e4f981b8186fde7ab27ee0dfb87b1f88b777fd17e7677a7659277ef664ee4e3d3299de8a276bf0ec3cf79df17de1a43cd9184548823f95f5387622a3f7b335e2b79276ef6a75fd8d717c8aea88f6e5f853c87cf09de7bc9de8f264ec86949fdc1d88796f1312b3114e761ba4fefc90d254e5f499ea920ab71285eaeb7d4e2bb5f01526475b872ff0c3753fa2291d53a1e3eaa895f26e475f3d990395403dc404c5e45581c8caa0d48d7573b2af29af853ece1c799250dd265f3d1c55ca9d595cdc27932bd30ccdafae1fbf3ff) (k 9 15 0x5d1dc77e6741bebc2a091d2c930c45175799cc84997fb9de6f0261cefafcd84612e9fdaf778aae25e6fac598dc01d980347ef25ab3a0070af7b3b3440bf26bbeae8de15e67da36609edcceaa08a2067ba4c79d99cca8e2b341f70af67de2b81c19bebfe517c8ef22f7eb2886e14afd63ba75944a30b64193621bd5518f7a35e446bdde47acfb079806071f2075cd90a8364e7efed842eacc10b141a3faa57e61b2999264aff1ad04ae85414626488af044af29929d624cdd84cc619115f5ff8d7bbec8f27e5585df3c11ebd9f30962fe60bf9e567ae8b33fc7e654df215bf9d9e1acbae9cadfe6741fb2d99de6f57a2778949c6f13e781dffb9ad1c9dbd2c726b4149906a22f031546e32a62d673dfcd8424aec10ae38e8dcbc07e6227cce8d62f83fccd271cae35f3349bc8bf47e7d7fc7cd98ae8cef2a3e518ad98f77bc53f30d6745dffd63ddc904949d85dc270d55fa7aceb7d1f558ae3c10bbd63afa799799e8f0bccb1d07cff9d11e06ef20c5e7fef66653f744691f63daa35b29f63f9f491e47f3ff665da09f257ef5d2f4a88fa9d5c013d8bee52bc29f63f9f4f59dedbf5db7c8cef2992b58f9aefb0441ce7d8f73fe4ec2446841cc913e7fc138ae8f987b33ffa42994a65dfff585644167ccbd1ae883cc7581a5e74c7b3e61ea3cca304f1e138b147b3e61ecc91ffee05e8e8c6bfd9798b3ff9e08ff8f1cecc2f77bb95b22bc11ea94a3c9ca7cc3d99fe3df9978ae8f044757e65e8c47822f15f987b33fddcec5))) (br 137 (br 101 (k 10 18 0x37c1dd8f1bee6b4c7dd91f948f0866c0e43e79584ca921f2a59475706d67d52cd10e089d1b9af419068b98fb083e54759d63aac6f5c67ca214db3ce8a871aee39c186cc2eb370abae488e6e921b15cd9bb099527dc68ae026ea9b20d903ab81f9a6488f98f3099cef7199cbee478b717b5e075c49d7ab894abefd7ed1858fb9691af5bccac4ee7e1f1dcbd1db48ef331c07363a71236587fac7133336b49d2e3d649bbdc667dfd84b089db499c898a7eb1a20c4c441bcb0d0ff5845845b87cd95e76c1f9dfefeebad1d8f7b303c9dd8ee8364a2ef162ef516a9eeeb83552d88fdc4c6d20f24117b819ee7e0e6e51418ce79d7a899f8028618836ace7101bcd98b6ac2a6e29b49643c348f88370286f660dde581423ce59baf3fdccf1e52c0fabab5323b37cf6c791559576370fe70e341b931b822b28052ac9966cb69052d51f37a526506114cb086ac291f584474f74d9af03f3fdc59a0de4b3d793b179b994cfb3b4d7045585536226e1125da6d8d7bc8076e3c9644f26a43bd846ade70fec37418030ea79c3d991e47a07f538f7dd164e8dc823e9881c3707c3dde03ce3330d5ef714c43d5be5cc8253710ab1b4a5d981f1be799f0a521e5850a0752ccc41e701c7c466f9e115953ee8795d11adcee95c3ed5074c49929cb8698e5b194c35d6c1c881ec889a3113c81bde5383b60f00a44c4569089b8a71cf30ec4b4111b63c8b24753b387b319623673f088db63de20f08acea7670f27cf6801d154e93089b84a6a974521aa5dbb15702c0294423324149db0d20de657e4c834ba1dc5dd26531805702964a499618691857ec0b1c1eb330f5ba6bc7b322588c89b855462ed0eeccd9c4a64da6b8ba41a391c4c14f38e443b64822211374986a46d2363c23118d0f92899e23ba5a0c4c53934c8360d95241a3e6ed82eddacbca3c832be508c915c89bf30941f329132d99a43aba1ce0cc36bebe70fd4574b4795f99578f40f5e0c0f788fcb4906aeba58b65d5756517badd3299afae1f396c1f98f84b3667b62be70ab4af3d6571766c3bacb70f8f55edf31596f83c5a6ec03a5abc560eba112b5a6b94a8200cdd708ae81d9563fd8b6274b0d458a3d3b6111508a0a30fcc035b9ba3c875a54e3e48b) (br 77 (k 9 15 0x2e8daa5cc38ee113bec45f071bfcd71dc368ed06b4ed9933d9ceb33c44b13245ee09635dfae280e4436c2f7b6110dc762d3324c861dd9cc2236973bda1d72c1b9eab8d898da341a579101c6ae9d49908f56dd79b5d72c12eaf1e6bab498d1d244ead61f622ea883439ec52f6ac1e6497395c7a07b1f69ef148e37d66475371b1ae99579f8e5057bdb7693ad12bf585dc7db32359b7539d6e195b6e1e2fd72b83f31ef5f3c35ab985b4d8c244398f6d283cab7ef33ec11f6c4dee6d3a6bba9b99e24c90ab7060360d5a4c1998d830f9475933b626513085badac99ca73704b17d5e992a756374993b6bccaba415af990fef3a31587e6e0e1b97fac4b038df3faa07e62a72f83bac07ce2fa5faa0df3d5c1f99bf1b48877f6ba57552b92c57225dda44facafcf621743b8929c46e0f25998eadaa41ba4e7f10f4e2f35ed23896fd8a503cf363dfaa2ef3c0c88cbed1485cf1d3ece39f6fde64a8960b52308c2e914eb83ef9bebf94e30b3c52bff2aa1ac1d9f6642b5e0ec21501f6c02bbfb114379f66114517d4c1f6bb9d08bd853b137dcecccf271c33abd88afe7a9b493522914fccc8ba569307e7172d9) (k 10 18 0x188c7a647305c7b5bb1151ed63b26955e08776d799c6647bd79ab88f6bab72edaf3023ef5ee333f3c31e5c480a151f1bb3139886a45247b50a6d3c7e6690d51c75a30bf71e0b05531eaa6af9d843d69d896926786abfe4415017d823ee651849b6fb99292a5a54d322d330cabd4e76a6c8372d3b182a9f13d20a2523b1b5a905358ec462a1547c76186be7b41447c76d64ea701314661bc837e879271db5e19156c472237b48e992f91fda3264a9d26353735e2511312fba4e9923b82837efdfb55f2a1af4d3eea0a653b55f33deed364f49355ed78f654932afb4d97919e5411e66bd8f35e7ba4eb4d91b4d573cf118dabc12c7c157e764145f35118ac1494932fad26a7a3dda420daaa6693ad695f17e0b3b158cb7ccd2993d9eda787c52c2341459863ca98d608c7bc9b8f251986bf7611661afc76267076d4e4b2d25f8ecc1d8d4f23c9aab20d9ebfa9eec9912d59a9cd4ebabe4c879862cc98c79694b4cf1261a649861ef9a3ecd9e99bb2678ab23c6a7cf00c03d4fcdfbf30f3ae2cc3715f3d9ee643fcf0c6a5a75e2fad25a4abc96e2eaf8ba5fe1c762fb863de29d68fd96e2e94753b86bf1e3cadc6e730e6bcbabe56618d50d2646ea66c992f91f69e1f1926d24a41f69197698f679ec1f98be1f07c6fb119e8c29b4badccac96622af69d4898b3cb753d62b1b85565578708a2aff3f93ad1ecf730dbd503f36627132e285f8b9e2dfad48a4cb2c878bcfe6619d28a452f8be76c845f560d1ca874872fe1e8beccb39ad2ead54c835f8f0eac8abde7ea7197692d2aa65595632d1b5ee28781559275f1189ed394e11acb8ab1dc8cff7f666bf3c15abe0d7fe52e760aaca3b7efc2a15596e996109ebe666181ae92ab2296673b276e2267db8a310f491eaebe3b0dfcec99e254dc99047cfa4964cc76fdf8cb6452545953af359d86c8cd8b5a4f1b4932e23543e753b6699ed7068bb1cf24c80c6b4b0e9323fc407ebf126925d5e99683c3a651f12eaf2eaa7567b1961a5d3af6ae4c018d15e59d682ba472c4eb47d1e2995f329d4ee5446831520c3e36cc0d770ab0b3f6823d5b6643896a655e75b6d35f389fbf0f7274b715f06d31b6ec2a4e29b22c5543d702f2c0babca75c68be21e55ae1c6bcb1abc371622bca75f329621ebf3035ac0d2be2623f7eb2ca9407ae8cb24687857bb46aa65230bccb5c8acabdbb19d9265f0bfed18a6bf64578e47cb2bebcae23b623f71b94e2d911c62625b8b5957aa73720abe35932cd3d89e83f56370aa0d7c0d0fab1b9a7735f9d82a6e933d17d445f8f82893c1e5d2af2eea71eb50d66906eabe1af887854d4dcf788d4e1eaa73723da9c7a375f1d4dc7b5796cac019a0f56bfc3991a9cfc0349c78cf6d5d33ccfdabe47ccf0c391e2b6d20cbeaa8e992e7))) (br 97 (k 9 15 0x174992cda49c5d6a166991fe22af832afb306380a93f7df333b56233af7c4704461b553a4f39a8da7779ddd37c1e368b49dc7043a00f3b9dc98d34ab6e8830fb53883c111fa9cf2e416da1d3c8d4f31f66df56277c46de6739db5006358c77eaf26f5c2a3a1d3dfda30746f47183e3c9bf514d843ae906ef2c207cbccce3c9ba9dabb7624d1d9e83e666ec993cb3ec6763dd6399265cc209dabc413a1f93cee3b1099f7af71f9e1ab05dbb8f2ef98eabac3e59ca7352856763fe7862ecddb13633499cc6a6af9db51cf863af620ed9533b0e9ed311f183743ce60dfaa9c1fbba0ee301e3ceaa6c8f27229a60ec35785275e7641a720ea6c22321e6e7a0e9108f293b47186fd577ea191db88e41c0eb4d727338748f9d31aab8d487cc960c236af03aee71335c9956a64c95ebce939d90a6ba66de584b56a63676264cb0db483d7054feae7197679d33dd881c07abeec3707c1e6c446233b76d43d73a61addb888fbb25b8f0c5a6af0cab8175e6676afe430ab2c9399eec524b6703b099d4ecf766e2649ce87a53ce4b5538983e98cb3a3095eda33d8ed92766265ac8a2af3ab81d69533d0385969b732535dd894c8edc7078f7cc1bf53ca94cdd9663705ccabf9ef6b) (br 101 (br 153 (k 8 11 0x2305965662711cce3318ba2eab3a4a23c58e892cfb313e3831c3a094ee786e67d94601f9a3ec8b16eac57b7e6f9bf32e955119b94cacc1ebbabc67d9ae91e64e8e9a51ee3d9e4156ea6ec8e4e3a2239d238dcf735f1c1fda33d525b88794b23f17702add75f48564c37f491a5911a1331daf56dbf119be361238ea4995be1108de81d1e0fc992c6c161149cc8f1e3aaa60a1ba998f2383d1ca1d5cf291f1e51c65a3d5e998f3b64533a92ba0d12c7903cf1f927ac0ceed9c8e8f6fa21f83317738f63cc9bf5) (br 149 (k 10 16 0x13275a657f8c3f16294c9b463b70dc976fda9d2fd98db475db2e8df73b6dcc6da979e1bb6dee532b8f29a3c5bdaa60a0adb37f182af7b6c632fbed7277ab0aa64ef4156defb4dd2c630bb65b0976cef8deab74c60b8f0abd5cfb314931659d265e3173237d06e46525371ed953165cc9ef9e18e3b0dc1eee1a5d277b953b696382c37423d634e8ba5652d3da112cc8c59cc2267bbb75667433eeecc4f8c22c65d31ab14b3c38032982d3db1e08759e57758aebbee8c2c3721665be05c77b8f3bdec777b17747bf93c95f9e6f9ecaf0ef4a1bdd9cc15496e5bc13933eec01d28a43ef8074ceecdfaf186e77b96c42ef36784b72cf876d8c7174ac6e735c74f32ef3c38729611f7e7fb8967912c4bcff70725174ad4c2ef36794878214c1485eb659322c73ec531c1f2395eec4b730af79f4bb6891ea53923c3854878381a960e4a12ca50f07360f84b71b7160b14f30d36e6d9668ed8d6cae479678eed0f2db916f9e1d74ca2136bd051c991c5efc45e51e1d8a59e0cdaf8ed969429365db6267288d26ed976226784aa52e95c84156f447eafcd9e1f69cc5471253897aa5c84a89950a4fc538df7f052951e04b334bc45171528cde48e67a66941fbeec7231c70fa9710a60a0d07eb235c2392cc86b5d1eb7666311dd292ed4b37ea14d747a94514c976a4bb8fc6ac4795fda314b322c418fc7d231c145263a51ac7bdeec3994b7cd22ef1ceeb9b85bfcfb8d6b9761aff9f7b720d74c460529c156e74b3d94bb6b5f98605b719edfb7a5214eab2d7991d26d8c4c4d8dec7239bef9720fabddb2d2a9db69) (k 10 16 0x3d87ed995ec52f51fb27b36fc7cebcbb5c86143c756d1f7207ec8e91f6da608879cae82670f57c65d20bbec8da6cdae44cced6f676ffd9b4e5647c572ed98db6999ca20d7478c36ceab0535f699403ae8c8ecb3379a98e3c6ac6a6bf48c21dece794bbe676e83e37c3edf81d07853ce7d7874e9dbfb4d70374bb4daaa2bedf675362f7da7665c96e7bcd22d27b61f79918db1b30d8e26ddc8d8d84ca03c6a8fb30743eded7e78837bda65173369aeac0661e7af79069a23acd3d6b48cfd435b481fbf987943c07abfbf7c2fe8accce0d67cd3deef83c55e6bee9553b1cba94a113961157eff52130e585d677b7e30823661123ebea068acd51fe3213a28789a453b7a46a3537a76331a9be3d9e8ed35c7b46297bc4769da7787f348ef46d5eb326e6331b541bfa2eb5a5181dd43af78c52cf1dd8f4e6d0e0b8f9a416da6d530eb95a40f356af6e841bc98db75e2cbceeeab06d84226eaf5b2c607d6fc3507b5bcda6794e31b5d56fc56c871bcc6a51e6d8339d99a9f3ed35e08ca8c467905e53691fcd982c996d03293698fa4a689b5ed97be94360684638ccc3c79e9d78cff7084d6f1fbf6b1b099e01ea48f3911e879cb7887866ef0e74792650f23835e41fbcdfa9666c43507b4479d43c598f823d8b79d7231981487db887999e73c83a3506de1cdb4e0aedd8df2bc1e05ab9907cf7476727595325b6d2d23e5b7b9d3d158db06df47674df2e9b4538a8f8bb9466dd26499f70de3c2a8de6707660f0de676fc3b9bb0780f04adba0731a901cec7ae8aa6d8311fa9bcc8ceec371e4e85d3a29c372a1d4623cdaa5743799198b794e2747be65b5304b61ff5373d13279535d14eaf4c8dea60e375d19dd8ea732da9da3e149c5e76e51e4cc45d198b6a5ccf4eb74b48dcbb308581f691f8f7c736ce6c6b6533ced83b7f0536bd853b47cdb945ded07bde536ce88e1e87da068df1c3ee48f4c0f9e87610e41d4cf6dc10c23e7b9d1aff732ac0e560b158d3691ea22e0a2b07f7945eadf511d4a0ed1f1b4daa9dc8a9d5847b111a1e4121ebb7244d8d5b78a5051d9051d31d5bdb439d5d3ac6cebea2a5988eeec73b1daba2906dbfdefbf3d0065b1fb9c7da14c72d9ff59937ce5b0eef99428c172bdcee8e6de7519ec3a9edb1f1b1db95c86d8e39b67b04529d4550f36a94daefb13d003a5ea6c76cc9b874cae46eba23cc82c37c71e392333e5b63ddb0df185d2ab4b25))) (br 105 (k 10 15 0x1cbcb38c74569e235ec2d46f2028596f5f31f1b4ab9d8b2de0dd17ab53d2d208ed35c9cb4a64b4ab1d75e3db55af1d729c91e5da6b90569209c9af371c8379dd1d4769ae0557c6faf6a7a1c8751876d9ed86d20e5e5c6d2acd787b10de5f553a8a86e5546cc4ea72acf65a42faab0a3186c861f63a06b097d5455b24a7273d96d85d47bb4985d541e1d1a9b8f56c8aafebc59a516dc9ee1b8b47692d25a62a8f5cb2d2610df395dc9c369dcd443acb70c61f769463763ded60c81fd7b90d7b11750f6a20ad364725a6c8f96c436138da7286a996f3aac5a57c8221ee6b98cda832c8f8ef51cb0b53d0f23187430ed2de1d78a1e7b71b4f0d5843c4ee4ac231d57d47221ead86bcec5d6d036df669956309746d6f1bceab460d9389967cec5f6f5764d897467cec996f565426697d86dae5d8ec2bae5db31589d4667286175275573dff22ebd8e8de5d46294dca899dae4184a9b974723d7df9c4e465373937ea71c9ec14ce73de01b9ebbf6b9b61bb5ec5a8b4bd9548a7519c81a2d2dfecaa00c35bcea30895611697b2d2751904aed271c59da94465e272d465375321b67763afec47541af861b7ea716911ec57d9c5a57cb4ec5be764c932de2ea8a6739ec9933d7dbc6165174ee74623e7b388f9ede54659973deac943a71da38ed2a711a9d7eba308f5dca659ed1eba1bd3287b5f8dc8cb2edb2a6d630a95af9b58f886e7a07ae5e4c6651529dbc60a1c76b1a6623da9dcaeb52515ccf6f71b637b8ed1c76e51bcdbc46fae8e0c70e46ae2ae12cc8b119c8d1f3c5cc34ddb1c7295ca8cb6dc9c4cb4573ae1d6b666bc8292cc9b8b31b91fbee48f18d7a0b5c10f0c928dc1436540130aa9829a92b9e3b7a81e76b98295dd48e3c8298daf118db788e671c47da47c732de2391f9b7d73a9c437ef68755d68ce71b5d4e0ba8ce86f57463aa8ecafaf738c8e42f10d919cfbdbc3a2094bb4a6da22bd29d744375bea36fd9e479957a51d74a4752eda3edc8f66323bdf6b7d1036d95f2faa333c4145bcc3395fdba50dccfdbd4af7c9) (k 10 15 0x73986790be0f042f8ec7da75394c0f073808edf8d1bd33af6175059a9d32d536fd33af0038fd4e5b99cbb4cec82308471dda7078b3042a4769271d6029eaa675e1ddd58437b9b675b304292ae2750b50788c575e119b905c4a6de5883e6cf1b69d89e8614611413a28b971ea23186940ec5296f71eb83c3bba8c846c21bf5198c207e1ebd06ece27214b0bab87af57f2678b28c583da3eb119537149173ecd29ec54717b3a15cf77195310afe60703ccb9fb3af3d180fccf71b1147f6393a457a31b6d8433ccfd8861ea70cc74fb06147b13a373db481be5ce5be2b20df3b2dc4af164af2b0af2bf92d3b180a185942bdd66fcc375de7a3196df33a33733b8b082bd966e5fb34459d89f2ac19b399f6259f9bb3bd7bcf6e21b73dc8b6e9f656028c6e22aa59f1c1ebbd48065b0de796e67bd968c5d266ec47de1dcaf416282d4916d82ff5910e49d9bc5a982ed2a44cdab66d8c9931ed1c87729b53c4221ab63a3923c71fd4990dc330ddb7bdd2019b58fbe6401ed4e066d63efcf0d6ef99cb460ded630dbd4d9be738d4f10466e2dd42916378dcb32f695c9181e38fa217a1b8e3cc68fecda5dca2eaedecdab65d6f288a3a9d7cb71def3c63e1c7a333c6f22374f68e46d8531cdb0611f53b7e7ae95822930761bdbff61471f48f2639d9bc78473d16ea75990366e2c4148edf62762c4ecdfac7e52288565dac732779d58cf5481d6eec2efb29323d53c4cf0ed982c23b72fb0586fd474a8c2806e1bc94e38f725d8665f531131d5cbb43a6edef600d445b199788ebbb1df73220ed1b80337ef3c39c57b0de9176de5dcecde3d19be4144eea889cc2c3519767333281cc94c3aa8eef3c6c75e6fa2796a768dd0af2268eec44dd215fbe2d49b95b4c9)))))))))))) (br 125 (br 129 (br 90 (k 9 16 0x389b176826d0801db839bf6218d95041b7360f061b07f7ee3099b3586f7c33dbb89bfe2110f10a7f90c53dd1d300501fe4b0dc8241ffcecb0e4dd9664206c9d329ac7094d6a904ee12d12a7c4d9eec8b3b274b229b0bff08ffc3141bc9d85ff8fb8997138aab9b54f783026cbdfd9dee23e56d9640737ec541a37eecd8586b147ca3764ea288eb315009546afb09d0b0d9b77a7b16e1cb0dbe3c6b717b0da8c7b90a5443e5367a83b14e45575307f9145aa9bde17ea7248733647f7bf4c8745b9b1dbb030579b1d827b1b2cdbef3f968f2b0cb7131e1261397ffb8a4986d362936df8fb94404550f8b45a8f0fbdafedcd8131e15e09b0cd6e4e8b5ec6f7b52021c499bd4d49f2bd53e22181b6c25cb22cbdff0e3910bba94fc71ca06b8a662ee4e21714bbadf8ae04d9a143b93589a0f76ef3b196c3179364e843645c593f270b893948e2ea6c9dbd169aed80fff026ed1786d7cec42de215b8247c3a1f720fd9ce3389a7e0fe7e63878249c6753bba2b409393aa20483f0ff9260e3796dbebce6b7cfec3bcfd998439e4c773fa0ddec22d136fc4ded083178f20fddd965c27aae38a123b88aa8ee32654932683a924f8f0db2b80c12ef9a49f18a779c45bb2e1ce84ef38a1927e512cd4a82d52dc180ee2aed52bc1aa82544d79368861775984e826c4e94e57104d891967f6670263d14f61eecf73d87156db7f84bdbe3) (br 99 (k 9 16 0x10f2a94a775d13b6743c02aa37876b161a27ee88f1d3bd16df0c148b2bd4a1d0f23ce76ce2daeeab2402716f05bdd4a30db932703a8789e68f2133b18e0ade094de25309ce8614aaac21de4c1dc3f1a49dd099dfc9fb2c83e4a1573ff30f3b61dfeff87e41506efe2262804b6aa5d4116e4c21f6e4a09acbc7b0f92ac83fbe5d41122ca87e2a14b8ba5dc778a07ca9fe3c43ce3083e542f478f1640e7e620a92bf8547ec2efcc15661b8ff184fc4370f387e7ff70f95f76c21ffcc25c2ea08490409ee91494ba82a0fe19ee8b0cdd7c93892d8116d61fba413bc9c4a83e4c2e3589edaa944e224133561824b6073a18b3af10f116684c7ef8716090dfed9c6f9077c3161adfbb2604b9d0f3396cfdbd5492f61f6e51c454d9fec827772c3921bf0744d643a92ee5860f67be075d1601d7e7432e76019a741e39618263ce7ef1471df38bdafd4cb32fc4d438f9c59702c6ff863ffb719333bfaa9fc9affec3edbb134ba1cce0b0bdbef027bd740b9b07861ee938b3ddb6379743924ba0b822945ad93cd3dd6cb64e4d17aef7c98932f2df78e96f202996af9a1c2dc983f6f0e5e05f6e4fbfdd55e1) (br 117 (k 8 13 0x5f260e117d5511330c2ebd7f9d827f91fb791409df171e5b0b7136fd9ee848645e70934c5b681949f77bc2a97339bc58aa19daa4436de9b23bd04e86c773a15f29b5d0a677e7de14f9a8d9a9b22ccd88f93cf7c5829b36f148a6bfce8f0d36354cb67b32fc778907f61d308d2f4578d7671f9970131e6c7f773da3cb9d1ef9857e65e3fde2b901ffbdcc21b7bc52294d379886c21a772248f9a74b89b1e65ce096747bdff19e9882b3bbdc8911e3e69711f344ed4bbc49269d9160e61e8a9d904825343fbdb76043e6a6d88a253453bb05565723766a6c99c1b725e9a498900cc0fe653274cb82f53536c58245bd70d37e284a671903bc3cb70d8286c922e8925f244f7c9f6ad) (br 96 (k 9 13 0xdd70df5d360caed391d6f9e70e6e4e800f9c73a5c1873b7c079db1656c5ce91cac5013be294ae138322906f7e61e82aa72e09672099df7ee564e8cc42aff060bd53e75516ccc1d0b4702f7f2c481d8f9e98184df354e0b0e79c19cc742f3b78de0b3624bc021d12a62dc182f7c5386f8116473a8af7e5b1d619bc3116398c9d868b04a0a499acc53123a28c25c3af7b60bdc96ff8b06474a1dcdbb39c7060cdd22179414790c3c224f4228a7009c532c77bf16c6619bbe1c184773afc3b1cfeb22a3fa622b7a2f14df671477c59439d7e04e74185225dffb0a42af0b314c41bc3e0ca28e2ecba481ef87085312390ef9eac1c5c66331c571318d94b8e711e6b9efdb0bd15c417e51d0bdfc5d98a62455b471363c901cbc27293b3bbe04fbce412140c4144f1385c5fc5e2c18bb7167dce60e59158aee2fc6137bf8e8a309adc1d170f03f3f717e8ec25c617145238e9c7df28a5c568adb0de03c43cff0e0f7f36399e8d33fb3a69fc9c3a4dcbbe2458c20904c50b187b7d05a23fbdfcd0f76047df0f44bb909d2413eece343) (br 84 (k 9 15 0x2b905e241cd26856b8cc2f05ee59884d1656cc0b2b06f247319f98d6d1da707cfc5e72d98f4e24e33f0dfc435453d31f8b066a61689539b140be20bce0ec7730d512a2a62c3c952d8b35a0f43318332cbbb7cb3945877b21eb845a2ed00be1512f7202f26310b665d0bf8458179decec85fec3f268be105e7da32a53693628416cc4a88f7e5354e5c5ad0bd9c2ef617c47b4317909ee94432e7129a186586c8552e2aff2383fcc1ff6c2da177f17c229970490543b447a6c2b4128b0bd660b9a30f0e31ee94f6c364adb930b4669d996f20333bb26d721c8b5baf38416b4f20cc8449e8de3df984537bf1fe59bec86aed0b5b3404ed20da9c27db91af379fe1da620c54dafb30bd8f7ec82c598b2bc17456d70e039d470b85c1fd96115e659171d15f76c17b2f60bec958a32daa5707855b16cefff81cb50ab7af67f61af67b274e1b6185cbfb5e1e393b0f396f6e4b22fc211d31c3c4eb62ed1b60a6d38c14db06aa146cb85ddb40e072422dbe12e179b566b95e286fb237f0db18432bb28d97087f78cc67b2a03adfb3847ff825c6083ee2ae5cd7acd1cbf01fd9df1d103a0284f5799cc63c87e134e2768545f89f84e1495a332c81f84b68965ecb79978bb7) (k 10 17 0x3a1d2e47da13bcfccdbf24fbbc42a06d8f76de21e9bf3bb2261c90fa0cac50e88e74b91ce159e7b4ceb22b6c7bf12cdbf645628df72b2735b2e676fad8f9c232fbdc8df43c77d39583166fc23b93a15e43c5817b93b8789b6454ba35b9174e40f2da6fbbde3583e55c204e11999eef0f78bc2a5b3628b4e12d77808e103a7b616ef83f9cfc302c77b944bfef32b8408b1dc1bff6ce661e5947e61f4c6ccb22a5bbe152d838b20ec2dda2d0f9f8547e0f8aacf78540db16ec8db04358def7274331772d93b0abda63cecc5a2bbe2d15838a6ff866d3dcf78c5a67f7b4d91c57f68fb4e9241fe10a83fc387854e1a604df2fdefbce13facd07ef8db0642753b6a1320bdcb35a13dbe2418e53bae177fb7de2c771086ffdb39b31062152fe142e1f477b83e8e98f3b32b827e36cdab77cf543e3a2a15160b176a8b65574f62b8e0e2db859da742a742c18b07e8b8c36473a23fb8bb436e5831b6cf98baee2c641fe30ef0a3f8b81e83cc17c26ff062d17dc00fe7b4da30f13ed37145d1dc85376617f06393e4e40fe65c5ad17e0b5a2a7b653d952f168a9051615f63e398d9150579bd8ff794c084a1fc90d913e10d9510986c938fdf82cdade20bbeec7c217b2276e24a54b62db931bfb58cdaf716c13731dd6dbeb385b236e1e5fad369959883e18997fd98760fdc52c87edf5a308c6a9cc366387fb1c1fbe9384e139f66d0b5a16f0b6482fb1b70f2fd6c503f4269a7b82ddc98700b8854b4045a30d92dfd86f1b639165c6396c1fdb0994e2e7dcb9ec3f07bb1c7dd939c61adcb285c2f76832665022d9396c7c5b369bbfc4584e418834faa199ec729d953d5e3052145b0663270625b850bb1c1faa2d1986c1f9db854b7c4b66c543)))))) (br 117 (br 132 (k 9 16 0x536e0e14ab075891efae62498887ea777433cddb99e1e777a708ad683ff7446c85eae214d9f83f310fc369bc25b884ff3de818c3d1e2ad9199488fe6652a0f02d37be395582965ee2150c1c8af86d0adf81c0ebd2ac14f714d95f219d8f9367c9183e617aa64411f6a7efc2fa3a1afdb2968e624455f7e13f0539ee7f4094ab05213f0ff3cdfe6b4ded06eec2d8565227b7d0dadda39884feec591fa18d674ca6c5972030e473ddc6777e03f096c281fd8e10fd6c281fda3c0c2a876d0eb87387e0f247843fbef1a264662a638686ac7679b444f23554fb7d09479cf0d1e447db93a418277d4335e786818de9cfb0e3397fec1d6aa6906e1878e7799cbf539f6e2d33c8ea7e9f438709c7f02e1e33f0968a7e8a73e410d7c67760cfa4a63c6aa68388607198bf79cfb2676132fcf9222fc5ffbbc86a8c41f5fa9f7ccb85fbd8aa27ef0da9748f757a4e532f61407febdf6aa478455218acd7de2a857a19ac21fbaad4d9149ee8ab879643e5eb69fa933f7e79fc5c6ad90b8d5ef11f72f59cfe1ca0d36e3e593dd227fec7baa4552211e98f941be6f67b29f308783cf77e54f0f29c9911279cb27b731ff924c1fe74c111be67ea421911ecfc97a56db) (br 134 (k 9 16 0x1ac52cf82528d7c93b66517b8fd143f7f0eee157f8aad63bae8556f9f8e7062e6cb32f7621bf900f1acf554df7301e77253b043a0e8c42ee9157a640f37ce085f07e7be530777bbfa5d9ac367573ca50321daecc6b0c86d75dc6b01c3377277ec80ecf4c8744fba33cd8c994e0bcb3e5bd75fc13b63145d0be08b06504e934ab84e05f26b792775ff241418938b32504ede8a2310311ec2adcc9f89daf82e079dc384fff619faf03ff03c3cabfb678c41faf83bb9befe29273fc13dfa0bc2ff764c0eadfa0e087e935b93b78ba41c15f26ab9065e3209432ba779389cf940d5120fee704fcca7f99524325b93ef9f5c30cfcaaa2a93ff2c8bef865f37baad30e08e50881e3af32923ef8b064ca4f7a01e196bfeeee4767e5553f16eaa2ac618558c3ce1144ef47ba451308a2611caabfc3ec4d569db0123fcad53fa9c181c3508074d9309ffec52170bdf1943ff53cb8bc232bb870a4aca9b335e11ce578505f9c7ea728b299a711f38cf58a39fe52238407c4c930fedc8a90d89f92f4db17641908c96e99e71484a121579c61db653990bb9f8557db74c4993806523273bbdf365b85f0a4dcb2d26bcbd5c1bb7121b0d899a3e53f0677c0ef0f1afb716e7f343f2fd8837947ef924f7c9e2ad) (br 128 (k 9 15 0x37c222c21917704459dff96607f994912081d4c72994caf3e79700d2bdeeac8996a4cb197cc6c1b63ea1505dc778a112191ea137d19e462d98dd147079baf282effc0bf7ecc0bb32259be4fa2f06d779775615f3ecdbe5b8bc11abf39ceb96e2f5767e67f27d178f6cf5bf4186e739b383167666b7af047de67d67df3db3e7bc8f6ce67a133dc6939bdfd67d996973df525dc8a2328f0ac0cc4dca9b333d1e14ab149efa4cf22867c9488b9b32e13b49cf22125d519e9773dd0dd6f2ac93d99d4f9ab057959564f78d60f5bdf50c6f92a6dd93380ea7d9bff43bfb47c5041e6cff4bd8f160dd7972effc07724791d0aee3eb9b31764523903c99613458f3d9499f3cea924931867563e08f25a6af1f50d69415f3d9ed1ebf7f990a59fec82731f26cc1387057d5ec1ee5dcce09c6626afc100d4c791feef97bb0d845589246c85f8f7788ff7548fbbe3f0973c11b7e19f6445e8ffd933f59fa40fe655e14038f238aecd4d9163b8a43126489ddd24d226efffd8313bc7c52f4e9772f5f4239f3d149215489692293fbd0690fedd89ac9ee9548bf7feede5) (br 122 (k 10 15 0x2c3c910e52b7c0ce7109f9b09c7f14139bf19d08cdef08d3b3c4be8fa4190a489b76e82e24b7439c3cb33294f36e575c1f385f25cb3925ee417938550af2ac619f85d1f17bd1582fcb55a7c20e6993f5f1ae98abc3042e171be16553f6d85fe61268f3df33f29449967df13b92b3e64ed273ce1264264db2482c6b0fbe358264db1545cdf93cf98f78e492aa2e97ae42f93260678416bd7270c9b729abab033414e1cf262ea482786dc92bd4328a654d5d5fba390fd54726bf997a7e8621974e63f721799885eab264c5ebeb2b9218cc4ab26df98a905fbbc4ef9f29942c7899534d43154a3c2729326a4177292493649172aa1f310c77bab9e1d5435eef9f994123cf3df37c372473df47b99306b13bee7de1eec172f6177c2eb71fa902bc26be2fbe2ad9f32364792ca18ce9a5d645965be7e0fcb10b8505c19459ca53f315e0dcc17ab799a48809816a9cac7ebf0b94459446cff981706048b8529a8f322419363ca7ccdf3fbb93064f2cf14ca3679d99dc83429e4a6865157be2b15f38bca062dc7e060924c095fdbdb32ab2e5b0be505f9cb74cd96c5fb335ecf96c8b16cbb7c6fafa48bd916cfc434cdf35205f0a6d94435b90a5e6f82786abf98c050a4f40fede4c19d39a1dfb4ecb6e246fbc85d4b997e1e049793c55a3badac99cdfb2499ccdf31404d4c79260329fa5c65f099e11679052fa9b3b229678bf6617f86dfd17aa452e12f1eaa1c26c07a919cd967673c2bed8f82447cd33a3eb88faf6ead6ccb024ae6c7c53e9764d8b1e1f2ff) (k 10 19 0x6f96607819cc5d8506f9db22057d38f086a4776ffde91cd7c5535e73a7d88e5e3ffdd88fdf1679c42e736296cc9b9c8ffbbeba0ee7ff4a39fa4270c47e0f4ffe8af3dbca04ab95ecaf6fa2cd163cd8255f2c8f3ba94fa4795e6e9bfe47a94af941265ae09115dfd78f7d033b110fce73604d71b07c879efae9be772d23568e503203d48136951cbec3bb2d110aee6f39be28c18bbb96951cbf7a5c853fd4a33aee505ee404dbb92fc04f3ae9a9cb3e626aab741f23fcd97a27269370f2fdf6d2048f95884525c9ffef8ac7dca44d41e7e29294091f899108955bbfed9ec7384cce07cdc289d8728b57d87bb75fa281ea4855e88ef8ce5384ccf1d14df03b923942172ee2265079fbfdbe9e10339c525fb3966e57429c965b33bab1f215e37cccea6a6cca645790aff97715dc8451f3e52e097d53169c1ef933d33ea699eb95d9e9e1e7d39b3d393220fd9eb8bc924310e26219ba6a6d8f221a9149c39c5717da545ce5299879172de50acaee113a68660f37496df4ad133be6515e6d98a767f26fcc95e163cdf59f315e145537dcf3329277c56936fddef2af354bf0ff0a396ad99f270aa945ca83f7749b1305fc324ca36936c21a4c99c21cca92ba32c921ad19566de6f9eecf99956745cf311af6136a97e0f56ec3c03cb7b1ce136a9949955852ff7741ce136a9323f5bc29c2c1e3d11f4dab1e26385d53877c8f9648e1ca43328af936fdd5215c4c8ebd15e867b6728cec64678e4cc2e50370a32efd26f8e699858d2490df9bb83c47b7c41db5409c70e43ba00523d95ab84c856526541e7f2d39e62307ad288cceeceeec9661760f28cebafe4901d98f04d03b31e32975d31f16f4b3650ff9fee2910e48bc214f2d9f8566cf98ce061a20826c26f61ad52fce614e6818b8e04906bb93fa9f085703027ff2c58f2c9f53403779bb711e6c87cc39bb219edf7f9fc0c387f0e136e01f2fff7173cb88f2fd66329777e781e3982196fae473c22fa412464e6ec580f779f65dc07222a80efaaa12557988bb1e30cfc4184978bf9e988656822f847e9df3267a6aa17265549fff089078ba0fd87e3ba4e3b3c7f7bff644ce075a49282bf9260e4f41a4977499c3c9bfdeffdf784cab26438f55efc4fb8b947095649ec2bf9ab0af2a48d67393cc4925647becdbf7))))) (br 132 (br 87 (k 10 16 0x2ed0ffe6b2ec54942ecdc996454395e7c9c3627cb9d564d939ad9885ad885f261d70f5ace7e3ad90f59ccff7b6dcd96454e95b6c67ca33ed7274b22a6b3bcaf426650f8ee0f1ad0b90e31fb2f729ed6dd6c9be567c645a0ff28aff2db098cfb6c27ecb60f96c9c93e423bbe4787b87f3f527d1ee39e19c9dff699c43c4ffedfbca389ab9e1f16edc1d3effeec9b4da8475c9b16e4e138af6ee4d8e84e57721cbb5a42fe70ad7279f2ff221386023a42330d908ec29c5e4e2343f5ea39327bbc301e638fb8e3fd9cdfb046f41f3bc719f287f99f26bc1ef7dd92c95037cc7883fd239bde1e520cc9915b6c2a7aa02392523dc5aa4ccd078e4f9bd1e4d26dbf11ef945f011980566de7cf05788d27c743a9f731c8782842d507b70d86e7f65c11eb76e0f649fbbf63ddde131c97c61dcfcb3cc7732f32263064d80f329193195ba1eab1b7b749c333e6353d50c119a4d2e1a679ec5f1ba817a6e521ea012fccd8e202ccc2ffbdc407860143339de02cccef0673f0c01ce87cc630f97d350c27fe17f18bf37385fcc97c9802866050dad0dd43f74a6c6323fb542f347bb84c5f193dbdb1629a2f1c3f76e0a830c5fec0afb061db8bc8c996e63c3fa48e418079ab6fed482735adfd9fc6f78739b68db878a8eab1733df6e132399f9b6e55f2d8d51bea3e1be698f3a13fe111cea64319b193ca3fb05fb3a64b9d8f3dc7e6791f3970cf499bcee3b43dcde7eb942f4b84dc3f3a14b7f646d97647866f4df083e0ca133cb832ae43e60f909f86bda6719573ae4128898c4a5ed85e8b93e30d9f31b296d7cfcac1) (br 99 (k 9 16 0x13e38be4f8d2363b26134a51d3e7c774e3f8abc8560f308789dfdbe9e1c3a0a9ea79f9ee65153f328aacbb81fe517ecbbc701f7b8446d9886c450f286c13f787e1fe071485f2764a858951dec91cb1e66354b31d313ff606d1e00a1e77dfe1b3fca533bcdd3d911bffc21fa9d915e76c2fafd1c59433eff38c14e12ff60db7d04824119934f9f09eee8e6fba5fc56543bf2fbabc20610fa44309c87fcaca9fc52ac8764ef3bd49e787d871640705165dd7c5885564ea819648255dd3c01ea537e5b5883177f67f8c1f04f939f078e01f8382573e0eb6b13fb840ccfd9151e53e0fcc40c8e36b6117b803ca6f4e150e2083387a789e54fddc279ba1dd3d57dc07753fd51fd3d54d841294fc3d9489050a4da79fd1c43d7afb2d9e7d40e4fafc1f1784f636acf96c6b1ad3d7e745bf354026d5b62193dc38c3fb32ac84dcea7a7b627934829fa713cbbdf636acf8b3431ab7670c49c7afd9d4d3ce83c713c4fefb5453b72601b7cbfd3813a7a3f7c3e789e6eea3b2ade7239c36e991e792ec8f3a61343078fbe0720ddf6caf32e1e51ce91cfc3bc43a5d9f829c38a4abfc498a43fb274f2d8418f7677e99cfae22d9b2738844e8dc13f38b386df49f265f3d87ff94223faa87299aca646df0ed) (br 96 (k 9 16 0xad3e01a7c03d38a7fc565f6fbba33c07a70376c080d3fcc522f2171b79862113c6613e3833cf2eea4fe30958cf66edc98b7c43b763fe35b2d95e05e4599f0d09f3f8dd44fd9152db6216527c660bf98d15a7f1ba98c34f7632fa9cd32969bb79c1dbb749340bc8c98c31af8700fd17cdf3469e7c756fc421b22e41e3a66fc9a5a78a98c7d2529f010f30c0e639a63a6322cbdc666c41dbe2ffdcb80f1d44e3f24d199f54dc61419806f7440f1d4e327fa9651d8cfb3e0247e36e4cb21a7b977563108864c17a64233f933deeeb94ea69d6f8d48be019862cd321190333e02e3276f39d40f8c0bb55ef3473f6ec2e0a87c7d2152116e3fd021be5ce80158e7a386dbe2f2861b7b8e26da719e39068e439fcc6856d85bbde669cbde637a96c0310de9ddecad6edc1b6f8653c567f189f3d27c6c03b30293e715fe44ecacc45b1a0f60c5f1ee78e0ec197672356f3caf0cf36b76e4196f390d9fcfdc5fb3c8e4186ad39e74613cf47e65ecfef9782297b965ee1aacbd1315e97bec832785fecddb86dbe1aa06f6a46134310ef7a43e32885ebf7b37f3ccf21f3086331781e958ea43971c6f54ce6f7ee087ff37b3614fbc67480b88d09d7a138af5269d6fc4bdbe1) (k 10 18 0x2b17c9ca602e2d797f8029c4e195a7f9884fc27d31fd63c6df7745b01b8e9c569f15a7ed8ad3e33e6b79863fdb874029f4dc4fe5a864c01fe5a0b9b2b9d2dc3b93ddd42b8cceae5c67fa055bc8b4f15313d7c53198050b78b7b65927cf82e9e07aee8d3adcb4a1a4ff8be9645483215b4d34725ba796be87ddd1cd6f3421f5534d39076f69e273a627987ad0335203f43cc3017269b6dfc45b4cf46be984fd7bf87b735e0fc66dee227838b41d6f5eff6ff42e4edf4662d2cba9de9548ff94223f63b22a5b6e6c993e024ec3615944238ac47b58a8ff13df53466d7db80284fc4f7d4d00a1e7bba26b8db821024e36a3a735e4201a6955e5f3dc08cf9cc335e422cd2bdcb443f23318c9d44e243f30a7b8be518e943f755aa410fba560394d790d92db7279c6f2c954b57cb6f76fda45aac1bb24f0e3d9693e696c7f9d081d76392b930d5b747525b23adcb81fa1ffefaa9a109b7804df69e2f2861b0d825771a75ec3e570afd89ac5e95f6cb8b4d5e17022ff11e5efeeec7bcd573fa0d69fa7bf109c3bb4daa0fcf943dedf88fe0d6b3d2dde7e8a2da36b7e731b9ce67b673b5dc8ae5caeee1dc6f89ef355d41e27ddcf7572f060e8a7138d4f035c55c9dcd692b04c62fbea98439f8855fe1e8097f3cd0ce5f88c65db66879e2ef01428dd3db3e9f5bd695331ab0db1805e42ede59171b63e23747a7b170334c74eddb91c2d3cc980db96cacdfb4808f256b6bf345f1b17c693e98f2374d806da1e6269e22acd2f5b45bbdcf699ee799abe09f09af4bdc6da9e2df11f1e437bccd17ce4073a13f0a669fedc29fa5f4d00cc6a406dc667d16ffcd1b56ffdbc98864f13c9aa6427b7e2901319ce9cc319837e935f4d427a7d0e48e316e067f392203c31fbc87e101b9f9adc5a2b063a0e8de770a787a7b0ea7f78030ff307c6ce8046be626d5bf1aed9fe7423c8335938406193826794f3d2c9c3ec3bd91af43df70a7db870527a794317c84b410d5e33b8876ca8cc70de9c38edc20cf8ff186dfcf8a50cf5dc37b53c652c9672a08ccf7792dc7ea5dc524c452878c37b41ed938719ecadbcf344fb5ea60e7a632df5e2af26d018bfcf3d719)))) (br 99 (br 141 (k 9 16 0x1e45f1d10e758a5a4178eea0c89c492603693aad334a196915432ccc121dac828e0cf54f10d044e01dad2a6abfcf4150e0703b74279d8b0beb4aa94aac1cb48a5443ddcd20a876b0c6b7ec3e2de5f9560718f29d593817f3dcfdd1e28db20f14e9ed855445b5f6df61d57ff78e19b05787b129aa8fc121c832903ef8fc52bf16470c0b017a9d43227120b2d9e62da50c8217ef20854831ebe57d42bd88af0afc6df2285ddda669226bb1edba3a81dec5584577040af5794e4e6791ebe1720ddf6ca9c51fd4a66587daabfc8e53ea1b21f3154a7d4fd3e69cd6cc62cb62a15193bed2aa5b2af3f055545b331ffa819da367e3193a098fdd11e4e2463a25fda45519160de4fec25dd27f78c37c053f04ff1bddea1305f187d96092aefda75fdb930dbdd1c7bf7b60efcaabfdbfb42e9ed6c9e84c7b03d6ddfb6e32af318a8bf85ef23b7852179a5554abc6463f68e6fb1f795798e4e685fc98927161c0e7326afed98dd477f14d1606668efde5076efc2a3ff3ea14956f8fc5e503fd4ef5b17eccc82988bd3ab2f02f6fcea15afda40ada45ddcd2535a5ac00ed56d89b6d0698ca36ab690f7ef6c3fc6afffd0f707e14bfea17756d8f6cea75432cab03ef7045ccb4dfe7f3bcb9520bfed23bbfadbe67b808645f0caa85f9a45f9aef0bf9a278609666430bc2f41f71df061f2ff1562ca53a455da29c607e3db823ddb63fe2b0f93fa9fe7) (k 10 17 0x1f2431b58e3c1299073874e74e0cb904d7690b91e29773a35eda6c03d1fefec2f9e111576f3fe0de1310c6d5473fece5fa8923749fa8446e93ff1263c272abb978ba562e95929fc9cdf90503d704fecbcae492f9d84b9c64fe333ae0f51e0b17e734819164b9c49fb38b38b2f8212864354dbdd8ca52eaa4523490f374a537ec89ec41e38bc4434a945fd9045f98f82be481f43251961fce097388705123d9b2f8202f5512e13365c3607d7ee657f5171867314a2c7537cf0981397887d459d5079aa8b159a950648072720c098c46ccbd4a24cbe08d603b2afff6478524eb1009ac7a82181c2677808705e4f27ec92714335c513b7d679a4ecde1c0183cbe65c538efea491224f58283b861f785fea0bfcd8813048232ccca53bddc3d70bba8ee922714c1160c90598996efd4e13a0fcfb2f07c7e0f68781ea5822c0b1783cf3e53951ac7b733a8607e0447d84e93cc43f2778e39ec2dceccbc33f1161ecf4eff219ef05bd97d289db8a1da49223d055510d7c5d29922c41554be151b93cfa9d4d6f909c5e6b08789432a269bdf50e99a71ac862c9f77f3ce5ec8ee162194b5c3a5fedf4e23ec7253e9c5f562717d8f691693da53f052edd387a127f1c3a10fe45f66250097e60868e4a2f1860492812865f0785f0f95efa5281f9160bc71590c5b9f5ce38a391f14b82a81cfcc6b2180788625efc09588ba0cd9163fd9ee65be487131fbf7d6722747358a0d4a21eefb43d07a5ceff211e294b8978f3dd1fe9cf3f5fe1fa299e1fc57704966a52f0d88f58a0fdc3d3f0ffff65986c7e1ffe1bebcc21852e287662458a0c521366a52f23dcca7a8b148580e0987fd8a798ef14b95ca36af9b7098f9218b2e1addc4467970b433a0d58e5dd48e5d4f8b09b1cb91d176ba8cf1c9f8f17c427e0c8f2e2c8f359dfb765b0f4249f73cefbb4a51de7a2189b616fc885e35898514a15ced9878d6763e71ced21eb9c7fa22a3cf85d7489db8f162d9e96c4847fe29b65e3cb65b17f4e6179fae5184d7c8e4edab948a52bb92338774640c21db10d1e1cb924078c1bf273dd1909d94932ec321e487cd8333fb4ef650538c9c290c34307550f4323c9f2833038660a07af27a8730e6b8280576e324bc10d6e4fba4920a5fbea1a1e5b0bf52cb478726a193971764309e5970bd9298f9642f6c592fb5407cc22b21fa9cc0ff3b79e01b2c77b21b5b268278a1978a3590c175bf43b214bf731fb632e0c4692544e4844bf1f14b9a2e5e92942306ca091f094ce87be40f765d7414f5923e6490c2f272f645951186efc8373cb1de3c4791f1cbe7819b20c9f819e6867f0fd40bc1e185e178f261dc667caeb23bc73f086451c277709cb87c607a65edf87270e80784a2fc1e1b27358728cf8ced4fdf)) (br 141 (k 10 17 0x361aee356d85a50f985ffb1cd4c70e0bfd809c723a9b62de391e984ee9b072edb8937d7b3629719e43e61cc0f0337fb703cf0e1e936d24d8e074d19ff36e2628cf4d17f319e5c3bb96e2f026dce25ebf1cd6f0739048a5ca8e639c1a3bbc15a42a9b20bb96f24bd31542c45f09b789fb10c4e5c452e01f601e797fdbf7106bd175f883175eafddf85e17c129f6511de0c1b0d6797388ac1dbd380954e5c9e0bd45aa4f26c18185d064fcf1dfb3d345efbecb36f9694313d0698af42fa4c1771e5f45fed591c837f7704953b3d1cb8b4cd179693789f76edccf108bfd87d367717c1a42e772723ef8123cfb36dfc3eec36df1ffdc09dd85e420781809f76617ef66c5fa3ef971bbfd49be09b37f0f50f4871fc37e3a0ad233a6e261e2704e5fe44db9c51cb7120982fe279fc9f260cc9e1d09e9be82fe053971237cbbdda66c5c62cc9948cf0f5eee73395826752196eecf2bd9788578d268b77fa69b045f0bdbf1f729b39f3c6cdb05f775ee34117b65482fe3b73cb3f15604a98a7fc9fc4f45f0c64fe622bc671c098098f4f3c4176a8d3975d63136e2cb54b2be6f8f7436797bbef7e6790c539717c0cdfd332caac98f53e6c5ea4722809ac02330bff125a42faa95797ffc40332a5e398e88275f3cff3d9bc1be5daba737bda920289c2ffe2893297c5f3d1692b28aff0de42e51635f13c6dc269a32605638cdbc3d49db806025bc179fa5b8866fdb89002187fcfb6ef23c8497c6610d7ceafe7a2a96bc85d2e7aabe83122dcab1bf8550cc706632297dfa83b14e093525c036ca9d44989da50718f74bfd4798e1397448b79369df2886b9927ec3d0be87691ee9e93971e47a6eaaff7bf106be633748a862fff2496866de4c70c66fe49b77957342af536e6f106df2ef21eedd4b8890e6f7e5c58a8aaf31b7b548e1306634d0937fb932f0a9cae080c09b604d3aafe24105395cd71095f0ae09fd066957bdc325e0113ef38b) (k 9 17 0x2da70049c0bdf596b2eb3319e334159e7c1533ad2537d9c1654a9c2f852703337a6c145f264cca7249ae618524f3b19e335a1c1783b989f4fa5f26653be96efa90b6bc516e930bd5faa6f2ded3c4049f38ff124f24fcec8a9f5a497fe3ea82e364f6913f9edf6e319bedd3f5ce202492ec9978916eba9f239bdc45606cccf472c42ff62fd9fa70bc67f14ffaa4fb7db93854179564d85e217f023fd79fe79fe4b490b28a8a7d4840ec0bdf2d24364567653575a05ef88297f94e218a0364292f2a4d17ad792f44f808bdf37d142f029fb24d2ccb36ec155c36925d2f2a3a6dcdf2be7cf86edbc9ad12533a44a24739f29ea41927ecbc368738c93e0201c5a3f3374128536714f9acffee363551d3e8a4745e25c539514dbdf4439c275a53b31a9b79d7eb3f31276399eb7b38dfba074d268b9f2698c48f4133b8a095a4878d90bbd9f4582e18fbde91317291d276fa00ac788bdf13b0171f7fe23b793b378705a3fd23f10b984c5892a017b9c53e0229ce203f22f80abcf945a4e913ec34b4848278824a769522c2502c94495057b28b0d29b3c4c5316a517aad43068776795e5c15e5ce86f18f65c835ba391dee29f998c553589425ca71605395edf2f661284bee12b29c585657b7c6136abdd23e314e5c9c53830bbd8905c2e0c27882c6bf65e6cac1)))))) tree1))
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000080100000000000000000000000000 x.val → x.val = 115 ∨ x.val = 104 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x7f440000000000000000000000000 x.val → x.val = 102 ∨ x.val = 106 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true → (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) → r (Fin.ofNat 217 102) = false → r (Fin.ofNat 217 106) = false → r (Fin.ofNat 217 104) = true → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h115 hmid h102 h106 h104 h3 h15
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
    · change x = 104 at h
      subst x
      exact h104
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h
    · change x = 102 at h
      subst x
      exact h102
    · change x = 106 at h
      subst x
      exact h106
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

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := OMA.GreenFiniteCertificate.solved
