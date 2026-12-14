import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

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
  let p0 := Nat.land x (tiles g 0x4319100000000000108508000000000000000000)
  let p1 := Nat.land x (tiles g 0x250800040101000040841251008000000000000000)
  let p2 := Nat.land x (tiles g 0xc21406e354207001180a68a0180200000000000000)
  let p3 := Nat.land x (tiles g 0x2afbff1820e0080a5c800e07600006e77deaa88200000000)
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000002000040020000000000000000000000000,0x8028bf080000000000000000000000000) :=
 (br 123 (br 135 (br 89 (k 6 9 0x61cdc6bcac30e8630d2bc78fcab95753e5777125a7a5625a2184cbd50a639ce86b71577a94d4a6b255e8b2f0ab39823e4ab7a795e1193ca5c68a4a7d9fc579cd8747) (br 149 (k 7 11 0xa722a3a5f2529f46488f5bd64949e2a9090a65d2929a2d525e25cae354de28a53e1d7f53d6f4306f1fc8f559450ead55cc6ad0d6e8314f5c8e9668b7325ea252ab355ae35c6bcf5490e7451d33bb986a9e263d8ca29aa789ce86930d77c9513454a1aea93358333) (k 7 10 0x1ab254dd332e699a86505ea51c94d3c90d0df653c893064a12e4751eb929f29135a1d1633171266a99224d561aaaf2e4445ea8caf54a294ab1eeb62f68baf474b569a4f4669af197c9dc334f116e2dd36539992f1f3331aa5bd0ce61bc1dd5e9daad4649428abda1c6526c7))) (br 151 (br 155 (k 6 8 0x16fa2acc28abd59dcc24aafa299a7ac0c7a9455798e59d0cad897296f60c14389c4321a9781894a5c39abc92a8aac9fd66c3) (br 125 (k 6 8 0x14a186e9a6861deeb6770369cee649cc58e74f6196954545a1c5c1588720d5e14c298acfe5d946121ad87f24b21b5b0ce6b3) (br 75 (k 7 11 0x13d3c42d4a3a772d0eef1b98b345e8620ab31dd17adc34818b71438aab6c92d68213b45eb6c996bd47a9294856a17af578864d1490b5e0b2b14f29f7b3e4435875b3b8a19274f10e94d6429d225196af5599391225ad452195890d3e2f19) (br 65 (k 7 10 0x9dc348abd44347ce8cb2294f937a6ab52b68a9662d64a2b6c97acb43b877748c32ddea3b4d595bc445d824a52152966514cd34657050b36b8b77a98b4a4f1a788badc25763669eaa7a1f0e1aeed32459adf3719) (k 7 10 0x2c73d53c81cac31d6e8194661d0c39882acd0e324514e7770c9399643f90d8632449d6a30592991f3490c7609f2f14987898e1e25921606870a781a2e3bb0cb773206232c740e861eb4324d0395845c64ca6d631d03b192dbbd0f36186a53e43d5827ca2ac94b43992661c645054a35e5622f4f8cc16e66f))))) (br 71 (br 167 (br 125 (k 5 7 0x4cc77145456529aa4f1712989a6e1fa8544e4eb3) (k 7 10 0x8abd44ad063d52eb50f92ce4a40e562ddeaab0b38e8d19586f2ac1f556bd2ddea2ae26f112b5ccde1f3435cd062f4ed073649bc95add2e4cc772a71710610d272b40c89acd571914325699ae45ab5c60ac24ce731d8cc142cec29a9032ce8e22641cac519dc3b5564bc0c5c94ab32b8a9d6c55acd0e10d5344d0303e56aa5219dcdf37)) (br 183 (k 7 11 0x50c2d6323564b3702cee725a3925a18f9283199bae481a36a19035666ed728e12e59ca68626b4750d37649434e5351f7254dd7af5051bee862cc768b35b6f64328e6f130b37d84bcb459bee1a3ee4a8988195c59a1e6f27) (br 191 (k 7 11 0x1cd0e44d274991c99ace20ab9d8d5b938f58ba0c44ddac78f535c99c4e8e4cd5322641cac7724f0324eb32b851e4c399ecb343cdc0f73763893d1d375995350e2efb2ce20747579194d88726dea6b92b182932568340c7dace4e22e1196c4ad17aba8e45d273328e26ab) (k 6 10 0x12b2ac20e5659d5c2ccae31cf543cdc32553949032cd324b859b25f617ba392e7da646aca4f61072b24f0328eadc5d562671749d6f8f)))) (br 63 (br 87 (k 7 10 0x1131bcab25659d5c106c99598e32567370b7a1889aae5618630ee65b226aba3855cacb39386498655d1c456065995c59a1e6f7f22699a562ac3bbc505a38b39383d841cacdec91f244e2aab166c39be3c2adf62ae563e4ee8187db0d674f) (k 7 11 0x1154a44bd0d2b0c34b8a355c4c898f24557316e2cc972c8df6994bd50528612e55ba4d1959030b394aae4a0b394b2493a52ab7ad043a4eea983a5564325cd1818c91d2ab95889b0c5652594a26ab59cdc44d565b8ab26753278ee585350aca3015ed727619cd66fb)) (br 167 (br 87 (br 91 (k 4 6 0x39d4c415193998717119414e72b) (br 85 (k 6 10 0x40c771e2a0caca9c5c504fb749ea445615bc649449cc5ca98ca9410627a9890aa6999cc839597354e2f290771392f13) (k 7 12 0x7a9e21214c96ac93b63297226529aa2527364cdc3b94a22e731dd92fb077898733b54a08d8aa8c8c9ea83252279193d62e8191d234fd959cd924ddaa6f1f6898f9529056aa1c1077b26e73598730df6926f5b07359d348ca4af93ba0625c8328a0e77394bee2ec3))) (br 55 (br 75 (k 6 9 0x1373ec64c6464c4c89893a993c7aa0a7d9693e633171e24dc78ca47da3289c86d2465137c9dc8e87cc666a9bc0c1156494c4389a0635c7ad0c7ad8d0339855c65272b) (k 7 11 0x1dd1726f030c3b1861aacb6518c930c3ea94e6271ea8ca0a2ed9b7897c398c31cd5682895e1c39aade3771194153649894be44d952a555b5c2ae564162e2d452a2682aacc320a44de27db544e18252a8cbb2f8ab3b4c3256f1414fbbba1ca98838ba56b7)) (k 7 10 0x226870878ca0b871ea2ce3222f1943a0c5c9ea4a5434ac6196ef50ae30d0f1378a0a514a3117a2cd4b492245d47291433694348cac5c89d89c86329722e14717498a318676accae2cc8324d6e45c5bd4c93acd0efb))) (br 183 (k 7 10 0xada265f1139a9735265a2837392d1cad8a314694d25f628e4a1dd293ec8acb6273b2764b6b689889cb541166fba494192c9c398c3599733ed8e0de5ba0d738186f3bd0c24af956c30e9aaddecee156a344d8e44ca51274ca523db24bd8e6c3598f549c3e49a52d160737) (br 191 (k 7 10 0xb70c755ccc5582fadd072b226618871cc6196ee63043b88a63a955747081cf4a0d24419572bb1895aae8e1872d3eeb7270b363cf61dcc30b62ac59b247e44cee7ba384acb3649867325650e06599ec55a9a2248d599f2772b96b51c5192ba3aa7932267b2cd0f37) (br 199 (k 7 11 0x1134cc4cd562ade282cac26673959056b895da4b9be55b3bd1c51c972e6f91875b3bc5c30cb3c28fbbb9412a7218ac9c2ccf63b8c3ad85872a94b2440cf64baaea6355731aa559875b1f852da463a56f945440ec22ae722727e9cca3c992f5322a9c8f9929034e52f7337951514fd2671123b394968f37) (k 7 11 0x13ba192b15cb7a997c14e41caea6324a715cacb0e87770ab958a9a269592bcd9bc89a56972f8d5226ab6bd1c1ee2644d8e20d135cca78b9662cc649568395d5c5ceb2a2882aac81906d516155cdec995821ac25728a87598519bc59a1d8f37))))))))) (br 129 (br 139 (br 75 (k 6 10 0x49d6726a93d3c30e9e2d32f84cdc4be134328eb3a86a794f212a2aa296cbe6ef516a699354a61f011372878f57943879354de9f1909ba82f926e82d36123063b1f) (br 96 (k 7 10 0x37b24c30f5a1862bd66e2d59f2f6a321e9eab08f61b5c30c87b983795e33d3e6e13729878398de47d3c26cb633c3d56a710620e9e4663a28c8d96c21cc32d843d3c4496d46ab1565ca0cbe23a5b28f2646c29f4327aac6b9eaa7cdc869f) (br 138 (k 6 8 0x26b0926b4f29e9b9a687cf49ba1f4317216e9155897cdd92f50c97a92f21f43ac8f94e464d069f25) (br 82 (k 7 11 0x1ea55d438cd443d51953977412848c92987c049a935a19051419bc267a1d250e7aa11222f943bed44d18c874a44d17a894c3e036911f68861c144e66ea0c252974a034d12fa79391eb2f9b86a9bcaba18876b93706f39abc9bcbc9bc7d4f77) (k 7 12 0x1a687a0ae91454a61f0118a5d887bd50923e87b0d4e51d1f119aca8a4952f7acdc4f64a3265f4f5793730caf0ef4f19a5c85ddf4669e536112796187ecdca7aac41ae55e431437aa8a4952fa797c9b95e24b6f47d0f934f95927a8341499a5aa134c9bc3daef9))))) (br 135 (br 79 (k 6 9 0x1472022e64b2f2469992567e4f4f09b5c957a2d0c969d226c4c93661d5c57d0e322b3193a44dc464b3724e9b89aa7b574df0653d471f) (br 75 (k 7 11 0xb70857ab24649fc1b8a22dcab3f8c94e874aae9e7d0b1c6493ca5d247ce9828c92ad2a3d546b512944519455d23d4d73c83a912e916f1f8291d26ef551a645e99237874a0a97af47ab24f649d56a711f7ca2a4069a7ea0a1bc94c7cf52529ec652a4dca7c7d46256a0c065ec3) (br 83 (k 7 13 0x2af2b445193a492a32f50d726d6e4951961d641ccae37d3d271367c89b3d99240519618b35bbc41326f4d461ae25ee156617b197c878a02c320ab71f274af69b4508894a294aa40af4c90f2c32b8b39634ad2faba6ec3324de137570f76b12f3dd8d6f2914339893a149b5b8cd04c4d9544ab0caea389524acd4748292266b0cdeab) (br 107 (k 6 10 0x7507f26c8f3daf45a8de2867b5784a95c6f47b54999254ce6e278a520aa1264a19439be7c999579be0cea62859c95152825cca51927b014eadc4d88f4aa0ac3) (k 7 12 0x11f29e33e9c9aa5ef123f451256a986146c930dea5ce8a24a6f1dcac99a74855ba6ee57a7cdc9b857a7a5f272ae53461d648abd66e1dc42a3c4555e61cde5e11e99278b512b47cda3dc8c8e88f7ac5451e4e61acc26f2e464e99ba3e3b9053a51ea53a848cf52f12a4d9114cb358a2d4a6a9492986b315e619372304f4dc553ab7))))) (br 147 (br 107 (k 6 10 0x51d37186c104a5d29ead68216eb516ea19ba5a3a50982d344cd6e619574cc9e9878f4f95e2029f30e9f23) (br 87 (k 7 9 0x25f2d4148292974cdc9b89761937bbacc47dda25f2d2570511fa9cdeee16b1f27a95aad37c9b04a28b75a8a53b5061d31f1eb4f4b94f5583a6676f24a74d3e6f4d292b99119b92f325ea4f4cd10ea3dcc4bcc343d3e0323) (k 6 10 0x186972a73723e26e4df1a7f25e8fd14fd25f77598f526ee927c27e6f6f2c6436ff2f13d8493774c7e9a525372c642cf484a7c4cca0c06aa3d48f27e6f6f27a526fe5253db3cbe46b7))) (br 151 (br 91 (br 122 (k 7 12 0x324456822d5f222b413e72a991f2528ea18a8f2943fb45334d091274a70816695a689fda625b15649e212e52d34a0be56b2924abb892d8447c24e6bd05e8f7234553a16c5a93d4e115a0d5425ece3e66f29344fe87) (k 7 13 0x12547cf14149e967a0c8c53529699e216485166871e34d26f2961d643a5a648de28290d4951f5c8534ca9748d862eea52034d256f91053d9072357d14a1a7a3e49bd3427af92874d9b89ebe4a1d368291ab491b463e808509925acdc56c8e4a524b4d04ae951516ceabcdc5ec8ca08a2a85417494968c165709)) (k 6 8 0x14d106918b1c8e8e872862b54750e8b370b5848849922258676dde8a9718634d9a2cebbacc82d344b9439bbe612a7)) (br 143 (br 83 (k 6 9 0x7cbc4abc644f9924761a58c9ed3e3643482c6cb7870b759882ddc339db4d52b4c648ae1ccf641451c6586971d27c859d5a50e5254557a9be4ae8a9abd36122eeb35368b37) (br 107 (k 6 10 0x4d45ad0430d098ccdc2d6c621d534248cdb54fabc8c4949948919284d3abb343070a4de9a272b5918972c6a7a12a17ccf47c9414f61226ef92126dbd9fa29e9916f0930eae232a13056b05) (k 7 13 0x2474f16a50e8a465d220b4fc3a5c26b514e69e535058e9235368b470a9a8d7ba897b286a3246ba5354750e8b370aecdc9b96636dec74a449cad4414c54ad3d7c84650e4dcdd39506462749b3453da6d5e1251d534a4668cdbbacc9590930d3658e7a09b84987578292566c8c26ca0cadd34da28abace5d0cc2af9f8284dc8ece9515791b363ab7))) (br 167 (k 6 10 0xb9054c6454ab274c966e495729f12323d0e2333713591ba49191b69cf5054faf42664623e6e405370cd4cc645ac14de1bd050ff3743b541fe460c5488b93fc8d2e0ea6f0ea7f5a85ac64a0cae0ac3) (k 7 10 0xd32467f247571a635b1e9f13350c828cd6e20ab56aabc1bcd396a676f20a225d27a85ab0eb23a519848f960c7ca644259a74af484c14999ea30eb284dfd3e27c34d9a7487f82adcaca124e9093ab555e10960d3ecd2127aba5052e67a87ca3c9f8cd66df37))))))) (br 125 (br 135 (br 151 (k 7 11 0x399bc7f1124f538c31865193d2f67073578619cca2a4d4e1cca347943286c34bc5c14e6b9cd26a1a66519dc1aa6f0f551d7339b0d4e0e6c34b89724ed35bacc485e29b93b30cde534f99a8c349e129f) (br 144 (k 6 9 0x59e9a42469d16b72727a293294f53524f45a6d3c5ceea14f8b93ebd14ab7a6cec8b97f59d5627ede1354bd9d17a289aa5c77788bd28d8f43) (br 81 (k 6 10 0x454558df5d64987170ee1ccd5379262871761a9c8b9173989322eab2f986970735e9aa3784497c449cd56c711731c6383e7618ef518ea50a9a392eb92f95e45c9aa4b4724aa1cdd869f) (br 74 (k 7 15 0x9b8739da8eb31dca1c5c46525649f29f16612f172ccb227c972ccde24eb3848d13558e2cc5993cfe34c9f35d2631c811fb51304d14487acdd33293272769bca46a9872553d6468a324c8d18e94a619aa4cca1cb5f2cd129928f9a6917a1cf463859b543f65284b0d2e1865745c7f0d5324e66b929619bd4e13749cfe4bb0d3f67) (k 7 13 0x4a456e52aedd46a93b94e4c51d662f58325252213274a5e34d1e34322e13ad3598304b38ea12910eea52768490af553841c5cb357937167274b92524e4966e8542449c7d3ee906ac9d332837f26f6b74896be5012828fa3b09a68969dc29d56c726b17a1860a66a3c64535aa31d7b014264acd))))) (br 143 (k 7 12 0xb72cea392d16eb3bb89fad864abc4247ba689f528a2ced66b7b7853b074dc3b4c25e9a27d4a27d7653816f45bbd4c9ca765ba7d5f630d3a6835d353e34d661a661a7cb3578c30934493c69a7c17a61e15124ee7ab353c9c4b8fe335aa0ce39a8c9752839a5ca35e9213d95b167270bd17a52d6cf9399474ed47634392705389946bd226f94f8972434d2c7230d393acd6ec7) (br 151 (k 7 10 0x212b735c6b8a7abc90a5e2e2cf3b2731706d7ca7227e12d7b784ec772124317c3b4c6995e1dc91a7d6f332b65355b5384fa9490acc5356659d33919fcbb1a66182b34d6691a5d6e1a75b1825f54184d345dc8dae45c68a2ea50ea9aa7c34eb691b2491adc5ded607491c4f59a2e73adb0d5f27) (br 139 (k 6 10 0x51d5309bdfd3e17c9f07ca5e423e672afa78bfa7f0ed3096ced375792d4f9414e54f51d761cc39cec51cdc69835ced469f1468f63dbcad88531ede30d5b4795e534b9c54b9d6e9f27) (br 147 (br 87 (k 6 12 0x1da5bb1c247555256b56d064dd869f13e61acc9993356ef6598b76382599c7b20c6b44d3f6f29224739495619b89f1829193ec6456778f0c356ef62ac1d66ac334c1a25ccd50943a0d3e30d674f) (k 7 10 0x9993c77167bdacc3bb5c1cd5615b232cd6ec7059d6513638b335cc7b7a3c82921bfb1e415214293b525371638ae3c9ca7699a6f6f8487eade970c1619fdae2665317ad363a7c59890d3499c54ad966c22cc59a3c536469f848b323c599fc416ba7aa7d0a0ee7f27daf4f)) (k 7 10 0x5fda699a7c3e67234cbb9684fc4e676f176699232464f09c3b9a63fd9c3bdec9f99d3c4b5f22de1215f5327e6615949543999334fe3c44ef6286a3c4e677f0519bd565b8334e6ab2dcfe41513478a3247134fdbd8f37)))))) (br 107 (br 122 (br 97 (k 5 7 0x1824aa7a4ddd216a9797c6c808c126e79979113e52b0f) (br 124 (k 6 11 0xbb0fed325ec712f0a94f97b37698af55c2416c7f31da626f5791ce49eafe566de97cb42f5a618a66abd57331227492a505234cd2d3c92db798e2ba40b4c559074311155cce6f0f) (k 7 10 0x52ad4669d216b1184a44949765994a992222370f599011252ca13119185dba49552aa448d194f84cc45094661e2467f14f91a3c9f1235bd568d9339bc3dd234c69a7c9a94184d3c749018da6f0f9e84bad52326e63c3c449234655250440aa4a6a469184b4e5ebd))) (br 124 (br 135 (br 155 (k 5 8 0x810aba4accc319b330ae9e65e283575759b1913d59c7c47e7a2ce322ccea4f52b3f912e9) (k 7 12 0x5c98225c662ec144eeaa26e864a69e354a7ca67acd0b7d0d566a943639e49093b949212e4aba18beae491a42d52c64eebb299eba42f52e34c569cc9722290a2456a9cc555890ba53d6a94929cc34cd4127b092aa74a934f29f3b94cac29f1155c1bd175598f436689dab34390899aad29749291325eb1c56666d597c642e4ab8a925ec72995839ca4b95998f1f)) (br 153 (k 6 10 0x21289cdc4ee8e1194fc4e6f7f232232d3a388cc4c9289f8cd666f6f24a51e564ad25b4833556af1565793d4793ed38c855abc9593ed39b892d9c88d4c9f91d3c27cb94a4c769a472f) (br 105 (k 7 9 0x63abc44d7a9f25a566f6496de8f2764fc5c5596e3f97f5bd1e27b2525b194fcdc496121b47f8a9252f6abcae722c2b912bb187f5e6f7532af2990d3c27296abe6e4658e4ad2518f394b521ab89598f29b189cc4d2515196c66df2f) (k 7 11 0xf64fc15192acb309f2d84361f27230b654ef6832522dcab3992f41d8c247538f92148e9e1b494c865e264478b990c6454e7290c8c2e65f2dab8829bc8ca5a97b7aec4bcde2332f25f1f4b95644c10e27931ce6e2333747c4f8de45484a5f564310991855a848ca9d258996c44d239796d8faeeae06f97acc97a3210ea14666f13bd91924b2f12d4b93991c7ec6c7)))) (br 128 (br 145 (k 7 12 0x2ac650fe5325e0de4eaae1f3d055b4e9e23eb713d4c46d3349e9e979054be1e0ff4f4bc34d570fb389ec9c55e4eaf24e8dd3c5d95f2f14355c3f1e7714a25e875e8bb2bdaa55b1c879275d830d2f2f8dacca7861d7ac7ab88498f2f53e3653e662e6771354ceaa4d6b62f6928926b3d2a68dd3e4e9f) (br 96 (k 5 6 0x49d1b1064bcb4418994bc6459a3663c3c93a5a8ca1ec3) (br 89 (k 6 8 0x9f25aaf15eadc9c4b430e43054493b5de331f0af31cde24ebb418ed0758db0d2f2f2124ef0a25a9ad749ac25124ed212872f8c839cbc46ebb3b1aa8dd0e7b0f) (k 7 11 0xd318f0f09f266aa76a5a8285e9871731e1e46c55cb423c9f5e8b576b4c45d570fada249689dc84a9ca69e4ee1e17a619dcc727e5e243051da61cb463c3e9a10f49927619dcc71095e893769869fada5c97ab65591b18f27829331871b5de320ee4f98f2f18f1f9688324c419266188330cb657c5c49b1e1ea5)))) (br 126 (k 6 9 0x87d6d4d16e485135e89bc4e22a107559a22a927a8284b889a694f95c16424b49ecdcada570594ae426641a94b35b986267372830f5eba44dd0f7490f9290513d94c3d86c1) (br 118 (k 7 12 0x12f9ccdc8dc6492cb44b6c693a668dc8c919239792389888cdd238f890acc4bea290c8e323142b5a65acf491a2b1948c242ecaf8a8af9691548e6627c52976b38d899a4f1326693c949692f8dc651f8892f24623e6e8b855da73746e5f1925e17a4f956d349d339bc4c55d5e938b38dc7e12a126e9594148e3e284a518e8dacc8da672315e25e9763c5632b9) (k 6 8 0xbb45448c5bcbd7669ce4a08b5508c360c6c608bd3058d3f8b730eae4bcd50754bb0cb75ac9c50aa25dd2f24d7a2b2a4a85515056e285570f)))))) (br 139 (k 7 13 0x2f447e12ed1d247d0516f418086f0b7809daaf1134dedea7a7d2fb4a5c2744ed356e47d0d16ee97e8855dc8fa3309272d176a942f855d5d1b17d4e12ea731e5e212a7878495573b1394a6024863292d3c4be325164b371562790e43e5f2b0993b8518d6a71aa77378a54389bdbc3bd5d4f55c4d5e1379dabc8cb350926e4cd563158f134fbe49593b495f2435db15) (br 135 (br 124 (k 6 10 0x12919a57cac5c837c859b3d0b75c895a9d9b0113b579722bc4ca7c59a9d9b19046cef5751c84a9e57cdd3e1335523c97a4d6e26b3726b1b5398ef5) (k 7 11 0x9f5289f57cf52b146112ab4f846d668a9bd3553888b3459a541be2a9189d5989d52ba56e0ab23e129f31d7af51d23d4a51ea5293eba2245bacc74a94e624b09344e942bf46389f17b4d44893af493883133839dadd6627c3f8a6558f659ade4701)) (br 143 (br 91 (k 6 9 0xc727c416127694f256993b6b69712b9388ca42a1272d1769374b5faa523a2af1d15339c26ee424fd272f1a788293966dbd1b9d882a430193acc25705578fda794fb7901212f13f6c723) (k 7 11 0x12b057599ec59867a383aa65094b9bc56c4fc8de226e6725dfac914d13ea6226994ec44d333719c9759880d748d334d112e93c149392e994fbb43d926424892954d48d7a13eaf093978af4fc25dac70cd4993e404eda69053b43b4c949d6d2e07376a642bd926f0cd44dda9f5984e5a21bc934cbb54aa7)) (br 147 (br 87 (k 6 10 0x7b324b725e4e9762471364bd4868e92475714f4524721649aa5bbc413f235b8d198e59c8dab012726484fc8e0231d4d4564a2468aa7e26ed) (k 7 11 0x246591eb612668509d598b33b8774accf901abacefe3a4a29152134d749159ebd41de4701a7a3c808e97a89e3d5011ea43b09674cc914284cf3f4f11f671db3784a7c9291e435253d49e08f48bd56649442522f54fcbc82a263d480d650544efe5cd2320a89dbc3d62b7f4f85ebd65ec7)) (k 7 12 0x8f19f1f28ca1a7adbd0eaf10e9f0874793f67047dfd0e212bd4fc4c4dd0d4944267a86a4a3bb3874b34415d24ee1aaf1d3094f884bb48cbe56619a84be484bb65612d3fa8aab89f670e984cac23e9e1d55e9da7c4ea8a274da424a72752225a91344feb37a868cec479230923286a26f10b9b08899293b8cbe4439724f892ae4d15b827ece47c25252d47d5ebd58f2f)))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000008000040020000000000000000000000000,0x20120bf080000000000000000000000000) :=
 (br 130 (br 123 (br 85 (k 5 8 0x86d1d174ac506624069e5356b0fa4acdf4113741ad6c631d1751cec88a36a6898d361a4ae0f33) (br 139 (k 5 8 0x99945a1cc45e84be86975b94361c041933b1874398c345ba8211a97ade632b) (br 97 (k 5 8 0x86d2c9aa5a28a26e632daf90143435e628b97d0c25eb322e024be1b1b1de15ea54c51733) (br 151 (k 6 8 0x2ce8299c0499966c91721d70141d7a64a4c9d95e1d68b31cb3809633ad3383898d8cb1acc68d0e56b7) (k 7 11 0x2344757223541809bc9e94180d7cc39570fd5c8ff1e16a5ccc6bed514a5cb2477a0e1df1d6489dbbccd3adab470a7cb44da4331a188ea96661272b50c52cced6344991311d47fb1a0c5a8b9c1907b9a4c47e0e9891d52cccaea428f886cb53145853a9e7395d0e7610775a36931df3321a485df43131a1ace8eb7))))) (br 83 (br 129 (k 6 8 0x11f4cc54cac999318fadc8f90d11a4a63b135590d1371f4fd1c6493e5b878a53132530d61cbc4ddd317) (k 7 12 0x2124dcf51f1573346d13192fd09b55c042525bd7c5bcbde21565bca44be868d8d52ae773d74897c4c788896a9574346c8d8936a96e55cee02d728e0fb13978d17e84ed3e97af44f8a526e8eab136b780c1c74a8a8d889ca51ba393e8b95f51c9f45daa12774cf42cdd3290b39da562ce87015b84a656b5c0586eb)) (br 73 (br 143 (k 6 11 0x331ae8d20f1d107639af5f1bc83a7c839aed532419c9760dde2e60e6b859b5d07af907b5adc77d1c4adaec3) (br 138 (k 6 9 0xa190799a56b70b7459a626af183883d05d73b1134b96e698c36b875d053383cbc44dd63c60e16f431075e89b5bccddf4709980a42559331d33db798f17) (br 128 (k 7 11 0x1170995c94a45d87430b730e6252917a6ccc999324d8d56694b3b1567892f6a8d52dcab9d8c389b5c076b97898e8d9aa1bd47558370fa7935c9b5bc1c8d8995b897a5cb761bac51e528d9aa41c42bad6e22556d3) (k 6 10 0x1e2528b731d2b49d1798bbc78c1c7491325686addd6256b716f6b12b75cbc44495dad321375b069cbebf2ba0a9f3b6b83ae92444a79a75798cecabad630ebf2b0fd98ccddf29)))) (br 68 (br 128 (k 6 8 0x2352f1ed171075c9078da7c378f633477ae53ed509f19e4e4ce2e0ce4b9fdd61467f1671f6bb0c3fa2e3b92e1dda60ff4f4ccadceca7ad699d1e0e45c8bd6daeab) (k 7 12 0x42484dde46a3aac778d73fb0c30c98a7dde27e0f331174f91e1de9f338c345dae3bd2e20e9f0ab77c5c558beb610720e1b4fd3d5d156d126274c5e8e1de13c5c22ec37799d07998334b96aa7c4ee0e2e49b4baac30437ae5aec33fc54839ae2e4479094bb54de40c9741c8393268d1c83ced3e262973bd871f)) (br 78 (br 143 (k 6 10 0x84af4c91a64c606198cd425aa206971fc77a3e3a2651a0fb3309b74992b51236bc24f6b70835c8c93e8ad41d3284a7c2ddde20c97265aec3) (br 153 (k 6 9 0x1aa8e898cecf6b729a7ea7c16eb90f6c998a02c30c7558e94056ed3074abd5619d864353e4c50d09b98ba56f03156404f15b8789927d4353f07) (br 128 (k 6 9 0x9f1164cadcab132c313e2d53b45d5645c52ad4995b85a932b722eab17d6c4f87b6a94328614e46ef2470734d6e27caf13652bbc4cc1d574716e2655612393bbc22d724cb5d867f) (k 7 11 0x1aec32ac22c9974a1ab725e48d5635c74ad4995b84cadc6baac5f5b212978d76198f5582cba56e7f0994344cbbd6e40cef55d1c35de26489f20eb75c89945dd2091ae56e8b26477c5c3be2e2fad89945d130eba0c1c4ca2ee9a3850aacb716e8b2649385bae5ae89b0cff15)))) (br 63 (k 7 10 0x7b1215c99233474abc98ae5aa9f12e4ee0eab0cd2bcd78194175adc4b96e49dde758b96bb0c979334bcf626cef46cb94f8999ec579729f6a82874175cbd6e2dcef22617a9a90967075589197f2712eeb09b4cb5d8701) (k 7 14 0x35d328b9bc2bd32509ec2bd32116ef5ca7c6b899276918beb624707a38b38f87b34c45c1e6650c48c875b0b1c8dde83883d05d7470f6529a683ccc839af1fc193334d073ad7e524b5bacd797adc2964635e7616e4fc8c4fced1716e8b8beb64ed4334c63c8aa696707a38c79154d11ed399aac758b799a3ec3))))))) (br 136 (br 97 (br 107 (k 5 9 0x1150fd94d9c91903998a1c5440e6701ac933b3a8cf748446e0250def2f) (br 129 (k 7 12 0x136d125f0105725cf225d464de2a890ae4bcfe1734f96f6f5168e4dc4dd6f6f1fc255df479493726f6f1fc77d1e2a0b78aa3c5b93f3199a742359a45d3725d463bd194ab142fc45e627917eab25f4511a4be922feaa95ca6021eca38e49bdc6320eb45697172969acbe4aa7) (k 7 12 0x7b4dd173462fe6a8fd1c218fe1315fc04c5a3a3f2313794a3f2b098dde9e9ba3e1165724a98b464d8992f66b474bc4c68b17a1898a2c98c5e66f70efa589897b29848b3a324a69298a3f4b25e23735a3d0dee19b4313f4b1332f29a13f4b4cd14a1c6c3bd2ba58efa3ca602eb))) (br 100 (br 73 (k 6 10 0xe928cfd2528fbbceb045d7e3bd13314654a4c51975917237314bd332873b7abdc9989ddf556465aa4ede307) (k 7 12 0x314a7131a1bdc2bd3a2bc89274a726659bde5e7b23e1224da558a07f508fabf1d62527d81a5449d3181ba53a20707538b314b7595f434cdeeb720683903538539ecd5948f54244a9a477a0f411d290c758a27678c1c8ec0e2a3d451cec3ba2f337baac8193a3d450a63078a883a24a71de83a763e4bcfd3bc78c1c28d5e4dc0d8a9f)) (br 91 (br 151 (k 7 11 0x494a781ca42b53240c40e8e2dbb8548f14cc1e9663c54106cd81b145f9424c92534481ccca4a4a68a662dbb92b11e3f9064bb3475afc669554953a792c98f012c68d883cc676998eb22e45c878d22f4b2fe47b1e86f7) (br 123 (k 7 11 0xa7cc52d485671b0639456f988c796d0c07352cc4a3331668d8f1334eb4b463cc68699d1c28b31a193199c5c83a3e7798e3bd734188ed24838c73551db9cc51f4991f41e66534ef3d463cb46a98f3147e873b) (br 95 (k 5 8 0x14f1fc56d33939030ce91285369d24e4ce0e7792975d1c779234ce0e4a5d73b20717) (br 144 (k 4 7 0x78c7c1439ba65ea4ede31509977a0ec5) (br 102 (k 6 11 0x91bc42cd1748c040d146acc7b2c8b38f859455ead305387999a44a2aa60278c1c136a749602eb13360c7f8093322e1cc8f999844d9f48aa653a45c996285952c9b0ab46c5d4f03) (br 74 (k 5 9 0xf5212ef3ac15e9dbb89d4dc0c3aca71523daca6aa76528ad64628f5838af819d74b) (k 7 12 0x246d7276ef252eb15f51c62ddc86314a72cc0c849a629d016b895c0509758a3a6ebb90c5981e0c81d2c40cd52d53a3ad035398a1aa9d1e281a9cc5c1898c0e96411a64ae0640d8a34ceb1d74745d263ac81d1d17538cc9da663c6526293c2662c9369d29e0678846ad4d58090740c42652eb24c75a9e9679))))))) (br 106 (br 73 (k 6 12 0x12b4cc66c04f717e4b98e6b87b943311e31914f7bba5012b874c7d33262f719b01af877a0f1f4053f3b0e98e99a4cc74ad4748b480ca477a0eab529d7471e24c5ee35e032f) (k 7 9 0x74a94a745429d1a29d4b01074a94afa1bdc2fd154493347d3a2fccd809ec81a6641d29539038a8bf28ce907f508c748b3602276a322f337baac153078a8751d6bd0895ec8c77a0f3b8f83cb344ed12a52be029f)) (br 79 (k 6 9 0x9b54483d6c83a0733132a5a6a3d466df55626e3663c049a8f55f556639039b9e3151d61e34b839073ae8e31e471f) (br 61 (k 7 11 0xd73df13291def11d2c72ba514f1a08f18ed7c63933a28f73be5241de3470a74cf124ccf7a08d318f332b8f71ef41476be41c50d3629c94449f47bad43a606a7a3aac748fe0c75fddd1d448c719a974ec8c53903948f1152f58a92931e021674311663ccdef2f) (br 85 (k 7 10 0xc10c2538fa84a843096a848faa90f74883eaa4ae1af333debe25d153062e332661eab529cae22a5fbd453b368e35c7ba06cd266f58b85395c7b8f7b68a74ed7c2fdea29d9b471a681c5f3646466aa47a9aee9a0a348a9ee91874ccc99bdebe17e7baa48914f193a68f1d) (k 7 14 0x3058ea28f78d9e20f2f535c53bac53b3461d6aaea9f9b1d67a87d66d051a3054546cf18e8b529c5163e80a667bd0474a8a8d9e31daf8c7267453c51b2668d91b7595c22a797a99a1169729dd68d119a2a3678c768e1eec7267452031b1de7b9d63a6823f4ef3deee8d8b8d712eeb18e245e307173a4915a1bde5e93)))))))) (br 139 (br 97 (br 73 (k 7 12 0x42ca4be33d1ceb29e4a68e73182252c17e860ca49ec8501a6a5e494495579edcd6775d2c514a78bfabca5df2b24228c79809013bc98bde8a0aea31ccef3de1b431ea263432034d779312dca77bccc98a9e4c6864c521296a7ca4a5c05f64add71b) (br 153 (k 6 10 0x3048a90998d0c6284acf25fe74f580d341e453a2aa380a5a1413c96f51c05ead725f0316750d4a60943286b729e62f7) (br 123 (k 6 8 0x1472ae12efb16f31a7c6c2dd064bd2e8d89775d2c3064a10b59979459a88b20c9b136b71923c8d56890d1849d52a5c16d2e4d88539a9e6343) (br 83 (k 6 10 0x18f5cda32144559250e033502bc052e23d4619cc6404e74b0399e446a8e02d70979cede51e524be6e1933114da3ca4a6cdee625f0127aa29554deb329a5c0ca59f6466061e612eb) (k 7 9 0x40c548a94ec5498a2ac510228731237294ad4a52d2b22b439ac0423cce405ae2ddd6202b72029f8194b22a3ee029f1f697115a5b5caf6f1f681894bed031f6898a847d2ca6a6d43262a7acf03127a594d9abee02404fb246ef3ad8b47))))) (br 100 (br 73 (k 6 11 0x1d3316293394bbc84bac475221cd4a62829d131d2e45fa94eb948a72dcbf8abec8e92b4cd43988263195c9ea8f266bfbb8a0bd4b99738dc769e0bf529eb414bc9ea631d9d895e0c8edcdd6f7) (k 7 14 0x15d3efb1034b95e319154f8d340c48c91cf5154f92e57b782bc8eb614127e46ef13efb26303a390399b143bc57b7aa23eeb63ed03a3881afc40d4a91abc81aac91ade5251ca3c0e2a40e669d08a9ccd315ea37d89bc5455ccc26e632981a9c51d2f7da361bcab9d853abc8aadc9d95ea30a79d9ea4855e63a18989ccaf4ee66f7)) (br 106 (br 83 (k 5 8 0x45c04fb3dc405f67b9cc7d9fa08966cc51580b4c408eb37a8c4edae7e9ef33) (k 7 13 0x1c54d24e4f5ae5f1b450cc45e54d5c93315206972062ac5592e4513e71133bb903a78ef9d9af4d80a244f84f92eab2dc6b94a57b793150ca33ec5bb5eb62acb7a385f95ea50ef3f64681aac54ade524c4d140c263711a5d24cc062a1a7013f48cc0e669d2763ad1b1573b519450bf5295e5bcec528de5bcc6862245bcc666f7)) (br 79 (k 6 8 0x10313174a42c51df3313760a431519a28c49bec20d3b035c8699476f2b69994f7d5598e28d3324cfb34e3701) (br 73 (k 7 13 0x7ecec958fd9d93b3ae37831098dd0c7a9ee77ccc6397ed312e4062a1d38334dd63ecf7608cc3f6761d74b1fb2b1fb3b27675c6f061ef1ba18f522aef3de66405a645129749824d51b26329808a91824a5d6e9a0894a66e94648dc06ee8d10975901131b99a7297d8bb9cca1ceceb7bcbca193314753ee6ad93da5bee524947bc668a4a5090f7749eb214c6371d) (br 85 (k 6 11 0x40c4356c6bcccf729a5197e748a3628a9106a10835292ee94e94e7bd042a489809823d491b5dd28d0e94e903539ef1d) (k 7 13 0x28d2f2344688f8aa2451ade28e8e28e66c52662528c9d546f7146258a39d88a50d3340c6635c51cee5e1d6a340e3a3ad1aa71d640c538da8accc962628acce762069d316460a69d3146290cf734881ab67ba669d266c529c661d6e9468a71d694e0c3dd334e94e3ac3694dac69a673b97933314a73de3ab7))))))) (br 100 (br 145 (k 7 12 0xf10f11e3574f99c971e3070c33f461c35de16f252630d81830e8e30c9f939495bbbc5261a3a6630316e4353f07998778a69712ec30ce4ba0e9f27a5f9d2b78fa742be4e40d2e2bc81903c8a5d5612aef1d3031fa89c1d3e11e912bc8b14f5c9ea57a5c74a5f030f23b8c707212eb5bb1451c8fadc86a5e0715) (br 106 (br 151 (k 5 8 0x3ed0714f3314e40c9729d6e16efb49ca47892981c544ad6e22d86f7) (br 148 (k 7 11 0xfb3dcef3ac3dd2e2cd4e3bd7f3b0a792a1a3be623dca7378a7262f7af9274dc81a5c86bdeee3ecef12f03a3b0c8aa6229cde27486bdeee29c53e62f7af859becef40e8e56d571ee3f1ef5f1df479daac3bceb498950e975a627d4e861bed4e45495badeeb7) (k 7 10 0x11522aab24a988c63dd564548aa7d32c313a5b8f1485264842a4ef98b0ca21f699a9c7da07153dd561271f0fb9ec547da9c4cddef74cd1c1874b7d8b740ca7998931d698b0cb78f898b0c9e91398aac9ea66b77bd7c8a8ef7b848a9c4c6d67ea756e2248fa74244a57da9d3e16e5f9071dc7d152829091398bdd273b))) (br 151 (k 6 10 0xf14253534d070c1294d340d4f332a241e4241d0398b149b9e31513330d162667da4cee16e8f2635d59bdc2123d827acd86a70a724d66b77d93d3a44f6bf0d098d2df699c65ee0dea71ec98ade0729) (br 157 (k 7 11 0x1dc8b12a1ee953fbbc1cdee51a5c3de52146fb3de1a3de36a707722cefa3afc7b8f71ee77bd87da9d6631449bdddeab126538c529c93cf8eba58ef9091f14e4e93c499d74b74899a74a71de935f87791bb9a4d337badc52df64c4a79987ed150d3c47ea0f8b14d7d9df378f81fca77dcdcf18a9070b3a091590bec90bbd8a9f) (br 97 (k 7 11 0x819def127a3c6623be42630b729d2a40d4646dee9905ba55667595781899a55de3bd1b55cfd7bca41cd4e55e06778ef7baac1ef37759438a9153dd560c1a48a72fe63033f47798251d3775c965226ec9a7cabc0c90bbc9bbac459def7a6dac5b9211ec1cd2a90acd4e31606779297594f52d333f557131a7c6def5f) (br 91 (k 7 12 0x3bc5391b50e7a908b953c81c9cebcf9033ae9695286998fb3af3ea5ba44cd3a5390749afc3ad6699bdc99933266c529c75a4e963ec94badd24a57e1f7151d729909337bdac24e75e7e7a49ceba5859becd33add23147dca6421d6b34cdef5f) (k 7 13 0x44e7a52d43adb1493ca453ccca5a66f71373c515448bd265154cd3a28c4c8cc4492f6b15e43566636291334d0740d4e3f4f724224e39a54a3af89528d330d05faf47ba668290c6c5f9137b9def11513f5197b8a53ad3377ca5261034eca423df681c5440d074f95e7792ec50fe39913838fd6985d1329581a9c39a36998b389bdd5747))))))) (br 106 (br 151 (br 123 (k 6 10 0x8d0774ae62749e2a92033529a2b2d74ee2a98d0c4cc9d9d7434598e2db631d74395adc5cd4b5ecc626f1b4cc2b3158094d98d0d16c3) (k 7 13 0x74c25190e93c56e282a893138922fb0977dbc527291e226b193a483ccc2796e2cd87297da9c8c9a214ec315a932dc6ba27077885bba607150b34993329d862cd6e26327061cc453ace4a16e859e8b7a6dec468b393d9c172bd98a9b357d87f256b71125c85ccc4a15f8754acf2930fe9d884a2e2613a7d0f2a199a7e0e12ec309ad66261675993a7c5ea523a9294eade0701)) (br 145 (br 78 (k 7 11 0x3f4ad8b73fa062373d08b31495def1186495ae81c54949d227cb7788eb84c7c849d22dd0316ed741de3331565793b49d4a2b23eccc5bc959a1ec672dd2761844afc529e492a12cd8380664e912bc928b73eb35a61fc4cd1aab1dec30eeb76b85fd645bb5c3a67b27125ac8c394b360701) (br 68 (k 7 13 0x5aae5fa78cc478ca4a6a66ae92995c24576b22b35db28c34269a27656e8f5d55499d3652257770d74c529778c300d2c4cd56850efa3a0e4b9ae6f9e8c313ecd9292952d131ae6193ea3156bf9ac041de69d3457533a6a4b591af51809e315) (k 7 12 0x2bcc33349e879a6ae4999299d8bf33682132859eb4c4c53db3a570704f5deab2deb68f8c799b5c5bd4747e8253e663354b19a859ec0c1bc9ac84f22e50935dd21a69f2ad9a41e262ae671dc9735d4607b5695691156a15f9030cd3c8794888f1e43ca8c45afd135c93374933010ad6bbc62a7f))) (br 148 (br 97 (br 163 (k 5 9 0x7dacc899d68b0bf0cea311e3f87599d47730a347d2df6345314b666ef0d14ea0303) (br 175 (k 6 9 0x689d6a7089a68d7989d76b1d625c46a9e621ee891ee75a9cdf35051cc4b36b88d5392b4ba4c25d3a202d7498972bdee167013454ea512b4c453a94973ad2229c24e7a79152cd266f7bda5ab7) (br 187 (k 7 10 0x224f72024cdee1def737d6480851c0480bdd124ad031ee3f1e2688fd1f8e45f8f17b89d3b3507bafcd7448489a3014ea942a480a453a2f74b4cdeeb7141544711fa915c8eb848b380859d2d334ade293) (k 6 12 0x9b90d092144069a3ee628a9d7351522a57a3ac974ca4c3dc895c8a73dda25a53180a945392e1dead4ac80a949720289a68ef988a91eeb91eed18a877cddd66f1334ac80a9497a68cd988f78a9d6b7)))) (br 91 (k 7 11 0xeb5cc75d8c95b4ca5c0c95a6229d4a3c62b3329699a5635e621d29d0e9489a2a7529034b8d75989ed2d2714f2b75d7c14ab37da361d33d758ef9984f5d29d81d1c6689d749ee1f6934b874a74489a2a7528f18a89334dd6126833c4274fe498d15393c748f1498fb53d2d673b) (br 85 (br 157 (k 7 13 0x1e31525c930c798a2b590d12e663351f67ba4229e6e404d14ea948daae454ae46c7e46d572586b98eada2478a5d152cd2624cf72367e95c7eaae2752979555152af319ae3c29d4a4aed25aeb626653b5cc5a9ef798d7c31df62cddf47) (k 7 11 0x27ab3297312663f9ee34d4e6f26212f4d4c4df6b0de0bcc79155b1e280d35124ad2e35d66931695983cc069a3dd1398cd463877c052631c97202d74e94f7b87bc04990e6913454ea51de1de9111349e0268a9459ae5f62760747)) (k 7 10 0x18f7f3f51b0a70fa375718ebf9fa8d863dd51b3f74e3f2422a4e22660215331455e2572024f6d21d24b906d709d5abde625aeb63dd0975d7c7e8ef7b83bbdd1954848becf774815dd40ad225cd7c3bd4b33266021de91335e347)))) (br 157 (k 7 14 0xe92fec6adc7c78c54abbdc31e3e3c62a7b8fc2fd7b1e2c73be3e3c62a55d4f7b95c3a5318f9ef5f16a869d28ca423bde3470e91674b2fe3e3c62a13db1a66e97badc3c62a484f116ee97baac29e661a274d0498a0e75c64f18f874bec48bc62a9f) (k 7 10 0x14f3329699bdc749438f9ee346663a53313a276971f131b1a66f7afadc535318fa66242d18a93321298c7c78bdebec30a92cee9465f68390329e663a55117274cc429d3e6194349c663e055bed7278cc44cb44122fb78ba62a44c31d6ee91139e91398bc489c85ef47))))) (br 151 (k 6 9 0x8aa2d6799bc4eb17b59de216693182a79498afb0146a99ea9de21574f68e972dc6093168a9e530311b52d7b318c12e5664cd16f7) (br 145 (k 3 4 0xd71e315212c52131f) (br 163 (k 6 9 0x1fb31081d46523ed03226f798a42b913e75929819eec1131252eb4e94e8ab44548a394a2a146a781899ca4a1c55de53445c4d3307f59c6deef1) (k 7 11 0x59e9653e4e29e6f2926e40eae3d4f1a1c549a8eb9b88ba5bdc86881d04aba9f31948ef9bc7cb3a4e5b878d35de28dae7bccc098d0df675a9e7a07dacd4f4b1f7279487892a30546d79989f1df0d103a594666a2729262b98f8536262cc8b8dd3c609317888b5cd2c45ccdef5f)))))))))
set_option maxHeartbeats 0 in
private theorem tree2 : ClosedState 218 (0x2000000000000000000000800040020000000000000000000000000,0xa4120bf090000000000000000000000000) :=
 (br 94 (br 139 (br 96 (k 5 7 0x14e43926812be778a13ed3f1b1463f5194f926c718e818de3b4a74f9deab) (br 92 (k 7 11 0x8ad36c24de7aa113a1e58b4114162897d863f1918a504eb3ee3e4d43ca6a77d042b4f3598a8495423bed28cd4c50a5a8ca7d2f76cc450515498f54e8a0e449c9f64bdd63f3d58b21089d3559508acd4cd5698ab29a4ceb24cd1f34d4cd508750a7e46273254f4486c3358c8bf13ea32968301) (br 128 (k 7 11 0x1815a46991b21123898d366ce446caba589f918a321e830919a92a6a2acd59ec645f9a646c86274c71a6ab358a12d452d06122069d20690a66ab31e32911261a7334e87aa8c3bc9fa5a5d562fc5fd0636a910e44c54d557e31cab2a646a1c6a8ef3f63663a7e4610e2cd4c5f90f7722666a35a64d53d13daca851f14a66d5632890699ac876b91518f35536127a92f27e2699) (k 7 11 0x40e7a3be6640e3e769470a781cf43f53b1f1df3354c64779ae668efac8778ef3ccc67240ceb3bd123b63247c27deb33157155492f089504574088d4ea1ca08c797a4c9f4cc448ca62266f5888ad3168227ad32d490c65325043152e81a2a791eab518b19489450a39bd841df3347e9a9a9418acc49aa3b190abc8887538d34ddd64dd1976cf54309)))) (br 136 (br 85 (k 7 10 0x4cc9728d031037b8f7c394e2d73344ede28c6aa273314f03a79fc81a967b946ef01f5230333884a458e1db273dc9bc0c3cad689cccfe44d46bf123938971daa3a590145453d1e062a5195ac539da7944e669f) (br 79 (k 6 10 0x136ed0494f31547d4280b547691948e02c71322a52e2a57e246329d1da8aaaa26d5a2a58a246320fa62ccdeaf1) (br 91 (k 6 11 0x26621c599ca3221cbf8485f8c70be9d97bacd7294f2a106393aa13c8f18c84e8fa569e6129124618f532a65718e8d474fe3ddde3c4f78f866b1c69a74f197a641e38d3aa028a8759ea5f2953aa9) (br 73 (k 6 10 0xef2fc788f1a99aa8720217f4b8f92d2fdef5f266464d3a98509469111250a958e3dc8cc05aa10950a1ca517e914e9132668abd5e32f1ee3debea59a60eb458bf2f16a7f1d71f4b9013c57f47) (k 7 10 0x11276aa69ba049d132c70974899a315eaf109b639013b44f25e7f3bd1f4b9013b57f231373c6822325fa742ba04f1a988d29daa3dc62901a98c59ba0448932404eb0a631afd429d0a4a251950b54aa95a62a32455eaf19788098a4dc808865e811de25e46a857e9d23e77bc64687))))) (br 118 (br 96 (k 5 8 0x12d246928f19a92f96c04a08d22ad690f1508fd56d64f213eab20513311e25a95739) (br 120 (k 7 12 0x14112246d72b719a1fcbf4385fa1cd23d8bf17e932dea645527a0cec5588fae56f470aba9a823d8a363c8c8d8b92464e23693d4e6a1e4cd44e8e2643f2ec8c9e493c4e469f2128a9232671362843c8d159a92d1659890344d339ec251593913142cd14663ae44f93d556a69aa46332f) (br 132 (k 6 9 0x4bc49e5ebf0a7b293b9a8a744d3397c649da5f3713147d7e10e53cec9bcbcab509192d49e946ab48d04334a38f89718e6f14528a594ba1e5e282b915a505faa15f8a0ae4992442fe824ca853f23) (br 128 (k 7 11 0xb931c5c93221c7e1ecb21331b226b99689922463902918ca5c12e45a1ca35c93a28f1913f238da84439468989d31e5eb5091b1c9d44849e4aa11fa8992d92cc44b4c31f5cafc519425047793f194884fa5c5f9fd12ab) (k 7 11 0x96c4ca98a14fc8c13ab73c8a35592d5f89f2eebf50c9497941c49de938ad9ac541069d13a71a0844d7c75049b1ca3af8ea719889ca8c21ebe7ba5d0227c66a2a6f2ac83089a4ebe7ba5d2216e49c7e22ca3bbae47e94192a74ab2a6af8a0a1dde2de3e19a675dca74fc6d4319))))) (k 6 9 0x10923f191428f8f15d8424d7212124d87f5cafc8495599884a675992b342fc9f84a9f1380c8c788cd2e6423bcf18c8f11528cc7d338490929284972bf212b513321299c9d3f232665d98e4bc66032f)))) (br 91 (br 136 (br 84 (k 6 10 0x955443c65e17e755454e17f033c53b3313b1f20640d223c6662fdd71513a3c89d2ad9a534812ac81a4e99a757f0109193896a9e29682912d67612fa5d05d652cbf2ae66f7) (br 76 (k 7 15 0x8fe4c46869236968714e5d93a1fd333acd61fd333ac3fa66759c476a2a4e8f138a1c6b9e6732f078aecc24e83c696f58ac843b51578956950eb8ca5af70ed47e9612b40eaaed1ae86aec63c0478c7e5e47e4224d034cdeeb515620637aa94b48c3fa848d10e975d8c6c50d30f736a42972ad5e1d4a7529237ab4496a463d5a640ceb8c88fa1abb21a8f98c4a9e5e2cd) (br 104 (k 5 11 0x3dc254f53348663a3f4916a508468f74ba94a12cce44a9e41eea12555e3dd0152c6499a3f09) (br 80 (k 7 13 0x8ac95333b4768a72cd24b487d18948bb6b27913b1913b2ac15669a4a33250f3173086d2746a94a793e8690c64f9e499c65da47d15262aabb612ad0755d94a23e699c91d17e8b90e490879797e7b9a63247c5f8da4abb6123bc3bcc71fcec7689d40a1c76a031705fbb4f7279023dcda753cad41864a8b9da55672254878c8871d443bb612c5) (k 6 9 0x5396b391af1923f091da1253fb353a35c7690309569e42b4f23b476ab4b52aac58c8d32fd4912d66891ab6b229cb5a49e46291f5694566c66021569d1dab523e555daad3161291))))) (br 118 (br 104 (k 7 16 0x13b2332f1324a91909797c7b569324fbc4ab4889927d160f243ab45f899969f4954bae42ad2a4b4691e4558ea53c652223e55c94a991f99c6532cd1398a93986859b1caccce32a501eea139d8c418e7539d88fd1527818a112aab99abc8c89996919979374a97f1d) (br 120 (br 157 (k 7 12 0x173116219073314b60d339792547ecea4a4cb309b9fc8de5cc619a91aa831d04513cd4c998b33491f2fc488f24517e69a9834a445693a2b8d2b9a085fa3e796a8fc2e62a45549434d23d85fae571526826a9332677b5265e1eecb98c8fa5f8155413d22639e6a6730afb597624cf28d) (k 6 9 0x212ad0f246e12910733191ba695640d33b583fc6ebeb920629eb93363607f22cf2b5ae6674714b60d26a9931306afc7ca68f7afc9e06274872138324a8ad36672f)) (br 128 (k 5 7 0x11b4f55624eb95fd0449e768d8bf99c645067a5fa5f2d) (br 132 (k 7 13 0x20cab2621848b20699a7682bf097aa2b538a649790d4be6e10da088fa76979ce627921c95a593d52d56086d05174388fd04f34b10da0cf499cbe329112f22e1cd4d21e1a4ea374b5a9314cd591728d9573d13b2f8c91d56445d1d37ab33d11781cbe6e0d2ad2069706d39ad57ea1) (br 140 (k 6 9 0x3ecc52cc9993b3ac439573330d04638fb999c42553a22cad2949d308e33110e378f224d2e1cc972bd563f49341a442bd4b49e7625e7324cb3758b31575323e77ced478d898bbc9f45e66a1) (k 6 8 0x97becbf12f22b375f92522f157d9e4419253c88b0e29d5f8778793fa4557411154752e1de93a45565fcb41d50e3c87f23b2d3edee2c3154748ebf52e4bd1d5043fbec494f27ecdd3aa1)))))) (br 145 (k 6 9 0x20654c243cbc478c7c42479489422fccd3a85cafc4ce4a9e94d909e4fe344a135c048489d35c9b3c9a229478abd52bb) (k 7 12 0x3c480d25191a3092027bae45c89d84a562e5ee405192930922a8cd945ca13413ae0c34479ac901a4952405724943ee4b331e31547d0184d3454a7a40e02485ee4ac84c0e3f5f1194ea3e7ba0222af12930122a2b4ef99c651a4645788fab612f1398fb53cec7ba4247cb9286321231f456122071f455a31d04ac6552266a94253a4cc84dbd4e123092e499c660317)))) (br 106 (br 139 (br 128 (k 7 10 0x9ac245c9358493d484ab09b5c86bcd612875ad2c3888340d0e21c5ccf556123095fd04425125c90915557c4d32d317e5789b25c35abcde3bcbf132af558b9265094fc8c9a932276a50872ca2484a66aa242992e5ae25e9dd5535277458f93b27b1314ea0d154319) (k 7 11 0x2eca71153b44faed733125a5388727d764b4438a9285124ec0e3e3b49d29c4f8bb43b445dc7376976b913ea999c64265a23ad7653c844b4adcce3214f192f23b632895089f54c444b88fa1d6a29da612f8fa7497a66bb81853ccc9dc7dfa58486d4531097d463299245db09)) (br 145 (br 85 (k 6 10 0x2fcaf0fe57a7c254cd2fd8e1de953352e212992e55e4445fc24feed0d34c53314a57cf513358ef27c90a267f3c899a843f95a912e59a2071b23693a66c71227f2bd7f01) (br 79 (k 7 10 0x6bab4af078a123fa68b93a91942532ed29a4c8c72130344878c0cc72bd3b1f07f23e3f98c75af91315a59a25092e69a46c8d9d8794cc04549723ec5f91a631365c9d6be172973ecf12369a1e28d9d84d9e4fb25c4da3532bb) (k 7 10 0x17e19a898fc8cd1d5eed0b33f82668e1f9ad5e24e99a857f010fe2cec7899a387c4cdbd5ebb0c725d674a8f19e97f1f1471febe3c448c269a465094c8a5a5c4cabc2652e898f8a518c2b5022b51a2254b4d1d40faaf35a66026f))) (br 151 (br 79 (k 6 11 0x88911485432d0839988312e58d33418fd77142549328d75c640ff33213035688fc0d1357976f11034ccbb9392e44d8ebf0b354dd693a0622c7f2ee66fb) (br 67 (br 92 (k 5 8 0xfb93a3271262632067d8fb93a6a7f34c4ce424ce32ef) (k 7 13 0x4840034b276af965431120699a82286970115a57bc4688bf26aaf5085da268abc489c0469a6b1144935345013c85d95e8aa42f14cda41ee8f927545daa1888691e488a25e220699a82a5afc89bc603492d249d6a9088b2ecaf9982cd2e57b445695ea175c64789f64c50118c999fe6a3c4fb9385abc486b44afa6632455a709)) (k 7 11 0xd729cc72fc549723ecf18486995309408a91f675ae509a0877afcd33ec6bbc6b234c53becbf31d344aec6212b54e9663c5012e469c269a4b489ccc698f154da5192e469c27067512d1eea9af8535eea9a885abc484bec52a9284972bf939274cdde2d53312eeb222afb1e333b1d6898b5358b32d4f231ca74a9213c5ee99))) (br 142 (k 6 11 0x14f1ef1f3bc8c9314657284afc9083f9d87bc45193a9334717eaf8ea4ca7a3ee2a8f8752434d2668e17f1f2eca79da7c46511123097694d4dd2111254c45ee26e93d3cef22268d1c3de9e5fcee2aab) (br 136 (br 85 (k 6 10 0x4ad334dc539ee998f74cc4f8f1038a88cc9d33809ee8710399a7c81889a96516b28cc9e027bd7c167014564e284509e43fa24a97b84fa1c6393e9d99cec7b92b8189f2fc54abe6747) (k 7 9 0x16a84a445f9013dd6ad1137349333ae322ccf249c9744a845a8792255a49cf74cd42f129e14e4bd2e3e3ddde4cc2f0aeaf9c42babe9d13393a1d7e3ad131d6899d4a592e5fcee8e932664ce6e4051faf844b2a872075fa391f177333acef404454bb78a028d29e769f)) (br 157 (k 7 12 0x23e9724ebf15e778bb3dee6830bf3990733053a6a96c65255783ae327ed2e3e77acc4dd5e4cd7f130fb53cfe52cfb166f118e9ec663e778c750463a0431e678f2668995c84a275f08b99a4e875fa4c49d1b2374f3f87f31d7e46d277787bd4d134cc93a678f51c3ba1d5eab) (k 7 10 0x7557d4d0408fe9a4ccd47795e31d7e3bcaf1425cafc7e233751323d2fcde14e99d64994f92744c84c6ebe30659c6c84c0c2b3273ca328487f5cd4e82ab0f240c8cc4d0e2e4ea3c50146532237013c499c655747))))))) (br 85 (br 79 (br 145 (k 6 11 0xaba8ca586ba8cafabe0c4654621a229deafa58cd818978dd1c4d4c5465469394f25ca7a8c17b1e9631c6b90ea38dd6c3f55e08366d3cbf638fd51ccc21d46898a7c9c3cccd9a7f) (k 7 11 0xff13146898a3a08a344e3b1b0bf93853c0e2609d2ccce3fa9d5b8d85fd349d127c7d0452e6f1199d4ca59378192d19c44cea66a5c899fe361726725a8cabc519fe674722620288d1ca78197f2fe6717)) (br 95 (k 6 9 0x2223c91d849178ca841ee12ad1133c8af448a32be32d12828e8855045709b98cfa8d3c84da6f532351d44b04398fe2559a2555e13b63d2644914a0d3546b9) (br 119 (k 6 10 0x49527109a0a3a0754b8ff41a9a2f1b12a439ef2b0f752ea659cec59d4646d279e815d7293a5c5145ea3abe9723) (br 87 (k 6 11 0x93bc491c2428e46938998fd3b51c6741081d1d171792344e6e1fa3fb453b1d03fa663f1bd47669ee4ce26439ec2249d21de2334878089922643a25828d) (br 63 (k 6 10 0x2267bd4c44eae31e5628cc73dea6a095c669471d0878984466e990867966a3449d4e48d8f6f22684a4e4268245553504ae123130c53c888cdd32cd469092e56b44c89b463b4f) (k 7 11 0x54ca5c5c499dd0314181a9c45c41c8d9ac7113539ee4648c9371ba08c72268c9fa4da5c8ca3640cc7aba5653d948ca37412b82f2cc7bcde3a464c526c3dd3662d0435c91a067944d8a4d95c228c5598c79bc769e6f)))))) (br 73 (br 139 (k 6 11 0x8705cc2696bf1722d67288cb497aae08ee0e3e97d2c97d4dd62e49d898bf44667190eb4f9829885cd2e32fb) (br 151 (k 7 15 0xc118a93ab462a6a44e4eb918e40572509e32d10d62837a84835c8ad889534cdee31c63d2d270ad2cea6eb24f13afc6489889a5d4b2275f3a92724e8c9de3c4b929cc70cd8c3fa74a5ace7631c778643fa74b34c8f1a6859a5653b147f3bd0eb52965654958d539394b958a9c9e26444899d666bf24e49d39609a22672778843ae4438b34cbdc3de963de7293d7e32fb) (br 157 (k 7 11 0x264b94bcb42196646d2ef13ec8c946435d6344f17b9196394b16653c4c78bde366f2be4394e3ecfe55d333dd1b31cdf4f24e2ccc7a58d731c9778857d8f4b4f6321669729df71f1ee2e65a8cbbc31cf63dd27a0927a9933c78abd4484973354644b6c699bbcae24f5324f73297131ee4651dca8a0a3ab92ea5b63af8f728cc73786926693d050ebf) (k 5 7 0x11b475112362fe275f1725fa3a8891b1e313af9d4899f62e57f4d)))) (br 79 (br 139 (k 6 10 0x84c0d3322222ab9445432d1315c8c51f9136090112311469314450950c8c449a240d335c93380a2226e91ae612bf14b7e91a60a62fb1532132344e9644eae44d53758754466719) (br 145 (br 76 (k 5 7 0x2ccad2e4435e2848bb889f41a2b94e5e288cb493a1255e2701) (br 67 (k 6 11 0x9d1368fa1228d3949509a2903c5ae4469822bd276894b8987f0fead304f21368d5dbc42e4fa5fc341fe4e2fe062fe673727a53e964259b1b) (br 58 (k 7 12 0x89122cd34459aea38a7226ef13eca10ce63afeee1fc9117ec71fae4202af245125cb043f976304b9b68b94885dd2c5dc4c8fafeaf5f1015c84a19d014b4bf1fd3478901628af68877133c5a6e8d99c5fb1d7244d8383) (k 7 13 0x84a5c84b62672365087957d7978c0452d732d172bf172244fb1e483236a12fc7e1a27918e894692d404bf6085f83f9943f98f6d2447e176f10b3668851a404bf60dc4468ce3e8798086731d7e6914bb68c73292311af89691b80ae42507978867508c75f8fe9a63)))) (br 151 (k 7 11 0x3c43b62d3731c49cc7275d647c7f818eb24f0324f133ad7c5097e1fde240c93c4ebe58d3324e899ec78d4e8a3c431ceb1f94f5f0f11f94f4531844b4489841e0c899eeee44c7eb93ad34938afa2cbb899d6232fb2fe661e2ad30477b06afae60687101444a19689aa4f0311a93c4de2172eb8c8d124ef1266968b975c65f699) (br 163 (k 7 12 0xfb2fc3fbc489a362be6e46c8190346e26670a37d9febe3ecbf26af1a698c3c58a2ecaf2cda211257bc582226474dc791bc3fbec4aa84999134cccebf5c9d48d878c6d4646e063ecbf9991118af124a99afc2fe668dc66268714278857bc6ae26ef11e2fb3f90344d2e99) (k 6 9 0x4649e97f4126f110b98c94b4f45cafe823c489cde22752b646e3e46d4e1f71f2375b226a73ad7c5c88899d01789f62d279224b95fd347d8eb8ca3a4662299))))) (br 76 (br 139 (k 5 8 0x14ea115e8d20226eb548e1215a28c975c9c4a5a67378c9bc314ef22699c665e40486c651a87) (br 145 (k 7 11 0x51b1c1fc778ff533496f40c6bd2e5e3463a46a5c1fea2213379aa32af07f4b9de212511f5010fe7795f7734881a4e970c6af145a5a0699a4e330a5cad2e5797889a5c7893aaf46a1c2065164e971ae93b1e5e296978f9de4f493863a5a7a8729693c4c3eb355e7b) (k 7 10 0x10912f2d0c588a02b53ec44d1a9a8712764ef1089a5ca73888344d3a44e6e44d6719226a79332ce3e778fb3c48f95e77c64d21671f3bcf640519202f114689e6d1a10150cb447e2284893d2e02b53ecb795f3dd729b9593ed3386c648990322a92a36a24566a226af29e4e435358cbc65e87))) (br 139 (k 5 6 0xbf17f1d25a77cbc9ca328d27248e023be125e4639c499cde326f0a5a66458c9394651a87) (k 7 11 0x11f2fcef0e6ac9ec609a22747bcda348c8ee9690948d045392e77a9a12d888eb192025cc9c99bbe760fb86973270b584bbc9b8b5292a31df335c93386c650f2f0c7808d128632849391842ba5d722fcef21a2ed724349d2e48a28caf410919390d8ccbc4ea350e31c91284d118e5d9274ec874bae4f723)))))))))
set_option maxHeartbeats 0 in
private theorem tree3 : ClosedState 218 (0x2000000000000000000000800040020000000000000000000000000,0xa0020bf080000000000000000000000000) :=
 (br 124 (br 143 (br 141 (k 5 10 0x59a8e4245554d909eea5cc6a6b727c5d54ba996616663a5cbf498cd14a8d29d3f3b) (br 99 (k 6 9 0x91a945fa5e7b07dcee662ceab93b4c696712669c92d1767178939bed8e469f01797e4fd2e769316699866b144daee46b7) (br 92 (k 7 12 0x16f2d246fd224598e6c524245d3b7ea4c21c931fa9fa5a8c3f6462472d486c63b48916ec5a5abc5993bb18871ec7ea7e46bb1415ba76f717e3d8bd2952f1fb1743848bb4c514796899a89fd6e0fe5195ca8aae306978b4fc0c8b91714a5d9fbaf418b553d3115e4fcee967d8a52ee4733) (br 169 (k 6 12 0x2dc84a5c52e6653abc52e76f7213032662f47b97a464252652d335bbc44c8a728c28d9252abc81a5c3155e638b8a548cf62d4af212c90ad8c9367ea950e3dd262667f1ee42606972bd6e81) (k 7 10 0x13326723099c8e9e51d2f26723b1b34919235d9ee48e673115556844aee6292c243f69645c53a7e673b12392a6629723b685dc8e9e25e91d8c5b8bb91d3d9a1529f2dc4cd3e2456ecd26e6224b231632a3339ecbe1209f51d2c4fcce76f1))))) (br 79 (br 83 (k 5 7 0xc70bfa38bf49833d1d671b033cde2e0ff37a39511139b9fe5f0314745e6e7d8c745d5733) (br 128 (k 7 11 0x486fac7356469dd5c31e4631e7248e434b1236a8a12fd7253d570304be96838c88325f4b82846b564629f551e43fcec31eff1755ccc2fe2e14bafcc498a674f9188b17e671fc96a5e8e24a96b0428c49aeeae3d4873392e3fa36771b) (br 98 (br 70 (k 6 10 0x11b1418d9559ce0c8ea4298890d2d033293b22f23aba835126e3345798c92c4de2335138dd1c46d76125556728d98cbb519275b27281851c8d764dc9bce62733) (br 96 (k 5 8 0x3ec45c998c9f62a51791a5c898d64a90ea110a46d333f90eab) (br 122 (k 4 7 0x4b91d27a99c84cafb2b61351399aac8da66c9) (k 7 10 0xa5c4c3c537abc8c5592f789479bc0c63f06ada8f1b23622737508a17d93d4d437cdc43c6d92534bd0a6877891b267170ed4f70652eb63f667235588dd7c8e8978dd1c55937649f71726689cbc13251c28991fa89aacfa2ac995497f57e2f23d5894918a3a671337835d463398e657d89bc4c9521d42184af28c89bc451cdc51c6d9246c99c5c4cd5e334873fc8d5777)))) (br 93 (k 7 10 0x98c5c7ea6a23633232c6a598eadcbc52e2e44c5cc0e5e23298a34f59d83c51a60c6498ae647511821933125e9da46a15c91348c7ea43915ddaa4ec81890d3e972378cf46087113295225aa25cb324681a84fb5c8af26ab97887a8f523d541fd72a12329aacc4d5727abee374725e1173118ea12ae0fc0ca39190328d474bdf733) (k 7 13 0x89ae4226b92866a7f0e2156b92b50250bf48ba6c24e2eb711ba38ae2072344ca3c6cfe4980eb3140922b91367ea544c902ad26a7ea844b9114646c5bccd160f18ca8c5fa2eae06b24d231b133919268b0cd8c94b7ea8cce4cc99c8d8e48c529fb335791b48ca132446d3391aacff7715a3f53550b040feaf245424c8a1608876493111319669331373111bb6c4d5a8d))))) (br 151 (br 73 (k 6 9 0x89dbc4f5a62a2c79dd8c5fa8e56d8a111a8ced2b76a034b0d3538698ff095b8d320a6f1fd8f3323a99a76f7) (br 67 (k 7 10 0x14657d2c5b91144cff0316f330972be962dc7f81a67010a3a5cafa5a66c509ccf5a65450122f3d8181aea6d399a9c96a4252cfb9984c9cc5b98a81a282649ed71514ccb3132663f97f09242af7887f12ed50594bb24a55caec9aa428ca4af7) (k 7 13 0x26a8ca64bd1724cd8f01078972975eb14316de1a6af99839c0d335385d94ed52025d94ea531c5c4691d44e6a2d58a4b5338c913226f114ec71dab95e853a766306b5797653a645d94f0528a9b9ccb924699b1d4a4ed051da7bcdc57bc43b52eb9649ec2b6a23c5459e81ce073d4cd4e263512333d7b88ba3b032328bccdda48c91c0c91cce022545ea2e972849b98e5ca658ab7))) (br 95 (br 128 (k 6 9 0x48d17055c8dea46e764eece6b2368988bc6e77551175c890cd48bcf62646e76a124a45c55c8e0618f239692b48e4224c4d952ab09ba9ade3731) (k 7 12 0x5bb4c8bc0c4c67631cc9356461ab1748e7a24c49a2ec91260d5aba36878ba968ebb0a2c8d8e4ec84c8ec64ac96cec3f53596c8eae4ad1325628c939d92523446d453591cb491a6a5bc2415643cc646126972ee26fda59532dc29e6f1710e1fd572381bb48d92b226a7506a64754129d259d9132274716763e6b3b4994714298cad6ef7)) (br 63 (br 91 (k 6 9 0x4f64a1575390ccc486a71b10e3360221d772307ec85479987eae4f5101909ef538d9332aa3cc0431aee474f12128f2599a562ab012ee46af206207011ae43aee4626f03958950b980c85053de375f) (k 7 10 0x226f7166539ef1b059a5e374f1259b9f6af0d58083f52ebd265da2ec31d2f6f1016a8deaf3d8af076ae52ebd1da57b250f2310e3788da5d6fa3a4c21c978d95319ac79181ad8b2320218f23b79bc40e469da1d5e46d13236898f72b90f3b1da4848780c8e9e22640e7a236a37691380a5c8da9c1fab98d9312073789bdebeab)) (br 87 (br 91 (k 5 8 0x1333dc809ac9585598f553f64645c2834540aae66c518a398a96a9e2bb) (br 85 (k 7 10 0x1464333e3f51940ccc4ce326b06f91917ad8872b7173588767c1cc6f4a90e81043c5d42534873ed2a6b99b14958d3504699ad05998a59ad5b14faacce4622f339dc0453cde4ad0e29f33475214aea6f7) (k 7 9 0x629fb250bb9694b99c642ec66bb68e09b4cbb4de0bb52992813c50f23035a960248d471ad337684dd02c90e6a5266d55385388d5db5453976a51da62b24c61fa69a943166ec914552992732e41ae024cd4e5db550f17))) (br 55 (br 167 (k 7 11 0x21d2e46a39269731c40e2e31cb791a8e34cc7498ab156c72de66c51562ac936391725b2322e40e47472268da4d2e4cd6f01113227018d9371014f62eab8193b99a9c18e8dced2644c89cec5491b4ce3353558734cd6ef7) (k 6 11 0xb71134bc8c5ba464324648d132bc048b8b791844d2e5bc8c86c5040c97172da9cc8cd72ddda246972dd8b47055cada6638cd44d018da9c92851a4a89cec449420c75398c6d5654d6ef7)) (k 6 11 0x24c4d89b629da2025711b314ed8bdbc934b83360276c6c4f62f032773353aac698ab11b8b91681c048da06ed276bb4b889cedee870a9a4cd38d8fb34d4799846d2ec50cd63aee46b7)))))))) (br 100 (br 145 (br 143 (k 6 9 0x146af25e5f8a14c41fc253b4b9ec5d878cc4a7a76b92962cc252e18c78cec97c255e872961472f52e0626353ab8546ee1fc2478cc53b99a7c788f16294b40c3fccd3ab7) (br 98 (k 7 12 0x13d93927af863a78bb979fc5b903559093b42e64e7a92184dbc55d3cfe1ea87206b797a5c3f94b49c3f5eb3d3b52eef0ee48497c4cf64846b5b92144c44a8d5649c4de7693d8cb1a4efb113c1cbd0eaf1273f884bb52e518af2a292a8c51e5cc62acaba6693cdc4ce6290c6eaa21d2112290a8dfa49e264cc3190e572663b296849370d1463c50e90c6d769f) (br 118 (k 7 11 0x1fd2e28d7e50489b5449ef31d57aac2fd2f4b88297e3f27689d1c84a26752264bcee51cce41579ec1a47b234fe57d2b978bb1fc975f8b912327778869e26924e89a127b2355e8714286877aae6d176fd10335a449aa32a31279ea0a7fbc8a5a0735464998ff27209471e252e36bb11b49e62849febe9f) (k 7 11 0x12f16eef2769396e43afc3f9469f028cd6fb84a762247ed664eaf34e2e6de484fd868af7887a8fd466769f8d8fd2e4d529a96bc6a24653950486bd442a6afb16e52d3ef19e8a5274af2065f9ec57adc136871ee1a21e3626de23c60651a7e66bb)))) (br 151 (br 139 (k 6 11 0x34c54572519a626f51898c512715a9bac1d69f51ae647da61d71547ea74b0bdad6bba8829ea69d354b98a8b954e3f031462dd9f1b8818e69d9ea75d2cd327ade11a832fc4eb4c6f27c75add5f33) (br 130 (k 7 12 0x44cf74ad2e5fae46353d8693aa50ed4bbac27b0d2754a5c876a5cbf758fb2333b3ac99c4c769f699c9d5e7b266578fb3b53375adc4864e998ed4cdd69f09ec9e1a4e91914b27579192324ce434f13390c9c959f7315c8ed4cdd61a76f1d7274ce2687) (br 136 (k 7 13 0x10d2742fd3a86a4c75adc1eb7d46a5a103b79aaeb0fa898c584df489a138d4ea1a871de4b90d198f54690da990d4dc4ea1b534f90d498b70f65b92644ede3166e9d1eaf14370699078a5d5b6291d3adee3ad318fd7ca88f18aa3e3c66612677126ef29e99d4def3b08729442542914e88abd5e2bd) (br 106 (br 67 (k 7 12 0x53d4954d2b3dc89a066992b12584c0c69ccd13258ef3ac599de753dc75cad261d7214c48aa3f09a9d34909414d61298a2622b414b44e9774b75909232eb44cea40c24e96eb959317be0c418831ee731061bb58f7a9876c9c84bacf749d7ca585aa4cb393909455d6455ee3ec39d2ca99de753de673b) (k 7 10 0x13b091bc276a681073a9d7c2561212b09a9953af84e92f093af06750839996611a2d12e7539cec3dd4a5c9d649d333ac8ebdc398fe761e4b944c5392f0916e4bbacea0d67ba5ca74ca4ca98af172eb176539469a2e435abd322ed3322a8d29e769f)) (br 142 (k 7 12 0xbf25c89a9c8993a2fcf75c87bd2e1a9327a8fa7c29df62ee129282fd3b531eeb90f77dc352640ceb4f8afa969d1f6a593e52d270d4dc7f4d10659a263ad273dd2629d3e2cd1324c75a7c7e20cb324e759ee9324e75a7c5b3b0b52e52e1acf7579215389d0f74bae493a970d4993b0dcbb3456e2ed134fa648989154d3a454f79b87bd853148572bd) (k 7 11 0x54d0d24a8a85ec0d2b9888abdc7bd2d339d8932665a96499d2d3593ae45364e1d4f718a938b33a9ee870e6b79dabc4b527a0a622629d4de2a4d49d4dc27ebf538cbac4b5e2989274ce33131394d696a68a35e93221c49ce6b79d93147ca5c9c4eceb269771912f133a8eb47d2724f13af94b3ae5709)))))) (br 136 (br 139 (k 5 6 0x55abe66f504fc55334ebaca385fcc62a27e6703) (k 7 11 0x47c3acd652e6282ccc4ae2a26b2744dee262bf1ea9f998f7afaac7ba3e454f747c3dcd198ccea6b723e779335f92b15e7bc4c3d57f3355881c74f53ad6e1e262c4c758fe2ad5f334fd1c0f15dd1d1547e964551f9391505fd4e2a9d7582fd3aeb17ef1998ef1dea9d7c77d1c3155e54ddeab15e4b5de54e3e87266319de52d1fa9addef3b)) (br 139 (br 143 (k 6 11 0x76c24698eb99a06d514613ea362851a7d122669f5d851a7c9d9da27dd69749ae42734b04fd86973b5194b8184b16e4fcee6660cd313f3313eb95bd2634d3340ea69d27a76a3a4ce770d) (br 79 (k 7 10 0x226af11d4edf6a3146090d1f16bb89d5c899537697f8abac1765499c75a5d263b443b15471b1839893114ec512e7daeea2505392a69bcc62a226c55051929f31a3c0c1ac3e9b89d418c51148713a6755835aeca35f93b126bb13743a8c2ae27033aefe2ec41abddf33) (br 95 (k 6 8 0x11b109a5a06ed0a3a5a3626a6b26e98a9e07152064388e97286d2c1fb41c1c6d26bb152153989ce0655c3d682935d839a4c539bd4611a1aefa8aa1c539bd5f33) (br 87 (k 7 10 0x40ca30a33b87c518a375a073717640d4ed30d6831331adda4cc6b6294f26737434d5539bc81a2a768a362aac99a0a10642b714e3142ee13770a36297741348a72ec90c55aa354629429d2667ac351a87) (k 6 9 0x28e49a5c2a76f23b4723a55a1a934bb1469a36a71da3b5564987ac6c55c0d4e34d6e40c49c5452d7240d56c52dc698ed8d8a5c5606a737d3c28e34e7a936291b7685dade66ef))))) (br 130 (br 91 (k 4 6 0x99bac93919759ec4cdd69f16334d5e4d9d71d) (br 79 (k 5 9 0x46dda1fc9329e2a8f8eb99d4c8d95746e260ce57c4c98bae67471f62ecaf9988acccfb6094f3b) (k 7 12 0x4c4f11ef53172869e23c7121cca7a99ec8c89b29e62d5113af8de0a513226305a7af8b937d94d2226a9d7cf61d7316a8bf0fc7ba3f5f2366f8e8eb2e4898ef5c9a44c57275a26d51332949b989d689d4c4b94e5f9df1da3a4c4ce622fe263de3a3bc3f92739946bf22a7ba66afa983f946bf3bc8a9ee99abe76ab))) (br 142 (br 91 (k 7 11 0x243414f51f163a0a5b2b22a34e7b3718a8f8a77b94f24e3fafd560fe95127a0a72f71ef214c8eb4848fafc95a7a9cbdd7b531261fcaf3dcc6254f74c8bf5e857cad1b55d1c9e8c52e90346c9b23f271da4cbad2a4e4b2cc52747dee0a793bdc9892eed47d7f5f23617675cf475d9d2a46ceb5f8bf3bc39a0cb3a7246cbb98d8c5aa723af027ed4def3b) (br 85 (k 7 12 0x12a51b1489946ed23689bdc52c3f53e77c6d277689528d136292b49c93d3e2a29e7f3bc89a4ebf2bdef531572630317ef7898bf17eaf9584da7cbf8dd1c28cafa59153b636938779bc2fcefa9d7c579df3917e77cc5ef3b) (k 7 12 0x8dafc3f1314f43f94e257b8a74a88fa5d461ee911fcb3a8d7f5f1ee868262f7afd4cb33be366f08dd3d1f4b91f539de1fc973dd7f4717e89a7a62a3e47ca24551f11b62a3e63a68a3345134c88da4f1547d7a2276b2267b2369323646eae3f98c539f692d349b8a149636bd14626e9789a668e46c4b97675a5475afc7e982315eaa344e769f))) (br 157 (br 91 (k 6 12 0x731312c863399a452cf24acef7b97e29cf62cc4e9642ff1e2fcc67334d043acafa59ee2fcf73994f530eb46d7358d26999662ecaf2c93d3dcbf3994ed51d63dd5e8d) (br 85 (k 5 8 0x2fcaf0fe539ef5f15e3debe5ccb34cc7e46d331de8719d044cd4154d5e7b1de3f8998fd5ed5) (k 7 10 0x2cca344c9b9e23be362061a164a71de733d91b3c50d46d94519664cca3198eb2bd1a4ccb33dd045cd063be668991f3bc4c942af59b543bcbf6a8ef2fe82c78bf3bc608c5a09a47797ed5438bf3bcde28cbf1463f94e5fd4c8da1a46e8222697a99a475a268d0733dc794b94e5fb56be93))) (br 163 (k 5 8 0x13f1b15733266274975b93e4ac55ccd373124a1ab1f46d3eeb15e4c499c653f13) (k 7 12 0x81c9c989df334ac46e127590393826e3731257092072755d7c4f52598a4e4c49ec269a425273aebe11fa592a7ba44af3187f25d7a52d3d2f253d348da4f5f27a5f946bd4f8999334dcc44ce3695c247b97f2755d4c51a9a2fca344d7a28d134c8bf0fe5f95c84a266f1271471bbc909464829f0f72fe4e25ca389d7d5735))))))))) (br 130 (br 85 (br 79 (k 7 12 0xfe9988de0c51d6c8d9fc1fd7333919338b83fccc78a331ba3bb499a2e46d33a389710e4b95ea34493a276a3d3cef3fc5453e962767f9391949e3628c68941aaabc9d906519fe67011136389dd3cfea7) (br 95 (k 6 9 0x51d5c54e5654c8ea8e76f72a691c9c5198e1a35395a2f1b04555e5189ea60dea49a4609a291a771963898a4f5326289d1e5628c2a46b80abe2f33) (br 119 (k 5 6 0x698d352ea72b24e52d2776c8ca5a4e49e0224c8ed4def3b) (k 7 11 0x12316eb92a7131524d9016987bae682267013ddaa153013dcd2276f78e89d18eb70ee8b86b638c78a843a35da9722e9d8d349ea67694778a9cbe21c3dd423b5a24ed2380b3463a6c7696e2dd277bae4ff4f14123468a228c9edda44d3327695bc454e66fb8a89d9ac9d9fc48c9594aa0e7e974714120c893588d5dd41354fa31d2b50cce0253ca32573326695d4deeaf)))) (br 91 (br 84 (k 7 11 0xfd0d31cd261ed3b330e67da563ed239389f8d8959ec9f999fc09d1ba2c732d6f799859a4727203333fb347b9764ea94106375da022568348cfe465fa13b194450199abc1e62a25ef7293151419da5f338c88ad05174ce224ccb95145f91a4fc6e02eb) (br 92 (br 78 (k 6 11 0xaf0ea3eafc9087399c7c1749a1dc73318f21332c94c630feb323e7310cbc98c747d9da3c5911a7771ce667b1591452691a669f) (k 7 10 0xa0a5f33173418c72bc3da2e66ed15e2cd3345848e3ec71a6eb13f33808832cc6accdee750f6579662467b1aa438bab34b8b32bcc75092334d1d4c899c5499967014f9fc27cf20e6791987f4183fa65a617ead2643ca7d16346650fe7125627e3675d8ca5a3617dd78310a4cb4d2e93)) (br 76 (k 6 10 0x25ea54744ad33198eb266758ce5e434869e5554687918cbd3353f1119af104fc6dd628aaf3aca55692f2356b011063f8ea538f123e7346841ccd3e2472f27d5e4bd4a3be3ad1) (k 7 12 0x19a59048e62ad4d853ab59a7914e788d72960216b01202599c87bcc4a294b4913e27d5a6ad64f1272acc04f224661214730932f899cc51d4d9ae5151d23a495790c2f48ead52659d844b93357d1e32a109f3c84a942af1337ba023b4f7309453a87353a9632d1)))) (br 94 (br 79 (k 7 12 0x5d8ed4dcca6a98e31e22a1222a92364c4a14658ec115224d1a5f866d7ca95088f91350d7ca93281fcd2a12658e117268ce892a53a26689265ab011421fc31d263b4ff1507963a4f1f10628942c887f276ef3398915909811da6311230a943fc4e02b90ed5084cc9ca9899134d8932367f1264e9e499c4d72f1) (br 73 (k 7 12 0xef2fc20c973f9de5f94b1db638fd7c405720f6b926de26f1e25c8b918353229aa8711f5c8f11de5fae6a644cd7202b96a91f3bcbf3d89b35d1a4663b4705f1f5d617dae35d134389d528611d67ba663acf74cc17912423f9d63b58e3f1da44de21f51f44e02595ccbc4e89ca67314857235cb90779e57245a0890ae440519485724597a3a4051b17) (br 67 (k 7 12 0x3b543112e451c044e97628d333fbc44cea6a0b043d9aaa704ea862213544a751b8098278a344e876ae4f11e29d2035317f7734899ae4f13d8f11429d46c8c3ad195091b608d546e02274895cc5c3541fd3a6aa260213b491ab011471950982285137889d1fd732f) (k 6 11 0x1da25d1228d4e1164b88b25d122d5333fc04273013c49ca3365147773493397bb6466f09b29602c39f62fe660dea3d4c63dddda18e1069d44c044ea844eaa42859af108fa5d3a3fae65e7b)))) (br 106 (br 79 (k 6 11 0x2ce8e88947445122a53a2a4a0ae52715132548a97e9f71f04bbf572549e2bb1322ed52a7089ab4f2274ad44899a46af4c933484939fd7301) (br 73 (k 6 9 0x14f47c7797e3bcbf13e3c7ba022e63f5f23e4d8bb2c8e653a1c3dd4f378fe166b929cd78f933779132e57f471ae75893cc48ac8501465732f) (k 7 13 0x1011528d246992022848911a68aa4995384d91a4cc06466f23e15f33809335d9ec77a9e1a3492e51916689d6477a668e344b92e88fbc489c0453c650234499a862214319202890af80a645dae62e11378a24991a240480dacdea388988d2468943191a68cae65e87))) (br 79 (br 92 (k 7 14 0x12d3f56349c93bed1346c97a0254e62eb0a1808bf20ca19893578935136f109d9ac0420d6722c75284d22f27b40cc4a391ba9d0756251239388fa4e5dcc5fa247272471b3f85152732c8d8e4bc93c048ba5f31758fc4cd139788da8cb344e8e4cd1f20cb344ea6232809944d4ca07f98a2c475718e3f9767b91ddc98851e827120498a255a14c632ec9352953143353bceac1) (k 7 9 0xf2899431111b449330124e4dbc44c8998fef150b349993215a599f478a1e26464890fe93a655e18f192254ad1236a3a2e2b67251d1710f6920286ce4f20d2f12d29ca051225a88b44a11d70d40532c1)) (br 73 (br 151 (k 5 6 0x60bac4ec4c8698e4ea9452ca2cce6a227319394149c5f9d499bde32b9) (k 7 13 0xc12daaba575f16a256b9399826f1de3bcde7b00fca8ba8985d39982344f11ccc1378ef2265117e77a04a79dfa72c230481444ba89d7c3beb21825d44cd26f228ef23e6f3dd4c689823bc39c6573410c1ac902a094f3bea63bc5f9df41c78f12d4d1306be30460d95411a2609a4de8d1822fc5d44c4d9fa779144e4e24ea36a717)) (br 76 (k 7 10 0x12f15e8d2321acd24694b4cc998cc449013f9a457a36466f1d6388b98ca4e779394646348c2be477724e779158ccbcd24e5191a26098c809e39b13a8691378cbc4b89d1955f2316a5d90d57c5d1a872ca24ef1404568fe939df1124e7da668995375c665e12e63cbd1f3bc4d9de4bc8793abe467b) (k 6 8 0x2fcaf4bc60a341acd24651a1ac35ddc95a352f919bc3ba5a0a34cd7319978449cc9d46a1c10d8ca84d124eb99785dae6467b)))))))) tree2)))
set_option maxHeartbeats 0 in
private theorem tree4 : ClosedState 218 (0x2000000000000000000000200040020000000000000000000000000,0xa8020bf080000000000000000000000000) :=
 (br 139 (br 79 (br 83 (br 85 (k 6 10 0x27b573686d7eb049d22a6698291092c542fb273da7919bf9154cc7ee4c4e9225f27848cc64e5b12220491608f912719b06fe102c124e91a799c6295ad3) (br 71 (k 5 8 0x18c430a55e8f93ad1b19060cf6268f860a25d216ceb8cc144595218d82fb) (k 7 11 0x8a8637c8916093c6199c34c23278c9202ed458bf17ca53acd61226b2ae2449e9b1f21f6f9225928ba2831533458d64f186679ba041f2d33ecc922a6084f7c9943a592573184396c6498c32492489362db4ea6202314fb328bf2b96d871b1ae35cbe439225354a1332faa4e92443b51f3692299b266220a64d5c64ccc64a462a3edd69d))) (br 93 (br 143 (k 6 10 0x38c65010eb8ca023268a07d98b26a6811920c95f8ce89318d6324f943ae45b92e1acce3250e9d16b48df2213235e96e8f) (k 7 11 0x2fd27262f50a2aa7234d93375c647ca8213b31699572639327b539187cafcd30c95cc8e4a325ea4c4ab96f5fea7238cd3c1f2bf9285f90c57a5e33431a62fd9b198c90ee5fbe45fa3c4c5929d12e263575fae45fb549625b5f2fc5ca5ea713143c992e4bd47758a7a86f922b31406ee226a511eeb2bcde1aa46cd5b49b4fd10ea32a6a3bad0a14f98b25194066afb)) (br 143 (br 78 (k 6 9 0xeb92a2a82ba4619452af4f919d719282419925f8eb4bc245ea122f5d22fc975c8bf64cc434eae23483578ce3f52f01) (k 7 13 0x2f4c9074aa561388bf5090948b544ddf2232af64986810a325d86137315e8830e29ba5df2122f94c592b909e28c5b1b90e2f4ce8f05ea8d1e5c89729f236a83ed199ab0cbd23247972f9448bf2bcf915ec32f4d70111db08c19c8912c2a1849354e60216e8f14555e6a5bae662ed28a848c951537408711225192ec95c866a851ec5)) (br 153 (k 7 9 0x26e1288893afe62ed0ab325ea2ac98b26261569bbe466937b7cc44f6fe9bc8e32c51114c6267a8d71119bc8c6bbac648c9b78b0d5d7f318ca745dcc1159aaa7a50e8af98c89edfe462ae93d54abc4d7f01) (br 163 (k 7 10 0x15ee91d298bec98bd47a9d29d29e939159a89abecd3988b49fb4f4e4356d27e9473d4c647011f29887c8f9b7a3b3189898bec98c8e02ed2ae2e8f9668af0912da5dd24a84ad143e5d24abf4c1a8689d5c7d92dc986f9192ea32b8e90912d92a51a5c44e6f930d89752c17d164b95e6f0c98acd4d6c5) (br 53 (k 7 13 0xa94d49aa744d537918c9989317c8f99e8a32462ac5051a629aa34a126b735fe4614abd3e6321bd4b7dc043a66a1c4f54dd522a53a48c9bbe53d19315629254c52326a91d2c52e6a8ca47572ae4b9f72f808f926f1349491c05db8309bdbd3d9189baa2a950c2add3350e2489d69d122c58a8f944c7cc95db97) (k 7 10 0x227354c53726f2f1f33d14b91898a75a701125acaaebf86b9b491a7862a466f152229889b22e2680bb49893161851cc57a4c5f2246f99e87db0c3eca398af498a5ef9808bfd5c4c66a3ecc962a8ceb8a89ac251126f311378893753e632540498bedda2f49bbe4285f25ecf43569e4d66e28d5762898b253b151728d91b5e8fb6189d6ac070657))))))) (br 91 (br 143 (k 7 12 0x80c8c48be4a8a724f55520a5ed86822fd572444896aa51225aa5e9a29cc57c8abd0426eaf3991c24a9986406125284da74c591d144b8314a747d4c40923292e5f227ab0ae4d18ac745052f59e6e10e4dd06ae55e8e13661d5e464bed65443165a5eea25bc97aea443a501aead45f9a6c495d91866cf63357232a6a5e92d16a61375323cb9274abafcb7cde6731) (br 151 (k 6 9 0x1169d0af9bb147da4a51527a194141662f728680ccc4785f439869382fa1d27319161ea4f3dd2739a9c5799268a023ae4abb) (br 95 (k 6 10 0x5152d49527141a1aa73129a50e2a54e627515398a74404ea4c491c642f6ff014eccc3e51d62ce6474f94d98652d337b8871532351d98a6cc3ab8998c336cc64ea7) (br 87 (k 6 9 0x3b67b4b22a768c362cdc203234553a26ee926e1b62d1c9b9374e8f92763221e03330be3d501b39f68ca4aa1bdc11f537d880cf43aea725b3a86bb) (k 7 14 0x3abdc35df23e64675b146b9d6bb1231ee539ea80cf43dca7a5c9441956274bb91cc6ce18a7690c4151998a9c51d5398bdee63dd4714f4b7d81cd3a4329c18d4e266a7a09aa4f9b9331334e8f94cd8a7690c4da464b9d6bbaf83a666c523a3a51a9d28e406662f0e650c8cd4c9eaba4ea70f93564626ea6bb10639a4e4dbdefe8f))))) (br 85 (br 83 (k 7 12 0x314570af410c598a4af92268cc7411a5bab88921c91278914b9010f954e333dbf882a5e8e2345b11a6d192913397c378489ac7707931a6c9e18c3c90a9b1338c868a749123ac14dd5c53e324dbdc50d4d528c398c9cb626719122fd1024890a9b1368cbdc60c9ce6bf061b04ce3e448b0c9e1867bc64245825a98c5aa343e6329bb169e0f98c9192fd3d27122278334bb0efe8f) (br 123 (br 71 (k 7 9 0xa0830d06e6b5d3c998da4887cc64c5278f544c8751947091429059ad3d5f93147b79474cefe579339384520c549bc7c91a5b18226d22671eaa08f98c8f5a595e9e4311326d53bf87a9d424552333e69e97) (k 7 12 0x31448aa49b4bd3c2637710ce62671920c4ea6c9e234a5a66219cc9b29e832b8a7c6444d464cce6a901546e76d2d33bb84e9b3793309d933bafca99135f94b51cee404f50d713496ce4944d98a8ccb49c982a6a2b3549e9eaf)) (k 7 13 0xed18af91231513a6293726f4f1b8c522b9f17b29b239b9235ee9e53ea75d1154ea0223d8ac32b89bc8d1524693a6a4a535a5c04455867cb14d76f0e93052362891b0e021ea918ad1ca08f59e882a9a809daa51dac11eb15a191913af59b844d34314ce2f8c51db0448be62733057aa48d2762a769311094c5d21469bc8c66cc63210f3189a7446bb448d1961d27bf94b89c0666bf))) (br 67 (br 87 (k 7 13 0x2255113788c64d33f44051a1f2d32028d4cbb44e83ea75fa939376988a98cd31ee4e95e824dcb90c69d3487e9a6812e5f234e5e2244488925caf291cc245d250a751ac928a849091a6351b7262ec4e2ec7c901a6e4c4263e80a337752a2a4651f4b846a75d6d517e224ca4b8bf3190129c7d97e4b9c4609d6638c9239389d7e84e98c8f9cd1ac3) (br 95 (k 7 11 0x7322ca9aec5d937bb901246ed2ef3e370bbc7e323d5fa29c5f4d9a629d161f2a5325775706aa95764c51399846b2439af4c353c9c8093712cd646489bf48d0832b889bf4962da6e3e3e493a12d514a4eb257697) (k 7 11 0x274bbb7a3c5d8bb37d3c2edaa09e9b5e8a35bc4f61c7c2352e4d5464d86ac4c469374f378f5495310d5a7cd498c9e5e44d2f16a5c84b5ed3c146fba7e4d1e30c63139334c3a7a628d28a30e6319266a5a6e3ef72969b8d311a54df26f26e8fa78f70332357a61937235933549c5db4e5e4648a8c9139d74b3ec18d5327cde3ea7))) (br 97 (br 87 (k 7 9 0x246751529912335a046294e315120cea31cd3ac91f2918893488aa46a93a86a9dc4a9127323d4abf2021cd3a0ee8162ad43191614ea3338a7246c53b8749159aa3e8939a347ba3e3dd162d453bf4e697) (br 95 (k 7 9 0x479ad3311e1025b1cd2f1f23e9984bc7c51937334488d23c8b35c048a8d623c978f923454271364795e669d2a6999532677f359333b91529f3145889a374f23e42d4d4b4b82fe2d1b14b3195d36f709e3188d204d646c813b93513d273986494a5b0fd2b9cd2ea7) (k 6 8 0x6d18aa32d47d9539e95398cbca9c7c1ce3e1ea4e92362ad51ed712e4dcfb0e64da5e3e1cc39c1413cee398734bbee5e29e8f8e69741460bed1ea7))) (br 55 (br 100 (k 7 12 0x1ea8135473226928f7a78f72f9098f8b4a5c28e3eeb1da7bbe473a28f76a8ed102c59b9473dc89a4b6728e99a863165e7718b37112528e94bdd660c7e52af0a32bdda26d7610af52448b20c998f546652af7bafc4d889578c1089579373732818e267d0be9113324b450c7377cabc08ea63e4c69b4089b8d8f74bc489eebf09b44abce6a7) (br 94 (k 7 10 0xf5119334f5a793689a3c415362ec1f0bb0fdbc2ed425299d1ed72663585f26675ab9331064dc7d123e5da2a4a323c9b7bafc4681cd13311aec13ac5f8d74a51ea28739be6c6635c4bdf68c97f290737cd16d6136230be758814da8c7b92e2fd365dc978c9cea6a7) (k 7 10 0xbf2bd154042fd028daec5f91963c8a2349b2d88123ce2f7136399a634ed61825aa04699cc8f31a9c5698247e121a646ca5396887da9e021a62366eaf30618afb414d3a98d331a9d32ed12e15280aedae4950934438c0496a0af70d1a6866c64e2bb578f915f232268d083448e9405ee5da957ed5))) (br 100 (k 7 10 0x12511a40b141de6e5291f4164628e2a9d2ec07e9650d1f41bdc0173734d5e1ac9b8fa9ca7a867d853cc5da2ec6094aa7948f517653a947aa362a4b53514f5844196485a9cc5ee2bca702ba26ae9b20e3ebf) (k 7 12 0x48d3a47e6eaf20a7da9c4795e08328caf1f40420d7240aed7e28a50e52bf7b8fb0d6bf34d4e23e80abc40498a031f2b8eebf1a65fa022fe3e7da9ddaa508f6b8b53ac2763e80c8c918ed48d4269a644056a3dd423dc9d2ed06a52022ece29b8e94ea355e4244dbe45d8af8fc8c6695e8d136478831b82249d8f9764d5ee810be57906479acae3dcbb3ba957ed5)))))))) (br 151 (br 123 (br 91 (k 6 11 0x253312632712998c6ca2a631f4544354a8ab5498be41f31ba2a4e1732b157a5c7d1598c14b9943495316893156c441f2b98fa1a3e64a496e60f932bc67a2630595894b25eb1d) (k 7 10 0x47ccd3d488915444ff511053e511669eb3510535572669eaef1aa3b4d58d8526e7774c6232726a66a3a93856cc511344f95291f21b31095c355f1d49c3ee52f56489ea4b1d5e9ec31478c9e1a8a886a5d156a84696ac111f5265298b24a692998bc63a1e3730af5ad2c649255acdc86a5e221a28ebec94c7c475de5494d4f64f0d2de324b93e89aa227f54cc60ac3)) (br 91 (br 83 (k 7 10 0x49c406631b2631f4543b95a5fa022fe3f090f161859ca4bd64c74424e63343dc250e1929d1153faa586294b34c64f0519a489862d4f6369012036920331529271a67f598929b4c69fc914ce2b110a5236479e2cd236f52f84cac66f11e5f8dc849d27a93c3366e6997e7f3988aa3ecd0ad2fe3e2b64b090c98abd50ef9) (br 93 (k 7 13 0x4ba4625d8d270f62744f93b8b2f8d31325fb192393b342b58b2f92b2b477b1a4ea50ad4c8993a54a07641d9c3f8b54bc7c8f1de128708e9548fd352e529f251e462568fc8cf924884a3af918d69c54318bf233f9114552722268c74919d264a227cd14da3ed2320e66af082aa4c90de7dd84ee45482c267a3549d5683318e56eb) (br 98 (k 5 8 0x791931d23aa69d6598c93c662ed29a5e85aa5e522d532f90424ff2b4a99b11) (br 78 (br 153 (k 5 7 0x474a512588a3aeb15720a7f5fc5421d5a203551868f295162b4f723) (k 7 11 0x3ae2ad5203112224c52576874bac749b464a462a116bf48e0211b3b97eed236d5444af6f0fb59911759312cc8ebec88c95da46cd524711808f52fc6195a7a90c828e921d84284c99ba4682c2480a162a7f056cc61a1e31d46c98c465246d118090532464d64bd8ad1c53523a28186975f95b4d20b1515b2384825d7e56bb43c67a568c31cd7f0598817cac650734bafe3b1f)) (br 118 (br 63 (k 6 9 0x84a3af90b55093f310d16997f151f6eb0fb5c95a4f942b3109212a6eac6197347868791e2872fe0246d1d7d882b12b6cc4506563555a5fc251d30e3e97) (k 7 13 0x494809de5251d17887470e669ade2d4bbb4eae1012fd7331186438daa28ad48c251d4b8b55155f1f29a495d64f5f24962b3324a8083ba7caf11d4b8bc579de8090e8e097c2acc84d35150f14bcc63e45468a96667524a868d1cfaba98a363ac5292f29534bda3851572971cca2abe3e22c64abe6657)) (k 6 9 0x33448943a0bd51d11fa09093ae6ed51377493792c44a08e9a8a23230de27b094c63e27b094c5d30516615b094b91b7c8bf88897086c8c5fcb6eeb0c44eb01)))))) (br 87 (br 147 (k 6 9 0x84d349d202a510d9190110a84c354a8710191909a6a7c599234fb542593e1dc893d4f61da871da99a7e9a3d4a4c3646c916a6090d494fbbb8a751d6354d33a68a4bb4c53ec99c0646c3) (k 7 12 0x53cd4d37c852a2b7725daa23476a2b3564a1c5dd0e9b92e4d54ec301ace94ca52c93d8769f2994f87c9ec35a7c1f2ad4f8eb48d86479b87690921241345927b0c90de8a1ad2275a7c3a501afa6a3ac915498ac34b8a69122a5a295b245453582b0d4e0b35097ed50b3a2a1275b24305da44df264874a02d51d6f9a8a34829014e5da455016a8632c6cd26f131aaeb7ccd50f1f)) (br 95 (br 97 (k 7 10 0x358fe1fd57809dc48cfe4d56a274489fd5a22d3e8707351915548549cc2a4ea20a38aa425a8ea27f8fa5c2470165cfe24701b792399c9c82af60814baa4a691d988889929d8a9fea23251d444649d3059a882cc476d364ea7) (br 79 (k 7 11 0x15d370c6a707c0dd4e9bdbc22b83358eb5d8eb8f8457066b15f2bb16bb28a759464252d28745c5c7eee3b476c7e6e970bb9185c9d44051a69a1c699debd76877113bba2a876a9010ed4bc7c22d0ebb0639a913549a6a77c85da5c999dc69a1c868d389a9e0b571da35882b244c501abbb576086cc6aea2bb54e222eb54c405165dc8e6727) (k 7 12 0x1574dc778d169853964854264e2ec5d98c224e68d14e2e576d37c884ab4a13e444d43151a62035749d76a524e1f27f84a5daa0ff0147c8a9118088917c9776a841da973f912ad20276a940feb976a0a3a6229d0f93f9119aa4ea75e8ef2ec5da9444dda8fa2aa108d1fe6a0677793a9d9287))) (br 119 (br 67 (k 6 10 0x2748aa031113a88b0cc91e24e8b380868bae2ad528e8fa46424f615c8fcdf3e2c69b945b3c7d332781749184c7d2e344c93348da2a91ae4b5a9e416ce2ce6f093f886d1c91cce4eed) (k 7 10 0x166d507f47d2ebd09752888c9c7f0e62ee4e975e897649ec4551f3f88f939113b50105abb54a8f111a3a8ceec31d6476ae20b573b83f92c454fe8f8eec311162a2a30c578f8de6e444c9202d510957cbd41572ed4b8809fc9eaec76b4e5ea9a82d1c91cce4e9f)) (k 5 8 0x64c4c7326aa5082c4ccd9aa1c3260a2b4649f50150dda3ec55e27377ca7c0c954d4474cd60ac3)))))) (br 145 (br 147 (br 95 (k 6 9 0x116b713d6ac044353eed10e435da1ab01b79ac3250e18c9bead6e21a877685bb56027f0c9438c94f8e9564bd5b88355886a1c7da7dda14faec4603330a5648fb4ccd53b53ebb) (br 87 (k 5 8 0x414566670928a41667392aab39339b93726f3319b8d218cd2ca13111291ab594aa7a4660afd) (k 7 12 0x16f1875310f47087618f14fccc4f4cd6ac0464b14999394c60a669359ebb48893e2ec2f6029f6a89eb567f51d3361b5c08680dbc1d282dfe329eccd3a629671f6b3dbc889ab7f5d8b99dcf54f45da023a5853b905569ea202859ed7c9b8e91d3853b905569ea9edbcfe19b192b53d40474b144cd9fbfaed3eb7))) (br 143 (br 91 (k 6 11 0xcd0bf7c8d7257094762a7f02fd230919af11aee96a951212a11333f5724cdd3313c60a2fc9b64a746690935dd22633d335f2649455d4fd21298d3498a675782aec3a592254e9335f2c5) (br 107 (k 7 11 0xfb5705aa5cb3448cd8093d3a5764153d176e93d899a128921278a74a7c053ed511a2cd323d84d92e3db54b95e837d5d39528a5a9f8b1574498b374fbe451a3a469532af4b4f435512e94b898d5e0ac3) (br 95 (k 7 12 0x6aa9475936bd28a2baa611f830dc4e88e9e75931415369f0ed1369ab264a1519a87f9893b4f123457e89b1d698bf6ce192488917c99c619fc34592bbaba1c64841d5d7a55c87157258867f618fd262a9d5d3e9704db0c9f0eb5e93e6715d7ca1e4a54461abb6715184a8b5f07f618ce3249143dbe9a07699d369f0fe4bb0c274ed338c34b8c33fa1eaf37) (k 7 10 0x26d8309f4d99c3d98630cfe4c53f37131515da122891869d64a1c9b8c9989d659e3a9728a5152a51546514a2ca69a0caa37e8a2ce476bf4ce33430e7a4269a9c91c519d64168a679b84fbb4f90754f986951457ec152e26a7ebb47ebe4a7a0aa5b250eaf)))) (br 107 (br 167 (k 6 9 0x62a029f05dc450e11f114faf44f474d445ad05768081e4ff1515f014fb5422b414d48dcf5ab3f837a5c809518a9fe8e3543c91ef12d666c3) (k 7 12 0x9c8d6c1a676726626d6a15ebb8288dc457a2bc9995f533c5f21768f0867f101505322bd6a7d9ec57d762be026f13328299d66029f6a874a7a1367f28d1f7f23b5f088d9c753fbbd874717a425aa3ee8e998bd1334fb54c34491513f332ae8ac153a49466c458b37)) (br 119 (br 163 (k 6 10 0x1f7454e4a2d743a6326a8cd8e8872de0b330b553c5bbaca7cc623011398294f5d468d3475ce5aa53cab3ad1d88c54296c38889564b144154b889452ca61cc69a4c672ed) (k 7 11 0x17713d5bdbc5651d4e98b3307f769831fccbe1d2f4f0f6c18a7bb58308ad2edec19ac4569e7f1933343852c33a6d3a62ccd6f6704e632c90b7cc69a9cc16663ad4f415118a98a2234520a669115fcc5db37)) (k 7 10 0xd52b64b5110f5722cab935546dec31d23a4a99872564830cae5bc65aa42461a24a588ccc425d292909c186b424871467595ede99821eae10f57c19ac34d0e5b8eb2bdbc888b6d5e33334e864d44d343475a12222a961ba4f53fc5426cd31a74d4461a4344dc464aed))))) (br 79 (br 143 (br 124 (k 6 9 0x4cd3712e6bd7d6b0a698a5dc2478c76be177094c48491f4d17f1db5adcd388fb0851aae5716e8f78a3650466d8c7ec4c53cc66f47) (br 142 (k 6 8 0x84abe4cbb44ba4e44d0553b248c9aa3c5da41593471059e8cd41696454975fadc2fe1244d0564982c3) (k 7 11 0x6497b31202c3127b58c96185c9d55f1934d092cc5155ca12bda9d046492d34e024c5e34723259a9a4c460cd499d04a09835f619410c97493d84d344d55178a8261632c114e14699c266e09d53c26af1513a3eca79a98642455d7eb97684eafc4ea9d9331a983ed4fa8a92a0ba43b582f11154c94f19192baa921936178cc68f05))) (br 147 (k 7 11 0x1335ac99d7cb0a665dd1c51dd240492ccd7f35267091539894e0e94656f47267535dc14335053168e4648cb350515353976bf99853b0c5dd7c78d1e7b1d086c16a6a383594e99abe29d33bbb0c8e91d42a6b535f84d666c122284d355e2b4bf15a5f8ad2feee43202854256eed) (k 7 11 0x31451a3b3511161cc48aa221e37f8ec6c354f18ca3a88ccc41539a3861c7478c46674f1daab85dbb6be13a51e2b0502dd7f5357eae1bd5f3ee8f1d99bbc287478c8286378cd1d4e28696a67478a828e8f1582889b15158884c68f15098d1e2b111098aa3652e22ed779113b488ccd5f1da3b54e1371199d4d7f37))) (br 91 (br 163 (br 143 (k 7 11 0x172629e331a59319e8f166bb46b94da28b35364e4dd651e28d14babd06630514dcf8fb57ece53515a59193c59a262bb1f69d1a6a5a9e0b1d14e29ccdb1876a5c9cbec9ccdd4b988a5ca43fa6478b3453c163af9) (k 7 10 0x1154cd1b11b82a224451523b33bfa3c8887f4ce3b5f22a3158f95a66af055905c7abe5623a4ad19529f2af23b5f99bdc3ec97222a6accebaf9052bf112368e92b88d341552cac37f88cc51e21aa1a574d57c9c4c6323ad2d52e221d6949ab058a8aeca4c522aed9b88ac147dc7666ef)) (br 169 (br 124 (k 7 11 0x8ca9d7f371e296a6e3c51925a9bd8dae3354b19a9b0817d87b25caf1fde33d8488ccb45eccc8ccf63a3dcbf17e2fcc74d0c5a5a6e2eca78c84aab4a9288f12d4538febf31ca42b4b53354e2b4a55da1c6687f9e8a75faf6631f) (k 7 11 0x2131f2d297176a53ac9bc547ba6e939152134d0f731909a68cd5ecc63e3dc4357f3749c515a229484a5e9a3c4c905ea5d7eb929278b46631f94bb459ccd2fe6616798ccdee2fe4e1a2ed0bf64d342665a8484cb4683152522e5862f593318fc74286bf2636115e4c498d9d435f96509938a717e76cce6f11)) (br 181 (br 143 (br 142 (k 6 10 0x4cd4359d4b266abacea5974262b94e94e330f99ea563e632f71727c8a0c1656173051f2f19e931132f98c8a72e4ed68a54788f98cb3425e6229df2bf) (k 7 11 0x13d2fd271615c9e3310ed2ee122f662212d5a6be42edf22ae95a670949c1a29ebc6af31a089e99274a623a6c29d212d54369b0507f7c94b6b8b35349e97662be61250c82acc5f9f676d364e09ec152e14ef925d7f5713a7c95776d2e6329)) (k 6 11 0x1158295757e3b3308ea94f999bdc2ee1a8c909768a1a6650edeafa3cbf262758f729d7e57c647697709828eb1d647d7c4ad7fa6abc29d4a75afe3b27)) (br 175 (br 143 (k 7 10 0x5d8d176ca4464c2769765053b0520a76c7449e0a30e3a13b051ef1dbbacc2961235468b0c84d05da3a4a0a7b098287b97ec93463b4d0c3948c35b5ae5553d4a54d31499aee120c5429db291daf11da62ae63af9) (k 7 10 0xbb064ca5772b11da6842c75d7330eb15ede3f9119998a4ccbf76cdc3d68623aa53e666f720a8e9334ae224cd7e1117b8c3bb9fd665bc95aecf723a4ae224dd2b52cce9a444b9dbcbb1112227b30d1e5fccdd727)) (k 6 10 0x3bc13358cff1504e9fe4aed5f876dbddf371114a57e57c9c74a624ddf255cabbb499be6820bfab8b59bd8c416ce5fcae531f))))) (br 85 (br 119 (k 7 10 0x115495db370953dcae2627f3dd0e3b6ef2708ed3dee1fc8c861cc622f79b8948af6f105989fc2d58221a7559e9a414ed98bde4f532521db37b7888cddef5f23213661cc6224447bc747b9053b50f159591d20a5f27a474b0c45ee3de0a751457ba864f47) (br 123 (br 175 (k 7 12 0x76a6c3e6269725acb85e1f2a6cd52da7929a3892a26f94466e1dac11f74d226f9998495dac10c98ea234d93abc7491d4454a22693bb58246c8ca27377cafc44cea4448ea14eda6889bb56626f1b266103299bc4df27f) (k 7 13 0x9ca5a4b66b4f4cc53e9b2729e8d94f99a4f7704458629e273749c9ba4f9324f775f93319a7a929223193d92f372268cc9d5e2cf27b78f91eb2d5b447b147ca0b1912d9ac4c44633371053e63333119c9a9a98c9e9f5310e1e31d227113f878bb4d51aa82c9c829da9b1da82dbc6a9da2de339531982d3d1e44c9aa32bba94889da82b0489a223d63b4d1199b94f95c555f47)) (k 7 9 0x14d4153324aa6ca492bb42ef13435db5f1da24b153f9113b66622299c55252ef291f288c654f5310594a02345da2eeed60882cccc5113b795f54e664368eeda683b66229d4b77101439334041fbb6ef53076d34c199d7d7f27))) (br 119 (k 7 11 0x64c7d151539389ccdd278c9194e9378a8f70fed70de9a992878fc141934da2a4e28c8f13651a1e6249e124951f49e1a3ecbf8abb4af8afd5d7e3dcd78f9479595329b4793c744385991ee65f947958c517eed4547bd4cac8a2d2d163b529b3d1e6f11) (br 107 (k 6 10 0x7ca2347111a38fb49c416ef373fdbc828f98e856a3ac512ea3a6e99bdcde3151f5f0a78ea224744166e4bc44fe4cd1522b052371d37d3c2f4fd1123fcb5f225c98ad63a1bc4ea9460cd60b1f) (br 123 (br 143 (k 7 9 0x1574cc18329768c15360a5363a1931312d5aa674f475f35f093ca5da53df225a9ad3d278284b95c1f2b54bd7c869be3b6b09aca5da304b0cc60a465318e87910ec915e43ad44a87f48afc67d225a93151a5df353) (br 87 (k 7 11 0x13554d6726a24a912d6524a52dcdd7c3566a1ab35af92da9d3c3c474c66534725215da6ac32989a3257d3522a88cb488c66a61ea4d627290b8a6496a1d2988c668f371134659257d375a97f332224cc5ae158244519bb87da6f0d09eca5da88c4e9b27) (k 7 10 0x41632afa1c96a629710e2232d4bc4d331125694614794a6b130ed8dcdd2e2b4a311d89a5c8ea0aa7a79bc11196c4d2e44d539b91d415f623a8290a76d3489a0a44e3ab31018d892bc626f9af9fc16c7337898ccc7cb2737518226f9549bd1663c4466e574bad622d5753c416633349eee3a48d91b4da944369a970e99bbe6bebf))) (br 143 (br 87 (k 7 11 0x94a5c6f21c238ed11e6e3b460c14f94386291242c7462be4258e6ed4bd7c21c94876d7e5a97b384bc4c315f3099b81ccea973064f53080cd4a9ca5da2528725cb1cddf229ca2a5c6898228d45b0889969f28782ddc21ce94652e1a3133a592202ed4747ea3262be56b47) (k 7 11 0x177518a33fbe4ed2bcdc454b54e81ad22f956a1c0cc7576951152758298f2aea6d7e3a21cb529444aa47114a8f08944d1da9abea37ca5c6097e24f414a592163a3aa6fb26ec926eb58a355ea6bf7c84ca52c95044f68ea9bec94aa62a68f198e8abcac9bccc6494a192549c4c19ab364645be6335bfd4c398874793a86dae0aa7)) (k 7 11 0x5bc88a9c889114eccc29a91505f25360a3a52588c54496a29abb4768fe4453d24aed10d2af19bfca54e41452c46675310d495db5f0eb43853a1ea64cebe29c53ccd0114eedbb94711194929404ed52ddc5dddac121a2fe664a54e628a9a8f134950d76d355f27)))))))))))
set_option maxHeartbeats 0 in
private theorem tree5 : ClosedState 218 (0x2000000000000000000000008040020000000000000000000000000,0xaa020bf080000000000000000000000000) :=
 (br 139 (br 150 (br 153 (k 7 12 0xef30e8310e5b88357d7c57aac4654a44e62bf21a989670e9759f33d4c6be192a52257e28d5f2fcaf55d7495ab657d2f22255d6d4d528872dc8f16e4bd1e6112f5b91e9123ec710e5b986af7591f7cd2c829422957e55b3447e9a23e5e95b64c6511528c311eb71aa8911e5b9115fa96622631947df2a9) (br 137 (k 7 13 0x1151d23425697529d623e8f2fe623ac5fcc48a1265f95e8114a98ae4a7931319268f2ae3a17e57a04959d28f46b244769a75af423cafabdd64e4b0ada48c45215295f98b542ad5e5f8af47d694b8bf29aaf528a9afe62c3) (br 97 (k 7 12 0x4bd1f10b531de97852a5e3f4b0a6d3c5fd1d0a5dc5369e978bfa3a1535172a2c7eb6132b729454a4d7717e1cd5e850b71fa985cc644b95ee910e4b95ed1a5bec2dc7da5eb6a287dcf44bc365e0e99e95398dfc56cab749f6294d198d3d7f1b) (br 169 (br 73 (k 6 11 0xb715f1df7f53e6243477cc6764c45fa3ea512315958ef23dd6c911f68a7a988eb8cbb495a3e9ea32bd27a2fe568ca3ef9) (k 7 12 0x2dd3c53d5e5fa2c295763e4a52856e3ad5e871772da96458a52dc93aae3621df64bd7f75a3c4795e25c3254254a3c64abcde15ed50a2cad5ec909723d42bd438eb0b24ae9623cde8f98421d42752ed6e2334f0914bbbc15d4a3e4c736912bf061192a195abd56730f59e8ef9895b868ed0875cb55f61d2d53b45a5fa55e2ac91318fbe656830ef989317a86f7585fc3676a3)) (br 81 (k 6 10 0x8fa1c60e9e978d518c3554155a3f93ad85e9ab4f4bee6fb13153454cf6ae474f52bf31a7898a8b5751f071b15b3b4be192c597925434fb5789b156a94d57f3b) (k 7 10 0xd5928d59e8bdafe621152f234adb561b3b167578d5778b72ad7f2b0c9418c9bb8bd27695b268246d3b978c98e91f11fa5a0c8fa5c9dafdf22ac559146493b52d06afa349e9f6536772f11b98a331d0bf98a4a8cbe6e693)))))) (br 130 (br 97 (k 7 12 0x4c50b4f1314d69e8f95197d6c97a735325e9a9459cd2ca595e4c65eeb2228f911262c96a898b2444c053a2fc972dd7249c5454a68cc61b432422fe0286c6c57901434891a3315f95b2cf4b1315f901a5e742fd73577794b1f31d4c63f33) (br 153 (k 7 13 0x95a96323e67b1d2d25dd82a69f3453ac8fcec3e54b3123a297197594112d3b9890147df2b723e23f6b54cb63bd1faf95311fa9a7673a593b41a1c23b1fa58a9bbd1faf9315fa4c939364044c537195f8c7cad5eab) (br 161 (k 7 13 0x8f7ca947cb2423d724d95ed5083206a6a2a1a1f28114e5f9ce764d89911e835c85368a73668c93555e6f1f21b45cc84979f34539890ae506b711a7c92f25e7ca649794b7ca0d7213236d5ca69f3456688fbe53693) (br 169 (k 7 13 0x2644791a47df2a514e2e4eb4792b47d5ec914e3ad1e25c448c9509528f1d654a9c95abce63ac8fced46192af1f2a5419bc8c96b51d116a84ebac8fa56fd3bc98c9d9223d1f28d7a8707320d7e20ca34793b2e4877788ccad5eab0ed18e4baac8d3e54a49c7ea4e8357c6391e47d2f1d5c8875145e9566d31d9a25e8f3bdd693) (k 7 13 0x484b580a1b3b24e4e6aea5cac369062acbda09f2106afae463b365e46464c363a3347597b410a298e712759a53d315c93175cbc9897b1d08f80a3ef9c1a4c2b78325f737d90d8d9314349abeca8945c1c7e76a3))))) (br 160 (br 97 (br 125 (k 7 12 0x12f46c5f95f4b1565b8a34394356e5e4f454dd652983193455e0cd39926a54545ca5d7f8117e4d5255794b97bd43ae4e9c95dbb843bbc93afca7a4eaf2732f2c843bbc518e6af242bf428a721c39a5c6751e97732a290a8a486a623aeb516971f) (k 7 13 0x12f10d47d6a3bd1f8cd2c4655f5325e8f9de3d55e4bc1077752982af8c8b725e8fa5c609214babd6a242974544d511529257ca2b4f5648ac9d315fd0c2d65e07132662e94357f1b10d579de3463e2b34b2bea5a343beb2838c88fa1c8fadc93abd6a0f5bed9d561d3194f5434351f0cd10946accc57f33)) (br 124 (k 6 10 0x2c33b12e47e964ed7e2631b17f2b17f3bb9a4c8d892abcbf47e76a3262276bf809314ae3218b3b8fd4ca5aae668bf9da63432622bcb580931516324c63f33) (br 94 (k 7 12 0x8fa1c30976539bc77aac9d9155bd0c3d6863aea647cbf9d88fbad3b4393b55a8c23d560e92857eab398ab519d644583331ea5c8f52e69a256ab5152f25e26c9ec6499bd48a2fc38c644d8e2f52bddc808ab4bdeb4d528a791efd11efb6088fbedd626cbf1f6a1bd62a93) (br 106 (k 7 13 0x5a97e55cec7d9563ed2bb994f3788fcecfb8a86d9887d8de8f758ab17e558ab10e34438af55dcc989313094e4c7028f9bce623e4ba2b3b257731bd07531737d94f05fd5e6383263538d89b2a4fd9da8c25e51a94b992e8aade769395f4552798d0c256abc68de519d628e6333) (br 100 (br 81 (k 6 10 0x8aa72a3a5f731ea436634321a8e9731b087528a960ccc2fa5e2a57e434fb578b98fcec7d8a9a3e628ca3eeb) (br 185 (k 7 11 0x36c544797e57a943094ec115621cab2c8ab1d49d4288d24275984a7379cc4c50d9da568311e4555e2bc8314e733796f4311d1ea2fe3b7710d9d9ea4363b4d5292721a48c7493bd58223b1b988f54362a26255d4b8ca3dd693) (br 153 (k 5 10 0x2a71a3bd5d4e49daa4de1eb4d56dfa88a9488bac9e943286321fb3b86a22c1) (k 7 12 0x23eeb46c29e6f7ecac8fa1a98cec1f6eb478bf2dc57aace61de8f9b4994993d4345fcc51f1827590d4c4e64c54f47d2621c68c108f2291aa53ac8e9d6989317a8779fb679d9cc7a9319da568314f8e9ea3f4ef9d9d6933792b55cf510d77915a7ceeb3530c624ea53d4994982e52621c69194c5153043d62ab7086ced4a5c9ea93ac9311514554a57bd4df43)))) (k 5 7 0x2369313147e7675d4c9897e8cd0cac9d62fe6333)))))) (br 140 (br 124 (k 7 11 0x1535149ed2ca8a8a4a450c967a2fd45161a2d1e6313147a895351e96297132af53a2cac19290ae4c3a7a2698894977cf8932dcc3bfafca9d3c90d7e8b430af334558e264aa5472c34b8e82c31f8eab289d4531ae8ab23f539e866abe8b33) (br 97 (br 117 (k 5 7 0x14687296b72a688cbc1f729436963ec97a9abcad9714a6971f) (k 7 13 0x64a6afb2869c92922643b0877ccc77a9f2923b2fa593650e6a28b2949d3523e1ce87330e61cd3a2fc931cd22a70539cc8b20e86afbb93526b4313580a2286cceb6a522649d395168612fa5a6afb24297a6b43b493526a93d0eb6970a7a19297d9de14efb50d0d9789729e3e474908e7451457dca4ab14f0d57b04b9939a9886a22bf2a32fa188fc466615b6155e2731)) (br 94 (k 6 10 0xab2a695a8650eb69728a97a3a0aba99cca3ad88b10c7304b358eaa30a32ba5e8722651aaca2901444ae3ee5e0e2a18ea4eeea515ba293911f454f4ae126f549e5e156cd4687da4c47aae3ac1) (br 100 (br 152 (k 6 11 0x14543495ada1d45d3b4d22726f2151f228931135197c37a3e690ea5b91496a7d4c948b6c468a86a34586a29cc7453ea6546872f) (k 7 11 0x46a3a8f11a1ccde31abc5187323cde28c9749afc68942b912250aac2668723aab4492b25e46a1c4aea68eaad4b5b28a4e5295163a2674546a5e2bc49bbc3ed26b79394cefe97a3ea6eb1337ea7a8690d22842a3c4f539a9a666f0a3a951e932a250aae3a4753d4365e474aea6b290a33292b454351ac1)) (k 6 10 0x3ac9891475a344cdd72f139aea4a24c5bcc44996e9709cd4d2f9ea95a22f2388c5b0a3c9d1d698c34ab5084e662931324996e4e53b530a8a72a53893b1d272aea4a86cbd72ed))))) (br 125 (br 97 (br 143 (k 4 5 0x9aa8b5b0e7530eb94860d16734b) (br 87 (k 6 9 0x12152d3421642c924210b5352e731d25e22ac9296ee4bc8ad0cb24f52f147434286b1cc5853dc09ea83a5ca455901a28a79074b1775292e8ad0e5335) (k 7 10 0x1350a994a62f527298dcc871159488598adc519565b890a249ac553143bbc56c56947313ad0e1cca30fc4f53851aa4c51d2b74d42e4734994a9a8fc3c8b79493d2f2f05921535398809527353854cc489cd49094a214a998a2b430578ad1d4612152a2a1927123662734986aa3b311470aeea2ba3b2916a0e90a90cd52ebf))) (br 106 (k 7 12 0x12e538fd43877cc5564a4a7ce417e8b21ebe234db313184e662a516eb941d4c9d94753d3bc1898d3d3bb9a8c28c839896e2e428b7798973a785fa9e4e9da94c7432024a43469b39529294e5d649e6313) (br 94 (k 6 9 0x6089ed2d27b0c752527a4969a9ac0424f2fb08b93a6a28089360ca43167a47e762fd1f4689da6b4f8e8a329ab4a4e5f21) (br 100 (k 7 11 0xa1cc453d3b0ef9e8a998dcd262e74f4ed464ec9cd2e271d145909472ef43948e93450d9c846f06a310e4752773277131eb4398a3498a9e53d460a6d7e6293b9929486872f16116f2f16f3d908f508d48a94c127aeb45652305153ae72152912436d272a1c54af8a98ea9e6353) (k 6 8 0x13d2870d49492a7b210c62352655cc446ce425f6149652294ab142b798ae4988932dea60cb29978652451ad1))))) (br 165 (br 95 (k 7 12 0x1830d187150d110d68da448aa21db0d68ddd4a1fa93226c34b886a4cab21ac960861d0e2b29226226a5319152255624d7a46c9aa5244ccd8701076a4cab2dd1a26aa525d156a89dc7ea6115a1ca4a1cd46ab1e8f91f44ccd87111432a2a1c4e5224d5350c496f31395913156a954676f9) (br 90 (k 7 14 0xd54d46aab32529e8f876d8474d44d11dac18992f1a24cd3468da425f4319499a6913b4a5c61bac64986c186ca44a54a4b89aa5d864d5295ec045f61aae9435dcb3bac99d6e8a2b7019a85b986eb186c1928cda348fd4c4954357a3ec3a6c4447e3a29ae9406524bd8f18288d343162661a1e4af9) (k 7 10 0x12f13b4761b3d12f8ea6b59097da4eb8ad448f94d294eb7e88eda4a53061a5a4eb8ace414ec17494f7a88d3b51d898d13f450ed2910ab489a2a523ac18692b25f438aca44e545868e915e97bd6861d62369aaf29e8f898a6a8ad153e3f112869e8a7c76264e48ecf63ef9))) (k 7 9 0x13154c868ada72a2c36631b1ea7c9294e4c1868ef9889cc75454c63f3321aa790da2861c36624a5317ad0ca285094d62c867a51c5dd15519a8c50bf4f6a7512de24d77459881f2aca999817e9aaf09198afe4f13))))))) (br 151 (br 97 (br 136 (k 7 11 0xf553d4509bd6d6b950f12ca968fe9c4b6c23c4b28f9695269729121939014669e52d3521b77a2927293452934b98c1405923dcd373f94e2cc9aa2d2ebd20ab1905a994341847d6a871deb723eafa5898d6c2756645aa74347d2eeb23e17d5997c59b3459adc17c4fada9e8b4b9692d4a4d3c5ac7e962cccd0fe8b9bc6c117af4188b54e9733) (br 130 (br 153 (k 4 6 0xef63d8250d5b52c351f) (k 7 10 0x2b64c69727262a2c7c51c6416ec94e8b75c8a2df55139c844c5925c854926732e5831d0b9809318e8b9292ef2b7019089d2e44e8af9bacd318cbac4c64e16eef4062a53d458f94b544b528c98acaa4bae325bca2a4f7d544b726a179275bd066ba2e43430870fe43decc618254becd7434ee29d0d35caf92f1fa98870733a99a2a5192fa5cb70ea5b9fd6635d171b)) (k 7 13 0x12911bafa52c90b52b662f10b34392eb913924b4b988d14e54bac925a2860a14aca9232d2e4e24f4d24ea2ab35f8da662635f1934d26293ca6870d19221af18d8c9116f1a1c545ba3e16e5a52145931a9a36f13262a262c9262b50a75292efb86b545e93a4c5e25c95117bb49d74b9481ceb72729b2129b451e29888ca46534b32e3c4c9c08c952c6c60cce1a26ec913178c6e2b1d))) (br 91 (br 136 (k 7 12 0x1671b4cc829052c98f431662ce8654d434ec8f731662cdd63c4ed4b521a1a661ccf928731266a1baca1acc8e1662cd271b25b434cc675f03ad3b4c9daef22ce609f5322c75bbd2656c53d1f49c6ca79a206d0d66972923bc862ccb28f98e2bc78bd492166cd294af1e2f5d8863c55319da66832e618f5db18c70c7ae8f5a49268631e6624c39a4f4324aeb5989ddcc98c7ea74b) (br 130 (k 7 9 0x4ec2fae4eb1077311f4c65647c7591c95a5d2623e98cad0763090a961a4c4eb8c915485de5a4b1c854516aa29d74b95d0c464fb459de4351947d8f3314a31c4ec84a19f67f5c8d1668fb12b4781c9595480af5d6b3) (k 7 12 0x2cc2ce530d23eb1967151de3aea63ad660a9cc64e912bc59895d4c8facd2eb917210ed12e51d49e32a58684994341ae4c197aa14b42ce3295b2453e762a6b9a1bc62aed169a9a863ed2d528c9988fb25c20df6a580850d5ef12872d8ab544f63218ecea5b433344a632eb4762af9))) (br 61 (br 100 (k 7 11 0x17b53267291d6ed127578a9bed332c649a673b8ec34538f5ae8a77c8eb2bddb1508c8fb98a4e8f112732754a2331d1533b2332757890bec5a95f1975c1441662939452d5ea54d437589bd8c459df439d84f2b6a19dca5a2e6711) (br 94 (k 6 10 0x93a8633151193c62af909bd4e762329ba847595d7aad47abc46b8ef39a5e8614e2dd7c5aa8f4b99c44474ada491d9e95f2874b23f413ed33809435b44cec6cd49c52c763305) (k 7 12 0xb5099cf5318fc142d6a65065635c47bad31a191d99c645d94e57875ab4e62ed064dc7316a83b1837aeca72bc53868cdd4b5798c83a187dabe6635d1d598306527c90546d0c88bbc9ec9ca19157c83190286ad4ad508eb68c654a3c50d2324ba97110d146468d4d4a75c14868b38cbed26ed))) (br 73 (br 100 (k 7 11 0x5991eeb11e53c740b390bbc98c65724c4d109d98c654a4f4ef09d4392e4ad1f1975c1413b3ba95aa25cb324e34a960a4ac52966fb183332633b8ec3453893ceceb278d13b4a7958a74588f1fc972868314e3ad1f4b59c544c426c75222670d0b598a2498966d123a98c654a1df1914b59c7dd618259d7c78a5c544435aa0c4c69ea1d2deb11) (br 118 (k 7 11 0x294569733129699aa6eb172b31f649de21722b543318cc342f4de35ca7a591a4aceb4b8ad09948ae5064665a47456b5ca1ae5e31525a495e23347cccc2cdaf431498fbae33111422cd722ccc11d6a1a4eb9389192a8a4a66b9778eb24e4c43798eeb8cae48a1734d233151274657331021a8632eb348d13051b05) (br 94 (k 6 9 0x11523219b198abe41eaf1a19193c47591ebe4951922af114323ad6963d54b4b4a1a3ef125a8dc652f1112750d6d5c8f9a48f13e67a242f929f15256eb8083e69eb9115a7ac6cd49c7cc763305) (k 7 10 0x12d05f23e02224ad8fc144192e46cb92f90118f05378439bc8347c64152f141486bed763ec779425053134553055c8495af1521b2d21afb1523f8fb6b82f9bc830fe975c9d7055693d47c3e42a63e975c9d70511f5052d5291f75c44989274ac7752c356ad5)))) (br 106 (k 6 11 0x2627cad45d97c9bd6ceb21afb29e53d165390d7d91532505b19cca9abe9a8ad77a0c4450d11f759f7514691b9a8eb77a8c8d8c740478c962282a1b33) (br 100 (k 6 8 0x59bac2cd7257c34458eb59c549dbe493a322df193bd4a465275789e93b1975c144c54a28dea3d6661f52d9d852e5a4ec645febb3111b59c7dd711) (k 7 11 0x4ec3aec68327675a8c455455c9ae31468c65d6b31f275ccc6890d455117793393857166d110d59a847db0ab78fbaca5ab98c880c146308f80a3466a62958cd9982bab531d8d534cdd7197ca94969198a9157c85998caed4c51cec96bac28ebea5cce223ec9d9f75b3ac75ac67328c3acca1f75318ce647972b30e651cce0abd))))))) (br 157 (br 91 (k 7 11 0x10d24e95c54131a0ae498b24f18685fc9d2b14331e831f8abb435457e62c98694f47c5fa3f638ac742368fe0d263bc8ac7c958d13b63e7314d8fa0ec62cf2747c47c3e53d1f39cae8623aa52428ea3f3117eeb99c1424d7ea38a1cc6be50e9e2bc2b75350cb2a5afe4e17eeb17f312bf5b53e665044154a98d7c6385ad8d3354e624cd53a6d2e3f11) (br 85 (br 119 (k 5 7 0x4749ba4f1124f0524eb9a0c25e9a98a4c56c37889113b63753) (br 87 (k 6 11 0x105105a0a6e0f937d9d3731e9bdcd06a9cac82895c84b3bf42d4fb82a0ec64aea72722220ac186ccc31c7c952469dc3b94c3244e63cf663a587c9dcc7998298c93189d4713) (k 7 12 0x89bb41dc6389be476899a97137c8a982d3c22646e53316a84dcfac156cd51eac988886a26c121a89cc5da1461dde3137c8a9cac4b4794a623332027ac6c25dda7cc4e9e7f266958f989886cac7cc4c769f35f469134ac3b657512275f4d89d44444e4af910d99c15524ac82cccc58a5be5427d95f18f4b98c4e6a51e4ebf))) (br 67 (br 124 (k 7 10 0xf126a98b26260bd78c4cff5f23616a50cdcf1899331e3132f9134dc89a5cff4f1373c44564295b2626af0c663aa618e4698a09f117ed2d6a2bea598c88a829ba97534ad923b4c924b1124b15789353f4a316b634ce0b1f) (br 118 (k 6 10 0xa344c25aa13c62247caf8a8fb3261a47caf89b544c51f46e0a325491df313c61a2571f53e2a292d13c48fcc6276510653d1f3bd2647d4624eef47e6741) (k 7 11 0x89a1b3112757c548995e15ea1968794dc509d32d1d63be634b5a9e23bc3bd432d0fe77ad460a2af15e94b1ec77a3e2bcef1a31f3d8a7abcd3532963463f411318f976284e94355ed564c442d4b953cfe7789b2d44daec49ae63e4555e2bc5c90d579a43ed1f57ac62be667b648809f74f3bc586b68ac7d7b05))) (br 100 (k 6 10 0x89d3c95c7c8e86fa7860a44a58fa9c8890522286a3f5f21a6f4bbbc759ea3543f52e8ac74f95c9fc4e8b5a271d28c93a9d221f2a10fea35c8a77a91109d31cd47c86388a348ac9c88bbd4abf) (br 118 (k 7 9 0xef1f6a5c7c5392e3f97e77e3c3c4fb8f9de26c95c55110ee95c4d7e570abc4d7e7791b17313a785f98c82cacef8f9bc44d2e47cfb0e30d14190e1489da582435112231f21b1b0fb3f97f13988fb47dd75f) (k 7 14 0x1f6b553820b314d9fa1fad58e4ac549fa4f4bc7c24eb53b98e20aad2d52eef17229e4563f05568788f63692f315a9fc44e224ba9a44d0d4748fc144493a38c46624a43d26a9394c7f8aafc8e93d22ab923e2fe2b018288f9de972fc5fd1c1fd8275d7e22bd037cb446e0305a78f10df058f889d1c20aa0c7ea244e86bd02bd063e89a957ef9)))))) (br 91 (br 153 (br 124 (k 5 8 0x2bc17b19a990516e8f4f29eb5aac8fd2c80a3254c9e2bc7f45852c443fc158f5f) (br 117 (k 6 9 0xfb1df4b111a9905b5882cac88a0a8ba3afc46c9ca4f212824598f19829197683250a76c663a073a9afe235f) (k 7 11 0x10512593a3f1120a88c744668e8e94730e0a47e221da2fe2353082d3e563b44dc15df4723a3bcc7828c7888ed415651df57446535f2f88e91f88d4c7d97e415df4723a3bcc78285188d7cf73105ca8a93c35da1870d8e84b5ac21d1c549ec54a345496b5cc743bd16c3828bf119a993c8b0ab39b1e22a5))) (br 149 (k 7 10 0x28223f4b29f1976ca48ca2a47e1b1d05ed3e3253e2a29f2d29f1980be44563a29f197c91f1f24ba4c5364f4323eb382dac2659235652435da53df24548abb4f93184557364c743ad41c1c145fbe5263b4f91da8c8fe3e4c649c168641482d3d6747) (br 147 (k 7 10 0xa59db2917f11045d0d7e57a3f051059894a0ff05598bf7588b1053f9118face375f11e17ec3bd847878c45055fd0d160fba79fc82a3d67470c90fe47c156623cbf7584051659c16876b2022be949db31b98af97e593b51dad8a6d05293b63e141a4a3a76afdd64b42fedeb083c57f6f53cb28fc448aa1a8fbb68753) (br 143 (k 6 9 0x4a41933d4c6a60fda9cc44899261ace331d04f5674fb58a5cc6bf050c3262b190561acebe4c51108798be4a7a8a57cf198ca6a71b105af8afacc96d4e9e2bf114168b43) (br 175 (k 7 10 0xef1f26f1d67f06f4d8ff431deb191d3e48e9f32d1f252e2331262a1ca6a6731435ec5ce23532f88eda488a3b314b9d6930539fcc620acb91d4f1fc8ea52bf45b0c7aa4a7d876c45de30c50d2e7d97c7aa9c7dd3cfeb3) (k 7 12 0x1f64baf63f88b37d3c4a5de1193bddb290bf2ca97112625fa02f9b79192631125a50d318cbe44c5de4b5eb1d0f596901788f98c8932cc4b90e12d26c37dca69f5304a6a661dec50d1ea53e4a191e3ecfe8b1f2a1926c7094a5c8f8ca4a233297dace9e252c324d7f47)))))) (br 85 (br 163 (br 130 (k 6 8 0x1df1d49c8c8fe1dc66acd1e3ed7f1b1de284cd318ef1453991ba9d3d2659cac24e5623e9e2569b49d7e4655f33) (br 118 (k 6 10 0x1df152c72712553cfe2cd1f1b3464450dc98f64358f3322b2b08dc98f6a986a8d49d13b672dad1a5c7b3b88cd3c3fafe564643c69e1e25baf9fd6713) (k 7 10 0x14b131229892e074cd5454b0d18e496571522a3be4e2fe369983c69e7f2a6af2fe2644c95a27670af2fe27510fa7d88aa44fe1f6914791357a859223695c543bd4b0d1369a9fb136ac742869e5f91e524c723c618c7789fc4c58692afe2617e23cbf5e8c14c5927731e6711))) (br 175 (br 137 (k 7 11 0x4a42969726277b3846c9e97a9c7416ca6518a5a5c8dd4c9e28cee31be44a6961ab110a398be5a33b83dd2c6716ca3a9afc4446bbe44be8cee1bc7b09ba671d6092752e9a4cd377c9dece1f2870c3a59ec09e9697a9abc54cb33563a0c737252b908994bc5da54cd52c24dbb6224cca991b59cddf27f) (k 7 10 0x2431d4a4294b34663b270fd1faed0a94055ef98c9310a5279aa64c7431d8252bb61a0eecd3d5213b43b50253ebaaf0a9c9ca249e4276afe233303fbf50d7683f98c3257ea50e69392561bf63a186bf0fe5fc05f24c51d1367a9fc53afe231b)) (br 169 (br 153 (k 6 9 0x35c9310f2b10544488a0b3739898a6e2761a4ebf21a3b4f98c937889114147a91dc9cdc82d5efe4348cd5c82caf3eaf2022731982813d853531e234f) (br 149 (k 6 9 0x16a8dc4c8691d4dcde49d4e44ddabf2eebf9aa2d5417c9412d60aaf1192831d8291576bbc769f23e47cc6e26232f9809013bc9399d52672505498dc660b4f) (k 7 13 0x94c3462a6a5789ccc5df1517e9392d2eecfc649ba5b3549e9e465375182707b9bafc888975797f6fa5c4c35dde23ac9354ed2fe4e1bd3d3d4a31264f1da82accef2fede475052932d12d466227ccc5390f9989053e65b771da8287c9fc4e3bd0e4c5a31871d0feed3e4ae3beee5923a769f24660a850fe3b5dec71317c898be4c63e505548ed779be9f1b))) (k 5 8 0x29f630a377a1a4860b370b3a79462fe9713044caf7fb397f3315e2534f8985ecff4f8da6777)))) (br 97 (br 153 (br 119 (k 6 8 0xed02fe52a92e6624a48c992a586c741833747cde4dd0e15f8f1bc8fa1ea613998c641de631d2732147ebf05) (br 59 (k 6 9 0x17f2fc1139bb255e52c75ca4bd2531d3b57f470c19494a7e8c11af4d17f318982fe631318252c35da06b9bc7f78993137c878c85190852bc6f6094a98c360b5f) (br 39 (k 6 8 0x20abf17f6b22682d7c1fdf24155e5fad60ae7f0e6bf0aeafafa2c1be9e2631fa59192530d26286a3305af894c345ec448fc157f53) (k 7 11 0x6f4dd1f296af0a89462226f7f53e5224c8ca3f7723e6f82afc89886bc5196b83e62686bc4c9414fe1ae6f22282905ad90598841aa5f27fa7874911ada2488a3a51d5f222891ee522bf293f60b3110554bad7e222893ac93ad489a1ac91295295f758737cc6486c155e8b)))) (br 137 (br 142 (br 175 (k 6 9 0x1354dc489e2909374f5838526e968c176972264f190da42e5827492d214b97892d90d34a38f13267a46e6a17f1b9bbe422d2e52d4e25b373f8b38f8a59dc8d8c75314b215520ea40e4c975ca2d7f31) (k 6 11 0x23f3708b9b8f13ec7d9fc45a5cbf2bd3c9b89acdd7e137a689c3ed5e1fd2e5f95c3169a948be3143f4a44f22d2e6fa78629fb4b8fd4c22cde3c4fe3c42ce53195795312998a2d7f47)) (br 136 (k 6 9 0xbbbc65296a5c4ba5a2d66e7f47c3241b516972b825d17374388fd2c45967371164a4ae22d0e97a989c9458c93590cdd4ba3abc988a52a7319497a2628b2ee2bd4e9abf) (br 124 (k 7 12 0x8b53caf11f29e8fa5cafa591f1fcaf9bad40e3294d6a651e62094d7d7745d0d1f14d5acc6962628b13145d4e6ebf137b8931af95fa393915331a68409d4879ab242bf43928319162a57e4dd433fd7e6226e9cc8414e4bbb4c9afcc6a61439ec84a1a73250a95fcc68e26c50d5b3d13654c945fcc42b456cc57e57c6652f1) (br 118 (k 7 12 0xfe5797e5723e8723e0f13fd0d27464ae464df5311659ddc3f8d19393610d4dd352e146bf25cb9528b50f244ab446a32d114a4bae4a2b26620fb689727f598af07d2cde2215f67f60d7c53cde11659bc42cde34f3f87722a3c48aae6628b5f89bc851912546a4e8cca55f471194e88d2753d3151917f316498335) (k 5 7 0x17ef12cebd9167b0cda98bf45c5454d7e8f8b528ef1326bf3115f3357ea5))))) (br 141 (br 175 (k 7 10 0x3f45393147d2528f197e89b9fd1f0d13fd1e1aed11f0de8fc652e22d7e2d4bf80be47a8fb988bf928c965c584fe632961b1d1615c9a2a48fb2cd438086f08ba1afe321a27f2fe1a0a731d4c649265387343ace3f05) (br 169 (k 7 10 0x1f610b1913c416328b4b8416c24150afb3f91d4142f94f9b09e2a516973ecdf4f08729df62227ca1ca7a5893093bb90e3b4f92bacc233317c89d2f1f1f247e0a47c7cdeca3dfe5205725a5c7e8fe93278a79bc86d1d16bf) (k 7 10 0x94decb32328b4b859a5d373ecfe10f7b1da7c9dc8b37d3c7c8ea1f275519262234343516bf020b434bace3e1714b882a5cfb8f8973facc232f94b8fe414de8b07eca43f6528b4b8fe4148b37dee9f77))) (br 147 (br 161 (k 6 10 0x1212ca3eef25223f3752c978895c3bcb28f91f3b4af5321a8a9da1fc4ba96af1167784ebf88822c5abf2bcef47c458a2abce63bd1fa989e0b771de868a9afc535e36112178966222bddb47) (k 6 9 0x4548c9478abb42bcae2ccaf2fcadc66bea3c7447caf438ad9dc5355e324933facebe28a735beef050a5c444ded6266a705438fb0549730586d7cfe23b5b52e3e2a613ddc82a3b5f51d7eeb)) (k 7 11 0x1df1d15e77ca4778b33bdda15eef8ec54a1877ca5538a95f8e8ef50ca1ce643050a0ddc8ed7eb61df294744bace77dae960c99a9298cbb4af8fda9a2b1d2b64c69626a96d6eee474b3d3ed613a5ca5b4d17acaa5afd1fa90d86a7057d820a7f41839c152f7714f19253d160b5f14582bbc2ef05a29452df2da7d4e871f))))) (br 124 (k 5 8 0x44c25e5625e36899bc829134b9fc46c8da274f37894ad51ba5a3c8aa32476363c492d2e26bf) (k 7 12 0x8da26470fe97226bf1f6464fb8da6612f4f3bcbf95c1477a563ec5fccd2b8687da5c3ee9e6f1fcbf8d845becafbc6262672d3c489afe220895cbecf1222b5172bf8e94315a5c97e4869a75ccc86c6c7797f2b82b54868bf89886cac49e1b3312b7ea1b1b17f138e915262454d353354a53ac9391b4ad4a75c760a50ca7c6c5fccc5fc4e22c9))))))))
set_option maxHeartbeats 0 in
private theorem tree6 : ClosedState 218 (0x2000000000000000000000000040020000000000000000000000000,0xaa0a8bf080000000000000000000000000) :=
 (br 137 (br 107 (br 143 (br 158 (k 5 10 0x2be9f69cbd1776c24fd127355e30511715e9f48d42296fd82854a7de2f9) (br 86 (k 6 9 0x48c19df459a85db091dafd0b976927262ed78c143b56655d1518e97139ab8d5a5a8646093a1952d525e48d4663891a8cc7a5a669f78884d5c46d2e0af9) (br 176 (k 7 12 0x875a8f978a0ad516a3f5355cbb4969a682af452cb327d2ec30f14152db692d3c505328ed355053e6aa30e1a09d0d5b6a1a5974c144fbc54e25f15304f93e8d53b50922a98c149a9e20caa73b66ef95094c7887eaed27828d34248bbf424c9f4b9a7055e8bd0fda5c142a53ef17c859a5e8724c5e9729f45dda14b51c158689) (k 7 10 0xd509f69bb4fd18617ad33c43aad5db090c578be453551749294b60234d2798c147c8c1828f113b05058f9417223c494aa3052af23808fd17b053e6f23f46ac14f92429a94b3c67296c047cb16da12d5993eed247091dafd3e41e2b53f56652ea64fc169397)))) (br 151 (br 97 (k 4 5 0x13314e24ca793a5c808a78da66a3) (br 94 (k 7 11 0x76cb5232466988bb4e7210ed399be43b6329ba470908abac4566a69b1ede4b496d244e91563d46f634eae4553534c76a7e36166234d34e9eca394e9f24e4f0516f9694721e361d69f1ec75a4e4e5bc874ec49d165da4e66fb) (br 106 (k 6 9 0x1011019ca5a99a466f0b92ccaf769058a891abe029f0eb11ebe1e2bb31cde1d6ad0cabb7da4c54d331d65ddbc5dabe9bd5c9bb1e3231e6a87) (k 7 11 0x45c75aae2ee5a1e34d939ec4cc9e426ae236bb1ad2e871425c9f64b52780a94809666284ce12a11851d899ac8faf156893b066b24f474cd729f0eb11ebe2ecde49df6212eb1d7274ba4caba663ed263b4316af3d084d5d8a80ce434d8e125a6b1ef675937abc5469862bc454a929dae5f7334f863c05290a7ae9db151a67dccd4af9)))) (br 139 (br 87 (k 6 8 0x48d3252bb43e54a404a76a9bc2e5017c9474cca5a679f09bb4eba46dbdda9f0ed52893c06461da62ccdf2ab) (k 7 11 0x22ca99aabb61c4995667063d1e4e1db37998eb0bba587cc65114b666672a661c9ebe1561f2ab99a8c6ab1c3e4debb13d6a93776baede8f0a5c053363876d2d33518ed4cdd63e44e8f955af5a63e50128ed33ac6998a76a8727101156ed18ef969ccefe266a31f24cc0ed31a6354c345c9ebe9f)) (br 147 (k 6 10 0x8f04c5f6bd8288552d357690526275bb6a69f1054f9054555ea9911afaac829054452e22ca3a5d1e1f74714d76860aa245cf60b5f3fb0c1daab578314edd59fc52dda7dd1d3f23) (br 155 (k 7 11 0xf95e9aa20aa3c6c3e5e33361899b0ebe7f2aeaf899d7d561173346d868f1474cd56af0b995a8c94ba39579ebe58a0a79da8e91be49da463ee8f058a84658a8ad1c61c743e58b119992352c91b4c4468f1b0569fcafa3ccdda9f) (br 87 (k 5 8 0x3fb54529aa7b20226701266c57c83c6433d4d53376a7c3f5da3b60aab) (br 175 (k 6 9 0x16f09f69d5c758d3ab845d5c86a5c7ca3c51aae4ba7e96fd2ae3e52e34cfe494a59d6ed4fc841466996576a229fb785dcac8b2568f0f17ca7eae13ef934c7cbecff33) (k 7 11 0x4958af9a59058db1c3ee367f0c78c956414ed69876ab51991d5c7da46c9878a7aedab8fb3b63634c7c9dafb9984596a618ed8a91d7ed5c61c6c34cfbb08c78cccd1f7f0bd698a6ccdf6242c54cde24c4f10ab5192f1926a99b4dda1dad388876cd4455f676cc60a09f4b92946cdf050bd4fb4c7c92661becfe05dbed2628cd34fbe5110d34f8a325d56ed26a2ed2655c151f6f)))))))) (br 117 (br 139 (br 79 (br 143 (k 5 7 0xbd242888bb24e72c917a918d126ca5cf59309089afa964f646f928e1aa7cce696fb) (k 7 13 0x2f45ed7c23c9e4e52f32aae4bdf22629d5e8bd12fa2a4e7aa5b5f0a72f45ee06deafd2c4ba97579e8f51f32313d9ca2298c147cbee8ebb066498afa4e9669ccc99893a433d14736cc5354cede133aba224b533cb91c4cd5a239332bc674dd9c5e8f95697c9aa4ea7176245728faf8cd2a696a4f450fda9cf4afa424867a93d1c499a733bf898c14f923269c265eed)) (k 7 10 0x11f0ad4e976d512623e8724e5ebd08c8f9a2ad5aa1377ca13455e8931275f478bd1f68724e3ea7028e6ec52ed923e50941446aedaa28ec926419e0c46c8c53d4dda424c1be4415929d0ee13eba23e9b11a309de964250aed318bb25e23532ed08f7c8f53ed1a4cd1f2ee5ec920a3f5da3f53a5db550eaf)) (br 151 (k 7 8 0x1ec1daf635566870fb4392e9f0bb4392634d3e34d19425056a93720284c8c4f927055eb1c438849ec5da1df207f4b9ec84a227ca1d7a0a6871095d9ed92203111095d93ac912e426ae3ec21c064eed092c551276957455095dbe53ebf) (k 6 10 0x82864c143253a8689acc5015cbb57e08dafdf3551da809f34b1f2fb8f927471150fda38feed5f82ed3e1db471fd7a2ed92bf93860d6faba7c262649f3574fafc17e4dbe57a1f6d51f6f94fb1e3f23))) (br 139 (br 147 (k 6 10 0x484a5893459a701246c517abb116699265dafc13580a7d7a4a5aac718635976af27a164a53a69a30d8250c9aae65df16499a65dd7e62a7) (k 7 10 0x11f9ca5a9f0c54e5f21374fc852d5e9aa4e49cd3c3e63f37bdb1c2ed1fa78a747e6e1f33913f2db7b0ed31765bd4e5f98e484ed18ac35788fb0c4a587694b894ce476c8447e723b4c390d35775289f0af4fb24bd0a757b0d8223e5dabc9da6e9f0c3579011531f4fce5f34b)) (br 143 (k 6 10 0xf94f99c97a5d1d270b34cd3b4392649d8651c4894ad32a6bb1f2438f9489867f4fa9c166ed246c9438919f252ddb3749d3e61abc48c91b54a5a8e91be53ec7) (k 7 12 0x4ccfe57aaca3935304ad3f94e48d8a9f14f050ab26a9f8ab544b5a629c27f06a9d1e361aaa799cbc4c5154580da934593f319784cd3f472660f68b2c93342a6b2f768355164cd3f4717b98cbe0a0fe8b2ee461562ee470563825ea761957052be2ee461772397bb55f27))))) (br 125 (br 143 (br 139 (br 165 (k 7 11 0x27c4fe051d53c4fa4c31f2e9b96dc3cec64d153acde2bca7439155151d1f33b1aa465da4ebad3e27c1f2b95ba5c0ccce1b92e53bad278323a4e67618f3b2c31d8a8a71925ea7dd6d3049e7ce62dd15578af3068a2db97121578fd4bd9c5792f6f9dd4c8e8375f94e25eb78dc4f29dd63e58f07eb1f678e94da2d1ca28c52db198e91c498aab74b8a909d41b2457e32a52dd5ec3) (k 6 9 0x29e57d4c57c8c2632d516a6177232629dd4edec712198a2a4c6de454b3e1e76d3024d45c9e0c516dec3ad8b7a7c539278328aae8c9a8a8eb3b4e762764e6beaf0f99c93d575679d951a3a7e46eb)) (br 91 (br 130 (k 6 10 0x48cd31a61ff1e6322a7ca4625d722ec975288da5d862e491a755e9f2764eda61ed3b9984b6c699d3646c703b498a91264ea5e4e13ab96984bcfe6324e361424ca758eb3) (br 124 (k 6 10 0x90aa24cd7261d3c4cc742fe6215f631871b13f33a7c04989762434b1671b4b95e4cd1b3a58f1918a50831b146294e9e132a6b3494c845dd2c92cbd5a2ed339e97f09) (k 7 10 0x6f52c642ce965fc243f94b46d2f2f17631e662ed932316a276e9334bf8a89da52a58c8912bd9214793a5caf61c7418e97294b3808a513e63cc4236914852e63ace32297312a74f4744898f4716663cee2aed))) (br 83 (k 7 10 0x18ca30d575a4eb3082d152904f69b56ce54cb3a3a4c8e92747449bae8e10e52c14f99da7c4c642998af808a54ed1d8c849b5431666f90b31f2659e97e8cb26132f2a61195993f5b7591d28caf16697a58a39fc97a8eb328f538d864982ed296bbad70528eb5c764ec3) (br 87 (k 6 9 0x23287099cd4a59d93d4952f91a7c2cd0e2cc2cd0f2f233234c89ea0b234bd3eed1054fa4e3e4b19d72313b4be66a5a4f0543b2452ece54ceb52d2e212b327e6e59c9f1675f5de4ec3) (k 7 11 0x8d9fc246eb4f99c48cce59cfe870d34998611ba3a4cc318627a98c327891a76a3236931dad310ec34fa5c9d8bbd9d87271da4d4a51d319425f2274ed828a51da82af43adaa5e8bf529ee462fc758bf52c8c1729d2ed7b050bf20d7223aa3a38a7ae51d3ae46ed0a39d93991be53ec7))))) (br 139 (br 83 (br 97 (k 6 10 0x979464f10a3251e670c597a5c4795eeb0ce4bcbf519d62fc80cbd2e1cc28d025299d5f4b02329aa45928f13a54afce60b72f2fd2e145bbd0c398cf4b09d94d6d5f27) (br 73 (k 6 10 0x3b5464bd2c334279da7cddcbe0bf48c745e9f2cd3d4e63d50f1b07ca2a7693d3e13d4b47bac5f9561532f57d4b8d85a9cd1e325a62fc39cbe8727) (k 7 11 0x43aec62a32c712f2fe4f4312f908ed326723acd532463548bf52c5f95727a19ccb9a8ea58872dca55f89db2449d92875795124f3d1f329978bb84f2f98c758354c7c0dac6a98f739396c3aea6294eb9da2d3ed30663aed69d86bb54c93192f2bd0ea3))) (br 93 (br 79 (k 7 12 0x46c7c8de9e28d0e93ae422b31a788dcc50e34e4ea507cd152769abc59caf98e4652d9348d4608fa5e0c4550a37d4d26eb0d32e64e146b943893b4d2357857cc72316797b2691a8c11f2fc188fa9a4dd7811d654d263ad93519a65bc8dd3e472d23223e62465215e92350df2f5) (k 7 11 0x14b2a76f31c75adc46d7a769aa2946aa8d8e1079325d235bd3c5bc4f37875d854b1bd6f2f142438bd49851a1d8e20c3b8eb27a4d6e8f11da5a4e2e443be54a0a5a9a1daa3d54f21d1b49d92bf069be54a34d92246c9438b7a86832a6d30de41c8d6eaf)) (br 73 (br 95 (k 6 9 0x3713e4f1da252c32b8b73b5158ea5c4b83b63a9713e964570ed306993c30cb78ea5e524745ba4469a6a6d8ac6cbb986459a61870119315368619a6a525ced16190c563b27) (br 79 (k 7 11 0x56c973048dbe422cd3938c38dc045ce8e54eee3ad0d23ca9a8f1b4293b378eb4ee9621aeb2a649e871bbf83258ab925d2734c30d4649d231ba7c546b92e69869a3aa523a62ae63650cd3938216629cd4d4b16e46da62148ce052da9cbdd6ed) (k 6 10 0x5bd272fcbc6f1d68f1f210b1b22a3e6534b4b9a634c758b24283582641ca696971a652d1b4b93d3b4495194cca5d64f9785493d1eb7))) (br 163 (k 7 12 0x24651b1c51af66990116eed8d8b71462acaec7af9bc939398d8f963927a78a934d27b78d1192e94e828e2a91b2448d8e31e723d636f9628b91d6d130449cd3ac9279ecc4a5a4f191a621d46f97697b34d4b28a517031b18669c9e029f186459466b96ea58c39387698c730d6a363a3c10e9d9874b2031b4b84ec5498c04ed638d330c638c74ec5461c0469bb64ebf) (br 43 (br 193 (k 6 9 0x648c331cd4325469aa868d34c5e9861c4d32362a9d0ba40a4627d7a14691abd9209d64abd86c50d75198e8d9a63029da7df219aa334d7a0bf5192e57d2d8701) (k 7 11 0x123294eb0f9c99d649e46ed0c35793ec513e5791b34d7f15039afea664dd61aa8b50c57d5ec393851b1c909f25fe2a8095514661e058a9f202bf8d862a02c3a5d6c3ae46618eb519a634cc36b8a334c69be4919a6c918a93b0d5e296d32961a69f5e8af7cd4c7cc8d8f6f)) (br 53 (br 98 (k 6 8 0x3e58e6f4bc28c43d2c43b4d924bcadcdc4e92940d2d2761abc454f9518834ba4e28d6152d358d8a33b451be58e9f) (br 128 (k 6 9 0x4be8617e579cd872729e97927369331b1874b0871469f11e57b0e9650e37830a32dcc74794b31d3e1a6f930d5f6f) (k 7 11 0x37b1c8f0de9a8f963a7cad83d56c8227cab36861d2d278eafc64986af061add1e2b72724f1d5f8b730d5e0c35ba3ca598e53e6a9f19232456324da294b73263abf0d364abe2a9d24e1a3150a334da2a5236f9c997315e4fd4dd649e4654cc9bac4be872711e5fd3e97c6d4bad92311b3ac36918c7378d731cc6a316b52e5ea7b4f06ed))) (k 7 11 0xfd9196f1b246a19872704d55ec3938a1c8e3612e48d8e31ede31efe9f0c393afc64986af8aa2411e39c6ea646e4627d1b52e862375324f43237233a8235069f2ac5f89f2fd8e6344bb4106bd30e4e2822f663238d8af17ed508343956bd1275fb0e522375324f4324e8dc8dda0635ba3ca5841b1e9ebfa7ca597f93afc61abe2a9d))))))) (br 151 (br 95 (br 130 (k 7 10 0x48490b4c909d77b25a2dcbb90dbc5b91d3ae8f1b28e438c12954e08b75dbc758ee7f5bccc76a669a92990829c9631b0d33bd8c34cd232464cd261cd8677b392314e649ec5e992932463b50175add16176eb203214cd3f27) (k 7 11 0xbdc9c5bbe430d4e3ad6e2dc3e1a6b729ede5788097621ddb2d484948c36ac6d2e4cd5d4846a9928b2661daeb4ce9290a7d7b93c643ad236489748c8d92593c0491ccc5292f296a85bca5f309099cf52948d92485330772ca9642c9dda5bd2724f3148c8da5a84a5dab0d)) (br 91 (br 130 (k 7 12 0x599fc54bac4587f59a5c2e6d21ddd61ad4a989211727f59a669d24e4a636908c928499ae632ed08cae6420fe592428593857a7c37a2e660dc599268b166971d6619fe370123699859c9d3345852cf5a6a70d75cd2624297242a54c5a63ac9320e869989f2de41d9e46bb) (br 132 (k 6 9 0x16b291194f5d65993391b2448dd68088da4e973ae5213ea53ae66d517631666266f117b1d9e8a929eb39fc8f15abb10ea731652f9) (br 140 (k 7 11 0x2bed2bb84fd6c8da97694b88dda4b548662236a1153a58deb97591b3ad66ed0499675f4ed2975894bae3a2ee46c90a17591b2d5338691b2d494bac919d733a9b54b78eb968ed2a294aecc5a585ed642792957d3c5ea531d998afa9ecd4c4f53ae36f9) (k 6 8 0x12959a46c90ad4b9925c9211871b2632768bb42eda234652d524e99848c9d336a89330c43acc428c32ccded507f3b95aa7be63701)))) (br 107 (k 7 14 0x2ed2914348e4f0113a15a9f8d93148c5ac35e21063d90e498934c424e634b127771688737a6b195c923177529d691c650d13f1b80bb417280a525dcb480aa32110e10eb912669946f14fcce324860a2a42e58a9f84be4202bd1daad4f8758f999c6428e32974383ae336f11da59d6972672749b542785f1d52e0eaa78d8a70b53aa5e4ec3) (k 6 9 0x86a943b94a7b04e9e2854d64669a7c76a468284e86c57166a73d8999772343b243b82d9dcfe2b6a6c74a6c154ec3)))) (br 155 (br 107 (k 7 14 0x52c918a5c2652d523a929399193d4849ec754e29699a7c57832a6aa34f49dd2d214fa2457a9c48d3e48d6e619fe2af90ad15af1296b98a84bbc53d86bb45c86b51c9d16e619fe2a24731768f93054f05) (br 99 (k 7 11 0x24299285565b9214fb14242669fd6e53caf5594748c28edea5ced3f1514e94874a7c1fd9b4f8ab543454b0559fda2cd29e2b55e4fc862a14b5cab490b461aed0ad559235b85290d57b044fa46b97685eae4e94e94f05) (k 6 9 0xf1adca53320aa70b242bb430d4e91a0a215da9f1d6415664546aca4ed0a7c556705b5882ace764253310964b1459d0b15919fc86a2a6492314949643157688a9fc2150991ccc61a9e0aaf))) (br 147 (br 145 (br 87 (k 6 8 0x459153f89d13a53506ab999770513d8c90da68c318e9fa183c50a63c6672ed0bbac909213672b69993c7ea7287909332ee0a22d7ec9) (br 95 (k 6 9 0x27c2f1da7b076a7d166b0d643aec5b83f8e2d58084fb544fb253a535da5304ea2c63d1c5e1da8b3585ba2cfe1da6aa7d76632cec3) (k 7 11 0x20a5990523b5fd182d9058dacd0a1dcb3d7c829ab4f849fc20a9d2ec8aa026320d1659a3c8285dc16de314bbaf864a55214150a22a7f2ec82cce129f0ab668559fc4894a9f9087f23c5da542ed3ee96a87b1775f16e356be7f28e998fe5da7c4cd3a3a4ff4f82b1c31d1e212954843fc153ed7))) (br 130 (br 157 (k 6 10 0xa1a7a3561ab716f5f1262663ba1c24da6b7b38a6a1ca6add1663afc5b8b3ccd56af0d34cd4e46469a72a1c86021aa84d0e2a9f) (k 7 11 0x6b15ea706d4757e29d5e50c5ecc78ad3c31edea7a3cbdafcaf5bdac4f86d98853bac53a9490cc5a6b1939534930eeb29ee6611e3fca43fc05662fc39a4c6b93a809da7f0fe6b8a95f94b57a9d875f08b5f83192659a3c499667f0b945afd6e18e7f2fd5621a854d459ac2a590ab731c69b5d3f47)) (br 118 (k 7 10 0x2fcaf17e5784298f150c78aca48ac756f6b1d65283f9076321b335590d46d875f0c321c61b353d478c33f8c721d3d18630ebf4b4f830d43ad97b98c64ae861d569a31e4b15073a19870d5fd1c31e2aaf88ac9486d35435f8c722a8710669add5f3b) (k 7 11 0xc36b8c75250910ea5a7b0d1d3155ba3c27b0d425155b9fc4596b5b8c7559159d886d9d86bf07f599d67495f9093b13ce957827cc7432773322a51e860ff3b99a4d7e22b4f0bf94a7a9993355d7caf88aade9e3a53e18f155fd1c4553e2929ec557f3b6a88adfc2f6b78ad3c7585fd6c5fa4c5fa9e5227caf62d7c23c8aa7d6e5fd1d871d)))) (k 7 11 0x105b7a3c78a3a4060a9f2be8e95f1469f7681469fb7c544fc65f3332362669fbfabf2303368f1529623caf66a42a1c65f213bc9947bbc65157687687f82d4c4f4cd768b716f394a60b478d9091096accc1fc9ea7daa1468ad0c4793f197694382c6e474f)))))) (br 147 (br 130 (br 95 (k 7 11 0x1932f0e95e9928714e749922871976a7c23aa7549723b4a718e86918731a33b8a92b52f45a565910168cee4f839aa4c92e516432028599adc0d69d54972869d207f4eae44e8b29aa244cc86504b22229d9aaa602c3) (br 79 (k 7 13 0x11529e7ae90994e972768ad63943584699dc98ab499cf56f01069a9c56a7b335b9860c680a64c12e5db0d1767689985f19d7c9db4c5dc8c0cebe69a46bbac22d053d7eb74b15250a156e172ed6b8b73b58f19) (k 7 10 0x91b1c30d2e0eec391adc919ae1ccb3202c34dc9727b235bd7c186a78b869a8699dac5dc8cb5a2e2329d2ed0191dbc296e94067a4cd01958c30c39bccc5dc8e335f5ba3c8c93d077191434b96791c056e17a7b1a69328691addaf2f))) (br 128 (k 7 11 0xa724697b1ca0a464ce5e4bcf64bd3ebf0ad15a52cc7710a94ea36bd117295fb0c46447a459a2568f27dd248e5e11f491d36124622e664317a187494cd52595fadc48d2f638932365ca7dae16a5b1869734d6e0a13c95552d135911e1129f63d245554b29123aba4b0d09f4ad871f0854454a11ea5449422569d5cc657eed) (k 7 13 0x2465f9921329197e64c55295bc445099291923b7847511af8c52ee46b70c999929868add2e32354c39e8e91aa61cf6fe27a63c8edf1747864ccc45e32ed4f9193248727d4730e3e177191871d17a5b91f29d87110318cbb57efd))) (br 139 (br 130 (k 7 12 0x23d2f2bc978b74793f3115e1335ba74938a86a93e5fc499875f4795f3d53ba431c9f13f5b4ac2dd1e5793e9d14554ebead8af95a6ea799829541bfab6bb0d54f9372677f2676f4795ea79e84fb245791e4e92f9ba849794b4e5334fae5db1918627c889d2b730c60852ccdd33d5384ce22b75d8b9098d7d3e46b05db0d) (br 132 (br 79 (k 6 9 0x1a21774b9e9524dc7c8685ea4c86d2c5ecee3ed3068d2ce98fc8c17733266edbf8edad8ed13a57976c92b6a5b0e3f19) (k 7 11 0x5dadc5d926d7133465422a67328c935a93116f2b69a9c4986ac653763895a4c6f5bcbc10eb56a97a24d8e21c9330d4f1f0b56a8d563849ad461c654e29c63096b5887331aa31c8cc3064d7d2f23a4d6e8f018e3299768b52325d94e6f1a6876a82063ea3099b166e28e3e6f09d25eed2ee32247193163e87648629772326e95ccd6e13ac511f8ca0c48e3e9709162ad586af)) (br 126 (br 143 (k 7 11 0x10aa36494aaf099b2444a955e34d4e6f15e2f4af918a2a76a5e4d2351a1c32577468bd8e94b25df29325a12eb96484e59296e0d46698d39d841c6420e7a90b24d3998bd3549ca224f632ed146bb13d8ca76469f12e4e91924d3e25d4ec3) (br 79 (k 4 6 0xa7099c650dbfaec48e7a52e72998b9dbe4aed) (k 7 12 0x17649b5c126b59992b69a9c1db370a34cced9b9bc3166e4ac76a6737bea1d9227b19435aa34c3e58a5dc8c4e977335b90d12e811529d29d86af2463a6664b464977512828691d3a6569bca430d2a30dd3333b45b9da7c9456a9873daf8f526691c3464a472514bb9ab7192663b64737b784dd0f5928c4e537948b799ba418cc324d6e53cf6fe8f))) (br 122 (k 5 9 0x6baeca712662cbc24d6e53a3c30d8a53976af1769f4342de464ce322ed9311) (br 143 (k 6 11 0x14b25c4de7627e9613f4bc1a8c27d923156a2768724c41a7e3333232c316d4da322a415b31469535f4644c49b2a67288aaf514486321c63a7d7631d8b23) (k 7 12 0x34ca109f699392bf334b543311262dc30e6eaf62857cf447cdd4ee924630e6e1874b48cd34f84de8eed29cbb0c32d6969b937626464e54569dbc9190e5b9878f57824d6e62d4c95b4e5f250b5126b72bdda27b535d896bb457cf6424ac5b95ea8b146294f3d0a74795f29a285dadca716f2f0bb24d6e53a3c9b8bb5b93743986af0bbbf95fada7e6719)))))) (br 143 (br 124 (br 145 (k 6 8 0x1671ae6aa532b15e17a972bcd75ca7c979d21da84a957e1424bcbf56af44d8c629a950e6147491a9b2b44cc643e9631bafd3ec7) (k 7 12 0x52f06b30bf258c72fcc7634cc638c7a1a667b11963a4c809920df3310eed2663218f435fa7c3d8bf28cb34f896a5d4b49d1c638c7053a963264acc53a8d334385398f1949851afc2cd4f194fcec4dd924dd6a2532b4b94e2369f14ebb929a3cad7ec3)) (br 128 (k 7 10 0x34c4fafc27d8e94c8c2d50e4b84fa1c4fa5d7e5554b4654ec32caa09352564cc647b9792b07ea950ec79182d58f2f498af0b38ca9d8609cd2d1b69d1c15a87266332f0bf63866afc4ca5d7286c8d3eed) (k 7 12 0x354c91da9f08ca22a16a99229c345aa76b1d263251d4fcec18eed8c8871da9f88c8c13e974e95e2531953b0c2fe82a59196a919232628cc8c9d56709f6ba85da21c4fafd921a74113e8c96ad517ec90c73f4c54388ca9d26ed9d8e91bc9f0c7528c74c8b94fbb413f2f6389d0fd5cbb57ebd25e27d7ec99183b54d2f6ce9713e8722291a6e1135159c4a9d52eaf29d8709))) (br 145 (br 151 (k 7 12 0x4ec548c876d0d2b5d863a7ccaa1cca91963a6492af62af91922dc6b96f432df675d86aba5371772b464a1ab2446a2a6c962a1762ed8e5fc65da151b3c9667091da99863add764545baedd2172ed6bc1430cb926b53b3a5646d536b8a1a7c50e3218b2b50d3250d3eed07f0fe8727ece95a86bd63899c651b23663c445bd8699c156f01) (k 6 8 0x133172ed1f28a8b976e3c7c8ed82abc3b60a35529888ed86d7c76a8e9994720b33105a390599abc1d3157c874a760b6f639050c382ccc494929fdf282c548ca1a92bb57f37)) (k 7 11 0xed69869a870182a7c5f95f276bf5b987371661aa23e0b2b2024660b7f4991934d5b4f880bb4d51a69f6b81ae9d24e0a4ad3784c6488bd411eed28299d7eb6127191670595c056e414829f31518630e227cc057f2f)))))))
set_option maxHeartbeats 0 in
private theorem tree7 : ClosedState 218 (0x2000000000000000000000000040020000000000000000000000000,0x20020bf080000000000000000000000000) :=
 (br 135 (br 124 (br 123 (br 139 (k 6 9 0x4cc99cac4ed462acb799cc49da6343061d3662959452baa6cc66653c6a98f310cd5b98745a18932ae77010a29315156f5b999459595d31cafd168719) (br 151 (k 6 10 0x1d6648c752d0d332e68381af6db1d046bdae5619b634ecb5abad7a194399a4c181b1d056b9593114f633ae8647666b7) (br 91 (k 6 10 0x4cc22ca1a3ec799943252a0b354595dac14f30e62b38d83fcb453d16639d28ccc6862328b29e8c87962b1e675f107465298d8a7cb463cc6861274f15da7a0283a2e6747) (br 97 (k 6 9 0x98c4c26e26632361e335a1857d2eee17caf11b899fe8eb30afa8f434cc2f52f1b8c9432bf1b4ce0218b3715c9addc5793153d434bd7c2b5e25796d4b9315fd1e268b) (k 7 12 0x256c2ae7872f357073948738d9e23f572638b931d4a649bc47d13a89fa2e68622c7d18c9a952996a96d53d4316a632654a570c7a188dd3d4380898d0e324ce0e1354a69e8b26a94ad494a6a9918f3389d1c4c6962274f8d844f1ed19dc53662c799844cee95d5c18f13a789328c52c4d3228d6a9995c18f4f9992b18ac7899bc99829e638f89d7e76ab))))) (br 98 (br 97 (k 7 13 0x8bcc5354dcb711360cfea39378fa5ca3a2ea7262fd04b94f3189a3e80d35110938992a152794584aaa4a72ad2e24679266ab51b5c47e8e132cd255525a9175196e264811214c902795395eeb26a5ac78d2e6e4d5378d88bcde86fb) (br 91 (k 7 11 0xeb22c75a5ca6abc6b9d6790f128481579172ad2e1d6973ccf426e622bdf62474528e91ca53775ba41f57212a46bc4f223a91aac35e6288c5c3eca5021d74144532cd1551e64619b4f2bdf645d236b9294dd4d26f4319a4bc6dd721206b18f51334cc1ce608d4ca2cb50e6a38733f92b49a5dd613273039ca5374ca2dae535174a55f2f) (br 79 (br 131 (k 6 10 0x11b099c4de24cd139b9354ce37470fe53a661a4ba3f5135192a28cb34cd9b3b1fa899324593584895a08fd99c8c4cec62f97b9d941578b3cce272f) (k 7 10 0x12311354a0453a2eab1199d8a7ced2f89b1c8c9d21163fced2f89a67371133e9362129aaa59b1b08fbc4aea6737a3a465753397898ae5451eb378bc0c978c18991b31cbe4bc9ac8497c2446e8e9d8f197c4cfa26b4745ca195544e9b3b22e3d519405474bcbd7222f4d4bd5efb)) (br 100 (k 5 7 0x9b538df170459f49b5394546d074ba4c136b55392e28d5eab) (br 85 (br 145 (k 5 6 0x226c740c6695e2de3fdb52f070a3a188f20e57ada66d7) (br 139 (k 5 8 0x206a72a298aeb330ad99df440d4e40e66811464cda681c4450d467d895b5da693) (k 7 11 0x257292073310194df49594b94a662eaadca6fa26295d04899af29c7a0494a9a31c9712d3250ede3f8cd25713538d75351b99cd456e5635e671118e56e2219ac7408a39a8d731c69c442a59a3c84cb1d47352b87f18f8f1af1114e99cd6be4ac6ba0e31f1e931294cd8f6b0d34cc793362620ec751cd4df3b))) (k 6 9 0x35d075c91e78a5c99b1c14697a3875a8d4f1709731cae1e29731cde1d6a31d679a3883a9c39a0e75a5cc70f2d7978eb35e2e93)))))) (br 73 (br 143 (k 5 9 0x9f46d4eeb0b97894b8dc1c31cae37b5c4f8d7bbb0c3eed6b70a5ca69a8d91b839d747) (br 148 (k 7 12 0x84cbd170a361a2e97cccbba5f13054bf4ae3f4de2671997cec4d5194b9172274753895ba495b130116ba5a5f195bbac29b31524e9a88752a48dde451d8f3b9168b9c453ace3251e6a2b413d22458a594d2e591d6a7a144be629ea9f095bbec6b8d7ab8c7a38a731e5e31cbf8b91b4cc84bec84cad6ed3) (br 138 (k 6 10 0x4ac9592bbbb0c116ad2b8df3b2762268bae93ba08c799cbc63c5c22e4ccbefa44c4cc65aaeb26645efa2872d4cd7d559437882668f2d4cdaafb22eb7956638eb4edaad3) (k 7 11 0x485170732acde4be124dd14243359d91944e5ed50d797bc49e8cd8c8ab7a83c6aa7d284a3cc60e1aa3522eb76b8d751d3b7dccc698c32434724295cec7dcbc466964bd8e2434720b2f378ab9ae65aa4ccbb9aac31ae2a57263cbc4cd5663c5efa2334b1462eaa49db4c4ba9628697186a7378979abec4f92f5bbae8a25b4745d2f2324bd6eeb41c4fa668b89f9db4e3701)))) (br 68 (br 138 (k 7 12 0x14f5d4ce5e7b0a76a815e8e4bb5488a5f378185729d3731da60635e933431734d0a76a9e250e6e4dcf54858f3b7da7c29c9731df631ca769a46ab20248a221fca97589ad35437d91322ca3256459bc95c8c1feae1e2a9a6a23776bb0c7d9ae26ea318f4346880c0ceb4d8a8a026f2028520675a6d524acfb405a717) (br 128 (k 7 11 0x8f31c99a94d5266206a73ec4794e63ccc7da66bd979ec539aa40d4a2066ba94c71714e4452e0fe54a9dd6535437d929152b96bb0c294c31c461acdaa166d322efb41e3641d8e2b4991064b9fc9b29a7aaa5729f28694a9a2d4ad3c899b5dd235d861af5d1ae41d2d909eb4f18e6bcce461ea59c1c59b5e762a4fb2670334e2eab) (br 143 (k 6 10 0x35cc70b34b8975e94a6f0eb538eb4c8a326b137d884c1e464cca3266c92cc74a9a83beceb9da7c46d3e27e6e2527911ba3bed035381c4deb32132b2369f3ec4a537abc0d2e28c37a0695a5daec3) (k 7 11 0x47478c846acec95a76ab08ccc478c868695943a3b0c3ec3c627094fcbca88fba28856a9571713112d3b8b87da06bd1f6ad4f8d32deaecec81c5d5622ed761ccc40c638b8d31af3b20717558fb4658729)))) (br 63 (br 138 (k 6 11 0x7b15a4f4ad6a89bc0c28e8efb5c9e29f26e69a46ab147a685fa4480aa535aba224ddd6287477d9231bc518df776bb0c7a8861ea9542861b5e3e30c4347d7e2576b1eb232786f40450cb9a0bd65eb7) (br 128 (k 7 10 0x2cd72970cd5792ed526697a5241cd725daa7b2461ccaf173073ec56d43a08b37dbae5eb7048b3481abdaa40cfb5c8a38da7c5197e51d437589ad1df628daec314e5b8b76993b7d8a7a672314659cee0eab) (k 7 11 0x11b9da7cab30c97adc4de760d554992a4a549bab58615fb2cc4bf5bc7c7d9835b92b5587d9a6ab9d8d53c4b7206c3a38336269f2de5f3d07dab456d7c7dd1d861f6ad3a55619aa48cd9ea546bab466ba56f29))) (br 83 (br 139 (k 6 11 0x31e03430244814daac9e4c5115bccc13ce615e6f518a1a1586fb3ac98a7a6b93d7d9338c82dd22cd80b4c3d56f9988ccce8a187339b9452ce9ba5e99cc65303) (br 151 (k 6 9 0x1af110a92d92e399bc18f4338a3246a9439a6683a06c907ac0c99c1ce62532b27b434cdaeb720640ec6166910c68b1e30326707166d38989eb4e769f) (br 157 (k 5 7 0x4ccfb133639134bb5c1dc73af8ae324ded30cd9996614d89a2df6152bf10ab3699d69f) (br 163 (k 6 9 0x2cd1b4cc99917070f5b187d2942f9669189bec4da8a78c0c8dbac6986ea7866ac7033993610374a032975adc78889d5cfd9494d50d1b7d92950c4f63ea92ddd6c3) (k 7 11 0x13327d9c99c0c6bcac4ce0620b03959bc75a7c4ae2a4ae3e47c69cae52414e9073819a6cd99adc95a3e0f190a3f434ae7a46c69cae5235e664ac95cf415a9125cd395ca431dae2275d335a7335582ce7b434cc399294bcac9ebec4f68695bad875f))))) (k 7 14 0x266a511ad513d528a537c5c4cd4a6a8c72f65e7b08faf8de8b91b25d3b16b232628d92f6f2b95f45c6b90c9895eb620eaf1318bb5cc799aac8b95e53446d52eb3ed2e15d1f4cdaec30599bc66a16365c98e31e623ee5e2e66a2370717ad31a634dea59dbc83d6c862a5350c396a5e9a80c478faf50ee1df063eeb65b236639aa712b863bed079989dbec9dc1e3e9f))))))) tree1) (br 131 tree3 (br 129 tree4 (br 123 tree5 (br 119 (br 100 (br 143 (br 132 (k 6 9 0x11126305166b71333acfe4155ec304bc153e52d053b50e4c56f3b16e1d67f4391b11b25d8ca5cec8723288bad2f2f061a7443a4dd62ed4a34c75a4d2f17) (k 7 12 0x48ca6a3a9dc5c444f21669743d2c48e3224d775b494d153b8bcf48ba4e445179dc8451cb78c89334cbb1239ca42af8bbec2474b4b9175d98653444c8d5e2ec3fcce623c469c8457d2c5bcce761772d4ce3a51c2434d56d3f3b0ea57b0e4f05236166af29676304ca274bb8c92349ca6a473b24e99c767a48d3b475370d)) (br 118 (k 7 10 0x17e90c8c306529c91d90c5c9ea431b048d5f214c62e49cb348c5c98648cc632fb139989279084ce629b2be2e26cc32869cabe47050a5c8e66036a673d98ae44dc76364c48db1a4316448e4298d2e4f0d12f10f4b8d8ab9392b3d89794d93cec5584aaaea6276ab6989d9165349c6c4988334c38a4e632b4b843cec43cbd6709) (br 98 (k 7 11 0x2de5e12295485662432912290cf52f090978da4f0d0954bd3d24e1873dbb90c591435367b4b86c8c2048ea4652286722b6971d29ec8e8230d1d9085ce52774f4a6849c86b68948df62369314bada664ce6e505219ebac908369d7419ecc61248c7a92d48e7b3186c5c328ee23a61c85fa45ca5a4f2f7a845e423d65e974c6120f5a5c9e8e43497bd43f52e59c265311) (br 93 (k 7 10 0x4bd2b12625e9dccd3f2724e49e8e0eb9dc9d1b4f90543493c265e12982a132b46d6f1d24e5b85fa4c4996f2ba3c448d8fb75890a949dcc5a655c98c9d1ba18a2cc4addec849319cd8486cb6a63acd350c60a6275d4e8e25eeb34cabd0c498fb25d6f5394845484bf12ac7a7627d4b092a69793b4b53f0509f5289f60c366717) (br 148 (k 7 12 0x4265612aa98bbac958eb8bccc2fd2230d164b89da5d662555234d57271177d8b72828ec5dfa4bd11476131b1278e91d90848c9d1b4ce3248ca5a4f1746c74a368ca048dc85117e89930d33242fb263271333d9aa49d87238285b9318bbac5c91168a949592fa190649a5e1234d3314a5dc5952e4698c9e1a9d) (k 6 11 0x42a6b23183b2a768da3a1d2ada47194e4aba77218bbf452d3108568a962f0914a8b8591a657d2c9b91c3448d71508a6d250d9081e573237882de9a9cc8d2b15227d6924d1669c5c3fc9e6305)))))) (br 118 (br 132 (br 72 (k 6 9 0x29497af44ee4e95a364752b49e82ab080d04790e6a15e824d2f2f56b4c505424b89ad2d2f4f57a2251556c641574b0aba5cc4b3087a586b21e4ea53993b0d75320cb311b8ca4d2eb5) (br 76 (k 7 11 0x1531a45bcbc4ad564f515294978b8afa5765476765253d97b4c8b8ad4f921558694752f5a8a4c444be2a8ed852150cdc8b9022aaa4ab622526425554950c14508d32569328d694b93b45c5091f2f5a495ddd4a2771b59a2b19) (br 80 (k 6 10 0x7b2cd0f2f45c586821a699a1e5e21e2ea52366b90e9388ccbc4bd4d1d8b8870e6979da4c99905939198d9270bd8ca6f1b97898a6f1b50c5654a44cce2e9f2565d95e2c3198dadc274a38da4eab) (k 7 12 0x5a430d2f5ad2c59c644b843a956a5f855a9a89126971565a92ea50f64b93352dc50212e52967198089d9b413f5330c8b9be67052ac6184ad4a619448197ad458656bf988972d497a669dc9c55c6c4991f56d4a98cae82b9)))) (br 134 (br 96 (k 6 10 0x2e461ce44d88bccc9e9731b52987311725592310f3346d4b3b11110594cbcf61ad0e4f5321fc91d1d564e49cae53e1fd8727) (k 7 10 0x24f29246415239d882aeea548e4e23b1b0ad9194b2788a649391b15a5fc9e22247212bc10f1b5a8d54dcc51d0935a95b278ca844be829e9459991f9ca4e244a123645673418c9331232794882c9c8da6c28daa576731923646cde46d36a5cf449daaa6afe62b9)) (br 130 (br 96 (k 6 9 0x4bc8d1f2ecc723e9da57571454ee2e10d471ae462e5298fd2c918f64bd0e23c91a3e8bae53e2473761ccc51d2f3d9331332343959514a52e556156af29448e66b94f8a51565ca7d8727) (br 80 (k 5 7 0x159247492a655a8b01176a589993c44ab9578aa42999372ae4f19091d244dcce624cc98bf632b9) (k 7 13 0x99a4e4baf44e92b49d56b514aad0b72acaf30d2a0c79088fa49a4958ab93a5e88c640c393ec492b493330893186732ae432918620cab57a254ad127627aa5938af2dd3b49da24ad214b496cec47d5e4bd4b2788a644c6564c64e28298c9c98cae2a405318b93b5050146449eb72914d99cc63e133a4a52d124e4e6670113999cc646b9))) (br 128 (br 141 (k 7 12 0x2d491b04564f29491216e7921e76a516e52e462ac879d833c8e2e27cc755c47d214393e9797b5c9da2e519171564f9e435a3e87a593b55d179e9871fc21d3249a965dad4a10c54993e5b92b43a5e5eb909f24687a58d31fa5ac8d3b9e95348e5f2716e4e4d38b9594e450cb4ad967199791934e7621c5ca7e46cd) (br 139 (k 6 8 0x13b5c9af4b2ae4ed45a5c8448e9619a57a25a739246336b2a2a7648e63332964b9454f4a2a7b77528fb60a62445af244bd34e4727) (k 7 10 0x4bc42ceeb7271432b0d7998a3947b1b5d3b9c93d19b394be4f2327625e5a4be722634b95891cbc4ad4a57afc4c68e2532328b474beb74b93c44638d39c93b9393b9989f1e44c64624e9724eaf9da1e9651ca5a333b9086ba5cc797891a1c918c3b1b5c97987454c5471f))) (br 126 (k 7 12 0x123246889ec348f297224474c3559764655e9d2b4262534a5cc6f28924f49888baafc6ba4e2fc6ba4f633ec5e9e6634b0a0a967693a63218ca844ba46586524ec9d815af98b4b4f47d957298d898d6494a2e4c6762bb31286474b12e489a298cf428f2b48e62bf8cae44c6968fa5610f4b293212fe4e17293aac91a7e364862ec1) (k 7 12 0x66d4c8ea4f4712193c8ca5a4ec3123a7a3a938aba094f9c852e9e93b4452e9f4158652584d10f2892fe62b928e559862432791b049492f2b71d90828cda53e3b3114b4894b51ca5724a52160c5c336728d85192ea59784ed4799d8493cbc5059a9792f4ed17a5ce4336a6918d72dc9749e5f1b5c88f94799d8499a4f2f4944be9635d27a0c6d4319)))))) (br 97 (br 153 (br 130 (k 7 10 0x91cdc9aa472709f13e6721e4e8b85195e878fa245fa528fa4c4fa3e1deae48d6e29b450bf51cc62e152529644f58f91cd43a6cec7aaf4b47e4f0116e8488ba4e7113e4396e7922e43ad57205d3c96ab9908b510e3fafc26b273390e8916e52d2393a6448e4e8b96ea9808b74ac26a7fa9a5e2727f91c9de29d) (k 7 12 0x28e4c97a49e328fc8cfd098a4f0191c342fd3a2fc4ae2af184891a74c586c744353a3060211657d3539434fd0b4a46a530603194689d18b0d18a52d3b0902751651ad2a5306964e647015a82f420d5ea584a7449c98d5d160ef57519230e61d506a557c057f17)) (br 147 (br 143 (k 4 6 0xafa5a33111477dc744396b4acfb3f95f05) (br 98 (k 4 4 0xaf0fb84c74558ab9585aa2e4711) (br 138 (k 7 11 0x2468b3ac3ae0a751f624443bacaf17e8bad92310eebb79111d6fba3a24ab8bf17e7324aaf90835c14fb21c8f222bf75a742fd224588ba8efb75a4c8891117e93828a9c15d6474a9997bbc165619b1d51df63aca1e4c759d4cd0f13ad2182a2e467f) (k 7 11 0x1230eba98938c92f908218b29a9fe470526a9894a6082feb72b26b23458a5304a0c8d5f170bfa9947a58514b3052ef4ba18334948b9597d59ca5a2e47111d6102a9295162955e45cea50c8b246af3ad1224705444fe0f159c44a510252bec2191110cfe20a7f21cbf45c8c5fbad3a05fa94e675bed2729)))) (br 87 (k 7 11 0xb1c74358ae15c3150190d6e8620b1517e57ab8c575c5c40515b79012d4bfa389b90da3c56c6434c54548bc044062f5b05fc460347a5c8c84aae2a5d6414abc262a10e8f50c8b8fee9808a5c458b2b2c6a5844c1444c650610554d148bbad1d4691122282d151d044c4505a5c256b1f) (k 7 11 0x6bc7c47e0a1598a9ad1f8bbec3388ab5c5e09d3162e43b78808b562c5cd613133c068e21c82b5e3f2309384a0a8fd5c8e851e3b159b8c526e7f26f6f14b4a51588d1e46093afadc41527574dc88d1e5624c24df682c545a9f6c58b825622696b547c5c212b58b822696b588a1e3eeb)))) (br 106 (br 128 (br 147 (k 7 11 0x44488a7ca1a5252e22ab1a64f929415575322241511adcec5f882d0cfb4b8adc6d6354d331f6b34388b166974fcbca189f99c5c478913f48bc840fd5dbaccd3e22c4cd743fd049cacebacccf616a3ccf50512e4e8ff212fd5723) (br 152 (k 7 11 0x4da74b52942d6722f4a574a049588b12b2f8f62d493391465f9a536a1246a7a5634855a74a52d5d22aca594a445e8fd53d3d5a8bd22e48d2e78ad53616b50afc91a7ab3668b552a242b91b4bc69c5cda47c5bc8d290ea44c5e66b9) (br 157 (k 5 7 0x1232562734b91abc8b94b91b4ca68af5286ba7cb791ccc12ea5b4a9a45e471b) (k 7 11 0x49a5e372f31eabc5c8b87f4b91b27a3fc86cab9c8c59ca5a67479191b4ce5e1414b96f2324a21cb799cbec60938dcbca3b1eabc5c3788da429745d3e46d335bc8e9ecd11fa189096eaf1475594647d2e1ec752726b57d2e4645c5bc8e660fe99c8c9ca665be9f1713eab98e23e874bcbe36d711f46e5e8b88dcbc3693352913175c95f45)))) (br 138 (k 7 12 0x13347ca7a672311fa3956978d1919118ba247487d99923458e98b9329d0d725e8650e3e1a6639d7471d72f95a4c16f1da98d130eb18d39b8b79985fa4cab93c743f96e93a6f29a388ca84d13c4789a29d0c8a85d2789fe464e441573311a29d8bbec486469788dcbd270d) (k 7 10 0x27d1d2c32f11d16b50c6662909e305091a863268bf4999321ae52c65f6445fa49d330eb958b34c4eb93c144ee3623699c6552fd0fb4ce4f0d49ca44393e34d4b8b89f173177e843aaea334d3349e0a19a3454b1922e2d63245d522bda2fd13e4450e5bc153a47446d2f2f3f431d274b9664869a2d53b3ec5bcce63050b990a222d5338cc35271f))) (br 130 (br 85 (k 7 9 0xd32872128f3928e50e9f4b15ea3cac91a4251d21a5c5c4c8504d6b56b88731c50cd649a5d4a286c128e3fc8d5f271579594b9187f1529d28e9393ca41275307569d1e562867f256a19f74793927256d38b943296d74743fc9e4715) (br 91 (k 7 12 0x31c51d2f91bac47e824f8eb97ccc6388aa7323758468f74127c63cbe667512f90846c8e5250c27a6b51dd663c8e2a2cd23246af31e3e4bc78d944a6ca97d251f262d3965476b25e9e25315e5a9162be2e8f90c7399a748a88a92f2b6391708e4bcadd693163418fb08e26d063ad2f2b498a5c7c3451e55e5245e8b2ba192945c98c7c75a578723e1ece61ed2f41d2c97bee66bb) (br 73 (k 6 10 0x99c9c2fe4e2fc5f3345fa86563ee3f4711d9584fd6ceb93893a675b4c63f3b2122662a7d899d6d31267158f888d6ceb1f7312671593cbc10f5323502267155c8bb4787588b2f2631d1d28d27d3b17) (k 7 12 0x133454fe34c8fa5d1211ebb8b9bc7d83fa6e66166892ec93aba999f623cb384a765e7b1424b82d68f394bc93c451f454fe49d334543f5274bc7d12264fb10144942b523e99cec404d246c5c35a8e3fa3e99cbd3a8708f4485cc7cfe26cf15d8749733122e99c04f14453a9f)))) (br 94 (br 136 (br 128 (k 6 11 0xc791a573922ea0c6c2c98f270676992745cae28f2746d1735a3f4b2465563646d2796ba43d51a4fa8c8da4e929278bafc2828bd55158d9192fd239386bc6c496aab0c9e5b2f) (k 7 9 0x9951c8ba4a28d2f4cca4a5a82928bf3062e24ad325ef14cc5411b2947e2efd1564bda6789531374f931a0c5c52da64dd4b5f9e32f8a89297e78cbe5225f1b14b13f3797b4c4e94b44ad44f9668abc63f09)) (br 132 (k 6 11 0x4c480da44050e4057e4056b4b050d85314e89aa858b3710152a631915b4b8a352a2a11e9745451a94d634cab629762375b2eea54c4eb17f1515a74a034d122f50d352862c6d2e75a1d2741) (k 7 11 0xbf8aae451a3a60ca449e3ae917693c6447dd247e322c2b9282e930652fd1ea9daae1eaaba8cbb146d38a85199ad39c848e62a327698b4e66277312464ceab3d2473924a565699ea6248e734d2a697866a24c146ca455d59669ae48d3355e62262a59dd063634c1a73d359d22159a5fa4cab0934b87e96b534cce669a1e4f01))) (k 6 9 0xeb2131b2b51518e8dc7c2b63625f1b8aa3e9313925f2b758b510f2f09b91926bf8dc0453d47959218b898ac6a1d2e3e4265ebb12bb18f5426961ae84a1c84a5636c5))))))) tree6)))))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000040020000000000000000000000000, 0x20bf080000000000000000000000000) :=
 (br 133 (br 131 (br 143 (br 147 (k 6 9 0x5b8b731d265794ed3105b19050876a96f633987dadda6334872dc64a7d6697076cac9fb195b69869993551db05506a683) (k 7 12 0x14f2a625d2316e839593e4ac9f5dd8c9ea5a9c9ae2c72116f39a78fd8e83dabc78a9ca7af43c59a5c917578cd4bede4aec6b7a2b4ca993914d9cb36c64e63a123b7d6d530b795a5f63a28fb9db1c3b67248cd30c7968ed9cd8dae3f63a0f19ec8478ce69e15ef12f425a97808a3334af78bb68b571ae276b354cc3a7cde13ea31dad71419d93da7ae45993da786f53b352f1b)) (br 151 (br 147 (k 7 13 0x5b869a27454843f1fd2e1263f8e6b72429727d9c399761db0d35d0625c5ea0ec6192fb99897898bb919dc5cce6578c92f4feb3126167414b9a60b1a5caf769ee46c71662e5067da4620cb720ac95796b24459dec90d8d2e3ed235d83dc8d8e9f) (br 177 (br 107 (k 4 8 0x5a941908d3b0adeb94349192ed512e4993ec7) (k 7 12 0x24367139beac2c524291a4a414de4ad256390d3143e5a74ca0b5557d143153e284c5554a50fa59e5a9f7692520a7d1454c8a95160b55246c55b87d28a3ed54a1435aa10ea11332f92b43d557acd0e63dc27e1a4aeaaaf4183bd765798eed21a6397257d052e33463a9443506518a539abcdf3b1555b90d282d3a653b64923267675557af5)) (br 183 (k 7 12 0x3547ba1c7bd3517266889ee4ccd3acb5ca6a928aa7299c4c648b33dcc75b9414e5335ebd45c84892344cb33dabc930809bd5e63a95da15e912036d6a869abc34cb234cde872434d415175b87aa1c63c4d7b45) (k 7 12 0x3c68b6b59cb3d3c5149ca5aa2be4f5598f1958a2be62e5443e4809d69a2f475a4cb4adce43c6263c5a74563dec0fe579dc419f6514f191a7cefa7834ec29aaec4f96f8708744d3e5155909a409a2b95b9fc9d9a691b1ece1a67f2be8e44c899fcaf20c63b4ed7332f62f6870b2378b35ba0c29eb93d4d739a4ee635c4de9eb32427aa76a3c18833ee66f7)))) (br 79 (br 119 (k 5 7 0x1630c9418bd3fccc438934b8932cccf1b12ebb24617c875e956a3) (br 199 (k 7 12 0x28e31e47630cd5983b66e43898b1c8d8e19244e468ece51514191c854648d77570963d49e53d3b44eae156f53396319a9b4ed13639761924166e53d564310a668fb8aa8c8294f55925456768357ccc41935358ab8983b6a7935ec90d8d2e48cfb5d89b90d2344c9363c9ca7a6625c670cf332983264e675983c52e416465597d461bd271b) (br 167 (k 7 12 0x1772322691913bdac64dd6344d1548491bc5463c49ac8d77570f1908ab4dcfb8a84d906aab364617acd3d45e9f464b145cbed4615643192a31055483eb44a58aa0d5e5dccc55a4606b4b977232188759890a5d264dc5590c851923e9666f51c6c3c4994b9f63255644e6e20b0122a90bc455d8486226ed0c959a277b2467d8ab57ccc91aee6a4dd1b082de56641bc489aad0b27) (br 191 (br 99 (k 5 6 0x16349cb3a6e4326e55c4c37a4c44c35ced567da6ea3) (k 7 13 0x2664324c43acc27a66c8d157a87dc5676898bd32455864cdcabc690c1f6b344ef63ec41aaeab99cd4418c17697a6488344d56859385324e43acc938d9fc91923c9af62277b2264393821c3f27139a9c8ec6156431ea9d8a993a0e66af24e49a267d84391aec4ee8276855ced538b88ca2b3b0d69bc4e664ec878d846cdf873ec37c8ec6a3)) (k 5 8 0x4dc20cb3043469f4997c8518f599aac99cdd924dc9bb0421a350d2674945ddb57))))) (br 119 (br 157 (k 5 7 0x272f7167570abcf5665cd271b1260df5741d8d33) (k 7 11 0x243394d53322a8ccdc99c8c495336a8b348c91ccd6e48d3d1055b97b3924747b18971bc6a9335ea1c9c92399ade9ecd27296a3648c8abc57a4b4496733d25a436729564bd45b97a7a89990ed5121415424cd52b724651aad5e13382adc45e42d52f44adee0be36ab5cd14256362ee722ac2ed328bb26420a1c09773928f2d8c8515399bbdc91d8e221475746da31d)) (br 167 (br 55 (k 7 12 0xf734c909ccb946c7d9e27b89cb4c1d8ef333dc7bc6df2ab2465388aa8d6357a661d54529cd78d851926777bbb4454abc85a67b8c3aaeb1abcf724278c6e7a46e6e0ecb393e66d5051c4c7ba662ce36f5538b19668bc5445d46899ef390f789c843bccd5e22a3f6731d2267bc851b4bb244951728b23698a0a7a55b4c279cc3face367b8531cd671de66b7) (br 87 (k 7 10 0x10658c9bccf1e34ef67710609c4f39d4c06b9cdeda71713349cbe49cce1d8314ce44ca32fe3c99d1cb73ba2eab17b3b97b58ea655e2e598a9cceee2ac8bbb43ba2eb71a64ce6ed52c9172cc39a948baac789574ce32d59a839adc4bb543baad0a87) (br 63 (k 7 11 0x8987343c9d2e247275b89724c4ba1c69a46b727d9c0e6972ae4e8d967698699aa87073242d32c87342adc9e2ac44d56a710e9d9565acfd1687ba0c66b4d0ab713d4c559335b8f716e48f167d35f46266475a6b7bd9dc25d7a14c6b3550e25c21a26f75591b4993748cf70428ac43bd95339c9c7e8f268c6d6eb3) (k 6 9 0x3ba2ed355a9c48c49a1e4e49cd3a985ed4c9e51cab3b89ab4d1b8ba5c13c216ce486a727698b393d7649d532a64f237174b9eeb7)))) (br 87 (br 207 (k 7 10 0x44c7ab329428e8559899cde56c91230e6a135e5648d8e5bd5759b549d957267771a634c7399d1e5634c25b61b7ccc314ce35d5e2eab12363841cce2eb713b598d595869d14f58b90d58c95a2f453d6ee0f16acac1f34569947172c9174ad3358c599473b3d50a87) (br 199 (br 91 (k 6 8 0x7b26e939ac9ba761ef2b37a2e732568ba0c4de8ea98fbb19171ef19a28aad647dd8d539387320e7733) (br 85 (k 6 11 0x27691d5cf709a9365f19c6733107270e61ec7313834666731f9374ecdec72669393356d3b13899a0cde24ad34ce8e770831cdef2b1376985157baadbc9e93baad5e6717) (k 7 9 0x48ca2d543c672d144c5198e484e6106812667376a941327353899a64d60e72b08321cdd333ab549b9328b8f77a89ba8c9b898a33dc39d8c5061b339db2489868a27376ab062323aa944cdee89b267634d5529521166f712376b3469923324ed1f8d337c4d327b))) (br 183 (k 7 11 0x14169947470b75c93a5150551d57330a344e6ea38c9242b799dec48d33558d51135de66ab1f8b9d1489cdc6a91355cccde26f231555264e4168b335bb1c0d36aa1e6e1aa87246699ee8eb324a48490d045b9662dd8f399187b9577721c3c68a31e82b7938d32428293c484de5bb1e675312d698abd6444e4b39a9889b4e6e1458ca83611ea44d52a2d543073a7acde6717) (k 7 12 0x1230f79a9da91b54c914a266cd414f76a90564ddc4cda74712b26753bb9a32661dd4d2ba3aaca99a62463b6264324695b4c9194a0b396ced9231d56a3ab851ceca9c8ec635cf50abaa8a352a2b3b28f13999bc5994a4cc3b3467720b2b55899cec3b6ae99c4c69967276aa1c93a6634d33bd89dccd8e2667326e50a1a8395848ec67bce495c848c9ae9dccea6b7)))) (k 7 10 0xb391a36f51db130b32b8b343c9c4992d6a8d35eb5c59d2a908954152124e99d157249d336b8b3a55ea4dcbb26f271213bccd9ab705e95cb74b9f6558fb19a89aae661259c95599b34aac9d1391826e66cd44e6ec7))))))) (br 119 (br 100 (br 145 (k 6 10 0x33c3c4ec0c90abc3fa661567f186670ce1e4155f472068790f2bd6e7712f4168a4e66626e37371391eb2f8194f4be3653c992d61e97) (br 96 (k 6 10 0x1175593e832cc559cc9288d8c88cd5d331530f3de8a27c949fe9ec321a1d52a2832d4967a27c4ca2e9797bd451cf64f8792edea1ccaf27d4b3b) (br 82 (k 7 10 0x11ef709a94a7a152f721e97499652433d4a576134bd2d4bb0e61cc8555abd121765793e3a50d4bc8486c453b69242242737b8b328673878931178ea128f27e375b0737b887c5c95a5a50e52f75789128484c452e2230343cef77) (br 75 (k 7 12 0xa7d8c832529340c81a6c1bc5bc6d0f3991d53e0614f90bdc44c6ca1c3d26b929e45d0621f1739abc4453250d4f2691253e524a94f20cb1a4c94d0e7af504ed0d724ad8a7a88dd0c87d8e7b0911b21f4325ea7d8ce6414791778ba9f1b49d6ca791badaee1cc4dce71d119a09db3b0bb8ea528c88dcf6434f5c95e0738d91b87cf44ac66120915067a4ad0c9ecec88cbdeab3) (k 6 10 0x49c3c49c6c2acbe3a847bdce6af061cdcfe1fcb715256d22678781cd22b7039cf52f84cde3610a91186245727a9fc1cdea8f7b8f75d874a0b3728e9bbdd5eb3))))) (br 97 (br 153 (k 7 11 0x78cdc35e0278c3c3c66e16ef187c5435eaf41868c14b59b880d0c80d361ea51193c70e20cf129f0524ab59b8f149447d361ec123ab18b2ae24966e43dae5be2c439ae5bd8e9e15992925a7d1ca0a5292a7337b783fcbc7494f94c96cf23) (br 135 (k 7 14 0x3c4788b588994bd1af2b14f958556ae92b44aba9af14466e28e8e485113c68715101aba8688847d5c90d0d114488f4992126f118a880d5c94c46ee173214446695301a6a94495119b87325a9bdee8e1bd4711eb7a1acc0ce9f1468f3a841abc3c4ce9f06751a3d124ac7bd1c3c4864a4f72d86751cdcfec129ea182dd3d435b8b70ea5e99e8f23) (br 87 (k 7 10 0x1468d2d6461619e9d55747112609053a51a0c19c9d4609d29ec95562ab394956b3711f5b821de25ac8c478ee22b2543aae8f63028afb94d3d17a18aba39154e4accb460d166ef703f96ee616ef12d66e23e205824de2a5b11f82d8d061a3351e34d21290a949ba2ec126e1a3418bc555757) (br 123 (k 7 12 0x21c4654190941928f128afb9a8851bc5994b731575b96d1c24c438ff8b1cc8e3786fc395720a8cd8d0614739515f72f1660de734987751d0c3b8cd56c7893655c5492a52c1222b58f294accfe1ea6d2b689272a2b0428a9139acd0f37) (k 7 11 0x23e2eab09ac54fe20a9f0ea6f338ef3707397a8e21d4761cb651ca3e6c78e1cde257475596714559d0e6bd3c4e48aba51111ef13f945272a2bc4cf4791827c87c38dd5708759c43e1c6e24ab52aede730eea32321b60a2cd237899c66888d14b9ce6464162a444f11126b1e273599fe6f03))))) (br 94 (br 142 (k 7 12 0x4cd031414b891558a18c8b524aa926e9988824d2e59bd5192e5e2f711b9194a1e30f14a91ccc91c6d3a25291c3c49c6d2e5dba428294c3d2310f4bbedd25044c972f19ea4a2947dacd238cb34b08e9a0847ae5e2424e92464c96b1950c145281ce2e9749852d3d3ea3) (br 157 (k 7 14 0x10f54ef6b19768da4c831174461e8d9cc489094a6c24a68243e024be22a5087a4ec62870f39d6c0ff1b4cd0f808fb4dc74c3e1288d343990643e66c104bdec4256e73878ab9739bcf49bba49bcbe36b3) (br 132 (br 138 (k 5 7 0x26454985112329119a099a0c665e5854982a84829334d67a1634cd6e7321e5ef1) (br 89 (k 5 8 0x25e29f455766f031ae51d5ca185b9cca39bc3c5b8462dce627dae3c429b41296e6adcdd0f1b) (k 7 11 0x45c8bcdc10ea12de372f20650e1f2b2ae87ca410f1b43ce62530f12f3ca531b4984dd5c45e828ca6f1b43d4621e7321e9344d6c50e7a8b874cdd3d8f887cf6524dcf13ee5e222a13ec74c3d1226f2527b1f4bcf74d20222522889454d54229f352033d51488d26ee18e931414a61e732924ca8eb63ec889433727a74c3e9aa5))) (br 122 (k 6 10 0x608c32523317044c8e022ad824e44dca42ca6b4f4cde27d07ba3466a5e324661e4a561115a6915a094f9496480a533511e9b78a649ea4a4952f8c84da8c63cbe22b5) (br 102 (k 6 11 0x9ea5a9cc0448983192522672324a94c3e0248ced3ec919da7ddfc878edaba662d45e324652978d3c247254b491ce6024b5e210efb142ed1394f541bf88e998cd8c7892594892bee3345) (k 7 12 0xd64cd0f011054bd42244a560c64a19259b91b97c449c9258d8abcf5378792546666e9087cb443cf49ccbe024be223dc60cf491cbe3210f82a2220e32b521e9949491ccdd363097a84c18c9374be224bd058092513228325464d36d182919f49989387a95d34f11f48e022663227b0124719b68aa8f31526a9cc043dd2e4ca2e7dc644ced22af418aa7329a79294668ab9)))))) (br 106 (br 157 (k 6 8 0x7b88bd0e1e730f71a2c7106af5288da4c4d98e734bda4808879cd333d8ad2e5124052152d343c58e1ce1e5345cda636b3) (br 162 (k 6 9 0x202535e2ad20a9491b43acc0b54da3ca5508b554c7440549203394654274952af03aa863a94a3226b0f27b198092310eb545e42b9) (br 142 (k 7 12 0x1224db44548a18aa462452e52adc3b52e28491a5cae246a125c689da833d8275a2345431525c96a32a521f2355abc345124452152ad42d297536e24e5330fb48ca519b088aca481a374914739688919fc9390ae453e1e10ca3ab91181a36b3) (br 167 (k 6 9 0x12520b7158450c65210ab509531116e57c0443d2e3c55a152b721d5e484f159b34272d18aa52584a18c91b4cd3980849c3c3fc8e42b9) (k 7 11 0x9190249542e9097d254750c65210875a91592c4448e722cce643d1b4b8a3c8e070110250882a5ea18c89ec3c9ec6c91ce53380a236d093ad841a1c934b8fb4b4b4c654a14750c65214462a2646f2dcab91d8c55d538ca02142e928f194847da66f114d92881c8e6701ac8439344c8b791d545b9e443a96c6cd))))) (br 85 (br 130 (k 7 11 0x242f7286a4943abc3c91c0c8190fba8b578a92246b9136a91127d9da50e2ec157d1450cb3878f7166a1c3d4a3048bd3421d8245d21a6a0d5f3b16a43caf5cb5c4a48f2952e51941284f154847bc56a1175ca8c8b85a48d36af31da31d15e1578ca53378198e2434d25690d0e1f09) (k 7 12 0x12351d5715759d2a90b1c919664e9261e67a14a599cc977482cce69d24e430f1156392e438529cc21ce649a5e7a24cb348e431b04f55e953a4ea4944a66f094ec0c4762a40c934b947598b320ca0c0d4af70938da061a2c712f1b40d674a89b8fe3052f1b23a84c0e7a51d57246af29f1b90915173450c7689731d425461431125a9cae4a0b05eeed)) (br 118 (br 73 (k 5 10 0x284b523231c28d7263e1e0a5a9bc7ba0c4060a2e65a0c746e128ead4b98ca5c7ba66fb) (br 79 (k 6 8 0x66c2459906204b94bcb45089bc6d2f2319a509064bc6428e66fb09d668bb40c21d83335c84bae61305) (br 82 (k 7 11 0x3b8e7372c681a5c1ace647a0c3a8839d8fb176832c641a0691a5d3220e2e570a1346329093b10263b360246505849bc18e5d9bd47072a0eb484a060a2ecfb1e48328439a06974c88325cea7b1196688fa5c832cd339d88dc64819034bc05722371920699cde1287) (k 6 10 0x96a5c5992f3722afb23a66c8c66859c644ce0a51c05722cd054de126f27623dae6690508f59cde12871ae2ed339da3a466127b03698f6320d034b8d12128cae62a2e566b7)))) (br 145 (k 7 9 0x10e31c1b90e974c8c729e972be52c50b54961e2d6060d6a7a65252d6362c633c3caf31c3d85a90d370399a745a90667c92d14b5819452d6360cf03272af9995b1074f60c6b93e1e19a9b136532cd8e75) (br 89 (k 5 8 0x125879ee431ee132c521292a7484a4aa79d61e730910e70f3a8734ec0c4652d4ba6e1ce1f1b) (br 138 (k 7 12 0x9b878334eb0f21ccc31d2e18e970753d92e3451f0fa184d9bd372b2a793a62c3e661bc54a5c78c3ec6730af19b0f3a9437b9634cd7683232266752760a2e4c52761f030a7ccd7624236aed0618f434ce1e18e7318f5313284d8d2e93) (br 82 (k 6 10 0xbb18f4d29ccc5a87537a6e1231b3dd2e50c82a5290a229d11e99a8675879cc28a9743d37bb85aa5d3713b0fa6c0c515024f499a430186a522c699bdcd623c74942689cc4b56aa293787ddcea83) (k 7 13 0x4de528ebc46893747d2184c140e7438493b4750999c3cfb010dee6b16abb41810d09a1909b1a7431d32c539a06222596522ed298ea6505236874987b8a7bdd53bd8cd2d5764bc5aa048fb1a0c46cb7c3e863dea618eaea9e992d487c26c6730ad84839c3d7243dea9323a13ab584c0e9a236a1897d054fb19cc1ce1e8da4eb697))))))))))) tree0)) tree7)
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000040020000000000000000000000000 x.val → x.val = 114 ∨ x.val = 101 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x20bf080000000000000000000000000 x.val → x.val = 103 ∨ x.val = 115 ∨ x.val = 121 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true → (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) → r (Fin.ofNat 217 101) = true → r (Fin.ofNat 217 103) = false → r (Fin.ofNat 217 115) = false → r (Fin.ofNat 217 121) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h114 hmid h101 h103 h115 h121 h3 h15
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
    · change x = 114 at h
      subst x
      exact h114
    · change x = 101 at h
      subst x
      exact h101
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h
    · change x = 103 at h
      subst x
      exact h103
    · change x = 115 at h
      subst x
      exact h115
    · change x = 121 at h
      subst x
      exact h121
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

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := OMA.GreenFiniteCertificate.solved
