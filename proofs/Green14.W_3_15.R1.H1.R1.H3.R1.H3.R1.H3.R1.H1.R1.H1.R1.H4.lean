import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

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
  let p0 := Nat.land x (tiles g 0x8620200000000000202a32000000000000000000)
  let p1 := Nat.land x (tiles g 0x201140800002000a00d4080b00000000000000000)
  let p2 := Nat.land x (tiles g 0x599788ac4ea0200020f108440008000000000000000)
  let p3 := Nat.land x (tiles g 0x15f7fa2400411304f9c00c10c0110d4f7fef700000000000)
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
private theorem tree0 : ClosedState 218 (0x2000000000000000000001000080040000000000000000000000000,0x2497f100000000000000000000000000) :=
 (br 101 (br 140 (br 144 (k 6 9 0x11f42c5e9524cd16d723e285da4c60a41c4eea3237faec2ab3382899b0485a5ed22ab05988ed918ff83a7d0f) (br 154 (k 7 9 0x46c5898e34d7b331314fc2c55e8650eea5a55329eaba8e2a3c45fd4687ac67aff1414c5720d52153e89588bd10a9f50bb4988609431b44e2a26eaba7e1657d4342cafc4c556b71799c142af1731e864e6262a6a150e66f7) (br 134 (k 5 7 0x3fc8389dd8e471f23b3d0abd0677151596554af7) (br 139 (k 7 9 0x176712e42eeaa25573311ae5d85290a894fac44754a4752aa124e294874de7647e46554a5162d599bf4272ab25a8eb1d4af72762ee6611d50d6d2e2b7412b6a90da54ac493a664ceb6a152939153752af6d10b54d56622af0b272aaccd8305) (br 99 (k 7 10 0x99aeea50ff3b6764cd4a1db1f4bd6c99ab23fe771509776c8ca19059891fb193125a3de2b7f20a96d8d5a4c56316d4b6637f5d88ac148ade492d0c8a915c2cc67253c7e93182c7c8a91fcfa0affaad4cb4876d04a0c2c97a8343ad94198898d3d0b47c4abb6475d) (k 7 9 0xf120e5c92541512b12765050599a264151b44c8aa0b8f318972ed3e4dc6bcccfd28d16a12864151598885cc47e9471fb188923c7ed0c7e973311fea0a867220a6d3f5336b850a8c50bf4a79058fccd7753)))))) (br 146 (br 144 (k 6 8 0x509b48926afd266f31fe4cde7070c744882a2532216f320b3141d42a50d34fa661129f859fe35c5e94a58aedfac1) (br 99 (k 6 10 0x13b474476875d1ff5316278cd47b89aaaead589291625ecd5123dcc4569314485d98485936895095758a948d8878f6bb94a663f63e26aff85c8c88836ab489588f73cd4315) (br 154 (k 6 9 0x2e442e1e7988926d079c91b4de3aa10b1948b1295ef0d14f918f10c143aec224b641d0eb108941cfe9d998c11e4a118283bc67a22443e62b90fe5da842748982b06169f) (k 7 10 0x2c4c1079a25622c48b8f1fa476a3792469c87bced23b8a1c49cfe5b8c17ba0a9d18283b520ff85a7c3fd82bbb88c12942e4a1168c1286caff162fd9cd4c7f89ca77072963e142a57b8a11164fac62a4549dc1e530d)))) (br 131 (br 144 (k 5 6 0x4bd290f3898ff8dcf49e9e613ebb7eccc3f6671f) (br 139 (k 5 7 0x14ea926c28d36ed0bf27e66f309cd2d338f97e4cd3efd) (br 134 (k 6 10 0x4bd1f4d9235189dc7e1e47e36b111d8d82b562a39da46a714687a744bd23a59514d413f1fb1bf676bb) (k 7 11 0x1fb3b48c5665b2f0fd50c744e5fa8a894ce67b531378ea5a4b496d555a2931d4b5722537523f55089aabb48fcb66223e1febb262a7c2a545c8893a8b74ad9498a9421f634ce3e4ee3b559ebe45382aeaaad2e53158827666a12e423aa160cf49bcc57a2c49d14298a9d52236ed454bb09d54ccd3f35)))) (br 137 (br 135 (k 6 9 0x1827cd553114982c7c15b414c692968c13e66b3314b94931969319abdc60890a5e29c9327be6f626af715f48686979434bf1ef93b8f91f33b4d53f3d) (br 121 (k 5 7 0x4f91545854cd5213fc9c988979492f2934f8ab1c52d2653cde2635f3f93d26ebf5fc8ad3d1ef7) (br 156 (k 6 8 0x45442d8f3118e86bc4608d5988a9b1e2af713d4495a295358687b962ad22933454555133d2aa8ac366e1626bc34979158fab4e2f9) (k 7 11 0x7c8f9af9fc3e505989294561abf18e789157c89a9fd1f7bdfc14a8ab1e0a6941fe668dcdc4ce2a4cd4346e3e717cd549a9e27c92d4d44c60b0b1497cc541ab6d0794c9f4959892d4d5612ca82a6b315cbb6e24c5174d4ed3c49a9314d48ba6b332d8c722b1b15fa0cce6e90be6aa9f09f9a931909238b822662bd45e0a7892f147572be8fd2c5958d5567a4be2a9accdf2d7)))) (br 134 (br 138 (k 7 10 0x3e49b8d5294e35112a354ad308b71e6d5294e3414c415b51309231237c9ab51079e256ea8d04e298a641e68f5487d0f354916714d8f39e84d6929f2768b3dc97bccf956ac42b6464e4ad9d89ccedee1a69acbde6a1) (br 145 (k 5 7 0xff1423cd32284995393a3e5632921e978a32d4c7b09fb1f) (br 82 (k 6 9 0xff098c5c99285761c4a13fcf312f8bbe5633d2864ee3a2b74b4ec98a6b438b94393bdc162adad8711768127a56ac5f31f) (k 7 10 0x9d93b8e92f8bbdc2c62f3d0c24ed430a3a1a4cbb408c89f49aab442ae5632914663a1e5ac58d66764bd414e6371f0a5ca61e2d62e8d9654d4a726a93bdcda43c93bdcf73122e0f39794387cf57609397bce5214e2b51b49be63e21e56e5ef316a879f298cec3b92f47d0f8bd0dee97)))) (br 143 (br 139 (k 6 8 0x91af6c712333891bf5763f51d287554bd2c12f3d415525553d172bb27a977eccc9ca0a177aab05237eb4c8e89ecce72f7) (br 144 (k 5 7 0x4f5429f173932c220b434ceaa5553b176aacce7af90b0c16a641482aed0f9da5f31) (br 99 (k 7 10 0x454528fd91d748abe4283617c89ccb45ad8646b92823b6764b94a3f6464b523456a6545294b5410995d8f144962ad7cd548296a4cc8ed0d5a24ea346c58e3a4754196d0c96cceb64ce2a5454391d243f69ea8941aa91b24f3348e922830b4ec5f5fb23ae9155fc20aadb6896aed7b6323650515b0d56a731) (k 7 10 0x11548c8d915998c77b10658d768ea1f67099c54a5509235c878a5ca53052a9f27a4ccfd98896a553d0a17ecc5764f4829057ecc5af530a4a7afd0ad9eaa666318bb43cb1cec7e8b9548fd177511dccece07f99b5c7ea7a4b5312673d4a89b5caec7e9522ec49c6c4e22b1b31ab6a62467f1fa970fd5caed0f46c292b9a18952b482ae5fa2b482926b95485c9fc975bccd3ef9)))) (k 6 8 0x5052f48c12b6591d4c3f542216f35492346d3f351338792d4d646f9266237359e854e86b0d3e17210509726d23699a25da798aaccdf317))))))) (br 131 (br 86 (br 129 (br 153 (k 5 8 0x619ec16f3b44c873faac448b7588ab5391928c5b9fd3a8b1254d6a24669e3545bca6aabb) (br 81 (k 6 8 0x4d48ea6abb26a26b1b6791b5dd1c589137ca3a88cf45099255d4324b513f93654ca494a3a26ca9888c927a5d6ae206d2a109d58c666b15) (k 7 12 0x4d99cd306b5887b2ad9e52c3055f7b11757539b44950d5d8bba393b2ee52475359e84c974891569f4362a2973d0b196d1c4f54958943150869aeb14d894cdd564ed2f5dd46f615394cfc94a6a4467a4dd3f92d44a4abe286a6aac571a26cbd8ba28f294761a2e53eabab9fc619565d91d9e9113c4a1949110699aa862ab5))) (br 139 (k 6 8 0xd399cb42ec7fa195248d134dbe453962559235d93348d860b14da049522da6fd2664f5620d68b2ac3fa6e2a2d4a30871369222ce24a9fd76f3) (br 84 (k 5 7 0x19ea31a64d49d21b15799ec4e94e8b1511a735679fa29df29b) (br 124 (k 7 10 0x2a30d0bba1aa33d060b0d765391d13f3dc2a542c65a98a1a3cd139ea942a2814c61a8ea5ab50f14c4c1538262a38dbf49b679293f489cf52d5881fc5f631fa87236919518e9c5775514e252a330c99c4d1b6788daac45b0d6244496b047fac57735) (k 6 8 0x3cc163358d93512a45ca64615594c8dfe14b59788579a6cf13550c544d92a458a128c7f3baec247516a923496b20ff5194ac5e70d))))) (br 95 (br 93 (k 7 11 0x2d5121fe1a07749142712e62e286711068d1424c8d2b69fc9fa423fa6e068113191a361061a4a51b4cc9a863a1936f39085594a73115409fc88a1e2e50c872867f0ce31a6c8aa0e069528645e660f2631ec18d2a4cd1b469cc9e11ab54848ccce7e4d4b520629c8491bf4ce9f0b5818b53f451e424e89d119187ec5ca8c0e668b) (br 141 (k 6 9 0xd78b8c9476061f53ea32064f8a18ea2c5188b4563a22aa34fa243993651835c0c8b8e88b4fa9c226ab30e42998810ce4a916d712a45c7446a7d469d) (br 129 (k 7 11 0x4d51967a8c4369292a6e5387989d8e89ba850d6493ea39d9ac51886358fe2749d9fe2a1ac8e9fdda1931d1319da0c9f53a6c94957454a79d850e5212a7399a75e655d3f0d6a319d3e4f53f0cf29ce21424ca8d3b3b14f438eaac4cccf29e7622a7f33ca78e94b6b89db3c556af3329d3e8b) (k 6 10 0xc315652d331173f9131514b4ecd64cd564fd369d51917224559369d57bcc22eed454a751898a6aafbb51533cafa584fa2e6713)))) (br 92 (br 93 (k 7 10 0x1fcbaa143a90b3522e8188ba5c7f2990341831abc9721e872067f4da046a96a2d49e91bb6cd5f228e9ac6cf38692f33c419fe06770ee2648db183d9dd924e8970fe81a46574342bd36f390857a0c8fa1e3fa6d0e950eda187351890a35e645c399fe284f7359989a8476d1fa651fa7b3b94324a9accc3fc8d035380e76d29d332340c90bcd369f) (br 85 (k 7 13 0x7515c7f1754aa6a4d4eb1b098c4d1ba3a3b03206909034865a868f940cfd4b50d25a86dd50a4352d6a85e8ea4fd1d1328e99c6c9ca1ed39a8f34350307f47cda9f92ac48988f0f9339dc9f8d847907471071d81b3c4ba2669890c7606a7) (k 7 12 0xb728c5891d53825a9ce61da430dc3b45f5b1da4eccc69c7c43a9c99a3e2f54e4b51c6c35dda539a619e9d799ec1db47818ed2043b46f4728f133f816b4781c354e3cd9e51c5747ca75b92352d530fe7745c496621d61ab107786a9ca4a1a90a2e78c7da69b))) (br 137 (k 5 9 0x11f5f33d474b1292073551c6c2bd467b13a8b0e21f4a15889f4e99eab) (br 129 (k 6 10 0x46a8c7b14706ba9a96a3b3d471b1358d83faa4a18a93a8b12951d628aa6c51933679434cd5e28c9b27a92a1a99284febb) (k 7 11 0x4bd3f4d47fc845092b171314abe48ba3e2ac90a2ebb99b4c28e51cc77b1f23fd7a20c3b242634ad9c5e8af4ac5d77230519a6899e8f18688ea8c22d1250aec3ba491714298aa50d3890d1469f2f64a22ea311551a249d2428baed2b1b10d9f8714483fa6c38a2e4793eab589336784acf44b95e2dd470d1339fc953af3)))))) (br 95 (br 140 (br 97 (k 4 5 0x99cbc326072515689a47431931b) (br 137 (k 5 9 0x9aa2e355da2f5e2a308dcd51782917789eeab11b4f9929b14e7b91b4ed9e2af414ee2b03) (br 133 (k 6 9 0x27e9bc0c96c845ea076b17a818c9639035b89fcccc75689aa7c8ba54a960d0c81a2a3fe6a26b3713f3f82c6c9b850a8e9e306865758e1334fb066a13b81d3e4325) (k 7 10 0x2b72f50c63c7c9792f7f8a7a872145ca8c35fa7bc8c56905454931fe78a7482b3d3e14e4ea7d5643445882d0d3f211fe82b1d771b13b458ad4753755867977332c3156a8d7146a12f64fed64f5159d9ac5d93d45676830f791a6e4a4fc1469d29c938acde361314fd4f3d177333de8703)))) (br 137 (br 79 (k 7 11 0x1ec42d724548dc7c63c2d124ec46c6c47cb70b4e90b46c3e64e7b67a8c20a5ba8cf620aa32dc8d8d8c785a4c4cd0b0fa44a4d463e418e66c12371581a2c60886dc5473cdee15aa324a8d8e59e3053a22d4eab21a79925a3a36262f74560624d8e9b) (br 121 (k 5 8 0x276f746cab95e5e49dc344de3dee631ee770a385aae24cab26def171064dd1b498f945556c7) (k 7 11 0xab1253ea1a8b28631c67c0daa26a456770392d541ab173c486be5461ed1b1268b618f94d93b0cf49c6c8aa2c9b81b2446c234fe31a2c679ed4610daba668b14b45c0d0b4991722d56d721a116c31578b98eab7b855917178291b14a18d2667a8c7baadf20fe934ec2dd271b129868cfbf9294554f22b0daaaac7c9822dd358aa2e06ad))) (br 134 (br 141 (k 5 10 0x545524da8e6e4fc9bd453db9b3c50d3628f437eaec12a9b2a6e62dcf99bc5417749505f31f) (k 7 12 0x98a528a94f263435d94b19f3b26a51e86bb97bcc2872949d257b879bdca0943294484994f291325ea266224a93bdc475333d529274ec5dcbd9e16f294d53724b3b1316488b569772f8ac0c4ec51a6e2a6784583f94ea34dc54cf8189b23f4b6189f0f6c90f34d8957ee4c13ef34d867cbe4e12a997e9057723)) (k 6 11 0xbd19f21085a2c85a4cbb60a4653c519ac83678c12862b0324685a371f1e61f2bb918bb858f31e6892ee36236cf4544593650d270b2868daee0731)))) (br 92 (br 134 (br 137 (k 6 9 0x2acb74bc679418fc6c4e86aa4a9b588a921e9b67bcc9292f2c67a25ef9137238fbc49492546d2f67c0c2de76499a63e497558f30b598b5494c9536f7) (k 7 12 0x19f172b6a74dd1f1ee8fd2c3f63e1414d94f4309933e3f2f5dc8c48eca162a72ee6a13553cf4cf2ed1f789434dc2ecaba0c7df31b13f948631de5e176898b854ca4f951e46077242878e6da4bd0fa0aec7ba3e8631cf720c699ee9b9b825e6b1b2c5296bbcc588bb3d9414d529448bb4a4539b44d94e899f826e6f299199f03)) (br 137 (br 85 (k 7 10 0x40c90a073d4d46b93eed09f7694e7b242486a61fd3e4e4f38ba5c768a74fa428b856a3c7b94e9f81b044fa4213f114e62e11e41d1c8d95592a7cc78e2ad81b3c46eaa1e6b2a1449a542b68679d567a1434996f298291b3ce6af9) (br 77 (k 6 9 0x31c8b9a6638c74bd6c8ba064856e3dd8f311ee31e4a9a9db232225b8aaa6329829299a92f34ca592f42ade7af90d33dd69368f73fa421527727e1e1958ecf) (br 73 (k 6 9 0x31cf31036b94e45c8fbe4f340cd74b1f209fa5b3de629ea3a5ecf15e4959f4b819ec6389f23c33d8e77798ed3053128ecf81c6c4fa428b98f0b) (k 7 15 0x27d5e63ced0b087b3d3e42d5e7b10658a1640cf95b8f911aa95389ad9d174bb4c3e55e69892ac58e48c9185bbb53f8f0b72b4fe478b74fd7c91d3c5e9f31f13e5796e9618e8329c639a65b1f25b91f639ae760f90ef335b9aeed206a73d876cc427e6a63d6c9a9daf98d92145c3bb1e16a3)))) (k 6 11 0x2074b2ac588a376c6c9a8f390a2e27e070b1237c91b81aec2431b55891be57645da71f1e61e69f9085da1632d3c679dc24e162d652ad19e9fcf6062ad7b2509755851c6d0b4f90b5491b2ee0719))) (br 140 (k 7 11 0x92a64a15d93628556bd1332ac67a1aa38d899a372145e1689a2c14eab1359ba4aa38d8a31e2ab89905236ff85a7c8589aa676b1164da17576a89b27e91aec9bc2e4a42cbba1829d1623d3f4dd5c91a6267c8441535a39419e93751c3acfe2aa38dc0c9a9354fe2a46d0b7f8d52adfa55d0b2869b24229ccf51c6e06a9) (br 146 (br 129 (k 7 11 0x52d372a293cfc456964fd3350d762543cd06a1a861652cbb262a1c2ccb4f182679dc8aa7e4fd1526ac13e889b3cafa233f455433d1294fd23454f62c4da28c931323baed9e0e33549cd342d82ad27e27f2929f0b918afcdd3f17a2887136ac4aca862a9b) (k 6 7 0x2c4589f49519e58a843052a176fd156f350af4b0a623cd3234c8da6cff58891c7458cd5e30d26211b79a859e41485bfd8321)) (br 134 (k 7 11 0x47c1e2bb97c8c4553551a5e2d52f78c4c2ad9e8f97634c9b588cf29cbb7ec6c9f857a6d3515e518714dd16a98d91333c9aa76522f44a96e8104aab66aa0a62c9129409354a6a20ff9528e8298aa62a0d335d2cab27e56e5e22e9fa8e469b1a64c5494dc3b9c5371b58bcc93a7e52eae49ed64dde626f1526a93b3cab8a951cfe3703) (br 152 (br 80 (k 6 8 0x54cd446d0b7e93579af478851cbc8ac45da82c5c79840cd5fa82c845aa82888f32f48db3d299a911146abc6e2a304f34460b03) (br 74 (k 6 10 0x2223da7f0314e44576f90f15dcb440d1b2072953a163e577352364a51b81c548d91b5d92185bf42ede22d4bb2f5322dd92ed) (k 7 12 0x4851740c8587545aa481a9c40d8254adc8d881a8d0b46cb63e49f358f927d034dac48b95281ad427da611e9f7988dbcd034daf478a36ad90b26cb128d0640cf9388bd22d4ebb20a3f552182f3217058b8b148c82a6b132edf226ef310247c4442e0a9ad0c8ac6e06ad))) (br 137 (k 7 11 0x6aa8dda8aa249aa72b087711689a4a842ae2a253154b6063e496c0c2169f82a067ccd6aa47d2d45456d46499569993946e2a40d6335a4ab45949f7ca2a0c49f6088ac0c454ab9c8939d53ef90f34f96b35568c1206cf455423c42dd46f923703216486ae45c85a2e968dbcd133d) (k 6 8 0xbd46cd342c9f9a68593f8d8f934c5dc8d1ba4a548b9174fe7a266d348c5ec6e92a104aaecd38b9152875548df2ad))))))))))
set_option maxHeartbeats 0 in
private theorem tree1 : ClosedState 218 (0x2000000000000000000001000080040000000000000000000000000,0x417f100000000000000000000000000) :=
 (br 125 (br 67 (br 121 (k 7 11 0x93cdd0d46c48e7e63891db49a9ed3727ea5ab72f8db3c7c94f639de1176d0a9889ed9e55477cf44fd8e77c953b3312f24697db541a890d9e85cbe49fa9ec799aec5049ecd45dc8c77cce7e3bc86c8e9e8389f9dead32ca49de54a864f151376384c67f1549d21548b94dddf0b) (br 100 (k 7 11 0xa0ab490ae44feb23565e55676296831908dccc99ae6aa3de621aa8dcccf78ccd4486ca4d5197bc3441c4e9ec4ea966652c88cfd5b20663d44a9a6e8dccd9e3bcc78fc94152718c8a72fe1a50531204639f2b14455a41d114a9074e53117b251470d50c54979fe4dccac6e6a33d3177851c6497c9ca0c6e1a237354ed4112b119091b41d255e94341c4555aa315a4ac45f33d) (br 107 (k 7 10 0x20f2311551d2c3f951678a9cbe7a41d238acfc2a67350cad94e5da8e7a1dea38ac6c1f2bb22c7c9dea32787caec97a2c3fd527c9dea39f8ff139b3cbc67cfcef4b82a67e77a8cff3303faeea216b3f4de2a26a88cfd379e91123d0750e6703) (br 93 (k 7 11 0xa5224659064960641c63a0e1aad1311c55a19ead4083fb2c31ce2ad44be425632838aaaa6c718f213e51220d3f24a4452b032830d12f939154dbe55a11919c0c45a4c28912635f81aa8930af43fef67ca554e990859aa0a3dc31be41fc9b44c0d022249733d8e224973e52ab9) (br 65 (k 6 9 0x51cfc49dfa51c34f915eef19641515508cf5cb1c579462bd63818aec7c3dbdc92a2ad583dcd6babbb3d8ead13229d5225caf11225d5ac75889d29c63c7d0b18e81b3d7355) (br 156 (k 7 12 0x2ab053548ccd433d0222d630d0e2454cf40882a8c892673158be433d02508c358bbc3183f6bb1f42d33142892754624b1f3dc9bc5586c7038ab58e30dde0e2ad0cf56a041c55a897c838ab4a7548ef31d72750b99a87132df233dde0e2ad32cb911267a858e67) (k 7 11 0xa1a665340c6321a25b1f42d8e0fef955a8c8f899c48f942a0ec31524c9122662240d0d2e4a94082262b0d21a7785a7ec648aa06639f3311fe4494a67c9563711722a4c34c861a2449936cf4089711b9ea2b0d1318dbe4929fa48e62c758d54918cf318af3dc3de6e4463ec7618571fca708963c7c77c2d477f))))))) (br 75 (br 119 (k 7 12 0x25f1b2375b14390a324851b7e8b944d19969494666a09d50c663b331962428930456a657667852a64c153846dae89127aa94a9aab5633d054ece54e9f399985be664ecfe3618ef31471b93c544cde6476867f84d51d99ce48ed0e9e13d79c85199fc2c18c31a8c935d897aed39418a1504b156949204a15063b1f) (br 99 (k 7 10 0x41a64548834c9c51111622c6b1dce2899111aa9ad754341ac4274893e48ca663ecb10620a99a0d62265768593346d3f53d9e4151d8fae42f4b2a65765e59e4d505588589c50b8a91d1625acd515448b130d3aa1) (br 144 (k 7 11 0x1072e4cb10d50867cfd72f314b9793f26b2fa885ca868ccb48ccd6661ff412367ea23359e8ff49e16d72823b89a93531ae5f229c4da857a284b94a8cb29c1fa8329cc6388834da8516bb14221699d9d72868ff53c5398d6729e93a2e7b1d) (br 134 (k 7 10 0x991eea92e41aaad4c8a926426912b928cc416a771fa8b4c85ac545abdc5ab3d525c9c48a841a6576658cf3dd72812469392f1dd672c6634e33f518389aea75a8832e445ab5fab11363f88ead45da8c679fec614a4d454455e6b13893aa1) (br 124 (k 6 9 0xa39ea246b8c153a545462a4cd1f50e3a30496a6ab1aa844a74ab3fe7a46e62ad24e47e8249d1f968a8d9e3a19f474ce6ab9) (k 7 12 0x25e7f9ee938cf8dad4b3a8ca5a4e33e36fd13d5a96215b5357867d9d535cccc398b911258a7a7142dfa2bcab2c64eb5e662ad462b4a7123b18e2d75acfc275425c86bcbd1f3fc6b9e62863b8f3b896a3ab9b386b94333142b53f5161f4b12844ceceb99a8a591999b5c8c8fd50aeea6254a492a41a846ba9c79ae67ebd)))))) (br 77 (br 80 (k 7 13 0x58a7e919b488a6a82b3c33d9240e3a31e2224a812428d4296a40c23cc244b1cef528909253694a44cfc63a4331829945d9462946f1dd3213289338cf3dd1ebd08ccd50515b3148cda2630544965224b14f54b410bd40dee3be167b0ce40cafb488dc64a39770351833a64a3222466728f638af1628f5a85489945c3483a4b0324aef08f88b1cff15) (br 92 (k 7 11 0xc741c5050263a249abe44fc8dbe4638c74487f7cc8d075dd1c5467e3f5212be363bd761ec8f46d8ecf067bbd762828ea24cf63c7c6399e31c92c0e461b4cf9fbdc48d8e48490c1435633351aa88cb67f0b) (br 86 (k 7 10 0x4154abb18ecf161444b31523e4343fc0c354eac78a83eb1d9ec912a3b916205de1fcb57c841cfe5ac56061d4b6a8242cf75110d1f8810ce40cfe71444b31563a6447df21ee53a6457a4cda2049d2bc85b1cf61fc91a26c767aa41fca33b91628df221abb28d1b77882a943f9b606b1) (br 83 (k 7 11 0x274bd3ec951914a4ec346aa221d4e2951aa0a236a8cca12cd718c7722ce2b106aaf4f93e9210eab10ee7111932662909661a4845d95f1b17657a1a5715e732acd54aa643d93746d4646c4cc34e64e9aaa91aa41d1b7c92146c571ccd54c88b117390a3869aa831aa8db5d6289) (br 119 (k 6 9 0x979158da2467b24679418fa1628298ce5252828ec6e2a992168fa2aa910d4962a3e4cf3e8a332890a6292cdc51d151fabb0d23e8ac6d12b1) (k 7 12 0x85cfc448e20fe49a64f94aa4b1d1251c48698e954caec48ccf24e26494e22947f24c444a29d4ab240cf58c34fa242b14484567a2428dcf49a8922b0d9b8a910b45553191762bd9e48d378ac34e215e3fcfc3fc0d0633c85a643ba060da7d5eac64a10da8a7a991531542d2ad7)))))) (br 123 (br 134 (k 5 8 0x1254fc32662a09254e66b1307ea84cb9aa772715a51cc99da828ecdc528a167a7e57d19496632f) (k 7 14 0x15b5315b3735455cfc23d5a5c88f5385cc74c913d4d4e24c53d5bab492a5f7b3685cc74c911e495565cab467a477b0a3a5f494f63a6489acc53d4955b8d3f92d4d4c951c496c31d99850c74c92ec96a6a9e9113253598ab56b031234d5038e9925daf48e8812a65a2c63222ab1928992548b23e625f8a9c5422b539ccc59649433bf441ab47e9068f11252b2d420da44a0d72c7)) (br 133 (br 99 (k 6 9 0xff142735d9fcaf15a1fc7350aac5087b4c8569d52a2fd1a2645c9d4579319fbcd12a30750a336ac415ef39f9de9956888a657e14792a62f30da44a8d428b) (k 7 11 0x7fccc98c9c5f8ad2fca757cfc578bb2bea63f4f39faf450ca1dbd7623ebb23e92a8e964651f9f8f315a5098267a633950c54d474e9fe2be6f2599bbc2bd424948c93b92d84a1997534e91f263270f35094f3f559257f8a9a7ea92a69fa54a1bbd7321)) (br 143 (br 99 (k 6 9 0xc30a6734caec508fe39aac3399632d56112992556e8314a2356248cf92953a48cadd7c2ecce418a13bcf98ea642c663ada7f3b44a8c225462b58633d068f) (k 7 11 0x55a8c2b5568d87fa648d0631dd5ab75d9334fc8d2369faa4b75189ece64ef924e5184aa8d922e492892bfd1b2e53229556955dc843251d5183ba8428d3a6492f505591f642a75daf42dd26398fe274378ee93236a7097bfcb94c9fd761126324c3fb2cb714b7f8ad9bb0d46ef)) (br 138 (br 80 (k 7 11 0x2665189d4fe4e9a98c51a349294926ebdd451a15b1b27a98c466a13f51c6e330314628c9ccd447c9cc628cb5389273fc3427ea724d4622c7328caf9996a20460a34c93faa42750d7983ce674147636929134dc2bd1a58840abd3267cce72ef0ad459062fcfe464b11e665a747f28847ac4799fd4a22c8310645a3d9e11a9d4dd12c7) (br 86 (br 84 (k 6 10 0x13322464986324d5128479ec40a247e4c43dc44b2609fc04f998fe8b5b9864ca9ccf0fe222af1fe661fe371f28ea0b55518b0ddd314456a93) (k 7 11 0x2dd270812c56f551335ba6a93cf44dd464def60fe8114a9527a989b56e9a86d256330311b4094111731649271b4b524ea89512c94e7f4c881a4ec69fc4b55149cfea358c3493aaa448479fc40a75922269d9641faeeb72627ca7f270c3194c83fa2c5187f459068f58b1c4e541408f9105476c28105b232869c537b7aab414c8a560899ce4a0a6b1b49562ef)) (br 74 (k 6 11 0x6493d1939d79a0e7126227a8cd05514c6364c60e9913164c9449c91cfe3617b2541c7c9df1b998ef3fb042a56d99a6e9a9032a67a92853aa66311) (br 83 (k 6 9 0x13920e832ec77c94779635e883a373328d5319131548714c820e0e7d195630d051b5d1d2ee36236ef3e48dc36722f441aa60e3bcbd2ee4a89) (k 7 10 0x4650d2322c61a8f11958982549f44e97657831a0677ac4f90fe23d26a951a24778a98c88f15265868f30ef4caecfa0a931cef51926f304d494ef1c532bb44afc3bc658c8479c4a90e299868b11df2513254cc4fa152bd262c73e46393a276668d9259bbbd12cb))))) (br 103 (br 83 (k 6 10 0x2a4ea2a5929325e4bcb625e9320ce70311a7c97a0658da4d52af2668192f0ef5a8d790c6c549034863277ccede10a216427ec6c9e1929d9af2f1af1b9f813ce71b4355e8b) (br 80 (k 6 10 0x1112d458c153516a4292f8291b15f2fb692515b0510b35cc93c31eb2889219e8c9868ad215af8e8909754f2260a6511641af424d16234a9578fe7b) (k 7 9 0x274af0409f48957a4cab1122668b4e94a1198da1a8b54956bf07f5d90628f032648f55826a8957a043d91e1ed123cd1d32aa526b9057a0d3a20c7b4c863994639ed1e2ec4cd52af0ef338a957c6c4bd1bb692f278c92a4ca15f332d47f3dc0d26ad))) (br 153 (br 78 (k 7 12 0x44afb491125693f4e5438cd54486ab1d1aa2c365415555c9555691d8ccb483889112b9aa911a48919ec46a24a50a15ec1e33350c17ca3a1923891d54d1b608a988a56ca47541aa88dc1cf92266a2254b3d1e65691926abf232569ee4626abd838bd10290a64a14493f49c88a0b2120aef2e28eaf5822254b25) (br 83 (k 7 12 0x4155e5fc6c4d542ff142ab075266364f5257f956950e67f97248d079a856abcd79faa44f5ae3fd76494d71febb47642414324bb5bc96a620e4f2be6a116d72ee7ebd15a5563a5266a0c18eab5319ebe44fe4a18298c951d11db0c651e26b194851d5c88ea6b5f4bc64cfe36ef1438ea4a51d1e4966e4fd5703) (k 7 11 0x2327d13d51a2479a4a35c658c8f335d12cb23217aa38383a906a344ae448492bbde66b8c764a847f9de2ae061424c9b43fd16a52258ead2628c9032f4819460e11977992950ef4cab4c1a825e9fea152890bcd0520663e0c8da06638b946e43411424a9de63bfc2bd3250af512236495fe951565cc0c7fbbc65942bd608cb1fe659de9511bc18c1a093d7fab482a5a9aae5f2bb))) (br 158 (k 7 11 0x3cc47a3249483c64fa26e7fa8d12d70c986a065ea84112529dd46458a377851c9df22ae06ad0bf869111ff3540e7e3e486c0c3fd465acfe5e2f42f50d5194190a745faac449f2ff9390317b3f3bc77bf452ad49fc8636bb086cbd7644d37a59374bc9ba5f078192f3bc325464c56a3fe42bd097c0cef519fa90a647faae364bc3265e7c9213f62299242bd0ff8daae7ea7) (br 163 (br 93 (k 7 12 0xb638ab6272a33ce7e2fc79a854a15b393cdf23fc7f3f58327149464a4b04819933114950e4ef9139052f41dca786d2eb620a5e9e6a314eb59fcbc4fd4a608ad2fcb517ec77cc6c20ca7378891e6ad3f8c75fc8c7f90d5f8b75a9fa48cf940cff07) (k 6 11 0x126ef3fc434c13e64e8f12356a0e7f0a951a9c939314152d81adc818758d9424343b9f277a8d0356b0c2b5199f98246e0eab106232835c89abe4a5146504ff45a255ac7)) (k 6 11 0x2848699443532bf23b1912a8687f8188ea6b0d28c1c5ca0a9a89fc8d2786be4505324a89522c755c4f38681de5ea31aa7f818a7c8d3f639354145053279c35f232c33906a129d7a89)))))))))))) (br 119 (br 143 (br 133 (k 5 10 0xada9ac6a324e7b1b18eb98ed47476a3b9351a273913d60ab60e6bb24e7f430a36094b9899f25) (br 137 (k 6 9 0xb635c6c8da7c9730c9305eabf412732f24b298d8a0a53391299c96c54e531ba5a8c28294ab49ec3e3628d5b33ca3cf52d456724a4cf4564a9b) (br 141 (k 7 11 0x13b0e75350c274ed4bccc4a49756a7287a4c595550d79fc3498cf4569af15a093d4546727a2d51558a82d7282ad9789527b6527b552629fc9652a313143498cf49c95b15a084db24d7978a9cf5259484f993319db4c13d60d949fd64f99d8b2d24a4c35152b33d97898cf42a75f38c568249652bb) (br 153 (k 7 11 0x35d2c9db4c8aa624764a4972e494b914c4ee728ea26c226e78a24b90fe270b5455124a9315ca5e7a64ca0cc497c548e93e87d6e3225ca520ac118f150f1448f143d264f562f956b2c4a95a1fa56a0c7e3fca0a3b3923b255193927f255b878ce48ec942be71a089ed6677616585054b3d296a0c5420af141b044bb3c506324b6935b978a0dbc9ebc4a0d8686bb) (k 7 10 0xc39c93149461ce536a31368f12e538a0c549ccc5372f0c64c6a6cb2624c4e649c93931b1aeea624a494a77f14e4da3c566c6a5cbcc993d294ed988b1a6eb6cb69cec2952514a608a52e5136110f7c927bbcf44b9413c482ac5f25054a30c8360ab59743))))) (br 159 (br 133 (k 7 10 0x2849a9619e8ad9bd544ec9b5da1f312aa4a5612c2752c3559e92145453f12b0ca48aa6b1b98bccaa8a32ab1b8c82c5e7559ed5c8c919aa91b162539431598ce4243354b45fd5494d85724b53598894aecb929c2ed2a539d4a99e91d4a55b43) (br 129 (br 77 (k 5 7 0x474494fe51ca467d464dc9b90f1b5aaaf1514b838b552e5f47) (br 157 (k 5 7 0x33d7e324a920e8d9d54e8b04ea0e4a07d92a0c923cd073f96abb) (k 7 14 0x1153c4ff2323f90d51a7476a2a679ec2e4c24590a495920f65d53c89475194e96524a5d53c50a24a7935449c492b24921078eb1b630ea713f8b1252a10d60eee6a9e7c6ba9f332a62661a5c9fe715183b94e1d4fe459c4c95aaec12f45ad62a4a64b4b06f234ea33ebe0de21d9e53dcc35d3a9b9af3e29ca1a4eae10e9bc5498bb49bcf56b1b))) (br 141 (br 121 (k 5 8 0x68c21e937323a9ad6c8e93520cf492ca4adccc9893d97a3a9a854d6d0e4953b15) (k 7 12 0x10f31c73253430ea7f9365b96a4a61e2ab7350e429315f54cd61d8d72caafada86286af35ca4ad6afc84a6286af499595555357ce7331256791d3b6b64dd35474506332f8a91d9e9259488ad0457d7f5d9af2f242455431d26292ca70657c8aa6436b3c4da1c869429da984c53d49bb492ca6864f443ab4555febb10f0f155614b293dad9f5432089b93dad9f5433a88b54b5e66a3)) (br 121 (k 7 10 0x56d330a14ec5494ac4b0890d1e1a5c92194aec121a3c3576142499ec9892540a3abb26e530f043c554b4ecf64f494d6c974d93d4cd3b52d1623b0d1ccc32b73b14786929ada769b5dcbc4c6d62be969d894904a1ab494a549eae57727) (k 6 10 0x161c5a9f251534a64b0f1314a9420e67f98c92cec57a7627c983fd325ed1c1e36592cec92ca482262952b4b93ac1c555494dd42a1856a2c578ee4bd354a54ebb838a1aee1ec3))))) (br 133 (br 152 (k 7 11 0x2aa9ba9f3327a9a93321ea7d2e521134763a6ef310f252bb20a94a4d6e4a4c77993329f0f65d0c456a64eeaa52ca5ab73d879359bc6cb8aca2a715769710cb8ad4c32eab1782ce441666a589ac0d339ba3650d4b4dd0f26687d3e5254c4dd1d8f25) (br 146 (k 7 10 0x1437917ac989ba8479ac6f37704e546a12298e032a8cfa6bac451a855acf09ca6f2950840d645eca5631513e6b95a0ff5316753ca61ed073350d762845091450c5494a0aad51841a7c50e7287a8d96c1) (br 161 (k 6 8 0xa525a5845f91db0a26b64d4b0d8d82b925a608932c2a3adab4236a5bb92d4a6d22369332ca99578da8eb73d) (k 7 11 0x9a852eab2956972f3115aace446d9e46e2a23715146cf0cf8e8a18ad855a33cc15ccdc519332761aeaada51599d5d962ae9bcd6360aba8e6acf2aa5053550c5673190956099e8a8cf4544aafa8ab04d60d6b0b2c8e921b0a6e4d652f3b38ad2b69715acf1372a68258c56aa25c90b3d151034597665b05af3d)))) (br 138 (br 80 (br 137 (k 5 8 0x292f3127391294d5e61fc939c9af8f0c7828f3a08ad4e4f39a9c435e662daad9a9294d6729d) (br 141 (k 7 12 0x11b3923b3726f410a4ccd824e415ab19aa3b49c89354a6625553126693d246b95b194de825d153ba9539c93767ec610e9749c4bd3733a4f9fa592517a41d63395a86ba8ccb9993749d8e431498ea5254c21d7b192730d52537a0d849b894d4e722f50d52451cde837b) (k 7 12 0x12f25f1724b272960bb86d8c184a386d2e5e18f3193bcc5061a928bb98892b169b1af4b9bc0cad8c1083d6d5a41b0c4e8d7a5c0c52cd627506f345857b4c56d5ac30879493af33d84965228d8e4648b7958c639c44a60e4a64a9d5d826e894651e29ef36391d4d53a94c9c5565307137a492998c5d9733))) (br 152 (k 7 13 0x196538bb2d74a4351bb1a6e3cd0e89040afd465b851539f451dda3cc89c6e8229cb794a5444e8e3cc9785d8daee822060a710a712aa59985066681cdc4aca42262e3cd7f1b51b040ba60a24a512a3ccfe53a66824dcc7828a5bcc60b5ca5d1e52a92369284cd056586823c4e552a386a329b328bb46c8da9c79a2655e369b18e4f636cb449033cd1b11b3cc862eb2c8da9cfab1) (br 88 (br 86 (k 6 11 0x1965dcccf30f92e9193aa6a09d99a6a9bd27163e47c9d479c16aa7d2529b9290bb594d636d71022751340c63bcd164d88ca8e368f2522af913c929aa9358c9374bc4d6b2aac6e830d) (k 7 10 0x4790492d244d8a331d1f191ae32d1e32c9c935c887f1fa6c97a9e1a929c426b499c93229c4d63697a6ce225f65565299288da9c28e369b8c9f44dece1598db05396b8d71ae4fa3e321f44fa3e4a2ed1b07f0fea31f8a394a6c8989f8da9e1a89)) (br 96 (k 7 11 0x45c9749cf340c9391ea9a531313d4b8ad9cac654da567d635ee4f1b12e0cf29d17032d95b12a76881255126b0ad8db3c89a36a751d5c4d4a0a6a959e88dd048dcd6321d48120a9f20a47b0ca55692992ccc9a9534dd2a03da3d865d997333cc23cf6275171356846ca64a7f) (br 160 (k 6 9 0x899394de370d10d79cf44a88dddd2956a0423737aa91da48ad9e8cb17b1b8c9372962b6072f2731b86aa44bece1618dd552a46c8f0e27d5686b0a27d23e320bb1765197c0c97c4c9bc6e1a99) (k 7 10 0x5248988f79cf49b896ab5252c8ad3e47c9378ea56aa2bcb5478f986a644f5f223719768ad8eaa45555a0f344ca61a4a64a5490d2547989d89a36ad12a568d607b2cab6aa312ad4794b40c94c4d1b86a643e5298692956aa6c281)))))) (br 148 (br 146 (k 7 10 0x14e55576f11865e94e28ea7ccd76a10fa1b55a21d1226b5928f813c542b11327887d322ad2256213599aec89a5f4b2073b2beabc6d42cf0872654e58851de44ea5432576a1228d70b4a5666a5aee5e32444ac55ac114624cbb508870c14ab254e112227529b2a6a3c1c87d3d6331) (br 170 (k 7 11 0x2e4a120e8da9c5c90786ac43ce969da36cf0b186887bcd1b5c8b4ab6b92852e46d9e32c9ec6e6293236838b18687c99e98982f34e572236cf26ec124242a6b072673150df4b09328690d4b99e98b1c1e70d588b1b48b097681099c8ac5f2272c3105bcac58214b89bcc326273946d9e30426664e466ab126a78a860ead) (br 154 (k 6 9 0x4dc57e374317215a659e4c95888399f811578393967e45430d1fa214fd20e50cc9c8ab5627897d2b5833d0b117258976ea3cc87c6d0a49c50c6dfa162455f58331) (k 7 12 0x13105e96d12574f95c86d204f956cf41e56250c342b6c22861a3e421df341112f13067a29cbb43450d1b49bf6629515bbe926988993052d47572162a0d6d070ba4ccc61a24c8eada3cd39474c99eae48799331206b8a1e50e3a2dde70d428326c22050a324a7286934cc342ec8a29cb4aee5e3e5273d4ad9440d3744c7cab6c23ccb0afab2c9ca7c3e6305)))) (br 103 (br 137 (k 6 9 0x1270d74b4ec978afcd49ecbd464bd271b052e0b614e97225f27869334ed2f8d9ec86a9628e3646d8e9b) (br 141 (k 7 12 0x4649a983aacc454c978b5a5d266a4c4a5a3b259c89cbcc9cb4e77650b2c351da494b98a6e4767229652d57a4931526c61e375576a6a310ed31822fe62f39ad6cd193bc5887146d7adcccac8abd95593b676262a50f1acad435d12868d7436e6c3d965e182d72b4459270315ad33cc304fa389725690caa9ae589e255643950755d9e6779a90d2aaacbc4aac863b3d) (k 7 12 0x11715a97a4b2701ed3ead93cec1ecb90f6ad9382b6b6839ec8b61856e929ecbc31d462842e52ed797c9c2b4a14e973075dccc4ee4a8e8a12969994ba3c84a5c965e22409db2c951d3284ea66a3c9512a116192a8e103619eab427d76b993bcc4f5e6928475178b1075da0e6631615b2741aed4b97808d178b176459ac11e8b5393556a0e7703))) (br 153 (br 78 (br 124 (k 4 6 0x2dde6182952b5860d76735cb7d0d773d) (br 131 (k 6 8 0x52d65652cb2d25aed0959da923ce5e1968daa73b28ea9cbeb32518618653c5cbd5d8abcec8730d9735) (br 173 (k 5 7 0x3cc50d0f49b2c4752a3c66a44d1982a245967a5965a8292746d134666ac10aab2e32a5) (k 7 11 0x9ebcc87a2ecb0f144a945965a4660a15b49197199a845b0c7f86e87aec9ab2e4a22635d0f8da8c2fe7af306ba58a145b0c494fa4947646d273592f41893cbd17a1aec41502529da24e7b142bd9ab2f0a0ada58ad45b0c4d67af311749e8649e4abb06b1e67b2f64e0f735878bd8bb2ed2c1)))) (br 83 (k 7 10 0xe2f12964ed7222d1ed314b45c0c8e91d3d892bc4ffa5b0c8ba3a4164a48453d8283c95fe20a20b212ca648d27d72bb131a09419ea4a35e6a8e85344c64a423b1827ca625b22eaf9ada622c7f9ec839417f98c64b4c98a0e7361c466b72f13135ab6a1d7d771b) (br 93 (br 131 (k 5 8 0x45d252ca9ea5a1d5da22e90db66ab905ed953592bfc5562f1b) (br 152 (k 5 7 0x10545d2522e92bc454e4e4e62eb925a4164ac713baf8adcf62f1b) (k 7 13 0xa1a4ac73fc92bc44f48d979e64153531cf1a1a5c92a92a184fa248c8c992a54a12e44e173491e250e373d4652e232f12871b1da4cae4f624af114f92bfcb9b4896a6b4946478a367fc9726c115a49d1b25ab9a48f11e2891fead09ea9ae67af923624eadaaac212f9ac9c4be6b1ba491716d8ba4eb93c4ff2aa35ceb1b9e90f224c13c4c746e335b))) (br 88 (k 7 10 0x93b4cc33cc35d4661889ae4ad30cb74b4ec1423b1ad2e499554d4a135c7cab5471b1862b28bb0d1e3e8972935b18f311a70750a2c9ea3231c43e335b5293d7c8b91fa92a254f2373d2aa82c66622828bcdc4953593bc421d471b6088b25e8ba8e0ecb) (k 6 9 0x1d4f6b90b93a93e6bc6c2631b4a92f2631b50b4c41d1703107465314a89b9ec41a2d42c30b98b93731c4fae64e35c43a7e36cb))))) (br 163 (k 7 13 0xa5c4c9dc0c9390330c4953d41e26939ae969d863cc50724a2aa86b0cc793ab4a745883a4af340c496a64c61b134dac418327818abb05074be26ed1279d860a632f243078183ec34c70b926e1e4365f2126252c9d83c944c58e5cc9de6bb) (br 158 (br 83 (k 6 8 0x979164beb611ed39d94124b35a5c4c4c4abc1e770325ebb85f5416bcbeb64d490c5d3b8395745cbecbc97a1e8bd049dcd6631b) (br 88 (k 7 13 0x11914a7ca3271093c351b989f43ccd62ed0f3ccfa43d1e892323e89912fb2a1446d27ada62b51833544b5c0d63f8b546a1f073e4fa46c9cc652522e2ca9ac1c7e2427f56e1f0d38898c6d21086c6eb6838b2c6d0d98ad4389fb351faa520f2544a6c8da4e90893a436542836cc4f9aa9891a6fd9aae47c927aa8a1cbc56722a0c9d4a9295f1a65dcec9da3689c5e6aad) (k 7 11 0x11b4d91d6591b6ba2498c6444df22771d46ec246e4246e629510f26e261271b65a06b924e49e8645d2f2429d14b8ba4e49e5eb97990f1fe39d8d5316f87a4f4324a49e5ed324283a5e4853a5cbce764c4a1c1e063c489277071dac11da64cc43c6b627743838b92b4d750d823f4b526a714844db26627513b83852cd4ed3258298de636bb))) (k 7 11 0x1378ea6a14a9ac9c52c849dc7692a124e9d89abe4c141d378da0625aa325e9b89ae4a99a6282142a39ad6e3646e271912f45e869da062c28f0d751ae62629635c90aeede466b7351434e6be1b55fa0d94a9a26a593bb2919ad93bc1d563731)))))))))) tree0))
set_option maxHeartbeats 0 in
private theorem tree2 : ClosedState 218 (0x2000000000000000000100400080040000000000000000000000000,0x1108417f100000000000000000000000000) :=
 (br 80 (br 75 (k 7 12 0x20d5a51aeca898ac323a679765c9ae1547e8775323b170878f91f2b65af46588f1d69d3562e19eeb8687dd24a725ecb90a2c5d899bec55d3999c2d138a8a31ab33908bb126cb93bbc2269b28d9e274c50decb61860becc308b568ce41b2d26a9083ae4ef5d8d5434b965a7c90a2a45521b09aa23cd528c629264eb2e72126cb978bb24dfa3ec619f62d3f636c7) (br 60 (br 138 (k 6 9 0xfd236fb35c35dfa6d0eb2ed3565a7c27cad2e8cb6a9355454134aa42ed354acd73ec9a3eaf4818d520693a3d161b55e27576ef) (br 126 (k 6 9 0x63bed0318eeb17a7798ecb15e31556658b13b460a4c336327631dd62c2a8b160617a8f3bc9f65cdc1854e30dda2f56271112628ad35d6b378bd52854d0d3330dda2a52687) (k 7 10 0x85b141528356982fb1775298231e62cb09fa289f248bd2a50d3689f488cf18aa563c6c99a8a928a2cfe366a86d1f655e8e4d58157657332a29160c0c458cba28bd17b3313b452482b58aab08abb08b4f91ecb368ad488cf15a65a958f2711e5590732c65cad3e13f2535606314fb14a49b2d8e3550714aad13ecb8685693eb59746f13e933b552eb))) (br 195 (br 137 (k 6 9 0x1168e9649c99c51b5c8d865a3cc745e3c5459e4e56246dda126d51ae48a3cc78a9c428f2667a0e244c78a8ed1969375a750b) (br 157 (k 6 9 0x15e3f51b53c0c42e069b0735f98eeb1075791d5f9aea313a31d0b17a9d9289d5389f5caec1cea63ae8608b21a7e664c5073ad46cb) (br 147 (k 6 8 0xd726695947515f6ef0bb3ad3a4cdaa2f637251d63ad465dae41154ea2d7e438959646735d1e3ad3ecb) (br 138 (k 7 11 0x40ceb24c6aa36355f66b8d738db44ad3347a723edaa2fc48976fb35e361f73383d245493e46e06a715e2732b998479826acae064e5f6858c727576ef04f98f358da5e24cc325ea7a8f539588b2b49f2ee66cb) (br 117 (k 6 10 0x23c2267e2533f4ae1a7721a21abf4890d5693f6ba568b2564cd96c70598e92210e5d24d5aa914398a5650d0732e669f) (k 7 11 0x5dccc639965dcac6a91e63bec9995e1970b2169135d4633d8f211866099e2e49595a5db2e62f70a0a8f2b1762e63aa7ccd821f6a1ccd9e4ac5c95b43266fd989292e456d0c94c9451b54fd9fc0c4cc55e6a99b3c9aaba51e42c1266a1c1c41ebe2b58654cfeb218565b049cc1ec63047db3c4a57e275f73f26694c1e8b1b)))))) (br 210 (br 66 (k 7 11 0x145544ac9da3dd1bc0aa23f5512c8b1294db711fa8dab614163984917592f5c448d85519f8911b5835d0894f89f7b931306073508b27c61bcaa246d71635515d91b4494728f8d5884fc6ddb212baa892b15a5d9bed65b55da3883c6e6a242892c54b0d) (br 142 (k 7 13 0x15b4319ed52b260a7f2513bab892a2e83d452920f0b9f8fb32e6650d07a2bac2e5964fca8cce4a5465ef7141aea8a494929ab712f465c36a3271477b95e294548da9306d4991219b18f718eeb9b8e2fd) (br 86 (k 7 11 0x1512574128250702a888f31cda2db311179b88bdf667512cdc44ae2a4adee5456d133b1a5745494b240e8749093c5c47ceea2546ea2758130351a2c348a92b8da8e27469354de184c52828910e9d2e84eb0ccb49aa49293360465d15ee1637713b8113a58d16362825d1166d1f42c51e638d4488ba36a962b35) (br 107 (k 6 9 0x2acd51fa93c5c8d91b49d161cd76bd09d224734589b2eca33b8731128f36c0c90913939253f606ef0eb398d526e8f4595e9f) (br 93 (k 6 11 0x28cb8b2c1df2f41c3551997611076587332c8951c9424ca5282a4866c646e42fd0da2454a2257ac10f63e877d74bdbc88a1d75d2f50d858a51166d15136e364299) (br 149 (k 7 13 0x6798a304a94488431d966a89b126c77edc4578db8d1fa44d7247c8f30c45b3caf31df631caf77875a3cc765a0c8a9da44972494fd629de3ac93a2d969f1252431b4c890afdaa31cc37e844c6cf71ee53a2c5862a75a75961f6628c5224db5914a996096449d9e758831b4c5608c32adfa91) (k 6 10 0x3bcc51131342c8f94e4799e63bec22d1e4cd3163b2c3dce249d3a89a1681861bf461c1cc1b1a443ad0746d1e46dfa6a889a668b6591313260c2c77c0c46d2745b2e8e18b033ac45b2ec69f))))))) (br 0 (br 72 (k 7 12 0x17a390769642eaf473890ba17e5d08a5497271478a5429374cc5497b1b4560e09d998c58de048197b519289d0e4891152ca9477af583590c7164a9558892a526769253f4c15eca4ba88f28e72389154e55a4a5fa434bd139c2a2a45b087ea2c8a9da2b58b1b3dc92a2a9dc089288a36c0cc71aebd20e56c36a269) (br 86 (k 6 10 0x6908b5296422d4a6d1de40c228db7d379555b68e49d245ac9330b021de899c87132d8d22f555d6a2274a8ac68b0d0d2a924a184a90d252e05392667dd163632d814e465d15ee5e4611f62b35) (br 93 (k 6 11 0x1b5267b13926d46045c092539485327d1076598208a3be166d4ca2c58d0b0bd266b2b1a77218d836a661a4ea2413f909bced4c89f588c30aa2c9cd4a85) (k 7 13 0x29cc524e9d2145e94a890eb3b91663a4c1daa97584790ec32ac4cd0ebf3988763833d52c31da9911b5faac62a95161d64d9468914a85026aacba3794a8b8e96449cef2f446dda85c85160a553a2c9326c67926a381b5c17f5d49636454d73144b069264bb4711e42cd42e636ed55839c2c98a2b0344d361830342d2606f99a4a529dabf2e5d610aeb133a98ed93a2d969f)))) (br 155 (k 7 11 0x35c7ba3635e06930af35e0640e269b08b5f98eeb0b1afd228e8bf5688b6ba8c3bcc5958eb8e886a2cc720ea9206ef56b0c45d1e77845c54eb3045f99e56266eb49cf712c7ba4e678e8459bc87569ae2668b31d3ecb) (br 175 (br 73 (k 5 8 0x4fae4458a97d88b77b0c77b1c638c73395a1ed3ecb13e3bceebb1164f88b27e06d7) (br 118 (k 4 6 0x19c3bd8691116d72ec8d9729f) (br 82 (k 4 6 0x32c4fc6c818e243a3c819870d186c7) (k 7 11 0x27453c551f3dc45b3c31dd633d4613f336591d24486ab58621c4588b34b0c46ec292982bd0ef449968d20632e669f25d641f8999d86622cb10c74d94657a64c622681bbcf619ea313ecb2e84594ebd234b11969f25d1c5e93e63860cce423ec39b0e2a3060619ea302a62a6956b0ccb2e847ac4591dc8a8e647a2c67b1c4fe4a60af472454f740c4f35)))) (br 190 (br 118 (k 5 8 0x2f4ef0eb7e88b6593f8dcac7ea447797abb11bac8cb23c99c6ea69f) (br 82 (k 6 9 0x2068f2acc71de65833631224490a41d1b45c2c31d267121a5ea1c1968b22453a1576488cb4f9af21) (br 73 (k 6 11 0x10d4844355a6be84306ae40e861f72b4ce375929e35d4e2b667290a30dafd9f93f4bd611bcc7758bb29e2a692923eca78e89f99b5427dd6484398a8ad3692144ac431d766b95a99) (br 154 (k 6 9 0xc5c0a4235cadd08e455ca4304724e6e230652bd27e5d43ed862a691072b4c23dc3ec567221642b1) (k 7 13 0x21a5e88b2f7123922a90891152ada88bd22ec269264658ef35cd522acbab8a9314fb35cd52b475b2e8613eeb8392b5e49fd7448657338d854916ab0cb99a7c548ef3db0c22d562b53e2b586690e24cd82bd0ad27e66d525d6467a3a488af15286b0ccb56899b2d3e27c65ac4bd08590a65761cd1340dae6f))))) (br 160 (br 82 (k 5 7 0x28a63cd4858924c9b45d912bd08b27e9f8d88b558cb63c8427d9640d5b0d) (br 138 (k 6 9 0x32cef26a819de24d52ad1866398a2f57e30dde9117a638c777aec29d135f9de44d969f0ab4597a46d3ed7) (k 7 12 0x86c6cf705d4d4ed558fb29cef6197628c8db0c90946bb35d1246c2b5f662aac85b1cdb3f2ae2b4d78d8a91ab212f4962a499af46bc84de21c859ee5d17a6fb5854aac9f26444af68e23f212a52627c4e98a5d2f66ac11ee1eea95164e1eea97ecc431e5e2b51e4f92b45c9f5bc6bcfc54cbf4240ca9b5863896bf1ee269129f10b8d9ab3fac865a429f2a5daeb))) (br 205 (br 73 (k 6 10 0xbb0bf9f8db031f6659ae818cb86a2c4e8bb28e7e2c516ef0ce488c356aa43bccb3397648b1c3b876916f2b1a4232c7b18e692c68e2936126cc7ac8cb46e6a9f) (br 82 (k 5 8 0x27cc729ccd130f6435170318eb1a42c307142e3a485764893e73) (br 118 (k 5 7 0x32d171ae48976bd1fa90a4eef2a4658eb479274cceb5c93f27e45cd6369f) (br 154 (k 5 8 0xa927cc14fc2b67e4cd830311b4ce0e315832126260bdc659614e5464cc58b0d5a30d8315) (k 7 12 0x1ef612151f0ab22ca3bb90a8fc5c659472f2167bc749098240cc33389fe055113f8199e3a3aca31dec34888b3accb4f8c31870d23749568731170328dae236a720639beca1c942a6869fb0c4fccc9759226398fb818fb40d1644c73658a733d460fa45c94839df330e6fb236a7258bd12151bbcc70c642d1b3990b46d4646cfd81a2c7347))))) (br 185 (br 73 (k 5 9 0x3ee7e8b8cb86a2c32cce488cb56aa465b1c22d969f12758e2a4ae7eef) (br 82 (k 4 7 0x15e1d70b5d9ccb1a42c31fa92a868dc0d13) (k 7 13 0x2171d24461996ad17a77aecd714e85a3e67861beccb7b9742375128b294c527a18d758e7624e32e574511fbaaba58ea3432c73b2e893d1494a168fd0c75a3693cec9759206266d65bc85d8e9e3dd279287344ca1c0c8aa06a37dd1c5393f929f64fcc1819031f4a72724fe36fb27eb1b0e2a47d471831590cd46588b6b8bd1dec3488ef5d831d0c7344d3eed))) (br 144 (k 6 9 0x197530935d8ef48dac3050713ecba9a5ea509199a8a40e4e2aeb5cce63472c65ad27a29179f91b0ef39996bb0c58da4446ef29f99d6441e162c6bb27e6735) (br 67 (k 5 9 0x32ca499631d8a18ec533cac6197231d8a912064d58e32e1a1c552ad0e681a7c5ea06d7) (k 7 11 0x2a481d4475a06c12bc32d8e81c6c4cd8a3accb52a6a2648d9f432d52c3498cb3ac4fc6dda2673958476cc4b58ed9dd4433631228f8d78a915499791af5129f1567854ae5da116cb4355122b39589c48b9079f854cd50d2673f8d8d546e0632d398ac2c9f89fc949fb5499b060615acf09145b0454a1aeb9393918e5915aa92f62a9d)))))))))))))) (br 84 (br 92 (br 144 (k 5 9 0x46a247da6a75538c14e87562ccc48841246726a9830b11b7e96d609ab1f) (br 152 (k 6 10 0x93568f2510eb3c9225d23e2b45d235ee3dc34c5b770ca6a9bd1f99a2499a4e50e0632cb77b9d4a0816ddc77a7e6f31e67291824cdfac5) (k 7 11 0xb71d73907da4d3a4e512ad3547b8ba9f8eb569aa61075a4cea196932dd3a475494e5124e5da710ea565da628fd9491b2ea712b462a52fd0ea28ce6e225e3e53f8ddd42ddd7392b6829115e53959272938b8a72b31714399a8e21cba5b8b6ee11daca83338f8a711e81c5e6a1d64723c4493afb1264fb14dec1))) (br 86 (br 72 (k 4 7 0xc546c1166f6182ea9c935b9942256e8f18ac7) (br 96 (k 4 8 0x8921c6503acd46f4f887618cb49a748f) (br 152 (k 6 9 0x10b40d271124916e36994c7112d50938a90d354ea449c46388f5f90d65853cfe0e4fd3340cfd25ef7c088f31c8ab546261) (k 7 11 0x21d470c32653a226b2a397427702349bc4e912b711f65a4c34a8e1368b23cba4fd491a4de4fd6e3ed26610655388f8da65499272fcfb4e8d51f69d4489913a936287da7475c2c44a4f1f0d57dc54e21f6628da355133f1322e89f2668e2d73349eb231c9fe75495b88f32cfb49a6b150c74d6664d62a85bacc341)))) (br 98 (k 7 11 0x505314f892cb20e08b4f844d5d1eb165ce44dd1b90981989224dc81a0cce122eb16248c0d1e2945754a651443aac47c91f95cc52165bf455e8e41e3a146821d4ed24d6218e670fd2ea7c759895d0c29d0ebaec364218e351d4639da7d48a6423f0213e8f65836a3e262068b0ee939b836a7c7553865cdd291164caad06c1) (br 101 (k 7 14 0x13148423e724cac44e96224e61916934e4ce2763a1152a94a930a511e93aa8ef86a75060d45c4ef4e9566ad545b9630d3a9c40d33938841a745b9d49494e0de8fa4cb73a8834e9441d4e223dfa6a98682454a7276420b28fa74a76084fa3c379474e5f661a0d626513950d1f398c13f48f996524ac29e3e9f8d8fb4e849e62bd0deb16a86f11633cacaac743098258a7d1e89) (k 7 11 0x27efb22641e17152172140c6195e10f45478874e88b065a2a267516e918d85b9b487868b76a861ccd3f256d33f46a8c34ea1b21032ca5fb0377a9c4e8ed1da7b98448a9c28e3529f55559d43ec4723c83aaa74e213ab703ac5523750ea4ea643dced3094e23eab090cfca330922733abf4fa46c868a39789fbae0e11e918ddd446ce614b4147bf446b0512bf))))) (br 92 (br 99 (k 7 12 0x24a9d3b421cca4c8fa3acf213e43532eb10a4cbe4c23b4e3411355744ff023175a72226eb978cf3ac3ed3af98da44b48bb30922678fd46d2e1da8309f6589f47a4dd6b1097588912658a42d1f0eb92a73334ec84908793deae3edfa3ad139787d264c53b67331) (br 79 (br 144 (k 6 10 0x163a0a4b1b14f030c1a0a2e41c9d2bcc192c2c5d9418dc7c32e869898a3aeee2168d96c5d9d4de2ab1b8f8328eab75883ab066b33) (br 72 (k 5 8 0x26689c9c3b5561ec995d8893b46321ab751c6c858fd4966703135769ee44e6643616eb) (k 7 13 0x1473f09d24be450d3a7b93585bac9f91b32df24955d515d6610cb998cf3e4b620f391849c954b740c7cc9d462f4f97e899a4c52656ed10b9ccd5d6b11463c9353a8fd6283e932bb10b9fa8c9a9e4c21842de72569fa7958cc45653a065ac9329d224621d4a0a8a9d7c93314199c6c45e162aa9d99bae6ac1))) (br 94 (k 6 8 0x1310b1275a655b5ca0a62909394ad62670fb588b193a061bc6995e8927642830bf1138db3c37932d34d847ac55620e38a754691) (br 59 (k 7 12 0xa2a423155d8da9c8f9eea79131231baea641232947e3647e4e7bd0450def171761131b89a0e23d97332666597642c5dcce4232cbb93bbc12eb22167bd84b126d2627ea742d335b88da9c77a668e4ccc146c85a67259ac0c46d397589cbac93a8c3ad166216c81a8d622b440d4eb710ab12823de62994894120f4f15d8dd1c83c7e430d) (k 7 14 0x2c49491f4cea63dd3397a64555494c4486aaa4e0e5e45ee223f83a0899933c1ca432e3e99d4c3de7e93a6690cbefa9312b7b8a0c6e3e41e67591218f907304ad99cd4276524adee8f883a44832b666b711b4bd274853240e9e10349eba46e8a90a668228cbb998a2c6c5dc9df7470d32ee563ecbb9991f16f5dcce4228ccb126bb93858bf5294ce06ef))))) (br 96 (br 98 (k 7 11 0x8d1069d16210ea53c88f2ad32468614e9dc4791a6d14e2349323cda23cab20d3729cef0312551cabccc95a8f37ae89bd5d1b9a836a6aab23c9a8de9d8b8650e6a7aac294999ba3c2ca75f211a32c6cab0b29d90a2c40cb648925908f92073519721b793517721a9895a2c95b4ccb47855d170332e6e2ec99a5690a6acb0a7acb4c938d890a644692c4853225d1c46cd5569f) (br 86 (k 6 10 0x1173bc4dc1c526ab2ea176fa9d0fb23a3ea22ac4cd3a94dd45ddb6821f6838931b23c52aaeaaf913e1861651630f02750493a8542d89f75a153a13350529819f2bf13f07559073bd1f35) (br 68 (k 7 10 0x47c81a3c48516355de20d7afb08f538ee778a74f89d354a09d485a651609f29e068b10640d5353aec8b932d35eb5c18d4e2748f459de09924c6c8fa2a8f2753ecb14e518ee45d214589d778d523d3ebf) (k 7 11 0x9d08b8aa3c418ab27642073aa8e46d7c84ea2cbd6b839a728f2069d77a9c309333dcee11581cd4488474ec851677891275f2bf0b13985eac51e11f95a3af9558ef4eb2c929f6458cf478d317abb0a53099e8b28c5e9f213a5921516fb1fa276424a606ef5380b25d4ed647d9162154f471bcc2a2e778da2c4bb3ddf29082ca3e9d5ea959665)))) (br 88 (br 98 (k 7 10 0x639164fb2c9c89bbf5253983b01b398688b0ee9320d8eb71d60da9b2449732827d164bcd4935584f8de8b63ab44587706f3aa2c9f3988fa4d561dc379268363a643ac7cbf4911d6489fb372065b4588db0ccb24b033b8732453e1069ba26eb32d8e8f) (br 101 (br 68 (k 5 8 0x772f48b0854953e27e6e949947786f5eb547787545818cb68b28d3e8f) (k 7 12 0x7594b393541b4de5ba6418f5b3ac639df1511b079c9aa31d5b41e4a41c90be50a6511e778ef1df393a8c719c99a2c47a74d311e31cdf470c79791e77ce5061647bcbcef2721d74943445be4c23ca3c7c945454f290c7e563ad1b49dae71256778a545c1653f2b3bee23bc75a3ec7a48eb2ac75a2ac79a9074c4eb86899a2a791333298e55d45f2ad)) (br 107 (k 7 9 0x42d3f1f25e9073553f150915e89b1daab3ac4966aa34fc6c15aab368ab4890d3e54675c9c10aa716e83328759a683389473ac8fa8f073e46ac54fa46c5e9cd132126e9488f5688bd25416a9154fe362964b03) (k 7 11 0x23c9cb54fd13a6ac849f9fa92c0c4588b48889a2e7246d03a386acc53b95881c34959f64ae2a4ed0b90b548aa068f77a9c5249acbc47ce62a22cbb939fa31c4b8d21df332c8c736dc45567249ea30d11baa899d0c8dcbea2f925e99a2a4567258e37357d822e370d15523e2aef0898dbe475a7e0ead)))) (br 72 (k 7 10 0x4bc97c6d6e1fab777a9c41d7624e81ca51547d6ed704ea645062afd3e824dd4fd4488ba8c2ab418dc54545418dc7c50636f738afc2ac8aa08bb3dc9a3dc4a40d1b3de523dc5397f1b4be2a1868f4484ceeaac88d9166b8123623645266eac6d4446eea9ad053aad) (br 76 (k 7 13 0x455555141766f116a509d97a6eb762853a6e731ae8f18a9d44865c74d71564eab4e35109d378c52daad0ad2da6e4e9be8e13aad498c509d44924275135118a795b8ad35c79388af2ec4eadc419ae7114a1cc63d849d5bb14c3410516286294492314f2224999fa63b14639447b9c6a20bf7b9c447a24528c75bb14c33114e4e89d3e91b2751223ea3d7463d558b21) (k 6 10 0x4eaea5d21423d4afd15a3f57a2144fab53a2745d8ee18b1b3f53ea530d04868852b6a223dfb3115a8a8c24ccfd283153c87eaf46ba74ada89c4958bd328082bb6594ea5196c58d8712153b21))))))))
set_option maxHeartbeats 0 in
private theorem tree3 : ClosedState 218 (0x2000000000000000000000400080040000000000000000000000000,0x11108417f100000000000000000000000000) :=
 (br 144 (br 134 (br 84 (k 7 10 0xa12e43cdde7da8c53adc98b2c32e1e2dccb8e91f23e50996f30a732e171d38e243ed7277858a8d4e41d963bc57562cba38c33ccb728c83b2e533916a5097224cb16583ab4cef32d4ed50b16589d5389d26cbf2364ea9cb213acb2fc3993aa73e887a6c75cac98cbc2ae7e75c6c61c1d8a99) (br 92 (br 143 (k 4 6 0x236994949714fa4a8a53d25acc1c53a4acf) (k 7 13 0x29c4deb32509dc964e33d31a792b12bacd0e0e1f6a7a14282f3b4879caeb2990becaeb2506ab39159b5959a7b567f0b10b75a7e3ad3f53cfa4fc7797f6b53c9fa6283ac4778efb5ababb1079693a41e36c54c885a7479b3d3129213f0b316b3072cb3f929271130b33c4b51b4cb156a2bd3f2865e93f1b53d1c41f621dcbd6a87d29caead6724ac505e73f12da1baca7c1d3329)) (br 88 (k 7 10 0xfb428fb38b5c3890aa71255bb14a38a7a8ab7838c519662cb41d58a8b98885a3eb724f129913f25e65c1e3e47c4ddaf5327f3ba89255543ac8dc1d3365574aed868f490c59294e6593f9da8242c85e155d09b79bbc83b2c65b168f39085409265768e1af3f3ad6f29) (k 6 9 0x40a24316723bca744883a0ca73bc83b2d330b1de3bd763bc98b2e1616e8962d1c1a6922d479d251225b070f3c4cfd331f)))) (br 146 (br 92 (k 6 11 0x60a4ca347c257337dc0c83857a9f078592b32c4889d79c1e661a651c1e3e1a67da6d9ebd14747c75c2dae13ac165875d4c54e16a33cc29f0b316b242cc5a39475b94f9acce0e9f0eb658eb33df6c7) (br 96 (k 7 11 0x4293aa713abf12651cd7a89da41d3aa118a27e6e8d86598b274ed3a0ca40cdc659267dc6c17e53c1cc52fa76b21f6a9ac29db4a242757e275962dc8d0a526a0454d614e9576912298881b0913596291b13eab3543ed566a8c5aad6542990695389ba364eb2d121c565224858ef99a754213e811024ea242253a0eeab40a658b39) (k 7 11 0x4eb2cc5142769a4628c548883d1c4eccd43390bf8391f1a65dccdde18a9f65a245fa0e9c850b2e6620f798f89f32dda99063d453f5092ba789fa967634867a0e98a8465b1452a0e1aea593a7632d3f34e625910733d42699c8d73ec639566a8db3109d5bc1d3226283b2c4b6f29ccdc62996f146d12b1))) (br 92 (br 143 (br 152 (k 6 11 0x16aa7a66cb3ccfb1e62edf6671fa3ee0e4cde73f0cbb08a34ce0f2d1617797a54b4c7d9555b4b6de53213289316b2c1) (k 7 12 0x969fa2372d4cdb43ecce8dd547d9de5d8aa4e8fb8dd847e91b3f6aa3eec2264fd2367ed544c9fb491f761448b18fdb28fdb6aab2b2874f29e3cdf7614bcfc19dfa6a8fb79b3c13e77a6469a9c54beeaa17f3313e9929c54beeda3e4fb29ec2c105bd15352864ae969fd66da5653529ebd27ec212e69946bd25699a7c6aaa69307)) (br 125 (k 7 10 0x23697b0497a6efd41cac926f30e630526518a5a7e81778578a39fd555213f41abca35e93163c2c7c9021e6c1262a4ce55225e3e55f554c72e4bc2755263ce69e2ceaf95fb7d0caacbc4feaaa4c6d7e131556bf430af3055263ce51b958316b29aaa479af60f33) (br 131 (k 7 10 0x18a46c54b4d4e2ecb50a969a9ed6a7d1c1ce8626ab5a9d4fb08accfd35b68c128ea5cb45662ea7cfc5e952d398c2ca9a861dca95aa9f2909faca5a9a93517679a5759b68bb2c49d1761debb3ed9cacd0ca1a48758f3559773f152d32b231553b68b6a7ecac12b25a549a3cb66333) (k 7 12 0x1f25eca44bc60d754f4c94e5ad1d0b14f45e17310d33cc5ad4f98c0c2d6bb4c8bb33d6a2ed4f2ba3941256a0a9e99206a794937093b057649d97432da9b93fa49039885dcc72e8913f5b5494c576bf53c12ef36983d94ec15d8f94c4c165cae665842b299b6ac2c133caaac33f2aea799e354f39f9832b266969393ce7e4cc9960cc616ef)))) (br 98 (br 131 (k 7 11 0xfb13e8b0ea5289d2950244ce445ca44f8732ad169926eb4861cde724c855a2e52b1133aa935594922aa8b948fd3bd37116cb1167144bc41a6b530e565855556460d8e365451f7d9354c44f9775599be45463a5665a2734f9a8ab09f65d4c5654e27d971b4a43ace661cdeaa1d737988cb2ac566673715599aa31b4a6daa9) (br 143 (k 6 9 0x2c4f92a47c9c42a662584672c3512aab0c6df2cb112589611f68da247da36b17cadc639154c5521772f2c210ea2cb46df29904fd653243c8dd655255420df7617ca52c1) (br 125 (k 7 9 0x4e4cb23665a249991b4bea29908131d1b5b8ab46d32b12361231b3d8cf24cce20d961968127532a90af41996273552ab530ef4c9f3614e95527353273615584fd4f2b267558d8559cc5b92b53a0c4e4ee15f4b2c65615e731628144a4e6ec1) (k 6 9 0x3049f1824cc0c53be4196f1449f22ad3331176618892c445aa60631c619772f4c90b3e461ac56e17669a87294dd822633b0c193d0d0b115306521fd279b91563cad96ef)))) (br 80 (br 152 (k 7 11 0x3bd7676a642fd32891544490b3b5328b0bb6bcfc22e6e1de8b1178d1dac6e25322aa99356922ac51dde670d577a2c779f73f9cac43547daad32c126e538a71831f658551aa8b1873f1aac1778cf15455a2c55b05f6a9) (br 164 (k 6 10 0x47ca18bb7ec1c28d7661996ef20e256a89fc8d917838ed27d0395a6dae132594e5f61326a9655522a3ce8f3977ac4274bf8386a99f0319ef332dde0f3ce9c476bf48ace5f6a9) (k 7 9 0x26485a9cc28a98a8c1265594a5af1f0566673713e54a9d7e27c8b10b9ca52b126a4593ec1139448bf4e94ea965c1c2758230460d653218333183159c883ac4539864cb065213ac109d60d644cd0b4e92b8ace42be7260ca552ef))) (k 7 11 0x10705aa8d6260b5c588a5a671fb6933aab2c28e3e678a54e4fd54879b2cd75886b9f6a760828d6260b5c75afc8f9dacb40858b5c75afccb3721634d4e4bc97c1d7e2ecb56b88fadc99aecb565bc43556231d523c445bed4e3e43a88b7e932a95f8893e44f8f9224ce22516354ab69855a665ab114e1fa8131cab58aa5967d)))))) (br 148 (br 92 (br 99 (k 6 9 0x3e5971f25698898a663a8fa16ef10343de63cd03978cf3ae7240c95bae4b0d13a0a9a0922938d99e49d1b4b8970ee95a4c8326dd713) (br 84 (k 7 11 0xad21683a2657489ccc8fdb50dc0a443f4838d692b6a1a42d1341ee21e77535486ce483bf722a111fb689a9da53c4d1faab044ad033e6aa1aaeba491d42dde236974fcf93063e16a53b54ad1eeada7e75ce61b411ee235a65d4f715ad322683e1d6a514fda7865b429318229dab471752b4fa44d4eb7a090b41c60c4e6731) (br 94 (k 7 11 0xeb4c936891ae2743a2ad1ced1da0c29b28e4a13251c94edb08973ac3095e4da268281019b48f20fe53a6442a6ca330cc4759964cd255f5021d6659be8e4cd259aac44e9461fc4760ea330883aac75b2c3f55665cc4f214e67e8672a114713ab7a08aac4e6640ceb35d0713b139289b28c83aadda91) (br 119 (k 7 13 0x7ca64fd21b0323e86c9c5b66676860d556d584b6916ba3f44fde64c4a183c3e9249c798b783c3df22273329e6a264a7869dc999dac0ac24fd42267352dd6229e99b4c76cfe625910b4c89c9f4938babcd3987a668241d394751342e6644dda81) (br 124 (k 7 11 0x4cd315a42dd322145ba6562113435334723eb7a0984898f749e1a9115589b04898c11f69e25b0d18b130c55b9bc7da09794dc98c1e6641d61185692456a81262589412c6d2504fd214b0a62aaa1a99308b72145bab4fd4890744d8277) (k 7 11 0x2165acc456c944fe4a7719e18331228cf306f29b93128697baccf3bc4c568fa20f3919e33d3149ab56a4fc4de7f033ac5ba16f792840e7e3dd2d75d040ab3f03a2abded3314c89cad52516ec0a4427f25c08eb3de723dca2a110728912b120e97af21ef3f9290fa7cc443ceb10f24b3fb48eb9ce85262729b3168e2073f27eeb5bd04ef0d)))))) (br 88 (br 98 (br 91 (k 6 9 0x93c34ef0eb49937031d6c70c78fd8c43dde8f90349e1a5b0debf9153bcc740d1a40cee47d0d93cdc8792b63a0649e1b0b) (br 154 (k 6 10 0x3ac9cc6c81c9461ac2585554367292b2c2c75361d7961883c552da7877d2e6640e4aad113458bc9d46d53a4ac1) (br 163 (k 7 14 0x113b6ccd5d494478d76595a32e5e22de61d6690f93b9e47d4ca4c89925838ad3e96a81206758d3305966f15a0fa4498c8d1088b7983ce268b4088f2b445bcc99499033accb3790358486d3f4a5b2264b61a31e4a29c8121a89a4c759a66f17892c4c799970d2dde4838cb86d8c63913999d65760737) (k 7 11 0x22df28198f1315263c7c8588b65bbc6595b0d272929077e879a37393f52547875a0f393f525658839128b6087d22d5a8120e5691333c89c9e9eae8fa58465ce4fd5a963183130a931c6b7f1de4c6276909fc36c643e9e43e627723e32dde86c9d262d23bb2c1dd9644d8e991dec1113998f940d0d61ab4df7d)))) (br 107 (k 6 9 0x1474d4ef237031df5514940e82216efa7ab43554e5a9325690350cc48797a33e07251394fdd60b64eadc92cd61e12b9f99f258181a6a344ad64f0d) (br 119 (k 7 11 0x32c2de824550fa79414cd963554e8910f8387ea0687a6c95a1ea744c941fd3681a4f0d10d5b4faa188aa676d5f5022ecd312e275f253e7f7d49899ced2753cfd266454b6bca6f6da3885a2d3f29e1dc3a9d5b889b0c32e93334947ea2b4f9aab41f5160f331455262866f2628aa4efa61caf20e17de49d15f37a388f21e5da8c4cd764ad86ad20e8ab2e6aa1) (k 6 10 0x11b29f494c44ae1f0d20e26b07aa98e23e89be55a2670f24e4ae824ae67130c77b96731d2b87a4f1f9883f60e98d1c44cd4c79292710f95bac586baf912587c1e1acb)))) (br 96 (k 7 13 0x2fc9aa06a30ef32d7aa71135f95565aa4978ef5f8bd65c94958559a9ae09d4de56cb54a0617a9a9529d21e874ddde1763f50b95a6acb40c4ad96a90cb2ed7a3694754a6aef988bb4ad35176d740c43dda3f4f19abbe4aa1089d85f241d31548ac845a766ac377ab4176a12bd1a4c96e0e7250aba2e16ef44e0629e47e836113a0ba46add33797c850d5422627790754ccc552c5) (br 124 (br 86 (k 7 11 0x9d435334713a44952b70f754d274c89928cc4314ef2273721d260a27754d2716f554c931524f2f122641ef249c7d2d48b44ccba7893d1c89aac3ba4e2bcfa32d6a26e4ec4d16930ee44e4eb7a08cb41cef99a0444d4f6b94f4ce0e30dde2670798883a2d1baa879274f749e1a91) (k 7 11 0x10ea717ad723e89afca596316e1e99b2c5397e3dd967d14e0b740a742de729124e996b85bbdd275f83ea64a965c343f5122daaad1c31ceeb74c8378cb2a4a74982e9dd272356e990fd5494708d63add32519882dd365793a89789412d44916a24d842a6aa2d6c339152fd21a2acbb05f5a95347a9931196b520e47d07c58a6ab236268fa4eadcee1df612eb3193a6502c5)) (k 6 8 0x9f99f2b4c4628a8afe631323e12ec589b1c41c83d2483a573120e24626bf50af421f075091f44c8fab6922dc61ab58a277394cccf13b4ea6f3f928a313526512a70a72ed169fa8662ef))))) (br 152 (br 124 (br 143 (k 6 11 0x3dc2c64c94ebb30e5629e56a56cb99bf48787daad613c5379f8fb93832d5b370f7ad93f55ae666f326615165ccde232c5dae499a96ab87c1c3de972f) (br 137 (k 6 9 0x24ca8a6ebca9cb524efb29693a7249d39ad9031e645d5b27a8b1481a4e1c5873c9a640c2d55b27a8b3ca18c519ead1178f4de7243e0f33) (k 7 11 0x1471a6bc9434be82a7bdc7d96e3167297c9c434cfad8cb7b8b941e66256a3b2c67c1cef35e5a35e4f0f05c8fb4cc5f631f6a8a665b5d89ba2454ab47da66b96794f7b89ba9e9929c87c349594f87bbc87c1d8b1d0fba88fb28e723de5e4cc54e7297951a1bdd960bb78cce0f17))) (br 92 (br 84 (br 98 (k 5 8 0x7e8338eab545d969311725b3365a7c45e727e883ad47d45cba304eaab) (k 7 12 0x1ee7f182a7182194ad47d2634d4e25b591446a95a8167856bec79c35ee0fb799fa8fa4c7ea3e99a9c3f4f399a3a83b3f1a2ea7ba5b1d19f1324f1fb29841f69320eab26d9e8f85515a79206c10ad3c9837924f658589cbec2f99f0d7b9d469840df69334c9b679131f68321b1d1d707858a58de4dbedee13365bf63e89)) (br 94 (k 7 10 0x9113533650aa698f2611654db3c40eca3ca9c1970b4f90b47d3653a24494fa539f6244611c83cbec611f50219669ccc69c7c6589769d1cde22692d1c83c2c7ec7e6ab110755893c7ec620eab20ea39f9074e4b2c965aed) (br 99 (k 7 10 0x23afb44c475f677a2623aef23afb44c8b7123e4749cc3dde1fb1f45d1d7d89ccb6268122e475de7d8fb8f8ef89d248f91f44c3c68a87e1cf225f1fb1a7f350ad496ca628ad3a89fc2cf74c89aab4774ad630d) (br 79 (br 154 (k 6 9 0x4945b56d1f0cba0a9e2c64a2170732f0e790f393a2e3ce3f6314e55e2e2364a226eb40c92c9ddac124a3ce3f3f) (br 134 (k 6 9 0x51ca7a2f0b19e41c93c961622e92b3c83a4b0b0fcb42ec9751d8a41cf36792722e92cb495cfe165524a5d8f3678cb24ab71d6ad859e440e4a495e64956ef7) (k 7 10 0x44d0312576c5ca38de1df335b87d234757691340c87a4eef125769271722dc41db998f92742e262664cd6e2730b5dc3c89c9dde474d70ed60c4e064e52541c92a7385182569279ca4b718ba04266cb878f31970f4751395913818a1a0f7d12596d6492bb62f49))) (br 119 (k 7 11 0x47440e3a8987ecae3f4923f35127a3c343161e9385da84b121e818b1699141cab247d3231a490323f0f49e6a24f4742e1a7712b475fa2671d8185bc2d1f22eb12ee1e2848790fc2ccc8f9769993a04538c229eca264ea7693f34d6259) (br 64 (k 7 10 0x1da67c4c49cb62732d1f6795893f2072d12d4cd6d8a2d4fb087a6e5b25678eb24b0314f9ca4b27858ab1f495a3b4128697ad44ae7297bec5f8c57599e44c95ef0d10f85927768fb7ba661ef3f4cc6bc3f022274323f2f41e8a5e4b155c5c57687c944cda70796844a651d31493bb5331967dbde7317) (k 6 9 0x7699e4ce4a97c4c2de1e79875a1f5b678d319e794b449ceaa29452d6573f858289627928292cfc758bf85a072da38b104b975564cd6455d1c9791e1fceb25d961232579a4def0d))))))) (br 96 (br 84 (k 6 9 0x69b546abec5550223e6ecb1f64790744e6ebf21e8e8650ce8d026e21f6ab23e9ccdcd5ac85d35682a10cb24ccf40ab483afa17e45d9681226aba9865bbc99c7c81c4e6ec5) (br 156 (k 6 8 0x1132a6102894ad96bd102205f642d156b893a3cab15a816586d15a449328162c5c08151b2c78a9d122046d6294756542ef) (br 76 (k 6 9 0x5b5de1def13570a6d0bf17f1740d465ba04589963554ebd0ef15640cef78e14da3bc6b9cc76a3cd55ea843596e4dd1740d4a44d0345d56c5) (k 7 12 0x26a4791740ab4c505eb2c5ebec78bbd421571762834ccb40c5d5b5923a44c32cbb4f95a45d4681a987796e5195a817885ea9daa2f5710f13a9aa9a9373557b4117a2f6a62f4731966e35daab10cb12554d8abb2dd3e1aa3abbc8a9965fc5c1957f035190326f1756a06f22f45e8ef32cad065cccc245a8d035317a49517a8a5b370a777b56b289)))) (br 76 (k 7 12 0x35c3b6569f11f4ad96c7216ef23e41e167b835e2f513b5423b4fa40c85bbd122fc47d2b65b1d0310b2847d5dbbf5a811134ad9640dae2848fa1689778a122444d2b65b1c6bc5c2847d5dbbd02226bf09f95b2c8ba06d72ce144ad9677889a565fbb4fabd0ef2d917a89274ac93afdee11379a0ebf1ee93b2e170d) (br 68 (k 7 11 0x36a6aef14b0d21a436f3a113e2d492aca41ea2ad16e779254f90b45da477ce61a116b59a944cc94b4b61a2167bc3452cd6d20e27e95a7518a569748bb5445a969341052d05de2fe2e494ad15b99818b5125a8ab61a17ea52d4629eeadb485b21c21d4252afcb714a22d46b522e3de1aada49170b562c345abbe7281) (k 7 10 0x45c5696c8717ecf3dc92bb476d6444c62c5c76eb42d58b0d408ad24433d022686bd45651ca84b33905b985de24ea16591714b0d62840e1462c355a0c73bcdb8518a45d5a810ada8892a058b0d2f672142ef15350b2c2e6ab29d1a10e5da05423cc47ceeb752b144394e7b88110d529027711347d4b5362ab69279)))))) (br 156 (br 96 (br 146 (k 7 11 0x76a16cb35c898593690744ee2aeb143ae0e43cb7abe87c6c8dc2d9631462964b96bcd45c889aacbb629ae43d962ec499a689b146b98b0b196ed458d71da43e16cb4fc5c17c791ee85a8596bd1137895335432e6685d3d138794717689cce4eef) (br 170 (k 7 10 0x11522aef0a98a875c5c9acce37071338a8b1be636fb25e959de1e3338b88b29e6b1322a46c62997178391713b3589889a1f331531577a843ec44e827db16b63ec9ac4ea2135b7c6c3c62eef3ec7796b2d7955062e46e6b1399877a043be82f92267daa62aad032e6717779f622e9acce26b9) (k 6 9 0xd72a7132368aa0e54e26a909f8389f29e27350d34ce0e1d6937d8eb2ae75d444fcce271721e49c8aa4e9db791549ea69b8d378bbc77849df6f912b8abbd5a11b7da0ef90918abbd8b61))) (br 120 (br 134 (br 133 (k 5 10 0x53d3f33cee26a75274894f98eb90978ea5aef0b57996e4ad2756b1477a0ecb) (k 7 12 0x1872d2768794f4ed5389c94619e689a1f2b12fb196bacc6c5a8773bd872720e314d779847b1636cf1258391b67856c5d130cf4fdd6204a7113415ac6c24ab15693b5b9972762d448da4e44d273f883b2d6e7791b6792f46d7624e89c94578bb24e36b523689a2c89a9d8b4715a5b92b7984fa5d7246d2b14543eb6b4a5d96f7)) (k 7 11 0x12b87867d549dd262e55616ef266146526669f2f6365c423d8a4cd5b55052ab667498bc1c7795aa48ef1dea117ab9117256cb3bd5a27573499992b2b44ad5a5cd561645cc73bc49cda45cefc29172172bae9377cd544e9a68d8a9be6a218f2fad91ba3d258b1318a498c55294f7692732c4ec1e6a26d4f1d75144c44ea3078b98e41ca7a773333ddf25)) (br 98 (br 88 (k 6 8 0x26f170b654ce29bc4c2ca714de271b09bcce2e4ac998a89bc4e375507dd3e5649d078dd842eb5b959812bb1330695d8ca3cee36186ad26461ade4f0d) (k 7 9 0xfb26e4126e8915d44c3444e3622afba4823dd61a56b1b02f5696f2786d4441c75bee3a0f37dcae2a2d47598efb41e37610fb22a41e37550eb31e3693c36a246d3522615f1b7dd568232c7d5040ff2b8abec61a82890eb8ea2a8da66c271)) (k 7 11 0x32d77510895d91b49d634703bc5d62f707dc6c93aeea2282bb2eab1a39ee132710fb679ee256fb8aa043be4e14f7dcae2a8984cbee36b1b0951107a8a045d9de6ba448ba266b89dc6e0e2571577ac692256163a8bee36cf22e41cafa5efb8dccca89ae4adde26e8d95f332c32b7dc56aaad)))) (br 124 (br 134 (br 123 (k 7 9 0x25f4915b3511bb092b4bd334114396971a291b4be9216e851e62869b8da6682b916e1414ccade61728f2dc48ab40bea251682998dafc8ba1e8f90f474a0c7e7615b1b2a71f9a8ad47e6e28b612c74197858d15352c21d4c54cd0656cb) (br 143 (k 6 10 0x1774b4fc4d52da492d25b43a0c3ca895153848d4586968912c256ad4a8a644de2624676a7a492f2c218b814b444d455b5914b3ba0c6d27) (k 7 12 0xf197d2446de33521e2b4cb575818dd045163695a4e2c65a2ea56549388b942bc44d692b1056cd63693d86b6cf05258b3715a3cd8a4fd77358d91711b56b3e5a2fc62d0e4f5125614179cadd64b61e3c55117214f79574fb65ac4b1896a6a97d8c9d4d96ebb1619a9513c6924dd2fa0b163656d2f15196d0e4f47))) (br 86 (br 164 (k 6 10 0x45d1526e8e92d1972b8789dcce2eef1e6389623cde22773330cf3779ae2a2812369aa5ab125af165c7ca891f18a77cce8211fbac6c8dccc29e37519a862c6e2b1323646e5a236b15466b07) (br 170 (k 7 10 0x7dcdc3c65699899d448fbc6f21871f41c99beec620f512e43ee669daacf138862e04306c3159bc743ee5e1638dbec2f71b389439bc4e66227339593f25f1543c999f64cd8a89a771b8fd044ce2626e4dc58bad637da0f518d860b14b12c75143ca8bf63f35) (k 7 9 0x14341ea31d057c6df74115141e373525e4be6e2372f0898dc7e82237419a96911b8fd048fcd5736d25e3ee6e4ec7da566066f598e8306269791b4be6f150798d94b4fde23062b1fa08a3957a7cac8aaa31b23693841a8cc78a92b29dfb1f07dd463647e4e2c43894c38e2cef8ac4e6b61))) (br 92 (k 7 10 0x7b92b4deb3611e2ac87dccee247ec355169206c34921e8f88bbc43ed69184e24cac6932d0c5898177617dc6c46cb1b0c4e8e23689d2666183555b43c6ea7ed2429e364ae4f618fcd44cd177d91b56c46c9965d1257e57338983ce1e5d4c14ee376d12d4c92f27ef32271bbad24878ab2b2872ee37551ee2ecb531e365d55d93d863f41) (br 154 (k 6 9 0x38d04838891c68258de43c4b1658f179d2411579d44e3890b531e3e3ed078dd8499879adaaac4d1644d1f2271b0eab12a4b0a754ec1) (br 160 (k 7 9 0x22a4de2eef0c74ce36fb09d409122a48ddd4e2127abcdc4bd0f29aaf1b4c81b5163f8f341de44e9c5831321e4ee362248da64c121e43e3671aa8810cbba9c43c8e24551b30a6692455275ec49d32b531ec31f) (k 7 12 0x26537204b09e62272b8dac44be261e73b1fb374be3f510892762d4fb95a6e4deb246c9bc56aa81b087ea247da3e83a647d9334bd1347d074c9fa811078d93bb09c6a24ed590469c556545638d9719bd55831d)))))) (br 164 (br 146 (k 7 11 0x1174cd47097a84d23cd445cbb4868c58ba744d61e5462f7722e2dd332568bbb5d63be0e15ac55e4768c5b3a66711129d52c4c86895c5d1f6789d08122d8a77a24998d7ad9e54a47d179f8f34ce0f4f133839337582354ac53b476a1c69a063f9d699a767f3b) (k 7 13 0x1473bc7684e9a68dab66713056ccca51de89ad8f39fc7c41e363bc2749f83b2c79b1467899a7e0eb98fcd489ac244ce241d1720f1b257135c84cdde63c7c8d877ccd1f83c5d5b2d15120f4756c5555b378d913978c344c838f756c5e5a1514bd2d56a9e5285ad854f44d6ccf0b579cfc5ac1e3f0d)) (br 92 (br 160 (k 6 10 0x3153e63c4cef2c35d0ee4f8958a1ab65b5b4b89f2167b12b79a5e7e42c95a4b4775c3424b0d3b8b16391b23ef3304a3a3f254fcd42c3134352e26676c4dd6bd) (k 7 9 0x3b431ae899256ed5ecb476a0644d8f25083a7cc79291b2ecef2f4c78fcd495a4e43486d563a18e591559fc364a4352721699cac31eb699c966b6924e9584ad2f0d8e907574bd14f83c365a1da31d8b1f0cb8f863c7d8b6d07eb3cc18fd54a788ba74c5c4c366b59)) (br 172 (k 7 10 0xc14e90776cd41deb0c770a3cab44fe3e23ec1aa91fb0961a09619688fbbcbcac32d11fb0cd4f2c52ea315221e671585755151d5092b056a76564fe6f1d20e3dd97451962ee0f2d4c85db5cef20ecb22e9a8ada0b14f30d) (br 180 (k 6 8 0x133c28ed3e8e32521624b3f32def0d15a0874fc1ccb3be4a1ee0e33f113b3d058b25125b6ac693cd61a89) (br 76 (k 7 9 0x50dae8198f2510b75ab60ee32d472d83c344ac639df5d9283ae77251d69dcb483d161b610ef1df851ee8192877d6c85bae1b410638a8e16826d9288fcb4939ee8fd14969ee1e73f8fd048f9ae32d4259c6335d122a72520f2d1972756d461b89) (k 6 9 0x77c943be4a590629633b92862ae258d2e5b0d0c592a061ae5f892bad5b2d86d443be4a3bd8a1df251dec53685d8b55dd0f629df5b12562bae1b41)))))))))))
set_option maxHeartbeats 0 in
private theorem tree4 : ClosedState 218 (0x2000000000000000000000010080040000000000000000000000000,0x1c2497f100000000000000000000000000) :=
 (br 137 (br 95 (br 151 (k 6 9 0x19e62bac0de8b519417582b6534163c54498763ba56638c524c4ea9d171b067bad1b51926099449fc95a9c934593d4dc0c22d1b518ad32445d1dd727) (br 141 (k 7 12 0x95c64a0aa73123298b3c8c9475cca49592979b14546624dcafcc59e243552bf31948b529cc322246a2d8b1d064cc5415496e16d4f917374ad3626d9e277418f84f9ec8b62c3447c45b168231467c44ad5a91f3ccab11951b3d296193b4a4cf2e6ab53cd41c6a2435226089da65615a82b6c2812458611eaa98b292bf352c2aa95fa8aaf3723262c9e8315) (br 121 (k 7 12 0xa0b143168af126295af227d2b9b93b8ea7a2d4c39a85bca5312631d1434a94a62cf45a98735a5943187492e495c3491a56c5186a0a2f31a2bdc67c8458521c392b6192b14b95abcc7a78aba8c7ba7c62b1e8315) (br 161 (k 6 10 0x22f4b31c224b94c69663c84a2a96f727a18ef1a591d20531a2947274c190bac3d833d3e7b0cf4faa6a3758d755c9c2b5269d8837585388f6553c9f5593703) (k 7 12 0x22b494f48c85b611038ea4228e2a59075b163a90a2b4b1518a98e4dc5062b4713f1f7588aab4639171d27b2b7b921086d454663c5411731a388ca3d318e88ca3ca8c348ccc656f7abb2c9ba6a0438d5ce8a4dd35141baa8aaecc696297374ade21e34b14798d15d629ea5aaf2b12bab8f7a5cc60647c9eae463b16424c55d4343ae8f4515667cd64f11))))) (br 92 (br 154 (k 7 11 0x13a43d0310f55ccd834316226cc167cbc5599e15669b3d6a40d2153c4449c90d44af5abcc23dd6a9857a4e524458a8fa8247c55a3c559dc55b2e6614665d84b0b05da13e81a4c4ba6c18d36af27631b4cb9aad4f1b) (br 162 (br 136 (k 6 10 0x9bbc44894e8d0ed9b91b979191e36199c74b8875116be464f15cd5f1e3714c99f471ee282f74795e67bcc33cfa5a94ec9) (br 141 (k 6 11 0x29c86953989293b6e67725e57e6690a636113e3b857a4cab34d1e65897a8ed353cac1317b98b412d68d4c849a8ec53dd6a51d2f539614a53176a6c51d3251eba274c53de821935f51e6719) (k 6 9 0x15e47d2c49a14699827b8f7b0b2c4e9ee29f513dd9623b4b58583431e2504c11838f2765286865a56d398cbc8793d93a424e8eb43d276289915f17588992d59e11a8b96b1d4a48bcc5eef3))) (br 134 (k 6 8 0x5a48bbc495d04bca6eb523e2631150def4b09d798d3978a0a76870f28697c9c214c553878aa3492a28ecc56a257652ab1f316831b) (br 158 (k 7 12 0x4cc3ccd6275ae9917a3ba9c988ad3068679921889330a1bdd1f2d813bdccfbca6488bb6ea9528679a2232cf3243113a87bb2c3de82f32431142d9490876b06ae2435109390b068643de631e8eccc4da9f0397d544a6faa492643c9f658879eecba18cb97931799031e33317146965a0c8622c5) (br 142 (k 7 13 0x3cc7699cd346c63d790ee718792f818a714349bb636908555e299b29d4287334a6c2989334a531b291f33ca7aaa143787bd3d334c91b124992a31176890d562e95262292c1b49114bc79bdd1ba888d4c55590b14486a20c98dd4521aa87ba6664d445399f21b08244629a63751a483146b1b2428dd4495b4e62b5) (k 5 8 0x4c4b523640d1b2da6e14149c6e322a64de5f1b98d5425751a495119295c6e6365)))))) (br 101 (br 144 (k 7 10 0x22487a6c699114fa1f4f22aa2cac4e52ba29398aa6b6d29e95a868d9359cd54264548a72230543446f212e67388d33052a55d871027fd4435ec231672d344cf457f32314ab31ea243da64cd1f8dcc43062aa2a8622a4d6669fb08a3cd63719) (br 155 (k 7 11 0xc70629fd833309f5887d53b4c47d1d060a3e2f3d9c853cf4eda291f99bac6391f4bca0a8c3169ec7a89194bc58ce5a6119aba8c314ff3360c54272a77f8c78f91d4ad5f18f1f3f8466c288c748698b3927aaba732b29e45bcd1ef725e8f8c70c78caaa9115d86ce47692a8698b1d133afcad1e23e585578ad048eccc8cbb53f1b) (br 56 (br 138 (k 6 9 0x27b1f4ac31ea2b0cbc4590f9593b4bef2a70c54651e2647d5588b63d3c4bd358cbb48c91b589824d52fb0ccc3ce7a2258a21e8f35e322ac9ea655b41) (k 7 11 0x51d3d2831f27a76d14a298f3318a3168a47e965153d0c122d4f1d99bc4639624acb11a6a79e935304d39989a9e4c18fc3c30d4151d8a187358f8aaab4c52bf454d66614795a6b1923a4be573176c6c2732b28331869334ed491e33114a62ce63a25698d2c629e647d5a95d453308d529533c58b399e8c52570d28e95c64b7abe2af4187cc68a11b3b15af30ed2aaae6af7)) (br 188 (br 34 (k 6 10 0x18345123151221168da6cd34d4b30d26a16335989f4889615490207f2cbdd324d47ba2a9ac65829522246c4b9177335d324d582c5) (br 23 (k 7 10 0x2154ec128ab123aa2a2a912366991b3dcb30d18e4c5523dd1b588959371b0f34792b4dbdd0207f4ca3c3f90aa760b1418451699ee262510f74c9855218b1b16af74088ce05311ee85445225144a54f3545582950ce23cff699573cc8ca7b617b88558461d7d3b09248bb42d66262c7448c563689) (k 7 11 0xa9244a2ac4958b14d8489029b2a4cb0d1522c66a2d6627d08c8f19eb054e76881305ee9514e3c6fa8a933298ca4ce9e116b12a6323cc9f43d354a53615740a377d1824cd251595b148c8c51a67ba3649ba9194f4456325db08c5236ed163351e33d42887cf47ba371d4553289))) (br 199 (br 34 (k 7 11 0x8d3ad1454cd41666a23a8122e924749acae62204a922e7ac508dc7460cd515a4888d247bd867a3c4bac3c9abdc959438ec6e629518a163292ae6a152f79eab431f0e4c52b3149ca8e95a6d357b89b31636244b169c34aba364f5359987ba568a35e2b19) (k 7 11 0x34c69d154b0fe1f5a73311f9c9293b68a23e66eb18a4cd6255ceb0ef430ef870fec134d4f0f1a6264a218a56a2d6222d222b51960c5430d335888f6291976c6c3f91622ea52c4798f6ab479574e54e29f2b52d36f7)) (k 7 10 0x13eb14cc6092b51da64bd1f34e66f109ea9d824bda70f13526b2915a86c7d4e4758a5153558895cc44fc65db1b136488898e93d879314d5e643cff9593d4d55af712b4bd321129912a27d124bcff4c9468225e9ea64ad588ad489192b58315)))))) (br 107 (br 121 (k 5 7 0x9e893b15175d062c9e7a9a84f9f4a3abe97a2e2b41121a5a4f17) (k 7 10 0x2333311951c545ec8e2b4c54fcf45b98221ab769822d8a5bab5562c53124e9aab4a08a58bc35473905b9edd6304b70a745e7a9aab54623a9aab55743262ae8a4a54c58e8aec9e1a0ab75ccd211372385b485374fc0e7a12748666ab9ac445b88b538454434cd1649addd64545892c539ec2be4e4ee2a8b16256bad472f)) (br 121 (k 7 13 0x15e9313e7b13eab05b1267157a2c31d16499560f746d029aaac2258e8b4f9ac49d12a799e5b85a96d5e3d8b10fab72bd1643d1b6187b93d75c5c7b857ad6372b27c3fa2d568f0ab0b74f3e8b72ad32619150ad3ec9c3ebdceb45a0c2bcab2d8af458b7758af12fbd98c9f8793b15f2b27c57a2e369b) (br 136 (k 7 11 0xa0caca0a6222cb516ab12a4999cc3419f1926e8e1874f162549329b9cd14a3a72256ab788ad51c9989fabcae0651c46ce49991a78cae433d2325a8d3af85464e99cac1dae73955cd423490ad5564658220719548a4ad5192ae97a36908ec46e8a40d6a90dcd331d) (br 141 (k 7 12 0x4f89f4ac642bcb1429328915633cab49916ad19e5793e6b0f12766787c531a77344831b4c87b0c589324d4fa2c5735486749aae561324d4eb2b43c55a7e3226eab08b9bb0d5a8f0afb3d539592b19f1915501e5622c9f8cac71a788ab24c8bb9a9c2da6e2a449ba937276724e56e2045ba250a11681262a92c55a2be8f9418796c8fc85329b) (br 151 (k 5 7 0x14f2b22c53932d3056a4d9e6396eeb13a0814eca56e34c43f1e454dd329b) (br 156 (k 7 12 0x86a6281116b13c4589e24516278867a04b13c4fe3487ba0557371e29d0af22d864d556711621d62d9488b3ac9b4c8504fa8114138a429955adc9a9154d6aa4d6921171d4a67a27aab2ddd62aaa4d3c9acac5593e53cf5a6c1) (k 6 9 0x1ee4eca5ca4aaa928cc769e4848cc753eab1214a67a13f3d4663ad321e938a893aab9e9518e8a0d2d339a831a524ca6c879212063aab5b84f51d2a9e249d034faad8343)))))))))) (br 143 (br 101 (br 139 (k 7 12 0x13931c19eea0cebb31c9da5697a89834b11d60937a8ccc4b83155697999765458f152669da2a2ee7a2ed8296c844cc9ed2d873c86715f95bcc4dede4decf2326ec34cea24dd296089ed449b4665aeb0c799899a5496a951512a26d4a8a8bef24ccf308d52a2b792678f2d8baa54a989ce561aa5314a9c54e22872b267392b6a1bcd0ef7) (br 135 (br 144 (k 4 6 0x9dc6cc145460cf44f6872d) (br 56 (k 6 8 0x55ccc632462acb99988f3194b0c353d57331dd9c5c899cf5357894186857e5b414d6372b0fa45532c7) (k 7 12 0xc32373314e50e826181fd5679d651d9996731c61a672b22e3c50d337b863d0e5a3c5296093330e36143aea9631e66f74b48cb046395995c6c8a14b61a672b266c717de44a519c891b6091d4f45acd5e22572931cf346e624c43ecd45ccf62227a46d3b31dec79a236727aa4a223c50da194b8dcac99b1c8a1e61fd57330da919439ea648694355a5251e36a72d8999872b31c5f63))) (br 138 (br 134 (k 6 9 0x58ed6990a9dac51ec69d98533511634c96a61ac4a4b222d4a9b0f023cd875aea291272308e24e5224ed3341) (k 7 10 0x71111a8a647ea22911fac10ebb084f27e6e7f8ff156a91ee9926ec14acf49d8994ee364edfe46c9728d5663ab49da661d6ff4dc99b1e5e26463c8d2b18333b093b15558bb541256c312baca762c353b1cce37190b530d12608b530f067989f2c676236b1186a955875bfc4fa3c4baacc728299c6d32c5)) (br 134 (k 7 10 0x18eb5276a193d29cb550656f71861e5e24752b7bd2c3acf1156a23c95d29cc3257417bce4177434e5d63cd2b7bcb4a8a6aa49354b5875a85d9949112299272a7ae85ed4ceb14b3ba0821c8f24dd64bcad871b) (br 136 (k 7 11 0x3147d11962b0c314954393355a9c31495256b9a489557662b51314e58aba8a4a829cb1531b2abaed29630666788ad26695758f318f337bc742a6661823052f332ecf76287e9d74b1fa316a23deeb33183214a8a32eceb484f752cf418d6a539862a71b4cc999f452962b5af8b1c6c27d4e8ea9f33558bb4cde735) (k 7 11 0xf730c9dc84305234ed3e54656a9ccc9d84fcee4255476cee62314568ed628ed4add49dd9652076d4e624ce929129cb195398cae6b1b1869e8eb90943968f74b539172aa8f7a4a7b4b8e861ca413b6054148d5632ed0b9a194629d5f4eea661cd42aaed30e3216a93232a35c95316aa356cb636ff)))))) (br 107 (br 121 (k 6 10 0x15d4448ad04338de4dcfe4f89b9fc9f5193755c5ca78a0bad114c89f2823f93e9b1564da8e2f3f49c75a5655a2a15aab28e2f33) (k 7 11 0x2c73fb5824ed6fd1571133860c5c98886cfec691c4460ce5464a456c3c569564f5355cc46862fc56a6c3ba2ea397bac2873f4c93f5395b0fe26d27638b887d0ca1d041b4954990f39dac978e6a9a871713f43e86a7958b716ea71d687a64a1c5e461fb4929c306229ca8c2ac9988adc959119f8f18bd0cb789ea98a78bcbe66bb)) (br 98 (br 121 (k 7 10 0x9c8b19493330e6229eab4f6830f0b5a4a6230cb58e94f4ccc32d66a43cbb28295977339ec449c9318e855bdc61bae7b171764ad417b8eb1413baee7216a3faac5f956eb14175aee7e27341878a0a642e53647ad6370d11ba492a30c2d90e5bd5538aad1e141b0a0458902506b65f0beb18ab43d24954d93323c1fe6627efaab4350715) (br 97 (k 7 10 0x4ca7225c7f7ecac9193f9592b9c8bb48e237f1ee3c90a1c4b1485321199ea3a998884cbac999d62b56d0c999d6444860e2fd3c93a8f05dcad322432b94adc4b90d28efd3a8773dd5a2629b23e1e21ca71297ea1a449dd771b) (br 93 (k 7 11 0x9ca5f6321f430b5498a70b739ad497c5ec645c5bc452fa987f2fc87a429b1724d97eb51fa87a9c5ac5e872b286398ab4988aa6d322d431d4c869fb4353c6c608562665e69d295bc8c2233da09179587915a4bb047ea2b1b539431332f18e3febe55add0733) (k 7 11 0x1dd4e8326c4788f9c915978b529e369309923d0620d2622e8abf4992b536c713616b48d32fd22b2f41afc2fe5323e3a107635fcb599c99a3e72304ada184da7d2b2562832b39d4c9aaba2b335a0863a7c4f98c4d89f539cddb43010e8f5a99e564d4eb4c61e264b556a4c4adfa2b32b9a93b18256cd5155390f1ff2b47cce36ab)))) (br 95 (k 7 12 0x5dcac22efd455772318691852bf68622aa350491a665e4fe22eb15d4b5154c895147354554e2552d4d4255231561c6c1fa97aee56918913c5411294c9e254522fd095a66864789d51c45d624c2ed6a27cbb4c89dcfc7753a8c49ea63ae7e95b0e3609ba249d9f9418aa5aeb26ea0a2a9689dcdcb9a8bdc5c8994aaec4ed326193ba0c6de70d) (k 6 9 0x286978fd4be56bb15647a2227eaea9cb550686eb0bba98ab2ece616a4c94eab4984da64b529d471b2c62ec5aaae7e16afd16af7a88b550636f3))))) (br 134 (br 95 (br 141 (k 7 12 0x15d1119ba56c315a8ea5618649956a2cdde630c479cc8b0a99ba8d9e1354adfa62d5c4da333f49d775109ea1a5630cf3629434ad7747131b988b8e653a4cf3958f31fa4da4cc39b8731175da4c8bb0e86f71524c8998b9375849926e51a09414ad37409730c34a99653cac4ccdd2315) (br 121 (k 6 12 0x54cb5310fd49ca42ee8215ebb7e8b3d5d171774f8ac8ca08cf1373fa758653d171fa29e9356ad41fc2fbc96b45d7963cb64e8a7d466e997b915102f757cac4a5fa5062b2f) (k 7 10 0x45c7bcec3f66e23aa3ad65a94761d0e4eeb0735aa822861edfa97a6497a86ad5d853bf493c45860e6418fd4dd26a1bdd972b0a77ea22316ba29c93d0d11618a765888d051522327048a636312298a8a88a1d3264bf57723))) (br 101 (br 139 (k 7 12 0xc3a366992b7b8b11ee911ee58a0453a36699ef8f2d92d46ef206f4d92e52d4349bdc4b6824e557989633d1631538c3c8d92d9ea522861c4be50cde9b4ec56cde24531514be877b8b18acbc476363f51ba881d562eb43e7a43e521632b1633d26e2a25ea1bcc31ce243a4dee8f04ae831b12bbfaeea210e5d94eeb0b13a94afd43e7a5e4874de2a9f) (br 97 (k 5 8 0x12950c11696bfdd72b1437fa972311547c6c4b6ce46e570f) (br 160 (k 7 12 0x54bf6461c495d8cd38789f43d5113e27ceaafd1e36c51a68d90f22c50e1e95cb4b1c6e8e256ffa892d25b0f9eaec7fa729692d87ca4539613092346ce243c8cc8d1b4c84ba6d1921e97ab497c6d23150eb958b9cadfe4b57f59c8cd0cb1a872b8785cd271b2e73b083b993952da6b1cacf329696d0e5ef7) (br 174 (k 7 13 0x435965a3ca3642ac487a36bb28a4650a52bdc12327cc61e1e5198db143a82dd1d7648ca8c758a4b51d7b851ec70f48e52b5276276f7978ad314bb918f713ec52ee368b13b7f93b8783fea2abbf50f918f74ed394bc4fcde36a7) (k 7 10 0x4bdef2b22a4b52b7bc3c43e761ee9354cd39592f25f5b28aa3cac4793f378d8ff28634e570fb5a9c22af39792d87837cbc8f28f0f8d8d357c515ee23e372f1eeff43e564ed2f28a96cac3de565b0f795d8c7fcded6256d33cd430ff95a47512f248ee62378f25f63a198f5e6574716248c570eb5))))) (br 107 (k 7 11 0x51c5c14f0f45dfb3b097a4ca721eff11552e5f175dcac5764e28c2d6935691e2ed473927b118bbac5898a22f3f5d85392d4caee5f2304f8fb15a087eabc9ba2d411d69995878abd5d09994d065e1fa75b1462ca49f95e1c49551c562ef3) (br 92 (br 83 (k 6 10 0x50c22efd95b4c18dfa3f577231239ba5648d2ba192b88baca9a5e5066a9184296a62cc5234d68651cc53de6e24c7baacbb0bba8b4e571b) (k 7 10 0x1eef319eeb2ac2456b21e8dd053225ebb2ad6a46e2e1298bbcc5dc8e9e9b0f715b1b798f375831636992d43ae7a94c5d361d69941cdc1eef3a784392f4daec5ddac5795625e8da6d77414c856aec8d9e6ab1568f04c95abb2891b55895314454ba6e2e1ee79aac44556d30f7559a62b576772527b8995da6d6b2b)) (br 149 (br 83 (k 5 7 0xad61aa42ddd607342c6d5610af146586b121e75a36263191d67ba3741108bb3ae7e99) (br 65 (k 5 7 0x111152fd1d6f307bbceb21eef3549d68b2d60a3691317ea2319618eb43e8299) (k 7 11 0x27cf34a50f1e6a1a1e3cd0fad8c3b69c430c4fad50254932951d68d8c3698d330ce694cdc7984521d862647f8eb3fb0c0ff77165875b0d361db4e2253614d440932852369fbcc2ed266998679d6c2ec01a5a6a144f179db52a34c9ca36c39b9dc16e9d4088f54887a3cb75885943d322047b2dc6793e994a84fc64589325916b9f95e3b16e4ca566e9b))) (k 7 11 0x949314a62e2be5ef316979a2297c8c24cc310ad38d8c391a9ea712f45ccf2dde646d5649c9d46d8604aaede7171d62761f2308b97eb623c3b2be9fa8e5fa490f4ac6d36246eb1520ed3f4c887b0ca8aad631b53d0c475473a88db0d5a4f82ae2eeb3dc3b91256c6de60eb79c5c7ea2a75c8c30e72568b54463a23de64fc6d363ac75c8c8c95b1b5387ebad233cd0737)))))) (br 140 (br 101 (br 139 (k 7 11 0x26e99b156d0ab99a53752a25653b99d544ceea176c5ae933aabb4ab9ee2ad3799855a7e4248450e66ab4a61f3d13ba89ee4ee1e31d294de671d0b147a624ceaa56d3b4ce5e31d37256232d2aa0c199a9cf72c51e256b16293b2a64b9872bab90f8884c67a99c3c95bde8745) (br 135 (k 6 10 0x13b1ef43129286c7b14ee4853e26af726b2945656a711b9d9454565628af731e4fcf68699256c329e56d4f1574363cee2c743638a796d3e4a461cd65733) (br 127 (k 7 12 0x15b372aaa2a8e0edaad1e5a54d479a8593148f97c6c6393e478a0d5cb7d4ca9dcc506375b13d90d3eaa6bc8c568c57584723cc58d953315ef2b18a8a896aecc70d75da2e9e13ebba0847a946ba8cab768eb08f51ae71b53cec1dab79aca7759291554893e95bb6364adef43) (br 145 (k 7 9 0x99a7c76afc58d3e5fd1c5f8ed4cd3f3714e3b58e554c55d9531529f99d3c62a362649527ac5998a3a668b1125e9498e31d2f2369f629ae46cb093b8dd1c15333b0d3c9598a5258f4aeaa6bd5cac933a7cbd1f15) (k 6 9 0x2c6a3a5e47854cde47d3dfb3314f4797e1a68f8acac244afcad1e2ed295f89bccd3b26e9dd1d3e28e4cced9ba7c4cd3795a8e8f26b2f8884cc4797d54c5097d55224dd3e51d2f95a3e2b1b))))) (br 95 (br 141 (k 7 12 0x4dc3152d516ba99137a2a6a50d15276a3a6f45182286cf51cd6f23145298b4522335aea9caa9752b75562881cac62cde8a3de6a1d6b1a8c62cfa3051e62cde2b4112d4d55a28a9ade48f4c48ad552264894cfe864d448c566e4d4cf26b2945656c3) (br 145 (k 6 12 0x2229b26297a221fa889aca2cc48aab6821fa88bb453cf451532f74a6baeb03fcb935d54c5253317e931316220c77ea2a999793d514fd14717a1aec5153d7fa52478eba1a22c3) (k 7 10 0x1fa7fa2e61caca18a1d74ad2873b1537ea5e3de87371872b7f897d7452bb54111531d4ca2a2aa326295a223de86c393bac9d86f9e9418a9374ae6a49c94cfc8acdc506532b7e893d3d3712d95a6f5126f3d8884aaaaa2aec8ea2e4754ec53dca0ca43acde4ee6a4dcf68703))) (br 107 (br 129 (k 7 13 0x42d544eb1445a761bc85baaab3d13b9ea5299cd45d86b2b517150236a29ea9c539fe479d44cd4e85aa8bb52899a0c7fa52a72e42967b37628a0ca499a83378abf49e9334f54a4744dcf58a266cf9ac4429e7a4cd3d5291d4f58a4cc94ab31d4b426d4f3daa91109d53ab66b43) (k 7 11 0x29ee7177e8b9c3cff97cec87cac4498253c897e8a491db3cbc9fd0cc58a7a1c5e664a53328697c5c49bfe56bb05ca8c992534197a223075d13f2a54f3da189fdac6728c8f1464dcbc27d4b118b93d11d99a7aa50897eb151593bac4fd2f759153fc949fe6d2f57723)) (br 155 (k 6 10 0x10311b699867517151e064451b69a7c51e068a888c0ceb9e82ad4e61c0e6aad0c3a8a9213b504d6a3bf51ba291128b1b9acac4cd1775a6230e231d) (br 149 (br 83 (k 7 13 0x506ee304b92a6c22bd36277514c56204b9de36992a47f956b10ba76ae6aafd25250d82252a0c3ca9a8eff8d94728f7311b2533117d8c30457ac4767896c30e46877ed142e5fa3f662267038888bb4a5b15b631d69d60c74b08b14295a23703608a7cce233508f4bd1b588bb2ad8315) (k 7 12 0x9f0c14c9355889ab04a2ac4774919e4f828a645a42a6a951a613f1b5589f5dae421e66759a661827e66c12c47e8da2d90e3053a4da48a92c2991a6c14a8d310eab5ca3c3f5623f55223d1b4c8990ed588ee92224a913e994a9729b29e998b7a1845532bb34e5e4d62215ed30ff4caecab09b54843d155b58b0dfa83)) (k 7 10 0x5dc8c47c0c91c452f1fa9992f22fab9192f9d82ee2e87ccc97cec979864bda72311556a1e48d7610ed34fc6eb6a709f13f1b55887c6d8626aad4750f7582554a4fb04b90de4a92346d3e995d85bbacab10f75a36c3478eb48c51dfa4d61f1b10f53c0d3743)))))) (br 152 (k 7 10 0x9f94f99bf41c53253d0c26ea74cdfa79c844aa6a49de64b5279193354c4f52d4cae53781c449ea664f533b789ea64969a64ad973327a53a676f5584fd4f3d27ab1a7f3378862a6afd14ea0cbe530f0bb32c879d72f3cc4dd8b398e93996875b156f18ab7ae44858b534a67b17) (br 86 (k 7 12 0x149c1adac52ec53a823fe673d4b42074f18b333e94f350ff99862c453226650e7e22eaf0353c744a66640c94cccfa4a52353c54999152833d5393d4b5330f09347a5e5590f658cb4bc49e7b435d93349de717) (br 92 (k 6 11 0xfd1764c8fd539ff1d062cf52d4d666282c54c93d47535539db1125eb98993b50232d2f0f23a4758a4beab17) (br 98 (k 7 10 0x3f453a5240dff1d1337e9359389ebc49acde063b64640cbb7fc44819291a72340cfa4a5235385bc0c254cbb0a52f399c547689aad6a7176edb98ed265022eccb4bc3c9b8e29e865a248a9c6da4be9243ceb0af7ea1e75956e627a5b53d9ca52fd14994a6f154750223d113ccd717) (k 6 10 0x12d4a5170cf9ac447fa2e546231d0c17ea22306524cd691828db0c5428299c860650d2f3f61e4ce2a117411773318235a8e4ba9ced888c1182551ac60a22818b91d45465c3c3f66e94c5d133d)))))))))
set_option maxHeartbeats 0 in
private theorem tree5 : ClosedState 218 (0x2000000000000000000000010080040000000000000000000000000,0x140417f100000000000000000000000000) :=
 (br 131 (br 141 (br 86 (k 7 11 0x99d545e549b2ca46296a30d332d6eaaacc4aa88fcee9218ac314751d8d3b9ca630d129276323f539233a119e5555681e05622aa7ea733309dacb0d824cc4ceab13566a24a43ee062d5575198cd42fcafa8951628c12aa912a3316785bcc55594c740ce45976c348a1e4dccb23f9528787253173ed465a88f9feacd245893b58d77552a2a1cc6672d) (br 134 (k 6 9 0xa35acc33ec5c945145b0cd53962d6c9ca3a4f857cac9ac749f6793b5ac57a7efb13e5797f175dd445189bb1586544b52454528df613562b0ed7470bf61ac60a8a8ef2a72d6771f) (br 92 (br 150 (k 5 7 0xb51355dbec50e66769f71919e7693b99a3f3109bcce8a2656b49) (k 7 13 0x2d44c56b755942a36d948b516b6598bb454533989494c65254c98ca4a3c856a3ecb1a8e5dcce33452a2145769f68d3244a642b5b0894d14a8ad69218aa72a2bb1dacf98c74559965db2e32cab2f8d3324235761cd56ed5ad4e11fbacc411f55cacc92ec8a2ecbf611317ed256a2c31923ea1d266654531157890c931d85f735)) (br 152 (k 7 10 0x1465ad5467d1467c7467cd42d4b75192969876a524ee66955dbbc28ab1276bb998ef94899976ef1124aa7dda27caa89795d4e3ecb232465656789ade517949358fafc998bbb290f2ec91a77752a7557e95f48d532c643ca68a0875acac61c3c2d50244aee6a16aed4a45ad463ac5) (br 98 (br 142 (k 6 7 0x151099279295bc84a39434d53ba8de42368a30dfa16f552364228a9ca049c9394c9522dd3944c856b61) (k 7 12 0xb190f29087aa8b1d564251d75147b6d449dd9652fd155a8a8e9c8484b355182486e7799492113e5db048793eb18cd1444ebe5e6529d85aa436d1867d96a679c889ce428aa74cd56c1151899d4ab9615a99e56272ab32d3e12a65846d850a3c48d38a049da247687723666c15d921233454ee1f35)) (k 6 10 0x8f8c12ee3a47e5a45e52bf1333ed764d52d8fb2c4ce8a324bb9a8a2b4cbb25476a6dde26a6190f9993b4d5db5525a30e6b1f26afb659554b467977450c9619477dcd57f19)))))) (br 129 (br 86 (k 7 11 0x1551478c95191cc42d6eab2ca4a38b9a89632929d94c7498a522de323c53123b854a8a1dd5693f6ca1c44ec4c4fa46a72528ccdd8a3c5294deaa204ab4dd4b3d23a95937a39193f5699e913999131731d27723a893394cd455a7694929678a7adeab2e499bc45aca5762ea85294a7cd5632d) (br 95 (k 7 10 0x12b4ec989728c8fd156a2c7535629192d6a728a9abec4c68b175dd448ea2226a5523a96a6a815c8a2c748ecd58a2e4a8c4c545331725a2e6a32325b1198bb47d91d76862bb4fbcf8769fccf07162912bb408a746489358bb2ae7ea8aed16e4c946a798853cad873d1875a8bea05238b85da044ccc5da4ad8729) (br 98 (br 154 (k 6 9 0x8f3044793e16a8f22de42e6c28890a60c847da661e5869d1864f911959e7370799e5865d887cad212ae53c755671) (br 142 (k 5 8 0x45a74ab13a2ad29d1b22952522a481a2c4c1c4f24853a60952a7090a6e8e5e53d40890d4662b9) (k 7 12 0x1554a44cd37aaa3248c91db49bd56625457559652fd2c205f63176714de6258c9d94963275378c84aed6a7d1c8caab514a643451335d44fd159132879c8d2f788a8965472566b4684ec8d378c8f1234b5c5c61acb2354cb58bba7d1e42226c345c60bb6525e44a97253d8c55976712a68bc86633d))) (k 7 10 0x8b22445935476922ee7a9526aa2c644189d389353e9554d53110689cf5122744ea52bb4ab5c3b5564fc7eada8cd0d763f4a4cb4b29aec4cf43e96a769f7352a87b26c9096fa19aebb25a91a3a8cbee8e22e7dac4a19ae4d5f6bb15e4ad1d558fb5dbb5022229aaaca2a6ab10ab9f9a6a711d55bb4ba94334eca10c7d99cd3a2a6a4b4d35aaee62b9)))) (br 135 (br 153 (k 7 11 0x2b44b61cac569ec4f53560a7e4d4a7dbd3aa2931155a7a636f15b2d94862cf45acb4accd42768662a63455caec9884b692814c5722aa9ac649aa32aaca49dcc58a2773d257354b55aab28a3052d25a2fbc8ab1625398b45388f14a49894e62d16c6cb) (br 97 (k 6 9 0x4ac5da545da6ca191355869d4d3f18d3644caacc49497667d1656c51764d9562ee56ad24629e56cb) (k 7 10 0x13b56c34d36315963cd435dd1c65c7c2be2614598cada634ca3c4ed6a70d3b191f908b1a432947f0e32caf1972d14595a8ed3bcad40d353c4d3634d135584d9564fac447cfac51a6a7659232476f1e691cb54309d91a9c21de6919a6b55dd3c2f29eae686286b90e2c5918af136a32ae26ed))) (br 144 (br 140 (k 5 6 0x1773d50cabc4c50c9ed8d762a73d9fbec659565565a48caad4e7a1f65db3c215aeaaaae6b33) (br 98 (br 142 (k 5 7 0x32caba5a5c2d586af1862d4fba184593a9991aec22e9e45e9630cb595a46d3) (br 154 (k 5 6 0x1f6d7252b08ab4a6ab39286919593fcab4a666bb) (k 7 15 0xa1a732903acad6a4aed3512462d57999d94998ba266c32ecd33a93348ecb5514e999292d65ba474f44cff1719b963948997f9d43fcaba9a5365156304caa5aa8a7ca452d4f91d96d230c4526765186757883ace52b27ca1a663ed4f91aed1b3d0d32bc5794b699d67227a94a9d47147619f6670c3579a6759593e4acfb50c7d9298bc8d7745))) (br 92 (k 7 10 0x94c7447d6a51cf3999f73509199eb5a8a8f451295a87dd9450d76b59682e7435dd44a198329a29299adb433e3a1234cd9459532b596891a8ebb33e8a34cfd9acc4264a5c5d7653ca72a733b294f1235dc5c98a9e8a1e73329e6b3d) (k 7 12 0x3bca39823ed174091751d7e59d43778b08e29965aecb097e77a7458d437799625df6a717653a2e326a60bb5fd2a89b5c578ff5dafc94a3e538ff5db2eaa59c61afccb35c54d6efbb287e90a5f2c242df4fb9aa249a8cf9b93d4d5e233c48e9e99a2e22e7da0499a2956bb0cb69a9d2a0ab65ac469a9cfb31)))) (br 150 (k 7 11 0x3ccc35da443b45f97256a748b9fd775715e2fcb95dd14919da61a8c1314aaedae28a9aaed722caaaaed5a48c8cc449ac7d97331335d8bb4d894c5c4653a224955dccdae4351922e5aa66bb6591748c5acac4467a35e3298ccd72d3) (br 126 (br 105 (k 6 9 0x62c74a2a9e2e95544996515294e62f33094d8c4094b458b8c58ecac29e9b659722e5764cccb2e54e2727547445d4a4caed8b23) (br 93 (k 7 12 0x2c73b1438e92986886c5e7218717a28b3d0d0d063a198717ab91722f43a5cac9e85fbb54f988ad3167217ec511657c34a7cc68a19630c776718d1718b3922f45b78629315cbb49cc5c9da6a98d3eae172ed1634f9174f45e972325258cc18f862a6b3d4c6464a478cf4439575511657d163333) (k 6 9 0x1da879183063e4c646ed51843a6e9f13f1945c609394d4fe305471f99b2c4aeae4767e08bad9972315a65c6666c3))) (br 162 (k 7 11 0x14e62cc51712f5cc4429e4695c3491a67191965f92b21abb5c9432570d14f31b190d17719bc9145f972678b97688bccd1348c98a1b2b538ab0ea79a958a7116162a522eced4ce623152f8884cd56958b95dcc62e22f5129f3d86832e675527632e66bb8ca1c32c7f99946578a714a53b15a737) (k 7 12 0x91cc444e624ce3355262a580fe5ac5ea32b0b55dc7e730d1da1872b3ce7e53ceda5951594b2ae22742e6b37bc6869d674a4bc5130e9ba475950ea2c50c591cc42b4bb62887aac66673d15734d8a23ef39f876c8e963ccb95253d0c55d9971f44455a9e9dc666735)))))))) (br 125 (br 147 (br 151 (k 6 9 0x2bc6b97eed1ae22ea311286a657e2635b3bd5a12b752d486d15355caec8690d2953556972b108310e79a4d5e1e63cf0665504ff5d8a0a656ec5) (br 156 (k 5 7 0x10d1352ee1a988b130565162a59eab416aa8a045bac61ac5) (br 161 (k 6 9 0x8cc744acd72e56e8dbb428f2d56ac42e53f378fe7788cb04ad5faeca2a42183450c7a79ff514863a0bfa8ab455ade1ac5) (k 7 11 0x1194989928d764b5358fafc4d63e16a9317e37a3ea35dae42569bd442d6a2a0d84a0c662a15f5151d765052d15698cd63ead089a6ea8ab4bb8a8a3d461a9a8c1293518eb14282ef20d3d568a2bbc63a0c5069f790954e9573d0a5b0a366392b19557496289d524c551491a8f3d15a8f98b3589862d44a2cf62ef3)))) (br 129 (br 151 (k 7 11 0x3b5311773d23a9aa7a23d1b98a9c88a3a2ee362ec98c76de477064744d52641b3caaa8a9aaeea223a89998cfa3ae42367a90a6a2e41036146a745ac6e3ac50cfa8a6626246eab518ea5a2a68f23a9d4de7aad) (br 161 (k 6 11 0x11346d1d0c146d7246d8a27f1b476ca4852d4c6deed2628ea5a4456553e8b5113b8ea6a53ccf96d1c2753f5c98a475825b889cd4a7c755b331179fa9e4cd2123aabb792144ec22ab21a9a8b3d) (br 141 (k 5 7 0x13152ca59412a34995d7c2b55e47cdc9aa62314acd4565a2cfc29d1e15b351872b67895d167f47) (k 7 13 0x45d2b26295cfc2c29bcac914c895b150a4d51556dfc9f935629da2b62a4fd9f930ed57895b14fe4fd9e4ac96a633fb5876a66af2be4c67e7f29e4667ecfc99ec11cb5afadc8c9192b55e2e49ea62ad3f898a7b3f5fa8c29e3235ca3a9d2a474a7a6f2b13267d1d7233d1d267350f24de5aa8cf49b94f9ec555a8f)))) (br 141 (br 86 (br 138 (k 7 12 0x1355e4afa8e9f8a79584d6a3139bc3426e815a963133acc7c51e67132c737a0d842b78d2c333a0828d042ae82912c2b19ac644e6a6a38a3d475a16260ce6b2314bb29cafce429ebf332c689cde82183390bbaf9df410eba0d46ca10260aa489a6c99c64ea4e44898341529330c1b0cde3b55) (k 7 12 0x15f392629cb3c2d6725d89fce53762d4458e73472a2998226335d29e3e0eaa5176c30c61e4c9438a2b1af93154498c444bc954d8b54cc9149c4c99a8f19679132a2592275d799534fd3726e62d6ca9a7e9cc7c9b9319fd448f9fe9fccd573528652c9ccdeca4bea25568e25f5151d763fd472bf514c55599860e053915e5565f5162c747f9475d92f4dd4767919998a3c663f2d)) (br 98 (br 142 (k 6 11 0x1153fca29c4429323cd894e48525e99408eb4cce3510b92651a2a49ca92995ac44a19373fec24ceab210a8a36922fc7fcaeaac1) (k 7 9 0x46497c353528a9a8718a886d8d132c24dd14eb390ab3188faace62144ba65864d50d13260d14ea5142ad0b351454cc54cf2b10a608c74848accec64d5fe32c234ab42ae48b956c11fe5fa668abb29216b3915151e834586844d124dce4a2cac44a57338a871227511574116a5c8b554c466af3)) (br 92 (k 7 15 0x97c7497cb4afa5e21a9b247199fd149fabf351564b51d27f354992b12b9fa6e97d1497c7497cb44b62335a89354fc95a6a8ecdecacf0a94d5194989f9cc95a5cc74d9355892f4ad2d4d5774723a4d4a64d5134493526aff958afa8f452bf358cccc67abe4ad5679851eaa9ac665b1f0b52c24aea3558ea5a227619a88ec4c2453695c4662584318da549d495282c4875b0cd632ed) (br 140 (k 7 12 0xb1c7c579415157695090b0c4858659958399265796e8b0af9fa8d92132b70e6ab0ee47ceb25e569fb0d2212a9910a515327311f4fd2247e42c315950e7ea35da9ca38a2d45475d95351d358f93f04ca468f2d4d52b8aafc22d4699a8a57d2f45533266a9c7c4d63f632be5e933474887358c49bfcafa1d76cb) (k 7 10 0xbb47c4696e9ac542569b8a89b8e9119aa9c48a3a5db2c4b63e9984d52264a9dda3b429ddb13448ed19e76c4c9691fb29db114acc423a51449d465664a9ca8afd9e32c38a224d5625da9e8e14d452544aec24cafc5fb2c9a8b1a26899ca6e95a9e2b0d))))) (br 144 (br 140 (k 4 7 0xd72ec53d960d74e9573d60d0c1ff5596a6b2f) (k 7 12 0x12b2471d16ed71455196ea726acb196c494b88bcc91a268bd0c8aa8613744dae2754ea3116cb9c9135853779a244ce2a266c145e86132b72821568146b05170a9cf583139c8a8a6517979454d44de2a8e8b19ade4287518ea8a2ee6b610992c455a2e8146899cacb79febba0cf622c5050e5f5547e2e26761898a2a6b6d133a88c99aa8b6188ae44bd46659e63cc9ca2e2731)) (br 138 (br 121 (k 7 11 0x133b0a7455911a2865d16929513f4cd5e4cd7615f333985dd145dccd3a2573f0af1fd0235ccd5627f23040d84b14469f3363b144767a559231fca3283332ac3be668fb096144c9694199d558ead0a94fd4f9689ddbc5dd8c31e8e315773f918b0883a8cfe570d) (br 136 (k 7 9 0x2be8d2dc5fcd49b0eb246a35f87348d4e65cf45e53a29535a99fe4cca8a8e6e54422cf2b116e20d374d8b59aa0412893bb89d23d4ea9b0ab4959764dc9bcae961ee7e27f2363860aac992565696e7b32e66c5) (k 7 12 0x1634f53518f3714f459633c91960ccc35ca7518b16586b9972d4ae1a26f2d26e5454f2b075265624ed23a88a7a08a960d54295622a675476a22673760cf424ccf2242ca64e226b6955562504a52d4d589444d3633c99779650228d3360d855a025c88b2812c44ca82a8962cb1322568fa0556b72f652e8a19e559eccb99b058b39))) (k 7 12 0x11d4cca3a2e51e4645e5a23ea8dfc671ec919358fa8e7e2be8f32c7fade67111fe9b9379687fc449ea63130c747c666626660c6491886d9657119fd0c8b8a8d4e3227b111731313a4b5731999862a6a9d3fc9e8cf9ac445dc5e7e1731117262c4c5dc5e8b2f02967aad888892b4c58b8c55153515664a6f3d8984d55a5d92b62d4489d1c9ba629693795cf61b39)))))) (br 119 (br 137 (br 77 (k 6 8 0x5893b4b078a761aa30c72762aad15ef31da4a5152765c92151662edaf876adcc78fc6c699495048ea6b5d2528ace494d16372f) (br 81 (k 7 10 0x4e51549c3cd723cd2a13af309d56ce456b04b74b0a1a9e1e272c33b64e4e469cbe6624f434bed63b49493acfa59ec9388aab6724552797856c55e68b1da465390f70f17286c754e11331435194a91533d7e16a99b3d5b1b) (k 6 9 0xad0f6a5d0c21e7b10d93a2a8b56ce413f219ea7222c9929e5e2e49f13247abc1bc8f2d8d6a78db4c63853e528ba58c79087b878a3cac2bcf74b0c56188f5798e8b93855e829322e36f3))) (br 97 (br 139 (k 7 13 0x14b9ec8c49d1e5253d18b45bfcac22d1e65ccc4f4c132e56304cb99d5c9ba1a25856936bb15298b149d63c4c61a9bd650264862d153752bcc8693308faacad5a11595ab4f332d8b3921e32d4615a7f29d7743) (br 135 (k 6 9 0xa1ccc18a3c55b4399aec50d5a143799fd76286953dd2c4f531919239c91f58de69b04a98b454a5fa2aaad3167251553a1cac86a8a48652cb) (k 7 12 0x951e2ad242c50a71da8fa532b1e2948cb47ccdfb190116b1a5bf64650e4f0d25608f47c3fcaec333658569228fa3221c56a667b2327a23e324a48f56ccc3168a2b490b16532b7e88fccc5555a62c8c47d5a0b5b0a052162cae720c5a7ca5450b162c9c4ec7de715))) (br 121 (br 139 (k 7 14 0x2832f4b539868ad1634514196c369315062caeaa4b69251663330c54c91d2344b18a554aab2a2d115628722a628c546df50231462a648aaaaa2ac64621a911498aa8ab14853110e3092290a6221d31484438c5516f298a43772e9314863ba129ea2a624552290df527291635dc7c2745ca52bb608aca1f0d2472928b155888ad648ad3d27a0927989372e43052a5cd16433d) (br 135 (k 7 11 0x32c94a6c47d122b52611d7662915314fb410c5a4931a7860a63459e85272e8953c1234130692ad4f4de12c7b32cfb331415cd1212abb32e9e1ec5caec94b2e7a18a49e2b41568530575da547f4da645250d4495a47d36b5) (k 7 12 0x3152b47c2b66a94d244ca82254c599cc413daea9eb191a3e968a0c7e370d182555622649a9594591d4cccc21d2645962b5b0a3e4a4a0c7d5a0c1505029f29440982a0a64b118e283913063621e52ada4858ec34153c55d4558e831b2c2bca9e1cd29a0cbca0c7e1a24f4f0bed64addbd3a2c495a2ccc4bd1f86d067b15))) (br 101 (br 138 (k 7 12 0x117272b1947c39396393d27b3916747e82a7d852fa593d4e61f2316153d8a4a4c756847d852f43d1f8c88b8e73723a8f9eccc628734ce6e2b4c5948c12c51f2b0a9266664650d0ad99e052215abb3158245c43a8ab1ccd62465495144e50f5921a62d8e831b) (br 135 (k 6 9 0x5ea7733264b51461328bcf68616c7199aec9988ea663e46e52932763e85114a759996a27c938b93d2830d4cb141a6a7cf5325a849cf62e4e529233452733d4d666b1) (k 7 13 0x4cc99c8c5da672b0b0a5731465da2a6874ee66276ed4a4b1a7733ab88ebb443cce6e26ab54ce3f1b25a23f3b4ae4250e3a283292831f25623b434ad724ee32ed8dbfc9191f78a5a2831f8dc344bd395d894a72d355c94d2c9c887a2a3a9dccdfa0a2e14a2cae62ed23a314bb2252b98ccc51663298d9430bb9ed2c94ccc98c6e4317))) (br 93 (br 141 (br 134 (k 5 6 0x22eb2b3c4b5398b963a0c544ed6a2833b539274ed331f) (k 7 12 0x52422b415152b192523595a4a4175393887123ab69212a592beabade6b26a9da7e33551354a50f45d7245d5b431339d9fe2b50f9689dc8456a93354a5fa254ad8ac7c4a85aa54448732252a2fb1933908769cc99a24e20e69dcce1e2545152a850e290a8e2f3123a2349f2624693e5113e75af89f9da5210a9f24e2e12b2fe6290bf498c74a0c5532c5)) (br 149 (k 6 13 0x18b15062d5c99dae2e2bd26a183162ed322e5e3d862c544a4b94cc64628b15cc5ccefd22e45494c5d8a5c83dbf52f8cb04116931574999c7b7e849c5e7297849c5e86ad12918b538a9534a61eb7) (k 6 10 0x8bbf48cb043f52f8bd2c47e3225f3d18b272723fe5f1f8a88ca52c116eaf18a56ce44ea3e2b65a93d0e1e1729f1e2894e43155b5712956d0c4c9823c55b2f0ad6093d4ea8e2f33))) (br 105 (br 141 (k 6 11 0xed1f50d13b76933190fa5a91507daaa62b108f87abe3286a9cac94147af214ec1aa899ad66286a54465314ae525851910e4755f2b99ae4b089ba93618e915436728791d43c98bf460c5656c5) (k 7 11 0x45c4f51d99a762533b87833cee2e0af76a543d91ec508b47946a714628ea3539197690d8aa6e4613d53c5c5cdfc8bdac43d8a4550fb58afab99c4da328aa3e56fd21a102b50ceb1629176093143547390b14b8b92d53622f2b53919094cae2a8ba9d8245d154c8456b72352d472f)) (k 6 9 0x21e9b2fc5b94e5fa245f89bb193e87c642462a8fc349896121f199990f2ab1d94842ade3eb90cfb191547ccf4f8a1a7e8bcc50d8e8af87a545797e2c5332d4a4c5d9ead))))))) tree4)))
set_option maxHeartbeats 0 in
private theorem tree6 : ClosedState 218 (0x2000000000000000000000001080040000000000000000000000000,0x141457f100000000000000000000000000) :=
 (br 101 (br 119 (br 133 (k 6 9 0x30521162182b13ed049491b9091b8684661e9d2831b8e8953544ad065a9921e474ce43498c7636b51294b60e46c51cb66221d4f9185ecb58333) (k 7 13 0x12b4ec1aaa158c8c9492e2765eaecc54a6624a458cd58291c6c8ca3a2531b60862cf52947e46ff23e9885767aa3ac6470d23a475295a52e1e45d98a2652949c6e6258c2dac690ac48db1461a4a9d91919494229254eca5830f091a6ab19ea8e28a9ea4ab117b2f1ab3b1714397a276773599887a372553c5198a5d9354ecce5307)) (br 144 (br 152 (k 5 9 0x4d217654f40839852a995d94ebd17242e33352171d) (br 145 (k 5 10 0x9992910f6162a924cc59571ceaff4f9ec1c8ea5a2548b29e9f9ec4c95a162667b0d1aa42e6b19) (k 7 12 0x85c35191a71323e2be2f49f8fc6dfa2c427d633d22217ab9266831f86869ac71f7f85e92a4fa748fa8f1b87bac2d4991de221299ad5485a6b3d435192e57a2e48cb545c913351731114999ca4495a62ee5a8da652a2754f25a8dc94a712d8891b9accd3e14244ac4c52229acf453e6a979325e9e73314f9e8b162ca51707))) (br 134 (br 145 (k 6 10 0x1255c4f34f987114742e682bd23ea194eae94134863c95724f47997a5f41c3155a929b6928cac483a324641fedf515d9192c4a79e896d0c4965aa5d45198f8a2a829f47e1699) (k 7 12 0x9da6ac5093ab52b58d1c5389f24f6f22693d7c4ec3d633d0b5254c74992529d3e2d49aa9d7a2574349c88a6d194cc7c9e88ca663e2d47991f55c441a6728c9731d1861e4b9a0af42f31d5050a50477464ea42d6a99ad889c74afa1f2b49c6292b7bcbed2970b6a6cb77b91b85a6a204545197b8715da16998e84fc2d7b3114742d7a494c39a861ce52d25e8fd2e2307)) (br 99 (k 6 9 0x10b25ceb111b0a932312d4c8fd87cc429f238887b96e1f2524648eba1ef2b1454b52b5d4c87bc3e6648e4b190a0a3af70f7aec2e624a42da6eb147caec2e4713) (br 149 (br 79 (k 6 9 0x13347c8f9238c892b05318dbf49191f75bfc2829ac967a8f93599c3c4464a10f3599c1c839113e8a0cb4699771d4c843b4d4f0b) (k 7 11 0xf653aec40ab4079539d5821d4d5988fd24aff43dd69310f4b89d12ea783aac50925558b92256a176791fe5aa254e8d0ff8ca8220f3146485a2683cf487a0f2594875bfc7fc2e3a20f3d0875d94f2588a64878b9859354a52d838b94744f5424f52b298988ea6a12d2e4d66291a9e32bd)) (k 7 11 0x888de53c7c43e9e46d114b6670711642d0f53c64a4843c6dfe14e9d4de0e14e9d878eb88c948589eca60e89896b5441d7b4ce7a7ed54c4ab230653458c90f0959492396c1c3de5b131aa4a68a26707aac669242c988a69e89f4dc3c91a3e968a14ce53070790f2712854e1ee7161c666abd)))))) (br 119 (br 133 (br 73 (k 6 9 0x44a652925a94ab44ca524fd5a4c547392664a4ea2629fafc4babd322fcaf43b544349723a96a652945eb621b1d9f85bca6631b) (br 81 (k 7 14 0x1292533d1732d2730d2324657e11d9ea1a994a460c652a26b1943542435352371d5c9148684dc34a19c8a19491d10e94cf49cc351256d5721e9cd3c5fcce322c5737d0bb4a9725f88cb55074e50619e8b92eb625c8917245d124b06f19c9629e4b70ebb93d5719ce6bba18a090f9ec6d071194c62e91a3f394dd8c6a845a6e72c73064391d8ba52ad) (k 7 11 0x9bc6c1299fa62a7a184a6873f568a19319a9439eca4a1cb5820894c982732af030e7338d81ed2e53d4e45ce74326a2ae9f9692918b3d91960cd4e7330594d54e4b48ccd6668383aeca793253ad644d03ab8af246ad2c641a2691ade7210689a46af0e6bb8393120e67d8ca0c8cab8b59fc0e369b))) (br 97 (br 153 (k 6 11 0x9aa3b254bc24ac18993d27f258ebfc2b63a0eb1d4a63252452c662efd15b3da5614b592725168eaa955ada57294d5164a450ac56112945d4f355dc1c4e8286a73db0696304a1cfd761ed4341e570f) (br 148 (k 6 9 0x13f54d76bda9703043e4b8b4d907ad84dc3e97230abc1eb64d93950c87c96971311d9291d9793f305fe27f25878a9a9e98a1d217e8c53f49c9ff25273351425690e90d160f2b) (k 7 10 0x40d2321a13958a6b0d62d6c49491c34a14591995897c0c81a0f2b5d8632829a9d58a4344ae469ac1d9f471731ac9fa6e0626c69a4f5b21f4b9189b15b3d93649696a7316262430744ca0a6b0f476573d))) (br 93 (br 129 (k 7 10 0x474449326b92b2512f41e428c895cc498d0ca7cbe3b4717a17b31a083dbf4a3232c19a84ccc63b3d0894a89fc6d1626a89113795386096c41d22879469d3264a4c6832920e4bd1941d164e89ac1e5a2b4a1adc20e77079f94f24b0f0d79ac658333) (br 149 (k 6 8 0x60ca5331264754b190c1b1a3a4d52998c6c8e89327f338dbfc4ecbdb8ab29a9254ce5307125a0853d83334f66a0f73324e530f) (br 153 (k 7 9 0x11960c5c9db0a62d4367963ad9414a6631b24ac9ab69f89fcf63aff16b4e543495829f84eb5d3b8dc3c4b525649195e8a2c652149562494a2e34b19493b1924ece25193b28c4f9310f3d9fe59cc59d9d438d166b07) (k 6 12 0x22f071ff3b1296089ac7d2925f3d679292c735ad94127a714866218b5b2624c65e9fcf49dc7e1a4ec92ca60e2771f131a0a3a9dcf4485464c527298791f27f3d4a5ff1b)))) (br 105 (br 131 (k 6 9 0x508a56292d4eccc6292594abc4cd294e88b58a8c2c4b9678af13592ac6529b28ea794f99821d628b26e5e8b92121c47b266a246ada2c98a6c4c5929cc6c48daaac9458bcae52a7) (k 7 13 0x5393b24a9b58c8c94cac9da964ad4b9492399c5c47d354a5192533dac92b988c513ecf9d8cf8ec6c1831b2d91b28caf358b94a4c53d850ac516ff11233c97a9e8e0d74f936b126a8ea9e7a1314fe3697a9e53030a74955b6797945c8dd05258f88b163410ad64891a8c8558a9e7b0d)) (br 129 (k 7 10 0x67857a9ccf3d947246d735d2c47483a47295393d4a59f1b057cfd3124acf9594327f3d1579fca63693086add621193a90ea79e897a0ebf04f89ade6613a8da96b72bca5a9e52146c114e47546bf1aa648c99aa3ab514221d4eb167a2c475325e84356e6bc8d6227e91c949f86bc9646b124c41ce64c5122632591a9e529b) (k 7 13 0x246af21ea721f290b787c7c4688edc4ea4390f3057a23a754c87ed6c43d4f2341d6235cff1235bc3d0720e9d2c666474ff2b698c3c16e4d26d4f079487fa652921a7fade3e2525ab5c9f47426ab16b93e8ec34b193e9cc1d9e252c148c94857a9cf64d91d8dc3c2c67a275238fc3424a9d94c1e26a3)))))) (br 95 (br 137 (br 131 (k 5 7 0x49422c863fccc48652c510394929a29032f49f9ea9c4ae670b) (br 152 (k 6 9 0x1373248ea7a32652a726e3ab146498b0d12ba08f34953d94879937512dd198e8b764bdc8bac250517798c745e870b) (k 7 10 0x4ad171179292b8e9494ce5a3dd0b8c893c2c92a32f713a495ef33b49190930d1417b8ab99c948fa167f90b8ca672dbba9427d1d55862ccd1627c5592949cc549c0e5642c85a8c495024faac8b8bb041fc45cccc529e063143149ba0a3b1f86896a4f0d22279c8616eb))) (br 131 (br 94 (k 6 9 0x45c0c1c49b51c6c519333a8b545d333fc2c47d298b8b94f4b28b92e93f3599a744f64294a32326ca5a8c94ae1a22d3ea7) (br 79 (k 6 9 0x90ccd17206267195db544da16c908cccd764add626f3d16e62cce071116a27b033ce4a216a38b967116a88c52e65a8d93c555673157651d5c758d514ec118a7b5dcfe6735) (br 69 (k 6 9 0x45c9dc0c99a0621aa49a479242a4a2503351352dd1916a53c6e063549990959267358bca442dd62524cc845dc5e662b32b27e99aee0711) (br 64 (k 7 11 0xe733113252d44d6665a8c992c844d64228b4916b3d8891109da4993351365b98b2992c0c5a9861933592c342067f5587323e2b8d6818e631a1c564a1d5d4b79a06999fd7626a711fc94a3e9b0d63fc2d4717) (k 6 10 0x434d53248c9aa64cd44c9932920620d034c96a32479a37214ac446a29e8c994c0e4a1472d27451c6ca1907030f6418a539cae66073529327f0c68715e81a369b0a539aac9888f8da8e2e95))))) (br 140 (br 133 (k 6 11 0x4cc4a97a53c8945dac569aa3550d3b8750b78ea64aca94a7912d54a98e5ed0cac94e4a535aea671b11611daeaea95294a3d153229f0321a8b2564ae069513781a7d4e22c952569f31e6711) (br 129 (k 7 10 0x2764ae222c32b4ee3acf13b6a92b88898cad3f4ee3abb137888d59a92549d3b8ecf46a8d59d8a7aec92a5b2b8894f2af2b17675d0e6a1c4a1946bb11295a86a7a9c4d54e5c95d4d64a3ad2a9d8eccc2ee229a8b5d3c27e9992cae3af712a9aaee1bd3510f69257776795750cb72af1b9f89bd74c3758a712a992f66329) (k 6 9 0x183175d899c7cc3958c749dd6484bd8dbf48d98627cc775bfc2229930e561331f75849e7e75c4461cd6370d))) (br 134 (br 152 (k 7 9 0x854944492f46d72225031d2165a63a3dd675266a14f5928f493ca9453a16bd095b296542ca75e846d365bbdc3ce568dc2e822a29b2dc595e64de362949516f43b3c2e3a9921616ef71e68dc2cea26af71e70b448954d67ac9) (br 117 (k 6 10 0x13792a3b5123b3d1e72b1365398b1b1864764a62c9c79a8650e8e9391b9bc2cac94108951cd511a48bd5c89ba6c31d0c21de618e868313631a8d331f) (br 159 (k 6 10 0x11da1a5e3dd6f030874855633d865dc6c52892d457646cbb679172832b7b8f715a1fd32bb8fbcc49a228d8aca3b5d53d17a18439364451daea9ea0a645cad49bc5de70b) (k 7 9 0xf395bdc2bca14c8f344c2c7ba3e8194747e56444a2a5a9bbce177710b4ad764ad11495ee93892a872724a79cad3b1762ed2b9ecbe064947e96a90ae4648b94deb20c99ad64fb852de214991b9ee93e4e36cf)))) (k 7 10 0x1e71109e9a6235918f2911f4ad2a26acf3153e47c5dcae2e0933153ef3889fe4a4c51d652aec35906102bb46e86cf17633e7a286bb4851d99949496532b26a3f5358e98a04ad45214cc757694cc606d7))))) (br 107 (br 134 (br 143 (k 6 10 0xfb4116252993250eb51c5cb522675a643e9393264a2ec9ca96a38b8a35a8a0a56bb4ca04558f32dda62b4992e4b57585ba743196f1b24ad351a7c2e6222e63a1e489528b728d923ac5baed3295) (br 158 (k 6 9 0x2143e8a73a8953c8b540c44205762246953c7444d4ec926a1119a9f6822228da7d4e5f4754d56ab12823f6ca2c50a1fabb4a87eaed6a99) (br 163 (k 6 9 0x8193579abc445fa939512266ab5141528ab88b14236a33ac89aad3e1f5022aceeb1083cae0640ca38d89518a5ba0646bb) (k 7 9 0x1fa93a645c9332523691a9c448539e6b2272819a939244b98889ca047758851bac4d5471b48c9296af367d6c3c889a089ca066a14a692e6220ee8f0fead26e855885a97311103351731d1321948951ac59e2770320f2b27f1b075a5a994a92526503230b156839d4c9348d3251c5d7751)))) (br 129 (br 158 (k 7 14 0x2eceb88a82162779aa3ab92829aa23491d64455f9f94b91ca48e98aaa8c19a89f99f254cc993b93b14eeb14e9b4f899cfccf3ad171921eb49d616ba3a4e8b6784deb2b1c444ec767e3ce472b2d257d2975c4c26a94db51310f3b92935444bca4b295a8cf222bba78b728c91a6abb99c1c14e93949024a51a4a53331) (br 153 (k 7 10 0x27c2c4a775a0c41a2644e9611e798fa9f10f47a9e569325a41cd633c8399f2d12392a0e9d9da8c314b518aad4f841b3cad2d54614a8f539135ba2c50d5aa7843b053f1dc8b8c92553c94d0e621518889d94c949fa9f2d07fabcd60e55d4341e56bb) (br 148 (k 6 10 0x4ad1916b310c959555286b598a331d2332d1194c6ba4c62f3513f9d8b12ec7722e320db2321e9fbac4fe77074d845abc9196abb0f64ca9e564ed4b20e98e4498974b50da4ac8d5b25) (k 7 11 0x1924c9732526a8ecc44952d889259a896c652b12d5198a5ccc49f8f6465d641e968d93595c959e4b49ac1c3f51653cac2545b8ea6b3112b50c8e4fd434ae9e4fd4f91c957751242988d58c82e65711485199a850e628caee3a2654f5065b47)))) (br 139 (k 7 13 0x18b2509aaeea233cad53e52060abc7f5dd453318329958bb4a53327e32315251d6698c134d76951e69f8fbf49c84adb6524449ca7f29928d5445292669f23e25f33a894994a565a4953127294b142ed222ee5669a5419ebb99a2c99a7e6b07092ca6564ce6212394c9499cc52b0f) (br 144 (k 7 12 0x1724c9ccb514a898dbf446c95c467a2371f92c3c4ae7e91bfca784eaac388fa5a92d4caee664d51192c1c2632f4fe36888465773f7f8cf16e445355dccc9e98b2983a2c67a3e4ad1918a53c6dfa28cab7f8a3a3f2553c79946464c555cce0e9f) (k 7 11 0x47c29e36fd156ff099a4aa38d93375887275e7071262bd8a3cc5397644c6dfa4751b27eab7f8b5176275573313a34d235dc960e0fd49535318e649aec39926262738da26ab8785cb3c92ac499a6a96a4ac504f5e71162a3efd26692c1c89bfd3f2b))))) (br 98 (br 148 (k 7 13 0xa71363cd561564dada6e928912b4aad6d3726aa72229ac95171711a929351632153845b0c45ade6f030879e6ab408ea3052546a548592b7e92b4dca70b12354e6d0ad9b88f95a2e0616e559d4306568d4a823e56b163c6415b79bad565d9211565dc5d2a0b54dc2d8f1f1072564242d2d494858af2ae5a92a2c958b82b5565b1d69d121839d698cf5454b606485254b58f13) (br 136 (br 140 (k 7 11 0x4949294f494b1a9f339aa7c469833aabe525352944b6573f41d5641c9acad9f03052d65455e481d3d4e24448a2d870d0bb92b1c4ae9248e1a31d4992933267514e65a2922dd8c8727337a294953c81d166b17) (br 92 (k 6 9 0x45cb504b8f73f10acf3ba9c2ec33cfaab4f98e1f52b1f18291c4c40cee07d3daec43aac2aa6d3e2ec8d1d52b07) (br 156 (k 6 9 0x45c9f22f1f117a2a5b130cf8b88399e81618b153c344d53e6393d8993527a9f8387b14258b3c44c8fcaece52562a51a707869a48f9494f50725b134f98e1e6678eec329c3a8bb40ad61a49) (k 7 12 0x4f422f6d96846c0e7b0702944271164b1285e62853e30ca74194114b2d48c34286c3495174d8b1538d311abb2b69faac8ba4a9b8f879c8cc1898a3a9c2575b2573f558609dd771f0ca9e89d14d3d95c4cd349)))) (br 154 (br 131 (k 7 10 0x38aac38a9c8c9b4b4ab28ca549ca328b13313b03559255d9e69f08523d1626681aad3eb12c2868f251c9f28e87a3c4fb063230c3ce1a90a2c9f9ca942ed2f9295543479ac8b6c8485ab62d4c338c3445e760f6ab75c967281) (k 6 9 0x5598e90c3d0b03ba9d6215e812c4579233ad622254b1b478af1253caac928c3257679ca95e70d20629d624ccff43c86a071b4788faec4ae06ab10b4f92b81a944f8a781ac58319)) (br 160 (k 7 12 0x183491148b98f2d48463a4a90c7ca49611d62b4db493c88f2157230d631873742ca4c8d3f11663bad130d03badc47e9254c779cab61a49447c34d211792c4c1072b47d13568c34796e0fd95de569c0861ab48f58c3512a5) (k 7 11 0x121117408694aa432d1217ec7c4860e41c793065a1e48ba45fb191020c756a4632272f30964f90681244d253c4195aa70e234d5b173cc348185ca7307908929255b91e16461a255b4986890c2c90c1c8390796a7a13f17485fb1909bce5494593b3cd6e2047920c40a7c61a451e054419756542917232c30858c8f2a756c36b2b1))))) (br 92 (br 137 (k 7 11 0x26275adc16a75c452eab0f72c5565b88eaac3ae233d2c4f736c0c92a064b64220f3d3dc4dc2d5e1634114e85c74908b585c45569f0f38584eb4d922be223dd1f2428bc2e3a9514e4349ea1b6542879c2cf74a90d4752d14186a5aeb4c6aa3ac5bc8d3141e8abd1ee7583bc2d464c48fbac8fa5d2626f231ef1f42d36c7) (br 131 (br 94 (k 5 6 0x12d5d45392d99d94998a7ac92d486e34514f53851c2e2e21653aac51b4e6735) (br 79 (k 6 10 0x92d948690d4a881d964ac910b5a8a8ad61a968b526703484a8c5e8a4f4cf29cb12764b111255188f3cd1a13345cea4e9f467ad447a9e222627b23c57a8d9335) (k 7 10 0x2664443acd67aa705f438d33faec4d55653b3c13555a1475589252d59245c75c9475ad62256492b244354e5ac440eb3d5393d5457667a6735819dc3f8ea4484ca2f2d434679355dc959211a25134cf13d4c9fc752762295))) (br 143 (k 6 9 0x4d463a14952d4698b126576891762ede6255a646c5abcd2e34c25576f344cfc698998d89979b3c29cb53a8c75889ca8a92c4463d05324ac37a6d7aeb0eb418994d8c92652a3cd3e5057b23) (br 149 (k 6 11 0xd31ee67aac3d95abb2163f4c23de4a5a8a799f511675dcf42ee7e1ed5f0b3dd329b22244682324b19283a87f4aaecab4ca0c7b8b523b2567a3c889922b4852645d9ecee11181aac928f6bb4f97aa7) (k 7 14 0x3dc4a83dcee7525418f3f85dac48ecaaad05323dc9fc2e2e2cacf3de4a3dd6a04b53323a8aeccf206f712148d325a9358bc2e9e9b1566790b27e67c6ceb3b94145d7a42c4c9631b2469f23691af6b627f0308cc466a90a630b17b23a7a9c1bc9fb1c91abe167b858c9479a659e1d6cf4786396e99123679ef2541842d6e679dc9f2f54f37))))) (br 134 (k 6 8 0x30aec50e92233551458ca948ca16b2b123e85b244c8b7119a2cf5621fcaf2868cd1c4a96b3d5d84894e95aec92b4e3e2d491d3e1711) (k 7 10 0x92b5511088cb577470919233cd2448d7653c66233d25a465aa648b71771988ccc35a665264a4953a2d4a2ccc4ec957648cb553ca44f62227aaadc48128a92d2652264b51295dccd254a9112bd3f2b25223e3c8958cc442ec8a29d0e2061729a2894d5585233712622ee32951598f91b94d265a44488c7c28b114592a40ca64b17))))))))
set_option maxHeartbeats 0 in
private theorem tree7 : ClosedState 218 (0x2000000000000000000000040080040000000000000000000000000,0x141557f100000000000000000000000000) :=
 (br 136 (br 140 (br 74 (k 7 11 0x10d45d03679034994747494cad4e0fa1d61a4ae3e9923ec113d38a8576bf2f24bd330c15d94f2ba8881d1e7afb14a63a2e28576252a9305261432b45d4ecb08a33e3a43d0d2ea9e914306561825b81c75324dc873042c88730aa407b452ca654a19655ade28aa44da64eac5) (br 98 (k 7 10 0x2a2a4dd44795623cab45c5c614b226f454f5713689f94b634de930306d509494cb1c418d2117173a8974285296c8325d225c84f974a514a1914e45d17370a8cad392e94a875087325c5db1c5da7c2d90e9ba2d330d0ea2672bba9039e8c12bc61c6c8b2ae54d578d88b99e94b61f67b196c118681cc461c8c41a96c615afb10f2eb0d0e116cb40e6ea9) (k 7 11 0x11a9f5c827e1aa75091721afb0dacb588cf2c44fdf665a9d52d52ba868cb43465a1a25a88a8db5753a8cb1429f1f64c88b27d430d13250c0ca99e886a1c5690d50c5c3890d5693921d42fb58a945453d153290819d55a49d235ddfd1d21b475f90d23ea9544818a754cf5f6058a1d4a2a4eb0d08fa955a266b128e7287c5d9745))) (br 125 (br 134 (br 88 (k 6 9 0x4849f93f36c8ccf24254a72a512e528a53c8915ad645299e4ae7e486474f2424f64695bac4bdee26516294b54d4f331) (k 7 11 0x1265b9d4a114299123a2b24a19314de362b4b72be5ef7091d1d7e14b1757857c8e9e4c422d33474f65ebb0b5a8856d94569d456cf552254569445f9e44f47560c9e3dad53226b632434f12fb28ad9ed1592cf16353e7e2c73f958c74fe470b097a9672242cf2569748c1c682a5549724852f25ecf167a088b50a949594b1168597a5c31ea20c67e8d95945c8d32c5)) (br 152 (k 6 11 0x149236992e44de9647c512e6361d4ad8d553cf4b1055afd2a11b494e54256c567e15637144b995aa42655a0f33fc54b150972c70a92667e9b93f2ecb1246cfa394f4fe660b59fa9ea92f2aca667b03) (br 158 (k 7 10 0x1924ca2d0304999f611c5025bd1ea90992ca3aaa56a256a9a0b149ba9e1ab4f2734509bd1672314bba4a062e2d499818b1a8a7f1aa5aa4c469aaa731552a10791ee5950895a076353c14273529153051b49091a6e07594c94920cad0ad9a85952536d72c6a4cad5295) (br 164 (br 98 (k 6 10 0xa930418552650bacfd153d8814b8815c87b25d32b50c72c68eaad5246cab31d334108b558a9498439751d34897408c125d321458b96479a2e692de3591f90a654aa1) (k 7 9 0xa947c52aec26b518bbdc5589bc851616a8b2060623ebb28a7f6384091a7f10ea724d53151ee60932304baa66f225c79164c112b5f6eaa2a66a228ea7ccd3711d58ce6a796b2b8aa544a82e902a931c39b29454d440c0cc717667a56a2b9)) (k 7 10 0x9ab25031353093519e818a9453aaa420751a28c70cf639524d2c6c2b905cc0e8a242486b299095da4e250aa68248c9bc8463cae7213731d325cd4431c954cd044ad8f39bc816991cfe8a4fd2ba0aa6c2c5))))) (br 134 (br 92 (k 7 10 0xa10b13c9233ad426484d56279228b1324a13ec5c12ec517641a1495509929926a214f21f4553148550a9c526ea2bb291033d102c2abb392722dca8c510234ca44c90351be840952204794fcf4408794fd4454ca5aa5c48fd241e457ce6e2a4ca4b1949aba7e606973d08ba4dd667d466ab5) (br 101 (k 6 8 0xb526291939529e445c7927a629a6923ad3111762962a59c88b0815a92b5d45e52a126e45e7245e4e45ca73c95f09f9ec5e36315293dd16a9) (br 95 (k 7 11 0x294910eb296924c4eb948a564a84a4a6e418b39fea533c4192b53bacee142851d442922c54f875d2491cdc62a0d1626375514bcb424a6d3952ea62861253310adf44c4f2750f22a8eaa54aa64418af22cfe4c461c8ca56290b7b87b12995bad4e206793dc91a2c79a8e64c6d9ea9) (br 107 (k 6 10 0x16a4fe6aad2443aa7aa516e798af8585299e8b818cf146a714145b1636a913f648f2a087d428715293d0a3754a8510978dd058a26ead0ea710cfbea556a99) (k 7 11 0x12950434849e7e98df4c28f64ba625d0923ccd2a59c821f2ac312161d3c91c5e52a1095aad164ac830f69b618c353aa447841985361ee9b288798ea8f0f69b5a83d8bb3148c9728a988f3a490b3ce72a550897256a511b95cc4acc8e8299))))) (br 143 (br 98 (k 6 9 0x2e4539863ce2ea9026c9740b0d537d24219e4bd253218f49484955c84ae6294d848a8c34bd243acf552b515652461aa452a5656216996393f3049c94b159089194b394f4304972e97552d262ea1) (k 7 10 0x1492b45aae45ca2ec70f21427d998a1538b98ba7c2d65616a935c8619154c56a9329d4216a811d55aa911d1e48a96460a7a98ca542137a4a63152632915a95cf5522d572951425c85aae453a8449ab55226a5aae49bab2ad1262954ea14f8eb0b554cd45096b2116a539314f5332b0eb9e8bb2faeba4c5d2ad7)) (br 152 (k 6 8 0x2ad8a0e6a353c6c42c85ad4a754cd4509722d5323150b4f845932931e68db1485a9d532b1821e4a129ea9458a10ba46aa4b9538459464daa4b95a89ee145cdd44a6ea9eb153303) (k 7 12 0x4a44a5525cd849a9354a93722e938a9352d4b916a9aab49aa54458eb549354aca48195a2852b15538a122c5cc0c454b2304b99a936955dd242a4951fe7f858adc2c8bc55262644faa4b92065493f3fd3ea11524ca554e2e485a42a15dcf4818da13355aa62a156a9152994b93913950a82992a54a4f4a0949c690c50aa29e96494bcd82c5)))))) (br 140 (br 142 (br 80 (br 155 (k 4 5 0x8fa52a712b65bdc45d4a34d32c5) (k 7 12 0x5443c9a62a4958fa4c294da5e92abb1a6578ff5d8d394a9c4c89552b1434e56f7196197295384cc7d294994521495112a55d8bb14afb32dee1174aa9414b2b4aa658a3545db1a611ee17b555157649d446aa2422e55a554ac50cd8c6a83554e5daf43552a2ed7a39a885ca3ea70954caecf7309c4bc892aecf7574bda887ba3ec73fcd5448d549652c9)) (br 96 (k 7 10 0x1ae62bac65a7ebd0cba19519d8cb19635998cb35cc57593b277454fca896faacce3f1727650d3b5d98a3ec5caecc5a38d52e666494c594c0c62856ca454b1429e527b8a96290eee3dcc51ee57e67413246a98b29b087fb14b2294c51329f2f4144994a6c638a563f2b) (k 7 10 0x2f42b6922f4e3510bd38d042257e910c7123b1a545e9c6a22f462dc433d7b514885ea9c40ea2fb06d156614a89562a6662b902be670367a3e7b840d8a8b3dc315167bd847ba522958b714888f4a4f70f795a2e9f899d8cf74fcc23ad2b4fd22c5a0830a349961444a955527ed527e2965681b1662a9))) (br 148 (br 100 (k 6 10 0xa9998bfa081f526a12c6da3bca99eb5421a892b41b682a15f933236a76bc545c95a3548550858cfcc133c575632377d14489622c96108abf35eba18e77a3475976922857b25) (br 88 (k 7 10 0x10d24a5ea1ab9115b889b4ee8e2369b87898a4c9b34cc39585c96d76ef060c96ba51515143255e9155491586b2c95815e8b95d74ae9b60608b5d6384ad167914156aea2c72baed4434cee45a461a1033ad1c65c3c9dcad52c5) (br 80 (k 6 10 0x18ac70bf53d3349b5463a068d28abd12a4ac9b469aa51cff5ede44ae461748d2f5fe4349521e6bb5526870d74697a149c6a340d51253af62a15b7d1758a51ca724dab37) (k 7 13 0x494d51514c8d530cc46291a5ea44355163148d618ad24cc54c85d22a8d2f4d520815a93b087d46933150eb45266d53081ae75498c32658a510568fb15514ea6a98682133a484cdb662234bdb08bf35c992f6831519e49d143e8cb24c993ab1522a906a98b498186ad25de2dc8d35477a2e6f06aa9e562ed2b8bc7d2a5151531462a6432cd78aa343adaed554892b2d7ac1)))) (br 160 (br 88 (br 98 (k 6 10 0x12f5b2373118669cfc58ca796c65a1c49a2f378691b434ab90a2c9588f6591b32d569f0837597108b36d7445c3521659f6c73221072bada6e1fec353891a6f0d2469bc5ca3a672b48596a9) (br 101 (k 6 9 0xd521a548d2a514a85152751f618e6db891731eba2943ac561aad1f6ae87dbbd2b1ab1754842d55254557a3ee42890bd242358a890975aa242894283cc348ac854aa1) (k 7 10 0x28e8ac348f22a47a243567a8a9f49193148e7a11f031771b8aa6c1598dc561aad13f958bd918d59985dc6c6d2f5218aa849fa7aa38c9156831152e8eb454ea6a9f44561a3556e89538639b452d741d6aa48e2b0d56890aeaa52425ec552535542fb))) (br 100 (k 7 10 0x28a611dcd7146bf2c237bec5290dada473d08527aa5509de0c744d6ceb13e5458f235faec5689b538fb21a3ad3e5ea2481a4dae176a1292908fb46e1a5ea257f1518e5154e112baa943ad1491c557ef7) (br 84 (k 7 9 0x2dcc71f6bd0d7459f6a51967d8d7529329312a3ee2a51420df7155e85bbec46d3f7dc5457cf5aaa710f9e8c32564327295a4eb62ae8e196435846f999152acbb936c318efb4cb1430cab6297a20c86a2e95b2c4f68e95afd4af7) (br 80 (k 7 15 0x214999ee1b62a2558a3145b7d10d0962a5250d4858a5d1754f58a8a881cf51518e3cb14da08f0c88b544f7438adaa2a3d744ac75d8ea2addf66ec526eb089fbec544f95156ae33d8687b976c74a891a4abb27ac527abec5642a5112484af2fd4ed51767b8f72eea249cbb17ea78a8f71254d87ddbcbf1a9aa52c5512bd) (k 6 9 0x116c50c5368b43bd0e4867623e2e6f09595d846b98a3142dbb8c51b4628db4918b2121ea2a54de9909535d761df494849553b542554e32c7da9d12bd))))) (br 172 (br 157 (br 88 (k 6 9 0x51c86a44c91f66988f35536ef2667d8bd5550a2168a41e4ab90a5778a2a961aad18e779451c5378b8fb45e1a22aa924b5f90b2c2c8c7b8865a7c91548a3cdc8bd8e1a49642c5) (k 7 11 0x71484bd1ae5d93d4554e4858a0fb53bbd216a853996895eb04528bd8a8d72f4a5678c14841c62abd53865b5c9f1969162aa469a2a08952a4a8ab5cb914aad67886ae57622c77aec24a894f5ded322b030b98192157bed4ec9)) (br 151 (k 6 10 0x5ecc44891b6bc84909515eae4354216aa92a2515908c722abda8b243be369b877c6d376487dbbd216a8d75eb0445d922369b7795a17ad54957221a912b58ab1) (br 145 (k 7 12 0xc50bb9e98a45f0295484a3aa44948fa675544865b062abd2aa4f8c15db547d9961de86a9cbdaa88f2e5214dc8f9de9fd8c62d55222e45c50e4cd7a8bb2d3e31c8fb2d76286c7145778a3a958f5d13d4548bd154b0d56ac44f49990d9e91b434d59fbed4e304451de86a955a4853d0bd7dd44929aab15c85689b514f440ce256c5422a27c99ee47a257ec9) (k 6 9 0x4f5332a3452149ec946b9229092154899933a2a3c87a3eab18b3760a9460921305124dd33a8af456d27a1a7e50d1f49e7a58e6e2944fb1666b1)))) (br 184 (br 94 (k 6 9 0xa1a574707daecc92e6a24fd334e62a0b9a7c9563230cfa881bd4ea18a85459715133551de33ec2aac95633b) (k 7 10 0x3dc95d1c3dcc74354a4f533aa863977514f64b170539d6aa14e589148d92939544549de86cf54a284a727abf8ac8caaa4a3bd76122754949ea954e27aa5554468fb52c956218efb35e2b3b0a7a3827d722dd523ed92a70cb538cba78cb998b7294c97dac67609f21af7330cf2ee677d176c90a79e93d58a962ed5)) (br 106 (br 196 (k 6 9 0x53d471a635cef4c903a79034866621c4e56363162c97dcec98a7a9092199898c34957dc8c13b99d554512b3d608c990890cf465ccc9c974c921a90c8d6317) (k 7 12 0x508cb589923253234c9922a8ba7853a3ccf27f1f7d8a12c4a52dc90b26673b236759a635c50e56bb34d7953a9e484ef9989cccd517dcbc4acbb4e5f6196b10b14fd5490aec77ce667230a4b052199a3e2be6b25c5c8c953c7ccf18264aeea317)) (k 6 10 0x1125554251582909955d5551867dd16a317292a8aea8a91f2a2cf1212c63ea89d48fa1515aacbc1f6cfa887dd55458f85cd554599853bee2b3b))))))) (br 144 (br 88 (br 98 (k 7 11 0x13eb510b48869883aae1691a7c832ed544be3641ed22471b41d6a0ce4fc1d1b50d944e60e8fa5625707b48574ba48ecb2b50ca43ac20cbaa1256434ee714c88690d959c552304ef122fb0eb5b95e69c351341) (br 92 (k 6 10 0xa1538a14cc3446c29aa99250bbc4f5924f54307086a86ca3ecef077ac9430daaa1445dde4f531838c94c5557dcd44d66267881a349aa9e98a860f25) (br 101 (k 6 9 0xa9989f45a8a9504b53e8e30d13e41cce41c8a965161a5a641d154f652a1041d3f35595299e9152d45ecd66231d1b2839d20e690ff8aa0e7f3064a89) (k 7 11 0x24b1b2ac2268264c3463af224b414c93f2bc9aa2e7221592a126246e4a4ecfb46e1a4a49aa771b4c5250898aaaa22555288354ea3e964896487141c44abc44a656b0d4d90d41c83a4a98ccc355321aa9b4ae73152629fc7c6aca542ef)))) (br 84 (br 87 (k 6 8 0x42c29e0618b2b61bbc42d36558c561c1c5090b5c864cd67a18f4114b1d62bec316826487d26cc52e5022b2314a7a0994e2355430d) (br 141 (k 7 11 0x838b58fa245f828d6ad711a52afd123ed0d1825ab5c8ea52ef4a81dd6a299f6ab26d72cf04db3dde4c59693112948d72267a5e4894f6622f4952d4d5508d55c8b2af45ab24b2a7ad586a9c2470d1ae52656a5a09474ae521869720e7da2c50a824f1f683bae3ac5) (br 96 (k 5 9 0x9aa7a891299e8a0b5ccba4a5432cab8a8ff4a4d5539123ed26a11aa41e6ab92523ecaac1e3ac5) (br 69 (k 7 12 0x1570b2067fcac33d56fb13d949feef1294a8a75098b070cb3acfe4a58a17e9585851d7b03538a3aaf033ac77c9d9f0d20e7d883c543ecef8ad25423bcfb41e7a32c4d62b372acd59882c94e48e52859fc2fcfe2feaf031865fbac4492694a1667c9e1a2951d4a58b6310b86886bcdae4345faadf630dde434a54744cca58b3f) (k 6 9 0xef3ec779f6838ef3ee4ea30fb85b1c839f7031292e498986bf86862bacc3839173cdae778ef41c679358f8c785beccf3f))))) (br 92 (br 142 (k 6 8 0x4fc85cc43fe8e4fc5e6373199a52ef0b5a48b59889962c1c8d8c72546392acf1554cb16a2304a1c6e662675530616fb) (br 154 (k 6 8 0x85354bd13e3bcfb41d02b514e262934097aa12164c63e29d1b27b177795114e897d9391122264a98a7abb83a34245f62ca40ea2fb29f07b088935ca7c1e4a3be7ac9) (br 148 (k 6 8 0x1494344a9df3d20e868a70a186d3d336ad9413f4ce54d58690d21a772560eb516a20e18922b52ca60a8532c5) (k 7 12 0xb8ab3551a68d955c698447eba2845093ea71224f97140ad61b51067ad61a7791783cf483a0633dde264a7d54a186d94aa886ad52524a5d2351220f25a8841e4b5121a2eddf3db895513342d6a890fbaad46fa21a267234be0ebb20f1f1f618e412469fcad3231de70b03ed12551964a41d6a42b3ecac92ca2648985864a0e495657da6d9e1aed52e22bd1bb2c954ebd)))) (br 96 (k 7 12 0x11f17e65c1c9b9858dbec5da2a1dec94d63e3ec4aaed1f4a47d9322663aa08ef94c5692a1132948652cb412373514e9aca51247ca7c1ca0bed433d13544814d548d23a891f48e9aaa14ccc45f8faa483ed4e7fa36a1648a0a543be82a14c832afcbd565411973544c941557dc74205f677d053228652c5) (k 7 12 0x13ed73ec8dbbc53863bed7e14f073ec94678488b29b1f45e8a55796a896b88926422cb24c8ef448c43e9129153844a9436861106413a8fa05b1529446d4657916209d512991638d916915fc349191f4f54a22e2a27e0e0fe49afc53abdae1418ab1d1b0b2d062b4911b45cf422caf8ac35f641c5dccd1f4a5dea1))))) (br 148 (br 88 (br 119 (br 155 (k 5 7 0x256af21a4568e52e7295b4c69982cb13f86a2ef3) (br 100 (k 5 7 0xb6ae421535568855ccf45395a276d36a8d59ac3441cfa448895395a0ce1a90b2341d4325) (br 67 (k 6 9 0xc332c65dfcb09429999641d0d69ce434e3640cd34dc3c24da626240c8d8665cac958cb568cf4d8a2c9559258314eabed045c95a79285025f526f3) (k 7 11 0x65a1a989f4a0ab434d1665b144689b3cae479a0643d179585098a5d26a8932e3620e868cb989f42366ab9282ad083a2ccb3c931a0b148b791170f6d245ca7df44954f7996769e44f224a892e51a0fb253150d11262cc682434c525c62b048ba36cf089878cb8da1b31bc844cc486976435e76122e87a1b4f1767988d87cf74a5b)))) (br 131 (k 6 10 0x2049bc0c48a1f0d1862fa6e53aa44f66a1a677868a722e81073b8a6a869de0645c50c957ab9172315528b850b4c879e48b86b2c34cee285162468b19250a062e1029ac8c92c3606ad) (k 7 11 0x142772f450a142862f35143250af43de62be161dd4f538af15e9b29e8621739207471a6ad11e19e8b4dbce6e29c2a67e989d74126e53ad4be937b28baa19589f9dc40c5cc70a75aaa63ec52be305024c5234558e2257a262919d6c7172bd05a9f66245d8aa98f90f27a4d91f3fe56eb1a645c8c56c561acb))) (br 96 (br 119 (k 7 12 0x18b4924b6114e33d4731296958a38d89512a8d2f5762f5965f5695048d22de4989494c6fab485195e89468b73fc2b4c5a0df569236f224a8924a9ea54c52e74a5b142568cb28d1f4498a2b59e30d0353a1c53a4a0d3538bd5dc95422255ac922e32e2b37) (k 7 14 0x40c5c2546550af49a8a15e862a2a9aa24a0a66738187310ba7c5cbd92925284ad2bca71157988d3566a95142bd10b4590b49887a4d96a902e58a8aa4cc94d69253e4a9ec5e56d717a4f5258b89522ea912550af5962858b1f0c39aa3e30c586672b187355481bd32469932530c2ee1e2c2bb91cce0649498a4acb5e848e8a53e6b2526a51535afa6e4d6fb492aea2cf62f07)) (br 92 (br 152 (k 7 10 0x7ba8440dae40e0e2ac91a6437952d586863a36f2b50d53154211a9110e9ba854e31481b5d0d5ad7479895de469a1c65d8e1e2ee0e1aa4cc34bd85d3c9597a818d52065edd491d160e43d1b77ccc284ba9a93235c5aa648d8198e2857b25) (br 80 (k 6 9 0x10b21a7b0cb4fe3e21dde29f0b86a5c92865c5e3e45c92c2c17b25a8cde1aeb1de192bb17aa786c8c99a2e17aab5396342c92a6ac95d886a658b07) (br 72 (k 7 12 0x33e92ef0cf2ee923249cad6db070d72562e35e065ec94539a67bc3447d17a49033bc41e8b17b6a4a2d61a45cce32636435ef81062c5e3e40e0e0c58bc7c81c1eda3249540cbd92840ad61b510bd8f9032f60e29ddf61) (k 7 13 0x10723e83d2464c94254512fab54c97b0d0c50cf3162f3d5260e45dde0799ac5c2575d1a7390b72a52539be94f9aad61a29e9b4ac9fb5ccb1766798b079288bc7c8bc1c45e3e18b1783db46b99645c62c0e0f2509f8a328c9517b49173c81658b7d127355ac36a220f330a983ad46b8bd83c96c281)))) (k 7 9 0x48d3f11291a7e910a09962aa10a95084db3d512855b0724a22e81568b549456dc444a444b840ab440a262b418688ad253d49542d715ab09232245697681a0840d4f0d4885fa4c61a9c25f2583aed42ef)))) (br 152 (br 92 (br 142 (k 6 10 0x10b2ecbd24a5aa645e8d54c92b2f4255425aa64c3790c77d9ae31d3f1f72b858fb8190383d443bcca5a8a216a51468fb494b5408a75e828a54852d532891033be665a90331c69bbd32c5) (br 154 (k 7 11 0x14453a84289de225524fad404b512be83cf4895a8d71762d59f512264a19f51225f68114e6344a33c35e1e83c7d0b4488fa0eb529e7a8d044c2e4a53af417a4fc1cef5388697acb17a4fc1e4a42c56a56790c78fc6df6b1) (k 7 9 0x21ac52072510f2671baa8a72aab192841e4ab1b8af483a7a46d7a2470f2669ec6dde21693a46b5869232470d25e91c3c868b195c2efa21b0b1de27e77dae373b2361a74f86c8f1228f0d49c9dc6ee2d5))) (br 84 (k 6 10 0x13531415b1546e7e5048dc76562828ec5606fb11542daa207159b89ea1699a2ca332e36d71aa11a50c54c58e94f30e6b070f36a88dcec6a98b23ac91b06bccdf68da0679c5682ef) (k 7 10 0x2047b551aa652842f50fa09079aa3a1031d1033518a8ad06921f66bc0c58bbcbdac9e46ba0e959354760610258cd43291a50b55de085a2dae9f2848d9aaa75ea248e8d74f844b5d7a10b8db5c16e369bbee061154f637410fa50b55de99))) (br 156 (br 107 (k 6 8 0x45df679b3c3fd0d21a9329da71f0eb3ee6e7f8911f74186c542e66a2f6564dcd52e62e49c48b4e1b0b) (k 7 11 0x13d24ab109f5a89f2f50d9289f1a70d9a83fa6c9ba8c508d340c349f2a55b070a3569422862a504a15486393719e44c9502ad115408f726b15a48a29ab719ea845d99e147512c58eb98b8910e244ac4585024568222d62ad2e41b54a0a585abcbb44a7a0c72bee29acae2aa186bec8397645d9e45c5dc1e6616191b4c87cfe3e2048385cdc5598bac67aef)) (br 134 (k 7 11 0x8da473d0959159e9c457ac69da254e2173f28ab4c8c46dee85a7aa528a9dc55422953d27f0b26a052af918a592c555afb10b9192b3de7e26ead0fe898a8959ef3f48c48d524f913154893f2172324a496a71550afc14e49c952f1131b8a88dd6c92c5616d7) (k 6 10 0x10b0eb85a2b2508dc967aef02a4bd269274cccb154f54242d1d15240e8e26f179ec555a0894f62e2945097ec18daecb10c7a48ad45cc74097b1517a63c2e4afb))))))))
set_option maxHeartbeats 0 in
private theorem tree8 : ClosedState 218 (0x2000000000000000000000000080040000000000000000000000000,0x100417f100000000000000000000000000) :=
 (br 130 (br 127 (br 140 (br 84 (k 7 12 0x7d18a993ec69bb41f4ad2262a1a683588a176d6c2b652768b12cf153b465986c5ad8b13b68e4312b46d7e11e9922d96f71299584a586eb9f8cb1299595ac328e3645551818cb7ba9c509de22441bdc44ca47dc55963b572444a0bf421d069962846e527b9bc7bcd43ecde3ee6b1556a4c539f61f693107a3a8e364ac93c758646da71f) (br 92 (k 6 10 0x12740c3ddd6778a751cf7819dc12eb1206bba3a3e435ee1d72b1d73576a7c1471b8392ebd05f93e8319693758fb44d2ec7) (br 80 (k 7 12 0x1f7152567daec315d64a4f745c349485da2e2a2edae14e7762c0c4ee424ae4e27f2945606ef12e3ee7e2fcfb758bf3bccb53cc30bb9cbee2ac72b60a2496529d0fb41ac4ed3591b8f8cb7b8d720d4e2429930441b2c86a8d76bd176759ee2251535cef23e8ab2cc5a0903a7890aa2adb14f7928bb176cb3adda9f) (br 96 (k 6 10 0x454614da316ba3dd15162893166a19689316429f22a948f74a445c557e49436a9d8b0326a22ca34542fd1256aee8e1135d4d6528fbbc1c489658851e4710ee7da254ebd) (k 7 13 0x62b1c62c0c4a5d64fe070d17a40dde41ceb0c7ad9d63be2a83994778ea22b5520f4741a56711de1d62d20efd4fa25964ac4fc6c4fc548ac0dae11577d04638722c90336dc4819df4913e819df3527e9c8f7a2c355a485030eb25d06c719641c9755a7d8ab1))))) (br 136 (br 146 (k 6 10 0xeb3ba0641cb12753e63ae462ab6608fb75a0e3dcaecced23ad61575729910f1f733bbab63dd3375933838d741cfb9fd241af3f8198f29) (k 7 11 0x994a42072d40883de642949133ec90c1d52c50bb83907659036b88aaa5f61338ac7c4bc4c4ad52fb6288ac7c54c1d5b490699085692738d1cf79c8eb41e524ad0729c95b1495afc595452c91f3891fa4ab552295071d67da9cd720e3eafc3de8693ab42a32d5292e83b153214790d24939767bce49c8a5b0f0ea7ca5430d21a609d62570d18efb9f8eb1dca90eb99a7e0eb9)) (br 144 (br 92 (k 6 9 0x32d0721a434ef95a0ebb12e83ac44e61a83ca45d91b4e5257d84fc956d176509f74983cccb093334e9227d831f) (br 80 (k 7 13 0x1d6839452c822eab07bca6418a77a66aa1961ddbc673acd52cd2475a2a99ce44367e7592b4ce0f2923675a7e47c8dca47798b3383bc48fa2a41d129c9073be522aac4a652962827ea2aa9a54109fa88b247d33aaa653992b043ed1f13a53c1e9241e1aa9) (k 7 12 0x13a99076a657e539c441d7e65a24839ae1f73f41d4eb104f87dcced2bf28e76a3ecb44b0432d0320e65a7d1232c619968193e894a41ddde6393e99588fb13f791de41cd32accb4fa65296087da0f3720f2b21e5a52995db45fa568d9967ed2552c520e25307658b73bd4e2dccb0eb9fa658a2fc4e6528fa9c83b15530d))) (br 156 (k 6 9 0x44c4953f0710799bbc3bcadaa84eddf07929073ae1a1dea112b4ed3f77c95e23bc77d547598f252b69fa0e4add70d5cca47795a3bcad2e6aa1966bcd426aa165af489bbe4ac1) (br 148 (k 7 13 0x1753f483d5483907a4ab463b144fdde63c9432e1a4acc743420ec332e565dbbc77b5d4208945996ef20f0d568939dc368ef03196ef12e75b1c4ad32a962ac43bd7a5466a569032a58a27e99bbc3bd42bd92b04b49fa44c5d9a75b4b8ef2570d9f84fe4b0d759133bca9608eb14954c6e0eb9) (k 7 10 0x4941de40d064a4954140cef44de441c712b64a0874f9df2544da42569f31e4a1da592f65a20f1b2371f9a84f98f254d6d231cef5748fcd682b915b4b62641e3e46d3326b2b40c89b1c4ce0e9fbbe4b49)))))) (br 136 (br 84 (br 140 (br 86 (k 6 9 0x53c63cfc99ce44ae53592734929e32e4e53d27bf9034cd37b192753e7351129538754a59e18f334a51f4ed143ecd52e4eb6d10e3a8c51d69d4f89d13a696188fa52b923c75a752735) (k 7 11 0x18ec50fb7ba4e3ee061f7451458dcd48dc3462c0cea1dab92fcc548d1c538869d486a75720eacf21aa72757e4cd960a9cce822271b40e9375262a4df53562cac3b4ea4e8ed0fa752757e1433347d962e223f4923f4195dd449d63a8a637d13381a373562a7c98a8a508f73b49d5c84eccc47bdd9623649dda5266653d27a8df4939138ddd456d138dcd58b39)) (br 152 (br 134 (k 5 10 0x20696a4e49eb6cf0c58194f93d1c6583215a9ccbc56c5d2738856bed0e3ee6ef725661a9f29) (k 7 10 0x93a9699b4c4cd569a92795bcc9987ed2c526faa9ccc316b32795b2c18956986ca1eeb919ead3a8cb29c9c9e695a844b58e4adaa5956d9bab62a58bec4b946316662b5a64565a2973514b99cae1e22c3562a94a9cb175c1c2c4cf34a5b1627175856cd467b1f2b93894cac5c93362d1e0713)) (br 134 (br 163 (k 6 10 0xb153c3895a5f939525412074f62a645759644d7e8b17e5c93f41d8ab523646dd62e606a726a3de5e3de5a4b656fb) (k 7 10 0xfb2b31b3ac8197265869b14b94887db3c5266af747c81ca55b630a2b3e6e3dccf968b99084fd86a7c1d139484dcfd2127f1b8fbcc4e96216b1b49d8a15b8d8bac4e4ec5a8875c6d2f49dee57465a8453ae653390b905ad663693b16b6485039484feb32149e3f2b)) (br 164 (k 7 13 0x26d2b099c54aab992b9fd3c3ce66456575912fa7906243153152246de63ac90b3c1ab593ac6e909db1595a8456d2e4add63cca38ab99cad9eb915a4acac946ad8a94a3cc67cacb97d91522a552cabacfc454aa3ce7f4f27e4cd3fbaa4214bb6cae2b5962c7c51d5f15b5131caecad9e4aca58184ea84949da4ad3ab975c4c579963ad7e43c4ec85721354ec3c479428fc555b07) (k 6 9 0x12b12d95d64a99599bd3c51e6aa8a9e48490caeb31f039ca4ab2c890d64e30726a4a6061c65b13051d36cf3a9da6292b3047db3e3e48490d1462cd60eb9))))) (br 69 (br 76 (br 134 (k 6 9 0x20ecb1279f8b193aad2868ebb1279fa0e2949741e8e1231badb1440e8e3ee7279bdc5f94240d5a40d8b29) (k 7 11 0xd70d7a4c6440c93c852992a321347ecc5199c88d17e9b3f47ea7260cc458977191f7252ca8455939465136382fdf689b1c8ac5c8a94b03a49071f689b1c4c6b29c913cc89ba4c5c929f689c0d0214a495828abec5b6670790b1440d563dd1e44d8e49463a4b99368c5226c7227030f798a4a5458d31c7ba6f0b1740889b1c41e667ba2b1708f6bc0e92ad)) (br 96 (k 6 9 0x129252a108d1e52950c94494b24aca7c8489c5c44e5644e2e694c67294b145454245c50e14da32c274b2a1ae862c6c62c0e6b19) (br 80 (br 140 (k 7 12 0x31c7b8f78198e452073528a5d9230d0c736a1a10643584c74d44d53e86e34c21b50d488d709f58976cb0da9aa1ac59c9a44fd5a4f9764dd6335e2e294eb33e064de1a207255f44694b5d08327e8e5dd1427d0efd3087bc5c679d7034355d177450ca47bf522177511876595d7dac483a7433efa9ab1672590c72bcbb7d9ae23c3ad625da7d9679) (br 60 (k 5 8 0x489e65dab231d3143672fb206d726223e2e23d2f86843672b12ed3ecb) (br 52 (k 6 10 0x13525e468ed257157e8a7c566afb1d71311a9ac1c81963257594e5f689a0ec50c5a7a2640c5fa0e46a4f21aca53252524a66a93852d252919e83ce58b0d) (k 7 13 0x575256bc0d2112256c341af179aa66978eb92843ac4a518a32a34c2495134349ac1de21775111a9d0bb7d9af153152241c79bec5db5e4248440ea290c36523ed131173ae0e53d457d8c589d247ecc457d2f6597d2a38562c367259)))) (k 7 10 0x314ad21a274a5629a420ec54e85dc1d5a5918a314d220ead3147bc34b2910bb569e498a8e9593911f191159c929868ab4fc1d5a092a7cf2ad121a38f79ca530d13e2669f568e3196596344c89a921fc455261b391159590752447c36726922634ca49a8fd24f699593543672b1c658ab1)))) (br 79 (br 140 (k 7 12 0x2068db5c266eb32b2c348b2c503a8591e51e4ecd55a4d58ac10751d69d14e2e0eb3c922b131426b3375a74fa1e4912754e4e55d13375d25dab907d29ef23f42b4d22cd4453e34c2272b935c29cf2cb58917494a7628eb0eb7ea372b76a844e6fa928da2844e93918ae6ba1ec970cb99bad07a491b3ac98c0e1a99) (br 134 (k 7 11 0x13a2d58a6918a9115a79113928d78b947538cb314d22b4cb3c82c9ef171967d1313c8b2a79cac4628f20d2c5a488bb1672a10f714e2e51d1f122274ab2722e7f23eb73e88f9ee7511ec55a8eb44c4c68f0353ae418d6e3ad3649d515d8bf7b9078f89f9ed0725d8a99) (br 92 (k 7 11 0x3ac7993524ac110f95cc5971f20640e6249cc556d471d6ed9591b8fb5c304a311a7911a62a5c304fe26aeb3c88d3152e2fbc898c9c98a92c531c679830316a53cd4b633e6e13592935a4bad3b130c5b8a92879474cdd68b9332670f3ae6a47c5b8cb62cce4307) (br 98 (k 7 12 0x262b122ea112e48879c7d13508a7c7d135890744c89d26725920e92907143139c8a52448fa26a114f8fa26b1a49a49c84c68292cad030819032ed655717262262a0cad03bceb4227314b539958d344e2f854087b153958bf1522697a48456b31f41e4299) (k 7 11 0x559e562cb0f2588b12fc90b2d332504dac4af207251d681cc5ae0f34ce2b1f44c9ac1c2acc73ccc4546920f38d4cc9596a10929fcd741d6250841d6250d26720839ae7fa4ac430ab29ca84d20fab129c8b88aac4fa53b2c304a19ac1cf229247e568bb2cd741d32ad))))) (br 99 (br 92 (k 6 9 0x4351302914d0644d36fb094cae1a2fe3210d4cca4465264db3e264ad472bf337dbac3ae1a236972667b7dcfc8b91976844d36cf12eb17d96a272fb44c315229ca0448a73492527bc353331) (br 80 (k 7 10 0x4651f44c9fa628a91375afc43919495d62726713330a72f7176589e6628ab2ca892bb888d31522236f31fb2b2c9353f4f218a690cf2ed3679ac8a7a5749435319c84862a7f1fab111a1fd36bb31532106a4a4b3f1633133e32fb) (k 6 11 0x11931475a628ab2c44cb12458af110647d193888c9c57e4351f1fa8cafc4e86d1fa81436de274a2fb5691321a8c9f689aeea51e61edf73f22644e9286cc44ce9e485498fc558a99))) (br 134 (br 64 (br 76 (k 6 11 0x1033ac56a751f25220ea123eada88872bc75afc21d7e5517e659fe4e12641ab56e23e870f27f2bd36bb1721ed96106a53ad7ef720617f3f3d87f2443f954399d54a83890aad2ec5) (k 7 10 0x9d2b46598a316926916b391e41f65915a7952a620fb471f6ad11ecb16ac59c8b594ac46289d3c862bcc3caec4957da8ab6921eecb2ba4eaa2fb16ac59c856ad652a11ee122f70917b9162e56c9c8aeac4c548d1c48bddf6127290eac55a8b12533948458a44fab9)) (br 59 (br 80 (k 5 9 0x58a5c7f679195dbec4a5562c576b90e62452e40d9e1fd565db1446e6e43879cfd1b9093abf) (k 7 12 0x6915a791221f6f6a29074fe42294d228aad3c869b148da4f510fa53d1ca2bde725145b90a47a4481a8e324fc93cc50794ac40eb7b9162e1d4ab1295da8c9d2c4fa12329314755a91319f1b19f0319eeb53ae427eab4ba0e40c819d693206a71d69d9492746e3e11ecb1e6bf7b852bdc52c0c6589161a5d8a99)) (k 4 5 0x56a6433ea2a11295889fca532d71224a542c5))) (br 129 (br 59 (k 6 9 0x2fcfccf15a48a3c5d84e9833395afc6089329d9e29f2b5fc4c9f94a678aec658224479176590c5348f35929e51ce67bc65424ac9f96f474cbec316a2314bb33e8e2d652d7) (k 7 11 0x2b692b526494c945a93331049b3d720a5a4caca4a6347629af1303ca869213549e4d3f266768a2eb0cf3dd0699cc4c15c80ecacbf24a1fd8a9b0f74db32ad4cbec4ad5a15b29929299884cd1c4c8509cd4f298c88ca9c8cab41ae5da6c9bcae9231a61544b18ca85f624456ab2690c189ca450c658a6d)) (k 7 12 0x87976cb176fb16da89da24e2ad723e0f14d9224cb4e0e89ab4030a6d62792655a22a7922b3950cc4ac890a84f1a4887bb4f70f14daed332524a2c45699659a493744c89d25319c86bd45412566b9255dd6483a2698ce45292b4bd2532c5133679ee23f793a899db47be147ba6731588b6cc49cd25da11e305266712b559365d9fc9122683a5d8ab9))))))) (br 140 tree2 tree3))) (br 124 tree5 (br 118 (br 119 (br 148 (br 131 (k 6 8 0x29d31224c5186658bd1145ea7576a10af819864c4951fa87a36a15db244cd1543d1b50c642bca78199613b335d946b9) (k 7 10 0x21e95a1d3723230cbb50b2422b1961aa428ccb4498a26b2b1771746d0f50b046ba3a658c146d76b924e8d95230cbb649721771b45582ff18a19e91c9446d6f31648a74c443d3d4c54e891613b9125f853b0cbb95a844ad165db158218e53c6ca326c8daed7303)) (br 140 (br 131 (k 5 6 0x1332262866715139659395189dccd771b18646d770f) (br 133 (k 6 9 0x92a7492b1cacaaed50a74c95235543150a39ca4b0f15732cbba9a669188727ea9a65262a457a1c5895250af44c67a9fa65471b) (br 127 (k 6 9 0x13f1418a93d277414aaa42553548ae422a7122a169fa896594e4d572b109fc8d138a93b24b4922b414d64245525175b8d5541938afa774117a9dcd636a1) (k 7 11 0x2c4c32ec50972cb16231d865d93123d3769cac26d625d898a85973b16261863ac4b965c8c9ea461f4c91765790eaf97aa11aea9a08b132cbb9dc6cb182c5aa8b2be662e67e27499a3c4e682a913a6aa862a4fd6f24a9cb1e4215292a72c7043a8daab99393f27f2327a28e7f352e22ed7a454556c6aecc53fafd0636fb)))) (br 156 (k 6 9 0x1078dc742e63a21683a6c7fa1e2f636a792b24448228f27dc6d4e628a0a9c42d4f318ab049187fad6ca0fafb0fb0b98844da541324858ff53b064a42cc12a58b21) (br 152 (k 7 12 0x14b50c35ec295d663689085d8445ef33d4ae36991715654221640d0bb1a7c6aa6f47292accad1228e5dc9446eb24de93153c85f94e7d242c52366a91ea14cb0463a4e40e8a27e5a20f1b0b78dc0e3a0c75b89b8dc0c6aa370b90b2441c5dcbd3b48e3620f2d12db091b4cc0c3ca7e4fd3b8dbf63ab9) (br 144 (k 7 13 0x5e4c125a58a646192d4c8d360aa440dfa588ff6092f064995454551d6ac0c32d6b6aaae97bfc8a9157f88ac0daafd50d2442d0f5092d505595a5122845096489a4862cb4aca92a14c8284b34910ba394995a1e8911a50a6562149238e63fd1b44a9c69986274ff46d76a121f3f17653b3d93251121969ba368958826e368916e95648a52d48db14326366aa55533d) (k 5 6 0x27e46cfd9dc742254e2f54246d0f9f8872073b2f64725)))))) (br 101 (br 139 (k 7 11 0x2fc5da5485a7c7b925555fabd08f93a16838bb7b8912ec639569ba7dfa2ec18e9f98a2b0b0d39cbf642b10c79389bd45fa25dee49d1b41d0b23af79888dc1e52b91075d92d1731b8e88b27e2a3f44fc2e4223efd17b079484fa3f0b24a45bec8ac1e72c1052e932b4e63e12aa113952ac6322ec62a33397d88cce5ee1369f4560f11) (br 144 (k 7 13 0x2fcc10d550c8c247194fc6c8a915699474c63660c7c8ca462465f98648d2a48d7a46d3f1950827e32eb0c58cc8c30e33155882857a46d3f2560bfc496720c192a1cbd4484fc4c8d8b13065b1f18227d42306d23065b254c8a7cc52318e3144ca253eb12a69592b4a8d346d3ea18cc2c27b1d4a88b2364a8afaed1719508bb176c7089489195da2d6223a9ca2d82fb) (br 99 (k 7 13 0x23e47e1694ae425b3185bc4629235c9494c47ec8c42e6248d7295246c58f87dd252b92c4442d2a3fc50d3998a470b788893ad2310b4d8994fb144ca2227dfa952564ad49759494ae47252167dcd5722accc9b43acf25c8ff368fd42cff2cdc48aaf4aa94a1566d62d7427dfa858eb48dff2b1153ac93c8dfe2edf7491fe7d89f85cd56319) (br 149 (br 79 (k 6 10 0x9cd7c9caae3f11058d05478d9478f85caee471911b7891b10e4cbae32ff22a23ab99892322691cb491a6b25789330c641bae230704569e979991127331939591e33913178c65a70b) (k 7 10 0x23efd24eff42c46e3e83a164cc445f89923249a744ca857641d562656af111f23f1946dfa7f88fcc61625aeb4cd1b83ae49891f1075ccb5e244c3fd073f542c120eb9948245431506750d1e5f9234a63efd23f0b14a91bfe32bd)) (br 154 (k 6 9 0x1733114241d732911b4b450ca60ef1089589155089cc6d73190c5839071277eae6623fc9cc2c8d9239684157e4b07788eb4549689bc8d318da2b0b11328e3699c1e329f) (k 7 12 0x217252167e885a37255ccc447e6244e5af108dae60f290fd25a48ca3abb317ea570a10751907bdc6c97c9c85cccacbf6aa20e7eac47ea864a2ec9b9615652f98a8385161a3c947ea1755079418e244ac62b19139495fa4a62610798b062a0ff938aac95fa266832ec9f8aa847eaaaf124a284898aac63349)))))) (br 125 (br 144 (br 83 (k 6 9 0x12f1933726e46c9d979dc58992bd2723486544889465424ad621fa7b2dc44942a364a2c177195088da8c9964a5462a3246c8d925fe1ecff514474d73267a8cc6ce64653aa9) (br 80 (k 7 11 0x324ce3da2caf28a6195e5d9aea31194e9fe204ff4ccbc57a6e117398bb1927e2eaa556fd1528c91942892b24a926a92c65462ecc924b194cc6c166921765f8bf4587f26d5e8110257916ab27b1b4c8959eca354c443b81ce4ac91fe558e69922516455255e952c1) (k 7 11 0x2556e57b24b12224451b2267a8caa435e4a12b2f07fa8d2a13aa32bd13256488ec447f9133d465522572560afc2889faae5a46849b3c3ba5d235a89dadc63a656225acf2ac46cf633c9ecfccefd045ad52d88a5e2ac934fd234b5198da655240c235328b28296aa582c5))) (br 152 (br 92 (k 7 11 0x26cab136bb28c4da87114747ba4e26e364443dd56fd95a5441cfe5d883a56ab6791d5f91126afd23a26d77253688ec95113f52b030bb20d321457b89596c4481c9457d1e8fc6c236c233c99a3bf5361fb5119d3f4b49fa3f1b51b1c515357e9472a2c935e4abd) (k 7 11 0x1172c45eb243e85d8eac74a8494e24a912a3648ab45d82bf0c111b64a562e3248ab057a12a7ea643f512c11258db2606a71321aabf8c99224a42e2ac111b8aa6b195e85163693c9492c5449e4a8a97ac12871124f198b87e9e47ea648ab044dd1b92b2606a1)) (br 140 (br 99 (k 5 8 0x3f4e2a32a51108358b147e84b70b114a8b762848d471b9a8a3a0c75a469b1279fa8e4ab9) (k 7 11 0xc9075a6e2248ae44892546e665448fd25d647c857ea847b93a6a9562e45cbdc759ef3f4b5274ac5c519aa09155a3cd5156a38d8489fb1b49c5fa2a67ccc6797e6196eeb9583dc1cd517e990d72b2a78d9721c57747cb155bf458956236a76197ea39f82ae729fbacf7127278baa411b8aa6aa926ab93884aae52246c8aa36a72e56224b1549c48a664d5471b1418a92792bf542bd)) (br 136 (br 99 (k 6 10 0x2652505aa049511b494c8951323da6c8354b1423496a72992ec47a0ca391a7e5842d65749495d6b9) (br 139 (k 5 9 0x3142c58d979ae31672172eb95d2446dae2a6723ae573d05c954a29ac2e68a815da5725) (br 129 (k 7 11 0x1322869953c944bd7619e4ccbe3a13a5ad84d54de5617e9196b2b0a958e8a48ea31d9e95f50d2b13abb92a8428469a48679cc5f99e8107f95aad520e29baad1b1565d97e814cb144752ba492b928489413334528d856d0f236983492568ec950247496cad6d25749548c5164499474b1d691a6d2ab9) (k 6 10 0x12d2e4a3a73491ae3d8d546d4f3d075a6715a48eb1d4b55c93f0b54b59f1b628165fb49046dd7599e8eba4aa49ba3699149495d68dae52b2b)))) (k 6 9 0x1d6173039dc751509fd7c874ee066390b46c2853644c557b25155474b8c9445e4a8eb1d7217262c5d8339))))) (br 95 (br 131 (br 129 (k 7 10 0x14597a6a3267725113959765cc369ac816085ddcc815c83ec94b910217b2535986a164ca48b8bb1424ca2c811129f6092b24692aec5d9371d5c85092b5150c4fd473564cc4539379989b315435d8b6cf5492a2a5c4c3f8c399d6531958b95e43c9722053214f3d14349549c492a763b11) (k 7 10 0x8594989af4a5a6a28e2685c5c1868b998444e641a549f5dcac2a5862671712a4fcad76fd142608c19885dcae22186a98cc544762223f47948c146492a322e6629f9a849573310d75c93554d3f64ca57a4945c8f15e8c154ca45c8b95e93f311325c93e0a18ad253d54c4656eb)) (br 137 (br 129 (k 7 12 0xc14c49789d9288994bc445e4a2a6424d49aae66222c49d56cf29450bac5ccc622aaa7c3aca1cc5e25c838a42ab3ac4be628b6084da943155645b0450bac5ccc6231d0eb0c1aa9f54392875a04c3508a8a2e93c9460cbe62c91214a5aa1d6f12af299294f304a53ad31888eb0a188d754555e5f2b) (k 6 9 0x1833508f9293e4dc5c464f192cac305561aa92c8546ff03acee4fc8517a188bcc519098a8ceb64c864a2f2994ae230b)) (k 7 13 0x4450b04fe231f759fe4c52144616d7095a2c4493f3f12b3ca7f1f7582ba3ec74852b30c508955caee461235052995bacc30b995aec48e5692c542ee47117b861c8c50d329a8a1c9d2d959412a7254be42eb7f8eb3dc28caf909214598ed52425c91548543250aea629963c461719))) (br 92 (br 137 (br 129 (k 7 10 0x27d82759073065a8ebc42456e2acaf6084dabc524ba5aaae0e0910bef22daac9e96795a4d9f2903f9c5375584faddd64958208f2d8e2ab23a5254b95a4d9f11083c757f4797f12788e3d3e27d2f5b84948a2d89a9dce2ab0e293a4d9f31) (k 7 10 0x4a483c944b60e3de4b4909f26ca38d84faadd67fa1735094ade0e4192612eb74d92549c60c3c495ee87d2c41d2e27cfe495ef3326233d0f2d9073384ade4714bc6d572b093cc5198584963a95aadef17)) (br 131 (br 129 (k 7 11 0x4f549029b984dd3d3b2aa37250aaa3a372d11e3d94623a959c48725737558468e3433157608fcf95497a5696d1c5da053711171142a1d242ca5423543355d88f0b5479221028f2448b794dc87a56875587f2dc53abc21d32bb4dca451d2b08338c755663c929c56e21c6490e5719e26d3f8f10e3f90253cb53b9c57731) (br 94 (k 5 6 0x2168d95ea312598937949314661650c4bccc22a8e36ab) (k 7 12 0x274f66a932bb11f39aac1d7254767242d338c91948d0b118f11d719ad84c636ab16eeb111a1877222539986a8ce9b21ea791aee569f08da8699aac99a46bb24aa31e91bad9290a394c6c5184fccca35d89cccc47a8d56eb408bb0bb2bd329b0e6ab28d2b1705853d5e487948914fe331b55823d794dd572926b1916aa2c45d6a9))) (k 6 15 0x9f2a454bac4caed0b0fd63a16047a56571b42d571f1111564989fc9547172ec4f94e3d81c4e75311f3188ecfceb4c4e74322e9aa57335597645d471b7e8bb7f92b45e16d7))) (br 107 (br 133 (k 6 8 0x5e8e3255048b97b3111592a6216e9f58889cf553210a15e9072dc994f88aadc44942d554c6443d524f93d4964311) (br 127 (k 6 7 0x8ac845ea5c3d9198da7c9a92524b1324b1b90a8c929078989fc6454a7f218daac2932b4a850c657abb) (br 131 (k 7 11 0x1292531b044d5651c6ceb8c875c64f14fcd426e52226ab8caf413e95284a9ac51312558c6d464cc245e31b44d5624a458914abc42566691c4577170e64456e28e51cc7530ff434d81cd2af14457612a5da26f1445572b) (k 7 11 0x4ac89a4a8b8ab2ee56952322f64fa57634fe3e14295ad4c52f62e27cbd43c1f992256a1888af78c5da6233175d844a569545c9f13149642958c52629588a6427b214ca524c490ca6222bc9f24a8aaf632a116e24abd14e9f69946c9242314ab9589baaca38caa636fd)))) (br 140 (k 7 10 0x3f6569514e25b215ba4427d5e2e3215ba2463b0aa48c74aa6495a162462e106eb2ad8e132d3107429074caad3eb11fa9087bc6d1123efd11f171fb214a84adfa8db4c4caec9899e43d1783aad3ea10c32ac85c45073d8ff3f50747885b1c7fb4c58820e7e95c2e2290aad32a9) (k 7 10 0x222f7054ca63611b54aae2224cd32ae2efd2528ebfc54895c84255214cc46b21569f31c60aa6730b095d244ae932d7882bd13030c181bc65240d431124cc9427e067fc6e4213da38a98e9372a478d252995c0d0b88c4c8193244a722244fce5e210eab08a9bc0d17206142ab54b065245d0f0a19484ad57371c53226cab54c0e2307)))))))) (br 120 tree6 (br 126 tree7 (br 136 (br 125 (br 139 (k 6 9 0xfe67d4458e8b1f246274c951cf452451692cfa88a95267b1b0ad2e57607f26d62d72ee7b03033d36b95d8a9568bb6493128689c353d9cbdc324a9569490af965369aa2c9ca041fca7a4aa54315) (br 129 (k 6 12 0x17e9d172bb09d999ee24aad8a8ad2e5764fc5f8fe49c54f72eee26328a2a67a8a8ad2e6e22b4d72ff067517e2e576871073dc54c54b1508b15caac2e45c9fe862e66a2c445a86320875ca4d52cf) (k 7 11 0x4fc5ed26238ab39c6c33e7e4fc9694f33e731315667cdcaf99f2f7b95f2fc5dcfc58942cf8dc344b467cbdee8d85cb3c5caae6a19eeb0a229d731b959151361733349b3c50972ab9faa413a8721a75569190874653a434ea24689a6d9ead549190f24c67221d928cab56248ca533c4e962eb16267c6c324a998a4a2accfa4c5542c7))) (br 131 (k 7 9 0x9d2d454890aad3f330cb5893a13f335dc5c588a95689f5ca9c57cc6484ea4cccb34ceb43bfc1258ba6d625d8ab2c42549f3eaed7233c9d0b55caed7e284a933c45a749492a4daec455453e8794652945ac55b03) (br 127 (k 7 11 0xcb1ae5ca34548b95b8a92e502331522a4b9408d72e51a2a45497281198d72e56f531966b9ec5f9ae658bf32cd7b898c89a323ae1a44d19437064650db89d423247d3d50bad156584aaec2ee7e8ac0dae87) (br 129 (k 7 13 0x8f1d69b1374191e7d03ad1eb5135bc8e27d67c4c678f7294cf898b908b67a844a9339ab0632bf0cf1d7294997644d194f44796e8594675977259989b232bb1862e28c495629b2ed6a42c9fca458c342c5829f91967cd4678cf588cf508a128d833d0c192c54fa454c119ea91254659e49a8516d7) (k 6 9 0x9ca6c1b6624b9136788f27d4347ca775c348b850c2e1abf022e631312950c958e273134962e23c43c7c9c939508b55c91754cc49c96254a9450a5e1acb))))) (br 140 (br 80 (k 6 8 0x19691a3648616ef0eba0bfc2168a9f48ba79152c6830311546d6267856d453d0cb56c55d61931542d46fb) (br 88 (k 7 8 0x2f2a725b1729e5384ee2acba0bfca09414c95a5cc0c81a4e87885d3c35e37418a8a0c6d0b9c88590bbca9c2be174f20691d0642ef24e33e3619656a2dd632d8e40ceb1d63ac3f2d22a979279ca2c9f94797c6d46fb) (k 7 10 0x29d4f45cfb0da7125240ea29cd0442dde7dcc453a9ea0c8440c7dc5471a0851bee6225481a6642c91d62647dd651d1f661a89150fb8a865c54c29308dc55f6a7a08a719e4d5418abec8aa16ef988aca9c53d0642a9))) (br 144 (br 92 (k 6 9 0x10bb58bba096520eb1283519290b27ca95abcc5d9d629ebb2c646264b567c0c0eab553e165899e23691a8c9eb4d4eef23e29d25858955452734d76ff) (k 7 11 0x1641dd32712367d0d34b48b79885a65fecb08b6588da8c9ca52d35388fad42d4b3394a457a65362bc06e4ca393228e929ca535f50bbc14f4dc2e067987516e9308b5083ecf536b11134d89547d2969a9dde13f49c2cff22b032824564af35fb241065916a714d92a5381c532458b124d6a9b284951134d91b518751947123eb52bda6a777845ac42d5e69308b7fa9d96a9)) (br 100 (k 7 11 0xbb0fbaea1e96cf43ce363ce5b1f0d34ba7e7d97ef71e6226064d57e2dc8dcd5f71520e8a8efb0881d7517c08a93bc2fe0677a46822e487a4eef588f711592915a0c0d432927e2edfe1dde63cdae2163ccd344d6c79a173f7791b2945da367bcfc53844ac54156943157dce42c52969a1646c5fc55e618e8b18f3f0bb45c9c9f97e9ec6df629c3eca75dae40fea1b487f48afdef31) (br 148 (k 7 12 0xf740c9692db68794b66a34a8b9e52d2d7021d645e7ef740ea29116e919033dd223ac75d1d2330d04938512d5417bcc41529341dd619e93818489524aa4d477ba844949297454d1c8a9ae5ca4c54c8de65044dbac50cc4b97b82864ab91135a8b5928a9a0b5e062c2c89e479a8489d0465c3c8aaba4fe83030a145a9e8bc9ddeb1) (k 7 13 0xa1aed0b0cf9f895aee4e8dbec9fa1e8dbcc67a16ef11d4bcb751c97a3a4bd2622e81be9654f6b2a38f6d21f73b45e5a4ad2746c3f9235121eb122f3d509434ac50e2695a5f4b2cb3f21ec7afa5be04548a24f5435d23621e872da086f17669a044b8de4d9524f88540a4d6af7)))))))))))
set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000000000080040000000000000000000000000, 0x417f100000000000000000000000000) :=
 (br 132 tree1 tree8)
set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000000000080040000000000000000000000000 x.val → x.val = 115 ∨ x.val = 102 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x417f100000000000000000000000000 x.val → x.val = 104 ∨ x.val = 116 ∨ x.val = 122 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true → (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) → r (Fin.ofNat 217 102) = true → r (Fin.ofNat 217 104) = false → r (Fin.ofNat 217 116) = false → r (Fin.ofNat 217 122) = false → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h115 hmid h102 h104 h116 h122 h3 h15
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
    · change x = 102 at h
      subst x
      exact h102
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h
    · change x = 104 at h
      subst x
      exact h104
    · change x = 116 at h
      subst x
      exact h116
    · change x = 122 at h
      subst x
      exact h122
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

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := OMA.GreenFiniteCertificate.solved
