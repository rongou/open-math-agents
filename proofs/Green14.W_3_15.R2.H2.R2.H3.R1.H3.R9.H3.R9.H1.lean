import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWavecc69d6e5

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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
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
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g r0 r1 r2 r3 h c s = true) : ClosedState 216 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 216 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 216 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 216 s :=
  branch p h1 h2

lemma k (g r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g 3 2 2 r3 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 216 s :=
  reject3_sound (by decide) hk



def rootR0 : Nat := 0x2001800000004000000000000000000
def rootB0 : Nat := 0x1028148401000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 121 ∨ x.val = 74 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 ∨ x.val = 94 ∨ x.val = 99 ∨ x.val = 84 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 85
(br 138
(br 87
(br 98
(br 149
(k 7 5 12 0x10908d2536fb6869ac92d23613051057e84fce745db51af90dd4d4a545cc4216777d89ed86127c8b90717cc251a1e49186119eaa771bd4aa12c23f64a1dc6f508fd23c1862e20a6f7ed85f28127a92846a4b099188b05d99a4f0b73b8417482a620d5316e9845cad4b63ee9a07b55084cf4c28d7c836ad53d14b2d92847b9c3b94620a7738a341c60a28c6ea0a7146e14478dd234e22ead51711)
(k 8 5 12 0x1bc13488a34c2a30613b9092d423f053b89a61a19744b4c21b5319484539d127102f9851a384cb3c8b5409110e6fb10624df767081a0a221c51184834c44409c56a5f0d250ce1388dd2ea2d1242c1751b090d23894217485a964a610dd0bb418f871294478bb5985a2ceeef14a29447ad4fd40879129849c42ea2c4688d388552e9d681246a50716e92d3f434b76821c51b113b873cc54129438a04468e7287410c28d2e877518e709fa1a636738c4513172227088b116e144488a2e4589b7ddb445871515f74d4687113689a3e6f20a1c5128b7e84cd2314b1f46c448494a14b1f17a84918678f92336b84708c21bdfa47a067af9))
(k 8 5 14 0x811027319c958811ea225028d80d9c175de9f9234bd3f21858c5c11335469c301998e12349fc163e5f2161b4f290963250e623c829cc7e8e19e9be560ed3aa3c6d3289699c770f22390b3b82391733a0c7722bec4c62e1dc50c5d1aed0959d4ce47892c2c768ba333b9844165e27ad320afd7c87dc5c4152d9592d2862e5d859bd4a2246110538941416421e448666939a6236706d34c956a4ac4b506216835a9746991af9212212835a9b45a841ad493bee4249c3aa7e4ae4f118bb747a890d9d253288d398d345d2526236df4eeed58b2c10647b84da4447085f88cacb3a251a05aa3c749117d9115a99e568d828e11dc70a8c7da9623e1648c33bed1b1703aa24e63b877032c46b24e48149d054647bbdda28ccb08d888889a546890a6ca511b3cac24ccb37b4c7d84467efb95c15fab9))
(br 69
(br 98
(br 149
(k 8 5 11 0x37b7449a3e39e7e1bd125d1057ebe412d4e25ef904ba79f2691f251e0b093ba34b78de12c6f849f23e4730ceb9468949bc0e73d2ec25921dc6f0de5d05d9fa3c3d873a165d478de6752a843d873133859c65225211a6769c2d4a2525d1bb0b64cc44d67a42c4287710d1e6d64849cfd0b73b848f834986dd4b4529f35f1ce96a3c6e9cf1f999590ae7399c8f2aeef8d91f20a6eca45c8e28d0e22b8570e2e78f99c4b6de94a3e7f11)
(k 8 5 12 0xfd23e8d88d1616ed0e7f1114a07b34c6d438887b70bbc4bca0c7c70c4d1af90d242ceb15c85a526d0e242b759252901080a4e733f1724bc9fd1e023893c4fe231f469172669ed3c326863f49f2f14fa1cfc416c20ce27cbd1b01085a78a7cce7efb0c24688d808fd234e22341a5fa4451b55b0c7df207147da652d4f8d93c8fa375727aa19598d91125b438fcfdde7714a1ce8d93c325432791f2b2fb50cbf3f8888dcfc5ad34165436e9742ea22a5282e1778c91c482a8288bf5f289))
(br 100
(k 8 5 12 0x88ab42231f9f8d297cac4fe5f172027a95af92662932b11fa4bb4f62b5f24c4ad97cd490a564852b4ba2e22321122711f613ce317478278499b4ce77978854448f1119491edd0e2ada7c2c27f018b8ad202f91018b890a963f8b1d833c5c3e480bfe2e203218f9dc529019f9017c91f90cf68642c85ca485a7b2127e3e54ea195b4c90a562be69cac1656b219e87ac047a93195d749f844dbc7b0a1b7a3e561fe33cce433d3687fa4b2113f51caddae1)
(br 92
(k 8 5 11 0xdaef216fd1fb0514134d0b0aea087985c455a750da1edfa23e1612b94a22fd8283cd0c4a656fd15b0b11f7f90b1b4f282c841ecda0ce95ca5faa169a944491f0ae5263f2b82895c7d8645c8ba3e161421ed0b889390f63ca2662fb14247ebe47caf4177bb41a6724acda4adda1b447c6d7ecada6030ce5deeda0b84809f6a0897b847dc465615c7da824fd418094188c5ca6857949c20af3f88cacf627b173ed5a8d)
(k 8 5 11 0x3b5052249ec843d51b0127a1b656e11227f8857091a3b48d256e18d8f51dad312b76b843d48fcacbe8db792b484415fa3e5c31f3fc9a8e1958fd3847e9f270a16666fab84894376974959f2d310e47d6f2f2a6cacbe8d129a192b76b867e0d22574f85c4446c049093347e564448d1467a85f28d3f9e8ec2f8f64fc852bd0cd2e15a94f2232d1423083b93caa8f101c489fa871f82bf45085f3087b4462e8d2168b851bb44ae3f059087b0bb3f0f68f50b4d4ac3))))
(br 105
(br 149
(br 90
(k 6 5 9 0x4a6128d1a44688982873a4a0449d3e5248d36ac44485b0ba71b08693686f0da7311e53642b985d9c709622e42e6b2589b6172508d769024f527709295882051f3f13fa49b60a5f)
(k 8 5 12 0x4bca4c27724285875389bc7cac44091f378f2484815193f02e97d46775090b216771428558b0c8f9212944b5866947856a3e4f24a7ca14afa3e9737b240c2ad8589ad7c9ac7dfab908d1d4e2909455886f24240a8c0ea613b8e6a12c5863f50907556962610974688d205fac30797e8ad859bd7210ab10973b8a517d2193c2c508b196be593490f2588398ceb1b78a124242d625d10b58a15862c425d0a28434b851ec31121a4f2a705f709bd920de3869afd08f4d47225d4a11ea529ae137c2d726d08d5194f1f27e99cb3a150214a8f1462125d618c2770817c92f2594a671862e88d5c88d849cd422172909499e16a51295092985b2662c5))
(br 159
(k 7 5 12 0x7eae41f27738b146ea14649f24f9e45062e7f9623e44c469448f93ba8c32c817e91a79628ad4941e47551842a04b13b8b143c5d72611331e43bb262e9082964b177e8174db21828a57cb0c36941262717e9170f6a3415921fe50d132161bb436890c7e0a37493a7a46d1426b3d46ae436b8602b5)
(br 139
(k 8 5 13 0xc92c452d272f8552e4a197cce324b537d7c5a8ff989438fccc9786f10e4c50a4fa391f162dd08d9ac043fd0b311862c56b61a18b93bc4686592d0b4393c809be9e6d1924ce3e102ed29280a342346f8f8a0a3662c50817e88146ae4808ed51b249e2e449b142358a234ed36a13310be6ec064e891fa24afd7c9da588ff1024d6488fae4c50d21a58676b25461bc5c9868d069628ef5cbf498bb4f277047e66ff3c8a5214a08791bd4ab923e85ad4c24cd314a476ad476b24e239d62ad212285726296a31484ad45a9fa4253147c568813d93cf3414684694221502c57c9333e45ab9d623e44d202409e5922b48111a7e9217c99c19cf240a8d4b3d)
(k 8 5 13 0x3bb0c0ee6951b143863e26e02b50399b54e1ceb5324649da49d861db611625aab64b0baf856c95059785a93d80c8c504a09ac35d7cee27ac915ab93c864c056a2d464c0717337f9055654117343172416866d282a1ccc82879508ad5c880b0c9715b55186929e59277079658791b4a6c9d255aa7e3f2101c24f9ec8e9e32450936c5978284dac5938810daa130dea3140def54b59262c9e02f923e589095c858ae6be142b12e4485da42562b5368a5246f90f9938f930824e4ef9379dc7ca12504815aa258aef))))
(br 75
(br 159
(k 7 5 12 0x12223e246c341ac8437d84fc44a0a13491119689b90cccc2ad2124690923e69125224d246cce22b51f61e55f768b147cda2024acf64fbedfa3f4b511f2f88192bb5c22c43386d19c7b1ad6a1adf7670ce228675a97d1ab9092ac56a444279ed4a2e4888eb2b4684325682ae5fa2c48986d92ad5c2c30ad0d32b5a848c9dda20a16e5a1a5bac30e280857e227f9a67aa4ad536040cce7ab53b436acdc2c9)
(k 8 5 15 0x528de5049625f0b52c4bd4a768ed2964a3ac9eb2111399844ae3ea7a1895a93270f99786d77d0e121c444656779848f8ef88c94488918f8efa5be65aad0f596a12b511f659251f24be563e44cd1a97cae86b1848891124fcd499cac444ee47c88dbe56a51f223499c7e56b196b0c1fa6559a5648488cac7d8e14c5da3ecdaef3c8ad08f24a3436bbc95c9612b912f4d8ee2230b1369eb84768ad262ed4d892bb5c2773c81372d92acf2f1272669b96c7c4b61613620333389be5e1e444cb63e777c913086384852b4f21c65b2727a1ea5faf909484db2f2223b5121f3494d8b51c26d15a3e5374993c7d6611f99a6c768de7109b4886d3893d05d389b687091f227a16e4e8f589334252788cb656c9))
(br 81
(br 98
(k 8 5 11 0x399840d6614fbbc294c22270946be42e8c93e4e2708f90691e6023e5431761869414e13e42ea94c2770fd9f92d13d30bec50484c451ab5778b50a0bf48d359848f92d989c62e4450919242623173e4ee1f3050d28d1178fa62710ff45d1a3486908d989ad87113853e89109aa8f92e5427096722f2f3e4c23e48bcbc3e4c950c7d8611b2d0a53b8792232da68709a47964b0c1c4bab5478416369688d84a62713849f9054b69a2e4695a88920a551ccc3114f81791f509c24520a3765e7c8dd469847087b88ad4cf2b)
(k 8 5 11 0xfb52ab4a5845222a49ee5621245257054fbb45293f141309d47da955a48d1f23e48d1f4fd7ddaef0792723c9ed6a3bd2b76b8415e56534509de7b112224ae99a7df6fd12b7683f23d4a1742ea3d424444b4e6a116a508a5286bf171332f8a53d62e8f0f29f469170a124b173bc9c2352b2f92b4f9e44a5119587f90ca0ccc578bc6c8b882d2672415395c93145c469033950cfdfa27e95a84909ea4cc84c9656b570b0c4c55a6e88f2927b76850cb49099c425023b40f6f54895cce4f0ed9297c96a123e4ce05576d2439a3eb52f8dd3b42fad51e71938ed2244cd6b3d0794fe7a425da99cadc2c9))
(br 117
(k 6 5 11 0x6e93c2be7147bb422f1b938773748bcce166f1da23e6f7c84b496915f32708dd25314964f0b8ba4427b2f8090ba492729292c2e2eb520a416162231746ae49e881131425921434d7ca162ec5)
(br 141
(k 8 5 11 0x26c73c7c7d862a050b3d0e78fcb4228e1428fb1f69f5c91126a88a7d8a2132f648e72e44f65ec92229eb16b23242356231622b596cac10280c454e2af111c3131c2536232b28288a256a3ec62d045696b5905ac450b015cbbc7e84f8be8d5a8a1444b14285ad24889fa850ea589419988d2c692ad5c897c9c93c2d931716a3b4b5708a7137311c33d9a8f516a9ba485992f2a88f5254f270a4bd4215bb4f93c2e2e244a0c7c446568d246e109fcadf6fd5c82e96a6b1dc889c20968f5acad8a67)
(k 7 5 12 0x97a9c1c36195962c303395b173bec62b5173be12b909b3386d389251f6718b8888ba6f9590912585c5ddac91923255a286c31f6205731718a9f0509bd722258aefb18812868b8648ad7c84750cad17379de3153f6f84a143792b1bc9f1de37a242f8710be8d8b889315df633c85892b3bcb0c94d3591624ad92f59694f27c58a22b0cac88bbc4062e2e5de444c99597c588ba25b1177c9612b5))))))))
(br 126
(br 92
(br 139
(k 7 5 10 0x2269b2712752895c45131b2264455a21d133f2222052218711399112228924aa551888a255ee710a1cc88a14ce0a1234cea514a33c6c9c94a3493946cfd161171124a27b334d60288a9547370ee9f87b2866a4047722422e033f468a30ce45a854ad3)
(br 149
(k 8 5 12 0x49ce51b14234d09166578d328d86a14096707b45a851b3526e3ec3ecf63eede678d96f0a524a9369cbc929099bbde17290ce48839a2d422631b7dbb4295a64d525a4892b9ca492fa6bed3733a263dc61a4ad3052b4e728b12597abe16e1292216af15f298490b27ca3cfcaf9289cbec19d2e5797ee213f3b4be45885b8d0c2b88b599256999d2246d392733f27ea506742acd43051f614619d2eed09782b0cfbb387304933a5c499bc10e7e2733f5bd46c32f90b2160e66746cdc2beae272c315e8d9fc151711)
(k 7 5 10 0xe13d88f9dc8982a8c3b8fb2230544abc828fb123055790120b2584a5c1ac92d260a444ed0ca33c1419e0a857b840c243c8f78290944d2482a121748126a82cf64a2049f415db3f4b8610deed2369788f9ec88a967f0545acc89a220ba3c942810af4087b45a3612237010df6311b88ab414b31899358d81ccd71b88a25f62631326b1b12e25c4bc9e228dcdddaef)))
(br 98
(br 124
(k 8 5 12 0x1272b1273100de7349caceaa10d39590922e6e1419792f57a6c7ba832b92c2c2bd3fb7a171f02bed7539894ba089ea72a11873114b49d0656127090dea194b4986f308af40d0513130a3a59396e8792bd02030d2ec32506152cf42a8af52ce54224c448de6127257a0683170e25bc5b19d025350a07733a04449c430e9a85398186128905f389634fcef4ca4ca5518449c44f5414094d12b8bb74e26f57c9c29c95a2c84a8eaa2bc578f5ce4c54304ccfd86256611333799a8c38a2eaf26622499428a529a52c7c9eabf339ca2dba27f2b26e859ef272045153211673309d68311)
(br 149
(k 8 5 13 0xe6ff102450755193f45a245148b85b741cd4222c285fea33d88b2bc4bda70b11f3fca0dbccf1b6eca4204948a6a868250502dd0aba865222c890eea1a08894c9036d2a88b1ed391ba226728108b4487b22503413494125250889a0cfe130512d25b0b2049e15e81227398289893c20a8137abc50ce652a521227a19e9b1bb389f29b413ec0899ba6461399d54624e102733a9bd5e15e714242ea663bd3f42a4d1711)
(k 8 5 11 0xa515e45932294c311236811294c9021ec89b7444dba5d22681a08af0e63da8c1750a9ca2e224114a0519d64f298492d22c9695ba0a6435a963622c42c6c8495f27889dca684fd4645c4c3fe5b1ba08af12d24e9f23646e6f414c85066f1b7da8c215ce4e6828b88a24888a12124465a425433f3d82bc8b7dd244289f95f119ca5f1f6e8969ad4a1e465b7405da0a2dba9909fa2caf6e8af2154115e81a6c4457857ca54208b61ce622a59e80ef5b5193f45d043a93d4268225aa09bd5e1334fdba8545c451317)))
(br 97
(br 82
(k 7 5 11 0x4e67e37a2c4fe4e23e161ef272727bcfe2620b3d25a378f69722c4092d7b888b7672a38fbe43088f8df2d3c896c6c25d1e174df0b6993f1295367f391259fc9c7a92288dbca694d44e621333f536232d5189fc1442e732d0a3489d4968f288a5c6985d28f4b2173996985172b09e9952d3fc4e5028f0fb8897d462043ca9da717)
(br 80
(k 8 5 13 0x4045f3742d91f3dd16b326a52e5a46c46e3e0e24b30876cb4df574583ddbd4625a732365f0be3b92f85b75a60a0a374b96cc48da5add11ea393cac0774fc95137b83b96c859cc969028f07739a7e4e28c4b60af7143829057b947278fbe4488f94294605f7fb747ca8c1027fcf5ba7cb4ede26a9f93c5c1167b4785b047974f73d4382e9ec518bc22cf622d1e651172b2b88bb4c8d8ba3fcb620496b74aaa320a478991056e974c28b3b89c9849585d8bb4c89a2e414c244d179ca8cbf3f)
(k 8 5 12 0x384851ba812621471f6ebd41be4e4d89f4882db750222c174e217d02979facc0beed3c84593c3da0a1baa7a19cd2228621713968e44fe4a84c147da4a3fcd250c99a5ceb293885865279085cce52dd4096d24f0b44c519433997c1c6868b70cac27ce209f17cd3b09e4999417f89f9387b2532b69b750317089cd68244c89cc4f228d221cc9b11327e73c96c249d1398cd412f2724f2baf893c2e666f3888322ea322e899c502f9)))
(k 8 5 10 0x3bca987347e6a42e5224c5385b2972d37a45f2f704f8f737cae161bb290de9111b418bb4c245f2709251de4f9d64e4ac9a90e9f1f31f8594b47d3f27f2b8992714176cfc938fb9f9b49e93f27e75958a991fac9bdf33388a5c1f24526a889d61213ea0cfdda44cde2043be12414e8a0bb4505db0944425c969edda14af953c7deeb31c25050244885c9cef7d8773bdda1da893762e0e6ed22e14140be4dd958819c9bd4224410e2efb08d24e9cc2e2eed1121c250c9450c5e1647d331a645d13397c9bd4aaf))))
(br 130
(br 147
(br 149
(k 8 5 14 0x1bc5f1f20ded30ba73a791151cd38fb247685aa7a76bdcaa08fd04ba5ad35a6b90f9428c911ab93c8a11422fc7c8fa245be5a4b592f91922fb74e63ec76ae4768769e4e2c351846a24f72cc5a88625a4f0b58f9554639b27165727e53450c7c69a7d9652c5553e730b1928713cb4d863742f91c6e8e6551ba3987b4b9c429df23e4b19eb4d926d0e661873648670cf3f5a89f13f2fb25460c93bcfc9ebe458b75a69927e4961211aa3275f214e9d1124fc893e53b394086f11ea350816a9d40cfc24e9a8929a518f714e3799ca14ebe49c8a151b76820a592926a388b145048fcf51224ab5132a553439b759649492c2484be45a94a7ca046e94a13f257c84ebe612a108d1469d7c8339bdbb411ba374e2535271162884cf4175f650d6b4d03794d39975a60ce5f16a5b46a5d72af)
(br 124
(k 8 5 12 0x1c4a1038a5e3e4f88f27d433524225ca38f8519a73947a94388851cd060ec90a72a51a68f214da6f07107153c065a3ddba0553b92f4fd3725242dd162224f5b7cb47b8fb5187da9e7739e2cae284a30929551f4ec843dd1f1426f4e93f30dba85418f50defb27a25e3e47c9ea14de34d1ec329a4851e38a9cdac90e21dc1c5f6af6ea7a0717d8a0bed46dd2a9010b6404ce38abcda06b3d86f3b9a4a102abdc733794e33a041f7439c8d33b9c53ac5)
(br 144
(k 8 5 14 0x29c1c4d36eb0c30d3a25d7325e44b2c51b25bafb172097619928914e9b6e8af26c9f8d3649869d186dd80823d2615e49c8c479f6ddbeb2deb43192324f56e865c8c27586dd4f8dd2e46e8e2891ba9b9fcdca184bb0d3a30ced9f8215dac913e9f8ea58c51dcceec36e8619633bb7430d7361a6c7c32d3a23e2967ec31864b95eb91864b8cb57897a7e8fb0cda32d3b613b8649093d9662d4b12945a9bcda50d5312e528db638f8b54f826b2d5f4d3ac50d862bc30cda69193094ecfd3632deb25)
(k 7 5 11 0x1c58aa31258586eca63eaf196d31722758a2e41c53ac59f8f556646146c3146282814eb15ba3b26e5063e7acb446d72eb0da9fa4648d36274ac9b429cda0ee9d34b74acc8d8a11ed36188d2bd730108920d3e132429bcb9758a706f36a145387b4dad438b2c1367ab93385397c849bc37a7c3889f47c809bd8642438c7d926d4b875ad52f25c3297c5aae48891f4bb0e7eb3))))
(br 159
(k 8 5 13 0x1213dc9283bc94ba6d1ba28c8baea641ba4f45822ccadd40445a02f936b2452535257218f85f2935d25d21458851161b5f2eb0f94ae9284a5d934308fabc979a8a325d2b61a349c8f910a995b5d64b52e4e4494b69ccb42163e3dca1c7e929761a6c4c9720bf2b5a92b8d826cf6b516f968772e4c20a5a4b0d2e0c21c4c94bcb5172b8f8a3cb4566caa3a52ed0eedd2e51f40426d1fb182c52e5a9b6db2590b4c9196d7ba124049ec96962b32346e720d26d0892fa8c80ade4b63eaf309251171f22614699426474b0554c9f689ce5f228c6b0d62da3c155462d9dc5aabc46eb33914657c4492a3648e5a2472d0da51e475d848f74086b8893c3a8dd3b8f93750217452cb481444b61168f14a444ea67236116dda0db66e1048d374468db2d3898656c5)
(br 144
(k 8 5 13 0x23ef723eaf0977f8971bae7978f78fa36c316a10c5ad1c5ac7d5e1dd874311f6489592d92cbc9aa5a95c7cb192d9294507b4ba5f6380b0dee42427437a5cef2575891923b1d1c95bdc929f31f57a6c374779792b2572f1de4a494fb095c94daf957884852c9db0bae4b2f47cfb648a19dc47cef1b3dd8625caf23e5791f4b9dc24def2b5cc2c2b72f6182fc8d6a14a2a74725cbe862162d55f4729a2d646ff808b50eb3babc57c6ca38b975a960c32bebb53052d6cebae96d4bd85362944b16a717acbe4a3dc5a9412d4754968eaf16a9289194da9d74da126f54e94130dbb2f95861b743dce73b8992bc659da79149a6a2c3c949bb9854a06d619c5bb5d25a928acd4ca18f6a514b4929a29692809592c43da96866d618790ba6d0339b5174917ba985d3bc959230d2b5ca5e3ed3)
(br 149
(k 8 5 12 0x4fca4339114fb141168d5c85ca4e4609d38b15f2af2462748bb889d2be8612357ae51a494a11849e96191abd8b4b0974684b9b64a17c326526d0b54fbb646d323e648a127d8a1f2b10e6a1085a95425be22c55789bc4c2be47430af91a34898a1918a548d5ec5a58b794b470a5296b1a7c8c379ce5289739ca545c7da72d15e64a925c899132c96e8378b53393ed314b7f884a865ac5918991ba2e4ce8b1a61e4c9122d3a48a562cb63e2745cbb451e836d0d39e88121662a844eac6ba314a3a3e5b0992bdc2d4af34d720d645b742693a2bc57d5c53ec24a6924de22276836f6e9cc6e8af1432f52ce58a2b68f8b314a8db7cd48fb2417d6a64949a68c352b4c8883c9b54113e57c45122342da731152b165b1b)
(k 8 5 13 0x4dc9494d6995e2d52f1f4444b8af244a194c8c8892f22297928a11ea92ca647091238092324b0b5cbac8090192828b1f80a5d8611f404ea48e4a694258af718647d8a24ab975c6c7591b236c94d896cbc968ed5cbac92bdc929ba3dd865cc6e16252a0a5b0b13d42525978ed5cbac404cb9292f4f89b09b4bcb63ef728208989cbe721bc9f16a4265e5c99d0b1b9aacc11aaf30dea7d82c4da23d9213aa162cbc8484dcf3094e53a12e525932f1d63dd373796c2e4a27ac526e27ac9112c597c26262bc4b562d30dd26c4f52553b4e5ec913d92a122bc4e8af52bde72c5918f732c51996611ee658f764a5e3ef9)))))
(br 118
(br 136
(k 8 5 12 0x4acef242f707527f592573356877c256a970b1c8e5a2d64e56426dbab109b6e9239ed9c4b54b259091348491bbc49c734c4a52da362eaf1164b857887399f6117399ba362e38427e8b468a322dc3390fb1c246a26664de367305b66e85ccd1a9729a2d51a4261612f3f9bc9e5622d2b4dc0f66d8b88b1166d11a4595f179cc6c25c8996a895785785f32a4e4623e979bc9ddeb90977084da7c5a89ead68246c85a2dbb1f1259393770cfe424fc2f93fa0a5b332669289f95dc2a3127929cc55485d063e234e19fa2e56c3)
(br 132
(br 159
(k 7 5 10 0x54cc315a264c374c4c5098646d1764cc430d17431d25892e1164ba872b61a344de7a2864609764864d2d173d90861a8c51e968b186611428595b844b81dcf64f50a1b52ec9958486c3472141b4d697282b98987090ac98dbbc958c33bf0a2df4728eefaa84692b4fbdc5cabc5189f7b9ed4219225c9d56cc45055a5c8a161e1451e6223683553a815e36a328e97143a692b3bc9756ae4bf27)
(br 147
(k 7 5 11 0x56bbc3262e15a7a843699134312f37242162b9106c92fcf5df4d242486522be2723282968efaa8f72b4ea4d4ef4f43dcad421dea12243aab5724b490a3ca1a5a9f619730ce974dc858f74f12e50d1b45ce20de8dcada68f226b29412f92d3d8589b5a64bbbd9331)
(k 8 5 14 0x74865cc6532326f1b23646c7ba37294facc186f51fe618ff64cc4f225c61b4c12f4798c2d1b478a093d12e8f64d1e2622c8989747d4c508b16198447a273d9bc8450d92172611928525a324e9989e4479355c92d57c4e161634b13e22723579cd1a4dc5090b64cc465ca5a7171a630c46ae4be2e42e4de733a8d32ae69d7d41085b2442d926d7b8a79b5a75d29ea1896b0d1a53da74b282509436187f9ed92859889f3dd660bee12e45c93ef70de1dc2fad53ed3919214f4ff0d3096f7479fe67136227419a84fbde1611ec969cb52f2b0d38b8429173d2e63645c234bf3d25a1973d90d34a0c4d1255d375988babc2bd269bae409e5f1eda6c998890cdc326972b2161e6562447189cb52eef)))
(br 133
(k 8 5 12 0x64ccc61c6c46e2e1a68f65c9ca48974788baa6770eb588af504a13c9cc38ce41e59297ac9172bc3bbbe972d2561d645cc359167411319b8b3a0a163614a61167412821eab15065677a5e5a3dc64a2735193171660ee9796bbe961d63bd2ec928253c4ba6d6608b8db25de3dcb395d54326362bdde3dcef4b8b975a3c2e62e34cf795a96722e4aca845092f4116253d6716769d4cb911e46cbec998c5c7ba5b2b93c94988c33764e3dc98987274b9d61534ec9e3e1cdde4b55e15e2be7277192155ba75a14619316e9d6611de38454e632da3a5c1bb417b8c92d5a61dd5f27478939f74d3ac47c69d6d963ad922d1963ac83253848f8972b6a617d4b2978324b2724b5346d92564a1b254b46d87313c81bcf2970ce378890f2777d84c9be5aaf12747b0d4b21)
(k 8 5 12 0x9ec977a6b2d1865c8c39686ecd41ed92e119e5623e8b14e7314e1cd074113ea08dab977ca49ca3e0cf3d2964b4fb27e83b28d358cc5923ec96a6c96b4d8721039913275786ec6cb16484c69aef292acc9d255c8c90b98dbbc5ca346487b2056a2d423f3d5aa7c9fac642d37fc5c6e95e2e5c2245433be5a1ba59cd425add399415cbbe3609357a342bd72ef938588b998c9c93bbc2833f7085067e93ae656f792840db42f9d65267f654949893d506ae3753d9394b2b34110b3f45896cc52eef2da49c991f685b28ff044a5e7f75a487325c8d93f5192e5f0e652d2e8b9e89a9ee4ae115e27f3727add7b86e94222451ebadd93bdc49cf6973889770b2c2b9ee3752d44a8628c92bde4e1419fa8c50492cf476f770b0e4313))))
(br 122
(br 100
(br 141
(k 7 5 10 0x96c9c1bc9699e4f0b24e84cd452a1296cac4792f29b090fb978fb4b448b751e719388512f938939168f6ea46171709196a161bc54e7ab580901c0842934ad3c9174b65225a994242123593cf6968539b69b0169852d066921210a479a5064b296215062461210a4f80cf516ef)
(k 8 5 12 0x1bb3325a26e672f09cca425d5a8f959291ddd6123390d3379cc252730ef41a564f4591f3bc3ccad2e7796837ab425cdf6315ad31325a8f9928b534e972d93c2c11e854d44bcef0b998478a5a14ef0b758a0ab41f66f4288f51d8c3ad25978a31476f7ccb64f170539c55a4b6460969ce5ea725a6f9389715398ab4989b65612d75c2c17d5a51c9e2e2b497b2cd3042cf5f2136732d43d93138a9e9b277790b34c59c9c85a4e34ca593169ab6572f0f606d98b4e4e25f4b42c53c9d2eef9489715a2b49795895a9d0b13125e5ed377c94214e25196f04f3bc2dd7170a70a777a56714b8a70f61eca136d34539333114e98cac4ac27a9e9ef969c9d1f09))
(k 8 5 13 0x2351284d0448e82204dd85cac9192384a032101ce660a59ec85def9578529f2384eed30ad7cbec296724ac52cbd2f2911b170773796a294992527111738cbcb15789126f2969cb469894ad51e23cb30a54c55f1797c9e1634ca68eaf91628f048e967b699232cc599d64e25a451254ea041c55a754bca612cb11f7c92b6e8f923c77a18296df1746897cb4850be8d85895c2dc22344be530b2423892f2568d858f948485a8e0b196cdebf2b84ccd2e2750923c224404d647d2e2e8d385464844b6420737ca865709096cad1b0b69827c4291a4f8bc2c4265295b4c80b841d4a527542284e121737216ddb788d3744d14a3751e7fd2c47a162e14b21296264a54ae72a196cd636c3))
(br 110
(br 136
(br 98
(k 8 5 13 0xa096f95ce47793e44c4fcaede13ea088b5be57399fa8c38a524ad4a2d44f6831707538caedeaf0a1cf42252d5667b1723e1847337caede1128b93f959a457cd2378224d36d4fe2e47c9bcfe573d4289f8aca25351073d8fbe447df21cd1a4e4853b92d4fcad460accae529f12b94ce4378e21bc8905e479c49e4ace73992b257674b447cb73d30dbd5f330851ec4293cd20a7a69a4a5208e710f5311b411165ad345a917354488b2264ca244386b44a949bce65a262224b52bc47a16734d0835788f14a504fb9bd3d160fb29ca79136db7a2ca3b12af9c84ddde47a2d0b3d8b8672aaaf05a9cd5f6714a0cf55b38539cc428e2677f8429c6dafb95c6ca696a0ee95d5429c897796795ad4e63bc9f8a09adde30d3e8912d325323e5867713f2b5188919c44ad4a7a5a59eaa61082aa92922689378895a9c55f27)
(k 8 5 11 0x93c5ceb11b958859be26730de265d62ab2742c4c926368511e46c2fc9d32a31364ac42e5af9998ff25b2753a5caf92b9991b3d8a9ce48fc6c7c8b33f8993325b13a196f16fb1d0451c9795a272d057b794f47ca7a9e7215d1742c6dde4cc77c6c8da672185a2c4ac46c7c9092b27e6f2d24227e5b272424d48d7d821c92695acfd2e1bcb52462951b3d0389a56b352864ad372d1624ad37212aa4854a4ad3247d2b5ac9d5ecb0b7cde5a13f1f2564ad2127d2f2d23e95825a2686469290ee8f85a2e6626e89cb41233338a8c898695a91a8b03897e661332fa248d45d0e7e1179c8b512b2fa8c1865646a2edf352430b8d87ccb48d93e11e2ab2472a313e0ef218f92b8d8f9969ce4ec3))
(br 128
(k 8 5 13 0x8bd1417e7e5d23e1173f8ba6422ef942e421354ebe48d08b1de172108fb7c5e6645c479177cc85a614a4f242d38d850cd429616f90e20da717ca748bc6c486aa1dd1ed393b0c4e88f698519d49f9de3e295131164cc45cfdee9387bce52726693d4cef1f7c94d15ea087b9ac9c4286709942cfda62831b4588f0e2d3579de2ec529e44e5a3dd2d0894bc7d179a91722e77629361bc3999c90a36850de1a50a0e28f27a2c96a3e30d3390a5e1614e692427b11f48586a305d619360dac338a5c8d89e8b932224909f26937a164ec9)
(k 8 5 12 0x8194825d4ac33bc2c1bd9230cc519228295a158b334588f272514e32b2df270e64c58acb578295290ef3199abc296724f4a709f4294b339393914b95d14389334ec9e52c52664a5022454ac3698af04ecfe6ac32824bbbc3bce68f84ba7586214b78d72b2258b2711a628cb12b33b1682f789811f3761b4c618c34ada721131a590a2426f0c58ba9e8f4592f4bccc998326832b9088f89bdc4a447cb52e4c4a507798a3da60de4dca44ca158a1c456c84206c27bd142b51f2d64c9e16f9)))
(br 98
(br 136
(br 150
(k 7 5 11 0xd2af11aa310e1ad12566561d44ae16afada941c55e1d6b2234519a5120eaff06d348eb2b52cfc1ed2b898226b2efa69cc3393211a5292b3bc4ca7cf6491318b937227577789ed6461cc67e5f51898a344ae2ea557844d419fdbc989139fbbc52a7e49cad173915e15e7792857b2c8495e7728e2d66e89778b7a8c51a4e565bc4695f1727e28d272b899ef27)
(k 8 5 13 0x5f3ec22f13117424bf3744a8c1f3393ba2c29df229e0215f27988af22d737d08946895ce45a895a8ca7112b59bc9ece22c44851c9df3377b85047727e52da6ce2bc57ad4db271f2f792d345787b82ea7e366b518a352809e695192b57a342bc8b46a9457846cad166d9f90928a7b88b84a35f2131aba36ef26223e678d93199cac2be5608b3dbbe9a324a2a128d7cdbce622ca1b241de8b8d9ee7b1097b88b8d8b927e22e367b9a56a2248db0331649b50a11664cdc9b86491b5f4595f1714a4788b246af23d1af91f61f62354a679b83dd34a37787b14e4a53f34937a79b422d4ec914a9f8a54fdf64c6468d8bc6c22d921a48b3392346bde733d))
(br 124
(k 8 5 13 0x50c2c2966622c9b7b8fb0f734d4b3ba2e162bc2bdef2b89898a64a11c6128d0d21a539458c94d84e602286632714329858509c6121034106f7b93993cae269d1429f880d654b0af478699bcf32785850c9e2e1a44e6530b24f170e3090d24e5161a41e49e812528b8589fd2d278b822a86134f10b325022172710b3b95422c25432b1921e6161ec3dc2d029b4ec944793229469b2457c8e7224b3911a810a742cc5d606b30cc4988c25b0c2508d3649b464a82215429d9382da74186624912747d1798bac495c230e6219e82f78986105964a842344ca267305964a154226f2570dbc24e567095338442d06261323250aa18bd2c429c238450b24da3849946c9e133d)
(br 132
(k 8 5 12 0x2ca8489889a25de079a3cc616990af77ca43b93f1a67b1a634e4e77778a10f442d42389b656c902fa35290998986d9585d0bb2969b26624dc4592998b247f9321cd927b28234d321d68564c5d4246c174f6174891851617493252af12f4ca2ddf3f70cf424ea1385921f69bb84da4a4e19188da74a1ca4404f628e6d708a1d2e533f77c943862613742b2417ec6215933d14292a744de5222422c5f34924c21ec4497c4f4be8b4ca366212b89a4f2d2563de26385251758bcc6535d918458fb1ff011f648e03893b912710a1098c5d128d5189e8f68d45a642d67a27470cf53f2514264846d16e14e8994c67a859f842b25d735)
(k 7 5 10 0x15e4ec9c13a7bc9e624cd39918d3738a12d4af0bea316a4c4daf79fc7c0939ed9229d4b2d8d852a5e2764f1f0a54593a1ec7fa64a596c6ceeef29a2469d9389d234b09fe6d2944c4a546842b253b2713f4e89d8dc94ef17))))
(br 90
(br 146
(br 136
(k 8 5 11 0x6d07977cb447c479cf4d9085cd7ca3c265691ccc8489e99d2d25a9f2668fd343849b8face42f711764baca18eb51536779233ddc226cc20d2778fb2568f9edc28b07138586f7136eb428ad15b431020d35f64bbc778f661838b268a2c6129b0619947b9e8c3368611215cd0d5ae14bcfc4fd72192eb15e4fcdb2b1de15d861ed629ba68eb07b9f9660deb36199477a6c4dc9bd36b32b968a727f6728a25d4e1667990d3413cf6cb07b9f9d635ae55b27)
(k 8 5 12 0x9758c2c25b2b096cbd2eef6494d3bd022ccef15a990de27e5d1de873494d1de9d40b26421a69b15f9f89faa74d296ef4b83d9a44f88b9fa64d336cf45991b1462ecfc8d9439f8a793d34f60ef53d0d2e2426948da6ad7089f8654b8da9b0851ac9b4bbbc48cf61ee9b49d3a24e7b1a7292464f52d4bb24bb2b58c244e89b084cf66ad34c8599a63be373d7087b3bc77d3c3da6c425372d22e25c8bd668a0ef2ed953584848ddf1b70cf59301))
(k 7 5 11 0x29691bfc9487b2268b24f4d64859a2c919cc519330f355458d31cc77a5e7ac9908e94f446923324f72b12734e7a34e565f58c249a845acc1ce6ad34c8ef0ef9e9759222445d045988b69a6413f93bbe7a4db2613011de7b89a9de9749e260f713135899de25e168baa81752e246738dbbe7a3be02117554044ce7e10995ccd2f4342d27618973a477a6693d64468b1abdde1748d749259711))
(k 8 5 14 0x252b113225a94bdc77a52d3588972473f0614bd55c2cb093d34978a69e64e49e7e7b11e9fbac34c53a7e9b49e9a23d3f9aa5e424a4939662975f4bbbc3be533f4c4e208f3be9a2de42a2e7e7b057a5acc7787b22c77a9e86977092b34c898719494e9758b2485a969388b42c42d2e4712e9384d9e65e49dde739088ba272f14e9758858897afd2c2174b98cb43789785ccc1ce263cc9c97a2e586473f38837a5b0b1c21c29f0914da532f998e1091969167f090919e89796a16f765be45bc9fcb5ee0de47d36792665387984c9cf70861333bd0cc33f13e3dd3f4d90b77cb52e27c4bcfc4c497939ee6f14a4fdc28b5c8e125c848852c64cc845d7791315f264f72170a2c528e10a78fd0c37a432d4bccc47e864b6161cd32eb0f63c94614f2d12153a13334bc9d9311)))))))))
(br 92
(br 130
(br 144
(br 78
(k 7 5 11 0x8f30c5aa461f6e71dc7dc8cba9f166578fb91ac4958a13e92b297077da4c6798630c47c94399f641dd74d349bc41c83a3d863ec428fba6caeaa33ca6cac49841a5d9ee719e0decf3b8c383a3e4a2d4c31063ba7c57d1c18701349bc4185b3e8759a4b33791623d5e27c73cae06932ac2c1ec6f9286f28ca1a025d02ea5c750ba609bebf2b25250d3fac9ff07618af3ac41df6619ed62d3)
(br 62
(k 8 5 12 0x9f2bc10a5adb479af89f57acc75a027706f59892984a1518cb57c1c84a224fd862bc758af3b8fb5052583a7d0224c83abd622848fac247e4a81142c315eb1186102a32be4a8f9dc102a39f86f7b888a7c589029357cae9a5512e458a57b8934555e30c8b1d6af24a6192552a5cee504eb1625a8a54bbdc23d4a8b24aaf838b13ac529e423d4a8b24e0de4b8e64a2c682f70c67399651d6239c8f49abc2951624aa52129f4b8cb2c55e7714a2c4931f757578529bc977bcae9b0b085bed4a25c6f23e3789aa56190224d6222c52a8c40a2a97216a0892212812c6c34909358abeda28c9747c9308fa38a3d865e147618fd2424d62afae8c32c4af3b842c124eb2b39abc47cff51b0c499393084bc2df6047a932faea72616188b0a31c9864aa50c633ac60ed3)
(k 8 5 12 0x10920246e3ec312e849f6890fb8387da4e56142c32b2b58f8cf42432e3e30656c3b08eb0c359c1c5a9ee2d55f2b9287d96b0720f1f0a14996a28d867dcac0f72b4f91f4ad4361a1361186598731ef2b5a823e0e959cd46077a1a7c37a4d5f252ac9c212eb428c31f64ad6a9f399414ac4ad6a75bdc7dc252e16a63112e7097928e77db3c06f839cdce9357c2c0626f57821e4a97528a1a942571fac85f1dd0183a8d86d3)))
(br 129
(br 146
(k 7 5 11 0x4fcdc8dc7cb089f41cfc84a825654131c9c4f91151b1452b4c1eebe4458a2c5a64442d4974fc24af8a5628a52c5a73d091628b169d765620467954758c59fc24af879629a73d1d613e916289369d74ee7d19e1ed863a85b10b34d865d48859a4d629d13e2e92927a94c7d4219412e9f94a8467859a8c973ea06c2fd)
(k 8 5 12 0x10b23445d0c27d09939dc3f5665192e24c88a9422da644488ce5fac32f9111fa6089ebf54aa324c61a5dfe11ab111145a942862a4b8444faa59b8974e8a52d29785b0d1e222e7186458c324c8b228933e98c22d554ec2c1828b85a359e505111269d060d7e133d0934ec2c5a879618e742cfa63142304889427b5ab143a902618609cd6a4ba34456761ff2944586fd4fcac1632b14258cf69227c9710a234d3ae869c567a2f1464b9de824f44087d50cac418e65983da841ae567d4bb3d6a27a95a8c870c13b8ad96cd33d8a1528d33a84e9835f2cc60a1c77590b38d89d34c52a5e5621c50a8c95a5cee7d6184697c7e93b59075ac92c4688d11b3d8abfc3b8ce4188d4bb3c4ad4fa488d7481ee7b2960a95171f))
(br 149
(br 105
(k 6 5 9 0x3eabc40a4c4b8349f546216971fa1e51a3f63e85a2d82a512e85851912754883ca944e83ca34fd52a2c1e4773aa8d82c31230d69d1238499d2e47c9307da39473bb2d5eb1)
(br 70
(k 7 5 12 0x3ed9e39a84759270f23161241df67ba4ceb39a7c24ec10aeeb39ad49f8c3425622d49fd0d821e5410c39fc4442d86c11863ad3e892c60e32c61ac692970cb5283ca9582454a4a52cf18a17e7ec350a2c0e633d07a09f4b565888a246785b33e827d102204178492f96d822463e97d63091272f927a09578885f58816d07398de3b2165b6222e97d82fb4986f1262167937b0516af)
(br 126
(k 8 5 11 0x47d4bafa5c88acc2f8c5494929dc226225f3c8889f52ea31159393f4582b8cafb14a509f5460e71f12222c52cfe927d4bb0c30d424443dbb44464e3b4e6c33c8c12bcf7378af21228d11769e418ac1399bc5194a0c27960876de454c13dc7dabc608fb889863ec3bb0c6131a5e8614657c448a9ee32d5e6f15ea10ba48a5cfa9f09aa22c14f894a7c509830b7b837acd164443d9820fa9f22e22790f6a1518c11826f05f88b9d5e93)
(br 98
(k 6 5 9 0x60c9c1f51651a9485a2a456364dc47c6d1641ca514a509dd46c315e8d89d0eac124e225823051565abcf737839cf7ae95e5d509071113ea8c2863e56450c7e4e4f4c1519ed6a9f)
(br 133
(k 6 5 9 0xb113b091076192627484c544ec1ca093ac14f8849f52e1625b0fab314d3e93a9357c9c2c682162b38486f13e4bd0c3796660a4d3a06f49c9d39a6883a13271964bce5daf7)
(k 8 5 13 0x7957c83b0cb30fb34861c1d4aa30fa2854628439942a34785f19d9e304f7182b337a4c0e73d9a88dd345960e41cdf25768ed54c75c6e72167252be5d0819eb06120c13787b47d6a2d47328cfb4d24a3796aed88a7c4f439cd428cfb114f8815886f2743c8de7d49abc8488b2d48a90b492be360af1829f5aa12eb0b7a7ce61cc30ad461a169227d5e30c61a1539a6c6cba2e309212eb1662d53f1b768618df4109758c2447d3e27d6a6083059eb547ebe47cf783893102b55784fd04618c137c1c6089f84d7c1dd3e73abe7a5d09327dce2d4ae84fa8e7f5f085ae89f24cf237c1d6613eb3166e7579f4213354f8c30f23da7d6a4248d8b59cbec5291b4f96d4618675995074bbb64e63))))))
(br 89
(k 8 5 12 0x2bc61cfd0922242c6c5a897986858d9748a89325d021866509f8aa2522ed07b1029f5a9862bc27d0215d27073e84bb0c1ec9f5a84b975873d1d627d5e15ea115e75a0e0e7d3191f10a2826f30d292ecf45053e61a5234a74428a087b27d6a61cf4ba639ac9c4b925578af1a446cc1328e53a3ac92a3e49abc75a5dda2731b28a8a9397b9f492a728abb6930b0c3939371872706f5c69230e732f9e888bb51222c938819eca44f51525dda25d861eca54595b15f3b1ee8b1872713e9794cfc768971ed15508ed122c30f23782d8df1bac88b33d3c823b513498f8971ecaf8851465d3da8430e4e8d85d14b57cf6a11da819f9964afd)
(k 8 5 12 0x810f65d0c185a0cfb31492a16770c180cf44943dcfe862349d8092713a84a0c47d0b61b0447dfacb4487ea3f431822364f019ea5c212593d892bf50248d1f20248e4b4b3b89d24c4ec0461b0512a311549844a4e5e4964647c91c967624acf2249311f44b06162164989351a25f624e8324a3a8c70909748c4b8ea3f2d87550bb423ec11d9bd96af21613b3d808730de7724f3d27eed2029d92bac3f58615f157692714a9fe164a1843994a67c9c3786f13a832087eb0410507272d27328315acc7e7a127b0c95d71b)))))
(br 118
(br 125
(k 8 5 12 0x2b6262849c99452ab62f2716a147339589987956d36624ac2954689bbeab1b2821c22964ead8b8a342c8b8a4a840ca554ed060f2713f1b95c944b8b55192b0b595ce4507022bca39cbbe37110ad9387b22636142226631b2524de37117787b2bc49888a8d4a6508b52ab4898b88dcc4971318d9114bb0ca68794fe2213f338da8e56fd1468d9222968b15a8da7c4f9312864e444a17ea8c4c52611f0b5893146abe2e25311222ad16a3a8579634109ccfe462be371132894c444f95e25c49abece45d055b5515e2bca55184fd6446ce49f8af8dc4513317784cd3f1b08d50a2c6794b4fd8645a5c4f9319382f93e790be65186a17e9474c423cf250a4c9896a9f77a8e5715)
(k 8 5 11 0x27e56f73ac848eb338c31c925216fd52a2c759cc61909212414f893162618cf49cad3b27084cfc84bbcca3f44ce4b0b0b34f84098d630995a5c24eba256a32be2a0ef17938579cc57c9515708a3778cb22e2b1de45e36730ef88c551a19f350cb4d6568d2968ab841ee2a27f6313e6795f2788bbd2f23256237350f651b85fe13370cac4cdc293c8e0e1419598c4b897256779cd292ea7c468f61ccd64ac1cc979597586818483da34ef1df4b09f7789f3be46a10a4c2d6622c56a7ddf4120e3be8247ca5adb072172ba691f2570b2569f84acf74bb0c1e72e18a8455398d89f93bbc42e668d89f07b4fa8e4e49c33a052f2b2364b91a12eef6792b1d74349c93a36ef4fc8c33e364cd094b89f5364e1278dcac70859cac59bbe373d9ccde22b5))
(br 126
(br 125
(k 8 5 11 0xe122a4ba348891aad050c560233e524c457a2b0115f2946894a62a344c56844d3451a4f35808a326a8998c554a14b1314633d3f1b88bbc3d88f1ed116187b305c207949b4ca30ce8b5294322ac5cd44595f6d1c22e833a2d4a4448a94b391461b55f3580d3cca06f45a9457c955a13e06577a4c8592fa6a355f011c23c8e146d25131709728d8624d3e10b61a866a15ea1061a86632946822d43392373104552f495090b46e633513e13e792724ccce655189f25f0b4bca54a2bd67079519831724a182732934b9493398c6dc211b349e48dd54b689fb0c5be7e9faad9e232b)
(br 105
(k 8 5 12 0xa10c32914622ea3958608cc970978f8979585d2028f21a866ac3044c5d5e17d86142af08745b0e528d09761861d1d2547d1611547d1612e6561cc6b21e44951f65a2cc39483492facc551b2628d8a192fa7c5517297791b0c39ea7315044a2e6212e814688150cd44de66408a322a85a3d8629e9794da5c5449c2d1623c97216931268dd2cdf299586730460b0c22d824a4bea38ba9408d28ea598c551f4581751f3147c2849aa3e360f6978fa758624b0b216930de609351031542c8da751ec305f3c8a4da5864bc23d02c38aa8c49abe5624a6f0f622e7e1ec874eb0c494f2498ff3b92b4fc1e65ea50f6932fa8c52512234cb37abe2ee1)
(k 8 5 14 0x37b2c39a3442d2e25d16196971968b9a92509f9987bb2d2e45c2c2170345c5e52a509327e5621459a5cdee105195f17a78cf08eb328c3145e7b256c111719eafa79948a28c28caf239942aa84ba25c3049761a8c498deaf12e28c9761a866a06f39a7cc318684a5c8d9014ae2e46d174acdeaf12b5792b0de9f186790fa61ced8230c672bd432946846e6245cc39ac0c4f8929e616971869a9359289fa03258b87913330cc636a352830d3a9fa5c304af25729998af92c2c2864a4ad871b13e3384d6569f398509ec2cd43255188d11259892c2d266f57c5dc228c61851cfe2f031868b917819ec81c2c5184fa8e6e2169f30eab1b12e468972068bacc25d66c3b3cae22e7)))
(br 138
(br 105
(k 8 5 14 0x779aa34a311ab507b4386d47840c1d4623d5ee10de3ecef12350e2eff3390309e934f6a14787d0c646d847b0f66f07b50a3d86204329ed0707935a0e23e7b4591ead123384609c2673c9f5463fc27e4b0f28b3e92926c1c41d873d1333789499516ad12147e8e27a7d619074a64b0327a3fe3e1ae66242ad7dbbca3a4a1167d6192f2734d25e4869b4b83898bbc99c85f62041bc32ada8b56d645088fa69f6172b4ba94242c33d8484a530a5d5ab1)
(br 125
(k 7 5 12 0x1d433911779211ed16a52c42246193f2b4956a3a852d3f0c390e2e5697529634d08b5096a294535024ac8b52c2c27d0252b160e7d256779254f857b3cea23c439460cac13da5c85a2d4a25d62ad062a7d8233c56a7e36112224daef0b161cad2e27c8b9cc2c62e8311356a4d5e22256bbc27251e52c195b3d168d)
(k 8 5 12 0x292226020b3a0656c194a346083d9fe9f9c9134ac30cde21c536369f1ca3c25c962369f379077f9ecda07fcfd3f0713ea6cacfa15e99ce411eaf9cc1ca3cad1ae11de3e8af1073da7d5a0c583d3502242ff304585651fe9fd360e7d70820c5688360cf4b630485c1cad39a7c2670747e0632dde9708b77823e8ee18babd1b410e14b929314598a151b86562944463e92a5c70ad4da1de97062a7d6b2b14a3bd2b1bd2e27ce15a9b69a206a5182938b17084f9f4cb77a4a971020af518a30db3f62c453e1829770ad67a24aa51bc294deef09f77ad55a40c5a85aa364051bab8b546e4ec139a7c568f638436a671165a5c958f2256932d87d1b59620ccb5a824e561be7b1156abd1b23)))
(k 8 5 12 0x1464b8474fcd4b08b333cc701040d419e90c4ccb1cfe7b012e857a7f2b27e2055e33c838b2c86569f2ad364e127a0c1c93cae171114b45e0e52d1b023eb25d8dc5e7a41c116699fbdc9ba4e7b8a33ec7da57375567ec31461279fa8e5641d273da7e22e113e09769ca56215e2c6122bcdee719e1e6662148b0869715eaab867efb08595e696783ca8c49c93d8c939239e89790cfcd27b4fad622ad26252861902b5216294da4e87322caf469de6a1825092561d746085ab06820ba16a5b21649abc249cd829f9aa36122562573949eceb5095b04e645817d12fb39d5e89a342bdce4ac7bd0483a56b5a6c944f95e2bc9bb0c9592b999378d92b1823dc6e724ac95b043dc8e069f5a85a835ad6069f236af73cf622c5)))))
(br 90
(br 136
(br 146
(br 64
(k 7 5 11 0xc365906867f13f67bbc7da6ee107bb144f9de55b08eb103659d7632064f92f3f13e61bdc82212b22a8a0bdd870107b628aa33c59a7c628c32acfe5627c2bce641b3c25e7e7bb0c82186c51ee485f691d160e0732563d9553e41d3785b3c2a8f74ae6e41df6c31ed347590b1559fb860e33d559590510377c067a12b8593f77a8ecf28249c9bb867e4ddeec310b6789bcfe5614190df58183d569a7d)
(br 71
(k 8 5 12 0x83a2a121969cc4ae4e77a8d9e9f028d3e13f3f9592783d359e1f6731f6a313395a0e97619c41ee9f3893726f3f20e12efb9f9c586e124e758ad3d893b850909fc9d133be132d24e0f72b4b9f4e2c92067d9960ff27107033d8af13f45a06c3839372b48192d9385b5910b7ba4e2b6074567893cb48319ee775a64958a6a0e7345e4e40e7a3bc57a5a32e8a410e610473658fb3d9543bc822564ae7e9720e96c9e12c92e90702bce62dd364f2b039b3d0793b24fab1)
(k 8 5 11 0x8b1168711656536991663bc69678b3818cf30cb14b87ba06992c4db3d061acc2c4fecf9386912795b0c17656b14bcb438895cce1648cf77090b2c48595acf30867bec4fbac75c5c28cad1929b918c57dcfe2a42c9fa0e27cc92c5374d26e27e690999fb16c33d8184ba0642ebaad1c242523b0cf4cb292869592b848a68af7dcae66287178184dccc4f89f958c315a3ec260615995cb45689f3be5b4d93a5c4b64ecf9b8b113e45b3c3d84cb2d5f271d61ec4fbae4f171629e8995683da6c3dab467ac69a50c91a6e7f2ce83a7a1c55b090a1b3ce28b2ec0c9190b4f9c221d2764bbe8a73)))
(br 158
(br 112
(k 7 5 9 0x9727f1b12e25d1f3708199a364acaf13795ccc60c6ce62471b07b8dde67226c4ca2c4fe567b11e28d2b60cdc3d83dced3653c8e06c511a2349fa2e69af92b0ba22e664ce3f4513e1ec9f28ee71b73826c409368d77c6e4715)
(br 119
(k 8 5 12 0x33c8f84cbed2b9b9cc67bfc7da564ad9e8111e48c3ea3e9f196b1a289f12b7da06aeaf0cf588cf7f8b1478cf32d0220ca9b2c65a3d5e10262a641a4d6cf5188523e8723c264d212ec946bfd173f1379d89fd650908b315baff0c113f0962cde56314204fb4591c0c4555e1f68312341d15090e673cb53e0cb39425320658aabc30a6d621ba234be1f66339a640861f4d3150e6c151a7d8a53c0fac14d9ccc56487d0d6670694ca8c137599a50e1549c8d3594ca2d9f1b)
(br 98
(k 7 5 12 0x267814548ac244f8455fefb1fe7b5188f458a322e6609f2147f5189945846a8caf44bee371713eb3840a7d5e1833711e27d5f6711e8b998a727caf0ddba915479094548ad5d3e27d5f6722a47a3e57a2e361ec3da6caf07b7f95e9f07b0693e8f69f23d4627d5f670858d91e8b9fcac4d83d8bea31821a5bb374c84fe52e7047a2ee673cac44869256736ecdd8645c9487b91c1c3e87d518f69dcad3f03)
(k 8 5 12 0xc90feb10c927e66426423760645503a29cc376069f9624b44ba672b64bfc3987595e73449da1cc84b262a11e7fcb42c52e8a95720583099589bc24cb81a3427df630c9595efb2ba819ecbe4851519e8fbdd039d8c92065521c30cf727a0699459031960977bc844252f3f40ec329042a6516266662c606ff4d91515447a66c09159d9337f9f4448ff3051653c2432e2a4551632c3b6be8b99c5c949970346d0c818612763ee6632d2b81a05ba1bac3039a06dd61c6c3999237428ecf3f11f3988926c519434d905fe8b3dd87813481936f8dde42f31b7dc561335))))
(br 110
(br 172
(k 8 5 13 0x25ac50e79b93e45502ef1324ac4f89f90895c56af4394abc948af26d96eb0c3659164dd3685861a2c57b162e27cff071b49ff4313727c9230c94b3d170b1864dd674f896a7dfe40b1657330b17f84792ecb30c9c9293fd9e25d868b11261996455167f115949fe9ba1851bfcb1081518ff26e9945b3dde23c4dd86852564ad871562cfc918ff486862cb390f6619334fd36564e4779659ccad2118255d86305634d9bc0c9084cc4ccf132ad1f51e32c3fcfcb089956c4c2ab3b56c7e524e4909213c88f4ae7e4ac7d60d5432cc59f8c560d34b29de2cb8995cb66f27)
(br 62
(k 8 5 12 0xc315e7105f4599f1b077ce6ce57c4fbbe9aff08dce6ce0be50cb2c9e72c31fe25aff15e7338a7e563144852722f2d38a3c7fa06cf1fe146ff23c57a5a7338a7e0e5d1271f74db388db3cc5062d9e9a7104b93f3fa69211217dd36aa419590b19ea32064864e40eaa49cc59fa7e0e811de55465d8447c0e0e1851b3bd360614d8e3295043becb3908f819d616190c1d2b9392b8dd3446e1646dde3bc8dcae4f55b389f2bc578fe23e4f072f8ef4ac5788f81c1c8d9037fa6e76b1)
(k 8 5 11 0x127256818a1d4e4281102ed093927479d2712e83fc9c40e8617c839ee4e730e293a3d624cc8b963a1c0c959074ae432740d341ece26192b12b0f695b3ece714f9032569da8c95b0c7da569f40cd45796722f2d0af45c84e627ec31d70bae895ccca193e1167357c84a1cfd2e44c89c5c1cec632d5f211918fcfe4e103314be49c9b4b4dec311685857c4e4ecf8d8cb13e7903da7e0f033ac97095a7cb619d2e13f2b18a9b0c381a2ce7372d2a688bb284ccacc34d873136c39a8658e6ad1869b938af0af95cd51362ca44593526e8b9984d66f171023c8cf30d172b81bff0269)))
(br 150
(k 8 5 12 0x3ad073bc1332b9391b77e4c0d29789869accec23489bbc7b87389c25920eb659cd328b2364ba8649c9db3eb225c9389bc9d3b67d66561d647a5c23d4f270de1cd5e1d67364b2c3be4e50676132efacb3e276120a8b84cd6451a25de1fe3fd369911346a9caf105398733e91b3da7c7fa0a0fe99accec306362b31b8a84cccc266b31b39a2e56c5153938734581d68f2be772b5888ba24ae92e28c9744c4c4ce132b22a9984f96d5d7b8694ac7f1cc95bfd2f430fa23c4d91b7ba7c922cc4dd472b9dc9d86e90c11d7274d9663a5de0c94dbbcfb01)
(k 8 5 13 0x7f8898d895ce45166f27b39ef4d11239e021cf013a439e67032024f89777a6cfa102999338bc1dc251449c8da29ff6726ae9ae89f3ec4fbbcb09798da7622d872b2465e5f658527838bcc6c7393f6195d9c4ac44cd586e9a684fdfe4acef8db3c4a60e4a6561a642c91de426568d08da7c30b9c7783dcac8dbbcbe6967d84e956c544d423e7e8183fcec4ace6479e64e08b8187d93cad96e9ae92b103959034ac83a3e4ec32063051b1935f1873b1573d95960a7c22a9f13eaf939159fd8656c5a6c14556524dc9fa567f08f9f8738dbbc4dd1b959270e71b77d559e2aa48e4f2912b3da6eb126e41c9bd349bc864e24337a1b0dd2ed)))))
(br 112
(br 138
(br 158
(k 8 5 16 0x1b481a047922e95935b19471eb179fb0c8194d0da9f03fa049e8d95b4c102a3c1d670c22bc1a88ad340ce484b051a10523107909171a677c0503acb9c566fa28c7bafa473f24648cc62bc57ac491c0c91caed611783c8445a5759739cc9590961884b0dce4245964881857d66568169a3cbb4527e3f8c11b6060be10eae6f14b17a767b4588b27e9785d4d682c91354184fcae8b27e13f2e9f4ae409fe96c359845bbd230e61626d3f9ec928ef8099d3617c2fbbc3d9fc999de3fa042e93f808739fd860ff0327f2b4695d46204699832b4049585d60ac55e34d3509b36881629ec1e484a051ac14f8a10814fc0c534a6cad351eb17a590373b0c1651ac9135236561b49fa7e06d347c6c4d828e2f41468506374d4f89ca8cb3913459339fc85921ec1ec7f4091aa310252e724d51f4cc6db0a7da6ff)
(br 70
(k 7 5 12 0x2bcad88fa5a8c7fa8a23e73011295197d47e03032ce77a6c29f1b29c4e69ec334c4ce9ea1a2e961474f405430f653b4ece778a0b0e2ef514752d23a688b296c320ed39c8459c46494bb8ce42bc389928b73ca4919236096741ec35d23640c91a8c578579b4ae8b94d358b2b)
(k 8 5 13 0x135107b088f22f7f92ca4405a627c8b13ed3bfbfc959a627f2924a4963669a6efe11f071fe95a7d4624f4102ed84b28bae783891a8e5729143a098a4850169bfeba7d27e3fda63bc7fa6c7792981bd4619ff072592b3143486b40b0d461eb291de95c6e4e2571b20f7f20e91d844784fd2c95c6e4f2525227cc9b3859b2440d1b3db0c9693bd4da47c618c351a172b252b08a381c1c9588111633c8494cae0f2514b4084a5928b1871b129599336192cac98683a8e0621dde11e51d6451c6c979a72995bd4bb4d2522532b619172532b14b959419fb0c95b4deaed)))
(br 146
(k 8 5 12 0x858db0c7d859c9d9211e9930c3383ed1d1f2169c1c49d6646cfb618af69c2c77a2e21683a3cda2c33f22f0715e778791ed66193659fc6e7b0127e6993f23d9241cba1927b20e7309f3c9628f15f37859d2c4ca3e8e6d23649c65368979b897ad84cd2caf9ec9b9b67f350f694a0e3bcc34b9767a48caca8c2cc97051ace964bb9f0b35246d3568e723641cce11ead5391b4d9644dbbc1c55a8da4e25d02b312e4d8a1d2c9e49d5f26c12f3f64c1cf6c30d21c527069569365160e7390b4e9b09)
(br 122
(k 8 5 11 0x91d748db0c818a349c99b0e2e34c3dacc28e4e69c8e373d07f9d92785851c6e5610683a8cb38b8811c445db4378f61ece628c7f9cce2ad23e4ad1f5be374d81883c5c7dc6c3d90b4791f9c885a5c4ad179f90ba6d2ce303619071072f8870e2c327cda30c8f91fc3d65433dc0da7290fb8d8a3266fb0999c82cc0e836d7f87dc6c81bfcc61b44f947b2cf4f22b67b09f3dcf45895325ea5a8d030726e52c4b91627d4707b6bfe7e15b91cf44f8c627c4fcf4f21fc8729e470308f56881a994127a677f89d43c1da607940a8c3d87b51cfc27b1f0a39b86f2067a796089ea74206bf4b59c0ca38adc7cad89b27a8b95d1e8217c948d325e7f7d7dc1d8721)
(k 8 5 14 0xc326c6084da341fd865d0d2266264d9ec64811e8d51d2e2e1a5274c8fb11f4124e81899d2e2ea32bcbb070ba2cb067b092468d88dacdde07b56d565648c4b92b3dc9c89895b0e6f499a881081519a717117839cc9712e07f3dcfe37279e83ee0ea311b4d89f8f78397c83a927b1e49da05472b2363d84249e573890740acc9ea120daa4bec7fc8e2ed304ace2b38987b9ec99cae0ec39484d946a0c8c15c9b2c9ec0cb0927acc2b6269713e9191747cf6d313789b0c25e2642c56a5d1e15a61c4e5213f61c4d099bd2642ed))))
(br 118
(br 144
(br 105
(k 7 5 12 0xa18f34b20a3fe764f592a1ce427afb47c7fced36524c95690527aff24e39b0d134d0f59e87f881978a33d94950d3ef5828f53fc0d5427326f2784c8c0fead4f89f23e16dd03fcf4ff8b88f13a9c9274f8af49d394cbd60b3f13e13e2b62e30d49272f59fbee521464fbd5ff15)
(k 8 5 12 0xaf23e57acc57c8c458fb0f57d9ed1e23c7f57cfc478849ba8f508919549d4fc8494ea13f84d9ec89b75ee1b48985d20c7f47b755eb129648ce607b4ed0209b8dbbdf625c9b7f9a41473f3d8ef215662c4814bc267a26cb107f479042c4e647d134dc9396651cad0255a4b24399376e859a14508b33088551909398ee7a1c44ea2a7f27f3310a2bf139ebde86212f723f1b2724b9ba9d12e0773da6a2aff4d91b859092133f45494a6ee922651d4d85b749f92984cf64ec323e132a377895d641c53a4295e2ba712573913f9599c5793e23cf74393bd60a030dea7f4d5f7291eaff8a85255a509ec274a3619043d9616e8732828f15e93a76819e89eb0c50e96939eeda5510e28c51c6dde939a626cf))
(br 132
(k 8 5 12 0xef44c69a26a59cc619de9708d22e73a192b69ca43fc544dcc3a692ba092b25715a484b996ef22ed30d395d067a0979eacc506564f4434fb4c50d6644e56c32f8d3077a8ec34d065c9dde097939136d95d0445c8bc9ea630cf59bd240d63d964ba25ec33db3a043ace62be4e4ac3dc8c7aa7a49c8a9272f98ca5a5a93a7a7395a7da610b4b90b8d9359489740acc3c9150e2973793549cf64d4d3949154fc9f95c93a6f49107378f7412e8a313e4b9ccd340cad86a1049d1f491a65f10793a865a41c25dd28d0f62ab5383c9e8209f69c6c83c9e7a524658d37492734e9250cb429d933d8b87a92f4109b4bcf5deb1)
(br 138
(k 7 5 11 0x13f58844e6adda0848d9e4d4d340d865212995b3c8113f15e4da5661c6e72b1b69a48fa0a4bc9f27e779a59e58549a085d256c31fe8da569f50874c6c0b64db4ddeff58d6413fa5ac3398d8cb116cf1064d88b67ce5177f89b193170c313ed350cae52f5)
(k 8 5 14 0x1de8bbfc5048bd853a2874145dff07095a3d6224e9da0c2c8f91f9e91b4d838cfc5067e9ca0420441d050b1b599612c33508f7b88f96d24698d34fc9f33eb24fdee10758ba48388941ccf7ad4c4fe273793867d66374129a2c50774858bfceb918b11624feb269ba4f58dce6570528646c99d0cd39591b133c088b30cd33513f44ede48d179c91722f13a5d0c3762ed3389071a66e92b39c6c83ccc8dd0434ec33922f2712765889d2d339587f49e0f810d395889b0c679ee226f76ed0cd3b09a420aeb132d39583dc9e2ef5408cf2363f9a72b16661a4e69bd54329))))
(br 130
(br 144
(br 122
(k 8 5 11 0x30abc4e95f2311e48c47d74da9927e0e69f3088f405325d15e4f8b312e7b67a044e89f818cb25230e7efb09493c398733d9753acf4b8b1102cf22d5e7113f27445bfd8640c9727e1fe8d9665ac15883feba6d4ca6c4fc9fac53a0ff23304996588f0a19cd1e32d2b3f92550c589253db2efa9d67c9c9394310249d3a7fd752d91836bfc93cfc816093f23eff13a3fc8f8388f93c8f3fe7e5d6193b23c478af28e8f574da47c7320e8f80cb532d3)
(k 8 5 15 0xc39f8b133e8e1173f12ef764a3c26542732a6811028928a2cd930725a45523589861b59e710c9968817d884c0c20566324a6a052ef79592909994db447a5240d160f0b102205f619c4ca2c4ca3c2fa06561bc4cabc73a046492d4ca3e0ed31924c9231b4e24fcc98d90948c34cda9913258b24e69b1863059214369a3c9c847a068b2713a4ca6eba1c44fe1c4db2442e0e41e969911e175927d96c042759e34c9b94d93b0c9b87b102af93b3eb24b469ac41ee8f16651a764ecfa392714693a5c40acc85a4ecf24eb692784cfd921ce7d29a3269624e99146c96990b49c408811a6c93edb6a68f0c927f5369864cfc33d038193a760e1632733f3d9671b23e25c871ec4bcfe6a4fc7b6483f9ec3db2c1ee7ec958a753725))
(br 129
(br 146
(k 8 5 12 0x8f27f090f53d884d65863ad3e48d326d2529c8573489fa6d1b25273649f4536b2678413ad3e0de7b1f4314f69f33cd29d093b3dce31509758e724e62bad3a39c9f0f627a7b4fb14fa811ce858f53d8f5067c9e73596191b0973d93f7a93f62ca53e08e3192751927b083da7c86cf4087acf532a101063f271670b6193233cc20fe3e89d21b3d0341021b2c8d9cc3d9069d6793f33c2129b3da759227a9d11b3eb4e46b1)
(br 143
(k 8 5 13 0x11b0a1b0cd4458f2508d3589592347d28464ac6364f4a1cfc8d0a1959461a650cac69cf67e7d40d246789f1f5421967b588a1608c35644fd0c2853ec513ed3097aeba4316da316b2c12daa28678b6b2287613e8765622c4edf4a1dac41a0461a844b8993dac5ea286b10c9574fb9310e5992e60a2d37290b326e1619f2734cbe51c8abfc4fd9e810d37f8d34097cfa3d51604ed754d74cac678993f88d9547d93cf43d90b1f4678fe9daebd54341)
(br 149
(k 8 5 13 0x149064c9d663254634d865f06d6493246e8250848cf69d2856218a7b39ca31155396743409fc538c9598c913623516265427311a59a04508c993a769e186a12463cb0459a0460a9a64a76be6f18a9e8c3a68c53e8c518251a649eac646ff1a614f8a8f53da845bcf74110938a358646ceb4c8eb454c358a3c1a681504fa20431b4c20b06b22b27d0c1b7ca460c541ecfa1f5a63ad83239d935071204b6d313a40a368ab04be0fac3141aca6b2707b15499399861ed8b3d50a7caba4e16645dacda8a9359185053a94c2dea17c23458882719fa3c9fa4685ca4a0c6e92cf)
(k 7 5 12 0x8596d27286891d61434113a60cdc47a86a38b6d0e5226c4fb4c23d32cb9ec264e1329b0d39f939a79ec69a04a12c4938ff1a73f9cb04509270c993cfcf6285667d8d89d27ac127ab112e4f59e8d05f4a66e3044f9f5299ec9c4d8349027d4f89f60b4e46f5))))
(br 149
(br 64
(k 8 5 14 0x46c45636cf1ce678a733d3e39cc7270b34959e39d2524e7bcee867f07ba9d9216d3ec513fa18c59c8af0f79fb153e216f51ee566369fd259f4d0839eca3a096239d3e46d43182ac833ac67327183093f8af20e9f0a34e64ecf7a8424fec908624f073d92751b3e4a23609f5993a7d8a9d2461cc976483dbac92bdd9e23c29d62c90672ccbe4f49715e5f9cb3e4e212579f62bd41535eb272ba57692f7858a71ee9f629f418aa73d8a718275abc4b857bacc6cf6583da72cf51a341c49c889a987d97b24af84697e92b15385f22b49264318633385f0be3f98e92b1578a4cec9da654610c24f5f252c553927456176715e1748211a71a49297a97c8aa8c274be2b2c56084e97c62b06864fcf77596d3ed3)
(br 88
(k 7 5 12 0x23cd322a6998c2b8d38da6c52e2a939d610a63608a715e63699cc399ee4d8609cceb46d4e33d2e7b13a398976792924ea70e6275293fabc8a9ee8f65839abc41e4a7f6992c274f618249cf67353836a4a7b0633f9cd2e16c619fc7b8fe0b67d389ec9685b0fecf3acfa6347b24136eb9b8a2a744f936296713fa7b29a1857a345793e5f11b2913d4fa75a7231433d93650e967ba36ff)
(br 80
(k 7 5 10 0x46c8d9fe7d1fe94bd425e127a847c266a1cc8fa5dfe30447a4e7307b93a5cdec309ac6d661f4f624e7a9ec9392747b0c24f093db14e69f0c123e72246cb21209f9bb06373511b39b144e4a3cfcb38d90747c9e7a1ec9f15c61a3c6187f51bfc898eb47847b0c85abc7f91e9f369ce5a99)
(br 96
(k 7 5 10 0x3d47a9fe22cda13b96a5c6989d38a2cdec30b648e5a7f8939cd0a314712124917c1cce2f53da7c1fd5f848539b5ea06d8dce449c8b39cb48488ad7d2f39cf4dec915e1e53e96846d361858b2d7f828caf0e742a7e7a5d04fcde1209b4498dea6d39a643193e5143dc24e92f84f9d693b033d24694d140de9f6284f9244ca267b09399092c2236734fb15fe8d)
(k 8 5 12 0x4b4104da23e4d9ecfac908db0e5a129459cc4fa3e865d08b46cd3398e70cf8aa3c69c6c4feda8dca4fa2649fb0e128d129a394e25aa34c82ea8c91a9d9224f1f07b47c6d864a456676469b416c923fe0e7b4fb148387361849e5a414242376d6290969ca53e2467b13ad304b9ed3a1bc973e896a7612c307b4eb3cd21a6564479234fb4cdb2d4c849eda4fd27ae9f45995fad8a714f6f9388f12e30ef3272ecb5932511b9e92d6191b4fc24b0d1a08f69a6469b0c4b533473fe0e25ac34b8859f424a359f41)))))
(k 8 5 15 0x8f19e739cc398d267bec2bcd31a4da3fd825b036c9d0627469c55233989933e4aeb296939d614240b3ceb8da1211b92a04d2454a0a034b19e4fd27ac91580bec33e8260c6c24f5980bac833d28234c4c9233dbfe022026d12d0e2ff9da35829b24e8a89384fc9cba849433d609151d693cfc12575b24fa9b388978404be7b649862bd9e27a5d4fc9c19e5d85d24494c14d84107b4c93ec19ecd41fd5932444b3e161016489915ec11ec9e7e47c60a6c2091550cf66a578d8710f54d4f6c31063f90738a7cafa0e694e89fc1c8d8a0c9e7ef50cf2084fa9c39d9e6323615ecf73cfe4e54c9f07a9ee4acf3fcf420f272a8557a86713eaca4a46e7f2767a7467846d9e6725e1641c2bc8d99d9f279f9f502b3))))
(br 88
(br 138
(br 127
(k 6 5 8 0x1eb0312947e07430cb41bbc1336ebec4fcbb3d4fb4c19d0690903948ef05753ce2fb286f507f19c8d9ccf67e9b)
(br 141
(k 8 5 12 0x14d5253d1ea534478639ed649f992f5a4bec618a76487da9cafa389f30e9b2b24e3265259e9214d3d4fec39294f23c7aa7e070b0af5269e29b4f9280c6174499fd6482fb9e87b14f929478fa9c1065d47e7a9f818a79fc8f91f3f98c1cc4f4ba6384abc39c7f0feaf3981fd5e73b594916d029f95b4c0f56e9955e194a68679994d3698c3ecb60c66541abc20cba16d029f69bbc3f8af0f67fa387f648c927c6e836b4cf67f818339b40af2d8fe7d60c8dde9b)
(br 148
(k 8 5 12 0x33c425d63ec60b3d2e7b10995903478fb21245df68f57b2c65884bd60621257bec6095eb3d36568d083a0484a3e7e41c1767efb45c7da56cb5787d3d492c26067f1074ad2e7587ac5e0641c65c5d2b57c2c7d884a3c91d9c53b25ea0af89b744f9f664c1c27e59d5ecb6ebd643270fb0fe1fd5f2b246424ff032592f4b5929b0578afa7b75f692892c0d36325030f73f27e4fe069b1f650d473990251642af8384fb7418c5d3685d6e9097d9fc84a3656d3)
(k 8 5 12 0x9761c1c53559959ba3be83031823053e2764ee16c15793f0ce22759a4a9c1f67e9f3d9030c69f94d95a5d863741767a1c4a76e90457c1da63bc83877d06073f0e2748e997a4a3be7a494fa0fec346c2492925a590b41abd1e1868d29a50457c9ca0a35eb0b10b57a4a39d0223e8f0709f13f6720e5f9384dc1c92c2d5e13d73c1da7210ac9764a29c2ec949ea7c3dc7da70311f9984fd2e4e4f44da361232d5e424b2d249b2ca9f063848ac9764aaf69cace745))))
(br 122
(br 144
(k 7 5 10 0x10912e33d1f031094b8cf81ca427f2b61a0e1292ebeccb578659294eb3e067f20641c8fc0c83a064b26e8387f81d7e8e40c8da7ec19190325c4ba7ec12069fd7dfe9b2061ad9e2073d4d9032bccf65bbc4e98232e0e29c83b7481b3e52274c1182dd4268e197370af33e7b2909fb067a2133f4ed964727)
(k 8 5 14 0x4fd23a0c1cacc2c3d861a3c39abe162bcfb938ff49cbe50c5c938b1a3c579decf28277a5e164ad3f0e664c9c4b6163264f49838ac93fa091b21d921fe467b13a9709f90c9d48cc9a0b3e072507494ba2a744bd934d1932da9857bbe7a0f6c346881d3427e7b8193d5349ea9b374bb264a29ac929613741bbe7ac18d88d08da6cdc92a6f439192d4f428f1b9ed942066e45e374d1025349bcf6ce3db2c1fc7b5383067b1b4d89b4bb264f0912e3ac3fdbc75a1297a39331235b4e309a1827ccf4bcce164cc8d9d630e970b0eb4795e15eddb38a764c9e2e11752d1e64bac7f865c9e7e42e9627e467b21247e9a42d869723e48e4e2829d85b3e0729))
(k 8 5 13 0x123206159818af15e8f93d36172b246536169b24e41e9234d279e90b097a0a34858c154e4e7b958af1067f93d27b2113f2b39b4c9e93795c9cbe0d395c1c41c9990d2c4ae169713f5044cd94b289da09765727508071b4b0e569710b659a648cd327ec981ca464826d2e3fcac8383fcad2ec9a3825b2b64a5d0702ea5d922b72b0f61a52ec9a3a76a615f2748e3625e3267e91d0cd309d38c0e536512365877cdcb58ef9b9922f9e8c940c32d935315ed3838ef1df4748c77a42c94dd364b09)))
(br 100
(br 128
(k 8 5 14 0x1eb150f64d447dd634e0f7d92a741b49b9a8a0a42ff8a8671e47b1074ba3c99a7e811a63ae8a3ac9baca764b5d24e4fe3626c304b341c6dde0ef45ccc59c6c59a37278b8b88fb9fc9c99a42d32342162eff05d9f85d2343f87aa35468311a53b4e2f1b8a8699667a927b091b7789911669a4ee71027d908d30b39392eefac91b16727236efa0974778ef7a90919e59c6d321e4fb6512726f5984cd64b3d0f68590b1074790930dfed3a58a314ed3494a2a4b5309b7f99e8b3990709ba99cc8587d4d9bc894b8504bf275993d3d459d2c1be3624654e36c14d9cc8d899598609331b2372f4dc9c3e88919f25a591f9387113b1f4388f893cbce69b46a5ddf2d)
(br 138
(k 8 5 13 0x7a96646e561eb499e8c511b8bcf6821a61ea849eccf518ec4792eeb292225ea112d353c5c28d437a84f4f544a8e2f4146a0447e064a6564ac71286959cc50c319762ead1469ca2eff127a68a34b6731b7a851caca78ad8b9cc40889caca5ab68b2915a96a8a2b52d7ac6e9224e7f256d31f63ed2f959cc9ca128d13908d3fc5df62348ba0e131b9eb04698410833b5c67a174fb216439043786f3ca3d5a29a56d26521a48f9f6d30fb9f84169cf5ff21)
(br 122
(k 8 5 11 0x29f23018e9b099b89fa4e7b8dc94a69a61467b1a6a1a968d2d846b4d872920612f93a5e12ef24a3ac5392710739ccd1f2d848c314e51c9e53170fa4e60e41c8b9273ec0e8225cb345c59c0c3fa2e33e072714629e06d311b0b9483aec32912e45ec3411272f9278b897c9dde1ec8186793acc38a5cfa1ec3da9c3f9de9746d341d68d49e2e24e9777933117a6c9e833d84a043be6e0f6ad9591b5bc979f822c7b2cab43fa464de4e5bc9f8d39196f93a06c34da08ef25e2965777c6c3da6f279e90b24683a172b24e85c5c2ce931b1468b94b2571b9cbfe5ac1)
(k 8 5 10 0x25625327a5a2671484a68899748d25644cf6596084bbfc5665623489a5dde7338d84568ef4b82cc9777d948209b3bd2e1ee4e9d22649c51a362e08b37d7e5650493d944da35de7360cf410746c5e962345f93b1475a063be5a34e5252d2db28af95a4dda646e4f0313659bbe9a10781d342ce9aef40829b038d8971073f82e9fc967b47964939271a68fa68739fc8f04da1d3a694b9049a927061d864f5f26654cff07a6a064325))))
(br 76
(br 154
(k 8 5 14 0x15d29691bfe5b2119e33d1e23d3d15e15ed33293623ed302cd171747e060ff5d93cdc8bbfc82ddac8479619f92144ce60b344c4e9642cb393cb44f91e8988953e3e2bc458d357a2427caf93d3e2edda2c0460846c958a18da7cbac19e8cb195010fe7da027b236809019baccad92889ad22272b50b0491929202c10ad9098211f1380cfd162022bc94d4cda4a6b6c112950c8ceb39d2c2527b09f9ba534f1832b50c9e5b09)
(br 148
(k 7 5 12 0x3fc83d0cd34942e8839cd4226cc1182af13d69c5c85a2e4f5f74b22f27968811072ea864b090fe1ff079c92120e6ecce862061648448e422b4e21ba46d2e2e1fc75a3e07430afa0c2c758dd3988bb755e3fc9d961f7214cc2b48da0c0c48e424f475c8e072724e22e5681c2d9e13edd20e1cd0b6ea849e9bb41246848919b41f77da1a4ead4b60f2108f0de4f9c55a11a7b1426d9ec0da6f5)
(k 8 5 13 0xff1a7072b52508bcf5ba1278d94f49e2edd4b68b0122e09f8d975822430722e4f642ff242958af47846a46797f89e9cec115b21b79cc83c9e5b0925a6992d838d3818d31842f91780a34f22b4c1202dd10369c8cc633c939748bb7434cad48cc11a6dd318cf19ead3c9ce6e167011a6dd4088d34c469212bda707085cb62edd15a15b2183839c9e16cf47917045bbe3e11665bbe2f2d27a568cb27b037793d073449430769c85fef5)))
(br 70
(k 8 5 12 0x304c318244d6740d243fec269040889a7b1b73c54618e738a2d830911533d1244caa22d3d84c049592b83867c2d1e187177f92b1fec3186818493d2248d8fb4506799761478698d39ec0c65c5dfef511377a2e227098d9090e6c57fb0430e1240d13448ff216c328b03838a1a7e42ddecf27a8f8a38bb0dea818a85f2367ab4c8a88d91b9ec56062c63dbd481a17071ea3fa262ec3077cb68a27b037a945116f59cb3e03411867d9130e2695688118220451d9d8a1cec1749f4a4d146099e305d3038396d41ca187b629f4898698d3b3db4b3d858a8113e41d8a20f13a48378af739cc5195e813eb065631456cb48104f65673629020af550aee709b9cece4b60ec538b06124ac69946c312d61a5c50d5a42eda51e56cf19e50e9630e2e71286758711ec84a5d861ed0b2465368250cff0367a05eb29)
(k 8 5 11 0x315072162be0ecf057c2d9e3150ba6893b3c4ad5e60c2c4fb160e7d0e28984fb04286c14f9743ad3f17839590a3608736999e5d95b7420ec392c241c5ba42515213431d62fa672b40cba1fc3ece23751f0b08783851cadbad36187b41c2752f030dd8a941819fc9089d27b2381c9c4ce56818af40c95dc4bb0b67bd4a48fb46d29236c31f749958e730c34c432ce3f4118a699e84a656c11461f72995b4c2093b3ee7e2c25852b33d1636cf113b0816ced82c36e8eb4fcb0b4c9e89ed6d869d1274fd9e0bad30e20fe5d69b0c4ee7ecf20b740de9fb4ca791f2487b4eec225f6138b3c6991320775133a19c512c36ed16024f429c7f9eb4c28c404fe97087159e87b2027f1672b4eb0e1335)))))))))
(br 87
(br 98
(br 82
(k 8 5 11 0x7d8c195c140fe617d9133ed394586741c44224ce45c186731514f0512b829f4418fb2373d8abf5a62343ecf47dc447dbf40df259c91f49d0605b95bf52794c1596810ea3483bc2c41c1420cd2e78a8d31f23e5a649c73c5c5f3d1261031569cad4e39c272dd8b8778dc0473818cb72b82a04fa39c42c92c14b1899cae168dc54c6d321642da622dce1ce85a3749828e788832eb30b222dd39e2e1079ec9469c9c6ec5c95933495a653dcf15065c5dbb457c96cc28f)
(br 79
(br 141
(k 7 5 14 0x4243e83ea0c84c8e2f150838b81f4ba38936306568d7d87d205fa14260bed2384ca47db849882ea844f4bb417d838b841425d3ee7a8d84cd428e2e1412e9fc15d124aca6a6715b382cca456cb73f9ea35f63ec2a9249b73c449289f9fdf61748914684b065705)
(k 8 5 13 0x46bec7d9ce5d111969ce39c4dcd439df32b37911223231239ebe491a9a236172b7db046ea2270848df32b07d8a8f983b9d1a7113628cbe137090e2fb6087f508710eecb182508934469a454e2fb093389f5ba4b49588d8bd2c95a4c9b378494de12646ccdf71110637a84a3246968de1f349285f6c11a64acfa234e11f23b83bbe64e83dadf67139ca40b6dd38824cde691760a1bce770a740ba7d275f20ba7d88845dcef97e845d0793ca5010e71ce2dd167b110e2185c2184fa41c379f6c194c551a4546f509070e230c94a99153046f94bec378419549d7c9f60a81))
(br 73
(k 8 5 14 0x94c1444e4a3062e4ac9ec5e66f9222227117792520f011677d8469bb2995c46661f255e57117e9cc889de5047cb4c3edf33d2262e304829a6f90817cd1657271820f62220e714685d0f2a74086f082671f68387ca9cfb1baabc4483a36567114b20e8d2967995b047d8fb3389f99c53d4baa9c6564d95c415fa1e48d5385d0ba730f938c14fa819481e4e72b0820f457a791727aeb7c9de11af920446a4f11959f51f1512b3989595ca794895a16889cc4e91195c9c4d925959172222daf946cae5208f1cdf32b53846cac41d1b2945c55ce0f98391a73216408aac1c83c9ce72926a8087184a75f6e1)
(k 7 5 10 0x713048bcc47d936267471031783ca5010711027d94c148ba9627b17999131071793839cac284c1a6937290e260895b04fb458abe47d91798842e56fb4d8c112b8a92b999cc989371b45c44919278ba124ad330579fc6c5bdf61ce66e722f23889094045186140c5c8b9361747ca567345b9e2ae1))))
(br 101
(br 130
(br 144
(k 8 5 11 0x50a9ced0a77a8832864a9d11f6085b24f07305020ba830d31986d9296d3a9f06d3c875c94304eb48eba96cac25673ac8399f64f0750a64319da494e629cfb1da736e83ed1d2307d48e4f07508dd11e929074c9cc48e126983fa9dba63328a4c2476bd41bb2794bed251f23ec7cb614249df707182f51ea7c89d83c948389d9289b76c7d06b108b6e8a17d8f547dda16c6334c85d147a91f494aaed409250b614e6397b4c2d8832a858cad2531c9c3b9f60db2595c2d1ea5)
(k 8 5 15 0x7e85b4ba04948831d53a28453a054a0f48b4c91f22aa127292894c26464965e1fe4e3b5278fa0448df65064a28325768e29d4fcd44f8979ef0b48e723ee2a3069620e3ec4c2172d25ac14c963293991342c8586d9ea9485ac51e28b3d11b1314b92a3ef727a4f5621631348e8b092128994f8fbf502f908b3051a0c6a71427d4082d85b50a042da753e29c304c68b0770c6285fb253e94e8101f9f4b614e8d8883096d428f5292d1b4478185028d23ed34d852e47430ee8113991a747ca3cb65047ca046ec44e67d1156991e34c9187169ca53652c40b4ce6a71f291874a05a709588458779c98c919234d696570771397c98e7a811a68f135376963e5a6734c834e7a7b87d1369f848a57e88d3f4919ee23f497ea968a8108b6790b4c909454550cfae873abc2cfd508b31430b29e4c90b7b8ab99dfa8152ca4df2b))
(br 110
(k 8 5 15 0xf9099a8327589f3211a629453b4c50a365205d94ac44c85ad239496d627114e8d7aa0e1cc29d2158b4df20bb272747c942a57ec5c1fc93c5c5856321768a0a43357c89d1f2a57ec4c1c4a19486f2668b8a193bed3e45c83893bec7d92ca089fd0d597d976421cc1ccaeacbec93c8e2f291f63ee4e8ba3d6315030cb54a2649a8aa16dfaa534830a951a0fb3f8fb45d07430838bc9d624852324733243272b87da648b9f6b139899c5c9e93f8bd0c20e2a16e4327075328fb3ba951f11)
(br 105
(k 7 5 12 0x94a644b43c893d0653214c87d12141ca54a1e5298488114a4bcea3864b2b25af985bd42254e25a9d45c23e929291fad88f988a54e44c6bb2db0c8616224eb24e8f1332984bb4204f9859390899ca7c385060f9534fb13e7b3940a962efd1620de48506a51f6b116273948ed0612d853a846131a951f15)
(k 8 5 13 0x9d0fd60a3476a7c42e424550b2351ea510b47822d1ea57e8e953c90cf43f906296de399134b8b18ad8445d629d0ef3a4ca24f139ea0f2976a848491a2943bdda81083a7ddaa10cf2b8194a752c45da1c31722e93c1dea8d94870c1c58c253b23067c853242d112164fc26524e867a0f250ef85877c5e5a42d3388827e798bb850b90d4c77a2683853a962f2976846a041fcf2162732768213345079a4ca64f210f2204408af294f9621bc7cac449cb69f3fc24979292532f7cc2c2834b9a83784ed04ca294f34b1029f9c6420834f9320f29960d1441ca64f177a8a1274938a59496c1832993a22ef04fca58227d0b2172952a7f177e88d27c8591aa526a9f84c55ac14f921495551ea8b85b1df0b1072125a3d4a20c45e9e8f04f9fd0645d1af558ca62afb))))
(br 96
(br 141
(k 8 5 13 0x1bc7d99e75084ca4aac45169187526c8b7da3439e2e1fdf642c1be6627b9cfb4583f2770b418918a49fdf6a340a94859069193526b234c896ac420d632710619642e17dbd44c92f0de992964e11a990fb2b08d54d324fc5c3867a7a93d504a0a7dde096990fe9f95dbc4693e234a4ca502528812fa94a65362349fa7d072714a23440a6c8b9bd3f157d9092b6234a5a68a522a89a4bec4684693289988730fa8308d8aa2e7aef11a554a58acadcefd24645c3289edbce7297e9175b4aacc47d8883786fa0a6a1666f13659ca44d87db19674193bf50113b12359d56624e495c4cfb114c87a87ac5c7d77a0c25b2b486229b58b742469b3f5322968b23e6f0de4fe3e9f9a9012831f9089f132a126c4d9fa3f54a39c3f9bc37b3d1a8b1099abac5288b73873588acd053e51c8b7487da7cb17acb65705)
(br 148
(br 110
(k 8 5 11 0x3ec830c2124fe8b26211629d3641828f727a98c9dfa9907f2236d05b88bbd214dac4888de3ad3227c7ea654645c38bec7d97c7ea6a4d6433b4988994d8ba347ea6516484185f619491c9e6311038bec50df72158c553657121829353f4ea0fe297158bbec49893a59fa26b15446672b468fd44426e566f0934ae0a0bf333bc49c5d1a49cef20e5f3abed3e444889238a8eb4314e0934dbece32122248e2a93c5d6249c9ac1493a2efd08b1f6fd8bd8d3273)
(k 8 5 12 0x2360e23546fb051907317da5a6519e27ce61cc1ce5689a364607145a34498930f28b4695dce24ca5026df25725693848573a9c4468e68bcc5f6ad27a22f0b8f89f276ef13224d0242d4139cadce49d3d2ce2cf159fcac938b60eea324c20cee8114fb19ce93177dbf491a4e454a5033a867395c251a1414c94f44d167dbe47e822edf4327efd958a7a2e6a5b13e1fa1f29b939e47ea2d32b39e84facc73cadd305))
(k 8 5 12 0x2568d1553a9174451afb13e2124d5889f0a74aed6b19687d12d85830a7c9a27c485327d3cbe485a2e90b85f6f513e45d0b13d8ba2b2b7384c9c32711346bbc4c967708aa93146d04e149cadf6fd06f22dfa0de9f80a8245c8bbf41bd137e86180cd532242f514145e0f1558b743d61611a994d8a5d3c4f5f62034f85c9c49e7b130fb1f6a79ec8df22032d20e58b76421bcfd242dd24649a121343a9e4de9f1bab10c64f4de7e9233d5ba99212919131bcfb2d87d97c8b505ba8d95c143e87d45c8b8fae70fa3e51afb51907424a68ca3cbedea14a97c5c84cac3ec555f32b9eb9dfa29c53bd429c3d54f2742493de5f224e5f14e49ef2f90a7a1a270995cf60a0e63e87d41c849589b7dbf441895c251a7a8b3167131fb1f9ec16a681)))
(k 8 5 12 0x42c8590b7eb9c41616a10d24861642d021a513445ba0df111da7f06f4cb9d5a1fc89984204e31520a44c45cae2b3520f2728282896a94818ac2d43291ea76a261bc3f92537a6e0a20c3f5ce1743e9c438d2e0a6f85a74859da29c4594ea50ed27c9cd062a1174b858a793a841a4a12e81da74e26f8285290545d2c4c4994dc8c4d927a4a6a416a62b47ea66826f6ec6c06522a8d7dbd43689d4b881102f946c1488a4648cfa12188921a1ca51b7db741950b7d88dc45ba994d8dd1ba7d0f585bec3d492c1616671ea3d4dd3388aca50b7dc8506b1))))
(br 89
(br 141
(br 100
(br 118
(k 6 5 10 0x22c90a127f03fcf612e109093d70a2e12ef42c9793f928778ff5385ce49c8ad9890970a171520a0fea11436584a4a264b2cfcf79888114291c25ea01ecff6f23c25de1fc409bc928d61685)
(br 138
(k 7 5 11 0xad33d1320b1f22e47d1731097b0d179592f8f889a5e4798b749f842a84489426d8494719e821870544a473d10a20c3753d589fe2e105a78579ea0ca7d2d8612b1eb493da8c91a2e7f53845d068508598909085509b65620e2e52ca0cf6927f37c9c45c97a6c45a928bd3dba45c8b5683fd3c3fd25ea19ead92c2c22cc37a8979753f08b3da967ae1)
(br 122
(k 8 5 12 0x4d4ae30c84cf480b850e28c3d8ae20d632715a22e02e12fcfc848424be7b26e4e52dc226e172f1162026eaa6207053ec9c19e4f0b385071f0792b87b9390342440a14ce0ae428871ee133d45bbc6182ec0c2eb0cae2144383d2bd2ea62125745c56b85461ba3e95c8487b3682e9f4af05938b14ac1ed4e61cd449d693be4a8bc0420e4e22f4fa5c267a7f15a4145d9e90b26a425de7f2792f42e720bac3819050daeb2ca285090ca838293ba59fe4e24f05262dd24ea1127829016ea050a6f)
(k 8 5 13 0x1c28b206991465723e18691389312449b0d248a534f14e3e9411ecb393d164908b48995de136570ae486175513690cd6061a4348fa4942d0a0cf6542c41a5a50467caeab139393f2829fa2e7f25e504a0a7f3d93a6e02dd2561222227b8490930c619fcda859e8c30e34b9686f28a4bccea7272c36e83283ec24f65f053cf64da44fa47d326705740848c554ca8cf6a721219433ac4ae15ca72029bb0cda7f12b75837582834292b374284aa3e95c32a0cfe6f93861c049ca6c26d86a7b761705))))
(br 103
(k 8 5 12 0x813a429ccea5045c2cce4d493c0c6d4e9bc3289c99e4614b5062b3d07f8acb4918de67090d652d32c2c519223e83d99c8229c294fe3b0de7b36c9e0a4dc3f92342c14ef76a844c832a450e11cf61fa8513213b357693dee2b4409329b07d264eda59ed46149265464f66a29e4fe7b1177c8cce0fd524774f26c808f64447d4066ec326e2b5de4166aed3f83aa741ed3a671da3c8a53085299476ab49b3a840941829da41509fcde0bb353b42527f32a9440532262655287c132a50ea4c46152924ca10b8290543370fe2a867528ed0db054e9bd16dd)
(br 97
(k 8 5 11 0x85a2c84a168514a768769177ac2c7bbf5172d088bf49952842a1c4f96c2fa2d421129f29e56cca4f26e9fa2c588b14286524490a029d26e7aa4280b04ba7f4183f5163f8711ea7f3ab040eac13f9392168fc0d2d45994809359e850a025d20e4e9d37c143d9112943ac7cde49c37c7c60a6cb647c3f5063f67e5f0e27e898c0e1642c718f9bd1608590c440ca6f949d416cf5a4a049a8713790b2172d7690140a749b84d95c754b488c5e4e253172223d4ba8385ac44456244488ac4ca5247e8b132917a7d2c6f3da94fedd)
(k 8 5 11 0x25a5045191696cd5fa991361ea2d9fd3ba785b22a938194ba83859fe2e45c3f8f72753824ea5cc61735404458a3408de1f48ba093d4bd1705f4188b37decf79abf42ab4f0df2b22e7ea6b3d1de53c8b37a6e6226c81bf4fb114cb74418759be121045f28481538a75881b4834393c4288550880c8d2d3f4f29f14627e5640d012a8284da5198e6a22c22e6add8590313f4b2232d7e97c7aa3e2572714f6e93dd6206fd2069b459bd3305))))
(br 78
(br 103
(k 8 5 11 0x37c9d0b0ea58a0f2320eed0206070b7eb9c378f961883215da2047d0aa3e9bc45bde160fab13f43786f988e790a3ef981b74918cb17d262425d619213f420dfa3f5db3f0be4d91f41e56071959ed4f275192330c90bb433891c1cfe2170741c95ee1eb391ea20d0b8fd04175213fb0c19cf6a71261c4f628c498e2672167f5092742d072581881c7c34c8490892c867e42e06e705d8190b73881c8526a120d161c49b1d2ac8ab4d0e27d0339543a9fd420832a99d024ac8fa565738c0cdf05)
(br 97
(k 8 5 11 0x1749b0717cbf48596238bb4859134ae120ba76bdc16d962e8751bce29796a844252e81b9c6590212e1644e7e1f2fd0df0b1f3012624a5028087b0f73d4d4389bc2ba05f27f9389ec5d011eb21242b111713d4fa731f13f21af91747c8f8fd27ca1939c4aef981b7412b3fcd50b9b8fd2430b9787b11f738d25f0d21fa75608e21c4a2bf4ba979f9074fc4bc7c50d074864aed1361b50b9288305b4bd8d458fcd5ee47c1c4f78f97c508719b8898f9bc304a2d7e3f3d8183aa5c3f816cfe393a85b0e29734cd41553e1c44fa0d2e4052116c4f4829f0823aa0cfe5d0ba85936087073885d0fa47cb75f0892e9b6060721f571af9c496b044d87cd1513013f9be4f05)
(k 7 5 10 0x1271037e88b82cfc8593d81a4e6f38441d2e3762e5385b25c11501828dd4044096e0637449d4f0575954de9f22e374fab1020d0aed3f8fd1237a9f496bb45383ec2e5276b7412f21758fd8183fa0440a9c9092191897409f64f054f8494fa7f0fe12791857499fcfa3bc7f76a84227393d4fa2164f76b7562cb)))
(br 64
(br 75
(k 7 5 10 0x1047d0de2dc24918657eb844a494cfdba10485a12ed9b86ed0d62c320e8494923e5b7e86f29e0a1f4a721642c2dcd5298aa2226cfac36eb0419d961070924e65a9e7a0de2dcac9b3e89eb0c505de7d0cb2e884a16ef26cfb297a8609966f1ea8087f405298ab0c1be4e77996a76e88f92f85bac3862b3f1d6486267092185bdc252e183c25dac9)
(br 63
(k 8 5 12 0xe113ea701bd3d20cde12ed107455dacf04267b0314f274f909588fd0f745542ed6787e9bd83052069390322f277a98645c42c252914b3ae7e20327539865d093bdd4e84c167a42cf721292c1d371871576b2445d4e61911216f7186a51fa88b04c21da47e8232523a4c15110ca42d3d3d461cfe921dacf20c850a3241be0a80c7c82c8c618c352c845187ea9d964450b14b0161cde0627e82c848bcac1c5923053f2bdf4325da75ca62a32464b043ae7e214de3242934b7a954611bd8317115a4949588630d69f658959ec82b2d92a7182a48f942c60cae2e2947980b0e4edd)
(k 8 5 15 0x13e37a149e935223570634c890c15114a53f276eb040872ea44852f88fa14dec902aa9e0a242a76e8c11dac914e76b7522414dd08735d4c0937c93f279e82f995da13f276e9fb371ba3b59221d9e4742bdc26d863f4f639cdd07d6097d220dec90de305ba7ecdd0a0716ea7c388dec920a45dbac17588530c829bac10dd60a7dee5b2061843748e29d4b036787b8f67d29d1507799ef53e8a76ec0d9254c1deed58b2c4c8eb1bc82a6482cddba4dc9bbdddac9428eb0839394f050de24cef73bf488890c2d0a2766f29e4e3f490831c9d33057b84c8fd5399606dd6099c0c2fd35880a4edd1037e88abf676e7338674ac3e882c0e527b5080f6676ebbc184829ea7b2aa7d821dae11da3d455938f753c7c4d833c9dea374b1c9d4e22b3576b3d92a3)))
(br 148
(br 50
(br 75
(k 5 5 7 0x1faa11417eb048294eb105b3a8de1db07388dd5893d23e9ebf49793f47cb141b7582c3)
(br 63
(k 8 5 11 0x6f04149bb4c11ea4ad07455dacf29616309819112124c64e40d4142d16ad8a86f24f097a8f72463860e4f24261c55dac90ed6785d1bcc35290924f390da12335278c393cf4484c39a915a1bb5920de424f73d1ee939d2c360893b2464b0d63050c214b7bbb59e2166130d4a2631121688853c84f24122220ac39382ac1511279318a9c59223e85a9e4f29c98c441be63150ea06f82dbc419d64ec36092724f1524e444c2c113124ec936a9c3d90b648c141b0d62dd)
(br 69
(k 8 5 12 0x61c24ef1864d465bbdda1deed1dea58acb44c4f536870d2c42e230325e1bd3685c555a0ef1c277d2e124f038ab6131576b242230314f9aa171564b9c22ac97684cbb4738f7679b66a3b46f1ee8ab3d3640cf7206cf4b6170520a4c67e196998f9156784c98461cfc6193ccfa18cf27e9cc443799f154d9134fdde454a78c2c119ef785b743b4f647d3225f4b20c7b1bd4a295051de37a859642d1f10e3a8e147e06c3073cc60611f27cfc85d2e9e996082ea4485b759efd)
(k 8 5 11 0x49d9f0509ccd5dac908310eed64bac4d83099d0e4f4fd41c0c30c424da26cce999e828533057e94513585bf43d8f2a76e8c923e1371f9ec141331f82843b85cefd8189929c97899369bc8894e4c419c83054cb75d6c107b1767a0f6a11cf317e90513f49e63116e8ed0751ba5f9f8e78fcd456a2e28450c143060a88b753223ea59ed4f27648445ba7ea641faed52a0c6e9fa3f60605d8acb42a94b93b254e1c467769ed9ea3))))
(br 100
(k 8 5 13 0xeb12b3f8a7cadee1167d20e919f92b9a92585c14389224ae6a48e0eed0a3509d6f50fa1f461c1c6ea6e0a28c7f21209a249fcfa5b20f2352deb2726a48c3b5c32b8485b38441c2dee2c46f0a7c265735116445bb0b759111c32b12b6ebdc889659a8f585bae72083050a37695b0924648e127f3bc28c388459667aed84b846e9eb0ba5875cc44d9f41fe6e1f53641c48cd67b0513d3ea4629cb18283e9fe161f4ad28e12f59393c4462e4449b38656384a4a621eaed70d2c3f89170935256e19f9d54645ca72aa4d95a1be0e52dea7f938b128d272169392b4dcbc444de444912230b24eb13fd3dd71526a19f0b14392a3e9b3e83788fb84ef45877b3c4dc9cfa28c939273f9f64650ca1b84efa5d35eb03)
(k 8 5 13 0xf703a9f5274f92770a84508f749cf56eac41fc4cc0d428b0dd3f83dbdc3dc4c9c33f2f8de8b50b0c3b48aa8dba3bc24e836e9fd6212b8a932a31161330b20eed30bdc1ea99518b13fc9c9f935ae87f9e87d1b495c8deb0350b3c45898cdc45d354ccf48ba7609e415191181b9dfa12222c9b96ba43c83dc9d421fa7906f3686f264bb61278cb196fd26e073d8283de169927650d0b7583bceb5959e4f1105b4fe6f0527e28e4e49cce22ddf152220ab35828f72226120cf41bcea58ab42227d2d8445d66f4ca6dbac1)))
(br 126
(k 6 5 12 0x9712722d42930a76e81be06f945a9412798a7b030bea32068b23e11731508a7cc5bb3511f5185f24e5721e07110e14c4888e1a0a6367819bd32c11327387bc2c73c454acf)
(br 118
(k 7 5 12 0x13909e324cf38c14485170fea165c246483266a870ba83a58a1308a132442d924f222cf45889b3c65a126124b4b20a6190564ce4fe3744860a30e1285a8444e42297352433d84b250af720a9a890ac4fe2167f21244c90c266a8593c8291390825cd44dcf6128564bac2172d4249fac58697)
(k 8 5 12 0x33c81a4227e4cc0c3cc9e221c4a31c249cae7f22270cd612c912724f0b45c506068bc84a0a2f3d0a5a65ee1fe4e116f78592139e073514b61a2f2d7c85294f4feea29643030a53f8529fccf2727e27ec1117619fca0bbe073d196518c34b83a9ac61c2e4f2d88b7422c91265d25864a257130a53f8ae304df279c8a9cac4c87f588f767c964219ceb06f60c0c1826f9c9b48892b84a7e306076d2969f9112226d84cd40fec3528cf10937a14528da7f50861a7e84a14849fd6218c2b89b8f8be9923e6f60c9e7a30451682f7135919418fc0c91a87390c10db433f911214529fd4e4f426d82854c89b0fe73b04df2703cc9c529fd4e136c9139aea9517216e8a514eb11164e493c44b13f8584ba750da6f2c52ec302c64ec33f85d458a551b3c8f84c9be4e06f3f9632774b065b05)))))))
(br 88
(br 75
(br 97
(br 150
(k 8 5 14 0x27ef51eb1509ecddbb1107ac953a49d1f071ea478c641c39a3d293bc2c20b2920a9d4d89d85c7c3b91f7a9071bb11388415fe771f707698349ec711051d4d2608f738bfd3623c4798c9b25242533479de17210be26cfe2c35f26f3324efb0afcce16468a0db482c9c7aa34ea21676dec516f73f0a1a2af52e8f54142ebe4c34b3f92ca196d51e962bea5c14ed939ed1e10923cbe11e5f648ba7f2123b67e33e26424ed7d9ed3a39c24a82c2e4f371da12ed631dbc8a915486964251593882a2a4542793e3ede8f20a2f905a2c7ce61ea2874b829d5ff2b)
(k 8 5 14 0x274274f6dd1da3062a1824eb760e1c4e17ac84234ed3d83a8ff3db758214144c93c2e4aed216f54e9251ba3768b1569cac7a90b34dba3d60627edd04fdda853189b3fcac445bb039b8fb1157db74ed1dae112b76c251e1ba75242d37f9133d4768cf7ac849085b375eb034e840e16f520e3062a071a6be4389831118315938712f6c1858f913f949ff1569b7424f254e915698e11fed32269d90bb44b591a623c1372584a7447a960a45442a2a41e7b0924a99a75ea47c89c9cd36e91111e47d3b052163062213b0b7accc4e9fe69869cbd113fce61054ec95eb090d321269a0a8d3768a26669a9a8d13f60b7653159588f0fb50bd44ae12257254ec14478e722b2f107a2dec24f2b3fa3e736090520b390591f65f959cd3a13f94c550569b764343))
(br 103
(k 8 5 11 0xf5081081a1996163ac96c2dea830c18a8f76e877223211f2c196a6c4142ec2dea0ea8a8e6ad4dc9445481b75053d8811f2455ea4ad03829ed82136f908d3fe567b96a9c7a8ef1deff8a84ae8e1ddff159987aa0d334e87fc54106dd888aabfc5555a9e93194d662aef06d888ff8a8888f582c846e9ff154187fc54f7439f87fc543052b88ccc294f5908f53d8f544d1a3fd631fe2532188ccd37431372e8ad908f50e61cd829b99c2e5afb)
(br 96
(k 8 5 11 0x83204ff6991f09640bbc6e9deff4dc5440885cdc8fbfc205bb151f32d4dbd48290515a2066ef54d8959ccff26c9592b0c64d9ec142b5362049b9bbd4c30909b9982589b9bc247fa13217a92120e0a244810d33bd5a3bc39ce440a6dbb5913f27d5a4fe461ec8177d0c6e89b99a42ff8a8dd5244d9064bcd331890cbc3d61688a7ce7370ea42c849fcf648d3e9d133888d390bfe5afb0c620a6ecacfb40890bec0fe63828f92062b2b3987f0636ea05362567f20a6e8f522adda4a043fa56778adba895c569329256454dd778dd7b91181bfcf6a7)
(k 7 5 11 0x2527f12b9ec143fce64e87f07f39c955a1cc7aa34318319ce623d38a6c7f8594ea1227509778409fe4d90937262ff1026320b3f13790bbc8281fcc6eb40898c2c5698c8adbc1fcbce72b69bb49582b49697cace60cf030c673212814d87f23cf712756937211057f8136be8f938469ff4311f278488f8e30549def2b047acb4b84bbc3987abbd437fc0cf6a7))))
(br 105
(br 138
(k 8 5 14 0x3bd0929c6ea048b8375de612433b4dbfc484932529b2bea7978a78f92b07aad216205f653b753e26329263031262b6430709f8b849ca5036ed25fe7313d7c95a45c32887524e62848761a9c82a7e3630c1ec8365a7c618ed3ed3f3f7fa1461842b2cfa13d9598d5a48c61c7dba45c64a9c6eb0d020817db7441c28e8183b75f69b1315262ea703ad1d215692b1f63ee4b1705d3691a8bd3d4ec915a6e89b4192b2129b83829e574714b95d3ce6cb01de2e816e9173db0e522569b13e46a1229e2f491368315a4c51a28ead4b6563ed4914b2506d35d3e2e27aba8ada4cad36c912526e562c249252812962ec38d876cfc76a7aef2123b49dbee424f43eb05de9b2627d87dcfe7a3746ed25829f11f90b0dfe7f)
(br 130
(k 8 5 13 0x14e29cc304dd74db499486727c539877d9ec7c368c98d8c31929f9867b4ec9427e5e304dd938c325a4a533238386d13f3e89f9ed869d92be4186769ec4fa953627e9b7d84dbee0e29c3067e7713a60a6c3bc7c24df661c1dba30c1ce3e9fa6c4fcfa0f69b61849c1d969d92c84099a7ca4fe46c60a7436c7c1cc49a6582671091d47e4255f49894c8d210e6485ba7525252c96ba374a51866d818266528dcfc486a75f9c9fd360c67f10a18cff1b0f92427faf8f921448b269281125102f942a3e57d2106336c94fe0e263182932f9cd4e4f43ee421b612931024ca132307f7da943b8ed3f85b4eb2d3f2b)
(k 7 5 11 0x1eca6cb43f87f40e466507b26c95a9cfec909f1294860e4a6167f0be1030b0f6408a514a94a42fb53c5cfec37cb7415b314e99227d2b8590b0c38d94aff12627dfe9d908308be186a71429f429341866519723256eb9b87f256c38d98e12ed)))
(br 63
(br 110
(br 97
(k 7 5 12 0x1dc33c88a2b3fa1a6efa30452c14eb212223ee2a3ecda3ac5c3ec479567e3ed2b11f0b26f119686499485a6d3af908acb5364e44dc2e423051122a4dd3114b297ac2e2f1b24e47cf51eb214e877216f522a0e29d909d49f847c853af93e92709d47c2e2f03)
(k 8 5 12 0xf91c41c67e3ea36fb3b44ae5a7b8ef8d8ef12791a960619c328cf2706732c6d36a712620df60f539a0d3245488cdc4dc38ca51b7dc84778da4dc82ca51b7d9253622b49143414f713e7787d9ee2f279491c5662a0fc7b369ce3dc9190546df727319954ec11323ec2228597652994183e65a99132f70fa484cb1b4db3c2b82233793bb53e24f11539231ee990fa9f3a829def054554227e419054547dc2d1eed222a70f5a193e1f67b1159fa7dda4454f7d09bbb49f22aa7959273ee0ea19091f23eb5a648fa9df22224ecfc485ea8f11f8288f9fa6447a9e06cb))
(br 130
(br 129
(k 6 5 11 0x14a7d0daa708d4c84dca48f3e88fa4af97b824a9b41ca47fa3c539b61208f759f53acb07aa0cfa0f5419f53ecf14a4fc6d295922951ac3)
(k 8 5 15 0x30c658839f511648c967cb47690947d4c748c93e8cf4e51b451363254a11f2d67865235833707da6ced24cca41ccf50833e4b0b1379fc25929d196679071da47d4ec9136cfa483db3e4af714b94a2a1f5399393753cf74688d608a1679111370911547936ed64bac1962a3249f0ae9b1829993c6c26d4391853cf6264b515182a713619315a1c26564e49192d8fd243687b6789b2144fe6e6d1869d41c95ee4dc4ea0c4ea7ca70839ebd484a4a294fa1f46d53b244f83ea6e4acf11e4e43da75921ec41a3c3690a274f64251ec99eb0e4ef919e031a9cfa11f094ecad0765867cac76ce4a399267a0eeb1076599e3dd870b0eb14ac333d0646d929ba48106c332d1e7d041b0e7eed142136c932cfa30ccb84a749399e18cc329506256cb0a51cd36839bbdc619394dc6e4a0cb33d06eb0eb4198267c9deb21))
(br 118
(k 7 5 11 0x3bc1b64244e6efb21627e0e2a7271d73748e128a9097787593726e8f3990b29c84bad150ecac8499642a122a8d91b4692d90b0c8d90742e5a13a96c1d1b9291b14f3d1279b91e48d4ea18494d8a84dc6c4c4f62f89b8dc25de8b8c32127ba36a71861f7313da2a425d68f27a8a90922b4361cfe42c9)
(k 8 5 12 0x32c93b9c27536538a7818a74fc4b54f278893711b9fa6c3da363e431d7e4ea784b244d90229c9b8d89b6789b07ccf48dcae4e81936a764841b04468818bc6c57d294b51e3fe06217178db2425b274784da2f278db9d8629c46d9ee7136469216589b136cf8dbec8d8a5d0c92c2445e532722f1b53b255b1514e678815084fa74918f6539944993f6089d32b2c4d89b328a3b85871b7d841cfa77a4c7d8733ea6c9587b07b18e575f84a2ea71294da2e45c8bca44a537093ebac2354e1d7293e8a713649d4e1ed872913626c919ed4e67b1826e527d2bec39f8c326ea708d40cfc14e7d2b48641cf72984c0c779862b44fe932b0faef4dc6d92f5))))
(br 78
(k 8 5 12 0x1fe778dd0838290b266f56e9f4484837b820e161ea7393c85ba095c16432775bb51ecb1ba7d903658ed1f21b6621de42dd3bc76b85069f1ba7d8fb3b5c2484485dae107b485da41c83a16f945dbb2720a12d0504f25c2dbb0347b0c1b4375833d8188286eb04fb033b9074843ee0a206ff6e87fb75963fd923e59e7739925192f947c82b3c33e431b0f93d9213e4ed6ebdc1f5964159230dbb03279211fe76b743d5bac103dc943dc260a4952176b24ce9b)
(br 96
(k 8 5 11 0x53949192ff33c0c3254e11b4d92b93b2445e36fb39ab43289f8589b136838d8770faa7126852128b87d8199c8590346d3633c2fa4c18e7a46e2a4dd2f96a9e4e7364bd49698614f2912ba088761a36064dc64cac2476b39bac90c6dea1f647d329b192a727c53bac538eb8d8eb14e4f9ce4f2b10626536264cf1871f46c0e7b0511b10b49e6226e36eb88847d0e1ed4e558289f1de3bcf731a9c408ef8d8c31f67e30c7d2da6d220879f899484ef948888711f62b037fa6c206ff3d88b9ec948c681939dea73383ec9246dfe9b11b7f85f93a9c9f2168d92f27e4f171fe20d3f031864547ac154e29c46c3f7d9253642c94a9e3e3ec834fc84e6dd)
(k 8 5 13 0xf97ba6c1cd36651ee8304092f33ce6a722a2230341845e665b2aa3c3dc7ca228a9153ec0d1f0b0eb3dcf940cc62042d9037f9f67e9b6eb2c8d9ce10b39a3e0a1f295a9c8dc2c7f89b9f88f1365b8dc0dbac329251e2e3748acac76bde167791541517212f90828d8d24dd0946cc70b618f71ba425f6679ccef53873013e7edd819dc3e9d6399ec48e4a7a87fc44a76e8374cb377c87d3b48da22dd7799d36c909f212eb9b9f61da3fe56a111e23e070b13e4551e1d68313e47a864227c8f81c9e0a3ec26eeb50bd45388f14e7b50841cfaf741c159e24f2108aa85218dbec819f6f511e4861611f091f2f7a1c15860f795884badea7d0415ef2775bb43adea44dda77a4c3b5372171b47b0d9285))))))
(br 86
(br 100
(br 138
(br 69
(k 7 5 13 0x9b1a64dd3c5386f4dcbc9aa2e45d0b9083fc5e228f0fe2791e61535769693b45d6983dd0d0b3c91327efb9084ce573511f4342c85c8447a16798894342c45d3f4ce6249609110c6259b42189f3306d45e5e7338ca43f885226221ec7f609491fce21ec8f4bd1f5391f4bd034da171b1a60e2a746911297311311d94ba19ec11b3147da634c98d2e87418185727a8f9319787d9fd1f3db4e42ff)
(k 8 5 12 0x11b126c10ff4d91ed30d31a72949860ca43db4d1b4d9fc45dfe27a46c451e4a5113e4ac8ea49c844493d60c5cfea311b45cfe33c8bcbcff46ce21fc4c5a6ff90bb40d32c9cc24e410aa2b9c4ff294988d256d325a234d3a29cc1dd0369bfd2e242d325c7c873c6e563fe067f12d4b8d240cf91d4f23e582734d9bc4b8fe1fda62343f9ecf22673513384cbc1268bb064e571272f921a69133066a08f95a07432e9ece649c97b4c34dcf35052d55177dc843992e909273cc4439cfe50ca4a2f273cb04998c19a933a188d4bda628cd323451cbe2e28650d834b819c65225c1c5471711fa1c0dfe44498a236545c0927111f2aa767b5193b3fcd4504de1fe6a11751a34e20dee760b4e36a7))
(br 146
(br 75
(k 7 5 12 0x3dc242e9da5644184c8425b2b4cd4e45c44908539ee8634b84998f9898ed4a60e262713e6061bc4ae664cd4f2d08f99a2e2225e949ec222ef3aa2c89a5e81a4ea7045d347c89b41e9a4190847c85278892b09ba6a22ef38cb43191e11f211c65eeb849cc10e16d353d906429d)
(br 112
(k 6 5 9 0x26c4db4c41c3dc8612212a7939098d9fc44ca73d91152a2c49e220667b24e1223d091372ba4e4224ca58b8a5c243dc6c46cf6733891b23cd2a3)
(k 8 5 12 0x147271d6ed10742cfe41e4ef914634ce67c84d6167b2529acfe130307b0f729398cf8591b7691724f8d7c8f90fe399ec49cf67ca9c938d31cc7cc9e5617e06a38492729c93bb445c4d94f0939be44a67e4fd9e28c84a9e9703989c43ad319a86987b53a3c99c6e9a3bccf42dda1cc378e70308b3fa4e22c7f39a3c77a4e67a16ed08f29e9a26c3da9d3a3e49abac77c0c538f94d93d3f4590326c3db4c4dd27275182bbac3992729d1ef91370b11b28e8e8388f938cb13b279f9ecff0920c8417d1628e6605552a2ca30793f8a352c86061264d9fc84a8e4e3bd3327e51c0e52062a33bc850fe5394727478cf28617e6e1eccfa29170ff3790c0c91bac518fe4b68a0de85137219bc9ce711)))
(br 122
(k 8 5 12 0xfb0d3938cf12e459e65b0b0a329ebe918469c4f30903ab06561fe061976f2674b93867d9e163ac424fea320640dc2a78bcdc08b70a8e2e147178186f1471796bfc538a395897858a30ed51c9e2e45dc28f10b4d61228e2e34c699ce064bc53d3425e670b14e51c5c84aca2874da5c0c4d6128b8ff2174b81cc4e21b49722f2722e29c8ba2ce70314622ce64b91793845c5c34cde42d167381965c3290fb948eb306121f72f0a594b85278b8234ff17818eb0ae399ec214fb3db84379f64ce12c14d92f45d27206d325a45d039192d24f17989c445c3dc0e6222c7b84b054f1b)
(br 118
(k 8 5 13 0x9a9cd5d24f17093c5eba147352a9c425eea292732a9172aa5538b849a929274606aa553991b9393f2169abac8dc9e2e0fe3fd472b2529e8a38bc1c948f727e7fa8c99aaa7a49d3f779ec977085189425ddf5512f352524a475956aa46e6a24e57d465f8bcc4e3091f628c919ec47bae121a6a3a589d13b674dd3d1464c61765938690eb84a17850ff919ba7912b4dec29d093cc6ca551133da1611e26cb29d3a91742c438ae3acca9d14b9895517353983db4c6991353d2c3f91326f654ec9c988871d5fe22c1df093da9cf21460cd1655899cc623fc3fc8c46e62a30198ffa49cc37a754e24d46890ff2c87f4c87346c2c8967a06f45946ff42e927b7091311385a748984aff1fe44d3d12b852f21)
(k 7 5 11 0x28d039ac849a851bee268b890cd662731274b662711361de49cbe735389b4284dc6c8b9f62828dc0c7cc9d4f213f8ff23d1b15d9ac8425a484ab3539935819374b64ea751811f2199cb40e7331b6864cd2196a9d2e2668189740d2d1437fd7483310594784f263037f88f25e5aa513599837ccc99e06de48439d350a1fe42e3755044bbce721819551711)))))
(br 101
(br 75
(k 8 5 12 0x3b450e13251fa8d1331d62227e36be4d6cf0fd1c3254b5f21c3039088b4fd031c28188d45ccc459da1df2d9287922e664388a94909152228393e7e3ed1142dde49492885bbdf7751ba4565e77cce8630430c8442df612285c5666ef9691f1faed085d0e661230943c95c21ec2070b7e92b24a418add47ca16496233367ca4779163bc7ed0d1a40c76bdc06f8accc88cf5de4cd82fb1f23b8f54551177cb59e7306096df609e42dba7107b1c642cf76876c8c8486b769352da7dc29d)
(br 105
(k 8 5 11 0x1fb1f0f63fe0e3fc7f896bdce66f1253d9fe12992c6456421fb1f25b1525b217fa9484a3e378fe2069098c97a2d4a1fd1aa709d11522b4122b239088b8bbfcee4248bb8423423db4c24846e984c139ca48a89da2e428bbfcde4248aa3484a2a4a5ef0b22aef13f83a2a2645921261a0a17213fa4c23e36bf62e45e120ea7f11f1fcde7913d2149e9fcde23f1730d246d8a876a767f11576a2e7990860bec859177eb843f4b64cc1dcb72785bb53a9f)
(k 8 5 12 0x18229cca7f9fc7794e13f909213f5257091a93121608ed4ea7cfe4548a9dc309fc3fa344a4f9378f91bd1577ccd16fb1fa42e42215f22429d7586f090be63ea70851329b27bfc9d81876c849911181932a707cc4c7cc85ee933988a90b90a7c4fa3442dea9914b93894a228abb442dea49d3f88a665622299819d44c8997b94b94be4fe48427f29309fc8abfc89a661bdea0e6717c93340c99a065665a4188a6413f9ec0e223e6424843f4de61948771bd1713c989312be9fcf623037fa9516dd)))
(br 70
(k 8 5 15 0xff037c9c99cf53e550778aaa37389a9371b6989312624ce2730e61cce2a38b877b9c8db4c2b8a31c52e444e613f2b0d31cd3e4452f2da992d384a1c463f3307f6987f8ff39b4d3f173089b1267f1c296a5c849ba12995c248fcc47923e44b85a6733789728c4a6164ce22730734fc6c84a521365788bbc6992924d1139947177d92912f0906f11769bfcc21fc92a512647ce781a2e1f72b0e681cc41cf49a2ca4e2e145bf41cd363e5464a4ff4b894a94155fe4d51f3fce69f0e794877d8caa52894cadf63bc39bfc7da965a1fd1f8ba8c4244fca4e20d318c574fbfce69b22e9199e5252322efb33c57949037fa4cc22123fd4ad308fc5c26826c24766139a7c7f85f33c8939a4c0e72bb78919fe979d8717ca6cde174a346c378924cc37a6e3626294b4cfb7fa951715)
(k 8 5 12 0x12d25a9f12e4991b4b53efb09f8db9c2ceff2ce734fb74146411fe730e66f3f47e88a8fb20b4cdedd4f84b8de24df6cf0a36e8dd2b895a432d0ef3c9317ebec1bc82dd39a7e2275073968734cc88a9d9e07f908719694d22f2112739cb66ef508abd52ecf7d91124c849d424caf1573be440d1616c6f4f89d4989a8be9d098966823a9cc5062e9369875445170ea937d827e629713345c4984bbfc932cc85f60e70b2164fe429369d05eae11154f87f0f28b3f5ce22aa7085ca4c212d8bd262a7f69833e1733206518a38db9c2671b9891b14f172670b94b4c4de229483fc6e62fb0f97d87b698f9287619696110f551a697a16aacce37153281ed4e4d48b11597a6e672d1359691b1374fa93177e8989ec26d3e618ab4c8da2e90898c5caac844c62e1e6429f8abedfea5))))
(br 96
(br 82
(br 127
(br 150
(k 8 5 11 0x7aa0a203052788d3be2a3d446a5f1599a2c77a22444fb3d53e4d47da7d8622b054d8fb1ec828a17a9fac311582905455f69b45c6c908948f48abbc82a4277995f641498917a4c5445e2a790ef256c588894c56463160a6146882a429b64a8c4ccef486364a477a2f4b7e88fc860a26c62a62ef2d64a5f620f49a5c5e2ad30f5998f51ea1ed4e7d90407746a2cf510197a6e2b33778fb18630e6af590899c450512182bd65697)
(k 8 5 12 0x30a351127211761b241c267819338b861903509b6374d988979f642f50ce4b9a61dca4ca5f6404a4a2ef56489b1eca113612eef284f6fb292409c2d33e9432973347c1fd47171179890326b1f3bd3652e0ed31de07d51c7c9ac066627ca38bc8c4a6664c483ce62efb46c54698a712153d4c8fa42c3af91162827c84136599098a74c0c7b9a644490a729b279210f54dce6074d3690146c252c58dcac888e961c0d1b05081d266a13f1794850c7c8fc54266e18aa37312364c5de0cb179bca5a615d95ca60afd))
(br 64
(k 8 5 11 0x970658dc5426f277c8a34c869a7d431f2a72cc148d9f44fa228287f20a4cdf226d8b612660fe41d8641c83ce68ed32672394ba430e7a4a4f94da0e27d6713e89be5ce4a489be6461fd6707f28e2f29091a725b9ea52f97dd262a8d0328657da0b3d889173d48b92b7cc54618a762ca422ef99eb9c2532b62c16c21471727a7c8e73ee3622ea5cac9ba9e1de2efb949e41dc61cae6a1bc6b6988b9dc3f8b39de53157da3692fd)
(br 50
(br 141
(k 8 5 13 0x53e63171ce7d947334149393669873a9c4dd4efb3685f1166f117374c9d65ad1f819331467b13640da6c32667d89c9173ae4e819ed4e4d4d3619b5ea4d52f2ab591cf0326a699871707f8b88ba35162353661a0c779238bcce2b3d27a45cef3194f18717418a7cc480cbc88cf66649c5b4860a34c8bc2c49cc395c145398685cd5eb2d20a2574fa58e7818f73ec43b4c4ae5a6b07b779ee7f4d899bbd05262e7099278d33eef67b97ca78d3959067f5188b8633cb4c1b6968b1173fb0c22c7f98b9c3ece71b4fe459ed4efd)
(k 8 5 15 0x3fbec8b917699f74f1073fa46e92961bdf6611a6a11df2d0c323f275391a27efb24e97c4c9392796c7c3ad932b08d8fc0e7a206c30cf2070b2484961a35d305058df36b1864b8d381a863e3ec43b4e2e206236871511f4bc2c9f94f8aa1649ddefb98bf48b89b85a4229e61c0c4ce0290c5e7a30c9aa5c69a4f0b1867dc5e5a39c22e06c324e90a6c1fcfb9ca3e958459be062071fb68a5bdc91937039a8fb0da7f14e1f73f91d144cb9c3f9038fb0e4f3d09b9389fa5c4dc9e3e1f67f12e65a6e4248493cf6572d040547277d88b30c759bc1bd366d9591f53c37b0e068d8281166f4cdad3308b53c4c9994f08d4bbee22ef14e27e99a5e227acac26cde14ee7889014a446a17310a74cd973d8fc0c698f9458d30fe6351c5dfb37))
(k 8 5 14 0x73bf47da6682862c14a4c54fea314f0fea17e83ca2c459867f8aa9c828a730dfa0a731c5431a84fe9f01a6939fdf69f8291f13efb0f63f82d9fcfb2b22e18a77a2c3ed4e738c9619fc3c8fe2da7e572d0f63ec30b9cfe05d73a2c739ed4e1ec269853f3d8a8739fc618a10bae7458fb0fee73da9dfa411f610e30c22a7cff2d13f0307993bedfa1f63fcad03828d322c64a1c69a7c1f4d627cc27f8aa6c3083dc7c699065d51861438c31ec3ecf61b5928b07b2f84f48cc679538fd0a73ed17939498a9ed0b29245e9e414c228efb193178ab0cfef5))))
(br 83
(br 130
(br 149
(br 64
(k 6 5 10 0x1f3130f927e4e9124e49cf60b32734d3f0904fc9d22dd1f24f6122ae5f90bd434cc907b338fd40d279d8932fa267a504f56ea644c8489bd3ec5)
(br 76
(k 7 5 13 0x790d30de7f9e9743fa4e2843e4c90fe3e49f93a866f099e827e4e4b636637a9b424f119b88f97e8a4dd1b505eadd0e788a8a5148a129b69554511250c266efd1351ac484f739d0c6723646dfa5f978f526c7b32e3e40c69cbce70f969a14121949cd36515fa7b37994184fe0f27f2f83d5432d8d82fc44a30c6243113d99e06091cec5fa2b75eeff)
(k 8 5 14 0x9d0d37ab0c9315f5764e3fdea1ff5f24e2289d7e8f96984d428ec7e9122746d13b3b3f9eb2d071081c7d279ecd53a1bc379b6361fc7ea85fe7b618979bcff4981c4f66f0feff1099e9ea428c51ead30f54897cafa8a309292094d7a9371849ba9a4162be4de0f70f71b31cd421b1448bf48d89a4ddfb27509cd3e5d0e61ccdd4d92d4f5a64bd263dc0de736e93b3512e284e7273d81867c9bce7273fca592d9395537a76be2247c9fc4b4e68fc9c1e53b619f2d324c91a06424f719f039a8cf4b49d939ecdac9)))
(br 129
(k 6 5 9 0x11b236a13fc3984da4e4626e429f24e46d279bba426e639aa4253e3627d1b4dc4f5f284a374f93bd4504d619cf621c6f0554cb2c209ea7b50820b2c209ea7b09927cc993a429b7c84db24649ed171f)
(k 8 5 12 0xf73b1299e9cca59299d942f734c91bac1bcd39e9eb1b09b2b80f723be8f52f9bc26ef58da84e6991d62769b3d49ebacde47cf569a0419eeb89834d0e4f073369fc96a64809ee14f9e93af569a7e464544fbde3e0ded327b0104d9e92369bd429b3b06da6a5a9b8fd4c276020e6fb13a9b6487ab3d022047e9050909b2686d4b4f2f54c93c3ed925152fb393726f3d8087f213377a98c252419e8737a851494cb646734c83c9f73d28a3cbd5029f93be44e8b79032725e9b08169897b24409369f93d0c9791b25c3eebe7f1864fc9d1249c8dcbc814dcdc27c8b5cd131f6e826eba6d07f174e6dd1ce9d1924c879266e637479093a76aafb448af9e42aa7537458087591f698dd939e5eb21)))
(br 100
(k 8 5 11 0x9392732a3647e060ff3511b3fc9e2e5b5210ff4dccc50cef7fc0c8f83da2c3ec0c3ea5a0f66d459cddf1b0959ec95a6cde2768d9edde12baacde432788846d019a9fc9791b0fefb95843bfe069b1414ad173f92f45e02445178d88bbee53278ab7448c3dc9c979bb2b8a8998cb27afb93dbe2e45c8b91f819e4a6a6a1fc4d93881cd62e739b89392b7789ebbcfa26c2469949319176ec550240c96c5c38607157f897c248fc0c318de969032ba5e3dc9c8083187337cb48a1cc8b2b8809173b3dbbc8f9ba3bd3d84cd636f5)
(br 110
(k 8 5 12 0x6f1039a93b9392123e3f9949d9be362cf350de40cca59e56fd7fb0c7f8819d73d1279597ce63fc8e9f1ea14b7a865b4ece296f51a767a4c5c1226fa49498bc6dfa167a4d149140c8fbfe2a2922672b1f428a5f95d262efd0939f69f4d84fbee57159488ba4e49e060df2b2247fa8c26dfe9799b0c4ac94c864e136738186f759229f88a0449e2e0ff1b0ff328a136c0e6a1ec9487f40c9b811483297db4c9f1712b3e8ef9884f439d3d4b77a1e5222e9792f37bd5319ac6dfa4ed1780893cc432e4e759354f6371712d75a4e3f4aac9c20a266f2b039ca64e25a734ec3e947678dbbc556367f8ff1fa3be7b1b4381f4ceff0e626e629f9bc0e2299)
(br 122
(k 7 5 11 0x7ec2682d32127e92d3f5fe24e6513193c5df659c4f93d3f50303698fd2133721291a5a4ddfb1b050c2481c6c84850c0e366d3193725a5091f1fd862853f1b7eb4e6a9910321224dd7279b92d11547e5ac34b88b90922e990c6508f2909fd3f277d89d0a6cdce60f50213e732468126c24504ba1e5031569be427445c7c0f33d7cc55a625e4f9fa4ec9df6e1)
(br 126
(k 8 5 12 0x11b12b619944f52b3991b2370313d8db0ccae70ff20a7a3fd86970459cc651272b73929293176984a67b270e73711147d869704ecf6664de3e25ca7c0e56e7147514cb40e7a4a62ad32ebe457c94cbce61265d5262e40c39a7e3e22b0313e4ec8b99c7c4a4fa3d834e6a889cd3e445272b73899c4449a93177db849a91f949358d93545c9ac6e6e06522c6c8d832c449bc6cbb2b0ca51c5df623e13e2ea32528bc0c1ecfe40c3d9954619494a84890bb2b39c6dce2244de7a73252101399766efb1359b90394c7c25b3d778611e48b889be94273a08650ca890a1309fcb3a3e739ac6da69906b1ee7a0d6a313b77c6e3e1179a8f27322e7f07d25a5e5604b535133d0cb1722a194ba2363d25c79a6cadf64bc534f32b0fba4ca4a794f536c21e8f2448cb1712b2d632c5e52283335266b1b065c5e5226b159dc7da681)
(k 7 5 11 0x115959cc455f29b93896a64f2109949cc2166e0899ce6f097c9354065a995081278abece640be43bc94cbc1da5a9f39a0222f3d7ca65a63e494c5511266818e12062a0e70388cf440e6a0ba930f2e12062a2530388cadcec5))))))
(br 130
(br 76
(k 8 5 13 0x23e1cc7f995290979966a93b2489a733795b7449e7220c25a34fd12646c8df33d039cadfa3f52d22763252968319fd423f51240cbe3fc834dcdd8a1fb1318651c96a251a1fd421a65d64cae7b09106204ff6987f11b9397c7304f9ce460ee3fb0c9f8dcf4c609f8d9ff2b24e4088b8d92781cf49a1fe32ce44de4f1f1232e87fdad4195d15baf505f1fe563d5011024182f1f67312d1af924e9c94b8d8a11024d7a87f0793591b4f89f3fdbc5099c939bcac8fa1206793935eb039e8f928a1964e81926890339ccca0932f9cc24ce67f95a85fa55)
(k 8 5 13 0x9f9aba4f52561029ba7dd20e72d7ad7c4b47146b14979d24983989af511a4087362cad3e6102e9cd0746a422da1fe4e670733fa4c4844be43276e9159227493c1c3aab246b1457d074690718b3b2a9fc49e6e49e0e0b73b0ea7362a4c46839a3646041c9ce65d07f39a0e8d30be448dba24c521265569c853efb07f468d32567f1a69111f1234f6e9a67b0d34ea4d924f417cf6a120c8d8e29d26cfd0f92fa359e8b2424ae3e49c27e071f4e856e071f0f72111a1ed3a4fdff2b08d39a7c771d844e565d25647dea732564f91f7aa742571f7abfe5a24efb05b9d9371f13639c770324e4f5298982ecee3ef90fd2ea7c16e7e7c8a14e8776e91b11b7fb74c6194fe1dc74c264e226dd7e9d4ae12e5d09d9089d9584ea442449ec9939d47fa360ec3))
(br 126
(br 64
(k 7 5 11 0x1fd3e27c2aa644d65749a5c6c0f509212f995877ccc0967f1ee96f99ec5c4acf51eae13088d3e89f1ea46d25871506b4f9323e849e126b2647d7c87c9dc11a7d7ccf63ee71372a91307f8dbd53213c8fc0c4a51195a7d86099a5a2a77ca5113eb743a9414a4a48ca75849498a89f09f3d889290999fc4427c9944cf5de19c4495c3c83cca62b493d62efb)
(br 70
(k 8 5 13 0x1cef92228fca4a0cdc4f9431b11b21261a5e5a4a494c7c4ca3e33cd49311b98c45bb2b0993a85f499414ac3ecbf1b0ef7dd16228912e9b0e623ef94c84b4587dc5c818fb8bc6d1223f114d95c94861d05ba404586033512c3bdf7112a94711533ca42589bc4d1b4c90161cd47d825bbc5f4c9332658639cab11988d32ab2720220eaa5f07f8bb0c8b8fb938999ccf94b8509f2733fb9e12650fa8491f13730e626550898a52656988ad04a4ca41963e49cc42564f8ed8655222455114d9f5baff)
(br 76
(k 8 5 12 0x19c9f26ea122ed311f739f60baa79049b9b83d5064f5ce3d543171ce47dea27c4dd066f038d8a17f95c0f58ba7d0646c3dc7c998898da0dce3fc95ca441cd494c7c4193d4ae83131ce1f42ba3e79229311f481a56799bc45ba4ac95a26ff0779587daac6c2ebe44ae6f292c646dea3d65a46e6f35509cc8b917a2889cc6821296e97c899a7592591711345cbf3722f1b26ef9109509ba19d2b26f0398ca4ba3d537236dd1a652dbb297f937137ba9041ae5222e6e206778db9c2b9de15cbefb8889395ba5bd53728a46dea2bec30e66b2765f22647e5e6798b741ee2e2563dc5c80a374b3bb4e6a65)
(k 7 5 11 0x39c3ea06dd25c9108b73b3c73a4c1847db74ae1844cdf67712f2b39a7c1f7171fe4d4fe454fb39cad8616c610ae911a63c9bb2b4f84dd1b73b3c2b87dcc52225c8bd9ce64ac7330a7e227512e8984eb9e3e0e7493a89eb9d9e39d2627a959cc69b0d3ef913f88931739a63d4958ae3d0f5259e4ea2128bbfce7256fb4f8730fee722e4eb4d26e1))))
(br 110
(k 8 5 13 0x9309f1f586810c309d3aa8b216481378fc0d928b0751ce425146544d1ac305726e9f8fa666b01041e7f1f1019f92d40e37354c90711b49e630364bd48191b13127d86ff17d27d86819a841a344bc7590b0c1c5313a8774087f9d449df68161a7e521032713f93ca457c293f865246949fd1b2b256154b99947fd7d3646c4ace694c864e40e6ac313646e6a8b64c543febe11b9a93c8dc55164c4accb44cd1b3fe62c9083374c8971fc4cd2e46e6f350fe8da6f27618991331b28e9aa0430c998d97c2d8c34b8c31869798849ce4b6cce6eff818932b246e3e49d1f1fd02c3908458fa831fe0793d9cf2d8d85f1ff5d1fe4a58589cb48a22c2265a7f1ce26cfa639ba65de31426e949cd8b331032b9273fd372f8731ff630f33720a64b38819d9679584ce6f2b93b0d3f11)
(k 8 5 13 0xf90ff30913151f20c30908977c44e6fb468425fed321280c8c44d3740e5246d29284d314246c7d95d1b378480f4e646cae45e468d88cf44dca126eef399172473522f2913330a85fe808779f5392528dc8c8388cb53222331202990136972d95c2488a2a9685d275120af113fc7fc1c848e1889458a8f9839cd1afb0999a88d11aff84a2a7cb4d3ec51096993726ea10d34e88a9748fcd4ea4543fb4d02c307d8fd2e3ee6e1a6c3408d34ea7df20cad326ea10577d91b50cfc4266e4d0f21fed34f450a7b09a09f4938a5a84d37f88bc9c69927377c83fe561ce6e632364fdfed39acb53204e8813cc860e3fe2ad323649e2e3fc4ecfd1727a7990bedc212b70a2c46e56455c2c313f46e2a49e12205277c89922ae18b9152b30922a93c5c9b3d1179ba3646d177fcb592f5))))))
(br 97
(br 82
(br 63
(br 64
(k 7 5 10 0x469ba4b0fb34dfa223276ea646e8dd908fb2569fb9e224ac7fcfc9fb4e2a7b242484f28d85b1fa79739031f24f49ebe4f3271f63b9d32122290c6dbb01222185530a780995fa524fd3d51117d1a13d889118aa34fd73828d1b1504554646cae923e67afd6988d92c8da067b27c25865a7a3dbb17)
(br 71
(k 7 5 11 0x12122290845e37012428dc447ac927a7e91734c0ba2325c6dea8304198caa46c9e885b4c8646c4bcb44450b8db262a10c20d163dcf60a412e88342c20e722e9ac7384110e063249e8b32a448d9214dda622f4b11a5512d8a85d90b4cd645890cac95c9c7a87595cfc46c497aa349661)
(k 8 5 14 0x12d3d4c3171ba6489b3d49e414dd8192d1b485bb44ca5a4b66af52084b60a76b4c94b74c3210fb0616ecdd361928b9584d5bb378b84dc849b93e5c513170f61933939c8d45cae5b1124222f2169869c848bc05113d91501eb4cbe2e91564c848b91b8ac043ee2a40d8b11449154448291564d24459ed224046986993cf2f50ba8091b40c8b88b753240c6d113a18f58b9848a8998284cc14f5698f58b84ba6ced11b419357d91b698794bbd65b210fb8aa06234979585b3f48ba2481a6f26207050c281b75171124bfc41a021a6a705b7ca5c5385b4b9070502b53c6c8884f41bfd2226f1345c3fcf996a2e410c24d66e174831126a1848bbf6eb01518ed25a3d6a6fd11b49e2e81c047ba4e2037516dfb111f66e91b80a24f665)))
(br 75
(br 127
(k 6 5 8 0x13d3ec6989b88c0c8188d3f6260c240e0a7ea2e232b1f68287dbd65a0f72d9f43dcc63dcb72d26a07e493a9ed364f4fb3b48fc1450a0af511f82cb5a721)
(k 8 5 15 0x69c550b19f030dd8f8779583f5431f3dd0c47cfd50cb4458d39f8dd1b450a0285cb63e1430b1171119e8988b4fe232d9593f0dd8fc06073707b8888aa0b2b3ec7d8f7351223ebf48644c4ad9f031bb3315f9d93781890a07053b4730b22682872fd4581dc83ccd161da80d854741e4222a90cce570b076c2d15af9112bf0b998cf28afd9f93345883d1c88a0f330869bc9c9ba4f0b7c8fb3d43ba570b9098c51a365a142f5094985168187506d31a2c819ed431506d1d493893d862a1d4f94be5a635092722b2b4be630b2064b46f39e0e41e6640d071079ed6cf629df6116c1c1e172169a3c3b825c84fd2434309e49658219bcf60fb8a865c45ba9b0a4bee2a50c6ea6f3388a3413d963ec86fd9f9ee1361f5eb210e990837653217ac1c10e730b1079c8437d94611c3d4fa433dc55a681))
(br 69
(br 71
(k 7 5 12 0x2031523737092c90f520620e7e6d9cc144886f308485973d242f581b74318ee378832780db3d8ba0282a860620c41c14174ee838809cf33b79059fa842f91b2eb262ac50c9319061ea82a0c9f0b1058a88dd3c8dc04f58190312da5a84839f8e721642d228327bf48186113e164a5030de610da3d86112495cb4c6a18a84193c6ea0a1433d8acfe42d3)
(k 8 5 12 0x8d296fd0b642cf2891379588d41bd46e82865a6ec2c1850588942fd4c8f61cf331744da64cf8d8dd34c7e9a66127e4148e41c443f69640cf6a1026a84614688385830b9c7bd2dfb1b0f79f86d308d31ee859b607372f8f53f43f483030f98588d81cdc5090321881bf6367b3799441440e0b21456be04f2e9a4a146840ebe52c75117a593c88c0ccadd09e1f607057e881b7481a8480a2a0baa18183930a340d261117a5c0dba4460afd27a989fa06d989760608a976674b90b4cbe41426e0a7ec0c0b30588898a230346835c152d7e83d65b21699741349e1a63b819ecdeff))
(k 8 5 12 0x1026b1027b07b0f71b3787b738812d84f1742e9ac2260a9f7b882a7c7b23624f2b0df031ec768ba96c2c868f69a447d8d30d33e8ecc21f7358091123f1b14b899017d88a87a1ea3dc2c85a6ff3d8699e4959f6ff121a59116e88ab15f63f416d117eb75026b4f8fd11f88e2c40dfa47dea991cf3322245e6a324dd3ee4e222dd0befb7eca43f4be2274b1118196dba57c263032d880c5e96c564826e2a75202316223162b477dbfc26dfe4947d06527bf5ce4847fc0c81a033513e52d039f93f47c6b27bf448511ae88d93c2aa7e53276ea04ee22afb1339b9377d8fb1f6812ac9c46e661adce3d5f6fd22a9c8a3cb47793891404359dd8ac90c2186221ad028d20e1d49fa062a4147e90407a6199bd43a97e364543e9024317df607cce62a8135b4d1ea3))))
(br 75
(k 8 5 12 0x10548423cf649ccf7d8228fb849a6f59098c67a4e11e3e1bc678658f9ed97030719684151f2d1c64e1fe5d7e9593fcac9ff09090c9e1294be47a8ff8487fd2dfa4264eed3d8fd1298ab4c7dc25032b1058f9090e64dc164249c8fa6c3d5c2375021bd3721278cf0de9b23e369ee0644c67bd50923e26cfd84a26f90fd49e5a1faa184bb411e389ce422847111e1754238cb4de1a42ea84939c4f70595a74456261ec455029b939531369d8f8319ec2049ecb196890de1bc9e1da84a04c69b90865905275371f818f544c969a649c939a72147834ea63755f93c853b0508169869cbe531504b9b84f4ce4e1a6f926a69aeb253f9611611429d96c9c32c7396cdebe105a5d0e5f0921247a3f1111a50bfe56c9)
(br 105
(k 8 5 13 0x1352069d0c984b1446881c7d3a40d92f513746e12ed09ac258a4a439bd53212c4be570911f81bd59225b2b1274be564a51b50c25da6d103485c20bb032071f649da132730be369018f85d536429d82a249d893c16564a4b7dac264e7350bf0509906f98bf68223efd9a89182c0e362043ca644690a2528113539a8532fd8b87d9a4a30739a9daa190b7426221542f59b9450ba62cde563ec9493747b164e3ec9b095c9e0b5f9089f28a1fa810817e92ede7f1023f98afb8bbe43c8a394849c8d95bb44787a9ccbe818d87f1743e4ba7311a10c46d365635a3c4687f478f942a058a20445c971b07f8d87c9ac8b9fd02a312740a422853149c938349ccf23b25e496526b95a3d9315)
(br 63
(k 8 5 12 0x1e495a2e7ab844c636ed3e440df2e70f20f69ebe4de1fa7bbe53e174db0503cc8495c6dda10502dd22a425f2275ce2747f93a5d828ff22a8d92b0f7170f71b7da04f24c496cad1a4ac3ee2e26b1513240c5d11248797cc9c262ff22a813c89aa053b0312ba587dc5cbf1b6eb141e66246dba0cc81449271031f26c9e47cf71f63ecc7277c88ac249b93a45525a5cb44e896be6128a84ebe63e1f74309d37cb4f72711592c6e5622ac51ba65262244f98f848b164a9d13a4848d836c9e6f116e9f423edd22a9abd4d62743597532b7537018188088940c546e870cdc9ad2deb0306ea75f7271ba4543d6b76f9a880b747d89ea06b23ee731562c6e2ec9)
(br 81
(k 8 5 12 0x38440a2efd0be44e42ed102e71363fcf7050f97d85f2067c95e0a17ce73d9947f915828249ed1ac50be3ec1f2fb9398d024b4f723e7dbe4e619f2b21249e2f290f53cc1426b05abb9c46eae1db1b1f9fefb3da8446d1e39870cad03206f73c8fb24f0520a7ac0c8287396a4f2b1099594976881c7deb313d9131038fa2ef520647c4e8e65f9aa4f05448c518b271020f6c54ec7df247d1718a2051b092964bd1746a5b290c58ba06ff08d316962968d818c58bc6e2ac9047cde4e0c599a4f538f87ec7c88c9c9d1317387aa3c9b9bc6e0624f5f052dff357a83fce63ea860a0be25f3539d2dfb1b094bd5424a43ed431b64c544687b1e47fcb5931195867a6c0e6799493b272360f6446567d9564e3eccf4da0642dd)
(k 8 5 13 0x39c8db74379ce8523646e3ec9102414dd3786e995ce4da7464912415f24150a06d4e9bc768c57cb249ef726e3ec43843bf5bb1b8283886d7e9371c64f2b769157080d28f8a9116ecad8a13c1a64e8f0fb4acde709747c8f9279c592374769c48a9354c898cadda3ec81a574142440e827d8284b1ba7b9bdfefd0ed849eae11ce26288c0dba3ec98a23031ce9b9ee3ee4ef99e9151f70906ea65431b95b150a39c0df058fb1473a3efd1923e5cee11c27c9922248fbe60af71317d8ed2054220b0320a1edbb2b0794088fb7656e722e1ba7d5be56fb7e873c0c9282eb248150cad8b1b07ea0b2b379120fd95bb476bec62b26624959e11250c1447c0482b140f73540bf5ba1ba1930918b053790506f27d8b099b864c2462c14f72b14d8298afb7cc9d3a73))))))
(br 77
(k 8 5 12 0x851cc848997b9ba7f030c1515408dd39b4c4a5324a54a192910eb9ca4e49636818288d93d938f7709eceb8488120a11b2f9ac6c1e485409c34d2124bcdd949318db262a1ec45ccc84c9c9b9924588b46c6e232b12224b112449d379251253f8554c9bdce0f2a569851cec8290152c6c82c541ff1b4c93e1cc7f99cdf116e881070c8dfea30ae8b469113fc406463f880c94e70d23986b3fc8d3a7b1398287fcc5398a91b236ff88b7593030da38511222dd0c237622fd24c4ca7c88888b7602c93984f12393a2a7f0dd3fbdc8ab4d0220624f1f80b253af9)
(br 149
(br 136
(k 6 5 9 0x277371ff2d46c52a2c22a733764e4dc9ec26066f0e649c81a367b3f8f90fedd2368f9fe7b519374cc3987f3bc77c0ca58d91d16c909240d961091f4927b518318f63ed4a738e72bc6d168d)
(br 138
(k 7 5 11 0x8b1175708b73b84236853986f2051b3f8f90ba0ed027f69a7c358fe0f2fd3d8738e7699fc3f52950d351e1752d25b35069a04f234c739a72f1297ed85434d8da94296360ff290268d6a53fa0445b869a0d30ba739ecfe51a3c3d9165183fb2da72907b73c6c5e8d0f2104ba34d021a72f1a74d0badd3987f14a8d08d84d3c426961024f69cbe521f67b11e8b0a5469ce7f1169126aaccc636c9)
(br 130
(k 8 5 12 0x4dc4fbf4dd1921b6b225aeb27c7cb261222d4aa11fa528631ccaa2944f94a553f8674ea041ce4e6e89bc9caea5aeb1d71b07913f2939884c0cf77f93b233883f88f2649f39c9ceb2064b44e87996c24e7231ba39dd71b508f70f71b02e90cf64fa75022f0a5478f940c8b25211ec9369ec648dd4c9d6733f82e9ed3a22ceb19218d4b3948840bdc0dd819e502d30e239cf93f87cb4d921222b4f9cc939029314a8b1ba324da4f46e9e502424535925d388a51b423d927145823cba1ef2340b253a7bb08931277ebe48db768241)
(k 7 5 11 0x8db74237296ea64103398b9318d869c5c81c6e52a524694840ce49e91a2368aeb1ce3f481af8856989f4eccc27c8169c9e2e272eb192f726a28d932789be40739b9847e9c5a65089f09d93bed237092d3ec3f5f2d31416988550842a866a285d7374c869be4eb0f649cd37c851bfe462f4688d1a65d11796d841b4e24b535208d67b29e97a4a27452deeff96c8c92893c94e20da1bcba23e4ea19ebe59309))))
(br 158
(br 32
(k 8 5 12 0x10994bec84c6c84a367f08537bdc1ce4e8d8204e71b8a89984b4c4c91564847a2e663f50913264a8e4e45488a9498a8c428a53c87ea648aa95427b8d9d62828113213d1b39c8ad0502fd425a7170a0c6c989ed3246d4d1a6116dd34e37295289111b69a94e18a8d31273db26121465288b07b459cd931b88bbc4fa4606f3da947b8399b5429f2471f8291529f0509f9b8df116e8399969f69882ca45291b3862b3123645c45cf032060f447e4e7951893c2493c4c459154e54305116e7115459137b93b93b2493849d4aa18ab4d1e22edd1ba3c8f719cf6851458191545da61ba793d9fd024c477a2c75b4c284bae11ba3de4641498a22dd34d9634c88ccc8993784c9df6991237b92721245527a0b4df69f2228991144e728a8a0becd393b24e6f9)
(k 8 5 13 0x34c28c8b46a133513e34ce747be420add10965be5321cccb4fd048da2a237318492745432da63253799a2a93c25f246c1a72952bf43ad1e4ebe469993098b88d0f642a7c3d87b459fea581a847391b6e851422a94f67f8a91b27427e4a4ec0e0a1033391544cfe7b117819eecb20a29542eb7ca046591649e2684903206cb1fe64a8c8b8ab842067b206a39d846c0d963747ba66c945822ddec9113248ef518ef45a363711))
(k 8 5 10 0x19c75c9c22ecb6988f75a14758ff3f8eb49a8c264c969a06082b760699758888d36493c6e8929bd9303659cc1baef0da716488bca5260c925a3d4a8b13a3988fbdd277c8dd48c968c984c9c295fa6e99240480c9e471b77884c9c3f54b2d1d60ce998db74e78b94d2743c923a693a8fc144e63e0df738087ea94f99887f9be22dd246e728a1cf4392837c7e6a52c19caf1b29743aa91546c8120a9d9db26067b)))))))))))))

def rootR1 : Nat := 0x2001800400000000000000000000000
def rootB1 : Nat := 0x1028140000000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 108 ∨ x.val = 121 ∨ x.val = 94 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 120 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 85
(br 146
(br 159
(br 56
(br 69
(k 8 5 13 0x6144c671ee44d11959110a22f19c1f3214be66778aa3c455119588e9f1058f905418f912f44dd6951f29d3b8b71f69f5693c309610ba316729d3b8445f2950934a88890cbb159588ad2d2f1f3135697c49915126f908ac7d3e95d0e4205d49c5c2049f159794f13f117487925b1f1f22e85d2fa4e26222175113b93c88a7dee24461089ce48f89d89d76c22bb1fa793c2793e858294c24cc22d48f9271322b2f2e8489342f90c933c91123dee0c29112640c760a6d)
(br 73
(k 7 5 11 0x1f6791f6951f74d20290c5c638fd57c4c89993052a28b8c9809318a8f717c7b94cc91924582cbc89a0a23ca7b1c30b4cd619c9d22691abd2a484954c4e1244f2f911e22aef6387717da612370a2653e2ef90a61e4c3111730557ac457842c14793dc3cabca63bc77aa4779e43cabcc31d)
(br 72
(k 7 5 10 0x4047d8fb64c549b89f2bdf63e6471112d808b0c5656569153f4f34b15a4ac9b31e2b2f1064b65656c4c48e5a23e262541b6d6548fc1852a44ca91fcb622f709e478af15e5d23676a3cda34d1f919813e4a3a5b119585c9ec5b8b9a7a0c2793e95a14a61066911f5788fa46611ac9e7b06ba894775a025463e2bc8fa7cf78895d3705)
(k 8 5 13 0x4120a53d8e4848dac48893590ccd5e8304b3b880a0ac507bc760a77408c716a4764615c828ae9f6389f75904919471457cc8c99bed0529882d3d6aaf41a742f8790f2c70c211646af0af888e11ef4591be4768964e888a7cf22234591bacee3b4791f63ece13c86997d6b233da548286d5786d2c42e4daf70f62fb4dda20a6d04342b4d860aee10da4447b8f7288f72225121c74834f1f64760a2bc9bc76232b5aa3c3a6027e91d1ba6982896c8491ba43a474c8c8ead4cf1111b51cae1472ba156a4ec15d609e2752a7720a485055aa3da646d1141418642478514e9024f1237d8818292322add2d44749219c836723a3d994409b622b1101444f991a555e4d470c8c48c811b66f1d08f5a85727c8f2066f0515223c91b8491833c8d6b45aec45ee9b))))
(br 86
(br 69
(k 7 5 11 0x194899d444c3de22d33a82dcea4f3284fbdcdab91c2898aec45ee1ec7511d3b88894ceaa50827b9a650cee95279091ef114b4b94f9847b87bbf45291e4f91d7bc45a6455091756e11e41629e41e4369fb1547a44708309138fa44f6174da07262974f25f)
(k 8 5 12 0x1ce385117b86487d98667092124454930cb52a47c430d2444c32d2864248a953d91325b09212c90864b612b10ca9685d498ef4749b3d984ea972122129b75893127238983ad36610b27b0c23d8ae694a89331c708e14a92388b4cd64846ed448e95191c248e91d1453e5cc45ee424c72a20ca90a5e26e1048cc34324c9f88b4d62850ee44417c693b9852a1fa3de2245490cc5dad347891c7c4c4b1a63332623de3a61051a394e22d31eefd4b9e488858bbd260532bbdd1e3dd370b129a3cd20ae34d047b9a6dd3588f0fd8a8e18890c48e5e2271148e5b0912a2c622d312388923426d244e5af73d8d31ee8f1153b63e698b37ea5cf291))
(br 77
(br 64
(k 6 5 9 0x1d25310129c144a93391c244284ac24a93096eeb0f63a6120db053a4a3846e024d279ecc2af0a605105f0130a147b1233d92323a84d6e5e772792b20b2f4251ef7)
(br 66
(k 8 5 12 0x911a7110d329b1b6483d984919a4cb0113532464a3b53808e169cbc4b89acdc64bec9e445bb21033a4490893a096a618a8d347c1ae46a6a431b80864c84358a393e661acf69712327bae12246eb88a54506a650523309237586b47491d063646c80c8e121ec2a646eb88ba41ae0228edd26e15e360d6977dc04d224c8dc841ec9f84c444752e4751f698eb9b8649ec4f9b4a58dc04c2444970978f8d613eeb2ba54104ae49b75230523e47e82283270c291923a0c766e20227ec7352fa9b8b54fc8e1213e91075cd4ae4fcde0a2bf230ce54827d04b2c52ba5063e09e4f9844f4c2599bc043e4ae4f85748a5622f7)
(k 7 5 12 0xc33492154a94478ef4ea4c30884b247d92cd29508892f1261a535aac8d2aaf338e95b89116af72c44891158c5474896222b15a9ee97479d45796e1622122568b23498d23a4691f693b3abc2d45ac24ae4f33a0c9081adf697808970d20d7094ba544861212e8dc8e0213ca29d6485aa548d92b235882ca5c3493c13df66720a3ee221651b91c052225c82a469104f7ba94c27b)))
(br 74
(br 112
(k 8 5 11 0x3ecc92866524c2bc7a770695792e1622d994ee3e4348d327c54a1a5cf28f0d6246f9a791b246f995a14458349923cd7e7a4444ba22790ae8dbbc22d930920897444ef163093287da2d151f71123e444f2ef48c2189131caf09a1832c8c4bb24648c984a2cb5809ec889017385ac04799b83dc45f6324908c91934512eb59ebec4b8b54091127b4d3ccde122831b4445a91b127433ba57151619792b7bc264667)
(k 8 5 12 0x4048092d404ee1da9709189a2d1f6128f2b202958a3c16c30923e28273c7c8225a2d6222d6126baf835a5c35a44850be7d93db7891239ed8e2228123e8323e771061da613bcb4408ea930d24b4ba1e56a8f57bbc0ce579a602618674590520aeb19cc241450d16694448110a1a61247e462bc57bac8ba96c66108bb4917989058888f2148dc26b641a7833c14968c98a90b119e8c322691d040ee61579171195b147e88b8088b116909244bae4b112d8aa0a2bdd6613b827a2c4052e6b20a80873c05d61053e774291b16b154781a4ee8da87231f2909055889180cf4f6d3))
(br 71
(br 84
(k 7 5 11 0x88bdc445a72b111749ee282fd9599c58857459a67b9dc2e52b2e9061ee95a14ce911ba2bc374baf73b92b2c41d34f8b94cce810d699889b251631462cb435a265862add299a422cf7808a7b750a2c4979ee74a94dd409941de2a959110572055e5b89820ae420902652232b90937243132c23292d3bc45ee6d)
(k 8 5 14 0x4596a7c9de5c87b22cda1137da5c899b48a96f2108b116c536c04d2a50c53b8ca2e8809f2a52c88283695c7234e83011a64169e475ef11385722dd211ee5cb84828a520b097bd3c5b86590cf4d238562851c26296a414fb3b4b5578ef25ee14b84068ee11338e8d2b722a4ae2651e0ac5458829a49bb844bd2b44d16c57ba0425d0a20a70a2d6e0ba976982be225abbdd23849889370be4a09ee22e0a81629e46996e34e9e4b422b6170cbc69bdc5bc142de0a414f7a7934a64148286d45adc7ea0a3de22d35c8854dc88d8488b4dba91))
(br 65
(k 7 5 13 0x3f44451615c935cc4c5493e2952308180bbd3ae908b5bc144991154ac46382eabd3e2e4792a51620ac54e8415224166e14122abd6e44d52b9054ac48a117131f2a990b744089d82b14a62a463877ac55e930ba5b91354a2ccb6122a476123bd62126c92744e94c3255eb782d3c649014e92624c84ba58e17247526af0809362a30a2d6e1372760a8108b4088b42c458b3d)
(k 8 5 14 0x11345adc8888b5bba4829058d8811ec4b9dec220445adc4e8f625c4bc75021926b2dd0a5909740905488b7459367b011017b8794e9230f78294d0217c6ebdc404d23dd3b051e51620440c14699e5263dca9081404f6852129986d295de69a4cd6c50d30d66d0f65890528629c4482c067a95a148091315333c16c21ec3da2665555c229461995528106b11133d8488cf5c228290c142192b0cb4729c45a6794b89599c424774b8f72c4ce8114a34dd679162414ba5f2563285d3a8eb3cabd262561ee7553c4fcad52699ac8296e1eda60453db4e7a2dc88b4e565f4883c879a193c88b75410d315d0b0513d898f7223332674f103091c22ba6152cf49e2dca95799419672368fd1ec62ce4e14092214ae13c97d16b9)))))))
(br 123
(br 71
(br 124
(k 7 5 11 0x85121282e127b01429bc9e8c580a943a8653850ab122234d1122649b852a14142b858a7909744cde34c69896a6e9a1be825988a442569326711428909b42191320a14de0de4d1940cb01a790120a1516a9111489134446707c434295244505539131bc42c451671)
(br 110
(k 7 5 11 0x11d1621b477152ed22d02b90751c93e2051691074a951d408693891948cd44be8a5048b5ca4f2114926d0a45962214e246c45c2c25d196993638cd5230503bd2d274088cd84e2465225041a4afb1c9e4313)
(k 8 5 12 0x1dc80b4c25f194b6162131946c84c2e964f06d768914b49a9b62204169a56132718b938a6a43019794756e1624f8f2265a89ba6d1ece42c2674da3dfc101208e50a204a9b490521226e0b5b37cbcee42c56a162a521809350ca4655281b4cbd1345885aa4505da504a0c74de0f6a0854a063a6fb4dbc14d197e869973372b2588c0dbd5926d0369848a3ae49a99e0b2f95a5c0f7475a8899ec9bc74de2142166540ad49e4145b3b911534a744d161197ea0b2f0fd4655a912260ce628e45ca5a8ca726d85b8656404699027b42c1de0b2f04997347237018c8a996d34a68a9152b51528ba388b978a99689b82dde42a5)))
(br 79
(k 8 5 12 0xeed31721046b569e4308569e54e8b0fd80834b4dd64b55a444f248c919fa42484c8cde692221da88905c2793da547e8fd1fb2b5486b5983f65b2b4a89508ddd488d144046f97268957ea6cf6911ba4f4616289198430c455a404e11ecb31197093588ab4b2404c522242c9bc46aaad10b208b33e6df2b4a8a720a6ebb44067b2305380c443490128b1120aed309ed361047494d888e958c249384ad36665366ae1082709232033d24735bf8eb2ce4e8fc6c8492ba08b14464612ba6a46518c9bb453ba1440495c1495a46b21fa45c742160a53d64de1ba49d3712139dbe9a2cebf0b1662443ca16b30576861136912d2fd9a8aca14359595449a9111926c06461672724f3515db4a4696aa20f2968a2f9a2ccc2456622c428ad45904917ccde2271)
(br 87
(k 7 5 9 0x1e43c8205532b4985487958a5c445528b3b8fd1c28890590a949698aeb4a9743093a09e3b5629d26a6ea44909d24ac48c9a616283793448eaa6132a05367b082c8d3620b2f20a4ce22f910197889d15f3234a84adf2790fd279ed22374c720a44d2320a9b7c88cc4dbb2b498f91f3131ba226dd5c94c3b9b51671)
(br 143
(k 8 5 13 0xfd1e4534f4254451c5a69b136a794f828a7d55498e89752521a0856a5c4169e9e921a0a144d95a4e8e2917c9bc828fd5154130941889115689d2227946e9e7b038a149e3d895091709ec48880d341a52a2f42a6cce1e4fd09542a6c0d29bb19ad2eb30d31d640647552034141420b4f9793d0a504f927b2111d416023168241642814e8672c4f912f91bac3e49e76a747c94a794a8555238889ad54a89f323808a8cf4a8cbe0b632b20c39a9b4acd247e585210c34dc165e504a2c7454496a2282c84da566938f37d6c7c923b1941127486c2a298426ca22a5f26f8894d123aaa827c8a590d86035f4b9dc1117ccded650452be4a8a370526711a7852ae431622951135c889cf52a4cd1356a5c4cd13af9115acb3a79dc444a625eeb44cee711787cd3caec4496a72a49614f6bb6b44cde8b)
(br 151
(br 55
(k 7 5 11 0x4bcac4d88b5a94b8c9f290c04429363153a4ac95d6c48be5fa2e45c98aa71214b922ad121a69217c87b2466770a5462895709dcf3090a53b8f22b6d35c8952144b9dc8b2e6021164dbe54125628ea54dc84c23f490921958c54a99c4a893a758a2032112a9d4d9ed023f495ae47ea6d2220422d023cbacdd3e4e305)
(br 31
(k 8 5 12 0x16c299ec488a715a4a9cc4d52229c4ab1471409ee46244937c8ada048507953a4c8c856a167a309ed4ac7091528489847e9193f4ce974090b2b4485271914ea515afd42acc2e45c9cc90945a7984ce27452984514b9a5a154e1cd6128a9e8735cd1c29d724760a0ca931a67984d2d2f2b0792887095a792e839ae4162b94294d023141d6816294d3a2b47e8f23f552b94987b1093f4e1ada563da5d2a20290c144a90590b0d4a77)
(k 8 5 13 0x15525c911e42b52e751094a89b4b89b465227b03c8913aa5c96a128ca0a77a491926c596323aec213671ad9de4242c3aa5c2460aeb0dc12e953b834acc99bad17553f66a414428dc82d542b4c225c953ba0a79918e44a9052330115b21349194152214475a2c911b84b87148d2445882d6cad9dd2f213c9fa5d0f64a8e1282e91363cc2485936464254ee62bae9631471a8c148cbf6923ac12eeb829348592782d54b4bf66a233330f220a849dd375b90a044a81ed36b51d30b09111653a06a3051c2808dd40667199a856a444f63b017c8429164da033312d4d9470c29b82d6e42a5)))
(k 8 5 12 0x10946d2b212283119abac8c89ab0d1d828a926e99cd622a510234c714289b48b748084a9e493a46124b42a65aa0c9e22f923230ec256e4230d1d13688cf54a6e93d22c56ef690c246988b244851ac45f21f30107b52869ccdf3110a5222f92d8bec041a6f9b5c4454a6ece25c7cc4716779386926a1dcf30926e514ee1029d63c74a5879246125844b67a3588be6460919aab44eac6a587c92370a5c9d2d9dc349daa5a2e275f))))))
(br 87
(br 74
(br 56
(k 7 5 13 0xf473a5f2b25e4325e4be8650e2624ce74dbac8889344449edf6b9591f22a88cb48fc1536f906f3c87352c2b8d24445f6f4be563f4888bc8645c8886f12d8ba5e93446565f10df250c4e9a67722a8fa6dd78b0c207a453b8611e46991193a972b2221790e2a45d1f25b1125645d2da7a4df2ef2222d6cea5a0a4ac95ad470986aa04517933b3917a5be43797cf21f29a94795d562723)
(k 8 5 13 0x1a6eb1169712e52bbc8294a89c8c37841b9cc210705528d3294cb4f13a2d5029c9233d21224e4734c2d9172d4b8889d54a2d412eb5408be2b2b1c2444923f4e13490210b7da5a975882dcad2d1056284d69bac82a94c27722a4568247e0a7387cd0511628771f279699110f2738f9a0c55c2041656f93cd3c4ae2a16285a2b2b266a187995d4d2e52482d3ca78a4a9e7995dbc3c94995d4df32710225c4bcadfa204933ccbe123e52f26aed2024cdf24acd24166b5526a8b9099791fa09622024c434d84c248875f2d312b256f98a90997888a2a778fb8646670d24b4ba4556a0a5809a4790f3156290b2d5a61945aa047712615cbe4b9e5c28f))
(br 56
(k 8 5 14 0x24ce6fd1d648c4412673a2922f9069919234086f25a610da7cc9d230523e4793a1d43aa3c3aa447ca76c237448c56321d4a5c4c9f1f29d02b9b4ca8f16a1024d8a9bb1906f2691e1ecf94e9029b9092323e7ca749a91bb38432986d48e3247d36918293c6e845bad021ec408b575a0d3ae90e18a89790c6d458376267e91362a4c6ea2c3748590d168f549051d282a0d3a2e45ccac6492388c652f2364b6468c92d888b93aca70548974829317c84163a7c94d061c24d2b29d1118aa3d6a20a19d260a75924d7245489e485885c9c3ccce222231f918451f24d1d5363e45d22682c8d3a4085d22a791ba3862ab547879067328f2530f2612260ce833c91526b1)
(br 77
(k 7 5 10 0x23c348ca9d0eb32a048089f20c1864e2b926dd4892747c8dc8c27830aa74f8592329e37ce56eeb40c144be1624e460f6911238a9154ac2094730c9c1251f33889d5bab107b588d246c350c27599502e9)
(br 71
(k 7 5 12 0x691c2485da570690d31990a0c4e6262e91310ba78e98d882d3c82c6e025352b34e424d34a941058cc2c2e99c829626941854e0ad33da4442c32b845c88b32aa52e42d5b41419672e906d548a9a79c24d20ac5528c509b21174b18aa0448881629611155ca44488812456e4ad8a5d0dd5bad6263745cc545c9b46eb4e4229add589d4369d26998a3a4d322ab7314ba1948ab15c24556a79)
(k 8 5 12 0xa90f66f034c14c20ba613c91554a2c2e9262565d039c5d2b2ea4d0222ed322eb70f21e56f3d16e1ed622dcda4bc1be4f4d0794bc2cbb190f24156f2b48828a2c4088a174918ba709148158a5cee2468882f848a1a430b709e44ac909bc861ce431ecc28105354a2c3c875c8491adc8b40a4ccab91155b8691e4ba23674add5223277974a91118c8ef2e9e53e20448ceb8b99c54867858ba1baa9589b45b8ef1f875c5cce794986eac42e56f051f23e4c2405df3d0ef6e821952415fa455c94c1ba35589056488aae61719489012021e5d2ef1192c4e933aa40f939a32792886f40b153a83)))))
(br 75
(br 143
(k 8 5 12 0x2632f41456a0215b58e929582cb456a8a51686136b1406c6a4c5456d729e882a553615936c455a4f433a7ab9222ad3c80de79add8414a56eda6d88ab70e0b936d8488ab4254a1ab516a527a1753d5c836c455a79b1c84256c2052c86868b5692d3a4254ba4ed8496ab47252456d2a9e84fc455b216995225aa5222ad2162441de424180a229511152ba536eb0f20dab3338ef3d8dd06b44ebe1e4b1a4a5434c308ce795c8859ac4e95396c4d2b613b96344d059e8aa93c9687b5a8f939c148295f4e89d429012c74912180a235f073afa0b3d33a553642c9e8fd89cb4a986190a16d32161dcef3988ec44506d6486226f0d6ed4f9e55b27091b849b136ad7c8add4ca98a99dcd61aca9974a9978255ced390d84409613b8811c277a9a6e022422469b34c699e4c2771f28b13626df26f0ad268e13ca7e2333)
(br 119
(k 8 5 11 0x143afc8d2b1197ea2a0cb09b1cbc97937b792307b84cac3ba570baf83dc245bd222176f3dcb48295084a548521295a46329e54e0f3094b616ad1118a89561e121f3092135f24e6e09524ebf1591884a4e5ed3097bf4255fb13095918b1958599b65f1526a2a335958b0c042c5d24ae5e5f093584d683132332f232456470125612a5350361166649865f0953876ab49b8b32b4c23b4286a580cbcef2d08f9b8772b44a95b5f648b320289967191dd030985d2c4048089acbe129b222222d36e84ecbe026d22b49111b49ba80c74d621513254709e43f6961e43cd24878f06b3689b4a8a1d455a8a901526324650909d9a8dd409b480a871d11cbd4e23ab327a4bcbb0112f2e87758ab52727)
(br 151
(br 153
(k 8 5 11 0x7dd347dcd447be43392d375523e5c237469ae4a7151f625692255a629a33a55c30907da5612246958a8a6a55152e83ca6a3859254d730969cf4a8953809094087348c91a94c91c28acb485a7423ec23f6a7093ba6c244649a5f22c44dc862a27cfd2424fa46d32469b24664a5ae184ab46e91528953474a5cd6023f45cc2cc91a684cd52226cfb47562374195164756a5caa47492384a6d022e496bed01173150f2424ee63c8dc319)
(br 105
(k 7 5 10 0x1315697247632fd0b92988aae6320be6d1ac8a97253569211734595c2c488b1242dd4d92a49c3aeeb215cc149192b2141864239d627516f10e8623a61759e55a1bc589743c9268b2862147957d26137b4a44b1b7cad721633d26c918fdb4921246f99687ca57233c8e11e592411fa3f58e4593526b4b95d7c2b4ea9192b0c29b37d252b09)
(br 147
(k 7 5 12 0x24d03092be670be3c92d47829502dd338e44065a5caa4a38a52e49535b84b489d829f23e6121f30b426be38484a3c8299cda650a764915a0a5b3d03593e215670937692425153764210c899c2a714b529aea71904f09e6d4e895848855382d4df633589d1675f1f2b3d8e169b216544f20a535a2a85a6e5a11d1d26c8eb8612ad)
(k 8 5 13 0x4ea12771ba5c9b5494dc908969de2aa9081a9972424cae12125457254cac9a8a9386a616435d4d6622a8b08132bf445aa496b84969fab31a858a026b058aa51f613b87ec14709e4526161bc959747e9954e26a42c04d61bc9597527095cc642126d0ee529a61622d2d24dfa1511e52224d1598bf44d4da26a6d34c2c720c30b0c94b4c30970ab44f5c24563244c7b2132b3f4b7a2a4dd159eb852a0c30b10930bf4426164c5fa3956b1c0a6459750212a409dca499cc2149a59dd3719c722125d0f936909a48e55a54896c1473c240f72d828e78491d06190c1473c26b62f084904ee25a6127c2d36eb))))
(br 79
(k 7 5 9 0x42e66216ad69cac3c919858fd22c795c8d3111998917e87369cad2a2330922c42e9642da61cc7e7956cdc42cb2274dd2e9051e43c9ed724cc42e5a429092230b20cac0e65d35896a6b492ce95d7e16774a91121269c8484a5a424f69506f4a86f34a14348d61d6ed859e55b27)
(k 8 5 14 0x63c2488845586d326e132b1fa49c4c1f3111370995854cad8f370e18484dc054a424b3119808d388a122154e6b90888b4ce11a62eab4f20eef90ee405a7671f32b0777092b7ec247cc452a2a44e96c3e4b32ddbc399c2a724e272711695a162172b6985ac2c45b4e660f21526d8987756ebf0b1ce649532b0a6086b797656d30b1022cd23c94e1669b9ede273431592a4b5b0caebf33a395308bafc2c458b5849090a9458b58496ebf2b1522e6174b0ad4a84650948a236f95b4e6e10cd31474465b7b212424849a65d29284b84d6770a79e943b3889b9ea606b19b4c6988c2c6125b95dbc1e4ed121b3ccc4264234ece4252d2a42db86270b3b864a5b0b2a4576424861288b4c486173912ab595d7e4e8f)))))
(br 99
(br 74
(k 7 5 11 0xc2425021c51619d232b122ad1de22685bbcee3396527d5a4247115a91282c98a858bbc539339ba7e465f1c22462a324c5384fd8491142485a2221562650e2772124b5092fd3439923157789f11b9ed3c84a2b2f18a0de7121d1c4e88dbed11aa911212c5384f2a7919ec378619bc3be3610d0b93888cb55a7b4887b2228590b24f113db84f2a5)
(k 8 5 13 0x2148caab2126247646e91c21c60b4f08cc4ce211938c9ca7a9b1b5bc91898c9e124e52389d1d3a44c9390d26ef1522471974919088ac493c169e8c904e29f12645909276463843bd024152f428dc4084ecbd0aa50ef4e88b4292340996022144ebbdd224c19e5e45a04232fd97882be4f220af946d3e4bd168514f7c84b1f345918779166512380d3e629d38a9c14b19408851fa8122a7e88b529dc7e9c4398414c4da388339b49d42852a75026b978a0a4c96cf4499164266b2f8992325ea512797a060a3bc7ea047ca142fa2c9187382905379232948377a4cf2c50f93c88dc2cf622251222d3398294c2454e25d0714f842e629fa99e5164d43893c15df24262a1c43cc2cf6ef08a1e4f65f1a63e4f24265e1f271899bd22ad))
(br 69
(br 141
(k 7 5 12 0x773cc24488e21ba831672b5bc144cc74c2c4dd02a7528e907142c14fb44dba3ec38a9cb09c32b21642d2b178a9413842e8a73854a1c5ba851c23a4fb6eaa6fe14c9892b8ac2413e2a0a998a95d2255070b25a4050a24438a15bb05a7a3c52d2bb7a6e4148acad8fa7a7cb088374852ba42968e4b69b2180896c4dfa4f453a94246a212341a7b760b1f)
(br 153
(k 8 5 12 0xb64f27c2952a2036190d1c3a6166e885ce5f23e5ce0713cbe53e0d3150a54a8b990c2c7db9e8f6f1ba2567229490b74ba21295217212de2d52a4ad3190b9e2a3a5521f715424c318a23a9333cdcde0ad1bb212eb9d3f5f04abe61229462be452ba6224541228fb2be44554a4d6966993584a54349020859894eee0815494dbae985d3c2b642244e14a8b516a392b24554d5b5ce2dd4b2112da7ba6024dc54ba4748f9af9212a66ea51f22de6e485a67988c7c7e85c93cfd232e98585d2a4a88a9476a690d36020731c52a315ce96c04215a64b58b097585c95b43233018a8710e2ad2c21cd5a18aad0de71279e4648c9244ce32485bece63eca570a55f32f)
(br 117
(k 8 5 12 0x1ec3152af920a1074f8ba7cb08a0ce5d20a5a1ab642163a3c4ce91c8141a1c555b2112180a55a64053d07356c4d8a3e48ab9c73a6e4551126e456867956c844b69ee905d5691513e8f133894126f21141a7ba5531f11314c825744ad84a0ab69227cda10290c152d172569b4720f309287490379e6124860ab916350c9f84ab5a60f309212a09848aaa64552d4a96f456c3012058a11558682775485d226730c2651f24fab43e5150f32dbd95a44c969f34925aa9b16c24f1f296a2a24ce7b099ce32f)
(k 8 5 11 0x111a391d49d7449d3c9f1ba8a921416ba9b87ca3ca3c850529c2c42d2a42d05a788f27f0e216f914b0508f4ac24478e14ac56df2b1fa17209e13e86ad2bc269a3f451e8621464a54cf0998838b142df2b338b7cae16957c83cae448686ad12b378be70a5456931628da718acbc9e82fc552a22b4f22b8b242486174dae905242ad1053888adbd5b632990120a2b622a520add27a5c827e4311569014ac56871f))))
(br 105
(br 74
(br 51
(k 7 5 10 0x29449be47ccdc5a92b257091271737d7c8596a46d1715348cf30923652a470522e4ae120f2939192325647c2666f937d3c3ad363b905919239ec7c82915958b13845886f48c5d059e89e9bc9993d2b4164626d3d27b430e1b0d3c75898a435b378b498a7964d4c0d279b0915b7cae132f)
(k 8 5 13 0x4e0bb3d3d87b2d51e1c41e4e2611c24ad6b1511f9e8acad83cc255a1228a934249e67a11515959ccbe20a1c62ef903b1c4deeb1095687e9c5159597c3f6f0f90f230b15de1ec7ca147926290a0aed2d51e1da733e4858a1c7c3c9db333bbac9a90b769ed3e137150f6eb0910d6793dc24485d705071425150e2c510a194b36f358a51c279498711c28509147c2666f93788b9cc84ab43890b52cac4c6021a4de76a743dad4848e242439c14de4156a792fc9c1cc9b3d85897c3489b1c58a324ed209ed3a1faad0ee848771be02eb0d237be49e93662869709623f49b209ed0a3f4a2be41a5f256d047690b7c8733bdfa56d4d15a6184cc41ee124dd5a13ef99ec841ed2384884be48f1099e9eeea3e42188abe69e7199b84f24f))
(k 8 5 13 0x1e43e5fa6f076964289c51109e8587388ac55a9f2021ce7b309090e2fd4ae5e50491c7c3891f2ba7e0a9b0de42cba3bcee1bc38b153a3bc33a0a26288c74474c2ad529bd0a19c770de7107714b0537ae4f2930e6429099789f5892b47c3d9fa6f25e8fa7e0a4ad1f093c14f22152b1fa71359bc414fd9788cc9cfd8b9411fb2f9597d721d61ed4a0f70910b3da964e5f07ea14d649cf26f56a4416b6f1f301428dd202f9488a91fa1be129112b8a828a569184d3c548c32566f42b844ce3295a12b525a8a848c65fa15398a142b66291849765e172808ca082b538aa64209b6e84138a444751142c38c6dba505017ca160a2225a93ca19096290b31088911619c50af90d25a9273f493c455a1c4e15cc54f28f))
(br 117
(k 8 5 13 0x2d4911098da467b1c445d3ac51522467b88840a6e12e90a0ade92216463e44293a4993c143b8712456e455092a705629e418a674f4ee314713783b9c482b15020f256be453cce1747938acc3164e549dd2618b09101629bc4058a227270eec537a7454e02b54a8379c482a12b90f21e4675c94c3c951938f938ab522103091224153a849bc9396a485090938593a84ba42ba124f4284f39d22674dcbc4063629b01548a57495539c80c6c53a6e919e449e0288ad52a45c1de020a6778599c85dbc3baa4485da3e567274e89e9374f136b325a4569b1748c7c20c6942922222b517452c5d4aa0c3a50a772b4721d280a424149ac8c91cbe1285084c2cf6914d84dba45d54873a44969218094926b2782c6c4182d66b010a720ce7059389510576c9cee9d1238291f88853ea6ed858f94447cc1437873429dcad939e4e29f)
(br 141
(k 8 5 13 0x26c790f62562f011bb0509b50444ca9989bb5326a26e424e8dda9a9c9e45495274ef1f10142881405097487123a26cf73103dd6474c7603234e8ad1e51f23e2b4f2b74891f15a95a9c8f94e7b4abbc5384dbb6161ce9b8484d9be0227456a1476ac46285956891299354d9ee621dc910a23ba0c384f33d15a25b1776ac453656568712926f3b4f6958a88bcd480bbc84a6a8b93e469f1363852a1d24a9e612204915044a85748d243889b52d4e0a4ac3ee571724e4853d8bb748e8fd4750b8b8739745a93d70a044d2c94ea50ee3a5418b915848a08ed153496eac42a4ee1532c8e4b50a240aa54ae9858812028524426d0add82d3d1e3f42969e4f567052820a996d360282c8426dd27e8dd82cd49092a295d24842a69a74cb541809fa53d2782d4e3e67)
(br 74
(k 7 5 11 0x714b50b4447795a484e126dcf090ed21632613614e89b31490a26226c9a9c24f7310ee0e2ad1ec1c49156d8cf2184989ce79136b50bec9848ad4aca4ac442536b596c543ba7a0ef38471c290c3b9861df115394f16cdf633c921444e12c61223e6730ca0b2411d5a4d8799987944e3e6f488692c4325366294e3f4de67122245927b186499c53af9)
(k 8 5 11 0x1e43c9c46e8b2222ef0a77c9c4f2162771012e8f25984a1458839e428286493e5e85338405de6b4148aad6129b0de11989c2479778351366f05d96a26ef54a4c20a717c9056e8dd9e838a82ef20a33a5add8c8712224450533b741c53e42d11424bf2b11138895c262a227516ec65722dc958dd4b49e670cf094d90b4448988b2d1611165a456330916e7956a446290118b090be2154e650c519c932f9dc5396e2c4f69b988a929c7712f414b21ec9a9b1132ca6241602c516e619c5f29d)))))))))))
(br 140
(br 123
(br 110
(br 69
(k 7 5 12 0x8f15e47c4c5c9335151e29452a160a54ca094154972af10a54a3e272110a23d520a7cdd3342c7489a951211b0511ac5152a5133ae9139ca1482c845491a2cc8915cd4d30110a5152e278890aa42a9dfe224de2bb351459a8da1730b99df42e4ff29d251e810a907b3791d1226b0b26aa947a4447cee578ff4f8486bb0515b351fe408a2546d745269474d41a6be6f2baaf8991e71)
(k 8 5 13 0x59c8e92275102c529485081ae8c518a8f4284f91e8528a4088f429260a2444bd7e274100e240a3d52559a8898288912e8152885a9427238c9c770514a25e0b2b27219c4f2a88f1c4eb3548823ea69113e2451e2248f24c14486161bcf6a542bb42a2ff32895a345d82881528a511e5146d12f59c76a28114b11da8d3656ff1495358a4749254ca9a9427d3689a8c050aa70a54d88facd0247c38a7c95a9c808e29b428476027f9012027b52838abe264f10a0d2ff25a4f2b4493521489c9c1c46d5484342d4c535028083d8a540d4480a4e7554e5e4f1358e8a92aa7d1eb5))
(br 82
(br 83
(k 7 5 11 0x8913b270d61e51204940cbd1e4f0e111e81279331fa5ca0656970ad35840c751e474918558ed34de444b92229aa3b6f23a93222708fd4ad123855a476466f123889127b24897a664ce372123a4bc37a248f531fb2ba8a1447847656ff25642a3cce0b38fddc404d2484f240cbc9e8b)
(k 8 5 12 0x8b56a5c4d88b2699c4d9531166292d54b0c3a93330e22854492138499a448ea4d5a6f1da224815a8978fd95e443f65f5d4582065e8ead44bc56caf22316ba8ba6a3c3b845a5c5ac8dfe3b55e4f49ea5a8ead4968e19c9539ea2d1f1304ceee674588b1dc6b4b88b4165e0d34729b2f0daed4789e8858fb0c4ddfa0d6fda6a04de15d33816ebb2f47a2ced3865630e42b9062d3672089969d462a2c9784f4e8894892e7b096cdc25cee35d365e676188902a65b4f369378ea3d6a11f2d12e8eaee6b998c329b2d909391392972d61d348e94b5ac8e6b01))
(br 89
(k 7 5 11 0x16a4054e8518695a5c20489102654b90920464aab4d42bf44d49aa147229d924b482c8cf2104a9a45fa4f23a8094922c53a83518293d4d42e4429c4cf051364e9394592e23a9b42c06aa244710e3113c8972927b12ec320225ea2a70654b95d0e248d249e8b7ec7c8289a9da3b4f64f488b94052e22253935849445a92384c050a9f)
(br 145
(k 8 5 13 0x13326634c742754e14f3d47512ff1622d4e2af0e22a96a1bc9742a7ca4885828912e4af1529f76889a567323a9725619cc71db2b7f92b8f9011ed3e85538852027b10a234ce3d92ea70f695a256a31493d144691f42a56256855c95a9714e1531d5a95a213052571d42a243b510b582857cf4f61724090a4ad6b0521335978af2ae44ecf35a094118b09256b50b5a4a575126e24d8e578378e74b136b57fd9e3a5144bcd48f9eca2a0a2066b0914d0f6714d49e2a49795ad51a2228494476a22a911a41512222410e26922226ca734847ce6a72128927d450b014f9245a92f4dd4d2b6121729bc2656574568ff9589f5cd55da3b46066f091338e94b5a94d4de13010ed7f96157c4e6a75)
(br 166
(k 8 5 13 0x38476a12ad26a4d56a5b42a92253cda8f769392a72d186bf91f35888619da757e9c426b4b3a8619168123a8d6286b26d0a0c596d3e3630c46d36c58fc0442a024684050a45d3e3654c5453e45c6e3e444ad10a9f9387195a9c3f65e4450196927a28fd24f4542911384618fd54ae58a23aa92162a52d516224f5a88ed04a09418ea144b4ff70b1484ad6922a484bb64210b0ea8fc04d22428570d54a28a95a934849c280a72245522724f1092d65e8590d0a8f9a939504b53b47694e1da934294b54bfc9b9da53bf6568923a3f5459b896a8355809451261be8a1fe88c749356a9c446a60d7537e86f49ae44bd1e25f537ec050a4bc47cdc51622a492d90a256a4bd0115352c46a9e5e25f5321634a2e6e8f202909115a9366a5a4ff076a4512569352d49b371faa715553ae65697)
(k 7 5 11 0x4de02fd2b48f90b97c144165eb512f2662065e53459111fab9a28fd0c34ceab0115b373a8811028b2de4765e2a5168f11d2228d47a256a0a793ce42e45ac07172f82d4cb39161c28926e8f5391d1da9126f1126cd44596a23b4521335102b59b884bf423d17055c85d2e4b5212475359b99482ac54f2b))))))
(br 75
(br 153
(k 8 5 13 0x4dc47656652b44e9319bbf49bc2c9395347a3e25aad4f8a4bec9bc44f33d1159aa4622a89478739945c915b78d70b9c8b91da9a99425b5f27e16dd13522a772e617392e8dd2e48a9155cb84afa128fa6d0a4244b44293cd29b085aa90b52b855b211da4acb52569bbb6be4f8b55785696a42bb42bd73157d88510ab929295a2aad84885d4c5391ea2ad622b125614b6d163638f92b9b92b1033526e1225737136dd26e22dbb6f2be16e91f67e921808aa8e95a8ad0bb0152cb47d89115ae184cd6d231d092031d9182054ab54d46987796c2dba52c44a965d1552685d52c847ea96a706b9a922dd13e8482784fa1a2d0190ae62b2f)
(br 147
(br 130
(k 7 5 11 0x12169b74918938985d3f4855cc2421926fb08544ad43ee0223cbe39c2d54b2f27cd644cfb498a516ba8ad63e25e5d23d4e6d11f2c65647c9c96a80a96a71d09b6e97219449a248fa6cde40444c7d6aaf)
(k 8 5 14 0x7545459ad42bcdd80c84598b93c90127a4264349478dd0ad1bcea2f98e4b50959d265e2e458bb55e430b55891590c7c378ed1e5721bc3be12b30f289428a910989bbc1ddf62cc8b2f172b12e92f2121dddeb156a4ca2a2a23b5127480b4eba5351d0cafd2021631d3aa1448e963be9a53523a4c56124bc56a2a22a9fb1d34429155cace296c7497d8dd2e4b111f5f29a3aa7c17315a0885708b921563497687b214b30ed23b1158a3c4450947a256a6b1661fa6f1fa3f4d6c711396839c4dfb2b209091cc3da3419d4a0bb010bb095aa04809513388a92612851fa59e2a48d4a79a486b1e43ca3489921769bb531fa6e9098acbc23d1a5883cace5e5f369092a72f212889e4398b584ac63aa7))
(br 165
(br 132
(k 8 5 13 0x4bcd68505aa2a9acbcd68f26a9bc4c1ec8d5a81054f5f14f1d4291d1de8ea3ceae90ef1a905082a046b46ad4699213a6da7547880c5495893829143c86d1a86d0fda2ddeda752e8a74047788f3be26959013bdb423e264d55322a9ac4e023b47fc05de350f23bcd23be273d42a242e8359626d8a86b1748a404243052d8f216c9e8b2560f2b18ed450ab91162c4ea226759a83aac62aad12d85a6e40531978af12db2923829e48f90857c4c5388b70828a26628f9a8b911e9693598904578852351e227417e94436a8a0bea8a9e862352681082ae4f247ac65614535bf44c4eb3540498cb5de65)
(k 8 5 13 0x6d2bc2d5bb2f1239a889cd537aec049888f5a889a2d4e405862a2651c289292ad76bfc2e65e50d01528b529e4615f2b042a95872f6ec14505de29d5a5260a0691e6bf13126ff0b936cbcafa1611b357f8529345c9b65f63458ff1fe97931769b5a644c9111345c2cb925685840ae65e2034742d6a8f57c548e83cb0cba22d2b3751e568459c277a253d0f235a354e11b2f2731314e14eff89d760223cb0994ad14d4791ab5113af8979dd1ec326a598a3cc4eeed85cb477893102a708153b0c54e62ed1df41416563bc196723bd6624d1d98d4430e3b2d8984995132a0445d04c30813c8268ca8146a9e5efd))
(br 105
(k 7 5 11 0x11f48c47e2a790ad8a88ac7d8610a2162ab923a1d62aad84ac4426462122e51f479585ca228b14130e8620335b1c563f052562025ca1642656afa389f9b82b527237f9010da3ca24204f614a5d61905a0ae485ab63f2123a568fd243050be935c88a9fa6fa08b94ac7e92d85ded1d618892e45c8852b49aa0ab9499054d515b7cae132f)
(k 8 5 12 0xe98fbbc95b7489a423bd13848fb1da42df77b0ca484ea17cde43242829452131524305a49116e90b89a2cba890b11a85d4860a1f684845d06732132ae44063e89880ad65e047a2e172f47c790fb5cac444d491bced286fb449762a24c22d2382d1c0b98ac4ced2d68e2e4b597c2c2256a225db1f90d8c3d90a748969fb2b1de3f5099790a6d10950eae25efdbdc74ca4249a9091578986f1b65e8b8a97429d137e8fd3c847131a08ff89bf51545a15124dd211128aa2d09098c4dfa8a9354561343095c748ad754e4d515849137dcb55ac7)))))
(br 69
(br 138
(br 151
(k 7 5 10 0x7723cc752c9994b0b7333b9744ccff26c846285d4ad124e454cd6361573ba24ad63c4c409134cc62c6e6a05f40b14ad46a9c486021cd2223c47abd0211e9129e2da05132661023aa3d5f212784d1c247e9a810ff7088540c84f2b91fa4153510563d74da09382ae423e4f5cd7470ad55e1e4808a93b9766671)
(k 8 5 13 0x4b4424a7a3cac15b1b5352247e833d05cabe8e8f91f9990b0d3958fb5847ddbe66e747cff2e9330af3b8af5cc2cff3cc842e4494485cc7e021018dce4215722bc62a3cbb2b23642945212b91095cabc2e55f4f8592b11ed30cf1b73cd4448fb47858572afa79358d8b35163f41408136868928e3fc8f19e6b1b0af5c88dbec5cadd132b1459a901448c957c7d2251ca3c6c2be9e34c5cabc49a8a5da3cac1230b23e4f57a3629f0b46d1e4ad1b73cd4e30511e4e5571db1b2736f2567910b44a7a5d0b909f35ae9c55e2561c49ccf68eaf738c304fa3cd40daa7112c32eb1dff13))
(br 153
(k 7 5 10 0x10b25b012223b50a792be5b66a474409533588ba441877106651e5da2051d748857d840cbdfb77222444e645cfb11d52c450a1c484a142bd37a9c2e962aaad085449390894188f3ece285b2bb6422154514a9b857d4d3776c2c214a952c45d33126a42826a538bdfc9e173354f88f1d4428692a4baa527a14347aa4a9ce66b638081034f29a3c23ce2574b5398a50e28f42c45d2dd)
(br 141
(br 84
(k 6 5 7 0x7ea6a911db21121222e98f9412be17311d22be5609aed90a94a088347a0214523d070b748ff15e26dd)
(br 66
(k 7 5 11 0x13d534dd272958a520c4447a045cb8438a5e3fe263a45290b9b9ff657687fcc441853cc6264f07b4497427ca52cd06e99a84467a4112b7fd94479497fd15ba511ba23c7f8653165ea74087fb74c50c5539ba8f18a105d28334884a9c408a51fedd20c15722746ec141a54e6e93ce267059462d34bb2f7e890cf5ba4e452d249b88127353a7869a0b760b01)
(k 8 5 12 0x10584cbc4b68a1db370ad76944295db2dbb89f4bd4f211ba468a51c54f490d23891b352161064fa7454dba910892946790ddc4fa9cba14a449444f9fe579c5d23140eec534a74288d23da3442c6f41a444058a44c195db210d2484caa752a04a29da0caaf20b49a7896c4d0528e1be933d5b92d62a243769e3b64227c8d9a92d578b3a49c49f3903ca7d4e2b44fa9caf3887516a4be5a29e967944847e575523efd12f858ad1c4aa29c41c2e97352a66290ba5cb45399e623fc172859345782840955d28d026a0c6f82a45ba73)))
(k 8 5 14 0x224710817eb14978c5988932621262fd5c296baa593d732f7e9e45c9fe4bc85ab43aae4548ed3fd09ab94728f0b0af4b27a245c8b97fa969a2e432c246d9889f23c47c05bb2109397a3e23e89272b99091f6ec1462a62089a265a5d528378719aab4384f2c518a891224b47111a55748ad0be6515ac53ccc4e620a9f079958ae8893cc4e62ff112224f24054a2a67998cbc3c89ea24419e66208eff2b54b2142b1c38875485721fa79628a910154c8496a022e43cc2d2f84d2c3f65ec5216b54492f3a4224ba25a790e24e62689399113a4a3c4d7154d8c979392a626475132c32f498fd8fd5c76a5a1b4c5216a3d16134b9890b3a4245064447ea45125d2264463e4b490d0e1610b244ba83ae84b6034722e57465404ee404709965b0ba593c89849c4e5a107570ca773ed0190aa54a127130e78992b82c85baaf))))
(br 87
(br 138
(k 8 5 14 0x368d30105ace6168fa046391f4fa44368d21b40d56a42ddb39292fd4089395c44b2444c2d2225e8f0fd3a8a597d1e1dafd64d1c23cb744a730b898b90ed3ec9a49d1e89076aa4da2e5021bcb544ce6424f0fb5c98a4ac4c68e24e83134bdfa7911e25647c2df60eafb08d3d9064bd2b478d69a23c911b6726eac4418e12a481628fb1bc9086f5496c4c6824869a790da3bc5122693849da8110977b843be121ba28313a49be4e4267a047a4c147ec4df691449747e8a4a6b3311a58a4c4888920a79172b1aa97c42c9e08f9993e4215562757d89f2268d51480b856a71)
(br 82
(k 8 5 13 0x44d8a3c9211fb0533876a05d220b0b10b709e4ba1743cc752641482b75228322e20347829310f72d0f6b5858ed13a1bd2274c5c48a224456a445da0ba7b418ee4051d0a2493793e722269096a3f482c44d376d1c4152176c7c1e5064cc793badc20a91348934cdf65d93813cca831da3b4b6771d26f54a242d4ba24297ccc49d1ba39331128288374ce616ed20244889535274cd02b5278749443b974269a490a26fb033a05d289bb5528f)
(k 8 5 15 0x31474cd49a9215a8fd62cbc2e68e808b5172ed85d2c1bd363a481469cc48488cd62e76881629514456b390c97d96a1da755c83c9bd8b272165547ea6a5d9785be13353b6421fab909ebedc27962884a3c84a227912185a22e95aa242f9d2505fa59c54c866a3f48892f7ebec2721edd2835888f24cf22752d44bb4859d245e22213477ed141c6423ed2154909a5cd4ca1fb2f0a97e8ed939538592d2575711b2749c4c9a9db21079aa84bd1f3584d2cea0da892127e9e424dfa58e2e25e9384c4d8b31026d6a26e227b769094e5274060a4146f0ceed20aa6c24415632149a3e0e2fb26a9eaab210e2475061dafb16b11399e45aa3ab199c8c4491b89893c5d8a2256a52cb5044c862e5ac4e025149111f0a1ce5932748bb60add)))
(br 99
(br 82
(k 7 5 10 0xde4bd4e5491729cf6c52143c87953a4c2f85f26e6b37a441c249378fb3b8908d7272027693cf6088925866f0b6775486f44c5492f219494cc9e6b4892f2662e9213d9513b901384d69d1ded342851384378490a23777d4c8e9da1bd118b9119993cf289)
(br 138
(k 6 5 11 0x11b0710e23da9c83b38ad69a1421440b149293089b14da14f53bfcce5485395b13968ad84a344288534a5a484936982b4db2f15b1384a248994d2691338880cbc84c4d121bc9697d5a91)
(k 8 5 13 0x46a3aad3f4a5cd456a144467a102fd1030197b144bc709e58a202909aca8a3afd22224273709e50a8927a648ff1fe8d14e649fe2a6aa8932913484a926f1b9a87fcbc44c4d8a4d48883c99512a71fe449219abb4999de568fd27b33286c342876ce3b51d1fe8d1da931fa891fb450797692f44dfa8510a1fb2f1267fc4ca2c5a883c8793d8ce9d1390e3271fea732889c5d8a890a77f838bfc1cd5a55a288bbfd8a9aa34a5a6a912fcc48895576901828a0a3a6f12f44c8426a8924c25264750520a414ba9d032a24de11a9d105388cf514193c3bd024f81ecf265449cc2c6a2163513d882a97513c889112831ed3a4d4978ad4f9ec20ce14ea26423a482c04678da154e4d43cc747d95741a7c1e63a4fd3c9a95580cbe6723)))
(br 105
(br 71
(k 8 5 12 0xef93a042b8da89244404405df3739e362828ebbc6ea3b0193a14102672de6f22a6e8eac3429524cd2b06740c256a2a4628b93749599cde1ba671bb3361a14388dd1c666b52ecbc374ca203271b51249ce24bc5ac0476bfd53210a7d262a488b90e22e6031525e4047690135c9ea6dd42c143f462a065e2b5119382d64f43448709742134b4bc9e4464e4142833994c5077c24863bc9e8598899b0ca3905a790997cac93a9e408e23fe434925e38bbe2a79)
(k 8 5 12 0x7b1bc770f60dd90aa43f523279ecde9b2022052f0a58f8c324c1536071378ed1db1558ab46ea6d3e850a91de85359623c8fd0515c9e6123bcad768710ff90aa41c62a23ab952a14295727937a4c7e9ba9a8859e96209f1be4edd828c33fc6f0fd97a0a710fd27b1fa2884cbe6a4260a5f5c8528e65f0d6294f26f56a44a490b1df09a68ffaa8713bc50692b78a84252ba6862d36625112b77d05fa15a7314a1c3014e93c4893388909554e780a14499154f9171498aa7dfe889e67a26a9109d8b87922e91a49ec84a4c174f69f16a22a7984941212a09cdfa6f9789ac241dd5249e031f0f222a793aa7c27cda1d454a7eae4251f0d23bd1c9eff9091523e3750b49d5c4553e27c6e9ce576f13a47cb580847e8a52ad491c26864f052a15ba1bb1f2469f9089317c9f95c9e0a89))
(br 141
(br 51
(k 8 5 11 0x2a42d49087182adc749d63e256692dc749d5fe8512f202a59998a13548e66a720a09ea553b15022422d45ac86a31f0ee9abfd069d18a316fa14e84c16460fb40a63670e239d024f9a95116f2b2d63e21253c8c424a791cd43c96230dbb2b7fa343a87ecbc8aa0afb14a26dbac3b38528b92965f679a835ae44bc7ec7d733120aa5a987fb748293547cff35ae6562e4c30b782c7d669110a9089aae45cc24a79784f2d420dd21d4fd41572851f65a8ed9088374aa54a1634f0d210685619db67053a4952776e9270a7649fec790b3fcef4f0a797cd4828a797cae2a8f)
(k 8 5 13 0x3c933215123a848cea834e9363fd6e092444e25b944a896e7e9152de1301153a8a5e9b10a4c42250a38c86a25ba754e4f20a7f8ff5385bd5c898b753a7474a6c2b95a415136e854a25729137cac1e4ae5890980884c05360e961a35521c42ea0c7fa122ddda894e9dc849094f41ba12e94d93526a6d4e8a7cc44d90b48c5498891256898a914419578989aa467aed101aa896a24f22235789ad56e13a8326c54dd23a501a0c7cde10980a141450ae90769c4a2d34a28091325a795aa249aa5a4bd3da690191a754eef11153a0226d224447dbf442cd462cb47daa49a98a969ee624f482a7b3514e0f34d3786b20d497f8a99ad9c419012e65e2e562758a8a0a233d3a453d1199aa40d65b9e8a782c06469f))
(k 8 5 14 0x2d477bec425272f2563f5de2d442bee7a3ec93979e484c844f9fa5c879778e22452111a4895c7ec7cbe31444ad40b27924a154e7b1213bc89addda3b489c44506264cca989389a5e9d3cbf6aa444a0a26fda292f44c538a789cad8b3114f27a594f6ef26e2d62e445529f7684dcf309202ef8ec8c4f92d89854e3b51113a9cb602dd18627a90bed3e174a909128926a49e5de5342d65f01968770ad3aa7c2262615b132fcac2167a0ee855c83849e3aa151256bbe13151728489b1f677286424ee6d2aa276029f9191f1bc9f24413e43a989f48d45bb05))))))))
(br 138
(br 86
(br 69
(k 8 5 13 0x1ff3342e6211a919e8c547c75a5e64cc42f8269cd6f11538ff4747fd641cd1a9584d0be3f113ec4fcaa8892f859f65363f415c9e47386f69a1642dba42d3505f39dc51a23497bf50b3ed1fa094104d398ebaf8fbb387359cc28d11f0b888fb1f74111f0b48a546e92f9889f7590b4aca0c7c95c756e4bcff25e2e6232b1727fc7da7210b35b85b62a1642dba14c5f0be734683da16ed2be2367efb28818b1b9acbd1f0962fa3e969273f16e234b64be1651a085067eb79088d11a5b27ab311f0b48c4c42c8ea86ff9887cbec739f31f08d42cffa487f93c1c97c7db9d0b99cc52a584758ff3149f319789522242e675509fa1bec8f9331749a3ed1f4767edd9088dc7c0a33146bfd2f23e2f91f27cfe2671)
(br 72
(k 7 5 10 0x1de1f66b9fa5c3ca3ca0876cfd2e478cc48ca63ec49bbc77a3cc79ebe42991e2127389adc2551239811a738fbac9fb1e2e1e41e4c7a0cfdda1ac4b9e4759ec959deb58ef899ce125f113a09139688f97cf208eb78d87797c4dbe52e1c58e6f)
(br 75
(k 8 5 12 0x93bbc899f73f34c8f8938732468d89d261244e3a7525e3e67a28a46d8c76a5b0b89944524f2469331a7431da97c2ece23b4b1ff4937442e122125b42e66952161cd1b133a8ed1a642c85a2d9c85a5e216ed27efb899d4a3312ce27cf92623ec619fd9e6623a3c909778698e6611e51a5f10a4751a1e5def99ec444c47976879849471494c4f2ed2561e43ca34bf111de1734d9fbeece1e51d049dbe93097c888c2c4b62617d13256ef3091198c248490b98beceab106ebed362568888f97cea13f1137ccc93a222963e98bb5a721)
(k 8 5 15 0x11f1bc8f8ea9f023e5f7fac45bd04959459ec44a4cc4a089896f1da49862e1118b97c2dcbf2b11251c5eef84a340eb2711f93a7c919dcc217c9f0be7137a5423ab7212b9889117786f12aed98a3c37855622952c6de27c6f057388ed444b2a73c84fac61244c29c2996eef3cd04234f24ac443c85bcc62e711f64fa16b18d884cc40e3453aa7c1e6420a5539e5f31f7584face28bbd110c2378611c56f310ff2e47fa5edd3092f389ac1ba1be8261b3a543d92a1ec299cd3eb169a14848c92123786f64b4c3acb52a44c58c24778be8994326317699851a1ac388baa73689f2546b14a5049213eb126aa0c4ceb1b0e20e29f5883d8df674ab4d0ac7))))
(br 74
(br 69
(br 149
(k 8 5 12 0x85b74374de851fa17d2dbc9668599c4785a9755e23e978ba6169c84529055c879988479e47ea246242c2aa1446a166730c4447a0a17c6723c8985a449f8de5a8c70f218cfc37b14f61116496a6f4287927e324be694791f26a488c2e733b843786f42c862968d2f84467e5f1bdba19c69959514fb2628d9f97c2e8ce52cfbb78b0be67e8f1be921852f222670aa25a221ecee8f0d26f62882d1d351bb450f2770b62fa347ca17110309dc8291a5f22862be4c0c14976b1436ead55e71)
(br 68
(k 7 5 10 0x528d24f04f3489a6f22213cd229305101828f22b2697c2b85e13c5b248378bcc247c27cc4279fb01384d2852269892144c48c26861a448c15fa0ee4cc5f80d0da615e1de87411050be7ba1c458a09657d0c80b25c25d0ed10ba49de263fc34ad5f652427c043c945a4a267709188a422d52d8992127e7b222f98f8ff2cb1398d5e8671)
(k 8 5 13 0x214889e4809a447e22375fe0ecd337847374d34298446a82324d22267947888c7c46d92693db844860a3c90514d4688d1ba64862a3e8e4bcfd2b9055c88492698089e921a48d380c1469a8a3fcd247cd3b5b748b8ff47e86851fe7d81767ec56e8ff4992f859050bac50ba5069e2ab41a1b4e3e67308468940d31f339844b897479e5c221697cc497c7c348f28d2b29094520b113858a324829fe69386021e497bad5798d0c5792615f0ba7bec579ba378693a87fa7f4949c4ce277)))
(br 87
(br 56
(k 7 5 12 0x49a865f10b40686175433987cd3c7677202405f29b16296921859117ccac23f2b7c9fa6f1675664e05f939cd1219d311ba551217c9e4ee3e4acc441bb67398bc49a241c94b1e43b2a9dcc23e4fd37c5c709110de892fad4a2890ab36f20b452f8b17c8acc45ba5166246c98c2c9f87528af9a7cccee1e4239a43cd1491171bead731448aac442bd24244c226723339d44ce9e28b3fa4be536fb)
(k 8 5 13 0x1110c2709e41851a45e3e81121998fd98809e66f91d67e9b2127d876b84f2408811da4542c8281ec05033920226ceb11309dca69fa888770e7859179c8b142e2261021a04e6b52f86f13d2c8f31116237893cf49e9cf33424c361091c5e72245fb457c8f92ab0b09b489734d262fd0de4850b30c44eb2b039bbd6a0b5b3a041be5a6e9d6560c283122750912f8912c9bd12374812264097c709023d216529417091128f05088a83337d9a6708cece2946e864ea613b9743a82aac4ee2047976859e56811e56a8f))
(br 51
(k 8 5 14 0x30c24b913f4b8811cd6ae10e61033f4ba343c88b9ccc20e1349bc348ff399841e54e1e4c233b387b1e4bf311662ce422d67e34e2e1c2977cc7c84885126269e5da12e31cbf3f09384cbc4ceaa31499b4dba46e5aff3090904997d2d848971a73d10b4f999860253c63848d1b334bcfc62899a5d1aff7d83cb4c4b873a7f631a69ec85023a9617c83cb4e2e61162214f6294eaed8f9dc2d5662469e1d45a87799c84538a51de66f90913acc65e1dc7507599a62d32622c6931b7f871484769d475a5af91f2244eab38f8fb1fe8fd243edf3331f61d5220f6495ac6e7e9b07ccb63e1d482a5af9378186b32d11f0916a3b4b52dcfc8f91127e8146ccd2e0ea6f10982cbd8e23c7d8fb9988f62d9c5249b489d63611f0b212750e137be4379021be62c52b22d46faf8b51be9e8fd25a72b)
(br 75
(k 8 5 13 0x1091c2a0a12f9049349dc30d09278fb9fa3e47cef1f73f2ca6c0def93485b2ca1412d0a122751fa6f4487d90184924ee5d111135f21de594d9093b85b09b3d9650a1a68502fb0cea44cde890d276a12772ed7c0919ac2e4e216175132702da872795a3ede4ad1323c898d395b9c34ece215f240469d9c48a127ccad3e2d47747c9ebe4b43ac8dfe204f90ed699392d51a8f11e26cfd34c9e424b634c9b2c9ec829767e0ba769ec5292242be63f4910b34e560d684b8412cd60f4bed34490925a348be358dd187010f496d33b8fb2e4358959a4f21ac6f69d9c698489be9280be50a1622424b7d8d34e60277081aca5a4b6de3f4358b68d9fcad1f33)
(br 99
(k 7 5 10 0x7ecac30cb13b9052bf499597c234c2525da14f13969c437a924bd0b17da6849ec6493f21749388c90d664cfc77cb496a270910b7790921301709ec898fb9f8fb1be5a7144a4480933698ef1a41852b69d649285)
(k 8 5 13 0x1df1709fa1a6c388779f2e11de71448a73d88fbbc8b98677b19e43b8491df4d4449b3d84fdbc9e8b1a4be50b091365869a0e279163095acb43a8a4a6d3e1ec778919ed3e4913677888c9e8a405c3675a9491bb1720a6ec04a29c2b505aa834940962504425df3d0b14fd262e426024942c6c45c76a7c6f388e71c536212a4a2e1a4e2890f69b5a88ba029f11f4249e213014f9248b8de0e31f3c92f84be50aeb1c223ee1449310c31030521cad1e06f48657490ee1dcc21bced3bc73b388d1bcbf313891f0f73d23e5f1bc8fc9c378e180844c06cf3309f9c51f42e8a2028f84d256a10b3ba7c7f89b4f98447ad4384e66f1d64156247e822e509172618084ae92b10d284c053e4ac714051e4913e70858cf5de1bc478df3380be50ad3))))))
(br 68
(br 158
(br 46
(k 8 5 11 0x504fb07da443a7906dbec2448a2246c48c4e82c72c27d9092468210673874f2af15e4851611eaf21282901a69219aa2dce24437913479219aa2c909219aabe82b718e282792041edde3bd3e615789f2836b1bb110d28145b149699216cc9368c32126d1ce61df43cd9d2e041c9d2b77c255e2661cea0c863e42656a7096cce7f0115fa0a429f897cb541b0c4d16e12424bcda25c79269331868497e56485ba09f88c5c4bc17e9a8f27c25de22c42cc5091419894184cd44bb8602d3)
(br 60
(k 7 5 11 0x1b43e48a7b0b95b85b16e4523e4256f4d4687fb4e422429fa2cef47c5393f8995b69addc2491de2941792c98bad6e5047cbbda65043be1239e62c528a1415c61428f91f26f15c9a47446d3f458a557c7f122471f295c230c5bcac216821ed0561ae5a616e4b1f65a830ade664d02dcac4ab912ea7468912148d1f6970615b94a2dabc296461bcb58fb4ddf11)
(k 8 5 13 0x1841b51e6913f4ad030916e9123e4f8b98092b47cc51b5024914e4fd2f958b74892f80ce42443da963e4d46ec7e7e55c619bb3f426571123a53859c9c9acbe824bc22e7f111278d8b969a169e13564c6c42c9df65e49fc441731169a163e27e9725e9f8e1aba2c4b8a0c9d6a2ccda4fce1458b7122b308f2b96c6b6116e27eb73bd6b391414d4c50e6b78493f3151685898e1266a193f899414cdc28b14b5b86d88abca0a6616a6db088bd1c9fccece27f33adb4e424f1014280e784bbd6ab78d87c888ad6128d1113e612854b88563836a5c446567794ab50b91f2efa082d5417798622424c92e49b1262180a15a66b)))
(br 152
(br 60
(k 7 5 10 0x10910b8dd24a38ed85bbc3891b4590915eb795846bed099f8ed085a0c2425cba42beddf130933fdc28889f94c4bec620cfb2994489906937e84b14e279cc75b4c42e667dabc99933699f68538d5411da588b97bfce22837d25c39d163fd063bc8d5b9447da8250507437e8779f61df7d28bf5113a9349994184827a3caf3be16186d37f8eb212af0c2958b99fa2e2622c64c5c57c7ceb4765ec5)
(k 8 5 13 0x186c70c93162f1b10b09054a3c7119b4c6495e50ca74585f10aef6287594e8b34c5055229d171b27e778d3a2d7caf2697449d4bc2848bb4adbeca78d8fd1277ebb4abbed5e0a262a1612424fb28e8fa5e7e51d1f3fc8d8ffa5cd4384fba3a3f3f458b716e84c9c7d88584a5c38b1cd604997d28bbd2f09051316123f5da25c49a44308ae49e164d7dabc64893426861fb3f09f437d93558464bfc6a2861b90b28d049a0c34162a2cbb131f61759242c85bec7d8fb63933699aeab21))
(br 128
(k 8 5 13 0x31d1f29a23e825ad84478b59fb744ce7f5518e45c504a0cfd8e161b3ccd2e6125a4b6872721a1250ca91c2a194f2df4328935165d2122345aa3ca0b247d9c55e3747fd2c848a9a098ea59751650497a2df216b4747cafc247f93950e3e3252d2ea2e920a5b0abc8d92e15d5efb0b7b0c24585c27d91f29a1225afb236376c3412ea2e7f130861ba8b8b75ace46e933136b58e9c55e29c6e9f74323a3ed6a6eaa46eadd1623f1716a27dbb336989b1277db1c5aa661a5bad335869a2cc90d313f16f13b0a2cd2dd2ec842dd2223b3f4b91b11ba7bac3fce6b72189b1366d222fb0b64d8889bd6e143b7bece24f578b51f2619a461ae5a613ca725e4bd1f5782ed8449bfc488ba6d9fd0ca3a3e8d8529845a9c67eb715529f3fa1b4d1705)
(br 110
(k 8 5 11 0x3fc2be464fe4e1231139ca0cfc40923498f838a169109327eed3893f21691a4d849393549d2216e69dbeb31195c1448830abc52c772ed9c8fa2c93a3658d5eef1264b92d4589382cfe83130624fd1f10a23b3f38899cfc9fc4ec24f0b712889bac5b8e33fa2871349751647c8f89fa664fe6a1b491914999d686717d93c4444a1c4d20e2610e2fba29755e514a2d6c5a8d755061c1461a6727b08c325f0ba2cada721)
(k 8 5 11 0x414566564d4459a657cae0a4d4459873911b15f2777845ace7f4189e1438923a08912349f90b418983b656718284fe4e25cd74115938902a0c146a29b41282534717d869c16572126d2448e7e414619b64249ca0c849198649e833f89927127a092782cfc4cd161e55e13d53217d8698d3a1a2c15efb90a2248ca3a47058f890a228b10b99b4c42e66af5b9e48d854cfd2e42c54b0da66b95d54a092d49e860ef4256ee1958698f2b922e22e2eabcbe505731f1a6506861ff0928281b0bbe5e5048f830a0511081a49744fe927c9c5f6af2c21c5115c838cb41c5115ccadf61c511222a58fa2e0a30c7da2c25a12e11474bd5e2151b1fa24cbaaf77849bee7e2158e38430a1497ace5d45d0626c5)))))
(br 92
(br 149
(k 8 5 11 0x14938c7c47b4c4691f4bd02970ae9123e479524882dc7daa51a27d231b3992f4442dd05889c28569827ca92367e4fda7674b9ac938e221288a343887588abe4608118a71a4d84408e226c844fa4e2349357c460a3f4712caaccc461a17210a59792185b844598682839c248fc7447b0e7b11699e47084fc244f9c31b398ef0fb9fa128d14d3ed1b674b86e9c442e2e8488f24e7308138ccdf65f07b48884c8c0d491bbca71146829d3d1e755783397c850a684abc88a1217d86730858485f1dcc293212b3a5da6b1)
(br 59
(k 8 5 14 0x23c3388d23e366b1ba1ee028f90922edd39917758589d51e8528298870881848733bd1f889e67a4260a47c712aa3da15624e5052a430dc2779e51e16e759de7949b4c1e4e23f511222b101668282cf62309468792c49cccc4469f092266ea0aed47abc52a3e294588a090958cfc8a8d08f9994a811da29662479e4758849deb1c2a16fa1a685216b484fda66b80ccc9187998bb6ce9710b6e88516e8d26a85b7626214529a442e722950a61088c7d1a2231f199c60a1c230a143889742b4c979c31305ba228d399412832170c7cf28b)
(br 41
(k 8 5 14 0x44c44d1644e8f1b28e9088dd1e27352829a8abc4cff1a717a18b3d04ffa593548469a428b9e469a422bcd38bac68f311624f8d325dfe2967912e24d5eb177c8c1a6ff1f640b76423fc38a16fb58ccc8490969862c1490d560229453bfc8da126798941081a0a2cef89cbc22698d2d6ba389f287559987534c97358234be1defb3aabc1de5f40a5d6214d99becaccc40e246beeab652aaa0b842bc77a5df625e27233ccfc2167fa166245cd310b698d3779e65e15f230af9788b9fc060a21669d9c445ba38a16751234cc234ea7157bec24d5eef58d3c9f9de3bd1e24c1233cc5e228d578452043c9331edc277a94b393e4267e425de8d4b94d0f6504ef2ac452246d2f0694688d489134093ca08e1899e5163acd30867309777c8c24669bbd62247111de11e6b69c06ce490e608d34872811a66127a2d0b3d)
(k 7 5 8 0x8b12e708aa2669722d4a791de4588b2dc3c9c28f26833a2c8f2aa043be120bf095784fa7ec320b094b9130f65f45a344c4f21cc3da5c92135405a69714111b1769adcd641480b4c3c962414d380d3d1e85))))
(br 98
(k 8 5 12 0x23c1c488c260a8d24695a2626cc237a0429d021b4614bc8da57051ec3b9c51ac72023889b408af24e6f47a26a91064786ea9c6ea3c404ee23d024910647c4cba0b63247fb4d36611f61a4492ca049388d63c4c98a02218e121263c049244c63b8463c05f32f35a14295920eec9808a71a453a3a25f0134847e0335474e28d11e11f1b14a47cbc538accd4e31f2982ed248f11ea795a060a10a98a9c46b8447c8fd069281053a0a8f1c4bb2b89a2c428eb5382ddde854c47d8fb778c3a4a0477b84ee14ee1388eb1de3bcee1bce2d31f23ece2af49884abc848819588598b4d1e234418978bd4f3107da9ec20837dccc4154f47cae9281095be54e4fe26e10de126e1469c51679)
(br 110
(br 56
(k 7 5 11 0x162a1a5a9b0b71f66b2460a23c47ad56245c9112b4060a58a6ce71b0ea24d662a4ee13c58cc536eb1022d67e262ed242b547b4c3a91e484b74d829a44ba2345f0834d91e155f67558abc404fb9f8ee9589f2673f13f7d90a772792b1dc27e46cd50b3b93e2623e8dcd421cfc8facc469dc8ecae0a8b)
(k 8 5 12 0x2bc9b1de9711157824a6d2e8f0b7418fb4c48ec051ea90c3478af22c45cfc3d83da2d4e22d06618288bce429e7241622973591d10628cc4958ee2910b41964778835789b919ec3ed5e1dc754ba3d628d11d3bda611e32682586b23554880cbc7511e469644053d2e936d30b1152b5478b1514692ccbb3f4b89fa7b1f11f53cac4f6031322212188cf49e153591a52b2e935168114e2a469478a4a043acc4959a4b2117050a734d1616e77a9c2dcd28f17cf415c618e88d0ae8f2a9dc408fb9f93f90a6c9e26c184aa2a481478b74d89b39c6c12cce971de184979f8810d30147b4cd6851161df0b0ea97a5677acc7d916226af1d5de25f3312f98c6c3a9174f85a3ca60ce23e223ed0a6b21615e8d9ed1e330c39890a2bc7f99c42df711589d53691))
(k 8 5 14 0x2341f2a915e8d97a3c25d024888120aa6a44a6a350616e692346990545a045b9052da44468971055ba2d022f47cf43251e0973491b54a3c28a0a8b528578ff4ba3d024144155e4ba3d1a7716a528c94088d11a9724420493211927f8b34fcce0eb3f8dcbcd61a434a347da0461a460a9b1225391e1028f3b857a3c204929b2684185b478d425d024287da3d5216c6b469de26214698c33ba344444926a6e0a0d67cb84779dc9b12e4d9a4384ba1ce5d3bd4e498b54784929536810a74b88f5349e4e43da5cd68d0baa68815982b9f2e147936910d60e71b779a60ba26cd335c24927ca167a5920a0ea469a4e1aa84fe8627e4d9a9352875553c169e22c46842a2d1e4f1525d3b89fc6c16aaf16ad3aa8d335c849386b2beaa46caf2d49a15efb9fc153671)))))))
(br 130
(br 147
(br 128
(br 66
(k 7 5 9 0x11e5beceb70832067a474599c47ba373d2553659c1c67f5113d20b4d12b5121388974688dd54dd18f3f248dd25e4fc8c218c78d8c741cfea250c4dd0424e473d7cbec53c4f86f27a24e2484a1da431e5e1a4594fc8ea20a5a993e9b0659c88f8e9c5f211e4f2cd6ea7)
(k 8 5 14 0x5648d5041989129ea3350fb9f86d15e779ae0453a5c42d41b3a7a23417d72973289730cee67061b4d2214144cfd6a4fcb91870b4ba3c538895aadc27eafa0889908908b536a243ecf673a04821dc30cee8d2544a84dbed027b12e8f3488927eaf5c924408815287b0f6c307b619246195e9734885b0d2218e4ba9c1ee5e47b0cca46c4bb0cee282d316a5c9245a95e16a9b36a3c5c8b924add133912a25d4e0de7b12e8f6188122416e6144a956b1112327e91d766a96a2248c9fade7a25c629069d3289325c48d417da74ee1865bd9c6196e9d0c369a5d125d15e5464631d379f93f0ae49d0c4ab1c7ca469d9089306f349265a0897b820e6e6f7ca747c8dd2cd3627c9ab74f936a4586315214743e4e7130951069d32b1d4e4fc758da91cd454c5b94347cfc2de7e9bb6c756a71))
(br 110
(k 8 5 11 0x3ec9f19c34e825d10b29ec246848622d313634a3d126d27f1d0673082544830a542a636c4521a1a25da1922264209fd66df213895df6af039becbe1672ad04ce4ac959ee2221767039b0e6b112e84f89fa8cd4e21861f68f19d840da8f76a567d9c53634c64c44889a68f02fcada65d2222a230e726d2c345272a2a56ce7144a44112246fb7ccf48ea044d922224d68e9c6a24dcb792b53d56220f74793f3709f13eed2a71f7bdcc3ed479fcae4219c219cc8fb4c34e3aaad5c8f8917ccf68285)
(k 8 5 12 0x1863bc4c9f816a8d9fd84bf0923e23f615796759d049191314f23588ac92285a0be475869a12857c83ad4b510afa0cac25df62272f84cfc95ce5024e47ba3c425f2850ba4299217e3ed32ceb748a244688d23a7ea26ce24619e6aa0bec9c8eba9a5625f2363a9d02254811ec8992337abe224ac4682fa353a651514e9397cb0c96bece2c51d64795e3aea625c9e9114f5daaf9f89116112f379fd049b9612876f9fc85f61a64b897505db3f8f89f25c13f0ba08b35b87dabc2d967092fda44295e599114f834ca547a1452a5c7dabc92224ed5b91d2bab09f6af2fcfe56b9)))
(br 143
(br 75
(k 7 5 10 0x524a4a6c69a2c172c314195a2da6405373f08b11a856e844a3452861cd6c69fa6e03510d30baaf11622cf63b4bb494a88914a488a5244f7610892db3f69976022bc45c749fa6dd32d0f9488ed584912ae30c8b9fc4572fd1da7c86193f45a5461ae45c84ab74505bab945cada60b542c053721)
(br 174
(k 7 5 10 0x23b2b27c628c9388584e32b30cb49aa7e399da4fce90a545b1452a544ae7e0c33f5a9c65a3e44ab7642af18a22d724ae7e16f3882f9eeb73f12aa596845ae44ab7642d30b97e98a31480a6c6616a9f8f66ea3429eaa9f8a76ea16a20a780a15f2444951015252ad30da7c87fa15ba8d102529fa1ba9fc048124b1426ec57c9356e896ddc9f9f9c516f7)
(k 8 5 12 0xa516e911227cbdc295122233d3c89f17d225bb4c222896984492b3f5a86f5b9f2af06f46e922e935888951725bc86ee2aa9e935a4937a0c6c2be6a2de82111a0d5657216e895484f77c87b1934f5042565ad311d369022badc41a3490862cb6c24056112a61c868617c88a6b4f469c67e8b0dd9ea9e1415ccaca0acd6e3f47b101376a31b11a6e8fd7c99dee2dd2b2829e93d528714049ea6aa5b48b70f68d9f885d4c858951a6db416ec6c2e51af74589fb74378a545ae44593d4056a2a69fb7501a8a25a68514e3f437d25a61bea61a6b7959411ff3511a48a035309112241d267a26f3d9aa2c38cac54516224712a285aabdc8596f216e844b14245fa6f09596961a0abdf273)))
(br 149
(br 159
(k 8 5 13 0xe958cb43a53b410bdadb6169c845c8daa4848b4cc7618e95ace415e9312650c933bd9cba3f47ea04579dcce09b62b24f6172d31d2485120ee895c96aaf5b86992d27d8a102471dcff5ba24a3a262de6e282b790ae4578c533a55166107bc8447a125b4d89ca3a88ae5fa173212221861de8b216e9725d69a5c889d208f4992145869c8df3494a8f746ca196eff2429f6e83dd1648a22fd116d308f45add728516a30e5a3b4b531e42314a4bb474ad67216af712630d2248d6ad318ac72de17c88ba56aaf0f92351d4991d7b88d2932da3a2cc23a4f92426d1f2116c390c7489a461f2b18e8b7d0cb790d250a71)
(br 87
(k 7 5 10 0x2722ed245bc4c48d0248e26c514ae91110ee61242fb52888b144265e679186912e79242677ca54525fa34c51d1a5f2dc90bee46b923a222a0a24678d94734c44ade42dd05f5a8fb7c91b2435d0738dbedba71)
(k 8 5 12 0x850de490deb716f2d122dd11e23d4e3f56616eff6ea2c5b822d0b35978b50de2de42610b75ca154a3fc45a44222ff5ba15ba6716762885d2445a22c552b1c3493e3e448ce2c53742454a7c852ae50a8f18a5c89f968b9186a5282dd8d9418e9be9e46c2964210b0991a5422d024e4e2c52c224d2344845c854ab912161b765ed3123338c57f8219ec6e9cd3e2d44854a85478c5085218e68917262c8cdd378c548c6ea97411a66ec86ce217212cc5063a10b214f9fedd4586299c42a9c316129f1224f50a8f091918d3909bdf2f7147468b9235ee51da6234d3242f71fa4688d7bdbd3e1a6b90b18ebdc28723a4869cf51242c91a3a8d2c28eb4d7223b4b74c24529ba374b91c9360de67186dd28a426c29c8bab969c865e2e44ea3a9689ac8e128d0fda49d2c72427e92145bddfe97)))
(br 159
(br 128
(k 7 5 10 0xa8a722549b08338a7e46224428e29b90d643d96ea51432cc5ba250a0f715e8f4492f4ddb4e31d2de638912229b4b8639c64202451a67a8a1636fb1221f62dc6d1c5272d898fb9084e92f40ce490a82b71225042d6269ece68e8d8d840adc5bba4419a624d6e8512f7b8ff499c63a8b)
(k 8 5 12 0x23691236b7236c308d8da2c22c426872f8e88b2249d1069b08d2a34b9acde361364251b512a29751e46e912e50445cdc23516116b90c928337a8b74ce858d8c718e8512a4d57228e954da5e4622ca1a149b90bec11a769dc9e1129113d96bb44d4f6b52f852a542f9119eb158e4d491d2c4698a234ed3b906eb1720e291235121f68d0e2953b8710ed96891648f51e572129c83cadc7130a4d5e24c23cbf2d0b39691d5cbf52e283391396288d282c575cbcaca8e2352d8886e94c5ba2522570e2428852cf437d895314629c65a2e5418ea4d1713))
(br 145
(k 7 5 12 0xa48a5236034723a4f56a26b1b2029abde6e9f1a64f58a0c5639a72d2127dc6c54602f7a4a6a26ca889b539378e8d30e246df7554fc0642ff09ecb58e297017b913ae88915e26e92950b1546933d5756a0ee4dd24579626398b138488093d0dda899d0b1b7dcbc4d5d24dc29ce911a247030134d0b3d8d8af18ac726ae984862b1d01292244a580d2e5b4f)
(br 151
(k 8 5 11 0x2bd033510a53a6c09b42acdba3766b3725a2154a1fe8d09b42a6a3b99dbafb0854b5394d84e8a545d3c52cb58a0717f88d45a44a78854d8459848162a969301141425f24f461880cb6eea518af96381dce75b1869ab76362545ca345c9c45c88162cf41548d4589aa5a8b9ed049e93d0e36108d9ad0512b50b92569212b494d51226ab915340a251a62c25d71310107ba125bada5c30d0adda483ad8a7494fa48c5a8a04236854dc054b1d0ce0c29b42973217490dd4dc6df618e2865d52b0cfb0fb2bcd21030b50ee6710715a8f70ee97618dd7da6e0321)
(k 7 5 12 0x74a5d532929b9ff1325a13d63bfe260f747a9f0b1fa22deeff9bc742bc57ad6021517bbfe6f210b716e1e53e0935314e8b529844fa4252462c054a53d674b96858549a89ff1309fa983886f4fd4ea259ca0abe8e295497f82d5d66e9244fa168b1ba4095342d4b49a7c06721164446ea2cc28d1bafb1ba234a0ce5d630cdd7fc4e6a08b6eadc19dda0e25250add45a3c59a7e6f1b)))))))
(br 128
(br 158
(br 66
(k 8 5 12 0x44c469a622c75ade27090b545c84bad6f211a61312b91323d4e4f28225ca74687b294895a9aea2246758eb2b9bc8f5bc9c8ba462469735890a22974d9231239fc5da61ced31cf215bccc16b9fa430927f13a888d45bdc27e46a2e261f23e66646a2c488a993f3f4ab4e2e59d5124210241246a29b26248b4c4da2e479418988b91f3f14e2362eff35ade36dd0ca247333b839a25fe479272b72324f372a7094d91b2369fade2646c39bbc8d93777884a6c84bbf26490dd7f888a9c9accc9e8b748dd48cef0efa8893d46124fcb52464fcff22a6e669731c8b8b5a8833d4536554a0b1dde374ef08d3099c4488d1baff33d256f1b27e7c9023751e2a29724d72d3358546aa6927e425534bae43485724c927ca3c8493f5a97316b235049fa836d14e8113ea09a6a227d337ca6c4f8b59f81b5173f5c89b27eb947b4def1d)
(br 90
(k 7 5 11 0x4bc5f444458ef41a744fe4e70a543852a4751a6111749d6e3a66a22c1bc9b9c93c1bd6e610af9cc9d4a16e93d0456e2e11b4b485d335849532473f3bc35adc7b9332fc463a890b789859c262e38517b0830deee11d7092ea222dca56e89d2664cd3f9b8f74bc463a81)
(br 74
(k 7 5 11 0x654442355e5047b69a2367127425924684ed04ba4ce225f0ce0d284a5c49dde9d5392488898a7f17699171ed1a8b12e2bd1b339119891b13f30a36674d93f0308cd231b69b74174499387b89848b0c2e9844922e360af30922f91227b0c28d0c225d4a11e6f48bbe232d)
(k 8 5 12 0x7b22e22e10926907bb8a74189133a42dc466222d5307b54cc31170a244de222829709b2dd12e94ec74999163ac9b3988b23e96282f74844da23334b84ba4ee13682dd36af14e74a2c11e9b578aeadd164f1724d8e730933137411291136a5d023dc2667b9cca64245ba6cc25b27e48dd23dd3388a5c27e99d75d27ba2d1a104458f744d2e27f2712770875c9d6f13b092449d09708a5c4c93ade825d4ecd44588b1df4b2783dc447b966910998dedd5ba2cc23ec20537334b84bc444d877cde231d3685bc4c939de5b9744b89774c753a22c45bec45adc9c861a672f199335b9171b116175223dcc32a6779367b30c465aa5))))
(br 150
(br 74
(br 72
(k 6 5 11 0x49d1b23ef70f6ef25e8da227105f45849e12fd0be37b4c3abbe8248cef889111097e86f69d34f648c91cccff246f92271138a249f9fa24f4906730cfdee9b)
(k 8 5 13 0x8fa9c47aaa5563630c64aa6f911b3b8a1dc5128b8fd8c4b8dea187cc7def2713a45875a168b2787b4b875a7e4fe728b46cee1177115e45ce47ea5d131324e2bc9fbdede22cef8dd3c17c7b44a9e0e26f5783d936692252e0ba378c53d9a43da2417ee27c9c53a1ec7153c38a24a585d3b8399dce21c5129d4593346c8894ba7ae28b033209121ff65459744fc4ba6e426730cc409e7c9ec77618677d877998779137d9ecb2266331f667308266773099d5e174fd0f69cb147ea24858fd2dec53398516a524e49d360c34b9dc31513226a7649ec418af25cc33fcee5f226324ce1ed867511e23da63f48d25e7b9de268b3483b8de9722c6913a3bc6f399162266f349ed121dc349d68b0eb9a9fa1367724274abc8b9f99cc309))
(br 68
(br 90
(k 6 5 10 0x4d5ee27f533de8211339a4e511665967e30c84e254d3f1d6a9bde231d1237b8b78983dbdc5b93f9183dcfcb325e4f41b085bc845b93f91d05d3091de5b8ff1ae721fe8b117531533f3de22a5)
(br 82
(k 6 5 9 0x1272443b837a44ea484912f8c3484913db1c18626af0ee30cea30cf629d1ef72668d85b9525d9084f18e9fbfe262a4709ec174c254dc5ee8b)
(br 154
(k 8 5 10 0x97748e92664cc7a4f38e543f521a88eb242af5bc742be3e4fca0986c78987b09789b0d2318691d45eee10a5d6ee21d35b2474fa08af3ac6612e5d0efa0ba4bf090e9ca8e90e2505d34b0e2f78e9397593926f4b29e709134bc898fb97dc72a3f613439fa2c1c43a682a585f3fd876d3489714f7bc4459d048fa860e653a08f74fe9e8b0b374b0e3a12e7ec7c9f87388bdc23e8313488a5db429a8f3f5ee4bcb73f62749097c4dd653e462fb5b7e88b11e9774d061275)
(k 7 5 10 0x1f7210f74bdf2c71117c890ccd6e4458f5312e579238f857c4df73f11e7f8b4c744fe3a548ff5b94dd23ac14e624bdd7531117bbe41f771a1cfc9e8b12e64a7e13fa0a4493c24ba2a622e7f1d15277c6dd22a464a5c2c2932de122bc2ea5c49a2df73f898d316f3f1a6c313f7d996422a45b9cc2231398bec748a91ccde34d497fb0c5484b9a44b8f954c76861ec3fdd2b739a2eaa75))))
(br 72
(k 5 5 8 0xe28f0d31eeb33a9331061672f85b754a0a91d6368fa794c388389d5ee9b)
(k 8 5 12 0x9f0ba9fa4c3296a8f1212187490c7bb148a2ea2c1168f7bbe43598a1267144d0631489bec8e936b5479b44d86b8e9163e5067507520cb20ee6d3148b0e933a0d520e93e4de6507b2dcca3ac379ed1362a2cd2226fb075aa91d5a9d213c70d8463bfe26830de44ceb538a7c755d3a8eb0d2759a8b31073f5a91d44d8a8b38a74293238d8ff0fb4ceaa1a66a654b8751c425ceba982ba3c2ba0e7e6515b25d1e770ee0ee32a3d2e6b89827cfc690f6a712e54a3c9a96a591d63fc8fa687b30b14717b8348a93b8612c88b389d4b511e7788b9f86186188cc425d36619171daa88b18645c744588330c266a6574a343e4ca48461a46f74d8fb1747b8ba754985916a752a433832c851d0fb3b953134b95e694785aabc548cb21418832dc5b9d42e6777bb144b853278a74e823def534841f73f89a4343548a73099516a5))))
(br 142
(br 123
(br 66
(k 8 5 12 0x25f59a9cdc22e6f4112f1b5162058b3f15ba591f2e367a088f8a5bfca7334583ad6e1225f0921291d06e67707ecdc3b8c2544a649ca927efdc2cceaa037be553336e86b1164790447aa56a2d4498de1be46410de4fe4627445e166ae12662cf3f9abf6828924e9192746e824265e2a2ff99888a124451e9f9b8a083ad8a759bc244beb60d6d304fc8e92759b8dd09f554ddfeb59fa6c49cff9ba6a4ccdd25e99be6aa2d4775349b92711737a4b749793322e6ef947845b7444ad4266dd7ca6d4a50488ad445c7c9bccd771351168f9bbfe7f4f)
(k 8 5 14 0x14122c07a89549d49091a4d88b242a93acd447eba23e97a082049e8b3167e27e4d6ceff47c3fe7e30e5f733b8c514a1ba52aa4ee53a2c53a4c445f229dba8da783bbfc3b8619fa353667092091d2e6a93d048493523683854492f2831b4d8448c54094b52cbc97893a24b64ecd69e7b2925269a4cda62669b49c369165aaa449a4ed3aa8b515b99d36964cc8d96d4da08e12a48b0ea3e55245d3c2d5fe2a53e9b9ba3c9a8ff4988f11f5d3f4de225865783794f670b3619d430ceb3511ac54e829a9f3326add18a3f5354485394e9f374584786f0b68f209374fee6890af47837a24359128f20d3c3751e2347f9ba3feaa1d66e8f9fa6d6a71))
(br 116
(k 8 5 11 0x3ac75cdc9a94d12e919d73546d2c5492f57949759372114a556a642c85c266a25f534d884a631714a1168d116a9a5bfc73a9a296a71fc288fb745c553352bcc7a7ccc7788b4e8a909b548f4389022cd169d0a9978ef9bd94ea4cd4111ea0a2e23516a942ca48a7aa89d63bbd0a26cef0de19cea45aa54b1b112556462469ba78639d441a82b78b891a1425e6e25d2312f3746cd61247d4f10219d0add0ae4bd02112831d497a04a66529e102a96e84eaa55d083205537132adc4cd656e94fae9c49a85f9b88f91c6541a35173f)
(k 8 5 11 0x91c9c91c6c52893c8e1214f271499f83aa1697094bdcc9198e5453323c2675542a96374f109428c36e92312f2746c479499f9c56a2247527f552aa45d4b4d18624ec3116a7aa92f08b6eb9c5be873f5a9c44d84dc6d27978977f852b750904b45ad67e851099f9fe29c5392442536854b9652d5a66bb9c844de963acaf908af0ff4995f26e44d05d68b1161c48fbad12b59f89fb74ac8c31faa744cdc11f3f9bd063713)))
(br 126
(br 74
(k 8 5 12 0x13914b85a3f310ea1d63e7ba6c9cd343d8614b87dabc671ec1bd0230a5cee3ed13550f626a691a6814b84ddee974d87b44a34888614248fa22efba8378c23ecf7531f62bb7345cfc13745a152e3923653bbeaa25c8fb4c53911459a7559c822430b9e671f15f1708495e9759e4e42513a5cc44ba66468aec7c7dc4c4b8f68d45cfe6a65084a22674b9091ed020ce21566204f7270913dc6d3615f17212a5cc53f5551222697204888f69b2251a08b9a88b379027b2620c33185a2225e4267e57dce26971114b837a5c8b9a884a748b3d88ba2d5542a24cb41)
(k 8 5 14 0xa4c9d1b14984a3e4e4a72729fa128926327638853144294b318ddcc2876584a3e4fd1f0a947c6d1614a4fc9bce50944b1d1f0a19961242484cfd8f270a57d88510a45b16831bb99744d41eeaa719f863abc63a362372f2bece8b15e29d16a52962748b53a5c2bd2645827a2caf5c89cabc2ba2d073f057cd54a1927d9173512e41d067f6132852e133515e4d67e1173508b9a88d9a6638547bec57a7e27f3112e8f32d04ee26335052eb73564c5c9a88525c2932f8d94e62fb0989948d9ac249391e46c93a37739791b1279acc55f411162bc49a2e8251c579d449a2d6f7d88d088d56622bc8b9abecda49c46cd6133f44c4c3248b4de6644ca6a7e186c569c7e7227f27116538aed4ebe1ed5911a89698a6a9e6f1f9a862825cca629d67f2746e82f7))
(br 110
(br 154
(k 8 5 14 0x14148c1dd4a11a1d34f459947385aa2ce289b7c7c44ca0ba5378f9230c29bc7d6b3f24629446b9c9f95e9794c22efe186b67712a69829ba55e898b89c9dcd32727115e27cafa7cbca996314b6d2ea5d6db97448af1528b48e9ee98fccc4fc57d74e2698254c2af2a68b4194e272612a4d30b69862e6193f7dd0ca7448a512b5d2ba2bb1f69d4cee09538ce4266b538ade4b904112af4782fa052e1035d458713a89fb4c51cef5d4a9a454e7225e1622caf0ca831028954a96c23ad3721071908830b536a5e7e42c4fcb09dd2e23d37210b34b8715aa7e953389b0c339a244787712339ae8895aa55a647c4691e295613b81c68e7d9b48fad512244388da8920c4c9191e08d30d74b538a555f2713ea08a54589fa44a50ca1c56b97448a514a952344a8e29114e54c64d04a68ba78a90898fa2c3dad626f7)
(k 8 5 13 0x24f591539389fa5ea948e3624f1127e2a44fd537da165f1b4d819cc3110de7c9168522242d3f8dba69f310710a544d9e4e2949fa5e4fe4e8925e6191677898a714a1c52a7f9dc4a88d7ba92505379fa263e4bca7a833f04ac466222c5bacd4b538dce44492a2d5d2255599c88b11695286b53892f564216eb4fd162a5ef5346d0a5c4919d44fd16578b59396f590d222672a5b0c841de3e4de7e1d23a4a4a240e295be9de731f17d0a52dcd3baa26731708162936295d311998a711a892fa777b9374c4388c369ce422ca53ba634b18a2a54a295225d4a8a16632f0a5546a6f78d822e164fc4fee677698af4da547d891a7ce70694596e7dcfc8dd56e68503ba2d5254d6e26640a5cb722ea9b087d9531b4da96434d))
(br 123
(k 8 5 12 0x2820469ae963aa166f3f0859bc849b8a0d3c7b27dd627ca59fc447588908947ad67e2b68f08b759c643130a890aa529a8987b1128552d4d9227f5d2a253cbc5354e2a669ae9ec1ed8a29e7b4488d24e5369e7b268b522e7ed3aa846b0c52ad4348b36192227d6b4493f0c338c4d176116b4fa7e9b9b9274e49b14fa8d6c56e66273591221237da7936d62456189bac5a8b314d1622cb58c52e875b694d3f3fa0c7c544ee53a12426ca15e3ad868254509212137093ad949c91fcb98e47c75b0d04f62baa8d64a098a9fc253e136a724427d3f4dc251b23)
(br 144
(k 8 5 13 0x7da9428830abdd242ad4c914a7d8d33eeaa6488fdb50948d6b431d6638eb5ba9c7da12408fb528d33ec22d0a12ac31ed76aa2544aa15927700e28b4ad75d225efb12f63b250a15eba91f4dd2f5dad89cb1caf1ed2f919371cf1f1cf090e78fa9dd62aa0fba993edb439f99436aba1c44e8fb449a429cc34e9a6951d2a51e9920e33f0fb579a634e4624e7107bafdb67e895a87dabc16afb579a68f15e63a9423f552ba09f1f45b9e661cf1f53bac97c8c2956b3f32d844c4b57388925f5b478b516ae724efb858b5272d31d761131699d6e72664cdd6a58f84b95e5bad41950a1d4e95ac267e9b)
(br 147
(k 8 5 12 0x2a6852133f48c91828a74ca4fc4ec2d09a08759956a5d12e25c9e216122464f12f91ce53a4e55e3ec4bad49f92f3ad4e9d246afb08858e68512e3ac7341a744b8c2af3b8fb0f64bad438b0225f239c85d29c4bd4f2342a745bc249fa223ecb747eb22949fad482af44c4c4494e34d920af370f6895a89895575c7c48ce2af26248d5e4c53b2f0eb44c91abce34bbe8914248993161a74388859c696584586467789d74ea2942d5d70b2bb1115e48caf34e2e2be221f685159a7923a4c5f1a34cef0b515e8d89c8e728916a759134fc9f9250a444b0c8c4fc9eeb15e9bcc6ba384eb0af89c8e726512e579a6216672474121615d5e69994c2619dece95)
(k 8 5 12 0x2ce2d5174148c4296616697538a8a956a5045ac9e58d2e314851525da0c4c85ba49545c7c324a0ba63e23eb095d4e51b418987b48c469417492b1f5acfc31ec69f8af23c235173fa5844b1c226df3f97846a9a53e7eaf31dd22973115eeb1d242cfc8b8e19f8a5cc4eb0c9a9cfee6772b658ceb97870a5c4bd2cba2bcb708bd2d5e1d6770d73f4ba35d22d50a89898e915e58e5f131273f91c2419216ae7b0a943a4d3469922a67e212e90e2c7ada262e2d4c91ce71141ae9d42744e9ddce5784aa2cc9a68e708bbea825d75cbc1168d4b96d136eba0ba63e47d3f27ee90af184ee15f4f4f93f84cbe4733)))))))))
(br 136
(br 158
(br 66
(br 141
(k 8 5 12 0x3dae42e4d674b743d8d63add24dd733509f9b8b33ae6a4dc75b74539d2505d73524839a2474a0c3a4cedda8a6c27d1211f1d5c93311f4119cb3aa7176eb4c4f8832b867262ff23dba3ec1651aff08244a3c63c4c48d4ef7a8864cfc375371d23e7b0e648dee8d137449ba8f12a9f248b90e6890f68991b3f061226833111a19e3e2051edd45b14105316e8dd47c98d3e8224684cfcaabfc3cd3e3a2465c830ccc30c5dba6b1e51ab7089a69416e86e95c9f698c93a42c95a449e444b4ca2234e914db79e4b7b4e2eef)
(k 8 5 14 0x4ac359f31d08d4744fcac939b92b7da2c0f3318b8893e43e59353262b9089a89f33795b4c254c2256122131d212f94598f210f234d3e27e7e748d327d3f9195708b5bcfe262345cb4c46a2cf98fbac375f22d6121f31f75951045a5cf9afcdc20cb99fc8c759f735172278d6dd4685c88fd0412e5737449e4a1bad6e0de44b7430be47f8551b88d9fb1d8a294c593f2b15a3b11a47ef2105124fcff2d93923e8bde413c82899bb741ba572496e3c92358ae5a73324615f9fcdd23469230dab909f91ef99b93f91b16262b4a71f2951124fd72d326e44c7ca46a75686d5ca34225f230e7e2b2c79853f9cb163ef7))
(br 75
(k 8 5 13 0x4c45c9b4545871d11a1e55a2626191a8f44cb47793347496bbd5a34cef1dee940870a3c7d9a6f923a26c2ecb666c34484248b409f277cdc27f3356cb51b450d3459333dd86384848f71c25db7b0d1209e4fcd709282224d73305b4de3af746cd429c8b8997223e26e798eab42569ba2e663dcaa90d86b9698485ba814d8791927b77a941963e38482478f92347d88d70cfcce1371f758dd5048f2429f99c8f90946bac90a46b386ea35175d516be48c37c7c95a3c709755e1dc3b99c4fb8447e6a8d9984ae6e6f27e7b0ce2c879186624fd530c37584a343da7e29ebe13e5d57bbe5a950816e8ef103090ca30b852a3bc8d0de3dc6b46a3d12b5)
(br 57
(k 8 5 12 0x45ae4988ad4f8b9499e4989728d07b24d7229dba4cc7b1ee185d25c8dd89dbd1b351261378e91d515f2b71de4d9ec898b7aace5121d71b2be2d88b70cb499ab675884986bb351f23bc44cde3b45469941d6832128d7489b23409f3346cae234eb84921237378eadc8991346889a363a7b44ad47b92b1ff333dc8b1b89318e8925a7d861638ad4dd168d89b1457862a7e462428dc4dba7588fbac48e3ef72467b88d7587cbdc8fbaedf5f09f70817cc28b46ccd5a23458831c7e6146cc4468b086198c6eaadd23e46bac4ccc2314b2315433dcafb7be4ce25b3145c378c553c8c8f91aeb1c2488e14598b1b1361f28b89bdcf695)
(br 48
(k 8 5 13 0x11aa28919a9ec24446a2e3eeb0d34589fa2cf6a511a11a23517352d5d6e904da042dd3736a367e0f68d7cb141068d57853caaa701ee9e5574a34a5458a548b744b5de759ba3a4475d2af126795b8424f746abc8b3d841cfc13e26af22d8a2be7b16e35845c6cf6dd1e4999337d87916e8b23ef79bd1435937379863155f26cf72d5281bc46a0d5e69adc279a64848d8e9ed6a89116a18459bc779e55a1164896246b743cbe4ce9511a27e69a2d4a42446cc4f74b4b574898a2c2cd22a52d5ba26c779dc6388d3397c11aaf8b93f0b690abe5631c4699c5292647670dd46a2d2b5d262246afa2896b4c8eadd4a1a67b15f1d5a844d6e57922a50699ec57c7512b56e937266af2b24fe5a4fdee8b628579dedd4b4419622bc9bb15f205e5f4699d2b39)
(k 8 5 13 0x2e416277579169508b248f609548d5e5aac4b68d23e918dd4594148cb63ad230d345b76428111f9f8a096e62256462d452ab477a565a791332f91648c598d72d52a445c85cac51a0ce124eeed2d48b4a87b14b172d45a9b42e8294925d6996e8b448a50de19d3695488968899bb1446912968810b13b9029513e36a25da2042e8da89254deaf040abd2a15f1d44ad41ba26e6528a357226eb94086f23e50cae99b4c3dcca4dcbac544a2c2254a1bc7b8ce9b4aa449f39)))))
(br 110
(br 147
(k 8 5 10 0x9b99c8588f5558b1b30612257b7cfc1dc8f2b92b9989acad3338abc7c85abae7e26e8916a719689b2568916a7157d649698630c619052e578752bc968eb59aa961257552a64dc95d56cf1d11d32832a066e53e3e27e9595d656ab107325e6a27c53a876faa825e6aa512e698673bd54398aa94ad34bab63e14ad30a537abc576aab514ead95c849a8de46d0a42c3d8de955a8ed0de1672b9be6a9125a37ad4e657c85cb52e244aaa248d1da2d452d55131f07b1ce6a224a39412ea54de2aa897695d5f13)
(br 159
(k 8 5 11 0xa52664d6628d1de38a544d6265884ad55db390a5498e9295122c441ba51a1c4418ee552952a61050512235d73589826cea184e2af09b30bad2a910834d840a5b4f296ba0e2830d32788f8992a899cad490874b0c8daa8e98e889883a193c2aa7dd669a14958aaa3b2b6991d44c9a9ac7f91d899dc51d3634dda2256a759685a9d490a3a81242d31d24aa36669711fc88aad651da19350719cb4cba187430eac5234176864b58a46dc52a2042153f4310230adc3093123b6f46e3e99a35d21274316a47e3a4b4b5ae9479cadc4ae5ac52628e8710a2389dc959ca36268b)
(br 153
(k 7 5 13 0x12b16b370b59ba3c9596d12f2d9b8ad8fa942d28d5763e4788f11e8d5788d11b1d09b8e9d52e25d4a25a52a256a22c7f9374788da6d4b1d42ba42bd3625d1e12e8f40ac419ce215f2b137751432aba69a0af4dba65a2bc469161de724f1168511a974784bb0c47c2d4a95)
(k 8 5 12 0x45d1f22e8fac44a9174488e838a2d1b358fc4c0e64bcd62657413f55459c63e1ec4fc5c9b0b1a3cad5e0734fcdc4492e2728b15a9752c7da7210b5748f94a8b558a4624e2618b3148c8b92713b18aacc4a9c4dd64dc1d6aab169cb42aab6cae5a3bc23517559b89bc7422caf95d568230c2963f2115e45ba45ac4e6a29f412168b3144de273508babeb69512195921045c75d32b44e6a2271f3be6f6f3994d11f22eb7bbe57412427788fa691d09f1311e77ba426e4267aacdc50475d55d23ae2645cff53f27314291d11ac323e77d045566e4ad5e2963f2109b4891753d1f57871294921c4c545a5415530abd2a5aac6731b))))
(br 116
(br 150
(k 8 5 10 0x12b5b94338abc26683578b745cfc45c95add5e0c38bcde9a7308d57a9a164b508d257555787145cfcc27b08b0f789bad1a0eb46a2d31aa9312569986175abc8b4a96b5d133418b745c2b9bc37b0c266839fa2c4f8c722e6244d3327e3fce68b8e9d439899a2e8ab544aa430cba4789193f9883acfe56954d8612d4b689bcfc2555f1330cd49b8a7a38459e4614acc489845cdc45c4ccb1d468b509f5acac48e264ad373cb1c46945309da1d56a7fcfdde97)
(br 142
(k 8 5 15 0xa92268111f75d1416e611bceb1d75d5792146cf70deeb549093bc89bac7797d2e2634f28b1f4599427cef13e3ae3e8b398f72268b23eeb5484d68b1f3bd2e752263bc90a67753dece0ef95c2446dde6f3a89894f4f2171f45a1441a122273561895a275f242a92de8fadd173f15526d433bd0a46d21263335484cd53454bc8c4488f11e753395242c4f94a9fcd45287344aa5ee3bca90ad4697c7784fb0d5289638a92cc4acf754d3499cc42350a225533f459211093a8ef3ccfc4d6122a6672b0aaa35160eaefa2ab52f37)
(k 8 5 11 0x4fe8a216858dcc4909219f8b38dcac5a93fa289b0ea4dc7d2e23f4598ccc7793f22f4d27e2de4345296de22d2b0379ef4d52852a7f1b09f9fa2e8a8954921216225535f0894ad53334bcdc3dd36214a915277a5d6250c4da149723e5caa53f230c79889b2128d22681759093dc47abc8faaaebb7913227312c646eaa11a44abd1f89bad521d62a643132672b262b5845bae271f4b94522e224b954c4c8f91354cc67e08b9f8717bd143deb62167f0911b85a941173f8d87322e6246c33b0d4aa90ca48490d84562a495a7c959ee8dafa5e6f35)))
(br 98
(k 8 5 13 0x55499bec215f240873184579162944d042bc9fa2c578f4e214a670a533a2cc32d0a5958aabec8b94b378d8af27e3da164e5544aeaafb1f24092b15f2708ba1cc513417ed9c08928cd61254853cc63611b98d05232472d3fc17d073f6390925a548e6531f684941939410af17969bc7d85324e8d96c8d95b3995b46cb735476822948ba565b972464fe5a4b62e1f2730e71ba0cad5e55d2b31c54c6c8fa5663be45491a153357da5654d2b96cfd1713064d3666113414de3a10b370859bc75f21c35522430d52a59a8699dc298cea99f8a54dcaa94b35044cde724e5338ebe419d7229cfd1627e8f26e8ea7e8b0f946a121c516ad11e4d456d5f2d849864753f45a2626f7)
(br 152
(br 74
(k 8 5 13 0x11b49c31ec6758ebae875a449723624e127311eaf93c4c48eba21242c7279246a0d770a217271679388b9c956aaed13e1e5f2117531e4859164bd55da23e1254cf95d4ba87cd1473679985789309339a370242d2f137d857a7e932265767e4cd3e24e891226757d5c9392ba18c72bd26efa0bf4309332cca727e7b4da1603b8f69c947938fe7e4dea6fd0c23e43dcfc61bfd2e2462aa617c99d5e9b0af27e97ad9531ee8eefac95f15f2725c1bd1b578ef4bd6c9b8af93c2e272d)
(k 8 5 14 0x3bc42d6e2aaa7429e50914159eb67f9418fc6c4b64e599411e63e1419aa44a99fbac968f2244ea0a749dfa7942b1c42563478adc2475c2c8f3a8fd1de7cc250a970a9c2dda4b496a825db68548de424a91bd04fb9a8a9bb4fbaa885bec93bb50923e938fb49e7e49cf3551f6504bb353292d3ec85bb54aaf23e638a0abeae15efd58e1208fcd68b41758a9c7e363f5439f90b96a2caa9553c891849412831f8d82128948cd5d64b92b256931f64b8794999432aaa1525d11291236fb9aa3a755791b0e650d0b44d04328575050b44bec4b91b708328aaaf47ce67945ae48f94747e4e244469231f758ff638468737e9e485846cfc46cd6bf092172d4b94742c9f9fe8511e7f8a3adc5d9fe0485a3f5d45ab44989112e65a28d319d338e8479e51d21651d4f2d0ca244479e423cf2652f90b96d155ab1))
(br 92
(k 8 5 13 0x9748c46dde2dc8dbbe8b4112b4a8fb08ba553e44d1b37a2bf43ee424fc9fcde2625c46df7134693f27e8d88dabc45c7d3f75c4e8335056ea6f72668b8f8b19587783be731d162a3d145ae8a9adf6b66529a25e6a8d9b91b48446d35f647cf721649d1b77a5425d622c9671d2b690cd6836d1ee8f91b539da47cfd9c825636ef4866e3ec7587325637131a625d5a3ee9a2bca0c7dd7219a9414d5211daeb0b347dd691c4c899672c4126b189c8dda25d4eef93890bec90b4c25caf34e9b271a6578d352833ac446a569a3f5671b9592711393c8ca084fc7deea924e918328bf1f1532b1fa5c4751a1ad5219c47ec295a5e6e4d490a875112e5f1fb2b69b0c242a957836c852efb23a186ff2868f0fb7ea5c2349abae8215df64f1fa3ee86709e6262cd137b846cd451df6fd4aa2e7f55)
(k 8 5 12 0x504fd1411094ba9cb7a2e272d06576822e7e3ee171396a9458838a2c973282de7f13a088bc7c9b913a0c9c47e7f337e8fb27e938ef3ad2f1396d143fd1b9593f49d1b9b89f7b8611d6974fc9f93f6393f2252efb908971ee4bd6ca0bac638977d8fb234aed4d4145cfe273508f768a50a53087d9ec57279214b496c8ce69528a8e92d39a358e48d1b13ec734c27e361f2f7398f927d8e29b1b1f2c723eeba092726ef746e46a709fc844fbf58efb42849dfa411ee3e5fa0c2351623c9965aa72464dd278fa56ed25a0613dcb54a2272d1fa52cfdf66d079a89a60db2d06fa9bdc7791a7953c752e3f52d11b95d9c2dd4e5765a4fc9b9539fcb5f62deeb58e3f2111d759662567e1fb6b2ce6ef715d8f91d7c8aed05d60717dd0caebdc4b5f6e19fc4d1755)))))))
(br 132
(br 98
(br 152
(k 8 5 11 0x2269d0d3458fd4ea5422e5e44d37a085bd05fa16f1b9ea149a8fd0ef9e8eb3aa142b4e67e8f68224f4196a2493933a092f2ba49da68f569271eca1a2423644ea763a0cf50a790939e44d9cc448a0cace62252797a969d7e88916e0efa0adc649a620e4ef99e9e420cde4f54e5052f8d8894f5d7134294422e5a3ac459d6854a8338d3429ac5050a49d5a799e8f92374115a4288b9fcd451e4efd9784187b1cd5a8d10a950de8586f16f0b1793f3ac42ab66e96a2e2661)
(k 8 5 12 0x3c8227274e889cace644c939e44d9ce92897e87b93f09e3ad6f3589a241d735899137b88323d1d3cd247796e4acf70ef44c5c7bc4df33d428c93e422d5aeb12a4be6e27e8b2de5610a9589a247b9233ae2627ef78e889a2e5a13e4d92af90b742895399134fd16897ed243dd1219d2a4ad232573396d84578c72f897a35d60f78984fcad1799a15f33d30d04a58ad3988f9a87ba163a31d2b2833518f2d8992f09256c9c3dd0b1d7c812ac9127474b64f610449ee26ad23608947a2e268ea167e1e44692aaf079398afa593542cac31e5e96c4e46e1))
(br 116
(br 154
(k 8 5 12 0x39d0b27e8b27e1ec4da249557c8444c73d35124dd13759cc3ad164d820d17410c281468af0eb28273c2cc28b4ad7439844ce68946a423bcb511e810b585a624093120cc28d0c240a555e17c9bd349ba9f311132d512b70a73da35174b13e4088d224a244ede2ccce26c89acc9ba273f48dee27f2124689a7f4113fa084fa628da59d5d627c8f1310a740d049f75a3516850af9792f2d42bdcf211c873c84a74d898d2d2f25a35cfc4fe831d7791311e9fcdc216269310b311de4fe6e498730ef39d2d23989844292314e8ba0a051a97)
(k 8 5 12 0x12b13d5bc848584dd6d3f9587795e2de7f311ee2de7f2b89890a6295a6c95bbe374113e224974782833d44c6dde1215aa256f3712e5446f23097235622828111616e8b569e44b83bcb7a09e55a7513612eb112b4bd05de65a290b13e47a17373bc858b177d142356250c49a17373bc42cef56d16827510285a2d0b1d12644e6248c7b16349d04c225c3b9234ba54b55894724d31025d1693a0984918ad4fdfeb1a18af25657c855d1332ca6139e4253a5d362744cc44dbd167508d29a893993d90ad56e29aaf13f1534491a24cc35b89a5c254c70ea9789cc5df2d))
(br 86
(br 154
(k 7 5 11 0x9fcbc2672fa0a44a0c842b6fd3be5e24f2f3be262828508b4a90a61708adbf4ada3cef166758854bc4d234916e73913ad9d625444a2dc212e8f1933f08544c4e4244c34913a0a35233d0754b80ea97214ca2de826906f3a89734b24822e22168b13697a099424ce62149535875a4d3f89a34c25048b85f9e92389a352331)
(br 162
(k 8 5 13 0x8908e97d1b5d095988b11db31a5b4c909131a7213c88982bb4e4331a59132268e8b71d4709eedf3f11a97bac859fe4ce973130a2c3dcf648cb31166f0bea69ee9634c1ec6f7e8c28b4aa44698ff34cb7919f6123a18eb96d2e620ea897789512aeb14b9192318eff9597ed6385411d5317e846cbc63bbe267311d1eeb33ac75b4c69a2723a483dd4521242545631d9e8d308b3cbac3ad6ea72171307389bf66285216958891ee70cfc7996897cb48589fcc456fd14b9589196bbc2c5268d898d33ac57cf29f95f89cb646484a8ac434d62ef1a626eef589d42a2b17789b8f2ef32cf63a97)
(k 8 5 11 0x137242898f34124212ed3589921df1b1d677c4e833d095a5d622dc4f8b7909849b9a6b10a8b4d62ef9ec744b88dd06262830b14177cf4f2237370e64bcac9791b89d2463a37317e8911a68b0ef4891345d2c699412cd1661216778917e875cbcef899cc47848bbc8d8991391a5e5a2c432b84648f242cc4708b10ef89cf4ca244f3410f9a9bf425d3e1cc8b6987f93f91a5d6211ed31ee8b83de4ef9a79bcff1f32348cb70a95)))
(br 92
(k 8 5 12 0x458eb3985ba2c245662569198bf69644c1de912ea3b4b5b4ea234769ec25d025d046c4e6212bb8d8502fd32d1422695d061625c29b2757d05de1037111345cc5fa9513d4ad22093a44bb3144cea1265f52e5d112fd3287319491a54898ef3292b4892e5da087325c950194a3317ec4d1b3512a4883acbc97a6ea7cfc97a46da504811fe27cc4ca44c95a451a44d2b1133dd03514d44d4c3317e8f72c469a427b9654fcd358db41cf514093712ed358bbe3a12f512a20f66b46a04a88eb5b8b748d04a0849588f7698b35b84bb9c5992e5bd0469aa2b177c767a85)
(br 74
(br 152
(k 7 5 12 0x24f6512e699ec698d314f3ab24ff48a3c448c2ed0f627b6509193d3d1f4d0b13286987395a459239cc314757bbc73b4c27b65b0c9c44922a6bb726282af13557b9c3914d93848a255e0c989cb52eef3a852d5f351473ad5f131224ba3c2f91ed3459741a6237419a9851685216a190b3e53539953978912ce363b42bcbe29d434bd0442d432bc50d2e8ba08f622d0a89076cb52e3e50a3b52d3d9ce26fd)
(k 8 5 12 0x8f1231868234eb3611a6505279f8d3214f2ed4d45a66a46da626b279691b0deadcd682fd24612f58c9c4dc869a25c13e9193b9e6a4fd2f1223b9459f885185131b7ebec3dd1e5c4b8bac5a9dae12e88d42c4b616edb08a0a2c75cd50a26a70a349acb47ca369ad05fb13093ace8234c58bbdda23c3acf7131c34d0ebaf87ba3a6a2c521a6924758d31d713a58eb398e11c2a6c852e1934d939745952211a69d049234cef2e94d06a25e26e134c34e2e2969bd364eef76e4cbe34c9fa3689b85162c464c85f33d))
(k 8 5 12 0x17444dfb4b00deef2ea5e263f47e9de5d2da2dab710b4bbbcba11f13195fb4ba29d45f5412e9fa0bafd32cd42368b9b8d324cd609b279964208b2799450c73778279cc3ac4fa3d2d6f4189885839adc5b9df45a0c4c0e6ef22c3be16b7a0cd5da0baa2cbc51cafd2d2e5066b137ea1434e42545c23e4e1b0953242972e9210e62ce967b1766a1cceb1b477c741cd6e59d043bd03610b70e68177d356a3ec6b14e29e82f70ff8d90629e5611f3f8987944c9bbfce627f1375adc4d682d30a71e4a2488b4cc4f9938a8a7f354747c9511f341a49418ec9d2e544a8d04f969bbd0b3d))))))
(br 126
(br 152
(k 8 5 13 0x9fa96c315a9b8c3257514ce967912d4f899cde3a18f7f59d1f0f96192d76ace394a84ab4cc31477dc9e5f0b1da1da89ad94953856a7ca0bbcff9692b5047f826a25deed288a92b2c50674298107344aa6b6fb08b2b6a9448ef37d065e1da27e174b1fe5065e3b48f9d5679399d2b1b26a8fa1602e9e5669726a8da2cc75388b25c2764f0b768a5c744ac93d4e16ed10b4b9539c93f62b0e5a12a5d26a54a2430285cd512c72169712717d63d1dde0a9adc6e5e2544990b3da255e7318e29e3622497a4e7e8b7d89712e8f1ec479e46109370dcc2e9c211ee13c885309dc7687949cac22cba24e3d9ce56c51479f8a9a2d2e28f270ae49cbce6ad2365791b9782791aa93b67e54c22d1ba4cbc3ed2e22d533f1492a76ba382ecfd26afab85bd5c42c9c49b1c2ce96970ba49893515daaf77a268313)
(br 142
(k 7 5 10 0xa70f239a3e89a2c54626e115b8da7f4125a22d269a89ba9dc22369fa6b13a0d241ef2ba48186d342d25c225652cbc7b9de55452cbcf795b4ea2b910ba49331bc932267b126578a5cae668913a3c87bc7d2b69a06a21ee2ae6f0b724d173f89a2682c5)
(br 150
(k 7 5 10 0x2e34524e4d6275909789adb410e644d167d88da2741ab9272b71b14122e36f72e2a0c4e561663d8eb1b4da448f84aa454b2a229e92a52ce3614195d2c504a09e4efa59455065f498b89a88b9fbec9a917a58fb4bd442168b1ce2f49097ad95b9f90ba4d0626ad13944a3645c8dcae9646ca6c7dee0fb45eb229717a6a26a246c95c5d1316e61113379ee82c5)
(k 8 5 12 0x3b457bec5047fa2cce14a677dc6c50696505f71722e386aa25d1b1f0a5d06b71311622cfb9f91b1da4fdf713a89132273fa0822c9fa462e8dd048fbdc4b8f746eb631c9722e7f13b08a0c5c237598fd6c5062e8d8e15663e952364de3ef71ee0614b94ef7506b713a4ab446ea2236fb2a3170a28da49494a82968ba8cfc8d88b0cb519fbee26b91da2541729795b0e3e4ac95d4495937a0b14638a2a1699be49fa05a6488af4ae82958b9531228912f599179fae421445e7f3713f64a06a22547b82fcfd168925e5567e81a0b162739))))
(br 124
(br 137
(k 7 5 11 0x39e2eeb0a775ab44bd3f42a722f12a4b91f57854bdc7ba5c24ca0893a2aa451682b79f90b217417ba2c5b8894792a22ea5256723ec4ad14e2af90b749f88baa857ade7a45d5a14aaf30dba2a3392b44854a16e8b16e7916e8d9bc5c314f28fa9dd623e0ad37b84c59ba9c62b0def1d)
(k 8 5 12 0x50491b1c4790a30d753928a4cd394abac1850a6388510a614a84792a5adde48d4e85246ad3cc9c4f5a6538d312ba2927123399ea544f68a2bd26b1998b734c2bd6e225a6a52b634c69a2493a167b4590b741e58a27333988b734c9bb764215edd58c74484245a7399e8a51224dc91699ac11e7149ac5ba3bc489de4c64ea55683991a4ad6215b3d98c9c1c66223d5eef12b91898ce67a5bcf64fc73d2449a673138b4d2b2d16216e52d164e3dc97ccc3ed1f4511eb70fb47a4c8f8fb9788b11e85a2a96424bc1df314a9e429a3c1c423d16ad3a81dcf247a2d2ac915a47e42b7286959c2256721f6971f72756a965b0b))
(br 142
(k 8 5 15 0x48c27f3545c7c61a824b87747e466f0a74fe6a8f14f988af45c2c24677a493f03792685a0a244fd164fcee48437d05135f548c32be8b484458893095f4096723e7521445a3d53419a83ca9c9f84ad3f45cd5ef3715222d0a22c26c6e92dd07563a3e29c45c7542d6c4594a9d8d8958c71369707196aa67e752dc9ba5a0be712720f285a19451a2967525a892956e07128d0c4adbb7154a2e673114e25a8d2f9ba23440b0c61a144da5626d86754bac45493f12b4f666a55b85bcf44d96ea7918a915a5f0b72a4549dcea45cca891369796c85fe12bababc9989f2bdd652c2a683490af98a9637171ee4093152b0c5a66a11ef7a492b13edd90899adc8dcd45496e2a6368f94e621ec39944328f61dc429cca28922627ce67515e8991e46c44da5ce8115e930dd478653ad5eb7a0a2e16e9)
(br 116
(k 7 5 11 0x11b4ae8210a8f76a5a30e6aa92569b8a94f8f71873f48c61a375518622489c8c9bcfcc220c8522e61a267ab59a88316e5f13d9f89994eb7a585adb5528925e5aff2862bd1f22f31738af2b41171f89bae820c2af0f7a98b311fa29de9b417684fa0c8f13647a04358f73ba8a8912b7bad46196d23c9325745a0895bddda851525c91f15f999dcce13f2b7ba5c7b91798931287354f8a526b1b8fa2dbb0b)
(k 8 5 11 0x27ca48b7cfe7a9512a254e6ad1164c4ad3c91b47849d0e7e711354489345893112af46ec2a92625491f6984fd2ad35888b0a55692d1a6c344cf470a5a1a6514b58648d5a4b4a5136834acc636ff12d4596e0f66542852dd4b79e88527a4c50ae1049a2cebaf85ad9692714a873042d05122c6c2a91167110a2151e214a0ac28f5487b23d450f73538bddba1bb1b3aca48dd3896570bdc4fd4b0939fbed41709651f67b38a2c44a62137b292af7a4a5d5b1311e4ac95c4dc21e54a0eac924e3ed27478939755e650a67d8da4d12da3a6a2bca51628f11e428a5959e47295988989e42950a1c36f4ba3c9889397d4a64a831f568eb0ee8b11697077a68894288912e5f95893a255aa50da215125888328a8b38a7c9389394af78989721422ce29f98a3dbb0b))))))))))))
(br 75
(br 92
(br 130
(br 69
(br 144
(k 7 5 12 0x29c1acd24a8cf32d845292f4091f27cf624c8f9ed0a27c3dd2534a945282bdef2b506722bca592a048531c644f8af254c647c8f93934a94599d6811028f8a567d0d0a26a41df62764a6924a81163349ee2555e6347c2c8ca561f5261f63eeef2f858ff256a1cbc4ee5e92a3dee2332f2868f4968e2777744497c947b8f86f06f329ed3ad3)
(k 8 5 14 0x1ec3dc64126726328e44b4c4563e4e68e1e435ce489ba5268d12a4287b2be16699847ea4a8f87d26e8f99e324dc32bf4d3bb82396cf64547b8ca1ec8f1934e5e15e34cfa7b0393ea3e1626ea746857a34fd15f0b08527f35849fb2f2727e907ae90b84c744d6ba256475ef5d9c857cac33cbcb37e8a70de3fd4e6542c64819d27e8a73f4f629c8cbdd0b1fb88f7047934c64751b370fa328c647abc4650ab3a0a044dd07928d310b194e48f94324da73f7b83fe2630c15f6389d065e5e4b38fcd46989f46cfe2b010a3c0d6b9b842c244f9a73f928b3167071a73f1a6144b39ac5411a65124ce4de32fd8f85b4644566a4fcaf9cbf4d313e194a71d25357a365711))
(br 105
(k 8 5 13 0x12449a3f3b25eeb42d2b12f298eb1d7219591f232514e9bc2425d8f827e97c860e525618fd6c8c9214fe3f3b3d880cd44e4d2a585b0c42e5e42d5e0ca1265f31a140ba937582e97e16af95c2442e2a122fd9789127f1110b0915e9fc5656093579622bc57cd61627f014ed84958a3ac6ca44a164e1ed2b13a8913f50e0e5b6565d0639795e26a42e5e5f15e44cec5d40d841ed2641eb71190bec93825707af87b1ee6b979078fd7642144376435d2429505d85a448f88324f41273212e9230ee85a44f6612162f90b3ea4d5e277212546b103486ba4a9ec0c65f49a4640e3e855883db0c9c94c37914499033dac49c9394d55393c04958af75a07214e84edbc298851f6573b0fa41d0651ca6fb093b18534e858d8c476029dae9ac97ade4868e2c458d7480a767a919ee7f25)
(br 133
(k 8 5 14 0x12581c648a925b1d2427c5987d3b53f2b58e4e8a88f33c3ec7c49c76074118649d2f7d8408b34287c2cd02539284bd0249bec20481a143e3aca72531c849c892c647da356230e021cc3990649bec418cf3b85d39c96429d24a958ed4953e4950213e3d274a1b0e420f2514c6b30732569176a7e822054b1f4c333d0a47bdc44e760ee612cc939292724df61dc47e9224c418ee61b0bb4c646449bec52e9254c932cc3098ec32548875a0c9aa4c3b88fd1441c9dda63a084ec948387949bee4218d1e1dc1dc32a0dda63126195f68d3dabc939134494526f2710321b084792197d84296b397a16320cb45166add04599f44beb69313e7b89f1ec93208938e89f33c5990b2719f031268da0846a7d279ad9c81885598578725d215265f95921059a06421268558d2424c724acb340d864b09)
(br 126
(k 7 5 9 0x831daaf1ce25f2b2dacc3d9271272b5788d9b92b47c5b59d8449519498f61259d93f7d82fa4e565b5782f99c33cdc24e121065d769ad669104684699cd63dd863e3ec57cee324fd095d44566a27c539eedea9abe5711)
(br 70
(k 7 5 11 0x1bc9a93f091194e495a3e7ba025f7f9019a91f1f69593f0788b0c4761213f4b40c84baece0328bf2b57c2457bec9d8b110231ce457c465681a9cce2c4819038c8791037f8beb195a9d0a9314e1644094f232b71137849a232b2264e5234e89fa4e4e650654ec64276021e43b9f6b149d9c9230c0bcf2a707d498657d8631e54eaf0c35884f80a76767b)
(br 49
(k 8 5 13 0x33c6194f030f61edf610cada3e1868721618770ba831da18a427b4f8769873b59cfc0f6659d876a4b2f1272375945456560eb419852a3b42562aeb48abc9595e9182be56929852a17417e2292a552227d03257114493f42c242cd0227caf41889358b31126b9589f33c768b383bddd61270714a41c831ad3f617d8499bc3786f49cac20cb167bac53becce41c53b0d1e0a527648abe8e11f2b6796c359077dd8c5399e578ee47e0e0ef610a73ed0252db657213d8771bcfb30c61a121871d9586583ac43c98684acd0b271262cc6b3c8418de5b5786b23a504d61624fa4d1d81c2427cba28a5d599418ebdc206421025d59abe56204909e41ad3e3388347c9df6204af05d19491c25021025d14aa3c94f32115e4789f7dd8cf611cb1061c7e4e8187b3eec6791670905b84bdd0b19)
(k 6 5 9 0x1021f497a06bb2513e2cdee6b21207959a4e5e8504fc8489a5e4f90b09929ec59827d266b23e7b12627cf7633c8b3135768fa5b57cec61883c86a64ed8e0d6790fa246120f6933c9753efb)))))))
(br 146
(br 140
(br 151
(k 8 5 13 0xf70fa9f095a95ee8b2123ed09202fd0f250c40cadee6d24295c54cf45890842c26a6790fd578fd216125d3da9c26aa0aa6022db4d506429d166398bea06861a66305f48c65a19cdf62168509e8119c7baccb63ec41d03210ed85c541cc278ce4740a47093dac4408b32c50a4748b256fd11358a14ca174fa3f4a09091faaf4097442ac6da145412c4a0962851a6794ea4c809fa8a92b84858c251569854cee4e2832b7b8935053506d90ceec61db5113e455c2525273b0eda8c2e661bc48b4c3ea4c378e152a3c13c4fc248e7090931da67b1c238501378d32826f49a1459a56244b1848a94e93369976966b)
(br 123
(k 7 5 10 0x59c4c59c8d4140c2ce3aa089f2671d506066b2662ce264cd139091150ca0d2e068b1021028f3682c4bb4333c8a4295f1412b6bf3719f4381859abc35ccc57abea08b351563a6d0e430b1a62c4a5292506de0f248915665d4f8811f48f162a095a655787d204b78859b54947a2d9f2b)
(k 8 5 13 0x2a25120441d038ad0413f33a9b848aa0627c9d22a29e073b3d93324c24d3f0345818c2e94a9f81cdc80853cee072735cf47e89d13aa7479092759e83885c5507638a92164e9270758d5e2cb2b3ec9594e239ec7dd041ed4195c464f1306234c33a2c9d0ba37a14824ec26f639dc040f727176034720e3ee4e808cfa3d34295bb3534842c56821274b15e5053383bec1b4670b70879152294a93854e8f09e2eb3c70884a665d0ba931a90b33ca094149c1ccaaf40c844899e1ac34e8e7b0f66d1a63da744ce2221623a0ccf36a046a274b30833ca4cad05d27506cf228fb2130b28e29e4e7b09383c842985369cac9193acf328e118c3ec9e33b0d0ab1)))
(br 105
(br 88
(k 6 5 8 0x10b21623e4b2286120c919ed2a555412071f4bd0b1510b1dc7b4884b126832461ed0b8e994f231cb2cad231533c8cb7d97c24a3927398fba9893d4e561dd2b489538f83c92c7b24c48cf6afd0e7f11)
(k 8 5 14 0x26285bf4216ada090770c5424d5f09081d062a15149946121bd2b0a6529ec3ad5e93889091238e8de4fd1fafc4488a944fe469d35cf48588f873a471fac99485a7eaf8090b40430c7b9fb8437a7e0de859855b418aa12952120fc4acd66f47845c0e3e3f452cd6458930a7414ec04358c350d17119fbdc1be222235f2961627509738e118470904f628f1f23f4d4fc9fa8e85c54528533ec44858209b622ad28e6194d85a232baa82bcfb116e87359461d6457e0ee1424858535287b294d649c44f21f44f52a5487d28e9556c568321151127312a32b7e9231f437a2c909ec4adfa6b2829599e2a0f2911312887d2567949abe132f))
(br 145
(k 6 5 8 0x4be3f0112a505d30313f544cb092564e84f9ac4e9dc81498e941aa405b31abc58a4e6623f137b8af276b31ee7ee1)
(br 110
(k 8 5 10 0x4ac29d030327e9583dac54183bb49791fa093f0ad35a7df715048a7cd633ca71ac2b53f51368814852b3ac7311032a0424ea7409b6220339b503212422952b40ba6073508b7b8811271ee53b1d06264750374898a8295c4c408ada0c862aa928e0f64f9f64e8f9070eb59cbc3694a1ec8a9f058c9d219783dc1c76ab53e473c89ac8442c4442a04678889f53e530c618cd66d4582059e1f4a54fcac2453e2c481a4bb5ef0b)
(k 8 5 13 0x10b085a74d227430aa4da1066d09e811ed5485d0497857d65fa226fd709e44cc84cdd9e4cc40c85134265e4847e9c23f4392ec4c3ec267e6510a1c27d90a7e18c2c6132f22a27d5e2bd15368b184c9c212cf36884a7dfa445c33f3d8446429f0f74724284921426672f0935786b1b4794fcfd16ad2664bdfa2542be16b115e9fc862a455334fe2225e2c6cb6984cac9987949857d24103691e6933313f1113e5796995c5488927218594114188c855224ca0d24588f33313f90c45c3071d24e88112a9aa7e1215e29c2c4090a49cce42c40c855e3eca0cd67f01081328ad93856d4c39a042b55f4785c24c614b0b09d4c4989ccca13b33aca5495cbdfa58493d049999ca5a42791338384ad252185abc8f92183cfdc2e7)))))
(br 138
(br 140
(br 88
(k 7 5 9 0x99c2ca69099183dd2d2b42dda2043c8d2ed106fb1024295e5b0ed9c2130b478d3568b31fec30ef2392b91c24858ff7d87dd3656d34297c30d1a1b5020fb468d69a1b4d35691f3fc30e0647d676323e7db4d0b3b)
(k 8 5 11 0x3ec7da3c1ed394090b99a94ad07d9b47d0fbb3a046aaf0aed349a1a5125847b1c2a513e34bfcfa29c8f9ff034280f7419c93450454d349a3514e8540a2c29d1652891294f67e8a70aab851e187217f8a763a2d0a42c3ee4e5b0b344d2c5990b2433b3dabc2046f908579a46f3fe968b27c4c1f5c27e8ed23f41568b314e7b22856cc408667a6903210f614e7ba6b854a3ec53c0c5388b29e821674191a0440d4ee1429e4988b316676bbe820faef708b31676315a404930926a8b8993553491d04b391f45daca0941b1cee7a2833b1266314ba6b84598fa4987b33d8c8193b5dc9f7fa2c8f9fed39088b4249d931a590bb1a135f08ba58a5d8dda40451849b49d8a90ed13683672435585cce5e6b))
(br 105
(k 8 5 13 0x13f47c8ea94849337090ba0cbc77a621ae56444fa444e1091c463b3304721b0e7a2570b25e3d9155e1f6430de424f62771f46a6222c28a346fa09074c65e2f14a97c2d5a7912b85907709399893b061424c6eb043a6bec7da3d5e1bd0b20e75a173156a54369264bdba4ac8a41d2f2564b10775d04fb5788327a83a56619f679528a0a567d14a8b06f9998685bec959f61e4de6b4791f0fa7dabcf62a422d4a4ec3caaa8b3192648cdf33222a1bec498de50d1650df61bd454ee3f4156c843592b15aff90897c1d2b8592724eef0e73d25e15a7385cc4a4a172b8491f42c8f91f9d9ed861319f8f707133778ff9dab442cadf6b1)
(br 125
(k 7 5 10 0x564a6a04778ad10b4993d047ea763be173110a44418517315690b09fa0c9c46a1731839114c6569524609a8b1de85448b18af93d0442d173156c4c9da662b64620f33858ad1edde5349f079a0a76ad938452ce91a228d3bc525db0b12757967b0d3656b10ad6e89f0d649cfe4e27c4f88157c9e1642c9aa0e8888b56d043e935b088b56b755321)
(k 8 5 12 0x23411b3d81bbc1bd2a4467a2ce3f3b0954688d8fbac468ef818b0a36132b1d623481bae7a444ef426564243cb8506257090f2a5bbd668511a2268d8487322644e126b08d84ac526ad111808a712b3ad1b099783cd2dde4d4ef18e772961df11a0cf6fa082670a79e9e480c2456d3e2833d77820d2dc205ea746d9c9231e767b0c31b5124ac6a2431f1873320e2ce563ad070c3b0cae4311938339ac811fe4fc7f99d86b107b538a7af8a73592b13fa1b0d63114685055f130eb24e0f215492b10aa5acc2d95e13d889e4927b7789f10ac3262a488aed8588d0eb50e224c616790892b63e41e1620f411f48154c84469fe85c4d16dd))))
(br 140
(br 66
(k 8 5 14 0x7949acc9e8b36ea426f0fd1669da583fea34b0deb3041914f2933591f2224bc80bbe96492568091f81d04f6a70fd4e8fa1635125e7b53895b4c709f63e3750385b0c4e8812631305d20355a6cbdfafb0c62763e31c90cac80962ef18f2f498931bc35cf4b11357d93585cbda61fa85d7d1f0b72f61ccc979023fc2fa16470937fc8d62153a5cbc91227457e85d089318d629cba5f0b329a52e4767809266b0910270888a76ff06388c7c40e2250509239e67a47d0b09f31081a2b76423847e8e1a5a3c4ad317ebfe26424555022ce02fd09e3ee6299831a26133597a2c7e87d618498ded32ccd64761653440c752f1fa204cad31fa18cbeaa8fd8face564dd3326e99904998ff24c6fa5c0499a5ee11fe2ce264993324c868113747ed62ce0215553d3497acd02fd08591c3540b7516f7)
(br 82
(k 8 5 11 0x7089d22ed7031c2176024749f4ee23331354e8e1698fb202fd0fa45833a2dc33335cbc08fa5cdd16175014e92b26276a764f1301acda8b4cc99bedc253442e9a816ec8424d113d92f2b5f61ecb5a2c4de22c315b4b818ad15a2760e47d3788cf470cbe662174d908ad204444bb131032f7e9e4358fa0ba7928a7d4990b6192f2434323e998ff9ba076b097a9d032b0a226e99944f2384daad202514fa20eed3f50b1fb2f25f1d408fd1fa31b3c3f59e2f36a3d16f7)
(k 7 5 12 0x30c7a2cc89d0eba50cae9b55a24689c441e55a85ccc204ad4586395bddda10299bdc4e9ec2ce22409e5fa1ce8d20461a66204c3588cf2d6f74582c4b73b42cf7112265886f24dee1ee89c44fa267113cab42087b30c8d58902dd10211193b3d3189895a05eefda289d11a56a2c2d93b332670915a1ce9d2966e9166b99cbc56c4c39e7642dba0f6a72766b3767256c866a65)))
(br 142
(br 66
(k 8 5 12 0x404e111a778f63bd666f0b37b895d2c3bcff49c0cd60c793c044ec0cf6a7222808532d8ef358e141ccc959662047b46c244ce164bdfa0d6b3166358f637a7418d136f808819ec81889cd53ac37086f1841acc68912f8092fa1c8e12e7085cc43dd27413088b11642d26f74089591611cf290c0caac9c9ccce22dd12399a02849334265e4c511505092132320e97b84f227683c44525c222c45c1e22ad1261fe498de8b80a75ee049216f788b0c3bcbe2b53d3c92f31c2562d3)
(k 8 5 14 0x10995a162347383f54d2c59c2ece1b43190345458a71de69924839079c93334c90cd45396234def55888f77ecec0f2af698c341d09748d311a74cd6221acf77ecac5562248454ba5ba8b3386f18c3ec24398de1ac90c4c35b4cfa930859acc64ac35bfd26234de515ba8b5687e8c7591d21ad3a424e946cd49390221727a2b74222b16192720f2f84b4c578af274de47d0113ba2c454e1d2a292613233d99440e7a2067949923080c8e4e48e07793d89fba4fd1119387985b7498a563dc3c9213deaa4388b4d860d623e17671239d8809adde4eda73d1d219d26445a72b03ec45a6ad99830cc4f71ee1e527111ee989072670b908d30f22588b7516a5))
(br 126
(k 7 5 11 0x9acc6970904ecee6697c7c0613399444686ad0839d9167b86b15a8b88ccc3da561e49d97481ce497cd47bd852b4eb0e3ed315e4be622622352b35848126afaa8809264f350ad27ee13289127ee1428cf3bc3bd3b57065709133f9d92f4fc9fabd17318989fd349f8af28f3f45c4e22fb)
(br 154
(k 8 5 12 0xc33eca0875a47339793348c919ddd31f0b34298633f128584ea1497a7f610ba42a25f62bc4ea9c8b75c4c14e6722c33916a981856a2ce78587dc2c112ae93a21b88d348ce914e5d4093912f3586373a9c14e83739a73327e14f7342beeaa6580c8429c9218713188af448539b50230c6191d4a214a518642c6ea963f2169827e6e2aaa99fc85f71113a808858864e9ec5999c521bc6145845c4481469212daad1df3d0de3d9a62553d48c41accc7670c669a2c5384a94e6f44875ab64615122246468d428406cf274bc126ad31c8428857d2d161748580c4c15f3193b4c4c4fb166eb3193169859a7f4b0612fcc64e028d46634b093270890ba8108942d04c64053146bae26e710a758fb15aeb738af3d92b1cead69856a54e946c8ccb09)
(k 7 5 10 0x141085a0bac4cd4aa903ea958611681143aaa16830b1393bc85acc1ecda4e49cbbd4e24e8591d675542933257271333ee162163d54da7210fa42c9391d0240c61c9c228c327ea3213cd542148f9ed3313321b0da73d52c443bc77ac477927ae9ee461379f9c277c8e8a3bc1f53e89c9cfb07d1de794fc8d4a3bce11c2fb4aa12ed))))))))
(br 127
(br 77
(br 144
(k 8 5 13 0x11e3793b134d25b488935ee23ab52154e29e628918647860bdd6a256f753867a3c249824d10a832562c48381a9cca2567ba9c1a63e6088a9a453b0e0629deea52763fa064ddee8f3ec641fcfa18d0a11e6f0cab13a88a87ddbd4a6d09252497c65ee589d49a22c45cb4b10fa58c0c4acdef753ab45565a81ab648c91c0ca8a5b3353ba48a9157d864d2498a1422a6964845c56aaadac8853e8e91f43493548c7ba6b3f848b188ab65a22276a0a6108ab84c214e6310cbc22b33539077483ed6a64a5a8b22b3b9e9a49d9093aac4ce950b5828772f6639192f9d88aa3da622a2a4549a59efb12f0daf7318e93aad67e1f73d47c19419512953195242431b056a0ca3b8fac152cb427e60c8e5e61c54af8699deb627f552632d748d30c2b59ec766701)
(br 123
(k 7 5 10 0x26aad12da1ba45aa5b0114e5252a2d6030508516295828aacb45a95b998c16189146cd6031f27a384a730e02244c38fc44829115a8889144465b37569d24dc4f4b6e96e923123a8d6c1d553490b526e3acceb73f80c74205622b50a2b456ac4ea23e7093940a2ca69868fa8b7b0a7bdc8e6a30c75061a466f8b8196929cdd14f4923a1bb65476a2c11da9108a5a8b53aac65719)
(br 153
(k 8 5 12 0xd2851116e8919a51d80a94849370858891546b25164552d9dab429d5a3051d6e891a948ea3e021c2ad10b011518eb74c72f05284898ca533cb60213b2f4b50712d3ac26463f4ac9244ec63acb04318469f5822d446b04e74d0859e8fb0932d5296c2b53d9f856cfd1a97b262a3f52d16d96b0c25667969c2619034d444d852d07d30ad425a7330ab51b3d88a5488a2a1dc88a2a75111454ea4b33911206474eb37568674748a90245412cce6111eb53ac45bab114d3a8a5aa84496e22202405162c498a029d3ac745a8b10759f8acb7119693112b010b1849012b6989d63a5b0758ea069fa7646e9)
(k 8 5 13 0x11ab53f428e8b4aa0a33c82a95864686e8b67558cb457e7a19efb8092d096ba5625b84c8c4ee9a6487d96a9516b052c4b620e9ea55050694acc48393b416032f45c54748e98289bac5ba246752b6122c56a5ac3750995b3d171d1ba46509ab8269bc30a967a3f484c8c4f4ce11622e62c956c552a3260a222750ea4453b1d6a7550ea1fd873f4541d55a2466b26c2562d307d424d622d862d49dc15623a44f5d30591874c163e08b9ec7c6e993318a9094ec489ba5384537442a9cda4ed070511a56ba4b18c88cc24608ddbdc1456ac63b03))))
(br 69
(br 140
(br 86
(k 7 5 11 0x3ec8a91d81a9c41e260a736d4e7a7e89dcf60651453cb489dedef110a79b884c743ca1349978a740c9ac25d214e7ea2ac789b0496a063dc978857bd254e11aa4cb626e110a44ca4a9e5a424fb0c6a741c52d265e1524d13b9e97d3f21)
(br 83
(k 7 5 13 0x3f42633511242a2b137085d549a4205d28d0d2749fa46b3c82832a151a1832d26f098ea4c4bc408fa84c7582112631a52f2e92b0fb3b256299da9342b1c8992f1026da182050b49b594344c2e8e11138e91a812fa4e9606521442d363a4b2340fb4da9c8656f70c6276633489d98c4acf7319a432a34da286c13dcb5c7e3b03)
(k 8 5 15 0x13a115289a7779083a8d34380907889743c9c288b0429943444fb2f9ba13b0980a1444d8641e62103152084d4747bb0ccea908ebdc31904be3dd9eb50d31d3030cb21404d233ce10da8ebdd023dce15a8359a45ac75528f2763749f1864fc149dc85a641470cf467cee0630d0510c3f5126b0bacfa5a0c8e88ab051f102f76191f3dc8fa0c9791d2fa4da6708890ba819ee811ee8d33d6a3242965a1a62b0107bc4d8681444134815299c67a3d524442f92f7082189e6980a141f7152886227715414a580907889753e7d)))
(br 86
(k 7 5 11 0x30593130d37e870cf429edf133de5a4b42fcdc9ab753e226fd10398a133512a4d4957487d7b8c71c33d3de272d46c447da2221298a3593150f753a264c5a644dba152a726288b743762298b4e9a1d499924195d3310a97bc447bc4e6f1d23e8989f7d92d0faa7548634bc9f7093322b0723a9309a2aa96a7e3e5313e4d61225a6b4abeda721)
(br 128
(k 8 5 13 0xd31c2fb41452bdc83b0c998e11d2c744841d525d3ea7c13f3f3ea3408f2da9434a243dd86a92629791ee114e8d96c4c9a8951bb359989555427e66a5046a9cc65294d1396844cd46ece47b86ebde6b339dc7c8faaa5560a2ab317d8b52554db084fbee7a2949f9944fd6a8916b072624fec335549350fa305351f70544a7da7210fb9e92f18684ad482a123ed8e9f4481f70590a25a644c96a7f2f27dc247cc9187130c927f4323e972f54882a26414819f9f453a551b152262d489c841951e44dbaa94491f838b529c8386541d1ea910754b4e971d)
(k 8 5 13 0x76a124ae0a163539a44dec69f7d823a4d1f6984525f1527dc24444d4a31f08390c5484a224d62afb0e18acb423b137e81a6971344440d931570a9c888833ed2d8a888cdd1322a9799eaea998a247d9156988d889532434b242fb24269834c85f66711534a3dc23f4e111560cd49791aa7a4864c4457593150de6499c8a88fc4dfb2d0c9708fd40cc646a9e62952224451f27f13448898290344c5aa3c4456a95958304fab523a88ac2a74689ad2d110832d47d196421066513e309f6232d54ba4544a8c0e3e34d35152811522a4b611aa79ecc62a1a634ed695cc45a94ec11520a953bde92a8a063a44c4acac44a7c4ce571d040d2b9ece54e8d0d647a0a20d054fb4e22dd))))
(br 125
(br 144
(k 7 5 11 0x99a0c29cd26513f19e7a951864cd4e4fa244fab41cd4e524772023ea7d2610a754ed064aca58a79d89f2750a8363c6427647d9461cd5158085392647cb4678c889cfd5aa903e97d3e18c9f41b844191527e022a44fa77193e8c323c9ba025d0ea4f62a17c5d49a7d124f48aac48393e19c41e5a5d41ccc8392d589ad2a0e6549344c66a2667588cdd5ad3)
(k 8 5 12 0x14946c1412b49468a726aa908953b1c9f8e12e83baa5328327e9380c4c20b014f89f4184697d862549e8a789a24778894ca0d8e4dc80c141d55ab169c449d8838993b0b1a49df2f6983cd34a996a2c6ca0f27da69743ea92525c2c11deada5c640a5698d34f95346cf44aac44d51a58cae23332622d45abbca7254778ef3867e5f9e9354fc46b0e5615b3515b3f1c283919490753ccac1b6a65acbc1d456d5e5f351a660a460c1a597e57058cc244fc4f9ae7a2029f30ca4a02d34a8a91851d6669db4c429233e893192762a6664c43eccc4fceda7492629185367b6f07d8096249085449d666ef0b149889548b124dde2c458cf4294b19e90155458d25832d4c5a73f2284fe6ac3085618c78ca941f58647aa47788512689829334aa7c4782167aef4aac4b715))
(br 53
(br 105
(k 7 5 11 0x26a58c2480c1480a0b1f0ad2c6671127a4c552589014c48d27a8fa5e6f64c5427b336e9112a4fa21288a6e7556c74449072c52a22b338087927aed1db7d23a454ed8f9d55b2126282a024f4a912ab12928492f98a02c98a8c72129520a4d1da3b52a424892069eab4bea8cc48ac06421312fab499b744cc063a23a269d424d5ab116254c708db2f3abb6334b)
(br 73
(k 8 5 13 0x9a9356095a9f1094766223b515767b0322214d9ecce3a2b4653ab748490312384d451a7ec144063a4d62a11da8c0d4e40c429e43e95b3f84852ba5154044051d32d44528ad769d55211ac722a9f48dc247489ab5fa44c2366f0310a27ceaed056bf53e26b3781c26334b08d8285b8982b54e4f53e4fd632d888dd1034f9da8909f709f4ad8a84495aa913ee19094b20c638c758bb6333b1da2a23a66a8d8489a952891623b476a7c7d3aba4424eaad9685360626a8d99c45ba14e8d3f4235bb3b828b1111528b144d0b51151a59518ede421475a5bb43e83ecbcea51485a8c26332b)
(k 7 5 12 0x8ea7a2130520b219b86e8ea658fc0c6e870cf6a2638994fccc908a9348fd4860a195bb3f12d2e842889bbd3351538ed1133f519a8a9c455de29e32b16788abbcfd07d3ac643f52182a653f4b080a9c82a665a4cc53b1e228f8990cea913196b864219c42bb6324fca90f22e87942a9c27eed96a3e405059085d10aed8cd4cd237421696215db191de8cb3d621f48290580a653f3b)))
(br 45
(k 7 5 11 0x3f4be63a7c8e9f45a8b513f094282750a9f2f8730ca8c91939ac43a53a853a9032d4c70858c881c659eb116a9f9da0c4fc7ed64809014a8c12a4ee2a51335968b12a46eb043b9135493513e8d60c042352a4d4b16ecc62a2127ea14404c24f56a469527d13e102c146952898e83b96a7d1d2890ee9ecd43baa6425244d5ee81cdc63c4c818c10d214d0247529527d13a9ba0e32c3)
(k 8 5 12 0x1dc77c24eaad1057e9377b9213dea2a714e8d1113bc9095b19121a895b1353ac441482c66f6243052430924282c6696234485d21f4ba4852a7f0c13ec656a2340f343a5c65620e9548dd296a2c656265065589ba8527e485d246490ba51e48490ba4fab5a88a4a0719090c4e5ae907d90a066e91911f2174ad42331d749094aac4eac31ee11546cf4769331db5334c855a414792966e8769fd5ab14996f31ca911990ad43a8a72e9052671f20a5a9fb1326234e0b214c88522682cb4a9266b534d4c428ef5a8909a66576869c45ba25aa70ba90bb4dd8cac5073b))))))
(br 99
(br 140
(br 151
(k 8 5 11 0x1da4f8fa93040c9586455121f43e91540b0d1a102b1294933bc2c4553e2148d256ef53895bbc3c982a50ba9f3e8778ad0fa26c1e4a6f1130b11d37cada66b1de12d839964a3bc7098701528ef0849e6425890742d2325569151355510b9289135ab44065a38477a05a660a94fa3f4828fda1d44a1c944d6121f51b2b09d3288d0fa8f82ced4e7b08a98d3b9e863568539a434c04408fa18c8180ce440b854a4b470c049687328ab4de45480a143c8c152ab44242ec069a49501839018a9f53e8b)
(br 119
(k 7 5 9 0x1ac7d87d35cf47dac4195023a5520b64ee6e6558832a9c16d62fb31a0c8987d74853c0c53ac5131a629d625d9d83ec4e169310b9695a5341f6073b25a3853a569e67a29d2b7491514e425da512163ca4d627b)
(br 79
(k 7 5 10 0x9d1f68513a1fc8b42ba424d271a613583218a87ea2c7dcf440431cf4ba3cc8481a5645ba50a8924a266a197d161fa76a1349162444f234d0b25938b10a54ce5a85a2e6ead10624cf624d5d29484c54d624a4593445a944286b92906798388548c405162028b35a966e7d)
(br 175
(k 8 5 12 0x2b492cac4ec8541bb41e5267d04b9d9430b12c84332cac44676486e617511294ad95c9cf6a71059da062c521858b103cc84c13e92c829054e9ee56c30fa4141e4d2ed1527d9d88d11a7d0ca4690511b672ce8acec2423f329151951b2b93a9cf624a1ce0a748e9968a53ecac4268e5cc82a132b538909754a7b6184161661cac85cdc968296430ba1c1d168f090ceee60fe70852c04a749c9c1831d29c3864a27521539ee4e1db490fa56c960f3b3587f08ec95d2a9121928474bf2d14516ad0d690840c2429676c12127d82a9e566f)
(k 8 5 12 0x830fa9307d259264ac2c64aad3d92b24c4844d569ee9214e58ced07472264850544e7644d09414225026d2224dd831d959bc618fb9983e92e2616c3f873829ec2c5064ea9221315a08b128721a6bec9ea0a3f6923ed1590cee4e1bc5b22c40e8e40d4f3b9b829cb17da0c3185d52831a96168b121a4949468b1404829b49095a4556349859ec3e8a92c5f61f66b699050d34e9954d16256c54415a6a53dc9c6991620a8b8583ecec5290b31a2c9637cdca0a9699c1ede8f)))))
(br 86
(br 69
(k 8 5 14 0xfd0ed98a7c950c32f12f969a70725e30c249989f0de92a5f2b69933838299073ecc68f20e9f85c840de7984897b04859e446a0ee996c74368c6216d310b41c448eb2d28e133258589485909d263478fd20ed30288ba6b95d7cde26a85a67371a634d0b90c953f1110b9589f83a5e11b0710769c8497a9c448c218662951ac544691e51c4447326b159686d4c96f4fc12588c2c834764a3cc651cfd11a96cbcdf13)
(br 105
(k 8 5 13 0x5cc1da93c953e2b75f9088f14e5f0b24a10a9f2228abbd6222b3f0f3252233790bec778889fb2d3f83b5114fac4a48be4ac848acbc2cf2795a5f310589fe8e1febe445274f93149e5f258584d2544d64a2c4954461693a7cadbbdf67320e425159891521307a48ed42484c1c27e2a42e42fb4a884c75151fdde22b2f22b3f1fa48e2248cfb84d1c51d3f9193f839fc4aa422b7473f93e1865f0b929ec495119f83ec1d1123c12e6e174fa7faf84a84248b252e888b26df2b090db4954488aa5422c94bb27378fd45484cb4455da84934858ed42476d94f652c9e20e5d37c965e6b)
(k 8 5 13 0x2550927b11131859099ac849884aa9d824ad3184c54358ef9f87787f3bea70b1db072429ec44f22422172120d0c7d84c947e89ac264e58d0b09f3cbf425477ac4ca51cf3099288390c588ef60c2e2a24e13584c9d1e24f259f98e42fb14e29e6a4fc84a7e6511145509af90922b259fd0cfe4248aa135b25484a5ea746888c0c7d8ff1577c8c11b113f6765655b3f6124551122227e62757d846c8c8888acf5f3274bd4e1d51d07560c540fe32e155127f239e87f74c4497c2dde54449e1249c3c8da4fd3248cae2216248db60e7f21214e9fcf622ef3f43e47e9e69604cc44ff479097b4252797c2e4b2d)))
(br 116
(k 7 5 12 0x839fc34a7c1fd3a931523ecac3f8ef255623bc7794d4e7b09aa4b2f0ca919eeb611a7d182950c34a91ab1959230faa9075548549d63b4b2268b808a92021db274188d3e87b0f6c3589527511a58a560e0a746a2c5bd2a23461a556230d532b88cb421445a9e6a034995072724a4aa7c27e0e6b12532a0e7b0e64a8731f53e9acacfe12349e57090fa9f29d1b05)
(br 128
(br 130
(k 6 5 10 0x139107254f649d867f15f6192120e0e6bf2d0533191657d8739478459dcad9f44ea5a93c94a592da4c1e5f0b03fc8c91c9e7a8387dc9c52a17074a8d342c22da73d12d85c1cfa9f1277d83d994fea7)
(k 8 5 13 0xfa93064a5b2527cfa539ec838c98aa2c1f65a13a531f496c1e4b0b13e6187734e1629644c9c9a885d564e9f7d88f10b4f9f4f62952514e3ed4b15216698a525f239a9945494e1ec830d3a58a5859f64ac90d37d854c9433838fb23c890ce172d2ec84499860a54d65b2f8582ddbd3f7d88588598df68f25ea745c4c9a89d4d48ad564e2953549e7e2151515b27e6b371f73fb989fc944ccded313e99cb60e49c7092d92a94a0a7c25b2552d6c4cdde3bd275293349d3efb9e88f1166f8988b1223e95253a4c848694593f32cd42464a17442cd28b99a9421526184a73db265e6b0ef2465a27b257d834cb58611347cb4fd185161f6708fb48d25329ec70a5e8b538d324b3f3f47d8892d86f2c8d33f4ba217073dcb53e95))
(br 74
(br 146
(k 8 5 11 0x22c45b0c12d86a71861c2c33aac4378834fa1484a5a41d3e27cfd21705216257111113994d84c2d632d6183e9ac1cdf69f109a188acfe5ab1699165d1fa11164909444baa725f0b7789f9054268e43096c4495c254eef222e19e8810d64b6163bc2ecb496b13b92104177c44e10fe858ef81a9412e4248d4a810c3af877c4482708fb0973f84ac4ca162848d72d42c1ae5a90a2a48d62d314a1ad9291b860e7b)
(br 152
(k 7 5 10 0x4441ed82485a629d9315060c5452c4df6fd03da7e12295210efa0827e0f1146bec1ed4ec98a87787b5293efb7ed0c2c9153f4d20966922d4e0d3390eb1158921247131de42ec23ec6f2cc5414a656190b45c445290942e4efd608b1093b067e14e52966236d21688bf4f72d)
(k 8 5 12 0x2c65a53841c9e27051de648831ee0a14eef7d8c33ee7e11ac31df41968378fec31f67b1f69f07b619f6b169882984e11c2a745c547d91625b2124e70904f63ec8a9ec235f7434b56234c1ae561bdf6c1107249ed3f090f61ed4e7d891bbeb21ec9fbec29d922128d7d8a545c568630c839ec5388b84a34768c953bbe5b111a6969f613e5067f2109f3ea3427c7b9687d468a6d64a569c1c4b52234c69a0e7f20f5f5292d12b69a5b274fc2e2a1872d0a57dc549789f8b645cb54b137e848c552112234e4641c3d93ed3909f430c2fa7d2258cb60a3ec3ecc25b1f6831f63f5351f723a19232b2fd96b04958e1839ec7d9051833748445d7c459fb2f95a9c8a88d34c9fc8e8616c2481cc932b2d6a6c2cbac396ac61349)))
(k 8 5 12 0x7b829de811054b586174c94b65e0f30b05d8288594cf2c33f81bc62991052e9e497a2a13cf66169c848988988197d86160d6793252383b84958d62068ad05de44d0970a9c0e6d3858d63e43865ac38989fbec70cb41cc7e25903454e137b4e42a92161865e25ed325f0b8283dc2440d15a09849cc847f3867a4bc96c544c92196c249786b3f90b27f2169c165606b4860a1f7414865b0b12196aa4e183a7c8588529e3a1de6b9791526a8a9275510a794b4a91f6a7908ef2a62612f89b8413cc677bec3e43f8f311428834b4969ac8d8aa7e7a89))))))
(br 71
(br 155
(br 69
(k 8 5 12 0x3a4ad13654d5b310fda5a0698c04999ee2e867bdca9b0a041e469cb55a216990c6a78090b1ee7ea9d0309061c05ba3dc1bcda4eebedd7c856a6cd3848fb28e679ee4fd6a9b82c847b90b61c4c4092a1a745256fd56952224d3256fd1ee7ea8a3de4a52aa5f233c9b26640a958612b74ccc74c0c0daf992854c959ef785c4474a0a98897a6e023a480bde224153114b97c04568f27bc45f23dcc389c744059e16acf8586923a48692cf549211fa85cbcc3698908e96796e661bc29e776530c90a0a42c95ccd875f8186914544616631bc31ada8e8b5474a9c06d32f0528a926946da2930ba29118eb3def19)
(br 77
(k 8 5 12 0x528b524607190fb9f82267efb9986f236071125a11144a356b094bc7c86f0c66d5486f266b5448379f7010df0325b09348809442d5126307d259da42903529a4848a5b0a049f2111d8890925a95c466681865222446127556869204b296a756eac4a4a0658c6eac442d4a20562ed10b449333aad4c637473084da6332b97888a32ed2223ecfc84cad9e4248d10996c748c9bb6711d97a132b40cdef724a809ba2032d212b167876876b75625a98c5144864b5b97cadee2c52b3ec6e9f7639f9190a53ec9458b760705)
(k 8 5 13 0x40cc66b0c69ebec7487d8fc3c92c7d9de5b074c2e6653b087d98c4d612445f6ef9e874ccc2d5df4b8cb3c849039a84d43aad6124d60b4b1f23a47d4cc0cfe4143c92a0e6b174c2416ae9a8c451a415330b1b4c0c5469299b3e324cc255624b6672b052cacb192a0b038592b21295c9c2359f3f7db0c24e634a84a98d5a4bc992224be16ed21642e5e22359768912232122532ad112a935895cbc958449213acb4c70926652899a94c390c45f6d3)))
(br 162
(br 140
(br 123
(k 7 5 9 0x12b379ac938328b13aa362650c16b496794e162d457994928815391d0c74967c26567b26a2b43a87288ac440d493e86f14a7d26a064a244b10fa816ea6c428cf34cfa0eb091c288c742267515e5d84c2d1215b0b222d314ee13c939226af1a67b292899bc1bb0b5ab3d028b)
(k 8 5 13 0x1170b02a59e8b30e770307d858d6a1ccc16c7b6789ea0d1d226fd9d85b26c122b13a474a6d9f0b998b126296c2c9a9ec44e16106cf81cec85885ba4b14dccebeef0b0c856741858b3c425622c53b7f3ee6622282994889218a953829f4618e9415076d0d30ef6790c94c5882b4d06dd8587b0751eea630d168309aa34f61026345abe2634c749622c52567ccc5364a8987b53abe574705aa4a1176389c868e51d4baf80ea8b31d1ca1b4c484f607b90d1d4345d2c2c458a82dda9ccedf0710523b4b1eda64752128256ba5054d87796c39cad74a0a9b23a33dde7b3e890994679ac8e8656784ea0b3b9e9ed4e414408b24163a20ee1375633b22a9b16229d027b5a88123a39070c96767b22a34d156ea929b618a6c8414f05b7cac9ea82a6bbdf727))
(br 136
(k 8 5 13 0x12d34c93893c2c3cc248b96c4c283212fa5b0711d1ee2348b9fcb62610956c8505106a39f2426432d83cf49fa4e83a0a24e548a990c1c1de54d6e7f1396ba444d165290b93853c9d3d1099f90b93c4d920bead325a7311d2838ef1f6c21ee3bcadaa67f13121b687c9f553071613de761f4a99cd3626cf9276ef2dc9c56c67d0cadd1dee57c3e965437c927a99df0b9693328e15aa99fc4c5693727648529164d9272f693c1e17213dc8e8f71ef3f49cadc1cf606bafc8616ad69c949984ce8f6f83892cf50508d3dc4d4d0a967c867efb)
(br 144
(br 125
(k 6 5 8 0x56b841ed170b02b5174b85b4c296960f74bb7c1c15f4b8592f5392bb7c9cbbab62b4a4a6c8aaa59f3f)
(k 8 5 12 0x1032128186e99f2f09b09b84d6e5b4703cb758615ac9375db2785cc414e799e8a93e8d31ee9b848f727a3dd3727818409927d1eedd25a848816e853502770af52df3273ed849da8e0d376a66da2b6af2beb38af34cc727a9ab617252ba1dc3ba2ec20f7471dc84a773f3f94725a9e8dd45bdca1884d0e6b3f18628c9cc60cb612961f34ba3a7e8b54c4c42ced749092a6962b4a91db0b2970927ea5c559215f2740ca3a06e915e85893abcfb157384961618c5694acf26edef714384cfe5a4fd0b828af04ca94a9929f442e2a0c6991d612ad0de40a55a72b0814c9c21c35b24e2c56b0b419471cee125e41456d768f0b458ad912e142d860dd40c9c6192fae9538593d2b5ee8b06f3e8ad1bcf23747f2bd027b15b37899529ada61f4b115234d054495a4d0de588b122492962f740b753707))
(br 146
(br 133
(k 7 5 10 0xa5c542be56e922a4555a74d1c56952ed1de3e44ab24e614ca0a6474aa4ba5043b4ba4bca6ad28cc426cea5483e60ea56e8c31a6af4a82ec25412be98885a0bb55a911ee186911e52ae10a68390761898b744265aa0cac3d8e91370957d4e8e0ef32b75dab120e3d8e925709458b11095a9ec748b57ba2d9e3ecb11c225656b561845ba43ebdd3681)
(k 8 5 13 0x9920e7e83eda6798aab49fa06e91f21ec74a643a516a92e8f90cf2f0a9a0c54968f954c4ce64249792f838a93f626ad28cc4938a92bdf22b5fa2a5311365b15e54a72ed8389b136fb1413767e2543d90d5e5b1bac98a8950baa6ab61226c52be46e8ff1329a69c25ee91107a0857b9cb63bdf62554d1fafb618a0c4ce93f5162945296a4309564a9c546867f3d881bdd368122a1ac3f8c65b9ea0e12a7f6185b3bc8489592dd24250796840995ba7f3d8819942b612819d46ea0536b127a116af978fb848b11e4251ee6783842d34699ee84c1d5ae1))
(br 142
(k 6 5 9 0x137051623bdc2ad0852d89b2a4ef378ef1ef139a90b14922e17390a793c15021d48158ba4194f21417bc1483a169989b7bba502dd)
(k 8 5 13 0x1333114a2c4fb98b744a8e12b5f62932f1869598bf40fa95839076ec144c9522bc7dcfca895e50d62dd27e266564acc630c1ee0e5115e7d85ba45887f2c67a2567f2c5d32d8284ecfc4fcfe56dde254ad4892f15a12ceb5311b3f58cb442e5a3be7e51c8d3be972b0fb4b67e22446d0c11677c2ebf2da5cc6121d45125a5790251c96a466295192a3a4e7b87b94516ad7ec4c2d8c3858accac1fe7685c1ee21873f216af4885b256b5c2d62214779a7390b76119257a442dac441e5ee120a3bd0997986489c2899e8ef2149d9367da44b15693f2a4418433dabc4a8a9898a98390712b0b2c327a4a043b4b64ce16b16e88b15f0b18644e16fb3245887522e262354e29c7da2d5242c97cd686ad10b7d8a7648c92bca72c4ce951923385d5490b58b766315))))))
(br 176
(br 138
(br 133
(k 7 5 11 0x44c4d91345abca18910d2a1cc4ce968b12262ea442e8db3154b7493a6a2355e1bb2f2c5364bd21698448d516ad077699274c42465aa5619312bc569e51695121a5a6622c57c4e0e297090690dd99a251634e576f0489d4f6afa38d325aa52bc25b0718713af9dc698d344d05a3921a4cae4e1ba8124b27226f94ae5e7d)
(br 144
(k 7 5 11 0x4d88ca2c7f539a4898fb53cc4378b54087958853a241fcba1165d548d4589d4d21d4a998b74414d24164e286dd1d461a04793f9052bda69509b9f9432a488ab279698891e4564f3311f6696e8b18cab43c8b60d29992c408d283548c320e9fbec175027b698690d27f2023fc15367d)
(k 8 5 13 0xfba38b5848accfe5b070b542454c1d164f4b17dccc5693f15a6b9e9632709fc0483a035910992a02405f34b4595b2c5372f12f37897b4d030fe4bdc2415090fac32c909bccfcf649ca3a4e770a52c58634cf73f7d881cfc80c9c58cdd93c143764eb11f26e86e9dcf9125adcfe032f4d89524a4ac444687f3d936811021fc58c9d4e4b4d34ad36562543dd8c70953070793a8f619d0212a4b1a680a0aa52a4d33f20a4a87b298348f77b27cbd162f06e9ed22254b23e87d2550212d1207b4889534b7562123132d42365ab114a58a0c529528b678a52343be662d64e6f0ef37a572f2b66ec14928696eac5365b)))
(br 130
(br 147
(k 7 5 11 0x256a70ca589015a84ec82c95398c888fa8d0654853b2432b3d895a9df61139ca9616c31f60fb01374f642c7d93a7b1ad4ad306b6990b040ce54ad31321e45b2e9fc9e14e29e333b42e0624414e3d32a6414a654c94f390b620632b531a0c1fcfa1631f5eea507d44ad6021ee58c1caf1b5ba9b)
(k 8 5 13 0x9dc0c15e7d7ba120957ed2e2628f4b0588a76f85bdc2c54bafc0e77252267b8afd0e0f2d2de56e6a3dc84d1caca5b07a18dd51cf72be29e33039dc84424fa15f214a888ab307b7921243478192112169c1c1f51a4589569d1e9642cb11a60cf859a76f96857c2cd33ec94a38be53851ed25fb6c65ef2b21642c85a6e424248c95390d8da619e8b234959212333952b4e96099b68dd8592b8c9214ec67c2d16630dd8c89192b4c3e8b10fa776e92126a2948190c96029b7bcbcaf8c9192959587ecac459921ec5aa77353f9fa4451b2d8983d90cc90ca40d061ed867f13afd101b1852d8e22d307f648f76e83dcd3b1c1e029b928c33ec959fc2052a205ba4055ed303ec94fb6e814d4a3e8f740c94fb80a6e433f))
(br 146
(br 133
(k 8 5 14 0x10134cef49cad29a4054a5bca6cae0e3eccf19e88d54618fa2746ec44e75f9389b4ac1a78195c9c40612b191949c9eaf0c93992baaa336fa3c841ec31906cf30e4f1315244c56c25220a97cc9dc215370ab4679093dbbc57c1c1ee2727648d32bf0725aef18667896c4cdb27529130a52a5c280be4bca2721a394d22c77916af22644d16a940d2c33a12464c90c939be49a899528c6422949a993331193be66ed13264c25222a4528c46494a6b1929508b61899319525d808a5a947715e64c2414ad37cc9dc21f7011525d24ee140cbc6e89195825ab49da392b2963f116485334da5719579515252b2126ea0431c9c968b1c64b1b75367797909444dd26697913a5c659ef71c22748cabdda1273da46220cadd54870c644897598b74ce3844c9494abb495a4e7bc465ab1)
(br 88
(k 6 5 7 0x13b07153130656e84acb626ed091ae84dccdf626c415a8a90ea9b13f544732796c441eeda1d52241dc319)
(br 151
(k 8 5 12 0x5488b49cfb698f74dc841f6d393b84292f74d9c2ed15249dc214d4865af70a5348a69cea5266c92c9ad37011c293c4c2066614b5be9b2d708e11164d8ed219f4998d3a58489ad36dd8386326ca5933a993a29d214cca65d0a79689accd3614a69329ae0214ca5d24077b1a6e43017bc64999334ae32779531533265b5b1862d84a9ed934b70856e5a9529a709d4194f63eceaaf6984f16a194b57b9bc2b4d6c92053709)
(br 123
(k 7 5 9 0xcf2134d21283b4cdd26a4d467cae8f1929a6e8484cf95d1e337713f4d83aa45ba22c88a6c5a96cfa4fc9fbb46ec4c4aca71934d0448511222a569be41fe96282504b3631a63bd2e4e26c9a8a656e8ed30fa4dad67e0e19e99f13137070e14865a2b5a7119d89b0fe912d47ea5a3ec66567b)
(k 8 5 13 0x369654b0115b09052b4cc94c8a548c44568e10f6d3274ca7927e06934d0614f5935d2e4e206562662127b93b2493cb6222bc7f07b5a835ad64ee114ad383a544ca56136d30d33e4fb09a3869937471523e5474ddbc22da63c9094acae0e1a6f918626e132b12a848d34ae8e56c3fa6c175f2a91fc1e7e0b68321254a026b296444536071953cec54a060f93ed1e1234c61d56232b07d8494d8cbec528651a5521fc427174727a6e4f21084b842924b2745b6787f3dbbd07119959c216a2d9f47caa642274c97ed1e961de5b28efb04854ead3ecc62d488cb4fe7b1f61fcf61f6424ad3ac39383dd6c54d1c3252d2e9095a92114188ad506cf2227e9ba385213eb0e7f13)))))
(br 140
(k 8 5 11 0x27711226fd12d34902205d20d29d58bb461889cac6f0fa24666c9968917e9110f7889dee111320bf474bb6aa7509789183ce66618690d355d6e93113b2724f397e857e1707107a5a4f131431f74b808919c89170cbe5a42c539ec9690197a2c979014d86ea2ced85c8453876d1e272b7ba9426c84cadee20509998536424cd4d7ba04909027d6e83bd0797b24648c954c8489a5ee1127899ef111c2b196ad428f031de42edb337490306eac7039d9315be1747908405170b14937616d30d64b6161ba2beda375230bb4cce5e20285ccc99a172f4ac4bd3685d8c4589167c4def35)
(br 144
(k 8 5 13 0xd31ee1fc3fc4c88a067aa50ad1e8f7409113e856c2c42e22490a73c8f52a08b698ad1f61640ca387a4b4dccc58b0c2c60e5284f80a22fb3ad54548a9528a97487f224b188ad42a6263de1642c4ab244aa22d3af8dd15289cfdf6ed13254895768b50c94dcbe1257cfb042602f74d9f72f8389b2a42a626f70b5619630788888909b29d47690788a544edf617666768f788a96172d206132619db0b989271ef5b1d2769873f8984dd5461a7e4ce16a526630e1642e9a9f861c4ebe5b49fc4e5a698093349c548ad88cfdf735)
(k 8 5 13 0x1f6fd0a5186cf9a89acbe5b012023a4f714f654a877d2c41e96c93856a25a957ec2413f9e94130c57a7efb9ac9e022d5310fb418489a95b272aa2267e4c64efb7e849e162bd22952d424e731da57a452a0fe4d616913849fa2d5afd08d3856a4bc458fb9dcfc4fdf75352849d6b411ee33e4f532b620d9f3f64867bdc679867dc9c16a7bad88367cfe6b0196c4c3f67e1a7474cc698d325666ed226fd95829cb27b8809ee26c934c4d626fd1072045aac53616cb52c4a6d667629452b0c7d85b764e22642e76f72da69c1c42e262275fa98b54edde0faad564a9ba6572712a4247d5a8752024aa947492a1fce11c2c989ab4b53d8b525440536e944d1a2446e83eb751344ad58612761a544aad47558cfe5b11))))))
(br 169
(br 140
(br 123
(k 6 5 10 0x4ac95cbcde6b19e4043a96a4f9788119e778993528650e5add44e161f467c4c2b61282a9e567b2fe2832b44ede18c1b616899baafa38de2d440b750167882c84b4a0aa710ab490967c065e8b)
(br 153
(k 7 5 11 0x4c4838afa3c2caf95f738e7838811a64ea14f33d10a41c3bddb0b23a419888b26c83845abd06375370b4089b040b75376315e83c2e22e9216959251bb030ddb7c2e8e3b480b764e2db250dd57d760f2110710141d213194d16081b4c24929216ec1c6e84e54a375933b35c053626d0120f2119e80a75f72f21241dba1ac77bed3a41d5525ab53a440b3e166184e89d9c8ed399032511ab5222409d536b1)
(k 8 5 15 0x1134bc13189c2e8e324dd4165f2107f3d87e90c3f5064b4583c91a459b482abe562732d44e1619225c4c89884cd51a0e99a9fb13b39edde12e0e10264a3470a92204e13db0c8084b602404817eb3d5230dc28b97d2c41498c8492cae8e109a3c860e2124864a26dbb4712545a125be561ec52dbdf66b97b4c27325459861ed3d1253da73677787f83907a190ba3c0c5387d29d8614e445633b05d3e98630c70bb6aa7528e58947226144ba3b4f2ad186b13a9091e4af1213cab490ac4769a69d32c943a67229c809a461a44ba3b440a9dc2a50cfa08329e6560c6a79dc1484913709620caa70fe95c2502b53d9091bae90af6ec14808279b5ba928bc20e6eac6424ae0a7f1d2203093bce6cf4d820284a4282d8d364bc80a7521699bc425de3992f699212459eed0a5678a50da9d3da9c3191a3b51144842bb51158ad4d727)))
(br 146
(br 133
(k 7 5 11 0x6310512d90ab4c67b25606389ab52ba38318db4783a2c4ad162067b77842592ad93b3c8385aaa64e26747278808579f45a98ec7270b552c0e0a4cc39c733bc9c9595f477485a8a3ad44ebb4e72712da3a721d56b3316a40c0d629b15e2a48b0af90a56563ec96a543d87e56e8f215696d0f6415332724e18d2bafc860ed3)
(br 77
(k 7 5 11 0x1a432a72810d2294ca9d2064c60e7f1118190141e662d52d20efb9f84064f070e156c265e20ead13980884be52d569a41c3073486336aa6426b1278185ac9d2d848a988ba490907808732755e0f67d5ac1456825c253a1f70940c1cdf61946706799a8e635ac44ea222e94e502b1)
(k 8 5 14 0x163110f7270c9384f651d17130ef848698d3358ef15ee134df709978ef28e3e47cd1dc20f70977d2c9087b3f8fb1927b7781f642b570cfe261f33b1119d93b1eeceef0fe404dd2a3056791169cfe073d13f49e264fd03207279090912196c4d033f82965b2712d3265eaf70870cbc31c4c70952a74584bd2d9892d24ec91f63eab24be5a264825d908c91934d0d72770c244fe0624e7b90c45a6ad1fa3f60a0ad3d9fcef848fd3bc54c466641453c24969f299dbca49110b32d5683f20a4244aab59243319ee4e28eadc842b643091165352156c45a72b0f622d5210c8b1f645a55c24cc12b21505275ab85862228492f9098c98a124fd2f99a2ca3921474426432fad9097d9ec848e14862256d2f2029c9bd522bb2127b111f6e1529ada707)))
(br 128
(k 7 5 12 0x23a89a2c4cd2761a941a7217d8a1a16b534c3a56aa9102a1c75163dd0b0d7270fd1527ba7f2d45c4c33d3f45c770a8911a3ecd32be3f9a7039085ac0c82cbe3a2628b243471215acfc53916f789cf42127b3856a69c1c4fd338e84cdbb1d9789ac2c6ea5b1111696c75d212d99ba43764e3a539999f6a50753250a107289bc1b66a96aa5d2b59083ee433f0b5a1c9e0a9b)
(br 137
(k 7 5 12 0x631d24b27e3853112d98a547c9c321a5b0c42470bb4a556909242ed4a8ad15afd1c3217d90922284cf42366ae95a90b2232715e2d5ee187433fc85ba4acfd2161113ea35d327828324b224f113f6622c53d16275a4a5449e221ef3d3fb749089d46ba488853a56fa4fc7ed2e760fb090e1b1a5efb3aab65a7b262969073f4839f27eaa484986e1a58a918c31abdee51ca3b0e7e8b)
(k 8 5 14 0x7d76d047e876b4d2b2b1fa76cc49590b41d2a29b354b482a5b2b748145d335216a18e996a5663091314aa6a1d24acac64a5b31768fb152a1cc5ba5544da62e981874ad469898d1e16950959889507f7b9a77512a74ad656ed04dccdd20a7449444ab2663358487d294b10a54d8fa2a502e98381cedf0b34c5796252c1c26e5e20469abcb183b760b210ef20e40c1531448ef1ee849ded35692b13a49e1705748ad0de8915a7920eb12820a9909ef0742dd2816ec745891d8387334e564b49fc85f61ed0b1334fe5afb089aa905116a51022bd127d908b1112798ec1dba374a0c9d331de25a9599cadd23749b41c83bec4fe0634c9f85ad0e42dd83c7456a672b1ee4ce572d9e8e91f6324a3ba65a951a6818c99f895079769d64f5524e40e7a74cd66311)))))
(k 8 5 12 0x53cac82a0f1d1093fc84378bae11de709093bce1898e190a543f849ce72b2127f0f6ef58c945488d3d93621725475de494aca5e7b9584dc1c8ec2c5490996885b9d4a4190ba461854c75164742a51713c28e948426b21a18f7242c992c2412752cb65f1d4d91d49434e4a7b0c324a9b186e725834a6c64a34f64f0a9476d28b8384abec3253634c1927b9fa6e0f2520e4cca3c1d3721106574f69f92d45c4c3792f3bc69cfe6a26d4b1d9ec042a485ba4961fd014d87f136e93d88490185d366a2a453a26e124a84a170129a0df07216f74d85b2a485bdc548a574ccd9f21458cf25a9a816325a5996765464e7b779250a91ec74a6d9f2128e2129b67ac65719)))))
(br 78
(br 140
(br 68
(k 8 5 11 0x819d28d1c2608d6749bc35877b8430682fd1c31d37d14778ef898fb23b133f54e32453dbeaa12c404feb3379230ba80bf4ed4fa144b4de2048ec044d33840c7582b51ee469822bc99b0c0f744d172d709a4ba484f71348491a44d02c15a9133bc22e130113b4dd864d916a71666f137909ee9f42cd46991a0cb410834fa14a23245aa068626c53a34ce135a5906c120429c8360902672829593d429461241c33b0481c8c3f89b97a063b05)
(br 116
(k 7 5 13 0xb18195217440d3e5b1eddf4b1374f8ef4dc67c141263958903258494151d055a8a942492ccddb0b1528b126262ed2d55e226779785b0b5969a4fe4b4a5a070b77acc37943104f62a516a710993875998819088b819035ad4e4b499c2d03778848cf52904a90ea414f6b112f2983693c5b153266cfa394c8214f432ca064a9b)
(br 50
(k 8 5 13 0x22c207357089ab84feb32669b87f4d8f745913227073dc4d9de4159a149e8ef298512a701828750cf90881c06c3257b8af23e7794a44d5e22e3b531c23855e4d63b6f539ec2e8a0bdc5d7eaa49883dbf4429a721208b3093779743da15c2791ee106759a8a5828fd1be820cf459743dcce1fa9b0f63fd0e134125e898fb556424bc529edde226c314b539ee6ae12486b1fc67882b3df623e45c15868301fc0c82b0d064ccde514e1424833da9c459452272d618deb328b040fbb2a4a792e92524c494fb2e9e4ee1ce8f9742e8f633df61edda77a983d87b70bb476a3b097781746784b3e063b441676c10ed3dc953651c979de60c2444d0a44deeed12b84881a4e3a1db5f4bcefa5c9566b1)
(k 7 5 10 0xfb0fe1ae267e8214d21fb1d2d9fe76135899fe16b30a54ed922bf352be261ae0a8324a10ae72967a10a81a95ee3de0a9b0f6175022d4770c9272a5a9a6b2f0399a48192c8445af6f702054a2d59327a9c15364d))))
(br 128
(br 77
(br 130
(k 7 5 11 0x103212723ad23329431dcb31598fa5e8b90822d2b351edce6907b0f63d328811f6772ca941fd864091d378a1bdd173711d26e97c85d641c3b9bc4754e6187392cbc21559a08e6474a55ac7e4f53081528fb3491f14b253ec528a58ead6a63ee6f3f)
(k 8 5 13 0x1ec3dcf4e91923a61295123849164848fa42c90eb235acfc4de428f92137898a559291d54246289ad822ca948589ca5a953de3efd1f64c616918a51867f0c94a98242c24598b55792d3ee5f0b90824ccc378eb53889998515a8692149ca9452ad49f210f6328599886513dc209e1fa1473b24d29507b61845d043db0ebe1dcc39788b2547e8eee10f6a537bde3f3512f16b3f1a733ac8b52421edef2d5289792f9e9ac9fa76f79a82965f2d2b252860ad4de6b3a6a60de7ccf40de896090b211fa4292359a7ef79bc74196c214d3da084a9eca0851ac8959ace457a6e69bdc9619432b9c1ac9a3dcca51378e924274ce43dbdd4a27a8509abdc953dd86461bc25aa51bd166754810b3d2c9ac40cf6214b2956487716c3dc9a7b1d24294c7b9444ab250325))
(br 74
(k 7 5 9 0x4b484a62579944d6129e85aa7d06194693dbbc3798630cfd2c8c341c32925839648911283a06127f07d975860f6693795ed32462d43a9ec4493f7bcec3b85d44a2e3e113412d4851027b8984291347e6a505352126f44995fae1)
(k 8 5 13 0x829934c5490716b352e8a9408af32c84a9a3e4595f1316a175321d5522a55ee91864c8998e840aa71d69c1482861cec81bacb226446a04411868191a779667a1d67f1328315234a2c848ef4c9351fcd27b0ebaa87f20c8b899037e9230f639d532114b6187b45c4e6a52cef1c254a2c4c96b5325e75917378edcc37a461233dcd5c240cfe109359eddf3d32a9c52e7a3f82e902ef1054085d349fc9a0429ae7aef0932f86f16c2ecb42e90b05349fcb2b3083278d3ac91d9184f1acde1de70c8c475ee3ee26fd42846a46234ef37c24264fe48d1b1d5a8830de7db4c44c75bde3e37a2c899311cf1f44cbac31a67d88f9f7133de8264897d04c934ede1d64be1634d174105d4fbee6e850993f8c31830946ad66a4fc898eb57cd4c3057c9da6fb1668f85b6192730da75913754e82618c346c760a89)))
(br 116
(k 8 5 14 0x9b34d044dc8ca2a042a62614c9985c84548599a4992a4608d21ed069b838a73bc91a5648e7e16b2b9391a44c6f7784ac9c93a473f4db04598f64aa56469530ea9548d36b184cb4959524f45996591cac3ca045892f2d92d3da56ef2620a7475882c8b15ac9dce4ae469b849235042d562ef12759cac485ce57d3d91a6e062cc9b10249ca0d165620536e785c9422c935492b39c77d4c3a896d0d362c5df4513725848afc4c5f0be26e8b0911a990833a89ba288fdbdce8b8384cc841643f97e8a8185c749791f41d0651495a4b094a89924c4aa72813b88ecdc849628316a969ac7b0b39e91248d1f06541cf5630326e49dda3b4be0a64aac44b5633792cacfe116a74692724f1f40c3d85340a0c96a1614f454fe4622c3493f60cb63e950530f640c251d58c953705)
(br 74
(k 8 5 12 0x59186b10679ba4222e262c483a2612b2cbe64e4d91377b065b0925a838eb2cd4e29c8fb0c958a72c5f327a28b12c22c5f31320e120819fcdc1a56253860bedf3231622144de4e81d66831f4d845a5b1f69c141e61641c858f6fb7c87b1165d5054d14142cd496ac4918ce28f270f6a0c4e5ac18488525ac10c196c2c85c7c44885974acb065b137ecc40e63d9d4d26484b1ec3d8ee5d7e8772141ce9fb261218a6c3b8f6d30fe699e64220e3dcb41ed0b96b0c3da47051363bc33d56164c44ae5a7f0f69b838ef48485cb626ed1ce9187ba469b96c25623bc9b1273ad3614e9bacc14a0bf426d799090b21667b0c250325)
(k 8 5 13 0x19441dc242be4234ef0833f9de991362051ac15a83868f21121a3890b04deb59683f90290a64898d646b049388b1de8589b9c26e42484b5c4c9099e6efb9ac244285a69936aa895c9e264ac8d2565666f278487f2644c9366f8e88ea129a96c849279d93f969ac61cac44d099aa349b9274251d5391a1868ea0e20e4f33934de9b246d3608599fc34873a1a6cd340c1424248e26c1132f9132ed076c2e5e174c189bf4768790de769537dc4dfb552aa3f54530626304898fb9d92cd614b3be26fd117092ecd4ca25f232aa40dc3211df131a629d137dd4c85a3a4265e09b9ac264222cb389cdd0b31)))))
(br 64
(br 155
(br 140
(k 8 5 12 0x6f599e43f5dad31ee34e8a5a821612c3539663bccf3ecac44e8a5a8d3494b50cea53e84264a44d6a5d41805d92bbcf30359867a94891de16b0967a0cb30dc2c2c485a66c141820ad48340d861fb030c1afa5f2b0de77a5f4b5996c5496640c7b963515d2304b382d84858b56189da9c9e5d8f905166538f30914efd34c5996a0fd32accb5b4a3af7978a710699b04538890d2a7549759e8b2123760a1fdee3dd221fa650a77bcd4475eea511da1c15829b)
(br 77
(k 5 5 8 0x3dc8494e0a1cbe0b216e8fd34c9ca2c52bde034720a41459e13494a889415bac1)
(br 142
(k 5 5 7 0x27f4b061d2d820fd42acdee5b06f549fa375ee8b1263c91622c3fbdc85a6566eb)
(br 146
(k 8 5 11 0x206a730c53bec45acc29e1270884ad5de831661f6a761882a0c3c9deb385a64588b10fa3bc970b5989fb846f6199c52875bdcba414458fd2ea9cca0ff0544481a2228af785acdba1eecf38433ea70b3e94c5a8c32952a23eeb598b5a2d0353875a0cfb0b12e9964e16ceb3f82c6125b0b184bedde25e6196c61bedc33d20a88927859591a4ca2c83197c7f21747748b0c14938ff1153845b3c3a61688aa4ef3e8b327e84b0d2b2b)
(k 8 5 15 0x505d62cebedd16a5252a6e9354add313186599352356a1e53f4ec589865b266fb4a9d23bc9fd04398819f469cec538fb2b258b7270a59a8fe295a7210b544a5634e7b336ec443bd6a16ceb0eb5ad252a748908eb89ad47d92175860c4c89cf4758eb2ba4a5495ba66b09121528c32945aa0c49923484a6b311633df6234a575a9e7a2822ec7c49d86348ff131f6e10b327ab589c25122d452a54528d249d868314b7d91620c8b295d6a7328cf12a44c7c4a9671313593c447d85a974a59ac84888a51eeb389cf5bb0116634e5642c89a2c7dc9d2f80bf43f460c2d061128b216835a874a0d624ac23696fb12b3fbac819fa4bc7bc7d1a8b5383796c3dd3d97bac7591f37c9c8fbf449e3f0b1090f35f758b5163492d9fd6705)))))
(br 169
(br 146
(br 77
(k 6 5 10 0x82cfc84d1c7d8eb04f9ca7f0513f24f0b82ba42c672709955e414953f49fb86127b1d2374a727a1285)
(k 8 5 15 0x2ea2c152438390707e3dd2e162332121222d478cc2dd2af16a375052d48e1d2634588cccdf61633312780d844cc33a26b577c6616cf20a4bdba12c779ec97a2c1eeee758a96ec84ca15f459f733117031033d9d67f1f640cf6ef3867a24f2103cc9cfe77c46564ac4cd06fb084b3c7f0caefa5889bbc2132132cae4e24eef819ec266cfa38cf06540697091f73397a2e32a70fb424dd53884a064256a7b6788b5787da0c67a2c1760233c4b8c93f7db0d5203dcbd3f27ad49087da134d97a9dc23ec42626529edde4249594b0508b54ba441847458f6af859f45381f6161df3f41df6af19e41d3f7d99d0642484841ad4cf9fbed8640c5acfc41e7e7f27ee12027dbbc3ed6a0c72f149828ca7f1f6ef53c24f69523e41e7e2be560dea7a591f036af1df4b85823abc6f4583b86383c2d2f0f2379fdd6b3))
(br 140
(br 62
(k 7 5 10 0x2766d1827522224f4d749137b9338e9273dd1daea94474749eea56ed148991f4bc93c4c47626f76ead433cb30cf45967010fb1f92767a0cce2268334cba574e91a63b67211deea507da95a64323e679094d88b46a9cf705)
(k 8 5 14 0x11d1863bd133ad1417437c4d16af0dd608f761ad4589f60db211de850819ef019e8f72073b1ef016e9640fe1eedd90d0d4a4d14b95963287030c6294da57c8676653d85ab3c11cda11d6a892421eeb5d0c7bb754a4d25e678afb191f0f6af0825483760b3e426545a9c40d163f5ce42c7e28a5d2d5130fd2e87e69c143d85d45ba48f88b839332767b0c6b520a06a632ea2e1665578e91135a974539ec859f6e77782ead42c666fb23e9d9ec07c578e93f4824f31a2d9e830f78f95e10553c9e7612b53abc93bbe963a5211baf71da849df4b858dd07e91cbaaf1bd16b31ba26b0b32832a9d0a23a444c1a299562092c112f998b6cd6068b1063ba8709748a724f09106fd033c6560a0cdd45839c9d0353d0c69c060a9b))
(br 128
(k 8 5 13 0xb384bac3a53612acf858d319f0baa8649ec59992eb89c9c7d875c247da94ca22d3f27efb27ed3aa88510953a5592264449f75b1163d88b59cfd6b2113f24f131669fa5459bdd921864dc9c45ccdce3dda71f022dd222e6606945a25ef358f8898b53d8651ee5a9eebb3593867a2c2d67a33cd30da699a9747d91f538831f56a7b0a77b93d599164da1642dd112328fb5287bcd44ab9d66fd0539ec14ec99da2e3e3ec0e79dd763e2ce17610fe42d6b0704142a6e420de1f4339be82b310a3d8eb338897ba9c3ac599f4ce1fe0eb593c14458857b9a6166f7828b306330d12995a88534dc22cc3dcf64db744dc165f1d)
(k 8 5 13 0x242d322644ca790bec0ff210654cc4e123dc8344cef242fb88ad49c8c116641c1e3a544a71a68b137038f92b116eb89c141d7130eb5abb6123b4fb425137e875cbc5a9f61a76d1f434edb3b95c847e88590c7e0a276524f681c7d0907b828b3212eb4ce57111f6848fb0ff0907b70c4ddb219ea542961609ba4c9c859434dc861258c53a2c93895c252a9b0af7586f4dacc8e87d2277d9383ea572767941117038fc2e0ae90529f63e1f42ea0e262cca913654c1c9988b2a63f03026d16a967c2dd24ac95837ace4f1316649c3f9ed4e14f03458b33ec7c9592b41d3f14e4db3d164fdf62be6f1a72f1170775853cbcba9245d3ec860a2cc8fa9c7bd041ee4e4d92724eb382877ace263be16e98e8698a58f88b3ee7f2107b8f8b51fc9c1cc6d27e89ad64e06169c7c4dcfe421f6a52d6667d14e2562ce4e793fbae22dd))))
(br 140
(br 62
(k 7 5 11 0x1665b1ee9b14e29d367b23a16b398289b1dc32893699ec49e8e246fb53b9c39d163bc2e4239c2ec4c3d91af714d92ba489a7234cba74c1656af20a14e4708e8314af7818dd1ef4d1093754124857d05170595b3c7ba0a524749ee3a4a6c32070b1a61eec32684da9ede7b528dd216e91a70573c7c282e729695c2cba192a7294f626c4db9c52ebe7b2121375f99c2dd2ef)
(br 50
(k 8 5 11 0x10b1ce0eeaf85b841169389b745988b6e8af4247da728b41923246fb24f3b24f4b53c14898fb7385ab761648ca5c4e123766626c8b0cf85b74b78af2ce163d8dd45c4def3516630d361ba6737853b169b26a46c2e3e29c5a8823d8728367c0c8f8dd21642ca77bcd6662ae3f54f1f8e82cd17052c47ea3b251161ce5d59c4c2e85999c416427bb7a9d5f2b1364cc67ad449c84ccd0614d376f2d91326c53a12b15983d967092964ae3a33e665322659ad616ef)
(k 7 5 10 0xba4d10b30cbb1305d4590b7d91d2354f050fb859869a822e16619762622cb37b9d4234920c70508b53bdcceb523a14d6240ccf618af15eb3958b310b0919e8fb0e16186a529cf614ef7082851d4319234cddf634d8899d42ccea47d0a4115214d060c6a55393516e918623e8b2087b23e47e0a1edee4153867c2c4d18727095c754ef75288916644bdc89a3e0f6f7339648190b19d6621641419756add)))
(br 116
(k 8 5 11 0xb30e65b2125890353bac40e7a7b24a4760e14e40e4af788858d7d4384a6c859211664dc8e1214391c24458fa598e620e5f9cc2e3a28303093a8f2ba0c2e4ae71418989590b41858b307b30e3f0318654c1c458a48832f598cf0673b89b4959e470fa45bdd4b0b9083dd37070ebafa3e77c2e3add15e1332724eeb598a723ab33f859b0497a4695c248ea3e8b4d80f6af3b8a567bad1d47c5863e81c9c679163044cabe4e81cae1705)
(br 110
(k 7 5 11 0x3dd2f5043dd370710a4be5677c2c1365aa965e47ebe175062945d89c843ee7e41cc1183133e8b3216117215396641053a2d527d2e859c2ceb16a539ec9f9a65d053bed07169351867dc86862cca73eb052a1e4a72541170b5989b539050b151162930b0fb3ec85a6589211933d22a23b2790cad4e1332711d3fcf47b8a71be4e49d2f8585f3fcad663dc4592f14f437ba1429e5e3fb053705)
(br 146
(k 7 5 12 0x10b20f154247d8c9b087252cfb0c37dc1d523253616aaf16a9faa4bb210af3b8a541d16958651c8651164fd865d5492b21711192529eddf1322229536f71117787393b104b630df73d212a6cae86212e742dd62174911185c1c7d884b9c95bee86c30c984a6d0a29c7d9d63be163ed0b67a0c7b9071fb2b259d63be16b3338708e191d8c709df3f1f63ecb526ce7113f4889622be7f4bca6a06ef53c24f695)
(k 8 5 12 0x1865d3248d186444998e994474ca30d1ab509b538d326c6620645a649fa12c18e8fb2d4a71f65ab051b05088c8ed640d119992b0eb84cbd11b3921446763bc8d1a65ac85f615f2b166a70a75890746a3f11060962af95c260a3ec46c4c2d4e77d873bee461ce7d8c94e6173bb8889c2c67bee6b151152171f7391519e57c2df6fd1662350b848859a72f41e721672b7e8b33f43f92b7eb9c23e83579670b2e85ac2c69ac50a2c4b50b7bde56a73dc169295)))))))
(br 57
(br 155
(br 86
(br 146
(k 7 5 12 0x12d0e1c0c24848992f82f89f54a2c8ca2217cead3c0c8425b2b3f8424fd95b4d2667888d54fd42420688c85528b4f9ac1f27570822cf93aa7e22222750ea8b2449a385030413a86d54c46aa384917ebdc25ad306d4b62217e12753f89b33c5f48ac434c3f6132daf9091fb4107f8486f889fb2d4886f0df2d45a544f9d611d848fc42ea681c7cef1164447db0a7da679)
(k 8 5 14 0x898f3317e8a99f30b1f23f99e77c465a1ef1312b22e261eea788cb63a1d67911a8e81bd33094765f2b1ba3f63f031d23cbbc6988eb4cc614e638f8de8ba289912d22cd68d9a9947e87ca6add908b2cb47b9358fbf61618e2622c22e172d3f4505fb45036cc51676cd63230445c2cf944e3a1eefd4b47dcd4909fa485da8ea67458882365f2b082b6a7ca3935131d23cbbc748ef184ba27c70bf65a18e2735849d488911ac889c851108b8887dd1d6b18d1384cd48f8d325a22fda19033e41851318cff0975845be47ec4c1ee6f183359392f89c24849160cf4dcf54599c465a95))
(br 74
(k 8 5 12 0x226b515325b11b592d89ac427da616293c2470c46d6116fb3188b89cf410542692613f9fa4450922d6a34c7e85f85a42186232d4f8849fc44c85a27493fcb5632b25e494268faf91f2eb3792525e8fc144cd1b11424426021be232d0c6494dea75a84d98d031da31cbd626709e89d9e3f9270c23f4b2968677ca6cde444cf0fc4b5de33c5f618cf4598c26d166f5a88fc4431c149091119efb19f0ba9889a935f95cb56252c69a4efb20a84a232d1fa85a4288cad3ec1)
(k 8 5 12 0x244549943ad3227c798288b33ccae913e1947974cf419d5240d621523cba53f1925657dee2064f488cadba7f4c8fd1196eac4f2a708d40458cbc7e152f7378375628d60a6c3f475a647e8fd4cd1433cc6793287f0be1f29b3f4de671f67e92b3fa64318de0ad2d199271e5f633d0345b060a1d66f0967487ebdce93a99d5226447cde18327318a2c9e336b03f18d83130ef22c474ea22e5ac1679ac22cd24bc80b048f91f20d8447d1695cb586e95aa248292620a3aebf2b4c845c4d550e926889cb4ba75119c0888abb192688c9924d3392d256e9256f7378aac0c3a62281cad33255481f9112eb3c182459749ac319e74a356a4b4494c234e7a1a6918c88b085aa55d92b4c6e34c374e995c2c42d23190f72564ce32a99293d5ac46d63c9747d8f7858fb9e8ed425110d7039587f82a653e7d)))
(br 74
(br 136
(k 6 5 10 0x75cc42bd6785c947cbec858cf75c4c91890d0d3328670c8e4a1169e8cfb7cb52389bdc96896ba56798853bac5ac2e26056cb5229b153968e64b27103859039192593bbc92a464f60b1f)
(br 143
(k 6 5 8 0x81a6c15f4185a072113611add4589f2c458a0da715262384919298629dce14f1396bf4748e93e92b91afa174b0c843f4de69b051705)
(br 137
(k 6 5 10 0x6f3acb10c19e8ef8aad4758829fa65064cd5de25a493f8a39fd636f084994ff213da9c3e85b0ef0b2e814e85cb58215b353098c569bd16af)
(k 8 5 13 0x4ac9ec94e909f2bc64d265626b2f2d453ba4fb91c14778f73be9a2b68e0d358d1e565a4eb0fd256d3a5a5b4714e29cf2c9978b10c36115a7915b2b90834d3597d2497becaf8e79acc49792fa1ba40c69baf87728f312c5a612f319ddc32591c24938eb9784dd1c578af2c5a6649fb272432f9285d0ba5b15a7b2475b24e376669a8f90f9afc96469b77898d1c17682a68b629e43271476793e77c8df61370914eef24eb7d2477ccc12d6234e4223437be48b609215688b2eabe57151fa25a20b2d9aa7c414fa5aabe5652531097cb53e57bf5057d8a394993bec8495a4158251d632b1f62c4ce15b0922dd7318a8a192d618a3cb6133125e1f498cb55e4bd932b3ee423842c65af71f63de5a4b5625a8e44ae5a5a8b12d456abc962d473471165ab264b0b))))
(br 86
(br 58
(k 8 5 13 0x510c228a6c4f8f75790b97cac9792f57bec40c57a5f0b6486f51ca6bde324852f7de2c81959958b1a383ccb47eb265f0909f84884cbe5647e07230eda489a9db499592f1093cc84b11ee20c464a1ec84a22ed1366f918512c41e64288963258c9214bdf64d09f11b2b7b82ecac848e9309098ca7eda127929279581e642ed8fc2da6234236124d6232d1da4bc9f9283cc2656d37597c42c47cf72f3c90323309445d2ef1f606185976da0fc77984778bcf62a4614585886f2698c93bbd9f13)
(k 8 5 11 0xef93a3f2509f85bac2267d22367c384dc963eaf0fa46495a42fbb38fb0ef3d94c8f9bc20741444f27d92b4c57a5e242359e549375198fa2c4c5fa2a62256414d53112e8aa9093ae27210ad8eb4cc846e1fca989c44fa4acef0cf58a275312d7ec7d224505122cd64442fa2709588e90a735d544688d6086f54c4cfa3ec4961249c7dd8e22494cf85dac588be818b124ea725a5f88d54539eefd15223446c466a51c84cc4cf858e91235798e43134c85d0fd8f8d3819de7b0eb3ec96a471931888c7d2f69c84928dd1133763e8b4c90315e8b1d634d5f253d8cf1da4cac4c677c2cf265))
(br 62
(k 8 5 13 0x13677c440c6228d08d8888d5ab0453a648e891216c18a846abc1f32b85a460a1bc9390b97a27610823d83e482a92e9832b90b742643de062bced9598682077c25f64512f8a9da5052f95c2c89aa52215e6113e2264fbe482a921228f617ca664227c47d3e77cf47ba6c7b93d899648f864c2e4e12789aa5f248c4daab2781d862325111378dd14785b9d5e20644e5a30aa4ea25681d0457a072109b3bd83090ef9183dc4e5b115a83746ec2e574107b4dc460ae9112216af074a248f9f648d3ea9a091322673abd92411464206b20afba08f69f4882ec4cf7282650fb22926a722651e1644d92b5608b53dc42d5f1316b939ef4d0f622c7bd0d3e22d0b67c0c8f90b7492789bbe2319)
(k 8 5 13 0x10330433d1158a6c8d090a4a5d858929ed4e7911f82849c6432a64f20ed859e49f061228d32e8cf32a65061ee58a3536dd0b52e8cf3290b3c8b1162c11622d5831907f20d629b3aba4958fd1d4418ef3aba4849214bdf68590b748771ba1be432b82abc1f26f828791fa6f32a9c4148487798e16e9a0874c9e420a731c7c42dd2ef88ad4ce1133748a930ca20add229bc3bcf222e32750c63282f92482cb4829bc3ca4c8aa704d8288ea13191d2ef3a86b4690b0209353d8290b74c9cc6b56093d11f1fe0a451133748a374e932abc6190649c65236266e857c2c3d74ad53289)))))
(br 69
(k 8 5 15 0x504ba930d31a69395d7c7ca3a3ec40e6663bb93c3f54e598d3568fd4c8fd448b30a585a633561852a543cab4a7318850d646616d32024c8a58ebdc9f2f085986ba3ded61a4d39e94323b731787589930ce49d8d39ea242fbb80859a92a8d538fd59830b4d4a5faf9211f214a9544e02eb28275c0e8e3ad032031d0ba2b251988a52769ebe64234c7ccce2377242818f90eb0175d1c3ae6a3ae62908a53ae032f15a0f9889e54e5f318444224c7195a88312a615297d871f1ee5488d4a9195983e430a949620b3b97bdc4a95246844c15f31f06e985eead0f98f88d40c7ec7e66c14d9bc266694d91a26c9a9d23ac88cccba445ef0b529013043de224750980c2d6a0fae913f8f8998ec04749252172d475ef1154854a242ec9447696475ef017e83eaa47e8795296a0fa4121688ccd525d106444fd99b0632cf)
(br 77
(k 8 5 12 0x46cfc4683aa252a42562ef30c11a7d0c2589d63e2c4529f65e3f12f279f23b44f65eb533dee20701468989c27e8f99fc243856a768f94fc963f99ef734a14445f618433e5ab18485384961323359a50a06167bdc1a67e1847bc459e6b3e88e92a1d5623f3fab43590120230d13351019a901828e40d7013e90b414fea53483f2c51a266850b17792312b3367a0cc6c10757b92b46888bdc4468af920a4b5f21d705978f94ad547ba06fd448e10ef40dc309030c26562347cc7e06f75695f256f709088982acebe7bd8c11263afc0c4b48a448fd7b87d7cccd826f)
(br 65
(k 8 5 13 0xa98efa5cb452ceb89a9ca91530ff055392d5ac049f8c33f8eb53952444445630910aed4a92127f1314e61a7e18d534fe273527e4fe271d27e4abf6024d430d6a16e5ac174dcc859532a454e5ab3898ed42642084cb5863d19c48e12c14a854e16a527f1113f89bf45a8a79093f3ae27350c607f618f4fb52c16021527512782d2c9a9622fbac8fc2dd2254829dea51c27927eb11624999c9191f33c9fc16029992d843ae3e678a50b6c119f099a92740ca5b3c9a9099384066b4b9fa065b1052e85d42606eb3f911212b169834a126096c93c7dc249c92c0c9ad2ca98b184beddf3d20a908672d858c7da627aef8189aaeeef2a6778b160b3e9634d032071f079a5bbc41535848792d4305d2a599b3e1719)
(br 89
(k 8 5 12 0xf30308ebf67f2b22297a561fc41b193f22284a7649c36c6696ef25858c0c81d6d2648426583051c27ec0c465de3bd321fc70c263b4b379ac0fe9608258a4cbe1fa1fcac7ed2e5e0fa40e76937786930c9590520a88c9e5a7b92b3dd835f15a2b65a0fe1257def1d3f96c7c844cbe0a4c612161afbb51d3e5030f7586423b5630511d9ec24feeb079b08798c9051f2eb20b038f9091e51902ec94f21e52703778c32222d582475ee1dab17598c588793ea4cff0b)
(k 8 5 13 0x267118e9f49094b3ee2644c90a3b110823e8c65a0ed90cadee08d898fd4d5259f9de6184ab4212eb958485191fb09a5cae5e0f2fb0fa469193c94b2327984cad9ea723a7d8fbbb8953ae3e2227d2a484ac5de1823b5030ff0958a548488fd1d0a4651147492a628e86b84d6484bacf22124265a6b098ac612eb3fab4c61327d1de4fcb12f895bacfead49b4c549332d41fd82a54a93f21644b4df640c7baa4819f4548793ebeca60f3030cf9fbec818d39f837ccd9f2b258631a43a8d2e906774aa4828cf7d93f819f442562294ea4fc9fa075f3fa54b6c3))))))))))))
(br 69
(br 130
(br 92
(br 144
(k 8 5 14 0x13915edd08352895294cb611436191f20c41d0d3e16f6ec6d4e890894f95d528528844e9f6454c669248a503e98cd23114141a067229440d4e41d5e2bc52a0f2f23a049d9295d0d61a4f2c730c41a7424cfb3c8694184d493a09040be7b15cf21e5ba8123a9d0b1915e08923a7dba2947dd85253c92b1069d08e1ee813c86941a950a1027920e8347c2c839399593f7da4a2869dbdc7b25685a3d8647c34b1c379128f4eb4c0e7414750b14323c1cf224a7910646e6e1e51e4663f4112b7fc754e20e42a0441ebb1d528a52248e9bd3a0de890c6419f42a959b088395622184a5929e53eb71021cd1d3c893027cfcf63fd26d320c0ae56839bd3a26b1b1d64462a40c2bcfb153191f3ed193d9e433cc63ac8aabcd28353919127072168c85f839e483a0c208b7286c3093a5bec8a09afb8aa2437a753e71)
(br 159
(k 8 5 12 0xf7110798a818cf2b70a4c55fa7b0795ba3522125239e4309f67b4982688322a4a630cf1ca349788ea23153ca4ce2af11b9c8b33d8fb9787fb1c9cadc9cd763a13c20e73771667b22a59cbec234c418f211f3d2098c7e94481a3e599ee220b78ea0e02a51139ca4a067a3637394952223ad32cc46ade02041c4d2527d84e29d08a47c910d6513e88f286224d61346b2d8a5222445fa899badcf21039b93a8f0359da89228a5a266eb7419110d6b7469251ff490b68da3f591598a846c548da4a4f9cd844ac958839294ede4ae2a107158fc44e29f)
(br 156
(br 56
(k 7 5 11 0x2366782ac6d06a71d6274e6274b7468af11a6ec6c2a91a5755f19b891308b25aca444948367875c6c9288367d653e13a8d538a711b9589d14e4a106698ca7cd62dc22d648d88911a379a6321f64a9f0894f8cf46a9c67a0e9d27d84236321d68d5396f46c379fa35cad3f11)
(k 8 5 13 0x27c2dd4e256b74f9549b9064f81ad6e2dcde9f24a2444d2b1265bcdd4e0eb35add3e8d0de20c5ba359e83a744a8b7106894f844a0c40d6f37539840cf7fc6469c94628b341c6ea634d130ff898af2365f159ac040f6a54289f4684f9a67d1264fa346246c4fc543d94e8520c7fb4caa8a70f64fc64b715e4fb163613e5b1fa399bcd3958c5124dca28a3c666a0de9f5bc6c5393e6989f35cac20cb78d8b734c6b959f420c7b538759ad3e8d28c440c52796cf616c2a9ed3e419a60ee41c650727c2364f5babd1a2dc9d16e17d3e610d64dc9d27954de9118a51d8e3dc97baeba33c33e16b741835c6497cac8c92f95d7485adda60be912dc8f57863c5446d9f3719e4751b9ba0d4e81))
(br 138
(k 8 5 11 0x14e85041a9d0b03042a4e0e80853a163f3b15e2468e31e264050a1222bd1b6138867d042354eff8d8d306f6187b5784686f44c453f630d237acc3791a2349f889c63f350af1478dd25fa1544fa342d9bc4f91b57bf45385796eee0f2af85a044f86f1e55e2b27911aa711aaca7e9271b086f02ddbd5f5f34c2bd1a2cd8608d11a71b0d3d3f3588cac52ec2a084094f181a7a0633619596113f4115e73071538fd1c55e8d34e6b2f)
(br 129
(k 8 5 13 0x6ecdd1d0dd33c731861bb6f4fbfc55c38c2dbb4f9a8b322255c85539112ba24e8a714fb766f190888911c53a5b29e2751a4296e29ce34b67838d2c9d23a88a95fe1e51e1ec710f6574e25b119488b7a08fd889e45b84999f19444e28d4fcac3154e2badd4f81c5ba9f296a1b3dee14edd0a738b3c3acfa0d2dd628b0a4c41c44e29fa7c94538fd08338a6ea71fa918c89f20c41acec24dc9f26a21506cf1067bacc59ade831f)
(br 66
(k 6 5 11 0x2326f0d235d3c2ce561cd139b89ba368fd3c7ba373d1666ec648ea70dd0f2b726e7ba344ddee759664740d047b8891fa3f496411fa8d9ed4a256eb11af70dd468f71b53c442335383841c2e3701)
(k 8 5 12 0x59c443763e9ba5e713ac14b1f7b897a6ecfabbf43ed3767840a272f75c24a0a6e2031d1031997840c24fd9287f876b3d2597a6f19388b716ea72163dc5f53a0423e5e2cdfa1bc37ade4a9112f379074f867d854e71a489125ecf3f4388cf4fc6e6b4b0e229dd6514a74945ba4acf8489f13e26e9f5b94142ea7771ba4ad255b89f9a8e2a78d92f3dc67bf43de4a4bca709f48c95d709ae81dd0b8d90b14ecf7e9ec1e6567e8a78dadc46d5e1facfb09c6966110b9788fcd52f7e87142dee23292bec579bc4096e27d1a37d24274de30d1b358d85b88f62a9c5764a1c55e1c53ef76e837adc67a9c978838d86f95a7dd673)))))))
(br 56
(br 159
(br 146
(k 7 5 11 0x4dd662048f5ba647e8916389936abc3491d5b93923a2d4c6498d81ad6e854783fc0c75a15029b11e2651163a7c628c5298fb20d2226cb78ea748e89b23ab704da4622429b51e1538ea644bec29b408612229f639371069116ea9953a8c753b5d11da78fb1228ea744da06a623f632a36d4766f43)
(k 8 5 11 0x51c24e3aff23a811038ea3c4784f2228f3588d11d95d759e8fa6c445d223d6e1eeff23a74a3d36b51362549909a49cdc4c87f33e36e93291d3a49b40acc3a6a63ec44c83a393d1e10688d746108d628934ac558e2044e5cf2b47c4563e1366167d3c30a2a9abee36af11a44c5ba3f1d0838e90747672c11378dd45d220c4756e8507750c8e92d665b93e029d16f7f9358d89d8f91fa891f26a95cde22126d31268d4450713b1f09ab1e2a31e2249bed8a272a89871d10a838ff8ea3dba2dcff2748f0ff8aa3e16e838d91fa191127422a2a49bfd1b4f13b7f8479f6222e2ff8ea3f5d12621449d0e424d62a2228d8dbee029f))
(br 155
(k 8 5 12 0x255353ec3f89ac051953b1c9c846a4633031114d53223c3fa3eff11f7fa351118a4651af74fb749089b29c31d4e4a49490a9d8e243532343791a9f7bbe42788fb0e22b30ca4d94e1bc3f897d1cdeb3096a7a985f09b5b9bd1aeb09e2f89d5a8399e48d08d4e96d3e4e453c8453c75d64956d4648c8a8d644f8ab6d36a3b212aa2dee7246a229c53ba6b21d69108d48db44d8e7539d35936cd416b354f89f4689f16a2e9445b87d8c9e439a3c2d5ce13d1a8153d2636cf)
(br 141
(br 164
(k 7 5 11 0x47c810c64aabc4196a7da7c20d3eeb25e1ae9e4951f73864abc9f19227d6b357db3c20e022047b39c9639c33d144b6031db492d3fdf61ed6620c4192573a05d61e4a388cdb65efb12f3c96ae767a9c4888ec04a2102a73d89f1153e87d7494f4be029b06f57a541ac4f40a9d9e8d)
(k 8 5 13 0x3fc9d8b39cb0c3766afb25e1617fd2e5a1d62bdbb611bac59c859b745855157b9c6ebfc75cbe6b1328e4865e1bb219d96b5b4cf3145995edd9ac7c57897dbe264d4739f6af1114caddba25f610fba3c458b2b1356793b808652d53a4f846ad4fb1229d0514085db685a9ec67b9cfaa70fa768514d5f69f3687fbb476a431f08f538dd7fce42cd3a234e75394b4fcd506454418cf469152729ab3c399f5cea726a26acf97bed5f190dd9d9352c32b1bb67a58dd29c42cee3e2bc4ad4e132969855eeb0de47ceeb316d2dae79a92195b3e8f251599d92d20ce6474538dac0ab33b4284fc046f2168c8c337602839c853a4b193ec22aaf8cd1429e334b0c54be97399584883da9c9f3e84f9f50739272566972b0de6e88eb3d519cc96074f))
(br 127
(k 6 5 9 0x80cb5190f3212024bc8d8cc54839011833b8aa7c969018f827e2b1f0b6c6583219d84553f1997b4c5751d47dbaf70b5106a7486328f8a73a41ad4ecf03e1f51a88b765703)
(br 99
(k 7 5 10 0x242952262464af9119379061be4a097d769725484c30708318a6f488419f691314ba5149311a979bd2b1524a25457a34274f6c19588a9f2234c64797a9c31437a5b25838a7c942448d8ac644288ab14de4551b0797925222c53049a94e20e8d62c56569f)
(br 78
(k 7 5 9 0x7ec649521647cf99d8a1c751f96c04566423ecb77cc9444e5a4bc97c964206fa988327e4b2142bac97840c051a234cf11a8ecbc852d92127da633c9f0be8d37bdc7484f9673b11a4759ea78c88d2a3358f8eb10648561959358fb3e4b03)
(k 8 5 12 0x9b2267ba9c73a268f8791cf1590abc8ea0675ba447e6a23a3dc6b4da7c49a3e7babe56dd149a1a2627c44abc46c4d1f9a853c7c5b8c128a7c2348e27df673abe571908d3987bacc1cdce4747dc2cf727abd3640c959cc818f725c7440d9e8d0aa257153ea06e75388340dd226c3dd36b36e859abc23e0cb5d909d64f57a6c8f8e715f137592f7b91f81a9ea6811f644d2f3ece625ef925e25f0ba1c1c4be162264224b0b7ccb44ac85cb5f2731ba2564242d2d07b3c8e75acac53cbec315a59110de9b02ad0e0e4ace6b71da9f698af27ca59364fc1c34ea63b8c97ccbc53911699cc538375da894fa15ee4d429f354fa4b4306b14ef99289f29e333b14367888a9e2a3a4cfa2cae068f)))))))
(br 155
(br 68
(br 129
(k 7 5 10 0x47d0913e4d485d063e0a0db50add14e4fb0633531514d98a544912a33551e1216ea7b04dda087f102246a221682dd2123cb06323e4b6c6e3f3d048adcde304379fd5f599ba2df1b9f85ac648ca9ea646437acc62a32316eea56189e9fa793743f4f31b1821fdba1513ccfe365723d3f11)
(br 165
(k 6 5 10 0x84b0484ddc215ba8f11d53d3c4d5829f18afb23223321304fe26b0b4756ecf18a679018e8a99534fb745168647b3e32f70c32de5a2dc67cd636425434d4b7908cf0c167921b28c19eadcc53f63b3f)
(k 8 5 12 0x1f66ea6d192327e8a733cac538fd141b5ae64f67d2415d9e33d6e236cf85bac46dba8591923309222fdab8dd23ef9a8bdc46ca0c7eda545f223b090ba2ba3e67c6d6e7ecfc8586099f1b06091e37195386f11d9eb74cf11b67bad6e2949f3dd0b27a23d4a3dc5286f4788f2ec6d3e6325619f2b758eb3749fc0415c5d20b0452b3c9f94e4fc4636b74293f0839fc6c759cc13c9a9be36410316224c9958619f2b3ac42dd68114f35c6d6ea519e03375a04fe23a7f1071b5ba9c608799f85296c6f24a7cc36f23a3746e8dd88d7c88b1488bf656053d4e328edac8ccaca2c2dee4fd2f0a7a990167a865bc84908c52a6c1b58c5a0c75d630439e324648cc0551a7d244898aa8cfc59a3231519618834fc44a49221ba9125f49a8a16293458cb3e3739)))
(br 140
(k 8 5 12 0x852231b08121667ae861bfc48a7ea230e23032224089157c81c7cfa44410351a7c0eeeb311a958c55288153d414d51129e8fa354e1fc4aebe18a7f18a48d769ea512134853ea3113c8a9bfc1e4ae49d3d02a7242295113c9110d61f4ae8f48a7e062baa9acc4050a475022969c97485a988546a9c3c81367a8f48a7deedd1ba1bb358889aa6d1a09f1e5d21cccaa763827d0654d4f092942cd22dd0a78487fce437d3d4a6581b04a487d4f9459c8809368105d47a744896fb0cd450502405224f85aa041f4ba7953d24e60ca4f0734f9f43ca3deecf)
(br 98
(k 7 5 11 0x7913e9cc6c9c92588c0c9285d27dee47e02f927a4464a8f91d0ba23e3aa712548a7dee23a4d94ab7102318b7a793d8f87947a9e36dd10223cc61e58e2447b8612ec458623c9b202f9136dd1013288fa04f94767a88a956e1065d0a54d9a41366d5b91e9111a2e94a20d8e614fcfc308810fe37985321fc1e4653f9754e1ac408528fa1554e619586113940cf4ca7f12d2044f359bd6eeb)
(br 110
(k 8 5 13 0x88c0cca7f2861fd32952068f6184af13392234f111a79e45255d30a048da3d6ea511b67829e4f9ec6c4b1024e4d6a55b88122222303af9218e994304ca953facc8892247d1d7f91d0d22dca25347a7c9089525681818b9c7ccf8d8691112e9e432984194c2951ce8e825bac7bd0cc281a04fe2428111d5284723ee7475031b5b87bc7d1d16140a6a4d549204a49e56f1b46a9ca395115181c2e4a8e9393ac3993f0327e67bde425b4a890a29ce74928e29ec3032733f08d5b848d46720c34928f0142b3e369b)
(br 116
(k 7 5 11 0x88c0c81acc8d88d27b1f81846b1c47e8303bbb0427ca5546922cca79ab3c4f881a943290233d3a4aacc50cfa9f3f91f24a106c18ed2c30888c0c61afcad6e2229f1947d2551b3f04e9fd664747d5b8cf079409fd4eeb)
(br 128
(k 8 5 11 0xcf3e47590218ec930a9414e33e7f1b5b8f91cc27e368313f679f22dd0b529f4a74f23a1f4505229284f3e9fea23de6a27eeb19e21482a88859fc6d6f3d037ce44aa159e2a2cf9084caa24751af911acf7b8a7b3d1d163909438ecbca88732159e90c6dd63dc3ae86204c31d0cf1833ed46373911f7ca167e9b08d7b91b6099e44dd608d2063a4753644c9b3ebac4091f2831bac8811f2998ecfd6e4fcf726a85d3c90aa233e8646e174b2f22549b4c94342c37a54d220c7c9069b09915adc9e2dd0b16e6f30ce54a65)
(k 8 5 12 0x1f2244b795a7c2951e4e481c459227ca530867adc67a3d229b1f27b89f33cf79f8eb12303a1891a8941123518590311ef933c84aa2eb11f489024754a23d3f3f5b904889220c2811f29f85832984911f2398f981a3d36207111d66793e9111f8190b27a046793e3ac85b3d0253d392054a615bd8448982244a0b063629622294c12ba99b092b2071f2223e54e8daf8125d6c1504679578188d9fc466a33c959091d667a1452a640de655298537211035999e2cca59fc446393691928cf04e54a614dc8418e6152a469295)))))))
(br 128
(br 141
(k 8 5 12 0x12d5393f4f42c8c9199ea3e13a67bef02730ff44e5a33e4a2db1997d2c538a527caaa4a838c84fcee163ec232fb97e0536851ee29c8cacc7fa16224818cad4b59228da588d5cc4f8cf4d967193784ea174f13aff41ce45b89b33d6a2dca7a3e9b3789b15f2f6489cd3c9ca0e162dc968c5979745b9192328540acd4e2dc8113ec315e1f56ea38f65b04cabc8cc7e761f4919cb742149cadd3629d0213e4dce522cf46d248f9396787320c4489ca24decf3758615f4723e4668ecf9284dcbdf7210409817da145989fc0db5363244ea7d8a27c4e8cf4dd3c12339a78b523dcc42a2aa0830a663a2253e835b94f29e5aee73929e474529dc90bed0a27d81b6a6c8e835d3cb627c6541add8227c7d9246512a53c854d8494f96c4f8c55ba751b3f)
(k 8 5 13 0x4bc214b329dd72125e59bdc3ec8595642485a625a5b4852f7b94744c3ddf32f3992115f96c4c52d6b2f8a89f24252e5ef7a9a3c83a3e54e3a47cf909f0790897c841bea6857591d2434311a3e69623446a14b620ec522483b0c9b37cbc3e4de3990b1f7ba747c925969472172d8991520e8aa541cd8b4b22a85b265ec726a29d1596853d2e5e4b4449159684fc56433b20e09b224ae9f53f3b8aa5b1f6988cd2d390a78fb74cf7bbfc5984fcb52f226c90acd0e97212c6909352de2697c547d8fb4f8b51f69f42d4d1e34c9148513092c867239c835986911e419753e4f48ea3e9f2dede4ec9dc849dc7c5bc4ec24f1661753e1129f23eb7b7a153a34d2f26a52915106c596c4d8e07d5ba343ed123ea7c4693b4fc5413a8d5bc4d2f2a634c67a6df721093a18b789a5e4b53a90c75ff3f))
(br 140
(br 72
(k 8 5 13 0x11540cb308f19f1b19e41cbb532792f09f3925e20e725d8aabc85a0e08d8dadcff8aa7c46c9e085a3cdb258188331c50e4a41a264f10703bb83cc2c8314a1b49ca355e16f414f8a511eaf41939296271b216c78a91383b1440caf47869ce467bf409e8f4f8fb5797e9240c8d9cc9c8b381a75062ccb7a946084d6871547abe268910208f9ca8a7b93c6187f4091f035294f0ba60d2ca794f8a87da5b242948dcd418e36c927a3d5e1f43e903224b6ff0a1c0e7640c8a9ef3585a3d3edd)
(br 64
(br 83
(k 8 5 13 0xaaa99cca987347e425d065608469f62ac70854ac8ef708f95e2a4294926a4e9cc59c55064544e974ff7d8369ba7311e851ba7d23e2359e9d73c6c1931f0af4f8d9350ba469fe47c6d3b4187f15795b3c95d3dcf030fa11cf63148f0c12b8f6af0f6cfa986099f2b19e9d0fe57ace824696108f33e064d62b2b29219eb3a0c6e9e2bd1b7b95f0fe375032bd4c8d1131d7fd2c0bb1b738f209a89608e705557b3c31a3ac12788d982654293531c63d7c8db9c46d2e2b2f)
(k 7 5 13 0x2243e9121f48989c542d4fa608551071b3dd1e44d1b47467c2d6e1e4c7256225a68db9c33e730b0d346dce224cf30616831fa1f6c260c4e2a02fbdd66dd428b54946e9061fe36b381a9416ea5628a52cc5ba2626224c741a7437a365791b5b8b77e87311b8ab14763dc59c0c598a79cd9f1b92846d5ec10ff818c145636b74183062a454fb1b07f59c0c42bddba9b))
(br 96
(k 7 5 9 0x6d28a34850795384ea6b1f41c6c1e54e46d1f41c0c29e364eca77f89f474f223640dfe46c4d24a6d1add11b578ff428ff0c72f9ed4e2371314b8da9c8994f094e897a9c53829e96514e93c275060a2e720d4f035299424d5e8d8445ba9f0c611e06a77f86708381c251d0a72eb253a89)
(k 8 5 15 0x29c4f9152cd4e851668ea7441c59a9d0a2cc59c6d03749e43753633d4e29cfd0dd4f94f454786795edd21642a0c53d069f05741a9e36167030baa744d3a8924a4294a14a856e87da9492b74fa14e83a1420f434e8aace4a2a5092d1eba29eaa14e8528832a95663fc7fa9e2a2daa531cff839f447847d4d0add3484294431d4a83c94599157da9c3dd4a294cf539948193b13ba9c0d0add3c824836b742e9a4528bac920d84538dd0caa7a28dd0dd249f429d1e3749229d3aa528ce4738a541a0e0a68f11ea727dba23cee7d8aaa0c3feaaa714e39b74828544c8429429606dd428a524af70b342a571b14e92c0cf2236a70a77b852a0d2b09f52dbe368525614e41d1429cce20ca2a58dce44f8dd478a720c53cd6362831b2834795c0d1311))))
(br 146
(br 64
(k 7 5 10 0x5291eb710ab31ee47e3623b1b5b873c6c3250395d84fea714e958ca29d0a2dd3a42452cfe22e918e19f5f0bee70c2832a68391d5e4fd030ca504e79e89fd2d0b67c6d6e7d0fa1d71b13d217618da9420a756e24475b2452a0e8f20d5e27446d92dd13aeb53b143ed03479214e44e48573bac7489e47e9e428839ccfc8f94b03a98a4d1d3f27ecf0e6749bc33ce68f91f9f93f23e73a4b9c39bee369b)
(br 72
(k 7 5 13 0x31abc2789b81c2c5b86e96dee3147d0b789b267e374e642c67ade07611f64f9061bc5ba0ce79c837a6c4abf6062ccc92a627c9520cc2819049f93f20e7213f4f20e0761bb8a53743796f03478cf0f262a7ce71b0952e895314c24b41e616c55286f0f9699f53ec710346f02b09612064f5619ce04da20d2a9d)
(k 8 5 12 0x8540c74a3b0b13529c7494e9b428b73a4f242cb32162dd0add4cc6c53932c7274556c242c69a3cd227c5b98ea52163dd4a42e36690d326d0352b24823e53f41c10a411f6c94dc6c27d0ac728869136850694d96129c53a154b1b6e831d4a84c2c4e98ed30a519e8514a998da6cae99e54c5299f0b1d6d39586993a4f838c52b210ca39a061bab713ed33c883b4c1e50b3f27f03a9869a158f110a7a7d0a2dc5256e856e89f29c9567a7e14a7d13e2566a14ea55bd84374cfa38cf8f8a527cb2ce67e9b90885a54a718a42cfa9f1474bc4ad2fae8e425f07aeb4c83a5e9590a958e61)))
(br 116
(k 8 5 11 0x4adbe7f0727e15e8db789ec0dbb2b16e2dc5bcfdd618ec108146cfc30bae5e23c11a7360b1c4ebac15f1113a2be228db7cfe5b1327e4e44dcbc42cfdd627e6e86393b2d83dbc4e5d70ba08ff2748d12d83a56b71fe6393b650a7978b3275d73d13975c2d831d14f14f2f42a0629d3f39c40d4e609fc60a228d27e274a746c4ea23fc52b7463c4c27b3f3f93d4d85aa6c3fd069f4696c4aa5eb39aa171b27e29c4a9ce275069b42c14edd1bb6d469491ba226da52cd6176f8d8b0a04376c64eb0458cff608b729d033510226cdd8593f4ed06071f)
(br 110
(k 8 5 12 0x44c10a48a6c489f53e3247bc855f2b27a42c5393f2195c7c2dd6647442c8442d0ab35288519e6087bb3d0b2124295c753614f3f99f2b0857bc7d4e474852cc0bb2133e5640e3ea7a9a0434d4b16f7dcfe0e1bc812969fc85138ea3c29c9ea7e224444f8a7a8bdd038f82da0444e72c18ebfc9082da1692182b30e753b3ca2a82af3fe6a30ca7222a0abd8a39d1d4e4ed23a9ca234f28e0de8559d056e47464cfc5ba9412a7f9facc39e8e7692b4e5574fe82af89888a82c527f2109fb3d5e4854f357d89aa421cf3d30c9fd3ea212153adc73b17224128a1fc42add4a4d521504419cca0c555e4d5510a5888e73ec854e890af4694e106af29ce6504918a890a828342d263f1b)
(br 98
(k 8 5 11 0xfb47c29d2a46cd53f09989bac83846cd53e25f1553b1c2bd2a0c6af8390b6387332457a545793efb8d885a3c37b1c449074f51eaf27e46ade2640c64c544f9cc41a763e9123e14a8a90322b4144c7d062dc730fd57d04a084ed056e898987591f4dc6c224c98d91b1271375895b1c4191e23d231b8aabc8989b225fa8d8b747c9e25637b1d1b8aa96922748d93989bac64c554e8125644c53cad1e0e71313941c4a90315bccad8e0fb2d8a764ddc5794e47d071512a1f65b41841abc7b64cfe3711)
(br 74
(k 8 5 12 0x11b26a5d29c18c8f1358dacc8aa2709b089b46d139ca442be564bcaf29d8e0939698e7f13518e9357a36261a634e069d8f8910fb95c2448a13358db0489903958c37f89f9848dc0c3dc5430d4a22b41578c95398e6a20626586ff0833eedb1b4d81f55f6322a7fde41ee2b6146c448a8cf8d94e2142d50a990b324ca54c8af46c17cf2c758eae84c2c4788aa254ad327231c6f4c94e0c319da6ff1079c92f1e616c752986421bc83a3c6987b85b1c42d8e1074198d1eaf2cd2349)
(k 8 5 12 0x1ff2b47427da626469a7dff1f037a374b4c88e94a81546721fc47d3ed32fd244d6364444089d75c760e1cc2456e398ff26c2b98d0b1b1f246c7320693150e6308f9a8adb038fa0c23a7fa5859992810c99a88acd65f1b192ff2391525f1b738a4c542148ef722a26c59d244e9662ce2b35419cf1b06141c0e3e1158da6df6a727e47d4e46ca1abc22a9c4e94e286af29cc34b13f14effa8ce4849f230459a9e6b153f94b23a4adf345145afbac50422b9e8e2ae837f873d263f1b1f276cfd6f13)))))))))))
(br 140
(br 123
(br 110
(br 127
(k 6 5 8 0xa514a12365b594f4b446cd63616c6f15a91206569b0a54e5358f96523b2d11a4d4a549d2e6e3a425a148d05d9ba963340a9c348899e8b52e8449750a4e4858f85d4889bd95354742366a289b4e29f)
(k 8 5 14 0xfe52acc14b03378a967a6c47602a70569bd3605f8ed7d4e504852ba85cd4316031d4f8a708d49a821c49128a7c4fc2c1c51b13a29cc5284886491a912bd2c528e301578a52bc3b53538b3ca08e228252d3e066f4d94f1b14e5c42168b4190892ab5222cc1968a9291d2ba6f89abca28ed1b64a9f38ae45053e13e5142d4a44ca7648cf53c67dbe6a0d291122631c4388d252a6c8595d99a7c528b7d0d3f030d2768635293e852d8406669f6993d12c7695c14552cf29c5295d8593542e8a8ea7e6e4cc1ce36839330d31b81a6cde8f05f23a7f0be855988d4cca0c9447cd421567450de42d253626f1f07faf93310b378ec054e81))
(br 70
(k 6 5 8 0x20522af2361bd8ead07117e96a710a89888d1489ce52f8e8c796c1c155a6c047fc74fa1229d5c9010eafd4d4e2cf)
(br 105
(k 8 5 10 0x2144265ead0e24289abfc6f54b0c4089137871103a2c456a9b08fc468a3850951440e225fa192f23c85316ee9f0a5cbc1130997d0d3e0a4d0e5e8f11e42c8597b1d5a7b1255c92f0891735d269bd3a24cad6383f8de42a749790337a3d37070d226a88ccd12488a90c57ea04a1a164d6d71107fa248f4089aaa461c0e23699b83da3c95a7c95cbc7084fcce235d29a5368b439284bdc24cd0b88a1447e223fd2f33b0d72a5)
(k 8 5 13 0xa5052c4e8e44ca7c1e8625b432c32fb996c529bc4088095d6613ab367cdc1f4539e5c21f497a3c9d29d0223c5999e2cd77a9a7499a9ce34b25619f33478e25343fd4e81136446024049ba18ff53a2414ee1a1853c456627d9e719a827d1f1126a6911e5388f29cfa8111d8094550d37889c64b030fa2056646c4054aff20238a3d3626c7d1c53e1023fc964753a143e9378e88099c25e474dcce7d2229f2228084742a6c4fa3a8f5286f06f4fa3e0e4743799c7fa6e7d07147a7d9ea918e8992f2363dc454e202aea9497a562269229497a3e022d4379ece2af12fa5903448819749ecbc40e026952a9e9a216a51131fc3fcf6962267d2bc6c42a056613c449bc3ed243291f3707d5488d99c8f52c044888f549c59ec9))))
(br 116
(br 129
(k 8 5 14 0x13da5a9c14f4544c4426ca78494ac12a660859c468a7128a304e21824c4c12ea9461aa4478e69f9b847852a3ede6d4cd4ee71824d82bcc54e8d0be112a71124dd430e31747d0a9f0ff47c86a9988a71091c4e69f6096616e2ce6e65045d3f3134a3c1a94e44a054a8312b4c428a3c8152888982ff1119ba3d6a3048d9ff3103dc44aa34ad41ff3134931288af906ff46ca8a26221fc8940a967a13681136711662353e234b5539a41a4714687154cc48d91e0aa6998a2253d02a59a871165a89339894454827ed6852d689a9d04528c329c6192e6a196c215353a0a068add095a3d3e39d4e11e9f10a40a9c4d91153888a3d3e7d2a24095320683456e87945c274d35f1115a89b37d3d661528f1174785b2a53a9f22e2a4ba5120420cfe5491e40c454b25)
(br 153
(k 8 5 13 0x5f23620dda20d02106a514aed9881d55a2d42069e5354adc9b6ea3ca2873907356094322e832a54aaf24a16c5148d54cdd6e3749b9831d528a2aa47390615d40db64260a966acf0a7679451459892540925908831ce819ab3c9789d8e8e752e6ac139837b050b0909d5b8578710e28f19e9da998e837693d5143893d515022d44490345a0a3dbb070e20ba83408ad1ba9b11d38936831252d54f373988f204ad1069b22e8d85723d06a7429072349b85bcdcde47452a0e6f22a0d5311)
(k 8 5 11 0x12511f9aa4a8341c92c246e8e61cea9969094bc85c1c6ed86968f10b8394f2430754885d3c85c7ce639d0742503450a5c5c21676ff5392520e854f8ad183351070946b1c5aa4a49492bb4515ba92d4e1614ec11828d0539b6a6dd02153eed09f9e86353a9426ce2dda9a0dfe0e29f0e2295ba6f0dd389458fa0c26ea996cae221363fd4f6d1532d612c114e26c8923612cf212598a54443fd4a14f5384b06d28525e27ca71b4a9a0dff3914e16ac123d3e23e5e2340a2c14f88352cde1611a60a7ca516a5bce2a77fd2c18653a150652853bfdba42c9bb9c8d67aa66b1b)))
(br 137
(br 87
(k 8 5 14 0x9141b1c908fd6090b29d721bb4714a42d6f0721260a0453892c1c56cc612b9a59010dd2aa5f398d93c3ca8e3ec790f68953896b245d112794983247dc468a2266a7b0661c4f6b524d8228a936e9cc42e2214788a3d4a1cf2d838a0c848dc05baa914b2795d1ccde31d1b23646cc748ad6771523c9bab9b294b296c9484516c6584928f2b9a5d7e820b6c718e419dc5bae6160e72b03dae51b9a93d1a27a8f14190ae44ecdec78389e94125673abd142b66a4aeaf1b739395542e6c73518e95d745cd7c8db9e5f15)
(k 8 5 13 0x909528307f10aa541bb46092f1068f3044848f7f9827f5288308541cc49ac548acbd52c318227539a9a5eb313d22a88cee8e739110c91c5cf15478a514b4922a4c5f68f978b52342e48d8aa0dfea710a838349cc3f50612d1a49a149bcbc1ccca4bd0ac12123f9f61f6890552ca5d0e28534a0c42a35fe97c554e2346f0fb7fb0430507a988f35a144892f648511cd1b155688bcbc7ea4a8524b150ba3f62e7f85d0baff8abed4ac7))
(br 144
(br 60
(k 8 5 11 0x16a7d16ea72b43056a3fd4a53b84a3a675d14e5a95a3fc29d82b5709cc2e53e172a759842ae4ada68b915e27d0a2e5f6a5236b31724cd3e31c9f42c1dc32524a2d5fe46d095391b15aff528b515aa5ae9251121747167ad4e62243d95a9bcc4418817d853c6dfea542bb4428cf574855288ba3cb94f896d2c8583852a144f847a0ca28a29550681539262054b4d81b744ae0624e164090329b0716e20d4f4726650e0e1baa7a384f97d851e2bc282835387167c0c5795d53541a1833e8f6515b4199c1c81c7d2f5c92f0fb4fcec27c59506a79dc0dff15)
(br 39
(br 82
(k 8 5 14 0xe70b6419c2324a28f2363b6a68122a2bcbe10ae12050689182928d31028376994b39334494947876cec47a0c45efe67ccd02dd2662dda622e8f41ae49294d46d5e4f4b0cd5159988322e8dabc8ba5a4e66b33b6c045c8449bc861cedd1c28124a9d28f370aa2dae666214892e46791f4dc2c5988167b9c175125ca7d070326615ee192873d1c9cd368a1ec6ed0c15e3dd2e4a1ddbb472de154b7a58dd3bd847085ba86b8dbdbb53479014e87d09f99c94b8b745bb4d730716a41c30e963b417eef3d3fd2452d86b969865214a5a36c310a3b5125ca7d06ff)
(br 127
(k 6 5 8 0x34cd6a91a683a74a5a36236834eb0c47ef60698aa3e76106ed1824d59efb8d883456069b18210b774187d1124ee2a83819374543066e7f17ba9c7da69f)
(br 64
(k 7 5 12 0x83945224b56e8b98aa3c195ba5cb3c5c8d38399ec308967a0e55c83818d070b276e7abd162aaf19e44a7492a2a3ec92c1eda33c80b763623da645432b3c4291521666dd5b81959f3506567c94b0c555e9b0fa608174e79aa0c1a4e2b52027daaa4d5ce656782aa0c73cec3197c1566a2d677016e8fb2967dd0440e8ae74be2aa7)
(br 92
(k 6 5 11 0x1525b34c7088929cc6830c6698e433ca923c5498c33ce29f41898a75a627cad1530b6ecd427c4f88fa5c1dbab70827d869808cf1f7550e2aac953a0d641e66fb3753e6f)
(k 8 5 11 0x51c216dd39d3f1709f6988306f4da26071f04db76062a5ce4252d19e4d5bb4b39cdc3ece2195121f72f4286b4c44d512e713744a0d3e1c4554ca891baaa92f375ce855384db74679bb01076a6b2f67bed531b22e26e9b4290720e6522add349073846eadc5b8ed4f91553a14e22d51726b0107d57a5f15133145b7d2d6f07548aacb46e95e1bab783d142893e750a72ba62236fb769ba851478385d0d6c3151a69b884bb65e3d8eab544a3c1cecf11f4bdc23853573b04a90e75985d6792524ab7839a4ca1835511eb50a70e784c0cb5a68fb2124fa0e63350a24c66a4cd1eed4489a90734db420ce7a994d7d88f5549abee5ae110627ccf7d88322efb47bb4e29d)))))
(br 46
(br 82
(k 7 5 10 0x50c1068f31e9b3510a214a6a74d229aa19a5532508592856cd5820a773c0d12e115229d120fa69b087d202699f6891a58e0418539a69afb4fced2f7fc540d2b58194d0ff03202a78d829a14495530728a215530310a2a4853488916b039ac051edd)
(br 84
(k 7 5 9 0x4d492c1c5aa4a2d5258db3c11b478de44bed9eed0894087d7392f1a5310af40e8e50e0f45478a713b80b4dff151ce33e161534fc0e6e40480a9caf8d834a9c4dc6939d4ecf4091b0cf99838cd53f032c2b7a2e45d3f0b28e2d69a0fb25a9855204a3a1741a2c1d1edd)
(k 8 5 13 0x5b9d5150b71262a890dd818dd57a4c23e0e3fcd21446e9157d9c55a23c10d067d4280da419ac0c11ee718e839e9f68528a20f3d20efb4789da0c3069afb7fc55129f11226a897f8c118238ab46e8dda28635aa04e62d456cc52524a4193e07d5aa048947b74a6a3653489418a6a056a0aa8f1fca2a25bb3d06952d06495357393544b3e063741f665989036ea3c1129f849313766626a9f81b9d0a20c2768381d147db1c10a9f15ac99d94b81bfe2aa70710b742a3dda1c68a22444b9c4d0ce29df669841a3e0731023df6713988981b3e6a41c5ba0633cb334994a688f769c64a9d)))
(br 82
(k 7 5 12 0x511c2224a2b73046394d2d51223c6d2255a23e97b4d721a6b911234b1c5715034add1e2748f4f8dd27c9241c6ec06720b55b93e5392849bfc859feb725e3fd6e8f6984fa0cdd8daa4809015c897c04ff8d841a3c809bc8fae43fd6e53c6c8611c209bcee8504f9a62e8d8657f925214dd34d7227c13a9f0df679dc044f91b3788541c7c21506ff1863f86f42c5c8703)
(k 8 5 12 0x41c9ab049acf4389358085741c289cd1eb710a39e06b30e608342b866292ae47f93733ce623cff4291f10747b7666215035990118c7f08dc06aa1c6066f21240482384e28f5aa6c5b8ff5c8b34e8cf0dd479356087123ccf5ac0c268fa1f56b154087688f5b9a46ea4d0aa70717f869add1e0dd53c0c1f48e1f4a315318b91a6ff49842b842a944979c41451e8937ab49aa2e1f5da988b54960e47c4c65e8f0d38fae46194b69bfe2a2e434a0e40d074d907a09bc5383498e367f13550606202a78b86983a3dba3fc3395c5cd248aa6a648936ec0d9ea909d9289d2a838a756a3741c4c14ea0c1a4e2b5398fb1dacf20226add41eaf33548a91c44e8e6c1112e719eb509383c940d337479722e6ae1a4de49b76061c483a3cb9276ff1077d8834bd733308941b1e2a9f)))))
(br 151
(br 60
(k 8 5 13 0x3f49bcb45793e8d16a9bb04969da2ce12a714e16b0976853a04b952c5c7f8ff266a57e838b3d4176d24314fd5c8928b3a9c269627c5c852ab53efd6985cb84cf172a599d747d853b15fa08b252b61218ab91f684a9e3603aabdf72d2d43fea74b44849a3755126c598814f4b7ed5476ad59e0ff32d543fd4eb5609cc224714f89f0d6a514a6963844a629f84870a0440c1cc1998fd0e253bb636851722bc8da9c69ae4d315)
(br 46
(k 8 5 12 0x13ed32ca2b66a2064a15f4d20f2547d2c3153e1a68f3058e1827d16a81579cc6093147a147d8c914ae12d6c215a9f69869a9429d1e609cd8f2d12539ec649460a958e224c518aa569bf43155e33d4e13e528ed54c1c38952cf0716787183d4d1e0e25aa7ca711e31483a3cd64b52541d3e14b2d19f2553d4c33df614ec184cd53a29442b4d8f33101448d65793518a38a9cca3f459a147ea944f54ec5648578449454f0914a11238aa55e1954efd738679661f6af53994808a9a49f45391ea4896bece1768a99a9c56b1b16a27e020e2b5538d346e562b5250e25294e56b258f15)
(k 8 5 13 0x5bc10747c26df532132b21211f63426164b4a90b93fdfaa5a5b0c29eaa52cc9528c5295fa2b460a7ce615a89192a542b1c5a9c27e8b97d889384b51721bd0afb1ce5c5522a4ce2d46f42c06d226c37885528fb76a3ca59250e2eda9a7434d0ac7838428a54f8e742e6a9d080a14dec760ccc3243aadf551dab5398a718e63428214dec199853b24a56285299c27d4aa916a14ec910ab536bb6564246296a3054a2d4a570cb45c8a916685b298a3054afda489f33c10b317da9c27df6e1182478892b473b04e62cc60a9d0b099ac6c7390b5c8a9698b908da59cea78d8b9192768a784c6e564cc989a4ad14e56b241f4e25687153a358f15)))
(br 158
(br 60
(br 129
(k 8 5 11 0x5ca6e1827d1d8692046f304d6c316a708893791b2367b3facc88a6e1027f92972b70b9a088d8888d4891b59ab48f842cc4e10cf8d9458eace964948dc441a5fe850c6a09c25d0fe1759eb34194f4cc47cec33c8b1b739110d292a66dd093b8b166ea714f8b91b8fa6e22a7d2b499911b7a3c222ad23d4b6ebfc444f61a49993cb6b9a182795429622ad236c1358570ae851fe8b96c5c90a1fcb6431121cd11b8975069f)
(k 8 5 12 0x3862e5a96d2d13e5391b76bec83a6e506922b54d8bc248d91b2625d4f89156bfc45c4fb4e122b5413ec23ef31199d747d8454dd8e4c467cde120dd5a8b58bc4488bee6616ead222445ba6087fa12b5a6a9c2a96a9f19e51df67fd26367318258dda7d8105864088963a942e8b7419f6a713726e833eea69f88898a7c4f91798cce1211e7f91f3fd09a6a9c222ff41a94225069f2cc20613498da1451c4fbfc7fa06e213348c1c7dc6e8315))
(br 129
(k 8 5 11 0x11e8910ab906f73acc2260246e22245669b1ba46893608852744690b3505d21506ff3488319e4ddba15e8223ccf1fdce5d1376eb1502a703fcfaa7318912ccde1bcff49ab46791233c37a6c9888380d94d252c4468ab31ba20d4ec58e93745434912204ce514ba1bd0add20240982b56186f0c399dac4ea6226e8f15180a75122150260cec92c6dcea5122448dd14a6922e91226de2346ea255a13b012444e8dd24a24ba2d44ea95829f)
(k 8 5 11 0x15325a295874b0fe11152cb5ff3709b1f0e1a5a6e0ad10a56a35ff159db1c0b75285ba950b170b956881202fb42d3cde0dd80adc23aa580d2c2029ba7bec1a56e738c718711a7c1d1e060a9d6b6b0814d9861bc8142a944ec1e3e40463c4462862a45016e982730d21cea54482253b075b88d2255a4f0c7a08c79ac553f331da14e5bd0620e027fce49e47c73a6c1ce9d47adc408e74db3c2459e60a7ce6106571071f0ae7d91110d06ff15a296228098e275666f428e126f41276a08a6a8315a7c0427ca5a7bec6eaca112834f8cf46bfe9227c33e822144f90583371419b883182a72350b1114efb1ba27d062754e454cf46bfe6b1b)))
(br 127
(k 7 5 11 0xfe831497da2481a2ab9172a296a8a93483a2a7d04296aa2cdc34cac8acc606dd0a4c6c5cc0e56194215c2b904fa1606dd988a493e5a1bb039ba94a68a5488e22158e1031fe6ec10de3f9c53ead25a46d3b19e46ea72b608aaa8f0311228b036ea14b8c56622d5451b4b2bf66e1cc5a85f42841cee2a9f24c288a62fa34e2a7)
(k 8 5 13 0x7ebec3f6aa2464b030e234d0a2161224ca510b6f516071d03f56e85959314949381d044554192862428a3cb95b94b65998929269f1721071b3fa96070b12d858539c419efb96c6c3751e12c96dcd5f0ba9853a3ccf172fd15a598af5c94f09958b92cc408989fdba5ca944691e1cc7107199a0d9ea781d1c49471998479d6921bcb78a9261bcb731c2de8251cb748a3d5a2072516e62ccc3793167ae4c75284f2a6b731c456629294124a2462b0b22a449267199ae53f0718e14f4142a12204b31515ca830392949574fd0c16ed14539ba3054b1d9989f28e5ba44e115a29d126e89f216af31d827396c5c5b831502b72154a29e8e8b5b8ccd3e27dda2cc67a62a724a98a7e1208d07360da6cb4f10a52a621cca560a7ccf7e82342ba2f4f3f8a7478a54fb744f82962f4fb2bf60737))))))))
(br 110
(br 138
(br 127
(k 7 5 11 0x1a69f05f2453f0708d538358fe9f3255b312660515b8b739a355a0c28d0811a51ac95394b2624fdf64048fa5cd53e0854743f9f711a18aa8ff1169a7caf8b7889111032acc4fea73ccf4448d23886113188a355a26c3ed366927a0f31156a354e952962c298d7c586bb719f94b5698713)
(br 92
(k 8 5 11 0x27e932044291a14169abeb75688d11a2dcd53f11081ac827ce35951c76d9e6247456cc44f89f0f6af0d6ebaf88314e4fe3a4fd7d6e69c467a7910a27f070d29aabd5228e630c6475387d2a42088f9d513350de2775d586222dc8fcd47d99e8fd0eb2714f88f4cc9a9354f93581c7c9589aa7df73f3588eadc8ea4ca713f09331d0c9584f8384998e8759154e29f3cc8447a3e23e7e11f4b1bd5a474908c449bed5f13)
(br 141
(k 6 5 9 0x42d31131538835b90126c2048f53b145985acfd364748d53cd4d73d2221e59211f115789127f571630e7319ec0c246925268a52e62fb9a8b385a542cca0ade0313)
(k 8 5 15 0x1f7211f71728f1324248616d314e42e8e2172112185cc68703226404969c473c8438a43038b92d4c6174b1022044da457f2d881a245ba9cad1073895940aa442d59b794b14ee7af9ac7d9179893e42314a715a911ce714a8e718b033ec83c5c45c9e61c444451256c2cf3331334f89f8095913f11838c38984f85ce6a3ca7e073db583bd6461d1c89d06962a490a6c123114d67a2a43ec453590a7df73f1319e9312b33523f414a94347d2b909130d392a6aa1c5c9aa2629e2e837d84db3c568fb90a7e161bc4e49a8908ea9255568fa2a47dcfd0a27e45e7b0713eaabed1229c7d8fb4fe2689a08b8a26a91712a90a7998944174de27a6326c3167a9f2d85d64a169120e4755e1f4854d883c853e44c2be264fe0f2115e4dcc6e271478678cf8388d89adc47535909477da9c83833c828590a6d0345))))
(br 144
(br 84
(k 8 5 13 0x2172b13ea18af56c5c4fa071f0fe3ee7e6796114b03928b7748b5474538714dcd60226d1f0a213701a99f69f33ce737057c5df647e16137030e767c2dd228f2d2aa52d34529370b2e652c76031b0632173114e5d2163dd5aed14a76ba50a3b442a6b1d22645e6e51ddaa544852935328a5215361555b852e9b3352d4e0e6909a107074282ea951221808af15f6115e7723681a6c318de51d432ec1c808ee40d3616b431be0f8b06f35885d768a287331dcae9966a4dc8ec056a267372273f7d8534bab506fae93f7dd160f7138a3c9a833d2685a0ae4898f714a7f858a091f9f9559985c99f3385adc928fe8fa9c6791e4ce065053f4ce0e9b74889dc41bea61bcb72171752d3485a6e27eb523f3311e47edaa726685a6ea7350e63a45ad26a64d87f53c760281)
(br 92
(k 7 5 11 0x4fa4c24d3e29c9f8f8e335081a094ab711e3dca68f7a1a054a24a9323aa506d56cd53f0b0b7398854481e4e6af4991f23f5511c4dc8e8e811eae8985a1467c0c3586f16e2144ce54a20433a24959d65051d8dadd4e4fd252661be728583c9cc36c2c14d432293f2b4da71928c45748e1cc753891f40d4a1bc7544cd53f11)
(br 64
(k 7 5 11 0x19c832f642e0e8f17781a242f84199d9e11cf723b033facc998a4a3eba2255d404c223d0ab723e23f6f8d91f2bef7809370cf33c6e0619f2b3ac67a3e8ec6c8f9d65cd1d8dc056e22e8d9848e8552951d30c047383731a3b033fa9c26707bd90b7b873b3c2aa9c4fc6b6785546c83cfc9e41ccfaeadcc216ecf398710e27f23e0615cb99f64f1017bd1d0a9b)
(br 71
(k 8 5 15 0x13673216a5136850fe20e7f9e9250f79aba56346d37818a70e73d42cd34a84dba427df64f16341d6e4dc27bec278ed3701429a42be8a22f73083ccd6ee7088ade373720ed35289b135a9c049bc456a4f53342c32be48b95a539fc4fa02d3a58f72dc7ba6e9ca6c5395f4506e578b7569d45b888cdd36b53989f0e71f25d28850e673d80adc2484909e511ba6d0a50c53987370a79bc6c27e030b0a550d4e7f07bcdd3ed31d220e6bb1a6e06891114f8a707b53c0cfe5149f42c2abe41d4b599d741dc47696532233d8b91b9b9cc8e91b28a156e1cc85888cde069f699e473a861b5451d435a143aabc3ea3a40cea37ad5360eb1121413d0a892867b911998f79fc1d3e71)
(k 8 5 12 0xfef71451cf350927f59a543e48bc756645d5d1013f96652d4544ce4a1a9612c899c9856ea520610acf5b85d2dc8198cfea7099a9467a1539888ad1eea514a2b9fe069b1a62bdf247c1c53ef98187d96e1c55a3e52aaf8989b0ad136b5136833887dab4f29f85833d6ea70f9819ee4459e9b16e88888cacf24ac88a6d0a444889c481925889e55a9f9b9cc1ce7157911608444f2b38590323f0b21699adc818cf8591f273115b9954a09239cf70326e2963e33e0639c8ec44ff3526e4759e1fca58f89ca0c67c7602b753815d2b472025062337202af1ce3ece223a80cdd6e4052a26e894e54a0fbaac450142b3c95a6e7d8b53ec5a94b1d80cfd371b)))))
(br 136
(br 137
(k 6 5 9 0x5a8ff4ac7fa4e7231426aff23d4ac3b7cfc5296616e8516e57ce572eb0fe11ec5528529fd66283393ed5e47442bb447c4de7f574cd056f1b)
(br 116
(k 8 5 12 0x24a27e3e42ae49f93d7f82b44c95aff30cfedf2d15a1343889b7fad5061361554e8126aff1357fd74c22e45c91e2355f1716aff15e4193626aad26e9a6f0a7928a75acdce614ac329c57d069b42ccc42eaa1bc9ba9e6a1368fa2e4f66a8314f37398a742c9f8ff41a6d0b1b131a18a50b94fdae6a052d3e17312a33d1fe9f8ab9ce622cc2ba9e6f358d837a941bce2294feb315f7fa6c1f5317f93f2de7b5ca7e561bc389368f14e42c714fae4858a513e752ecde4b03)
(br 74
(k 7 5 11 0xc50f257a3499a7e29dff2b0e6429535be720e25511e4e55ec542e9a0b63993f9bdbd399ac6c3166641e5a30c818734fe5a9b7f8568a5618c596ccc2da62cce565beab039bd641bc8d067cad376d9989ccae0612bb6a6cc540ce62150318b2d4786189f431860e6b6cb49b90ac34d8a746ccc29c9bb0e57037f82be8e2a6fb7f98ca527e2a8b6cdc2ae04e61cc7f8cf44dd6073511e18c8d5388f57b16373d)
(br 60
(k 7 5 11 0x23572850c23fc7f984759cd6f2d0e67f92b23ab514a6116a2e6562e464ced0685af842d466e089529844787ca951223d864fa15a62e51b330fe23aa510614a41a26e62266e850994192d9b9cd6f1b2564ac4fcdd4e23c95bfe864c453ae51a112a51124787f41a7da703)
(k 8 5 12 0x12b0e62d423ca9bfd12a59ccdc478b5a95fe1fea51fe61afcfc8b842c7c2350b3f5cbac69847b4c2f91e62cdd4a2d4c518a8d538812726f0e62167e83a3c1ce6a214afce54aff4d88ba3c399ff2d1724e5fe272b93791f5f04e54aff95cdd6e57c3151a4493c488c5469cd3f332be179331733153f3f13f17478892b46291a9f1a6999739fc5d724ac575375f7f9634ec2ccde29cfe7f93f2b9bc0c295064b442ad6a222e7f6293910455166912b8cf0e7350e653c0c2dd1f170ce18c5cadedf1fa09415cc3f88b378e8ff2822671d4cadc7d8c59ca9d1b1b)))))
(br 128
(br 141
(k 8 5 11 0x2967e9b1527f94a42d2b4f13f9d93fa0ce44da62859032245494e29f476294def4d1ee8989b18aa72dce620c7b9b672315473fe962dc3791f5b9cc7ba9d5242c54ba45794ef7a4cb426d525554940898aa5fe528b353c4dc0c5a95e7f8a74dd03497b8ff2833f89c74a6839a6452a256a0a567dcc7fbed0a0ff39ad48ea94b98cf8e8c9a0a145a94e7f236a255d534cc528734794167cdc9b933b6c5c478cf14b17b991d9bcfc9fc4d6f3d)
(k 8 5 12 0x19453bfc5392d9b935106a92948d29ea714ac37fba45989aa764fa266e1fd352349f7fbdc23e6211b4b0968f9a89bcd67a4c44794e57a543b9d252dff3526a5055f4dc7c93e2167e6b5b89527da73d99c5c1034d818a7102a508942861214b621716ff4de664dc9b832a64a97fcb447a6e0ca5283ba9552b7135a788344a9c4195f9a88953e7e9b7fccdd21c4d320e6f5243f9668126a1133d296a727e9b99bfca5874cd54e54ca5ad7353984d9bca534df253c42a7e9b62cddef1d0549fc26ea98ea067e2cdee15d9fadc731ee3ecb79fa3c1273b5bbfe5b13))
(br 124
(k 7 5 11 0x3dd515044769689cc43de1658457a542bcb734e633d8b9258982de7a256873309f9289f96c2c8f89f2833d92c0c24e16f744e6e730d32a5223dce218b312b483a7c488daf78589f4b43f8e295042ade6248cf62e0df0316e7b9c63a1534b476268f)
(k 8 5 11 0x5bc1c8385693f0b41e96790b95488f27c9d9b616f713fa594b56891236ad25a42883a7e7d57aa68246c57bdc52def3fa8c4ca08a72d4a19fc5c93753aa49b23ea1937310b913f9ac6c87518194d1f4b92a69a9b48d8a927d722dd1e368a2a374f4dcc452c4083ea7d7303a182e9ee9f26ce74185ba454cb3a08a90de8f16f26e8a7ba060e0868111f9ad044d89ad4c27ce745a0bdc4d96e4788f4de633309b479374c59e2a48f408a7d4d4b1b85895d2d7b14ef713d26def4915a4d8a78d842a6c9ba9e66c115225a9b152712973d8d8a593c7912ba59d454cdc4d84daa6ca7199cc5ff1d))))))
(br 125
(br 138
(br 92
(k 7 5 10 0xa7389ff591030913e34c53b164b4125634ced7fcc4888f25048d5690b23434a3d5e951419f95a1ff4914a57cfe621c463a7f410711cd6156a366b131a67f84f41c890d641d061a6ad27856820449b6229f093163b0c455f0b34cf321)
(br 74
(k 7 5 12 0x53e669b11a2e8e2af05d57a0c28253e16911c55e8f1fa27b356786f14acf4d9551414feb24962e792228d0e2c511b3557c6c4195e3f4aaab4de1bc85a94a7648a718238abd1ac715a15a614d84da941c5122d536a73485713d8887198ab456a9d1aff)
(k 8 5 12 0x479c68620440a3e1620492c6d8aaf024ce2d37f95a34c839c48b9daad92a7c568ad468479ff313892b62a9c56847c9444a0da61231b20417502a7628ff1fe690fa56a345286f4d94e106892448d4fb14529250b59993d36d314a4f89f628a50c79988d9fa7e022026919ec953cd4d73d1111bd1229cad3c91122e80d656a103071035734ca189b40cfc8389f698819f84fb4c2bcfcfa2bc8144a0e8a4944495b4120256b245294e283354f9ad8e136a72b44c5014ed3609b98a7b33539a45a8932f64f549bbccda64f4b59aa7dff2110b5169642eae24e7e15b451fe9ac6d4e13111b357fa9c314dea50aa98d1e4689137ab58f13)))
(br 144
(br 154
(k 7 5 11 0x13f0b2aa29e7a890959e8511c55a22eb52aa3867b4b449cc4487192844a6d921133d5a901aaa143d93a34d52a58429854b84885d2c448991a689a5c24a244eaa23654a9c63c5c45d8f5f2364254f2f22e2b4a5a249eaf64cc44f85aa25362e6962e45aa255231ca913e93a1cfc4dcb91133d8889b14e4dcf4b98484dcfe02cf)
(br 146
(k 8 5 14 0x2bc579c2790f2852a44f8a98bc44286710934fb4e2e15ae134e5e31c97b849b52d3453a126044fa14a6c255a11b80a9537312264d8c71c254abc13ead13ed363856b841351ea957d2c0e2ad63d0e2e2550b34c295c2548c90c94dc266642da68f0e21cd3642da69d9789ea871131c2a51e4cc934fb4e6ef909d06f578b94fc46664cd0b2169fa584dabcb913e295a6c73088f27c4fb1d0a2946513e9d2671154c1c3296a44427537072795541d722229b42d2a4bc404e2810e2b957a36cf09f7099e0daad23640a6c36a9240972e10b934c4fb84db4b3084fab48db841853120612204a580832b84b527e229b42840a228f126af0b9888d649a7c2e622cf07cc45014d8479f4b94f8e5533f)
(k 8 5 12 0x15ae115570d6470bfc136ff808af2229b4a8791fe7156d7422536698cf3863633c56a033f222a50a54fd74528a54fb4c295121c4a756b85fe610e11c2af222b529aaacc5123fc24d127513667ad60244495c2cd31097fa229b4a931216536df452aa2549bd55831122e6389b9bbe55a73107137aabe55a4c4f909b4c912cf04f97686a580aa463a2631e163fc27e2ed314ae115e0b544bfe9a11eaf9f88567a567a13f3db242bcca3c8e145e9a226e19fcf55a11342e8b4b0ca70a1414b5d8ba2644e1614b5d09f3891b53a2685b2ab41e469a264be175d1361e54e85b2a5662ed)))
(br 146
(br 159
(k 7 5 10 0x33c67a7c4457218b3d4090922233ea73d19e954d9090f3114fd741ed8e295362553326c80a2224c5d369c45c8958db855e31d2f16f4f58e5c9e53e6103f54a5f6385ac245aa033d1f267a55361f47095a24ce2794fa142b53e51c4fa74ed83a26a9)
(k 8 5 14 0xad13ea3be467a54808a55141c6c29d7ccbc13f4b9883cae5c21524ecbc3ca44389a64acc4e17cc1c4f99e7c879838af2950b10a2b53d0f34739be52b1125e15ee115b0b0af34e7b117c93342d9e404444d34f89b5790b679ccc23850122e41cd327834d5b4763c46ba0ad57b8507282255418387956c2c528d34a885a0e9f38bb4b0c06963e50734c7c8f98b8ed839751354cb44f8cf4a8d30ce57a94cf979010c7a4dde2e18f3189bf45c96a3e4cf2789d39ccf09f7c99e61b7870be47c8b547a6ccf0ad3ca7d0a26cb90f9979cd5e2d424c988fa8f97a7da6131328dead0c57ccdc3d95e4f9858e19ea718a41cb5978ad24cf29f1260937c9f498ab65ed30f92b65e41d8a2b423e5ef926649c1dc2afa5c248492a45e6227caf22f3111e57a9d4a4d40cb477ea559f1b))
(br 141
(k 8 5 12 0x4c52d27f3526a33c67cd68e19e3dcd50a55462cb6de9515e4f9820955793ec59f870a544687b192cf4acd44fb145a8e14a98b6f398950a21ed2a14e9b44cd44fb150b3d07b5793e112830d68d12a448224a225592a7988b9679cc6794e316b34b9ac244ad4e14aad968cf988b925b552124d573490ce26a7314e852b279a8cc65e23ca4a9c54abe2633c41a14678cf468a71bcacb3d0b330cfa091a4b555a5d1d2afd09f2934b08d29b334ac44226aa1954a504af29e2652c88a352b317e9131826798433e8e385ff4b19e89aa45395e33ca5308e14bd41a58a7b3d1354d265b01)
(k 8 5 14 0x2942eb867a8914aad11e69a5452e9a9f94b27f014a8a714aad0a727b149faa65afd09fa7d8a09f62cdc7fa9e661bc4067e29c9f52bfc3fe5633d1e7314e29d4a5ad765a15a27c4cd12a770cb4f22bc216c73c8ca5abb467a7b3515e55e6b090abb1cde57bf49fc5c999fa1cd8a0a54fd36ff19e3166e7305f7f852985375d9ecb52b1115e09fd758e2969fa355f319a88f2bc9fcbc42d4702ba250b3f6393f1267327ea957cc5fa2167ea229893f47abc2bc38ab6ba202ff60b1e5b13)))))
(br 105
(br 138
(br 92
(k 6 5 9 0xc3448b749507a0c8447e824686f3c8379e5419090b1441be8246a558ead2228e8e19788f11f314a86396f312891122412c6f9ea147f8448d73114b35cfc9e37adcf2a5)
(k 8 5 14 0x4044da0415552569070e280d656b210899e8b7569e49512a27ce24944da637f1a92524b2b9ecbc568934f94f858714f65e29e079a1ab53f1718b2f98860a544dcbc90885ab4f29f95861c849082b4f3119ea7c9e888ad6429b06f4da563e24a7125424aa924aad9092a7710b27f0792c441112233356a7cf244cf51e0d6a514ac540d144051220f3d0513ec949ca9a858c196992955291118447a9e1864a6b0fe448a09bc378be8d30a5428860c2430cc52a3556b1c5293e23c8527e922ab21243492422668ec869307568a914b9087936a7c5494a10a794fa0c4f86d90d2452c6d9092f24297954e2ad98830e7aa52aa46ab44ee5e3051a305871f2964d51a1e461cf54b314a84499227ab54f94757d3b4dc8446a5602ff))
(br 146
(br 92
(k 6 5 9 0x13113130c244c4e7111d60ea8f3c88f90adc30deea086f1d75523e3de3b3f328eb3dca225449cfdfa9d1ee75aa4184988e18b9e5fa27ef78889891fb4bf47b92695c4686a5)
(br 131
(k 7 5 9 0x849748ec4444657031229095588a94978a92a69793e421a5112066f7ba6c5684455a799e854d84a58ad1c5533f90adc4a89b2dce2474a90909c4de9b10b90ade029d11e097994793ebe511ae848cbc54c7bcfeba27ef742c455ac7)
(br 159
(k 7 5 8 0x54adc38a869d1213e8934fb1c4dca8d0c9297bf49b85b697218b85489f7ba763f011f280a5640426e02f72553a4f4a0a8af747c0ca2a5a4aebe28b5fae84fc0c95cdcf223e42056a7d0ac70714f90a54856a769f81a3def11)
(k 8 5 11 0x8892f0c529c2d1e4454f4f4fa9f1113c8a1c451e45d0b2158ead13a1c47913e4862ec75682b6429f25e0f2ad4fc24f626c80a74ad0ad7e8ad84cbc568ad4451e7936cc409f97cc61245ca1c7e222431f0ff092de6e254486164849f8fc053aeb0fe1c43c9951e06932c853a1170724d4e9bc81a221ee65379375ba3d521224dbdc44488d05eec513348899cde4242c50ce711202857b8e1444f27d09b09b7bda46a1e4a7b1cc24dc4dbde22714fbe403cc84fac703fb1e424a995f225e12f63984ca196d2fd0c77092f62be61626295047a56621528f11e9590be6061037bd0c16999d747ba155ac72062a4f99092d2066d7ba3e22a5))))
(br 128
(k 8 5 13 0x2d49f89fccd3b1726e5a93610b33173034ec744c89aa243eccd3e11e2d5fe8941d5231c4daa70327a26e9f3b1524d84d93e55716859e8f9a7ccc7588f27a9f7c9ff378e8a913f9a86f7589fcd438a356a9b0eb4d8853fd129f8fbdc9a96a25ab511a96a6e3e9513a4f87d1ff075a884a247f93f4fad6961ff071fe1f2652d66689548a9152574549ac5210b5b8b727a64cb551362a67e2dc54cfcff83ad63a22e9d0a93b896a7d1212d36752543253a4c92a2ba23d3ab72a4cb310894f89f8fbac1d6a98f84fad62e16b3960cfe6b21)
(br 152
(k 7 5 11 0x30be488b1430ab4398ff5298a832124ad0311b3f47428a9622b910b7ea1213f0913f1f2ecbc424ed4f840ccafd0fd63b14184c58ea22b9528215db094449b93785a5e88c755a79085bb41da4f38a74a9328990c785bb54a08fa6a7385bb432912194f23266b09569354257321047a6aad8484786197c2dda29426a6184b1e2e42c40d4a4dbf63e95)
(k 8 5 14 0x5ac244f830a95f31704cad43f8853251ea50853ca7e6f1128a1ccba294f74fd8e24288b1ce24bc7b852bb6430b18e1e5d709a4897a3afd0fe1fc3aa7d830906540cfe215034784fa94f290c466ead13952a1227df22928109f7c9c63a11ea588b143f83793952bf58e13923d4aed40c3ad5b0990a540959ca9418b5152c75fa8483ae6a1954b3d06f529e622b90b988852c5c9516e31d5a2b456d2e430907fb0e724e50618e71568f762c465a1c4609c34906b638e2c510b294f210a9d29497b0deeb98ec1c6089d2dd7214956c2dda14960a7c4e54ac515152ae4f713952936957e89f052a05da832ee3de77370e62aaff389210734fbde6ead0c3388a0cee6ec51ee0893ca154a295215bae6231f)))))
(br 115
(br 116
(k 8 5 12 0x4e9332769ab725e4e8a72dc5bcfe3e89c044d84eccd135bc242354e2dc4d9fd092aa96c067e40480cce6e484b7adc90cfc5bc248986595a670ba288113752c2e371d080cf49e1949590e06424516562ce13035b89d237090fe95a9f034d881d3ca7c0541166b72728188547881a6e422bc2651f0313721aea9433e828185c942067e23e6655c989378e89b92c6c49492cad5f3385889881a2d2c599033f0cf92a8b330f627c46a9d9e26e8d9f88911aad08d569129f11aa7a5c6e1208da6cdc42cba16c4f94f3108d2b4894f93153cde3709029d6a899e9172aa9f98c84858b34d89b5387b262b34a898a3d1b2d54a1373f40c960735)
(br 128
(br 155
(k 7 5 10 0x5acd49f8f946c5c26d672f1d61d681a6c54a4a5daf8eb2cb25a88aaa7d3f044a7566207534d86d4f51f53bae6b210a77596626e164d43f666a72ce2e16a7ecfc7ecce3e40ccf0b3206a77594b9fcd642952165b896cd49c8a68d1020d233141474667d329fd4f13)
(br 78
(k 8 5 12 0x10718aa504fa7a9c409373f09b42bac9a836a9ceb8f8539c464b164a5d25e41e7e13fb6c7c4749f559692f10375d8499a7e4f1392a49cb067e1ddd71f9a83896e6516f072069fa6e4b2110b14f170a799a7e4cc26dd721aec7e6a554399231f9683acca692444d9230992a5407f2dccb5d25f099aa5b130b5ae94d14af98e8f99095326a4694d27ca73fd2e2e23a5f643031372f12f42c4dd64748ea3490ade66166b71367f1c29a88d41a7c4d835a253e242b71069f20d4c27e2e2dc9b92d867f3d)
(k 7 5 10 0x27e4fe3f2125f1322efd19e2d50726efa2947eacc37a6ca797c944be2619ec919eb392cf48590b2de0e3f62e4f42956f07908529075aa5414aa74ac5c8390726efa535479ac86064548aa544a92d4f6274b053a564a2769a9949dad643031f24bc5bbe45bc0e0e4d53d8b8893e45bd6e2dca996c1e4229c5ba9490aa44856e485521f4e2b58accec28f)))
(br 137
(k 7 5 10 0x4c415ac953c548588a9ad6e4749d1458e93a112a2cd440a2b5f849fd4eeb0e26291e52c315022051b458587d2545492b1507d9293d0519ed7e2a8f7c875d1d0b57c3e56e42e634b26241d1f2d0892b56e23617151821831b9e80cac12d9755a2634b115254ff1b44cd612af)
(br 146
(br 74
(k 7 5 9 0x3844293b0714e274909bd370313340d4e1c55e206a72569eabc5393d70a17614790b8dc548b8af0a738a3e2a07132b3e362441c59e3f8a53ca9c48a7eb31cbf42ce169a8b30fe9b649071329b0694184cabd36411f29a986621670b15a9b08f57967314893f15e29cd659d2dc309)
(k 8 5 14 0x40d1522a610c962a128113e3e54a26d0940b847c840b0d4a5783f98453e6303538f913e910a58db84fa27e3fcc47ca2a12c9f1fa22a535b946624548acac8aabd228f2165793f22b2b5b89111e5793e410af32cc6ee424fd2633753c6d5a2b2a8994216568f1f257835cad3e7307b7ea9ce2115476823e4fab72827cb148d840a958ae19e9e452dc24fdfa266f9838c54cc4d95e2bd1e1c49fd0503458a853b844cd1ead84cbc2dc694788f7c895c55093854e11ea50f213c7947add3e27d3626d0313681206136b5b0a3c8394e4d851606b74c819606b74ebe4e321))
(br 74
(k 7 5 10 0x45c4ea2f2d1362172116b4de2e296af15e47acaa78dcd66309067a16664b53395852e93358b899d763efd09b47d2b539170e25acad5e16aaf13d57c1c6494115ee115b173c8a738cc45794e2b4a73c8a48e19eabe0e29c6714f0304b3c96a2d696af95d851e3f429279acc7c42d5e09ec9539550f2a7399332132f47cc63715)
(k 8 5 12 0x4548a91583d248d85bbf63a292a78aa0ec52d6858898487142c85cde3a27e29ecf1b11ba48ad33d4e8f8acc445d1d7c8a0c6c8dc7dfa8491f23e2a29c47c540c2a58ea2a29d1b8fbf48e8af38c1d8a424579cc456968f2820a2a710a8aab6131b98cbc13ac513b3518a8114e7981814f4581c74448ad4684ea95c215ee107981cc58b177c91d11e29c64ab637318492b25618b334196c3248f20e816295b4514e262a781c6e2b3d20e40c9ba143853a41d0347a95f2136b584a2a4253521229e2b6121684c6c8e93584cde6321))))))
(br 90
(br 128
(br 155
(k 7 5 11 0x2b34b47cf7242cf0cf8fbac8ba3e26d1a10638a7cbf3f1d63dd1e4467e42c9f93f88ce4a8a4213f3fa1aa54a13589d2e132d11f758f746d9e23e25f4f85bac3ad522a5364fcfcfa42d2f04dcbdd69f8b742d9e9914e3ea061222f5109f7bd0c40a9d4b2526a46c9fdce4253c5288f67aa5ee2042ddd66527e29cb775cf6271d)
(br 165
(k 8 5 12 0x9fd0433e5f2113d7090720ecf54c9470889548e127c67cbce3151824693d1179ea7e7e4fd21968719281c5673f0df078e921496c29d03695538c74fe1c49fa0e52a0d3e1c438a2507378599bc7f085a0e4acf4091d4fc90a3a97a16cf06f548e22963b0747d4c9f87ba7ea9678f74fca61c33f2169fb3e9e33ce115e0a944d259e7d9684694e2a19ea719e292cf7bd3c29d5285a263a27e8d16629502e19ec6c899139093d8e8cf9a8a98a839aa474932831f42988acce0e714f87f33c67cd4b4c7499c554eff)
(k 8 5 12 0x9f87bc0d3b1f0f72127e979033852b2514a485ff1512f9f92f4e847953211ef1fa993313b032063d8a997cfe4a2362b5f19e30d123dd5245c8fbdc75c4d4e33c9fc9424895378812241135999decb71523a27f251ef1d81d4d1e40c46cfc8fbac3aeb32516e40d131d4e84d94eb329ea9b3d3f11253d57218b32a467c0dee89c744fe2627f135b889aa5c3158dd04549110e28345488a82a9838f716f3f898a922a2a67f5f978f71073fa991d23a991130def78e913709c48e91d8f91d759cc8f8b789ce53a1bccf28e97ce467aa4474cf4e474a2675a0ce644e2a4547bb3d534919e22553218d812a9b379cc83aa51527233d52418cf2a6431b19ef72423a4a6899132868aa6ebe485131d36b41cfdff2d)))
(br 116
(k 8 5 12 0x54d049f93d5349ecfe96ff04747ea628a89a26970b15209ea3e9654ade0e41c44d6f4b09b609cc9fa0ea97fcb48f829d12ff9e88f0b789a7aff9fcd49b82175347d2e2623444d3744a9c53bb63627e8527f370fe13b43a68b79fd2c1f453a256e39cb49e93707f4ccf44da167f35908ff11253adc89913a59cc9f88d9b8834dc9bc4ce64ac8dcde0611b4acfc53c4e973560c242de165349b10aa6a073d908b31353acb31524c97606136eb26e1d745b494e1651a0c944cceb8f8819fc8915240cf73f2670747854cfc29e3e4fe13358d87d22e999d67326629cfa4cc30e26389f60ea99692b2641c53e850fa4b54e1034cb0e7e8911b07d95aa53e0caa906554d0c12d13356183f9035b9948f85a9461a1626a7f14b0b81ace6f11)
(br 146
(k 8 5 11 0x2171b0a72a60627cb0aa51f2127a30ccf2dec220e67aa6828109f348b326d9233d030913e3993d8a9072133fa988ad04548fe1ef3d4fd2e36e112d2a51e1074fa3c3ae26a915281418cf5845488ea7cf28f15281af92b0f33f40c4f9669fc8458481818cf54bde6f1110b478b38487b0f70b2061d69b2130b20a66222148489a7b0afa59a5c2950e112bacc0c41d0b20e27d2fb0b3e97451c31b8a8992669fd7d131d627e2a60f210a99fc4c54bdd1f2d19e8592b19e9f908a77bcde2271)
(k 8 5 12 0x14e1331326e26457a59056e4dbfc274d61349ba48b7296f7538428d69b0f2b71ef359b84ca0c41adc41a6e0e29c539fc9b81a67e4fa593f29d0ab789c2408589a3e421415b9e49792f9a9ff13539411ad3715153476823fe0e22a23d7c46d5f2b841c6e831f538a72867f25a2168246e3ab7898216ee6b2735129a9f91f40d3f2b909a093f8eadc359139f8a77b913474e681cd66f1127e1366933dfe07f59b2444ce60af39a97139ab0483982e184884c6c4789b7fc844791b608af1ec670ceff34b862a385350994d51f4122ab9cb489884a247ba9dfe2bd1f5f27e5998246846c266b378890b1c24d457c4c9ba271b60c2444e16216714790b8dc569295))))
(br 146
(br 165
(k 8 5 12 0x28250636ad047905133e8289e46f2624ce43375693af91154a87f07f30c04fa1c42f81ca3df20e62b0b13252bf55ac70309fe9e3f5099f8714089914a42d2a7f1be36b3027c266252880cf5178a91514a1a5158b92c7b3f8a5276a0c5432a8240cf67fa7863909a989e3397a9c8aa1627ee18485b9f4548b784ab442df28488dc2459c2c7c8a9979439f8cd5a5d908c518b1516e2dcfa07b97a3d1b62c247c8ad5987d166ad84c2cf24548a88db167f0918a388faf989abc5390bb385bc6c526172f3e9153888ac0d0122a7142d2acf)
(br 155
(k 7 5 10 0x23646d37012030910388a020b381c45011c90b3acb384d9c9f98a1f26119e7c9cca98f351848c515f31cafccdf36f8889faa31b80cf47c94a2967a206f91f233ce64ed03b293d36202a50f95b91195aa48da723f93f20351081b0db49e9b3e8a727a959fc14a6f33852995329b4a8429669fc4459c24aeac2b690344552f956c841e4f98592d13aa580a1242c7ea958f2f)
(br 175
(k 7 5 11 0x1174bc1ece6790f954c4c568fd33e5e22e859cc3888f56c54f23e5152628aab48acf62745109276c21bccf4a83790b67a569e4549d8f8a2abccf109455366f97ccca1a264bd13b08456273d4191509b3ec25020d6b72a4834ecfc3f65e3e4c215b3f10aa5888378a8bf65ea51faf98b87c8ad8bc842947357cbe164c452a54ad8ab1c4e8586729b45e4303)
(k 8 5 11 0x14705d136f9a3849c051145ca67d1152b2f9a391518f112871729ab44d96623c59cfd2d59c729507ebe51e50c75d1c1ee8e5357c4c848ad2563654d212422374f9ed062e3142069ba08963e22a52a6c84a2b331fa4554ac7978b318af916613b1f4dc0c59a2f6723e3844ca6d2a2cd1540c63be55b210e15691f968af39c4c5991b47d2d9088fcb62639c39bcb089cc7d3f0818fa7e9b3e8b34a8548fb474fe264244d94a4458a445014acf43e55226c734ac842763e1de7f13968fd44c2be264ebac2bdd63f5671b12b034fe8283))))
(br 128
(k 8 5 15 0x19e6291f44e22fd0979ee9d8f93f8989892b0b23e4fd0697a1733908f7227652064fe26225133dc89a063f53226639171d7133988bdec8b9cc89cfc84baede26ccf136eb54cbebe2629fc5c4bcf74ec7c9fc4e82242a510990bac8f8a9bae430323e47c5bc4dd73f059bae422ce3ef79b93f11b3d044d354e59a5445e7e40d0b4a913211fa4266231caf9fc4e973518a5284bd214da95fe25e67d5c1fe8990adc8491b7ba26af3983abdc98a544ec7c23e6942c734ac86ba0953b9130b1825067e2833f3e87091aa77fc4c988c553853bfe9231549a0941a7c6e960d2af0714d94af90a4d3e367bb3d532d08f52caaa973f9788d504a0cfe2627e9b166e14a84bc89a5e5d4487f2368991d2aa70d21a52aa563853a545392a570714aa34a5cbdff15)
(br 137
(k 8 5 13 0x29e2222e21683113e56e12d2bef753c45c22169ad2c4e9668511b9ac44f998a2442ca5cd51b5992d1833557c9aa6f392134b53a54428a914b98c2e8a2a447c2c98bfeca2142ce822cc57cc617458488bcdc4fe5741183097e839bad311ee8da2e262759cca9a0c446094b9fbf415e7398c266a23d3f2caff2a46088d8b95311061b09312628fa5c265aad1097589d25a26622759f24f9f93911ef925a2629fa3d1ba0c4439896cfd31a5c255e237112364dc57d2e133111e2bc7e93b1f7bbe54ec515e638a77f8ff1f36b5067a2cc1a5c21c51aa74a8a0abc2e94b95a9ca08a784c6d8a11b311fe23c5bbfe62ed11a98c241be629793f47931524a59533f8d89fe1c9fd2c9aa5e6f63d055b15)
(br 152
(k 8 5 11 0x26ca5a9c8bab565059a649b4184d6965f568c72cd2b0b031d5b2115a4fd2b1796be4485359b8eb4b42aa9cf21fc3cb1c31881d0cf2a726a9090b8dacd2a3ad0321442a9611e732566b1b62c24ae852a0c6394ead0a7998a78db14791fe1967207963d7ca7398b342a567b112824ae8e45e7a2bc57ab64219ea74a838abe5e42c256133f27b3310b99d2d1e504e1141a4c2c9a8a526d8a0f2c54d54f3d19e53cbc52888b849eb056652d4e958d84266a4be16ad0e21c50953834c2d4a9563921136a525e2945d70a9c1a5361134b53a54af94b978a72a47146ab5ff15)
(k 8 5 13 0xf90d6137394d66e1e54f110f953c54979f21ac7598337182a784897d24a394a525ef2d1824d67a53c26364242c34584a16ed90829d379acf622514c74844bd8eaf92f48696a78aab4888a5a36fd14bb8c5692425112123e53f888f2b79b9091f3174448190314a46b86968dc554ec52160e6c1485f21832d1363054e42cf4c58485684788937ab4e7350c7b68c71fea7398b342cf62229c8f14a15d6652d4f1b2164254e42c1fe16891c55ac78aa547c8a7888a72044d92f53bfe2a3e442c44a08a77fc54455ff494a85291159bdc4a911206fd25e9ec554e23440d369537854c442cdeefd9bc6c90a224be2aff5687b8f796bf453854d4a8da9def1125e40d4112a838dc558b1f))))))))))))
(br 77
(br 123
(br 110
(br 127
(k 7 5 11 0x2147f1ccb125ea507758dac42891a88b126b2b9cbb4428fe139514c2c1314e6a72924b4a780c6ca4a562ce3066b2b7489ec8d2f1d45a93315b9193ea33503ed449f09ed449eb5428a7d45533f80c748295221481ac51e102a92154a1126708933b044f9022073d529fc3394a855388512252cac3894a2466a33122429d5da07f38a6aa907d608b13ac0c95a156b19)
(br 141
(k 8 5 11 0x1fc3fc8467c657310a515025b56a28b199acdca08a09bd23929412945498a529fc3d8daa096a0b67d2b89a9b4de8f8cc0c2949614b25478529223ec959e14b4f4ac95bb6e626aed0e69a99f25918b30c12b9fc49d2252a3c488b30ff2b3eb3e6e3052f29476848d9e4a484504932bb9abcdf0508f5a8b39b8236827d282b5c7473918a0d548e9054691e2543063ab5c798c4c8752495277378b30fea7408978abc74ef3390816a6fa0a3c15e6e2d42bcdd1e5349ed949c8b547d051d37d3e0701)
(br 155
(k 8 5 13 0x2a453c8446cfc8f13f42a043a93310a997c9cc4ee7a49491a7a9f125af9fc2c4933e8de8f7cc0c59541399279a81d5620fa3fd8541328e7257cc2ca08a0c9c52d464a0def927eb12045887c9c53e73918b10ae6123c51c81929c64213e1329f7c9ce3a2249f13e7f0fe3292f40a9c448ca4093e6f60840ea3251623b52507192a7ce723488499fc76a044bd02a50fea714e49838c9522494ed47a7d0b0516a4accf0c1162cf959fed613c28aa4ad5288ecbc91891769c45385053e7d58646215614989f3149aa462360b2b37e04b487558935808b4cacfe1db356790537dace60df252c6769fc29e6a29e0ac1057294fe85408a4dac2679333e1767076a459e9f10bc9c0d1f19)
(k 8 5 11 0x4844667223292ad60733096369075ac9c42d038cdcc414e2071929f4ed202b5908484ca7d3b4808ed38ad632d31053890548839a829120499cd4a0a67038c87733ced11238ad6426f0b5909221272138813cfb078282990b5ac66e624c82c1c2892224ce31969871233030ad8ca44de48c57921244de485232824c9bdf32b09f959519a8a7cac913791949c92d7e470319e0e242bb53e3b6bf0b39842c1c53c843294142a072512b4295f9294983bb4485624ee570503ea3cb3488819946f206a73f8a742c650345))))
(br 105
(br 146
(k 8 5 11 0x12b40c81888c0e467b222eb111968992889907bafa567f58be42b90a2233f1264fcaf033f8eb24c24cda206f9589fc4447a40c9ac04a2b14a24b48487149a22517ca7ce73723a49d1d8887092311b09112228506f8186f23b3f88aa5f20da930979c4de49c37cbcdab510a5ad160e053349119fab41c31138ad42b4fe2b523453d85a9532123a1bd531152a3c2446286932d84850ae76926713f8b520aed47848b1440e0f01202256c2489ec8088f549c4de9d)
(br 128
(k 8 5 12 0x1373fc4fdfe9b9b44491e23cff3e4ee132ff18a8f9fcb42663a2667e1bcc34486f75cd4236aa4ee421c53a1ed1e0de9d23a8f818750eb370758ebfc3fd1146a061f4f68f9fad4122c18487d3143e6225ae468d4c9214cc16b36ad67f2703ac76d618a4cc45f22328544cdd1e133391059fa145a84d4c90a20a4c985234845a93756eba0eb5b2a6671d9f9b49f93f267518e85a92b3f9ab0416d2a829112aac311f099aa25fe9f)
(k 8 5 12 0x3e68b1d25e90949102206925aa4295a2c143142b5fa3f49a48d0b491fa95a288f123628c57e87eb052a47a7e6f0907f528951f2c54e8a923a909ec4755b491c51f0713b8889d923114149a1c4a483f5835538bfc768ed3fcdd5a52482bf49b94d4de6b11628fd2423ff263fd4148677054ac7c93a0e4d440c8e8a48dfe5ad351032326a6095d16256bb646ff2688f18630e6b0307391a7c7f8215fec10ed7fc8d354fdac4f8c10fe44ad6d32b9b92b1ff2329afd2470520a618479ed6a127a2ad499bf6ce4903da3d6a2d440bf5823fd3791d444f9fa40cf61ec7fbb6462071d839d4e319)))
(br 90
(br 146
(k 7 5 9 0x57214529bc81a7e25488cfcae1a4a5379fc308a53f852a7c7f2d8eb23e672149a94a7f9b85b2be471b0e213e4648c6f5f45893f0ca6f3d8b341c9fd8ce327071af95f9193fb0c0cfe9d14a1522de6cde093d0d3f1122213e024ca966e8f)
(br 140
(k 7 5 11 0xff0fb0515257cac5365a1bd1f4924699857c6c8f5864e23d5214a5251f454dc95bfca29824454938c14918449c34d1ff23429533524d9c444c152949111448fea914982a163627b231123f88d42cadfe23a711ec80a951f511123f94914aa9256ed13e445521fe07358d9011c43fc0d3a40433a2447622a57f852cdd1e75)
(k 8 5 12 0x8491d909358884de4f0908dd06070526e81c449a24e6340c82837a74ff84cad4e13b8dd049bc2476a772113526a498fc452b3d22246c8f9088f9a9494444e93d7fc847fa13359182a51f0716309054a25fe47c465ae913a09f52c444267a9fc8446986186a52067fb0c7e6e12fb0a744291f4f90946bfe463fc1333d7fc8c1f4e230c841c452a24448e27bb0a3627d3f47c9c90951486362a335052a7d5d30aa3217fa160a1d6889f4e126438491cfdfe1329fbfc5b6931bb79849f93f27e2654a7f222897f889112294ff218d88dcdd1ea91860ff4748e361c43fcfd3a41d3f47c9e5a1c5410b353e824ed3d9084c9822248f319bc578a949d3f23a4c6c9e8aa91a9ec8e6a57c9ec8e7eff2463867e23c8da7e765255d27e6553cea4fc2654b3b13538a227596cde3b01)))
(br 70
(k 8 5 12 0x15b1f14f3d41c305fee920ef923e29c739ea362731d4fe6f110e1216561cc27ce7370852d8e6ffa493550dd30913a2133518b1d4f8938c59cabc9398209f1d4292739a7d038d86d0959ab0428828b149e8529dff0115e46c9d5389913211281a48a0cae36af4a94147c48bfc48cdd8a091c74e69f24648d3b488a742c6c475823058653bfe030507567871212389ce4614137b3c82c8e3648c48d8a1c60a330fd399d52212339ab58248c60ab413e46a7428cf20a6f1fe21582426e63fe47491821bc414e69f91848c159f3710a7fa46a79592309d91a9c9e89d13aa7a2891a9dff1d18230493058184fabc8484298b2353a044dccac10f6608e99c8650c14f9bce633186304ff5be92212739b8af5386088d9bcf74d0c3388739bb3c7f856e06132324d9c749d66b19)
(k 8 5 11 0xf9122253044f94160951578c14e934265f22a2f98192f1374cd049db0656a713246c81c467630491a3e73275f211283cec8fbe692952824891e48d1f7f8811029d2469120640c914cc7e6ec514140949488e2247212448f122713e89d112c1044c855f491867124c6414b614e8ffae8651cc91282af318ff27448636af3b8910889f5335b15b9c84ab06baff23c9ca431b4fc043e6062054a3f53e47c7e92a9f13290a963626b67578105f23ae363e51e9f48880c6c8f12a8124429d1d329c53b25)))))
(br 130
(br 129
(br 146
(k 8 5 12 0xb5093698b38d8910b5249b437acca51f291c266e9f06fb386ea3c2c5f29db08812a2a510b4ed1e374ff61738b1294245ba52a3c489bc2c4e61bd3e91c245a935295863e51e1c47f254de9d9bd7c0fa529fc409065a8489bdcf099b849b74a5163090b5b0b4d1e3245a9bc408a737b749b848e05519ec8ca58d91d0e234cf64093459bf4a50a524df28f03ad2a7b409225855b09f51389bd3b4f24648ce6698b516a6f242a58d8b50e6f9242a5052cf6a3234ec7c29458c24fe16eb51925ba4448ca52c4ce163612ef5116ac9294fa7f8d84f161849fd0246c4f8a53e96c36ad4488b5b18b524ce2d34784aa442be7f91ac481122a8891b09c53b3f)
(br 143
(k 7 5 11 0x608b538c649bc84378619c63290df4236ba2d48eb0460c84e939adc60a4214f3d4ebe493a7a122c50e2e94c83894a550e27ca1474a32c1123486329d53838b4c9e8c59a9bd8626e749c41bdd2a735d444e89d41848d466e13af94a860d448aade324fdd341)
(br 140
(k 8 5 12 0x4e96a570e34718238a4c4884493d11b234e99d4e275273b182274e22744ea4cce0fab539d7c48837a44d33e8698a76087d26e9329e475125624e464dd82b739a7c35a8e295262aab73989ac6c91a764fb4eae425370fa6b13b5ad1c9e4ac60cdc529ac9308d91888ced0a2228960a9cceff069ad62a27c4493ec3016cfab19da45ba8f1d234c6ecdd8629e672477b53840c2c6d0c352902c50de4f2a2225862268240b74478afacd86712487fc8c3166e454a541c6c58b4c8ad049bb0c5889d23ce2b51fe5ec428e27da784fd3c13eff28902a5a888e8f7234ea9e767f)
(k 8 5 13 0x914ec48a830b1110e6911fc7f8de4fb05320e6545fe6724e1a702c153c8ca088f0c37ca7d0a2827f3389f60c8447951a0858a3c448e6489bc529223e93f2043ea8e7158814a7dbbd1c44d04927fa7c6c306367f8c150455cde0b69f35c266e3fd4e274424ae9f2c19b9bc4266e8da7c425f24fcfc33a2252bfd2a14e7f09f9ae77111a610b84cdd6e916282c481a7b4d3f0fe2829ec467e2044927d8337058a827f24c6c4896260a364d4aecf622ff6ecac538e714ea094173b749da0e362747fa9c60aa24e86d0fe996ed3e465149faa709a191146d452161bece222ff0f637a76769527e27f117f89aa82498db7656e9))))
(br 141
(br 146
(br 66
(k 7 5 10 0x14ad30dda0cac5394a294d749101a78b76ea3c5295375a6e20c3fb4e9e9f242545494852752c7c18d6e4f87112ae740495947a49f4fe4aca5135a394193b9dd6cf282504a5b6832c8ea209f38d45416988f1ba1666938d445ba922d4822dce321504ce5246ea04adaca4f9359cc84a3d05d648c4ea0cd313a0ae7d649a64506d69bee033f)
(k 8 5 12 0x2bc39d5e3bb3c4f89f13b2167cdc2453e34d6251cd3a096934cdd95d3c919231a6738d339cd239eb38fb392356d9e09d90b3e6e1ba358b1a38dd22b4c2c68e1f454ce248baca569d242ceb24dcdb2ba78a5204af1029128e9bc8c478e719e8175937102c5164fe147b3b9d5e6d2028e87b15cc2b51a6a09479d8588e2678ea767f39147b08b0d1d63a089f2c3471f763a886d2c2aad9c507034f067d96c22ca69d3ccfa08cf58d1e5633c2749136d1c67d043686d75c04b28cf8fb9c15136abdba1ac9f75b4ea60b7339615786991e912c9b46187399e729d161589477dad67f27))
(br 128
(br 159
(k 7 5 12 0x8e8db510a52bcda54c6d9e85b986eb3915e2bd6f151fe4188f5289f5ba14122855b9674104915d1215144cf64e5247f1a75b08f5bcde722dc2ba7c1a6499ee048ec9cbb8654dd75adce69e2dcb3a0a6467941216a2fb13d1ec419f77b2b93b4782ba7da61acfe2543893b0d6b7309f423ea23fa967216f4126f1d0d656672a886b5bcf64e56416d3ed311fa783ea36933b0c215c6b33ade2ab5)
(k 8 5 11 0x27c4899f3713229f2357cbc23cfa2ccfe1893eadd3b38c545396a186cf9ba5e2dc61daca525e7715e456769fa7ce43f89f6993914a264ee48ca54fd3c2db2f9ebeea20f6a516a630feb30ff294fe9f9d941073aba6e9f0cf46a8223cc91ba8da793c234ee47d666b5ba144f5820497dcbc5050669ced0a29f2d23f3b23e2e751b8d064e53c1cd9e9d838d3c53cfeddb99bc1ba7f12a2754a33cee9e7fa0c4793ed39cd4c9d8adbfe724bd376181250b2f4ddf721))
(br 110
(k 8 5 14 0x9594eeb1d6918cf59a444494f9f8a77d941165a2889a89f632222891419e9240ae6f44ade56af09ecfe9e30d82514c350430cda5068ac12489bcd44c861b066f3fa89fc57a922ceaf9a82268e23491ab87133cd6323ec57a9e15f458cd9c57ade571529e1da8914e448891c4a7ac4a8a9ea4b3c33a9cfb1928216e7d6794f2b578ed27f372a74f22aa09864ad3230ca9d3efa445410b38ab0c7e491da53e322833f9bd44fe30c1fe6e991da1fe6e713fc57a3ca7ced23390cf19e8f4884c9f4fe504264a24acfa7f049234a2388fb0c93dd24facf578288c6c111240a429bd454e33c7fa9ec15b9cc3f86959a764dd2b5b9410932f14f529fdd623d2b071a88c9486772f1222de56ff11a1451e26e992bcfcce85)
(br 140
(k 8 5 12 0x16a272654e91ac10d21ccd38484e9ed37768c11d27f16e7353a043f986912da274a8a45da619c455682504a7a98448e2af14e849127f292918a9371373fb0c57a9e721539aa923066f0912b5bbb4a8876a45095bd0484a9ce651029cf6a544852895a9e4e89020eaa8942c84823144e90ac90b33166e274a52dd0610a4e93cb753a24a220c91a3562224b10fe4bc3998d4f23061d144e9a5121a50ab338854e6aed13585b0c8586f8fadd226726e2bc7fa394e1db674bd4f0499b883a79fc618cfa9a449e07157b3c67cae4e4bc979c42c56b39273211225392f3884fd3e721f671038b9d5e49a9b3ce60b5a393ba7ce4a79c453cae2a29c830e2b312295c547d87f488389ac7f8e6a713e7f90c8d0a7d)
(k 8 5 13 0x141a48839f99c2ce82618839fc9c53a7e2bc9112469a1693152722dc75b05419387f11588927608a469a44608c1939049a444e70ff338e6b753cac49e6e27d0649c93d454efb2760cf158893518211b3588d9c8a98213e89358af67925f619f3715ed30d667bec3053e698fb1bcff3386f0a7609cc7f99d3229d5f67958eb33c97ce429cb13f93b4887fac491338b52771f26a24bece3150b5248674567685a4a544c8992be2212253d8457c46ce29caf13f9ba456e18620ea2a0cfca4993158f8919479fc9c29d5f157db149c94f29eb59194e4fc9f84f9fe765b1fe4267e9d4181c67e7f14a2967e671ce514e7388c1418832754e14ac114e29d5ecf9a89d16a7116aa0a0e7f278f8af1354ad9e56e9)))))
(br 105
(br 127
(k 7 5 11 0x52c648cc2447d4b2d23e5289516ca53392d0a596d453b3f827e2a27c8591cef0e48c52bf52d23a2964739abd244482b9cc5299d8248c953f827e2b1f11b23c388ccbc97a032310191e1cb6465234ecd49da0e083d4ce32f0a4a4eaf231825962b3b8c89dd4c8f2769926a16b57918add5e769f80c849796b96a42455217d84b62a90cec0a29f1f6764552136890a3a5723490a469f38ad6033f)
(br 162
(k 7 5 12 0x40ce4426575b24e1ce3e8311524697be65645437a263e4849fcac4acdf151214cc7d0247c5793248899609157da3e730858a8999c92b84a067a9514f9c90a4e5122a72713e49c818fced0613f271fb1f0b59dc544995393c1c9387b2756b2338c64214fe1fd622047111557c842453e8c8d62be8f2747827c6f93c649789512b554f89357cace6dd)
(k 8 5 13 0x90be4e61c62b2b24259e2a27e5f631110fa7192963257219c9011f65a9c62b3f139b383d9254ee7e4f04ee7e4f2ba668e0db010af254986e95c9f4881ae7f012864fcd606d92cfe8e715ac9c9092124381399013b43bc8480c641c4d258d233d94b259c9191c4618de951f6038954f6b59fc04404d2488589949fcecf61a4eb09e7b16a6d38c964e9d2027e921465019c852895909a4734e432837a44db279291d04d37c048fa03196090a23a6f16a3793983c645a85ad6496768eb23ab537c94e21069d24247dda7f1278f8eb424feb1075c852a20f39088c9e3e833d8eb2731938abd02424a3c8427a570725f630859297183cfc2d64a5788513f92a02b535921404dd1f36b0e69fa0241a3c9d1f53)))
(br 117
(k 8 5 12 0x12726b2324e53e473d0c19391526b23a79091ba37b065f2b13f2132f8e92b0a795b75019087f1333f14e29c959bdbac193885b9c4e5ceaf9284f1276e8dd609fc8a91d9eabc304a7212959e897b05bb2b1060de632a8a7428294de493f841c755ee9a2a04919d22de562134f4be4a27b2320292cbc74a4a3a68a90caf02424e910992d4d0a4043a4a9c04deb53b4379d2484389be56a70951c51d16a49378399bca996ae7b0c964e9d24227e9ac8c9f9418ea12899e891a447c9fd8a4b4599fc5a8cf9fc8c275f254c2ccfe67d765a2d41fd325ac9e7f1d0fe2954f21808428932f0a747521609bc9f8b34fd820de67132c11337d2495348523a89fdba122959cc9782ba549fa14ca670813f8b72d4e60cf39c850b092129787167921c084ad9f212873f428a70a738b3cb585a9c6a66f93a764b37)
(br 87
(br 162
(k 8 5 12 0x247191831f1ba61232fd0dd2162d5631990ce4919238ca3e25f67478e72c47e8e34913b38a550315053c867218241e724f0c225f678ad8d023ec7dcbd1f2323ee5e3f63e232fb95b0497a3e2de57152566783b93e8329c5a92b909c6332325e2de564bc5bcae42dd39d5c9592b749fa0e2951ba8f8acfc4ad4e0fb39be52a1f6448fb21092279f61f4a39636d5a9c44093a444fa2a64f4493b38a9e321cf3f0de41d3f3e87d5adb49f87d0fa73b6a0c41e161073f8fa54418714083898c1c4e68367a9dd20cf3e88953c644cbec8a89ebe4fe0def953cac7d8fa39a3dbb27)
(k 8 5 12 0x484909211db2315ce485a46730ee2d490a5491c96736323e496733f12a3e41ecd244becb580820a5689102959ed4e1ec811b459a54589964a0d38139c5acfc5392319083538cf0f44f379595ac94e3270369f5f22d449bee0e4046490146932f9374e607f93b747dacf15b18888fb16a718a8dd1026d929074ec9e5b9fa3c3a4713992f4ae728390720f3912197a3e4bcfd48582734092f25f2124a25f2547e5a4bd1f186435d13b8588cc865f39b196320f399f87486f389f2a710612a91378489bc833d8b52c66f38c941fcb5928dd73a3c4649938833ce62c741b6ba52a1c40de389ce32c15386d41c2bf39232209b4df630419f4e27392a064f53))
(br 57
(k 8 5 12 0x264848fa91202b523e4959e5564624acf09793ca1beeab239081c49ea70ef011621a4e3257c8378f6a713d538b192be6569d11d538fe3148cc253e4ac27e569525648c6491a43016088f2144899c282a737885a353e2827da7d22c16e96b21648d9c84a169f4859e060c8cde0e29d3759f670de5969f2b0fe246991ce40532852a8831bcc513d42a561223b0160a7df33704fb0464c544893a897c829e3ac1182a1867ac42c4fa9f91c86324add21f48c8717ca140e3797c922672163ee421bc5b8de9f95b05bb450de5a82d63f939b8a18cd4e27c4a91f4e9bdd213cb514e8f9bc4b4c9c9cde020fec924a319bcb0ac5f227ca1d447694e85015cde9f4c881257215ed4ec16e95121460883538e747686e913711e9184838a9d3a28309066a760c6412d4490ac153c041f43246f47a4453a1612081418de4f4ec959f53)
(k 8 5 12 0x52a54348c352b04528715896c608939f91112a7109537b04b1092d7461b06bf3b59d8c505829286ed3c6096695182374d6514049f86f59cdec6424b68116a54dce1633f9b8b11627d09b9454ab52da3c3791d5a9256791f2cdf22967e0e75ac7d3f9d8ed4fc29cde892d6564ad3f0de9f93c618de492123794e24512628911063793e02f907b4a8e7588b32c452b9ec325bd81c54f5a8715554f37c0414a3312a389092caccdf250c50df074a8c30e22cad6022964b61066254388f43792ab559cdec61d2710e25a9129516a528692460247859b0c1a566b538d845a85acfc58b3e5609e7112a1bce2b559cdcb69d)))))))
(br 116
(br 90
(br 141
(k 8 5 14 0x2951127e95c843fd6242e8242e4345162a09fe506420fe19c7f23d12a5808890d68588cf441883a9923272919c5fe4642953d91bfe4210a59d05238493d0a9bbdcc4f5df2388bb48190339e3e30411a4292551b992173cf459cae125051f090a9e8373888714ecb38e33930e29452b044b6f166388e69c99c1c5416e8ff91aa633350b3a9953a38eb11e3be72511df413e823d62809c43097d39b0490c8dfe374732a641a46a90a2d4e3295c9e232d13e1fc598b12b91e5ba39034054a0b7414242ce83013792714b0b26b09739091de9fc064725)
(k 8 5 12 0x256af4652511f90c0c819251832b48ed648dcf090452548fa0d124952d7592124eef91c44125849ec88a16dd22216e0e41d092bf11b09fe4e2162a6319b66727101448dd2268a5b1251130993b9d5e0b6a524218cb6dd0b788cfc4051292c26068f20e15f19908692463be4eb18492140495a664fc4ace6c113f41ac64f099681fc919ed63092665364e75c2c07fa69a64248d620fe69a0c0e4a9d052b044fe1227e43230fe8cb7606ff))
(br 115
(k 8 5 12 0x659aaa49d0995493b0b067c953b0913a2654527616276127f24a515190ca4ae8321839354948e94792c9e16119979cc4c66a2c46f11e485035392c9e12af2460e258e83450de2951e678c87f0fe47d042953b4799e421cc4c6424852384d146e90247aa44246ba29fe6a1cc4799c84a7e7f1235894e4842ca047137a764b030779d4dda089ed064229c53a7c9f9fc4094e9d92890a6a4c63b4112a4854a2045299cee2968f25858754f44f828a9ce633819e623d14e5105b4fe7a492dea3c64fe13f9e98430c9d5f3524e48439c6523a388115e654849d9fc96131b)
(br 110
(k 8 5 11 0x13349c4964e83125779192ac0c9086f0de4f75846606c1399190fec128221642242eb4fcff070fe9fc0e8a810de0ef3e96cfe26644c449aa8a5b578a2a4a7d0ce6f81a3c544a8a9f3f05b9ea1410b3b53986514aa4d5831981bfc33e6a1523f779350af258192d0578ea040fe3aa5809351b496c045253524873214eb1d7f8a91c4908892822d95d5303052aa6763ac04de29539233452932d2234104aed2424d453abd82294a0c0c52c0552304fe6fb9892c0c9394980abc928a71fe224eca4d5e16ef266a0925818af112a09fe233f099cc4e2538a74285b1873f3fbfd06202eb14a6706777a064be42a71337f8b3378eb2427353b04988a5515358c86f2c60610a9fcbd2d2765264f1d80aa421527778b380899132266827b2c60614f011de264f7772ae20349a7c754a1018ed3c40a65259f9fe471b)
(k 7 5 11 0x42496a1273223330de0609f4b62ad15021952520f554eabc3fe763fc4e8ff91bbeaa2227fcec0aa65289fd4a2a53b4465a4264a48c98d54619fea521214effaa8ff528ae6b1b2663fc8553860912a75284fa9457e462054aef92c0c578275118d95f5596838c0c8493181b04aea160e6ef84abe6a42425481cd4b71b0a7808a714f1177820cb7099a8674d484c0dfe852120a7405df1b8ea76468d))))
(br 88
(br 146
(br 105
(k 7 5 11 0x1f451e5657d630a27791c2424c8fabf3d91c0c3291f0e2b524e90994f7110dd8887ca3f1154891c2428a98c467f033f903048a7e062232d212819fe626d1111453e19448e06513fbe48182da629f88b74e73712751d3f8a94f09fa7e2b23819150ad8ad1c398ada7e072384c6c106af13c7f27f037c86512727247033b4f69d)
(k 8 5 13 0x2742760e41e42710af838f6454245db0733c9c8a87b84c6c4fc0c9ba121f28f4e92319e658d846d024e9c49689d23e6613b07939278d89348c36a47119f9955efb102424849094e95e5149d07d47c24e74708f8aa064e13f5794759e17150cf2d95a288cf1cc1ccdb2732c26360a27f07f8aa044f93a4fc39a7cff2381b9c85a224852b444ce0b68f11e6708a9268f33aa60644483a2361032a3e22839079ecb4889434799c195434788111e40d6e7f033f8769ccfb0b691c0c1da738592381a443287b919411da73859fe36111af9ce49c39c45157da3c91c6d5edd103849031f675103a7c6e2a37457c1c4fcaf1d51e3ee371507d9ee7e0fe8f8a8e709a3903207372069d0738a8ef4fd198193f40e131b9187f08ecfcfedd24e40c8e91849e5add9b9cc7d91d06a1cc671c9f5ba1ccfb3da3e22b5))
(br 110
(br 138
(k 7 5 9 0x1c41d4fab50ed2d6ce3ec925b07f3884a9fd8226649d830b3989dc0c81cfcaf47d144ae8e1cf199193125e98bbca3d261616a671a639cc45a9a72b88891d241ce9363262717dc6c25eef46d8225e1f6931b0fb034793916b030aac756a41c83ad672152fb98cfce2ff)
(k 8 5 12 0x4ace745256b50619fe8a5163a0ea32c860e4cd2785be44dd3f3088f5789fc6df61cc7f12219cc1398653fcdc81bfc4e5de3bc91abcc65367e0aa7f1319192d7dabeab1b4a92d1cc5864e9f8713a9fc578fe3a8a6cac24f2ba6d8477a725464e4ac7f39d54fb1b0839c63a2563a9cc8d8ea673e95125a753fbfc1ce3a49c93d351d3a81cdf69bd84838737d93b9b9c4fa8f5ac440ff2381881a3dfe46c7387f40c1c6191e23d3d08fb3aa67703206ff1fe15e3fc1c23e36ff198a92be7665a283395f1b0ea1cc85a8b1b20f27b3885c6c29e36ff418ff6b2220ce399d8672665b1ec7fcbce2445033aa3d6b19))
(br 140
(k 8 5 12 0x97cec49e231d08dc455e15e7b24f072729387f0f69d91bbd060ef4e9ec3fddf2369bb4306221cd5a738ef42430cf73b698cf2132107124711578711ec93a070733d061ed0769c74cb450d37fa5e222af1031fce283123b2aaa97b4e3a7511d8888f7687d18c8e9c48d8fbaa9ee4640c769c44b4e2ff1f68f838ff206711279dcb582b5216205034192310275779331d43aa0ec213377a3c2bccfb38cf485063fd4f3b9c87b1de398d32ca04ff1a640e367fced8239c9d8ead30eaef11aa7568831fed34842467fd26362052369d9c2bda633d52102af7d96a750b5479038d9037fcece315)
(k 8 5 15 0x7d8af8583ad243adcf5d48c9893d9bc9e1227683ad457bec7dcc6221ec3f9d62131b3dad41ee12d376853b9c3fb4c9592b5a9a60f995a6271739cc16c96dcd235a90969857057778cd2d7d8b520cf60f6b54ecce39c819ce624ad0b123578a3cfda6fba4c6c0e72169846b04ce0eed30fe5a9c67eff8aa543e9222133722a48c6df611f1512784898c262a7f73888a3a3ec378a9cc4aa44aa8309d6124ec849d4849963a255110ca77a127b7689f93b1ec6cff8a9fda6ad))))
(br 74
(br 141
(br 146
(k 7 5 10 0x2833f42c1fce25288ad648ad05defd057baece2b2eb32c244e8ca2744e9959e294ce57bec8f8712c82693d3f9cd5a2429f057b9ccb09758fd52b4c59819e6e574882b8ce7b4e8a547c52c041edcf091027089f96e033d0fa29d03213fb245989f9edc250485b862a4fc2d8378e2572666e27e46b31c28492381a42424e19f9ee02b5)
(br 128
(k 8 5 13 0x14f9c8ff2965a244817ecbcab94a698a534dbb3d0e669927968a515e8d0e2b58a87d96b150a596cf70aef1a6262739787334cdd9ed4c9c8dd85c84a4891abc9cb7453b269a48c84cfe82292fb2074116a96bbc779415787f4fb4e7a374d390829d922147790a6313e7b5ac54579a6fdac890b2457a34324ff609215785aa0715269f40c6b51925ac0e2a34dfb59be9248186087f53b249f871a78c1a485b0f67fa3ad62a21448b7496a2ab51baaf2933797852bbcdd28277c9c48d8315147699bb0320633cd36ea167a4f52d90cec6e9a64e915484fe0d38accc4ebed5e1cc699867f3d8af34c699931514a6e8a4d4c52682525f72796857cfe2b2f0fb6ec84ce75)
(br 138
(k 8 5 11 0x2047d1ce444fa852124451a672821ccf615c5661361b38cc8491a212d39992434ec240c69d858a16a739416992488cee7a186d318664a5affa4c7ca690997909ac9098886f222dd15e2be5e4cd3ed339ece44549222dd3acac19d2b4b49fd06aa07313ddec11823bc3099e236711a55c6713e4f88935a09267a29446a052313f4115e7509f4895959446aca7d60d9e92fb2220fead8593338876a44851fd92424a714e84abdce15e757d827e66d31a6fb10a244ce3fb25fe1cf2d1f73510b29dba69842c25cf6725a3d8fb569d4e731)
(k 8 5 15 0x4b496cf432992cf294376630b0ef57933282990fea74b4124fe48891a9ce62650b3d648ed246858af75cc476a7f3704b59f6d9bc841064699cc230c1fe6f6f272eb2764899caa0f6a515e41cee5a3fceb0573fe766742cf5ba18291b843e90a0832d6094544bbc2490b9bb756a4fc5284855f416e99c850ce314dd1ba2349267c089b937a6b746099e092890b524b74cf3d2da13760cf47531cb6de737dc44648c906496b379e842b2662ed1a63ae6e15ae1304338e753dcc14e89399d64bccf379e8468f667a488d3242cccf2798cd6ce3ec7dd24888c33d8eb56cc449e62ed3ac241871fa48912574196a121fd0b15e1dd0a650de7398859d832b18229499c7e9335091306b24ae832d0ce1ed0a59e07316984fd35a493398d645265e2a7551226087b304a597d26df2d05361349b793199931538f65299df6fd))))
(br 105
(k 7 5 12 0x2d4ca30cfc751d7250cafd13f999865a875b9e5a27c7b92c842947514b257e87b0e26f27c4fbe643030de485fe39d5e1bdf3070fe1c2f92623e5c32f484495cf231412d4fe1fac14fcdce640899cd46496b217fc242d51228efb11a3e4de4d1f6fd608b53f4e21ceaf4088d2929f19c6ea7a619fc3ecdd4fa14234ce27a672687f9fad5ff15)
(br 87
(k 7 5 10 0x4d4f9484448fb3755a1f7672567dbe5823ed253e4e315090beece48cfd448569232d5831599c244491f2256a27b234cdf7112228491512132a648aa4a71266424cf9286190d4df642485bf49382ab3c92bae2a7173a043488912548a17277389289196be4424fd37a25f60df2520efb2d4e29d)
(br 129
(k 8 5 12 0x1091ff152468ab9c8aad42d47f99c40892c127e30d822bf3f7fd36224fc304a798bfe2add03e4e737272ff18230439a9d0230dff4d889fa1cf091ba95a0437662ff8ad9c48c40c55ce05b9f8306db339b8a0bbe471113f7fc55ba247011ff151fe0e69ccde561827391c456b3d182425313f8758f81c66e4286f4ec05ce0f69d5a931324b513164bfe2a1f29f1fc3f99c4fb05bb2114a428e69f87798d3f848919ed3a1fc40cfcb3902205920f67f32c2419cde3bc379fd4e9d73827ce70907b80a756b25)
(k 8 5 12 0x888898491142492132dd1bac124a73c25021d459c946496b6341c8088192c253a0b54ec1d1516a73873be66f099e9011270906553892c05ce41d3f305ba811ce213011c56a9d908b516b211f24e925182fdb38c1276430b1318582353e4921655683677d923325f31509ab752116a679b97924ab596898d14376ce7c8dd96cdd83111822566f18292b2492ad53a192a70ca32522271675aa249696a9ab066f0939c9c8a91f3052d888648c15a98c21662e78481fcb59f99424a6797c2c928b5378e73f93f1826f27e739fccb099b86e8ed909fc1fe4a0fedd88cfc1fc6f6eb04738e753c25020a78090148c37c9612e701c64a6f80ad53aeb)))))
(br 53
(br 144
(br 105
(k 8 5 12 0x7d11b3ec941f303afa7edd0e63748a9c4378329f52dafc94fead03894a7d958a52249e1b4a50ae898f8a57f8992044463640c7c2327d26bfcee1c42aa743e934a537838bec70ab4528979c62b191f224ce63ee62dd044bec36a64ca3ee2b0104f349c20a232a4ce63e4ed444e32547aa41cc9e2952b8f830c7c80a74de46c80d44959038fa7e96c94fe1520f73f4cc04dd0ea26e52c45ba27e9980a24818aa25f19768618f725889c51eb5)
(br 110
(k 7 5 9 0x8540c9f844a96221be067f0eb1d67f60a041dec61526781a3c2032f4ddd64ac478b53053e27c88a8b517ccde062d447aa4aa91f6319c5148ad86aac1939cc428609bcb394181a3c505013fb3e6e42c215520e76d7dc065e4ac9bcccfb26e918a57d93d0c2388ff1d5ac067f1b)
(k 8 5 13 0x2140fd4aa9112152776784f256b19f28f939cc224b32127f0ad9a9341f4e60a9a8cacfea7404598849fd9e10b018f885151b2c067f258d81327f569349f87f9b884e1c97cdcfb2512d8d93f246774e82a6a32512384cd66f01758379fc53a031f0a77fc5416652cdcfe0cea94e63f2581b2447a0626e6719f0975833d4f098d87d08181881a3c8192c0492a1239a7c84895d7c95cddd68da9cfe14e9193b48e0696c6440ce3250e606542c24a775822586539fc8f81c053ae704ca3c768d29d1824053a0fd1f611823062a0fa9f919ce4e0e2456771910a3048f0713f91e9d9dc044c8714ec960642481cd4968fa5491223c5b5f6ed38c6484c9413e7309925e8f52a46a99689ec8d378ec0636b5)))
(br 158
(br 105
(k 8 5 12 0x1fc4c9dc9108dcd6221fe37a46322147f9862add1114c90a1bc478af3748c94444814786f608e10897c9bd3a03f7fc6c7c8c388cfc40d7440876c46368524a40a36839fe6110249430be6bb031fe6188f92c54fea510909a7327892c463e37439e1289112224caa5235de12444852a24926108980a74de1bc44c64730819127b80a74fe374e111d6e8dd206468deef44c441be1223a15e23374c883d4c42a2b3f64c051eb5)
(br 129
(k 8 5 11 0x15ac139a7c7f9014ea9c6284ea9d3719c6095a5b9dc6446c8d9a54a295120e6514c8a54084cbbc506366120484925a9c050a18ae111e29d0b0108ec05864d6128918a2890a814eb9c80833b0d123fc7f8e65114a50637374c880c6d024dcff224599843fcc255222246a77794192c6d0a15423cab5112388a2a2064b3f13215c6f4564b1b48848a333746d82dd10a4e91e1013fc6c9d9d87f07e27cb71b1013fa74449c22233b2369980a3c5208f8abbc4486d8ab743e91b3d8894784ec8d1b9dc048093a3ec96c2b5)
(br 117
(k 7 5 10 0x111042cce7f0103fab49a27454e7f3722323928a514a7f274a9a6e8da1602c911b236409fe2a2044967e8513f92a0e9d8084eaa68513aa9c1c4088598c6e12e71821024890b4126a449224fd0b338093f46e22dd0c18486ec6e2210b1d13ea989f9fc6c39a7602b5)
(br 141
(k 8 5 12 0x374f68906e995321ba6544c046e827966654c90408d6eadcb332984739f6215929d1ba9116627f378f8e71f4851013284b2725744a648a93a8d7788547ad4809fe29e29cf7119c877c449bc25014290929c9fc8e2a1bd1913744a3c6090a8ac2437a7e0deef4e91f015a842a3b3716b3f123539daff0b59faa654e83016e81b64a6111240a14ab8819fc55ce7f060a35922256a4ac5a9daef6e8c5112b519ec98484b5923056aef808ef07d26a3476ad6b3b74475324f9192254146c446496a04cd3d6e8d29e4ead6e22345aa7e93019191923246d4c11a3ed556aef088b755aff0d23f24a9a8812154ecf088c55822347d5aa7df62af1511216e7d3bc25ce73)
(k 6 5 10 0x4549bc744fcee0227d1d84847c1c4091f016e86f18237c246084fd127b80a7458e028f5a87385aa3df7151de11e9313526a35f616e4b66ec15a89f73c2448d6a26a4b56b374fc04e727)))))
(br 105
(k 7 5 9 0x1150713ac648490939c94454e68d9fea90ef3f63654c3e86149bbdfea51fe5a9194551b07d26bfd523f4c516a3f5df1912249cf7254e9bc70898a16364cc98bfc95c1e3a1263dc94b58484090799d4c426a61daa91bb3377c6cb7cae324c49fd845aa34388a6bbe331b0ef84925b78b546cae2a8f)
(k 8 5 14 0x2d6135339c84a8b230ed6ec2c4ea6a8c892a6a9d8490991bec64935305097d8e7212fb628e73ec64aa6624d52311a67a46c90fd3a8c92a6edaa8a7628a99abece71f64551eb58c89923496b2491ad41d64664891cb56b4919296d4e021da7fc6473c54ab931a9c05ba1673739c64bec6e9ce202b57da647d8c95aa34648dd598e73ec649f42ba156a2d43e9015a9d54a274224eab5468fc425ce29d310b524c064613a8513a497d9eccf1b1257c89d8391b8a8c518a22a91316624d15a214ad6496b258490925a10ab584cdc4256653d3f91c6c42a4e3b8b354ca937a7602eb))))
(br 110
(k 8 5 12 0x13f0cea93046988895e7e7d27e8514a7f0fb5794142eaa4565e4bc4f9fc8189f889f4446ab2d027d0b03aaa5a27da6f99b9cc7690142d522027d9951224a49216a9528a51019bb3c809f72f1f6246b73ee033f42c6c2be0e3e43fc1d03b09038d881c66e646c5864eb527e50637110fa5ac0e6e1f48926e769c40e2b5449ec1c9da691521a4fea56988daa4389a50b057c456a4295c5a90a46ede4448d93e7d0ca429a66685a25f68f1d640d0a30ca73f8aacbc8f2469b9fc91a6e1ce5e858d92f608a9047aa60f2f6988510b0109da0f333ed52d3062619fe7e81)
(br 90
(k 8 5 13 0x34c7340c536a6ff11e3fd07070afb79091a66653bec548852a4ca09d9d96e47d3484a142748fa68c481aaac14489dc0d2316f2d24e48cfb69bb45b93b34dfe34d1f1538c64978d3968d32de3a4b4b739837a72891231452d2ab1d3d9c53a0993f91227c1f58351aa8418fa9f9fb4dfe474b0c9c9393fa892d9db4c4ee2afb23a2de7e40d4b3747c044c8c21a6a9152733e90310380d6c27606b30fe1449947c1c2b8698492f80cfcca40c1ee2a7303db4e2a3ec88b4e0e8f2743e8fb8a8698fe7084cb4c728f88cfce325)
(br 105
(k 8 5 11 0x9b8fe8c9f47d8ad769c41ee762a43acff3756cd45790740822533319a9013ee7e47c8f984573ec9c91d8091d7ccceaa6520251d318c8fb1478c9f44bd5e8911238a3c23c7dabe3281a287f09f2771947aa42aa7da487f38ab5ff151152744ea7a88bb5121da7f568c11067f13b330674493a524ad3fbb632a50691c4613e89cc6c194ae8f4c86d057399c47c93f2b994888f927e6e13775c06367d0a5194d21f483a223e9da6d2ba3d5211447ce61b4caad069478691bccaa53f87c94a651da3786f1a9c53b25)
(br 125
(k 7 5 11 0x23280a4aaaa7499a868f26a849829f10a48c89262a75492f304274215ff313693144ccc4049a9265ea710a4d449c08a0d5d01aaa4acf39c6c3e8f9378ad76847ab5019a91b2747c953838579f89d2046f388d64a2867323e2a19f0124b072472724e13b2583a3c24b6f2b8a967cfccaaf)
(k 8 5 12 0x1152a44543dc94a740abc4d49d388ff0cf48ce248d0b354567613b0713acf92e042bd3346c6627c9d22aa907b57a064b550514e885a7512224c11014ec9cfe27c4eccd2581a944447fc54a988aabe670722a42ddb314483f8de3fe469922b4911f3fa9c3f8349fc76a16633756815e6e8522a4e6664554e1070b76a2453a1223dda6514a23dda7d8c8a910b23ca732847996121cc4e88342a252399cd515808810ca9d10229439c053a8327e4e8818c89d0514e9146793383c64ca212991098da155a14b1b1f283a3c4e60e5554593abc406371f2133f3ee1c818811cc3f90a1fc98a16ca4bd0339996021327f06184a155a3e4eb1d6425f2852023ac39be6127f3ecde4ac9)))))))))))
(br 73
(br 125
(br 87
(br 92
(br 138
(k 7 5 11 0xc2710c238a44418e24fd0b40954399de0e2dd9fc4c234e648469984de1d4469cd1e26aa69124fe0f4105962a34ce9511a2a88d399190299024897cb6550b6918e68d3d8229cc82984232aaa0453d036169954e2b10cf242dd3892112b113a895a467b24267296531867653c48d2138a7c2c666848d347cfc628e219da717418485ba4fe26711627e8d388cee0a79)
(k 8 5 11 0x13ee120f0b4049a963111da27c799792558c64978cf25f074fe4a34c69a17350a4c1da7253089544c44e5e91c1462c94e70922e4c6320cb3f899051128bcbc416575725f3339bf4536aa4fc9f92a2b627099a844a324267e98cbd137e81e632316127b069d3613079292326a4268248e033f82c9c2231709552cc33f328379525d8c91150495917898a94267e650e6678a983c64399e64a6e8556df3f12791895b4c58a4a798390128a93dbe7e61127919ce0b21))
(br 162
(br 74
(k 7 5 11 0x2632d41470a270910b989024c485a0f257ca0b270ba3864241525859842342ea4b0b308dd2047c9210bf319588d839c51f151323062e262ad89877c4d2384889a3411a756091398e1e2a4553d27ca094160cae0a11377d5e2249d0b13d3ca16c124ae10a796ce229b672cf4fc394182904416164c9312234f38a25f20f92b62f3d0de4162a34d0b97cae4273)
(k 8 5 11 0xe21c5525b0859c4658c86554a04628e29d0ef629f22beef0dd96856cc4f993c5f0e2328f4e9cc398c10e244ce67b05753cac39a7e32485bb050aa2642a889859c47a54882a4a7131447aa53a494610c30b0c554b4c4be4a549950218a82bf4979de264ca243176ea3c3e4de9783dab4989947cb762e375df13399746e8532570544883c95134144ae0a40c54408dd478dd49449633173287ca0a9d38d2c7a3090b25a8cc5c57dde2332d8bc4c3e9da375198bc8462a74256a709f9199e7d8c9216ec14e679))
(k 8 5 12 0x811e42a8b7132c4929019fc14809176e87913271928969c492cae0b4b089408409253896c33994ba374929c562a920a416962431915153cc6be162829c69e41492c265e44dde131afc942ecd40f2f94b52192d2e2e7320a414f20e68d58852ce32583a9e07158ccc8996327779210fab107d3c838d65634b8b808993be6030503d69881419743e8a9388dd2aac46e9f22c64a799fc54589522a4a64fd05808e10e1aa9fa9aa0b190fd98c94e24b452c643c8813e4e325162898b11227182c9c38898c9562a941848c14494f22460a71628911de0f69ea962e3f525414e23850720e7147c6449cba20a7cc94e2c525a92870c25210589660ef993871226cf39a56de9d)))
(br 105
(k 8 5 11 0x414454456632b4a9c438a323753790aa41c5458288d10638871a787b9fd862a4cc4f5122aa14b6790829532d888b1426324c53d27b3315242e162a1154f5123e9159f9e48c93756aa642ff0f962905808f90957ccae4a404c505f104b6958b841657252564216210a792c6a2710bac58ca748b9fa414dd1f4ad9087fc5e2a29f2b1259bc24958222dd2eab66f21c3858ab48f04e4683e64a273ca5462905478fa45c95c552a1fb7838a6f2107cc95099bac43e9e4122f94ea8b051827c94942c3c94960c5505a28c124a1e4faf90797c983099ba564e73)
(k 7 5 11 0x3bc5165e58cc482be477a6f091de828f92e6126f1de0f947cae0a7906b979627c8f91f289bbc899be5aa920a41482cbc4ae0b3737b04274c1908c52e448a5a7d06348982418289d0c64dd5ac14a9234d4569833d09d38983051f2525674f62a82905424f99ba551a2325cc544a9ec4552ac10f6255f29d2461c4f60e3257c89560c14f29f)))
(br 105
(br 146
(br 92
(k 8 5 12 0x1444e9ec359078497b9599c3ea3c25f072e8d614148657070a232891c16ba7b4e8352623de231d1c288a467b529bc4886b4e87d47adc41d3f419113893a27e9142c4fd064e8fb412162a68233c8498a82244cf2f2e905454456823accf2f42d2a0ce38a0c309ec39a122576b8c90738830d5482a473f3d9f5622d32b0fa610df4b213230e25b98b151119d90595b74848c248419d071725f2b8abac2e8de1bce68a882a1265309ecf2af)
(br 99
(k 8 5 13 0x107035aa4de42d33011521ec4862aa9769050da7b4c9c4828af15f19328f927c3dab69d915a1c847ca0e4fc14778829955e45c9dbbc3da7ca59119fd0c822be0eb138a0c4c8e21f26f09137a94d60d6910914e932718288ec9c730dea53cb147c86d388819f2414fcf62330b27e7b4289f89fc9ce24648590b95c1cbb051e41ee7a082f90db0793a655e1077b8f2e10c23f8f2184309fc790bc854a2aa4f67e7b03290a11cf7059e85d3bcef231174255e08582cec4ed61829067a3bc8590a7f328ef3bbe442e82504958ee51b592d9f83bd3d0baac549592f20c1f9ed5e030dae7e4b2570b3fc1d627d2164ad3f3093e19d624ac4251595cbd0b2aa4183f9950b21ac60e42470cf41da65339070fe91c167eb13d8790fe6113d338f220f05454c3210793d88f85b854a95)
(k 8 5 15 0x990e20e24a8710e30b2e8f532af076904e20f932974a5908717baa4218b6579090ba732dd327913210b4a9c50a2644ca555e0e321548768fa9f132b73c8710e2a9314588ea3f46ebb4e2ad0f648442895c2d22f70e242ac4a23c9f43787a4c5213ca541dd3e07d4f9e67a57c1e64e9f90adc9790b3c95b24f2b2644cd5437532251e5620fd1e5f2121968f2f9848798acad0b4aabce74515a50475a64368e6a99088f3c9192543de16a90952d9e4444212889f4612e962511e43745f5691e3e52a5b958ad0fa308611ee588f27d95be4b4a22dd859cd3f3716224499107378088320a9f6287693d2be427910576ac52a1f32141432a0aaf079262b185959829055bbb48c92395a3a4889512b23579bce29d)))
(br 140
(br 88
(k 7 5 9 0x3743d8568dcbf0910b3fc7fa16626e8ff8a88556bb46082160f0521695c56ce10b319cc194e61c62a45e8aaf2f90520a1daaf9c8ac4f9de27271a7c0c608fe1ff234fa1424f4963838abd72554ed7fc56767d)
(k 8 5 13 0x282ae9bc4edfe23c959bdeea90fa23d721deed9d9171f63a4144ddda8f85a94358ff548ff3b53ab7091cd442cfb154087b10b3990b8ac8453612106ed2128aae6174b3c8832242ea470921620c8993bb48e89dc9c919239db1cf628f15858dd21715959f60aaf14a29485282768d5121eca2944fa27b3b1c442c251122b41829410ad12242a26db0926aed2564cca27d0fa9586d275064ae6f2122220e1227460c9e8253c22507090833d9f607052e8c11db551052d87fbb6aa1067b9ea247f82abb51edd0ee888dd828dd446167d3ca7c304fa3f66e3f5de0a549d12ed5490b274a8a12a0c142248f2d90962974a49ba1f63a4e9e53e1f4dd22a711ba4d4829c5025d0716393a79578a0a2e9d242a50798a93b212456df2b37891c14793eabd732f))
(br 149
(br 92
(k 7 5 11 0x5448499c3ea12ef0fa8f105839114555245498a4288c754a6f1224e87d47adc588792c622125110ad91c74328614acd61245dfa07d85d5470a341c696909112229d9c5d619c8495c8f22e712227d5b9e4204be1847d38ac62a0e31522b390c239890974df410617588a9f430857398ce895b82ec8d15223272fc260aaf)
(br 110
(k 5 5 7 0x4bc85a2ef90b785c540ee7d4f92157c144ca04445da444fa1e50b09f3cc456f37)
(k 8 5 14 0x3d3292f1aeda779153bd8e3b43ccbc84c868a13e1755f4514a214794fcdc1e53e57bbe7a89096965822c62a117235829f2bc424fdb6cbcbe3b4469db150d6fd389de3dc6b25e23b3d2fc848aa2217e4361478889093fc8454888a13611fa1d4236da5f84b04e69f9bab42649bc26d211597a94d61de2df1d11f1538abcf21028f24e4f9327182b143c8989fe160ff051da84c556722b3b5883ec5437915584b679059184760fe59184de0dec10c23ca9482860c14f2412db1c768710e25f37a743b616070cd6921bdf2fd8b8969faf90de4b66e7eb043cbae120611e8fd42582c722e5c535a798b458a860d7cc50ed38d260a734f845c1bd3b2722e73a2cb49692d2258e262448989632d7c9ce8b093f484831d6299103099193b90c14235f290931424449bc4148d389f490a3c46a068a4ec7563c555e95)))
(br 128
(k 8 5 12 0x1ec11e6ecf50a0da5050a899aa7c2255e0373d824c9e82c72160e21c646c73fe9e9f3e8ff039c9d0b4787324649e167d63abd330507b37885c855211e993e50b08f3fd33055b8505133513793c243b8849ba6d44c844793d3fcfb054f9748b88f11d3793f8bc85524848f06547aa41cd329d5b9ac3788d2243d8fd85c5c7e917389126f0e67d10b639fe614f8918678acec5cbac63a6a1f27d82a2e26430cb50590c2d5e95)
(br 152
(k 8 5 11 0x117274ff22f372121731733abc4251e56842d1eed328892a447a965a4547cc5ced6ec844544566721548b91daa88ef7ca254a296ff1da84a3c3b67e3fd324ecf56e6b0ef3fe2a3f47791f15578ef20d4a27c769328f6e8fd0639c4de3f612af628fd0fd474dea52227e8c58489ec1c8887122eb722a262aaf5c9e43b449cbe8510b373fd5a0f242c548e85f8ac5d095cac4858529aceb08f31d3f0b8a8ff24221343939cc7ea74425d64248bae46185abcbe4847e8ed2066f6386f3b5ff159d847c244ec5c6111e1bc8f21673a2abdf295)
(k 8 5 13 0x117267110f98e9e488c844751185a7c266b19e9512c45894b3d8e85049e98ef98a8b91733d88c8c162c78acbcf611d15b2758c4676ef0954c8fa216990f70910b4c91584d151e1bc8bb153a48451e434b2ce282eb9098c52d214443dc54fb3f0eb888384e24fcf65f06f56a541ecea798a885c543a9e63b175c89f932852748e91d6e875ae44cb767a7915e17cff5683ed15ba23a4e9e5732127e49c75cfe8237533055b87b167216af216a58a842d5e185324982852a971508d2962a4560a499ea548aa0a29440a83054252ac50a0c141bd0b1512f8a90516315a09150f2b184d6cf62bca4ccc4be2b1785ae58f07))))))
(br 130
(br 99
(br 146
(k 8 5 14 0x29c5796c20683257473fac4888f22e42a303a7a0cb69f16220c8eabc9627c7d13e71314b66d0914f840eba4e9bce21c45469f03aa816c6fa78b9978fe40ce31920640ea2c53c9ec0e2aecbc29abb0ba5891256c518b39968b4a7c1729137a74af1223884b6034b579014453f5d9394149c93cac5789d2bd034b90c1ca5a1627d2d2bc58857a0e767f07f10a39a3c9f2bcf30b3e84ec9d016289f13e16e0e628a789f0daafa5c1e4e7d1069138be48087f2153e1226b7c8911fc2996c48a743fc84f629c770c27d10a3e4de0ce47979ac956483ba443f9272553f111723e5ee4fc84f2a52821ad8a1c47b09fb29ae4e1ec391c44fbf4c21c4a8bf50a07b959f43e89548cf6a56487b1f2b10e210af92d9fc3e46d1632dae8c51627112d239d92731441ce291cecf6af2764ec389ee461b53b83a7d073f)
(br 140
(k 8 5 11 0x48c8a983410ba1e4e2ed09f8394a1c5826b20644e72908a78a89f529832b22a455db0b25e40c41bb414b61539ee460831e5032c897db4e2a7608c185d443b43c9bcf63b60e06fa085b97d2cc10793d91a3888d1ecfb23578712145c9e484a342e4f648d0b83a2a7d4f85cbb54a49161a8a2a30442c548a9f68248c1e5723f506af24248506b1216a57688190320685a892757c8c2e8b138c541fe558183c90b271924b38b054f3b)
(br 149
(k 8 5 12 0x13727a1ed1b49182e91fa41e4e484e21947b20e389f51a4548abf4deb922a4088d26622c5060c251a4244fcd460c9dd241c8a9bc76a6a712830b1411f4a21f43bc24f68d5c88111a4cc458a1828d0a52d8af3791522b35388514694185ae43e8af3064ee908d88a82c50ed9c14e8d889234842367f15a491d2467d13f3526f277493910391d840e27b2354f1103c8df2783d058a24e8a96c91246a714a76a6e316467924249e0e27d215289112aaf8a9bd733b)
(k 8 5 14 0x4ec8594b4924e424a7276af8a94ab90f942e4e1026b9c85d1234b4ee7ac51da53c1fd624f9b6761bc53a347f3d90929c91a3b370ef1360ba449e2a9194a3e68222b4107d4f8a5304a0be4de22aa73888f1226f62d2cd607cd3e2ac5115a7c8c10b15379414753d7c837a94ee26521329410c57ca3b4f978aaa7f5d0fe0fa9f4184cd545298a2ebe4df4f91d2cf629617010489833b4f88e8718acec9f3e827e023b5412d9011da4749980a835d283212484fd3e579f4997cd2c4f5d24f4ed5ccee4e3e40de9797446a7e827d06f3da658a10a790794a95e99172ed0b97696e1707))))
(br 87
(br 92
(br 149
(k 8 5 14 0x40994731d6539c4398b717c899ccfadd1660e2c52ddd616eeb2cca6399e49e8610f34b2993d0c22de9653b087318a599d6314eb2cec3252dc2996e204732fa3612184732760ca8d938e61ce9e552be33d071662b938e630d744e51152e9f1514b6e89fd764e3dce6309111115bd3e2b611ee938b7a58c23988d22a7585d9fade12475190c2491ba30ade9f453e96c2c4b614e71468eb0c25b3c9192dc539c68a12f11b358a92557e72eb0c21c64a2349aa4b552fd2f16494a397c17d4e4861229cb7a2d5c494e229e32f739c8c3e83da9eb20ba5f27293ade49ec32548875dbc4e64f5f2123ae9e8d15f93915a7a7e22155072231507319908488c2eb11a62d2c154f652d6f8386359c9e826f)
(k 8 5 11 0x89ac47ba833b1d64660e1674b109a5a0e172523a41e160df137591d0b184c941bcf2b3a5cbc418e23984fc656658ca1bde76232730e2b33d8c575c8c454b3a59d60e2aaa7e464948a9664fd2c2ce029290144c32c96967b939552cc8a84989a4aeb9791522a6185cd40e3154bc4fc8c40ced0b8c8eb23293ade0e4bd1941e4b212461ee4e1215b92149ee36f4048ea4f13a089ec9c3f6762ddd63f4f71376830bae1227657458d86262de0f6f15d1d6613eb74758b31ee4e1d628adc71309e64b3f))
(k 8 5 12 0x4688d325f32b081225da06e818483e64e319394846d226a5c56567d3996c4269616c630e33f1ea0c8ca263acf91ccc9928c53a4951d24abb4598e664c94b61278e98a710e295378712169fc944fe2685ce43790b3390b12a74bb4b7274189514a651224c9c41e52a2446f418f9264e3272022458a1bd2a12325388f40f2951c5f206f95a564673b0a744fe2a29f230de673990b22a8d409574fc235028989899132818392b2128391e60a3420cc17cc9c959d627c185832b46a267a1da1db4383c5429d2123af7959cdba4bc1ba7d58c743ae27350e644e4e6e889c9cdf2b748730734f5121247332c2490a82399210cb279d84ec7a81037c9cbe7395a9c49c4f9ed0b1621c51b2b399f63345))
(br 129
(br 146
(k 7 5 11 0x20cb11621ba9f4446e9d63ad3fb6d04ba2dd412c5f21f485a948107c9f4a6b727cfe0d662a7c1fe1658a05233719e8ca220cf5ba9e825883e86b104f29f48ae4244fe20cb19f83f91eb74c891a7c1c646cf3dc23d6e1fd3f3711d48d6e0feeb16238a769f41cfca612b2124495a3a489c4de9d)
(k 8 5 13 0x7f27c46a6aa748420e8642ceb9b93542475a6b4f0ff5383e9fc8da7cf646e90ff4f91a0f92353f099b8c15393b18327081939e42ba352a0fe4e9bc9188f4eadc1d7413e8ad9233ecdc234be9584a7dd22c2889094466e9909184a7ca7628992c4a70506def74f9cc85911538a0be53f3713e4454eff6e84796e791234fa44588c66288f27a9f5b84889167a7448a7d1b090dd398eb9b8ff4d646a75ccac1e66e2cc8345447b753e0de1e4feb306ea475139a7c1fc8a9ba734fd04fa0deb30b767ae45ca3cb1256468c148e6e175724dc9bc2d069f84827e56731022767935bfc2f91d2c4e608d7f97c6e9ff3b1ccd61ccb93da154f19))
(br 117
(k 8 5 11 0x162539841ba5f598cf53a146e8994a9fc53e462c4778987f127749274aa7c4fa9e56731622dc37acc790b159cfcce2c48e9214a88558accfe1fc214be3facc49cbe3b4feb119ea74087f2c4314dea739cdc2cd3214189c9dd242ced4a83b9fc89c258a0d61dcf2b702e9fd061c4deb31224a96e20c429bce29f92a745884197c6f598b10b72359e3dc71234df2b5389397c24e6f2e9253888d9f89ecac4ae833b0e693c94f29f4882de26ed16e9793591c2484c8449d3f484714f8cf27d06484c537c953ab9)
(br 123
(k 8 5 14 0x4251b2b1013ea9441e3210a8f11ab99d8479722e49539dbe564650b06ecace7371721bb2b398fe6f3e8b91cc7f12238a145063248c0e7192fb76566f042ac632486162e53d1558c937a0d9e56797688505b235133d06f2eae43067a21446b3cfb198489523c214e29d20e388714eae46791e1c572dd0954e81cc712b34b2833f93cac6ec666e1fa5d0a2715c9e64a9f02d97cce0e258cac1f64f0b3f83cd243ea542650add1622c48e9fe9649e1737408950298f4ff254e925214848714f9e572b30b98c8b9528710f63fe57193c91a1ec5ccac8d6e88f0fd959cdf20dd2fcbc243019d879232dd95bfc2329fa58dd1413ca7c8c9196487b3797cf9959cd82a7)
(k 8 5 13 0x264808f96299e8f21612b2b3784a8e26f12b678834fbb4b6464304dee9a282964a9f26448c24389254f891b1532206123db0a74a589f294cf1621bd3a590fa8d30656062a75f32b12a9f17852b3c378b13eacccb3706f17247932b70c53da9c77038c94f24943ea34ee24a3e9e6329fa58f926426f253ca7e161095ca7c4f91137a9c0b238b153a1bd4e5842540e2954744e799298b374fbe40826f4f8318f29f2244f8df1953b065673))))))
(br 110
(br 87
(k 7 5 10 0x52c8ccac2dcf222f2189be483838955173d8712c54b08bd2cfa731251b62e76aa40e280c5e97152d90720e8b9ec4f6262a60e282908a91f5f34b8b96e8a8f24a1628ea83258c88cd06424744f8b1cee67192821c492ab3613c822ce499a2e71465631508b8b1a0c56868cc860e4d4b103c9be66731de45d6e4ac9d83eade57439092b117b193b18b91cace343256ef58c5622b9)
(br 123
(k 8 5 11 0x4de82a92ce27011da29e6a4ac75cdc2948559bb4fe44cb914eeb26a506273b5489f85c843f89f859137c90b216227215be76a95c93d09f9996c3066b2b7f90144c899019d9f2a91825062616653d2c75aa6033513f0b9bc742a68227c52972a99da3a838429433fab447572a90fe5cace26214528eb4297c53ceb9b9fc9b8b92d87715a2dae5d69f85c943887b3b5222454a0b9a8833ae64b2b5485891d958ed859fc1f68a8124a42ae5662574110a51485a09f42e4479736d8585c96cb38a55ccadfeed23a1f485a28a52151e535450e2a95cc953e3fc3e8f29f1fe4fc0c819ec5c88da7860d44818e7371034d7fcad4f19)
(k 8 5 12 0x2567e3792506f54c84796789fa4442a3c3690a23a1d6334b7fc5c485523c93d27b1145dfe6f4f9250b995aa49f88ca44495df374087145d72b31fe232ff9d8ef22a4ee32ff918468814ae32ff9b891ae4f6a7338ef11527b197fd2c3be467b125778b126f117fcac11d7f9ae46cf15248c6f2c458956a24446b26a4aaab3760835a9c7d3ca7ce627e52a54792a29b9fe9f0c29f8f22173749502b33fc0c16653a14be24a49616b33f8a8a7ca78ed0ef254fc2ce60ff2125e0feb3748b38ec2c44d32485664754f019b83cc2c5484fd3e16e909795553211628386f898b13386f0e29f3cc5411b3d4f86f42c4572eb)))
(br 100
(br 99
(k 8 5 11 0x14a7d0ae9d91e4b12f40915449170657ca3d521f27d5296c3e92d77847a94a588924a7d2dabc6a1dd3b0b07b88857a9c53a245394a7d8c8a52263dc041c66a41c91cd43ea94931920bdc5794b3b6622bc579f64a790e277845617190e1a58df01478468aa234cb1911540c04a2a4a7d5387b0a913d339ee5947c043e4de19e2e89079929f54a6b1237792f222849ee4a1ed3b339033c87f0f24c877c0e4a1399b99e17112163fc554a95)
(br 155
(k 7 5 10 0x85a4a53a5481a16f72061f27940c3ddf21f26f2332f60a9e5644e167307d2ce4a62852e4f0b256cf4a9fca08794d6160b78bcb418ab78b81e4ff4b4be17257c84ac2c678b3968a94f68313808731fc3e91356adc4a8408f27f32ace12eb)
(br 162
(k 8 5 13 0x2431512185891a9e1208f539ccd6ad01be2aaf3894e29cd6c50a4b050b968609bca78a8a784a5421288cf4f24249ec452aef1823b6aa4ea061de539cc3bcaf29e128ab14f21273d94b110e7152cca74acc4a58cf48d6e1ed4e11b3d03bb3ce6ad7b93d13ab705f568ad2a4ee2a5024eb3dd612b39ab4389524e8c5408f91f3171de7b0ef4485b56c2c40915308b79ecace64122216e739888a9c453bf58a7957c4c6793a2a440c9c3e64f4b0b6471023bcf7231118590b1f32b2175f9390b3e6967357840aa49d758a5103092a49d40cd62144c94e730d640ca64253223c6f22a535794ec5057be4eb399f4f22cc13311569667f2752b251524e83e93a5b111938818a92b399ed0b578d648c7f294b31fa0fa919cc3ed06261943ec9c3e9cc82af06f3981be567357a9def19)
(k 7 5 10 0x295ee4043cc9696af03169a7c9f43165a1c47992d2d5e730711f273578d6194529bdeea91da7083296c832de0210620e4a10b849f3255b9e58a4a892c1c7bb3c35a0c1cc1cdfb09107253c9251ad6ec5256de9d))))
(br 140
(br 70
(k 8 5 12 0x202274304a2458489f3ed2c1725b488c14f881538c14ec0c4e9822125394462a7b4d306a21ec3da74c115240e0f331f43d8ef154daa79db1c8486b3e8859e94e44cb93141c4fb15578429fab90777087b42b153a790c718f3360a5a282c129eaa182c718f3314e18ea72a8ad60c0c578af408c74dc63c4d83099aba41ecc13e84250732d155e1b47b0ce194da3db1c0be3dc8e8aaf538ad02be96a79585f8ba0e659687f87f9d9f411e5f2573b3eabc4ed8e57a9e2ab121225663c8d4e7e8af0c197c253319f2d0ca56bf4ea33c35b1c3f657411fe2c6ba31e5a7d246a7aa833c3eb0453ce69642646426174904fc8d0b5c87b53c0c5383eb048f848654e8cf96856b05fb2ba2835b1c51513410899e8c723d5e1ac9156c242a87191a9e6af7)
(br 129
(k 8 5 12 0x4e915608c1b3848c4462a82852744e89f63b04d651d331831513b259089f0c74f94d5053b257488f27a29ccb450fa60c544f93b2558cec1fc92c5e4213784acc27e22a52133574c2c13a84ae53e2129f7f87d678b704e9833d8b8c511e3054d4ecf4b984a7c3eb3ede23a9b9ac7e8914e8359fa6f60cec8e85ca9dfb5120e2e43da153e41c91a7c6f4ec958e13a54ba42453a091929754a792a25443e8cb0992ac4ff4b)
(k 8 5 13 0x5048f0fb4523b3711e378ef24343928ef76cec515d224ae90f25d1093cae53e4548ac956248c588ba41d3f4b1627d3b441dd23bd624b9d9131deb11215cc54515019e90177a432724e1e58a5047180822a555cacc48e4a7107da094d3864b21838a5495090719392d47d8484d144064eb98bd2cf653459c94a7a27151d23a4929743da6a4262eb9a5bb416290ae62a7d85abc839079992510799a167a11291c9cff1ff35748c149460bf6263b6424ccff1ff3d24aa08af40c4d218a8af0797fbb44e9826b1333b4e225aa71077487958bb5fe305fb3b1da7e91d1ff231fa85aa87ea626b62d448a915359fa0854f9e4909da9d1132e8710966d588a91287f1bccaaf83c9696c7)))
(k 8 5 13 0x3ecb43fe5a29c1d29f81c5e6a6b0556094e57a543c860cf457a541f58f0796be45789527b1715f133bc2565627c7913e953793353b1e5b111133de8a182e918a4e9e58e404eb202f79b863ba46b0b94f95e790e99e874a7e57995124dcff56986661fc3c98e9f0f6b10c11cc778e711a2abcfa1d60be3dae6064ad035499c89abc19c9607977c0cf6c753c74b58af33e263153a16e9fd2dfe3149549d8e10a27ef75687962d2429d0b01149b2ba63a14e328a7628b922673569ac4f9411fec156ba453839b053e31cb957a566b0921240c25612af398a74248893584bac4a9624e44fd624fe7b6188abd72424425829f29ca48715cac58e0c7819ec29e0629cb163cadde3ac3053f3d1fe958085b9cc586124089ac2572eb10939856c2572af08495ec14ab1e2715)))))))
(br 65
(br 87
(br 141
(br 140
(br 88
(k 6 5 9 0x2169d22260cb4609bb452226e9d49187d1114fb065a6ead429e4e426466ec944fa16908916e8a71234791c1423499c8ece1c4a910220509a3a3c3f87f3ee9a1de7d85a443e93391a7e9315)
(br 144
(k 6 5 10 0x91a74828c1a090b99a7c7daa4349059d9392a42da054a14e70a0476a02a910152d3453952dd478929019c8ed54a9476a020f74b84d3473c8d3b4713e3b5019c8ed405531f)
(k 8 5 13 0xb51663869b2509d53bec4fc443d84e9746927c314f6a78492d5244969eef85d2c1c4f6738e72e8a3d244eaccfe2342748a9c4defb0e22a8b34e84493a532e9112cc77a74f27b53c4c2834b928494e2dd0a738b0492844b059224a814e9ec515414ea8e4face4e2cca0a9c24ae7b38890dd89c94bb4727a375a74f9c84693e1019cad515858892354f4f24653c73a9c39d0253d225d9cd1c13f3b8ac7e9229c38c542054a468a0acd3a16f4148941283253b4a224a30612e75042464a7b0a73dacedf4713b8ac7e6b0524a4ce220ca895988d23e7b16a4edda89859411667120a9290b1ed4a814e892c2c4f54a2ab275ac45de224928b585ce44f8b3182a5a3d2c85aa66ae9)))
(br 146
(br 167
(k 6 5 9 0x3e87b5391716a528ca7d85d2c3390b52885bad6a9507b768955262a4556a4fd2313ea5b4e12b1091528710fe91505ba0cab70fc38a4f1f9f90b29c3887f4890b3bce46e9cc4092a47d0b4f9869305)
(k 8 5 13 0x1bb1323f051fc5ca7c408ce950956990b51d3f0e36782a74294a9648d31cca9909055891f23f0514a7f07f82ac52214a7f47d3e09182b143f5a61d74782ae416b593d962714e858a447ea029d0ba9509f9fbecdd2a63fa7e42c7f2c452a54102c51c4f62c4939ec829da38b34fe3f053b87b20add14e3fa941c5ce0a6713d9392a666415629d0ce204671a5661bc7f52a54cb6107f5a88aa05921fe420e1809b48accc64a42a70d27f528ef2434523e411d241572792953e1fd3918a739661fd4a6720a8f4a8954145b8d2414f6610a6c567f331671f18e7f488538c939cfe62c249f8a7b391f698912c4ff0527e9387b6989577c053b3d))
(br 158
(k 8 5 15 0x44476cfc30444ba60230484cd60b27122448c947c542e89d28912730b38898231cba489051cd3e612224049fbee2a37489399923864253ca7d6c3082e91eef8abec373313e27c7326b15a08e926b1182c7c39d5529434b24919ba37672116224796224473193152e86e6639c6ea47110654488d37bec82c054e3848ab246e9157388a91577975f61b19d9c4f8a0c4c2d682e980858ad4c524e4d69673ba61223c60a7c2d563398884e91e608c13a66b270c14f9cca7a4ea713f93c7e0b5112a4846ebbe828a87b3a4a3a3d211334abbe021926123e2e9d3491ce76cd60b3b0ed2828fa4626224528b94fc44f2234a5047cfe027f47e0ab7)
(br 130
(k 7 5 12 0xed1da890a0cfe4e505cf6109d9f838cd5ba3a4c124e9a8ed6ed84ca2dcee449fc3ad721d6b93289c8e79aa4f6744a9c9393549d12fb0895041865a22a8d11f2d3889f0fb0b9cd3e92504478ca2756a7f9fc049a949113356e8812549f9f93539874cb41676da8d04a78e92de833f13e3b453994c735939010e2b90b3b0cd44693e2eb4f9dd262b1f)
(k 8 5 13 0x424b122a8886ec45620956ec46431f22a2223062a75a7911276ce1bb111ba27da7155886ed864231496873aa6428953bec1cf35849fa39d7242484a258a13f769f6294b91cd121fec3116ec4c859155361223eed3eca5c2642374648dd76c7c39e76a7899113b47dc5445e2a24622dd5894f2233b2226545c73c24455baed1de7ea728accc6ec7c7692773c2d2b3125a37509b989d11a7da9c3768e3ecf616f3fa0906263f52111b6708d484df3b1219692d3f54d46a16c10ca8f4ac04938898f89522444d442548d526134b9a9270653ec065a1131d016e26899ac25ce2349514996d1c113332ab278ea944a86f23498c9c1952a61b08a511a7344c45bae9)))))
(br 133
(br 92
(k 8 5 11 0x20e4856f1d07b227093a4c3350b1254ca4060f251154791d2133122a54e13253c82561288c95155889d24a4551e9590b4c41d1e1b47b424103278bc54f214949e0f251413b62f155883da74938fd8ba26260373289f8aa2423c409e62b0790bec76876d24a4c264a3b62a0baed2622ce4b0907592c54f24d52526b158983ad3416e6d4f9414ec944fc5643190ed9c87d24eed9d8b4c9d099291d4e4185d64269725a484ac54275d62362a37044975223ad2a619a8b74244566afb1094ec964305)
(br 78
(k 8 5 12 0x11d1da3b59224eed24f357dc84769277dc4c2765d768fd19c4492152ea65d7da54899053e5f61750544e12c507b89838a4e7da245ac1e42096409c4fb828ab8fb96c848487b7dc4d05b0c04a2844c856a15189c9e0ae90e251ced588224f6ed8993514d2e8c59885d9ad2e124c4829579abec574a6cb4a6cd49e33ce6b52629c85d448790ca5b62e7ba5bb6421c42d4ba41ce2b114a2e8e2295da9ac842a73b76ba6671909644c4a9e4b13a8a924f0515262a04ce1d22c4caef0792c4cad310242632c53d8f90f958903093a4c5079909625a8589fdd262c64ba52c41df3274d48126a20f475890540ad4e325)
(br 71
(k 8 5 11 0x494928b58ba54456622d64ab10f993c145486e3a53120b4f1057d874ccc6e3a44f3ed854a651da0db250eb2d24a969ecfa49caa91196ccced3187dc952d1db338b8fb24a49642b524a495f23d9f451da6998e9549da6325a92a6717a2892d2c1f64aa90d35160a1f4e95bc9c7d9f2495db33a9c1ca3953829312a65a8baa5045e725f52ba66653c4cc98c55f6ef12d92c5c14a39bb973a3a9e295098b88ad7c8d28296dcddf450fb9892d16a70d1c74c5d4a2a53383d4e9719)
(k 8 5 13 0x2c40e2b19288d17424acf229c4ee24acf3a42e8b78a9f6329f044a34a49d5820613bd84988b5414c2495634f2ea54999fa9a874a0a675291920f1320f05232c5488fb0fb76c84fd083ce64e90c14a48fd609d444883c9d21089a493cba20b272932133cec8490933c952a20ab51d2ef2268d089c55058c91362a4441e920e930b9cfb23e74c1441dce3e97c414fa4156a485f73b083985ce7dc94ce1075a91f82d241f60ae928241df641d6b252ea568a81))))
(br 125
(br 153
(k 8 5 13 0x34ce105cd364b0913e4091e27d731513a76c649283e5932584892a76322049fa3e2a29463a7e233d070a75f24d4478e183a6b251c293c8e124f4fd141639747385d398ef478675c96c838b913e27d734f41eb250460a367b4d8a85d3e42362b3d27e708b97e8e1184ce451f24788d18af91f93e27d725b88a54548c71254ec8df218e699c247c96122e4699074a9734d17246907479c62a2446385b47a34a90dd4c62a13f07929c62222ab912d494ba9d04fc5646889c632b1081638ee13f158388109f3e974c18c834a3c2e82ea7ec79e8a50fc6f83a5437a749f69873a541bd2a41d19232732ea748c84fc1e4ab97086f0e68f549531158ca0e8f1237392583a7483883c94b08f3151234d62b195c927247074ea7ce321)
(k 8 5 13 0x52e5b1711e0ca8f3dcfc41e4a44e463165a1142262e737e85d0ba6927e4c4d247ae43f48a23df3458aa54708951c254a3c38a765a11ea934e2ab113d12d54d86962a422553179f8811bce124a9d11ea983c844065a77957236461db2d5bc96d2e2e2467b20a8d0dd469f446ac64e3244862e3e5214964f012744e93184a421ec3bc793da74989ba8d939967a454988a5a5c5c57e2a5295f1de8bd2cf7271231c5ce0f32d14b8b9173387137c9cf69d0f60da71a5a363255c2783f13a7b77c4cb782327129a5d9ac84a8cb697170450e28d13af9379de3042367a8107e9768219cf67ca743f5219a8798aae62e1f2504ba3e42ec4e426f63c9d12a7038c8515a1884c64486bb450e62368a779189692d28238c868707a5838c944aae43e4fd1c49e9d48e7ecf))
(br 117
(k 7 5 12 0x629ec54a9c62a34185ce20e8d24ae733a5427f2d2d6264c47cd86463a62e1742e8f2d30bac52024fe0a1336294df271928405ce7154a74273358988d8489504aa9ae799c94848950958acc6671712a4860224a9188c7da61c438ccc69c9454c84928b18a83d875224e31f08938ccd3e45d4f116e89f22e4aa3444d1b0908d4ac0646494628a390c959ca7f1308d4d59e53c8e0ab9)
(br 61
(br 165
(k 8 5 13 0x1724e9545c93a711da495a62e49d38c149a8710e32511319828c552862a2e1c64af918b090c5898c51f2bb9c64b050c5848ed17c628e32582c653a5d1021c42047193c14188e240c653ae90658989fb4c9292390b860e40480b8432972dd8b834d028f0aa414e249501409054644164ed320a715ca447c92d80a123b480b4c7182841572d30a64b60e8096a2e4b5829c64a49c5064a1c56a24b010a592c5ec24251320f17a98ae329da390c76905424ed9389ac6420a7d8ca348a93f174714960a0aa38c4e32b94894316a4b5da2d474c251a2d4e3131055c840bb5d2534e946892ad4e3274eb3c40819632e1314f2234c226b1348c464e95a98b27a8862c9c62a764a45c710e2479bae98092508d63c8c1951a1d28d0332aacc38838c651ac73784154cc747c9e0aa7)
(k 8 5 12 0x4fc70c8d1347c848d31c64237626770d39287134e5a172e111f4eb4e43070b94f85cc4d2d48913227254b44fc86de611ba748b1889119184eb4c495c222492a75a721838b91f29d24a2029d5acfe27391a644d8a929131a707478d31a6b16383ab74d35cc541c438c853a3f57231d2128f1313e7ec7c828382470531d3f2130869a2321105639012031990c8c63c1c2e54e1538cad44ebbc8620f2508d4ead67f139c846853ae463ba51229ced071218a577ba633111124664a0714e9948974c046e93a218e91021db1974d4d9f07125a388c966910e24f53eb912137a763e1c4468813e4b34e99c38871486323f51a449bd4f059388c98a911da53a248ca264fe0e8f14f8c81f60b1993a0ec7127a4a7e232cf2d921243572262c64edd112389fa29eae9fc148669ae62b3b))
(br 157
(k 8 5 13 0x18e47c5408f92a9e0a0dd53a3c8d88994748e9a988ec053a89105368a74692109edd0d2a5082b76a6ed14ab547829c5d59c1480c853b190b12427112ac723238ae6222560231c8c8f93890c639fc1c53a1c58e0e29d13ab312da7b1e96a782c8c4a962234e222493c64fd0ba38c16a60e28d20a955c83a4e3010891764f054ec7c1fd1e0aa63c9c73b84c116a8f4a9190ed8cccc6791e33c6f38c9d3b0727e82816271a3c153a28e27e661f5c82568f111da92c158e31d01087050dd7483752ab1236220c67f829942e882a756a19f4176a2459d6e20ab1488cf1d333468c720ab17688f20a9d5ac664e464639fc7c8b92767ecf8991911992c9d3f0f91c254c444ac95199988f1f274b3c47a4a23df33393d844659e102cf9383764f154666623df22de7f4509f3fb1e0e5b)
(br 139
(k 7 5 11 0x11a242dd7c9fcb111a84890b75f2b716a4b03c9c63a4685d4053e05d2c632ed08d8c874a347584cb4506027cc96c29d0409c33d1c3255a88d6e88d242e18c88f44c5b91360cf4c509f60862a7cbb198486ea7c2ea54315929d18a03ccf4ba4694dba8f7cd144640a3258ca7cfec7)
(k 8 5 12 0x4944fb1c4ac045a85bd3e3231e4b052329291909524a62a753f4fa290527c4a899c653e5d5cc249287f2d4749c60213e5c9195b87f2dcb547d86120fb210fe5a8b538c045a89f5bba45884fbe58e1f21b1f25893e1f309a79fc1c53acfb0c960b2703e89d7cbbc3e51e43a38a3bbc928f9909da9d08c8dd7cd1ddf453f81c572911f238a759f132662368e4cd3e0e2b913b216789f18ec107e8f2f8c70b5909c4388dd5c98e5d3a88d23c4544fc85ba1e63249c9f82ae56e05d0ff613ea3cc77c9130fea50fe5b9025ca448c8f9389529d1c2950b5388794fd7263a7e4b07))))))))
(br 99
(br 79
(br 140
(k 8 5 14 0x9d54483c9496a3c4482ac1d3a5d30448ea20bf3561835a7436d45da41d3548e4a5b07d4b517769051db1707d13a38c969f23539ec52cfd26a2253176c862e12525a713594e2de57a1bb64e0f28530646125486469a89d1e4ba455821e43ca744469f514288e66fb099914821e460c1454c84aa3fd330d62142a53528c8c892469ab054e53e661db3921071a78a79c4fe444a7c8d830520ac529ebd98a85a8882a474f4ce4b1b0e9175124ccfb1d289369213a483c1453a43230413f4baff06b539fe82cd53a1ff1548492ba4748e99a8e988a3d522472520e0b9274a2a791c14f224ea7bec619fc2764e3fdf61833720a54d3cff8da9c315517dccd0a20a90c55070b14862aff10a7d8b1214f6414fe99c8cfb3b)
(k 8 5 13 0xaac10b683ba45562a4f4f2629034551b22b330d2214b63da252a49c8dbfc8a935969748ba361ec3ec6e5a95809330f94ccf43d903444e2b126690880a7533a78f913a255632d1f2799e9064ad308aae5621836734d2a0c122b334a84ed052d8083c9f4c72726e4e8da3c87d2bb4e7a15ca645c8a8798492d80899a1622950d21a66613c609b4d634cf33d25a1e52d98915aa888a6a8ad56c22363ca149a8f2d39ec851203ec948f5493b07d9286d8a82ed05db4b0c18ae0e4e6b115484e2484ed53e4e0fb2524a96c85533383bec4b51148cab9f7358081f65b011f32511548e024fe4b353884ec95a613548e02182769e4c72713a404aed39e82a96c3f8a7085a88fa7f80a4b1b3eca625b1113d7d8a5ba41f4e3250de769f783358c10d23e97492bb47696c74a4b3b3fc9e0f05))
(br 83
(br 68
(k 6 5 8 0x4291a17587190c664bbc215d221479779ec8c8c6263350e31513a851e5de4549913a852361b65a21442cd6425d1e5fefb)
(k 8 5 13 0x49448ce248c3e51f2780c142164e7f893be43eb25de243014143eb251e38474bbd3b3d125809011fe60d452582818a8f3be4b1b3d94c7f86f928f6133519e83da4b01648829de0f7351defb4153b016084ec9409d9dc9e4a80c143164e4cc4251f27226ef9288d18a31463939bc9992513b0993bbe7afb7c8318c57ca3b050e34f07b3891144d92ef2767dbfc1ff131018ec14de414ef3da742e5621fc4f1feb982a3646651d2314f23ed1d1ee621632d10a1ec42ac4e22a5931b8a88ec8c7d88ec14fd9d891bec1c49a7ececaac10fb0e3274d41c4ab0560a0438871218fb3f62e4764623a19e4705a78710f2c52121fa369943cb164e4d60731478e10f33d3a4205d255779ed3a1c413cca851053390a38c54479132c47fb149e9139c9fa4f50591996766d123829d21b51e3a42c4ca4e90a40cb13a4cf3b779ed1b19))
(k 7 5 11 0x37c9636fd0a7010f68ec1c226fd298ed83bec83c144851751c9e44c6f0d61e58a7b98876cce0f19236256422565a22e839c43e67aef928ef8a92d1f3510733883ea12f93287d90e0f278289ccc492883a0a713dbb632b1044d931b0863e64258a9efb298fb3a4358358c725648506261ce4299c95f6f9328fb0fb90b24087013a4d66f8387ed1d1722ee91dea3a5a9087d58c547d84b6e26b37c1e32a9)))
(br 79
(br 141
(br 140
(k 8 5 12 0x11e8510a294de1c53b0832518a6b5392180a749aae629505a789d14f9ea6e26f4b9a92180c24908a554ad6de5b052a2476a4a714e88fd353154852ad480a74ba2243890142c5447d0a3ed414eb060a49476b8476cc45490a69010d0a578a9f5621ec98a66619445ba0a1b899bed3a8909390e2a7d3cb4ca78a4d3e2a53e4611f9d83ea0b0ba7c54c10f2224d3770ed588694483b3eaccae414790773b505389541125d289c260a953a7f1fa2e66a3165a314fd4d5524144067a2927d3b5634d10b588de5c4214f33d0853cc156e53c5c505a7c2c874107182cd62a49cb914f58d347496248434c160244453e4ab12667d9bcfa6d0fa1d27fc252553cfe445253fc4e8baef0ba279051dd3d4e13ca7ac521999464648d2d2462de5ab511a90888d4e0b01246968e71448d9aba58273)
(br 158
(k 8 5 12 0x5c9254eb9c15d0a234c54ec142e98226e5bb0474913052b8e10b59fadc2161289ad96c5a905429251250aeb59fc064e2748546bac18d0a254f252816c8679478759f482a14758850dd12792b862a827d8b192c1430caa10a897f8552ec053ad30a51f4a7c8ca61547d2d434834a25662266f052b837c1480932550f23a50141512a54e9fc9a87f919822e562314a29fc70c564a2c4e918a991824d5d28d24607f28ab7352d89a9653b051d64458274972793b87591560931b3a54b928237a470107d2b882c06a207d58d3442bae4ad3029e0327918a69f4958a8b5212e916f7d879b3a5582ef05b8a87960b8491826582b5416025cadc8273)
(br 68
(k 6 5 11 0x3ac843cbec34874904f23a50142c144060a23a90a0274a1484a0295202505a705208fb1da80c84e92030552a741c482548e7415d6b9)
(br 59
(k 7 5 10 0x2547e8419297226484ba4b3aa76139b9c4b6020db4b3f4f20f6ed5893305d8ac2d0113a752021094069eeb39c952ad30ff12b4f398b109580b04aefb0ed5885cade2a7d94913b3f14a2a74f9cb0cfb506021c55347c3f852c053b3f052d4e4e1fceb9fd849c8919cca5a4852a751f9fd3e4b05)
(k 8 5 13 0x2966e2d4a585830b4d0338c94b910b0bad31da5aa067192972b111f24b0b3bce6404859d7252d822b5999bbdf64b43c8eb808b4d6613252762d48fac447e4e79a69092833185c55a6952161c57211d4eb4c96d4c8a8e64749f9850b49808a52163986d4eb4c9fadc4e93b75a467192c140f691ad4768b5819c64a5c89d3ecb91820d39dc5439c8e9247c7f9fc043da4652c960a09d36c943ee9a91854d349fad64a7d1f6b90fb0a7d06165a917246b538c564a5cac488a3e39c77982b5968b54466ae911a27ed380852b4e4a1cc46ba582234589b49191f9f9c53a454a50fa6094a2963ee904ca234fc09153e94b0114b253fc16c253)))))
(br 117
(k 8 5 11 0x4443c9672126ec2c7cb4d2b311da2d4a6b4d2b2510a6096f2df2747da73d0ed85a424c521415ba4442b87f2ea64609852a17505749dc4160e20b074484a8ed85b4e622d49e91d48e7f057487327a818b54acd4538aa5285664e1c6464139c1412b35938b534e7a254d314193c15136f809211ec9eba4104ba54c043ca3a82877242ed3a48390b05209c64a9d0a09ec90a4b097385d20e929c60a1219fb7552b9)
(br 105
(k 8 5 14 0x4164efb2623e47696793a3edd588b14d52a3ec8885dc7c9c60c7ec2255054d4415bb1f12a424297276ebb563251ba3746ebb5624d52b31a7858d3ca994f98c7e330b0f9928fb9083c8f93b5630ba78fb9e8305630b8ccdc13d031f280c9c42e4a3dc243cc552a49501202438281ed2a799e9331533f2169fc14a62167daa41c5158584550a5793c141f62a1f5ba1c22dcfb1524288b756a798ca3c374254831527b210ff195a8852c40b72d6e9194150a2631913d99b742e90a893c95df6ff20a29505448fd05d52c847e86f7ca566223e47ce30562847e5a891fe8e899254899ac841de4212b21ac8ff8ec16021c452c147dac412d85be4e22c63a7703d9c6161c60a1b47b1053897602419282ecccfd10a714f40f22ea9512154aabfc92bb4e32107b76ac45166a242929f65152c16329d)
(br 129
(br 133
(k 7 5 9 0x1bb111015064a2e5bb4b09d9294b051ba4264a172dd888dd2960a3a52124a60b74609214966b05b094c26b214153a8924a2aeb73c911a8846a0ac19b8432a47d0b73c88d42c251e5c8cf1728f96a49455e138582cd490892c84e98b8795aa953b19)
(k 8 5 13 0x1e4c1105388e7708e18384cb9d05448919c491b0460971486033b8ca740e3072a9fc8290940505a591548ce156e7a3fcb513a416a2710fa4c53a5d26a91a6ec18c9cc2e4c217470a0e9d0ba8f5a867a0a9d172611614050719e2a8ba79479192540ae7120ba5014ead67625484ba42e67e23cff8bb7441e2a305076e8308b79ec85d22768f27a9d808dd19f090f233ce21e4712ea3c528cf778cf38a764ab51d24dca89c41ccfe5392c144f42c666b94e88f3fcc10ba46a747f8f218b5124652c9474a353a458b82c5d2234cf38a7414b6f4eb056a1e4a6a6b370f21e53742a3c92867d16462266a9d3fc494bab984c66965b0713c88cb3cb65c84d4836f1c241ce2b50b93163e1c44192c14678cf9dc646796d3a7b))
(br 63
(k 6 5 10 0x30476cdc2ea8a5b1da7712b0b1666090145d1240460a960e1fb194148ccdc33e322a9c414a358c9f22964a5d2d84060a9ec1ca50ba5296e761f252c1452a24768b552c1e169d)
(k 8 5 12 0x1011f24d44566a5580c143a44d66e3053b015a89d3e460ade0b3d20211f61848fd548ed10538c8d3a12d5aadca2c8d8319202405ba404572024d4e2cf828cf40480b74808855bc167a0f2dd0796ecccee212b70a9b08b0c8e9e9b923cb9aca2a3a1e4ed2f880d8647332467692d4056acf8c96c4c5ba1826ed2c6e9f2554a82125d92ad460b756228aa0adc28a2b3582874adc7cc143b6a21552d54972dd3bc2c0f2f911599a16c14a92d4245cc55624d49a9c60a5149d18315137aca6b090ed428c220282c8cf94c8dd26e6f22a82c8d825514e60b867a1629ac2c255821f29d3b4a8d3e17453b8969bca5a0a6d0dec10ba429823b6665f27a48490d866620a4168a5128ac153c8e32fb))))))
(br 83
(br 117
(k 7 5 10 0x1c4a91621c4379fe0a23ea90f9379fec253123738c5304899218daa4de679948b9132a502206cf2a57223648e1337236a91054248987d7cc5e6e7f32a3496842c066a26f1d1112bba56a206cf82813e26814682d4e26f2ce8bc6d520909bce9c09ccfe89103809d242414b0337c056a3152510a5ca4b092070173874c9c1bcfeb3093b3c7f92c0e0a9d)
(br 129
(br 61
(k 6 5 8 0x1e4b1375211129099467ae444b0448479919258291233c529d2ef0aa40c6e324942e4aacf0929e4e98cbbc829d)
(br 141
(k 8 5 14 0xa0bbc6eac46e8fd92c145c8dd588b98284e88293574c8d1a6d1d2c1242546622664add11a5c89d234de2bb094c1df25848dd23b012dc2ce4a6ed8642475255886ea42a0c7c4e8710de7fa7c960a652623a5052629bc5c41482ade3e1d27377d048a46a245298247d663bdce1bdba3744c5ce6ec85370dd9aa6e6b4794d469052d4379ccb944901202494e6b508984b9c1fd66234c540983054ecf48285b9cc5bae6821ce52cdc989bb2114a3fe4217315389ad1e49498931156826f0abcf5de15492a94a6a473d37b9c2a82ab04794095d3a10a4eb141f46e95cce2743e9c49f0523e4d4dd9dba51a4842e4e3150dd3ea356319)
(k 8 5 11 0x13114177c945c8b592ac426a7192c14779823bc74ad51e14b80bbc80b853b3d1050c19a9f2dd8f91139c27646c518223df2dd98823ea27f2a290aa4fd92877c95050ef9284ec960a2a49d1ba8f90d842751e3e4309bd0a275820416eb3cce414429bc428bae73fcf6764dc908dd8ecc46e89d8e88ea76461fe43011de549374793d2e53b25a5994678e23750a2d43ca735147838966608592054a6f182102c12795d3a3fc528813cd448ba6f0910a23e128d27a0ba414086d46877c94478ff1d52a769719)))
(br 141
(br 63
(k 7 5 11 0x144778c9485ba1a54a8f1664687952a743989629eef9186f0ac791bab10e92111f90c04222a56286f14a62976035311e304aa3a47952bbe763bcdd08525a3c3be463a44cc054a9d9294c325ba1a54a304790f2c30c3808a527ae730e326f4e8550ef88a0a58c8cdd469945982e9bd1d20ac30ba1e46ec5e3a1758665528e62642963e4266a41482a1351a98e98ba749689)
(k 8 5 12 0x3746f4dcb9c5c92a320e2fd076b5a48a50e2648c96e8df4911a629631747d3c13b05469251f87d0fc485ba571d82ba25012427eaa4c62249eb24214f63a5131924a74c0413a8552c16a63749083dae60a890f2b51fa10b193f60a9d59c7ca78b79d890c6420aa44650aa5a993d11b3b05d9cd4ca931862cf490c043c92d90ade2eff1662356a4643291d21483014e85723c1ed66851129d3c840a24469fe449c43fe463fe329d7485a90453633093fd62ef1faa989d09d9292c4e86f39c6ec949f538f844c5c11321174df672ddfe314549bcb706f27a39e3335b3901324e78bc54648692de42dd4789ab04710dd64834c64e28f202232e937a74608c14d49a192b722a4d989572767a1824b279d23ca25de73))
(k 7 5 11 0x10a46879528dd2951e0ba0a528b0452c96329d14a6ea3cca0d2a520a0a2a505058305a992e329d18a48c7ca3c9d808598a560c14ef2461a603218c9967640480c14454b54789d77cf4202dd9093a37532651175b93b190fd8287c93b138b87c9153867a8cc5d1e115276323e437d151313092be53a3e68b3d77bece727))))
(br 91
(br 84
(k 7 5 9 0xed34c8b9fc3e4de3fc7f83a64296020aa7093f5ab4e0e49c7fc6cd30a26d8ca3c85a5a23c4d5fe28331779063622e9fd2c45e16431216e9128cc6cff130a514a1f4ca8f03bb748985a5a739390b2176107f85a251949606e9)
(br 76
(k 8 5 11 0x23a90c0c4848fb75fed311e54d9e1ccfe03ec45930713f8fc142043fbfcc247ce72124e49d07a988ebfe7e1bc399fe2f4b699ac0e93286ea3c23ec25f8b85f3b9ce4e20b37125909ce23ca2c7e0b611d21fe0a898186e97493a4281a3da70b202374ae325fe082893756a3750940c64bfcf24044056aff90859a067391b1f1214291aff82838c1460c8482d3c20a85448610f2651c5baff0f28f69888bbc414ef80b0482888b24e71831377a242021e622c99e8ff15788bbe261dd3582b74e61740619e9162e73122374e612c629136e9ccba3c9dcff1b)
(k 7 5 10 0x20a42ccab50ed82a44404ff408912d51e4148ba24cf03045e070b0dd1a5da405115a86320aedbbc6cca1bb213a48dbb462a451e7f1192e5121721fce78da24428f9088a157245449ae7a3b4b50b93fcf21acfe89908812445a8ed44c842d66a41e4e23d2581c2e0ad3)))
(br 89
(br 117
(k 7 5 10 0x2056a630ed9e9fc910c61125c98e3e18c2a88a5a994be10a20ae73e58327378608c12c60a15636653fa548f90b1095ad84be18c5a98327379050aa155378ead418d6a3b97d020389dd225722e9a9be369904c9012e954be22671378769fc389be0a17c389bd6a9d)
(br 129
(k 8 5 12 0x379fc40ad49106f6086f428b6214b13f8571bcce1ec3be7e308552773d6099d023bc9d95c850aa0892d974ae7f0ce0fb413f9be36424fd0fd6793d2fa1417cf63ec15729504b3087c9acde8d93b0af0b0829f522810de1de5748c6cce9922e0ceb141e4a0ca5f2427499e23aef9e99d323a41563b3d0e3251d26737844c04287550c135cf6031d0e283c956a2d4b127a17c7f1126f9383fcf646e924238963258287b19f230be14b3d3fc5c3c83d9e4be294feb5141748a52833b4960a4159e276e716474a043854a899e9be329d)
(k 8 5 11 0xb658a54304ba1073896480b04de14a852ba5d1212e95cb620e41e3277919219bc2b852c15196196e762c452ad6169d03f358890f69d2b89511982a74433787d2549ea444a93d48b7442a423b53b192024052a2743e8e18aa4a951fad44c87b274de1ec5a8fc348f66f4287ea6a9da562b058f91540440ba44486f328b52b8850e95aa243f63e5a99722991ba0d2895a81a512b54085510b2aa14ca9511d80a7242438aaa92a12e913584cf6329d778c30a29399c338671e442954ca9529a1123f1bc3a5dab1828529d47ec7c49492bf60b4f0a59ea3f21113a99099e858bb4ae2275337bbc0eb6f84a0b358ca74ff1b)))
(k 7 5 9 0x2d493a742754f85a94859ba2d46799446a12955884abe4cf4e91510b4cb76367314a0a54ed2d0b328a54645894b171ba528a58c92e367f033c960e0f31d6e84960b3f2669f8990da7190c1c939210f719988fb2172183827c6c4d4f7059fae53a4dc838fe9512724e6385c146e9324e9193fc854ad3)))))))
(br 89
(br 63
(br 78
(br 90
(k 8 5 11 0xa9ce441caac113740c241a5821832729b5184a2407b0bf2b93c15822252d90ba420f131e5c2608790de89b05d220a8130489905409833b4489697482c6cf720b271234b5c2791ee8d8f72731b1ef436790593c4ce3190a51443a4ca6990833c25021a493a3b0538c9440ce220492c24b2474e123a46dee0ba8189966321c438cb496905a9cec52c960e474a18b72724e8e91d1832740cdec304d3d95320a26c9ccea54486f09a510af3786f1454a890953d89527e5d81a067b01)
(k 8 5 11 0x244951fa2a6fd9b832a26a5618fd23a7153c6436a12e913f848ebb085d23719a985294cee54c3bc84389439f93daebdc9e204b714ac312b1583887132c66960e3199ba9e4e1b452d7c32a3a576bf3d81c944294140895935822147cb052a033964c1a0c9c38c0dd2204e91073491dc09c64a304214a20767ecdd82650515384f3f48589a2461835c4eaa2bc90c1cd22bcc3a28798e9c63220e42baca9c6c4a8b2428359663209a691644a91d2cd060e0b341032c344c9e026f))
(br 141
(k 8 5 11 0x1e4444fd32b241ed5e18657c441ed5ec19e85d40c148b9fa2071146457ba48091d5dcd6815a8af484618c3bb9241ea3a1a56a8182a947e857b0492428528b6c326f0926e7d02d61a123e95cf25aa7c578579f63240c819c459928711f43e9134b648ed0ea3b4ef4b22a92ab5ba375029102695c5a3283ec4440c067a2bc2be22659d8578af2b1c24255e659283e924585012a8fa2b4492447dba95c226034964888ab44c61688994808af88876ab6160fb11778c342d1145501be92444656404a3a03272034b96889cd4ad8a9d5ba13f351212064b2b10224a245050b9c9090c6a7939943c8b51bc42d6aaf408c30b540cec4944d260a95)
(k 8 5 14 0x3f592828828637bce5271ee26c0ebe2d63aa5079318dd619113254a222a50f90925f6098c444c60c65f295ba504186c13197ca582856be07a40e765b1621e4c65f1da1e4c6552ba545a94b82857e96b51ee93c16a675893d4c24f13404f61a60a24e6735ad54a0eba4b752218620f3ba4c544fcaf95a0e49ce18892384c948593d84b2430e562172b8ab742be8258885d256a37c147b893ceec64250115f25a59012459207b3ca9c4961649c93cecaab51d62942ac064e6f8290540422f3d9090544656eb07988852c44cb276ed4c2c4b67585f2b8dd0df050768490518caa57328a544cdd2a81)))
(br 87
(br 61
(k 8 5 12 0x2227e94a650f2b5091a9ce305065184aa0fa32c1482bf492a0a713783b8ab273bc82a4e7799646990f28290949480b7438c1696910718281c4f30553892c4c848bb050fd2e94449cea24e5b24e4e5da4d82b748a911848531d64a7948ae40cb054043a68a10593c0636630e92a9c53224ac90615cb9d2281202409c2083c865ae91072249f01388e91948ca4448442e2f272f8ca5510144a4a4942792e5a24b210a78c921929748e902e99c9252d64e717392524a9111ba0881749723295480901247190652ece417e4727539015a90720491c7465929c60a9d)
(k 7 5 12 0x9d1327d2027391b256328f60a0e3194e87138452c972711b0cf539386511b4bdfa571ec141fb2b259d6e74aa044164e49c38c16961f29595905202e775a242463ea556a0e74960a7d1e43ddba829c4955c882c6c8d96c75c7c466367d07182a24de9f04657291338913e93205cd1d0bafc9c4889a38d2e4a0714ea048c8e28937838c947594b85d1492a45921da16e9624b0522e715ca45ba77))
(br 117
(k 8 5 12 0x16a474e738c7c888898e885828852244293dce257051ba445152931b82d3d6e4f460a14214ba44a744e8899b9159e89d2e6566713d74888a164b4f12a1550add1051c4ceb5939bc405ce4141bdbaa9a14429012160b1b4c84cb746e932812e5221c52f2362e4544e3259382d9c65e6f24a9785f9f92f0df534285c871929bc1764af902d974df0193b9d3a770b62567908685378938fa9507137a156a3a416e4a71101448952a9250dce26f0a74485b20e8f92d0ab41939be02214950b67192b9cb54e8894241ac939bc7144c14928b73e884c941f64b0573820b2b2d8fa716ea45729f)
(br 123
(k 8 5 10 0x3298c4a9f43393a4ad2f2fa043496a465ba85216133032392b9182c4be952d88299c4f47c0b691a5b3e3603297e4a712024085f16d2a202957092323257cbe5b38ad53a7b1723e87110242c253a46d32405923b42a6858ca04b9202859820e24f20485a14c18da65ba7704664b233889b8ef1911988d041dce24754a91c963620e910aca2325489c572514ed1db0510b3188296ce3256e83892520b2b4a96c0e3230e241cb6953da756a9f)
(br 129
(k 8 5 12 0x12a7927a8c874bbdba851de2060a2553a670992b877a64fa27448e4e23a3f77a32691f2282dd8d8c11c53a6f4291f23e9503f6ea1491a74ce6b01c62226492790f2b90379c4f21c438c15129d358ad1c46e8713ca44388b973a244a8852260a41cada141c50534a253a6f2da7c1bd2a2449f5c82f0e22be955a97c389bd3a2549d20a2d59e9f8d87111238b9c38ad46f0714ea54ae0de990951129923a144c95c3744ab9d22b90a26187492a6f2a883a32c3494e2464254de552324ca4a71828e9254e1125839011a5128c9c56a9d278e91ce358aa9512a1f515465ba910994a86e9de11e4a990aa95328359045748c6c5383eb9d2a1fa82b9d22b918626acf3a4808650ca6f9acf4aa2e4a70a7c65095c860994de5582a74ce7b)
(k 7 5 11 0x990894c5014cb24809014aad427457778b56796c224b54c870ad52a12ae10cb054e9bc275de23270cbcad99256cc948a02ef35c8c618b94953a49d321ad27080b3e46996e9dc11cf6254a08aa7b3791d4048fc145067aef2021edde956e92316e4a8f66f4e815dd27b0718ca022024960a8193a7448cf618d113887b256cf07d31a13499386b77a556aa7))))))
(br 61
(br 83
(br 99
(br 125
(k 8 5 12 0x5052d2c496c449292a4ec24af91b1548c8a8959aaa22472518a4452b35b3c6c398a0dbc60c16320738cbbe5a1ce123047123446982c98a879454ef918798dd1c4e839840d369691c66423153d4a935294fd162af1fa3684a8da7139a3cca27a2a67396c64928dafd15e7cb14f24b44669afd4551b1710a27d3a23c9f08a4054a1cd1e13a8923d922748532976420aac910977a6291994808ef7e8ef32a14809fa23cca11f2d8a93d283674849099447b2612734a9312632506d989172be5a3e64a710af91a35622644ca944ca1490a629512ac52963b6423150a9d3c880a42b9102c5102649f43052a09560a4655908e22641f4714cabc39a3d9212ac13e49ec8cf2411fa12a9d9189539839be51e3043c96323579960b27)
(br 100
(k 8 5 13 0x60c143060a306931911e49cfe4bd821848d20b2757c543f90107993cf5de1e539979190fc464ff2724aa89de2a35739caebe471098da224147ea1248622485498aab48288dbbd4d888951094ab8484a362b3d9589689397d2b0911b9ec4415f9d99d2a0e695b3c56620952828993c548ac6e0211f0522a1ad05a8cbc5366a23d4a2362b1b0da41482c9d3a1fcf744881bdd1b2b1419789d3588f82cee321e43e8f298a640fe5132a74445c20f295b86120d70142481a571177a564a6f222769019a83fabd2f8a8ef4944d602f707d389350be32c9e03054c9054f48926a49c2a905174ff4b32c053a232f7468417036511540e764446592d3c404924564b2f0658087388bbd2b23)
(k 8 5 12 0x214c51ee428f762c45351021ef11628c59a8cc4adee9a83ec0d8a3850a6f11b9e846e22b123684ba4964ec88b847137cc43883ea05631518a2c4379634f8e858c5df240d2b2a23167a77c6e224b47b9d29d8487d2b471111aaa562b231fa3052a1fc81b1460a4a316026504d60891c04d231503194e9011fc84857c9c5ccad3b8a8af1729f91c66421844a9327f0c595a4a3288148e329d3889d0c1939271c57248c91ced8b2b127908717c82e4e2a8b16472504fae6426083298a38a7647193c858a2355026a747191c651b05)))
(br 141
(br 146
(k 8 5 12 0x9f12a58bbc255de8c91c6e89fa6b140e68f0739aa54c603cbece68f254e2b506580825593017783488f19ca2c923e4c509779e58a3aca3a560a26d27ccf0f232bbdf63be467338a7415cf22d46f389151de7320ac520a710b11962efb478b11da79192e710132bf47e8ef9198c3f5ce22f317d905919c532af0955a9ba040935d22130515ec93290538a74268e2648c96ea64848998288492ca564a54de45cef20a8b8accf46ea2ec5466063750177d3e461d35b12afd1fa2b6b71f09d0c27995d1dce7f)
(br 157
(k 8 5 14 0x27c671fc27cff4b064a5505404478f761e2282a34194af46d9c763f4809359e9fc3fad53e484455926ec0464cc6066f202578203113fc0c40606c5a7c8c4491f23e9d9aa4215f317ea06e709f8888f7686f24703a787398c9fa48e729227e9e6b24629f03409e58a2021d28db394f819bc1be07233388d54c9198d5f1913d27b2388830cb49ec4497bf59227a57c45ba2defd40480c8c11a859ec443f5113f8e757b26822148cbf5daef)
(br 36
(br 140
(k 7 5 14 0x8948c15e81478af4e8794687ed04a9c44cb4512d748671cc205da6ecad0336923a48fb247491bb2b57ad42053a1fd1e1fa67a48fb2464bdf7274e55ea51ba53cfd3ec479ba46c069a48c7dabe22c5071478919e512234ce2828488f35cf4a0c4cff152464f8790fd379df490f29f398e71acfe8515e1028f528af1cd154491a4f53a31473a250a10a09512732720e28939abc448e94699ecf35)
(k 8 5 11 0x4552729b4119c3fb24399016ed2c1e4e24047922214dd6e9468b5455920f2405ee294529e5127f10a27b113ca3453cf27494f3a606ef6e9bc504e99e8795051f15e314f21fd2b497e9351353bd134926a4d5d23243053a64cd5df3d84b9c888a7c54a794f64c45de1df1516a4688d2d51249d479e98c8e88da889e92d4ab25de54549192efa0d5603231ba47877949a99e4405de954488f1fa84cbc22a84d2cf24abbe5611e4fc9c4a8693c992ef09f88b167a404cf22e48dde9d33846912611133f4ca12c7147879449cc448b53161280c9d5efb))
(k 7 5 10 0x819cc8b917095a256a71a79fc2830347c95c5cfe232a50852264238cd5d24bd1756484b243f62ea53cb9c478ab8e29976a2211776c9d622144c992cf338339da8b9cc76c9c9393246ac55efb0af9c8631094cabece1ccb54f85aa7c8092d46c5c1bb31bb93d4fc0e9f23))))
(br 129
(br 78
(k 8 5 12 0x98c669e7f0f7b38f792877a0467b26c217c7fb7cac0f31d5ac5c9294f45e02405c24052510144c768248498c24fd10252e9e2832795c95921257b99e3dd1b2b06b9ea4274851989213a4cf3b8c9251274f64a8ccec848554686767919a288147438c9440b143999f19b7cad1f829bc1de5ccace64d46520a74a3480a428c92195919a3901224bfd0e2f3d3fb9c6283c8812a9728d3389523ec50213499462919938194f2c518a999ed14fe1ef2549c5a89f82cf44949923a4c954c59ed143889f73ae4e723)
(k 8 5 13 0x8fd6ca69095a9932b2127b86f4c9059e87e9fe2f4b1433f93d54656e705f3c8ef2b677905a7c75123bc9ea22c54a8c51ba379927f4cc8c8f905758ef16b17a591f10a3f9ac90a3247c93a333baa8428fedd243054654b7d09dd3e4a475219ea3279378dd234464f2444a5c65ee455114ab144458a1c5d26e8c937512990e9828792563fa5490ba5ce23493c85ba1943c8797bb16328524e2363ab5a2a04384b0cacde162444f31d3982d462c6438d3d03172429594b8bb9cfe8f084c148e48c23914f21149199d1ab9))
(br 117
(k 8 5 12 0x2267f1d2389e40f2952567f82b7419474a24e2b5109314cf4c9054d4c515f9e9fd2ae7092ad49ec262e16b0929e67a7a6ec165623484a034b0fe4964227a5793d314df3b15e3147137c96570518a18a793981132188cac90c5cfedda9a041bc79829054448283ccae47154682065633a350ab90628b942c26563148527af98b90911d939531cc3293f279ac056a4944698b3d12b9e8e219f2ba2c4c2431f4fc048b91746c25ce0739ea7d131024d51292839e4325388b946941081379cd8b2b0821bd25328892d4e94953e23acf0b9b08c58ea435f0c18ea4a24a4338840d058a102c51c7026f95c9e0a9d)
(br 123
(k 8 5 12 0x6ec15131ba3753f2320a20b238ca274b0fd0cb190c584a6484a55921933d064954df67246f982cac20b4b379630dd39d6c47cce3991c9e919468dd39c8cc649c30a4e432266ea0a73109464dd39e6c4663e4165f2311a2be26466124bc57d9e0b4b9591f23e899243fcec8fa263749ec15639d8cc8c91997884cbe574b2026293d464dd4689dc148298309959bea68125e4f96107ab5958de8f11f3989f58e7627c27b1d80a3289d4c17d9253cff2ba5880c75130894ae12306032718a18aaf8988fd4e02c923a5554b9386293f2792a3e18a730c58ea4b4b95c1497a26224e10dac1282b0d3657193784be972b0823858a3b0aa1c4f225f2b649cc9e94b23e4167a7395d16469d)
(br 87
(br 165
(k 7 5 11 0x3bc7084f512e190c5c9e9359088f4d65a22e4b5de8976c6417479388811e4afa6a779258b9c51e2c51b151175a88d5c84088bd351eb5112e19087f2342d64e11a6512f3cb16624ae2a8f648e908d5c9231c25d8c994194ff2511a49662c54ec2448e6a44c90c5c8bad4dd74c0464847c66422431949ea62742a8c2b917223e32204b13f847a6afb08a47ae4e2730714c923102c5246714ec965705)
(br 147
(k 8 5 12 0x23c3b11a20a654e9bd231021cd121922b224ba2e44c8fd449ccf21e446503450e246ae4448e69d82cac2a941b186484b5a9c4e60c59e882cf512f91099e8a54bc8bc86334d22e1c64245d2118a316133d3c87cc842bbbe263e4650717ccae0b614e81da733ca3c9a8798a83c9c60a890b1b1a35722248ca0a3be269d0ef4e88123c484ca3e5673be264f6329d2e92b8290c3e52350e2e45dde105266b367959ce8afb)
(k 8 5 12 0xfb89bbc3f84d4e270986464bd057dcac919537d8fd1fb091bb0595a647d9de628959cc8d8c9134641cd1321a9a0444cdd4147e9c4e620afd9c838c14dd0e64ec8a798a888c551ab92462335344d237d93d1124d48138c6482ae462be65654c3f6262a71925a40839c66432b82976729d12d8b888c8646070d4e5a23ce1286445239686511e5d9a9c643177d93522f6f1f63ee6a991f645d132d30865247110fd8c8b188cee723ecb916248d171f6b15ca344edce7da3e2b63)))
(br 57
(k 8 5 14 0x5699f6192b24fd0dd1054e996035708f326c22e46e8ef64a3e023bdfa27e0b431821bc98c94c177c4c3167a4644f92da6d4caca0a53623615a87f2e5ba24a649ba7f238456b361324fd1539a9353b53f051de3be8a47a58c112a47c4418a9d2e84d2b45aa24f245430531a985acf52db0c25114a82272d7ed147c8c584a329dabb243c9727cb74316be304f98fc14df2b089848dd2a97227c27e0a13f053cd448291e4653eb5143829174acde2627c8dd8aa55de214b39bcafc8d3ec1a28225826f0f29f2561466a45e5e144ed4fb84264ca1e51215d2aef17217c821326f1328f0c1289325f329543685d254be4850595919174957788f4ac9f5a8ed48c4fc142ba54f27110527cef918e11c44ae0a657cb153afb)
(k 7 5 11 0x6e84d194764310560d2c64a0a465010c1afc167641489c0464a02efa5d4c58e7616b0912b2f8c449561af9de8b996968f0b54fa5616a69119416565f22e24b2b10595a96be65a58793a48ca2695a4a112a580ad48c8957784a8cb0995b241a4ca2253e0da9eb045867a18ab09a4caf995c14de42477c04404ef328ee469d))))))))
(br 79
(br 90
(k 7 5 11 0xd3308e71b082b064e494498d871213254e860c15094442cb840b27f125adb4c40692e139c6c34ce1afa767a1c484bb493c8e0e950756e93216c3cc64378b6f7838ed0e699318819e5c2374446327969826a36819cc8e91d6786d3ec64818cf2c2f72dc1ce28f)
(br 105
(br 78
(k 8 5 11 0x518dbf47e9e476c8482cf4858fb7e9da1bc7dc167a9522e45e3e7d89998898945f2246710df411f28dbee0ac510b7d882a24216897d974a225446d1e5323e45e968d91b3de4e2650a7712d4a8fb9a848cf60a45cfb60a24df010ba1a4de216ed216773885d05382d3c2460b3d105a79c4858488e26f0f913fb0c8ce23d829dd8a216ed082bde46771623ccf52b2510b9a836a62ed3890b3ec77bb47790182abd12246534777ba441ee9191c058b19)
(br 71
(k 7 5 10 0x3890b98a332f0a5bee172708cc2e0a0e32514b197b9b48881b93f8dc0cb624e28a29c0e4b1114b197b89aa932720b010ed4acc420ade14cb60a520c1495a7c947b83a9b4bb1985a447d882c6d2f14f819034167a4327a8cbdcde3ed2722a9e8871b0ad93882a4b27b7c2dda27f251daf71f698a2482c644ca7e3ecef8dcf62279)
(br 99
(k 8 5 11 0xf71ee4111142cf729a6442c4f646f780837bdc97c2e4a1ee11cba134df0112237a9e4867b25208ed48c858c9f448488911859c66242c3de224592829c2c58c6458a325f0185db0b588594d5ef2542ab449e163f8853c85262f217d87114a214f2215ef498c92722a7f24684bde02890999d896a46021e52145df60ed45df70b2f87e8fd9d9fc84c2c98bec85a2a528b184c955a0e72124614a2d9233ccf64af71097da02424a08f2ed56c2c8295)
(k 8 5 11 0x2640a64149b3d9184d12348c6622374c51ce91379f4145623c87d055889da714cab48aa3e918e79a935174ad9f66f5681fe2e1e62a47e0a1e6b26f11545df282c8e7a950e20a582a14fa3bc29672294ff210c23f8fb388850e33f80c144148fbbe7a794490320a16e47011127f24a4163e7d8fb449151db219e9e52a2648890b214ba1ce91134de7d0a23c85894c768fb47e22714cab4aa90b47cfb3c8219e67a3ec588e193c955a134ed1c449e4aad0b247cf33d0f2213535690909525414709e67b5b17a54e71b))))
(br 110
(k 7 5 10 0x990298de4342ab47d8fb91891379f43c87dc543fc145f0c520be4de95058c5c85a4a27b111be3351043379e6060ed1db4583c9452a17197ba3c1d4fb1bcf2544a89f60623e71131544a896ddb0b7582d8ea712423150518a4f9c862a0b45938ef0df1f8aa255eb9)
(br 115
(k 8 5 13 0x48a4631491379f4609090df051e67a33c9ebac608f32720a54848f23152b82a322129524a1bc7d8cc16068f0de0de71819351c47486b7786f0d717426023ece36f4490312540471378fb1f2819126fb7c158a246450e2792061cc8bc0d8a40e0e6f4aa7448c6f4a923226061bc7175909415192463f6b210992cd60b0313584884c960aeb488fd24293c1493b141bcb785185cd60a9157ae44848cc8cfa55c8cdbc4aa6b05262b7bf4de27e2e6b7312630b09595bf62e4553524e2166a09d214a33577cf48aa460b93ad042167a519acc40ea8915a3b22a919f6af19848cf1cdf60e9414a5c593d2b4eb8facf3b0e622a6f216a5a493d2b66a45482a94cf958fd14b2b8b90bb3d2c828fa14a794a81de6a915c93d1dd3b3f18a74856cd67e42ce9578ad3fd6e4b1b)
(k 8 5 13 0x122c718213a6b0eb9ad06021f6325511f4952afd1d6809014e89d059398bd2a7f1ee1229512a5b6391f15334c953523e3f52a247030ee6d92a44475197b8ee4943ba643f92b3b93c053ac504c9846b1324a9fd8e4791941cc1057b16ba774e9c4479d612238d74eb4e862abb1f5795b1fb1f39ae45244cba4379da06f35a462325389491c44f6b69d23d120c7afc443a64e0bec71cc4724f2388a6429622929279e8c7a4bb483871748c716471929257e9bd2a4648ca4e466462827ecae2309044c46aa3a474c2e822c6923a67a4f48f15f438cbb4274454890b3f52b255c9e40924247a41d2727a74d63843f490bb65ecf15b270ed1de88c2d721de82a74938679c60a2230b8aae512af0c252c8bbf476c9c9e25a25662a4c9c5c9b425582a52431185b1cf2fb)))))
(br 87
(br 71
(br 125
(k 8 5 12 0x10108bc86964f0ea326267e93529e4f808894ae0b270c9388f92434d6155b151191259fc6da62b471105494aec665ed32782c6da6e99484a026ead4468e222522496570520a77b4e4e445210c938a462b6f1a625a9a865242b538c5ce648489a34a58a8968f480a12112b525ed3909014247b4b06516a264ca718ba5e731ba4fda6324e31521d6c9d9173992f6994f2624866b1729e2c62f15b193520a45e6a6d1179a9cc69a0a53e6b0912fa68d352cb45bd8e4c5de4b5358bc56965744cc84770810e72baf935b1881369c444d2d42513310ee7087723626ad26a76ae43e62614ac782c064f0b)
(br 105
(k 8 5 11 0x10913f9e9bb151fa2461331143a98a6ae50b9ac643e62a2e44f62b5b838b5858e124613251074beb620e9dc5442ddaa52d892c450909d92a648888985bb4a21012233ba3c9c388dd27f3d1ba4967f11adc1c54e0e54e330b5a909213312123756b070ea4e829a949d3497238c94bb2115384890c1c62c2c9792585d2c9e24b4725f0b399112368895c2d4f94c45ac1c770b9391122309222ed8a9e46e854d1242c48b7672ed112b55286ea648c85f1c692b5053cda7d2d4770b8388e93b27f43939078593f27f418da6493a3646d439fad602212f924f071bb1b28e9d8324eef985838b7636139a3c2e0f8b2422433f97a763743c87b3f8d94c9d93b97d0e4b05)
(br 115
(k 8 5 13 0x1214543162a485325a98c3988d8ac5c3160e89a1644dde0991ed165628b1d14af98b8992162e4e24f90898c4c9694d9ac5c8b99240a36123bcb511a7d14a9096a4f48d3ed862b4b14a49612325056e89130b617c92b23456919b2a9e39d162a2123bcdd32b242aa95320e25862e89194535d2456c32b5ac9c325323a5053e9213a4fd132256c552c164a4848ea4ae93f62e4d426b2f8c92192d343e92556c544ccc6131b)
(k 8 5 14 0x1151155a92fb1cecb18a58292d45445d13275ac2c1d240c266a2644958b591328d8287f6e90708d80a6485891a090b9291a7d14f858651028d1f91b42eee54c26b197ba347ba7ea9b165f09648328999a9031713526b21748b1206322943de4e6508681809548090227e3ec05928d22e13e02e15ad2c206123e8b92451109162c243fbb48d8283ccac3b88617479164ff4b1f28aa361fc278ee9d04f92a4480a36960576286924a912347b4b11a44c92c6d8b151bc2420a7f448795691324e89cef0eed076a4b1353636294b98e30509fa469642d139687cc4e4e27e77d2e36c527828b14e67d64813d22c51f24854a44637170e2415116294a7d1de113b798e76244244c64d63705b9bb5ba0e2731014490164919232e13893c708654487f07d13def190fb0540a956a5b))))
(br 78
(br 92
(k 7 5 10 0x7dd0e4e48ced0ed7e9ccf2650fb46e323edfa84b149c8c5278fb908fb8092138c14589ce20f253b60a2321c64b4b0ee389bc1c4defb296e72782f89597cdee726a112edb787985bec919237d9da2565f1c42e8ee38d74df0593a44536124f4e91239abec9a89194ce7092581552341384de8d)
(k 8 5 12 0x1fa76837b9dd2085d6dc2fb3c9191fac91fa1faed70b4c919da4647788b272ebee8a39d4311940592f79a9946992717c279ded38b88bc2dda1c242e6280cb485c9df6a5113408813f84d53940c4c718c8909c5d203893edf3f159389ee8dc74388898beb6b08717bcd602b51537d9717487124e839399a88494657191359589ca051b3d8993d2473511db78578dcfc1c67eb503b9bdf21a6532d67f41122237273ba7efb80c143f62e848fb45c7dc26b652cfb425de04893df7050de4bdf63246f3ee4efd10239e2f39898651f640b2440a1246448c2592f70de0ccd309e6f3486f40891bec3786f40c9603053b897b4c40696406466f03c92da61dc3bb4c4f0f214c9f2337c944150248e5a217059abece2c5))
(br 76
(br 62
(k 8 5 11 0x4d10b768676eac42bb25649a61f664c2cd3a286308991a4ac920e8ea464954b909bc82a358e3a4a50a7c05a685c1442dde69c9434d4a10ba7c060a34c415937792ce6364f038b264a15474c168a1f6b13a491848a02389beba46c158e42c48cf7648bc3ee026eb04a292382a3637271621ba49057889d255a2848dba3e51b7398c7127a58b4e4a2351f2566344c46869c84def911354c64cae4e34c58627531932b8db760a73)
(k 8 5 12 0x20a69cf4699d21d30b25690c14fd0dd2360a0e24f2126eba56a0e22732c4ce74514a22229602c97b9d2c714a294529062640480b7480d2d237b871071b3d2c37b7484b9dd20fb388fb698fb468389cca64f0d34088493467249dc8987f80a4248cfb38cfd2b82c6c144e21c46990cca09efb0cc4c4fd3b5925f2a8a4bdc9092b42492c1cde24b111352fa4b0991b2488a0e15c7e9c4533cb4c446aa1952542cf2fb638f7135288554693c938713294a7910b0c265a5865398cc899a66e94ba7891996833b21242d09a594b1277d9ce263eca5c26427bc9636ad))
(br 72
(br 92
(k 8 5 12 0x4447da723ee26fd1da75212263277e888cf4fd89b147e8a0c24ea1c4c52124e632e71f6297318ca343ec7d96e22dd89cd434ca26e85b0ed939d63248c28b9c3b98a444889bce2dd89884a22d35890b1a71f0ea4f3cc943e8793783bac71f918ed1c476a243b46f44c4c91ac5f64ac2c65617ddefb03b8beef58c443ec1a9beb2314f2716ec54114ee3f493cd49285f3ccaede0eecf47c47e0e1bca73b09ac565e4fc3c9be4e4fc8f98cfd768cf7d97c628d39c85d2469f9841634b9ec9eba4fdfb25b19072348924a7727239e8e39c5b2366a16c2dcd6565f85915444ac8cf2fbec37a4e7ec94e305)
(k 8 5 13 0x3ec7704507a3cc54a61e5a6891da184a67d22220b53378829be9e34cdd76cec14d923b8fb0b169992511a66f3e8c50e3133dd5b252721be4a3ee361fa929bdee1eec522644e222a7130ba9c89cc1c9cc2ea64f8c9394fe03050ef8c90b0df3b8dc54738e7444f71ce0cc6fa9c158b253ea04212f7628f7568ed1f5921f4628f30916311405a62b4c542cb17d94b4d42f9da7d9273ed5aa51097bb1458c56320e27906f2890956876c2d623cb4cc99288d1147d94b0b2461e46f929c430907859394959245443379190e323469f60ac7))
(k 6 5 8 0xc34b18b390c2464fe531119c8e118b1307f88b74c222ec52731f22e7f29924778ed74917088c4e0afb6290569a043bc3ca161e5da5f698909e5f6c7)))))
(br 99
(br 125
(k 7 5 10 0x495314d5fa82a424f11946d223684cc0437a44aa20b014844060a6d1014a92546480d3e0a919383260305192918aa94929fa44485a452a2448892213cf2430da6b9e8af92b0b45c255da5649fc449fbb5a67990ab44148d3b53a194ad15a4151a52ce24f3c83884164e713290c536de49505849098a9151152abb62e455052c6ed93c2ce6b1)
(k 8 5 13 0x7d1bc9a8de9d0ba848ed388b91da4c9c5620b71126a9d4682e9037b8495229d62a94df050369fd322444c9fe4a24e73132424f28d13216e227f56b2440cba20a5664a414a1c94a25d618de222ed11d48490be5114c890cf587071da3b4b9908914acc47b89129e7f6186d0ff4976c64173214e88cae4da3b50706f36b152325528914444be424862a88c1c8da2a46e2242d114c9431272fcb6120e69521285d25db3106bb79213e89aa4612455db190ed3c86d21636c9c3c946622e4991fcac9da79909213dc4edef0b889110ba49dda4ee230b48c955ad3))
(k 8 5 12 0x3cad49aa3a1e47192a321e44687920cf507b7a741277da656a125388edb7becb799ee709f03125959431f32b7383e67a4f62f477dc9d3a730ca44855113094c8890d6812060bd0265529fc808950e241e430140883c04dd24e1c60f258890523b2520f0120683c643f483c147ea0a3f5038c89793d3f20f0392944ba25497a4e7337ae53a475252043f492c1636206321fa82a324337a445aa0b110be46cfe3689d37c854ad3)))))
(br 105
(br 71
(br 53
(br 91
(k 8 5 12 0x8cc74989f32513f1bca2ad1ba928dd39a642a492d860e4c4ed10940507a9ccdfe10998ab6ff15b4aea64e6227f9b90715b092128acac26a99b0c2e4e2cf2b1258891b80a648a94188bb44ae4a14add8391b80ad67f210f99384e4f938c94b9959014967e4043f9546e86ec9e0214656734c92b16b191732552c1441444c056a378890de790de85568ed2d45ac544456a204de85529114853924249e0a226134b11a4053a3cc6c9280ee5146c6e024451d6e9cd333d)
(k 8 5 12 0x205f6465daa901ccea5f969071b5f624a4965f152982885134c55daad1f2978f9595f63f50515a4ce326976a94858859786d12242a25da244857d848cbc4767a0d2fb9f842c2e5e53569214bc2abec1c64a2172f8cbb5526311238482905349f281a445ca154a1a45111228c0c852455a1130120f2b115a59410aa1cccc8aa5707afc844948ed6df2494f98acbd526f090c051244490c0e0e20e97a0639c75ba2028ca243892b2570337c1c3fe3a1b66226b1927e4fc4f0544ae53a2071911510a7dc665f0b06ec149687f28c961642c81cf442e5b2f8ca444f51242c4cdbb19489152567f28cc4939259f87fccc224fe42cfc9590b379ec4427e7f6e89d5c92b2744f62a7f44c854ac3))
(br 45
(br 79
(k 8 5 13 0xda3e485c6522dd1150db43146622131b1ba52c65228906f262898a90b4664a4656a71119858d2449251bab53889bb746916a9985a9b4ae494464b5929b53a7115252a24bb211273b95a1ba5ced32f8c8e10dd8ca44711da899b8476825ac049e8e3259d829522c510a892065a9da7195bdc6e839a743763285808a51f3010ee134badd488465f62f8fb6edc415e22484577f91911d92cfd6a0ae95d0dda6d38921232714048c9ba1be7242606912121bdf6426068544c142d4ef28820ad4da21417d6b158c81b488944df312222de36ac9590da21c9c4ad6e4be365137c555a06f20a14a4a56213498cc151229e85266b52629b96b0b20a4c62a4c533889111125ad6642fb6e9e4848dd29616374374e63886dda49c21a4ef90e240cf32106e9c50a10cf31514b1b378433756a95)
(br 91
(k 7 5 13 0x36cae125042ec260688ab47ca74384da233157683fe333b5a88d9f55a1a4ad3f8769a53a2165c872dd1723b4e26d0b524f153890c9285cc1cfaad24a7c8b53b47c8b536c94e2495729d0faa52e9070f992994223251baed3286e9748191985d862aad3cc847ca0e042e4f2595c1c1be4af94e8b53749111142ae54b05)
(br 87
(k 8 5 13 0x1054551b0958dbbc2892f40876a74ad8ad58c83c164e26292d6e5ec78583b53a2764a6d0fa454fe77b743e9153fa96361f497a420e23d829a44aa34548fa810a21f54a4247d40d14a89151153fa964b1b958fc978b0d1d2f4160e416362330bb993314b2514b1b09a80826c96364067e4960f2127a41c9b2fad8b0abe82a5e121ac90315738a94bdf25d23639a565623741131ada4e82c2c408811f49b2f7692b37490902a55a98c8d888cfdf61bb150fb251728116a7997846cfb5693c4ee2a9291512b8a976e2495daa9908fb4f480a4a6d20292be4375da9ca460a57)
(k 7 5 9 0x12a46e023848dc050a6f2221fcd20fe1f513213192f25e909a47bc747b87934944dead17241e3241c3ec2e4a2e501494979257c9010fb2585d7c4062a2b67d92c1cad8eda387e4f90aa43f8f93e88124e69769f60e19ed6c57e1697bb42160afb31921105255da92cbc3de4b1d13d929217dbe4dea5))))
(br 125
(k 8 5 13 0x849b41bd3b210ee484db051e41bab54c9210755c9e53a4f09e2260a46d3a3f488c154a8516a42890c154b151195290b13d3e1322653eb50b91073ea02f912593c2cba1b45a9124f4faa6422d442a7d2a112488914288563a94082715a8574888942a7e0a63082a6212b31a4d3c8d8c71ba1e67a9f90cdc578ad988ad26a89416421129d27c3190e372fad8952a48c9155ab0e8e22b310f984cdc3e68e27cfb271ba27df2202f9929318aa541e4579941453ead4ae4a4d52d8ccbca39094ad19978a38a3cae8227e02f93764f0522a5859222aad4d69618ead26b61b18585db7b1864fd2c5253552ec35b97c861673)
(br 29
(br 57
(k 8 5 13 0x31a5456c8490c9c2b6432f0a20f321568c5152b997c643c81c6978549cee2dc5493e4aa4430cee71a787709592d3e02f90f22e96e2655a8089f2b436c665e4648c8e2ed4444ab0cb79bb744be9e3b436a655a132bdc8463cbca73118a496423bca484c6929f219e480c144fa562a53c3fabc1c60ab76ec6c5b83b6164be12952ce97d14be0432e8d4c3079414b74453e325521e55e7d1094453e1f55ec516f848792655e957c8a92b53d1191195a9c5520d32556c84314e305111414fa42caf569e44860ab78ed858ed1db215688d174b557a562b2b)
(k 8 5 13 0x13a52d1c6e89d2cdbc22aa59783f5729d3c9374444eb1441d3ab9b7cac5c8b91e8f21ba4566a52d3c215232f8292f90c2c214b2205272e47a0fa3893ea905154abcb590897c1c2e4faa50939de4a8ca7dee1fc6e9dc939bb0112f4f84895f472772f52c64175014c92f2732752c1e0a2bc22b3157ab449d3261c1d2a1bb370c5a695f1918a38cc42d60629457b755321038abdba4f49092f85c654b0513e2bcad528b5202af6ea563627c8a8e2b516aaf1193393e0f55f2f02eabcc516ef94c842be53e2144be72c52e54b0510a8287d52bdc5a87110946c7a914f8408e23d0feb557a565663))
(k 8 5 11 0x92a5a9d25f211ba4569e29e9f7691b4d50752c144292b2453e41c92a94296561c4a90da418ca7dee374929bb27127548ad1128caa58f7f1522792b5a92b9385106d92a660eaf90848a328392761a944ae4e4ac95c9d4a9f09983a56af82828a14245baed12242ab41baed4fad41f64a455724c43ec96b61228c96aed4faa42660e9893122a4cc1eb62a4549350ba6d8adbe56af9798c8ea2254ca0c545b8a96e994889baad92882a25372364e60b4f808af1721368f21067a795a959887ca742e642b71211732f4dd5ac706ec646ea034f8282466edd7ba7ca6495612336f2e45ca4f211f28a8f9a08a9be5224564f053dc939270714697e2a07aaf7ca565673)))))
(br 79
(br 57
(br 74
(br 149
(k 8 5 11 0x1bb0b13108b9be92b3cd582fd085d166245c9b9fb2d26e969317ecd58248c7926b1b75c242649ad26361bc97c964239c3c8826f237356091f4d5ba2d4306c2c723e47d092fd1647051327d8b630c4b6133739eb25bd2122e0ea4105b20a1420976b34537853eb62132f7bd148ba133791be4a48e1a689ad25d61bd8249c2367a2b26fa4b041fd0baa837a35fb61638dd2d4ad1ba3e8dd5aa46712b25658253d1f91a6b493168b15)
(k 8 5 13 0xa987560c6c304798d90c22a75609d71f02f2d9252627976873974b38c18496e6b0b117099849154264b45759f649480896c05de20357b0898bac7d9394b6024929325a7d6e36374a09f63ee623d236297313cbb4488c21ba5d2353335858dd1831b22a80bae3e772163747fa16799090b26a3ecdec17e90b236217319a8fb26b0b96b047688d9a93525b2192bae1211a2bd498d8fb7f98411f60d6e367d9be2aad1490f34d07f8092d0dea49214cc06b6c18d8829f237de491c848092582a748faae0c1a4d3eb71b759f73d))
(br 86
(k 7 5 9 0x44616dd1ee444e2eb084c963647d25759f438475c46aa7e834c642f8538a8f47f9456211fa2cac0aca2445d6145620a2b1444867d3ca1498a121c62a8590948c7dbfe5e10b110b73fd112b8eb8fc567a44460c25ee8d)
(k 8 5 14 0x7c9ba9921612348d1656f7088c2c42e4b2b7b92b2469d2469112d7fa360a711ee3de323dc8d414c71ef3728890c24c51ee3c9414458b377c8929453d23446b1e2a3e490927234e305223376e95705e484b127a214ee431dd6c1c64e1e45891f3cd34588b1a6911314e2511d8959c51b158d888a5e2c4a24ad1b3cc9495a5f192343c89b9274dcf3255b892cde22f92568c84ae4f054856e1dcaacadda0a2b11daf71f28ea32889e66edd85899088cf66e3765f5b232161a5be519375622568aa42dd7692d88c2df62174f48428227b5ba9d3c38cae0a4ae43251213b89092138c165610d1108890cf23e484caca29992d15d67d)))
(br 49
(br 127
(k 7 5 12 0x79224b52620a22da247d77931464e21f438ab48a84450b4d47ddf3d3c87d15b548f22035b2da264229238b144298647ce31913d4e587018284f4414ee4980d6c59c82a670160915568a59e8ed2b1b12f113058d9354ee2a11554a264222a7d122890a4a260a25ac18ccbcae0b7a267a8527b014440f289262ad10a98cf52b15052cb43cc551216b154ac8666fb)
(k 8 5 12 0x1227127a4c8ed298145621dc7790cf2858a91f4f4829db2b759f407a1f622855888aa34349112164324aeb3ea14f2ad1824f49badc2cbb4f21f65b9da7127e5bc060a8911a38837a34389093b562855687f174790fe315012e8f22d25e82921548779d4f2411867d90529a95121d6851823b5d6791621fd82388821fd5a3b1824264620b0108289304ba1e43f769dd2a4909bbec7d9bc1e43ca7f5b929091018dcfc99c9c2c50b157dcf49993322b0b3ed0b193e81f64a6d2223aa34859119e82fc44ed58a155a232c326642501adc6c17e6e0bb199791514a3ccc50190c2c889194049393c7990bed12c7))
(br 45
(br 59
(k 7 5 12 0x2c4c520a8d20a10b8297482892023a84144882c84104c30175933105829512b49ece1fa405f7339f95c7ea32123598291753e162c55241482cac828bafb9383be672b3f4fb1f22c5219889592c2d050e144c668a4844064f050892eb14608452090127f059ca4e958da7453cfe9987f0959c93f8a9533112a82c06b605120890aa458c451599cfdf6ff)
(k 8 5 12 0x4ac41656f705724af76385f46cf746ab48b8fb8c90325f190d22f2b880cf43858319b788c90995cbcadc84424fd95bdd8e40511242978b7cbcae4452199bedfe134fd484429e4adc140a54ec8666538da241e42f0f24b60b2fad842cadee1e42def93f5054283b2b080c0e421f3338ba36894e880c5480c8480842cf4771b0e242bedfe951220bb2b7b8a5484819ff153ac154afadc6c0e3156398a23661578c1528af14a3b18252b1c304f99ea743b2b4a81be2a1c4d2c108ab0442e92614aa94304e24691522aa522aaf4ac6d5a27e8ccec3c82ea952a7bcac7ba42244e246891242c3257179ea743c8929585d20a691793f14a4053b0529c6c4169214b49ada76ff1ee40d3a2767c895249854a4652134cdd127f))
(k 5 5 7 0x8ac6c7d9fe11b058d9c422b2b379217f87710182c54a58d9f41de1642c1bc15f689))))
(br 87
(br 57
(k 8 5 13 0x4088d389013f482c8d7242c7e9e47ec147d880c156a7144a743f83786f42c2c4a34592be4829f64445160a718db74fa26a39e7b010a7d54f9808aac6dbb0544a642d64a22f0b7d81f8f46f0b11eae41e8de2163d5cd847da0a163255ad16564148593d7d95b12fb79726315a6f95c541e923468ed31847e56ad37cc4be42c4695a3ed322132b20240d3492114ea4b03f69b1b8f81fe2e3ccac988b3b8656fd3ed5a485326f4483fa3f05090c7e0a56c6f80c6dba12da3a630b0ba0bae11c49612c5d84820ac4469c42e8e2633e85d37845cfe212b122e714868e4b0bb0b4ccac26616fb0ee38a75f295)
(k 8 5 12 0x929c4938ae1e47137ae433a060a58a44125829bd2212538c158a484388ed9cc15129d1ba21671236b13a8b115a2ec2c8a1c4de950848dd8dac48591f91923938b19cc152248420285c6e4a0cc42cf93747727829f532217053ac82a121f62b4507a4555a1bc5d2f85d8590941482ce499a3e48d5b1575ae44fe0a4fc9fd9e022050147e2a47c23666a0c05bb1b4a98c44848b74ba588b120ab511a6f4a88116242ce21dafd0e15a9c45a97502958a82f85290b83d76422350b1c482a825d8aa546e840974b14889592c3f2021be0a710eb45612ad4ac6cc20639f463ac4c2912423ea6491875a0f21308b58a85d294dd27f390ef158da54c67f))
(k 8 5 13 0xee404853583bc6c8288d8090a6b7f88dc043e64b212063748dc04ee53c8db76570539a647f9ba16b1b808858809ccd6b590839b75091116e81ce3685809f60a2024649f0512d83826f4b42ddb21988e10f98b97e7a0ee8bd7e026b4e9191fedd11b9891147dbb3f2621dadd908ed236619e8b540cac828651a56a6350d4a890ff4c84961224a7388a641fea530922799e8ff0e20ec6b7f9351d72539a6642ad))))
(br 97
(br 71
(br 125
(k 8 5 13 0x1012e45c9018b9324154e8916a2e4518596253c549b89929c414e3591619294f473c8e109d92932b1328a737be45467a1630b29e921dca7368f926b0b4cb745a84ec1496172415129d02898cbaa5428a58a8468ca9d24aa714e82a24b794ea395912afd8b8959a895232b1a6c548292529e9f7ea3241438c6453bf6924be4216b2f13f052566acf14e2d532dd39c6c4f8889fa5f4a849e0eb9464aa0eef91ac495324b38890cec35ae41cec30110a4f8670bf0152a0f1928e113379a8892368520a6d9386b4f8891124164e6d5398ca78a5409139889d8089d22a554abf42744ec1c4adc64e429c4de29627b19afcc41b4829c64ef92023690120a359b64ea513a4650a4b4969c5f253c1f2999693d849ce62b1328b14d4898dafd20f0509f42858cc4e7110898886d5387358c551ac7)
(br 90
(k 8 5 13 0x212cf4565644d2c964dc566c22762e194cf73d2cd62329f454386c233e6f0919e266124ec0444c2c2562b2b39c9c12d3a49493c15ce42c4b1622ece4859b9170749d471958898b867a64a59b89523a4ae6f057392cfe2349aa6e990718289ba7e0224ea5a7e32cf2564fc549e83cc7532dd39c6c2329d19e991199bc2d2b3989d26e9924a70a3224f25738a51d66e7f24a26719a2863e731b13b17a58265ba739bc2c7492a233053c8e93a89f9f44e9664a454e72b25893b9c709172c32b9a885a333349d2b2e86ec5e962351722b2b7389909f2ab766e730a592a020cb254668a277011019aa4b17b0867cecb0cfc8cafa13a6592c5e962752b213270be92925adc5dce2765f0a54ea12e79b9fcd703)
(br 110
(k 7 5 12 0xa7081294d626ea585c0c338c51bce626e6725873853c64de6752c6c388898586f0ce4fb14399c4528889e4e73716211305a89373cc2e0608c9ce6f0b085c14cea58da444967e01fa9ca532913170799ec866e46479131495633f1019aa42296333708b975f245d4e0ee279454b27a589511b61194a0931a58999bc0c81a961622f372944de0a4a94b39d4e2646906737292e75292e367f)
(br 115
(k 8 5 11 0x67905528a51515864b5f22a52cec194ba4159e8a88913a6552d2cd64ac3ba2a45509ac896a2a82be656b139c9c4e8a727a9d3983fa947c862cdcfe0e2cf1621c59e2733a749613ca594b3e66e7f07f328f93ca0a8aac4328911124dcca7fa8a944840ca7f9ec054a254c50e262c9444925474cb017c862a960e9d35c0c0c58a9cd4e19d4a4653a0de2c62a22a513fa9c3f4ce4dca4c84fea5089cd6128294a28f0367a74971b)
(k 8 5 11 0x6291252e2a7f0fd6386b8186f1462a8511539873115399ad8e9f0fd1958e3fc1adc33d8183858a6b448589cd9e83a74258b0a7b2b3984b1cd8e0965d0b195bfe060715892e960967f1f2c710b63a142571112e7e27df30308ec9d9e0e262975f2739b825a7467c049b8b195a36ff09f9fc451a1e4a513a52c6c26ea5276364b14e29c53c564e13acf13a4b8d9cc398a745636086a522a53d158da9c963e4468e23e6069d13a3e4e29114a276b28535b1cdf05)))))
(br 83
(br 125
(k 7 5 11 0x32b049eb749584acc70544895a14b3a5618d2b7cb052a979bc608fa374c542a7c2760a224c63046e8f24953a811fe4f8454f2c59e89f8ca148889f608cf928dd496569503798ea233d274a810b498c9bcf28939c6c84a2a25644c866e2148d14a1e53b60a54214e6899388d0859aa543c92d1c6261e51a632622365a9a88ad2e2e232416434b959ac3ca56737f8792344f51a1e5126324e4ad193c9cd3ec7)
(br 141
(k 7 5 10 0x115a4a243a4cecf1fe25892cace618c679cc33ce63b19e8d9b8449034dd9f5112f4dca611b194dc773b07142867c854b2537c144288d339372572725a4b6571913762a14e6494e912b7fd2c45ca695cdc48696415179b92cfedd2b612a254766f085a89fb1f1121fa991fa951db3ce6304a5234609ba6515331cf44d462d467a2549bba5124b1124650a95c7cfee7)
(k 8 5 15 0x214f27384ea046ea167a1f32512f4de4ac726a0ff259bc0c45c4e8ff2581b9c11b510ce314ff3781b74ca21447ea60c18fd4dee4958e650b97b88f9964e3dc4ab1cde43125305219bc0c4c44ed3c329fe06e710add0c14e91a20a9d0fe4eb9c414ff37818c12148aa358f199d84e93d678653fc0c404c14e86f4291a0c7938de852087f274cf202c132c149e93e8088d8187920290cdd273fb742148e90ac14e84e9c46ea151b19a59ac2944f5f2304f9359bcdd1f2608f91f2c13784712a829bc5cd840dec182d15ba739381860a8d18a26aff6e9ce1f3054e8629bce713560b752a730cf5882325f7fd2c8c98b371fe3e53a6f22a8d828cf7389bbfc671197fb049b9379a8e7296a6bfc166223fcbf37a89fdba6b8188a9ac9b88c9e6420fe42a548d8a87f1e41950b1960c158f2b)))
(br 125
(k 7 5 9 0x14c3ed6c46880a332f233493e8774ab3c0f27d4283ccac3c9aca29dd2a22a6b07d3b4d73d28a375da77c9c9c2266a8284496c2247393dbcae1227d24e466962a4b6893583ec1444582954684a91327060c9c8249d136f1273ea423051939c2c42d27839121fa88a54938db0512b25389acf2c7)
(br 110
(k 7 5 11 0x9ea334b27a4751922a8ca46965b03896e0a4642a915ac96cd6b912a448889248e8fa4449351359fc14c9b94b0fb3729c2c42e6e0793ec1474862bfe968d8c83fcdc2ab379a8957fd2e7a6b2222334b182444f33735cae06202b0896974c19e8ed8c9ac47e8b0b2961e485cb4c19b84147ca54df4521cae4e73)
(br 90
(k 6 5 9 0xe67113785867cdc53125398ee368524a33c5b0b70b3989d0cf9bc6c428e11c35b8d9067a07167c942ab350799bc9ece237258a9ce563fe0e95)
(k 8 5 14 0x3047b97d070c19e9d2306377d0c17b84e9c4c13586b1d303958c58dbfc4298b11112359d3351f23b8adbde5e10a46512f70c1448a67f9b831cf41652a7f1199e972899d8a514b030b62258213ce21c58e18c639f606910894ea6e2542253d7c88960a76763048e9358f93a89ad9fcd623e7313b030e62947d35b1e5623e5912a2550b150ee9db0414cfe4d43f94cb6898d81858e3b2324c9ac1c4856786f7c9cc929250e22964b2b7e8a5304609dd0720e84c949b93247d833d9390729616952361517f9acfe12781ba42f8e2296f7a1c64b68910b83840e325b449195248938ae4f24544e92ac11720e7379582da263645436b043dd8f0737c444066a476ce4dc71a891d232f70c180a2a306326ba58c11cc39c0e560f729d2c3b27e406b65b8dbfd1b05))))))
(br 79
(k 8 5 13 0x7bae42652a5c87d1e4e95b9dc8889ac6d2a44572ad0f221602242510434850a79404fa48446a4b095c91742c426624264a42e5a6107f84846c064f231f24f6026f2361bc8d8092d23613354ab9c7492b388e924711217092469e8e795c6c8d3e896a6b0122223701444e32522213b019391b3d22a11ac184a232b4aad41c4f21c44d52a850de7d808b91f41f56a222513c9c64a292790519387d46c0408b0ba78a22a6a1c9c4864eb70acbb52a713cc94ee46cb907f42a4b7906f5396a2347f7486f172b792a767a1ce3ca1439d6e7d1622def248ce2e916a3dd113b4f23f83b4f2222c1494df55938910c7252d4e79a837c451a950714684eadc3c8c27148ae65705151818e74549511a3b4b6ad0ed2d9ce778593d10a3c80f32790a9d832b8283e87d38a4572dd)
(br 83
(k 8 5 12 0x2249588929e81904a7cad6e85081ba4fe30460be52a54c48e073d103251822064b2b4e9349b93795881af9530abcdebf2b428814ec4c18a314a0ae56f2b2560335ccad6e2058b4f3794908993a92e9679e41bd138092b3a50116311125818b18f8693291f959c52a22219cad012024d488c5dd34f10980b3c74aa447602349c512b528a07f82d148a29f0106f9598a3fc166e202959059b8959e6426f080ba4f737aa44ad6e0453793c1be8a33269fd122aab1202c51fd2add062974fe3c8a932884ac505a78c55149ba9f0595838a12b93141be7b0119e1bd8a4f602810ba20ac59586b10562a025d329fd3a40c96c0490c14329fc4050224a6f3fcd48f87ccc67a4551f23e7f95b152a4d5151356ea3e4dd6f3d22e305413e43fc249f13040c066a20437cd4fe9522a7919e33e368186f0c19e92a7f95c1512e7)
(k 7 5 11 0x1218daa422e899b889739116e9012028926e2225f554aaad24a44b9e4225add7486f11ae924295a9e531dc3587d1de36c514f959d24ac95d3e362428d8456088d84cac46c0e6e8982a6495864cc51735880b2484b9ce9c0895c4c325324260610238cac77c0c158a9d)))))))))))))


end OMA.CellWavecc69d6e5

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H3_R9.H1 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=false→c 74=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 noRed noBlue
    have hn : ¬ OMA.CellWavecc69d6e5.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavecc69d6e5.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWavecc69d6e5.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavecc69d6e5.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
      · dsimp only at hq2
        subst hq2
        exact xlit7
      · dsimp only at hq3
        subst hq3
        exact xlit11
    · intro x hx hbx
      rcases OMA.CellWavecc69d6e5.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWavecc69d6e5.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
      · dsimp only at hq0
        subst hq0
        exact xlit0
      · dsimp only at hq1
        subst hq1
        exact xlit1
      · dsimp only at hq2
        subst hq2
        exact xlit2
      · dsimp only at hq3
        subst hq3
        exact xlit3
      · dsimp only at hq4
        subst hq4
        exact xlit5
      · dsimp only at hq5
        subst hq5
        exact xlit8
      · dsimp only at hq6
        subst hq6
        exact xlit9
      · dsimp only at hq7
        subst hq7
        exact xlit10
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 noRed noBlue
    have hn : ¬ OMA.CellWavecc69d6e5.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWavecc69d6e5.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWavecc69d6e5.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWavecc69d6e5.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit6
      · dsimp only at hq2
        subst hq2
        exact xlit7
      · dsimp only at hq3
        subst hq3
        exact xlit8
    · intro x hx hbx
      rcases OMA.CellWavecc69d6e5.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWavecc69d6e5.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4
      · dsimp only at hq0
        subst hq0
        exact xlit0
      · dsimp only at hq1
        subst hq1
        exact xlit1
      · dsimp only at hq2
        subst hq2
        exact xlit2
      · dsimp only at hq3
        subst hq3
        exact xlit3
      · dsimp only at hq4
        subst hq4
        exact xlit5
  exact ⟨comp0, comp1⟩
