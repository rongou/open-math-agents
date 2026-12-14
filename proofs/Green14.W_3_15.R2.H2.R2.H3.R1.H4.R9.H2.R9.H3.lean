import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWaved8ff111b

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



def rootR0 : Nat := 0x1000802000400000000000000000000
def rootB0 : Nat := 0x428544044000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 82 ∨ x.val = 97 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 98 ∨ x.val = 90 ∨ x.val = 86 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 110
(br 108
(br 124
(br 137
(br 68
(k 6 5 9 0x3cc51ebe9cb4c18e86b724e2dd2728775286d3af8d3116f308b22e6badade7f450f350e7e07f9fb4e571125628a8b0a345ce45de5e860c67f1337fa8c9caec339654cc99c3c3fe7397a1a2d6f1d)
(br 63
(k 7 5 10 0x5048b9517fce456e7298931a285da2cb313f31ac44589d3e966799289909e495328f12127f2708f9ba7ed37d98ca62ec7d97757099575164c6a34b0f222d6e2dc7ece6622de4622e433f13f48c3cd2c3ce7efb1fc9cef61137698a312f213b8a29457ed851622efd3cd672b)
(k 8 5 13 0x41c8f20f3f09709790a3c5851e559fc94586ca93a562742ae7f2728b2b9c85d19c41d3a8f0774583ed1d2e22c9ca5ca114345a0cbe2751f3f9288f18c4588b10f2e9e5061851e1ec9d06745a0ee66510f59caca99e627ef32e93f14695974c622ca88ceff239de62fd1372f82fc1d1612945c1dfe47492a761333311d02970ce8e9079fa2cfa12983a2c459333f418b7cdc9b92f3f137a38d6c709d7e84ecc67209d7ecc42753325b099463891204f613faf8eb212432945c1d1ed306713a8f6994622e214c6d328cf62057620cd31773111e23e7f2511747dcc878de50d0f2433f22f3347c1c7f847d7c2ebfe66484ff9f9dd16b7)))
(br 81
(k 7 5 11 0x4cc8906326e6f3909b3ce6292844cd4939fc4e8929fe6e9b90c0ca884cd1df649c81cdde640c0c72d9bbed1e4ec1219b9f5359dbec2042aa7d90a266ef34f8968814ccdc5466e99cadff111434cca3a665a26529918fd1275ba253e3cd2749448a7494a863589b4bc851f07)
(br 144
(k 8 5 10 0x7708b3b813d433b4dc0c929251f755a191724a1fdf74f1f70f3d834d133743c9da8634eb6fb47c44b703c8ff27b79251a6fb0534d92d555132b9f827d12d32de49cee1a737449fe2e26d3128a9a8514f2892229f4dcdc216aa9c9470df6f3f8aca8b274fcae06f32a6a084bcfe8a1bc2786f25cc28f18e4b9ec3587993e865055f928f3a2a15361551054199a2c8793f99aed6e1175b51c44d3c9991622d6f3f030a2cba277061ed291165da7a3da707)
(k 8 5 12 0x1a6f3116ff1fa1165f137218d69f09d699f69b9fde60eefd0fe7b1a6b704f9ac14d667f798d35bd241a6f395a6f6192c5c9881fd26bacc5fb0f0d34984daa30f9d845cc73709d8b845e6f3f27607254787911e7f4956e07d9cc942447d936979f84da5d1e49c968b3c1cdc5666e25eaf2b3fc440be81698939021226b3bd2c206973703bc964efb1664ecacff177991111e9396f2501f67f11968972464a12f3f2530fb198c26d2e246b75d9de0eb1))))
(br 144
(br 136
(k 8 5 13 0x27c97897929dc92a04748fb25b3751a242ad3f21e2ce76792982ad8e40cc7479174fa14ab2713e4a49393c7da3c42a7e0e27de627697063d3e768f27e061e426f3bb0b1c63ca61e9b21e112f351976b71379a9358d89b13526b378da249392581b3c958939e66e9f112495664952b4fcfde646c31e5b3709f9ba9f351121376f63d0df626c892ce1e7f0fe9783fcfd8e1360fe9b9287f95bcc4792f51bed3ed30d315651da73f958a1cfe265554326c4fda72b9b89b0f93729e28e6f3534e0625c5065b3312f430e953ee22aae99f976b72aa96a52d38390723c4dd1f351599dadc224ba67a77431375bca61e8b)
(k 8 5 12 0x137073a427e06a311b28d1693a1f291335b84da2c6993b34e9f1b81847a2c2a65d45adc89ca61f1d0773fa1e1dd198183bc9e822068b1fe6a2cc408f51fe6a8f8d85dd1c97b4e0e1a61a68b116699fe9a16c205428b9ac0c34d17077491d17627c35a3d1707119a690a9284ecd69d59939272a6c044790144c6d170f5bc5c1129d6988f11b74a24fe1a72b06f1febe9b11b5182f9fdd289097b18de4acfe1fc97679de0624e4d9fc49d0a4d95f0cf9ca74ff0359849cf25b0b69d28a80a6a8ca5c9a9075b92f203358ca8c81b4c8b89aa76de45c4ec9e024fca734df67f4f9172674309f2d9a634d359b971256d34d68f0320227ed34ae8e154d31124293b6d999474cc69cac34e8e99ddc9999f43ac9431a72b94c1d16f3))
(br 154
(br 81
(k 7 5 10 0x9d8cc04b7ace40c4499897bcc2d9d4235e71da588995bfcfb09fa792315631cbc99844bd6731d1f623499a6e57117fb1c408f508974c44ee2251948c48e9e5b4deea4cd3723474a8eff28b1d08d9bc451627c92a053a23c4499ca5a8e4466e8b1472d9de3703)
(k 8 5 12 0x8923c8ca5c7e92b4c89925c449ec8f87b1c698d34e8bb4493e445333fd8e6b1764443f93b0f5b91b11ba49fd1e45d1924a7729245d11a7891444b19eaaf8918bc94ee8f8187f08d994feb759ac49d840a7da64b92746c40922b327e9f3f91b28650ca1cfec650e9f174588b117178082d9fc57e561432b2ba89a188926e1fe86f39f8224ce551062934b2a914226865b8da2c4de2e4ba7dfe1fca709da674f33c649591b2368b127478cbfc40847954d31661ed1f3b4882ecc64d9dc4ca9e814b93f4dc3ba242ce6f4f132933f84fa6d19256ff06f8d91b370fe1fd1a1fd334f45c44525712a8a727c27de73f14f1b2d9a60ee8f14ed326e224245664496e7f5b1131b3f95b2b71b07792a8492881224509127b2d83fbcc12e6e8f32d74249428d45c5e06e9))
(br 64
(br 139
(br 116
(k 7 5 11 0xee47d3d492441fa2dd064a05ba3c6491c95230306b538a74288329c852f93ed312b27f4315666256ff41e524fccf8c88ca5683ca5fa4cc53c46cce9aa0bfe3a3f48cc0ca192a2c4966e23ca0c9444b4e9624a225a6ad9ac19e9e1951e475128b9f94d0fd35cfe4e1ff410fd92d26367f)
(k 8 5 15 0x24e7b24e4fbcc87a8eb7087c656e17d320f6f51ea0b33f94c863bd3c458b329c2fa84f653d6e4727dfb29286465437f84cca6364048cd144ac47bd83f8d6454fd35e71d0b7b2a9221e2ccfefd0ea9911687ade532511246489338a74e895a9c896989f04c96f8f27cd646cf6a73ccbc4184960f651328945850a2c33a46832781f45f699ee5e112d32dc7988e90682266528b7f894c652b1e688a24fe494ab24a22d126b1133747c4c34e561a71ba787dd34818a73fc950710f5991b113d9072ec43d76464fe8d21e9d5b919119a49fd1eb1))
(k 8 5 13 0x869734c3ce96116ff41dd2850445fa472342363a22e228935a8c404a88e99fc464e0feb125680ba6361fa7f1163f4ff3f8992916f1d0fe1fd6eb144e1eb31131332f87850ea26987aa6e571d0d7191a626e52992261ae33070d60fb4795943067979472b25f0f94bf5fe10c8c9fea7089339ac34d0a24725999f64ad337fa8c9591e28c959a693d55131388b1c1f451d375186774bfca3a8a1469f1d251d1e560d6a7245479bbce9a1fca784bac60e8cbce4a1628f0c67aa8c8096289880a35471b232808234ff4f5883ca3546f38e825e764ee4a7b07f1ec8f33c64266ca1328b26e8f44c4c4dc9bbfd3623c671f63222c469f66744a8c9383ed1e3249c2268ed39592b0fe4fc9eaa4cc27d4f2792ba62303))
(br 164
(k 8 5 12 0x8c86b3ea8e069f1d2b30a383967290a38c874a83311231173751e9b198184294d87899c8e0f2f09b96a52272518ca8d8eff2521fa31ca6321634d1372c69b1b28e1271fca36551c4ae8eb1a6c66062c41ed1649562405d31b59bcc7e8a12dc4594243d6f259485393b4795f34e0ec79788f11e7524f2509d87acd621257e87e96c92a367748c0c81b4c34d3e0fd92acc928fd8d9de067f2664fe5241d2b0509ecf3297e83e8ef0392a2dd317)
(br 174
(br 34
(k 8 5 12 0x81a8c838fd59ca428e32044a8c3c8693f87d45ba6334d818266630f07b978891e5471908ccbcf23f43cc64fb2963bfc0beff8c96614714ba3cde9b1981bcc1127b638b727d3a0b787acc498d34c92514f2f3db1c41a7cf250c7b23292adc7e9397fc4c95a4a8cab20f31910799bf441b4e52e9458448f3599ec8791943e6eb71fa3ce53132565bac4899a622c9cc9469cc606e93fc5c1e52e1334b9e51a247390ce4c9133f3f83fadc4486998cf24ee06a34f83da4d66112990791dd261e5320d648d4e4b512793dcbc3189f9d8632349993e97b4d12a36384f9fec740c1172e74f3c886660f2215567ee92068b9030d35bc5ca1a5250e6695dc5fe23295ce4a196e899fc4d1711)
(k 7 5 11 0x7ea8c18c7951c440b788cfc7f898fd2571187acc899e644e6248e4a28c7e9121e43e9fcd374d3413f0751c8c26e4644d3b69c9623030fd3f843cf62dd3a7f59895b4c4eda6794f92521e43e4b2911a34cfa266b21fcb6494994e895ce4f31257e9ec9296644906b72088907b3facc5bcdcf3131a62268695850b4e5240e4a08f3294d3eccd2520e41e57297eba51717))
(br 139
(k 8 5 11 0x16e2dd133389ca330343d0ab310f3d84989e11b0f35cbd0a1fe26495a52fd87a4c4be1e7b3cb1c3cda65b93a3a497b1c9da56d342a7c46442a7de64b496c656e0f695cb43dca5fa34c7991d4691da193c16e2dea7398e87b2dcb7d4e5a13f44add29a2bfe26112550d24e4f64cd6f4d0672ca699c8690f67994bf5d28b14d0ca7b265e64b496c656e233292572d7e8798b29a6859cc74598f30ce69bf5165bcb47e92d224b35bd16262dd621174d2149492b9cbf5d27f)
(k 8 5 12 0x29a25c1fca2a37fc6474844bed461e52f7ec44889fb0703fa2c08b96a0e22fd8988ec64b144e1e236fd1fb13111a6c3e56b321e4ac3cd2c45a56a38c9550993ccfe52045b4dfea38e844a7c4fbec95bfc959558391d5561f2f23aaa96622c990d37fa8d131388b1c04993745ba410a5118d12a37f844a8c44cac22dfea7cdde74d8c939232465121edd34d55622277191a632cac95c6c9984b9a6859f89c9fcd38dc4c227393f8892727fa7a8e3b03))))))))
(br 148
(br 81
(br 59
(k 8 5 13 0x12f4c52b2571b14d0a7359592377c4413ce9445df132763a5365d83ab945fa4d323e4f341c4d4be445767f1b614576b71d222c7daee22ef448f449849bf632246ef888f92ba71898ff2ec8884bcac88ccdfe83bd47e9e6256f983823a2623633387fc64999123fe4622643071197fb6c558ff88932ef9691126a99458388fe2c52edb8d98497a3631e222c5e62dc5fc44639ca5bcbc909f32789855d269f83874d246dc64395ea5b8514dac4a68f9389337e888bf672937f92b3ec52dff190ff96c4c4adf691c45de79)
(k 8 5 14 0x1f46389b136cf459e431883b3e720e57fb1c3a8e531a7ce28909295681162e57f8958db9687e9147ea0696ff8c82b87d102571fc9e13a9ccd6560fe891e51611e2044795ce22c4409e4ff4b2323f962976dbfe364acc70f2225214ac38d5d3ecf83bd411295bfc95c3d0243c87a24f234d27246136448fe570f7787913679a1e89256096a266a5b83a7c3ca360a739959232769593b9acdc9dc661ee524eef6788790f3c92f43d12c72421e487a247eef5dc44778a1b94e2112ff8c8f90fe8f2728987895c3c2dce48f12f41c899b636e56ff0b646c3c5dbbcce05a7143cae1a6223198795c8a896383a8d31ea247d91d232e51077ec8424a477c994d641d4b1f6d3038cadfe83afcae20e471a73920e1c626bf2d9e53e11341c8e510ca7f20e4461e3fda625689a1f1177a251693))
(br 99
(k 8 5 12 0xa124c24db607b2b919879133fd0f9ca4cf21018991987b6c4d9130d39cbfc4dc3d262848cbfc4dc3d4e7997a6404699cf32b09fb189fa5a5e937f87d9ac24c8ccb4fe1ec8f50d16db1367d87dcb44688d3dbd54e4e48d08e9cb6d26798b816d4e1e4bb6da845248ccecf20fa1c6cb19132524f29ccadb69387bf443d7627c21ebb3da24d624c22c91a4c8977927276ef879ecf209b9d93f272ff242226c70f9593329e4c93943cf72b539e41127b87aee5e23e2711113459137f86b0d39589dc465a4ac95c44ee2327c89dbe4b671898379ec27df2712272b909e5264bc25a4b93e421135d4b50f89897a2e9325a2792da1c8425b4390be4f27121e2c711979ed7707)
(br 93
(k 8 5 13 0xf222444a42794edde45c3c88850cf21deae4fe5b217c90f45c22e1ef93dc1c9788b286a7c5dde0c31729b0f11b4b9c5b61171c436db222838a112e509c5b74f40bf44687790f839e43bc4b642f93ca6c87921889217c83fc5c20d430f6da24c61de1634f8ba2641c27a6c87c94f2a114e4d858d3c8c9e61e224fe7287da6c891123ca85df114083ca73210d622e909fcf28321e44e228911190bd5160fd90a6c18536b1162898c2a11de22c288de3886b889864236c7dc44fe891ca779074d88bbed072d812ce2893f889c04a48ef1de9bb6bec2f88b27c1e42793badc0b797b6e2633e0ee9)
(br 75
(k 8 5 12 0x2034f19ea119e49ba47920e46423e8a23e6707928ff16249c1c9dc3d7e16222d270790834d43392748c9169389be424e1e272b107f89a66361133fbfc5fa762643da049094e570f8881439fd5e36ff74b942fd130bf7cc1c7f8552760f2b09319ea13cbece29f13f589437489f8c9f613ab113a4665e9912680ba474c9e264644b44ca9dfa525d218c589fc3f942e90c2102f54ebf6ca267351437a9fe72ff8d826d3afd09d4c89d7e8fd1cccc58a843fa3245830a6430d5c8b7ea4e1edb)
(br 105
(k 7 5 11 0x1071431705160e8150a0c1de90c45029b0fd06744bee2e7a85f39490a7c908a127dfaef88a9c4ad19484f97ea4c4cdea44cfd13277bd5020f2fd1271707dc856f134fa74589ea29e22224e90ef88ac4c63fc3ed121ed3616e74c5d3f1d23a48f90bbd4f11409213cc44df6b7222e94f9fc23e0e1332d899213a43ca85268b)
(k 8 5 14 0x44c8b94913744a6aa1927117fba47fadc899df27090a3c53d067f6d87f16cb77f850e22e967c6c8d893226230f07b162ff2d826502f572880a432d44d6611f2d11e5b8437ebd5b63cc465e613f190b333932931660b6db4093ef57ec5c4ca5b132267d8f97986dbed197e9171f244d3ef30fb8bbf4b727149484f2349136d81fa5b8ba04b310220532204bfaca4092dfa0999ab95fedb7ac6cfe07d34bf48924a106997e8893fe36db0b649844a665b134587c9669b1ec409663d96c112b74c8997ea2c17e7f4c87b2027ca65fa4649587f0fe7b29252df2673cbf56645a4e1e9d))))))
(br 128
(br 69
(k 8 5 14 0x13290d3c4e69efd16e2de430f090a2481a66371d176469064885f13d42142691e5073d8770d67e89aa0f8b48942691b683a251e1274f89abf44ece45d89b728899ac861e3bcec87912f55b91b2062853ba1c4c87820d3b357e93116f398db6d33171358ca2644d6e18f13839170797a81125b51a274396b94296f516e86468894b632db8dbfc49e2643426cb7035189b2dc4f89d9ccd41accf8c9e42ea264246c8b84da8e06794691325a33d334bc8686f309747a769b88d2863a24e46c0c46d9e977991d1431b7f86dcec2267223c919ac0e2ee9)
(br 99
(k 7 5 10 0x232db39444e5a91072a4e3221f193d936790892653624d2d8c893a332d898f5878790e591a828920624e1e99232729231270f9abfe72a303ca4c2a8813ca5ca49430f978264fe67049c865e12fb1d3672798bbf41ec4d9e44da8e468992f15623cab28522670ff27d2613f214d9e62f07)
(br 81
(k 8 5 12 0x9926c7a9130998dbd4c6ff1214787148838a374f748610fe1961a7d4c88dbd427272d3c4ce730f9ac0cc6db08ca3ce911a2366a8db3e465dc988fd9081fe8f378cd344651b357983c9331b8e88dbfc8ec0c3f9fa475197fb6dea811ea394969fe6b1ca8f48889a46e57491324293a32465ca910f51e65b38a75121cb132ae40c645f96e52c91c0e33210813586b908e51e7213ed6449e431d3ca7c86893a7df624e8929e93a66061fb731233f87f23ce37f02dba6462463fc6efa1323a4a72311944a7cf34f1fa4e6460f31d97bedb60fe49c93cecd6794d4266e30d02d9e4d61ad1e5f8bf2443fc6c536328dd245f8fe79a7c0de6079978938c971103198db6c2656e89b95fe77)
(br 93
(k 7 5 11 0xe91d281c7413a71408a114f909338ca05fa3943c887a663f9e490bf6920fd4dc3e76815bc5c8785143e5e091a4cd44e943398b8672732f8c828cbc2248dbd4ff170892768350c3d6e09aa26467f0b7236fd97c4dd2db)
(br 75
(k 7 5 11 0x43c96d0e36e5040a1a998d890c4dd31d2664b45368f1b3b80ff5f93a6c3d99e26ccf9097f3b058b3e8f1b083c869a3c87946dd22373786a06064b4969d48ca74fb4fbcc4662612719878275330d23281273030a19989949a6b0f7e8486af130639bc0dd2053cc532a0bf429e9b191ea536321d5d20e596d0c96c65414cbfc74c7636db)
(k 8 5 12 0x464939031dd128c9031dd194cc6c0ee933f9350acdfe6b1781ba4728db9688b85fa3db669a089b0f24d532f51177aa043d926102b77aacc1fa4f4d83c87922bf526db0f52cc464e2810f226ca69e502fd8b84e4f2936d96e1e43d1b21f35266394448f54cb6e36ff1333c899bf51b7ac5c939354fbccfe4851b24e17e478b69f838810999a88d1353fa6d034f099a684cd3e6a2974d4d5673909e4ee3247a7dfb1709ac64fe1fd7e29c5f8bf2da6c538fd8b93322f31a68bf9a9fd020908fd7e712427f242234a65b4fbce069d))))))
(br 103
(br 81
(br 129
(k 8 5 13 0x30a5cb627563191ea19c6b8c86740a6496a222372d1fb11a488dcb479a4648c5ba3c648cc7458c448a729e4488458c638a4408d8dc8c9a818ca3c0b71924f1d444f2222797287124e7927616e66237657f91b186231940afc8ca4219d020c68b13540afc2361a3fe325b7992b0b64341e4c5a9e5b9dc663a243070729ae77194ae469f12b28828c3c5b31a2e7211e29b5da4a04066ff8c8c68b8d9212434913f392425fc345f92da6c6427e82a494f95bbc125027124e10a5c6732b5f839657338798e2289)
(k 8 5 11 0x23d0f11af30672771b79c444d91108d42ba42166f1b7988987888c1c888f29b1478882d9371183a1e8990a2c112858687924e898888b2324f05b9a92b46d5c23512224712350b2783a7c1c68649898a6c49879225eb339c92d8d89b2863ca2d1b2a229cae224ec95c8c2263a476871b0f2205518c848a2c2065622ecb6d44c461ee514b049ba6671d7f825e991cae942c8e1a1f45d5219b956891564f10a96c8e22ef))
(br 69
(k 7 5 11 0x2727f90f8ec6cf311e20c5c8ce9d7e8831069d8390f8e8215424345097450ce4d243c3ba5cf26121e47a26221dc49cc29b1363acac4187eae50a9d79c8483879a22445ff4f2231941e660ef42c341ddca8cbfd07b2846dfe8bd24729fa83cecea4cc4dc9aa6f4326b1b88bfc5752183aed12e9)
(br 93
(k 5 5 8 0x918d8f32109d90a04488913b89d19d02888ef2361067709d41a04cf1797bf41dc91a4e0ee9)
(k 8 5 13 0x388fe4466b1b1195f8bf2334b8dc0c2262225e8dc65330f071409663fc1029b8bbf44fbcc8b8fd86c9c5f88596c6cfe26416d062fc5fa1536811364c9434e44da36bf7eace1e3cc98a560b6818cd343491eb11171078b9c526478694d498a6a8109acc637173fafc13d3e2ce364e40f25c97dfa851318d9264f9c48f8b8233473facc9f79c86069d04ccb65e1629b4ae7e46488ba47e94974cfc96a772f8d8b17d874cfc97a6b1b16210a9b5fcec4d9d2546567dc450243537222fb4f91112d3ac6c8891b3c91b4cc3dca3cc1dcac0b7351352cb39aecfcee4d502223490e24ccd4e5098c66ca2234fbda06eb1b096c45f61fc48c644652d3fdd63611f191032b1279293b8c96de6b112b173351f6fd8888ca574779c860697))))
(br 153
(br 78
(br 124
(k 8 5 13 0x13513b87c3496adc42842c9e327f92b14f11e93a8ecb198184cacc489321f502a31664da56db87823c49a644789fb8cee336589881a57394844ae72909ac59a3213e7f969e62efd2ca8689f8b9314ac98c5c16d4653d024ac51935389ad3f1981bcc6d94628d360cf3b939e628c42c9c9dbce3224eaf88fa7a6ca795d9088f5892751c6606232991464ad0a4ac59a4d33570b97e9461e6333b89c948c93b9288f224993590311e911ae4244c7f93b87e2d46242850a3389121bd37034089dce49dc94a7c84799139da8d3f07)
(br 121
(k 7 5 10 0x47cec11b35868991322dcd633031124650d9d8b929a8981c842330d9d8b68bfa7c644ae6a98a9f5981a04959072429ac367620f5902d9c66b19968a30a20ff211c4f221a909451213c908fe71349ac46935484e214735ad96e069f)
(br 139
(k 8 5 13 0x40c64d31324b5fe137353d61f1b1fe12744b6c49db6bf868d32728b17e69845b6e82852920e3359c852e6b398cc3e7628227e272f08b89a36ff96adc5ba321133f90842d242469b42c842666b19408389ac4648d3896c8ca428b4fc1c389071fc87a2d1e13e8f4863220c3f8834590313b3492d1073faca2c9f131218ca566b2fd721594349e8b21a4ad0d38b6d3248539272b307f5ba769f256a492b257499c8b73bd0790d34f21367125ea1cd43590d4d89b5b87d338f34913e2dd2fb2c6502fd)
(k 8 5 10 0x13b0ff231497e84ca8c4cc9e4a4e42fd73259080caa33f9372591c0c13293a684fade821f41e4b6bf7ec4c8d84dc0e4a07ea46930d29325979392242064f5c9d49c92681a644792b4cbf4a489b81c966b0f0910b91b73951cd426b496dc6c9cc4dfa07ad0d2b6dc6c2e69a41c89505322648b13968479027510740d694c8b32e2db5c840afc6dae481a5e28db636d1a79a4d342c4ea55a7241c45c0d722acdb4ccd64aff))))
(br 93
(br 136
(k 7 5 11 0x9d9dc449353bcfc7e5453527e6313626e7f3b33ba426f5124b4da7a8c11796963212e29dba42de421194bd1d3b7497e7e4ed352dc448e918489ae8838ba044093926a9115d4b93ce2c797c1c1474744a2e1855124469a861dc7e17d5646676e90554190d15c485125f3b81e42b8ba2516b79f8fd1128ba04e5044d750d38b1e5f1313631e5e0fe8125ec746d470f)
(k 8 5 12 0x44a77131ca3969e2bf4f92c0c40d8e40a370f08933a1eb708b77897916ef49ba426b4f25b25146464913f94f484a78719fc666ae9242fd818b716e4eca12a2937ecbe2646c23b199ca56a3142b787b6c6d887a847e045aa33b89bbcce3f51312292926ef0c70f5196e2764ee8e4856f3f27e0f249cece30f83be4594909dd061dc6993e5e106504c32f2367f08b899022e52d464db243437789305da4a844667650a065e677e8790fe8920e26dfa810ef2330f418fd43d361faef4bcef3b04be0e794d8839dc3b9c5132d0f977907408fd12d3cbe4814d830a26fd25f073ba856f17))
(br 88
(br 81
(k 8 5 12 0x479d40ca7a9de8f3a8f51ea3a5363d3e9192241fd12791d21fcf27d22b6c7983e9043bcfa3b0afbe64b2d0899cb944761e779e6060e587c75ea16c8cc3c1fd1234c9b3cb96226324a1fcf27290f233257a881a3d0f11e40e1f3b0ff9588f466baf388a043bd1e0b6e94087f16d123cd1341c77ae483be479a06545f3390ff7cc44c206da5d1e630db869caef4891316e5f095ce44dc44a2a5b2581a267f1ca26de6ff1fe40e9a2dd6392bbcf277)
(k 8 5 12 0xbf137224ff1b29226b1709381cee22e90834083e542835b8f31e653a052244445d1ab72222242262e6740bccfed30bf3fcf908d9f91997c34ee1f28cc35020be7920c7f2320f34d2325ba4a421d61a4fdf2772e888c6c88a049b85b4dc0c4d9033a91b3b8ff5bccedb7491109b9da3a04d90a6de6770909843fe7e814dc0c44496c8536f911b4b48c954ea03f3ac9433bfd0f4d8e93e492c0c466370f31b6d1e97))
(k 7 5 11 0x22f1981ba43fd1942c6c90921232e9268e927d13110205194da57177e87e9aca4ba61a0f91d30d42844a3e22811369f79b4c7c94f6d843e5e9b21a53cff92b6d320d6852ac4dc8622c7033a6c4d89b4bc7940bce4226d037486725a9fa3c29e9925b433188f102e98ebfdb697))))
(br 93
(br 168
(k 8 5 13 0x1df132724e4afc969e77c0c22479639030f226286ef87adc3bc9cbf6262333f11b9a89c845435d289919fe061432f2327107dca9253f41c479a688c9e42f9c6764549a8cb787b6c26c638796e26c9329f0312624e570f0710e32b5cc4dfa2573f0794d92322d270f83be4a789b9572b7788909b17e76791121e4fa6312b4ee32448fa818784909238ae6b227e7726e9f8a31472b7783da56ef8798c5193f8392b7787c87b3e98e1f3b5890726a5096225ce23c89183fc8c5a771378da566344c0dd212d44cdc2268620c63a26764ad25a3bbc6383b96c458891f9fdd20ee145127f5bcfe26095d8c4b6769193e0e089518893dcee1ec73be5f11)
(br 136
(k 8 5 13 0xef23422e0ea12428c8d60ff135b8699258ca5dd23bd4681049779072ac3ba326f4b9173f9c43a52f8c881ba4fe4b4749dc28e5b1977a441fc45a047a1572f2267f22681bbd23650bd9f245cf27b2ddde116a113f83be483907389e6f21ec5b82dcef2177a86262dc2f942464e2ab9789d9e5466116e2dcbe20c910f23b96f217790713f50c0c28d1aef27e1be0640ddf3b3187f07f46ade2eb11d23a6320f3215b89a9caab97874c0c7dcbcde44d2d12218c31cba8b18e913487941c849093509fcee6a7748ba444e42b716e0f25f818ab5b4b70f9959de5aa37785b2dc819f6a3206e91f61473922e062473f28c86adca34d1f246d023bcf59092108e8b898f51a7135bc5cfe89)
(k 7 5 9 0x9d88d9d5fb131393f83fa25d217c8d9fe6b0309fbbc4fdde93868794b41dd1231addf60e58cd7d1b81c747e851bf6062425f8384860628626fd0614b8bf073a84660650c418f6ef89bf42fc1e76f922622d6e09e1dd027b0f2928f99083b942817eaddde3ec8107744cb4f50f640c49c857240bf4ff17)))
(br 81
(k 7 5 11 0x3ce5f0d3fc3fa32931ca49dde53e760fa8179c441acf30eaef2361d489728610ea571898d1e18c23751318fb236db32a3c8d91a3a5b67d1022363dcdc7cbecc68924cff032221fc7da3c75969191943fa5e3649c36cc7190871b4882d8ef28a2474912751de9172836e063e4929f3277d9e67f25aff25e9290331bbcf277)
(k 8 5 13 0xf67cc4445e2223cef1b1122cc8f8884d62e24e771174c0c45db63fc7fb6c45e4af58d8f31191cb3927a3e069d0933d8bf142f93956e2dd3a29c634888d0b77d8e53be228198c2245ba9e22813fb4c3b87a9fca131831c443a8c6f98386dc4c3e622fb0f97dc9c48448a333b88c0c40ca648a4244e762e63a40db71b11b9a8f57f889c9d077c8969dc8dc3632754790712b88c0c7f9423fe0675748509e47b1f640cf68f0832d9fc4962250e422fc8e2571b86a043c91b4657e1f3272564863719969dde697))))))))
(br 134
(br 123
(br 121
(br 92
(k 7 5 11 0x27c13e8d3b84fa7f1d448a709d8e82a67f1d46a7e966b23251e6e14f4f98c6c8e9520ee6b28a854693f69a2c234ee34d120a95fccc699133f5591902a69e838cccc2255227ca38ccde3646454b3c8945c443b8a296d3e19e770d6854587731c41cb69710a67a2ea209d41afc8911241946112a3a79ac35a9a2264251a2d5220c3786744a2da73b)
(br 96
(k 7 5 11 0x9ab3c8da5c27e32a70a6cdc8ecccde4dc814cd3e9b03f99e4fcdd364641766e9b0fe9987f58a0e360a799d4413d36cf0ee7f07ca6c826d3ec4416d9e23497c1cbe3b94f1dcfe20e810f6774b8cf0b7331523b9fc1de8a4cc3f9dec24560e9f418515a72f15225c4296ceecf0e9808d33a4a7c6d2f998749de8a6f080ba65e23671406669f0839f93e13d378d9fd373b)
(k 8 5 13 0x9f9ec9fa6d1911b3fd1c26e66465511ee6f111520b6850ee8951867a8c20ceea94dcec0a93eafd2e0fea905f63a25461940ff1b329f4894589c8d341535b09f4839c42358e4589ad844e98f39b8a242746d3e869d8489ce46391639448c720e6d3896e5a224534faa917e2fe6b1b8181950622c831a6b136cfc54a374f0c61f552bf10756e5a69a26224ed130c244889468e98acd444d6644e960713acb556445030df134581fcfa8b9d83ed64405173b97aa4eec9)))
(br 136
(br 68
(k 8 5 10 0xef2ec5d8fc2d93625f455d9450bba2a45df3b0ef3f97646cef51b3c5d8bb11aa3238c389b40e6eef3d9771763f33c3baac6789155a148d91b2373b3fa661c499a6ee91de915191d52e518e0d68b31d325047d916c725e4bd8e18cfed31069998e2ada77f42846d3b54afc9c93b4bebad30d6458ef1166b6393331d524751ae41edde4f87b3f8ab0a26725e3d50377a267b45822cfe991219ba5e40c559f73b779ed8e0fe4fb4c5eeb65166f3526a1fa4546c9)
(br 88
(k 8 5 12 0x24333136bb17642c1c3f88d11b4777a8c4d9f611aef899ec0ca7f59e9f1b26e4fd377789fbbe2644d7624a90cfc9ccddf649d672fe363f1925c89106d3fb24b98dc1425e771f6834b8a920ec10fa1f47fb3a8c97bec9bc6d36cf12641c4684696d0a775c83b8e946a8c1fcc23bc649fcda933e83be5e34ec2839b4838ee2e5768d07f429761fcd3194da970ef1dc3baec69afdd29110ab08bb74aa5061330daf920b040fb455d87f06d41ccd5251ba5373b)
(br 48
(k 6 5 8 0x4641ed32651518c8f90f69932a6c5e5f22ba26ea319679f44ee5a2fcde097219f5a60fa8b5052d7781c4fe3bcbe45a6448aaecac9)
(br 38
(k 8 5 11 0xe944c22d9f1b1169126e237374da8d330825563246d332324cc6f4197deac11325189124c820ee91748778de8320e4bbe4e253cfb46c26efb46ecf4d18e3a4be993fb2431c4de9a6f133a697d1a1dc9fa6efb17e5dcbf1b3f8a32aca7156771374bdf614f198d97c0df3355be50a13255234699b425d3233c828545ae41fd1a40d1628c63cbcee2367f116e929c42a8e4e10b3f2fda61dc3bd041554dc9676f91de1b64e99137a6c658218f3f2772f2aa30483a5cdf2701dd26c73693f1332d49cfe1dd22ef64de41fd0a4ec74cccce26f134cc3f97f3b5184cde48d8c746e6e4cc65822ab3b0775d9774c8b3499f49f8716393b37a343ba3653e764ec8d29d568511d2f93b5ddde29e8537a2c3b89928d164dcbf8d8a30d74f10abf9d9fd7351)
(k 6 5 8 0x28c8c88dc6425e36cf0f9bccecfac1146083a79fe3607f4bc6d9e17e33e362fccf99a155628c1067f4bd3cbf10763d1676b9)))))
(br 151
(br 109
(k 6 5 8 0x46516b9071648ef465415ca8c4ea324b40eb2d3bc9cef64a648c8b94c8b90a2a0ccb2713eef0309dc834ca6e76c1)
(br 130
(k 6 5 9 0x4fa25936193899325eb1b14649c77877106184ee654da658213a6513e891824f9c460b4c63982ef6490128b2718e60bbc44b4d733b)
(k 8 5 12 0x74a32c121e4d8c9514ee51890bbc419dd32fb2325ce962e6c14dccc548e92a4fa3bca95c883264e94d877a0c9f1ec54ba5122a44c89941b24459215499e3bcc74c86551a2431c3a53938a7d829b4989cba41c5d29b03da652e0fd4656c9cdcc28eb76160c9c484419b576156c74cbbc648ca0a5d36c333485d25542ad8460961749b44c9d3214194d07f6129a4c8c9106c1b094b46e626d156c7132748e9b9c849ea93bcec0fa99279d2146a91360ea9b4bba56208b99a5ca31de20c9354a659228c34e73371a634d266d15b0db33318858c97110ab8df5a6a70994666e4e49912e4fbed4e102390eecf0a94e944e29b0a93193b29c4e9a633c99338e66634ca6ac2a92c29d36a0d82f5)))
(br 124
(k 7 5 12 0x17d1344cec3b8934d83f9dc9b3e837d444edb49fa0e4ec113a504bf51853cfa093a2a6cb91323bd4f4192e77338b08b0ac68b273d89b1dc9f51ced8325136265413265a049a6eca5196d57c51d0573250914186f27ce2214429164f5c8a29bc9f09f418de6b60c9e7707)
(br 130
(k 7 5 14 0x49c1c4b993c0c648d35ccecb485fced47250b91329b9d84c9733b8182e69e28c994dc0e4a0651bcf69b136a30c9b08773bc265376ba29473b93b042bf392e64a1926d12f3f22c488c936a7e4f07112565721c5532b62feb335648b906499e3b4ba6ea8d3c428febf1721fd3226e5f51a243069e9b81844a8c9b84e992719ab05ea1925f9723b083c9d925c8a79fca8c3d828314f0ee9960a6e771b)
(br 142
(br 141
(k 8 5 13 0x3e8b7d0506a91d20be51aa572bf1275c81c9733154a240573faa4e960a6c2ece2297318987b1d2cf5884f9b47f136cf0fa17ce2a90fa99608cf0a348552bf15241d3d7277098b955212e8552d722cc324de599f427660d055212ecf5c9dc37a4e65a789d1bc3fa644d54f7da8d122e44d52e9926a4d552a35f84fb05370310f998899b89cb0676112132309b52ec913b31932c19aaa243c55a9b6d544b7cc42753255cd453ea25469b3b13e26ef61821fcbf4cda521a395d595219dcdd52f5)
(k 8 5 13 0x11a5f112c928229f4149cd39dae41dca7938850fe6b13ba09dc40ca2ced0abf51c9449e964dd277d8b926e660e3331329b92842a5c3252e7d04ca157218e853e93f27ea7a6c6432672234a9a68612bf255c9dc51854d3539319329b818265f658cdca895f26d3109b4fda75136ccc067a4c72711f6a2204994ece5ea2727d214a88c99c90f1a73921e7b41bd436e66638c7264f62a49298eb9519dc25c3e9bc13b25389441fccf4ba8d521ed329b9db042fc1d5728b26e6618285126a925c60936558abbf8931928b1163aaaea6670cfc58851d4daa37a89f0bf36a4c499fc504932828d2bef55489b608d3574f59099c7282bf4544bbec210ad3136c1939ec22eb626c2ba2e9e5f849aa48b6795b0d3b0a7e264dc85272516c233d7e6d93a8e76e9))
(k 4 5 7 0x879471b09f81825c3fa8d373911b3eb2676c1)))))))
(br 88
(br 141
(br 63
(br 59
(k 7 5 11 0x14642aa42e94620c8f93a2432a9a25af5a48809942e8fa5b3d55223432a0e32c117e598972d8b38a84bccd2712e73cae262ec5b3d4b31471712e3ce673f2f892a3aa0aa481c9e0244527141a3b9c4dc5c1e685a3a2e4d49ac5f16bf1833cc4dc5c0f89747bd83051d2dbce673f41ba423c908612da152e051a6a5d46b9)
(br 68
(k 6 5 9 0x194c94d54d292a68bb9ac5c41a1e4445d2228bb4dca631156997608bcde2273ce5ca81111a3acc44566101298be8d5195d11141c6488d442fcd42f90626ee7aed05d2a9)
(br 92
(k 6 5 10 0xc92ec8a94da78e795a742150649ca62dc4550a8324e8f5f85f49e56e511e214a640e5620db66310a3ed110a248d4f03298a6a5c4e9f48ba2225ce97397e56206975f9b42986f95a32b3)
(k 8 5 14 0x9d1ce205f62066e8f0c61ca752328527872b9ca8c5e2a830832032d6da324b4f525af34441e63d47ade62f5541a029b548c128c538e720d3b2717e41952584db3524a889eb3313628dcf151675484da760701649948c8a3101328820578ba0d0134a6d5226cd323c48e666db05927d09291322b6c40cf54ba044752e63048a5cc65d1023d47acdcc68d4788516c2dcfc73aba39e2abf0b39b8a973c642a5cef54188115236a0c49e07014d84b91749d0129a9c8c8b34cd7e39dea832669b1a89b10a5d88d51b6c46881904f54daa4fa1248ca444ccb67a93773aa426c92489ea4653517e812262350628dea9baa5cf15106406062fc9b739b4cae9))))
(br 84
(k 7 5 12 0xcf2445f99f030cf102e544844cbceea30cf60a4219f233ce6616ccf5183d4dec187841146e905b3b8cf37b050233c74c05129b0f540816de6e93b93318274b3c446663a59e2d4da5c19c45d7e5b4850f2b8b716ec10be23a8897c5f8be5b9f89ed30651f92f17c92971138e8a8cfe2225f23a68a0ba50f8b95b4dcc97999e6611136a1ec122248ba57683)
(br 59
(k 7 5 11 0x9b0da48d3626e42bb08d6781732f79c643d5d21e6670b616c72855ca3479a5e202f374a6e6640442c66429708910a979781f643a39192e65e2e4c297478f32256e18491ccd2f0a280ba536a308f4486dd1d1925f35235d291)
(k 8 5 12 0x133304225ca911a62ec5ba76424061e2cd227b0e52dc9ca32c199844a0327274ce1e62fcc1888bf72ccda61b49116ee72664ebd576830ce465720bb8797c33d026744a8c999722e440881cac8cc85725319e396563a474a35ea36e324d1954e1d2f536c0cb6153c9c4ce226dc643a502d341a5c728814b8395eb338784ccfadb0c233d1333a05462456e0cf273046da1e19ee921edb9a90593848c4487b6e32971d23a48ab6e6a3064e1e73725edb8ca8cc68f0e9468d207b20c9a693a451a24c64053911e891171467d34a32c11ea1274bb3d46e94096618240c538cf37d24fa690fa44481b044ba8cb659ba4da9b))))
(br 105
(k 8 5 13 0x3e4889f483ae48987d9587b91ba48183287b36a5c838898997e7e1b426e4a89ba4c177d144496e1f5820eae52269593f919b5d27f1123bca4a273b7c8e50a7a79234d8831f44ed0649cfb4528d524fc4193f2d9d502e9738f92b2c9276a589b28d522a5f27d1264952f41d0ab90b79792b83a2424d0a296ef3f84947b9bd2d2b4ed46e98b9211ce4fcb0d2e5b171121373f9d851ced0a25ca71027f73cac5c9124b9362249721863d2ce7358e718e8553cbde71514628cbb9682d9fcbf4ad1d112f9428bf49d3f0a32ee5f3b1469585b9fd77178888bb04113371366d74a4c12f8bd24d6857783abe44296e26d7f1112f24d762fd37178388326c2259217f2f2dcb41f24beb66ba48839da1426e2e29a8ba6e815f89b13b4192e1fd366d9fc45e733)
(br 96
(br 62
(br 63
(k 8 5 14 0x51d248c89364c3c63a4e152e98984f8788cbedeb1d1d224d9222a77c64778a693c779dd1ec90a31b68f3b85151f3b77ba4a224eef43c43d532513626e76e967c8c3ba5a3ed1312b45513266ef20c9676f925614713b0941bc8a0ccc95a82696492b8c8c9146a914687d9dea43d3f09bad94e8ac9c6dcce925042d9528abe493b24649f32d0826485b324ee2ecdba78a34dd264a26c7db1c93a66c92564b6a2f99c96113636d1f330699d8f54da8dd31709b939279193f7d949256f9133a4aa6271111a6387ca6c88cae66f3)
(k 8 5 12 0x79a6c549365b0c64694e194319bd3613b4d99ccf2dccc4981be233b1df171034748241e8a41c7799e669b5486d4749374aec3d47cbbc779ea774d874c0463103446327cbbd1e12f99a06670cee94684da3217c79a6d532f08d81b3cb6a3103468650ce6f1f2ef2351e23526c711e3d5de0b71736d361473b26e7254436e67352671d8c88f24c1a4ce31a6c4793a1de9b29cc636ccd9222e937c8a322e97895ccd157a91d81a6d530f))
(br 50
(k 8 5 12 0x33836c0cde1b4ee8d15228d15779033bdd28108ca5d02a70c963881a02c73d87dc4474bd467408e920e971374511a33b1c64a02318e93e5dea33ba3c46622222f312f79a273b998ef2265b07cbed132dcb4f55d827552f587a0c19228dd35d8b933147394e8c92a50609d8bc048114679aa5363a4a91de1e69b54d743cd365d05bc5cf354a344d9b4ee283170777dbe4233177da263e4ee4151734ce4319364e4d226ceef3968c9147232321532377d74e97a87da268f11e44d2f3f11789c9c5491993b3c4d854d345b89cce227f)
(k 8 5 11 0x1b445d0f41aa412f51a6e5a25c8314b22f27979e67ba49a4518a34d93388a2e106ef6488112e5261e835484791199a145192f99a06321fc6f4644cddec908ac3d521f67f0fb54c3cd28320bd41b640536774b84da3c4da5c7b5184d8d46d8774d974fe36c23e6611e51a49fc1fcba28c9a9305116c6f99c0d1a206f5114691462a52e4d4093511e36d2f3314e4cd373d446a3c827f4286da4c3faec5192740cde0df032da6c49934dae9)))
(br 116
(br 114
(k 7 5 12 0x13309bbd49b0be3fa251aa322223c53cfc1ad0aa3468971772f12e6f5492b13baf88f25737888a34dc8316e2f3307722f6f88c9c07ebb9d92712e1a5135188cfcff1328e56e921667b898449ec37a6e762766b26e66127335183f9334992f88a2576ef09b4ec4ba774713393a8217f4da8cae222349b282ef20a6f1225c825e8ab93b9014d945449fc2dc7fa68ea82a3e4703)
(br 159
(k 7 5 12 0x33c4dcec2de231301fa0cb620d36e705b2de2616d3779ccc16f453f891a9a7f136f399c0c818f31e6819b6b659492bcc4965e25ecf91c548394981ccd361ea7f24e89a4488936444f33da0488936a919e446661727f26c626d95a5c0a892622476666741877c7477902491de8a8c4fe2044bd2314940e4765a285b0838899e66a90ce409de54507419b53626c819034d4fe5450740d366d4b922bb)
(k 8 5 13 0x9710767875979debb12636c73c552e910ef368525de6d9189ac8e4e11a8f1378b81d536e724e46ef8a891a2435c9d9ea324629e4dc8e0e4ec9b7986da4dde41d2e464ef5dccc5b97e3ccb73f91329f230cf9d84d9127f6dc9c0be3fa2477a6d523bc9b369942159e5b518930ef51a2576152751ea1ddb6854b8ef23413717779e73317e1fde7031e62e62e4de264ddde0b69dc5c47877a6cca44b9e4e3bd9e2baa91366d19e5b15236a3666a306dc8ccf93883106411e72b17e49c8289b6e66970896d89592b88a46892227d5489ba27251ce19e9788cac4b99f2336aeccf51)))
(br 114
(k 7 5 11 0xa591aef2a6a4aa47389b03d97c928d44ce491a2e21e9fc8d27a49231619d91552646f55488f06d9d93b22f331b57e7f10f42a8d72404a326651d244ccbb41aa41dd46b99791740c1dd0aa39cadc31e7e3be924cd5229d332565f80fd533b2dc0c778b6c718e8f1de3f85b2fc89a7317a39ec40d9e4893644c99c5c9787f8bcac3be8e7b46a8d1311)
(br 100
(k 8 5 11 0x1033ec89a5c11a97a3c1c13622329114b64e445de24d2d22e96a67113f873ae489c44a3896cac9b99c1d2e227330fe455cf0f4ea3c2768a99c1fcb697cb58e12b3bae52e2753626c971364949d329fc53c32cde0663a2a25c9b45c0fe7d4dd7e666754bcc3690f41c799012e65f4d03ba3e765cc962a23444a6c48cdb4d91a8f1523d5370f9990726620e6324e4d9dd1e4d075479111b7273fae48996804e4cb35929fd1e24a496067f4db6d3aa3)
(k 8 5 14 0x633cc23d3388863839bc4ccee3184b18c4acbb113f8da117a794788a0e852221dc63428da3196844c4447bcc49c1c42c54ce8d05b318674688319cda1b436a360ebb07f1e6a73d8ee0f72d4685b0b73312b889fc1ecee3ecfe1233fc450596b1c7983ee5aa6c444451e7990e8e678f3222839e641cf37ccae6663428fb0c699cec1dcfecf07f89a8e44e9a7b1479d8f6215f24ec7b0ce5f46c1c1ec16cef3333bccda9707d8c823e0e97319394942de1e5b03bc4cc61ecd29727224cb618d2e67a88b724a7f1033ec7b484c61dc3b9b4fe970fb2dd199796e5aa30ce23cd63e9061fc87a3c22e6921e6b5bce41ae6646a4e28e2e20c5acfe81afd2b87c945ba572f2787b07b83c3ca69398c9fd662dc41c1c1fc8373d34798fe1fc7b5bce440de63f81ad7e7f5bc94da9d)))))))
(br 96
(br 103
(k 8 5 14 0x1111337aa0f6102fccdea13a5b2225f8392377cd425e224744bcae06f32721df358ca3c1fdea10732c464e48cf30feef9988eccc99c8e1e9b08896d523ccee4984f11a23656610d3010d28cc55161c49f2564ace2971762365b4ad2e775c86522229280bcd169727e9192e1328b16c458e4ca774d88c9eb1d101778994061e1b50f919e64f0d23bc9a3b899a5a4d1ea9d8c99479c55061fa95bcc83c9c20e221257d90791a6ceebb0a791c3cd608b99cd4f313c95a3b0f077bd4ca27541233152d99c9585b79a5c237199aa3c878f3408308d66947a6d472f046ea3033894f2f3451fd015cc144d823e6651a6e4629a8b14d45ccc1a53623e67239d89aa0c9aa8d1b2362a45d9de6614765a8849d262ecef519ac8d058384bcef1b22a95837a2e3620e4d94d41a2e6651cede6e9)
(br 128
(br 59
(k 8 5 15 0x2ec7794608f53cfeef999721fd3225c99146ef9a87793628ecb3b1df35077d2c77cce774d1f625a7f77c95932324e544a2d8493bee761774f46c5492636e9f4d81c748d91b28e960a5b6e6ac9328c915564b6e2a14c31a3483146899353bd068b16e8d96c3bd4f329062da6dd22e4ef5d8c90c96dc5411f3b648db52e6a28c8f4dba4bba487b17445ba447b6c38a8d2717266a38a3c4c99a3646e76e93fbcc91a2653e361233f841d46365dc5d271253f976ef9dc1449e2679923247270fd799df4b519133cc79d258e44c41bbc82cb41c5d3495d83f51b4b20c5488b9391563c4c518a393bed272f)
(br 77
(k 7 5 13 0x8b56c8acce9a79cbc9290f13932c5e6adb11664c143cd0f4588f519ac152658b8419cb173cdd2194519c428e9645c9f99b25b62730f092bbf2f2721f1b08f27ce23249b7d829fc79863c8c45bcd9218ec90fef38281ae5ef32dcb4638bb7d891b1d050e2264dadb87a4c8e8f37484ba6e264c987c943693a53c35cce9b23475b703)
(k 8 5 13 0x63c164e08f6d9f41f5466b9d9a44164e23b277d8919f47d98f5f8b854a0c6d932649f61e930973e88d16e8b1ed1e09f79a8c91c3cd63242e60a7b24699a36e93f820e5ef31b61172f798f3829ee5a2344583db6ce94b9f425e6a2363a8f8190511ea3123519ac237236d8f382cb44b91a19c74a5cfa1331d47c0ca74f1b649d1651856db6a316e8b11628e0b4f47879a4e4d50587a2c47a8cd6099d853104f47947356d92720e0ac90f34592741a9e11e2d92741c5dfa2aba4478ab393f8f324e538a724f13a88c74cc165a49474a3c538970e947cd5b62a34db9c8c53bce0665)))
(br 138
(k 8 5 15 0xe90ca44e774108c9f4b9878770ee5465692cee26f91362829ad7c5cd34fe05b3e93328d1c5b9f29ac9cbb3b9352ec4ce275f9692f1452610b331fa978cac74ac49d2652c4adf3273fbec2152f5c8b92923e51949bf48ccbcfb0f9db6c4b4fa64881102bb13746c96c947cbbcca7f09d7c9ea8f23624cba9a8692928d10246aed523bc4ec773f927257c9f43f926b91721dc7d4989b2e5772f5187724a9b2c28dcd44c4fec91353fa5e95ae5b613e8b0ee468faa329c20d3625626e936f9d8a594b999ddde7f74c5c9987d8987d1a6b9518459ac3e4faa39691322674a154e2928b1dc7cc4c8d8a79de664647d136a31334d4fa51d06779dba4fef3)
(br 93
(k 8 5 13 0x1fd06b70feef111979de430ef8c9ea1de7ac5e827cd2c749bca587f119a5bbdb6475d23a449d3449a665e1727f172ef276e91272f1cd9452cfe4c6260b98b9fdb62e45ca665e44c3bc5d112232f7798440c51cee3a40c519f25f1f2ef4c8ef8ba74222835b92f1f3130f941941969eaefa58ef1df2f4d8ef378e936c4bdde29e1f4b21e749bc3f93243c9997a6c4c9728e8d67488ba35b639b283d61e77a6c3d61e77cd44091777d2c96a227cc4c3e87d9ab6c888710be7d21f5349865282b93bcbcc228cf540d13132f90ef3eb6c7a8db49c5d3b33161878ef43df23bd0f8b8a93d48bbbe960a91f527612224de2e9fa1f2b2767c88677898931de7712643c3b9b5060533bc5d0f46ae4409354c8827d6d87148dd209326ba43a5ea10f45a6e0648cf93b9960b51)
(k 8 5 14 0x44431e22652264e54908cbd63b6587863a15e72f2067a825cc6710ef8bd4536e925677864a643285b3e973179a91d20f3b21e77c5d3640de6139a7c748b9267a8a4c5cfa1927c9947ccacda45c7d40c3c4ecfe27d72f31ea7cbbe9616c4997c4586f77a6c831923cda611e9f38879a2cfa19d02a310f3ea3a4b5e66b9783ea8d2d24af90c9a6a5b2b8988b8f996838cd6062267f3bc7ccb5033e9948bcac324a22933925ec98ba6db69d)))))
(br 100
(br 138
(br 116
(k 6 5 9 0x123136459239f84dd2636e70fe4fdcef30639d8da08d9a937176d8a7bcc225220a27f07f3bae4db17458890e79a88f17f35369fe36a304d913170fe2567f73bcd16d3)
(k 8 5 14 0x9734c738e734c899ea1368b73d363636c63a4d2d39c4d93e34c9b09b87b9d169d1ce9192a3c34d0620cfe09d3ab6c4bca98bbd427483404ce1ddf21369d1013f8999fd2663a3db73b04951f0f2571b6d8879ac43d36db4591b549a6e732856677130cf175cbf446cfe22e7f4e829b2f2eccd2e23d8e01a68f95a2d3b3b5c8c70c735cbc3f9dc44c3faa63622da6e73289b116d344bcc3b95226e3611aa92751ba6825a694daa64a34ca93f41349b8d9fdea3f4f511622da6319d4771356d86d494f34588b698e7256db8d9fc1fd3a1ec7f8dafc878e730840492c3dce8b4e93b3cc4cdfa8dc046d8ee1ddcf253fa6cca34c7b21e358d395a2c9aa46959fc4ecb441cd222cea9307f369dd722ad0746c9d0f339c9f4ed3512a3))
(br 128
(br 141
(k 6 5 9 0x972cc8926c9394b53dfb47146504a7d35fb3314693883106651e69b7e9fc828bf1fc4588b1fc4e9ecb6fd79cb45f9212fcfe17f4f7e851c8e4f03)
(br 69
(k 7 5 11 0x11f3324c4ee4ee70f626507731e62a87f156963f676146fd0f397aa447bbec67711e3b9e61d3273cdce28e069b1138b9d25188325f330be184ce519ac749fde68d023449bf65e4bcfd36a8e96136fd11e97a8c7e9d34999823e66fd8989b136a31369aba43d936fd81b6c26e0626a9d7384d64ae704db9d1e2e49da6d47177e87ed344d844ed29d35b9c44a4e5f0f)
(k 8 5 12 0x8f1fa930e79a935798499dc99994537e838a3c8d0d69336a8c43db6798e7206e93ccda9713626e422344dc0cd64bcfd28d26a906dbf52620cf35483dc0c6d9cf2f0bf81ba481a42f34b9549785fc0dfa13703799130bf81c945fa0636dcefd14e26e06f34b8b089354c8c54c4c20b2377c9450626fd22614e53224478d60d6fd3d9de5ef3638e749449d3241463c8e272f11a51eda1b4f6f351cb45483eaa52e22f3526d4640c87bbc2fe06a909b9994b8793e8f0e74787b4d93ea39284ce07251462929387cbc296db8792712e4dcee06e712611edb3e93549c9dcccfe26a4d93e7f51c5dfa12d9992181aa5e69d)))
(k 8 5 13 0x222653a4799d27f06d8884dcb44be5adb4c8329ade6c72068889b909d244db697152458898ef6d9f45f91213536f33386722f5b0df132421448d6da6c5c827ae4fe6b47844d1e5c9d44da244949a22f0f5c9fd4617e4488997e2fdb67d7e99c8b9e61a6b9928411de9b1b68992c2fe2eb97ea3c4f9253f572a30459b6412e446bccce13e895196e5a20cb90d64f87e9fdb68f1165f8670fa7f6da644f9176d97e1d46b5ca8d26137270899a8a72fc8933a0e991fa0feb90fe899a83fb6d36a31352a57e1127f152bf90bce069d)))
(br 92
(br 93
(br 131
(k 6 5 9 0x49aa4d31a60ce935488b27c840ee6749ba5050e24cd3f3ba0a1333893b2f0f654c3d4625c3aaa4a8926772228b74cd487a428284bcce5ec7)
(k 8 5 14 0x2061b4c73fa5c639b68d1162227b469ac39d4b7ea0c28cdb2968d07eceea30f7388d09a9b47b4b91ae705b26a9751c76061564b91b471d3518894c73a2252d3239e42126a8a0db617c7f09e2742d89763d44f67112624e6a26636752364ea663bd17a8a2a7d51c640fd37dbd3f898aebf47ed461e147250a98bbf65a26a28e4b1d416062a41be5e4bc7b11a679bc4b8e9679fe374706d9ec9f9fdd3517384d43fb9dd231d3f89d46232b1ce39e5e1fc63c3c1fdcf1b0b618e3ee6a5b33cbd461fcc70d68b1037792f63833c4d167b12f638c71df134bd52a388a243693b389123bea246d1123619e2e1ec99c5ddf13256276618d89322dde446272f7e84cce32f1fc20e5e3a99c0c4e27e855c6d039aa5c36a6a1b4f68b7494b0fe778ef2ac5b97a24a793597a5d4677))
(br 103
(k 8 5 12 0x10312b74a1eab24246a7c8384acba674861e931123789f8d97e16d3311b3f46dd27f1e63cc79a1e8d42837bcc0b6393b8f31bcd685908799dc7505b26a227d24e9988d2366f7988dd65414460e8574a2c8791b2371d21e23cf39d84f9fc599be376d1523fcac4587f22cde3cd074193e421fc7982dcd53f1b2062065b20e4f42a2e0a2a447a7d7e9d2567492b2fdf64ac8507d23e66a8c4449e221dc711117ea151f21223058192122cfd8789d88b3bcbc4593754cac2fe762755120a8b95c0c46516484a8c46573379882c0c9088b828e774cac478fa22d331176590c6427c7492f1f65b79aa4fabf0f32d85f93f27bf4a7c6642485692573f27ee774a0a1158ccece7979de3697)
(br 138
(k 7 5 11 0x34c7ec3c449074988b2241fa4ca223c97a2556a31262a44ed650a266a320c9369887a143bc943bbf51b3fafc99834cff23a78d383ba489917998bf4988b4ac95c4e76126bf0935fc4e4af90b74665e16e95c944681acfebf5b847ccc20cbf8b9fe36854e98e16f0f51b6c8c8898bf1ca151222c45a8c22d466b02d9acbf1a65342a24909219292b44ca31166b7e84bdfa5189093c728b242b342a7676f3)
(br 128
(br 141
(k 6 5 10 0x7f599169d16e3ccc6a315244851bce8e999053fd3c3f8a91fe9abf0b75188b548a9226a3448a344cfe7715328e0b2d0fe519312dde626479aa52751e3b03)
(k 8 5 16 0x45ca5b6ceee92266da1f2f091c3ce75b90639c46c0d1e23d2d08d6d9fb032988b22e45a4e2cc8b87a5a4bd27738e781add122dc5b9130306dadc3585136a3c9e7f5fa744867653e2e1dc73c3c909fa43e9a7f1138ba2d6e24c738d7270673ba2c49c0dd2a908b3d8fb3f905418fb1cf0f15274c0ca63a437a671322674a6b033b836c757e970ee226774c9fac71160ea631fd1e0978193ba6947919f47f29881a3c2a41a6633b35849c5df67f1267b5f91710589a77270e9918ef99a073512f41523ad9b6c71ce29adb206bf3f897b6cab7788b54d2cee24e5b9de3bca922c9d18f2da0cbc45c8ba090f45c4ed04a73944a8c5494d998a973846d3cbf16f2114b17f33a7c7606f3))
(k 7 5 12 0x6d112779fc90897a14d66db1c95a5c8984b97f0f2322a57e7525e5fa4e7617e990a3958a5cc57f258188396c92c4df226afd26b2f1164d51a1526b5fcec43d064bd1a0bb2f20e8d2362368354afe768517e44cbf7e8d32fe5e28cbf1465fcd60e938b8672571723a4496c23d6e1ac6d3fafdb61a68b25e90d6c6b146466421ac3786f5fa0d528512b5f8bf16f3f8ec0de69d)))))
(k 8 5 14 0x80afc8b848917534fee78a9374cc4dc3d9e45d015b85dc762622e9b1598b9f48940439c9b3faec3388520675456b2cf51c6c4889d9990f678a6c04282e7b09762ec77ac3418a961809f48aa3a29b4b40a254640435976835b89d40443d2e5d93a25e027d4ccbca689b9994612f939773b099cbd27138e845937330fe19e52e9a8b26e673b44e2ee913644c3eba6a225f2b0b653cde5dc37aae264dd2f77ba5123a425cfb51103518a39587f1472374a259f11))))))
(br 122
(br 108
(br 139
(br 81
(k 8 5 12 0x49422c8a456b280d2494949a6c64a891b4f93729703459fc2488dcb66e4747d9fc8ccdc8ec96ba09e23a2d024a51d2472d077a7a6e23a2d526508531842b1c34863986e28b0863093a817e8432062066bb8a2d525b11511596ca50112d7e98496ac6922367f0ffa6cb50108e918459a4d648cfe5f5490109ba2d3f7b40a349789f0ca7d9fe36135828a92ad0a266679bbfc33b3c40a8611b037488109274994c98d9fc9a2dc4d4f65b54bba8bb4d13340840a766a99808a8a430726e46ba446a42c70ee2a4152313ea2dd297d2c83ccc4dca92ba66117373ec919f6ff3fc6cbe8926a1039ba2c40c9698e6e31df73511d929017ea04ca18444cd47d883a265ac707f8da051a018905fa1350146a05568f)
(br 116
(k 8 5 11 0x11a91a04558ff41aa41125b4f8ee23c40a9c4fa0d1a7f12107721ca42163b312d25a69652420692837e91b358d95d23c7e91e43040d063a8516952c44a1686a4cd66646c46899a34fd41a160e8b08f0819291b9a96dfa27c4793446e6aa1468931264f96d5216644a467b1352367e1f42351e6b9bcec4788d26e890d68f9f88d3cd2c4a4a4a6f35469294d5fb1b3f85497c2cdfa7f112b7169a79428f1353f8890fe5d0be1351a224fe7b0bab7a596c508a1368a929b193e8a146cdd1703)
(br 126
(k 6 5 9 0xacd3c8115929e9e851423f85d42d0c29cfe2cc63a4c8b238a720c8ca04ca20447509ec53853a74a987853c5db199c4f942539e492ced8e4fd0107b2395d267492e86b4789350c3d172f)
(br 91
(k 7 5 10 0xa8c14bb10682883589055d827516479ae5e5bca920a7f2ec234d6293352360a8ba6c3c27482d34fe13b2511b15a584b562835dc8c0eea14691e4d43686d46cde0a2c60e284458a8a15430511e23d3ab192c0c10f53a15424743fe6a8905f21976a12ea5e13f50a1444a2c448670c223c9e6d42a9c9b88945aec4f91e4c841449fe0a29cb3092995667f23a469dc204fe8f0ce5d88d3fa0d631b)
(k 8 5 11 0x8b2a49088b978831f4fe4bc3e93d5241433cce852068b1020f64eac60615d3ea5a4eac5f67f47c9424c8f638c75d90125b0545890c0c5b6428b1762ec8535a6553070a12ea5a13d055d82c44350905449749b8ab4deb6979631d42841aec4fa3c4794e0db05033a9d02b150a151a0fa13e5742a0cb154892acc4f0894f89e8324653ac426a895986920c8926f514fc14318ee4d60a4843fd3b352e8f2990a8a2c45a260a11a8158a3cff1b)))))
(br 129
(br 142
(k 8 5 12 0x113191465889d947319cadc3d8ba4593b808995381028fa593599d3d46fd0de27d4228e6f4485191427cde6997eb651c51da69f5383fdef4d04ca6d217fa7e4d242265eea7988992ab3b808d31a73f29b311ee484de15369a58991534d98c0448505699faa7a7c6c429315049193187a6c29cdad34c847b4c50adc23c42add424fd29142b724687a6d326d82951053d0a779a88540a3c2a4ca91847d74ba1533f87add62204589fca91024ba3d464147707b698a92f89703ca6cda549f4fe67a643f9524da8def25)
(k 8 5 13 0x14628dfb194841e44d93e858d8b18393526d4641c3ec96ba1472512983a359f2316213b230c73713a2ec9b9b962b702151a81539351713ed341f4c75d9bba429c74d1e5614e51a7e52fd8c84d96c29c894eadc3b8fae9909291294e89ba6cc43794d054bde9a899887488d50ca47ba7228e574db697c48d3248c2c51a3a5fa7f11a9d948810104db3142bde9aa709abf4ea12346ba49f8c3ba53efd9485dc8e9b498dbfc4e87d1de464841de9b23123aea9b375b8368b334e734d748971a5490b7a4a142429b242d3ae9f41ed6e28c994588f1a67d4fa741fc50a9a9b07d3fb4d321164dc3d1e1166510aa15b9b64a29e4e50a0ce890c6a19a9490d3428d33e94256d375327e3f8a15b9dcdb4d139bc93544935051a7cf349bea74a58a19b853a84da4a44d6b74da4a363705))
(br 141
(k 8 5 12 0x13f524b7156adcd426f3514b525fe9b106b7968894d44dd4c44956a34ec144bd362a64d6969b0215125d41addfe87c74146fb7f93734e0a284e90892756e56da705139139ad841a169eb72dad37fc76422352528cfb0e9318fd4588d5194d20ad30ea9d28ca69056989b0d283459463bb788b20a26eceb7112a396bfe6a9f1153f84d5362656e2c5219d87e9215bd3c58c96a70f8e844bdc27dee9b0a787adc44a86106a22256e29f43287357b9fe0ab31ee518f796846912106ab2094b564654c96290c3e3a4041a481a68ab28c90bdd3228cf742934a8a9a80816d4729536927d0815189a8bef74283391b3511a4d6da5f74a2442a52475d2214236321a6624c532f70ea55826aacce3f532e99a8ab2dc3a9318ea149a8969314b4ee4d1f49e9990a0dfea9)
(br 135
(k 7 5 10 0x10511d5bcec4d9fa08b1627f5ba0e7647483cae0a4043dd3342c947f1053f9254053ab791acc4da0a4ac8d83829cf6ff23b2f7eb1c7b9254c94d1f4fd106b77f897897bdcca99106224832428bbdade3aa9)
(br 131
(k 7 5 12 0x13e2eca392cac4c93b2108558894d244a51ab12032f6383e84ba2c9b2b099a084d94ccca92dc25d8e978831472999b4e42ff0c73696e27c4f96d949b43cb4e5654c17eb72f063cb444db6b65ed3f0fac769cae43051365b8a34855233d6723)
(k 8 5 14 0xa3147211322f98e0bea30be1456e4c9ad52524a9a1cbc4bc26e62e92d335549650459a699adcbc4dd3628da73990901638fd8accc34d362ac99a6ca59572112128d36990d3a697641adc9991d9fba5532312f90854cfca3045a25524d433aa4be4d49f94d3eaa66ee918e508a3b6863cbd4efd8e94313fa68338c2c753cbc5d92945ba44de9a2474b94a8e332b13154848d369acdd4626c9a9379093f98aa42433154c8dd215642aa491a8e324cc0fb2154cbc2754d919211334ccd5258ea8e0208969cbcb318e08b31eb627d124dcec69c8e42a382bdc14b97a53497f9233f62afb))))))
(br 96
(br 123
(br 142
(k 8 5 13 0x7f8dba4b898c64c444ed9301192051ce6be2652f5b3189f1f628a045da66638c88514e81132494fa4fd4e6d699571659c9320da4ece64a20632ff105ab9398da66495350f33b0cf33af9bc206369f4dc0c266e926474899538991866e7d21e839a8814dc819f609397beebe4ca9c9192f265f6838c843e675f13f3b146cf10fa581f59f33a8c643c93e4c91b2668dc3d3b31cdd36e5018d429f42825e1fe6d3eb4cd74b0fa3fced2626628c64394513e9e536c70fe264978c79bc650219d0a12e4d0ce27e7643c339de7e5138880a8c1bcc69b1f64e8a32fa5cfa26c53e7627e6e7f2a612e63bdc3c54e1f331332672f809234ec9dd4c9994f9d98e1f3507f8a84bcbc25e5f7b87cfd06a9)
(k 8 5 13 0x3fbbc3f880c8ce2e5163352021367f16242cd5de4dca1c3c4ce871172a0c6382653735207058d89940c4d8712043aa0e6b0724a496f305918c73bc54936220759ac6c8dc448d89fb4e061111fa5e990ca7b77c8c2b2791de4d4fe65809051331b0bcc15de54c9454af31126a6c8790146c21f8d5e646ef828779524d88a0e9a6d2d226e328a8b126b19283159182086154632e527645646ef889190eb1b2328acfc8aa66c72ae55ca39b856ceb358dc0c589198090f4567e2ae9ca8f198188aa6cc977c8c4da6a2473f8c8518a94dd194dc8ddf11a69f4466067784dcd49f13e20546133358dc0dfe07b4cc8c264f70307f8da7e0a9d))
(br 130
(k 6 5 10 0x3bc24a8b36ce44f92f445de3be464d6064d6a2cf23a4ec496974323a1fc9f476369b4598e48dde43c839321b499a69931713232f4d58e1e4fc8e6b01)
(br 139
(br 116
(k 6 5 9 0x1fc48dfe4be7ecf25e149a5a2c929fe769588dbf60f1504da9e061dc67a6c4dcca8f51820e6a20d3622b491073a82ecd472837eb3d161068b1071529c2d94d9894316247cdca78ebfcff33)
(br 88
(k 7 5 11 0xa307f63a4c3ca9c3f8ef2743ecc64e9fc4ec64ca1fcef64a3c3d9194082a4ff330a391952791fe1a443e664748d521dd025b3e8c92663bd2d3bcd42d8ce202691f69d3faa44ce328132a6c33c77ccd760d27d1529304dd35de88ccc4e9cb1b3f88122aa904f729744064a9d119409330fb1554c761e83)
(br 81
(k 8 5 12 0xd24e99e8b24c11d522a454d344d4d27f8087f10277c659e1fd194e8cf274928439ac05326529a92a3a0777788e7f45880847459fd26790ba778ee22c65103194e8650e2232fd32a059e08b24877389e487896aa4d212587a2c81678989b448e97358083e9fa692062a32480cd46d19288ab21340fddf15404d2a922a8199994fe9b07e9b6023bc9f1233fc543887140b3c1fd3701044667352059e80c6426c6d80b24ca8f)
(k 8 5 12 0x1df3720263c644ee023bd772509b3beb2206324749d9b64a2033b7e9ec4b5fe1531d878418534d9fc3fc05fb1b0549f53643c3e9fd260ee7f1067f8773fa4e020fb3fa1e1dddf4d0fb3f8a987c75761f4811657ed247e881a6c64499362caac975171d67d0c24c107334fb3d16204931029b22e1e23b016387ea4c4d88b49a370104183ebf4be8b87b3c3389b638831191f5fa932224d55b26aefac87e8e4ef8ca92cf26a8c9369d45cccbb2f))))
(br 103
(k 7 5 15 0x14707095d9cfe466022644d9439fba49fc442ca9b3c9622ec5b22d431629b74a2226e2b332961d479b283ba6e668ac8dfe08ba188b1c536444db4d1364c80e517338cc761ee51fa0a3a5d35237f84d8459f4f2ff0811367951c8e2a07f95aec1f66e91a8e22ef0b19288112b40a6aa32c63216540897040c64b67d9aa8c2047951bbe460979aa8c23e3212f355198c499160f27d51bf63b03)
(br 138
(k 8 5 11 0x1fa7721f1d09b111f62761f231117e89a9b08e9fd3641dd23fd114769e0fb9da6c74a5e467d23a4fd0f9188b1f71d29a21e7f136b1a4c44fa41d3f2b08cb9cba2a4e98e9192a44091ea33a49a03fc8d46a916154bec18d465451154bfc54c3cfae507d26f2b548a98791d14efd2a5070a958bee22127432baa4ccc8c8933eac40faa999cbdfec72929592f14743161a694da4ccdfe2b211e4f9fc0a987d24fab1a6cae2207d275630f026cfb4d589fc4789ba6cfe0ca8f3aa8e46ef)
(br 128
(k 7 5 11 0x116759a897aa497a2e770f26a1533587850e9629e5f4d8dbfc27d364b44d83f93e1f4d729330e528e9a1b64b0f77854c3c25cee25d52b10ef32877c3cfe274649b51e232ef2a47784ca6c970ea5b54bfcfaa39ac8c01474bb8c8cfaa97f8c90794daa43ecd58e11eb11164f89947d3e071d)
(k 8 5 13 0xe507dc8e7e1ff1111d3fc6dca970a72dc0c0eaff14f038e93b88b1c8388322ca9878a6c645189c9f4b181c3c1d51626d531b7f84d83eaa656ff1629ac3c1e50f4d87d58c0e3a139319f43bcfab1888548a98c8a922e36ff12641c446473f3bd06b111b7291981ba68ebb1116388ca9ac78783be470f10221e9b7289b63c7426e1e43dca77cbcf246d037480fd36e543c3fe969a935819033fdca3fdde43c40e1f1d095aa63aff4da8c83a3a46c4d88b1167572c75fee95d8ff3bc4ca0e8b1ff0f1de5d1fe1a49b196064d49ac65dea34e83abfc444a7cd67707246137254e87d1ff3f8ec3c1fc23e3a757f81373754c761ee508c9526b8ea0e1266b7fb1c7f84115127431d764b198ec0c276468cbbd6333)))))))
(br 100
(br 84
(k 8 5 13 0x71638d341cbc8bb6ca30832090a5184597c1dd06411b68509693536a33fc5421e36e2f4d9992f9d8931a46d21e36e3665b2835cbcbfa78b4ceca787f99c5c92c3c4b89f3fc6c6387f99cd620d7f073889a9173f9173308ba78db91c0c499313c9170f25a535fa54c8bafc54c9adb3fc6d3211b2692e7f087bf51646c388cb1d11787bf4fe9b51c0441d033b8674987f51ac41339ac050f4c8558b32624ce032f27cd735838852cc8a87f9fd32831314b859cc52d3f83ea14518fe71a8c0c59a3a1327d9b90620c279f4879fce3358d80fb3791d343ed844c9061473b1572f46ea22367d949c622f7)
(br 99
(k 8 5 13 0x852768bc448890f41c7f88f1fe8587a0f2522e4d50f9dc45633322e448fa20f2d1f44f82994f33c5d4efd1120fe47c5dfa61a48589fb1114f7e925588b125a8951c5e6a1fb031a6389df110e31708f2092f126671f68f8b92f88a9cdb2908f43c8ba1e9b495460ab8bcce0e1471704708e7111e26cf253d174b8bb6dfb011a625e226a317468a306997995fa41cfd22289ae911116fd0c244a169241d012524fe56db20229e43e56fd53cbcdb1526e4ee1e4549ac3e5e838a70efae8a31374fe771d9aa2622f7)
(br 105
(k 6 5 9 0xa3113150184fa44947117bcd44483cba43c9fa48dd26d53841cdb237bc0c24b0525f11948539b4918419ec8ba1c45eeef)
(k 8 5 13 0x1841860e1fe36717bcd42c46d03fa6e6611f337ec55fe7b84150a4b1632b07fa9c539c4c68d1620faff7b883202469148aa026d3fd0c4fcd441a02061a4d9494d3d4efd8db6c1f5ee748748e9a89bca7468a707b5398c949d21ee7d8d9fc748f78385fbde36719a8e929d014d91d14f46db6a706726b3b46db7017ec0c0da6526c88a86898a88d3f4185fb3506b7e8ca6d8088927224694ce65b350fe80a6c26b1780bf426c3fa3b3544a2c24c45e6b1d8093507f9ac6dee6d8184ce4ab122e1dd632f0ff80a2a7f22e22e94bfd620a8c94fe3f485a49142690a6d8a88d08d29efd247338bcd422e7125a26dc6860a7d2dfb179a9b6028f08a97c9ac5c8a98d1a3dca19144062f358ea25b624c7d88e9c50b3526a41d268f23a22a96d251a4b50123a20e9bcb51af79aa253ea3))))
(br 88
(br 116
(k 8 5 10 0x1fedb2060c6898eb9420c936d91d729fc20a8546842a531d08da151b036d90326c8d22a8191a29f1b256a19298dbfe3a7f72a5c0ce3fc6e2e4549993544c6db610226a3c1ec9a8972894817d1ae599bfc18e6ef78e847cdc3fe6edb214faa322a22428cbe41cccce14628e2f3328e4d5127f0ff3fdf6362771b7b840c4199d365b10610aff92a2a226227f01ae6e26e4a653f95d7fa8cfa01f6c27527f2599bfc4d92546c4dcecfe4ecff99859c6d0a4dc25dff3551bde3aa9)
(k 8 5 14 0x4d52d10a9d21e8d9353be22968ef678854ed244e8a317628d028d24ca40928d5b81aca4c6d068d0ff28e372d1061feb328c750aa929a908a396a2216f0f08f48d361472d5bc6c51c46924444691e49948468bb41adc9787ba0ca38d81467720e37798e94988a15524d1de2e8a92d85d10f2497d1a15229b492e85d0c64d1dc5f2d88f0c65f079319751aa30fe26e51e6b1d54a163646c99cac8dd244dc26e666f054cce6e9598c51b3c779463dc933dcec9a2672b2e9334eccf0efa69344ac7bcec9b51bcc743f8ff45d0f21e43ddf3b6391e16c630f24dcc65f07f1e4c65d51a362289))
(br 136
(k 7 5 10 0x26d4674899a76a30c71d3e8a33a5263a43b91aa344c5446d12257154cc739ff1d3e82ae66892a27d74aec5a66e9d857558631468906f26e6e176894de767126655a149a20c0ce6351a251a4cc77a8c9925e919df3b26a20e664c9353bd379dc74faf7)
(k 8 5 13 0x1c52ef7091cd6026b2fc45e5a26e87bdc38c06a6891a64761e43cb0a3226f1d87bdc45d0f48e6b013ea6436e4640d0f8097622e7db6c4eafe8612387c065eb703ec7497a262a2748e87f949f5320834f8b7a396c4493f330a4c54997f8830fa99809fdb60809c4fe9d23a4c5fe20c9f22e7f8aa157e10a9b1614690a7d0be890ff9684da863f94b44bfc8da6c044d51222f61a784694d2fa249b7faed461f49b1350bf1d3ed848e87f0febf4d84698c4699c5f44d34a68fa2063a2fcff949c44d53a4a47fcd49bc74fa9926a112a31fe2a454a6cc5fe5649dd2c8acdc9b891d6d3722a832b8ff4dd3b2f84ed866b318ea15ef1b09ba6a1d6c257c9b107379891ba3c75fe038ccc22d6199cdc146ab8d89b13751dee67318ebfdee4bc53e373124620d5f98cde2ae9))))))
(br 126
(br 92
(br 93
(br 59
(k 8 5 14 0x1050ce8b223511d288a0aa7c54a88e925a45c869e22d1124218d4735998a7a5e57031214159f071f2304a33f8106a25ce767ca0a65071309bc8aa344169651cf68b77c4c81822e436567911a7c6c26b3309aa8e66e7498a493c48666526966745841a2c4586992c159e2274d484a322271096a8d2646907353fc5c9aa964ce424848b93cf619489c94898ba9329e8b5493b0714bc4d8e13373a4c20b4b3da2ddf2f)
(br 69
(k 8 5 14 0xce8304e5fe672884b66654d4b9c99c274f6ef1fe2e651061a47b1de673e9170d952e2eff096d362e4edf2c1264ca4f1ac9c883ce42ac7d9ca6aaf9edb220f3b0a1328328fb2b0cb1d3ddee2b0512b77819e664ac7d49bbe3a46c9ad9446e6a3db65fee909d3d87f27883b3d4f418d64547fc64285ff0704725c9e7b3e925206445138acac9ac1cda1b41bcf65f1ac3fe0e25cf67d30c8443cf67485f304e937834e430715643cfb2b1bc9e0a499e4263c1eca1846914b365fee909e6c9ae9e2333352c828d6c72ca4e8b2cd52b83c86732f)
(k 8 5 12 0x3e8ca7b1fc82a344852e264fe20eff41be40cea3142809ec146567f4c9134686cc442d93132892a633b0fb079086cbfdd3358194b1259086f89a5c9587f92b89b4d2e7f1317f94f8386589a0df26d0711191b31724b13969952624c3787fa765129b173fc4d1a3a455be42273b4ec8460883bfc7fa33650d935d3ccf1741aa428c36cb52e12f2d4987d12b2e9bc185464560a650c29915120b0740e5a973d835a5a829ec0d717414ca1c41bcba654999d1a22b2b2763fc631324a45c469b4cf5124a80a0a3fd1789cb4fec7)))
(br 108
(br 149
(k 8 5 13 0x98a76971d4d425c429fe3a88ac6770da25e6d8888b9174be4b498284c6bf1d22897c5c51c449a9075183245eb705b183da1e9309fc3e9e11f4f23affadc144bae2a4cbc1ac359266926a850be7969a8e9ac70794e83bb9c5f2261573582c3c8786b3cd8e6f42889a2e4d60a9d3facc518ab23418e6f428ff39cee930ee3ea5c46dd2535467f2e8535d29712d4ba8e9ea912e2751e2068d9fc21a5dd21ac3b9f6932a2798773ca5d469f1713e8a5a8e8e156a38d8d351c28c871b1461f4d7157992d14739093978fed38b94f46c4fbfc9793955c5e6a2346d09e47b4c639bc37a668b8a352cf31d28d28d3c749469f8e8ab273131272f25e6d8890322f635349facc4684eb4cfa1447992827627390ed2446c4e995ff351119f8851f6929ac560a4bd3506b97c5d11149a7c161e8b)
(br 154
(k 8 5 11 0x42a8c51a634f21e1f7438b83fa8c2ce86e98d836a1e8bc048bbec8290f20317a59177d94e9e117459b44062e8d9a4ef850d22154640d0f0838b9a69e1ec5856346cba3922e979b48b903b19a4ef2520625ef38a87f1d36113a45cbe2e1174991751c043da3646c58517177fba68633c45c5cb4c14a32ae45eb651d864a33c46dfee911b7fa8e621b482b1c31d4e414e94ba348321e25c82a76067d9fc928f398a0a3fc92c0c92c5d463fc34e071774a2e9e65)
(br 139
(k 8 5 12 0x4511e1ad3e9d0a13686d1069359889acd3a1d28327640df6935499c9294ed301e632a746829719429ac194f27b49835a266d47b1c6382f9adfe4ecfb4f8ab18e55d24a9428ab47a8c51a0609d36994f644c89a3c9fa5aa909d5984953a65369ee96584274cb13494a6a5a4eaa42756613a65369ee761a63293b13152a37d8a32cc46a7c7711d8092d7d9050f274ace4b4f8d9fc9c8a9266a892f3b93ba7c753980879cbc9693a7f1fe18e7f27ea996d84339560f72da5888ccc8ebfc9fcbc8a19d6677898e92032f0e934d0a4ccd397ce44ccce698d341424e7e99c4ec224d8f2d838999149d933558a1d3696a31663fcb2aa63b1314fae8a9a689d2721ed4bae95265b2cbe3246421f4f369444be96a4c164a8b)
(k 8 5 12 0x9d10a931166b20e29f1d8dba41dd6e223611564286d14c852d9deca24c3ea5c88a3a7f2ec4c22de620e1fd3b92c6e0a2ac53a0c4e926475134150a2ad0533c3c4e60a8891344515879fca78ab46626584ab8895d4560a44de68b9facc475e67f93b11196c9d461173f4744b516ff045d2e6247898a2c8f9fbcc27ea98e93f88cee2611627f1343e4b498281f5468b0979d90528d175b1438ca0e464a4c1e7620f4914982cee26930793da9c4c4ca4051523affa794d045bce975d09333aa6326b97b1c8d9e619f33267012a325133aecc48c95d9282a69f3329f3b98a8c23e664cc466675f31887aa677138e94f3ec9f9459dc4e221399f845cfd39a7c941f44eedf4f92d260b03))))
(br 128
(br 139
(k 8 5 12 0x13508d2fd1e23d3e9d06d4cc47cd60629e47c0c4190f49acd3a13a832960f34b87a4d52670ce19d3a3bcf64947d4787906530cd4494f24966a9f035d34f2a949a8c47942206791ed26c718e53e6a4e84e91ebfad892a6b5b2b69d7389a89a994b34eab7033d893aa5037d8a9454cf1464d5529340c22ac90cb35a895239c9a952694e9ac08d1953b0336903599ee7640e367f29e2ad0fb08a92cb19242455934fa5874995079a8518876112774947350d6a7a274b3b92713f4b11a4d64ea58a31531987ced261e54223c8cb3c0d7519a9359cd3c5186ba7c3e068b)
(k 8 5 13 0x25e8b04f9dcfb2119e9092625c49a8c93cd53e2858efb0a1117331164ecee4eef0ef4c66a33e9654c969319ad1c4c99f4b15728d319a8cfa5dccee2a63207fadcd57e25c5d1f4194febf08f999659dd2ca2b1c5093bab8928ee992633b518329fd7f35a7c0c5990f7790f484b309d3fbbe76166608771fd334b2973507f46853e5b214b8519948f41cadacc7f3d84e89a9b5474f35cee06e712713b2f29e50c566a19e0eecf4fa5c1dd3ea331c3e8cfa19428b9081ad3e53c749991d988f68b0f6368738b74f464d6a30d68dafc4f99e097b6cee325fc8606f3))
(br 103
(k 8 5 13 0x22f3b3293b3eeca9333883a4d0b150798788bba4ef1f69f3f8548ee9341606c10b3879e627c710931fe3a652425fc940be5faa63b19818819e7194bc1fd1981c867617e0da6711f2106d8bafe3b037d81fd7e8f2a44283fe428296cfeb30fb3fa7e369d07d9f47991b9acbc8d8ff34c853a1fc4ee9f3f13b9f9f47f9258d9de2a20a3ec6c889258dbed3e464969dc4ee4213f51989354850592c6c8e93b90bee06971de40c6f20c609ae4a41459526e912d40e9f251e69690581cc4ca236e92068da427798460874d0d25b28ff27ef31668bc6e9f153b9333bc4ecbc4e84fbce2a13a35308f3218c84ea0c1069d9084ec8636ff13aa4c160e8b)
(br 138
(br 73
(k 8 5 12 0x97a664bc89a0f3b63889cedf228ce91467f97f312767fc1e6a3a49dc1e2e6512e3bd4628d8e3a4639f3130c23d9dd19459f41e5666992b44d250f6790d377ba5161259dc4d8e18e3e63225f133bb04828c74962e25ca4a2e2631c45c4d199d9ec979f606157d167777a8c8f7b23a49c77ccc27f13549969a44cf99d8749a47da0e792c27d8d37493583995258bd94256794958247882c9c98d2c41e2f3322e24b17a5bec1e62e45e0a3be232b1f231e5e45d277d91783ced469f)
(k 8 5 11 0x34c9f1053eb1c4192b4bbe47d8c725c9f95c443a435d3dde44d2e14982cac899278cd94909312232b82d3d8e850a3958f95482bcad5123283d945190f3e892b251e4cd3f13182c3cd74f4592b4d489be45b593514f81bc82c1e768b0c992d944192b8286f20c8e9467d21e6b9d8209ac4d5e68b9f283548839f4828d6f959d3d0a9d044e374d7f91346e0a08da5bbe2e146ff45c7ca2f2514d7f87da0e2e21f2b46e0a3fc63c16af4f4282431717f499abec2fe1e8b845c3e0a1f6a34fcae224844fcc4a4c14239494fa56f918e146858b890cac28e576d88bec146a920ab3292f9a7c3e767f))
(k 8 5 12 0x10b1322e53e56ef0993291395847256ef40cc61fd3ec1095c85f29724a8c92f8389f24a6724a43d47077c883a8c77cbc45873cad2d06589832c4d2731a6bfc16cfa11eef37877b9cb8c0cda20c21a4c117134999c95a072554c74a220f2539c9abbc3f88f12f2192c0c498e741acc90865819217c842c64658ea2d3246ca597e90c0c9d94b04793e6b8eafe07311ce4c44fe4b512732181cac2069f9096513f031ce2fe071d5496513ea37cc65e625a28c7799d265fc4c28d2110633cb63623c2a65a20e424f1a6a345c1c2e89f5f92d4e4bf738a6ce535a4cac24d3e27e56215030655188535a4d162dcf94ec4687f1ad262343fb4cd28bb2c662e9d))))))
(br 108
(br 116
(br 139
(br 69
(k 8 5 14 0x506372b29e9d8a0c9455ca63644c8993cac87935aee5349f6199859b9c89d867e432721f62a233332829ca3295b9c3c942d32f91d25e476665d156285a739898cf2848f464454a169cac679de4a11f3323417cae4cdfe0db3367d0d06852b66785b994771191de7f133f8771132297d432771b11b679412b2a9bc9431ff5b4069a4f2b650d5b9287b89cfc494458d889dc41f535467f3e8ff0857fa5e5f2369f5087f2dc4ccee8cbfd0612c510d7630d2ab0838ca034d47d2c8091e5088128442a0c6a11ea11672b23628606779292b20c2d9660a356ea2a0d3e072526681c04cb35)
(k 7 5 14 0x29c5b2cc59906a923614e5f24a1dd228f7389f24c5389329dfe29c7946d3e911261b54e1dc9aa853e852dc0ca588d08d2dc6d5211a674084948a794f8204cf4d47a8c538be1f4a710642cfc4690a5f4089dc653ed312709aaccb703329270479945346d479542ce4a7935892adcb70308135b4e962cc818838c903599ac4f8a7c0d663e96e7649cd395895a7c92a9c4fa0c4f96c3bace367f))
(k 7 5 10 0x25ca346c1144c46b358dbfc22e5e1f4595174b9f93b4ad191654d88b2f84d6cb3f41c6dce2633f4ad190a5c751623a8b20e7f130cf2d89896e8210a4fa0e6b1b7faa467842a0e7e4ad2716550c8545c76264ac9fc1433e0b078dacc8c84fcb7414d63627c3ea6c58e934f08b29e6f59cac4ae724e64f1382929252a70de9888c96cbe4c54f1b05ba0c4dff03))
(br 80
(br 137
(k 7 5 9 0x2630314745a7f1911614ec73681268d63c1c496be176c7979de930526619c9d9266598833cc441b4c43cca8b045d6d3b33cfec249c9dcc415c939fc960ef91165449cd7422ebf4915698a331d9f9150cb31083a4ca8d7e4b052863cc761eb3)
(k 8 5 11 0x13380a047ca0217ca79bc49c3d162870f3cd8eb318e24e062064379840c65fe23227d198edc422c8e4956f291067da022dc5792a062e10c0ae778bc0c7f9332668387cc5f25b08516e810d392a7c5389ec72d82796c22f3592a7c196022573592b1cbb2f14e22c45a7ec73e87faee2e11aa78789f1175b1761922ea9ace361bc59c6c94895b1e2e8d8458e48d22a46cec4fc6cfa5f839073cc8bc0c4bc9c3692f5d84999d8e17656e770712631cbb0f17d8c4b93e939277989f8d9274fc4fa6c3795f43cce1bd6f7cd3e065b037d269e0ee9f29e1e52b53a160626c932158e0af4f12b4995b27cfd1615f3ca9c378ba9387ace4b05))
(br 62
(br 128
(k 7 5 11 0x24ef312723225eb6466932f79b1c4654624b1b7993b14d29e5b54a8d138ec0ca494f4c854c3ca5b1c49aec46de61ec8fa58ce6391987a2e5e2ec99a2c93a727f0fe4e88345a3e2608b8a9e41a450e828b2d88d852e5e1f4596e9aa90fb47a9a4e8c7086cf2da054717)
(br 140
(k 7 5 10 0x11d4291455c9f948f31169d1e42a481aec764a274a4a7c339494294911a673cb1d4f2f22a33c8b98f4f18e9f9482dd341529f94d24be0f223ccf171029d10254c764aa308e5488b04ce97858ba741ee1eb328e4740811cf28b116812a41528541ace2313)
(k 8 5 13 0xa0c7529116818c2d2561149c2d0e2ef9143549024e44fd5fb4879a5caed7cee34c12e77afcff232b8e811cf29d12e51d1e1e41fd165dafb4c13a8f6984ea3d161936107963a86b6decba51c4cb4cb0961b6d2e733f7cc4ca593e27e24c9fb7c5e9222c95b1c83d3c9f0678b9e6522743bd2d1343c87ca440a1e1b4812a627698ecbc1165b5490222e8173869cac23d0250552418e8f30ce27cf224cb717079a4a76525e434e2e49e264713b391028f10220e794ea7df2a30a309dc5ec28bb18834c9032c2b33c826c9f30b5329e77649e69227216ebb0313f612ba54d3bb0a927916650d39bca64da4a445da44e91318da61dd464fd774584b93e9d1139d8afa832b53b4c2d89779cfedf611a6b68bdd06f29914b2774f22ebdcfc12f4f27e7e147139ddbec20ba176dec9a49e5f305)))
(k 7 5 10 0x544f31d12249893246261a4499e58ea70a5cfe2627f1359a0c898d225cf23cc5bd2d0624d2911688c4d675d0a78b833835d8e2ea79783dc5c79a0c3396c43d3f44516b38991351a04475461fc814456641aa48788b4754612f47bcd8e232a31254c636f314e1028f518a789c760644c1e526c70f619e6bb1a042651689a0c6388b24445b9c63bed4618f4f2731336818df6a340a3e2f01))))
(br 100
(br 128
(br 50
(k 8 5 14 0x92cec4ee2eef24b032a2495de899034fa7492a5ec725e28d4f1473b8b823d1622e5f852766da8c97b1e3a11751a4d03949b40a79fc9f4d89b5fd062e09b3fa8d1b17f27282a6cce3a127ada6ca5a3699a7e5224f454cc99b6c36d16137173fc75ce0869b1de26cce44cde8b10619d369d14645c51c94d227c4f94fa5a6e066b1174d91520677a78a7c5d4627c8309297606494d29b6d9fe7627c63cbc99a5e8b93387b6c6da0d26a909b6d827e771706926e1edb3f89b136db819032069f073d3e1e1ec538f63fd3c9f81b6d3a019cfe9b8181834f3fa6e1edb09d3fafd5207f8b91743d26db638db13623d4d0fe53d1f176db9c274fe2343b9fd370315208b93cd2db2a4fe29f4b3ed0f1f69f47ced461de36ca7a8e2e53cdb87cec4564e23c60946470d74f8b823e674f87b9c19e9a4f9173cca34dc0d1735)
(br 62
(k 8 5 11 0xdb0ea6da5c36c4bc4e5a43ca4c4d26c70ee3da2c4d51644d2e0f27712e63917214993b07b9da2c45ccc92c3dcf91023a793b9fc8a22c459367913640cee4b4279fcc29790889a0e9705b38a6c8b08d26cce3bd0f459ac4744b917213b90f1e64ee2e8793d367f549748b91318f17498790d2a94d8973b8c783a7c8193e1ec12cd27f16db643c43d1b3fb6c16e6a1b54f036088796c348ea43cd6671778b88ec0db645cdb4849e7f0fe9f5488dc849f13b909358ec0c4d8f68d854a6e1edb4b883cb4969176d91790c0d8e236e909dc5dd28f1d27b0fe7997419e6a19c35975523a6429b06b878e919cfe22e799fc3499d365b0f640e3a40ce907f1accea98b9dd174f)
(k 8 5 12 0x47425cef2f12f290a399a526d25e22c3f917179a9a4a0860c5e6b251064594640ca74b8d431de641e3628c1474b2fa7c8383fa7e071b13658d270f948a312e21f534983da4cef29126a58f310f6db1e5223b1396db4da0d68325205f4ecf31743eda7f11323a8ba7d0fb6a4d521071714f3fc3c479520771ca3d461b70f4b8d66a0f3a8a5c0d66dd7c2360717a8887b6ec2c106b4191b06dbbcae5d3f88ba0e4549aa64a71)))
(k 8 5 12 0x13ed30c1319d42d88e9e7615269e0ce8dc8423e5713459912646711612cfe39c990d6852784b214b74f6d91d4ec28a3d3e9d13e27d4e08b296c79c9044fd2527290b312e519dc1b73f3293ea98192b58c699469f1b65f94628d3f038b85fc0c58c9fab8c728e77058385f90c2932b21b1ca5acc6d936a987860cd436cf3a7d946d9d46390f526563ed0512e36df69b81ca54e712061f49f17e52d3f038b86995b81c5e0e236751b69b04b91b2581ca54e126a4c5c4d9134b88f51b6c95a4a4adce2fc20e2ed3499962ae9))
(br 128
(br 154
(k 8 5 14 0x54c5473994739ac459362a44ec5cca2a51535bcc4a64a25d1e03f9a4a98bcec1774f8bc0c0e74595e2e2b71794a3cca31c73a3c526067990315187a973b10f3391b494a62f4f22e31cd245cee4ba6483a1e45de62531720673c3cca043cb74ba49a62aa93ea8c3e8b099425cfa142659892992a6c176a194d3e1e20c97d0c468833dd3c738698aaa4991264683d9dc46c3d067111622cf650c5dd3e52a109b8188b116bb05322c9d9174f47a749d9fc81a66b240e52658bb6c8193383823dcf6f24b3b106585cf2711e23c93458ff3306514b3294f4f4789da965b4fc0e2ee9)
(br 164
(k 7 5 10 0x17518e8b8db5b6671509f4188a5d6620a797dd4778db45e67153e9e4117338b92f98ba438879c6e624548da66f3b6863d5c232db89cb479836e1e9b8bc54fb4d24e8791e36d4241c5090c8d91b1e71727917749dc6a3cc26c8ba59d21ece93bc5c8d8bb136778b85da861edba78a5c0c81bcc81b6c53a847d84da9e96519d317206519b62971736d4236c1bcee4da976574c6d3f29)
(k 8 5 12 0x99639ec739fc89a3c22c818ce3f9951ee914d74879296e99d87918c8e8e9a7a2e064554314e2534b45d3dde4752f1e68ea6529639f40cb13236739e731a684db6d031f463942992261428b4962ee98e86dd0c41c7938c9445dde2763cd2e066149b6d99445dde14ea16391b0bbb7c5c23d430f6dd3c6d90745d264b441cb692c0f0a07e24ce279206e95089b36d072071732a7e526d0e23cc46677171b646499b9e2e83329172764ee9ee74647793b8bccc8d8db8991b1b713abcb4fa26d171c45345708216d5b2ea6c46d5797a66a2d3ee21ce4f4c9f63a45c8bd3c4d91740cca9f0ef679263bcd72f0973f91721f033293b3ea8c3ee5a2372d4191721e9313f034db6e52a9)))
(br 116
(k 8 5 13 0x2cb1726a0be22c22c8f4b779f62e4948344e767703b952654188ba2c4d5165d3eb9c828979f5b64160e05197c773f87f459f62e36c99a0622c819de2f2525681a0e16c81c962e5256d1fe45e072550a7e52931134f88bb4dde27d2724f3381a9c4ce0e39e3624ce79589892ba4cbc409164981966a9726a8b50bfc266a17f88ea2a5d97c4db603ecbdce4d9dc1ce7728450ca6571920a20a77285171377822e9f5112624c929f486464de46e6a7511b7fca606bb20e4d5197782a3493fa6ca59074991941dce8b8b84fc1c2d8499365b51839c9296cfa20e5b419d441e9292c5517179d88b917152ffa49dc478adcd525459352931554b9e36cf)
(br 80
(k 8 5 10 0x8c88cbfc63c5d0f92b6ca4a4a1c481a2f25a584b93b83c960a0f26d12f251f611eff7cc65b69f09f4192597a0a5244ee32f989c5424d3e0ca93ca4da31c24e529f1de1952b949b65e1f2470b66d0838ca7c13ef3a49f315898194da2374f92ca60aa72924a494c960a22e88d244c9b4929063b93338be6263e5290ef7c94f94cec3285e46d0f94cc495a3622e2e44df2031c3d2e24a7d45d3e53492524cc498a1995174b7cc65b6bb)
(br 62
(k 8 5 12 0x33c39e5639e5f15149958f9778bb6d8db4751121e77be4d63bda733077958ef678db4ac77b3e8e126f91f32b054b9e9b2f8a90f33c549b6bb0a33bbbe677b02da2d9e538ef18ea70459ddde639ae5e12925dfebb206cf10233d0331cb671206738bb3bbbd465643bd2db74f04b9323bd1d99aa4ea3fc6d91624edb499443bdcf591e644e76276db73822e1f3b49be62a5d10723b335d9070be20ccd3a27654b6c2089b6dbe62a23a4d5b6bb1b641e8e2091d99a741dce7a48959b6e77cc5423b1336e664d473a3a465137cccd3a8ae448e252a720e7f915739273ccbc4b8e725c3492e5b6785b504994653a1e4a98a93b94a8c47454a524199856e93350d29d0ef295db6e9f25)
(k 8 5 12 0x13a4fc0c8a93af91f245c5dd34eeef13a67851b3d3e8f0a922adb738679774d3b8bb36c7393a13a94c5d76a913a53d76f92da0c7c913819ce266f92da9c33c8b9b6830db548a329c36d06bb7c994ea29c40844df2835d99e350a9678811dc4ba3d462a53389887aedb76d8e86daa454c744194920e89d8676f9067358f9afa9c408837c8ef36c8ea6c4194f174e89711d3e6262329726a776da0ceabb2764649b51a0acf07ca8d058386daecee43c8b98f2f18ea31197f93f8b83ca6e1edb06dd267e4adfe28e2e13b82b1ca383a7d2611e24ceea309724d36db0974994636ca73c895a4e0a9f81ca64a71))))))))
(br 142
(br 116
(br 123
(br 119
(k 7 5 9 0x55937110994649b88b4c1eca2c652588a8c51ccc40a429f88b27ebb5088b2a6bb498ab34c9fa2d0a2d74748c58c44a29a6505568551c4c3b8c94489b17737588a2ae43389b5886d49aa6020ea1529358d8422cb7abf61339213d9dc5d88517c7f11a6754a26273b)
(br 114
(k 7 5 10 0x52cb0a77152769391b4ec9d8bb22c9a07f3b9aa2553110be5b51228cc13a9651164dccd262a453cea53e771b8acc49b99e5fd1291c64276b13b822e669308d1d527310a3c6cfe51c55ccc4fced46775492913327e96156859faa63313)
(k 8 5 12 0x4944da671929655c4c0ff5f116f389879c4c15733989318a93b2ae27574287f4545d936b1888558fca6c65372469bd941e68b9b845cde62ff0fe0a258a34ce2be8b24a77225e7136caa4106896c851a771523244a4c9dc44a588b1174f44b666e404e224b230852da84496368c915404809c53757038a6e033b06526f15147019db2451901448f348e321dc80a84988a380a24b652e6ed94f86712567c6c9b8a708322ed32599a361fc3fc8d3380b65673516645a0221493a7d7e4ec13f3bae93bafc4d31277273b88da7c2f89d9dcfe4d4809fd3ea334d9249c1f552ff1170126228e0244491c04fe0ff01938ff103010a32aebb132273154a24978ab99a3646e9e264246ff5594f8daa6622635d899dc104ee5383faccaa8f6509b44ee8a7d80a6db321)))
(br 128
(k 8 5 14 0x9b246db1218983fe426dc8c6dc4eaebb1356d889a4d5239c7fb6d774b13573873aa6972717649c812a546508bb1b64d8ef5d8a393c84a93e8db25c49a8c77aec6d8939372151b2479840a8e2ed9c39e44d9e614c3e9ddce142f34f93b2764dccc9d85b26d52a38b8ff0ffa2aec478937f8469fc49d0caccd62e3fd774b12e4789311b712dc25e9e7f88f2867f8bcd4ee285174dccdb6c122644e424bd132869a8a98989ba6b1526e9aa2a3926a4d6766d8ba8e963ccaaa6b173bcc922e77a4c51b9c1e743aa8ff9a9430db594d62ed914f9d935146e76484da872111f176ce1c26aff6d8b730a8d2a450d353fb249b8bb06663041acee2858277cec51a764dc29e6d64c5d82e793a2c1027f6da4229edb485424c453d52f3044aa49bb681028979aa44cdfe9baac85b31b)
(br 127
(br 108
(k 8 5 11 0x2ac539fc3ca8c1192fd2d469f8a0a57358da7c4d87d5d852d12246a5a25064daec2e87720c9b98a5e7e2865b0a096e87350ca13644db64226ca0d2c5cd3cb7318daa426e42899371435ccac9ba5623e63130f62de26bba589b137290fa8ba6a8d2262de42235658b9439ae666605b26a4d67895cd4fe8d26aa595b2d9350a7cc50a1375b9a96d53438d92b1e64ce6b17135448fa2cb4b1f4baa9232232833bca498937a7a321947d175521ac509753e8d232224225293b9fde64e50a2e55b4de6a464b294f176bb3154d0e7e8b)
(k 8 5 12 0x14275147170995c8992c429a5f54a26224d43cbbd420369d5b6c104bd528989a56e549aec26c4db9646079379cb235d8e52ca9325650aee9608b5d92ea1257119f8714c4a08269d6620a35fcd64aa92cc30516a1089a095b95c4636cf13f4b84da6f716092b072aee27571ca1f4b151d2d272911a3a89b58892c6c930ea9b09b26ef388926b113673892a6ca189b38b6d26c13f89327e9bac45385096c4dca562db4b8ef4444ddca33e22b102daa62e958589df296da4d46132b908958820d352fa2444ac5cb1127e6da844acdb608db0de19d37314adca935d8bb176c10c1236c2930a92ee9e4dcbb325131139d1733))
(k 8 5 11 0x27c4551622c95c552ecf1a69b91322a5b4dc44d967e19f1b59ac48d8cf44d379085cd34699339291c4de36b313746e9e8b24a46c44dbe6e9f9587b1364ccee26e7fa78459fd1216f13b2aa46785ba24fe4ad432566d45acc8da4a95a7e7ed91664fdde44cd31a62ee7eef948bb3bc45d26d31ce34d299d9fe2a14b8996eb316e4f8b79f89f69c5db24ac77ac434dde44d931516634cdb8992b1a6b177ca4929279b8a1c6c4d8793f93746c5bc4d173f598d31429ca14429a7138bb64da1463690b2b2629b94b50c2dca527132262db1398877176ef94cedcb05))))
(br 128
(br 96
(br 154
(k 8 5 13 0x77519f43f95252c4cd474f9db6c52d33518c72a2a18324eee72865f4b22b336dc5c508630e73eaa6e252ca18b897a6c1c536a302da8cfb4b27c4cb1e460e2a92e666ff18e99854a2c45b1cfa1533331cd614f7faa42a53b2d9dc22a7d54b9d46f313264867c8cdb2a4c9099639f5261b626d8f1950bdc1d5723dd321f59229ea329f338c8994649389f99a6c678a91525c96e9ea3798c912e46ae41b7319d8a733e46531722a6463894f649dc2753e2c6764ec51d3c67dce47190fa48e324c87d64a6eaf03)
(k 8 5 12 0x2d9133f9dc3fa7c2647bd3e670307d3c84b4f27d3fb1c799261dd379393631c639cf4f0f3468ff4f9dc9d85d09f499e5429b8b88bae45ca66246a790e7629eb9b89fca7899b248d1c4ee53d292e6e34309f28424e87293ca6db625a3cc899775799e1464898bcd734f0e211733a7c9c2d8798df330714fca4f24ca6e066d13626d136487526d2613e5323253e536d252ff5c41e4ea4bd063ed369312e25c7f9193352ceae76d92f27c93bec51a4e25f4b6d8cf2e44dc5676930be3cd060a397d2c45c9c51c54fae78b89304596c729f1dc8d8c707549d2eae5f0be2752e7d11652c3ebdc53d627bc96ae4fa6e06a9))
(br 108
(br 146
(k 7 5 9 0x99c652712711e459aca3798a312ea10b33ba64408654ca9def35232464409fc29d1963cbc46e6ea379c5c204fe26d3213691a362766a3f51867a5c4b9741bd4253d027b26a4d93b26d2ea30a78fcee4da65ef03)
(k 8 5 12 0x22e81d3c54846a3d022a4795ca8c549723c8a95183ba8ca14d9170f22fa8c8e2371710303a78a313b3da045491ab97bbcc4492d25e9d9ecf231e865b84be32f326629c8ccbc518ef3379c5c5bc0d023cc28d0208137a253ab7908d41f47fa2f4b0fa44b1d524545587744c8e6a090a06a9a590347d3e3640c5d8a9a78fc89a066f0ff51899bfd1797cd56e2dd2125aa925e52c54d3d591fcd4242ad9fd8f431123e8da2de420fa7718e8954d35e65d20640d361fe9ba182249b99881adc81a6f221fc9ba1d6c448a1c851e484224fec70caa97f87f1ef352a69f311520fea9938a7cee06cf7984d2dd4312e32464994408fb214daa45494f5d879a974345c5c325fe2a45587b9194d7ba6e9ec797881c9c9badc45c0da7da7c0cfe0831dcfb4f54d2c33d122dc7f53bcc9b8a77b88b7f94f0fb2381a6e3699))
(br 100
(k 7 5 10 0x1ce9d46c24c97458459ac195ee4da4d521363bd2182a4d8e13abf0779e52653c3fafe06a99283fafd4b05d5fa6e36991b646873a2c9d936421169b548f72ac544e3179a84dc84548a9588264fea94dc0e3614ba7c0c1fe06bf07a27d172653a38cd64aa3)
(k 8 5 13 0x18ce7091b1dde12ec754d347783aaa4416461b4a93acb58e24c2ae472d22e9d9a9749084994609391a8e4e27667357788b08b3ba421ecf7ab9841ef4f509b58e9913a2fc5fc0c5f9fcda10336b1c818819b4fe9d478f71ee738b1819fca89174ecd41d5262765b81aa547251ce39e6681889cec73b6c96a2c73c9c5fc0d5249416d17611ce2c69a162892e933210ba174c20fe9f2068b4ecd546b704ca2c53552f790845c8445a3225eaec7508518baa973853ea3251522751b3302da7c1753ea999d2c27d522644e975460f746c94b73b09d479ec3191a8b81bcc28d52224b7908548549756f210a36d87d16f4d16e9990cecee2ed4233c8f16e1fc9754afc368f354d3c28c51d2d522a43cd533b36c942fcf3938bf5ba66071b))))
(br 146
(br 108
(br 80
(k 7 5 13 0x1a6b144c116f32dc9ce14da44c4daeb397cc142334d698a75b8934d8f92dc94854c779fd452936a6e0a10ab716e6f13542b3c538674ba3d6213f40c6627030b35b9370f659976b78c853e7f4d20ac712624e0a58acd370f1039390334e9e24f038c92331c93be44f87b37c0c63c3d36f7)
(br 92
(k 7 5 10 0x13f8bc141626d5b9521955d59c0c1573f214a354bdc3e8b71e7113c834e0687a142c6069d9a903206a30fb1154c6451879aa445b1dee45e0a22e8d916b331ca987832c5c5993a51cd44293a6d12e458fe47b4c4b89751aa6074f0f682847c4c91a8c4d46d4e8f31169d699534b16622d3a1e4da319ee072b)
(k 8 5 15 0x9d22e45d8e799e447887d0c9fa3c7a8114f8189b7b8ba26c8329887a5e8b5b90351aa434d8e31cf22c444e736d7c823723a19fca914612389d448b9b424be4fe2227922e6d0f34cbe5a654882962f9206a914cac7b9522c5f29bbc840a8c6d146588c7a1842ac4da4acf7146797c9fc799397c8f98b89cbcc8f818a32c4215626d06d58be656d310f638519e41ed626d2ae3d8a32764e3dd8e81818ae92782bccaf8b1699921cc0c57c7b27699d55e651bddf29b0f781a1e0f781d45e6257132464bc0d46a92083f93ea309f20640def4d7988b4784fc0cf751a0413703206f709b8194de63dc58a530351aa6327d)))
(br 92
(br 78
(k 8 5 11 0x7ba0c7b90f29acc0ff999ee4f3aa0adb1f267a6636cf97bcec33d3e3dc6dafdfe2648b16ca3898cf176a38b8f70e2411fe7ba7c7bacc7b8a23aa0adbab88c91999c4c67bec4f9b65fbde76931662773523452cfe43cf911e6d3accdb6e71b628e6a5884f87f23cdabf0dab167919126851164b97e6d08b4c9fc5fa32a37b819cff710f31c553511165183fa8c626508b13ea3498a32dcf32d83faa48b42c6457e962a4a342cac9c8fe5b8b74f86b8789a96e756dafe6703)
(k 8 5 11 0x3dd17032a4851ee738bb0857bafe066d0db428e726a3dd7e3dc7bb3d0b03369042074f36810db6519b43fe363fd03a797576304850f34293b0e2f315179a149e6d1f228c7f2a6ba57c264ff033685b1a6830826b42975ef651b64dd2b368f21b4f90be3ba4c9da6e8b07f639164dcda991ce0f2a92a27749a8d7641481aec8797e2149ea9678d324edb40c69919116d3248c1214e208b69bfe6ef910a24c45a1506a97b9d4518a32dc51b6cb33c87511e8d146db11b6d93f4cd8e59a166a0ea31a7e26ec722631b4e664ecdb2967d7ba15f22ec1fe836988d8c76990546850f779879cfcf7598f340da640d768d13b3ce7e3fd13699331e73f1139dbddf24fc7b0c65b81a5cdab1))
(br 100
(k 6 5 10 0x18c54a72305f33b1a71107a40d35a8888a0640e76c117e3e51e8558873bfd0f1394d933034eccc20953290678190f4b9a610d4621e9b5486da5c4fb0481ca54e71)
(br 80
(k 7 5 13 0xee3e66e79234428379fe9b368856387cc65b64d046ceef71c67231c2658ef78cd447b8db8c8bb1fe4ccb496e321c4eef77c9d44d9053debe69863bec3c93338c0c7bdc48a2dc990f76385baedb74f1fe414d345d3f2b0db20a6dce61e4f9035d99e1f47b7b8791c4ee9b3689b36c7d08f219052ed366d22e7d94e4649b7bcddf329)
(br 56
(k 8 5 12 0x5da6cdb3909d9a853c0c739b626c379373381aec14e6713ea381bdd03190f76d93b147170860ff4bdee774db6d264ac9584f9e4a30b6818cd2c3b9026f0976d86d1e6724cdee27ef70da933ba6e07290288fb4ea6dee6783ddfe9b45c0c47f9dd37291ee43e9a9486d8db7ba743dd3b411b687ca53757498a599e7bbee7606d96d3a9706f7b8369de523dd3a9b81aa47392640c4d06f5d9d4739139da766613e7f84fc4e76146ff14717b2a4c9d86d9f87fa7e1469dafa6e7214e9b0de9d4fc0e521373313a3b89f13f291dd275712e51a9e20b4f53905267294dc0c414ee2526314628d3b054dcedeef9)
(k 7 5 10 0xabbfd3913931be44fe2246451a760639d1122efba3aec40ca9b48e727e6da22b19b873bfc46626f912e3e420aa537034eccc18e0644451c0c26d6240d472354b3c3e6728cca4898777c8776d93536c4eaa44ebe50a2c4f98894f44e7613a9b0a31a654a5e9e18d4d27536410810939f9d49fd44b610b57a68a94ec6606f7))))))
(br 140
(br 108
(k 8 5 13 0x3fc2adfea904d638ab9a93754cbc318634d8a955bdc9d88b3192f9a8ff2ab2f156f754ae4556767fa5e125527d2869d8f759859cec7f943979ee6322853c3d2f0899f967133dcab409ec87881ac463c4d028f12b14d54ae69644d2b888918ab89b1ca5828a2c42881a59f5a7179c937137231571312344cd5ee16d352e51309d5c852e2eff89ce606a324652ca5a533f5482a2819c850aeda74b8b93329ca68b997a2ca69391339aced624ce26b325e89aa61e29ca588527572a32962734b53ac49d89f8de65050b4e2e819cc4e06b726626f2b67867cad6289822d7244d373f99f4b25e2c41f4ff4b8bb4caba9614b45c4cfe1627b01f4d679a6d2d4ec77f9310f6a704eccd72a30b329f4d53ac606296ff44c44cab468a5cbd3744c44cfa8145d745384eae5164d89b93c0c4e94b97810a8b54d2d119bcd5eef3)
(br 96
(br 123
(k 8 5 12 0x729f6a721e9b152135ca53497ca5b67c9133e4a6a52145294daa4274b64da7eae9324e55e7e27e664a4ff1e69fbf8632668108199a754f0318e4bcdb3e44f92f6dbec4cc997c84d0ee144e35f7286b63d5d263e55188899a721e58e931e68d132265264ba1606b91f244d8e394932a272a6d0a1e6f93949a9f2b188863a8c49d5c2265b4092328dcb394d46d93653ed60a79aaec29c929babcfc4d86f53cce067d04fd5e5244cfb639b64cc99bcc998f31ecdb1e69b9bd94418f65d94f79ca5f24ccf327c99c0c418f64cc6327cc74d9b620c87cdc7a46d966aa1)
(br 153
(k 7 5 12 0x5da8c27eaf1314e678934d49b12b4999f5d51842a7e261467d19e2ed9672146cf79c0c33cc6408dbb68a125e8153c3c9591329c48e8ab17c8a91631114ea187cdc39c7d5189f898f911773a04a9878812731311627d3989ae45193613757549f6069d)
(k 8 5 14 0xabbfc54c3c8b87ccb5fe87d2c3965e6f2844fe2e0a345d26a93e4817f86d926f916549aa61e5346f819c46d9022571154853e762c6ae5b136a38189cc0c9fa5ea9879f48b83fc8e262967f0e5979bdf6204458a3548e70752fa4db6b914f5494d39db67d04996df2a17f86f8189f98d170c64450227552fb0a93abfc16d4f0358d1c1c5460fa7121e43e5eb95490f2067d728b927c548a97dc5ce51464ed7303b2851aa452d52fb1624e447a6a7151c0e8ecf0ee4790f6d8a70ee6da4c8e36c7db94a5aa4679de9e07481b3c899469d4f852db6ff3ec773e8db0f2c70f20f293abc0c27d26898bb6dbe54329)))
(br 92
(k 8 5 12 0x24f113cc93858cede70318e8789d394499522a61f2f518ff4fcb12763fd0faba9ea318e91cbe222fd0f5748884bafe06a967d447298e40d352a4b98a931e5ebb0857c99eb1888d35b87f3fd512744ea5a24c977dcbc4be5a16144aa4f3111117cac547471623889f13e459fd3a4d61e08e4f2a438a665e22c9945c7392f2c6770f1622653b035b89fc4c31d766789d98cb358c0c6798e59897a25170f888e71622a59f110a929ce2234a922d3b0379ccc3ecc60e289112f955863aec8b08b638ab42be44298e3edcb2f4c891c9c55ccc91887a251737091bed8e6d8992ac99db5cb3913348d8e3bc9186d9e4bea90977db950b2f5192f4cc5985b50d2c4e89d4588b54a4f030a5a7e4e5145fd2e6e1166f1169f99be5e6f7)
(k 6 5 8 0x2ec4b451ca4f77d8850f73e93e1f2f09b33c9a33c5989927bdcfa1564cd3b678ab206cf0ab7b91eae95a8d1311))))
(br 92
(br 149
(br 136
(k 7 5 10 0x194c29b4908f363966791463e428e9ef33ec54544d95193b588711e4a89b2a319ebfa78b129ad92e8b1544a7c56476d22612e40d473b588c734e2ac91033c8f94b89f94f45bbc519162acf2892c448cf9b68558f289aad457628c8d98efb16646bce2a0da7f29a4ecfe1fe9731db5b27b)
(br 121
(k 7 5 11 0xb323455946a91825445188d3dd6c54854a8e9e6b42cec23d8e4b89f53a845484791a6d13ec12a6063fc54c0c7da7d2e4ed0345b3c519ce2fca717e3e5469d0bf4e9636b14e4b93f5781ccc598978184592ea39a8534dab10a33146825cba9f29a9083998bfd524848b12e4592147c0da6d9)
(k 8 5 14 0x4fa4cfb1f73b0a5aa5fed90e77faa267a64899fe8185f0de819dc69a648b3a85f1bca34e8ff40c3944bd26a97fa0723a88ff41482c0d9e12e9f45c4e84fa74db4789d5189d36e86ff19e44d3b03998698274ff617cc4c27db627d46fb8ab0451a4225c8992e5f88c9aa84589de664d6a2112bb7388d1469f1562ad46a96c8ab82d67db0cb5cb151a6d98285898c55aa4a0937146a92862b2d7d84c8b1226a2bb11e415312e90511ed342b64a8836a429730827d1e4b1828ba594724e614d417f513f88b305534baa8a94849a952bf98b3e071b)))
(br 152
(br 123
(k 7 5 10 0x9db94db18ed32469d89d9dd0a0939dbbd332f12e277133686f31c1c9b51a06251c4c5d9c552c122a304a5c0eba22681b04a08a30b391c0c3c93b1cc84ee2426f5457e8554c6c194da0d68b3e44b91703206bf6986b096518f9449215f86728e7685041cfca22249f9748589b644ec855189d91a6b4f92e45c0d52f3)
(br 108
(k 7 5 9 0x28c90846a2c51c6e9e772362368522e8da8d5341045b1de61124f92e5d22ea354944548a94491e44c831513f91b8bacc9092f8ba2d6f0f0b75186148d39051aa682890a35488f69d3e3622cd31446791321266b9885a7a8de703)
(k 8 5 12 0x3fc6da4c8b846a7de70305d106990ff54bcd0a2dc3389f2dbce06890a9429262161e132b7152f381afc2d98e2ddb620669adcf332a9c17eb75487950921498b7242a124ec22fc891124d09d4495721f3b5bcbc5f94e4d512f314653e7e2fe6a8b822546e507f5fc5df71b4294113e1d5b69d054a76b34f01d50526bfcb67760c54458d30fb9abbc4dddec79787f0e2930ff4f0ef18d323e4c74b8a94999420640cff1b5488dc0cc6890fe8da5e775189322e87aa40fe8d7f91587b6c7287f519b74f08dcd6067760aec8782a5fe1052dd5e0677608fb1fea91fe8b09d17f3b9a92111a9f25c3ca2d53037990321ea921f2f0b3167612e90fa18770e481bcd532113e25c8554afe36cf)))
(br 125
(k 8 5 15 0x117444274eab707516d0a4ba8c88b1c468bf4289da3d8e1b472d352e23c1f489889345b0f234d2746ec216d12855198c8d8ef9781fe26536089726e3965e5f25eef11749a067f51aec1dea3888a68f342ad288ac4478855a5113ea8c214779e62321063ac542a68b1889969e11b42c5c9f0858b9b7435f8932764dc87cedf24ddde90c449083faa454bbc4bbe488c869e18ef90f3446423cd1b8baa51285aa8638db3ed744d5e65b91360a8449caed35b60fedb28e2e930c68b92da687d1b6f90a96dc5d822253526e28d53178da148d8c72ae469bc46c31508dd566a2edde40cc125d3e40d1b25ec112ef354b3c31dde156895490306755aa63640cef1ca215de6331d321ca97608b885f9b6370334cb09120cb614989d97d0aa9246132652266e97bbd46f7)
(br 137
(k 8 5 14 0x274bb1f27f04ca76666cadc378fe3de2218c9f43d2f518afb656e3dde6a912e4bc60ccd760ff5bccc96c45b23cc60d7c55bbdee7703be226d58854cfd2f79808a9d999216cadc20cfea59e6a9449112ae3050a36427e76f779aa4588b188bbc3c879c45b2b73bdcc27e3624db63e5621b7213e4a91522dca990d34548a990a162a1533b34c9dc6c9ba76f37bafc8888d9d5177f91b2cb2f22e55d33390c1549430f222f92ca50877a2622445f3475d93723697d9428b5d97860aa45bc155f9bd5c549ca2dc639f451aaeba2ecef14369b960b2d8a822dca90c6c34dca90a228f077b1d76990935d82d90a4f8aa8cc10519a72145cd645adc4598207da8a2622f90da4c95d1de8d95d97abf550fae59d8b31464c8ef36cca9d73c3e662235d182e513b88be4889e64ee1e0eb3b60aa44c9f25fb4c9d9411466544bbdef61)
(k 6 5 8 0x4cc99a8c99c3c919158288b48d157bcbc10af7519a63d8cf05d90f45a2532f79dc448a822e67617f83da8c8aa2d6e1a6458a755c54cf2ee2343)))))
(br 152
(br 80
(k 8 5 11 0x36c6dccc6d9051e53e36c6dd3d762067d9e54f29103698db253034dbdc8a8db31e521e489a648bca60618ed31dc02bcfc4fdfe527181a6def5d1037bcd443e422264f43c53a1ef7638f721ea190369c848790309b27a664226c4da7c4da1e8b7bcd63625ccf34d2f19e26e4309f81a9da67944c19e6a31e4226c971a64697c8da9e0689bdde620c3e5a6136b387853c843e5131381a144d8ee4e445e72777caed6ed9)
(k 8 5 13 0x21e4562643dee4d27645cfb8a9376787f2db0f7b8e440d9e1cecfa187bbec89a1e6786c2148b532685122a811ee3ca1471b6849bfe5ea309aa7c4da2e366391321e43ea28dca49093542c54819f24684fa071b9abdd46c92063cdf2287172647f93b81863bfc2dcbe53c0eaef305f21e994aeda0a727d0a9b324f31b908bb0995da2c53b1c5ba3653c3e5e22c3cc548ef1b3f98f030a1ccca5a431b24279dcc152ab8dcac7997645cddfe4e5171e62a69a4e68e2a4b76d8197d4613f45de6f92360b6c779d0c8d1214c845c5c22c7942d0c45bcdf2b727e3cdf2234f311b3ccfea32491b0eea33e455851e15ff4310630b3f506370f42aa6264ed130c787cbc22d0a277572aa2a69dd5eda51aa6420b3338ff2df0f54a14c90b333a666b1b0834294d26e424c93514e53df26f8188d0fe1bd0aa989bcdeed9))
(k 6 5 9 0x1152645da2af920a9d8cf206d34fca445499266699378abe6c23e445aee57130f213eff127242d353c0e364dc90c9c4b897938cc49cff9b92140c81b4d4e7918e698a6a5c8eb17992b20690ade26d9)))))))
(br 114
(br 116
(br 62
(k 7 5 10 0xa488ca4e072914653e07011ee44d353de771512333e2211b678f71ef3718c4420ca917f2dc0e2f019a877cee0a4ed4945c48ddf3514977c14276a99a93513b9acde22f78adb48287bc548291994c4c41627494983f92b89c167646489a2e4ddef29818458e3331df2b12b44aec113438da5e4ed5799bde235d)
(br 70
(k 8 5 14 0x11341485117808fe53844e2f294156303053a44a336c447b9172535d203054991946d9e711464641469b1154a244159e227054d6020c640a8c22f15a6a6a454998cf4d4d622a944db4808cf4066a29e2a4d445a0b4107f47d3cee06f1fe6aa944844cd63222a4562eef253130cf8d844ca4a5c5d2612e51ca428d633388bfc25628e67111132958c0c113137f86725c55855a2676a988bdeba1ec8a8ab50e22a90ce0fe6754899bfc91c0c1167f778977f9117bd0c40e2f31094bdc8ba592958c4cef730db9191527f179d84ed12f71eeb18888b20a80c8c80c5e074f22a33dfe0974783625cb327a0ab181cae9a4d)
(k 8 5 12 0x999fe828778ef3f85baa607018ba423dc3be76b18888b917609a440676416267ba262b550ee449821032d9dc1bd122da4d5211e69c4419d12a9489113dc456571311f034b89709754cd48192e47d3c25dee2a62ebf1b61bd768920a4484bbfd9e8acacfe1150de1be871144aa5164d20a898cf7f90110695a2f2925644d17589352607f3bc4c4d87f116ef1de9b2fe67171135d8931271358c14f79d8bb44c4889dc9eaaf719e1de777b936222571312626d4f170f70df11489134b88ba9cbf26ac6066d)))
(br 92
(br 141
(k 8 5 12 0x243171ce80d048bc546d87fa25763ee2b35090a6603050db4ce324ee2b5d1017f91973899b9e7627216f3981c062eae9178a91913b8cccc8bc566a3dc7bd760a9d2268a8f726a89c55fe3de0a4cc828bf2ab137fc547f9de920d382c4c2dc532269e2dd7e2243de825f9fc4493490a2a6d3bc067622695ccdcf4d135519357f92f0fea37d88f2fca6cad621774d1773117650e9a9acae661fca688f1fd0aa313e988b0d3626ff0d312fb09f627058a94f1532f0b64c8772f34fa683b912226874d08b3bb05522c483266bf5bbfc5345b7f85ba787f938134fe775bc1602143a684d0fea998bfd0504bc4e9a6d905075414e2ffa1a32a30fe9389744cee8ca65ef2d)
(br 91
(k 7 5 12 0x9ccb5f71724229e6240c738bf819177ca7633332660fe47b9e1e05fc3e9a9c8bf1711e2324f3fb9c2fe6b034e8a348481c665b0110a22e45d7e857d87da320d67f2ae8f5fa153a1f60d34d7f8fb8b83fcbfa7a14db550d33f837b05194587dc6445df6bf429365b15)
(br 96
(k 8 5 11 0x808f90619ac06321f29ad5c24cf77c86d9eef9a1cee2a1f31924648dfe1168b9fd261eea926e53d37a19fe7715ae9f4919310f71709734936021071711e3fb9cdb4d1038c8ff8989588b3c8fb41c5c7f8ff99c4c45df240c8bbeecb195d8534feef0b64ee9a099b6dfe296ff54d34ef13466020777f9f23be2f5507f828fb26f134b877c140ef134596cea0ff050fe971520ef233f96d0a4d22653c797f8a7bee768b9f62b2d)
(k 8 5 11 0xef011fe7bc84808a6a5dfe3fc9bc1471a187fac5a71310373c64968589fc7fd457640e6606da6a06632762eca8cee6626a9d819fe031721e038bfd7713968ef8289aa5aa90a6b9e2eef8089d1a4638a9808ea4d10f44d319d83ed865a4910553e563ddde4b49d25a7db0a62858a87bb1c42a747bcb48a91596843e67174ecd63243c2ee272d4148b92d8991399d540f71777a4622c45cb49339d122272d08b55bbcef0121e39eba3ee5a43c96a47019ac65332f))))
(br 128
(br 96
(k 8 5 12 0x1a519116818459bc5894d0611b4f033c56663fa0cee0db2345c5d6474926611b23a4c547bca53626d534d0b705bbfe3729a7a3246c979df731498aa374f0eb194188dbfc8cb6d054dcb40fe773487fa0b1b107174d841a0643d4349ca4da20634d344d1b648d9e3c89b0ce8f34db51a206db09b348b3d0e5211f296dc6c1fe693b8ff466531325305969c422e28c773b8a9394546d850e765b3cc8eda13ca91f659c7fd263646e7226c7fc4d3991cb6520ef291430d63fa874f879398b9a46d89ba86979b6ff54a332d119879fe0e2cf21e1c59f3b91859eaf19132ff7b93b29f0f277436ddb66a7d)
(k 7 5 12 0x4b49d2e9a418cba3bc4e4f2630632ecb48191e40a3546890679a94344c1a915504fb61226719692d22e1e5cf5322e43d179985d22626bfa688d07da0833dfe5bb083fe872938cb44b4e21d43f8ea5d0bb879a19fcba714d894c0c819437fcb5134d8d840d3a96c6c738e744e5a4a41b67fa0cb6367d4c87f17f2d0ee45d1b5f848afcbb4d08bafcfe206db25e1fd7f1b96845c8bc6d7e7f4e9c56ea9))
(k 8 5 13 0x99d34a68f74d5298da8c136bb252f7268e70feb70bf73a531b4e92d444738fb97833e2f37174678ab7b9362207f26cd49ac451aa344839d9f0f11596bdc2532d7d87ba761e9921e27515978859186dc0c4eccd151036dbde6a40c8199e71103aba269994c6c4a454513375183bd36a35d92d10a8913e5999196ca44c84d9ad2d9493def113e8bb29e49ca41072f2ec81b3e528d14f818e77791748c51c45353ed761de9aa8c88c3d9e25f0f25e6dcd42bf134b4ea9d9130fb3fd7c24edb3babbe62a3ed1125e779dc8189340c81c6d11aec8e52296f92143e467a3729ae89bca66b031372468d93d9e18467d449f913a38a7b1ca6bb117b9f58319))))
(br 130
(br 108
(br 146
(br 54
(br 80
(k 7 5 11 0x236f322e65081b3ec68dcac4fa727c89923d8e44d3b46c0f6b3969942156653606206a74bcac9faa2106b318e99a6c1cc72708db3de631d3f27e2ee5a5523627d8f5112727839232460cf5ba79bc3ea7cae92627a3e06126b309e47c0c639213cc0455879b6ca61e1ec37d3c8ddb44292fa1c9ccf7ba6c7c9033b841428419dd76b7)
(k 8 5 13 0x10f1ec50cee9926b170fe1fc994da0eb309b4c9e6c718e6513fa49172ce5645c3f8d34887b538a7a7ea74dc0c8234ca7a7625c25e9e3b9fc0c4fd6695c4c898a5adc32d3e0620da717aeba44793e2648f638b33cc639671314d25e7e10ab3899dc3a4f24c83cc0d1622f2d8dd3c9696b19eb61d279264d60d29f25627ea68b896a78dc9c5b5f20f2f345d0cfe23d2b0de9f116949232baf37bbe4259291c8f793848e9f5da8c0c206f3339e49687780903748f21d3030f2c74c9440967f0fee9338831bcf6b14d8b78671bd3625e9f3b151a68991ed13ae8a792e933f0859f89fd2450dee9fc85e604ecac964d9fd32f90663ca2c3c812c7bd365e4f4cb1c3e64e8f11e0a68faa84b0fe90a6c9e3ca7da67d))
(br 62
(k 8 5 12 0x1031664fcef1307945d3c59d0c899130fea31474b8b8818a627481d6e56694fb4c3b90348e9e4ae8624610a4fc8ebf030a33cb1d3620ea7c5caeb1c29ca33ca7da6166b111ea7cb495967430a23c851944b16393ed318d24959e628cf3458f33dc8389f536566313e9d9388b1169f46c4fbcc524a1a793f031e643cb327e370109fb19394de0628cc727e7643e361428528c50ace86f74d82669f032724bebb072068b1e69f25e26e760a39d8e5164fbdda7210c62d8a32267bbcd162752d1419698e4e2844fa7ef318e93c1c81c8c4fe0e4eca44de06a08a39d84fcfc51cee0e1ed4391bdd361414ccb41473b3cd74959175187b4798c41d1718ada1475d3ca2c28eba3cca3b68a33ca7da6f9)
(k 7 5 11 0x819038b877598b395ba420ed3478973c869cac699e50a2567f59847a8c971fd3eb913505518c8532a11a6116b73c942286920693da6c6996e34cb72eae45ba86420eb4916e5d7ccb45993e05334ace420e4378f641c84b70a60f69a9956e7f0d64d4ca0be37a2e691ef43698a31353291c4b87541851cd4cb4f083898651a707a7d6c485a6f71ca2c23c1fcd33593881944795ba7d729d)))
(br 116
(k 8 5 12 0xd308f69cac9ba5622c52e2e4fcada67d27248e564e446c6c5f68610a8d25715a78a19cc5d162069b34c3c8d340cde3f91b0f2771a6b6c54a28d2063f8a14588b5b9753e4fc91adcaea862bb2b27da67d18d2426e419fd6634d3e4bc8ac4469a0717459492362866510a4dd2b24ae446d9e49a862e8b0892e91b1368b34a7d1b3516e2350a46c69a36e79a91b40491a36ff23683c5c234d32fcad3e26c4d8793f8a1cae9a8b46d664d44d6234d237492522a35d9cc4c8995d9588f0ca8d2ba5756d9fa367fa7cde066d)
(br 128
(k 8 5 12 0x43ca191a2dc9cd0d131b13a46d2c546369f09d87844c3cf33facc4db1c0f69b8d8992724b5329b0f396c9d8e11b47d341f69b398b9b408da68b924e9d59c3d6e4bc31e5e27e4e5d7981ecda9b03fd1a894fa8c0b69d59ade473503eb1d3625e9a87d41e5ac74c87d27d462756e5344fa8c96ade7613a7f04ec9cfe5193b52cb64da7c9ba4ec716e09983bde868b79845eda890f667d3cb319e60d160a3a6ceeda9b16d9688b113554eade3721)
(br 92
(k 8 5 13 0x11b273350f32367f908f304fcd6364d5e73746db48b8d30459eec68d88890c45e75d1434584f92e7f51cb44464e3cc8b699172da9688b27c4fd851b1109d10a8d45845b3d661168f28d3f1b9ad6c4589ad848b46845b4c1174fa693e8d79c546992d5b84567eb75981f563390225a68b5189facd6f2d034e568b31eba1da4c4c4fd6e4ad15698a189f2de772db681d5169d0f62b72b0bb8a97131d4fada2da67d10f9591b5b92b2564fd4f3ea2da76d9091b2148aa7cb1a469d8775db1c28c8b2badca686fad92b8b88d11a8f24656c7945893116498c6567d63b4e9307)
(k 7 5 10 0xcf79890a0e0e9b1762ce26b7033ab335273278d893bce2a31c45c8490a0e0f4d13e6384fcae423cc90c6c2436d8d8cf79cdc909f23e507074d9f412d36a6d1622d4322b6d4290333c4791a4b853d358f15067a2e6b1b798f308d9dd66b7898f91f26d25a31d15a6867c550a4d12d5dadc1690a24d1b4f85f25223e5b5163a360f49)))))
(br 92
(br 123
(k 7 5 10 0x9d94597911246a3969159bbbc50db634e062cd632526213e27e63238393b2769f8a3a1c8e4af909f22cfa20ebf13f2324a9dd35463cc5fc9492ced3a25a8b2fc4ed7f2518e45c1da65052d1561163ba66772f778bb1465d9dc28d76ef2cc4c9760bf3b0fa4990a7751b6c215121de3bcef3b20e1a7078a8ef44c44fa28c4cbbc9285f1be0ed396a2e8721)
(br 138
(br 70
(k 8 5 15 0x1110b395877d0e232d087cae2212f5724711a28c12dc97d5e5b610a72567f88911a685dc1c3fade5a36cfa12f571de7f09a1fec34d74a6227c24a2c0b6654f877256a1994d27f25cd31de838a1a56db60aeeda4c44dc3fd3cd20ffbd90f5d823cdcfe69608b305dd6479d2ef6a7b1c8393b3fa7c889e6a79113ce562ce0e8b1661fd3f1b24db71a3cce921e5d8fe1765b035ced170f10f9d9fccac180cd46997646c35a2cc71762cc8b3f8f36387f2743f911378c6bb2b16663c1c639761fd0a7726822dd27f2ec1dc8b749e4fb49)
(k 8 5 11 0x5b9fcf90898883f9a43ad249222483d65494287b11145976890fe63ab212e7f31e928518860bbdf24d10a11622e23213e496b1e4e22c2cd2ba4a6b1b14989ba4fe15d95ba4c72420f3497484f8bb55d24879572113f2388a8dde2148890b2b3e4909e624e0ec709ac45de89893c45134493531c2ee232183828d0a3bc51c5e22891d279d3e568b699f434e9e1fd664f88f28e5a1fc9890196cd4f96088981bd133b16f078789a9fe36b311241da64843ecb4721126f77a2d0a9d))
(k 8 5 11 0x2cc91896aee22ef103918b3a18bb77d244956213e7560824ceac15d859c8c5fa0f1b08b608b32068b8d9fd3b3525a5d8f310393c9479acc77877cb50347a2d3b210a39d83f89d51b9c4e8c15d87d1273fa75473b8b8c12721b757469542ce769d09736eae29aef1574e8ef96a7d464e483d5c52ddf2d63d6e4613b391429ccec52dcf2531c20f3b4eacc05507f234d29da6c5e768b878992241fd2e551de5b9e43d96f1b0f39a877d5c5d8f2e7a19459d8ef1ce539de3da69f407951bbe468385f8b6b78dcb4146e78b85bcee1e2de362770f0ff96c6d661468dcb451a4d3e2248da0f2d45a764301)))
(br 96
(br 128
(k 8 5 12 0x9b097c9e272d096dc4c71ce833f9711422d4682a7254982ba4d430f4db6c4e69a52ca194b92b6dce2657d9dc5c7493a39d3745f0aef09339c0f64c995473b8b87fa7c7797627d473b1396389987a864626c7118e4ee2f39176e91391072350a64ba06b329179c827e7643d43154a6da690719383f9a427cd6499c546e94688b2c28f07f45b9c878973f9170cb0f22ee74793b4f9c53a0db3899236cc711a711a8c74ec6dac7290ee9932c8e5b35)
(k 8 5 14 0x1fe899139d89f16e069309aa7cda096c718f13aea347c9074f907146db1f29f9d8a30da1f26d91a6e069d0468ef0394b3c94811b354dc8d8e2d7237c9b63e50a3bc23653353e43f9294f9b413e93236521b53a9b9d83e446ca4da4e86d8da6e06f70ea8a87cc965a1df291768aa721dc2edde639172594cd51a44c36c6145a64929b7232ab3920e899039890713e0ef2381a6c31e26104d28d9292b2570346c81877cad8f254b54e26e4126e46c942350792c8d77291519c8753c92b46e521de81a1f2992b3c20e0e8d8772527caf68320e33c4be763dca53693928c740c4a536929a51af736a848b845a8422c77aec28677349fccb358a84fd443f9de818cf1fcef290cf1fccb1546840e731346c81c8c46e0e778e78b81d5cf3520e3aa7c73a46efadb3c4aca78ee3640c49a7e2619f1b03fa7d27131436d46ca4dae9))
(k 8 5 13 0x6989b40c69a1546ef1234289111569bbcb39aa342569312247049994faa32ba0fb15a683f8f69b0932929b8a9f45ed37793746c9fa6f2327e95a260a8c94ef6d91ca6066d10a1074fa8c41da7214565a4852f41c9b9499791526ef779a2d3a10f4989b246930f2776389f1170f4e9f64a4fc40d0749a7c5994f1b0da4d44f8793fc0d267d22ea48db0f33fa8c4fb4c539173f89f69d74db15749251e7491213c863c1c6d9fcda9726a4bd1563822537210711a51e6d13e6da5e76242790e241d8e2861b687c5e6a71519b5274d1e627d46135212e83ccfb21928ef22c839271df219dc95269d0ff26cfa4f8a1c6db6495de27c2fe36db4b87b9267744d250da0e26d9393689c1c4be6a4d64ef36389b136db2367f85d4fa241b58e46db67151cb602c9))))
(br 116
(br 62
(br 123
(k 6 5 8 0x56442d5c20e9b1126e10af39d89bc6ca1a6f3b8893f350798f3a1a2c41c92a988c8415626c814854626cab54c8e22ef)
(k 8 5 13 0x2a4559171729208ba6b65732b0a71167f8b84593eb995dcc1b73b1de36e7636cef99d26da0a1a2e5ef31521fca4cce26db0e7608a38a960ccd46ef26e4de7604dbbe929db04778a960a8c60839ddea35483fd0de64ed368b99c5e9a2ec6d867c8dde39c5f19f3b8ba8c5d8f39d952b92760eb2f6d8209dde62661dd47237780828b2ff3b999fc1945b73858bbc45a6e7f34a8e2ec19ac0411ed91b275182234cf3b518a313b9aa149592b6983aa5e7ed909b9584d92f2b1364b89746cfe9a26ca30752ecb6c19ab9c4d89b698bf1125f51c5c5592e19ea325c4ba0ee7115492b2569dc9d1b236974f867b9c16d9e1d5cf3507524d47171336782a666cf24e2e2ec16d52cf1262a59f8788ae44cde63cd1127c2b64754d3656266f34a4979522a70f1190899d24799074d13379a344cd434acbed38bb651707))
(br 70
(k 8 5 13 0x1173f1339f88b3fc5c8bc945491228c3fa2e9e4953e13f3f116588ff4faecac4cd492929d94989b9db6133608933054723778a92969d82a4cac19993b366367f236196962666b286999fde64da2c40847b9d362c4a6a0512a38b86da5c6d89b069b0a254628ea26707f3486932b04998b19de304a33f8d92ecce2e16199c5c379662859e2ccfef393a2e6b011624d6221268b34e2e13f69aa417e2ea34484ee2e8326a26a8b5cb3c44d4689067d0d1622d4645da69312645d46222a9699174d32847a8c49933292856c93567a2c236d93b91b4d46f2390653512a92cc9b07045bcc79a1492abb1154844a7c83833e0f3b445069b880a6f3b1379dc469a651366a2844a4a1a4b4d91c45def7)
(br 54
(k 8 5 12 0x9fd3c2a67e26e43432b622c459fe871708ba78a327e67a2c76116d9116649fc4fb4d1f2b1162668b9a84db6c3292f4da9ea90a7d8d46ef91a2622c4d97e9b85faa49b9d88b23cbf99a8e2f012224d93e33c4dd3c5c9e5462e441b9d7626c5c8834d926a969841ccc478d6d3083699bca79015993eb6a6c678a34466a33de6b945c1c91854cfcef27e13721a193f22e0ef307b7793f3b93f4dc8e22175112464fcd4268a7a2d73219dbdc9f88b0d9459fe868d94f26c5192ea912e1928f269fc27e7ed3958458a967ae426d5226d7627d331bc41a6d162e511106a905d45c5da6d98393b1a626c9f106a99dbcc6993ba18b3242b9838cf8dc45ef5d)
(k 7 5 11 0x495533f2564fa5c4492b4fb4c959120ff434adb28b045d36c11e644db69712179847b647789da6cfec18ba2e6629e7736d135dc044d93e405111129b5d879222896985f0f399c846999e23ccf9985b854c46ef33379351707060a7c28735484eea99d844aa491bbc1174390b2622f7))))
(br 92
(br 136
(br 149
(k 7 5 14 0x3fbe45d87f699f45d96620e79c943f8ce6563a34698b30a72cedb59468929a62ecf6c74b9b42a52e27d1e21e6b45854a5c77a2cd3ae80b322edb3b879fcef0f2a911ed33ec84584a987cbc3e93e1fda62248554afc4f8ab7789b94faaaa49a3bcbb1de7f2ba928851a721b6c8c7da7cda3652d21eef17e2fde62adde45ca9878ab25f1734a2429b0f5495d77855bbc778bb54c3edb2325e5fa7cfaa3)
(k 8 5 12 0x4dd0f18e978a91f2a37bc8c9fbcc4866e4ce1e28de657493bcdef4f1f218c9f1563ce76a93eafc5d88f5184bac67e11f171625f889519f48b917518a316d7f2d3191b12da7cdc1127d9087f5fc5c608bf96cfd521468f1352a69e852767ba241a67b27e96a15627b9b4929351b44d66e973287f7ba358e1e636a8cb717e46d47354fbec2257e2fe7e25c51a248ba4df61a651a25561ee9310f44a8d761eea95993f147350a37bbed3e2ec23cf79f9214b686fb14f9aa4a24a8da489a92554cb54624b5d7bced8e1131705d93cfb21121269352427d448daa3146152859f8f390bdd1707117459211564862f6d4492714e44aac4291b17b0851d8c9b9ef2d0a3478a6a24fb217d87d1a66b0fb42bdc3d8f79b885a7a8c18ea37d944879a63ed471733c225a60ee8951aae46ef))
(br 121
(br 78
(k 5 5 7 0xa94d4a34844fa663e546c10a39584fc66427cc947c85b17e8354921598f71317baceae85)
(br 70
(k 6 5 9 0x14963c9416349929493dd0ac91ee1ae4a13f2b1b3171ee588d2c7ae8f72249fa2e959ad5211e4ce0ec70a74b91613d8f13a4d3452c8b98a0335)
(k 8 5 14 0x1216ccd44b8998c78ba84a7cedf3251622a59e12e7933c4bac54213efb2db076c8a918e8f14e9716e4bdb236428d1e2dcee7534a2e4a19234d6307017da6c7588c47da562c451beeb219eb12fe934f24a4eeb22a642f742d348389fb3cd95489f16c5899f07a48851ee3dd0b3b908a49496caa43dcc74b916c1ae94912e4f84945c849592ba48691167ba16424ac63b646387db1e2627d474911e28cd218eb342c864e630676c907224f7908b12573b2335d112508899dc8435851225460b68558d258ed310a27c33a8ccf1079dbdeb25244f89fa42f735895cbcf767cec4f8d616c95a5d46d934aa69a495330b192cec30542163259ddb5f229c46676979ac42afc60841eda8544a8e6a7d)))
(br 124
(k 7 5 11 0x12d10b1722e5b6761179987745e46b6d246d9ee53ebb3b3e92b232ff0ff3b1197fa76db96933274232ff9688ccb53a1b6ff11e7d31d7c21e6ddb65643d138cceeaec11ee1469f9da820f73f9dc2862eb704b9dcfe8f4b4da51c7b8d3aecec19546b13e9191b6465ef2d1b628e4623ca34fa262fdef3b0da2fd3b90c5d3b25)
(br 139
(br 81
(k 7 5 11 0x5344788390734d364b3b05fc6cd33fa1460893ac8851f683cd6da1e4928a9839dc4ada6b6a4e9a1837310a22ca960c3c4989f92bec6088921553079d95949446cfe79093839fe215522570745b4db27d161a5a36928a696146e6b377d824d76a91a6c983cb4328d33689f1019a9a6c11164ae6f259d841eca8b121929de9f4987922d0a9d)
(k 8 5 12 0x3651a152fb96adc1494691b96d3cce2a68208d63ac66b0713a05f90a2c1b562c711663a3e0e116d3116d95bd345891b6987f0db9591a27d269d0fa368a146b1d1e1528d34c548b14869e3b9b27f20e41e5a3b90f6ca2d6f251166c92b11b0f638d32968b2765f91a112792fc5fced3b0f046a5a7f549a6fb5b85fb6d3117efb8d81f4ab90a2c7d92645b4c34d62c783a14ac9591268d4b6921fc46d167d5481770799a1ea99792f080d34fe7711a1fc8d24a930fe77a494b4dc63bee5b6108f87cadb6c1))
(br 109
(k 8 5 13 0x854ecd44665a42a1e21e855b87dd2487caca4d0c95a5aaecbc25b6154d040ca31d0dfe87cd582274a4c8c485ef2f07f4e946c91132fe5b4192d7c3fd529a87faa53507dcfcfe53b093531e32464f7518a35b8bb2566d183351465cd83493b87f31c54a321ee6797a8c999492a4a4a36c21e450c9fa494632256a99784acfb0f9ab0526182c71de3fa8c51cd43f8c918854a331b44bfc1fe462dd12494ea266b7112ff0833f8eb23a4c3c4655290bdd0b4d0c131c479273fa8c1fd47357d806b4eafd1942adc11f2b91b061e2140ef5d60dcdef3b)
(br 127
(k 8 5 12 0x31c83b3c2358f2512d92863d252142b24305de0ab59d24458459dd824b65eef113838f71eecf6088b52d6f3f5490719e9d90d04232931a58223244b4c8c8935daa54646d0f2dc87a7413d8248c48d3334c4d46c7a48c72364654b6091b0ee22ccac10d68986cc6696b73aaa67e0faa908b54cbc2332d5494348d33a4c4c4bd4b52666b70931561a4fa58489c64cb2d548691b463a4eba1dc9ba66b7a4a8dde2331327c34e66464a5a4ad312349bbe5ea322621442c4d5214689a2c99b1da7070fe2148b2667dd3cce22d3aa0ade434d0bf8384f87d549a5460b358c1c6c8449ad524b52145adca09561d41fcd319a68da1fc83a4cfaa3249310ab8c9f4a685fd049ab703aa2d461d58e28c51b1df628c51aae6707089a6956112755f9671b428998ef919f44f81dccc639df233ea8d8335)
(k 5 5 7 0x1671b21e1670fa4c947b8ef4787d9ee9f12b8790f978328ef3f7baa582cf)))))))
(br 96
(br 80
(k 7 5 9 0x3bc22dde7d5744b48b93794bbcfb492663ebe445926127019a8419261ccd6323bc22dde7d20f5d3ccbc43cbb7783e91a22e9b4907d53bcd8e31c87a4df3131199a84993735638495a652e325b24a319e69b7c81372367bbc0fa634d87749b1d1af7)
(br 62
(br 140
(k 8 5 14 0xa339c519f673b6c3f9b636d26739244283c9474d3b89bd3449638b6c8c4bca47f828e6effbd83f9dc77c06474d6d84fe2691d35291f64fe36938ff519374ee1e0fb2376d9dc8eb294b6c8b491b6a494925e9a36dce8121e518799dd363bcf7041cedcf0f2087b935023dc679ef2312e95bcc19f2f87b9eb24fc3bcf7209de52a905b6d8c736e1e36e76308ef39d0229cdb1593fdb6e712f50c41c3cf76da4c921e669bfc565470708b20e5e22d4643db61b6a31fb9c27701209dc8554cd499889b9c28ddf2d0b64b6da63af8fb2da4ce5a770c7898777ba4e525649189d18c43e961dd55899feaf6d9d8f70a7968c722c6124e55e56473deda4e9fc7b84eac4f73fd3de6f9)
(br 128
(k 8 5 10 0x1fc22e66ef0839e68b7394f117a1b6e773514da788799c3b9fc4591aa37792d4dc4989351a274d6382873bb6c8c4cdfe1df4391cd5b74908b7781373b91b6c0ef431269b6d88bccd2377d3692790ffb9851d85ce2e333147230a31de661dd23bcb9dde29ee78b87fc4c8dcdc36d3644cef3309b6d87789c8e923dcdb029d2e7643d061173bced36b126679a0e36c83a2e924ec4bb6ca7a2dce3dc1bd364f3b90418dfe28de620e753cdce2870f9d887a6c1fde652d0f1287f9ac7f20a8c20d36dba49a66aa9)
(k 8 5 12 0x26c23502a30fb13aa352d6289bbcaf9363be46db1de3bc9393613e46dba68ef08b77d346d895b6e1e8893c8a790efae831cef1e6baf7bc96313b0f1de3fcef51a961ddb69b1dea5d3e93290f7abac248c6dbfe92276f741c1b63119e4996d8487831a6d4f7f84953c269dc338cf51a9643db69b91d26824cd4b2267dc8c7d9ee6dcee5229a22877dd5474988aa473897a78ef1ef111f67bced364e9173dd4f4449da744ed2b6dcb5523dc11ee26325779586daf9)))
(k 8 5 11 0xff9f8db41aa45388383cd4539f6f929a106a90b141816cfe5d3cbe65a772264ce1e4d49391b0f5488f28c54a75f211b0f11a91a3db6e7192046a6db6c91de638aca6db669a488b9fc48dde8bd348b83dcee3cc8234a369a83548a88f34d07999bbc1fd792762e246ef96887c8c46cbc246e7a6bbc1628d0db46b9e9b1741aa445d1636c79a2c4f9b68f4e826d3ef7136db4688b9a46d8c92a5ee8d3b8459a4979172330f6d8db47a34519b60fd5236c6daa6da9d738f313a8b20e79a0c1c9531996cd4cb01)))
(br 100
(k 7 5 11 0x12f45c7f86728e0e79d2479c8419c4bc7f8ba7d3a851e628d5220c23cee7f34851aa51a13e6394669328235531709d26c842fdb6364235b28f8bc6c4ccea7384dccce7908c70e74ed3626d1aa38bc1c49e5a50ca1c4c44ccc5494b45845aa65f171521169b44c869af32e827d3a22c8d36553171520fedb4ec864b01)
(br 62
(br 146
(k 8 5 13 0x22e69a7c9f2f44c79a2645d46811468791797831de719408c743d621e6a1146116c779c66521669b12f4fb4e235d0c7136b358929898e723e1e2c483acd07490fb3f9076988b90f28a2dce2cc45a04598698d3998d33ac1d177b0f28388b8c88b4d89b69a7de653ce7a08a3079a2e867f21e3cd0f4588b4fa6c798a3276f34fb4e23210d38b9212434d88833e5627df71113e2575f34e0f17518d308b359628ccbc4593f210de20e2f010a328e9f94724c86c31122e4be9e58d4f27d472979aa43f83dc5e423ec34e57130834b4feb1478699fc8b84dceedb211479fc4c27d1627c2fa2da634cb112741a7c51cee47a2cff4b798d30f24ae5a1e43c98da67f1a67987934d2d95a7d46f9)
(k 7 5 10 0x1ff49166458b142c1c8984dc850a0bb210d342ac446c4e92f302ce770773852546c725f217f80a2b1a4b1caf8a34fcac3581fcf29f7d9ff217992313751a7c2a65e5752b51d365319266535e62b2f35994d0939e5474904591b4d51aa62e116f318e3cd16318fe1e68b54d364301))
(k 8 5 13 0x13f89acc94aa4518ba638a331df73509abcd8e8d12f9a91a928a7b1c5b91b170970692ea2de60ba8b1168147c842051ea3a68c745ccb0126a44c5bc5c89ca64a4944dc1c83b4c1a6a779845e1f255b9e418ef37d92583ac45887fc656e4043bac5e621459916f311945cbc9a1070f23224da6c7929769a2dc1b64a5988f63ac445e0e5bcbc49de64fd6713968c72026393479c4c5d847bcd8eb146a8420c3fc519fca2a91e6c78c8a90b6a31532f097aa62f1b1462dd528b8087f852e2f3580a8c3fc7fbce3217645add3b050d17333b85151bce0321b68f91f2b72227c9191e7013288f111b6a2e7f2688dc648cbec1a66b013e47c9173e56e49a5a8c116f38083fe029faa5175bcbc4fc9f93553139682a4878bb80c5d6f2f18f1313740445dfe2232d26f1b3fdb55252d014f83fe5b1963a8d1a89)))))))))))))

def rootR1 : Nat := 0x1400804000000000000000000000000
def rootB1 : Nat := 0x28140104000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 118 ∨ x.val = 98 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 86 ∨ x.val = 92 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 84
(br 121
(br 136
(br 159
(br 69
(k 6 5 9 0x4ae92fb4dca541c294935792b16a44d05569514a44a0e28444b4c41ded3e424b555bdc2842d957258386189339d04618e72b2561cc34426822ac4f13f5f95d251313)
(k 8 5 12 0x15e890b689829912915897ea52267d97e1f745426829f08717e8f529590772055999bec3b94a2248358c6d3ed308924af70893fc4d3e25669902332572526e34c41914e24367634c8392a44175123dd9ea143b0c4accf35883d04224b6af2564accf35d652a1fc3ed12af89848c944a87f52cac2be262be3e8908957859a0a0c20d121dc892eb4d62932464388f9dd072821ce0ebf14196a1a8fbdce22c5630a0cb5ee71ad89595710f2b58cb40c7199c4878395542513414a929163230b191c34a08bf0faf74f9631f14d58927ba8b1554a5accae921572cbdc4990733abc3692b8389595c71449ce2618e7114f1c6ce899b44398336a265fd149992b34cda7d2964aab))
(br 149
(k 8 5 13 0xc3133a4ac4710ab27e4e8dc4c2c49fab8b11628f2269f8d8bf17e7169d6c112a344e5b2307f9694124b2d6390924b6709596d666618e5195fa6db4a893f2593c1c53d62119bbcb6b21629b30e4e49ca78a7d6ebe93d44a395b999574947f2d5189f06996ac4225624f85dce28f25a895fa8cab6392726e93dd49389321c975969855d1c589fc58a3c9b838cdcb69f8d893977a4a8c27cab8dc4ca9a5516a51864a842b0d7e30c508b5a0a5516938c329c2e853ad5173716a4da563630c29c9534cb42150912b2d5fccc2d54f2746d46cf)
(br 139
(k 7 5 11 0xb141a449bc342ae4f1321a4b55e435378dd6cb38af8983fa3ea324f131f64d9a5261068924f134f89ba269f11b539fc5169249d332374db3a2563230b1a284a68aab63828d16559c496a566707092b1e8a1375199828ea24952393a6cab15e14c6f348a34fa2c9e28e28e8afb1464fa2d222c48fa8c4ceeebf6984fcdc9bc3636a5)
(k 8 5 13 0x51956a5085094a7e6627e4e7155c1c13e21c9f69ccc2c677275294129e3dcfe28e5b57ac4a2933a7a32ab28afb91d244de4a41d130af8986d31c174b6af34d63231635789dac5230acced62a569c7e8a31c4d84347d4452b4c339a614f91d95462aca322d2b6714a534879284953b8fa95a6bf1364f89b5f88fdb55630c4591e9f29a9144847a6c40afc4588f16536554659e4dc11e558fc55d1d5136c94664db4d52bde664ec23d4b3728e08f41bde66116c3116cf14a20dee9f9bd3415e4f96b132451226f5967d06370d))))
(br 134
(br 143
(k 8 5 13 0x1566d25e4f8a52fea655083a7cd22c76940cd475935c488b3deda2fd2f25e7ba7caa57492afd2f52d2408758bde762acdd19f2f45d049d8a3aac54caecf19e9f9a89f24a22d56dd22658bac28c3896c45cdeb2cfa0c6c295a60c953b4e562bc52a8d3622421d36518794955644ca349bac5a4389123ba8d2649556d32b8af4ac20d46205372504db4c64abea61b47920c895184087e29b4cef3b5886e8c626d4ad31132dabd3e0e30726ea51a651c2ad0ea344dd6571a643a2651a7d174524a294eb418c91cc64a0d5e46c9aa0d3e1dccf4986d2b22be8a9f113a08eb1029fb6889d049fa294b255582dabc7b92bacaac20d5e69113448e267a7d173f)
(br 157
(br 73
(k 6 5 8 0xafa5892d2e83071233b92b5659f3f0c728e0e9f95c20d8e31d1e12a7f838359de7eb11a6b1a962bcd39f8af0d719232465a73315e4ad9f3f34891112c71338cb4d072f)
(k 8 5 13 0x34d2a8710e1bcb63f88cccc3fc6cce9b07f52933679070d64ace2cf61a2ca6852a0d7e1d683d045fcacfe1e4c925495a2c11c9a41d2b38a1d9ea31d66998e2669b246c725821e0e1e6473323245c6d461fc95a8c4be6651a2d9e8f075a0d7e0c641e8e3ae368f1123f5184fd7e4fcfe37a2445947076183fa6c3487bd4656a31364de365453f95a2d9e850835f8489074d16c1f8dd4646c1b46e7f0b6919232ea3d36147071a64cc7f51c8d9231cbf2a6a3146710d211e9b20216d1ea3a689fd164ab11167ba372f52897a361fdee9b678f734d491a7451174b10e33d0745cfc69c6422e7f2b048a953f3f99f1b619dc0b63cb74894d8f71128528e48d2a5b4182da0c3dc5b419a68f5299225f570fe850eba0a2d9eaf))
(br 87
(k 7 5 10 0x534852963a9740f27544858bacab162774787dac5130ee16e82952ecfca4a260b13ba44a7e063641c58c6c2e96c529623ba3c5f8751f6692da0c2e92a3accfa7c8e7f2522e33c897b89182baae37634acd44d91659d250d310a52a0d231b107929228ba6826c79a2b3d932f)
(br 73
(k 7 5 10 0x15109f35d2c1fe964f95158ccc1fc9fa58d31476f99d242c49a8cfa09a64613eb14d657071f64ac99a6cfe12b7592b6392d1e13369bed3e12aeb67cdc33d1633c67d248b1164da8252613330529ad8e1a6a54fd2cd21f62153627d12d341cbc4584588b44889a4a7df614b91bac58cac75aac69a7cee116954bd9f3f)
(k 8 5 12 0x26cd2f70a5a3c647584fd2e6a2ac55a7c55afd3f99c5c22546112a3a59577d933266f74d8c94244fe8a39505172f13e3ad3610e9f388c734ceb47855c24849413f8ab4785d16d3e3751c8c28c4dd3626cea59646696786d25e5392562084cce46ab25e3766691a6c5469a14f5118e7fa2867d65090896992426f59146691f903519acac51a7e1465b6787144d131b4f89f29a691d7130eb99c643ae6a09333495622ac99b4c58a249ba66dd4fc5c84869a3e7e426822ce44a8d9e087519fc84a3d62102b144c44ae6a34fc8c4251212444b0e961ba27e7ed37d87ba7ccf28b254d8a0a7ccf45cbe9285)))))
(br 140
(br 154
(k 8 5 13 0x1093eda69f1a68f19e42666376369b050b3d6a33dd68b0ee1deb2998c7576129313383845cb4ee20ec3429091a6929174b4cd63499ac638cf19eeb848cf20e6626ecf8d8cf085849f6d331c29d477fa131b20e2af4984bae5e2044bd09498735090721227b3d165d1ba8388da84936799c75a5e3adaa61a1696871ba5798e34c3eda69fa58cf214d31f763998af19ea184afc7f92b1fed3ab8c39d83ab3d07126405863753e919694b8d85588949a02dd097a4e12eb25e52e1235556374b2c953f23b18928d59d9b47d09f30cfa214a1849744887d20ec3949d44294b46c67cbd2210a75849444953e30c6196d25838d5759a50ea310623ca59dc95aadba2969f918c314630d36a167885106ab26ecf848458aba7b760ef7)
(br 149
(k 8 5 12 0x13e7ea1c99a36a5c9446c8b24dfb3709f12689a5a3713226f7226a58694dca7296a5aec8c27d0a4b442a961568528e5af725b1b7fb74a482b32fa4a6e93ae9612ba28c51a2e92a514a28d16937ebac21e5a28dee14f4b8d94749419d4f1b7d86acb447822cd35d2e94b6a8c325ea3b549a871d6478d596cdca784b3c089a4aad0a146855f8a712651dba1cd4f2d1aa51a96c70519a55396bdc29ca5ab34796c6dfe226912764ec9149baca39274f86924e6e13e6913e9389a95fb4d)
(k 8 5 12 0x27c9326c4985fd44914dccc48848a0d4a6e8dd41c43a46668b147a68dd5388b3ec4d893a6c9696e4ab148abc3765e2132f14b6ecb50a0eedd2034d2b24069a854886ec0666d316f7d893a5a6609f2b2854965b4b83820ecb339184d850dce972f048c4e0e44c912ead31fe9295d1fe6b89d2d4b2da6a8c20d4615f4b48842d25a6041a2dfb4923e69aae6611f09212a79bbac4187724a7e9fe93528850de934960e48c41d2596a8c96a4cb60a3cce5aa341c4293351c8df62bc4488349d0c10e44b554a4960f2d0939192343ccd561aa8f15692a149188397abc4387f21269a3e6e34e5e9375848a8c831122474b7fd2676c7)))
(br 146
(br 131
(k 8 5 13 0x49caf87dadd0451e66639470c3144d252e8a73518c47b81cc2ca7e975f3582c4e6a3a39fc4fa56b088524ca5a8d8f1729ab884f94f5592f619dc5887e97beec230c28e7345d140fa9524d56c7a0cfc5f8bfa28f79382fd86f70f7b4c9c6a8bf40d2e6a116c39f8b132216d029363ceca791693a2e2fc54e823af061f5417baae7f1f09117e16d23451261567796d2e2e0ab7bc9c9d93ba3d2e6a12a931262853e8b0ee1dd47a0aae7eaf)
(k 8 5 15 0x3ad2715619e52bac505d652aad7f3f1561fb651fb3ba586d3fd624ec36ac4a63fc579fe2bd2b672da4ed4a106af488a127dfb4ba788711e6d29a7da6e6a0dda0852a8deeff95c6c1dcd32ae9658c69cbec209f7db4d7e11b3bac48da8c136af2da7f5891b1fd46fb23e4fe92b3a966d9187d0bf96a6d1b145a492f4d93f15f2f1223fac6c2fb6e87dac47dcbc0fe7e4b6367702996cfd579a6355574f29634d2f0817ed2e932b1a68da6c3eda62bd1ebf13e9392f5dca292351e92fb28e29323babfe5a13f2b49a3ea352949156a3052d269e2ae7f4b15e4ae932f75c5c7ba763aea6504a694a75d264e3fc6ed053b1ee7594b4a54b49518af1ef2b0a395b74529697bcfc142739fbad7f13))
(br 132
(br 149
(k 8 5 12 0x48c4feda2fccfaa97430d9e153679c6ab3512f7594233eda08da7cbaa1aa853a8d2f1467512f25e7551c4c33d0a5865e28e2652c53cbc51c4cea93a2830cbacf1aa33c5d50d566b57296142a3898a3c9e7e0b127d475b04fde54151c4e0e3547106338942950ae9d49e1ee8f142a7b0a8e460c951a9c0f34b53c8d9f2d2966384f942a3899279f869042b075158826b4c2eb1d0e2ac63389dc2851252c8f15735a7cb60ee50974aba8e854387ba974113e7738a8e4628c772c41e65e4bd4617d4fe472f3ba4dd652c26dee29d477515d49a967b821c93979442bb4b3ad04576826951c8d9f49)
(k 8 5 12 0x12d1423b851d9c690c951cbc9f42cd45f88da153e1dd262fc51c9e8dd2d573f12f3b858aac49956779f84da8c5594b9f8931926b979de6a2c4ab8dbac24caf9789f0ea97a6d460c997a6e4e236771233bcbcbf9fb3c31caf19e5465e2ac5b4f88fa7a8d6d9a850d5596cfc23d564b4d608b4ab56ab35938ab4d42565209555d1ceeaf08b38848a54459c4ee10a9514b35835a46b67151cb62f0701fe96a32bc4f95f5b4484fde4af83857d1d2f28a897594549c5064f2d1d6bf28aa48559cc27cff2d93a267f13))
(br 150
(br 137
(k 7 5 10 0x1ff732ab070febf07f7dabca4c9c39861a968b2ae4e5e44f84fa2df749116578fb215867f448ab3dd7f3f048a7cab7b83786f39aacc30dd5247baac3fa4cb20ab35c1cdd39a7e4e07338d44399ee4eea3551262feb62246b17e21cb6ab8ac9f7908b16cfa516462a2ff52d25472b)
(k 8 5 13 0x45b745f9465092745b3c295573f0519d59e146cf0cea70a5a88b116252a8c52aaec2dd14a56ca5a5bf6571b15e5288b9f9492975b07e49d4ba4a965609b50b4c2c5a628d234dc7c4d8ab8d98e14b53692a5035a94a7a5c8d472b7f8a515e499a41fca51a6dd4fa1c53824abd4a0ff3f116dd4f8af27d274b0698da9f9f821d22a16e8af093bb8e2d352cbc5250aa8ac41a7499f84fb4ce2bf09f488a5a4c4fd6d4a28b6124f4991a8df717055946955286b0d62bd372f276f728a5d69e08f4f9aec2a39a82ac8f4ab1c67a8a13c58d85baa3958d512728e529f10a21d429b28e8b24e7b947586b32b09f459591417b947ac9dca2c9d573f8f84d9dc7db1c9790a26ceeaf12215e2bcef4b6e84da452a8b162488ab3ec1ae5e4ac2d8cd3f5b389614aa8e2f07))
(k 8 5 17 0x2767d2bca283bb74359a52641c48a4e5e2bc6995e45b74638695187f9f899afca3699b53f17163938af3ac205d68b4ce5e3ac3accf4d93f45284a2ced7f1f1365f81b5567314a508a5286ea819f8ab2bc4f84fd2e9f0110e13e83a7c7d351d6226da19ea37f828ca3a86daff8fcae36374d309fa597e7f112a33ac3ac699169f34848e96a312f758508cea322e96fd069a7cab9f8d328aab6e8a322c9f52c04459a627e8b7e893a952351becee31c8f1fe811129f1a63acfb95cbd274909f5284a912fd1126e975f6af0ff6992f758bf9fc7e2e2444585d7d8ab3b8bfa2abc4995e1ac349e547230bf9789b6a9635782ad1747518a3938a3aac27d5355afe7f1f838a12fceb143271d611ebfa2abc8d850a36ff51cae2729)))))))
(br 81
(br 141
(br 79
(k 8 5 14 0x1253fc324cf919561fe505359196c92aacc7072560754896c3eaad13130918988bbeeb61f69191831871acaae0e202ab67891bec529c452a1c22f4f838ff9283ee434f8098c4894a9795c0fa1f652971d9071f5565f3b836a0c22e0e7120e41d13369048b99e202929b410b13449d42b83d3a9c49e911257f99e2028cbfc89a0329129495fe3333e4229f074962ea52d87f96c9295b7dc5c8089abee5224afb8bc8c36a2e51ca0d6d292564962f512dc1c95880a3cb6cf34cb425c83868d307d4b9171c54b6d13d908e245c48a15135b7d9190e297091a681d50e94d1cb68989c44928564b64954aff13551cb7073a91121b132121dcfa9712e968429c61a0be639ac1d56224203213b92b52bfc326a60b68b38a4a22c16d5945db65707948ab26aa092249d1614a17652714496d9f1f)
(br 103
(br 52
(k 7 5 9 0x25b01495190b6428533884296d36c31361747145907bda1c2772d838b2c8c4ee0f4b92c5c41ce21362998d0e88843d4f3d0b687d063e24b6d1920e264c3d17419dc3423e825387f14e87238a111950a832f0f721355b0843a9c9550cf61e4a51903ca9e5b4f27a21e3294ad6972b)
(br 82
(k 6 5 8 0x4ac8b92595bfc494ea3e823a1c43a5ce243c7fa534113617d125061f212770d2dc7c869174ae1f11)
(k 8 5 13 0xd522c9592d83d2c9710a1cc4d98c90a57114b8f748c2689e21a5c5f1198799d421ac61a332320e89112225ab1f2da44398964ae222224963f412d9f49a8a79e90705d9e85d9ad65424f49e9551aaa79582d95e1b418f93d88c241c44a8be38a2c35941478be11e85388428719595cd54a906b2075a0a1a894441c49a97d1647a844492b38a7a9a91e8584895ca4809fe2166a44656c310a19892c7c8a4d48f92f2b16ceb413eaac24b3d878c383907a3892a829ba78496830f08fc861f35a1875c34484f241ce2a11197fa0e29ca1908389d61a4fbd9110715a9213ca14214719a89190a840e290ca5428fa0f4b0f21e43ca6c7d2ea1a21b418396d162970f44450916c3050b55fe424abc361ea7084a861e10b5106d44ca5aa0fb2da0b746a8ff96c965687)))
(br 85
(k 8 5 12 0x4f5358488bcb43bced4a44c88c2441e6a4462e25b07959f56241c83cb489c443b921a7c8c44dee14a31d3e1b3ba0a3c3c8b19191e43894c254213542921a09f490a967645d1907145eb72b88c3c3e8a10e2774487d2423a9c50a2247d0fb2d06b4792116cee1ae0e855892507d4798c2254a3ecac4ad1e8526a4964253c4ae42a509a7d9697b4867677a0bfc1dc46676ebac843cb7410dd3bac4fa3fc44d4c4b98c504b68b2760e292c3e8221f196a9dd4a54c225a73b20e2964a20f599dd0441d0e4b8eb41912b18682c5d67f838a2c3b8714597e0f5920e51d0f0dd3398e8221e63589f66a43c22e522970fa0c1c879fe16c6707317a8e5783a54107424ae951072ba1271a0a6aa3d6c15c4392f47838b17fb76571f)
(br 97
(k 8 5 16 0x10712b83a1c495197f89aa6c3fa261e0752dcd60f4d12512f212b34d0bb87838cd5ff29489074a61203bbfd2b929b4d214f0f1134ba472f4394db2a84a791397849536256a0a5d4e25ce2449013ba44565352d9f41de466924a8c89795a95fe4bd13089a96ceff1fe3ee9e25d13a6b947fcd6532d1f629e9e48c485f7299784bcac91a9e1f111133f869c4e5e113132276941c0fa971d8c9285375305f0e30d8390d52a2e1f3b)
(br 67
(k 8 5 13 0x6d08cc069a691019dc7c8ca0e48cf248c3fe2e0eeff9d84bcee3e91368ff41c8bc8c95a5b413ec949a9f634d0f45c69cedd641c879ff252daa7d348b8ff2fcb421e5b4890121e914785b233210ff173ecee46850fa089899b52e4256d21a8ba9e471110f92a429592326a4962f07968b12141fcb192892c1e6a28307869a6761219dbac2c677078fb2443e32849199d848b754d7f89dbac3aceaa789dc3c97b74ee919082861f13212dd0979691f212976ebfe5624a95bae2ed512b45d1e4648948d170d5a6cadfe3ed230574969aff4ac2c647171fe879ba3fe4a53c9495c36ac6024043fd63258b8b1504589b61b3b3b886a244352ba09c48690d97c4e223dc31bfcae89b4b8b65049b45838d955d2ee9b3bcec43dbb2b0b141d5d9dc363ea5)
(k 7 5 11 0x41cd54b424602928fb2262248d0796ac450e4a41e5a1627dc3cd388a942469b4889dc9496c1e2e12f4d47e5637434c8c1fe4648e0e5712372a427713b929254b60f175887ba5c2d937214a492c5c26e4a11e9b90cec25e5290c7c51cb61470d96e4244e522c52b4962e123b0c94918ef219d844a57298f95d4aff))))))
(br 139
(br 117
(k 8 5 11 0x26afb14994a428ca2c47e52292526532ba69e4959298fc245247f8f93b8c833d374928b1f948296932b11fb6c841fd192972ba48b6d1d458fca4f2fd1359d84d4beb18fc1c8f91f419490959c59241a2c8792223d9e649132931f41c2452d2624d0e24cf92bb4eba484cf1dc246333b109a4922465a69335cbc868a2a3ec924cf247c95a4da643c3ba949db3c878853c9a6933585290e7f33c908d3a5c7e8f25)
(br 131
(k 7 5 9 0x13325a9f2964653599aac21c3889f3fa4e96fb0ab156499e58e4d51f26b3b25e89cb69626b3b0f31f12664849bed3f2d14d744453b162ab899762ad3b47c8fa5b5da5d1c4d8f9558c7499594d6ba09fa2b1c5fcce22156b10c77d8b12ac3fd2e2667a7e5a6b)
(br 103
(k 3 5 4 0x8910942cacff)
(br 145
(k 7 5 10 0x156fb1428fa4214b535fea58c9e4899138fc24a4822693137f852d2453c9fb1d85f72d2924f89f6992d95a3253ca7cb5f687c448787cd16ea52d1913efba38ab04dcb5fed313f4b055cae9272c3cd725)
(k 8 5 12 0x25249d7eab24c93a7c2b9aa4ad2621311253274f92c13e4f3e888a7c9aa4d22fb0465fe5b05fd14ae6aaac88848c450a9f2c47f8b11fe41244d69389d347e95188852cb7133ee5a3ec7e2ec931f70f2262edf694a42d513b24df689bf6ba21b2b1116aa1a49886a3c9f95897c057f13089244c606945c3d264fbeeb643494a4a25e7187cac9db4c9994b7f86b1a44ac620834f9acd2ff969771130d8892f5747f901589ad2713a6a948691944656699554a4464aec86772f2a2a2a43117d8d321abc9333fd1497a3f29126672762675f88cac97855c9e22bf10e27c6b0fab1888ab50888a943ca966b49834d949d94b12727348ab49cfb4d42c662650c97d1422ca5dae2627d27223457d890bfc9f69d1c51c7dd162224c49df63f9d9ae4af9)))))
(br 137
(br 79
(k 8 5 12 0x3ac8c20cdab10e23a8711b497090c61692b369091ac7139448e0f013acb4849fe918da1ba8b389272acd51167cbf5131f25e21d2b48cb63dc1fe475f7d88341d4520e41151319f5563dc7dbe49184b48cc72b12b369090da7d2567143843c24913addc7d92b257093681acae0e424837c9ce8e3e495c1c5f86d559f488a5e1d47fbba25868525e21283993539587dbfe6612e1ad125d25a4ac95a5e126d94883d5d2747c35a3e973aa4c8392386909232850b71f7c883d765625648e925a9ac222f95f92b4960e713a8fb4ac929254465628f118cbe416d1625a7195c1d0e24ae54b43e896d2cea6b12d83899a4f117ca2c3589694a712d83ea1c8f2ba69112964963ef910988cae5269)
(br 73
(br 149
(k 8 5 12 0x3742b8ba75904516526a93d10f4997c24a090d44a945381a69325919254bdd64edba144849d42da1d121f1864bcfd2db4d448b6cedba48d4e24b5125f09438971ca4f6132f1fa17784bae5f490fd2252f3b1792c29492a5eeb0e2c90529fb5f8780fc3c32612eb979ac968f14a8c92f2590748519ae84499d8624b2315f33ccca6a0e53d2cd64bc44a1efd4bbfc84923888a0c26ba21f233f58621a9194ceb1097ca852e7f)
(k 8 5 13 0x1aceb0bbabc8c29e328685890a6b24aab7292f4a43ae5e8508ad584c3c4a5259189713b92a5b23728359e496c8448dca918c835a141cdca4be12918a18c8ab839d47f23255848cbc6ebfcd697a98ec84a422ae22266ab8390f3ee5e4847cc1ca0a5a435f675cbeba2af2f1baff09120e44ac5ca41c3ccbe130f35848e123fc3c3c90e3f5131f107a9883a95f2ff2122c43fea30f9da3e2248fd05d72f4b98c839ba374be29c3cc265e1fca094a839092845f44c3d868b))
(br 67
(k 8 5 12 0x13b1571107d55b944cd4243ce54882ed1dff1925223e8e252f97f8f9978ff4be462ece58387fcb4354eaa1448bb1770d12e2edf2ff23e47c8f96d4b2325ec3bd93c3e92e286ba2ae69c66ce3fc87aba3768e8f2d8dd24697dec918a11f5f252c6417542897d91928e8fcbdd6630d59d8d2284284dd55c7c3ada67d8d3b7cbe8e1051128487c644a6770761a2c2ad5f2590d116fd10958a671108958c1c7c89761dbcfe14ea4b0c41c53d358630e46a11fa1eea11ee896acee1e21e574d33b027d35aa2ac2db56ba4bcb4224dd6aa85fe41c7d21311212618d33e94e8510a84a8429c369d66ad1d0a5092e5f2b)
(k 8 5 13 0x2fc4f63e41d0af9122244d242cac1ac96cacae37434c6433a5e92cac6e86b8ca0e0b656579dac49594b34a3e25cdd149959a44bc7cc6a52123f8753e880bfd3b12e95a84319f52224a24ebf889f47524e8790f15e570710fa587916cfaa5458750ff9698c7d8d595a851220e84c3c34e5e121a0cee1e6325e1b656a720e41d7e8b2465f9fd0ac3109af8895f847913671762266658cadfe1f41c4970925649df21f45d44afe2225b59083a28674acba2568908b2252ba2c3caf4b2427fb74a982eafe5688c254224a958826195c0e512446564ac388db47276958ba6b208b12565d3ea3d0a5053d21486a24528fa4850642890a867a242a14492f530a0a4e57a3a2e3eab))))
(br 145
(br 136
(k 7 5 10 0x3e467cac4bd264bd86bb12b3e9457292b9692d5b612ab29e5165e2534f13f2b96bec1075da1287978448f943aae3e26c634859e039174faab3ec558a57dd953ef7055cf5f2225ca2829ebde3e0b155b964a5b43895725426570f)
(br 131
(br 150
(k 7 5 12 0x15cab11e34a7c55c044884f9c70a0a6d9d872915642c2438a9a2acc62150e7d0ff27c9da9abb619a6024ec3eaac3ea3c558ff10e5f61aeec3351574993e5d84124b4555b94678a54f9453de6a2ad1f33c2ac92b114a9f6e89f33c439fea528abb9fe4b2b)
(k 8 5 13 0x4a48cd3443dca0d35184cd494a4e4265f4510e0f28712b2d8c68f05d0e6634fd1c3c8797f91e6b558874ac928cf959e586135177457caac92a8a157093de6a19f2595b0d420f930d0a3ad145da56690d64890d4945dd2e8ae50822ad4a4a494a4aa5b69255b4d27919e33c67d6e5619f2b10f4b2c5570949d5c0fb6d0d68555852dff45499253dc935288710ea50792baac514e252c917294b294f29307d35a168210a871fe9310f0da87a2925214faab5890f10f95b3d863fc21e82959fc3c8929e54abb0be4ad9ec334cecba8a0d5e8a9494709a971f295a1c6795c43857388958097cf24243ea7def1f))
(br 146
(k 7 5 11 0xab1564dccceb1264f94aa5895bfdef192664f957978f923f4b75c3459c87a08974d89ea5d8e0b1a89f415ec6add14ca87dbccbc5596361d2c23e5e52d564bd2e4bc97d4587579581dd7616225e3e3b9f557350d22aeaf2b7b89328a4bcac9b13625e57570773e8619632babaadcb0f)
(k 8 5 13 0xc2d46ae3de42396030f10e33c215373587949292cf24dd63ae3e1744f99e710f31f23e55e1e10a2eec2876e875b3c7599e6196287a4d141dca14389f1eeb5a1c75b3ce20d2c31868742cd6570909ba492b7283ca4d761274513e24e8ae57dc34294a24d4d252410950d250e6910e27c878f9f4ba27c41d2c90d7c425d6cf14a34c61c24d21a428c24ba87b08b2bdc729ee3ee8e136f761a1d0a1e4f712624d4a2af4b34bfe9b190a5908dd29463841295bb293c8abca63e03bd2e8a9ac3c56e9675a6a850ab7bcb45d88f126cf7583baadef49053d043268b2b4985f12e2fa54830be2d9dd571f84836861a421074ba6bfcf2a50ff9ac2632d5))))
(br 149
(br 103
(k 7 5 11 0x42a2452e52a88a0a1ca08d271849210d33d88d24a7494a790a4669292bfc22433aae2224e6a4450d0ae434ce49c8e71ad84391e4b070b53584a9aa893c88b8691f2965052e25d453888726aae9c61f4914e18c4490e6d112798fb5612eb)
(br 127
(k 6 5 8 0x51ce72d2964a6a26aa4b0f0a7a5c645590f9d839aae0e2334f232f752aec25d4e09f2667383c965a43c224a587d3692c3)
(br 135
(k 7 5 10 0x88aec2ee92eb1f26492f534eba483ccbc3bac41e542574eed56ecec465ba10d34a5494b767a22cd5908292dd84aeca2852a26c6225164d545252532bf4984bae5e931495286b838a50e27ba5c0fa957c9ae761079db1c3e4d59d942f71f3095daac224a58884252143c452e08988d9e0e2244b92f52d369221a394a1142934bd3494a2307928508a197d354ec3)
(k 8 5 13 0x27c6913f2528e97a764bd4ef928e2ac939fe7629d4b27669b765f0d0675f89716d3e51df31101fb746ea7c558a521e7725868374bb43cbe12f725e25c4b897af9bb0921b3b8f8fd47c242a8c95f6284698fca2a5e132f49bac3490d3f87f25e3e25c8f9788fcec9788b4ee3edd25e4ed2f4bc950e4343e911b6d0419c6b111a091ebbaf888d068e23caebf47d5613392c453e44455d0988afc4457e1161b48898d2984a7c60e22bf38d6c1367d2528b0c62ba157e24f2d253514fc958707))))
(br 143
(k 7 5 11 0x14a27cadd7c4bcee22ab0a54d86d27e4aff13d979a651458a832124286b4c4f65f0909dc3c86d06424850d69a138f3194b28f3b12e52e1225cd39da4c849a66a8d534e76ab3b93b2770720e84cbc3b94a4359e174869e486a0f4155d1d16eb)
(br 131
(k 8 5 14 0x8892f86a1c879fe97a4c879fe4a682ab129388ab19f1192855c2448a2c67a321a44f97ef792d5d2d9a8912247ba1c8b25e2d86844ca4949c4938939a4f767c942fe5a19e22d7ef749e4a4a4f727a948f748a2e1f3524e4942fcd3277baba1c61f0d9db0c3e54a14327042c361f3b24aff1123fd0ab125292a5a496221927f9dd0b415593b49492c9c3dd250ef279dc34465ee494929c5420f731afd0f9da5b356190d5044edba2533b30eda24ae50d68b2fc3c436827f13392bfd2625a4d6527112f94b749d8a8cce5e4bd864bc27992ffa3c950e10b251f24365f114fbec49d2610f49a2e7624e9305721e58a4e4e92cee1aeb)
(br 135
(k 8 5 12 0x1193547fc947f9196ae1c6ec249292609192b3cf950925889191263cc947e853536ff92d2492c46a64649ac94389127ca848ca4a4494b4924b1145880c84868ab8e548cbe0353048d361a034afcce2fcbc90a96028b9db0c4868226aa1267117c89326711528f9223431117c93c485f2636182c69237687257f9294643390efd2527c8b124cf91174590c467624252b0c9a8917293b1926b294d29315d908444e6f9a889306949be5ca8797bec948a748429e13358c89733e4a46450643632820f29335a2c116878cc265eeb)
(k 8 5 13 0x49a2d0114ef91163e55649c344588b116c3978c3042afd87270358fd860fe33c7f348891226b1fb0e4f0d9d89d84fa165f0d0c72965e558ab4fc44728bf3491110f258c8d32933b0529f277292699dc942fd9e1b54a27d231186b0e66f70fd1f32514aaba38d5242a53e67606992be4930f95faac949f29f938a727c9d94a05f69bad2657d3f2112624c9775853d5c69cedf23dc9325c69be54a8797858cec589f3470732147caac9f5fc9c4288534d279d8a51ee69d7d3e1eedd1f33b1a43c9ba85438e505ad30d39d93e529a5272f868a0a94f917e2ae9f3b043a7d4a1229f86892a7df34713e0a569d150e4347d0c327dee4eda624c9fada5c4b93ea59086927c6994e54451c3ed323a1df32f88bec53452a1c2b88518e9335d2c52d4a52df2fb24252c3ec95f214a3e68f2109b63844a4d2f2f69cee32ff)))))))))
(br 141
(br 97
(br 66
(k 8 5 13 0x4f289074d1252d8e2494ee87048d34ea42556a10a79e95649492975fe435111fd2b89a7c4952121e7f820c3cff2dd354e43d2f07548c85361feab2ae7f9573fe7f2504db9d3b48c34da4245367e9f2fc8c87916559130c62f94d5b6265d4fa24848ee3dd3639c898f79dc3d1622c1b5566344d3e464a3a77251ce4944fbee8f2b0718787173c347388b2f9234b53e494b1276f787cd50f070a79e85666f6513e53a6f2d0a1b689ba7cbe19c5967e3c9cd4f3d90843a454b21f654b66a0e2878393d1479ebec4da0e24543351221f556f70ff2a84d93ca148c864a116ab05b4f89209b9ba1ea2fb16d565373b09b90822e6e9b43b9e1a14292a1c4d8875a9fc2d438c1dce0e31187a2e56cf)
(k 8 5 14 0x9ad5c285f667a4448db450a4e505099fc4c9d8ab9687786bdc3ee5e0f29b24a777f84d8eeff4bc7fd3d4a09192a029722ca76788ca0c77232e714e29e2e9232121df6466271110704d4b9d4a79b522a19f889c1ca51fe294f2157112ea5ca0888a8626879591320f2925244e77251f627e67882fba792505065b2933e9efb3bc84325228389f52867087c46da53174978ee1ce7f2272f299112e90cbcaba5b511a0965614bcace2fd12510f43ca48ca4a89ddeae41c22633139d9194f42c8508ba9493d2cd65f6872329ec4e2221e26ca17fc948789712e79285ff1990834c6490aba5d19e43a332d0ab21d9e4661f3b9a843b3c94a245660e7308748a5cac8ee22492a5dfe24b0714eff67cb48993f27acf2e848a1355226fd0da4f61ecf43c4656d5))
(br 85
(br 71
(k 8 5 14 0x3dd4b230f23dc80c853d9189ec96876d20293b4c968894cc2bcfb259a857c261a436b249492cd4446670d7b93b43c43e462474f9da8e571fe3e8eb208d34d8d31c69f2590d04495730ee50c85a64344359e5052d0fb3591c94837ba7c23333428ff41c48c99c1e4b6d2a91748c83a1e85446124652524b3b10651e46af4448088348e1e225ff210ba494b63ac8942cd4759ff173eac4565ca2544a9f66a1371712a96cd68627e3226b5b11952a0e1ae712a888f714d96c953e20f2d445622427105e33d6a95739211fe5884f0b522d9e52db4c69516325a19a72b0abd040fb4142e147a09fab9fe4b8c842844a15162153e551d627d627d9e8535128525a84d75ca3aca08a54f68e9da261a2baaf13384a8458c4458942ff2825050a49519445633b9f8a14442c65aff1620fab14ab9e5713)
(br 66
(br 79
(k 6 5 9 0x1542b8da8707d31bdc1c45b1eecf2a8fd1fa6333c7b9626d3ec9499a7e27e57ac60e33df7011627b90944a0c29a0e51c5b4aa18cfb4d0633ebed1313)
(br 69
(k 7 5 12 0x3ac1e4f71d61559f211cdb4839ba2261e43d2167cac7e93d213357588992110759758e6db6510f15e4721e105fa759e44492a63a98cf242eb0634a85390c3e863ac75c3d06374eb2428989d04578951c59e2333f19f2119f6d2a9194d612d51338790d28f135788fccc99a2687089d1e42af759132be0e1612c30d4ae42712559ee7)
(k 8 5 13 0x37458a6a7ec1c88a4a5d162374ba2252590abc4459e2c51205b9ed4420c949e41c3f60f2507d679130fa08dd9595c8324a0cecf3ae86495431126ed04e669863354e217458c7c1467e4b5ceff0db0f2d86e95e3ac554188501909dc1dcda9283b86b9fc8c39c1c83b9dfe44c83ac489cee3e24648e0e48dd67387a1c33c83b9c8395c1ff214a85721e2641ac888c3e12a10827e8c647d6a3743992b64a5433c513192575a5721a985ac7c6796af70fd90bac1452a7e93b20e9633d237b8cf0fa6390c3e8216c8733c90abc8f890a12636e94daa107578672be862430f3990d69a541ddd64aa0dce9b)))
(br 106
(k 8 5 13 0x892322263e83232fd0eb9492e20cf4419110db0944ac43b94a2962241e4a2970f2830784a542b2b6ca6864951944458d9c4a6db594f6668715e8892520c9ec7c8ca848ca7b11a3888a26771324a4a443d5f25b6c5c039a1cb24b4e221cdb07aca13352260718fa5e1e08b89c66b223283082871137b9e443e3e494ee7152c84928774a884a5d123f473c3d16053b69dc43aec6790987a2e8607173a5c4252e890256b2cf96884a56221c49573a2c1f6889c6da92a1e664a5111114b8954b60f5921f09399110a573c3c438da4450944a7e272b)
(k 8 5 13 0x12e224af1f0734d48b84a8425c8710e578f899c352d10e43d2a573bd04998acd552a898ac8b5a0a561a08fd66667796b9c99863285ee2853f89a7c838434a892a0e9652c13f07acc7c8fa271128252ec3259f90114a21ca5acc7c47d4a8924a10e279d6276e712eff3bc7eb36190827cda23e39d1f29c85134b9f44490e4ba96565653b13d3e894cf52aaf1139f84da9507b6883c7e5657083ca494a0f3d4667e0f22949f6d0734ad0c5854a8326c7fc664225229642710fa2669739a5656e70777f899d867e12ea5b9d3f12e3ba5aff95d04cefd))))
(br 79
(k 7 5 11 0x142448896785b0fea18393544c4fcab11285aa1426322e8927e398b52845b31b3d0a20239bf4839011cd9e495ee63031c8d4e45c48a864ad54d8486c31107f07f9f8ee44ac62e8527e4fcaa2231752b5506fb22e0825b43892bff0620ea60fb3eac43e8be7331858a9cad873a6cdaff918630830b7378bac44368218e9b134489b94e871ce5085b2e9219484dc0414b334dc950eff0ff215092dc4d1ed3)
(br 103
(k 8 5 11 0x7925a16daa63052c8622444444accb6672b4d5aa9704b34abc3a8c6101a09e44598c4b4f21652f31cac40c5cd210a910f748d0c50a223fc9bd052943ccc488ff170da1b66624503356aa6c2149dc861e999190792867a851096a8e747e6697318d523e47dfa86b9c9e93d869aa43e3e4d4852332127efd11f0d73a9ce639c80cbc399ac7926a16c79a086348ce790891cdd0197a042847791880d0497cac571fa86b9cc68712f5090d7390d2430191a3c8fa2e22ea17d88784b5536eb)
(k 8 5 12 0x24b211365789b485aac91216a871b088392f47b755e2032f1f6d523d36a51a634d4e2bc8f4dac4295a622ed50a547b4d3626c3f936a55dbfc277191232175841244831214d9e57620cd307941c90a15d69b20e435a64dc6a9e536816484790b0f0a78c834abc14f1934a3e1a831061cd4ed308798d1e9b5886aa0c10e1a9db4c1c506435163c8d320d2abb09dc843fc5daa47a6d4ae708b07a918e747b4c24523246d3428a19cc8ca0c284e64fd06fd45daaeb5388487fc960e1ce6321f2375a148b9ce39ca19190d1d6c969a3c4ce5e2573329dfe45c83c7ca088fa56672f75b553639c3b8e7839c46e845b751720e8ccfe764bc43d073b3b9171193bcfe22464a512a9988b254e70773b557687)))))
(br 131
(br 97
(br 56
(k 8 5 13 0x9f13efb095a153ebf212449113ec55a847d9335f9cd0e2566b122959cc2dc4d270f1115f899c444267f135592910d93941277614d67f2f24e1479dd867e4952d9aafdf644c9d9e489b9d2724a7703e9762627f132db594381649a875fc445f93f086bf92bec39e26ab95a5c4fc289dc7944d265b47925e9143aec2acda91899893d567f11436820abb0ccc999339dc343ed0e558fb2aeaf3f92855ccd4f9690915650c9491cb4192aca450e2452f3b9abdc426524d5222a2a6ada4f25f41889254d65a25eb6c45ce24af71ee73888d852539e7e4961b410cf439597ba46762224469a4f2222ad0f42a134110f13fa0c9676496221270f73be6263f47ec9488911b69112864abf06f4992d938b588c4c9785ac9c9dc3d7f3517e868bfb690f89b9e568b)
(k 8 5 14 0x50c499cf330d649626494ba4969f3b10e499190a15fc96c33f0bf0bf43e7b2924e5fcb64a5acac3c9121270f276f71ef359187bcfc7b92f12ef79ac8caa89aa5c8b7b936b64ed3313343d1655ea32b4fc99a569fd145e5229fcb487a6a1f6a13267f2f09f2229b116a199891157339f836cee6af7929111169317645cac256675589f9a49127b2b45a844fcb67b8508b6675a5168989b544983eafc67a4c50aae4a0939fa46326563ee23250848aea14385b49c4e1e0a192bec244c639a7c89887a1d42ab1339aa6dee26b272da5f0d226acf5f8bfb68fd958bf0b3274fcf79dc94b691143e8216ce724a44d05f21bc7d2249993d1ac6a8795c4d1685))
(br 73
(br 137
(k 8 5 12 0x6f13fa0abc9f90995c3c3788922271a0a2c5155e1926f398389bc215127ed051613f38a5ca2d2c37927a29cc3788921e71a0a2c038712e3192549d162244f51285729338b8abc9c8f3fc9ea7673c3e563fc8ba267f6d0e5939411ab259f92924a4fce75708592bf55e19273abca085f4b92950437cad128b2527384f696f9ab89387194be68225c6f959ce1f5322e45d5eeb1423fc87cbe7e154a12128f958811e50924a4be5a717283fadb2b0e24251e5520622bb)
(br 117
(k 8 5 11 0x27b2908fb9c9c45a7b1f2524f44288a4656335ab89fc9492abcb1a0d4c1e4e20e30d8f88b27a45c7d199a89525c4ac554acf652e724aafaba254459c464916859a892d05350693c92940cac5792511e57d5d8f912e847dab2915e9ac65121a48f91fa5d04639530d6b12692b465028527a4f682254a6c9d628f86cec3f92a2574512b254286927e4fd62857d8e72ac73a3cef17042d355e8b857cecb163842b74714488b424e624e92cfc47f0735a08174ee27e2e9dce24f52a47dbb2927b09496572f)
(br 125
(k 8 5 15 0x12d22454e4b2b2962bd131725e938531194a6a66725239a1c95a8887ced191ff253c8a5a4f3b1134145867db44ee1e96b74a8a7619e699693dab92da5c96562466d0a6692664ee5643c736499c8ccb42545d878671750e8b9a8ff0b12f941a9aaca2a822561e8907358a7e7ed50f208b19eafa9c943e64a96b74d633c349e43fa54b615339a4649d3348e77256489b19e9fa2c348cf19ed5b6c3d0e852569fa6621e8b2da4588b87b3c48dfebb27e5562249e1b594a839c3c49450a2e7e5064e9f21e284d2bb9792d3fd172da4ee4acf0a145a7e9671)
(k 8 5 11 0x99d44998af31e234122221f4121ed56385b57a9447a4a21b4110f2e8af21d0b3584887a2ac421e22ae8e5354f9b4a4e446664ac4ae1e87a2cf41ca8fcac5163e738787f8a59d8a50e2ff969bd8e0f22558ed557d2c478e710f73d04ff388f221c478671c5ce7f9cc3fc7fcbe521e50e8b974d2354acca4889cf17b68dd49497a4a7726a92b944f667111ce4265e23e7a4b64a0fee710f50cbe22731ba102e75bc2a94a9dc3eda02a9452b6d47c36560ee7913d2d9091e6c6952123b87751428911439a67a12a439a65e8f11e4261e4cc84d05ca1e49da130f2aee5a592b0a269979c646bb))))
(br 85
(br 137
(k 8 5 12 0x2bc7ca84368eb2574527a79509160d6739927312ba3a2c1cf0f39a1d2a27f2711711256a121ee744b54958458ff43d1421e5709509174b5ce116bf13f4b9169f08b0ba9fb694309099be52e3dd33459be22711ca5bd2742421d624d888eb37509509231cb4745d5e19d2b4b5ce8f0f71f69a4ac45cb40e7114fd344648ca2e9b732a89dcfc92bacafa384fd0e18d1f3327e1cf33459234fd1e3dc8cccd2db9954759255787bd5c73ccdca1ccd54967f471588114d92955090ceb112d4ace6e709fd064a45c6ad5e136d073358809cd59072449f5fb5324aa39258bbacf285)
(br 145
(k 8 5 13 0x2852d1298894243135849515067618f418f84ab1c9f96d2c3e64a969090fb619a892a76971f31112e425253c91118e87c24e677a0bdc43dee4ac99bdd3d8f93d5784261e5b06d1c612731255054a50612794a8b129458c242f9294f52a7914d6e87738bdd12d519e4f8950ae710f28710e3e52a12b0d55cf23e5ca2551f8496e1e25458cb44a9e58e27d5e47ca0c9c13e7d92db49ac25ee8526625b352676da082aa5c87abcc60aa7728a87abd624351110f88a5cbb11187abe7a4644cedb25141888929f5f36907cced2d3e95184cd5ee8f)
(k 8 5 11 0x222a2c94215fa3dc7bc461e8b050a232928ea2c967e51cf7959cc2545f9c65217f4528f57928a3a8443e52e739bac43863afe222130f109878ba634a9ba5046e9163252a4fd0f43b546490e8525212b2988941969c5f649c9dc7c55daa12b1f73cfc355018fa333575d0c8685fcecff92827e4a8525711b684ee4a85648f910b4114f4b916630b6c46822db114fafc25b359592d44682f72db59388710450ee5d389cc5f85f111a0afce28b111388717c9aa22294b9eda2fd16872824f69a8f5d85090942b544650ab139c4d5177391739d1e129509e5aa3924e434e78fd05d733)))
(k 8 5 14 0x6490e4a4638b68bcb4948a545e5a4cc99a1e22950c7a98f79187f99e4f96cc914a8799c95aa09998e1ecf27c33c40cee4ac90e540819e66638787912d3698dee87428968f71ab339da1c878a126e66504879ef6d26a10e21c86814dcce761ee1368199cecafa9b3c1c457891889cea69f0f73786f52843ccc99a149a8f725e95cce2225e8596afd9e04f68b2588d4c88bdc0e7254be5a54c2491e23334f98d16fb089b54de0c71f4d92b4ec9aa2e9b438a11c42a8f28f22652a2c4048cb56a623335a1a6dceeb1f60c73d1e5fe1e5ce04ab9e232b11112ae7b58dd0a2950f27131d0c2227153eda1fe5b9285b4444ab9ce73313f88843c8e3c9a443e5623e7e5b9dc4d0e39c99d3c4a52a03fcb6469b7f9237391343b54245ce0ee63439c54abb))))
(br 106
(br 137
(br 68
(k 7 5 12 0x3dc8b88588a2c50cbc9193d8f8a121e7e49c99bdc49c9f7cc7c2aa570f109a29160877b93c4fa2df24b496bf44388739c467f7f2988c8938f9551715721cab3fa1873a132b2d33f2125162e4267eeb10af70ba29442c268e1c4aa8b47aac849117b89f3f893911a09bc7f1199da226745897a2e562325b08788956f703c97e5e0b65d33a2c52e5a429fe7ec3)
(br 149
(k 6 5 11 0xe71161bb3b0df114386f25f1125e9549aec222931f2875d8a545b0c4fc10a6b3dd3b7c94b0f33aac939ee97a7c27f3d9183ca4c499bc48d2648cdf115d8bb43c2ecf728be4939b47ba95568f)
(k 8 5 12 0x63579ef43156530ab7bb742be46126af0ab57d0ea60aaab459faeb0aa514a1c86f21544090b791452145a29c87b0cd2a129830d0e12f57a4cc331dec2ad2a0ce42aac559d64bd5e6349d4c42a7c82f910a9188b4f88f4bc91a9dd624c126dd9787fa4c82875d8752143eca6a10bba6c8d861833a94c670f242879479540ce8509539a4679c1905573f033c3c31abd264f829ad61be5e8b278bb7f83782e99d0e45b0c619d7595090915ea50c33fdac87a7e6710e1ad3f5598610d2f1573f4fe0c24d76ff41841a4cbb13d9f97610c85458bb08734a2eb2f925e84c8c49891d0d0a1034329bad4e55c8b90991a9c4b4da4fc933990991aec848f21f2554250a43c2155ef92473fabaad1f19)))
(br 125
(br 140
(k 8 5 13 0xcf0cf2ac939fcf45385387941a4c8b2f29221414c4d1dd074f278495f23d7f842cfd4e8725e26dfe14e8b67867a6d861743c96d2643c279074b266cf07e45d4eeb0c3524ee0fd4e41a9e20ca7aacfd0e30c19ed65b1422f8585f2679d7259583f53a1f2a6916211675867369650e09335bac9f92d1873f43b3cd210e6d10e750eb43a154e0b2871f24ed3f7f9a5075914b4b4d6126b12d8b1b188913f2dccc44a4d0e0ce1dd028712d4dac458a666193f07e5549a46799293f43d06a5)
(k 8 5 13 0xc327aab22ca8a764ed172b0d21c47f9b429e5f3d9f82d32f5167b3f2a29acaeae4f4a2a572f4d543252d614f3d9793d18f6b13f4993f61cbe772924a27c22666ab528559bc55c5337d3c7ba7e4627b3312b2317b3893728699a1cbd945aa9c6a32f7c86f2c49992f43d26870559e84fcf666f929f2313626d2a174a3a55164f551095a1a2e1ecf958077a28c52e712762949da2d9e142cf12e8b20d3e49452a9e7155bdc4b816d4a3f498a555a549d95955ac4556b2539420fe2ca867a25f6113c51c9eab2b295922a10aa51ca7cee8229522832994925e1b5eec31599589197d0cee25c5925295aac21a929bb0c97887b0d228344a1e7f1113f5889da2c4d8eebb978ab31c88aec2ee5f3f0679fd36558795d94e8649c93956b19189b0ff96aec4385da1cce49549a1d2c9da2296ac44fd1653d7629ebba1cbd0717))
(br 117
(br 132
(k 7 5 10 0x4be4693025e5ecf4993526a94a4e460a0cbcea9304ba4e5ecf25f17a4cac8b95797933aa84396526eb5a5f0f499b4558873ba166b190e63e4a2c5d361e55610ec745c96246a189329d2c438174eb8349cbcee4ac9996b29a1c498515272b4bcbd9f1f)
(k 8 5 12 0x16b0a6c66428f23e3187721d0695cbca48891dc97cae5222c790f24bc7c5342ecf50224c4ed9e8b13727a9717359a44cc8e1131f292a6cae6e60d1f41a9632fd15e4a84643cced0e63a184a98c47cae461e4871ce05392cf5195798d16232464559f916e710e8caec21e7e299514bb3ce60eeaf0af1de4a29e3317058a9e32e70ee232e753a1d061e49728420d4b192424f450687213c8b6cf464a867757850d0e55242528fe7f1f558894844fd3d94a431f1162a6559f8692a7652431f29834aae8fcfc47e7f459ec94a59353593f23c22d0f8153c6492a6aa59250d65b4bb299e867cf47e102790532e88b1e4ee175354bb3e5e4d4a747cad270f))
(k 8 5 13 0x929c4388898fa946392d0eec73a93531e57090b5a2682a5825def0951535b08c9193439e89a935ab895679dc4792a2c52f4f13fa2cf64a26af714590d6c889114bc942bb3f1ef3550c7e9505b3b9214f4979d93d88a3e570f025f3f88c9473c661e7f92f3dc102a54d9269ebfc8b93d5587bd0e761dca57383ba1c3b9e44a96d3ba9427a951de76dd49c3e561f255a2e24d5708f2d92612335ab87b9c6227787c940ef0f559221e488a05363fc4a8950f32f484ef0f4991145c1e51187a4c87aad1f2b15723c4191e937fc6646bb052da5573e48e1ac5294250df29b99855cfe464bc3b895906935dc65fe1433d0db3512612eab298939ac8c215065094d9dc64216ae19e6f0ce6b12367a8422c8f119285d8870899ea4d2f570cf25ef61ac4452f0944cbe6e19e4389121d421446799d0b570d633d0f1153cae1ec3))))
(br 126
(br 137
(br 97
(k 7 5 10 0x7f27e97093c45f28b043afc96a7e53ab94108b9fc465f2b12e24c977f8979f4b5958932771912e4989793dd49591193a2df23ed4b0fbbb84b916718888b0d28750afc0eaa116d22b59f99c4897e27cfe09f3fcfc1f4828c90f0833f33a2df285)
(k 8 5 12 0x12e8bbac458af7586b040a1eca675da949f8854593f0892167e8b97a7c4f94a45c9f44811748a165eaf75839cbc9f2244184adfe67a5aec539452151e08547abe5eeb4088913b9799d2e9327e242f9448759174725a22e2249a2686112398934b8a14ae4a7912e126f9a584f8fa2c4ad2f2d29857a24eb0af93d0c15e5d44a7ca18812b29f8fa790e24fa2c35abca6f9428498931266b2fecaa50af4ae82972761044b9f67a51435a14bf0f2428792054b19b283592a4108fa5d5e7d2fc3c90a3ec642851127b53abcace6f9338a525c449e452a2c4bcb4448af225f2113473ea151eab))
(br 117
(k 7 5 10 0xa192990b9c90cbc9d8e71cf474be42850c79d8af1226b9784f55873b3c99906ab033ce6693ca4d1f1903cd2c3cc949293f29c9fb9e3f21298bb0a4b1e56939788c9194382333f73c86fe531254d848a6d9e2bd2b49cbd0a12f2565d49c945390625f551568b1573f99c651f17)
(br 125
(br 51
(k 7 5 12 0x1062ed3f3182284da0e5f1143a9494a2e29511a0aac8b92b0a5c862e20e335d15e26e5e6b5292b21f530a78ca572f4b921057cbd03432822555f539fa4c8b90fa092113354e7e7322e1a5034310225ea62323ba5e672f45953112496964a67a5053d50e22226333f0899f9431130fa5c5d26cf1762964e9584ad2653a5cad85d21ce6294a795c444ae82446524949dca69617e73978bbc452f9ec3e7ec3)
(k 8 5 12 0xbb22c5d8cf45d0c2ad1227ca513e77122899fa0c1dc29902894597693141528cf4588324c49d052f9f86197e532932f17e0c324e973f29852d765e79112276cf1129397a2e530f17e17ebbad8891224be1ecf45899cb445e5a95afc4993e61c84b2a8a2ac4bd2e9325ec3218559dc8945d249589328e8b97d567f111568b8ab638619fc864bcbf26e5d44857a445794316b2f45cfc2fd0e9e845afd2f92c3c4589f25f0f3189f0a66949c5d9e85))
(k 6 5 10 0x45c87a2c4081c502937f92f43d172b12b8b88320495a32ff33a944b8790d69d99ca714997885253499992f25f6592cfc4594e0f2715292e29c1f4a74b96a3e50b3d9fcae1ec3))))
(br 136
(br 71
(k 7 5 9 0x13d12eb112a7c909588b14bcac7c8f9504fa136f95293f49e32f712b7ca46465ee505091372327eb6a132b49aec2529321d36040b1d36871369f2329d83ecfc93c6646ab7bb4c7392b2fcde08973844d6e8e634ad3e425172123e62f2b5d9411429f1192abe44486d2245d3ea144ba86b11f222cf92572325c255713)
(br 97
(k 8 5 12 0x13f1a69b26626628be6ae4fe7621cbf13b4189143cfc51d569f698671bc6b17409f19a1be5171313f7c8f91133f9dbec8989186afe4847d4669a1577f4be46036aaed621c4f6461b666abbfa7c26e674f7c86926c7caad2309b3e6677f17f5b4459244d9a6670d02d90bed9e29c3f8911dcda1fc50a1d9e292879dbec09263419095a84957ecf227068b0ab924aa4f6121748b3eaae7ef7022d56bf26d9e26e462443e7069ecee324bca1a5e6309e99e42f917e9292f9e8499552507367cbecb3f7d855ac467afc91a6e0a67353cf6570f)
(br 105
(k 7 5 12 0xa705d05b8c92f9ebe4a64fd230b645c5c8bcbe569f03ea7cda1c43ea7c2989f43a85f21bc16cb29f44aac227470ba43cbc1ae5e9312610f2f4fccdf221c4184f68b2f3186331d120db2f25f5fb4a7c9e8878c912939fbec4387d9244db1c26df226e9a4b4f889a2407f33125a0a7b234fbe41f8893e82a93c3fc1cfd56f713f44843a6e4629b3351421d372313e4589f55c4df2e7)
(k 8 5 12 0x4ad214f49092b9ebe44ad12b113f282f93e87d2923ecfc27ca65b682929c63e8cbdc29909232f73685789f7b89f2bc1f53ef7a689f9f94c2bd0d124645367604f45ccc4f95f579ee44378955792b1ef3d1579ec7c5793f3f2993d0dcce7327e46450a0517437cc4c26eaf8b858b1c7b9333dd122bd337ca6c4cc2aa265e8b4f88903f4ad129f019e7eaf2184dc84c727a95c3c3995e7d358714fc4fa2c95c3e66f955889c8491897be51733041a7b457cc3c4f8891ad061f2872bd573f4983e4e657c3c2469f90bdc7b8e61cf03330551ae422bd2a0fa1c666f74faac338388f49dcfc388955585f9c5026717e50cbe66102631562ac4acf61e2ae7ef9071318de4f56a69a1a2c25e8b998f90ba1c4a6698781acd25b9fa4d9efb))))
(k 8 5 12 0x1652b9659e895877abd15630f27e4feae03bcfeca572c61ef726617487cf487bde462834513f46517918e595bfd26bb24e9d93f1574314a4bcedfed327e19f2f938930bf3492b49b3c9593f3bc8e1a3245292127b63a08bb95a4c1deca126872c7410930934095e7f659e852a8a932562ed368797c8e1e48449cbc624d30d10691be62eeb0f9378af759621049785354f239fbad2651d3e10a9f0f9429633f0eb9f8f91baaf7b8854f8bc10a9f15e7cac68a4110a2c55e7d558af28e9f1babb08ba9d26eb1f22153e3acfa2aaf952aae321ba9f2ec5d9f2eb0f79694357836a7c7ca8458abd0215edd2968eab5f864bacbb12e5088b14991c3d0aab2465284090d7645cbb75a4e5713))))))))
(br 81
(br 124
(br 80
(br 139
(k 8 5 13 0x13313389c254d0eb2bc36a26aa1b69b29143b6c84848acd0e422fca4a5efb0935f96191c9494cae8a226b121244d6ebb998692930912facc84aca761f7433f6932711358ccee63f04daee6644c3ed4e46626419087da9641d13999a65225f2984d741174d49c53c644cd6f21ac8d347c34c5da3676604aac9632536534b3492917e4ce0e7dc444aed6276b191c968a24e99a8b111139993394c1e134712f069d957f43b19232262fec6bb156d314d4ac776aa4a4ae265265eeba28b1aec55b4c29c7a26e4a5165e33cab1069ba6bae4215e4acaf5596e8519e19eab459a64dbae4e22c10aff89c1c4788f55aec7f88329aff5dade6731)
(br 137
(br 51
(k 8 5 11 0x2666303998a2c2fe632b2324265648465ca6ba254af424458fd9ec7e63531272ec4191aaba981fe62bf4a84a9633dc7cc6b720e112bfa98cb196899584ce530f21e998a4c3e575f10f44d4cc62fd16c31294c441e634bb384492f3d0e5a5cc6a62c42acdb4b1634995bfc6a88b658bf1263751f3191641908b14b87511e4111e6917e0832b8798c3f6968b6186ea3f2120e45ccc156e519695a98ab17f0745d2e633b16229ab12563acc697116fb498891f64a912635b8424ca4516e6e86358d34f62c50f2f)
(k 8 5 14 0x30c5b895b55ba233255898c2fe922a72b17f11a2965256d511f309fa38d4e62ab0937294b328ab25645d2c4ae4ab136d34394f729a5590f849277b8b72ac4248b3d034c7c97b9526bf1dd4c478f655933728b723eab8493c534f62127b6188f558b139455c25272b368949575303cca49e8e598aaea6bf1a624d7e24709212bf558ff2b4a81a46eabe530f0b634d129592f2b61fd2f95c95622bd2f4946995f3142d141c6ce2c657330f613d55c7d9623eab8885bca65f093184bd7e930c649b0c8f8bf43cf76189315e571fb1f98aad176b))
(br 135
(k 7 5 11 0x1194242edba8c88b0e32946676c31491f83bcee3eeb12925c999fe1e46361857a265f671568ba28630b74a8fc9789da4c44ade535d25231b0cd2fb0ab6a8add142127132a4e0f230479d45165e4d4eb6b4999e439291095db7442576951f8b107539a4c87093a4977094b889174208d2792921d67aa28dd42c24448693c89ec46126d0d244a2d872b)
(k 8 5 13 0x45a152706324e5e1b5fecb0bfa594d93832dee32da7210cb69d2dff3124e4bc4bd6f331861fc9df60cba68873bd2dfe6905fb0cd250c55987271864bda7332863bc8e8a4cc33d86698c831956cb8f93322c998b716f2114e87a2cbdf7111761574b55d964bc1fd974b95855e62cb8f9230ab65c7c678a9aad972b7b92f1622c5972b0939192917e43cf65f1f75c244bcee4bcff4a56e3fd5622c388a998eaecf3fc8c845b3c9307ba2afe4b3b618931ee4969667061c968a6322c19d9e33cc3279173365845a671924a1cab7998c3939a422c6189f670c32ad7f7b92d15f64944c4d2bb0a398d96b123e32ef201cce293234ce43b2e62ab1ba32c93d36224cc93afc1c4974592b0e561bab11fe989354c498e1612ab252594b2c966252c92cc418ea745728cb4a53506365a5f4584a4e4707))))
(br 68
(br 137
(br 51
(k 6 5 10 0x32e9a0ff2b0d717888c35f8fb0ff8ba4c759a56e6d0c97f88fbf56e15f173fa543ec2da3c95afc1fcbe223ec25e56b14987f6587b32c2dc5e3e6313123e935b94b0d23aa4ccb2763dd275fc45868b)
(br 181
(br 166
(k 7 5 10 0x55c4469861a2d263dc2ada66d0c3a1a2e232728a54cfa222dd5f8e513ecb58cac319161b56e65ca46589332e9645c72a3c4f933279caff116b742cc40b6751567d1f90f51d16948458419d53e8598841a7cfeaf)
(k 8 5 13 0x7fd147fccc9391987a4c9388b117410d27b216131f15e1fe561caab2791f2128f2c4c61f53e18c13e3eaba1b2c5788b32e663768a47c8f8792ae8b916129310945d26b70c64fa5624c8fa12bf388c6ea5d5411433256e9dcf48493345d6e1cd5f4542cbc36ac6658dd22f1f2d8851b63210fa5a4ccb0b64f4fa52c6432d27a591711eab42cc5167b87d10a9f10ab72fc6521e28b0f369961574542de412729368b723ecb131558bf52e5293ae9144591f4f8c347c9622eab252309064a4da9f24d7e5b84b542fd3e47caf5b899bfc49e3f53558971171f2be7632c1e4f69314924f7916e7a858cbf42bf572cb33a488faac5f91f55d5c8491f55cce7a2fc99cec4ce3e2348b93827e3f3312657cb72725aae824f52f25ea088f429c4af89f45e4613eb19396e8b11))
(br 136
(k 7 5 11 0x2ae8257c47d56859e842cf6c709055c18d575f429f67a34c3ea9af7a0c8425655a2dfa2beaba087b8fc30e868ba6c9c34852d7c52c36824bc4256e425575f9e86916f5fa6ccc16323157331972f3195f12e7d1567ba14328ab3eac49989797c248d4f91745)
(k 8 5 12 0x12b109499c42ad2a1d53e1567331a1411ecb11e859884fd14a2d4c4f89f43d0612d515d6a9092627111f424c643d16d54988faad9610931916ab212424c647d16b742d0c1d48f98887a2d260d2319172bc34c3d16855b8af194459e41f6421eeff2be628565d349e87da682da14579f421e92a58c8ff10a27c8b18ebf471563188faad162555f5398bf435472996124d6934f82fe5295a4d161e4b110a4adca506121634daba4c1630975c7ccb31872d343196e851097593345c7c84b2cca2663d324529161c4b17284510ed584a4ca2a121d66358a1484b2c972f))))
(br 101
(k 6 5 8 0x1620c6b18fc242575355818d571f88bdc15f2f88bec34894cac2169627b43ae9631f84bfc8c93e126c7087849e47d91a635891926618f09498fb1f09f9989f95b3d5707)
(br 125
(br 136
(k 6 5 8 0x2731728e8b13952abc22e562ae670f15e2148b1a64298c4e65e2be9add3e84aeae15e45cbe735552cec91869a948797827a939da2f2107752c8eb745)
(k 8 5 13 0x8ca7207aa57f8a5184f621e6361afc4cd0e295060a59cc9ca2cbe1a1ac8687da6c9c59e5e86d1493ce62e22e1c47d3c9ca6314a9caae1e2c49992ae517e6e8d23548b52d747f9395fd1c49d7ec30f6435076199e767707d728b71567d3c90f524692426e9f4c6850d33fd0e1355fce46e93b214d22fda72f8684fb948cd2c61c9c67838a50dd318d5292a0ce54a24237652a51f70e7907134b942ae765053b35a2e1e5153924214b213892b3b085232a50fa43b4e5e29673498ba4c45a2e5164e234a50932ae4e25235aae770f1554a8a5a4c5e7249ca0ca494cd49487b24c94a7e46dd0a535a560e2143247a42e044f8754990f6e9f41164994a42a508b27d06174a521a9f6ed165eaf))
(br 117
(k 8 5 12 0xeeaf4ad0d149418d30e67186c9c4ecee4584394a838c89595c3c1f50e0eea54181aece7186a5642434d56085649dd5e19eab11eaf90ce40f68334d5f2f98c5c4399e294f257d161dd5e1a4a3a76a5868631629317ecf129388639194112e63afaae124847d0878492331ac4afaae2e1dd170859c877a091710e77a5c25aa15f5f52c20d5f5d1624387717f2916263aec265e0ee45a0c419192973955c5dfb1f)
(k 8 5 14 0x8f47c0f3094a63f0f12e959197bc4414a5261224c7db6b1c8b92e4acae1e041d76131f23e87bddaa25d2b232f788dac1b48b938ce1d53e21327213116788489f93c457e46523123adcccbe4ac3b99c52847a2c9f4292327cef271164f90967ccdba2333313f232468693b48e0e717b895c64abc1dfe2ad0d03e9e5096ecac888a51b4711ba859589b0d2215bb2b9d98c94a3299894ced0d0948f4d2157091a6932b388a522224ca59d994338ae42cadba8b87b0c95a5e19c31956858484fc9c41c662245c13f4b4990a4bc837ec65fed3)))))
(br 88
(br 62
(k 8 5 12 0x12b3acb1c1c1e4ab498adc84c70f107a2c5c21f210a734cc349c9cdb4d26a5364e1873b45c79292a6c9e8a5d256908a8a1c18e77072762dc9c2ae4f094867a2572f41c2ddac5588747884b2cc629ed6399a895c8495a2e45d132ae9dc665e83c9e9a85032d0ed3043b761f2b1e8246cbb0c1e8a20f5b4285b1ec8f8fe9305b899965154a8710e611364e4cb1a73d22745438e4da32c318c32d91e439843691e4285f938e4ee32c558ab9ec8c5165e5366628e8723eab29a90d6e7b1314727b2f69bec1f8cb24eab84843b751369cad3f1126623c9b7b89f2bc4fd1cc383833c1c4793f2b899131372128f4b8b86108b91922a4cf24189347cb66d5289f226af0c78b956d322e3ec57a57131a7174fd1c47b0e4f25)
(br 66
(k 8 5 11 0xd35248fa0ecb24e979ee3ee236b25e4852f31a931312f4ae1a8790f358f722e9ec9453caed6092af27c21e633586327ca629e574989d149991f9a895d349cc5c9794d4e62e7f9aed61ef190777b96d1e39495d3495a5f5127e2614f2b07f9ad96758dc6587757855b2dee8f07f69895c954e4fc4e8a4109f10e8f98e7a41c979964fcac32cc627ca725ecb95a4f3dbc87712b3ba26ab0cb3b92b47c4fc4d564e62e5b07747a1c8210f1349d1f222979fe47dd6530da0c62f3588745d1f2b0be17ccb439de9309)
(k 8 5 13 0xfe6b1dc3ecee5f13e3fc4c8f892831066187720dee26c8324da72514528b258b91e24c728699ad972527a8493d5268b1127229313888439458b926d3106f792a94da3fc3da1265093811a6a52328f638499fc898fe4ac83a474565d7c51e2651e46af043cae764e4af446470f109919234dc7c184af3d9451cd0f2f22218488c26921f684d247da9e720feaf20e89c468a15f071f73992c5cc68d01dd373911793913a285b1398bcad1936c954a25645cba1d7171d618d174dc7c43d568b91730d0f2b9cd261279)))
(br 100
(k 8 5 13 0x44c84c3d1725e7ba26cb06acf6271f09b8b9d647c19e3e8b20f1789adc43d1720dd67d883899174f91719647e26a711710998c7dd69b31abca88cb4b8899134986322673659c40f72b5393b276835f9a44a2122630920f3931c7c34e73171a70d1131a693c5e632521a51c51d7f49349131ac7f8ff55b2e13753c91320f351965110d3c889a4c3c94ecbb184f626cb69904658cb126bf17ed58989344c4fb2e0e20e9cd562f312263b8d51c43a9564f63e4913112ce2514989320e7f9392a73d8faad970926a3ae7244c6ad1d1620c8b5b887ce43dd964d5aa3ee732b539a4da45c83a2e6921e8bbac1e6be83c4c2885121e929c656424426863c85b28cc60e26227e127139aad0a95)
(br 82
(k 8 5 15 0x6199c4aafc5f9164508b618d5495fe1fe61a6d7e5b0ab2b84b98e63388eb246ff05d97c7f0f4387fa1a17e1e2330f908dd4a87fa1f214d98c4595c87883286465aa41ebb0f5da1e767722e618759de5e25f0d1254e697171f630e77070ae4bc86869174352a31c4d7e4ac6345c44e421de4b6512a2ace26a95754d3392c8dfe10d4e57e950c62fdf656c25c7f9ddb549273239584bcad2f869c49193986b1c91a428c929484e20ca196da632468720e9090d50cca1acc321a9595cee72dd87a4c8391920f134583bbec4592f4ecc7131ee1ee0e3bc8dba0d646bec495272363abc4a9294c70a958838c82da5494a626ae14ee0654981f9ecab4a851e96958b87f21a9da4c9731afe260eeab07ba3abdd71f)
(br 74
(br 139
(k 7 5 8 0x11f4842ee0f3112624e4e2dc3f9ae97250bb2ae0e15f4992c8c1c6922160e1374952e4b0d0cf95898904125f6b72d92b0b67b6a84dced1f23e6d11f8393725468559dc839573b0691ddd71f25669bf48b39)
(k 8 5 13 0x4ed7e7b13987887a9e3e10b09485fe43ceb20ecb2eb0d08252d6365bfc84a63233a87dc3c7d997070515fa424b23e29e1e4e60e23f0792c8c9294b374e61a4a73f596ff9486e8d35798c9c90a8f9133e8fc839ac2fc2fe3e7f898752fcaf83cc676930d63b877868fb1f739948ff43c41d2934bec87bac4288590a1b1331adc47e0e25c49cac4ec4990b2708a2fc831f9cc35d6cf20e41e6243c4c60f232630d0ff83b2c8644c494fa51428851132bce665ca454e272721a4c4452630d83c8c2470f9c92310a4bab8ff65cae1207791a923f0e6428ee21439cac773ea5c9c9650da4bb2e0e22d211fa2f0fd89afc54d97072722160f2b25cc63eab))
(k 8 5 14 0x1ff25083ce482cb18e8f06b2ae4a7d055b2c6992885156cb1a8cf2dd8320892a46532733123e2126389a1e4106b23e67cc4832b21e5bc654e1ec45adc47d0765b3d360a732e574909cd268b3d07f98caf498e560d57253ed8c18c47e125761f399e88b27633d97398688bd143696f471fe6b9290d4943fccf35c1c499fe1ad5633d161f4c73dc8843d261f556c70d63ea2c45cac5ba6c22ca621ec722cd64e4fa14e7d1fe679ae5633c8badd3763a489ea9c8fe0c5b88b358854954e691ca7d8c857d148f0c619e8b20a14246a59cb6d83c94558ab8682aedb2519ecb83ce6625b0dd5b8ab478cb3e84e50f75b3d4e8723e1062e14c8532d9e1057633cb6c3c8790a8fc347fc9447e1acb5586396e4952e2ad1f11772bfccf18a4c22c878696e8508fc348f90b3155b2e0e71)))))))
(br 79
(br 68
(br 137
(br 181
(k 8 5 12 0x4bebe2fe8b0917d5165e931164be12cb07ea56824693d29af30d3237b88cbdd3312f6f0d57bd9dff2d17e424bcae33d1fb4d369094b484afd2b112b69992f69879a9a857b835c9842596631ac7ba125b3a884ccc84cbc849e6f745d24a68bf2adfe5164e0a57d9943f8b12d8d6ffa5824f1929311a6bf51625afd29a2c68f116991f1e68523e575632325e93d6e12514a4a8a51623234c43f6baa4d355f1711169842cbe12214958a6c9e22f75757e4bc428bf8b9e70949c34849332c422caf84dd4988e285978429632d8d945252a48b1a2cbd2d149292b1a6cce22e5)
(br 194
(br 141
(k 6 5 10 0xb3bfe9aa0856e9a6d70aac504559964cc3aaad0b4d7fc84215fee5109212cb44556d510a65842bfc8fd1e4244431a15ca7d)
(br 136
(k 7 5 9 0x14525ea3b4c51d56426b72725e1574593c341974597a5ae51ee4b929505179387b9f494a7b5f918f71c23eaaccba3c8496a424b45f8bfa4c26ae153a4c246ea364f2b12d436be514e597890b4cf73968e129a6cac57cd75b8b87d1babf2122c4e53e90d8fd7ca6c5d5733)
(k 8 5 12 0x23f232baff0e305212d52a64b5ee10af7ba905ab92724f4515f2d9274b8b8a0a1455cf742d147ba361af32d23946b3e9c22668b03da4cb47291f9988b24e4bbaa4ccb3882c657096a90d1968694595d8c30c4b50612713250b2f025a0cda244e22946d194368ff18c5cb6267172932708b2dcda2c482bcc484cab724cb458b952634c7f1e6f72563dd171c2e596861bfe437722e72886bcdee3f4290d1f62534b41c5c4c61af31ca2c4a2c34e532cbd5e0e305186919ff2112142b95974d0fa3ed4a244a4a963232c998fe32eba8b95869d1c9132642fd)))
(k 6 5 9 0xb124a93092123e83fd7562cb17d36c450d05d14594a67113e897c245265e526671149b948492f4269251434e9b2720ea6cce2252d5f17)))
(br 141
(k 8 5 14 0xb62ec140af94d34fb0710796b94989f7214342ae4e4b55e88935868af8390d98c5c578af39517838a527311868f73563f6d098c85564ac29657051352f9273bc1eb620e235f655d6c8690d7dc462e712521072d8fb90abd2247d2b52883c8c30d06622dc98a132b6a907192b721a272857dc4427311528fb41e5284abe2e951c223294b8424651deeaf24a948c8579251f4654a15670bfe6233908e10ff70aadca425aa10aa98a590bfc9c9297092115e19622495295b09596a22a5aabec9c9315370252c362e831ca2bd2933d2212d94cd4e53e92d25e6ac643eb9497c85f647d4d29b2106da6b84215419a929909f45548f19ac5fecb)
(br 125
(k 8 5 12 0x4ac6313557ca4126d37f8a5998b2cbc9494b4d93894abc2d9a4a59192f04997a94d54189992149e9a49a4449b85971924e2965e49e9a2bcc941c34d1b2749c349aa7224e714594d69834d3cbb96b49d5434849528a591a0ca7907aaa544aa4e28ab192f0b6d593d56535b9692125f2924f4d0d691d1448c97d6cd68314b949239ca555e3f54b2b63e923a2927528c4418fa10ad524f2fad94a8b12651c51ed624cbeb1a6b4c3f52628b2929f2d0d693cbeb61f4b5a169a49c1ed4b3991abe93170d60ea8ba526b918959ac4aa566452b45d1d8e083a3c5d2f698afc84516432f7b8691a6a527b2b11b0d177255eea7c866711)
(br 149
(k 8 5 12 0x11643a22ab2423ce3e88afc9684457f0924f2d6190941cbf7b8bcc1488a1ad312d82a1af725a0db295fc25e75b2123f5111165d0a5bf5a6848ab94b1f96c15e63cce142479afdef490d22e3174454a1a612105357b9094b4853d831e2e47e52f36988490994c7c83a132d21311111249a64b55a5450491ce556869411169379879cb497c25fe116a512752cb446c2455e3f298392d116c324e6993d96bce22dd14b8c8a0aae120c72d2c60ecb)
(k 8 5 12 0x197191065265317252485964c5fb1f21a436227f88546449d270d838ab21a8891155bdda64a5973323225a6aaad8e47e0a1571f8887b3548284d63f2d55b2dfe15e4a62e214424dd9690a8f25a8bca59eab0e5969624b43e94d4b64eaf15ec794b2e0f2312d98a2224f4d8c88349c35a669186b41c66921aa35647090ab358631572991c1c359237f896bfdba246ff41c642b7298392912955c9e0b1f9a8a5a4c49e9a6b0af919112969a830ab9c87f1f25252e5a444d707057a0d0745894ccc7fd9d564cc99aacafadcc62e45c8fa2e7b23eab0d61ac6995eab8ba361af3)))))
(br 72
(br 141
(k 8 5 12 0x1b4929dc404ee1de33210f338c4417cb60ef0d65879a9a809247d9018b89ca331147e1a5f14a3592f25b591916c4063244612770c61960ecb19ac43ecb610a6d252a5328e545d1f838949ec7fcf49ca528fc1c8388fa1b073db252a0eb0139455e4272ca41d6329492483c2449e0e3ecd2653badc988774a8fb20af72a6466521ef2331c1c2466345e0f3111f698b616cc9929ec64a12324aba46630fa91ca60ecf9a8f31a61ae466329b1323e424b6359ec4643bce6baa5869291ee8bcc44048fc64eaa5075404b67b33e42af)
(br 149
(k 6 5 8 0x349171122641c6d9c9218ccb41f5678c842897214ca49898dd1baff28f07658851a4c912d7b8659b47d19c664ab1)
(k 8 5 14 0x434ff04bcbe1b071ee86c8c494f623e7722deed320e252775792386896a0f738b84a69e4265e4e5358fb4c9ca469aa2e5b1098690d16d5f4b3d88f22e2be6a1c61a3b4581b612b135bcc1932dab833e4f359483b98d6248dfecb1164354a29b21394729a65222c6d197236494d06da6b2432c3dbcd0b0910a918f642562e514d0b7a6cc593219e93115f0929648d4b57c5e0e0d349e9a8b15e35d2c329073eb94579965bc8633131259a87b2962232c34cf797c461a0d63b9ed2322219c1e2e2220cb1796a948ba224cf0b0724e40646246af8b88bc8c52996d7393494b052e42a526b0796adc18f5b938c74d60e0cb210ca909dd4a16cf6af9483b8f6af64907444918f6af2222494d2be0234caf659dc9096226a7520265579ae32fb)))
(br 88
(k 8 5 12 0x7d8f38692f436266911334c6410d7b924c677226465c21f6633ba5c4e5138b880c6d1e11789b268a21b191972b11f1311b45cf3a788f959244343dd0f358c97e13231923994729a8bc6cab47c1c499060ff8ba3e832564cdf64adee47d2b8d9de321dc8f0a6124da4e5491b4a48db4d25a3ed0d4067247c7da732329821c8c6d8c96e2e8334a940f66a257234d483a1d213086ecac1b4ee5790b670529b4ee24e6d42c94724647b1561ac6598ca2c4c726d0873691b2f842cd45210a8f0be8755c1e120be850da20b631ee4ae26879188ba22496566da6b4c23e463ec8f14c6d8b83dd1f239aa0cd27d)
(k 8 5 13 0x4ae3688bdc90a2efb19688c1c45c3da431346d4a394cb1f632e372b1968dc1d1a22e898eea51cca43ddba869114bc4bdbabf8993546c1d66b2b2968988d93aae9311779a2695c44cb83c247f95e0f7112be0e41931129388525cb252563da166313222fb5f8cf4d444d7e9aa0c44e6246c88b9457c5e0e4443d96e56955a88bc4423894c1c832dabd1a692921138fa9a6d8b9071f7019a8899c25f908fb0c64252d94c1c47dee12f3d8988f83c341a63f2b23628b2f8991b2f91b2be466791f22657cb60f174692d10acb23e0be63429971b12d23e0e4b636f7236fb0f73b865c6c9383c343ba3e1de5a32cda42812ea297a4b135f8852371f5acac44c8997cd38f91b2365f48c44e96216361b6570796c5c1ee121ee4a4152d45e0e7d88bc4c7084f8bc1d6e52441e371f5a9a52ac9))))
(br 99
(br 68
(br 85
(k 8 5 13 0x88a0e444849c6561473dcb43ca14938b90d0e28525aa2c45f6bf14d8c86b435f646511434adbec466124b622f79187bc8ca190d4c64e332761e64777838791f66b131219f683056d3179cd4f61f48624efb3597e2eaf03bbde124c495d24932162e1dcdd32c215e6838cbfc1d5962723ab5646868525ab238887b963092d2fd7f8b4857a09d45f0939189525c9997c66cb83c7c959fe5243ca92a59d8833547d428a19292526b9dd055e524254d6a58891f1260b184a4d3b52656212938382c6721e6831f16b8fca5ab5d0d52f86aa5652212d511f52613393ca5e470f)
(k 7 5 13 0x4a52dadc5c9592d8bbcc0d3197f91941c58cb8d94d51a65a4b623177d8a492a5b4650d12b12b1fd5cd24ec96cacf71179a94464d69d83c9144465652e2e5b21241e227179a4c21b3b083229ede607791bec7d90d3dbcd4a117ad916f349abc7f87fcec35c1c1ee470d7990d2431743c368b60a739528d55acfb497d8ff0ff9d8af0f32f86bcc3fd0a578af3fcd2fb418fb41c3c8932766b83bfd96b1))
(br 88
(br 131
(k 6 5 10 0x5f3fd2e7910a2be0a7d0f21e61a095c96e20f32586ce60a2342f91c11a457faacd6f31199a87fc9415f0d464f2910f28d359194bbec4266a1e48d828ff10aab0ff3ca34d6cb)
(br 145
(k 8 5 11 0x4ae1ee10773192e484f69129488847c16c2574e51dc23ebb61808770a5478a65b07d29a1e92691961b4fa14f79a361a06d3eaac43b2e3e2343cdfe87a4c65a1c43dac525e68f95c248f848a5dfe1f665a4446a9c799f6276f3a39f4c63dc6924a7d528a490d9dbcd1f19090abd0f23e8796c90ada778090d0cb4b6577929e6aa5a3967301848ab10ecb47c52c943ebec0db053ecf4369252987d12669538f347cac5283ed4b0d12b79c268e18cab4b81b67309126a508f929f60a77a48a72969da0c538af4ae93092ba2bd5701139aebdc29d5efb05fae870c84a54bbfe3279)
(k 7 5 10 0x1f63ec868917dc662eaf069905279b434caf3cc35e72f2329287fa45f697256465257f83bc944ce2e5252597c3486a4a446932b1267f85b3b893434ff358ff223259583c92f3fcdb499dc65e6464579e4579fe770d68d25c3fcf73b87fa1e773ca1df6a5)))
(br 72
(k 7 5 11 0x123196ff246f30679592308cd2dba4251991b2dfe87a4c8792d528a522ed50d6418bf3b32dfe0f752cbc41bfcf608397888cbe46f7038c8d96ff0ee1a5ee426230f43841c7913141e6b0938bfc91886a32dd242869c67608b231c51184c3d26bb02297c7da95e61a63ba9484b54f60633ebcd26af)
(br 60
(br 82
(k 8 5 14 0x1393dc5d2abf202a485dc5d1917d1a43821e5691d260aff1297f8be12f86a557e17c465aaff0229ed2abf969a483895cee1e0459dc3d2e0355bb2b9dc3d0e17e50425ce21ac574acee1eab29283bfdf64bca4c3c7f84ad261eab91886aac8b21de677096c5c32c348bccc8090d9d90d3b8b8c5d0725f0d1de72f35f9174a48cb841de0e828438496923b1c4af2b5dc8dfe1ba16c2295cbf38ce51920ab6d2425c229dce219431ce50e1ff73c3ccc20265a185b9588399438871524b72b2384a676453b82b8a749165254af0707ea1895d24a67755c8e1e9304965ef720e464fa32a4de60d7270be4a521ae90735cecf312a254d7177d815d569520e43d07414b645d2a9391abc6a85052b575ab0f15d87c1e52356324056b9c89caac26e623f52355bfda71f)
(br 70
(k 8 5 14 0x49c3c1094ac7d5625f2b1ca85137257f87106320a9c29dfe579ec86a325f79cc4439f610d95a4e1e1274b3edfedd21e21aaf1571f849492622bdef390973ec3d0d12594a1a419e88fc3c39a5c658ae25c5e7123e21e734b9f496931208d24b91743ce219687478829ba5b3eaec3742d9a4ae0f384bfcf6a7958a743c7fcc484b55362ec928f757a6c2be4a7d15e6583dbcd26a78cc8c7b87b4990912e7d5d847c5f2d894b2e4b3105f4b9f4267257f88ccee1e6b12347cfb8786b1f51f494977f91f21acb2f9c55707)
(k 8 5 12 0x3cc8baec3494e34cf61a42bafc273175f9ede632c0fb3b95c3dba07184cbc349e6ff43c978a09ab3b87aec4be0a7f8349b61f3d0a238a8277918850b7392bc1a475ae87598834ce60abb83a4c0be7787892c7c699ec4e4f6f712b8692b0f62fafe2ef398838a4a7725c45d0f3e94f43c3bc7c87cae12d50be7b1ee4150f7087b0be7714987cae12579182b9cc0f739ae904ab9e615e47311090fd15e62510fd98916821cc8f97cf65b0ce1ecae19c7d289c60eab)))
(k 7 5 9 0x23c3da4c879051ef0f95a0e8d20e24d2d1ca3fd0f9588b83a34932905f9b526111a386d179116ecac3fd270746c24988af2d9171197997c4645f2d8cb17d4e4b488b94658cb479066d5dc8c498932dc1d1a69)))))
(br 114
(br 68
(br 137
(k 8 5 10 0x9dcce221a47d9314a94438a3e1ec8b84dae5e45c9782bc5d2f32a2d5e9329a4248f2132f658979a5098894d06d38a4d09262a6a149d92f25af706942d34f62134710af745c457ec312d9792624c96c6dc24bc61d344be9a30cfee122287959114262e48434a4254e5b4d1f627b094b6d6850caa6abe51d4d4ce2e20f69526771131ac490907435290cb958cb94c26ea38486da487ca42e90d36ac69a3dc8f30c7f896d351f1b1fe1cc8f30d97854287bb84c315e7b0c3aa949958c399c2436ac622ab)
(k 8 5 15 0x2723d87d0f277b68b54ac1c3d87db692a465ee2db4d4ae1f11162d307b2b7338690d879fe2670d3fc42929348695b62286c3ce2c30fa10e4990a58d24c622c2bd2624d8643948938b89318c1ec4298dc25149391d261a21c838c9454b4969c4958390d1071909549c5c618c39d9f4869658bd1672fb21e88822ecb1f10f8f87f459a44362e4253123f6d3191122e949ed165f07b34a559e10b0708518e771f1f63d90d1edc23ec7b8bd6c27317969234461a21e3e8358842542cf2230f21e50a236d0a1b85299da5a436229511150c88c261e1ee428ef317fa0d571b23e245237d88d11aaf15e4ac958b6c6cbe6367aae0ecb))
(br 88
(k 8 5 12 0x4867b132371725a9ca26af12b25a9cc5c429431b3493d4acf21dd2b0ee837b92b2575710a86842c352d524f26389cbc0f643cbe2623f3d4d4215575b8d88fce428e7755c6c9d9c32f0a4a732f7d94f4bcf78d91b25a24e1aa4cbe2687d34f29724a888874282be2efb9c842caca0c6c8fc4411e8797bfc047a1e932f95c4e1201dd0f4997c244bdf7393cc8c8890a2272d4454246c1a51e859c84510a8f10e51e3e4f5431b0878892f25e879ec4e122370d08534cb49e91347cba46d3d42c2411f1b80ce4f307)
(br 60
(br 103
(k 7 5 11 0x10aa08be12a85284af071fe2448587b0c256560af230af2b83b2c1ad2a2283896c4a9424288b0f31890a729505b98a8456e0f2d8b8712545b2524ed438fc3d1632c47a148390a9512b2b85f3da85560c650c244a9cc4f6524291950c3d4f1b)
(k 8 5 13 0x136ff17e385f625f1b385fea102fcb1c265f1325f0f4990910b136190f1dd5638449a469a97045a15968b9258f91f1871b10a10a5fd5d27099788517e47cbf9dc4dee30c8f91f89cbc6195644d3394c94508856183bd5c3689b8b8ee8327a5b4873bd2d6e25484a844392e45e128555c6dff3113626cc60d32b1f52a0d32b10934915422568b9ee8f0ee286122164aff2768685088d3ed264b0f55c8c272952187f4bc59646ff84892c4c7324a1cd25989a486875ae845e131398a557e22eff1fc17e5a4b49dc967210b478cbec4b459663097f8a13f93b8790f1dc9ccee3f1b5b9090857f885879ac8f07b4283da161223e72950671cc4597c4294784bfcf6494670af0f1165fa9a855707))
(br 72
(k 8 5 14 0x35cbcff11384b0c0e3294244665a2264f659d58644431843d866d95c25269711f0973193d12e638fc263623e4d4959538fd048fcf6128cc6e1ecf0f61a66b11983894a4b3189a2d262af232328d232f767abc878850ae26d0b0113d8f80ea5b20cee710879e94f20eca8598c24678cf3867624a778fca48fa7a44426ce71f948731c28b8cc3c4ed2d24837428711a48ba6b732821c61f1f848b3cec33e77258cc1e364347f9368bca48ba1a276e18cc1df6b7)
(br 80
(k 8 5 12 0x70a2c832625f1946599e41c7b70831a270798a3433c4465e877097e4c4ca44c44e0f310ae48c89afc15d0f2f3db850a390cb368cb388310daba9251a03138d1433d6a87cd4ea27acf44c1966d113a2a368d2487b4d48d42c1eb244c10a9ec6e56cf12a1c66a46d2f6593d89c1c2ad0a21c89aece3237085fc4c83a261767520e8d99d1623092127f8711232472f89c450e45c468ff0711983bec809010ee83426622772526a2cb3138c2421e9b5983c6d6e41c29b07526226d0b724d742fe26247178481cc6d5fc4c5fd269a47e4b314987509899d0eb524a4bd3388bdc4f61221e3240496c1c9ec25195bc6d9e69)
(k 7 5 11 0x3d898c4d7e0ffabcc4af07fcc636b72da5423e324660e36907257496788cabc6d17c7b9257fcc424d5f0720e57b3cb607fa6cdabb43a3420f3117ecf07720f398dadc5f96f094a88503699f4f948fb41e7245d0a492262223daec8db3e5683c251a71))))))
(br 74
(br 139
(br 100
(k 8 5 13 0x3ccd5296ff34c3ca6c4c4eb5b9a43485f92c95ce4da931a62ac6992a143ed0f4987f43cd30bf2f8413ca4c5f90f7591b6783fe373125739369a6a633c4d9257fadd1a2dc69a4c5b90c8510d87869489a66d97842a273121eeb262bf256ab6acec48d350bfb1c35e621a898990924713a594b157097592b26c95937232ada71f1562fc5fc962644c47c7f9593611f2b55c8c5bbae12053906374f0ab4863646daa89156cf157237f84f0ef2f29e44a360f2d)
(br 68
(k 8 5 13 0x4bc97d0d13111a78a3c465652e26226a515da7a26b748cb46a90a215c3310858388dc1d5e23eb710a932665790a519888522649afc83a26235d6b708fd2c7fa4caf46883d1e22ab96c2423ea191f5adb66a3551314b8988ddb4ba7eabc3568e98c7eba2ba5d1f641e8e44c84c1ce32d0e2a590784c7c1f71ba3c443694b2445fc4e5a1d7098fb56ab29089c9e225865a215c20f3b1b84799fa24cb6693689694a93aac93a5aaf10d93c46461d60f63f15f77499315586924c89abd1af303ca4dd63aec20a29311375adce32f099afc7b8989324e99aae4711848bf0ee3c9142f95b1132fccd275f96dab49069cb54a488911aaa52d848c1c296aa1ee0f2d1a651dd61d707aac7e5223e4ce0f0916e9120e959faa5888b535434cc62fe5620c5bad48b6308dc1c46bad6e919c41e7315f857528a56a96cd339)
(br 60
(br 156
(k 7 5 11 0x46c55cac8fa4a80bcc528a7434da2bcbf24e13310a54d87f13b55c3c2770f3fa9657230fe1fdf611e69122570ae2456e34d574f3b8634d887a3c3b92d4c526bb95bac48a1a46e562429b0ce21e673491f46cadd6cf11e9d83f8bb2ba957e47c79a3d535591f33c570af9796316cd2b748c1c528fe6791f1267f33e560d24516e0e485275f82099e4517e5b214c67b)
(k 8 5 12 0xa516e1ecb6fd0d65b8b741d4a7114f2fd770feeb7d8bf89de44999e2031b09380cbd4a44dc3211aa1acd52aa71257477587b0a27183c243f90167a4657411ce35583867d74e148d5e3547f8bf3d8bfa3d3d1307b53ce307968699d7471a62434775d3c69a97238fca45f90f959211f64a6ba82d3c999336aaba4957647bb99e33c2ada6959dc356429b758878fa52c94348d51ab095587f43cff529dc928af6aa6e47490f65b90749879cb48f94349c1d1a3fc7fafc5f8a29b4a64a24c18d272f10d849ec3fcf35b9a50b31))
(br 132
(k 7 5 11 0xaf0b638a4c446c617e9338c1c46eaa46d6a2ec2ecef1b0bf3d85f974da933491f21e52de72b0ae8886d2ed26779192947c24cd28f9dc79cadd611ba1adc0feb78d95607f5b9571ba1bfc0febf4981aa3d5355cac5d836d565a296559c5d61472fbfe362dcbf1265fb19ee0ea104dbcd130bb3b95f1b0ee89bac26b4b3d838a2c7b2dc1d6e91)
(k 8 5 13 0x774994746cf65d0ba411aa938aaa5e6adce37311aa0eefb41e5a33c83a96460e2a51aa5d9ee729124648d761b4b71aa939eccf5f843dd6b7246930b55b9c4ee24ebf266f333c898cf1dd5f237089897417e5d2d9b4809d64d5110f72d83adc17f3138b3c99907969112ec989c42da6c2388d92da5d94b7075b87167a46b224c3d96c87898dce363ed0796d3c5d95f2308f5f90f919075b9b483907035219dc5b5bad452eaa2bd49ba83bd24e233e220bf92aba5b36b84528b73885b4d94f46ccf0ae46d6e5b83a465217688a0c3d93615c22d942eecab78396c678fb24c4a48f8396cda33ca7126af91b867269)))))
(br 149
(br 103
(k 8 5 12 0xe3310da412447b911969d61ed6a41c87bdc7bb2c65a1e295119c8cb948ff4bc6d56890ae4b850ca47b10b3155822ce49982bc7e3729838cb1ee28636ab1d67985720eab65ce60a2143cc55b2ce215c7b42d64558a0aac823ad4b39868855248d923ba9236aca43ad2642ce61e790839ee7218c2bad431aad964bc99c34968791ad57070830f498559ec3d87b92c1c92c3d0ac916a434226530f758ff43cb58d92910d43e727925a4350f75afc52cceb521e4e4f22530f5f82531fa5c6d6b632282526599d123dad422e1e79afce247c48d259694b8da1a46dfe87a9c929ee4b4792290f75afd9269)
(br 85
(br 100
(k 7 5 11 0xc67905749afc3a831a5c4495cf20932151f0738d045fa1e1e612d508792543e0e792b9314582d9e43cb551e43c2fcf386cc487c8c8488f98c573c90fa9c1cee44c96c7c369dcf64120e4b52e3d84bb55498791343c2152d35627310f61ec929ee5796c1d7e73)
(br 68
(k 7 5 9 0xaec1cab9237bc2424cd5989cc2d8ae1f9233554930a949d8ea47d0927a3ac6c662131b236f73dbfc84939228a550e3648c9323e44636410f791a9682094d764709252a56ac3c4b60e4b44b6368d7f85b1ff2d08fa22bcc8e1ed584a5c8392925b05252750f30d7985b0e61cc9ed52be42852c3d26570f7a088795d264b898e110b0906152cb622bf)
(k 8 5 12 0x11a889411de470f1fe8386d9889e90a94c1c4a51b83c3c3fdba11e0e1b51e8d1075f822bcc8dbfc8886d94c7c827b84a8484a2612e623cd4f91891a732d09384a360e4347987bbce273125a4a6a6104f6297534e4af075f93b0e665bf4a492379c948d8cb988cb23725838cc131a499de624e128d1075092e7b7f9392732907721673232467e8e1838e129452c167242cec42a12235394264648c7752d261e504932734921223428a134138c1c41c6dbe83d9cdfa9ccc44c441262518393b43cfd5293105e4121a9194443e46a5a0887c8daa7728e7f87d9da1e424ff43e920ea73296629706d2587b9ec5148c848512fe0f31209235295e3e79)))
(br 73
(k 8 5 11 0x86923849f648e272f1273c90d64c7c21242cbc3e92f849b44e4f2eb91c3c338ae2d92f0aecb3c913384f60f2f3919ba25e793761eff0413387f99c24aff339b4d21dc97bac7f9ee122128f1f72f08399c8684bfc348fa1f51e1ab2915db690d9dce5ba1a4710699cd26130f3caec798572143ce273134897c4c94bcc7992f3f6266d25a15cda0928b94863296f31e66d84c1d4242497c4c3ce1215734bce5b0764879c241fca4849f75d0b679cb41a4ae6d1139883ce123f22731b5a151225f1325f0f12f878ff1fa70a730fbba94899137f92f0d59c92997aee1edd0f35061a4348921e50612969c4fd12f5d87179ce6bb071579789dc4e0e41d2f2edfe1a56b1fa4579cc4f2bf)
(k 8 5 13 0xcb47c36a3644d1b6acc417783cb626bf0f24252e424da4b4d504d95cdb4b2531b989091e5ba42576212c95aa347d8339a57621efb12934aecaea50f73fc259b51f9191f3dc4c4a0c1e3e1ee7389cb57e38445a46c90ff34834c7d92b54684b492890b69286989897ce61a7952bcc5a8ff0d279019e5b114491f2aef308a693cafd4a4447ba12bf25a4b5ee53a36246f384bfdaa1e6852127f242ff21234c7c3cc34a9f237f8ff0f791bce3ea711f8383492c84a5c3c91384d5e5e24a6942426bdc848433dcd247c494b634cb4f24579afd927b))))
(br 144
(br 100
(k 7 5 10 0x1234944be862146e24a413cc042ada6658d32ae3e2367b0cb46e62ab86bdc4bc4dc8e1afb0d348e0a494558eb1f0cb7dc8c558539e6a648ce12bcc636ff11b10afb708428858d9d6b748c3c9288daac8dbfc42b566224d3120850d6e3fcf6854488510ad51c298c957f13)
(br 68
(k 8 5 13 0x579432dc88b3e3f1b2daff1263fd6e2942f9e556fb1d63acff5290f0c6fb262eb1b56e17d3149cbc3ad5e07f2626b0d6eb57b3d4a2870f0d64ed5f130c67f94330635d5e5efb1053bbad6e0eb1b32c5d4e489bf48688dc35ee3ad3947e1e89d4d560d6a50d698cbc21f2f0eb8fb3cc63f4b67949914658938982961ea1aac47d4aeb3b9132cae1272a50a591887a3689adc93a264461eaba9db49e226558f246c91bed1342b8446df6899138fae24e6461572330a968247c3c9d445836c6cee1dd06b748846e62b7246932367ea95fe5714a19f1b23e91c455648c2ace13bc6c3b8ab69c7dfe4a505435d627aff2462948524e5f0d2460c652d5e5f117d87e8f751e22bf06324d6e2d5571f10a7ebfe267b)
(k 8 5 16 0x932dc36afc2e90420d6e214f61d452cb46796f3d16e7794a447f82fcc63bbfd4a085988b6aef39054d398fd7652dd87c6c25b2f4ecee4be962531bbb817cc72f6ebec6e831a157f1315e21eaf2889b21516245053b8850af4da44c6eb5b87ec4cff1d70f1aa879239c904758fb1bb0f5d9dc9890f9789abf4987f98c7f84187cf487afc2fc57c8d137586ad761e1ddff4b08248c2d934a2851ee28e504ae771eebf17e15cef77528fd4e47fd64b2ab25198857eca6acec25c5f3dd1dd71f55886cf4869fecb21a4364626d0d878a12445fa628b8fbac398cb1ff1f48cc6083299e8579d4a510a7b4dc6d9e79)))
(br 151
(k 8 5 12 0xb71e69e8a592837626b7429419c9e47b8bf226b7428b73b8f32131349a243c8bb384a4a4a9cbcd4a05124a247d912910c6ba877282af2b9e56e0d25d909504ee3cd27424a0ce70679498929419c9e4294cf5f95d49a26f245112538af49426c8b8fce48889cc7cd27b5284e63e52857c3c518da244284bc6e72237591e739459e59e1762f1ba44e62bf24a9c8f70711343d168949d8c4292716e2ecf33916e16f4149c260e2144894987c4c386929c8858dbec3d80d4ce695bad51224c56e3622c2f9e4708e16ec6df6b73b9c444cf7988f38391b6791329cbf24a4d16a4f19e8b8f9071167b9ecf33b8f76588f07e35dd479a475d17e2264e5e731348f319707146127908b5f889d7c5fbce12699b526c9)
(br 145
(k 6 5 8 0xaf4f1ec32c3ca6d4ecf1331e7093c91f16a9b1e67764c0443e3610b31424f224b49528f305793e368967bac16cd229d9234caf448f32253d0af10b4184c1cf293)
(br 103
(k 7 5 10 0x4cc24b39a083caae67071578f857cbfaec7e66f3026d759c9e64e0d33927a1ee72798fbac43c1ec9dc3cd31f1562adeecb64841d0b4106b4d88b8394e1a4a736ce432e7242cf4f25053b2bc970c628379429444e47534bad131b)
(br 121
(k 7 5 9 0x1562ae968528232513a583c8d2a517e1e56f0799c9414a91578ab9e857bad120ee8f2bdee214295131106988a3c3c8469e5d61a49c9e49c9dd4a3aca544abe9f1b14a4f4f24f5126493d2945bd2483b26661b453e6a11679a39ecac8b74882dd23073cd06731f)
(k 8 5 12 0xcb10fa983bcc447c1ce2c908dc24a53b9270cf1b17f13988852762168f250ae10aafa3c6dd64247b0679c90a3248592d060e139529dc8d92507b20ce68eeb14a2367ba39390be65d04e3078f9e410b1b87893c4d7e24f3910a5175a2446913889134cc41cf31fa08c91d689a2487a3e43d07a09e6a62822fd9325112878579accb8388975c9c9c89ec1c83ce4f241d931f9da4c277650f2192712774783c95f621e7908b44855a150517e4e61f3b3cc9dd6324429d67912744c462643c55d044f6271f08957864aae3e2aea790fbcabcac8c920e7955c7e824f62353222a7841a444f5d6839e4895793d27b078fd1c9ca6207fa789b8fd660e53cab2730f75cee36b7))))))))
(br 69
(br 139
(br 68
(k 8 5 13 0x4850d20f5b3cc2d8f31f75b32834bed7e9311b3b91f34cfa0ba79262d32b96d6aaac75935297398f90598a42868cf4268608eeb50c14a7fa3bee924b49aa1329126fbad9ec43d1f17d5610987bad2633c2e90ab721e7d8fb5fa4e5e21ecf1f6bf21e5f8b510f5abac968a6fb0f85332adcd217c1dc9eb71d6cf0ab3b8bf498e186c24f67115e15d9e5c434b3d4a56c15f4d94bcc349220d6afadbed6e41494c24a520a3ce3e43e1b6d55a0c8f8263275f97d2620cab0d693578a52dc5792b5fa4e5e07e9acca9315e174be698da0eaafa9aacae43479cc4a502d21509328424ca5f5fa4c0c6bf99a5a2fe622465e2fc6729a7fa9adcd20fe1957e4c50ab70fa4c6661e48547aadaa34d1f082a4e4ebf1295f8570395297d5e6514a142456a9fcf713)
(br 82
(k 6 5 10 0x4651187894c6ccf419290653b88f9a4cf41ce432865948658cc8441a3246441ce4d30d57a4420e9a33cb6405195247f3b82fce48323e775591309335c1c318f649bcc8988375c7d5e79)
(br 72
(k 7 5 9 0x799a68d97c508496730f49bac8888f9273975b3c8da2221a8ccee1e44507232eb67adc236321d7353484a5258dc1dc24c4a5c1c67a621ad4b83c6c4661e41bac759433d8eb41e5efb9c85724c4991b070693b83cd3526eb1ee1aaf)
(k 8 5 12 0x678cf21cda4c4879a9a42929b34b2416cbe1b4af8386b0be5b6783d99f0719ea738810642abcca5f10f9d91f5a892a6d5eeb21a92a7624b0f75b3d9246429cf629cbef323229c3fa4cda4649b86bac9480e33986a330f75b3c3f85b0becf5589b57c1cf28d0f334d562fd263551910949afc8d82eaacee2ae12f32f88711921a3eab21e43d4e9375889a1c5faac1a43fcad7e93838f3384b513c1191d975563ac9f1f1c25a9fc83898975aa18498a423ccfb232399a97556af098c9c8faac34a62d58987f51df6bf3d895c24386528d252425259a9295a94b4692905f3dc2557070d22d494c95198788c9072f84bad9ea1))))
(br 134
(br 68
(k 7 5 11 0x44c4ee36eb27633e568dbdc51d5e33cdd46e7707090d05d62dc44e8e67bae36156eb83c7c8f8fb49831bee922dc5a9a47da4ce233d0616f1f2bc99a4e272f0714e5d61066915e318692fe76fb13b1a4e2eb10a4ec38cbc5fd34d3135b8774144ee361dc9dc6e3eeb5591319e3d226bf0be85618fb0697da94329563ac2e9dcf271186dd2769394118d052b67197c4d270f)
(br 60
(k 8 5 12 0xa7119798b74dabc2bdd626e0a46c6ebac6e87149c1e770f14e0be5b9c60e2add71f20e26c9dc3d1f7585715e5b79901038c7e824f6770f2ae36cf08ca9cbe2de0e21d1f3cc29d5f0f67cbc8f90f4981ed92f31d635a4d5e236a3bac4ed0575c3d1f5ba446795e2be5e15f2f083cc52f578ec97a4eba4eca0d261e9288dbcc4188dd755e678ae9a61e57480c3e822be5f3b24e878d397d2420dd6406821e6af97c7e72a5)
(k 7 5 11 0x24c7999e11b6796d5e6912510ef70caf32f83297ce213b15e6387c6c4048fa575f2d906f367b2423441a950f11a20d4a41e232f11e87a22c312620d4a1e683468c332c2ddd6a73ac645b92624d964be3f09248579d444d2621d96478931ed5f31649111136597c61a3c3ad134999228f1b2967d8833ee3689cbebaaf139ae8b783838d05d71f03d1d70549852c7c839d73b5b88ca0f3b61c3cd291)))
(br 135
(k 8 5 12 0xd503cabaaf49892a4c1d6baaf5ba44122d54996edd20a15e0d67949ce52238457897a9d0e15ee13aa4636cf15e376360e2911bb193aca08ea1bb3b948c6fb13ba190b135b83ae8b394144ac9dd05c244cfb1b558911ba575048ccbc17cba7089795cd6fb08b1349a2423f019488dd3441cbe323ac46cca375d6374eeb71133a85f3eaac9ca266ea4d121258dd044060a46d1f43925559dc8c8d56e9138f9192331f5582fa331b67abc828465ab3b6ea4cf2a50be28442ade26252a12443fa3289139a4a322460279678a11264889395a24508b79d9e5ba224222dd448573ca4d4ac3)
(k 8 5 14 0x14e6b0914c65f1f1062cb3b07b8fd1d571b24e8f92728f1f4889d8911564932464d968f1f28f273d8bf97c04495569793514e9aa4ccb2b24da864f050c319669d0e5e244619e64a14a870a58daae3e0fe8723e5faac65b3e561568988bdc2365faadee123590f6e1112888912246308544c45266b14a29457c656e285012955b3dc6e5efb1314995661943406a61aa4c57e1135d57aac089b48eb772157ec37b9411319e91353044ad6a6b716e225fa4a444a963656464dde633b8f8578af7b895a8475a24ae285aaab17e224632d55eb710a698cb3f8f7374279d57ec313d3240fa5b2d556894063e157111567ba145bad47b8473dd56a15f8465423f43ec6d12ab579ee8f13))))
(br 68
(br 110
(k 7 5 13 0x30c7baac99a5693bec3dd5630e567591f8d8f23dd1b4454b5308da95d63ec8f91f8dbac7f4701ed7f57958f72ae878f8eb23c3ad0f1f8d8c31b4e6f32124287929ef31fa1e50450556f3758446af1f43d27230c63eca9bacf2282eb8d8bf7b87bc854908a52ce6ba1275316a498918dac61f3b10930c958bf9dbccd646cf7139588e15b9e419e762be8aa57d8673dc30a94f72f)
(k 8 5 12 0x3cc43ceca59ec47de6ab079a991747de6eb29a798d3318f21e54afb0872967b1e6ab05d3cbaca9a12759334462f1bb984396c2831fae91b87aac428b721cba22baca76d22e3cc938f8c3236979791b22eb52369c8eb909931f15646d6b0f3185d2dc2eaacf24454b5b0690cec95a87946d6e3ac47a4e125051b3dc14aaba0bae3e21233b0c3c9392faac799d6b73988d91b11ba09e5d6b714a2dc84ad6821047bc148fc6cae237417daae1e711623d95615c7dadc4263646d0f42682ab0ba873c87b9441a8710ae7922d754a83))
(br 72
(k 8 5 13 0x92bcc9791f48eba7b2723ce9a3ccf2a52125284521f0949aec4393320f3b7b9a610e3754712e7b7bcbc7bc3c9785b8babdf607bcee668f117a390191abc339191e6ae283578487b0f74b57973232837bcbc64a6616d070b6dd9cc7de60f34d4e5090799c917918a53746e95cb606952ce418dbb19a6bcc14a8334a127b20e91a12494f2878dac484845d5f4b26de6087c1e76792bdf61a445d5e40505879e5d625e5b61e0d35b888419e43484d3cce441c255e4e4928e299c1e3e458dadc374cb8d91b79911494cb7b86e865659e71b4249e09b8dcec69bcd1ec3)
(k 7 5 11 0x18612f1f9ee9a47879c8c3ce465b8491f17c70d349304399633071e629b1b29b2b70b74a49c232c87d040d68579d261225f49a2c8cf2b1106a691951497c040d2f3498844b8933f8f31e65f2de3e4bc97bce92710b1114daa0c943192e3acf32fc6e8a09c4a70f4982373b879078f8d48f85ce77597bcbc116761c60e47dd74143ce4f2a5)))))))))
(br 99
(br 121
(br 82
(br 136
(k 8 5 12 0xbf2c43f46d17e9f40837a3d227b06b488714688d47891292b149956434951197ba051648cbf0958ce81828815fca429d6d4086d86816e56b111e38afe9216c339561c4b72b0e3070e2bf4ace4f6490913885fcad1e149478eeb109b9fc6758ced2624453a549692643549578935fcec2044a96d625fcacf612b2d4647ba05166913b256234b19d9fcb623cd61ad2624e7f0aa810b69512b83256067bbdd6763493b57afc91bdcf65583da551689)
(br 140
(k 7 5 10 0x2249b87d4de56ae9e42ad0e4589f589b4478911b4f60be794590d2c48b9d9a42451e458338d66d40489112354f349559dc4483fbed622244499cf24bc9194b97a9e1a09f534f622f6353693013f45582269aae94f4b3dbed02af0874889102dbfe9269589124dc808ff91d243591a14e6d0d61ae0349939ec29d1a3b99cf293)
(k 8 5 11 0x16c277493fa4c1e5260ee499e55671065499255784c55e819493f2772b27e95ca42c4af298ef493495d4ac4993f95ce424ca7493c9eca1895498af5593b099d3d56959489ca4c7faae562452307b578b149cec48d562acee1ed5e48d3b2773f499e47d89320a7b126bf9dca64b071074688d41d120fe895f81ed279cbed6206b7da9c4888f36853bec539d52a7b09f7da2cd2052e727b5f9e49293980c9c495625252924ab17fa352656c40c9449a545f902fd02fd027b22cd22ac8b123539ecf3010ab4a8a712540ac4bf3dbed5f1725e1943f86736a341c51a914992b257390fe1de461ec9dcae72b134897abc3b8719dcac0933dc957e48cef490b19d8a5962af8b87711a58c143d9633b9586b22c19d1a9f95b9dcae5f393c9690f6558fca5a5e52d2f91d242f89338d15130d)))
(br 88
(br 68
(k 8 5 11 0x13d2551715648d96246cb36865ce41ae73174a8a4a4c4f526b3a5491b2e570915e27c8f0dad565838509a4a0ece2ac659225788f42a7cbe1497fa4e771913b9392227ecb0cb22a560e4cc9525b8115e1073d4aa45f64fc4fa7749042afc84a6e1553b439ec84aae7e9502d87f3da7e7e4248147b2e57111221ee7b428a4924a5cecb3a77114992f3ad0922242d049796b492220f6879d843ced1797ce52a26f1915615e7b2ae8f232f92f5149ea5f3f088ccc8d8b94b4ee5e6b25e1e4855593f57d1d070d)
(br 140
(k 8 5 12 0x40d545f911aa870c34f29309dce61a202551f5028f05aabc9a1fcaf3c8834351e910934ec49d25fe27c84b2c49cecc61fecb4247d1093da9c9c90e3da449d8a606e7b5785d0f73d102837fa4cf22227b222869c224c9184b2c86ced1f2312624d560f6ab4ec24c7948a064a24448a7c4992f35c359707109538659e41fc83cf69aaf488969fc868838b846c24a79ee46a74781e65eaf10d3ca3c84907a69076ad4483ced26eb)
(br 132
(k 7 5 11 0x4e4254499b673270876592d498d54b69e036d7526cb126ab3bc8c498770eea2976470d2729689f22e930bf49d8cda24d238685f1567725a732026b0e6235263dd8d2b070488cd965141e44fa459707087658478f2254fe4949bac9e92325ecb869eef24e49b91a234db110255567708f4a9ecb623c3e91f519b888d450f2312691bae932b)
(br 60
(k 6 5 7 0x23c47ce44f4f691097de5961222bd265992c1c4992224eaf2f8fb41e5a24455927070937fd264b1714e708959ed1e4ac4955f394892b0ee36ce4e12569c923a49a5270d)
(br 52
(k 7 5 10 0x8513765cf6570d21a19e5626f0d06b21a54a39b67e32c8512abf83c441deba11f3d95a0e07b7dabc83cb62e2043686d3d89196e7a4fcb29588888c5c6589da1d2a0f675a1c912696147cae1b39093cfc3d83ee7ebf42c352d8b92724e9582dcad2628e586762fc67accacf73f888774fc0faaf29911958873ba4c82829a8316cbe53b6a7c4387594c9ca232b2da3e4749)
(k 8 5 11 0x1dc92836c94f67d28a2bc9591c343d91a256939293f3ee5b1706d4a816d267b254ab1109392907126eb8b8a727e4607b2060eaf0938bafc9a1b486baed620d2517c14cee418773da44889115f88320e7357a54246221ec9292583a22815792b06b48c443688132c1d969f07b46843676eb11a4366e7b488430fb512228392b86cec2767b82c94da939f84b62e27b3f13da3a0e418890d21b0142d649db846587f27c938391713f23e570d7589325480a3d4d05f1ad3e4451f373da449339))))))
(br 85
(br 68
(k 7 5 10 0x1fe790af4b52b2925a1c43cabc773a9354e64f0913e4b5fe8381d65a852bc935fc5c5787946835a7c4991449a1d064f47fa4c91933a99ef7d65c642bcba115062147b11757a348ba4cf212aeb24c29251a5c5c38cae7f0d24650495b867e4cc4b69f2325a4ac1c959074acb60bf2d3589f43cfe7a1ec103074a9073d9cc4fada25b453aa157e11996ccc9fc8def11)
(k 8 5 12 0x4967e8692524b298390d27e8b84a5457417e7f3983907a5911223077ba345aa2e27c9589f5167e7b888369f4a9a4707256838af5fc5c17f2b70c444151a20ee1a988bbaed61f488b867e599c865c1c4fc4445cceaf13e32e0e13e558891720e9f5792414183a555e2548ba7e22b509fc1e220672be0e889252a2927d4c60a8d9488ba7c1237f935ee8d8ca040f65f9f832cf72b8690d4c47b21b2b0be24c851ee62bf8b832e9ea713f17e1b41212d50de7da564367a7b91891b54ff0de7b07b759411ec70a067248c7b9ef1e5b2b212721a4c37b2c8a50432eab29564a271838758735060e424eb41cee4652528e513eabc24ce23d8fa14e5d6932b84a2e2873d425050e68299e0e246f72626b2463593e32ff07d6595b5788b0eeff2597d1a79))
(k 8 5 13 0x46422d1940d249e8814ad074584a8d6fb2ee0ca43b7838a06920d2359252b2b3dc447b85b21a1fe0ecb22d2a41c8ba043da123dc3dcc67f0de8b1257b9ee0e916a865a541edee4aa448b8f79188b839191f4f68122e0decb196174b6834a845cbdee894f89290782a041ec9a1ec76213072290524aeb3e9e40f2146c7418392f41c97a0e8175a5412f75a0cf29108a4bd7e21a453c9090552e9d61748ba0c1c52e2f0d4aa2526af11a32c9391820a54f643465c8c4692a7b3890910a24f09465969f10935a4c7b88b214cb4f97c499f665c8c15f0549bad221b4488d2930d3959313f65f1725632cfb4ae471129a9b87ecc65e196ff7bc650248c869094e6467b2564a8cb139659bc92bfc57bac92a123ad2386a567a4ac4365f1920a7b0da46434a1a436326d65884c14f72301fa3e5615f4b42632eb46a4cf2a7))))
(br 101
(br 88
(br 131
(k 8 5 14 0xfe4343fd34f64ac8c31925398959cd23bc9234aaac9289c889b198e461bc7c8ab9fd36669f03acf33908d33cfe761b4799181e5fe37cec378e64143c8494894696771119f92324896bfc55cfe7648df28902aa0a1cd567722289959414e4a0d5c154913cd2e464e43f87f2047d9c8914950da59e52d048c65fe3acff3f9d916f2114232ff33a34495fe1f32f1f2ff3e9e41b4449e5fe0fa634fc8c49482c8c92cadfe0f305979231ad05229bec64bc3fcec8cbe433151318ff232ac338914465a24499be4aa6f119b99232321ae1a7ccbcde03b14697233f9e69a93)
(k 8 5 12 0x29aaf143a6a9c39a1c828d32267622444a36664fc8995aac438f90db3b49835a020fb3982a4e4e424a3a76a6c34848893c9bc8690521e129508d23e0a29b053da9c1fe3e1fc369235d8687f1371febf5384847a5e4982a4e46eb1221233b90841cfca3a7e4e1dc919189694da9a7c46855cfd3f3315e4f4a695e8948c8e2224e9f15624f3f4fd641bca7919270c7234fa4632fb0a19c21567311a939587086b1e88d3d88510a3d44a4e77199f84f89f9050b197c88cd8c8c9190f6910de465053b9b527570a71fe0a10e9f84dac9e8599283da9c42a4a9370895356133f07092b3bc244acee92c14a895192aba24ae19ec65264248ca148ca0b25539e646ff))
(br 85
(k 8 5 13 0x12b4244a5094ac1c247298288d8c9430b6d3e42a0ccd197d87c8ce8d08d5a8af2d67305127989232476738925414b22da710cf3125216e4a599ca560e5148888fcce0f39038cc63e88be446c65ee8109dc7cf69f95927e919ddf61239e93d849edfe24e9305537a4f230de5b12723f53033c7e973b4986f9983fece43919c60e12b9d92582c7c48d5e8cbec16d331f87348d5e1f49992cbf071a617c968fb499194b297238386b4c49192353c7e32ff469e44cd2e4ee4207b43a434588821e828ca570927e8c93b8fc45ee17c9dc6447d2723049c66a69991f14b9da3f534cc4b9262bd37233ccf4378739994b1bd264b47923e9391a544ac634686f99bde0e08f9e65b231ef092469d91a4248d52e863f48749c65fe89)
(k 7 5 14 0x15d416460fb919197fa05aa0693c9bc3ccfd1f0a59be3252e3e4a836c1429a6d98925535ba4267a4651a7995836a548c919a58216971946836a45059e9e646ff49a9c52e46052cf6912560f236aabc82905919211b44ab4c4ac8df62546306f4aca49b9290fe9591bed5e9f)))
(br 85
(br 131
(br 56
(k 7 5 12 0x214f70f7889cc15d0aeb1d65f92d47c7dc452b430f21bc92ada585135311646936222347fa5453cdef73b9254ecf9564acbad0b330734e52a1fe8d0ee296ff468bf9ccccf2254939bdd69311f17d1a1553b2a71f23e3e5fe77272449bd26444575533c888c3e729311f3cd2d2a1267927c49898a3421a564e6a6953cca60a05e4a9cc1411f9cc953c889529dc4a89521244b54ef0f12a6f12d31a7def23)
(k 8 5 13 0x3ba4c39a54499414aa04809ee232933de465b42f8d65b46873253230431cd0991d047589eca6465b4a8759cc6d06d919e43591948cda97246955889196c588b191db45f88f9354b4db237bb7413d3cc8d264a44b6525289eca4f3232da5512d5112589ee2bdd62bc57bac8a0456ea24449e4b10b695a193922223f3921a544d92a0632964aaf272a2c7cfaf712eb1052c7c52abdba1292d9cd2a8906fa784a96e3e2255e79919ec1ae4a162937584488987a4c878894fbde4613e4664648e02b11ee91a269a101a09e4103358fd0c9c89b25431a25ee1fe77224953cc8cb685))
(br 106
(k 8 5 10 0x4ae770f27e52a1e46487a5cf942bec215f620cfd1197ec862e0b69584bac8ba1e26d2b8484ad270f21f213dd4a404a1c3c9687b8fc252b23036a14ac8b2959f9191193c9552e4644663f097591901dcf73f84a548b901a48fb8c89521e93849f443d267991ac427c4d89b39a363e1d4ee2769fd24b5cf6224450914b2a8f729dac7b9434acae1e07b3cc7c4ee3e8bbf449a3f097588343c4ecbf8ba1e851f25288720c4cc9fbde9271a2c45f689)
(k 8 5 13 0x2c48f8b14968a4848d70d0c27c8cbe489998891c2814652d91bdc2991a7c82aa5cacbe56218c96dac1ce924847c93d4341d1512fb13f1029e93d1d67f1f91895256411f24a9541ad7e9e86f2bc6b27ea7909ee810dd578dd959231ee8b5287bd2457c5e8a897d9ec5291f4f495a7afb3d93e4e4b52621dce222ca50ee8f9fe953d857bed3e4994875cc41acf6a58c8d307175c85f21f63f214989d66721f410eb8f91747e727b10e3ad26204ce232093a5c662e3e4939ee3eeb057a195efb9ca94f24641ee7620e4e5fc7b11f3dc662eeb24250e7e2570f3b8951069f42883445173dbed12fd)))
(br 117
(k 8 5 11 0x3dabc48d5e8104ee6ed38f91f438af03da255ed38bbf40afa9afcc60de8298e2f072461fb2d8b87b839090f990c5d4e0914d879246421fa811f28d41c5c26cf2256132357b54255172034d3d848d2f1922f072462a72311930a0e2f096aac46a82555f11b173fc1cf2255053548296511e817ec5d4e4148c92f9e9e4464f2d510627a9dc665e25f096ac7c4651a465024644648192d4dfb1712a0de95ad9731254367a6f35837d4c2560a20b71a5a362e092d4ca6495196ad2e5f075789bc8c57885379393e8454788f926020da06b9cc5cdf634ac1d6293)
(br 105
(k 7 5 12 0xa507b5892f48d3b17e7b52853c5c4b41b48958cac3e4895897f17b5a7c4b47bd4d3e051471449fd7ea5272448af5287f4fac62e7b7dc4445d1210f1110e2554e12a692bcce4444dd12af3dc5d4a1318f9e5fefd)
(k 8 5 13 0x25c07b7bc8e221fe730953de23236aa9c8b84be2e1c61a434ee7910d3c9fa12926f193ccedab0f0d546bfd263fc5645fa5e5962f393ca4c2fcc64b5fe10717e83a04c717889194bc2333b3cc3c43d213cbfd26d5998970a5c3c4961f390a5c3eda773ca4c8c8953dc24c95469e60e7b07f90d2a09b92c45ee222f712b294884d9a477080d36a63fd2f8389d8fe1e933cb5646a51ee4a90a22e8522f114884388731c5c3fe0e7123250e2e3de461e48ba1c494f24648996bfd3645d16d50815f9113fcb1afcc6919ed4a14f1727e06b48c5d5e7b23210f114888bcb51953b556218c45e7e45cf720ed6225fa2c5aa531628c8b11632d16319429270a72bd07177e814e558ba0c448c6a68a794a5612157a0e2f530b15389b7bc8e227b1ee2bc91928af0a59196d2a1175a95f5345c1d3efb))))))
(br 79
(br 105
(br 101
(br 88
(k 8 5 14 0x47d4540bcc3e43e9ed024845b44c4c5090d44cf62274510e3d12b0d15986bcc8c8f3369134a9ec1ec799265a899f84e67e88cac8690d99becff2427fc4dba0baff21a7fa72284553d9136d2221261b4508298d0d7991189c264621c8cbec92bfc929122b20ca533ed7d254383e9569b137c9fc24c92b743e9edf61ee261b4a7c04a38894966e1ed4f97bec3e9121ed19928226db214369b133180a72f994a63dc44808a644d0d3dc950e4e4928b67b10246497a3f396e99484a326d0fe3b91936881224ac9b622226132b79a449188ccfc9fa1dfe0f631c65f648e56525192323cd027b0f38ca372386851e32fb232ff0a7a2919acc4df285)
(k 8 5 12 0x41431925989257cc4c25efb438f91b626a11f61bd020c929a051a10920c4c952227db745662644df6f9509fc21c6f4a81fa5f8ca1287032d65f21f27f0f94396ceb1350a1486863848fb425ba46d231233ecb63cc7dcfcc66d0634be1a18e224452f7db750e535192332325e3185b10f4d101a398e6247e466d89a443e8958f93141456e0b1f44837cac8d06a8f91f3ea262643486bcc8fa36ff1fa4253f799fe871317c931409923250913373be6561ec15e62f98c9333942e9f5131342aac233238492323e898291f12a8186937236954bdf6484318f72f0de4886f212914a9091472d9315b4fe4c6b2f950cf448a462145da3c6482859414f63e47cc85562472196a2626af))
(br 121
(br 149
(k 7 5 11 0x139225250dd50a2c448f75084254288a9d228f0a112a932acbf94894a8455c8e12142ab6e905448f714e29ca6498ac5b1262d9fd4a711623f458c469208798a9e322ac514e3318489cc345397f11465ba12aab222b1111559651285)
(k 8 5 12 0x2fd1b25e8da464de631910a2545d216470907b579058f9058d85f9b442cc6328111b5088f428424fb0557a44414855590902d97e3f0557a244fe3e1ec9b918ab15f3f2c87b11f3f95e5fa96721fcbf8c89fc8c8fc6c408f6490ef4524a24aa504949a54f67f14597a3624c639188da66699fa156247c4d887988af9ac6c2963688858cfc46e5ea58fce45789b2bca0ac6470914e3ed0e294536468558c652247c215622332f1371f57a4d130d1422249cc94fe2044a942dd11fa28fd978fd4aa255e22c952acbf388dd2842dac48b07723e5f0fb2d8938cc95629103b0a59bd44a1050d4c7e28450cfcb325589fcf617f311622fe626d1065fb742555e0fb3f9ec8dc8d6263122408bf44bf4588b11dc2cafe922c458a4425502fd9c886ce4126fb4dcab4925f3117e4e6365944cfd0b17))
(br 126
(k 8 5 11 0x24a9590a531ec828f71f25625c4dc94a9c7e5223e91ac894a552198c6c50a0a22ea15f8774cc2562e8555bfc5fa5e8c8a78d92f14f1b26e979ee422bc25f21579eca390a2448ca154e093909ed5f3f10e194fe2fcf6a58bbec3d83fa845f95f478c9922ac5388545cbc48a9453442cfd7e0da48d3457a96327b8b86489188a9c1f50aab12f8ccc48c956971161be32a5958872bc9512f95885558af10aab1d852c641fe9242cae2e2968b5fa85f223e7b25c851474142c9f7173dabc8f9175092e28f1f57825b172a8fb7742aad1313)
(br 71
(k 6 5 9 0x82bdc55a66ff0859587ca154246445a9d23130ab157237b8dd156891ca2adf2225baa108b5388910244b9d56851054588b53a462711111828b792a82b9d4e5649544c44e126485b44aad0b1b)
(br 66
(br 141
(k 7 5 10 0x534ad8c92b22869f6ba698c465112bc44632a7a69592245793788a462f3f12a45c92a333f58bfc0be91539172252a4e425eb319225624644489ac950eb17fb9c84889a6843c654e42496a255625f4d25f3d2261a224a3c24a6cbe5713)
(k 8 5 11 0x246a708955c8bbe656b117e0ab589f44652555ccdf2f725a9587f3a87cac4bf8b8b691736899a461a2667d7cac4c625ea70f67d2fc17e710b131a1e5f5f25a95933298f74d0a7978ac9b49ba4a915897f179fbec2be6358923538f905b1cc832b465562fc7ca9c5392c7ca6efb24e1cd099592b968faabb58a71f29fa5a99bec3e50ea68875347c96ed64fcabbe54f2b06d1f562171a2be495c25420b65944aaca62444b14e4fc21e7e5f98ebe0c6b129e2efb22e22ef953a2e5e3950907f8ca124887544abc97893906f921a43c8e9a5148c90d449fe2eb10f9425420b65944aacf713))
(k 7 5 12 0x82956f720a285571b28e12990d4e6e244588af5ce429308da6d3914359589fe2e0fa525432111758a44292495095f4597bec5f825c6d52a0c909f5621162c4fe164b13488bac54b190aba2a1290cf490921308494bafd4251c47dceab109308a2a8f171454b5565162e492c9212431794abc15f459b8599f8b120a4156249969fd120ea9ea0a4122e4151744ac52313))))))
(br 87
(br 121
(br 154
(k 7 5 12 0x1254bc4c613271072d5561fd9624cf73dc8c3ed9e3dcf64b5131b24a26309938d51aa811eeab91925112952b6f78d96c1ba891ba40912f70cb4893d2267e95868810b5244b6a14c52512548ce448d964c4244be65c8cf66921a3e9964a65a8982d8ca296a4652524a8dc35ee2442e87b5a922692260b4d)
(br 134
(k 7 5 10 0x4fc4184927a309fc3fad52a41c8dc8c41d350ab10cb1ecee4d8558b13bcfcb21273d23f57106a59c931106a58ca04408f71ee5b3d8dd1396e96d2a25e691ed36912624bc6e92b392273148816d02b115697a6313a2889d145885b89937571237dcfc9887b0f64940d2d2689)
(k 8 5 12 0x16a451fa509027b15d3d96a2335d3f4ba4a49f925a5c1c4587d3d96522175070f698c65023f498d147d95644481458ab28a98974b73f1021027b2e85942d2c98a9625b497e83ecca8b0ca7b0b2408ba5ba2d8c56c9e10a5d3285d20c9f84129729b79ecff4d44c4c0b32d26cca102653d92244caba289b24c9c848e2281a288cad4327bb19392924be32b50839c91b26cca2d452df6653d9fc4d96a91a680f72d3fa8426cee9114a08099507390fba5c64f6810fb055a6c4cb215502514ba892dac43ecab2493626cfd4486920e81112fd2782da252295)))
(br 137
(br 101
(k 8 5 14 0x690cb45202649010f74b486524bc45b7497328a2c050d3aa44a68ae8f8919474b60f1926309208811aa7501aa3f5723e5d2d8fe8d2969ba15f204142be4488812ec642469a91891536526590a84848d66e83a8d61ad56817c815757378633fbe4824241bdfa1fca3a04b6f983a54a6a52215ca08584a440f6fb64c845882aa04b120be67a424649fa3fbe60e7d29a91a5244557249fa4a4fe0fc5147c924bb29252a2c45ca17c6b3e49b94d7cca42b861a08a0c7df2ab908ab4a455d7d232221f9293fb965a89)
(k 8 5 12 0x1121131b48def4d45c8ba2c978897ea4c11d12224c229b4b3f8890fd44c5c6e91744d4d1622419512195224664b4b49adc49a6e4fe4646e5e243192844b6364fdfa374419642c9962246e5e893a889485119492f3f4a5a5e9fc64979211fe2210a5d1fc1750b3f7ea262e7b262444d6465072427d588755091722e39e5a490394b54524872cb4b61d47d0ba6115643110d65763efd4486e8f6246617c8f9838578ca84484c241d2ab16a8509ed0912ec923ea2a42325aa7ebe40c283588f71ee7b50c644a993071064b54528f213d8752427b4581f9ee0e28f218d83f7ea250aab))
(br 125
(k 8 5 12 0x1191293dad632d2586b3c2fa6e07e891622aa969e0c218513213d8449ed9f1724a564f78884fe1a33c70c36967b978486c67b112a69190be89a58feb7121679212424aa167efd8b89712e5291744c848be0ca094a7f24242bde37530b10fe7ba86a64bd1b1fc8db3c2059efd429cc123199781ba242c5ba17d1265112918b864a44950b148cbe0e202fd0ba4951158d4c4a91783890a244960eb124241a56a6859f8893f497c1c869297c92f2560e10b177edce4e932825aa8a9494a2432902254b2141c6c7f12244a4cf7889170912562f1b0b13f926210649cc44a0d9e49cfd0a22296d8c49e8a4d52212735a452a4b53746e432908dca6422452f1229512207f2d995432167cfd9723)
(k 7 5 10 0x11f0fb6b12db59ec8f87ca8622d50fa1f4f62c42da546e92a1aaa12dbdcc6414828956a9f32794c1c4896252c660fe5b1f2b14144a92d248e548d8cc612d2dc14a28a7c14952dc9c58d2af994b2c9190612383a056245c7550847caa7ea0d120828ca84848fab16a895202124634aad4fd1128688698def21429051faab0cf9a90594c8d971b))))
(br 75
(br 101
(k 7 5 12 0xfa1f503230998ed0246c2a86143cce5649d1b1f33383c4c414728712dc4d028d256828877d88d91f8889ac6c469f488cb60e237417dcf44a6362831f88817e7f537dc86663e43ea5a49222243413ebee462831f049b6a826b02d8a74113e668fcb62689)
(br 125
(k 8 5 13 0xab256bf14ab10f692a572725f330a1458b5429259588989bf44cd624a51924a3e6336550849542bf10aab133a693355ac65b070b22d4ab0f918ab6c317e93838f9156dd156b16a824632b509149ac43192b33ca630e0eab428b508540aac55ac421502164e1295428b3d8f91aa156592450b3f0f91f2ab90d3c5f92b559194aea614af991c1c21e7e96a82504b149894ad54145cbe664642959f2f07d91a262d65e4dce124652917393dc85ef1104a87fc4c9542a2556484a523244b8414d0aab5882450ab510a254ee215020fa95a1512ab09225b2155ac6221c28b17443a232908ccd5c2b116294a95431b)
(k 8 5 14 0x8514a42488ad4e24645fad50b0727e2960f131059788711627e45ad50afd8981c517131f3250aa6aa9442622424855fad60f2b20e8886489aa86125d19244d0950a1d0a4a47bb554b1b1127f8969c442a1e0e13388a0b0795831a243e8e21c4c6530fa1dd627b23e9592588b54ff07c9c5ee4a96225b3d10ab1064cc447daa96c252a38bdcc64b47cc9e5307918b10ee0b659398b1446469505b129959fa84a551242484a2562d507ebfe66253053dc7b9fb333b893a249aa34242708cd12779690d888299f43ece4484c689739c43aa46224448aa7731818e5671618f71fa871c258c9458c04a6858d91107e89222738f739df307058cb52a20e95084ac52a3e8fe2241c95739ec8d846a1cf729840a1e0e1ed3d1922ac1d2a3e9333dcfd41ca98ffa6875a0c6c7d44a1626ab)))
(br 90
(br 141
(br 69
(k 7 5 11 0x41ce221d0142aac44c94c14e22149496d9ef30b62062e10afb08296ce2f30917990a16c2450efb34d34f6256711e68b8fb70a04388fb3ccb69167c4455b9c446260cf41ce2910e21ecdb098291342479a1285208799c27b1c24fc80b3d0738ca438c24838a644c9a92b8bbccf6694384ae22c30d24252b6789592b446b26926b099fbcc34a56572263cc2233f799a40bf737da02cfac8e4baa1)
(k 8 5 12 0x9b20e0ea8f33e0ac304fd2b5b47cf64459ef302c85942aac2549ba863e4469af33d834becf367847c4fe234d799ec79b3c77591e6242ab3ce3e07ea46532150c043cd025088f48890c4d0a215920c3678daa10f69126e3251e30e2685ac841a3c83a148fb24798ab3ce222422ad1eff98895cdcab12242b0d9f592dbdc34834a9e221426d101446467b4d888c2432cfc50a6ccf05d3a8758f94d434254e309102434ea6988888c241652b292128c89594b3c446b34d253171197b8951c61335509ede62567144c2a27167c45867f))
(br 123
(k 7 5 10 0x30c89c651f1f62268ca1586bf08cc350a42442b0e462148caae26267197dc4415b9f9a63e48e120f62133719e832ea842064683a1632266978dda4c6499c444593d2fcdda4a331f869191492fe328120a1c692292dd8cc7c48e9249e122467b8ca8656f3)
(k 8 5 13 0x55884afe56c31fa3f603131fafb082a841ee7f2b84bcc3f441dcaa17d8b71fa88c4d8645c1ee3e5091120c3a9ecd33f1364ad9e069416571113f95a84f7097985b936fb0fd44626c30854ac86222fb9f848d366d33e12f3999fc38a022fe22446563f483a848696e8392941e4e4ac83a367f110f64650223e429edfa464849c60eab8993322e45d02fd22645c919f91783a843d9ba4ac5f91989a050a524dd2562fd0285122b799c45f60878ba848bc4433d0e5b0cf43c7c839078f86b034a9d9f05149898a147e0a3b959133762f2710d48895925174084a60a718f82df05564e32b2271720a195071f3491123e1c69281428a4c5c8b93d88a0e10794c5c40c44d284a1c0ff2b88c4c8f83f9c41c4348ae5d678ee570550cfde68b)))
(k 7 5 10 0xc33ec3d8cf2dd871b0cb898b7225f62de661ec5bb2c5bb0e367f186f7070c1d963e47c94ecb1122852f156f731c1df608ccc596a71f21f2a10f73da2622284998fa96a24448f72783aae2645ccf0fb25f1365a4467a12a1122b711307b2f96c7b92d89a151211c53a3c51e0e851ee89a24446270950aae368b)))))
(br 69
(br 121
(br 134
(br 87
(k 8 5 13 0x44c3b1921e4c9a2c7c4463642444c4e6317055bac46a5453d16c62c7534262e1133114598cf6262dca53249cc4447d6a2251f75aae3747145498a4d163e12b1f75852c7c8fd65ee3749544cf71927b8eba3a0e373b095499350916e94b3b262528ab296b2f78d8ac973a3cc626294a49e5358bd2c216624c67a1273d4c51213d8dce44991b9ca442267b48b2449a260a2248d8b69110a224918b89116a898dc252a14a24e7a5513144a7b45173496364f63e254b20b67746bac9e91b9889ece63e92a44f33f1120f6679e433d4e492259225467936c95a90708352a3c6491229489378897d9ed232f)
(k 7 5 11 0x4692534a9414184cdd9627b398fa9ca5a3e45c959b5924ac8f0938ba573f0f22b2255924107b4a9541c6ee368ac9e5d65f9fc7d563dc7b8f729d2244c44448f69312b9c879225571f52b4c88867cad2f65919254f73ae3e3ac47a3e37586893253622e89113110852c87b648eb44c7d56b5))
(k 8 5 14 0xa533c1fa895594a29e12d30dd4d884bad9211f8d92788a9d9e42444c44649131f55ad4498938495344c935b8c91fb1f0da24c25bf54b2f1019f8fd28759439334244491f3dbf52aab69821dba75a9c324d22347f47d2a11f75b265e9b2124093f22689889138faad6a08a49b750129c0bcb638489c69ec8092583d1429d01948818ca4a9103f4f6a7ae853a1453ce452a0ee14089fbf4eba4892a12eb0fb499ecbb2f14d5aa5a5eceb176621746a94a75a62a116e9116a529d698a06321749128e0623ca94fea105d94a060e4a52d0f6445454a68e592221fcb5a69d64a68e98d2449827a945da99311f67b97a05131320e4691f3c8eb0eba9d1c5a91355c25125388f1598f9254c437d8ea6b748a555f17))
(br 85
(br 131
(br 149
(k 7 5 9 0x529ec88933738e7949f28f19e928cf3e87d5290f11a5b4a9e40817c99d7e30cf74783cd6c43d0e9510a378e14790987c4dcaa116a43cb61bc7bad5ba2146f1ce8f2d4878e74b51e9789a2487873415134486f39cd510a0edce794a8204cea11428f1423ba2273c3d761111cd2a56e0b3911e3852b2928e88c256a71)
(k 8 5 11 0x2727c821b9cf947a044985f1f30f388b7529e4868d520a72d0e360e25fc35d624c970859f94594c5c3790ae589a240e2872fd024247d133869137c9c48fa94f20de434f28f1054b9c41f55e252af8b9cb13448e4728af16a7ccfdf6758f71fb1b10d57bacc616a26b0557c6cf909512a8f8db96860f79faec2fd0244a370d6188117489252b515e2be02bb16a28e5b24f095087ba84f25144aad512e5037986938bb94a86d273be6267b20a84838c6d1223656c82c95d7530eb8fcccf221e376665db0c99889127b6cf61efb071234e60deaf7b87ba3c38a350223c949f442a4c4287149a5d13137c8f911b87867a1495999e5cb41))
(br 141
(br 68
(k 7 5 12 0x529eca39177db74830aa710dd08539cc6eb4b8dd20d5e5d0c3478fd3d8fd47d0db68af418e27908f868e74348fa1a97388e743507051aa435ba3548f38bdc4b6821d65250473a82af5b85d19f2b05ac3e8741106e7428e5424f6425aa9508f25a47e8e6190f429ce970573d93f47d6e15c7b9ed6523e9fd06767383da14f7a3abe4227b4715e8f91f54d0b418688891184a3dcb13)
(k 8 5 13 0x12a869dc5347bc7d6b2b20a8f9218884b94e852c8e510a599e8e51ba8f898ad5cf2b948a723e3d913a3bf498a143ddc23754a8f8ca0423d5e23c874291f11f95a152ac911e2961e4855e1ee8f14a29428f13209ee853dabc3dd9ee58c8959d71719ee584a845090122f314350a50d0d8f90147e5223f2921aeb8487d842d4e033f1d63f52f1f1071710167b944191e25c46bad0b0db987ed1c7e86d878cc1561ecf2848499e4261ee50a710a9575c367a3dd3119e3d91fa3a942859ee51d70d8c88f33c7b8fb67cb46a83ea5c9ca961e0956ac3d0d21ae567b9c0e67d7ec7e5679))
(br 137
(br 68
(k 8 5 13 0x504a0bee42af21a24df256ca0a4d4790893879175ad341d66495ca190a508eb579ec9f8ae2bc3ecfcf73b10a4986f57d06422bc5791e571ee2e11e42cfc1f51f429269706f5b85bc1abdf2fd35494857e3e1f68f3d90a5a1caa6ca423e57492422127b5a8f972d0c16c5fd261a2bc937cd1405bd25274d9088f126977cd064e0be5068639c6f3dc7c24347a1a3da61f2af1495064e43490ceed27b23dee1f31f2fc3e4e74b94cb70d52bef92d8c394a3e663542568e7b2dc6a8af3d9215b9643d88b9ed6a3e51769d0e7f11)
(k 8 5 12 0xc92947b9f23e5caa1142dd0f9648f71eef950a148c8294f2af0953da16427c87ca32af928c92969ab70eb14b2111a2abe4c908f60c7b9ee421e41bceb30cc5f2a157b5411eafa394d29542648a517410a7b2868e733c87b0795082ed5e7b40c662e0f67316b193265615e810f69506d5f9450f2104daa5b287912757d4ce6a17cbf41ba4fcf6b5958a29ec3ecf7291fa72c6437a560faa29ed1af9409211cf1725653c9c95a9495b7490ad33f27e2fdee23c8540be54311))
(br 149
(k 6 5 9 0x69bdc2858673c3c8488f39e1e1f7174243b9cf0f5db545fa3e17f177d8530717c96b4314261a3e1efd1a68f8bf4cca1cfdf62fc530c3508cf2945dbe50225513432662933b266e761a3e1f11)
(k 8 5 14 0xbf5bc3490a1a1134188cfc6a8f911a25ccf2c93f7c99cd523e22f70bf868bf999096a9190de4ed1f116987ecc52524a7e8429e5f31916f0d7587b3945bbe49d8bfa3c35f72717e14e3dbf49993da612677121aea254d09590b54415130d1fa354499a6fd90c647c9922063325758a192644a5457867050e7f73b6d4dfa24c1e6daaf1432abe56e4fc4467e57d0cf721090be6da2bcf6bf7dc5c4654a14ab7869194f5f250c47b9c8c8bfbf890c65064650d47919a1ced8650c25512112932834357adc4b844a5e32d575885284bf11a7c9fa3e5aa531537e9aa3e4fd40d0c9c893999292925269b219d8bf4f44a96a892aaddf70f1ce50cf61ee3250c3dcedf21e5218b81c48986bdc1dc8ccecf64447b7387b4fc9d8f6eb8bbf5a71f)))))
(br 91
(br 82
(k 8 5 12 0x7dac25e4419de523ecc320c70926320d2950ee4184aabc9234aec12b07998af89bae2e12b0708382994272eb4a9a45390f1986a44738533ba2e39e1a43477379491f61be77393e445cfe30e0e20d331ba8c8526034d99cee1e7711b82b9d7621e2335d90b742544ab74c6eb048c6506fb20e27631c64f923a1b13579e40d317434de1bc86b9e2622f210694a93717132c5cd68329a88a769686b0d23d9fe2f130909f26f0defd89bad5e89)
(br 83
(k 7 5 10 0x7f3183db9d771b06ec6c833f8951e424dcaf987890c4448a231b67bec087b9e4273119938678b8b0c842cc161e9348bac0b2eb48842bae2e7c8791d69112a498859894d2ecf629a9175c34f99e87c9e4126eb8ba463313)
(br 77
(k 8 5 11 0x11a793e487923072667c9071120f321b6b74339ca4dce5428f988cce1ec30c3086cbc87a5cce0ecb067b9696089395868f738234f2dd0796e912c387c6c2fc6304f8bb74cf4a8f9648869a46e99f1b3548d3c857c6c31a54468decf4885f84f8b9a41e6420dc8bd74cf41abd12fb09e35489a193310546e6e12a698ba256a26f2f25e57905739d473c9c15f2f96bec54cc673c3c43d373189599c3437b0256e5a20e9599c5d22eb)
(k 8 5 13 0x22e1761e21e8bc85d64151741c45df32f094c3c87a2f43445bafb89a2420e41e1f417d85061e3ae26126fb226eb8684ddd68786920c4c4bdf6cf7ccf421aeb3191343683073c870bec1e5f6930613784710a6f2e9114143ef07171218883791cbb292792d3ee831344a54658418f620d9e106cf2262e2261a790d20b26944a55f608f0720a87844c3ca74324dd609575ad47e88cd75f6890957586f2a74d06f1ee2e574eafd11b7dc45132113d7591144c362691))))
(br 82
(br 71
(k 5 5 7 0x20d9e44dce2271708989b9d5eeb34c319ce5086920a8910d88b75a6c3)
(k 8 5 13 0x2ece71f2c3063978a78b883a05f20a727c5cd3650bba0ee75d9216192f19eeb30d233922447cda186f7308f723e2ec9f174082f8f76195e3dd4e8111313dc27ba8492257050ca1b61b1313b7cbdcd225e9fc4c6e9eeaf44889abc8f832c4d02f90658b9a4408c34884f14ef9248c33c91c6191f698770ef1f286a7758af7dce445cfb89a25fa24cf720a2528989a1aeb09588a861fc3f843cee96f925a9fc5e26bb1051132f86b0e0e7b1221e5760bb1121bcf32f31a4c3c887ced2ec30795da1df215eeb1f261984888a6b3c9c873ce61e498c87ba1ec3142877ca044065291119406362731917653878c321e267990850ca4466424a9370f319418838c626af2661ec379071189824a42633590e254492732948831d244cdce4712f9586ec3c7dd8e33393caee2ed5))
(br 87
(k 8 5 13 0x3ec7dc347d8fb3987d22429c6565c3626c907b7d88f649071ec244f71306b4893121e919092a11a6f4190720e6f1424689fc1d472e9ee26eb6ac5c41c3dc85aa20e8d1198d9198789583b5423e2e4684da05170a78cc3daa8375842a3c4dd0a8d28a4f642d589b9c21b1ba9826cf3310accde3290c46860df538387b4644de5e4ab544665f0f1099888586c6c4be2e0f30f1f287cbdaa0f30d65a0c97865cbe028d84a9e48cb561f4375840ad44aa0c41ea64bd06f907311921ced03212424341e636969f32114e4b39834875be5127523506850446b31b9083ca5ce67b7db3c488913e5aa444910446e3179f88bbf64e6ea244483da26420dd4494e1e2243ac9c1ed13177e88983a15f650445e26530379748bc4d127b081469128691742c1c8988ccbd1390b55d693)
(br 83
(k 8 5 12 0x1a6436261a6cb11ad53686d355f244c5abec257131f64ae26b565b24f612e5f06a8e33f3190efb0794bc3d272f08f64890a05aa2142ee26d54383fbecd53d8d311f3383e4ce5f69bf5271720a41498bf4da8b849cfc87aec2352e25ef98bb4e5609343c34fd1fa6ac5c27f2123dab0f75887b5413daa45c8d75a0c20a5f65863648eb6ad4e3612f1b13d658f925e3e4fecb46b4c07b3fb2d1a6abae26e727e434ac8acad60b538d86b142951218c9fa1ce36791fa12f256a71b10d9b91997c859610f431427b1023d9244aa1a256566988ad5f60ea469e449a84438cb21c95c1502b50938b887197531aa465969390a45d6cf)
(br 90
(k 8 5 14 0x30c619dc2cc84214fd6182a99e2f19e3b85b14d1b0d0f6434ee1d67719e959596596c90cf041dc23938b0e221c2fb2623245990b0d0a07398c14870c9438ca13d1e838c9465eec308cc85f608786b2498c65eecf6584319441673072526789590d928f73a0407520b3139b9c2561aeb3ed9e236cf06f65bdc88afd868909146875c3c8f08375bf44050d73b2d9221ec91216ea441073ab750a242f765a25869b03d9a483937177d83dc44215029991783afceb0829047b47b2d9e13f94b3d31222f7091448918dc3c4ba5227ecb3f4b21ef1b1231144c4d86a1)
(k 8 5 14 0x33c84a1c3ed9e1ed261ab2b0f6f71fa516231361c84879258384dc9a7ea0e41e130f959d621ccf0e6937d87b13b3dbdc838f69389be44644be4e38a4df6e522e4bdfa08f388f6fd48447ccc4292748676f761b4c45cf646ccb018c9e7199c1dce27e4162e25c48c165f130f91f25f9f8f91f25f978d325df6cb113908bf8b840c5d0f7cbf49585fcac5fd34d2069958f665be652464910f24457f2b7390f5641fd96e521e5f90f97843e572f31be67643d5982882c4c4888d3dd94828899ecfebf8bc1d263f494c4cf720b0f1298988f878f72531383be586bb))))))))
(br 74
(br 105
(br 85
(br 126
(k 7 5 11 0x9ca049c94277019ce6e78f819dcf1f0ce3dbfd3644e7a7913b8d8a1996e71ee3e1bc7b89a24506364c62621450cf225c98c6e531f73cac3b8f22bd121e48fa25ce47c42912773dc5c9fa561bc8544885252894e62ef9)
(k 8 5 11 0x93a5664c847ba46154e7959930d0f942a571315e738ff50a724ae1264886a57093c90d21a959131321244bfc8f90945dfe7b08986b9d0b1b2c24948fd4c4791f3ccee422af1f8492b0f21b52f1f24a478793763e6786879092cc6431f27e13d9f9e63f0d738dd03ebe6473f0f946d1e46e7f2b23e4fd5e2152b50cde898989f86f44c4c224770a31b3891b2369b27e8dcf64b217fb2c468da2468f8491b27f1f0ee408934496c8506d9589f9b63e0a27127e7b9183bc6d231122fcce8279868a112624e968d21a4e6621370d7599c509ec3c8892e93184abc22666435d60da772267e212eb3da162ef3))
(br 121
(k 8 5 12 0xc90718fa441c63e47d26795389c9d67f09c98e46cb58c1406d3ad1a792c223646c953850bac3fc8d63091124948312f9cc7c4fd71929ecf21093189ea3e419f9fc48ca53fa6c14b399da4a1ec52d7e3e20495bad0abf5892327a24d0a2af230f2dd162eb65cac0f2a58f847dd7396590a9b538eb23e0ef1b6ea46630492e90a1fcfc3ae3e1d73d3ee7e9323e2263648d1b47a955f0d03d9fe4a0d279257310fe0fb9fbf4a594b869f67f3da949991f4947da147d9ecfeb15f848a62358eb47d272b0eb8f9269b12624c827111f26cd224c49c8d628553849a2496939272b148b748dcc4588b1a9a364d696494937e9354c612eb0fe84a4a112fd13140a523f5125549974126eb58a155f17)
(k 8 5 13 0x75a9c3c99321052c8dd629dcf0d19210ae79597f1310d5389eb9d923fd0d1cf2b5282261a2570943831c5d5e2563ae128753ac50b1b1260f3050f226cd30d13d918489319e88f91b98c95370d73b241bdd626d057386f21d0942a4d4e57839e1b3b2467c9230dae786891ce491c96927f0f94293f1bc9f88510a6f95c4e461929e9234dc3489be5cea723e2771f20818c9323828ff8491f3fc8fa123e440bae570d42a4c89abd62cb0a72bd2b8f8bf1d62050aa72724086744abe2e39c7b2fc579365f9e4498e757a241ee5e2bd12f91424991b73cac318f93ee561fc438ff2b5d84fdf67921c7f5f87f1f2af29c43a721fdf23ed4f2b26c8933847c7dcfcf23ecfebf3dc5d4afd)))
(br 93
(br 60
(br 106
(k 7 5 11 0xa08db254243ec839b6530f1565064a32e52495295f94b9ec4c7f9252fcb29251ba41add5e73d3e1e093528f91f556bf89c84739074d83bc3c54e261dc90b761e3f4987323c1cd7f1305927b219d87d73c3c96c25572b0919687dbac40672495213bcece72461fd2b7d93f48dff2d52895c24e725a775595d226eb0aec8e522fd259cdb44d8b73ba455f17)
(k 8 5 13 0x4191a849181455f0f84c6c9e8f99584150a4c55ca1218a127b0924650c946e93111422c25573949839663252943a87572aac9283fb754a2844796c8bbad56453d845d261427b2524b47b2ae3b9ca4dbaa52661ce260db3191891a2757139b2cce4a2829314187c8e1a23c479ee2e11e930e687b9c33942fb21e7795aace3070fa1b53642482c941c5f21a60a3ac7184cac3fc1d26cb09399849ce4839c61e4bd251264a597078989cccc1c5fe3fe7e27f3383c6dca27e38c1c4be1f5314b559373309b7394187845418cb99c6c3e65f138684944907524b74fe63087bad224e53120cf4528a52291b08352c3dba7708da5aa592a6e423ed43131388831f743a79dc9b15e2ae6611e264cc7b49c1e2eb7))
(br 72
(k 7 5 10 0x52e9f2922f392468688731c1c48c48e0f391a6227b10e10f0f44e521fe73a1c3d8d2a59594f25aa52bc1dc959254a2950e3dce43dc262ed51d643c83248771d443d13759665241c7b2664192457a27098693104dc1dfe3ee9f2d2664456a202989a49b41ce49a8d241c9b8895344c99c1e5b29266898d509b99a272d7588320f113dc262eb7)
(br 80
(br 132
(k 6 5 8 0x46cf9262404ee1dc7b0f71383c5c87a2617d0f8d88f11f2b1ee0e1ca8d11799a0e1f28f9598622ab04bd96eb12f759ff0725e828eb8b9ec9293)
(k 8 5 13 0x2220a582c6c73896c152711958dd5845b96a99cd48387b23d33888b730cb62e4444454a43c3fdfb0506789a22879b5272b07b88841a95fa3ec715bc5e926916e208bf5285f904b21053116a369a47e9533f87b3688f9196d0827b1fa5a8da693bd3c4787f528f6bf0fb5b9ce7f8fd1d66d2d4f7078b9351ccab86987816447c8c86739f87f9a47ecc4ce43c87c8c3ed2321cfc23c826736a4c1ecdd20e908da5920aac7e90791a96572911e23e564d4f64855510798c949a2949720e8bcc413149c960e29e83cc62e2fc2964a98c1c20b2e273f33890c442265b889a49182ad7f258990716599d862f317290724a2470798aadee0fecb0fe0fefd33a94262773883f6424951b3147aac3b90641d0f3182273f92a4347133a1a43318badcc2f9))
(k 8 5 12 0xfd32c658cb2a88babdfa7d08d538675283dc4499b542228352bf62e6914a083c4492a53d8fb10d9ebac97a470749847a347ba3683a227b222257073d96556092d512b33820dfa676a8414d33547bac978a58889f07123558671fdd67b8bce43fd961ce0e45c41e6a8f498eb1268887d3751e8d0b59ab9c8ba0e889ce7b03e85b2ac44f6595587b0f6830ffa7855c44e220f113d9254b290b2739170d241ca5c4e6357498cb1fe4ae2ed55382272b6a87f83dd4419fe0f641c5e72fd52895c5c6ec445293172c1c879172be0e2273139bf5561ce3f5573112e6aa94c220c8f10616c73a5ce220c1fe0edd3da94266dd888dd11348c91da4b67b21e24a494ce22718387321f4b7eaacaaf9))))
(br 87
(br 121
(br 139
(k 7 5 12 0x589223c9fc86a243f89144bec3f4eeeb0fe52dd6931fa3787720437a249eab102244fe0c6a53c97e1f6911fa5d448893f556204894988da6c2ae7efd031a6ea60f29b3bbac5f790893789193c5599c3acc62f4d8890f2eb49d8c6a9625f912224226127e9dd564e525204894d88fa6c20c77588eb1568f1fad5408fd44db49e18ca1b548916e6aa6d225b)
(k 8 5 14 0x85494a586728eeb55c6c70a123ad121fceb3cc8c9286eb2e5e112930eeeb1d665d2c2add649c264614a1e4fe75ab244a0c20e8e19d6aab8d8398b53f9641062cc6e7281106910eb4ee72929e48d87f2ea26f2451261a42fe7e0bf31a7f1f1571b9ca0455a4626c9e8908f5591b4d863499e5d60b2349cc9188ddb6728127e895a89b48d8c49a2626e36069479393cb7441a948908326e3651d0191d9c9e13b6e94b1f09abae470910648c3cb75371b3188fac4758b11d68f91c241244f4689197e82790ce893b925075c2489419090ae79225571b16eaca6a28f1332e7b1f29e32c47aadd62248f49c8e7e5b))
(br 101
(k 8 5 14 0x3acdf0710d46cee830ea434a38def93fa0e1fc759e507224d71312141911436361e41c28929e7b9ce431b7d91b18e0e2429f9e4dd2a60e7539fbe42d9cb072429692d378398deb4a62729f3532794725a6b25a739fa2626ab03ca0eab8d905222f7a19112431b2b3072224e52f1dc16a699ecfc79868f990bece628711434eb081979f286bed06cf1134a489c85aa4250710731c4d6227e3cc349f87986bec86c1d9e0b396eae6316a27f1190bec9f93f9e91f4fd0731c4d5723)
(br 117
(k 8 5 13 0x4843cc9448cbd070d5338428de911e56e83c5c87867a161a43473a1e7990c6c87885488f3431438788bc25ab232424d85bc961e0f2770793bc844090d3ca6e368387947c828e787db6862c48f11f878b184b5646354b718c7c86342a5c212792ba3e26ab1562ad1e24452b9c44889679cf1711e11363278ab89be5fa48c48c9ef916c488913cc844292f25f177e89bc5e129b6aa0c6a88f4086723c5bc84f21e445cf2b74d91722efd4488fc3c9f88512f40dd6a7131fa8924a1e51f83c36ae19c20afd0ce42a26d59fcf54e93)
(br 125
(k 7 5 10 0x679ccf2ab0899fa4c2accf4185b49c5c1cd9e22e890cf9f9fb3d498890e6cf0f21c3414488da256224689d5df2ab17e588e1448897ea4e42851120918bb3c4961e8d91b2443f9e6424841e642cfa19dc14b21878fd21e29511a1c84ee0a246e23212421a6524e52f1a59f1748a250641c1e4a0d2e420ce7941c34a248b5345d26b7)
(k 8 5 14 0x5a91f87a42838ab8f30f1f286c447c8772d89a8f25ba0c1d1e0e7290731fa6242be43ea12b11418393d87a2e909e5aa1e45061f0908584c04838f35909192392a629b41cc622507172b223d024f4b223c52a86521ee1250a772629b28243d374314a8310a33daa7310a6ac8cf239c3cd044c5ce39a1513218d92908f888857ebe446e1210b2113f47c95f2b126291a1a1f4d53f5f2791aa1ab29919ba0e6878339ce427ed4c47953abcfdf24110a20485888529f2a11ee2123f7c9e5aa1f2797eafc27e730c69f96df21fa732127396c23cb681a0c1c1acfd3c9172427e9e47e8a590d050645cde1266b0ae732621456b2142a2626ab)))))
(br 90
(br 101
(br 149
(k 8 5 12 0x69524829114da24888ff8da7652482a0f392c93924e8dc45125e44bdd69198e12237612371120a88d24445e73925e75a47095390510575bcc4bcaa0e637cbdd691c251eb12129184be7b0975879c9c8291f84bac3fc6d36124125ee7b1473192f49cf73f48d4e21282c4c4be268722644e1ae7212425d7234bb24538a714ef33db3c4c65220f0958923109478df134b8891212a86314f1398b2454ea3097b81c4b31f0c91dce233bfc539291293393983a5e3e374e527924378c92136d7fd44e6ab)
(k 8 5 12 0x9b1064d8fb44cf75589ec447ba6c44437c4d2eab9d87fac49f9fd6e890cf8f9610e72f9881de76f78282450b3d89b2406f55a2626849391570983b9411b3ba5d023aca71d68f588911e73f2b248a6cb20deeb25e33e4e33e3649d231da9c758eb1ee47e371158a6cd241ceb23641e824f507978eb91ac6121fd230daab2369391333d6e0ce8f25c7991b679cc44d2e3cdee7b248bc7b8fb1ce4e919dc73a6c7984dbcede33c33e4e7327ef333c1d930d))
(br 85
(k 8 5 11 0x20eb14a47e8f65ba2475a0ec903dc5dd6225fb491d67e90d1130979831a267646c1be132b09281212893d92112b87c24649133b3cc64c1d62850731ef23838eb54ca9a25fa4149493f86bacf72dde64e419cb0cf683092123cd935925213685649310b74344c843b864a5cf64a4ce4c5390e729248fd2128510acf87cae371f1555245920e7ecc6522dc7ea0f3f20f132825b92b9490d0c642a5c3fc83b3e867398c6d12e716210f4bcac3da0f3d1e683a46acce4aaa7a0f72b9c96c81249414a473a04b71ee7b042c3e568bc251311)
(k 8 5 12 0x7b3f44a61e16c696e912b70492fa2e45cfe45cf75f92b24623e6719ea10a16ec9c8490950bde56a73dbcc478f384884bcd4e33c73a3d0711e27ab153bce1a0cebf4183ce1267afc7e8f384879c24cf17a9c3cc4ed1f79afd62224f3679135bc34225f6226263f447bcd4f173dbac5b9fa20ec93b88dadc83b250a16e83c3cf70f73490f5ba26221ce8d8c9a89ec34a148b84c50a99c5cc6b775888d9c7bcec7ba3607f8dcecf623f1b6491b5bc3447dd68dc5de69b)))
(br 75
(br 85
(br 137
(k 7 5 11 0x2427ec7c7ec3c39a8e2147cb2e4a2b2b4a43478d8f97e8f92c6233f15f4788546c888cb9193e7e1fa8da161e39d1b3f47e9092be6fa4b2c3b2b0e61ff3343e5232cb1849532c4969633343d9221dca32c9f9cc87a7e43def6d1117bd4df30706f969f21f25b7e9530552dc7c6f2a637a3f2d65823ecb2d9448dac441ceb7c91f3f51bc298d0a89)
(br 145
(k 7 5 12 0x43d2b1f2771093b884bfc70a12b142c6c23d2b96843e82f7153369ee3e3e43d9e487cac7c90f3e5923898d0b0727a098a1682f714a798381b4f31f849092124e53d8fc3e5625652c3e42d51213d84912b83a421f721249ec11e1ece6553ebe50220e43e57095892d256d544c44958cf4fdf6cb)
(k 8 5 12 0x41c295218887ca7f2142c3ceb089908811aac92685f11255212790aa3891f35642613b8790fd6aa25ce324485925511f43e429b0e107e55909850b1b1aa28e637d873b54485cecb9590f0ee3561eeb192809d639e1e43dca20444b9c3a9ef1f43c43c87c7d36631aa10279a09de431b1963dc484fd3ac6e3e444e70e21e4713ebf43ca12d587caea67324a968e67e8fd1597c8f943c1c9098d0a1133f1cc224f942c849593b7c8f93b8e1449c6220b183c348f93dd626c3f33c389366323f4110a4d88f203293bbfc51cee4451e4250b0d0cf19258bfe5a10b4119ed58f953889473543fd932d042d05ff1f19e33e1f110d544b9cc647c96a3f593f4738e787b54e72b8d838c4486ddc41df21ae7f3b27f5f21a242891dc485123e490a263f3f23e3b9e6824342267b1121a7521a3f45520e4738be451dee6f959cd9733)))
(k 7 5 10 0xf263067c44e63548591a9c0aa48966226aac536fb07eb3c2271f979ed4a109979ec425aa9b588e703dcf637130e68d83dc25ab2353bac0c940c6dce046dd69b86d4d9e4ac23656e78987396c73882a3e7b75cac3c8f673a6e46cb))
(k 7 5 11 0x16e9b19e39ccf0f67f5bb2c4be7a48c9ccee1a1ec9190d79b2c83a12d54d821d63231ac49475678d5196cf4367a1e68712387a0a79ac6567310a9b5391310d90ac43ce1a5b0a5285f6404fba1832e7e8928e86cf6267b04dc9ecf8da1e4be66266799be1a56cf3263338ba6d6eeb))))))
(br 114
(br 101
(br 87
(k 6 5 10 0x2ac91c852f11a2dd230d031c8d2228491a465f0721a0c6a11278ca468610d41ced56f711e4651a2320b6412ca343dc48c59204827b90a154212124bdc1cd1b4b0d73f0f71f297a993d1313)
(k 8 5 14 0x3dc7d8479a4398d32f89a0e9311b41d2241c439f64f10713cf3271f60c67f0e68783c6c7d8fb06349c1cf2bb50adc1127397859226260757d85b8993cf70fb237139493944c3abde328121229b1313f89c45ee896192343422622f767846622f70f761a253620e8720e1224bc45eecf50ad424e4211a2634b809e5a621d1905f43a442dc26e6263489e63625c1e67b0d25e7c8872b248a4c1e522c39fc65f646c09e758ca45ee2443e5a60f72b4bb9c4acf23dc3f87f468de13cb69748b0c25f3f4ba4e26a71ee124a3bdd1e44c89d0c88bdd121e42132b4792151446c967e1bc234da2473f7c8a6be5128f42c4da613647bdc273318c9131f67b9dcb2b51250872cce4da790e17d86f838428c3215c2fb9091b4ac88b0dee4ac3de568f09e8490b3f89a252eab))
(br 91
(k 7 5 10 0x3d853c3c73a1a39e624dc6c0f34d7f9ed22c314226ca18381e5371b12621c92ac4ff07489070b11ae2e285f283122235629357bec1ff4b1cea726636a6d1a23c45dfe1c51926325839077d8229253aa0c1dce68f8d9e542bb)
(br 131
(k 8 5 14 0x1252143864a38a845894b45c9a45c8bd6c35c967e22f3908986d6c5f8d725409391032542abc284915882c6467b16245d029357a6c508a138913256102739fa960ca3acc50923c959ef0e0db6511e319ccd20c649263253ca8526bb142a187917ea1998bb177338d8632732d0a17c8f218c792864af70449dc2aa055e4b5014bac64625c4b89731c244b880c6d02b189844e2273226f711311e7946889a468f50aec4fce62247c8632864af7089a6ac6462c416d4214b2dc95312971940a3437a964b47ba84b28989abc1b4b57b8f22bc7f88157c8c47c4d62973d83bc8c24e97131019192589c3c2252611e3e61ef710987ac64621c87c6c3e5125b89a5d0aab)
(br 71
(k 8 5 12 0x3dc8c90f58a5c7f891a5e1ec310d7b91750aec869fed30bb2acaf8c8c32bd222321f2bf49aec8b9237c8f942aad4212b7ca5c9e8791f32b4baad63130b125ed39184bcac5891955858a5c589566195b0e1e0fb1913f8caedee256a72123d844a5d6225cd353b0c4095e232815a8849ec9350aec428f91f285257095084ba144ba66815881549ed30d68485540abc2367e95a5d12ab89c4442444a6c43d1221b1321e7922696b852eb10f25891921a25e1f110f233e32e748a9d8643446b9da6102b51093da85761115a90a4908584ac43dd095da84738974290143d62424d3509e439da60c6e7233114b896a5c88c2439c632c68e4b488b4e9a8589a25571b)
(k 8 5 12 0x12eb50935792b55a242055e911562ee56242af91be45389dad47ca565fac52e13f102bf4bac425c40a2562af6983e5028d12f25c8149a85762c42d96257a348497e2355ea102d90927d1c93a5281212a157a2557130929499d93b7ca5c2fd36b5162a7618386328d1238ca85762d51b13f8cc8c9f97e11a492d5131355bdc4248908389844c4c44c3e56494899da5c4feb625c58c3e56a76192b07ccad4e256f92252e40857a847c9129731ac489939226f95389c91227f4d7ccad62e7698af044ac656496470f24a3e43ec6646f70822fd62242af508af2429315e9fa5d131355843e121dc9b98d1242496a127f1129169a5c4d84883ccc51ae7698f71223cb9c4d5224bc7998a1c3cd3448b3d86a7112226261428799909225fe2248c87973c94449257bb3c84912ff2268483bc2562535130f4baae3685)))))
(br 124
(br 87
(br 64
(br 137
(k 8 5 13 0x142cb196318638cb54448a797a0e10ad331c5c449d6e71453ad62296522ec4296f0af2f6998c8c8a2ac4c997cfe761d68d0ba41d0aa111e4464623d7e838235a7113f512a58b9ec16caa8391e1aa31cec6aabb1941d1a1073dc5d124fca6c64a6846c5e32eb42a4c508a511f2da345288ccec2268a59469244b9545088d27e8927e5bab81f4b68d39e8b0714244bf4f60de4f2841f64a8fa35960bf9292788db4eb4781651990a84464fd75a3d0aab)
(k 8 5 12 0x45c52927070f28f0f79da2e1dc831069752b5408323cfaf78885885ba29f5170f2495ee0be55515628f1928583aac1ec52bf62ed312f918930a749c644965e4864653455142770f29b41c5daa25f6324c508554489347925083529267b126d397c5dfaeb157ad89b0ff230e68b912932a89322f5b2a64992f91c968a2943e91a2fd4a234a530d144d8972768ba4d622254a558887334c58a4c26ce61ad270742bec48e1a0fe23f2141c45ee2432f12328b2f46c34908ab1573f918a2c865f117d8ab25e73063a2aae1bcaba5c8e0ecb))
(br 59
(k 7 5 12 0x1fa878a18bbac83846a144bd1acf14a0f7119f89084d9e4aab787a0df62ac2156f0f75d4c1627b8bb4c90864aae0e29429441a84deeb090a94f21e47bcc542ab6a83c8aba8b25588b13ddbaab478b12ec1425b838c9268d541976f70b6ab93f88bec285aaeb3d8325374b12efb10d46bad9723)
(k 8 5 13 0x2ac50c442848d55c1cd304d9e4136b7a9a15422942148398823e625d3d9a6a197893215620933c91942ade1e1aa4dc5c3f4f66588ca865e750419e5aa938fbac558ab26daa1370765890a322ae0ed55290f41cf764865bac088a1e8d20bdc7ba42795592f1fdd6d55090722e21e553e9d68f24a28b25839a675a1450945b190d75b2d63231fa24675b55261562ad967d468d532d076489311149432cb63d196759551e7d09755a0e0b7253ad1e28b2307d47aad968d11e3ad26049485571132ca627a1ae4aab838499f63285588ab0eb52cdc849a43ae32830b1479090b6593d8b1658a632c65ac6320fe58b2e0e8d12107f1ec44f623c3d88f22e7b2da355616f2508347e7ad5758ab2c458c648f8fe48d37a2a3596611d61aaeb2ac58c65067924229b214c63283a154313)))
(br 93
(br 80
(br 60
(k 7 5 11 0x5f820d167a1ef2140c4c919571729652dfe928989b5250de1d5033d0da1065e37475296349b67b2b89a12cb0710699fd362612934d361e29a50e430f3b883083879dd564ccff42494841d0e4297c3cc64653126698d344c642a5c948994f97d262eb705b9262f9de1245c3b94b291568b8c648cef31388694642de7a44d8731a68935341c6aaa52662ad4da5cc43a923528559037f1de621d4a5b8d164b07)
(k 8 5 14 0x2342222dbdd1a13c2794d066717e7f11a0d28f2370a2dc47afcfe20c7d88a1271790974bf10647bdcce771ee618fe156f7468fd1faab1094d97465bdd061233da5c889077bb0c30d1eab27e0fb41c5cbab73b9848889b20e2e25711256ff0a54189b2ec5e4213d1750732d024bbfd2f898815f88bab245cd245e629321e8badc658409051e2dccb44452c5cce0cf1111e65a4c8badcbb2106596e5d9885f16e830619d4828f218ab0c32964a98c1c4b9fe5bb2ccf132262ac45c8634a4e0ebf9f8ab08f7fafc5165e7dc4424b212fdfb170fd3d841bf46ea3d8623d57136983ba332f41c8983da5e0ec32461bc8f8888f83aadee6d))
(k 8 5 12 0x299b4988d60ee412c86a9de12ab10d44c8698d96a71137f9138b8434f2cb7387bd1441083110673dce23751f0755a044d92b19495c8d0f2cb194996e21c9326e0e0ce9b2ca4fc91bfc4192138c3c388674dc1daa933188712f4ee1e3fa4c438fe21dd69d8484e32b8784dc960e45c9321e41cec90c8e32d512f8c92f1fceb8b9392732f879ceb73b8830fe9b13f10eeb8b88743dfa1558cc3c21e1efd10e17cc37b9193cc1e76771179092b43c34c838b99d0e10f4b26e0ee722621e8744c15643955bb073887b9866322615537171061bd198989b99a1daa3dd131137bcec899ee8d3dc4502a5))
(br 105
(br 101
(k 7 5 12 0x7da127925e95843cbc43cfceb9187f8892b06f9592ec989a34212792150e16448d2b43c449fc4d1a1cf2310e03d9b49e877bcbc8ca4aff08739e46277197f9fd3621c84bac21e7e2328597bec42a12ff49ac42232546484cadee2462793b42c65fe224958892066620498a566d7ba3c18c5151e85b3bfc92892a8492a34b20b2810b23ea252e234358c68f14347a464f42cfe26ab)
(k 8 5 13 0x7b9cf2b10b1310a89aaca506d26d4a2942fcf6c310aab12f5f9ba4298e26a10fb588fb02acfd26899ef3b978a5162551f644c559d87ba054a495f8318892428ba057ea51217d85098c1b542978989326e2eb13f873a9c26cda21a3dc4c3dbdd02a52264edee39d12ab018d866ec4cf7528e7539fd1e2343ec9ba2a04ac84ac819fbed2610e4ecf6f70f60f73b41c4c4394d2abed2e087978fafb10d439093fcac8153ac48991250c99bdc4388ca8489a1c4e7e09e9054244c4c5087d4ed0ef747aad0b1112b2162e27e47a162645c21c978994b45d26bf1458ba2645c92a564fe631342aad421e4812ca3f9274b4ec37892a4cda4e4a733873aacf64acbf3fc5c23c8925e221fc8b86345d7e25d8643106438ff4b50c4d4afd))
(br 101
(k 7 5 9 0xf744c499e444cea4987967a8444e7e0733ac4c2fa34f230dee810fa5052b3988f89891a4a6d20e2cd147d3c9130ee79227090fa4ae0e55df609f11232fb9087d23e1549e8189cfc95888b548fa43419988f9547d89bdd12ab)
(br 85
(k 8 5 12 0x3f492b9c7b8555889b44c44495628510e15485589212c61e2249fd241dd63257bceca9a2243cf241c79448ff1332aa3c1de4a0b54e8558cac999261e4b110f958f23fe7e874288704960e879de7a796a84391258cac54e9e2c6a33310e3752144889565633f88bec1128724e84893879634263e796a8529e51f7ebac86847def25099d4e3e7183813dee892424250a24cda3252124a39bdcee796a88714a294faf7121478fb3dce28928a14f0949ac6232307d0fb1909f2b42837c9c375fe8d25699b9c7baa6858388f9f447cf63dd1ea50d61b46b4282aa051eb127e4fc27c7d0a4247d47a262247c55e3e428853ca25fb13)
(k 8 5 12 0x6a8399e526fb3ac1b5ee24e88893c960f457d887b547bc441ecda24af731c1e7633c89931839e43993741ec70f24a44ca3c1c5a44e633f2230995b0c1e5f6355d63dc7bc4c87923898fd3ccac429063cbec3f4f2eb50a9c1e5f61e5d607949bec44dfaeb5f873cac4a6572105de7f4788afc137070de3b9ee76f71239f89186243ccf2b9086321e44cfbbbcfd7e20f3b2464c488c8424abf839b6767b7ba8487863898fb065319270f6a8f71ef6312618cde71839e586a5010a6389cfd862264fd0f9583dcad0e11e21c3f3dcfc9583798d1f0f031cdd133dbde76c30aa2944ed7e553dbee220ee9f90afb14d9991143e56193339d9134ec1dd02490ee14b3f3dc9a6e8a1899b4f64cc24c7f450da64895c3c95c9ea71342b0e0eb1))))))
(br 134
(br 59
(br 82
(k 7 5 12 0xab30e0e2731f3ca5c7b91b08a679e56e1e43ca0c3cbec4491f23558489ec8311292c8dd623e910f2cf01a6735d8da0a12547c8a913cadc28b3946aac308f71ef3948837a44d2107050b13dcb745449ede6af1394896e21c4beb29306f4888715efb41887d052f46446a5f4999adcf2bb)
(br 72
(k 8 5 13 0x1051ee48dcec91f60c938c1e0a193071131107513e5e29b334ee7ecb7bb0c32e360d32742447c6c88837d7d2f65bdd8632d9246c43e3664c1432dd6795ba6c32c7b37672136222321b64e48c919fde673b2c48c6f6591f3da6da63dc1edf60f64d1f6193253dcfd09839250899d93b3dc45ee0931108939c92708f71fe768528e73a3e36c307b1f6738e78dd350ad34bac45891e34c58b2cde196385f6830d358c5c3ed6264c8cf6236cb21eeb0897da0d6e32c8da3e1a483a5844a0e0ab702bd2cfe4489b27e13d06929ee0a4e5eec910a2466326e0e51d1b15c6508f8d8cba38ae5b6e91220c9282b9c8a7d349d93f8fce6ba4268a5b2149c90927f39269928d3dac5e6af)
(br 75
(k 7 5 11 0xcf08db2d9e41465bae468d0f7388cb43c80996452122f9c4f21d67bb7473847bae3607983bae0a1e4557b9c512ab19e5f865bde622fe72414bf0e73dd97452c867bac3dce21c5d6ab1ee5fb0d121ee73b0c1ae0e23c95a35eecb64ad41c31b29a2031b31ccc80c8d561cf4d69855a0e8920ee14258620f2309fd1484cce0ec347923086848436e92b9fa36c302d46d8669bdc2488570becf6b1)
(k 8 5 13 0x1c47ba14b2810cb4256a0ce839648557ac41d6735b87339c98c14f7388799d73f57a243ac8a32e4623e6711223e5f224b745123a0a3eeb7990908494e66b75d8acbac4ce722bc6e17c2babe620aeaf84bcc9995ecb699e43acf71d6dd448f76491711256dd71b28a6ea0a3760275c8d5e234c35d8424da759e4214f3758eb6ea25a68f09c9033f6590953495a4637a12cb3c8cb08d9fa3ef35584256e479e576931233acf25d88106ec90c6698cf1ba47d9f4519eeb798d3105679eef31a6c9379e55e41ca2992197531972307f8dbcdba791093c8af28a796e8349e4ce0fef71cf23658f6d35882d96432c7b46b256a9b))))
(br 87
(br 121
(k 8 5 13 0x7b0f6262919ec930f618d26659e8cb1234c48ba461e433633da34a589158a4e32a7232232a2ac52648c3c99c499961267929e9dac4b71948a0c5f8bf499510c9546634789863918514f6ab226eb8b82fcf689c5d3d065b24ca524525d6939ec8e7e1ef5b0f74187ba96e6651a6558698ecf61073975cf441c663620c9ea72cb27a7b08c9ed22b513b2467b64d165e8f0fe276c90ca7f24a134154de4164a44f61e41e4ba5b6789ac7d1714e4e60a29c47a2e8fce5631b75a6c45cf608da288bafc5d2acfd260aa930b62a9575b4788f2ac25ebfab8b1a29ed4a45c670aa16ccea50554986752cfd0645c8f123a28558f745a6a942d8fb1ec921f6468ab458ba4e2689)
(k 8 5 13 0x45c698d32acb245d371b156f725e34d230bfa2c5d4a4e41065549a2467a473d0d39da8b2f9fbec348935f85591aa511a2aa4d13130eb469223ec8fbad2624c9b1262ad125fad9231d6932723ed929b92c1c8989b0bf899392fc4f647199fa4df644c898469edcf37698d311769a9c1013c9ee631cd1a9b8d849bac1d73949c960e850bb21e9b4448b9195dc1e460b564906ab1568286353b4e3613717137230ada35194967707053c642ae33354188294ae72ada71b7588904155ac4499568589a3c70864a46fa41c70bec32c4ede44e0226c4d93b11f31a1632eb918919361ee8f4696c469134651eb5558559d60f2eb918e63acf741a359ecb))
(br 93
(k 6 5 8 0x58e3629f1b7bce49197e535ef190ab3585aa5c4ba949338c1c244f78c9268f10511a1228d89b854ecb)
(br 105
(k 8 5 13 0x1f9fc36a4c9c826c65229717e4ba368506d3c83c8db3f3d89e8db3f4288c9a47f04f3488b9e4fe7b4dbcc648858c8648918c97e5e4e49c9e437488c7c2190f3f48c6506097bdcf26f0791b6a2257239d9fd36cb2224451a1f6958fc1e5d71f498e2233111ce39cfe24cf28d4781a4f29b20a4c41b59234cacfe12e23ef375ce4f28d27a25f3d8c92b257311e627e3f49c669a1634d8891925c23d1f79bae729165819e5e619ac75a2e4d87bce4e28d12e45c3fbcdd60d7199bac452c2187f3f30e320298c97d628742a9c22f3b4d85f9ef194b8414879cb9c30d124edee4644493d2b73c451e0fe9b12b3fafc09197a9c3cafe731f11e414aa26c29aa4ddcaabf9d88b91a89a288ca9d231179a942248c9ee2265807b2dce51acb25623e7e49837a6e3ef33c847cec53ac50aab)
(br 90
(k 8 5 11 0x20eeb0bf838bf8ca921c41c50f1b739191134508f8ca4622c30e7414879c887186f71ee8f8c861cfc98cac831ee378899bd392a873cc60e7164b2c6791f39dd6123111071f08f3dbdc2c6721ed0aeb7984bc67c6ea679ce41a44be2731a691b1e6679cb24759e609789cfc43a271b1e6f764cac1d7231eef3488694c59f1965a9c29244d15314689189fb2626cb4448922206f89b2656448c9414e7839c52e197310aa8b889c6dce890f720853662f795b251eab)
(k 8 5 11 0x13f21447d073919609b7519623dcf1b9ca6c10ae7126215cecb23e24ccba5bce3223c24d0ecb1964ac3cc5d3d8fbce72a70e707bce4f62d6182fce5d61921944d8ca3c889274446547a6d220f6eb0e71e4f69b0e233dce1ef118cb0d4a4ac95bac1edd633d0b1b11b44c8dbdd8626c930fe979627b7dc443dccf4166227f13708e71c289b0c235ce47d267929a6489fc64eaf748b2d4e1b48c82a99e36850f2cb23e166223dd0a262f71c31f65a6c649c4589ee32c589972344cf264a3c759ee11373954eb47a255697))))))
(br 87
(br 121
(k 8 5 12 0x4c4eb0a4c45011f6775896c262a78d879175f60ef2f75a0c50844c4d1a1125b09e33a0c49444c46da8f58aac1748989158c664612f52d1a58d160e2268d163113f512156a5a35d693112224eb58891224127197ebae5e9b24a524a789bb1ab72388945149a3c9e0228b1109b3ee9325c18a7384a6ac43c87922a865e4e42d6b67d96c515f6d32023ee925ad8d7e514b52225fa4f290b1d34ab93c6458e9a5587ed25319f8469fcb51843ee5258cadac7498896e8a89898b529345113a6c652513592c1c948b1a46722456a2d545a4c06967b)
(br 137
(k 7 5 11 0x93295070a541926890915db54324d6558fd1d664c1d268517641c44a0eab58875aad0a8f0a12c9452e96a16abf1d707948a514a8d154c0a628524e80a44469f683c8c3ed26296eb4685751d425d1d623d56b58c93f2422947f12755a2bec4a53175c1c498fe2947f8cbf5127b)
(k 8 5 14 0x8f0f23dc1c08f90a536d242949ecc61ad071b0f68387b9483ba950612682c1c87a428f122418a590b5646bb0cf9788949891137211555a91b97829542770aa9b1421ad4a899083ca949ca9233cb7217ea0c5157e16d1190a9648646933d82fe7e7e8a2c960e9342bec4bdaa8289ccdc4dca5488a519e910f76f90c65fa26242b9c4d962ab838c92ca9b20a42c6cd5919194140cea78cb5497a4a33df64643d9dd05b9bf50641424a9b25f199c912fd20a52c97a0a8d9287dca6b70749bac29321126a2cfc5f942a57d89fc450a3ac4652239d12a5142464894988ca4435953154be89529ed050bb49844c64449399b82f8d62aa26927b52cbdfad3)))
(br 93
(k 8 5 13 0x6e8f644c916a81faeb48b55cea722641c89a3d1aab13f7d8877e87f06f35a32910fe9b10e106a4c14bf348dd26c873c9de764cc95c3c999a6495d6fd20a5fa67072429989b7ed24878877e8791d6534dc65ce4fc611067b25e20cf6515054692437913488bf4d9a622a50672adfa0ee446323ca942268cc1c928d3d84906f20aad1ea111933921514773c820ae119d1e6d888790f3334fd23267198385d0411a65d349b5fa0cee707947a355693)
(k 8 5 12 0x6ab9d0f07e91e83738f309bd95fa6749a9c111589118dbcc3f6322c447cfc5099cf6eb5393123267c3c41cf346898c1473c4d1eeb55ad45885fbed364882fcf69302fce5622adff1f1d63ac931f6a58c8ff98a844444de2250a6d621ec7d93628488a4cf6b10f628b117da957e7f11153a45e6046622915299ca2826dcf3952aadfa11111179cfd26b1145809fa44420c05623f626ab07946e0247c6ebee2225f1926e9fa72eb7ea9d0ad3))))))))))))


end OMA.CellWaved8ff111b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9.H3 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=true→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 xlit11 xlit12 noRed noBlue
    have hn : ¬ OMA.CellWaved8ff111b.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWaved8ff111b.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWaved8ff111b.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaved8ff111b.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit11
      · dsimp only at hq3
        subst hq3
        exact xlit12
    · intro x hx hbx
      rcases OMA.CellWaved8ff111b.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWaved8ff111b.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
        exact xlit6
      · dsimp only at hq5
        subst hq5
        exact xlit7
      · dsimp only at hq6
        subst hq6
        exact xlit8
      · dsimp only at hq7
        subst hq7
        exact xlit9
      · dsimp only at hq8
        subst hq8
        exact xlit10
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=false→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 noRed noBlue
    have hn : ¬ OMA.CellWaved8ff111b.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWaved8ff111b.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWaved8ff111b.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWaved8ff111b.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit6
      · dsimp only at hq3
        subst hq3
        exact xlit9
    · intro x hx hbx
      rcases OMA.CellWaved8ff111b.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWaved8ff111b.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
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
        exact xlit7
      · dsimp only at hq5
        subst hq5
        exact xlit8
  exact ⟨comp0, comp1⟩
