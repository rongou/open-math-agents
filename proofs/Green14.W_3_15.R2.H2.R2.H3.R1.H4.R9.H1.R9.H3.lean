import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9

/-! Lane-parallel certificates for a balanced group of primitive W(3,15) cubes.
The checker framework is adapted from the merged Green14 lane-parallel certificate by
Michael Siebert; certificates are generated mechanically from the complete finite search tree. -/

namespace OMA.CellWave8ddbf1bb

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



def rootR0 : Nat := 0x1000806000000000000000000000000
def rootB0 : Nat := 0x2428540000000000000000000000000

lemma r_bits0 : ∀ x : Fin 216, Bit rootR0 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 98 ∨ x.val = 97 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits0 : ∀ x : Fin 216, Bit rootB0 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 118 ∨ x.val = 106 ∨ x.val = 121 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell0 : ClosedState 216 (rootR0, rootB0) :=
(br 124
(br 81
(br 66
(br 135
(br 49
(k 8 5 11 0x54c7d9e88b1def710965cf66a2ac7fa822333d9ab2e63431ee4d8dd2128f1fe818cfa19fd9613da09cb217dcdc4554189870a1c446323ded737375362ce8f0ada09ff1355ccc376122a5fe6487d08f55c366a434ef1bb6715f3969b139988b3847d1c235152698a86b4dc34d24a69093fb2c7e943054d46634d65bfc143314dc47b25973511622cd221cc199f3710eef37613119ecac4dc549627d152698881fd973d3f49e8cb7e9a40fecb95cc5921a445b2445974389f43ea6e0ae324ff2b65cf4156cb54c366b3b)
(br 69
(k 8 5 10 0xca431741a417656c98b834c5cd68f0ba22ae145c8b832b3d26a93497c4466e435727785cccc3ea4ccf9d832b26264d415b4119527131924662217511262c9a090d1762b3b2f9352924e6232b222a58b667bf416f4d99c4c9e872421d6324f43769b311973781893a6f15090a1d2624d4365931b5d06263dc5c8cf65cf4349942433d49a23411c249c7ec64d3159d8fd04333cd26529244676ab1ba7915622572708cf3843c984d315143649561270d093a6ce50e2a47967cf65657)
(k 8 5 14 0x2667108b974ca53596b926a292ad95ac44ad721c293121a6b2e2617484cf54d3c9614ac539152fa4c348a27f21a2ae4e32e662ac88d365613986c4c99bf4d22b4fd3ad442f8fe2dcf33710e559fa2dc9196e79288fd3a8b79bcf5de5929657e4e0ea28a3e4616f5f08747c8dde27713a990d3f62e0a6c4d626513523d0eab2724e5fa2728747b26561332e899caeaadd20e4d5179cc34a9a6e4e50e284ae156afcad1e24e273d8485cb749092189899849d2e2a90b2d1195824d972b1ff130a33398d341f43eae5960ae6ecacb12e6873d7295512f132ae9dd4c1fd96ef7b9b4257098688cbde9a267191572b1973b0d33126a226225e443a84ba56c2454e669dbdeaa1d495cf48a9539ed0c9d9234ad0f072765586915b3172d362632d4d0692f90e7d212212c943ab4f24cc53cac53c6433d273108798e1dfaa9)))
(br 139
(k 8 5 13 0xf269b289b2e4ba13727273032564dd2efb25276888b19c84c49b9384fd24a4b86975b92a2aad28e4c545818fb19f6334e4e56c4e973651a62751e7785b679743e95a23c7d4e9a69fa581629cd66672b1f721103a5c9469849a7e761b47916e073172890a96ef09f49cca274d3222653fbee2b4d1397d93944483c8e661b339a589d19f3b20f331de632224470a06da5ab41a622654fc4cb652c92c8c998cf4cd17115586cce4959de0d2894fc449c84cd727f3be226369c34172c9a893a17c89c0ccf16eef4592b4945c926650d2a2a7279358679137787d1164d9a53a13e9db7ccc4599e56ddf272b75f2a21de8b0e29f4ed2cb64acff24a3fe564b22267c9c1a51657ea213b134f99e2a28f1ddff335589f29c88a84b2911869922eae5250ea4450ea593e21ab93fcada6fd)
(br 127
(k 8 5 13 0x27ce5a584ed2e062be27eae3de87150d33de7b4540e4a394a5d443faa46598ca28d34499616c3cb2c2d9d6974d286ab98c4c224ada688187fabcf49ec464204798d975f15a32d3e172dd3195e32514632b49e8792b6aefb1457b8a6bdd970392cdc928ee5384dc95ee374242f740d3665943a5892bdd4b24b03afcf4ea0ef5713ef755c8c545fa484d645453c8440cea34cd3254d86320e9709ec464a1521a5126389a7d573313aa2aa24f5259187e93d2e27a46686464478ee79a6b2c1e642546321e4ea46556fda58a689d90bf427ce5a691192cdc888f24dc38b7612971ca1f8b990a4a88aae672b)
(br 119
(k 8 5 13 0x9d212318cb424f33d13a88c849a8d386ccc3f845a7c90a97472d8ab24add2730d45447c45a64548ad34436733527a868a4c569a0fe4d6a30970d1df72724e4cc2acd386ce411eab93c451222a86c9c1d443d2ca3a4cb733296273471e49d7d95725569273ec14e1753a79928a6d6e4f4929651c9d9283fbec4eadcb916f31a6957571ee5164b119ec4c4953a514fd274ba1e44fb4c699c25d1723ecd293a689ba2e6a2735714227d2569d1c93898d327b4127a4f5a649e82930d31ba4ed5e4b471564f53b35848375569bc24908849ac1a69acf55c9c175ba494fd127ad927a3d36264dd130bab9157099eb4e232b27a1573d9c8a2bde4a287490f2cb8a869c961a3dc7b8349acf793aae2323)
(br 103
(k 6 5 9 0x24f3b047c86662634d9588f24b2b1ee6a42445cee22ab09f44438838a7c6f0d24b079d89ec9455c1c2fa4b111622ad530d99bdc2766a0f72b8887eaa50712f2b9081f66aa596c58a5e4b03)
(br 79
(k 8 5 15 0x961451224b3142592ad1a64953d3f469aa33b24a2d9a74dbbaa47e89712e3b9584496c709651622c8f192918a2d6e225755c9c139869c49eb255a15c5b4cc3f8c7570e31154cdc3fa56495a64ad1544c4d62ae5293090c6d39b85261289c9469a123854989ce64efb1332d85b4ea4613156a24a98c85696c9d0894e9923f6de18ce10c6652d92f3105b4ec86263f484aa65648c89bec495f7090b28b9393d2743e9ca222659eaa4444a24267a212c992ab66f031359184d6475b1569d959132232b26b23a886ecf4afd6c6e95f89d464e24e6509396d526e93d56c24898e11c24ee625156a760612e55bf44b9571399c1c648ca0e2326b25b0ca4247d495a6a94581c6d6af8ec939119290d456a33b24b230a64e45bcd31144888c34e224653272633ec4d56f7)
(k 8 5 12 0x1d52e1f4a2564ba6d0baa9125699339b98c93828a725d0b99293913b2584b2656257094dc1f64ad331bec32cea24a6b19654cbb1331bdc19632929254dc92c4dca44d3a48c93ce448ca32584c0c09cb94ba65088995ca639b89e8891c6569bb952e18d2b27644657376982762a88cac9c93b8aa2216ee513d92b4cc7372264ec9df606e9462337276076f256156a393c51c7eb4eee3f442592350a669afcacda34c69a87370cb9bd7cc60ead3075b7cdc4dcd33a85755d0d161cc53a5c444759ec8c3f4ea44647270ea14428d7e1245844dca496135f31cde06116d3151ab82ae631369ddc91a761ae5615692c4c496ae55d732b2ae55cef23698739386918c7381d7e0e8f)))))))
(br 78
(br 129
(br 146
(k 7 5 10 0x1fe47944458f6a1105289f44791615a8b2d839a3c27a2c45c257e20e5b0fad92894a71095bfd260bf848fa9321227b097f9eca5369e447899945365c87b0e68f5089b2e5ca1fc28a3d3e41ccf324a11925086799c6797c722971749c9e24e4f26e52e533995afd1669)
(br 126
(k 7 5 10 0x24f3917e2e67b210cf938a524c7b908529c653071ba3749b4787fa6cb93fcc49489ca1f3b2a290ca6da28e8f1727f1ec50a4e7a0fa9314e0fe5952e2669a6cac5c8fa33cf62730f52850cc4a52e887cc48ca53651428b85bc3cbf89ce4d28b2321f47f8989cc4e2e44c8ca26273138bd2d162966505d23a2c5b9d8c9105a5ae4909c6569f)
(k 8 5 13 0x36a241b5fe7b2622f9215d94b09f14321a5cf6265d1219a8a5a2ee5988bf899c499a320cf47913a69a47b2126e8a12fa4c708cf4790994a2c5f8fa4acb7448514251e94a7e7a1ec508596ed343851248d42385725d17e958bf989764a54a3851e719ac1c2532b17e43efa0febf11e9ba6cc60a48c17e7db6870a3ec30708f938a7192932961f2b9a87f08f899a433d4d174f2375211cd42930d2679ee7a1268f1375fc4c8982fd374d98c5dca2570f21e67a2e8f17e9e93795ca420eb7878424ba93276695fc4c9592b4c60aa5458891f411331ab93bb6c851724e91ac222549395f645c52c16627107152b7445d7e5293d94cdc2d9923dc7d10532c5d1313226295ba109829c452b764e4a491c154d9bcad3f39)))
(br 108
(k 6 5 9 0x3e8e3210d247cad3320e4ce4af704ae96fd4e4ca3f489478711317ea4a69096499f57f130529ad1226299c5d2307dc35179ccdc7b8bf9bc94d21ef0d126535ff1713b092ca6af2b5fc1ce29f)
(br 80
(k 8 5 10 0xd289067994d23dd5649434ca5477d84f2ac349724a5f655d2656870bf2b8ce14c6722867348653d8779177da26672ac45d13339a512089a1e8bce5c2bb0398ec4e5763f084ba4d48a69479b44e4cf3293519e7b1392fa4cda4d47b24c44cf6717089ca2a92bbc20a43c4d270f0da17e12bf2e89dc3c5ac379ec4d331724ec47a1f05899314a423e1f3538c1c51e6649d172e9471475fc4c49c3d339cbf4839561ee6997c0b626715fc94d28b)
(k 8 5 12 0x11708b98838cae6b0f11e8b9332f8e30d13e1757e43c45d933182810d3ea5133a5b261b1308fa69722e489a243ca3c879135fa2c9f2e81ef351ca2ce3072a24666610e9f14a7fa38cf24e9f8384d972a511ec9017e2e43995928b87bf411e5fa6c47ae4da3251622c9bb253f250fa1fa929f441ca5bf4ca690494bf072d84fa1efd32a2c439076983f9741fe4e27e2afd329251162987395845a7e76fd3e965721fc0e7270ff157ea12590fe2fc1ae72195fb0f459a425731878591ac9588fb58ec52bee6e1a4be11e871a43f54d45966266d64852ce448c374af0f5da3c22f2507f395f9f41f48a849ac1df25358453e964f21ff2b0fa33cba790f25683c99e56ef0a241c3fafe123e9055290719e0cead7796c4168633c8f83945c26d2762d8ca4ad0716dc29f0b617cca1de20a5f8786792987cee0e5b70a2ce293))))
(br 62
(br 136
(br 123
(k 7 5 11 0x2a4938ab91c5449e0f35091a94ee33e0e116a95f8a90b6b14dc948c855c8e2a4ec559536d92ab4918516260d313b7a7c2284daa64abf43e7624a5ae66a96792354c4b90eb911244d0e6955cf48c843e424de2b434eeaa1de7f93321ae43be424dac4d924a494da8aaa4c6086289b4588a934c96274d)
(br 69
(k 7 5 12 0x1561215c9feef2b1175fc1cad87e9a68e1ca89496df1315627a92aa59e5149bcf4375a74d89ccc2feee2fe766785ba39131255fcee2e08f08e9f534c64962e194d36f09f3195b8bafe6f0317e4545b13ed324a16626bf8b8ef17e4793e69558671de465faa967c9c6ea2a4ad37548a6cae421a465d548f10e55ae4558fd256cb34aa67b0f)
(k 8 5 12 0xcf9da2b2b48c4653d9d83488f58b2c2fcc623cda899593d91c3ca69138b90710eb16785ca3c71294295126387ccc55a1e1dc2aeb26d47a272710e2ac7796c3d1367b0b62ac5b9c99687588710ef3b88a904c68952821d72cb0635c89bcac95cd57e893485286358a6c16cc6892563f666871562666344bfc153074392b44b3c2d86ebed4a43bbec66727a25d45928a2c962e224449a6265dc55c4d1e2a44e5ba28f3554bed3e20e5149f89a2e8920e18e2626e2ea95f85164b1309b8aa6b4313629a8926c3193f3d7dcdc224d245d37337f9270aba18875895277053687218a9279aa24a697921c23e4f4d8a9253f6263f54d26f1510f4790cac8986d95a461f62ae56875892b23ca3a471344889a1d533d77b4c1459bafe321ff210636eafe5656c51e42dd5162621c2568722db552e5)))
(br 101
(k 8 5 13 0x3fcf727c566067b8ef91c1455a6e5654ba894b14ba6cdd161e64609319c877793f377d8ab9e4a6a9619ec7377f9ef151fe19e95a6763152f7929050ee7991c1c22c8e53495e1c4992b38b949b89323a2e8e25c22e423f492b96565d29723af8b92c45c963474789c933a0cdc2a4870ba9ccdcca8b0e292a722b5399bb953e0632ecf41534d94d4455a9af77fc4c3a95a9c89ad44e54783cc142c4ff3b163350a89cb2b3f8be594987905d3ca2456b942b5126304f3a8d2a9a089341c3aaa4ad38895c540639ecacba2d8651d573350b9328ad3fa4d170f)
(br 129
(k 8 5 11 0x29aa3a2c4ee9b191721626da68a39631356cf44497238a7a28f211534d0b6549c5162434d14a717bcd44d4ba0b6891e55a52c38cac3deda7dcd43c93e43d160f32131b754a0f6650c66796c24ca78799e12787c16a27919ef758ce45c8479272b14e9b01c6573952d44f249d290bfadc84498a92e8a94fc642d82dc64ca4142cd6e4e0b75f126bf90c4c49a4e14b39878534ca9fa3cad16fd1524e6965dc5f8f75d9b844c973a9351fe9b34aa4958ff999379eae5ca1ec548f23da2c5f94d48d337fa6def25)
(br 108
(k 6 5 8 0x1ba93c842ece427dba414ba22444c4c89c16722670713345c4dfa58c8bcdc5b1a6415ee7992a9421c89a2dfa0bf89a2ca393ed317e89bde4aa9)
(br 157
(k 8 5 11 0xb6c951907f2fc5c93835c8d3f07143528a5918a548e0a4960ef720a3dd199a9052a3355c847cd4e241495a3335a681131382a96722325d0d32eae49589b83844e2a8b4e61ea57e87f1273de0f3526c4593e34d1eb922626ec6297136990717e9b7ba964a691255f85f93f258a81f1a69f0ff6f8b89f2736f11e16d7e7917e15a714e53e8bb9445d25b785f26e433f8239fd1799a2e261169f24ebf24ecf839170ff2b0b61fd621fd4a79226e5272568b943838a26473f833e0e44e728920eb92fa2e1e93)
(k 8 5 13 0x136f724649c3f5a616347112a53ccac1e64b23778b17d9237bc54529ee1e52b7fc640feef8a89b48c52c9c5cb4e4a136a51a6b97e94b3ee731714b89a1e4acb796c89913266ff5cc944151339249050bf17f2b9ca241edde8b92369ac4da05d3b8ef1170f82a948291741672b13c92907d9b436a9a2c60b5117e4fb9626164bbcf4fb13d9593d3ecdb5187ce47f8ff415a609f899feb972c947d8cf26b239588f1126d698871fe773cc1eae93))))))
(br 54
(br 80
(br 69
(k 7 5 10 0x7b1293d92c699ee4ae1e3bc4ae0e4ce1f3525833c1c11d7e6792cf64142526582c3c43d07494bebf499149b88a97e1e3d843131879a643e2a3ba4d7e5d0ce225072f90726b0f0be4b5c821c4c25819e570f0cf13a6ce433bf434c7749c957e69)
(br 71
(k 6 5 10 0x6909b708d25d1baff206658ff0ff92cd55632c56907246ff929d4658ca45bc8cb26aab3893922ead0d24f572cb19e3fcea9b9bc2491923778ff55936d3)
(k 8 5 14 0x630bb339072fcbe17e0a7520e84845676106265d7b8a70cebb0bf92bddfe3dc4e65703679ec3185b97e631f60d2677fd8cd3a68ef22eff24234d0919dbb0715226b3d4552133b2c9a833cd5bb8905798818ccf2b0ceef0af35b191369d34ba4250f0cb84bfc91c14105a1c256315569090ee690cf2fe068bdb4652462fcefb1877a2e450ce91cde132b9c82acef69d1467957091a621343256679e9a622890b1908ca0fd9094c58994ce40c82bbcee32cff1c2bf1a4ae1d43b9a43a88b9970f988cb13932c8a65208cb15cd267b190519f0306595bbc445256792594bfc6593526b3d0e32995c3c9c9338ac5c376561d5177f9175f93d67c1e121dc92bec908cf2b12524b297dbfc849fe839278bafda693)))
(br 68
(br 136
(k 7 5 15 0x1170f72f9de3f156cb319762c455bbcff89d1443cd395a4e21c77915522c53b27623cff99a56631f643e7632e6632e56873392b324879deb110f64cd41770f3fe562edde3fc69bbeee4ac95ccc89b4d6220f219acf42f9272db76863ec1fc362eb922a2adba0efa9a8e0fc8f4e59e55cae7b09156939ca49dee4ae260fb9aae499b4cf71a6958d32cc4e1a2862134355cac7bc8e7a69)
(br 101
(k 8 5 14 0x2b44b8ad3fb267b3b27b351319a83c9fc8b2c624e7257263799e87f12c47cd6674d19243d260ff4ba389ccf49c92c7215b3d06327e7ac924ca68e54253e4b0ba7fab8ab2a34d7f882855d5e7aad277391161270f72a0b4d95c4c588f7548ab3dd05a190f20b370c6226b95899d9241d0f4d443cf2e149849c1c9bc4e8e0f2cf0ab98ab4559ee24caf4d0c655cd5ff2129a44e76a3849a120d34d45c4e660fead53456a6a1cc349fc8b1925ded657a6c3c194abb594d2ae6a29679a3bbe571521221cf256913549132a2ff12677d2c1a44b3f87f77c3e8723)
(k 8 5 13 0x3dd1364d34478bf9a9745d8c91fe273924e998bb115a6bec84a56425deada1886c9d232da95c5e723848690d7dce424f5f47c1e767710f226485cabf7092344cff98882afe123ec828caef0963ed7e5d26a385096e9c47f8c90ca6b878abd45f606527eaf5189d356e2fc45c3c5f845879df2b10e2574d87a1a411133957e6911637482a2e562474b19e2fe932b3588b9ac32cadde2cb2922ebf2ca22d2b829de6b20a34a7e2621df7099c8cf17e67a272722ebb1236e927adbec849767d867d3433c4c67b76575713e22e1e22e6a44c8237447cd5c22fcd33b83a4c90a0a4587145d13a8884ab45894756c4c2dae448d3d84b74388a8ceca6cf521459231c5ee84cd60e44cb709598e6ac92522f89da9af71fe26690ba3756226a5b226c93499c5b5167290533e122fcca3243493d84c14cf95a4c574e213731b6c5e7303)))
(br 82
(k 8 5 12 0x9ba6c9b883cd5928f21a21b397d85ca3e0e1e486bec91bfc4d858c555a0f2ef7ea7317a49dc415622fa43d622c6bb0511643d630d9c8a91531311e7f9a67105fc5e2622e7120a3fcee79a483c9174ace30f9d90dfa4342c60a414e33583a4c4a4e23ec5f55b059c844d17a589b87a2c2e51610589cc52ba5937517ec0c0ad99c4ca4a732b7e8633ec3293369c5c8f1167b8f79aa7c9b93555bbe1b1120e3bcf220a791de0ee58bfc91bbcf2931de8bb188f26c99c441e562478bf38a4da620a839458689f888bf81a5c3b9033ca2def25)
(br 84
(k 8 5 11 0x1a4534f2cb1f64da221c4756589b32dee41c928ef030eacb3ca5c8790f8390f4d8d33dcee41cad21234a6c559f65c8fb4adde771fa4adde7188a1c1d43f9ff4d89a221f691d5c67c9e0e1ac7721e1962f6514b7e9770d1fe3ab2c4ac1d65713658589046986d44ce1942da4a71069659dcb13c92527a9591721e22ef252a5bfda64a44accf9ec44568a5cad9ecb0ca869299ac1c1e495a1d2977895ca5fe4ad4b67c961293)
(k 8 5 12 0x7732c1ff254d83de4aff3ba5c8721e8193910e5be064a0a6a4ddf5d197151363a9032de9b25b0929103679df2b22683cf4728ef19f039ece47b8cb77c9421c7f3b8cf10f659fd376170849cf416c77a1e7b25849e44388b32c32e0f090cb21cc59210e43d2b459132274b86cc49c89350e0b0905f9745fd1d161ec5356b07f72d1e2620e84c9652bf49b84e221c21cbb0904b3a8ba1d5164251f030ea459091f6c9212ef43b2cf2ad)))))
(br 86
(br 60
(k 7 5 12 0x2428ab2c3184588b7e9d60621c7f88b879d59621c658cb3aa2e960c713415231dc3b84ae7b0f3fcc645b2c8640c81a3c659fa8290f0f0c63dbfd3731047b2443d03649960a28f250c650cb33d0cb948cb40e4b5d3a88710789a4e1de0a23c8711f57928ef20b3707e874962aa127a3da0e17e8b23e4b031253a9333dcef43b2cbb091361fa929fd161c4ef4548b26ceea5)
(br 56
(k 8 5 13 0x41c3aaa410f3fceb31548fb22eef1f6ff3b99c228773a8116532554c248ba1e287178487749487a4243e6289d943b975c2e51265292927c7a27c0f672774461a24c3d9dc484a22e96dca89031cc592192633390d143257b90f24afb1f6a1549ca8717e5090532d299b83f942bfa39175bc4f2ae6609c4253ebf17e55c44a19389dc9cafa76bf838cb24b0912665851e26a132c7ae17793321288c9424aa193dac6585f27cb7137b88b89c8b54b5f943310932db8411488a4aa972c2606089cc596c91fa073290bb4114b8b994be4c44a513a59950e932127ec461e8b)
(k 8 5 14 0x771def71de41c33c4c8abbcf68b0eea902ae127747931435251092964b5d64840d7e41d2327616d9650e9713226838e416d970d116a9c96ba21c44dfe87a4c49832c4d0f1ca2dfb31127434ca4392524a49646cb24aa1aec2552751165083da95099c8b1424518884a67307119888ea3fc3c29717549073dc754f8bb1fcef2308b50852c46a641d419cccc2491972911213079ec0cbe2ac7b109549d4848a243484a1b5d3a8c47f8983d1c284cf40b65d8494b1509384ce42947b117787f8ef709dc385163b97421f093a884974849d4b6a91232d92148c4f88b2ecc47b0501763289d5d3e43d56e503bcb65d84c559689)))
(br 82
(k 8 5 14 0x48eba27c8991399d767226c7b9535d9288f089128712ece445c94ef3b139699394582dc5c69a567521f0754a4c27c933883dd3f394cc3bcce7b8fd1209f2d974919c4195de3bcce13f277b8fe8b1103ba2c935c96224c492c64a11613e756c89d903364c6670b63a90f44e768b2ec1c8983199e0622c869167726e9098cbb392aa27c49a2c7b0bf309de7622c7755c451211303099a5663339dc4482da2606493892541c4ce424867225e4b031256c939819de24e1e8b0ff8c87fc6507319dcf2dd10d17cee49d316c8194ba18a4c4fa2677a2d5234c34c7f4f8673ba4c26c9998c3fb4d928f1522da0a34cab21f6321e5b1139587792b247a8b348339dc2acee8f07549aa4e21ac359dc6c903548ab3ba5c819de25739878ef3ba2c52c635f881975fe87a6cf2fd)
(br 46
(br 68
(br 166
(k 8 5 13 0x1ee5b12b31865a62637f99ca2926385ca1ac4e5ca2fdef030f65b12b6e931699eed9318395f67f09dafdee6b4f91743c16c4493a1e44606dd2625f2221d527131135f8dd6cadd1625c698e57f8b17bae488a3249df623e0e465fedd05ba49271732b88bbcee492e2256ef26b455c96d08b9a9c51307f99cb6b98390f21eb920683a2a2e63241cef3fe56372562d9191ff159b8671fe1e631195c8e51627f99c962e4973fc4d96a90be4ad1643c8cbec50c4c9ea1f031196e92b16e2fd268b25c1c3192b3bb2dc279)
(br 134
(k 7 5 9 0x6722c5d8ee318934d5167bcec2fa7a11e710eedd19e8ad91133d84790717cce771a67623c9b8dd83cac4ad7e1059b9251713176a388f99c5db3390f73bd3922749938b9998bf17e779dc939ee3f1237793e24ef71fae68b11)
(k 8 5 12 0xff2e43cbbcb68790f3039189f0ce19e066124ea95cc1c3c8574594131858c0ca1a770f9093328e87cae2a2a646cb093a2e2622cb9878797792328e6ca475b17640c698f51eb90c64ad538190932c4e0e41ca08973fa43132068a8e541e272b1de1527981c8c45c3d977521e7d8cf1e41de87232f8414873ca4dde2a7450c6b5a130589ce45c87f984f60c2549fc2e61e23ddf83438a91f626e7f899ef6f28abf0f75486345c3e7627c8ca2c84aa59f11272879095053751e22505434dd3309f1fe27479082ec33c44ee1fe7730ae48cb843b8cb1dd0e43cf21dc7993c267a0c2b92329390f14193c1d16e13966a48c6c98c6ca2c19e2622e1e1270f5052384ce4878ff3bb2c65a468c88199e8b147908719598c9619f5b0e290a2cd39ac1e8add)))
(br 80
(k 8 5 12 0xf2670f32b079b08fd95a1c9b8e21ee67a1ee124a388bf9bc24f221e909a644d17849d51e1c4611f6b74398c8485f0bed321e49d2567c2477883b3e127949884c443cd342f8f2fd21e26e0e43e56cf1faef43aa413d362ed1709b5d9e4376bf098189310949c0c1e64af75f88f0f24bbec998693c925376132b1ee99879929336ea6dfe3ec3ca3c3d8797d8ff2ed1e67779dc1c64e17c578188185f839e67a267171334ac874d779111e42f8f2571151c50e4d43ccf59e93878793f4898f2430ee610ca7e84f218433c877309ec1c470cf47a384773ca4d7e8b)
(k 8 5 15 0x659dc318fb1f695bfcee97109494c64259656c83a4a64c244bb94ee8f0c64785b07fd7c7ecb24f0913665883d35194789377b84ee7919e26a98a4e764248b8185e60709226b99283ba5c8992e9305b849318ca2687a2d960f73bcec98b6443d26495b3071364dcef26f094991305b83a275d1370f45b2e1a09b92827c94ef32ec2117478c865d845b451163bcee4d9333dc81c4e0e21e5b0ee9714597310ee1fed3a990eb9a6887117262ffa5a4c464ca43d8c3bc3b8ca3998a2dfa44d11116256870b68b20e95a4c872524a2e47fcae2222e0e3de1f3522619ecb34d264ad132ed0e45d1325683c3d170d10e49c88cac470ee5b7788894b98cce1efd38881a2c839657e996849c422c87849dc45434c659619e879a47b9170312ecb1da6cf2a9)))
(k 8 5 12 0x93348f4425262465f02516917396c89bafc548c63f26a22c7a6988a241c48c83d88ae4b29233948b0944b743bca22290f10f49927889a51619265a2c658cb4b8691df270cb7fd2c86933c879272948f542fd2461a73348d0f21e6caa4e211e22e1f3b5c8872261932b87a3c1f687a4e3244c5367b0f9583fc2646a9658971ee4b869498cb21c41d1334a4c7aa9929230c73536491aa67732c4a43b9ec92116e11e9967124a49483bfcee16d0f1fe7765ac48787b4a4919de0e1de79928d31233fe0e771ea85ba18c12e8ad31a64ccee256734bbfc1de673ba4c4392b2572724e430cf8b9291972b7fd2d262574b2630f0e264a1ec621c197598cd4c19c7f4990e6910e25ce643c9726d97313c84f0bf8192c81b2424dde4d90c8b8938389899606cf1270f45aa5fa75))))))))
(br 86
(br 93
(br 60
(k 8 5 11 0x227292273308f2947e26df626d0953445936a53bd0c8b9f64251711f130e78ba26819c8f739e86e502ecc4da22f390db430ff23259034c490a941b4be4851643dcf43a9837a3c5d42448d072f9dea53bc144ac26e1f292882dc4c91b9eb248473c3c536435b12b8793981a9c478b60da8f22c409434794345d2c3a9bd43139885b21f4940c819d6133d11e4389b3f88fab88f18c4da1f022a41de0a8f1ce8713a1dd1e2068f4d866621ee77267038494b11e8288722ca588b89d76a73105b81c24ea04d9de0e246ab0ab90d4e2623c91d4c6381cc5021bc7d8eb212067f10320e7790a2d4b25)
(br 64
(k 8 5 13 0x7713626cda3853ae71c248e630308f1cea798c3c564a58889b05b4e9be061367f13aef0a9ac95b1ff2598a84ba45c9f9314ebfc838ef9988fabcac4dbecb68a58ac8c14e9bac94b111163853b0327c844acfe3f6869189fc45f648c3f6636d0be23d5725838e109329e7b3187a1c37898aa48f1be061fc10c82a908a3390d534866d498e11c28f029da4ce4947521d2c224e137892b84ba8b07fd2cce41c6745aa4169c243c530ce83a2c379212f9ec9e9d5083da747f0fe27e9eb84829302299d071fd0f49a1cb71327a8193d9d8ab2273b0df0398844516a140c50855a2dde13a3ac0cdf3b929430a1a74f683cf4a1c54a1c9646f7)
(br 68
(k 7 5 11 0x48c43d0e7bc648690343c36c8e723dc18ca30fa1cc43fe46909210ef2324705b6c1c7b911908f7869c44454a3867a4a51722a39c939e89d9ccae0a7bbbc11e5d0a5cf51e751ec1ed3a4c47529642675086d1ec0f9177799c88a1e872d9390da2dc445488b36a84de16cff13)
(k 8 5 11 0x81a7492837a2c3686f45976262af1314d434cb3f43d0e930ea4f4fd111a19bd1614b92cc4288da22c8486f17c6d989d4bb134989305f2d90d379541cc8244ca331125499ce7521e1dc93379c50ea91253a94a1b46f0be3699c2973f369ee262261de5687817ceb3d1de7e6d829473f44eca6954df0f2427e9c412cbe21f05484de19c44cf6136566f228a514a6f198670cf150f61c25933bbc4162a53c82c54ce414f66f2e9b51643c154df131d40833d898330de418289ec1444e7aff3a88b13f92b849e86f45cc48a9218891315489b867a292e9b51ea1))))
(br 84
(br 69
(br 101
(k 8 5 12 0x88c84908e748667070ea0b68e16d070eb374f86f02d26e813f8d6be0712d8c94466e3f49b9fc2fa15026304f0a3cc46a5b4f87906a5b3f9d67f132a20fe814c5371ce7a4ae421fd3d24b133a89e8329ad3e2633d3fa0489913486da6f94c0c909313786f4652506f899fceaf727a0899e976da0c9338de3fc4c98bdd0229ae53244ecd60ff2b06b2ecc5033d0a197c40a233b9ec84c64f435a4c7293d7ea065224c3267a848d4eb0f)
(k 8 5 12 0x40c818f75fc848b89fced0e5f1151df3d45d0e4f6660debf81892cec566770d8984a606bf087cee1b13b5bf42a295cfe2627e7f484424febf818877b8873984f5df3b4ae1f1127e8b9374449ba962fe233f8988a86f88c8488ccdee28495d4c4862317131378c91317b9bcbf3b8791713b8b84f4fe232122a256ef9e92b5f89fbbc4eedb1590c3c379599990f1caacadb4b49893082859d92549c9bcce231322249c1126f899138ac848aa630f9dbdccf43242486da4a473ccc95a23210f73790a2db3b49c3e261ee7186899c4d7d21e24c8610e811c4de45103988439c44ed334fc4c86757e97f2774f1fa9386f1023797c37cae075f01d4aa6fb4afe4b07))
(br 123
(k 6 5 10 0x10337840c941fc44408ff3b4f842a2237ced0e6b32c466864550f243330fe485fe266cb41cdf03a688524a8788883a4a7524a4fe228791840cde6722a2db2526877659fe769b)
(br 63
(k 8 5 12 0xef3b4f48b84f9f6772527e278f2ef1374db9c4453e45c8b90527132765f87d8a8872633b09b98b9c9da264ecbe939e84c6765b26c2f8b6cfe9689a4dfa26c2267b0988c3c445fe7786b4ac0ba9d4392713109779fe3fab822a1c9b05f43a4c7f884a4d3b251363590f4ad0f11338e724c53cac21e229ba1ccca697e4fd099e84f93d27d3a7d0f289893228793acc5fa17494c2452c2499d37532261149f3ea129d92c0c27dde09e9d4b69f24e26102394752da5d89a429f0849d4f29b818212759e93f90a6c89a4e1ecb)
(k 8 5 13 0x7d8fd2232583a7c779073ee7e41cd69310229f31192679d9132874b73891923446765b2233350895a1ce7538cb22265ccc379ce50d11918cb90a9c848d63e899c450e674d9534ac27ecb98a2b211fa1ae9a9494d95894a9b2b99c4c4367609b114d9f68726252e124f54b13dabc253a11287297311299ec26da5b2a614f2ba690994931456422ae6b2628ac8494beca1d2d0e7349c3c94a224469a07584d1c94c8c2fa767a4287ea0e2536d65cc5022224a64a0872b83a04e606b33a0435a7d4e1bc378a735cf453c841e5fe0da6f3e99d362248ca0e53cc4a9a530927a4e8ff3389bbfd3d2ec843f61e2748baae93dfc7eaaf3f41d3e4c44110f9ea242f88172a1e5d33c4d2703))))
(br 78
(br 129
(k 8 5 13 0x1172524c4fe99c4c116bf05b171170f28fbf849a057f1398d3444e424a444d0321708a108b89a24799885d1e439c2c96d032913e37a4250b867221f234841ed3390d6c1ec5f9bd1622c1aca25b4f87b05f498e137a2d420a28f3c83851616d3e6f40c4e0f3d1174f42feb64d88bb5c9e624a493a522249f9ecac44889424ba2253b1c86d0728910f899c516174714fcc67305121649174a52109093b89db5033d3e8791759e81fc9f2fcf6768198bf42128b9751e1bc99975161214fa667d121429459214d9897423c2da9cfa4cc7f11f092e9b4f24cd372274b4ec2969f89ca45fa4317272606922fc4d8f73d96efa17e9313613cf65ba69f50325)
(br 123
(k 7 5 11 0x7111526a04648e14096c9894391c3c495561df13494ce49687331024643c82da7d920a73140c4e7a8a891a9a8192d5c92a2a15350e27314349ec96ca1448b2628ab2441d0f1ee6270a069b3b089cc41bc37a1e26e14093b28e43e8699c4d16212878a9212432710f238288710530298cecba8b2064aa1)
(br 135
(k 8 5 11 0x1c48496444857225928b1ca4ec3967713998338bf139e9c2811138a91544864a1c9d94e358c94d9bc7791589822e270713943894ce556679ea04fa464899030d415c2e71314391e1c216686814584ad56672dc5593610e812d91505d82dad1657b79151fe84cf666a10fe21a5d4591520b0908a829f4909214c4414e67d36945921b4228228b26d2e84f676536571383a2d421ca87214728439e8642f9414393d839f4a190786b850293)
(k 8 5 12 0x9f27e54d7e9313d40840cae4aa11420ba9f0fa1c652bf49bec2054212b82a4cba424f2ef10232470a049e1c470a05261c43e9de59112114fa225c26d1c28173844b2470a04388e140a4c224c92062a286878b87916e3bd0e891c28189b9e667f1253f45f8d60e424559cf3d0e239c84a864b079582b912c927a55a04595059e93d20e7d0399eb850238a4c0b67b2e8e1107ac90d021b482cdc873bc4260ebf49a8626242ef524e7050dc3057789e9ac5086f36afe0f3b0d645c6b7e86f0ba524de710ba5fa05261c45f8d66d0591c26f3683ea24813fce42ad03257394b20a6f23c51cde478864f25249afd43139388b91790bbc103259e93d49643071924c4e14086f35826a050e1bc19d02879d877a1ca1a1a710e133a0e21d9281499154e5070c93ec95ce0ce9fa0413d22a04ce384de872629da2a21e4a5d50c4e668b))))
(k 7 5 13 0x9d9fc47ccc408654dd3e1ce891ce81479111314f91f4707d40a2337bf88faf85d1e42ae228127c4093e1027f48437d0d7e9393c4c8c90227c4f89337a2447842a974d3689f2d86737a06260fa4acfe36a057e18cf303088b2d024fbdc88a864ecf7658cb50cf2243111e4a192188a051e2265d28665a249590332e62888bf17ee1a1a05270f))))
(br 126
(br 78
(br 137
(br 69
(k 8 5 11 0x14724f055b9ac4e4ce2acf67d06f34a3c2ae723d89fc150f47cac47887878675487b0935b9ad0243c5d0ba9f9ec49adc171914a9592b9c895d36320f65bcf40f6b99ecac81893d353d50cc60a2ca338c93dae46cadd0e65206939271ad1e093b2ccc8bc0d3e0be328a935a149c9316cd0c4996e599f93314a6b2ac9395198c144ad2699a1e1f070711a67e34e962ae5621e62484549fe064c52621d8112643cc44988fa39a542bf)
(br 79
(k 5 5 6 0x55b4c2d85b3fa4c9d8a99583ea1c38a5d56850fe4291e20453a14b609f0723cd703)
(br 64
(k 7 5 10 0xab1562acf624ca3a1d6e6b0ab9c8ab3d9f45d8bb2626b1f4a252c699ad0e14e851775310a7fcfd56532063fd265096917741928b72ad0f9c8ab0ba2ae9aa115620647379ac558a3db6773998c1c818a73f881957317f835cec7d8789329c33aecb31910e456ee1bc879d83eaac879c84b944abb58ab13937a844b9c60e4348b90e2670f55ce4ce2ed031e4f72b)
(k 8 5 12 0x5da4c2dc9da1d0a1acb72ed273d0fe5387f0fe5da4eaf2b0ab1ecfa34cbb1a67b478790f613e7a1a71795a9c54cbf3fadc438f225cf638aadb21bc259e429cde7b0d60d2b929d2b3d9fc5d8d61bcba2ed0517f179ca3e061768f20c4b93d5c9ec34cf66950882cc4690d63fadc3ea621f46f3c8652fce2a511727b030f7072eaed266d0ab3c8fe17e6f4187920c3ca871749899b6499b241ac8cd948a93438ab1f45f9fc5fa0c90b1a2e6765cd4b8ba4ce24650749ca6cc424e1a0be35a1cba67119b28872886b2e9fc2331749c0d0aa9))))
(br 149
(br 95
(k 6 5 8 0x529e4a10fe284ff40e4aa907f37a2c3f8988ec45c766908bd1cd28b50a3c27d1e2a4fe51c8b975164c44c60e8b2952671)
(k 8 5 13 0x1ec3f8d64daa4398813fd3933aac8b91e1bb29ab88aae5de45525152ef24ab973a1c55a1e8a8bb1fc6c8d97f8b94999c64a3c8a1522a52616503150b906d5ca3d930fa684991f0f14e4e43be628555873a9c539565c4933ebbe2b4d3c847d34e72762054192c1c3e90a19432952850d647915263bcb923d930f4393110243d0e98aec23e1e2670d0cf0f43ae4bb3d10e948a12c3470fa5ca4e9a7f85da3c4ba7caf8b94ba149889321cbaa113f7f8ab2964a2eca9a66875cb9e0e2eaafa8e27c2e68f5f9ecec9eca4af8e25d83247e7d53d36072110e19cbb49883d6c4987152ce49c894a969298df43be2a98d34928c9558c953cf4da2ac3bd76a10de4b8a156e9eb90ef3e8871de5d509ec12d92309761bd4f5ca3c8395671458d9069a4dde81a3d3f05))
(br 129
(k 8 5 10 0x9dc9c9eca4376722b75f0b7296b7399386ea6c5ca9b7399c84b5879296811ce52105378b75fd6c5cd0726e9b3327a13d5c94c6ea6e9f3b90cc4539295489f13e43d273b5c8a91534b3c8a519e13e613589f2eae420576a7908a149cdd5fc643e89f35824e76b98c9330b99dcf49991714e724ee7b5f908adce53b276a793f4dc5e0a2a4948a18b9529b0d654e4e1f6b68b5f85ccf5331725293d9fc646789b1ec9cdb56e47c5e9725)
(k 8 5 12 0x4a45d94d0be815085dcf4b973c844951953e5251ce70bf38ca45da323fd365fc9687170b98681e48123d4b252a3191055d87f698caef8b9050529732582a2c4f8549ad172711ebb83852c64ba9df3112998a1c988ef1df312ec35ae52664cf43be7a4f65298c161f3b0b90d21fc8128ade1e15f77c55fe21e5dcec42aae0e3bd190ef3e8d94ee630f23292c1c778ef879538c849c662f4b3c93b3bd192623be2a8cd2c2ee1a5650d8cc5c11ebb034ecb19aca2d730743892bfc8cc5c1ad562ec13679528875cd9526204b973887173172628150c1e4333))))
(br 84
(br 69
(br 101
(k 7 5 10 0x4cc94c0caf82f99eafd8e770f03799f338392b267198192b10a933261e26695c0c4659f0fa59e48892919f3383894cae072115f9989997c7f9f8571fd3d8789897c7f1312f8fe812664ce1e6f2094707f2dcfc3fa630f318988e2350d23ecf4eb13)
(k 8 5 12 0x52c9dc844ae431117f0f1316c92788c4c49e224cd4b8b9651b2871de2e50f3d8790f0d49fa1e1050e5f21e9f8ac24d15a690f22a5f2eacb1989a14898bf4846b12b90a4ec2484a799f3319e9319e8121824e63130bb2109e87a1cde4cc5c813cb65d92cf41bc9f95c849e933378939bc2fc3cba4fc934fc4d0b0702074b2da059e33cea136a1cec4da874b14ba1c5c8892f2b25617d264ceb3074389dc5c9e85d3bc449e8cf1cf3f39881d6e9f079091125ca2a7a0decf4a6b627b612235b9f894c3e964449795c0d7e43c2074d87ccc99a32a1cfc0b9b5cce1e24d2e20d4a6f127778c91265f8790f065868d449a3283ab65f9fa1493a2e45d27ba93b27715435439fd2e2667))
(br 60
(k 8 5 12 0x871561fe81a264329e56971de11c8308eb69074b2d88999f4b35a4c7f90749c7fccd2e1fc9329e1e464a5ac68bc94908bf92c1e069b10e2269490cab4b86f10f41cdf3b05d21e6214a5d0ba7390cac87a4a8987f1ae574b499c44989383853cac24cbb13039a4cd23ec64739139d895b9c4d8b73b256c3d367b3187821e733586f0b6a734a4c494ce19d4e9b81a1453933419130a1958359cd0a1fe264fe970f4989da6624c7f9592b12b3fcfe970f11927b21a68909fea62425367ea5bfe53034d88cccc94c3c43e9b030a39373f998998a26f33d7581c84af881d7d7537c4d2ecb)
(k 8 5 13 0x39a1c95d848792981ad644e874b126a589389b2c1fd360a32b09b649fd0e13e419fe2685041e265b4991320eab2264ce0f2b4b88985bab9fc13e4996e2703428175334bc844f85b24cfe07f38944754bc4d96430378ef9dc4c48439d34ba43cac9092b0ea37c4d2626d0f6f0879584adfe93106a189d2d761d489a5c4ed4b0ee40c84ba252ff35a4e061033fa6c5399e41a5c2849b44cba296cf35a4e4e12b8792b7fd2c87a56196068526c55906196771722772b77a84819ad261f5372124a41afc4a4633bd4b9d85cc1e5641d7687b184129c8310d099d367acb898bf04f65c4cfa065cce0f21b0a5c25d960ba850baa1d2c388eacb8982573d8790685095cf61e5ae074b35a4c3a8ab928ff1967f9087f24a494fb035fa6c8788589a962530f44c25e27572b294c1e760baa121a932264f6871195a1e7e67)))
(br 82
(br 69
(k 8 5 10 0x2dc29f3b9285c9dc176872b14244656d37792b1738ca575f07d3d93b172a3a5d1f4f8194f1ac4ce4ae712e792e42e85f3ca860f2113f1a74f81853e530f9895143c92b4dde142a88972dcee0e20f210677799315033d8d4290ca6570516e3251e938d924c276d99f8a8cee1e679881f5925089ca2ec96ca3c3651f0f959650d6595724fcf65b0f2930de1bcce2867990a86320fb0f1720f33910347c948a43c7b2d95d13f0390b7443d266984ada75f1270f6c9be0f13)
(k 8 5 12 0x26c8189ca4ac995c151304192c814d85f92d26137210bf8c89b28f31243199dc0c4989f9d8409ed371704097e7b47c4c0da71498e72fcd640d372b3fb4c44da60da2ea0b1744cce103214d83fc1487a26414d3509b526bb262446562db2916d94cac4d9537f84dd967e136dd3ccce0e2524c676d316d959fe0f747a79e60640c81840d2136c95422848799cf24442860f4721e3bca4e32b5f8388790e26398c3c27cde5dc1e0a07b0c321509d420db22763da8642792564ae8e41c5c99666710fa4e4d3273511b249c1cde6d2225093f272a190a04838d395a7e2697))
(br 80
(k 8 5 12 0x81a625b22e98d2c98a1c4382e8b731cc67f1322644e561270313922f4538cac21e2687cc57e8b0135fe8f20e7790d0208f9ecad4e1fe7521c11738974da935f84fe2623e0e8112589ae43d898cfe0e2571749883a4c4e52b24b4b89d1cd2bf458ff28e4ccb98ba1c7f94e51d0f3d09f04f18d028f9983da1d7209894d568153c4d0ad310f9592624c9d88f95b4e8e1952134e6648413c799598c09ecb899130db052ea3292b93905909e6627553903043a4d17130a9c148749883a1e8f2b2264d810cf69320e89d1e56755fa5c4c5a654cea28f0706d7fa4d1714d4ed079888f20d726710798a2cba11e06d49cadde671dea68554c5212ea2e0a2420aa752ea040d21d4ba8f20cda0ceff25c369213aa3d02d322e105024ad3121f0738a2e26bb)
(k 5 5 9 0x29c4392106593e7f134f84f93e4e21c9f45a5c92a1a4392b4959244d4e44c494e28729d2e85)))))
(br 101
(br 84
(br 123
(k 8 5 12 0x10d11625cfe25c224ba8ba68a721e8b42cf515098dd49ba663fe629b0c69ba2c25c8b989132e425d3781cd4ab89b25e6b313fd34ba4fc88cf61b1927608ba6a262641c4d9311c5154b9332da972ab3136d342ae667d9a85cc44850898887fcc50aab09b42a0444d124c4f20f3314587fcc5363fd025d13b4b936113a698d0225d567d9ec84539334181e5ff3750d3b15f3f93b57cde2ce37a964f67ccd360d21fe121dc750fe3b9e69a5d29a9b9070d1067d45844e426d07f36cc4a18cf9993c368faab13f8994f29eab262b3b3e6641a041099accd13279d52f25)
(br 135
(br 158
(k 8 5 14 0x12b3a9610f2419436d3686d25cfa10644db41fcf3314346b4d1022067e212895889da6639a4cd609599d629b25cfb11041425421f4794d8b141c3ad343586920a126d49a144cd3b77881098d34a108128db45e89047c384bb6996560659ab3c1ae62b6d34e6194fe0fa6f0de4f0ea1f4799984256d959952667212909094642564798a04f27f4d81f4ea2634d3f8794359e4f2121e59e1e43ca132b29b3f49db52e5d2260ea6b0d71126a853e8105027f2c21ac8998a6a2246ba69d4a18a1c86c24ac27820a265731a686b88b3cafac664a0e2c72b179959212adb69a486c21fd5588cecba8b)
(k 7 5 13 0x89c8c45441d86433504d9165d8a845c866a20e22c5d8ac8438c4eda7d2269988527f132c4b0893679e65620f219a890bbc226da99cac58915909cc2272b389fc8a84ae974558895c56429b22a33c8acfe42971198a88c889b6c5642089b6c56268b2e81627f90a972b12e45c4c44a43353ed34174259b49f9fc37a5c8b95884b3ca6a4d630d))
(br 129
(k 8 5 11 0x1294d92990cd42c6b667a532509f9fd624c445cce264d64248444d4b9fc94da4849f87f45c94fb4d089214849fc408fe6b4f83fcfc3fe9a2123a9fe4a794d87f109929e52e48490a144fc794d879458794bc944f91626d63113e86b16d4498cb68fc1fa263291372869849fc9f93f1f86f06f909f4ce0cb3f0a2464ca793fa6c0766f3c9211d495b3c9196d959feea4fdb2970de6c8653f832ccd9e1459fb3cd939a2cbb3d)
(k 8 5 10 0x1fc8ac844a6430712b8681027faf96cbb93f373182da7c3c83ecf4b67f3ac4c7d86d8393d088c8e7afb16d126a39373d95c1e4213c279fc279d44f66255d3e29c9e0bb153f8b49e8929d68a27a753fc26269713da78fe0ee4f86f4a5171527e8ac8dde50429f3db19352a73d9fc841bccf3c89eb3e428b8390d1092ae7e4f0de4f449bba521bc49a7cea8b0ea11534cae9a57d4d8695f29b3707d4fa9b5927f119e9fe2733))))
(k 8 5 11 0xfa1f606b91054588b4f8f75592124a89cf4a705d90831cc5ba9ec3c55bdc8b50b644a41e59f216e882b6443cde9306f3c9ee7b04190a0491881c943cc8e7a41656753691333c89ccc42cac9591399d0c4e626dd1f643e5643d9e0f30744e6644dee7d55899d0c21e1a115535ee6d64a1443889c85257b9f4888fb40d132e9211254867f0720b0312522e7e82c4cfa9f0832e87b9133d9147b8e25d36a857297))
(br 91
(br 78
(br 129
(k 8 5 12 0x48c56cbb2108122cbae14a4478811c5292797f35037a973189a4252c4dcd2bf13f83d9e524a51722ebf7283849e5fc1e6a27c38ab61c6fa9ecc60b391314d9f626c98cf47d8712976b98afe5207fadcc417f5b93c162e262bf8c883ccc7085fd6c7954e62712322ec9b98a9e421029f24c206da57dc27f08f37aec7f8893f93f369ec4088970a2c22e7a27c8b98c16274d0e226c8f2885308f4dd6e2e39d33297172792914473c1c1bcfe99c644f4fe11e51a69198b976264f49b82869047946133d26652c64409262ed1f0720a1467a09f236c8a5908269025199a6cf245c1fe2f5b127499173fbec24cda0ba5113d029b0d247921072d938a2d7f25)
(br 153
(k 7 5 13 0x4643f9e43bcca8724645ce73f8871fc43d261df13739946c8ef73a2473821c98a4cda652273d87ce473a3325a59ac535ba14b37273498b92354c83a9b3f9ea6c45d1e26d02465ce1367910e0ce9b3c9b41c4ce41c872fa0526bb20e45c389ce1b35ba0c1e421399494d2ee7b0f17307438b5c3c648692e47132a4c44a7a41e4ad924a2bf3d70b9e268b)
(k 8 5 11 0x434adc1c7f143498d621b1729d370f1ce22f0f4341ce794dc947fa1f07368e110f709e4871ce9c90f83c8502bb2422425fc5d261e484cf4908e13f90f57242205174d90ea126e709399493d77921273290f25964317242ef3385f9c5493fa4e1e1029b0ff3bcf243a4d76fb2a624e964fcbf2325f892c64bf8ba0449a7c7dc3cfe46443e0e121a6cfe7a8f05d20e6920e81369ec0e30f4083c9433d21f0736a4d761721b4216a70f3582e994bf388bfa4a4c1febe4a5215f8c2ad74d12949d2e1ee71055ac505274b9ca8641d259fb651713)))
(k 8 5 12 0x40d3641c4189eccd370f056e4a5d9085d9ec0d4227e4f90f0c7136ea94fe41d0324245e069f24241c1e5372581907898a0c844fd0f8383cd0d1744c4dbaa545b641746d0db218782ec85fe065879b448e0ed90db116e84c6428999c2273f9294744e6241d130ef15999e44ce2624303243071213cc8cee24a9b13187a0cc73d129878fb1b3258b899a47070c70f9e84d98c3cc3c91a1f17908670892a8f28189b742671520b17a693138877c5c4960f3d0a7a062e086813cc8477c16c621e4960f3d1ba45e6291c8492a4705272928e2225ba41d219e90722a9ec8533a6c4e7e6d5083b242485069b24241c4dc960641e268b0ee6c90f45c9fa1ed91258bc46420fe94a24272493fa5288a2e26dd10544c354abb))
(br 131
(br 66
(br 88
(k 6 5 9 0x24a7310e45d253fd26d3266368f711e7bc9e4a4842df2131ae43bc9c22455c9e2610f2b49d475c9b67a4ed2b1ee6d21c3de8a43c961a97)
(k 8 5 13 0x4e479226f71ba4e41acda8f8987923d42d31427084ce63253c90f13569913879bcd61ee6b1430f4390f1f51605a5b0e239d5c99a1d3e9d0da4387da1c4388f369d54208643cac2dcec28f213190edd02fa3a674d2266eb840df33439532770f7baad2e16c6f19e692428683de7f3b2270f34a1d3ab915b9095b7b923127989365cd044cdef3592822d03adc84486b6f704eaae664ae0622c4995f459742ad169f8989b22c13f5799aac459a64cd3b55cc5ef25a685b0755c93f6cb4c5c822cdf4d6c855c9676f78689f28b2109b3c89322c349569d0d36cbdc8183edc68a5c4ff999e428a5f69cfefe1f4aba12d364c945591620687a2dee22c51e562ad2b88cfc9d87d9592b69b9d0eb912b4e82f9f487a566b156a143881a570f498485b2819a65f1a634cbf3f05f2e8b4ced270f4582da2c934fc4e7aa9))
(br 71
(br 78
(k 7 5 11 0x4941a4ba439314944b9932124a12f0390974873dae47385f9bc611c64e2427b5ca942e8558187949891c1443e0a5d14417e467934aec1ae069f10f349b228443e0a6920aa52e845d12a53590f0678ca6d939bd7e8b)
(k 8 5 14 0x1b44fc865d0dd414de0f6dd1134cdba6f90a94445562226cb7505103414b9ae8a3c0ca7b65bb2152840b745d1339e929175bb1301b64b3531afd4213642484c967a27a6d55a84f2d32564846d09dcf64abf1ba899115fa94848731ee7eb1a3873c4c6e822cbadd89a94536565584f89ae49e9556ea8ab199a5c6e86d34899b74349b6221b4770db115c87912582954909213b90f45cf4408ea2e84462e5522e2ea2e260fc38b64f2dd29a0ce2f85f9f9d491c5c8bce44c67a17498cf672790ce87875252374eb436993e4234d232625ccf49c87b21e91a049e1d491c5cbadd8984d50f2ea2c9093b92a273f829b542bb))
(br 56
(br 78
(k 8 5 12 0x6d1ce7b856e56735fa045590342490bfcf62ac5585d496427b9bd522fc435ee6f1762e97efb40a5c1e576528ff549351ac3fe4b1310f33e6abf40a4c5f886c9d0202da96465f893ca6433502dcd44b894afd172da95032581840c95b20bf242fb9f9cc5fa5d269f22687a2e43c9aa06e6226a9739051c3031cea92d9b2212692ecd613187cd42acfa48663250a14ee4e4fc1ccee4a6c8a120acf879a57e4c44c64f3529a84c944953317f538b90f21ef71cf2167aa42faecba8b)
(br 69
(k 7 5 10 0x222890499f5729f10212ebf3d8bf6989590c7926289aec3c89f89a0a51c49656d934d7e6da682068a5586f21d732109e878879253493d7255c4dbaa10d92ec7621c4339945194a293c43d7f2b9a9034448890c7ba4243cd4fa1b2505279dbde1aa9)
(k 8 5 13 0x6e926a1126a50dd0da93529211e542bb0a14389fb4c3fda639a26849b5260737b9129f0ce9306d399762aca17ba1e6a34c49d561568921e76f786aa41e64a5d8bf4d539a385ca26bb99844ae53e0e69a87396188a1e672b548e11f624d5309414988bf9285fc9551338495f6bf8492524b3b0815086352c0def351424483c974b22e4fb4145f921998894c6a26715654bde6b4d368f7206415269f2524a68e50c9f7b89f1213de6b03aea945590e40cea1fe89cccf7218ab484f7378bf0fb5f96d90cfcf79aaa4fa2569faa45594b050a50ca9f14a54c9676f786890a267d10eab22690a661ec811132fabf215da8449e5222249928935f87912757157332524a4be4a6574790a95ba97)))
(k 8 5 13 0x3f378919b526b113624dbaa50da17e6d9e849bfdbaa104866a5f25220689908da6f5287727a5f1139e86736afd422624fe4a5d139899391364a6d1252f93b379130df036ea95b28b0b91ef0d3754a07911390cf4bf3f226256939ebfd42bb17e1ddee3ca264848997e810ca796e8849b51113b40dee9b0ff2e8493a8ff294da4ec7bc349a3fdba775884d0a64089a7912625624d3b29afe7a18c4257e73269b43fcb11b2bf9e82057f3d0b19f9774d36c4c70881529137fb75420c747033bfc3fcc74736a8451d4a7d5ca5c3e8797394244c4d8909ee9b3cc954a1fea15d82397433dce875c82f927929e42d92550bdc4ba427b90d09b98c9672a50ff1ae4a484be6eaed024946c9f42864222721366725f09e6f1035cb3d169d))))
(br 136
(br 66
(br 158
(k 8 5 13 0xff7baac9d909958318f73b0ce87caeea0897b9b592b9087cad9e18d450c70f9d9454ce1a2570d21a67206226562072bc7c24dab11eea2b643dc7b8359f593130daa15582da1c3dc8f36b257229c930a19752e499fc4fe2699886a5c4992e7f126ef958973be76256ef27efb25d0e3bc99bfd566d58b4c243438984d86b39e56ff1264f8a8ab33f45c4e6626c9fbecb287d27627cfb45918892136195bbc2ad7199bfc21d424fd160ba6d4fc4da611669126b12764859e4f81d99d36459760613799841cfc876ca2c81843b4c83998a191a6c22721458459f5933b043c643ec96664fe4628626ab7b87d2acaacec9dbbc224fa8cbec84909778875c8a7326af2b13b8c8174f79d99e7da1a2e1ea9)
(k 8 5 14 0xfb0ef4968a5cc8424c4ae06565f73f09344bbda62072506787903accac43e57274bac44f8b172c4c50da6226260a69b5142ad2eb992bdc1039295642565ee23250c96261fd0f1523f23c565f69587ba333b226accae4e9758843a841ed2b1de4e02f69d1c95ccd42972562272549aa5725d22629c7b8ba975c83792b64c8445a57130de1de8b1064cd577f34992f754844a4ca9589f469955051558fb5cd36422669712baa919b28811a75b13e096d31451333a6aae26dd12e27f2327efb6986b11f3314e4bae427da612b45cfca733aa6261597d855c9c9ccfe269712e44c49bbe8a2b2970da933f877a4eb627e9799b4d62152d91625c8b130dac589ec27ca913e54aad13131622255221ca727644d56970fe9b33ccdef0d))
(br 71
(k 8 5 12 0x29c2fc5f9ecc6a511322edd52b641ecda3754a40c2867a0f6a1a6cac9e2073b1fe8789aa15f89592b8185ccac3da4303a69334f4514c69ec3e765d13b8789b0f73b81b75622845085558d341b5422261a0daa10aab1a6caca39473dcec95a7e1f44f4dd40954849126d99aae26972123747d5f855c4c7d5c88789abf0da5f884c4d56d35088922e4f1174d66e2064add0d9495ba1fc566566d86c4d4a8b043845b762621c90c5cdaab448698ff45d026d06d699258b974485124086f3742adbb3d36c4d42bb)
(k 8 5 13 0x6d40a6c3692618dbaa506352b64448f71de50e26dd226935280cf2177b7437506610ff44da63fdee44d266d50aec5581057f3b1f6104eecf19444e1a55c824d09e92ba6a9c826d0ee3686d9e849c0c89c9dba55588dd1a61bccf8189fcadfe49c535fed39089ecfe264eca77b9b5423dc3bafcab17e2fd3f899137bc3431889aac5fceeea0bfa3a04aadd52a5c484dd17613551ddebb6e8f47788bbbcf70df13209b54237486bdc77c4c778d3233136ed0d4a8b)))
(br 78
(k 7 5 13 0xa5a1a6d05fa94da45c5c2ecf21175d9e4a6ef0a2ab97e9089b4244dc8666ff0e75c845ae4bb3489f93eb90a10de6936aeca60e2a50d2bb12622d0a0973d9b5ceb92122ecf6a19585d27c8b8c81bd16a15fc4c5c852b65160bf34b653e06b28ae4a11b2069144f6b927ebb9e87922e2e4a27b2ee9e530de13d42424f248c91ae4a2296972b20a52a6c2ae6789b499748b99e6950afcdb03)
(k 8 5 12 0x10d7e52a2e26d90429433d27b2b13684ccdfe2c49094ea11929eb64558a5142a795917270b945a760ba8b8c90d29ac94e6573389a5c438ff119a1c4d0a09e9b50b13538898fec921a7112b89886cadceb95281de2aef24648666ff2321d49f17415dfe1ecba424826d9e88b2133d0866d5fc4d42d30a5a2e82cac9986d9ebfc708675a4ba3fc499ff3f1ba535219fa0451d1634ca5cfcda419ea331350aec25c3d9f54e174bb34c5d85cb4cbb9e89ac849b12e5d99f3d6e8dc1d4a76e91720a8baecbad90a78991729db225c82c8d7629cbf8489b29d4b1267b0f663699b5421722e4c6d30da2266d5089b0eadd1f5a68b136485ba44c82ca4fa5fa5d4a10a91a765156da697427b756303)))))))))
(br 136
(br 84
(br 46
(br 158
(br 69
(k 8 5 12 0xa1c3c87bbc97865cfdde46dee430fa49837bdcaac3d96970de10ccb408849bc2187f65a04c628d568910fb18b6112359548c93e7d2560865b1686590f2d9f48f71103a291317e6632e1f3b318a34842c8973e885398bf136ad40a7643c4091e57252422167f134387d22421d212fa26a355c1c0fb25879212430f9d88913732a8c9d937b6b2c429ce84844b2c3ea167f0f1ce8ca1232e1a90c1e664cc5ad3bb6c95218195927f3713c658d2acc363639c51cdca69cf0f1464fe1e32e663bc97b2e12909030cb3e90b0fa48b656cf)
(br 159
(k 8 5 14 0x970ee4ba6c449034ad0a1fd969f0ff050a14c7130d27ecac449253fb2d3e142b956442ab25c94526028c3e56850fb590d21fc7d56cdc34907c087d56c941f4ce3dc933b889144fecb4d92b24c2569b40895ae51224c7ecb4bd344987dc947d90f35a4c1a48795e4a9b4290307f87a4c7b8f749432a570f3fa6c0a67f36816a85351ee87a6d022132b4488927cfa9765b3c4d93505b3ba6c05b1890c8acd52e0e44b8ce434d9f47b9154ad2e896590f246144ce53dee69c944d64a9f02dc264a0f7679dd7289a850aab1262e47da4c9b8786950833c52559f40bed335a4c369539b86d3ec498fe0ff093685b67c3c4dd231d94f559a6f792a6c3f4b2564fb2f87719d9ea1428bb0fa1b4fe4ac7ba6e462eea7251762d828a04849b43ed35370f05b44a855a87)
(br 68
(k 8 5 15 0x919fe4bc0cbb2a6a287791319f2b83a8eae26f5719ea79134eeaf212762763fabcae060cf839fe778633fe66a31723ecee2e65628ddebb24224e6e55cd995c0ec66705b4f93b26c28a7c899deab428bf3ec3187d98e42ff21a95c4cef51b4c4cc51bec8988569976ef97851d8c43d9c25c5d9bc6714a865709091bbe2a33ca9cbeae226ab1f4b90a15191e4232d6d0da2ad0a632122aedb1399bdc4d88498d134f909109509092da7d5a27c33a6c486aa9765833ae42d90e4dd9f095189b256b0ae417d9f093fc6c4392e32c4b93653633033bc2ee9328d9639d363bc8f2b338bb2da28e6e5b596633bdee28c07d7de3d9e631965c8b967cae361972b2668d9492932f95b3e130f)
(br 75
(k 7 5 9 0xabcac5c8ff40c87cacfb1b29a4bc4d9fc8d8b99587769c34da1eecf2aa16cd990a5687089d264212f179de56ab3ea8c1367f3693505567a843f4ee3dcfe9b408219021fcec43d1b21ef79089f25f2b21aac7d9258190f95b3cfacb)
(br 103
(k 7 5 12 0x243031091091f69599cd6938192b52497a661965709878908fefb0faab0634385cc8556a11094dd2192a6dee12131a568714219427becbe9f12b3fa6e36851358d81dc9ef71ee7d0556570f8d9211ddee7f4d81fe570f49b2c3bcd217e3646c8dc0c878579bcae122126b21e21f0995a6cfe0d2a1438a18bf99a0648ddef71369b90f95c6cfaa3)
(k 8 5 12 0x17e871ee87843cdc7e9424fcedf72116b1f66e4be86ef1250a346d3f377d869977257789b1f41f6ee5587cac2acc619d9632c7ba7d020b24315642606a32568492bb58c931a6c42606325ee9f429212672b27c0b92899e570f17687895c3ccf3b499570fb2fbdc84c3c26da618def3313b466ae26cbb99a8c99c34508f74fa1f21039b4d0f3190f5d8a189850c2490a67412130f5ccad0f0709f4d90a44cef43d261ee73a145da4c7e27c909def72570f9d81f53f6b0854fa047ba6d5613f1b1330faa36989797e364f1def71368d92b5dc3d0e21c5da1e9b27c998a389bdcff23))))))
(br 126
(k 8 5 14 0x11520426eaf2f12617e1ff0390d6d2e1df578acac526562fd134b8934ed9e2772b8ac9c7d92f1f6561ce93528a31dd9f631499594a1f69f12f4ee1a8707f868fb90a6d9e09baaa27210e229e71439030d14a408fa2429b558a143cad2f1b0775c83eccf3ea26854f87d9fca1438cb0fb39a266510e10efb33a84466269096d261cc439564f09e4d2c21fd2b89b2c908becac40c34a2c6666242774988712b1c9f6c21f41dcda932c99c40890bed132ee9dcacfa1f41fc7dbbc4d962ab2f10f0d0aaa1d7f1317d998bfadcace2434b87f0da690bf958972061f61e3b9999c428da25d210fa5995d6c25cfacb4dcfc65a5e1493ecadde4648c97f1315639d0e8c84390e267d4b9032666924e999971925e4bceeef6791312b4bdde4ae26310be77864d265e0df19899a54a8b)
(br 134
(br 153
(k 8 5 12 0x484bf27e2fc2e512853386551cec5f890a2cce485965148b51b3c1c68229a979089316c6f25e97338bf156bb12b438504ef3b48596979f88726aa0822556710d626e4a87a2cbca690ebf6985b48455a42bb034da45f8de5f4283793c6ca5ce28745c1c558a4b3d36215a62da5ca24721a64fa143ba5c5dd728910a1fd3f65a6cda4dc69a9f2510b6d19e5b42ca9e53ed325839a44fd4f4955635ae50ef727ebb8bf2825deda89a492b2b4bb93b90a26b62b456a2437aec5692e44a1e9b13)
(br 159
(k 7 5 10 0x22469a7690a4c2765665697a393b7ba1c43a2c485123690324a9320e8b2435ba288bacab433d214b89f1ee9b1ca9740844cca932462e64a3dd9e44cf79da5c36a4225dee9b3f889cec25e7738b3d16cb2563f9138192f20e87698399dc694f83fa42f71ee3de435b4d91751c90d6c7785b819218da56cf2251685)
(br 141
(k 7 5 11 0x10f2f27ca513e56d5a28d7252a241b5564f86d22546972764f8f74d838c851626ebf1366d0aa5cc850a137429166511644c0d46cf17e246e5328bf17e0be69729966e0e72fc97a68cf5dd1747958b91ee6d12ecb9a844ae4a514834b9439e4244a16827f)
(k 8 5 13 0x77a8c91cbc44e4a1be5f6f26e0bf9dcde4a28e47030bf9b92397842c9483cbede26f23adb4c9d94d9584d8733b2772b338a79473b256cf4584390217c77ced136320e8b5d92f0a37783f4ee5f5b698a0a9f2f19f372da2b69a1fd2e26f6d6794b3b7bc84919362b47ba6ccb9b9479589192141d3e59d3777d6c4f996f71f85b48d2b26e2e13e95b2c34cf736a4a8512b518a3cac668955851dcc2052ecb12f72c8ca6a6ea3cad9e14628d2f83d6ca6bdc67a4641c16ccecf499233dd361fc814b934367224bc9f1eea31ee9b428713bd12246e53bc32bdcff6b1ee1ee3f51a967626e90b3c891739d91252bbd1727))))
(br 86
(k 8 5 13 0x4654d12bad8bf43c97bbc93a4713a292b5169a8909f3f8fb4390f34d09a98bb1cc5d85517e739993f7ba1c5f88739a2c379216994d4ac7bbed0e6d136811a63782c82cd3666631ee87219f60e17699cbc426ae9fc4c4d9095b50ef791c945187f0a1278f73fa053618c7b9fc50a04699213deda894f84ec5a45caa3fda69fc852f49895c1c50d2b878ac969a39474fcb6ccee3218398c1f4aaa92812f90f2da5f256ef44c5d164fd2313f91bdc909214ee4b072824ed174fe4afb09bbdd3f7dbbc22e421ce433e889848efaccad0f15)
(br 166
(br 101
(k 7 5 11 0x329f4679a42259e16d170712b8dbfd0f0b68d84fe4b0343d361129fc3d26b11ce9f8ef3f94544883a5c8b224fa22e6a083a1e9b2aa0443e0e40d0f4b9f464cfe4b2109722e7e7293f396671315624b7724b351334659e1ce1eab17244d253e913449bd2e204819f48190244c1cacc65365248909d9946f67bbd16f7)
(br 81
(k 8 5 12 0x2db3316d99c5c4cdee49f0e3de1e49c93c3ec222c909157b97c22e674324f55b4cd4818ff8d8a7cddef1910f3fe6617f3343d034588a92199bfda60b22fce269728a52666cc843ec0c5588723847728429febf819a5ef2524a93892cde065243b8f7438a544aae46ef1ee7fa322157e2fc8972c4c19d9e9081a6937549410b5734b960649c678b959dff1b1a7250698db968e0ffa4afc878cf2951669c94acb96662946797f251ca3bec6112a514a8b90c3e2b2b)
(k 8 5 13 0x4bcaca3899afec33f121559262fd0ed310e4fd2ef721e43d6a10f0f6c89fa276f0b333b4a2c2fe6627eb524aa3da5214586d43c4951613cfb697bcd417c2aa256240d0f21f3f2764eeaea1bbc33c891f62b2b125959362569321e9b3392b256b99f89ad6d2545c1e4204db4dfe4fcff1170367c940873345935ad9030d33311699b4c9988b9dcfe4b070aa0a192c1c86021a2e927d1173722f2567869db5132b5f895ccc458bf99cfc459332fb4c44b962611224b7f3eaac89c6c8d8860de1bc86878389bad55910f3e9641bcef49679128b1378c8cf1a467933558a37f92a6dee85)))
(k 8 5 12 0x8713badc8490936a504da1636cf0e7ba855d1c8da67775285fc6c116a39dc0eb643d7510a6713742a2d9f2b22e1217fa8da61c4d324f750be38afc4fa6721459332ac908e3277bc1c999274cea64ac34ea73343844e667ba7e762a6ab1ee28c8b5fcecbe2ad331def7919551ee4ed164ccf751a1caa94651513998aacd5eeab4b822e77270e30326b331559d9de21d759abdd9e2ac41e4e0d6494d8ab4589b0b631a2a8d4b251375fa427b8879179290f9bafd21242f74d8875652117f0f242f74585f08755bec9ba461de762865f839370fef741c45c3c8f211a6a791b27e6e28f258385fa2e1f2b28627e564ad9e4ac8b43bbc459492c325286ef2d84499c41d16ab266d3908ef1de5b21e33aad0e0cf4d96ca2aaa6521ebf9bc5d461fc4b8fb112ef2d8aadd66ea311622e763be6ef7099b9d5626c979dc859715))))))
(br 82
(br 81
(br 62
(k 8 5 11 0x19cc70744c3286533bbc5591bba899d25559ad4c16cc61fc632eab99582562931994358b6458adb49b8961ac77becbf2284ae064b248fb484ad85fc4edb172dcb4236537d8fb2f8f50cf2b25643cf79a8864a4ab2f8c4969715b5f91b878bf2370f948f76788dc3e2e14d33e568bc944ce5a19f2d9bc64698d38a82dc56da7ed24d211709b497f8ee5b206536a24dd25969eebf31a6c89921879378184ce2e691219998c1fb33bbc4ca793e33cb7031fa8a85b90c3ee21948990dde8b)
(k 7 5 11 0x27df72904d94d6c435f6434fd8dd2446c56e1a4da487dafce33b10d1632d2687b2521a276fd0bb97c34ce4bc7f8717da5c9d8d655df66596a4c3284b49b254d8fb1037d8651de361ddee9705714a6cda3ed0f157969943dd297da5ce27f10d43c2fb247734a2c17c94c5cd616cee44c77b3cd90af3705ccec7e0fe526b328ef1442d8fe25a7f589961a89))
(k 7 5 10 0x237670f540a2c4b93f1bd17130864d9ac43d064b843e368348afc35a2613e817b83dcde3de6a2fcf7a6a5cfa1ee9f1ee1ee6f3ea5c93968378d3979ac4b88955bde1a27c958438dd9c95c4c219ac27d2225e94bed2b4bafdfa71))
(br 88
(br 101
(k 8 5 12 0x631ee3dcde879b448c8cc0cca0c6653987d0b23ec0cdecf13d678869949d9b4ee29aa4c3c8d91b818653eb3cc6a31fe4edee25f0d18c6f24639cce7d09e818387f06586a0499a4a9f81be6e7f959f59e46c6f1060d52ba4c3c37a0e0ff2b87cec7f8929253e965ee4cc37d361eab07b94cfa0def7408959bcfecf36a6c3bcff328e63f90243cbe41c41c3c9992f51877a566712b33cf61f3b36a4c1fc6f81a7e1bca36792b9d8aa27f4505b1bd22392564ad364cd57090f79d895a7eaab3e132d01acd6fe3bc3dcde91a4d34da0fe6508da1e6540cfe4ece743cce9b146164e6ab13f253034ddfcfa89)
(br 81
(k 8 5 13 0xd63487f122893294f41c45c9710ecf48c649b2d24a1952e4bc928d32fc1c3bd0329cd2cf4286985718e2e8513618dea8c995130d0532d9363591709787cac27b0f95cdc1dc9195c944ae9aefaa85b26c48994c625621cee1fd366912b87a440ef3b42445348772261d1ccf444c4890e67934d234c9724c36920af1b0ae1a6fb499dc26cce25e36929fc2472f1eeef3b89721e5b4da1cb215707067d54728bc2455e5e4f5ff1302125fadcf65221e84aad0eef449b41c9173f87f899291ff0705b94a2e6d0b6cf4d94f2268a8d3838329573596cbc8388d97e9b0f23643e2e2930f95833cad0f16e06cf31867c3d0719e7791b349155844da0d349186d3ec8e77b4c22641e6a5f9785f8790f25ef777aac679de27b1b8796d0e7d)
(k 7 5 10 0x21a492b91512b12b2bd84db170d21acde0d2652db3d4e2324d06d6982dcf61e6b0da2365b4649a7743a44112ef1130f9588aa1efb1157d85f8386d879ad0e12f69cac1233f40e5afb8b8869a469bec34e1a6d067369ac21e1b4b6678193f69a267693)))
(br 64
(br 86
(k 8 5 13 0x27c8b1f64287f4d93d45e476506746cd37f869a6c3788a114e28b838670bb83a2e1f4d1235387f4f89f88b3d45c4c40d3e1172f3184652317428d34bc83c653613426da634d2251379ac46d0a143a6c3c22a24a387127aa2d6c38a264549a44d366613426bd50a10d99bd48937c1d16bf07126e0e0da2299c1ea489349e9160e8b9991548c9192f9fc4c3386d92bec97937075d8850b69b0f597b944f5212d8508d73d9587f0b6937d99c0e29097e0e8b8785f4548926e12b94a7b3f739f6431221f67321e4f8da3d49a5b918fb8aa141462a1cf4936a6e36870bb37a3246d3e1ac6f4653626c06f83994269151f4bebf459362d9d846c8b7a90c4891685033915eaa107da2686c1c4d8efa18ff232785dc8d07a99bd0ef7)
(br 101
(k 8 5 12 0x48d330e215cce4581c51707999bc41d3d36822e0e713ecd428437a2e0e0f58d9b4539f61e9b24e53445c1e6612f4d9fc4c18e6e2ad0344e4e44e6613f030fae509a1219dc3d9e8b3788b08b83d3445cbc4f86533867c0c9f9566736cf66a6b11233dde09e9b20627a5ca613b0864cc9e9ba4c94aabd4da1122364f4d98c3fc4c4d827a5d9e55cfc55855883a4a5c67956a1278913599c92897cfd4e4894c328cf4589fa5c4b9de9244867a6ca0a5c89299f67a0fe9b097ced164dc1c494bba6e7e55883122339da5cac86b459334db3e1af7)
(k 8 5 12 0x1f6369707d7aa2ca10a14bc4c6b0d61acda33c22a5cfa8713e2ed0e3de6a1bcad97545cd44acf70b7354b9354590f27c7b93e6f069b4cd6ab4d3e869a4c7b88726a2e1a21c218fa1f62621e10df6f512fa4887934fb2b43a5c358fb1dd0ecf7e9c4087c9523210ce83c4c26cd226d2226a46e929b7abdc21c35ced0f7a8530b69b1563d4726ba48f51357abdd433d368f51ea7109e5a88d93cb626d57490fe9087f35853cfd0e34e5e2ac73a1e372317e1ac998fb8da1cacbdce21f687136bf0dab69a692cf0d68c87bd355104da6d64e3078692f19c7a92267c6c7aa2c3fc4c33d2225f0f2d44d96cab9f92f33d166b1562d87a9acce22c4ae1f492862a43c43e36fb67a1dfa85)))
(br 100
(br 67
(k 8 5 12 0x3ba8c8494d2a87b9eaad3f4b22563d69a7bab495bf6921cc5525a4b55b6507b95446deef556d364612d9acec2692b4255b2507b9669b1383a141fe1a1dd0d28a94ab6ca44c96bde9a0ff0d25a56d9446d5b4d2f92b0ff0d0bf898a6c3deafd4b895d3484c94359a67b9353de7f0d1131464d5ef3b1472bbacb60e7111b7b81c66a9f8391321e898459665613f7b93f0de21cac9aab839c52e7d0ad899de2b61e3dc839ee670ce20e677b8ecd63dca321e8a87ba8e46f502cd36260f74fa1f4d4d4e3075583ba14949c48383f9c69ea320e28c7194df434e5e3d4d31fd2691d948a8f727c869c60f357d87d10d3390a43d0d29b23246a751bd44fdea1f47bbd69aad8d91b0ef3b0d70f21e8dab49a8279a74d899c4899133891b3f8a70a79ecd65e27b0987a8e566d)
(br 81
(k 7 5 11 0x4d4fb979233fa4c8b2463fc97389232463890cca912120f748d36924951b0fefb07f7dbdc863f487a4c692f82b64a21f4d95dad1325e432ca09b0fa697e4622e2574d7aab43183de7639dd4e32d83a147d9233ee5e213291ee84c3c3fc7122e7dd26ce0e29f9d9dd2244c3edee919c424887cec91c5d263497c7d90915d56774286921e930d249c8c3890949a5cfe6d)
(k 8 5 12 0x7f65a5c1b4999bd9691087b2d2e05f9491b31b2d3e7d0674d87f0bf1b4f91685123429221f52e45c4c40d3e0ae7340c42b4d2614d99bfc339170f10f4990a2570f48c8426a8522e1f2f8a8ab24c34d0f49ab48189fa7a9f3fb2e462269f0878d32542a6c368d33b94d45d0a93839ac3386f458fd4f8fd4884cc4b4b64b47399c0d3e8507d1c53e918387d4bafc1eb4d0e21c438894da0a66d3eaac16483cd4fa46d357a97f3b428cb4b483a36455974d0bf20e714fced220710e2912424843f9d89ed4d567d37b2d2e45516f7)))
(br 81
(br 103
(k 8 5 11 0x26e6f2d21e10fa69f632093136b72d83c5c1347da6822c8a2469b5b10a4588b65cf60e14d65ccc1f69a53e473d1ca42cee4b0315640c969299ec8ccaef0459360e22cca26cda4b51b0be53ccc14e4b2714e8724e1964641d567104d86599d95ef3742c34a4845ca4ab8aa4a0fb0f21c5090f2fcfa459e93d8687d0fe3e91492845c1e1a7124687a1efa4643287140d0b0d0fe439b491845cf61e4dc9ec3d6a05ab55f8675590f2fc87239f69b2b)
(br 131
(k 8 5 14 0x6d4544f8ab99822bfd0f36cf52d03eafc99bfc863fcdb4d0bf9d895923a8cee7a276a7a7c9dafe5a04fcb4ca5f0be4f9b69b030b92524a57e7196895a6642bfc22ce292afc23a7cfa0535ef2d0fb0f0b555cbc5a8b1a621f3b16a14be10a26cfa5b08532e7af50f78793e4cd2d34dfe285274d36cd42465e17cbf2682d24481a7a8b31c349a94f27e2a129acc548aa273329e6da68979b61a2674d0935d8bb8a94fb789f2fcbbad8b94647117f4d99ddca7a3229f3513ea7d54e32996c5ca389b9997643484cd4be256abccc91bdd3e1ee7d133929726d10936cae1e87)
(k 8 5 12 0x27775136a794f7bcb41b53f3d0f52361eaab7b90cfae52764cd3743dea1b27d29f2d07d4f935a7dd5f71725221e93a69a614f96c5c9ecddf6ef0677e896d3c978459f67aef2186984334e9a4b5f75908710eab77a1f3d36cac5091713ef7252ef3e80fe7126cb44d89ea774f3ec93bbed649e270d288651fc268f743c87c5c55bbcfa8727a9d8ef43e9a4252d89a14be3dd252d689a4b0d14f26cb653c97a6d0f2d1a612921bbeb2898ef7bd3496a2653d133bc86156ef7bcf4db23)))
(br 101
(k 6 5 7 0x27a8b12644c9f9fb3d4883ec1c8398c8393d87a06cf459ac29b154887d0de3f91b33cfa4f4d837c1c3ea0e631278693d0af373eb3d16f7)
(br 66
(br 123
(k 7 5 11 0x831069f1357a90e9b07789ba4c545a0db079a843aaccf40c6ca2c998de45676454439b557359e9f45593b27ecf9b8711fc4d60e4d5366d43cb49d9563d4a7a1c1c5560de7117d0f3583837a1c26cfe2ac8b26e676567c342445a2d443ccd9e3fca733c41849678cf1570721a2c26c652ae0e22cbe1959f7f3e841aac20e7b1b2445385143a6cdb4d)
(k 8 5 12 0x53434e460dad3a6a7c1a73fa6a2c4588b2f87d3f44960607b3f91d959e1f45f8388b92222f0786b4c4562e9d8de8b97907899ac2ae0e3f6562ae2644c899351570d113739567d83a2e661f6f526c3d67e4cdce46627230fb3ea5f1526a4ce1a1ccacc367f076991514e6d0a65ab3c5f19e2f85f33d16e70fb138d94152453d3614e9bb29ce2f9711724ae9b1533dfa33c5a8b567a2cfb3d87a1c4d53e43c9ead445a7c2667aad516032d34f599a2d3e433e8a3c961a13fa69f440c92c3c819ac839bd165f14d92824637497e9c59ebf))
(k 7 5 12 0x1f50d45afc7a9494d8fb3bd3d14273097c5d063ed7222ddf4f8a8779f59e8717e3bca4a1e17f4994bed0e2aa8ba1c6c97f7d0219ef35459941764d5ee3dd6daca450e21d261bc9a93321848cd5eebf459344588b7b855cfc365339fb4c488d925a919d869a2c4faae66f743c34365590bebb459f60e71)))))))))
(br 69
(br 82
(br 123
(k 7 5 11 0x1f4c90fad920e4fe268929e20e5f27f1331a0b0329a1b65a64820b43b0c847d077a697512ef1924bd133d52d44c3450d1219f039688cc0d1a1368d11b4586817d052d8eec922a96a06868924550d21ae4da2062ae2689127898d3a1ae5dea311340cef0df0d09d95cc2535de86c144b51377aad1244c86d843e92f286ef82956d313b86a6e2ae2677a2592ad)
(br 137
(k 8 5 12 0x28c969a72b2b44b6661fb332f89386cbc226a22345b34c82224ba0973e9ecb7192ad27933119224aab65a67b0fd4cda6ad2fcfc20d7632451a241724d3d9467f698448893db4e7eef09f9396e266659784bcbc7796f0313e436de4365f1b22e28ede25e5f331b22d87d21a23db27b4bcfeee4311e20a9f09dcb51e25a8956dbe06093a3e562255ad3778ad1924ed132d11e56bf496a065593f079086b2668f0aba4ab431897d6cbb82a261a6f25a3643d91e3bd46893f4c211e6b20c6c8fe892a841023cab19a6bf42aa4f2a9fa5f4083da85291024f94d9fc1c9ba2e969334e69a27d3f83a26420f6691732b22e7796e3bc8f2ea261add)
(br 81
(k 8 5 14 0x5c9570d12233c55ae43eb75132125ed309f156cf9d8478b9a1cbda60ca34cb44d57254d6d2e51249276b69ba4d467b7512610693ba4667710456420ae8f69a4f355c9b41726d3753e1276ea259e2e47d374958891132b9a8654d9ba4a51e4ad2111255657053753f6f15b9a88905725a459a8b936996ee3751a56d4d414adc5c329f4dd4f91f4f9bc0c41464a933b818499ba891ba5c9f6422425f2e48d1335c89997c8ba56999498a9f5134d22a4adba3f59261246e208fa69152fb242ae0e4847ece656b936c3c17244dee2e1a43690534877a793eb922e4d5ea938949571787a26561055ca57770a3cd513292345bc3e06ef)
(br 130
(k 8 5 10 0x1271b29ba931519e4692127e897ac6c2256e0da8f495b222ad922b4d2b6430f1393662e2e49f9a95b2448908f3eae46ca4a139249f5732b90c1c3669e1ec94a3e6e224366b7355c87ed3c44ca6922b45ba7c5c8489b5b34f92c0c27e7b3487b5c92d5445bc3c544f6a4c0ca689fd34ba45443cdeab56cad123d44f9274aeb66913e912f6b91215351e0de9322f35a18ada4a25a6ef121256979395da46ee2ec4fe06225767f19232512919681ee06c93685534ea30d)
(k 7 5 11 0x6d2ec778c9a4bf42194544c3428b0d43cc626b194343d5cf078b90d3bc87b66760d377a1efd192ad959ac09b4ae06fd0a7bbdfb293650237423c5c77b242ee52375b28108eb93e84bda664ab47a8c922652112dd1066d6ca3c3661e41e66b73590321aef21e6eb644adfaa10ef1e90740c3d0fedd2069fbbcf640c536b66ec1c50cf61551749bbda620f4d05583a6add6ca24bb21)))))
(br 86
(br 68
(br 46
(k 8 5 11 0x872143489a1b070ab11e4390c542ac43aa91e384ab8988996447c1e1a3d156218879de5b089cce2eab849b41e88136895bbc3d51e0f4bf37908818789097c21a128f558a2893908f445477479b4debb0da22a61212213172f9b6e227e4bcf799bd47ba4e24e5e44e2f4586889bbc7f2065b5df610d645e7e3f849cfdde898da590f5a19051b5266f90b4c49cf622ef5b284e6267b17f2b27309aa83ddde156ef939ec93b4e8a44c8bcac7b97e2fc8655a68ab2fca68d62ae5)
(k 8 5 12 0x256ef44c37c3455c840f79ea2e869ed7e21a779ec3b8af2b55a8c2a88521a3697ce24cd1b266f77a8428da72db436c14b62149e9b60e16431aae7e3903f96c4ac89d35cabf3d83596c5fb952b4f92b1b44265a11e6da6aecde45077c15ea104fa1f4f713d29af5779ee0b67d899048191e6b6990d09f2fe570325649c3c698855591e9787b05a855f86da6c4d46c90de5a89f435ca1646f35822b9437ad57e1b469a7dee81))
(k 8 5 13 0x3bd050d340a6c1a6a12e96450c249588f69b245a90d09a814886d2427ba0477810e4eef36a847b945394fe1cb131cb1b10d89bdd7e912c85fa145a8ef369c59208f8ca04819371eebf8c81c4b646d26129120640e3226f0384a84235021430520a50c6c5ac0dce1b41b5428cd850955aec1222fd0a818c87f13c36974308ae22e8527a04b20e3052144996592d39f9ec12720b2b77a2e6d849091ee5184addea33d9651a3dc84b9420a9ecadde395ee19c6f1d965221bc3dd1a42b4c5f91a43c879ccb329408853dc7bb4c236563dda66164c541566d94a124256a1c3190a33d8aa05f51a350a20a7132c2067b51ca4e1c29649e838cac8bc24ba6d089cacdb215092121e484b61ee7b5fa8c37917176818de7b2c832e5f454661a8d48889a442fa1444da634d2240c81cf56b2916a429962d64a2ee2e86c650307))
(br 81
(br 70
(k 6 5 10 0x53c0bd42ef1ca0b595ca4cb1567297e1e244a11423dcaddf150e243c9a0abadcbc26b2736a7c5bc3e522acd310a55a7e2707089a7c93bbd56dd)
(br 68
(br 46
(k 7 5 9 0x1270f1039ec650d0d3a690329b35839375b61a5f1c49384298e1a87893b3c33e569381b749ea8a40c42d36921c23850b4d7283868edd86c4c33d6d999152436d8784ae1f17434e210a630be47d0dba11e3bcadde434a9b747b8f73e8e5a1dae26ab)
(k 8 5 15 0x3ea4dbb0f0b23b88797d2607a5f18d0abf0be0ee7d3d9132266d2baac1de1ef0996aacda39489c8423cc63baacfa3916e2fc49c83a26f75f9ecfa4511729a4b6072b2562148f4be5aa6c4cda0db133d61ac920614755652559c60e4a5de4a4cf2adca34c19d9643d732b04355c14778cef71563bc93c5e0b1304ecb6d6e2e8197e0e123034adde1fc8f17e272d0ab958b525a3396e0622a5b256ab77cf4da2ace5133b69721571508f2e65699a2a1732b36d361f1717e2fc5b8384b32e9a17f6d164b6ca417d6b4d9bc0c5a8b669856e0ad343e562d606ef11b5f8672da6e17f0328eef0d3368d382c5e9b133e86d3bc3690a266abadc4c5a8efb593347bd61a69))
(k 8 5 13 0xdd1bae10cf95877c3d151ecda9e9b26906d7792b26a34cee1ec8790e56ef8a8a69a71721f0316a3186d47cd60e3bc8783dc8493a1f2b5590f2dc1c3bcb649cf73bd560d21a5572b87c543ba0e87877a1e5b22b75c2b919222a6c8fa9ecd42f9366d434d2086ef12b77c542fa1e47c1c44dde20e8f1eeef559070bf4d3761ee101b6570f8ab2572851de8781acfa930dd389071caf720e135ee493e9ed7e0db15648c921e8a9941ee0e3f46567afcd2910413d4acb743b8fd3d82bc4d56599c8f58c82cb3c077a4caddedd848969ba3bc96cd46e964f68525a207356e9c43bcb64983bcad566d7089aa26b51a68988aa7305879b40f46d9986d89cb41b4f58abf425a711ec2773d879b60e1b53d2fd9f032566792b4bdfa4b42199eb50cf338be10cee6da6bbcd2a1)))
(br 80
(br 95
(k 6 5 10 0x1269388999c1c05a851566703024c1d260e31799b4c1ecd215b3d9a486b521295883ad51e1bc8398c218b6cf08667a3e073d0838f73534cb41ea850f542b4cb2164d2fd)
(br 123
(k 6 5 7 0x102cb2427b19e908cc2d6062ad490c655a26425d1de0f53dbbd561dd1326e83c0d768d08d0debb3bcda3bc41ce2bb9aa432d)
(k 8 5 13 0x10707183aed3d2562adeafd0bb16a2aca5ba0f6f57e8104f55d8dd1fa1572b13f779ecdabb2cce4479de8b89ed142fbd47aa3d76892ec842433f0fda1a56ef69895bbd075586e9faef256a3c1c97865cf60f3319f1b13d212dd429337ec3d6a870690d2330f612b7ace43d4f759349741ee060f703206692ecf434bf56a3bc1756a909212f89dc1e5e0bbd34a6b9e7f2b27f03779ec224da3f443c87c0cde40cfd199b4d21a487a2487cf434bf4ba8f5dc1481a422ee5a2ec4f5c20ba7195a435b4b842c5c40e7b6f196499129f2564b496cad12efa681eddf2b1de12147aecba896e92717610b2d69c5c5a8b547c0c9e9ba224ba4fc860e08799ab69cb4c233437eaac2789097cf642482ddd1ebb2b246d074284f3d9171babba190508144b7459666fd2433dbbad67f13)))
(br 85
(k 8 5 13 0xf50dd3486d649c4948f51c4d21a5927d10f375b2868e53e8839ba7787abf472714f8d901b69b0f6cc843f50a13c5f1347a046e9138699232448483134787121e192b50af0f9aa3cf71078793e873eae46ea5a1750a0ef1cb13348d95f87bafc95b3cba854f90922e1a613430da1b47d6486d3482b9b40fa6d2bb246c909369a46705055348dd6cafc778ef177177a8389bb2110272a4313093a274db4913a2820d349ebd642efa189dc54485769993395d3477cf61e5d47a2434c69cfc828d397c34be20a8996c9aa1217656b54f8971de21e970e7071de66871ba13c6cb745e49e0e41c4c1de7e30886bd49f9dd2e2829f83bdd0a10e2d4d90776ccbe1a7123622747087226d9a3c367e5f1ee34d0210f455cbbcf68d)
(br 79
(k 8 5 13 0x11b1ba818bf45c84a42dd95884a3499b7626374f71b446c24d645d1322f0d1cc1c21acf5f8c933d157b83ecf42d8c670a5e263dc3f50d4bc4e5e1f436cd43ea1ad92040b6699fa06958f72362645c8bc34727183a14648393e9223849e9fa7aca45f93d899036e90367c6481b65028f0868b56eafd270504d2dd5f92246921035a05babf5acce0e11e91091204715fc1c41522898188511b07092a4e45e666940b7626b70d910d829ef774489733c40db305027a5e0e7119227a3cfa1ee871ee6307249909414b73f06d4bc4c82adc9f90581816e7f33414828df134bb2d1ab9)
(k 8 5 13 0xdd3247d0be3e9050a09050a5f86a345d8721bae13950e3250a24af7414e5013d73131eaf741d0e82c351a7111e2287b23cca1ee33d7f03248bf0fb190fa44e1a8722681b85b24a4478fa2343d9f6073d11381bf419e4f21e8a11e2350a41acc34721ea5d1ba7a9c4ac9ea10edd8386c9751e3b10e21e21dbad9909197b8bbcfd2f899f486810f720a1a18c33d96f70dd47afd02890c9659074688710f6e93c8690d6eafd0a06965c1c2fcd2dd4885f881bdd9669448c940c81a0f0d099c3e2a205050debf83a4437a1e41c9ea0b0f368876ea34242dd87890b766632c6521ac98290d21a0c6551a5b2dd5fa256e9b)))))))
(br 114
(br 68
(br 81
(br 137
(k 7 5 12 0x3fc46db446e6e95a5f0d21a27eae25aef7bc8c48891968b1aab7425abf12d5fdbdee4a45fcee8e554869c65e2ac2ada6aba8e1a6719797eca484a3a5f0d0492adde25af75f8491c65e633d886ccc968b65fc0e2f5b137a4979969470d31722e22e5270a699bc0c818ab8ba3c699569fb79230f7292f32d4adde1143dd0a6907b7088ba7ce1429757e28a8d26694933a49a5ff4d)
(k 8 5 13 0x12b3e9230d32b3891b0d21a59f2ba38dd53c9f9bdd45f8b6c36064ec97a1b5b3183199c21c34e24bc3fc0c4ee5e137336798e6ef706ec6652466061159daa7490916ec643587d4dcdcc629a4b98c2fc5f92cc67126649adadd95c3c5da52157299193922b2f0ad97d4494a430f95bbc4b5435586ed3c1774f99c3448bbc6e929c19291c2949b6cf378188d816ce34999bd481929a8977377f89992fa198c659bb1911b54cc6252cb81cdc48e52ef87d94524ab1564be6f1b318bf17e713b834cdc2db3e062871b207372a32b7f856e530310394c8c8494318c1f8c66724625f57559dc932b779ec47a4286ab64345361f2b56ce216795bfc4a62a5b4b3ca69b0f9b887c8c2ea77559a62da5b69b7587caddf17))
(k 8 5 12 0x811135f9099491705b8dc4d3ead0779744fc4d56425628517e44c87afd2614d89c6cf729a77c3d0e0b7170aa7b11e9b13f17e4995c8f8989d90e5b77ab5629108d9133f90c8d86b3986789a351e256439627323d561eecb0b10696ea670f338ff11acb7b98d36b51ba1ee6f10edd6583ea13133dd1a3746ec85131213de268525e4861e8991944deecb558650aadd0ee6e9748485f3b82da450936a15629713621c4adde3be420de6d89a3d5644c7783bbbe5e23450cde3f89a3c45cda272ef908810de6d898368b71343a4d5abb))
(br 72
(br 140
(k 6 5 8 0x2fc2d52e6e897374cf518cf3746e9a57f0319e17e51ccdbb0f15a25f0d0f665cfd2e24aad9199ef7)
(br 148
(k 7 5 10 0x7f9ec7fa8c51865cce1f4f16229cb1246a3a7bbc4b94e124595886b1968aa9d472b2af1302d9ec95b3c51c3d6221e26d0fa4ac4d226cb11622466b3fd472b2571346d34538cb518b112ebf89cb44848da1dc221cb1424e63bca688758d24a6a2725113a2913929464629292d342ca362a44cb712f2fe7e20713a6c94f6ad)
(k 8 5 13 0xbf07d4ba9c3e84bd6d2386a8c43846eca872885196cbf17e4de7ef73d8898f71fc7bbbeb25b10e3de266f91ab486a2608787d36561467b5b8cb4bc93a6cadcac3ba2a0cef73dab443adeb28d1ee087c6cb687368ad05696e3625e5673276438ef319dd464ec4390343e773f5b92b5344d5de3bcbf7bcec40e6aa6b3c67895c0e4a1365fbdd1b9ddac3bccf8188d7b98c3de761ef3b56809e9b4b92341bde9a48d030832fefa81bde1b3f25613f56bdc3dd5a8d9d93f15abfa6c4cf6b109b0f71b86813c731b4f6b117e86a8e9a1ac772664ae1e8721e3d8ff23dba0b623e6703868b533d0d5f837c34b57ba6c5ba7c69899c8e1a46a8e926915b1469b928e14d51595851b86261de87a8cb125713b68929ec21e4b232920b32546c555a26c46d0e51a35bb09)))
(br 88
(k 7 5 13 0x26e435267b1bab521a9491e971451466e9045e546a28a37aca4920f47b2760f755a53252067bcecda972564d86d46c2f85f8b9acfe2764ec924a4ff2dd644d84dc8d3912392ca45b4524624bd4f6a32c9251ea89a4b7d2261cc7b1dc611b44955d26128d14e498415194910386867c34c633cab47a8cd207aa4a4155df4a491a24b23beab61285)
(k 8 5 12 0x1761fc849366d07f29a6b9590d8c90926cda56d192f93c87a131551a3410991a1c9f10f9189f92337c4d76935689f14ebb12b24824c852cab47b9de4ae1e424e6872121ea4f8ba3e46a3030a9cb297469c45392e3fc8ca3c8ca56a75d83d81c2853f9652ea71333fe9a8caae261c31909f43e32ab0ab8caedee4647aa26376328f0359b49db756e9f0cb6e83dbdc2fe0632e1edd8ca5d6a24c3f93616cf5429ec4d89f5aca45f951898ab26dee4bd1313e26d76f791c655a81))))
(br 64
(br 123
(br 134
(k 8 5 13 0x1ec1569b3d89b83a143d83f9ed4ed909e1ecce465414fad44ee6a1b54e1b536bb1b217e56a6cf64942b4de5fa6c9f83a44225565a848cfd1904de9a638cad427e97ceda6ab1f68d86f55a9d0a236cf12f5a937244908fe4857e63a6841ce4b567924559222d4ab6cc942442e94d6217e9120d13242ab9c8ab6ccecf627e55a9c48a26b565a5c4b8895688361c5da2425f7126f194b91922576631124baacf6a5)
(k 7 5 15 0xa68b52ea1469ab42252e1f74d1b41a67e8d42cd4464c646c2967307524538a78dc669a53d3b0fa5f8bb17e49c545f614a7d3d9973f27a5e321b4850fa4fad42d92ea56cd34ad928bb10a1b27b3e8d92249f46ad44d92313e899d837aedc2ad26e3fe7e1231910a4651ad908db64f663a6848cde7b70a9e7b0313e2ad9628512122ad0ab4695a348871ee72856993b49444d3453cf44882865e6f44ab576ef))
(br 105
(br 86
(k 7 5 9 0x12314b0d3f4918479f46f449b43d88aa254a26c4798e76112a58b91723cda7f21a7a8bf45c5fc345fbd6328514a41d19869071b444e7efd11ea6c3491c5c44cdb7d1988f0671b5de1bd36b10a586afe7691)
(k 8 5 13 0x1ac2e9134bdba4ba84998ef958ff90835a4473a5e5ea50bb4b844c9f95ce43f9a54a17c52c34133978deab86a5e0e7122e26e3760e5d90897898693697e2ec2ed4220c9b1065f35c8443512225064352f130fe25e1abf5284db750d1299e8de4357f3b13d7f837cee1a97011e2f373486ea6d267f589212843ba3437a5d567b12b8994e464a72b62260e29e26ab8692921aab27e839211b5de890893692b55a857618c26cdd359446c8bba261a1adbb13206bf0dd44c6ea34d6a73f84a57e3f4bf9589ac347eca4d643481afe76a50de358dd43810f0d0defd959aecea748a3c8ca7a22a375f63ee2717142875388d14e4ed2f0d0acc5c6d087aca9245dcf0d499a49e83dafc4dcfb9da5c4ba9e1b19589131ce41e5e4fc38cae264fd630d226435153765e44d357f9134fc5c7a8f5348a19cbbd5685))
(br 93
(br 137
(k 8 5 12 0x525534ed370a786ce444a0f451fe3bc77a867625ea64f4dd9bc0c479fe14b290de8977d5c295fa38444ab42254a2255a15aa39bd1f6f14db2912ff819170a3a3e576f8681b4cea1374a521a4ae7a294d68977d443746ea3e6e27a94bfd2e25c8f15a958973751f372fa526d26ea572f86c6c5091a56889122ad869232b4ac8a5448b556c3421d4e2255a24a5b29ddf3dbb84393c41942b710d5588950a3dbb3f)
(k 8 5 15 0x56a6c0a795b64da8f081b851e2445ba6c40e468f21cfc23d561036ca354e670a74789b8b8918e248d1edd06d47aac2b51eb50e14794e23c36a9e6a1b536319f88691747aac7da9c20d12a53389db64890daad1352ab0f47869106a123ccf172761baa11fa1b55a67b189aa3c6ea84ad9fbbcbb2f0d96e92e448b75295a4bc7b1428f25efb4ec838d992827adc91a3dbb171de838ad7dc34860c707025cda6350a762b46b9bc0c50a720935697512ef14a2b5262ac56cdd1e106a51425d44c5c3753d14a899b850c0e762ac77cec52a8657751f620e24aad7dd347db762e2670715afb86cfcce29e9709a9b54256bec568d95bc34558b54b936565425d8dc843688ca3d4e1b2375128f5589b0fb8ac6c4799d5a24626c36d4636ad04bd644d89b5bd3e360db514967efb12e4d8972f86e8ceab47c1e1a87))
(br 75
(br 129
(k 8 5 12 0x1f4591f65de5619e949b32b5299c2869e3750d52c6c5d0893f9192327f528a707b52d442868e55e7a94c6dfe10d959758cd643eb7444919ac9253eddc246321ecc64f5c2a721a464a6cadfa232636ea967f131ba25629d9f0d3767e51d514ec52b3c508cf9d867ced1e42cf63612b7f9ed2611e87a0e4286f9d98c4794e36ca42e9212593f1433b0553bc84f642b3cceb10dd2d8ff0c6485511ba50c6c96cf4785899d1b0ab3d049a699e5ac348db750abf)
(k 8 5 13 0x12f093225ba429972117e21489b2e669ad449a8556e8597e8873ec8396c4ae7a6eafc2a85538aad0a4ac9aa35973f1199e8da44d1a06d9abed964a410f138c8cb94cadfb1b11265a6e294b114f5889b23d7f518395114a2c4ab294ce2fea307156384aba8c4e4e38465b3c38892ad45d90844cac91112ab4389114f1916a7b5892524a7b5fbec90921384929288710ecb2ae6656449a8f4d2b2ab9585aa1c2735b51d1eb10b292afe77070ab5397e2fc588b66314e55966722733b29c95aadb244c4e7e29c58964890a59087b2b242b3d6226c33d4da4a157e491fa0a755d9e420cf5b04d21492cf588589fccf43b9c31842a9cbf14e29d57392c8ab44c4e370d))
(k 8 5 11 0x21c46d7e21e0f1920620f1717e8dc0e3223644cfe4344a3c1ce361631b0d30d339151ea86c6d1eab0dd588fb4386eac48d92c44929225ba870dd7da0e1e08720d122c53b1f687218e70f7791b2462aa3e06a10ef6e917226693f833d132989a9babf2d8bf0e6dd35cfe0610e40e4616f358a81a5f685679cc44cd27f8da7c898455c26b047c4e363747144e2eab3390d27c8990d3986ec0c87a6f2f44ccea703f54e47c0e26a548827c348a9ba86a3c3fe362372105b6eafe069f5a8388359bb215ba7c21c6b46e1a4f62a1037fcfc8da1dba25267081cf67f1346a9c1edba11edd11efd89a94fed9)))))
(br 79
(br 81
(br 68
(br 123
(k 7 5 10 0x2fc0947e6517e29a2614b0d14c9e90f132dc6c97a6e439c2fb03898d7e4348690c3587da34e23666f355285925b214346b89cec46923778869745925b0989aac2165a2e4a0a367d97c25a6b89cee420ee968a59791b7a90c8d86d0da69899661a434528ab83cb41953786afe6ac9)
(br 141
(k 8 5 12 0x3fd05226cb1378988517e7b0345c42556534ff65972534959099bc1442a133d818f5172fb8b9b4b6a2a9e9093ecad9eb8d1ea851fe2deff829b6fa0fa6d246488573685b1750b3d8187dc54429337fbd62f490fb29a9bc4e5a1b456df6e10853e9767a17cff1ff177ac849e9378c852d24cb0cb3fc64558bf8bcadfe08d968dc469499ca5c318cb3b8bf2bd6ca38a6d1dfe7f7dcd4328a5244b62b7170d36b22ea57d95325f5b0fe1b455d6cd2590fe2ac5fd34d217e692ea16270d)
(br 105
(k 7 5 9 0x9bc343690a1a4fe0876f2a2249fddf2b2b60ba3490e567f86e917849b43bd0d2ea144265a4ce1a6989aacad86345e8e5466e25ec64ec2ba524ee4337c39472df2f2522432952cdc2ea6b179c87f1138695b96afcd2fb)
(k 8 5 14 0x1350dd2fe0f2b2522951532d2b7792f37486caccb89c9c4f69e069a0cd65e1a4534c72b7f91743627330fa658a590834aac64d350a1f7216e8659bb030ff81c6467a4e32c5fcec4b95b5f996060655fcec5cadaab0c994a5e670719e2fe062c35b82893db4ffb3cac8ba56fb9a8cf48c4de431322633e0f2b12f9a89acedba658172c931cadfe2ac3296c9592f86b7627330e1248dd0dd9bcd44290d9a96e76545960d26b32c9a93552bec3e9ba42944ca375fe48d3b1359db2657030f92313b90c4c4ee2621e0f2b2524adde1f48b9b495c3627271724a4d237455a432b7f8bf0fe6d1fe34cac9bc844beb70d89ccc872d12d25b278985f9ea1568f9ec1cfb9a9232fc31a5230cdc3865acb0dd48bee0617ead2348995b44e66ab8b86d0da46924468db5111a113469b446ab65a4d41dd152eab57e6122611aab93c5e5709))))
(br 72
(k 7 5 12 0x44c83cec44d0735cac95996359257f895a1a6589ccc4a646384fa9b8cf44e761f46793512e6599ddc384fa6b95996432ce5b8ca1967a6e91b091ba234dd52b4c89a464d452c347d248969b48d9287721abf086cd4e22fccac926a2957e235926b9d86d12125e76bf0979de6aa57dbdc5299e29642257150e2a533dfa384fa2951a27b130772e6ce1dd6efb368b911f230b63ba961b1b)
(k 8 5 13 0x10948c7ba52898abc2486bde0e8712b20f3522a95d34d2534dd6c95a45c4529a9a8ab439a41f735145c220e1b5573534cb47d88f91829bec90c4c36bf52f1b12121bdd727d08a9f4d26e88ac6c9ea6a86bddb21a41eb1b8b9b4288513bcf47abf592424b284acb2f5a6b255a8525617f358d9a61bb2306d96a4cee1a6710ca1c5a6fb12d5c8fb38a5cfe0fb96cd42492196b7446e4236a5c5c89720e4ae6e6190b64faa510d8d9ee3dcb2495498493d3dc2cc54d21ac7d0fa4d4d65f32c2963265886a6af72f9a434e1a25cdd958f7839c5b21cc7ba1c35a6b152067d9ef070e2848849c435c4d6e6d10743484cac76970493882ef178d883cedee719aa95928d)))
(br 75
(br 101
(k 7 5 9 0x96cbc2ec842465e1f467976431b084cce6a1c3210b699a1e7f0705d67895ce43fcdc7ed3e0b0311a224e1378449748d8de8d3887e9643fa0e712426f3e8871bc3851a4b5120dee125ccc4acba4ac967f36c4c46c90954ba21844e5a6d2669f9f6899f43e8cf46df6109b6cce265d4491b1359983693599a1e7f072366ec4d1aab)
(k 8 5 12 0x11a235ef3512d25abf4368e4843eafd260fabf81891a5f2116a52c345a86352cd5eefb2064990d2b66107349c9c2d6522e50f331dcac189ee3dd724843dcdb2d44933226dd1059acb49ac245b66af746aac05d49cbe568185b2ae26174174a7037d87da94ab698cf4cca107dd3c7720a4cc7fa6cad72598dbf433cba44d0721a83bdc2fc5fc0e12119509744d49138a35eefb03eb24864f6132b21a1433d848918c89d9f421cfb2b3d5931b5a8c9113496427d1ba3f5920d929a1d1a71086c4dee1f499a1b132ea255685))
(br 105
(k 7 5 11 0x12b08d1c54a3693f4ac52cec8ba0a41486a5a5b89c6d12ad1ba52852c4c48d4e1c54b1b26d1e910fb4386d246d944d1709fa271b2d9368746891b246483eb2676f7568fd212a6cd4695f8ef21c91a1a49489127b5cee6af707d368848ba6d508368bb4d096174dac92365b44c4d5685)
(br 90
(k 8 5 13 0x4ac4ad7f0910595bbc1c46d4397e2feb61228567895c15157fc6c1363f3e82fcfa1f5ba9b123122bf389ae7e13d36a34388fb89a161220eb72264d513848bf44e368506b8290789a34b6244ad2372111a3e8424d68f91892a459f051421a50a19e6e9a522bf39c0c899059390506d9dc4c81dac1731315b058194c35ade7e0db13246ad2de124ad3b0cf4253538959a8a1c958837fc147fc4e367f1357d89aa34b626a9fa361a495352474911a465421f49a9a5b220e7d46d710ee3bcfaab2424566b3b64cf449c9e48ab2246324d4234da716c8f5234389b42189e4ec91909f5934d1230d4286d12143a8489a364ed212468ad250a27a8530885247490df0d38b255af7)
(k 7 5 11 0x7dc6c479722dc0eeb72dcfc2475b23e1b1b8287146d7f033dc29cff8d844afe0621a6d0e28908d91a9dee8513711252c14495722de0b3f81843a342475b82adc438fa434872889aa24ba21cb746ae4a58d88d1b5ee7f)))))
(br 119
(br 81
(br 68
(br 54
(k 8 5 13 0x10f12784a3c43b4c1962ef05535772d09a9232d109a39aeb7299b93711acb93c0c33a863dca3b865a4541fe8ed38b89bcf52d0cef79792f22e9799c1a65ef71394693934cb5762451726f0f1099bc0c9b8d2d394bec4699645410e4ed355893cb449d56d394c8c438f728e7bb4d564e52d1c25b8aba8cf5ba2129ca93051ee4bda70d24634cb790cf42de7a3f8e14251a34c5b34cb6b64a52743432bdd2d08f93a7a2ad5ad3a6c4c2e97d1a7298286990584a1f490d3518a8adb4c426da19c1c6937dada343393997b766a43cd30ab34a6b510ab06767ac4559a6a35b9e8b0c245593944d42690675d89cd6e6a8d9693d44c2e5622e4d223cadaeec6672f32d20a7a8471045d56b4e9b2b)
(br 59
(k 7 5 10 0xa8b753d07d5d94b2d1095590d0e32d34bdc5065a4d547b19a7171292dc0c4b5ee252d38b8ab156cb93d0c45ea265851da66b55903156d3949291eeab52c8c53e6a4d69a3754917769d352dada52156d3198f51ea3d6b6670b58285d8a8d3a6ab48485d974cedd0d32d508a6c0c55deab68a56edd4455bb2f25e5352fabcf6a32b)
(br 44
(k 8 5 12 0x49c70b743fab41a4fe439f41ec7fad8a2c551a6e84690f2b49e920fe1fc439862a8d9ac243983ed1d2f48cf62261264e8d3f890c4d0ef706b2495a0c22e9ad5643442ab4fe1fc6ea1a652ad0ed324ead90f10994c9d9613dadca4b594994c9e060873fe5337058eea8da68691aeb7171c27bcbdf63ec486864365edd24e49e2e4a69a90d6e262733d33c658d21f4ba2ed211e850cdc658f594ac6eb5b1c24dd0f1f87b43805a8d53e6b758b8659f43dab49baaebb828b6a523d34c54284ba143754686b58d365667)
(k 8 5 13 0x43c7f8d39490d28ea5384909ef430bb2f9633de8f5b96884ca61e1379e9092dc6796d6c5467a86833d6e5a19e72f7979411414545333d8c1fccf0f147b1b4e2efb0f7213291961fccba986711a17cca3f2dca7929b68a1215ee194ff470be194ff77adcb66f0325213d94d1c4b5ef437d8536ae8f558ad4f49ea8b290fe50d4a5b92f86cb47b8f7a1c86b7130a53090e29aabad4fe27a8ad255a21dba0e2ab43d170fbaba1e7f21e121f4a121c8b9354a4f5a89fda611a32eea5acf54d14a8487d34c549e8dd16a7f878c4ad99643cdd9b847a68b5374376df0f18cd450c84ce284d30927f21c8494a28450d6e0b354865b2b))))
(br 54
(br 149
(k 7 5 12 0x48c165627f2467717229a31ae56229cd28514a295728f29e2e67a8714a384709dd422949ecd51e43852a3c9ba5e9ea445ca1c469179bd6ccfb199c50853a3423c91a6f5b509a6722aca114269295732d142535722ad1522a2852dac9a4529212eae6f64bcf591b4c28447bd850a34fb27a11f3d97cdc7aaaeae26b051a655d664e126a124424d425d14e8d6e89108f93cdc50aad9f09)
(k 8 5 14 0x4687f9b957270fe7bc3c2ae4ecf20a24f05535ee1293bc9eb621d56d30424b67b122cb9388d2b6670919eb742e4caa59bc0c34e523de5a50e2e1a626a9492dacb4e8e4d49a99d2da7c5c8492d1957256cad94cde2a12d11b2925265a78919ecdc2344891ae1abcbdba0ca7f2349152bec55e5e4a45ca9496d34f61626724af72955a48469d1c46922dd9ec4ca2852a3e0a23d9611ecb878b917232d299ed1d4f0695c90d21c9e5a41458ca4123293b8851a4b93f9ec478852e4d6a3aada60f62ad63468b14396334d242ad4d7a8919ece4244a221d62156875c891349345685cd167b131225ca95ef23))
(br 59
(k 7 5 11 0x34c699f4588b234d7285091938ab69850a86d37d8d3164852445d8a6d5df66990c195427d870a15567b95c54245c21ee4e2148490aa11263e8a3bed0a42522e10873e922b195b7448972a521a24d960855cc343768e948b952c0e5a214ada44506b695ae42ae4e8f14248ca5a62452f295ef23)
(br 44
(k 8 5 13 0x898d30ca671ea849c8921fd3d4acb1699f41ee8a9bab105f8a895c55bab91ba37673353e8cf4d5423744adbb351ea3dd5749284c28715a33a4648d9e6e8cb16c933e8f71f62b5ef1533c1d8cadd43884b744adba4f4b67d1ee4151543ab4f6911ee3982fc8c435414f5a6dd5c8a8a2a56c2445556534a6ab4f6f77087b8d386c8c7b8d33dcc67ec547ea44d285085a483d504be1ac871560d6aba297da60877b8ce48c48def0fa4a4425ef7659f61634906b55b4e465f8a8b14a47dc54386563864f092b6948fe1fe7293949246a18ab4ca390a414fb8a8b5d0c214384be61568b121438925eb4991bdcf624f032b72b12258e5715010ea1a4c565610ea79ec2494922272919e9391430995b4dba8d)
(k 8 5 12 0x206cb0faab1473de26658349375c84b66a6550c545c942dd7da1c7a93d9a8cb1ec213350ca453da844d672529396e9c492524a534a3487896c5c568fa5b832bdd0f377d8194e26952903678652e5096ea449b8d397913558909bb130dd9bc0eb61a4abae49e85cc5e6a90c544892f8489097572dd7da140515c90cfa156b12859e5286928450b744e542d34392525a564cf3f4d2a11ba84c3cd3488a13743d8e22724e5f67b53853194fe4914a69468698d35c84dcff5784c5443b7425b094790955b3d0b2b)))))
(br 93
(br 68
(k 8 5 12 0x7f1223689110f959cc771b60a5a4771b4ba930ba0e4670f569974de3ba3c908731b489a434dad856cda1846d46c156e2346ec4cf7097d14ee17cb23d642374c25d3d821984d322e9782f34d2e90c2e8cf35828219be266d47a849d8369bc2e9dc9588d174c27b50884a6b2b053469133494345cba6d47aac908b73d82e9ee4916e914187b0969bd5b053f83d16e6b16e0839099cbb2f2a24fe062ac48a86570510d21a8397bdceea5)
(k 8 5 13 0x3d9b626ad02494992bdcf6425ba1b4a734a3439cce29d1e26a969a643d4e6d14a2aca6c4c368a733cbc927b46ae40ce5d1e8d31c4272a699c5e413686d0fd1b4ce5d3b833975051f67e8c72f14d9dbd5061ba5d20a692263d8674d5133484fe575b26a89937979a481a5e4d656b92e9b51e2571508a974f70544c7abdc6e9cc3de6a3d25a529ba6113b9f8f50f72b82a2644da6082597b9b51aa10550b64f3dcb22265b848f728aad1353bcb5423dc16c9e5ccb444d6ea7013c69ca60a512cab4da2b43792d424f62355b2b8a91329dba2261ecd67b9a54a91))
(k 8 5 13 0x44a1c14736b24a8a26568f10f24648cb61b4216465b43bdd1aab02c4af0f0c639c0d1e454fb3dd0ea1064a354e0849b4e206d1f91a5958a4c8f2255a1122265611303113133da3c1ec3dac5264ac95ae448e0a5c9ed1e6d5290912364cf44267b2b22e8929a5362e47ab42e47e9650ea122627add4ad0e0d246ae45ca57172568736a9c0badd24644cd22e9b5721dc359ec1254e2773d7b9b413486904493b89190487424dab1469130ee1dcdaf70979ee6a369740bb351b4eeb15081a45d36a3d12ab4283da1c8b923226761f494cf448e766d24e49cde4ecce773dac4215f649656082cfe566d9191727a3691e876ea9c94889112939d8771ed1a1b44ec92ca4f72312155d054fe768912392a9d62ad11e19c8f9d92b3486b2b4448894acd68f31a9522d3)))
(br 129
(br 59
(br 81
(k 7 5 11 0x4ac948dd968652262efb23c16c4b676959c5124947b895cb59255c7144cd54a6eafc9a94794a2e4ce4a1bb6712d498f69795bfc4788f2b8dd25c8f3187ba5cf60da7bad4a1324286468f0bf7ba448694d6592d434e2893488d9c495ae4236d9a6b74649355c9ba29319bbd443889b918b94b89b25d1e4b448896bece3353757f3b099cadfe1ee915f8b991c954b4f)
(br 75
(k 8 5 12 0x6f7b8dd15b6799c90a4c27b59a79059faecbf2ea84949928487132dee1932546c508179f49fb264a1f4bb050e26483eb6491a4a4f1fbdcf60a7cf61b1b4242153b869359e88c8fa6fa783dc95fef746ad46c9257f99e3244adfe6799c95c6cba3f4d90f6c91fb290da3651f251930d8297e32492907649edeea513b4165a51e7e4ac5aa3695ca5fe25a949b46e92d4ac7bcec95a7e96c96b691678318895c974179210cb0d489348d886c6d9e21a8ca6c7b9db751e24495b24245924d27e5f93312b5fb249a18c8f5ccec9283dcb496c94ac92b318f70d5cb3d0ab1)
(k 8 5 14 0x3fc2244967e90aed6e3ec4a64a338f60f7054685517e4d58a4444aed2621a10e5211612912251ead03fd3f2464f92a460a48411f25829071bc9e915690921464c8411f4f9189e9ce48e1b490d24889173c967f0507b348a6bfd1af75a86ebfc7f1231ee1a196690f7776e8849b51a48c7b9ec3db24fab558a6c5f88f429092c42464f3d8856ea6c2e9093d85d39a3d6a0cf4f073ae491c967f053dd76a1147465254796e494f7488890899696c494ff4f26a284546472505f44c367f053dd76a5)))
(br 81
(br 132
(k 5 5 6 0x1052572537492853d1e562567b6e92b11b2dd5c25a9795d1e7acf)
(br 123
(k 6 5 9 0x134717d8318d2fb4487b25b473ec5cc952e0b932a5c9b529fc4288910b2da694f4de4aff09143672244d241d12cf)
(k 8 5 14 0xad26c3fc9367897529ec52834ac5367d1425c8d28f10514238d3e721c47fca494c94b2349928d12e3ed920937fc4c11e56635893d3851a4f4879924366f6d3fc8995b9bcacd28922ea688d1bb477d92b1943dd344ad9246936a53766e45d4d1724da94dd478691ba12e6395a248bae460572a50f61ee76295231969720a1f95b24448b9528235373734a3e9e256c92e494929448852a24bcad934d375fe21442a0ea11632913b2d9a4959968967cb42b32d4a68e1a46ea1464a3420a65a8889b868e26e768ba266e14a6ed1d1747826e775128e82882a77512b23865b4786a5c5368e9694754672fb21a82a773712334957195124ed733d08d4d9ba8fa78284566a329a38b525296a253d89a5dfe17490ac4a50b1428b144c359f1b)))
(br 75
(k 8 5 14 0xb5284509ec38831a6d1e4a5071b3253da945a84498c33a36cf5084d49b8d9fc19cff319ed4a5d1295d8849433d3d82da12b529495a0e9327a9598c34d0a849ec0f699d349d9b27f958b544dde7e2942e9ec29d934d11a5296b2916a897fc4c3d85da3ca11228d53844c243863684a348491acb0a184909284ba7b5a89fb643db24649fb2924a58c6c996b74f1b29b52c14192a59f8a709b3fd6a3654e8d4289299eb50b59fa359616420942a70e25087d494a127ad44ec916c838c1d92a53dbdc5399244890ae4fb1420ca284a6b931c6d9e25a5ca8431a26899d8f728e7ba84429727f0a77b8f7052bdca7829bcce2e482b265b4f2566489326e9ba48b52b64dc952b94bfc46d4e4f496c6c2e48296c94ac89099d724b6132b50b3cf6b1)
(k 8 5 12 0x2ed222ed1a20a2ee26911768d7f8feb70a515a658e733d0a6f1ee699cd222147b8fe4f0cb3f917429ac22e6b9fb4c1be7a1ac82bdcf6bb46a9c20a35cfd220f69152810a671ee6eff12b569627f698710dead1a605f44bfe261ec8943c338bf3f82a85769316a32c673e853bdd0a32c85112b724216f054899e1e2c44250a5882535b9bb4d232506b2942eaeccf2b7f8f734c22612113557bad44492b43e0a7baecde2141a50a14e7da4a7b52b6465a246587b69ac4fe9b15a112ad7085ca9d1a2d4ad0d3568bb34d425d0d36ca96420720debb2ea2434e7ea70ba5a84b4dee15da846c92237a962629c4d91b30a9452912d314e52837a9c91a95a691137225361358497542b511a3487b2466f4885d0ba3847e6f26d121ec1be268950aee0a8f))))
(br 123
(k 8 5 13 0xda12cb225d4627e49067a9a638d81c98e76b9031a5d72a358a141bd5634c259565d0b955cfd0a07bb6afc3dcbc3d8fe710fe2165eb951a242ec2156b411767b24a4f978b14d87f4fc999bc1927b0f6b1a6957470f68285cc95572f15628b3912fa29ed623247b5aced2e8d24a438b524a8797821e7ecb26e662ec3d87b97a5c0f64d5fd36362eca316a4688d106269927b58a5c8385da5c4bc1e5e6f065a352e7f0649467b268ad9fafe76910979b4f60c2895d807b36ced929712f5b4be89519250834494f1475b64cec1c6765da3522a5)
(br 125
(k 7 5 11 0x2343387f4dad4438d92c50a25f5b07fad9c4a7a5e52b7512a308d09285588589415198d12970a55188bac4b727851ede8bac4fe25e4d5fa440e244a8e8e4ac5b8a551c6c6fa788d1232d0d93885f448b748c6e5ebb1ba2257ed316a2b5761255dab5261a65da3536224b51ea2d4f6b14b8bb528438935887625d973d1625d9598dd1c2ecd61fd1758d6d233f)
(k 8 5 14 0xbb34c528a52e9620a55bc84b193870cbc26dc2244a53d921136e15bcfd7615a7b23da7230d92ec2c6b2b59f8d32b51e1768d4d82eae42d5728d05d55a24448256b9679250ab14b890a244acda9752825d6220d7e70d1c5289b248ad2956e22f3f12f2f12e8f58d6d231b0ab5a810a7b58d6c52a4c4beb61ee8e16a2147b58d6c930e74795cfc528a52ae7e2945c8b9529764251c96cec44aac9d8f555a1563334b89d897d6e468f09711727cb65e45d3b1ea9b12d4da5c96aad1f33518389262945292b9f89727cbc10edd55a3d1ab90979d8a31475b0ab9aae42e8aadd479630ce7b25e2b7059dcfcbe8914a39c82a769723e5a25d2b12f3b9fa45764cc2ad1799cfda707))))))))))
(br 130
(br 69
(br 86
(br 100
(k 8 5 11 0x3f521434448e32b51a4c25f318aa1acb05f3b879658938529de5f3b0a57ac6c98b2e1af70a38b851a4e57435964f51522e0b238a7e4e87a8d271310d498f644c94b2d123d49392145c65cf656895a8899ed43212773d497a2e45c4864f3b25f2b20a4da6ef032a756e0ba9d8d869a4c1fcda2d4b23cd34f64ac7ace41ecfe5f93f1b10f7a89d8dcfc274f66985fa8c2fd467f0b32795d35123f489a24434ca7b2720ee923c83d44a8d4a4345a9ec11784a8e7222687d2e9a6d16a274712566d9c83da7489cb5968901962e7f0ff0f519e66303)
(br 82
(k 7 5 11 0x2426d15336ca43793732a42485ee05ba59b6529108ba275b51837a2f432531b8a85d12441e8261094cec8acae5e0f5a08f43b9434b0c2504ba699be86ef908ef1d61a89051dc49fa1f298187bcb5297790f226a8a2b4b0e73fa6c14713b8925a8a53030fe43ca32190f7a9152870f28e6eefa483ec0cf709dbdd03378ec565078d90f0b6a39b83dd7d0f8197c1ef2f7a8fd5360640ca33bbbe4279)
(br 68
(k 7 5 11 0x27a24e16ddf4341c7293256484e243e263591325690d0c87a5689cbd766f020ad5ce3b93e20640e12b55b8848a377b4c2486f95909699b5267522e9c889ce6e211ba6caca6a2e506369da4917126e12064fe2e38636f58686f1c3411ea1bdc26d20e818f2b790851b84b88ab0ae930ab95aedc26d1ce43c98afe0616d969d9e8869038ddadee0a6cad9771065dae568dd24a08cb5bc862a5d)
(k 8 5 13 0xb52369f9b47a9074986d5a836a7c3692183a8cb33925a5ac2446e0646eb2f716a0455a9ee92329092126f36841d26a346824cdae113a4f4f52b624e7b4f69ae13689089323759a69b4f724ce449515778938b93d2868dd6693092ea84438bf4990325f1b1ce2d9273f27a1bd13a6ce44997f093d9178391306184881d348aa9a51a4c8ba9ab71421bd263b2c9ed1a9122e1be569f847bd4b73d88f1eb21838e72066f0f6b7146206f71fcf749468cb14387832cfeef51d247a90f81850c54b78b9b41a73f7a9961ed15778b686f93d0c3fc6dee5bc84ba79))))
(br 131
(br 144
(k 8 5 11 0xd94e9435b32c25ae4047ad965465d84e9bc4f9d572931224fd4214650b664a0d9286ee2d09d6c9bd72a50b94e8ea36480a7ea12e95b1b226dcf3f5b95b089275ea27d97539a8406a6f539c22556739b21e4894dd04285eb35153ada533f52c6c25ed30892e844974e29d1424ec0444db5ea22423d46b90fd948cf224f750572a59687d2749b1362e53ab70ba2849d2ca4c25cfa28cbe1f50f12e5f0bf77169014da95b343)
(br 134
(k 8 5 11 0x13b3f172518b95364e49c5da4c4888d5cd6473972a59c8d924c48a945c8ab38d667f5b0accb6722e5973d0e25dc349c492bde7228c710d221eb738a345d90f5ba45b225b6d1ee6c845d6a39ad9c512135adcfc4f6b327038cb52737bdc49c3d733b15916e716c8710b6695c8ac96ed916e25b5b9aae51a07acd4bb5b25622e5b8f55a8e6b67112d9aae51221ef74b447b9c17f2d39d3a3911a5197639eb6b748847ce4ada249dae54b1b)
(k 8 5 11 0x24d272d22d6527b86993a445c94d4f64e156697bc54a98e267838bd44bb2eb71b12d14ab9928a332d3b9e889146b91722e6b33b8a84be3c65b3e362944a526719fcac9f99e33d4617ed32b67ecfd26112bf5b8a31121753ab7218bb27e930ab4785bce6364b5511eb1b9f90c2ad1e69a7f712289dc048a9232b09d698b9172914967e930b99f93b17f1b9ca4ab72c889adc26cb6cfe6244cb0a26a114233d367996d649585f46838d849f90e5a4ec296a73f92b64296369593f8982fd426c8ab52c6e0339368a32b646d3e9113b80ce434d1b9693f9dae66b17)))
(br 141
(br 82
(k 8 5 13 0x7a88f73c5c2e4895b8a8a52a3a5c0c45440d3a9b34895c3c5191b033c889bf542224f511256deb0303b99e39518ab2851f2b01e656fd256a30f2478ee44d062f6118d245092b1b28f1536c84ae934f9cc3e2e0f3250f3791faa11ea9b88f898f53f543852b223dea17cee17495d3d3749819b428ca14d89bc0d0f13781a8e56364c92928911e9fc0c2f9ee9f7acd456d1e1e5423dc54d2e7bd3cee28ca14d897b644ba6f0339e5626c285370f8092d2843e95b2e906890fe4bd0f2f9e5eb210da1b4ca418b94b8b9106a8a256e21e7b99f8b0f5649b5470d)
(br 103
(k 6 5 9 0x39d0d0bf49ce795a1a691035a9d44aca117e95ad6064850d1e448490a7b0395a86b25d12e5fa1a16a97938bf8b82e8eab50895aaadce24aa1296112755fc0d4628487ae59735)
(br 68
(k 8 5 11 0x4b559c44e89d86ae46c8715a94127572411292075b38afc3f93e5f8bf3869a04d98cd30d7b89dc3495b861ea310f5cb2c44ccb047a690389996a3368899b55b172366268f86816cab4f9b427cda27d470d38b24518a313e51994da4e92d0eabf8984d8d95fb84245b2c91364fcfc9b93a26d1e4fd6e1ab7089ad6d9559031424f5032fcd5766588f17d13103388e18687f89afd4627c535ea56ce289a8c17f03899397aa756e5d)
(k 8 5 11 0x9f1a44e9563905fcad3a10cb5cad425d16ac9027e569d55bf4468869d4572ed22136914f8bf09b2da44235ea364c99b85fc0e26654eadc9e88da7864cde5e45c7ba457e11eb525e8d558b94f4324ca8f1926c86973cbc81d3d3a2fc34a3c9797f3525e364a7cf49ac9d1e5f975422342adb22d49ba265b8183f9c5ce9d05fc249ab65213f4baa19f9ec2d51e14265c4d3f150e71d51e2d4f71e41ee062ee42a11427bdacba2d490a844e8fab910f5cb2e6a10e3d85b3eae4256cb3ead59297))))
(br 101
(k 8 5 13 0x21a4493567a5e4dc899d897a25472724221aa364bdc8a8599387125e1b13022547314e89f4b94f13e51886ce4348fb254ea7b2709792cde6b0312e07d49c54895188945417e628ab241344e38a340be69194ce0e4e2934ec3c4de061926d0c2454da22aef44c3c0e327243373d82e99513034eadc8a8ba05d8a9a42ea8c9aa864e434176d715193211de45521a1c9dee43486c8444a833129b1522a3649894d8ab2643431122e4a1225299882e489b086fa6bbe2a4d4449426f67cae1e06b34cf6261ea9d1d49395f89a34468f621f315bc2867acf9587b0f7319b8ec0eacf878972e89b21e97649f606b5)
(br 91
(k 8 5 11 0x448244ee8952bbc5353626e2e11548aec4687148a8c64a2a122c9a6a74da28d3d0ef4eb9c8689e9753ad92529344890c04f5149a084ec0642d94a54b0f0714e90d534469acda0f26b9e81c4da9d5f8939de49c9386598c3e1aa344849d129d296ef73844cfc0892ccbd259fc35b31311a23c339c53a3248d3288f2fc3c97e9b11e495b29f488711468d192469943c8849dd4642479468651dc44d7f4d64a466226eef2725345d4794d3d4e29d3d9211b2364ee91272364eeb90ee136651de72795292d43496a1a9f21aa510d1de49c8486c9eb69e9748b95549d920c645cca6d38921779170935fc9c4e857eb6650da9351d4449dc33d89d351303)
(br 126
(k 8 5 12 0xa54ec5083f91f4952cac07f24c34a3d9252d26570f0e752a2a2448aa4e860a1499272935152c5c2ecda29f2952c3e7624c4e833926454baa15d9b424d461bc5d3253a7b2823247924ca1908e707d5c86f2845e19cef498a87728451a7e52a595bbc498f60bf49c9c47c3d2e1bcb96788bd743d9dc56e2f51036a851e51a6d4a14b3b12952c3dde32447a5c525de1f43b94777a7a9452ca411e97296530f958acd3ca9c9c28e522944a54a8f12952a8cdb0f98c0c2acf627a976484ba7b035a88193da49ec1767ed90938a9034b84ae92b9257033db253a1dea306f1f53a7b1466d4885fa72552933116a96a2a5f8a3b585262a592721ec3dce57e6d499a5421179da5e4c67e27d274c6966d1b2a48a5d25924c44993f498acad4b13)
(br 81
(br 146
(k 7 5 10 0x40c97a0677cac819de770c989afc50dee818a14d84a49336a44086690ee9336939127032ea857f3113524e1e9682566d3489348afe06cf0c91b5222075b34855ae4793e95b4a4d63253605f3ca1af7033348b63cc0ceea5)
(br 156
(k 8 5 12 0x14b49c8b84ebd49390cac1a65f5282961b3b93bdc49a522e426e92536423249386cc45c9555a4244db4d80a96770f0c99089698e1a244939ee9a3bc8b97c4d9b48b8895f974908b9a792b0da91069aaa757e87b248795b5ad7e93988adc9d1709ebbeb23ecac49c1f4e32b499272932b2eafd9e22e87d2495a1a939eeb92b643c868f751a588f43d373752c0c498939785d24dde4b4d35f869a750d17e2361a7b081a3ca156e5632849a8419592915f9b6622ac4c43e965092ea4c4994d8b85361f4b81a1ac9448499b45461f031230d0a5dbdb22530f8195b86a24979039494923d2f6ccad4b13)
(k 7 5 9 0x1493d515149485297aa943d4d649d2b49b4c7a8a514a5f778771ea3d47ab4cbea50a68dd920ee6d52c3676f7141a48a5089339152fa4e42294c91a452a4c349261226d52d361a2ab152133527b491269eae6570f10f21e6b3659221e435289f21abf1122cc3d2713)))
(k 7 5 10 0x9d06d2fe06a114d2fe2619f2b7785da745f887aecd2a181836c349899eef09d43d7628449d9ebf5ac0efa6f04fa4495a85de87833d6a912628489caecd2a10d2b981cd4274f63b85a4bf86c4db2c92568790f26e25e9f031dd7233d421932b19294b4d2244c4ea5289c3c27e5d3d9361f517a7c0db2a5))))))))
(br 79
(br 141
(br 72
(k 7 5 10 0x2943b03ba96532b44c2fce6172f74b8561732114b0d24659252adcd4b70714e4d867c8d0314eff399230759486131a95a68f0f73893519e735f8bf9d92322a25d721f692ff294ee45448e1b07295b22533b0e6c926a7ba9eff0719d90d3aae41d48398ce2448d93ba94b6a313610d398ec9b6c87507673508bf21a7326cee29c52a4648e1b5b15b9194180bfc14b23adc1cb6b7)
(k 8 5 13 0x4fcb70e25fa46365a63f4f517303364e68f0e67ba1c6c89ab651e65a0c679ee11a40c83b642ea851f5b206cf39ad4568751b54a09657456de3647726a6495eb619735678cf0c94d6aaf743820e717bb651aa316e3255a364ad24a2746d13ad97fca64644d2b8a832d3ab967832adca315a51b244192151b654a7f052c3452993357b82ca265b33dfa32441c186832116b2b24b033eae5461927d234234959594d67a7d8182e9fe26b965a5c1352ea0d0d5b90d4ac5b0b71369856b4c899135b8cb569fc44cab6587f5696d3a3dc899135cb2d2e3dc94a124869e7114b0d19e4a467a94e25cc1c12e2d97cca1943b96c8f86896a830d16f2124e0b65f7acd60f5b0ab48dfe0fb294860ecb0f594929252ff658ff16f7fb2ceb2b27aab83ab2c2dc347f8a495d0d2932952c0ede434c916d03adc4d4689))
(br 101
(k 8 5 13 0x113031238693b0e244ab5de48c48d5a8923c918c9568710719ba2438c8d6e27b2333e4a7f81a743a8a210e257139193b2569dbf62a21e0eb94e89306d3f84acdb0938b255a24cd9468b782f24c54750863589d4dc659392794c8c1275713538ca646ff25626b234ae524d64f0712b968abca494cb6460a32384c0c4e515968938495129aff81c4d12a325a1dc93938430eb0907186c9e2617c2fa34469dc46a4a7f1359e9f60697)
(br 81
(br 149
(k 7 5 11 0x9cbbc1fa619685d49a06b920e41e5271094a255a0fe93698adc1e5a491724f49ec9eb6365fa3f48944da645cf515a93849d449d3a49d721753924d2d34e261f491dd5293f493a7b2d81cec4989dc9e5a8987d0e2c9172295921211ea953a33e126b8184b60e2452eb932441eae49e7633e0641c81c8e5a849a67a13a84d5c4257e6b0ad38b265229496c1db325)
(br 157
(k 7 5 11 0x2964f0d22f313f4919232514a7e8b93292526b2748cb45290d45d122245c9944492593a465a5b2960da0cb512da94648fed38b9370ada58894e96e071310120315a88a506b1566d968349c4b54ecd64f0724e83a4643431c85925542445d31c1c489c3259a844c347aa1b612021260e92cd41a45cc961a3248990891c04488c944c1d259a96d4af7)
(k 8 5 14 0x123211ee2261229509a8c9c528d94257e0a548afe2e2b464a966f25122535de4e4ef07590bdec220e81cb424f57838b7328fa9d1b264844b260e17c2fc067292bde6a29f352124d49cbbe5b272a22464b034787109d38d5c80ce481c944955b0994c8c43414b274496e5a8192748e13130939889c9942e65a777792345cfd262234cf8b94f55ca7a129191c960657492a945295745d12324630321a0899c99456c24923244e51245d932d2730936a4e264852511a48c5c3be4a53c44a74ff52c8c5693d425222b456c951a439232831744c4cb74b24e203158b86b06b4490733e5a693d47792783ca64622f4b10944d6c2269641c3599289ad9a626ab)))
(k 8 5 13 0x67ca44ed2f92c5c4e97f1307fa5c69a96532b09d9a8a19584944ec9e6a1bd291ce56934b82d45296a912dc341924e96e7690c8def0704eae450ad6562841b52b5f93691093a56bf35a742e4b517e91359cc95892c5e964ace6fd818fd44c899369169a3c4ed124846d0b689ab83f8ef34c698fe59499231fe06c905169817e62c9818c91935741cb6894e8a1192424c99892928647030fe4241c50ec99fbdd6aad22614a5a8a50a514b235ca353a27a531dc104e6234e2125298ef3f6c9b46ca95222d432838ae51a9d0d93689d9e89d2957e919d96c0779fc8e4a0db255aa6e06b7))))
(br 119
(br 81
(br 145
(br 59
(k 6 5 10 0xf60f68935d241d512cb14211eb122597271425587f49d39948b92ad4b2d02d246522464a2ac56ca672d30d249c489a4d64e49c8b165c9d2624c529acfe792723d939655221e452a2556f7)
(k 8 5 13 0x3dc958ad38c843dd127324e7b9ec0d76b3d92b1ad3a27a234fb3914b3ec94f30307b8699fe53212de861ee27479a5d265e1ec449ac4686ba59a7290f61ecfe34d0e799cbd42464e1fda62b48b9feb614435a9c819a67f95a4c4488924c87252195727f4e8890ea22a8d2586543d267f21cf2cb11243cf24a41237d94d242894b948a14a642590fe50ac42525b53a1eb7a183586b7ba24508ab349a61224d11290a62797bd265e14f0f2ada8a7a2adef4915d5461e52eca15a52a7607299287f1340e19097c969ad128f10f21e6b2f90e1d41f692b13f9e5964ac3fb2c468d2385623d26a5e69a23c798187f7bd6c948b12b34307b81a02406e74d3cc847b825a34f212987cad124888199679589ae726d))
(br 149
(br 54
(k 7 5 10 0x9ac2458cd349c844d6d656642cb0930753ca9692fd0cfaa95924e2656643392722b4ea1228f928fd4962612244a6b3187cf496879126b115689658fd16349844a766acb8792d534539124b159338e61cd3a4dd55849742132f0e68f9b84b1ce1e9350c547e83da853a3d5a643c34a8438c24e614b97ab51209384b3e7329)
(k 8 5 12 0x1572ac3ca7b4d046c3d9621c2128dab9ed4315071849253f88d1432d55847d7e06cf03f9e61e48a9490a1e19e0656c871762e82e91eb66750850c545acff0f659153fca596a24245295095605d3c91cd302ed2e2f354f529448559d5295287d0922ea9a890559f596043a5b2c66451fa176891e5092ea862a770242a123a4d3d3c92124258d4b242a133cbc11a348f64733ce424e1e1f47f2963d54267add35121264953b2127232c7f4e9570e29d94848c967b096785e4fa21d4b44b2c2349d3f8cb1229d1497e9e5270f08923487659fa24359536f25641a52621e93b1d34468734ecd6c221e9311a4490ecb126fda4a862a59))
(k 8 5 12 0x6547844d44ff1509bcd5ef2f098a24da11e3faa66d242cfac8cf19c3f95a6d49c9c0ce1126736a4c4e12731afc3c112454ef2d8b8891de4e0f57b9ec49c5c3b8529b65b27a1b4c1ac47a535136857e73212629cca42955b259b88908e2259621e4e54d33a242da1e43d126db58fc43672235962db3e4f031fa24efda0859534bb9792f9c8ff1fe5b13a0f24e5234b98c0c4be2a2ae87a4e5b36a4e7a1e4284bb1509338a955a1fcab0ab979a681d6c55c49d268628416eb693938bb29a93a4e5e590a124d5a24eab34e5e25e96b8434cc69a2dc2dcc7311765b9944396e919c9b51313)))
(br 93
(k 8 5 12 0x1c27913a694ac49a9a534d33d0f22426d509dc498675293a0d29d45434877529ed220f636a4c8f07b1b52647cac1b475115339752610667529dd42fd08d9b9214a67611a6d2267b1264550f46ca4ca4e49fc0cee23c1b6526514f3d13f8194a770f64f64a1ee264f4883694b3b1391662645c8bce6c2652060db39468378b6739266d4ecf440cba529dcf21172274dadb84878da8d22e536428a9743d89140ceea5206508f69d44adc3d82fca42c92cda0de6d3b9150ba6d4787b469090d33deea5905b8e74a65e512c9b449a523dd1b15295221d45d2924e626908f5a69ec738ee4783ba3cba0ef431ce5946c543b8f748a94f2142910613d8b5a84deab0924892b39a4c7f1421cc0c32d509bd560dea53f98c8aa5a9ca5225a24e43431432f709b41a7174bc0c66790a2b2b2e8b71562ae42a53c9dd12ad)
(br 105
(k 7 5 10 0xf33d12336cacab256a514e49531488c92ac594e891106479214a522175266d52bf4234919587aa7453a3556086369e452a44738eeab04d489233c879246de1e42687792a44ae40c89cec48cf26d3f9ed1e1ec3eac43ea742d91248c9092158cecf69109d9ed22771623a81fe474323ed6246c92523fac4918679396e761bc1ce5e911924b959b526ad)
(k 8 5 14 0xa5c0c1ee973d091c0cf227e91c0e532b252a52b243d2716c939ecde0f703648c91270f0d6174f7035290f55bf42b873538299e4b60ce3de765b4387f29c43bdc4242e9e51f033d8878537b9bc73a1d561c237b2416c5d0b7033dc2526ad1ea21e763d41e44399ccb3b3588d11a9311e24cf2324c2424499e51a7b81adc5be1e7b884a4c875683c8c939a4c235233dc0d6ecb12b8a8934381fcb6691c54e0a29321c2890e1fd3d4996c3d47d3790eab56849c8c3d646449ac46891a7a7949c0d6e19e7ba0c6795a2e47387a4c39a1c9d9158790e24e93569fd965915a3244eb2dee32c65a1c56a247b8f756a355620d035b8a14545688d65a242b44eb2d92156c939c55b2d1215d426d07344844b9c55b2c39a84db271121b4919cd42284894ec0d1eb5))))
(br 129
(br 59
(br 101
(k 6 5 9 0x3dd3129e2527d2d869212753fc8d36b50fe1fcda2d449652b11b51e3fc4b4eb2307591cc47fcad12a302128fafc9c33cfa7b92b8dd3d6a97)
(br 146
(k 8 5 13 0x1762ed429316a52a6c4887b11b91cfc7b8674886d5abfc649312ecf2534288db23489353626c0a26b368ce246ff3da4436aed26ad08d5a81b4bf3f0be795d87f0b7843326b73f279ec4a4da4fd3652b643f8e71fe7ebb48adc176912d4b14d848d3128a44176427956842475368e6b506d91aed422729152a3c1725d8d99e975423645c9f46c972515a9092e45cc344b6123c935621b4b93654a0f74f49ca7cec5ad945a9722d6521215cd4d2952c6dfa971fe45c508f748ced4b9889cbdc7bda49da9a2c4c924eb7271263c8c996a132b0ff771223f8a6a4e56ff4b898abe8f2f64f65613679a981e536f7abbfc2e51e0d62bac4f34f9192b0d23d0b63264f5117e2e52f1b15f918c993848b24b9a78c9a8cb43652e36522f702dc8dfe4d9e54aa3)
(br 126
(k 6 5 8 0xff4e4a4a72a51fe2967228d934d0972e45ca969f3b29252ca42d6b65254a27e97296531b048d657249c12f7552cecf331)
(k 8 5 13 0x13512dad84dcfe7b23122aea420a39d9c64f0d0f62d4bb2f8b525a916488baecf33111748e7e24526244491e51e1215da4cbe12c7b3893b4345ccac1ad728ba3c4c50d9da56bf2423d91711e3dd4b0d5cd3d464f4938bb8b9179fcc41473b0a33dae64f0d5bce41fe895192d03ca965a2d44ba967271a78ff0d33c8ec5a85b1fe5f44a8c34dfe1ec4696a3c9b67e0b12b646ff16b3f26a6c2d89b3c8a69fdb25da94a78a508d26ac5fe97a48e727eff27e1666a4d42955b291222d56253d46569d6924d03da5d6a5295a25c7b519c47f8ff5bce211aa112ea512ea3acae6562245aa46b127e1768f46a6ca79722fd232dd12a30b74488d1468970ab45c85b4489fa25761c52ea50b11c94607147d3c9ecfe4622438bdd4a56cb2ade2b4e33f5ba461b1b))))
(br 101
(k 8 5 13 0x246a706ccf51e46d3111e11f2346cfb5b3dc2c4f73e9fd36b507f568891fc509ed1e07e7f23c1e49ec95fe24aff0ff23349927b0721e47f91819d13ac87998d3487c95fe8d53839a3c919371093ccf5fe7f0f24f6460f323479ec2627919d4e1e4fe8d5ba745383c879919fd3621248cd2a12d51e24b1b0ba92c9c9c91b34cac284d23ccc4274fe1a51e2c4f323468ad0d27d09acad62670be19c849d51358cb512a31925082462fbd4de794689eb3c4ddee649447b8c93d9f56a97)
(br 146
(br 71
(k 8 5 10 0x9586f5f9cc4d8fb2316e28c518bf269cca30919e4a47b5292b5386f5d9a4294f6296522d446ca61256c398f6a711b5f936a307b9e89b4a6461ee72bb34a841745dc8e7a9c82e8a769cf69612e7b1319c92b21f3d18aecde2564f51b5b85d56d5c9892b2b646a38486f146752125d12606f1dd6cba1fe46bb06f5dadd367913d2889aa9cd21220f6a73e9bc48cd52e2849e97eb71421456e9b10d4889d34cd67e0fd9c935a78a10d3394dc9d4ad9)
(br 81
(k 7 5 13 0x24c4689eb3e36246ff7ba44488ff23493538fa4f450a76560e61cd26a15f8bf3dc338fa5b1229d4d9a43d8cf14a69488cf44ca8a95633909b9b87d3fc1ecd2a14e8cf1365fcd637292ae9486b468fa0fa1225791bfc4b86b539fd6229c52a522952eff04712cd27f4d9e44d89b9e6461c45692d4dc8c9ecac91a57377f893cf49ea4f2b67834a457f09)
(k 8 5 10 0x934a4710de1e4f65da743da5254d3d4a5fe2fc5fa53314987b1b2252ff3d9d52ea121e2852e938975f86c8de97a78a11e41e53a7f8a75469e7b4da94294959766f48869a94b10b17f8b127a48e529d37a444e89a589fd3606f9e87358a44285773902fda47f9187348e932909169c2526ad17e12c6c8a5539ecf225a8d9cc9e850cf55a7b4883d9e4bb1221e5761ed0950cf51a17c5fcec7f9ec2fd3a50b644a67a0eaa156aed262ec2ed428d21a279620de5fb64ea0de9d46a442352311a2ea46ff0ce25c3c9694e6f4e9e536b7)))
(br 126
(k 7 5 12 0x1ee73270b73f8bf1689ca944e692ad2733da58a52732737cb42374927f3914fa4a7212652942a3a6852d3e7721ad8ff27f0f06ca5cdf131223fc37dacd2a79e8a713a28c9e946a74b9ce532b25244d761134ea3cd213a7309d94939899a5220de694a494d24a9a9223da62a73d524df131fe14f4da7c84f331)
(br 141
(br 71
(k 8 5 12 0x4247914e86a345a8bb0e28946cd40ed4e2b61a2d48d112759a8e4536a24ac48cf2244a34d212ad3a87912f0944c5d83cc8d4ef546bfc9e97e2ee6e2ed3611a9d0ca5fa444da261a1768952d0989adc3846787fcd513adc25424e426d474919f213c819d1770aed1216e7b1599ea422ec5dd6cf59aa85b25d11219ea319eff5089d26ea10ae4ada615e6e9b5d92328491cdc50d3473a4739539a44e652508a6a9e8b9ce11b4d9bce5b2a5)
(k 8 5 13 0x12229d137f9ec29d1a3fcbf1ed3a2245f8f69d899fc868897f8895fa6c5f94d2a72d7f8bf246a6bfe7a064a965a9c9c43a942a7a7844afc112cfadc9c3254e294cf38d3e1a0febf14d96bfe264e494bfc4e54dad9fe5f452b3c9c93759a7a5c489121fd4a244893aafe560ba0ea8bd6d92918972929b528650e2a505baee9a89b79fc16f48d248932517a6afe6ea30be2fcff33828dfe630b77f9ed2248c7d0914a656ff4d80ba793da749194a58a6cfead))
(br 156
(k 8 5 14 0x14a295377b85fd6cadcdc52e353b210cf7b90f9e88f9bc8ca58389fd2352e6e53ca59370f53887c8cb2c5e922fc49e9e2fc9b7bd36433102454a9dbde4229c4da3c4d8c938a964f0d2aa918b19084e92d3f97e719d89d21f559e884a7b3794cac848592529d17653d461e164ad90949cad7f1301e53a7f0ba8f3d8c917e5d0feb5072485132eaecde19c8f0f29b07f3c86f48aed4a1425d324529179685d2c87f58893d6c98afe12a310f4885f19d12bb49ab449e1a48c8ba47512473da494b2ec48e624c6970f136a681fe46f56c88d5dcfd4e4a5210d91daec6c8f6225311490f53a6e6e093a6a7e7b26e4ee1e4b67ebb8982b69a4dc9c24223ce32786d7c9d92289afc588a74da7689cfeb6b7)
(k 7 5 9 0x1b26494944844a8e5b1712dad93f9ec8c9da9643ea226f512b33d9fa42274a307129db27b1129b93c349087fa6e924489d0f627526448bf48d6d93310c94ec32489a5a8c44aee620c9569ec3795b44aee5b13)))))))
(k 8 5 13 0x2945d95969ab44b867a6c4891224b5b5ca5d1e15612d6a8f13691122adac89127e9b5b841922a8a249752c6c478cf26c5c8e68f8d85f2564f6762b444c8da645d6f8da3d460a546ae44d51e48cbe895d895a2444d6c528a5978589ee7e930b55c93517d12bb4b89ca8c2de733d0b10b13da4d2e2b5760d996c8c5652e0a54bb9e373f27935364e71a69ec8c2b5a64b9ce6cc6c5193f5dced1e24c5892556b4cdf5b48c1c29aa332c4b922224972459211232522a352cbc2952e172a52d4de24452ae64b079d89b2b49105aac51a2ed1217ea348cd45d8b9225464bc44a0f3b48a9636f7)))))
(br 139
(br 81
(br 82
(br 59
(br 146
(k 6 5 9 0x40c10d7534c6c8daa46c85745aac459394b50327c286a98dbfd225b0fe1fe9624ca5d444992224ea32d0b68b81b24498bb22ea23bc2466d359037da4d623fd3679)
(br 134
(k 6 5 11 0x5b3bc77bec7e88f83d44122a97d84fcce0e122a495244bec112ab83cce5e1f7479ccb42ae5e77a2c4f8ab47838a929103f17f4948aa43f9492fa25f71b)
(br 126
(k 7 5 10 0x6d1726702faa4c933a4c19df619e0277a44a792b1eb292adde8b192152fb3f8b92967daa47db24ce32464ae4a78f57794f81aa51612b7f9de671de8b28219ce2525b213efb29240e034b94c6d222d11ba4a3295831d2445cadde1194e4ca670a087994d3d4977a45f64307f103a790390b247d8fb97aa6029b)
(k 8 5 13 0x2e60f391039cca440e0e20707459038d90752480c0e727d1264490345a3622c4496db227d490cb033e91b273011f73b15222ca932c0cdb4d19248464cd4e236479464fa07194b242d881d2cef1ea243fd3679568ab224a9119ae9293e881d255a790716488b26ca920e81b26620f2479c6526da6bd4838691e5eaa48459e4a93e84d60e2b3498d93b07dd266b1bb69f44ed52276a98d817e0ea9458ef24c1da6cf34d2e8949e43c9b42fcec8dd255b150bf36522368bf1125b136a924617f5b2d8a92b271a782a6469b98c0c2f871036c9c1b64e755fa46b61220b7354fd3427c49eb6bf489c692fb8d838ca4a5bbc19e823647149856bbc5b8a9a79341949a7148d6e5e2468f15a2249fad97c548793eae432493368ff24c8f1526491e499b66a718385c93f1b16d2fbec5f93126aa3d24be1923c9b4e209ec95cc0e732d))))
(br 69
(br 135
(k 7 5 10 0x1012a210e031926e19c3297e5f0d1921fd2fa68a4c054f0862e4830d7ec5480a3253672456eb3526e464ada486b0fe479586b22480b3c219714ac8e7f15a3693535935a197e76930a7c06724a4a6c65fa5343fa6e4a2ca5960339232fd9dc0c8a8a197c2fbbe828c897ab499a2b4d29a2fc651204be2afdb8d355246c9892f8a97c22a6da69337ec0592f5)
(k 8 5 13 0x96d84ca3d66b2f05f6796c2259e3d444b3c7aa3e6aab02265acf1728f55c6c364bed3266928654adfa07f1724497ec24345c8f2fdadccc19da72b498a90fd548258ba174fefd3cccdeaef1125348913b4adfb5d9984fccd250a913c9f1fc3f9b22d90e66fdbb82b64a9cc345345b0b90fa793fa4c4acfed9af8329fddefda5c4c2031b496b6232929ad1a33c6797cf208cd365a94bf480c6ca7ce4ca27c0c9369fc9f7a8f59a9371b29e8dce44789135a321e55a23d37259b8448be20f254ec5696fa6d2cd69f1759a89cc644a5fa466730123325a5b3cb703))
(br 84
(k 8 5 11 0x1fe5a21e797e9944f81cd2c9590d9a9b4ce41c8397da61fa673c9ac41cbe34d3e33cf24ecfb21e792767dcb4a085d25ac995c94fe7121a1b4b619c92c1c93afc83cd65a1fe8399da644d2f26ebf1de24e9b0d1de40c77944ce5fbf4ca0a6630b64f38a4417d626987d44c5cd854d1c65a2564b4717dbfc4ecb6cf3392d077994cef5033ac61a6c90d21b0f7ad4e5e3ec5b1150b65f3e82dd84949f65a3d61a6717e3ee5a6c83ecbf297a9fe368921e929253d49e0fc0dc3c2da4a818baff33857448196472d1232fe934d1f64cd15a686d06da6bd4533721a40cbb011924849499606253657abf448cfb9686d15c15e6e15e46ff81c94fe9b)
(br 79
(k 8 5 13 0xd9172931fc6c9f49c93986a2449c6cd865e3645ba685f41c93c0d0d9c85c994fa40c26a6b279a436a4c349125b38889206650d222a693eccafd1b2196763f656257237dce41ff0364c94fe9d24a14186cbc978c961e6b07998718196120f3512581a4e5b9d8fd17e11334afdfb339592f12fadcd44de521fd0728f399ac0df6494bbbf4248c93686d4e84953a4517e496ba4e448c951b0d348fd6c9ac3f4c20f9b24e4650ca15c62491b5264dd1524b5b3fbec92913495261a4c94690d2de714496e972d08d226764953b126364fefd9584495c1c46d2f8bb9c444cd4b6930a67f7db4c4b50d4d4e226a5b4889a92428f357d94d1201c8af5b9ac0c9d8ed1e14f29becff1b)
(k 8 5 13 0x3c9c49b1361934d2c49b968488cf57e522fd934d9ac1c7d8bf988c99b85fbee921fd4b388c907f7dca55a1fcc97a8f51925b6474d9ac6c2367f64a521f72d4a494864cb6274da58909fd36fd162076b13c9724dd4b2a2a5c8e532517e404ca1e47b0f243d6265498c91e4279072f9c51a1ec679e4388a59ad9e67488259fc3fac5362e51f3908f5c87d23ca64ac7908f9587f2472b3cd245692591ca526246937a84490c4ce5f351124561e0f28d25e8999bd4c6ef)))))
(br 100
(br 54
(br 150
(k 7 5 10 0x46c8910a4ee722fc3fa9e37311fa29a8948c3f94f4f1594545fd4ca7311332fe632b8dbfc979299c90313effa693948c5bcbf9ca5e8925c4c7f887278a3cec84899cec27e672bac9c6da40c9a909aed1c5589f95ccd7240c33a9a27c97338988f22697a7c27afc16d3f1b042cd48d358bf48c0eb707)
(k 8 5 13 0x8ba1898bfe371514d95bf49187f15ca995897d6cfd898d312395aa5f6932867e8fd0f34d21a3f62b4b34df6771f62fe0244c31a273322697d6c9c92f4ce1f31237230bf9993333c1e1a12679093a182f9a434a165e8b13ea1bec47c1e2a524a492ba8a2c5483fa753efb08f33c1dfb3b13a07f2523fafeb68b989239c8bf15b4f87f5fcc6361722149e9f276bf8392910b397ec0c48c91d261a3f4450be8494315b1ba497441d0a8d8a8b0c3417f538de544355242d666208f839453aab42c883a1d52fd9490721c41e670d14e8d21e4a56e42a266a22499aa4449075488707fca5130333d442ad0e2260679097cc50132a2a112469951599815d1e3b26671958949fa6581a2c3fcfba48634566e1fe535653522b372b8fb234891126722eb63fd2f116bf99871256a5a248aa568b0714fbecfe1fca953c6e9af5))
(br 68
(k 7 5 11 0xad05f2dcb42e51e18c3f9c5f70d1292730341c41e771508f6cc353a2270d1f72f6984e9ad2f11381ce5079682997c7da1c42a520b68d122459688d9a85b23e1a710a62a2477d9fe369f098c6e064a4568ad97c561e1270d03ccee5f1540c9c94d86c4ee28b)
(k 8 5 12 0x13532d44a8aa45688755a76d30395f8bf458459fc5fa7239272659dc0ca089b95d5b4f8a72868b0f51fd5a56cada7e5a8554c6c1fe86cb63609394c3c868ff969fe4a21494c6c4a4e21fcd7254f92d50c968ad0ff2d81929a5c94ee126569c452e268525a29dea16d5a1291d55b254987acb4928f54b636ad42aa4498fb429dcbf2310a2147e8ca42944fe0d2534ad1750e0cafd499e41fc694d8a6cdcca4b426e4afd2189197e6b03ca36f5a6ab4be85548a5bf4f50937e8fd7acac7a88f9783fa6ca4cadfb3b1260d679979fa5f4592d10aab10a80d2c34cf54286748becef15097a3e668193317c11ba7cb5fe5fa44931f61f6559c5fe4b5350d65d5f90346cbe855488508d8d51a4cc8d9c50e23c54847a366a714293d3f07)))
(br 88
(br 166
(br 73
(k 7 5 9 0x11a44d121ee56670959f6927a9e42f8fe1e5298a8ef3d82497c4a5eaef44b940f28f0fa44bbcd624eef3d9270f27f159a3a861e64eef7d9dc1134287726c34515125d35aa47d869becbe4cc93c4d014ac93bedde0d22b6261f6521f4f2fb3f88697c514ae2f9ac4e6033b0653c8e59dbec1d86735cae1e6d)
(k 8 5 12 0x13314b35b3c679de206cf26634d1aef948694793c8699e40d1f2712ba2a66479454e4d70f0631ec9e3484d0ee4cda68511b42bd61a2243d9297a9646990a7abbd1a069ad956a91eaef3e8d312393a6643e374912f7dcb492a36a58fb87c0cdb351528d9010698dbecee46c3fbec678fe449072370f42aa4224d21fc978fefb1730f42b96764cc3bbec47c0542404a946c9ac949ca4ae5818429131b26b032569a9493cbbc1f679acb95ea5d11b978978fefb4ccc614e6d24b0f8192f0773fd3c428fe23652f50f527d2c42c0c454ca94c3dca4a47b172448f2fb089add2494bd5deb7))
(br 150
(k 7 5 11 0x113810be266ab47c1c2b6f54964629f23838496467f24acf36c0c33eb22e66a18c6922ab91f63fec28942923122894a55a3ee5e9288f33e72e511248d073a8919d444893126a736cd6c21fc3fc0ca38fe95bfc9acbc7f83297e6b07428cf122ff122136ff67d964aa9)
(br 134
(k 7 5 9 0x11556c4beca0b6899a9b4244b633e5e22636a925e4d45bc962a23e467725e92a722dc1762a63429131251fd0a5d5487f4bc2365d47c1cef3b26e52c95c3e4623e2a34c8f83a4c3b933a48c64d59e42499d062a214892a60e22a23e4749089428ab54cd636f5)
(k 8 5 10 0x20f0919e26e5325115a590948e7292bbc4d62a425418da4a4ec47c0c49606cf9cb944e64646cbe273019d84497c83cee2a4d48d82dc8d3794c0e4a7d19e8a93513b8aaa63640e724ed0327681d6e4a494699ec34e468aa4c8a85f4492919f392532581b951a2076148c81b3ca4949b0c5448dfe0fefb9d887c8d2612729157657789b9fccf1293f99f1b81c94db5d127778e59791ba393b46c77921b6ce484a1e1fee529f298dbd40ff0fa49ca2448da6f2981c96464960e16d469372ebd484a5297824c72a36b294d0dea0fe590fe43e825d1ff25a4bbe2aad))))
(br 112
(k 8 5 14 0x26afb425271ea86884a866b2f21a9690d5b8a12fe6a16f2d4d427e6af581c6c17e97c4e1a26e4ecbe3d86da3cb40f6f507f36a6c4fadc4ecd66f1b8187aa748d93c86a244e6764e6564e4a1ced169313a4957246e533587cc42864a3d4f23bc50ea23ca530f282233039ca4a7f2529c929253437a94f4e6064f728f521ee5262ac8f51eb590f63d51f4f81c6c4c6064cc81ca66a2068f3be5b391729d8a14b5df25368a0d3c949ea4c43c8acd6ce25ccb69e23e730325a86bbcef23042a766a0f69b8a14b6972b9ca1a2333b24c7a93b1fd268b8793b14f1946e06cf24a4b54384897bd45c8b997cee1f150a393b67afd1610d2d9357a93d3e26a6785f05f568dc434d23d4ea4f5fa2c21abf26af527a7e660db3107da46ada2ca49c898a86b209c95b5cc8516b53e86796c9c85ca86b26d07123d6a9f4ecd60707)
(br 70
(br 154
(k 8 5 15 0x9f1394b487c0ca79314d89383ade5212643a75766d20e4d8ef5d9ec96835d2c35cadde24b4b46e06cf11e48c80ce4246bb4799f1b0cf23ce280c1eb21a67b01653a96d36524265e253239c994929339ccac2670997bd5de22a87ccc42519253392fb3d16a111b7aa324587f3db644a6369c9290d32f4e5ca0dd3e26f29131948479a4c6e524e0d7295ba7ce2266bb0da274b3291292cd0c52c69cce1a2835b5d6132f17642542434fb96ce5de89)
(br 148
(k 8 5 12 0x4241f5094fa24848ff8cb3c11ba5a7d123fd9f4909244824d1248a7e9644d2f41e12452363fc7dd2c9ba687dcdc91913139c8adc249b839b44f89f448ef524d92c8488489b65b790b24dd269a244a5a1f4956c5423d12165312455a46c9ca3649a32fb9686d0f69b4e498c6e06e521e1f70f2c89f2b69627c4fc64ada4852da6ad10f49a2d4248c515caad14591891ab66e592461b51e48dfe9b19e26e474b81c94a58fb978e58d8938394b2667dcbc9894327e471b13e424db0738893296ff1272f08927dfe91c6c24c9f2cc1d5a2068d8e5babfc7f9de27e061437f9fe3627c7f07f5da4c838e561e36ffbb96433d1633cff225ca9b08b26e77a25ca16f3716e6b36d2e9af5)
(k 7 5 11 0x7f7a885a7d24929154bdea5905f1fd0f9d9094bdea1ff2d25ef531b941fcf6679391fc268fe5d25a83d1cbe8b1fe84892cb5de4f87923684b949f9189f838933fc4286749bbcf624a59212e567a448a83cc541e65f097a8ff3d4c62dd1503fc4d6f2d113273099696c9325ef54fa2483889236592f91b23e021152cc1d16d9)))
(k 8 5 14 0x40c244f6113038dc8c1c448c96070716e52d2626c52e564dc8e92246a1246066d02fcf735488365ff07548ef3d5122442369154912ff09f9a92b41d5244a4c7f8d3838939292777a840ff47c8d4246ca754872a473517e7fc6d22236ff44c0c559fe247035088914e930898dbfd52f536d3452df624efb3887abed6e293230393884fd8c9b53e46fb8d94f0daa129e53dea1dc9b44c36a856f2323634c8dbfcda89a6913123488bf548934d4be4ce274d09e4cc81d6e4284899d54449235b9a8ad8ffa7a137913f55549c60f2d136127233fe9227cff1363cc8e061527d4bc41dfe41e469b04fd560f09968ab1232c916790ff77891d2cbe3fe0ea908b3c92341d532d1162fc95a85260f252d7f4d41dfe13c7f0797f95e466d7aab44054f4896a12548bfc4593e930b7438ad27d265916e7fa6e0efd))))))
(br 126
(br 82
(br 69
(k 8 5 15 0x1a6272812f9ec3b89dd3632b715a1dd6e36487b245261eb7192324ee34c5497265498d94789d1dc92b656e192e717d5a0d29d202a97ad2c69869649272930f0f587cce029b3583eaa43594224c499ad534b0466b26554b3c508d3649529b2ecbc2e42aceaa93b883106a97a8649dc832367b23dce2441c9226496e060572ec9281508ef2844d87791c5b3eaa4ba404f541ca591ee71927a9063248f73cec137072dc0c978931030733b4cd62661ce7b3fb4cf32128240e9a958c905c994fe7b15234cb9328be6705b8193f1edb25093c4cd52509744790eee1423c895d74d33920649a03192fe1e50d969212432d8392d0f65b0b933a4e33591029c8816cd05ba0f64fc6723eef2d27f39101a48b9a19432dc8fa6c6447cac698931e64264ab69713)
(k 8 5 14 0x40c8dcbc206731310249847a06267f10f4cc34d2cfe1ec3ee425fa4c2fc655b87f96c3f994f6194bf47d2c338329ecfe9b8187d2360d26b1f6655b9fd3e1361ecf227c9b2dc0c55879113558f2d9538d94199c3645b8983da9c9b3c9fd029d0fe49526252929e5361f6910418f6e74e922485266d7784891b3f9c53e0539acd2710d69104899d4e4d9e4484d64e91b4f8dd1bb214d9fd02d324a3f87f899592e43ee43290694898dde172ef1724a4930d29177cbcee10727ce4818ee39c925363239c7f35c846c85b244f63fd061ecff1340aec4989120e9381848cbd762825fc4c3c890913b2a4d3b4302d9ea9f9097f1b3f87aa86a5a0c9103a995762ed650d63b9764212b1e4e3778984ae9b19524bb0f217c5d9dcbb43a5a4c818a1c84fe242fb4987f22b212368790f49cbe020a27f07e930ae4f41a6ccea9))
(br 100
(k 8 5 15 0x11b4faa42fe9246ca756dcf0d0a756e5e4be7207fa7aa4a799c2cab65209d3fd6e42fb023d3a8b5f85661a7556c4c569495b89321c4cd0ebf548a72b47dad44990ea9080aaca0aa6872f25e2acad4389b4bc7da1d531b3392b2862d6a2fb286a92fc53d3a19d5216e26d4315b5b9dbee422a57f270ba2fd0d9f847b9d0d17f2b4eccc39d3a0a29b548fb2e427df759439595fc6cfe2b45692f4fa15a623c47a6c8d92b42aa42064aad1522e45cd0d0e2a5252e65e16e52cdb4908fa4cad7f0f45c545595211ee7908bf17e9b25a92a2624490a042fa149e9f8184bd26ad2ada707)
(k 8 5 13 0x24d234b0ad4996ebf0ad49bec1267f1fea799d52f50bb40d422856a28445ad67e7b1522ec5daa52611eff0ad2a4ce93bb840d6a5da847f96e2870190a444f9257faa5370707910f8150b744e8dd6c8454cfa5a452626d2b4585653ae7152d95d8932447d9193ecbe9d698ad1568f26c19c8b13a458e4aaa116ab9901a5b9c679f633e0f0305b966ca07b4ec0d6a41c8d9fd520e783d4c20d6acf45bd4549a623cb74d9de455037a869cbc4eaddf63bc77a4c3fbd45dbec8387b23d6b03ad93f3d44fdced3a79ae423d4679eb4b13ab71365483fa756f4f2961266e9ac1fd3a7b5384dc1d5a2843ee3624d03b2a756e4719e256e73fa0617c559eda7393c8f515a2a4ad33bec7a925738d33b8beaa4a1142b52b4b77dc546997615671143acc6c47aec55b4eee1a67a93d370715646d6e22c33a75420d2a15ab750e81)))
(br 86
(br 82
(k 7 5 10 0x29c40a6c3bd4e91136484a5c960626e35a4c73c4e1a8b16222a4fa4df622c8d93622626e7162938688b2631b1925882c4db4594c96067f21a53891224ee0ce3bcee8aa24ba4647dd647aca440943525de899090d4a440a5a7f89386d2e263d490a2c2de1e39d034b0fb21f254086d3ec1fc3e5e4cc3f8ee9cca41da2c1d64a8190a6cf2bb)
(br 88
(k 7 5 12 0x7f0aec95ce3ee5a15d91c960729424918ff4785b49a2416c83ccd1a53855c947fccc81a9d36212770ef3ba84a7049233332f8c9594da9342883a4aff20e329430f6839cf253bcee41cce93094c94daa74891b1b43da6c19cda1b4495039185f104368fe7e593da4cfed3)
(br 100
(k 8 5 12 0x909ac9b1134f96c27655a3d021ea42a3e36671361259dc56427f1ea818854790d0fe3d50a2369f38cc42361e8dc54be44d128b1f6739251ce90d344550a3ed2639d0d263152da061e0852da7c26c9e24cce08393d026b4fc960620646c96811ce4f85b77a2412e1a81859499b4fe40d0d12ba69ce969b439e1a8912510b3187c55169d05f1371b10a4d927070fb43887237214d92149c3cb606b9d9f614cfb8da1c7d8ff2372583a6c8193326673a1e1a93338bf1eafb10e4fc6c40e961ad0e4997cfe44c87a272f21f43282a1c6c87a371545aa420f13968a6cbe2a29c73d0c50d164fc4c9688b738fb49cbe8a25b1321a83cbe661f6839dca3c0c3ee5e93908e74944a60624b157dc84fed3)
(br 112
(k 8 5 11 0x11b2fc36889d64724a4e243c89a15133112649509125949ec49a267e0878796c1ce878d9fe46911ce23e0626c3dc64459075f840a2c5fd0c5fc6edb297a93b1199d8bf4a637071022865298a470f92ad440853bed23a59034b6264bc87cc41fd032341e324352d8484091345a8446d02243074f9070bf1b4396d129d0e5a28878d850c9421df644e4623c91142754dca43f8a11d489a4c0a30d48a1e7e59368245028cc349c93789c0c44cb639647093d887226e506343c6c739425bcbd12bb)
(br 148
(br 70
(k 7 5 11 0x1ce7ad2d02b522c4ddce34d269117648d6a0b3073bc73b9522871ca4082ca266641c84d151634c69a24fe11ee5206e75a8d329634c73a06e52c931849ec5d9a67fc1d231310f4387f3d87b458e71cf151ca21303898fb39e5e25f2d39c77bd697450a5c8ca218c5944ccc91a070f5d840b9c7f925a5c0da679)
(br 58
(k 6 5 9 0x34c69b9c54a47031f654d530f1315082ca1e817394b296bf81ad4848fe10944ccc459e4978ff285366d5d849cbc91a0e9b08b83c25532d10745a064bcbf287218d94307f54a1c83945a1c8576f5)
(k 8 5 14 0x5098c7a99c9793f8d9ca27e9b2120607b81d35cb1306345818d17332793f56cb650c7b3fafc39d225a8e724c4996e1e4842265b4fad4838ff3da460640d1569881acb2112677c4d760f52dc6c4fa24498e722703489ecfe1ec4e89d4f91b8796c3d92543c7da4d3a5a99c7d89391a2ad30e590848c962639c97c3d0ebb1ce39e4a2261e17f7d818b513f1b17f037aa2c49893879134960610e4fc6dea7fbb964a2a3250e2673844e8b3946e064bd4d8a83fc8cbeb94fb16a1b48f2fd134881e4f74da2c0e4a133a18a78dd9481df446d035488b0b7375ad35eb4b14581a2a40c7f0a30f247459283fc8dea41c738a4ade8b0f439251a6fb22b0f978fb091c6d077ad96429b)))
(k 6 5 9 0x5244994992c4c928d31ec3dc3515a4a4445486a5a3b3dc2421c1fe1ef55a8778c32f103135da2487884a4692d2e2a0915bc56761dc84d242ec7b7db965a43c83909a5aedea79))))))
(br 91
(br 93
(br 82
(k 7 5 10 0x11729454205b3251deff0ee4e4495baa140bec4cd0d0cefb7786c9ac8b87cbc3f841a24f5778ff1431b1b240df74d13687a7419cf2225b2dd40810f6e9adb27908e83458891e46c881b669a6d1de928d91e4db2d123838778ff497db74ef21086d2c418fedd40883b648310d3fa251713)
(k 8 5 12 0x11ea109b1dd1e2249129c8991e23dde6ca869a6d1121c54f50b7453d4209e50c9423c5093eb74d4d89b21e8aa8472c0d3a21e9d24a89a84485f687897c3e4b4908f11f0750b65ba19c9b0b65391b509b4879b2dd1229d13a1b49d21e26df64f5088d91b4d8a14e976926ccbc53826e1e5b4ea1e6a8106d11e3ee5a7948849b747a91f1b0bb2f44915538fb25aef1f63ee5a28afb43dba454fb133a4b74bb2f2331350887292116897a97489894bd6427121e21ef5438f590c6c9d83da05432f26a3ee5a48c89c0cf624c7b11334a2dbb394eb844b5f69292d232a7087c969296a6e521370f09d83d650e10d6e88ac25133341c29cce0a1a2b749efb09d1e4a6364d645c3e5e1128129c285ba4260623cffa5ca6268d))
(br 69
(k 8 5 16 0x2244652f05b909295fb66662b6bf8dc1c969120c93892992d6cda17e839135b90c0c5fa0e1b606195073750b132528a90f3751a12cc908d83a4464a256a9b192808670ba854489093797cec25f3b868a4cbe6626ac9065326772f486621924be9b3b8a9b46c9192dad94091b9488ac85c2dd1925f89bcbc6cafd021de850e2d925e77c54ba8987848ab2bf04f56d7f1b0d99784fce3212d8d91599dcd57f338384f03896cda44ca444b24448f59488dcc42dc1dc2225932181883b841fd1b4d24e2fe7e326723269b0d0659c9922151941d1b2d20e1c57f2589a748788cc3dea16e424952d065a5c0e2622a1ae4b0f21e1fc41cc26b2d82069a6b4187f0da6ec3cf3210456033311a4c62a22b01999ae1f2f27e9690792c4db2a5)
(br 63
(k 8 5 12 0x7727c2fc5897f1b7d89f9dc547b08164841b24da6e86ece51989ad41ed1a4e47b409030da969071b4f835c3d03106236dd878791b6072112540c4d4ad926e5f8f53d9212fdf6089898695fcb67214a792fc9897f35a68bf9288905b529c47d9ac0a6fb328b920719206894693b206fb9c86b92c4d3e1f61eb218db85ca2fc40d12530fb7a8e53eca649cfb1f7415f96c298f529c899094b1b289899ec52e1a3d8898a8bf3887dafd194290f4edb23ec7dc3e4a112431ec3da149da26d99c9ad029d)
(k 8 5 13 0x488a15acbc3c9627a8112a129cda142f5224fb4ec84929eab140bfc418429ac429269dc853a3ec4ea333b13af57288ca145295522a934ecec53c6c4389d5386ea7526fb4082334b4edca910dd1ea6d43894b2642276792428db85ca1eb212fc24b155f8dd50a1c4993346c2948f3711942b7448d263ed27a4c96962927a9ac24add23a4e429b40a74b70f17e649134688980ef29ada7d7f25234ad94e58480d342b72394c9562092a6e53315fb95222127b0853686d1ed1a9b0b1102214ba9f10a9ba693f4696d6a1368f252206263fc26eb681909ec8ca5a17d0f928931ec17d264da049f9084da960be6d9a86564a4d7e5b09b92a66225394962632449c3c509123d526819099d3b03))))
(br 131
(br 69
(k 8 5 14 0x7a9a6ab1b226c5fc0e6ab52a4818f5559522842ecacaaede433685d93c5f9032fe4a714e93610e4fd6a26713b2a84486664e87144c47aed42d96e91b184699594049c89d809c6672f2361f52f998ab3088da66e71438daad9f210f58da0630899a748192c8d9ec27666368c285bf82b25f54a142755228450a7473aa49e711597393150c6c9dc0d9ebf9aa049f8a104f38a7572122dd26692c4c678da25942bf1ba11e7d0858cb753e174713753a8126627491272712e6061cf33978a11421427199b3d7f355ab845c899aacbe2153e2ac3c9355a9ce4d556172096b5a0aad0b331334eaec9289d5c9332fb4e5e2ec968d39fa74969a62756a5f1ba4267e2d50a9f89a346988e1a72f11db211d4216d2f3b91b237351b29a9a72f2f90144ca12ad1ea5)
(k 8 5 13 0x529620f5ada846487b1ce7a8868f58ad5562c44eaad0e811254d87d9332f88121b5938cfd0ea910217f35528cf5484e5f6cf3384e992bf4d8ada345a8ca224ae1b45a9944d4ae917dafc46935242fb2353a2124864a485f66b4893c2747db257e2d49e854f83da84a517e424f6163234dad42fe362e45f936a5234da9d14a136a54e99d1f030ee2fc122fb58a4c2faad022fc5094a153a297d2154bec4b47d922c954a1c2743baa4beab3889312655a344946c9ac9126c9354956c90d6509562fcfb49ac50ad3055cbcee1266cbfd0215b3b836a24817fa4c24c8154a1ce223523033cbd1a77033a343753527c8d424d46e89c99e6aa155a051ebb))
(br 141
(br 71
(k 8 5 15 0x6eaeca11762566d53a44728dd1fd7eb525e2eeb24945fc0c5ac3672142b50ee4854243aed1221f2b3d46d0be5d96a4f94f0d122dd6c9212fd0f0b55fc0c8196a67d742fd2239c9f5a9f42d5426cb76528112b5593a1b2815a9355d8878816ca9c2adb287aec879b272d04f22d4bb43a344845d8e740cba206b927b945aa428b4e93e40c5c9353748d40c3d42e11225588abd56a4f8ab1565ccece745b24878b9324419925d9089f5f887a2c6e8fa1ea36944833f8b94e883142771729d1167f2ec85b2a52062061a26e80c0dba21a7ab946e8852932b3d556811fd6ab1)
(k 8 5 12 0xa107754a6cf50a94d8a9152f54ec842ad4e26cfe29c539366d878f52a3232c6286b3157da1c50916082a967856db2a13d849d42d90fe93aa4da28498a063fb3d3a2a44f9dc524b1b3d529b86afc4961e27d0f09186848cb62b594390d13386a065e33c83116b52e453826e7ea713e7f7d8e5156539b61e879aa3410e8b10f45a857221c2fd169b05fdb67e9f5ab84438bf2245fa47251cf154e85fbec5fa472509b17e9f7dc5421d6a3fd522fc5abee2af5a68792fc9889b3c97eff96b2436834cd61a2850e1fed320ca15588342420c918e4da1cf0d40b4c8a843c8d0d24686d3cb6434531ff4f41aa54eb1))
(k 7 5 11 0x2fc2d5632b14a2c57f134044e8c929452974bf4ac3257f1386a2c739b224c29516c917e5ad242fe9229516d98a826dcab191c3c48e1e22d0d708286967726a4350fa5a266d4687724c4647755b6444dfe48e1ea140aec14632285b24642ec6ca328b40a8413d161166d5086952afe6a395130c66789d3589d395362966e5749133ca5a5afe5248c1f47f4dad56303)))))))
(br 112
(br 129
(br 154
(br 81
(k 8 5 12 0x7f23291a142149e12987d5c91919b426f23779ec3be1e274909b592890ea2527d0fa1a53a7110958976ea13e9d428565630d15999a8f19b083688996ac69acb1237d8afc9e561eb4f90833e572987842974dd0cf23d163753e9d1ba0c6dd458dd0916ea2e8e177237b9f6333925616a1ed926d9b85a95c5d8af371194ddba1965d576754bd1c9b9375adbd1e4dc4591e429b43192b9692d2da24389123e87bdad29bfa5d3e4ac8ca563aa844acdab167c6c5349d16d94a428b87842a84b50fa8b67931236972124247d3aad51e08b3693a712e42d9729312e2e45cc641a4e3295a9f53f07)
(k 8 5 14 0x9b08129a9153b2c26c26d0238a741c433a253a5da688b07d9ca7c4d89b1c4c94eadc1c45b923878c935a053aa765826c09f38ca44bae6b67d5aa2c4588b4795b3889f0f68b5c88f11eb91c4449725d5ba760e20e458bb40a748384b9f5729f08b1319b9fd3a1729d67976372116ba685097c8488ca7c3ea5cbe852127183bdc11e658d8374e68f0de41d1e27e7b1b56e9b5a9212b251e3290b741725d28edd3951e15b2ea3c1b61ab942c6d2eb1))
(br 148
(br 86
(k 7 5 12 0x13908b5a997071de43e0e3be46247391160e2894e9370735c841f5165093b2728b425764c441c726f06d47a843786d27d09aba253a41ca6844a2c8f839ad221921ed122dd774d9689124c0de8b13b471166ba6a244f9168dcc5cb130b78dac49084fcf60e5347da9b1b08972cc4426bf07a381b69b2d6482f8f61ec499fcb2e511e779dc1fd621927f3d91b3a9b646a3)
(br 81
(k 8 5 12 0x7292d3d63683a344b4f58da0e7d1134ad2d49e3627659839c41ca6924233dca714e84d8d33d26e46d232473719f859e964e54693d08b2cc1c7b0f61c5ca4fa5c43e562c60ecf3e89bcb419f6783a6e1c64296bd44f921918ef67913838234be59226a11acf4db3908b508cf4888b25a458b18dd2427e0e46e9213f1b116b59e96444a1e4ae36e54689f1ece52322267a1e445cac8972d2c45a6d3a52c5a964b116296d1c2ca4283a4c9083dac4ef233e827e7b131df2128e6499f1b246649630714241d221f68db25120f6a113e91122892c887a8443d2289a58ef21ea10f277a25624dadcdb4d)
(k 8 5 11 0x243232d44b89a44c4d72ac43d52d38890cf4588b19ecfe721364f49ba6cf24f6262d5626d09b7286d06a819e8fb1df3d909212249c89120521a5cf6269da6adc9c8593c889a352e0a19ccf489913a6b95221929f21e4849b9e8a11f4bb99e679c8f538a053a0f72d2461167b4c626123ab9ec0ce3526e7a813ca756e58b2c4cce225d6244c6b1368f12244d3ab712eb124617cfa1f51e44c898909b4f29d5b89758ce67b07)))
(br 145
(br 81
(k 8 5 12 0x3da4cba4f69a7916e5d84dd66362b33933e120f67f33e321df3912d9ca147513d8da9a9113d53e3610b314b69a33cef9c9a4868a7c6e5a849479c9c49ee523633e5a46c6907f99b261a256cf84846e1a750a8cb4cf8d94f1930d05142cc69b6b26846dca7f2a30f5d826dea1767a26cb1a6c8433e8b0914d6589b33e36426732d3c89bd152112e469270d2729383495c6ba7cb4234e51231b8693911b1b96841e726b2731b84d1c2ed4b3485741d27512366595f0d2574d827923396ecf51e6d0f21766590dad9740e297848571a4f26109186a7a434751974d091869c68f7f478791771b0c21e43c9f4ba236e54b4ea2e4a134a3e9e12b2e9e43cd34a6c35de77)
(k 8 5 13 0x9d0518ca9c8cadc29ce24355a1e45691e67c6cea176ad0f29b14f8d8790f2817aa74ba224792ed3b25a2d5deb7a684987f3bd6e2ec3f9deb740a7425d96a70b5478894b51b5dab68e5342b5265b8679e467c1cb740a7457d6f2d99c8415b498695b14f51e932d8d86ea3c84a669b5a896ae47a8918690d5c85c9230d72a3c5151f074bac49885387b3fa6c2047b9faed1b5689783bdc1ed7216b4d908b92d42461ae5588971e54f16a0f6970dd2e9b5728f838972c4909219ca9d962755f1195aac4175b20de9b29d7615f909b4498a13786f4da053a795b94d2eca7a732109d1ee919f87b8be7b08f40cdca73e83fa749ba7e9149c64a6837a3d3a0bf1b5da255b3d))
(k 8 5 15 0x3b9ec3da8c3255b314b44f85197c4dd579ec4d121dc8b4fcf71916264a5a5263244c2fdbcb4bbe7b2112d89a420c989a433136896c4d213d91348444d21989b489a427b5b82742c974e23c8589274d6ec84a689733dca12347515bb1928e89cb547390ad4592e464f2204892260894096f1345a7453d161ee6ea30f75a9475887b51a5c7386d32456a066e9b3f886cfc518eedd21a242f512e375762b5170da390d51c1ee1b7d10da68e798d667a5d21a4de6222e7eb71365693d2848ca1aad898b73ca051e4c498ab44352e7ba8c325461fd5a3dd3f25d17134f84e9744ead421a5d4bac4968b186a1496822e7b191130d2ea8d9f1b099dc440b76321338c87b5cac433d0f2684ba7c95c3cc64ac9347a8e1b07))))
(br 134
(br 81
(br 151
(k 8 5 12 0x44c55232dc42865d1e9a2241ee3697ad96e13e46fb17e9694743d33658ad949a3c6ca3ccd0b13266042b76d74724e6b7d88ad1c219a4569125ba1432cd72708915acb16e85b5cce269f084c9c2b64623e4f59659597a87127a1b491b3e926910ab90b724e919c4d22ad0a8996bbc2acbf999de2252711293d7ca3a4e22666ab19249e8e29a8999afe2632c648cf3d4ce44c915fccc7a9971587a2c56e7619d0999847c8dde197470b725c875b26a64864a449b271415bd1248aedf677)
(k 8 5 12 0xa3b2ca69ba32c48c951632e570f24e43c6ec9d965445cb755b92bec9389f2bf0f95864bd433c9acb99c1c07fb5a253e1229f17ef5838bf05b34912f532e1f1b1ba24abf0dda6a7e4e17e4ce2a959fc5c8ad122bf45c9425d222fdba5462b1b09fa58bf16f64a7e37378992b24c8aadc8c97e21491319318988d3259622622689989bab726acf8da2e1e08a6b1d42f9a44d53d44b3c7715633eb24957e3b93425d3e51d7e2fe1e6313a25cee4682fd165d3263687a3e0f3b13da7a263d499a760ff2b659444492b929674ac95c94b293879333d45c846cf4d2166c2cb2a2a795b257782ed418dd3c8d9eb0724a47bbcef23))
(br 141
(br 79
(k 5 5 6 0x214cf17242a5c5c8b75fcd45c97e25e77070854b92105b64ab44bafe7713)
(br 75
(k 7 5 10 0x428f62344391a8545ae4234816581dcba8921e89a351e19699a1c23d122cc85133889999c51d721735b283472ec844da8e870bb1342aac2e5ce21eb90c689428235722460e8f266097470b651c44b9c967f4cea267a14eeb1)
(k 8 5 12 0x979dc4187b6ca2cbb096a248992d44b651643d768f089479090ee426b67b2241ed6239d1e4b50f39d0f234888712277122e75dab45b93b0ff2358843e76b75f8ad4588b12545a4433aadb222c9112236ab5769b0960f65e55989cec2f8e623c8333cbcba1fce743c44a132f43841865a1df76743c34adc7a8cb5243fadca287c8c568b734856d6e7b5cb9c9e083d64ba7310a871133899c0fe5d3d85b1b27b38936b70be4daec32ca62f85b12b438fee74492b0fe0fe7ba4b9d92ad4082f88fb7da45bb644499e4c4cfb7c3c33c7b97907176224715bb9cbb210b90b942cd61e192ad73a1c8788f19256cfc56c3c2dd1211ec956976761930f4242adb22261e8597c4d169d)))
(br 131
(k 7 5 9 0xbf9da2c4ec5fccd169f1561bd6e3653e22a2accf2f878710de65ab437ae443d9e4f4ad35ceca785b9766a908b906f5c99e5f3345a74a3a664fd471eb339093343899cfc3266691c849189325e850719ab2e66875c88528e49cec24e772706755ccd6297)
(br 151
(k 8 5 13 0x568cb4ebbc538a6a755afb033a9c53b95224545b99c48d5a197335b93c8a86b1f6a710aad33a053b0f13e5584e9755a2244688a9ac4d93f44ccd6e9d2ac21512ad878378d64cd0f3288106f42ccd2d44adc6592710b335ba7cab14d32d2287a662152710b3310b0f4eab6268b246898899c4878c21edb28d0de2751340a9c44d3e1dd0a1c4854eae596971136c86cc54739229b08991a756e1223bd12fb21e4649ecfd0f91b9d5abb)
(k 8 5 14 0x91226433f3ee4606591cfe26bb26a2b422e32456429b1168a93189a767653d612c2932265d9b35191c3c568b94e845cee1e52490a75f689c9c919623657e48dde1fc2e93f33a2cbb89ccc274d24892b12f234396227453a5c908ad07b5c8ad2e6429d93bbc2ae469082dcd26c9fc56a449e8779fc919dc84b193bec09e4fae53a11ec927eb9192ad458539733d4bc4c9191508b4e95a6b9d8b90c99da045c8c956a2e2658c3e9acb0f61370f918ad15acb8482b6273b4591329c4d89fc8d4e916c89b093878ab89a3c1be260f7139192d84ab57621f2344c89b2d2f25)))))
(br 119
(br 135
(k 8 5 11 0x15139e461434b8acac177155087d883113135da84da1292531350aedba1eb234a491898d365279040d36522ec8b8ac4c50e4622653214eadc1518ac8c5b90329143918892ae53214eb2c29ae5949214a494d35124a4659ee39ccb948ab5ac9646ad25608b2aeeecb8a88b13992cac95a4dba4843588b5092b2577731b2d121172b10f390893eb2c44adc6595a32c6e833d5e73132732195a4e520bad44f792872c9653490f7a19339cbd48a9314492922a6d4987a9ad1e22a793fb2e46a3)
(k 8 5 13 0x12d3d525092928931268909344ab57648c9192748d273d127286523fa2546494224c99683fce64a0a312251ce4db2d07b428a3a8e732591ab5ef1315a2b59615acb458b7226ad4e85b9e44cd6e56c4d761120dab796c4c9c9972b15a24d122749cd6c3764a7195d5c49444996e595ccc27b3936c9d46143a5cac9688a99ea32c5972712228448cf59f259a8cb2b496a4af716a4fd6e4f52d0cb9ea5b3f56a2c6e8b74cc569de5a2442ddba2de2a3750aec9e93d4b68e9a865cf52b6785d14792cac5b848bee4e7724a226b796a15ba09bd5c9297513aea6aa10a122a6b2d133143592ea6acb8aa8e5f09))
(br 114
(br 135
(br 86
(k 7 5 10 0x1254241369192828c95272927622c3911622d261c9c6533117e908a6a868b11651dac1743945a4e621bc73a1c8b23298dae5e116cb1966f1169394a240a33310ef7929134c5121b4894ce1212624ebb310ff2b1461fdce1fca349c965323)
(k 8 5 13 0x4d45969ab11252043ec8c92a33357b841a269d99aac5caa2a49264ac588b14dc8dce22cb52c6368f098d25ea464aec567603945cc43896253512f519e8a844aad3a4ac22cba8911b17f4392a6749a6a166a09b278ab3deae13725a98abc943fa771595a14a4a629993397bd64616395d345f8cf959a47d87f454cf17e6d95d5d26a322a3d426c53a067e45c553a3ec3c92938a8ca492524e529b29a0f271499f67aa74dab70465273f0f294c8445cbd3a11611e44d16858a9a4935c87d242cf14d8a84bd364605ba1974699a86b26625e4679279212671909e95ca5029d558791372925297a34464958e32940a754e4ac3fccc45a529308946475458934b89592b3eae44786d1f4c68955cd47a89e23c7f95c8d46cb))
(k 8 5 11 0x106566b65892d275724666a5644582266e5d9d8894666b1b12d3d65f2351bdc5fa522144eb2e5e09da064a44ab41ed5a4f43fc6d3a4bd2914f3d4bb2e7e51cb9156cb0bb4eadc7ba7624d96ad25646e9e51c65cf65ea39187f25210abf9ac6c9a8854dc3690b2f519271514494f2f65a5c9a95a0e29d1354eaac97ab5973f17651d273f8ad524cb15ab19f8850aba8eb6cb97c8e12fb25a21491a367f07f4fd26bb5682255a232854e9fc8c86f4f9564bd4e97659232472514b4fca44fcdc48d2dab919176372f5182aea32b64b2312b5195a2af251571775156cfe469322a4cc48d665e252ad91b2e12244a302c9573f56a142ad7e10a9f10a214babf5193913e20516273252c9128556cedef13))
(br 79
(br 137
(k 6 5 7 0xfea3146cb22a3267e4555751cbc32c933693b5a89da1499b2c93a4d470727e324928c95192d8da15ee16f2724e4592765c1e5321)
(br 131
(k 8 5 11 0xab1b2bf49c388f55686d24a1c6528143893cec1b64ad95fa2c2762a08bb8c564e978cf19f1b24a46c67c26bb5794a8c409123dc92d34495ee2e4c097325a69f49d6c9332e4a30de8b6585bccd1b045dde668ddb45dd161bd3a713741f49d4b89d0dead45b2e53211725f92628450a768b6e8f53e81b6361727d99a1d962fc7d428428a110a6992884a84e21c5babf2362db1b908c97b8f705f459ee719d9f56a244929ea18d0abf0e22af254891e930cb49d16dd24e9d865ae64a1972113c4ee5327458f522b3b7b8ab18c2527129cecf50894a556cb8d9f54628c1a672f524e49d46930da998439b5720b66b4586d1567d51b2c225968502da2c8f3de361ef3f24e930f532d1644973330c1ca5964a5ea4fe631b909c53b35)
(k 6 5 9 0x1251378c92526e96a773551c5446d3f3f92b5199e28e4ecd490b2c25f1b9aa8d2e46c92926a3065a5c24d2221512a3368b732c499c4854ecd612fb)))
(k 8 5 13 0x1932f03a992bf518c91253da155b1316a6482d5ef4d1065ca766a14326c9d6cc6c1f64ac94791565850e2a36531a69b49da52dd0e2505129488cc4c659ea4d85d44d0e2a9d5b9313d4cb22a65b24a19eab703e8be4669b3b8a85ba731394a4d461eb2f4a55b0f27a2369d5b89ea4b4755851e7f2b1b25c8971bc7d6585ca7456996f5ac8cb15b255bcce5e2444e8cb48ce432d46489243d89e379ba71196102cb1565f94f4ceef6d7aab6520cf4e821512ab7a89d0e2ab73821d3ab965ccc54d6a448e24e64a21ea312944a75ea10eb965c6e6b07))))))
(br 127
(br 148
(br 129
(br 126
(k 8 5 11 0x1e44f851a7d1e4fc5189128d3f1b36cc43bd3d3c85acae42519ec54847cac54c6d7e2d53302ccae3747518a3c6ca127a51ed213ea314f3da6cae42970a3257213d8a31335fc949087951cad2ec9236778bf92854d2e3228c2d93651c6c4da3614f1b28657214fa942a596539362a4670a732e629d878a6cac4947f4ac8e65a6c4994e2a58b658cb958672a45694a549443d91ecf8d8a50cb4ecc427596cf87d2cf22b459666f54f42854a1c48f0f2a14bcae4281)
(br 146
(k 8 5 13 0x15b4bcdca28569975f87c8c3989715a659ee7f090cb3d92e2345342dd275f9fa8a5191a6c2449d5388113a4faa5962a448a342a6461ecadc8d3681569ac9e85aaee6616b5f2949795c4c539234d8ada6d6a0733396a8d1f51e2044daa5964dc9ec8c0a33f325374db4d5ab10a56986d162734b84b9f4409b56a4e8295231b5b91b2955abf0bb4d81f59f759e97e514aea8b3d1760a29bb3d5e465341653aa8d24a6cf4678b55f858b3e7b67958b78b5af8a564cac5fa6e660a8aa46d3fc8c91aeccb2468c8a91b4a5b3cae6ea3)
(br 141
(k 8 5 15 0x3d451cd451a629a9497aa3448ccf51d472d0e528f3d16e5293e262dc103195b89d1cc6c9ec479b4a953d2c4f56e591195b92365a6cf2225131129b13dad8b529452b3eae8f5f81d52f4926b190a79ed2c1fd36a3836a6c98b2e9767059a397e1b4e51533da5c4c6594e29cbbb2c3251a2a4fa52a5e8e2fecf2b51d340a52354f4b3c88f5f853d2d4623c7a8e515232e9af5a5a8c23eb623c534eafe6228c7f2fca594b5fb962644c792fc9ab2c6597e2a4224eae54ba8e56710fe51e425897e136a5cc54651c89a347aac5ca152a70a92c6334796898a74792fc2869a90a6c485362a4b528c48d469b8c9d45aac68d1a651ac67aad)
(k 7 5 10 0x53893146a7298729b440a9d374b2469b840cdd7e0f629d36813cc652112d36a66040dd67b4b3dc4c44d6a28c51b3d1a2626788d44a8cf5388b1246a348443e7e28c4da76633d568a72b42744eaa54f0f2572115f2353a235372a65b130288ce8d53853936814e881034a74fe44a6d527913a0ad3cc8c2b65a893a89f46a8e9acb))))
(br 79
(k 8 5 12 0x226b709d426569f890cadfa97156465337e8a12fd1356b4c7e99627438bf5561ea9d2856e0e6a156865bf5921faa916e388a925dfaa12b4ea4ac54bd54a16c15b3d90a844ad12cb8983b93a8f0eead26a8392b6487726a99add02732420ea5b9a9fa975fc6c6584b5093aa42cb9192326e97beda6226891fa64c8438aaa92cd66626f19127131373be2a8ccbc4b62a167a6c8e6a90b2c34e66fda592544d092a254632978dd7ed2e560e2224b67aa347e8d9648aa9c42d9eb0144d4a1d43f9012d9faa5a5c84a481dd25253b85bd12ab65cac51e0e2a525368449a438bd455b2cfa32cd94cc659fd1a4c4b38469a47dbad2425cee234762753126251df7492d9c52552cd636a3)
(br 119
(k 7 5 10 0xd647bf4ad0a57e8469e50928aa5943132861fdf6932460de814eaad5ad31fa2ddf629e811fa8f29e9aadc5292f1cf4b3cab6662b525848528a144ab499856a8696b789aec928a4cdd5a25a9115a89143a5c8d4a34cfb48d331497a87acde9a2925956d2d1a23446ab44ae6725848a1d5d3315a2869b4b25e4967a3107f5369723069978a156846a4c690b219d5341126a5a6a2626a3)
(br 114
(k 8 5 13 0xb13bd24999232cf2b87b9c2fcdd4496a0bb1764f558e7539e51a4953d12e5396af5408489cf2558c6c0fa9729e911ba3769a8924ab18d887bec44c4c44e93251ba09e46a469a2867f11b31225ea3746e8dd4d923488dd1ba71449d4ef1bb39231ba374afc8e4b0f0dd449627716b1d69a53bd656a304348848c6d460dd3bc8c3c84dc853a11a7f5181cf4d36a441dcf28d09d5fa06624b5bb1bb3892aec4d9255dccc4f44dcc5ce2c5eb1b9fadc698d35f82ada7130919564592c3c899133f89d22765a1c6dce1a74d0bfa68bfa1c6dea2249589b25f2b73c3c2fc5fcae9226dcf1b1254d926d3093236929de46a35887f146f523649492b9cf511b739ea599f8b51cc7f3badc4787973891454ee4cc7f2d4a32f91b07f8da26e71a6773d93d1aad)
(br 149
(k 8 5 11 0x24448a4b0727a4cd7e29253c6e4297090a5c7625d4e812943d512499214d5254b9211fc4b0a19081d64255a5e36777e9c45f8a70ce35a4c8a0ee46c49c3e7b49236f5a689b6487a88d9fcf29b24ceaad02069b3d448792c59e1629b112539cc24977879127f8db2c3b925589314953d0fa498508574dd973d44ab424c7aa255a32d2152cfa20ea120ef5089a4afcdb4d0a78d8cb8388d964b54bbf4ea1253cc8c6c9ea7d0f538bf54aa3)
(k 8 5 14 0x55d47070fa5f92d296496c74d0ae7aac49687144a95471b1079184bd1d010ad3f4eb49196294753f60e15a7e9d420ceaa17ad3e372114d899231464991333aec519364f592d38396d29e83bf4588ea1fc2acee71091d24ee44d124da8d4b2d19632dfa136cb2847556cf63646ca1909918abc8e0e07524aa5919f4968a71233bc94da41d6225a7148d4a910a538a2636a312d83833d3b238790711251e0ea324ab18db2e6b6710790820ce65052e205422861e798d8294f31b13590c1ce24f44f64afb09b4087d1032119f0f0814d9fc50936fd3c84d9f5631b6583c8a724e965948dc8ccb4da044987f2466b4d9d55b3f))))))
(br 154
(br 141
(br 103
(k 7 5 11 0x17e28f2158890ac50a971622e458cf47d4b97e17784a8c58d62972fe566d12e4485d492d953f51d2e8f8ca045882351e2fd0a10a36cf4bf3d94995ac6124b440cc512e525a26cfa2932d428a70653f89b3ab2e7e0ee53936cb0ee5382ae9a631fc5f96d36854080e2912325b81a8d4aa9)
(br 85
(k 7 5 11 0x1baa30751dd2e424919ba8f2342e9ba3765689518495094b99d0ab110a44a04958973e83892e637b8a098c99a3c9988f44b654617e538971767e8532c8f40a7c7d8675f819dee756589f19c77429070ce9b25c56cce42b9c2426765cfd622fc3aa5644a8d4aa9)
(k 8 5 12 0x13f3141c4492ef71194b884a5c8972ac4548e251c4bac4bf0bfadadc5894a14bbfa3662a3818a31468927c1632536aa5975d1692d32192840a166228c1f721429ea3ed96a98384fe0654a1512152a716325090a7f258ca3c2e91216489818bf4f919908897aa152f3d2c623caba8c51afe4a08f58d25cadd1479586d1775b7b8519a41c546897288f3dc5a9ee5198d3e3dc71146a90bf3dd22524da05b98a8c369d53e24a3f86d48a8d52695284baa46c88532d5226cada844baa4bb2115229d96f7085a3885549b24645095b819b221553212e8b516a9714ecb7b8a91b227d6ab706d448916ca3c548a98387bc652e855f9d5034d)))
(br 131
(k 6 5 13 0x5f2c43392149aec4ce824fcbf1f72140a5c487023ec90bd45852f22519a184dc866695880d4533919332672338cb54aa315625aab99890cfc4fc8155ccd2e9f)
(br 101
(k 7 5 12 0x3ec55d2c91a329f12d4f84ea8e1f030d233915849090fb250da19dbaa306d51b3e061373f2121259ecfe06518538ff3fafc8c448f74daac4de422464a10f92a4496a149a46484c94194fe5d9fb3d52b112513aa91ba4fd9eb109fd354ef724721819212d49d04ebde862764612692cfc9fa744dbdcda0deab1ee3d43f9167f4d448f71ee6327aa68f78c91926e4b3f67aa61e81)
(k 8 5 12 0x2569f4550f0f554a424f4958d37da7e324843951f231dedd0f7aea5a1477dcb55287a96e2751b2225de2261e8c8a91227785d1224f54dc431896995523bc638a8bf879a54b4d2327a92d203156c8dd72850c55de4b4f51215ca1425c9aa90a18abbd62224ef52aac589728c8a113f3d10a5251a77ac6122e45399e671375cc848c91940afc2053626efe3d83dc252b67ac6061634914aa90935293f1906d256cf9e8b126c95bbc9f46c244267a67826e126d3484dd4467a7425d52f752937153234accf58c0d47250ef3954611aa32425fc0d4a1339289b27e47091f6279bb0f08d8c9334b6421238496a4247b295469b09e9a546bb92c0cea28c44946ef232908a32fe4b031761df15998bf81a04c6b7))))
(br 100
(br 129
(k 8 5 13 0xa395d34be88dac8a929c0b6854f92ef710a4d92ebf152554448bf32d0b6714f5136a8e9b1b02454628c3e9ed2e75a389b2569727666fd246267137e84fe26fdb8865cc46589759d46294a799cac23596548a732ca9a98a732e9e2a436a340cb429b69ea8a8dea29c1ec53a5d474795c6c42889bc94b147797b857e56a32de6713a6cb48983ba6d4a26d2e0a34da944da5c1dc9b52848666fd25a7b4bdc4c60ee7b0fda7843dfaa94da943d89997efd131b2a66a34da5cea25ca90a94dd9c968d32a49725b67b89d496896aa6bea39189f1ec4bcac95abe2de67210854e94a4bafc274b21a55207952c8457d2196890a6d4b2b99a8e9b25)
(br 119
(k 4 5 8 0x3da164a4ce5aad1064887b42bf626d3)
(br 84
(br 149
(k 7 5 10 0x32c56922a714e24a29cdb4d4fc6c15b430dacb8789b13e52d36367f13d8791b528879c455a9a4d0d71325a43e7b2315617f253991329b2d1253baae6707428329cc1966d39d350914faf91b23733a6cb522a324a96889cb5fa03894f4d8d83698cf2f512d929dd4697)
(k 8 5 14 0x2141b50614f2f65c241ac83a6ebe32c4190f4d93e855582e89b13ef52ca92851cead083978a71fe46cba69237d897bf42f936ad32cef150ad32c56cf62a196558973acf6272d1134f94d45469cbd362b40ee5d4f88dc8d2f4da169234cb12ca41ee33d2ae5a13aa72469b089d054755913a6c6d97251130ab96c966639e3641c0c69f5586d4187f2b3074dc6d0a10769a6c2fe9a1fd36855693326c929b27f0d64d8e6494ee910fb1f66b20e9b488918d6ab52c4dc6e62855189ea4448a8c87a5a9b27e27ca3898a314713af98c9193e52c8513e7d20d3a0cf1b4daac3c93187848a9c55bdc1ad0aa38983fa6c20cda4f4beab0fe9f8dd359721))
(k 8 5 12 0x4ce5b250ab92997091fa14d368b7a6e6334cb6664942ae672d4bc4c32c9744e5a4b4cb92842a5cc6065a92494b2850a3d365a895198c7355c6c448912dc4bcb4ee2d4d328c4491b4eaddb23ec830adcc63628df65f23625e7e46c8dd5eaa96c944b88f51c4d0a24aa36584bccc5b146d912595a14cb14624428e67073b87d1461fd6e896c896922a36584bc1c5196b130b5419257d92f1b42d34c624a28e5a7708951b642632d44b2c274a30ee9792a155721))))
(br 88
(br 160
(k 8 5 13 0x21f2322b5f07aaae2aad0775181a51e4690922ab94288d2c842c54eea355cbca4972524959235ccf455ab61f250a3a43259f89739d2d958972b43c93347a8c2e64a853b8077489d4d32508d0ef2d95a159f1b048e2a8503d48955974ad293258a96448d564ce1277518ab0b2494eea369bbc488938392524a1258a9e49291b8a8ab41eae8520e932ecf48d8b646d07909650773aa947d92cb54626d25242929211238ad2c95c3c26c8995c6cbb3d0ab8d8b690895de47d92cb596a9)
(br 172
(k 7 5 10 0x29233c5b2b67b092a29e91b958dd12ecf40881a3683cf5531912f658568cf8dcfc7a96e4fccf8dccc7389e9ddeb2f72869d0d330d627a6b468e769cbddf1504b9b636157130fb3ba4667c6dca1dc6d0a78da26750dacb0752565765923256cf8d92b83a15532d1079f91b22b2f33c8add6ba25f1534c46d56e556895c6c33e36e50ea46d6542aa65b21)
(k 8 5 12 0x1cb2f9ec242a66f1911b81913729193955b2d2921529fa0e2925cb94a98d84daa48141c7a8e55cc6eeb3d2e90343d071ca548e55cc6c32d1b4896146d5241c81c6d726d2367285f465532d429071de26da67511b3bd46ab56c8490a7e2427b26e1e6429b27ecb368d325a9113751b745acfc2429b2667751a5cea25c35a8d9e4f4ad27a84a6c774b41964515b492124f6926d28d7c9e8973b8519b65acf9186995b1313367c25de33c52867d3e0648ccf2e86b0cf8d92335cf446d4a27a5b919dc9689bc8e069b36a8cbca5e5e6ba24c8da069bad89b0da9112d28d7c4daae464f44fc4d53a441fe7e9b67b2d5325)))
(br 82
(br 160
(k 8 5 10 0xa324a96c4c92a5a6cc6c28d5a225b2495722268ad244eae48da5625e0ed9a6c843f4b79988124a7f1fa796987916f4b1123cc854639cbb0fb49a8e26ef2422272b16d9993337c865a0fe3523677121928bf89d9420e374f0bb90a264ce1e4c4ab1567712ecf8d9c5fa48c55cbc96d2c44c4c8da1e46db2929250e31b15199c4e5b2b2924cc8d9071571bbb9c65a127135b49589389d25fa11bb2ddc3de5a9b92c8546a9)
(br 84
(k 8 5 11 0x12513389cb53f24b2109d8989f246365245cc4e5a1dc24c86750ee819093f0ef8aa433310687c6c25e061d527130fa24cd63bcee2fc3bc8490cce9f2b33bf44488989889cc452e272d46c25cfe16cfb258183ea370125b0744c918a7c8e5e41d131372599dc4448912257640c929dc92a44898d8ef4648dc4e9643d190ee4ccff254d946424642ee372d4944b6964b46cd843bd2e37470d98d9ea2a31396a4a0ab969452590cce56a3)
(k 8 5 11 0x226972320fe34c4e664941a5226c8ee36a31265089127414526274b6a34489714b2da8d722dc2365b44a8db3211fa172fd1727f126569e5a6173210892e6672f5d84990c9689f49ae453ee2a489390a25463f47e87956b4c2b4f25c86740aec36889a48fb1b526a389bbc36425d7f498d83b8a36cc6c51c4dfa46c28e27499682dd3abf28c4d92b89837c4e6679929471464492228d1b31914958f71ee97046ea6796ea8c8a771ee4e844c4c5dbdcce25cad2dd7e818c87928ea49444dadc4092b17e959bc51a6c28e8f193cbf44ac378974dccd193cc964303)))
(k 7 5 11 0x12513396c4c4b91396c6c4b865984d951aac0b799aec4955ad3156494c60cecb24692d24b2a38a8a327ab714d5bd2434c2455b3fa4c9414d51a7e932d89bbc8d8495471516e690cf51c25222b4cf03bd46ab978f7928775356f150c62de2a3de4a4be130f07f5696e22a3de4a7dd250a2b4ab05b4d8714298c5b9567796c6cf2e5))))))
(br 115
(br 129
(br 148
(br 86
(k 7 5 12 0x1072d44e96443e0e890fe9c853c3d6e4fc2a4ea494a728c3e464c4879a68d13644a6e753783591e48d370f03f6631b549d6967916e13a932628b64829dde793242061f079c883a2c8391f6f091479ad6a46c408da8f24c98adc459262756e6f2672d2361fc9346b9513130fa4c64a1127f8d89311e6f09d35cf60e1162251b47ad4ea083a4cfa9d64afc4951b9191211aa70de91126449fda6b1)
(k 8 5 13 0xcf25659d5b9e9132273da5a9c1d450a0626b51ca6788d4bac43a8274f27b4d54e2056a0e6b52ae236fe9758c6c44c6b5a875274a689e4683da8502b511a16f9ac6c46a056ab14781169d5fa845f50213a815f84e87547afe6ab51421de5aa938c1c484bf29c892c65a1ec4d67abb1764de4a752269ea9c4f50711e50a7b253a90727629a918dc957e9b24a26d6ab1368bb0813667aa714f1324a5aac51a103070da648728db4d0699ec94a27925a22c9093d369ee9a11e27a2e0f13089ce4da2da8ccfc16813cdb6d9a8699ec1d02bf4eadc05ac1cf69d408a927454a6c549d426d6e13638aa66267853942549d4cf8dd2cf20b547c1c2a4a79eb3c778a795b24b992e839d6422d45aa84a906d4e90754b257efd))
(br 154
(k 8 5 11 0x6913ab92624669a2747e2759e0fa5aa2d032119e52afc90ab62e6a272ac45399e33c4ac892c6b967a5d6233c44a6d7e4c44dd6fb4ac429662bf089588a55fd348c8a55f9210fe9092c3ead49158b3d1f1b14a13b73a6898cf49b2741feb2a52e92513644ad5620ea24a9b24e1a26e626d2b6459194da2426d02a55fadc5a9014f4a924a9e9d44593a22d52cf136c926611653e5b01176b93a847c6d9ea590864df4932dc90921409395aa3d6208967a2c9b19222d1b2671912138926cf40a74242484e2cf45aa57f07)
(k 8 5 13 0x107348973c887a448906b3c91275459531309b3c952bf1b23643b946361228b25628aa43d91653d36797e8bf5bc8483a9e2266d9c89b2fc898815fadd0786812eb9479361174f26e33217ed645281b54ad316ab74d91e43c4959e5b11b6790243cc6494409fd368f4bac4112369ed3a2dca90674ae42a51522a57e4ac87cc499cb452c9626ad458459ac484d70f0d6bf242569123d9fd3621e58c1c1eca9a7bf52ec924a53c83b3c26e0e3bd6f4d9087510f8384ebbd6f216489ec3c4da3c5691ea2c9415a5b488488fead4d85b4b8076774da5d1f3b21e498a78d89306f4991b538a70db1b3fb4d5a1fd0f136b55b8a49445a89b5fd2e28a9712e80a44ea7747d342e45cc952e2369723646c96404fe8147b3d6323)))
(br 134
(br 141
(br 88
(k 7 5 11 0x17e568b78a88f0fead91d24b909b91a244d922172a72450ad326a4491e23c478753f9dd36b5159534cf3b8a78c89118cad87f419dd122acac8ce6d21c95a8e6314d9f9235065e0ba25d1c9dcbd9e775c83f98cacaac95b3cb289ed3572e523226842c84915c9dd1e970a70a7a6a0c4667ea083fa9e8ead96d2220c6722a12b25d34da5041950383679fc339153f94d53a4596a9)
(k 8 5 12 0x8f36d6cbb13a43d52cf0a99ea2a13ab503bad50aa99d842a9d5626e8529c21552b567a1c27498a6ea99d9562d426e6ea967afc4e99e2ec33d1e67558ab1b28b43a345689b226821c49d13aa71674eab50e1363fa740fe874bad421d3a274bf3fab6762741d52e1c50eb50ea4386d22a814eab5161fc8322c418fe51c5f9fd033b1164ba4226c8b11643c7f4dcc4ba2b57e751063889b1b453cc40be7f2e8db1556a1d52c90fd5d8752251626d5220e4f07714e75a692f23d56678971128b0fe4baa4bb479092f15223d16890fead8983f92f41aa57ea5))
(br 88
(k 6 5 11 0x2d4ad16ab7067c8c49d3552cb1cc4788f2de2a23c5ba6d6a0fe49813fa69fe569b33b2d530f1513961e11251d732b1270f83a5c24c35a1e56233452463bd120c66f3be729122648d13929fd5ad3)
(br 82
(k 7 5 12 0x932ec1366d3f67e3f53f225767710f498b97eaa43a8bb4ad5220d128b11648ca5a1f3b2472d0898395991843d13159dcfd760ea9125693a2c959726d04eaad0245c55a66b276959737e8224b94ec3c2769b235b94728f2383c84bf0c94597e22c224d645c3d6e22440a4495a6e4e67697a2d5b13)
(k 8 5 13 0x33d3a21f2b5590f48ccb41c5d90f9590769cbcd6246cb09b5d91707438ab17f510bf5aa2c4e49d9dadc2ad3a2570f5489d3593f43b2c5f9152a33d87891cbc875d85f69c1d033524632d5214d65c8cbf3f82dcb6b2e461fca68cb919ae769d04da454e5a82b5373b15a874ea044887f4d92611595bf438c1d0ea98784daa429aa70cb53cf42e4f74795809b9da0596a92ec8449a46256fd87a1c27454c9d97134b848d2b47a9ca924608fac9b4a99788d23e26ad69854cec92890cf5962b48716e2b50e7f13a19715569ae770f065a5d6a548b512f35b4c18ca998892d7ca2d362b0f56c4d16c9))))
(br 119
(k 8 5 12 0x32c162cb3f9a7231165689d2aea91767b069cbefb4f9588b1532b52bf51322690823d6f215893948454cc59224acb15232cff3b24a1967f9d93927acb19725b8b2424d6e2dc3eab64a5292524a569fd6a32d534d9192313148526a922a5a89ea4d52b122a5ba4254a96824f452cac4ed3a1b4b55882067b3b90adc9d9562249db26422ad62cb9a9232269d4f45486711f2b40992256a99ebf45343269a22d3d7e9e55258b2c2c51a45890a85764848999432c9391cf445a253ab71164ee720378de574d3951216289ade2a16e9d9965b91ab6530f)
(br 114
(k 8 5 13 0xa916eb13b843a745da35298c84b9534d466270119632c485969d13aa72de3214f3d0cf4592ecb5491b16e2dc998d6ab16e918c825d96ab44cbd1a1024bcacab136b510e9189729cb540c6c4953d3e825e269e9f49e9238991338a750229c275561fd4e6b12e539e51acb09ec94da2366d53925092cfcf2914eadc91923b291949492c8efa2dc95cfc92c8e7a2dd232d43f8934597c3fa251aad948449733d49425cba25d1a26aa088d94a5c7ac8e368f04dc9522b714e48e2644e2a45411c89c8e9a790b7a785ba4e472992ab5630f)
(br 84
(br 126
(k 8 5 13 0x14a8b05d97cec52c6426e5e4bd9229664ceca5926649e6530f1ea1cc4d8f5a5b2ca58569157ad2d6a0e2116ad3d696b5aca1d02137294ec9ea9222c1fa6cbf2928109ed24ce524e28794bd5925954b1b0a507764b2c33aec658ea4054a8b9983a838b3e0e8132425f19b284b9756538a9637210b9236ad9c65e04b9d636879c6824842957e29cf597c6c97c3d9232c4fd972112e1c4cb16a659fc38cbd022fc43a5ef564c6c4f6925383884bcf59693149a2843a5cfac93cc3e532b)
(br 131
(k 8 5 14 0xc94649894115615a779dcbeb62772f09399ac5971519229465ac4ee14a589de76296332d0ea4d887a6c46e9ab1658e32906d4b897294c90d36490f8981dd2ec965cbe2a4fcbf116cf968bf1262245a9d5171309310f378ea9722c25d9235a689310f378793aa2d5acb27e979c6532b093899136480e6939e89b8dac41dcde4991b1270f4db259625a7503f0df412b2a09de5aa538c844991608b5fc6c4e96226d9315ad97226687a7419e99a2c51d3355826eaea3c6c45ccd9e5d40c842673d3389b8dac5962eca699f1b1763249d87cbc13c7d4083baec4cd2f1b52c844ac448cf39a1c275028b8dafce335)
(k 8 5 15 0x648c97a8cf0cf53cf4c914eb19ac3c4fd2313f9ecbc9f8b548e36751151172f25f3d98891ca51595b261ead0206429744e02584233631eb3f14e1fd365245d49cae2b4d091d35362145d49cf49e93b22a57e7b2f9893d27605d3c89d369fc37a5c8ba6c56562932b2564ea6c4b93b98836d354e4ec4b8834d3ecf642c9226326561e55a097959f424d121fe7ead9eca41ea9d27a8540901024eaf319e867c0713212e89ec644667e2ab4d12667cf656671221fccf1b5371b58cd61ecb)))
(k 8 5 13 0x83a2483aac389fab512f4e913658f58d82fc99a7f5333ce2f50b765a273d838cb0cba7ccc4ac26d6f3d9f99f1b7e8a78bb10e3e923678dc3c5b9a64967a05f9c65267a74b9aaeda2732510e4c59ecb10e2ed3a32d425597e37079aa0417f132269102261f4d89ca53a4ad010cb9f8918a8cb2252e25c2ec55370f5ab2444e1e13a3ec3e3643d4d10187a26755b8a0c94f5232959eb2f1258cb3dfa4cca0b6501113130899ecbe2251b47aac44b3e0ea5))))))
(br 103
(br 148
(br 129
(k 8 5 13 0x8b0f538b2c45bf44b891a7596a711e32d4e04f917253eb2c9f8653387137bf5526b09e91b566729d659210e62331b3391b3da75fa14e9d06f4b91646429e96930de9733bf552790459f53e22d520df250b527a5624eab96d3e22d27354e87a88b3ead51ebf027696cb3c92512b388593cb9448d3d9292b8d9b43ea9a36ad5468d26a5484ecd44f4f8bf1e483a4b392362970f46d7e4ec4ece48d91b4fd2642717e83688dce52ebf478711f438a4490a368927224a6d2027d54890924ef449591537513e09f2343e569d0ca4b84d5f923276bf2dc6ce3352563d52b9c898995197e88d9c45faa64b4b51a940fa398df4d658b511a0ce8d92a5d1e20ef51132d091548890f6959b60e12f2b49c47c1e374d12183890bbe7a1e4a5242539b42c9f657390919651a20e3fc8ca53688c96d1b3ec9546b1)
(k 8 5 12 0x32c9c8cb0a192865c9562a395c24408a57e838aa41c552a54b4276421e448ac552cb8dbec9584ad26a554893728670e34b14e38a4dfa4f44ad2e0fa9712b3ca75561f44c4f29d5382569d559e41fe5631916a346b944e8539167d3f4d60694da744c696fd3c80df2b07e2ba6e4a7d58aa5970f0a55f8712356a0f532e5a890711ad2602dd5e772346d12a55191b05abf32c404368e29351a94136519f596b15482ac34a46a5aba8c4986d1f64a2fc51a952538851ac596a9958f51ea65aac3d42784f50b2d16b50fd38848e6a9d136fd65aa41132d65ac44b55248c95a4c46c6b44a7d461ac8f0da17cf2a345a964307))
(br 81
(k 8 5 13 0x4348a87987b943ca1aef1de23cef5094327c819031c9074fa3d13350fa406724ae12035c264a910b685268244ae6b044b2e567f3c8f70fe28443bd493d262a7909a1fc7bc54f26d7791521a455eaef2123d434a6c42c249a1eb530d72b3cc3c4493d4ae7253c851fc8f92c0dca10f1b174424d643c348090310ef7929f49aa9a92865d9e1a49509958857b8f7435de424849fc4b8ff1b0b648885538fb2581dac72921a989e915a6c3e56215de15c4acae8525e067954ac4588f2868589a44e602798191b1197b9ac349c44b4b64d63613996b741f65a8ccd60e25e9d2431b86a253e21f2b0f29321a7b83c891349ac9383cb41266b16e6a26a978d8910e29792c0d52a5)
(k 8 5 14 0x5ac347b9035a8b510e4992f206f7b5aa503351262065b54a941ddca27ca728481ae4819259c887832d35ee9b05b0ca7f4ddac9d9f681cfd52819a89e86d96a5c21d22a914e3b9ca4b44ba9e072514e2e489172774bc356221f0d16a2367b93d0b69d3ded6a940cd454835aa50eb183a1413f1b839074844ba945a84b46d2e23646c969740ac6068f1ca2d4fe43d2e21c3b90e971121de875c9fc48490c3d2e25d4e21c1ae068f1259c9594ce333f5a85653b2110f35dac4f61a07f35cf49ec361e29e073f54a066a206a113d0eb031bd4e2124241768b3f4acff0f4daa562cb)))
(br 119
(k 7 5 10 0x1dda70d43c0f621e5af7898932ac8f1ead326725868ab12b928934a525b6a744950e4ad26a987ab427a0f33d49cecb607990a7606b7167a69621626513a871521953b4d1529693b1953a519992127e0624c2a4b1499fe1ecb)
(br 129
(k 8 5 11 0x7792a445f1222a53624a9d5b9fc2dcad15aa992c3c568a72b4da32cad549d49285ba670da692b0fb25948a925e1e21a92ab49688683d96aa536cb2dcfeb107925a4b6ce9b658910f29d5b8429532d14d3cb2e9e16f011965bcd61e0ad65ca53f2113b2145490b2d0a90b73b9aa960e2624ec4ea365196a7d5af71293689d8687ace4f65b4a892d39959099285a43cbd52da6807e7553d35531b03ca6c3ca5ca554c969e4854b2569c89390cd479125a6aa61e4b48dcec49d4f8dd34989ee3714b9292552e9a0f746ce23dcee5b1254e92509d8087bc1e5a2d9a9ae76a511a11b091129dab88d4249d3291b26f09aca96244894942460f2d2a29585bbd66e27438a364b09afca53ea3)
(br 79
(k 8 5 12 0x8693a5b8e72127e568d91ea2a465946b33f26b2910dacc84ff1b26a534ab869358484d69a7f0a6a526b298da8c9a92990894c864e4d4a50e20be7d90ca52e46ca6a4a4b6424261a5111225b354950aab2362a335ba895a4b7728a9492836cb64223456eae809b446e9a439943d51a8d8abdd4ab53e5a719aca5470719692a02848a8cb4658a992a5b0925b21ab8cb484a6a429393871197270e284cfd2e12210f2b519a496a15a7131f641d1544c438fe41ceead10789a164222a21e024554aa30d65a8a94287712e1dc6b2a29896c2d8fe767152c1e6af7)
(br 84
(k 8 5 14 0x46c1267793a36a31a6282157413ba56714bc1c8a838a966a9fbdc41d2244d4e226cb4b8a302ea6e66971073abdc699064bc4e9a28cf725d562b51b12599c1c41d0a56aa2f71a7134383dd0e4dab4cb9f93c3ed4b5183d55707698a38d91510a3ec426a68551cd5ee32c7bab67e5f092cacf24ae124fc3b88490e7ecb938ad0a34f07aab67f298d89fc551b7b9fc3650e3dd2e4ad264ac276667bcd45f1ea1367f9287acfe7b1b4287526c0f2755392697090a7479a693d27b259483a8fe7e14c328792989336cf6567f658871ac439261950a5f1293f8877a94d4290d8493c929139e9294988529421e370d7ad4c94871015d4f1536d3429e9a2ecf4f32b5192b0fe9b07f4da0489899c967e9590d13f869698ad35ea8714b4f67e4ad462526b085a689e9ac7f2b3986d3fa4d5b0f)
(k 7 5 10 0x27e6b5b95a9d1562dd3a1075ba749a1ea24d6f0f9f9cc49835adc2eb2d3a21c6cc063609d56cfc4da7e56428d3d0f1b7d9fc17c8f83b4c0db216584f67ecb899331624d23e0e971279792101c6663597cb52e14184a9e1ce4ea32761572d99a5c9e95ba7b4d1e2b44fd967f28df677)))))))))))))

def rootR1 : Nat := 0x1400800100000000000000000000000
def rootB1 : Nat := 0x28140004000000000000000000000

lemma r_bits1 : ∀ x : Fin 216, Bit rootR1 x.val → x.val = 107 ∨ x.val = 120 ∨ x.val = 118 ∨ x.val = 92 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits1 : ∀ x : Fin 216, Bit rootB1 x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 104 ∨ x.val = 111 ∨ x.val = 86 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell1 : ClosedState 216 (rootR1, rootB1) :=
(br 81
(br 149
(br 79
(br 136
(br 74
(k 7 5 12 0xeb46c3ac5ba79418dbcca49f2525e683c2445e5a3ac415d616de6453c9473cc0f6695a85d368eb1752243019a3eeb229e4c6fd22644cafd760e44cb1ccc9cbcc4ce0ec73c8ab09e9d5e65b8db842e883974319152e1a56a48c2735f49c243a90534cb47d8a579c6cb6c504b96a5d8489720a57c793a995d6175667f)
(br 126
(k 7 5 11 0xa88a8d9c863929aa888b5f87d9b44b3c9143c85fa2e93050711b4b607b510db493c8712fc79b685f3acfb0f2bf0f2973ea947d94929f4d7982e9b4f9558fb4bb1423e5b22ce22942fc6c5287a8b34ad4528b34888907d95c7f439e434932b5ae821d1c459ac7f11693dc43c8731507f38a94a6b14da24e8b2a25362a52badf265)
(k 8 5 14 0x1b46b10744d4a65045879914f236a9445ad67229a75089ae92f8686b1c47d9fcdaa50e23f8fb1dd32b58dc645bdd614a5ad262647d4d0d69714a4c8974886b3686b5ac4e8e0d697798991273912e55d24829ccdb388829c40fe9a82994ff2706b9c9f656c5fd4e0e1b445d264e1f66b97b8453d131fa5a195161564165e93c4ca7bce122d43ce7b5b077ad879d6d47a69b636c522a3a85f4142f9d5d622aa90a5389fcc79183fc54639d41fe362a58ea57d90512784a367531449552d9558a90eaa514b33213275f848d4b394cc999c48a86d759095fc9c4e5d620b399191b2c5f67f1f24e52d2363cd599cd34919dcdac53288f0fe5fccc3d9f6435b28b1330907f7dc6d6b17)))
(br 143
(br 126
(k 7 5 11 0x950c5a59b4167493b92a254da38a748a94a1d7714a9e42566257e0e4d44ba55d641cf312aeb3c93125eeb0b8c5dd74b20a839e65b4e9478d97c28e651f60e4c4a38fa5ac1e362a71b07949c9de632c31afdd68b29651ca5c1d961172f12d32c5dd6f9)
(k 8 5 14 0xf920b572d45a88b2d9f36b08285b869d4f94e931415162aef325e363720e3ae4641d2e7f0eb659753ad330c60e2d46c844bccab2d9d6360b71b1ba4560a46ccb83d75166311b7589a99753839070ee2e9325ac15e641d1b0ba2d5320ba9564a5cfe1d6cb1059a898cd4eb1b20e82bccf9083cd6361ef15415e6730f3af95f2d87d1e556db38c9c758eb459f21224c917849b497bac3fd96f93a88b236751318dbfc65be66a0bf389d4f7292f30a4c8de76b8a931524a39751e69d3dce32f1317fa1b1b10e31a2e9191786ce54a27431a1c0e2a5439230eb8d9dd327525e1c46b7994b1774c4b7593ae368b5ac646da0e282f70b68b798a0a135b26b150ea21cee29696b58daa45ae720fa2ab4b5ae5aff6587d2ac19432a46b25b20a8b7992d32c505fe3fe965b063658633baac51cb641c83a243ccb665aea2e36c5))
(br 108
(br 58
(k 8 5 13 0x22b4d1d66ec947107b99749b18f749e9a23cf725e7990d4e8dd7bd74e31922a83898c6515b08f705296e937792b840e25b14c16b2f35925998bf7593d16435eea906ec353a25a4c6328ad85257092d54d3c928b513a31bce0a24a5dceb97a2c8ba1a70a75f62eaf34bc8ca2f4d7fcd413b253c9fc798951fe9626a54a2b5528e97c342e9174b5a9194d4869c4a09474362aa9559072249a9dc44a1a710e2449154952ae1071458a544aa4b71b)
(k 8 5 12 0x2c483a5c83a2e4baa4166691fa730d0f77988b3dd7e11663163493c914838614592e29b1912558d24f31524618d0d524661fcfd4b88b3fceb5fc142df1b7e9175f87122e869e4839164a5250d48ca4c943fc79709234949ac34e25b0eb38afe0a9d1c21e6fd2a4d20f6451fe4165a7b9f52e3f4a694d7ec643f8e111531c669a7ed74838ff8c94d1847daef253f85348b197ed24f2a507f22c1dcfe9d34845c5ca4a6a08f7fcd5e64360a9d38ad48a8799e62e3cc55a621a6a31b23616de7270bf8b91545e5a1312eaac2196e37353182d9a4544f246cc216c8dcc483d44d2fd16a8dce42cc1ecb6308f3077ea2b257084ba94839ee5a974fe95))
(br 101
(k 8 5 15 0x384f91164cd2f5f1158d91b62855d2ebf591514c4b32d92e1668ab860a5441b52b157e8752968b7cdbc9192e25df22adc212f05628ab0e2977e9f4224952c4c646c3ea255657d094bc9c5893a454c525d268dcbc1fb4721b5f1987ea4c938a692e8e7f4b884a0a651267107549c648a8b125e1a45432c169e7f91bac15c49a5ea610c7ea5e8e56c31b164611735263090c284a548490986d7425d2625a25612973fc4c122c52a29598a5a31e4afd03a9fcfdba89ec4d393f5278287f2aee1929e6be18c7997c1c24e464c42f861e5b4da3aae3615989959157358c843957197cdbcb09f23e47d458ab0ab7ec76f74718a48e0a12a573ca4c618a6a0a6520a79919fe96ff)
(br 150
(br 45
(k 8 5 14 0x438d446493c1c9ace4c6650899950e70a747e94d0da46e97470daa943907162fb48c7c9524e4a49b4a7d36c2465baff31846df74724a8c8a949636ff70a943b95d384e21a55229a838e18dd1c2a4709c6367e8ab928b3c6c9295777a6bfc2260e23cd223ca54267323369393f49c9fa6357c1f891c1c48bfe6a272a52c4db4d32b143e48dd9c848294c31b1ad1c9ac8c2e873054c2ab20f5f31a548994d8ca9e31491cd60e41cfb36c51dc20c733838e198854cccf75069aff8d9d4709351279a98c25626c58393518a9ad063626aff51dfa2374748c918a0e15478dbfc628e10cac518bdc6705)
(br 73
(k 7 5 10 0xc518a93c24195ff1920a3ac75d2df7170db759157d854c8dee384a6c65fe3ec7f9f26b24e75c162f251137f87f314549e6464d41e4d323af8fb57cff319353fc9a9356288993125b16475f828546263cd2ccb84b3c9d75f31e2f071d689949838bbc4dfe44ca69f6bf1f65f9aca586575c162efd)
(k 8 5 14 0xbf70a6a384614ec14248fd1fa7bce4dac51053fd072babe2a6464e475d3d7e14d2ea50633c9324e84c8c59c9b592951123f93a1844143f4b9fcfd4a9748493510e61828ff10589a657e7526a26a91276aa21d4a41d1b1ec2bbacc625c30b0c7b097b3badfa1d6571d64152b270b136c641aee2fd3c89aa2e710f9a6bac53e6b058a9947ea464953a13a6b036a74967d2543e83fc5ce14e8a916783c948c9531543bec8392558852e4a8754c8cf21e48b2243e5fec336c449321ec1ea653a3153524af9438c50d61f4fe112c308961d9d3b352ce83be69afb1f220f5b9a8fb4d58b23329191197d9d63ed13b784acc48ba9666fd07514a9d1ef4d8c8c3127adc1627251528b927186a9ad8fd4d49ab0e663fca3c9489c5ea3075f82b0e2990537d8f68726b0520aa51074166a7ea552e69)))
(br 73
(k 8 5 12 0x64c2486c9c2a486d365f131b6f70bf13ae16189ab0c6391c1ca8a0e31612424a6c64849c44be12c53284b9f483a741c4be16cea276e3099abcc3cc4e5e709319073f90727a92c4dc215d32bcd8a1c5090ff259ac143e5121ec5b0c614cd28b528c906b628e11ccc25b4a88b3fc1fbec455ee14b19454d63860a3d20a17c7f8a9093d83de0a7130a5cfa3847098426b0538afc4147e985c207b89c14e25b4e87e83f319f448c758c235c5cfb151fa1ff712326ec8cc60fda6dc48a8ff8cc8de6464549aca6a2a92c8e2ea5212104613f889cbc92c5dfa9518e20f3d22f71a5c14f21ac92b84630e130cd4848898c86b548613f9e48a8fb35883a4a714e8c58288aa2c84c1417ce29d9a96ceb49)
(k 8 5 12 0x226aec1d391ff250973e92a2fc9734bf4928c32a47f1523fc560e82852a1c8ba5449ca6ccde64644bc9479d45d74f0ae219fdfa7920a3fe725b4e12467f8390505d3c9fe4a16c3dc4c978828ce2e4157eeb7ea748990575893a54448b6c50ae5d798eb49c5a9c41d4baa91fe0e2a42db1454d042d47554c1ca59f32fb087d2547f20a2db1418d5618aab8bac6730920e1d4978fac52a454c4c79a73278487d829233e6322aef38a8a958489a4f5b0ab48e27575be4af7)))))))
(br 63
(br 97
(k 8 5 11 0x9d1f2cb07e9c6761f31132d0e970977e84bbe491d75975f21a365fa4ce22bf2be117115fc9c88a4e25a939a5f2728439f4219154eb6c456ae1f636e5278a6c544953a11f278acec2d69f113689312688a4671088c569e8754bec99923226829c425e374d9684ebf41f5fb2d0ea1d489d34cacb7c8a4a4a3a9c4928b58c88925cd98dd3552ff10e48db6052d7516a97e9392733b12325ce2a9499234243e50e194b536b6c8b0895284b9a4fa2d4a50a58d8c52951777168b584aa6230f)
(br 109
(k 8 5 12 0x2762a59ac47c92624cca2262a24e0a4a89520aa59cbac92875ce50d14d24cf70510d8e9255887e2f4b0afd260a416721631114b8295d2a32d88d3c8a8959cc7dd6255ef2324e4994b49d1750858a9495246699c94d1ba8ea1d3388bec3b89ac7cca13a9326a499ec9aa1a69077254f214b19328fee646452a548c99447e32b5ae8255c2a493277282255d6938289aa6434a1ca09e459a124167a2ce32a18d8528a13dc14294ee1a434a743d9d54213aa182d264a0873c99458869454931f28732a0a7d2360f32343893a986d3d9f2752360c4f646e824f41c4da7b4cad47c9393e53259a56230f)
(br 73
(k 8 5 13 0xc93ec17f4d1954221d4b310ca9720e23f23ab8849e4991f50e1627fd7d17a6b9444ebe5061e1634b47ca0c3e46162bb1c50912575a762e196ff2968fc8c4d6a688c3c6597e14a993dd1f91cc447c7e43e467fa5df21632325c98b844bc941632383aecafa46cb729dc3edd62fdee1fa75c161e21efb1967dbe5fe14db8d2c98c74f907b3e57f1307d9c8f97d85758a86d4e1eeb8ba2c388d2212970e234892d2e82792e84352329a5c691fa3fcdd0ae2da68e2795280bf238e9237ca84eaa91d63ad3987892941328709ec653cc3e461137e882c8e734b24a7cc3dfe17c928ae791945f9742e9394547e2fca9ce4fd9890f3ac3295c83d060a514e85f03b24641474c6791093da2a4953a43d5f27317459959295)
(br 67
(k 8 5 13 0x162fb03dc1d32972a42ed2eb3192f915225d671f1ca8e83eacd622c54b3ddf2a132c7ca264655f1117c8bb41489a5d63071523969efbab87cb2cfb7b852a2ce5192690f688993410a52ed66b11ca0ca69a8be61f3b2964cc5988b2ccf74b08ba5a9efb47c162b33f61f3b348fb132264a52ccf6295627cc3e223e41a60e72ad48a87b8388d9a47d59b8441c9d72966b150c5c47e0e2c62647dee14a456268fd5df20f72ecbe6920ecb0879954a324d23fd96f93691f227572264454b0f0728acd243d4abb22644eaecb5988ea8487c443e50f88a955323)
(k 8 5 14 0x20a88bac58aae2229575c7c456222c5ca2949d598a526459c44a14ac3c5f8bf1cb6117ef94c8fb0f35f58891ac5662c4759dc2c5d71f6488fc8c22e230f0be39512b50eb8f94f7d88b0b3458b322e0b11879947292abf20e536228f889a2c222b545d357e1cab51ca6d0e53690f3956b4d50a643961e598364cab32653ab13dc5c47d6a47c9720e0973d87ba8c1ce225a6d246bb9d69aa17283dc8d2a07dd1ce21f4cba6a84977c83b8be076cb2ba5465be41f691a563a9916621ef9349ed923dc929ca34d344751f91acc5d84cd2c4aaee4652cd97d8416733b8795c8d89d21ea8b944e92ef911f5aaccd21fa956c9ed4a2744cb2c659dc3d899a845093c774eb9444850c3c893dacd62ff)))))
(br 67
(br 84
(br 143
(k 6 5 10 0x48c3de467523643cf71e499bccae4454528add1ee1d4f3238e9f2ab276212b5293158890f1bb418db6c3de328d91112f2d7c94b1453ebf63a2370743487c442ad2383a3a86d2e82a5)
(k 8 5 14 0x1070897fc6c3a95c295fef929e1c27d47452be5fe4f071528c31773b5a8f31168dbf4e12d94f2770f3fd561baf721ebb0ff638f9ab9257b8fd87a94c30ba61d26da7723a478a57e8973f47c9093e5fe5044499c61c261e5d03bbfcf25045061e9738a96da930e221ec31f2712e8c31756a11d454878e5c21f28abecc62f3e8ff43d3525e1e61e4be2f151257092d61c1c9794789be4eaa11072948a94a46ca57ec740faab6284316d4af94791b236973ee5e05b3edb499926a89161874d8d88b2826dc6c529e6ee2d0f2c71b68b861cf58a4f56b0987c440f31e6e13c9f4c54794b1ef0705fb0a23151f626a5f8392353b0c2fa4e5e20f4911b96d04937f8c51766dad45d8bb495b63f1b71b1154ccbb2f8570fc2d5168d97d4249507454f2c38792e69))
(br 135
(k 8 5 14 0xc322a222c31b58e45cff16b4159d74638a0a95674906d84be4a68dd8882d5b711bb863aee5e1ecff1ba52cbe361ca7b18f2f0a588be52e0bb3db6cc7126dd3e587190e5a08b33960a61849b0e5e29d1f8d93b4cc47eee2d5b6b323e47d6addaa90511622d432f23f1bb589d9dc3ea4c3096aa1478770ea84a4d773511b5a84ba4c44c545da958e29cff1173b5988913b61a74afa8aa57cbf42ae3227492bdc7e2727d53c83dbe0a36c91ac4274a518923495cb494980796e9d64adb24a4be2a12f45d2e0e15c4be9aa73db95425251522a525861bb5116b393db6c3a83b8e27952b1e22e11238f8a0aee76079374e28fc3516194504b67d3843b9ee4450da0a944ee22fb6393b1432521a24c49d264b23246978799dc1dca4bc5d9dc8b1863f4ee8f844ced49156225873d2ae3f6c74d889b5f2c5)
(br 143
(k 8 5 14 0x79c1c839f24bccc7f8691caa14bc6c3fd5f2d90d0dba4a86f7918f90c258acd2f190ea1f497bde2a4bc91c34db11b3ddb64365e4d5a92312691bddca3944761adb2963da462370d559dc88a5e935292325c88a95f214ab31b64bdba2cc6ebfc674b1b6ab20e505ee31dff2314a91957a38db1eeb312f5a94a3182d24f9a1883c8c509269712e56636236f38288b3946493e0e4bd331571b7f9366a711ee8d8f746dba55e460ab3883894f416ec351625a1c4f3236388b2c5ca1fe55cc6cb7cb142971d598b3638ff28e59d2df2fd)
(br 127
(k 8 5 12 0x1573938549474978932ed4a0eea51c9394b44b64a4b54b1925b177085dcb484d0432c65c8c978c8cb84cbce24b44b96219751a58b196c6458c5c979630962b1c14a656385db1cf79183eaec58a852eb327612ebb4992d1dc53a84933194b2de9797d9c93341e4b4922e45e4a2834d14ba0cc6372d7095d2824c4e31b293090e13d9518384bcb6472562b94528dd9688ecce6a0995dcd47ba9c528f7a3d0ce246445ec70925e44d96296874b26a92ccd8a24ccb14a9acb412ea3c4e93330ba4d531a48c565d2dfaf9)
(k 8 5 13 0x13b3cd8e11570bddb62949db15f24447bc747bb848388bc1d8ae522e4edeef9558889ca2944b1eee16daac348a57e83acc4a56d9171431b72bec7daaf23a7836e66a144450a234f21272c4c6d8f9b78db998fb3258f170c5728f91ca4b5f335abc1ebe8f2260539b612c53edf218ab113229c9362c2486bedca48cb18c64ed3a84be47090962a0e7db957609f093142ec9e32cdaf90cb708ce30c53d24cb27a2c1764f6588c8f2a17db969641491c253b13b7e92362a4d8e2ec53a2c262fb5389765b96363ec4c94a1f4a5478f925c4c94b311ca7ca3cc71914232cc71dc7ec520a50b85ef2f)))))
(br 73
(br 84
(br 58
(k 7 5 12 0xf722ab08849aca98fe2230c890fc9648c899ac3c2869a388e154c5e224f92a72335bfc44843db62f1f8998f74be2a3de46f335c7c8f83f30e468b85b4480fe231f75a9c2187cc7d5623eab9a9dc1f30f558b614d33c8c424ba73246a696c3ae9a61c1c21883aed1772c966a5f)
(k 8 5 12 0x48c971d6618eb479448c92d28247e5f0d12f39bf4a27921a10e4623dd66910f3943e4eb84a3ce216c8fb9430c8784cd667449411d61fa84bac7f2f14d8c8a184bfc8c8a0c9e771f18623efd1f91f55897a24eb8bc3cf25d1d63b85b348889ac799dc174d65b4488a90f759ac3aea697bf45063e48c839126723e2261e20ec747e0ec7113ca54114618970f0c1d34a27744819cd6ab16c268ffc1a5ce23dc9192eeb0fd9d9273f47f1f1fa17657889254468211986944eb978891dc18f1143523c19ac88a3e5b1fc3c22e928e843e4749928fd0d61acce2926718c7b4d47448e9325c1bfcf2a5))
(br 74
(br 126
(k 7 5 11 0x2b73b41c82c5cb1a2e45e3b5f22654e0e1e4458f33c88b1e679319148a9f29d8bafc4ec70d4e263149287b5dc1c92be62e4ce3aff0513c854e0e677f89d23b277994b75c7c4eac617cfb7589cbcd8e274eb23ec5a5cbc459c24553a5749dc4cf30f)
(k 8 5 13 0x1f3072ae339f623cb645ec72f08b2fc7c0d6f999bfc48dfe16c8b97b64848a18a83e5feab2fec6107aba3cb66122e9a90722b1daf82faae3e1f30922e1866afb5fc9c7d90da09318e9072231510793d0493c76be4e44ccc48e8c98b888c4cb19847983d7449626e51e68ec557e48c4ec1c55a6454e4739063c8dcb257f9392235d222446ba7b26a3249d9ca223964b5324a4e6774187b843b87728912324395f20eb9aaba72c8e5e8f0c93b8f316c79aacce4347f1f0633b8ce1754211247cccb6ff05119c4495c3aceea1326a60a2c9978e51dc889adf30f24887cbc87b248fa5f0d20f2d1d63ec8f978ab424a0a5e75c343f8f90d105225935d87ce441e829788385b91b1d337f8c787c94f2c5))
(br 98
(k 8 5 12 0x84bac4ba72e5091c25d6771053cb1c2e8671e848eaf07728430b13c8839e6a30d394286463e557353b85b22e0b1afc9cb6f363a3c2245599c97658772467e90997be5d622de612e49cc93bbac7f1f14399909196674ccee41d090e24491f33186999ddca1e467212970ba4be46652ee7d01c697232de5ba4bcc448ee1126746696224829de460ce890ef2332b2d8eff055c25121d7093e8671e91725e19d519d94e1a495ca1f448c2425cfa1dd179d9e58e0c920a799cbac61b744bcee2226533a248286b04535875923418299c414ca3f4f2579d9114e4a1618e54343ba1a7521b05978bd170f)
(br 49
(k 8 5 11 0xf747c9aa62f925ea68bf4d45fa13172283d1230d50c3fdf6a745897b749ac549785b8f8fc75c15b61ad350fd8f91f2fe2e3dd232fe5f1525e49e2e22b1f7e83dcfb2f8fd22657c8bf23e3f26b2f1c2ff0f79785117e461de0e2d06b99c5dca7d11f558f31e6f75f8ff1fea74588bc7c539f72f6d848d410cb2f4897c5586997a24564be48c99cd6822fd41348bb4d65f0772875c7c98a3e49d7f1728a456323ac75d147d8b65f9866b2f0be24aa8c65ee50e66ff7c9d4374f35f84cc65ee12f7d97d163dc7b8f77dcbc55c7db62ec9896c4c57e792de58b8497a3f19728650b645d7e7f915979118fc645f8578fc9c44bf5f2a5)
(br 112
(k 7 5 10 0x878e51cb07058c14a25b479f43c8b147a948785f8b67b1f54a3111721b27af893bcc55c1e6a19293c5c8a91d72bdd7e4643cc8c49626e57f8791ef4d10d3c8f738a94649ee7521a9d20a8987592b961e7728645507729133a9190bf3a94b1722e49626e57f8c320ee522a72a74a08771ac7b89a94618ee2964a889d61e8b)
(br 126
(k 6 5 10 0x21cb455a9445c8a16132cd4ba9d05f9e6453b9052f8eb20f394e94a45cbf43c3e9c5f28b0c254418c1e5a1dcbf458478d3054d4e254487a2c890ca2fcee310f222231a49c54ac7)
(br 69
(k 7 5 11 0x7d9eee51f6394b67d0f39c8eb1d72f263773385b2acbf1f09d49e2622e45eaafb2fafc474f93a91d30dca928e582832df275187258c8a71bb391f2cb092658728eb55273334e9053e8dc124cb3a8fa4d9abfc4e88497c9d07c96cce753584e944a10fa5f6185f26aeb44e0b0f)
(br 99
(k 7 5 11 0x17e7f86199e1f350673290944a921fe5fcc5ca23c86c264e23c79afc33882a12652fceeff11e3b8c333c3e6a7505e16d1e2fc9abcc1cb3520a8ccbc5f0f20a9685341dcaff4b9f4338ff9885dc3cff3c9322fe2e3dc3fcf63de5f5d7985fa1e311870d938339948b9e41dd7e7fcc47fb0e86a5)
(k 8 5 15 0x425e74b142465eefb14a3ac2862f4b212ab2fc7c3985f1f66a8f14a17c478ca5105f449d5864e492cd60b0f26a265f2086a11eebf296ff1e71f43c30df2414bf72d0c7c88f86c9c30df2465ca3946d976f721e7b90d42650cbaaa1a3dce582a6484891bacbb3392330830a851e25e93c163e5f8e5187337f886a4430a3e1f353a84cb948f9fe4bcff1ff5f198650ff29b96463e57f313646d97e478dba190d93c153a4c453274869257c9848693a99123275f26523e7c89d3e61e4e50f6dc9c7b8ab0c391995f217e7972d0d4a77)))))))))
(br 61
(br 135
(k 8 5 12 0xbb0d63e5764f1ca97099237192f855a0a489324d2bc7c22cea5264a26489528b30be53a2d6a294639b6571b7179384ca9cbb23e2ac7ca65764f0c36395e87110ea6d88b55816b2f8cd746d8a759cd4f905ad866a2d63289b9532a115610ce54c8ab08699528394ae21a64ca157094b9114bc5da3f351fe8bd0e3627416d2247d6a4d212275098bc9c728e52aeaa132e552d0e0a7714a4463612ec314d2648b9c912a56389aa844d60a2226552c5d662ac45b0ca48c38aa74a57c9050f3170b347d16994abf4338c7254d65d8e5133132ec729393f472c952a45d24ee1dc38a4a8cb942adca8b1569185792a2a955085356a929b48d8db3ca245298e8b149ad91b9798e2727927299bba5622e1)
(br 143
(k 8 5 15 0x96c1c434b1b190764bac5382fa62ff558b14bc6c3fe3608922d2d7cbaec62452359c646d864a5de7271438b875c665e3ad19131a2a72395758c8abc16865f918f35f8c73e4e54b89921a31c9a434b6911e646c7fd0d66b564846d6a7513991c5ca4bcc8d8eb9d8a5c8e2e4b46dd243fe92e582d0c16db72711997a462f97e3e4ca9911b4c9e693a5d4a23645c344bbe556711e63aec6434ff41446de65b0ee1e52b2310d75a5d4a247093cca72128da5d921f48388d96de69508b7983196a451170d8d9dc7fa5d56c51fe236ff1453ebcc97d2cb612f75a557e4b4b54b8b32372f3cd9212aeb09575c5c3e6c679afc7ca5d321fe1b4a162c6d56fd)
(br 127
(k 8 5 13 0x84cbc969b45590925ac54bb9496922b30bf8b9253e47c86791a666a25b252958a950ab4a86cc75179a88ecc42ebe4b31474d4bb0713b5fa9e2acba70c965a45d199cdbc4268e466de4647d9195d84657731b7ce6761c2a514a255c238ce5b222f4f159a7d44628c37ed1c2fd764f4628c59eaeeee2328296e9f6322e194a58c9664759208b70c651d2ddbe5ac70a8bf6261573516151d12c504ca9505639177288b70ce42ed8e30c44a95f24abf65a2c47c9f6991fa8c89d254ae1fa5d96d1c628e17292abb116a750870a944887da9516c7255b34b0955592e2c54e29cb320e30ce2099539c6862ad8a26259dbdc2e5262112abb08ab9a98a95968a70b655a55b31b)
(br 95
(k 7 5 11 0x938e512a4366b27a38e51ca89619351fa8cbac45a1b4b97bec7c8c37e95329a55d1e4e424fd176e197c4ca388b1c2958888b06d2e9c29550822d42f96182666a711326cbf421afb2bb865f072127083ca942727952a2488a658e143090ab3cbf453caee14abcc22495a593544d5b93824cb496dc41e48a955287ccb42d5fa1c65b4b17688b1c5094d89c9d3317)
(k 8 5 14 0x1fa2643f4e1bca6b4912ad9a585b28efb8d853a2c4a8bb8db84ce284d907ea55e65b11b3184cc648db851612a8eb84fd1f3193ac7292b1b50beede324bb1627d98c5d8f31cafb31c647db86ae0f3ab84b9f6738da844ab6414299918a74b86cc34f9a6c64394a7ab98e29ceb14f1b7d858a84829f7114bb1479905a58f391872a9df6e12963cc7da652a25c4ad2d8efd1f9070be6caec324e231d1b18ec97e82b9b2f3a596c6c91b265423585a9accefb2367c9ca46dfa2130562895394288e582a268d9dd761e64cc642130d7ce4431612a8a775d35a5c9f2f)))))
(br 85
(br 143
(k 8 5 14 0xf71fa32cc645db62831b11b228ea735497c465ee4d51750ce220e3a974c5212718687121e7b9e7411e71d5483ac44fd7c9dc308e26d82498c4b4eea57c8db0c64b54af93ea641f4e20d7357c8a0c6d521627c88a7d08dc1c8d94b91d055220f317c9d4ce9114a2b35f389236288dbf4d950479c7552314a514a3f5967d7ca5cb18ff1f3079684c5ff418d9390bf079391b7e8a541c849142e886bcc96c1caf411fb1d0b6889b6f9548179cc4c5fa4d4fa672964f5318d87b97592771317e83dec2c93b95c2370f2ea7221a4d4e45aa47110ea2c2ff43e363dd0f91e3cb60f27764d041f52e222aba5e46f962a54a394726254bfe8220e670ee4f0e25f24e6495c0e26eb146eaa6bb4124e7b94522b5d54c75e68b)
(br 135
(k 7 5 13 0x50422dc27ece455c3852b395060b611761adf3351053e93962ac408b25672578287141e12425f22256214adb12e25d6325a790524b230719caee6b49176a4a762560a2a53512b0520a61c964622cb18a891b0df2a11b67c83f5448b18a57c4595d534117622caec30e211554c8cce45be6c21f2752aab52827c87c96d2a5aaa47c895828f907d4bd7e7ac58496311)
(br 127
(k 7 5 12 0x2946c9076587732d31198339233b93b5a9748da5b2562883c6d257087bb2c3c9932d8ea549694d61a3a1dcb1708b1284a4a4a089a6cb525279dd8ae514a338ee296353e92d8488d9de4a49491d2d2d116a12462256a25a8952b658637446d12d90be7e8dd27cb63aa91231a94b13cee297233dd422128cbdd96f9)
(br 95
(k 7 5 11 0x35be4528f3708869ee1c682a5548f70b72d285ca444f77ca3c889c20eb111ee777c81d5e6773641f317968f3133b0cb54b115487772a24449ca1fa774442886782984fa24f1112788888d75530d0d992bdcea8b23a6ca121e489d85fa1f26cbee6a435111ee52caf132266cd049d8798a91144c75c244488bcc3ccee88a947ec544b4b70713550913888f71fbe55295)
(k 8 5 14 0x162454d94441b2b58ac6df60b18dc55e61e71d23aa9938a51cab10f33889dc56db1d7b89a89588bcc26b2d12b11a09634783889bf462ac62e4d48396ccb22a6dbddf22233322a6c9632722a2c6224748eaa64ef32224464f0721212b47838a68d442622f3273179992c8a90d455b211d8ac9de63652d0fab18b92503eac68e2a47c9c577570ba30caf2783cd6be0dabb0758a8956c91d36cb188bec849154264e255056c85d0bb2745c8ea5622f312a86927848771f562262529c4456776d8ebde9e8f)))))
(br 97
(br 135
(k 6 5 8 0x1b69d18e790795da5c2b8d68908acbcd61fa9d2ba2c629fa1f28f6d833a455238516a118e31ca94b8c71b5121f26b15d1658823c8938b1c44aa43e8c536a2d4b11)
(br 58
(k 7 5 11 0x2a4929b462b74464d97d93c9187706791be5422a5b265bfc19c324ee6b29c18e0a1dce25f978d90a96c99667192659dc65a6632e36237472273396d35fe2c26d20ed91e6775fa246d9f228e6dd5cc791850be57e18ef31f286c1c7f850cd60f231b236d42fb0a17c9cabf9884e86b3b8ff65be4849c2c764a3c2d60e1b3337f8d9232218b554bfe964bc8c96aff2666cc1d7e8b)
(k 8 5 12 0xdb1f40da72d34f2891121dc7fa3df272b148388923df63e4e54b98c1e436c8d8a06d709fa452fcfa36c395c26d4e8b503f2f8f929ea97e8c7394e27d4b836ceeb50e55fb84478ff1fe6b3bb146d85fa226d7c8971315a9c5ca6344907232ff07ecc48cbe5ff4b127113338989a9352d5c33383afd16690bb348fd2a4be31462aecee2a48cb94f22fc5f0fb2fcc617f115499c316226d9dd120c27c98a7d1f2309c472ad40772198df2465cabf4786d20f2f2663647d1dc534eea9a5bfd16a5)))
(br 76
(k 8 5 13 0x48cf74ed1f17e2fe761c63e6b25c5986d254b334996890f75f882c3e762fe3e8b2722546b4490f4ecee2d4c912d5fa2443d2d32c7a1f6256626d50a2dc20d6691dc28b2c3ba44e2571fe4d4fd8f867638fd4a8670bf70a551252d1622c2cd165087fc8c4eafcef3b0955fc443dd662748b2fdfb1f2bbcc134d21767d224e6134f90279341ee6926cbd6a893b872aa32f10f3de5e589dcb570b6c2aeb1c24758fc46c6dd3479a2d4236e22fb111759ee255e72325e5e0beeb0eb50916f31ca39509979f2db08959a5c8b8a1ce63241c7cbae6b238f819cd27d1259692a7ca5e50e3ef7116aca764ec2ba2d42fb0e53e512977f8f308ec4e2e8b1e645c8bcbec61dd92951ee213278bbe57e63)
(br 88
(k 7 5 11 0xe514d8ab6c4558e4d492c55b67d0faa5072cb4b60cb6dd34f28911e395121dc928ee910f98c8cbb0a24ae3dc8f94a892228f20a86a928888922e8fa6b1de6c512522a7c9946ccd472b165e0f2f326a7cc5c1dde65b072cd4bf238f87b88dc45f62dcbc6d82fbae2e2d8f33dc9a99c3966a5f91c7d122cd2e22446cef17112a50f71ef23295b67c9f51e63)
(br 82
(br 109
(k 6 5 11 0x8ccbc43c87acd6a0f917d7c8cc8cc616d531f03dcb6a4cbcaf8f34e5439187bcec752dc7c8dc3ce2771529685b10f2daa63e11592b84ee951e61c29d20a70bde761c21b4e2f731e5a8f)
(br 121
(k 8 5 11 0x47c8f9dc2597d4b0d66c8790f24b8fa5c22622224448fd4a98ceebf11f1f8bac7cbea58c7296955f8fd24aa91ff4d1c52e25c255fa5f0a98f92ebf1b28f18e0b69512a7723d8a23f491dc3ba5c8f548feee691fa44ea2a384a9447918cd655c18eae6b12ef7175ab8977b9a6761164641cbf692c70b67ea54b08ff51cf78c8f71167592aa5b218b3906b4baa46291b7ea547e952afa2e3f2f02d9124593c358f29707d6c8f79da3d524442a65e23e9ed947dfa52c368e41fb1fa295749c86bde76a91f8951fa23ea938ccc545ee2231f5464f3b117939337ed14c71d)
(k 7 5 14 0xf9069968f923e22bf0be4788f9188eccd7f611d71f1b23dca9384b63149ca3f23359252a4ee254a91394cd667721e2cdfa3f6726b44895478466770f3ec31cb6b345872c6cf947457cb6185124592e44e76692268d87ba3c97929dc9c8958db6489889bde76166a8bdd3311b999dc8d8e1729132664bc6d53410b3999178dc765a0977ea544ba5e25e5aa96cd848d9f24b83eb6516dd0b64a8978dc7cc6ff)))
(k 6 5 8 0x11f2fc8f92d424eef9262a49334c5f2123659253ba558a46d310db2d495c2ff1164a870a4e950fb47a2c7b89d282f71f9de7624e62a542da2e3ef3)))))))))))
(br 139
(br 141
(br 152
(k 8 5 17 0x2541a4fe4aa644c94af3286579072bc869ca369d41b26b29dfe57916a62bca988953bfe3ab711e2657653ca1bfe3a8714a3fc4aa647f8f347a94338fe265768734c8c868b7286ff8eaac579fe15eb713257d0c364afa1a9e7b7d8969b2ff095364afa18c93969efb3a84c90e831322863a43bec1c63aab29821c86adcfb3a91e6916f286fb3f87f5d9ee0e0fe5783aadc439e5fe831437f847914d65daacef591734347b10d8e87b919d4fe48ca506355c751e1fd5edb0c53654e2ec7989984a845babd062544a96e29a84d97dcbc3ca0e41cb0beeb2478792eea9ab275246a9ab243267073b909123849fc4bd0d9a923848531f74d3f9d55e53c298714788f2d69b35034b869e91a55b29f24e12b732266a2bd2f0d72724e1d4559dd1e4f9c44a8ea7f8484f9c45292aa19fe0ee7)
(br 146
(k 8 5 13 0x14b3fc91a961fb4bb4cd443c8643e9624e432cb35b4d0c828af0b13ed3ad9a38af96891a743864682a972d12ad939e720a952a8eb79233ba3c2acb37eabca6a46ff9dd84a88739fe7fa993517647ac44b60a73a395329b779d839edb7704a9e4e73fabe970727650c58ceed241ca88b79cbfcb11079ca7e5a2d33b163439197750d568789f16e96a544b53e0ee9f4aa3e0a4143fcec3dcb40f7233f94eaf6d92d2770d276e513e5d8c93fa5441e5a9d9d46c90727e5a21d1d9daa6974f)
(br 131
(k 7 5 13 0x9ddb43fcf629ae50cb0511f0d5892314a5b87fa7a1a4123cd259427c953290d3d9fd5e2545bc35b250dcf39047ac5fe0b1418b1b0bfcd251c4c96e104f658bfc58a3d4227cb328e868a3d84ea52ede7f578b7a3cada7dcf35087588af4f8a9546b60fd7fd2c53e975b04fbfd3bacccc548e215269438b147aeca897f9d923a794f176529b42ce2a9522aa9a59fec32d)
(br 134
(k 8 5 12 0x2664ceb71d0879153fd648a8419d53b513893b276754ccd45983f9c414ab7aad4dd73906290696314e72df5b9a90f22a7f1b76f9da664ec8a8b53d9ae5f4d29a3666654491b9c4e848a7db213f5b4bdcf4d07f5aa666b851ce9d92742499c469a5345b87b23cfeaf29ae7132535cf099a85596a72891628c5b9d34a9bac58dce2c6762126b2a67f29e4e274369d73b0db115bd5672891b2a6915476763645a8e5041ac622a55b84ec3d9fedf7362d34829053d87f43caba985b88388a94c558bae734f)
(k 7 5 11 0xe48aa1c4a9d6e66506da58e55bceb9ca2497c442de5e3f939083350d6454587f2252aaf07f364af8aa720c6294f68b0f69507b45a9c8aa72455cb613281ecfe4aabd1144d0c54a3a28511978528c5a6c46723941ed42711428729623ca6a967fb9d54a6a476196d3c4bd5e2ce7616ea50d65d8867b18a316ba2dcc572ac43145b98ae516e9520895479a48296e628b34aabe7301)))))
(br 117
(br 151
(br 143
(k 6 5 9 0x16b969073ebf484aa484b14498a28e53e18c933392d19d7c3e632255fa13596d6d3b3bb9c50a4a1f24a9ae5a4b58a425521f29f2a45754a2a4b1be6aa710f94fa76334b)
(k 8 5 13 0x31a2c98a0f150f94c8db58a4462841ad43ba951636c6ca7c7ea6a774e8e47d873c653a4d6626d0637d854a7c18cca9992896d2c54b9c535071325a9abeeba4260a1c457a7c93a66635b03dd2512212a9b087b15e88e0c5265a4b5629aa24968a2c4707617d8c51ce39ce29915e3664e9f1f6b798845adc8794c444af3292a54d3c5b93e1e75b1f8fd4d5ce879de4a2c4458472dc57a7d3a6515e4c961369ec5b9321b44cad53e245522dc84a7d3b651b23cea284911366c643ce71cf094ee0e326b11936d3218aa54a8e71b6831f8953b91ebb1ce20aa1a5a62898a4c4d31132738e789c25122ece743c57a1273cc4489cf1314227c89a2ccafbb08fb14b3ed092f91e9527c52e2aa983889c241dc7ea126a4d53a4d4a5d543b8bf6f3a93562a446287d97c36cfb2f99c45c3c8a43d073ee6a13eb17c9963293))
(br 156
(k 8 5 12 0xab1069f09131ac422d26558914f8b31329fa5c943b8999288b24e45a7cb0d166a6524e27c27d1f4f9283dd241c6973583c142aea613c7b0329ed5eb71123c8fb3d90515692abea6932ba92b24368793e9a516c509f3881acfba698c4d612713d83598d1622ca59dc458518493c1dc6939ce247cc6991161c5b67b44ad436d060ca77498b3969772cd1624b531732c61a166e792d461e0fd928e74b69e22e4e4f478fd4941fd070d246358652465741925b19e493a2c3ea4a49646555112ccdb2d4f88b11622dfa9f29652dfb2d8fa944887daac65318a5598fd2444961e24caeadd5e45a98c921e48d5e6534898a241f469b19924f15e6492d2bcf29120a4b56d4c60e4b54b7d86d4b64a654f86ca7c87911126794253e453d84fc34489090ec82c5156a5bf63e95)
(br 146
(k 8 5 13 0x113263532ef3b24e0e796d86764eede8f165969563e48adbe760ee6daae8e4d451cfe62d851991abc549b71f26b0f21e43c3baac20d3253557652b8af21b2343cd24d452bf5ce49c18b774acb60a25b6526a93b9c1c5067b6dd3c4d53a26a9d6c94e20a5b9a4359ee9e0f61269d73cd61e53ca936c7c9474a98b2d8f8b31269507b6d92d4aadc4892d4ab155f4b1520ba54c8cee8c8776495353d19262f33c891a22739b47ecd4ca4d48ca6ad9bb91f0ee1dcd7452465ba4f3124f47899492dc9ac9e0a10556e9e5243f9b63f2d0b3a786ca0c3ec6e739053a57cd6969f)
(br 152
(k 7 5 11 0x4147cb143fd3c2458a1ec9abeceb19093559dc7c8a3c4df6650628da89a28a79dc9924c264ab57d4c3155e7b15b579269f84bcca78629741e58b4d0afa38fb3fadca6a4c5b8953fa66ca12b3b738af08e255ce7f0c5578e73fd16a623f632c62be27470af9fd2a5a8b7a2d4d3f07)
(br 154
(k 7 5 10 0x4ee1f190969953efb15e27d262640db57d3f127b151918418fe9e536969f86bcc2a69e4f9650ca9f4981fd3f4f578b09cf3b0d6a798e3efd0fea392d57496c1457d1cacc7eb624d1f19247eba2bf077b9d8348f613b6f499ce7f0931fdce9f15ba3abe9707)
(k 8 5 12 0x88c3423c38c362289113889e64469f511fa163118690f1631111efd8c94f152fb466464648ad14a2c4439e8a054a4c7f19a5bf63f3b13ea483a9de123e63222c24c36d3cca9f7d84f94f13e715bbed19888196be9f13eab13f270654fd2c578934a89512a654fbec4c93e7c98a53c8f2969f296f929653c4fd2cdb6552c64b9947b1949898c514b4906552be4132b339a56971f7e85ba948fb143d81ac54829f45b8b1d1cf6754f87b0fe9d13e2c69f3da94634913e07f5bc541fccaa5316ba0fe2c54b49a39b47e96e13efd2dd666485ba447b9d8b709f7e96e7ba4a560f2d))))))
(br 109
(br 146
(k 7 5 9 0x14343c73a024068e15f4382d2c4e60a20ab7a5891c3c878a57dd2ca651c91c3c51d05a591187adccb612864b6c652e4650d6623c48d5f01a3c649d87f8090f39cb1296879b6460af1fe0b4b15b3287f82c3d660654e9fc8f21e43d274ea5a77096c14e2e75292d10620a7438696222a7938adb861e3f2462cd05a59fc1dc654cabcf74f)
(br 152
(k 7 5 13 0x2667f0f62ae4eaf1f61427557d340f641b953a31d1f11f3b9434193349dce4f11247d067b5291f21a9913386886a66127721249e0a895a9270f69d12248cf6894a8af07f91a5420d6f012867391f09d57d0d2639d330912607b21add5efb32ce41955e16e8c8b732abec647e6604ed95f6af93bcca1a76af90639cfbb793b2bc2849384c645b8e72be2fa4e1265b18132a1538e749c2479bee4f2f)
(br 140
(k 7 5 11 0x444e74bc73cd4539264edce7525eb526a1cf2f4b496896a852239c20a84db353a857a22995a9ec1430923f5d9a87b72888c7cab05f2727f439a43f8714c9ed6b231e615f4b9a90f21f1d11267073090ca47cf6995aacc4990f48c739274d3c94d9692f06d43a4739093a69e52d1f81268f9ee972f2673912f49bec4ce72544e797c3eba29e47ce52d1e64ee723960277101a5c7e8ea5)
(k 8 5 13 0x88857cd566911ce1fd2a0fd067b1664d6769194c488a5418f64cde6247274ce222dd3307b5aa674d2974f9c85b9c37304ca75c23f979dc9d87957893156af4cde60e1b9a665307d588e74cc247094d1fd265e39c2bd6f731ce1ed6a4ecaf5b8af0b19acee9f4d9c92f4e4514f33320b2788a2450e6a21f3b998478b757cd5e61ca4ed345ce9a295523f97923024d3b73a685299666919fc87a5e4bcd257ade7301111919222bc4a9425795c4a895509fcf62944b62a24d4b612993525a2956f551239c93923b2fa5d0c51eaa2bc96a224555f555b84556eaf4be876115e888af1fe5a49e460ff2d52d3cca0e32f247390f6708953fabc9388e9965e536729327297c4512fb058612b708ac2512a9979091c45b6e6b79c84166a7110944aa58e50d111ca88d842dd3a968424ca7f1cab79cdce671f))))
(br 125
(br 150
(k 8 5 13 0x97cd45fa5f2725e7283f0ca4f4fadc7e8754564e56d191266a24e637c9f47f893a4d3e72a94a78b7a58c61f4a563849a241ae972f4584495615e49aef4b49cca490d61d4be914fb147c89ccd64e14f3515251c2e94f3da45434b5b8f918e285f2750ca52d42e54c83db1c1258e549a54a3e40893ad7434a86968b14b7f8fe4bd8a296ff52aa5262945d0ea52afc448ae14b4b3f994929454542faa4fad924629465a5a4d3e711f283a9e53d39119a3d8d8e2ca7ca72152932e74783bfc1523f33cbc8a87b0d93d9e483aa4ff4fa5a1c5b8b7508b0939aacec3e4ca3aa4e930870d27b5286507197d7527499051613544d3c4bd63272724bcea11c439e4f6294929edb2454f9139b89ed5e194f91faa522a328655294d274b4f82eb64fd08aa0f4b3fa4c7c939aeadd2a9d)
(br 87
(k 8 5 12 0x44aac9cb843dadc2258a1d5321ed6f4b03e9ec3da258ac70f697844a4cd62ac3f8d6995a81fe9a933e89307f49b64a487f8a844d264f313aa2c9792f8ca0e1f44e9563c84f0ea48d3a418c9acf64646b24cbe1567b0fd8a83f975063ca743c9f493911418e13c9d5121ac0c2752f87b35adc4465e25eaea250748e720f74d29b199ab1413a7ba78a6a0f35a59fcca9f02ea267241df23142468935a7c93112474ca3a85f498f935adc8a0fd8a9fc838897085d3fa7c2f88935add3a95)
(br 73
(k 8 5 10 0x24a1cb159a88e9aca1cd49aa5444922a997852c74bbcd48ea6a6b23a9aaa42fe3a9aa56770f075a48fd4a952535153cc50cc5163cc98ce41947b190f67c8a69ed159aafea24c4979353f8f94557e950be9f4ec9c0e29d9aa5e3fcbf0a58e9f37135865294ff13a2748ebf1159a9fdb24e4838c939513351b272927272a54e94d3e3e42f9d44492f839e5522fc5f9e40beb75fd448a8b792a7379272c922a4557e494bb83a752b4b)
(k 8 5 13 0x24ac524a992c47f87fce6de4bc294d6bf9398c224be2557e48d3231d627b1fe1ec8ed761e22c458e4d6b714ba3a1c2fe3a2a4b19392511daea2c43aa6967f0fd8e8f909945d351d15658c564e29b199784757e1fcb0c756e58563150b1a3a93070f33f6c6292fd4e92f2022fe334b72816a995fd1d167b9a82de8b4911d559623e4bf9393b0fe22d32bfa5d1e4a17e38aac9792f4585ba55e72798a8463816f15a8afd3b92892aa30f97c44a59254589503190d7e7b55821cf2c7111496c6952968b0e198a4b772324ecbd4a0c6795885f8a55ad2ca892798a5e7908ca1b4f97841a266a48c7b93a753ed9))))
(br 137
(br 147
(k 8 5 12 0x12d06d13e933286548c9d489dc4f88f31848c443e4cb4d5888296b4d14d48c46128916e4955e1e63f525465235f4fd2c2962218cf325b4ba689f13e6d222a6be4ca52e862dc9353a2c1d5f22fd4a535121e689398929d412aafa1a2522ab0778482853a8339c7e39cfe1d4a69f2772868b578610c2ab212b51095a8fc4454a96931a68b51f4e64254b1fc6411cf20c2791fa242dce7369f21fce61f252e4a4725e7e92f8894b929147e654f8928a6dfea35b12d7e857be64a24d47a6d2c828454a87f5ac257e7b)
(br 153
(k 8 5 12 0x9f43cb418d7e8f116285064646b73cbc45a3a292a59685097e4347bf4109979ae5a314b798d344393e628a6b15f222c5250f2f2fc4597e4352c44b093e2cc15751bb89fa4a95fa2ec5292ad95260e1c33b1c2bf18aab29a4f845aadf2b7988d91f22cc9551ec2fd8ebfc3e6623f455a2498bfc72a9a419cf2f278e718ab11f25884ad7dceab4783ca2c8caad3e911922c28796a221326b8483e50efd3163e16e4994afd045adec32d07cc75fa364775ba0dfe3f47506914af945c44294937e895968a508b34add06ff3f852a4c3a91d7f8c93fcc61fd268b5f94b39c7f10720ee596889294f98887f49a2d3e65)
(k 8 5 12 0x167251162255622d4e12325106b7314f74509d4f9ca4acb45f9071a4254f6bf9883dafc47c8e5a1ecbf978a3d852f2762c4fe97d142c33b1528ca1c2333b7f9ed06162ff55cb6debb15e2be323657e41c2c31f8ebf4b08f63f63e4643f579193657f259d8a53144f86927dfe6d14aa90ee1dd2b2511d2fec227c4fb14a9a689511627c35aa69aff1fe2fd3e27c35c74da4a9ed4a1ec294f67f0473da7d66fd0f612a7b2b862c1454a1d764989516e499a4e70e5389ed7e12ac557849a2c5493c45926414a934962ff14a3697e5bd662dcb34a9ecfe1fcafc148c87f24ebb514fc1e5b4b)))
(br 121
(k 8 5 13 0x4bcbf1458f901979233b841cbd122933113b1f5fccc599314bd2313e3f5b28309957afd8e7b07d4f94d97883ce493cc493cbc2c2d98fccd061072711599a023fe6249c98cce3359b5a2c112c54f92316f154a827915af9dc3ba7c8f8ff989318c91f56e0f5912645454a5612475153cafe6648d312ca38a9b192624c6327393aac5743ca4caf4f897dce9a2bd6653429692292a56ca9f397f849cbc999330d72f6c926a52cdfa48c97a949525e8e859aa66aa115b91abe024e45f86b2fe662fe5e27d39a4a4c978c59cabe1a36449a9245ccc509b2314a1498d945cbc38a5e0713aa64933d8aea2c49b12598bf2bf2e7b26cd60e2c5471c235a4c24d2a29e1edfa7735d2448e8eaf035a965e1e4b3126774f8a51e4951068b83b664b4b)
(k 8 5 12 0x9c8ff598fd2cdce6b0e1425393bc347f8ab1cea55fcc4358f93f472a63391b29890f48d0dcf191064c86515283438255cf2d6c858cec43aac9686724ce243a934b7f8489477faad1e39c39caea518e990fd4a83e98c9894a7163a4d7e2c2b3296348837c8f91a53210f4b58d1c24d7e5bdcf313fc1c8291f21f2521e7bad8ff0f6af1ff332030f9d8871ce39e4a6b15e1344669e96a94fe46507212294ff1f9c8839fce11c345929ee961266504aaccf74f1268f12d09934d76760ff2d285661662c4939ac1c59c66720a52c4d641e0b6392bfc9da1a12a6b043d2cb13b9e49d92c3d76232ff21a4d64b0f04ab161e2564f050a9a28c59687125af90e3057f93e578713167227caf1263b95f0f92d2d5723)))))))
(br 109
(br 143
(br 140
(k 8 5 13 0xb588cf4445ba32d128d88ddcc7ba0de691d3c2967279a6222c86a9444ac4e78dcec8d88349de7472463e47ca363f73d0c4893e48d320998dc3c9a95d564db156e8dd13f1523679d1cfa03944aac4d52f6ea8e98a656a1e7271ee4d486d6497d75d64d5bb1b0e584cc4ea2bef72723cce5a38eb1d7398dc3454e370f529c45b85a8b74fc6ca7bdde607a9aa2a4f9f4b50f7798a5ced318d90d0c632dc5239ca951215c7107727ccadd25a8893e7d488f94d4194c61ce6d53b94248651ecc2a50f68784f21e7b44ad532b30ea52a621bab514f5763aa5267118785ac45231f291d0dee266f7799113dd0f1115ad9427311a79394d61e7b29e7b8752956a9f10d52b9e3687)
(br 84
(k 7 5 9 0x1d69509592a945bc2421c5792c3c4a9d64961e1d71b24b0f02f9d6e67585aa1d671117cf40daf91d6123dc38c2424dee80cee5e0ea99c05e625e10eb5a0c243de824fc563627c5249a48e7a135232128d97d56b50b35b926950839ea9221f151265b4a9d62289)
(br 91
(k 8 5 13 0x4f53304fcd64f0508b328ea20a894ac442da024055e0eaafa28a52de2629121e9e1ba82a1b3d1bb35ab96e377310e475319e88b116752028aa548ea94ee2550144aaca789ea765fb794114ab111252d4cce46c27e6b0593a0ca08f60f6a59ca4a264167411fe86951d6124f44b52a86c960a14382a9484cc484a873d93889424425113b90944acc92a13319992f1124fad305283318db9c3a838a1c8a3941ecfe95598e508b1b5287529e9514b1b0a9d06032512a474ae94f8dd054b391ba999339289d37637353b935282a2c44a7c948d9ba528af24a495ba79b889d29edd9ace4ca46c3fa54f90ca20c993ab767a4145061a3766b1b13bae83c8da752b642566958884452b411e636670ab4ed359cc05130f)
(k 8 5 12 0x147a48e72dd0c758b64469246d5b86d3c7c91b86a0b3d2e64cd1b738eb46c72a36890b586a46995991b16d23236e743cd443dd63e67a39d96264cb11d869398793182d3d3a1168d93446e763e666e713e2248d83dc6c9a8787acc8a892b76aa24e87c95d648ceb273731f24edd6772728973a766a133234cc4d64aeb1263a9394cc2492c54449255292573c14848898a88ad7dee4044960af752acc4e56d91a921b4328db232b852c8df241484c8c0ca7584be5ce87a19fca48f398888c9498d2446e730da789d1dc197a0a26764ee36f71ee8dc444e4ab27293b9e8e51c55d06370925a14b417285047543a269225ae573c16861392aa77758a0bad3a374abbac75a82898dc34938a3d863646dcf0524a21cabbacdd8dc3e6a71))))
(br 135
(br 146
(k 8 5 12 0x1c3230a5939c3532be21dcf4b2be20c229e49da983fd2696531ce385359189311e4cb865f6129293888d8e5f190f24ca725243ae929d1c22cc873f9f68223c3dd24e79ad3c132bb9a8e126a256820f679ab9fd5e4649c9fc1fe473373c6c22c5da66873e80e33591a1c3f8f28f7383c87147c8c478fadd5089c9ba0dd38914a9a594c938529c4a9a5bed26c30775281e4eea4d2d6e2564e14ae112775d3e720f67583aeaf833e89475a461fe029d9aa7b05)
(br 140
(k 8 5 11 0xaf49cb7aa62c4bb5995e534a6dbd3373c6c37667112921273dc444c9491563dc45d6895a94b39316b9857cd5c217c498ed323746ea2ae111139e369938865264930399d4b53da845bea7490ca2a624ec7353a8369954ae7a6cbc72911153a6cbcf22cce522a8e9e47e1fc5d891455272f033a256b1116a0e2671e48b52ce5864f41fceb551baa90fe9eb9472aaa9cdc44cd4a058d34daa51d66e9d49e395230d05dd4ce5368dd15639d0e6d194e53e887157531bac35a861b74eb3acd6373b)
(k 8 5 13 0x266ad8c39e8adb9cafa7c9c1bb353f89da54a55b94912213b05adb9c99cf64f392822dca09fdd61fce129ea08e52956211db6ccdba1154175adcee0f25b9fd5e2ecb71fdcf1b0c39a9534ec5ce773312744a7b5b5b95b2bca095e2ee927770cbc2955221c25682790af3f8a52cca199adc0eaa19eaa637010a130e4e26a2be9f1d9c8e122a376e27cdcc2ddbb4f4ce22127571496ec449a9355b9946185855ee18e8afadce188a265efb)))
(br 141
(k 8 5 14 0x37420d4a1c30d58cec6e8f61ed665589591abc929235393f272660f72329d5e2c4446ba2961a71276e114ea947d3c538712c5422866228452aa602232a74ee1b2f08f539090d2588b14fa0ca0895969414eea3233f8256224d60a7f10d88a7e4e29e4ea553504969e790954ed0c4e86914ab1a1a0cfe1a553010fe588b12ad5f0da38a997baca19431cb3b3889f147b0d9c3fc164a1d49ea6697ad4a18af1572da39615365f158c8a3a9e8308a9fd0627d57271662c59608f2f0faab57c661af70e21d64e1c42e67b3ad365e15ea70e2a09fd2713216e512654f2f9881fd2a9abaca582829a835b8a0cd49ac64e3471479a8a3cd4e28f0f62dd1218d4eaf1d6529274487b8c9fc1d66a394448f2534e27529632534a75bcbe1ae7)
(br 147
(br 140
(k 7 5 12 0xf796c5484a227c99451ceb368dd30ca492d25e637cbee4a14d7ccb450e9b49149a189f7d9e7472467db0e2a7d13b39e8e27d8652436bccf63ccfb9890d7594929252df2fb9292f1f6c30f92a6c7251f227e92989c43e65a3ce924ec7c93f49a392313efb61d362a7513e186a9458af1f6c34491132c84d343d9c49da230d4cad44b5ee1ef2f0f7398687f04fa2cb72d29a4b54d4f86597a4df6a5)
(k 8 5 12 0x2aca1bdc57c8a61c4475c1424735829650daa194397bdc4bd06f384cc488a5e1069107148ccdee0e70ae9d2627992a229f75c349da929c8b188882c45d64e4075a6d6e5f2373857d544fd242bd4997a730d7d8579cf354547bc24849f6f3196286f78a83ccbe1a2bcb3a862665ecb3cc4c96ae784e16628913e2adee14283798dd30e2248c106f384cd475c960a1f444cc43f8912255ef70833d8fe12aa29e622eb079388af44646e786d3c7c9e63dc9cbae1a49455d969cc360b3d))
(br 145
(br 63
(k 7 5 10 0x14c8ad7c5341d65a8788d3c508b165925162a1232cbaf91910f11a7ccc5161a4b60a4b545888af2930529a57c544aa0b39a3bac8c8e52d6124961a4d49ac944c90e0f289132a8ce663094450dabb9c4a8955260a2be321635f09544d244cd6b19888af187111193483ca7d5e3746e8e558d1cc33bc54a1c164af7)
(k 8 5 11 0x415ca3ce1239ceb57d3c1f55da6879cc45ac35332f0ae414285e7094790d27dce284eb39d152ca39d870d978eb222489114cbdc848e727305222fb448e52ae75415253ba3e86710ce28e8f9d95e2be222bd3307b578a74ce5f117d861c9423cea2551212aaf4be4b1104ad9cef157bb840fa20e92898893b27c27e9b2f8091522a1d6225392aa432d4f638589e480a7c88d3d2f9982cd5ea713f330a6abd4f2f0a1979254548ac251e21b632cd5f47798af15e98c24444cf2f7583a8e54ccbc4bd4b3925e495114fccdce454488714c897a867547a842c65f110ea266861cb5125f153eabdef19))
(br 151
(k 8 5 13 0x9322325222a927692a22e1057d762a0b1ae8d69a1c422e2ae115d8aaa74d238848ec84d342d6124f9c45a9093291c6e9539c93e30d23330b5849220af4587149d762b43af87112217d974d1c2529334341c6457933266e13b871262e142422553018e8af1dc5347149cd4708276129338cc486c962a093b1893ae8a72769398857d1e963b26a22a7d8694229499109aea2a4d4985a9153e8eaaf2848a8a59ca4e9a22b0d10144926471157b893849c447732765093b284e2838cbcc55d4a9a8712dc2255e98b8525869392c45ba66f91121cca770a66dd88879d747b147a5be41b47b26a5f5096f65867295267bcc42dc969246d3a8995a83a9268b2ee5bdf32d0ea4356aafaa8753c893528a57bd3632fb)
(k 7 5 11 0x92a96031d161494d21574310e23e6a7f65c5424a75658a110e7124a969f41f2a1389d496a951e1f23e5423e5975f21a4944fb2e2a0ca26686cb7c9c4ff1908f9d9394353b9892d37432939aea0223e1b318e92d88d3c8692516647d3e221317d87cb2d11af8870b17d9f288d7cca7f0a12ae8e1ba7529472a469e8f1264b511afa7e32f7)))))))
(br 124
(br 143
(br 117
(k 8 5 12 0x4b484c449a98a7718a2254a2320935544c567642496a329a9c4a5bf5332f13254884a665a1faa509899c5738a6566155389d44e8e21fa92a7676a52764b49d3f898d2d2d38a64ee4249aac484859d0e5a9931b9c8889d4265e2332f4c92f1fa9d9d835c3d2f458a50ae2be5f232c6e731a4c1625fd1cca22d4a2bd2a25cbf25b23b884aafc424c6650834a8cb4b4c90926b2309e4eafc32c8495ce2833a909111adafc4566a65093cf52a5054b710bf4a91132865a5a644d6c658d7e444fe21b354c4e27519a7c2943e8ee52513159d915262bf4f64a1199d8549d67b630a54b9c622ab)
(br 101
(k 8 5 12 0x83cb49aa869910e5588b498849574312e930fd3de663f4ffa58cc3194b4989aa7649b1c4998dfe6744b1483a2a1cf33127433f89306d44aad8a0e7b1a4c4186122aadfa95147247154390962849a2dfa22aff9a84f935439fc27e22c511622d26fd9e91513e45535439fc8493388b1499a964b887498af55bf5123f4739ccab8fda5d1e0e7d0be574c91933d3f848ec31539c99c1e6a50483cc455a873d11341e63331474967a27b097fa0f4b6281c5324f22a631268b1ce91a7e3275)
(br 137
(k 8 5 13 0x1312bf412be26499d7d6e4c4937ed841dca91533daf89526224e7a997e82453e2a50f5f09f24d0efd2dd2cac8fd9e893c942be4b4115e3f6973db88891c49ec9c4e9315292afd4c9eca389f8893d27afd16c13f27a3afcc60c6a5131258af31adc44488d74b652493cf41133d2d97f5d31a7ebe4f42629ebf5fea3d2d0e24d3d29693d1c97895295fb314ca2c88a4a1d488a252643e8625c49a2c52ea64c516445126762898d2ca5a642da1e7b14a4c53a0fb3d1668933a1c2d93a255158789d2628ba5a4dfb3b13dae850ec61b58a314eb3d1415294112f3d62ccc5f8a5a0c9e2254c5069699adc1dd525ae4e49d2f3d0c22a72798afe4a26252e7b5312a7721e9e8a5062a93772dccd2798a2c2449f3eabdfaab)
(k 7 5 9 0x11916c3fa9629473d2ca4a6b3333cec4f89f4a8baced413dd4b1113aa190754c944a93e4f4a0a5a19e670712a628714643eb162241c773164af73190710796888d4dee63107a5a1e18b417b943969dd4aab))))
(br 145
(br 131
(br 63
(k 7 5 10 0x1ee6313e9d887ced667b0931264c89da4cee71069368c687b3834a9566bb10e49899bfcc659cafc9d3efb098d7c14662759a8ae9d6822cc4c963535d68a5455f151b38d65a99899126951fe26471499dcb315173a7e96cb)
(br 49
(k 6 5 9 0x93aac2d9f625b5765a7c0cf277d976126c765cbc065aeb2d260cb3ad7576065388d35726abb9685dcbe66ff18a26aab39eae32e8e32e5eaf)
(k 8 5 13 0x499473eabc1a53a1ec87329262acfa9f0ee10e77528a4a22a528a3dc515eea588d0c9d9511869d5dcd61e4c49d81d532c72cd7735055d5cc749d0dfe39c284c35d83acd556770d24ed26c74784999655ccc89d2c528e72710e1d55673cd53e7118629457a3c23cfa2eca53bd467623c7b29423ceec315e3b88f1767724a4c0ee49498932da7cea1f4889b45295f532bea1830d06b60b67db688f21e955d90f529dc4a8fa9f558690f75b5565d90f529dc528cb1a4fa9f43b141fea512a939d83fceee70ce54cbe9305f5d849aedfec314b2da7cea21e7728f4b09352bec394be738c311f579696623c3a94b0f3baed0e1dc9a941177354ece21d49ebdd0988c3c1d526145333bbfc16cda3aa7d56a9)))
(br 146
(k 7 5 11 0x23cff196758bb58a967f0e786cd41a4fa4a8eb52cc74d4eaa901dcfaf72a41569f4bdef338894b89852eae3b9d62b61054bac4cd5214f4562bde2225e53b1475aa457e8f4b89cf47b84e8cb4fd1df64bc55ebe30dfe18eff9da67498a93d3ae9719)
(k 8 5 14 0x3396cc503b2d98c3b9f67593a5d0c64647da96ff989c43b87762b24639ce478533ba949395e195d69f1f62bdd63ec653ad7c18c5283bb9d52491526297448919529c57625a6321a54633337da1c7d889bacc70f63ba852d28a3aceee73890d27a3ae6a39c39cf6bb232eb17d8c7d9fe07a650ff9aa86ae73a5a7123228b35ab834995768731a64318c74793e75957296e5119b0abe2655c21b35466ae9f739152769898a31632065315262644ab24fe77126c7a1d2c2c2630c67f036cd513498a81fea315899091413fa540fe6d84b166219e33577f8bb21b63039ceb0998a1a18f4ba19c410f577fa1a1130989b143a8934f8389d53257c665ecb1d627c96a8b2f7d83167b5f283090c557862abe8e3ac578fef7af854d85472c65f450ab58a82264aba2c9e2615e27aab7bb144ecca0ca3dd44f797a963311)))
(br 137
(br 151
(k 8 5 14 0x4cd1522a4faa415e8922a8baf8992228b39d4a4548ea4a8ad7d3ab70fd4c84e92f33132bb21e4eccb43d7b2790f4592d0e12d6e32d3f7708319687628b732c339113d84b9ca7b628fea61f4650fac518a870af9296e994f88aa74af32c498f6b73b87d1ec368fb5139439c456325b3eabcc6b116e508935493b319271199da9439d44ee2321c61a772329da4f254e827cfb271d4224a69f53ec557b745888b5b8711d75b28b33152754f83ec5454b9409287a4c9f3889f549d69a07749aec1f49762b2d0e2fc5d67b272dd3309)
(br 147
(k 8 5 12 0x494a394573a131128a28f255895e4257e63116514bfa984451245afcc651452962eb0a50c6af35c95ce3ec48aa47d98c16e96771428b618e7444c315e459fa1bb25a08653ac8b8898d3f5f0bf988a5a282bcd725739458894512a4ec947d8fb22d7e57adc579fa516229fa3a640775f8bf8aa74284dac5077879313757e655b89d17ef7116524fb150f736916c5116126bf508bf88994479264485fbdd09a49d586222751320c6b10eb09a39cc3e8369f58a24caf444ea2dc49c44ca3f4f84f8eb464b14ec9446431abe4a7573d3427ca5888a12bd6e0af8a9d67d24a7515f4111ea286322e8311af84452b0912a1f64a9f7390d46449afc92a8a28a633a9314aabea6ab)
(br 153
(k 8 5 12 0x59c7722258d747da4c31b0c83aac424ee1dc7298e3254889232cb276dee71864ec45b0c2654365b9ede45445bdc458ee22d96c31f6b70cb329413b8c6e7af9fc12aab2cc456d68b5b84ed2421d3a59849b0c8945cedfb0f0ab12a3a91525cfb476589d0656588889299597718c9fb47b79411f74713172858d56bacb0585cb19658754262292b9ebe9f11e1ca3fd2caba18a127d8a254a51268b1f69d5b89f1494aa2c9d7e9574f49d14a25542fd8e8ab5344588bb08890ee9da4bf62a5247ed1ca39652d29339e9a18b4da4ddc9ed0e4aff)
(k 8 5 14 0x14b1ef573ec50ea27ba3caf2a224ca97bc44a59155544a9743da328987bf41ee6eb0c32c30ebe5fb94afab93d50def3b13e629164f5ee314b757d1e8a2bca38cb168a4a9b1958d0c32eae5fcee2a09d3f83fd7cafa869d12aaf5bb9c3f6c222cafa08fd18657c667747a5c9415efda88752968a6ea1255c3ad4459ed745a684ab2c65c642968ab73f532213475040e27b4c88924d09318b73bd5c30cab2588cb2ceb73a3c7bbfc26557848b739cb3a28e516eeb196f7a69fe8612ab71fc2ccc94fb2c3aa4a13b4d5babc27d561329308b4995eaba9841abc2655eb7a3c1c224424da955b850a6483a94494da953fb9c3a89f5283fb2d2a09f49a953a12afd0fe4ab2d1613e50b15caffa5864a541327fafc1c62bf49e8e5658af628a52549d22dfa151aa9d4952aa3b9cea513a3b916c31fa2fe0e933fd2e7731))))
(br 125
(br 151
(k 8 5 12 0x43cb71526e8fa9318a4354a21aa554a1c5b899b2d0e2dc87bd93c25419d26750ca870935ba3299aa87b0ca9320e266332d5290d2645790f888873dadc2a622a51684ea1a2bd32b71968712daa9ec4b53326719434aec3eaa939aa2c49d1e2dd314ce3a32c9d18a93abe1a1332729a534cb5bcca3144989372b2f074b19619527338c843cce229f24ea891d444286662864f3545850c74abc65ca2673550d070b76ec442666616ca558c665a63)
(k 8 5 11 0x8b24e6207b5fd1cc08ea52bfe5b19028e7d5fcb63211f779282c444a958e32e97191514665a32e4b157fcec54849a251631cb74766b0f0ab88822e230f9d87291647d7c44516324c625a6350adc2d82d9d42db95960656388b116448c4b66388a7e8e0d7154750713f257fccc3f89d508bf969192fe8e2fc9f18e9a2bc499cc57a762868f1500b771a1a967611e0fd4b3ba484ee5a2c706631628fa6c664a0e6631264b8bf18e8f61cee0f27))
(k 8 5 13 0x75438991d4e2495cae723c2d92e29425ce29973841925424e226b2d494ca4f18a2761a92d9d0f2f23a4344d67635c653b0f1068392f5964aff1114f8a5050d7d1655d0c27b438ec95fe08b7e8a588c661e16d0f21e7faec4965a4f8e754c8b8794d7faae0e1253fc9c2eeae55e4a93892bdd275fc1c294a931c15d268b8389aaa42254a126fd3eb1c328938688f2ef1144a2e330f9db0c2248b6191e18a8f21b3b24a2c63343232939788ac94a598b190892a22acce459d6333b7f84a92610f1972b9c9f0e713e758c8bb62cbc25e5e31457bf64a065489d4458ab449cf778ccee0ecb0e7a18739aca9a74a91264c9dca4a2e5e2ac4f89f218ab50afc5fc45311155f98a13ae71162dd3abf928714ecb188c34446e60eeb72ac97a7c4bd3e93a58c513e9d58c664eeb)))))
(br 114
(br 141
(br 115
(k 8 5 14 0x7fcc426292d34ea47e0a9f1fc48e4a5652f9892f8483ad6e0a4f47d11e4f9d60e630ee539128f855cc51e1ec8907b53c3c4b53144a3c4490526287a3e893b89890d1ea523eb1a64e241d25077529c4ff43075a692f12f3d8e8294eb4d968a58f8a0cf41d4c73509acf4ea9f0634eec32d838a0cec3aa3f7b86aa47f84bd22778692d25e4be730d5284f89f3699427cea36895529dc47d431b4ef090ef0d9884fa0c3d8a213325c2a743d8ee12a3293d3e750c627cf67f83adca393d51d3e8f93d21c91a665e123a393d21c91a665f092a61d68f1f8689aa3c2ac389d68e9f1539d83ea7c999ec7e0e07755c1c9acbc2c69aa26d22ad3d8384d6ef553bcee1f19)
(br 143
(k 8 5 11 0x13a1dd076285060a7118c96aa54a52d354cbfc318630639dc1d8a4653221e53e5f1952a1c598b3ab93511620a375999436843cc4f216c9cdc54a77418a7c54a9cc6964ed0516c9aaa61e4fe8316628353b7d2e0e171bb826ace7b3b13b2e95383cd4a98a9a2cf209b3b5990d52d061eb720a27231454cf6da296334b15297a39311d44cadc4b8a95adec8ac665e1d42dc150712e42438db56aa920ec5a089722a5b2d43ec1e6a9f)
(br 157
(k 8 5 13 0x2322c458c54b705343bde9e7f18a12e4f50d3b9edc21767b31562435ef2f27248e4a48e7a2c4c522ab73287087b16d66a102cd067fa98e12deca69838872dc359ecbdcbc9cac23153980a2644e4ab13b92f1ec59ac42667a2d33d898c510741ade022945accab7989a452852a0d6e5bd3d3d896b85319793d38483931b790e823149ec4d6277ae896d8420cee0b66959adca6b142c52d9e92d62c4c5992e0ef61a08c52cd1558c940f3416284ad043ba95c22823b9a56f311f87bd3c98dccab020d4a559de8251c7f3dd8441956a9cd455a2aa39ee48cb33fac686ff23a9a935ac94f4344396f07a08a5d4c4c98625c43a2c9b358c8b154c9916f054d51d045cd60e2dd6719508a92dd194745ba822c491d06028ed742466ba58e158c3416e4d8ccd4ef0f)
(br 101
(k 7 5 11 0x48e332f29e08b9abee5ee104551d31d1d1eab1f624b1347831acefba784bc4cf71f67b9a49184f11e637d9d65ec3115b0843d2e324e4e10e13c9d69e1c22d4d65e0c5a6ccc25ec299a4a4967a4f58a495018cd1e264d53324a504f27f26a3f9013cc8c1e49a98cea3152e3ec973fd1e0e9f)
(br 80
(k 8 5 12 0x1431667f077a3858c1c319667fa79334f61e872623d8e109d0b6929b5c27b12562a1d62163250da3acb448ce214e711fcf631d0c9e86336cd532ff12a3fcfa264479143db144cac4da23b4f23a7711e4d5fe633aaac25a99d1df6133a3bee9e5949885b59d3c25818e0f432634f7d9fc17cc60f26d3b86359ccdfe49507099a9ace1eb70a3bed3d4c66a0f69eb844387ba6b15624f4fb45414e637dcc56e26a8cc8c8cbdd332f)
(br 45
(k 8 5 13 0x70bdc929354960e3867b4716241d5625d2323221c752de9a70bed3f4f06944a0a0ea82a254a554c32aa639a845912750893a844a26c31aaac9aa7c3aa9629b33b0a955225c34a24368fb4d4ea9f2662269a10e751e4b0a246aab628b117b98a0e5c67b33059ac4caa75b84f51627d13331314484393d4f9d458c95ef5710e27cea2b331bdd3c27b7192d1dc2ff26618cb7aa81ad4ab7809614f49eb86264e47bb86332f)
(k 8 5 11 0x132650b73153e2625f26a837fc1c6287a890b7458ff50470cc49ac653e1d50511618b0c99328a52a52e7116e41c3ea32f74f8b14d43853e2a56e830a992a5dfeb329a2329f089aaa332f14b4f8655b92323315b3d3df6504299d48b11617c8b3ad75ee07f4d44c62c04b3c94506473d14b70cc5fe464a7adc2656e52d8a9abfc9a89f62c8e0e8714d709622329190c44e4ab17b8970b1a7aac27d8a50e9f23838aaadcc5186790e2a5887589253584c9c535314cb230e127ce24389aa7e4650cf68313d53c7bd1e4a9716e4958a2dcc51164c9d535a68b10bea9314b743aadfe77)))))))
(br 145
(br 135
(k 7 5 9 0x24d0507121d673b27a14a7f599eca49491052fa84afa98c51ec3a8e1424f24bd04eeab0c5588a4b84f624d4b61cbc61862ac4598a93bd2cd641c7f0eee13d9492849e85492e933cd4c9a9352c4d64b9dd5725)
(br 131
(br 79
(k 7 5 10 0x15e18a7549c4c7b1354384cd469a31d352d858bdd2657bec368ea464448eaa91521f66b2d3b8c526a3e9ee6357aac3a875414c6264989d4063ae994af010653aa4e324b4ae95e6528357093a5c4d8a194a0c2432d443ccccfecb)
(k 8 5 12 0x418fea1cec5711f277398287f2a65a25d1f31a945887f27271349053847f2b85dcbcc6990bb3f81dd76750a97f8773fced4a1fc3fb2d32e70b6708653f83f9e43fa5d521fea61febb11ef71f62c51f5723f53318aba3c1451e57cff6712e3fb2cee262511c4ff0892bb2d8e932724c8e1065659feee55d4725d521f62c51f5723ef7157142b17d884bfd777b318cb0b147aec5dbdcee32cab86d2a576ff133659fd668715e23c9a98c124fa3fcf277a08a0a3cae11e7f9e47f9b562ab2c68f85dac6c7166628c71dd268fd5c3b98f4b7f892926e1147558249d53263578295fea998c9daccfe7b))
(k 8 5 13 0xc5127313dc3d94b434a9a6b9c3da3231446692386b67babc4c50dce31cb10a170913628be7a4c443b9c7f8e7849c489b14ca39c58c4cee4d4899ce871ee2f9c4899ce998caec314ca293199a89f2028698d62fb08cd5c62abe9655c23293abc265e31462cf63e27c3193e4653397cd44553ec77d827eae97c244fa86869c414384a26ae7f0b32629f266ae4bd0999c65cecb08947c5d9572ecf71923e50d1f3f91f10e4c95c57aae7b8cc05ce2ce2bd8f197d91f0e21c51f1f67fab9ef4317670cf5ff3929650dce0fe4ec4dee2c5fe0e78ebfc2a56613f5147def139e90d0ab8e847d53498abfe9e4cc99cd463a5efb1564f8fb63bde3325)))
(br 137
(br 151
(k 8 5 15 0x21e7b21f0923ea5109999154261e9321e0f70927a64498751fe71528774ba3a8a8979e849c744f89d976ff1779dd5d4a29d2f2d12715b08bb1127527c4aa4e1216152cee3ea925a27e0e293259e8a997425d969f1264f9c424ca28784845a2431a5c4488925ebe9f8f88793b83c9443d1221c4b98e76225f610d4b9f7573dd3562c522a071a993a51499334f873996499450e065aec1c4b8aea8f0743cf5331913d4f87d1dc8aa2d861dc5f8bb3bd5c524af0f3d84b6767725a9930c14a831dc4ab2e669f09f5285dd5ca4c3cee509eec218c224da22444a94b72d08320e7b36a8430e76264f6528348ba7b4e9dd62e1)
(br 146
(k 8 5 12 0xe7122af8c54558777156619497b87b264874317687d4c7f8ff39cd64b8e72fd4b50e631d0fb47d323ed624643fb2cb17389107f65c547387f65a5d8652c4a98a22acb70cc46591973ccd3e23c23caea1152751768a9f41e59615cee41d8a2d15383d2c5098ab15594d0af83b151950cf7470e120e57c65321dc8b12b313fc62abd5623e7b18a584aaac29570cc43ea5d2658418d2e8ad7c24d153e9154eafd861497fb8483b15633b)
(k 8 5 13 0x8cceca49ce2ac55b9c73a7eca27623d57498ad1c0f7491fdce4f455d0c1ec93828935482793f4d62d2dfe1fcc54144c85fa4eee6918a14aff5deae7b26613c994ccfee7097a898ab19dcb42fdfe0e17fa940ef4d31445b85fe9312d153329134d6285b70a7e9624d761157b89f99e6c1134d6286d24dc34b55825caf498e1bb8af386974d057cb63239c998f6933f87f95c7b70d8677311261dd3361943151266772d0998cccdce24c498c6e70eec312e25d8665af88eb9c38ccc218ab99d1d1e039a2663534755e41c8e870895a8855c54eb5715770844d358a1d56f38d2e8f3121a4890d8a89145459a0f5d8c90d8eccd3e24c4fb163ecb)))
(br 125
(k 8 5 13 0x5b926ff2ac498fe52d6e24c2968b49d7ce33108b5b8aba3c64838c34768630c0eb498a9874392c3c8c8b78a9192de6216ca6c542dc942d8f2cb0990b74d26abf3188ea2a5f98d42b72324960e4754d2c62a29a478f29f65aae8e13f4943c0655bd64b616f652c542224a6a7d27151562c3319ca4b1d7fccc2ee31c1e4a10d4d6674d25a0794595731c1d261fc99c341b516bf141b3d3d6e710fe318a0c357f258a863cc51543e3a4557728e25c4393ecb071312bd4383a1e8b21e61b1e333b05bcc44bc3ca58585ff499993b4b84593f4b98c1e4a142a1bfc87c945ed4a565630d17e5a5c206343a4dff318e89d89dcc50e195264c4499948a8b0832be624b54a9f21e51c52d3f4f13e3da742869ea592e8724e0e21c24cf622eaa7198cd6332f)
(k 8 5 10 0xc749afc2fc54a3d574704f968c7275272f147848939a8bf1327f4c64ae72925586d1574f9aa628e87f4c64aff1391577ba1a2a049afe93159293128231d270d7b8894548ad2c4654ae7879251258a8c586cbc8e94345915404459150e2a563c665f0f9db0c4c43fc066605f30e2b4314349c7c47967337b8790ab1d43eb853f470c54993f2f11f3f87551c4ccbe32e70e7439191161ee7f3ccc526232af5589315eab063d2c974d5271faecee0ecb)))))
(br 134
(br 151
(br 69
(k 8 5 14 0x62a7c3ea4c49a948d9ec3e907187198a8f63520e3cd4a18a934881271919217cf2c5b9bcc49becf73907b83c4470a0e3cd4a4891f08f19384f6991964643de36c52f884b0c266131313e2327549bed1216e951e6b50f38fd044ca460e0e179a263ce36426b62bc27ee71b8cd3410713448754e8c95a9c62a062a4ee6f30b65fc4c8888cd2d0efb3d91320e4e470a64ef3b03dc64b6934448d98a22b1b8c88ac6c889dd0f1f52d740e144b243ea4de61ec93906898981b33143c65f6a70a5315f65362605fb9c651541c48b1e7644c44cadc0512b70ee709ed5f0f)
(br 141
(k 8 5 12 0x7b11ea52dc1ed8a385325bcf49d8673d8a50a5339ed8a5745aa64c632589384adc3d6e891113a828a444d6463662a8705f31a25860d9141a6b9d12752828aa556e464bdd0511119799cf4d52aa4628e1314c64c91f0d69c8fd4a09e8ca6447e3254a95ce18c4bb14479126911248d1ea52462128f0a291739d58616c4ed8a54a0d0f10fb397c87c8d0e47c1c506579d4374c58fcec388830975dcedc313132554e29db9c1c6322bdc30f3d8830950e65127b9c316b699c3d6e770c58f94a4f6468a8a514a709e49aad497097534a6a45f727b38770ee70a5480a2447ad4a68d6449c2791554c462d3457cd5f67bc9cea07b2ea0c57bed6e9f)
(br 125
(k 6 5 11 0xb718af31323d9072256e4f0f27b98cab8939388ca9cf224deea916221e961971d070b64933ac6470aca476de3649f331c2384e7274e88994c62c8c448758c83aa4ca74b578d93154123262ac5ee9f)
(br 121
(k 7 5 10 0x9aa4454a2462831c2427ceaa9246c544a4c628c52930927666424549d484b16ae7721226509132af3184196355e47096289d709ec1623aa24d63c83ac661209d2da7c27ce31913ec50d2a94984c93e4ab8449702114f2c557d2c498897b9252c67bb0caba4ebe31c63abd5724a6b14b31cf220d5e7b6293326279274ab9334e9dcaf7083bb751513a7114a314ef392721274d8a8fe333b)
(k 8 5 12 0x63d8c38452c658f0f2746298ef7098986c57b8951ee330be9312670d760ecb084a5c8490954a1c8c9158493a935d8619c452d0ec50ee5da7431d26464e14f9e59618f3b212bb8789118f3b1061dd2ecb7bccc0ea710f2c52329398d9646509275762bb092bd35196e1a08bb3d84249d3a8f72724e9508729576a9739092a4e7109628a973871212c5384eebb87c8c5f98a08962a4cb7266124eca097edd2766e9e41d5265dc25523144bc24628709f50193884b1484aa6ba8918a7084cc247091522a75938c5aea26b67b2124bb2d3e0995a94d3ab746e9e41ed6e264dd70a743d87b5babca68a69eea626449b2ce25b875126bb54c24ef13)))))
(br 145
(br 79
(k 8 5 13 0x1071e450597090e7464faaf1412bde653c2bd1f79cd62a57c88d3ca0aa447de735a2bac4f626738a928254bace707f9a95273d3e4a50462abde6127352a43fa94296322ad527983d2c92895496ce4953a4448c93b1f798792124ec7c4793a3ca460f331263a8cb3f889abc839073cce309628478953c8424eaa92daac8cb2c112a90f27755855a974f35bce661e61969383b142669719988cb2a25789d8fbcc25cabad9316591f0714d928871d51965b9e6b5709ecd4713a98a8a8369d49abad19ab854aac1c4792f81e5274d264ea911267b0fb13ad94887f24cf673838294f23155e63d1623270a99aa322a53d0e784cd45494b33838e7424549f6c527b19a39332826caa4a095ec5a794d297311cf3d2fe9886c9ece79ed6c58d1e4e282b10959e89ea9f51a09e45894775c54ff1b)
(br 135
(k 7 5 11 0x5896745156275773518a1565dcd612911353a9352a5562cce114b529095aaa425cee63b169a20cab2cf4b38d0424e8a2cc4edb66a31c589ddc214ab33f9ec3f90e038acd76873b87f2ad5e12a7f16a52aa5cf1b1ce12b5331c8239c578e78dd4c24ea6a9176c710e73ace0e24429e7ba4aec274e2e713aa4ccc8982ed4b3fb9ea21ed5e8d846cea7f4ed04ef25)
(k 8 5 13 0x2228a8325667b26a1631131bec4cbae9e7f1563cd4a41ca5498f339c79cf412709aec1d2a2aca5093628f352d94838ab3cd090e735d9e9e9531853d5613b3b35bcc738b188a0f27084d0479a969eeb058b9e8e294476eadd0c5aeac458a8311a7c6ca08bb0ba3eaad623743fac6261a5d7573b849c1c61962fb176187117d9334ede74f63a3c8d848ac4eba38eb2b87d3ac3ae22892655618a89d5c9395c6493216d8b473d82dbcc24de6e1126c503dbccc67d63873a65664d4759c2771079a98c9e92539e0e932652aaf1d68a859a253db18f341d15578cb39ceb3f8751f49d504e23cc8acec3ce2b3516a1d6673d8c83fc1c9998cc713379925759dd8a19c79c7444a121e49a17d2a1e71d39cea93083d768224b15b1a95531f)))
(br 141
(br 79
(br 143
(k 7 5 11 0x3147d839d61ceb714745bae233920e3acea20e995a84e5d74793cf4b99077395d629252250724aa91e683adedb4104e956f339eb22add64f4ab9cf592d838d541c475d1cc6ab15b7996cb1b9cea273752c68a9d7192c64c95775cf6d62a4990b636a2c39d07389074c9d56b35)
(k 8 5 13 0x7d1d5125bb642dd190ab14ab19c84b871b9914899ac9dd63640fe7da6ac5ee282f753ca524a49e0a7983d4c4a8ea112795b844b15ee2440913cadeb74f0a5a7cce22f32261d7355589aa749e855bae6a95b294b0839abac9a8631d499b84f3070eb938b3bae6b3d0753c9f7196591945449e0a3da2a831d621e4a4d60a9d26a7085d3fa54388950f69d34ad422444bae6a756c93346424eeb4654a1b55b62ac623471075b9190a55b87b3fc1e722dc3ad06621235314ab14653112a5a87f2a5093acf64e20ca698c388835b8631c4eb5b07d38a0a077adbac48d3482504eb532b627a73a3d8e6ae7))
(br 115
(k 7 5 10 0xb72baa51621d4a5389053ca3c2656e9aa7614a712dc2de4a16f41529e6a70f048ade82a593d464b716f13a395915d3a94a5abae764d5690c65b88955c1ea71f13d8f90724b1f23ec99a8c93f81fe0e24e6744abc9a9353bc3c506b60ff5983c7d6e950a5479358784ee0e751114490f5a93d4d5413aaaca0a963ea9)
(br 91
(k 8 5 12 0x8cbeca3c1c2833b419337dd3c62a9e0f627a2cb38c8a514141a2d127596d0b3a79fe0e4d46294ab10f253e670726aeb0ba9c8a555d621d4a58e8a514a6b3db74ef0f04ea24ba28f411131d3a8910ba174f29d1122d90675a78a3947aea1e75458319e4759126b107444ea225072ed044c49d44c74449a52aaf26a2ae8e0e33b27b1313b3d88acee9669b283d8be9d08336912a513d15e837987b41c92c5676775892516d6e88ca0f5936cd4599333da9843acc59c3d3d1562ac672bc8a98a4e9a5160d22a54a8359a2455ee637515558832e7898995b879dc29672549399d9591c525a9c1e831f)
(br 67
(k 7 5 11 0x770f73bd3c89c7ca794f8886c9167f20e8fa3b0c4cd1e5049a932139a3b1462889264c7353d8c52a683692825066b158fbcc2ac4754aa947855b1452aa4599fe9e23262ac43b953411522c6331513a1f4629dd62a083b95341aec1e3e20e6926a2c50734acc8393241d522c58a054c1ce341239de1f3b)
(k 8 5 12 0x29e315eeaf43c57a1e376833b1128a91d5490f24aa93148f9250fa8aac71e4521f4d3b844abc3bc3ca0935ad9414d4a96ec7ea63f0d918a389dc589b218ab13bd3d1e1c262a241ee9a9922a1f60e4d5d69512a88aba8b5793d0be8920f3527a75883d04899ecc6c52a41ecbe2729eb15190f68cabeba8b1529a90627b4175a26778fd1c44848c447babe9e2bc8e8918893d3dd5f4f2b6272a509dce54a4e55677629531f1f8a6897588ab2c6228f16270858b143cb8696112445163ad2ac538556af09931a7a27a5f27a8b1ba1d67955858ce54a77629525653d8cc7e8ef305daad1e43d521e74f21ea91f82671144a7a3ee9e7f11314b1132c628e23ce9eab3ba3e8ec3)))))
(br 143
(br 121
(k 8 5 13 0x2247759a5caf0d68b1167104593a9f5a87913ebf3dd4b19156b70794a88b36848bdd620eb3c9dc7ba2e821176b1ef5b4fb14126eb1072fd3248abc83a2cc62ad6e15e7b12555bdceb1569f14a1d49e94aeba3a2d8a1164993eeb54d1429ef75481dcd23de82a90e3199d89f09dab9c66b151525b8a9a08c52a6762ac5f98c4e9dc4f5268b27a525158c952570bf4eadc1e556ada7cd656c2a5ee7721c55a7d2f33)
(k 8 5 13 0x1cf1913e21ce72a6439cf5912e931560ea9149d76770716651c282776e9474ee2ab713e55aa64a4cd3b24e55deea5133276a9e068aa0a2450666dd88c4c2c6721c445ce68214b3949e222233d2e2899254445f914ea4593b2708b18eea22c4598ec73507722e4a11692d8e6a24b635483b9e458a4b63628770f21e4ee9f10922cef4138aae8e17f25274a90779393924a3ad14f3115044eac735739252c49c92e459534112a20e55d7516495413ba4c558e24c8529c45a9de721663f92b9e76eb))
(br 147
(br 115
(k 7 5 10 0x27a3d89d3b9572ac5f8ee7ba38911093fa5d96169a5cc412b31a5afe4a2c6231313e17e6d4ed4b3b86127c20cee99222a93a8bf0c6450bfa98919a93d2fca797f25a59dcce294495114f9d43b89ea7d961227729a6992d2c52ac4f224a7716e2fc614f94d3bcd53aeb)
(br 157
(k 7 5 11 0x6ece46e97e88bdc1e62225ce24ebac4788f3b92e23e0a15c388eba987758d7d264e45fbad6e0ee8f61c1c2fca9b398e18c8ab2c2c62a9317ec37b8a3afca694d17f533caa5d63f18e26a14b519c95b35adc358ad9acf26903cdce7214d0525e0e932c5d60fa3ab1c296722fe0e8b0c54588b9c8c727a8b839a5870f)
(k 8 5 12 0x44522f743c30c917bb2c6187096e9f4e89d2c44ea7c2dabc8a9622bd3eab11e41cce41ce14eb0ebe55c4ece42adbaaf32e3a2ac4ea7c5589d4fc94618914553ecba3bec5f8ab578752ac48d344f92f3d659150fc30e97311564f8ab27c7b39afe4a22c7b0aba3abccb169a597f258294918a2adba7307d0f6529dd634588c4c444879dc52cfb3fa1e7929a117473d89d13b4d0754eb64448ea4ac46a6bf5b85fd1c4a875256a2d91621ece31112aa496247a4d564e43a8d34d05598c8a28e41924419a69a3f1ba495b25353d6590732c3edd60a29a82ac4174f67f889e488865cd69a8b0a59de9a65a0a0ba8320e20ce671112224bab79aa753eeb)))
(br 153
(k 8 5 14 0x88adc8f14a98a229f272888e6892625b892a7db288afc456ba27db205ab76a31d88d3c888a6b0c212ab54a3c5589d65a7cee115459dc39c946ec457f13125119a4bcc9d9e74f4794f24c3b939a0b0cfe30c528ababc644ee4aa6aa57e18b1923af317f2515b2fd4a4ac453ef70da628939a8ab32c32d8735a98c32ac61aec21d6ad90b17b91653d6a628589b4c5b2c444fb2e8e16e61d3c63afe7616e7352c2dd26bf13a2754a23e821e4cb126f34f9c62a18ea9afc2a57e8f15613ea59e6a632c62bdc4eacb4ba39ce4b0722aa0925a98c313b412b630e333912e31c9ea2d862834d8ac1e770f)
(k 8 5 12 0xaf28f4b0b54ece416b6d9ca2b311e6738c52edee1e68f1c2af1d63b9fcf20b33d9fc244ee4c52ac528a3ecf2e133c955d1e6579111eeabafdba0f2244ee52d2ca2909ab8a2b9c6293aafa5d1c708b54269a27d4d384eecb03ace13bafc4486e869759dc75a256eafa3bce621ee15eeba28af16e7fabd041fe82366a215fa09fdcf4b0afade967b94b30c2ace6a91b23662ae112a255d61ce9507b366a277a5ade8ebf92c4c12657d4d6e30df65cc4bc1c57917393ec639070d33945b0e762bc29586adcee3a17e18a77758bf0afaf9d677227055b9860ff5103bd056e25459a74932ae6aeb73d2e4b0f)))))))
(br 99
(br 125
(k 8 5 12 0x14d30e5aff43c315964662213ed97f83cc64a788b8cc45e7331fa99861aa430d53159685d6c2a502dd3d0e61aa63b3b1113a88723d4a20e53e22a51ee9f5484bbfc4ccf731a7d8a0ff439e4af0f63c93988a9633230ea4c5197f8c387852a1c45c54294c71122a29632295151624d88bcc2a5b2ff998116a531c6422a27d4b19a3b0c464f22334d57bce4e3f5330892bcc38ac9c889273f60f2524a0f34d62925619331febba2c4b87b44933439e54b199d83fd4a6324f4d1864fc945294f2be4e27d2554c5421ca1a258a23cc31ee9f54c445787bac49f2be2a15e7f9e49f628c1ce44f9fe7952c6647490c393827d974f9184ccb5332a5fe30c45b64af13315e1174936d353ecb13e57bf62a22d2d2bc579234fb163218cfd123649866722c3a8990eac338844b0cb72d0634c9234fb2caf83847666870d6c32be1f35)
(br 145
(k 8 5 13 0x152464a94994387b0c2b95b6c8b12b69f578a90c557c1d26f31198a88ad6d5e20dfe52e9e12d44a95661270f6188aa3c4451f4f10e7b9261e506ff1fe19cfa43d2d43acc973b166292212c5386b72f07118b5b49a7c9a932445c2264fa08a7962abde64247098a11499a5a9ca4a869da4dfe0f25f24ae1879ec21c7756c4b4ca53896994ef430b128349a186ed0d268f9783a8c32c41e4713ad05268f838a741c41c4b96e5ab31622653918a988a983cb4d22c5b2837f8754143ca864148aa4c7b3bc953b152132a5186a9ae80ef51a19e41e69e0f27ba2d264b1187aec18a792b84d4ea26a9125a89ae9943aa32794f8bb18a44ac43a90e9f07d264c58f899232875da0c27cea4d4e226a4d4db0920a0ee38a4e0e5c63f2d62994388950ae2134144d748c91944d244392582ac58a24c24e328292b5d709e5fecb)
(br 121
(k 8 5 11 0xfd1267ec944d4ce4d6620b667262791fc644d6325143da967903da9519186a9a4dde4b07107479157f91123a8abfcd620c4188383a7c3890620e9ac55c2ff45ccc2bdc22be6a2544592afd2aea5cd6622bc7093b7ecc63a52cff07bcee8a22e66294a49e697074564a14e9ad8c576c651cb7731328324a9a8d983a2a2ba5769aaf2ba524f29362849d743f50f4952d2c1ac8b528a554933314498499edfa24dfea5a4cee332f20a9d89f2bc57cecf629d164947e8af5ae13310afa5a77079a88acc484a9c0f6938394d4548cc447f3b22a24a7924b3183d2e9327)
(k 8 5 11 0x7d2ba9a9c57f2f2229d846465316ba9712f0949c3c2a63a0939ac1e2a25e9792bfc9792f45823a2dee1531512f257f8929d5150a55dc461e12f2f1761a52e8f1155ce5ef7143529334d5498a9350ea2ed264e1fa1e552a52b2454792a54b4908b3ecd6330f9db0c5c4f225e5e22292a5ee14f9494cc62a933b232937b91514b988b12de31cd62b2f2322c62a41d193c8aec1c7ec54b10939895d2c60e7919862ac48fa329941cedfecb))))
(br 154
(br 89
(br 135
(k 6 5 10 0x692c41c532324649c6467b2360d28e99258c6e761ed0946c3baee46870e220d62e71332ea3e464aa9ba9c93926c7e76232a10fd2a5131fb188b1fc1a6767712292b9dd6b7)
(k 8 5 13 0x2ec8b4b45b9631524b331312c6762dcff27e662dc548b7af89d7f95f3b16e4fcce321d7390f65d95f4b13e54cce4b0713e2649f9889f8289f4c48c89f57c05ce0d26d18cbb296a29ec18d969f13eaf83899c1c5893227cfe26577090fe738995da75ff2309516e0a4b4af24651cb67ea7e0e2d43dbf4692862a4374ca778ccb42ec4cad4be2d4c22ecbaa1176083534fb2c5da7a4f51d4c85f1427f0da3fa1d6218d3f231422d431c75325893e9707b488a10d69541841add6251c8ccb53e5b7fc6c4fa4627cfa13a60e0f232b6f3ab84ecec9193e13efd73b2e661dcfd39c7ea4a9f7585a4dd2d6aaff4142dcf654bf4588b727de62c44a8772e9fa8382ea760ab7105106955ba7ee65b1e6162dd439254fa5e371f))
(br 84
(br 141
(k 8 5 11 0x1230fa3ac950720e43c8c86750c1e3e4547fb643fe0e3fdb233a08879ff258e87508f31c1c83a1e1d6321fe751fa63b1c7dceab23a47c8a1dc7f073c7ec6894a919156eb1b28e90f4191f73a240e65f8f93b1ccd273c1ceab725e3fc7fb651221e3fe7a3ba5e4a3ec3e87f2e923224ea0fa9734bfc1745a9a52f0f8c82458a39d12632463b8739dd12459d410f67739770f83b0c08f8abfe322cf3356c99a8f198383fbec297192aa897d9d5b20eaff0693ac1dce2248aa0e7ead63e9f)
(br 131
(k 8 5 13 0x3ec3ea2c459422127711625542912b92d0e28b11648e5a5b1d6314969c444a54ae77a091923eeb73aac9685b4aadc8788c9c57621d121c4694587da1c38a2c87cec246873492336cb58a48d272debb09daed0f5106962cb444a2cfac31d62d6121f43485b11e6936b165a8f92373a7c848ff348890eb43d13092e85b4aa4c8a8bb0ab3bd2c8ad44ce15723246e78484be32fb9690113e5dcb449d567594d8cc26e64942ad197dcb4baa3309276a591f7992513f1f75a2e8e25aa4c547392d1dd77232124ed17270ee1dc9a43dce7d8931424f0be775d855ccc24e1f3b45dfd8675)
(k 8 5 11 0x5dc04062c65270991bac27c3acbe3212e75a4d2704aa4d1e1d53f2380bcca586ec9666456762ad431e61d43a9750f1d2cab1877a583a9565184c652591bfc27c93449331264f96e4629699b744f913237f896ccc27d165f89995667a7bcc9384fd244fc9d16fd8a9150b727e2b332672311696cbe32fb12308ccee9a4964753618c32ac937d9235342dc97a4dd719848a4bf4dd0699d95622526eb0898ab0d170f0772eb3b0ee930eeab0b0bf62a8b7983a95c558d6930b57ea7dd71f)))
(br 141
(k 8 5 13 0x49ca68d944cbc4ce9aff1b20eb4710665d6dd625dce11eeb7e8a6b9dff250e715b97bae122542dabd6f1b32f7e836d64d91f6556b2619fc55875a59ce454c33fdbdff311d61c5ce4546c897a392399cbdf60ea8b23c4b8713b8a398c47a74b7150ea11e9d45820d173123eee1167555c1c62b4719b2c3ab64a9a8e2cf47b1b9dff191197f95751c306aba3bfd960eb5b05b48d1d5e197330fe16d5e2be4a2243fb2e7b477e9234cd194787d0eb050e33320a22475388aee3cc75b73c1c12aab39e0e254ab9cf05063ab9575abfc4ac1c25c765a8f35cd3d829317edbc5862a55d1983ad72d2d94113b592a6b5058682ab31c5473a2b050e251cb673c1ceb1f)
(br 145
(k 8 5 15 0x1e6738e7112f34988915e7999639ccb388ff4f75c244989d7f83fdcd3d75c145792615e49d9c5794d65d3dd632dce16a6522a7512e739f4798ea930f349a75ff1915616d4b658aec249d0abb58c6af79815675a698c939fdd605b1067f3ab2dcf01079d3e4e49c3187f998a4d9e9b4f15ef38a86c875a4ccc8aabe32fb1ce7f839cd7011d705578e73fc39c739fe027fc64389e647c153b250bacb59616cf325e9cbac1fd3b3380838b2c57bce0b1f2128282bcfa5154f96d6d564c4969b41245b3ad75960fe266a21b4be951562d8c24b4da7512d559f6739389316c2da5c968953baae6609293a662dcb493bed1e2743f8fa630632d8833f9d5cf07)
(k 8 5 12 0x8498d2552c92d4c4648ca2db247483a324bbac8c84ec66aa7ed2d262135b04591cca52d5b2da4d5ef305bbfe3a072365165dd079693c1e66549abe322971975bec498fd093afc1e2a0fb090aeaf20ad90c21847e5ac456e74b2d9094ba4de62bc4ca4b1d29a79949262fd45848bf55f157dc9c929090dd233093591693232d9798cb1bb2d4642de9a3f4ff4651616f4d3cca4bf53b157d87522a6924c4b4eeab0978488b49bcc4e853dfe630999794747c665afb1169291973b2e0f332024bc8b8395b044bf60b631051055fadeb69d2a620a651418aa0f33aea2de660ce707f4ec042be8bb1bf5d71f)))))
(br 145
(k 7 5 9 0x32e0e7b9fc25cfa82bfc7b844e0b0f3d87f4ab2423f151fe3fe0ae1051439fcfa3841b4f67f4eac41f4c62968a9f6329f03dc1cfe41483d5c83a33638f9251528716a7b879191577fa0b390ff8c87b3fc953a176ff13e1fcf6162ff5dc1e5aa5)
(k 8 5 15 0xb115f5b8fd1763acafbbc96770714a5b8fd4f9ee163157fccc5896e5790720f0522a3dd0998d1d334f9431437bc548aa875709dab8897bcc43f9ef2d0b7418875d84edbe77337fc4c7f96e2ed0e1fa20aa538b9c22d0575ade4b0f1fa2c458a32e7a184fbf482845adccf250e71053dadd33a1a2244498c15fa12b111fa4acb6c289050d7d520f6b716e9f7ecf62621e3f4b131b9dd63dc9cdac7b8f75b0a58c89f7ebade641416cf6fd2547594120f251e711548ff1ff5321e7b39dfa03f47e8373bae32a513a1b49d45632b103dbf43f53b33089828449edfb0f89ade771f))))))))))
(br 121
(br 99
(br 73
(br 149
(br 95
(k 6 5 8 0xfd1f47e86f0ca3f3e9eca6aae24a7d70ac44a89505144692715283da541ed2a52954d27907e3587921a550ee1947122bf54a97)
(br 75
(k 7 5 10 0x21c43a2c97a0ad91fe213350454f90f159791522b091354fc9c5267efd829c4266127e893d049f8286b0d62ea7e5e551119f8f614f253c883c94228f66b1fa4f9765e1ecff58858917090f6588389cc6b4f9e448dfe1ac5d4fcfe0a8d10d2c435a46869e4aa1e51a4c887127828d620f2f759e4e2a5)
(br 84
(k 7 5 12 0x11110913f15aae1c358baeb13e36f0e2132f75cd4848893592343b144386b7ba949791e20e4265e8f2a89791f1533a5436c8752897a247f8694388f39cfd094a85d21c6dd444bcff8e8d26712f27dd7093a96c4767e44692a2a6a2223dd666b928db4fd0926ef7479450ee8f09591bfc52ca2cfc2adb4b64242adb66e8909a358eea533a34a6a0e1dd4a1fb1913e9dc344ac443592f25c95d679)
(k 8 5 13 0x1bc37cbc234455050a24b46844d7e232311a848448fcaa5b47ac47b8554dd2a1fa3da54b60ba7d544629d41552b113283f20b1146a7c9f94e18b3f16259a35fe0e21c51162cfc8d4f8de910552652a2642360a3150f2f5281ecde9529c8c91d6c8891ee92149196328e99cb6a57f83291a3154b050b6449ad3e8b232495c249493c151a20a8687b25a3c4960aff6288911aa4bac758c444882c9dd6b7a3c0fc3f60a8d3d9132f20a123829c54da4bfd4e3f48d11a709d47e91b0524e224e19c91d7ea54828894686f1ed2a3123248d1d466ae0aa95889953e195050caff2463291170a7c41c4a9a44ab665e234626f0ee6281d72f629047594cde1946b20a9d8828c6925b7f99c4148ca0a7d20e888fd828c692414979bc9f869c54a79))))
(br 140
(k 8 5 12 0x2c6932515e2fc97a97372acd493a46998b19d89d8afa6cbd33868459c457a3e6b1514b2cc975487b0f659a0e924943ad164967a6b1332a8eb15f1784b6e6a2bb435447bc8c425b7351b658cee2a8d044d355e548eb1163da7c3d94e1fe8954cbcd616c3e954929ccae84d86a456222444aa50e4eceb23c92bfc1ee962468f75a9c1ec97bad09a494b45ca5c8d2f86abc3fc8399e964eceb97aa4f2c51622c44be1b3b2a8db1ef151124ecdb4699c439b67b9c5521dc91949534fd36ea2436767b2764ecf66d95d22a1b3901edfb4997897bf4979ed3eeb3c84cbdc4561a43cbc0ab2f6da7c4bd17a5a76a4bfd16a5)
(br 131
(br 146
(k 8 5 12 0x2a32f27a0f29797ccc4f92e9390d9783cd164627e9f99b2c4f66608d5793e839f89f4589765dac27a82a0e7e4d4a8cf65e0839fbfc3792e384f29f6592f16d9a846a5ca0afee33f3dd6c48c7e4c95f4551e4d57e1fe9fb8437b142a51b350cb37949516c69fd7ccf3b0af1d47e106e14d5172fc9fb58a684fe066a5515e5889f389c2384b4ac69f3a98a539f853528c518a4884b2456251294298958b8e15461aa49ecf2364b34542927929bad534b)
(k 8 5 12 0xa5a18a92a265c267e2361a2345fd7445a54658a55f9c662384952fe6715162a583cd2d1620c4358b4b12a8b095b0a922562aeb9784abae63170b33160a25f418683cbfc1951a23ebe235fe5b9d86731446a5c4f9e59628ae12ca1e5969db1488a1a82d5c414f206f3cb155197846837629e55f4b3dc8ca5895988959e8a52544ac24a69114ac5693270e20e29f3a847abd1a15f4b49c758a91d61469aaf3acbcba424455d624e8aa3676af0ba48c8aa3ca5a4e5d2daa42971759a2d2a29671075a5c5d7f35))
(br 146
(k 8 5 12 0x86ccc29697271053de468f11558828aa52a52882a347b65a932f2a2131a1b2d5b9f86b3de66ff1d62c5220f67152917162d90ff8ba2b493e9351ee54a0c48d8aa5c14ea0a937bdc65a7699bfc9f8ff8e8a98acbcee0d99f9f4416468d20afd20a1f5c27edc48a8a532caa45c91a228b955c245dfa9520a7ecd4cb610eb1334b2a897196ff8e8244b19eceb9fc8e233d13b57870d6cb10fa97abc4dcfd4a9e4f61ed2e0fdb89ec97a5d4abf)
(br 134
(k 7 5 10 0x112a914e14f3d37899b2d3e3ac3acf3731497594525d62a5a24445d658ceb13e315d7733dcf67f2329223c47ccdb622c384f245a7c9aa72afa5852a2a3db857f170970e2a53b88ad6c8ab6c2e9ad121156da2432d1a9713e415221ed5e7512a2363a4c62a8b9a8454d26b1734ee8220cd6895488b0aa7b0910ba790b144a7a493dc8d8b2f)
(k 8 5 13 0xeacb292790f61ed1adb132950ea2bd8a439ee0ef5d132754a8b3314a2cd60b2302952a8d978db0ca9112748a9c414f7ab8849172fb98db416c28d0bfa4a94e208b4ac9c528af21d2b2f7ec542fdfa12afd12a4b93d3ca35ff1d12aad97e5cc5ccf62549944d6c256b6eb0894688d57b6cbf84c5c5884cd965e132989566a0ab352c4ae95d3aa5427f5d4c58a14e5512e9f0412a8af3d8734f9d66b059187508965c9c4a8959a825d173f93bf44494a174eaa98e85369612a89a1cd45fcc43a8fd0f2c53ddcc2a54a0f6c50aa9545d962f01))))))
(br 87
(br 61
(k 7 5 9 0x1e43e912b1123212929314966b2764a444648cdce4e45c62c8eb69f17e1c3233248626abf2b882bf436c64afe6a4661a553e8bf41424ae15fc3448e4e5fb24ea9920a4fd271665904921b5b919dc5a96719162992b9250aac922223347869114348adb16705105919059e83a9151221ac58c9e54e8d)
(k 8 5 12 0x31a2c22e4e91031a1b193e912212cb0a3b2e4a5946428f233b8eb41b1522115929dc16d1222b0d28f276d9cc21a5b70a0d2ab10db2d71510144cbede4d41f49562c8c31cbeb61e444cbc631ccad9ee832ea7c44925838952d6462fdfa222db1964c516959384365e7d08f21a7d31b2c0ca7d91888cfd124bc37c1d96730ca49c194eb476d837d1c574aa2ec61ee8b6488ba5491895379f566990993b8156467d1d675479231ee0f2574f91412f86d6d3f630fa20e8920e8a944ee25e4495d3e5b6588a8ce890ae17a649fa8e2327d939198b8a92888895c97a2e3dd333122e32e321331786d1d12db3988932475992a708f9d831cbd96f7419073ac4f8d4255d60eeeb3aa65160a92d90565c8c45c5d668d))
(br 69
(br 79
(k 7 5 10 0x22f371b7270f24390553cac7b93247ccc36e4e23e567b96c36e4e38462c16561b64560b2712b1e5d72f2b91923284a442351d4565f833588091986cbc808329acfadb1f62352e87256329113a8709f495a364a7999b2c2232b5283c92b20f331c4be8d12f3da947610e294f3738b91925f1532c4be2a8c91946a1ca0a2e8e88f8c9e4fad9)
(k 8 5 12 0x11910da3a25071473d9194ad073789547887224839bcd31105f44846a55d62570524e9583b2c32438a34d6972b223446a644c8f6959590508d95a6464917088ce5972b4ca54de22a23a954cb2c21c83a562a21e333b7facc455b2a726630c466572f479271b719434f63dcff1198a875154968f1ee3f63a9921a43a0a7b1779c91a3dd4d12a35bf62a3f50d8e8790fb47b6e32699d89587ecbe4b1726223c44cfe564c65e14e7b708fd14e7b46c549583b9adfb1d10e0d7530f6384692573936d748396f52dff499788f7bc65b221c92bdc7dc5435cac991ec455ee4148ea55326f11d1ecda2a9393f527829157ba3e22a5))
(br 101
(k 8 5 13 0x1c246c54468f6eb244445254fdc2b30f78c846bdc849377ba1c279ecda2227fa32b14882aa349124625eeb0959b9ee56154f78c8f744ad51e990d643843c644250e894ca5c48d2f7590d3e87d0fa4bef6db2c44c9233e90ea225491a4e62c049192aeb06318a6f20caa359f6121626324e2b25b95841e4b351c31dad90c0e33511132b15073311225480a24b611d8092410c97c54fb253290d469ae7e1b60fa633290c9b8939258a9967e11f2f23265849ad2223427e9541ccc7e87d07b9fb84fd4a90c3ea127e90123a8a8ca469f67e6b4b8431ec3f5d6384f7110ae31c8c1d67b256a6c26de07598c2484a0e672721a256415370f72b93dbc708eb35cce2227e430b68d1c33383c9435c64f29f)
(br 108
(k 8 5 11 0x89119b193138a343691a3dc7d4488ca348938a7c474fa12cf2414e29709f9ac455533b979f68722a9d87114e529bc9f8e6999ac25c8d5394a4b9583e8f2234b2b17da3c4387da7e876193720a7ba354e23c47a3441c8d47a5562125464e2f71122244fcda5da59ac4cc7f9742e9567e3f5193cbed3e831059590e5888aac52a2248752acc7f8f22c4b18ce414f28d5387920a4312e12f2b2195120caa7d4f8439f421e4a79032cfd0e0a78cd2c234d621ccb5d3c9143fc43a7d6258c4b9ae5e21e966d52883a3c218b69f19c10c88b84fd4f9e4455fe25d1e20ee10aa8f5896612e3c9fb854fcfd2a7b)
(br 136
(br 79
(k 7 5 11 0x11749c9588f6d849dd6893da9c54bdc358aa254f26191948c478e33313d919271c6668375875a2a3ad1535ccc99c9c938b5a88ea10c793dd07236d92724e6b16224edb368833ca9cf611a61bf4588d612f6f219ec1d4e63aca925cd625c6b3dcfc478d624f37384f679959a4b5a320bb3f2a22ebae561d68cc9c2b282e6d1e2246214c448dccb2bb79ee5b)
(k 8 5 11 0x8a882a9436a6484a556648c7587b24532db0db9185a9ec4891b0595d5d4e06346b6c970ceb3af9bc48c7594348c9412a5ba3cad6649c892b2389ad2f3f132434708832671554a541acce1d4713ca950e20c256a5359ed2ebf0d203f35a356245458bec58bac18a955896d062320d71544aa4a7246235d67513f54a55b62c4a712782a95861229929431a5c255621c46d5296c11991a643aa944aac487470972c64e53d3b75892c5d27b19ac5884bac4db097589b7632a86d53c3f848753ca9cf68f))
(k 8 5 11 0x23c8283da3416cb346cad629721a19c9761aa406d95a3d8621c675988f0b687086d1cb60cf3946cfc588e221abf17f259fa5cf6a50952a8d602fcfd669523220a6759a65062cc454b346aa43187b59a650e22a618f6a5052c648cc54d6a947841e2a2a632ff07dc664e14a469acb1a89540d654cae1a1126b1068f08f95a0e7b8a84e57e2a6570d8ecfc418831ad1e0bf464d6a53d9e52e2a4991523c93f45586870f2434c31ed4a54a3c4bcd62356220cf230c10cd621b592fd627b9fa5c10f4f1159a919bdbfea2434588fd82cac455622460aff9faccef3b)))))))
(br 87
(br 109
(br 61
(br 70
(k 8 5 13 0x27a8ca9c31942530aa7704996d168c9948a93d5a91f2132f4e480909979398fd048f8a717b7595e4711a1848e22fb709148aa02888889547dad6e25920a47d23456ae47d2f05588924939618ba5e93a28fb0fb24a2319116464921545388c4d6b49099a3875cc45ac6cada8f23a791522e4f63e2665f457091523e9c96397ad6330d05e43482a645dc085d0aa1048b813788695c15602a79192727e1756a48c5df614247c93231198b91b139a7c5c8bc06a2555985d0ba770a18f9157dcfca7a3d3a21a3ed0d4ecbd2717321b6f14153e1b63978fb9395c4e63246697472861953a93a4ca189fdee4613980bac50c6c53cc4c8caea393980cfee71f2dcd48f94f14982cfe960b680a1b4f16149e9658e473121b47a29050ae286455382b94c2e9dd3b2320a53d1786d2dd725)
(k 7 5 12 0x11f499d45f92345d2f11e49d34fa2268925e932dbac3a9f60ea5b86a445990d488894cad48885b1693acc52522afb9a88fa7c444b63ea4e932727e4783bc6c86c648ac8d222844d4aa6520a26a2f3aad426ab517afd32632220f30d246444bf4c88b451354996cea0eb0d4e888a656ae1))
(br 70
(br 146
(k 7 5 12 0x3dc67a1b4f10da7e242892ab08cf2470da7cc4a58cf08fa0c369f1b0be3a875144ee19e771d48e15f8fcd4cb0511114e679670da7897a1af7246cf58445d2386d3e6222f0129f0da3d1447a322cd19cf9131e42834f869de62828a7a264a9de8e18c8b08b288a941622451565b96cea22d4e226774e93b13d9faac8bd2d26eb)
(br 140
(k 6 5 10 0x25f1528e44ad451c868556ea469122e4e602eb9aa2a0993a891c5d2f51e1a5f0e6895ad8c23663273012a8a75aa2ab3)
(br 152
(k 6 5 9 0x22a454958482ae7e91cd60b610aa46d097590d1968a55d4949e0b392ba4360a18c4fc5e732ce6a33cae9138692489a2e39d8ca7ace8a434b3275d62750d13a6f105599dd2299)
(br 158
(k 7 5 10 0x19f3f26447a7f3982c8c9caa31b28e29d6629f73678afb3e5e38429dd68f0a78dcbca59c34791c348d9452e8b34ca724fc1dcceeb374b346e2248c6791233d3f2493f8896c1be3624e7eb382c7ca3a0a20b611265d2be91c441952a51758732132712624cce4bd430ca24ceb3f2ddbd126e8414de3bd7c9fc8d6713)
(k 8 5 13 0x9f97e47111358bc542ba2a551394d51d27e4ee73059182896735167458b85bd05398dc040ce2dce419dd64e4b307391a767f3527e759471d69ace4b626567458083294f4f0b5a09491d75d29216b39aea8a5ba795455c6e220eeb316a2d676950b0ceebb4528222532809152771b13a0b6b33e8e73fb0cd4a793f59d260b1f16a8a9471bb730e622a73a391d9d8a71cd4797d868a23a88b749f87351e464565f61a0905454b32128a8a1c8e0a89a4c4c4c869174993e9398b88fcec8b8998fcd447caf3975827533351332fc288f93948cd41dca72ad142465747cee15c8f31bac504e6cf05d3790523e8bcd4eeb3a7855cb65acbc498e197d1448d1b88d042e93216c9d04546ec64947cd4758a2c7ebe3ec5b22eeb47ce5130d)))))
(br 73
(k 7 5 9 0x454494fb4d07d5fc5c414ba20a5d59c7c3a90d0ba24d5c27ceb458fb843a8491742e9d512a926a12f2acd48f91552e5eeb3e844cbc6523e4f91597bac47e6a4fa44eb1921212a3ec159e246321147d22227e0a27e63570fb9a9529109cda52a1d49a92b052e96d1327)
(br 58
(k 7 5 13 0x43427d192a93b3503b98d9e13f230b73ee22b4c54b62a46375a544f8759e4775589526ab539865a7cb68923a18dd68f12a2556e2a444e4e8fa7ca71119394ecf1522a51f678dc5496e8a1356e88bcd512995a85b27e5153f989478dd4c44e7e9f115afcbdd68b0a91271ef3129915564450d10d23f115b9151611b424926323e8ca2c4ea665e2a48fb2c899dc3292715cf729a2d3e91)
(k 8 5 11 0x5144566a8903ba64c69108ca65160b38ca6512b511e19e4496cee2a477598b7224b539a742d8eb2445496d5608eb7265161128b1d63788f5f88f891659bd12ab0cb44a7cf22244496c45d12b53992716e33cc64522a67837d048aac4c6912262b892c4d17458b731bac454339564e0bb0d445c202ed1e632722b1f5b96cee9513526aa4d5c82949496234f0cf82cf48a88fc45224c98e4e17422448d1eeba0889489358a95c448e69f5484c94f2513213e4cd2cab3525f1521a4bc264aa9f9aa46327d)))))
(br 89
(br 74
(k 7 5 9 0x4716c6524626aeb8f8630899f8befd2ea7c9f9b227e5b3294b3acce9308f90d8d9566a25dfa3ac5b2a449a360e7d153839120ae554684d3acce18444bf43e8a927dd6931d624caa2247ea0e932da34ba23438516b511644bf5326f)
(k 8 5 16 0x1f4489ec4fcfa224f645c4e9133f2ea329f07e9ed3a07d7e9944647b4e88ebf4fb252ea4c27d2e8ba32990ee27e3e2233d222156a3231fb153d8770ef0d037d2d327b2790d2468e88ba4eba652d4988ee3d8a94353a20f4b27e46696eb2627b49c94ba8d122244993d89191b75a643ad3e514f620c5b86a44fa13f494c49fc6c4883dd251213f1331b3d93f354e89d24c9f29ea991b4fcd427d1220c9f9fd24fb1f7e833c93a5c941de1a4341ec772b9273f92c4c25c809bd963d826aa19bc7b5a95486a44379261dd472b96e961dc49cec4ed267b9fc8c3293117c416587b292fd9d81ca927b8a8b79328b0b6a38577ecee7f1f08a928a3c342e9472dc7e6b1b46c141751a2a48d3b919237391132491348953253e9130ee3ec8c4bb2e92f7))
(br 139
(br 74
(k 7 5 10 0xfd1b2b116f1b1fa58a741f62a19c33a75b2932462d4fd44886a12892788f0ceb51128fa4afd8a88920e175124548aac2262a41d314891d23ab7478893f5328b0893788906111914ee224495527e915223f451d1b318a81bd7326313a3adc2266fb1a651613e5890c58a75061bc91a97151239f93544d25a599526eb)
(k 8 5 12 0xa3aaca39334b13a13a7b2de26eb1d618ab13da440bf4b11da5975268d85f1fa43098c4c44e4617d076b2ea4dd61e48d1b27ea2444db489a442462699558eb23a9312646449b86967928a127273e891629194353ab125e24e4e1272f23a2764b3f7e8a6a8a7d0ca8918450a8aa6a969162c4cf69f09f0f2b7418eb11e44893d143ac95231311ebf5588d11a911225d0897e92f759e526a929ab58dd2a8dd41e4a0a744bee5e0b7a285543532435227510d48b143753220f45c8a366216b4d374a29ec88954093a6becf72f0ca3a893077229ec244ea3dd1d1b252082ae0f3f29a4441ee8f4d448916ec9c24e0e24e9128aeba6cc446893284315274d7d91f2f27214d2628f0724ad9126913dd2cf28b))
(br 134
(br 69
(k 8 5 11 0x1d6489e4929257bb3c11b0592cfc8292a4449acf45ba244696e489e411e839ea568e15747265ef1b0b59f882a34548f751d1a7592844b24a88913cd1ca3a5444b141ec75192993ba3663131054693e33d4120e919e8f78c895244112919ecfd6e222750ab9cb143e9634682d5573f62c1444c4cf611a44c14226c67ba264f1074f6c6954cc7c4b92a2260f2774ba368a2556a27d2247849a340ee492258a235c34511a0de3ca4ca685547c66c962a32911121130127ad4f611a9107746b25332f)
(br 74
(k 8 5 13 0x25a34678f263033cfdf6930b72784b8834493cba282c52dc4996e6908f9568224cde8d9c94f2377115ba7c8c41e46699291323e41e235b0a93a9748fadc9e81d51a4fc7c3ec8e0ecb0fb1760e3e8b72f84f9751293ab96c4191f27d8a19e33c6917cf41cd8b070ce8946ad447d6e09f37c1cc62241756eb1419072243a8892baa5569116e4551a23e6f23e91cf4c62264d6375b0be37808645a99bc1988d2d9dcba1dd334727e227252e9331f558678b60b65d44b1416d1a4fc9ec7c469753f354182ae559fa248ac1d26eb)
(br 84
(k 6 5 11 0x5443acae208bb3f8987b8eb3ba34c51d63dd227592a6aab13e3e8ea27c8d2d89f4ea0c7b90724a226825b22292bacf21114fa24ba93)
(br 79
(k 8 5 12 0x4946282b96e999f93f92c4c62a264e470cfc3ed8c465225d16a99559631f5192c6418fb3d6582ecf5194d5d71f1268faa22258a3accb29627aeb9f8cb31cd424e96c5828c55889127acb20f5127b193cc8c92a32122937d87d29719384448b548b14f6464c50768d26a7d52c3853a0ee3b0cf3ba6b014696d972f0f711275c7c70955b1a655626a5ac7d060eae102d96b2f8c98acf0999e89d18c9e9d632275c22249162c7cf71b)
(k 8 5 11 0x2247d2d9ef45113adbac15556970ab0709ec92c93aa640f73f2c5c25b8b775a745b9230f21f5634725e26632f7658c94649f923a588d880ce63e5b58b14f69107b2e882975019c849202419290520a9d26a1b844c14fa5d05bc147555c4482865c152e49ab8cb2ac8f99f3f24633d9633cc93ddec918449e68e4cd2c3a92f25e589ed2e490f78f90520a7923e679191154626246cb0892e9552e5ba282c56f1b3744bc977bb2c8991305ba3cfc1d53b1b8f83e96c2693f91a274b2b9ed2248c47caeab09d9fa460b6ab8d8ae2744ec8d9f0509d3d9310f73f2b815e4aab5bc4dd68d)))))
(br 84
(k 8 5 13 0x14d41c1d4baa6c4c24dd60eaeb91d14a0aaab190704aa5d56aac4e4e0774a895b0c4e47112262fe0208b5d1122ea225b19e2ad1247eb2fd4ac741fa791fa9523e4ac8d56145839e46c9fa95498838898991391aac468fd3c92a9347883a547e8899dc4d6f1512620c2dd698d8ab919dca3891a0c1c8a94783a474b4a9151270797839a342de8e4f1265d13a20d3e15d567705596ce625d3f0789833a269512a755fc940ea894987313a8323e5060220d3a770fd8e8fd46d157d8fd8fa244952f48925758934e8abc5452e4649174a094f93a97252dc1d2a5047e83b9fa9533c7d7f35)
(k 8 5 12 0x24c24dd69fc1c4c8732b9270905b8fbf484875c960e24e935b8770fd8aa0c48c862a98d960b77ec56c63f4b71c27eb2d3a41c83c9449d1f83a2a7ea0c7da124fe0e0759fc1e3ecb11284849c947598e0e5d2da548a94b0fd98c565e54c4ec2456663159382db3c930999e8ab36467a0e4b3f12663919278d93f13dacc6c1265f3a8993d867bf4fa45434cf48219f1b13dacb2cca24d136312e48cb641925154838da763f05))))))
(br 69
(br 159
(br 79
(br 108
(k 7 5 11 0x11b26b152671143bec8bcc43dd5213a16cea873dd052cc949795289142468b723e52c86313c92521d530711d7f88d82cf48ea2a9e87141dee4447129a1b64a88b84529262971d525113ebf4f212657d11c2bf60b2b)
(br 136
(k 7 5 9 0x1fb2b9ea1b051572513d9984489e9e526fd95a5c368913d88386b75a34e2256cf0cf36cf66525615c7b6d9b54231483c3462a84868ca95a64628653163e36c6da859e7b34ad4679159983896e4a244f71223eb6d1218a3de2a3183a56a9)
(k 8 5 13 0x1126b11a7918a45d073f53a105050f297469c4828eb3283acca9d6d8f27b08d898c5388fd1a4a0a0a8d1ed2f491058d915678c21ed2624adb2b26dcd4ca2d443cd67a4c5358387ec144bcc445ea298c547e9524047ea02575ac742443890132ad50e475b735b9814cfafd1862362aa922620b2b15e2ab5a4a8484a1a496265850d0b61ac95995fa4ad0d41c8ec051a872668093184b6c7088935915475251272b328759ad1b134e87ea1c369fb131fa0a687127132c9f420253678f221b3d44cd68d4bb2c65a2e32e022ae560e3418391505b62c34ae95286c74997b8833ac23afd9ba262616e2a513016d85b21d0705ad65330d0b586c767a07149d144ac713ebf40e25b488874adfa9d13a18a6950883cd4a14c843d650738ad60b1f)))
(br 84
(k 8 5 14 0x2569705abde0e21a8ea548ebde56ab12e21d4a1fa0ae95889b32b0ea469dd5625c4b9a44bb6441c1c20c97979dd864f095bdcea254754988924af712b6c9ad86ff1358a8db88a021ccf79281fa8d3592a973b8db25cfb4483ea1d4b1f64ba5656cf07b8916d92e3bb3d261d5861b25123e1dc897b9b675558fd0978888e365ee22a97349f42199e1e86952e5630e0eb506ca3f1d41d5675439c47ea1251e4a5666614ac3226494fda5a3533099c1cb6699d835c944aa4a0aeab899dc2dc1c9b90d55a26224950726e0eaaba3c4db214b0112257c9189c944ce926c92570c1c9b8d9a1a25fe0f2892967767adc1dd2a36c34a94348ee955b86cc743e8f23b95d568f)
(br 74
(k 8 5 12 0x3f4d907746820a8d5ac9e56970e11fefd4e83ed9e7b0c69947838592234fd679ec7e9c2874bb2c24c34a1db24456a2231d4c888b642b9fe5b3d88fa6414a49c4cce4cc7433cca24c8e144a52d9edfa1066932c16cae7b25d1ab3222225fa12b7ec7c894b805e59629127b0ae369320bf07224a0886b16b32b3d9344acda24f072baaccac893d88f0a21451a7b2dc456a23422cf44454146cac8f11f0daa0cadc21dd2b225fa7b6caac5599e167112b8658da475fa47c89b2e6e650ee0ea358396d3ab7)
(br 109
(k 5 5 8 0x889358faac47a84104e243884b3c8723d9647c84b2d6e9d2922f89126438a263eb5)
(br 134
(k 7 5 14 0x12507746c14998b68f926ab0873e843a667d0f6a57088725e3ca4ccf46a5c47e0a30c3b843cd5512fb2c438879a8f7390ee71028a1cf64e52275dd438a762c71f9ac151a30c104db1321dc232d370ee46d1f8296d6e9d11d65883c153d8f98a47c2f91135d7c17d9688d4420888cac2acaf1f8282f1b44b9a44451f829c50f0726a09135a659606b8e8ab2fd455f88cf51ab5)
(br 89
(k 8 5 13 0x46aac8a8cb8ebfc5b935a399e274274f6fd19e24cbe4e4f68d9594926a9d0ab38ad63f050d247c24d3a717092b1dc2f9c51af723e13a1ed4ad909d38ad5c21324dcf65589d2bc7dfa157475b8b51fa3dc7c1a51f4e95d1a47c3db3ca39b20f6b58fcd413a7b15627532578f85b2959efd0d94eadc4d44c95e76888970977ed943d94938ad63e8d8289913a5594a44532e12ba8889d38a35ee4f038a4c27add3a20c2dd3a5ad945a9a416e9d328575ac753208a2dcd29d041a74b52b867ad4d2990d236a96ba47c8fcac5b826a64ee26657130a61dd321dd6f05067ad5333d469ac3e91a41c3eb8432a34da4749ea35fa19438a6e45447626fd4b9f45b8e13da95b22844726a264da264d2e104d3284c9ae56839c43587b1c63e23e6b6589734a356a87)
(k 6 5 8 0x7ba1d84b51b23cd2c24e4a1fb25225b25ac4c4ea3a41c24a796c93e96234499124c52523f1d52b648e91d9ba7626b7)))))))
(br 143
(br 123
(k 7 5 10 0x16aa527c34246322c2b5528bedb15f54e1a5051d20eb0d4e56ab12b7092b26f1b54acc20e8cc352e10e244be8d59b2c5a86d2d51a2ad430c5ae905456929f23a2462aa9958dd24e2869dad6bb156d8a0b74a0a77151411525ad260f3318b390798398b45869c450e3283895828aec15b651483a449ec661a99)
(br 141
(k 8 5 12 0x9f13f3d1478c8634f84d59a1c5862a9513e9888d1322da7e7a2cd3b12e142b559cf50e2acb711a5a6a6b34abf428e8db49532dca74482d8facf4553f0505aa5e5e16a97454a0a542558b3d888a3d743e8510994aacc75a7eab3d7e91511167cf41bc33a5d9f4182cac4c53a4ed255484566a80a4454e6a9ead60a27c9dd549dd749ed4e22db105278cf3ad2e0db35a989c9329720a2e7699ad4c4c84fb6d053886d5b95355449354bc4d6a6a3d665614f472775513b156a999d6adb1b633cdba98cf36d474eeab598c8ab1567b13e59835a9c88aacce33c59c6532b523270855c6488b84ce41495a32b54ca5e7b0d)
(k 8 5 13 0x11941c33d2e8ca0e9f13e3654355c5c4c5560fa38aa52f2b22a2de2e16f178388718acb26454a76569512e33c832653e41c8a92e14543a5e0f0d65cbc6e899439113f443a665627c2acce256b54ca5e1b3d1561129d6584485b0dd3ab71199b85bb5a7cd6db1074a96920ea11129ed8e0a11d8ac453d055cc5fa4c85ad04a09319ad4d3f0595835ad4dd16a9ec15b72713e58e024349f08d8690db199e7a3f51721a18b0d3dcf4f231421ac53393365055ce58a7e9ec809972f046cae22314445573386cf52a3f47ec5c18b3da2c36261526b24e44ebe12255a189bd0cf650d0d38a9cafa864c84d1f48ca34e2ab25e99a7db6eb)))
(br 151
(br 101
(k 6 5 12 0x4882753d6793cc582c9c4551e43ccc8492524b6382bac4548aa349a8cb197590909746c5462bdd4b4acac4c6123dd258aa265ab6c264510931328f8ca75ee115469194cad446a0e8ca76670d)
(k 8 5 13 0x10d10d52867d2c21c67d14ea7161aa42a62a455332661c6f6a906b5a95545667198684392523cc599867464c50d6a95a91928aa68c538aa4ef0d61cec3f4868ca24e656d9ec425b628333868db43676cf4e87d86b2db3c224cf3acd61e58a33d3a71548eb13aa921cb38a93c9ef2b1192d83cc56670d4ba4c23b4b13e21ce3157b84a9f42d5375359ea98d825e2af79d893237730b549e36a78b8770c298a7c469222367b5aa9db630c988fb67c6c4ea5c9523642662db08736c4c9f682b3e364164f739a84ce3284b3ceb095999093de56970a7899179a8c324e7b1ee6d2b224ecf539c632b5a4a8420a9f7594b54454c7424c529f53f197b91522aa13ac950ffa68ebaaa3a8aaa63645419f558da2a46cfb8caa46793a46915999d64b9150ffaac653d43875c6d2582a7e6a1313c945454fa92a7e2ed9))
(br 123
(k 8 5 13 0x28698a6eff01b6ab0906d38c566212a32cdb159282871132c50e23711564fd264e44667195a925046d22cf9b849c46671954b6c52e2610738ced8625d9632c8d8cb9b8a39dc4cb2e677f479250895a84de82b588c6c4744bc4426632cb5a8a514765c653a1266f0b54b94d53336791b4cc5aa665b26e2229199a4d3f0d12ea089dc563a4dd491c2950b8a9ad98c8a51c63a2464aa97f89911d4dd3221d42b314754e3224c9bc34e215d50d96b346a7446566d916a98847ad632293154aa5c8ca4a4548e8e2a15a93b489715349b8e31d297076caa59e1a48d2a41c4a95aa0a41692a11c2466622248ead43cc1d0538b653f2b)
(br 147
(k 8 5 12 0x991075b8a52543c9c656a92563c8994a889c456f1713a4655224d3155b6c8a9322d5560ee2565755a555216aab075aacf6349315084f2acef65142474ab3ba562e8f196958212cb4bcf452c5cf214a49d7c4bb2c65d04538b59b9497ec44509450f33149c5e260f7110fa1e51acb0eb9e8a0a72eb12e93659150fd49a5e225920e24c6b2343f4b209f6fbda7597358294932c2a627111311529332e9a2d4dd06b5a89199bae23191055acf5b69f1960aa469154eb2e0a41d5212e7916a26aeb65a2305142a91962d454a760e2d43787b4b9142a96b3788a56564f454a630903aaa42a522b58cc45b6cf)
(br 153
(k 8 5 12 0x99478974fc346cbfc838ff41ce25341074fd262a718b89dd344958a715493723c6292f0d9e9e441d9632d17b7852d53072224460e41c9bd2c83a6f1154cac25e6f0d6790707598a0f174ac8e8a3c1e2e95d2d3d7fa1c266564ae6e19cb78b8af95717222265972b16f07062c465618b1122b07b7d64868b783cf51e20e47c5c294755491f490fb8ab644960e5262eb77f87fc9492c1c32e0e8e846c1e2a23c5aa82c588cac2834788843aa447a760e10765ad67b0d67a54455197d8fb32c50aa51e111b0c7416a9f88c6e6e2346b11d5ba3e2edb)
(k 8 5 14 0x8685068a89127192328f9b93150432c88c241ed2b154bb3c4367224c9cdbd96264a7479090f29dc359f379584552a4561b310959c8a112a9965cac95a3c9f839130d659a3495a4c142a79ba3c2935f95a7e2eeb0973693d22b2b88882cd48acad4246455987154d5b236c4a8ab6dcd6fe4ec9e89ea5e770d09786899414fb509053edb33504aaa52e3edb32b678c32226cadc869b77f0c52a56a4ad4e256c514a80952a7508a5263356ca7c09e35adc9e87b8cad61a18a25552b50a54398a255530d0992a56adb88854a7c82825552b588cac848b582cd5422a4829c413d46a1c957e861acc9f82cd5b2cf9b9472dc50877a3b6c6c8868a59ba576f43a7e2e0fda5867c952b3511a9296f19e0b6695bd9426a35673b2321ee7a416a654a2e112ab2824696f4f96c3599f8f95b65ff1b)))))))
(br 75
(br 84
(br 149
(k 7 5 12 0x11524a5ad448888faadee5fccc67c9c444234b2d955a3c44c8a49d864986b24d4a7120e848cf2fc67c9e4a22230d43335a97449d1b4cd86558a54989327e4faac3e97f351116182a9e475cbd26a5388bf0d2b52e8b45264e236ab4792746d3e7f85362b6113e4489f5293b8ad249d93ba4c967e13f3f14d8dc665e27443b0d7efd1660bb3f47c46dfa235490a2672825d2d9dcb3a24506ce27f4192b655695)
(br 159
(k 8 5 12 0x4740e4d26b11223ebf35a7c4496aa288943acc4551d899152228905d44c36364351124f157db0c23c174fa4a924ee093c1c5264f1388a3e4944844c5444c7c4564f136caac20efb97838cccfd8a84525e9a9751a41c7e9dc438ee27e0e7152a4c4ed157b86c9ac4fa7493898692347d0a22acf2a505155a542348f1863fd564f12624dfe5d89861cec61aadee2ad2b613b89509f0f29397bec44d1aab8385b13e6b0fb3e821cb73b4eb0d7f25)
(k 7 5 11 0x11f23ef71125585a92e7609383c944793e2252b230bf11a79a2c7dd616a2a2b58ccdc978b567cec2268210f192367692c7e3641c0832dced86464249f69f49cbc19e9dc6d8647ca69dd5629526f70873ad0661afe670d2322760e0a14f987198d8ab1b28f33c83d652a224838934e90793bec4e84e975264242829d929753eeb26e2744ea1e3227e3f1b9789f30c8fbad7f35)))
(br 89
(br 159
(k 8 5 12 0x2373d0849950e44ad416d3e9520e30cd91564f85aa7cb71f829c44e86d142b52221accb328cb83a550e454f706d9da55123dc5596c8722a12689c546d439074ad5c4a89f21c1ad3e1ad0e6d9291313e958ab64fae11110fb1b4f89922432d3e0ba7749a745246b55859498831ad3e7d8987d30c47cfa13a3ec7e361b29d156359f6569f828449141431b4ac866192b8e9f50e0fa2263aab0d63e850c041ae567d2ea7d2afd0770778f9fa7d23f012491b096292fd8fc4c2dc16761252e96c2d83896e3f05196f74e9112362da02775887faac8707117e2265e143268a226cb255fa0ee9f489f42f9254c961069b1a66764751365c04d60bef707eaba9a89a493b84166b7f3f4fa5d05b488490ca5b89884a44fd829c5268d)
(k 8 5 11 0xfd227190d24ea2495893899134ea342ea7c4e67a4f6329a9412c4ce12a58c553b1f0a2aae46123559b5fe514839c489b2c88846c468ae122b198f892a2a255459c9158cc7e1a3fca485ad24d94fa3f1995bdc7ea6a43622464a17b8992345383f67b6f95a85fe2b3410bb3d0993dc9da1d6b1928e0d650d4dfb2b2564ad0e5a52516a991692e9330d05b28450a653e16c892651afd9e8fd2b627d432b11a2753e5b82cd63f1b))
(br 79
(br 154
(k 8 5 13 0x9321acb16a3f4fa434ab5112b5f94227a8d17f2b499970924a0ba93958bf365f61fa9521a9290d406ab2f65a742569332e121555520efb9783d907495969d197094a91f16965cf424e561f59709202838b196cbe41e4a126aad9d2595a760b2727a32e0a4f4bfa88829745f895aab05938fc80a4e256d65515195a3efd4e849cac2fcee1272b2e82ea4cc72f84bac2fe4a6c822afc0e65f22a3e43482c7cd9929752621a5d2fc498bf8aa84d97d93d4149ec94256b2d9558bf3643f63e6c86ca0a9d2dc94829c2219f647438afc950bf8abecb6a13d90d3f42661a8d2624961a21a718e85f49480a1a7d13a8a93d86a34d72f20e7090713d2dc051a8490123ae11fb594ea1c868a13f6b24340930d35d7cfa9565cfc559052d87d2833d9287b0ff43a0a4ad648a9867d105aa8c608e8723f052d87d61b3d431b)
(br 134
(k 7 5 11 0x8a5d13d2eccd2b0993b90144aac0d63ccf63eeb06b2569ecccf24bd1313a3c8d64ae27252567ecb19644449bdcee1d71132c9d1d638a4e27512921972fa681e4ef1b2728d9ed4a1334187b2648d16cd7115ac64514aa4c51d1331fb48b4b2c2aa666627b332829ec7e36e1)
(br 126
(k 7 5 10 0x593da84cb1116585ac467a30d7f3302f8d27925f1b30882aad124e53b1f13225f51644f65f91117557e5f1f759ac34855528791ac14d4a14eba690fa8edc48a4742a88ad453a692c8792268287988dc48ea9a13a4334849e7f0588964ca93)
(k 8 5 13 0x1cd3322b5122a82bac75996951d65a87d2359644482ad435884a23130a635923053e954f651488c1447e0b3d11388c941e5265a8cb20b314e83dad4c646e14b24249ba27111628983dce3558aa234d3695f2bf1316aababf15126295631115f9295f2bf15a6e0e9247c9d2ac3b83f32841e223bd4caa7b0772d8f64e4ca46b2d2b27183a68b5a88b54967232e662aceb4cc5a91175c6c65888ccd26425d6651d65362a4ccab2349b9ed6a31ae8cb4442fd6a1ff2f446aa32e4b3912588997370eb6c8889ed9e7bd34da534444f71ee553e91b251093d91ab514d8a8eb5287b5a91a3dcb54cceb2ae0e9319))))
(k 8 5 13 0x2248a913709f446d33a3abe44535035b849f1309ef74167e20a5f4963e8d092915c22575f26636aac46d511934992c547bc151ab113349897a4c9a9ee1ee0acf3889944d33708829ec75a4c2d9258985b7b9d624cf799b2d1a9d1562ac558e2f72d8ab4ae6611e1ac13b472796e7f131264fe22f7a892b23e678a3bdcb12dc6c58a222653a10695bdce333276eb8c82dcfc3d89999afdc2a5048cf72d91f9999677089678929dc36a2557354689dad33f23e1131129258c967e6d17e2ae221119faacba2753d65ccdc202ea8636cf0b5828cb23e47d11a083997562ab2228f91f6584ec159e7b2ac9c9c9b255d3315f938f71f2ae21217c3f9f96ebf110f21cc2c96cced955833b3cb3912ab65a3447c7b0f227277045399e4d61e5128d55bf65695))))
(br 84
(br 123
(br 146
(k 7 5 12 0x2ccab11e6909d5988d618a5cfd5677095438873882992b50aad1e430979ae9227cab1666d956678f8c39dda452d1b232db4f84fa0c83a1c1c53e1ad0e771069dcfd861ff3f47c0c336cfc9e23c5710e753883ac1c4793f11a69dd5636cff4ac7f93e6b49ccc4449f3b907498930c39da96770a651c4ac44755090749aae7e95a44a5812677899ac12b4b3b89f2664cc9e7788aae7e1573f07337c1e56d9)
(br 73
(k 7 5 10 0x13709f89a7623d071231f55cfc112529265e9991f23d564dd339dc342924926648c463e123338cb6c8f90d6790d0cf99c752a27ca5a66535b2670de1d55623f3338c754a2941bd4a5252a14d1a672462b2b)
(k 8 5 13 0x2ccd9236445b29f14a20cd94f8a50ee6c9d55689156364a729aab3aa446c8d22ad4a1b29f30c52a56ab3aa768703b855d5d4d88a951214ec32ad2222b1f2364fdb65291f28656b326623ea522250cfe3a1d682ab09186a7ec34390c43922157110d30d629cc3a94b9f84695b219ac2d47388b6d3e22250a1d6636c089a4c463f3f0730e6779fc9c293238f8aed25079f83a9de1b331238ca3a46444c7448e3349ba8d94369b2b559749d94b9f97e222db30d4e11f41a9495895a7f236784563741256a18fa1d6647d270bf0e31f12a7786ccc93a0e21e1a12388a342462a21ceb411119997f1d8fcfc244a4a54ea254ee2471923f1d50846c65b32b5599c5fa7614b11868a1445b62328692b3313f8a98aa127e44e4e4fc8c93c14a4f869de671111995b65568f)))
(br 117
(br 73
(k 8 5 12 0x1334ac50656cf1fa4664e27f175064a0b6a5388b2d0443657732ea7c316561d4ba0753bd0451493d04ee5d8f91512b539a49f839c5d11a2a3449cb0c967e18a5864b3fbfd051e5041d4a5282a2a26466149141e4b3f0a51d4b650452d44aa0b749478bb2b4fc4c1d5198f9330ea1d4bb2b8489f09f9284ae4b3f47a3622db089234de4ac776796e4349393b83c552b47a5436cea0379596d4a464d928aa09b28d0b68aa951e1d4ba4648cc043a83ccad1962c259f2f)
(k 8 5 12 0x25e1dd66a511348a82ab0d9398db3a8a28f4a50eb414483597f330d917f1127cfc8fcbc4363e4fcbf20eb517e349f6234110d1b7258f9b33541a7c1b2a09251b2912b9bc4a8954951f469dd561dc3b95c9d12f4464a6b2263183ac242d8eb1b364e61f52524a6c904d69103a96e220ea7755a253e5d13e9d9b236c9f89f6dc9e2213f2526adb488495420d72588b6c1de7e111929cd3f1346892a4e5708d2d9dd2ab707d4f8939332795d5636e76174c52571520e1b7371b689cfd3b8dc954227c836c91b09599c1c99c5c0dc539e64a8bb6c5f853a35b72b0ab44a4649e0e2fc4ac8e1a14abf9584188d559542fce6cf12ad90db4f97e6b92cfe228f))
(br 141
(k 8 5 11 0xa750844a1d1a2326b29a8952850622894aadc236222ab1f8c889418cf044d06231f53b6c4ac7e9e54e4fc9fa5f3314b29e44bee7e52d1195b3d0ec3050ab6434a8888956c90e839f92b2569512343cfd9e2328312b43d044a895a550e698facc6e8ff3a8acd3c2ce9f41256254ee2351f3f8894f08d12222b41469ae7f1324a468b3a0a55b222a4ad23411196da363eab14e24b178a8ab6e8b709f92b167e14e2ac5bb6e9e6f05d234da9fab8770ab95c544fe6ecf27e9513e27d5616f3f44c4c4793e27d199993767b6e2225f1924afd1357d94f92c5c27d572b6c846a2437a7c1d46da356e1dc38c553e8324a3f66a3742356e89a0aae3e73)
(k 7 5 11 0xd923233d1293126405074f80d683a4a7c44a4e7e5b0d94f93f6188927d26fb0ba4554e225872b13e5092608d44c451f14195a3e6f07735a3e9f8988fc1c9fa0e5d4aaac47cde2342b9bca12562267f1f55867c452b0cf47cd7194f89f464cf11167a2526db))))
(br 78
(br 117
(br 79
(k 8 5 13 0x32c65d348692b65ccc7ea9a47c84d762e45c80d746ca562661b5199c6420a5d469335b849e268fb6c82cacb2455051748aade1b410451325b8ca6daa8196b78695736e5e8b9c4abbf62a24edb3f45662acb13241e7e5bc360a1172eadc1a656fd4acc48694b4c62e1ed239f91322612b3f83c34236464bd232d893c17032b658369e49516f056c91749e3f2511a5b907929fa15195bf4b702db6c7e11b2306e5b209c4939734352b91a325dab82dd5491c95b220a7b24a7e8fd8290c24e0a8d22a22b053f48683212212332e893adc95bf52a4bc3f50d95a475719eb7c9e0a5b65836c5f996554c90d389d427f016d8715fc963f35)
(k 7 5 10 0x89a367e67a4cbf19649adc52c2d9752623e8ba4dfa20e0f3658ba4d6e9512b8485063e8d8693b23e835f8990e27b2124951aa1538a15bb6c434fa16cee11b17418d901e8ba5b46a4c8483f64b1b13246cae0a4ad3cde282712365894389a3489bf63eb3))
(br 123
(k 8 5 12 0x2949323ecb0931dc494ef432da341f52635b842e82ec7cca495ba14d2adc492915176bb19384b6276a5a4ce14a8a52ba9313e2865b3baba0ee5293e6d38c643653e224ee16d26e104551daea4c2b9dcb68d59cacae83bc951a23ea70898fa7e4e49c24ccb93cc61209370d344ed2620d6a0eb312c93b369c4469612776936c962adb14e4f8b30cb928de774989f2cc0b6714f96627c2654b1d536569323e11e753bb2e330d)
(k 8 5 11 0x91c644bdf6d90712c9252c5056c9058fcac4960e6c9073646c9558fcae0b350aa4dccf498691319597417d1f3db8445db20b7074ac4197cba23e5b1a4f6554fa543d8389ee565b820b573d9972b49b6c4a88faddb63f4950c37e8b12dcee1236c9acf73f1fa4a8b71ee7ecf162162833b8e112afd3d8fd8283bade822dc95b6c4c96f059ac7d6610547b6c416e2988fd8b91712543bf492c166a4144ae62fd4ab64a79139b94e1b26f2025b115378b7404b6db10198a2a834fc7ce71b)))
(br 90
(br 123
(k 8 5 12 0x8a9bc3788724aac62c342329911b2fa3432e3e8d91b23ea511b498ccdca58aba4c8d0648c55c7c233519bc342ae3e52e473f282348475331915667659190cb33c75432b43acc0a52db3e462644c91a5f8f8cf23aa148ca591d50caca091a4fd15465432f86150c7d0e0898c92b659bc888837089599d1a4752710e8d3ac7d5620c872344461a9111a134891418da363e6753b6c4dd221b6873491921c47cadb24ac8891ee10634c8994192b47937285231921862a1c6da0c465068d1b241a3c9f9196d88fb6d0d528a1478444eb0d4888891183a563b469c4b69f)
(br 117
(k 8 5 13 0x88a129aa66560f6995fa3c4f51a88889c7cd98baac8c83398c714c84a95c2fa3419d1a2454105b2fa36231f55871071418f60f6678fa240e31f55a44a29358d81ee3e6706f3593c6988a354edb26aa086706f95a3e8d53828697171fa11adb8cc6c196373f2762254131a8a23446c34469fb358d9353f43297e7f1f41acc8c89cc664636e4e20c419ec4a91a7334899a0c9993d8da44244479ae56fd2460fd2ea56563a88f12b9fd7c23e7b1935a342463257c7b2922ba5657272d92b12b8dcf4a71152573d8dc9c95a668492f1224bd06db8dc654224e8f23493cfc4a91b114643daa224f119fc1db226a4ca347e8bf3f66a7b1279c8489ecfd9e92b97a821b6753f66b1b27a5f8bf8081ad2b6dc464e20d2b45d357ecfe3e9f)
(k 8 5 13 0x1b3170a78992b1ed430922a29ed911f8385f9fcad5645c8b85750c253e9508d3692a0cf3f6584accf3f8f86b5653edb2463167a0be7b11b159588d10e234eb1f1221d41d4c68906fa993d3aa363ea76d850ab64329c1326b3d8959ad0f3f086a1e3248c7e9ee7ecf12b3d80f73f88cf5c24e4225321152250cf410e9986cee320b73d2d220cabbad4e6a386831f5982da3e5f11a17d2a24419d1a758fb6c4fe6649d8a45d4e414a74551956501ab8fd19e99cfc4ac9c6290d6784acae2a33cfd257271c2998fb67cfc775927e4ac5e22232fb08d2562b2b257176c85b14fa0c542d85b264ea4153550cfd018fa7ce71b)))
(br 117
(br 79
(k 8 5 13 0x1131e4414e25b262b722b190ab89939465053cc9c4c62a47c93cc52a4bca5ce64b1709944eae27b053c8a5c948a86db3ae34d11a25505a7dd441482d4f0e5ccb71b939258c888d35870a75094d2dc6dfb2b0933c84f4f247e0f572d832cde9522e99d7d6e29b158cc3444488adc8f82dabf3d88844c44bafd4a895a7257e7a8d07724e7a49cfd3edc4498d61dc41f0a5f3e9642cd6e12b9ec45fa951238891b5bc360a52d170b31cc86a4e96b715632e96fd92cfc9f97120e91d06120e65ba36ca2e65b1413ac95b24bc2192627b2386cfc2d8378b72f3592b096589ebf4869b621cfc11238dad3f2d85b7ec6e3f35)
(k 7 5 12 0x1ed0d5896e16e7ec5d5695127828a09c42fa351911aa11179fa4c232672d88c97d1a2253538c7d562321c42ca34d60ea711fc44a10e24683a99c8a935381cd1aa109512b3386a33115bb6c264b10832b9dc328ee1f43e8fd41994778b8fd10d469de565f9f895157412c43b85d278b129c778da363eb3))
(k 6 5 9 0x5c42cc5c157173ca549583d975fa1fa7d0679edfa955989894b1fa958a88d1d47e9053ad666a1de2e9f39c6c08d2cc1519232b312555a5656f7)))))))))
(br 101
(br 74
(br 131
(br 145
(k 8 5 13 0xb5031a1d9eb3095a34318b3aba1dfe0ce50d5c5088359a359ebb24e10eb38f8e110c70acd1b37839e66c508699c9d3e970ee2cc77678830b67711ab3378d90de911326785b3651a44d8b2d4f8a3c6d2707d558f21e42d9dc93573644f85b9a994868bb17667c6e6a10ccf93a44c6af15e4148da4e47ceaafa0b2d4f83653f1b1055da4d0e0f641a5d9227c4f9ec3a87d4fa0c1d4e12e84f9764e934e89f06a25ab19caec4f89f2d833d7c7b0328ed1acf2be935dd2c435116785d09f67a745b9a89d70ccc506a2435c20c68d2dc6d667f1262ee7293849e5a9f2d89727c25a82a7e4e2bdc28308d3ca4ec647c544cb5f2963fc2bd7d76b105dc96a2578ff2673b29e4cd444b8933f8df5f96a3447caf09a7fa591f99b8566c7)
(br 73
(k 8 5 11 0x21c6f0f7599fc708e18a87eb3d6633c4add73b2769fa1cfed908b2565899dfe4ad351fa2768abf4ceb3679154ac3f62a8893b11b314449dc96be14123ccc7e91588ced06b33faec495398283f9d8d90dd9e3ad6e22dc20f267c341952b5885739ccf438ff39c4f9eeaf251339591f5b44ad0f25329065d3f83db9c4ed76831259dcfc8a8e78f93f3514b23f4982cadfa9d2764153e0de731c221a7ec625a7e9bc8f832c94889fa6faf9fc1bd164948ad5cfe1fa6f95bfd66c7)
(br 89
(k 8 5 15 0x3ea7c7f832a1d1b67aec67abc3691b1358d9fe6d438730e6871d66f5a84ecae6d638418de2d4e6cf5791b2372b23e9f86f96d7cbb4b82768fb1caeff09a46cde2773323e8aad4aecf45a341a91b5582ae36972beae27c4ca7e8b11b4f9474ee3e97368113478da7c4ae36cf6c8831328b63837aac446b29f13acf99b840ae45bfc5d8978fb9d1a0cf5308d91b9ddd63e97558911050df538fa5caf4f83d91b2505537abc4550e22a8d45ccc9daa615e45a34831b67bf44887b06f25b338fb9437bad16b72561be2614b1fb86d63d83795189bac41c6cc62bd1b20c7ea224454212e7d92b842be265063705a9837c945dc4c70c6dfe2d7332a68aa441ecb69d5b91509fb5c44282472d49fa9c6c1ec3d99cd937cad9e1928d0deb1086a0c5a8ed1acf09799a363e42ba351631a1c4885d4eadc9ea22379ee767f)
(br 137
(k 7 5 11 0x1cc7f2640f6c518a6f275929703fd7cc60e157cff2d9fd3a46d3310d2e9f0de1bd2eab0af21d322bd56494af1c22b927829fd3ee50a3a1cb72e8b74c93f2ec445570912218a979988b10e9784cbc4696e2bd33319e8ff25c27d4725e7a21d41b3b14b792899aa3850af4f8af55c95faf9)
(k 8 5 11 0xfee1070a74feb709d5ba2c5a837d1d2eab0eb12549cfe9f2ad224583ab3ceb2363659e75c3447d3f635798c4c8e14b8bb0c55dd647097733438c518a99cbc7f13343a5dce2749a81fe83534bdf67cabd9e16d4bcac6f33c2d63647e5616ac533d9353559cc9a9fa2dc5ba1e2233c7ea234919233d3b0d938e77587f9fc21e76e52821ce7f1764eabe770d8d9271faeb0c6739cb1b0cf938d97088772857bf5f22c58f3bb18e139c5b9ce7e9bc2ec4ed05ce7f116274f2275767cb3c0ba7082edacea7f4e83eb852e3858e9f9984e61b1b1f2a119e4f8d9708fd7c8b10753ea7d8f6307f4bb2433c7b8683a9fd094fa76a683)))))
(br 137
(br 149
(k 8 5 14 0xb51264ed2358a5e23b6116a99495febb176970eb126ff4588f0e641562870b62d4ce92bfd76113332ed2f5f058932ab0a4c45d6e74782aa4451e0a46a5d3f271764b912a085ad06ba13e09fafcbe133d0f74bcb43ae7a1d69786976ea244a8aec4cd564151b4cc434fa5e4a2444f873be557332ec1bd56b588b144bcff4cc3fd26d945b844e8bb07b4e8f92cd76ff49833ad48e95f4b9bd5616c0bb5fa3a4475a4e3ac462ae6649c86974fbf43d9c2176a115f6dacd1a2a27b1d6d921c2773748d765bcf71edb2b30ca504289ff519283da3b377ea752639cb305996cff20b2792a741ec88bad2648d66d924a3fe5a1257f95f91a1c88ceea2bb588fd0bb5f1d47e882a4e4a544fd3c87e9ec351743a9273f4f61a86cb69d1662cc5d82a5d3e0e614323a8aec9187b5dad5327f)
(br 158
(br 126
(k 5 5 7 0x1eca5a224ce771f3fc2aea67fcfc4f9315d88faad2e2443798c2468e9f13f8faad5ef9)
(br 124
(k 7 5 11 0xaab10dea8a5c55e962aabc10e619f8494f92f14199c45125d80d725abaac11a49aba7d5e24d16c50889bebe19ceb0de910ee12347a59555eb70b0d7e7e16e4c9448d3588d4b88b13e9736892aa29f2769306fa8a65ca24ab1292b31222455e6315e469273b0de9ba64aa7f)
(k 8 5 13 0x1ec872bc48d5e4ba7c5da464ed2e24e9f2dd23759744f8b7488914b84b8d9708831f1632f3d8b52464648c8d2ddd7111ce5da4649c4fd1abb3d83f91ab53ba6427e3a2ee4627ec23848487b25d09629c3752e897928bb156891767b1762ecff234cb949391649d6a24e09155ade128957b6c379764b4969bd2e1cc2a9326f578933fd161fe57cfe8607b37dd4f716affa883dc7c49b6488a0a977089f5b8ff4243968652ebf050f64351b752862bd4312ee19d96e5d1fe6d9ca28e553dca8bfc5f2526648e7e5b89748ca9a7737a889fb65c236c9996b4113e91afc44feb3)))
(br 68
(k 8 5 11 0x5042c565889ca0feb7384a59f2fd8e8b74bc84c9c8d91b97a4f11a084cdc2db0fd8ebe6e7550fd579b64245bc444cd6e0b59bc6e0adb11524be682234236be9dbf44eadce596d846d8a196a93d5d5e0a2a5c744595ef97e88d90c425b69912ea5bf6e64b53f0fe14d0c4e824557093e55eb71fee10b59d82aeaeaf7cbf6c33112f5052e167051672d578974b42dd239688b25e2a49ba825ebb0516e72cb49685891a7f15e979de864b56e49b08ab1c2b3133ae8f22343fa4edb5ad04559ee222a62af5396945111564ecab57be5fb49)
(k 8 5 17 0x93cb43da2adb1337ebe44ed15499c22cc3fa468aabc8da67096d8931157f9fa2a2933faec4fa5df21155b9c34108b1cc6c93a1551a4f9fc5dbe43fd0e1b6873f93e6d0c63685798ede36cce5baf87cd4c5b8f7471fb3ba58af544e1918a0a7d2f2509d2c48da196e13f5f3fd3b7ecb67f6116e49c55c6e96293410b7a4cbe1249c72c746dcb43852e75c6c5d95e4bcbc57a4e24f491f34184dd4ba2dc3d9f3551d72d11a3f9b657cc53224c16e7e432c49786d589d67cd5427d2e36d6b498889f7e84cc24828da145264c9fce1236939234449984b6c48c266af311624f96cfe26297abd6e0dea5cc5337ebe70a24c9f3848d82be5eb784b6c5447f5d8a0aa28d12f22adc9fa76fd5788d156fd4bbe6c277))))
(br 149
(br 127
(k 7 5 10 0x24cb3166c709ccd5b23647fa58790671e51b3912d4987f3dd2d8f2316a0b69f1627f638f931c24d8ec58fc247b8fd5d8f713f19d6a48c3dd0eb336aec57d26161969b566c7468b33dc59aeca8a4a7e8fd3dd3a930874992327f5f59b1cff1d1ce0eeb55589fa98871fa6f1fd671b)
(k 8 5 13 0x2ac499fc828fd23499be5564149fbf56697057492db493a8cfc9786c8c7e847d56fd9f86786799d56b527e67aecc71b12e4345da644b97705111588575a9766311ab3738e71fa739fc978fd1ce7f4ec7d2606cc44fe54e0a9314782acca885d2daa639d5f09ab9cff534898d3e08db9d1e4353e63082c953a8fa4d9e21a84a7cbb2d44b89f19e4f9de1a25c4999c4bcb49c9e60a8d25a4992d4b8b124e12122b186b144fcf6222264f7514f873ac44fd316ca7c4b60a849094fc86b9d62bb3190d21b7321ac547c6cd7cc922a0cb099c91522b2550cdc0a30d92a75267f91baca1882d0d8a0df4331a761cc11a5b3facdb627e7f4bc3e61a4ee2a4564f3718e3f9bd264bcb31323c92e37c34275260ff4759c559e24c4bb3c5ac54a996a19f532a8b546c9c1bc439981dcce635ab1556f7))
(br 145
(k 8 5 12 0x33c96863c555f19e3dabe7f386931106d8af1fd8f6d8899427cfe504a7cb4386662868363d2622892663152e27c6dd845da651f8491b0838da5ca089d2c67ebb12e25c8899d6b3d86b9c26612274a794b9e93b25829250ea7f08f9dc543a89998c24264ee27d2d92c158e2c22bd33310f64b95e162244489d53e5b3fc44579254f85dac4af9dc55f20b6469329f44467d5c4d64f0515188cf61aeb1316c93159855d1a870b3d5e4a7f0b110c92c56aef95d87f07f20b255dac422a829fcca98870d5cb61c31fb1acc36892dc48726492cd4fe4c50562a7d8eff)
(br 141
(k 8 5 11 0x425d6912bc7eccc9b90522a7520aeb4e8a3bad5e1d705384708fba39ce5b4ba0ca094198897828ab7b8ab7db941de62504a0933314491108f41858abaafa1c55eedb04328a2a4b99e1cc4e92e837389f33c41b9dd62ac1cd56970e6234decf0735589933d76444834bb9c4b8af679335b8318824f26a914fbae7b0d21a26486c16a60ba7f13e4ecfe915b8b10319fc438633fad5b68d7b843ad49e8b67f262bb0fd41a7a116871fc22ece8998cfdfeb3)
(br 143
(k 8 5 15 0x1094ec9ac5428297ccd2ee714243a2a1b47f942b3589f2f722a8491552dfaeb046a4f334b89dacdfe1fe43acc1fd5e4ba35277b88d52d0907f4f92ef97589dacce70f9558ff21c8d59bdc9a891599114253eeb20d3c939334b93b18e930125627f1236da09052771515e2cd6b11a4b6c9398aab7b8f931dfe3f44be931125f0975899a5c9d92713f88905a0d0db63145556b114552d55bdc5987bacd8eff1fa1fb498892f84bae9e44499a5c456967ebfc8a8db4ed627c8b12ad8af72224be12ebb0a24a18639d87f31d26284a1abc5a91116b05a1acdb643499c9c4b850666977cb15561fc4466697738f931dfe22d3f12e4993e2bd3367bf40c6f997c246789f9ca2233c67ce51120c35d73d)
(k 7 5 11 0x82b1d111ce2756e4449913b054f851d63399ec3431e2214fa1c962a2d61a10d67c458a11a2648d9ec3446a5e18a873b85598ec51664b9fe4b1199855c543e9264bc919ec344e9564dca99cd5edb93bdc6393b7e93d31e3a31c59cee4aff25e3f47e8eb4ce5f11a48c70c77ec542dea68e8f79784f9b733b68db1ef2fb9c44ca18e4f87f12eab938c77ec541534fb1e5a1d6660af58cfd3315edb97c4512fb)))))))
(br 109
(br 90
(k 8 5 11 0x13304cce71f55c6c869fc4c91f4188acc5162650e44495a2299236958b32663f433f8a10633f8634cabc48aae4e2ac10eb310ecf88a8416733436222be5e998c90d167110cf38a7498891888b31665186a6495a664cc833395e20e3eab46bdc31c5588957a342be467f8888d14d57a74468af44aae2a043d0cfe9912222d1a48c25f0d3dd3532af1224d51aab8cbec2cc8d5591923e47e4eab3987b13c918f64151a1a542b33f9410f689285160fe232e5448899792350c84c64415097287786c9cf6990593b91f1bc671574944a355f13)
(br 78
(br 123
(k 6 5 8 0x8943459859c94fe08d3face3e20a7f8492b256352572525e95a342cd1a11a6712b8f9fd26718ad0c0fe735783fb3d2727)
(k 8 5 12 0x2dd131f0898fc242dd124ae1a82c9c4891f84a0b1b2464bc478aa9769e7f99a1a2da38d0ca69435787f9188f1556791f474fc1c42c56e53a39fe6761127aa84ccfe5138a262afb0774993f2cc11a6da894770a3c8f88d544e14799e361dc709093694348c5427cb68910913e5b44c9c3b8479dc23df7618a89f2651333212234929142dc8608a9f3683853e6d3d996c21c25b44cfd1603bc94ea0f644c7e0a8d0a69ed6e4551a91579312248e83d86d38d865a6506a2263e09f84a2472a2a25a5d32d867eaf262224b673c6c144da4ac773a83861a24cc39dcc51d7285b147a1bee2b330993684cc248ad248293331448415ce9f95c9c2cd5e4cebe82836845d1ea33f23705b095f24f0595c94ff13))
(br 87
(k 8 5 12 0x49c465335309167d0c2848692f88a64e61227923c16d3e219fe46fb0fe0fe4dcca7b4c82ae7eb716d122dc44cbc44a7c535421dca172879869ec8abe523130990264f73d89a442262643486c45221129f20a88995325593826a7c98d22b1099938165621325927ca7237d9153e418e7f4327a44c9e274d2ccfe7d05b13f6781d53e939fcb65391867cdc67a4f6339867a2a630454468a23f31828b124e4504797b1ec6730929fcb22641960a489fe3eb37b92f22b2722a4045e49cae585150e63cc942ae8a5758d1c1d4b3ae8f91f4919967a19c3d84539d144f96d131f0c648cf627d121ec510a13d93d0a1b0cfdf275143052d865246156be9114505599fe268d)
(k 7 5 13 0x5ba842f96eab08cb9e7e4bd270999793326650cc67e8fa1ae739c6c4c93e07d90ce2a11f29193d3da7cea7f21a2ac7ca643e556758cbdc22a6524c4c633270f9292892026d8c844bedc2266a3c6636414224eb312134d93c4d3e1318c87f386269f1f5428b1199284489bc54aa8d498464aa8d122454372333f32822a7536a348cc9d061068f2673f06f29a44889018c9e42d9067f91a7df6c7))))
(br 99
(br 79
(k 8 5 12 0x4344066a4ce332f1324360a1e4a6d466649519a9c9c257099aa4e8c8550ca635890d21a4664a632a2939d4f21fc4d4ca7d0ca4acf225679498fe8d82c8c88919938358cc46515536aa53046c667e3c8c55892e6616333a990d08fa6c541f491b186d4b50ec591bec3963e4f64a224758888fcd42a8794d48b2507f498c637b15625c48b08b4689747cf32b82892d6c8ca0c495839a8790e23cc151a22ca49e4ea9327e3ccac3850638858a0e7e234e13ccce5e2bc41ac41276bb183eb0a7f82837b15270911b4449bd8b635898c494fa1a52f0e5939f444a5e127635c64a8d319391264c55796849d5e4e8d8282dcb55127a446be4369a4f448d7c1fc7f4d72a0b273a9e647071621e48e94c7b07d3d94d475126f958574ca194c68708d968659ac148c96218c8d43a449fa5a58858e3e4b67a63439b45364a8c9e646ff)
(br 73
(k 8 5 13 0x47d2d83a5c0fe8fa470782a348f843505afcdd1f3f91540505939253e5ee0eb3ccec5984d65ab347e467f03cd44fe0fe551e5c26f838790ca26a5d08330c95667f7f8a595458cc63c9bc4cc59d14fe2967f82c7c1e4de20a1f5512aaccff3b0de1bce60ab2524f053ccbc47e228691906b33c366a435118a9110ff2726f230f32f82bac44a0a24a3fc1c92c54899dbdc2286b928154df1949492c5492a2a1e49aa4a67229467652515708790f21e6964d65a0a34b95a2a1e63e490bb338f32582bfd1a05d3fc349dc7c4166e468a698c9b9bd222026312b9c94997c14f3230893c8b9cbc7e4fc91d34fe0eb31cbc338fa25f2525f233cc14df0713b4893d3c8670591e4cf638f884a32792e96341c35a0f3f92bfd8ab1)
(k 8 5 12 0x8fbac4ed1a28f3b0f34d628790fe4dc8ad1dd66337c8c972c622ce258927106b1758929257ca3444ad4245073b09741bed0e2bc57bac5796a198bb3d9354249aabdd7051223688f1fc11931bae6eaf468fb4144b5f6465d65521a41e0a277053ec59c1caa7d37ac496a1e4610943c8c4683da1d1d48d6a831f68b26a2c4439bcda1b48b0da550550553d9b5624adef254151a1168d21245c7505256f75aacdfe99)))
(br 114
(br 123
(k 7 5 11 0x4fc23663b1a67190fe244c6244ea2449f899917078f91fa19fd3a244939f422d22244e29d97a4c1253e9fe262326f0de43a256a09ea188b1d6327108b8c91522622e8f19b088aa4a6529f272c9fd3ac310757841ea6afa584ca444b9b44c84cad4c71d0c34896a18d1e23c7757d1e3211eaf0b54b512257133ea5d8aab)
(br 137
(br 79
(k 8 5 13 0xe26d0791ad1f36b844987b2187184a3ec508f91fb09c4da51e321ac8fd1d8b1b105a383f848a3cf63f2711f246434883ba4489125a3a3e7d2a8892a6910ee9d8c87d0ea92810c6b3d9d69a9125a8962abc4e832b1522112c51a891236633853225ea39478da44a3849be65e83ccc4c89938a743a88927666e1131263073892d25a263072a88a91a6b16ba019a5cda12f478c94762c6c0ccc327cceee8b11598aa62a33725a5b9195328e3281f64ac3348f9474ba430ba0e3514953a5b0861954247c96c8cb6af9f93d4dcc511da984952f3d0a6c9cde8ee18d8a6b9c24a0b4714d2d9314f60b091479ec7e4e24439d3b1d20e224861f586489250e22e871174cb610ca406324ddc3774ed1e667f)
(br 76
(k 8 5 11 0x73a3cab156256246134d47c9c4993f13b5a9c4978dee143850b849f8de4249f1947aec4988f236358dc2d44656a7b5d93c3da0f2797a2c5588e93d869ee7e9692f20e6d10997c6c438ee2ad1e2ec9da1cab27cfe322574d28e359ec932aa1272f9ec251f93a5c8493d91851d6b4d558f9274318b337c8ca3aae32af23a5d8914ae3223a9d498872563188cad46f3590c83a561c4599faee4648c4ad09a6a677d0f999a4c2134d93a5dce7f)
(k 8 5 12 0x41eae7d07f4ba848f91f91a7421e7e4646f09e8707f43a256a25c4bcbc22cf6349c28f04b262e1b78592624f15fa69151ae8e8b93845c5486a4ab316771998a3d841ed2f0d0b3a6c267e7f4eb0c20f3f708970d27925a4b69a6512e12ee137812eb3959a4fe7d03f9e576755088f0e29110e2e895944739dc3b9764e23aaf9873b999fd3a9313b11f2748849e8e8f0d627cfd2e0fa8f29662a24a384f8ca455eab)))
(br 131
(k 8 5 13 0x4ea4c4caec4893e1cc5d8c7234cabc739234f89149a5c266465d89f09f51e46af2ec2bcbb91857aac9f12e71939f68a12eab1164ea7cb627255c9d6a48c8dadc2764e930e78da7cff051c22ecc61bc999fc37cbd160fc3b9fd3a13c7f11b488fe9d5b846cc6730de9755848cb61969a9107f8d92791a5c93851d1f31d4e3616f4d1263eb86668b4f9e42455639ce62cc9f12627cf3334589323e49cec49cac386822cd3e4ecb31c3058fc6d2e2742d6da3185a97c5acbe32995d8958c73f0979f8979589da849f8dacca793e27c9fcedf64fc9f13f1b7385aa649f9eccc4f89f9886327e3613f1b82c8cfe87)
(k 8 5 12 0x13b2f08321e329921a24c93c345a90d62a1c1766d8ca665e9710e869fc98931499053f92b20b274bc7c10f3f489192dd3a1fc5dc8d324f91910e465332f0fa465333d4b82ae829121c509325d84f90e4c9fd2f3d1194e89d5b89ec64b74ccbe122869913e3fa748f92b1875b93a5e0b1b12617d3a51c449d53e05ee629fd863227cb75362b3309fccc1b5224bb0e8f1b13e5d8c38dd2d0e08b4fb14b743412e93508914f89f13e22d42e12d849aec49942265f28b13e5aa5ce22dcc309948a6680a7c22d22934e93f2464fd3abb22c2848b8d923091a3b0e7e9743c665efb))))
(br 124
(br 87
(k 8 5 14 0x26a4d65ecf0ea4d59e9f2cc62a228c9150c69927a8c864cd4fa9f35935454c51f49f58c8c0fe7d91875c8c245068b97bec27e9648e6a27c9d89f679ee8a2466348839954154f651ca2d8e46631459a9f448cc627d12c558c1c4887f28a86b1506f713e27d1206f8ca6447922264ee62aac25eeb8c98a9f3a89f1560ff1107f83c953ec508b3191f55bf4fa2ac2dd33472c22c27da38919e83bac6a3230ae1dd772f27a27e5e4c5ee25e41a89d44f848e8b478886305daba7c92c509f3f8bb16f4713e13e7d3794758cf419d423f4fb0713b7e85bd5cf7af9de8a18c5d8b727cfe5d21ab19f8a0a7c8cacc4f9562647f5b8558c9de972509dc664a7ec551b13)
(br 75
(k 8 5 12 0x455070e73eca621e0f2f2121950e1eec324c44cca8710743813d325510f1589a7ea27f045a4b0743827ca7150a227c4fcfd0e8b89bf43ed9e4fceb2661ceb375c7d2f35892ccc59c8c5583fccc45acccb0706522e7e39bed0e0a64c437a46be992ac154de4f994464d63391f1329f4589311f35aae7f251562329f19c4fa2d0f15898679258faadee8d0fd89909678f71eecf3689588ca248d99bdc47c38ccd0e11e6b47e2623e7113ca9889a6cadee6d55843c1d2312397bec494fa97a3f1325e4bcfd2b2fb39d0e2247d2ac558ab24d131f89ccd3ec5)
(k 8 5 11 0xcf06f88c8c4254225a550558cc45094f88acd42d93d458a5cfd1b1935cbc5a66a43488c551ab11321259ea7dfa4fc994551a13f21a4c13ca6a2d3f8ca7ceb1327e11589d767614341bdc9a88c93137a45ee93226c5063968419b41aa5a3398d6219c7589848a4c4662a4ed4392b3dee8d50820dee6307bcae1a21c439fe0e2ccf725e8b8992d2274b08b37d8c3dcca870f704932a1d9e1fe8b37ace4a0b121e32fb12d368b12ce32ff16222c459950f079aa3532bb)))
(br 89
(br 123
(k 8 5 12 0x10e155262360ca6921e26c34b9f449888a1c95a656a08322dfe9923e8aa4d3a0d258a84a48a496c92b0d629d22624a654ad3a933fd0c4c99e24a7f07145915494fe69619250ee45492d24feff4988892b8e91422d3a0ce83508a7ccc474c33f29e1fc45c4e7e9743b0c958da8688720c2b90e8b0d26d7fa6448a567faa2ab5ac644c6268891344461a3f195a8a3c6488d0e2a0ef5f1ac458eebb25c2675b5891da58ab33f326d11f88a8630d1f89dc64a4648cc7c33e4aa08b588ccc51c2754192d7d862d5562ac7d177257fc4e9230cab0933fac44952f1f868ab24a2ad435abfc2d6a24942ae8f152b305a5b3e568d)
(br 137
(br 90
(k 7 5 11 0xff113491222849d6188ecfcaca4556fd1fe22c979f84e8874bcfe92245561167b4ac3fc7bb1a575d4cc64489054347b4e9fca586b2c923176ff12ec312eabae8bb24699176ff0c67f95844dbcaf246959651f2769d2ac649573da48c32ac579bc958ee1bc7f88d7e1a8d)
(br 78
(k 8 5 10 0x1765a58bfc4ee3227cdafd236848931c29f7ecac8ca5a95849d0c34c664621a58893388a5d25fa3f9d91d1ff5d2964edfb2b09f95c35c3150fd448969dc710c327e5afd3e9318683fd2c27e36e118646dfe5c53efd95c143fd264f89f0eeff1fe1ed3e6d0f63fcd64ecef498c91f3ac8b5b8739cc579ec4c88da5cff8296277469192dca496e195265d2c48c8f62dc7fb0c32a4c7e5250d58d345b91912f2bb8883d2d33a4a1b3b0c38d95f0fd57e0f492570da5c14ff25)
(k 8 5 12 0x10e25a6f04ca1ccaff5d9331334fc341269f13f1583cfd2ee11d64595e2ac55c74c30d61dcb238a7d2e23a61a5c25d873f3fc1c52e9f958bb1564fd86154714fa5c44abe92fd12e58869292278d243619154945daa32b0864384395a5c2c4760ee972cd241dd2f0d498868baaf09e13cd6256a4859a08e186b0c86974f9fc739328a89f9ac1984c9dcd65920a1acc32a86b0d6872c9fc2a849c14439fede1270512586ccebe6f276414659e8fd27682d25131f4b8a0c144b60b2b12d0f73f9194921a20b6f2bcdc928651fcfc929579690d9fc8d267f091246958de6d4c882d8499ae8551f470a2a82a8692ff5d84c9ec9190dafa2a2e8772b90d4c83f87f1ed04fd82a7d5e8d)))
(br 130
(k 8 5 13 0x145098a727b4e87b27ccf9ad2e46af0a4a4caf1261f49d0fe1dd3a8d67cac3f8a2abc1f5267f9ac8e0e4547e84ed26732b1355ac8dfebb26a9685ba6b4f928971fc4b52e4ea7e56eb13e4e82ae3f537e8970973fa349d13ab7868fd13e7f1faaf19ebb0c34b8974f9543f93b7e87ea7c50b3d5e33d7651c7f1763fcecaa8d0fe4ec4fd4d257ea74b39124c8cf5d88f99e76b59a83fa748385783fabd1a4ecd68e9f75841e4a9d1424c850a2c7f9e8871fe3eb51fa4e8993f4bb1427f5acadff1b)
(k 8 5 15 0x9acfc435194caec99c7c534a6d1d3e234236769327e3eeb06d9abfc4b4ca48d3b3f89a8cacf5d88b1fa2771f46c6d9a83f89b4728246cee2a1fa36cd48d8fd9586d9a9967a9706d4caecfa4fc4fcbb8d9168d25622d1b9abf4509fc33942084cd59ebb0e29fa2d334b5a91f0fd8fcad2312d7e9358388d5067b3310d4c886a369621acf83aedce13550809f19a1cde7e8b091095cd5166d3291942436cac235164ad1b36cd56abb7fa1c24a8324aa124e0e02763f499fe6a21a5f11f2a9fd1546bad2239c246933fc1c92a2a05d2aa4cfeff23608a85d9195527073f87f58c41e932d09143cfc4b64a07f2acd6324962b3b0559686d2325592cac1326d37c6dfe8d5d8b706a86b8424cb7a6c552b20e1224ed07197faec4f89f9184d5c27f7fc6c0fe9dc644fc6c8083fa4e771f9a85bd1c24cff3b8abad3ab1))))
(br 79
(br 154
(br 117
(k 8 5 12 0x8b11b7ea1acf12347ebe7d2125361a20d1f13f86c8d5e751225793a25d1a18c4e88b2751b19809191f48cc6e1225c359269109e579d41d47220d329d25a4b84c899b5c653b0115313333b5c1c16cca2455e4ad1b3e9194ec24bb2f123af9321fc1fb26ce20c47ebe6357849cfe65065544fe830f641a653ab111646d5e2752f0e74e89d13b0da9c9d261074ec9ca3a5e19c6d0623420cfe2cecf11b4f31abc3fa5c678cf389671074f3f88d22acf47a764705)
(k 8 5 13 0x232c30a63ed0792ccc83aa63fc70d4e3645470a57079989991ac47391522492b0d238dc1441905468873a858c6df6d909f9b5f61fb0727ec34384488783c6e0a106224593a90521d1b1b2662328d9f90efb6ca2c9f8404d25668a2750624a6d224176b29d61ccc99bf50e54c566a71b8288091f83ccc918ab8d9232833343cf458e37057389fccc3f8a88e5378db0c49a1a51e324344c9764e0d630d9f198d82eb3c438ba9d27f4599cbdf697122468493a84e9127ed4d0652cb124e2c636639183fd4d2f25a4fcd62449958c8df6af))
(br 134
(br 117
(k 7 5 10 0x44c0711fc4c4f6e21ae9a799393d8ca44589133891520cb8915a6a443b913829138fa5e4e7d08a4ae2a20d2b464ea4ad621d4990b649892d349921c9c8a8799288b1251f9ee4f2b899310a59ec2f313a6cae632782a749292b47ccf1d67a23cab893a5cac4c84995e75a8857d44de7789907227410de1269da5cae0a8d)
(k 8 5 13 0xeb2322ab124610cda29b151ee571309cc1d9e23e713dc149588a94cda41c92858c94db53419196190722ab1416471b1620fa790f28aac60e24a8d14d70c5627332a614b1d4f34527b0591820cf233e0b530f23ec8e36246b112383c6df6d912630d05838e116c8d89824cf33307d3c87982c6c1f4913c92f8cbedb28b0c511b05ac9053e83fc149cd1ca38fe7d418a2c9c31a4e799183f9e5192321f563237d94d0794886f628ab3e85b154b73b9ee26af1334c91b12f3eccd0e4151b1569283fa8b2782c8c3865f333c9191871b132384f2246332f7d90508724f05b4c6c9398b237383c92222e3e8d0de1fd45829f44153a21c8da358a08792a2a46d444fcf614d2e94cff273ecac3f92707fa6c6c8accdc21e4930f2499bd1a24f0511b829321fc87254e9de2697))
(br 117
(k 7 5 11 0x52e4b4757c0eb713cabe8d24b271234e94b293238cc242768e4986d15fa3c4cc6fd09393923089879228889e48b2cd4dfa9322603c916a6fd49a352e0b74b26323262b88a6cc492dc627270664c5495c68e22ca4c94e749bf53b05)
(k 8 5 13 0x24c7507090f477e94b2971383c54246499e60e1fe93c1d622367e90c83a67491ce919b6272520e67915224c38dc14a9a36415fed918641c8dbf60a1a4368cc619051ec3f68f15198fd1faa6cb47ec14829fb159b994494da8d1379696e261c315093a59f4751870511230c8982bfdb28b2228288fa4aab1272f11162a7a91829c6c3f4bf3361a1c1dc1dd261fdfa8fd4e4f0583891a1c931330915f414b254e13271864fd27219561867f4395f82bf443a123f43fa1e2a14143932939fc3fa3afd9284c4b32782a744be2a24d15648448fe1fcb2877e88daa6afbf60a8d0929fcba46c468df335581f64a293117e964a0a5f094387b29a5925f1b82b162697))))
(br 69
(k 8 5 11 0x35c4c1344d60e5f43b0c1c5ee3ed0e47cd6cf0e14687d1f68d6787583a9de26b748abc1dc44cf6c957913122b74691303fd462620f354665e871f620e7343846945eecf5aa644993f1272f0e64989a97d862357707438cf4bc1872b93dacbb0a6b3d2633cf633e36eb82841e4b3f256848cf04597a449ca0a7f4989293d0961c9c25f33679154983a9c48ad2d87197b89311e46adc4b87b132b784cbc3f92608da8c943fa7f4d618e197cae269d)
(br 78
(k 8 5 11 0x973ac257054bb9c75adc679ee4ec9d92ee78d893c15d61eecf1624bb9ea6831054b882a7e7f9d884a5c12f273fcedee08f93c15d69302e88741cfd6224c1c632bb25e5e7581d612cf2be20c84b3cea937bccc1fd2623ce139c8a8ce454793fadcda20a0af92d2d1ab711ee77592b2344cce73fa4d2e2dc7392e8f2bc2d8b784cbcf7131358290558895c14f24ccaf09321e6acf5d84fdc223497939ec3f8f61fd2e938992519e4fc97cd4eb691278990eb573824e7e93c4c93c15d723)
(k 8 5 11 0x7b9143f9f43f9c22724546aec359ee0cf8dc166aab0469cc2127f89891c4dd644dee8f5aa642c4679e4f7125a5c4d1a1f4629d6536267b08d98c753aea61bc8d89add22236758469ee2611b1311aeb919d4758e611a7b8988d20aeb91ad532af08f1261be26e13e91311b82cd51a3142ec82bae46266268d578465eec306b649ec39cfe122f71278993ce20fe6b0fef736a64578c333e361052d935ee1326f35a356a97))))))))))
(br 91
(br 117
(br 89
(br 63
(k 8 5 12 0x2a496883ac67641cdb1b7154962e4b41040ee5a2b329643bc360a4453b22f1554a3424d0f46c41ccb179a9375362a4b53b24b0f07786887a364b176d8fd1199bc5427f4b8bc96261264f9c44f93546bf49a92d4d4ca11b172831b869744f8ca4351a11b3741d0f2dc960a9d08d0e2929a6761b4469ba7720e5b96892c44db5492d2be8ba4a87c4c52513056ca94a786524a18d3e91838549bc5498d4205d7e85192994a9499070b26f0da43cb32505b28a462295)
(k 8 5 12 0x10f13f43ccb050e73783bcec1bc9f9de3687c14b644c32a2e82cb42592522b2d8b88dcfe0a7739a346d87ec5c6cc6ef236517af889a2e1760a431dc8b86f8d9ad3e414738ef3587a2410f899dc1ce2e6f468a5055c451b1b0731ae6b0f2761de2e446124f4358e70f8d9bd12a908d3884fe2657099a26e723646e0a5b4fa74e60ca2262da7c73a4b0f19c148da1edb22e43d17455b616c9da265724e0a8d3ba4425446c148a237058384492a1dd1aab8993b13b8aa5488a0b1722e8893341db3133788d24a495b3132764994a49435ced1b0527a4992588a561e8b))
(br 73
(br 74
(k 7 5 9 0x22b2f0fef922a92c343c8fd2c7078a8b9ce458cec899f65ce6e92e2ccb171358b91345c8988bc4e4a7fb088b91789bf4bb93587c94ee24b0d0f61ecbe0be3fa85f71783a7488887cf64a4449aa1a88c9c3b8791dcd725ab92f0f29d2c2a4a241fe66979092ac1e2aa9)
(br 84
(k 7 5 10 0x5043583f45cf241c8bc4cab2511928a263cc5493a5e12f3cd8e221dca09fa6b9a9191118b9e455c4e2a0be3b8778989dc1cf25521e22b659791324ea5c65118b91933e766b92a34496820ab3d1252aa129124a4967b4197897a825d22a93a5f11313253c9271e484a4f11027df74b8c887cd67b252129a87721f3da09358acbcd675)
(k 8 5 12 0x910a587b89c951a45ca5c549da97053ca74578af274a62762a424f211a3c84953a65b29fe2626487a744e8a73c9ec4c525122579267e44c57c1e8a8d8292724e6b22e5061e27e9d22eaf24f0f9dc1487a7a43e4a2be231386a2c15e35a2d1a132494ba23d15899dd3af913544915494426628c892a4696245f72f24b1322a12d48d2e4e26a246972729713869631173f22686ab34b8bc151a4944967f131075887cd2e272710793893c1e1b0503c92589d2cee20a8d2f87120a793d9098a858c4d554647cc94828b17c8fd4166a1f32c5d3a3ec4e95e49473d2e0b0724a27f079992524b3f8986b05f8288b35a3473859889e64f0d10d0bb19a69199294d14d494869d20a4154d3c88935905b9a2c8e1ac8ca2292c4c839432f7dc5cea9f)))
(br 69
(br 137
(k 8 5 14 0xf34d25e950d2a0a5e7514125f05879176486d837c961a755fa744bcee574a736c3da543d86f489de2f2d0a29bd4193839e3e5e2fcd22fd2f3b89faac1dcf210ca7415289e9151a25e49ee6454a853a347b2ac44cbc55a3c469f67f1327748c444be322ae4a4949d12d4ccdea508d9fa4a5249fa765f058b94744443d3a21f533a882a757f2586b644c92526f09048d74ca25f1144c5c49488a26a624b474f91509944c3d3797b6c51e9a50487d4d4d9291b9bc34ea15c2c94d4961a91628b995c8bb244ca2e1fd17ae9951a245434f436e7e225f24262e3f484a1b15a3cc44fe2f2d13daf9053ec27a6535d7c8b2f084cc48dcf457ec315a3cdd2aaf)
(k 8 5 12 0x6c8628e6bb1915e651b22a4b27921a4346b8dcf436497a4f1154afc86827aa48a3493d41d5e950cf4e8db2fc2fd3a779684969a7510d3aa462246c5fc1c4364a4f43ac945fc366b0f6c9cc879221232f496222131b25f1503ab66321b30f92afe6a2bc51d059bd9452d042fc7796a23276d836eca465f72d095318cf878bf4664f117cd0c17f0d3a8e241c36cdf174e86da749395c6d9564357e531b636c86afca63ec14d255fa7b0d549a67657cfb22abf22edb1258aa5441eca36d3e56480b6c993ba465a4bd4120f151f69ec94a50feb1a347da0e22444c1ec69513e455b641c2dc943e4b6ab4aa46222fc9794a4945493b0d5fc1db333))
(br 57
(br 84
(k 7 5 10 0x630d72f26e496271722433d17999124cc89229172862a43d2f12f36d9f3322f131132846a7f92a746c89796e2236cab21ad99a889b65118a9170b71192a344957e6d9252322dc451a4dc84c5c84a9c97a2e2f97414288c24a6db48893a36e74451275)
(k 8 5 12 0x9f1050ca7f1ce45e6639c3ccccbe1cf35329d53e27cb122b137c90111955b9c9ba2688c543fc142365f0be32a7c9ba65ce5094d1573d46499c3622756da4422f132a88d8285d4cc9fa629992d1e43d1522e3588f8987f5fc942e8cf5f85f8bf47c9626777c884c6c1d5cf0724a8d87517f3593c341fb2daa92f92c5c8d9ce364bf17f0d3a883b64778bccc8c87b839492fcee2645fc35cf134f89aa4ae7077868a49fe4b0f25a26335b9c6c12782d043f97f2d25e1fd7f257394720a1f34d988652fe4a7f509474bc55c5fd1e4a97e042288f2e9334d3bc4c46c86afc4c996aa4066a1f32d8a90d2031b1f31392ccdb69d))
(br 61
(k 7 5 11 0xaf0f26283b142fb222509152a9119e588ab2227d98d220a1738a14aa445093b276dd0c2840f2754fa24a39b68d578235b64f94b4dd2a7f0ab9f8a14f8508ea9f218434f21d5429f3f89f434434ee8d3155f4748873b6c15f473b892a361a751314948a4b4897384a9954249d4315f473b849cde7786c143f89f53832b6c95509b227d5e4b53f05396d2c92e0c9f8a5c955f473bc5d3b13)
(k 8 5 12 0xef1721a4fe364351729f1b3f90c49622a908d12da6a4a7f09fa0a25ce39c416827f23c93c3d2f3b89786f4c9d43b837cc49fa8f253f9414bd129d023cbd120f26f3b8898a93f27e3bd5c414ab3d32a555e45c951d49292a8b8eaaf54c4c494c207f739d53239c3ba2a1fccb134a9090a2890e78d94d9994d899fd522261854277093d0cb67f06f47943119a1c6c88a5e1de8e4669b13739d5226308995db644cf205789a54de45d4312d4a93f2b886a34b09fa156f2950ae15d1b25a3c4cee226570f24452a8909f83393c4ce2468176865b4a9dc1e4ae4fd9e112a5254c636c8bc247911225612630e75292a43998578379564e5722ea687131cce268f549314cc8dcd4839133ca5492a2e11322abdb610c8ba848995cf94a9bd22ab))))))
(br 109
(br 87
(br 137
(k 8 5 13 0x2351911a2769a274ff491221dd3a4a89d21e953290c144ee8a87f9292f27f251dd3a11a7f063218ab43d16774abe40735595c2651665a289ec7c3c95b39a3c32a2e1e13e7519432d348a925328654fc3286f92d04e69d3fb7417486a44ea4dd3111186a451a1149bc153f3070f08a6510d4be1e774e9ec11b4fc044f914a93a89f13e4513f8fa360a25e3c8ab3b9ad2a0f62a455914e68d111a486709980d5e1a44480d5d5275a28a92744ea764cd6c414959f8a910523d063f1b09922aa93a893c14b0c553b4d8786f11954a1a47d5b8883b95c3788dcde7b114aa2c19c533c898c353a7b488991bb1109939a869d0650ef314ed34fe89)
(k 7 5 10 0x1964a1dc3c2d89e88935b3e1f1b0fe1173f11622d327523e4de6a19f1b92a341dce71e61a8f845292530f74f19e7792a761f5322a4444491715b0a5e4664e1379fb3c459fe2e23a3d9d4589fc47e5e33cb14aa442fb9cc743))
(br 78
(br 135
(k 8 5 13 0x4ec556c29ba67132c28691320258626b33b899c4dce1133316152c4cb687722ace3f410e713277869552b22cce744c363f350e71cea4ccce6142e133cf619e86a2a4c9010a7133bced172f141358b1295662249aace02415158995314a45cbb3344e923ed0150829ec393c3444a4e29505a0c4dcf4d022d4a5323623c8b0fd4ac32ce1a4cd352b6a52ce0217353d4a5312252acc8bd243c8435288dd5567013b87323b4f405ce1ba5051d529ac3766a73101528fe27667d568214acf8e8679dd499aace3f3919e414fe2674f2fc82d5c39a2e7b1661ad1599933899de921fc4cac46ea3b3327e3b88720a8b5fc4c828fe404ee2a69eb38f87b07f20ab344cf6652263d88d599ddcf25)
(k 8 5 14 0x1253fc4ca4a72809150730911a913b83aa6f151254be1a4962a697d85fc7c4ccbc7d86d5fc942fcce234279bd2277898a50d7090b38f8bf9291f2928f8e6bf3b875494b3508a523a1de4af973c4c10e318a8476763590cd250bec11e5d50e3a29459d0d1a5249dc04d253543173fccc285f61f67390e661d4869a5860a26b14d739dcbf8991315f89cb44c5433b8694cdf613286c952d125348a3c952d369de26bf4593310d99c5c8289f1647cb9cee0ee6d2247ca0a2867e20a3aa8477a69fd7f1339c9c598b38083facd2d3b8b306f599cd4221c9923f0d20a3fa841ccda379de2647c2867f9f8899fd4a1cc7f44c142827f5287f0fe6744c35cf1b))
(br 84
(br 135
(k 8 5 14 0x117999cc2d915708d62243596d171d4e28322a70a2c4d512474419163983fa5535394bb3d12223c91978759ac642e8751ea26c247c47dce891121b6a619f552465e19e759ac64e31b08333cea4044887f23d4b1973d347c9122262a4544594927f531164744844a46327308b44a2a833a9151168da2a7da2422a7f44acd2b1116610e46e7a8d16616d069512a9ea2cd233c4cca68a87f59a3459a56221ba5710ecf0dd2b9cc3688312ab38d9fd4325)
(k 8 5 11 0x1111a42541fd2af98887134c4c52622348255f31109512b1f7c9a6264bca388ad1e4a97cb43a91297c45f650c928953784ac257e2954d73c4c8f9114691f5360317232254f98887522b2d0b611b197ca2b25a3becff330892344a93d8fa2c7f8993d2873f45c4fd153a8bf1fd2b138491924b332332d23229475388a127c4aafe4a7f7dc9c7384467e959e81b438cce7ee78c8379433d27a0e35544b9e3e2243fa9450c5e031b))
(k 7 5 10 0x4c91f1fd4a7708fce54a6911952892a5e296773334bec4c8264833bceca0c7d4b0f0f93f84fc64a17d87b0f74307745cbe2e2643da8427e6250c9a95536cfe328283bcc61ae78d8b312f868998cb9c7c9661d4e6a11063d9194d4828871ee829559c7e1e91))))
(br 125
(br 87
(k 8 5 13 0x3fa2c1d493a7d12112531ac3d8d69f2a62e0dc3aa7c328373aa2d570755487b091328372d9d53e5d13e225160b25494e2e79978651ec8aa5e0f63ca462e1227b2247993a7d6245c2fa5e4d5facf08b9ae1e7e888c3cfd9ba2424a2ce8d9d96ee3074aa4c1073aa2ea6092d247f3aa7ca98b83aa7c5499e791526b9781e4ca9f589111358bb3c7ec541fa8edc59e6522e2cf357e9394bc790ba88a4452467cbe6afd22a24a18915093916291262f9b187f25ee50f27507f45cecb7074aa0c2c7314f83dd2c92899a2849d149945995ba22223a889168a7523288b14968a69fb4993a969f1453aaa448a62954488ba4c830932ea22a922e8da7c8d897c6c1ad2662d361e8b8687f07b1fe4a8aa3498c64499168885364e8312a8b97a25f313)
(br 69
(k 8 5 13 0x43d130bf9792f09aa3d7f4712a4344e670d107132e187915264a6a72a599b947e9159986ec7458667257085fc950f86aa4898bf9385310e5fb94da14ea97e897be43fe2a4ee0e495f2a90a69e4bf4fb96664bcf946c3fd2f3c83faa52a8306922a67a3467863839d4955484e94a87255f2454951077fa942fcc69f72cccb72d0873c91a10c87529074a86908735a341fe0e957c8cf0d246be41ae5e838792f09586a26371112f0e307869137c883a543c92a551fe6b549190515fc544392a0fea927cf3077284ac1c4ecc41ac593c917166269f08a9f245e627f4eafe4e2545f8894adc48390d3c87ca757e49626224434f94eafc225527929954869136e9f21f34122688c5486c643aa255212af9729ae1e93)
(k 7 5 12 0x1155893e7f10e1b506a120e2c49f99a1e931f23e443cff3b3494221d0722e9524e263278b92702ebe4b2c557e22abf87c5d2a0a68bd2c89ccd3e7f49a7443846c655611a52c6489418ab0d644a0c97a4c29d064548909d67c65271710e5b87845543171122947538c4c44846c1cb69522a3e51b9691b88b0c3aa2621acf26661c563224a75266871f218e829583a4cfea9)))
(br 97
(br 141
(k 8 5 12 0x4c415587a0a8b52a6ab313f0d1078283f8d944c3c364feb12e207b32c95430503fccb193f90782cd5662267f10e8b1121130559a262c49cc160ed939e1a9d11239e1241c9da6e27c672767f41c4e2a0fe6ca0c4651189889cee967952875067b091d87c4c709619d8e129e1f4b928528e73aa7a36473a945d44c4c41cd98a91921f071dc44907929138ab64ea878684ed664487ea7f0f83a1e6aa903f9943f9dd221e5162941c6329d8788ca743da45cee5)
(br 69
(k 8 5 12 0x25a5493c2787554afc498bf54c9c8a8379d49d4385ce1a9d0838a8929c53aa95fccc978e55f8bf152d917e979b2758e91d4bc20e7554afe4aff22a4491a17e6b1c53a23abf23b2f2cc8ca4a4551a22441a4b073aaa459a95b220e52aa6221059c90538c341c4389a6aae521a72a943591238935233154683c8e30704d48ebf6ca24ea224839e54aa99dc3c266898784f1079dd9419e1e899f93f2330f1255fc3436cb48787123a476ca651ae7e4549fa1df286a4c4961e24a7e8898789e659f92586b653a1a4358e32503fa1e6b41e4a8a87741c3bc550e8d0a5cfdb2444de4690d18cd20d34b3ca9441e6649907708791076cafd1249c710ee27e87cbe774d17f25869d55313)
(k 7 5 12 0x10d4ee2a4ed4a4ece74e9ac7c952ff0e7364a69c2a91ee2727115126364fe2948ca764ab3092a75b2a91524394121d6733a59492441266722b1d3d824e271d0d24e4ca89c64fe9d24e2cc2ccba7ba190e23a8cacd261ec465669348b943f9662c32f0752fe9b0d2b2a5897d361b199f8296333f11ab311a21b35444b3438892cd26671153491a39489c55667f35aa6770f)))
(br 89
(br 141
(br 78
(k 8 5 11 0x3b8773fcb6910f64354a05d50c5ce68d08cb850f7f86f839fc1b5163fc7f86945817c346525aacc1cf73b2d8670ca41cde7f50a546ca1e26ee13d86b23b0f9d89d93b47cde47dc28986c4c36516284e52aa92cd4fe4352d1ff353b86ca2ca085b2e92d12532a851a7fb5886c94a1cd487845929dc488b72d26a41c449be1ad91357e89a96e4a13ce24fc954b44892a20cd4baa13d8d91dc2aae50ef0da0a4a390ca24a7f468329fc6c8ba673da867705)
(k 8 5 11 0x10d3b8ff2dac43d93b338a11fe969072883dcee4a2e96cfe950694c843cda774154a1bc288e13d96c20dfe879a52a8b092c1d1323a87849563078ba1c3590f23b3f07b20cff1336a2d4ad910d23a47e1a890ee1dce219d1219d0d21b4b089878839bcfe71a0a1d4a3fc3fd16fd27e3f61f2521e3790f3586f1dc6945855c1ce68706b559191fe76222ab27b3b86c4d1a034c1cde8b10e43c5b459ac33837c7d0f88a2488844a945d8e85f16c8b0da6f469fd2aa9))
(k 8 5 12 0xd24a84f46cec4ecd29d0ce2553a24b0d6c93722e24e5a9da74fe45c4995614a411124ea54de6714a4a8d61fa25527614e9fe3e1fc13cd2389544492a4f4a4c951a6b0ee9ba75fe11a235fa234ff4b0e29b90524a953fa4ca69a41ad4a1ad2a13c730ee0ee7f888772327f945fa6b4691913b276a53fa0cd2a9020cec82cdcca20a476761a4d6a5418258b0dc6769b994ab27b667e8b022d13335588eaa22ae66672f686a2e7629b3b2829dc7c22d27252a811a779283b965ff490e658ebf1f0ce475164669b3b3588b4ec4483da24fe23a6d23aa0a243d87b20b4144d2516a56c94d2bf3314920b853ba332523aa68469de4b5b1071266b92883a1b25829ec0e2778284ca0b618f9056ca2c454fd8f89994d8ad24aab66325550d8eced3b0f))
(br 137
(k 8 5 12 0x14511d7fa944151a49430d854a475053f51144cfc038c45127522a3751f88a35170d0a53b8a5a69f217f25126e19f93d1073f8d82371144a2e13c8ea84939f9d49f86b224452231b23a8a8a192c3c9e8d398879dc3b8279bd123ca943c8ee1bc7744892c3d2695093232d909e5704f38c751249d252347fc762e2fca51112ba261a7545aa41ed1d4498a1cd1a0912a727a694d8890f62a244c888b651a778682ec1c229092228695e827385d8ea2496a22445073a8933764a0e74723e794362a8d5489304451f494aaa9398550ae8aa4a453ba35f222f070de4f61af906f489fa3e437974fd9386b13f879225d0d63e4defd0772e91b358bef21746b21e37be43e4df17b1a252aaf)
(k 7 5 11 0x12520e50c83a360a0d6834aabc4cc831068d458911061330f22e7a122834ad4d5f0d1fe0879ccea7b508879cd197380ef437fcb516e51359fa1a3fe320e68d8394321e3f435c951a7911f9f8ce47cfd3ca0e961ff251123f4d621e9f9ae4a8d0d62bd1144835a22894183199c44a2dfe2674112546a1e0e739d67a1165b0b70725a4cc8fa2e8224a750b741838897398c3588793d7eabd1243a0d2aa9)))))))
(br 76
(br 109
(br 141
(br 87
(k 8 5 14 0x4e49d11247e221ee32b516a13d91a870111a45dc30f92813a46c8e032507f98ad70a5907b274de9193d70870c8c779294f24a7f035a25ce1dd3111b3d4892344cff271258bb841cec7193a87b0f65f123274ee8d112a98530f677226264f647270e691c656b0d19e44886c9c8b96ae1919278995721a75931aba2412489a24e63ad0f45996c60b539b3c3988fa0273aba242d45ac9ce649d16659ba549189d84844c8e1a2750523282a1b2313f3f909a198dd61dc5d846a3e7b0d02aa2e32234469f61a23363c089ec94448cf9ec36ae8f9ce1f35137434f610d9a9f444887954f6b58c83dad5c205394caa6f063489dc929370594885f2ac3eea134a7a32449561a7b0e192a6a49519177358789d22e895a9cd1ab3)
(br 93
(k 8 5 13 0x10120a7f4cc2356623c4793ca616a4061e8b32859c3e333b10f598954781c4f70f2f85f03acd61e319ec8f3088f12f19f3b37ad48093d466770f45892925a1a330108f9288f11647cee330f3692310f3687d58d341ee3222675849c4fea1246879233f9230d68d5a8b57089b8e1a69ec1ed6a415c30d2982d61f3f153879fc5993d5ab8455d0e56434554da21e7b21899c3d2f07b509b50d37ad6331127e48e1e4c499a461ec88cfcbf3d1594fe1f2b3f814d959fe0b3fa1891b942465f0d14a2953b36c3e32e7)
(k 8 5 13 0x27c9384fc644ee330d3a92d2730d828b343c3890f599de6a48c3eacc43d238cb9dca912024162644c738f9010fe899ad1f5387b11f86a1f351ee3db844f8de23f2539a35664d49ac943ae0a4be272d0f647d0908f559a88fc1482c4d1a14b0d0a586ccdc2b33b895c34928b1c16572707ba18fea773a743989ac3c561578f844934e26721e1be26730677bd950e3dc654184e9dc44e1e47cde44cee734693f1c2cf21f1f1196781c4a19ac3e3e733d838c7c0e71f3190f899dc1ac8fc9cbe21a989c50f3bb9d564444687645837cf4ff130be11a47cf63b9387b3fb9c44cee1064686f44e570d9392b9a91f0d6999334d63f0d8cbad3eb5)))
(br 136
(br 90
(k 8 5 12 0x1ba46a463dc64598f7516861ee331f0ab2ce1e27c4fc713d8e72faecff2b2321dd564647be144f8f71ad673d4688d23246bdc95a32bb0d69f4384f9951613f95aec12cd69f3f94515d9cc6431e134313f271164656627df75918e1fd1987cf4f66d19e7d92b4de4e0c67b3f91f11fa19ec5598e5dcac7bb84a1a464fc50cf64f84d73a1e567f9ea542cc2bd12eb9c89792344e3f5716691a28179546b0bb91b1c4ce564ce467fa8863a5e31df60af59c7dd73927b338c88faac2997e8b0f79b98ea287f9cc147388b5f845c4d3e246e711313579ae4f0d)
(br 87
(k 8 5 12 0x7f19418d0d8c90f435c2750fe95024be4ea9111a8c870d161a3287f4ad742ce3e0f691c9c3da467d16691a361a4e54324e3aeaf2d4ac142730d448e107f289257c91327f230e73944a344369e3e57f27047c8e7a44875225c224b4f9383e5626399c8f8cd8c5e0f6bf0df1913b869257cc9c48c9dc9e1a24b1921a2c64b277c9f69a0fb3dd3cbf19e44d7e1ce46523273e84f489a2c8d1b0d1259382476da2c9cfa5151af90893991393847c8d8e49c9e8ca7387a566e55)
(k 8 5 12 0x3e4878ab9f90d9387caae8675286236564e61b050ca0fb11f3dcdcc6929543ad4f054683798c9324e1f29348d8c3292641bac7d8eb829271cc7e9f3a83fa4c93a47370709d4e63fa7d2ac70da50c93514aa1fd0d828e714c39cab2516623c7b918eb0deb32989da1f5d43657054683dc1439d4222e8644d0d055cacab2538845847a34db3f33e6e531163fafc7c845c3d0d3886b0e2f992c64ea0f71343c075c8c75a1b518999c1435f249cd1f2b0a7c8c5fc4c1557e50caea2439fd2abb)))
(br 151
(br 87
(k 7 5 12 0x13fa1c5c48e1a1bcb589889a2e1e21b230f63e5220d70d5ac4cc72712587b841ce732fe1a080cf4e70d0709accb25878bf21eb117e6303dcf5128d89d8c5f90d8b8989227dc5c918739cd130d176a8c3c758a77ca1a87a5b1346848df70d24b0f7092d394f92970d44c23d170f10d8ba9c899134f889ad5162267b2268b468e53e53931a46333721a2247b5aa1e44c6f0a6194ee7b10d5a9cd1a43dc29d)
(k 8 5 13 0x9f13ee50234eeeb898e126aeb8f94e044cee7141bad7e1548f1067ba1e772fd269d11f338f74247bc7d3eb522e20e760737ba1e8f3b89f13e4347738a0e3e45ceb1c4117319bcfa550658b90f4364e3e47c956327349b1c8b88d89887a74929f31320e7645c37c4c14e267ba3c21e5a9c506610e244c84cc4729c487b843e51a1c4f736c651e73509092868cc8c1c484c5e8624448c8d0f8ca0dce22e1ee26434abc3e6a7114a4d4a5256f731c6526bb21e44c43d765f16a4661e4f3291331cee3ed170f613b337dc4c639de5a09aad5f7190952fd7713084c5c5aa8b135dcc54209d8ba1f3521287a272714b190a62aa440ee9d3889d2a9ed263ac759338986150a7c4e9351edd6bf1263acee489095f8834fb1e3e8b))
(br 87
(k 8 5 13 0x1ee7394d8cc9c8285fa7335435d71f080d6d8e1c34b0f6bf1c223c7b5fa33634983dd3c3da32fb0f705a190d08d86d15671704e9dd1e13a6f13a77468235d677ab8055739bd1a18cea530eb3ecab195388c9f4416ae405053386f0c74a9ccaa4ea34ca4d41958e7dc5c75c1452d1a3bc3458dca7c93f7dc64f7230e58c88b4dcb17089522c599764ac151a27acf23e47d0d82d4c738fe2c26570919386c647c8fa1b05a9a4c2750546acc4e8aa3f86770c8cf70f0f99e8bf274f63e41ce7b13db4be4eb4d07b7c8869ed7e5543c2fc9d3d9fe4e19c9d1f243d514e94c3e4e693a1e598731ed3a772ae93a0b3d4690f0a793be63313)
(k 8 5 14 0xf996a7c7b87f8b8958987f3dc3f87f82c5c4fdf3139d9053dc236623fa8a82c5c998bf9fa0b135090529a8ca0b1320a5885285575d94f717499192cc8ca0b4321aa1a32233019fc8dce24c36a320f6b3075cacf723a8b9e1ebb045984f643d6247c7cbdc2fecaa188f9550d58c5c4f4f70f49b1c73889886c5dcebb3dd1a14f1725645c4e4e04fc9def0d1f21cf474689f93c4e6629c538899ed3f2b10645afca193114e1dd3f278689f55561829c445d61538459bc9f3295195859195ce0e68f0a6b33ba35d644c358f6e7113ab9dc8ba261edcea723e8991f45c41c4cee20dcebf03dcac3dc5d9e933f8b307b9ac144d566127355fc7c59b9e1e9d)))))
(br 89
(br 141
(br 87
(k 6 5 9 0x3d9ad1711f4fa2f0509f384d68b91345e4a590cf7b8f78c9c30d0a3aec9f82cd41be2e1a48790f9a87ec3d128d6783284d878510aa6f7eb3d161f47ea253e95)
(br 154
(k 7 5 11 0xbb43a344ba1e4656aff08b7f90f438869ae0a7720f2d09f1628290510f9e934aa8d4b90f4153a19e22dfe8719e8388b7fcf47f89db0c156b1f20e678e52acbb16282a5dfe1fe1ce1ebb07d7fa5c4f8977f887678cf43eaeb5508b53ac254975aa8456553709d62555320a9712aab7fa2c1356a4648d2759f0f8fcac23412ba89c56a8712e4eac61e47cb51c296ac5fedd)
(br 114
(k 6 5 10 0xf72767bbfc8f8ab0b59ea5a27b1fa3a7e261170d16245c960e2773d09daecfa91c941ecda3dd2e1ed172d7fb84142f74fa4608eb2a1c8988b879ee7719)
(br 74
(k 6 5 9 0x12b0db3b21f1122e4ae22fd11620e8b70851e566f0de0c73b339ec709a63e1fe9da624ae3afd5091306f26cac95d0c9592b23e4fc4e7afd23a7bb8622b5)
(k 8 5 13 0x4453b9ec3c972aa9d1ee70843e221ed432b143075da943fd062248cc7c134ce7b3582ec749d92387c450e475318b91723acf1138ed5caca6250d478cc7c4750e134f62ed1f19e6b11787a1d164bc4656b50ffa89d612eff384ee235423849d11aa1b88bb0e1b0cb48790f438772ed220922abf52e8d1d67ea760a414476264f60a7705d829eea120a4f4e135947416571f5a9645d913ad8b14e93b1762ed62a12462769ea5dfedd0bb58c5c4b87ec5c5d9560c689c6489bf52eff96cae4a116f721c379ee9d5284453e2029f2228cc3e7a6b23ea6a3af71fe2f91934891c3d1721f2b889474ec7f870cf68f2b8fa1d6a6d03ba1d1352c35c456a2ec9f91a83a1c24622f71eea58c90520a972764f63e20a974fc4dc30d)))))
(br 131
(br 69
(k 7 5 10 0x1c49322213ce2691fe88a541bd1a2a75f2ac7ea4e0aeb16a498c78f833aae1e1fa97278ab25acf7b887bf42ec47e967b5a9c4a594b4ed9e09e87cec87c45768d4387b1bc37a4c2d4ca1b4889bc2acf6b52693f2c31f2ab849f94221e695d8879ec444a8cec8fd1d6a6f26a352b2b1fa2624b656eb3788d4661e4cc278bb3d9052551b2d7f86f24d5f13)
(br 117
(k 7 5 11 0x14739c329194acaecc56a28afd929749ca5a4e4276872d0e7988e79f89f08d7393e5b852c898cae1a4b48babc57b1c92a4e6b0507d4984ed8e47d233531843ce69710d4b89d8b9bd1ab115e25a2be4ae715e9f15e637e8379b41a56a639cd1a95)
(k 8 5 10 0x4143b8dac70b199a1a970ee1de96af0f75a843d1ab113e235f2f74baac1c4e6126b10e670a558e4355e7b13a11b3f4b8830e6b509f13e5d3e4e297558af3dc4c27e4633c33a4e1e234f75a8ff24d8e1f2fd06a8d1114cd1b0d4b83b91a7bad4589057e9053dcb146a5d56274389cc4981cc674ac8d0f8fb1cf72b22239e1e7f8678ce88a0d2a49492b3d0f24a8b833b3d2745232495ce4659e4261f114388783dabd273b45c4fd2d4188d1c47ca0d2eff89843cca5756a8712631cd43e52e10e7b10ee787bf46387b1b488a1e734387f98d2e8d95830a4c31a5c31a66396ae870f716a7b9c50f0f1ee1ee833389a9ce710e739a350ecf0c60ca43535ab89587a34e63dabe46bb)))
(br 126
(k 8 5 13 0x39e870f21f1729e4a91118e898fbac21ebb738458975a87c8e746d5cbb276276e733ad4d70f9e88bbac2771f1acf673c3c475fe22c155167b14345a1e1ebb08d8791f8b8937fb1d2a31ceb39cad9cf0f1cf3121e5d88d2c846b1c09a8987ad52b1182caca594b12e22c979ec7c75a7ea62ac3da2dfe466763fceb13a1ac9545a2488833bac7faecdb198b89f037d5dfe4cc98ced4b23632bb0aa3ea5c262a53ba75f219c25a6f5d919879ec0de975593f2ab0f9dd5e562321f4957ccec969199b8891f31937c5d5f13)
(br 136
(k 8 5 13 0x8f8a52d6bb13116f716b0527e578f71632b1623dcda65928572bc1f64695aec87a2c3dcae43d766d4a9173dc48e7e424ef1318e4f61215b2eeaf3d87cad6a1d689cb439abc8f82d512ab89bdc3de4675a565312587a5a17713578bb7bd5ebe3ac9109157c4c7bc9457a4a575160fcbb36a544aa263dd1321f2b9ead44892312357c7c488bb45caeba1d68b08b95ad52b05a1a3420a5acfd2e4fd7648c89ad489aec91b1deee11f22c2b8bdc7b913116f799be64a3dc3e87a45873c3d133dcdabb5284ac959b50f0f44c2ae2619ebb91bdd6b19)
(k 8 5 14 0xe746cf50f21a406864368a39ca70ef5727b330551b4f6c70aa708e19e88755ebebb7f961414578af2ae7e15e7b7385798e655da361e25cb492b0511b0f0935dc65ef23086a362e4cc4652299a5c9c933266a19691d465ce244f6bb07796b1dfe18e5ae9a50e0b2d7b89733c4bc8c8c845cf65525c358f69d46b9e1f2b04f3dd3a25caf25629c95a752e5787fcb5762569710ebb2bc57570e7879577f83dc8d175787fa849eabec7512765788b2bcef4346847e3b330de1bc1be7affab8ff99aec4366621c770eee5436ae977089724621eaebb25a13f5795bdc73c3c2355e2bd2227e66f909f99896a7c22d22af7b8e787b96331321e43e5645d431337cc662609573d0e0aeb)))))
(br 93
(br 74
(br 126
(k 7 5 11 0x10f24b0729607babc94a3a5f31b191143c4c7db1c2950e39d0621d3312f7cc4d7e4b422623cf751968839dc9424d069692573a1e0f170552c90f1d7110fee739a26142459fc1cd5655498ff23c44d7e7b0aa930f97faac1cd26e70e61ed1e7387b25e7349866c629f510a5db5273909da3c3dace7fa8a26eb9b8308ca9339c738e783ad50f2b)
(k 8 5 13 0x25ea117c7f926579948b8ff97afc3d88b16a7b7f8bc75aae4b65e8dcdc1b60e1b65a125268711e21dfe222b54d6363fc7f873879ee462471115e4bc43d5c369ee22f9898919f28704936a8439abcca16a398bc33c0ecae6d508b543e228b21e1566711155d7e26154e68f0da878189cdce21f2311ba5b9d6a87958959ec4799e739cc5798c3d86d318af22ecf29673cbce62268baf8bc092730c6e73688313d84c444ad3124b9d6a8783a3448dfe87a264fd0f2467cc4e2244d358d8679cf1b24605f91ac4e7a8c4491905508e710d73cc6360a231c8c35be4898f98b89287b9ec3c5ac4e463e43e51ab173d46222f9587dc5d0f10f1322e8987d4390f14b139b9132265aa1e87115f896ac423646e6248e5b4326248e5a18cbe145275195b9c28e8d3691357c735ac460e7f))
(br 114
(br 131
(k 7 5 11 0x2369ec14979166d21c4990e3dc23e269339d6da19c45a89dad65e18e937b838cec19666932bee743c645084f8995f0ba48cea46e87050732c65a48e7aa18a549c4e9a3fc933882fad43ea4c99967918e28cb9d0e7f)
(k 8 5 13 0x9ea868cc8c49896c5c8bcad62fb0fe24c3ab9e3aff21a4e632f70a14cc12f537f94795d5c478f62767b4b89749d85c21ac7329a25d26e1017b85ff3d123284918fa49a5ea32b3f899be44b8af4edf24f1426d8cc4c9592b91893495177d848e4b1d093b0a2efb1f28487b1949389d0ce21fe27b6989cec82a2e4141b64a0b1299b65aff0a69e9579292d829ee26a11f6af7084e95d43ccc8486343c8c57831a4d0efb093126877dbdc2aef9998f90af27cfec216b654f613138ccbc3f919528b4b84a7d0d199d84bc4cb547456eae999239ecb47b8972a67b89c9445c9e1fd63431fe82cd42ae7e48def195090525e4392f84c65cf1b))
(br 99
(k 7 5 12 0xf98caa7172463ae332f1fe20c52cce2e3dc82ac647072564647ca0e5e1f497858c8cf61d4c74d1355a9c60f3b2667b87314338c1c5a9f2419ee87978fb16a1d51e8317e4ad4e41d4c928b141ca595d0c3185ac652b34a8f338b83860a58897ad4a53850e2c4f72b0b13dc1c588832c41b56a1f28e9b54a877bc6647111223860a4943fc7b2a2eb978bf83cd4aa1ee5f8bf0c638a1ccaf910e3ec354a93)
(br 124
(k 8 5 13 0x1d4378a7508711cdce0e735a9c38a5e4a14ea19aa342751a3a81c62648def112aa3c588e623d3d142b19184c5fa1c5199fa8451458d465e4641cd564b93cb19fc46267b09fc4d4aa68a11cebf389fc3dc6939d1a1ccca09f130be6f0a1d2e46e752a1c7f8a5438931561fe869d526bf1fe1269d3888746cbdf61cd111261fd4a871fa3aafc496324650fa1bde5625745274578af9293a550bf4986f24e222355e751ee24ca12395f595fa21cfea51ee09143c641254afd4988d50996268b14e263457b8a72bcb1286f7b1898a5ae743834907632a82632f8b891cbe0ee714335142155cf253290745d3f22e24d0e432564acce44517a19bc33a3222c49a1cdf2f049a1c43cae32f752896bfc378ca15f352ecbc1163fbec3690d55cae9a22ceb38afc55848c6526083309227191bdcea63)
(k 7 5 12 0x12d19e52c44af2225087b838695289287f3a8a15a9ecb21bcd7130651ad6a9689fc6497c1ca5888a549a1c878659687e995261ed11384ea41c9984be6e41e627b8988cc1e76a10cf41ce3115aafc958f613a83838751944c56abf1fa98cac5a90e10f43469257ec1cb225b2b41e6b050de46470afd3d9981bcf6529fc52b862615483a943a9c52644c6b2355f0d)))))
(br 117
(br 74
(k 7 5 10 0xfd25e1fb1755c7c319064f9a47e863649dc8da3e0c255c6cc60ae9f4688b05739a7dfb310ee0c641afc9f8fcd41dd064bd2d0e7114593e47c8313f233d841cde733f43d937326567f49b1c46c8fa4c2fcb3137e88b0de4584486f8395526fd0f98fa0e20e8b3285fcd45e63b19130de11744d12fd32a4e6eaf)
(br 99
(k 7 5 12 0x11f26622ea71122e24e6a88893234cab12221254fea7119383bc345895f95c1d2609f4596441c2c9be22730f63f6c6830d254c6658a4e2e4352591c14a385704d63eaf5fd0cc628e27e3eb191837ccc849629712b9187134a7ce614c3b9cc11f3d9d4c6bf4587ec7c2ebe5371ec2fcf677418a51fa1f6325d1054891907e3e4df352aac5272f)
(br 79
(br 154
(k 6 5 10 0x48c8291a11b99a472f329cc839192332f8d90591a5c20d3a267193597e4060a770e2194b14e8fd0838392f45afd6a2d4919069d2466b266bf3bc7cad91b2c52f838b10c6195621d47f829ee46af)
(br 134
(k 6 5 9 0x1bab516a770ef458885562239ea32b92c4c5a91139c4e8fcaa117118cafc95873838ab2d44b8ee9cc6c8b07727297272b58d9694eb9e4f05)
(k 8 5 12 0x4ec143da624c53323e154a13dcbe32b51221051ba751a495fa0e66b25f1311a5a9314e9137ec14ee20a22c7f89a3409db2c4d0592bf60e5911a4e9221947dad47e9dcd60ee32d54939ce3bc941f68fcbeaa1dc9f9225d92a740ee6b88835c4632b58989d589b432913929052c87e9ac1ae5f132c42cc152e2127ea5e6d0e789c940be7724ae72cc153a10544e62fd1238c850c26266d5a91920a9d07d4b819662fd5a9645f897a74ca15509a284b8977ec4c89afe4a14284c656a6d3d9134142c8db1117f1f16aa145cac89850c4cca514bf147aa93349e8b13888550ee579d48488b3ee2244caa57d165e3f499c644652e4653a275065d2fc8c9ce3b88b4b897c655e1cf272964be9b194ec4e4af9)))
(k 8 5 10 0x9fad44b88d57d4446e1e2784e4c31b4b92357c144b8fe39d3abf0b5578939641ad6a262b52cabe264947ec4c3313746a6aaf8288d09fc464eab0ee24e1e107499d43ba355f052223f9133dafe1a8b11f24ae735899a9473a4556514fd2332557891d8465589131133a92f110971f90622e862747eaae27255f832a742e8aa970ba7e8529ed2e1069d45afc23516494752fc89d342c4f617e4d632553e8bf464eb3731abe5ef9))))
(br 125
(br 73
(k 6 5 10 0x10e93a944e91341c9d578872752e3dca725cc6e51fa9501fe62bf25e6b3a81c26b86a952e194f726a20f2b3f9fabf4e835abdca3952a8b)
(k 8 5 15 0xdd092f93944a84b9ef2383b1c1629763cec3f8552d429632f94b89f23c7b9fc5aa5d8f1111b3991b41cfe88867ad4f903f93cfae54ba844a8552d52b226f94b9423dc45d6a1fa89a29231fa7b46e7f130f78c84fbde0ee511722e9ac6d129557aac999f20cf2ac3c99a4b1312a4661a83ad57e3dc9510efd6380cafd39a262327c8879accc95bf52e1fc6d72a7c3fc899fc958cafd4eafc4392a3dc4ac5e0ec79690d21abf02ccbc86d4d3e4485556a52c34f967a5c286755f92a50c3d9fd0ec721a6e899c6429632f94b94325c4a97f1763936224c46d4d44451999893c5cfe22e7f98afc308a57ca5c3f8da1b48998556e55087f3dc5a9fa7b883b3d374a9cc4691972891445f21cb534f89125435c444abf62e119a9a7c488fd448f65797c4d5e8b))
(br 141
(k 8 5 12 0x36a943aabc4688f47c566a7358288d35ad4678cf46888c3caf1352463e13dacc7e1f0d82847e1e44d5f0d27a2c44dce9a90d1fa89828739ac7e90d44c15354690d4d41dd128d1194d522755789a89eb9e564d4ba4f457cd4eb0521af721a4362673a028b9ad6a9f018cf667089b186395a2c44d16778f895a3efd19ee1888630b24c6c6737393119e70c344d473a46cf8690d11a98c5d136357a542d45892596b869a50813e735a92b44d2f4d465cee5)
(br 145
(k 7 5 11 0x7b98c468f78f84a92b3b9ccf788ad443cd65888d2d444cfa95c453e22692c4489a4a445257b9f488a3e18c309ddeea57c82e887ac4db4d1f252a4dca970613a9258796a0e67b8752327bc96c6637c858d342267ba44c6464eb25728a2c44e52ae5a93d5452716b19b195754472c664b131620aab12fc1d3e24a8690d7092db1d5d2aaf)
(k 8 5 12 0x464465ee9307d49c1c3869a0ef4792a2c4651647d2a3dc7ba2ce78383bc34951278fbdc958953d846c34ea27b3f2349a8b88ad441dce1acfd8886d4ac47caa5a8552d6a214b337093f16a7728a45a264f11868e70d7250d68f9f40fb11b186d03e8fcdaf72229993ce2a57c893d343b9633ec95ca9712a499197c848c5e5a3e64e4b45ad4496d8c7cc6455c83a4444ad69b278887b1f3572547ca0e911f23e57e3e60e5508f13d4f9f4aa51c3dd2dcb19122436a24f519b1a364a2544f92af90954489e9f455e7a224abcf6c6957cc7dfaaf))))))))
(br 71
(br 109
(br 141
(br 87
(k 7 5 13 0x4948487f2e653612632dcd4398ee22b0d70a748683ad152d98cfe53d0d455c295091b84ee39c44e82a9119899ee633e818e32e73aaac738f72da1e1ec1254e39cfe631051d54e230e72d853e1b174e84b4553a9643f98d4e4bdee415570552c87b2d854c950d4e9fe8e53918415413d956530b6455ee39cfe63a188acbc868fe42662e7073b083fa26868cd1e268d)
(br 84
(k 7 5 11 0x20c4a9194ac41a5b0143cd2bb22a1251122e4959f012230f3492324add24acf50888c546790150c954e8d112276ca13a7343888c55c248c889cd9e9f04a9748d12a84b3d4211395a56223adceab1ee739baa5)
(k 8 5 13 0x1c2ab27ca50f64a94aa11ce262e75593e1063893b20c739169a5362a7d1564f9d63233c3e8eaa7a1855c3d1507573cc461957430875387121d3e39d571972a442467746882d5c618c346522115a8d5d1b115390f10f70a862c69a53232708dd0a67746c455621f253949aab221335488fe43c3fa1e79709d4951ba3f92512387bdcda8d50aec43c38c354a10d3b9c62a45c164ef711cf0f2570d9294f284e727673b0cfe0baa1272e705b7b8eb16ee259212529b43b909368e7729c43494273882b9d867fa188928e5388961b9c30d124ad4309186678c310661b9e1a1fceb92c143f92b4ed770f9a90f246879dc4361ec326250ec282cb48790f61a85c29d)))
(br 136
(br 84
(k 7 5 11 0x832ac7b8de3dd091142adee84dce2a3f2123e4de1bce72e8e74f9541f3099e8895b5f6164879f27593fb296c384f249914369d6384de18c6b24c7c8bd8e5592819e4a6b29237a247587314e1e21f2318e732924d0fe938bcae2a8d2663ae1e0daf9156eb89844d76ab0fe31dc239a4c75821ce6bb8985da1c70a4e1e2f95875c4c43df267a1d7e95)
(k 8 5 15 0x55c4c87c641c2c35082c4aa82aac708c395a32a73e88ec64418532271948a9c1b5c23e4849c4fea13a8415199f88cc8dee1d6698b9090f6435d65502d964fe8c9e4438d26d89a9c618eb82a8424c2cd96267b8931de2e454928b186bacf20a68a8533b9ac374b65536aad1a1272b0db612270920a36a841dcaab10b645d627f4aaec495158b83fc5d2a27e1e47599bec368f91b51a25496f74f8fb45c233237b8afa6e637d90524c24e568ccb62e8d0c64986924ea21638bc8dc224e867553b1c489260f9319549da2616686930b12ac64fa0c65b226a1a4c2ae2ae14a8eb2871513d46473b1873d150f0e6fb14e534f492c664623323053a7a32fba18dd46626551d69189348d8e8689f91455c53d7e470989c151aaf))
(br 135
(k 8 5 13 0x1acb1a5e930ddaf8b197c4c1fc7d5894f4151a114f7231522475f0f255aa55e11aa10939aa74709239aabe0a4ac958dd3f8dd9aa74414711e576a161d5c5487f57857a84ea5283fd4424d53634e88d2949a913a093363aa49d12a5594a44c7f4e9dc398ab1fe260953fac646af358ad8759ec8c4f51958c4c5293a27428ac4e614a752ae662745913ab1899dc3ae5629b2f1fe2645666932a82be47350af1ee462bca52ab860a234790f6c729495a269d0f224c714ea8587492662943f9ee5611b1313d46c8d5ee7)
(br 87
(k 7 5 11 0x11517f170eb8b9377dd8c465f61ce7b0f68cbed058bd0c4062e9e85daa63211775d3c86a2e77988e1464e729e80c5e8e31cf72ae55e86eb8291939c386c23e632f7202a291963c5d623dc5707bd1d627928e7b9f451d1a751057b9d66355c8c2c4bf9f8bf86905a187f09ea8e7d9fbe632232fb05d3eaad523e48aa7f4741451d516e8dd759dc9fa0b3d1baa3c651b13)
(k 8 5 13 0xa1232a1bec4f85b528a17cc4c548a1bec4fc4d7e9d0a524c24e2acf7d8b14349d926c3898cf44d524ec4f96c29632a125e968619fd3a27c50be5531345ccc4c5421ed268290108d509b6c6152e50ee57ce7150a1af8afa765f33045548a92fc58c754207f5fd0d1949cfc4989370c344fdc30589aec24e2644c8aa4e2e1bb234648bd3d4e3e47c9843f9e54211713277015493b1ce14e6b0d165468de9ac14a88bfa1c4c4ad2682c5d3aeb20a4ccee17f432c7197d852afd01415438bb1c24d471bd5263895a4e1a2c2e12334325629e469d9a46393a17723a19dc4ee564654397a4e2a06f46ad24ad3a63c8e0af7)))))
(br 97
(br 99
(k 7 5 10 0x3e87d539cc7914a2c4a53d8a599b644694a0f30523497a95b220aa59dbf441482a5c82a9d1a4156a1b4b11170552c44889110ee8d8283a849c94f23649382cad3e22c93529191bc3cb843987b5d93b998229545d99c3864a829e5268d06f99a95630722229452c949d87f52c4562fb)
(br 114
(k 7 5 10 0x2c43e88b868b1117337f9dc3fd0f2567f4ea4c5584ae470f07b959fd3a1ec95c3455a46123ab9ee570f4bb9c5288ca952e0a5a6cbc3152e22e6625cfeff3b893a94912744ad054e9cc8292531a4e2c492a1a4ae1eab628ab43e329707718ee2286274f31321a87ac69a13a4b90f3dd349c8eea5829fdcf1b)
(br 124
(k 7 5 10 0x249dd112943fd4a22d0f9d87124a6d7dafc5286d0daa16283486d50cfc8b929190fa551161fcaa36a944588b2a85d36b16221b5fb130ea0ba7509190c8b36b154258aec4585d44c93938a51745283acd61ebf3881f707938febf08b8c87f22e4f139290f24e24c43cd61ebf0ba1754249c4dfa9d)
(k 8 5 13 0x414b2d925a2d57f350a19ac6c24e0e13a6d5f867ad42d4da2848cb666b2f8dbec414de19e711b5421152ccfd1b23a8cbfdb224b3346c1c46d50c1e6a8b17e19e5650ed98d8d9126fb13d82c6e0e05290c294873f09655ccd2e1573f156a3d457629410e7e09655d4666970b121c559f44bd1ea2bb88c4c0f621d6c2c5479dcfc18b4d58ccd2e10558a5c1b6762c666ab5dc1c5d9474b9b224e5daac49ce188a5e2624425e0a43ad45a94b2f73c6cee3644e67f3b09d6cc6c6ca764d666bf0bf4e81d57e26a7b82a741d60aab6cc3c13ae16c8bf13ad914a779289f0599fa4eab0939b56aa588c4d170d))))
(br 117
(br 73
(br 84
(k 8 5 11 0x43c28c44aa8d2224ee4a50473c1cfd629e443d3a45d0d43e569e9177e8e724a0568d86cec2362a176cf178383c8a8ced8f2b20e0e7869e6576388a544ae2215f0f12a95a9b119185288d92c8c11b2591abcc61c455125919dc3c82bc46473f558a4d7c849fcb7a7c4958aa78bc4c2bd139292515e6321e49467a96226b26a4967621e4d60f254e9091bc736297433d079f9e68222613a77928af18efd8c9ac4ea2683a54798a8cf17489873b144464a8db1c5c3b91739a54456aa45c8b9ac45ce61bcaa5d9287733d2a9d223090b64258a0dd0931c33cb263e0cd64f45462f2523284b148ba22952a9e6572f)
(br 99
(k 7 5 11 0x1050f2b118f4194a20a8358c1c4352a13f3f828398512dcac5885516caf9fd2b5114b1904aa9a79b3a332788c8c1e43fa0e0e20c1fd2a2568c9151b115889b83ac46bf2b27615b9fcd5070782c5c41d1a2a26f25723247092a210595a3622b13993741c4d60a46623235783a89f82a344ae0e7ea0a3a98b49083c5c45e568d4fa54f32f)
(k 8 5 14 0x46562154a0cf51989a342e9f41cd1a184ba11744e4a5d4e8495093ca34a5087d5d1a93a2683a761a7710d234ba4243aa2f1324e9ac14e23ed1541c2aa0e1d66a19e5d7cc64086e725717938f98cc4c898e79596348c95c9e6b059292b232cf257171258bc4c898308f2450b1d264a5995c15fa9f048d8a1d4ff2b0a8c55093651a4958a4b5fb1708a9e51a444309ddf220f158baac958738391741cfeb15d89790d89d5c4362b075788b86f67c940f941656cf929fc839f21359793f059589f26e9f9cc1dc8a6b11337906558bbf53a95)))
(br 79
(br 145
(k 7 5 9 0x131434435cf351431913d86942b52629a858a830d73a744367aa90e78c90522e73a344fca789c653a63844d4ea154c941dd3386899c96322c446c141d4e7336389522e6b10d4acb75f0911ba7786c9c97a27195a8cf44c53a4a5acf55311)
(k 8 5 13 0x13f9ac5e0e27283c5e3626a5893582c5c20f5920f058bcfc33e5a41d1988cbec6830e639c83b58bf1ce4bdf62224461a5921b35939cc4d64e836783f4b1739ccaca5e284b18ca0e2e1fa791f46c9d420ebf54d6c738a950a0d56223270ee8891b445224fc8891145c9d7ecf20e49e222556254895c6d6ae70ee4fd2224563170d95f8b5212bf1d4b1a6850ad42baa5063643e8c796afd172f31ccc5093349e2216ca10af4d17e5088b1fb0588cac3d9422443aa2e22f997892ccc31933af8f72b21a08675504a0a0a9d929412a43aad623277391949c9112b5286b5aaa416b192a4ab9fc1c558b5509330a75a92e220f63ba765afd12d938779f87739d3a1bca11567754c962f13))
(br 85
(k 8 5 12 0x2232324713080cf49ea27259185d93d8496e228d24a05788c8e274123643e4a20ce7838e73f443caf255fcd4256665782c6673b6c8a724f1373854d34e727b338392320d0707791c1499afc5fc4e4a22725095318533b8dd2c67f2309591a32a09621633b2833f0959fd7d1b3306f899333b8b14a87b45c9e230d058d0e4e25c959983e9544f4b695918890b25882bcf52b230572a85945c9e2646449d13137e886c9c3ba7b232fc86a471392be491a1a1fb153b9338390720f33ac89111186846a0e0e9558892a0e950774ac8e0a08d9fcb42a4e253c9c5296a48ccc98a670713337bf493891d444891add9fc962717)
(k 8 5 11 0xe6bb17615e58d3626f908d5db1c4a853c14956394a2548994a2c622f903fc154a414951053f90521a9622c73dc8c4592f0fe7b638af6488d20e0e68d5da543d89534837a540fc6322a3622c758c5c1073fa55620e51a44c156268d3d8444fe39a54899254ab2412786aa506a55f884a4b132a54ee708317e8db645394b1117e26b05919de1a2349711792a746b00e6758ad0d3abf7c9231e4359f21f7331cd772f295521b22fe773310697c551720a1de1a1428d5dc8c3b8778bbf48689a9dcc71b0a9b189116a6f14a553f4a922c452acf))))
(br 93
(br 73
(br 74
(k 8 5 14 0x82bfc526470f0f7130c78a87b10e261ee1e7719ebf21e33db24ccff13b0f9a8550732ca84415425f33cff2b1399198e1e4af1ecb62beb143433b1c998c791abf17b190113595c344366a97c54918693e491a2e739a8cf45c97bde2b610cf45ce624733144ee5d18e26663e24aa504419a5b32554891d5c1cd43630af3e8f65b0e634aa45487d559548485b43cc7928ab9c9e58a17454944ff070aa1548babca20ab17284f60e6107a0975565562913123638f78ac1c770ba1e477288793647767cad520a32b0a31315255d0f8287b0a2415630f0a29f98f079d96c414513ee46678cf055589ee2f373fc4441e6a6388ecd4166261f29d87cec99a6243df22750f9cbfc548512624550f8285d28cd53b2f95851266cf266f913a7b1fe2fd3a58c4ecce0f391153e53a175423ec7b1532b469ce2efd)
(k 8 5 13 0x2625122e9accc184eaa10e23e9fc5890727663250e1868c217492a12794682ec8cfd1cc5f9fc5f8fe6107f5fb9542364289fc1248a1ee8b955f28d58897c1ca4a0e7cc3c878899bcbf2abf53a770553d88b9fe0e415090f6793dc416463d88348e2f0746b1c0cf07107154bb2f20f13388374d3073c95722f330f238c5443cd48786f44cf72ac94fd4e9130e6f70e63c8f71ee7324a791f9144be7e175138b9073e51588855a768bb74959eecf929551aa9))
(br 85
(br 137
(k 8 5 13 0x4548acb415cdb2515ea1a0c51e0e91c244ee360833ed051d11b5083e9755e8d92b74b7925446be629fa8d8595047e86f36c749fc6d532b0e10e1a6cf6761c2bf246046c167f5743dc2779285fa56375c2374b191cfd4788c3406d709ed42123629ecb1838c5246e11c31d2c64ae50ba5a46eb64a28f6afb18475521b51b699f92b2d24896b3f0ef338393b4cc6e91a4b8892d41dfb1728624743466924fc5fcc542314592be15c7b2da355e1b4713dc30871548da45d07238392b2aef72675f21b171ee0dadd9f90723889faf9)
(k 8 5 10 0x44472896b969b1b22a45962fb2565f9f30f0fa235621f4e582c5c8c8d913183a5472ac686434e521a6c8a11c63a8b142365fea1cfc50a9e1ec2a55e530fd2454307a1c5e368307cc46be395fe3fc5494d84c1cf23f4223413eaa57e2356221b0f0718390717676a141ccc629197b87d022bdd426d728a11427546c5792b50c1c8b87cc3e564ae13114a88dc1c83cf44467e95bdd520daf9153191f224aa91ee54c667e20e954162ea1054c3ca7c950722abd0723))
(k 8 5 12 0xde9d086c5439cae4611392c5dba4549589596e2641c95fea90a90a74ae230f14e7b91b1c1fa774e8375f74317e22a770f2bfa1c5c8da0c494b66e84967ed98ac4c929ca1cb250fa5ac44ef2354a1c8b89d7088799897073929c29d91891133928922267b24b172aa35f241d8e728773fc2e8a1446127b043c1c7b24b641ccf65510f2860a48c16455a8c4e2e41441cc2a111b89b65fe7f4aac44688d86843ccc414958b85f94c4392b337c9a437a4621c21c8d86c8e0e774e88d12310741a352b1702e89546bee862349599be5422660b646622fb9f9cc83907889194acd224a95bdcef231074acb64ac7922a3ee4af70eeab8f3332982560f2327e8bcb44be2ed939a3552cf)))
(br 85
(br 141
(br 84
(k 8 5 13 0x6b28622f2b1cf19283079999c1dcd6246778e820e6ac57388390c474176c6639588783ccc83a0eb29516a18d2b6793e1cb2d21aafa084f93395cb411d319169567a842366a11a9595b65fe4750d3fc9da232387831c1c83b9467cac831418382e92b07729071e483a543666afd95ccdcf3d142364af15e6ccec3788b1bb3b3b823472b5255b3338683fe5b4119f1d11d21a5656f71124652d739438e888a766b24e9da243151144cf61a164a894d4767a0e2a525682ff12e36497165091a88ac249e22b0993d1e56284af22245943090af3586b709643651a2d6132706ec75b2ff0b09adc224a434d68d2a31d6ecee7f13)
(k 8 5 14 0xd9116117595a8708ffa0a2c6c86ca2d9eb51112d58a1bd1139c77116d908d6c9ceb531ccc4592e11ad939d6a444d939e4f134acac58863246775a88ed6436687054583b831c560e9557c5c388b1a690f918e189833ca6d1def33077389339fc4e2243dce1c54d0e32344c49cee49e9ae723244d19378776ec456a12a4696c7ba264a99c49d2a9116a464ea4aa2db220b4743c27b27a3c4c7b92789a2c44c899dd2e083a3c8e0e9557c349992e1c2ff06391a5c1b43ec14c6912d87b9d451dee708a39b58a1854a8b5082d99c3aa3236a1a630c524f130eb4333ad4939098ca5dcee5))
(br 137
(br 126
(k 5 5 7 0x22d0f15f171164b95ef91f223ab52a4f94b8a13e47cc3c41ccd166f)
(br 136
(k 7 5 10 0x2d49fa4627f3b99aa4224dd8683ba3418c6a7d255f2112a9b1abcb18b557c99b15272d963475091634acad524acafabc3ecfc49dcf63058d34973386849d337393df29722e1f33b7b8a910d6eb648ead4708f9af8f96ee0e7e3e4bf10d3d9f383938892944756a13d4b1922e7cd0c2a92a3a966668b)
(k 8 5 12 0x39428ee58cbdc5042da4cd62951d6c8930ee6b364374ee4ed1d6c93deea914e384ee22f31968770ee2da8b47142c554852887a55c32b45c70c35b28b1522c5ca2942a656956c893b945061f0d7387ca1add24f053ba5c45c774a9ba3e67a0ee434f93eac48687d7cb74c6394f98c8f937458c658a2544a8f23e9141652e0ae7d6e9755221a5721ef705754d8c868351ec2b9ddf25b46abc92891aa4ae5047ccedee2d49fabc2b96a4fcf74b8790f93e98ca3cfd5e3512e12ee172c14b61ceb5276425124896c54a8ef725a7383bd04e7549f2979993b1777fccc93c142a62e45e5a21ee149e0a7707b628615289554a843968e224b58babd1707)))
(k 8 5 12 0x2849322ed92564ae0e952fc588b16ca5c838a122e87b645089f6cccd7e8b1ca2b9071074aac5065ed590ea54c5d26af072c6666086cce82a949919276930b15f8a98ca760e58cd1d3b5093b49cce4a25a9296425c498a524e3aa908b16ad9a3c66670d88bdc50833cf44554221e932563b9accef7548455ee2c4f78c9dd2e4644f52a24d522c5058b8ef0f0752c4f93bbdd5e1121e52aa916a3e44252549a5552672323956a51d1924b6910e9554bdc4cd2a7b843563333dc7b98cee971ee1635b0f686a0b4705b49c9c589f2f731a2eaf838589f3333ec7c893939f6af12e8b82c49595a5df212b2da4c8e9f210ef937cf5530f109258972bc4b83b9c5532527e4cd2e57923197cbde2323)))
(br 73
(k 7 5 11 0x2fc8aa2e3f81fe56f71ee33ce64ac47666cf21e8ac5cfebf4a92f36444dfb173846c8e12d91933e4af74fa74979070febf8b8731fc444fd8bc5497a2f074aabc22e67c1d2a22eaf0de45db31922a8bbf445d5f11898a745c8bc3c4653a9da2eaf97848e7f19069679154acac4cc7f9595e4fc1c4f821a94959fc45eea9)
(k 8 5 13 0x11b0fe4f9fac72bc4f8c713f2f7e8af2a4c718e9f888af2662a5ee9f13e27dee36562c7b094c33d2e318a5729521138a923539b453963271b25a88754bdd3e44491bdc6c91746ac58f1915e4cd271b25a952f74f89f13ef71b2b163c1c7b9170ff1426ca8e35c5ec3198998e1c2af6486b1426cd1c832f62243ec1cff5f86b0898da1b4d978bf17e3dd2f8cb64eb330ff528b5888e516b11708e5266ff45c52c44d20a7319c3252d449632a550c4d3e2868d87999cbc16a7ba188690d6c9d4508ea1fa591599fcd4c69f99afc8c8a58892524a8ec6434d0e5606ca7d524e52f446333386bdd9e8b)))))))
(br 126
(br 61
(br 74
(br 89
(k 8 5 11 0xff29e22f057faec8f81bdb34b1171f8b91711f8296dfec71358b83fa72a58286b5588b275f221cab27e54d1705888b50d6ab08b5d81bdfe5dc14829fd3a9328c3c2791f438a5b851f3f86b0d66f126ff23e1f3498a9558ecee1e0fe595dc4c4463e1c27f4f82ee0a70a851d7f8cf4eca109f33e3f1119e9d03fb867aac867c3d2b889252b3319db667e2855909d8f99f3b15667a2c448d63659f0f0e15084f9fc9d2dbfe6a0ff2b36483cb44e8e16cc945d8a53f92570892a5b076cd2c83d662f1b)
(k 8 5 12 0x6b16c41d6b1718a43db24fd2d16ae144439e86a9cf4c72b0458e6553788b8b845a226f45d6a1ac27e3ef94bc4c4986b4b8932d8ab1c24ea4e562fc22443a2db2ab09f4ea4e2e10e9f63bec1fd4a12f055f8899dc16e267f09d49848c944ecb62639cb531c5c1fe8e44cc71262d63645bc8932d491b189aae3274ec153e11749a74938937caf2123633ee229f67888822a24978fa26f920e44c8948c5d56eb0a5978cf1dc41d3d078b83b8679a6972508396a87078d845d7ea51072eaac45e7255d4c22f071f2a9c3d567321e21e88c141a4cb179c87f8ff43d17050bfb185fd8c7f170771fe2ed9509514551722eff1ff0f4ea4e5606734c149790f9da7497a76a517e28aac2e90e55be42c6bf9292f25f1d0d949c96a214b5460eff1fc528febf96c5e26bb))
(br 89
(br 137
(k 8 5 12 0xda7f06c9b4fe415fe9d0fe08e7f5aa1c1fd8656dfe8393c4f9fe1fc2231f559114fd4c3fbfc2aa92d863e16cff3b9fc6c47d6a1170514949d3422cb7a76928ec95862749592582d25fe2323e86d3fa94ac8a528692b511d61955476e2475157c87d554acc56929d9dc3c24e92234930aa11c6d52cb62e36422d4a4ea0a2ea4e1e14b490f920e45d254aa1105958ba276ae414156aea53fa4dfebb08fc6d069b841e8b493e4524f92da749894982a367658c328654692541cbabb27e2eaf)
(k 8 5 14 0xc70a18ec3c1430f8b93521ebb73855c3c5da222ec2867639cd628586b587a1e7a15643cecff04b4df177faec45d1a0fa24ce223e5b7fd254ac70fe5a8910fe9316b3b16a48d8caa244a515644ad4ce2ac4f21c48942b51394485f16c89a4a947f8a150e2e24c5a9fea64d53916b3d0fe4e6a7499da35161b33909312743b189336673350821f5551c87db883fadec311faa846dc6c69328d253b0f82cac2aea67f91f2228f91483b6483c5c1dec283cd41427f8b91f53e76475250d992cd61f4b1764452b222446564508b3bcd56b3d4382d6232b09d8af32a2d1b3d0bb9e8a9cf51229c57a451a04fa4443a2cfa4688b176911568d95cf48fc96e2450b54688d50848ad53e5914227c4896d5e142ac96944cf56a14f3d4ecbb2bd1a13c54e3e61c3c28c9433db254e3e4ee0e27c8fc1eb2454ecd60b1b))
(br 99
(k 7 5 11 0x29c0ee3108a0ee3ed2462bf49a941e54a04bd774982a960e12597a5c82893539494152eff09793f82a354e2925269b2f0499c515a4c154b0f95b0c28f174f94a22ea727c3662e52a1e9627d7efb041d2f2f50d4a2bc3f9f7110fe730af3ea0d3e4ec47cb8a967629452dc62e7920e3e93f2be7627ea527c4588346abe2f051498ca3e45e6e4ac579ad3e0311f9e441e930552cbd26eb)
(br 124
(k 8 5 10 0x10f430733fd1aab17e18e9ea513a5fa4c9288ca1e1e20e87cf44394abf95b0c4588b9389f99cba0baa114243d0e8b4e86b1163bc7c13e6b3e91f2251aaf558872347f92b52d8c175429d1565792f16532d454a4bc934e9dc5fa4aa38bf9788a89d9954affa59194ac4e94b2f87a2d771315e33d3e5162213abb1064951a49abc4ea7e2e2bc4e93e27d5e830cf4fa4c4fa3e88cf4d62a69712ea55f8bf29422c579652624445c9c9d1264ecbd3f4d11625ebb5294529452c644e8af274bb254fc5c9393f8baae26eb)
(br 79
(k 8 5 13 0x41c5a91fa9cac2be3e83a5645d6b350d65a847e7e93abe2f1304ea4e4e44cfe2fc2767e3659e21c67afec6731421e4a19fc4c3ca4e934588324c4be4e0d72506bb09667f1357846c7fa99cc8b8975f93f97a4e562bc8d8cf499748da1c8aa4e5aafe6afb0e620f0520e8fd14fa33c20cb7054e8930d6910ca4bcf29d097a38489dc5ac46a62945aa447fa698c898d622d260aa2ea4c5948893528a122c88a456a24c28ea9c96274914789dc53b05958b8a741f4a58389d122b5959490b3251495acad43050e6142b52750649cbc5552252435c456a27f250ee4b63e6d08b4165a174791063cdc64b494ec4e2eeb)
(k 8 5 14 0x49429e8687111878a1abe0e4d64b052a63b943839434388dcbc13a295370ff4b20a4dfe12fa6d0c1dd4a4e8669387c142ad42bf95aec5394a3155e0ff4328687aad0e126af2d57efb09357883aac679cc3782394e6e9382bac5397620aff2fca71122fcfa41c654943ae6f0546abc4be0a9d4988fbac37896cdc95a3a41c6d96d2dfebb5289693b07d52cb696ff47c7592522abc92aee24a44b66968fcfd5713))))))
(br 56
(br 89
(br 137
(k 8 5 13 0x3599220e8b469bc20e7d4b81acc69714e29c4e9bd1610792d252ee1468a913b7c8a92b9fca4837a0d42bb52bfc22c979f92b23646a2dfe14af90d64185d3eb661e1f46ca74a4a94fec305b4491d0e68d5a93f43c46c6c47d6a674881463a53ad495a35160d9879051ddff61112174fa6f149235131f4baac3fd763fc2a6333b04bcfe76295ff2b1422d5162957622e7f178e853a2c3fd4abb17620f4926a5d1a24b0f21f2b20a4686b1fd6b3f618a51763e99c838fa8b7ca1c9293b1543e4ff98a1d7655d1909770c1cfa25c83a2d1a087b0d4aa90ff5d91a2af0761d244cc3fd2d172ebe53a9315647ca9d5dd616c494fe5260aeb0eb3f8eb49a5e0e1c32d4442d9fe4451fa9cfe369f)
(k 8 5 12 0x21f0716a4660e21f1914a4b897458ff96c1d7733186466764560e7fa2e09f8f9dc3bc1e6b1b21e4b60e0b59dc658645c49be47c926c311647e2f07033cd56a41c935db9e5645c8ccecb0c746cb0c8f97633c8b9fd3f078dd2c9fa1e1867f93b3fc8a8b0a363f074bcfc8f88d126a583b1c4983bad5562d4a512e4ea4dce22cb509345a744e4c949c1d8622c9ca929d26aa49270746c3e5626a27477a4c944f88b2749f09d4f9fe2e1cf3509f3f89f4994a4ed264b07758c327c5393a46cb46c91a4ec9488d74365563655b6191a535533253e06796d1a16a4f96dff6107f4888d27d3b07accd63705))
(br 79
(br 117
(k 8 5 12 0x157070e62750628450a0c9383c5c398889cc96a6a93a0c7e08b31cac458c61a44eb9d073583afc4b97e5084d6cefb11a6b9982b98c444d71733c2b91111b1dc7d9e2934b8bccce62a43b9195aa9a6323e47e22cf1165099e9686546623634186f25c9d2944b93a52c648924a2955246488cae92790793e8f912f2b2aa9d2a89d32975272f24a838a1459072361a64b570fea13988dc9450c1d064ad3524a446572f0911e59245eb30749c145aa4a15d562929d25e930ae4bd2641c888b52ccbebe6312d446c2446ba2744996a24d930716a55d3b2fa4c165609da6d1c1951613a935269b2f7c8499232d28a0b26d968a507995a743b92b45ad6928fcbc13b25a490520c9320a9196c1e2f13)
(k 8 5 14 0x11f1422860e8b30697088a5cda20e738b847cd73f18b1154839d8c64ab3059ac6c20b2f958959e496a4b058d867c645faac9a8bf4cc82a4d1658533116934b8a4c158f2b26a82c6e0e12e8b23641d168712eab0d236846e0aa53f831ccc99aac349268b4bcac5594b21cfe1849345be626c30e629e5e44c2a49d3699e738b847666972848391b4ba1e6a21d8e3844bd59a3c6495c451310795a6b2710ec7087928e121c5392f2f958509b2879ac6d8617f351b297559331568bc4c3493367844c5e27731524391189c6c349b24ad2e36431a5c1acc6b59f889afe6246d194459f2f06334933184439fd420accccfb1519e4ec95b30745883a267f09d5f88914949492c65119fb3e5e0ca9d1e60e8b20e97897cd64e44c5919f2f22b359fa5d26fb))
(br 99
(k 7 5 9 0x8d21c0aa18d257e4bd529314a2950efb14a15246c5c1fe9246c142aa0a47c88cacf2125316567954cbd26eb0bb177259782a56a24d4b198780bb3f4bcbc499530715229cb516b054b8970f2177499ca4d4b0f9584ba1df6c3)
(br 84
(k 8 5 14 0x2764665f3f07d45aec1bc73c5c46cee4adce875da948792d839f62333f20f35476365248b5643fe5a39e56464a1d663687a588b1335d89fbad12a55f8d917622491a995c5288ad865611647d2f599fc741226b0fa314e6973387d45be626ab092c1d0e29492a744e98a8b89889a2c89867a2c3fa5e32b520e8789d8989733d3ba4c9444d8a5aaac2fd1317f614ba9441df244c89cb487913a4c958a17f1322241c8697c651d5aa1e7e43c8dbec4957e116452d50f079a87c9569113a3c8632ac52622c50feb5898635fa5c3493a1bc979cd8a41d6a8b20e7c82ea930720ef9929490d32d13fa489797c458a43c97c6c8887f466c33f41d6a8795b0c41c4b8ef1125e4be562c33f929758a3ec3acc3a496530d1d1d717ac8bb43d2c1ddd64ad865dcbc55911628c30ce9792c4d4a93)
(k 8 5 11 0x24c49aec678bb06511d9a945f6bf49a743ee2a4548cb3cbb3ad1a234eb49a9c1f5264ecb58e852c538aa0e871075ac4c89a0e88c151aab12654e3245887d851fc193314abf15610e499f5162ec4c14b9dc4d169d6189312647c5525d571313abf758a70c641a944953a5d22a8b849cad4abf07faad1a24c318a5c1ca5bfe5b3352a1c3f89d508978af88799d96a2a508bafd269d3b89d0514ea4c43d1aab45c4d76f9)))))
(br 97
(br 99
(k 6 5 8 0x879f68d0450fb43c5449c1d1aa91055392f41d0f0f21e61f3b4990f08ad260e0de7fa1f4995c1516a5)
(br 124
(k 7 5 10 0x9309d4592ebf115152c59989322a0e73d62aa43fa7617e3fd266a9d958bb08b1f63222cbb92cec39a4b2b83a1c37a62116489bd5622cc61270f9d822cd2a10935d8834b8651fc99bfc4bcfd16a510e21d2620f3f9da76ca09743a847d13b3f883a973f43a74bb13)
(br 89
(k 7 5 10 0x11b50899a5c67a2cfa22c67c6e0b0716a4989ac944ec359fd3a24d222948d93a6f3ecae0a4ac35b9ca106cccd2e1fc6b175527d43c3c4cc6c93a5acae1e1fca9274156874592e4eb841954a1fca143ad67f13)
(k 8 5 13 0x12f12f5fbec49e9313083cbe9325149999fe3152f8d897bfe4a2fc8ccbdf612e55b147715645afc9da2ae10feb589ddc46c4bc4e6624a5296b137f92d46413aa12788a4954a4656b139dd8414f52a2b3b3fe324edf64b4ff22b3b89d2ca49f653c6cafd1b1f65fc1e4a1f47d84967f0f43d3c3664a8dcf4739f6bf13a7388749c1c8a2365d0fe174ee8d11b5d87f7d9a56b350fe2298a2332f2fc5fbec2448d5ac4e2a0d4b52fc498350fabf45d260e18a930ee6296b131261271962862a4c62cf4e6791354eafd2e17e9707734ad54a31422c89afe66315269717e4665e52488afdf6142b589c5449a8a2d6763847d25e35142b5a4c1d0f2b))))
(br 85
(br 74
(k 8 5 12 0x10722a83bec2b62f678ee06373aee0f1b17e16d071113fd1a0e64d73cf6364753b23a9dc7e273f04467f1f899251b31b879ce0fa50a4439b9e0eb3075c7c8a21c8d90eff1420ae8310f1b73a460f1720e11b1f7588bbac2bcde0c2bf09e48cf63f131153ba0e8d39be4318d95f8512d4498f9839be2639c1f60eff5d841e6a98c7c1173c9ccd65da349fc744c63e4767e4fc36c7cc6e78d90714b45a364c5f273c7c73cfc4987d739f21747c9ac9354c3d672b)
(k 8 5 12 0x6ca949111a1dd4a4f11f33cfa0cc3e89e4546c141f63a2ecd946a1c838ff8b93522f1d10ebf7d846c648b91b0726a4fd17a192510e46cfcf34b1ce1ad1a19e83a356a11f43b9c1ae6a1ad6a8d9fcf6360fa570fa49ddc0d64f9d91d7fd2c8ea771f02ee32ff52a0f17898d90f2931268395c5296b1d07d438970fb4b8db9c41ce63c81ce0f350d6b59e87f9f4878b57fd2e268d95aa415d11a98a5a1dce05789a2cda26a5d236244d6a92268e843a0b2b73a5cfab317e2441de3e5f9b423491359f62614222c1ae2687529b6ca116359f40ee5508f915526b8988343a34e6f9))
(br 73
(br 74
(k 8 5 11 0x8e9128b15e23a8b7088785137a2caf44cec8f8898789dc3c7c9053e60e8b3790f21e8b0ae414a3173fcac4d52f45c39c560e1f28b0f941c5dfe1ceb794b22a5f97c1c2d87ca1cfeff9582abe4579ce26bb0679ae2a89844c7c8fb9d664ec44a5f1525f1f638bb23e2353f82cec1bd0563cbe5622452ec28989ac156d8385d9427317682ce64a652969292f0735d9560f1518e274fe8f837b1e5f2b8bbac4fd175793f454176554ec5e0e0872fcbe56fb)
(k 8 5 12 0x11710745d3a871f20c782ce56f077a58a92fcbe0e13a870ba2750f2f7fcac284229948752834a95520877fa2c979ddf31310e29c8989889c542e8a219e6ba589789c949f9138aa569d0d21e444cfd9ea512b3c8d229c4489143cfc5da7f2b97b1552fb13a2354e224c513a7725e3b9ac4e8a72be2f137c8f9125328f20ca838290553a348b8770cb17828771acabb067997a958eeb1f243d05226a94486103b914bb2508a38656175f26508348835d942e96435be4cb170a21dc8a07f2cc5c8f85d2c8879dc4191f458ac8b531258ba56e732c153ab3))
(br 89
(k 7 5 12 0x11b25c8d92e7d047666d9459121960a31ca108ad94a875a0a891764ad1d3e4fe953188ec6d9e274eb1762760a8373a9425495a863a6485dc4c22626255431d142f95291b6781b26522626a511f2333f27f2b326271d12e4a8c72eca152be67624b070d65494f5dcadce87)
(k 8 5 12 0x33c5390ea931c9f98e4cc4fcfec743846b644892f4ecd254d4a4651b3f45d9e8b07c9bd5e29d4a11aaf738a70af29d1af967bac4b8770a5c4e762762ef9418cf06395c141434b0ca465066f7fc4d161163098c999433f8ff2769796318e6f1741d3c9581a54b9294f9ba0e2f394a852c4c63c1441d2a25441c1e0a6318e4a9254188bd2e6620a6f89845c4d1531c5262698cadc2ff057a0cca25c739584ac9dc6d2b07549192330706f4192b297254ac5df2e71077d93d0ef258d86b27457aa41cc41c1ec61fc770fb8a9cd5224b431def2958b89d20e4accdf2cf46889811666bf144f94a8f91ac679f33344c67c648d92d4651b73c1d1aa92562553b348f94adce9d107469ce9792f4a9f20ec41cb69525e7ca0e863649520e4a86f3fc73995f28399897c44194e16cc5cf989a950ebb)))))))
(br 131
(br 61
(br 89
(br 74
(k 8 5 13 0xcf1094448b1ce6d4380df3995a2c5b13f95882cae1ee721e4582b946a3115a847dff3b0df170e63686d7f89337c8d8e8d1424ec9aa62a1678ff4ec50b3d6a49492b3c5589e3650f3f4588bc7c45a4aff1fe494294cf398fc8d8ee109dc7ef61b34fa592d2764b46a55dff515d93d29f054d44e9b3518789e93da8c3c4ed76a8cb6263846784596491a6a4d62a49b0a848b90da893d4550d70b66361431711770c7c175b24e4a10cb515db3c16a9dc7d8f2319e8b9c252cff639bc2760a1bc1faec509268b9d89d284d967c3e5646c46dfe46d0f91863bfc7fc6ca594f86c8e6b050a18da262a34b4946cc6e46e11924591b31870c352d2e90f46c7cd444fd8f3525a4d52d468d452d0f4fd260d99ec6dc25db090f23e87c8d1b9c93f3244fd8e24db2e192cecb619c4254f91b1c2dcfc4e4b5a8951678365635191c3e227f)
(br 137
(k 7 5 12 0x872964f13e3948ccfd171b2322565b4e84145c3c8790f21e2226d43d451a3fd0f8caec10f3b08317a5865051ea284a3562a124616b1951d1708ccb62f6fa5a95760b525a9d1c295a84deff27e362ae1270910f25a8c8e1e7f05da193e0ba7f0e52ea4e321cf05098a5b61446a23e6333b07f92aa245c5d1aaf)
(br 88
(k 7 5 10 0x39c7c8f8ce9d0e506529a853a275b27f1261273b2353a46c12536b654b233fc3c0ba551fd1a3844682a9a5127f52b1c3fc43c8e320f932a94fe20b0f20aff22e918414caac89f3b87cac8788b9b49a8da7f50c6d1abb)
(k 8 5 12 0x7395e46c735091b2ee7691116639c44f94227c5249aa138ad48d9161cd4254c50c6d5e8d0ca46d0f1949da1f0d2e8bb7f833c9e8b12b73c3ce221f6113e5b0a143c832324a50a1f2b3fa749f8ab3fc4591ac79588d13a27526af91845a249aa746c88d5a91f2853acf0b5494d95291f14186ced3a1949d0b28d26a9ed65427f8db8422c55c7c0c66750b3e3622c459bc6793a8d8788790f10f50c6d9e8d5d85666acf192499b323578388d2a10bac6d422bd268d0933893f32a744b636a2a764feda2ec91c3e9222d312d44e4d28913a879c5caa53fd0c468a10cf5099d6a2d49591aa113139542565b2a53f8a119c4699e9111b21a829b323529fe1e2346c867d2d6a1fe1e1c2b59fa8420a7f8782b26d329fe36a545873c3c41a1f1b0cb051ce21b1b22e1e3fd2d7687))))
(br 93
(br 74
(k 8 5 14 0x97a2e10ecf8dd0c285fe58c8c39e5645d731d443e1b1b4181ced9338ef2b49895a1c58a4a425f224d8e21c49cec49c26570f18e9588321e2eff91897a1c43e473b1dc9892f88be47f8772d488b650f178991b03bc3d429329646c972566396c73a1dfe14984cae1f239a8e71ce631f218e7d236878ba0c8d91b7388716a839787716c39a1e1e3f0ab3186395b3e868d12b498b9aae3acad232231321eb7a7e48d8e31d0d4a21f2b06d8885fa94c743256445624468713439fc24648e768b8398ff253ca4d420fe1fe1a75a4c3feae20aff25c24a937f8be7963c8c8b83fc9697135291b14289bfd56c5)
(br 99
(k 6 5 10 0x4144687da6ac42993b3f90f45c9da2e7f22f0d07f86b165609e87cbc0f34d58c6497a1f2b6182fa2c9790f5897e93a185888a1e61e1d50597a4c1956282a5e46a5)
(k 8 5 13 0xac90573c6c4153a5884ec14b1b9a4cac8910ce8d58862cfe5625ca58db0c978871268d8788d2c55f231265f83c95eab07f50afe862349d07392abcb0a4aa5142bf17e1cc9157aae264bc9d1276325e9a887aac9d43b0e1a8b13a21f195888d2fc4997ea12862fe1aa504394b433f84ba1e6521e7712e5346ac44992521c50ceeb146a765621e4883bd2d4a194879dd3a8707f45d4215e8d3b88714557d8cc6b19183f8a520e7f1124a2191718b3f339254ea844e8a524a4ea4cca2949297f1717eab50a2c2bd0f9189114a8714a4f25e27a368615f4b43e327789be444cfa1f46d23283508831427f5888b22a45e5a7148c5f8ff4313b22f2d4be262fc5fad48b0713ba1e97195282fe563bd5c3a94a2858b450793a962459fd26e5)))
(br 97
(k 7 5 10 0x23613ba3ac67e4ec9dcfe5e9706f5287d1b2714e892a74822ac3ea750e2ad7e8b0553e8a1628a5045cad1327b168e22d2621c5090e8b4ebe40c92a86f398c946a4d6225a25e4bc773b5888b82a4d4ac7)
(br 117
(k 8 5 12 0x12eab1568324c8d905499133ec18a92abe26ab8ba2c739532271755a54a694a17f110af4ee871f9793b07e4525414cff051054b8df2f09ad469a0de3fd362e25f2b20e76b1037d2d2f29858a0a8d41abd26c705798ea609d8cd2c978a52d62f638f84bae3530b64d4ca22c488f2c78b84e9744561a793a9351e5131632f26a750a55893f8993584c5cab190c73a892c5cf20e7178987d43535829c52627f2b12b27f1927f3511950dce971712a2867e20a434b1255f73f4989a92afb31d4c52d3f0651c41cc953b518bc4cfe9f)
(k 8 5 13 0x12a21a5c1c27967abc9685f98c9fb168e25b1751d9e0753ca7c4f95ecf12a0599fa7d7e63a989519ebf09167abe868b0bf2c55e25eb11e47092f5788c86592ac47926a489253f9cea73f2b61ccea534b191c9d3e27c0ff2b67a752a22e48a7c629250fe62d362eaf10d578c550cbc0a297028cbd2e385436ccfcfabf0fe2759e9545a4c9e96227e3213ea193a1e21f1b21e3850f8dd0c4fa4e4ee1f134584ac444a80b65f4ad0dce122e51ce8999e9533c6c245ca1119195d2a10e73a229539c3c4a88722295a189fd1c93c46268b5a8b109512a4f98e3f1b0f24b5276284fc6c529860a444469dd6323088d1e7e3861f134b841a348689cd0c3ec360a8b0632c44648297cea912d6a69f13e5fbec4693e3168e13e0869f489f47ca3562464f32322e5852552c9f87d2258ae5a3c4d5eab)))))
(br 85
(br 69
(k 8 5 14 0xa1244869f209795a4ca22ccc30bb22a844ba4c228b6499e64a10eb30b649c3430a7e2a2ec50926879a85f27c1fe4549a5e0a7d054ceceb23e27cda26b3b87cac416762a5d7412287d21ebb1cb1427d0521c3ae3e790f27fa4d2e12f1321c0da777bb3c4b91143c3d768d06f27e0a3dc3bc3c915d8c30c32dafc1dd0f1b549d48c89f88893c444689aa1b418dc7ca4927888136831b8f8ce0a4451f0eecf27c93a3e2230d4891f95905ee1bc2cd658dc7c298be0bec3549dd0eb5)
(br 75
(k 8 5 16 0x31449bec619665d8c30ce8aace1f2b1671b0de2ce3e47d1929446d1f5493ec5738f92cd273318643ca9c7e361258f89d8ef3348c1dd8a8924e1f411229f8eec354895a470f598968a543c8c4451f6292b52c3c6f7c87dcfc1ce7e3e8e44458a256c596a243c8892d9853ef70f228eeb2d63646cf76187991875829b9e375311a3cc8d3e23446a4c49b856705112444e7628e73fc96a2a4b58a2d10e30dfe2253f3f5489691287bdc3b86f3ea4d6654df313)
(k 8 5 15 0xde16c82984e69f0de4891349847c7e3147550a1c43a4429475438791d646931222848f9427543c6cce2fd1b1222e9f44986d2370f4392527e26c539829682890de52a4c37815e4b3f4fc4c213414d512bf758871424fe2a9124c15c4d18a3aa850e19f3308315c4dae8412ac3c754988f9d522670fa1427d92836a7c89629cdeea923e1531f39e1e282b339cce0e633a343ad2243e7e0a519e831f8dacc061759ce7e9f828eb122525133310e39d22a911a314e69f898c3186294ce8d02459f33888678facc889112229133aa448a7deeb50793dd264ad3b2460f33b8dc3d1a3fc3b93373a1c2f8c32563ab9d0e910ee256f76790f1d66a1ddce93548849dc4464616d3bcad9ef7106bf0ea52839c3cee1ce3f1fe4894a8336a1df2bb)))
(br 73
(br 117
(k 7 5 10 0x4d488a4a5f24e0cb09318508b6739fa7c9f8758492524a7554b1c282555287f54896c5c9daa58e28a1fd43174f8c72229f12b4f93a0aa5db1d4b490bb528ba2832562aa65e790fe22492975661227f25d2f2ba548929752e6303f4e9527511649454a94ff174fc4c274de4ec9fa766a2924fe1aa56388b1e55d28298c3411a79a987f86c9c738e7abcd53f05)
(br 93
(br 154
(k 5 5 8 0x10910d4ccee9d0e62566e954a22daa448c511067554a1c7c875729331173492b87a2d3abf)
(br 151
(k 7 5 11 0x122328978c98af90ca99b94998dd7c8438f3332324661b0f3b8bf25aaf8658c90d6292b465ee5fce58ea50cf21a9121b0f3b90f21ebf45a748889d9288718ea57f886a0c3c93b87a762a3dc639e46782ea847987891419dc3c887a950687c182e94a4d25ac529695c35cea9)
(k 8 5 13 0x3dc44d339291395c3c2333f1667cc3d0e5f8548a93f89787a1c72afe56e72862950d3e6664945fc442961a7bd0656cf10e9592599859ccc92925629743951654492ccd676589bfca08e71caff2cb5f2899e21e3facc879f221b4155d2dae9b2a94380fab3a59a4548a5aa65659bfca48b392c3e2628415da1b1d4b11153251255497c4ad52cf7bc8c8c9fe678c7918598dd7ca944b5f243cba86aa41f3195990f36459c8d534b43931314594d22cc3e9534b2bd7c1cb654583e9fd3359bfc8cc3e260b0a958e0a9a8c36570f256cf7b892d248a913a1a32e513a21f4395be57f3b0b6b1d4a395fe2751a2a4cf73848be4ae8ea3e4a9529fd0e3646ca1c3954a284a514b65348a9125328ff4190ea57c9fe260fe751169d1f20c23cd94f963a957f17)))
(br 125
(k 7 5 10 0x5288aa2f6d4eb946c82fb95223dc70a4e9d3984ac869e59e48d4af73f83664e99afc93aa2f71b293a667bb852e9f12e3987310f4e96c8a93f4b3c887b0d0e1cc95b6467ccc528cf4f9fc21d2e33ca51883ad041bcea9f3f8edeea91522a4f24550d7b83aaa73f1e53e0f26c9f47b9caa10e5348288eb519fa757e8b)
(k 8 5 11 0x13f0f254b1c10d93c153e05a7921d5224e7093f82a7c97aa4e62a4790939ccf249d4b0563852b1c972b125208cf3c97e19e3aaa50e33c92afeb633c4fe1a1e543051b21430f7cafc1d552879593f10f1d50ea918a4fc87afc32bddf2a19d8afc9c62aa44e8ea494a19d8a943be6268b1f26c8e5488f913ee51f2a54e87f27c918289f0df0f39e261fe4fd2e4561e44c2354b91b1c8fc3e0a5b9d8f721e2a4e5384ba27ce113acf7b8d911a910f746a5c385ee87a760a5b9584954195b3c25c4ba3446a1e4195c148792e8709746816dc27d3fc4d16b3))))
(br 79
(br 117
(k 8 5 12 0x15c7f44c44cfa44d1a3098c494ae9988d3c8e751446ad627170a151cfa51d3a2b8fe49e27051355f90d24b417385ad9c4258f1f97818e66a94d43fb9c548c714199d24af2fa68a6ad4b3cd4549b21fd422743baa65e79073aa49e39ca93fc4e2e45ca182a0c2922e9f4fe232913188324a489fe2e2745728e3f8e792cd60ab311254d4d054cd4c6755f88922254c63349d43f92513cd31789959435352269ad1c899fe0a8b)
(br 89
(k 7 5 9 0x8dafcb646f716a25c89a746c9c2f72be7b93582cb4b72b12e16a7fa582752f1f14a7f828d92827f09ea518dee0e64d51f3fa747085a9cc21e7e7f86b647621acf1cae123270c4c276b223f3f9ac14b71b)
(k 8 5 12 0x971334ba1c25cc7888a95089288b4b6c9e46c98e4443ca7e49e8ad93e8d91128754872cbc5469b2396bdc1b28799814ceb1111139afea608922a0cf249c929cb330da678cf3fc488c26c99f2f99a1c6c83667f53ad9114bc224ea5b9993567afc604164e7732377b21a0b37339cbe661cb190a997c46a6f731a2c44844a1e9a4d5c2496b61ccbf15e4e638b505b16a4b6cc343a94d9fb1dee2fc82830a1e8e21e669705782b1e5612f2b20b351473fd2e4166b2d02da44c618d2b39b66361f25b18e2a59e6323220c833f092a866abf0bf9fa1c449e42fcc79689fa0ac51854224abf19f056ccac1b482cd65a3dc9fc15b31b087348dd25c708e454a26220fa6150c4d16c3)))
(br 97
(br 69
(k 8 5 12 0x87a1c8d2321c8de166f711b7bc142ee1a8746ad43787b9d5f24945f8ea3920a09f3f86ad48ca1a415351c9770f26a3e5359dcb4d213c6f2323860b0d6ca7496867c449d316124952d21e2d6833b1194d56abb3489dbdc96cd4ea4449110f349b27d27e9585b6329793b9adfcd246ca2b50d9878b50de9f9de6a7543aa44d58a4450e4b487c944950f353486791af70de7b89ac6d9f0510f95a622930f8985943e7e8759867bdc9ac3c5f832b15ee6f2664662648a1df2a1)
(k 8 5 13 0xa931c9118e8d10587867414f78d844aa57e0ee27487a95eef931c5281dc9ef73aaa576831116389d1a55206113ceebb2a4f22771b0169bc6298c772b0890b643cdea29f486b327e878889f6561a576f98991b0df3b29493a4a2967e43e36a92cc378a5628835dbe5ee4d4830d2a511220d4af95f88d11b2b1cf1b29496a567bacc2d8b521b1e0a9711b598b519f353e5420434345a970439a8798786325a92cfdeefb282077a0ced59869251cf419f867b14759ac6c1748641aed5287))
(k 8 5 13 0x508a116a18ceaa967a2c5fbac20d3a25c877c848e6a7b9353dcea7711a2673b34a2c1ee8324a7ba35f2a106345895ad452e861d4b599a2d0ea96783c9ce9717e2a4637f83de76dd67815e66bf73a0c1dce589815c5aa90ce0cea9b0b9c3c851369dd061dcc68752aec3e84ac3bc8deebb1ce1c24f378919ddee43c73b3c879bc9fbfe0a9d13a415fe1d68fc15ce974689d0b63ad528916a3fc8793d3a5da0c4b66627533104de7f2360cf434491b3ad061d68d149879d6834e867d044e5418d82d90f919a53b433fc1495bdd4a0ff2326acf20a4b16a03de624d19ad48d70a2c5092b24695d047391b23715a0d2d6aa91358d8a122dc226abb73a5c3de5619e360ef1b5492b1fc86a4b0f21e184ee4c5cf610c243c67cc5cf4b5da950eb3))))))
(br 109
(br 87
(k 7 5 13 0x11922482889a2444a7c8f90521e5f2262c8fd7e9323e434b643486c169e91027dd69392c64aa7d0c6329122330d48ad43ee8622444dba8fc642c8a1299fce14f8c707ebf4643ee1ae11fd267516a0a632c8e2e455c22274529c4992512393d161a2c92350ce7c19d42d626499451234f22886c666f1710f232fb49b84aa0fe4354eb54563612d17f9fc8e275d10f9193f455252c2224af23a1d2493c360a8d)
(k 8 5 13 0x534ea6784ac4d0d8282196e329f03b9562e20a0b22dc4c9fb9c919cf173fa354e0228dae187b0c22c3fd0c91a451b0511a4643fa4cf248d19489d5420da8717e22f2b0f25b5085921a6d598b122eb3a19fd2abb12a0ea890fe828318ff3f7d8938ba354e14d939d44fd2b051239fa32fb4fb1c16ca244c9e8de2dcacfe2367fa19c222c7f1d68da7f1949c1c33f7d882a37431fdce1c26f1665267e449fe268d5385f9870f1d621dc210f5d30e323fcfc3ac7fa18a793c24465223687f2ed2b1b2a61b475afe8652461c666e30e5e30e4e8b5083ac8c4acac2370d48c64536367db844364648dce424848fce128b0589c9d3eb5))
(br 117
(br 74
(k 7 5 9 0x10914ac72261d58e44d565b1134ad761d58f430e70b195a27175d88bb653e18e5093e7512b5d90f49cec416564ad4a73d0cb67f0b1164b54f83a9133662e4e60a9f3f89714252afc52b1c8f88644c9cc14aa9f0cf4b88998ccf4fe3c8a2c49183fa4d2382b1c898977caac2ca461fcea23f13559474353f82a7cb727)
(k 8 5 12 0x2fc25d572706f5284bc7d5644d5e8d119578a7157258287f232af15e4fe3293aae2623e7515629d3f49c1449a5625c9faae4f132fe1a8b0b18c92614b2f0da18cab2dac4b0855cf68a294ab3bc4d1a0aa1271f3ac649288cc4c932aa355e4945f8ab89c9c232b1176bf9d956a51ce2c458abe762c5568d4b857a7acf2ac558ab9ea3429a7d58c544991f578af559d522f920a21b052d92f17f253ed4314e44832ac5054bc8d4a4bc95c5c58a2e7f13d4682acbd4b1909fc154a4ed4d20a8d58c9d26c713f95a2e1d67a1d431a5e262468ba94bf0758d8b53e6473d22e5bcb109191be67f131261273f89ac667cbe321059cc348ba4c9c8b24fc4fcfa599289ca9eabc144bafe1b5301d68b0586c8c3f9261ad71319560aa7d11624cfb0d82851e0a7d14216cdd47c7e754888d9164ad230d5ac4e4e9f))
(br 137
(br 87
(k 7 5 11 0xbf0fe46bec5a92718aac1658a1664e2d445b147f7da7ca8844b165e2448955824d8a894f87d22416c5268f2755a34ef0d09f3a873d14fa49c3fb141573d458ab3bd151a0c54491f24cfa2c51a47e4f570ea2242dc9cfa2473d2c27749d1b452a8468dd3ac6522f923249822e7f0525aabb9d1ab3)
(k 8 5 12 0x559671b0a5255667f0ab5461a10e46a9cb312a5f85350c4ab84bf2c88691d9db863eab9fa2c2ccc33f8ab4f89bacc9f21250e3eab2788e9438faad2a27d7e0954faac30cfe2ac55a7d8b0d0e18f87f4face3622c4a8459de3e2553eab93ad43146b4f89d9fc254553fb14558a55f8ab3bb84618ab6291f30e7a2ac53a2ca6384ef1b16229486498bf4588f9dd57278684f1867f06d9291a1fc9f5ed4a295631923213d8655b140daa1122b1a68a747d57277ca5c538a50a152cde2e257177c8f94a897142c31c2168e19588bb8495be6c2a504ac3656384f9b092d84aac508554b84662f3745870c14b52468ca95664149312612f3b1265a83723a8cad2a7f9f91b0930d94bb861a8b2862aa8dcad0962a544588b91910f63928554aa356248c2aac491d154af99788cbe4509568b0b13e6768b917a1a557ebb))
(br 125
(k 8 5 13 0x1fc3fa7c958958ba5e2ac4bcf2115a1d655624d4b17878952fc958a797d0c08a7d5f92a939fa2c3f92a33d4721e55d0d2f254a1a1ebf45ad424cb18c8b56283f9ce361fcc54a8c52fc316564665e3857f7712ab10b5256b225492255171b8682acb28d159588a29965ec511a528da1b49158c649585f9624acad2f39845a96330f7ca5c8c83ea4d7e46448b144dccf629c32f4fabc28f634f90f5289f4a892cec1e52ea50af4686f2bd8a835897ec7)
(br 115
(k 7 5 10 0x3ba3286aec7c8af59810ec59fc344a86f46be5773d03fbe58611ab5598c550c43cbc67a5f17087528296b282a356641455166592a27f4ac3d772b14a1dc39cad2a11f39a54a1c5c2559e15ed9245070d558ab295871b)
(k 8 5 13 0x2a227b4363c8c11aa1296860f2a5498a7126b100c4f27149943163510be7991a958e126a11422c51b1512654646a57c87314258a4c48cb7430fa3988b9fc774983ba4e868d4acac3864630f43105a1c6c1cd2546a562e14a2c4952ad0c4ad1a12e959ec8df2ab1152aaa595850a1d164644550549ac42570546a9c448b0a3519031464e23686d16cbe7682a958ec324a46c9da2e6d31c212519ead6561bb2b12650cf45286d6cac45a89333db245e363664a953f90923e21c5da54b513f255171595d642ed2a9292b5acf41bd1621d222ed6a57c14638e647c5256a9fcad16116a4ad60a711424ad17528a19e8a508d9b54ad95894915e22f3f45a348da3e2d692a58292349445a1223ea52c45b6c96b2b4a9fe8612250ad4a8a76a516a156b58dcf41b64a2366d52ac632b3))))))))))))))


end OMA.CellWave8ddbf1bb

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H1_R9.H3 := by
  have comp0 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=true→c 121=false→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 xlit9 xlit10 noRed noBlue
    have hn : ¬ OMA.CellWave8ddbf1bb.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave8ddbf1bb.closedCell0 c hn
    · intro x hx hbx
      rcases OMA.CellWave8ddbf1bb.r_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave8ddbf1bb.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
      · dsimp only at hq0
        subst hq0
        exact xlit4
      · dsimp only at hq1
        subst hq1
        exact xlit5
      · dsimp only at hq2
        subst hq2
        exact xlit8
      · dsimp only at hq3
        subst hq3
        exact xlit10
    · intro x hx hbx
      rcases OMA.CellWave8ddbf1bb.b_bits0 ⟨x, hx⟩ (by simpa [OMA.CellWave8ddbf1bb.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6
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
        exact xlit9
  have comp1 : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
    intro c xlit0 xlit1 xlit2 xlit3 xlit4 xlit5 xlit6 xlit7 xlit8 noRed noBlue
    have hn : ¬ OMA.CellWave8ddbf1bb.Goal 216 c := by
      rintro ⟨b, a, d, hd, hbd, hap⟩
      cases b with
      | true =>
        exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
      | false =>
        exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    apply OMA.CellWave8ddbf1bb.closedCell1 c hn
    · intro x hx hbx
      rcases OMA.CellWave8ddbf1bb.r_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave8ddbf1bb.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3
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
        exact xlit8
    · intro x hx hbx
      rcases OMA.CellWave8ddbf1bb.b_bits1 ⟨x, hx⟩ (by simpa [OMA.CellWave8ddbf1bb.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4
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
  exact ⟨comp0, comp1⟩
